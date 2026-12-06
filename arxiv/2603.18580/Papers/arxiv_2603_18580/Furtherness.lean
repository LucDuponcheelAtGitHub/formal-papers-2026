module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akhilesh Badra, Hemant Kumar Singh,
   "Furtherness in finite topological spaces", arXiv:2603.18580,
   https://arxiv.org/abs/2603.18580. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.AlexandrovDiscrete
public import Mathlib.Topology.Separation.Basic
public import Mathlib.Data.Set.Card
public import PaperLib.Topology.MetricSpace.QuasiMetric.Basic

/-!
# Furtherness Function on Finite Topological Spaces

This module formalizes Section 2 (excluding Subsections 2.1 and 2.2) of
Akhilesh Badra and Hemant Kumar Singh, *"Furtherness in finite topological spaces"*,
`arXiv:2603.18580`.

On a finite topological space $X$, each point $x \in X$ admits a smallest open neighborhood
$U_x = \mathrm{nhdsKer}\,\{x\}$. A maximal nested sequence of open sets around $x$ is a finite
strictly ascending chain $U_0 = U_x \subsetneq U_1 \subsetneq \dots \subsetneq U_m = X$ with no
open set strictly between $U_j$ and $U_{j+1}$. The furtherness $\Psi(x, y)$ of $x$ from $y$ is
the least index $k$ such that $y \in U_k$ for some maximal nested sequence of open sets around
$x$.

## Main declarations

- `Papers.arxiv_2603_18580.NestedOpenSeq`: maximal nested sequences of open sets around a
  point $x \in X$, together with existence (`exists_nestedOpenSeq`), interpolation through open
  supersets of $U_x$ (`exists_nestedOpenSeq_eq_of_isOpen`), and step decompositions
  (`NestedOpenSeq.step_eq_union`).
- `Papers.arxiv_2603_18580.furthernessNat`, `Papers.arxiv_2603_18580.furtherness`: the
  $\mathbb{N}$-valued and $\mathbb{R}$-valued furtherness functions, with self-vanishing
  (`furthernessNat_self`, `furtherness_self`) and cardinality upper bounds
  (`furthernessNat_lt_ncard`, `furthernessNat_le_card_sub_one`).
- `Papers.arxiv_2603_18580.t0Space_iff_furtherness_eq_zero_iff`,
  `Papers.arxiv_2603_18580.eq_of_furtherness_eq_zero`: $T_0$ separation characterization.
- `Papers.arxiv_2603_18580.nhdsKer_singleton_eq_setOf_furtherness_eq_zero`,
  `Papers.arxiv_2603_18580.isOpen_singleton_iff_furtherness_ne_zero`,
  `Papers.arxiv_2603_18580.nhdsKer_pair_eq_union`,
  `Papers.arxiv_2603_18580.nhdsKer_eq_biUnion`: minimal open set characterizations.
- `Papers.arxiv_2603_18580.exists_nestedOpenSeq_eq_nhdsKer_pair`,
  `Papers.arxiv_2603_18580.nestedOpenSeq_eq_nhdsKer_pair_of_mem`: attainment and uniqueness of
  the minimal-length term $U_k = U_x \cup U_y$.
- `Papers.arxiv_2603_18580.furthernessNat_triangle`,
  `Papers.arxiv_2603_18580.furtherness_triangle`,
  `Papers.arxiv_2603_18580.isQuasiPseudometric_furtherness`,
  `Papers.arxiv_2603_18580.isT0QuasiMetric_furtherness`: triangle inequality and induced
  quasi-pseudometric / $T_0$-quasi-metric structures.
- `Papers.arxiv_2603_18580.nhdsKer_singleton_ne_of_ne`,
  `Papers.arxiv_2603_18580.NestedOpenSeq.ncard_sdiff_eq_one_of_t0`,
  `Papers.arxiv_2603_18580.furthernessNat_eq_ncard_sdiff_of_t0`: finite $T_0$ cardinality formula
  $\Psi(x, y) = |U_y \setminus U_x|$.
- `Papers.arxiv_2603_18580.Example1`, `Papers.arxiv_2603_18580.Example2`, and discrete /
  indiscrete evaluations (`furthernessNat_eq_zero_of_indiscrete`,
  `furthernessNat_eq_one_of_discrete`, `isMetricDist_furtherness_of_discrete`).

## Source correspondence

- `Paper_2.2.tex` (`arXiv:2603.18580`, Section 2, lines 100–408):
  - Example 2.1 (line 110): `Example1.example1Topology`, `Example1.furthernessNat_zero_one`,
    `Example1.furthernessNat_zero_two`, `Example1.furthernessNat_two_eq_zero`.
  - Example 2.2 (line 118, 242–245): `Example2.example2Topology`,
    `Example2.furthernessNat_zero_one`, `Example2.furthernessNat_zero_two`,
    `Example2.furthernessNat_zero_three`, `Example2.furthernessNat_one_zero`,
    `Example2.furthernessNat_two_eq_zero`.
  - Definitions & bounds (lines 129–149): `NestedOpenSeq`, `furthernessNat`, `furtherness`,
    `furthernessNat_lt_ncard`, `furthernessNat_le_card_sub_one`, `furthernessNat_self`,
    `furtherness_self`.
  - Theorem 2.6 (line 252): `eq_of_furtherness_eq_zero`, `t0Space_iff_furtherness_eq_zero_iff`.
  - Example 2.7 (line 269): `furthernessNat_eq_zero_of_indiscrete`,
    `furtherness_eq_zero_of_indiscrete`, `furthernessNat_eq_one_of_discrete`,
    `furtherness_eq_one_of_discrete`, `isMetricDist_furtherness_of_discrete`.
  - Theorem 2.8 & singleton openness (lines 290–293):
    `mem_nhdsKer_singleton_iff_furthernessNat_eq_zero`,
    `nhdsKer_singleton_eq_setOf_furtherness_eq_zero`,
    `isOpen_singleton_iff_furtherness_ne_zero`.
  - Remark 2.9 (line 299): `nhdsKer_pair_eq_union`, `nhdsKer_eq_biUnion`.
  - Lemma 2.10 (line 308): `NestedOpenSeq.step_eq_union`.
  - Open-superset chain observation (line 317): `exists_nestedOpenSeq_eq_of_isOpen`.
  - Theorem 2.11 (line 320): `exists_nestedOpenSeq_eq_nhdsKer_pair`.
  - Corollary 2.12 (line 351): `nestedOpenSeq_eq_nhdsKer_pair_of_mem`.
  - Theorem 2.13 (line 363): `furthernessNat_triangle`, `furtherness_triangle`.
  - Remark 2.14 (line 380): `isQuasiPseudometric_furtherness`, `isT0QuasiMetric_furtherness`.
  - Remark 2.15 (line 389): `nhdsKer_singleton_ne_of_ne`.
  - Remark 2.16 (line 394): `NestedOpenSeq.ncard_sdiff_eq_one_of_t0`.
  - Corollary 2.17 (line 401): `furthernessNat_eq_ncard_sdiff_of_t0`,
    `furtherness_eq_ncard_sdiff_of_t0`.

## Formalization Notes

None.
-/

public section

open Set Filter Topology PaperLib

namespace Papers.arxiv_2603_18580

/-! ### Nested Open Sequences and Maximal Open Chains -/

section NestedOpenSeq

/-- A finite maximal nested sequence of open sets around `x` in `X`:
$U_0 = \mathrm{nhdsKer}\,\{x\} \subsetneq U_1 \subsetneq \dots \subsetneq U_m = X$ with no
open set strictly between $U_j$ and $U_{j+1}$. -/
structure NestedOpenSeq (X : Type*) [TopologicalSpace X] (x : X) where
  /-- Length $m$ of the maximal nested sequence. -/
  len : ℕ
  /-- The sequence of open sets $U_0, \dots, U_m$. -/
  sets : Fin (len + 1) → Set X
  /-- Each term $U_j$ is open in $X$. -/
  isOpen : ∀ j, IsOpen (sets j)
  /-- The initial term $U_0$ is the minimal open neighborhood $\mathrm{nhdsKer}\,\{x\}$. -/
  zero_eq : sets 0 = nhdsKer {x}
  /-- The terminal term $U_m$ is `Set.univ`. -/
  last_eq : sets ⟨len, Nat.lt_succ_self len⟩ = Set.univ
  /-- Each inclusion $U_j \subsetneq U_{j+1}$ is strict. -/
  ssubset : ∀ j : Fin len, sets j.castSucc ⊂ sets j.succ
  /-- Maximality: no open set lies strictly between $U_j$ and $U_{j+1}$. -/
  isCover : ∀ j : Fin len, ∀ V : Set X, IsOpen V → sets j.castSucc ⊆ V →
    V ⊆ sets j.succ → V = sets j.castSucc ∨ V = sets j.succ

private structure OpenChain (X : Type*) [TopologicalSpace X] (A B : Set X) where
  len : ℕ
  sets : Fin (len + 1) → Set X
  isOpen : ∀ j, IsOpen (sets j)
  zero_eq : sets 0 = A
  last_eq : sets ⟨len, Nat.lt_succ_self len⟩ = B
  ssubset : ∀ j : Fin len, sets j.castSucc ⊂ sets j.succ
  isCover : ∀ j : Fin len, ∀ V : Set X, IsOpen V → sets j.castSucc ⊆ V →
    V ⊆ sets j.succ → V = sets j.castSucc ∨ V = sets j.succ

variable {X : Type*} [TopologicalSpace X]

private def OpenChain.toNestedOpenSeq {x : X} (c : OpenChain X (nhdsKer {x}) Set.univ) :
    NestedOpenSeq X x where
  len := c.len
  sets := c.sets
  isOpen := c.isOpen
  zero_eq := c.zero_eq
  last_eq := c.last_eq
  ssubset := c.ssubset
  isCover := c.isCover

private def NestedOpenSeq.toOpenChain {x : X} (seq : NestedOpenSeq X x) :
    OpenChain X (nhdsKer {x}) Set.univ where
  len := seq.len
  sets := seq.sets
  isOpen := seq.isOpen
  zero_eq := seq.zero_eq
  last_eq := seq.last_eq
  ssubset := seq.ssubset
  isCover := seq.isCover

private lemma OpenChain.subset_of_val_le {A B : Set X} (c : OpenChain X A B)
    {i j : ℕ} (hi : i < c.len + 1) (hj : j < c.len + 1) (hij : i ≤ j) :
    c.sets ⟨i, hi⟩ ⊆ c.sets ⟨j, hj⟩ := by
  induction j with
  | zero =>
    have hi0 : i = 0 := Nat.le_zero.mp hij
    subst hi0; exact Subset.rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact Subset.rfl
    · have hk_len : k < c.len := Nat.lt_of_succ_lt_succ hj
      have hik : i ≤ k := Nat.lt_succ_iff.mp hlt
      exact (ih (Nat.lt_succ_of_lt hk_len) hik).trans (c.ssubset ⟨k, hk_len⟩).subset

private lemma OpenChain.subset {A B : Set X} (c : OpenChain X A B)
    {j k : Fin (c.len + 1)} (hjk : j ≤ k) : c.sets j ⊆ c.sets k :=
  c.subset_of_val_le j.isLt k.isLt hjk

private def OpenChain.prefix {A B : Set X} (c : OpenChain X A B)
    {k : ℕ} (hk : k < c.len + 1) : OpenChain X A (c.sets ⟨k, hk⟩) where
  len := k
  sets j := c.sets ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk⟩
  isOpen j := c.isOpen _
  zero_eq := c.zero_eq
  last_eq := rfl
  ssubset j := c.ssubset ⟨j.val, by omega⟩
  isCover j V hV h1 h2 := c.isCover ⟨j.val, by omega⟩ V hV h1 h2

private def OpenChain.castEndpoints {A₁ A₂ B₁ B₂ : Set X} (hA : A₁ = A₂) (hB : B₁ = B₂)
    (c : OpenChain X A₁ B₁) : OpenChain X A₂ B₂ where
  len := c.len
  sets := c.sets
  isOpen := c.isOpen
  zero_eq := hA ▸ c.zero_eq
  last_eq := hB ▸ c.last_eq
  ssubset := c.ssubset
  isCover := c.isCover

private lemma OpenChain.step_eq_union [Finite X] {A B : Set X} (c : OpenChain X A B)
    (j : Fin c.len) : ∃ a ∉ c.sets j.castSucc, c.sets j.succ = c.sets j.castSucc ∪ nhdsKer {a} := by
  obtain ⟨a, ha_succ, ha_cast⟩ := Set.exists_of_ssubset (c.ssubset j)
  refine ⟨a, ha_cast, ?_⟩
  have hsub1 : c.sets j.castSucc ⊆ c.sets j.castSucc ∪ nhdsKer {a} := subset_union_left
  have hsub2 : c.sets j.castSucc ∪ nhdsKer {a} ⊆ c.sets j.succ :=
    union_subset (c.ssubset j).subset
      (nhdsKer_minimal (singleton_subset_iff.mpr ha_succ) (c.isOpen j.succ))
  have hopen : IsOpen (c.sets j.castSucc ∪ nhdsKer {a}) :=
    (c.isOpen j.castSucc).union isOpen_nhdsKer
  rcases c.isCover j _ hopen hsub1 hsub2 with hEq | hEq
  · exfalso; apply ha_cast; rw [← hEq]
    exact subset_union_right (subset_nhdsKer (mem_singleton a))
  · exact hEq.symm

/-- Monotonicity along a maximal nested open sequence: if `j ≤ k`, then `seq.sets j ⊆ seq.sets k`.
-/
theorem NestedOpenSeq.subset {x : X} (seq : NestedOpenSeq X x)
    {j k : Fin (seq.len + 1)} (hjk : j ≤ k) : seq.sets j ⊆ seq.sets k :=
  seq.toOpenChain.subset hjk

/-- Strict monotonicity along a maximal nested open sequence: if `j < k`, then
`seq.sets j ⊂ seq.sets k`. -/
theorem NestedOpenSeq.ssubset_of_lt {x : X} (seq : NestedOpenSeq X x)
    {j k : Fin (seq.len + 1)} (hjk : j < k) : seq.sets j ⊂ seq.sets k := by
  have hj_lt : j.val < seq.len := Nat.lt_of_lt_of_le hjk (Nat.le_of_lt_succ k.isLt)
  let j' : Fin seq.len := ⟨j.val, hj_lt⟩
  have hle : j'.succ ≤ k := hjk
  exact ssubset_of_ssubset_of_subset (seq.ssubset j') (seq.subset hle)

/-- Every set in `seq : NestedOpenSeq X x` contains the minimal open set `nhdsKer {x}`. -/
theorem NestedOpenSeq.nhdsKer_singleton_subset {x : X} (seq : NestedOpenSeq X x)
    (j : Fin (seq.len + 1)) : nhdsKer {x} ⊆ seq.sets j :=
  seq.zero_eq ▸ seq.subset (Fin.zero_le j)

/-- Every set in `seq : NestedOpenSeq X x` contains `x`. -/
theorem NestedOpenSeq.mem_self {x : X} (seq : NestedOpenSeq X x) (j : Fin (seq.len + 1)) :
    x ∈ seq.sets j :=
  seq.nhdsKer_singleton_subset j (subset_nhdsKer (mem_singleton x))

/-- Each step of a maximal nested sequence of open sets around `x` decomposes as
`seq.sets j.succ = seq.sets j.castSucc ∪ nhdsKer {a}` for some `a ∉ seq.sets j.castSucc`. -/
theorem NestedOpenSeq.step_eq_union [Finite X] {x : X} (seq : NestedOpenSeq X x)
    (j : Fin seq.len) :
    ∃ a ∉ seq.sets j.castSucc, seq.sets j.succ = seq.sets j.castSucc ∪ nhdsKer {a} :=
  seq.toOpenChain.step_eq_union j

private def OpenChain.refl {A : Set X} (hA : IsOpen A) : OpenChain X A A where
  len := 0
  sets _ := A
  isOpen _ := hA
  zero_eq := rfl
  last_eq := rfl
  ssubset j := Fin.elim0 j
  isCover j := Fin.elim0 j

private def OpenChain.cons {A V B : Set X} (hA : IsOpen A) (hAV : A ⊂ V)
    (hcov : ∀ W : Set X, IsOpen W → A ⊆ W → W ⊆ V → W = A ∨ W = V)
    (c : OpenChain X V B) : OpenChain X A B where
  len := c.len + 1
  sets := Fin.cons A c.sets
  isOpen j := by
    induction j using Fin.cases with
    | zero => exact hA
    | succ k => exact c.isOpen k
  zero_eq := rfl
  last_eq := c.last_eq
  ssubset j := by
    induction j using Fin.cases with
    | zero =>
      rw [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.cons_zero, Fin.cons_one, c.zero_eq]
      exact hAV
    | succ k =>
      rw [Fin.castSucc_succ, Fin.cons_succ, Fin.cons_succ]
      exact c.ssubset k
  isCover j W hW h1 h2 := by
    induction j using Fin.cases with
    | zero =>
      simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.cons_zero, Fin.cons_one,
        c.zero_eq] at h1 h2 ⊢
      exact hcov W hW h1 h2
    | succ k =>
      simp only [Fin.castSucc_succ, Fin.cons_succ] at h1 h2 ⊢
      exact c.isCover k W hW h1 h2

private noncomputable def OpenChain.appendSets {A B C : Set X}
    (c₁ : OpenChain X A B) (c₂ : OpenChain X B C)
    (j : Fin (c₁.len + c₂.len + 1)) : Set X :=
  if h : j.val ≤ c₁.len then c₁.sets ⟨j.val, Nat.lt_succ_of_le h⟩
  else c₂.sets ⟨j.val - c₁.len, by omega⟩

private lemma OpenChain.appendSets_of_le {A B C : Set X}
    (c₁ : OpenChain X A B) (c₂ : OpenChain X B C)
    {j : Fin (c₁.len + c₂.len + 1)} (h : j.val ≤ c₁.len) :
    OpenChain.appendSets c₁ c₂ j = c₁.sets ⟨j.val, Nat.lt_succ_of_le h⟩ := by
  dsimp [OpenChain.appendSets]; split_ifs; rfl

private lemma OpenChain.appendSets_of_gt {A B C : Set X}
    (c₁ : OpenChain X A B) (c₂ : OpenChain X B C)
    {j : Fin (c₁.len + c₂.len + 1)} (h : c₁.len < j.val) :
    OpenChain.appendSets c₁ c₂ j = c₂.sets ⟨j.val - c₁.len, by omega⟩ := by
  dsimp [OpenChain.appendSets]; split_ifs with hle
  · omega
  · rfl

private lemma OpenChain.appendSets_step {A B C : Set X}
    (c₁ : OpenChain X A B) (c₂ : OpenChain X B C) (j : Fin (c₁.len + c₂.len)) :
    (∃ i : Fin c₁.len,
      OpenChain.appendSets c₁ c₂ j.castSucc = c₁.sets i.castSucc ∧
      OpenChain.appendSets c₁ c₂ j.succ = c₁.sets i.succ) ∨
    (∃ i : Fin c₂.len,
      OpenChain.appendSets c₁ c₂ j.castSucc = c₂.sets i.castSucc ∧
      OpenChain.appendSets c₁ c₂ j.succ = c₂.sets i.succ) := by
  rcases lt_trichotomy j.val c₁.len with hlt | heq | hgt
  · refine Or.inl ⟨⟨j.val, hlt⟩, ?_, ?_⟩
    · exact OpenChain.appendSets_of_le c₁ c₂ (j := j.castSucc) hlt.le
    · exact OpenChain.appendSets_of_le c₁ c₂ (j := j.succ) hlt
  · have hj2 : 0 < c₂.len := by omega
    refine Or.inr ⟨⟨0, hj2⟩, ?_, ?_⟩
    · rw [OpenChain.appendSets_of_le c₁ c₂ (j := j.castSucc) heq.le]
      have heq_fin : (⟨j.castSucc.val, Nat.lt_succ_of_le heq.le⟩ : Fin (c₁.len + 1)) =
          ⟨c₁.len, Nat.lt_succ_self c₁.len⟩ := Fin.ext heq
      rw [heq_fin, c₁.last_eq]
      have h0_fin : (⟨0, hj2⟩ : Fin c₂.len).castSucc = 0 := Fin.ext rfl
      rw [h0_fin, c₂.zero_eq]
    · rw [OpenChain.appendSets_of_gt c₁ c₂ (j := j.succ) (by simp [Fin.val_succ, heq])]
      congr 1; apply Fin.ext; change (j.val + 1) - c₁.len = 1; omega
  · refine Or.inr ⟨⟨j.val - c₁.len, by omega⟩, ?_, ?_⟩
    · rw [OpenChain.appendSets_of_gt c₁ c₂ (j := j.castSucc) hgt]
      rfl
    · rw [OpenChain.appendSets_of_gt c₁ c₂ (j := j.succ) (by simp [Fin.val_succ]; omega)]
      congr 1; apply Fin.ext; change (j.val + 1) - c₁.len = (j.val - c₁.len) + 1; omega

private noncomputable def OpenChain.append {A B C : Set X}
    (c₁ : OpenChain X A B) (c₂ : OpenChain X B C) : OpenChain X A C where
  len := c₁.len + c₂.len
  sets := OpenChain.appendSets c₁ c₂
  isOpen j := by
    by_cases h : j.val ≤ c₁.len
    · rw [OpenChain.appendSets_of_le c₁ c₂ h]; exact c₁.isOpen _
    · rw [OpenChain.appendSets_of_gt c₁ c₂ (Nat.lt_of_not_ge h)]; exact c₂.isOpen _
  zero_eq := by
    rw [OpenChain.appendSets_of_le c₁ c₂ (Nat.zero_le _)]
    exact c₁.zero_eq
  last_eq := by
    by_cases hc2 : c₂.len = 0
    · rw [OpenChain.appendSets_of_le c₁ c₂ (by change c₁.len + c₂.len ≤ c₁.len; omega)]
      have h1 : c₁.sets ⟨(⟨c₁.len + c₂.len, Nat.lt_succ_self _⟩ :
          Fin (c₁.len + c₂.len + 1)).val, Nat.lt_succ_of_le (by omega)⟩ = B := by
        have hfin : (⟨(⟨c₁.len + c₂.len, Nat.lt_succ_self _⟩ :
            Fin (c₁.len + c₂.len + 1)).val, Nat.lt_succ_of_le (by omega)⟩ : Fin (c₁.len + 1)) =
            ⟨c₁.len, Nat.lt_succ_self c₁.len⟩ := by apply Fin.ext; dsimp; omega
        rw [hfin, c₁.last_eq]
      have h2 : B = C := by
        rw [← c₂.zero_eq]
        have hfin2 : (0 : Fin (c₂.len + 1)) = ⟨c₂.len, Nat.lt_succ_self c₂.len⟩ :=
          Fin.ext hc2.symm
        rw [hfin2, c₂.last_eq]
      exact h1.trans h2
    · rw [OpenChain.appendSets_of_gt c₁ c₂ (by change c₁.len < c₁.len + c₂.len; omega)]
      have hfin : (⟨(⟨c₁.len + c₂.len, Nat.lt_succ_self _⟩ :
          Fin (c₁.len + c₂.len + 1)).val - c₁.len, by omega⟩ : Fin (c₂.len + 1)) =
          ⟨c₂.len, Nat.lt_succ_self c₂.len⟩ := by apply Fin.ext; dsimp; omega
      rw [hfin, c₂.last_eq]
  ssubset j := by
    rcases OpenChain.appendSets_step c₁ c₂ j with ⟨i, hL, hR⟩ | ⟨i, hL, hR⟩ <;> rw [hL, hR]
    · exact c₁.ssubset i
    · exact c₂.ssubset i
  isCover j V hV ha hb := by
    rcases OpenChain.appendSets_step c₁ c₂ j with ⟨i, hL, hR⟩ | ⟨i, hL, hR⟩
    · rw [hL] at ha ⊢; rw [hR] at hb ⊢; exact c₁.isCover i V hV ha hb
    · rw [hL] at ha ⊢; rw [hR] at hb ⊢; exact c₂.isCover i V hV ha hb

private lemma OpenChain.append_mid {A B C : Set X} (c₁ : OpenChain X A B)
    (c₂ : OpenChain X B C) :
    (c₁.append c₂).sets ⟨c₁.len, by change c₁.len < c₁.len + c₂.len + 1; omega⟩ = B := by
  change OpenChain.appendSets c₁ c₂ ⟨c₁.len, _⟩ = B
  rw [OpenChain.appendSets_of_le c₁ c₂ le_rfl]
  exact c₁.last_eq

private lemma OpenChain.exists_of_subset [Finite X] {B : Set X} (hB : IsOpen B) :
    ∀ n : ℕ, ∀ A : Set X, IsOpen A → A ⊆ B → (B \ A).ncard = n → Nonempty (OpenChain X A B) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A hA hAB hn
    by_cases hEq : A = B
    · subst hEq; exact ⟨OpenChain.refl hA⟩
    · have hss : A ⊂ B := ssubset_iff_subset_ne.mpr ⟨hAB, hEq⟩
      let 𝒮 : Set (Set X) := {V : Set X | IsOpen V ∧ A ⊂ V ∧ V ⊆ B}
      have hS_fin : 𝒮.Finite := Set.toFinite 𝒮
      let F : Finset (Set X) := hS_fin.toFinset
      have hBF : B ∈ F := hS_fin.mem_toFinset.mpr ⟨hB, hss, Subset.rfl⟩
      obtain ⟨V, hVF, hVmin⟩ := F.exists_min_image Set.ncard ⟨B, hBF⟩
      obtain ⟨hV_open, hAV, hVB⟩ := hS_fin.mem_toFinset.mp hVF
      have hcov : ∀ W : Set X, IsOpen W → A ⊆ W → W ⊆ V → W = A ∨ W = V := by
        intro W hW hAW hWV
        by_contra hne
        push Not at hne
        have hWF : W ∈ F := hS_fin.mem_toFinset.mpr
          ⟨hW, ssubset_iff_subset_ne.mpr ⟨hAW, Ne.symm hne.1⟩, hWV.trans hVB⟩
        have hle : V.ncard ≤ W.ncard := hVmin W hWF
        have hlt : W.ncard < V.ncard :=
          Set.ncard_lt_ncard (ssubset_iff_subset_ne.mpr ⟨hWV, hne.2⟩) (Set.toFinite V)
        omega
      obtain ⟨a, haV, haA⟩ := Set.exists_of_ssubset hAV
      have hss_sdiff : B \ V ⊂ B \ A := by
        refine ssubset_iff_subset_ne.mpr ⟨sdiff_subset_sdiff_right hAV.subset, fun hEq' ↦ ?_⟩
        have ha_mem : a ∈ B \ V := hEq'.symm ▸ ⟨hVB haV, haA⟩
        exact ha_mem.2 haV
      have hlt_card : (B \ V).ncard < n := by
        rw [← hn]
        exact Set.ncard_lt_ncard hss_sdiff (Set.toFinite (B \ A))
      obtain ⟨c⟩ := ih (B \ V).ncard hlt_card V hV_open hVB rfl
      exact ⟨OpenChain.cons hA hAV hcov c⟩

private noncomputable def OpenChain.ofWeak {m : ℕ} (f : Fin (m + 1) → Set X)
    (hf_open : ∀ j, IsOpen (f j)) (hf_sub : ∀ j : Fin m, f j.castSucc ⊆ f j.succ)
    (hf_cov : ∀ j : Fin m, ∀ V : Set X, IsOpen V → f j.castSucc ⊆ V →
      V ⊆ f j.succ → V = f j.castSucc ∨ V = f j.succ) :
    {c : OpenChain X (f 0) (f ⟨m, Nat.lt_succ_self m⟩) // c.len ≤ m} := by
  classical
  induction m with
  | zero => exact ⟨OpenChain.refl (hf_open 0), le_rfl⟩
  | succ k ih =>
    let g : Fin (k + 1) → Set X := fun j ↦ f j.castSucc
    have hg_sub : ∀ j : Fin k, g j.castSucc ⊆ g j.succ := fun j ↦ hf_sub j.castSucc
    have hg_cov : ∀ j : Fin k, ∀ V, IsOpen V → g j.castSucc ⊆ V → V ⊆ g j.succ →
        V = g j.castSucc ∨ V = g j.succ := fun j ↦ hf_cov j.castSucc
    obtain ⟨c, hc⟩ := ih g (fun j ↦ hf_open j.castSucc) hg_sub hg_cov
    let j₀ : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
    by_cases hEq : f j₀.castSucc = f j₀.succ
    · refine ⟨{
        len := c.len
        sets := c.sets
        isOpen := c.isOpen
        zero_eq := c.zero_eq
        last_eq := c.last_eq.trans hEq
        ssubset := c.ssubset
        isCover := c.isCover }, Nat.le_succ_of_le hc⟩
    · have hss : f j₀.castSucc ⊂ f j₀.succ :=
        ssubset_iff_subset_ne.mpr ⟨hf_sub j₀, hEq⟩
      let c_step : OpenChain X (f j₀.castSucc) (f j₀.succ) :=
        OpenChain.cons (hf_open j₀.castSucc) hss (hf_cov j₀) (OpenChain.refl (hf_open j₀.succ))
      exact ⟨c.append c_step, by change c.len + 1 ≤ k + 1; omega⟩

private lemma OpenChain.length_le_of_subset [Finite X] {A B₁ B₂ : Set X}
    (c₁ : OpenChain X A B₁) (c₂ : OpenChain X A B₂) (hB : B₁ ⊆ B₂) : c₁.len ≤ c₂.len := by
  classical
  have hstep : ∀ j : Fin c₁.len,
      ∃ a, a ∈ c₁.sets j.succ ∧ a ∉ c₁.sets j.castSucc :=
    fun j ↦ Set.exists_of_ssubset (c₁.ssubset j)
  choose b hb_succ hb_notCast using hstep
  have hmem_c2 : ∀ j : Fin c₁.len, ∃ l : Fin c₂.len,
      b j ∈ c₂.sets l.succ ∧ b j ∉ c₂.sets l.castSucc := by
    intro j
    have hb_top : b j ∈ c₂.sets ⟨c₂.len, Nat.lt_succ_self c₂.len⟩ := by
      rw [c₂.last_eq]; apply hB; rw [← c₁.last_eq]
      exact c₁.subset (Fin.le_last j.succ) (hb_succ j)
    have hb_bot : b j ∉ c₂.sets 0 := by
      rw [c₂.zero_eq, ← c₁.zero_eq]
      intro hmem
      exact hb_notCast j (c₁.subset (Fin.zero_le j.castSucc) hmem)
    by_contra hnone
    push Not at hnone
    have hall : ∀ l : ℕ, (hl : l < c₂.len + 1) → b j ∉ c₂.sets ⟨l, hl⟩ := by
      intro l
      induction l with
      | zero => intro _; exact hb_bot
      | succ m ihm =>
        intro hm
        have hm' : m < c₂.len := Nat.lt_of_succ_lt_succ hm
        exact fun hmem ↦ ihm (Nat.lt_succ_of_lt hm') (hnone ⟨m, hm'⟩ hmem)
    exact hall c₂.len (Nat.lt_succ_self c₂.len) hb_top
  choose φ hφ_succ hφ_notCast using hmem_c2
  have hφ_inj : Function.Injective φ := by
    have hlt_contra : ∀ j₁ j₂ : Fin c₁.len, j₁ < j₂ → φ j₁ = φ j₂ → False := by
      intro j₁ j₂ hlt hφeq
      let l := φ j₁
      have hbj1_succ : b j₁ ∈ c₂.sets l.succ := hφ_succ j₁
      have hbj1_not : b j₁ ∉ c₂.sets l.castSucc := hφ_notCast j₁
      have hbj2_succ : b j₂ ∈ c₂.sets l.succ := by
        dsimp [l]; rw [hφeq]; exact hφ_succ j₂
      have hbj2_not : b j₂ ∉ c₂.sets l.castSucc := by
        dsimp [l]; rw [hφeq]; exact hφ_notCast j₂
      have hsub_j : j₁.succ ≤ j₂.castSucc := hlt
      have hbj1_j2 : b j₁ ∈ c₁.sets j₂.castSucc := c₁.subset hsub_j (hb_succ j₁)
      have hker_j2 : nhdsKer {b j₁} ⊆ c₁.sets j₂.castSucc :=
        nhdsKer_minimal (singleton_subset_iff.mpr hbj1_j2) (c₁.isOpen j₂.castSucc)
      have hbj2_not_ker : b j₂ ∉ nhdsKer {b j₁} := fun h ↦ hb_notCast j₂ (hker_j2 h)
      let V := c₂.sets l.castSucc ∪ nhdsKer {b j₁}
      have hV_open : IsOpen V := (c₂.isOpen l.castSucc).union isOpen_nhdsKer
      have hV_sub : V ⊆ c₂.sets l.succ :=
        union_subset (c₂.ssubset l).subset
          (nhdsKer_minimal (singleton_subset_iff.mpr hbj1_succ) (c₂.isOpen l.succ))
      rcases c₂.isCover l V hV_open subset_union_left hV_sub with hEq | hEq
      · apply hbj1_not; rw [← hEq]
        exact subset_union_right (subset_nhdsKer (mem_singleton (b j₁)))
      · apply hbj2_not_ker
        have hmemV : b j₂ ∈ V := hEq.symm ▸ hbj2_succ
        exact hmemV.resolve_left hbj2_not
    intro j₁ j₂ hφeq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hlt_contra j₁ j₂ hlt hφeq
    · exact hlt_contra j₂ j₁ hlt hφeq.symm
  have hle := Fintype.card_le_of_injective φ hφ_inj
  simpa using hle

private lemma OpenChain.length_lt_of_ssubset [Finite X] {A B₁ B₂ : Set X}
    (c₁ : OpenChain X A B₁) (c₂ : OpenChain X A B₂) (hB : B₁ ⊂ B₂) : c₁.len < c₂.len := by
  have hB1_open : IsOpen B₁ := c₁.last_eq ▸ c₁.isOpen ⟨c₁.len, Nat.lt_succ_self c₁.len⟩
  have hB2_open : IsOpen B₂ := c₂.last_eq ▸ c₂.isOpen ⟨c₂.len, Nat.lt_succ_self c₂.len⟩
  obtain ⟨c_tail⟩ := OpenChain.exists_of_subset hB2_open _ B₁ hB1_open hB.subset rfl
  have htail_pos : 0 < c_tail.len := by
    by_contra h0
    have h0' : c_tail.len = 0 := Nat.eq_zero_of_not_pos h0
    have hEq : B₁ = B₂ := by
      rw [← c_tail.zero_eq]
      have hfin : (0 : Fin (c_tail.len + 1)) = ⟨c_tail.len, Nat.lt_succ_self c_tail.len⟩ :=
        Fin.ext h0'.symm
      rw [hfin, c_tail.last_eq]
    exact hB.ne hEq
  have hle := (c₁.append c_tail).length_le_of_subset c₂ Subset.rfl
  change c₁.len + c_tail.len ≤ c₂.len at hle
  omega

/-- Every finite topological space admits a maximal nested sequence of open sets around any
point `x`. -/
theorem exists_nestedOpenSeq [Finite X] (x : X) : Nonempty (NestedOpenSeq X x) := by
  obtain ⟨c⟩ := OpenChain.exists_of_subset isOpen_univ _ (nhdsKer {x}) isOpen_nhdsKer
    (subset_univ _) rfl
  exact ⟨c.toNestedOpenSeq⟩

/-- For any open superset `A` of `nhdsKer {x}`, there exists a maximal nested sequence of open sets
around `x` containing `A` as one of its terms. -/
theorem exists_nestedOpenSeq_eq_of_isOpen [Finite X] {x : X} {A : Set X}
    (hA : IsOpen A) (hxA : nhdsKer {x} ⊆ A) :
    ∃ (seq : NestedOpenSeq X x) (k : Fin (seq.len + 1)), seq.sets k = A := by
  obtain ⟨c₁⟩ := OpenChain.exists_of_subset hA _ (nhdsKer {x}) isOpen_nhdsKer hxA rfl
  obtain ⟨c₂⟩ := OpenChain.exists_of_subset isOpen_univ _ A hA (subset_univ A) rfl
  refine ⟨(c₁.append c₂).toNestedOpenSeq, ⟨c₁.len, by change c₁.len < c₁.len + c₂.len + 1; omega⟩,
    ?_⟩
  exact OpenChain.append_mid c₁ c₂

/-- In a finite topological space, every maximal nested open sequence around `x` has length
strictly less than `Nat.card X`. -/
theorem NestedOpenSeq.len_lt_card [Finite X] {x : X} (seq : NestedOpenSeq X x) :
    seq.len < Nat.card X := by
  have hstep : ∀ m : ℕ, (hm : m < seq.len + 1) → m + 1 ≤ (seq.sets ⟨m, hm⟩).ncard := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [Nat.zero_add]
      exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨x, seq.mem_self 0⟩
    | succ k ih =>
      intro hk
      have hk_len : k < seq.len := Nat.lt_of_succ_lt_succ hk
      have ihk := ih (Nat.lt_succ_of_lt hk_len)
      have hlt : (seq.sets ⟨k, Nat.lt_succ_of_lt hk_len⟩).ncard < (seq.sets ⟨k + 1, hk⟩).ncard :=
        Set.ncard_lt_ncard (seq.ssubset ⟨k, hk_len⟩) (Set.toFinite _)
      omega
  have htop := hstep seq.len (Nat.lt_succ_self seq.len)
  rw [seq.last_eq, Set.ncard_univ] at htop
  omega

end NestedOpenSeq

/-! ### Furtherness Function and Cardinality Bounds -/

section FurthernessDef

variable {X : Type*} [TopologicalSpace X]

/-- The $\mathbb{N}$-valued furtherness $\Psi(x, y)$ of `x` from `y`, defined as the smallest
index $k$ such that $y \in U_k$ for some maximal nested open sequence $(U_j)$ around `x`. -/
@[expose] noncomputable def furthernessNat (x y : X) : ℕ :=
  sInf {k : ℕ | ∃ (seq : NestedOpenSeq X x) (hk : k < seq.len + 1), y ∈ seq.sets ⟨k, hk⟩}

/-- Definitional unfolding of `furthernessNat`. -/
lemma furthernessNat_def (x y : X) :
    furthernessNat x y =
      sInf {k : ℕ | ∃ (seq : NestedOpenSeq X x) (hk : k < seq.len + 1), y ∈ seq.sets ⟨k, hk⟩} :=
  rfl

/-- The $\mathbb{R}$-valued furtherness function $\Psi(x, y)$ of `x` from `y`. -/
@[expose] noncomputable def furtherness (x y : X) : ℝ := (furthernessNat x y : ℝ)

/-- Definitional unfolding of `furtherness`. -/
lemma furtherness_def (x y : X) : furtherness x y = (furthernessNat x y : ℝ) := rfl

@[simp]
lemma furtherness_nonneg (x y : X) : 0 ≤ furtherness x y := Nat.cast_nonneg _

@[simp, grind =]
lemma furtherness_eq_zero_iff {x y : X} : furtherness x y = 0 ↔ furthernessNat x y = 0 :=
  Nat.cast_eq_zero

/-- Upper bound on `furthernessNat x y` from membership in the `k`-th set of a sequence around
`x`. -/
theorem furthernessNat_le_of_mem {x y : X} (seq : NestedOpenSeq X x) {k : Fin (seq.len + 1)}
    (hy : y ∈ seq.sets k) : furthernessNat x y ≤ k.val :=
  Nat.sInf_le ⟨seq, k.isLt, hy⟩

/-- Every finite space attains `furthernessNat x y` at some maximal nested open sequence around
`x`. -/
theorem exists_nestedOpenSeq_mem_furthernessNat [Finite X] (x y : X) :
    ∃ (seq : NestedOpenSeq X x) (hk : furthernessNat x y < seq.len + 1),
      y ∈ seq.sets ⟨furthernessNat x y, hk⟩ := by
  obtain ⟨seq₀⟩ := exists_nestedOpenSeq x
  have hne : {k : ℕ | ∃ (seq : NestedOpenSeq X x) (hk : k < seq.len + 1),
      y ∈ seq.sets ⟨k, hk⟩}.Nonempty :=
    ⟨seq₀.len, seq₀, Nat.lt_succ_self seq₀.len, by rw [seq₀.last_eq]; trivial⟩
  exact Nat.sInf_mem hne

/-- If `furthernessNat x y = k`, then some maximal nested open sequence around `x` contains `y`
at step `k`. -/
theorem exists_nestedOpenSeq_mem_of_furthernessNat_eq [Finite X] {x y : X} {k : ℕ}
    (hk : furthernessNat x y = k) :
    ∃ (seq : NestedOpenSeq X x) (hkl : k < seq.len + 1), y ∈ seq.sets ⟨k, hkl⟩ := by
  obtain ⟨seq, hkl, hy⟩ := exists_nestedOpenSeq_mem_furthernessNat x y
  subst hk
  exact ⟨seq, hkl, hy⟩

/-- Characterization of `furthernessNat x y ≤ k` in terms of maximal nested open sequences. -/
theorem furthernessNat_le_iff [Finite X] {x y : X} {k : ℕ} :
    furthernessNat x y ≤ k ↔
      ∃ (seq : NestedOpenSeq X x) (j : Fin (seq.len + 1)), j.val ≤ k ∧ y ∈ seq.sets j := by
  refine ⟨fun h ↦ ?_, fun ⟨s, j, hjk, hy⟩ ↦ (furthernessNat_le_of_mem s hy).trans hjk⟩
  obtain ⟨s, hlt, hy⟩ := exists_nestedOpenSeq_mem_furthernessNat x y
  exact ⟨s, ⟨furthernessNat x y, hlt⟩, h, hy⟩

/-- Characterization of `furthernessNat x y = k`. -/
theorem furthernessNat_eq_iff [Finite X] {x y : X} {k : ℕ} :
    furthernessNat x y = k ↔
      (∃ (seq : NestedOpenSeq X x) (hk : k < seq.len + 1), y ∈ seq.sets ⟨k, hk⟩) ∧
        ∀ (seq : NestedOpenSeq X x) (j : Fin (seq.len + 1)), y ∈ seq.sets j → k ≤ j.val := by
  refine ⟨fun hk ↦ ⟨exists_nestedOpenSeq_mem_of_furthernessNat_eq hk, fun s j hy ↦
    hk ▸ furthernessNat_le_of_mem s hy⟩, fun ⟨⟨s, hkl, hy⟩, hmin⟩ ↦ ?_⟩
  exact le_antisymm (furthernessNat_le_of_mem s (k := ⟨k, hkl⟩) hy)
    (let ⟨s', hk', hy'⟩ := exists_nestedOpenSeq_mem_furthernessNat x y
     hmin s' ⟨furthernessNat x y, hk'⟩ hy')

/-- No sequence around `x` reaches `y` strictly before `furthernessNat x y`. -/
theorem notMem_of_lt_furthernessNat {x y : X} (seq : NestedOpenSeq X x) {j : Fin (seq.len + 1)}
    (hj : j.val < furthernessNat x y) : y ∉ seq.sets j :=
  fun hy ↦ absurd (furthernessNat_le_of_mem seq hy) (not_le_of_gt hj)

variable [Finite X]

/-- The furtherness of any point from itself is `0` ($\mathbb{N}$-valued). -/
@[simp]
theorem furthernessNat_self (x : X) : furthernessNat x x = 0 := by
  obtain ⟨seq⟩ := exists_nestedOpenSeq x
  exact Nat.eq_zero_of_le_zero (furthernessNat_le_of_mem seq (k := 0) (seq.mem_self 0))

/-- The furtherness of any point from itself is `0` ($\mathbb{R}$-valued). -/
@[simp]
theorem furtherness_self (x : X) : furtherness x x = 0 := by
  rw [furtherness_def, furthernessNat_self, Nat.cast_zero]

/-- In a finite space, `furthernessNat x y < (Set.univ : Set X).ncard`. -/
theorem furthernessNat_lt_ncard (x y : X) : furthernessNat x y < (Set.univ : Set X).ncard := by
  obtain ⟨seq⟩ := exists_nestedOpenSeq x
  have hle : furthernessNat x y ≤ seq.len :=
    furthernessNat_le_of_mem seq (k := ⟨seq.len, Nat.lt_succ_self seq.len⟩)
      (by rw [seq.last_eq]; trivial)
  rw [Set.ncard_univ]
  exact hle.trans_lt seq.len_lt_card

/-- In a finite space, `furthernessNat x y ≤ Nat.card X - 1`. -/
theorem furthernessNat_le_card_sub_one (x y : X) : furthernessNat x y ≤ Nat.card X - 1 := by
  have hlt := furthernessNat_lt_ncard x y
  rw [Set.ncard_univ] at hlt
  exact Nat.le_sub_one_of_lt hlt

end FurthernessDef

/-! ### Minimal Open Sets, $T_0$ Separation, and Open Singletons -/

section MinimalOpenAndT0

variable {X : Type*} [TopologicalSpace X] [Finite X]

/-- Membership characterization of the minimal open neighborhood: `y ∈ nhdsKer {x}` if and only
if `furthernessNat x y = 0`. -/
theorem mem_nhdsKer_singleton_iff_furthernessNat_eq_zero {x y : X} :
    y ∈ nhdsKer {x} ↔ furthernessNat x y = 0 := by
  refine ⟨fun hy ↦ ?_, fun h0 ↦ ?_⟩
  · obtain ⟨seq⟩ := exists_nestedOpenSeq x
    have hy0 : y ∈ seq.sets 0 := seq.zero_eq ▸ hy
    exact Nat.eq_zero_of_le_zero (furthernessNat_le_of_mem seq (k := 0) hy0)
  · obtain ⟨seq, hlt, hy⟩ := exists_nestedOpenSeq_mem_of_furthernessNat_eq h0
    have hzero : (⟨0, hlt⟩ : Fin (seq.len + 1)) = 0 := Fin.ext rfl
    rwa [hzero, seq.zero_eq] at hy

/-- Membership in `nhdsKer {x}` in terms of `furtherness`. -/
theorem mem_nhdsKer_singleton_iff_furtherness_eq_zero {x y : X} :
    y ∈ nhdsKer {x} ↔ furtherness x y = 0 := by
  rw [mem_nhdsKer_singleton_iff_furthernessNat_eq_zero, furtherness_eq_zero_iff]

/-- If `furthernessNat x y = 0`, then `nhdsKer {y} ⊆ nhdsKer {x}`. -/
theorem nhdsKer_subset_of_furthernessNat_eq_zero {x y : X} (h : furthernessNat x y = 0) :
    nhdsKer {y} ⊆ nhdsKer {x} :=
  nhdsKer_minimal (singleton_subset_iff.mpr
    (mem_nhdsKer_singleton_iff_furthernessNat_eq_zero.mpr h)) isOpen_nhdsKer

/-- The smallest open set containing `x` is `{y : X | furtherness x y = 0}`. -/
theorem nhdsKer_singleton_eq_setOf_furtherness_eq_zero (x : X) :
    nhdsKer {x} = {y : X | furtherness x y = 0} := by
  ext y; exact mem_nhdsKer_singleton_iff_furtherness_eq_zero

/-- The $\mathbb{N}$-valued minimal open set characterization:
`nhdsKer {x} = {y : X | furthernessNat x y = 0}`. -/
theorem nhdsKer_singleton_eq_setOf_furthernessNat_eq_zero (x : X) :
    nhdsKer {x} = {y : X | furthernessNat x y = 0} := by
  ext y; exact mem_nhdsKer_singleton_iff_furthernessNat_eq_zero

/-- A singleton `{a}` is open in a finite space iff `furtherness a b ≠ 0` for all `b ≠ a`. -/
theorem isOpen_singleton_iff_furtherness_ne_zero (a : X) :
    IsOpen ({a} : Set X) ↔ ∀ b ∈ ({a}ᶜ : Set X), furtherness a b ≠ 0 := by
  rw [← nhdsKer_subset_iff_isOpen]
  refine ⟨fun hsub b hb h0 ↦ hb (hsub (mem_nhdsKer_singleton_iff_furtherness_eq_zero.mpr h0)),
    fun hne b hb ↦ ?_⟩
  by_contra hba
  exact hne b hba (mem_nhdsKer_singleton_iff_furtherness_eq_zero.mp hb)

/-- In a finite $T_0$ space, `furthernessNat x y = 0` and `furthernessNat y x = 0` imply `x = y`.
-/
theorem eq_of_furthernessNat_eq_zero [T0Space X] {x y : X}
    (hxy : furthernessNat x y = 0) (hyx : furthernessNat y x = 0) : x = y := by
  have hy_mem : y ∈ nhdsKer {x} := mem_nhdsKer_singleton_iff_furthernessNat_eq_zero.mpr hxy
  have hx_mem : x ∈ nhdsKer {y} := mem_nhdsKer_singleton_iff_furthernessNat_eq_zero.mpr hyx
  rw [mem_nhdsKer_singleton] at hy_mem hx_mem
  exact (hx_mem.antisymm hy_mem).eq

/-- In a finite $T_0$ space, `furtherness x y = 0` and `furtherness y x = 0` imply `x = y`. -/
theorem eq_of_furtherness_eq_zero [T0Space X] {x y : X}
    (hxy : furtherness x y = 0) (hyx : furtherness y x = 0) : x = y :=
  eq_of_furthernessNat_eq_zero (furtherness_eq_zero_iff.mp hxy) (furtherness_eq_zero_iff.mp hyx)

/-- A finite space is $T_0$ iff mutual zero furtherness characterizes equality. -/
theorem t0Space_iff_furtherness_eq_zero_iff :
    T0Space X ↔ ∀ x y : X, (furtherness x y = 0 ∧ furtherness y x = 0 ↔ x = y) := by
  refine ⟨fun hT0 x y ↦ ⟨fun ⟨hxy, hyx⟩ ↦ eq_of_furtherness_eq_zero hxy hyx,
    fun h ↦ h ▸ ⟨furtherness_self x, furtherness_self x⟩⟩, fun h ↦ ⟨fun x y hxy ↦ ?_⟩⟩
  have hspec1 : x ⤳ y := hxy.specializes
  have hspec2 : y ⤳ x := hxy.symm.specializes
  rw [← mem_nhdsKer_singleton, mem_nhdsKer_singleton_iff_furtherness_eq_zero] at hspec1 hspec2
  exact (h x y).mp ⟨hspec2, hspec1⟩

end MinimalOpenAndT0

section

variable {X : Type*} [TopologicalSpace X]

/-- The smallest open set containing `{x, y}` is `nhdsKer {x} ∪ nhdsKer {y}`. -/
theorem nhdsKer_pair_eq_union (x y : X) : nhdsKer ({x, y} : Set X) = nhdsKer {x} ∪ nhdsKer {y} := by
  rw [← singleton_union, nhdsKer_union]

/-- The smallest open set containing `A` is the union of `nhdsKer {a}` over `a ∈ A`. -/
theorem nhdsKer_eq_biUnion (A : Set X) : nhdsKer A = ⋃ a ∈ A, nhdsKer {a} := by
  conv_lhs => rw [← biUnion_of_singleton A]
  exact nhdsKer_biUnion A fun a ↦ {a}

end

/-! ### Minimal-Length Chains and Uniqueness of $U_k = U_{x, y}$ -/

section MinimalChain

variable {X : Type*} [TopologicalSpace X] [Finite X]

/-- If `furthernessNat x y = k`, then there exists a maximal nested open sequence around `x` whose
`k`-th term is `nhdsKer {x} ∪ nhdsKer {y}`. -/
theorem exists_nestedOpenSeq_eq_nhdsKer_pair {x y : X} {k : ℕ}
    (hk : furthernessNat x y = k) :
    ∃ (seq : NestedOpenSeq X x) (hkl : k < seq.len + 1),
      seq.sets ⟨k, hkl⟩ = nhdsKer {x} ∪ nhdsKer {y} := by
  obtain ⟨V, hkV, hyV⟩ := exists_nestedOpenSeq_mem_of_furthernessNat_eq hk
  have hopen : IsOpen (nhdsKer {x} ∪ nhdsKer {y}) := isOpen_nhdsKer.union isOpen_nhdsKer
  obtain ⟨W, p, hWp⟩ := exists_nestedOpenSeq_eq_of_isOpen hopen subset_union_left
  have hyp : y ∈ W.sets p := hWp ▸ subset_union_right (subset_nhdsKer (mem_singleton y))
  have hkp : k ≤ p.val := hk ▸ furthernessNat_le_of_mem W hyp
  have hsub : W.sets p ⊆ V.sets ⟨k, hkV⟩ := by
    rw [hWp]
    exact union_subset (V.nhdsKer_singleton_subset ⟨k, hkV⟩)
      (nhdsKer_minimal (singleton_subset_iff.mpr hyV) (V.isOpen ⟨k, hkV⟩))
  have hpk : p.val ≤ k :=
    (W.toOpenChain.prefix p.isLt).length_le_of_subset (V.toOpenChain.prefix hkV) hsub
  have heq_kp : p.val = k := le_antisymm hpk hkp
  refine ⟨W, heq_kp ▸ p.isLt, ?_⟩
  convert hWp using 2
  exact Fin.ext heq_kp.symm

/-- Uniqueness of the minimal-length open set: if `furthernessNat x y = k` and
`y ∈ seq.sets ⟨k, hkl⟩` for a maximal nested open sequence `seq` around `x`, then
`seq.sets ⟨k, hkl⟩ = nhdsKer {x} ∪ nhdsKer {y}`. -/
theorem nestedOpenSeq_eq_nhdsKer_pair_of_mem {x y : X} {k : ℕ}
    (hk : furthernessNat x y = k) (seq : NestedOpenSeq X x) (hkl : k < seq.len + 1)
    (hy : y ∈ seq.sets ⟨k, hkl⟩) :
    seq.sets ⟨k, hkl⟩ = nhdsKer {x} ∪ nhdsKer {y} := by
  have hsub : nhdsKer {x} ∪ nhdsKer {y} ⊆ seq.sets ⟨k, hkl⟩ :=
    union_subset (seq.nhdsKer_singleton_subset ⟨k, hkl⟩)
      (nhdsKer_minimal (singleton_subset_iff.mpr hy) (seq.isOpen ⟨k, hkl⟩))
  by_contra hne
  have hss : nhdsKer {x} ∪ nhdsKer {y} ⊂ seq.sets ⟨k, hkl⟩ :=
    ssubset_iff_subset_ne.mpr ⟨hsub, fun hEq ↦ hne hEq.symm⟩
  obtain ⟨W, hkW, hW_eq⟩ := exists_nestedOpenSeq_eq_nhdsKer_pair hk
  let W_pre := (W.toOpenChain.prefix hkW).castEndpoints rfl hW_eq
  have hlt := W_pre.length_lt_of_ssubset (seq.toOpenChain.prefix hkl) hss
  exact lt_irrefl k hlt

end MinimalChain

/-! ### Triangle Inequality and Quasi-Metric Structure -/

section QuasiMetric

variable {X : Type*} [TopologicalSpace X] [Finite X]

/-- The $\mathbb{N}$-valued furtherness function satisfies the directed triangle inequality
`furthernessNat x y ≤ furthernessNat x z + furthernessNat z y`. -/
theorem furthernessNat_triangle (x y z : X) :
    furthernessNat x y ≤ furthernessNat x z + furthernessNat z y := by
  set q := furthernessNat x z
  set r := furthernessNat z y
  obtain ⟨V, hqV, hVq⟩ := exists_nestedOpenSeq_eq_nhdsKer_pair (rfl : furthernessNat x z = q)
  obtain ⟨W, hrW, hWr⟩ := exists_nestedOpenSeq_eq_nhdsKer_pair (rfl : furthernessNat z y = r)
  let V_head : OpenChain X (nhdsKer {x}) (nhdsKer {x} ∪ nhdsKer {z}) :=
    (V.toOpenChain.prefix hqV).castEndpoints rfl hVq
  let f : Fin (r + 1) → Set X := fun j ↦ nhdsKer {x} ∪ W.sets ⟨j.val, by omega⟩
  have hf_open : ∀ j, IsOpen (f j) := fun j ↦ isOpen_nhdsKer.union (W.isOpen _)
  have hf_sub : ∀ j : Fin r, f j.castSucc ⊆ f j.succ := fun j ↦
    union_subset_union_right _ (W.ssubset ⟨j.val, by omega⟩).subset
  have hf_cov : ∀ j : Fin r, ∀ S : Set X, IsOpen S → f j.castSucc ⊆ S →
      S ⊆ f j.succ → S = f j.castSucc ∨ S = f j.succ := by
    intro j S hS h1 h2
    let jW : Fin W.len := ⟨j.val, by omega⟩
    have hS_open : IsOpen (S ∩ W.sets jW.succ) := hS.inter (W.isOpen jW.succ)
    have hS_sub1 : W.sets jW.castSucc ⊆ S ∩ W.sets jW.succ :=
      subset_inter (subset_union_right.trans h1) (W.ssubset jW).subset
    rcases W.isCover jW _ hS_open hS_sub1 inter_subset_right with hEq | hEq
    · refine Or.inl (Subset.antisymm (fun u hu ↦ ?_) h1)
      rcases h2 hu with hux | huW
      · exact Or.inl hux
      · exact Or.inr (hEq ▸ ⟨hu, huW⟩)
    · refine Or.inr (Subset.antisymm h2 (union_subset (subset_union_left.trans h1) ?_))
      exact hEq ▸ inter_subset_left
  obtain ⟨W_comp, hW_len⟩ := OpenChain.ofWeak f hf_open hf_sub hf_cov
  let B := nhdsKer {x} ∪ (nhdsKer {z} ∪ nhdsKer {y})
  have hf0 : f 0 = nhdsKer {x} ∪ nhdsKer {z} := by
    change nhdsKer {x} ∪ W.sets 0 = _
    rw [W.zero_eq]
  have hfr : f ⟨r, Nat.lt_succ_self r⟩ = B := by
    change nhdsKer {x} ∪ W.sets ⟨r, hrW⟩ = _
    rw [hWr]
  let W_mid : OpenChain X (nhdsKer {x} ∪ nhdsKer {z}) B := W_comp.castEndpoints hf0 hfr
  obtain ⟨tail⟩ := OpenChain.exists_of_subset isOpen_univ _ B
    (isOpen_nhdsKer.union (isOpen_nhdsKer.union isOpen_nhdsKer)) (subset_univ B) rfl
  let c_mid := V_head.append W_mid
  let seq := (c_mid.append tail).toNestedOpenSeq
  have hmid : seq.sets ⟨c_mid.len, by change c_mid.len < c_mid.len + tail.len + 1; omega⟩ = B :=
    OpenChain.append_mid c_mid tail
  have hyB : y ∈ B := Or.inr (Or.inr (subset_nhdsKer (mem_singleton y)))
  have hle : furthernessNat x y ≤ c_mid.len :=
    furthernessNat_le_of_mem seq (hmid.symm ▸ hyB)
  have hlen : c_mid.len = q + W_comp.len := rfl
  omega

/-- The $\mathbb{R}$-valued furtherness function satisfies the directed triangle inequality
`furtherness x y ≤ furtherness x z + furtherness z y`. -/
theorem furtherness_triangle (x y z : X) :
    furtherness x y ≤ furtherness x z + furtherness z y := by
  simp only [furtherness_def]
  exact_mod_cast furthernessNat_triangle x y z

end QuasiMetric

/-- On any finite topological space `X`, `furtherness` is a quasi-pseudometric
(`QuasiUniformity.IsQuasiPseudometric`). -/
theorem isQuasiPseudometric_furtherness (X : Type*) [TopologicalSpace X] [Finite X] :
    QuasiUniformity.IsQuasiPseudometric (furtherness (X := X)) :=
  ⟨⟨fun x y ↦ furtherness_nonneg x y, fun x ↦ furtherness_self x⟩,
    fun x y z ↦ furtherness_triangle x z y⟩

/-- On any finite $T_0$ space `X`, `furtherness` is a $T_0$-quasi-metric
(`Metric.IsT0QuasiMetric`). -/
theorem isT0QuasiMetric_furtherness (X : Type*) [TopologicalSpace X] [Finite X] [T0Space X] :
    Metric.IsT0QuasiMetric (furtherness (X := X)) where
  isQuasiPseudometric := isQuasiPseudometric_furtherness X
  eq_of_eq_zero _ _ hxy hyx := eq_of_furtherness_eq_zero hxy hyx

/-- Scoped `Metric.IsT0QuasiMetric` instance for `furtherness` on finite $T_0$ spaces. -/
scoped instance instIsT0QuasiMetricFurtherness (X : Type*) [TopologicalSpace X] [Finite X]
    [T0Space X] : Metric.IsT0QuasiMetric (furtherness (X := X)) :=
  isT0QuasiMetric_furtherness X

/-! ### Finite $T_0$ Spaces and the Minimal-Open-Set Difference Formula -/

section FiniteT0Formula

variable {X : Type*} [TopologicalSpace X] [Finite X]

/-- In a finite $T_0$ space, distinct points have distinct minimal open neighborhoods:
`x ≠ y → nhdsKer {x} ≠ nhdsKer {y}`. -/
theorem nhdsKer_singleton_ne_of_ne [T0Space X] {x y : X} (hxy : x ≠ y) :
    nhdsKer {x} ≠ nhdsKer {y} := by
  intro hEq
  have h1 : furthernessNat x y = 0 :=
    mem_nhdsKer_singleton_iff_furthernessNat_eq_zero.mp
      (hEq ▸ subset_nhdsKer (mem_singleton y))
  have h2 : furthernessNat y x = 0 :=
    mem_nhdsKer_singleton_iff_furthernessNat_eq_zero.mp
      (hEq.symm ▸ subset_nhdsKer (mem_singleton x))
  exact hxy (eq_of_furthernessNat_eq_zero h1 h2)

/-- In a finite $T_0$ space, each covering step in a maximal nested sequence around `x` adds
exactly one point: `(seq.sets j.succ \ seq.sets j.castSucc).ncard = 1`. -/
theorem NestedOpenSeq.ncard_sdiff_eq_one_of_t0 [T0Space X] {x : X}
    (seq : NestedOpenSeq X x) (j : Fin seq.len) :
    (seq.sets j.succ \ seq.sets j.castSucc).ncard = 1 := by
  rw [Set.ncard_eq_one]
  obtain ⟨p, hp_succ, hp_not⟩ := Set.exists_of_ssubset (seq.ssubset j)
  have hstep : ∀ a b : X, a ∈ seq.sets j.succ → a ∉ seq.sets j.castSucc →
      b ∈ seq.sets j.succ → b ∉ seq.sets j.castSucc → b ∉ nhdsKer {a} → False := by
    intro a b ha_succ ha_not hb_succ hb_not hb_not_ker
    let V := seq.sets j.castSucc ∪ nhdsKer {a}
    have hV_open : IsOpen V := (seq.isOpen j.castSucc).union isOpen_nhdsKer
    have hV_sub : V ⊆ seq.sets j.succ :=
      union_subset (seq.ssubset j).subset
        (nhdsKer_minimal (singleton_subset_iff.mpr ha_succ) (seq.isOpen j.succ))
    rcases seq.isCover j V hV_open subset_union_left hV_sub with hEq | hEq
    · apply ha_not; rw [← hEq]; exact subset_union_right (subset_nhdsKer (mem_singleton a))
    · apply hb_not_ker
      have hbV : b ∈ V := hEq.symm ▸ hb_succ
      exact hbV.resolve_left hb_not
  refine ⟨p, Subset.antisymm (fun q ⟨hq_succ, hq_not⟩ ↦ ?_) ?_⟩
  · by_contra hqp
    have hneq : p ≠ q := fun h ↦ hqp h.symm
    have hnot_both : ¬ (q ∈ nhdsKer {p} ∧ p ∈ nhdsKer {q}) := by
      rintro ⟨hqp', hpq'⟩
      rw [mem_nhdsKer_singleton] at hqp' hpq'
      exact hneq (hpq'.antisymm hqp').eq
    by_cases hq_ker : q ∈ nhdsKer {p}
    · have hp_not_ker : p ∉ nhdsKer {q} := fun hp_ker ↦ hnot_both ⟨hq_ker, hp_ker⟩
      exact hstep q p hq_succ hq_not hp_succ hp_not hp_not_ker
    · exact hstep p q hp_succ hp_not hq_succ hq_not hq_ker
  · exact Set.singleton_subset_iff.mpr ⟨hp_succ, hp_not⟩

/-- In a finite $T_0$ space, `(seq.sets j.succ).ncard = (seq.sets j.castSucc).ncard + 1`. -/
theorem NestedOpenSeq.ncard_succ_eq_of_t0 [T0Space X] {x : X}
    (seq : NestedOpenSeq X x) (j : Fin seq.len) :
    (seq.sets j.succ).ncard = (seq.sets j.castSucc).ncard + 1 := by
  have hadd := Set.ncard_sdiff_add_ncard_of_subset (seq.ssubset j).subset
    (Set.toFinite (seq.sets j.succ))
  rw [seq.ncard_sdiff_eq_one_of_t0 j] at hadd
  omega

/-- In a finite $T_0$ space, `furthernessNat x y = (nhdsKer {y} \ nhdsKer {x}).ncard`. -/
theorem furthernessNat_eq_ncard_sdiff_of_t0 [T0Space X] (x y : X) :
    furthernessNat x y = (nhdsKer {y} \ nhdsKer {x}).ncard := by
  set k := furthernessNat x y
  obtain ⟨seq, hk, hseq⟩ := exists_nestedOpenSeq_eq_nhdsKer_pair (rfl : furthernessNat x y = k)
  have hstep : ∀ m : ℕ, (hm : m < seq.len + 1) →
      (seq.sets ⟨m, hm⟩).ncard = (seq.sets 0).ncard + m := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn
      have hn_len : n < seq.len := Nat.lt_of_succ_lt_succ hn
      have ihn := ih (Nat.lt_succ_of_lt hn_len)
      have hsucc := seq.ncard_succ_eq_of_t0 ⟨n, hn_len⟩
      change (seq.sets ⟨n + 1, hn⟩).ncard = (seq.sets ⟨n, Nat.lt_succ_of_lt hn_len⟩).ncard + 1
        at hsucc
      omega
  have hk_card := hstep k hk
  rw [hseq, seq.zero_eq] at hk_card
  have hdiff := Set.ncard_sdiff_add_ncard (nhdsKer {y}) (nhdsKer {x})
  rw [union_comm, hk_card] at hdiff
  omega

/-- In a finite $T_0$ space, `furtherness x y = ((nhdsKer {y} \ nhdsKer {x}).ncard : ℝ)`. -/
theorem furtherness_eq_ncard_sdiff_of_t0 [T0Space X] (x y : X) :
    furtherness x y = ((nhdsKer {y} \ nhdsKer {x}).ncard : ℝ) := by
  rw [furtherness_def, furthernessNat_eq_ncard_sdiff_of_t0]

end FiniteT0Formula

/-! ### Examples: Indiscrete, Discrete, Three-Point, and Four-Point Spaces -/

section Examples

section IndiscreteAndDiscrete

variable {X : Type*} [TopologicalSpace X] [Finite X]

/-- In a finite indiscrete space, `furthernessNat x y = 0` for all `x, y`. -/
theorem furthernessNat_eq_zero_of_indiscrete [IndiscreteTopology X] (x y : X) :
    furthernessNat x y = 0 := by
  rw [← mem_nhdsKer_singleton_iff_furthernessNat_eq_zero, mem_nhdsKer_singleton]
  exact ((IndiscreteTopology.nhds_eq y).trans (IndiscreteTopology.nhds_eq x).symm).le

/-- In a finite indiscrete space, `furtherness x y = 0` for all `x, y`. -/
theorem furtherness_eq_zero_of_indiscrete [IndiscreteTopology X] (x y : X) :
    furtherness x y = 0 := by
  rw [furtherness_def, furthernessNat_eq_zero_of_indiscrete, Nat.cast_zero]

/-- In a finite discrete space, `furthernessNat x y = 1` whenever `x ≠ y`. -/
theorem furthernessNat_eq_one_of_discrete [DiscreteTopology X] {x y : X} (hxy : x ≠ y) :
    furthernessNat x y = 1 := by
  rw [furthernessNat_eq_ncard_sdiff_of_t0, (isOpen_discrete {y}).nhdsKer_eq,
    (isOpen_discrete {x}).nhdsKer_eq,
    sdiff_singleton_eq_self (Set.mem_singleton_iff.not.mpr hxy), Set.ncard_singleton]

/-- In a finite discrete space, `furtherness x y = 1` whenever `x ≠ y`. -/
theorem furtherness_eq_one_of_discrete [DiscreteTopology X] {x y : X} (hxy : x ≠ y) :
    furtherness x y = 1 := by
  rw [furtherness_def, furthernessNat_eq_one_of_discrete hxy, Nat.cast_one]

/-- On a finite discrete space, `furtherness` is a metric distance function
(`QuasiUniformity.IsMetricDist`). -/
theorem isMetricDist_furtherness_of_discrete [DiscreteTopology X] :
    QuasiUniformity.IsMetricDist (furtherness (X := X)) := by
  refine ⟨⟨isQuasiPseudometric_furtherness X, fun x y ↦ ?_⟩, fun {x y} hxy ↦ ?_⟩
  · rcases eq_or_ne x y with rfl | hne
    · rfl
    · rw [furtherness_eq_one_of_discrete hne, furtherness_eq_one_of_discrete hne.symm]
  · exact eq_of_furtherness_eq_zero hxy (by
      by_contra hyx
      have hne : x ≠ y := fun h ↦ hyx (h ▸ furtherness_self x)
      rw [furtherness_eq_one_of_discrete hne] at hxy
      norm_num at hxy)

end IndiscreteAndDiscrete

namespace Example1

/-- Topology $\mathcal{T} = \{\emptyset, X, \{0, 1\}\}$ on `Fin 3` (modeling $X = \{1, 2, 3\}$
with open set $\{1, 2\}$). -/
@[expose, instance_reducible]
def example1Topology : TopologicalSpace (Fin 3) where
  IsOpen s := (0 ∈ s ↔ 1 ∈ s) ∧ (2 ∈ s → 0 ∈ s ∧ 1 ∈ s)
  isOpen_univ := ⟨by simp, by simp⟩
  isOpen_inter _ _ hs ht :=
    ⟨⟨fun ⟨h0s, h0t⟩ ↦ ⟨hs.1.mp h0s, ht.1.mp h0t⟩,
        fun ⟨h1s, h1t⟩ ↦ ⟨hs.1.mpr h1s, ht.1.mpr h1t⟩⟩,
      fun ⟨h2s, h2t⟩ ↦ ⟨⟨(hs.2 h2s).1, (ht.2 h2t).1⟩, ⟨(hs.2 h2s).2, (ht.2 h2t).2⟩⟩⟩
  isOpen_sUnion _ hS :=
    ⟨⟨fun ⟨s, hs, h0s⟩ ↦ ⟨s, hs, (hS s hs).1.mp h0s⟩,
        fun ⟨s, hs, h1s⟩ ↦ ⟨s, hs, (hS s hs).1.mpr h1s⟩⟩,
      fun ⟨s, hs, h2s⟩ ↦ ⟨⟨s, hs, ((hS s hs).2 h2s).1⟩, ⟨s, hs, ((hS s hs).2 h2s).2⟩⟩⟩

/-- Scoped `TopologicalSpace` instance for `example1Topology` on `Fin 3`. -/
scoped instance instTopologicalSpace : TopologicalSpace (Fin 3) := example1Topology

/-- Explicit enumeration of open sets in `example1Topology`. -/
theorem isOpen_iff {s : Set (Fin 3)} : IsOpen s ↔ s = ∅ ∨ s = Set.univ ∨ s = {0, 1} := by
  have hdef : IsOpen s ↔ (0 ∈ s ↔ 1 ∈ s) ∧ (2 ∈ s → 0 ∈ s ∧ 1 ∈ s) := Iff.rfl
  rw [hdef]
  refine ⟨fun ⟨h01, h2⟩ ↦ ?_, ?_⟩
  · by_cases h2s : 2 ∈ s
    · refine Or.inr (Or.inl (Set.eq_univ_iff_forall.mpr fun x ↦ ?_))
      have hx : x = 0 ∨ x = 1 ∨ x = 2 := by omega
      rcases hx with rfl | rfl | rfl
      · exact (h2 h2s).1
      · exact (h2 h2s).2
      · exact h2s
    · by_cases h0s : 0 ∈ s
      · refine Or.inr (Or.inr (Set.ext fun x ↦ ?_))
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · intro hxs
          by_contra hx01
          push Not at hx01
          have hx2 : x = 2 := by omega
          exact h2s (hx2 ▸ hxs)
        · rintro (rfl | rfl)
          · exact h0s
          · exact h01.mp h0s
      · refine Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun x hxs ↦ ?_)
        by_cases hx0 : x = 0
        · exact h0s (hx0 ▸ hxs)
        · by_cases hx1 : x = 1
          · exact h0s (h01.mpr (hx1 ▸ hxs))
          · have hx2 : x = 2 := by omega
            exact h2s (hx2 ▸ hxs)
  · rintro (rfl | rfl | rfl)
    · exact ⟨by simp, by simp⟩
    · exact ⟨by simp, by simp⟩
    · simp

private lemma nhdsKer_zero : nhdsKer ({0} : Set (Fin 3)) = {0, 1} := by
  refine Subset.antisymm (nhdsKer_minimal (by simp) (isOpen_iff.mpr (Or.inr (Or.inr rfl)))) ?_
  rw [nhdsKer_def]
  refine Set.subset_sInter fun U ⟨hUo, h0U⟩ ↦ ?_
  rcases isOpen_iff.mp hUo with rfl | rfl | rfl
  · exact absurd (h0U (mem_singleton 0)) id
  · exact subset_univ _
  · exact Subset.rfl

private lemma nhdsKer_one : nhdsKer ({1} : Set (Fin 3)) = {0, 1} := by
  refine Subset.antisymm (nhdsKer_minimal (by simp) (isOpen_iff.mpr (Or.inr (Or.inr rfl)))) ?_
  rw [nhdsKer_def]
  refine Set.subset_sInter fun U ⟨hUo, h1U⟩ ↦ ?_
  rcases isOpen_iff.mp hUo with rfl | rfl | rfl
  · exact absurd (h1U (mem_singleton 1)) id
  · exact subset_univ _
  · exact Subset.rfl

private lemma nhdsKer_two : nhdsKer ({2} : Set (Fin 3)) = Set.univ := by
  refine Subset.antisymm (subset_univ _) ?_
  rw [nhdsKer_def]
  refine Set.subset_sInter fun U ⟨hUo, h2U⟩ ↦ ?_
  rcases isOpen_iff.mp hUo with rfl | rfl | rfl
  · exact absurd (h2U (mem_singleton 2)) id
  · exact Subset.rfl
  · exfalso; have hmem : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := h2U (mem_singleton 2)
    simp at hmem

/-- In the three-point space `example1Topology`, `furthernessNat 0 1 = 0`. -/
theorem furthernessNat_zero_one : furthernessNat (0 : Fin 3) 1 = 0 := by
  rw [← mem_nhdsKer_singleton_iff_furthernessNat_eq_zero, nhdsKer_zero]
  simp

/-- In the three-point space `example1Topology`, `furthernessNat 0 2 = 1`. -/
theorem furthernessNat_zero_two : furthernessNat (0 : Fin 3) 2 = 1 := by
  have hne0 : furthernessNat (0 : Fin 3) 2 ≠ 0 := by
    rw [ne_eq, ← mem_nhdsKer_singleton_iff_furthernessNat_eq_zero, nhdsKer_zero]
    simp
  let seq : NestedOpenSeq (Fin 3) 0 :=
    { len := 1
      sets i := if i = 0 then {0, 1} else Set.univ
      isOpen i := by split_ifs <;> exact isOpen_iff.mpr (by simp)
      zero_eq := by simp [nhdsKer_zero]
      last_eq := by simp
      ssubset j := by
        have hj : j = 0 := Subsingleton.elim _ _
        subst hj
        refine ssubset_iff_subset_ne.mpr ⟨by simp [subset_univ], fun hEq ↦ ?_⟩
        simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, ↓reduceIte] at hEq
        have h2 : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := by
          rw [hEq]
          simp
        simp at h2
      isCover j V hV h1 _ := by
        have hj : j = 0 := Subsingleton.elim _ _
        subst hj
        rcases isOpen_iff.mp hV with rfl | rfl | rfl
        · exfalso; have h0 : (0 : Fin 3) ∈ (∅ : Set (Fin 3)) := h1 (by simp); simp at h0
        · exact Or.inr rfl
        · exact Or.inl rfl }
  have hle : furthernessNat (0 : Fin 3) 2 ≤ 1 :=
    furthernessNat_le_of_mem seq (k := 1) (by dsimp [seq]; trivial)
  omega

/-- In the three-point space `example1Topology`, `furthernessNat 2 y = 0` for all `y`. -/
theorem furthernessNat_two_eq_zero (y : Fin 3) : furthernessNat (2 : Fin 3) y = 0 := by
  rw [← mem_nhdsKer_singleton_iff_furthernessNat_eq_zero, nhdsKer_two]
  trivial

end Example1

namespace Example2

/-- Topology
$\mathcal{T} = \{\emptyset, X, \{0\}, \{3\}, \{0, 1\}, \{0, 3\}, \{0, 1, 3\}\}$ on `Fin 4`
(modeling $X = \{a, b, c, d\}$). -/
@[expose, instance_reducible]
def example2Topology : TopologicalSpace (Fin 4) where
  IsOpen s := (1 ∈ s → 0 ∈ s) ∧ (2 ∈ s → 0 ∈ s ∧ 1 ∈ s ∧ 3 ∈ s)
  isOpen_univ := ⟨fun _ ↦ trivial, fun _ ↦ ⟨trivial, trivial, trivial⟩⟩
  isOpen_inter _ _ hs ht :=
    ⟨fun ⟨h1s, h1t⟩ ↦ ⟨hs.1 h1s, ht.1 h1t⟩,
      fun ⟨h2s, h2t⟩ ↦
        ⟨⟨(hs.2 h2s).1, (ht.2 h2t).1⟩, ⟨(hs.2 h2s).2.1, (ht.2 h2t).2.1⟩,
          ⟨(hs.2 h2s).2.2, (ht.2 h2t).2.2⟩⟩⟩
  isOpen_sUnion _ hS :=
    ⟨fun ⟨s, hs, h1s⟩ ↦ ⟨s, hs, (hS s hs).1 h1s⟩,
      fun ⟨s, hs, h2s⟩ ↦
        ⟨⟨s, hs, ((hS s hs).2 h2s).1⟩, ⟨s, hs, ((hS s hs).2 h2s).2.1⟩,
          ⟨s, hs, ((hS s hs).2 h2s).2.2⟩⟩⟩

/-- Scoped `TopologicalSpace` instance for `example2Topology` on `Fin 4`. -/
scoped instance instTopologicalSpace : TopologicalSpace (Fin 4) := example2Topology

/-- Explicit enumeration of open sets in `example2Topology`. -/
theorem isOpen_iff {s : Set (Fin 4)} :
    IsOpen s ↔
      s = ∅ ∨ s = Set.univ ∨ s = {0} ∨ s = {3} ∨ s = {0, 1} ∨ s = {0, 3} ∨ s = {0, 1, 3} := by
  have hdef : IsOpen s ↔ (1 ∈ s → 0 ∈ s) ∧ (2 ∈ s → 0 ∈ s ∧ 1 ∈ s ∧ 3 ∈ s) := Iff.rfl
  rw [hdef]
  refine ⟨fun ⟨h10, h2⟩ ↦ ?_, ?_⟩
  · by_cases h2s : 2 ∈ s
    · refine Or.inr (Or.inl (Set.eq_univ_iff_forall.mpr fun x ↦ ?_))
      have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
      rcases hx with rfl | rfl | rfl | rfl
      · exact (h2 h2s).1
      · exact (h2 h2s).2.1
      · exact h2s
      · exact (h2 h2s).2.2
    · by_cases h3s : 3 ∈ s
      · by_cases h0s : 0 ∈ s
        · by_cases h1s : 1 ∈ s
          · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Set.ext fun x ↦ ?_))))))
            have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
            rcases hx with rfl | rfl | rfl | rfl <;> simp [h0s, h1s, h2s, h3s]
          · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Set.ext fun x ↦ ?_))))))
            have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
            rcases hx with rfl | rfl | rfl | rfl <;> simp [h0s, h1s, h2s, h3s]
        · have h1ns : 1 ∉ s := fun h1s ↦ h0s (h10 h1s)
          refine Or.inr (Or.inr (Or.inr (Or.inl (Set.ext fun x ↦ ?_))))
          have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
          rcases hx with rfl | rfl | rfl | rfl <;> simp [h0s, h1ns, h2s, h3s]
      · by_cases h0s : 0 ∈ s
        · by_cases h1s : 1 ∈ s
          · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Set.ext fun x ↦ ?_)))))
            have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
            rcases hx with rfl | rfl | rfl | rfl <;> simp [h0s, h1s, h2s, h3s]
          · refine Or.inr (Or.inr (Or.inl (Set.ext fun x ↦ ?_)))
            have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
            rcases hx with rfl | rfl | rfl | rfl <;> simp [h0s, h1s, h2s, h3s]
        · have h1ns : 1 ∉ s := fun h1s ↦ h0s (h10 h1s)
          refine Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun x ↦ ?_)
          have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
          rcases hx with rfl | rfl | rfl | rfl <;> assumption
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp

private lemma nhdsKer_zero : nhdsKer ({0} : Set (Fin 4)) = {0} :=
  (isOpen_iff.mpr (Or.inr (Or.inr (Or.inl rfl)))).nhdsKer_eq

private lemma nhdsKer_three : nhdsKer ({3} : Set (Fin 4)) = {3} :=
  (isOpen_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).nhdsKer_eq

private lemma nhdsKer_one : nhdsKer ({1} : Set (Fin 4)) = {0, 1} := by
  refine Subset.antisymm
    (nhdsKer_minimal (by simp) (isOpen_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    ?_
  rw [nhdsKer_def]
  refine Set.subset_sInter fun U ⟨hUo, h1U⟩ ↦ ?_
  have h1 : (1 : Fin 4) ∈ U := h1U (mem_singleton 1)
  have h0 : (0 : Fin 4) ∈ U := hUo.1 h1
  rintro x (rfl | rfl) <;> assumption

private lemma nhdsKer_two : nhdsKer ({2} : Set (Fin 4)) = Set.univ := by
  refine Subset.antisymm (subset_univ _) ?_
  rw [nhdsKer_def]
  refine Set.subset_sInter fun U ⟨hUo, h2U⟩ ↦ ?_
  have h2 : (2 : Fin 4) ∈ U := h2U (mem_singleton 2)
  obtain ⟨h0, h1, h3⟩ := hUo.2 h2
  intro x _
  have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
  rcases hx with rfl | rfl | rfl | rfl <;> assumption

/-- The four-point space `example2Topology` is $T_0$. -/
theorem t0Space : T0Space (Fin 4) := by
  refine (t0Space_iff_exists_isOpen_xor_mem (Fin 4)).mpr fun x y hxy ↦ ?_
  have hx : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
  have hy : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by omega
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
  · exact absurd rfl hxy
  · exact ⟨{0}, isOpen_iff.mpr (Or.inr (Or.inr (Or.inl rfl))), Or.inl (by simp)⟩
  · exact ⟨{0}, isOpen_iff.mpr (Or.inr (Or.inr (Or.inl rfl))), Or.inl (by simp)⟩
  · exact ⟨{0}, isOpen_iff.mpr (Or.inr (Or.inr (Or.inl rfl))), Or.inl (by simp)⟩
  · exact ⟨{0}, isOpen_iff.mpr (Or.inr (Or.inr (Or.inl rfl))), Or.inr (by simp)⟩
  · exact absurd rfl hxy
  · exact ⟨{0, 1}, isOpen_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
      Or.inl (by simp)⟩
  · exact ⟨{0, 1}, isOpen_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
      Or.inl (by simp)⟩
  · exact ⟨{0}, isOpen_iff.mpr (Or.inr (Or.inr (Or.inl rfl))), Or.inr (by simp)⟩
  · exact ⟨{0, 1}, isOpen_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
      Or.inr (by simp)⟩
  · exact absurd rfl hxy
  · exact ⟨{3}, isOpen_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), Or.inr (by simp)⟩
  · exact ⟨{3}, isOpen_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), Or.inl (by simp)⟩
  · exact ⟨{3}, isOpen_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), Or.inl (by simp)⟩
  · exact ⟨{3}, isOpen_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), Or.inl (by simp)⟩
  · exact absurd rfl hxy

/-- In the four-point space `example2Topology`, `furthernessNat 0 1 = 1`. -/
theorem furthernessNat_zero_one : furthernessNat (0 : Fin 4) 1 = 1 := by
  have := t0Space
  rw [furthernessNat_eq_ncard_sdiff_of_t0, nhdsKer_one, nhdsKer_zero]
  have hEq : ({0, 1} \ {0} : Set (Fin 4)) = {1} := by
    ext x; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨rfl | rfl, hne⟩
      · exact False.elim (hne rfl)
      · rfl
    · rintro rfl; exact ⟨Or.inr rfl, by decide⟩
  rw [hEq, Set.ncard_singleton]

/-- In the four-point space `example2Topology`, `furthernessNat 0 2 = 3`. -/
theorem furthernessNat_zero_two : furthernessNat (0 : Fin 4) 2 = 3 := by
  have := t0Space
  rw [furthernessNat_eq_ncard_sdiff_of_t0, nhdsKer_two, nhdsKer_zero]
  have hcard := Set.ncard_sdiff_singleton_of_mem (a := (0 : Fin 4)) (s := Set.univ) trivial
  rw [hcard, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- In the four-point space `example2Topology`, `furthernessNat 0 3 = 1`. -/
theorem furthernessNat_zero_three : furthernessNat (0 : Fin 4) 3 = 1 := by
  have := t0Space
  rw [furthernessNat_eq_ncard_sdiff_of_t0, nhdsKer_three, nhdsKer_zero]
  rw [Set.sdiff_singleton_eq_self (by decide : (0 : Fin 4) ∉ ({3} : Set (Fin 4))),
    Set.ncard_singleton]

/-- In the four-point space `example2Topology`, `furthernessNat 1 0 = 0`. -/
theorem furthernessNat_one_zero : furthernessNat (1 : Fin 4) 0 = 0 := by
  rw [← mem_nhdsKer_singleton_iff_furthernessNat_eq_zero, nhdsKer_one]
  simp

/-- In the four-point space `example2Topology`, `furthernessNat 2 y = 0` for all `y`. -/
theorem furthernessNat_two_eq_zero (y : Fin 4) : furthernessNat (2 : Fin 4) y = 0 := by
  rw [← mem_nhdsKer_singleton_iff_furthernessNat_eq_zero, nhdsKer_two]
  trivial

end Example2

end Examples

end Papers.arxiv_2603_18580
