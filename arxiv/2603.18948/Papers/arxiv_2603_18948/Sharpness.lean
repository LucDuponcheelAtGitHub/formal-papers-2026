module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennian Ge, Jialuo Wang, Zixiang Xu,
   "Improvement on the Erdős-Kleitman conjecture via the KKL theorem", arXiv:2603.18948v1,
   https://arxiv.org/abs/2603.18948v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_18948.PolynomialSpace
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# Sharpness of the Section-Ratio Bound (Section 5) and Domain Boundary Examples

Formalization of Section 5 of Ge, Wang, and Xu (`arXiv:2603.18948v1`), constructing for every
fixed integer $s \ge 2$ the explicit sequence of $s$-saturated set families $\mathcal{F}_n
\subseteq 2^{[n]}$ (`sharpFamily s n`) and proving that
$$\lim_{n \to \infty} \frac{\min_{x \in [n]} |\mathcal{F}_n^{\Box (s - 1)}(\overline{x})|}
  {|\mathcal{F}_n^{\Box (s - 1)}|} = \frac{1}{2}.$$
We also include explicit counterexamples demonstrating that the domain condition $s \le n + 1$
(and $s \le 2^n$ for the cardinality bounds) is necessary in Proposition 2.4
(`Improved_bound_on_s-saturated_families.tex:224-228`) and Theorems 1.1–1.3, as well as a
non-vacuity witness (`exists_nontrivial_s3_witness`).

## Main declarations

- `Papers.arxiv_2603_18948.sharpBlockRadius`, `Papers.arxiv_2603_18948.sharpBlockSize`:
  block radius $r(n)$ and odd block size $m(n) = 2r(n) + 1 \le \lfloor n / (s - 1) \rfloor$.
- `Papers.arxiv_2603_18948.sharpBlock`: disjoint blocks $I_1, \dots, I_{s-1} \subseteq
  \mathrm{Fin}\ n$ of size $m(n)$.
- `Papers.arxiv_2603_18948.sharpFamily`: the $s$-saturated family $\mathcal{F}_n \subseteq
  2^{\mathrm{Fin}\ n}$ of subsets meeting at least one block $I_i$ in $\ge r(n) + 1$ elements.
- `Papers.arxiv_2603_18948.isMatchingSaturated_sharpFamily`: Claim 5.2.
- `Papers.arxiv_2603_18948.minSectionRatioSharp_eq`: exact minimum section ratio
  $\frac{1}{2} - \frac{1}{2^{2r+1}}\binom{2r}{r}$ for $\mathcal{F}_n^{\Box (s - 1)}$.
- `Papers.arxiv_2603_18948.tendsto_minSectionRatioSharp`,
  `Papers.arxiv_2603_18948.tendsto_minSectionRatioSharp'`,
  `exists_sharpFamily_tendsto_half`: Proposition 5.1 in shifted, unshifted `ℕ`-limit, and
  existential forms.
- `Papers.arxiv_2603_18948.exists_nontrivial_s3_witness`: non-vacuity witness on `Fin 5`
  exhibiting a $3$-saturated family with $2 \le 3 \le 5 + 1$ and $g(5, 3) > 0$.
- `Papers.arxiv_2603_18948.not_compls_compl_eq_of_ge_add_two`,
  `Papers.arxiv_2603_18948.counterexample_fin_one_three`,
  `Papers.arxiv_2603_18948.counterexample_algebraic_threshold_fin_one_three`,
  `Papers.arxiv_2603_18948.counterexample_empty_allowed_fin_three`: compiling
  counterexamples when $s > n + 1$ or when $\emptyset$ is permitted in $\mathcal{F}$.

## Source correspondence

- `Improved_bound_on_s-saturated_families.tex`
  (`arXiv:2603.18948v1`):
  - Claim 5.2 (`Improved_bound_on_s-saturated_families.tex:958-960`):
    `Papers.arxiv_2603_18948.isMatchingSaturated_sharpFamily`.
  - Proposition 5.1 (`Improved_bound_on_s-saturated_families.tex:911-924`):
    `Papers.arxiv_2603_18948.tendsto_minSectionRatioSharp`,
    `Papers.arxiv_2603_18948.tendsto_minSectionRatioSharp'`,
    `Papers.arxiv_2603_18948.exists_sharpFamily_tendsto_half`.
-/

public section

namespace Papers.arxiv_2603_18948

open scoped FinsetFamily

section SharpnessConstruction

open Filter Topology

/-- Radius parameter $r = r(s, n) := \lfloor (\lfloor n / (s - 1) \rfloor - 1) / 2 \rfloor$, so
that $m = 2r + 1$ is the largest odd integer with $(s - 1)m \le n$. -/
@[nolint defsWithUnderscore]
def sharpBlockRadius (s n : ℕ) : ℕ :=
  (n / (s - 1) - 1) / 2

theorem sharpBlockRadius_def (s n : ℕ) :
    sharpBlockRadius s n = (n / (s - 1) - 1) / 2 := by rfl

/-- Odd block length $m = m(s, n) := 2 r(s, n) + 1$. -/
@[nolint defsWithUnderscore]
def sharpBlockSize (s n : ℕ) : ℕ :=
  2 * sharpBlockRadius s n + 1

theorem sharpBlockSize_def (s n : ℕ) :
    sharpBlockSize s n = 2 * sharpBlockRadius s n + 1 := by rfl

lemma mul_sharpBlockSize_le {s n : ℕ} (hs : 2 ≤ s) (hsn : s - 1 ≤ n) :
    (s - 1) * sharpBlockSize s n ≤ n := by
  have hs1 : 0 < s - 1 := by omega
  have hq : 1 ≤ n / (s - 1) := Nat.div_pos hsn hs1
  have hm_le : sharpBlockSize s n ≤ n / (s - 1) := by
    dsimp [sharpBlockSize, sharpBlockRadius]
    omega
  calc (s - 1) * sharpBlockSize s n
      ≤ (s - 1) * (n / (s - 1)) := Nat.mul_le_mul_left _ hm_le
    _ ≤ n := Nat.mul_div_le n (s - 1)

lemma sharpBlockRadius_ge_of_mul_le {s n R : ℕ} (hs : 2 ≤ s)
    (hn : (s - 1) * (2 * R + 1) ≤ n) :
    R ≤ sharpBlockRadius s n := by
  have hs1 : 0 < s - 1 := by omega
  have hq : 2 * R + 1 ≤ n / (s - 1) := (Nat.le_div_iff_mul_le hs1).mpr (by linarith)
  dsimp [sharpBlockRadius]
  omega

/-- Disjoint block $I_i \subseteq \mathrm{Fin}\ n$ of size $m(s, n) = 2r + 1$ for
$i \in \mathrm{Fin}(s - 1)$. -/
@[nolint defsWithUnderscore]
def sharpBlock (s n : ℕ) (i : Fin (s - 1)) : Finset (Fin n) :=
  Finset.univ.filter fun x : Fin n ↦
    i.val * sharpBlockSize s n ≤ x.val ∧ x.val < (i.val + 1) * sharpBlockSize s n

theorem sharpBlock_def (s n : ℕ) (i : Fin (s - 1)) :
    sharpBlock s n i = Finset.univ.filter fun x : Fin n ↦
      i.val * sharpBlockSize s n ≤ x.val ∧ x.val < (i.val + 1) * sharpBlockSize s n := by rfl

@[simp]
theorem mem_sharpBlock {s n : ℕ} {i : Fin (s - 1)} {x : Fin n} :
    x ∈ sharpBlock s n i ↔
      i.val * sharpBlockSize s n ≤ x.val ∧ x.val < (i.val + 1) * sharpBlockSize s n := by
  simp [sharpBlock]

lemma card_sharpBlock {s n : ℕ} (hs : 2 ≤ s) (hsn : s - 1 ≤ n) (i : Fin (s - 1)) :
    (sharpBlock s n i).card = sharpBlockSize s n := by
  have hbound : (i.val + 1) * sharpBlockSize s n ≤ n := by
    calc (i.val + 1) * sharpBlockSize s n
        ≤ (s - 1) * sharpBlockSize s n := Nat.mul_le_mul_right _ i.isLt
      _ ≤ n := mul_sharpBlockSize_le hs hsn
  have hsucc_mul : (i.val + 1) * sharpBlockSize s n =
      i.val * sharpBlockSize s n + sharpBlockSize s n := by ring
  have himg : sharpBlock s n i = (Finset.range (sharpBlockSize s n)).attach.image
      (fun k ↦ (⟨i.val * sharpBlockSize s n + k.1, by
        have hk : k.1 < sharpBlockSize s n := Finset.mem_range.mp k.2
        omega⟩ : Fin n)) := by
    ext x
    simp only [sharpBlock, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach]
    constructor
    · rintro ⟨hlo, hhi⟩
      refine ⟨⟨x.val - i.val * sharpBlockSize s n, Finset.mem_range.mpr (by omega)⟩, Fin.ext ?_⟩
      dsimp only
      omega
    · rintro ⟨⟨k, hk⟩, _, rfl⟩
      have hk' := Finset.mem_range.mp hk
      dsimp only
      omega
  rw [himg, Finset.card_image_of_injective, Finset.card_attach, Finset.card_range]
  intro a b hEq
  have hval : i.val * sharpBlockSize s n + a.1 = i.val * sharpBlockSize s n + b.1 :=
    congrArg Fin.val hEq
  exact Subtype.ext (by omega)

lemma sharpBlock_pairwise_disjoint (s n : ℕ) :
    Pairwise (Function.onFun Disjoint (sharpBlock s n)) := by
  intro i j hij
  change Disjoint (sharpBlock s n i) (sharpBlock s n j)
  rw [Finset.disjoint_left]
  intro x hxi hxj
  simp only [sharpBlock, Finset.mem_filter, Finset.mem_univ, true_and] at hxi hxj
  have hne : i.val ≠ j.val := Fin.val_ne_of_ne hij
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : (i.val + 1) * sharpBlockSize s n ≤ j.val * sharpBlockSize s n :=
      Nat.mul_le_mul_right _ hlt
    omega
  · have : (j.val + 1) * sharpBlockSize s n ≤ i.val * sharpBlockSize s n :=
      Nat.mul_le_mul_right _ hgt
    omega

/-- The sharpness family $\mathcal{F}_n \subseteq 2^{\mathrm{Fin}\ n}$ of Section 5:
$$\mathcal{F}_n := \{A \subseteq \mathrm{Fin}\ n :
  \exists i \in \mathrm{Fin}(s - 1),\ |A \cap I_i| \ge r + 1\}.$$ -/
@[nolint defsWithUnderscore]
def sharpFamily (s n : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun A : Finset (Fin n) ↦
    ∃ i : Fin (s - 1), sharpBlockRadius s n + 1 ≤ (A ∩ sharpBlock s n i).card

theorem sharpFamily_def (s n : ℕ) :
    sharpFamily s n = Finset.univ.filter fun A : Finset (Fin n) ↦
      ∃ i : Fin (s - 1), sharpBlockRadius s n + 1 ≤ (A ∩ sharpBlock s n i).card := by rfl

@[simp]
lemma mem_sharpFamily_iff {s n : ℕ} {A : Finset (Fin n)} :
    A ∈ sharpFamily s n ↔
      ∃ i : Fin (s - 1), sharpBlockRadius s n + 1 ≤ (A ∩ sharpBlock s n i).card := by
  simp [sharpFamily]

/-- **Claim 5.2**: for every $s \ge 2$ and $n \ge s - 1$,
$\mathcal{F}_n$ (`sharpFamily s n`) is $s$-saturated. -/
theorem isMatchingSaturated_sharpFamily {s n : ℕ} (hs : 2 ≤ s) (hsn : s - 1 ≤ n) :
    IsMatchingSaturated s (sharpFamily s n) := by
  rw [isMatchingSaturated_iff]
  refine ⟨?_, ?_, ?_⟩
  · simp [sharpFamily]
  · obtain ⟨ℳ, hℳmatch, hℳcard⟩ :=
      Finset.exists_isSetMatching_card_eq_setMatchingNum (sharpFamily s n)
    rw [← hℳcard, ← not_le]
    intro hge
    have hidx : ∀ A ∈ ℳ, ∃ i : Fin (s - 1),
        sharpBlockRadius s n + 1 ≤ (A ∩ sharpBlock s n i).card := fun A hA ↦
      mem_sharpFamily_iff.mp (hℳmatch.1 hA)
    let f : Finset (Fin n) → Fin (s - 1) := fun A ↦
      if h : A ∈ ℳ then Classical.choose (hidx A h) else ⟨0, by omega⟩
    have hcard_lt : (Finset.univ : Finset (Fin (s - 1))).card < ℳ.card := by
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨A₁, hA₁, A₂, hA₂, hAne, hfeq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt
        (fun A _ ↦ Finset.mem_univ (f A))
    let t : Fin (s - 1) := f A₁
    have ht₁ : sharpBlockRadius s n + 1 ≤ (A₁ ∩ sharpBlock s n t).card := by
      dsimp [t, f]
      rw [dite_eq_left hA₁]
      exact Classical.choose_spec (hidx A₁ hA₁)
    have ht₂ : sharpBlockRadius s n + 1 ≤ (A₂ ∩ sharpBlock s n t).card := by
      have ht_eq : t = f A₂ := hfeq
      rw [ht_eq]
      dsimp [f]
      rw [dite_eq_left hA₂]
      exact Classical.choose_spec (hidx A₂ hA₂)
    have hunion_sub : (A₁ ∩ sharpBlock s n t) ∪ (A₂ ∩ sharpBlock s n t) ⊆ sharpBlock s n t :=
      Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
    have hinter_empty : (A₁ ∩ sharpBlock s n t) ∩ (A₂ ∩ sharpBlock s n t) = ∅ := by
      rw [← Finset.disjoint_iff_inter_eq_empty]
      exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
        (hℳmatch.2 hA₁ hA₂ hAne)
    have hsum_le : (A₁ ∩ sharpBlock s n t).card + (A₂ ∩ sharpBlock s n t).card ≤
        (sharpBlock s n t).card := by
      have hcup := Finset.card_union_add_card_inter
        (A₁ ∩ sharpBlock s n t) (A₂ ∩ sharpBlock s n t)
      rw [hinter_empty, Finset.card_empty, add_zero] at hcup
      exact hcup ▸ Finset.card_le_card hunion_sub
    have hIt_card := card_sharpBlock hs hsn t
    dsimp [sharpBlockSize] at hIt_card
    omega
  · intro B _ hBnot
    have hB_le : ∀ i : Fin (s - 1), (B ∩ sharpBlock s n i).card ≤ sharpBlockRadius s n := by
      intro i
      by_contra hgt
      exact hBnot (mem_sharpFamily_iff.mpr ⟨i, by omega⟩)
    let C : Fin (s - 1) → Finset (Fin n) := fun i ↦ sharpBlock s n i \ B
    have hC_card : ∀ i : Fin (s - 1), sharpBlockRadius s n + 1 ≤ (C i).card := by
      intro i
      have hsdiff := Finset.card_sdiff_add_card_inter (sharpBlock s n i) B
      rw [Finset.inter_comm] at hsdiff
      change (C i).card + (B ∩ sharpBlock s n i).card = (sharpBlock s n i).card at hsdiff
      have hIt := card_sharpBlock hs hsn i
      dsimp [sharpBlockSize] at hIt
      have hBi := hB_le i
      omega
    have hC_mem : ∀ i : Fin (s - 1), C i ∈ sharpFamily s n := by
      intro i
      refine mem_sharpFamily_iff.mpr ⟨i, ?_⟩
      have hinter_eq : C i ∩ sharpBlock s n i = C i :=
        Finset.inter_eq_left.mpr Finset.sdiff_subset
      rw [hinter_eq]
      exact hC_card i
    have hC_inj : Function.Injective C := by
      intro i j hij
      by_contra hne
      have hdisj : Disjoint (C i) (C j) :=
        Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset
          (sharpBlock_pairwise_disjoint s n hne)
      rw [hij, Finset.disjoint_self_iff_empty] at hdisj
      have hpos := hC_card j
      rw [hdisj, Finset.card_empty] at hpos
      omega
    have hC_not_B : ∀ i : Fin (s - 1), C i ≠ B := fun i hEq ↦ hBnot (hEq ▸ hC_mem i)
    let ℳ : Finset (Finset (Fin n)) := insert B (Finset.univ.image C)
    have hℳ_match : Finset.IsSetMatching ℳ (insert B (sharpFamily s n)) := by
      rw [Finset.isSetMatching_iff]
      refine ⟨?_, ?_⟩
      · intro A hA
        rcases Finset.mem_insert.mp hA with hAB | himg
        · rw [hAB]; exact Finset.mem_insert_self B _
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp himg
          exact Finset.mem_insert_of_mem (hC_mem i)
      · intro A₁ hA₁ A₂ hA₂ hAne
        rcases Finset.mem_insert.mp hA₁ with h1 | h1 <;>
          rcases Finset.mem_insert.mp hA₂ with h2 | h2
        · exact (hAne (h1.trans h2.symm)).elim
        · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h2
          rw [h1]
          exact Finset.disjoint_sdiff (s := B) (t := sharpBlock s n j)
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
          rw [h2]
          exact (Finset.disjoint_sdiff (s := B) (t := sharpBlock s n i)).symm
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h2
          have hij : i ≠ j := fun h ↦ hAne (congrArg C h)
          exact Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset
            (sharpBlock_pairwise_disjoint s n hij)
    have hℳ_card : ℳ.card = s := by
      dsimp [ℳ]
      rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ hC_inj,
        Finset.card_univ, Fintype.card_fin]
      · omega
      · rw [Finset.mem_image]
        rintro ⟨i, _, hEq⟩
        exact hC_not_B i hEq
    calc s = ℳ.card := hℳ_card.symm
      _ ≤ Finset.setMatchingNum (insert B (sharpFamily s n)) :=
            Finset.le_setMatchingNum_of_isSetMatching hℳ_match

private lemma card_filter_add_card_filter_not {α : Type*} (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x ↦ ¬p x).card = s.card := by
  classical
  have hneg : s.filter (fun x ↦ ¬p x) = s \ s.filter p := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  rw [hneg, add_comm]
  exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset p s)

/-- Exact membership characterization of $\mathcal{F}_n^{\Box (s - 1)}$:
$$A \in \mathcal{F}_n^{\Box (s - 1)} \iff
  \forall i \in \mathrm{Fin}(s - 1),\ |A \cap I_i| \ge r + 1.$$ -/
theorem mem_iterDisjointOcc_sharpFamily_iff {s n : ℕ} (hs : 2 ≤ s) (hsn : s - 1 ≤ n)
    (A : Finset (Fin n)) :
    A ∈ iterDisjointOcc (sharpFamily s n) (s - 1) ↔
      ∀ i : Fin (s - 1), sharpBlockRadius s n + 1 ≤ (A ∩ sharpBlock s n i).card := by
  have hsat := isMatchingSaturated_sharpFamily hs hsn
  have hsn1 : s ≤ Fintype.card (Fin n) + 1 := by simp; omega
  rw [← hsat.compls_compl_eq hs hsn1, Finset.mem_compls, Finset.mem_compl,
    mem_sharpFamily_iff, not_exists]
  refine forall_congr' fun i ↦ ?_
  have hcompl_inter : (Aᶜ ∩ sharpBlock s n i).card + (A ∩ sharpBlock s n i).card =
      (sharpBlock s n i).card := by
    have hpart : (sharpBlock s n i).filter (· ∈ Aᶜ) = Aᶜ ∩ sharpBlock s n i := by
      ext x; simp [and_comm]
    have hpart2 : (sharpBlock s n i).filter (· ∉ Aᶜ) = A ∩ sharpBlock s n i := by
      ext x; simp [and_comm]
    rw [← hpart, ← hpart2]
    exact card_filter_add_card_filter_not (sharpBlock s n i) (· ∈ Aᶜ)
  have hIi := card_sharpBlock hs hsn i
  dsimp [sharpBlockSize] at hIi
  omega

private def symmDiffBlock {n : ℕ} (S : Finset (Fin n)) (A : Finset (Fin n)) :
    Finset (Fin n) :=
  (A \ S) ∪ (S \ A)

private lemma symmDiffBlock_involutive {n : ℕ} (S : Finset (Fin n)) :
    Function.Involutive (symmDiffBlock S) := by
  intro A
  ext x
  simp only [symmDiffBlock, Finset.mem_union, Finset.mem_sdiff]
  by_cases hxA : x ∈ A <;> by_cases hxS : x ∈ S <;> simp [hxA, hxS]

private lemma card_symmDiffBlock_inter_self {n : ℕ} (S A : Finset (Fin n)) :
    (symmDiffBlock S A ∩ S).card + (A ∩ S).card = S.card := by
  have heq : symmDiffBlock S A ∩ S = S \ A := by
    ext x
    simp only [symmDiffBlock, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
    by_cases hxA : x ∈ A <;> by_cases hxS : x ∈ S <;> simp [hxA, hxS]
  rw [heq, Finset.inter_comm]
  exact Finset.card_sdiff_add_card_inter S A

private lemma symmDiffBlock_inter_of_disjoint {n : ℕ} {S T : Finset (Fin n)}
    (hST : Disjoint S T) (A : Finset (Fin n)) :
    symmDiffBlock S A ∩ T = A ∩ T := by
  ext x
  simp only [symmDiffBlock, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
  constructor
  · rintro ⟨hxA | hxS, hxT⟩
    · exact ⟨hxA.1, hxT⟩
    · exact absurd hxT (Finset.disjoint_left.mp hST hxS.1)
  · rintro ⟨hxA, hxT⟩
    exact ⟨Or.inl ⟨hxA, fun hxS ↦ Finset.disjoint_left.mp hST hxS hxT⟩, hxT⟩

private lemma union_injOn_of_disjoint {n : ℕ} (I : Finset (Fin n))
    {ℬ 𝒞 : Finset (Finset (Fin n))} (hℬ : ∀ B ∈ ℬ, Disjoint B I) (h𝒞 : ∀ C ∈ 𝒞, C ⊆ I) :
    Set.InjOn (fun p : Finset (Fin n) × Finset (Fin n) ↦ p.1 ∪ p.2) (ℬ ×ˢ 𝒞) := by
  rintro ⟨B₁, C₁⟩ h1 ⟨B₂, C₂⟩ h2 hEq
  simp only [Set.mem_prod, Finset.mem_coe] at h1 h2
  have hBeq : B₁ = B₂ := by
    have h1' : (B₁ ∪ C₁) \ I = B₁ := by
      rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint (hℬ B₁ h1.1),
        Finset.sdiff_eq_empty_iff_subset.mpr (h𝒞 C₁ h1.2), Finset.union_empty]
    have h2' : (B₂ ∪ C₂) \ I = B₂ := by
      rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint (hℬ B₂ h2.1),
        Finset.sdiff_eq_empty_iff_subset.mpr (h𝒞 C₂ h2.2), Finset.union_empty]
    rw [← h1', ← h2']
    exact congrArg (· \ I) hEq
  have hCeq : C₁ = C₂ := by
    have h1' : (B₁ ∪ C₁) ∩ I = C₁ := by
      rw [Finset.union_inter_distrib_right,
        Finset.disjoint_iff_inter_eq_empty.mp (hℬ B₁ h1.1),
        Finset.inter_eq_left.mpr (h𝒞 C₁ h1.2), Finset.empty_union]
    have h2' : (B₂ ∪ C₂) ∩ I = C₂ := by
      rw [Finset.union_inter_distrib_right,
        Finset.disjoint_iff_inter_eq_empty.mp (hℬ B₂ h2.1),
        Finset.inter_eq_left.mpr (h𝒞 C₂ h2.2), Finset.empty_union]
    rw [← h1', ← h2']
    exact congrArg (· ∩ I) hEq
  exact Prod.ext hBeq hCeq

private lemma card_sectionOut_eq_card_filter {α : Type*} [DecidableEq α]
    (x : α) (𝒢 : Finset (Finset α)) :
    (sectionOut x 𝒢).card = (𝒢.filter fun A ↦ x ∉ A).card := by
  refine Finset.card_bij (fun A _ ↦ liftSubtype x A) ?_ ?_ ?_
  · intro A hA
    exact Finset.mem_filter.mpr ⟨mem_sectionOut.mp hA, notMem_liftSubtype x A⟩
  · intro A₁ _ A₂ _ hEq
    have hsub := congrArg (fun S : Finset α ↦ S.subtype (· ≠ x)) hEq
    simpa [subtype_liftSubtype] using hsub
  · intro B hB
    obtain ⟨hB𝒢, hxB⟩ := Finset.mem_filter.mp hB
    refine ⟨B.subtype (· ≠ x), mem_sectionOut.mpr ?_, liftSubtype_subtype_of_notMem hxB⟩
    rwa [liftSubtype_subtype_of_notMem hxB]

private lemma card_iterDisjointOcc_sharpFamily_pos {s n : ℕ} (hs : 2 ≤ s) (hsn : s - 1 ≤ n) :
    0 < (iterDisjointOcc (sharpFamily s n) (s - 1)).card := by
  refine Finset.card_pos.mpr ⟨Finset.univ, ?_⟩
  rw [mem_iterDisjointOcc_sharpFamily_iff hs hsn]
  intro i
  rw [Finset.univ_inter]
  have hIi := card_sharpBlock hs hsn i
  dsimp [sharpBlockSize] at hIi
  omega

/-- For a coordinate $x \notin \bigsqcup_i I_i$, $|\mathcal{F}_n^{\Box (s - 1)}(\overline{x})| =
\frac{1}{2} |\mathcal{F}_n^{\Box (s - 1)}|$. -/
theorem two_mul_card_sectionOut_sharpFamily_of_notMem_blocks {s n : ℕ}
    (hs : 2 ≤ s) (hsn : s - 1 ≤ n) {x : Fin n}
    (hx : ∀ i : Fin (s - 1), x ∉ sharpBlock s n i) :
    2 * (sectionOut x (iterDisjointOcc (sharpFamily s n) (s - 1))).card =
      (iterDisjointOcc (sharpFamily s n) (s - 1)).card := by
  let 𝒢 := iterDisjointOcc (sharpFamily s n) (s - 1)
  let 𝒢in := 𝒢.filter fun A ↦ x ∈ A
  let 𝒢out := 𝒢.filter fun A ↦ x ∉ A
  have hcard_out : (sectionOut x 𝒢).card = 𝒢out.card := card_sectionOut_eq_card_filter x 𝒢
  have hpart : 𝒢in.card + 𝒢out.card = 𝒢.card :=
    card_filter_add_card_filter_not 𝒢 (fun A : Finset (Fin n) ↦ x ∈ A)
  have hbij : 𝒢out.card = 𝒢in.card := by
    refine Finset.card_bij (fun A _ ↦ insert x A) ?_ ?_ ?_
    · intro A hA
      obtain ⟨hA𝒢, hxA⟩ := Finset.mem_filter.mp hA
      refine Finset.mem_filter.mpr ⟨?_, Finset.mem_insert_self x A⟩
      rw [mem_iterDisjointOcc_sharpFamily_iff hs hsn] at hA𝒢 ⊢
      intro i
      have hinter : insert x A ∩ sharpBlock s n i = A ∩ sharpBlock s n i := by
        ext y
        simp only [Finset.mem_inter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hyA, hyI⟩
          · exact absurd hyI (hx i)
          · exact ⟨hyA, hyI⟩
        · rintro ⟨hyA, hyI⟩
          exact ⟨Or.inr hyA, hyI⟩
      rw [hinter]
      exact hA𝒢 i
    · intro A₁ h₁ A₂ h₂ hEq
      have hx₁ : x ∉ A₁ := (Finset.mem_filter.mp h₁).2
      have hx₂ : x ∉ A₂ := (Finset.mem_filter.mp h₂).2
      have her := congrArg (fun S ↦ S.erase x) hEq
      simpa [hx₁, hx₂] using her
    · intro B hB
      obtain ⟨hB𝒢, hxB⟩ := Finset.mem_filter.mp hB
      refine ⟨B.erase x, Finset.mem_filter.mpr ⟨?_, Finset.notMem_erase x B⟩,
        Finset.insert_erase hxB⟩
      rw [mem_iterDisjointOcc_sharpFamily_iff hs hsn] at hB𝒢 ⊢
      intro i
      have hinter : B.erase x ∩ sharpBlock s n i = B ∩ sharpBlock s n i := by
        ext y
        simp only [Finset.mem_inter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, hyB⟩, hyI⟩
          exact ⟨hyB, hyI⟩
        · rintro ⟨hyB, hyI⟩
          exact ⟨⟨fun hyx ↦ hx i (hyx ▸ hyI), hyB⟩, hyI⟩
      rw [hinter]
      exact hB𝒢 i
  change 2 * (sectionOut x 𝒢).card = 𝒢.card
  omega

/-- Exact count for a coordinate $x \in I_j$:
$$2^{2r + 1} \cdot \bigl|\mathcal{F}_n^{\Box (s - 1)}(\overline{x})\bigr| =
  \left(2^{2r} - \binom{2r}{r}\right) \cdot \bigl|\mathcal{F}_n^{\Box (s - 1)}\bigr|,$$
where $r = \mathrm{sharpBlockRadius}\ s\ n$. -/
theorem sectionOut_sharpFamily_exact_of_mem_block {s n : ℕ}
    (hs : 2 ≤ s) (hsn : s - 1 ≤ n) {j : Fin (s - 1)} {x : Fin n}
    (hxj : x ∈ sharpBlock s n j) :
    2 ^ (2 * sharpBlockRadius s n + 1) *
        (sectionOut x (iterDisjointOcc (sharpFamily s n) (s - 1))).card =
      (2 ^ (2 * sharpBlockRadius s n) - (2 * sharpBlockRadius s n).choose (sharpBlockRadius s n)) *
        (iterDisjointOcc (sharpFamily s n) (s - 1)).card := by
  let r := sharpBlockRadius s n
  let Ij := sharpBlock s n j
  let Ij' := Ij.erase x
  have hIj_card : Ij.card = 2 * r + 1 := card_sharpBlock hs hsn j
  have hIj'_card : Ij'.card = 2 * r := by
    have h1 : Ij'.card = Ij.card - 1 := Finset.card_erase_of_mem hxj
    omega
  let 𝒢 := iterDisjointOcc (sharpFamily s n) (s - 1)
  let 𝒰 : Finset (Finset (Fin n)) := Finset.univ.filter fun A ↦
    ∀ i : Fin (s - 1), i ≠ j → r + 1 ≤ (A ∩ sharpBlock s n i).card
  have h𝒢_eq : 𝒢 = 𝒰.filter fun A ↦ r + 1 ≤ (A ∩ Ij).card := by
    ext A
    simp only [𝒢, 𝒰, Ij, r, mem_iterDisjointOcc_sharpFamily_iff hs hsn, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro h
      exact ⟨fun i _ ↦ h i, h j⟩
    · rintro ⟨h1, h2⟩ i
      by_cases hij : i = j
      · subst hij; exact h2
      · exact h1 i hij
  have h𝒰_card : 𝒰.card = 2 * 𝒢.card := by
    have hcomp_eq : 𝒰 \ 𝒢 = 𝒰.filter fun A ↦ ¬(r + 1 ≤ (A ∩ Ij).card) := by
      ext A
      rw [h𝒢_eq]
      simp only [Finset.mem_sdiff, Finset.mem_filter]
      tauto
    have hbij : 𝒢.card = (𝒰 \ 𝒢).card := by
      refine Finset.card_bij (fun A _ ↦ symmDiffBlock Ij A) ?_ ?_ ?_
      · intro A hA
        rw [h𝒢_eq, Finset.mem_filter] at hA
        rw [hcomp_eq, Finset.mem_filter]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hij ↦ ?_⟩, ?_⟩
        · rw [symmDiffBlock_inter_of_disjoint (sharpBlock_pairwise_disjoint s n hij.symm)]
          exact (Finset.mem_filter.mp hA.1).2 i hij
        · have hsum := card_symmDiffBlock_inter_self Ij A
          have hA2 := hA.2
          omega
      · intro A₁ _ A₂ _ hEq
        exact (symmDiffBlock_involutive Ij).injective hEq
      · intro B hB
        rw [hcomp_eq, Finset.mem_filter] at hB
        refine ⟨symmDiffBlock Ij B, ?_, symmDiffBlock_involutive Ij B⟩
        rw [h𝒢_eq, Finset.mem_filter]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hij ↦ ?_⟩, ?_⟩
        · rw [symmDiffBlock_inter_of_disjoint (sharpBlock_pairwise_disjoint s n hij.symm)]
          exact (Finset.mem_filter.mp hB.1).2 i hij
        · have hsum := card_symmDiffBlock_inter_self Ij B
          have hB2 := hB.2
          omega
    have h𝒢_sub : 𝒢 ⊆ 𝒰 := by
      rw [h𝒢_eq]; exact Finset.filter_subset _ _
    have hsdiff := Finset.card_sdiff_of_subset h𝒢_sub
    omega
  let 𝒰x := 𝒰.filter fun A ↦ x ∉ A
  have h𝒰x_card : 2 * 𝒰x.card = 𝒰.card := by
    let 𝒰in := 𝒰.filter fun A ↦ x ∈ A
    have hbij : 𝒰x.card = 𝒰in.card := by
      refine Finset.card_bij (fun A _ ↦ insert x A) ?_ ?_ ?_
      · intro A hA
        obtain ⟨hA𝒰, hxA⟩ := Finset.mem_filter.mp hA
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hij ↦ ?_⟩,
          Finset.mem_insert_self x A⟩
        have hinter : insert x A ∩ sharpBlock s n i = A ∩ sharpBlock s n i := by
          ext y
          simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hyA, hyI⟩
            · exact absurd hyI (Finset.disjoint_left.mp
                (sharpBlock_pairwise_disjoint s n hij.symm) hxj)
            · exact ⟨hyA, hyI⟩
          · rintro ⟨hyA, hyI⟩
            exact ⟨Or.inr hyA, hyI⟩
        rw [hinter]
        exact (Finset.mem_filter.mp hA𝒰).2 i hij
      · intro A₁ h₁ A₂ h₂ hEq
        have her := congrArg (fun S ↦ S.erase x) hEq
        simpa [(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2] using her
      · intro B hB
        obtain ⟨hB𝒰, hxB⟩ := Finset.mem_filter.mp hB
        refine ⟨B.erase x, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun i hij ↦ ?_⟩, Finset.notMem_erase x B⟩, Finset.insert_erase hxB⟩
        have hinter : B.erase x ∩ sharpBlock s n i = B ∩ sharpBlock s n i := by
          ext y
          simp only [Finset.mem_inter, Finset.mem_erase]
          constructor
          · rintro ⟨⟨_, hyB⟩, hyI⟩
            exact ⟨hyB, hyI⟩
          · rintro ⟨hyB, hyI⟩
            exact ⟨⟨fun hyx ↦ Finset.disjoint_left.mp
              (sharpBlock_pairwise_disjoint s n hij.symm) hxj (hyx ▸ hyI), hyB⟩, hyI⟩
        rw [hinter]
        exact (Finset.mem_filter.mp hB𝒰).2 i hij
    have hsplit : 𝒰in.card + 𝒰x.card = 𝒰.card :=
      card_filter_add_card_filter_not 𝒰 (fun A : Finset (Fin n) ↦ x ∈ A)
    omega
  let 𝒢out := 𝒰x.filter fun A ↦ r + 1 ≤ (A ∩ Ij).card
  let 𝒢low := 𝒰x.filter fun A ↦ (A ∩ Ij).card < r
  let ℳx := 𝒰x.filter fun A ↦ (A ∩ Ij).card = r
  have hsec_eq : (sectionOut x 𝒢).card = 𝒢out.card := by
    rw [card_sectionOut_eq_card_filter]
    congr 1
    ext A
    simp only [𝒢out, 𝒰x, h𝒢_eq, Finset.mem_filter]
    tauto
  have hlow_bij : 𝒢out.card = 𝒢low.card := by
    refine Finset.card_bij (fun A _ ↦ symmDiffBlock Ij' A) ?_ ?_ ?_
    · intro A hA
      obtain ⟨hA𝒰x, hAhi⟩ := Finset.mem_filter.mp hA
      obtain ⟨hA𝒰, hxA⟩ := Finset.mem_filter.mp hA𝒰x
      have hdisj_Ij' : ∀ i : Fin (s - 1), i ≠ j → Disjoint Ij' (sharpBlock s n i) := fun i hij ↦
        Disjoint.mono_left (Finset.erase_subset x Ij)
          (sharpBlock_pairwise_disjoint s n hij.symm)
      have hx_not_sd : x ∉ symmDiffBlock Ij' A := by
        simp [symmDiffBlock, Ij', hxA]
      have hinter_Ij : symmDiffBlock Ij' A ∩ Ij = symmDiffBlock Ij' A ∩ Ij' := by
        ext y
        simp only [Ij', Finset.mem_inter, Finset.mem_erase]
        constructor
        · rintro ⟨hy1, hy2⟩
          exact ⟨hy1, fun hyx ↦ hx_not_sd (hyx ▸ hy1), hy2⟩
        · rintro ⟨hy1, _, hy2⟩
          exact ⟨hy1, hy2⟩
      have hinter_A : A ∩ Ij = A ∩ Ij' := by
        ext y
        simp only [Ij', Finset.mem_inter, Finset.mem_erase]
        constructor
        · rintro ⟨hy1, hy2⟩
          exact ⟨hy1, fun hyx ↦ hxA (hyx ▸ hy1), hy2⟩
        · rintro ⟨hy1, _, hy2⟩
          exact ⟨hy1, hy2⟩
      have hsum := card_symmDiffBlock_inter_self Ij' A
      rw [← hinter_Ij, ← hinter_A] at hsum
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun i hij ↦ ?_⟩, hx_not_sd⟩, by omega⟩
      rw [symmDiffBlock_inter_of_disjoint (hdisj_Ij' i hij)]
      exact (Finset.mem_filter.mp hA𝒰).2 i hij
    · intro A₁ _ A₂ _ hEq
      exact (symmDiffBlock_involutive Ij').injective hEq
    · intro B hB
      obtain ⟨hB𝒰x, hBlo⟩ := Finset.mem_filter.mp hB
      obtain ⟨hB𝒰, hxB⟩ := Finset.mem_filter.mp hB𝒰x
      have hdisj_Ij' : ∀ i : Fin (s - 1), i ≠ j → Disjoint Ij' (sharpBlock s n i) := fun i hij ↦
        Disjoint.mono_left (Finset.erase_subset x Ij)
          (sharpBlock_pairwise_disjoint s n hij.symm)
      have hx_not_sd : x ∉ symmDiffBlock Ij' B := by
        simp [symmDiffBlock, Ij', hxB]
      have hinter_Ij : symmDiffBlock Ij' B ∩ Ij = symmDiffBlock Ij' B ∩ Ij' := by
        ext y
        simp only [Ij', Finset.mem_inter, Finset.mem_erase]
        constructor
        · rintro ⟨hy1, hy2⟩
          exact ⟨hy1, fun hyx ↦ hx_not_sd (hyx ▸ hy1), hy2⟩
        · rintro ⟨hy1, _, hy2⟩
          exact ⟨hy1, hy2⟩
      have hinter_B : B ∩ Ij = B ∩ Ij' := by
        ext y
        simp only [Ij', Finset.mem_inter, Finset.mem_erase]
        constructor
        · rintro ⟨hy1, hy2⟩
          exact ⟨hy1, fun hyx ↦ hxB (hyx ▸ hy1), hy2⟩
        · rintro ⟨hy1, _, hy2⟩
          exact ⟨hy1, hy2⟩
      have hsum := card_symmDiffBlock_inter_self Ij' B
      rw [← hinter_Ij, ← hinter_B] at hsum
      refine ⟨symmDiffBlock Ij' B, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hij ↦ ?_⟩, hx_not_sd⟩, by omega⟩,
        symmDiffBlock_involutive Ij' B⟩
      rw [symmDiffBlock_inter_of_disjoint (hdisj_Ij' i hij)]
      exact (Finset.mem_filter.mp hB𝒰).2 i hij
  have h𝒰x_split : 𝒰x.card = 2 * 𝒢out.card + ℳx.card := by
    have hdisj1 : Disjoint 𝒢out 𝒢low := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hdisj2 : Disjoint (𝒢out ∪ 𝒢low) ℳx :=
      Finset.disjoint_left.mpr fun A h1 h2 ↦ by
        simp only [𝒢out, 𝒢low, ℳx, Finset.mem_union, Finset.mem_filter] at h1 h2
        rcases h1 with ⟨_, h1'⟩ | ⟨_, h1'⟩ <;> obtain ⟨_, h2'⟩ := h2 <;> omega
    have hunion : (𝒢out ∪ 𝒢low) ∪ ℳx = 𝒰x := by
      ext A
      simp only [𝒢out, 𝒢low, ℳx, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((h | h) | h) <;> exact h.1
      · intro hA
        by_cases h1 : r + 1 ≤ (A ∩ Ij).card
        · exact Or.inl (Or.inl ⟨hA, h1⟩)
        · by_cases h2 : (A ∩ Ij).card = r
          · exact Or.inr ⟨hA, h2⟩
          · exact Or.inl (Or.inr ⟨hA, by omega⟩)
    have hcard_u := Finset.card_union_of_disjoint hdisj2
    rw [hunion, Finset.card_union_of_disjoint hdisj1] at hcard_u
    omega
  let 𝒰' : Finset (Finset (Fin n)) := Finset.univ.filter fun B ↦
    Disjoint B Ij ∧ ∀ i : Fin (s - 1), i ≠ j → r + 1 ≤ (B ∩ sharpBlock s n i).card
  have hdecomp_𝒰x : 𝒰x.card = 𝒰'.card * 2 ^ (2 * r) := by
    have heq_img : 𝒰x = (𝒰' ×ˢ Ij'.powerset).image fun p ↦ p.1 ∪ p.2 := by
      ext A
      simp only [𝒰x, 𝒰, 𝒰', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_product, Finset.mem_powerset]
      constructor
      · rintro ⟨hA, hxA⟩
        refine ⟨(A \ Ij, A ∩ Ij'), ⟨⟨Finset.sdiff_disjoint, fun i hij ↦ ?_⟩, ?_⟩, ?_⟩
        · have hinter : (A \ Ij) ∩ sharpBlock s n i = A ∩ sharpBlock s n i := by
            ext y
            simp only [Finset.mem_inter, Finset.mem_sdiff]
            exact ⟨fun ⟨⟨hyA, _⟩, hyI⟩ ↦ ⟨hyA, hyI⟩,
              fun ⟨hyA, hyI⟩ ↦ ⟨⟨hyA, fun hyJ ↦ Finset.disjoint_left.mp
                (sharpBlock_pairwise_disjoint s n hij.symm) hyJ hyI⟩, hyI⟩⟩
          rw [hinter]
          exact hA i hij
        · exact Finset.inter_subset_right
        · ext y
          simp only [Ij', Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_erase]
          by_cases hyx : y = x
          · subst hyx; simp [hxA]
          · by_cases hyJ : y ∈ Ij <;> simp [hyx, hyJ]
      · rintro ⟨⟨B, C⟩, ⟨⟨hBIj, hB⟩, hCIj'⟩, rfl⟩
        have hCIj : C ⊆ Ij := hCIj'.trans (Finset.erase_subset x Ij)
        refine ⟨fun i hij ↦ ?_, fun hxBC ↦ ?_⟩
        · have hinter : (B ∪ C) ∩ sharpBlock s n i = B ∩ sharpBlock s n i := by
            ext y
            simp only [Finset.mem_inter, Finset.mem_union]
            exact ⟨fun ⟨hyBC, hyI⟩ ↦ ⟨hyBC.resolve_right fun hyC ↦
              Finset.disjoint_left.mp (sharpBlock_pairwise_disjoint s n hij.symm)
                (hCIj hyC) hyI, hyI⟩,
              fun ⟨hyB, hyI⟩ ↦ ⟨Or.inl hyB, hyI⟩⟩
          rw [hinter]
          exact hB i hij
        · rcases Finset.mem_union.mp hxBC with hxB | hxC
          · exact Finset.disjoint_left.mp hBIj hxB hxj
          · exact (Finset.mem_erase.mp (hCIj' hxC)).1 rfl
    have hinj := union_injOn_of_disjoint (ℬ := 𝒰') (𝒞 := Ij'.powerset) Ij
      (fun B hB ↦ by simp only [𝒰', Finset.mem_filter] at hB; exact hB.2.1)
      (fun C hC ↦ (Finset.mem_powerset.mp hC).trans (Finset.erase_subset x Ij))
    rw [heq_img, Finset.card_image_of_injOn (by rwa [Finset.coe_product]), Finset.card_product,
      Finset.card_powerset, hIj'_card]
  have hdecomp_ℳx : ℳx.card = 𝒰'.card * (2 * r).choose r := by
    have heq_img : ℳx = (𝒰' ×ˢ Ij'.powersetCard r).image fun p ↦ p.1 ∪ p.2 := by
      ext A
      simp only [ℳx, 𝒰x, 𝒰, 𝒰', Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_product, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨hA, hxA⟩, hAcard⟩
        have hinter_eq : A ∩ Ij' = A ∩ Ij := by
          ext y
          simp only [Ij', Finset.mem_inter, Finset.mem_erase]
          exact ⟨fun ⟨hy1, _, hy2⟩ ↦ ⟨hy1, hy2⟩,
            fun ⟨hy1, hy2⟩ ↦ ⟨hy1, fun hyx ↦ hxA (hyx ▸ hy1), hy2⟩⟩
        refine ⟨(A \ Ij, A ∩ Ij'), ⟨⟨Finset.sdiff_disjoint, fun i hij ↦ ?_⟩,
          Finset.inter_subset_right, hinter_eq ▸ hAcard⟩, ?_⟩
        · have hinter : (A \ Ij) ∩ sharpBlock s n i = A ∩ sharpBlock s n i := by
            ext y
            simp only [Finset.mem_inter, Finset.mem_sdiff]
            exact ⟨fun ⟨⟨hyA, _⟩, hyI⟩ ↦ ⟨hyA, hyI⟩,
              fun ⟨hyA, hyI⟩ ↦ ⟨⟨hyA, fun hyJ ↦ Finset.disjoint_left.mp
                (sharpBlock_pairwise_disjoint s n hij.symm) hyJ hyI⟩, hyI⟩⟩
          rw [hinter]
          exact hA i hij
        · ext y
          simp only [Ij', Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_erase]
          by_cases hyx : y = x
          · subst hyx; simp [hxA]
          · by_cases hyJ : y ∈ Ij <;> simp [hyx, hyJ]
      · rintro ⟨⟨B, C⟩, ⟨⟨hBIj, hB⟩, hCIj', hCcard⟩, rfl⟩
        have hCIj : C ⊆ Ij := hCIj'.trans (Finset.erase_subset x Ij)
        have hinter_J : (B ∪ C) ∩ Ij = C := by
          ext y
          simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨hy, hyI⟩ ↦ hy.resolve_left fun hyB ↦
            Finset.disjoint_left.mp hBIj hyB hyI,
            fun hyC ↦ ⟨Or.inr hyC, hCIj hyC⟩⟩
        refine ⟨⟨fun i hij ↦ ?_, fun hxBC ↦ ?_⟩, ?_⟩
        · have hinter : (B ∪ C) ∩ sharpBlock s n i = B ∩ sharpBlock s n i := by
            ext y
            simp only [Finset.mem_inter, Finset.mem_union]
            exact ⟨fun ⟨hyBC, hyI⟩ ↦ ⟨hyBC.resolve_right fun hyC ↦
              Finset.disjoint_left.mp (sharpBlock_pairwise_disjoint s n hij.symm)
                (hCIj hyC) hyI, hyI⟩,
              fun ⟨hyB, hyI⟩ ↦ ⟨Or.inl hyB, hyI⟩⟩
          rw [hinter]
          exact hB i hij
        · rcases Finset.mem_union.mp hxBC with hxB | hxC
          · exact Finset.disjoint_left.mp hBIj hxB hxj
          · exact (Finset.mem_erase.mp (hCIj' hxC)).1 rfl
        · dsimp only
          rw [hinter_J]
          exact hCcard
    have hinj := union_injOn_of_disjoint (ℬ := 𝒰') (𝒞 := Ij'.powersetCard r) Ij
      (fun B hB ↦ by simp only [𝒰', Finset.mem_filter] at hB; exact hB.2.1)
      (fun C hC ↦ (Finset.mem_powersetCard.mp hC).1.trans (Finset.erase_subset x Ij))
    rw [heq_img, Finset.card_image_of_injOn (by rwa [Finset.coe_product]), Finset.card_product,
      Finset.card_powersetCard, hIj'_card]
  have hpow_succ : 2 ^ (2 * r + 1) = 2 * 2 ^ (2 * r) := by ring
  have htwo_gout : 2 * 𝒢out.card = 𝒰x.card - ℳx.card := by omega
  have h𝒰x_eq_𝒢 : 𝒰x.card = 𝒢.card := by omega
  have hmain_nat : 2 ^ (2 * r + 1) * 𝒢out.card = (2 ^ (2 * r) - (2 * r).choose r) * 𝒢.card := by
    calc 2 ^ (2 * r + 1) * 𝒢out.card
        = 2 ^ (2 * r) * (2 * 𝒢out.card) := by rw [hpow_succ]; ring
      _ = 2 ^ (2 * r) * (𝒰x.card - ℳx.card) := by rw [htwo_gout]
      _ = 2 ^ (2 * r) * (𝒰'.card * (2 ^ (2 * r) - (2 * r).choose r)) := by
            rw [hdecomp_𝒰x, hdecomp_ℳx, ← Nat.mul_sub_left_distrib]
      _ = (2 ^ (2 * r) - (2 * r).choose r) * (𝒰'.card * 2 ^ (2 * r)) := by ring
      _ = (2 ^ (2 * r) - (2 * r).choose r) * 𝒢.card := by
            rw [← hdecomp_𝒰x, h𝒰x_eq_𝒢]
  change 2 ^ (2 * r + 1) * (sectionOut x 𝒢).card = (2 ^ (2 * r) - (2 * r).choose r) * 𝒢.card
  rw [hsec_eq]
  exact hmain_nat

/-- Minimum lower-section ratio
$$\min_{x \in \mathrm{Fin}\ n} \frac{\bigl|\mathcal{F}_n^{\Box (s - 1)}(\overline{x})\bigr|}
  {\bigl|\mathcal{F}_n^{\Box (s - 1)}\bigr|}$$
for the sharpness sequence $\mathcal{F}_n$. -/
@[nolint defsWithUnderscore]
noncomputable def minSectionRatioSharp (s n : ℕ) (hn : 0 < n) : ℝ :=
  (Finset.univ : Finset (Fin n)).inf'
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
    fun x ↦
      ((sectionOut x (iterDisjointOcc (sharpFamily s n) (s - 1))).card : ℝ) /
        ((iterDisjointOcc (sharpFamily s n) (s - 1)).card : ℝ)

theorem minSectionRatioSharp_def (s n : ℕ) (hn : 0 < n) :
    minSectionRatioSharp s n hn =
      (Finset.univ : Finset (Fin n)).inf'
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
        fun x ↦
          ((sectionOut x (iterDisjointOcc (sharpFamily s n) (s - 1))).card : ℝ) /
            ((iterDisjointOcc (sharpFamily s n) (s - 1)).card : ℝ) := by rfl

/-- Exact formula for the minimum section ratio of $\mathcal{F}_n^{\Box (s - 1)}$:
$$\min_{x \in [n]} \frac{\bigl|\mathcal{F}_n^{\Box (s - 1)}(\overline{x})\bigr|}
  {\bigl|\mathcal{F}_n^{\Box (s - 1)}\bigr|}
  = \frac{1}{2} - \frac{1}{2^{2r + 1}} \binom{2r}{r}.$$ -/
theorem minSectionRatioSharp_eq {s n : ℕ} (hs : 2 ≤ s) (hsn : s - 1 ≤ n) (hn : 0 < n) :
    minSectionRatioSharp s n hn =
      1 / 2 - ((2 * sharpBlockRadius s n).choose (sharpBlockRadius s n) : ℝ) /
        (2 : ℝ) ^ (2 * sharpBlockRadius s n + 1) := by
  let r := sharpBlockRadius s n
  let 𝒢 := iterDisjointOcc (sharpFamily s n) (s - 1)
  have h𝒢_pos : (0 : ℝ) < (𝒢.card : ℝ) :=
    Nat.cast_pos.mpr (card_iterDisjointOcc_sharpFamily_pos hs hsn)
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * r + 1) := by positivity
  have hpow_succ : (2 : ℝ) ^ (2 * r + 1) = 2 * (2 : ℝ) ^ (2 * r) := by ring
  have hcho_nat : (2 * r).choose r ≤ 2 ^ (2 * r) :=
    Nat.choose_le_two_pow (n := 2 * r) (k := r)
  have hx_mem : ∀ {j : Fin (s - 1)} {x : Fin n}, x ∈ sharpBlock s n j →
      ((sectionOut x 𝒢).card : ℝ) / (𝒢.card : ℝ) =
        1 / 2 - ((2 * r).choose r : ℝ) / (2 : ℝ) ^ (2 * r + 1) := by
    intro j x hxj
    have hexact := sectionOut_sharpFamily_exact_of_mem_block hs hsn hxj
    have hexact_r : (2 : ℝ) ^ (2 * r + 1) * ((sectionOut x 𝒢).card : ℝ) =
        ((2 : ℝ) ^ (2 * r) - ((2 * r).choose r : ℝ)) * (𝒢.card : ℝ) := by
      have hcast : ((2 ^ (2 * r + 1) * (sectionOut x 𝒢).card : ℕ) : ℝ) =
          (((2 ^ (2 * r) - (2 * r).choose r) * 𝒢.card : ℕ) : ℝ) := by
        exact_mod_cast hexact
      push_cast [Nat.cast_sub hcho_nat] at hcast
      exact hcast
    rw [div_eq_iff (ne_of_gt h𝒢_pos)]
    apply mul_left_cancel₀ (ne_of_gt hpow_pos)
    calc (2 : ℝ) ^ (2 * r + 1) * ((sectionOut x 𝒢).card : ℝ)
        = ((2 : ℝ) ^ (2 * r) - ((2 * r).choose r : ℝ)) * (𝒢.card : ℝ) := hexact_r
      _ = (2 : ℝ) ^ (2 * r + 1) *
            ((1 / 2 - ((2 * r).choose r : ℝ) / (2 : ℝ) ^ (2 * r + 1)) * (𝒢.card : ℝ)) := by
            rw [← mul_assoc, mul_sub, mul_div_cancel₀ _ (ne_of_gt hpow_pos), hpow_succ]
            ring
  dsimp [minSectionRatioSharp]
  refine le_antisymm ?_ ?_
  · let i₀ : Fin (s - 1) := ⟨0, by omega⟩
    let x₀ : Fin n := ⟨0, hn⟩
    have hx₀_mem : x₀ ∈ sharpBlock s n i₀ := by
      simp [sharpBlock, x₀, i₀, sharpBlockSize]
    exact (Finset.inf'_le _ (Finset.mem_univ x₀)).trans_eq (hx_mem hx₀_mem)
  · refine Finset.le_inf' _ _ fun x _ ↦ ?_
    by_cases hex : ∃ j : Fin (s - 1), x ∈ sharpBlock s n j
    · obtain ⟨j, hxj⟩ := hex
      exact (hx_mem hxj).ge
    · push Not at hex
      have hhalf := two_mul_card_sectionOut_sharpFamily_of_notMem_blocks hs hsn hex
      have hhalf_r : ((sectionOut x 𝒢).card : ℝ) / (𝒢.card : ℝ) = 1 / 2 := by
        have hcast : (2 : ℝ) * ((sectionOut x 𝒢).card : ℝ) = (𝒢.card : ℝ) := by
          exact_mod_cast hhalf
        rw [div_eq_iff (ne_of_gt h𝒢_pos)]
        linarith
      rw [hhalf_r]
      have hnonneg : (0 : ℝ) ≤ ((2 * r).choose r : ℝ) / (2 : ℝ) ^ (2 * r + 1) := by positivity
      linarith

private lemma centralBinom_sq_bound (r : ℕ) :
    (r + 1) * ((2 * r).choose r) ^ 2 ≤ 16 ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hsucc : (r + 1) * (2 * (r + 1)).choose (r + 1) =
        2 * (2 * r + 1) * (2 * r).choose r := by
      have h1 : 2 * (r + 1) = (2 * r + 1) + 1 := by ring
      have hsymm : (2 * r + 1).choose (r + 1) = (2 * r + 1).choose r := by
        have h2 : 2 * r + 1 = (r + 1) + r := by ring
        rw [h2]
        exact Nat.choose_symm_add
      have hrec : (2 * r + 1).choose (r + 1) * (r + 1) =
          (2 * r + 1) * (2 * r).choose r := by
        have h3 : 2 * r + 1 = (2 * r) + 1 := rfl
        have h4 : (2 * r).choose (r + 1) * (r + 1) = (2 * r).choose r * r := by
          have hsub : 2 * r - r = r := by omega
          simpa [hsub] using Nat.choose_succ_right_eq (2 * r) r
        rw [h3, Nat.choose_succ_succ, add_mul, h4]
        ring
      calc (r + 1) * (2 * (r + 1)).choose (r + 1)
          = (r + 1) * ((2 * r + 1).choose r + (2 * r + 1).choose (r + 1)) := by
              rw [h1, Nat.choose_succ_succ]
        _ = 2 * ((2 * r + 1).choose (r + 1) * (r + 1)) := by rw [hsymm]; ring
        _ = 2 * ((2 * r + 1) * (2 * r).choose r) := by rw [hrec]
        _ = 2 * (2 * r + 1) * (2 * r).choose r := by ring
    have hmul_eq : (r + 1) ^ 3 * ((r + 2) * ((2 * (r + 1)).choose (r + 1)) ^ 2) =
        4 * (r + 2) * (2 * r + 1) ^ 2 * ((r + 1) * ((2 * r).choose r) ^ 2) := by
      calc (r + 1) ^ 3 * ((r + 2) * ((2 * (r + 1)).choose (r + 1)) ^ 2)
          = (r + 1) * (r + 2) * ((r + 1) * (2 * (r + 1)).choose (r + 1)) ^ 2 := by ring
        _ = (r + 1) * (r + 2) * (2 * (2 * r + 1) * (2 * r).choose r) ^ 2 := by rw [hsucc]
        _ = 4 * (r + 2) * (2 * r + 1) ^ 2 * ((r + 1) * ((2 * r).choose r) ^ 2) := by ring
    have hpoly : 4 * (r + 2) * (2 * r + 1) ^ 2 ≤ 16 * (r + 1) ^ 3 := by nlinarith
    have hstep : (r + 1) ^ 3 * ((r + 2) * ((2 * (r + 1)).choose (r + 1)) ^ 2) ≤
        (r + 1) ^ 3 * (16 ^ (r + 1)) := by
      calc (r + 1) ^ 3 * ((r + 2) * ((2 * (r + 1)).choose (r + 1)) ^ 2)
          = 4 * (r + 2) * (2 * r + 1) ^ 2 * ((r + 1) * ((2 * r).choose r) ^ 2) := hmul_eq
        _ ≤ 16 * (r + 1) ^ 3 * 16 ^ r := Nat.mul_le_mul hpoly ih
        _ = (r + 1) ^ 3 * (16 ^ (r + 1)) := by rw [pow_succ']; ring
    exact Nat.le_of_mul_le_mul_left hstep (by positivity)

/-- **Proposition 5.1**: for every fixed integer $s \ge 2$,
the $s$-saturated sequence $\mathcal{F}_n \subseteq 2^{[n]}$ (`sharpFamily s n`) satisfies
$$\lim_{n \to \infty} \frac{\min_{x \in [n]} \bigl|\mathcal{F}_n^{\Box (s - 1)}(\overline{x})\bigr|}
  {\bigl|\mathcal{F}_n^{\Box (s - 1)}\bigr|} = \frac{1}{2}.$$ -/
theorem tendsto_minSectionRatioSharp {s : ℕ} (hs : 2 ≤ s) :
    Tendsto (fun n : ℕ ↦ minSectionRatioSharp s (n + 1) (Nat.succ_pos n))
      atTop (nhds (1 / 2 : ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R, hR⟩ := exists_nat_one_div_lt (mul_pos hε hε)
  refine ⟨(s - 1) * (2 * R + 1), fun n hn ↦ ?_⟩
  have hsn1 : s - 1 ≤ n + 1 := by
    have hs1 : 1 ≤ s - 1 := by omega
    nlinarith
  have hr_ge : R ≤ sharpBlockRadius s (n + 1) :=
    sharpBlockRadius_ge_of_mul_le hs (hn.trans (Nat.le_succ n))
  rw [minSectionRatioSharp_eq hs hsn1 (Nat.succ_pos n), Real.dist_eq]
  set r := sharpBlockRadius s (n + 1)
  have hterm_nonneg : (0 : ℝ) ≤ ((2 * r).choose r : ℝ) / (2 : ℝ) ^ (2 * r + 1) := by positivity
  have habs : |(1 / 2 - ((2 * r).choose r : ℝ) / (2 : ℝ) ^ (2 * r + 1)) - 1 / 2| =
      ((2 * r).choose r : ℝ) / (2 : ℝ) ^ (2 * r + 1) := by
    rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg hterm_nonneg]
  rw [habs]
  have hsq_bound : (((2 * r).choose r : ℝ) / (2 : ℝ) ^ (2 * r + 1)) ^ 2 < ε ^ 2 := by
    have hnat_r : ((r : ℝ) + 1) * ((2 * r).choose r : ℝ) ^ 2 ≤ (16 : ℝ) ^ r := by
      exact_mod_cast centralBinom_sq_bound r
    have h16 : ((2 : ℝ) ^ (2 * r + 1)) ^ 2 = 4 * (16 : ℝ) ^ r := by
      have h2r : ((2 : ℝ) ^ (2 * r)) ^ 2 = (16 : ℝ) ^ r := by
        calc ((2 : ℝ) ^ (2 * r)) ^ 2
            = ((2 : ℝ) ^ 4) ^ r := by rw [← pow_mul, ← pow_mul]; congr 1; ring
          _ = (16 : ℝ) ^ r := by norm_num
      calc ((2 : ℝ) ^ (2 * r + 1)) ^ 2
          = 4 * ((2 : ℝ) ^ (2 * r)) ^ 2 := by rw [pow_succ']; ring
        _ = 4 * (16 : ℝ) ^ r := by rw [h2r]
    have hdiv_le : (((2 * r).choose r : ℝ) / (2 : ℝ) ^ (2 * r + 1)) ^ 2 ≤
        1 / ((r : ℝ) + 1) := by
      rw [div_pow, h16, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hR_le : (1 : ℝ) / ((r : ℝ) + 1) ≤ 1 / ((R : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hr_ge)
    have hε_sq : ε * ε = ε ^ 2 := (sq ε).symm
    linarith
  nlinarith

/-- **Proposition 5.1 (Unshifted `ℕ`-Limit Form)**: for
every fixed integer $s \ge 2$, the minimum lower-section ratio of $\mathcal{F}_n^{\Box (s - 1)}$
converges to $\frac{1}{2}$ as $n \to \infty$ directly along `Filter.atTop` on `ℕ`. -/
theorem tendsto_minSectionRatioSharp' {s : ℕ} (hs : 2 ≤ s) :
    Tendsto (fun n : ℕ ↦ if hn : 0 < n then minSectionRatioSharp s n hn else 0)
      atTop (nhds (1 / 2 : ℝ)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  simpa only [Nat.succ_pos, ↓reduceDIte] using tendsto_minSectionRatioSharp hs

/-- **Proposition 5.1 (Existential Packaging)**: for every
fixed integer $s \ge 2$, there exists a sequence $\mathcal{F}_n \subseteq 2^{\mathrm{Fin}\ n}$
that is $s$-saturated for all $n \ge s - 1$ and has asymptotic minimum section ratio
$\frac{1}{2}$ as $n \to \infty$. -/
theorem exists_sharpFamily_tendsto_half {s : ℕ} (hs : 2 ≤ s) :
    ∃ ℱ : (n : ℕ) → Finset (Finset (Fin n)),
      (∀ n : ℕ, IsMatchingSaturated s (ℱ n)) ∧
      Tendsto
        (fun n : ℕ ↦
          if hn : 0 < n then
            (Finset.univ : Finset (Fin n)).inf'
              (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn))
              (fun x ↦
                ((sectionOut x (iterDisjointOcc (ℱ n) (s - 1))).card : ℝ) /
                  ((iterDisjointOcc (ℱ n) (s - 1)).card : ℝ))
          else 0)
        atTop (nhds (1 / 2 : ℝ)) := by
  refine ⟨fun n ↦ if s - 1 ≤ n then sharpFamily s n else Finset.univ.erase ∅, ?_, ?_⟩
  · intro n
    by_cases hsn : s - 1 ≤ n
    · simp only [hsn, ↓reduceIte]
      exact isMatchingSaturated_sharpFamily hs hsn
    · simp only [hsn, ↓reduceIte]
      have hge : Fintype.card (Fin n) + 2 ≤ s := by
        rw [Fintype.card_fin]
        omega
      rw [isMatchingSaturated_iff]
      refine ⟨Finset.notMem_erase ∅ _, ?_, ?_⟩
      · obtain ⟨ℳ, hℳmatch, hℳcard⟩ :=
          Finset.exists_isSetMatching_card_eq_setMatchingNum
            (Finset.univ.erase (∅ : Finset (Fin n)))
        rw [Finset.isSetMatching_iff] at hℳmatch
        have hbi : (ℳ.biUnion id).card = ∑ A ∈ ℳ, A.card :=
          Finset.card_biUnion fun A hA B hB hne ↦ hℳmatch.2 A hA B hB hne
        have hle_sum : ℳ.card ≤ ∑ A ∈ ℳ, A.card := by
          calc ℳ.card = ∑ _ ∈ ℳ, 1 := by simp
            _ ≤ ∑ A ∈ ℳ, A.card := Finset.sum_le_sum fun A hA ↦
                  Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr
                    (Finset.mem_erase.mp (hℳmatch.1 hA)).1)
        have hle_n : ℳ.card ≤ n :=
          hle_sum.trans (hbi ▸ (Finset.card_le_univ (ℳ.biUnion id)).trans_eq (Fintype.card_fin n))
        omega
      · intro A hAne hAnot
        exact False.elim (hAnot (Finset.mem_erase.mpr ⟨hAne, Finset.mem_univ A⟩))
  · refine (tendsto_minSectionRatioSharp' hs).congr' ?_
    rw [EventuallyEq, eventually_atTop]
    refine ⟨s - 1, fun n hn ↦ ?_⟩
    simp [hn, minSectionRatioSharp]

/-- Non-vacuity witness on `Fin 5` for $s = 3$: `sharpFamily 3 5` is a $3$-saturated family
satisfying $2 \le 3 \le 5 + 1$ with strictly positive algebraic threshold $g(5, 3) \ge 1$. -/
theorem exists_nontrivial_s3_witness :
    ∃ ℱ : Finset (Finset (Fin 5)),
      IsMatchingSaturated 3 ℱ ∧ 2 ≤ 3 ∧ 3 ≤ Fintype.card (Fin 5) + 1 ∧
        0 < binomialThreshold (Fintype.card (Fin 5)) 3 := by
  refine ⟨sharpFamily 3 5, isMatchingSaturated_sharpFamily (by omega) (by omega),
    by omega, by simp, ?_⟩
  rw [Fintype.card_fin]
  by_contra h
  have hlt : binomialThreshold 5 3 < 1 := by omega
  have hgt := binomialThreshold_maximal (n := 5) (s := 3) (t := 1) (by omega) hlt
  rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
    Nat.choose_zero_right, Nat.choose_one_right] at hgt
  exact absurd hgt (by decide)

end SharpnessConstruction

section DomainBoundaryCounterexamples

private lemma card_le_card_ground_of_isSetMatching {α : Type*} [Fintype α]
    {ℳ ℱ : Finset (Finset α)} (hempty : ∅ ∉ ℱ) (hℳ : Finset.IsSetMatching ℳ ℱ) :
    ℳ.card ≤ Fintype.card α := by
  classical
  rw [Finset.isSetMatching_iff] at hℳ
  have hbi : (ℳ.biUnion id).card = ∑ A ∈ ℳ, A.card :=
    Finset.card_biUnion fun A hA B hB hne ↦ hℳ.2 A hA B hB hne
  have hge : ℳ.card ≤ ∑ A ∈ ℳ, A.card := by
    calc ℳ.card = ∑ _ ∈ ℳ, 1 := by simp
      _ ≤ ∑ A ∈ ℳ, A.card := Finset.sum_le_sum fun A hA ↦
            Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr
              fun h0 ↦ hempty (h0 ▸ hℳ.1 hA))
  exact hge.trans (hbi ▸ Finset.card_le_univ _)

/-- Counterexample showing that Proposition 2.4 requires $s \le n + 1$:
for any nonempty finite ground set $\alpha$ ($n = |\alpha| \ge 1$) and any $s \ge n + 2$, the
complete nonempty family $\mathcal{F} = 2^\alpha \setminus \{\emptyset\}$ is $s$-saturated, yet
$\mathcal{F}^{\Box (s - 1)} = \emptyset \ne \{\alpha\} = \overline{\mathcal{F}^c}$. -/
theorem not_compls_compl_eq_of_ge_add_two {α : Type*} [Fintype α] [DecidableEq α]
    {s : ℕ} (hs : Fintype.card α + 2 ≤ s) :
    let ℱ : Finset (Finset α) := Finset.univ.erase ∅
    IsMatchingSaturated s ℱ ∧
      iterDisjointOcc ℱ (s - 1) ≠ ℱᶜᶜˢ := by
  intro ℱ
  rw [isMatchingSaturated_iff]
  refine ⟨⟨Finset.notMem_erase ∅ _, ?_, ?_⟩, ?_⟩
  · obtain ⟨ℳ, hℳmatch, hℳcard⟩ := Finset.exists_isSetMatching_card_eq_setMatchingNum ℱ
    have hle := card_le_card_ground_of_isSetMatching (Finset.notMem_erase ∅ _) hℳmatch
    omega
  · intro A hAne hAnot
    exfalso
    exact hAnot (Finset.mem_erase.mpr ⟨hAne, Finset.mem_univ A⟩)
  · have hemp : iterDisjointOcc ℱ (s - 1) = ∅ := by
      ext G
      simp only [Finset.notMem_empty, iff_false]
      intro hG
      obtain ⟨A, hA, hAdisj, _⟩ := (mem_iterDisjointOcc_iff (by omega : 1 ≤ s - 1)).mp hG
      let ℳ : Finset (Finset α) := Finset.univ.image A
      have hAinj : Function.Injective A := by
        intro i j hij
        by_contra hne
        have hd : Disjoint (A i) (A j) := hAdisj hne
        rw [hij, Finset.disjoint_self_iff_empty] at hd
        exact (Finset.mem_erase.mp (hA j)).1 hd
      have hℳ_match : Finset.IsSetMatching ℳ ℱ := by
        rw [Finset.isSetMatching_iff]
        refine ⟨?_, ?_⟩
        · intro X hX
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hX
          exact hA i
        · intro X₁ h₁ X₂ h₂ hne
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h₁
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h₂
          exact hAdisj (fun h ↦ hne (congrArg A h))
      have hcard_ℳ : ℳ.card = s - 1 := by
        rw [Finset.card_image_of_injective _ hAinj, Finset.card_univ, Fintype.card_fin]
      have hle_ground := card_le_card_ground_of_isSetMatching (Finset.notMem_erase ∅ _) hℳ_match
      omega
    have huniv_mem : (Finset.univ : Finset α) ∈ ℱᶜᶜˢ := by
      simp [ℱ]
    intro hEq
    rw [hEq] at hemp
    rw [hemp] at huniv_mem
    exact Finset.notMem_empty _ huniv_mem

/-- Explicit small counterexample at $n = 1, s = 3$ ($s = n + 2$): on `Fin 1`, the unique
$3$-saturated family $\mathcal{F} = \{\{0\}\}$ has cardinality $1 < \frac{4}{3} =
(1 - \frac{1}{3}) \cdot 2^1$, violating Proposition 2.4 and Theorems 1.1–1.2 without the
$s \le n + 1$ hypothesis. -/
theorem counterexample_fin_one_three :
    let ℱ : Finset (Finset (Fin 1)) := Finset.univ.erase ∅
    IsMatchingSaturated 3 ℱ ∧
      (ℱ.card : ℝ) < (1 - 1 / (3 : ℝ)) * (2 : ℝ) ^ Fintype.card (Fin 1) := by
  intro ℱ
  refine ⟨(not_compls_compl_eq_of_ge_add_two (α := Fin 1) (s := 3) (by simp)).1, ?_⟩
  have hcard : ℱ.card = 1 := by decide
  simp [hcard]
  norm_num

/-- Explicit counterexample showing that Theorem 1.3 (`card_ge_algebraic_threshold`) also
requires $s \le n + 1$: at $n = 1, s = 3$, $\mathcal{F} = \{\{0\}\} \subseteq 2^{\mathrm{Fin}\ 1}$
is $3$-saturated, yet $|\mathcal{F}| = 1 < \frac{4}{3} + \frac{1}{3} \cdot 2^{g(1,3)}$. -/
theorem counterexample_algebraic_threshold_fin_one_three :
    let ℱ : Finset (Finset (Fin 1)) := Finset.univ.erase ∅
    IsMatchingSaturated 3 ℱ ∧
      (ℱ.card : ℝ) < (1 - 1 / (3 : ℝ)) * (2 : ℝ) ^ Fintype.card (Fin 1) +
        ((2 : ℝ) ^ (3 - 1) / (3 : ℝ) - 1) *
          (2 : ℝ) ^ binomialThreshold (Fintype.card (Fin 1)) 3 := by
  intro ℱ
  refine ⟨(not_compls_compl_eq_of_ge_add_two (α := Fin 1) (s := 3) (by simp)).1, ?_⟩
  have hcard : ℱ.card = 1 := by decide
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ binomialThreshold (Fintype.card (Fin 1)) 3 :=
    one_le_pow₀ (by norm_num)
  simp only [hcard, Nat.cast_one, Fintype.card_fin, pow_one]
  norm_num at hpow ⊢
  linarith

/-- Explicit boundary counterexample showing why the $s$-tuple matching formulation (which
implies $\emptyset \notin \mathcal{F}$) is essential rather than the distinct-set matching
number `Finset.setMatchingNum` without $\emptyset \notin \mathcal{F}$: on `Fin 3` with $s = 3$
($2 \le s \le |\mathrm{Fin}\ 3| + 1$), if $\emptyset$ is allowed in
$\mathcal{F} := \{\emptyset\} \cup \{A \subseteq \mathrm{Fin}\ 3 : 0 \in A\}$, then $\mathcal{F}$
satisfies the distinct-set matching condition ($\nu(\mathcal{F}) < 3$ and
$\nu(\mathcal{F} \cup \{A\}) \ge 3$ for every $A \notin \mathcal{F}$), yet Proposition 2.3
(`IsUpperSet`), Proposition 2.4 ($\overline{\mathcal{F}^c} = \mathcal{F}^{\Box 2}$), and
Theorems 1.1–1.3 ($|\mathcal{F}| = 5 < \frac{16}{3}$) all fail. -/
theorem counterexample_empty_allowed_fin_three :
    let ℱ : Finset (Finset (Fin 3)) :=
      insert ∅ (Finset.univ.filter fun A : Finset (Fin 3) ↦ (0 : Fin 3) ∈ A)
    (ℱ.setMatchingNum < 3 ∧
        ∀ A : Finset (Fin 3), A ∉ ℱ → 3 ≤ (insert A ℱ).setMatchingNum) ∧
      ¬ IsUpperSet (ℱ : Set (Finset (Fin 3))) ∧
      ℱᶜᶜˢ ≠ iterDisjointOcc ℱ 2 ∧
      (ℱ.card : ℝ) < (1 - 1 / (3 : ℝ)) * (2 : ℝ) ^ Fintype.card (Fin 3) := by
  intro ℱ
  have hmem_iff : ∀ A : Finset (Fin 3), A ∈ ℱ ↔ A = ∅ ∨ (0 : Fin 3) ∈ A := by
    intro A
    simp only [ℱ, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
  have h0_mem : (∅ : Finset (Fin 3)) ∈ ℱ := Finset.mem_insert_self ∅ _
  have h01_mem : ({0} : Finset (Fin 3)) ∈ ℱ := (hmem_iff {0}).mpr (Or.inr (by decide))
  have huniv_mem : (Finset.univ : Finset (Fin 3)) ∈ ℱ :=
    (hmem_iff Finset.univ).mpr (Or.inr (Finset.mem_univ 0))
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · suffices ℱ.setMatchingNum ≤ 2 by omega
    rw [Finset.setMatchingNum_le_iff]
    intro M hM
    by_contra hgt
    obtain ⟨M₃, hM₃M, hM₃card⟩ := Finset.exists_subset_card_eq (Nat.lt_of_not_ge hgt)
    have hM₃_sub : M₃ ⊆ ℱ := hM₃M.trans hM.1
    have hM₃_disj : ∀ X ∈ M₃, ∀ Y ∈ M₃, X ≠ Y → Disjoint X Y :=
      fun X hX Y hY hXY ↦ hM.2 (hM₃M hX) (hM₃M hY) hXY
    have hcard_pos : (M₃.filter fun A : Finset (Fin 3) ↦ (0 : Fin 3) ∈ A).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro A hA B hB
      by_contra hAB
      rw [Finset.mem_filter] at hA hB
      exact Finset.disjoint_left.mp (hM₃_disj A hA.1 B hB.1 hAB) hA.2 hB.2
    have hcard_empty : (M₃.filter fun A : Finset (Fin 3) ↦ (0 : Fin 3) ∉ A).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro A hA B hB
      rw [Finset.mem_filter] at hA hB
      have hA_eq : A = ∅ := ((hmem_iff A).mp (hM₃_sub hA.1)).resolve_right hA.2
      have hB_eq : B = ∅ := ((hmem_iff B).mp (hM₃_sub hB.1)).resolve_right hB.2
      exact hA_eq.trans hB_eq.symm
    have hpart := card_filter_add_card_filter_not M₃ (fun A : Finset (Fin 3) ↦ (0 : Fin 3) ∈ A)
    omega
  · intro A hAnot
    have hAne : A ≠ ∅ := fun h ↦ hAnot ((hmem_iff A).mpr (Or.inl h))
    have h0A : (0 : Fin 3) ∉ A := fun h ↦ hAnot ((hmem_iff A).mpr (Or.inr h))
    have hneA0 : A ≠ ({0} : Finset (Fin 3)) := fun h ↦ h0A (h ▸ Finset.mem_singleton_self 0)
    have hne0e : ({0} : Finset (Fin 3)) ≠ ∅ := by decide
    let M : Finset (Finset (Fin 3)) := {A, ({0} : Finset (Fin 3)), ∅}
    have hM : Finset.IsSetMatching M (insert A ℱ) := by
      rw [Finset.isSetMatching_iff]
      refine ⟨?_, ?_⟩
      · intro X hX
        simp only [M, Finset.mem_insert, Finset.mem_singleton] at hX
        rcases hX with hXA | rfl | rfl
        · rw [hXA]
          exact Finset.mem_insert_self A ℱ
        · exact Finset.mem_insert_of_mem h01_mem
        · exact Finset.mem_insert_of_mem h0_mem
      · intro X hX Y hY hXY
        simp only [M, Finset.mem_insert, Finset.mem_singleton] at hX hY
        rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl
        · exact (hXY rfl).elim
        · exact Finset.disjoint_singleton_right.mpr h0A
        · exact Finset.disjoint_empty_right X
        · exact Finset.disjoint_singleton_left.mpr h0A
        · exact (hXY rfl).elim
        · exact Finset.disjoint_empty_right _
        · exact Finset.disjoint_empty_left Y
        · exact Finset.disjoint_empty_left _
        · exact (hXY rfl).elim
    have hMcard : M.card = 3 := by
      dsimp [M]
      rw [Finset.card_insert_of_notMem, Finset.card_pair hne0e]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hneA0, hAne⟩
    have hle := Finset.le_setMatchingNum_of_isSetMatching hM
    rwa [hMcard] at hle
  · intro hupper
    have h1_mem : ({1} : Finset (Fin 3)) ∈ ℱ :=
      hupper (Finset.empty_subset {1}) h0_mem
    exact absurd ((hmem_iff {1}).mp h1_mem) (by decide)
  · intro hEq
    have huniv_occ : (Finset.univ : Finset (Fin 3)) ∈ iterDisjointOcc ℱ 2 := by
      rw [show (2 : ℕ) = 1 + 1 by rfl, iterDisjointOcc_succ_of_pos ℱ le_rfl, iterDisjointOcc_one,
        Finset.mem_disjSups]
      exact ⟨∅, h0_mem, Finset.univ, huniv_mem, Finset.disjoint_empty_left _, Finset.empty_union _⟩
    have huniv_not_compls : (Finset.univ : Finset (Fin 3)) ∉ ℱᶜᶜˢ := by
      rw [Finset.mem_compls, Finset.mem_compl, Finset.compl_univ, not_not]
      exact h0_mem
    rw [← hEq] at huniv_occ
    exact huniv_not_compls huniv_occ
  · have hcard : ℱ.card = 5 := by decide
    simp [hcard]
    norm_num

end DomainBoundaryCounterexamples

end Papers.arxiv_2603_18948
