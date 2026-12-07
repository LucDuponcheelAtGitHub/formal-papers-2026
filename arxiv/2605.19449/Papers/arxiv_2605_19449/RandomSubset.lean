module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Stefan Weltge and Konrad Zyhalko,
"On the number of finite additive 2-bases", arXiv:2605.19449 (v2),
https://arxiv.org/abs/2605.19449v2. Original paper copyright (c) 2026 Stefan Weltge and
Konrad Zyhalko, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
Section 5). Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.UniformOn
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Random Subsets of Initial Intervals and Missing Sumset Elements

This module formalizes the probabilistic analysis of uniformly random subsets of initial intervals
$\{0, 1, \dots, n\}$ and their sumsets $X + X$ from Stefan Weltge and Konrad Zyhalko,
*On the number of finite additive 2-bases* (`arXiv:2605.19449v2`).

Given pairwise disjoint $2$-element subsets $B_i \subseteq u$ of a finite set $u$, a uniformly
random subset $X \subseteq u$ fails to contain each $B_i$ with probability $3/4$, and these
non-inclusion events are mutually independent. Specializing to $u = \{0, \dots, n\}$ and the
disjoint pairs $\{i, k - i\}$ for $1 \le i \le \lceil k / 2 \rceil - 1$ bounds the probability that
$k \in \{0, \dots, n + 1\}$ is omitted from $X + X$ by $(3/4)^{k/2 - 1}$, bounds the expected
number of ungenerated elements in $\{0, \dots, n\} \setminus (X + X)$ by $10$, and yields via
Markov's inequality that $|[n]_0 \setminus (X + X)| > 20$ occurs with probability at most $1/2$.

## Main declarations

- `ProbabilityTheory.card_filter_powerset_forall_not_subset_mul_four_pow`: exact cardinality
  identity $|\{X \subseteq u : \forall i \in I,\, B_i \not\subseteq X\}| \cdot 4^{|I|} =
  3^{|I|} \cdot 2^{|u|}$ for pairwise disjoint $2$-element subsets $B_i \subseteq u$.
- `ProbabilityTheory.uniformOn_powerset_forall_not_subset`: joint probability $(3/4)^{|I|}$ under
  `uniformOn u.powerset` that a random subset of $u$ avoids containing all $B_i$ ($i \in I$).
- `ProbabilityTheory.uniformOn_powerset_not_subset_of_card_two`: a uniformly random subset of $u$
  fails to contain a given $2$-element subset $b \subseteq u$ with probability $3/4$.
- `ProbabilityTheory.iIndepSet_uniformOn_powerset_not_subset`: mutual independence of the events
  $\{X \subseteq u : B_i \not\subseteq X\}$ ($i \in I$) under `uniformOn u.powerset`.
- `ProbabilityTheory.card_filter_powerset_Iic_notMem_add_self_le`: counting upper bound
  $|\{X \subseteq [n]_0 : k \notin X + X\}| \le 2^{n + 1} (3/4)^{k/2 - 1}$ for
  $k \in [n + 1]_0$.
- `ProbabilityTheory.uniformOn_powerset_Iic_notMem_add_self_le` and
  `ProbabilityTheory.measureReal_notMem_add_self_le`: upper bound
  $\mathbb{P}[k \notin X + X] \le (3/4)^{k/2 - 1}$ for $k \in [n + 1]_0$.
- `ProbabilityTheory.integrable_card_sdiff_add_self`: Bochner integrability of
  $|[n]_0 \setminus (X + X)|$ for any random variable $X$ uniformly distributed on the powerset of
  $[n]_0$.
- `ProbabilityTheory.integral_uniformOn_powerset_Iic_card_sdiff_add_self_le` and
  `ProbabilityTheory.integral_card_sdiff_add_self_le`: expectation bound
  $\mathbb{E}[|[n]_0 \setminus (X + X)|] \le 10$.
- `ProbabilityTheory.measureReal_lt_card_sdiff_add_self_le` and
  `ProbabilityTheory.uniformOn_powerset_Iic_lt_card_sdiff_add_self_le`: Markov tail bound
  $\mathbb{P}[|[n]_0 \setminus (X + X)| > 20] \le 1/2$.

## Source correspondence

- `\label{lemNotGenerated}` (`main.tex`, lines 59–76):
  `ProbabilityTheory.card_filter_powerset_forall_not_subset_mul_four_pow`,
  `ProbabilityTheory.uniformOn_powerset_forall_not_subset`,
  `ProbabilityTheory.uniformOn_powerset_not_subset_of_card_two`,
  `ProbabilityTheory.iIndepSet_uniformOn_powerset_not_subset`,
  `ProbabilityTheory.card_filter_powerset_Iic_notMem_add_self_le`,
  `ProbabilityTheory.uniformOn_powerset_Iic_notMem_add_self_le`,
  `ProbabilityTheory.measureReal_notMem_add_self_le`.
- `\label{lemRandom}` (`main.tex`, lines 78–94):
  `ProbabilityTheory.integrable_card_sdiff_add_self`,
  `ProbabilityTheory.integral_uniformOn_powerset_Iic_card_sdiff_add_self_le`,
  `ProbabilityTheory.integral_card_sdiff_add_self_le`.
- Markov tail step in `\label{lemFirstLowerBound}` (`main.tex`, lines 102–106):
  `ProbabilityTheory.measureReal_lt_card_sdiff_add_self_le`,
  `ProbabilityTheory.uniformOn_powerset_Iic_lt_card_sdiff_add_self_le`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Finset
open scoped Pointwise ENNReal

namespace ProbabilityTheory

/-- For any finite family $(B_i)_{i \in I}$ of pairwise disjoint $2$-element subsets of a finite
set $u$, the number of subsets $X \subseteq u$ containing none of the $B_i$ satisfies
$|\{X \subseteq u : \forall i \in I,\, B_i \not\subseteq X\}| \cdot 4^{|I|} =
3^{|I|} \cdot 2^{|u|}$. -/
theorem card_filter_powerset_forall_not_subset_mul_four_pow
    {α ι : Type*} [DecidableEq α] {u : Finset α} {I : Finset ι} {B : ι → Finset α}
    (hsub : ∀ i ∈ I, B i ⊆ u) (hcard : ∀ i ∈ I, #(B i) = 2)
    (hdisj : (I : Set ι).PairwiseDisjoint B) :
    #{X ∈ u.powerset | ∀ i ∈ I, ¬ B i ⊆ X} * 4 ^ #I = 3 ^ #I * 2 ^ #u := by
  induction I using Finset.cons_induction generalizing u with
  | empty => simp
  | cons a J ha ih =>
    set v := u \ B a
    have hBa_sub : B a ⊆ u := hsub a (mem_cons_self a J)
    have hBa_card : #(B a) = 2 := hcard a (mem_cons_self a J)
    have hv_disj : Disjoint v (B a) := sdiff_disjoint
    have hv_union : v ∪ B a = u := sdiff_union_of_subset hBa_sub
    have hu_card : #u = #v + 2 := by
      rw [← hv_union, card_union_of_disjoint hv_disj, hBa_card]
    have hJ_sub : ∀ i ∈ J, B i ⊆ v := by
      intro i hi
      have hne : i ≠ a := fun h ↦ ha (h ▸ hi)
      exact subset_sdiff.mpr
        ⟨hsub i (mem_cons_of_mem hi), hdisj (mem_cons_of_mem hi) (mem_cons_self a J) hne⟩
    have hJ_card : ∀ i ∈ J, #(B i) = 2 := fun i hi ↦ hcard i (mem_cons_of_mem hi)
    have hJ_disj : (J : Set ι).PairwiseDisjoint B :=
      hdisj.subset (coe_subset.mpr (subset_cons ha))
    have h_ih := ih hJ_sub hJ_card hJ_disj
    set S₁ := {Y ∈ v.powerset | ∀ i ∈ J, ¬ B i ⊆ Y}
    set S₂ := {Z ∈ (B a).powerset | ¬ B a ⊆ Z}
    have hS₂_eq : S₂ = (B a).powerset.erase (B a) := by
      ext Z
      simp only [S₂, mem_filter, mem_powerset, mem_erase]
      exact ⟨fun ⟨hZ, hnZ⟩ ↦ ⟨fun h ↦ hnZ (h ▸ Subset.rfl), hZ⟩,
        fun ⟨hne, hZ⟩ ↦ ⟨hZ, fun hsub' ↦ hne (Subset.antisymm hZ hsub')⟩⟩
    have hS₂_card : #S₂ = 3 := by
      rw [hS₂_eq, card_erase_of_mem (mem_powerset.mpr Subset.rfl), card_powerset, hBa_card]
      rfl
    have h_bij : #{X ∈ u.powerset | ∀ i ∈ cons a J ha, ¬ B i ⊆ X} = #(S₁ ×ˢ S₂) := by
      symm
      refine Finset.card_bij (fun p _ ↦ p.1 ∪ p.2) ?_ ?_ ?_
      · rintro ⟨Y, Z⟩ hp
        rcases mem_product.mp hp with ⟨hY, hZ⟩
        rcases mem_filter.mp hY with ⟨hYv, hYJ⟩
        rcases mem_filter.mp hZ with ⟨hZB, hZa⟩
        rw [mem_powerset] at hYv hZB
        rw [mem_filter, mem_powerset]
        refine ⟨union_subset (hYv.trans sdiff_subset) (hZB.trans hBa_sub), fun i hi hBi ↦ ?_⟩
        rcases mem_cons.mp hi with rfl | hiJ
        · apply hZa
          intro x hx
          rcases mem_union.mp (hBi hx) with hxY | hxZ
          · exact absurd hx (disjoint_left.mp hv_disj (hYv hxY))
          · exact hxZ
        · apply hYJ i hiJ
          intro x hx
          rcases mem_union.mp (hBi hx) with hxY | hxZ
          · exact hxY
          · exact absurd (hZB hxZ) (disjoint_left.mp hv_disj (hJ_sub i hiJ hx))
      · rintro ⟨Y₁, Z₁⟩ hp₁ ⟨Y₂, Z₂⟩ hp₂ h_eq
        rcases mem_product.mp hp₁ with ⟨hY₁, hZ₁⟩
        rcases mem_product.mp hp₂ with ⟨hY₂, hZ₂⟩
        have hY₁v : Y₁ ⊆ v := mem_powerset.mp (mem_filter.mp hY₁).1
        have hZ₁B : Z₁ ⊆ B a := mem_powerset.mp (mem_filter.mp hZ₁).1
        have hY₂v : Y₂ ⊆ v := mem_powerset.mp (mem_filter.mp hY₂).1
        have hZ₂B : Z₂ ⊆ B a := mem_powerset.mp (mem_filter.mp hZ₂).1
        have cap_v : ∀ {Y Z : Finset α}, Y ⊆ v → Z ⊆ B a → (Y ∪ Z) ∩ v = Y := by
          intro Y Z hY hZ
          ext x
          simp only [mem_inter, mem_union]
          exact ⟨fun ⟨h, hxv⟩ ↦ h.elim id fun hxz ↦ absurd (hZ hxz) (disjoint_left.mp hv_disj hxv),
            fun hxy ↦ ⟨Or.inl hxy, hY hxy⟩⟩
        have cap_B : ∀ {Y Z : Finset α}, Y ⊆ v → Z ⊆ B a → (Y ∪ Z) ∩ B a = Z := by
          intro Y Z hY hZ
          ext x
          simp only [mem_inter, mem_union]
          exact ⟨fun ⟨h, hxb⟩ ↦
              h.elim (fun hxy ↦ absurd hxb (disjoint_left.mp hv_disj (hY hxy))) id,
            fun hxz ↦ ⟨Or.inr hxz, hZ hxz⟩⟩
        have hYY : Y₁ = Y₂ := by
          rw [← cap_v hY₁v hZ₁B, h_eq, cap_v hY₂v hZ₂B]
        have hZZ : Z₁ = Z₂ := by
          rw [← cap_B hY₁v hZ₁B, h_eq, cap_B hY₂v hZ₂B]
        exact Prod.ext hYY hZZ
      · intro X hX
        rcases mem_filter.mp hX with ⟨hXu, hXnot⟩
        rw [mem_powerset] at hXu
        refine ⟨(X ∩ v, X ∩ B a), mem_product.mpr ⟨?_, ?_⟩, ?_⟩
        · rw [mem_filter, mem_powerset]
          exact ⟨inter_subset_right,
            fun i hi hBi ↦ hXnot i (mem_cons_of_mem hi) (hBi.trans inter_subset_left)⟩
        · rw [mem_filter, mem_powerset]
          exact ⟨inter_subset_right,
            fun hBa ↦ hXnot a (mem_cons_self a J) (hBa.trans inter_subset_left)⟩
        · rw [← inter_union_distrib_left, hv_union, inter_eq_left.mpr hXu]
    rw [h_bij, card_product, hS₂_card, card_cons, hu_card, pow_succ, pow_succ, pow_add]
    calc
      (#S₁ * 3) * (4 ^ #J * 4) = (#S₁ * 4 ^ #J) * 12 := by ring
      _ = (3 ^ #J * 2 ^ #v) * 12 := by rw [h_ih]
      _ = 3 ^ #J * 3 * (2 ^ #v * 2 ^ 2) := by ring

private lemma uniformOn_powerset_ennreal_setOf (u : Finset ℕ) (p : Finset ℕ → Prop)
    [DecidablePred p] :
    uniformOn (u.powerset : Set (Finset ℕ)) {X : Finset ℕ | p X} =
      (#{X ∈ u.powerset | p X} : ℝ≥0∞) / (2 : ℝ≥0∞) ^ #u := by
  have h_eq : ((u.powerset : Set (Finset ℕ)) ∩ {X : Finset ℕ | p X}) =
      (({X ∈ u.powerset | p X} : Finset (Finset ℕ)) : Set (Finset ℕ)) := by
    ext X
    simp
  rw [← uniformOn_inter_self u.powerset.finite_toSet, h_eq, uniformOn_apply_finset,
    inter_eq_right.mpr (filter_subset _ _), card_powerset, Nat.cast_pow, Nat.cast_ofNat]

private lemma uniformOn_powerset_real_setOf (u : Finset ℕ) (p : Finset ℕ → Prop)
    [DecidablePred p] :
    (uniformOn (u.powerset : Set (Finset ℕ))).real {X : Finset ℕ | p X} =
      (#{X ∈ u.powerset | p X} : ℝ) / (2 : ℝ) ^ #u := by
  rw [measureReal_def, uniformOn_powerset_ennreal_setOf, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat]

private lemma uniformOn_powerset_forall_not_subset_ennreal
    {ι : Type*} {u : Finset ℕ} {I : Finset ι} {B : ι → Finset ℕ}
    (hsub : ∀ i ∈ I, B i ⊆ u) (hcard : ∀ i ∈ I, #(B i) = 2)
    (hdisj : (I : Set ι).PairwiseDisjoint B) :
    uniformOn (u.powerset : Set (Finset ℕ)) {X : Finset ℕ | ∀ i ∈ I, ¬ B i ⊆ X} =
      ((3 : ℝ≥0∞) / 4) ^ #I := by
  rw [uniformOn_powerset_ennreal_setOf]
  have h_cnt :
      (#{X ∈ u.powerset | ∀ i ∈ I, ¬ B i ⊆ X} : ℝ≥0∞) * (4 : ℝ≥0∞) ^ #I =
        (3 : ℝ≥0∞) ^ #I * (2 : ℝ≥0∞) ^ #u := by
    exact_mod_cast card_filter_powerset_forall_not_subset_mul_four_pow hsub hcard hdisj
  have h4_ne_zero : (4 : ℝ≥0∞) ^ #I ≠ 0 := pow_ne_zero _ (by norm_num)
  have h4_ne_top : (4 : ℝ≥0∞) ^ #I ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  have h2_ne_zero : (2 : ℝ≥0∞) ^ #u ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2_ne_top : (2 : ℝ≥0∞) ^ #u ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  have h_num :
      (#{X ∈ u.powerset | ∀ i ∈ I, ¬ B i ⊆ X} : ℝ≥0∞) =
        ((3 : ℝ≥0∞) / 4) ^ #I * (2 : ℝ≥0∞) ^ #u := by
    rw [← ENNReal.mul_left_inj h4_ne_zero h4_ne_top, h_cnt]
    calc
      (3 : ℝ≥0∞) ^ #I * (2 : ℝ≥0∞) ^ #u =
          (((3 : ℝ≥0∞) / 4) * 4) ^ #I * (2 : ℝ≥0∞) ^ #u := by
        rw [ENNReal.div_mul_cancel (by norm_num) (by norm_num)]
      _ = ((3 : ℝ≥0∞) / 4) ^ #I * (2 : ℝ≥0∞) ^ #u * (4 : ℝ≥0∞) ^ #I := by
        rw [mul_pow, mul_right_comm]
  rw [h_num, ENNReal.mul_div_cancel_right h2_ne_zero h2_ne_top]

/-- Under the uniform probability measure on the powerset of $u \subseteq \mathbb{N}$, the joint
probability that a random subset $X \subseteq u$ contains none of a pairwise disjoint family
$(B_i)_{i \in I}$ of $2$-element subsets of $u$ equals $(3/4)^{|I|}$. -/
theorem uniformOn_powerset_forall_not_subset
    {ι : Type*} {u : Finset ℕ} {I : Finset ι} {B : ι → Finset ℕ}
    (hsub : ∀ i ∈ I, B i ⊆ u) (hcard : ∀ i ∈ I, #(B i) = 2)
    (hdisj : (I : Set ι).PairwiseDisjoint B) :
    (uniformOn (u.powerset : Set (Finset ℕ))).real
      {X : Finset ℕ | ∀ i ∈ I, ¬ B i ⊆ X} = ((3 : ℝ) / 4) ^ #I := by
  rw [measureReal_def, uniformOn_powerset_forall_not_subset_ennreal hsub hcard hdisj,
    ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat]

/-- Under the uniform probability measure on the powerset of $u \subseteq \mathbb{N}$, the
probability that a random subset $X \subseteq u$ fails to contain a given $2$-element subset
$b \subseteq u$ equals $3/4$. -/
theorem uniformOn_powerset_not_subset_of_card_two {u b : Finset ℕ}
    (hbu : b ⊆ u) (hb : #b = 2) :
    (uniformOn (u.powerset : Set (Finset ℕ))).real {X : Finset ℕ | ¬ b ⊆ X} = 3 / 4 := by
  simpa using uniformOn_powerset_forall_not_subset
    (I := ({()} : Finset Unit)) (B := fun _ ↦ b)
    (fun _ _ ↦ hbu) (fun _ _ ↦ hb) (fun _ _ _ _ h ↦ absurd (Subsingleton.elim _ _) h)

/-- For any pairwise disjoint family $(B_i)_{i \in I}$ of $2$-element subsets of
$u \subseteq \mathbb{N}$, the non-inclusion events $\{X : B_i \not\subseteq X\}$ ($i \in I$) are
mutually independent under the uniform probability measure on the powerset of $u$. -/
theorem iIndepSet_uniformOn_powerset_not_subset
    {ι : Type*} {u : Finset ℕ} {I : Finset ι} {B : ι → Finset ℕ}
    (hsub : ∀ i ∈ I, B i ⊆ u) (hcard : ∀ i ∈ I, #(B i) = 2)
    (hdisj : (I : Set ι).PairwiseDisjoint B) :
    iIndepSet (fun i : I ↦ {X : Finset ℕ | ¬ B i ⊆ X})
      (uniformOn (u.powerset : Set (Finset ℕ))) := by
  rw [iIndepSet_iff_meas_biInter (fun _ ↦ (Set.to_countable _).measurableSet)]
  intro s
  have h_inter : (⋂ i ∈ s, {X : Finset ℕ | ¬ B i ⊆ X}) =
      {X : Finset ℕ | ∀ i ∈ s, ¬ B i ⊆ X} := by
    ext X
    simp
  have hs_disj : (s : Set I).PairwiseDisjoint (fun i : I ↦ B i) :=
    fun i _ j _ hij ↦ hdisj i.2 j.2 (Subtype.val_injective.ne hij)
  have h_single : ∀ i : I,
      uniformOn (u.powerset : Set (Finset ℕ)) {X : Finset ℕ | ¬ B i ⊆ X} =
        (3 : ℝ≥0∞) / 4 := by
    intro i
    simpa using uniformOn_powerset_forall_not_subset_ennreal
      (I := ({()} : Finset Unit)) (B := fun _ ↦ B i)
      (fun _ _ ↦ hsub i i.2) (fun _ _ ↦ hcard i i.2)
      (fun _ _ _ _ h ↦ absurd (Subsingleton.elim _ _) h)
  rw [h_inter, uniformOn_powerset_forall_not_subset_ennreal
    (I := s) (B := fun i : I ↦ B i) (fun i _ ↦ hsub i i.2) (fun i _ ↦ hcard i i.2) hs_disj]
  simp_rw [h_single]
  rw [Finset.prod_const]

/-- For every $n \in \mathbb{N}$ and $k \in \{0, \dots, n + 1\}$, at most
$2^{n + 1} (3/4)^{k/2 - 1}$ subsets $X \subseteq \{0, \dots, n\}$ satisfy $k \notin X + X$. -/
theorem card_filter_powerset_Iic_notMem_add_self_le {n k : ℕ}
    (hk : k ∈ Finset.Iic (n + 1)) :
    (#{X ∈ (Finset.Iic n).powerset | k ∉ X + X} : ℝ) ≤
      (2 : ℝ) ^ (n + 1) * ((3 : ℝ) / 4) ^ ((k : ℝ) / 2 - 1) := by
  have hk_le : k ≤ n + 1 := mem_Iic.mp hk
  set m := (k - 1) / 2
  set I := Finset.Icc 1 m
  let B : ℕ → Finset ℕ := fun i ↦ {i, k - i}
  have hI_card : #I = m := by
    simp [I, Nat.card_Icc]
  have hB_sub : ∀ i ∈ I, B i ⊆ Finset.Iic n := by
    intro i hi
    rcases mem_Icc.mp hi with ⟨hi1, him⟩
    intro x hx
    rw [mem_Iic]
    rcases mem_insert.mp hx with rfl | hx'
    · omega
    · rw [mem_singleton.mp hx']
      omega
  have hB_card : ∀ i ∈ I, #(B i) = 2 := by
    intro i hi
    rcases mem_Icc.mp hi with ⟨hi1, him⟩
    exact card_pair (by omega)
  have hB_disj : (I : Set ℕ).PairwiseDisjoint B := by
    intro i hi j hj hij
    rcases mem_Icc.mp hi with ⟨hi1, him⟩
    rcases mem_Icc.mp hj with ⟨hj1, hjm⟩
    refine Finset.disjoint_left.mpr fun x hxi hxj ↦ ?_
    simp only [B, mem_insert, mem_singleton] at hxi hxj
    omega
  have h_filter_sub :
      {X ∈ (Finset.Iic n).powerset | k ∉ X + X} ⊆
        {X ∈ (Finset.Iic n).powerset | ∀ i ∈ I, ¬ B i ⊆ X} := by
    intro X hX
    rcases mem_filter.mp hX with ⟨hXp, hkX⟩
    rw [mem_filter]
    refine ⟨hXp, fun i hi hBi ↦ hkX ?_⟩
    rcases mem_Icc.mp hi with ⟨hi1, him⟩
    have hi_mem : i ∈ X := hBi (mem_insert_self i _)
    have hki_mem : k - i ∈ X := hBi (mem_insert_of_mem (mem_singleton_self _))
    have h_sum : i + (k - i) = k := by omega
    exact h_sum ▸ add_mem_add hi_mem hki_mem
  have h_card_le :
      (#{X ∈ (Finset.Iic n).powerset | k ∉ X + X} : ℝ) ≤
        (#{X ∈ (Finset.Iic n).powerset | ∀ i ∈ I, ¬ B i ⊆ X} : ℝ) := by
    exact_mod_cast card_le_card h_filter_sub
  have h_cnt :
      (#{X ∈ (Finset.Iic n).powerset | ∀ i ∈ I, ¬ B i ⊆ X} : ℝ) * (4 : ℝ) ^ m =
        (3 : ℝ) ^ m * (2 : ℝ) ^ (n + 1) := by
    have h_nat := card_filter_powerset_forall_not_subset_mul_four_pow hB_sub hB_card hB_disj
    rw [hI_card, Nat.card_Iic] at h_nat
    exact_mod_cast h_nat
  have h_eq :
      (#{X ∈ (Finset.Iic n).powerset | ∀ i ∈ I, ¬ B i ⊆ X} : ℝ) =
        (2 : ℝ) ^ (n + 1) * ((3 : ℝ) / 4) ^ (m : ℝ) := by
    rw [Real.rpow_natCast, div_pow]
    have h4_ne : (4 : ℝ) ^ m ≠ 0 := by positivity
    calc
      (#{X ∈ (Finset.Iic n).powerset | ∀ i ∈ I, ¬ B i ⊆ X} : ℝ) =
          ((#{X ∈ (Finset.Iic n).powerset | ∀ i ∈ I, ¬ B i ⊆ X} : ℝ) * (4 : ℝ) ^ m) /
            (4 : ℝ) ^ m := (mul_div_cancel_right₀ _ h4_ne).symm
      _ = ((3 : ℝ) ^ m * (2 : ℝ) ^ (n + 1)) / (4 : ℝ) ^ m := by rw [h_cnt]
      _ = (2 : ℝ) ^ (n + 1) * ((3 : ℝ) ^ m / (4 : ℝ) ^ m) := by ring
  have hm_ge : (k : ℝ) / 2 - 1 ≤ (m : ℝ) := by
    have h_nat : k ≤ 2 * m + 2 := by omega
    have h_real : (k : ℝ) ≤ 2 * (m : ℝ) + 2 := by exact_mod_cast h_nat
    linarith
  have h_rpow : ((3 : ℝ) / 4) ^ (m : ℝ) ≤ ((3 : ℝ) / 4) ^ ((k : ℝ) / 2 - 1) :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hm_ge
  calc
    (#{X ∈ (Finset.Iic n).powerset | k ∉ X + X} : ℝ)
      ≤ (#{X ∈ (Finset.Iic n).powerset | ∀ i ∈ I, ¬ B i ⊆ X} : ℝ) := h_card_le
    _ = (2 : ℝ) ^ (n + 1) * ((3 : ℝ) / 4) ^ (m : ℝ) := h_eq
    _ ≤ (2 : ℝ) ^ (n + 1) * ((3 : ℝ) / 4) ^ ((k : ℝ) / 2 - 1) :=
        mul_le_mul_of_nonneg_left h_rpow (by positivity)

/-- For $k \in \{0, \dots, n + 1\}$ and $X$ drawn uniformly from the powerset of
$\{0, \dots, n\}$, the probability that $k \notin X + X$ is at most $(3/4)^{k/2 - 1}$. -/
theorem uniformOn_powerset_Iic_notMem_add_self_le {n k : ℕ}
    (hk : k ∈ Finset.Iic (n + 1)) :
    (uniformOn ((Finset.Iic n).powerset : Set (Finset ℕ))).real
      {X : Finset ℕ | k ∉ X + X} ≤ ((3 : ℝ) / 4) ^ ((k : ℝ) / 2 - 1) := by
  rw [uniformOn_powerset_real_setOf, Nat.card_Iic, div_le_iff₀ (by positivity)]
  rw [mul_comm]
  exact card_filter_powerset_Iic_notMem_add_self_le hk

/-- If $X$ is a uniformly random subset of $\{0, \dots, n\}$ and $k \in \{0, \dots, n + 1\}$, then
$\mathbb{P}[k \notin X + X] \le (3/4)^{k/2 - 1}$. -/
theorem measureReal_notMem_add_self_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Finset ℕ} {n k : ℕ}
    (hX : HasLaw X (uniformOn ((Finset.Iic n).powerset : Set (Finset ℕ))) μ)
    (hk : k ∈ Finset.Iic (n + 1)) :
    μ.real {ω | k ∉ X ω + X ω} ≤ ((3 : ℝ) / 4) ^ ((k : ℝ) / 2 - 1) := by
  rw [hX.measureReal_eq (p := fun S : Finset ℕ ↦ k ∉ S + S) (Set.to_countable _).measurableSet]
  exact uniformOn_powerset_Iic_notMem_add_self_le hk

/-- For any random variable $X$ uniformly distributed on the powerset of $\{0, \dots, n\}$, the
missing-sumset cardinality $|\{0, \dots, n\} \setminus (X + X)|$ is Bochner integrable. -/
theorem integrable_card_sdiff_add_self
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Finset ℕ} {n : ℕ}
    (hX : HasLaw X (uniformOn ((Finset.Iic n).powerset : Set (Finset ℕ))) μ) :
    Integrable (fun ω ↦ (#(Finset.Iic n \ (X ω + X ω)) : ℝ)) μ :=
  hX.integrable_fun_comp
    (Finset.integrable_uniformOn_finset (Finset.Iic n).powerset
      (fun S ↦ (#(Finset.Iic n \ (S + S)) : ℝ)))

/-- Under the uniform probability measure on the powerset of $\{0, \dots, n\}$, the expected size
of $\{0, \dots, n\} \setminus (X + X)$ is at most $10$. -/
theorem integral_uniformOn_powerset_Iic_card_sdiff_add_self_le (n : ℕ) :
    (∫ X, (#(Finset.Iic n \ (X + X)) : ℝ)
      ∂uniformOn ((Finset.Iic n).powerset : Set (Finset ℕ))) ≤ 10 := by
  set μ₀ := uniformOn ((Finset.Iic n).powerset : Set (Finset ℕ))
  have h_sum_eq : ∀ X : Finset ℕ,
      (#(Finset.Iic n \ (X + X)) : ℝ) =
        ∑ k ∈ Finset.Iic n,
          ({S : Finset ℕ | k ∉ S + S} : Set (Finset ℕ)).indicator (1 : Finset ℕ → ℝ) X := by
    intro X
    have h_sdiff : Finset.Iic n \ (X + X) = {k ∈ Finset.Iic n | k ∉ X + X} := by
      ext k
      simp
    rw [h_sdiff, ← sum_boole (R := ℝ)]
    refine sum_congr rfl fun k _ ↦ ?_
    by_cases hk : k ∉ X + X <;> simp [Set.indicator, hk]
  simp_rw [h_sum_eq]
  rw [integral_finsetSum _ (fun k _ ↦ Finset.integrable_uniformOn_finset _ _)]
  have h_ind : ∀ k ∈ Finset.Iic n,
      (∫ X, ({S : Finset ℕ | k ∉ S + S} : Set (Finset ℕ)).indicator (1 : Finset ℕ → ℝ) X ∂μ₀) =
        μ₀.real {S : Finset ℕ | k ∉ S + S} :=
    fun k _ ↦ integral_indicator_one (Set.to_countable _).measurableSet
  rw [sum_congr rfl h_ind]
  have h_le_geom :
      ∑ k ∈ Finset.Iic n, μ₀.real {S : Finset ℕ | k ∉ S + S} ≤
        ∑ k ∈ Finset.Iic n, ((3 : ℝ) / 4) ^ ((k : ℝ) / 2 - 1) := by
    refine sum_le_sum fun k hk ↦ uniformOn_powerset_Iic_notMem_add_self_le ?_
    exact mem_Iic.mpr ((mem_Iic.mp hk).trans (Nat.le_succ n))
  set r : ℝ := Real.sqrt (3 / 4)
  have h_term : ∀ k : ℕ, ((3 : ℝ) / 4) ^ ((k : ℝ) / 2 - 1) = (4 / 3 : ℝ) * r ^ k := by
    intro k
    have h_rpow : r ^ k = ((3 : ℝ) / 4) ^ ((k : ℝ) / 2) := by
      dsimp only [r]
      rw [← Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
      ring_nf
    rw [sub_eq_add_neg, Real.rpow_add (by positivity), Real.rpow_neg_one, ← h_rpow]
    ring
  have hIic_range : Finset.Iic n = Finset.range (n + 1) := by
    ext k
    simp
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = 3 / 4 := Real.sq_sqrt (by positivity)
  have hr_le : 15 * r ≤ 13 := by nlinarith
  have h_geom_mul : (∑ k ∈ Finset.range (n + 1), r ^ k) * (1 - r) = 1 - r ^ (n + 1) :=
    geom_sum_mul_neg r (n + 1)
  have h_pow_nonneg : 0 ≤ r ^ (n + 1) := pow_nonneg hr0 (n + 1)
  have h_sum_bound : (4 / 3 : ℝ) * ∑ k ∈ Finset.range (n + 1), r ^ k ≤ 10 := by
    nlinarith
  calc
    ∑ k ∈ Finset.Iic n, μ₀.real {S : Finset ℕ | k ∉ S + S}
      ≤ ∑ k ∈ Finset.Iic n, ((3 : ℝ) / 4) ^ ((k : ℝ) / 2 - 1) := h_le_geom
    _ = ∑ k ∈ Finset.range (n + 1), (4 / 3 : ℝ) * r ^ k := by
        rw [hIic_range]
        exact sum_congr rfl fun k _ ↦ h_term k
    _ = (4 / 3 : ℝ) * ∑ k ∈ Finset.range (n + 1), r ^ k := (mul_sum _ _ _).symm
    _ ≤ 10 := h_sum_bound

/-- If $X$ is a uniformly random subset of $\{0, \dots, n\}$, then the expected number of integers
in $\{0, \dots, n\} \setminus (X + X)$ is at most $10$. -/
theorem integral_card_sdiff_add_self_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Finset ℕ} {n : ℕ}
    (hX : HasLaw X (uniformOn ((Finset.Iic n).powerset : Set (Finset ℕ))) μ) :
    (∫ ω, (#(Finset.Iic n \ (X ω + X ω)) : ℝ) ∂μ) ≤ 10 := by
  have h_int_eq := hX.integral_comp
    (f := fun S : Finset ℕ ↦ (#(Finset.Iic n \ (S + S)) : ℝ))
    (Finset.integrable_uniformOn_finset _ _).aestronglyMeasurable
  exact h_int_eq.trans_le (integral_uniformOn_powerset_Iic_card_sdiff_add_self_le n)

/-- If $X$ is a uniformly random subset of $\{0, \dots, n\}$, then the probability that
$|\{0, \dots, n\} \setminus (X + X)| > 20$ is at most $1/2$. -/
theorem measureReal_lt_card_sdiff_add_self_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Finset ℕ} {n : ℕ}
    (hX : HasLaw X (uniformOn ((Finset.Iic n).powerset : Set (Finset ℕ))) μ) :
    μ.real {ω | 20 < #(Finset.Iic n \ (X ω + X ω))} ≤ 1 / 2 := by
  have hprob₀ : IsProbabilityMeasure (uniformOn ((Finset.Iic n).powerset : Set (Finset ℕ))) :=
    isProbabilityMeasure_uniformOn (Finset.Iic n).powerset.finite_toSet ⟨∅, by simp⟩
  have hprob : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  have h_mono :
      μ.real {ω | 20 < #(Finset.Iic n \ (X ω + X ω))} ≤
        μ.real {ω | (20 : ℝ) ≤ (#(Finset.Iic n \ (X ω + X ω)) : ℝ)} := by
    refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top μ _)
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact_mod_cast le_of_lt hω
  have h_markov :
      20 * μ.real {ω | (20 : ℝ) ≤ (#(Finset.Iic n \ (X ω + X ω)) : ℝ)} ≤
        ∫ ω, (#(Finset.Iic n \ (X ω + X ω)) : ℝ) ∂μ :=
    mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
      (integrable_card_sdiff_add_self hX) 20
  have h_exp := integral_card_sdiff_add_self_le hX
  linarith

/-- Under the uniform probability measure on the powerset of $\{0, \dots, n\}$, the probability
that $|\{0, \dots, n\} \setminus (X + X)| > 20$ is at most $1/2$. -/
theorem uniformOn_powerset_Iic_lt_card_sdiff_add_self_le (n : ℕ) :
    (uniformOn ((Finset.Iic n).powerset : Set (Finset ℕ))).real
      {X : Finset ℕ | 20 < #(Finset.Iic n \ (X + X))} ≤ 1 / 2 := by
  simpa using measureReal_lt_card_sdiff_add_self_le (n := n) HasLaw.id

end ProbabilityTheory
