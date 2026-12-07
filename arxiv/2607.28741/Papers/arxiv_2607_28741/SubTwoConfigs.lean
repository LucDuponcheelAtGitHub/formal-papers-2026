module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Run Zheng, Yaoran Yang, Yutong Zhang, Haode
   Yan, Maosheng Xiong, "Counterexamples to Charpin's Conjecture on BCH codes", arXiv:2607.28741
   (v3), https://arxiv.org/abs/2607.28741v3. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28741.MainTheorem

/-!
# Non-Defining Exponents and Cyclic $(q - 2)$-Digit Configurations

This module formalizes the first half of Section VI (Appendix `\label{append}`, including Equation
(19) `\label{sets}`) of Run Zheng, Yaoran Yang, Yutong Zhang, Haode Yan, and Maosheng Xiong,
*Counterexamples to Charpin's Conjecture on BCH codes* (`arXiv:2607.28741v3`):

1. **Equation (19) and dimension reduction**:
   * `nonDefiningSet q m s`: the set
     $\mathcal{A} = \{a : 1 \le a \le q^m - 2,\ \mathrm{cl}(a) \ge \delta\}$.
   * `sdiff_definingSet_bchGenPoly_mainDelta` and `finrank_bchCode_mainDelta_eq_one_add_card`:
     $\{0, \dots, n - 1\} \setminus T(\mathcal{C}_{(q,m,\delta)}) = \{0\} \sqcup \mathcal{A}$ and
     $\dim(\mathcal{C}_{(q,m,\delta)}) = 1 + |\mathcal{A}|$.
2. **Combinatorial bijection with valid cyclic $(q - 2)$-digit subsets**:
   * `subTwoSet`, `vecOfSubTwoSet`, `cycShift`, `cycDist`, `IsValidSubTwoSet`, `validSubTwoSets`,
     and `nonDefiningSetOfCard`.
   * `card_nonDefiningSet_eq_sum` and `card_nonDefiningSetOfCard_eq_card_validSubTwoSets`:
     decomposition $|\mathcal{A}| = N_1 + N_2 + N_3$ and bijection between $\mathcal{A}_j$ and
     valid $j$-element subsets of $\mathrm{Fin}\ m$ for $j \in \{1, 2, 3\}$.

## Main declarations

* `Papers.arxiv_2607_28741.nonDefiningSet`, `Papers.arxiv_2607_28741.nonDefiningSetOfCard`
* `Papers.arxiv_2607_28741.subTwoSet`, `Papers.arxiv_2607_28741.vecOfSubTwoSet`
* `Papers.arxiv_2607_28741.cycShift`, `Papers.arxiv_2607_28741.cycDist`
* `Papers.arxiv_2607_28741.IsValidSubTwoSet`, `Papers.arxiv_2607_28741.validSubTwoSets`
* `Papers.arxiv_2607_28741.sdiff_definingSet_bchGenPoly_mainDelta`,
  `Papers.arxiv_2607_28741.finrank_bchCode_mainDelta_eq_one_add_card`,
  `Papers.arxiv_2607_28741.card_nonDefiningSet_eq_sum`,
  `Papers.arxiv_2607_28741.card_nonDefiningSetOfCard_eq_card_validSubTwoSets`

## Source correspondence

* Section VI Appendix, Equation (19), and the combinatorial
  characterization of $\mathcal{A} = \mathcal{A}_1 \sqcup \mathcal{A}_2 \sqcup \mathcal{A}_3$ in
  `arXiv:2607.28741v3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_28741

open Finset TauCeti
open scoped BigOperators

/-! ### 1. Equation (19) and Reduction of Dimension to $|\mathcal{A}|$ -/

/-- The set $\mathcal{A} = \{a \in \{1, \dots, q^m - 2\} : \mathrm{cl}(a) \ge \delta\}$
from Section VI Appendix (Equation (19) `\label{sets}`). -/
def nonDefiningSet (q m s : ℕ) : Finset ℕ :=
  (Finset.Ico 1 (q ^ m - 1)).filter fun a ↦ mainDelta q m s ≤ cosetLeader q m a

/-- Definitional expansion of `nonDefiningSet`. -/
theorem nonDefiningSet_def (q m s : ℕ) :
    nonDefiningSet q m s =
      (Finset.Ico 1 (q ^ m - 1)).filter fun a ↦ mainDelta q m s ≤ cosetLeader q m a := by
  rfl

/-- Membership characterization for `nonDefiningSet`. -/
@[simp, grind =]
theorem mem_nonDefiningSet {q m s a : ℕ} :
    a ∈ nonDefiningSet q m s ↔
      (1 ≤ a ∧ a < q ^ m - 1) ∧ mainDelta q m s ≤ cosetLeader q m a := by
  simp [nonDefiningSet]

/-- Zero does not belong to $\mathcal{A} = \mathrm{nonDefiningSet}\ q\ m\ s$. -/
theorem zero_notMem_nonDefiningSet (q m s : ℕ) : 0 ∉ nonDefiningSet q m s := by
  simp

/-- **Equation (19)**:
$$\{0, 1, \dots, n - 1\} \setminus T(\mathcal{C}_{(q,m,\delta)}) =
  \{0\} \cup \{a : 1 \le a \le n - 1,\ \mathrm{cl}(a) \ge \delta\}.$$ -/
theorem sdiff_definingSet_bchGenPoly_mainDelta {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {m s : ℕ} (hm : 13 ≤ m) (hus : m / 4 ≤ s) (hst : s < (m - 1) / 3) {β : E}
    (hβ : IsPrimitiveRoot β (Fintype.card F ^ m - 1)) :
    Finset.range (Fintype.card F ^ m - 1) \
        definingSet (Fintype.card F ^ m - 1) β
          (bchGenPoly F β (mainDelta (Fintype.card F) m s)) =
      insert 0 (nonDefiningSet (Fintype.card F) m s) := by
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hm1 : 1 ≤ m := by omega
  have hδ_lt : mainDelta q m s < q ^ m - 1 := mainDelta_lt_pow_sub_one hq hm hus hst
  have hδ_ge : 2 ≤ mainDelta q m s := two_le_mainDelta hq hm hus hst
  rw [definingSet_bchGenPoly hm1 hβ (le_of_lt hδ_lt)]
  ext a
  simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_biUnion, Finset.mem_Ico,
    Finset.mem_insert, mem_nonDefiningSet]
  constructor
  · rintro ⟨ha_lt, hnot⟩
    rcases eq_or_ne a 0 with rfl | ha0
    · exact Or.inl rfl
    · refine Or.inr ⟨⟨by omega, ha_lt⟩, ?_⟩
      by_contra hlt
      have hcl_lt : cosetLeader q m a < mainDelta q m s := Nat.lt_of_not_ge hlt
      have hcl_pos : 0 < cosetLeader q m a := pos_cosetLeader_of_pos hq hm1 (by omega) ha_lt
      refine hnot ⟨cosetLeader q m a, ⟨hcl_pos, hcl_lt⟩, ?_⟩
      rw [cyclotomicCosetNat_eq_of_mem hq hm1 (cosetLeader_mem hm1)]
      exact self_mem_cyclotomicCosetNat hm1 ha_lt
  · rintro (rfl | ⟨⟨ha1, ha_lt⟩, hcl_ge⟩)
    · refine ⟨by omega, ?_⟩
      rintro ⟨i, ⟨hi1, hi_lt⟩, h0_mem⟩
      have hcl_le : cosetLeader q m i ≤ 0 := cosetLeader_le_of_mem h0_mem
      have hcl_pos : 0 < cosetLeader q m i := pos_cosetLeader_of_pos hq hm1 hi1 (by omega)
      omega
    · refine ⟨ha_lt, ?_⟩
      rintro ⟨i, ⟨_hi1, hi_lt⟩, ha_mem⟩
      have hcoset : cyclotomicCosetNat q m a = cyclotomicCosetNat q m i :=
        cyclotomicCosetNat_eq_of_mem hq hm1 ha_mem
      have hi_mem : i ∈ cyclotomicCosetNat q m a :=
        hcoset.symm ▸ self_mem_cyclotomicCosetNat hm1 (by omega)
      have hcl_le : cosetLeader q m a ≤ i := cosetLeader_le_of_mem hi_mem
      omega

/-- By Equations (3) and (19),
$\dim(\mathcal{C}_{(q,m,\delta)}) = 1 + |\mathcal{A}|$. -/
theorem finrank_bchCode_mainDelta_eq_one_add_card {F E : Type*} [Field F] [Fintype F] [Field E]
    [Algebra F E] {m s : ℕ} (hm : 13 ≤ m) (hus : m / 4 ≤ s) (hst : s < (m - 1) / 3) {β : E}
    (hβ : IsPrimitiveRoot β (Fintype.card F ^ m - 1)) :
    Module.finrank F (bchCode F m β (mainDelta (Fintype.card F) m s)) =
      1 + #(nonDefiningSet (Fintype.card F) m s) := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hpow : 2 ≤ Fintype.card F ^ 1 := by simp [hq]
  have hpowm : 2 ≤ Fintype.card F ^ m := hpow.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have : NeZero (Fintype.card F ^ m - 1) := ⟨by omega⟩
  rw [bchCode_def, finrank_cyclicCodeOfGenPoly_eq_card_sdiff_definingSet hβ
    (bchGenPoly_dvd_X_pow_sub_one hβ _),
    sdiff_definingSet_bchGenPoly_mainDelta hm hus hst hβ,
    Finset.card_insert_of_notMem (zero_notMem_nonDefiningSet _ _ _), add_comm]

/-! ### 2. Characterization of $\mathcal{A}$ via Subset Positions of $(q - 2)$-Digits -/

/-- The subset of positions $i \in \mathrm{Fin}\ m$ where $([a]_q)_i = q - 2$. -/
def subTwoSet (q m a : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun i : Fin m ↦ qAdicVec q m a i = q - 2

/-- Definitional expansion of `subTwoSet`. -/
theorem subTwoSet_def (q m a : ℕ) :
    subTwoSet q m a = Finset.univ.filter fun i : Fin m ↦ qAdicVec q m a i = q - 2 := by
  rfl

/-- Membership characterization for `subTwoSet`. -/
@[simp, grind =]
theorem mem_subTwoSet {q m a : ℕ} {i : Fin m} :
    i ∈ subTwoSet q m a ↔ qAdicVec q m a i = q - 2 := by
  simp [subTwoSet]

/-- The $q$-adic vector in $\{q - 2, q - 1\}^m$ whose $(q - 2)$-entries lie at
$S \subseteq \mathrm{Fin}\ m$. -/
def vecOfSubTwoSet (q m : ℕ) (S : Finset (Fin m)) (i : Fin m) : ℕ :=
  if i ∈ S then q - 2 else q - 1

/-- Definitional expansion of `vecOfSubTwoSet`. -/
theorem vecOfSubTwoSet_def (q m : ℕ) (S : Finset (Fin m)) :
    vecOfSubTwoSet q m S = fun i ↦ if i ∈ S then q - 2 else q - 1 := by
  rfl

/-- Coordinate evaluation of `vecOfSubTwoSet`. -/
@[simp]
theorem vecOfSubTwoSet_apply (q m : ℕ) (S : Finset (Fin m)) (i : Fin m) :
    vecOfSubTwoSet q m S i = if i ∈ S then q - 2 else q - 1 := by
  rfl

/-- Cyclic shift $(i + d) \bmod m$ on $\mathrm{Fin}\ m$. -/
def cycShift {m : ℕ} (i : Fin m) (d : ℕ) : Fin m :=
  ⟨((i : ℕ) + d) % m, Nat.mod_lt _ i.pos⟩

/-- Definitional expansion of `cycShift`. -/
theorem cycShift_def {m : ℕ} (i : Fin m) (d : ℕ) :
    cycShift i d = ⟨((i : ℕ) + d) % m, Nat.mod_lt _ i.pos⟩ := by
  rfl

/-- Underlying natural-number value of `cycShift i d`. -/
theorem val_cycShift {m : ℕ} (i : Fin m) (d : ℕ) :
    (cycShift i d : ℕ) = ((i : ℕ) + d) % m := by
  rfl

/-- Clockwise cyclic distance $(j - i) \bmod m$ from $i$ to $j$ in $\mathrm{Fin}\ m$. -/
def cycDist {m : ℕ} (i j : Fin m) : ℕ :=
  ((j : ℕ) + m - (i : ℕ)) % m

/-- Definitional expansion of `cycDist`. -/
theorem cycDist_def {m : ℕ} (i j : Fin m) :
    cycDist i j = ((j : ℕ) + m - (i : ℕ)) % m := by
  rfl

/-- Shifting by $0$ in $\mathrm{Fin}\ m$ is the identity. -/
@[simp]
theorem cycShift_zero {m : ℕ} (i : Fin m) : cycShift i 0 = i :=
  Fin.ext (by dsimp [cycShift]; exact Nat.mod_eq_of_lt i.2)

/-- Shifting by the modulus $m$ in $\mathrm{Fin}\ m$ is the identity. -/
theorem cycShift_self_length {m : ℕ} (i : Fin m) : cycShift i m = i :=
  Fin.ext (by dsimp [cycShift]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.2])

/-- The clockwise cyclic distance from an index to itself is $0$. -/
@[simp]
theorem cycDist_self {m : ℕ} (i : Fin m) : cycDist i i = 0 := by
  dsimp [cycDist]; rw [show (i : ℕ) + m - (i : ℕ) = m by omega, Nat.mod_self]

/-- Every clockwise cyclic distance in $\mathrm{Fin}\ m$ is strictly less than $m$. -/
theorem cycDist_lt {m : ℕ} (i j : Fin m) : cycDist i j < m :=
  Nat.mod_lt _ i.pos

/-- Shifting $i$ by `cycDist i j` reaches $j$. -/
@[simp]
theorem cycShift_cycDist {m : ℕ} (i j : Fin m) : cycShift i (cycDist i j) = j := by
  ext; dsimp [cycShift, cycDist]
  have hi := i.2; have hj := j.2
  rw [Nat.add_mod_mod, show (i : ℕ) + ((j : ℕ) + m - (i : ℕ)) = (j : ℕ) + m by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hj]

/-- For $d < m$, the clockwise cyclic distance from $i$ to `cycShift i d` is $d$. -/
@[simp]
theorem cycDist_cycShift {m : ℕ} (i : Fin m) {d : ℕ} (hd : d < m) :
    cycDist i (cycShift i d) = d := by
  dsimp [cycDist, cycShift]; have hi := i.2
  by_cases hlt : (i : ℕ) + d < m
  · rw [Nat.mod_eq_of_lt hlt, show (i : ℕ) + d + m - (i : ℕ) = d + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hd]
  · have hmod : ((i : ℕ) + d) % m = (i : ℕ) + d - m := by
      conv_lhs => rw [show (i : ℕ) + d = ((i : ℕ) + d - m) + m by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod, show (i : ℕ) + d - m + m - (i : ℕ) = d by omega, Nat.mod_eq_of_lt hd]

/-- Associativity of successive cyclic shifts on $\mathrm{Fin}\ m$. -/
theorem cycShift_add {m : ℕ} (i : Fin m) (d₁ d₂ : ℕ) :
    cycShift (cycShift i d₁) d₂ = cycShift i (d₁ + d₂) := by
  ext; dsimp [cycShift]; rw [Nat.mod_add_mod, add_assoc]

/-- The gap condition on $S \subseteq \mathrm{Fin}\ m$ characterizing
$\mathrm{cl}(a) \ge \delta$ when $|S| \in \{1, 2, 3\}$. -/
def IsValidSubTwoSet (m s : ℕ) (S : Finset (Fin m)) : Prop :=
  ∀ i ∈ S,
    (∀ d : ℕ, 1 ≤ d → d < m / 4 → cycShift i d ∉ S) ∧
    (cycShift i (m / 4) ∈ S →
      ∀ r : ℕ, 1 ≤ r → r ≤ m - m / 4 - s - 2 → cycShift i (m / 4 + r) ∉ S)

/-- Unfolding characterization of `IsValidSubTwoSet`. -/
theorem isValidSubTwoSet_iff {m s : ℕ} {S : Finset (Fin m)} :
    IsValidSubTwoSet m s S ↔
      ∀ i ∈ S,
        (∀ d : ℕ, 1 ≤ d → d < m / 4 → cycShift i d ∉ S) ∧
        (cycShift i (m / 4) ∈ S →
          ∀ r : ℕ, 1 ≤ r → r ≤ m - m / 4 - s - 2 → cycShift i (m / 4 + r) ∉ S) := by
  rfl

/-- Decidability of `IsValidSubTwoSet m s`. -/
instance instDecidablePredIsValidSubTwoSet (m s : ℕ) :
    DecidablePred (IsValidSubTwoSet m s) :=
  fun _ ↦ decidable_of_iff' _ isValidSubTwoSet_iff

/-- The family $\mathcal{F}_j$ of valid subsets $S \subseteq \mathrm{Fin}\ m$ of cardinality $j$. -/
def validSubTwoSets (m s j : ℕ) : Finset (Finset (Fin m)) :=
  Finset.univ.filter fun S : Finset (Fin m) ↦ #S = j ∧ IsValidSubTwoSet m s S

/-- Definitional expansion of `validSubTwoSets`. -/
theorem validSubTwoSets_def (m s j : ℕ) :
    validSubTwoSets m s j =
      Finset.univ.filter fun S : Finset (Fin m) ↦ #S = j ∧ IsValidSubTwoSet m s S := by
  rfl

/-- Membership characterization for `validSubTwoSets`. -/
@[simp, grind =]
theorem mem_validSubTwoSets {m s j : ℕ} {S : Finset (Fin m)} :
    S ∈ validSubTwoSets m s j ↔ #S = j ∧ IsValidSubTwoSet m s S := by
  simp [validSubTwoSets]

/-- The subset of $\mathcal{A} = \mathrm{nonDefiningSet}\ q\ m\ s$ having exactly $j$ digits equal
to $q - 2$. -/
def nonDefiningSetOfCard (q m s j : ℕ) : Finset ℕ :=
  (nonDefiningSet q m s).filter fun a ↦ #(subTwoSet q m a) = j

/-- Definitional expansion of `nonDefiningSetOfCard`. -/
theorem nonDefiningSetOfCard_def (q m s j : ℕ) :
    nonDefiningSetOfCard q m s j =
      (nonDefiningSet q m s).filter fun a ↦ #(subTwoSet q m a) = j := by
  rfl

/-- Membership characterization for `nonDefiningSetOfCard`. -/
theorem mem_nonDefiningSetOfCard {q m s j a : ℕ} :
    a ∈ nonDefiningSetOfCard q m s j ↔
      a ∈ nonDefiningSet q m s ∧ #(subTwoSet q m a) = j := by
  simp [nonDefiningSetOfCard]

/-- Every entry of `vecOfSubTwoSet q m S` lies in $\{0, \dots, q - 1\}$ when $q \ge 2$. -/
theorem isQAdicVec_vecOfSubTwoSet {q m : ℕ} (hq : 2 ≤ q) (S : Finset (Fin m)) :
    IsQAdicVec q m (vecOfSubTwoSet q m S) :=
  isQAdicVec_iff.mpr fun i ↦ by dsimp [vecOfSubTwoSet]; split_ifs <;> omega

/-- Recovering the $(q - 2)$-digit positions of `vecToNat q m (vecOfSubTwoSet q m S)` yields $S$. -/
theorem subTwoSet_vecToNat_vecOfSubTwoSet {q m : ℕ} (hq : 2 ≤ q) (S : Finset (Fin m)) :
    subTwoSet q m (vecToNat q m (vecOfSubTwoSet q m S)) = S := by
  ext i
  simp only [mem_subTwoSet, qAdicVec_vecToNat (isQAdicVec_vecOfSubTwoSet hq S),
    vecOfSubTwoSet_apply]
  by_cases h : i ∈ S
  · rw [ite_eq_left h]; exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · rw [ite_eq_right h]; exact ⟨fun h1 ↦ False.elim (by omega), fun h1 ↦ False.elim (h h1)⟩

/-- Every $a \in \mathcal{A}$ has $q$-adic vector `vecOfSubTwoSet q m (subTwoSet q m a)`. -/
theorem qAdicVec_eq_vecOfSubTwoSet_of_mem_nonDefiningSet {q m s a : ℕ} (hq : 2 ≤ q)
    (hm : 13 ≤ m) (hus : m / 4 ≤ s) (hst : s < (m - 1) / 3) (ha : a ∈ nonDefiningSet q m s) :
    qAdicVec q m a = vecOfSubTwoSet q m (subTwoSet q m a) := by
  rw [mem_nonDefiningSet] at ha
  ext i; rw [vecOfSubTwoSet_apply]
  have hge : q - 2 ≤ qAdicVec q m a i :=
    le_sub_two_of_mainDelta_le_cosetLeader hq hm hus hst ha.1.2 ha.2 i
  have hlt : qAdicVec q m a i < q := isQAdicVec_iff.mp (isQAdicVec_qAdicVec (by omega) a) i
  by_cases h : i ∈ subTwoSet q m a
  · rw [ite_eq_left h]; exact mem_subTwoSet.mp h
  · rw [ite_eq_right h]
    have hne : qAdicVec q m a i ≠ q - 2 := fun heq ↦ h (mem_subTwoSet.mpr heq)
    omega

/-- Every $a \in \mathcal{A}$ has between $1$ and $3$ digits equal to $q - 2$. -/
theorem card_subTwoSet_bounds_of_mem_nonDefiningSet {q m s a : ℕ} (hq : 2 ≤ q)
    (hm : 13 ≤ m) (hus : m / 4 ≤ s) (hst : s < (m - 1) / 3) (ha : a ∈ nonDefiningSet q m s) :
    1 ≤ #(subTwoSet q m a) ∧ #(subTwoSet q m a) ≤ 3 := by
  have hvec := qAdicVec_eq_vecOfSubTwoSet_of_mem_nonDefiningSet hq hm hus hst ha
  rw [mem_nonDefiningSet] at ha
  refine ⟨?_, card_eq_sub_two_le_three_of_mainDelta_le_cosetLeader hq hm hus hst ha.1.2 ha.2⟩
  by_contra h0
  have hemp : subTwoSet q m a = ∅ := Finset.card_eq_zero.mp (by omega)
  have hconst : qAdicVec q m a = fun _ ↦ q - 1 := by
    rw [hvec, hemp]; ext i; simp
  have ha_eq := vecToNat_qAdicVec (q := q) (m := m) (a := a)
    (lt_of_lt_of_le ha.1.2 (Nat.sub_le _ _))
  rw [hconst, vecToNat_const_sub_one q m (by omega)] at ha_eq; omega

/-- For every $a \in \mathcal{A}$, `subTwoSet q m a` satisfies `IsValidSubTwoSet m s`. -/
theorem isValidSubTwoSet_of_mem_nonDefiningSet {q m s a : ℕ} (hq : 2 ≤ q)
    (hm : 13 ≤ m) (hus : m / 4 ≤ s) (hst : s < (m - 1) / 3) (ha : a ∈ nonDefiningSet q m s) :
    IsValidSubTwoSet m s (subTwoSet q m a) := by
  rw [mem_nonDefiningSet] at ha
  intro i hiS
  have hi : qAdicVec q m a i = q - 2 := mem_subTwoSet.mp hiS
  refine ⟨fun d hd1 hdu hmem ↦ ?_, fun hiu r hr1 hrb hmem ↦ ?_⟩
  · have hq1 :=
      add_mod_eq_sub_one_of_mainDelta_le_cosetLeader hq hm hus hst ha.1.2 ha.2 hi d hd1 hdu
    have hq2 : qAdicVec q m a (cycShift i d) = q - 2 := mem_subTwoSet.mp hmem
    dsimp [cycShift] at hq2; rw [hq1] at hq2; omega
  · have hiu' : qAdicVec q m a (cycShift i (m / 4)) = q - 2 := mem_subTwoSet.mp hiu
    have hq1 := add_u_add_mod_eq_sub_one_of_mainDelta_le_cosetLeader hq hm hus hst ha.1.2 ha.2
      hi hiu' r hr1 hrb
    have hq2 : qAdicVec q m a (cycShift i (m / 4 + r)) = q - 2 := mem_subTwoSet.mp hmem
    dsimp [cycShift] at hq2
    have hfin : (⟨((i : ℕ) + (m / 4 + r)) % m, Nat.mod_lt _ i.pos⟩ : Fin m) =
        ⟨((i : ℕ) + m / 4 + r) % m, Nat.mod_lt _ (by omega)⟩ :=
      Fin.ext (by dsimp; rw [add_assoc])
    rw [hfin, hq1] at hq2; omega

/-- Every valid subset $S \subseteq \mathrm{Fin}\ m$ with $1 \le |S| \le 3$ defines an integer
`vecToNat q m (vecOfSubTwoSet q m S)` in $\mathcal{A}$. -/
theorem vecToNat_vecOfSubTwoSet_mem_nonDefiningSet {q m s : ℕ} (hq : 2 ≤ q) (hm : 13 ≤ m)
    (hus : m / 4 ≤ s) (hst : s < (m - 1) / 3) {S : Finset (Fin m)} (hS1 : 1 ≤ #S)
    (hS3 : #S ≤ 3) (hvalid : IsValidSubTwoSet m s S) :
    vecToNat q m (vecOfSubTwoSet q m S) ∈ nonDefiningSet q m s := by
  have hq1 : 1 ≤ q := by omega
  have hm1 : 1 ≤ m := by omega
  set v := vecOfSubTwoSet q m S
  set a := vecToNat q m v
  have hv_qadic : IsQAdicVec q m v := isQAdicVec_vecOfSubTwoSet hq S
  have hqa : qAdicVec q m a = v := qAdicVec_vecToNat hv_qadic
  have ha_pow : a < q ^ m := vecToNat_lt_pow hv_qadic
  have ha_lt : a < q ^ m - 1 := by
    obtain ⟨i, hiS⟩ := Finset.card_pos.mp hS1
    have hne : a ≠ q ^ m - 1 := fun heq ↦ by
      have h1 := congrFun (congrArg (qAdicVec q m) heq) i
      rw [hqa, qAdicVec_pow_sub_one hq1] at h1
      dsimp [v, vecOfSubTwoSet] at h1; rw [ite_eq_left hiS] at h1; omega
    omega
  have ha_pos : 1 ≤ a := by
    have hlt_univ : #S < #(Finset.univ : Finset (Fin m)) := by
      rw [Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨i, _, hiS⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
    have hle : v i * q ^ (m - 1 - (i : ℕ)) ≤ a := by
      dsimp [a]; rw [vecToNat_def]
      exact Finset.single_le_sum (f := fun j : Fin m ↦ v j * q ^ (m - 1 - (j : ℕ)))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hvi : v i = q - 1 := ite_eq_right hiS
    have hpow_pos : 1 ≤ q ^ (m - 1 - (i : ℕ)) := Nat.one_le_pow _ _ hq1
    have hmul_pos : 1 ≤ v i * q ^ (m - 1 - (i : ℕ)) := by
      rw [hvi]; exact Nat.mul_pos (by omega) hpow_pos
    exact hmul_pos.trans hle
  rw [mem_nonDefiningSet]
  refine ⟨⟨ha_pos, ha_lt⟩, ?_⟩
  obtain ⟨k, hk, hcl_eq⟩ := mem_cyclotomicCosetNat.mp (cosetLeader_mem (q := q) (a := a) hm1)
  rw [← hcl_eq]
  by_contra hlt
  have hcl_lt : (a * q ^ k) % (q ^ m - 1) < mainDelta q m s := Nat.lt_of_not_ge hlt
  have hδ_pow : mainDelta q m s < q ^ m :=
    lt_of_lt_of_le (mainDelta_lt_pow_sub_one hq hm hus hst) (Nat.sub_le _ _)
  have hx_pow : (a * q ^ k) % (q ^ m - 1) < q ^ m :=
    lt_of_lt_of_le (Nat.mod_lt _ (by omega)) (Nat.sub_le _ _)
  have hlex : toLex (qAdicVec q m ((a * q ^ k) % (q ^ m - 1))) <
      toLex (qAdicVec q m (mainDelta q m s)) :=
    (prop1_part1 hq1 hx_pow hδ_pow).2.mp hcl_lt
  rw [prop1_part2 hq hm1 ha_lt k, hqa, qAdicVec_mainDelta hq hm hus hst] at hlex
  suffices hge : toLex (mainDeltaVec q m s) ≤ toLex (Matrix.vecMul v (shiftMatrix m ^ k)) from
    not_lt_of_ge hge hlex
  set u := m / 4
  let i₀ : Fin m := ⟨k % m, Nat.mod_lt _ hm1⟩
  have hshift_at : ∀ t : Fin m,
      Matrix.vecMul v (shiftMatrix m ^ k) t = v (cycShift i₀ (t : ℕ)) := by
    intro t; rw [vecMul_shiftMatrix_pow hm1]
    exact congrArg v (Fin.ext (by dsimp [cycShift, i₀]; rw [Nat.mod_add_mod, add_comm]))
  by_cases hi₀ : i₀ ∈ S
  · by_cases hiu : cycShift i₀ u ∈ S
    · by_cases him : cycShift i₀ (m - 1 - s) ∈ S
      · have hS_eq : S = {i₀, cycShift i₀ u, cycShift i₀ (m - 1 - s)} := by
          have hsub : {i₀, cycShift i₀ u, cycShift i₀ (m - 1 - s)} ⊆ S := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          have hne1 : i₀ ≠ cycShift i₀ u := fun h ↦ by
            have := congrArg (cycDist i₀) h
            rw [cycDist_self, cycDist_cycShift i₀ (by omega)] at this; omega
          have hne2 : i₀ ≠ cycShift i₀ (m - 1 - s) := fun h ↦ by
            have := congrArg (cycDist i₀) h
            rw [cycDist_self, cycDist_cycShift i₀ (by omega)] at this; omega
          have hne3 : cycShift i₀ u ≠ cycShift i₀ (m - 1 - s) := fun h ↦ by
            have := congrArg (cycDist i₀) h
            rw [cycDist_cycShift i₀ (by omega), cycDist_cycShift i₀ (by omega)] at this; omega
          have hcard3 : #({i₀, cycShift i₀ u, cycShift i₀ (m - 1 - s)} : Finset (Fin m)) = 3 := by
            rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]),
              Finset.card_insert_of_notMem (by simp [hne3]), Finset.card_singleton]
          exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        have heq_vec : Matrix.vecMul v (shiftMatrix m ^ k) = mainDeltaVec q m s := by
          ext t; rw [hshift_at t, mainDeltaVec_apply]; dsimp [v, vecOfSubTwoSet]
          have hmem_iff : cycShift i₀ (t : ℕ) ∈ S ↔
              (t : ℕ) = 0 ∨ (t : ℕ) = u ∨ (t : ℕ) = m - 1 - s := by
            rw [hS_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro (h | h | h)
              · have := congrArg (cycDist i₀) h
                rw [cycDist_cycShift i₀ t.2, cycDist_self] at this; exact Or.inl this
              · have := congrArg (cycDist i₀) h
                rw [cycDist_cycShift i₀ t.2, cycDist_cycShift i₀ (by omega)] at this
                exact Or.inr (Or.inl this)
              · have := congrArg (cycDist i₀) h
                rw [cycDist_cycShift i₀ t.2, cycDist_cycShift i₀ (by omega)] at this
                exact Or.inr (Or.inr this)
            · rintro (h | h | h)
              · left; rw [h, cycShift_zero]
              · right; left; rw [h]
              · right; right; rw [h]
          by_cases hcond : (t : ℕ) = 0 ∨ (t : ℕ) = u ∨ (t : ℕ) = m - 1 - s
          · rw [ite_eq_left (hmem_iff.mpr hcond), ite_eq_left hcond]
          · rw [ite_eq_right (fun h ↦ hcond (hmem_iff.mp h)), ite_eq_right hcond]
        rw [heq_vec]
      · refine le_of_lt (toLex_lt_of_eq_of_lt ⟨m - 1 - s, by omega⟩ (fun t ht ↦ ?_) ?_)
        · rw [hshift_at t, mainDeltaVec_apply]; dsimp [v, vecOfSubTwoSet]
          rcases eq_or_ne (t : ℕ) 0 with ht0 | ht0
          · rw [ht0, cycShift_zero, ite_eq_left hi₀, ite_eq_left (Or.inl rfl)]
          · rcases lt_trichotomy (t : ℕ) u with htu | htu | htu
            · have hnot := (hvalid i₀ hi₀).1 (t : ℕ) (by omega) htu
              rw [ite_eq_right hnot, ite_eq_right (by omega)]
            · rw [htu, ite_eq_left hiu, ite_eq_left (Or.inr (Or.inl rfl))]
            · have ht_lt : (t : ℕ) < m - 1 - s := ht
              have hnot := (hvalid i₀ hi₀).2 hiu ((t : ℕ) - u) (by omega) (by omega)
              rw [show u + ((t : ℕ) - u) = (t : ℕ) by omega] at hnot
              rw [ite_eq_right hnot, ite_eq_right (by omega)]
        · rw [hshift_at ⟨m - 1 - s, by omega⟩]
          change mainDeltaVec q m s ⟨m - 1 - s, by omega⟩ < v (cycShift i₀ (m - 1 - s))
          rw [mainDeltaVec_apply]; dsimp [v, vecOfSubTwoSet]
          rw [ite_eq_left (Or.inr (Or.inr rfl)), ite_eq_right him]; omega
    · refine le_of_lt (toLex_lt_of_eq_of_lt ⟨u, by omega⟩ (fun t ht ↦ ?_) ?_)
      · rw [hshift_at t, mainDeltaVec_apply]; dsimp [v, vecOfSubTwoSet]
        rcases eq_or_ne (t : ℕ) 0 with ht0 | ht0
        · rw [ht0, cycShift_zero, ite_eq_left hi₀, ite_eq_left (Or.inl rfl)]
        · have ht_lt : (t : ℕ) < u := ht
          have hnot := (hvalid i₀ hi₀).1 (t : ℕ) (by omega) ht_lt
          rw [ite_eq_right hnot, ite_eq_right (by omega)]
      · rw [hshift_at ⟨u, by omega⟩]
        change mainDeltaVec q m s ⟨u, by omega⟩ < v (cycShift i₀ u)
        rw [mainDeltaVec_apply]; dsimp [v, vecOfSubTwoSet]
        rw [ite_eq_left (Or.inr (Or.inl rfl)), ite_eq_right hiu]; omega
  · refine le_of_lt (toLex_lt_of_first_lt hm1 ?_)
    rw [hshift_at ⟨0, hm1⟩]
    change mainDeltaVec q m s ⟨0, hm1⟩ < v (cycShift i₀ 0)
    rw [mainDeltaVec_apply]; dsimp [v, vecOfSubTwoSet]
    rw [cycShift_zero, ite_eq_right hi₀]; omega

/-- Partition of $\mathcal{A} = \mathrm{nonDefiningSet}\ q\ m\ s$ into
$\mathcal{A}_1 \sqcup \mathcal{A}_2 \sqcup \mathcal{A}_3$. -/
theorem card_nonDefiningSet_eq_sum {q m s : ℕ} (hq : 2 ≤ q) (hm : 13 ≤ m) (hus : m / 4 ≤ s)
    (hst : s < (m - 1) / 3) :
    #(nonDefiningSet q m s) =
      #(nonDefiningSetOfCard q m s 1) +
      #(nonDefiningSetOfCard q m s 2) +
      #(nonDefiningSetOfCard q m s 3) := by
  have hunion :
      nonDefiningSet q m s =
        (nonDefiningSetOfCard q m s 1 ∪ nonDefiningSetOfCard q m s 2) ∪
          nonDefiningSetOfCard q m s 3 := by
    ext a
    simp only [Finset.mem_union, mem_nonDefiningSetOfCard]
    constructor
    · intro ha
      have hb := card_subTwoSet_bounds_of_mem_nonDefiningSet hq hm hus hst ha
      have h123 : #(subTwoSet q m a) = 1 ∨ #(subTwoSet q m a) = 2 ∨ #(subTwoSet q m a) = 3 := by
        omega
      rcases h123 with h | h | h
      · exact Or.inl (Or.inl ⟨ha, h⟩)
      · exact Or.inl (Or.inr ⟨ha, h⟩)
      · exact Or.inr ⟨ha, h⟩
    · rintro ((⟨ha, _⟩ | ⟨ha, _⟩) | ⟨ha, _⟩) <;> exact ha
  have hdisj12 : Disjoint (nonDefiningSetOfCard q m s 1) (nonDefiningSetOfCard q m s 2) := by
    rw [Finset.disjoint_left]; intro a h1 h2
    rw [mem_nonDefiningSetOfCard] at h1 h2; omega
  have hdisj12_3 :
      Disjoint (nonDefiningSetOfCard q m s 1 ∪ nonDefiningSetOfCard q m s 2)
        (nonDefiningSetOfCard q m s 3) := by
    rw [Finset.disjoint_left]; intro a h12 h3
    rw [Finset.mem_union, mem_nonDefiningSetOfCard, mem_nonDefiningSetOfCard] at h12
    rw [mem_nonDefiningSetOfCard] at h3
    rcases h12 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  conv_lhs => rw [hunion]
  rw [Finset.card_union_of_disjoint hdisj12_3, Finset.card_union_of_disjoint hdisj12]

/-- Bijection between `nonDefiningSetOfCard q m s j` and `validSubTwoSets m s j` for
$j \in \{1, 2, 3\}$. -/
theorem card_nonDefiningSetOfCard_eq_card_validSubTwoSets {q m s j : ℕ} (hq : 2 ≤ q)
    (hm : 13 ≤ m) (hus : m / 4 ≤ s) (hst : s < (m - 1) / 3) (hj1 : 1 ≤ j) (hj3 : j ≤ 3) :
    #(nonDefiningSetOfCard q m s j) = #(validSubTwoSets m s j) := by
  refine Finset.card_bij (fun a _ ↦ subTwoSet q m a) ?_ ?_ ?_
  · intro a ha
    rw [mem_nonDefiningSetOfCard] at ha
    rw [mem_validSubTwoSets]
    exact ⟨ha.2, isValidSubTwoSet_of_mem_nonDefiningSet hq hm hus hst ha.1⟩
  · intro a₁ ha₁ a₂ ha₂ heq
    rw [mem_nonDefiningSetOfCard] at ha₁ ha₂
    have hv₁ := qAdicVec_eq_vecOfSubTwoSet_of_mem_nonDefiningSet hq hm hus hst ha₁.1
    have hv₂ := qAdicVec_eq_vecOfSubTwoSet_of_mem_nonDefiningSet hq hm hus hst ha₂.1
    have ha₁_lt : a₁ < q ^ m :=
      lt_of_lt_of_le (mem_nonDefiningSet.mp ha₁.1).1.2 (Nat.sub_le _ _)
    have ha₂_lt : a₂ < q ^ m :=
      lt_of_lt_of_le (mem_nonDefiningSet.mp ha₂.1).1.2 (Nat.sub_le _ _)
    have hq_eq : qAdicVec q m a₁ = qAdicVec q m a₂ := by rw [hv₁, hv₂, heq]
    have h1 := vecToNat_qAdicVec ha₁_lt
    have h2 := vecToNat_qAdicVec ha₂_lt
    rw [← h1, ← h2, hq_eq]
  · intro S hS
    rw [mem_validSubTwoSets] at hS
    refine ⟨vecToNat q m (vecOfSubTwoSet q m S), ?_,
      subTwoSet_vecToNat_vecOfSubTwoSet hq S⟩
    rw [mem_nonDefiningSetOfCard, subTwoSet_vecToNat_vecOfSubTwoSet hq S]
    exact ⟨vecToNat_vecOfSubTwoSet_mem_nonDefiningSet hq hm hus hst
      (hS.1.symm ▸ hj1) (hS.1.symm ▸ hj3) hS.2, hS.1⟩

end Papers.arxiv_2607_28741
