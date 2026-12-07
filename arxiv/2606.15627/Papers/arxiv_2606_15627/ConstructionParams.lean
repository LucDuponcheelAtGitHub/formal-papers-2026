module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Su Gao, Tianhao Wang, "Strong Marker Sets for Arbitrary Generating Sets", arXiv:2606.15627,
https://arxiv.org/abs/2606.15627. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2606_15627.StripMarkers
public import Papers.arxiv_2606_15627.Polyhedra

/-!
# Parameter Fixing and Normals Hierarchy

Formalization of Section 4.1 of Su Gao and Tianhao Wang, *Strong Marker Sets for Arbitrary
Generating Sets* (`arXiv:2606.15627`) in Lean 4 with standard Lean axioms:

1. **Symmetrized generating set and global step indexing**: `symGenSet`, `levelGenSet`, the lower
   bound `2 ≤ (levelGenSet S hS i).card` (`2 * n ≤ Q` and `2 ≤ Q`), and the lexicographic
   order-preserving bijection `roundEquiv` with `stepLevel`, `stepRound`, and `stepVec`.
2. **Repaired finite normals hierarchy**: `normalsStep` (`W_0 ⊆ ... ⊆ W_{2Q} = A`), finiteness,
   primitivity, symmetry, zero-exclusion, monotonicity, and `2 * n ≤ aFin.card`.
3. **Inductive parameters (`ConstructionParams`)**: existence (`exists_constructionParams`),
   monotonicity of `lSeq`, `bSeq`, `cSeq`, exponential lower growth `cSeq_ge_pow_mul`, and derived
   cross-round bounds (`mainpoly_height_cond`, `one_dir_height_cond`, `b_ceil_with_D_add_one`,
   `step0_side_cond`, `succ_side_cond`, `partA_drift_step`, `mainpoly_sep_gt_D_div_cSeq`,
   `partA_inter_sep_gt_D_div_cSeq`).

## Main declarations

- `Papers.arxiv_2606_15627.symGenSet`, `Papers.arxiv_2606_15627.levelGenSet`,
  `Papers.arxiv_2606_15627.roundEquiv`, `Papers.arxiv_2606_15627.roundEquiv_lt_iff`,
  `Papers.arxiv_2606_15627.stepLevel`, `Papers.arxiv_2606_15627.stepRound`,
  `Papers.arxiv_2606_15627.stepVec`.
- `Papers.arxiv_2606_15627.normalsStep`,
  `Papers.arxiv_2606_15627.IsPrimitiveIntVec.normalizeIntVec_eq`.
- `Papers.arxiv_2606_15627.ConstructionParams`,
  `Papers.arxiv_2606_15627.exists_constructionParams`,
  `Papers.arxiv_2606_15627.ConstructionParams.cSeq_ge_pow_mul`,
  `Papers.arxiv_2606_15627.ConstructionParams.mainpoly_height_cond`,
  `Papers.arxiv_2606_15627.ConstructionParams.one_dir_height_cond`,
  `Papers.arxiv_2606_15627.ConstructionParams.b_ceil_with_D_add_one`,
  `Papers.arxiv_2606_15627.ConstructionParams.step0_side_cond`,
  `Papers.arxiv_2606_15627.ConstructionParams.succ_side_cond`,
  `Papers.arxiv_2606_15627.ConstructionParams.partA_drift_step`,
  `Papers.arxiv_2606_15627.ConstructionParams.mainpoly_sep_gt_D_div_cSeq`,
  `Papers.arxiv_2606_15627.ConstructionParams.partA_inter_sep_gt_D_div_cSeq`.

## Source correspondence

- `SMLAG.tex` (Section 4.1, lines 918–1025):
  - Symmetrized generators & level indexing (lines 920–930): `symGenSet`, `levelGenSet`,
    `roundEquiv`, `stepLevel`, `stepRound`, `stepVec`.
  - Normals hierarchy (lines 940–955): `normalsStep`, `aFin`, `lam`.
  - Scalar and inductive parameters (lines 931–1020): `ConstructionParams`,
    `exists_constructionParams`, and derived parameter inequalities.

## Formalization Notes

Several parameter specifications in Section 4.1 are strengthened so every inductive step closes
unconditionally: `normalsStep 0` includes `± e_i` and normalized generators `± normalize v` and
terminates at `W_{2Q}`; inductive sequences are `0`-indexed (`r = 0` corresponds to step `1`);
`cSeq (r + 1)` includes `Real.sqrt n` in the `10 a c' √n t / (λ t₀)` term, replaces `3 c' / (7 λ)`
by `3 c' / λ`, and includes `3 * (2 N₀ b + b + 5)`; and `D` additionally satisfies
`n * (4 t + 6) ^ (n - 1) ≤ D` to ensure the `(4 t + 5) ^ n` volume bound.
-/

public section

namespace Papers.arxiv_2606_15627

open Set Descriptive
open scoped RealInnerProductSpace BigOperators

/-! ### 1. Symmetrized Generating Set, Level Decomposition & Global Step Indexing -/

section GeneratorsAndSteps

/-- Symmetrization `S₀ ∪ -S₀` of a generating set `S₀ ⊆ ℤ^n`. -/
def symGenSet {n : ℕ} (S₀ : Set (Fin n → ℤ)) : Set (Fin n → ℤ) :=
  S₀ ∪ Neg.neg '' S₀

lemma symGenSet_def {n : ℕ} (S₀ : Set (Fin n → ℤ)) :
    symGenSet S₀ = S₀ ∪ Neg.neg '' S₀ := by
  unfold symGenSet; rfl

@[simp, grind =] lemma mem_symGenSet_iff {n : ℕ} {S₀ : Set (Fin n → ℤ)} {v : Fin n → ℤ} :
    v ∈ symGenSet S₀ ↔ v ∈ S₀ ∨ -v ∈ S₀ := by
  rw [symGenSet_def, mem_union, mem_image]
  exact or_congr_right ⟨fun ⟨w, hw, hwv⟩ ↦ by simpa [← hwv] using hw,
    fun hv ↦ ⟨-v, hv, neg_neg v⟩⟩

lemma symGenSet_finite {n : ℕ} {S₀ : Set (Fin n → ℤ)} (hS₀ : S₀.Finite) :
    (symGenSet S₀).Finite :=
  hS₀.union (hS₀.image Neg.neg)

lemma zero_notMem_symGenSet {n : ℕ} {S₀ : Set (Fin n → ℤ)} (h0 : (0 : Fin n → ℤ) ∉ S₀) :
    (0 : Fin n → ℤ) ∉ symGenSet S₀ := by
  rw [mem_symGenSet_iff, neg_zero]; exact fun h ↦ h.elim h0 h0

lemma neg_mem_symGenSet_iff {n : ℕ} {S₀ : Set (Fin n → ℤ)} (v : Fin n → ℤ) :
    -v ∈ symGenSet S₀ ↔ v ∈ symGenSet S₀ := by
  simp only [mem_symGenSet_iff, neg_neg, or_comm]

lemma closure_symGenSet_eq_top {n : ℕ} {S₀ : Set (Fin n → ℤ)}
    (hgen : AddSubgroup.closure S₀ = ⊤) :
    AddSubgroup.closure (symGenSet S₀) = ⊤ :=
  top_unique (hgen ▸ AddSubgroup.closure_mono (by rw [symGenSet_def]; exact subset_union_left))

/-- Level-`i` generating finset `S_i = {v ∈ S | v i ≠ 0}`. -/
noncomputable def levelGenSet {n : ℕ} (S : Set (Fin n → ℤ)) (hS : S.Finite) (i : Fin n) :
    Finset (Fin n → ℤ) :=
  let _ := Classical.propDecidable
  hS.toFinset.filter fun v ↦ v i ≠ 0

lemma levelGenSet_def {n : ℕ} (S : Set (Fin n → ℤ)) (hS : S.Finite) (i : Fin n) :
    levelGenSet S hS i =
      let _ := Classical.propDecidable
      hS.toFinset.filter fun v ↦ v i ≠ 0 := by
  unfold levelGenSet; rfl

@[simp, grind =] lemma mem_levelGenSet_iff {n : ℕ} {S : Set (Fin n → ℤ)} (hS : S.Finite)
    {i : Fin n} {v : Fin n → ℤ} :
    v ∈ levelGenSet S hS i ↔ v ∈ S ∧ v i ≠ 0 := by
  rw [levelGenSet_def]
  simp only [Finset.mem_filter, Set.Finite.mem_toFinset]

lemma two_le_card_levelGenSet {n : ℕ} {S : Set (Fin n → ℤ)} (hS : S.Finite)
    (hsym : ∀ v ∈ S, -v ∈ S) (hgen : AddSubgroup.closure S = ⊤) (i : Fin n) :
    2 ≤ (levelGenSet S hS i).card := by
  have hex : ∃ v ∈ S, v i ≠ 0 := by
    by_contra hall; push Not at hall
    let K : AddSubgroup (Fin n → ℤ) :=
      { carrier := {w | w i = 0}
        zero_mem' := rfl
        add_mem' := fun {a b} ha hb ↦ by
          change a i + b i = 0
          have ha' : a i = 0 := ha
          have hb' : b i = 0 := hb
          rw [ha', hb', add_zero]
        neg_mem' := fun {a} ha ↦ by
          change -a i = 0
          have ha' : a i = 0 := ha
          rw [ha', neg_zero] }
    have hle : AddSubgroup.closure S ≤ K := AddSubgroup.closure_le K |>.mpr fun v hv ↦ hall v hv
    have he : Combinatorics.Grid.stdBasisVec n i ∈ K := hle (hgen ▸ trivial)
    change Combinatorics.Grid.stdBasisVec n i i = 0 at he
    simp [Combinatorics.Grid.stdBasisVec_self] at he
  obtain ⟨v, hvS, hvi⟩ := hex
  have hv_mem : v ∈ levelGenSet S hS i := (mem_levelGenSet_iff hS).mpr ⟨hvS, hvi⟩
  have hnv_mem : -v ∈ levelGenSet S hS i :=
    (mem_levelGenSet_iff hS).mpr ⟨hsym v hvS, by simp [hvi]⟩
  have hne : v ≠ -v := fun heq ↦ hvi (by
    have := congrFun heq i; simp only [Pi.neg_apply] at this; omega)
  have hsub : ({v, -v} : Finset (Fin n → ℤ)) ⊆ levelGenSet S hS i := by
    intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact hv_mem
    · rcases Finset.mem_singleton.mp hw' with rfl; exact hnv_mem
  simpa [Finset.card_pair hne] using Finset.card_le_card hsub

lemma two_mul_le_sum_card_levelGenSet {n : ℕ} {S : Set (Fin n → ℤ)} (hS : S.Finite)
    (hsym : ∀ v ∈ S, -v ∈ S) (hgen : AddSubgroup.closure S = ⊤) :
    2 * n ≤ ∑ i : Fin n, (levelGenSet S hS i).card := by
  calc 2 * n = ∑ _i : Fin n, 2 := by simp [mul_comm]
    _ ≤ ∑ i : Fin n, (levelGenSet S hS i).card :=
      Finset.sum_le_sum fun i _ ↦ two_le_card_levelGenSet hS hsym hgen i

lemma two_le_sum_card_levelGenSet {n : ℕ} (hn : 1 ≤ n) {S : Set (Fin n → ℤ)} (hS : S.Finite)
    (hsym : ∀ v ∈ S, -v ∈ S) (hgen : AddSubgroup.closure S = ⊤) :
    2 ≤ ∑ i : Fin n, (levelGenSet S hS i).card :=
  (by omega : 2 ≤ 2 * n).trans (two_mul_le_sum_card_levelGenSet hS hsym hgen)

/-- Lexicographic order-preserving equivalence between `(Σ i : Fin n, Fin (m i))` and
`Fin (∑ i : Fin n, m i)`. -/
def roundEquiv {n : ℕ} (m : Fin n → ℕ) :
    (Σ i : Fin n, Fin (m i)) ≃ Fin (∑ i : Fin n, m i) :=
  finSigmaFinEquiv

lemma roundEquiv_val {n : ℕ} (m : Fin n → ℕ) (p : Σ i : Fin n, Fin (m i)) :
    (roundEquiv m p).1 = ∑ j : Fin p.1.1, m (Fin.castLE p.1.isLt.le j) + p.2.1 := by
  unfold roundEquiv; exact finSigmaFinEquiv_apply p

private lemma prefixSum_add_le_of_lt {n : ℕ} (m : Fin n → ℕ) {i₁ i₂ : Fin n} (hlt : i₁ < i₂) :
    ∑ j : Fin i₁.1, m (Fin.castLE i₁.isLt.le j) + m i₁ ≤
      ∑ j : Fin i₂.1, m (Fin.castLE i₂.isLt.le j) := by
  have hle : i₁.1 + 1 ≤ i₂.1 := hlt
  let f : Fin i₂.1 → ℕ := fun j ↦ m (Fin.castLE i₂.isLt.le j)
  let emb : Fin (i₁.1 + 1) ↪ Fin i₂.1 :=
    ⟨Fin.castLE hle, fun a b hab ↦ Fin.ext (by simpa using congrArg Fin.val hab)⟩
  have hsub : Finset.univ.map emb ⊆ Finset.univ := Finset.subset_univ _
  have hsum := Finset.sum_le_sum_of_subset (f := f) hsub
  rw [Finset.sum_map, Fin.sum_univ_castSucc] at hsum
  refine le_trans (add_le_add ?_ ?_) hsum
  · refine Finset.sum_le_sum fun j _ ↦ le_of_eq ?_
    congr 1
  · exact le_of_eq (by congr 1)

/-- Exact lexicographic order equivalence for `roundEquiv`. -/
theorem roundEquiv_lt_iff {n : ℕ} (m : Fin n → ℕ) (i₁ i₂ : Fin n)
    (j₁ : Fin (m i₁)) (j₂ : Fin (m i₂)) :
    (roundEquiv m ⟨i₁, j₁⟩).1 < (roundEquiv m ⟨i₂, j₂⟩).1 ↔
      i₁ < i₂ ∨ (i₁ = i₂ ∧ j₁.1 < j₂.1) := by
  have hlt_imp : ∀ {a b : Fin n} {ja : Fin (m a)} {jb : Fin (m b)},
      a < b → (roundEquiv m ⟨a, ja⟩).1 < (roundEquiv m ⟨b, jb⟩).1 := by
    intro a b ja jb hab
    rw [roundEquiv_val, roundEquiv_val]
    dsimp only
    have hpre := prefixSum_add_le_of_lt m hab
    have hja := ja.isLt
    omega
  constructor
  · intro hlt
    rcases lt_trichotomy i₁ i₂ with h12 | rfl | h21
    · exact Or.inl h12
    · rw [roundEquiv_val, roundEquiv_val] at hlt
      dsimp only at hlt
      exact Or.inr ⟨rfl, by omega⟩
    · exfalso; exact Nat.lt_asymm hlt (hlt_imp h21)
  · rintro (h12 | ⟨rfl, hjj⟩)
    · exact hlt_imp h12
    · rw [roundEquiv_val, roundEquiv_val]; dsimp only; omega

/-- Level index `i : Fin n` associated to a global step `k : Fin (∑ i, m i)`. -/
def stepLevel {n : ℕ} (m : Fin n → ℕ) (k : Fin (∑ i : Fin n, m i)) : Fin n :=
  ((roundEquiv m).symm k).1

/-- Round index `j : Fin (m (stepLevel m k))` associated to a global step `k`. -/
def stepRound {n : ℕ} (m : Fin n → ℕ) (k : Fin (∑ i : Fin n, m i)) : Fin (m (stepLevel m k)) :=
  ((roundEquiv m).symm k).2

@[simp, grind =] lemma stepLevel_roundEquiv {n : ℕ} (m : Fin n → ℕ) (i : Fin n) (j : Fin (m i)) :
    stepLevel m (roundEquiv m ⟨i, j⟩) = i := by
  unfold stepLevel; simp

lemma stepRound_roundEquiv_val {n : ℕ} (m : Fin n → ℕ) (i : Fin n) (j : Fin (m i)) :
    (stepRound m (roundEquiv m ⟨i, j⟩)).1 = j.1 := by
  unfold stepRound stepLevel
  have heq : (roundEquiv m).symm (roundEquiv m ⟨i, j⟩) = ⟨i, j⟩ :=
    (roundEquiv m).symm_apply_apply ⟨i, j⟩
  cases h : (roundEquiv m).symm (roundEquiv m ⟨i, j⟩) with
  | mk a b =>
    rw [h] at heq
    cases heq
    rfl

@[simp, grind =] lemma roundEquiv_stepLevel_stepRound {n : ℕ} (m : Fin n → ℕ)
    (k : Fin (∑ i : Fin n, m i)) :
    roundEquiv m ⟨stepLevel m k, stepRound m k⟩ = k := by
  unfold stepLevel stepRound
  exact (roundEquiv m).apply_symm_apply k

/-- Enumeration of the level-`i` generating finset `levelGenSet S hS i`. -/
noncomputable def levelVec {n : ℕ} (S : Set (Fin n → ℤ)) (hS : S.Finite) (i : Fin n) :
    Fin (levelGenSet S hS i).card → (Fin n → ℤ) :=
  fun r ↦ ((levelGenSet S hS i).equivFin.symm r).1

lemma levelVec_mem_levelGenSet {n : ℕ} (S : Set (Fin n → ℤ)) (hS : S.Finite) (i : Fin n)
    (r : Fin (levelGenSet S hS i).card) :
    levelVec S hS i r ∈ levelGenSet S hS i := by
  unfold levelVec; exact ((levelGenSet S hS i).equivFin.symm r).2

lemma levelVec_injective {n : ℕ} (S : Set (Fin n → ℤ)) (hS : S.Finite) (i : Fin n) :
    Function.Injective (levelVec S hS i) := fun r₁ r₂ h ↦ by
  unfold levelVec at h
  exact (levelGenSet S hS i).equivFin.symm.injective (Subtype.ext h)

lemma levelVec_surjective {n : ℕ} (S : Set (Fin n → ℤ)) (hS : S.Finite) (i : Fin n)
    {v : Fin n → ℤ} (hv : v ∈ levelGenSet S hS i) :
    ∃ r : Fin (levelGenSet S hS i).card, levelVec S hS i r = v := by
  refine ⟨(levelGenSet S hS i).equivFin ⟨v, hv⟩, ?_⟩
  unfold levelVec; simp

/-- Generator vector `v ∈ S` assigned to global step `k`. -/
noncomputable def stepVec {n : ℕ} (S : Set (Fin n → ℤ)) (hS : S.Finite)
    (k : Fin (∑ i : Fin n, (levelGenSet S hS i).card)) : Fin n → ℤ :=
  levelVec S hS (stepLevel _ k) (stepRound _ k)

lemma stepVec_def {n : ℕ} (S : Set (Fin n → ℤ)) (hS : S.Finite)
    (k : Fin (∑ i : Fin n, (levelGenSet S hS i).card)) :
    stepVec S hS k = levelVec S hS (stepLevel _ k) (stepRound _ k) := by
  unfold stepVec; rfl

lemma stepVec_mem_and_ne_zero {n : ℕ} (S : Set (Fin n → ℤ)) (hS : S.Finite)
    (k : Fin (∑ i : Fin n, (levelGenSet S hS i).card)) :
    stepVec S hS k ∈ S ∧
      (stepVec S hS k) (stepLevel (fun i ↦ (levelGenSet S hS i).card) k) ≠ 0 :=
  (mem_levelGenSet_iff hS).mp (levelVec_mem_levelGenSet S hS _ _)

end GeneratorsAndSteps

/-! ### 2. Repaired Finite Normals Hierarchy -/

section NormalsHierarchy

/-- A primitive integer vector is fixed by `normalizeIntVec`. -/
lemma IsPrimitiveIntVec.normalizeIntVec_eq {n : ℕ} {u : Fin n → ℤ} (hu : IsPrimitiveIntVec u) :
    normalizeIntVec u = u := by
  ext i
  rw [normalizeIntVec_def, (isPrimitiveIntVec_iff.mp hu).2]
  simp

/-- Every standard basis vector `stdBasisVec n i` is primitive. -/
lemma isPrimitiveIntVec_stdBasisVec {n : ℕ} (i : Fin n) :
    IsPrimitiveIntVec (Combinatorics.Grid.stdBasisVec n i) := by
  rw [isPrimitiveIntVec_iff]
  refine ⟨Combinatorics.Grid.stdBasisVec_ne_zero i, Nat.eq_one_of_dvd_one ?_⟩
  have hd := Finset.gcd_dvd (f := fun j : Fin n ↦ (Combinatorics.Grid.stdBasisVec n i j).natAbs)
    (Finset.mem_univ i)
  simpa [Combinatorics.Grid.stdBasisVec_self] using hd

/-- Repaired finite normals hierarchy `W_0 ⊆ W_1 ⊆ ...`: stage `0` collects `± e_i` and normalized
generators `± normalizeIntVec v`, and stage `k + 1` adjoins `candidatePrimitiveNormals S W_k`. -/
def normalsStep {n : ℕ} (S : Set (Fin n → ℤ)) : ℕ → Set (Fin n → ℤ)
  | 0 => (⋃ i : Fin n, {Combinatorics.Grid.stdBasisVec n i, -Combinatorics.Grid.stdBasisVec n i}) ∪
      (⋃ v ∈ S, {normalizeIntVec v, -normalizeIntVec v})
  | k + 1 => normalsStep S k ∪ candidatePrimitiveNormals S (normalsStep S k)

@[simp, grind =] lemma normalsStep_zero {n : ℕ} (S : Set (Fin n → ℤ)) :
    normalsStep S 0 =
      (⋃ i : Fin n, {Combinatorics.Grid.stdBasisVec n i, -Combinatorics.Grid.stdBasisVec n i}) ∪
        (⋃ v ∈ S, {normalizeIntVec v, -normalizeIntVec v}) := by
  unfold normalsStep; rfl

lemma normalsStep_succ {n : ℕ} (S : Set (Fin n → ℤ)) (k : ℕ) :
    normalsStep S (k + 1) =
      normalsStep S k ∪ candidatePrimitiveNormals S (normalsStep S k) := by
  conv_lhs => unfold normalsStep

lemma normalsStep_finite {n : ℕ} {S : Set (Fin n → ℤ)} (hS : S.Finite) (k : ℕ) :
    (normalsStep S k).Finite := by
  induction k with
  | zero =>
    rw [normalsStep_zero]
    refine (Set.finite_iUnion fun _ ↦ (Set.finite_singleton _).insert _).union ?_
    exact hS.biUnion fun _ _ ↦ (Set.finite_singleton _).insert _
  | succ k ih =>
    rw [normalsStep_succ]
    exact ih.union (candidatePrimitiveNormals_finite hS ih)

lemma isPrimitiveIntVec_of_mem_normalsStep {n : ℕ} {S : Set (Fin n → ℤ)}
    (h0 : (0 : Fin n → ℤ) ∉ S) {k : ℕ} {u : Fin n → ℤ} (hu : u ∈ normalsStep S k) :
    IsPrimitiveIntVec u := by
  induction k generalizing u with
  | zero =>
    rw [normalsStep_zero, mem_union] at hu
    rcases hu with hu_basis | hu_gen
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hu_basis
      rcases hi with rfl | rfl
      · exact isPrimitiveIntVec_stdBasisVec i
      · exact (isPrimitiveIntVec_stdBasisVec i).neg
    · obtain ⟨v, hvS, hv⟩ := mem_iUnion₂.mp hu_gen
      have hv_ne : v ≠ 0 := fun h ↦ h0 (h ▸ hvS)
      rcases hv with rfl | rfl
      · exact isPrimitiveIntVec_normalizeIntVec hv_ne
      · exact (isPrimitiveIntVec_normalizeIntVec hv_ne).neg
  | succ k ih =>
    rw [normalsStep_succ, mem_union] at hu
    rcases hu with hu_prev | hu_cand
    · exact ih hu_prev
    · rw [candidatePrimitiveNormals_def] at hu_cand
      exact hu_cand.1

lemma zero_notMem_normalsStep {n : ℕ} {S : Set (Fin n → ℤ)} (h0 : (0 : Fin n → ℤ) ∉ S) (k : ℕ) :
    (0 : Fin n → ℤ) ∉ normalsStep S k := fun hu ↦
  (isPrimitiveIntVec_iff.mp (isPrimitiveIntVec_of_mem_normalsStep h0 hu)).1 rfl

lemma neg_mem_normalsStep_of_mem {n : ℕ} {S : Set (Fin n → ℤ)} {k : ℕ} {u : Fin n → ℤ}
    (hu : u ∈ normalsStep S k) : -u ∈ normalsStep S k := by
  induction k generalizing u with
  | zero =>
    rw [normalsStep_zero, mem_union] at hu ⊢
    rcases hu with hu_basis | hu_gen
    · left
      obtain ⟨i, hi⟩ := mem_iUnion.mp hu_basis
      refine mem_iUnion.mpr ⟨i, ?_⟩
      rcases hi with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (neg_neg _)
    · right
      obtain ⟨v, hvS, hv⟩ := mem_iUnion₂.mp hu_gen
      refine mem_iUnion₂.mpr ⟨v, hvS, ?_⟩
      rcases hv with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (neg_neg _)
  | succ k ih =>
    rw [normalsStep_succ, mem_union] at hu ⊢
    rcases hu with hu_prev | hu_cand
    · exact Or.inl (ih hu_prev)
    · rw [candidatePrimitiveNormals_def] at hu_cand ⊢
      rcases hu_cand with ⟨hu_prim, w₁, hw₁, w₂, hw₂, v, hv, hu₀, hnorm⟩
      refine Or.inr ⟨hu_prim.neg, w₁, hw₁, w₂, hw₂, v, hv, hu₀, ?_⟩
      rcases hnorm with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (neg_neg _)

@[simp, grind =] lemma neg_mem_normalsStep_iff {n : ℕ} {S : Set (Fin n → ℤ)} {k : ℕ}
    {u : Fin n → ℤ} : -u ∈ normalsStep S k ↔ u ∈ normalsStep S k :=
  ⟨fun h ↦ neg_neg u ▸ neg_mem_normalsStep_of_mem h, neg_mem_normalsStep_of_mem⟩

lemma normalsStep_mono {n : ℕ} (S : Set (Fin n → ℤ)) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    normalsStep S k₁ ⊆ normalsStep S k₂ := by
  induction hk with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans (by rw [normalsStep_succ]; exact subset_union_left)

lemma stdBasisVec_mem_normalsStep {n : ℕ} (S : Set (Fin n → ℤ)) (k : ℕ) (i : Fin n) :
    Combinatorics.Grid.stdBasisVec n i ∈ normalsStep S k :=
  normalsStep_mono S (Nat.zero_le k) (by
    rw [normalsStep_zero]; exact mem_union_left _ (mem_iUnion.mpr ⟨i, Or.inl rfl⟩))

lemma normalizeIntVec_mem_normalsStep {n : ℕ} {S : Set (Fin n → ℤ)} {v : Fin n → ℤ}
    (hv : v ∈ S) (k : ℕ) : normalizeIntVec v ∈ normalsStep S k :=
  normalsStep_mono S (Nat.zero_le k) (by
    rw [normalsStep_zero]; exact mem_union_right _ (mem_iUnion₂.mpr ⟨v, hv, Or.inl rfl⟩))

lemma two_mul_le_card_normalsStep {n : ℕ} {S : Set (Fin n → ℤ)} (hS : S.Finite) (k : ℕ) :
    2 * n ≤ (normalsStep_finite hS k).toFinset.card := by
  let f : Fin n × Bool → (Fin n → ℤ) := fun p ↦
    if p.2 then Combinatorics.Grid.stdBasisVec n p.1 else -Combinatorics.Grid.stdBasisVec n p.1
  have hinj : Function.Injective f := by
    rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
    have hi : i₁ = i₂ := by
      by_contra hne
      have h0 := congrFun h i₁
      cases b₁ <;> cases b₂ <;> simp [f, Combinatorics.Grid.stdBasisVec_self,
        Combinatorics.Grid.stdBasisVec_ne hne] at h0
    subst hi
    have hb : b₁ = b₂ := by
      have h0 := congrFun h i₁
      cases b₁ <;> cases b₂ <;> simp [f, Combinatorics.Grid.stdBasisVec_self] at h0 <;> rfl
    subst hb; rfl
  have hsub : (Finset.univ.image f) ⊆ (normalsStep_finite hS k).toFinset := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨⟨i, b⟩, _, rfl⟩
    rw [Set.Finite.mem_toFinset]
    cases b
    · exact neg_mem_normalsStep_of_mem (stdBasisVec_mem_normalsStep S k i)
    · exact stdBasisVec_mem_normalsStep S k i
  have hcard : (Finset.univ.image f).card = 2 * n := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool, mul_comm]
  exact hcard ▸ Finset.card_le_card hsub

end NormalsHierarchy

/-! ### 3. Parameter Bundle, Existence, Monotonicity & Derived Bounds -/

section ParameterBundle

/-- Complete parameter bundle for the inductive polyhedral marker construction in Sections 4.1–4.2
of `arXiv:2606.15627` (with Euclidean-norm scaling in Lemma 3.8). -/
structure ConstructionParams (n d₀ : ℕ) (S₀ : Set (Fin n → ℤ)) where
  hn : 1 ≤ n
  hd₀ : 1 ≤ d₀
  hS₀_fin : S₀.Finite
  hS₀_zero : (0 : Fin n → ℤ) ∉ S₀
  hS₀_gen : AddSubgroup.closure S₀ = ⊤
  /-- Finite symmetrized generating set `S = S₀ ∪ (-S₀)`. -/
  sFin : Finset (Fin n → ℤ)
  coe_S_fin : (sFin : Set (Fin n → ℤ)) = symGenSet S₀
  /-- Number of active generators `m i = |S_i|` at coordinate level `i`. -/
  m : Fin n → ℕ
  two_le_m : ∀ i : Fin n, 2 ≤ m i
  /-- Total number of inductive rounds `Q = ∑ i, m i`. -/
  Q : ℕ
  Q_eq : Q = ∑ i : Fin n, m i
  two_mul_le_Q : 2 * n ≤ Q
  two_le_Q : 2 ≤ Q
  /-- Enumeration of the generators `S_i` with nonzero `i`-th coordinate at level `i`. -/
  vVec : (i : Fin n) → Fin (m i) → (Fin n → ℤ)
  vVec_mem : ∀ i r, vVec i r ∈ sFin ∧ vVec i r i ≠ 0
  vVec_inj : ∀ i : Fin n, Function.Injective (vVec i)
  vVec_surj : ∀ i : Fin n, ∀ v ∈ sFin, v i ≠ 0 → ∃ r, vVec i r = v
  /-- Finite hierarchy `W_k` of primitive integer normals at step `k`. -/
  wFin : ℕ → Finset (Fin n → ℤ)
  coe_W_fin : ∀ k : ℕ, (wFin k : Set (Fin n → ℤ)) = normalsStep (sFin : Set (Fin n → ℤ)) k
  /-- Ambient finite set `A = W_{2Q}` of all candidate primitive integer normals. -/
  aFin : Finset (Fin n → ℤ)
  A_fin_eq : aFin = wFin (2 * Q)
  /-- Cardinality `a = |A|` of the ambient primitive normal set. -/
  a : ℕ
  a_eq : a = aFin.card
  two_mul_le_a : 2 * n ≤ a
  one_le_a : 1 ≤ a
  /-- Uniform `δ`-extension Euclidean neighborhood factor `λ(A, a)` from `lem:extension`. -/
  lam : ℕ
  one_le_lam : 1 ≤ lam
  lam_spec : ∀ (δ : ℝ), 0 < δ → ∀ specs : Fin a → HalfSpaceSpec n,
    (∀ j : Fin a, ∃ v ∈ (aFin : Set (Fin n → ℤ)), (specs j).normal = intToEuclid v) →
    IsNDimLeMHedron a (polyhedronOfSpecs specs) →
    polyExtension δ specs ⊆
      {x : EuclideanSpace ℝ (Fin n) | ∃ y ∈ polyhedronOfSpecs specs, dist x y ≤ (lam : ℝ) * δ}
  /-- Maximum supremum norm `t = max_{v ∈ S} ‖v‖_∞` of generators. -/
  t : ℕ
  one_le_t : 1 ≤ t
  supNorm_le_t : ∀ v ∈ sFin, intVecSupNorm v ≤ t
  /-- Volume upper bound `N₀ = (4t + 5)^n` on nearby marker regions. -/
  N₀ : ℕ
  N₀_eq : N₀ = (4 * t + 5) ^ n
  one_le_N₀ : 1 ≤ N₀
  /-- Uniform polyhedral package height `H` dominating all `stripMarkerHeight n d₀ v i`. -/
  H : ℕ
  one_le_H : 1 ≤ H
  stripMarkerHeight_le_H : ∀ (i : Fin n) (v : Fin n → ℤ),
    v ∈ sFin → v i ≠ 0 → stripMarkerHeight n d₀ v i ≤ H
  /-- Uniform lower bound `t₀ ∈ (0, 1)` on positive normalized projections `⟨v, u⟩ / ‖u‖²`. -/
  t₀ : ℝ
  t₀_pos : 0 < t₀
  t₀_lt_one : t₀ < 1
  t₀_le_proj : ∀ v ∈ sFin, ∀ u ∈ aFin, 0 < ⟪intToEuclid v, intToEuclid u⟫ →
    t₀ ≤ ⟪intToEuclid v, intToEuclid u⟫ / ‖intToEuclid u‖ ^ 2
  /-- Inductive coordinate-diameter bound sequence `l_k`. -/
  lSeq : ℕ → ℝ
  /-- Intermediate Part-A coordinate-diameter bound sequence `l'_k`. -/
  lPrimeSeq : ℕ → ℝ
  /-- Inductive per-region package cardinality bound sequence `b_k`. -/
  bSeq : ℕ → ℕ
  /-- Intermediate Part-A per-region package cardinality bound sequence `b'_k`. -/
  bPrimeSeq : ℕ → ℕ
  /-- Intermediate Part-A extension-spacing denominator sequence `c'_k`. -/
  cPrimeSeq : ℕ → ℕ
  /-- Inductive Euclidean separation denominator sequence `c_k`. -/
  cSeq : ℕ → ℕ
  lSeq_zero : lSeq 0 = 1
  bSeq_zero : bSeq 0 = 2
  cSeq_zero_gt : 3 * (2 * N₀ * bSeq 0 + 7) < cSeq 0
  one_le_cSeq_zero : 1 ≤ cSeq 0
  cPrimeSeq_succ_gt : ∀ r : ℕ, 3 * lam * cSeq r < cPrimeSeq (r + 1)
  lPrimeSeq_succ : ∀ r : ℕ,
    lPrimeSeq (r + 1) = lSeq r + 2 * (lam : ℝ) / (cPrimeSeq (r + 1) : ℝ)
  lSeq_succ : ∀ r : ℕ,
    lSeq (r + 1) = lPrimeSeq (r + 1) +
      (lam : ℝ) / (8 * (a : ℝ) * (cPrimeSeq (r + 1) : ℝ)) + (H : ℝ) * (t : ℝ)
  bPrimeSeq_succ : ∀ r : ℕ,
    bPrimeSeq (r + 1) = a * bSeq r * Nat.ceil
      (8 * (a : ℝ) * (cPrimeSeq (r + 1) : ℝ) * lPrimeSeq (r + 1) *
        Real.sqrt n * (t : ℝ) / (lam : ℝ) + 2) + bSeq r
  bSeq_succ : ∀ r : ℕ,
    bSeq (r + 1) = bPrimeSeq (r + 1) + 2 ^ (1 + N₀ * a * bPrimeSeq (r + 1))
  cSeq_succ_gt : ∀ r : ℕ,
    3 * (2 * (N₀ : ℝ) * (bSeq (r + 1) : ℝ) + (bSeq (r + 1) : ℝ) + 5) +
      (cPrimeSeq (r + 1) : ℝ) + 10 * (a : ℝ) * (cPrimeSeq (r + 1) : ℝ) *
        Real.sqrt n * (t : ℝ) / ((lam : ℝ) * t₀) +
      3 * (cPrimeSeq (r + 1) : ℝ) / (lam : ℝ) < (cSeq (r + 1) : ℝ)
  /-- Marker-region base side length `D`. -/
  D : ℕ
  D_gt : 8 * (a : ℝ) * (cSeq (Q - 1) : ℝ) * lSeq (Q - 1) * (d₀ : ℝ) * (t : ℝ) < (D : ℝ)
  vol_D_le : n * (4 * t + 6) ^ (n - 1) ≤ D
  one_le_D : 1 ≤ D
  /-- Clopen slice separation parameter `δ` for the partition `(X_s)`. -/
  delta : ℕ
  delta_gt : Real.sqrt n * (6 * (t : ℝ) + 6) * ((D : ℝ) + 1) < (delta : ℝ)
  one_le_delta : 1 ≤ delta

private structure StepTuple where
  l : ℝ
  lPrime : ℝ
  b : ℕ
  bPrime : ℕ
  c : ℕ
  cPrime : ℕ

private noncomputable def buildStepTuple (n a lam N₀ H t : ℕ) (t₀ : ℝ) : ℕ → StepTuple
  | 0 =>
      { l := 1
        lPrime := 1
        b := 2
        bPrime := 2
        c := 3 * (2 * N₀ * 2 + 7) + 1
        cPrime := 1 }
  | r + 1 =>
      let prev := buildStepTuple n a lam N₀ H t t₀ r
      let cp := 3 * lam * prev.c + 1
      let lp := prev.l + 2 * (lam : ℝ) / (cp : ℝ)
      let l := lp + (lam : ℝ) / (8 * (a : ℝ) * (cp : ℝ)) + (H : ℝ) * (t : ℝ)
      let bp := a * prev.b * Nat.ceil
        (8 * (a : ℝ) * (cp : ℝ) * lp * Real.sqrt n * (t : ℝ) / (lam : ℝ) + 2) + prev.b
      let b := bp + 2 ^ (1 + N₀ * a * bp)
      let cr : ℝ := 3 * (2 * (N₀ : ℝ) * (b : ℝ) + (b : ℝ) + 5) + (cp : ℝ) +
        10 * (a : ℝ) * (cp : ℝ) * Real.sqrt n * (t : ℝ) / ((lam : ℝ) * t₀) +
        3 * (cp : ℝ) / (lam : ℝ)
      { l := l
        lPrime := lp
        b := b
        bPrime := bp
        c := Nat.floor cr + 1
        cPrime := cp }

/-- Existence of a valid `ConstructionParams` bundle for any finite generating set `S₀ ⊆ ℤ^n` with
`0 ∉ S₀` and `1 ≤ n, d₀`. -/
theorem exists_constructionParams {n d₀ : ℕ} (hn : 1 ≤ n) (hd₀ : 1 ≤ d₀)
    {S₀ : Set (Fin n → ℤ)} (hS₀ : S₀.Finite) (h0 : (0 : Fin n → ℤ) ∉ S₀)
    (hgen : AddSubgroup.closure S₀ = ⊤) :
    Nonempty (ConstructionParams n d₀ S₀) := by
  classical
  let S := symGenSet S₀
  have hS_fin : S.Finite := symGenSet_finite hS₀
  have hS_0 : (0 : Fin n → ℤ) ∉ S := zero_notMem_symGenSet h0
  have hS_sym : ∀ v ∈ S, -v ∈ S := fun v hv ↦ (neg_mem_symGenSet_iff v).mpr hv
  have hS_gen : AddSubgroup.closure S = ⊤ := closure_symGenSet_eq_top hgen
  let sFin : Finset (Fin n → ℤ) := hS_fin.toFinset
  have hS_coe : (sFin : Set (Fin n → ℤ)) = S := hS_fin.coe_toFinset
  let m : Fin n → ℕ := fun i ↦ (levelGenSet S hS_fin i).card
  have hm : ∀ i : Fin n, 2 ≤ m i := fun i ↦ two_le_card_levelGenSet hS_fin hS_sym hS_gen i
  let Q : ℕ := ∑ i : Fin n, m i
  have h2nQ : 2 * n ≤ Q := two_mul_le_sum_card_levelGenSet hS_fin hS_sym hS_gen
  have h2Q : 2 ≤ Q := two_le_sum_card_levelGenSet hn hS_fin hS_sym hS_gen
  let vVec : (i : Fin n) → Fin (m i) → (Fin n → ℤ) := levelVec S hS_fin
  have hvVec_mem : ∀ i r, vVec i r ∈ sFin ∧ vVec i r i ≠ 0 := fun i r ↦ by
    have hmem := (mem_levelGenSet_iff hS_fin).mp (levelVec_mem_levelGenSet S hS_fin i r)
    exact ⟨hS_fin.mem_toFinset.mpr hmem.1, hmem.2⟩
  have hvVec_inj : ∀ i : Fin n, Function.Injective (vVec i) := levelVec_injective S hS_fin
  have hvVec_surj : ∀ i : Fin n, ∀ v ∈ sFin, v i ≠ 0 → ∃ r, vVec i r = v := fun i v hv hvi ↦
    levelVec_surjective S hS_fin i ((mem_levelGenSet_iff hS_fin).mpr
      ⟨hS_fin.mem_toFinset.mp hv, hvi⟩)
  let hS_fin' : (sFin : Set (Fin n → ℤ)).Finite := sFin.finite_toSet
  let wFin : ℕ → Finset (Fin n → ℤ) := fun k ↦ (normalsStep_finite hS_fin' k).toFinset
  have hW_coe : ∀ k, (wFin k : Set (Fin n → ℤ)) = normalsStep (sFin : Set (Fin n → ℤ)) k :=
    fun k ↦ (normalsStep_finite hS_fin' k).coe_toFinset
  let aFin : Finset (Fin n → ℤ) := wFin (2 * Q)
  let a : ℕ := aFin.card
  have h2na : 2 * n ≤ a := two_mul_le_card_normalsStep hS_fin' (2 * Q)
  have h1a : 1 ≤ a := by omega
  have hA_ne : ∀ v ∈ (aFin : Set (Fin n → ℤ)), v ≠ 0 := by
    intro v hv h0v
    change v ∈ (wFin (2 * Q) : Set (Fin n → ℤ)) at hv
    rw [hW_coe] at hv
    exact zero_notMem_normalsStep (hS_coe ▸ hS_0) (2 * Q) (h0v ▸ hv)
  obtain ⟨lam, h1lam, hlam_spec⟩ :=
    exists_extension_radius_factor h1a hn aFin.finite_toSet hA_ne
  let t : ℕ := max 1 (sFin.sup intVecSupNorm)
  have h1t : 1 ≤ t := le_max_left 1 _
  have hsup_t : ∀ v ∈ sFin, intVecSupNorm v ≤ t := fun v hv ↦
    (Finset.le_sup (f := intVecSupNorm) hv).trans (le_max_right 1 _)
  let N₀ : ℕ := (4 * t + 5) ^ n
  have h1N₀ : 1 ≤ N₀ := Nat.one_le_pow n (4 * t + 5) (by omega)
  let H : ℕ := max 1 ((Finset.univ ×ˢ sFin).sup fun p : Fin n × (Fin n → ℤ) ↦
    stripMarkerHeight n d₀ p.2 p.1)
  have h1H : 1 ≤ H := le_max_left 1 _
  have hH_le : ∀ (i : Fin n) (v : Fin n → ℤ),
      v ∈ sFin → v i ≠ 0 → stripMarkerHeight n d₀ v i ≤ H := by
    intro i v hv _
    have hmem : (i, v) ∈ Finset.univ ×ˢ sFin := Finset.mem_product.mpr ⟨Finset.mem_univ i, hv⟩
    exact (Finset.le_sup (f := fun p : Fin n × (Fin n → ℤ) ↦ stripMarkerHeight n d₀ p.2 p.1)
      hmem).trans (le_max_right 1 _)
  let posVals : Finset ℝ :=
    ((sFin ×ˢ aFin).image fun p : (Fin n → ℤ) × (Fin n → ℤ) ↦
      ⟪intToEuclid p.1, intToEuclid p.2⟫ / ‖intToEuclid p.2‖ ^ 2).filter (0 < ·)
  let t₀ : ℝ := if h : posVals.Nonempty then min (1 / 2) (posVals.min' h) else 1 / 2
  have ht₀_pos : 0 < t₀ := by
    dsimp only [t₀]; split_ifs with hp
    · refine lt_min (by norm_num) ?_
      exact (Finset.mem_filter.mp (Finset.min'_mem posVals hp)).2
    · norm_num
  have ht₀_lt : t₀ < 1 := by
    dsimp only [t₀]; split_ifs with hp
    · exact (min_le_left _ _).trans_lt (by norm_num)
    · norm_num
  have ht₀_proj : ∀ v ∈ sFin, ∀ u ∈ aFin, 0 < ⟪intToEuclid v, intToEuclid u⟫ →
      t₀ ≤ ⟪intToEuclid v, intToEuclid u⟫ / ‖intToEuclid u‖ ^ 2 := by
    intro v hv u hu hpos
    have hu0 : intToEuclid u ≠ 0 := by simpa [intToEuclid_eq_zero_iff] using hA_ne u hu
    have hnorm_sq : 0 < ‖intToEuclid u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
    have hval_pos : 0 < ⟪intToEuclid v, intToEuclid u⟫ / ‖intToEuclid u‖ ^ 2 :=
      div_pos hpos hnorm_sq
    have hmem : ⟪intToEuclid v, intToEuclid u⟫ / ‖intToEuclid u‖ ^ 2 ∈ posVals :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨(v, u), Finset.mem_product.mpr ⟨hv, hu⟩, rfl⟩, hval_pos⟩
    have hne : posVals.Nonempty := ⟨_, hmem⟩
    dsimp only [t₀]
    rw [dite_eq_left hne]
    exact (min_le_right _ _).trans (Finset.min'_le posVals _ hmem)
  let tup := buildStepTuple n a lam N₀ H t t₀
  let D_raw : ℝ := 8 * (a : ℝ) * ((tup (Q - 1)).c : ℝ) * (tup (Q - 1)).l * (d₀ : ℝ) * (t : ℝ)
  let D : ℕ := max (n * (4 * t + 6) ^ (n - 1)) (Nat.floor D_raw + 1)
  have hD_vol : n * (4 * t + 6) ^ (n - 1) ≤ D := le_max_left _ _
  have h1D : 1 ≤ D := by
    have hpow : 1 ≤ (4 * t + 6) ^ (n - 1) := Nat.one_le_pow (n - 1) (4 * t + 6) (by omega)
    exact (Nat.succ_le_of_lt (Nat.mul_pos hn hpow)).trans hD_vol
  have hD_gt : D_raw < (D : ℝ) := by
    have hD_ge : ((Nat.floor D_raw + 1 : ℕ) : ℝ) ≤ (D : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
    have hlt : D_raw < (Nat.floor D_raw : ℝ) + 1 := Nat.lt_floor_add_one D_raw
    push_cast at hD_ge; linarith
  let delta_raw : ℝ := Real.sqrt n * (6 * (t : ℝ) + 6) * ((D : ℝ) + 1)
  let delta : ℕ := Nat.floor delta_raw + 1
  have hdelta_gt : delta_raw < (delta : ℝ) := by
    have hlt := Nat.lt_floor_add_one delta_raw
    simpa [delta, Nat.cast_add, Nat.cast_one] using hlt
  have h1delta : 1 ≤ delta := by simp [delta]
  refine ⟨{
    hn := hn
    hd₀ := hd₀
    hS₀_fin := hS₀
    hS₀_zero := h0
    hS₀_gen := hgen
    sFin := sFin
    coe_S_fin := hS_coe
    m := m
    two_le_m := hm
    Q := Q
    Q_eq := rfl
    two_mul_le_Q := h2nQ
    two_le_Q := h2Q
    vVec := vVec
    vVec_mem := hvVec_mem
    vVec_inj := hvVec_inj
    vVec_surj := hvVec_surj
    wFin := wFin
    coe_W_fin := hW_coe
    aFin := aFin
    A_fin_eq := rfl
    a := a
    a_eq := rfl
    two_mul_le_a := h2na
    one_le_a := h1a
    lam := lam
    one_le_lam := h1lam
    lam_spec := hlam_spec
    t := t
    one_le_t := h1t
    supNorm_le_t := hsup_t
    N₀ := N₀
    N₀_eq := rfl
    one_le_N₀ := h1N₀
    H := H
    one_le_H := h1H
    stripMarkerHeight_le_H := hH_le
    t₀ := t₀
    t₀_pos := ht₀_pos
    t₀_lt_one := ht₀_lt
    t₀_le_proj := ht₀_proj
    lSeq := fun r ↦ (tup r).l
    lPrimeSeq := fun r ↦ (tup r).lPrime
    bSeq := fun r ↦ (tup r).b
    bPrimeSeq := fun r ↦ (tup r).bPrime
    cPrimeSeq := fun r ↦ (tup r).cPrime
    cSeq := fun r ↦ (tup r).c
    lSeq_zero := rfl
    bSeq_zero := rfl
    cSeq_zero_gt := by dsimp only [tup, buildStepTuple]; omega
    one_le_cSeq_zero := by dsimp only [tup, buildStepTuple]; omega
    cPrimeSeq_succ_gt := fun r ↦ by dsimp only [tup, buildStepTuple]; omega
    lPrimeSeq_succ := fun r ↦ rfl
    lSeq_succ := fun r ↦ rfl
    bPrimeSeq_succ := fun r ↦ rfl
    bSeq_succ := fun r ↦ rfl
    cSeq_succ_gt := fun r ↦ by
      dsimp only [tup, buildStepTuple]
      simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one _
    D := D
    D_gt := hD_gt
    vol_D_le := hD_vol
    one_le_D := h1D
    delta := delta
    delta_gt := hdelta_gt
    one_le_delta := h1delta }⟩

namespace ConstructionParams

variable {n d₀ : ℕ} {S₀ : Set (Fin n → ℤ)} (P : ConstructionParams n d₀ S₀)

/-- Lexicographic round bijection on `P` targeting `Fin P.Q`. -/
def roundEquiv : (Σ i : Fin n, Fin (P.m i)) ≃ Fin P.Q :=
  (Papers.arxiv_2606_15627.roundEquiv P.m).trans (finCongr P.Q_eq.symm)

lemma roundEquiv_val (i : Fin n) (j : Fin (P.m i)) :
    (P.roundEquiv ⟨i, j⟩).1 = (Papers.arxiv_2606_15627.roundEquiv P.m ⟨i, j⟩).1 := by
  unfold roundEquiv; rfl

theorem roundEquiv_lt_iff (i₁ i₂ : Fin n) (j₁ : Fin (P.m i₁)) (j₂ : Fin (P.m i₂)) :
    (P.roundEquiv ⟨i₁, j₁⟩).1 < (P.roundEquiv ⟨i₂, j₂⟩).1 ↔
      i₁ < i₂ ∨ (i₁ = i₂ ∧ j₁.1 < j₂.1) := by
  rw [P.roundEquiv_val, P.roundEquiv_val]
  exact Papers.arxiv_2606_15627.roundEquiv_lt_iff P.m i₁ i₂ j₁ j₂

/-- Level index `i : Fin n` of global step `k : Fin P.Q`. -/
def stepLevel (k : Fin P.Q) : Fin n :=
  Papers.arxiv_2606_15627.stepLevel P.m (finCongr P.Q_eq k)

/-- Round index inside level `P.stepLevel k` of global step `k : Fin P.Q`. -/
def stepRound (k : Fin P.Q) : Fin (P.m (P.stepLevel k)) :=
  Papers.arxiv_2606_15627.stepRound P.m (finCongr P.Q_eq k)

/-- Generator vector assigned to global step `k : Fin P.Q`. -/
def stepVec (k : Fin P.Q) : Fin n → ℤ :=
  P.vVec (P.stepLevel k) (P.stepRound k)

lemma stepVec_def (k : Fin P.Q) :
    P.stepVec k = P.vVec (P.stepLevel k) (P.stepRound k) := by
  unfold stepVec
  rfl

lemma stepVec_mem (k : Fin P.Q) : P.stepVec k ∈ P.sFin :=
  (P.vVec_mem _ _).1

lemma stepVec_coord_ne_zero (k : Fin P.Q) : P.stepVec k (P.stepLevel k) ≠ 0 :=
  (P.vVec_mem _ _).2

@[simp, grind =] lemma stepLevel_roundEquiv (i : Fin n) (j : Fin (P.m i)) :
    P.stepLevel (P.roundEquiv ⟨i, j⟩) = i := by
  unfold stepLevel roundEquiv
  simp

lemma roundEquiv_stepLevel_stepRound (k : Fin P.Q) :
    P.roundEquiv ⟨P.stepLevel k, P.stepRound k⟩ = k := by
  unfold roundEquiv stepLevel stepRound
  simp

lemma stepRound_roundEquiv_val (i : Fin n) (j : Fin (P.m i)) :
    (P.stepRound (P.roundEquiv ⟨i, j⟩)).1 = j.1 := by
  have heq : (⟨P.stepLevel (P.roundEquiv ⟨i, j⟩), P.stepRound (P.roundEquiv ⟨i, j⟩)⟩ :
      Σ r : Fin n, Fin (P.m r)) = ⟨i, j⟩ :=
    P.roundEquiv.injective (P.roundEquiv_stepLevel_stepRound (P.roundEquiv ⟨i, j⟩))
  have ha : P.stepLevel (P.roundEquiv ⟨i, j⟩) = i := P.stepLevel_roundEquiv i j
  generalize P.stepLevel (P.roundEquiv ⟨i, j⟩) = a,
    P.stepRound (P.roundEquiv ⟨i, j⟩) = b at heq ha ⊢
  subst ha
  cases heq
  rfl

lemma stepVec_roundEquiv (i : Fin n) (j : Fin (P.m i)) :
    P.stepVec (P.roundEquiv ⟨i, j⟩) = P.vVec i j := by
  rw [stepVec_def]
  have ha : P.stepLevel (P.roundEquiv ⟨i, j⟩) = i := P.stepLevel_roundEquiv i j
  have hb : (P.stepRound (P.roundEquiv ⟨i, j⟩)).1 = j.1 := P.stepRound_roundEquiv_val i j
  generalize P.stepLevel (P.roundEquiv ⟨i, j⟩) = i',
    P.stepRound (P.roundEquiv ⟨i, j⟩) = j' at ha hb ⊢
  cases ha
  exact congrArg (P.vVec _) (Fin.ext hb)

lemma one_le_cSeq (r : ℕ) : 1 ≤ P.cSeq r := by
  cases r with
  | zero => exact P.one_le_cSeq_zero
  | succ r =>
    have hgt := P.cSeq_succ_gt r
    have hc' : 1 ≤ P.cPrimeSeq (r + 1) := by
      have h1 := P.cPrimeSeq_succ_gt r
      have := P.one_le_lam
      omega
    have hnn1 : 0 ≤ 3 * (2 * (P.N₀ : ℝ) * (P.bSeq (r + 1) : ℝ) + (P.bSeq (r + 1) : ℝ) + 5) := by
      positivity
    have hnn2 : 0 ≤ 10 * (P.a : ℝ) * (P.cPrimeSeq (r + 1) : ℝ) *
        Real.sqrt n * (P.t : ℝ) / ((P.lam : ℝ) * P.t₀) :=
      div_nonneg (by positivity) (mul_pos (Nat.cast_pos.mpr P.one_le_lam) P.t₀_pos).le
    have hnn3 : 0 ≤ 3 * (P.cPrimeSeq (r + 1) : ℝ) / (P.lam : ℝ) := by positivity
    have hlt : (P.cPrimeSeq (r + 1) : ℝ) < (P.cSeq (r + 1) : ℝ) := by linarith
    exact hc'.trans (Nat.cast_lt (α := ℝ).mp hlt).le

lemma one_le_cPrimeSeq_succ (r : ℕ) : 1 ≤ P.cPrimeSeq (r + 1) := by
  have := P.cPrimeSeq_succ_gt r
  have := P.one_le_lam
  have := P.one_le_cSeq r
  omega

lemma cPrimeSeq_lt_cSeq (r : ℕ) : P.cPrimeSeq (r + 1) < P.cSeq (r + 1) := by
  have hgt := P.cSeq_succ_gt r
  have hnn1 : 0 ≤ 3 * (2 * (P.N₀ : ℝ) * (P.bSeq (r + 1) : ℝ) + (P.bSeq (r + 1) : ℝ) + 5) := by
    positivity
  have hnn2 : 0 ≤ 10 * (P.a : ℝ) * (P.cPrimeSeq (r + 1) : ℝ) *
      Real.sqrt n * (P.t : ℝ) / ((P.lam : ℝ) * P.t₀) :=
    div_nonneg (by positivity) (mul_pos (Nat.cast_pos.mpr P.one_le_lam) P.t₀_pos).le
  have hnn3 : 0 ≤ 3 * (P.cPrimeSeq (r + 1) : ℝ) / (P.lam : ℝ) := by positivity
  exact Nat.cast_lt (α := ℝ).mp (by linarith)

lemma lSeq_le_succ (r : ℕ) : P.lSeq r ≤ P.lSeq (r + 1) := by
  rw [P.lSeq_succ r, P.lPrimeSeq_succ r]
  have h1 : 0 ≤ 2 * (P.lam : ℝ) / (P.cPrimeSeq (r + 1) : ℝ) := by positivity
  have h2 : 0 ≤ (P.lam : ℝ) / (8 * (P.a : ℝ) * (P.cPrimeSeq (r + 1) : ℝ)) := by positivity
  have h3 : 0 ≤ (P.H : ℝ) * (P.t : ℝ) := by positivity
  linarith

lemma lPrimeSeq_le_lSeq (r : ℕ) : P.lPrimeSeq (r + 1) ≤ P.lSeq (r + 1) := by
  rw [P.lSeq_succ r]
  have h1 : 0 ≤ (P.lam : ℝ) / (8 * (P.a : ℝ) * (P.cPrimeSeq (r + 1) : ℝ)) := by positivity
  have h2 : 0 ≤ (P.H : ℝ) * (P.t : ℝ) := by positivity
  linarith

lemma bSeq_le_succ (r : ℕ) : P.bSeq r ≤ P.bSeq (r + 1) := by
  rw [P.bSeq_succ r, P.bPrimeSeq_succ r]
  exact (Nat.le_add_left (P.bSeq r) _).trans (Nat.le_add_right _ _)

lemma cSeq_le_succ (r : ℕ) : P.cSeq r ≤ P.cSeq (r + 1) := by
  have h1 : P.cSeq r ≤ 3 * P.lam * P.cSeq r :=
    Nat.le_mul_of_pos_left _ (by have := P.one_le_lam; omega)
  exact (h1.trans (P.cPrimeSeq_succ_gt r).le).trans (P.cPrimeSeq_lt_cSeq r).le

lemma lSeq_mono {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) : P.lSeq r₁ ≤ P.lSeq r₂ :=
  monotone_nat_of_le_succ P.lSeq_le_succ hr

lemma bSeq_mono {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) : P.bSeq r₁ ≤ P.bSeq r₂ :=
  monotone_nat_of_le_succ P.bSeq_le_succ hr

lemma cSeq_mono {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) : P.cSeq r₁ ≤ P.cSeq r₂ :=
  monotone_nat_of_le_succ P.cSeq_le_succ hr

lemma seq_mono {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    P.lSeq r₁ ≤ P.lSeq r₂ ∧ P.bSeq r₁ ≤ P.bSeq r₂ ∧ P.cSeq r₁ ≤ P.cSeq r₂ :=
  ⟨P.lSeq_mono hr, P.bSeq_mono hr, P.cSeq_mono hr⟩

lemma one_le_lSeq (r : ℕ) : 1 ≤ P.lSeq r := by
  simpa [P.lSeq_zero] using P.lSeq_mono (Nat.zero_le r)

lemma one_le_bSeq (r : ℕ) : 1 ≤ P.bSeq r := by
  have := P.bSeq_mono (Nat.zero_le r)
  rw [P.bSeq_zero] at this
  omega

lemma Ht_lt_lSeq_succ (r : ℕ) : (P.H : ℝ) * (P.t : ℝ) < P.lSeq (r + 1) := by
  rw [P.lSeq_succ r, P.lPrimeSeq_succ r]
  have h1 : 1 ≤ P.lSeq r := P.one_le_lSeq r
  have h2 : 0 ≤ 2 * (P.lam : ℝ) / (P.cPrimeSeq (r + 1) : ℝ) := by positivity
  have h3 : 0 ≤ (P.lam : ℝ) / (8 * (P.a : ℝ) * (P.cPrimeSeq (r + 1) : ℝ)) := by positivity
  linarith

private lemma nine_le_N₀ : 9 ≤ P.N₀ := by
  rw [P.N₀_eq]
  have ht : 9 ≤ 4 * P.t + 5 := by have := P.one_le_t; omega
  calc 9 = 9 ^ 1 := (pow_one 9).symm
    _ ≤ (4 * P.t + 5) ^ 1 := Nat.pow_le_pow_left ht 1
    _ ≤ (4 * P.t + 5) ^ n := Nat.pow_le_pow_right (by omega) P.hn

/-- Exponential lower growth `3 ^ r * 129 ≤ P.cSeq r`. -/
lemma cSeq_ge_pow_mul (r : ℕ) : 3 ^ r * 129 ≤ P.cSeq r := by
  induction r with
  | zero =>
    have hN₀ := P.nine_le_N₀
    have hc0 := P.cSeq_zero_gt
    rw [P.bSeq_zero] at hc0
    simp only [pow_zero, one_mul]
    omega
  | succ r ih =>
    have h1 : 3 * P.cSeq r ≤ 3 * P.lam * P.cSeq r :=
      Nat.mul_le_mul_right _ (by have := P.one_le_lam; omega)
    have h2 : 3 * P.cSeq r ≤ P.cSeq (r + 1) :=
      (h1.trans (P.cPrimeSeq_succ_gt r).le).trans (P.cPrimeSeq_lt_cSeq r).le
    calc 3 ^ (r + 1) * 129 = 3 * (3 ^ r * 129) := by rw [pow_succ']; ring
      _ ≤ 3 * P.cSeq r := Nat.mul_le_mul_left 3 ih
      _ ≤ P.cSeq (r + 1) := h2

private lemma c_succ_gt_mainpoly_term (r : ℕ) :
    10 * (P.a : ℝ) * (P.cPrimeSeq (r + 1) : ℝ) * Real.sqrt n * (P.t : ℝ) /
      ((P.lam : ℝ) * P.t₀) < (P.cSeq (r + 1) : ℝ) := by
  have hgt := P.cSeq_succ_gt r
  have hnn1 : 0 ≤ 3 * (2 * (P.N₀ : ℝ) * (P.bSeq (r + 1) : ℝ) + (P.bSeq (r + 1) : ℝ) + 5) := by
    positivity
  have hnn2 : 0 ≤ (P.cPrimeSeq (r + 1) : ℝ) := by positivity
  have hnn3 : 0 ≤ 3 * (P.cPrimeSeq (r + 1) : ℝ) / (P.lam : ℝ) := by positivity
  linarith

/-- Cross-round height condition for `lem:mainpoly` at step `r + 1 < Q`. -/
theorem mainpoly_height_cond {r : ℕ} (hr : r + 1 < P.Q) {v : Fin n → ℤ} (hv : v ∈ P.sFin) :
    40 * (P.a : ℝ) * euclidNorm v ^ 2 * (P.H : ℝ) <
      ((P.lam : ℝ) * (P.D : ℝ) / (P.cPrimeSeq (r + 1) : ℝ)) * P.t₀ := by
  have hQ_pos : 1 ≤ P.Q - 1 := by have := P.two_le_Q; omega
  have hrQ : r + 1 ≤ P.Q - 1 := by omega
  have ha_pos : (0 : ℝ) < (P.a : ℝ) := Nat.cast_pos.mpr P.one_le_a
  have hlam_pos : (0 : ℝ) < (P.lam : ℝ) := Nat.cast_pos.mpr P.one_le_lam
  have hc'_pos : (0 : ℝ) < (P.cPrimeSeq (r + 1) : ℝ) :=
    Nat.cast_pos.mpr (P.one_le_cPrimeSeq_succ r)
  have ht₀_pos : 0 < P.t₀ := P.t₀_pos
  have hd₀_ge : (1 : ℝ) ≤ (d₀ : ℝ) := Nat.one_le_cast.mpr P.hd₀
  have ht_ge : (1 : ℝ) ≤ (P.t : ℝ) := Nat.one_le_cast.mpr P.one_le_t
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr P.hn)
  have h2na : (2 * (n : ℝ)) ≤ (P.a : ℝ) := by exact_mod_cast P.two_mul_le_a
  have hc_le : (P.cSeq (r + 1) : ℝ) ≤ (P.cSeq (P.Q - 1) : ℝ) :=
    Nat.cast_le.mpr (P.cSeq_mono hrQ)
  have hl_gt : (P.H : ℝ) * (P.t : ℝ) < P.lSeq (P.Q - 1) :=
    (P.Ht_lt_lSeq_succ 0).trans_le (P.lSeq_mono hQ_pos)
  have hc_gt : 10 * (P.a : ℝ) * (P.cPrimeSeq (r + 1) : ℝ) * Real.sqrt n * (P.t : ℝ) /
      ((P.lam : ℝ) * P.t₀) < (P.cSeq (P.Q - 1) : ℝ) :=
    (P.c_succ_gt_mainpoly_term r).trans_le hc_le
  have hD_gt : 8 * (P.a : ℝ) *
      (10 * (P.a : ℝ) * (P.cPrimeSeq (r + 1) : ℝ) * Real.sqrt n * (P.t : ℝ) /
        ((P.lam : ℝ) * P.t₀)) * ((P.H : ℝ) * (P.t : ℝ)) * (d₀ : ℝ) * (P.t : ℝ) < (P.D : ℝ) := by
    have hmul : 8 * (P.a : ℝ) *
        (10 * (P.a : ℝ) * (P.cPrimeSeq (r + 1) : ℝ) * Real.sqrt n * (P.t : ℝ) /
          ((P.lam : ℝ) * P.t₀)) * ((P.H : ℝ) * (P.t : ℝ)) * (d₀ : ℝ) * (P.t : ℝ) ≤
        8 * (P.a : ℝ) * (P.cSeq (P.Q - 1) : ℝ) * P.lSeq (P.Q - 1) * (d₀ : ℝ) * (P.t : ℝ) := by
      gcongr
    exact hmul.trans_lt P.D_gt
  have hnorm_sq : euclidNorm v ^ 2 ≤ (n : ℝ) * (P.t : ℝ) ^ 2 := by
    have hv1 : euclidNorm v ≤ Real.sqrt n * (intVecSupNorm v : ℝ) :=
      euclidNorm_le_sqrt_mul_intVecSupNorm v
    have hv2 : (intVecSupNorm v : ℝ) ≤ (P.t : ℝ) := Nat.cast_le.mpr (P.supNorm_le_t v hv)
    have hle : euclidNorm v ≤ Real.sqrt n * (P.t : ℝ) :=
      hv1.trans (mul_le_mul_of_nonneg_left hv2 (Real.sqrt_nonneg _))
    calc euclidNorm v ^ 2 ≤ (Real.sqrt n * (P.t : ℝ)) ^ 2 :=
          sq_le_sq' (by linarith [euclidNorm_nonneg v]) hle
      _ = (n : ℝ) * (P.t : ℝ) ^ 2 := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have h1 : 40 * (P.a : ℝ) * euclidNorm v ^ 2 * (P.H : ℝ) ≤
      40 * (P.a : ℝ) * ((n : ℝ) * (P.t : ℝ) ^ 2) * (P.H : ℝ) := by gcongr
  have h2 : 40 * (P.a : ℝ) * ((n : ℝ) * (P.t : ℝ) ^ 2) * (P.H : ℝ) ≤
      80 * (P.a : ℝ) * (P.a : ℝ) * Real.sqrt n * (P.t : ℝ) ^ 3 * (P.H : ℝ) * (d₀ : ℝ) := by
    calc 40 * (P.a : ℝ) * ((n : ℝ) * (P.t : ℝ) ^ 2) * (P.H : ℝ)
        = (20 * (2 * (n : ℝ))) * (P.a : ℝ) * 1 * ((P.t : ℝ) ^ 2 * 1) * (P.H : ℝ) * 1 := by ring
      _ ≤ (80 * (P.a : ℝ)) * (P.a : ℝ) * Real.sqrt n * ((P.t : ℝ) ^ 2 * (P.t : ℝ)) *
          (P.H : ℝ) * (d₀ : ℝ) := by gcongr; linarith
      _ = 80 * (P.a : ℝ) * (P.a : ℝ) * Real.sqrt n * (P.t : ℝ) ^ 3 * (P.H : ℝ) * (d₀ : ℝ) := by
          ring
  have h3 : 80 * (P.a : ℝ) * (P.a : ℝ) * Real.sqrt n * (P.t : ℝ) ^ 3 * (P.H : ℝ) * (d₀ : ℝ) <
      ((P.lam : ℝ) * (P.D : ℝ) / (P.cPrimeSeq (r + 1) : ℝ)) * P.t₀ := by
    have hmul := mul_lt_mul_of_pos_right hD_gt
      (div_pos (mul_pos hlam_pos ht₀_pos) hc'_pos)
    have hleft :
        8 * (P.a : ℝ) * (10 * (P.a : ℝ) * (P.cPrimeSeq (r + 1) : ℝ) * Real.sqrt n * (P.t : ℝ) /
          ((P.lam : ℝ) * P.t₀)) * ((P.H : ℝ) * (P.t : ℝ)) * (d₀ : ℝ) * (P.t : ℝ) *
          ((P.lam : ℝ) * P.t₀ / (P.cPrimeSeq (r + 1) : ℝ)) =
        80 * (P.a : ℝ) * (P.a : ℝ) * Real.sqrt n * (P.t : ℝ) ^ 3 * (P.H : ℝ) * (d₀ : ℝ) := by
      field_simp [hlam_pos.ne', ht₀_pos.ne', hc'_pos.ne']; ring
    have hright : (P.D : ℝ) * ((P.lam : ℝ) * P.t₀ / (P.cPrimeSeq (r + 1) : ℝ)) =
        ((P.lam : ℝ) * (P.D : ℝ) / (P.cPrimeSeq (r + 1) : ℝ)) * P.t₀ := by ring
    linarith
  exact (h1.trans h2).trans_lt h3

/-- Cross-round height condition for `exists_disjoint_shifted_packages_one_dir` at step `r < Q`. -/
theorem one_dir_height_cond {r : ℕ} (hr : r < P.Q) {v : Fin n → ℤ} (hv : v ∈ P.sFin) :
    (P.H : ℝ) + 2 * euclidNorm v < (P.D : ℝ) / (P.cSeq r : ℝ) := by
  have hQ_pos : 1 ≤ P.Q - 1 := by have := P.two_le_Q; omega
  have hrQ : r ≤ P.Q - 1 := by omega
  have hc_pos : (0 : ℝ) < (P.cSeq r : ℝ) := Nat.cast_pos.mpr (P.one_le_cSeq r)
  have hc_le : (P.cSeq r : ℝ) ≤ (P.cSeq (P.Q - 1) : ℝ) := Nat.cast_le.mpr (P.cSeq_mono hrQ)
  have hD_div : 8 * (P.a : ℝ) * P.lSeq (P.Q - 1) * (d₀ : ℝ) * (P.t : ℝ) <
      (P.D : ℝ) / (P.cSeq r : ℝ) := by
    have h1 : 8 * (P.a : ℝ) * (P.cSeq r : ℝ) * P.lSeq (P.Q - 1) * (d₀ : ℝ) * (P.t : ℝ) <
        (P.D : ℝ) := by
      refine lt_of_le_of_lt ?_ P.D_gt
      have : 0 ≤ P.lSeq (P.Q - 1) := by linarith [P.one_le_lSeq (P.Q - 1)]
      gcongr
    have h1' : 8 * (P.a : ℝ) * P.lSeq (P.Q - 1) * (d₀ : ℝ) * (P.t : ℝ) * (P.cSeq r : ℝ) <
        (P.D : ℝ) := by linarith
    exact (lt_div_iff₀ hc_pos).mpr h1'
  have hl_ge1 : (1 : ℝ) ≤ P.lSeq (P.Q - 1) := P.one_le_lSeq (P.Q - 1)
  have hl_gtH : (P.H : ℝ) * (P.t : ℝ) < P.lSeq (P.Q - 1) :=
    (P.Ht_lt_lSeq_succ 0).trans_le (P.lSeq_mono hQ_pos)
  have ha_ge : (2 : ℝ) ≤ (P.a : ℝ) := by
    have : 2 ≤ P.a := (by have := P.hn; omega : 2 ≤ 2 * n).trans P.two_mul_le_a
    exact_mod_cast this
  have h2na : (2 * (n : ℝ)) ≤ (P.a : ℝ) := by exact_mod_cast P.two_mul_le_a
  have hd₀_ge : (1 : ℝ) ≤ (d₀ : ℝ) := Nat.one_le_cast.mpr P.hd₀
  have ht_ge : (1 : ℝ) ≤ (P.t : ℝ) := Nat.one_le_cast.mpr P.one_le_t
  have hH_le : (P.H : ℝ) ≤ 4 * (P.a : ℝ) * P.lSeq (P.Q - 1) * (d₀ : ℝ) * (P.t : ℝ) := by
    have hH1 : (P.H : ℝ) ≤ (P.H : ℝ) * (P.t : ℝ) := le_mul_of_one_le_right (Nat.cast_nonneg _) ht_ge
    have hH2 : (P.H : ℝ) ≤ P.lSeq (P.Q - 1) := hH1.trans hl_gtH.le
    calc (P.H : ℝ) = 1 * 1 * (P.H : ℝ) * 1 * 1 := by ring
      _ ≤ 4 * (P.a : ℝ) * P.lSeq (P.Q - 1) * (d₀ : ℝ) * (P.t : ℝ) := by
        gcongr <;> linarith
  have heuc_le : 2 * euclidNorm v ≤ 4 * (P.a : ℝ) * P.lSeq (P.Q - 1) * (d₀ : ℝ) * (P.t : ℝ) := by
    have hv1 : euclidNorm v ≤ Real.sqrt n * (intVecSupNorm v : ℝ) :=
      euclidNorm_le_sqrt_mul_intVecSupNorm v
    have hsqrt_le : Real.sqrt n ≤ (n : ℝ) := by
      have : (Real.sqrt n) ^ 2 ≤ (n : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (Nat.cast_nonneg n)]
        exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
      exact le_of_sq_le_sq this (Nat.cast_nonneg n)
    have hv2 : (intVecSupNorm v : ℝ) ≤ (P.t : ℝ) := Nat.cast_le.mpr (P.supNorm_le_t v hv)
    have hv_nt : euclidNorm v ≤ (n : ℝ) * (P.t : ℝ) :=
      hv1.trans (mul_le_mul hsqrt_le hv2 (Nat.cast_nonneg _) (Nat.cast_nonneg n))
    calc 2 * euclidNorm v ≤ 2 * ((n : ℝ) * (P.t : ℝ)) := by gcongr
      _ = 1 * (2 * (n : ℝ)) * 1 * 1 * (P.t : ℝ) := by ring
      _ ≤ 4 * (P.a : ℝ) * P.lSeq (P.Q - 1) * (d₀ : ℝ) * (P.t : ℝ) := by
        gcongr; norm_num
  have hsum : (P.H : ℝ) + 2 * euclidNorm v ≤
      8 * (P.a : ℝ) * P.lSeq (P.Q - 1) * (d₀ : ℝ) * (P.t : ℝ) := by linarith
  exact hsum.trans_lt hD_div

/-- Absorbing `(D + 1) / D = 1 + 1 / D` into the `+ 2` ceiling inside `bPrimeSeq`. -/
theorem b_ceil_with_D_add_one {r : ℕ} (hr : r + 1 < P.Q) :
    Nat.ceil (8 * (P.a : ℝ) * (P.cPrimeSeq (r + 1) : ℝ) * P.lPrimeSeq (r + 1) *
      (((P.D : ℝ) + 1) / (P.D : ℝ)) * Real.sqrt n * (P.t : ℝ) / (P.lam : ℝ) + 1) ≤
    Nat.ceil (8 * (P.a : ℝ) * (P.cPrimeSeq (r + 1) : ℝ) * P.lPrimeSeq (r + 1) *
      Real.sqrt n * (P.t : ℝ) / (P.lam : ℝ) + 2) := by
  have hrQ : r + 1 ≤ P.Q - 1 := by omega
  have ha_ge : (1 : ℝ) ≤ (P.a : ℝ) := Nat.one_le_cast.mpr P.one_le_a
  have hlam_pos : (0 : ℝ) < (P.lam : ℝ) := Nat.cast_pos.mpr P.one_le_lam
  have hD_pos : (0 : ℝ) < (P.D : ℝ) := Nat.cast_pos.mpr P.one_le_D
  have ht₀_pos : 0 < P.t₀ := P.t₀_pos
  have ht₀_lt : P.t₀ < 1 := P.t₀_lt_one
  have hd₀_ge : (1 : ℝ) ≤ (d₀ : ℝ) := Nat.one_le_cast.mpr P.hd₀
  have ht_ge : (1 : ℝ) ≤ (P.t : ℝ) := Nat.one_le_cast.mpr P.one_le_t
  let X : ℝ := 8 * (P.a : ℝ) * (P.cPrimeSeq (r + 1) : ℝ) * P.lPrimeSeq (r + 1) *
    Real.sqrt n * (P.t : ℝ) / (P.lam : ℝ)
  have hc_lt : (P.cPrimeSeq (r + 1) : ℝ) * Real.sqrt n / (P.lam : ℝ) ≤
      (P.cSeq (P.Q - 1) : ℝ) := by
    have hc_gt := (P.c_succ_gt_mainpoly_term r).trans_le (Nat.cast_le.mpr (P.cSeq_mono hrQ))
    have hscale : (1 : ℝ) ≤ 10 * (P.a : ℝ) * (P.t : ℝ) / P.t₀ := by
      rw [one_le_div ht₀_pos]
      have : P.t₀ ≤ 1 := ht₀_lt.le
      have : (1 : ℝ) ≤ 10 * (P.a : ℝ) * (P.t : ℝ) := by nlinarith
      linarith
    have hnn : 0 ≤ (P.cPrimeSeq (r + 1) : ℝ) * Real.sqrt n / (P.lam : ℝ) := by positivity
    calc (P.cPrimeSeq (r + 1) : ℝ) * Real.sqrt n / (P.lam : ℝ)
        ≤ ((P.cPrimeSeq (r + 1) : ℝ) * Real.sqrt n / (P.lam : ℝ)) *
          (10 * (P.a : ℝ) * (P.t : ℝ) / P.t₀) := le_mul_of_one_le_right hnn hscale
      _ = 10 * (P.a : ℝ) * (P.cPrimeSeq (r + 1) : ℝ) * Real.sqrt n * (P.t : ℝ) /
          ((P.lam : ℝ) * P.t₀) := by ring
      _ ≤ (P.cSeq (P.Q - 1) : ℝ) := hc_gt.le
  have hl_le : P.lPrimeSeq (r + 1) ≤ P.lSeq (P.Q - 1) :=
    (P.lPrimeSeq_le_lSeq r).trans (P.lSeq_mono hrQ)
  have hX_lt_D : X < (P.D : ℝ) := by
    have hX_le : X ≤ 8 * (P.a : ℝ) * (P.cSeq (P.Q - 1) : ℝ) * P.lSeq (P.Q - 1) *
        (d₀ : ℝ) * (P.t : ℝ) := by
      have hlp_nonneg : 0 ≤ P.lPrimeSeq (r + 1) := by
        have := P.one_le_lSeq r; rw [P.lPrimeSeq_succ r]; positivity
      have hl_nonneg : 0 ≤ P.lSeq (P.Q - 1) := by linarith [P.one_le_lSeq (P.Q - 1)]
      calc X = 8 * (P.a : ℝ) * ((P.cPrimeSeq (r + 1) : ℝ) * Real.sqrt n / (P.lam : ℝ)) *
            P.lPrimeSeq (r + 1) * 1 * (P.t : ℝ) := by dsimp only [X]; ring
        _ ≤ 8 * (P.a : ℝ) * (P.cSeq (P.Q - 1) : ℝ) * P.lSeq (P.Q - 1) * (d₀ : ℝ) * (P.t : ℝ) := by
            gcongr
    exact hX_le.trans_lt P.D_gt
  have hX_div : X / (P.D : ℝ) < 1 := (div_lt_one hD_pos).mpr hX_lt_D
  have h_eq : 8 * (P.a : ℝ) * (P.cPrimeSeq (r + 1) : ℝ) * P.lPrimeSeq (r + 1) *
      (((P.D : ℝ) + 1) / (P.D : ℝ)) * Real.sqrt n * (P.t : ℝ) / (P.lam : ℝ) + 1 =
      X + X / (P.D : ℝ) + 1 := by
    dsimp only [X]; field_simp [hD_pos.ne', hlam_pos.ne']
  rw [h_eq]
  exact Nat.ceil_mono (by linarith)

/-- Side-length condition for `exists_disjoint_shifted_packages_one_dir` at step `0`. -/
theorem step0_side_cond :
    3 * ((P.D : ℝ) / (P.cSeq 0 : ℝ)) *
      (2 * ((P.N₀ * P.bSeq 0 + 2 : ℕ) : ℝ) + (2 : ℝ) + 1) ≤ (P.D : ℝ) := by
  have hc_pos : (0 : ℝ) < (P.cSeq 0 : ℝ) := Nat.cast_pos.mpr P.one_le_cSeq_zero
  have hD_nonneg : 0 ≤ (P.D : ℝ) := Nat.cast_nonneg P.D
  have hgt : 3 * (2 * ((P.N₀ * P.bSeq 0 + 2 : ℕ) : ℝ) + (2 : ℝ) + 1) ≤ (P.cSeq 0 : ℝ) := by
    have hc0 : (3 * (2 * P.N₀ * P.bSeq 0 + 7) : ℝ) < (P.cSeq 0 : ℝ) := by
      exact_mod_cast P.cSeq_zero_gt
    push_cast; linarith
  calc 3 * ((P.D : ℝ) / (P.cSeq 0 : ℝ)) *
        (2 * ((P.N₀ * P.bSeq 0 + 2 : ℕ) : ℝ) + (2 : ℝ) + 1)
      = (P.D : ℝ) * (3 * (2 * ((P.N₀ * P.bSeq 0 + 2 : ℕ) : ℝ) + (2 : ℝ) + 1) /
          (P.cSeq 0 : ℝ)) := by ring
    _ ≤ (P.D : ℝ) * 1 := mul_le_mul_of_nonneg_left ((div_le_one hc_pos).mpr hgt) hD_nonneg
    _ = (P.D : ℝ) := mul_one _

/-- Side-length condition for `exists_disjoint_shifted_packages_one_dir` at step `r + 1 < Q`. -/
theorem succ_side_cond {r : ℕ} (_ : r + 1 < P.Q) :
    3 * ((P.D : ℝ) / (P.cSeq (r + 1) : ℝ)) *
      (2 * ((P.N₀ * P.bSeq (r + 1) + 2 : ℕ) : ℝ) +
        (2 ^ (1 + P.N₀ * P.a * P.bPrimeSeq (r + 1)) : ℝ) + 1) ≤ (P.D : ℝ) := by
  have hc_pos : (0 : ℝ) < (P.cSeq (r + 1) : ℝ) := Nat.cast_pos.mpr (P.one_le_cSeq (r + 1))
  have hD_nonneg : 0 ≤ (P.D : ℝ) := Nat.cast_nonneg P.D
  have hpow_le : (2 ^ (1 + P.N₀ * P.a * P.bPrimeSeq (r + 1)) : ℝ) ≤ (P.bSeq (r + 1) : ℝ) := by
    have hnat : 2 ^ (1 + P.N₀ * P.a * P.bPrimeSeq (r + 1)) ≤ P.bSeq (r + 1) := by
      rw [P.bSeq_succ r]; exact Nat.le_add_left _ _
    exact_mod_cast hnat
  have hgt := P.cSeq_succ_gt r
  have hnn1 : 0 ≤ (P.cPrimeSeq (r + 1) : ℝ) := by positivity
  have hnn2 : 0 ≤ 10 * (P.a : ℝ) * (P.cPrimeSeq (r + 1) : ℝ) *
      Real.sqrt n * (P.t : ℝ) / ((P.lam : ℝ) * P.t₀) :=
    div_nonneg (by positivity) (mul_pos (Nat.cast_pos.mpr P.one_le_lam) P.t₀_pos).le
  have hnn3 : 0 ≤ 3 * (P.cPrimeSeq (r + 1) : ℝ) / (P.lam : ℝ) := by positivity
  have hsum : 3 * (2 * ((P.N₀ * P.bSeq (r + 1) + 2 : ℕ) : ℝ) +
      (2 ^ (1 + P.N₀ * P.a * P.bPrimeSeq (r + 1)) : ℝ) + 1) ≤ (P.cSeq (r + 1) : ℝ) := by
    push_cast at hpow_le ⊢; linarith
  calc 3 * ((P.D : ℝ) / (P.cSeq (r + 1) : ℝ)) *
        (2 * ((P.N₀ * P.bSeq (r + 1) + 2 : ℕ) : ℝ) +
          (2 ^ (1 + P.N₀ * P.a * P.bPrimeSeq (r + 1)) : ℝ) + 1)
      = (P.D : ℝ) * (3 * (2 * ((P.N₀ * P.bSeq (r + 1) + 2 : ℕ) : ℝ) +
          (2 ^ (1 + P.N₀ * P.a * P.bPrimeSeq (r + 1)) : ℝ) + 1) / (P.cSeq (r + 1) : ℝ)) := by
          ring
    _ ≤ (P.D : ℝ) * 1 := mul_le_mul_of_nonneg_left ((div_le_one hc_pos).mpr hsum) hD_nonneg
    _ = (P.D : ℝ) := mul_one _

/-- Geometric drift bound `(4/3) (λ D / c'_{r+1}) < D (3 / (200 * 3^r) - 3 / (200 * 3^{r+1}))`. -/
theorem partA_drift_step (r : ℕ) :
    (4 / 3 : ℝ) * ((P.lam : ℝ) * (P.D : ℝ) / (P.cPrimeSeq (r + 1) : ℝ)) <
      (P.D : ℝ) * (3 / (200 * (3 : ℝ) ^ r) - 3 / (200 * (3 : ℝ) ^ (r + 1))) := by
  have hD_pos : (0 : ℝ) < (P.D : ℝ) := Nat.cast_pos.mpr P.one_le_D
  have hlam_pos : (0 : ℝ) < (P.lam : ℝ) := Nat.cast_pos.mpr P.one_le_lam
  have hc'_pos : (0 : ℝ) < (P.cPrimeSeq (r + 1) : ℝ) :=
    Nat.cast_pos.mpr (P.one_le_cPrimeSeq_succ r)
  have hpow_pos : (0 : ℝ) < (3 : ℝ) ^ r := by positivity
  have hnat : 387 * P.lam * 3 ^ r < P.cPrimeSeq (r + 1) := by
    have h1 := P.cSeq_ge_pow_mul r
    have h2 := P.cPrimeSeq_succ_gt r
    calc 387 * P.lam * 3 ^ r = 3 * P.lam * (3 ^ r * 129) := by ring
      _ ≤ 3 * P.lam * P.cSeq r := Nat.mul_le_mul_left _ h1
      _ < P.cPrimeSeq (r + 1) := h2
  have hreal : 387 * (P.lam : ℝ) * (3 : ℝ) ^ r < (P.cPrimeSeq (r + 1) : ℝ) := by
    exact_mod_cast hnat
  have hfrac : (P.lam : ℝ) / (P.cPrimeSeq (r + 1) : ℝ) < 1 / (387 * (3 : ℝ) ^ r) := by
    rw [div_lt_div_iff₀ hc'_pos (by positivity)]
    linarith
  have h_rhs :
      (P.D : ℝ) * (3 / (200 * (3 : ℝ) ^ r) - 3 / (200 * (3 : ℝ) ^ (r + 1))) =
        (P.D : ℝ) / (100 * (3 : ℝ) ^ r) := by
    rw [pow_succ']
    field_simp [hpow_pos.ne']
    ring
  rw [h_rhs]
  calc (4 / 3 : ℝ) * ((P.lam : ℝ) * (P.D : ℝ) / (P.cPrimeSeq (r + 1) : ℝ))
      = ((4 / 3 : ℝ) * (P.D : ℝ)) * ((P.lam : ℝ) / (P.cPrimeSeq (r + 1) : ℝ)) := by ring
    _ < ((4 / 3 : ℝ) * (P.D : ℝ)) * (1 / (387 * (3 : ℝ) ^ r)) :=
        mul_lt_mul_of_pos_left hfrac (by positivity)
    _ = (P.D : ℝ) * (4 / (1161 * (3 : ℝ) ^ r)) := by ring
    _ ≤ (P.D : ℝ) * (1 / (100 * (3 : ℝ) ^ r)) := by
        refine mul_le_mul_of_nonneg_left ?_ hD_pos.le
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
    _ = (P.D : ℝ) / (100 * (3 : ℝ) ^ r) := by ring

/-- Separation threshold `D / c_{r+1} < ((λ D / c'_{r+1}) * t₀) / (10 a ‖v‖_2)`. -/
theorem mainpoly_sep_gt_D_div_cSeq {r : ℕ} (_ : r + 1 < P.Q) {v : Fin n → ℤ}
    (hv : v ∈ P.sFin) :
    (P.D : ℝ) / (P.cSeq (r + 1) : ℝ) <
      ((P.lam : ℝ) * (P.D : ℝ) / (P.cPrimeSeq (r + 1) : ℝ)) * P.t₀ /
        (10 * (P.a : ℝ) * euclidNorm v) := by
  have hD_pos : (0 : ℝ) < (P.D : ℝ) := Nat.cast_pos.mpr P.one_le_D
  have ha_pos : (0 : ℝ) < (P.a : ℝ) := Nat.cast_pos.mpr P.one_le_a
  have hlam_pos : (0 : ℝ) < (P.lam : ℝ) := Nat.cast_pos.mpr P.one_le_lam
  have hc'_pos : (0 : ℝ) < (P.cPrimeSeq (r + 1) : ℝ) :=
    Nat.cast_pos.mpr (P.one_le_cPrimeSeq_succ r)
  have hc_pos : (0 : ℝ) < (P.cSeq (r + 1) : ℝ) := Nat.cast_pos.mpr (P.one_le_cSeq (r + 1))
  have ht₀_pos : 0 < P.t₀ := P.t₀_pos
  have hv_ne : v ≠ 0 := by
    have hvS : v ∈ (P.sFin : Set (Fin n → ℤ)) := Finset.mem_coe.mpr hv
    rw [P.coe_S_fin] at hvS
    exact fun h0 ↦ zero_notMem_symGenSet P.hS₀_zero (h0 ▸ hvS)
  have hnorm_pos : 0 < euclidNorm v :=
    lt_of_le_of_ne (euclidNorm_nonneg v) (Ne.symm (mt euclidNorm_eq_zero_iff.mp hv_ne))
  have hnorm_le : euclidNorm v ≤ Real.sqrt n * (P.t : ℝ) :=
    (euclidNorm_le_sqrt_mul_intVecSupNorm v).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (P.supNorm_le_t v hv)) (Real.sqrt_nonneg _))
  have hc_term : 10 * (P.a : ℝ) * (P.cPrimeSeq (r + 1) : ℝ) * euclidNorm v /
      ((P.lam : ℝ) * P.t₀) < (P.cSeq (r + 1) : ℝ) := by
    have hle : 10 * (P.a : ℝ) * (P.cPrimeSeq (r + 1) : ℝ) * euclidNorm v /
        ((P.lam : ℝ) * P.t₀) ≤
        10 * (P.a : ℝ) * (P.cPrimeSeq (r + 1) : ℝ) * Real.sqrt n * (P.t : ℝ) /
          ((P.lam : ℝ) * P.t₀) := by
      have hmul : 10 * (P.a : ℝ) * (P.cPrimeSeq (r + 1) : ℝ) * euclidNorm v ≤
          10 * (P.a : ℝ) * (P.cPrimeSeq (r + 1) : ℝ) * (Real.sqrt n * (P.t : ℝ)) :=
        mul_le_mul_of_nonneg_left hnorm_le (by positivity)
      calc 10 * (P.a : ℝ) * (P.cPrimeSeq (r + 1) : ℝ) * euclidNorm v / ((P.lam : ℝ) * P.t₀)
          ≤ 10 * (P.a : ℝ) * (P.cPrimeSeq (r + 1) : ℝ) * (Real.sqrt n * (P.t : ℝ)) /
              ((P.lam : ℝ) * P.t₀) :=
            div_le_div_of_nonneg_right hmul (mul_pos hlam_pos ht₀_pos).le
        _ = 10 * (P.a : ℝ) * (P.cPrimeSeq (r + 1) : ℝ) * Real.sqrt n * (P.t : ℝ) /
              ((P.lam : ℝ) * P.t₀) := by ring
    exact hle.trans_lt (P.c_succ_gt_mainpoly_term r)
  have hcross : 10 * (P.a : ℝ) * (P.cPrimeSeq (r + 1) : ℝ) * euclidNorm v <
      (P.cSeq (r + 1) : ℝ) * ((P.lam : ℝ) * P.t₀) :=
    (div_lt_iff₀ (mul_pos hlam_pos ht₀_pos)).mp hc_term
  rw [div_lt_div_iff₀ hc_pos (by positivity)]
  calc (P.D : ℝ) * (10 * (P.a : ℝ) * euclidNorm v)
      = ((P.D : ℝ) * (10 * (P.a : ℝ) * (P.cPrimeSeq (r + 1) : ℝ) * euclidNorm v)) /
          (P.cPrimeSeq (r + 1) : ℝ) := by
        field_simp [hc'_pos.ne']
    _ < ((P.D : ℝ) * ((P.cSeq (r + 1) : ℝ) * ((P.lam : ℝ) * P.t₀))) /
          (P.cPrimeSeq (r + 1) : ℝ) :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hcross hD_pos) hc'_pos
    _ = ((P.lam : ℝ) * (P.D : ℝ) / (P.cPrimeSeq (r + 1) : ℝ)) * P.t₀ * (P.cSeq (r + 1) : ℝ) := by
        field_simp [hc'_pos.ne']

private lemma nine_mul_cSeq_lt_succ (r : ℕ) :
    9 * (P.cSeq r : ℝ) < (P.cSeq (r + 1) : ℝ) := by
  have ha_ge : (1 : ℝ) ≤ (P.a : ℝ) := Nat.one_le_cast.mpr P.one_le_a
  have hlam_pos : (0 : ℝ) < (P.lam : ℝ) := Nat.cast_pos.mpr P.one_le_lam
  have ht_ge : (1 : ℝ) ≤ (P.t : ℝ) := Nat.one_le_cast.mpr P.one_le_t
  have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr P.hn)
  have hlp_ge : (1 : ℝ) ≤ P.lPrimeSeq (r + 1) := by
    have := P.one_le_lSeq r
    rw [P.lPrimeSeq_succ r]
    have : 0 ≤ 2 * (P.lam : ℝ) / (P.cPrimeSeq (r + 1) : ℝ) := by positivity
    linarith
  have hc'_gt : 3 * (P.lam : ℝ) * (P.cSeq r : ℝ) < (P.cPrimeSeq (r + 1) : ℝ) := by
    exact_mod_cast P.cPrimeSeq_succ_gt r
  have harg_gt : 24 * (P.cSeq r : ℝ) <
      8 * (P.a : ℝ) * (P.cPrimeSeq (r + 1) : ℝ) * P.lPrimeSeq (r + 1) *
        Real.sqrt n * (P.t : ℝ) / (P.lam : ℝ) + 2 := by
    have h1 : 8 * (P.a : ℝ) * (3 * (P.lam : ℝ) * (P.cSeq r : ℝ)) * P.lPrimeSeq (r + 1) *
        Real.sqrt n * (P.t : ℝ) <
        8 * (P.a : ℝ) * (P.cPrimeSeq (r + 1) : ℝ) * P.lPrimeSeq (r + 1) *
          Real.sqrt n * (P.t : ℝ) := by gcongr
    have h2 : 24 * (P.cSeq r : ℝ) * (P.lam : ℝ) ≤
        8 * (P.a : ℝ) * (3 * (P.lam : ℝ) * (P.cSeq r : ℝ)) * P.lPrimeSeq (r + 1) *
          Real.sqrt n * (P.t : ℝ) := by
      calc 24 * (P.cSeq r : ℝ) * (P.lam : ℝ)
          = 8 * 1 * (3 * (P.lam : ℝ) * (P.cSeq r : ℝ)) * 1 * 1 * 1 := by ring
        _ ≤ 8 * (P.a : ℝ) * (3 * (P.lam : ℝ) * (P.cSeq r : ℝ)) * P.lPrimeSeq (r + 1) *
              Real.sqrt n * (P.t : ℝ) := by gcongr
    have h3 : 24 * (P.cSeq r : ℝ) <
        8 * (P.a : ℝ) * (P.cPrimeSeq (r + 1) : ℝ) * P.lPrimeSeq (r + 1) *
          Real.sqrt n * (P.t : ℝ) / (P.lam : ℝ) :=
      (lt_div_iff₀ hlam_pos).mpr (by linarith)
    linarith
  have hceil : 24 * P.cSeq r ≤ Nat.ceil
      (8 * (P.a : ℝ) * (P.cPrimeSeq (r + 1) : ℝ) * P.lPrimeSeq (r + 1) *
        Real.sqrt n * (P.t : ℝ) / (P.lam : ℝ) + 2) := by
    have hle : ((24 * P.cSeq r : ℕ) : ℝ) ≤
        (Nat.ceil (8 * (P.a : ℝ) * (P.cPrimeSeq (r + 1) : ℝ) * P.lPrimeSeq (r + 1) *
          Real.sqrt n * (P.t : ℝ) / (P.lam : ℝ) + 2) : ℝ) := by
      push_cast
      exact harg_gt.le.trans (Nat.le_ceil _)
    exact Nat.cast_le.mp hle
  have hb_ge : 24 * P.cSeq r ≤ P.bSeq (r + 1) := by
    have hb1 : 24 * P.cSeq r ≤ P.bPrimeSeq (r + 1) := by
      rw [P.bPrimeSeq_succ r]
      have ha1 := P.one_le_a
      have hb0 := P.one_le_bSeq r
      calc 24 * P.cSeq r = 1 * 1 * (24 * P.cSeq r) := by ring
        _ ≤ P.a * P.bSeq r * Nat.ceil _ := Nat.mul_le_mul (Nat.mul_le_mul ha1 hb0) hceil
        _ ≤ P.a * P.bSeq r * Nat.ceil _ + P.bSeq r := Nat.le_add_right _ _
    rw [P.bSeq_succ r]
    exact hb1.trans (Nat.le_add_right _ _)
  have hN₀ : (9 : ℝ) ≤ (P.N₀ : ℝ) := Nat.cast_le.mpr P.nine_le_N₀
  have hb_geR : 24 * (P.cSeq r : ℝ) ≤ (P.bSeq (r + 1) : ℝ) := by exact_mod_cast hb_ge
  have hgt := P.cSeq_succ_gt r
  have hnn1 : 0 ≤ (P.cPrimeSeq (r + 1) : ℝ) := by positivity
  have hnn2 : 0 ≤ 10 * (P.a : ℝ) * (P.cPrimeSeq (r + 1) : ℝ) *
      Real.sqrt n * (P.t : ℝ) / ((P.lam : ℝ) * P.t₀) :=
    div_nonneg (by positivity) (mul_pos hlam_pos P.t₀_pos).le
  have hnn3 : 0 ≤ 3 * (P.cPrimeSeq (r + 1) : ℝ) / (P.lam : ℝ) := by positivity
  nlinarith

/-- Cross-round separation `D / c_{r+1} < D / c_r - 2 * ((4/3) (λ D / c'_{r+1}))`. -/
theorem partA_inter_sep_gt_D_div_cSeq {r : ℕ} :
    (P.D : ℝ) / (P.cSeq (r + 1) : ℝ) <
      (P.D : ℝ) / (P.cSeq r : ℝ) -
        2 * ((4 / 3 : ℝ) * ((P.lam : ℝ) * (P.D : ℝ) / (P.cPrimeSeq (r + 1) : ℝ))) := by
  have hD_pos : (0 : ℝ) < (P.D : ℝ) := Nat.cast_pos.mpr P.one_le_D
  have hlam_pos : (0 : ℝ) < (P.lam : ℝ) := Nat.cast_pos.mpr P.one_le_lam
  have hc_pos : (0 : ℝ) < (P.cSeq r : ℝ) := Nat.cast_pos.mpr (P.one_le_cSeq r)
  have hc1_pos : (0 : ℝ) < (P.cSeq (r + 1) : ℝ) := Nat.cast_pos.mpr (P.one_le_cSeq (r + 1))
  have hc'_pos : (0 : ℝ) < (P.cPrimeSeq (r + 1) : ℝ) :=
    Nat.cast_pos.mpr (P.one_le_cPrimeSeq_succ r)
  have h1 : (P.D : ℝ) / (P.cSeq (r + 1) : ℝ) < (1 / 9 : ℝ) * ((P.D : ℝ) / (P.cSeq r : ℝ)) := by
    rw [show (1 / 9 : ℝ) * ((P.D : ℝ) / (P.cSeq r : ℝ)) = (P.D : ℝ) / (9 * (P.cSeq r : ℝ)) by ring]
    exact div_lt_div_of_pos_left hD_pos (by positivity) (P.nine_mul_cSeq_lt_succ r)
  have hc'_gt : 3 * (P.lam : ℝ) * (P.cSeq r : ℝ) < (P.cPrimeSeq (r + 1) : ℝ) := by
    exact_mod_cast P.cPrimeSeq_succ_gt r
  have h2 : 2 * ((4 / 3 : ℝ) * ((P.lam : ℝ) * (P.D : ℝ) / (P.cPrimeSeq (r + 1) : ℝ))) <
      (8 / 9 : ℝ) * ((P.D : ℝ) / (P.cSeq r : ℝ)) := by
    have hdiv : (P.lam : ℝ) * (P.D : ℝ) / (P.cPrimeSeq (r + 1) : ℝ) <
        (P.lam : ℝ) * (P.D : ℝ) / (3 * (P.lam : ℝ) * (P.cSeq r : ℝ)) :=
      div_lt_div_of_pos_left (mul_pos hlam_pos hD_pos) (by positivity) hc'_gt
    have heq : 2 * ((4 / 3 : ℝ) * ((P.lam : ℝ) * (P.D : ℝ) / (3 * (P.lam : ℝ) * (P.cSeq r : ℝ)))) =
        (8 / 9 : ℝ) * ((P.D : ℝ) / (P.cSeq r : ℝ)) := by
      field_simp [hlam_pos.ne', hc_pos.ne']; ring
    linarith
  linarith

end ConstructionParams

end ParameterBundle

end Papers.arxiv_2606_15627
