module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhinav Chakraborty, Subha Maity, "The
   Statistical Cost of Adaptation in Multi-Source Transfer Learning", arXiv:2605.09471 (v1),
   https://arxiv.org/abs/2605.09471v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_09471.SimulationBaselines

import Mathlib.Basic.Real.Basic

/-!
# Separation I Ordered-Prefix Simplification of the Equal-Sample Oracle Estimator

Formalizes the ordered-prefix reduction of the equal-sample oracle baseline estimator
Eq. (5.1) under the Separation I collinear bias configuration
(`JMLR-sections/synthetic-experiments.tex`, lines 198–208) under
standard Lean axioms:

1. **Prefix subsets and closed-form prefix objective**: `separationIPrefixSubset`,
   `separationIPrefixObj`, `equalSampleOracleSubsetObj_separationIPrefixSubset_eq`.
2. **Global oracle minimization over `Finset.Icc (m / 2) m`**:
   `equalSampleOracleSubsetObj_separationI_prefix_le`,
   `equalSampleOracleSubsetObj_separationI_eq_min`, `exists_separationI_prefix_argmin`.
3. **Permutation equivariance and unsorted-to-sorted Separation I reduction**:
   `equalSampleOracleSubsetObj_comp_perm`, `equalSampleOracleSubsetObj_eq_comp_perm`,
   `separationI_sorted_perm_reduction`.
4. **Explicit numerical non-vacuity witness**: `separationI_oracle_witness` at `m = 4, d = 1,
   n_dom = 1`.

## Source correspondence

- `JMLR-sections/synthetic-experiments.tex` (`arXiv:2605.09471v1`,
  lines 198–208):
  - Prefix subset `{0, ..., r}` (`\widehat{\theta}_0^{(oracle)}` averaging over `k = 0, ..., k₀`):
    `separationIPrefixSubset`.
  - Prefix MSE formula `(\sum_{j=\lfloor m/2 \rfloor + 1}^k h_{(j)} / (k+1))^2 + d / ((k+1) n)`:
    `separationIPrefixObj` and `equalSampleOracleSubsetObj_separationIPrefixSubset_eq`.
  - Reduction of the `2^m`-subset oracle minimization to `k₀ ∈ [⌊m/2⌋, m]` after ascending order
    sorting on the non-aligned block: `equalSampleOracleSubsetObj_separationI_prefix_le`,
    `equalSampleOracleSubsetObj_separationI_eq_min`, `exists_separationI_prefix_argmin`,
    `equalSampleOracleSubsetObj_comp_perm`, and `separationI_sorted_perm_reduction`.

## Formalization notes

None.
-/

public section

noncomputable section

open Real Set
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2605_09471

section SeparationIPrefix

/-- Prefix subset `{0} ∪ {k.succ | k.val < r}` of `Fin (m + 1)` pooling the target and the first
`r` source domains. -/
def separationIPrefixSubset (m r : ℕ) : Finset (Fin (m + 1)) :=
  embedSourceSubset (Finset.univ.filter fun k : Fin m ↦ k.val < r)

lemma separationIPrefixSubset_def (m r : ℕ) :
    separationIPrefixSubset m r =
      embedSourceSubset (Finset.univ.filter fun k : Fin m ↦ k.val < r) := by rfl

@[simp]
theorem zero_mem_separationIPrefixSubset (m r : ℕ) :
    (0 : Fin (m + 1)) ∈ separationIPrefixSubset m r :=
  zero_mem_embedSourceSubset _

@[simp]
theorem succ_mem_separationIPrefixSubset_iff (m r : ℕ) (k : Fin m) :
    k.succ ∈ separationIPrefixSubset m r ↔ k.val < r := by
  simp [separationIPrefixSubset_def]

/-- Every prefix subset `separationIPrefixSubset m r` contains target index `0` and therefore lies
in `sourceSubsets m`. -/
theorem separationIPrefixSubset_mem_sourceSubsets (m r : ℕ) :
    separationIPrefixSubset m r ∈ sourceSubsets m :=
  embedSourceSubset_mem_sourceSubsets _

@[simp]
theorem separationIPrefixSubset_zero (m : ℕ) :
    separationIPrefixSubset m 0 = {0} := by
  ext x
  cases x using Fin.cases with
  | zero => simp
  | succ k => simp

theorem separationIPrefixSubset_of_le {m r : ℕ} (hr : m ≤ r) :
    separationIPrefixSubset m r = Finset.univ := by
  ext x
  cases x using Fin.cases with
  | zero => simp
  | succ k => simp [lt_of_lt_of_le k.isLt hr]

private lemma card_filter_lt_of_le (m r : ℕ) (hr : r ≤ m) :
    (Finset.univ.filter fun k : Fin m ↦ k.val < r).card = r := by
  refine (Finset.card_bij (fun (i : Fin r) _ ↦ (⟨i.val, lt_of_lt_of_le i.isLt hr⟩ : Fin m))
    (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
    (fun _ _ _ _ hij ↦ Fin.ext (congrArg (Fin.val : Fin m → ℕ) hij))
    (fun k hk ↦ ⟨⟨k.val, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)).symm.trans
    (by simp)

private lemma card_filter_half_le_sep (m : ℕ) :
    (Finset.univ.filter fun k : Fin m ↦ m / 2 ≤ k.val).card = m - m / 2 := by
  have hnot : (Finset.univ.filter fun k : Fin m ↦ m / 2 ≤ k.val) =
      Finset.univ.filter fun k : Fin m ↦ ¬ (k.val < m / 2) := by
    ext k; simp [not_lt]
  have hsum : (Finset.univ.filter fun k : Fin m ↦ k.val < m / 2).card +
      (Finset.univ.filter fun k : Fin m ↦ ¬ (k.val < m / 2)).card = m := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := Finset.univ)
        (p := fun k : Fin m ↦ k.val < m / 2)
  rw [card_filter_lt_of_le m (m / 2) (Nat.div_le_self m 2)] at hsum
  rw [hnot]
  omega

private lemma card_filter_half_lt_of_le {m r : ℕ} (hmr : m / 2 ≤ r) (hr : r ≤ m) :
    (Finset.univ.filter fun k : Fin m ↦ m / 2 ≤ k.val ∧ k.val < r).card = r - m / 2 := by
  refine (Finset.card_bij
    (fun (i : Fin (r - m / 2)) _ ↦
      (⟨m / 2 + i.val, lt_of_lt_of_le (by have := i.isLt; omega) hr⟩ : Fin m))
    (fun i _ ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by dsimp; omega, by have := i.isLt; dsimp; omega⟩)
    (fun a b _ _ hab ↦ Fin.ext (by
      have hv := congrArg (Fin.val : Fin m → ℕ) hab
      dsimp at hv
      omega))
    (fun k hk ↦ by
      have hkf := (Finset.mem_filter.mp hk).2
      exact ⟨⟨k.val - m / 2, by omega⟩, Finset.mem_univ _,
        Fin.ext (by dsimp; omega)⟩)).symm.trans (by simp)

/-- Cardinality of `separationIPrefixSubset m r` equals `r + 1` whenever `r ≤ m`. -/
theorem card_separationIPrefixSubset {m r : ℕ} (hr : r ≤ m) :
    (separationIPrefixSubset m r).card = r + 1 := by
  rw [separationIPrefixSubset_def, card_embedSourceSubset, card_filter_lt_of_le m r hr]

/-- Closed-form Separation I prefix MSE objective
`((∑ k ∈ [⌊m/2⌋, r), h k) / (r + 1)) ^ 2 + d / (n_dom * (r + 1))`. -/
def separationIPrefixObj (d m n_dom : ℕ) (h : Fin m → ℝ) (r : ℕ) : ℝ :=
  ((∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ m / 2 ≤ k.val ∧ k.val < r), h k) /
      ((r : ℝ) + 1)) ^ 2 +
    (d : ℝ) / ((n_dom : ℝ) * ((r : ℝ) + 1))

lemma separationIPrefixObj_def (d m n_dom : ℕ) (h : Fin m → ℝ) (r : ℕ) :
    separationIPrefixObj d m n_dom h r =
      ((∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ m / 2 ≤ k.val ∧ k.val < r), h k) /
          ((r : ℝ) + 1)) ^ 2 +
        (d : ℝ) / ((n_dom : ℝ) * ((r : ℝ) + 1)) := by rfl

/-- `separationIPrefixObj` is always nonnegative. -/
theorem separationIPrefixObj_nonneg (d m n_dom : ℕ) (h : Fin m → ℝ) (r : ℕ) :
    0 ≤ separationIPrefixObj d m n_dom h r := by
  rw [separationIPrefixObj_def]
  positivity

private lemma sum_diff_separationIPrefixSubset {d m : ℕ} (r : ℕ)
    {θStar : Fin (m + 1) → EuclideanSpace ℝ (Fin d)}
    {h : Fin m → ℝ} {u : EuclideanSpace ℝ (Fin d)}
    (hG₁ : ∀ k : Fin m, k.val < m / 2 → θStar k.succ = θStar 0)
    (hG₂ : ∀ k : Fin m, m / 2 ≤ k.val → θStar k.succ - θStar 0 = h k • u) :
    ∑ k ∈ separationIPrefixSubset m r, (θStar k - θStar 0) =
      (∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ m / 2 ≤ k.val ∧ k.val < r), h k) • u := by
  let P : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦ m / 2 ≤ k.val ∧ k.val < r
  let Pimg : Finset (Fin (m + 1)) := P.image Fin.succ
  have hPimg_sub : Pimg ⊆ separationIPrefixSubset m r := fun x hx ↦ by
    obtain ⟨j, hjP, rfl⟩ := Finset.mem_image.mp hx
    exact (succ_mem_separationIPrefixSubset_iff m r j).mpr (Finset.mem_filter.mp hjP).2.2
  have hzero_rest : ∑ k ∈ separationIPrefixSubset m r, (θStar k - θStar 0) =
      ∑ k ∈ Pimg, (θStar k - θStar 0) := by
    refine (Finset.sum_subset hPimg_sub fun k hk hkP ↦ ?_).symm
    cases k using Fin.cases with
    | zero => exact sub_self _
    | succ j =>
      have hjr : j.val < r := (succ_mem_separationIPrefixSubset_iff m r j).mp hk
      have hj_not : j ∉ P := fun hjP ↦ hkP (Finset.mem_image_of_mem Fin.succ hjP)
      have hj_lt : j.val < m / 2 := by
        by_contra hge
        exact hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hge, hjr⟩)
      rw [hG₁ j hj_lt, sub_self]
  rw [hzero_rest, Finset.sum_image (fun a _ b _ hab ↦ Fin.succ_injective m hab)]
  have hcongr : ∑ j ∈ P, (θStar j.succ - θStar 0) = ∑ j ∈ P, h j • u :=
    Finset.sum_congr rfl fun j hjP ↦ hG₂ j (Finset.mem_filter.mp hjP).2.1
  rw [hcongr, ← Finset.sum_smul]

/-- Under the Separation I collinear configuration, evaluating `equalSampleOracleSubsetObj` at
any prefix subset `separationIPrefixSubset m r` (`r ≤ m`) yields the closed form
`separationIPrefixObj d m n_dom h r`. -/
theorem equalSampleOracleSubsetObj_separationIPrefixSubset_eq {d m : ℕ} (n_dom : ℕ)
    {θStar : Fin (m + 1) → EuclideanSpace ℝ (Fin d)} {h : Fin m → ℝ}
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1)
    (hG₁ : ∀ k : Fin m, k.val < m / 2 → θStar k.succ = θStar 0)
    (hG₂ : ∀ k : Fin m, m / 2 ≤ k.val → θStar k.succ - θStar 0 = h k • u)
    {r : ℕ} (hr : r ≤ m) :
    equalSampleOracleSubsetObj n_dom θStar (separationIPrefixSubset m r) =
      separationIPrefixObj d m n_dom h r := by
  have hsum := sum_diff_separationIPrefixSubset r hG₁ hG₂
  have hcard : ((separationIPrefixSubset m r).card : ℝ) = (r : ℝ) + 1 := by
    rw [card_separationIPrefixSubset hr, Nat.cast_add, Nat.cast_one]
  rw [equalSampleOracleSubsetObj_def, separationIPrefixObj_def, hcard, hsum, norm_smul, hu,
    mul_one, Real.norm_eq_abs, sq_abs, inv_pow, div_pow]
  ring

private lemma sum_filter_lt_le_of_monotone {m : ℕ} {h : Fin m → ℝ}
    (hh_mono : ∀ i j : Fin m, m / 2 ≤ i.val → i ≤ j → h i ≤ h j)
    {T : Finset (Fin m)} (hT : ∀ k ∈ T, m / 2 ≤ k.val) :
    let r : ℕ := m / 2 + T.card
    ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ m / 2 ≤ k.val ∧ k.val < r), h k ≤
      ∑ k ∈ T, h k := by
  intro r
  let P : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦ m / 2 ≤ k.val ∧ k.val < r
  have hT_sub : T ⊆ Finset.univ.filter fun k : Fin m ↦ m / 2 ≤ k.val :=
    fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT k hk⟩
  have hT_card_le : T.card ≤ m - m / 2 :=
    (Finset.card_le_card hT_sub).trans_eq (card_filter_half_le_sep m)
  have hr_le : r ≤ m := by dsimp only [r]; omega
  have hP_card : P.card = T.card := by
    rw [card_filter_half_lt_of_le (by dsimp only [r]; omega) hr_le]
    dsimp only [r]; omega
  have hsdiff_card : (P \ T).card = (T \ P).card := by
    have h1 := Finset.card_sdiff_add_card_inter P T
    have h2 := Finset.card_sdiff_add_card_inter T P
    rw [Finset.inter_comm] at h2
    omega
  have hPT : ∑ k ∈ P, h k = ∑ k ∈ P \ T, h k + ∑ k ∈ P ∩ T, h k := by
    have hs : P \ (P ∩ T) = P \ T := by ext x; simp
    rw [← hs, Finset.sum_sdiff (Finset.inter_subset_left : P ∩ T ⊆ P)]
  have hTP : ∑ k ∈ T, h k = ∑ k ∈ T \ P, h k + ∑ k ∈ P ∩ T, h k := by
    have hs : T \ (P ∩ T) = T \ P := by ext x; simp
    rw [← hs, Finset.sum_sdiff (Finset.inter_subset_right : P ∩ T ⊆ T)]
  suffices hdiff : ∑ k ∈ P \ T, h k ≤ ∑ k ∈ T \ P, h k by linarith
  rcases (P \ T).eq_empty_or_nonempty with hEmp | hNe
  · have hTP_emp : T \ P = ∅ := by
      rw [← Finset.card_eq_zero, ← hsdiff_card, hEmp, Finset.card_empty]
    rw [hEmp, hTP_emp, Finset.sum_empty]
  · obtain ⟨a₀, ha₀_mem, ha₀_max⟩ := Finset.exists_max_image (P \ T) h hNe
    have hle_a₀ : ∑ k ∈ P \ T, h k ≤ ((P \ T).card : ℝ) * h a₀ := by
      refine (Finset.sum_le_sum fun k hk ↦ ha₀_max k hk).trans_eq ?_
      simp [nsmul_eq_mul]
    have ha₀_le : ((T \ P).card : ℝ) * h a₀ ≤ ∑ k ∈ T \ P, h k := by
      have ha₀_P : a₀ ∈ P := (Finset.mem_sdiff.mp ha₀_mem).1
      have ha₀_info := (Finset.mem_filter.mp ha₀_P).2
      have hterm : ∀ k ∈ T \ P, h a₀ ≤ h k := fun k hk ↦ by
        have hkT : k ∈ T := (Finset.mem_sdiff.mp hk).1
        have hk_notP : k ∉ P := (Finset.mem_sdiff.mp hk).2
        have hk_ge : m / 2 ≤ k.val := hT k hkT
        have hk_ge_r : r ≤ k.val := by
          by_contra hlt
          exact hk_notP (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_ge, not_le.mp hlt⟩)
        exact hh_mono a₀ k ha₀_info.1 (Fin.le_def.mpr (lt_of_lt_of_le ha₀_info.2 hk_ge_r).le)
      exact (Finset.sum_le_sum hterm).trans_eq' (by simp [nsmul_eq_mul])
    rw [hsdiff_card] at hle_a₀
    exact hle_a₀.trans ha₀_le

/-- Under sorted collinear second-cluster bias, every subset `S ∈ sourceSubsets m` is dominated in
`equalSampleOracleSubsetObj` by a prefix subset `separationIPrefixSubset m r` with
`m / 2 ≤ r ≤ m`. -/
theorem equalSampleOracleSubsetObj_separationI_prefix_le {d m : ℕ} (n_dom : ℕ)
    {θStar : Fin (m + 1) → EuclideanSpace ℝ (Fin d)} {h : Fin m → ℝ}
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1)
    (hG₁ : ∀ k : Fin m, k.val < m / 2 → θStar k.succ = θStar 0)
    (hG₂ : ∀ k : Fin m, m / 2 ≤ k.val → θStar k.succ - θStar 0 = h k • u)
    (hh_nn : ∀ k : Fin m, m / 2 ≤ k.val → 0 ≤ h k)
    (hh_mono : ∀ i j : Fin m, m / 2 ≤ i.val → i ≤ j → h i ≤ h j)
    {S : Finset (Fin (m + 1))} (hS : S ∈ sourceSubsets m) :
    ∃ r : ℕ, m / 2 ≤ r ∧ r ≤ m ∧
      equalSampleOracleSubsetObj n_dom θStar (separationIPrefixSubset m r) ≤
        equalSampleOracleSubsetObj n_dom θStar S := by
  let G₁ : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦ k.val < m / 2
  let T : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦ m / 2 ≤ k.val ∧ k.succ ∈ S
  have hT_ge : ∀ k ∈ T, m / 2 ≤ k.val := fun k hk ↦ (Finset.mem_filter.mp hk).2.1
  have hT_sub : T ⊆ Finset.univ.filter fun k : Fin m ↦ m / 2 ≤ k.val :=
    fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT_ge k hk⟩
  have hT_card_le : T.card ≤ m - m / 2 :=
    (Finset.card_le_card hT_sub).trans_eq (card_filter_half_le_sep m)
  let r : ℕ := m / 2 + T.card
  have hmr : m / 2 ≤ r := Nat.le_add_right _ _
  have hrm : r ≤ m := by dsimp only [r]; omega
  have haligned := equalSampleOracleSubsetObj_twoCluster_all_aligned n_dom G₁
    (fun k hk ↦ hG₁ k (Finset.mem_filter.mp hk).2) hS
  have hunion : S ∪ embedSourceSubset G₁ = embedSourceSubset (G₁ ∪ T) := by
    ext x
    cases x using Fin.cases with
    | zero => simp [(mem_sourceSubsets_iff m S).mp hS]
    | succ k =>
      simp only [Finset.mem_union, succ_mem_embedSourceSubset_iff, Finset.mem_filter,
        Finset.mem_univ, true_and, G₁, T]
      constructor
      · rintro (hkS | hlt)
        · by_cases hlt' : k.val < m / 2
          · exact Or.inl hlt'
          · exact Or.inr ⟨not_lt.mp hlt', hkS⟩
        · exact Or.inl hlt
      · rintro (hlt | ⟨_, hkS⟩)
        · exact Or.inr hlt
        · exact Or.inl hkS
  have hdisj : Disjoint G₁ T :=
    Finset.disjoint_left.mpr fun k hkG hkT ↦
      not_le_of_gt (Finset.mem_filter.mp hkG).2 (hT_ge k hkT)
  have hcard_G₁T : (embedSourceSubset (G₁ ∪ T)).card = r + 1 := by
    rw [card_embedSourceSubset, Finset.card_union_of_disjoint hdisj,
      card_filter_lt_of_le m (m / 2) (Nat.div_le_self m 2)]
  have hsum_G₁T : ∑ k ∈ embedSourceSubset (G₁ ∪ T), (θStar k - θStar 0) =
      (∑ k ∈ T, h k) • u := by
    let Timg : Finset (Fin (m + 1)) := T.image Fin.succ
    have hTimg_sub : Timg ⊆ embedSourceSubset (G₁ ∪ T) := fun x hx ↦ by
      obtain ⟨j, hjT, rfl⟩ := Finset.mem_image.mp hx
      exact (succ_mem_embedSourceSubset_iff (G₁ ∪ T) j).mpr (Finset.mem_union_right G₁ hjT)
    have hzero_rest : ∑ k ∈ embedSourceSubset (G₁ ∪ T), (θStar k - θStar 0) =
        ∑ k ∈ Timg, (θStar k - θStar 0) := by
      refine (Finset.sum_subset hTimg_sub fun k hk hkT ↦ ?_).symm
      cases k using Fin.cases with
      | zero => exact sub_self _
      | succ j =>
        have hjU : j ∈ G₁ ∪ T := (succ_mem_embedSourceSubset_iff (G₁ ∪ T) j).mp hk
        have hjT : j ∉ T := fun hmem ↦ hkT (Finset.mem_image_of_mem Fin.succ hmem)
        have hjG : j ∈ G₁ := (Finset.mem_union.mp hjU).resolve_right hjT
        rw [hG₁ j (Finset.mem_filter.mp hjG).2, sub_self]
    rw [hzero_rest, Finset.sum_image (fun a _ b _ hab ↦ Fin.succ_injective m hab)]
    have hcongr : ∑ j ∈ T, (θStar j.succ - θStar 0) = ∑ j ∈ T, h j • u :=
      Finset.sum_congr rfl fun j hjT ↦ hG₂ j (hT_ge j hjT)
    rw [hcongr, ← Finset.sum_smul]
  have hobj_G₁T : equalSampleOracleSubsetObj n_dom θStar (embedSourceSubset (G₁ ∪ T)) =
      ((∑ k ∈ T, h k) / ((r : ℝ) + 1)) ^ 2 + (d : ℝ) / ((n_dom : ℝ) * ((r : ℝ) + 1)) := by
    rw [equalSampleOracleSubsetObj_def, hcard_G₁T, Nat.cast_add, Nat.cast_one, hsum_G₁T, norm_smul,
      hu, mul_one, Real.norm_eq_abs, sq_abs, inv_pow, div_pow]
    ring
  have hsum_le : ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ m / 2 ≤ k.val ∧ k.val < r), h k ≤
      ∑ k ∈ T, h k :=
    sum_filter_lt_le_of_monotone hh_mono hT_ge
  have hsum_nn :
      0 ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ m / 2 ≤ k.val ∧ k.val < r), h k :=
    Finset.sum_nonneg fun k hk ↦ hh_nn k (Finset.mem_filter.mp hk).2.1
  have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hsq_le : ((∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ m / 2 ≤ k.val ∧ k.val < r), h k) /
        ((r : ℝ) + 1)) ^ 2 ≤
      ((∑ k ∈ T, h k) / ((r : ℝ) + 1)) ^ 2 :=
    pow_le_pow_left₀ (div_nonneg hsum_nn hr1_pos.le)
      (div_le_div_of_nonneg_right hsum_le hr1_pos.le) 2
  refine ⟨r, hmr, hrm, ?_⟩
  rw [equalSampleOracleSubsetObj_separationIPrefixSubset_eq n_dom hu hG₁ hG₂ hrm,
    separationIPrefixObj_def]
  have hle_G₁T : equalSampleOracleSubsetObj n_dom θStar (embedSourceSubset (G₁ ∪ T)) ≤
      equalSampleOracleSubsetObj n_dom θStar S := by
    rw [← hunion]; exact haligned
  linarith [hobj_G₁T, hle_G₁T]

/-- Under sorted collinear second-cluster bias, the global oracle minimum over all `2 ^ m` subsets
in `sourceSubsets m` equals the minimum of `separationIPrefixObj d m n_dom h` over
`r ∈ Finset.Icc (m / 2) m` (`synthetic-experiments.tex:205`). -/
theorem equalSampleOracleSubsetObj_separationI_eq_min {d m : ℕ} (n_dom : ℕ)
    {θStar : Fin (m + 1) → EuclideanSpace ℝ (Fin d)} {h : Fin m → ℝ}
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1)
    (hG₁ : ∀ k : Fin m, k.val < m / 2 → θStar k.succ = θStar 0)
    (hG₂ : ∀ k : Fin m, m / 2 ≤ k.val → θStar k.succ - θStar 0 = h k • u)
    (hh_nn : ∀ k : Fin m, m / 2 ≤ k.val → 0 ≤ h k)
    (hh_mono : ∀ i j : Fin m, m / 2 ≤ i.val → i ≤ j → h i ≤ h j) :
    equalSampleOracleSubsetObj n_dom θStar (equalSampleOracleSubset n_dom θStar) =
      (Finset.Icc (m / 2) m).inf'
        ⟨m / 2, Finset.mem_Icc.mpr ⟨le_rfl, Nat.div_le_self m 2⟩⟩
        (separationIPrefixObj d m n_dom h) := by
  have hne : (Finset.Icc (m / 2) m).Nonempty :=
    ⟨m / 2, Finset.mem_Icc.mpr ⟨le_rfl, Nat.div_le_self m 2⟩⟩
  apply le_antisymm
  · refine (Finset.le_inf'_iff hne _).mpr fun r hr ↦ ?_
    have hr_le : r ≤ m := (Finset.mem_Icc.mp hr).2
    have hmin := equalSampleOracleSubset_isMin n_dom θStar
      (separationIPrefixSubset_mem_sourceSubsets m r)
    rwa [equalSampleOracleSubsetObj_separationIPrefixSubset_eq n_dom hu hG₁ hG₂ hr_le] at hmin
  · obtain ⟨r, hmr, hrm, hle⟩ := equalSampleOracleSubsetObj_separationI_prefix_le n_dom hu hG₁ hG₂
      hh_nn hh_mono (equalSampleOracleSubset_mem_sourceSubsets n_dom θStar)
    rw [equalSampleOracleSubsetObj_separationIPrefixSubset_eq n_dom hu hG₁ hG₂ hrm] at hle
    exact (Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨hmr, hrm⟩)).trans hle

/-- Existence of an explicit prefix cutoff `r₀ ∈ Finset.Icc (m / 2) m` achieving the global
`equalSampleOracleSubset` objective value (`synthetic-experiments.tex:205`). -/
theorem exists_separationI_prefix_argmin {d m : ℕ} (n_dom : ℕ)
    {θStar : Fin (m + 1) → EuclideanSpace ℝ (Fin d)} {h : Fin m → ℝ}
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1)
    (hG₁ : ∀ k : Fin m, k.val < m / 2 → θStar k.succ = θStar 0)
    (hG₂ : ∀ k : Fin m, m / 2 ≤ k.val → θStar k.succ - θStar 0 = h k • u)
    (hh_nn : ∀ k : Fin m, m / 2 ≤ k.val → 0 ≤ h k)
    (hh_mono : ∀ i j : Fin m, m / 2 ≤ i.val → i ≤ j → h i ≤ h j) :
    ∃ r₀ ∈ Finset.Icc (m / 2) m,
      equalSampleOracleSubsetObj n_dom θStar (separationIPrefixSubset m r₀) =
        equalSampleOracleSubsetObj n_dom θStar (equalSampleOracleSubset n_dom θStar) ∧
      separationIPrefixObj d m n_dom h r₀ =
        equalSampleOracleSubsetObj n_dom θStar (equalSampleOracleSubset n_dom θStar) := by
  have hne : (Finset.Icc (m / 2) m).Nonempty :=
    ⟨m / 2, Finset.mem_Icc.mpr ⟨le_rfl, Nat.div_le_self m 2⟩⟩
  obtain ⟨r₀, hr₀_mem, hr₀_eq⟩ := Finset.exists_mem_eq_inf' hne (separationIPrefixObj d m n_dom h)
  have hmin_eq := equalSampleOracleSubsetObj_separationI_eq_min n_dom hu hG₁ hG₂ hh_nn hh_mono
  have hr₀_le : r₀ ≤ m := (Finset.mem_Icc.mp hr₀_mem).2
  refine ⟨r₀, hr₀_mem, ?_, hr₀_eq.symm.trans hmin_eq.symm⟩
  rw [equalSampleOracleSubsetObj_separationIPrefixSubset_eq n_dom hu hG₁ hG₂ hr₀_le,
    ← hr₀_eq, ← hmin_eq]

private def liftSourcePerm {m : ℕ} (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun := Fin.cases 0 (fun k : Fin m ↦ (σ k).succ)
  invFun := Fin.cases 0 (fun k : Fin m ↦ (σ.symm k).succ)
  left_inv x := by
    cases x using Fin.cases with
    | zero => simp
    | succ k => simp
  right_inv x := by
    cases x using Fin.cases with
    | zero => simp
    | succ k => simp

private lemma liftSourcePerm_zero {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    liftSourcePerm σ 0 = 0 := by rfl

private lemma liftSourcePerm_succ {m : ℕ} (σ : Equiv.Perm (Fin m)) (k : Fin m) :
    liftSourcePerm σ k.succ = (σ k).succ := by rfl

/-- Permutation equivariance of `equalSampleOracleSubsetObj` under relabeling source indices via
`σ : Equiv.Perm (Fin m)`. -/
theorem equalSampleOracleSubsetObj_comp_perm {d m : ℕ} (n_dom : ℕ)
    (θStar : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (σ : Equiv.Perm (Fin m))
    (S : Finset (Fin (m + 1))) :
    equalSampleOracleSubsetObj n_dom (Fin.cases (θStar 0) (fun k : Fin m ↦ θStar (σ k).succ)) S =
      equalSampleOracleSubsetObj n_dom θStar
        (S.image (Fin.cases (0 : Fin (m + 1)) (fun k : Fin m ↦ (σ k).succ))) := by
  let perm : Equiv.Perm (Fin (m + 1)) := liftSourcePerm σ
  have hθ : ∀ x : Fin (m + 1),
      Fin.cases (θStar 0) (fun k : Fin m ↦ θStar (σ k).succ) x = θStar (perm x) := by
    intro x
    cases x using Fin.cases with
    | zero => rfl
    | succ k => rfl
  have himg : S.image (Fin.cases (0 : Fin (m + 1)) (fun k : Fin m ↦ (σ k).succ)) =
      S.image perm := by
    congr 1
  have hcard : (S.image perm).card = S.card := Finset.card_image_of_injective S perm.injective
  have hsum : ∑ k ∈ S.image perm, (θStar k - θStar 0) =
      ∑ k ∈ S, (θStar (perm k) - θStar (perm 0)) := by
    rw [Finset.sum_image (fun a _ b _ hab ↦ perm.injective hab), liftSourcePerm_zero]
  have hsum' : ∑ k ∈ S,
      (Fin.cases (θStar 0) (fun j : Fin m ↦ θStar (σ j).succ) k -
        Fin.cases (θStar 0) (fun j : Fin m ↦ θStar (σ j).succ) 0) =
      ∑ k ∈ S.image perm, (θStar k - θStar 0) := by
    rw [hsum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hθ k, hθ 0]
  rw [equalSampleOracleSubsetObj_def, equalSampleOracleSubsetObj_def, himg, hcard, hsum']

/-- Global oracle objective value is invariant under any permutation `σ : Equiv.Perm (Fin m)` of
the source domains. -/
theorem equalSampleOracleSubsetObj_eq_comp_perm {d m : ℕ} (n_dom : ℕ)
    (θStar : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (σ : Equiv.Perm (Fin m)) :
    let θPerm : Fin (m + 1) → EuclideanSpace ℝ (Fin d) :=
      Fin.cases (θStar 0) (fun k : Fin m ↦ θStar (σ k).succ)
    equalSampleOracleSubsetObj n_dom θPerm (equalSampleOracleSubset n_dom θPerm) =
      equalSampleOracleSubsetObj n_dom θStar (equalSampleOracleSubset n_dom θStar) := by
  intro θPerm
  let perm : Equiv.Perm (Fin (m + 1)) := liftSourcePerm σ
  have hS_mem : (equalSampleOracleSubset n_dom θPerm).image perm ∈ sourceSubsets m := by
    rw [mem_sourceSubsets_iff, Finset.mem_image]
    exact ⟨0, zero_mem_equalSampleOracleSubset n_dom θPerm, liftSourcePerm_zero σ⟩
  have hS_pre_mem : (equalSampleOracleSubset n_dom θStar).image perm.symm ∈ sourceSubsets m := by
    rw [mem_sourceSubsets_iff, Finset.mem_image]
    refine ⟨0, zero_mem_equalSampleOracleSubset n_dom θStar, ?_⟩
    exact perm.symm_apply_eq.mpr (liftSourcePerm_zero σ).symm
  have hcomp :
      (perm : Fin (m + 1) → Fin (m + 1)) = Fin.cases 0 (fun k : Fin m ↦ (σ k).succ) := rfl
  have h1 : equalSampleOracleSubsetObj n_dom θStar (equalSampleOracleSubset n_dom θStar) ≤
      equalSampleOracleSubsetObj n_dom θPerm (equalSampleOracleSubset n_dom θPerm) := by
    have hmin := equalSampleOracleSubset_isMin n_dom θStar hS_mem
    rw [hcomp] at hmin
    exact hmin.trans_eq (equalSampleOracleSubsetObj_comp_perm n_dom θStar σ _).symm
  have h2 : equalSampleOracleSubsetObj n_dom θPerm (equalSampleOracleSubset n_dom θPerm) ≤
      equalSampleOracleSubsetObj n_dom θStar (equalSampleOracleSubset n_dom θStar) := by
    have hmin := equalSampleOracleSubset_isMin n_dom θPerm hS_pre_mem
    have himg : ((equalSampleOracleSubset n_dom θStar).image perm.symm).image
        (Fin.cases (0 : Fin (m + 1)) (fun k : Fin m ↦ (σ k).succ)) =
        equalSampleOracleSubset n_dom θStar := by
      rw [← hcomp, Finset.image_image]
      ext x
      simp [perm]
    exact hmin.trans_eq
      ((equalSampleOracleSubsetObj_comp_perm n_dom θStar σ _).trans (congrArg _ himg))
  exact le_antisymm h2 h1

private def sortOrderBy {m : ℕ} (h : Fin m → ℝ) (a b : Fin m) : Prop :=
  h a < h b ∨ (h a = h b ∧ a ≤ b)

private instance instDecidableRelSortOrderBy {m : ℕ} (h : Fin m → ℝ) :
    DecidableRel (sortOrderBy h) :=
  fun a b ↦ inferInstanceAs (Decidable (h a < h b ∨ (h a = h b ∧ a ≤ b)))

private lemma isTrans_sortOrderBy {m : ℕ} (h : Fin m → ℝ) : IsTrans (Fin m) (sortOrderBy h) :=
  ⟨fun a b c hab hbc ↦ by
    rcases hab with h1 | ⟨e1, l1⟩ <;> rcases hbc with h2 | ⟨e2, l2⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1.symm ▸ h2)
    · exact Or.inr ⟨e1.trans e2, l1.trans l2⟩⟩

private lemma isAntisymm_sortOrderBy {m : ℕ} (h : Fin m → ℝ) :
    Std.Antisymm (sortOrderBy h) :=
  ⟨fun a b hab hba ↦ by
    rcases hab with h1 | ⟨_, l1⟩ <;> rcases hba with h2 | ⟨_, l2⟩
    · exact absurd (h1.trans h2) (lt_irrefl _)
    · linarith
    · linarith
    · exact le_antisymm l1 l2⟩

private lemma isTotal_sortOrderBy {m : ℕ} (h : Fin m → ℝ) : Std.Total (sortOrderBy h) :=
  ⟨fun a b ↦ by
    rcases lt_trichotomy (h a) (h b) with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · rcases le_total a b with hab | hba
      · exact Or.inl (Or.inr ⟨heq, hab⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, hba⟩)
    · exact Or.inr (Or.inl hgt)⟩

/-- Unsorted-to-sorted Separation I reduction (`synthetic-experiments.tex:203-206`): for any
target-aligned cluster `G₁` of cardinality `m / 2` and arbitrary nonnegative collinear offsets
`θStar k.succ - θStar 0 = h k • u` (`‖u‖ = 1`) on `G₁ᶜ`, there exists a sorting permutation
`σ : Equiv.Perm (Fin m)` mapping `{k | k.val < m / 2}` onto `G₁` and sorting `h ∘ σ` in
ascending order on `{k | m / 2 ≤ k.val}`, reducing the global `2 ^ m`-subset oracle objective to
the `m - m / 2 + 1` prefix objective values on `Finset.Icc (m / 2) m`. -/
theorem separationI_sorted_perm_reduction {d m : ℕ} (n_dom : ℕ)
    (G₁ : Finset (Fin m)) (hG₁_card : G₁.card = m / 2)
    {θStar : Fin (m + 1) → EuclideanSpace ℝ (Fin d)} {h : Fin m → ℝ}
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1)
    (hG₁ : ∀ k ∈ G₁, θStar k.succ = θStar 0)
    (hG₂ : ∀ k ∉ G₁, θStar k.succ - θStar 0 = h k • u)
    (hh_nn : ∀ k ∉ G₁, 0 ≤ h k) :
    ∃ σ : Equiv.Perm (Fin m),
      (∀ k : Fin m, k.val < m / 2 → σ k ∈ G₁) ∧
      (∀ k : Fin m, m / 2 ≤ k.val → σ k ∉ G₁) ∧
      (∀ i j : Fin m, m / 2 ≤ i.val → i ≤ j → h (σ i) ≤ h (σ j)) ∧
      equalSampleOracleSubsetObj n_dom θStar (equalSampleOracleSubset n_dom θStar) =
        (Finset.Icc (m / 2) m).inf'
          ⟨m / 2, Finset.mem_Icc.mpr ⟨le_rfl, Nat.div_le_self m 2⟩⟩
          (separationIPrefixObj d m n_dom (h ∘ σ)) := by
  have : IsTrans (Fin m) (sortOrderBy h) := isTrans_sortOrderBy h
  have : Std.Antisymm (sortOrderBy h) := isAntisymm_sortOrderBy h
  have : Std.Total (sortOrderBy h) := isTotal_sortOrderBy h
  let e₁ : Fin (m / 2) ≃ {x : Fin m // x ∈ G₁} :=
    (G₁.equivFin.trans (finCongr hG₁_card)).symm
  let L : List (Fin m) := G₁ᶜ.sort (sortOrderBy h)
  have hL_len : L.length = m - m / 2 := by
    rw [Finset.length_sort, Finset.card_compl, Fintype.card_fin, hG₁_card]
  have hL_nodup : L.Nodup := G₁ᶜ.sort_nodup (sortOrderBy h)
  have hL_mem : ∀ x, x ∈ L ↔ x ∉ G₁ := fun x ↦ by
    rw [Finset.mem_sort, Finset.mem_compl]
  have hL_pairwise : L.Pairwise (sortOrderBy h) := G₁ᶜ.pairwise_sort (sortOrderBy h)
  let toG₂ : Fin (m - m / 2) → {x : Fin m // x ∈ G₁ᶜ} := fun j ↦
    ⟨L[j.val]'(Nat.lt_of_lt_of_eq j.isLt hL_len.symm),
      Finset.mem_compl.mpr ((hL_mem _).mp (List.getElem_mem _))⟩
  have htoG₂_inj : Function.Injective toG₂ := fun j₁ j₂ hj ↦ by
    have hval : L[j₁.val]'(Nat.lt_of_lt_of_eq j₁.isLt hL_len.symm) =
        L[j₂.val]'(Nat.lt_of_lt_of_eq j₂.isLt hL_len.symm) :=
      congrArg Subtype.val hj
    exact Fin.ext ((List.Nodup.getElem_inj_iff hL_nodup).mp hval)
  let e₂ : Fin (m - m / 2) ≃ {x : Fin m // x ∈ G₁ᶜ} :=
    Equiv.ofBijective toG₂ ((Fintype.bijective_iff_injective_and_card toG₂).mpr ⟨htoG₂_inj, by
      simp [Fintype.card_coe, Fintype.card_fin, hG₁_card]⟩)
  let splitFin : Fin m ≃ Fin (m / 2) ⊕ Fin (m - m / 2) :=
    { toFun := fun k ↦
        if hk : k.val < m / 2 then Sum.inl ⟨k.val, hk⟩
        else Sum.inr ⟨k.val - m / 2, by omega⟩
      invFun := fun s ↦ match s with
        | Sum.inl i => ⟨i.val, lt_of_lt_of_le i.isLt (Nat.div_le_self m 2)⟩
        | Sum.inr j => ⟨m / 2 + j.val, by omega⟩
      left_inv := fun k ↦ by
        by_cases hk : k.val < m / 2
        · simp [hk]
        · simp only [hk, ↓reduceDIte]
          ext; dsimp; omega
      right_inv := fun s ↦ by
        cases s with
        | inl i => simp [i.isLt]
        | inr j =>
          have hnot : ¬ m / 2 + j.val < m / 2 := by omega
          simp [hnot] }
  let sumG : {x : Fin m // x ∈ G₁} ⊕ {x : Fin m // x ∈ G₁ᶜ} ≃ Fin m :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun x ↦ if hx : x ∈ G₁ then Sum.inl ⟨x, hx⟩
        else Sum.inr ⟨x, Finset.mem_compl.mpr hx⟩
      left_inv := fun s ↦ by
        cases s with
        | inl x => simp [x.2]
        | inr y =>
          have hy : y.1 ∉ G₁ := Finset.mem_compl.mp y.2
          simp [hy]
      right_inv := fun x ↦ by
        by_cases hx : x ∈ G₁ <;> simp [hx] }
  let σ : Equiv.Perm (Fin m) := splitFin.trans ((Equiv.sumCongr e₁ e₂).trans sumG)
  have hσ_lt : ∀ k : Fin m, (hk : k.val < m / 2) → σ k = (e₁ ⟨k.val, hk⟩).1 := fun k hk ↦ by
    simp [σ, splitFin, hk, sumG]
  have hσ_ge : ∀ k : Fin m, (hk : m / 2 ≤ k.val) →
      σ k = (e₂ ⟨k.val - m / 2, by omega⟩).1 := fun k hk ↦ by
    have hnot : ¬ k.val < m / 2 := not_lt.mpr hk
    simp [σ, splitFin, hnot, sumG]
  have h1 : ∀ k : Fin m, k.val < m / 2 → σ k ∈ G₁ := fun k hk ↦ by
    rw [hσ_lt k hk]; exact (e₁ ⟨k.val, hk⟩).2
  have h2 : ∀ k : Fin m, m / 2 ≤ k.val → σ k ∉ G₁ := fun k hk ↦ by
    rw [hσ_ge k hk]; exact Finset.mem_compl.mp (e₂ ⟨k.val - m / 2, by omega⟩).2
  have h3 : ∀ i j : Fin m, m / 2 ≤ i.val → i ≤ j → h (σ i) ≤ h (σ j) := fun i j hi hij ↦ by
    have hj : m / 2 ≤ j.val := hi.trans hij
    rw [hσ_ge i hi, hσ_ge j hj]
    rcases eq_or_lt_of_le (show i.val - m / 2 ≤ j.val - m / 2 by omega) with heq | hlt
    · have : (⟨i.val - m / 2, by omega⟩ : Fin (m - m / 2)) = ⟨j.val - m / 2, by omega⟩ :=
        Fin.ext heq
      rw [this]
    · have hp := List.pairwise_iff_getElem.mp hL_pairwise (i.val - m / 2) (j.val - m / 2)
        (by rw [hL_len]; omega) (by rw [hL_len]; omega) hlt
      change sortOrderBy h (e₂ ⟨i.val - m / 2, by omega⟩).1
        (e₂ ⟨j.val - m / 2, by omega⟩).1 at hp
      rcases hp with hlt_h | ⟨heq_h, _⟩
      · exact hlt_h.le
      · exact heq_h.le
  let θPerm : Fin (m + 1) → EuclideanSpace ℝ (Fin d) :=
    Fin.cases (θStar 0) (fun k : Fin m ↦ θStar (σ k).succ)
  have hPerm_G₁ : ∀ k : Fin m, k.val < m / 2 → θPerm k.succ = θPerm 0 := fun k hk ↦ by
    simpa [θPerm] using hG₁ (σ k) (h1 k hk)
  have hPerm_G₂ : ∀ k : Fin m, m / 2 ≤ k.val → θPerm k.succ - θPerm 0 = (h ∘ σ) k • u :=
    fun k hk ↦ by simpa [θPerm] using hG₂ (σ k) (h2 k hk)
  have hPerm_nn : ∀ k : Fin m, m / 2 ≤ k.val → 0 ≤ (h ∘ σ) k := fun k hk ↦
    hh_nn (σ k) (h2 k hk)
  refine ⟨σ, h1, h2, h3, ?_⟩
  rw [← equalSampleOracleSubsetObj_eq_comp_perm n_dom θStar σ]
  exact equalSampleOracleSubsetObj_separationI_eq_min n_dom hu hPerm_G₁ hPerm_G₂ hPerm_nn h3

/-- Explicit non-vacuity witness for the Separation I prefix simplification at `m = 4, d = 1,
n_dom = 1` with `h = ![0, 0, 1, 2]`: the prefix evaluations are `1 / 3` (`r = 2`), `5 / 16`
(`r = 3`), and `14 / 25` (`r = 4`), so `r₀ = 3` uniquely achieves the global oracle MSE `5 / 16`. -/
theorem separationI_oracle_witness :
    let u : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    let h : Fin 4 → ℝ := ![0, 0, 1, 2]
    let θStar : Fin 5 → EuclideanSpace ℝ (Fin 1) := Fin.cases 0 (fun k : Fin 4 ↦ h k • u)
    ‖u‖ = 1 ∧
      (∀ k : Fin 4, k.val < 4 / 2 → θStar k.succ = θStar 0) ∧
      (∀ k : Fin 4, 4 / 2 ≤ k.val → θStar k.succ - θStar 0 = h k • u) ∧
      (∀ k : Fin 4, 4 / 2 ≤ k.val → 0 ≤ h k) ∧
      (∀ i j : Fin 4, 4 / 2 ≤ i.val → i ≤ j → h i ≤ h j) ∧
      separationIPrefixObj 1 4 1 h 2 = 1 / 3 ∧
      separationIPrefixObj 1 4 1 h 3 = 5 / 16 ∧
      separationIPrefixObj 1 4 1 h 4 = 14 / 25 ∧
      equalSampleOracleSubsetObj 1 θStar (separationIPrefixSubset 4 3) = 5 / 16 ∧
      equalSampleOracleSubsetObj 1 θStar (equalSampleOracleSubset 1 θStar) = 5 / 16 := by
  intro u h θStar
  have hu : ‖u‖ = 1 := by simp [u]
  have hG₁ : ∀ k : Fin 4, k.val < 4 / 2 → θStar k.succ = θStar 0 := fun k hk ↦ by
    simp only [θStar, Fin.cases_succ, Fin.cases_zero]
    fin_cases k <;> simp_all [h]
  have hG₂ : ∀ k : Fin 4, 4 / 2 ≤ k.val → θStar k.succ - θStar 0 = h k • u := fun k hk ↦ by
    simp [θStar]
  have hh_nn : ∀ k : Fin 4, 4 / 2 ≤ k.val → 0 ≤ h k := fun k hk ↦ by
    fin_cases k <;> first | (exfalso; revert hk; decide) | (dsimp [h]; norm_num)
  have hh_mono : ∀ i j : Fin 4, 4 / 2 ≤ i.val → i ≤ j → h i ≤ h j := fun i j hi hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | (exfalso; revert hi hij; decide) | (dsimp [h]; norm_num)
  have hobj2 : separationIPrefixObj 1 4 1 h 2 = 1 / 3 := by
    rw [separationIPrefixObj_def]
    have hfilt : (Finset.univ.filter fun k : Fin 4 ↦ 4 / 2 ≤ k.val ∧ k.val < 2) = ∅ := by
      decide
    rw [hfilt, Finset.sum_empty]
    norm_num
  have hobj3 : separationIPrefixObj 1 4 1 h 3 = 5 / 16 := by
    rw [separationIPrefixObj_def]
    have hfilt : (Finset.univ.filter fun k : Fin 4 ↦ 4 / 2 ≤ k.val ∧ k.val < 3) = {2} := by
      decide
    rw [hfilt, Finset.sum_singleton]
    norm_num [h]
  have hobj4 : separationIPrefixObj 1 4 1 h 4 = 14 / 25 := by
    rw [separationIPrefixObj_def]
    have hfilt : (Finset.univ.filter fun k : Fin 4 ↦ 4 / 2 ≤ k.val ∧ k.val < 4) = {2, 3} := by
      decide
    rw [hfilt, Finset.sum_pair (by decide)]
    norm_num [h]
  have hpref3 : equalSampleOracleSubsetObj 1 θStar (separationIPrefixSubset 4 3) = 5 / 16 := by
    rw [equalSampleOracleSubsetObj_separationIPrefixSubset_eq 1 hu hG₁ hG₂ (by norm_num), hobj3]
  have hmin : equalSampleOracleSubsetObj 1 θStar (equalSampleOracleSubset 1 θStar) = 5 / 16 := by
    rw [equalSampleOracleSubsetObj_separationI_eq_min 1 hu hG₁ hG₂ hh_nn hh_mono]
    have hIcc : Finset.Icc (4 / 2) 4 = {2, 3, 4} := by decide
    have hinf_eq : (Finset.Icc (4 / 2) 4).inf'
          ⟨4 / 2, Finset.mem_Icc.mpr ⟨le_rfl, Nat.div_le_self 4 2⟩⟩
          (separationIPrefixObj 1 4 1 h) =
        min (separationIPrefixObj 1 4 1 h 2)
          (min (separationIPrefixObj 1 4 1 h 3) (separationIPrefixObj 1 4 1 h 4)) := by
      refine le_antisymm ?_ ?_
      · exact le_min (Finset.inf'_le _ (by decide))
          (le_min (Finset.inf'_le _ (by decide)) (Finset.inf'_le _ (by decide)))
      · refine (Finset.le_inf'_iff _ _).mpr fun r hr ↦ ?_
        rw [hIcc] at hr
        rcases Finset.mem_insert.mp hr with rfl | hr'
        · exact min_le_left _ _
        · rcases Finset.mem_insert.mp hr' with rfl | hr''
          · exact (min_le_right _ _).trans (min_le_left _ _)
          · rw [Finset.mem_singleton.mp hr'']
            exact (min_le_right _ _).trans (min_le_right _ _)
    rw [hinf_eq, hobj2, hobj3, hobj4]
    norm_num
  exact ⟨hu, hG₁, hG₂, hh_nn, hh_mono, hobj2, hobj3, hobj4, hpref3, hmin⟩

end SeparationIPrefix

end Papers.arxiv_2605_09471

end
