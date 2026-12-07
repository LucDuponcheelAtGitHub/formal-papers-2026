module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hassan Ou-azzou, Imad Kissami, and El Houcine Bergou, "Binary Cyclic Gradient Coding: Exact
Recovery and Robustness to Compression", arXiv:2610.20087 (v2),
https://arxiv.org/abs/2610.20087v2. Original paper copyright (c) 2026 Hassan Ou-azzou, Imad
Kissami, and El Houcine Bergou, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2610_20087.CyclicAndMDS

import Mathlib.Tactic

/-!
# GFRC Encoding, Rank Non-Equivalence, and Load Distribution Comparison

Formalization of Section 3.2, Definition 3.11 through Remark 3.13 of Hassan Ou-azzou, Imad Kissami,
and El Houcine Bergou, *Binary Cyclic Gradient Coding: Exact Recovery and Robustness to
Compression* (`arXiv:2610.20087v2`, `main.tex`, lines 500–562).

Main declarations in `Papers.arxiv_2610_20087`:
- **GFRC**: `gfrcClassSupportLen`, `gfrcSupportLen`, `gfrcSupport`,
  `gfrcMatrix`, `sum_bcgcClass_gfrcMatrix_eq_onesVec`, `satisfiesBSpan_gfrcMatrix`.
- **Rank**: `rank_frcMatrix`, `rank_frcPermMatrix`, `rank_gfrcMatrix_le`,
  `rank_gfrcMatrix_lt_rank_bcgcMatrix`, `not_isPermEquivalent_bcgcMatrix_frcMatrix`,
  `not_isPermEquivalent_bcgcMatrix_gfrcMatrix`.
- **Loads**: `totalLoadDeviation`, `totalLoadDeviation_bcgcMatrix`,
  `totalLoadDeviation_gfrcMatrix`, `bcgcSupportLen_mem_Icc_of_mod_pos`,
  `gfrcSupportLen_mem_floor_ceil`, `gfrc_loadRange_subset_bcgc`, `gfrc_loadRange_width_lt_bcgc`.
Errata: None.
-/

public section

open scoped Finset Matrix

namespace Papers.arxiv_2610_20087

/-! ### Definition 3.11 — GFRC Encoding Matrix -/

section GFRCEncoding

/-- Definition 3.11: Support length $L'_{i_q}$ of worker
$i_q = j + q(s + 1) \in K_j$ in GFRC. -/
def gfrcClassSupportLen (n s : ℕ) (j : Fin (s + 1)) (q : ℕ) : ℕ :=
  if j.1 < n % (s + 1) then
    if q < n % (n / (s + 1) + 1) then n / (n / (s + 1) + 1) + 1 else n / (n / (s + 1) + 1)
  else if q < n % (n / (s + 1)) then n / (n / (s + 1)) + 1 else n / (n / (s + 1))
theorem gfrcClassSupportLen_def (n s : ℕ) (j : Fin (s + 1)) (q : ℕ) :
    gfrcClassSupportLen n s j q = if j.1 < n % (s + 1) then
      if q < n % (n / (s + 1) + 1) then n / (n / (s + 1) + 1) + 1 else n / (n / (s + 1) + 1)
    else if q < n % (n / (s + 1)) then n / (n / (s + 1)) + 1 else n / (n / (s + 1)) := by rfl

/-- Definition 3.11: Starting index
$\alpha'_{i_q} = \sum_{l=0}^{q-1} L'_{i_l}$. -/
def gfrcClassSupportStart (n s : ℕ) (j : Fin (s + 1)) (q : ℕ) : ℕ :=
  ∑ l ∈ Finset.range q, gfrcClassSupportLen n s j l
theorem gfrcClassSupportStart_def (n s : ℕ) (j : Fin (s + 1)) (q : ℕ) :
    gfrcClassSupportStart n s j q = ∑ l ∈ Finset.range q, gfrcClassSupportLen n s j l := by rfl
@[simp, grind =]
theorem gfrcClassSupportStart_zero (n s : ℕ) (j : Fin (s + 1)) :
    gfrcClassSupportStart n s j 0 = 0 := Finset.sum_range_zero _
theorem gfrcClassSupportStart_succ (n s : ℕ) (j : Fin (s + 1)) (q : ℕ) :
    gfrcClassSupportStart n s j (q + 1) =
      gfrcClassSupportStart n s j q + gfrcClassSupportLen n s j q := Finset.sum_range_succ _ _
theorem gfrcClassSupportStart_mono (n s : ℕ) (j : Fin (s + 1)) :
    Monotone (gfrcClassSupportStart n s j) :=
  monotone_nat_of_le_succ fun q ↦ by rw [gfrcClassSupportStart_succ]; exact Nat.le_add_right _ _

private lemma sum_range_div_add_ite_mod (n m : ℕ) (hm : 0 < m) :
    ∑ q ∈ Finset.range m, (if q < n % m then n / m + 1 else n / m) = n := by
  have hmod : n % m < m := Nat.mod_lt n hm
  have hf : (Finset.range m).filter (· < n % m) = Finset.range (n % m) := by
    ext q; simp only [Finset.mem_filter, Finset.mem_range]; omega
  simp_rw [fun q ↦ show (if q < n % m then n / m + 1 else n / m) =
      n / m + (if q < n % m then 1 else 0) by split_ifs <;> omega]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
    ← Finset.card_filter, hf, Finset.card_range]; exact Nat.div_add_mod n m

/-- Definition 3.11: Class support lengths sum to $n$. -/
theorem sum_gfrcClassSupportLen_eq_n {n s : ℕ} (hs : s < n) (j : Fin (s + 1)) :
    ∑ q ∈ Finset.range #(bcgcClass n s j), gfrcClassSupportLen n s j q = n := by
  rw [card_bcgcClass_eq_ite]; dsimp [gfrcClassSupportLen]; split_ifs
  · exact sum_range_div_add_ite_mod n (n / (s + 1) + 1) (Nat.succ_pos _)
  · exact sum_range_div_add_ite_mod n (n / (s + 1))
      ((Nat.le_div_iff_mul_le (by omega)).mpr (by omega))
@[simp]
theorem gfrcClassSupportStart_card_bcgcClass {n s : ℕ} (hs : s < n) (j : Fin (s + 1)) :
    gfrcClassSupportStart n s j #(bcgcClass n s j) = n := sum_gfrcClassSupportLen_eq_n hs j

/-- Definition 3.11: GFRC support length $L'_i$ of worker $i \in [n]$. -/
def gfrcSupportLen (n s : ℕ) (i : Fin n) : ℕ :=
  gfrcClassSupportLen n s ⟨i.1 % (s + 1), Nat.mod_lt _ (Nat.succ_pos s)⟩ (i.1 / (s + 1))
theorem gfrcSupportLen_def (n s : ℕ) (i : Fin n) : gfrcSupportLen n s i =
    gfrcClassSupportLen n s ⟨i.1 % (s + 1), Nat.mod_lt _ (Nat.succ_pos s)⟩ (i.1 / (s + 1)) := by rfl

/-- Definition 3.11: GFRC starting index $\alpha'_i$ of worker $i \in [n]$.
-/
def gfrcSupportStart (n s : ℕ) (i : Fin n) : ℕ :=
  gfrcClassSupportStart n s ⟨i.1 % (s + 1), Nat.mod_lt _ (Nat.succ_pos s)⟩ (i.1 / (s + 1))
theorem gfrcSupportStart_def (n s : ℕ) (i : Fin n) : gfrcSupportStart n s i =
    gfrcClassSupportStart n s ⟨i.1 % (s + 1), Nat.mod_lt _ (Nat.succ_pos s)⟩ (i.1 / (s + 1)) := by
  rfl

/-- Definition 3.11: Consecutive block support $S'_i \subseteq [n]$. -/
def gfrcSupport (n s : ℕ) (i : Fin n) : Finset (Fin n) := Finset.univ.filter (fun l : Fin n ↦
  gfrcSupportStart n s i ≤ l.1 ∧ l.1 < gfrcSupportStart n s i + gfrcSupportLen n s i)
theorem gfrcSupport_def (n s : ℕ) (i : Fin n) : gfrcSupport n s i = Finset.univ.filter
    (fun l : Fin n ↦ gfrcSupportStart n s i ≤ l.1 ∧
      l.1 < gfrcSupportStart n s i + gfrcSupportLen n s i) := by rfl
@[simp, grind =]
theorem mem_gfrcSupport_iff {n s : ℕ} {i l : Fin n} : l ∈ gfrcSupport n s i ↔
    gfrcSupportStart n s i ≤ l.1 ∧ l.1 < gfrcSupportStart n s i + gfrcSupportLen n s i := by
  rw [gfrcSupport_def]; simp

/-- Definition 3.11: GFRC matrix $\mathbf{B}_{\mathrm{GFRC}}$. -/
def gfrcMatrix (n s : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i l ↦ if l ∈ gfrcSupport n s i then 1 else 0
theorem gfrcMatrix_def (n s : ℕ) :
    gfrcMatrix n s = fun i l ↦ if l ∈ gfrcSupport n s i then 1 else 0 := by rfl
@[simp, grind =]
theorem gfrcMatrix_apply (n s : ℕ) (i l : Fin n) :
    gfrcMatrix n s i l = if l ∈ gfrcSupport n s i then 1 else 0 := by rfl
theorem gfrcMatrix_row_eq_indicatorVec (n s : ℕ) (i : Fin n) :
    gfrcMatrix n s i = indicatorVec (gfrcSupport n s i) := by
  ext l; simp [gfrcMatrix_apply, indicatorVec_apply]
theorem isBinaryMatrix_gfrcMatrix (n s : ℕ) : IsBinaryMatrix (gfrcMatrix n s) :=
  isBinaryMatrix_iff.mpr fun i l ↦ by by_cases h : l ∈ gfrcSupport n s i <;> simp [h]
@[simp]
theorem suppVec_gfrcMatrix_row (n s : ℕ) (i : Fin n) :
    suppVec (gfrcMatrix n s i) = gfrcSupport n s i := by
  rw [gfrcMatrix_row_eq_indicatorVec, suppVec_indicatorVec]

theorem gfrcSupportStart_add_gfrcSupportLen_le_n {n s : ℕ} (hs : s < n) (i : Fin n) :
    gfrcSupportStart n s i + gfrcSupportLen n s i ≤ n := by
  let j : Fin (s + 1) := ⟨i.1 % (s + 1), Nat.mod_lt _ (Nat.succ_pos s)⟩
  calc gfrcSupportStart n s i + gfrcSupportLen n s i
      = gfrcClassSupportStart n s j (i.1 / (s + 1) + 1) := (gfrcClassSupportStart_succ n s j _).symm
    _ ≤ gfrcClassSupportStart n s j #(bcgcClass n s j) :=
      gfrcClassSupportStart_mono n s j (Nat.succ_le_of_lt (div_lt_card_bcgcClass_mod n s i))
    _ = n := gfrcClassSupportStart_card_bcgcClass hs j

@[simp]
theorem card_gfrcSupport {n s : ℕ} (hs : s < n) (i : Fin n) :
    #(gfrcSupport n s i) = gfrcSupportLen n s i := by
  have hle := gfrcSupportStart_add_gfrcSupportLen_le_n hs i
  symm; rw [← Finset.card_range (gfrcSupportLen n s i)]
  refine Finset.card_bij
    (fun t ht ↦ (⟨gfrcSupportStart n s i + t, by have := Finset.mem_range.mp ht; omega⟩ : Fin n))
    (fun t ht ↦ by rw [mem_gfrcSupport_iff]; have := Finset.mem_range.mp ht; dsimp; omega)
    (fun _ _ _ _ h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega)
    (fun l hl ↦ by rw [mem_gfrcSupport_iff] at hl; exact ⟨l.1 - gfrcSupportStart n s i,
      Finset.mem_range.mpr (by omega), Fin.ext (by dsimp; omega)⟩)

private lemma div_mul_add_mod (n k : ℕ) : (n / k) * k + n % k = n := by
  rw [mul_comm]; exact Nat.div_add_mod n k

theorem gfrcClassSupportLen_bounds_of_lt_mod {n s : ℕ} (hs : s < n) {j : Fin (s + 1)}
    (hj : j.1 < n % (s + 1)) (q : ℕ) :
    1 ≤ gfrcClassSupportLen n s j q ∧ gfrcClassSupportLen n s j q ≤ s + 1 := by
  have hdm := div_mul_add_mod n (s + 1)
  have hmlt : n % (s + 1) < s + 1 := Nat.mod_lt n (Nat.succ_pos s)
  have hℓ : 1 ≤ n / (s + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hmul2 : (n / (s + 1)) * 2 ≤ (n / (s + 1)) * (s + 1) := Nat.mul_le_mul_left _ (by omega)
  have hlam : 1 ≤ n / (n / (s + 1) + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hlam_lt : n / (n / (s + 1) + 1) < s + 1 :=
    (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [mul_comm (s + 1), Nat.add_one_mul]; omega)
  dsimp [gfrcClassSupportLen]; simp only [hj, ↓reduceIte]; split_ifs <;> omega

theorem add_one_le_gfrcClassSupportLen_of_mod_le {n s : ℕ} (hs : s < n) {j : Fin (s + 1)}
    (hj : n % (s + 1) ≤ j.1) (q : ℕ) : s + 1 ≤ gfrcClassSupportLen n s j q := by
  have hdm := div_mul_add_mod n (s + 1)
  have hℓ : 1 ≤ n / (s + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hmu : s + 1 ≤ n / (n / (s + 1)) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; omega)
  dsimp [gfrcClassSupportLen]; simp only [Nat.not_lt.mpr hj, ↓reduceIte]; split_ifs <;> omega

theorem gfrcSupportLen_pos {n s : ℕ} (hs : s < n) (i : Fin n) : 0 < gfrcSupportLen n s i := by
  rw [gfrcSupportLen_def]; by_cases hj : i.1 % (s + 1) < n % (s + 1)
  · exact lt_of_lt_of_le Nat.zero_lt_one (gfrcClassSupportLen_bounds_of_lt_mod
      (j := ⟨i.1 % (s + 1), Nat.mod_lt _ (Nat.succ_pos s)⟩) hs hj (i.1 / (s + 1))).1
  · exact lt_of_lt_of_le (Nat.succ_pos s) (add_one_le_gfrcClassSupportLen_of_mod_le
      (j := ⟨i.1 % (s + 1), Nat.mod_lt _ (Nat.succ_pos s)⟩) hs (Nat.not_lt.mp hj) _)

theorem gfrcSupport_nonempty {n s : ℕ} (hs : s < n) (i : Fin n) : (gfrcSupport n s i).Nonempty := by
  rw [← Finset.card_pos, card_gfrcSupport hs]; exact gfrcSupportLen_pos hs i

@[simp]
theorem hammingNorm_gfrcMatrix {n s : ℕ} (hs : s < n) (i : Fin n) :
    hammingNorm (gfrcMatrix n s i) = gfrcSupportLen n s i := by
  rw [hammingNorm_eq_card_suppVec, suppVec_gfrcMatrix_row, card_gfrcSupport hs]

private lemma sum_bcgcClass_mod_div {α : Type*} [AddCommMonoid α] (n s : ℕ) (j : Fin (s + 1))
    (F : Fin (s + 1) → ℕ → α) :
    ∑ i ∈ bcgcClass n s j, F ⟨i.1 % (s + 1), Nat.mod_lt _ (Nat.succ_pos s)⟩ (i.1 / (s + 1)) =
      ∑ q ∈ Finset.range #(bcgcClass n s j), F j q := by
  symm; refine Finset.sum_bij
    (fun q hq ↦ (⟨bcgcClassWorker s j q, (bcgcClassWorker_lt_iff n s j q).mpr
      (by rw [← card_bcgcClass_eq_ite]; exact Finset.mem_range.mp hq)⟩ : Fin n))
    (fun q _ ↦ mem_bcgcClass_iff.mpr (bcgcClassWorker_mod s j q))
    (fun _ _ _ _ h ↦ by simpa only [bcgcClassWorker_div] using congrArg (·.1 / (s + 1)) h)
    (fun i hi ↦ by
      rw [mem_bcgcClass_iff] at hi
      have hEq : bcgcClassWorker s j (i.1 / (s + 1)) = i.1 := by
        rw [bcgcClassWorker_def, ← hi, add_comm, mul_comm, Nat.div_add_mod]
      refine ⟨i.1 / (s + 1), Finset.mem_range.mpr ?_, Fin.ext hEq⟩
      rw [card_bcgcClass_eq_ite, ← bcgcClassWorker_lt_iff n s j (i.1 / (s + 1)), hEq]; exact i.2)
    (fun q _ ↦ by
      simp only [show (⟨bcgcClassWorker s j q % (s + 1), Nat.mod_lt _ (Nat.succ_pos s)⟩ :
        Fin (s + 1)) = j from Fin.ext (bcgcClassWorker_mod s j q), bcgcClassWorker_div])

private lemma sum_range_gfrcClassSupport_indicator {n s : ℕ} (j : Fin (s + 1)) (l m : ℕ) :
    ∑ q ∈ Finset.range m,
      (if gfrcClassSupportStart n s j q ≤ l ∧
          l < gfrcClassSupportStart n s j q + gfrcClassSupportLen n s j q then (1 : ℝ) else 0) =
      (if gfrcClassSupportStart n s j 0 ≤ l then (1 : ℝ) else 0) -
        (if gfrcClassSupportStart n s j m ≤ l then 1 else 0) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, gfrcClassSupportStart_succ]
    by_cases h1 : gfrcClassSupportStart n s j m ≤ l
    · by_cases h2 : l < gfrcClassSupportStart n s j m + gfrcClassSupportLen n s j m
      · simp [h1, h2, Nat.not_le_of_gt h2]
      · simp [h1, h2, show gfrcClassSupportStart n s j m + gfrcClassSupportLen n s j m ≤ l by omega]
    · simp [h1, show ¬ (gfrcClassSupportStart n s j m + gfrcClassSupportLen n s j m ≤ l) by omega]

/-- Definition 3.11: Class row sum $\sum_{i \in K_j} \mathbf{b}'_i =
\mathbf{1}_{1 \times n}$. -/
theorem sum_bcgcClass_gfrcMatrix_eq_onesVec {n s : ℕ} (hs : s < n) (j : Fin (s + 1)) :
    ∑ i ∈ bcgcClass n s j, gfrcMatrix n s i = onesVec n := by
  rw [Finset.sum_fn (bcgcClass n s j) (fun i ↦ gfrcMatrix n s i)]; ext l; rw [onesVec_apply]
  have hbij := sum_bcgcClass_mod_div n s j (fun j' q ↦
    if gfrcClassSupportStart n s j' q ≤ l.1 ∧
        l.1 < gfrcClassSupportStart n s j' q + gfrcClassSupportLen n s j' q then (1 : ℝ) else 0)
  simp only [gfrcMatrix_apply, mem_gfrcSupport_iff, gfrcSupportStart_def, gfrcSupportLen_def]
  rw [hbij, sum_range_gfrcClassSupport_indicator, gfrcClassSupportStart_zero,
    gfrcClassSupportStart_card_bcgcClass hs j]; simp [Nat.not_le_of_gt l.2]

/-- Definition 3.11: $\{S'_i\}_{i \in K_j}$ partitions $[n]$. -/
theorem isFinsetPartition_gfrcSupport_bcgcClass {n s : ℕ} (hs : s < n) (j : Fin (s + 1)) :
    IsFinsetPartition Finset.univ (bcgcClass n s j) (gfrcSupport n s) :=
  (sum_indicatorVec_eq_onesVec_iff_isFinsetPartition (fun i _ ↦ gfrcSupport_nonempty hs i)).mp
    (by rw [Finset.sum_congr rfl fun i _ ↦ (gfrcMatrix_row_eq_indicatorVec n s i).symm]
        exact sum_bcgcClass_gfrcMatrix_eq_onesVec hs j)
theorem pairwiseDisjoint_gfrcSupport_on_bcgcClass {n s : ℕ} (hs : s < n) (j : Fin (s + 1)) :
    (bcgcClass n s j : Set (Fin n)).PairwiseDisjoint (gfrcSupport n s) :=
  (isFinsetPartition_iff.mp (isFinsetPartition_gfrcSupport_bcgcClass hs j)).2.1
theorem biUnion_gfrcSupport_bcgcClass_eq_univ {n s : ℕ} (hs : s < n) (j : Fin (s + 1)) :
    (bcgcClass n s j).biUnion (gfrcSupport n s) = Finset.univ :=
  (isFinsetPartition_iff.mp (isFinsetPartition_gfrcSupport_bcgcClass hs j)).2.2

/-- When $s < n$, $\mathbf{B}_{\mathrm{GFRC}}$ satisfies the $\mathbf{B}$-span condition. -/
theorem satisfiesBSpan_gfrcMatrix {n s : ℕ} (hs : s < n) : SatisfiesBSpan (gfrcMatrix n s) s :=
  satisfiesBSpan_of_pairwiseDisjoint_of_sum_eq_onesVec
    (pairwiseDisjoint_bcgcClass n s) (sum_bcgcClass_gfrcMatrix_eq_onesVec hs)

theorem gfrcClassSupportLen_eq_of_lt_mod {n s : ℕ} {j₁ j₂ : Fin (s + 1)}
    (h₁ : j₁.1 < n % (s + 1)) (h₂ : j₂.1 < n % (s + 1)) :
    gfrcClassSupportLen n s j₁ = gfrcClassSupportLen n s j₂ := by
  ext q; simp [gfrcClassSupportLen, h₁, h₂]
theorem gfrcClassSupportLen_eq_of_mod_le {n s : ℕ} {j₁ j₂ : Fin (s + 1)}
    (h₁ : n % (s + 1) ≤ j₁.1) (h₂ : n % (s + 1) ≤ j₂.1) :
    gfrcClassSupportLen n s j₁ = gfrcClassSupportLen n s j₂ := by
  ext q; simp [gfrcClassSupportLen, Nat.not_lt.mpr h₁, Nat.not_lt.mpr h₂]
theorem gfrcClassSupportStart_eq_of_lt_mod {n s : ℕ} {j₁ j₂ : Fin (s + 1)}
    (h₁ : j₁.1 < n % (s + 1)) (h₂ : j₂.1 < n % (s + 1)) :
    gfrcClassSupportStart n s j₁ = gfrcClassSupportStart n s j₂ := by
  ext q; simp [gfrcClassSupportStart, gfrcClassSupportLen_eq_of_lt_mod h₁ h₂]
theorem gfrcClassSupportStart_eq_of_mod_le {n s : ℕ} {j₁ j₂ : Fin (s + 1)}
    (h₁ : n % (s + 1) ≤ j₁.1) (h₂ : n % (s + 1) ≤ j₂.1) :
    gfrcClassSupportStart n s j₁ = gfrcClassSupportStart n s j₂ := by
  ext q; simp [gfrcClassSupportStart, gfrcClassSupportLen_eq_of_mod_le h₁ h₂]

private lemma gfrcMatrix_worker_row_eq_of_len_eq {n s : ℕ} {j₁ j₂ : Fin (s + 1)}
    (hL : gfrcClassSupportLen n s j₁ = gfrcClassSupportLen n s j₂) (q : ℕ)
    (hq₁ : j₁.1 + q * (s + 1) < n) (hq₂ : j₂.1 + q * (s + 1) < n) :
    gfrcMatrix n s ⟨j₁.1 + q * (s + 1), hq₁⟩ = gfrcMatrix n s ⟨j₂.1 + q * (s + 1), hq₂⟩ := by
  have hS : gfrcClassSupportStart n s j₁ = gfrcClassSupportStart n s j₂ := by
    ext m; simp [gfrcClassSupportStart, hL]
  have hm (j : Fin (s + 1)) : (⟨(j.1 + q * (s + 1)) % (s + 1),
      Nat.mod_lt _ (Nat.succ_pos s)⟩ : Fin (s + 1)) = j :=
    Fin.ext (by rw [← bcgcClassWorker_def]; exact bcgcClassWorker_mod s j q)
  have hd (j : Fin (s + 1)) : (j.1 + q * (s + 1)) / (s + 1) = q := by
    rw [← bcgcClassWorker_def]; exact bcgcClassWorker_div s j q
  ext l; simp only [gfrcMatrix_apply, mem_gfrcSupport_iff, gfrcSupportStart_def,
    gfrcSupportLen_def, hm j₁, hm j₂, hd j₁, hd j₂, hS, hL]

theorem gfrcMatrix_row_eq_of_lt_mod {n s : ℕ} {j₁ j₂ : Fin (s + 1)}
    (h₁ : j₁.1 < n % (s + 1)) (h₂ : j₂.1 < n % (s + 1)) (q : ℕ)
    (hq₁ : j₁.1 + q * (s + 1) < n) (hq₂ : j₂.1 + q * (s + 1) < n) :
    gfrcMatrix n s ⟨j₁.1 + q * (s + 1), hq₁⟩ = gfrcMatrix n s ⟨j₂.1 + q * (s + 1), hq₂⟩ :=
  gfrcMatrix_worker_row_eq_of_len_eq (gfrcClassSupportLen_eq_of_lt_mod h₁ h₂) q hq₁ hq₂
theorem gfrcMatrix_row_eq_of_mod_le {n s : ℕ} {j₁ j₂ : Fin (s + 1)}
    (h₁ : n % (s + 1) ≤ j₁.1) (h₂ : n % (s + 1) ≤ j₂.1) (q : ℕ)
    (hq₁ : j₁.1 + q * (s + 1) < n) (hq₂ : j₂.1 + q * (s + 1) < n) :
    gfrcMatrix n s ⟨j₁.1 + q * (s + 1), hq₁⟩ = gfrcMatrix n s ⟨j₂.1 + q * (s + 1), hq₂⟩ :=
  gfrcMatrix_worker_row_eq_of_len_eq (gfrcClassSupportLen_eq_of_mod_le h₁ h₂) q hq₁ hq₂

theorem gfrcMatrix_row_eq_zero_class_of_lt_mod {n s : ℕ} {i : Fin n}
    (hi : i.1 % (s + 1) < n % (s + 1)) :
    gfrcMatrix n s i = gfrcMatrix n s ⟨(i.1 / (s + 1)) * (s + 1),
      lt_of_le_of_lt (by rw [mul_comm]; exact Nat.mul_div_le i.1 (s + 1)) i.2⟩ := by
  have h1 : i.1 % (s + 1) + (i.1 / (s + 1)) * (s + 1) = i.1 := by
    rw [add_comm, mul_comm, Nat.div_add_mod]
  conv_lhs => rw [show i = ⟨i.1 % (s + 1) + (i.1 / (s + 1)) * (s + 1), by omega⟩ from
    Fin.ext h1.symm]
  simpa only [zero_add] using gfrcMatrix_row_eq_of_lt_mod
    (j₁ := ⟨i.1 % (s + 1), Nat.mod_lt _ (Nat.succ_pos s)⟩) (j₂ := ⟨0, Nat.succ_pos s⟩)
    hi (lt_of_le_of_lt (Nat.zero_le _) hi) (i.1 / (s + 1)) (by dsimp; omega) (by dsimp; omega)

theorem gfrcMatrix_row_eq_last_class_of_mod_le {n s : ℕ} {i : Fin n}
    (hi : n % (s + 1) ≤ i.1 % (s + 1)) :
    ∃ hlt : s + (i.1 / (s + 1)) * (s + 1) < n,
      gfrcMatrix n s i = gfrcMatrix n s ⟨s + (i.1 / (s + 1)) * (s + 1), hlt⟩ := by
  let j : Fin (s + 1) := ⟨i.1 % (s + 1), Nat.mod_lt _ (Nat.succ_pos s)⟩
  let js : Fin (s + 1) := ⟨s, Nat.lt_succ_self s⟩
  have h1 : j.1 + (i.1 / (s + 1)) * (s + 1) = i.1 := by
    dsimp [j]; rw [add_comm, mul_comm, Nat.div_add_mod]
  have hjs : n % (s + 1) ≤ js.1 := Nat.le_of_lt_succ (Nat.mod_lt n (Nat.succ_pos s))
  have hq_lt : i.1 / (s + 1) < n / (s + 1) := by
    have h := (bcgcClassWorker_lt_iff n s j (i.1 / (s + 1))).mp (by rw [bcgcClassWorker_def]; omega)
    dsimp only [j] at h; simpa [Nat.not_lt.mpr hi] using h
  have hlt : s + (i.1 / (s + 1)) * (s + 1) < n := by
    rw [← bcgcClassWorker_def (j := js), bcgcClassWorker_lt_iff]
    simpa [Nat.not_lt.mpr hjs] using hq_lt
  refine ⟨hlt, ?_⟩
  conv_lhs => rw [show i = ⟨j.1 + (i.1 / (s + 1)) * (s + 1), by omega⟩ from Fin.ext h1.symm]
  exact gfrcMatrix_row_eq_of_mod_le hi hjs (i.1 / (s + 1)) _ hlt

end GFRCEncoding

/-! ### Theorem 3.12 — Rank Comparison with FRC and GFRC -/

section RankComparisonAndNonEquivalence

/-- In the divisible case $(s + 1) \mid n$, rows of $\mathbf{B}_{\mathrm{block}}$ are linearly
independent over $\mathbb{R}$. -/
theorem linearIndependent_frcBlockMatrix {n s : ℕ} (hdvd : (s + 1) ∣ n) :
    LinearIndependent ℝ (frcBlockMatrix n s) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc q₀ ↦ ?_
  have hℓ_mul : (n / (s + 1)) * (s + 1) = n := Nat.div_mul_cancel hdvd
  let l₀ : Fin n := ⟨q₀.1 * (s + 1), by
    have := Nat.mul_le_mul_right (s + 1) (Nat.succ_le_of_lt q₀.2); nlinarith⟩
  have hl₀ : l₀.1 / (s + 1) = q₀.1 := Nat.mul_div_cancel _ (Nat.succ_pos s)
  have hval := congrFun hc l₀
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hval
  have hsum : ∑ q : Fin (n / (s + 1)), c q * frcBlockMatrix n s q l₀ = c q₀ := by
    rw [Finset.sum_eq_single q₀ (fun q _ hq ↦ by
        simp [frcBlockMatrix_apply, hl₀, show q₀.1 ≠ q.1 from fun h ↦ hq (Fin.ext h.symm)])
      (fun h ↦ (h (Finset.mem_univ q₀)).elim)]; simp [frcBlockMatrix_apply, hl₀]
  linarith

theorem generatedBy_frcPermMatrix_eq_generatedBy_frcBlockMatrix {n s : ℕ} (hdvd : (s + 1) ∣ n) :
    (frcPermMatrix n s).generatedBy = (frcBlockMatrix n s).generatedBy := by
  have hℓ_mul : (n / (s + 1)) * (s + 1) = n := Nat.div_mul_cancel hdvd
  have hrange : Set.range (frcPermMatrix n s).row = Set.range (frcBlockMatrix n s).row := by
    ext v; constructor
    · rintro ⟨i, rfl⟩; refine ⟨⟨i.1 / (s + 1), (Nat.div_lt_iff_lt_mul (Nat.succ_pos s)).mpr
        (by rw [hℓ_mul]; exact i.2)⟩, ?_⟩
      ext l; simp only [Matrix.row_apply, frcBlockMatrix_apply, frcPermMatrix_apply]
      split_ifs <;> first | rfl | omega
    · rintro ⟨q, rfl⟩; refine ⟨⟨q.1 * (s + 1), by
        have := Nat.mul_le_mul_right (s + 1) (Nat.succ_le_of_lt q.2); nlinarith⟩, ?_⟩
      ext l; simp only [Matrix.row_apply, frcBlockMatrix_apply, frcPermMatrix_apply,
        Nat.mul_div_cancel q.1 (Nat.succ_pos s)]; split_ifs <;> first | rfl | omega
  rw [Matrix.generatedBy_eq_span_rows, Matrix.generatedBy_eq_span_rows, hrange]

/-- Theorem 3.12: $\mathrm{rank}\,\mathbf{B}'_{\mathrm{FRC}} =
n / (s + 1)$ when $(s + 1) \mid n$. -/
theorem rank_frcPermMatrix {n s : ℕ} (hdvd : (s + 1) ∣ n) :
    (frcPermMatrix n s).rank = n / (s + 1) := by
  rw [← Matrix.finrank_generatedBy, generatedBy_frcPermMatrix_eq_generatedBy_frcBlockMatrix hdvd,
    Matrix.generatedBy_eq_span_rows]
  change Module.finrank ℝ (Submodule.span ℝ (Set.range (frcBlockMatrix n s))) = n / (s + 1)
  rw [Module.finrank_eq_card_basis (Module.Basis.span (linearIndependent_frcBlockMatrix hdvd)),
    Fintype.card_fin]
theorem rank_frcMatrix {n s : ℕ} (hdvd : (s + 1) ∣ n) : (frcMatrix n s).rank = n / (s + 1) := by
  rw [(isPermEquivalent_frcMatrix_frcPermMatrix hdvd).rank_eq, rank_frcPermMatrix hdvd]

/-- Theorem 3.12: When $(s + 1) \mid n$ and $1 \le s \le n - 2$,
$\mathrm{rank}\,\mathbf{B}'_{\mathrm{FRC}} < \mathrm{rank}\,\mathbf{B}$. -/
theorem rank_frcPermMatrix_lt_rank_bcgcMatrix {n s : ℕ} (hdvd : (s + 1) ∣ n)
    (hs1 : 1 ≤ s) (hs2 : s ≤ n - 2) : (frcPermMatrix n s).rank < (bcgcMatrix n s).rank := by
  rw [rank_frcPermMatrix hdvd, rank_bcgcMatrix (by omega)]
  have hℓ_mul : (n / (s + 1)) * (s + 1) = n := Nat.div_mul_cancel hdvd
  have hℓ2 : 2 ≤ n / (s + 1) := by
    by_contra h; have := Nat.mul_le_mul_right (s + 1) (by omega : n / (s + 1) ≤ 1); omega
  have hpos : 1 ≤ (n / (s + 1) - 1) * s := by
    simpa using Nat.mul_le_mul (by omega : 1 ≤ n / (s + 1) - 1) hs1
  have hexp : (n / (s + 1) - 1) * s + (n / (s + 1) - 1) + (s + 1) = n := by
    rw [← Nat.mul_add_one, ← Nat.add_one_mul,
      show n / (s + 1) - 1 + 1 = n / (s + 1) by omega, hℓ_mul]
  omega
theorem not_isPermEquivalent_bcgcMatrix_frcPermMatrix {n s : ℕ} (hdvd : (s + 1) ∣ n)
    (hs1 : 1 ≤ s) (hs2 : s ≤ n - 2) : ¬ IsPermEquivalent (bcgcMatrix n s) (frcPermMatrix n s) :=
  fun hEq ↦ ne_of_gt (rank_frcPermMatrix_lt_rank_bcgcMatrix hdvd hs1 hs2) hEq.rank_eq
theorem not_isPermEquivalent_bcgcMatrix_frcMatrix {n s : ℕ} (hdvd : (s + 1) ∣ n)
    (hs1 : 1 ≤ s) (hs2 : s ≤ n - 2) : ¬ IsPermEquivalent (bcgcMatrix n s) (frcMatrix n s) :=
  fun hEq ↦ not_isPermEquivalent_bcgcMatrix_frcPermMatrix hdvd hs1 hs2
    (hEq.trans (isPermEquivalent_frcMatrix_frcPermMatrix hdvd))

/-- Subspace $V_j = \mathrm{span}\{\mathbf{b}'_i \mid i \in K_j\} \subseteq \mathbb{R}^n$
(Theorem 3.12 `\label{thm:not-frc}`). -/
def gfrcClassSubspace (n s : ℕ) (j : Fin (s + 1)) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ (gfrcMatrix n s '' (bcgcClass n s j : Set (Fin n)))
theorem gfrcClassSubspace_def (n s : ℕ) (j : Fin (s + 1)) : gfrcClassSubspace n s j =
    Submodule.span ℝ (gfrcMatrix n s '' (bcgcClass n s j : Set (Fin n))) := by rfl

/-- In Theorem 3.12, the row space of $\mathbf{B}_{\mathrm{GFRC}}$
equals $V_0 + V_s$. -/
theorem generatedBy_gfrcMatrix_eq_sup (n s : ℕ) : (gfrcMatrix n s).generatedBy =
    gfrcClassSubspace n s ⟨0, Nat.succ_pos s⟩ ⊔ gfrcClassSubspace n s ⟨s, Nat.lt_succ_self s⟩ := by
  apply le_antisymm
  · rw [Matrix.generatedBy_eq_span_rows, Submodule.span_le]; rintro _ ⟨i, rfl⟩
    change gfrcMatrix n s i ∈ _
    by_cases hi : i.1 % (s + 1) < n % (s + 1)
    · rw [gfrcMatrix_row_eq_zero_class_of_lt_mod hi]; refine Submodule.mem_sup_left
        (Submodule.subset_span ⟨⟨(i.1 / (s + 1)) * (s + 1), _⟩, ?_, rfl⟩)
      rw [Finset.mem_coe, mem_bcgcClass_iff]; exact Nat.mul_mod_left _ _
    · obtain ⟨hlt, hrow⟩ := gfrcMatrix_row_eq_last_class_of_mod_le (Nat.not_lt.mp hi)
      rw [hrow]; refine Submodule.mem_sup_right
        (Submodule.subset_span ⟨⟨s + (i.1 / (s + 1)) * (s + 1), hlt⟩, ?_, rfl⟩)
      rw [Finset.mem_coe, mem_bcgcClass_iff]
      dsimp; rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Nat.lt_succ_self s)]
  · refine sup_le ?_ ?_ <;>
    · rw [gfrcClassSubspace_def, Submodule.span_le]; rintro _ ⟨i, _, rfl⟩
      exact Matrix.row_mem_generatedBy (gfrcMatrix n s) i

theorem finrank_gfrcClassSubspace_le (n s : ℕ) (j : Fin (s + 1)) :
    Module.finrank ℝ (gfrcClassSubspace n s j) ≤ #(bcgcClass n s j) := by
  classical
  let S : Finset (Fin n → ℝ) := (bcgcClass n s j).image (fun i ↦ gfrcMatrix n s i)
  rw [show gfrcClassSubspace n s j = Submodule.span ℝ (S : Set (Fin n → ℝ)) by
    rw [gfrcClassSubspace_def]; exact congrArg (Submodule.span ℝ) Finset.coe_image.symm]
  exact (finrank_span_le_card (S : Set (Fin n → ℝ))).trans
    (by rw [Finset.toFinset_coe]; exact Finset.card_image_le)
theorem onesVec_mem_gfrcClassSubspace {n s : ℕ} (hs : s < n) (j : Fin (s + 1)) :
    onesVec n ∈ gfrcClassSubspace n s j := by
  rw [← sum_bcgcClass_gfrcMatrix_eq_onesVec hs j, gfrcClassSubspace_def]
  exact Submodule.sum_mem _ fun i hi ↦ Submodule.subset_span ⟨i, hi, rfl⟩
theorem one_le_finrank_inf_gfrcClassSubspace {n s : ℕ} (hs : s < n) :
    1 ≤ Module.finrank ℝ ↥(gfrcClassSubspace n s ⟨0, Nat.succ_pos s⟩ ⊓
      gfrcClassSubspace n s ⟨s, Nat.lt_succ_self s⟩) := by
  set W : Submodule ℝ (Fin n → ℝ) := gfrcClassSubspace n s ⟨0, Nat.succ_pos s⟩ ⊓
    gfrcClassSubspace n s ⟨s, Nat.lt_succ_self s⟩
  have : Nontrivial W := ⟨⟨⟨onesVec n,
    ⟨onesVec_mem_gfrcClassSubspace hs _, onesVec_mem_gfrcClassSubspace hs _⟩⟩, 0,
    fun h0 ↦ onesVec_ne_zero (by omega) (congrArg Subtype.val h0)⟩⟩
  exact Module.finrank_pos

/-- Theorem 3.12: When $s < n$ and $1 \le n \bmod (s + 1)$,
$\mathrm{rank}\,\mathbf{B}_{\mathrm{GFRC}} \le 2(n / (s + 1))$. -/
theorem rank_gfrcMatrix_le {n s : ℕ} (hs : s < n) (hr : 1 ≤ n % (s + 1)) :
    (gfrcMatrix n s).rank ≤ 2 * (n / (s + 1)) := by
  rw [← Matrix.finrank_generatedBy, generatedBy_gfrcMatrix_eq_sup]
  set V₀ := gfrcClassSubspace n s ⟨0, Nat.succ_pos s⟩
  set Vs := gfrcClassSubspace n s ⟨s, Nat.lt_succ_self s⟩
  have hrel := Submodule.finrank_sup_add_finrank_inf_eq V₀ Vs
  have hV₀ : Module.finrank ℝ V₀ ≤ n / (s + 1) + 1 := (finrank_gfrcClassSubspace_le n s _).trans
    (by rw [card_bcgcClass_of_lt_mod (j := ⟨0, Nat.succ_pos s⟩) (by dsimp; omega)])
  have hVs : Module.finrank ℝ Vs ≤ n / (s + 1) := (finrank_gfrcClassSubspace_le n s _).trans
    (by rw [card_bcgcClass_of_mod_le (j := ⟨s, Nat.lt_succ_self s⟩)
      (Nat.le_of_lt_succ (Nat.mod_lt n (Nat.succ_pos s)))])
  have hInf : 1 ≤ Module.finrank ℝ ↥(V₀ ⊓ Vs) := one_le_finrank_inf_gfrcClassSubspace hs
  omega

/-- Theorem 3.12: When $s < n$, $1 \le n \bmod (s + 1)$, $2 \le s$, and
$n \neq s + 2$, $\mathrm{rank}\,\mathbf{B}_{\mathrm{GFRC}} < \mathrm{rank}\,\mathbf{B}$. -/
theorem rank_gfrcMatrix_lt_rank_bcgcMatrix {n s : ℕ} (hs : s < n) (hr : 1 ≤ n % (s + 1))
    (hs2 : 2 ≤ s) (hne : n ≠ s + 2) : (gfrcMatrix n s).rank < (bcgcMatrix n s).rank := by
  have hle := rank_gfrcMatrix_le hs hr; rw [rank_bcgcMatrix hs]
  have hdm : (n / (s + 1)) * (s + 1) + n % (s + 1) = n := div_mul_add_mod n (s + 1)
  have hℓ : 1 ≤ n / (s + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  by_cases hℓ1 : n / (s + 1) = 1
  · rw [hℓ1, one_mul] at hdm; rw [hℓ1] at hle; omega
  · have hmul : (n / (s + 1) - 1) * 3 ≤ (n / (s + 1) - 1) * (s + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have hexp : (n / (s + 1) - 1) * (s + 1) + (s + 1) = (n / (s + 1)) * (s + 1) := by
      rw [← Nat.add_one_mul, show n / (s + 1) - 1 + 1 = n / (s + 1) by omega]
    omega

/-- Theorem 3.12: $\mathbf{B}$ is not permutation-equivalent to
$\mathbf{B}_{\mathrm{GFRC}}$ when $s < n$, $1 \le r$, $2 \le s$, and $n \neq s + 2$. -/
theorem not_isPermEquivalent_bcgcMatrix_gfrcMatrix {n s : ℕ} (hs : s < n)
    (hr : 1 ≤ n % (s + 1)) (hs2 : 2 ≤ s) (hne : n ≠ s + 2) :
    ¬ IsPermEquivalent (bcgcMatrix n s) (gfrcMatrix n s) :=
  fun hEq ↦ ne_of_gt (rank_gfrcMatrix_lt_rank_bcgcMatrix hs hr hs2 hne) hEq.rank_eq

end RankComparisonAndNonEquivalence

/-! ### Remark 3.13 — Load Distribution, Deviation, and Width -/

section LoadDistribution

/-- Remark 3.13: Total load deviation
$d_s(\mathbf{B}) = \sum_{i \in [n]} \big|\|\mathbf{b}_i\|_0 - (s + 1)\big|$. -/
noncomputable def totalLoadDeviation {n k : ℕ} (s : ℕ) (B : Matrix (Fin n) (Fin k) ℝ) : ℕ :=
  ∑ i : Fin n, ((hammingNorm (B i) : ℤ) - (s + 1 : ℤ)).natAbs
theorem totalLoadDeviation_def {n k : ℕ} (s : ℕ) (B : Matrix (Fin n) (Fin k) ℝ) :
    totalLoadDeviation s B = ∑ i : Fin n, ((hammingNorm (B i) : ℤ) - (s + 1 : ℤ)).natAbs := by rfl

/-- Remark 3.13(1): If $(s + 1) \mid n$ and $s < n$, $d_s(\mathbf{B}) = 0$.
-/
theorem totalLoadDeviation_bcgcMatrix_of_dvd {n s : ℕ} (hdvd : (s + 1) ∣ n) (hs : s < n) :
    totalLoadDeviation s (bcgcMatrix n s) = 0 := by
  rw [totalLoadDeviation_def]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [hammingNorm_bcgcMatrix_row_of_dvd hdvd hs i]; simp

/-- Remark 3.13(2): For $s < n$,
$d_s(\mathbf{B}) = 2r(s + 1 - r)$ where $r = n \bmod (s + 1)$. -/
theorem totalLoadDeviation_bcgcMatrix {n s : ℕ} (hs : s < n) :
    totalLoadDeviation s (bcgcMatrix n s) = 2 * (n % (s + 1)) * (s + 1 - n % (s + 1)) := by
  set r := n % (s + 1); have hr_lt : r < s + 1 := Nat.mod_lt n (Nat.succ_pos s)
  let f : ℕ → ℕ := fun m ↦ if m < n - s - 1 then 0 else if m < n - r then r else s + 1 - r
  have hterm : ∀ i : Fin n, ((hammingNorm (bcgcMatrix n s i) : ℤ) - (s + 1 : ℤ)).natAbs = f i.1 :=
    fun i ↦ by rw [hammingNorm_bcgcMatrix_row, bcgcSupportLen_eq_piecewise hs]; dsimp [f, r]
               split_ifs <;> omega
  rw [totalLoadDeviation_def]; simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range f, show n = (n - s - 1) + (s + 1 - r) + r by omega,
    Finset.sum_range_add, Finset.sum_range_add,
    Finset.sum_eq_zero fun x hx ↦ by simp [f, Finset.mem_range.mp hx],
    Finset.sum_const_nat (m := r) fun x hx ↦ by
      rw [Finset.mem_range] at hx; dsimp [f]; split_ifs <;> omega,
    Finset.sum_const_nat (m := s + 1 - r) fun x hx ↦ by
      rw [Finset.mem_range] at hx; dsimp [f]; split_ifs <;> omega,
    Finset.card_range, Finset.card_range]; ring

theorem hammingNorm_bcgcMatrix_eq_iff_of_mod_pos {n s : ℕ} (hs : s < n)
    (hr : 1 ≤ n % (s + 1)) (i : Fin n) :
    hammingNorm (bcgcMatrix n s i) = s + 1 ↔ i.1 < n - s - 1 := by
  have hr_lt : n % (s + 1) < s + 1 := Nat.mod_lt n (Nat.succ_pos s)
  rw [hammingNorm_bcgcMatrix_row, bcgcSupportLen_eq_piecewise hs]
  split_ifs <;> exact ⟨fun h ↦ by omega, fun h ↦ by omega⟩

theorem card_filter_hammingNorm_bcgcMatrix_eq_of_mod_pos {n s : ℕ} (hs : s < n)
    (hr : 1 ≤ n % (s + 1)) :
    #(Finset.univ.filter (fun i : Fin n ↦ hammingNorm (bcgcMatrix n s i) = s + 1)) = n - s - 1 := by
  symm; rw [← Finset.card_range (n - s - 1)]
  refine Finset.card_bij (fun m hm ↦ (⟨m, by have := Finset.mem_range.mp hm; omega⟩ : Fin n))
    (fun m hm ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (hammingNorm_bcgcMatrix_eq_iff_of_mod_pos hs hr _).mpr (Finset.mem_range.mp hm)⟩)
    (fun _ _ _ _ hEq ↦ congrArg Fin.val hEq)
    (fun i hi ↦ ⟨i.1, Finset.mem_range.mpr ((hammingNorm_bcgcMatrix_eq_iff_of_mod_pos hs hr i).mp
      (Finset.mem_filter.mp hi).2), Fin.ext rfl⟩)

/-- Per-class load deviation of $\mathbf{B}_{\mathrm{GFRC}}$ for $s < n$. -/
theorem sum_bcgcClass_loadDeviation_gfrcMatrix {n s : ℕ} (hs : s < n) (j : Fin (s + 1)) :
    ∑ i ∈ bcgcClass n s j, ((hammingNorm (gfrcMatrix n s i) : ℤ) - (s + 1 : ℤ)).natAbs =
      if j.1 < n % (s + 1) then s + 1 - n % (s + 1) else n % (s + 1) := by
  simp only [hammingNorm_gfrcMatrix hs, gfrcSupportLen_def]
  rw [sum_bcgcClass_mod_div n s j
    (fun j' q ↦ ((gfrcClassSupportLen n s j' q : ℤ) - (s + 1 : ℤ)).natAbs)]
  apply Nat.cast_injective (R := ℤ); rw [Nat.cast_sum]
  have hsum_len : (∑ q ∈ Finset.range #(bcgcClass n s j),
      (gfrcClassSupportLen n s j q : ℤ)) = n := by
    exact_mod_cast sum_gfrcClassSupportLen_eq_n hs j
  have hdivmod : ((n / (s + 1) : ℕ) : ℤ) * ((s : ℤ) + 1) + ((n % (s + 1) : ℕ) : ℤ) = n := by
    exact_mod_cast div_mul_add_mod n (s + 1)
  have hr_lt : n % (s + 1) < s + 1 := Nat.mod_lt n (Nat.succ_pos s)
  by_cases hj : j.1 < n % (s + 1)
  · simp only [hj, ↓reduceIte]
    have ht : ∀ q ∈ Finset.range #(bcgcClass n s j), (((gfrcClassSupportLen n s j q : ℤ) -
        (s + 1 : ℤ)).natAbs : ℤ) = (s + 1 : ℤ) - (gfrcClassSupportLen n s j q : ℤ) :=
      fun q _ ↦ by have := (gfrcClassSupportLen_bounds_of_lt_mod hs hj q).2; omega
    rw [Finset.sum_congr rfl ht, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      hsum_len, card_bcgcClass_of_lt_mod hj, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
      Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]; linarith
  · simp only [hj, ↓reduceIte]
    have ht : ∀ q ∈ Finset.range #(bcgcClass n s j), (((gfrcClassSupportLen n s j q : ℤ) -
        (s + 1 : ℤ)).natAbs : ℤ) = (gfrcClassSupportLen n s j q : ℤ) - (s + 1 : ℤ) :=
      fun q _ ↦ by have := add_one_le_gfrcClassSupportLen_of_mod_le hs (Nat.not_lt.mp hj) q; omega
    rw [Finset.sum_congr rfl ht, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      hsum_len, card_bcgcClass_of_mod_le (Nat.not_lt.mp hj), nsmul_eq_mul]; linarith

/-- Remark 3.13(2): For $s < n$,
$d_s(\mathbf{B}_{\mathrm{GFRC}}) = 2r(s + 1 - r)$. -/
theorem totalLoadDeviation_gfrcMatrix {n s : ℕ} (hs : s < n) :
    totalLoadDeviation s (gfrcMatrix n s) = 2 * (n % (s + 1)) * (s + 1 - n % (s + 1)) := by
  set r := n % (s + 1); have hr_lt : r < s + 1 := Nat.mod_lt n (Nat.succ_pos s)
  have hDisj : ((Finset.univ : Finset (Fin (s + 1))) : Set (Fin (s + 1))).PairwiseDisjoint
      (bcgcClass n s) := by simpa using pairwiseDisjoint_bcgcClass n s
  rw [totalLoadDeviation_def, ← biUnion_bcgcClass_eq_univ n s, Finset.sum_biUnion hDisj]
  simp_rw [sum_bcgcClass_loadDeviation_gfrcMatrix hs]
  let g : ℕ → ℕ := fun m ↦ if m < r then s + 1 - r else r
  change ∑ j : Fin (s + 1), g j.1 = 2 * r * (s + 1 - r)
  have hsplit : Finset.range (s + 1) = Finset.range (r + (s + 1 - r)) := by congr 1; omega
  rw [Fin.sum_univ_eq_sum_range g, hsplit, Finset.sum_range_add,
    Finset.sum_const_nat (m := s + 1 - r) fun x hx ↦ by simp [g, Finset.mem_range.mp hx],
    Finset.sum_const_nat (m := r) fun x _ ↦ by simp [g, show ¬ (r + x < r) by omega],
    Finset.card_range, Finset.card_range]; ring

theorem totalLoadDeviation_bcgcMatrix_eq_totalLoadDeviation_gfrcMatrix {n s : ℕ} (hs : s < n) :
    totalLoadDeviation s (bcgcMatrix n s) = totalLoadDeviation s (gfrcMatrix n s) := by
  rw [totalLoadDeviation_bcgcMatrix hs, totalLoadDeviation_gfrcMatrix hs]

theorem exists_hammingNorm_bcgcMatrix_eq_mod_of_mod_pos {n s : ℕ} (hs : s < n)
    (hr : 1 ≤ n % (s + 1)) : ∃ i : Fin n, hammingNorm (bcgcMatrix n s i) = n % (s + 1) :=
  ⟨⟨n - 1, by omega⟩, by
    rw [hammingNorm_bcgcMatrix_row, bcgcSupportLen_of_ge hs (i := ⟨n - 1, _⟩) (by dsimp; omega)]⟩

theorem exists_hammingNorm_bcgcMatrix_eq_add_mod {n s : ℕ} (hs : s < n) :
    ∃ i : Fin n, hammingNorm (bcgcMatrix n s i) = s + 1 + n % (s + 1) := by
  have hr_lt : n % (s + 1) < s + 1 := Nat.mod_lt n (Nat.succ_pos s)
  exact ⟨⟨n - s - 1, by omega⟩, by rw [hammingNorm_bcgcMatrix_row,
    bcgcSupportLen_of_ge_of_lt (i := ⟨n - s - 1, _⟩) (by dsimp; omega) (by dsimp; omega)]⟩

/-- Remark 3.13(2) (`\label{rem:loads}`, BCGC load interval): For $s < n$ and $1 \le r$,
every BCGC load lies in $[r, s + 1 + r]$ and both endpoints are attained. -/
theorem bcgcSupportLen_mem_Icc_of_mod_pos {n s : ℕ} (hs : s < n) (hr : 1 ≤ n % (s + 1)) :
    (∀ i : Fin n, n % (s + 1) ≤ bcgcSupportLen n s i ∧
      bcgcSupportLen n s i ≤ s + 1 + n % (s + 1)) ∧
    (∃ i : Fin n, hammingNorm (bcgcMatrix n s i) = n % (s + 1)) ∧
    (∃ i : Fin n, hammingNorm (bcgcMatrix n s i) = s + 1 + n % (s + 1)) := by
  have hr_lt : n % (s + 1) < s + 1 := Nat.mod_lt n (Nat.succ_pos s)
  refine ⟨fun i ↦ ?_, exists_hammingNorm_bcgcMatrix_eq_mod_of_mod_pos hs hr,
    exists_hammingNorm_bcgcMatrix_eq_add_mod hs⟩
  rw [bcgcSupportLen_eq_piecewise hs]; split_ifs <;> omega

/-- Remark 3.13(2) (`\label{rem:loads}`, GFRC load interval): Every GFRC support length lies in
$[\lfloor n / (\ell + 1) \rfloor, \lceil n / \ell \rceil]$. -/
theorem gfrcSupportLen_mem_floor_ceil {n s : ℕ} (hs : s < n) (i : Fin n) :
    let ℓ := n / (s + 1)
    n / (ℓ + 1) ≤ gfrcSupportLen n s i ∧ gfrcSupportLen n s i ≤ (n + ℓ - 1) / ℓ := by
  intro ℓ; have hℓ : 1 ≤ ℓ := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hdm1 : (n / (ℓ + 1)) * (ℓ + 1) + n % (ℓ + 1) = n := div_mul_add_mod n (ℓ + 1)
  have hdm2 : (n / ℓ) * ℓ + n % ℓ = n := div_mul_add_mod n ℓ
  have hlam_mul : (n / (ℓ + 1)) * ℓ ≤ n := le_trans
    (Nat.mul_le_mul_left _ (Nat.le_succ ℓ)) (Nat.div_mul_le_self n (ℓ + 1))
  have hlam_le : n / (ℓ + 1) ≤ n / ℓ := (Nat.le_div_iff_mul_le hℓ).mpr hlam_mul
  rw [gfrcSupportLen_def, gfrcClassSupportLen_def]
  change (n / (ℓ + 1) ≤ if i.1 % (s + 1) < n % (s + 1) then
      if i.1 / (s + 1) < n % (ℓ + 1) then n / (ℓ + 1) + 1 else n / (ℓ + 1)
    else if i.1 / (s + 1) < n % ℓ then n / ℓ + 1 else n / ℓ) ∧
    (if i.1 % (s + 1) < n % (s + 1) then
      if i.1 / (s + 1) < n % (ℓ + 1) then n / (ℓ + 1) + 1 else n / (ℓ + 1)
    else if i.1 / (s + 1) < n % ℓ then n / ℓ + 1 else n / ℓ) ≤ (n + ℓ - 1) / ℓ
  split_ifs with hj hq1 hq2
  · refine ⟨Nat.le_succ _, (Nat.le_div_iff_mul_le hℓ).mpr ?_⟩
    have hm : 1 ≤ n % (ℓ + 1) := Nat.lt_of_le_of_lt (Nat.zero_le _) hq1
    have h2 : (n / (ℓ + 1)) * ℓ ≤ (n / (ℓ + 1)) * (ℓ + 1) := Nat.mul_le_mul_left _ (Nat.le_succ ℓ)
    rw [Nat.add_one_mul]; omega
  · exact ⟨le_rfl, (Nat.le_div_iff_mul_le hℓ).mpr (by omega)⟩
  · refine ⟨le_trans hlam_le (Nat.le_succ _), (Nat.le_div_iff_mul_le hℓ).mpr ?_⟩
    have hm : 1 ≤ n % ℓ := Nat.lt_of_le_of_lt (Nat.zero_le _) hq2
    rw [Nat.add_one_mul]; omega
  · exact ⟨hlam_le, Nat.div_le_div_right (by omega)⟩

theorem hammingNorm_gfrcMatrix_mem_floor_ceil {n s : ℕ} (hs : s < n) (i : Fin n) :
    let ℓ := n / (s + 1)
    n / (ℓ + 1) ≤ hammingNorm (gfrcMatrix n s i) ∧
      hammingNorm (gfrcMatrix n s i) ≤ (n + ℓ - 1) / ℓ := by
  rw [hammingNorm_gfrcMatrix hs]; exact gfrcSupportLen_mem_floor_ceil hs i

/-- Remark 3.13(2) (`\label{rem:loads}`, GFRC endpoints attained). -/
theorem exists_hammingNorm_gfrcMatrix_endpoints_of_mod_pos {n s : ℕ} (hs : s < n)
    (hr : 1 ≤ n % (s + 1)) :
    let ℓ := n / (s + 1)
    (∃ i : Fin n, hammingNorm (gfrcMatrix n s i) = n / (ℓ + 1)) ∧
    (∃ i : Fin n, hammingNorm (gfrcMatrix n s i) = (n + ℓ - 1) / ℓ) := by
  intro ℓ; have hℓ : 1 ≤ ℓ := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hdivmod : ℓ * (s + 1) + n % (s + 1) = n := div_mul_add_mod n (s + 1)
  have hr_lt : n % (s + 1) < s + 1 := Nat.mod_lt n (Nat.succ_pos s)
  constructor
  · refine ⟨⟨ℓ * (s + 1), by omega⟩, ?_⟩
    have hnot : ¬ (ℓ < n % (ℓ + 1)) := Nat.not_lt.mpr (Nat.le_of_lt_succ (Nat.mod_lt n (by omega)))
    rw [hammingNorm_gfrcMatrix hs, gfrcSupportLen_def, gfrcClassSupportLen_def]
    simp only [Nat.mul_mod_left, Nat.mul_div_cancel _ (by omega : 0 < s + 1),
      show 0 < n % (s + 1) by omega, ↓reduceIte]
    change (if ℓ < n % (ℓ + 1) then n / (ℓ + 1) + 1 else n / (ℓ + 1)) = n / (ℓ + 1); simp [hnot]
  · refine ⟨⟨s, hs⟩, ?_⟩
    rw [hammingNorm_gfrcMatrix hs, gfrcSupportLen_def, gfrcClassSupportLen_def]
    simp only [Nat.mod_eq_of_lt (Nat.lt_succ_self s), Nat.div_eq_of_lt (Nat.lt_succ_self s),
      Nat.not_lt.mpr (Nat.le_of_lt_succ hr_lt), ↓reduceIte]
    change (if 0 < n % ℓ then n / ℓ + 1 else n / ℓ) = (n + ℓ - 1) / ℓ
    have hdm : (n / ℓ) * ℓ + n % ℓ = n := div_mul_add_mod n ℓ
    have hmlt : n % ℓ < ℓ := Nat.mod_lt n hℓ
    split_ifs with hup
    · have hn : n + ℓ - 1 = (n / ℓ + 1) * ℓ + (n % ℓ - 1) := by rw [Nat.add_one_mul]; omega
      rw [hn, mul_comm _ ℓ, Nat.mul_add_div hℓ, Nat.div_eq_of_lt (by omega : n % ℓ - 1 < ℓ)]
    · have hu0 : n % ℓ = 0 := Nat.le_zero.mp (Nat.not_lt.mp hup)
      have hn : n + ℓ - 1 = (n / ℓ) * ℓ + (ℓ - 1) := by omega
      rw [hn, mul_comm _ ℓ, Nat.mul_add_div hℓ, Nat.div_eq_of_lt (by omega : ℓ - 1 < ℓ), add_zero]

/-- Remark 3.13(2) (`\label{rem:loads}`, load-range inclusion):
$[\lfloor n / (\ell + 1) \rfloor, \lceil n / \ell \rceil] \subseteq [r, s + 1 + r]$. -/
theorem gfrc_loadRange_subset_bcgc {n s : ℕ} (hs : s < n) :
    let ℓ := n / (s + 1)
    n % (s + 1) ≤ n / (ℓ + 1) ∧ (n + ℓ - 1) / ℓ ≤ s + 1 + n % (s + 1) := by
  intro ℓ; have hdivmod : ℓ * (s + 1) + n % (s + 1) = n := div_mul_add_mod n (s + 1)
  have hr_lt : n % (s + 1) < s + 1 := Nat.mod_lt n (Nat.succ_pos s)
  have hℓ : 1 ≤ ℓ := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hr_mul : (n % (s + 1)) * ℓ ≤ s * ℓ := Nat.mul_le_mul_right ℓ (by omega)
  have hup_mul : n % (s + 1) ≤ n % (s + 1) * ℓ := Nat.le_mul_of_pos_right _ hℓ
  refine ⟨(Nat.le_div_iff_mul_le (Nat.succ_pos ℓ)).mpr (by rw [Nat.mul_add_one]; nlinarith), ?_⟩
  rw [Nat.div_le_iff_le_mul_add_pred hℓ]
  calc n + ℓ - 1 = ℓ * (s + 1) + n % (s + 1) + ℓ - 1 := by rw [hdivmod]
    _ ≤ ℓ * (s + 1) + n % (s + 1) * ℓ + (ℓ - 1) := by omega
    _ = ℓ * (s + 1 + n % (s + 1)) + (ℓ - 1) := by ring

/-- Remark 3.13(2) (`\label{rem:loads}`, strict width comparison): For $s < n$ and $1 \le r$,
GFRC's load-range width is strictly smaller than $s + 1$ when $r < s$ or
$(\ell \ge 2 \wedge r \ge 2)$. -/
theorem gfrc_loadRange_width_lt_bcgc {n s : ℕ} (hs : s < n) (hr : 1 ≤ n % (s + 1))
    (hwide : n % (s + 1) < s ∨ (2 ≤ n / (s + 1) ∧ 2 ≤ n % (s + 1))) :
    let ℓ := n / (s + 1)
    (n + ℓ - 1) / ℓ - n / (ℓ + 1) < s + 1 := by
  intro ℓ; have hdivmod : ℓ * (s + 1) + n % (s + 1) = n := div_mul_add_mod n (s + 1)
  have hℓ : 1 ≤ ℓ := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  rcases gfrc_loadRange_subset_bcgc hs with ⟨hlow, hup⟩
  have hlow' : n % (s + 1) ≤ n / (ℓ + 1) := hlow
  have hup' : (n + ℓ - 1) / ℓ ≤ s + 1 + n % (s + 1) := hup
  rcases hwide with hrs | ⟨hℓ2, hr2⟩
  · have hr_lt : n % (s + 1) + 1 ≤ n / (ℓ + 1) := (Nat.le_div_iff_mul_le (Nat.succ_pos ℓ)).mpr
      (by have := Nat.mul_le_mul_right ℓ hrs; rw [Nat.mul_add_one]; nlinarith)
    omega
  · have hup_lt : (n + ℓ - 1) / ℓ < s + 1 + n % (s + 1) := (Nat.div_lt_iff_lt_mul hℓ).mpr (by
      have hprod : 1 ≤ (n % (s + 1) - 1) * (ℓ - 1) :=
        Nat.mul_le_mul (by omega : 1 ≤ n % (s + 1) - 1) (by omega : 1 ≤ ℓ - 1)
      have hexp : (n % (s + 1) - 1) * (ℓ - 1) + (n % (s + 1) + ℓ - 1) = n % (s + 1) * ℓ := by
        zify [hr, hℓ, show 1 ≤ n % (s + 1) + ℓ by omega]; ring
      rw [add_mul, mul_comm (s + 1) ℓ]; omega)
    omega

/-- Corner cases of Remark 3.13(2) ($r = s$ and ($\ell = 1$ or $r = 1$)) attain width $s + 1$. -/
theorem gfrc_loadRange_width_eq_bcgc_of_corner {n s : ℕ} (hs : s < n) (hr : 1 ≤ n % (s + 1))
    (hrs : n % (s + 1) = s) (hcorner : n / (s + 1) = 1 ∨ n % (s + 1) = 1) :
    let ℓ := n / (s + 1)
    (n + ℓ - 1) / ℓ - n / (ℓ + 1) = s + 1 := by
  intro ℓ; have hdivmod : ℓ * (s + 1) + n % (s + 1) = n := div_mul_add_mod n (s + 1)
  rcases hcorner with hℓ1 | hr1
  · have hn : n = 2 * s + 1 := by rw [show ℓ = 1 from hℓ1, one_mul, hrs] at hdivmod; omega
    have hlow : n / (ℓ + 1) = s := by rw [show ℓ = 1 from hℓ1, hn, show 1 + 1 = 2 by rfl]; omega
    have hup : (n + ℓ - 1) / ℓ = 2 * s + 1 := by rw [show ℓ = 1 from hℓ1, hn]; simp
    omega
  · have hs1 : s = 1 := by omega
    have hℓ : 1 ≤ ℓ := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hn : n = 2 * ℓ + 1 := by rw [hr1, hs1] at hdivmod; omega
    have hlow : n / (ℓ + 1) = 1 := by rw [hn]; exact Nat.div_eq_of_lt_le (by omega) (by omega)
    have hup : (n + ℓ - 1) / ℓ = 3 := by
      rw [hn, show 2 * ℓ + 1 + ℓ - 1 = 3 * ℓ by omega, Nat.mul_div_left 3 hℓ]
    omega

end LoadDistribution

end Papers.arxiv_2610_20087
