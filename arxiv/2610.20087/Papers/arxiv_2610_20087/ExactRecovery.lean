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

public import Papers.arxiv_2610_20087.BCGCEncoding

import Mathlib.Tactic

/-!
# Exact Recovery Characterization, Online Decoding Algorithm, and Recovering Set Counts

This module formalizes Theorem 3.6, Equation `\label{eq:nd-succ}`,
Algorithm 1, and Remark 3.9 from Section 3.1 of Hassan Ou-azzou, Imad Kissami, and El Houcine
Bergou, *Binary Cyclic
Gradient Coding: Exact Recovery and Robustness to Compression* (`arXiv:2610.20087v2`,
`main.tex`).

## Main declarations

- **Theorem 3.6 and Eq. `\eqref{eq:nd-succ}`**:
  `Papers.arxiv_2610_20087.binaryRecoveringSets`, `Papers.arxiv_2610_20087.bcgcNextWorker`,
  `Papers.arxiv_2610_20087.bcgcNextWorker_mem_of_sum_bcgcMatrix_eq_onesVec`,
  `Papers.arxiv_2610_20087.sum_bcgcMatrix_eq_onesVec_iff_exists_eq_bcgcClass`,
  `Papers.arxiv_2610_20087.isFinsetPartition_bcgcSupport_iff_exists_eq_bcgcClass`,
  `Papers.arxiv_2610_20087.mem_binaryRecoveringSets_bcgcMatrix_iff`,
  `Papers.arxiv_2610_20087.bcgc_exact_recovery_of_card_ge`,
  `Papers.arxiv_2610_20087.workersHoldingChunk`,
  `Papers.arxiv_2610_20087.not_exists_decoder_bcgcMatrix_of_card_lt`,
  `Papers.arxiv_2610_20087.not_satisfiesBSpan_bcgcMatrix_succ`,
  `Papers.arxiv_2610_20087.canRecoverAtSize_bcgcMatrix`,
  `Papers.arxiv_2610_20087.not_canRecoverAtSize_bcgcMatrix_of_lt`,
  `Papers.arxiv_2610_20087.isExactRecoveryThreshold_bcgcMatrix`.
- **Algorithm 1**: `Papers.arxiv_2610_20087.classArrivalCount`,
  `Papers.arxiv_2610_20087.isClassComplete`, `Papers.arxiv_2610_20087.decodeCompleteClass`,
  `Papers.arxiv_2610_20087.onlineDecodeBCGC`,
  `Papers.arxiv_2610_20087.decodeCompleteClass_spec`,
  `Papers.arxiv_2610_20087.isSome_decodeCompleteClass`,
  `Papers.arxiv_2610_20087.sum_encodedGrad_decodeCompleteClass_eq_fullGrad`,
  `Papers.arxiv_2610_20087.onlineDecodeBCGC_eq_some_fullGrad`.
- **Remark 3.9**: `Papers.arxiv_2610_20087.bcgcClass_injective`,
  `Papers.arxiv_2610_20087.binaryRecoveringSets_bcgcMatrix`,
  `Papers.arxiv_2610_20087.card_binaryRecoveringSets_bcgcMatrix`,
  `Papers.arxiv_2610_20087.frcDiagBlock`,
  `Papers.arxiv_2610_20087.mem_binaryRecoveringSets_frcPermMatrix_iff`,
  `Papers.arxiv_2610_20087.card_binaryRecoveringSets_frcPermMatrix`,
  `Papers.arxiv_2610_20087.card_binaryRecoveringSets_bcgcMatrix_lt_frcPermMatrix`.

## Source correspondence

- Section 3.1: Theorem 3.6, Equation
  `\label{eq:nd-succ}`, Algorithm 1, and Remark 3.9.

## Formalization Notes

None.
-/

public section

open scoped Finset Matrix

namespace Papers.arxiv_2610_20087

/-! ### Theorem 3.6: Characterization of Binary Recovering Sets and Recovery Threshold -/

section ExactRecoveryCharacterization

variable {V : Type*}

/-- The family of binary recovering worker sets
$\{R \subseteq [n] \mid \sum_{i \in R} \mathbf{b}_i = \mathbf{1}_{1 \times k}\}$ of an encoding
matrix $\mathbf{B} \in \mathbb{R}^{n \times k}$. -/
noncomputable def binaryRecoveringSets {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℝ) :
    Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun R : Finset (Fin n) ↦ ∑ i ∈ R, B i = onesVec k)

theorem binaryRecoveringSets_def {n k : ℕ} (B : Matrix (Fin n) (Fin k) ℝ) :
    binaryRecoveringSets B =
      Finset.univ.filter (fun R : Finset (Fin n) ↦ ∑ i ∈ R, B i = onesVec k) := by rfl

@[simp, grind =]
theorem mem_binaryRecoveringSets_iff {n k : ℕ} {B : Matrix (Fin n) (Fin k) ℝ}
    {R : Finset (Fin n)} :
    R ∈ binaryRecoveringSets B ↔ ∑ i ∈ R, B i = onesVec k := by simp [binaryRecoveringSets]

/-- The cyclic successor worker $(a + L_a) \bmod n \in [n]$ of worker $a \in [n]$ in the BCGC
scheme. -/
def bcgcNextWorker (n s : ℕ) (a : Fin n) : Fin n :=
  ⟨(a.1 + bcgcSupportLen n s a) % n, Nat.mod_lt _ (Nat.zero_le a.1 |>.trans_lt a.2)⟩

theorem bcgcNextWorker_def (n s : ℕ) (a : Fin n) :
    bcgcNextWorker n s a =
      ⟨(a.1 + bcgcSupportLen n s a) % n, Nat.mod_lt _ (Nat.zero_le a.1 |>.trans_lt a.2)⟩ := by
  rfl

@[simp, grind =]
theorem bcgcNextWorker_val (n s : ℕ) (a : Fin n) :
    (bcgcNextWorker n s a).1 = (a.1 + bcgcSupportLen n s a) % n := by rfl

/-- For a non-final worker $a \in K_j$ ($a + (s + 1) < n$), the cyclic successor is
$a + L_a = a + (s + 1)$. -/
theorem bcgcNextWorker_val_of_add_lt {n s : ℕ} {a : Fin n} (h : a.1 + (s + 1) < n) :
    (bcgcNextWorker n s a).1 = a.1 + (s + 1) := by
  rw [bcgcNextWorker_val, bcgcSupportLen_eq_ite_add_lt]; simp [h, Nat.mod_eq_of_lt h]

/-- For the final worker $a \in K_j$ ($a + (s + 1) \ge n$), the cyclic successor wraps around
modulo $n$ to the first worker $j$ of class $K_j$. -/
theorem bcgcNextWorker_val_of_not_add_lt {n s : ℕ} {j : Fin (s + 1)} {a : Fin n}
    (ha : a ∈ bcgcClass n s j) (h : ¬ (a.1 + (s + 1) < n)) :
    (bcgcNextWorker n s a).1 = j.1 := by
  rw [mem_bcgcClass_iff] at ha
  have ha_eq : a.1 = j.1 + (a.1 / (s + 1)) * (s + 1) := by
    rw [← ha, add_comm, mul_comm, Nat.div_add_mod]
  have hmul_le : (a.1 / (s + 1)) * (s + 1) ≤ n := by have := a.2; omega
  have hj_lt : j.1 < n := by have := a.2; omega
  rw [bcgcNextWorker_val, bcgcSupportLen_eq_ite_add_lt]; simp only [h, ↓reduceIte]
  rw [show a.1 + (n - (a.1 / (s + 1)) * (s + 1)) = j.1 + n by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt hj_lt]

/-- The cyclic successor map `bcgcNextWorker n s` preserves every congruence class $K_j$. -/
theorem bcgcNextWorker_mem_bcgcClass {n s : ℕ} {j : Fin (s + 1)} {a : Fin n}
    (ha : a ∈ bcgcClass n s j) : bcgcNextWorker n s a ∈ bcgcClass n s j := by
  rw [mem_bcgcClass_iff]
  by_cases h : a.1 + (s + 1) < n
  · rw [bcgcNextWorker_val_of_add_lt h, Nat.add_mod_right]; exact mem_bcgcClass_iff.mp ha
  · rw [bcgcNextWorker_val_of_not_add_lt ha h, Nat.mod_eq_of_lt j.2]

private lemma first_worker_mem_of_closed_bcgcNextWorker {n s : ℕ} {j : Fin (s + 1)}
    (hj_lt : j.1 < n) {R : Finset (Fin n)} (hclosed : ∀ x ∈ R, bcgcNextWorker n s x ∈ R) :
    ∀ k : ℕ, ∀ a : Fin n, n - a.1 ≤ k → a ∈ R → a ∈ bcgcClass n s j →
      (⟨j.1, hj_lt⟩ : Fin n) ∈ R
  | 0, a, hk, _, _ => by have := a.2; omega
  | k + 1, a, hk, haR, haK => by
    by_cases h : a.1 + (s + 1) < n
    · have ha'_val := bcgcNextWorker_val_of_add_lt h
      exact first_worker_mem_of_closed_bcgcNextWorker hj_lt hclosed k (bcgcNextWorker n s a)
        (by omega) (hclosed a haR) (bcgcNextWorker_mem_bcgcClass haK)
    · have hEq : bcgcNextWorker n s a = ⟨j.1, hj_lt⟩ :=
        Fin.ext (bcgcNextWorker_val_of_not_add_lt haK h)
      exact hEq ▸ hclosed a haR

private lemma classWorker_mem_of_closed_bcgcNextWorker {n s : ℕ} {j : Fin (s + 1)}
    {R : Finset (Fin n)} (hclosed : ∀ x ∈ R, bcgcNextWorker n s x ∈ R)
    (hj_lt : j.1 < n) (hjR : (⟨j.1, hj_lt⟩ : Fin n) ∈ R) :
    ∀ q : ℕ, ∀ hq : j.1 + q * (s + 1) < n, (⟨j.1 + q * (s + 1), hq⟩ : Fin n) ∈ R
  | 0, hq => (show (⟨j.1 + 0 * (s + 1), hq⟩ : Fin n) = ⟨j.1, hj_lt⟩ from by ext; simp) ▸ hjR
  | q + 1, hq => by
    have hq_prev : j.1 + q * (s + 1) < n := by rw [Nat.add_one_mul] at hq; omega
    let prev : Fin n := ⟨j.1 + q * (s + 1), hq_prev⟩
    have hadd_lt : prev.1 + (s + 1) < n := by dsimp [prev]; rw [Nat.add_one_mul] at hq; omega
    have hEq : bcgcNextWorker n s prev = ⟨j.1 + (q + 1) * (s + 1), hq⟩ := by
      ext; rw [bcgcNextWorker_val_of_add_lt hadd_lt]; dsimp [prev]; rw [Nat.add_one_mul]; omega
    exact hEq ▸ hclosed prev (classWorker_mem_of_closed_bcgcNextWorker hclosed hj_lt hjR q hq_prev)

/-- Iterating the cyclic successor map `bcgcNextWorker n s` from any worker $a \in R \cap K_j$
inside a successor-closed set $R \subseteq [n]$ covers the entire class $K_j$. -/
theorem bcgcClass_subset_of_closed_bcgcNextWorker {n s : ℕ}
    {j : Fin (s + 1)} {R : Finset (Fin n)} {a : Fin n}
    (haR : a ∈ R) (haK : a ∈ bcgcClass n s j)
    (hclosed : ∀ x ∈ R, bcgcNextWorker n s x ∈ R) : bcgcClass n s j ⊆ R := by
  have hj_lt : j.1 < n := by
    have hmod := Nat.mod_le a.1 (s + 1)
    rw [mem_bcgcClass_iff.mp haK] at hmod; exact lt_of_le_of_lt hmod a.2
  have hjR := first_worker_mem_of_closed_bcgcNextWorker hj_lt hclosed (n - a.1) a le_rfl haR haK
  intro i hi
  rw [mem_bcgcClass_iff] at hi
  have hi_eq : i.1 = j.1 + (i.1 / (s + 1)) * (s + 1) := by
    rw [← hi, add_comm, mul_comm, Nat.div_add_mod]
  have hi_lt : j.1 + (i.1 / (s + 1)) * (s + 1) < n := hi_eq ▸ i.2
  exact (show (⟨j.1 + (i.1 / (s + 1)) * (s + 1), hi_lt⟩ : Fin n) = i from Fin.ext hi_eq.symm) ▸
    classWorker_mem_of_closed_bcgcNextWorker hclosed hj_lt hjR (i.1 / (s + 1)) hi_lt

private lemma eq_of_succ_mod_eq {n x y : ℕ} (hx : x < n) (hy : y < n)
    (h : (x + 1) % n = (y + 1) % n) : x = y := by
  by_cases hx1 : x + 1 < n <;> by_cases hy1 : y + 1 < n
  · rw [Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hy1] at h; omega
  · rw [Nat.mod_eq_of_lt hx1, show y + 1 = n by omega, Nat.mod_self] at h; omega
  · rw [show x + 1 = n by omega, Nat.mod_self, Nat.mod_eq_of_lt hy1] at h; omega
  · omega

/-- Equation `\eqref{eq:nd-succ}`: If $R \subseteq [n]$ satisfies
$\sum_{i \in R} \mathbf{b}_i = \mathbf{1}_{1 \times n}$, then $a \in R$ implies
$(a + L_a) \bmod n \in R$. -/
theorem bcgcNextWorker_mem_of_sum_bcgcMatrix_eq_onesVec {n s : ℕ}
    {R : Finset (Fin n)} (hR : ∑ i ∈ R, bcgcMatrix n s i = onesVec n)
    {a : Fin n} (ha : a ∈ R) : bcgcNextWorker n s a ∈ R := by
  obtain ⟨_, hDisj, hUnion⟩ :=
    isFinsetPartition_iff.mp ((sum_bcgcMatrix_eq_onesVec_iff_isFinsetPartition n s R).mp hR)
  set L := bcgcSupportLen n s a
  have hL_pos := bcgcSupportLen_pos n s a
  have hL_le := bcgcSupportLen_le_n n s a
  have hn_pos : 0 < n := Nat.zero_lt_of_lt a.2
  by_cases hLn : L = n
  · have hEq : bcgcNextWorker n s a = a := by
      ext; change (a.1 + L) % n = a.1; rw [hLn, Nat.add_mod_right, Nat.mod_eq_of_lt a.2]
    rwa [hEq]
  · have hL_lt : L < n := lt_of_le_of_ne hL_le hLn
    let l := bcgcNextWorker n s a
    rcases Finset.mem_biUnion.mp (hUnion.symm ▸ Finset.mem_univ l) with ⟨i, hiR, hli⟩
    rw [bcgcSupport_def, Finset.mem_image] at hli
    rcases hli with ⟨t, ht, htl⟩
    rw [Finset.mem_range] at ht
    by_cases ht0 : t = 0
    · have hi_eq : bcgcNextWorker n s a = i := by
        ext; have hval : (i.1 + t) % n = l.1 := congrArg Fin.val htl
        rw [ht0, add_zero, Nat.mod_eq_of_lt i.2] at hval; exact hval.symm
      rwa [hi_eq]
    · exfalso
      let p : Fin n := ⟨(a.1 + (L - 1)) % n, Nat.mod_lt _ hn_pos⟩
      let q : Fin n := ⟨(i.1 + (t - 1)) % n, Nat.mod_lt _ hn_pos⟩
      have hp_a : p ∈ bcgcSupport n s a := by
        rw [bcgcSupport_def, Finset.mem_image]; exact ⟨L - 1, Finset.mem_range.mpr (by omega), rfl⟩
      have hq_i : q ∈ bcgcSupport n s i := by
        rw [bcgcSupport_def, Finset.mem_image]; exact ⟨t - 1, Finset.mem_range.mpr (by omega), rfl⟩
      have hqp_succ : (q.1 + 1) % n = (p.1 + 1) % n := by
        dsimp [q, p]
        rw [Nat.mod_add_mod, Nat.mod_add_mod, show i.1 + (t - 1) + 1 = i.1 + t by omega,
          show a.1 + (L - 1) + 1 = a.1 + L by omega]
        exact congrArg Fin.val htl
      have hp_i : p ∈ bcgcSupport n s i := Fin.ext (eq_of_succ_mod_eq q.2 p.2 hqp_succ) ▸ hq_i
      have hia : i = a := by
        by_contra hne; exact Finset.disjoint_left.mp (hDisj hiR ha hne) hp_i hp_a
      subst hia
      have hl_a : l ∈ bcgcSupport n s i := by
        rw [bcgcSupport_def, Finset.mem_image]; exact ⟨t, Finset.mem_range.mpr ht, htl⟩
      rw [mem_bcgcSupport_iff_sub_mod_lt] at hl_a
      have hsub : (l.1 + n - i.1) % n = L := by
        change ((i.1 + L) % n + n - i.1) % n = L
        by_cases hlt : i.1 + L < n
        · rw [Nat.mod_eq_of_lt hlt, show i.1 + L + n - i.1 = L + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hL_lt]
        · have hsub_lt : i.1 + L - n < n := by have := i.2; omega
          have hmod : (i.1 + L) % n = i.1 + L - n := by
            conv_lhs => rw [show i.1 + L = n + (i.1 + L - n) by omega]
            rw [Nat.add_mod_left, Nat.mod_eq_of_lt hsub_lt]
          rw [hmod, show i.1 + L - n + n - i.1 = L by omega, Nat.mod_eq_of_lt hL_lt]
      change (l.1 + n - i.1) % n < L at hl_a; omega

/-- Theorem 3.6(1) (`\label{thm:char}`, row-sum characterization): When $s < n$, for any subset of
workers $R \subseteq [n]$, $\sum_{i \in R} \mathbf{b}_i = \mathbf{1}_{1 \times n}$ over
$\mathbb{R}$ if and only if $R = K_j$ for some $j \in \{0, \ldots, s\}$. -/
theorem sum_bcgcMatrix_eq_onesVec_iff_exists_eq_bcgcClass {n s : ℕ} (hs : s < n)
    (R : Finset (Fin n)) :
    ∑ i ∈ R, bcgcMatrix n s i = onesVec n ↔ ∃ j : Fin (s + 1), R = bcgcClass n s j := by
  constructor
  · intro hR
    obtain ⟨_, hDisj, hUnion⟩ :=
      isFinsetPartition_iff.mp ((sum_bcgcMatrix_eq_onesVec_iff_isFinsetPartition n s R).mp hR)
    rcases Finset.mem_biUnion.mp (hUnion.symm ▸ Finset.mem_univ (⟨0, by omega⟩ : Fin n)) with
      ⟨a, haR, _⟩
    let j : Fin (s + 1) := ⟨a.1 % (s + 1), Nat.mod_lt _ (Nat.succ_pos s)⟩
    have hsub : bcgcClass n s j ⊆ R := bcgcClass_subset_of_closed_bcgcNextWorker haR
      (mem_bcgcClass_iff.mpr rfl) fun x hx ↦ bcgcNextWorker_mem_of_sum_bcgcMatrix_eq_onesVec hR hx
    refine ⟨j, Finset.Subset.antisymm (fun x hxR ↦ ?_) hsub⟩
    obtain ⟨l, hlx⟩ := bcgcSupport_nonempty n s x
    obtain ⟨y, ⟨hyK, hly⟩, _⟩ := existsUnique_mem_bcgcClass_mem_bcgcSupport hs j l
    have hxy : x = y := by
      by_contra hne; exact Finset.disjoint_left.mp (hDisj hxR (hsub hyK) hne) hlx hly
    exact hxy ▸ hyK
  · rintro ⟨j, rfl⟩; exact sum_bcgcClass_bcgcMatrix_eq_onesVec hs j

/-- Theorem 3.6(1) (`\label{thm:char}`, support-partition characterization): When $s < n$, for any
subset of workers $R \subseteq [n]$, $\{S_i \mid i \in R\}$ is a partition of $[n]$ if and only if
$R = K_j$ for some $j \in \{0, \ldots, s\}$. -/
theorem isFinsetPartition_bcgcSupport_iff_exists_eq_bcgcClass {n s : ℕ} (hs : s < n)
    (R : Finset (Fin n)) :
    IsFinsetPartition Finset.univ R (bcgcSupport n s) ↔ ∃ j : Fin (s + 1), R = bcgcClass n s j := by
  rw [← sum_bcgcMatrix_eq_onesVec_iff_isFinsetPartition,
    sum_bcgcMatrix_eq_onesVec_iff_exists_eq_bcgcClass hs]

/-- Theorem 3.6(1) (`\label{thm:char}`, binary recovering set characterization): When $s < n$, the
binary recovering sets of the BCGC encoding matrix $\mathbf{B}$ are precisely the $s + 1$
congruence classes $K_0, \ldots, K_s$. -/
theorem mem_binaryRecoveringSets_bcgcMatrix_iff {n s : ℕ} (hs : s < n) {R : Finset (Fin n)} :
    R ∈ binaryRecoveringSets (bcgcMatrix n s) ↔ ∃ j : Fin (s + 1), R = bcgcClass n s j := by
  rw [mem_binaryRecoveringSets_iff, sum_bcgcMatrix_eq_onesVec_iff_exists_eq_bcgcClass hs]

/-- For every worker $i \in [n]$, worker $i$'s BCGC encoded gradient equals
$\sum_{l \in S_i} \mathbf{g}_l$. -/
theorem encodedGrad_bcgcMatrix [AddCommMonoid V] [Module ℝ V] {n s : ℕ}
    (g : Fin n → V) (i : Fin n) :
    encodedGrad (bcgcMatrix n s) g i = ∑ l ∈ bcgcSupport n s i, g l := by
  rw [encodedGrad_of_isBinaryMatrix (isBinaryMatrix_bcgcMatrix n s), suppVec_bcgcMatrix_row]

/-- Summing $\sum_{l \in S_i} \mathbf{g}_l$ over all workers $i \in K_j$ of any complete class
$K_j$ ($s < n$) recovers the full gradient $\mathbf{g} = \sum_{l=0}^{n-1} \mathbf{g}_l$. -/
theorem sum_bcgcClass_sum_bcgcSupport_eq_fullGrad [AddCommMonoid V] {n s : ℕ} (hs : s < n)
    (j : Fin (s + 1)) (g : Fin n → V) :
    ∑ i ∈ bcgcClass n s j, ∑ l ∈ bcgcSupport n s i, g l = fullGrad g := by
  rw [← Finset.sum_biUnion (pairwiseDisjoint_bcgcSupport_on_bcgcClass hs j),
    biUnion_bcgcSupport_bcgcClass_eq_univ hs j, fullGrad_def]

/-- Summing the encoded messages $\widehat{\mathbf{g}}_i$ over all workers $i \in K_j$ of any
complete class $K_j$ ($s < n$) recovers the full gradient $\mathbf{g}$. -/
theorem sum_bcgcClass_encodedGrad_eq_fullGrad [AddCommMonoid V] [Module ℝ V] {n s : ℕ}
    (hs : s < n) (j : Fin (s + 1)) (g : Fin n → V) :
    ∑ i ∈ bcgcClass n s j, encodedGrad (bcgcMatrix n s) g i = fullGrad g := by
  simp_rw [encodedGrad_bcgcMatrix]; exact sum_bcgcClass_sum_bcgcSupport_eq_fullGrad hs j g

/-- Theorem 3.6(2) (`\label{thm:char}`, exact recovery from $n - s$ responding workers): When
$s < n$, for every subset $I \subseteq [n]$ of responding workers with $|I| \ge n - s$, there
exists a class index $j^* \in \{0, \ldots, s\}$ such that $K_{j^*} \subseteq I$,
$\mathbf{1}_{K_{j^*}} \mathbf{B} = \mathbf{1}_{1 \times n}$, $\mathbf{1}_{K_{j^*}}$ is a decoding
vector on $I$, and $\sum_{i \in K_{j^*}} \sum_{l \in S_i} \mathbf{g}_l = \mathbf{g}$. -/
theorem bcgc_exact_recovery_of_card_ge [AddCommMonoid V] {n s : ℕ} (hs : s < n)
    (g : Fin n → V) {I : Finset (Fin n)} (hI : n - s ≤ #I) :
    ∃ jStar : Fin (s + 1),
      bcgcClass n s jStar ⊆ I ∧
      Matrix.vecMul (indicatorVec (bcgcClass n s jStar)) (bcgcMatrix n s) = onesVec n ∧
      IsDecodingVector (bcgcMatrix n s) I (indicatorVec (bcgcClass n s jStar)) ∧
      ∑ i ∈ bcgcClass n s jStar, ∑ l ∈ bcgcSupport n s i, g l = fullGrad g := by
  obtain ⟨jStar, hjStarI, hDec⟩ :=
    exists_isDecodingVector_indicatorVec_of_pairwiseDisjoint_of_sum_eq_onesVec
      (pairwiseDisjoint_bcgcClass n s) (sum_bcgcClass_bcgcMatrix_eq_onesVec hs) hI
  exact ⟨jStar, hjStarI, hDec.vecMul_eq_onesVec, hDec,
    sum_bcgcClass_sum_bcgcSupport_eq_fullGrad hs jStar g⟩

/-- The set of workers $\{i \in [n] \mid l \in S_i\}$ holding data chunk $l \in [n]$ in the BCGC
scheme. -/
def workersHoldingChunk (n s : ℕ) (l : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n ↦ l ∈ bcgcSupport n s i)

theorem workersHoldingChunk_def (n s : ℕ) (l : Fin n) :
    workersHoldingChunk n s l =
      Finset.univ.filter (fun i : Fin n ↦ l ∈ bcgcSupport n s i) := by rfl

@[simp, grind =]
theorem mem_workersHoldingChunk_iff {n s : ℕ} {l i : Fin n} :
    i ∈ workersHoldingChunk n s l ↔ l ∈ bcgcSupport n s i := by simp [workersHoldingChunk]

/-- When $s < n$, every data chunk $l \in [n]$ is held by exactly $s + 1$ workers. -/
theorem card_workersHoldingChunk {n s : ℕ} (hs : s < n) (l : Fin n) :
    #(workersHoldingChunk n s l) = s + 1 := by
  have hEq : workersHoldingChunk n s l = suppVec ((bcgcMatrix n s)ᵀ l) := by
    ext i; simp [workersHoldingChunk, Matrix.transpose_apply, bcgcMatrix_apply]
  rw [hEq, ← hammingNorm_eq_card_suppVec, hammingNorm_bcgcMatrix_col hs]

/-- When $s < n$, the complement $[n] \setminus \mathrm{workersHoldingChunk}(n, s, l)$ of workers
not holding chunk $l$ has cardinality $n - s - 1$. -/
theorem card_compl_workersHoldingChunk {n s : ℕ} (hs : s < n) (l : Fin n) :
    #(Finset.univ \ workersHoldingChunk n s l) = n - s - 1 := by
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
    card_workersHoldingChunk hs l]
  omega

/-- For any worker $i \notin \mathrm{workersHoldingChunk}(n, s, l)$, the encoded gradient
$\widehat{\mathbf{g}}_i$ does not depend on the $l$-th partial gradient $\mathbf{g}_l$. -/
theorem encodedGrad_bcgcMatrix_eq_of_notMem_workersHoldingChunk
    [AddCommMonoid V] [Module ℝ V] {n s : ℕ} {l i : Fin n}
    (hi : i ∉ workersHoldingChunk n s l) {g₁ g₂ : Fin n → V}
    (hagree : ∀ m ≠ l, g₁ m = g₂ m) :
    encodedGrad (bcgcMatrix n s) g₁ i = encodedGrad (bcgcMatrix n s) g₂ i := by
  rw [mem_workersHoldingChunk_iff] at hi; rw [encodedGrad_bcgcMatrix, encodedGrad_bcgcMatrix]
  exact Finset.sum_congr rfl fun m hm ↦ hagree m fun hEq ↦ hi (hEq ▸ hm)

/-- If two partial-gradient families $\mathbf{g}_1, \mathbf{g}_2$ agree on all chunks $m \neq l$
and differ at chunk $l$, then their full gradients $\mathbf{g}$ differ. -/
theorem fullGrad_ne_of_eq_off_of_ne [AddCommGroup V] {n : ℕ} {l : Fin n}
    {g₁ g₂ : Fin n → V} (hagree : ∀ m ≠ l, g₁ m = g₂ m) (hne : g₁ l ≠ g₂ l) :
    fullGrad g₁ ≠ fullGrad g₂ := by
  intro hEq
  rw [fullGrad_def, fullGrad_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ l),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ l)] at hEq
  have hrest : ∑ m ∈ Finset.univ.erase l, g₁ m = ∑ m ∈ Finset.univ.erase l, g₂ m :=
    Finset.sum_congr rfl fun m hm ↦ hagree m (Finset.ne_of_mem_erase hm)
  rw [hrest] at hEq; exact hne (add_right_cancel hEq)

private lemma not_exists_decoder_bcgcMatrix_of_disjoint_workersHoldingChunk
    [AddCommGroup V] [Module ℝ V] [Nontrivial V] {n s : ℕ} {l : Fin n}
    {I : Finset (Fin n)} (hI : ∀ i ∈ I, i ∉ workersHoldingChunk n s l) :
    ¬ ∃ dec : (I → V) → V,
      ∀ g : Fin n → V, dec (fun i : I ↦ encodedGrad (bcgcMatrix n s) g i.1) = fullGrad g := by
  rintro ⟨dec, hdec⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let g₁ : Fin n → V := fun _ ↦ 0
  let g₂ : Fin n → V := fun m ↦ if m = l then v else 0
  have hagree : ∀ m ≠ l, g₁ m = g₂ m := fun m hm ↦ by simp [g₁, g₂, hm]
  have hobs : (fun i : I ↦ encodedGrad (bcgcMatrix n s) g₁ i.1) =
      (fun i : I ↦ encodedGrad (bcgcMatrix n s) g₂ i.1) := by
    ext ⟨i, hi⟩; exact encodedGrad_bcgcMatrix_eq_of_notMem_workersHoldingChunk (hI i hi) hagree
  exact fullGrad_ne_of_eq_off_of_ne hagree (by simp [g₁, g₂, hv.symm])
    (by rw [← hdec g₁, ← hdec g₂, hobs])

/-- Theorem 3.6(2) (`\label{thm:char}`, optimality of recovery threshold $n - s$ against arbitrary
nonlinear decoders): When $s < n$ and $V$ is a nontrivial real vector space, for any chunk
$l \in [n]$, if the $s + 1$ workers holding chunk $l$ straggle so that
$I = [n] \setminus \mathrm{workersHoldingChunk}(n, s, l)$ responds ($|I| = n - s - 1$), no decoding
function $\mathrm{dec} : (I \to V) \to V$ (even nonlinear) can recover $\mathrm{fullGrad}$ for all
partial-gradient families $\mathbf{g} : [n] \to V$. -/
theorem not_exists_decoder_bcgcMatrix_of_card_lt
    [AddCommGroup V] [Module ℝ V] [Nontrivial V] {n s : ℕ} (hs : s < n) (l : Fin n) :
    let I := Finset.univ \ workersHoldingChunk n s l
    #I = n - s - 1 ∧
      ¬ ∃ dec : (I → V) → V,
        ∀ g : Fin n → V, dec (fun i : I ↦ encodedGrad (bcgcMatrix n s) g i.1) = fullGrad g :=
  ⟨card_compl_workersHoldingChunk hs l,
    not_exists_decoder_bcgcMatrix_of_disjoint_workersHoldingChunk
      fun _ hi ↦ (Finset.mem_sdiff.mp hi).2⟩

/-- Theorem 3.6(2) (`\label{thm:char}`, linear threshold optimality): When $s < n$, the BCGC
encoding matrix $\mathbf{B}$ does not satisfy the $\mathbf{B}$-span condition for $s + 1$
stragglers. -/
theorem not_satisfiesBSpan_bcgcMatrix_succ {n s : ℕ} (hs : s < n) :
    ¬ SatisfiesBSpan (bcgcMatrix n s) (s + 1) := by
  intro hB
  let l₀ : Fin n := ⟨0, by omega⟩
  have hle := add_one_le_hammingNorm_transpose_of_satisfiesBSpan hB l₀
  have hEq := hammingNorm_bcgcMatrix_col hs l₀; omega

/-- Theorem 3.6(2) (`\label{thm:char}`, achievability at size `K`): When `s < n` and
`n - s ≤ K ≤ n`, exact recovery holds from any `K` responding workers (`CanRecoverAtSize`). -/
theorem canRecoverAtSize_bcgcMatrix {V : Type*} [AddCommMonoid V] [Module ℝ V] {n s K : ℕ}
    (hs : s < n) (hKn : K ≤ n) (hK : n - s ≤ K) :
    CanRecoverAtSize V (bcgcMatrix n s) K := by
  rw [canRecoverAtSize_iff]
  refine ⟨hKn, fun I hI ↦ ?_⟩
  obtain ⟨jStar, hjStarI⟩ :=
    exists_subset_of_pairwiseDisjoint_of_card_ge (pairwiseDisjoint_bcgcClass n s) (hI ▸ hK)
  refine ⟨fun resp ↦ ∑ i : I, if i.1 ∈ bcgcClass n s jStar then resp i else 0, fun g ↦ ?_⟩
  dsimp only
  rw [Finset.sum_coe_sort I
      (fun i ↦ if i ∈ bcgcClass n s jStar then encodedGrad (bcgcMatrix n s) g i else 0),
    ← Finset.sum_filter,
    show I.filter (· ∈ bcgcClass n s jStar) = bcgcClass n s jStar from by
      ext i; simp only [Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hjStarI h, h⟩⟩]
  exact sum_bcgcClass_encodedGrad_eq_fullGrad hs jStar g

/-- Theorem 3.6(2) (`\label{thm:char}`, converse below threshold `n - s`): When `s < n`,
`V` is a nontrivial real vector space, and `K < n - s`, exact recovery fails at size `K`. -/
theorem not_canRecoverAtSize_bcgcMatrix_of_lt {V : Type*} [AddCommGroup V] [Module ℝ V]
    [Nontrivial V] {n s K : ℕ} (hs : s < n) (hK : K < n - s) :
    ¬ CanRecoverAtSize V (bcgcMatrix n s) K := by
  intro hCan
  let l₀ : Fin n := ⟨0, by omega⟩
  have hcompl := card_compl_workersHoldingChunk hs l₀
  have hKle : K ≤ #(Finset.univ \ workersHoldingChunk n s l₀) := by omega
  obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq hKle
  exact not_exists_decoder_bcgcMatrix_of_disjoint_workersHoldingChunk
    (fun i hi ↦ (Finset.mem_sdiff.mp (hIsub hi)).2) ((canRecoverAtSize_iff.mp hCan).2 I hIcard)

/-- Theorem 3.6(2) (`\label{thm:char}`, exact recovery threshold): When `s < n` and `V` is a
nontrivial real vector space, the exact recovery threshold of `bcgcMatrix n s` is `n - s`. -/
theorem isExactRecoveryThreshold_bcgcMatrix {V : Type*} [AddCommGroup V] [Module ℝ V]
    [Nontrivial V] {n s : ℕ} (hs : s < n) :
    IsExactRecoveryThreshold V (bcgcMatrix n s) (n - s) := by
  rw [isExactRecoveryThreshold_iff]
  refine ⟨canRecoverAtSize_bcgcMatrix hs (Nat.sub_le n s) le_rfl, fun m hm ↦ ?_⟩
  by_contra! hlt
  exact not_canRecoverAtSize_bcgcMatrix_of_lt hs hlt hm

end ExactRecoveryCharacterization

/-! ### Algorithm 1: Online Decoding by Complete Class -/

section OnlineDecodingAlgorithm

/-- Number of arriving workers in `arrivals` belonging to congruence class $K_j$
(counter $c_j$ in Algorithm 1 `\label{alg:dec}`). -/
def classArrivalCount (n s : ℕ) (arrivals : List (Fin n)) (j : Fin (s + 1)) : ℕ :=
  (arrivals.filter (fun i : Fin n ↦ i.1 % (s + 1) = j.1)).length

theorem classArrivalCount_def (n s : ℕ) (arrivals : List (Fin n)) (j : Fin (s + 1)) :
    classArrivalCount n s arrivals j =
      (arrivals.filter (fun i : Fin n ↦ i.1 % (s + 1) = j.1)).length := by rfl

/-- Boolean test $c_j = m_j$ checking whether congruence class $K_j$ is complete after receiving
`arrivals` (line 6 of Algorithm 1 `\label{alg:dec}`). -/
def isClassComplete (n s : ℕ) (arrivals : List (Fin n)) (j : Fin (s + 1)) : Bool :=
  decide (classArrivalCount n s arrivals j = #(bcgcClass n s j))

theorem isClassComplete_def (n s : ℕ) (arrivals : List (Fin n)) (j : Fin (s + 1)) :
    isClassComplete n s arrivals j =
      decide (classArrivalCount n s arrivals j = #(bcgcClass n s j)) := by rfl

@[simp, grind =]
theorem isClassComplete_eq_true_iff {n s : ℕ} {arrivals : List (Fin n)} {j : Fin (s + 1)} :
    isClassComplete n s arrivals j = true ↔
      classArrivalCount n s arrivals j = #(bcgcClass n s j) := by simp [isClassComplete]

/-- Algorithm 1: Online decoding by complete class. Processes the first
$n - s$ arriving workers $i_1, i_2, \ldots$ in order of arrival, updates the class counter
$c_j$ for $j = i_t \bmod (s + 1)$, and returns the first class $j^*$ reaching
$c_{j^*} = |K_{j^*}|$. -/
def decodeCompleteClass (n s : ℕ) (arrivals : List (Fin n)) : Option (Fin (s + 1)) :=
  let window := arrivals.take (n - s)
  (List.finRange window.length).findSome? fun t ↦
    let i := window.get t
    let j : Fin (s + 1) := ⟨i.1 % (s + 1), Nat.mod_lt _ (Nat.succ_pos s)⟩
    if isClassComplete n s (window.take (t.1 + 1)) j then some j else none

theorem decodeCompleteClass_def (n s : ℕ) (arrivals : List (Fin n)) :
    decodeCompleteClass n s arrivals =
      let window := arrivals.take (n - s)
      (List.finRange window.length).findSome? fun t ↦
        let i := window.get t
        let j : Fin (s + 1) := ⟨i.1 % (s + 1), Nat.mod_lt _ (Nat.succ_pos s)⟩
        if isClassComplete n s (window.take (t.1 + 1)) j then some j else none := by rfl

/-- End-to-end Algorithm 1 output: finds the first complete class `jStar`
among the first `n - s` arrivals and sums the corresponding worker messages `msgs i`. -/
def onlineDecodeBCGC {V : Type*} [AddCommMonoid V] (n s : ℕ)
    (arrivals : List (Fin n)) (msgs : Fin n → V) : Option V :=
  (decodeCompleteClass n s arrivals).map fun jStar ↦ ∑ i ∈ bcgcClass n s jStar, msgs i

theorem onlineDecodeBCGC_def {V : Type*} [AddCommMonoid V] (n s : ℕ)
    (arrivals : List (Fin n)) (msgs : Fin n → V) :
    onlineDecodeBCGC n s arrivals msgs =
      (decodeCompleteClass n s arrivals).map
        fun jStar ↦ ∑ i ∈ bcgcClass n s jStar, msgs i := by rfl

/-- When `arrivals` has no duplicate workers, `classArrivalCount n s arrivals j` equals the
cardinality of `arrivals.toFinset ∩ bcgcClass n s j`. -/
theorem classArrivalCount_eq_card_inter_bcgcClass {n s : ℕ} {arrivals : List (Fin n)}
    (hnodup : arrivals.Nodup) (j : Fin (s + 1)) :
    classArrivalCount n s arrivals j = #(arrivals.toFinset ∩ bcgcClass n s j) := by
  rw [classArrivalCount, ← List.toFinset_card_of_nodup (hnodup.filter _)]
  congr 1; ext i; simp

/-- When `arrivals` has no duplicate workers, `classArrivalCount n s arrivals j = |K_j|` if and
only if all workers of $K_j$ have arrived (`bcgcClass n s j ⊆ arrivals.toFinset`). -/
theorem classArrivalCount_eq_card_bcgcClass_iff {n s : ℕ} {arrivals : List (Fin n)}
    (hnodup : arrivals.Nodup) (j : Fin (s + 1)) :
    classArrivalCount n s arrivals j = #(bcgcClass n s j) ↔
      bcgcClass n s j ⊆ arrivals.toFinset := by
  rw [classArrivalCount_eq_card_inter_bcgcClass hnodup]
  exact ⟨fun h ↦ (Finset.eq_of_subset_of_card_le Finset.inter_subset_right h.ge) ▸
    Finset.inter_subset_left, fun h ↦ by rw [Finset.inter_eq_right.mpr h]⟩

/-- When `arrivals` has no duplicate workers, `isClassComplete n s arrivals j = true` if and only
if `bcgcClass n s j ⊆ arrivals.toFinset`. -/
theorem isClassComplete_eq_true_iff_subset {n s : ℕ} {arrivals : List (Fin n)}
    (hnodup : arrivals.Nodup) (j : Fin (s + 1)) :
    isClassComplete n s arrivals j = true ↔ bcgcClass n s j ⊆ arrivals.toFinset := by
  rw [isClassComplete_eq_true_iff, classArrivalCount_eq_card_bcgcClass_iff hnodup]

/-- Correctness of Algorithm 1 (`\label{alg:dec}`, soundness): If `arrivals` has no duplicate
workers and `decodeCompleteClass n s arrivals = some jStar`, then every worker of $K_{j^*}$
appears among the first $n - s$ arrivals (and hence in `arrivals`). -/
theorem decodeCompleteClass_spec {n s : ℕ} {arrivals : List (Fin n)}
    (hnodup : arrivals.Nodup) {jStar : Fin (s + 1)}
    (hdec : decodeCompleteClass n s arrivals = some jStar) :
    bcgcClass n s jStar ⊆ (arrivals.take (n - s)).toFinset ∧
      bcgcClass n s jStar ⊆ arrivals.toFinset := by
  set window := arrivals.take (n - s)
  rw [decodeCompleteClass_def] at hdec
  change (List.finRange window.length).findSome? _ = some jStar at hdec
  rw [List.findSome?_eq_some_iff] at hdec
  rcases hdec with ⟨_, t, _, _, hft, _⟩; dsimp only at hft
  split_ifs at hft with hcomp
  · cases hft
    have hsub := (isClassComplete_eq_true_iff_subset hnodup.take.take _).mp hcomp
    have h1 : (window.take (t.1 + 1)).toFinset ⊆ window.toFinset := fun x hx ↦
      List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hx))
    have h2 : window.toFinset ⊆ arrivals.toFinset := fun x hx ↦
      List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp hx))
    exact ⟨hsub.trans h1, (hsub.trans h1).trans h2⟩

/-- Termination of Algorithm 1: When $s < n$ and `arrivals` contains at least
$n - s$ distinct responding workers, `decodeCompleteClass n s arrivals` always returns a complete
class `some jStar`. -/
theorem isSome_decodeCompleteClass {n s : ℕ} (hs : s < n) {arrivals : List (Fin n)}
    (hnodup : arrivals.Nodup) (hlen : n - s ≤ arrivals.length) :
    (decodeCompleteClass n s arrivals).isSome = true := by
  set window := arrivals.take (n - s)
  have hwin_nodup : window.Nodup := hnodup.take
  have hwin_card : #window.toFinset = n - s := by
    rw [List.toFinset_card_of_nodup hwin_nodup, List.length_take_of_le hlen]
  obtain ⟨j₀, hj₀_sub⟩ :=
    exists_subset_of_pairwiseDisjoint_of_card_ge (pairwiseDisjoint_bcgcClass n s) hwin_card.ge
  let T : Finset (Fin window.length) :=
    Finset.univ.filter (fun t : Fin window.length ↦ window.get t ∈ bcgcClass n s j₀)
  have hT_nonempty : T.Nonempty := by
    obtain ⟨x, hx⟩ := bcgcClass_nonempty hs j₀
    obtain ⟨t, rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp (hj₀_sub hx))
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hx⟩⟩
  let t₀ : Fin window.length := T.max' hT_nonempty
  have hj₀_eq :
      (⟨(window.get t₀).1 % (s + 1), Nat.mod_lt _ (Nat.succ_pos s)⟩ : Fin (s + 1)) = j₀ :=
    Fin.ext (mem_bcgcClass_iff.mp (Finset.mem_filter.mp (Finset.max'_mem T hT_nonempty)).2)
  have hj₀_sub_pref : bcgcClass n s j₀ ⊆ (window.take (t₀.1 + 1)).toFinset := by
    intro x hx; rw [List.mem_toFinset]
    obtain ⟨t, rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp (hj₀_sub hx))
    have ht_le := Finset.le_max' T t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hx⟩)
    rw [List.mem_take_iff_getElem]; exact ⟨t.1, by omega, rfl⟩
  have hcomp :
      isClassComplete n s (window.take (t₀.1 + 1))
        ⟨(window.get t₀).1 % (s + 1), Nat.mod_lt _ (Nat.succ_pos s)⟩ = true := by
    rw [hj₀_eq, isClassComplete_eq_true_iff_subset hwin_nodup.take]; exact hj₀_sub_pref
  by_contra hnot
  rw [Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none,
    decodeCompleteClass_def] at hnot
  change (List.finRange window.length).findSome? _ = none at hnot
  rw [List.findSome?_eq_none_iff] at hnot
  have ht₀_none := hnot t₀ (List.mem_finRange t₀)
  dsimp only at ht₀_none; rw [ite_eq_right_iff] at ht₀_none
  exact Option.some_ne_none _ (ht₀_none hcomp)

/-- Algorithm 1 (`\label{alg:dec}`, exact gradient recovery from complete class): When $s < n$ and
`arrivals` has no duplicate workers, if `decodeCompleteClass n s arrivals = some jStar`, then
$K_{j^*}$ is contained in the first $n - s$ arrivals and summing its encoded gradients recovers
$\mathbf{g}$. -/
theorem sum_encodedGrad_decodeCompleteClass_eq_fullGrad {V : Type*} [AddCommMonoid V] [Module ℝ V]
    {n s : ℕ} (hs : s < n) {arrivals : List (Fin n)} (hnodup : arrivals.Nodup)
    {jStar : Fin (s + 1)} (hdec : decodeCompleteClass n s arrivals = some jStar)
    (g : Fin n → V) :
    bcgcClass n s jStar ⊆ (arrivals.take (n - s)).toFinset ∧
      bcgcClass n s jStar ⊆ arrivals.toFinset ∧
      ∑ i ∈ bcgcClass n s jStar, encodedGrad (bcgcMatrix n s) g i = fullGrad g := by
  obtain ⟨hwin, harr⟩ := decodeCompleteClass_spec hnodup hdec
  exact ⟨hwin, harr, sum_bcgcClass_encodedGrad_eq_fullGrad hs jStar g⟩

/-- Algorithm 1 (`\label{alg:dec}`, end-to-end guarantee): When $s < n$ and `arrivals` contains at
least $n - s$ distinct responding workers, `onlineDecodeBCGC` finds a complete class $K_{j^*}$
inside the first $n - s$ arrivals and returns `some (fullGrad g)`. -/
theorem onlineDecodeBCGC_eq_some_fullGrad {V : Type*} [AddCommMonoid V] [Module ℝ V] {n s : ℕ}
    (hs : s < n) {arrivals : List (Fin n)} (hnodup : arrivals.Nodup)
    (hlen : n - s ≤ arrivals.length) (g : Fin n → V) :
    ∃ jStar : Fin (s + 1),
      decodeCompleteClass n s arrivals = some jStar ∧
      bcgcClass n s jStar ⊆ (arrivals.take (n - s)).toFinset ∧
      onlineDecodeBCGC n s arrivals (encodedGrad (bcgcMatrix n s) g) = some (fullGrad g) := by
  have hsome := isSome_decodeCompleteClass hs hnodup hlen
  cases hdec : decodeCompleteClass n s arrivals with
  | none => simp [hdec] at hsome
  | some jStar =>
    obtain ⟨hwin, _, hsum⟩ := sum_encodedGrad_decodeCompleteClass_eq_fullGrad hs hnodup hdec g
    refine ⟨jStar, rfl, hwin, ?_⟩
    rw [onlineDecodeBCGC_def, hdec, Option.map_some, hsum]

end OnlineDecodingAlgorithm

/-! ### Remark 3.9: Exact Count of Binary Recovering Sets in BCGC vs. FRC -/

section Remark39RecoveringSetCount

/-- When $s < n$, the class map $j \mapsto K_j$ (`bcgcClass n s`) is injective. -/
theorem bcgcClass_injective {n s : ℕ} (hs : s < n) : Function.Injective (bcgcClass n s) := by
  intro j₁ j₂ hEq
  obtain ⟨i, hi₁⟩ := bcgcClass_nonempty hs j₁
  have hi₂ : i ∈ bcgcClass n s j₂ := hEq ▸ hi₁
  rw [mem_bcgcClass_iff] at hi₁ hi₂; exact Fin.ext (hi₁.symm.trans hi₂)

/-- Remark 3.9: When $s < n$, the set of binary recovering sets of
the BCGC encoding matrix is the image $\{K_0, \ldots, K_s\}$ of `bcgcClass n s`. -/
theorem binaryRecoveringSets_bcgcMatrix {n s : ℕ} (hs : s < n) :
    binaryRecoveringSets (bcgcMatrix n s) = Finset.univ.image (bcgcClass n s) := by
  ext R; rw [mem_binaryRecoveringSets_bcgcMatrix_iff hs, Finset.mem_image]; simp [eq_comm]

/-- Remark 3.9 (`\label{rem:cooperation-div}`, BCGC binary recovering set count): When $s < n$, the
BCGC encoding matrix has exactly $s + 1$ binary recovering sets. -/
theorem card_binaryRecoveringSets_bcgcMatrix {n s : ℕ} (hs : s < n) :
    #(binaryRecoveringSets (bcgcMatrix n s)) = s + 1 := by
  rw [binaryRecoveringSets_bcgcMatrix hs,
    Finset.card_image_of_injective _ (bcgcClass_injective hs), Finset.card_univ, Fintype.card_fin]

/-- The $q$-th diagonal block $\{i \in [n] \mid \lfloor i / (s + 1) \rfloor = q\}$ of size $s + 1$
in the block-diagonal FRC matrix $\mathbf{B}'_{\mathrm{FRC}} = I_\ell \otimes
\mathbf{1}_{(s+1) \times (s+1)}$. -/
def frcDiagBlock (n s : ℕ) (q : Fin (n / (s + 1))) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n ↦ i.1 / (s + 1) = q.1)

theorem frcDiagBlock_def (n s : ℕ) (q : Fin (n / (s + 1))) :
    frcDiagBlock n s q =
      Finset.univ.filter (fun i : Fin n ↦ i.1 / (s + 1) = q.1) := by rfl

@[simp, grind =]
theorem mem_frcDiagBlock_iff {n s : ℕ} {q : Fin (n / (s + 1))} {i : Fin n} :
    i ∈ frcDiagBlock n s q ↔ i.1 / (s + 1) = q.1 := by simp [frcDiagBlock]

/-- The diagonal blocks `frcDiagBlock n s q` ($0 \le q < \ell$) are pairwise disjoint. -/
theorem pairwiseDisjoint_frcDiagBlock (n s : ℕ) :
    (Set.univ : Set (Fin (n / (s + 1)))).PairwiseDisjoint (frcDiagBlock n s) := by
  intro q₁ _ q₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
  intro i hi₁ hi₂; rw [mem_frcDiagBlock_iff] at hi₁ hi₂
  exact hne (Fin.ext (hi₁.symm.trans hi₂))

/-- In the divisible case $(s + 1) \mid n$, the diagonal blocks `frcDiagBlock n s q` cover $[n]$. -/
theorem biUnion_frcDiagBlock_eq_univ {n s : ℕ} (hdvd : (s + 1) ∣ n) :
    Finset.univ.biUnion (frcDiagBlock n s) = Finset.univ := by
  have hℓ_mul : (n / (s + 1)) * (s + 1) = n := Nat.div_mul_cancel hdvd
  ext i; simp only [Finset.mem_biUnion, Finset.mem_univ, mem_frcDiagBlock_iff, true_and, iff_true]
  exact ⟨⟨i.1 / (s + 1), (Nat.div_lt_iff_lt_mul (Nat.succ_pos s)).mpr (hℓ_mul.symm ▸ i.2)⟩, rfl⟩

/-- Remark 3.9 (`\label{rem:cooperation-div}`, FRC binary recovering set characterization): In the
divisible case $(s + 1) \mid n$, a subset $R \subseteq [n]$ is a binary recovering set for
$\mathbf{B}'_{\mathrm{FRC}}$ if and only if $R$ contains exactly one worker from each diagonal
block `frcDiagBlock n s q` ($0 \le q < n / (s + 1)$). -/
theorem mem_binaryRecoveringSets_frcPermMatrix_iff {n s : ℕ} (hdvd : (s + 1) ∣ n)
    {R : Finset (Fin n)} :
    R ∈ binaryRecoveringSets (frcPermMatrix n s) ↔
      ∀ q : Fin (n / (s + 1)), #(R ∩ frcDiagBlock n s q) = 1 := by
  have hℓ_mul : (n / (s + 1)) * (s + 1) = n := Nat.div_mul_cancel hdvd
  rw [mem_binaryRecoveringSets_iff, Finset.sum_fn R (fun i ↦ frcPermMatrix n s i), funext_iff]
  have hpoint : ∀ l : Fin n, (∑ i ∈ R, frcPermMatrix n s i l) =
      (#(R.filter (fun i : Fin n ↦ i.1 / (s + 1) = l.1 / (s + 1))) : ℝ) := fun l ↦ by simp
  constructor
  · intro hsum q
    have hq_lt : q.1 * (s + 1) < n := by
      have h := Nat.mul_lt_mul_of_pos_right q.2 (by omega : 0 < s + 1)
      rwa [hℓ_mul] at h
    have hl := hsum ⟨q.1 * (s + 1), hq_lt⟩
    rw [hpoint, onesVec_apply, ← Nat.cast_one (R := ℝ), Nat.cast_inj,
      Nat.mul_div_left q.1 (Nat.succ_pos s)] at hl
    rwa [show R ∩ frcDiagBlock n s q = R.filter (fun i : Fin n ↦ i.1 / (s + 1) = q.1) from by
      ext i; simp [frcDiagBlock]]
  · intro hcard l
    let q : Fin (n / (s + 1)) :=
      ⟨l.1 / (s + 1), (Nat.div_lt_iff_lt_mul (Nat.succ_pos s)).mpr (hℓ_mul.symm ▸ l.2)⟩
    have hEq : R.filter (fun i : Fin n ↦ i.1 / (s + 1) = l.1 / (s + 1)) =
        R ∩ frcDiagBlock n s q := by ext i; simp [frcDiagBlock, q]
    rw [hpoint l, hEq, hcard q, onesVec_apply, Nat.cast_one]

private lemma frcBlockWorker_lt {n s : ℕ} (hdvd : (s + 1) ∣ n)
    (q : Fin (n / (s + 1))) (j : Fin (s + 1)) : q.1 * (s + 1) + j.1 < n := by
  have hℓ_mul : (n / (s + 1)) * (s + 1) = n := Nat.div_mul_cancel hdvd
  have hmul := Nat.mul_le_mul_right (s + 1) q.2; have hj := j.2; nlinarith

/-- Remark 3.9 (`\label{rem:cooperation-div}`, FRC binary recovering set count): In the divisible
case $(s + 1) \mid n$, the block-diagonal FRC matrix $\mathbf{B}'_{\mathrm{FRC}}$ has exactly
$(s + 1)^{n / (s + 1)}$ binary recovering sets. -/
theorem card_binaryRecoveringSets_frcPermMatrix {n s : ℕ} (hdvd : (s + 1) ∣ n) :
    #(binaryRecoveringSets (frcPermMatrix n s)) = (s + 1) ^ (n / (s + 1)) := by
  classical
  let φ : (Fin (n / (s + 1)) → Fin (s + 1)) → Finset (Fin n) := fun f ↦
    Finset.univ.image (fun q ↦ ⟨q.1 * (s + 1) + (f q).1, frcBlockWorker_lt hdvd q (f q)⟩)
  have hφ_inter : ∀ f q, φ f ∩ frcDiagBlock n s q =
      {⟨q.1 * (s + 1) + (f q).1, frcBlockWorker_lt hdvd q (f q)⟩} := fun f q ↦ by
    ext i
    simp only [φ, Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
      mem_frcDiagBlock_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨q', rfl⟩, hdiv⟩; dsimp only at hdiv
      rw [mul_comm q'.1, Nat.mul_add_div (Nat.succ_pos s),
        Nat.div_eq_zero_iff.mpr (Or.inr (f q').2), add_zero] at hdiv
      cases Fin.ext hdiv; rfl
    · rintro rfl; refine ⟨⟨q, rfl⟩, ?_⟩; dsimp only
      rw [mul_comm q.1, Nat.mul_add_div (Nat.succ_pos s),
        Nat.div_eq_zero_iff.mpr (Or.inr (f q).2), add_zero]
  symm
  calc
    (s + 1) ^ (n / (s + 1)) = #(Finset.univ : Finset (Fin (n / (s + 1)) → Fin (s + 1))) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    _ = #(binaryRecoveringSets (frcPermMatrix n s)) := by
      refine Finset.card_bij (fun f _ ↦ φ f) (fun f _ ↦ ?_) (fun f₁ _ f₂ _ hEq ↦ ?_)
        (fun R hR ↦ ?_)
      · rw [mem_binaryRecoveringSets_frcPermMatrix_iff hdvd]
        exact fun q ↦ by rw [hφ_inter f q, Finset.card_singleton]
      · funext q
        have hinter : φ f₁ ∩ frcDiagBlock n s q = φ f₂ ∩ frcDiagBlock n s q := by rw [hEq]
        rw [hφ_inter f₁ q, hφ_inter f₂ q, Finset.singleton_inj] at hinter
        exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val hinter))
      · rw [mem_binaryRecoveringSets_frcPermMatrix_iff hdvd] at hR
        choose w hw using fun q ↦ Finset.card_eq_one.mp (hR q)
        let f : Fin (n / (s + 1)) → Fin (s + 1) := fun q ↦
          ⟨(w q).1 % (s + 1), Nat.mod_lt _ (Nat.succ_pos s)⟩
        have hw_eq : ∀ q, w q = ⟨q.1 * (s + 1) + (f q).1, frcBlockWorker_lt hdvd q (f q)⟩ :=
          fun q ↦ by
            have hw_mem : w q ∈ R ∩ frcDiagBlock n s q :=
              (hw q).symm ▸ Finset.mem_singleton_self (w q)
            have hw_div : (w q).1 / (s + 1) = q.1 :=
              mem_frcDiagBlock_iff.mp (Finset.mem_inter.mp hw_mem).2
            ext; dsimp [f]; rw [← hw_div, mul_comm, Nat.div_add_mod]
        refine ⟨f, Finset.mem_univ f, ?_⟩
        ext i
        obtain ⟨q, _, hiq⟩ :=
          Finset.mem_biUnion.mp ((biUnion_frcDiagBlock_eq_univ hdvd).symm ▸ Finset.mem_univ i)
        have h1 : i ∈ φ f ↔ i ∈ φ f ∩ frcDiagBlock n s q :=
          ⟨fun h ↦ Finset.mem_inter.mpr ⟨h, hiq⟩, fun h ↦ (Finset.mem_inter.mp h).1⟩
        have h2 : i ∈ R ↔ i ∈ R ∩ frcDiagBlock n s q :=
          ⟨fun h ↦ Finset.mem_inter.mpr ⟨h, hiq⟩, fun h ↦ (Finset.mem_inter.mp h).1⟩
        rw [h1, h2, hφ_inter f q, hw q, hw_eq q]

/-- Remark 3.9 (`\label{rem:cooperation-div}`, strict comparison): In the divisible case
$(s + 1) \mid n$ with $s \ge 1$ and $\ell = n / (s + 1) \ge 2$, FRC has strictly more binary
recovering sets than BCGC ($s + 1 < (s + 1)^{n / (s + 1)}$). -/
theorem card_binaryRecoveringSets_bcgcMatrix_lt_frcPermMatrix {n s : ℕ}
    (hdvd : (s + 1) ∣ n) (hs1 : 1 ≤ s) (hℓ : 2 ≤ n / (s + 1)) :
    #(binaryRecoveringSets (bcgcMatrix n s)) < #(binaryRecoveringSets (frcPermMatrix n s)) := by
  have hℓ_mul : (n / (s + 1)) * (s + 1) = n := Nat.div_mul_cancel hdvd
  have hs : s < n := by have hmul := Nat.mul_le_mul_right (s + 1) hℓ; omega
  rw [card_binaryRecoveringSets_bcgcMatrix hs, card_binaryRecoveringSets_frcPermMatrix hdvd]
  simpa only [pow_one] using
    Nat.pow_lt_pow_right (a := s + 1) (m := 1) (n := n / (s + 1)) (by omega) (by omega)

end Remark39RecoveringSetCount

end Papers.arxiv_2610_20087
