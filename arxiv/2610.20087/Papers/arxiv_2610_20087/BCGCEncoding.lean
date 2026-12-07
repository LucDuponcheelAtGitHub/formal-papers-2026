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

public import PaperLib.InformationTheory.Coding.CyclicCode
public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import Papers.arxiv_2610_20087.Framework
public import TauCeti.InformationTheory.Hamming

import Mathlib.Tactic

/-!
# Binary Cyclic Gradient Coding (BCGC): Encoding Scheme and Balance

Formalization of Section 3.1 through Proposition 3.5 (`\label{Sec_divisible}`,
`\label{lem:class-size}`–`\label{prop:balance}`) of Hassan Ou-azzou, Imad Kissami, and
El Houcine Bergou, *Binary Cyclic Gradient Coding: Exact Recovery and Robustness to Compression*
(`arXiv:2610.20087v2`, `main.tex`).

## Main declarations

- **Worker congruence classes and cyclic shifts**:
  `Papers.arxiv_2610_20087.bcgcClass`, `Papers.arxiv_2610_20087.pairwiseDisjoint_bcgcClass`,
  `Papers.arxiv_2610_20087.biUnion_bcgcClass_eq_univ`,
  `Papers.arxiv_2610_20087.sum_bcgcClass_frcPermMatrix_eq_onesVec`,
  `Papers.arxiv_2610_20087.card_bcgcClass_eq_ite`,
  `Papers.arxiv_2610_20087.isFinsetPartition_bcgcClass`,
  `Papers.arxiv_2610_20087.cyclicShiftSet`,
  `Papers.arxiv_2610_20087.bcgcClass_succ_eq_cyclicShiftSet_of_dvd`.
- **Cyclic supports and BCGC matrix**:
  `Papers.arxiv_2610_20087.bcgcSupportLen`,
  `Papers.arxiv_2610_20087.bcgcSupportLen_eq_piecewise`,
  `Papers.arxiv_2610_20087.bcgcSupport`,
  `Papers.arxiv_2610_20087.mem_bcgcSupport_iff_sub_mod_lt`,
  `Papers.arxiv_2610_20087.bcgcMatrix`,
  `Papers.arxiv_2610_20087.bcgcMatrix_row_eq_rowCirculant_of_lt`,
  `Papers.arxiv_2610_20087.bcgcMatrix_eq_rowCirculant_of_dvd`.
- **Class partitions and storage balance**:
  `Papers.arxiv_2610_20087.existsUnique_mem_bcgcClass_mem_bcgcSupport`,
  `Papers.arxiv_2610_20087.isFinsetPartition_bcgcSupport_bcgcClass`,
  `Papers.arxiv_2610_20087.sum_bcgcClass_bcgcMatrix_eq_onesVec`,
  `Papers.arxiv_2610_20087.satisfiesBSpan_bcgcMatrix`,
  `Papers.arxiv_2610_20087.nnzr`, `Papers.arxiv_2610_20087.hammingNorm_bcgcMatrix_row`,
  `Papers.arxiv_2610_20087.hammingNorm_bcgcMatrix_col`,
  `Papers.arxiv_2610_20087.nnzr_bcgcMatrix`,
  `Papers.arxiv_2610_20087.mul_add_one_le_nnzr_of_satisfiesBSpan`.

## Source correspondence

- Section 3.1: Lemma 3.1,
  Proposition 3.2, Definition 3.3,
  Proposition 3.4, Proposition 3.5.

## Formalization Notes

None.
-/

public section

open scoped Finset Matrix

namespace Papers.arxiv_2610_20087

/-! ### Congruence Classes, Cyclic Shifts, and Class Sizes (Lemma 3.1 & Proposition 3.2) -/

section CongruenceClasses

/-- Congruence class $K_j = \{i \in [n] \mid i \equiv j \pmod{s + 1}\}$ of workers with index
congruent to $j$ modulo $s + 1$. -/
def bcgcClass (n s : ℕ) (j : Fin (s + 1)) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n ↦ i.1 % (s + 1) = j.1)

theorem bcgcClass_def (n s : ℕ) (j : Fin (s + 1)) :
    bcgcClass n s j = Finset.univ.filter (fun i : Fin n ↦ i.1 % (s + 1) = j.1) := by rfl

@[simp, grind =]
theorem mem_bcgcClass_iff {n s : ℕ} {j : Fin (s + 1)} {i : Fin n} :
    i ∈ bcgcClass n s j ↔ i.1 % (s + 1) = j.1 := by simp [bcgcClass]

/-- The $s + 1$ congruence classes $K_0, \ldots, K_s$ are pairwise disjoint. -/
theorem pairwiseDisjoint_bcgcClass (n s : ℕ) :
    (Set.univ : Set (Fin (s + 1))).PairwiseDisjoint (bcgcClass n s) := by
  intro j₁ _ j₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro i hi₁ hi₂
  rw [mem_bcgcClass_iff] at hi₁ hi₂
  exact hne (Fin.ext (hi₁.symm.trans hi₂))

/-- The $s + 1$ congruence classes $K_0, \ldots, K_s$ cover $[n]$. -/
theorem biUnion_bcgcClass_eq_univ (n s : ℕ) :
    Finset.univ.biUnion (bcgcClass n s) = (Finset.univ : Finset (Fin n)) := by
  ext i
  simp only [Finset.mem_biUnion, Finset.mem_univ, mem_bcgcClass_iff, true_and, iff_true]
  exact ⟨⟨i.1 % (s + 1), Nat.mod_lt _ (Nat.succ_pos s)⟩, rfl⟩

/-- In the divisible case $(s + 1) \mid n$, each congruence class $K_j$ of
$\mathbf{B}'_{\mathrm{FRC}}$ sums to $\mathbf{1}_{1 \times n}$. -/
theorem sum_bcgcClass_frcPermMatrix_eq_onesVec {n s : ℕ} (hdvd : (s + 1) ∣ n)
    (j : Fin (s + 1)) :
    ∑ i ∈ bcgcClass n s j, frcPermMatrix n s i = onesVec n := by
  rw [Finset.sum_fn (bcgcClass n s j) (fun i ↦ frcPermMatrix n s i)]
  ext l
  simp only [frcPermMatrix_apply, onesVec_apply]
  have hl_lt := l.isLt
  have hs_pos : 0 < s + 1 := Nat.succ_pos s
  have hℓ_mul : (n / (s + 1)) * (s + 1) = n := Nat.div_mul_cancel hdvd
  have hql : l.1 / (s + 1) < n / (s + 1) := by
    rw [Nat.div_lt_iff_lt_mul hs_pos, hℓ_mul]; exact hl_lt
  have hi₀_lt : (l.1 / (s + 1)) * (s + 1) + j.1 < n := by
    have hmul := Nat.mul_le_mul_right (s + 1) hql
    have hj : j.1 < s + 1 := j.2
    nlinarith
  let i₀ : Fin n := ⟨(l.1 / (s + 1)) * (s + 1) + j.1, hi₀_lt⟩
  have hi₀_div : i₀.1 / (s + 1) = l.1 / (s + 1) := by
    dsimp [i₀]
    rw [mul_comm _ (s + 1), Nat.mul_add_div hs_pos,
      Nat.div_eq_zero_iff.mpr (Or.inr j.2), add_zero]
  have hi₀_mod : i₀.1 % (s + 1) = j.1 := by
    dsimp [i₀]; rw [mul_comm _ (s + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
  rw [Finset.sum_eq_single i₀]
  · simp [hi₀_div]
  · intro i hi hne
    rw [mem_bcgcClass_iff] at hi
    rw [ite_eq_right_iff]
    intro hdiv
    exfalso; apply hne; ext
    have hdivmod := (Nat.div_add_mod i.1 (s + 1)).symm
    dsimp [i₀]; nlinarith
  · intro hi₀_notMem
    exact (hi₀_notMem (mem_bcgcClass_iff.mpr hi₀_mod)).elim

/-- In the divisible case $(s + 1) \mid n$, $\mathbf{B}'_{\mathrm{FRC}}$ satisfies the
$\mathbf{B}$-span condition for $s$ stragglers. -/
theorem satisfiesBSpan_frcPermMatrix {n s : ℕ} (hdvd : (s + 1) ∣ n) :
    SatisfiesBSpan (frcPermMatrix n s) s :=
  satisfiesBSpan_of_pairwiseDisjoint_of_sum_eq_onesVec
    (pairwiseDisjoint_bcgcClass n s) (sum_bcgcClass_frcPermMatrix_eq_onesVec hdvd)

/-- The $q$-th worker index $i_q = j + q(s + 1)$ in congruence class $K_j$. -/
def bcgcClassWorker (s : ℕ) (j : Fin (s + 1)) (q : ℕ) : ℕ := j.1 + q * (s + 1)

theorem bcgcClassWorker_def (s : ℕ) (j : Fin (s + 1)) (q : ℕ) :
    bcgcClassWorker s j q = j.1 + q * (s + 1) := by rfl

@[simp, grind =]
theorem bcgcClassWorker_mod (s : ℕ) (j : Fin (s + 1)) (q : ℕ) :
    bcgcClassWorker s j q % (s + 1) = j.1 := by
  rw [bcgcClassWorker_def, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]

@[simp, grind =]
theorem bcgcClassWorker_div (s : ℕ) (j : Fin (s + 1)) (q : ℕ) :
    bcgcClassWorker s j q / (s + 1) = q := by
  rw [bcgcClassWorker_def, add_comm, mul_comm q, Nat.mul_add_div (Nat.succ_pos s),
    Nat.div_eq_zero_iff.mpr (Or.inr j.2), add_zero]

/-- Worker index bound: $j + q(s + 1) < n$ iff $q < \lfloor n/(s+1) \rfloor + 1$ when
$j < n \bmod (s + 1)$ and $q < \lfloor n/(s+1) \rfloor$ otherwise. -/
theorem bcgcClassWorker_lt_iff (n s : ℕ) (j : Fin (s + 1)) (q : ℕ) :
    bcgcClassWorker s j q < n ↔
      q < (if j.1 < n % (s + 1) then n / (s + 1) + 1 else n / (s + 1)) := by
  rw [bcgcClassWorker_def]
  have hdivmod : (n / (s + 1)) * (s + 1) + n % (s + 1) = n := by
    rw [mul_comm]; exact Nat.div_add_mod n (s + 1)
  have hmod : n % (s + 1) < s + 1 := Nat.mod_lt n (Nat.succ_pos s)
  have hj : j.1 < s + 1 := j.2
  split_ifs with hlt
  · constructor
    · intro h
      by_contra! hge
      have hmul : (n / (s + 1)) * (s + 1) + (s + 1) ≤ q * (s + 1) := by
        simpa only [Nat.add_one_mul] using Nat.mul_le_mul_right (s + 1) hge
      omega
    · intro h
      have hmul := Nat.mul_le_mul_right (s + 1) (Nat.le_of_lt_succ h)
      omega
  · constructor
    · intro h
      by_contra! hge
      have hmul := Nat.mul_le_mul_right (s + 1) hge
      omega
    · intro h
      have hmul : q * (s + 1) + (s + 1) ≤ (n / (s + 1)) * (s + 1) := by
        simpa only [Nat.add_one_mul] using Nat.mul_le_mul_right (s + 1) h
      omega

/-- Lemma 3.1: $|K_j| = \lfloor n / (s + 1) \rfloor + 1$ if
$j < n \bmod (s + 1)$ and $\lfloor n / (s + 1) \rfloor$ otherwise. -/
theorem card_bcgcClass_eq_ite (n s : ℕ) (j : Fin (s + 1)) :
    #(bcgcClass n s j) = if j.1 < n % (s + 1) then n / (s + 1) + 1 else n / (s + 1) := by
  set m := if j.1 < n % (s + 1) then n / (s + 1) + 1 else n / (s + 1)
  symm
  rw [← Finset.card_range m]
  refine Finset.card_bij
    (fun q hq ↦ (⟨bcgcClassWorker s j q,
      (bcgcClassWorker_lt_iff n s j q).mpr (Finset.mem_range.mp hq)⟩ : Fin n))
    (fun q _ ↦ mem_bcgcClass_iff.mpr (bcgcClassWorker_mod s j q)) ?_ ?_
  · intro q₁ _ q₂ _ hEq
    simpa only [bcgcClassWorker_div] using congrArg (fun x : Fin n ↦ x.1 / (s + 1)) hEq
  · intro i hi
    rw [mem_bcgcClass_iff] at hi
    have hEq : bcgcClassWorker s j (i.1 / (s + 1)) = i.1 := by
      rw [bcgcClassWorker_def, ← hi, add_comm, mul_comm, Nat.div_add_mod]
    refine ⟨i.1 / (s + 1), ?_, Fin.ext hEq⟩
    rw [Finset.mem_range, ← bcgcClassWorker_lt_iff n s j (i.1 / (s + 1)), hEq]; exact i.2

/-- Lemma 3.1 (`\label{lem:class-size}`, large classes): $|K_j| = \lfloor n / (s + 1) \rfloor + 1$
when $j < n \bmod (s + 1)$. -/
theorem card_bcgcClass_of_lt_mod {n s : ℕ} {j : Fin (s + 1)} (hj : j.1 < n % (s + 1)) :
    #(bcgcClass n s j) = n / (s + 1) + 1 := by rw [card_bcgcClass_eq_ite]; simp [hj]

/-- Lemma 3.1 (`\label{lem:class-size}`, standard classes): $|K_j| = \lfloor n / (s + 1) \rfloor$
when $n \bmod (s + 1) \le j$. -/
theorem card_bcgcClass_of_mod_le {n s : ℕ} {j : Fin (s + 1)} (hj : n % (s + 1) ≤ j.1) :
    #(bcgcClass n s j) = n / (s + 1) := by
  have hnot : ¬ (j.1 < n % (s + 1)) := Nat.not_lt.mpr hj
  rw [card_bcgcClass_eq_ite]; simp [hnot]

/-- Lemma 3.1 (`\label{lem:class-size}`, divisible case): If $(s + 1) \mid n$, then every
congruence class $K_j$ has size $n / (s + 1)$. -/
theorem card_bcgcClass_of_dvd {n s : ℕ} (hdvd : (s + 1) ∣ n) (j : Fin (s + 1)) :
    #(bcgcClass n s j) = n / (s + 1) := by
  have hmod : n % (s + 1) = 0 := Nat.mod_eq_zero_of_dvd hdvd
  exact card_bcgcClass_of_mod_le (by omega)

/-- When $s < n$, every congruence class $K_j$ has cardinality at least $1$. -/
theorem one_le_card_bcgcClass {n s : ℕ} (hs : s < n) (j : Fin (s + 1)) :
    1 ≤ #(bcgcClass n s j) := by
  have hdiv : 1 ≤ n / (s + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  rw [card_bcgcClass_eq_ite]; split_ifs <;> omega

/-- When $s < n$, every congruence class $K_j$ is nonempty. -/
theorem bcgcClass_nonempty {n s : ℕ} (hs : s < n) (j : Fin (s + 1)) :
    (bcgcClass n s j).Nonempty := Finset.card_pos.mp (one_le_card_bcgcClass hs j)

/-- Lemma 3.1: When $s < n$, $K_0, \ldots, K_s$ form a partition of
$[n]$ into $s + 1$ nonempty subsets. -/
theorem isFinsetPartition_bcgcClass {n s : ℕ} (hs : s < n) :
    IsFinsetPartition Finset.univ Finset.univ (bcgcClass n s) :=
  isFinsetPartition_iff.mpr
    ⟨fun j _ ↦ bcgcClass_nonempty hs j, by simpa using pairwiseDisjoint_bcgcClass n s,
      biUnion_bcgcClass_eq_univ n s⟩

/-- Lemma 3.1 (`\label{lem:class-size}`, worker parametrization): $i \in K_j$ if and only if
$i = j + q(s + 1)$ for some $0 \le q < |K_j|$. -/
theorem mem_bcgcClass_iff_exists_lt_card {n s : ℕ} {j : Fin (s + 1)} {i : Fin n} :
    i ∈ bcgcClass n s j ↔ ∃ q < #(bcgcClass n s j), i.1 = j.1 + q * (s + 1) := by
  constructor
  · intro hi
    rw [mem_bcgcClass_iff] at hi
    refine ⟨i.1 / (s + 1), ?_, by rw [← hi, add_comm, mul_comm, Nat.div_add_mod]⟩
    rw [card_bcgcClass_eq_ite, ← bcgcClassWorker_lt_iff n s j (i.1 / (s + 1)),
      bcgcClassWorker_def, ← hi, add_comm, mul_comm, Nat.div_add_mod]
    exact i.2
  · rintro ⟨q, _, hEq⟩
    rw [mem_bcgcClass_iff, hEq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]

/-- Iterated cyclic shift $x \mapsto (x + t) \bmod n$ via `TauCeti.cyclicShiftPerm`. -/
theorem cyclicShiftPerm_pow_apply_val {n : ℕ} [NeZero n] (t : ℕ) (x : Fin n) :
    (((TauCeti.cyclicShiftPerm n) ^ t) x : ℕ) = (x.1 + t) % n := by
  induction t with
  | zero => simp [Nat.mod_eq_of_lt x.2]
  | succ t ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, TauCeti.cyclicShiftPerm_apply_val, ih, Nat.mod_add_mod,
      Nat.add_assoc]

/-- Elementwise cyclic shift $S + t = \{(x + t) \bmod n \mid x \in S\}$ via
`TauCeti.cyclicShiftPerm`. -/
def cyclicShiftSet (n t : ℕ) (S : Finset (Fin n)) : Finset (Fin n) :=
  S.image ((TauCeti.cyclicShiftPerm n) ^ t)

theorem cyclicShiftSet_def (n t : ℕ) (S : Finset (Fin n)) :
    cyclicShiftSet n t S = S.image ((TauCeti.cyclicShiftPerm n) ^ t) := by rfl

@[simp, grind =]
theorem mem_cyclicShiftSet_iff {n t : ℕ} {S : Finset (Fin n)} {y : Fin n} :
    y ∈ cyclicShiftSet n t S ↔ ∃ x ∈ S, ((TauCeti.cyclicShiftPerm n) ^ t) x = y := by
  simp [cyclicShiftSet_def]

@[simp]
theorem card_cyclicShiftSet (n t : ℕ) (S : Finset (Fin n)) :
    #(cyclicShiftSet n t S) = #S := by
  rw [cyclicShiftSet_def, Finset.card_image_of_injective _ (Equiv.injective _)]

@[simp]
theorem cyclicShiftSet_zero (n : ℕ) (S : Finset (Fin n)) : cyclicShiftSet n 0 S = S := by
  simp [cyclicShiftSet_def]

theorem cyclicShiftSet_add (n t₁ t₂ : ℕ) (S : Finset (Fin n)) :
    cyclicShiftSet n (t₁ + t₂) S = cyclicShiftSet n t₂ (cyclicShiftSet n t₁ S) := by
  simp only [cyclicShiftSet_def, Finset.image_image]
  congr 1; ext x
  rw [Function.comp_apply, add_comm t₁ t₂, pow_add, Equiv.Perm.mul_apply]

/-- Proposition 3.2: In the divisible case $(s + 1) \mid n$,
$K_{j+1} = K_j + 1$ for every $0 \le j < s$. -/
theorem bcgcClass_succ_eq_cyclicShiftSet_of_dvd {n s : ℕ} (hdvd : (s + 1) ∣ n)
    {j : ℕ} (hj : j < s) :
    bcgcClass n s ⟨j + 1, by omega⟩ = cyclicShiftSet n 1 (bcgcClass n s ⟨j, by omega⟩) := by
  ext y
  have : NeZero n := ⟨fun h ↦ by subst h; exact Fin.elim0 y⟩
  simp only [mem_bcgcClass_iff, mem_cyclicShiftSet_iff, pow_one]
  constructor
  · intro hy
    have hy_pos : 0 < y.1 := by
      by_contra h0
      have hy0 : y.1 = 0 := Nat.le_zero.mp (Nat.not_lt.mp h0)
      rw [hy0, Nat.zero_mod] at hy; omega
    let x : Fin n := ⟨y.1 - 1, by omega⟩
    have hx_add : x.1 + 1 = y.1 := by dsimp [x]; omega
    refine ⟨x, ?_, Fin.ext (by
      rw [TauCeti.cyclicShiftPerm_apply_val, hx_add, Nat.mod_eq_of_lt y.2])⟩
    have hdivmod : (x.1 / (s + 1)) * (s + 1) + x.1 % (s + 1) = x.1 := by
      rw [mul_comm]; exact Nat.div_add_mod x.1 (s + 1)
    have hmod_lt : x.1 % (s + 1) < s + 1 := Nat.mod_lt x.1 (Nat.succ_pos s)
    by_cases hlast : x.1 % (s + 1) = s
    · have hy_eq : y.1 = (x.1 / (s + 1) + 1) * (s + 1) := by rw [Nat.add_one_mul]; omega
      have hy_mod : y.1 % (s + 1) = 0 := by rw [hy_eq, Nat.mul_mod_left]
      omega
    · have hlt : x.1 % (s + 1) + 1 < s + 1 := by omega
      have hy_eq : y.1 = (x.1 % (s + 1) + 1) + (x.1 / (s + 1)) * (s + 1) := by omega
      have hy_mod : y.1 % (s + 1) = x.1 % (s + 1) + 1 := by
        rw [hy_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
      omega
  · rintro ⟨x, hx, rfl⟩
    rw [TauCeti.cyclicShiftPerm_apply_val, Nat.mod_mod_of_dvd _ hdvd, ← Nat.mod_add_mod, hx,
      Nat.mod_eq_of_lt (by omega)]

/-- In the divisible case $(s + 1) \mid n$, every congruence class $K_j$ is the cyclic shift
$K_0 + j$ of $K_0$. -/
theorem bcgcClass_eq_cyclicShiftSet_zero_of_dvd {n s : ℕ} (hdvd : (s + 1) ∣ n)
    (j : Fin (s + 1)) :
    bcgcClass n s j = cyclicShiftSet n j.1 (bcgcClass n s ⟨0, Nat.succ_pos s⟩) := by
  ext y
  have : NeZero n := ⟨fun h ↦ by subst h; exact Fin.elim0 y⟩
  simp only [mem_bcgcClass_iff, mem_cyclicShiftSet_iff]
  constructor
  · intro hy
    have hj_le : j.1 ≤ y.1 := hy ▸ Nat.mod_le y.1 (s + 1)
    let x : Fin n := ⟨y.1 - j.1, by omega⟩
    have hx_add : x.1 + j.1 = y.1 := by dsimp [x]; omega
    refine ⟨x, ?_, Fin.ext (by
      rw [cyclicShiftPerm_pow_apply_val, hx_add, Nat.mod_eq_of_lt y.2])⟩
    have hdivmod : (x.1 / (s + 1)) * (s + 1) + x.1 % (s + 1) = x.1 := by
      rw [mul_comm]; exact Nat.div_add_mod x.1 (s + 1)
    have hmod_lt : x.1 % (s + 1) < s + 1 := Nat.mod_lt x.1 (Nat.succ_pos s)
    have hy_eq : y.1 = (x.1 % (s + 1) + j.1) + (x.1 / (s + 1)) * (s + 1) := by omega
    have hy_mod : y.1 % (s + 1) = (x.1 % (s + 1) + j.1) % (s + 1) := by
      rw [hy_eq, Nat.add_mul_mod_self_right]
    rw [hy] at hy_mod
    by_contra hne
    by_cases hsum : x.1 % (s + 1) + j.1 < s + 1
    · rw [Nat.mod_eq_of_lt hsum] at hy_mod; omega
    · have hsum2 : x.1 % (s + 1) + j.1 - (s + 1) < s + 1 := by omega
      have heq2 : x.1 % (s + 1) + j.1 = (s + 1) + (x.1 % (s + 1) + j.1 - (s + 1)) := by omega
      rw [heq2, Nat.add_mod_left, Nat.mod_eq_of_lt hsum2] at hy_mod; omega
  · rintro ⟨x, hx, rfl⟩
    rw [cyclicShiftPerm_pow_apply_val, Nat.mod_mod_of_dvd _ hdvd, ← Nat.mod_add_mod, hx,
      zero_add, Nat.mod_eq_of_lt j.2]

end CongruenceClasses

/-! ### Cyclic Supports and BCGC Matrix (Definition 3.3, Circulant & Near-Circulant Form) -/

section CyclicSupportAndMatrix

/-- Definition 3.3: Cyclic support length $L_i$ of worker
$i = j + q(s + 1) \in K_j$. -/
def bcgcSupportLen (n s : ℕ) (i : Fin n) : ℕ :=
  let m := #(bcgcClass n s ⟨i.1 % (s + 1), Nat.mod_lt _ (Nat.succ_pos s)⟩)
  if i.1 / (s + 1) + 1 < m then s + 1 else n - (m - 1) * (s + 1)

theorem bcgcSupportLen_def (n s : ℕ) (i : Fin n) :
    bcgcSupportLen n s i =
      let m := #(bcgcClass n s ⟨i.1 % (s + 1), Nat.mod_lt _ (Nat.succ_pos s)⟩)
      if i.1 / (s + 1) + 1 < m then s + 1 else n - (m - 1) * (s + 1) := by rfl

/-- For any worker $i \in [n]$, $\lfloor i / (s + 1) \rfloor < |K_{i \bmod (s + 1)}|$. -/
theorem div_lt_card_bcgcClass_mod (n s : ℕ) (i : Fin n) :
    i.1 / (s + 1) < #(bcgcClass n s ⟨i.1 % (s + 1), Nat.mod_lt _ (Nat.succ_pos s)⟩) := by
  let j : Fin (s + 1) := ⟨i.1 % (s + 1), Nat.mod_lt _ (Nat.succ_pos s)⟩
  rw [card_bcgcClass_eq_ite, ← bcgcClassWorker_lt_iff n s j (i.1 / (s + 1))]
  have hEq : bcgcClassWorker s j (i.1 / (s + 1)) = i.1 := by
    dsimp [j]; rw [bcgcClassWorker_def, add_comm, mul_comm, Nat.div_add_mod]
  rw [hEq]; exact i.2

/-- Non-final class membership criterion: $\lfloor i / (s + 1) \rfloor + 1 < |K_{i \bmod (s+1)}|$
iff $i + (s + 1) < n$. -/
theorem div_add_one_lt_card_bcgcClass_mod_iff (n s : ℕ) (i : Fin n) :
    i.1 / (s + 1) + 1 < #(bcgcClass n s ⟨i.1 % (s + 1), Nat.mod_lt _ (Nat.succ_pos s)⟩) ↔
      i.1 + (s + 1) < n := by
  let j : Fin (s + 1) := ⟨i.1 % (s + 1), Nat.mod_lt _ (Nat.succ_pos s)⟩
  rw [card_bcgcClass_eq_ite, ← bcgcClassWorker_lt_iff n s j (i.1 / (s + 1) + 1)]
  have hEq : bcgcClassWorker s j (i.1 / (s + 1) + 1) = i.1 + (s + 1) := by
    have hj : j.1 = i.1 % (s + 1) := rfl
    rw [bcgcClassWorker_def, hj]
    have hdivmod : (i.1 / (s + 1)) * (s + 1) + i.1 % (s + 1) = i.1 := by
      rw [mul_comm]; exact Nat.div_add_mod i.1 (s + 1)
    rw [Nat.add_one_mul]; omega
  rw [hEq]

/-- Direct arithmetic form of $L_i$: $s + 1$ when $i + (s + 1) < n$ and
$n - \lfloor i / (s + 1) \rfloor (s + 1)$ otherwise. -/
theorem bcgcSupportLen_eq_ite_add_lt (n s : ℕ) (i : Fin n) :
    bcgcSupportLen n s i =
      if i.1 + (s + 1) < n then s + 1 else n - (i.1 / (s + 1)) * (s + 1) := by
  have hlt := div_lt_card_bcgcClass_mod n s i
  have hiff := div_add_one_lt_card_bcgcClass_mod_iff n s i
  rw [bcgcSupportLen_def]
  generalize #(bcgcClass n s ⟨i.1 % (s + 1), Nat.mod_lt _ (Nat.succ_pos s)⟩) = m at hlt hiff ⊢
  by_cases h : i.1 + (s + 1) < n
  · have h1 : i.1 / (s + 1) + 1 < m := hiff.mpr h
    simp [h, h1]
  · have h1 : ¬ (i.1 / (s + 1) + 1 < m) := fun h1 ↦ h (hiff.mp h1)
    have hm : m - 1 = i.1 / (s + 1) := congrArg (· - 1) (le_antisymm (Nat.not_lt.mp h1) hlt)
    simp [h, h1, hm]

/-- Every worker $i \in [n]$ has positive cyclic support length $L_i > 0$. -/
theorem bcgcSupportLen_pos (n s : ℕ) (i : Fin n) : 0 < bcgcSupportLen n s i := by
  rw [bcgcSupportLen_eq_ite_add_lt]
  split_ifs
  · exact Nat.succ_pos s
  · have hle : (i.1 / (s + 1)) * (s + 1) ≤ i.1 := by
      rw [mul_comm]; exact Nat.mul_div_le i.1 (s + 1)
    have hi : i.1 < n := i.2
    omega

/-- Every worker $i \in [n]$ has cyclic support length $L_i \le n$. -/
theorem bcgcSupportLen_le_n (n s : ℕ) (i : Fin n) : bcgcSupportLen n s i ≤ n := by
  rw [bcgcSupportLen_eq_ite_add_lt]; split_ifs with h <;> omega

/-- For every worker $i \in [n]$, $\lfloor i / (s + 1) \rfloor (s + 1) + L_i \le n$. -/
theorem mul_div_add_bcgcSupportLen_le_n (n s : ℕ) (i : Fin n) :
    (i.1 / (s + 1)) * (s + 1) + bcgcSupportLen n s i ≤ n := by
  rw [bcgcSupportLen_eq_ite_add_lt]
  have hle : (i.1 / (s + 1)) * (s + 1) ≤ i.1 := by
    rw [mul_comm]; exact Nat.mul_div_le i.1 (s + 1)
  have hi : i.1 < n := i.2
  split_ifs with h <;> omega

/-- Eq. `\eqref{eq:nd-Li}` (first regime): For $0 \le i < n - s - 1$, $L_i = s + 1$. -/
theorem bcgcSupportLen_of_lt {n s : ℕ} {i : Fin n} (hi : i.1 < n - s - 1) :
    bcgcSupportLen n s i = s + 1 := by
  have h : i.1 + (s + 1) < n := by omega
  rw [bcgcSupportLen_eq_ite_add_lt]; simp [h]

/-- Eq. `\eqref{eq:nd-Li}` (second regime): For $n - s - 1 \le i < n - (n \bmod (s + 1))$,
$L_i = s + 1 + (n \bmod (s + 1))$. -/
theorem bcgcSupportLen_of_ge_of_lt {n s : ℕ} {i : Fin n}
    (hi1 : n - s - 1 ≤ i.1) (hi2 : i.1 < n - n % (s + 1)) :
    bcgcSupportLen n s i = s + 1 + n % (s + 1) := by
  have hnot : ¬ (i.1 + (s + 1) < n) := by omega
  rw [bcgcSupportLen_eq_ite_add_lt]
  simp only [hnot, ↓reduceIte]
  have hdivmod : (n / (s + 1)) * (s + 1) + n % (s + 1) = n := by
    rw [mul_comm]; exact Nat.div_add_mod n (s + 1)
  have hmod : n % (s + 1) < s + 1 := Nat.mod_lt n (by omega)
  have hq_lt : i.1 / (s + 1) < n / (s + 1) :=
    (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  have hq_le : n / (s + 1) ≤ i.1 / (s + 1) + 1 := by
    rw [← Nat.add_div_right i.1 (by omega), Nat.le_div_iff_mul_le (by omega)]; omega
  have hq_eq : i.1 / (s + 1) + 1 = n / (s + 1) := by omega
  have hmul_eq : (i.1 / (s + 1)) * (s + 1) + (s + 1) = (n / (s + 1)) * (s + 1) := by
    rw [← Nat.add_one_mul, hq_eq]
  omega

/-- Eq. `\eqref{eq:nd-Li}` (third regime): When $s < n$ and $n - (n \bmod (s + 1)) \le i < n$,
$L_i = n \bmod (s + 1)$. -/
theorem bcgcSupportLen_of_ge {n s : ℕ} (hs : s < n) {i : Fin n}
    (hi : n - n % (s + 1) ≤ i.1) :
    bcgcSupportLen n s i = n % (s + 1) := by
  have hdivmod : (n / (s + 1)) * (s + 1) + n % (s + 1) = n := by
    rw [mul_comm]; exact Nat.div_add_mod n (s + 1)
  have hmod : n % (s + 1) < s + 1 := Nat.mod_lt n (by omega)
  have hℓ_pos : 1 ≤ n / (s + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hmul_ge : s + 1 ≤ (n / (s + 1)) * (s + 1) := by
    simpa using Nat.mul_le_mul_right (s + 1) hℓ_pos
  have hi_bound : i.1 < n := i.2
  have hnot : ¬ (i.1 + (s + 1) < n) := by omega
  rw [bcgcSupportLen_eq_ite_add_lt]
  simp only [hnot, ↓reduceIte]
  have hq_ge : n / (s + 1) ≤ i.1 / (s + 1) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hq_lt : i.1 / (s + 1) < n / (s + 1) + 1 :=
    (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.add_one_mul]; omega)
  have hq_eq : i.1 / (s + 1) = n / (s + 1) := by omega
  rw [hq_eq]; omega

/-- Eq. `\eqref{eq:nd-Li}`: Complete three-piece formula for $L_i$ when $s < n$. -/
theorem bcgcSupportLen_eq_piecewise {n s : ℕ} (hs : s < n) (i : Fin n) :
    bcgcSupportLen n s i =
      if i.1 < n - s - 1 then s + 1
      else if i.1 < n - n % (s + 1) then s + 1 + n % (s + 1)
      else n % (s + 1) := by
  by_cases h1 : i.1 < n - s - 1
  · simp [h1, bcgcSupportLen_of_lt h1]
  · by_cases h2 : i.1 < n - n % (s + 1)
    · simp [h1, h2, bcgcSupportLen_of_ge_of_lt (Nat.not_lt.mp h1) h2]
    · simp [h1, h2, bcgcSupportLen_of_ge hs (Nat.not_lt.mp h2)]

/-- In the divisible case $(s + 1) \mid n$ with $s < n$, every worker has $L_i = s + 1$. -/
theorem bcgcSupportLen_of_dvd {n s : ℕ} (hdvd : (s + 1) ∣ n) (hs : s < n) (i : Fin n) :
    bcgcSupportLen n s i = s + 1 := by
  have hmod : n % (s + 1) = 0 := Nat.mod_eq_zero_of_dvd hdvd
  rw [bcgcSupportLen_eq_piecewise hs]
  have hi : i.1 < n - n % (s + 1) := by rw [hmod, Nat.sub_zero]; exact i.2
  split_ifs with h1
  · rfl
  · rw [hmod, add_zero]

private lemma add_mod_sub_self_mod {n i t : ℕ} (hi : i < n) (ht : t < n) :
    ((i + t) % n + n - i) % n = t := by
  by_cases h : i + t < n
  · rw [Nat.mod_eq_of_lt h, show i + t + n - i = t + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt ht]
  · have hsub : i + t - n < n := by omega
    have hmod : (i + t) % n = i + t - n := by
      calc
        (i + t) % n = (n + (i + t - n)) % n := by congr 1; omega
        _ = i + t - n := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hsub]
    rw [hmod, show i + t - n + n - i = t by omega, Nat.mod_eq_of_lt ht]

private lemma add_sub_mod_mod {n i l : ℕ} (hi : i < n) (hl : l < n) :
    (i + (l + n - i) % n) % n = l := by
  by_cases h : i ≤ l
  · have hsub : l - i < n := by omega
    have hmod : (l + n - i) % n = l - i := by
      calc
        (l + n - i) % n = (n + (l - i)) % n := by congr 1; omega
        _ = l - i := by rw [Nat.add_mod_left, Nat.mod_eq_of_lt hsub]
    rw [hmod, show i + (l - i) = l by omega, Nat.mod_eq_of_lt hl]
  · have hsub : l + n - i < n := by omega
    rw [Nat.mod_eq_of_lt hsub, show i + (l + n - i) = n + l by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt hl]

/-- Definition 3.3: Cyclic support
$S_i = \{(i + t) \bmod n \mid 0 \le t \le L_i - 1\} \subseteq [n]$ assigned to worker $i$. -/
def bcgcSupport (n s : ℕ) (i : Fin n) : Finset (Fin n) :=
  (Finset.range (bcgcSupportLen n s i)).image
    (fun t ↦ ⟨(i.1 + t) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩)

theorem bcgcSupport_def (n s : ℕ) (i : Fin n) :
    bcgcSupport n s i =
      (Finset.range (bcgcSupportLen n s i)).image
        (fun t ↦ ⟨(i.1 + t) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩) := by rfl

/-- Eq. `\eqref{eq:indicator}`: Chunk $l \in [n]$ belongs to $S_i$ iff $(l - i) \bmod n < L_i$. -/
theorem mem_bcgcSupport_iff_sub_mod_lt {n s : ℕ} {i l : Fin n} :
    l ∈ bcgcSupport n s i ↔ (l.1 + n - i.1) % n < bcgcSupportLen n s i := by
  rw [bcgcSupport_def, Finset.mem_image]
  have hL : bcgcSupportLen n s i ≤ n := bcgcSupportLen_le_n n s i
  constructor
  · rintro ⟨t, ht, hEq⟩
    rw [Finset.mem_range] at ht
    have hval : (i.1 + t) % n = l.1 := congrArg Fin.val hEq
    rw [← hval, add_mod_sub_self_mod i.2 (lt_of_lt_of_le ht hL)]; exact ht
  · intro hlt
    refine ⟨(l.1 + n - i.1) % n, Finset.mem_range.mpr hlt, ?_⟩
    ext; exact add_sub_mod_mod i.2 l.2

@[simp]
theorem card_bcgcSupport (n s : ℕ) (i : Fin n) :
    #(bcgcSupport n s i) = bcgcSupportLen n s i := by
  rw [bcgcSupport_def, Finset.card_image_of_injOn, Finset.card_range]
  intro t₁ ht₁ t₂ ht₂ hEq
  rw [Finset.mem_coe, Finset.mem_range] at ht₁ ht₂
  have hL : bcgcSupportLen n s i ≤ n := bcgcSupportLen_le_n n s i
  have hval : (i.1 + t₁) % n = (i.1 + t₂) % n := congrArg Fin.val hEq
  have hsub := congrArg (fun x ↦ (x + n - i.1) % n) hval
  simpa only [add_mod_sub_self_mod i.2 (lt_of_lt_of_le ht₁ hL),
    add_mod_sub_self_mod i.2 (lt_of_lt_of_le ht₂ hL)] using hsub

theorem bcgcSupport_nonempty (n s : ℕ) (i : Fin n) : (bcgcSupport n s i).Nonempty := by
  rw [← Finset.card_pos, card_bcgcSupport]; exact bcgcSupportLen_pos n s i

/-- In the divisible case $(s + 1) \mid n$, cyclic support $S_i$ is the cyclic shift $S_0 + i$. -/
theorem bcgcSupport_eq_cyclicShiftSet_zero_of_dvd {n s : ℕ} (hdvd : (s + 1) ∣ n)
    (hs : s < n) (i : Fin n) :
    bcgcSupport n s i = cyclicShiftSet n i.1 (bcgcSupport n s ⟨0, by omega⟩) := by
  have : NeZero n := ⟨by omega⟩
  ext l
  simp only [bcgcSupport_def, mem_cyclicShiftSet_iff, Finset.mem_image, Finset.mem_range]
  rw [bcgcSupportLen_of_dvd hdvd hs i, bcgcSupportLen_of_dvd hdvd hs ⟨0, by omega⟩]
  constructor
  · rintro ⟨t, ht, hEq⟩
    refine ⟨⟨t % n, Nat.mod_lt _ (by omega)⟩, ⟨t, ht, Fin.ext (by simp)⟩, ?_⟩
    ext
    rw [cyclicShiftPerm_pow_apply_val, Nat.mod_add_mod, add_comm t i.1]
    exact congrArg Fin.val hEq
  · rintro ⟨x, ⟨t, ht, hx⟩, hEq⟩
    refine ⟨t, ht, ?_⟩
    ext
    have hx_val : x.1 = t % n := by simpa using congrArg Fin.val hx.symm
    have hEq_val : (x.1 + i.1) % n = l.1 := by
      rw [← cyclicShiftPerm_pow_apply_val i.1 x]; exact congrArg Fin.val hEq
    rw [← hEq_val, hx_val, Nat.mod_add_mod, add_comm t i.1]

/-- The BCGC encoding matrix $\mathbf{B} \in \{0, 1\}^{n \times n}$ whose $i$-th row is
$\mathbf{b}_i = \mathbf{1}_{S_i}$. -/
def bcgcMatrix (n s : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i l ↦ if l ∈ bcgcSupport n s i then 1 else 0

theorem bcgcMatrix_def (n s : ℕ) :
    bcgcMatrix n s = fun i l ↦ if l ∈ bcgcSupport n s i then 1 else 0 := by rfl

@[simp, grind =]
theorem bcgcMatrix_apply (n s : ℕ) (i l : Fin n) :
    bcgcMatrix n s i l = if l ∈ bcgcSupport n s i then 1 else 0 := by rfl

theorem bcgcMatrix_row_eq_indicatorVec (n s : ℕ) (i : Fin n) :
    bcgcMatrix n s i = indicatorVec (bcgcSupport n s i) := by
  ext l; simp [bcgcMatrix_apply, indicatorVec_apply]

theorem isBinaryMatrix_bcgcMatrix (n s : ℕ) : IsBinaryMatrix (bcgcMatrix n s) :=
  isBinaryMatrix_iff.mpr fun i l ↦ by
    by_cases h : l ∈ bcgcSupport n s i <;> simp [bcgcMatrix_apply, h]

@[simp]
theorem suppVec_bcgcMatrix_row (n s : ℕ) (i : Fin n) :
    suppVec (bcgcMatrix n s i) = bcgcSupport n s i := by
  rw [bcgcMatrix_row_eq_indicatorVec, suppVec_indicatorVec]

/-- Eq. `\eqref{eq:indicator}`: Entry $b_{i,l}$ equals $1$ iff $(l - i) \bmod n < L_i$. -/
theorem bcgcMatrix_apply_eq_one_iff {n s : ℕ} {i l : Fin n} :
    bcgcMatrix n s i l = 1 ↔ (l.1 + n - i.1) % n < bcgcSupportLen n s i := by
  have hiff : bcgcMatrix n s i l = 1 ↔ l ∈ bcgcSupport n s i := by
    by_cases h : l ∈ bcgcSupport n s i <;> simp [bcgcMatrix_apply, h]
  rw [hiff, mem_bcgcSupport_iff_sub_mod_lt]

private lemma fin_sub_val {n : ℕ} (l i : Fin n) : (l - i).1 = (l.1 + n - i.1) % n := by
  rw [Fin.val_sub]; have hi := i.2; congr 1; omega

/-- Eq. `\eqref{MatrixB-nd}`: For every worker $i < n - s - 1$ in the block $\mathbf{B}_1$, row $i$
of $\mathbf{B}$ coincides with row $i$ of `Matrix.rowCirculant` generated by $\mathbf{b}_0$. -/
theorem bcgcMatrix_row_eq_rowCirculant_of_lt {n s : ℕ} {i : Fin n} (hi : i.1 < n - s - 1) :
    bcgcMatrix n s i =
      Matrix.rowCirculant (bcgcMatrix n s ⟨0, Nat.zero_lt_of_lt i.2⟩) i := by
  ext l
  have hn_pos : 0 < n := Nat.zero_lt_of_lt i.2
  have h0 : (0 : ℕ) < n - s - 1 := by omega
  simp only [bcgcMatrix_apply, Matrix.rowCirculant_apply, mem_bcgcSupport_iff_sub_mod_lt,
    bcgcSupportLen_of_lt hi, bcgcSupportLen_of_lt (i := ⟨0, hn_pos⟩) h0, fin_sub_val]
  have hmod : ((l.1 + n - i.1) % n + n - 0) % n = (l.1 + n - i.1) % n := by
    rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_mod]
  simp only [hmod]

/-- Eq. `\eqref{MatrixB}`: In the divisible case $(s + 1) \mid n$ with $s < n$, $\mathbf{B}$ equals
`Matrix.rowCirculant` generated by its first row $\mathbf{b}_0$. -/
theorem bcgcMatrix_eq_rowCirculant_of_dvd {n s : ℕ} (hdvd : (s + 1) ∣ n) (hs : s < n) :
    bcgcMatrix n s = Matrix.rowCirculant (bcgcMatrix n s ⟨0, by omega⟩) := by
  ext i l
  simp only [bcgcMatrix_apply, Matrix.rowCirculant_apply, mem_bcgcSupport_iff_sub_mod_lt,
    bcgcSupportLen_of_dvd hdvd hs, fin_sub_val]
  have hmod : ((l.1 + n - i.1) % n + n - 0) % n = (l.1 + n - i.1) % n := by
    rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_mod]
  simp only [hmod]

end CyclicSupportAndMatrix

/-! ### Class-Support Partitions and Balance (Propositions 3.4 & 3.5) -/

section PartitionAndBalance

/-- Exact membership criterion for the unique worker $i \in K_j$ with $l \in S_i$:
$(l - j) \bmod n \in [q(s + 1), q(s + 1) + L_i)$. -/
theorem mem_bcgcSupport_iff_interval_of_mem_bcgcClass {n s : ℕ} (hs : s < n)
    {j : Fin (s + 1)} {i l : Fin n} (hi : i ∈ bcgcClass n s j) :
    l ∈ bcgcSupport n s i ↔
      (i.1 / (s + 1)) * (s + 1) ≤ (l.1 + n - j.1) % n ∧
        (l.1 + n - j.1) % n < (i.1 / (s + 1)) * (s + 1) + bcgcSupportLen n s i := by
  rw [mem_bcgcClass_iff] at hi
  have hj_lt : j.1 < n := lt_of_lt_of_le j.2 hs
  have hi_eq : i.1 = j.1 + (i.1 / (s + 1)) * (s + 1) := by
    rw [← hi, add_comm, mul_comm, Nat.div_add_mod]
  have hupper : (i.1 / (s + 1)) * (s + 1) + bcgcSupportLen n s i ≤ n :=
    mul_div_add_bcgcSupportLen_le_n n s i
  rw [bcgcSupport_def, Finset.mem_image]
  constructor
  · rintro ⟨t, ht, hEq⟩
    rw [Finset.mem_range] at ht
    have hval : (i.1 + t) % n = l.1 := congrArg Fin.val hEq
    have hqt_lt : (i.1 / (s + 1)) * (s + 1) + t < n := by omega
    have hval' : (j.1 + ((i.1 / (s + 1)) * (s + 1) + t)) % n = l.1 := by
      rw [← add_assoc, ← hi_eq, hval]
    have hd : (l.1 + n - j.1) % n = (i.1 / (s + 1)) * (s + 1) + t := by
      rw [← hval', add_mod_sub_self_mod hj_lt hqt_lt]
    omega
  · rintro ⟨hle, hlt⟩
    let t := (l.1 + n - j.1) % n - (i.1 / (s + 1)) * (s + 1)
    refine ⟨t, Finset.mem_range.mpr (by omega), ?_⟩
    ext; dsimp
    have hqt : i.1 + t = j.1 + (l.1 + n - j.1) % n := by omega
    rw [hqt]; exact add_sub_mod_mod hj_lt l.2

/-- Exact characterization of the unique worker $i \in K_j$ whose support $S_i$ contains $l$:
$i = j + \min(\lfloor ((l - j) \bmod n) / (s + 1) \rfloor, |K_j| - 1)(s + 1)$. -/
theorem mem_bcgcClass_and_mem_bcgcSupport_iff {n s : ℕ} (hs : s < n)
    (j : Fin (s + 1)) (i l : Fin n) :
    i ∈ bcgcClass n s j ∧ l ∈ bcgcSupport n s i ↔
      i.1 = j.1 +
        min (((l.1 + n - j.1) % n) / (s + 1)) (#(bcgcClass n s j) - 1) * (s + 1) := by
  set m := #(bcgcClass n s j)
  set d := (l.1 + n - j.1) % n
  have hm_pos : 1 ≤ m := one_le_card_bcgcClass hs j
  have hd_lt : d < n := Nat.mod_lt _ (Nat.zero_lt_of_lt l.2)
  constructor
  · rintro ⟨hi, hl⟩
    rw [mem_bcgcSupport_iff_interval_of_mem_bcgcClass hs hi] at hl
    rw [mem_bcgcClass_iff] at hi
    set q := i.1 / (s + 1)
    have hi_eq : i.1 = j.1 + q * (s + 1) := by rw [← hi, add_comm, mul_comm, Nat.div_add_mod]
    have hj_eq : (⟨i.1 % (s + 1), Nat.mod_lt _ (Nat.succ_pos s)⟩ : Fin (s + 1)) = j := Fin.ext hi
    have hq_lt : q < m := by simpa only [m, hj_eq] using div_lt_card_bcgcClass_mod n s i
    have hL_def : bcgcSupportLen n s i =
        if q + 1 < m then s + 1 else n - (m - 1) * (s + 1) := by
      rw [bcgcSupportLen_def]; dsimp [q, m]; rw [hj_eq]
    rw [hL_def] at hl
    change q * (s + 1) ≤ d ∧ d < q * (s + 1) + _ at hl
    by_cases hqm : q + 1 < m
    · simp only [hqm, ↓reduceIte] at hl
      have h1 : q ≤ d / (s + 1) := (Nat.le_div_iff_mul_le (by omega)).mpr hl.1
      have h2 : d / (s + 1) < q + 1 :=
        (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.add_one_mul]; exact hl.2)
      have hmin : min (d / (s + 1)) (m - 1) = q := by omega
      rw [hmin, hi_eq]
    · simp only [hqm, ↓reduceIte] at hl
      have hq_eq : q = m - 1 := by omega
      have hd_div : m - 1 ≤ d / (s + 1) :=
        (Nat.le_div_iff_mul_le (by omega)).mpr (hq_eq ▸ hl.1)
      have hmin : min (d / (s + 1)) (m - 1) = q := by omega
      rw [hmin, hi_eq]
  · intro hi_eq
    set q := min (d / (s + 1)) (m - 1)
    have hq_lt : q < m := by omega
    have hi_class : i ∈ bcgcClass n s j := by
      rw [mem_bcgcClass_iff, hi_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]
    refine ⟨hi_class, ?_⟩
    rw [mem_bcgcSupport_iff_interval_of_mem_bcgcClass hs hi_class]
    have hi_div : i.1 / (s + 1) = q := by
      rw [hi_eq, ← bcgcClassWorker_def, bcgcClassWorker_div]
    have hL_def : bcgcSupportLen n s i =
        if q + 1 < m then s + 1 else n - (m - 1) * (s + 1) := by
      have hj_eq : (⟨i.1 % (s + 1), Nat.mod_lt _ (Nat.succ_pos s)⟩ : Fin (s + 1)) = j :=
        Fin.ext (mem_bcgcClass_iff.mp hi_class)
      rw [bcgcSupportLen_def]; dsimp [m]; rw [hj_eq, hi_div]
    rw [hi_div, hL_def]
    change q * (s + 1) ≤ d ∧ d < q * (s + 1) + _
    have hdivmod : (d / (s + 1)) * (s + 1) + d % (s + 1) = d := by
      rw [mul_comm]; exact Nat.div_add_mod d (s + 1)
    have hmod : d % (s + 1) < s + 1 := Nat.mod_lt d (by omega)
    by_cases hqm : q + 1 < m
    · simp only [hqm, ↓reduceIte]
      have hq_eq : q = d / (s + 1) := by omega
      rw [hq_eq]; omega
    · simp only [hqm, ↓reduceIte]
      have hq_eq : q = m - 1 := by omega
      have hd_div : m - 1 ≤ d / (s + 1) := by omega
      have hmul := Nat.mul_le_mul_right (s + 1) hd_div
      rw [hq_eq]; omega

/-- Proposition 3.4 (`\label{partition1}`, unique covering worker): For each $j$ and chunk $l$,
there exists a unique worker $i \in K_j$ with $l \in S_i$. -/
theorem existsUnique_mem_bcgcClass_mem_bcgcSupport {n s : ℕ} (hs : s < n)
    (j : Fin (s + 1)) (l : Fin n) :
    ∃! i : Fin n, i ∈ bcgcClass n s j ∧ l ∈ bcgcSupport n s i := by
  set m := #(bcgcClass n s j)
  set d := (l.1 + n - j.1) % n
  set q := min (d / (s + 1)) (m - 1)
  have hm_pos : 1 ≤ m := one_le_card_bcgcClass hs j
  have hq_lt : q < m := by omega
  have hq_lt_ite :
      q < (if j.1 < n % (s + 1) then n / (s + 1) + 1 else n / (s + 1)) := by
    rwa [← card_bcgcClass_eq_ite]
  have hi₀_lt : j.1 + q * (s + 1) < n := (bcgcClassWorker_lt_iff n s j q).mpr hq_lt_ite
  let i₀ : Fin n := ⟨j.1 + q * (s + 1), hi₀_lt⟩
  refine ⟨i₀, (mem_bcgcClass_and_mem_bcgcSupport_iff hs j i₀ l).mpr rfl, fun i hi ↦ ?_⟩
  ext; exact (mem_bcgcClass_and_mem_bcgcSupport_iff hs j i l).mp hi

/-- Proposition 3.4 (`\label{partition1}`, pairwise disjointness): $\{S_i \mid i \in K_j\}$ are
pairwise disjoint. -/
theorem pairwiseDisjoint_bcgcSupport_on_bcgcClass {n s : ℕ} (hs : s < n)
    (j : Fin (s + 1)) :
    (bcgcClass n s j : Set (Fin n)).PairwiseDisjoint (bcgcSupport n s) := by
  intro i₁ hi₁ i₂ hi₂ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro l hl₁ hl₂
  have h1 := (mem_bcgcClass_and_mem_bcgcSupport_iff hs j i₁ l).mp ⟨hi₁, hl₁⟩
  have h2 := (mem_bcgcClass_and_mem_bcgcSupport_iff hs j i₂ l).mp ⟨hi₂, hl₂⟩
  exact hne (Fin.ext (h1.trans h2.symm))

/-- Proposition 3.4 (`\label{partition1}`, covering): $\bigcup_{i \in K_j} S_i = [n]$. -/
theorem biUnion_bcgcSupport_bcgcClass_eq_univ {n s : ℕ} (hs : s < n)
    (j : Fin (s + 1)) :
    (bcgcClass n s j).biUnion (bcgcSupport n s) = Finset.univ := by
  ext l
  simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
  obtain ⟨i, hi, _⟩ := existsUnique_mem_bcgcClass_mem_bcgcSupport hs j l
  exact ⟨i, hi.1, hi.2⟩

/-- Proposition 3.4 (`\label{partition1}`, partition formulation): For every $j$, $\{S_i \mid
i \in K_j\}$ partitions $[n]$. -/
theorem isFinsetPartition_bcgcSupport_bcgcClass {n s : ℕ} (hs : s < n)
    (j : Fin (s + 1)) :
    IsFinsetPartition Finset.univ (bcgcClass n s j) (bcgcSupport n s) :=
  isFinsetPartition_iff.mpr
    ⟨fun i _ ↦ bcgcSupport_nonempty n s i,
      pairwiseDisjoint_bcgcSupport_on_bcgcClass hs j,
      biUnion_bcgcSupport_bcgcClass_eq_univ hs j⟩

/-- For any $R \subseteq [n]$, $\sum_{i \in R} \mathbf{b}_i = \mathbf{1}_{1 \times n}$ iff
$\{S_i \mid i \in R\}$ partitions $[n]$. -/
theorem sum_bcgcMatrix_eq_onesVec_iff_isFinsetPartition (n s : ℕ) (R : Finset (Fin n)) :
    ∑ i ∈ R, bcgcMatrix n s i = onesVec n ↔
      IsFinsetPartition Finset.univ R (bcgcSupport n s) := by
  have hfn : ∑ i ∈ R, bcgcMatrix n s i = ∑ i ∈ R, indicatorVec (bcgcSupport n s i) :=
    Finset.sum_congr rfl fun i _ ↦ bcgcMatrix_row_eq_indicatorVec n s i
  rw [hfn]
  exact sum_indicatorVec_eq_onesVec_iff_isFinsetPartition (fun i _ ↦ bcgcSupport_nonempty n s i)

/-- Proposition 3.4 (`\label{partition1}`, row-sum formulation): When $s < n$, for every class
$j \in \{0, \ldots, s\}$, $\sum_{i \in K_j} \mathbf{b}_i = \mathbf{1}_{1 \times n}$. -/
theorem sum_bcgcClass_bcgcMatrix_eq_onesVec {n s : ℕ} (hs : s < n)
    (j : Fin (s + 1)) :
    ∑ i ∈ bcgcClass n s j, bcgcMatrix n s i = onesVec n :=
  (sum_bcgcMatrix_eq_onesVec_iff_isFinsetPartition n s (bcgcClass n s j)).mpr
    (isFinsetPartition_bcgcSupport_bcgcClass hs j)

/-- When $s < n$, $\mathbf{B}$ satisfies the $\mathbf{B}$-span condition for $s$ stragglers. -/
theorem satisfiesBSpan_bcgcMatrix {n s : ℕ} (hs : s < n) :
    SatisfiesBSpan (bcgcMatrix n s) s :=
  satisfiesBSpan_of_pairwiseDisjoint_of_sum_eq_onesVec
    (pairwiseDisjoint_bcgcClass n s) (sum_bcgcClass_bcgcMatrix_eq_onesVec hs)

/-- `hammingNorm` of a real row vector equals `#(suppVec x)`. -/
theorem hammingNorm_eq_card_suppVec {m : ℕ} (x : Fin m → ℝ) :
    hammingNorm x = #(suppVec x) := by
  classical
  rw [TauCeti.hammingNorm_eq_ncard_support, ← Set.ncard_coe_finset]
  congr 1; ext i; simp [Function.mem_support, mem_suppVec_iff]

/-- Total number $\mathrm{nnzr}(\mathbf{B}) = \sum_{i=0}^{m-1} \|\mathbf{b}_i\|_0$ of nonzero
entries of $\mathbf{B} \in \mathbb{R}^{m \times n}$. -/
noncomputable def nnzr {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) : ℕ :=
  ∑ i : Fin m, hammingNorm (B i)

theorem nnzr_def {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) :
    nnzr B = ∑ i : Fin m, hammingNorm (B i) := by rfl

/-- $\mathrm{nnzr}(\mathbf{B})$ equals the sum of column Hamming weights
$\sum_{l=0}^{n-1} \|\mathbf{B}^{\top} e_l\|_0$. -/
theorem nnzr_eq_sum_hammingNorm_transpose {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) :
    nnzr B = ∑ l : Fin n, hammingNorm (Bᵀ l) := by
  classical
  have h1 : ∀ i : Fin m,
      hammingNorm (B i) = ∑ l : Fin n, if B i l ≠ 0 then (1 : ℕ) else 0 := fun i ↦ by
    rw [hammingNorm, Finset.card_filter]
  have h2 : ∀ l : Fin n,
      hammingNorm (Bᵀ l) = ∑ i : Fin m, if B i l ≠ 0 then (1 : ℕ) else 0 := fun l ↦ by
    rw [hammingNorm, Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.transpose_apply]
    by_cases h : B i l ≠ 0 <;> simp [h]
  simp_rw [nnzr_def, h1, h2]
  exact Finset.sum_comm

/-- The Hamming weight of row $i$ of $\mathbf{B}$ equals $L_i$. -/
@[simp]
theorem hammingNorm_bcgcMatrix_row (n s : ℕ) (i : Fin n) :
    hammingNorm (bcgcMatrix n s i) = bcgcSupportLen n s i := by
  rw [hammingNorm_eq_card_suppVec, suppVec_bcgcMatrix_row, card_bcgcSupport]

/-- Proposition 3.5 (`\label{prop:balance}`, divisible row weights): When $(s + 1) \mid n$ and
$s < n$, every row of $\mathbf{B}$ has Hamming weight $s + 1$. -/
theorem hammingNorm_bcgcMatrix_row_of_dvd {n s : ℕ} (hdvd : (s + 1) ∣ n) (hs : s < n)
    (i : Fin n) :
    hammingNorm (bcgcMatrix n s i) = s + 1 := by
  rw [hammingNorm_bcgcMatrix_row, bcgcSupportLen_of_dvd hdvd hs]

/-- Proposition 3.5 (`\label{prop:balance}`, column weights): When $s < n$, every column $l$ of
$\mathbf{B}$ has Hamming weight $s + 1$. -/
theorem hammingNorm_bcgcMatrix_col {n s : ℕ} (hs : s < n) (l : Fin n) :
    hammingNorm ((bcgcMatrix n s)ᵀ l) = s + 1 := by
  classical
  have hcast : (hammingNorm ((bcgcMatrix n s)ᵀ l) : ℝ) = (s + 1 : ℕ) := by
    rw [hammingNorm, Finset.card_filter, Nat.cast_sum]
    have hentry : ∀ i : Fin n,
        ((if (bcgcMatrix n s)ᵀ l i ≠ 0 then 1 else 0 : ℕ) : ℝ) = bcgcMatrix n s i l := fun i ↦ by
      rw [Matrix.transpose_apply]
      by_cases h : l ∈ bcgcSupport n s i <;> simp [bcgcMatrix_apply, h]
    simp_rw [hentry]
    have hDisj :
        ((Finset.univ : Finset (Fin (s + 1))) : Set (Fin (s + 1))).PairwiseDisjoint
          (bcgcClass n s) := by simpa using pairwiseDisjoint_bcgcClass n s
    rw [← biUnion_bcgcClass_eq_univ n s, Finset.sum_biUnion hDisj]
    have hclass : ∀ j : Fin (s + 1), ∑ i ∈ bcgcClass n s j, bcgcMatrix n s i l = 1 := fun j ↦ by
      have hsum := congrFun (sum_bcgcClass_bcgcMatrix_eq_onesVec hs j) l
      simpa only [bcgcMatrix_row_eq_indicatorVec,
        Finset.sum_apply l (bcgcClass n s j) (fun i ↦ indicatorVec (bcgcSupport n s i)),
        onesVec_apply] using hsum
    simp_rw [hclass]; simp
  exact Nat.cast_injective hcast

/-- Proposition 3.5 (`\label{prop:balance}`, total load): When $s < n$,
$\mathrm{nnzr}(\mathbf{B}) = n(s + 1)$. -/
theorem nnzr_bcgcMatrix {n s : ℕ} (hs : s < n) :
    nnzr (bcgcMatrix n s) = n * (s + 1) := by
  rw [nnzr_eq_sum_hammingNorm_transpose]
  simp_rw [hammingNorm_bcgcMatrix_col hs]
  simp

/-- Proposition 3.5 (`\label{prop:balance}`, column weight lower bound): For any $\mathbf{B}$
satisfying the $\mathbf{B}$-span condition for $s$ stragglers, every column $l$ has Hamming weight
at least $s + 1$. -/
theorem add_one_le_hammingNorm_transpose_of_satisfiesBSpan {n k s : ℕ}
    {B : Matrix (Fin n) (Fin k) ℝ} (hB : SatisfiesBSpan B s) (l : Fin k) :
    s + 1 ≤ hammingNorm (Bᵀ l) := by
  classical
  by_contra! hlt
  set C := Finset.univ.filter (fun i : Fin n ↦ B i l ≠ 0)
  have hwt : hammingNorm (Bᵀ l) = #C := by
    rw [hammingNorm]; simp_rw [Matrix.transpose_apply]; rfl
  have hC_le : #C ≤ s := Nat.le_of_lt_succ (hwt ▸ hlt)
  have hCompl : n - s ≤ #(Cᶜ) := by rw [Finset.card_compl, Fintype.card_fin]; omega
  obtain ⟨a, ha⟩ := hB.exists_isDecodingVector_of_le hCompl
  have hcol : Matrix.vecMul a B l = onesVec k l := congrFun ha.vecMul_eq_onesVec l
  rw [onesVec_apply, Matrix.vecMul, dotProduct] at hcol
  have hzero : ∑ i : Fin n, a i * B i l = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi : i ∈ C
    · have hinot : i ∉ Cᶜ := by simp [hi]
      rw [ha.eq_zero_of_notMem hinot, zero_mul]
    · simp only [C, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
      rw [hi, mul_zero]
  linarith

/-- Proposition 3.5 (`\label{prop:balance}`, minimal total load): For any $\mathbf{B}$
satisfying the $\mathbf{B}$-span condition for $s$ stragglers,
$\mathrm{nnzr}(\mathbf{B}) \ge k(s + 1)$. -/
theorem mul_add_one_le_nnzr_of_satisfiesBSpan {n k s : ℕ}
    {B : Matrix (Fin n) (Fin k) ℝ} (hB : SatisfiesBSpan B s) :
    k * (s + 1) ≤ nnzr B := by
  rw [nnzr_eq_sum_hammingNorm_transpose]
  calc
    k * (s + 1) = ∑ _l : Fin k, (s + 1) := by simp
    _ ≤ ∑ l : Fin k, hammingNorm (Bᵀ l) :=
      Finset.sum_le_sum fun l _ ↦ add_one_le_hammingNorm_transpose_of_satisfiesBSpan hB l

end PartitionAndBalance

end Papers.arxiv_2610_20087
