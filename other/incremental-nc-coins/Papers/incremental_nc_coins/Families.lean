/-
Copyright (c) 2026 Marc Duponcheel and Luc Duponcheel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marc Duponcheel, Luc Duponcheel
-/
module

public import Papers.incremental_nc_coins.DefsLemmasTheorems

/-!
# Infinite Families of Incremental Cyclic Latin Squares ($F_1$–$F_4$)

Constructs and verifies four infinite families of incremental cyclic Latin squares
`cyclicLatinSquare σ : LatinSquare (Fin n)` covering all `n ≥ 4` except `n ∈ {4, 6, 8, 9, 15, 21}`:

- **Family $F_1$ (`case_fam1`):** `n % 6 = 1 ∨ n % 6 = 5` (all `n ≥ 5`).
- **Family $F_2$ (`case_fam2`):** `n % 6 = 2 ∨ n % 6 = 4` for `n ≥ 10`.
- **Family $F_3$ (`case_fam3`):** `n % 6 = 3` for `n ≥ 27`.
- **Family $F_4$ (`case_fam4`):** `n % 6 = 0` for `n ≥ 12`.
-/

namespace Papers.incremental_nc_coins

public section

variable {n : ℕ}

/-! ### Family $F_1$: `n % 6 = 1 ∨ n % 6 = 5` -/

/-- Column function for Family $F_1$, computing `(-2 * j) % n`. -/
def cf1 (j : Fin n) : ℕ :=
  if j.val = 0 then 0
  else if 2 * j.val < n then n - 2 * j.val
  else 2 * n - 2 * j.val

private lemma cf1_prop (j : Fin n) :
    (j.val = 0 ∧ cf1 j = 0) ∨
    (j.val > 0 ∧ 2 * j.val < n ∧ cf1 j = n - 2 * j.val) ∨
    (j.val > 0 ∧ 2 * j.val ≥ n ∧ cf1 j = 2 * n - 2 * j.val) := by
  dsimp only [cf1]
  split_ifs <;> omega

/-- **Family $F_1$:** Existence of an incremental cyclic `LatinSquare (Fin n)` whenever
`n % 6 = 1 ∨ n % 6 = 5`. -/
theorem case_fam1 (hmod : n % 6 = 1 ∨ n % 6 = 5) :
    ∃ σ : Equiv.Perm (Fin n),
      IsCyclic (cyclicLatinSquare σ) ∧ IsIncremental (cyclicLatinSquare σ) := by
  apply exists_cyclic_incremental_of_majorants cf1 (splitMod cf1) (splitMod cf1)
  · intro j; have := cf1_prop j; omega
  · intro j₁ j₂ heq
    have := cf1_prop j₁; have := cf1_prop j₂
    exact Fin.ext (by omega)
  · intro _; exact le_rfl
  · intro _; exact le_rfl
  · intro ij₁ ij₂ hs hfeq
    apply cell_ext_of_sum hs; dsimp only [sumOf] at hs
    have := cf1_prop ij₁.2; have := cf1_prop ij₂.2
    have := splitMod_prop cf1 ij₁; have := splitMod_prop cf1 ij₂
    omega
  · intro ij₁ ij₂ hd hfeq
    apply cell_ext_of_diff hd; dsimp only [diffOf] at hd
    have := cf1_prop ij₁.2; have := cf1_prop ij₂.2
    have := splitMod_prop cf1 ij₁; have := splitMod_prop cf1 ij₂
    omega

/-! ### Family $F_2$: `n % 6 = 2 ∨ n % 6 = 4`, `n ≥ 10` -/

/-- Column function for Family $F_2$. -/
def cf2 (j : Fin n) : ℕ :=
  let m := n / 2
  if j.val < m then
    if 2 * j.val + m + 1 < n then 2 * j.val + m + 1
    else 2 * j.val + m + 1 - n
  else
    if 2 * (j.val - m) + m + 4 < n then 2 * (j.val - m) + m + 4
    else 2 * (j.val - m) + m + 4 - n

/-- Sum-diagonal majorant for Family $F_2$. -/
def fs2 (ij : Fin n × Fin n) : ℕ :=
  if ij.1.val < 3 ∧ ij.2.val ≥ n - 3 then ij.2.val - (n - 3)
  else splitMod cf2 ij

/-- Difference-diagonal majorant for Family $F_2$. -/
def fd2 (ij : Fin n × Fin n) : ℕ :=
  if ij.1.val = n - 1 ∧ ij.2.val = n - 1 then 1
  else splitMod cf2 ij

private lemma cf2_lt (j : Fin n) (hj : j.val < n / 2) :
    (2 * j.val + n / 2 + 1 < n ∧ cf2 j = 2 * j.val + n / 2 + 1) ∨
    (2 * j.val + n / 2 + 1 ≥ n ∧ cf2 j = 2 * j.val + n / 2 + 1 - n) := by
  dsimp only [cf2]
  split_ifs <;> omega

private lemma cf2_ge (j : Fin n) (hj : ¬ j.val < n / 2) :
    (2 * (j.val - n / 2) + n / 2 + 4 < n ∧
      cf2 j = 2 * (j.val - n / 2) + n / 2 + 4) ∨
    (2 * (j.val - n / 2) + n / 2 + 4 ≥ n ∧
      cf2 j = 2 * (j.val - n / 2) + n / 2 + 4 - n) := by
  dsimp only [cf2]
  split_ifs <;> omega

private lemma cf2_lt_prop (ij : Fin n × Fin n) (hge : n ≥ 10) (heven : n % 2 = 0)
    (hj : ij.2.val < n / 2) :
    fs2 ij = splitMod cf2 ij ∧
    fd2 ij = splitMod cf2 ij ∧
    splitMod cf2 ij < n ∧
    (splitMod cf2 ij = ij.1.val + 2 * ij.2.val + n / 2 + 1 ∨
     splitMod cf2 ij + n = ij.1.val + 2 * ij.2.val + n / 2 + 1 ∨
     splitMod cf2 ij + 2 * n = ij.1.val + 2 * ij.2.val + n / 2 + 1) := by
  have hc := cf2_lt ij.2 hj
  have hv := splitMod_prop cf2 ij
  have hs : fs2 ij = splitMod cf2 ij := by
    dsimp only [fs2]; generalize splitMod cf2 ij = l; split_ifs <;> omega
  have hd : fd2 ij = splitMod cf2 ij := by
    dsimp only [fd2]; generalize splitMod cf2 ij = l; split_ifs <;> omega
  omega

private lemma fs2_ge_prop (ij : Fin n × Fin n) (hge : n ≥ 10) (heven : n % 2 = 0)
    (hj : ¬ ij.2.val < n / 2) :
    fs2 ij ≤ splitMod cf2 ij ∧ fs2 ij < n ∧
    ((ij.1.val < 3 ∧ ij.2.val ≥ n - 3 ∧ fs2 ij = ij.2.val - (n - 3)) ∨
     ((ij.1.val ≥ 3 ∨ ij.2.val < n - 3) ∧
      (fs2 ij + n = ij.1.val + 2 * ij.2.val + n / 2 + 4 ∨
       fs2 ij + 2 * n = ij.1.val + 2 * ij.2.val + n / 2 + 4 ∨
       fs2 ij + 3 * n = ij.1.val + 2 * ij.2.val + n / 2 + 4))) := by
  have hc := cf2_ge ij.2 hj
  have hv := splitMod_prop cf2 ij
  dsimp only [fs2]
  split_ifs <;> omega

private lemma fd2_ge_prop (ij : Fin n × Fin n) (hge : n ≥ 10) (heven : n % 2 = 0)
    (hj : ¬ ij.2.val < n / 2) :
    fd2 ij ≤ splitMod cf2 ij ∧ fd2 ij < n ∧
    ((ij.1.val = n - 1 ∧ ij.2.val = n - 1 ∧ fd2 ij = 1) ∨
     (ij.1.val + ij.2.val < 2 * n - 2 ∧
      (fd2 ij + n = ij.1.val + 2 * ij.2.val + n / 2 + 4 ∨
       fd2 ij + 2 * n = ij.1.val + 2 * ij.2.val + n / 2 + 4 ∨
       fd2 ij + 3 * n = ij.1.val + 2 * ij.2.val + n / 2 + 4))) := by
  have hc := cf2_ge ij.2 hj
  have hv := splitMod_prop cf2 ij
  dsimp only [fd2]
  split_ifs <;> omega

/-- **Family $F_2$:** Existence of an incremental cyclic `LatinSquare (Fin n)` whenever
`n % 6 = 2 ∨ n % 6 = 4` and `n ≥ 10`. -/
theorem case_fam2 (hmod : n % 6 = 2 ∨ n % 6 = 4) (hge : n ≥ 10) :
    ∃ σ : Equiv.Perm (Fin n),
      IsCyclic (cyclicLatinSquare σ) ∧ IsIncremental (cyclicLatinSquare σ) := by
  have heven : n % 2 = 0 := by omega
  apply exists_cyclic_incremental_of_majorants cf2 fs2 fd2
  · intro j
    by_cases h1 : j.val < n / 2
    · have := cf2_lt j h1; omega
    · have := cf2_ge j h1; omega
  · intro j₁ j₂ heq
    apply Fin.ext
    by_cases h1 : j₁.val < n / 2 <;> by_cases h2 : j₂.val < n / 2
    · have := cf2_lt j₁ h1; have := cf2_lt j₂ h2; omega
    · have := cf2_lt j₁ h1; have := cf2_ge j₂ h2; omega
    · have := cf2_ge j₁ h1; have := cf2_lt j₂ h2; omega
    · have := cf2_ge j₁ h1; have := cf2_ge j₂ h2; omega
  · intro ij
    by_cases h1 : ij.2.val < n / 2
    · exact (cf2_lt_prop ij hge heven h1).1.le
    · exact (fs2_ge_prop ij hge heven h1).1
  · intro ij
    by_cases h1 : ij.2.val < n / 2
    · exact (cf2_lt_prop ij hge heven h1).2.1.le
    · exact (fd2_ge_prop ij hge heven h1).1
  · intro ij₁ ij₂ hs hfeq
    apply cell_ext_of_sum hs; dsimp only [sumOf] at hs
    by_cases h1 : ij₁.2.val < n / 2 <;> by_cases h2 : ij₂.2.val < n / 2
    · have := cf2_lt_prop ij₁ hge heven h1
      have := cf2_lt_prop ij₂ hge heven h2; omega
    · have := cf2_lt_prop ij₁ hge heven h1
      have := fs2_ge_prop ij₂ hge heven h2; omega
    · have := fs2_ge_prop ij₁ hge heven h1
      have := cf2_lt_prop ij₂ hge heven h2; omega
    · have := fs2_ge_prop ij₁ hge heven h1
      have := fs2_ge_prop ij₂ hge heven h2; omega
  · intro ij₁ ij₂ hd hfeq
    apply cell_ext_of_diff hd; dsimp only [diffOf] at hd
    by_cases h1 : ij₁.2.val < n / 2 <;> by_cases h2 : ij₂.2.val < n / 2
    · have := cf2_lt_prop ij₁ hge heven h1
      have := cf2_lt_prop ij₂ hge heven h2; omega
    · have := cf2_lt_prop ij₁ hge heven h1
      have := fd2_ge_prop ij₂ hge heven h2; omega
    · have := fd2_ge_prop ij₁ hge heven h1
      have := cf2_lt_prop ij₂ hge heven h2; omega
    · have := fd2_ge_prop ij₁ hge heven h1
      have := fd2_ge_prop ij₂ hge heven h2; omega

/-! ### Family $F_3$: `n % 6 = 3`, `n ≥ 27` -/

/-- Column function for Family $F_3$. -/
def cf3 (j : Fin n) : ℕ :=
  let k := n / 3
  if j.val < k then
    if 3 * j.val + 2 * k < n then 3 * j.val + 2 * k
    else 3 * j.val + 2 * k - n
  else if j.val < 2 * k then
    if 3 * (j.val - k) + 2 * k + 4 < n then 3 * (j.val - k) + 2 * k + 4
    else 3 * (j.val - k) + 2 * k + 4 - n
  else
    if 3 * (j.val - 2 * k) + 2 * k + 8 < n then 3 * (j.val - 2 * k) + 2 * k + 8
    else 3 * (j.val - 2 * k) + 2 * k + 8 - n

/-- Sum-diagonal majorant for Family $F_3$. -/
def fs3 (ij : Fin n × Fin n) : ℕ :=
  let l := splitMod cf3 ij
  let k := n / 3
  if ij.1.val < 4 ∧ (ij.2.val = n - 4 ∨ ij.2.val = n - 3) then l - k
  else if ij.1.val < 4 ∧ (ij.2.val = n - 2 ∨ ij.2.val = n - 1) then l - 2 * k
  else l

/-- Difference-diagonal majorant for Family $F_3$. -/
def fd3 (ij : Fin n × Fin n) : ℕ :=
  let l := splitMod cf3 ij
  let k := n / 3
  if ij.1.val ≥ n - 2 ∧ ij.2.val = n - 2 then l - 2 * k
  else if ij.1.val ≥ n - 2 ∧ ij.2.val = n - 1 then l - k
  else l

private lemma cf3_0 (j : Fin n) (hj : j.val < n / 3) :
    (3 * j.val + 2 * (n / 3) < n ∧ cf3 j = 3 * j.val + 2 * (n / 3)) ∨
    (3 * j.val + 2 * (n / 3) ≥ n ∧ cf3 j = 3 * j.val + 2 * (n / 3) - n) := by
  dsimp only [cf3]; split_ifs <;> omega

private lemma cf3_1 (j : Fin n) (hj1 : ¬ j.val < n / 3) (hj2 : j.val < 2 * (n / 3)) :
    (3 * (j.val - n / 3) + 2 * (n / 3) + 4 < n ∧
      cf3 j = 3 * (j.val - n / 3) + 2 * (n / 3) + 4) ∨
    (3 * (j.val - n / 3) + 2 * (n / 3) + 4 ≥ n ∧
      cf3 j = 3 * (j.val - n / 3) + 2 * (n / 3) + 4 - n) := by
  dsimp only [cf3]; split_ifs <;> omega

private lemma cf3_2 (j : Fin n) (hj1 : ¬ j.val < n / 3) (hj2 : ¬ j.val < 2 * (n / 3)) :
    (3 * (j.val - 2 * (n / 3)) + 2 * (n / 3) + 8 < n ∧
      cf3 j = 3 * (j.val - 2 * (n / 3)) + 2 * (n / 3) + 8) ∨
    (3 * (j.val - 2 * (n / 3)) + 2 * (n / 3) + 8 ≥ n ∧
      cf3 j = 3 * (j.val - 2 * (n / 3)) + 2 * (n / 3) + 8 - n) := by
  dsimp only [cf3]; split_ifs <;> omega

private lemma cf3_0_prop (ij : Fin n × Fin n) (hmod : n % 6 = 3) (hge : n ≥ 27)
    (hj : ij.2.val < n / 3) :
    fs3 ij = splitMod cf3 ij ∧
    fd3 ij = splitMod cf3 ij ∧
    splitMod cf3 ij < n ∧
    (splitMod cf3 ij = ij.1.val + 3 * ij.2.val + 2 * (n / 3) ∨
     splitMod cf3 ij + n = ij.1.val + 3 * ij.2.val + 2 * (n / 3) ∨
     splitMod cf3 ij + 2 * n = ij.1.val + 3 * ij.2.val + 2 * (n / 3)) := by
  have hs : fs3 ij = splitMod cf3 ij := by
    dsimp only [fs3]; generalize splitMod cf3 ij = l; split_ifs <;> omega
  have hd : fd3 ij = splitMod cf3 ij := by
    dsimp only [fd3]; generalize splitMod cf3 ij = l; split_ifs <;> omega
  have hc := cf3_0 ij.2 hj
  have hv := splitMod_prop cf3 ij
  omega

private lemma cf3_1_prop (ij : Fin n × Fin n) (hmod : n % 6 = 3) (hge : n ≥ 27)
    (hj1 : ¬ ij.2.val < n / 3) (hj2 : ij.2.val < 2 * (n / 3)) :
    fs3 ij = splitMod cf3 ij ∧
    fd3 ij = splitMod cf3 ij ∧
    splitMod cf3 ij < n ∧
    (splitMod cf3 ij + n = ij.1.val + 3 * ij.2.val + 2 * (n / 3) + 4 ∨
     splitMod cf3 ij + 2 * n = ij.1.val + 3 * ij.2.val + 2 * (n / 3) + 4 ∨
     splitMod cf3 ij + 3 * n = ij.1.val + 3 * ij.2.val + 2 * (n / 3) + 4) := by
  have hs : fs3 ij = splitMod cf3 ij := by
    dsimp only [fs3]; generalize splitMod cf3 ij = l; split_ifs <;> omega
  have hd : fd3 ij = splitMod cf3 ij := by
    dsimp only [fd3]; generalize splitMod cf3 ij = l; split_ifs <;> omega
  have hc := cf3_1 ij.2 hj1 hj2
  have hv := splitMod_prop cf3 ij
  omega

private lemma fs3_2_prop (ij : Fin n × Fin n) (hmod : n % 6 = 3) (hge : n ≥ 27)
    (hj1 : ¬ ij.2.val < n / 3) (hj2 : ¬ ij.2.val < 2 * (n / 3)) :
    fs3 ij < n ∧
    ((ij.1.val < 4 ∧ (ij.2.val = n - 4 ∨ ij.2.val = n - 3) ∧
        fs3 ij + 3 * n = ij.1.val + 3 * ij.2.val + n / 3 + 8) ∨
     (ij.1.val < 4 ∧ (ij.2.val = n - 2 ∨ ij.2.val = n - 1) ∧
        fs3 ij + 3 * n = ij.1.val + 3 * ij.2.val + 8) ∨
     ((ij.1.val ≥ 4 ∨ ij.2.val < n - 4) ∧
      (fs3 ij + 2 * n = ij.1.val + 3 * ij.2.val + 2 * (n / 3) + 8 ∨
       fs3 ij + 3 * n = ij.1.val + 3 * ij.2.val + 2 * (n / 3) + 8 ∨
       fs3 ij + 4 * n = ij.1.val + 3 * ij.2.val + 2 * (n / 3) + 8))) := by
  have hc := cf3_2 ij.2 hj1 hj2
  have hv := splitMod_prop cf3 ij
  dsimp only [fs3]
  split_ifs with h1 h2
  · refine ⟨by omega, Or.inl ⟨h1.1, h1.2, by omega⟩⟩
  · refine ⟨by omega, Or.inr (Or.inl ⟨h2.1, h2.2, by omega⟩)⟩
  · refine ⟨by omega, Or.inr (Or.inr ⟨by omega, by omega⟩)⟩

private lemma fd3_2_prop (ij : Fin n × Fin n) (hmod : n % 6 = 3) (hge : n ≥ 27)
    (hj1 : ¬ ij.2.val < n / 3) (hj2 : ¬ ij.2.val < 2 * (n / 3)) :
    fd3 ij < n ∧
    ((ij.1.val ≥ n - 2 ∧ ij.2.val = n - 2 ∧ fd3 ij + n = ij.1.val + 2) ∨
     (ij.1.val ≥ n - 2 ∧ ij.2.val = n - 1 ∧ fd3 ij + 2 * (n / 3) = ij.1.val + 5) ∨
     ((ij.1.val < n - 2 ∨ ij.2.val < n - 2) ∧
      (fd3 ij + 2 * n = ij.1.val + 3 * ij.2.val + 2 * (n / 3) + 8 ∨
       fd3 ij + 3 * n = ij.1.val + 3 * ij.2.val + 2 * (n / 3) + 8 ∨
       fd3 ij + 4 * n = ij.1.val + 3 * ij.2.val + 2 * (n / 3) + 8))) := by
  have hc := cf3_2 ij.2 hj1 hj2
  have hv := splitMod_prop cf3 ij
  dsimp only [fd3]
  split_ifs with h1 h2
  · refine ⟨by omega, Or.inl ⟨h1.1, h1.2, by omega⟩⟩
  · refine ⟨by omega, Or.inr (Or.inl ⟨h2.1, h2.2, by omega⟩)⟩
  · refine ⟨by omega, Or.inr (Or.inr ⟨by omega, by omega⟩)⟩

/-- **Family $F_3$:** Existence of an incremental cyclic `LatinSquare (Fin n)` whenever
`n % 6 = 3` and `n ≥ 27`. -/
theorem case_fam3 (hmod : n % 6 = 3) (hge : n ≥ 27) :
    ∃ σ : Equiv.Perm (Fin n),
      IsCyclic (cyclicLatinSquare σ) ∧ IsIncremental (cyclicLatinSquare σ) := by
  apply exists_cyclic_incremental_of_majorants cf3 fs3 fd3
  · intro j
    by_cases h1 : j.val < n / 3
    · have := cf3_0 j h1; omega
    · by_cases h2 : j.val < 2 * (n / 3)
      · have := cf3_1 j h1 h2; omega
      · have := cf3_2 j h1 h2; omega
  · intro j₁ j₂ heq
    apply Fin.ext
    by_cases h1a : j₁.val < n / 3 <;> by_cases h2a : j₂.val < n / 3
    · have := cf3_0 j₁ h1a; have := cf3_0 j₂ h2a; omega
    · by_cases h2b : j₂.val < 2 * (n / 3)
      · have := cf3_0 j₁ h1a; have := cf3_1 j₂ h2a h2b; omega
      · have := cf3_0 j₁ h1a; have := cf3_2 j₂ h2a h2b; omega
    · by_cases h1b : j₁.val < 2 * (n / 3)
      · have := cf3_1 j₁ h1a h1b; have := cf3_0 j₂ h2a; omega
      · have := cf3_2 j₁ h1a h1b; have := cf3_0 j₂ h2a; omega
    · by_cases h1b : j₁.val < 2 * (n / 3) <;> by_cases h2b : j₂.val < 2 * (n / 3)
      · have := cf3_1 j₁ h1a h1b; have := cf3_1 j₂ h2a h2b; omega
      · have := cf3_1 j₁ h1a h1b; have := cf3_2 j₂ h2a h2b; omega
      · have := cf3_2 j₁ h1a h1b; have := cf3_1 j₂ h2a h2b; omega
      · have := cf3_2 j₁ h1a h1b; have := cf3_2 j₂ h2a h2b; omega
  · intro ij; dsimp only [fs3]; generalize splitMod cf3 ij = l; split_ifs <;> omega
  · intro ij; dsimp only [fd3]; generalize splitMod cf3 ij = l; split_ifs <;> omega
  · intro ij₁ ij₂ hs hfeq
    apply cell_ext_of_sum hs; dsimp only [sumOf] at hs
    by_cases h1a : ij₁.2.val < n / 3 <;> by_cases h2a : ij₂.2.val < n / 3
    · have := cf3_0_prop ij₁ hmod hge h1a
      have := cf3_0_prop ij₂ hmod hge h2a; omega
    · by_cases h2b : ij₂.2.val < 2 * (n / 3)
      · have := cf3_0_prop ij₁ hmod hge h1a
        have := cf3_1_prop ij₂ hmod hge h2a h2b; omega
      · have := cf3_0_prop ij₁ hmod hge h1a
        have := fs3_2_prop ij₂ hmod hge h2a h2b; omega
    · by_cases h1b : ij₁.2.val < 2 * (n / 3)
      · have := cf3_1_prop ij₁ hmod hge h1a h1b
        have := cf3_0_prop ij₂ hmod hge h2a; omega
      · have := fs3_2_prop ij₁ hmod hge h1a h1b
        have := cf3_0_prop ij₂ hmod hge h2a; omega
    · by_cases h1b : ij₁.2.val < 2 * (n / 3) <;> by_cases h2b : ij₂.2.val < 2 * (n / 3)
      · have := cf3_1_prop ij₁ hmod hge h1a h1b
        have := cf3_1_prop ij₂ hmod hge h2a h2b; omega
      · have := cf3_1_prop ij₁ hmod hge h1a h1b
        have := fs3_2_prop ij₂ hmod hge h2a h2b; omega
      · have := fs3_2_prop ij₁ hmod hge h1a h1b
        have := cf3_1_prop ij₂ hmod hge h2a h2b; omega
      · have := fs3_2_prop ij₁ hmod hge h1a h1b
        have := fs3_2_prop ij₂ hmod hge h2a h2b; omega
  · intro ij₁ ij₂ hd hfeq
    apply cell_ext_of_diff hd; dsimp only [diffOf] at hd
    by_cases h1a : ij₁.2.val < n / 3 <;> by_cases h2a : ij₂.2.val < n / 3
    · have := cf3_0_prop ij₁ hmod hge h1a
      have := cf3_0_prop ij₂ hmod hge h2a; omega
    · by_cases h2b : ij₂.2.val < 2 * (n / 3)
      · have := cf3_0_prop ij₁ hmod hge h1a
        have := cf3_1_prop ij₂ hmod hge h2a h2b; omega
      · have := cf3_0_prop ij₁ hmod hge h1a
        have := fd3_2_prop ij₂ hmod hge h2a h2b; omega
    · by_cases h1b : ij₁.2.val < 2 * (n / 3)
      · have := cf3_1_prop ij₁ hmod hge h1a h1b
        have := cf3_0_prop ij₂ hmod hge h2a; omega
      · have := fd3_2_prop ij₁ hmod hge h1a h1b
        have := cf3_0_prop ij₂ hmod hge h2a; omega
    · by_cases h1b : ij₁.2.val < 2 * (n / 3) <;> by_cases h2b : ij₂.2.val < 2 * (n / 3)
      · have := cf3_1_prop ij₁ hmod hge h1a h1b
        have := cf3_1_prop ij₂ hmod hge h2a h2b; omega
      · have := cf3_1_prop ij₁ hmod hge h1a h1b
        have := fd3_2_prop ij₂ hmod hge h2a h2b; omega
      · have := fd3_2_prop ij₁ hmod hge h1a h1b
        have := cf3_1_prop ij₂ hmod hge h2a h2b; omega
      · have := fd3_2_prop ij₁ hmod hge h1a h1b
        have := fd3_2_prop ij₂ hmod hge h2a h2b; omega

/-! ### Family $F_4$: `n % 6 = 0`, `n ≥ 12` -/

/-- Column function for Family $F_4$. -/
def cf4 (j : Fin n) : ℕ :=
  let m := n / 2
  if j.val = 0 then n - 2
  else if j.val < m - 2 then 2 * j.val + 2
  else if j.val = m - 2 then 0
  else if j.val < n - 1 then 2 * (j.val - (m - 1)) + 1
  else 2

/-- Sum-diagonal majorant for Family $F_4$. -/
def fs4 (ij : Fin n × Fin n) : ℕ :=
  if ij.2.val = n / 2 - 1 ∧ ij.1.val < n - 1 then splitMod cf4 ij - 1
  else if ij.2.val = n - 5 ∧ sumOf ij < n then splitMod cf4 ij - (n / 2 - 2)
  else if ij.2.val = n - 1 ∧ ij.1.val < 2 then splitMod cf4 ij - 1
  else splitMod cf4 ij

/-- Difference-diagonal majorant for Family $F_4$. -/
def fd4 (ij : Fin n × Fin n) : ℕ :=
  let l := splitMod cf4 ij
  let m := n / 2
  let k := n / 3
  if 1 + k ≤ ij.2.val ∧ ij.2.val ≤ m - 3 ∧ ij.1.val ≥ k then l - 1
  else if ij.2.val = m - 1 + k ∧ ij.1.val ≥ k ∧ ij.1.val < 2 * k then l - 1
  else if ij.2.val = m - 1 + k ∧ ij.1.val ≥ 2 * k ∧ n = 12 then l - 4
  else if ij.2.val = m - 1 + k ∧ ij.1.val ≥ 2 * k ∧ n ≠ 12 then l - 5
  else if m + k ≤ ij.2.val ∧ ij.2.val ≤ n - 2 ∧ ij.1.val ≥ k then l - 2
  else l

private lemma cf4_lt (j : Fin n) (hj : j.val < n / 2 - 1) :
    (j.val = 0 ∧ cf4 j = n - 2) ∨
    (1 ≤ j.val ∧ j.val < n / 2 - 2 ∧ cf4 j = 2 * j.val + 2) ∨
    (j.val = n / 2 - 2 ∧ cf4 j = 0) := by
  dsimp only [cf4]
  split_ifs with h1 h2 h3
  · exact Or.inl ⟨h1, rfl⟩
  · exact Or.inr (Or.inl ⟨by omega, h2, rfl⟩)
  · exact Or.inr (Or.inr ⟨h3, rfl⟩)
  · omega
  · omega

private lemma cf4_ge (j : Fin n) (hge : n ≥ 12) (hj : ¬ j.val < n / 2 - 1) :
    (n / 2 - 1 ≤ j.val ∧ j.val < n - 1 ∧
      cf4 j = 2 * (j.val - (n / 2 - 1)) + 1) ∨
    (j.val = n - 1 ∧ cf4 j = 2) := by
  dsimp only [cf4]; split_ifs <;> omega

private lemma fs4_0_prop (ij : Fin n × Fin n) (hmod : n % 6 = 0) (hge : n ≥ 12)
    (hj : ij.2.val < n / 2 - 1) :
    fs4 ij < n ∧
    ((ij.2.val = 0 ∧ (fs4 ij = ij.1.val + n - 2 ∨ fs4 ij + 2 = ij.1.val)) ∨
     (1 ≤ ij.2.val ∧ ij.2.val < n / 2 - 2 ∧
      (fs4 ij = ij.1.val + 2 * ij.2.val + 2 ∨
       fs4 ij + n = ij.1.val + 2 * ij.2.val + 2)) ∨
     (ij.2.val = n / 2 - 2 ∧ fs4 ij = ij.1.val)) := by
  have hs : fs4 ij = splitMod cf4 ij := by
    unfold fs4 sumOf
    split_ifs <;> omega
  have hc := cf4_lt ij.2 hj
  have hv := splitMod_prop cf4 ij
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · refine ⟨by omega, Or.inl ⟨h1, by omega⟩⟩
  · refine ⟨by omega, Or.inr (Or.inl ⟨h1, h2, by omega⟩)⟩
  · refine ⟨by omega, Or.inr (Or.inr ⟨h1, by omega⟩)⟩

private lemma fs4_1_prop (ij : Fin n × Fin n) (hmod : n % 6 = 0) (hge : n ≥ 12)
    (hj1 : ¬ ij.2.val < n / 2 - 1) (hj2 : ij.2.val < n - 5) :
    fs4 ij < n ∧
    ((ij.2.val = n / 2 - 1 ∧ ij.1.val < n - 1 ∧ fs4 ij = ij.1.val) ∨
     (ij.2.val = n / 2 - 1 ∧ ij.1.val = n - 1 ∧ fs4 ij = 0) ∨
     (n / 2 ≤ ij.2.val ∧ ij.2.val < n - 5 ∧
      (fs4 ij + n = ij.1.val + 2 * ij.2.val + 3 ∨
       fs4 ij + 2 * n = ij.1.val + 2 * ij.2.val + 3))) := by
  have hc := cf4_ge ij.2 hge hj1
  have hv := splitMod_prop cf4 ij
  by_cases hs1 : ij.2.val = n / 2 - 1 ∧ ij.1.val < n - 1
  · have hs : fs4 ij = splitMod cf4 ij - 1 := by
      unfold fs4 sumOf; split_ifs; rfl
    refine ⟨by omega, Or.inl ⟨hs1.1, hs1.2, by omega⟩⟩
  · have hs : fs4 ij = splitMod cf4 ij := by
      unfold fs4 sumOf; split_ifs <;> omega
    by_cases hjm : ij.2.val = n / 2 - 1
    · refine ⟨by omega, Or.inr (Or.inl ⟨hjm, by omega, by omega⟩)⟩
    · refine ⟨by omega, Or.inr (Or.inr ⟨by omega, hj2, by omega⟩)⟩

private lemma fs4_2_prop (ij : Fin n × Fin n) (hmod : n % 6 = 0) (hge : n ≥ 12)
    (hj2 : ¬ ij.2.val < n - 5) :
    fs4 ij < n ∧
    ((ij.2.val = n - 5 ∧ ij.1.val < 5 ∧ fs4 ij = ij.1.val + n / 2 - 5) ∨
     (ij.2.val = n - 1 ∧ ij.1.val < 2 ∧ fs4 ij = ij.1.val + 1) ∨
     (ij.2.val = n - 1 ∧ ij.1.val ≥ 2 ∧
      (fs4 ij = ij.1.val + 2 ∨ fs4 ij + n = ij.1.val + 2)) ∨
     (ij.2.val < n - 1 ∧ (ij.2.val ≠ n - 5 ∨ ij.1.val ≥ 5) ∧
      (fs4 ij + n = ij.1.val + 2 * ij.2.val + 3 ∨
       fs4 ij + 2 * n = ij.1.val + 2 * ij.2.val + 3))) := by
  have hc := cf4_ge ij.2 hge (by omega)
  by_cases hjn1 : ij.2.val = n - 1
  · have hcval : cf4 ij.2 = 2 := by
      rcases hc with ⟨_, _, _⟩ | ⟨_, h⟩ <;> omega
    clear hc
    by_cases hi2 : ij.1.val < 2
    · have hs : fs4 ij = splitMod cf4 ij - 1 := by
        unfold fs4 sumOf; split_ifs <;> omega
      have hv := splitMod_prop cf4 ij
      refine ⟨by omega, Or.inr (Or.inl ⟨hjn1, hi2, by omega⟩)⟩
    · have hs : fs4 ij = splitMod cf4 ij := by
        unfold fs4 sumOf; split_ifs <;> omega
      have hv := splitMod_prop cf4 ij
      refine ⟨by omega, Or.inr (Or.inr (Or.inl ⟨hjn1, by omega, by omega⟩))⟩
  · have hcval : cf4 ij.2 = 2 * (ij.2.val - (n / 2 - 1)) + 1 := by
      rcases hc with ⟨_, _, h⟩ | ⟨_, _⟩ <;> omega
    clear hc
    by_cases hj5 : ij.2.val = n - 5 ∧ ij.1.val < 5
    · have hs : fs4 ij = splitMod cf4 ij - (n / 2 - 2) := by
        unfold fs4 sumOf; split_ifs <;> omega
      have hv := splitMod_prop cf4 ij
      refine ⟨by omega, Or.inl ⟨hj5.1, hj5.2, by omega⟩⟩
    · have hs : fs4 ij = splitMod cf4 ij := by
        unfold fs4 sumOf; split_ifs <;> omega
      have hv := splitMod_prop cf4 ij
      refine ⟨by omega, Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))⟩

private lemma fd4_0_prop (ij : Fin n × Fin n) (hmod : n % 6 = 0) (hge : n ≥ 12)
    (hj : ij.2.val < n / 2 - 1) :
    fd4 ij < n ∧
    ((ij.2.val = 0 ∧ (fd4 ij = ij.1.val + n - 2 ∨ fd4 ij + 2 = ij.1.val)) ∨
     (ij.2.val = n / 2 - 2 ∧ fd4 ij = ij.1.val) ∨
     (1 + n / 3 ≤ ij.2.val ∧ ij.2.val ≤ n / 2 - 3 ∧ ij.1.val ≥ n / 3 ∧
      fd4 ij + n = ij.1.val + 2 * ij.2.val + 1) ∨
     (1 ≤ ij.2.val ∧ ij.2.val ≤ n / 2 - 3 ∧ (ij.2.val < 1 + n / 3 ∨ ij.1.val < n / 3) ∧
      (fd4 ij = ij.1.val + 2 * ij.2.val + 2 ∨
       fd4 ij + n = ij.1.val + 2 * ij.2.val + 2))) := by
  have hc := cf4_lt ij.2 hj
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · have hd : fd4 ij = splitMod cf4 ij := by
      dsimp only [fd4]; generalize splitMod cf4 ij = l; split_ifs <;> omega
    have hv := splitMod_prop cf4 ij
    refine ⟨by omega, Or.inl ⟨h1, by omega⟩⟩
  · by_cases hw : 1 + n / 3 ≤ ij.2.val ∧ ij.1.val ≥ n / 3
    · have hd : fd4 ij = splitMod cf4 ij - 1 := by
        dsimp only [fd4]; generalize splitMod cf4 ij = l; split_ifs <;> omega
      have hv := splitMod_prop cf4 ij
      refine ⟨by omega, Or.inr (Or.inr (Or.inl ⟨hw.1, by omega, hw.2, by omega⟩))⟩
    · have hd : fd4 ij = splitMod cf4 ij := by
        dsimp only [fd4]; generalize splitMod cf4 ij = l; split_ifs <;> omega
      have hv := splitMod_prop cf4 ij
      refine ⟨by omega, Or.inr (Or.inr (Or.inr ⟨h1, by omega, by omega, by omega⟩))⟩
  · have hd : fd4 ij = splitMod cf4 ij := by
      dsimp only [fd4]; generalize splitMod cf4 ij = l; split_ifs <;> omega
    have hv := splitMod_prop cf4 ij
    refine ⟨by omega, Or.inr (Or.inl ⟨h1, by omega⟩)⟩

private lemma fd4_1_prop (ij : Fin n × Fin n) (hmod : n % 6 = 0) (hge : n ≥ 12)
    (hj1 : ¬ ij.2.val < n / 2 - 1) (hj2 : ij.2.val < n / 2 - 1 + n / 3) :
    fd4 ij < n ∧
    (fd4 ij + n = ij.1.val + 2 * ij.2.val + 3 ∨
     fd4 ij + 2 * n = ij.1.val + 2 * ij.2.val + 3) := by
  have hd : fd4 ij = splitMod cf4 ij := by
    dsimp only [fd4]; generalize splitMod cf4 ij = l; split_ifs <;> omega
  have hc := cf4_ge ij.2 hge hj1
  have hv := splitMod_prop cf4 ij
  rcases hc with ⟨_, _, _⟩ | ⟨_, _⟩ <;> omega

private lemma fd4_2_prop (ij : Fin n × Fin n) (hmod : n % 6 = 0) (hge : n ≥ 12)
    (hj2 : ¬ ij.2.val < n / 2 - 1 + n / 3) :
    fd4 ij < n ∧
    ((ij.2.val = n / 2 - 1 + n / 3 ∧ n / 3 ≤ ij.1.val ∧ ij.1.val < 2 * (n / 3) ∧
      fd4 ij + n / 3 = ij.1.val) ∨
     (ij.2.val = n / 2 - 1 + n / 3 ∧ ij.1.val ≥ 2 * (n / 3) ∧ n = 12 ∧
      fd4 ij + 7 = ij.1.val) ∨
     (ij.2.val = n / 2 - 1 + n / 3 ∧ ij.1.val ≥ 2 * (n / 3) ∧ n ≥ 18 ∧
      fd4 ij + n / 3 + 4 = ij.1.val) ∨
     (n / 2 + n / 3 ≤ ij.2.val ∧ ij.2.val ≤ n - 2 ∧ ij.1.val ≥ n / 3 ∧
      fd4 ij + 2 * n = ij.1.val + 2 * ij.2.val + 1) ∨
     (ij.2.val ≤ n - 2 ∧ ij.1.val < n / 3 ∧
      (fd4 ij + n = ij.1.val + 2 * ij.2.val + 3 ∨
       fd4 ij + 2 * n = ij.1.val + 2 * ij.2.val + 3)) ∨
     (ij.2.val = n - 1 ∧ (fd4 ij = ij.1.val + 2 ∨ fd4 ij + n = ij.1.val + 2))) := by
  have hc := cf4_ge ij.2 hge (by omega)
  by_cases hjn1 : ij.2.val = n - 1
  · have hcval : cf4 ij.2 = 2 := by
      rcases hc with ⟨_, _, _⟩ | ⟨_, h⟩ <;> omega
    clear hc
    have hd : fd4 ij = splitMod cf4 ij := by
      dsimp only [fd4]; generalize splitMod cf4 ij = l; split_ifs <;> omega
    have hv := splitMod_prop cf4 ij
    refine ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hjn1, by omega⟩))))⟩
  · have hcval : cf4 ij.2 = 2 * (ij.2.val - (n / 2 - 1)) + 1 := by
      rcases hc with ⟨_, _, h⟩ | ⟨_, _⟩ <;> omega
    clear hc
    by_cases hik : ij.1.val < n / 3
    · have hd : fd4 ij = splitMod cf4 ij := by
        dsimp only [fd4]; generalize splitMod cf4 ij = l; split_ifs <;> omega
      have hv := splitMod_prop cf4 ij
      refine ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, hik, by omega⟩))))⟩
    · by_cases hjm : ij.2.val = n / 2 - 1 + n / 3
      · by_cases hi2k : ij.1.val < 2 * (n / 3)
        · have hd : fd4 ij = splitMod cf4 ij - 1 := by
            dsimp only [fd4]; generalize splitMod cf4 ij = l; split_ifs <;> omega
          have hv := splitMod_prop cf4 ij
          refine ⟨by omega, Or.inl ⟨hjm, by omega, hi2k, by omega⟩⟩
        · by_cases hn12 : n = 12
          · have hd : fd4 ij = splitMod cf4 ij - 4 := by
              dsimp only [fd4]; generalize splitMod cf4 ij = l; split_ifs <;> omega
            have hv := splitMod_prop cf4 ij
            refine ⟨by omega, Or.inr (Or.inl ⟨hjm, by omega, hn12, by omega⟩)⟩
          · have hd : fd4 ij = splitMod cf4 ij - 5 := by
              dsimp only [fd4]; generalize splitMod cf4 ij = l; split_ifs <;> omega
            have hv := splitMod_prop cf4 ij
            refine ⟨by omega, Or.inr (Or.inr (Or.inl ⟨hjm, by omega, by omega, by omega⟩))⟩
      · have hd : fd4 ij = splitMod cf4 ij - 2 := by
          dsimp only [fd4]; generalize splitMod cf4 ij = l; split_ifs <;> omega
        have hv := splitMod_prop cf4 ij
        refine ⟨by omega,
          Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega, by omega⟩)))⟩

/-- **Family $F_4$:** Existence of an incremental cyclic `LatinSquare (Fin n)` whenever
`n % 6 = 0` and `n ≥ 12`. -/
theorem case_fam4 (hmod : n % 6 = 0) (hge : n ≥ 12) :
    ∃ σ : Equiv.Perm (Fin n),
      IsCyclic (cyclicLatinSquare σ) ∧ IsIncremental (cyclicLatinSquare σ) := by
  apply exists_cyclic_incremental_of_majorants cf4 fs4 fd4
  · intro j
    by_cases h1 : j.val < n / 2 - 1
    · have := cf4_lt j h1; omega
    · have := cf4_ge j hge h1; omega
  · intro j₁ j₂ heq
    apply Fin.ext
    by_cases h1 : j₁.val < n / 2 - 1 <;> by_cases h2 : j₂.val < n / 2 - 1
    · have := cf4_lt j₁ h1; have := cf4_lt j₂ h2; omega
    · have := cf4_lt j₁ h1; have := cf4_ge j₂ hge h2; omega
    · have := cf4_ge j₁ hge h1; have := cf4_lt j₂ h2; omega
    · have := cf4_ge j₁ hge h1; have := cf4_ge j₂ hge h2; omega
  · intro ij; unfold fs4 sumOf; split_ifs <;> omega
  · intro ij; dsimp only [fd4]; generalize splitMod cf4 ij = l; split_ifs <;> omega
  · intro ij₁ ij₂ hs hfeq
    apply cell_ext_of_sum hs; dsimp only [sumOf] at hs
    by_cases h1a : ij₁.2.val < n / 2 - 1 <;> by_cases h2a : ij₂.2.val < n / 2 - 1
    · have := fs4_0_prop ij₁ hmod hge h1a
      have := fs4_0_prop ij₂ hmod hge h2a; omega
    · by_cases h2b : ij₂.2.val < n - 5
      · have := fs4_0_prop ij₁ hmod hge h1a
        have := fs4_1_prop ij₂ hmod hge h2a h2b; omega
      · have := fs4_0_prop ij₁ hmod hge h1a
        have := fs4_2_prop ij₂ hmod hge h2b; omega
    · by_cases h1b : ij₁.2.val < n - 5
      · have := fs4_1_prop ij₁ hmod hge h1a h1b
        have := fs4_0_prop ij₂ hmod hge h2a; omega
      · have := fs4_2_prop ij₁ hmod hge h1b
        have := fs4_0_prop ij₂ hmod hge h2a; omega
    · by_cases h1b : ij₁.2.val < n - 5 <;> by_cases h2b : ij₂.2.val < n - 5
      · have := fs4_1_prop ij₁ hmod hge h1a h1b
        have := fs4_1_prop ij₂ hmod hge h2a h2b; omega
      · have := fs4_1_prop ij₁ hmod hge h1a h1b
        have := fs4_2_prop ij₂ hmod hge h2b; omega
      · have := fs4_2_prop ij₁ hmod hge h1b
        have := fs4_1_prop ij₂ hmod hge h2a h2b; omega
      · have := fs4_2_prop ij₁ hmod hge h1b
        have := fs4_2_prop ij₂ hmod hge h2b; omega
  · intro ij₁ ij₂ hd hfeq
    apply cell_ext_of_diff hd; dsimp only [diffOf] at hd
    by_cases h1a : ij₁.2.val < n / 2 - 1 <;> by_cases h2a : ij₂.2.val < n / 2 - 1
    · have := fd4_0_prop ij₁ hmod hge h1a
      have := fd4_0_prop ij₂ hmod hge h2a; omega
    · by_cases h2b : ij₂.2.val < n / 2 - 1 + n / 3
      · have := fd4_0_prop ij₁ hmod hge h1a
        have := fd4_1_prop ij₂ hmod hge h2a h2b; omega
      · have := fd4_0_prop ij₁ hmod hge h1a
        have := fd4_2_prop ij₂ hmod hge h2b; omega
    · by_cases h1b : ij₁.2.val < n / 2 - 1 + n / 3
      · have := fd4_1_prop ij₁ hmod hge h1a h1b
        have := fd4_0_prop ij₂ hmod hge h2a; omega
      · have := fd4_2_prop ij₁ hmod hge h1b
        have := fd4_0_prop ij₂ hmod hge h2a; omega
    · by_cases h1b : ij₁.2.val < n / 2 - 1 + n / 3 <;> by_cases h2b : ij₂.2.val < n / 2 - 1 + n / 3
      · have := fd4_1_prop ij₁ hmod hge h1a h1b
        have := fd4_1_prop ij₂ hmod hge h2a h2b; omega
      · have := fd4_1_prop ij₁ hmod hge h1a h1b
        have := fd4_2_prop ij₂ hmod hge h2b; omega
      · have := fd4_2_prop ij₁ hmod hge h1b
        have := fd4_1_prop ij₂ hmod hge h2a h2b; omega
      · have := fd4_2_prop ij₁ hmod hge h1b
        have := fd4_2_prop ij₂ hmod hge h2b; omega

end

end Papers.incremental_nc_coins
