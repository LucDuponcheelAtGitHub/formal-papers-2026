module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Maly, Korbinian Neuner, Samarth
   Vadia, "Efficient computation of the singular value decomposition with linear photonic
   circuits", arXiv:2602.18950 (v2), https://arxiv.org/abs/2602.18950. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18950.Defs

import Mathlib.Tactic.Ring
import Papers.arxiv_2602_18950.PhotonicQR

/-!
# Golub–Reinsch–Kahan Deflation Branches and Block-Diagonal Decoupling

Formalizes the Golub–Reinsch Section 1.4 deflation branches referenced in Algorithms 4 and 7 of
Maly, Neuner, and Vadia (`arXiv:2602.18950v2`):

* Zero-superdiagonal block decoupling (`isUpperBidiagonal_block_decouple_of_superdiag_zero`,
  `IsBlockDecoupled`, `findDecoupleSplit`, `blockDiagRect`, `topLeftBlock`, `bottomRightBlock`).
* Zero-diagonal Givens deflation sweeps (`zeroDiagRowSweep`, `zeroDiagRowSweep_spec`,
  `zeroDiagLastColSweep`, `zeroDiagLastColSweep_col_zero`, `zeroDiagLastColSweep_spec`) and the
  full iterate deflation pass `deflateZeroDiag`.

## Source correspondence

* `main.tex` (`arXiv:2602.18950v2`): Algorithm 4 (lines 935–940) and Algorithm 7 (lines 1077–1082).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2602_18950

/-! ### 1. Superdiagonal block decoupling and zero-diagonal Givens deflation sweeps -/

/-- When superdiagonal entry `(p, p + 1)` of an upper-bidiagonal matrix `B` vanishes, `B`
decouples into two independent upper-bidiagonal blocks (`0 ≤ i, j ≤ p` and `p + 1 ≤ i, j`). -/
theorem isUpperBidiagonal_block_decouple_of_superdiag_zero {m n : ℕ}
    {B : Matrix (Fin m) (Fin n) ℝ} (hB : B.IsUpperBidiagonal)
    {p : ℕ} (hpm : p < m) (hpn : p + 1 < n)
    (hzero : B ⟨p, hpm⟩ ⟨p + 1, hpn⟩ = 0)
    (i : Fin m) (j : Fin n)
    (hij : ((i : ℕ) ≤ p ∧ p + 1 ≤ (j : ℕ)) ∨ (p + 1 ≤ (i : ℕ) ∧ (j : ℕ) ≤ p)) :
    B i j = 0 := by
  rcases hij with ⟨hip, hpj⟩ | ⟨hpi, hjp⟩
  · by_cases hcorner : (i : ℕ) = p ∧ (j : ℕ) = p + 1
    · rw [show i = ⟨p, hpm⟩ from Fin.ext hcorner.1,
        show j = ⟨p + 1, hpn⟩ from Fin.ext hcorner.2]
      exact hzero
    · exact hB i j ⟨by omega, by omega⟩
  · exact hB i j ⟨by omega, by omega⟩

private lemma givensRot_annihilate_left_mul_ne {m n : ℕ} {i j : Fin m}
    (a b : ℝ) (M : Matrix (Fin m) (Fin n) ℝ) {r : Fin m} (hri : r ≠ i) (hrj : r ≠ j)
    (q : Fin n) :
    (givensRot m i j (givensAngleAnnihilate a b) * M) r q = M r q := by
  rw [givensRot_givensAngleAnnihilate_eq, Matrix.mul_apply, Finset.sum_eq_single r]
  · rw [Matrix.givensMatrix_apply_of_ne_row hri hrj, ite_eq_left rfl, one_mul]
  · intro k _ hkr
    rw [Matrix.givensMatrix_apply_of_ne_row hri hrj, ite_eq_right hkr.symm, zero_mul]
  · intro hc; exact absurd (Finset.mem_univ r) hc

private lemma givensRot_annihilate_left_mul_fst {m n : ℕ} {i j : Fin m} (hij : i ≠ j)
    (a b : ℝ) (M : Matrix (Fin m) (Fin n) ℝ) (q : Fin n) :
    (givensRot m i j (givensAngleAnnihilate a b) * M) i q =
      Matrix.givensCos a b * M i q + Matrix.givensSin a b * M j q := by
  rw [givensRot_givensAngleAnnihilate_eq, Matrix.mul_apply,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  have hrest : ∑ k ∈ (Finset.univ.erase i).erase j,
      Matrix.givensMatrix i j (Matrix.givensCos a b) (Matrix.givensSin a b) i k * M k q = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    rw [Matrix.givensMatrix_apply_of_ne_col hki hkj, ite_eq_right hki.symm, zero_mul]
  rw [hrest, add_zero, Matrix.givensMatrix_apply_pp, Matrix.givensMatrix_apply_pq hij]

private lemma givensRot_annihilate_left_mul_snd {m n : ℕ} {i j : Fin m} (hij : i ≠ j)
    (a b : ℝ) (M : Matrix (Fin m) (Fin n) ℝ) (q : Fin n) :
    (givensRot m i j (givensAngleAnnihilate a b) * M) j q =
      -Matrix.givensSin a b * M i q + Matrix.givensCos a b * M j q := by
  rw [givensRot_givensAngleAnnihilate_eq, Matrix.mul_apply,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  have hrest : ∑ k ∈ (Finset.univ.erase i).erase j,
      Matrix.givensMatrix i j (Matrix.givensCos a b) (Matrix.givensSin a b) j k * M k q = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    rw [Matrix.givensMatrix_apply_of_ne_col hki hkj, ite_eq_right hkj.symm, zero_mul]
  rw [hrest, add_zero, Matrix.givensMatrix_apply_qp hij, Matrix.givensMatrix_apply_qq hij,
    star_trivial, star_trivial]

private lemma givensRot_annihilate_left_mul_snd_self {m n : ℕ} {i j : Fin m} (hij : i ≠ j)
    (M : Matrix (Fin m) (Fin n) ℝ) (c : Fin n) :
    (givensRot m i j (givensAngleAnnihilate (M i c) (M j c)) * M) j c = 0 := by
  rw [givensRot_annihilate_left_mul_snd hij]
  simpa using Matrix.neg_star_givensSin_mul_add_star_givensCos_mul (M i c) (M j c)

private noncomputable def zeroDiagRowSweepAux {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ)
    (p : ℕ) : ℕ → Matrix (Fin m) (Fin m) ℝ
  | 0 => 1
  | k + 1 =>
      let Q := zeroDiagRowSweepAux B p k
      let l := p + 1 + k
      if h : p < m ∧ l < m ∧ l < n then
        let M := Q * B
        let G := givensRot m ⟨l, h.2.1⟩ ⟨p, h.1⟩
          (givensAngleAnnihilate (M ⟨l, h.2.1⟩ ⟨l, h.2.2⟩) (M ⟨p, h.1⟩ ⟨l, h.2.2⟩))
        G * Q
      else Q

/-- Left orthogonal Givens sweep chasing out the superdiagonal entry `(p, p + 1)` of an
upper-bidiagonal matrix `B` when diagonal entry `(p, p)` is zero (`p + 1 < n ≤ m`). -/
noncomputable def zeroDiagRowSweep {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (p : ℕ) :
    Matrix (Fin m) (Fin m) ℝ :=
  zeroDiagRowSweepAux B p (n - 1 - p)

private lemma zeroDiagRowSweepAux_mem_orthogonalGroup {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ)
    (p k : ℕ) : zeroDiagRowSweepAux B p k ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
  induction k with
  | zero => exact Submonoid.one_mem _
  | succ k ih =>
    dsimp only [zeroDiagRowSweepAux]
    split_ifs with h
    · refine Submonoid.mul_mem _ (givensRot_mem_orthogonalGroup (fun heq ↦ ?_) _) ih
      have hv := congrArg Fin.val heq
      dsimp at hv; omega
    · exact ih

/-- Unconditional orthogonality `zeroDiagRowSweep B p ∈ O(m)`. -/
theorem zeroDiagRowSweep_mem_orthogonalGroup {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (p : ℕ) :
    zeroDiagRowSweep B p ∈ Matrix.orthogonalGroup (Fin m) ℝ :=
  zeroDiagRowSweepAux_mem_orthogonalGroup B p (n - 1 - p)

private lemma zeroDiagRowSweepAux_mul_apply_lt {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ)
    (p k : ℕ) {r : Fin m} (hr : (r : ℕ) < p) (j : Fin n) :
    (zeroDiagRowSweepAux B p k * B) r j = B r j := by
  induction k with
  | zero => simp [zeroDiagRowSweepAux]
  | succ k ih =>
    dsimp only [zeroDiagRowSweepAux]
    split_ifs with h
    · rw [Matrix.mul_assoc, givensRot_annihilate_left_mul_ne _ _ _
        (fun heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega)
        (fun heq ↦ by have := congrArg Fin.val heq; dsimp at this; omega), ih]
    · exact ih

private lemma zeroDiagRowSweepAux_invariants {m n : ℕ} (hnm : n ≤ m)
    {B : Matrix (Fin m) (Fin n) ℝ} (hB : B.IsUpperBidiagonal)
    {p : ℕ} (hpm : p < m) (hpn : p + 1 < n)
    (hzero : B ⟨p, hpm⟩ ⟨p, Nat.lt_of_succ_lt hpn⟩ = 0)
    (k : ℕ) (hk : k ≤ n - 1 - p) :
    let Q := zeroDiagRowSweepAux B p k
    let M := Q * B
    Q ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧
      (∀ j : Fin n, (j : ℕ) ≤ p + k → M ⟨p, hpm⟩ j = 0) ∧
      (∀ j : Fin n, p + k + 1 < (j : ℕ) → M ⟨p, hpm⟩ j = 0) ∧
      (∀ (i : Fin m) (j : Fin n),
        (i : ℕ) ≠ p → (j : ℕ) ≠ (i : ℕ) → (j : ℕ) ≠ (i : ℕ) + 1 → M i j = 0) := by
  induction k with
  | zero =>
    refine ⟨Submonoid.one_mem _, fun j hj ↦ ?_, fun j hj ↦ ?_, fun i j hip hj1 hj2 ↦ ?_⟩
    · rw [zeroDiagRowSweepAux, Matrix.one_mul]
      rcases Nat.lt_or_eq_of_le (Nat.add_zero p ▸ hj) with hlt | heq
      · exact hB ⟨p, hpm⟩ j ⟨by dsimp; omega, by dsimp; omega⟩
      · rw [show j = ⟨p, Nat.lt_of_succ_lt hpn⟩ from Fin.ext heq]
        exact hzero
    · rw [zeroDiagRowSweepAux, Matrix.one_mul]
      exact hB ⟨p, hpm⟩ j ⟨by dsimp; omega, by dsimp; omega⟩
    · rw [zeroDiagRowSweepAux, Matrix.one_mul]
      exact hB i j ⟨hj1, hj2⟩
  | succ k ih =>
    rcases ih (Nat.le_of_succ_le hk) with ⟨hQ, hrow_le, hrow_gt, hrest_bi⟩
    set Q := zeroDiagRowSweepAux B p k
    set M := Q * B
    set l := p + 1 + k
    have hln : l < n := by dsimp [l]; omega
    have hlm : l < m := lt_of_lt_of_le hln hnm
    have hcond : p < m ∧ l < m ∧ l < n := ⟨hpm, hlm, hln⟩
    set ip : Fin m := ⟨p, hpm⟩
    set il : Fin m := ⟨l, hlm⟩
    set jl : Fin n := ⟨l, hln⟩
    have hilp : il ≠ ip := fun heq ↦ by
      have hv := congrArg Fin.val heq
      dsimp [il, ip, l] at hv; omega
    set G := givensRot m il ip (givensAngleAnnihilate (M il jl) (M ip jl))
    have hstep : zeroDiagRowSweepAux B p (k + 1) = G * Q := by
      dsimp only [zeroDiagRowSweepAux]
      rw [dite_eq_left hcond]
    rw [hstep]
    refine ⟨Submonoid.mul_mem _ (givensRot_mem_orthogonalGroup hilp _) hQ,
      fun j hj ↦ ?_, fun j hj ↦ ?_, fun i j hip hj1 hj2 ↦ ?_⟩
    · rw [Matrix.mul_assoc, ← show M = Q * B from rfl]
      rcases Nat.lt_or_eq_of_le hj with hlt | heq
      · have hle_prev : (j : ℕ) ≤ p + k := by omega
        rw [givensRot_annihilate_left_mul_snd hilp, hrow_le j hle_prev,
          hrest_bi il j (by dsimp [il, l]; omega) (by dsimp [il, l]; omega)
            (by dsimp [il, l]; omega)]
        ring
      · have hj_eq : j = jl := Fin.ext (by dsimp [jl, l]; omega)
        subst hj_eq
        exact givensRot_annihilate_left_mul_snd_self hilp M jl
    · rw [Matrix.mul_assoc, ← show M = Q * B from rfl,
        givensRot_annihilate_left_mul_snd hilp,
        hrow_gt j (by omega),
        hrest_bi il j (by dsimp [il, l]; omega) (by dsimp [il, l]; omega)
          (by dsimp [il, l]; omega)]
      ring
    · rw [Matrix.mul_assoc, ← show M = Q * B from rfl]
      have hip_ne : i ≠ ip := fun heq ↦ hip (congrArg Fin.val heq)
      by_cases hil_eq : i = il
      · subst hil_eq
        have hj_cases : (j : ℕ) ≤ p + k ∨ p + k + 1 < (j : ℕ) := by
          dsimp [il, l] at hj1 hj2; omega
        have hMip : M ip j = 0 := hj_cases.elim (hrow_le j) (hrow_gt j)
        rw [givensRot_annihilate_left_mul_fst hilp, hrest_bi il j hip hj1 hj2, hMip]
        ring
      · rw [givensRot_annihilate_left_mul_ne _ _ M hil_eq hip_ne,
          hrest_bi i j hip hj1 hj2]

/-- Chasing out a zero diagonal entry `(p, p)` (`p + 1 < n ≤ m`) via `zeroDiagRowSweep B p`
annihilates the entire `p`-th row of `zeroDiagRowSweep B p * B`. -/
theorem zeroDiagRowSweep_row_zero {m n : ℕ} (hnm : n ≤ m)
    {B : Matrix (Fin m) (Fin n) ℝ} (hB : B.IsUpperBidiagonal)
    {p : ℕ} (hpm : p < m) (hpn : p + 1 < n)
    (hzero : B ⟨p, hpm⟩ ⟨p, Nat.lt_of_succ_lt hpn⟩ = 0) (j : Fin n) :
    (zeroDiagRowSweep B p * B) ⟨p, hpm⟩ j = 0 := by
  have ⟨_, hrow_le, _, _⟩ := zeroDiagRowSweepAux_invariants hnm hB hpm hpn hzero (n - 1 - p) le_rfl
  exact hrow_le j (by have := j.2; omega)

/-- Golub–Kahan / Golub–Reinsch zero-diagonal deflation sweep: when `B` (`n ≤ m`) is upper
bidiagonal with `B ⟨p, hpm⟩ ⟨p, _⟩ = 0` (`p + 1 < n`), `Q_left := zeroDiagRowSweep B p` is
orthogonal, `Q_left * B` remains upper bidiagonal, and `(Q_left * B) ⟨p, hpm⟩ ⟨p + 1, hpn⟩ = 0`.
-/
theorem zeroDiagRowSweep_spec {m n : ℕ} (hnm : n ≤ m)
    {B : Matrix (Fin m) (Fin n) ℝ} (hB : B.IsUpperBidiagonal)
    {p : ℕ} (hpm : p < m) (hpn : p + 1 < n)
    (hzero : B ⟨p, hpm⟩ ⟨p, Nat.lt_of_succ_lt hpn⟩ = 0) :
    let Q_left := zeroDiagRowSweep B p
    Q_left ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧
      (Q_left * B).IsUpperBidiagonal ∧
      (Q_left * B) ⟨p, hpm⟩ ⟨p + 1, hpn⟩ = 0 := by
  have ⟨hQ, _, _, hrest⟩ := zeroDiagRowSweepAux_invariants hnm hB hpm hpn hzero (n - 1 - p) le_rfl
  refine ⟨hQ, fun i j ⟨hj1, hj2⟩ ↦ ?_, zeroDiagRowSweep_row_zero hnm hB hpm hpn hzero ⟨p + 1, hpn⟩⟩
  by_cases hip : (i : ℕ) = p
  · rw [show i = ⟨p, hpm⟩ from Fin.ext hip]
    exact zeroDiagRowSweep_row_zero hnm hB hpm hpn hzero j
  · exact hrest i j hip hj1 hj2

private lemma mul_transpose_givensRot_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (G : Matrix (Fin n) (Fin n) ℝ) (r : Fin m) (q : Fin n) :
    (M * Gᵀ) r q = (G * Mᵀ) q r := by
  rw [← Matrix.transpose_apply (M * Gᵀ) q r, Matrix.transpose_mul, Matrix.transpose_transpose]

private lemma givensRot_annihilate_right_mul_ne {m n : ℕ} {i j : Fin n}
    (a b : ℝ) (M : Matrix (Fin m) (Fin n) ℝ) (r : Fin m) {q : Fin n}
    (hqi : q ≠ i) (hqj : q ≠ j) :
    (M * (givensRot n i j (givensAngleAnnihilate a b))ᵀ) r q = M r q := by
  rw [mul_transpose_givensRot_apply, givensRot_annihilate_left_mul_ne a b Mᵀ hqi hqj r,
    Matrix.transpose_apply]

private lemma givensRot_annihilate_right_mul_fst {m n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (a b : ℝ) (M : Matrix (Fin m) (Fin n) ℝ) (r : Fin m) :
    (M * (givensRot n i j (givensAngleAnnihilate a b))ᵀ) r i =
      Matrix.givensCos a b * M r i + Matrix.givensSin a b * M r j := by
  rw [mul_transpose_givensRot_apply, givensRot_annihilate_left_mul_fst hij a b Mᵀ r,
    Matrix.transpose_apply, Matrix.transpose_apply]

private lemma givensRot_annihilate_right_mul_snd {m n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (a b : ℝ) (M : Matrix (Fin m) (Fin n) ℝ) (r : Fin m) :
    (M * (givensRot n i j (givensAngleAnnihilate a b))ᵀ) r j =
      -Matrix.givensSin a b * M r i + Matrix.givensCos a b * M r j := by
  rw [mul_transpose_givensRot_apply, givensRot_annihilate_left_mul_snd hij a b Mᵀ r,
    Matrix.transpose_apply, Matrix.transpose_apply]

private lemma givensRot_annihilate_right_mul_snd_self {m n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (M : Matrix (Fin m) (Fin n) ℝ) (r : Fin m) :
    (M * (givensRot n i j (givensAngleAnnihilate (M r i) (M r j)))ᵀ) r j = 0 := by
  simpa [mul_transpose_givensRot_apply] using
    givensRot_annihilate_left_mul_snd_self hij Mᵀ r

private noncomputable def zeroDiagLastColSweepAux {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) :
    ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => 1
  | k + 1 =>
      let Q := zeroDiagLastColSweepAux B k
      let l := n - 2 - k
      if h : 2 ≤ n ∧ k + 1 < n ∧ l < m then
        let M := B * Q
        let G := givensRot n ⟨l, by omega⟩ ⟨n - 1, by omega⟩
          (givensAngleAnnihilate (M ⟨l, h.2.2⟩ ⟨l, by omega⟩) (M ⟨l, h.2.2⟩ ⟨n - 1, by omega⟩))
        Q * Gᵀ
      else Q

/-- Right orthogonal Givens sweep chasing out the superdiagonal entry `(n - 2, n - 1)` of an
upper-bidiagonal matrix `B` when the last diagonal entry `(n - 1, n - 1)` is zero (`2 ≤ n ≤ m`). -/
noncomputable def zeroDiagLastColSweep {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  zeroDiagLastColSweepAux B (n - 1)

private lemma zeroDiagLastColSweepAux_mem_orthogonalGroup {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ)
    (k : ℕ) : zeroDiagLastColSweepAux B k ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  induction k with
  | zero => exact Submonoid.one_mem _
  | succ k ih =>
    dsimp only [zeroDiagLastColSweepAux]
    split_ifs with h
    · refine Submonoid.mul_mem _ ih ?_
      rw [Matrix.transpose_mem_unitaryGroup_iff]
      refine givensRot_mem_orthogonalGroup (fun heq ↦ ?_) _
      have hv := congrArg Fin.val heq
      dsimp at hv; omega
    · exact ih

/-- Unconditional orthogonality `zeroDiagLastColSweep B ∈ O(n)`. -/
theorem zeroDiagLastColSweep_mem_orthogonalGroup {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) :
    zeroDiagLastColSweep B ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
  zeroDiagLastColSweepAux_mem_orthogonalGroup B (n - 1)

private lemma zeroDiagLastColSweepAux_invariants {m n : ℕ} (hn2 : 2 ≤ n) (hnm : n ≤ m)
    {B : Matrix (Fin m) (Fin n) ℝ} (hB : B.IsUpperBidiagonal)
    (hzero : B ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ = 0)
    (k : ℕ) (hk : k ≤ n - 1) :
    let Q := zeroDiagLastColSweepAux B k
    let M := B * Q
    Q ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      (∀ i : Fin m, (i : ℕ) + 1 + k ≠ n - 1 → M i ⟨n - 1, by omega⟩ = 0) ∧
      (∀ (i : Fin m) (j : Fin n),
        (j : ℕ) ≠ n - 1 → (j : ℕ) ≠ (i : ℕ) → (j : ℕ) ≠ (i : ℕ) + 1 → M i j = 0) := by
  induction k with
  | zero =>
    refine ⟨Submonoid.one_mem _, fun i hi ↦ ?_, fun i j _ hj1 hj2 ↦ ?_⟩
    · rw [zeroDiagLastColSweepAux, Matrix.mul_one]
      by_cases hin : (i : ℕ) = n - 1
      · rw [show i = ⟨n - 1, by omega⟩ from Fin.ext hin]
        exact hzero
      · exact hB i ⟨n - 1, by omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩
    · rw [zeroDiagLastColSweepAux, Matrix.mul_one]
      exact hB i j ⟨hj1, hj2⟩
  | succ k ih =>
    rcases ih (Nat.le_of_succ_le hk) with ⟨hQ, hcol_last, hrest_bi⟩
    set Q := zeroDiagLastColSweepAux B k
    set M := B * Q
    set l := n - 2 - k
    have hcond : 2 ≤ n ∧ k + 1 < n ∧ l < m := ⟨hn2, by omega, by dsimp [l]; omega⟩
    set il : Fin m := ⟨l, hcond.2.2⟩
    set jl : Fin n := ⟨l, by dsimp [l]; omega⟩
    set jn : Fin n := ⟨n - 1, by omega⟩
    have hjln : jl ≠ jn := fun heq ↦ by
      have hv := congrArg Fin.val heq
      dsimp [jl, jn, l] at hv; omega
    set G := givensRot n jl jn (givensAngleAnnihilate (M il jl) (M il jn))
    have hstep : zeroDiagLastColSweepAux B (k + 1) = Q * Gᵀ := by
      dsimp only [zeroDiagLastColSweepAux]
      rw [dite_eq_left hcond]
    rw [hstep]
    refine ⟨Submonoid.mul_mem _ hQ
        (Matrix.transpose_mem_unitaryGroup_iff.mpr (givensRot_mem_orthogonalGroup hjln _)),
      fun i hi ↦ ?_, fun i j hjn_ne hj1 hj2 ↦ ?_⟩
    · rw [← Matrix.mul_assoc, ← show M = B * Q from rfl]
      by_cases hil : (i : ℕ) = l
      · rw [show i = il from Fin.ext hil]
        exact givensRot_annihilate_right_mul_snd_self hjln M il
      · have hik : (i : ℕ) + 1 + k ≠ n - 1 := by dsimp [l] at hil; omega
        rw [givensRot_annihilate_right_mul_snd hjln, hcol_last i hik,
          hrest_bi i jl (by dsimp [jl, l]; omega) (by dsimp [jl]; omega)
            (by dsimp [jl, l]; omega)]
        ring
    · rw [← Matrix.mul_assoc, ← show M = B * Q from rfl]
      have hjjn : j ≠ jn := fun heq ↦ hjn_ne (congrArg Fin.val heq)
      by_cases hjl : j = jl
      · subst hjl
        have hik : (i : ℕ) + 1 + k ≠ n - 1 := by dsimp [jl, l] at hj1; omega
        rw [givensRot_annihilate_right_mul_fst hjln, hrest_bi i jl hjn_ne hj1 hj2,
          hcol_last i hik]
        ring
      · rw [givensRot_annihilate_right_mul_ne _ _ M i hjl hjjn,
          hrest_bi i j hjn_ne hj1 hj2]

/-- Chasing out a zero trailing diagonal entry `(n - 1, n - 1)` (`2 ≤ n ≤ m`) via
`zeroDiagLastColSweep B` annihilates the entire last column of `B * zeroDiagLastColSweep B`. -/
theorem zeroDiagLastColSweep_col_zero {m n : ℕ} (hn2 : 2 ≤ n) (hnm : n ≤ m)
    {B : Matrix (Fin m) (Fin n) ℝ} (hB : B.IsUpperBidiagonal)
    (hzero : B ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ = 0) (i : Fin m) :
    (B * zeroDiagLastColSweep B) i ⟨n - 1, by omega⟩ = 0 := by
  have ⟨_, hcol_last, _⟩ := zeroDiagLastColSweepAux_invariants hn2 hnm hB hzero (n - 1) le_rfl
  exact hcol_last i (by omega)

/-- Golub–Reinsch Section 1.4 boundary zero-diagonal deflation sweep: when `B` (`2 ≤ n ≤ m`) is
upper bidiagonal with `B ⟨n - 1, _⟩ ⟨n - 1, _⟩ = 0`, `Q_right := zeroDiagLastColSweep B` is
orthogonal, `B * Q_right` remains upper bidiagonal, and every entry in the last column
`(B * Q_right) i ⟨n - 1, _⟩` vanishes. -/
theorem zeroDiagLastColSweep_spec {m n : ℕ} (hn2 : 2 ≤ n) (hnm : n ≤ m)
    {B : Matrix (Fin m) (Fin n) ℝ} (hB : B.IsUpperBidiagonal)
    (hzero : B ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ = 0) :
    let Q_right := zeroDiagLastColSweep B
    Q_right ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      (B * Q_right).IsUpperBidiagonal ∧
      (∀ i : Fin m, (B * Q_right) i ⟨n - 1, by omega⟩ = 0) := by
  have ⟨hQ, _, hrest⟩ := zeroDiagLastColSweepAux_invariants hn2 hnm hB hzero (n - 1) le_rfl
  refine ⟨hQ, fun i j ⟨hj1, hj2⟩ ↦ ?_, zeroDiagLastColSweep_col_zero hn2 hnm hB hzero⟩
  by_cases hjn : (j : ℕ) = n - 1
  · rw [show j = ⟨n - 1, by omega⟩ from Fin.ext hjn]
    exact zeroDiagLastColSweep_col_zero hn2 hnm hB hzero i
  · exact hrest i j hjn hj1 hj2

/-! ### 2. Integrated zero-diagonal deflation pass on `BidiagResult` -/

/-- Row-sweep loop processing zero diagonal entries `(p, p)` (`p = 0, …, k - 1`) in order. -/
noncomputable def deflateZeroDiagRowsAux {m n : ℕ} (st : BidiagResult m n) :
    ℕ → BidiagResult m n
  | 0 => st
  | p + 1 =>
      let cur := deflateZeroDiagRowsAux st p
      if h : p + 1 < n ∧ p < m then
        if cur.B ⟨p, h.2⟩ ⟨p, Nat.lt_of_succ_lt h.1⟩ = 0 ∧
            cur.B ⟨p, h.2⟩ ⟨p + 1, h.1⟩ ≠ 0 then
          let Q_left := zeroDiagRowSweep cur.B p
          ⟨cur.P * Q_leftᵀ, Q_left * cur.B, cur.Q⟩
        else cur
      else cur

/-- Full zero-diagonal deflation pass on `st : BidiagResult m n`: applies `zeroDiagRowSweep` on
rows `0 .. n - 2` when diagonal `(p, p)` vanishes with nonzero superdiagonal `(p, p + 1)`, and
`zeroDiagLastColSweep` when `(n - 1, n - 1)` vanishes with nonzero `(n - 2, n - 1)`. -/
noncomputable def deflateZeroDiag {m n : ℕ} (st : BidiagResult m n) : BidiagResult m n :=
  let cur := deflateZeroDiagRowsAux st (n - 1)
  if h : 2 ≤ n ∧ n ≤ m then
    if cur.B ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ = 0 ∧
        cur.B ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ ≠ 0 then
      let Q_right := zeroDiagLastColSweep cur.B
      ⟨cur.P, cur.B * Q_right, Q_rightᵀ * cur.Q⟩
    else cur
  else cur

private lemma deflateZeroDiagRowsAux_orth_and_reconstruct {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {st : BidiagResult m n} (hP : st.P ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hQ : st.Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hA : st.P * st.B * st.Q = A) (k : ℕ) :
    let res := deflateZeroDiagRowsAux st k
    res.P ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧
      res.Q ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      res.P * res.B * res.Q = A := by
  induction k with
  | zero => exact ⟨hP, hQ, hA⟩
  | succ k ih =>
    dsimp only [deflateZeroDiagRowsAux]
    split_ifs with h hc
    · rcases ih with ⟨ihP, ihQ, ihA⟩
      have hQL := zeroDiagRowSweep_mem_orthogonalGroup (deflateZeroDiagRowsAux st k).B k
      have hQL_mul : (zeroDiagRowSweep (deflateZeroDiagRowsAux st k).B k)ᵀ *
          zeroDiagRowSweep (deflateZeroDiagRowsAux st k).B k = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hQL
      refine ⟨Submonoid.mul_mem _ ihP (Matrix.transpose_mem_unitaryGroup_iff.mpr hQL), ihQ, ?_⟩
      calc ((deflateZeroDiagRowsAux st k).P *
              (zeroDiagRowSweep (deflateZeroDiagRowsAux st k).B k)ᵀ) *
            (zeroDiagRowSweep (deflateZeroDiagRowsAux st k).B k *
              (deflateZeroDiagRowsAux st k).B) *
            (deflateZeroDiagRowsAux st k).Q
          = (deflateZeroDiagRowsAux st k).P *
              ((zeroDiagRowSweep (deflateZeroDiagRowsAux st k).B k)ᵀ *
                zeroDiagRowSweep (deflateZeroDiagRowsAux st k).B k) *
              (deflateZeroDiagRowsAux st k).B * (deflateZeroDiagRowsAux st k).Q := by
            simp only [Matrix.mul_assoc]
        _ = A := by rw [hQL_mul, Matrix.mul_one, ihA]
    · exact ih
    · exact ih

/-- Unconditional orthogonality and exact reconstruction `P * B * Q = A` under
`deflateZeroDiag`. -/
theorem deflateZeroDiag_orth_and_reconstruct {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {st : BidiagResult m n} (hP : st.P ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hQ : st.Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hA : st.P * st.B * st.Q = A) :
    let res := deflateZeroDiag st
    res.P ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧
      res.Q ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      res.P * res.B * res.Q = A := by
  have ⟨hP', hQ', hA'⟩ := deflateZeroDiagRowsAux_orth_and_reconstruct hP hQ hA (n - 1)
  dsimp only [deflateZeroDiag]
  split_ifs with h hc
  · have hQR := zeroDiagLastColSweep_mem_orthogonalGroup (deflateZeroDiagRowsAux st (n - 1)).B
    have hQR_mul : zeroDiagLastColSweep (deflateZeroDiagRowsAux st (n - 1)).B *
        (zeroDiagLastColSweep (deflateZeroDiagRowsAux st (n - 1)).B)ᵀ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hQR
    refine ⟨hP', Submonoid.mul_mem _ (Matrix.transpose_mem_unitaryGroup_iff.mpr hQR) hQ', ?_⟩
    calc (deflateZeroDiagRowsAux st (n - 1)).P *
          ((deflateZeroDiagRowsAux st (n - 1)).B *
            zeroDiagLastColSweep (deflateZeroDiagRowsAux st (n - 1)).B) *
          ((zeroDiagLastColSweep (deflateZeroDiagRowsAux st (n - 1)).B)ᵀ *
            (deflateZeroDiagRowsAux st (n - 1)).Q)
        = (deflateZeroDiagRowsAux st (n - 1)).P *
            (deflateZeroDiagRowsAux st (n - 1)).B *
            (zeroDiagLastColSweep (deflateZeroDiagRowsAux st (n - 1)).B *
              (zeroDiagLastColSweep (deflateZeroDiagRowsAux st (n - 1)).B)ᵀ) *
            (deflateZeroDiagRowsAux st (n - 1)).Q := by
          simp only [Matrix.mul_assoc]
      _ = A := by rw [hQR_mul, Matrix.mul_one, hA']
  · exact ⟨hP', hQ', hA'⟩
  · exact ⟨hP', hQ', hA'⟩

private lemma deflateZeroDiagRowsAux_invariants {m n : ℕ} (hnm : n ≤ m)
    {st : BidiagResult m n} (hB : st.B.IsUpperBidiagonal) (k : ℕ) (hk : k ≤ n - 1) :
    let res := deflateZeroDiagRowsAux st k
    res.B.IsUpperBidiagonal ∧
      ∀ p : ℕ, p < k → (hp : p + 1 < n) →
        res.B ⟨p, by omega⟩ ⟨p, by omega⟩ = 0 →
        ∀ j : Fin n, res.B ⟨p, by omega⟩ j = 0 := by
  induction k with
  | zero => exact ⟨hB, fun p hp ↦ by omega⟩
  | succ k ih =>
    rcases ih (Nat.le_of_succ_le hk) with ⟨ihB, ihrow⟩
    set cur := deflateZeroDiagRowsAux st k
    have hcond : k + 1 < n ∧ k < m := ⟨by omega, by omega⟩
    dsimp only [deflateZeroDiagRowsAux]
    rw [dite_eq_left hcond]
    split_ifs with hc
    · have hspec := zeroDiagRowSweep_spec hnm ihB hcond.2 hcond.1 hc.1
      refine ⟨hspec.2.1, fun p hp hpn hzero j ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hp) with hlt | rfl
      · have hlt_row : ∀ q : Fin n,
            (zeroDiagRowSweep cur.B k * cur.B) ⟨p, by omega⟩ q = cur.B ⟨p, by omega⟩ q :=
          fun q ↦ zeroDiagRowSweepAux_mul_apply_lt cur.B k (n - 1 - k) (by dsimp; omega) q
        dsimp only at hzero ⊢
        rw [hlt_row ⟨p, by omega⟩] at hzero
        rw [hlt_row j]
        exact ihrow p hlt hpn hzero j
      · exact zeroDiagRowSweep_row_zero hnm ihB hcond.2 hcond.1 hc.1 j
    · refine ⟨ihB, fun p hp hpn hzero j ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hp) with hlt | rfl
      · exact ihrow p hlt hpn hzero j
      · have hsup : cur.B ⟨p, by omega⟩ ⟨p + 1, hpn⟩ = 0 := by
          by_contra hne
          exact hc ⟨hzero, hne⟩
        by_cases hj0 : (j : ℕ) = p
        · rw [show j = ⟨p, by omega⟩ from Fin.ext hj0]; exact hzero
        · by_cases hj1 : (j : ℕ) = p + 1
          · rw [show j = ⟨p + 1, hpn⟩ from Fin.ext hj1]; exact hsup
          · exact ihB ⟨p, by omega⟩ j ⟨by dsimp; omega, by dsimp; omega⟩

/-- `deflateZeroDiag` preserves `IsUpperBidiagonal` (`n ≤ m`). -/
theorem deflateZeroDiag_isUpperBidiagonal {m n : ℕ} (hnm : n ≤ m)
    {st : BidiagResult m n} (hB : st.B.IsUpperBidiagonal) :
    (deflateZeroDiag st).B.IsUpperBidiagonal := by
  have ⟨hcurB, _⟩ := deflateZeroDiagRowsAux_invariants hnm hB (n - 1) le_rfl
  dsimp only [deflateZeroDiag]
  split_ifs with h hc
  · exact (zeroDiagLastColSweep_spec h.1 h.2 hcurB hc.1).2.1
  · exact hcurB
  · exact hcurB

private lemma zeroDiagLastColSweepAux_diag_ne_zero {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℝ}
    {p : ℕ} (hpm : p < m) (hpn : p + 1 < n) (hp_ne : B ⟨p, hpm⟩ ⟨p, by omega⟩ ≠ 0) (k : ℕ) :
    (B * zeroDiagLastColSweepAux B k) ⟨p, hpm⟩ ⟨p, by omega⟩ ≠ 0 := by
  induction k with
  | zero => simpa [zeroDiagLastColSweepAux] using hp_ne
  | succ k ih =>
    dsimp only [zeroDiagLastColSweepAux]
    split_ifs with h
    · set M := B * zeroDiagLastColSweepAux B k
      set l := n - 2 - k
      set il : Fin m := ⟨l, h.2.2⟩
      set jl : Fin n := ⟨l, by omega⟩
      set jn : Fin n := ⟨n - 1, by omega⟩
      have hjln : jl ≠ jn := fun heq ↦ by
        have hv := congrArg Fin.val heq
        dsimp [jl, jn, l] at hv; omega
      rw [← Matrix.mul_assoc]
      by_cases hpl : p = l
      · have hpeq : (⟨p, hpm⟩ : Fin m) = il := Fin.ext hpl
        have hqeq : (⟨p, by omega⟩ : Fin n) = jl := Fin.ext hpl
        rw [hpeq, hqeq, givensRot_annihilate_right_mul_fst hjln]
        rw [Matrix.givensCos_mul_add_givensSin_mul]
        have hsq : 0 < ‖M il jl‖ ^ 2 + ‖M il jn‖ ^ 2 := by
          have hMne : M il jl ≠ 0 := by simpa [M, hpeq, hqeq] using ih
          positivity
        simpa using (Real.sqrt_pos.mpr hsq).ne'
      · have hne1 : (⟨p, by omega⟩ : Fin n) ≠ jl := fun heq ↦ hpl (congrArg Fin.val heq)
        have hne2 : (⟨p, by omega⟩ : Fin n) ≠ jn := fun heq ↦ by
          have hv := congrArg Fin.val heq
          dsimp [jn] at hv; omega
        rw [givensRot_annihilate_right_mul_ne _ _ M ⟨p, hpm⟩ hne1 hne2]
        exact ih
    · exact ih

/-- After `deflateZeroDiag` on an upper-bidiagonal matrix (`n ≤ m`), every zero diagonal entry has
vanishing adjacent superdiagonal entry (decoupling the matrix). -/
theorem deflateZeroDiag_superdiag_zero_of_diag_zero {m n : ℕ} (hnm : n ≤ m)
    {st : BidiagResult m n} (hB : st.B.IsUpperBidiagonal) :
    (∀ p : ℕ, (hp : p + 1 < n) →
      (deflateZeroDiag st).B ⟨p, by omega⟩ ⟨p, by omega⟩ = 0 →
      (deflateZeroDiag st).B ⟨p, by omega⟩ ⟨p + 1, hp⟩ = 0) ∧
    (∀ hn2 : 2 ≤ n,
      (deflateZeroDiag st).B ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ = 0 →
      (deflateZeroDiag st).B ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ = 0) := by
  have ⟨hcurB, hrow⟩ := deflateZeroDiagRowsAux_invariants hnm hB (n - 1) le_rfl
  set cur := deflateZeroDiagRowsAux st (n - 1)
  dsimp only [deflateZeroDiag]
  split_ifs with h hc
  · refine ⟨fun p hp hzero ↦ ?_, fun _ _ ↦
        zeroDiagLastColSweep_col_zero h.1 h.2 hcurB hc.1 ⟨n - 2, by omega⟩⟩
    change (cur.B * zeroDiagLastColSweep cur.B) ⟨p, by omega⟩ ⟨p, by omega⟩ = 0 at hzero
    change (cur.B * zeroDiagLastColSweep cur.B) ⟨p, by omega⟩ ⟨p + 1, hp⟩ = 0
    have hdiag_cur : cur.B ⟨p, by omega⟩ ⟨p, by omega⟩ = 0 := by
      by_contra hne
      have hne0 : (cur.B * zeroDiagLastColSweep cur.B) ⟨p, by omega⟩ ⟨p, by omega⟩ ≠ 0 := by
        simpa [zeroDiagLastColSweep] using
          zeroDiagLastColSweepAux_diag_ne_zero (by omega) hp hne (n - 1)
      exact hne0 hzero
    have hrow_zero := hrow p (by omega) hp hdiag_cur
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun c _ ↦ by rw [hrow_zero c, zero_mul]
  · refine ⟨fun p hp hzero ↦ hrow p (by omega) hp hzero ⟨p + 1, hp⟩, fun hn2 hzero ↦ ?_⟩
    by_contra hne
    exact hc ⟨hzero, hne⟩
  · exact ⟨fun p hp ↦ by omega, fun hn2 ↦ by omega⟩

/-- If an upper-bidiagonal matrix `st.B` (`2 ≤ n ≤ m`) has `(0, 0)` entry equal to `0`, then
`deflateZeroDiag st` annihilates the entire `0`-th row `(deflateZeroDiag st).B 0 j = 0`. -/
theorem deflateZeroDiag_row_zero_of_zero_zero {m n : ℕ} (hn2 : 2 ≤ n) (hnm : n ≤ m)
    {st : BidiagResult m n} (hB : st.B.IsUpperBidiagonal)
    (h00 : st.B ⟨0, by omega⟩ ⟨0, by omega⟩ = 0) (j : Fin n) :
    (deflateZeroDiag st).B ⟨0, by omega⟩ j = 0 := by
  have hcur : ∀ k : ℕ, 1 ≤ k → k ≤ n - 1 →
      ∀ q : Fin n, (deflateZeroDiagRowsAux st k).B ⟨0, by omega⟩ q = 0 := by
    intro k hk1 hkn
    induction k with
    | zero => omega
    | succ k ih =>
      intro q
      rcases eq_or_ne k 0 with rfl | hk0
      · have hcond : 0 + 1 < n ∧ 0 < m := ⟨hn2, by omega⟩
        by_cases hc : st.B ⟨0, hcond.2⟩ ⟨0, Nat.lt_of_succ_lt hcond.1⟩ = 0 ∧
            st.B ⟨0, hcond.2⟩ ⟨0 + 1, hcond.1⟩ ≠ 0
        · have h1 : deflateZeroDiagRowsAux st 1 =
              ⟨st.P * (zeroDiagRowSweep st.B 0)ᵀ,
               zeroDiagRowSweep st.B 0 * st.B, st.Q⟩ := by
            dsimp only [deflateZeroDiagRowsAux]
            rw [dite_eq_left hcond]
            exact ite_eq_left hc
          rw [h1]
          exact zeroDiagRowSweep_row_zero hnm hB hcond.2 hcond.1 hc.1 q
        · have h1 : deflateZeroDiagRowsAux st 1 = st := by
            dsimp only [deflateZeroDiagRowsAux]
            rw [dite_eq_left hcond]
            exact ite_eq_right hc
          rw [h1]
          have h01 : st.B ⟨0, by omega⟩ ⟨1, hn2⟩ = 0 := by
            by_contra hne
            exact hc ⟨h00, hne⟩
          by_cases hq0 : (q : ℕ) = 0
          · rw [show q = ⟨0, by omega⟩ from Fin.ext hq0]; exact h00
          · by_cases hq1 : (q : ℕ) = 1
            · rw [show q = ⟨1, hn2⟩ from Fin.ext hq1]; exact h01
            · exact hB ⟨0, by omega⟩ q ⟨by dsimp; omega, by dsimp; omega⟩
      · have hih := ih (by omega) (by omega)
        have hcond : k + 1 < n ∧ k < m := ⟨by omega, by omega⟩
        dsimp only [deflateZeroDiagRowsAux]
        rw [dite_eq_left hcond]
        split_ifs with hc
        · dsimp only
          rw [zeroDiagRowSweep,
            zeroDiagRowSweepAux_mul_apply_lt _ k (n - 1 - k) (by dsimp; omega) q]
          exact hih q
        · exact hih q
  have hrows : ∀ q : Fin n, (deflateZeroDiagRowsAux st (n - 1)).B ⟨0, by omega⟩ q = 0 :=
    hcur (n - 1) (by omega) le_rfl
  dsimp only [deflateZeroDiag]
  split_ifs with h hc
  · dsimp only
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun l _ ↦ by rw [hrows l, zero_mul]
  · exact hrows j
  · exact hrows j

private lemma deflateZeroDiagRowsAux_eq_self {m n : ℕ} {st : BidiagResult m n} (k : ℕ)
    (hnone : ∀ p < k, (hp : p + 1 < n ∧ p < m) →
      st.B ⟨p, hp.2⟩ ⟨p, Nat.lt_of_succ_lt hp.1⟩ = 0 →
      st.B ⟨p, hp.2⟩ ⟨p + 1, hp.1⟩ = 0) :
    deflateZeroDiagRowsAux st k = st := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have ih' := ih fun p hp ↦ hnone p (Nat.lt_succ_of_lt hp)
    dsimp only [deflateZeroDiagRowsAux]
    rw [ih']
    split_ifs with h hc
    · exfalso; exact hc.2 (hnone k (Nat.lt_succ_self k) h hc.1)
    · rfl
    · rfl

/-- If every zero diagonal entry already has vanishing adjacent superdiagonal entry (in particular,
when every diagonal entry is nonzero), `deflateZeroDiag` acts as the identity. -/
theorem deflateZeroDiag_eq_self {m n : ℕ} {st : BidiagResult m n}
    (hrows : ∀ p : ℕ, (hp : p + 1 < n ∧ p < m) →
      st.B ⟨p, hp.2⟩ ⟨p, Nat.lt_of_succ_lt hp.1⟩ = 0 →
      st.B ⟨p, hp.2⟩ ⟨p + 1, hp.1⟩ = 0)
    (hlast : ∀ (hn2 : 2 ≤ n) (hnm : n ≤ m),
      st.B ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ = 0 →
      st.B ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ = 0) :
    deflateZeroDiag st = st := by
  have haux := deflateZeroDiagRowsAux_eq_self (n - 1) fun p _ ↦ hrows p
  dsimp only [deflateZeroDiag]
  rw [haux]
  split_ifs with h hc
  · exfalso; exact hc.2 (hlast h.1 h.2 hc.1)
  · rfl
  · rfl

/-! ### 3. Block-diagonal embeddings and superdiagonal split selection -/

/-- Rectangular block-diagonal matrix `diag(B₁, B₂)` of size `m × n` formed from a `p × p`
top-left block `B₁` and `(m - p) × (n - p)` bottom-right block `B₂`. -/
def blockDiagRect (m n p : ℕ) (B₁ : Matrix (Fin p) (Fin p) ℝ)
    (B₂ : Matrix (Fin (m - p)) (Fin (n - p)) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun (i : Fin m) (j : Fin n) ↦
    if hi : (i : ℕ) < p then
      if hj : (j : ℕ) < p then B₁ ⟨i, hi⟩ ⟨j, hj⟩ else 0
    else
      if hj : p ≤ (j : ℕ) then
        B₂ ⟨(i : ℕ) - p, by omega⟩ ⟨(j : ℕ) - p, by omega⟩
      else 0

/-- Top-left `p × p` submatrix of `B : Matrix (Fin m) (Fin n) ℝ` (zero-padded out of bounds). -/
def topLeftBlock {m n : ℕ} (p : ℕ) (B : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun (i j : Fin p) ↦
    if hi : (i : ℕ) < m then
      if hj : (j : ℕ) < n then B ⟨i, hi⟩ ⟨j, hj⟩ else 0
    else 0

/-- Bottom-right `(m - p) × (n - p)` submatrix of `B : Matrix (Fin m) (Fin n) ℝ`. -/
def bottomRightBlock {m n : ℕ} (p : ℕ) (B : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin (m - p)) (Fin (n - p)) ℝ :=
  Matrix.of fun (i : Fin (m - p)) (j : Fin (n - p)) ↦ B ⟨p + i, by omega⟩ ⟨p + j, by omega⟩

@[simp]
theorem blockDiagRect_apply_lt_lt {m n p : ℕ} (B₁ : Matrix (Fin p) (Fin p) ℝ)
    (B₂ : Matrix (Fin (m - p)) (Fin (n - p)) ℝ) {i : Fin m} {j : Fin n}
    (hi : (i : ℕ) < p) (hj : (j : ℕ) < p) :
    blockDiagRect m n p B₁ B₂ i j = B₁ ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp [blockDiagRect, hi, hj]

@[simp]
theorem blockDiagRect_apply_lt_ge {m n p : ℕ} (B₁ : Matrix (Fin p) (Fin p) ℝ)
    (B₂ : Matrix (Fin (m - p)) (Fin (n - p)) ℝ) {i : Fin m} {j : Fin n}
    (hi : (i : ℕ) < p) (hj : p ≤ (j : ℕ)) :
    blockDiagRect m n p B₁ B₂ i j = 0 := by
  simp [blockDiagRect, hi, Nat.not_lt.mpr hj]

@[simp]
theorem blockDiagRect_apply_ge_lt {m n p : ℕ} (B₁ : Matrix (Fin p) (Fin p) ℝ)
    (B₂ : Matrix (Fin (m - p)) (Fin (n - p)) ℝ) {i : Fin m} {j : Fin n}
    (hi : p ≤ (i : ℕ)) (hj : (j : ℕ) < p) :
    blockDiagRect m n p B₁ B₂ i j = 0 := by
  simp [blockDiagRect, Nat.not_lt.mpr hi, Nat.not_le.mpr hj]

@[simp]
theorem blockDiagRect_apply_ge_ge {m n p : ℕ} (B₁ : Matrix (Fin p) (Fin p) ℝ)
    (B₂ : Matrix (Fin (m - p)) (Fin (n - p)) ℝ) {i : Fin m} {j : Fin n}
    (hi : p ≤ (i : ℕ)) (hj : p ≤ (j : ℕ)) :
    blockDiagRect m n p B₁ B₂ i j =
      B₂ ⟨(i : ℕ) - p, by omega⟩ ⟨(j : ℕ) - p, by omega⟩ := by
  simp [blockDiagRect, Nat.not_lt.mpr hi, hj]

@[simp]
theorem blockDiagRect_one {m p : ℕ} (_hpm : p ≤ m) :
    blockDiagRect m m p (1 : Matrix (Fin p) (Fin p) ℝ) (1 : Matrix (Fin (m - p)) (Fin (m - p)) ℝ) =
      1 := by
  ext i j
  by_cases hi : (i : ℕ) < p <;> by_cases hj : (j : ℕ) < p
  · simp [hi, hj, Matrix.one_apply, Fin.ext_iff]
  · simp [hi, Nat.not_lt.mp hj, show i ≠ j from fun h ↦ hj (h ▸ hi)]
  · simp [Nat.not_lt.mp hi, hj, show i ≠ j from fun h ↦ hi (h ▸ hj)]
  · simp only [blockDiagRect_apply_ge_ge _ _ (Nat.not_lt.mp hi) (Nat.not_lt.mp hj),
      Matrix.one_apply, Fin.ext_iff]
    by_cases hij : (i : ℕ) = (j : ℕ)
    · simp [hij]
    · have hsub : (i : ℕ) - p ≠ (j : ℕ) - p := by omega
      simp [hij, hsub]

@[simp]
theorem blockDiagRect_transpose {m n p : ℕ} (_hpm : p ≤ m) (_hpn : p ≤ n)
    (B₁ : Matrix (Fin p) (Fin p) ℝ) (B₂ : Matrix (Fin (m - p)) (Fin (n - p)) ℝ) :
    (blockDiagRect m n p B₁ B₂)ᵀ = blockDiagRect n m p B₁ᵀ B₂ᵀ := by
  ext i j
  rw [Matrix.transpose_apply]
  by_cases hi : (i : ℕ) < p <;> by_cases hj : (j : ℕ) < p
  · simp [hi, hj]
  · simp [hi, Nat.not_lt.mp hj]
  · simp [Nat.not_lt.mp hi, hj]
  · simp [Nat.not_lt.mp hi, Nat.not_lt.mp hj]

private lemma sum_fin_split_block {k p : ℕ} (hpk : p ≤ k) (f : Fin k → ℝ) :
    ∑ l : Fin k, f l =
      (∑ l : Fin p, f ⟨l, lt_of_lt_of_le l.2 hpk⟩) +
        (∑ l : Fin (k - p), f ⟨p + l, by omega⟩) := by
  have heq : p + (k - p) = k := Nat.add_sub_of_le hpk
  rw [← Equiv.sum_comp (finCongr heq) f, Fin.sum_univ_add]
  rfl

@[simp]
theorem blockDiagRect_mul {m k n p : ℕ} (_hpm : p ≤ m) (hpk : p ≤ k) (_hpn : p ≤ n)
    (A₁ : Matrix (Fin p) (Fin p) ℝ) (A₂ : Matrix (Fin (m - p)) (Fin (k - p)) ℝ)
    (B₁ : Matrix (Fin p) (Fin p) ℝ) (B₂ : Matrix (Fin (k - p)) (Fin (n - p)) ℝ) :
    blockDiagRect m k p A₁ A₂ * blockDiagRect k n p B₁ B₂ =
      blockDiagRect m n p (A₁ * B₁) (A₂ * B₂) := by
  ext i j
  rw [Matrix.mul_apply, sum_fin_split_block hpk]
  by_cases hi : (i : ℕ) < p <;> by_cases hj : (j : ℕ) < p
  · have h2 : ∑ l : Fin (k - p),
        blockDiagRect m k p A₁ A₂ i ⟨p + l, by omega⟩ *
          blockDiagRect k n p B₁ B₂ ⟨p + l, by omega⟩ j = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by
        rw [blockDiagRect_apply_lt_ge _ _ hi (by dsimp; omega), zero_mul]
    rw [h2, add_zero, blockDiagRect_apply_lt_lt _ _ hi hj, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hl : ((⟨(l : ℕ), lt_of_lt_of_le l.2 hpk⟩ : Fin k) : ℕ) < p := l.2
    rw [blockDiagRect_apply_lt_lt _ _ hi hl, blockDiagRect_apply_lt_lt _ _ hl hj]
  · have hj' : p ≤ (j : ℕ) := Nat.not_lt.mp hj
    have h1 : ∑ l : Fin p,
        blockDiagRect m k p A₁ A₂ i ⟨l, lt_of_lt_of_le l.2 hpk⟩ *
          blockDiagRect k n p B₁ B₂ ⟨l, lt_of_lt_of_le l.2 hpk⟩ j = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by
        have hl : ((⟨(l : ℕ), lt_of_lt_of_le l.2 hpk⟩ : Fin k) : ℕ) < p := l.2
        rw [blockDiagRect_apply_lt_ge _ _ hl hj', mul_zero]
    have h2 : ∑ l : Fin (k - p),
        blockDiagRect m k p A₁ A₂ i ⟨p + l, by omega⟩ *
          blockDiagRect k n p B₁ B₂ ⟨p + l, by omega⟩ j = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by
        rw [blockDiagRect_apply_lt_ge _ _ hi (by dsimp; omega), zero_mul]
    rw [h1, h2, add_zero, blockDiagRect_apply_lt_ge _ _ hi hj']
  · have hi' : p ≤ (i : ℕ) := Nat.not_lt.mp hi
    have h1 : ∑ l : Fin p,
        blockDiagRect m k p A₁ A₂ i ⟨l, lt_of_lt_of_le l.2 hpk⟩ *
          blockDiagRect k n p B₁ B₂ ⟨l, lt_of_lt_of_le l.2 hpk⟩ j = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by
        have hl : ((⟨(l : ℕ), lt_of_lt_of_le l.2 hpk⟩ : Fin k) : ℕ) < p := l.2
        rw [blockDiagRect_apply_ge_lt _ _ hi' hl, zero_mul]
    have h2 : ∑ l : Fin (k - p),
        blockDiagRect m k p A₁ A₂ i ⟨p + l, by omega⟩ *
          blockDiagRect k n p B₁ B₂ ⟨p + l, by omega⟩ j = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by
        rw [blockDiagRect_apply_ge_lt _ _ (by dsimp; omega) hj, mul_zero]
    rw [h1, h2, add_zero, blockDiagRect_apply_ge_lt _ _ hi' hj]
  · have hi' : p ≤ (i : ℕ) := Nat.not_lt.mp hi
    have hj' : p ≤ (j : ℕ) := Nat.not_lt.mp hj
    have h1 : ∑ l : Fin p,
        blockDiagRect m k p A₁ A₂ i ⟨l, lt_of_lt_of_le l.2 hpk⟩ *
          blockDiagRect k n p B₁ B₂ ⟨l, lt_of_lt_of_le l.2 hpk⟩ j = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by
        have hl : ((⟨(l : ℕ), lt_of_lt_of_le l.2 hpk⟩ : Fin k) : ℕ) < p := l.2
        rw [blockDiagRect_apply_ge_lt _ _ hi' hl, zero_mul]
    rw [h1, zero_add, blockDiagRect_apply_ge_ge _ _ hi' hj', Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hl : p ≤ ((⟨p + (l : ℕ), by omega⟩ : Fin k) : ℕ) := by dsimp; omega
    rw [blockDiagRect_apply_ge_ge _ _ hi' hl, blockDiagRect_apply_ge_ge _ _ hl hj']
    simp

/-- Block-diagonal composition of two orthogonal matrices is orthogonal. -/
theorem blockDiagRect_mem_orthogonalGroup {m p : ℕ} (hpm : p ≤ m)
    {P₁ : Matrix (Fin p) (Fin p) ℝ} {P₂ : Matrix (Fin (m - p)) (Fin (m - p)) ℝ}
    (hP₁ : P₁ ∈ Matrix.orthogonalGroup (Fin p) ℝ)
    (hP₂ : P₂ ∈ Matrix.orthogonalGroup (Fin (m - p)) ℝ) :
    blockDiagRect m m p P₁ P₂ ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  have h1 : P₁ * P₁ᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hP₁
  have h2 : P₂ * P₂ᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hP₂
  simpa [Matrix.star_eq_conjTranspose, blockDiagRect_transpose hpm hpm,
    blockDiagRect_mul hpm hpm hpm, h1, h2] using blockDiagRect_one hpm

/-- Block-diagonal composition of two upper-bidiagonal matrices is upper bidiagonal. -/
theorem isUpperBidiagonal_blockDiagRect {m n p : ℕ}
    {B₁ : Matrix (Fin p) (Fin p) ℝ} {B₂ : Matrix (Fin (m - p)) (Fin (n - p)) ℝ}
    (hB₁ : B₁.IsUpperBidiagonal) (hB₂ : B₂.IsUpperBidiagonal) :
    (blockDiagRect m n p B₁ B₂).IsUpperBidiagonal := by
  intro i j hij
  dsimp [blockDiagRect]
  split_ifs with hi hj hj'
  · exact hB₁ ⟨i, hi⟩ ⟨j, hj⟩ ⟨by dsimp; omega, by dsimp; omega⟩
  · rfl
  · exact hB₂ ⟨(i : ℕ) - p, by omega⟩ ⟨(j : ℕ) - p, by omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩
  · rfl

/-- `topLeftBlock p B` inherits `IsUpperBidiagonal` from `B`. -/
theorem isUpperBidiagonal_topLeftBlock {m n p : ℕ} {B : Matrix (Fin m) (Fin n) ℝ}
    (hB : B.IsUpperBidiagonal) : (topLeftBlock p B).IsUpperBidiagonal := by
  intro i j hij
  dsimp [topLeftBlock]
  split_ifs with hi hj
  · exact hB ⟨i, hi⟩ ⟨j, hj⟩ hij
  · rfl
  · rfl

/-- `bottomRightBlock p B` inherits `IsUpperBidiagonal` from `B`. -/
theorem isUpperBidiagonal_bottomRightBlock {m n p : ℕ} {B : Matrix (Fin m) (Fin n) ℝ}
    (hB : B.IsUpperBidiagonal) : (bottomRightBlock p B).IsUpperBidiagonal := by
  intro i j hij
  exact hB ⟨p + i, by omega⟩ ⟨p + j, by omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩

/-- Predicate stating that `B : Matrix (Fin m) (Fin n) ℝ` has zero off-diagonal blocks across
cut index `p`. -/
def IsBlockDecoupled {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (p : ℕ) : Prop :=
  ∀ (i : Fin m) (j : Fin n),
    (((i : ℕ) < p ∧ p ≤ (j : ℕ)) ∨ (p ≤ (i : ℕ) ∧ (j : ℕ) < p)) → B i j = 0

/-- Definitional characterization of `IsBlockDecoupled`. -/
theorem isBlockDecoupled_iff {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℝ} {p : ℕ} :
    IsBlockDecoupled B p ↔
      ∀ (i : Fin m) (j : Fin n),
        (((i : ℕ) < p ∧ p ≤ (j : ℕ)) ∨ (p ≤ (i : ℕ) ∧ (j : ℕ) < p)) → B i j = 0 := by rfl

/-- Reassembling a matrix decoupled at `p` from `topLeftBlock p B` and `bottomRightBlock p B`
recovers `B`. -/
theorem blockDiagRect_topLeft_bottomRight {m n p : ℕ} (hpm : p ≤ m) (hpn : p ≤ n)
    {B : Matrix (Fin m) (Fin n) ℝ} (hdec : IsBlockDecoupled B p) :
    blockDiagRect m n p (topLeftBlock p B) (bottomRightBlock p B) = B := by
  ext i j
  by_cases hi : (i : ℕ) < p <;> by_cases hj : (j : ℕ) < p
  · rw [blockDiagRect_apply_lt_lt _ _ hi hj]
    simp [topLeftBlock, lt_of_lt_of_le hi hpm, lt_of_lt_of_le hj hpn]
  · rw [blockDiagRect_apply_lt_ge _ _ hi (Nat.not_lt.mp hj)]
    exact (hdec i j (Or.inl ⟨hi, Nat.not_lt.mp hj⟩)).symm
  · rw [blockDiagRect_apply_ge_lt _ _ (Nat.not_lt.mp hi) hj]
    exact (hdec i j (Or.inr ⟨Nat.not_lt.mp hi, hj⟩)).symm
  · rw [blockDiagRect_apply_ge_ge _ _ (Nat.not_lt.mp hi) (Nat.not_lt.mp hj)]
    simp only [bottomRightBlock, Matrix.of_apply]
    congr 1
    · exact Fin.ext (by dsimp; omega)
    · exact Fin.ext (by dsimp; omega)

private noncomputable def findDecoupleSplitAux {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) :
    ℕ → Option ℕ
  | 0 => none
  | k + 1 =>
      match findDecoupleSplitAux B k with
      | some p => some p
      | none =>
          let p := k + 1
          have := Classical.propDecidable (IsBlockDecoupled B p)
          if _h : p < n ∧ p ≤ m ∧ IsBlockDecoupled B p then some p else none

/-- Returns the smallest cut index `p ∈ [1, n - 1]` (`p ≤ m`) at which `B` is block-decoupled,
or `none` if no such split exists. -/
noncomputable def findDecoupleSplit {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) : Option ℕ :=
  findDecoupleSplitAux B (n - 1)

private lemma findDecoupleSplitAux_spec {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (k p : ℕ)
    (h : findDecoupleSplitAux B k = some p) :
    1 ≤ p ∧ p ≤ k ∧ p < n ∧ p ≤ m ∧ IsBlockDecoupled B p := by
  induction k with
  | zero => simp [findDecoupleSplitAux] at h
  | succ k ih =>
    dsimp only [findDecoupleSplitAux] at h
    cases hrec : findDecoupleSplitAux B k with
    | some q =>
      rw [hrec] at h
      obtain ⟨rfl⟩ := Option.some.inj h
      have ⟨h1, h2, h3, h4, h5⟩ := ih hrec
      exact ⟨h1, Nat.le_succ_of_le h2, h3, h4, h5⟩
    | none =>
      rw [hrec] at h
      split_ifs at h with hc
      · obtain ⟨rfl⟩ := Option.some.inj h
        exact ⟨Nat.succ_pos _, le_rfl, hc.1, hc.2.1, hc.2.2⟩

/-- Soundness of `findDecoupleSplit`: any returned split `p` satisfies `1 ≤ p < n`, `p ≤ m`, and
`IsBlockDecoupled B p`. -/
theorem findDecoupleSplit_spec {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℝ} {p : ℕ}
    (h : findDecoupleSplit B = some p) :
    1 ≤ p ∧ p < n ∧ p ≤ m ∧ IsBlockDecoupled B p :=
  let ⟨h1, _, h3, h4, h5⟩ := findDecoupleSplitAux_spec B (n - 1) p h
  ⟨h1, h3, h4, h5⟩

private lemma findDecoupleSplitAux_eq_none {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (k : ℕ)
    (hno : ∀ p : ℕ, 1 ≤ p → p ≤ k → p < n → p ≤ m → ¬ IsBlockDecoupled B p) :
    findDecoupleSplitAux B k = none := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp only [findDecoupleSplitAux]
    rw [ih fun p h1 h2 ↦ hno p h1 (Nat.le_succ_of_le h2)]
    split_ifs with hc
    · exact False.elim (hno (k + 1) (Nat.succ_pos _) le_rfl hc.1 hc.2.1 hc.2.2)
    · rfl

/-- If every superdiagonal entry `(q, q + 1)` (`q + 1 < n`) of `B` is nonzero (`n ≤ m`), then
`findDecoupleSplit B = none`. -/
theorem findDecoupleSplit_eq_none_of_superdiag_ne_zero {m n : ℕ} (hnm : n ≤ m)
    {B : Matrix (Fin m) (Fin n) ℝ}
    (hsup : ∀ q : ℕ, (hq : q + 1 < n) → B ⟨q, by omega⟩ ⟨q + 1, hq⟩ ≠ 0) :
    findDecoupleSplit B = none := by
  refine findDecoupleSplitAux_eq_none B (n - 1) fun p hp1 _ hpn hpm hdec ↦ ?_
  have hq : (p - 1) + 1 < n := by omega
  have h0 := hdec ⟨p - 1, by omega⟩ ⟨p, hpn⟩ (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩)
  exact hsup (p - 1) hq (by simpa [Nat.sub_add_cancel hp1] using h0)

private lemma findDecoupleSplitAux_ne_none_of_isBlockDecoupled {m n p : ℕ}
    (hp1 : 1 ≤ p) (hpn : p < n) (hpm : p ≤ m) {B : Matrix (Fin m) (Fin n) ℝ}
    (hdec : IsBlockDecoupled B p) (k : ℕ) (hpk : p ≤ k) :
    findDecoupleSplitAux B k ≠ none := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [findDecoupleSplitAux]
    cases h : findDecoupleSplitAux B k with
    | some _ => simp
    | none =>
      rcases Nat.lt_or_eq_of_le hpk with hlt | rfl
      · exact absurd h (ih (Nat.lt_succ_iff.mp hlt))
      · dsimp only
        rw [dite_eq_left ⟨hpn, hpm, hdec⟩]
        simp

/-- If `B` is block-decoupled at some cut `1 ≤ p < n` (`p ≤ m`), then `findDecoupleSplit B`
returns `some q` with `1 ≤ q < n`, `q ≤ m`, and `IsBlockDecoupled B q`. -/
theorem exists_findDecoupleSplit_of_isBlockDecoupled {m n p : ℕ} (hp1 : 1 ≤ p) (hpn : p < n)
    (hpm : p ≤ m) {B : Matrix (Fin m) (Fin n) ℝ} (hdec : IsBlockDecoupled B p) :
    ∃ q : ℕ, findDecoupleSplit B = some q ∧ 1 ≤ q ∧ q < n ∧ q ≤ m ∧ IsBlockDecoupled B q := by
  cases h : findDecoupleSplit B with
  | some q => exact ⟨q, rfl, findDecoupleSplit_spec h⟩
  | none =>
    exact absurd h (findDecoupleSplitAux_ne_none_of_isBlockDecoupled hp1 hpn hpm hdec (n - 1)
      (by omega))

end Papers.arxiv_2602_18950

