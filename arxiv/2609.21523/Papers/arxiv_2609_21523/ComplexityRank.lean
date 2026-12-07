module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Katende, "What Must Survive? Exact
   Task-Information--State Frontiers Under Partial Task Revelation", arXiv:2609.21523 (v2),
   https://arxiv.org/abs/2609.21523. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_21523.ComplexityDefs

import Papers.arxiv_2609_21523.ExactFrontier
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Integer Matrix Rank Certificates and Cell-Masked Stacked Rank

Develops the linear-algebraic machinery underlying the $\mathrm{NP}$ certificate for Corollary 2.5
(`cor:nphard`) of Katende (arXiv:2609.21523v2):

- `taskOfRow`: computable index mapping a global row $r < \sum_u r_u$ to its owning task
  $u \in [m]$.
- `cellMaskedIntMat` and `stackedRank_eq_rank_cellMaskedIntMat`: proves that masking rows outside
  advice cell $C_c$ yields an integer matrix of full global height `rowDims.sum` whose real rank
  equals `stackedRank I.toLinearMaps C_c`.
- `rank_le_iff_exists_int_factor`: characterizes `(M.map Int.cast).rank ≤ r₀` via a positive
  integer multiplier $\Delta \ge 1$ and polynomial-bit-bounded integer factors $D, E$ satisfying
  $\Delta M = D E$, constructed via `Matrix.exists_eq_mul_fin_rank`,
  `Matrix.le_rank_iff_exists_det_submatrix_ne_zero`, and `Matrix.adjugate`.
- `exactTaskFrontier_mem_iff_cert`: clean certificate characterization of
  `exactTaskFrontierLanguage`.

## Source correspondence

- `main.tex` (arXiv:2609.21523v2): Corollary 2.5 (`cor:nphard`,
  L225–235, $\mathrm{NP}$ membership argument).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21523

open Module Computability

/-! ### Section 1: Global-Row-to-Task Map and Cell-Masked Stacked Rank -/

section MaskedMatrix

/-- Computable task index owning global row `r`: counts `v < m` with `rowOffset (v + 1) ≤ r`. -/
def taskOfRow (I : LinearTaskFrontierInstance) (r : ℕ) : ℕ :=
  ((List.range I.rowDims.length).filter (fun v ↦ decide (I.rowOffset (v + 1) ≤ r))).length

lemma taskOfRow_def (I : LinearTaskFrontierInstance) (r : ℕ) :
    taskOfRow I r =
      ((List.range I.rowDims.length).filter (fun v ↦ decide (I.rowOffset (v + 1) ≤ r))).length :=
  by rfl

private lemma filter_range_lt_length {m k : ℕ} (hk : k ≤ m) :
    ((List.range m).filter (fun v ↦ decide (v < k))).length = k := by
  induction m with
  | zero => simp [show k = 0 by omega]
  | succ m ih =>
    rw [List.range_succ, List.filter_append, List.length_append]
    by_cases hkm : k ≤ m
    · have hfalse : decide (m < k) = false := decide_eq_false (by omega)
      simp [hfalse, ih hkm]
    · have hmk : k = m + 1 := by omega
      subst hmk
      have hself : (List.range m).filter (fun v ↦ decide (v < m + 1)) = List.range m :=
        List.filter_eq_self.mpr fun v hv ↦ decide_eq_true (by
          have := List.mem_range.mp hv; omega)
      have hm_lt : decide (m < m + 1) = true := decide_eq_true (Nat.lt_succ_self m)
      rw [hself, List.length_range, List.filter_cons, hm_lt]
      simp

lemma taskOfRow_rowOffset_add (I : LinearTaskFrontierInstance) (u : Fin I.rowDims.length)
    (i : Fin (I.rowDimAt u)) :
    taskOfRow I (I.rowOffset u.1 + i.1) = u.1 := by
  rw [taskOfRow_def]
  have hcongr : (List.range I.rowDims.length).filter
        (fun v ↦ decide (I.rowOffset (v + 1) ≤ I.rowOffset u.1 + i.1)) =
      (List.range I.rowDims.length).filter (fun v ↦ decide (v < u.1)) := by
    refine List.filter_congr fun v _ ↦ ?_
    simp only [decide_eq_decide]
    constructor
    · intro hle
      by_contra! huv
      have hsucc := I.rowOffset_succ u.2
      have hmono := I.rowOffset_le_of_le (show u.1 + 1 ≤ v + 1 by omega)
      have hi : i.1 < I.rowDims[u.1] := by
        simpa only [LinearTaskFrontierInstance.rowDimAt_def] using i.2
      omega
    · intro hlt
      exact (I.rowOffset_le_of_le (show v + 1 ≤ u.1 by omega)).trans (Nat.le_add_right _ _)
  rw [hcongr]
  exact filter_range_lt_length u.2.le

lemma taskOfRow_lt_and_bounds (I : LinearTaskFrontierInstance) {r : ℕ}
    (hr : r < I.rowDims.sum) :
    ∃ (u : Fin I.rowDims.length) (i : Fin (I.rowDimAt u)),
      taskOfRow I r = u.1 ∧ I.rowOffset u.1 + i.1 = r := by
  classical
  have hm_pos : 0 < I.rowDims.length := by
    by_contra! h0
    have hlen : I.rowDims.length = 0 := by omega
    rw [List.length_eq_zero_iff] at hlen
    simp [hlen] at hr
  have hex : ∃ v, v < I.rowDims.length ∧ r < I.rowOffset (v + 1) := by
    refine ⟨I.rowDims.length - 1, by omega, ?_⟩
    rw [show I.rowDims.length - 1 + 1 = I.rowDims.length by omega, I.rowOffset_length]
    exact hr
  let k := Nat.find hex
  have hk_spec : k < I.rowDims.length ∧ r < I.rowOffset (k + 1) := Nat.find_spec hex
  have hk_low : I.rowOffset k ≤ r := by
    by_cases hk0 : k = 0
    · simp [hk0]
    · have hk' : k - 1 < Nat.find hex := Nat.sub_lt (Nat.pos_of_ne_zero hk0) Nat.zero_lt_one
      have hmin := Nat.find_min hex hk'
      push Not at hmin
      have hsucc := hmin (by omega)
      rwa [show k - 1 + 1 = k by omega] at hsucc
  have hk_succ := I.rowOffset_succ hk_spec.1
  let u : Fin I.rowDims.length := ⟨k, hk_spec.1⟩
  let i : Fin (I.rowDimAt u) := ⟨r - I.rowOffset k, by
    rw [LinearTaskFrontierInstance.rowDimAt_def]
    dsimp [u]
    omega⟩
  have hsum : I.rowOffset u.1 + i.1 = r := by dsimp [u, i]; omega
  refine ⟨u, i, ?_, hsum⟩
  rw [← hsum]
  exact taskOfRow_rowOffset_add I u i

/-- Integer `rowDims.sum × ambientDim` matrix retaining rows assigned to cell `c` and zeroing all
other rows. -/
def cellMaskedIntMat (I : LinearTaskFrontierInstance) {K_eff : ℕ}
    (assign : Fin I.rowDims.length → Fin K_eff) (c : Fin K_eff) :
    Matrix (Fin I.rowDims.sum) (Fin I.ambientDim) ℤ :=
  Matrix.of fun r j ↦
    if h : taskOfRow I r.1 < I.rowDims.length then
      if assign ⟨taskOfRow I r.1, h⟩ = c then
        I.entries.getD (r.1 * I.ambientDim + j.1) 0
      else 0
    else 0

lemma cellMaskedIntMat_apply (I : LinearTaskFrontierInstance) {K_eff : ℕ}
    (assign : Fin I.rowDims.length → Fin K_eff) (c : Fin K_eff)
    (r : Fin I.rowDims.sum) (j : Fin I.ambientDim) :
    cellMaskedIntMat I assign c r j =
      if h : taskOfRow I r.1 < I.rowDims.length then
        if assign ⟨taskOfRow I r.1, h⟩ = c then
          I.entries.getD (r.1 * I.ambientDim + j.1) 0
        else 0
      else 0 := by
  rfl

lemma cellMaskedIntMat_rowOffset_add (I : LinearTaskFrontierInstance) {K_eff : ℕ}
    (assign : Fin I.rowDims.length → Fin K_eff) (c : Fin K_eff)
    (u : Fin I.rowDims.length) (i : Fin (I.rowDimAt u)) (j : Fin I.ambientDim) :
    cellMaskedIntMat I assign c ⟨I.rowOffset u.1 + i.1, I.rowOffset_add_lt u i⟩ j =
      if assign u = c then I.taskIntMatrix u i j else 0 := by
  rw [cellMaskedIntMat_apply]
  have htask : taskOfRow I (I.rowOffset u.1 + i.1) = u.1 := taskOfRow_rowOffset_add I u i
  simp only [htask, u.2, ↓reduceDIte, Fin.eta, LinearTaskFrontierInstance.taskIntMatrix_apply]

theorem stackedRank_eq_rank_cellMaskedIntMat (I : LinearTaskFrontierInstance) {K_eff : ℕ}
    (assign : Fin I.rowDims.length → Fin K_eff) (c : Fin K_eff) :
    stackedRank I.toLinearMaps (Finset.univ.filter fun u ↦ assign u = c) =
      ((cellMaskedIntMat I assign c).map ((↑) : ℤ → ℝ)).rank := by
  let C_c : Finset (Fin I.rowDims.length) := Finset.univ.filter fun u ↦ assign u = c
  let M_R : Matrix (Fin I.rowDims.sum) (Fin I.ambientDim) ℝ :=
    (cellMaskedIntMat I assign c).map ((↑) : ℤ → ℝ)
  have hrow_eval : ∀ (u : Fin I.rowDims.length) (i : Fin (I.rowDimAt u))
      (x : EuclideanSpace ℝ (Fin I.ambientDim)),
      M_R.toEuclideanLin x ⟨I.rowOffset u.1 + i.1, I.rowOffset_add_lt u i⟩ =
        if assign u = c then (I.toLinearMaps u x) i else 0 := fun u i x ↦ by
    by_cases huc : assign u = c
    · rw [LinearTaskFrontierInstance.toLinearMaps_def]
      simp only [M_R, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        WithLp.ofLp_toLp, Matrix.map_apply, cellMaskedIntMat_rowOffset_add, huc, ↓reduceIte,
        LinearTaskFrontierInstance.taskMatrix_apply, LinearTaskFrontierInstance.taskIntMatrix_apply]
    · simp only [M_R, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        WithLp.ofLp_toLp, Matrix.map_apply, cellMaskedIntMat_rowOffset_add, huc, ↓reduceIte,
        Int.cast_zero, zero_mul, Finset.sum_const_zero]
  have hker : LinearMap.ker M_R.toEuclideanLin = LinearMap.ker (stackedOp I.toLinearMaps C_c) := by
    ext x
    simp only [LinearMap.mem_ker]
    constructor
    · intro hx
      ext u i
      have huc : assign u.1 = c := (Finset.mem_filter.mp u.2).2
      have hr := congrArg (fun y ↦ y ⟨I.rowOffset u.1.1 + i.1, I.rowOffset_add_lt u.1 i⟩) hx
      rw [hrow_eval u.1 i x] at hr
      simp only [huc, ↓reduceIte, PiLp.zero_apply] at hr
      rw [stackedOp_apply, PiLp.zero_apply, PiLp.zero_apply]
      exact hr
    · intro hx
      ext r
      obtain ⟨u, i, _, hr_eq⟩ := taskOfRow_lt_and_bounds I r.2
      have hr_fin : r = ⟨I.rowOffset u.1 + i.1, I.rowOffset_add_lt u i⟩ := Fin.ext hr_eq.symm
      rw [hr_fin, hrow_eval u i x, PiLp.zero_apply]
      by_cases huc : assign u = c
      · simp only [huc, ↓reduceIte]
        have hu_mem : u ∈ C_c := Finset.mem_filter.mpr ⟨Finset.mem_univ u, huc⟩
        have hxu := congrArg (fun y ↦ (y ⟨u, hu_mem⟩) i) hx
        simpa only [stackedOp_apply, PiLp.zero_apply] using hxu
      · simp only [huc, ↓reduceIte]
  rw [stackedRank_def, taskRank_def, Matrix.rank_eq_finrank_range_toEuclideanLin M_R]
  have hdim1 := LinearMap.finrank_range_add_finrank_ker (stackedOp I.toLinearMaps C_c)
  have hdim2 := LinearMap.finrank_range_add_finrank_ker M_R.toEuclideanLin
  have hker_dim : Module.finrank ℝ (LinearMap.ker M_R.toEuclideanLin) =
      Module.finrank ℝ (LinearMap.ker (stackedOp I.toLinearMaps C_c)) :=
    congrArg (fun S : Submodule ℝ (EuclideanSpace ℝ (Fin I.ambientDim)) ↦ Module.finrank ℝ S) hker
  rw [hker_dim] at hdim2
  exact Nat.add_right_cancel (hdim1.trans hdim2.symm)

end MaskedMatrix

/-! ### Section 2: Integer Rank Certificate Factorization and Coefficient Bounds -/

section RankFactor

private lemma nat_factorial_le_pow : ∀ k : ℕ, Nat.factorial k ≤ k ^ k
  | 0 => by simp
  | k + 1 => by
    rw [Nat.factorial_succ]
    have ih := nat_factorial_le_pow k
    have hpow : k ^ k ≤ (k + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ k) k
    have hmul : (k + 1) * Nat.factorial k ≤ (k + 1) * (k + 1) ^ k :=
      Nat.mul_le_mul_left (k + 1) (ih.trans hpow)
    simpa [pow_succ'] using hmul

private lemma fin_perm_card_eq_factorial (k : ℕ) :
    Fintype.card (Equiv.Perm (Fin k)) = Nat.factorial k :=
  (Fintype.card_perm).trans (by rw [Fintype.card_fin])

private lemma int_det_natAbs_le {k : ℕ} (S : Matrix (Fin k) (Fin k) ℤ) {Bnd : ℕ}
    (hS : ∀ i j, (S i j).natAbs ≤ Bnd) :
    S.det.natAbs ≤ Nat.factorial k * Bnd ^ k := by
  rw [Matrix.det_apply]
  calc (∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • ∏ i, S (σ i) i).natAbs
      ≤ ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ • ∏ i, S (σ i) i).natAbs := by
        simpa using Int.natAbs_sum_le (Finset.univ : Finset (Equiv.Perm (Fin k)))
          (fun σ ↦ Equiv.Perm.sign σ • ∏ i, S (σ i) i)
    _ ≤ ∑ _σ : Equiv.Perm (Fin k), Bnd ^ k := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        have hprod : (Equiv.Perm.sign σ • ∏ i, S (σ i) i).natAbs = (∏ i, S (σ i) i).natAbs := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hprod, Int.natAbs_prod]
        calc (∏ i : Fin k, (S (σ i) i).natAbs)
            ≤ ∏ _i : Fin k, Bnd := Finset.prod_le_prod fun i _ ↦ hS (σ i) i
          _ = Bnd ^ k := by simp
    _ = Nat.factorial k * Bnd ^ k := by
        rw [Finset.sum_const, Finset.card_univ, fin_perm_card_eq_factorial, smul_eq_mul]

private lemma int_map_rat_det {k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ) :
    (A.map ((↑) : ℤ → ℚ)).det = (A.det : ℚ) := by
  rw [Matrix.det_apply, Matrix.det_apply]
  push_cast
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]
  push_cast
  simp

private lemma int_map_rat_adjugate {k : ℕ} (A : Matrix (Fin k) (Fin k) ℤ) :
    A.adjugate.map ((↑) : ℤ → ℚ) = (A.map ((↑) : ℤ → ℚ)).adjugate := by
  ext i j
  rw [Matrix.map_apply, Matrix.adjugate_apply, Matrix.adjugate_apply, ← int_map_rat_det]
  congr 1
  ext x y
  by_cases hxj : x = j
  · subst hxj
    simp only [Matrix.map_apply, Matrix.updateRow_self]
    rcases eq_or_ne y i with rfl | hyi
    · simp
    · simp [Pi.single_eq_of_ne hyi]
  · simp [Matrix.updateRow_ne hxj]

private lemma int_factor_cramer {R N : ℕ} (M : Matrix (Fin R) (Fin N) ℤ) :
    let k := (M.map ((↑) : ℤ → ℚ)).rank
    ∃ (rowIdx : Fin k ↪ Fin R) (colIdx : Fin k ↪ Fin N),
      let S : Matrix (Fin k) (Fin k) ℤ := M.submatrix rowIdx colIdx
      S.det ≠ 0 ∧
        S.det • M = (M.submatrix id colIdx) * (S.adjugate * (M.submatrix rowIdx id)) := by
  intro k
  let M_Q : Matrix (Fin R) (Fin N) ℚ := M.map ((↑) : ℤ → ℚ)
  have hrank : k ≤ M_Q.rank := le_rfl
  obtain ⟨rowIdx, colIdx, hdet_nz⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp hrank
  obtain ⟨L, R_mat, hLR⟩ := M_Q.exists_eq_mul_fin_rank
  let S : Matrix (Fin k) (Fin k) ℤ := M.submatrix rowIdx colIdx
  have hS_map : S.map ((↑) : ℤ → ℚ) = M_Q.submatrix rowIdx colIdx := by
    ext i j; rfl
  have hS_det : S.det ≠ 0 := by
    intro h0
    apply hdet_nz
    rw [← hS_map, int_map_rat_det, h0, Int.cast_zero]
  let L₁ : Matrix (Fin k) (Fin k) ℚ := L.submatrix rowIdx id
  let R₁ : Matrix (Fin k) (Fin k) ℚ := R_mat.submatrix id colIdx
  have hS_LR : M_Q.submatrix rowIdx colIdx = L₁ * R₁ := by
    ext i j; simp [M_Q, hLR, L₁, R₁, Matrix.mul_apply]; rfl
  have hL1_det : L₁.det ≠ 0 := by
    intro h0
    apply hdet_nz
    rw [hS_LR, Matrix.det_mul, h0, zero_mul]
  have hL1_unit : IsUnit L₁ :=
    (Matrix.isUnit_iff_isUnit_det L₁).mpr (isUnit_iff_ne_zero.mpr hL1_det)
  have hA_eq : M_Q.submatrix id colIdx = L * R₁ := by
    ext i j; simp [M_Q, hLR, R₁, Matrix.mul_apply]
  have hB_eq : M_Q.submatrix rowIdx id = L₁ * R_mat := by
    ext i j; simp [M_Q, hLR, L₁, Matrix.mul_apply]; rfl
  let SQ := S.map ((↑) : ℤ → ℚ)
  have hSQ_det : SQ.det = (S.det : ℚ) := int_map_rat_det S
  have hmul_cancel : L₁ * (R₁ * SQ.adjugate * L₁) =
      L₁ * ((S.det : ℚ) • (1 : Matrix (Fin k) (Fin k) ℚ)) := by
    calc L₁ * (R₁ * SQ.adjugate * L₁)
        = (L₁ * R₁) * SQ.adjugate * L₁ := by simp only [Matrix.mul_assoc]
      _ = SQ * SQ.adjugate * L₁ := by rw [← hS_LR, ← hS_map]
      _ = (SQ.det • (1 : Matrix (Fin k) (Fin k) ℚ)) * L₁ := by rw [Matrix.mul_adjugate]
      _ = ((S.det : ℚ) • (1 : Matrix (Fin k) (Fin k) ℚ)) * L₁ := by rw [hSQ_det]
      _ = L₁ * ((S.det : ℚ) • (1 : Matrix (Fin k) (Fin k) ℚ)) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  have hmid : R₁ * SQ.adjugate * L₁ = (S.det : ℚ) • (1 : Matrix (Fin k) (Fin k) ℚ) :=
    hL1_unit.mul_left_cancel hmul_cancel
  have hQ_eq : (S.det : ℚ) • M_Q =
      (M.submatrix id colIdx).map ((↑) : ℤ → ℚ) *
        ((S.adjugate * M.submatrix rowIdx id).map ((↑) : ℤ → ℚ)) := by
    have hmapA : (M.submatrix id colIdx).map ((↑) : ℤ → ℚ) = M_Q.submatrix id colIdx := by
      ext i j; rfl
    have hmapB : (M.submatrix rowIdx id).map ((↑) : ℤ → ℚ) = M_Q.submatrix rowIdx id := by
      ext i j; rfl
    have hmap_mul : (S.adjugate * M.submatrix rowIdx id).map ((↑) : ℤ → ℚ) =
        S.adjugate.map ((↑) : ℤ → ℚ) * (M.submatrix rowIdx id).map ((↑) : ℤ → ℚ) := by
      change (S.adjugate * M.submatrix rowIdx id).map (Int.castRingHom ℚ) =
        S.adjugate.map (Int.castRingHom ℚ) * (M.submatrix rowIdx id).map (Int.castRingHom ℚ)
      exact Matrix.map_mul
    rw [hmapA, hmap_mul, int_map_rat_adjugate, hmapB, hA_eq, hB_eq]
    calc (S.det : ℚ) • M_Q
        = (S.det : ℚ) • (L * R_mat) := congrArg ((S.det : ℚ) • ·) hLR
      _ = L * ((S.det : ℚ) • (1 : Matrix (Fin k) (Fin k) ℚ) * R_mat) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul]
      _ = L * ((R₁ * SQ.adjugate * L₁) * R_mat) := by rw [hmid]
      _ = (L * R₁) * (SQ.adjugate * (L₁ * R_mat)) := by simp only [Matrix.mul_assoc]
  refine ⟨rowIdx, colIdx, hS_det, ?_⟩
  ext i j
  apply Int.cast_injective (α := ℚ)
  have hij := congrArg (fun X : Matrix (Fin R) (Fin N) ℚ ↦ X i j) hQ_eq
  simpa [M_Q, Matrix.mul_apply] using hij

/-- Bound-free soundness direction: any integer factorization `(Δ : ℤ) • M = D * E` with `1 ≤ Δ`
implies `(M.map Int.cast).rank ≤ r₀`. -/
theorem rank_le_of_int_factor {R N : ℕ} (M : Matrix (Fin R) (Fin N) ℤ) (r₀ : ℕ)
    {Δ : ℕ} {D : Matrix (Fin R) (Fin r₀) ℤ} {E : Matrix (Fin r₀) (Fin N) ℤ}
    (hΔ : 1 ≤ Δ) (hDE : (Δ : ℤ) • M = D * E) :
    (M.map ((↑) : ℤ → ℝ)).rank ≤ r₀ := by
  have hR : (Δ : ℝ) • M.map ((↑) : ℤ → ℝ) = D.map ((↑) : ℤ → ℝ) * E.map ((↑) : ℤ → ℝ) := by
    ext i j
    have hij := congrArg (fun X : Matrix (Fin R) (Fin N) ℤ ↦ (X i j : ℝ)) hDE
    simpa [Matrix.mul_apply] using hij
  have hΔ_ne : (Δ : ℝ) ≠ 0 := by exact_mod_cast (by omega : Δ ≠ 0)
  have hmul : M.map ((↑) : ℤ → ℝ) =
      ((Δ : ℝ)⁻¹ • D.map ((↑) : ℤ → ℝ)) * E.map ((↑) : ℤ → ℝ) := by
    rw [Matrix.smul_mul, ← hR, smul_smul, inv_mul_cancel₀ hΔ_ne, one_smul]
  exact (Matrix.rank_le_iff_exists_eq_mul (M.map ((↑) : ℤ → ℝ)) r₀).mpr ⟨_, _, hmul⟩

/-- Characterization of `(M.map Int.cast).rank ≤ r₀` via an integer factorization
`(Δ : ℤ) • M = D * E` with `1 ≤ Δ` and explicit coefficient bounds. -/
theorem rank_le_iff_exists_int_factor {R N : ℕ} (M : Matrix (Fin R) (Fin N) ℤ) (r₀ : ℕ)
    {Bnd : ℕ} (hBnd : 1 ≤ Bnd) (hM : ∀ i j, (M i j).natAbs ≤ Bnd) :
    (M.map ((↑) : ℤ → ℝ)).rank ≤ r₀ ↔
      ∃ (Δ : ℕ) (D : Matrix (Fin R) (Fin r₀) ℤ) (E : Matrix (Fin r₀) (Fin N) ℤ),
        1 ≤ Δ ∧ (Δ : ℤ) • M = D * E ∧
        Δ ≤ Nat.factorial R * Bnd ^ R ∧
        (∀ i c, (D i c).natAbs ≤ Bnd) ∧
        (∀ c j, (E c j).natAbs ≤ R * Nat.factorial R * Bnd ^ (R + 1)) := by
  constructor
  · intro hrank
    let M_Q : Matrix (Fin R) (Fin N) ℚ := M.map ((↑) : ℤ → ℚ)
    have hM_QR : M.map ((↑) : ℤ → ℝ) = M_Q.map (Rat.castHom ℝ) := by ext i j; simp [M_Q]
    have hrank_eq : M_Q.rank = (M.map ((↑) : ℤ → ℝ)).rank := by
      rw [hM_QR, Matrix.rank_map]
    set k := M_Q.rank
    have hk_le : k ≤ r₀ := hrank_eq ▸ hrank
    rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
    · have hM0 : M = 0 := by
        ext i j
        by_contra hne
        have h1 : 1 ≤ (M.map ((↑) : ℤ → ℝ)).rank := by
          rw [Matrix.le_rank_iff_exists_det_submatrix_ne_zero]
          refine ⟨⟨fun _ ↦ i, fun a b _ ↦ Subsingleton.elim a b⟩,
            ⟨fun _ ↦ j, fun a b _ ↦ Subsingleton.elim a b⟩, ?_⟩
          simp only [Matrix.submatrix_apply, Matrix.map_apply, Matrix.det_fin_one]
          exact_mod_cast hne
        omega
      refine ⟨1, 0, 0, le_rfl, by simp [hM0], ?_, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
      have hfac : 1 ≤ Nat.factorial R := Nat.factorial_pos R
      have hpow : 1 ≤ Bnd ^ R := one_le_pow₀ hBnd
      nlinarith
    · obtain ⟨rowIdx, colIdx, hS_det, hfactor⟩ := int_factor_cramer M
      have hk_le_R : k ≤ R := by
        simpa [Fintype.card_fin] using Fintype.card_le_of_embedding rowIdx
      let S : Matrix (Fin k) (Fin k) ℤ := M.submatrix rowIdx colIdx
      let A_cols : Matrix (Fin R) (Fin k) ℤ := M.submatrix id colIdx
      let E₀ : Matrix (Fin k) (Fin N) ℤ := S.adjugate * (M.submatrix rowIdx id)
      let Δ : ℕ := S.det.natAbs
      have hΔ_pos : 1 ≤ Δ := Int.natAbs_pos.mpr hS_det
      let D₀ : Matrix (Fin R) (Fin k) ℤ := if 0 ≤ S.det then A_cols else -A_cols
      have hDE₀ : (Δ : ℤ) • M = D₀ * E₀ := by
        by_cases hnonneg : 0 ≤ S.det
        · have hΔ_eq : (Δ : ℤ) = S.det := Int.natAbs_of_nonneg hnonneg
          simpa [D₀, hnonneg, hΔ_eq] using hfactor
        · have hneg : S.det ≤ 0 := le_of_not_ge hnonneg
          have hΔ_eq : (Δ : ℤ) = -S.det := Int.ofNat_natAbs_of_nonpos hneg
          simp only [D₀, hnonneg, ↓reduceIte, hΔ_eq, neg_smul, Matrix.neg_mul]
          exact congrArg Neg.neg hfactor
      let D : Matrix (Fin R) (Fin r₀) ℤ :=
        Matrix.of fun i c ↦ if hc : c.1 < k then D₀ i ⟨c.1, hc⟩ else 0
      let E : Matrix (Fin r₀) (Fin N) ℤ :=
        Matrix.of fun c j ↦ if hc : c.1 < k then E₀ ⟨c.1, hc⟩ j else 0
      have hDE : (Δ : ℤ) • M = D * E := by
        rw [hDE₀]
        ext i j
        simp only [Matrix.mul_apply, D, E, Matrix.of_apply]
        have hsum : (∑ c : Fin r₀,
              (if hc : c.1 < k then D₀ i ⟨c.1, hc⟩ else 0) *
                (if hc : c.1 < k then E₀ ⟨c.1, hc⟩ j else 0)) =
            ∑ c : Fin k, D₀ i c * E₀ c j := by
          rw [← Finset.sum_subset (s₁ := (Finset.univ.filter fun c : Fin r₀ ↦ c.1 < k))
            (Finset.subset_univ _)]
          · refine Finset.sum_bij (fun c hc ↦ ⟨c.1, (Finset.mem_filter.mp hc).2⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
              (fun c _ ↦ ⟨⟨c.1, c.2.trans_le hk_le⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.2⟩, rfl⟩)
              (fun c hc ↦ by
                have hc' : c.1 < k := (Finset.mem_filter.mp hc).2
                simp [hc'])
          · intro c _ hc
            have hnot : ¬ c.1 < k := fun h ↦ hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            simp [hnot]
        exact hsum.symm
      have hS_bd : ∀ a b, (S a b).natAbs ≤ Bnd := fun a b ↦ hM (rowIdx a) (colIdx b)
      have hΔ_bd : Δ ≤ Nat.factorial R * Bnd ^ R := by
        refine (int_det_natAbs_le S hS_bd).trans ?_
        exact Nat.mul_le_mul (Nat.factorial_le hk_le_R) (Nat.pow_le_pow_right hBnd hk_le_R)
      have hD_bd : ∀ i c, (D i c).natAbs ≤ Bnd := fun i c ↦ by
        simp only [D, Matrix.of_apply]
        split_ifs with hc
        · dsimp [D₀]
          split_ifs
          · exact hM i (colIdx ⟨c.1, hc⟩)
          · simpa [A_cols] using hM i (colIdx ⟨c.1, hc⟩)
        · simp
      have hadj_bd : ∀ p q : Fin k, (S.adjugate p q).natAbs ≤ Nat.factorial k * Bnd ^ k := by
        intro p q
        rw [Matrix.adjugate_apply]
        refine int_det_natAbs_le _ fun x y ↦ ?_
        by_cases hxq : x = q
        · subst hxq
          simp only [Matrix.updateRow_self]
          rcases eq_or_ne y p with rfl | hyp
          · simpa using hBnd
          · simp [Pi.single_eq_of_ne hyp]
        · rw [Matrix.updateRow_ne hxq]
          exact hS_bd x y
      have hE_bd : ∀ c j, (E c j).natAbs ≤ R * Nat.factorial R * Bnd ^ (R + 1) := fun c j ↦ by
        simp only [E, Matrix.of_apply]
        split_ifs with hc
        · dsimp [E₀]
          rw [Matrix.mul_apply]
          calc (∑ a : Fin k, S.adjugate ⟨c.1, hc⟩ a * M (rowIdx a) j).natAbs
              ≤ ∑ a : Fin k, (S.adjugate ⟨c.1, hc⟩ a * M (rowIdx a) j).natAbs := by
                simpa using Int.natAbs_sum_le (Finset.univ : Finset (Fin k))
                  (fun a ↦ S.adjugate ⟨c.1, hc⟩ a * M (rowIdx a) j)
            _ = ∑ a : Fin k, (S.adjugate ⟨c.1, hc⟩ a).natAbs * (M (rowIdx a) j).natAbs := by
                refine Finset.sum_congr rfl fun a _ ↦ Int.natAbs_mul _ _
            _ ≤ ∑ _a : Fin k, (Nat.factorial k * Bnd ^ k) * Bnd := by
                refine Finset.sum_le_sum fun a _ ↦ ?_
                exact Nat.mul_le_mul (hadj_bd ⟨c.1, hc⟩ a) (hM (rowIdx a) j)
            _ = k * Nat.factorial k * Bnd ^ (k + 1) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, pow_succ]
                ring
            _ ≤ R * Nat.factorial R * Bnd ^ (R + 1) := by
                exact Nat.mul_le_mul
                  (Nat.mul_le_mul hk_le_R (Nat.factorial_le hk_le_R))
                  (Nat.pow_le_pow_right hBnd (by omega))
        · simp
      exact ⟨Δ, D, E, hΔ_pos, hDE, hΔ_bd, hD_bd, hE_bd⟩
  · rintro ⟨Δ, D, E, hΔ, hDE, _, _, _⟩
    exact rank_le_of_int_factor M r₀ hΔ hDE

end RankFactor

/-! ### Section 3: Certificate Equivalence for `exactTaskFrontierLanguage` -/

section CertEquiv

private lemma intToNat_lt_two_pow_of_lt {z : ℤ} {Bnd : ℕ} (_hBnd : 1 ≤ Bnd)
    (hz : z.natAbs ≤ Bnd) : intToNat z ≤ 2 * Bnd := by
  rw [intToNat_def]
  split_ifs <;> omega

private lemma len_encodeBinaryNat_le_encodeBinaryNatList {d : ℕ} :
    ∀ {ds : List ℕ}, d ∈ ds → (encodeBinaryNat d).length ≤ (encodeBinaryNatList ds).length
  | [], h => by cases h
  | a :: as, h => by
    rw [encodeBinaryNatList_cons]
    rcases List.mem_cons.mp h with rfl | has
    · have hfm : ∀ bs : List Bool, bs.length ≤ (bs.flatMap fun b ↦ [true, b]).length := by
        intro bs
        induction bs with
        | nil => simp
        | cons _ _ ihb => simp only [List.flatMap_cons, List.length_cons, List.length_append]; omega
      have h1 := hfm (encodeBinaryNat d)
      simp only [List.length_append]; omega
    · have := len_encodeBinaryNat_le_encodeBinaryNatList has
      simp only [List.length_append]; omega

private lemma entries_natAbs_le_two_pow (I : LinearTaskFrontierInstance) :
    ∀ idx, (I.entries.getD idx 0).natAbs ≤ 2 ^ (encodeBinaryTaskFrontier I).length := by
  intro idx
  by_cases hidx : idx < I.entries.length
  · have hmem : I.entries[idx]'hidx ∈ I.entries := List.getElem_mem hidx
    have hget : I.entries.getD idx 0 = I.entries[idx]'hidx := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
    rw [hget]
    let d := intToNat (I.entries[idx]'hidx)
    have hd_mem : d ∈ I.toNatList := by
      rw [LinearTaskFrontierInstance.toNatList_def]
      exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨_, hmem, rfl⟩))
    have hlen_d : (encodeBinaryNat d).length ≤ (encodeBinaryTaskFrontier I).length := by
      rw [encodeBinaryTaskFrontier_def]
      exact len_encodeBinaryNat_le_encodeBinaryNatList hd_mem
    have hlt : d < 2 ^ (encodeBinaryNat d).length := by
      simpa [natOfBits_encodeBinaryNat] using natOfBits_lt_two_pow (encodeBinaryNat d)
    have hpow : 2 ^ (encodeBinaryNat d).length ≤ 2 ^ (encodeBinaryTaskFrontier I).length :=
      Nat.pow_le_pow_right (by decide) hlen_d
    exact ((natAbs_le_intToNat _).trans hlt.le).trans hpow
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt hidx)]
    simp

/-- Complete certificate equivalence for `exactTaskFrontierLanguage`: when `I.IsWellFormed`, either
`I.ambientDim = 0 ∨ I.rowDims.sum = 0` (so `exactFrontier = 0 ≤ B`), or `1 ≤ n ∧ 1 ≤ rowSum` and
there exist an advice map `Fin m → Fin (min K m)` and polynomial-bounded integer rank factors
`Δ_c, D_c, E_c` for `B_eff = min B (min n rowSum)` across all cells `c < min K m`. -/
theorem exactTaskFrontier_mem_iff_cert (I : LinearTaskFrontierInstance) :
    I ∈ exactTaskFrontierLanguage ↔
      I.IsWellFormed ∧
        (I.ambientDim = 0 ∨ I.rowDims.sum = 0 ∨
          (1 ≤ I.ambientDim ∧ 1 ≤ I.rowDims.sum ∧
            let L := (encodeBinaryTaskFrontier I).length
            let K_eff := min I.adviceBudget I.rowDims.length
            let B_eff := min I.stateBound (min I.ambientDim I.rowDims.sum)
            ∃ (assign : Fin I.rowDims.length → Fin K_eff)
              (Δ : Fin K_eff → ℕ)
              (D : Fin K_eff → Matrix (Fin I.rowDims.sum) (Fin B_eff) ℤ)
              (E : Fin K_eff → Matrix (Fin B_eff) (Fin I.ambientDim) ℤ),
              (∀ c, 1 ≤ Δ c ∧ Δ c < 2 ^ (3 * L ^ 2 + 4)) ∧
              (∀ c i k, intToNat (D c i k) < 2 ^ (3 * L ^ 2 + 4)) ∧
              (∀ c k j, intToNat (E c k j) < 2 ^ (3 * L ^ 2 + 4)) ∧
              (∀ c, (Δ c : ℤ) • cellMaskedIntMat I assign c = D c * E c))) := by
  rw [mem_exactTaskFrontierLanguage_iff]
  constructor
  · rintro ⟨hW, hfront⟩
    refine ⟨hW, ?_⟩
    rw [LinearTaskFrontierInstance.isWellFormed_iff] at hW
    by_cases hn0 : I.ambientDim = 0
    · exact Or.inl hn0
    by_cases hr0 : I.rowDims.sum = 0
    · exact Or.inr (Or.inl hr0)
    refine Or.inr (Or.inr ⟨Nat.pos_of_ne_zero hn0, Nat.pos_of_ne_zero hr0, ?_⟩)
    intro L K_eff B_eff
    have hn_pos : 1 ≤ I.ambientDim := Nat.pos_of_ne_zero hn0
    have hr_pos : 1 ≤ I.rowDims.sum := Nat.pos_of_ne_zero hr0
    have hKeff_pos : 1 ≤ K_eff := le_min hW.2.1 hW.1
    have hK_le : K_eff ≤ I.adviceBudget := min_le_left _ _
    obtain ⟨P, hP_card, hP_rank⟩ :=
      (exactFrontier_le_iff_finpartition I.toLinearMaps hW.2.1).mp hfront
    have hP_card_le_m : P.parts.card ≤ I.rowDims.length := by
      calc P.parts.card ≤ (Finset.univ : Finset (Fin I.rowDims.length)).card := by
            have := Finpartition.card_parts_le_card P
            simpa using this
        _ = I.rowDims.length := Fintype.card_fin _
    have hP_Keff : P.parts.card ≤ K_eff := le_min hP_card hP_card_le_m
    obtain ⟨assign, _, hfib⟩ := exists_advice_of_finpartition P hP_Keff
    have hL_pos : 1 ≤ L := by
      have hlen : 4 ≤ I.toNatList.length := by
        simp [LinearTaskFrontierInstance.toNatList_def]
      have hlen2 := length_le_length_encodeBinaryNatList I.toNatList
      rw [← encodeBinaryTaskFrontier_def] at hlen2
      change I.toNatList.length ≤ L at hlen2
      omega
    have hrow_le_L : I.rowDims.sum ≤ L := by
      have h1 : I.rowDims.sum ≤ I.entries.length := by
        rw [hW.2.2]; exact Nat.le_mul_of_pos_right _ hn_pos
      have h2 : I.entries.length ≤ I.toNatList.length := by
        simp [LinearTaskFrontierInstance.toNatList_def]; omega
      have h3 := length_le_length_encodeBinaryNatList I.toNatList
      rw [← encodeBinaryTaskFrontier_def] at h3
      change I.toNatList.length ≤ L at h3
      omega
    have hcert_c : ∀ c : Fin K_eff, ∃ (Δc : ℕ)
        (Dc : Matrix (Fin I.rowDims.sum) (Fin B_eff) ℤ)
        (Ec : Matrix (Fin B_eff) (Fin I.ambientDim) ℤ),
        1 ≤ Δc ∧ Δc < 2 ^ (3 * L ^ 2 + 4) ∧
        (∀ i k, intToNat (Dc i k) < 2 ^ (3 * L ^ 2 + 4)) ∧
        (∀ k j, intToNat (Ec k j) < 2 ^ (3 * L ^ 2 + 4)) ∧
        (Δc : ℤ) • cellMaskedIntMat I assign c = Dc * Ec := by
      intro c
      let Cc : Finset (Fin I.rowDims.length) := Finset.univ.filter fun u ↦ assign u = c
      have hrank_le_B : stackedRank I.toLinearMaps Cc ≤ I.stateBound := by
        by_cases hne : Cc.Nonempty
        · exact hP_rank Cc (hfib c hne)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, stackedRank_empty]
          exact Nat.zero_le _
      have hrank_le_n : stackedRank I.toLinearMaps Cc ≤ I.ambientDim := by
        rw [stackedRank_def, taskRank_def]
        calc Module.finrank ℝ (LinearMap.range (stackedOp I.toLinearMaps Cc))
            ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin I.ambientDim)) :=
              LinearMap.finrank_range_le _
          _ = I.ambientDim := finrank_euclideanSpace_fin
      have hrank_le_Beff : ((cellMaskedIntMat I assign c).map ((↑) : ℤ → ℝ)).rank ≤ B_eff := by
        rw [← stackedRank_eq_rank_cellMaskedIntMat I assign c]
        refine le_min hrank_le_B (le_min hrank_le_n ?_)
        rw [stackedRank_eq_rank_cellMaskedIntMat I assign c]
        exact (Matrix.rank_le_card_height _).trans_eq (Fintype.card_fin _)
      have hBnd : ∀ r j, (cellMaskedIntMat I assign c r j).natAbs ≤ 2 ^ L := by
        intro r j
        rw [cellMaskedIntMat_apply]
        split_ifs
        · exact entries_natAbs_le_two_pow I _
        · simp
        · simp
      obtain ⟨Δc, Dc, Ec, hpos, hfac, hΔb, hDb, hEb⟩ :=
        (rank_le_iff_exists_int_factor (cellMaskedIntMat I assign c) B_eff
          (Nat.one_le_two_pow) hBnd).mp hrank_le_Beff
      have hR_le_pow : I.rowDims.sum ≤ 2 ^ L :=
        hrow_le_L.trans (Nat.lt_two_pow_self.le)
      have hfac_bd : Nat.factorial I.rowDims.sum ≤ 2 ^ (L ^ 2) := by
        calc Nat.factorial I.rowDims.sum
            ≤ I.rowDims.sum ^ I.rowDims.sum := nat_factorial_le_pow _
          _ ≤ L ^ I.rowDims.sum := Nat.pow_le_pow_left hrow_le_L _
          _ ≤ L ^ L := Nat.pow_le_pow_right hL_pos hrow_le_L
          _ ≤ (2 ^ L) ^ L := Nat.pow_le_pow_left Nat.lt_two_pow_self.le L
          _ = 2 ^ (L ^ 2) := by rw [← pow_mul, sq]
      have hpow_bd : (2 ^ L) ^ (I.rowDims.sum + 1) ≤ 2 ^ (L * (L + 1)) := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left L (by omega))
      have hpow_R : (2 ^ L) ^ I.rowDims.sum ≤ 2 ^ (L ^ 2) := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by rw [sq]; exact Nat.mul_le_mul_left L hrow_le_L)
      have hLL2 : L ≤ L ^ 2 := by rw [sq]; exact Nat.le_mul_self L
      have hΔ_lt : Δc < 2 ^ (3 * L ^ 2 + 4) := by
        have h1 : Δc ≤ 2 ^ (L ^ 2) * 2 ^ (L ^ 2) :=
          hΔb.trans (Nat.mul_le_mul hfac_bd hpow_R)
        rw [← pow_add] at h1
        have h2 : L ^ 2 + L ^ 2 < 3 * L ^ 2 + 4 := by nlinarith
        exact h1.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) h2)
      have hD_lt : ∀ i k, intToNat (Dc i k) < 2 ^ (3 * L ^ 2 + 4) := fun i k ↦ by
        have h1 := intToNat_lt_two_pow_of_lt (Nat.one_le_two_pow (n := L)) (hDb i k)
        have h2 : 2 * 2 ^ L = 2 ^ (L + 1) := by rw [pow_succ']
        rw [h2] at h1
        have h3 : L + 1 < 3 * L ^ 2 + 4 := by nlinarith
        exact h1.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) h3)
      have hE_lt : ∀ k j, intToNat (Ec k j) < 2 ^ (3 * L ^ 2 + 4) := fun k j ↦ by
        have hB1 : 1 ≤ I.rowDims.sum * Nat.factorial I.rowDims.sum *
            (2 ^ L) ^ (I.rowDims.sum + 1) :=
          Nat.mul_pos (Nat.mul_pos hr_pos (Nat.factorial_pos _))
            (one_le_pow₀ (Nat.one_le_two_pow (n := L)))
        have h1 := intToNat_lt_two_pow_of_lt hB1 (hEb k j)
        have h2 : I.rowDims.sum * Nat.factorial I.rowDims.sum * (2 ^ L) ^ (I.rowDims.sum + 1) ≤
            2 ^ L * 2 ^ (L ^ 2) * 2 ^ (L * (L + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul hR_le_pow hfac_bd) hpow_bd
        have h3 : 2 * (2 ^ L * 2 ^ (L ^ 2) * 2 ^ (L * (L + 1))) ≤ 2 ^ (3 * L ^ 2 + 3) := by
          rw [← pow_add, ← pow_add, ← pow_succ']
          apply Nat.pow_le_pow_right (by decide)
          nlinarith
        have h4 : 2 ^ (3 * L ^ 2 + 3) < 2 ^ (3 * L ^ 2 + 4) :=
          Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
        exact ((h1.trans (Nat.mul_le_mul_left 2 h2)).trans h3).trans_lt h4
      exact ⟨Δc, Dc, Ec, hpos, hΔ_lt, hD_lt, hE_lt, hfac⟩
    refine ⟨assign, fun c ↦ (hcert_c c).choose,
      fun c ↦ (hcert_c c).choose_spec.choose,
      fun c ↦ (hcert_c c).choose_spec.choose_spec.choose,
      fun c ↦ ⟨(hcert_c c).choose_spec.choose_spec.choose_spec.1,
        (hcert_c c).choose_spec.choose_spec.choose_spec.2.1⟩,
      fun c ↦ (hcert_c c).choose_spec.choose_spec.choose_spec.2.2.1,
      fun c ↦ (hcert_c c).choose_spec.choose_spec.choose_spec.2.2.2.1,
      fun c ↦ (hcert_c c).choose_spec.choose_spec.choose_spec.2.2.2.2⟩
  · rintro ⟨hW, hcase⟩
    refine ⟨hW, ?_⟩
    rw [LinearTaskFrontierInstance.isWellFormed_iff] at hW
    rcases hcase with hn0 | hr0 | ⟨hn_pos, hr_pos, assign, Δ, D, E, hΔ, _, _, hfac⟩
    · have hfront0 : exactFrontier I.toLinearMaps I.adviceBudget = 0 := by
        refine Nat.eq_zero_of_le_zero
          ((exactFrontier_le_iff_finpartition I.toLinearMaps hW.2.1).mpr ?_)
        let P0 : Finpartition (Finset.univ : Finset (Fin I.rowDims.length)) :=
          Finpartition.indiscrete (by
            rw [Finset.bot_eq_empty, ← Finset.nonempty_iff_ne_empty]
            exact ⟨⟨0, hW.1⟩, Finset.mem_univ _⟩)
        refine ⟨P0, by simp [P0, hW.2.1], fun C _ ↦ ?_⟩
        rw [stackedRank_def, taskRank_def]
        have hle := LinearMap.finrank_range_le (stackedOp I.toLinearMaps C)
        rw [finrank_euclideanSpace_fin] at hle
        omega
      omega
    · have hfront0 : exactFrontier I.toLinearMaps I.adviceBudget = 0 := by
        refine Nat.eq_zero_of_le_zero
          ((exactFrontier_le_iff_finpartition I.toLinearMaps hW.2.1).mpr ?_)
        let P0 : Finpartition (Finset.univ : Finset (Fin I.rowDims.length)) :=
          Finpartition.indiscrete (by
            rw [Finset.bot_eq_empty, ← Finset.nonempty_iff_ne_empty]
            exact ⟨⟨0, hW.1⟩, Finset.mem_univ _⟩)
        refine ⟨P0, by simp [P0, hW.2.1], fun C _ ↦ ?_⟩
        rw [stackedRank_def, taskRank_def]
        have hsub : Subsingleton (StackedCodomain I.rowDimAt C) := by
          refine ⟨fun a b ↦ ?_⟩
          ext u i
          have hlt := I.rowOffset_add_lt u.1 i
          omega
        exact Nat.le_zero.mpr (Submodule.finrank_eq_zero.mpr (Subsingleton.elim _ _))
      omega
    · let K_eff := min I.adviceBudget I.rowDims.length
      let B_eff := min I.stateBound (min I.ambientDim I.rowDims.sum)
      have hKeff_pos : 1 ≤ K_eff := le_min hW.2.1 hW.1
      have hK_le : K_eff ≤ I.adviceBudget := min_le_left _ _
      let assign' : Fin I.rowDims.length → Fin I.adviceBudget :=
        fun u ↦ Fin.castLE hK_le (assign u)
      let P := partitionOfAdvice assign'
      refine (exactFrontier_le_iff_finpartition I.toLinearMaps hW.2.1).mpr
        ⟨P, card_partitionOfAdvice_le assign', fun C hC ↦ ?_⟩
      obtain ⟨_, j, hj⟩ := (mem_parts_partitionOfAdvice_iff assign' C).mp hC
      have hj_lt : j.1 < K_eff := by
        have hne : C.Nonempty := Finset.nonempty_iff_ne_empty.mpr (P.ne_bot hC)
        obtain ⟨u, hu⟩ := hne
        rw [hj, Finset.mem_filter] at hu
        have heq : j.1 = (assign u).1 := by
          have := congrArg Fin.val hu.2.symm
          simpa [assign'] using this
        rw [heq]
        exact (assign u).2
      let c : Fin K_eff := ⟨j.1, hj_lt⟩
      have hC_eq : C = Finset.univ.filter (fun u ↦ assign u = c) := by
        rw [hj]
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, assign',
          Fin.val_castLE, c]
      rw [hC_eq, stackedRank_eq_rank_cellMaskedIntMat I assign c]
      have hrank_Beff : ((cellMaskedIntMat I assign c).map ((↑) : ℤ → ℝ)).rank ≤ B_eff :=
        rank_le_of_int_factor (cellMaskedIntMat I assign c) B_eff (hΔ c).1 (hfac c)
      exact hrank_Beff.trans (min_le_left _ _)

end CertEquiv

end Papers.arxiv_2609_21523
