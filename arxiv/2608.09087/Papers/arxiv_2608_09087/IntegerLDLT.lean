module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sriram Nagaraj, "Joint Lyapunov
   Certificates for K-Agent Generative AI Governance: Stochastic Stability, Emergent Ensemble
   Risk, and Zero-Knowledge Governance Attestation", arXiv:2608.09087v1,
   https://arxiv.org/abs/2608.09087. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_09087.CholeskyR1CS

/-!
# Integer Square-Root-Free `LDLᵀ` Factorization and Binary Bit-Decomposition Helpers

This module provides the square-root-free integer Schur-complement `LDLᵀ` factorization theorem and
binary bit-decomposition primitives used to build and witness `choleskyRangeR1CS`:

1. **Integer `LDLᵀ` existence and bounds**: `exists_int_ldlt_bound_of_posDef` proves by induction on
   `K` via Schur complements over `ℤ` that every symmetric `K × K` integer matrix whose real cast
   is positive definite admits `q > 0`, lower-triangular `L` with `L i i > 0`, and `d i > 0`
   satisfying `L * diagonal d * Lᵀ = q • M`, with all entries explicitly bounded by
   `ldltIterBound K B₀`, alongside the converse `posDef_int_of_ldlt`.
2. **Binary bit decomposition**: `bitSumNat` and `bitOfNat` with exact algebraic reconstruction
   lemmas (`bitSumNat_cast_eq`, `bitOfNat_spec`) over arbitrary fields.
3. **Uniform and existential `LDLᵀ` witnesses for spectral certificates**:
   `choleskyRangeUniformBitWidth`, `exists_uniform_ldlt_witness_of_lt_gammaCert`, and
   `exists_ldlt_witness_of_lt_gammaCert`.
-/

public section

namespace Papers.arxiv_2608_09087

open scoped BigOperators Matrix

/-! ### Section 1: Integer Square-Root-Free `LDLᵀ` Factorization and Entry Bound -/

/-- Explicit upper bound on `q`, `d`, and `|L i j|` produced by Schur-complement integer `LDLᵀ`
elimination on a `K × K` integer matrix with entries bounded by `B₀`. -/
@[nolint defsWithUnderscore]
def ldltIterBound : ℕ → ℕ → ℕ
  | 0, M => max M 1
  | K + 1, M => max M 1 * ldltIterBound K (2 * M ^ 2)

/-- `ldltIterBound K M ≥ 1` for all `K, M`. -/
theorem one_le_ldltIterBound (K M : ℕ) : 1 ≤ ldltIterBound K M := by
  induction K generalizing M with
  | zero => exact le_max_right M 1
  | succ K ih =>
    exact Nat.succ_le_of_lt (Nat.mul_pos (lt_of_lt_of_le Nat.zero_lt_one (le_max_right M 1))
      (lt_of_lt_of_le Nat.zero_lt_one (ih (2 * M ^ 2))))

/-- `M ≤ ldltIterBound K M` for all `K, M`. -/
theorem le_ldltIterBound (K M : ℕ) : M ≤ ldltIterBound K M := by
  induction K generalizing M with
  | zero => exact le_max_left M 1
  | succ K _ =>
    exact (le_max_left M 1).trans
      (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le Nat.zero_lt_one (one_le_ldltIterBound K _)))

/-- `ldltIterBound` is monotone in its matrix-bound argument. -/
theorem ldltIterBound_mono (K : ℕ) {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) :
    ldltIterBound K M₁ ≤ ldltIterBound K M₂ := by
  induction K generalizing M₁ M₂ with
  | zero => exact max_le_max h le_rfl
  | succ K ih =>
    refine Nat.mul_le_mul (max_le_max h le_rfl) (ih ?_)
    exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h 2)

/-- Integer `LDLᵀ` existence with explicit entry bound: every symmetric `K × K` integer matrix `M`
whose real cast is positive definite satisfies `L * diagonal d * Lᵀ = (q : ℤ) • M` with `0 < q`,
lower-triangular `L`, `0 < L i i`, `0 < d i`, and all magnitudes bounded by `ldltIterBound K B₀`. -/
theorem exists_int_ldlt_bound_of_posDef :
    ∀ (K : ℕ) (M : Matrix (Fin K) (Fin K) ℤ) (B₀ : ℕ),
      Mᵀ = M → (M.map (Int.cast : ℤ → ℝ)).PosDef → (∀ i j, |M i j| ≤ (B₀ : ℤ)) →
      ∃ (q : ℕ) (L : Matrix (Fin K) (Fin K) ℤ) (d : Fin K → ℤ),
        0 < q ∧ L.IsLowerTriangular ∧ (∀ i, 0 < L i i) ∧ (∀ i, 0 < d i) ∧
        L * Matrix.diagonal d * Lᵀ = (q : ℤ) • M ∧
        (q : ℤ) ≤ (ldltIterBound K B₀ : ℤ) ∧
        (∀ i, d i ≤ (ldltIterBound K B₀ : ℤ)) ∧
        (∀ i j, |L i j| ≤ (ldltIterBound K B₀ : ℤ)) := by
  intro K
  induction K with
  | zero =>
    intro M B₀ _ _ _
    refine ⟨1, 1, Fin.elim0, Nat.one_pos, fun i ↦ i.elim0,
      fun i ↦ i.elim0, fun i ↦ i.elim0, by ext i; exact i.elim0, ?_, fun i ↦ i.elim0,
      fun i ↦ i.elim0⟩
    exact_mod_cast one_le_ldltIterBound 0 B₀
  | succ K ih =>
    intro M B₀ hsymm hM_pd hM_bd
    let d₀ : ℤ := M 0 0
    have hd₀_pos : 0 < d₀ := by
      have hp := hM_pd.dotProduct_mulVec_pos (x := Pi.single (0 : Fin (K + 1)) (1 : ℝ))
        (fun h0 ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by
          simpa using congr_fun h0 (0 : Fin (K + 1))))
      have hdot : star (Pi.single (0 : Fin (K + 1)) (1 : ℝ)) ⬝ᵥ
          (M.map (Int.cast : ℤ → ℝ)) *ᵥ Pi.single (0 : Fin (K + 1)) (1 : ℝ) = (d₀ : ℝ) := by
        simp [d₀, dotProduct, Matrix.mulVec, Pi.single_apply]
      rw [hdot] at hp
      exact_mod_cast hp
    let b : Fin K → ℤ := fun i ↦ M i.succ 0
    have hb_top (j : Fin K) : M 0 j.succ = b j := by
      simpa [b] using (congr_fun₂ hsymm 0 j.succ).symm
    let C : Matrix (Fin K) (Fin K) ℤ := Matrix.of fun i j ↦ M i.succ j.succ
    let S' : Matrix (Fin K) (Fin K) ℤ := Matrix.of fun i j ↦ d₀ * C i j - b i * b j
    have hS'_symm : S'ᵀ = S' := by
      ext i j
      have hM := congr_fun₂ hsymm i.succ j.succ
      simp only [Matrix.transpose_apply] at hM
      simp only [Matrix.transpose_apply, S', C, Matrix.of_apply, hM]
      ring
    have hS'_bd (i j : Fin K) : |S' i j| ≤ ((2 * B₀ ^ 2 : ℕ) : ℤ) := by
      have hd_bd : |d₀| ≤ (B₀ : ℤ) := hM_bd 0 0
      have hc_bd : |C i j| ≤ (B₀ : ℤ) := hM_bd i.succ j.succ
      have hbi_bd : |b i| ≤ (B₀ : ℤ) := hM_bd i.succ 0
      have hbj_bd : |b j| ≤ (B₀ : ℤ) := hM_bd j.succ 0
      have h1 : |d₀| * |C i j| ≤ (B₀ : ℤ) * (B₀ : ℤ) :=
        mul_le_mul hd_bd hc_bd (abs_nonneg _) (Int.natCast_nonneg B₀)
      have h2 : |b i| * |b j| ≤ (B₀ : ℤ) * (B₀ : ℤ) :=
        mul_le_mul hbi_bd hbj_bd (abs_nonneg _) (Int.natCast_nonneg B₀)
      have hsub : |d₀ * C i j - b i * b j| ≤ |d₀ * C i j| + |b i * b j| := abs_sub _ _
      rw [abs_mul, abs_mul] at hsub
      push_cast; dsimp [S']; linarith
    have hS'_pd : (S'.map (Int.cast : ℤ → ℝ)).PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨?_, fun {u} hu ↦ ?_⟩
      · ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.map_apply]
        exact congr_arg Int.cast (congr_fun₂ hS'_symm i j)
      · let Sr : ℝ := ∑ j : Fin K, (b j : ℝ) * u j
        let v : Fin (K + 1) → ℝ := Fin.cons (-Sr / (d₀ : ℝ)) u
        have hv_ne : v ≠ 0 := by
          obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
          exact fun h0 ↦ hi (by simpa [v] using congr_fun h0 i.succ)
        have hvp := hM_pd.dotProduct_mulVec_pos hv_ne
        have hd₀_r : (0 : ℝ) < (d₀ : ℝ) := Int.cast_pos.mpr hd₀_pos
        have hv_succ (j : Fin K) : v j.succ = u j := rfl
        have hv_eq : v ⬝ᵥ (M.map (Int.cast : ℤ → ℝ)) *ᵥ v =
            (d₀ : ℝ) * v 0 ^ 2 + 2 * v 0 * Sr +
              ∑ i : Fin K, u i * ∑ j : Fin K, (C i j : ℝ) * u j := by
          rw [dotProduct, Fin.sum_univ_succ]
          have h0 : ((M.map (Int.cast : ℤ → ℝ)) *ᵥ v) 0 = (d₀ : ℝ) * v 0 + Sr := by
            rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
            simp only [Matrix.map_apply, d₀, Sr]
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hb_top j, hv_succ j]
          have hs (i : Fin K) : ((M.map (Int.cast : ℤ → ℝ)) *ᵥ v) i.succ =
              (b i : ℝ) * v 0 + ∑ j : Fin K, (C i j : ℝ) * u j := by
            rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
            simp [b, C, hv_succ]
          simp only [h0, hs, mul_add, Finset.sum_add_distrib, hv_succ]
          have hSr : ∑ i : Fin K, u i * ((b i : ℝ) * v 0) = v 0 * Sr := by
            dsimp [Sr]; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hSr]; ring
        have hquad_id : (d₀ : ℝ) * (v ⬝ᵥ (M.map (Int.cast : ℤ → ℝ)) *ᵥ v) =
            star u ⬝ᵥ (S'.map (Int.cast : ℤ → ℝ)) *ᵥ u := by
          rw [hv_eq, show v 0 = -Sr / (d₀ : ℝ) by rfl]
          have hcancel : (d₀ : ℝ) * ((d₀ : ℝ) * (-Sr / (d₀ : ℝ)) ^ 2 +
              2 * (-Sr / (d₀ : ℝ)) * Sr) = -(Sr ^ 2) := by
            field_simp [hd₀_r.ne']; ring
          have hSr_sq : Sr ^ 2 = ∑ i : Fin K, u i * ∑ j : Fin K,
              ((b i : ℝ) * (b j : ℝ)) * u j := by
            rw [sq]; dsimp [Sr]; rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          have hrhs : star u ⬝ᵥ (S'.map (Int.cast : ℤ → ℝ)) *ᵥ u =
              (d₀ : ℝ) * (∑ i : Fin K, u i * ∑ j : Fin K, (C i j : ℝ) * u j) - Sr ^ 2 := by
            rw [star_trivial, dotProduct, hSr_sq, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, S', Matrix.of_apply,
              Int.cast_sub, Int.cast_mul, sub_mul, mul_sub, Finset.sum_sub_distrib]
            congr 1
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          rw [mul_add, hcancel, hrhs]; ring
        rw [← hquad_id]
        exact mul_pos hd₀_r (by simpa only [star_trivial] using hvp)
    obtain ⟨q', L', d', hq'_pos, hL'_tri, hL'_diag, hd'_pos, hL'_eq, hq'_bd, hd'_bd, hL'_bd⟩ :=
      ih S' (2 * B₀ ^ 2) hS'_symm hS'_pd hS'_bd
    let q : ℕ := d₀.natAbs * q'
    have hq_cast : (q : ℤ) = d₀ * (q' : ℤ) := by
      dsimp [q]; push_cast; rw [abs_of_nonneg hd₀_pos.le]
    let L : Matrix (Fin (K + 1)) (Fin (K + 1)) ℤ := Matrix.of fun i j ↦
      Fin.cases (Fin.cases d₀ (fun _ ↦ 0) j)
        (fun i' ↦ Fin.cases (b i') (fun j' ↦ L' i' j') j) i
    let d : Fin (K + 1) → ℤ := Fin.cons (q' : ℤ) d'
    have htri : L.IsLowerTriangular := by
      intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd hij (lt_irrefl 0)
        | succ j' => simp [L]
      | succ i' =>
        induction j using Fin.cases with
        | zero => exact absurd hij (Fin.not_lt_zero _)
        | succ j' =>
          have hij' : i' < j' := Fin.succ_lt_succ_iff.mp hij
          simp [L, hL'_tri hij']
    have hdiag_pos : ∀ i : Fin (K + 1), 0 < L i i := fun i ↦ by
      induction i using Fin.cases with
      | zero => simpa [L] using hd₀_pos
      | succ i' => simpa [L] using hL'_diag i'
    have hd_pos : ∀ i : Fin (K + 1), 0 < d i := fun i ↦ by
      induction i using Fin.cases with
      | zero => simpa [d] using (Int.natCast_pos.mpr hq'_pos : (0 : ℤ) < (q' : ℤ))
      | succ i' => simpa [d] using hd'_pos i'
    have hldlt : L * Matrix.diagonal d * Lᵀ = (q : ℤ) • M := by
      ext i j
      rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, hq_cast]
      simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
      rw [Fin.sum_univ_succ]
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => simp [L, d, d₀]
        | succ j' => simp [L, d, d₀, hb_top j']
      | succ i' =>
        induction j using Fin.cases with
        | zero => simp [L, d, d₀, b]; ring
        | succ j' =>
          have hsub : ∑ x : Fin K, L' i' x * d' x * L' j' x = (q' : ℤ) * S' i' j' := by
            have hL'ij := congr_fun₂ hL'_eq i' j'
            rw [Matrix.mul_apply] at hL'ij
            simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.smul_apply,
              smul_eq_mul] at hL'ij
            exact hL'ij
          simp only [L, d, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Fin.cons_zero,
            Fin.cons_succ]
          rw [hsub]
          dsimp [S', C]
          ring
    have hbd_curr : ldltIterBound (K + 1) B₀ = max B₀ 1 * ldltIterBound K (2 * B₀ ^ 2) := rfl
    have hq'_pos_z : 1 ≤ ldltIterBound K (2 * B₀ ^ 2) := one_le_ldltIterBound K (2 * B₀ ^ 2)
    have hmax_pos : (1 : ℤ) ≤ (max B₀ 1 : ℕ) := by exact_mod_cast le_max_right B₀ 1
    have hprev_pos : (1 : ℤ) ≤ (ldltIterBound K (2 * B₀ ^ 2) : ℕ) := by
      exact_mod_cast hq'_pos_z
    have hd₀_le : d₀ ≤ (max B₀ 1 : ℕ) := by
      have h1 : d₀ ≤ |d₀| := le_abs_self d₀
      have h2 : |d₀| ≤ (B₀ : ℤ) := hM_bd 0 0
      have h3 : (B₀ : ℤ) ≤ (max B₀ 1 : ℕ) := by exact_mod_cast le_max_left B₀ 1
      linarith
    have hq_bd : (q : ℤ) ≤ (ldltIterBound (K + 1) B₀ : ℤ) := by
      rw [hq_cast, hbd_curr, Nat.cast_mul]
      exact mul_le_mul hd₀_le hq'_bd (Nat.cast_nonneg q') (by linarith)
    have hd_bd (i : Fin (K + 1)) : d i ≤ (ldltIterBound (K + 1) B₀ : ℤ) := by
      rw [hbd_curr, Nat.cast_mul]
      induction i using Fin.cases with
      | zero =>
        change (q' : ℤ) ≤ _
        calc (q' : ℤ) ≤ (ldltIterBound K (2 * B₀ ^ 2) : ℕ) := hq'_bd
          _ = 1 * (ldltIterBound K (2 * B₀ ^ 2) : ℕ) := (one_mul _).symm
          _ ≤ (max B₀ 1 : ℕ) * (ldltIterBound K (2 * B₀ ^ 2) : ℕ) :=
              mul_le_mul_of_nonneg_right hmax_pos (by linarith)
      | succ i' =>
        change d' i' ≤ _
        calc d' i' ≤ (ldltIterBound K (2 * B₀ ^ 2) : ℕ) := hd'_bd i'
          _ = 1 * (ldltIterBound K (2 * B₀ ^ 2) : ℕ) := (one_mul _).symm
          _ ≤ (max B₀ 1 : ℕ) * (ldltIterBound K (2 * B₀ ^ 2) : ℕ) :=
              mul_le_mul_of_nonneg_right hmax_pos (by linarith)
    have hL_bd (i j : Fin (K + 1)) : |L i j| ≤ (ldltIterBound (K + 1) B₀ : ℤ) := by
      rw [hbd_curr, Nat.cast_mul]
      have hmax_bd : (B₀ : ℤ) ≤ (max B₀ 1 : ℕ) * (ldltIterBound K (2 * B₀ ^ 2) : ℕ) := by
        have hB : (B₀ : ℤ) ≤ (max B₀ 1 : ℕ) := by exact_mod_cast le_max_left B₀ 1
        calc (B₀ : ℤ) ≤ (max B₀ 1 : ℕ) := hB
          _ = (max B₀ 1 : ℕ) * 1 := (mul_one _).symm
          _ ≤ (max B₀ 1 : ℕ) * (ldltIterBound K (2 * B₀ ^ 2) : ℕ) :=
              mul_le_mul_of_nonneg_left hprev_pos (by linarith)
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact (hM_bd 0 0).trans hmax_bd
        | succ j' =>
          have h0 : |L 0 j'.succ| = 0 := by simp [L]
          rw [h0]; positivity
      | succ i' =>
        induction j using Fin.cases with
        | zero => exact (hM_bd i'.succ 0).trans hmax_bd
        | succ j' =>
          change |L' i' j'| ≤ _
          calc |L' i' j'| ≤ (ldltIterBound K (2 * B₀ ^ 2) : ℕ) := hL'_bd i' j'
            _ = 1 * (ldltIterBound K (2 * B₀ ^ 2) : ℕ) := (one_mul _).symm
            _ ≤ (max B₀ 1 : ℕ) * (ldltIterBound K (2 * B₀ ^ 2) : ℕ) :=
                mul_le_mul_of_nonneg_right hmax_pos (by linarith)
    refine ⟨q, L, d, Nat.mul_pos (Int.natAbs_pos.mpr hd₀_pos.ne') hq'_pos, htri, hdiag_pos,
      hd_pos, hldlt, hq_bd, hd_bd, hL_bd⟩

/-- Exact real-to-integer `LDLᵀ` positivity equivalence: `q > 0`, `L` lower-triangular with
`L i i > 0`, `d i > 0`, and `L * diagonal d * Lᵀ = q • M` implies `(M.map Int.cast).PosDef`. -/
theorem posDef_int_of_ldlt {K q : ℕ} (hq : 0 < q) {M L : Matrix (Fin K) (Fin K) ℤ}
    {d : Fin K → ℤ} (htri : L.IsLowerTriangular) (hdiag : ∀ i, 0 < L i i)
    (hd : ∀ i, 0 < d i) (hldlt : L * Matrix.diagonal d * Lᵀ = (q : ℤ) • M) :
    (M.map (Int.cast : ℤ → ℝ)).PosDef := by
  let L_R : Matrix (Fin K) (Fin K) ℝ :=
    L.map (Int.cast : ℤ → ℝ) * Matrix.diagonal fun k ↦ Real.sqrt (d k : ℝ)
  have htri_R : L_R.IsLowerTriangular := fun i j hij ↦ by
    simp only [L_R, Matrix.mul_diagonal, Matrix.map_apply, htri hij, Int.cast_zero, zero_mul]
  have hdiag_R : ∀ i : Fin K, 0 < L_R i i := fun i ↦ by
    simp only [L_R, Matrix.mul_diagonal, Matrix.map_apply]
    exact mul_pos (Int.cast_pos.mpr (hdiag i)) (Real.sqrt_pos.mpr (Int.cast_pos.mpr (hd i)))
  have hLL_R : L_R * L_Rᵀ = (q : ℝ) • M.map (Int.cast : ℤ → ℝ) := by
    ext i j
    have heq := congr_arg (Int.cast : ℤ → ℝ) (congr_fun₂ hldlt i j)
    rw [Matrix.mul_apply] at heq
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul] at heq
    push_cast at heq
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul]
    rw [← heq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [L_R, Matrix.mul_diagonal, Matrix.map_apply]
    have hdnn : (0 : ℝ) ≤ (d k : ℝ) := by exact_mod_cast (hd k).le
    have hsq : Real.sqrt (d k : ℝ) * Real.sqrt (d k : ℝ) = (d k : ℝ) := Real.mul_self_sqrt hdnn
    calc ((L i k : ℝ) * Real.sqrt (d k : ℝ)) * ((L j k : ℝ) * Real.sqrt (d k : ℝ))
        = (L i k : ℝ) * (Real.sqrt (d k : ℝ) * Real.sqrt (d k : ℝ)) * (L j k : ℝ) := by ring
      _ = (L i k : ℝ) * (d k : ℝ) * (L j k : ℝ) := by rw [hsq]
  have hqM : ((q : ℝ) • M.map (Int.cast : ℤ → ℝ)).PosDef :=
    (posDef_iff_exists_posDiagLowerTriangular_mul_transpose _).mpr
      ⟨L_R, Matrix.isPosDiagLowerTriangular_iff.mpr ⟨htri_R, hdiag_R⟩, hLL_R⟩
  have hq_inv : 0 < (q : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hq)
  have hq_ne : (q : ℝ) ≠ 0 := by positivity
  simpa only [smul_smul, inv_mul_cancel₀ hq_ne, one_smul] using hqM.smul hq_inv

/-! ### Section 2: Binary Bit-Decomposition Helpers -/

/-- Weighted bit sum `(∑ r : Fin B, 2 ^ r * bit(b r))` in `ℕ`. -/
@[nolint defsWithUnderscore]
noncomputable def bitSumNat {F : Type*} [Zero F] {B : ℕ} (b : Fin B → F) : ℕ :=
  by classical exact ∑ r : Fin B, 2 ^ r.1 * if b r = 0 then 0 else 1

/-- Any `B`-bit evaluation `bitSumNat b` lies strictly below `2 ^ B`. -/
theorem bitSumNat_lt {F : Type*} [Zero F] {B : ℕ} (b : Fin B → F) : bitSumNat b < 2 ^ B := by
  classical
  have hpow : ∀ n : ℕ, (∑ r : Fin n, 2 ^ r.1) + 1 = 2 ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      omega
  have hle : bitSumNat b ≤ ∑ r : Fin B, 2 ^ r.1 := by
    refine Finset.sum_le_sum fun r _ ↦ ?_
    split_ifs <;> simp
  linarith [hpow B]

/-- If every bit wire satisfies `b r * b r = b r` in a field `F`, then `((bitSumNat b : ℕ) : F)`
equals the linear bit combination `∑ r : Fin B, (2 : F) ^ r.1 * b r`. -/
theorem bitSumNat_cast_eq {F : Type*} [Field F] {B : ℕ} {b : Fin B → F}
    (hbits : ∀ r : Fin B, b r * b r = b r) :
    ((bitSumNat b : ℕ) : F) = ∑ r : Fin B, (2 : F) ^ r.1 * b r := by
  classical
  dsimp [bitSumNat]
  push_cast
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have h01 : b r = 0 ∨ b r = 1 := by
    have hfac : b r * (b r - 1) = 0 := by linear_combination hbits r
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  rcases h01 with h0 | h1
  · simp [h0]
  · simp [h1]

/-- For every `n < 2 ^ B`, testing bits of `n` recovers `n` as `∑ r : Fin B, 2 ^ r * bit(n, r)`. -/
theorem sum_nat_testBit_eq (B n : ℕ) (hn : n < 2 ^ B) :
    ∑ r : Fin B, 2 ^ r.1 * (if n.testBit r.1 then 1 else 0) = n := by
  induction B generalizing n with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hn
    simp [hn]
  | succ B ih =>
    rw [Fin.sum_univ_succ]
    have hdiv : n / 2 < 2 ^ B := by rw [Nat.pow_succ'] at hn; omega
    have hmod : (if n.testBit 0 then 1 else 0) = n % 2 := by
      rw [Nat.testBit_zero]; cases Nat.mod_two_eq_zero_or_one n with
      | inl h => simp [h]
      | inr h => simp [h]
    have htail : ∑ i : Fin B, 2 ^ i.succ.1 * (if n.testBit i.succ.1 then 1 else 0) =
        2 * (n / 2) := by
      have hterm (i : Fin B) : 2 ^ i.succ.1 * (if n.testBit i.succ.1 then 1 else 0) =
          2 * (2 ^ i.1 * (if (n / 2).testBit i.1 then 1 else 0)) := by
        rw [Fin.val_succ, pow_succ', Nat.testBit_succ, mul_assoc]
      simp_rw [hterm, ← Finset.mul_sum, ih (n / 2) hdiv]
    rw [Fin.val_zero, pow_zero, one_mul, hmod, htail]
    omega

/-- Field-valued bit decomposition of a natural number `n < 2 ^ B`. -/
@[nolint defsWithUnderscore]
def bitOfNat {F : Type*} [Zero F] [One F] (n : ℕ) (r : ℕ) : F :=
  if n.testBit r then 1 else 0

/-- Bit wires from `bitOfNat` satisfy `b * b = b` and reconstruct `(n : F)`. -/
theorem bitOfNat_spec {F : Type*} [Field F] {B n : ℕ} (hn : n < 2 ^ B) :
    (∀ r : Fin B, bitOfNat (F := F) n r.1 * bitOfNat n r.1 = bitOfNat n r.1) ∧
      ∑ r : Fin B, (2 : F) ^ r.1 * bitOfNat (F := F) n r.1 = (n : F) := by
  refine ⟨fun r ↦ by simp only [bitOfNat]; split_ifs <;> simp, ?_⟩
  have hnat := congr_arg (Nat.cast : ℕ → F) (sum_nat_testBit_eq B n hn)
  push_cast at hnat
  refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans hnat
  simp [bitOfNat]

/-! ### Section 3: Uniform and Existential `LDLᵀ` Witnesses for Spectral Certificates -/

/-- Explicit uniform bit-width `choleskyRangeUniformBitWidth K B_in scale` sufficient for any
`B_in`-bit integer configuration `(α_int, γ_int, A_int)` satisfying
`γ_real < gammaCert α_real A_real` to admit a `choleskyRangeR1CS` witness over every field. -/
@[nolint defsWithUnderscore]
def choleskyRangeUniformBitWidth (K B_in scale : ℕ) : ℕ :=
  Nat.log 2 (ldltIterBound K (2 * scale * 2 ^ B_in + 2 ^ (2 * B_in + 1)) + 2 ^ B_in) + 1

/-- Uniform bit-width existence of an integer `LDLᵀ` witness for any `B_in`-bit scaled-admissible
configuration satisfying `γ_real < gammaCert α_real A_real`. -/
theorem exists_uniform_ldlt_witness_of_lt_gammaCert {K B_in scale : ℕ} (hK : 2 ≤ K)
    (hscale : 0 < scale) {α_int γ_int : ℤ} {A_int : Matrix (Fin K) (Fin K) ℤ}
    (hα_lo : 1 ≤ α_int) (hα_hi : α_int ≤ (2 ^ B_in : ℤ))
    (hγ_lo : 0 ≤ γ_int) (hγ_hi : γ_int < (2 ^ B_in : ℤ))
    (hA_lo : ∀ i j, 0 ≤ A_int i j) (hA_hi : ∀ i j, A_int i j < (2 ^ B_in : ℤ))
    (hA_diag : ∀ i, A_int i i = 0) (hA_row : ∀ i, ∑ j : Fin K, A_int i j = (scale : ℤ))
    (hlt : ((γ_int : ℝ) / (scale : ℝ)) < gammaCert ((α_int : ℝ) / (scale : ℝ))
      ((scale : ℝ)⁻¹ • A_int.map (Int.cast : ℤ → ℝ))) :
    ∀ B : ℕ, choleskyRangeUniformBitWidth K B_in scale ≤ B →
      ∃ (q_int : ℤ) (L_int : Matrix (Fin K) (Fin K) ℤ) (d_int : Fin K → ℤ),
        (1 ≤ α_int ∧ α_int ≤ (2 ^ B : ℤ)) ∧
        (0 ≤ γ_int ∧ γ_int < (2 ^ B : ℤ)) ∧
        (∀ i j, 0 ≤ A_int i j ∧ A_int i j < (2 ^ B : ℤ)) ∧
        (1 ≤ q_int ∧ q_int ≤ (2 ^ B : ℤ)) ∧
        (∀ k, 1 ≤ d_int k ∧ d_int k ≤ (2 ^ B : ℤ)) ∧
        L_int.IsLowerTriangular ∧
        (∀ i, 1 ≤ L_int i i ∧ L_int i i ≤ (2 ^ B : ℤ)) ∧
        (∀ i j, j < i → -(2 ^ B : ℤ) ≤ L_int i j ∧ L_int i j < (2 ^ B : ℤ)) ∧
        L_int * Matrix.diagonal d_int * L_intᵀ =
          q_int • ((2 * (scale : ℤ) * α_int) • 1 + γ_int • (A_int + A_intᵀ)) := by
  intro B hB
  let A_real : Matrix (Fin K) (Fin K) ℝ := (scale : ℝ)⁻¹ • A_int.map (Int.cast : ℤ → ℝ)
  have hs_pos : (0 : ℝ) < (scale : ℝ) := Nat.cast_pos.mpr hscale
  have hα_pos_r : 0 < (α_int : ℝ) / (scale : ℝ) :=
    div_pos (Int.cast_pos.mpr (by linarith)) hs_pos
  have hγ_nn_r : 0 ≤ (γ_int : ℝ) / (scale : ℝ) :=
    div_nonneg (by exact_mod_cast hγ_lo) hs_pos.le
  have hA_adm : IsAdmissibleAdjacency A_real := by
    rw [isAdmissibleAdjacency_iff]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · simp only [A_real, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr hs_pos.le) (by exact_mod_cast hA_lo i j)
    · simp [A_real, hA_diag i]
    · simp only [A_real, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, ← Finset.mul_sum]
      have hsr := congr_arg (Int.cast : ℤ → ℝ) (hA_row i)
      push_cast at hsr
      rw [hsr, inv_mul_cancel₀ hs_pos.ne']
  have hpd_r := (lt_gammaCert_iff_posDef hK hα_pos_r hγ_nn_r hA_adm).mp hlt
  let S_Z : Matrix (Fin K) (Fin K) ℤ :=
    (2 * (scale : ℤ) * α_int) • 1 + γ_int • (A_int + A_intᵀ)
  have hS_symm : S_Zᵀ = S_Z := by
    ext i j
    simp only [S_Z, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, eq_comm]
    ring
  have hS_pd : (S_Z.map (Int.cast : ℤ → ℝ)).PosDef := by
    have hscale_eq : S_Z.map (Int.cast : ℤ → ℝ) = (2 * (scale : ℝ) ^ 2) •
        (((α_int : ℝ) / (scale : ℝ)) • (1 : Matrix (Fin K) (Fin K) ℝ) +
          ((γ_int : ℝ) / (scale : ℝ)) • symPart A_real) := by
      ext i j
      simp only [S_Z, A_real, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, symPart_apply,
        Matrix.transpose_apply, Matrix.map_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Int.cast_add, Int.cast_mul]
      split_ifs
      · push_cast; field_simp [hs_pos.ne']
      · push_cast; field_simp [hs_pos.ne']; ring
    rw [hscale_eq]; exact hpd_r.smul (by positivity)
  let B₀ : ℕ := 2 * scale * 2 ^ B_in + 2 ^ (2 * B_in + 1)
  have hS_bd (i j : Fin K) : |S_Z i j| ≤ (B₀ : ℤ) := by
    have hnn : 0 ≤ S_Z i j := by
      simp only [S_Z, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.transpose_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      have h0 : 0 ≤ A_int i j + A_int j i := add_nonneg (hA_lo i j) (hA_lo j i)
      split_ifs <;> positivity
    rw [abs_of_nonneg hnn]
    simp only [S_Z, B₀, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.transpose_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    have h1 : γ_int * (A_int i j + A_int j i) ≤ (2 ^ B_in : ℤ) * (2 * (2 ^ B_in : ℤ)) :=
      mul_le_mul hγ_hi.le (by linarith [(hA_hi i j).le, (hA_hi j i).le])
        (add_nonneg (hA_lo i j) (hA_lo j i)) (by positivity)
    have h2 : (2 ^ B_in : ℤ) * (2 * (2 ^ B_in : ℤ)) = (2 ^ (2 * B_in + 1) : ℤ) := by
      rw [mul_left_comm, ← pow_add, pow_succ']; ring_nf
    have hif : (if i = j then 2 * (scale : ℤ) * α_int else 0) ≤
        2 * (scale : ℤ) * (2 ^ B_in : ℤ) := by
      split_ifs
      · exact mul_le_mul_of_nonneg_left hα_hi (by positivity)
      · positivity
    push_cast; linarith
  obtain ⟨q, L_int, d_int, hq_pos, hL_tri, hL_diag, hd_pos, hldlt, hq_bd, hd_bd, hL_bd⟩ :=
    exists_int_ldlt_bound_of_posDef K S_Z B₀ hS_symm hS_pd hS_bd
  let N := ldltIterBound K B₀ + 2 ^ B_in
  have hN_lt : N < 2 ^ B :=
    (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N).trans_le
      (Nat.pow_le_pow_right (by norm_num) hB)
  have hBin_lt : (2 ^ B_in : ℤ) < (2 ^ B : ℤ) := by
    exact_mod_cast lt_of_le_of_lt (Nat.le_add_left _ _) hN_lt
  have hIter_lt : (ldltIterBound K B₀ : ℤ) < (2 ^ B : ℤ) := by
    exact_mod_cast lt_of_le_of_lt (Nat.le_add_right _ _) hN_lt
  refine ⟨(q : ℤ), L_int, d_int, ⟨hα_lo, hα_hi.trans hBin_lt.le⟩,
    ⟨hγ_lo, hγ_hi.trans hBin_lt⟩, fun i j ↦ ⟨hA_lo i j, (hA_hi i j).trans hBin_lt⟩,
    ⟨by exact_mod_cast hq_pos, hq_bd.trans hIter_lt.le⟩,
    fun k ↦ ⟨hd_pos k, (hd_bd k).trans hIter_lt.le⟩, hL_tri,
    fun i ↦ ⟨hL_diag i, ((le_abs_self _).trans (hL_bd i i)).trans hIter_lt.le⟩,
    fun i j hij ↦ ?_, hldlt⟩
  have habs := (hL_bd i j).trans_lt hIter_lt
  exact ⟨by linarith [(abs_le.mp habs.le).1], (abs_lt.mp habs).2⟩

/-- Existential bit-width existence for any scaled-admissible configuration
`(α_int, γ_int, A_int)` satisfying `γ_real < gammaCert α_real A_real` (without pre-specifying an
input bit-width `B_in`). -/
theorem exists_ldlt_witness_of_lt_gammaCert {K scale : ℕ} (hK : 2 ≤ K) (hscale : 0 < scale)
    {α_int γ_int : ℤ} {A_int : Matrix (Fin K) (Fin K) ℤ}
    (hα_lo : 1 ≤ α_int) (hγ_lo : 0 ≤ γ_int)
    (hA_lo : ∀ i j, 0 ≤ A_int i j) (hA_diag : ∀ i, A_int i i = 0)
    (hA_row : ∀ i, ∑ j : Fin K, A_int i j = (scale : ℤ))
    (hlt : ((γ_int : ℝ) / (scale : ℝ)) < gammaCert ((α_int : ℝ) / (scale : ℝ))
      ((scale : ℝ)⁻¹ • A_int.map (Int.cast : ℤ → ℝ))) :
    ∃ B₀ : ℕ, ∀ B : ℕ, B₀ ≤ B →
      ∃ (q_int : ℤ) (L_int : Matrix (Fin K) (Fin K) ℤ) (d_int : Fin K → ℤ),
        (1 ≤ α_int ∧ α_int ≤ (2 ^ B : ℤ)) ∧
        (0 ≤ γ_int ∧ γ_int < (2 ^ B : ℤ)) ∧
        (∀ i j, 0 ≤ A_int i j ∧ A_int i j < (2 ^ B : ℤ)) ∧
        (1 ≤ q_int ∧ q_int ≤ (2 ^ B : ℤ)) ∧
        (∀ k, 1 ≤ d_int k ∧ d_int k ≤ (2 ^ B : ℤ)) ∧
        L_int.IsLowerTriangular ∧
        (∀ i, 1 ≤ L_int i i ∧ L_int i i ≤ (2 ^ B : ℤ)) ∧
        (∀ i j, j < i → -(2 ^ B : ℤ) ≤ L_int i j ∧ L_int i j < (2 ^ B : ℤ)) ∧
        L_int * Matrix.diagonal d_int * L_intᵀ =
          q_int • ((2 * (scale : ℤ) * α_int) • 1 + γ_int • (A_int + A_intᵀ)) := by
  have hA_le (i j : Fin K) : A_int i j ≤ (scale : ℤ) := by
    have hs := Finset.single_le_sum (fun m _ ↦ hA_lo i m) (Finset.mem_univ j)
    linarith [hA_row i]
  let B_in : ℕ := Nat.log 2 (max α_int.natAbs γ_int.natAbs + scale + 1) + 1
  have hpow : max α_int.natAbs γ_int.natAbs + scale + 1 < 2 ^ B_in :=
    Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) _
  have hα_hi : α_int ≤ (2 ^ B_in : ℤ) := by
    have hlt_abs : α_int.natAbs < 2 ^ B_in := by omega
    zify at hlt_abs; linarith [(abs_lt.mp hlt_abs).2]
  have hγ_hi : γ_int < (2 ^ B_in : ℤ) := by
    have hlt_abs : γ_int.natAbs < 2 ^ B_in := by omega
    zify at hlt_abs; exact (abs_lt.mp hlt_abs).2
  have hA_hi (i j : Fin K) : A_int i j < (2 ^ B_in : ℤ) := by
    have : scale < 2 ^ B_in := by omega
    linarith [hA_le i j, show (scale : ℤ) < (2 ^ B_in : ℤ) from by exact_mod_cast this]
  exact ⟨choleskyRangeUniformBitWidth K B_in scale,
    exists_uniform_ldlt_witness_of_lt_gammaCert hK hscale hα_lo hα_hi hγ_lo hγ_hi
      hA_lo hA_hi hA_diag hA_row hlt⟩

end Papers.arxiv_2608_09087

end
