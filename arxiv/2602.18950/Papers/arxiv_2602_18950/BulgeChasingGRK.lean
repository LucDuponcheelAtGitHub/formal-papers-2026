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

public import Papers.arxiv_2602_18950.Bidiagonalization
public import Papers.arxiv_2602_18950.GRKDeflation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Golub–Kahan Bulge Chasing and Hybrid Photonic GRK-SVD

Formalizes the Golub–Kahan implicit-shift bulge-chasing sweeps and full bidiagonalization-to-SVD
pipelines of digital GRK-SVD (Algorithm 4) and photonics-accelerated hybrid GRK-SVD H
(Algorithm 7) of Maly, Neuner, and Vadia (`arXiv:2602.18950v2`) under standard Lean axioms,
integrating both the zero-diagonal Givens deflation pass (`deflateZeroDiag`) and the
zero-superdiagonal independent sub-matrix decoupling (`grkSweepStepDigital` / `grkSweepStepHybrid`)
directly inside `grkDigitalSweeps` and `grkHybridSweeps`.

## Main declarations

* `Papers.arxiv_2602_18950.trailingGramMinor2x2`,
  `Papers.arxiv_2602_18950.dominantEigenvalue2x2`, `Papers.arxiv_2602_18950.algGRKShift`,
  `Papers.arxiv_2602_18950.firstShiftRatio`,
  `Papers.arxiv_2602_18950.givensHat_transpose_firstShiftRatio_annihilate`.
* `Papers.arxiv_2602_18950.bulgeChaseSweep`, `Papers.arxiv_2602_18950.bulgeChaseUpdateU`,
  `Papers.arxiv_2602_18950.bulgeChaseUpdateV`, `Papers.arxiv_2602_18950.BulgeChaseValidPivots`,
  `Papers.arxiv_2602_18950.bulgeChaseSweep_orth_and_reconstruct`,
  `Papers.arxiv_2602_18950.bulgeChaseSweep_isUpperBidiagonal`.
* `Papers.arxiv_2602_18950.grkSweepStepDigital`, `Papers.arxiv_2602_18950.grkSweepStepHybrid`,
  `Papers.arxiv_2602_18950.BulgeChaseBlockValidPivots`,
  `Papers.arxiv_2602_18950.grkDigitalSweeps`, `Papers.arxiv_2602_18950.grkHybridSweeps`,
  `Papers.arxiv_2602_18950.algGRKSVDSeq`, `Papers.arxiv_2602_18950.algPhotonicGRKSVDSeq`,
  `Papers.arxiv_2602_18950.grkHybridSweeps_eq_grkDigitalSweeps`,
  `Papers.arxiv_2602_18950.stoppingCriterion_approxSVD`,
  `Papers.arxiv_2602_18950.stoppingCriterion_approxSVD_of_diag_nonneg`,
  `Papers.arxiv_2602_18950.stoppingCriterion_approxSVD_of_isUpperBidiagonal`,
  `Papers.arxiv_2602_18950.algGRKSVDSeq_approxSVD`,
  `Papers.arxiv_2602_18950.algPhotonicGRKSVDSeq_approxSVD`.
* `Papers.arxiv_2602_18950.bulgeChaseExampleB0`,
  `Papers.arxiv_2602_18950.bulgeChaseValidPivots_bulgeChaseExampleB0`,
  `Papers.arxiv_2602_18950.algGRKSVDSeq_deflation_example`,
  `Papers.arxiv_2602_18950.unrepairedFinalRatio_counterexample`,
  `Papers.arxiv_2602_18950.unrepairedHybridLeftEncoding_counterexample`,
  `Papers.arxiv_2602_18950.algGRKSVD_ensure_swap_counterexample`.

## Source correspondence

* `main.tex` (`arXiv:2602.18950v2`): Section 2.2 (lines 455–462), Algorithm 4 (lines 883–946),
  Algorithm 7 (lines 1022–1089).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2602_18950

/-! ### 1. Trailing `2 × 2` Gram minor, dominant-eigenvalue shift, and first-column shift ratio -/

private theorem transpose_mem_orthogonalGroup {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) : Uᵀ ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
  Matrix.mem_unitaryGroup_iff.mpr
    (by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU)
private theorem transpose_mul_self_of_mem_orthogonalGroup {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) : Uᵀ * U = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
private theorem mul_transpose_self_of_mem_orthogonalGroup {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) : U * Uᵀ = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
private theorem isOrthonormalCols_of_mem_orthogonalGroup {d : ℕ} {U : Matrix (Fin d) (Fin d) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ) : U.IsOrthonormalCols :=
  Matrix.isOrthonormalCols_iff.mpr (transpose_mul_self_of_mem_orthogonalGroup hU)

/-- Closed-form `2 × 2` trailing Gram minor `M` of `B` (`0` outside `2 ≤ n ∧ n ≤ m`). -/
def trailingGramMinor2x2 {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if h : 2 ≤ n ∧ n ≤ m then
    let e₀ := if h3 : 3 ≤ n then B ⟨n - 3, by omega⟩ ⟨n - 2, by omega⟩ else 0
    let d₁ := B ⟨n - 2, by omega⟩ ⟨n - 2, by omega⟩; let e₁ := B ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩
    !![e₀ ^ 2 + d₁ ^ 2, d₁ * e₁; d₁ * e₁, e₁ ^ 2 + B ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ ^ 2]
  else 0
/-- Explicit `2 × 2` matrix formula for `trailingGramMinor2x2` when `2 ≤ n ≤ m`. -/
theorem trailingGramMinor2x2_of_dims {m n : ℕ} (hn2 : 2 ≤ n) (hnm : n ≤ m)
    (B : Matrix (Fin m) (Fin n) ℝ) : trailingGramMinor2x2 B =
    let e₀ := if h3 : 3 ≤ n then B ⟨n - 3, by omega⟩ ⟨n - 2, by omega⟩ else 0
    let d₁ := B ⟨n - 2, by omega⟩ ⟨n - 2, by omega⟩; let e₁ := B ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩
    !![e₀ ^ 2 + d₁ ^ 2, d₁ * e₁; d₁ * e₁, e₁ ^ 2 + B ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ ^ 2] := by
  simp [trailingGramMinor2x2, hn2, hnm]
@[simp] theorem trailingGramMinor2x2_symm_entry {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) :
    trailingGramMinor2x2 B 0 1 = trailingGramMinor2x2 B 1 0 := by
  by_cases h : 2 ≤ n ∧ n ≤ m <;> simp [trailingGramMinor2x2, h]
private theorem sum_eq_add_of_pair {m : ℕ} {r₁ r₂ : Fin m} (hne : r₁ ≠ r₂) (f : Fin m → ℝ)
    (hz : ∀ r, r ≠ r₁ → r ≠ r₂ → f r = 0) : ∑ r, f r = f r₁ + f r₂ := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₁),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ r₂⟩),
    Finset.sum_eq_zero fun r hr ↦ hz r (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      (Finset.mem_erase.mp hr).1, add_zero]

/-- For upper-bidiagonal `B` (`2 ≤ n ≤ m`), `trailingGramMinor2x2 B` equals the bottom-right `2 × 2`
principal submatrix of `Bᵀ * B`. -/
theorem trailingGramMinor2x2_eq_submatrix {m n : ℕ} (hn2 : 2 ≤ n) (hnm : n ≤ m)
    {B : Matrix (Fin m) (Fin n) ℝ} (hB : B.IsUpperBidiagonal) :
    trailingGramMinor2x2 B = (Bᵀ * B).submatrix
      ![⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩] ![⟨n - 2, by omega⟩, ⟨n - 1, by omega⟩] := by
  let r₂ : Fin m := ⟨n - 2, by omega⟩; let r₃ : Fin m := ⟨n - 1, by omega⟩
  let c₁ : Fin n := ⟨n - 2, by omega⟩; let c₂ : Fin n := ⟨n - 1, by omega⟩
  have hoff : ∑ r : Fin m, B r c₁ * B r c₂ = B r₂ c₁ * B r₂ c₂ :=
    Finset.sum_eq_single r₂ (fun r _ hr ↦ by
        have hv : (r : ℕ) ≠ n - 2 := fun e ↦ hr (Fin.ext e)
        by_cases h1 : (r : ℕ) = n - 1
        · rw [hB r c₁ ⟨by dsimp [c₁]; omega, by dsimp [c₁]; omega⟩, zero_mul]
        · rw [hB r c₂ ⟨by dsimp [c₂]; omega, by dsimp [c₂]; omega⟩, mul_zero])
      (fun hc ↦ absurd (Finset.mem_univ r₂) hc)
  rw [trailingGramMinor2x2_of_dims hn2 hnm]; ext a b; fin_cases a <;> fin_cases b
  · change ((if h3 : 3 ≤ n then B ⟨n - 3, by omega⟩ c₁ else 0) ^ 2 + B r₂ c₁ ^ 2) =
      ∑ r : Fin m, B r c₁ * B r c₁
    by_cases h3 : 3 ≤ n
    · simp only [h3, ↓reduceDIte]
      rw [sum_eq_add_of_pair (r₁ := ⟨n - 3, by omega⟩) (r₂ := r₂)
          (fun e ↦ by have hv := congrArg Fin.val e; dsimp [r₂] at hv; omega) _ fun r h1 h2 ↦ by
        have hv1 : (r : ℕ) ≠ n - 3 := fun e ↦ h1 (Fin.ext e)
        have hv2 : (r : ℕ) ≠ n - 2 := fun e ↦ h2 (Fin.ext e)
        rw [hB r c₁ ⟨by dsimp [c₁]; omega, by dsimp [c₁]; omega⟩, zero_mul]]; ring
    · simp only [h3, ↓reduceDIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
      rw [Finset.sum_eq_single r₂ (fun r _ hr ↦ by
          have hv : (r : ℕ) ≠ n - 2 := fun e ↦ hr (Fin.ext e)
          rw [hB r c₁ ⟨by dsimp [c₁]; omega, by dsimp [c₁]; omega⟩, zero_mul])
        (fun hc ↦ absurd (Finset.mem_univ r₂) hc)]; ring
  · exact hoff.symm
  · change B r₂ c₁ * B r₂ c₂ = ∑ r : Fin m, B r c₂ * B r c₁
    rw [← hoff]; exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
  · change B r₂ c₂ ^ 2 + B r₃ c₂ ^ 2 = ∑ r : Fin m, B r c₂ * B r c₂
    rw [sum_eq_add_of_pair (r₁ := r₂) (r₂ := r₃)
        (fun e ↦ by have hv := congrArg Fin.val e; dsimp [r₂, r₃] at hv; omega) _ fun r h2 h3 ↦ by
      have hv2 : (r : ℕ) ≠ n - 2 := fun e ↦ h2 (Fin.ext e)
      have hv3 : (r : ℕ) ≠ n - 1 := fun e ↦ h3 (Fin.ext e)
      rw [hB r c₂ ⟨by dsimp [c₂]; omega, by dsimp [c₂]; omega⟩, zero_mul]]; ring

/-- Dominant (largest) eigenvalue of a symmetric `2 × 2` real matrix `M`. -/
noncomputable def dominantEigenvalue2x2 (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (M 0 0 + M 1 1 + Real.sqrt ((M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 ^ 2)) / 2
/-- Definitional formula for `dominantEigenvalue2x2`. -/
theorem dominantEigenvalue2x2_def (M : Matrix (Fin 2) (Fin 2) ℝ) : dominantEigenvalue2x2 M =
    (M 0 0 + M 1 1 + Real.sqrt ((M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 ^ 2)) / 2 := by rfl
private theorem det_fin_two_sub_smul_one {M : Matrix (Fin 2) (Fin 2) ℝ} (hsym : M 0 1 = M 1 0)
    (μ : ℝ) : (M - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det =
      (M 0 0 - μ) * (M 1 1 - μ) - M 0 1 ^ 2 := by
  rw [Matrix.det_fin_two]; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, ↓reduceIte, mul_one, Fin.isValue, show (0 : Fin 2) ≠ 1 by decide,
    show (1 : Fin 2) ≠ 0 by decide, mul_zero, sub_zero, ← hsym]; ring
private theorem eig_roots_2x2 {M : Matrix (Fin 2) (Fin 2) ℝ} (hsym : M 0 1 = M 1 0) {μ : ℝ}
    (hdet : (M - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0) :
    let d := Real.sqrt ((M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 ^ 2)
    2 * μ - (M 0 0 + M 1 1) = d ∨ 2 * μ - (M 0 0 + M 1 1) = -d := by
  rw [det_fin_two_sub_smul_one hsym] at hdet
  have hsq := Real.sq_sqrt (show 0 ≤ (M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 ^ 2 by positivity)
  exact sq_eq_sq_iff_eq_or_eq_neg.mp (by linear_combination 4 * hdet - hsq)

/-- `dominantEigenvalue2x2 M` is an eigenvalue of symmetric `M`. -/
theorem det_sub_dominantEigenvalue2x2_eq_zero {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hsym : M 0 1 = M 1 0) :
    (M - dominantEigenvalue2x2 M • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 := by
  rw [det_fin_two_sub_smul_one hsym, dominantEigenvalue2x2_def]
  have hsq := Real.sq_sqrt (show 0 ≤ (M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 ^ 2 by positivity)
  linear_combination (1 / 4 : ℝ) * hsq
/-- `dominantEigenvalue2x2 M` upper-bounds every eigenvalue `μ` of symmetric `M`. -/
theorem le_dominantEigenvalue2x2_of_det_eq_zero {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hsym : M 0 1 = M 1 0) {μ : ℝ} (hdet : (M - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0) :
    μ ≤ dominantEigenvalue2x2 M := by
  have hd0 : 0 ≤ Real.sqrt ((M 0 0 - M 1 1) ^ 2 + 4 * M 0 1 ^ 2) := Real.sqrt_nonneg _
  rcases eig_roots_2x2 hsym hdet with h | h <;> (rw [dominantEigenvalue2x2_def]; linarith)

/-- Shift `s := max(σ(M))` used in each Golub–Kahan bulge-chasing sweep, equal to the dominant
eigenvalue of the trailing `2 × 2` Gram minor of `B`. -/
noncomputable def algGRKShift {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  dominantEigenvalue2x2 (trailingGramMinor2x2 B)
/-- Definitional formula for `algGRKShift`. -/
theorem algGRKShift_def {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) :
    algGRKShift B = dominantEigenvalue2x2 (trailingGramMinor2x2 B) := by rfl
/-- `algGRKShift B` is an eigenvalue of `trailingGramMinor2x2 B` and upper-bounds every eigenvalue
of `trailingGramMinor2x2 B`. -/
theorem algGRKShift_is_dominant_eigenvalue {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) :
    (trailingGramMinor2x2 B - algGRKShift B • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 ∧
      ∀ μ : ℝ, (trailingGramMinor2x2 B - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 →
        μ ≤ algGRKShift B :=
  ⟨det_sub_dominantEigenvalue2x2_eq_zero (trailingGramMinor2x2_symm_entry B),
    fun _ hμ ↦ le_dominantEigenvalue2x2_of_det_eq_zero (trailingGramMinor2x2_symm_entry B) hμ⟩

/-- First-column shift ratio `r₁ := (B 0 1 * B 0 0) / (B 0 0 ^ 2 - s)` of `Bᵀ * B - s • 1`. -/
noncomputable def firstShiftRatio {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (s : ℝ) : ℝ :=
  if h : 0 < m ∧ 1 < n then
    (B ⟨0, h.1⟩ ⟨1, h.2⟩ * B ⟨0, h.1⟩ ⟨0, by omega⟩) / (B ⟨0, h.1⟩ ⟨0, by omega⟩ ^ 2 - s) else 0
/-- Explicit formula for `firstShiftRatio` when `2 ≤ n ≤ m`. -/
theorem firstShiftRatio_of_dims {m n : ℕ} (hn2 : 2 ≤ n) (hnm : n ≤ m)
    (B : Matrix (Fin m) (Fin n) ℝ) (s : ℝ) : firstShiftRatio B s =
      (B ⟨0, by omega⟩ ⟨1, by omega⟩ * B ⟨0, by omega⟩ ⟨0, by omega⟩) /
        (B ⟨0, by omega⟩ ⟨0, by omega⟩ ^ 2 - s) := by
  simp [firstShiftRatio, show 0 < m by omega, show 1 < n by omega]

/-- First column of `Bᵀ * B - s • 1` when `B` is upper bidiagonal (`2 ≤ n ≤ m`). -/
theorem transpose_mul_self_sub_shift_col_zero {m n : ℕ} (hn2 : 2 ≤ n) (hnm : n ≤ m)
    {B : Matrix (Fin m) (Fin n) ℝ} (hB : B.IsUpperBidiagonal) (s : ℝ) (i : Fin n) :
    (Bᵀ * B - s • (1 : Matrix (Fin n) (Fin n) ℝ)) i ⟨0, by omega⟩ =
      if (i : ℕ) = 0 then B ⟨0, by omega⟩ ⟨0, by omega⟩ ^ 2 - s
      else if (i : ℕ) = 1 then B ⟨0, by omega⟩ ⟨0, by omega⟩ * B ⟨0, by omega⟩ ⟨1, by omega⟩
      else 0 := by
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  let r₀ : Fin m := ⟨0, by omega⟩
  rw [Finset.sum_eq_single r₀ (fun r _ hr ↦ by
      have hval : (r : ℕ) ≠ 0 := fun e ↦ hr (Fin.ext e)
      rw [Matrix.transpose_apply, hB r ⟨0, by omega⟩ ⟨by dsimp; omega, by dsimp; omega⟩, mul_zero])
    (fun hc ↦ absurd (Finset.mem_univ r₀) hc), Matrix.transpose_apply]
  by_cases hi0 : (i : ℕ) = 0
  · rw [Fin.ext hi0 (b := ⟨0, by omega⟩)]; simp [r₀, sq]
  · have hine : i ≠ ⟨0, by omega⟩ := fun e ↦ hi0 (congrArg Fin.val e)
    by_cases hi1 : (i : ℕ) = 1
    · rw [Fin.ext hi1 (b := ⟨1, by omega⟩)]; simp [r₀]; ring
    · simp only [hi0, hi1, ↓reduceIte, hine, mul_zero, sub_zero]
      rw [hB r₀ i ⟨by dsimp [r₀]; omega, by dsimp [r₀]; omega⟩, zero_mul]

/-- `(Ĝ_{0,1}^n(firstShiftRatio B s))ᵀ` annihilates every coordinate `i ≠ 0` of column `0` of
`Bᵀ * B - s • 1` when `B` is upper bidiagonal and `B 0 0 ^ 2 ≠ s`. -/
theorem givensHat_transpose_firstShiftRatio_annihilate {m n : ℕ} (hn2 : 2 ≤ n) (hnm : n ≤ m)
    {B : Matrix (Fin m) (Fin n) ℝ} (hB : B.IsUpperBidiagonal) {s : ℝ}
    (hs : B ⟨0, by omega⟩ ⟨0, by omega⟩ ^ 2 ≠ s) :
    let c : Fin n → ℝ := fun i ↦ (Bᵀ * B - s • (1 : Matrix (Fin n) (Fin n) ℝ)) i ⟨0, by omega⟩
    let R₁ := givensHat n ⟨0, by omega⟩ ⟨1, by omega⟩ (firstShiftRatio B s)
    (R₁ᵀ *ᵥ c) ⟨1, by omega⟩ = 0 ∧ ∀ i : Fin n, i ≠ ⟨0, by omega⟩ → (R₁ᵀ *ᵥ c) i = 0 := by
  intro c R₁
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := fun e ↦ by simpa using congrArg Fin.val e
  have h_ann1 : (R₁ᵀ *ᵥ c) ⟨1, by omega⟩ = 0 := by
    dsimp only [R₁]; rw [givensHat_transpose h01, givensHat_mulVec_apply h01]
    simp only [h01.symm, ↓reduceIte, c,
      transpose_mul_self_sub_shift_col_zero hn2 hnm hB s ⟨0, by omega⟩,
      transpose_mul_self_sub_shift_col_zero hn2 hnm hB s ⟨1, by omega⟩,
      show ¬(1 : ℕ) = 0 by decide, firstShiftRatio_of_dims hn2 hnm]
    have hsub : B ⟨0, by omega⟩ ⟨0, by omega⟩ ^ 2 - s ≠ 0 := sub_ne_zero.mpr hs
    exact div_eq_zero_iff.mpr (Or.inl (by field_simp; ring))
  refine ⟨h_ann1, fun i hi0 ↦ ?_⟩; rcases eq_or_ne i ⟨1, by omega⟩ with rfl | hi1
  · exact h_ann1
  · dsimp only [R₁]; rw [givensHat_transpose h01, givensHat_mulVec_apply h01]
    simp only [hi0, hi1, ↓reduceIte]; simpa [c, show (i : ℕ) ≠ 0 from fun e ↦ hi0 (Fin.ext e),
      show (i : ℕ) ≠ 1 from fun e ↦ hi1 (Fin.ext e)] using
      transpose_mul_self_sub_shift_col_zero hn2 hnm hB s i

/-! ### 2. Golub–Kahan bulge-chasing sweep (Algorithms 4 and 7) -/

private theorem mul_givensHat_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) {c₁ c₂ : Fin n}
    (hc : c₁ ≠ c₂) (r : ℝ) (i : Fin m) (j : Fin n) :
    (M * givensHat n c₁ c₂ r) i j =
      if j = c₁ then (M i c₁ + r * M i c₂) / Real.sqrt (1 + r ^ 2)
      else if j = c₂ then (-r * M i c₁ + M i c₂) / Real.sqrt (1 + r ^ 2) else M i j := by
  have htr : (M * givensHat n c₁ c₂ r) i j = ((givensHat n c₁ c₂ r)ᵀ *ᵥ fun l ↦ M i l) j := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  rw [htr, givensHat_transpose hc, givensHat_mulVec_apply hc]
  simp only [neg_sq]; split_ifs <;> ring

private theorem givensHat_mul_apply {m n : ℕ} {r₁ r₂ : Fin m} (hr : r₁ ≠ r₂) (l : ℝ)
    (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    (givensHat m r₁ r₂ l * M) i j =
      if i = r₁ then (M r₁ j - l * M r₂ j) / Real.sqrt (1 + l ^ 2)
      else if i = r₂ then (l * M r₁ j + M r₂ j) / Real.sqrt (1 + l ^ 2) else M i j := by
  have hmv : (givensHat m r₁ r₂ l * M) i j = (givensHat m r₁ r₂ l *ᵥ fun k ↦ M k j) i := by
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hmv, givensHat_mulVec_apply hr]

/-- Left Givens rotation `Ĝ_{t, t+1}^m(-M (t + 1) t / M t t)` eliminating `(t + 1, t)`. -/
noncomputable def bulgeLeftStep {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (t : ℕ) :
    Matrix (Fin m) (Fin m) ℝ := if h : t + 1 < m ∧ t < n then
    givensHat m ⟨t, by omega⟩ ⟨t + 1, h.1⟩ (-M ⟨t + 1, h.1⟩ ⟨t, h.2⟩ / M ⟨t, by omega⟩ ⟨t, h.2⟩)
  else 1
/-- Definitional formula for `bulgeLeftStep`. -/
theorem bulgeLeftStep_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (t : ℕ) : bulgeLeftStep M t =
    if h : t + 1 < m ∧ t < n then
      givensHat m ⟨t, by omega⟩ ⟨t + 1, h.1⟩ (-M ⟨t + 1, h.1⟩ ⟨t, h.2⟩ / M ⟨t, by omega⟩ ⟨t, h.2⟩)
    else 1 := by rfl
/-- Right Givens rotation `Ĝ_{t+1, t+2}^n(D t (t + 2) / D t (t + 1))` eliminating `(t, t + 2)`. -/
noncomputable def bulgeRightStep {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℝ) (t : ℕ) :
    Matrix (Fin n) (Fin n) ℝ := if h : t < m ∧ t + 2 < n then givensHat n ⟨t + 1, by omega⟩
    ⟨t + 2, h.2⟩ (D ⟨t, h.1⟩ ⟨t + 2, h.2⟩ / D ⟨t, h.1⟩ ⟨t + 1, by omega⟩) else 1
/-- Definitional formula for `bulgeRightStep`. -/
theorem bulgeRightStep_def {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℝ) (t : ℕ) : bulgeRightStep D t =
    if h : t < m ∧ t + 2 < n then givensHat n ⟨t + 1, by omega⟩ ⟨t + 2, h.2⟩
      (D ⟨t, h.1⟩ ⟨t + 2, h.2⟩ / D ⟨t, h.1⟩ ⟨t + 1, by omega⟩) else 1 := by rfl
/-- Intermediate subdiagonal-bulge matrix sequence `\tilde{D}^{(t+1)}` (`t = 0, …, n - 2`). -/
noncomputable def bulgeChaseTildeD {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (s : ℝ) :
    ℕ → Matrix (Fin m) (Fin n) ℝ
  | 0 => B * (if h : 1 < n then givensHat n ⟨0, by omega⟩ ⟨1, h⟩ (firstShiftRatio B s) else 1)
  | t + 1 => let Dt := bulgeLeftStep (bulgeChaseTildeD B s t) t * bulgeChaseTildeD B s t
      Dt * bulgeRightStep Dt t
/-- Left Givens rotation `L^{(t+1)}` at step `t` of the Golub–Kahan sweep. -/
noncomputable def bulgeChaseL {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (s : ℝ) (t : ℕ) :
    Matrix (Fin m) (Fin m) ℝ := bulgeLeftStep (bulgeChaseTildeD B s t) t
/-- Intermediate matrix `D^{(t+1)} := L^{(t+1)} * \tilde{D}^{(t+1)}` after left elimination. -/
noncomputable def bulgeChaseD {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (s : ℝ) (t : ℕ) :
    Matrix (Fin m) (Fin n) ℝ := bulgeChaseL B s t * bulgeChaseTildeD B s t
/-- Right Givens rotation `R^{(t+1)}` at step `t` of the Golub–Kahan sweep. -/
noncomputable def bulgeChaseR {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (s : ℝ) :
    ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => if h : 1 < n then givensHat n ⟨0, by omega⟩ ⟨1, h⟩ (firstShiftRatio B s) else 1
  | t + 1 => bulgeRightStep (bulgeChaseD B s t) t
@[simp] theorem bulgeChaseTildeD_zero {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (s : ℝ) :
    bulgeChaseTildeD B s 0 = B * bulgeChaseR B s 0 := by rfl
@[simp] theorem bulgeChaseTildeD_succ {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (s : ℝ) (t : ℕ) :
    bulgeChaseTildeD B s (t + 1) = bulgeChaseD B s t * bulgeChaseR B s (t + 1) := by rfl
/-- Definitional formula for `bulgeChaseL`. -/
theorem bulgeChaseL_def {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (s : ℝ) (t : ℕ) :
    bulgeChaseL B s t = bulgeLeftStep (bulgeChaseTildeD B s t) t := by rfl
/-- Definitional formula for `bulgeChaseD`. -/
theorem bulgeChaseD_def {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (s : ℝ) (t : ℕ) :
    bulgeChaseD B s t = bulgeChaseL B s t * bulgeChaseTildeD B s t := by rfl
/-- Base-step formula for `bulgeChaseR B s 0`. -/
theorem bulgeChaseR_zero_def {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (s : ℝ) : bulgeChaseR B s 0 =
    if h : 1 < n then givensHat n ⟨0, by omega⟩ ⟨1, h⟩ (firstShiftRatio B s) else 1 := by rfl
@[simp] theorem bulgeChaseR_succ {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (s : ℝ) (t : ℕ) :
    bulgeChaseR B s (t + 1) = bulgeRightStep (bulgeChaseD B s t) t := by rfl
/-- Orthogonality of each left bulge-chasing Givens factor `bulgeChaseL B s t`. -/
theorem bulgeChaseL_mem_orthogonalGroup {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (s : ℝ) (t : ℕ) :
    bulgeChaseL B s t ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
  dsimp [bulgeChaseL, bulgeLeftStep]; split_ifs with h
  · exact givensHat_mem_orthogonalGroup
      (fun e ↦ by have hv := congrArg Fin.val e; dsimp at hv; omega) _
  · exact Submonoid.one_mem _
/-- Orthogonality of each right bulge-chasing Givens factor `bulgeChaseR B s t`. -/
theorem bulgeChaseR_mem_orthogonalGroup {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (s : ℝ) (t : ℕ) :
    bulgeChaseR B s t ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  cases t <;> dsimp [bulgeChaseR, bulgeRightStep] <;> split_ifs with h
  · exact givensHat_mem_orthogonalGroup (fun e ↦ by simpa using congrArg Fin.val e) _
  · exact Submonoid.one_mem _
  · exact givensHat_mem_orthogonalGroup
      (fun e ↦ by have hv := congrArg Fin.val e; dsimp at hv; omega) _
  · exact Submonoid.one_mem _
/-- Output matrix `D^{(n-1)}` of one full Golub–Kahan bulge-chasing sweep with shift `s`. -/
noncomputable def bulgeChaseSweep {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (s : ℝ) :
    Matrix (Fin m) (Fin n) ℝ := if 2 ≤ n then bulgeChaseD B s (n - 2) else B
/-- Definitional formula for `bulgeChaseSweep`. -/
theorem bulgeChaseSweep_def {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (s : ℝ) :
    bulgeChaseSweep B s = if 2 ≤ n then bulgeChaseD B s (n - 2) else B := by rfl
/-- Explicit sweep output `bulgeChaseD B s (n - 2)` when `2 ≤ n`. -/
theorem bulgeChaseSweep_of_two_le {m n : ℕ} (hn2 : 2 ≤ n) (B : Matrix (Fin m) (Fin n) ℝ) (s : ℝ) :
    bulgeChaseSweep B s = bulgeChaseD B s (n - 2) := by simp [bulgeChaseSweep, hn2]
/-- Digital accumulation `U * (L 0)ᵀ * ⋯ * (L (steps - 1))ᵀ` of left Givens rotations. -/
def digitalUpdateU {m : ℕ} (L : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (U : Matrix (Fin m) (Fin m) ℝ) : ℕ → Matrix (Fin m) (Fin m) ℝ
  | 0 => U | t + 1 => digitalUpdateU L U t * (L t)ᵀ
@[simp] theorem digitalUpdateU_zero {m : ℕ} (L : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (U : Matrix (Fin m) (Fin m) ℝ) : digitalUpdateU L U 0 = U := by rfl
@[simp] theorem digitalUpdateU_succ {m : ℕ} (L : ℕ → Matrix (Fin m) (Fin m) ℝ)
    (U : Matrix (Fin m) (Fin m) ℝ) (t : ℕ) :
    digitalUpdateU L U (t + 1) = digitalUpdateU L U t * (L t)ᵀ := by rfl
/-- Digital accumulation `(R (steps - 1))ᵀ * ⋯ * (R 0)ᵀ * V` of right Givens rotations. -/
def digitalUpdateV {n : ℕ} (R : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin n) ℝ) : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => V | t + 1 => (R t)ᵀ * digitalUpdateV R V t
@[simp] theorem digitalUpdateV_zero {n : ℕ} (R : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin n) ℝ) : digitalUpdateV R V 0 = V := by rfl
@[simp] theorem digitalUpdateV_succ {n : ℕ} (R : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (V : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) :
    digitalUpdateV R V (t + 1) = (R t)ᵀ * digitalUpdateV R V t := by rfl
/-- Updated left orthogonal factor `P * (L^{(1)})ᵀ * ⋯ * (L^{(n-1)})ᵀ` across one sweep. -/
noncomputable def bulgeChaseUpdateU {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (s : ℝ)
    (P : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  digitalUpdateU (bulgeChaseL B s) P (n - 1)
/-- Definitional formula for `bulgeChaseUpdateU`. -/
theorem bulgeChaseUpdateU_def {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (s : ℝ)
    (P : Matrix (Fin m) (Fin m) ℝ) :
    bulgeChaseUpdateU B s P = digitalUpdateU (bulgeChaseL B s) P (n - 1) := by rfl
/-- Updated right orthogonal factor `(R^{(n-1)})ᵀ * ⋯ * (R^{(1)})ᵀ * Q` across one sweep. -/
noncomputable def bulgeChaseUpdateV {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (s : ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  digitalUpdateV (bulgeChaseR B s) Q (n - 1)
/-- Definitional formula for `bulgeChaseUpdateV`. -/
theorem bulgeChaseUpdateV_def {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (s : ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    bulgeChaseUpdateV B s Q = digitalUpdateV (bulgeChaseR B s) Q (n - 1) := by rfl
private theorem sandwich_orth_step {m n : ℕ} (U L : Matrix (Fin m) (Fin m) ℝ)
    (M : Matrix (Fin m) (Fin n) ℝ) (R V : Matrix (Fin n) (Fin n) ℝ)
    (hL : L ∈ Matrix.orthogonalGroup (Fin m) ℝ) (hR : R ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    (U * Lᵀ) * (L * (M * R)) * (Rᵀ * V) = U * M * V := by
  calc (U * Lᵀ) * (L * (M * R)) * (Rᵀ * V) = U * (Lᵀ * L) * M * (R * Rᵀ) * V := by
        simp only [Matrix.mul_assoc]
    _ = U * M * V := by rw [transpose_mul_self_of_mem_orthogonalGroup hL,
        mul_transpose_self_of_mem_orthogonalGroup hR, Matrix.mul_one, Matrix.mul_one]

/-- Unconditional orthogonal similarity of the Golub–Kahan bulge-chasing sweep. -/
theorem bulgeChaseSweep_orth_and_reconstruct {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℝ}
    {P : Matrix (Fin m) (Fin m) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ} (s : ℝ)
    (hP : P ∈ Matrix.orthogonalGroup (Fin m) ℝ) (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hA : A = P * B * Q) :
    bulgeChaseUpdateU B s P ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧
      bulgeChaseUpdateV B s Q ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      bulgeChaseUpdateU B s P * bulgeChaseSweep B s * bulgeChaseUpdateV B s Q = A := by
  have hU : ∀ k, digitalUpdateU (bulgeChaseL B s) P k ∈ Matrix.orthogonalGroup (Fin m) ℝ :=
    Nat.rec hP fun t ih ↦ Submonoid.mul_mem _ ih
      (transpose_mem_orthogonalGroup (bulgeChaseL_mem_orthogonalGroup B s t))
  have hV : ∀ k, digitalUpdateV (bulgeChaseR B s) Q k ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
    Nat.rec hQ fun t ih ↦ Submonoid.mul_mem _
      (transpose_mem_orthogonalGroup (bulgeChaseR_mem_orthogonalGroup B s t)) ih
  have hrec : ∀ t, digitalUpdateU (bulgeChaseL B s) P (t + 1) * bulgeChaseD B s t *
      digitalUpdateV (bulgeChaseR B s) Q (t + 1) = P * B * Q :=
    Nat.rec (sandwich_orth_step P _ B _ Q (bulgeChaseL_mem_orthogonalGroup B s 0)
        (bulgeChaseR_mem_orthogonalGroup B s 0)) fun t ih ↦
      (sandwich_orth_step _ _ (bulgeChaseD B s t) _ _ (bulgeChaseL_mem_orthogonalGroup B s (t + 1))
        (bulgeChaseR_mem_orthogonalGroup B s (t + 1))).trans ih
  refine ⟨hU (n - 1), hV (n - 1), ?_⟩; subst hA; by_cases hn2 : 2 ≤ n
  · rw [bulgeChaseUpdateU_def, bulgeChaseUpdateV_def, bulgeChaseSweep_of_two_le hn2,
      show n - 1 = (n - 2) + 1 by omega]; exact hrec (n - 2)
  · simp [bulgeChaseUpdateU_def, bulgeChaseUpdateV_def, bulgeChaseSweep_def, hn2,
      show n - 1 = 0 by omega]

/-- Nonzero-pivot validity condition across a Golub–Kahan bulge-chasing sweep. -/
def BulgeChaseValidPivots {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (s : ℝ) : Prop :=
  (∀ t, (ht : t + 1 < n ∧ t + 1 < m) → bulgeChaseTildeD B s t ⟨t + 1, ht.2⟩ ⟨t, by omega⟩ ≠ 0 →
      bulgeChaseTildeD B s t ⟨t, by omega⟩ ⟨t, by omega⟩ ≠ 0) ∧
  (∀ t, (ht : t + 2 < n ∧ t < m) → bulgeChaseD B s t ⟨t, ht.2⟩ ⟨t + 2, ht.1⟩ ≠ 0 →
      bulgeChaseD B s t ⟨t, ht.2⟩ ⟨t + 1, by omega⟩ ≠ 0)
private def HasSubBulge {m n : ℕ} (t : ℕ) (M : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ (i : Fin m) (j : Fin n),
    (j : ℕ) ≠ (i : ℕ) ∧ (j : ℕ) ≠ (i : ℕ) + 1 ∧ ¬((i : ℕ) = t + 1 ∧ (j : ℕ) = t) → M i j = 0
private def HasSuperBulge {m n : ℕ} (t : ℕ) (M : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ (i : Fin m) (j : Fin n),
    (j : ℕ) ≠ (i : ℕ) ∧ (j : ℕ) ≠ (i : ℕ) + 1 ∧ ¬((i : ℕ) = t ∧ (j : ℕ) = t + 2) → M i j = 0
private theorem hasSubBulge_zero {m n : ℕ} (hn2 : 2 ≤ n) {B : Matrix (Fin m) (Fin n) ℝ}
    (hB : B.IsUpperBidiagonal) (s : ℝ) : HasSubBulge 0 (bulgeChaseTildeD B s 0) := by
  let c₀ : Fin n := ⟨0, by omega⟩; let c₁ : Fin n := ⟨1, by omega⟩
  have hvc0 : (c₀ : ℕ) = 0 := rfl; have hvc1 : (c₁ : ℕ) = 1 := rfl; have hc01 : c₀ ≠ c₁ := by omega
  intro i j ⟨hji, hji1, hnb⟩
  rw [bulgeChaseTildeD_zero, show bulgeChaseR B s 0 = givensHat n c₀ c₁ (firstShiftRatio B s) by
    simp [bulgeChaseR_zero_def, show 1 < n by omega, c₀, c₁], mul_givensHat_apply B hc01]
  rcases eq_or_ne j c₀ with rfl | hj0
  · simp [hB i c₀ ⟨by omega, by omega⟩, hB i c₁ ⟨by omega, by omega⟩]
  · rcases eq_or_ne j c₁ with rfl | hj1
    · simp [hj0, hB i c₀ ⟨by omega, by omega⟩, hB i c₁ ⟨by omega, by omega⟩]
    · simp only [hj0, hj1, ↓reduceIte]; exact hB i j ⟨hji, hji1⟩
private theorem hasSuperBulge_of_leftStep {m n : ℕ} {t : ℕ} (htm : t + 1 < m) (htn : t < n)
    {M : Matrix (Fin m) (Fin n) ℝ} (hM : HasSubBulge t M)
    (hpiv : M ⟨t + 1, htm⟩ ⟨t, htn⟩ ≠ 0 → M ⟨t, by omega⟩ ⟨t, htn⟩ ≠ 0) :
    HasSuperBulge t (bulgeLeftStep M t * M) := by
  let r₁ : Fin m := ⟨t, by omega⟩; let r₂ : Fin m := ⟨t + 1, htm⟩; let c₀ : Fin n := ⟨t, htn⟩
  have hvr1 : (r₁ : ℕ) = t := rfl; have hvr2 : (r₂ : ℕ) = t + 1 := rfl
  have hvc0 : (c₀ : ℕ) = t := rfl; have hr12 : r₁ ≠ r₂ := by omega
  intro i j ⟨hji, hji1, hnb⟩; rw [show bulgeLeftStep M t = givensHat m r₁ r₂ (-M r₂ c₀ / M r₁ c₀) by
    simp [bulgeLeftStep_def, htm, htn, r₁, r₂, c₀], givensHat_mul_apply hr12]
  rcases eq_or_ne i r₁ with rfl | hi1
  · simp [hM r₁ j ⟨by omega, by omega, by omega⟩, hM r₂ j ⟨by omega, by omega, by omega⟩]
  · rcases eq_or_ne i r₂ with rfl | hi2
    · simp only [hi1, ↓reduceIte]; rcases eq_or_ne j c₀ with rfl | hjc
      · by_cases hb0 : M r₂ c₀ = 0
        · simp [hb0]
        · have hp : M r₁ c₀ ≠ 0 := hpiv hb0
          exact div_eq_zero_iff.mpr (Or.inl (by field_simp; ring))
      · have hjt : (j : ℕ) ≠ t := fun e ↦ hjc (Fin.ext e)
        simp [hM r₁ j ⟨by omega, by omega, by omega⟩, hM r₂ j ⟨by omega, by omega, by omega⟩]
    · simp only [hi1, hi2, ↓reduceIte]; exact hM i j ⟨hji, hji1, fun h ↦ hi2 (Fin.ext h.1)⟩
private theorem hasSubBulge_of_rightStep {m n : ℕ} {t : ℕ} (htm : t < m) (htn : t + 2 < n)
    {D : Matrix (Fin m) (Fin n) ℝ} (hD : HasSuperBulge t D)
    (hpiv : D ⟨t, htm⟩ ⟨t + 2, htn⟩ ≠ 0 → D ⟨t, htm⟩ ⟨t + 1, by omega⟩ ≠ 0) :
    HasSubBulge (t + 1) (D * bulgeRightStep D t) := by
  let r₀ : Fin m := ⟨t, htm⟩; let c₁ : Fin n := ⟨t + 1, by omega⟩; let c₂ : Fin n := ⟨t + 2, htn⟩
  have hvr0 : (r₀ : ℕ) = t := rfl; have hvc1 : (c₁ : ℕ) = t + 1 := rfl
  have hvc2 : (c₂ : ℕ) = t + 2 := rfl; have hc12 : c₁ ≠ c₂ := by omega
  intro i j ⟨hji, hji1, hnb⟩; rw [show bulgeRightStep D t = givensHat n c₁ c₂ (D r₀ c₂ / D r₀ c₁) by
    simp [bulgeRightStep_def, htm, htn, r₀, c₁, c₂], mul_givensHat_apply D hc12]
  rcases eq_or_ne j c₁ with rfl | hj1
  · simp [hD i c₁ ⟨by omega, by omega, by omega⟩, hD i c₂ ⟨by omega, by omega, by omega⟩]
  · rcases eq_or_ne j c₂ with rfl | hj2
    · simp only [hj1, ↓reduceIte]; rcases eq_or_ne i r₀ with rfl | hir
      · by_cases hb0 : D r₀ c₂ = 0
        · simp [hb0]
        · have hp : D r₀ c₁ ≠ 0 := hpiv hb0
          exact div_eq_zero_iff.mpr (Or.inl (by field_simp; ring))
      · have hit : (i : ℕ) ≠ t := fun e ↦ hir (Fin.ext e)
        simp [hD i c₁ ⟨by omega, by omega, by omega⟩, hD i c₂ ⟨by omega, by omega, by omega⟩]
    · simp only [hj1, hj2, ↓reduceIte]; exact hD i j ⟨hji, hji1, fun h ↦ hj2 (Fin.ext h.2)⟩

/-- Restoration of upper bidiagonality across a full Golub–Kahan sweep under valid pivots. -/
theorem bulgeChaseSweep_isUpperBidiagonal {m n : ℕ} (hn2 : 2 ≤ n) (hnm : n ≤ m)
    {B : Matrix (Fin m) (Fin n) ℝ} (hB : B.IsUpperBidiagonal) {s : ℝ}
    (hpiv : BulgeChaseValidPivots B s) : (bulgeChaseSweep B s).IsUpperBidiagonal := by
  have hbulge : ∀ t, t + 1 < n →
      HasSubBulge t (bulgeChaseTildeD B s t) ∧ HasSuperBulge t (bulgeChaseD B s t) :=
    Nat.rec (fun ht ↦ let hsub := hasSubBulge_zero hn2 hB s
        ⟨hsub, hasSuperBulge_of_leftStep (by omega) (by omega) hsub (hpiv.1 0 ⟨ht, by omega⟩)⟩)
      fun t ih ht ↦
        let hsub :=
          hasSubBulge_of_rightStep (by omega) ht (ih (by omega)).2 (hpiv.2 t ⟨ht, by omega⟩)
        ⟨hsub, hasSuperBulge_of_leftStep (by omega) (by omega) hsub (hpiv.1 (t + 1) ⟨ht, by omega⟩)⟩
  rw [bulgeChaseSweep_of_two_le hn2]; have hsup := (hbulge (n - 2) (by omega)).2
  exact fun i j ⟨hji, hji1⟩ ↦ hsup i j ⟨hji, hji1, fun ⟨_, hj⟩ ↦ by omega⟩

/-! ### 3. Full GRK-SVD / hybrid GRK-SVD H pipelines and stopping bounds -/

/-- Passing `P` column-wise through `ocFlippedCascade (R ·)ᵀ` equals `digitalUpdateV R P`. -/
theorem ocFlippedCascade_transpose_mul_eq_digitalUpdateV {n : ℕ}
    (R : ℕ → Matrix (Fin n) (Fin n) ℝ) (P : Matrix (Fin n) (Fin n) ℝ) (steps : ℕ) :
    ocFlippedCascade (fun t ↦ (R t)ᵀ) steps * P = digitalUpdateV R P steps := by
  induction steps with | zero => simp | succ t ih => simp [Matrix.mul_assoc, ih]
/-- Passing `Qᵀ` through `ocFlippedCascade L` and transposing equals `digitalUpdateU L Q`. -/
theorem ocPassTranspose_ocFlippedCascade_eq_digitalUpdateU {m : ℕ}
    (L : ℕ → Matrix (Fin m) (Fin m) ℝ) (Q : Matrix (Fin m) (Fin m) ℝ) (steps : ℕ) :
    (ocFlippedCascade L steps * Qᵀ)ᵀ = digitalUpdateU L Q steps := by
  rw [ocPassTranspose]; induction steps with
  | zero => simp
  | succ t ih =>
    rw [ocFlippedCascade_succ, Matrix.transpose_mul, ← Matrix.mul_assoc, ih, digitalUpdateU_succ]
/-- Hybrid GRK-SVD H right singular-vector update equivalence. -/
theorem hybridGRKUpdateV_eq_bulgeChaseUpdateV {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (s : ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) :
    ocFlippedCascade (fun t ↦ (bulgeChaseR B s t)ᵀ) (n - 1) * P = bulgeChaseUpdateV B s P :=
  ocFlippedCascade_transpose_mul_eq_digitalUpdateV (bulgeChaseR B s) P (n - 1)
/-- Repaired hybrid GRK-SVD H left singular-vector update equivalence. -/
theorem hybridGRKUpdateU_eq_bulgeChaseUpdateU {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (s : ℝ)
    (Q : Matrix (Fin m) (Fin m) ℝ) :
    (ocFlippedCascade (bulgeChaseL B s) (n - 1) * Qᵀ)ᵀ = bulgeChaseUpdateU B s Q :=
  ocPassTranspose_ocFlippedCascade_eq_digitalUpdateU (bulgeChaseL B s) Q (n - 1)
/-- One sweep of repaired Hybrid GRK-SVD H preserves orthogonality and `A = Q * B * P`. -/
theorem hybridGRKSweep_orth_and_reconstruct {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℝ}
    {Q : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ} (s : ℝ)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin m) ℝ) (hP : P ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hA : A = Q * B * P) :
    let Q_tilde := (ocFlippedCascade (bulgeChaseL B s) (n - 1) * Qᵀ)ᵀ
    let P_tilde := ocFlippedCascade (fun t ↦ (bulgeChaseR B s t)ᵀ) (n - 1) * P
    Q_tilde ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧ P_tilde ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      Q_tilde * bulgeChaseSweep B s * P_tilde = A := by
  dsimp only; rw [hybridGRKUpdateU_eq_bulgeChaseUpdateU, hybridGRKUpdateV_eq_bulgeChaseUpdateV]
  exact bulgeChaseSweep_orth_and_reconstruct s hQ hP hA

/-- Single-step digital Golub–Kahan sweep with recursive superdiagonal block decoupling: if
`findDecoupleSplit B = some p`, sweeps `topLeftBlock p B` and `bottomRightBlock p B`
independently; otherwise runs `bulgeChaseSweep B (algGRKShift B)`. -/
noncomputable def grkSweepStepDigital {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) :
    BidiagResult m n :=
  match findDecoupleSplit B with
  | some p =>
      if hp : 1 ≤ p ∧ p < n then
        have _hlt1 : p < n := hp.2
        have _hlt2 : n - p < n := by omega
        let r₁ := grkSweepStepDigital (topLeftBlock p B)
        let r₂ := grkSweepStepDigital (bottomRightBlock p B)
        ⟨blockDiagRect m m p r₁.P r₂.P,
         blockDiagRect m n p r₁.B r₂.B,
         blockDiagRect n n p r₁.Q r₂.Q⟩
      else ⟨1, B, 1⟩
  | none =>
      let s := algGRKShift B
      ⟨bulgeChaseUpdateU B s 1, bulgeChaseSweep B s, bulgeChaseUpdateV B s 1⟩
termination_by n

/-- Single-step hybrid photonic Golub–Kahan sweep with recursive superdiagonal block decoupling,
using `ocFlippedCascade` on each unreduced block. -/
noncomputable def grkSweepStepHybrid {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) :
    BidiagResult m n :=
  match findDecoupleSplit B with
  | some p =>
      if hp : 1 ≤ p ∧ p < n then
        have _hlt1 : p < n := hp.2
        have _hlt2 : n - p < n := by omega
        let r₁ := grkSweepStepHybrid (topLeftBlock p B)
        let r₂ := grkSweepStepHybrid (bottomRightBlock p B)
        ⟨blockDiagRect m m p r₁.P r₂.P,
         blockDiagRect m n p r₁.B r₂.B,
         blockDiagRect n n p r₁.Q r₂.Q⟩
      else ⟨1, B, 1⟩
  | none =>
      let s := algGRKShift B
      ⟨(ocFlippedCascade (bulgeChaseL B s) (n - 1))ᵀ, bulgeChaseSweep B s,
       ocFlippedCascade (fun t ↦ (bulgeChaseR B s t)ᵀ) (n - 1)⟩
termination_by n

/-- Hybrid single-step sweep agrees identically with digital single-step sweep on every matrix. -/
theorem grkSweepStepHybrid_eq_grkSweepStepDigital {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) :
    grkSweepStepHybrid B = grkSweepStepDigital B := by
  induction n using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    rw [grkSweepStepHybrid, grkSweepStepDigital]
    cases hsplit : findDecoupleSplit B with
    | some p =>
      have hp := findDecoupleSplit_spec hsplit
      have hcond : 1 ≤ p ∧ p < n := ⟨hp.1, hp.2.1⟩
      dsimp only
      rw [dite_eq_left hcond, dite_eq_left hcond]
      have ih1 := ih p hp.2.1 (topLeftBlock p B)
      have ih2 := ih (n - p) (by omega) (bottomRightBlock p B)
      rw [ih1, ih2]
    | none =>
      dsimp only
      have hU := hybridGRKUpdateU_eq_bulgeChaseUpdateU B (algGRKShift B) 1
      have hV := hybridGRKUpdateV_eq_bulgeChaseUpdateV B (algGRKShift B) 1
      simp only [Matrix.transpose_one, Matrix.mul_one] at hU hV
      rw [hU, hV]

/-- When `findDecoupleSplit B = none`, `grkSweepStepDigital B` performs a single full-matrix
`bulgeChaseSweep B (algGRKShift B)`. -/
theorem grkSweepStepDigital_of_findDecoupleSplit_none {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℝ}
    (hnone : findDecoupleSplit B = none) :
    grkSweepStepDigital B =
      ⟨bulgeChaseUpdateU B (algGRKShift B) 1, bulgeChaseSweep B (algGRKShift B),
       bulgeChaseUpdateV B (algGRKShift B) 1⟩ := by
  rw [grkSweepStepDigital, hnone]

/-- Unconditional orthogonality and reconstruction `P * B' * Q = B` for `grkSweepStepDigital`. -/
theorem grkSweepStepDigital_orth_and_reconstruct {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) :
    let res := grkSweepStepDigital B
    res.P ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧
      res.Q ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      res.P * res.B * res.Q = B := by
  induction n using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    rw [grkSweepStepDigital]
    cases hsplit : findDecoupleSplit B with
    | some p =>
      have hp := findDecoupleSplit_spec hsplit
      have hcond : 1 ≤ p ∧ p < n := ⟨hp.1, hp.2.1⟩
      dsimp only
      rw [dite_eq_left hcond]
      have ih1 := ih p hp.2.1 (topLeftBlock p B)
      have ih2 := ih (n - p) (by omega) (bottomRightBlock p B)
      dsimp only
      refine ⟨blockDiagRect_mem_orthogonalGroup hp.2.2.1 ih1.1 ih2.1,
        blockDiagRect_mem_orthogonalGroup hp.2.1.le ih1.2.1 ih2.2.1, ?_⟩
      rw [blockDiagRect_mul hp.2.2.1 hp.2.2.1 hp.2.1.le,
        blockDiagRect_mul hp.2.2.1 hp.2.1.le hp.2.1.le,
        ih1.2.2, ih2.2.2, blockDiagRect_topLeft_bottomRight hp.2.2.1 hp.2.1.le hp.2.2.2]
    | none =>
      exact bulgeChaseSweep_orth_and_reconstruct (A := B) (B := B) (algGRKShift B)
        (Submonoid.one_mem _) (Submonoid.one_mem _) (by simp)

/-- Recursive nonzero-pivot condition across decoupled upper-bidiagonal blocks for one GRK
sweep step. -/
noncomputable def BulgeChaseBlockValidPivots {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  match findDecoupleSplit B with
  | some p =>
      if hp : 1 ≤ p ∧ p < n then
        have _hlt1 : p < n := hp.2
        have _hlt2 : n - p < n := by omega
        BulgeChaseBlockValidPivots (topLeftBlock p B) ∧
          BulgeChaseBlockValidPivots (bottomRightBlock p B)
      else True
  | none => 2 ≤ n → BulgeChaseValidPivots B (algGRKShift B)
termination_by n

/-- When `findDecoupleSplit B = none`, `BulgeChaseBlockValidPivots B` reduces to
`2 ≤ n → BulgeChaseValidPivots B (algGRKShift B)`. -/
theorem bulgeChaseBlockValidPivots_of_findDecoupleSplit_none {m n : ℕ}
    {B : Matrix (Fin m) (Fin n) ℝ} (hnone : findDecoupleSplit B = none)
    (hpiv : 2 ≤ n → BulgeChaseValidPivots B (algGRKShift B)) :
    BulgeChaseBlockValidPivots B := by
  rw [BulgeChaseBlockValidPivots, hnone]
  exact hpiv

/-- When every superdiagonal entry `(q, q + 1)` (`q + 1 < n`) of `B` is nonzero (`n ≤ m`),
`2 ≤ n → BulgeChaseValidPivots B (algGRKShift B)` implies `BulgeChaseBlockValidPivots B`. -/
theorem bulgeChaseBlockValidPivots_of_superdiag_ne_zero {m n : ℕ} (hnm : n ≤ m)
    {B : Matrix (Fin m) (Fin n) ℝ}
    (hsup : ∀ q : ℕ, (hq : q + 1 < n) → B ⟨q, by omega⟩ ⟨q + 1, hq⟩ ≠ 0)
    (hpiv : 2 ≤ n → BulgeChaseValidPivots B (algGRKShift B)) :
    BulgeChaseBlockValidPivots B :=
  bulgeChaseBlockValidPivots_of_findDecoupleSplit_none
    (findDecoupleSplit_eq_none_of_superdiag_ne_zero hnm hsup) hpiv

/-- Upper-bidiagonal invariance of `grkSweepStepDigital` under `BulgeChaseBlockValidPivots`. -/
theorem grkSweepStepDigital_isUpperBidiagonal {m n : ℕ} (hnm : n ≤ m)
    {B : Matrix (Fin m) (Fin n) ℝ} (hB : B.IsUpperBidiagonal)
    (hpiv : BulgeChaseBlockValidPivots B) :
    (grkSweepStepDigital B).B.IsUpperBidiagonal := by
  induction n using Nat.strong_induction_on generalizing m with
  | ind n ih =>
    rw [grkSweepStepDigital]
    rw [BulgeChaseBlockValidPivots] at hpiv
    cases hsplit : findDecoupleSplit B with
    | some p =>
      have hp := findDecoupleSplit_spec hsplit
      have hcond : 1 ≤ p ∧ p < n := ⟨hp.1, hp.2.1⟩
      rw [hsplit] at hpiv
      dsimp only at hpiv ⊢
      rw [dite_eq_left hcond] at hpiv ⊢
      have ih1 := ih p hp.2.1 le_rfl (isUpperBidiagonal_topLeftBlock hB) hpiv.1
      have ih2 := ih (n - p) (by omega) (Nat.sub_le_sub_right hnm p)
        (isUpperBidiagonal_bottomRightBlock hB) hpiv.2
      exact isUpperBidiagonal_blockDiagRect ih1 ih2
    | none =>
      rw [hsplit] at hpiv
      by_cases hn2 : 2 ≤ n
      · exact bulgeChaseSweep_isUpperBidiagonal hn2 hnm hB (hpiv hn2)
      · dsimp only; rw [bulgeChaseSweep_def, ite_eq_right hn2]; exact hB

/-- Multi-sweep digital Golub–Kahan iteration integrating superdiagonal block decoupling
(`grkSweepStepDigital`) and Golub–Reinsch zero-diagonal Givens deflation (`deflateZeroDiag`). -/
noncomputable def grkDigitalSweeps {m n : ℕ} (init : BidiagResult m n) : ℕ → BidiagResult m n
  | 0 => init
  | k + 1 =>
      let st := grkDigitalSweeps init k
      let step := grkSweepStepDigital st.B
      deflateZeroDiag ⟨st.P * step.P, step.B, step.Q * st.Q⟩

/-- Multi-sweep hybrid photonic Golub–Kahan iteration integrating flipped optical-chip cascades
(`grkSweepStepHybrid` via `ocPassTranspose`) and Golub–Reinsch zero-diagonal deflation
(`deflateZeroDiag`). -/
noncomputable def grkHybridSweeps {m n : ℕ} (init : BidiagResult m n) : ℕ → BidiagResult m n
  | 0 => init
  | k + 1 =>
      let st := grkHybridSweeps init k
      let step := grkSweepStepHybrid st.B
      deflateZeroDiag ⟨(step.Pᵀ * st.Pᵀ)ᵀ, step.B, step.Q * st.Q⟩

/-- Full digital GRK-SVD sequence initialized from `algGRKBidiag A`. -/
noncomputable def algGRKSVDSeq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℕ → BidiagResult m n :=
  grkDigitalSweeps (algGRKBidiag A)

/-- Full hybrid photonic GRK-SVD H sequence initialized from `algPhotonicBidiag A`. -/
noncomputable def algPhotonicGRKSVDSeq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ℕ → BidiagResult m n := grkHybridSweeps (algPhotonicBidiag A)

@[simp] theorem grkHybridSweeps_zero {m n : ℕ} (init : BidiagResult m n) :
    grkHybridSweeps init 0 = init := by rfl

@[simp] theorem grkDigitalSweeps_zero {m n : ℕ} (init : BidiagResult m n) :
    grkDigitalSweeps init 0 = init := by rfl

/-- Hybrid optical-chip GRK-SVD sweeps agree identically at every step `k` with digital
bulge-chasing sweeps from the same initial bidiagonal factorization. -/
theorem grkHybridSweeps_eq_grkDigitalSweeps {m n : ℕ} (init : BidiagResult m n) (k : ℕ) :
    grkHybridSweeps init k = grkDigitalSweeps init k := by
  cases init
  induction k with | zero => rfl | succ k ih =>
    simp only [grkHybridSweeps, grkDigitalSweeps, ih, grkSweepStepHybrid_eq_grkSweepStepDigital,
      Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Unconditional orthogonality, exact reconstruction `P * B * Q = A`, and singular-value
preservation across all sweeps of digital GRK-SVD. -/
theorem algGRKSVDSeq_orth_and_reconstruct {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    let st := algGRKSVDSeq A k
    st.P ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧ st.Q ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      st.P * st.B * st.Q = A ∧ st.B.singularValue = A.singularValue := by
  have hinv : ∀ k, (algGRKSVDSeq A k).P ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧
      (algGRKSVDSeq A k).Q ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      (algGRKSVDSeq A k).P * (algGRKSVDSeq A k).B * (algGRKSVDSeq A k).Q = A := by
    intro k; induction k with
    | zero => exact ⟨algGRKBidiag_P_mem_orthogonalGroup A, algGRKBidiag_Q_mem_orthogonalGroup A,
        algGRKBidiag_reconstruct A⟩
    | succ k ih =>
      have hstep := grkSweepStepDigital_orth_and_reconstruct (algGRKSVDSeq A k).B
      refine deflateZeroDiag_orth_and_reconstruct (Submonoid.mul_mem _ ih.1 hstep.1)
        (Submonoid.mul_mem _ hstep.2.1 ih.2.1) ?_
      dsimp only
      calc ((algGRKSVDSeq A k).P * (grkSweepStepDigital (algGRKSVDSeq A k).B).P) *
            (grkSweepStepDigital (algGRKSVDSeq A k).B).B *
            ((grkSweepStepDigital (algGRKSVDSeq A k).B).Q * (algGRKSVDSeq A k).Q)
          = (algGRKSVDSeq A k).P *
              ((grkSweepStepDigital (algGRKSVDSeq A k).B).P *
                (grkSweepStepDigital (algGRKSVDSeq A k).B).B *
                (grkSweepStepDigital (algGRKSVDSeq A k).B).Q) *
              (algGRKSVDSeq A k).Q := by simp only [Matrix.mul_assoc]
        _ = A := by rw [hstep.2.2, ih.2.2]
  exact ⟨(hinv k).1, (hinv k).2.1, (hinv k).2.2,
    singularValue_eq_of_orthogonal_mul (hinv k).1 (hinv k).2.1 (hinv k).2.2⟩

/-- Unconditional orthogonality, exact reconstruction `P * B * Q = A`, and singular-value
preservation across all sweeps of hybrid photonic GRK-SVD H. -/
theorem algPhotonicGRKSVDSeq_orth_and_reconstruct {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (k : ℕ) : let st := algPhotonicGRKSVDSeq A k
    st.P ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧ st.Q ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      st.P * st.B * st.Q = A ∧ st.B.singularValue = A.singularValue := by
  have hinv : ∀ k, (algPhotonicGRKSVDSeq A k).P ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧
      (algPhotonicGRKSVDSeq A k).Q ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      (algPhotonicGRKSVDSeq A k).P * (algPhotonicGRKSVDSeq A k).B *
        (algPhotonicGRKSVDSeq A k).Q = A := by
    intro k; induction k with
    | zero => exact ⟨algPhotonicBidiag_P_mem_orthogonalGroup A,
        algPhotonicBidiag_Q_mem_orthogonalGroup A, algPhotonicBidiag_reconstruct A⟩
    | succ k ih =>
      dsimp only [algPhotonicGRKSVDSeq, grkHybridSweeps]
      rw [grkSweepStepHybrid_eq_grkSweepStepDigital, ocPassTranspose]
      have hstep := grkSweepStepDigital_orth_and_reconstruct (algPhotonicGRKSVDSeq A k).B
      refine deflateZeroDiag_orth_and_reconstruct (Submonoid.mul_mem _ ih.1 hstep.1)
        (Submonoid.mul_mem _ hstep.2.1 ih.2.1) ?_
      dsimp only
      calc ((algPhotonicGRKSVDSeq A k).P *
              (grkSweepStepDigital (algPhotonicGRKSVDSeq A k).B).P) *
            (grkSweepStepDigital (algPhotonicGRKSVDSeq A k).B).B *
            ((grkSweepStepDigital (algPhotonicGRKSVDSeq A k).B).Q *
              (algPhotonicGRKSVDSeq A k).Q)
          = (algPhotonicGRKSVDSeq A k).P *
              ((grkSweepStepDigital (algPhotonicGRKSVDSeq A k).B).P *
                (grkSweepStepDigital (algPhotonicGRKSVDSeq A k).B).B *
                (grkSweepStepDigital (algPhotonicGRKSVDSeq A k).B).Q) *
              (algPhotonicGRKSVDSeq A k).Q := by simp only [Matrix.mul_assoc]
        _ = A := by rw [hstep.2.2, ih.2.2]
  exact ⟨(hinv k).1, (hinv k).2.1, (hinv k).2.2,
    singularValue_eq_of_orthogonal_mul (hinv k).1 (hinv k).2.1 (hinv k).2.2⟩

/-- Upper-bidiagonal invariance across `k` sweeps of digital GRK-SVD (`n ≤ m`) under nonzero
block sweep pivots. -/
theorem algGRKSVDSeq_isUpperBidiagonal {m n : ℕ} (hnm : n ≤ m) (A : Matrix (Fin m) (Fin n) ℝ)
    (k : ℕ) (hpiv : ∀ j < k, BulgeChaseBlockValidPivots (algGRKSVDSeq A j).B) :
    (algGRKSVDSeq A k).B.IsUpperBidiagonal := by
  induction k with
  | zero => exact algGRKBidiag_isUpperBidiagonal A
  | succ k ih =>
    have hkB := ih (fun j hj ↦ hpiv j (Nat.lt_succ_of_lt hj))
    exact deflateZeroDiag_isUpperBidiagonal hnm
      (grkSweepStepDigital_isUpperBidiagonal hnm hkB (hpiv k (Nat.lt_succ_self k)))

/-- Upper-bidiagonal invariance across `k` sweeps of hybrid photonic GRK-SVD H (`n ≤ m`) under
valid bidiagonalization and block sweep pivots. -/
theorem algPhotonicGRKSVDSeq_isUpperBidiagonal {m n : ℕ} (hnm : n ≤ m)
    {A : Matrix (Fin m) (Fin n) ℝ} (hbid : PhotonicBidiagValidPivots A) (k : ℕ)
    (hpiv : ∀ j < k, BulgeChaseBlockValidPivots (algPhotonicGRKSVDSeq A j).B) :
    (algPhotonicGRKSVDSeq A k).B.IsUpperBidiagonal := by
  induction k with
  | zero => exact algPhotonicBidiag_isUpperBidiagonal hbid
  | succ k ih =>
    have hkB := ih (fun j hj ↦ hpiv j (Nat.lt_succ_of_lt hj))
    dsimp only [algPhotonicGRKSVDSeq, grkHybridSweeps]
    rw [grkSweepStepHybrid_eq_grkSweepStepDigital, ocPassTranspose]
    exact deflateZeroDiag_isUpperBidiagonal hnm
      (grkSweepStepDigital_isUpperBidiagonal hnm hkB (hpiv k (Nat.lt_succ_self k)))
/-- Dimension-free off-diagonal truncation bound for upper-bidiagonal matrices. -/
theorem isUpperBidiagonal_spectralNorm_sub_diagPart_le {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℝ}
    (hB : B.IsUpperBidiagonal) : (B - diagPart B).spectralNorm ≤ offDiagMaxNorm B := by
  let E := B - diagPart B; let M := offDiagMaxNorm B; have hM0 : 0 ≤ M := offDiagMaxNorm_nonneg B
  have hsupp : ∀ (i : Fin m) (j : Fin n), (j : ℕ) ≠ (i : ℕ) + 1 → E i j = 0 := fun i j hj1 ↦ by
    by_cases hji : (j : ℕ) = (i : ℕ) <;> simp [E, hji, Ne.symm, hB i j, hj1]
  rw [Matrix.spectralNorm_le_iff hM0]; intro x
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hM0 (norm_nonneg _)) two_ne_zero).mp ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  have hrow : ∀ i : Fin m, ‖(E.toEuclideanLin x) i‖ ^ 2 ≤
      M ^ 2 * ∑ j : Fin n, if (j : ℕ) = (i : ℕ) + 1 then ‖x j‖ ^ 2 else 0 := fun i ↦ by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Real.norm_eq_abs, sq_abs]; by_cases hk : (i : ℕ) + 1 < n
    · let j₀ : Fin n := ⟨(i : ℕ) + 1, hk⟩
      rw [Finset.sum_eq_single j₀
            (fun j _ hj ↦ by rw [hsupp i j (fun e ↦ hj (Fin.ext e)), zero_mul])
            (fun hc ↦ absurd (Finset.mem_univ _) hc),
          Finset.sum_eq_single j₀ (fun j _ hj ↦ ite_eq_right_iff.mpr fun e ↦ absurd (Fin.ext e) hj)
            (fun hc ↦ absurd (Finset.mem_univ _) hc)]
      simp only [j₀, ↓reduceIte, mul_pow]; exact mul_le_mul_of_nonneg_right (by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_diagPart_le_offDiagMaxNorm B i j₀) 2)
        (sq_nonneg _)
    · rw [Finset.sum_eq_zero fun j _ ↦ by rw [hsupp i j (by omega), zero_mul],
        Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr (by omega)]; norm_num
  refine (Finset.sum_le_sum fun i _ ↦ hrow i).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (sq_nonneg M)
  by_cases hj : 1 ≤ (j : ℕ) ∧ (j : ℕ) - 1 < m
  · let i₀ : Fin m := ⟨(j : ℕ) - 1, hj.2⟩
    rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ ite_eq_right_iff.mpr fun e ↦
        absurd (Fin.ext (by dsimp [i₀]; omega)) hi) (fun hc ↦ absurd (Finset.mem_univ _) hc)]
    simp only [show (j : ℕ) = (i₀ : ℕ) + 1 by dsimp [i₀]; omega, ↓reduceIte]; rfl
  · rw [Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr (by omega)]; exact sq_nonneg _
private theorem orth_approx_absDiagPart {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℝ}
    {P : Matrix (Fin m) (Fin m) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin m) ℝ) (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hA : A = P * B * Q) :
    let U := P * signFlipDiag B
    let S := absDiagPart B
    let V := Qᵀ
    IsSVDRep (U * S * Vᵀ) U S V ∧
      (A - U * S * Vᵀ).spectralNorm = (B - diagPart B).spectralNorm := by
  intro U S V
  have hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ :=
    Submonoid.mul_mem _ hP (signFlipDiag_mem_orthogonalGroup B)
  have hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ := transpose_mem_orthogonalGroup hQ
  have hUSV : U * S * Vᵀ = P * diagPart B * (Qᵀ)ᵀ := by
    simp only [U, S, V, Matrix.mul_assoc, signFlipDiag_mul_absDiagPart_eq_diagPart]
  refine ⟨isSVDRep_iff.mpr
    ⟨hU, hV, isRectDiagonal_absDiagPart B, absDiagPart_diag_nonneg B, rfl⟩, ?_⟩
  rw [hUSV, show A - P * diagPart B * (Qᵀ)ᵀ = (P * (B - diagPart B)) * (Qᵀ)ᵀ by
      subst hA; rw [Matrix.transpose_transpose, Matrix.mul_sub, Matrix.sub_mul],
    (isOrthonormalCols_of_mem_orthogonalGroup hV).spectralNorm_mul_transpose_right,
    (isOrthonormalCols_of_mem_orthogonalGroup hP).spectralNorm_mul_left]

private theorem signFlipDiag_eq_one_of_diag_nonneg {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℝ}
    (hdiag : ∀ (i : Fin m) (j : Fin n), (i : ℕ) = (j : ℕ) → 0 ≤ B i j) :
    signFlipDiag B = 1 := by
  ext i j
  rw [signFlipDiag_apply, Matrix.one_apply]
  split_ifs with hij hin hneg
  · exact absurd (hdiag i ⟨i, hin⟩ rfl) (not_le.mpr hneg)
  · rfl
  · rfl
  · rfl

private theorem absDiagPart_eq_diagPart_of_diag_nonneg {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℝ}
    (hdiag : ∀ (i : Fin m) (j : Fin n), (i : ℕ) = (j : ℕ) → 0 ≤ B i j) :
    absDiagPart B = diagPart B := by
  ext i j
  rw [absDiagPart_apply, diagPart_apply]
  split_ifs with hij
  · exact abs_of_nonneg (hdiag i j hij)
  · rfl

/-- Stopping-criterion approximate SVD guarantee for `A = P * B * Q` (`offDiagMaxNorm B ≤ δ`). -/
theorem stoppingCriterion_approxSVD {m n : ℕ} {A B : Matrix (Fin m) (Fin n) ℝ}
    {P : Matrix (Fin m) (Fin m) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ} {δ : ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin m) ℝ) (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hA : A = P * B * Q) (hstop : offDiagMaxNorm B ≤ δ) :
    let U := P * signFlipDiag B; let S := absDiagPart B; let V := Qᵀ
    IsSVDRep (U * S * Vᵀ) U S V ∧ (A - U * S * Vᵀ).spectralNorm ≤ Real.sqrt (m * n) * δ :=
  let ⟨hrep, hspec⟩ := orth_approx_absDiagPart hP hQ hA
  ⟨hrep, hspec ▸ (spectralNorm_sub_diagPart_le B).trans
    (mul_le_mul_of_nonneg_left hstop (Real.sqrt_nonneg _))⟩

/-- Stopping-criterion approximate SVD corollary when main-diagonal entries of `B` are
nonnegative, avoiding any sign-flip factor (`U = P`, `S = diagPart B`, `V = Qᵀ`). -/
theorem stoppingCriterion_approxSVD_of_diag_nonneg {m n : ℕ}
    {A B : Matrix (Fin m) (Fin n) ℝ} {P : Matrix (Fin m) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {δ : ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin m) ℝ) (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hA : A = P * B * Q) (hdiag : ∀ (i : Fin m) (j : Fin n), (i : ℕ) = (j : ℕ) → 0 ≤ B i j)
    (hstop : offDiagMaxNorm B ≤ δ) :
    let U := P; let S := diagPart B; let V := Qᵀ
    IsSVDRep (U * S * Vᵀ) U S V ∧ (A - U * S * Vᵀ).spectralNorm ≤ Real.sqrt (m * n) * δ := by
  have h := stoppingCriterion_approxSVD hP hQ hA hstop
  rwa [signFlipDiag_eq_one_of_diag_nonneg hdiag, Matrix.mul_one,
    absDiagPart_eq_diagPart_of_diag_nonneg hdiag] at h

/-- Sharp stopping-criterion approximate SVD guarantee when `B` is upper bidiagonal. -/
theorem stoppingCriterion_approxSVD_of_isUpperBidiagonal {m n : ℕ}
    {A B : Matrix (Fin m) (Fin n) ℝ} {P : Matrix (Fin m) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {δ : ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin m) ℝ) (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hB : B.IsUpperBidiagonal) (hA : A = P * B * Q) (hstop : offDiagMaxNorm B ≤ δ) :
    let U := P * signFlipDiag B; let S := absDiagPart B; let V := Qᵀ
    IsSVDRep (U * S * Vᵀ) U S V ∧ (A - U * S * Vᵀ).spectralNorm ≤ offDiagMaxNorm B ∧
      (A - U * S * Vᵀ).spectralNorm ≤ δ ∧
      ∀ k : ℕ, |A.singularValue k - S.singularValue k| ≤ δ := by
  intro U S V
  have ⟨hrep, hspec⟩ := orth_approx_absDiagPart hP hQ hA
  have hle_off : (A - U * S * Vᵀ).spectralNorm ≤ offDiagMaxNorm B :=
    hspec ▸ isUpperBidiagonal_spectralNorm_sub_diagPart_le hB
  have hle_δ : (A - U * S * Vᵀ).spectralNorm ≤ δ := hle_off.trans hstop
  refine ⟨hrep, hle_off, hle_δ, fun k ↦ ?_⟩
  rcases isSVDRep_iff.mp hrep with ⟨hU, hV, _, _, _⟩
  rw [← (isOrthonormalCols_of_mem_orthogonalGroup hU).singularValue_mul_left S k,
    ← (isOrthonormalCols_of_mem_orthogonalGroup hV).singularValue_mul_transpose_right (U * S) k]
  exact (Matrix.abs_singularValue_sub_le A (U * S * Vᵀ) k).trans hle_δ

/-- Sharp upper-bidiagonal stopping-criterion approximate SVD corollary when main-diagonal
entries of `B` are nonnegative (`U = P`, `S = diagPart B`, `V = Qᵀ`). -/
theorem stoppingCriterion_approxSVD_of_isUpperBidiagonal_of_diag_nonneg {m n : ℕ}
    {A B : Matrix (Fin m) (Fin n) ℝ} {P : Matrix (Fin m) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {δ : ℝ}
    (hP : P ∈ Matrix.orthogonalGroup (Fin m) ℝ) (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hB : B.IsUpperBidiagonal) (hA : A = P * B * Q)
    (hdiag : ∀ (i : Fin m) (j : Fin n), (i : ℕ) = (j : ℕ) → 0 ≤ B i j)
    (hstop : offDiagMaxNorm B ≤ δ) :
    let U := P; let S := diagPart B; let V := Qᵀ
    IsSVDRep (U * S * Vᵀ) U S V ∧ (A - U * S * Vᵀ).spectralNorm ≤ offDiagMaxNorm B ∧
      (A - U * S * Vᵀ).spectralNorm ≤ δ ∧
      ∀ k : ℕ, |A.singularValue k - S.singularValue k| ≤ δ := by
  have h := stoppingCriterion_approxSVD_of_isUpperBidiagonal hP hQ hB hA hstop
  rwa [signFlipDiag_eq_one_of_diag_nonneg hdiag, Matrix.mul_one,
    absDiagPart_eq_diagPart_of_diag_nonneg hdiag] at h

/-- End-to-end approximate SVD guarantee for digital GRK-SVD at sweep `k` when the stopping
criterion `offDiagMaxNorm B ≤ δ` holds. -/
theorem algGRKSVDSeq_approxSVD {m n : ℕ} (hnm : n ≤ m) (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ)
    {δ : ℝ} (hpiv : ∀ j < k, BulgeChaseBlockValidPivots (algGRKSVDSeq A j).B)
    (hstop : offDiagMaxNorm (algGRKSVDSeq A k).B ≤ δ) :
    let st := algGRKSVDSeq A k
    let U := st.P * signFlipDiag st.B; let S := absDiagPart st.B; let V := st.Qᵀ
    IsSVDRep (U * S * Vᵀ) U S V ∧ (A - U * S * Vᵀ).spectralNorm ≤ δ ∧
      ∀ idx : ℕ, |A.singularValue idx - S.singularValue idx| ≤ δ := by
  have ⟨hP, hQ, hrec, _⟩ := algGRKSVDSeq_orth_and_reconstruct A k
  have ⟨hrep, _, hδ, hsv⟩ := stoppingCriterion_approxSVD_of_isUpperBidiagonal hP hQ
    (algGRKSVDSeq_isUpperBidiagonal hnm A k hpiv) hrec.symm hstop
  exact ⟨hrep, hδ, hsv⟩

/-- End-to-end approximate SVD guarantee for hybrid photonic GRK-SVD H at sweep `k` when the
stopping criterion `offDiagMaxNorm B ≤ δ` holds. -/
theorem algPhotonicGRKSVDSeq_approxSVD {m n : ℕ} (hnm : n ≤ m) {A : Matrix (Fin m) (Fin n) ℝ}
    (hbid : PhotonicBidiagValidPivots A) (k : ℕ) {δ : ℝ}
    (hpiv : ∀ j < k, BulgeChaseBlockValidPivots (algPhotonicGRKSVDSeq A j).B)
    (hstop : offDiagMaxNorm (algPhotonicGRKSVDSeq A k).B ≤ δ) :
    let st := algPhotonicGRKSVDSeq A k
    let U := st.P * signFlipDiag st.B; let S := absDiagPart st.B; let V := st.Qᵀ
    IsSVDRep (U * S * Vᵀ) U S V ∧ (A - U * S * Vᵀ).spectralNorm ≤ δ ∧
      ∀ idx : ℕ, |A.singularValue idx - S.singularValue idx| ≤ δ := by
  have ⟨hP, hQ, hrec, _⟩ := algPhotonicGRKSVDSeq_orth_and_reconstruct A k
  have ⟨hrep, _, hδ, hsv⟩ := stoppingCriterion_approxSVD_of_isUpperBidiagonal hP hQ
    (algPhotonicGRKSVDSeq_isUpperBidiagonal hnm hbid k hpiv) hrec.symm hstop
  exact ⟨hrep, hδ, hsv⟩

/-! ### 4. Concrete counterexamples, non-vacuity, and deflation witness -/

/-- Non-degenerate `2 × 2` upper-bidiagonal benchmark matrix `B₀ = [[3, 1], [0, 2]]`. -/
def bulgeChaseExampleB0 : Matrix (Fin 2) (Fin 2) ℝ := !![3, 1; 0, 2]
/-- `bulgeChaseExampleB0` is upper bidiagonal. -/
theorem isUpperBidiagonal_bulgeChaseExampleB0 : bulgeChaseExampleB0.IsUpperBidiagonal := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [bulgeChaseExampleB0]
private theorem bulgeChaseExampleB0_shift_gt_ten :
    let s₀ := algGRKShift bulgeChaseExampleB0
    10 < s₀ ∧ s₀ = (14 + Real.sqrt 52) / 2 := by
  have hM : trailingGramMinor2x2 bulgeChaseExampleB0 = !![9, 3; 3, 5] := by
    rw [trailingGramMinor2x2_of_dims le_rfl le_rfl]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [bulgeChaseExampleB0]
  have hs : algGRKShift bulgeChaseExampleB0 = (14 + Real.sqrt 52) / 2 := by
    rw [algGRKShift_def, dominantEigenvalue2x2_def, hM]
    norm_num
  have hsq : (6 : ℝ) < Real.sqrt 52 := by rw [Real.lt_sqrt (by positivity)]; norm_num
  exact ⟨by linarith, hs⟩
private theorem bulgeChaseExampleB0_tildeD_entries :
    let s₀ := algGRKShift bulgeChaseExampleB0
    let r₁ := firstShiftRatio bulgeChaseExampleB0 s₀
    let α := Real.sqrt (1 + r₁ ^ 2)
    r₁ < 0 ∧ 0 < 3 + r₁ ∧ 0 < α ∧
      bulgeChaseTildeD bulgeChaseExampleB0 s₀ 0 0 0 = (3 + r₁) / α ∧
      bulgeChaseTildeD bulgeChaseExampleB0 s₀ 0 1 0 = (2 * r₁) / α := by
  intro s₀ r₁ α
  have hs10 : 10 < s₀ := bulgeChaseExampleB0_shift_gt_ten.1
  have hr₁_eq : r₁ = 3 / (9 - s₀) := by
    dsimp only [r₁]; rw [firstShiftRatio_of_dims le_rfl le_rfl]; norm_num [bulgeChaseExampleB0]
  have hr₁_neg : r₁ < 0 := by rw [hr₁_eq]; exact div_neg_of_pos_of_neg (by norm_num) (by linarith)
  have h3r₁_pos : 0 < 3 + r₁ := by
    rw [hr₁_eq, show 3 + 3 / (9 - s₀) = (30 - 3 * s₀) / (9 - s₀) by
      have hne : 9 - s₀ ≠ 0 := by linarith
      field_simp; ring]
    exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  have hα : 0 < α := Real.sqrt_pos.mpr (by positivity)
  refine ⟨hr₁_neg, h3r₁_pos, hα, ?_, ?_⟩ <;>
    rw [bulgeChaseTildeD_zero, show bulgeChaseR bulgeChaseExampleB0 s₀ 0 = givensHat 2 0 1 r₁ by
      simp [bulgeChaseR_zero_def, r₁], mul_givensHat_apply _ (by decide : (0 : Fin 2) ≠ 1)] <;>
    simp only [↓reduceIte, bulgeChaseExampleB0, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> ring

/-- End-to-end non-vacuity of `algGRKBidiag`, `algPhotonicBidiag`, `BulgeChaseValidPivots`,
`algGRKSVDSeq`, and `algPhotonicGRKSVDSeq` on `B₀ = !![3, 1; 0, 2]` with shift
`s₀ = algGRKShift B₀ = (14 + √52) / 2`. -/
theorem bulgeChaseValidPivots_bulgeChaseExampleB0 :
    let B₀ := bulgeChaseExampleB0; let s₀ := algGRKShift B₀
    algGRKBidiag B₀ = ⟨1, B₀, 1⟩ ∧
      (PhotonicBidiagValidPivots B₀ ∧ algPhotonicBidiag B₀ = ⟨1, B₀, 1⟩) ∧
      BulgeChaseValidPivots B₀ s₀ ∧
      bulgeChaseTildeD B₀ s₀ 0 1 0 ≠ 0 ∧
      (bulgeChaseSweep B₀ s₀).IsUpperBidiagonal ∧
      (algGRKSVDSeq B₀ 1).B.IsUpperBidiagonal ∧
      (algPhotonicGRKSVDSeq B₀ 1).B.IsUpperBidiagonal := by
  intro B₀ s₀
  have hgrk : algGRKBidiag B₀ = ⟨1, B₀, 1⟩ := algGRKBidiag_fin_two_of_nonneg
    (by simp [B₀, bulgeChaseExampleB0]) (by norm_num [B₀, bulgeChaseExampleB0])
    (by norm_num [B₀, bulgeChaseExampleB0]) (by norm_num [B₀, bulgeChaseExampleB0])
  have hpho : PhotonicBidiagValidPivots B₀ ∧ algPhotonicBidiag B₀ = ⟨1, B₀, 1⟩ :=
    algPhotonicBidiag_fin_two_of_subdiag_zero
      (by norm_num [B₀, bulgeChaseExampleB0]) (by simp [B₀, bulgeChaseExampleB0])
  have ⟨hr₁_neg, h3r₁_pos, hα, h00, h10⟩ := bulgeChaseExampleB0_tildeD_entries
  have h00_ne : bulgeChaseTildeD B₀ s₀ 0 0 0 ≠ 0 := by rw [h00]; positivity
  have h10_ne : bulgeChaseTildeD B₀ s₀ 0 1 0 ≠ 0 := by
    rw [h10]; exact div_ne_zero (mul_ne_zero two_ne_zero hr₁_neg.ne) hα.ne'
  have hpiv : BulgeChaseValidPivots B₀ s₀ :=
    ⟨fun t ht _ ↦ (show t = 0 by omega) ▸ h00_ne, fun t ht _ ↦ by omega⟩
  have hblk_piv : BulgeChaseBlockValidPivots B₀ :=
    bulgeChaseBlockValidPivots_of_superdiag_ne_zero le_rfl
      (fun q hq ↦ by
        rcases show q = 0 by omega with rfl
        norm_num [B₀, bulgeChaseExampleB0])
      fun _ ↦ hpiv
  have hdig1 : (algGRKSVDSeq B₀ 1).B.IsUpperBidiagonal := algGRKSVDSeq_isUpperBidiagonal le_rfl B₀ 1
    fun j hj ↦ by
      rcases show j = 0 by omega with rfl
      rw [algGRKSVDSeq, grkDigitalSweeps_zero, hgrk]; exact hblk_piv
  have hhyb1 : (algPhotonicGRKSVDSeq B₀ 1).B.IsUpperBidiagonal :=
    algPhotonicGRKSVDSeq_isUpperBidiagonal le_rfl hpho.1 1 fun j hj ↦ by
      rcases show j = 0 by omega with rfl
      rw [algPhotonicGRKSVDSeq, grkHybridSweeps_zero, hpho.2]; exact hblk_piv
  exact ⟨hgrk, hpho, hpiv, h10_ne,
    bulgeChaseSweep_isUpperBidiagonal le_rfl le_rfl isUpperBidiagonal_bulgeChaseExampleB0 hpiv,
    hdig1, hhyb1⟩

/-- Counterexample to reading `B` instead of `D̃^{(n-1)}` in the final left Givens ratio on
`B₀ = !![3, 1; 0, 2]` with `s₀ = algGRKShift B₀`. -/
theorem unrepairedFinalRatio_counterexample :
    let B₀ := bulgeChaseExampleB0; let s₀ := algGRKShift B₀
    let l_unrepaired := -B₀ 1 0 / B₀ 0 0
    let D_unrepaired := givensHat 2 0 1 l_unrepaired * bulgeChaseTildeD B₀ s₀ 0
    D_unrepaired 1 0 ≠ 0 ∧ ¬ D_unrepaired.IsUpperBidiagonal ∧
      (bulgeChaseSweep B₀ s₀).IsUpperBidiagonal := by
  intro B₀ s₀ l_unrepaired D_unrepaired
  have ⟨_, _, _, h10_ne, hrep, _, _⟩ := bulgeChaseValidPivots_bulgeChaseExampleB0
  have h10 : D_unrepaired 1 0 ≠ 0 := by
    simpa [D_unrepaired, show l_unrepaired = 0 by simp [l_unrepaired, B₀, bulgeChaseExampleB0],
      givensHat_zero (show (0 : Fin 2) ≠ 1 by decide)] using h10_ne
  exact ⟨h10, fun hub ↦ h10 (hub 1 0 ⟨by decide, by decide⟩), hrep⟩

/-- Counterexample to encoding `(L^{(k)})ᵀ` instead of `L^{(k)}` on the flipped cascade on
`B₀ = !![3, 1; 0, 2]` with `Q₀ = P₀ = 1` and `s₀ = algGRKShift B₀`. -/
theorem unrepairedHybridLeftEncoding_counterexample :
    let B₀ := bulgeChaseExampleB0; let s₀ := algGRKShift B₀
    let Q₀ : Matrix (Fin 2) (Fin 2) ℝ := 1; let P₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let P_tilde := ocFlippedCascade (fun t ↦ (bulgeChaseR B₀ s₀ t)ᵀ) 1 * P₀
    let Q_unrepaired := (ocFlippedCascade (fun t ↦ (bulgeChaseL B₀ s₀ t)ᵀ) 1 * Q₀ᵀ)ᵀ
    let Q_repaired := (ocFlippedCascade (bulgeChaseL B₀ s₀) 1 * Q₀ᵀ)ᵀ
    Q_unrepaired * bulgeChaseSweep B₀ s₀ * P_tilde ≠ B₀ ∧
      Q_repaired * bulgeChaseSweep B₀ s₀ * P_tilde = B₀ := by
  intro B₀ s₀ Q₀ P₀ P_tilde Q_unrepaired Q_repaired
  refine ⟨fun heq ↦ ?_, (hybridGRKSweep_orth_and_reconstruct (A := B₀) (B := B₀) s₀
    (Submonoid.one_mem _) (Submonoid.one_mem _) (by simp)).2.2⟩
  have ⟨hr₁_neg, h3r₁_pos, hα, h00, h10⟩ := bulgeChaseExampleB0_tildeD_entries
  let l₀ := -bulgeChaseTildeD B₀ s₀ 0 1 0 / bulgeChaseTildeD B₀ s₀ 0 0 0
  have hl₀_pos : 0 < l₀ := by
    dsimp only [l₀]; rw [h10, h00]
    exact div_pos (neg_pos_of_neg (div_neg_of_neg_of_pos (by linarith) hα))
      (div_pos h3r₁_pos hα)
  have hL0 : bulgeChaseL B₀ s₀ 0 = givensHat 2 0 1 l₀ := by
    rw [bulgeChaseL_def, bulgeLeftStep_def]; simp only [show 0 + 1 < 2 ∧ 0 < 2 by decide]; rfl
  have hprod : Q_unrepaired * bulgeChaseSweep B₀ s₀ * P_tilde =
      givensHat 2 0 1 l₀ * (givensHat 2 0 1 l₀ * B₀) := by
    rw [show Q_unrepaired = bulgeChaseL B₀ s₀ 0 by simp [Q_unrepaired, Q₀],
      show P_tilde = (bulgeChaseR B₀ s₀ 0)ᵀ by simp [P_tilde, P₀],
      bulgeChaseSweep_of_two_le le_rfl, bulgeChaseD_def, bulgeChaseTildeD_zero]
    simp only [Matrix.mul_assoc,
      mul_transpose_self_of_mem_orthogonalGroup (bulgeChaseR_mem_orthogonalGroup B₀ s₀ 0),
      Matrix.mul_one, hL0]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  let β := Real.sqrt (1 + l₀ ^ 2); have hβ : 0 < β := Real.sqrt_pos.mpr (by positivity)
  have hLLB10 : 0 < (givensHat 2 0 1 l₀ * (givensHat 2 0 1 l₀ * B₀)) 1 0 := by
    rw [givensHat_mul_apply h01, givensHat_mul_apply h01, givensHat_mul_apply h01]
    simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, B₀, bulgeChaseExampleB0,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    change 0 < (l₀ * ((3 - l₀ * 0) / β) + (l₀ * 3 + 0) / β) / β
    rw [show l₀ * ((3 - l₀ * 0) / β) + (l₀ * 3 + 0) / β = (6 * l₀) / β by ring]
    exact div_pos (div_pos (by linarith) hβ) hβ
  have hval := congrArg (fun M ↦ M 1 0) heq
  rw [hprod, show B₀ 1 0 = 0 by simp [B₀, bulgeChaseExampleB0]] at hval; linarith

/-- Counterexample to the Ensure-clause factor swap (`U = Q`, `V = Pᵀ` returning the initial
bidiagonalization factors instead of the updated sweep factors `U^{(n-1)}`, `(V^{(n-1)})ᵀ`): on
`B₀ = !![3, 1; 0, 2]` with initial factors `st₀ = algGRKBidiag B₀ = ⟨1, B₀, 1⟩`, after one
digital sweep `st = algGRKSVDSeq B₀ 1`, we have `st.B ≠ B₀` and hence
`st₀.Q * st.B * (st₀.Pᵀ)ᵀ ≠ B₀` (and `st₀.Q * st.B * st₀.Pᵀ ≠ B₀`), whereas
`st.P * st.B * st.Q = B₀`. -/
theorem algGRKSVD_ensure_swap_counterexample :
    let B₀ := bulgeChaseExampleB0
    let st₀ := algGRKBidiag B₀
    let st := algGRKSVDSeq B₀ 1
    st₀.P = 1 ∧ st₀.Q = 1 ∧ st.B ≠ B₀ ∧
      st₀.Q * st.B * (st₀.Pᵀ)ᵀ ≠ B₀ ∧ st₀.Q * st.B * st₀.Pᵀ ≠ B₀ ∧
      st.P * st.B * st.Q = B₀ := by
  intro B₀ st₀ st
  have ⟨hgrk, _, _, _, hrep, _, _⟩ := bulgeChaseValidPivots_bulgeChaseExampleB0
  have hst0P : st₀.P = 1 := congrArg BidiagResult.P hgrk
  have hst0Q : st₀.Q = 1 := congrArg BidiagResult.Q hgrk
  set s₀ := algGRKShift B₀
  set r₁ := firstShiftRatio B₀ s₀
  set α := Real.sqrt (1 + r₁ ^ 2)
  set tildeD := bulgeChaseTildeD B₀ s₀ 0
  have ⟨hr₁_neg, h3r₁_pos, hα, h00, h10⟩ := bulgeChaseExampleB0_tildeD_entries
  change tildeD 0 0 = (3 + r₁) / α at h00
  change tildeD 1 0 = (2 * r₁) / α at h10
  let l₀ := -tildeD 1 0 / tildeD 0 0
  let β := Real.sqrt (1 + l₀ ^ 2)
  have hsplit_none : findDecoupleSplit B₀ = none :=
    findDecoupleSplit_eq_none_of_superdiag_ne_zero le_rfl fun q hq ↦ by
      rcases show q = 0 by omega with rfl
      norm_num [B₀, bulgeChaseExampleB0]
  have hstep_eq := grkSweepStepDigital_of_findDecoupleSplit_none hsplit_none
  have hdet_ne : (bulgeChaseSweep B₀ s₀).det ≠ 0 := by
    have hrec := (grkSweepStepDigital_orth_and_reconstruct B₀).2.2
    rw [hstep_eq] at hrec
    have hdet_eq := congrArg Matrix.det hrec
    rw [Matrix.det_mul, Matrix.det_mul] at hdet_eq
    have hB0_det : B₀.det ≠ 0 := by
      rw [Matrix.det_fin_two]; norm_num [B₀, bulgeChaseExampleB0]
    rw [← hdet_eq] at hB0_det
    exact right_ne_zero_of_mul (left_ne_zero_of_mul hB0_det)
  have hdiag_mul_ne : bulgeChaseSweep B₀ s₀ 0 0 * bulgeChaseSweep B₀ s₀ 1 1 ≠ 0 := by
    have h10_zero : bulgeChaseSweep B₀ s₀ 1 0 = 0 := hrep 1 0 ⟨by decide, by decide⟩
    rwa [Matrix.det_fin_two, h10_zero, mul_zero, sub_zero] at hdet_ne
  have hdiag00_ne : bulgeChaseSweep B₀ s₀ 0 0 ≠ 0 := left_ne_zero_of_mul hdiag_mul_ne
  have hdiag11_ne : bulgeChaseSweep B₀ s₀ 1 1 ≠ 0 := right_ne_zero_of_mul hdiag_mul_ne
  have hstB : st.B = givensHat 2 0 1 l₀ * tildeD := by
    have hseq : st = grkDigitalSweeps ⟨1, B₀, 1⟩ 1 := by
      rw [show st = grkDigitalSweeps (algGRKBidiag B₀) 1 from rfl, hgrk]
    rw [hseq, grkDigitalSweeps, grkDigitalSweeps_zero, hstep_eq]
    dsimp only
    rw [deflateZeroDiag_eq_self
      (fun p hp hzero ↦ by
        rcases show p = 0 by omega with rfl
        exact absurd hzero hdiag00_ne)
      (fun _ _ hzero ↦ absurd hzero hdiag11_ne)]
    rw [bulgeChaseSweep_of_two_le le_rfl, bulgeChaseD_def, bulgeChaseL_def, bulgeLeftStep_def]
    simp only [show 0 + 1 < 2 ∧ 0 < 2 by decide, s₀, tildeD, l₀]
    rfl
  have hstB00 : st.B 0 0 = (tildeD 0 0 - l₀ * tildeD 1 0) / β := by
    rw [hstB, givensHat_mul_apply (by decide : (0 : Fin 2) ≠ 1)]
    rfl
  have hα2 : α ^ 2 = 1 + r₁ ^ 2 := Real.sq_sqrt (by positivity)
  have hβ2 : β ^ 2 = 1 + l₀ ^ 2 := Real.sq_sqrt (by positivity)
  have halpha_ne : α ≠ 0 := by positivity
  have htilde00_ne : tildeD 0 0 ≠ 0 := by rw [h00]; positivity
  have hst_sq : st.B 0 0 ^ 2 = tildeD 0 0 ^ 2 + tildeD 1 0 ^ 2 := by
    rw [hstB00, div_pow, hβ2]
    dsimp only [l₀]
    field_simp
    ring
  have hsum_sq : tildeD 0 0 ^ 2 + tildeD 1 0 ^ 2 =
      (9 + 6 * r₁ + 5 * r₁ ^ 2) / (1 + r₁ ^ 2) := by
    rw [h00, h10, div_pow, div_pow, hα2]
    field_simp
    ring
  have hsq : st.B 0 0 ^ 2 = (9 + 6 * r₁ + 5 * r₁ ^ 2) / (1 + r₁ ^ 2) := hst_sq.trans hsum_sq
  have hlt : st.B 0 0 ^ 2 < 9 := by
    rw [hsq, div_lt_iff₀ (by positivity : (0 : ℝ) < 1 + r₁ ^ 2)]
    linarith [sq_nonneg r₁]
  have hstB_ne : st.B ≠ B₀ := by
    intro heq
    have h00_eq : st.B 0 0 = 3 := by
      simpa [B₀, bulgeChaseExampleB0] using congrArg (fun M ↦ M 0 0) heq
    rw [h00_eq] at hlt
    norm_num at hlt
  refine ⟨hst0P, hst0Q, hstB_ne, ?_, ?_, (algGRKSVDSeq_orth_and_reconstruct B₀ 1).2.2.1⟩
  · simpa [hst0P, hst0Q] using hstB_ne
  · simpa [hst0P, hst0Q] using hstB_ne

/-- Concrete `3 × 3` witness exercising both integrated deflation branches of `algGRKSVDSeq`:
on `A = !![0, 1, 0; 0, 2, 1; 0, 0, 3]`, `algGRKBidiag A = ⟨1, A, 1⟩`, sweep 1 executes the full
bulge-chasing branch (`findDecoupleSplit A = none`) followed by `deflateZeroDiag` which annihilates
the entire `0`-th row (`st₁.B 0 1 = 0`), decoupling the matrix (`IsBlockDecoupled st₁.B 1`,
`∃ p, findDecoupleSplit st₁.B = some p ∧ IsBlockDecoupled st₁.B p`) so sweep 2 enters the
recursive block-decoupling branch while preserving upper bidiagonality (through sweep 1) and exact
orthogonal reconstruction `st₂.P * st₂.B * st₂.Q = A`. -/
theorem algGRKSVDSeq_deflation_example :
    let A : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 0, 2, 1; 0, 0, 3]
    let st₁ := algGRKSVDSeq A 1
    let st₂ := algGRKSVDSeq A 2
    algGRKBidiag A = ⟨1, A, 1⟩ ∧
      findDecoupleSplit A = none ∧
      st₁.B.IsUpperBidiagonal ∧
      (∀ j : Fin 3, st₁.B 0 j = 0) ∧
      IsBlockDecoupled st₁.B 1 ∧
      (∃ p, findDecoupleSplit st₁.B = some p ∧ IsBlockDecoupled st₁.B p) ∧
      st₂.P ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧
      st₂.Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧
      st₂.P * st₂.B * st₂.Q = A := by
  intro A st₁ st₂
  have hA_bi : A.IsUpperBidiagonal := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [A]
  have hgrk : algGRKBidiag A = ⟨1, A, 1⟩ := algGRKBidiag_eq_self_of_isUpperBidiagonal_nonneg hA_bi
    (fun i j _ ↦ by fin_cases i <;> fin_cases j <;> norm_num [A])
    (fun i j _ ↦ by fin_cases i <;> fin_cases j <;> norm_num [A])
  have hsplit_none : findDecoupleSplit A = none :=
    findDecoupleSplit_eq_none_of_superdiag_ne_zero le_rfl fun q hq ↦ by
      rcases show q = 0 ∨ q = 1 by omega with rfl | rfl <;> norm_num [A]
  set s₀ := algGRKShift A
  have hr1 : firstShiftRatio A s₀ = 0 := by
    rw [firstShiftRatio_of_dims (by decide : 2 ≤ 3) le_rfl]
    simp [A]
  have hR0 : bulgeChaseR A s₀ 0 = 1 := by
    rw [bulgeChaseR_zero_def, dite_eq_left (by decide : 1 < 3), hr1]
    exact givensHat_zero (by decide)
  have hTD0 : bulgeChaseTildeD A s₀ 0 = A := by
    rw [bulgeChaseTildeD_zero, hR0, Matrix.mul_one]
  have hL0 : bulgeChaseL A s₀ 0 = 1 := by
    rw [bulgeChaseL_def, bulgeLeftStep_def, dite_eq_left (by decide : 0 + 1 < 3 ∧ 0 < 3), hTD0]
    have hA10 : A 1 0 = 0 := by simp [A]
    rw [show -A ⟨0 + 1, _⟩ ⟨0, _⟩ / A ⟨0, _⟩ ⟨0, _⟩ = 0 by simp [hA10]]
    exact givensHat_zero (by decide)
  have hD0 : bulgeChaseD A s₀ 0 = A := by
    rw [bulgeChaseD_def, hL0, hTD0, Matrix.one_mul]
  have hR1 : bulgeChaseR A s₀ 1 = 1 := by
    rw [bulgeChaseR_succ, hD0, bulgeRightStep_def, dite_eq_left (by decide : 0 < 3 ∧ 0 + 2 < 3)]
    have hA02 : A 0 2 = 0 := by simp [A]
    rw [show A ⟨0, _⟩ ⟨0 + 2, _⟩ / A ⟨0, _⟩ ⟨0 + 1, _⟩ = 0 by simp [hA02]]
    exact givensHat_zero (by decide)
  have hTD1 : bulgeChaseTildeD A s₀ 1 = A := by
    rw [bulgeChaseTildeD_succ, hD0, hR1, Matrix.mul_one]
  have hL1 : bulgeChaseL A s₀ 1 = 1 := by
    rw [bulgeChaseL_def, bulgeLeftStep_def, dite_eq_left (by decide : 1 + 1 < 3 ∧ 1 < 3), hTD1]
    have hA21 : A 2 1 = 0 := by simp [A]
    rw [show -A ⟨1 + 1, _⟩ ⟨1, _⟩ / A ⟨1, _⟩ ⟨1, _⟩ = 0 by simp [hA21]]
    exact givensHat_zero (by decide)
  have hpiv_A : BulgeChaseValidPivots A s₀ := by
    refine ⟨fun t ht hne ↦ ?_, fun t ht hne ↦ ?_⟩
    · rcases show t = 0 ∨ t = 1 by omega with rfl | rfl
      · rw [hTD0] at hne; exact absurd (by simp [A]) hne
      · rw [hTD1] at hne; exact absurd (by simp [A]) hne
    · rcases show t = 0 by omega with rfl
      rw [hD0] at hne; exact absurd (by simp [A]) hne
  have hblk_A : BulgeChaseBlockValidPivots A :=
    bulgeChaseBlockValidPivots_of_findDecoupleSplit_none hsplit_none fun _ ↦ hpiv_A
  have hst1_bi : st₁.B.IsUpperBidiagonal :=
    algGRKSVDSeq_isUpperBidiagonal le_rfl A 1 fun j hj ↦ by
      rcases show j = 0 by omega with rfl
      rw [algGRKSVDSeq, grkDigitalSweeps_zero, hgrk]; exact hblk_A
  have hsweep_B : (grkSweepStepDigital A).B = A := by
    rw [grkSweepStepDigital_of_findDecoupleSplit_none hsplit_none]
    dsimp only
    rw [bulgeChaseSweep_of_two_le (by decide : 2 ≤ 3), show 3 - 2 = 1 by rfl,
      bulgeChaseD_def, hL1, hTD1, Matrix.one_mul]
  have hst1_eq : st₁ = deflateZeroDiag
      ⟨(1 : Matrix (Fin 3) (Fin 3) ℝ) * (grkSweepStepDigital A).P,
       (grkSweepStepDigital A).B,
       (grkSweepStepDigital A).Q * (1 : Matrix (Fin 3) (Fin 3) ℝ)⟩ := by
    change grkDigitalSweeps (algGRKBidiag A) 1 = _
    rw [hgrk, grkDigitalSweeps, grkDigitalSweeps_zero]
  have hst1_row0 : ∀ j : Fin 3, st₁.B 0 j = 0 := by
    intro j
    rw [hst1_eq]
    exact deflateZeroDiag_row_zero_of_zero_zero (by decide) le_rfl
      (by dsimp only; rw [hsweep_B]; exact hA_bi)
      (by dsimp only; rw [hsweep_B]; simp [A]) j
  have hdec1 : IsBlockDecoupled st₁.B 1 := by
    rw [isBlockDecoupled_iff]
    intro i j hij
    rcases hij with ⟨hi, _⟩ | ⟨_, hj⟩
    · have hi0 : i = 0 := Fin.ext (by omega)
      rw [hi0]; exact hst1_row0 j
    · have hj0 : j = 0 := Fin.ext (by omega)
      rw [hj0]; exact hst1_bi i 0 ⟨by dsimp; omega, by dsimp; omega⟩
  have hsplit1 : ∃ p, findDecoupleSplit st₁.B = some p ∧ IsBlockDecoupled st₁.B p :=
    let ⟨p, hp, _, _, _, hdec⟩ :=
      exists_findDecoupleSplit_of_isBlockDecoupled le_rfl (by decide) (by decide) hdec1
    ⟨p, hp, hdec⟩
  have hst2_orth := algGRKSVDSeq_orth_and_reconstruct A 2
  exact ⟨hgrk, hsplit_none, hst1_bi, hst1_row0, hdec1, hsplit1,
    hst2_orth.1, hst2_orth.2.1, hst2_orth.2.2.1⟩

end Papers.arxiv_2602_18950
