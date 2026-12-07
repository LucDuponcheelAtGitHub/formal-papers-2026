module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Xuekang Liu, Bruno Clerckx,
   "Analog Computing with Hybrid Couplers and Phase Shifters", arXiv:2603.24604 (v2),
   https://arxiv.org/abs/2603.24604. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.LinearAlgebra.Matrix.Spark
public import Papers.arxiv_2603_24604.MainTheorem
import Mathlib.Tactic

/-!
# Analog Computing with Hybrid Couplers and Phase Shifters: DFT Realization

This module formalizes Section V and Appendix C of
*"Analog Computing with Hybrid Couplers and Phase Shifters"* by Matteo Nerini, Xuekang Liu, and
Bruno Clerckx (`arXiv:2603.24604v2`), in Lean with standard Lean axioms.

## Main declarations
- `oddEvenPerm_four`, `oddEvenPerm_eight`: Concrete $4 \times 4$ and $8 \times 8$ odd-even
  permutation matrices (`main.tex:826–858`).
- `dftTwiddleDiag`, `dftFFTButterfly`, `dftMatrix_two_mul_fft`, `dftMatrix_fft_factorization`:
  Twiddle matrix $\mathbf{\Omega}_{N/2}$ and radix-2 FFT factorization (Lemma 1).
- `dftLayerBlock`, `dftLayerBlock_two`, `dftLayerBlock_four`, `dftLayerBlock_eight`,
  `oddEvenPerm_conj_dftLayerBlock`, `dftMatrix_pow_two_succ`: Butterfly diagonal blocks
  $\tilde{\mathbf{D}}_N$, conjugation equivalence, and recursive Kronecker identity (Appendix C).
- `dftPermZero`, `dftPerm`, `dftDiag`, `dftMatrix_eq_alternatingLayerProd`: Layered coupler-phase
  decomposition $\mathbf{F}_N = \mathbf{P}_L \mathbf{D}_L \cdots \mathbf{P}_1 \mathbf{D}_1
  \mathbf{P}_0$ for $N = 2^L$ (Proposition 3).
- `isPermutationMatrix_dftPerm`, `dftDiag_eq_layerBlockDiag`, `isLayerBlockDiag_dftDiag`,
  `hasCouplerPhaseDecomposition_dftMatrix`, `isImplementableNetwork_dftMatrix`,
  `dftNetwork_milac_computes_dft`, `dftCouplerCount`, `sum_dftLayerCouplers_eq`:
  Implementability of $2^L$-point DFT networks, MiLAC transfer computation $\mathbf{v}_2 =
  \frac{1}{2}\mathbf{F}_N \mathbf{u}$, and coupler count $C^{\mathrm{DFT}} = L 2^{L-1}$.

## Source correspondence
- Section V: `oddEvenPerm_four`, `oddEvenPerm_eight`, `dftMatrix_apply_eq_pow`.
- Lemma 1: `dftTwiddleDiag`, `dftFFTButterfly`, `dftMatrix_two_mul_fft`,
  `dftMatrix_fft_factorization`.
- Appendix C:
  `dftLayerBlock`, `dftLayerBlock_two`, `dftLayerBlock_four`, `dftLayerBlock_eight`,
  `oddEvenPerm_conj_dftLayerBlock`, `dftMatrix_pow_two_succ`.
- Proposition 3: `dftPermZero`, `dftPerm`, `dftDiag`,
  `dftMatrix_eq_alternatingLayerProd`.
- Corollary 3: `isPermutationMatrix_dftPerm`, `dftDiag_eq_layerBlockDiag`,
  `isLayerBlockDiag_dftDiag`, `dftCouplerBlock_synthesis`, `hasCouplerPhaseDecomposition_dftMatrix`,
  `isImplementableNetwork_dftMatrix`, `dftNetwork_milac_computes_dft`, `dftCouplerCount`,
  `sum_dftLayerCouplers_eq`.

## Formalization Notes
None.
-/
@[expose] public section
namespace Papers.arxiv_2603_24604

open Matrix
open scoped Matrix Kronecker

private theorem castDim_dftMatrix {K N : ℕ} (h : K = N) :
    castDim h (Matrix.dftMatrix K) = Matrix.dftMatrix N := by subst h; rfl

private theorem castDim_oddEvenPerm {K N : ℕ} (h : K = N) :
    castDim h (oddEvenPerm K) = oddEvenPerm N := by subst h; rfl

private theorem castDim_kroneckerFin_left {M₁ M₂ N : ℕ} (h : M₁ = M₂)
    (A : Matrix (Fin M₁) (Fin M₁) ℂ) (B : Matrix (Fin N) (Fin N) ℂ) :
    kroneckerFin (castDim h A) B = castDim (congrArg (· * N) h) (kroneckerFin A B) := by
  subst h; rfl

private theorem castDim_kroneckerFin_right {M N₁ N₂ : ℕ} (h : N₁ = N₂)
    (A : Matrix (Fin M) (Fin M) ℂ) (B : Matrix (Fin N₁) (Fin N₁) ℂ) :
    kroneckerFin A (castDim h B) = castDim (congrArg (M * ·) h) (kroneckerFin A B) := by
  subst h; rfl

/-! ### Illustrative Odd-Even Permutation Matrices & DFT Matrix Formula -/

/-- Explicit $4 \times 4$ odd-even permutation matrix $\tilde{\mathbf{P}}_4$. -/
theorem oddEvenPerm_four :
    oddEvenPerm 4 = ![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]] := by
  ext i k; rw [oddEvenPerm_apply]; fin_cases i <;> fin_cases k <;> simp [oddEvenEquiv_apply]

/-- Explicit $8 \times 8$ odd-even permutation matrix $\tilde{\mathbf{P}}_8$. -/
theorem oddEvenPerm_eight :
    oddEvenPerm 8 =
      ![![1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0],
        ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1]] := by
  ext i k; rw [oddEvenPerm_apply]; fin_cases i <;> fin_cases k <;> simp [oddEvenEquiv_apply]

/-- Entry formula $[\mathbf{F}_N]_{i,k} = \frac{1}{\sqrt{N}} \omega^{ik}$ with
$\omega = e^{-j2\pi/N}$ connecting `Matrix.dftMatrix` to the standard power form. -/
theorem dftMatrix_apply_eq_pow (N : ℕ) (i k : Fin N) :
    Matrix.dftMatrix N i k =
      (1 / (Real.sqrt N : ℂ)) *
        (Complex.exp (-2 * Real.pi * Complex.I / (N : ℂ))) ^ (i.val * k.val) := by
  rw [Matrix.dftMatrix_apply, one_div, ← Complex.exp_nat_mul]; congr 2; push_cast; ring

/-- The $1 \times 1$ DFT matrix is the identity matrix $\mathbf{I}_1$. -/
theorem dftMatrix_one : Matrix.dftMatrix 1 = 1 := by
  ext i k; fin_cases i; fin_cases k; simp [Matrix.dftMatrix_apply]

/-- The $2 \times 2$ DFT matrix $\mathbf{F}_2 = \frac{1}{\sqrt{2}} \begin{bmatrix} 1 & 1 \\
1 & -1 \end{bmatrix}$. -/
theorem dftMatrix_two :
    Matrix.dftMatrix 2 = (1 / (Real.sqrt 2 : ℂ)) • ![![1, 1], ![1, -1]] := by
  have hpi : -(2 * (Real.pi : ℂ) * Complex.I) / 2 = -(Real.pi * Complex.I) := by ring
  ext i k; rw [Matrix.dftMatrix_apply]
  change _ = (1 / (Real.sqrt 2 : ℂ)) * ![![1, 1], ![1, -1]] i k
  fin_cases i <;> fin_cases k <;> simp [one_div, hpi, Complex.exp_neg, Complex.exp_pi_mul_I]

/-- $\mathbf{F}_2$ coincides with `couplerPhaseBlock 0 0 0`. -/
theorem dftMatrix_two_eq_couplerPhaseBlock : Matrix.dftMatrix 2 = couplerPhaseBlock 0 0 0 := by
  have hpi : Complex.exp (Complex.I * ↑Real.pi) = -1 := by
    rw [mul_comm]; exact Complex.exp_pi_mul_I
  rw [dftMatrix_two]; ext i k
  change (1 / (Real.sqrt 2 : ℂ)) * ![![1, 1], ![1, -1]] i k = couplerPhaseBlock 0 0 0 i k
  rw [couplerPhaseBlock_apply]; fin_cases i <;> fin_cases k <;> simp [hpi]

/-! ### Twiddle Factors & Radix-2 FFT Factorization -/

/-- Twiddle diagonal matrix $\mathbf{\Omega}_M = \mathrm{diag}(e^{-j 2\pi c / (2M)})_{c=0}^{M-1}
\in \mathbb{C}^{M \times M}$. -/
noncomputable def dftTwiddleDiag (M : ℕ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.diagonal fun c : Fin M ↦
    Complex.exp (-2 * Real.pi * Complex.I * (c.val : ℂ) / (2 * (M : ℂ)))

theorem dftTwiddleDiag_def (M : ℕ) :
    dftTwiddleDiag M = Matrix.diagonal fun c : Fin M ↦
      Complex.exp (-2 * Real.pi * Complex.I * (c.val : ℂ) / (2 * (M : ℂ))) := rfl

@[simp] theorem dftTwiddleDiag_apply (M : ℕ) (i k : Fin M) :
    dftTwiddleDiag M i k =
      if i = k then Complex.exp (-2 * Real.pi * Complex.I * (i.val : ℂ) / (2 * (M : ℂ)))
      else 0 := by
  simp [dftTwiddleDiag, Matrix.diagonal_apply]

theorem dftTwiddleDiag_eq_phaseShiftDiag (M : ℕ) :
    dftTwiddleDiag M = phaseShiftDiag M (fun c ↦ -2 * Real.pi * (c.val : ℝ) / (2 * (M : ℝ))) := by
  ext i k; simp only [dftTwiddleDiag_apply, phaseShiftDiag_apply]
  split_ifs with h
  · congr 1; push_cast; ring
  · rfl

theorem dftTwiddleDiag_conjTranspose_mul (M : ℕ) :
    (dftTwiddleDiag M)ᴴ * dftTwiddleDiag M = 1 := by
  rw [dftTwiddleDiag_eq_phaseShiftDiag]; exact phaseShiftDiag_conjTranspose_mul _ _

theorem dftTwiddleDiag_mul_conjTranspose (M : ℕ) :
    dftTwiddleDiag M * (dftTwiddleDiag M)ᴴ = 1 := by
  rw [dftTwiddleDiag_eq_phaseShiftDiag]; exact phaseShiftDiag_mul_conjTranspose _ _

/-- FFT butterfly matrix $\frac{1}{\sqrt{2}} \begin{bmatrix} \mathbf{I}_M & \mathbf{\Omega}_M \\
\mathbf{I}_M & -\mathbf{\Omega}_M \end{bmatrix} \in \mathbb{C}^{2M \times 2M}$. -/
noncomputable def dftFFTButterfly (M : ℕ) : Matrix (Fin (2 * M)) (Fin (2 * M)) ℂ :=
  (1 / (Real.sqrt 2 : ℂ)) • castDim (Nat.two_mul M).symm
    ((Matrix.fromBlocks (1 : Matrix (Fin M) (Fin M) ℂ) (dftTwiddleDiag M)
      (1 : Matrix (Fin M) (Fin M) ℂ) (-dftTwiddleDiag M)).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm)

theorem dftFFTButterfly_def (M : ℕ) :
    dftFFTButterfly M =
      (1 / (Real.sqrt 2 : ℂ)) • castDim (Nat.two_mul M).symm
        ((Matrix.fromBlocks (1 : Matrix (Fin M) (Fin M) ℂ) (dftTwiddleDiag M)
          (1 : Matrix (Fin M) (Fin M) ℂ) (-dftTwiddleDiag M)).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm) := rfl

private theorem finSumFinEquiv_symm_lt {N M : ℕ} (i : Fin (N + M)) (h : i.val < N) :
    finSumFinEquiv.symm i = Sum.inl ⟨i.val, h⟩ := by
  apply finSumFinEquiv.injective; simp

private theorem finSumFinEquiv_symm_ge {N M : ℕ} (i : Fin (N + M)) (h : ¬ i.val < N) :
    finSumFinEquiv.symm i = Sum.inr ⟨i.val - N, by omega⟩ := by
  apply finSumFinEquiv.injective
  ext; simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_right, Fin.val_natAdd]; omega

private theorem dftFFTButterfly_apply_lt {M : ℕ} (i r : Fin (2 * M)) (hi : i.val < M) :
    dftFFTButterfly M i r =
      if r.val = i.val then (1 / (Real.sqrt 2 : ℂ))
      else if r.val = M + i.val then (1 / (Real.sqrt 2 : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * (i.val : ℂ) / (2 * (M : ℂ)))
      else 0 := by
  rw [dftFFTButterfly_def, Matrix.smul_apply, smul_eq_mul, castDim_apply, submatrix_apply,
    finSumFinEquiv_symm_lt _ (by simpa using hi)]
  by_cases hr : r.val < M
  · rw [finSumFinEquiv_symm_lt _ (by simpa using hr)]
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.one_apply, Fin.ext_iff, Fin.val_cast]
    split_ifs <;> first | omega | simp
  · rw [finSumFinEquiv_symm_ge _ (by simpa using hr)]
    simp only [Matrix.fromBlocks_apply₁₂, dftTwiddleDiag_apply, Fin.ext_iff, Fin.val_cast]
    split_ifs <;> first | omega | simp

private theorem dftFFTButterfly_apply_ge {M : ℕ} (i r : Fin (2 * M)) (hi : ¬ i.val < M) :
    dftFFTButterfly M i r =
      if r.val = i.val - M then (1 / (Real.sqrt 2 : ℂ))
      else if r.val = i.val then -(1 / (Real.sqrt 2 : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * ((i.val - M : ℕ) : ℂ) / (2 * (M : ℂ)))
      else 0 := by
  rw [dftFFTButterfly_def, Matrix.smul_apply, smul_eq_mul, castDim_apply, submatrix_apply,
    finSumFinEquiv_symm_ge _ (by simpa using hi)]
  by_cases hr : r.val < M
  · rw [finSumFinEquiv_symm_lt _ (by simpa using hr)]
    simp only [Matrix.fromBlocks_apply₂₁, Matrix.one_apply, Fin.ext_iff, Fin.val_cast]
    split_ifs <;> first | omega | simp
  · rw [finSumFinEquiv_symm_ge _ (by simpa using hr)]
    simp only [Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, dftTwiddleDiag_apply, Fin.ext_iff,
      Fin.val_cast]
    split_ifs <;> first | omega | simp

private theorem dftFFTButterfly_mul_apply_lt {M : ℕ} (C : Matrix (Fin (2 * M)) (Fin (2 * M)) ℂ)
    (i k : Fin (2 * M)) (hi : i.val < M) :
    (dftFFTButterfly M * C) i k =
      (1 / (Real.sqrt 2 : ℂ)) * (C ⟨i.val, by omega⟩ k +
        Complex.exp (-2 * Real.pi * Complex.I * (i.val : ℂ) / (2 * (M : ℂ))) *
          C ⟨M + i.val, by omega⟩ k) := by
  rw [Matrix.mul_apply]
  let r0 : Fin (2 * M) := ⟨i.val, by omega⟩
  let r1 : Fin (2 * M) := ⟨M + i.val, by omega⟩
  rw [← Finset.sum_subset (s₁ := {r0, r1}) (Finset.subset_univ _)]
  · rw [Finset.sum_pair (by intro h; have := congr_arg Fin.val h; dsimp [r0, r1] at this; omega),
      dftFFTButterfly_apply_lt i r0 hi, dftFFTButterfly_apply_lt i r1 hi]
    dsimp [r0, r1]; split_ifs <;> first | omega | ring
  · intro r _ hr
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    have hne0 : r.val ≠ i.val := fun h ↦ hr.1 (Fin.ext h)
    have hne1 : r.val ≠ M + i.val := fun h ↦ hr.2 (Fin.ext h)
    rw [dftFFTButterfly_apply_lt i r hi]
    split_ifs <;> first | contradiction | exact zero_mul _

private theorem dftFFTButterfly_mul_apply_ge {M : ℕ} (C : Matrix (Fin (2 * M)) (Fin (2 * M)) ℂ)
    (i k : Fin (2 * M)) (hi : ¬ i.val < M) :
    (dftFFTButterfly M * C) i k =
      (1 / (Real.sqrt 2 : ℂ)) * (C ⟨i.val - M, by omega⟩ k -
        Complex.exp (-2 * Real.pi * Complex.I * ((i.val - M : ℕ) : ℂ) / (2 * (M : ℂ))) *
          C i k) := by
  rw [Matrix.mul_apply]
  let r0 : Fin (2 * M) := ⟨i.val - M, by omega⟩
  rw [← Finset.sum_subset (s₁ := {r0, i}) (Finset.subset_univ _)]
  · rw [Finset.sum_pair (by intro h; have := congr_arg Fin.val h; dsimp [r0] at this; omega),
      dftFFTButterfly_apply_ge i r0 hi, dftFFTButterfly_apply_ge i i hi]
    dsimp [r0]; split_ifs <;> first | omega | ring
  · intro r _ hr
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    have hne0 : r.val ≠ i.val - M := fun h ↦ hr.1 (Fin.ext h)
    have hne1 : r.val ≠ i.val := fun h ↦ hr.2 (Fin.ext h)
    rw [dftFFTButterfly_apply_ge i r hi]
    split_ifs <;> first | contradiction | exact zero_mul _

private theorem mul_permMatrix_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (σ : Equiv.Perm (Fin N)) (r k : Fin N) : (A * σ.permMatrix ℂ) r k = A r (σ.symm k) := by
  rw [Matrix.mul_apply]
  have h1 : ∀ t : Fin N, A r t * σ.permMatrix ℂ t k = if t = σ.symm k then A r t else 0 := by
    intro t; simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_apply, Pi.single_apply]
    by_cases ht : σ t = k
    · subst ht; simp
    · have hts : t ≠ σ.symm k := fun h ↦ ht (by rw [h, Equiv.apply_symm_apply])
      simp [Ne.symm ht, hts]
  simp_rw [h1]; simp

private theorem inv_sqrt_two_mul_inv_sqrt (M : ℕ) :
    (1 / (Real.sqrt 2 : ℂ)) * ((Real.sqrt M : ℂ)⁻¹) =
      (Real.sqrt ((2 * M : ℕ) : ℝ) : ℂ)⁻¹ := by
  have hsq : Real.sqrt ((2 * M : ℕ) : ℝ) = Real.sqrt 2 * Real.sqrt M := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by positivity)]
  rw [hsq, Complex.ofReal_mul, one_div, mul_inv, mul_comm]

/-- General radix-2 Cooley-Tukey factorization of `Matrix.dftMatrix (2 * M)` for $M \ge 1$. -/
theorem dftMatrix_two_mul_fft (M : ℕ) [NeZero M] :
    Matrix.dftMatrix (2 * M) =
      dftFFTButterfly M *
        castDim (Nat.two_mul M).symm (diagBlock (Matrix.dftMatrix M) (Matrix.dftMatrix M)) *
        oddEvenPerm (2 * M) := by
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have h2Mne : (2 * (M : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hMne
  have hcast : ((2 * M : ℕ) : ℂ) = 2 * (M : ℂ) := by push_cast; rfl
  let D := castDim (Nat.two_mul M).symm (diagBlock (Matrix.dftMatrix M) (Matrix.dftMatrix M))
  have hD_even : ∀ (r k : Fin (2 * M)), k.val % 2 = 0 → (D * oddEvenPerm (2 * M)) r k =
      if hr : r.val < M then Matrix.dftMatrix M ⟨r.val, hr⟩ ⟨k.val / 2, by omega⟩ else 0 := by
    intro r k hk; rw [oddEvenPerm_def, mul_permMatrix_apply, oddEvenEquiv_symm_apply]
    simp only [hk, ↓reduceDIte, D, castDim_apply, diagBlock_apply, Fin.val_cast]
    by_cases hr : r.val < M <;> simp [hr, (by omega : k.val / 2 < M)]
  have hD_odd : ∀ (r k : Fin (2 * M)), ¬ k.val % 2 = 0 → (D * oddEvenPerm (2 * M)) r k =
      if hr : r.val < M then 0 else
        Matrix.dftMatrix M ⟨r.val - M, by omega⟩ ⟨k.val / 2, by omega⟩ := by
    intro r k hk; rw [oddEvenPerm_def, mul_permMatrix_apply, oddEvenEquiv_symm_apply]
    simp only [hk, ↓reduceDIte, D, castDim_apply, diagBlock_apply, Fin.val_cast,
      (by omega : (2 * M + 1) / 2 = M)]
    by_cases hr : r.val < M
    · simp [hr]
    · simp only [hr, ↓reduceDIte]
      have hge : ¬ M + k.val / 2 < M := by omega
      simp [hge]
  ext i k; rw [Matrix.mul_assoc]
  by_cases hi : i.val < M <;> by_cases hk : k.val % 2 = 0
  · rw [dftFFTButterfly_mul_apply_lt _ i k hi, hD_even _ k hk, hD_even _ k hk]
    simp only [hi, (by dsimp; omega : ¬ (⟨M + i.val, by omega⟩ : Fin (2 * M)).val < M),
      ↓reduceDIte, mul_zero, add_zero, Matrix.dftMatrix_apply, hcast, ← mul_assoc,
      inv_sqrt_two_mul_inv_sqrt]
    have hk2 : (k.val : ℂ) = 2 * ((k.val / 2 : ℕ) : ℂ) := by
      exact_mod_cast (by omega : k.val = 2 * (k.val / 2))
    rw [hk2]; congr 2; field_simp [hMne, h2Mne]
  · rw [dftFFTButterfly_mul_apply_lt _ i k hi, hD_odd _ k hk, hD_odd _ k hk]
    simp only [hi, (by dsimp; omega : ¬ (⟨M + i.val, by omega⟩ : Fin (2 * M)).val < M),
      ↓reduceDIte, zero_add, Matrix.dftMatrix_apply, hcast, (by omega : M + i.val - M = i.val)]
    have hk2 : (k.val : ℂ) = 2 * ((k.val / 2 : ℕ) : ℂ) + 1 := by
      exact_mod_cast (by omega : k.val = 2 * (k.val / 2) + 1)
    rw [mul_left_comm (Complex.exp _), ← mul_assoc (1 / _), inv_sqrt_two_mul_inv_sqrt,
      ← Complex.exp_add, hk2]
    congr 2; field_simp [hMne, h2Mne]; ring
  · rw [dftFFTButterfly_mul_apply_ge _ i k hi, hD_even _ k hk, hD_even _ k hk]
    simp only [(by dsimp; omega : (⟨i.val - M, by omega⟩ : Fin (2 * M)).val < M), hi, ↓reduceDIte,
      mul_zero, sub_zero, Matrix.dftMatrix_apply, hcast, ← mul_assoc, inv_sqrt_two_mul_inv_sqrt]
    have hi2 : (i.val : ℂ) = M + ((i.val - M : ℕ) : ℂ) := by
      exact_mod_cast (by omega : i.val = M + (i.val - M))
    have hk2 : (k.val : ℂ) = 2 * ((k.val / 2 : ℕ) : ℂ) := by
      exact_mod_cast (by omega : k.val = 2 * (k.val / 2))
    have hexp : -2 * Real.pi * Complex.I * (i.val : ℂ) * (k.val : ℂ) / (2 * (M : ℂ)) =
        -2 * Real.pi * Complex.I * ((i.val - M : ℕ) : ℂ) * ((k.val / 2 : ℕ) : ℂ) / (M : ℂ) +
          ((-(k.val / 2 : ℕ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hi2, hk2, Int.cast_neg, Int.cast_natCast]; field_simp [hMne, h2Mne]; ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · rw [dftFFTButterfly_mul_apply_ge _ i k hi, hD_odd _ k hk, hD_odd _ k hk]
    simp only [(by dsimp; omega : (⟨i.val - M, by omega⟩ : Fin (2 * M)).val < M), hi, ↓reduceDIte,
      zero_sub, Matrix.dftMatrix_apply, hcast]
    have hi2 : (i.val : ℂ) = M + ((i.val - M : ℕ) : ℂ) := by
      exact_mod_cast (by omega : i.val = M + (i.val - M))
    have hk2 : (k.val : ℂ) = 2 * ((k.val / 2 : ℕ) : ℂ) + 1 := by
      exact_mod_cast (by omega : k.val = 2 * (k.val / 2) + 1)
    have hexp : -2 * Real.pi * Complex.I * (i.val : ℂ) * (k.val : ℂ) / (2 * (M : ℂ)) =
        (-2 * Real.pi * Complex.I * ((i.val - M : ℕ) : ℂ) / (2 * (M : ℂ)) +
          -2 * Real.pi * Complex.I * ((i.val - M : ℕ) : ℂ) * ((k.val / 2 : ℕ) : ℂ) / (M : ℂ)) +
          Real.pi * Complex.I +
          (((-(k.val / 2 : ℕ) : ℤ) - 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hi2, hk2, Int.cast_sub, Int.cast_one, Int.cast_neg, Int.cast_natCast]
      field_simp [hMne, h2Mne]; ring
    rw [hexp, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
      Complex.exp_pi_mul_I, Complex.exp_add, ← inv_sqrt_two_mul_inv_sqrt]; ring

/-- Radix-2 FFT factorization of $\mathbf{F}_{2^L}$ for $L \ge 1$. -/
theorem dftMatrix_fft_factorization (L : ℕ) (hL : 1 ≤ L) :
    Matrix.dftMatrix (2 ^ L) =
      castDim (by rw [← pow_succ', Nat.sub_add_cancel hL] : 2 * 2 ^ (L - 1) = 2 ^ L)
        (dftFFTButterfly (2 ^ (L - 1))) *
        castDim (by rw [← Nat.two_mul, ← pow_succ', Nat.sub_add_cancel hL] :
            2 ^ (L - 1) + 2 ^ (L - 1) = 2 ^ L)
          (diagBlock (Matrix.dftMatrix (2 ^ (L - 1))) (Matrix.dftMatrix (2 ^ (L - 1)))) *
        oddEvenPerm (2 ^ L) := by
  have h2 : 2 * 2 ^ (L - 1) = 2 ^ L := by rw [← pow_succ', Nat.sub_add_cancel hL]
  have : NeZero (2 ^ (L - 1)) := ⟨pow_ne_zero _ two_ne_zero⟩
  have h := congr_arg (castDim h2) (dftMatrix_two_mul_fft (2 ^ (L - 1)))
  rw [castDim_dftMatrix h2, ← castDim_mul, ← castDim_mul, castDim_trans, castDim_oddEvenPerm h2]
    at h
  exact h

/-! ### Butterfly Diagonal Blocks & Recursive Kronecker Identity -/

/-- Block-diagonal butterfly factor $\tilde{\mathbf{D}}_N \in \mathbb{C}^{N \times N}$ with
blocks $\frac{1}{\sqrt{2}} \begin{bmatrix} 1 & e^{-j2\pi c / N} \\ 1 & -e^{-j2\pi c / N}
\end{bmatrix}$. -/
noncomputable def dftLayerBlock (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  layerBlockDiag (N / 2) (N % 2) (by omega)
    (fun _ ↦ 0) (fun c ↦ -2 * Real.pi * (c.val : ℝ) / (N : ℝ)) (fun _ ↦ 0) (fun _ ↦ 0)

theorem dftLayerBlock_def (N : ℕ) :
    dftLayerBlock N = layerBlockDiag (N / 2) (N % 2) (by omega)
      (fun _ ↦ 0) (fun c ↦ -2 * Real.pi * (c.val : ℝ) / (N : ℝ)) (fun _ ↦ 0) (fun _ ↦ 0) := rfl

private theorem castDim_dftLayerBlock {K N : ℕ} (h : K = N) :
    castDim h (dftLayerBlock K) = dftLayerBlock N := by subst h; rfl

theorem dftLayerBlock_two_mul (M : ℕ) :
    dftLayerBlock (2 * M) =
      blockDiagTwo M
        (fun c ↦ couplerPhaseBlock 0 (-2 * Real.pi * (c.val : ℝ) / (2 * (M : ℝ))) 0) := by
  rw [dftLayerBlock_def, layerBlockDiag_def]; ext i k
  simp only [castDim_apply, diagBlock_apply, blockDiagTwo_apply, Fin.val_cast,
    (by omega : i.val < 2 * ((2 * M) / 2)), (by omega : k.val < 2 * ((2 * M) / 2)), ↓reduceDIte]
  by_cases hik : i.val / 2 = k.val / 2 <;> simp [hik]

theorem isLayerBlockDiag_dftLayerBlock (N : ℕ) : IsLayerBlockDiag (dftLayerBlock N) :=
  isLayerBlockDiag_of_layerBlockDiag _ _ _ _ _ _ _

private theorem exp_I_mul_pi : Complex.exp (Complex.I * Real.pi) = -1 := by
  rw [mul_comm, Complex.exp_pi_mul_I]

private theorem exp_neg_pi_div_two_mul_I :
    Complex.exp (-((Real.pi / 2 : ℂ) * Complex.I)) = -Complex.I := by
  rw [Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]

/-- Explicit $2 \times 2$ butterfly diagonal $\tilde{\mathbf{D}}_2$. -/
theorem dftLayerBlock_two :
    dftLayerBlock 2 = (1 / (Real.sqrt 2 : ℂ)) • ![![1, 1], ![1, -1]] := by
  rw [dftLayerBlock_two_mul 1]; ext i k
  change _ = (1 / (Real.sqrt 2 : ℂ)) * ![![1, 1], ![1, -1]] i k
  fin_cases i <;> fin_cases k <;> simp [blockDiagTwo_apply, couplerPhaseBlock_apply, exp_I_mul_pi]

/-- Explicit $4 \times 4$ butterfly diagonal $\tilde{\mathbf{D}}_4$. -/
theorem dftLayerBlock_four :
    dftLayerBlock 4 =
      (1 / (Real.sqrt 2 : ℂ)) •
        ![![1, 1, 0, 0], ![1, -1, 0, 0], ![0, 0, 1, -Complex.I], ![0, 0, 1, Complex.I]] := by
  rw [dftLayerBlock_two_mul 2]; ext i k
  change _ = (1 / (Real.sqrt 2 : ℂ)) *
    ![![1, 1, 0, 0], ![1, -1, 0, 0], ![0, 0, 1, -Complex.I], ![0, 0, 1, Complex.I]] i k
  have hm : Complex.exp (Complex.I * (-(2 * (Real.pi : ℂ)) / (2 * 2))) = -Complex.I := by
    rw [show Complex.I * (-(2 * (Real.pi : ℂ)) / (2 * 2)) = -((Real.pi / 2 : ℂ) * Complex.I) by
      ring, exp_neg_pi_div_two_mul_I]
  have hp : Complex.exp (Complex.I * ((Real.pi : ℂ) + -(2 * Real.pi) / (2 * 2))) = Complex.I := by
    rw [show Complex.I * ((Real.pi : ℂ) + -(2 * Real.pi) / (2 * 2)) =
      (Real.pi / 2 : ℂ) * Complex.I by ring, Complex.exp_pi_div_two_mul_I]
  fin_cases i <;> fin_cases k <;>
    simp [blockDiagTwo_apply, couplerPhaseBlock_apply, exp_I_mul_pi, hm, hp]

/-- Explicit $8 \times 8$ butterfly diagonal $\tilde{\mathbf{D}}_8$. -/
theorem dftLayerBlock_eight :
    dftLayerBlock 8 =
      (1 / (Real.sqrt 2 : ℂ)) •
        ![![1, 1, 0, 0, 0, 0, 0, 0], ![1, -1, 0, 0, 0, 0, 0, 0],
          ![0, 0, 1, Complex.exp (-Complex.I * (Real.pi / 4)), 0, 0, 0, 0],
          ![0, 0, 1, Complex.exp (Complex.I * (3 * Real.pi / 4)), 0, 0, 0, 0],
          ![0, 0, 0, 0, 1, -Complex.I, 0, 0], ![0, 0, 0, 0, 1, Complex.I, 0, 0],
          ![0, 0, 0, 0, 0, 0, 1, Complex.exp (-Complex.I * (3 * Real.pi / 4))],
          ![0, 0, 0, 0, 0, 0, 1, Complex.exp (Complex.I * (Real.pi / 4))]] := by
  rw [dftLayerBlock_two_mul 4]; ext i k
  change _ = (1 / (Real.sqrt 2 : ℂ)) *
    ![![1, 1, 0, 0, 0, 0, 0, 0], ![1, -1, 0, 0, 0, 0, 0, 0],
      ![0, 0, 1, Complex.exp (-Complex.I * (Real.pi / 4)), 0, 0, 0, 0],
      ![0, 0, 1, Complex.exp (Complex.I * (3 * Real.pi / 4)), 0, 0, 0, 0],
      ![0, 0, 0, 0, 1, -Complex.I, 0, 0], ![0, 0, 0, 0, 1, Complex.I, 0, 0],
      ![0, 0, 0, 0, 0, 0, 1, Complex.exp (-Complex.I * (3 * Real.pi / 4))],
      ![0, 0, 0, 0, 0, 0, 1, Complex.exp (Complex.I * (Real.pi / 4))]] i k
  have h1 : Complex.exp (Complex.I * (-(2 * (Real.pi : ℂ)) / (2 * 4))) =
      Complex.exp (-Complex.I * (Real.pi / 4)) := by congr 1; ring
  have h2 : Complex.exp (Complex.I * ((Real.pi : ℂ) + -(2 * Real.pi) / (2 * 4))) =
      Complex.exp (Complex.I * (3 * Real.pi / 4)) := by congr 1; ring
  have h3 : Complex.exp (Complex.I * (-(2 * (Real.pi : ℂ) * 2) / (2 * 4))) = -Complex.I := by
    rw [show Complex.I * (-(2 * (Real.pi : ℂ) * 2) / (2 * 4)) =
      -((Real.pi / 2 : ℂ) * Complex.I) by ring, exp_neg_pi_div_two_mul_I]
  have h4 : Complex.exp (Complex.I * ((Real.pi : ℂ) + -(2 * Real.pi * 2) / (2 * 4))) =
      Complex.I := by
    rw [show Complex.I * ((Real.pi : ℂ) + -(2 * Real.pi * 2) / (2 * 4)) =
      (Real.pi / 2 : ℂ) * Complex.I by ring, Complex.exp_pi_div_two_mul_I]
  have h5 : Complex.exp (Complex.I * (-(2 * (Real.pi : ℂ) * 3) / (2 * 4))) =
      Complex.exp (-Complex.I * (3 * Real.pi / 4)) := by congr 1; ring
  have h6 : Complex.exp (Complex.I * ((Real.pi : ℂ) + -(2 * Real.pi * 3) / (2 * 4))) =
      Complex.exp (Complex.I * (Real.pi / 4)) := by congr 1; ring
  fin_cases i <;> fin_cases k <;>
    simp [blockDiagTwo_apply, couplerPhaseBlock_apply, exp_I_mul_pi, h1, h2, h3, h4, h5, h6]

/-- Butterfly conjugation equivalence
$\tilde{\mathbf{P}}_{2M} \tilde{\mathbf{D}}_{2M} \tilde{\mathbf{P}}_{2M}^T = \frac{1}{\sqrt{2}}
\begin{bmatrix} \mathbf{I}_M & \mathbf{\Omega}_M \\ \mathbf{I}_M & -\mathbf{\Omega}_M
\end{bmatrix}$. -/
theorem oddEvenPerm_conj_dftLayerBlock (M : ℕ) :
    oddEvenPerm (2 * M) * dftLayerBlock (2 * M) * (oddEvenPerm (2 * M))ᵀ =
      dftFFTButterfly M := by
  rw [dftLayerBlock_two_mul, oddEvenPerm_conj_blockDiagTwo, dftFFTButterfly_def, ← castDim_smul]
  congr 1; ext i k
  simp only [Matrix.smul_apply, submatrix_apply, smul_eq_mul]
  rcases h1 : finSumFinEquiv.symm i with i₁ | i₂ <;>
    rcases h2 : finSumFinEquiv.symm k with k₁ | k₂ <;>
    simp only [couplerPhaseBlock_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      sub_zero, add_zero]
  · simp [Matrix.one_apply, Matrix.diagonal_apply]
  · simp only [Matrix.fromBlocks_apply₁₂, Matrix.diagonal_apply, dftTwiddleDiag_apply]
    split_ifs with h
    · subst h; congr 1; push_cast; ring_nf
    · simp
  · simp [Matrix.one_apply, Matrix.diagonal_apply]
  · simp only [Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.diagonal_apply,
      dftTwiddleDiag_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    split_ifs with h
    · subst h
      have ha : Complex.I * ((Real.pi + -2 * Real.pi * (i₂.val : ℝ) /
            (2 * (M : ℝ)) : ℝ) : ℂ) =
          Real.pi * Complex.I + (-2 * Real.pi * Complex.I * (i₂.val : ℂ) / (2 * (M : ℂ))) := by
        push_cast; ring
      rw [ha, Complex.exp_add, Complex.exp_pi_mul_I]; ring
    · simp

/-- Recursive Kronecker decomposition
$\mathbf{F}_{2^{m+1}} = \tilde{\mathbf{P}}_{2^{m+1}} \tilde{\mathbf{D}}_{2^{m+1}}
\tilde{\mathbf{P}}_{2^{m+1}}^T (\mathbf{I}_2 \otimes \mathbf{F}_{2^m})
\tilde{\mathbf{P}}_{2^{m+1}}$. -/
theorem dftMatrix_pow_two_succ (m : ℕ) :
    Matrix.dftMatrix (2 ^ (m + 1)) =
      oddEvenPerm (2 ^ (m + 1)) * dftLayerBlock (2 ^ (m + 1)) * (oddEvenPerm (2 ^ (m + 1)))ᵀ *
        castDim (pow_succ' 2 m).symm
          (kroneckerFin (1 : Matrix (Fin 2) (Fin 2) ℂ) (Matrix.dftMatrix (2 ^ m))) *
        oddEvenPerm (2 ^ (m + 1)) := by
  have h2 : 2 * 2 ^ m = 2 ^ (m + 1) := (pow_succ' 2 m).symm
  have : NeZero (2 ^ m) := ⟨pow_ne_zero m two_ne_zero⟩
  have hfft := dftMatrix_two_mul_fft (2 ^ m)
  rw [← oddEvenPerm_conj_dftLayerBlock (2 ^ m), ← kroneckerFin_two_left_one] at hfft
  have hcast := congr_arg (castDim h2) hfft
  rw [castDim_dftMatrix h2, ← castDim_mul, ← castDim_mul, ← castDim_mul, ← castDim_mul,
    ← castDim_transpose, castDim_oddEvenPerm h2, castDim_dftLayerBlock h2] at hcast
  exact hcast

/-! ### Proposition 3: Layered Coupler-Phase Decomposition of the DFT -/

/-- Embedding $\mathbf{I}_{2^{L-m}} \otimes \mathbf{A} \in \mathbb{C}^{2^L \times 2^L}$ for
$m \le L$. -/
def kronIdPow {L m : ℕ} (h : m ≤ L) (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) :
    Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℂ :=
  castDim (by rw [← pow_add, Nat.sub_add_cancel h])
    (kroneckerFin (1 : Matrix (Fin (2 ^ (L - m))) (Fin (2 ^ (L - m))) ℂ) A)

theorem kronIdPow_def {L m : ℕ} (h : m ≤ L) (A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) :
    kronIdPow h A =
      castDim (by rw [← pow_add, Nat.sub_add_cancel h])
        (kroneckerFin (1 : Matrix (Fin (2 ^ (L - m))) (Fin (2 ^ (L - m))) ℂ) A) := rfl

private theorem kronIdPow_refl (L : ℕ) (A : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℂ) :
    kronIdPow (le_refl L) A = A := by
  rw [kronIdPow_def]
  have hpow : 2 ^ (L - L) = 1 := by simp
  have he : 2 ^ (L - L) * 2 ^ L = 2 ^ L := by rw [← pow_add, Nat.sub_add_cancel (le_refl L)]
  have h0 : ∀ x : Fin (2 ^ (L - L)), x.val = 0 := fun x ↦ by
    have hlt : x.val < 1 := hpow ▸ x.isLt; omega
  ext i k; simp only [castDim_apply, kroneckerFin_apply]
  rw [show (Fin.cast he.symm i).divNat = (Fin.cast he.symm k).divNat from
      Fin.ext ((h0 _).trans (h0 _).symm), Matrix.one_apply_eq, one_mul,
    show (Fin.cast he.symm i).modNat = i from Fin.ext (Nat.mod_eq_of_lt i.isLt),
    show (Fin.cast he.symm k).modNat = k from Fin.ext (Nat.mod_eq_of_lt k.isLt)]

private theorem kronIdPow_succ {m k : ℕ} (h : k ≤ m) (A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) :
    castDim (pow_succ' 2 m).symm
        (kroneckerFin (1 : Matrix (Fin 2) (Fin 2) ℂ) (kronIdPow h A)) =
      kronIdPow (Nat.le_succ_of_le h) A := by
  rw [kronIdPow_def, kronIdPow_def, castDim_kroneckerFin_right, kroneckerFin_one_kroneckerFin_one,
    castDim_trans, castDim_trans]
  have hpow : 2 * 2 ^ (m - k) = 2 ^ (m + 1 - k) := by
    rw [show m + 1 - k = 1 + (m - k) by omega, pow_add, pow_one]
  rw [← castDim_one hpow, castDim_kroneckerFin_left, castDim_trans]

private theorem isPermutationMatrix_kronIdPow {L m : ℕ} (h : m ≤ L)
    {A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ} (hA : Matrix.IsPermutationMatrix A) :
    Matrix.IsPermutationMatrix (kronIdPow h A) :=
  isPermutationMatrix_castDim _ (isPermutationMatrix_kroneckerFin isPermutationMatrix_one hA)

/-- Initial permutation $\mathbf{P}_0 = \prod_{\ell=1}^L (\mathbf{I}_{2^{L-\ell}} \otimes
\tilde{\mathbf{P}}_{2^\ell})$ with $\ell = 1$ on the left and $\ell = L$ on the right. -/
def dftPermZero (L : ℕ) : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℂ :=
  ((List.range L).map fun k ↦
    if h : k + 1 ≤ L then kronIdPow h (oddEvenPerm (2 ^ (k + 1))) else 1).prod

theorem dftPermZero_def (L : ℕ) :
    dftPermZero L = ((List.range L).map fun k ↦
      if h : k + 1 ≤ L then kronIdPow h (oddEvenPerm (2 ^ (k + 1))) else 1).prod := rfl

@[simp] theorem dftPermZero_zero : dftPermZero 0 = 1 := rfl

private theorem list_prod_castDim_kroneckerFin_one {N M : ℕ} (h : 2 * N = M)
    (l : List (Matrix (Fin N) (Fin N) ℂ)) :
    (l.map fun A ↦ castDim h (kroneckerFin (1 : Matrix (Fin 2) (Fin 2) ℂ) A)).prod =
      castDim h (kroneckerFin (1 : Matrix (Fin 2) (Fin 2) ℂ) l.prod) := by
  induction l with
  | nil => simp [kroneckerFin_one]
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, ih, castDim_mul, kroneckerFin_mul, Matrix.mul_one]

theorem dftPermZero_succ (m : ℕ) :
    dftPermZero (m + 1) =
      castDim (pow_succ' 2 m).symm
          (kroneckerFin (1 : Matrix (Fin 2) (Fin 2) ℂ) (dftPermZero m)) *
        oddEvenPerm (2 ^ (m + 1)) := by
  rw [dftPermZero_def, List.range_succ, List.map_append, List.prod_append, List.map_singleton,
    List.prod_singleton]
  simp only [le_refl, ↓reduceDIte, kronIdPow_refl]; congr 1
  have hmap :
      (List.range m).map (fun k ↦
          if h : k + 1 ≤ m + 1 then kronIdPow h (oddEvenPerm (2 ^ (k + 1))) else 1) =
        ((List.range m).map fun k ↦
          if h : k + 1 ≤ m then kronIdPow h (oddEvenPerm (2 ^ (k + 1))) else 1).map
            (fun A ↦ castDim (pow_succ' 2 m).symm
              (kroneckerFin (1 : Matrix (Fin 2) (Fin 2) ℂ) A)) := by
    rw [List.map_map]; refine List.map_congr_left fun k hk ↦ ?_
    have hklt : k < m := List.mem_range.mp hk
    dsimp only [Function.comp_def]
    simp only [(by omega : k + 1 ≤ m + 1), (by omega : k + 1 ≤ m), ↓reduceDIte, kronIdPow_succ]
  rw [hmap, list_prod_castDim_kroneckerFin_one, dftPermZero_def]

theorem isPermutationMatrix_dftPermZero (L : ℕ) : Matrix.IsPermutationMatrix (dftPermZero L) := by
  rw [dftPermZero_def]
  have hmem : ∀ P ∈ (List.range L).map (fun k ↦
      if h : k + 1 ≤ L then kronIdPow h (oddEvenPerm (2 ^ (k + 1))) else 1),
      Matrix.IsPermutationMatrix P := by
    intro P hP; rcases List.mem_map.mp hP with ⟨k, _, rfl⟩
    split_ifs
    · exact isPermutationMatrix_kronIdPow _ (isPermutationMatrix_oddEvenPerm _)
    · exact isPermutationMatrix_one
  generalize ((List.range L).map fun k ↦
      if h : k + 1 ≤ L then kronIdPow h (oddEvenPerm (2 ^ (k + 1))) else 1) = xs at hmem
  induction xs with
  | nil => exact isPermutationMatrix_one
  | cons a t ih =>
    rw [List.prod_cons]
    exact isPermutationMatrix_mul (hmem a List.mem_cons_self)
      (ih fun P hP ↦ hmem P (List.mem_cons_of_mem a hP))

/-- Permutation matrix $\mathbf{P}_\ell$ for $\ell = 0, \dots, L$ in the layered DFT
decomposition. -/
def dftPerm (L ℓ : ℕ) : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℂ :=
  if ℓ = 0 then dftPermZero L
  else if hlt : ℓ < L then
    kronIdPow (Nat.succ_le_of_lt hlt) (oddEvenPerm (2 ^ (ℓ + 1)))ᵀ *
      kronIdPow hlt.le (oddEvenPerm (2 ^ ℓ))
  else if ℓ = L then oddEvenPerm (2 ^ L)
  else 1

theorem dftPerm_def (L ℓ : ℕ) :
    dftPerm L ℓ = if ℓ = 0 then dftPermZero L else if hlt : ℓ < L then
      kronIdPow (Nat.succ_le_of_lt hlt) (oddEvenPerm (2 ^ (ℓ + 1)))ᵀ *
        kronIdPow hlt.le (oddEvenPerm (2 ^ ℓ))
      else if ℓ = L then oddEvenPerm (2 ^ L) else 1 := rfl

@[simp] theorem dftPerm_zero (L : ℕ) : dftPerm L 0 = dftPermZero L := by simp [dftPerm_def]

theorem dftPerm_of_lt {L ℓ : ℕ} (h0 : ℓ ≠ 0) (hlt : ℓ < L) :
    dftPerm L ℓ =
      kronIdPow (Nat.succ_le_of_lt hlt) (oddEvenPerm (2 ^ (ℓ + 1)))ᵀ *
        kronIdPow hlt.le (oddEvenPerm (2 ^ ℓ)) := by
  simp [dftPerm_def, h0, hlt]

theorem dftPerm_self {L : ℕ} (hL : 1 ≤ L) : dftPerm L L = oddEvenPerm (2 ^ L) := by
  rw [dftPerm_def]; split_ifs <;> first | omega | rfl

/-- Block-diagonal layer $\mathbf{D}_\ell = \mathbf{I}_{2^{L-\ell}} \otimes
\tilde{\mathbf{D}}_{2^\ell}$ for $1 \le \ell \le L$. -/
noncomputable def dftDiag (L ℓ : ℕ) : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℂ :=
  if h : 1 ≤ ℓ ∧ ℓ ≤ L then kronIdPow h.2 (dftLayerBlock (2 ^ ℓ)) else 1

theorem dftDiag_def (L ℓ : ℕ) :
    dftDiag L ℓ =
      if h : 1 ≤ ℓ ∧ ℓ ≤ L then kronIdPow h.2 (dftLayerBlock (2 ^ ℓ)) else 1 := rfl

theorem dftDiag_of_mem {L ℓ : ℕ} (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ L) :
    dftDiag L ℓ = kronIdPow hℓ (dftLayerBlock (2 ^ ℓ)) := by
  simp [dftDiag_def, h1, hℓ]

theorem dftDiag_self {L : ℕ} (hL : 1 ≤ L) : dftDiag L L = dftLayerBlock (2 ^ L) := by
  rw [dftDiag_of_mem hL (le_refl L), kronIdPow_refl]

private theorem kroneckerFin_one_left_mul {K N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    kroneckerFin (1 : Matrix (Fin K) (Fin K) ℂ) (A * B) =
      kroneckerFin (1 : Matrix (Fin K) (Fin K) ℂ) A *
        kroneckerFin (1 : Matrix (Fin K) (Fin K) ℂ) B := by
  rw [kroneckerFin_mul, Matrix.mul_one]

private theorem alternatingLayerProd_kronecker_right {N M : ℕ} (h : 2 * N = M)
    (k : ℕ) (P D : ℕ → Matrix (Fin N) (Fin N) ℂ) (Q : Matrix (Fin M) (Fin M) ℂ) :
    castDim h (kroneckerFin (1 : Matrix (Fin 2) (Fin 2) ℂ) (alternatingLayerProd k P D)) * Q =
      alternatingLayerProd k
        (fun ℓ ↦ if ℓ = 0 then
            castDim h (kroneckerFin (1 : Matrix (Fin 2) (Fin 2) ℂ) (P 0)) * Q
          else castDim h (kroneckerFin (1 : Matrix (Fin 2) (Fin 2) ℂ) (P ℓ)))
        (fun ℓ ↦ castDim h (kroneckerFin (1 : Matrix (Fin 2) (Fin 2) ℂ) (D ℓ))) := by
  induction k with
  | zero => simp
  | succ j ih =>
    rw [alternatingLayerProd_succ, kroneckerFin_one_left_mul, kroneckerFin_one_left_mul,
      ← castDim_mul, ← castDim_mul, Matrix.mul_assoc, Matrix.mul_assoc, ih,
      alternatingLayerProd_succ, ← Matrix.mul_assoc]
    simp

/-- Layered coupler-phase decomposition $\mathbf{F}_{2^L} = \mathbf{P}_L \mathbf{D}_L \cdots
\mathbf{P}_1 \mathbf{D}_1 \mathbf{P}_0$ of the $2^L \times 2^L$ DFT matrix for $L \ge 1$. -/
theorem dftMatrix_eq_alternatingLayerProd (L : ℕ) (hL : 1 ≤ L) :
    Matrix.dftMatrix (2 ^ L) = alternatingLayerProd L (dftPerm L) (dftDiag L) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
  clear hL
  induction m with
  | zero =>
    simp only [Nat.zero_add, alternatingLayerProd_one, dftPerm_self (le_refl 1),
      dftDiag_self (le_refl 1), dftPerm_zero, dftPermZero_def, List.range_one, List.map_singleton,
      List.prod_singleton, le_refl, ↓reduceDIte, kronIdPow_refl]
    rw [show (2 ^ 1 : ℕ) = 2 from rfl, oddEvenPerm_two, Matrix.one_mul, Matrix.mul_one,
      dftMatrix_two, dftLayerBlock_two]
  | succ k ih =>
    have h2 : 2 * 2 ^ (k + 1) = 2 ^ (k + 1 + 1) := (pow_succ' 2 (k + 1)).symm
    have hP_top : dftPerm (k + 1 + 1) (k + 1) =
        (oddEvenPerm (2 ^ (k + 1 + 1)))ᵀ *
          castDim h2 (kroneckerFin (1 : Matrix (Fin 2) (Fin 2) ℂ) (dftPerm (k + 1) (k + 1))) := by
      rw [dftPerm_of_lt (by omega) (by omega), dftPerm_self (by omega), kronIdPow_refl]
      conv_rhs => rw [← kronIdPow_refl (k + 1) (oddEvenPerm (2 ^ (k + 1)))]
      rw [kronIdPow_succ]
    have hD_top : dftDiag (k + 1 + 1) (k + 1) =
        castDim h2 (kroneckerFin (1 : Matrix (Fin 2) (Fin 2) ℂ) (dftDiag (k + 1) (k + 1))) := by
      rw [dftDiag_self (by omega), dftDiag_of_mem (by omega) (by omega)]
      conv_rhs => rw [← kronIdPow_refl (k + 1) (dftLayerBlock (2 ^ (k + 1)))]
      rw [kronIdPow_succ]
    rw [dftMatrix_pow_two_succ (k + 1), ih, Matrix.mul_assoc _ _ (oddEvenPerm (2 ^ (k + 1 + 1))),
      alternatingLayerProd_kronecker_right h2]
    rw [alternatingLayerProd_succ, alternatingLayerProd_succ]
    conv_rhs => rw [alternatingLayerProd_succ]
    simp only [Nat.succ_eq_add_one, Nat.add_one_ne_zero, ↓reduceIte, Matrix.mul_assoc]
    rw [dftPerm_self (by omega : 1 ≤ k + 1 + 1), dftDiag_self (by omega : 1 ≤ k + 1 + 1)]
    congr 2
    rw [← Matrix.mul_assoc (oddEvenPerm (2 ^ (k + 1 + 1)))ᵀ, ← hP_top]
    congr 1
    rw [← hD_top]
    congr 1; refine alternatingLayerProd_congr k ?_ ?_
    · intro ℓ hℓ
      by_cases h0 : ℓ = 0
      · subst h0; simp [dftPerm_zero, dftPermZero_succ]
      · simp only [h0, ↓reduceIte]
        rw [dftPerm_of_lt h0 (by omega : ℓ < k + 1), dftPerm_of_lt h0 (by omega : ℓ < k + 1 + 1),
          kroneckerFin_one_left_mul, ← castDim_mul, kronIdPow_succ (by omega),
          kronIdPow_succ (by omega)]
    · intro ℓ h1 h2'
      rw [dftDiag_of_mem h1 (by omega : ℓ ≤ k + 1), dftDiag_of_mem h1 (by omega : ℓ ≤ k + 1 + 1),
        kronIdPow_succ (by omega)]

/-! ### Implementability of the DFT & Coupler Count -/

/-- Every permutation factor $\mathbf{P}_\ell$ ($0 \le \ell \le L$) in the layered DFT
decomposition is a permutation matrix. -/
theorem isPermutationMatrix_dftPerm (L ℓ : ℕ) (hℓ : ℓ ≤ L) :
    Matrix.IsPermutationMatrix (dftPerm L ℓ) := by
  by_cases h0 : ℓ = 0
  · subst h0; rw [dftPerm_zero]; exact isPermutationMatrix_dftPermZero L
  · rcases Nat.eq_or_lt_of_le hℓ with rfl | hlt
    · rw [dftPerm_self (by omega)]; exact isPermutationMatrix_oddEvenPerm _
    · rw [dftPerm_of_lt h0 hlt]
      exact isPermutationMatrix_mul
        (isPermutationMatrix_kronIdPow _ (isPermutationMatrix_transpose
          (isPermutationMatrix_oddEvenPerm _)))
        (isPermutationMatrix_kronIdPow _ (isPermutationMatrix_oddEvenPerm _))

private theorem kroneckerFin_one_blockDiagTwo (K M : ℕ) [NeZero M]
    (B : Fin M → Matrix (Fin 2) (Fin 2) ℂ) :
    kroneckerFin (1 : Matrix (Fin K) (Fin K) ℂ) (blockDiagTwo M B) =
      castDim (by ring : 2 * (K * M) = K * (2 * M))
        (blockDiagTwo (K * M) (fun c ↦ B ⟨c.val % M, Nat.mod_lt _ (NeZero.pos M)⟩)) := by
  have hM : 0 < M := NeZero.pos M
  ext i k
  simp only [kroneckerFin_apply, castDim_apply, blockDiagTwo_apply, Matrix.one_apply, Fin.ext_iff,
    Fin.val_cast]
  have hdiv2 : ∀ x : ℕ, x / 2 = (x / (2 * M)) * M + (x % (2 * M)) / 2 := fun x ↦ by
    have h1 := Nat.div_add_mod' x (2 * M)
    have h2 : x = 2 * ((x / (2 * M)) * M) + x % (2 * M) := by linarith
    conv_lhs => rw [h2]; rw [Nat.mul_add_div (by positivity : 0 < 2)]
  have him : (i.val % (2 * M)) / 2 < M := by
    have := Nat.mod_lt i.val (by positivity : 0 < 2 * M); omega
  have hkm : (k.val % (2 * M)) / 2 < M := by
    have := Nat.mod_lt k.val (by positivity : 0 < 2 * M); omega
  have hiff : i.val / 2 = k.val / 2 ↔
      i.val / (2 * M) = k.val / (2 * M) ∧ (i.val % (2 * M)) / 2 = (k.val % (2 * M)) / 2 := by
    refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [hdiv2 i.val, hdiv2 k.val, h1, h2]⟩
    rw [hdiv2 i.val, hdiv2 k.val] at h
    have hd : i.val / (2 * M) = k.val / (2 * M) := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hs := Nat.mul_le_mul_right M hlt; rw [Nat.succ_mul] at hs; omega
      · have hs := Nat.mul_le_mul_right M hlt; rw [Nat.succ_mul] at hs; omega
    exact ⟨hd, by nlinarith⟩
  change (if i.val / (2 * M) = k.val / (2 * M) then 1 else 0) *
      (if (i.val % (2 * M)) / 2 = (k.val % (2 * M)) / 2 then
        B ⟨(i.val % (2 * M)) / 2, him⟩ ⟨(i.val % (2 * M)) % 2, Nat.mod_lt _ (by positivity)⟩
          ⟨(k.val % (2 * M)) % 2, Nat.mod_lt _ (by positivity)⟩ else 0) =
    if i.val / 2 = k.val / 2 then
      B ⟨(i.val / 2) % M, Nat.mod_lt _ hM⟩ ⟨i.val % 2, Nat.mod_lt _ (by positivity)⟩
        ⟨k.val % 2, Nat.mod_lt _ (by positivity)⟩ else 0
  by_cases h1 : i.val / (2 * M) = k.val / (2 * M) <;>
    by_cases h2 : (i.val % (2 * M)) / 2 = (k.val % (2 * M)) / 2
  · have hik : i.val / 2 = k.val / 2 := hiff.mpr ⟨h1, h2⟩
    have hmod_block_k : (k.val / 2) % M = (k.val % (2 * M)) / 2 := by
      calc (k.val / 2) % M
        _ = ((k.val / (2 * M)) * M + (k.val % (2 * M)) / 2) % M := by rw [hdiv2 k.val]
        _ = (M * (k.val / (2 * M)) + (k.val % (2 * M)) / 2) % M := by
            rw [Nat.mul_comm (k.val / (2 * M)) M]
        _ = (k.val % (2 * M)) / 2 := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hkm]
    have hbk : (⟨(k.val % (2 * M)) / 2, hkm⟩ : Fin M) =
        ⟨(k.val / 2) % M, Nat.mod_lt _ hM⟩ := Fin.ext hmod_block_k.symm
    have hi2 : (⟨(i.val % (2 * M)) % 2, Nat.mod_lt _ (by positivity)⟩ : Fin 2) =
        ⟨i.val % 2, Nat.mod_lt _ (by positivity)⟩ := Fin.ext (Nat.mod_mod_of_dvd i.val ⟨M, rfl⟩)
    have hk2 : (⟨(k.val % (2 * M)) % 2, Nat.mod_lt _ (by positivity)⟩ : Fin 2) =
        ⟨k.val % 2, Nat.mod_lt _ (by positivity)⟩ := Fin.ext (Nat.mod_mod_of_dvd k.val ⟨M, rfl⟩)
    simp only [h1, h2, hik, ↓reduceIte, one_mul, hi2, hk2]; rw [hbk]
  · have hne : i.val / 2 ≠ k.val / 2 := fun h ↦ h2 (hiff.mp h).2
    simp only [h1, h2, hne, ↓reduceIte, mul_zero]
  · have hne : i.val / 2 ≠ k.val / 2 := fun h ↦ h1 (hiff.mp h).1
    simp only [h1, hne, ↓reduceIte, zero_mul]
  · have hne : i.val / 2 ≠ k.val / 2 := fun h ↦ h1 (hiff.mp h).1
    simp only [h1, hne, ↓reduceIte, zero_mul]

/-- Explicit `layerBlockDiag` form of $\mathbf{D}_\ell$ for $1 \le \ell \le L$, with $C_\ell =
2^{L-1}$, $S_\ell = 0$, $\theta_{\ell,c,11} = \theta_{\ell,c,21} = 0$, and
$\theta_{\ell,c,12} = -2\pi (c \bmod 2^{\ell-1}) / 2^\ell$. -/
theorem dftDiag_eq_layerBlockDiag (L ℓ : ℕ) (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ L) :
    dftDiag L ℓ =
      layerBlockDiag (2 ^ (L - 1)) 0
        (by rw [add_zero, ← pow_succ', Nat.sub_add_cancel (h1.trans hℓ)])
        (fun _ ↦ 0)
        (fun c ↦ -2 * Real.pi * ((c.val % 2 ^ (ℓ - 1) : ℕ) : ℝ) / (2 ^ ℓ : ℝ))
        (fun _ ↦ 0) Fin.elim0 := by
  have h2l : 2 ^ ℓ = 2 * 2 ^ (ℓ - 1) := by rw [← pow_succ', Nat.sub_add_cancel h1]
  have hpow : 2 ^ (L - ℓ) * 2 ^ (ℓ - 1) = 2 ^ (L - 1) := by rw [← pow_add]; congr 1; omega
  have : NeZero (2 ^ (ℓ - 1)) := ⟨pow_ne_zero _ two_ne_zero⟩
  rw [dftDiag_of_mem h1 hℓ, kronIdPow_def, ← castDim_dftLayerBlock h2l.symm,
    castDim_kroneckerFin_right, dftLayerBlock_two_mul, kroneckerFin_one_blockDiagTwo,
    castDim_trans, castDim_trans, layerBlockDiag_def]
  have h2lR : (2 : ℝ) * (2 ^ (ℓ - 1) : ℕ) = (2 ^ ℓ : ℝ) := by exact_mod_cast h2l.symm
  have h2L : 2 * 2 ^ (L - 1) = 2 ^ L := by rw [← pow_succ', Nat.sub_add_cancel (h1.trans hℓ)]
  ext i k
  simp only [castDim_apply, blockDiagTwo_apply, diagBlock_apply, Fin.val_cast,
    (by omega : i.val < 2 * 2 ^ (L - 1)), (by omega : k.val < 2 * 2 ^ (L - 1)), ↓reduceDIte]
  by_cases hik : i.val / 2 = k.val / 2
  · simp only [hik, ↓reduceIte, h2lR]
  · simp [hik]

/-- Every $\mathbf{D}_\ell$ ($1 \le \ell \le L$) satisfies `IsLayerBlockDiag`. -/
theorem isLayerBlockDiag_dftDiag (L ℓ : ℕ) (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ L) :
    IsLayerBlockDiag (dftDiag L ℓ) := by
  rw [dftDiag_eq_layerBlockDiag L ℓ h1 hℓ]; exact isLayerBlockDiag_of_layerBlockDiag _ _ _ _ _ _ _

/-- Explicit three-stage synthesis of each $2 \times 2$ DFT coupler-phase block with
$\alpha_{\ell,c} = 0$, $\beta_{\ell,c} = \pi/2 - 2\pi(c \bmod 2^{\ell-1})/2^\ell$, and
$\gamma_{\ell,c} = -\pi/2$. -/
theorem dftCouplerBlock_synthesis (ℓ c : ℕ) :
    diagBlock (phaseShifterTransmission (-Real.pi / 2)) interconnectionTransmission *
        hybridCouplerTransmission *
        diagBlock (phaseShifterTransmission 0)
          (phaseShifterTransmission
            (Real.pi / 2 - 2 * Real.pi * ((c % 2 ^ (ℓ - 1) : ℕ) : ℝ) / (2 ^ ℓ : ℝ))) =
      couplerPhaseBlock 0 (-2 * Real.pi * ((c % 2 ^ (ℓ - 1) : ℕ) : ℝ) / (2 ^ ℓ : ℝ)) 0 := by
  have h := couplerPhaseBlock_synthesis 0
    (-2 * Real.pi * ((c % 2 ^ (ℓ - 1) : ℕ) : ℝ) / (2 ^ ℓ : ℝ)) 0
  simpa [sub_eq_add_neg, add_zero, zero_sub, neg_div] using h

/-- For every $L \ge 1$, the $2^L \times 2^L$ DFT matrix admits `HasCouplerPhaseDecomposition`. -/
theorem hasCouplerPhaseDecomposition_dftMatrix (L : ℕ) (hL : 1 ≤ L) :
    HasCouplerPhaseDecomposition (Matrix.dftMatrix (2 ^ L)) :=
  ⟨L, dftPerm L, dftDiag L, fun ℓ hℓ ↦ isPermutationMatrix_dftPerm L ℓ hℓ,
    fun ℓ h1 hℓ ↦ isLayerBlockDiag_dftDiag L ℓ h1 hℓ, dftMatrix_eq_alternatingLayerProd L hL⟩

/-- A matched reciprocal microwave network realizing the $2^L \times 2^L$ DFT matrix ($L \ge 1$)
is implementable with hybrid couplers and phase shifters. -/
theorem isImplementableNetwork_dftMatrix (L : ℕ) (hL : 1 ≤ L) :
    IsImplementableNetwork (matchedReciprocalScattering (Matrix.dftMatrix (2 ^ L))) :=
  (isImplementableNetwork_matchedReciprocal_iff _).mpr
    (hasCouplerPhaseDecomposition_dftMatrix L hL)

/-- An implementable network with transmission scattering matrix $\mathbf{F}_{2^L}$ computes
$\mathbf{v}_2 = \frac{1}{2} \mathbf{F}_{2^L} \mathbf{u}$ ($Z_0 \neq 0$). -/
theorem dftNetwork_milac_computes_dft (L : ℕ) {Z₀ : ℂ} (hZ₀ : Z₀ ≠ 0)
    {v₁ v₂ i₁ i₂ a₁ a₂ b₁ b₂ u : Fin (2 ^ L) → ℂ}
    (hv₁ : v₁ = portVoltage a₁ b₁) (hi₁ : i₁ = portCurrent Z₀ a₁ b₁)
    (hOhm₁ : v₁ = u - Z₀ • i₁) (hv₂ : v₂ = portVoltage a₂ b₂) (hi₂ : i₂ = portCurrent Z₀ a₂ b₂)
    (hOhm₂ : v₂ = -(Z₀ • i₂))
    (hS : Sum.elim b₁ b₂ = (matchedReciprocalScattering (Matrix.dftMatrix (2 ^ L))).mulVec
      (Sum.elim a₁ a₂)) :
    v₂ = (2 : ℂ)⁻¹ • (Matrix.dftMatrix (2 ^ L)).mulVec u := by
  simpa [← transmissionMatrix_def, transmissionMatrix_matchedReciprocalScattering] using
    milac_outputVoltage_eq hZ₀ (matchedReciprocalScattering (Matrix.dftMatrix (2 ^ L)))
      hv₁ hi₁ hOhm₁ hv₂ hi₂ hOhm₂ hS

/-- Total number of hybrid couplers $C^{\mathrm{DFT}} = L \cdot 2^{L-1}$ required for the
$2^L \times 2^L$ DFT network. -/
def dftCouplerCount (L : ℕ) : ℕ := L * 2 ^ (L - 1)

theorem dftCouplerCount_def (L : ℕ) : dftCouplerCount L = L * 2 ^ (L - 1) := rfl

/-- Summing $2^{L-1}$ couplers per layer across layers $\ell = 1, \dots, L$ gives
$2^{L-1} L$. -/
theorem sum_dftLayerCouplers_eq (L : ℕ) : ∑ _ℓ ∈ Finset.Icc 1 L, 2 ^ (L - 1) = 2 ^ (L - 1) * L := by
  simp [Finset.sum_const, Nat.card_Icc, mul_comm]

theorem dftCouplerCount_eq_sum (L : ℕ) :
    dftCouplerCount L = ∑ _ℓ ∈ Finset.Icc 1 L, 2 ^ (L - 1) := by
  rw [sum_dftLayerCouplers_eq, dftCouplerCount_def, mul_comm]

theorem two_mul_dftCouplerCount (L : ℕ) (hL : 1 ≤ L) :
    2 * dftCouplerCount L = L * 2 ^ L := by
  rw [dftCouplerCount_def, mul_left_comm, ← pow_succ', Nat.sub_add_cancel hL]

end Papers.arxiv_2603_24604
