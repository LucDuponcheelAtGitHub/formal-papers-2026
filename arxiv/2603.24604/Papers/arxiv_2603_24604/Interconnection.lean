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
public import Papers.arxiv_2603_24604.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic

/-!
# Analog Computing with Hybrid Couplers and Phase Shifters: Interconnections and Wave Model

This module formalizes the multiport MiLAC transfer equation (Section II), matrix block and
Kronecker conjugation identities (including the odd-even permutation identities), component
losslessness and reciprocity (Definitions 1–4), and the series and parallel scattering matrix
derivations for general and matched networks (Propositions 1–2, Corollaries 1–2, Appendices A–B)
from *"Analog Computing with Hybrid Couplers and Phase Shifters"* (`arXiv:2603.24604v2`), in Lean
with standard Lean axioms.

## Main declarations
- `inputIncidentWave_eq_half_source`, `outputIncidentWave_eq_zero`,
  `outputReflectedWave_eq_voltage`, `reflectedOutput_eq_toBlocks₂₁_mulVec`,
  `milac_outputVoltage_eq`: Multiport MiLAC wave model and
  $\mathbf{v}_2 = \frac{1}{2}\mathbf{S}_{21}\mathbf{u}$.
- `diagBlock_assoc`, `kroneckerFin_two_left_one`, `kroneckerFin_assoc`,
  `kroneckerFin_one_kroneckerFin_one`, `oddEvenPerm_apply_of_even`, `oddEvenPerm_mulVec`,
  `blockDiagTwo_const`, `oddEvenPerm_conj_blockDiagTwo`,
  `oddEvenPerm_conj_kroneckerFin_one_left`: Matrix structural identities.
- `eq_matchedReciprocalScattering_of_isMatched_of_transpose_eq`,
  `hybridCouplerScattering_mem_unitaryGroup`, `phaseShifterScattering_mem_unitaryGroup`,
  `interconnectionScattering_mem_unitaryGroup`, `permNetworkScattering_mem_unitaryGroup`,
  `hybridCoupler_outputWaves`, `isPermutationMatrix_examplePermMatrix4`,
  `permNetworkScattering_mulVec`, `permNetwork_interconnection_iff`,
  `examplePermMatrix4_mulVec`, `permNetwork_interconnection_erratum_counterexample`:
  Component properties and permutation port interconnections.
- `seriesScattering_wave_eq`, `parallelScattering_wave_eq`, `seriesScattering_matched`,
  `IsMatchedScattering.series`, `transmissionMatrix_seriesScattering_matched`,
  `parallelScattering_matched`, `IsMatchedScattering.parallel`,
  `transmissionMatrix_parallelScattering_matched`: Series and parallel scattering theorems.

## Source correspondence
- Section II, Eqs. (1)–(5): `milac_outputVoltage_eq`.
- Section III, Definitions 1–4, Eq. (`eq:Pexample`), Fig. 2(e),
  Propositions 1–2, Corollaries 1–2, Appendices A–B: `permNetwork_interconnection_iff`,
  `examplePermMatrix4_mulVec`, `seriesScattering_wave_eq`, `parallelScattering_wave_eq`,
  `seriesScattering_matched`, `parallelScattering_matched`.

## Formalization Notes
- `main.tex:334` (Section III, discussion of Definition 4): states that port $i$ and port
  $N + k$ are interconnected iff $[\mathbf{P}]_{i,k} = 1$; under Definition 4
  ($\mathbf{S}_{21} = \mathbf{P}$, $\mathbf{S}_{12} = \mathbf{P}^T$) and Eq. (`eq:Pexample`) /
  Fig. 2(e), port $i$ connects to port $N + k$ iff $[\mathbf{P}]_{k,i} = 1$ (equivalently
  $[\mathbf{P}^T]_{i,k} = 1$), as verified in `permNetwork_interconnection_iff` and
  `permNetwork_interconnection_erratum_counterexample`.
-/
@[expose] public section
namespace Papers.arxiv_2603_24604

open Matrix
open scoped Matrix Kronecker

/-! ### Section II: Multiport MiLAC Transfer Equation -/

/-- Input incident wave relation $\mathbf{a}_1 = \frac{1}{2}\mathbf{u}$ from
$\mathbf{v}_1 = \mathbf{u} - Z_0 \mathbf{i}_1$ ($Z_0 \neq 0$). -/
theorem inputIncidentWave_eq_half_source {α : Type*} {Z₀ : ℂ} (hZ₀ : Z₀ ≠ 0)
    {v₁ i₁ a₁ b₁ u : α → ℂ} (hv₁ : v₁ = portVoltage a₁ b₁) (hi₁ : i₁ = portCurrent Z₀ a₁ b₁)
    (hOhm₁ : v₁ = u - Z₀ • i₁) : a₁ = (2 : ℂ)⁻¹ • u := by
  ext k
  have h1 : v₁ k = u k - Z₀ * i₁ k := by
    simpa [Pi.sub_apply, Pi.smul_apply] using congr_fun hOhm₁ k
  rw [hv₁, hi₁, portVoltage_apply, portCurrent_apply, ← mul_assoc,
    mul_inv_cancel₀ hZ₀, one_mul] at h1
  simp only [Pi.smul_apply, smul_eq_mul]; linear_combination (1 / 2 : ℂ) * h1

/-- Output incident wave relation $\mathbf{a}_2 = \mathbf{0}$ under matched load
$\mathbf{v}_2 = -Z_0 \mathbf{i}_2$ ($Z_0 \neq 0$). -/
theorem outputIncidentWave_eq_zero {α : Type*} {Z₀ : ℂ} (hZ₀ : Z₀ ≠ 0) {v₂ i₂ a₂ b₂ : α → ℂ}
    (hv₂ : v₂ = portVoltage a₂ b₂) (hi₂ : i₂ = portCurrent Z₀ a₂ b₂)
    (hOhm₂ : v₂ = -(Z₀ • i₂)) : a₂ = 0 := by
  ext k
  have h1 : v₂ k = -(Z₀ * i₂ k) := by
    simpa [Pi.neg_apply, Pi.smul_apply] using congr_fun hOhm₂ k
  rw [hv₂, hi₂, portVoltage_apply, portCurrent_apply, ← mul_assoc,
    mul_inv_cancel₀ hZ₀, one_mul] at h1
  simp only [Pi.zero_apply]; linear_combination (1 / 2 : ℂ) * h1

/-- Output reflected wave $\mathbf{b}_2 = \mathbf{v}_2$ under matched load ($Z_0 \neq 0$). -/
theorem outputReflectedWave_eq_voltage {α : Type*} {Z₀ : ℂ} (hZ₀ : Z₀ ≠ 0)
    {v₂ i₂ a₂ b₂ : α → ℂ} (hv₂ : v₂ = portVoltage a₂ b₂) (hi₂ : i₂ = portCurrent Z₀ a₂ b₂)
    (hOhm₂ : v₂ = -(Z₀ • i₂)) : b₂ = v₂ := by
  rw [hv₂, portVoltage_def, outputIncidentWave_eq_zero hZ₀ hv₂ hi₂ hOhm₂, zero_add]

/-- Output reflected wave $\mathbf{b}_2 = \mathbf{S}_{21}\mathbf{a}_1$ when $\mathbf{a}_2 = 0$. -/
theorem reflectedOutput_eq_toBlocks₂₁_mulVec {N : ℕ}
    (S : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) {a₁ a₂ b₁ b₂ : Fin N → ℂ}
    (hS : Sum.elim b₁ b₂ = S.mulVec (Sum.elim a₁ a₂)) (ha₂ : a₂ = 0) :
    b₂ = S.toBlocks₂₁.mulVec a₁ := by
  ext i; have hi := congr_fun hS (Sum.inr i)
  simp only [Sum.elim_inr, mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, ha₂,
    Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at hi
  exact hi

/-- Input-to-output transfer theorem $\mathbf{v}_2 = \frac{1}{2}\mathbf{S}_{21}\mathbf{u}$ for a
$2N$-port microwave linear analog computer (MiLAC). -/
theorem milac_outputVoltage_eq {N : ℕ} {Z₀ : ℂ} (hZ₀ : Z₀ ≠ 0)
    (S : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) {v₁ v₂ i₁ i₂ a₁ a₂ b₁ b₂ u : Fin N → ℂ}
    (hv₁ : v₁ = portVoltage a₁ b₁) (hi₁ : i₁ = portCurrent Z₀ a₁ b₁)
    (hOhm₁ : v₁ = u - Z₀ • i₁) (hv₂ : v₂ = portVoltage a₂ b₂) (hi₂ : i₂ = portCurrent Z₀ a₂ b₂)
    (hOhm₂ : v₂ = -(Z₀ • i₂)) (hS : Sum.elim b₁ b₂ = S.mulVec (Sum.elim a₁ a₂)) :
    v₂ = (2 : ℂ)⁻¹ • S.toBlocks₂₁.mulVec u := by
  rw [← outputReflectedWave_eq_voltage hZ₀ hv₂ hi₂ hOhm₂,
    reflectedOutput_eq_toBlocks₂₁_mulVec S hS (outputIncidentWave_eq_zero hZ₀ hv₂ hi₂ hOhm₂),
    inputIncidentWave_eq_half_source hZ₀ hv₁ hi₁ hOhm₁, mulVec_smul]

/-! ### Structural Matrix Identities -/

private theorem finSumFinEquiv_symm_of_lt {N M : ℕ} (i : Fin (N + M)) (h : i.val < N) :
    finSumFinEquiv.symm i = Sum.inl ⟨i.val, h⟩ := by
  apply finSumFinEquiv.injective; simp

private theorem finSumFinEquiv_symm_of_not_lt {N M : ℕ} (i : Fin (N + M)) (h : ¬ i.val < N) :
    finSumFinEquiv.symm i = Sum.inr ⟨i.val - N, by omega⟩ := by
  apply finSumFinEquiv.injective
  ext; simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_right, Fin.val_natAdd]; omega

private theorem div_eq_one_of_ge_of_lt_two_mul {x N : ℕ} (h1 : N ≤ x) (h2 : x < 2 * N) :
    x / N = 1 := by
  have hEq : x = (x - N) + N := by omega
  rw [hEq, Nat.add_div_right _ (by omega), Nat.div_eq_of_lt (by omega)]

private theorem mod_eq_sub_of_ge_of_lt_two_mul {x N : ℕ} (h1 : N ≤ x) (h2 : x < 2 * N) :
    x % N = x - N := by
  have hEq : x = (x - N) + N := by omega
  conv_lhs => rw [hEq]
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

@[simp] private theorem val_divNat {M N : ℕ} (i : Fin (M * N)) : (i.divNat : ℕ) = i.val / N := rfl
@[simp] private theorem val_modNat {M N : ℕ} (i : Fin (M * N)) : (i.modNat : ℕ) = i.val % N := rfl

private theorem divNat_eq_zero {N : ℕ} {i : Fin (2 * N)} (h : i.val < N) : i.divNat = 0 :=
  Fin.ext (Nat.div_eq_of_lt h)

private theorem divNat_eq_one {N : ℕ} {i : Fin (2 * N)} (h : ¬ i.val < N) : i.divNat = 1 :=
  Fin.ext (div_eq_one_of_ge_of_lt_two_mul (Nat.le_of_not_lt h) i.isLt)

private theorem modNat_of_lt {N : ℕ} {i : Fin (2 * N)} (h : i.val < N) :
    i.modNat = ⟨i.val, h⟩ :=
  Fin.ext (Nat.mod_eq_of_lt h)

private theorem modNat_of_not_lt {N : ℕ} {i : Fin (2 * N)} (h : ¬ i.val < N) :
    i.modNat = ⟨i.val - N, by omega⟩ :=
  Fin.ext (mod_eq_sub_of_ge_of_lt_two_mul (Nat.le_of_not_lt h) i.isLt)

/-- Associativity of `diagBlock` up to `castDim`. -/
theorem diagBlock_assoc {N M K : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (B : Matrix (Fin M) (Fin M) ℂ) (C : Matrix (Fin K) (Fin K) ℂ) :
    diagBlock (diagBlock A B) C =
      castDim (Nat.add_assoc N M K).symm (diagBlock A (diagBlock B C)) := by
  ext i j; simp only [castDim_apply, diagBlock_apply, Fin.val_cast]
  by_cases hi1 : i.val < N
  · have hi2 : i.val < N + M := by omega
    by_cases hj1 : j.val < N
    · have hj2 : j.val < N + M := by omega
      simp [hi1, hi2, hj1, hj2]
    · by_cases hj2 : j.val < N + M <;> simp [hi1, hi2, hj1, hj2]
  · by_cases hi2 : i.val < N + M
    · have hi3 : i.val - N < M := by omega
      by_cases hj1 : j.val < N
      · have hj2 : j.val < N + M := by omega
        simp [hi1, hi2, hj1, hj2]
      · by_cases hj2 : j.val < N + M
        · have hj3 : j.val - N < M := by omega
          simp [hi1, hi2, hi3, hj1, hj2, hj3]
        · have hj3 : ¬ (j.val - N < M) := by omega
          simp [hi1, hi2, hi3, hj1, hj2, hj3]
    · have hi3 : ¬ (i.val - N < M) := by omega
      by_cases hj1 : j.val < N
      · have hj2 : j.val < N + M := by omega
        simp [hi1, hi2, hj1, hj2]
      · by_cases hj2 : j.val < N + M
        · have hj3 : j.val - N < M := by omega
          simp [hi1, hi2, hi3, hj1, hj2, hj3]
        · have hj3 : ¬ (j.val - N < M) := by omega
          simp only [hi1, hi2, hi3, hj1, hj2, hj3, ↓reduceDIte]
          congr 1 <;> ext <;> dsimp <;> omega

/-- Identity $\mathbf{I}_2 \otimes \mathbf{B} = \mathrm{diag}(\mathbf{B}, \mathbf{B})$ up to
`castDim`. -/
theorem kroneckerFin_two_left_one {N : ℕ} (B : Matrix (Fin N) (Fin N) ℂ) :
    kroneckerFin (1 : Matrix (Fin 2) (Fin 2) ℂ) B =
      castDim (Nat.two_mul N).symm (diagBlock B B) := by
  ext i j
  simp only [kroneckerFin_apply, castDim_apply, diagBlock_apply, Fin.val_cast, Matrix.one_apply]
  by_cases hi : i.val < N <;> by_cases hj : j.val < N <;>
    simp [hi, hj, divNat_eq_zero, divNat_eq_one, modNat_of_lt, modNat_of_not_lt]

private theorem fin_divNat_modNat_assoc {M N K : ℕ} (i : Fin (M * N * K)) :
    let i' : Fin (M * (N * K)) := Fin.cast (Nat.mul_assoc M N K) i;
    i.divNat.divNat = i'.divNat ∧ i.divNat.modNat = i'.modNat.divNat ∧
      i.modNat = i'.modNat.modNat := by
  intro i'
  have hdiv1 : i.divNat.divNat = i'.divNat := by
    ext; simp [i', Fin.divNat, Nat.div_div_eq_div_mul, Nat.mul_comm]
  have hprod : finProdFinEquiv (i.divNat.modNat, i.modNat) = i'.modNat := by
    ext; change i.val % K + K * (i.val / K % N) = i.val % (N * K)
    have h1 : i.val % K + K * (i.val / K) = i.val := Nat.mod_add_div i.val K
    have h2 : (i.val / K) % N + N * (i.val / K / N) = i.val / K := Nat.mod_add_div (i.val / K) N
    have h3 : (i.val % K + K * (i.val / K % N)) + N * K * (i.val / K / N) = i.val := by
      calc (i.val % K + K * (i.val / K % N)) + N * K * (i.val / K / N)
        _ = i.val % K + K * ((i.val / K) % N + N * (i.val / K / N)) := by ring
        _ = i.val % K + K * (i.val / K) := by rw [h2]
        _ = i.val := h1
    have hlt : i.val % K + K * (i.val / K % N) < N * K :=
      (finProdFinEquiv (i.divNat.modNat, i.modNat)).isLt
    calc i.val % K + K * (i.val / K % N)
      _ = (i.val % K + K * (i.val / K % N)) % (N * K) := (Nat.mod_eq_of_lt hlt).symm
      _ = ((i.val % K + K * (i.val / K % N)) + N * K * (i.val / K / N)) % (N * K) :=
          (Nat.add_mul_mod_self_left _ _ _).symm
      _ = i.val % (N * K) := by rw [h3]
  have hsymm := congr_arg finProdFinEquiv.symm hprod; rw [Equiv.symm_apply_apply] at hsymm
  exact ⟨hdiv1, congr_arg Prod.fst hsymm, congr_arg Prod.snd hsymm⟩

/-- Associativity of `kroneckerFin` up to `castDim`. -/
theorem kroneckerFin_assoc {M N K : ℕ} (A : Matrix (Fin M) (Fin M) ℂ)
    (B : Matrix (Fin N) (Fin N) ℂ) (C : Matrix (Fin K) (Fin K) ℂ) :
    kroneckerFin (kroneckerFin A B) C =
      castDim (Nat.mul_assoc M N K).symm (kroneckerFin A (kroneckerFin B C)) := by
  ext i j; obtain ⟨hi1, hi2, hi3⟩ := fin_divNat_modNat_assoc i
  obtain ⟨hj1, hj2, hj3⟩ := fin_divNat_modNat_assoc j
  simp only [kroneckerFin_apply, castDim_apply]; rw [hi1, hi2, hi3, hj1, hj2, hj3, mul_assoc]

/-- Identity $\mathbf{I}_M \otimes (\mathbf{I}_N \otimes \mathbf{C}) = \mathbf{I}_{MN} \otimes
\mathbf{C}$ up to `castDim`. -/
theorem kroneckerFin_one_kroneckerFin_one {M N K : ℕ} (C : Matrix (Fin K) (Fin K) ℂ) :
    kroneckerFin (1 : Matrix (Fin M) (Fin M) ℂ)
        (kroneckerFin (1 : Matrix (Fin N) (Fin N) ℂ) C) =
      castDim (Nat.mul_assoc M N K)
        (kroneckerFin (1 : Matrix (Fin (M * N)) (Fin (M * N)) ℂ) C) := by
  have h := kroneckerFin_assoc (1 : Matrix (Fin M) (Fin M) ℂ) (1 : Matrix (Fin N) (Fin N) ℂ) C
  rw [kroneckerFin_one] at h; rw [h, castDim_trans, castDim_rfl]

private theorem permMatrix_conj_eq {N : ℕ} (σ : Equiv.Perm (Fin N))
    (M : Matrix (Fin N) (Fin N) ℂ) :
    σ.permMatrix ℂ * M * (σ.permMatrix ℂ)ᵀ = M.submatrix σ σ := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Equiv.Perm.permMatrix,
    PEquiv.toMatrix_toPEquiv_apply, Pi.single_apply, submatrix_apply]
  have hL : ∀ j : Fin N, ∑ x : Fin N, (if x = σ i then (1 : ℂ) else 0) * M x j = M (σ i) j := by
    intro j; simp
  simp_rw [hL]
  have hR : ∀ x : Fin N, M (σ i) x * (if x = σ k then (1 : ℂ) else 0) =
      if x = σ k then M (σ i) x else 0 := by
    intro x; split_ifs <;> ring
  simp [hR]

/-- Entry formula for the odd-even permutation matrix $\tilde{\mathbf{P}}_N$ when $N$ is even. -/
theorem oddEvenPerm_apply_of_even {N : ℕ} (hN : Even N) (i k : Fin N) :
    oddEvenPerm N i k =
      if (i.val < N / 2 ∧ k.val = 2 * i.val) ∨
        (N / 2 ≤ i.val ∧ k.val = 2 * (i.val - N / 2) + 1) then 1 else 0 := by
  rcases hN with ⟨m, rfl⟩; have hdiv : (m + m + 1) / 2 = (m + m) / 2 := by omega
  rw [oddEvenPerm_apply, oddEvenEquiv_apply]; simp only [hdiv, Fin.ext_iff]
  by_cases hi : i.val < (m + m) / 2
  · have hnotge : ¬ ((m + m) / 2 ≤ i.val) := by omega
    simp [hi, hnotge, eq_comm]
  · have hge : (m + m) / 2 ≤ i.val := by omega
    simp [hi, hge, eq_comm]

/-- Action of $\tilde{\mathbf{P}}_{2m}$ on a vector $\mathbf{v}$. -/
theorem oddEvenPerm_mulVec {m : ℕ} (v : Fin (2 * m) → ℂ) (i : Fin (2 * m)) :
    (oddEvenPerm (2 * m)).mulVec v i =
      if h : i.val < m then v ⟨2 * i.val, by omega⟩
      else v ⟨2 * (i.val - m) + 1, by omega⟩ := by
  rw [oddEvenPerm_def, Matrix.permMatrix_mulVec, Function.comp_apply, oddEvenEquiv_apply]
  have hdiv : (2 * m + 1) / 2 = m := by omega
  simp only [hdiv]; split_ifs <;> rfl

/-- Constant `blockDiagTwo` equals $\mathbf{I}_C \otimes \mathbf{A}$ up to `castDim`. -/
theorem blockDiagTwo_const (C : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    blockDiagTwo C (fun _ ↦ A) =
      castDim (Nat.mul_comm C 2) (kroneckerFin (1 : Matrix (Fin C) (Fin C) ℂ) A) := by
  ext i k
  simp only [blockDiagTwo_apply, castDim_apply, kroneckerFin_apply, Matrix.one_apply, Fin.ext_iff,
    val_divNat, Fin.val_cast]
  by_cases h : i.val / 2 = k.val / 2
  · simp only [h, ↓reduceIte, one_mul]; rfl
  · simp [h]

/-- Conjugation of `blockDiagTwo` by $\tilde{\mathbf{P}}_{2C}$ into a $2 \times 2$ block matrix
of $C \times C$ diagonals. -/
theorem oddEvenPerm_conj_blockDiagTwo (C : ℕ) (B : Fin C → Matrix (Fin 2) (Fin 2) ℂ) :
    oddEvenPerm (2 * C) * blockDiagTwo C B * (oddEvenPerm (2 * C))ᵀ =
      castDim (Nat.two_mul C).symm
        ((Matrix.fromBlocks (Matrix.diagonal fun c : Fin C ↦ B c 0 0)
          (Matrix.diagonal fun c : Fin C ↦ B c 0 1)
          (Matrix.diagonal fun c : Fin C ↦ B c 1 0)
          (Matrix.diagonal fun c : Fin C ↦ B c 1 1)).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm) := by
  rw [oddEvenPerm_def, permMatrix_conj_eq]; ext i k
  simp only [submatrix_apply, blockDiagTwo_apply, castDim_apply, oddEvenEquiv_apply]
  have hdiv : (2 * C + 1) / 2 = C := by omega
  by_cases hi : i.val < C <;> by_cases hk : k.val < C <;>
    simp [finSumFinEquiv_symm_of_lt, finSumFinEquiv_symm_of_not_lt, hdiv, hi, hk,
      (by omega : 2 * i.val / 2 = i.val), (by omega : 2 * k.val / 2 = k.val),
      (by omega : (2 * (i.val - C) + 1) / 2 = i.val - C),
      (by omega : (2 * (k.val - C) + 1) / 2 = k.val - C), diagonal_apply, Fin.ext_iff]

/-- Conjugation $\tilde{\mathbf{P}}_{2C}(\mathbf{I}_C \otimes \mathbf{A})\tilde{\mathbf{P}}_{2C}^T =
\mathbf{A} \otimes \mathbf{I}_C$. -/
theorem oddEvenPerm_conj_kroneckerFin_one_left (C : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    oddEvenPerm (2 * C) *
        castDim (Nat.mul_comm C 2) (kroneckerFin (1 : Matrix (Fin C) (Fin C) ℂ) A) *
        (oddEvenPerm (2 * C))ᵀ =
      kroneckerFin A (1 : Matrix (Fin C) (Fin C) ℂ) := by
  rw [← blockDiagTwo_const, oddEvenPerm_conj_blockDiagTwo]; ext i k
  simp only [castDim_apply, submatrix_apply, kroneckerFin_apply, Matrix.one_apply]
  by_cases hi : i.val < C <;> by_cases hk : k.val < C <;>
    simp [finSumFinEquiv_symm_of_lt, finSumFinEquiv_symm_of_not_lt, hi, hk, divNat_eq_zero,
      divNat_eq_one, modNat_of_lt, modNat_of_not_lt, diagonal_apply, Fin.ext_iff]

/-! ### Component Losslessness and Reciprocity -/

private theorem conjTranspose_transpose_mul_self {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (h : A * Aᴴ = 1) : (Aᵀ)ᴴ * Aᵀ = 1 := by
  have h1 : (Aᵀ)ᴴ * Aᵀ = (A * Aᴴ)ᵀ := by ext; simp [Matrix.mul_apply, mul_comm]
  rw [h1, h, transpose_one]

private theorem self_mul_conjTranspose_transpose {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (h : Aᴴ * A = 1) : Aᵀ * (Aᵀ)ᴴ = 1 := by
  have h1 : Aᵀ * (Aᵀ)ᴴ = (Aᴴ * A)ᵀ := by ext; simp [Matrix.mul_apply, mul_comm]
  rw [h1, h, transpose_one]

theorem matchedReciprocalScattering_conjTranspose_mul {N : ℕ} {Sbar : Matrix (Fin N) (Fin N) ℂ}
    (h1 : Sbarᴴ * Sbar = 1) (h2 : Sbar * Sbarᴴ = 1) :
    (matchedReciprocalScattering Sbar)ᴴ * matchedReciprocalScattering Sbar = 1 := by
  rw [matchedReciprocalScattering_def, fromBlocks_conjTranspose, fromBlocks_multiply]
  simp [h1, conjTranspose_transpose_mul_self h2, fromBlocks_one]

theorem matchedReciprocalScattering_mul_conjTranspose {N : ℕ} {Sbar : Matrix (Fin N) (Fin N) ℂ}
    (h1 : Sbarᴴ * Sbar = 1) (h2 : Sbar * Sbarᴴ = 1) :
    matchedReciprocalScattering Sbar * (matchedReciprocalScattering Sbar)ᴴ = 1 := by
  rw [matchedReciprocalScattering_def, fromBlocks_conjTranspose, fromBlocks_multiply]
  simp [h2, self_mul_conjTranspose_transpose h1, fromBlocks_one]

theorem matchedReciprocalScattering_mem_unitaryGroup {N : ℕ} {Sbar : Matrix (Fin N) (Fin N) ℂ}
    (hSbar : Sbar ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    matchedReciprocalScattering Sbar ∈ Matrix.unitaryGroup (Fin N ⊕ Fin N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose]
  exact matchedReciprocalScattering_mul_conjTranspose
    (Matrix.mem_unitaryGroup_iff'.mp hSbar) (Matrix.mem_unitaryGroup_iff.mp hSbar)

@[simp] theorem hybridCouplerTransmission_transpose :
    hybridCouplerTransmissionᵀ = hybridCouplerTransmission := by
  ext i k; fin_cases i <;> fin_cases k <;> simp

private theorem inv_sqrt_two_mul_self :
    (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) * 2 = 1 := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by positivity)
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr (by positivity)
  rw [← h2]; field_simp [hne]

@[simp] theorem hybridCouplerTransmission_conjTranspose_mul :
    hybridCouplerTransmissionᴴ * hybridCouplerTransmission = 1 := by
  ext i k; rw [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, conjTranspose_apply]
  fin_cases i <;> fin_cases k <;> simp
  · linear_combination inv_sqrt_two_mul_self - (1 / (Real.sqrt 2 : ℂ)) ^ 2 * Complex.I_mul_I
  · ring
  · ring
  · linear_combination inv_sqrt_two_mul_self - (1 / (Real.sqrt 2 : ℂ)) ^ 2 * Complex.I_mul_I

@[simp] theorem hybridCouplerTransmission_mul_conjTranspose :
    hybridCouplerTransmission * hybridCouplerTransmissionᴴ = 1 := by
  ext i k; rw [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, conjTranspose_apply]
  fin_cases i <;> fin_cases k <;> simp
  · linear_combination inv_sqrt_two_mul_self - (1 / (Real.sqrt 2 : ℂ)) ^ 2 * Complex.I_mul_I
  · ring
  · ring
  · linear_combination inv_sqrt_two_mul_self - (1 / (Real.sqrt 2 : ℂ)) ^ 2 * Complex.I_mul_I

@[simp] theorem hybridCouplerScattering_transpose :
    hybridCouplerScatteringᵀ = hybridCouplerScattering :=
  matchedReciprocalScattering_transpose hybridCouplerTransmission

@[simp] theorem hybridCouplerScattering_conjTranspose_mul :
    hybridCouplerScatteringᴴ * hybridCouplerScattering = 1 :=
  matchedReciprocalScattering_conjTranspose_mul
    hybridCouplerTransmission_conjTranspose_mul hybridCouplerTransmission_mul_conjTranspose

@[simp] theorem hybridCouplerScattering_mul_conjTranspose :
    hybridCouplerScattering * hybridCouplerScatteringᴴ = 1 :=
  matchedReciprocalScattering_mul_conjTranspose
    hybridCouplerTransmission_conjTranspose_mul hybridCouplerTransmission_mul_conjTranspose

/-- Unitarity (losslessness) of the hybrid coupler scattering matrix in `Matrix.unitaryGroup`. -/
theorem hybridCouplerScattering_mem_unitaryGroup :
    hybridCouplerScattering ∈ Matrix.unitaryGroup (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr hybridCouplerScattering_mul_conjTranspose

/-- Output wave equations of a hybrid coupler at ports 3 and 4. -/
theorem hybridCoupler_outputWaves (a₁ : Fin 2 → ℂ) :
    hybridCouplerTransmission.mulVec a₁ 0 = (1 / Real.sqrt 2 : ℂ) * (Complex.I * a₁ 0 + a₁ 1) ∧
    hybridCouplerTransmission.mulVec a₁ 1 = (1 / Real.sqrt 2 : ℂ) * (a₁ 0 + Complex.I * a₁ 1) := by
  constructor <;> · simp [mulVec, dotProduct, Fin.sum_univ_two]; ring

@[simp] theorem phaseShifterTransmission_transpose (θ : ℝ) :
    (phaseShifterTransmission θ)ᵀ = phaseShifterTransmission θ := by ext; rfl

@[simp] theorem phaseShifterTransmission_zero : phaseShifterTransmission 0 = 1 := by
  ext i k; fin_cases i; fin_cases k; simp

@[simp] theorem phaseShifterTransmission_mul (θ₁ θ₂ : ℝ) :
    phaseShifterTransmission θ₁ * phaseShifterTransmission θ₂ =
      phaseShifterTransmission (θ₁ + θ₂) := by
  ext i k; fin_cases i; fin_cases k
  simp only [Matrix.mul_apply, Fin.sum_univ_one, phaseShifterTransmission_apply, ← Complex.exp_add,
    Complex.ofReal_add]
  ring_nf

private theorem star_exp_I_mul_real (θ : ℝ) :
    star (Complex.exp (Complex.I * θ)) = Complex.exp (Complex.I * (-θ : ℝ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp [mul_comm]

@[simp] theorem phaseShifterTransmission_conjTranspose (θ : ℝ) :
    (phaseShifterTransmission θ)ᴴ = phaseShifterTransmission (-θ) := by
  ext; simp [conjTranspose_apply, star_exp_I_mul_real]

theorem phaseShifterTransmission_conjTranspose_mul (θ : ℝ) :
    (phaseShifterTransmission θ)ᴴ * phaseShifterTransmission θ = 1 := by
  rw [phaseShifterTransmission_conjTranspose, phaseShifterTransmission_mul, neg_add_cancel,
    phaseShifterTransmission_zero]

theorem phaseShifterTransmission_mul_conjTranspose (θ : ℝ) :
    phaseShifterTransmission θ * (phaseShifterTransmission θ)ᴴ = 1 := by
  rw [phaseShifterTransmission_conjTranspose, phaseShifterTransmission_mul, add_neg_cancel,
    phaseShifterTransmission_zero]

/-- $2\pi$-periodicity of `phaseShifterTransmission`. -/
theorem phaseShifterTransmission_add_two_pi (θ : ℝ) :
    phaseShifterTransmission (θ + 2 * Real.pi) = phaseShifterTransmission θ := by
  ext i k; simp only [phaseShifterTransmission_apply, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  have h : Complex.I * ((θ : ℂ) + 2 * ↑Real.pi) =
      Complex.I * (θ : ℂ) + 2 * ↑Real.pi * Complex.I := by ring
  rw [h, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

@[simp] theorem phaseShifterScattering_transpose (θ : ℝ) :
    (phaseShifterScattering θ)ᵀ = phaseShifterScattering θ :=
  matchedReciprocalScattering_transpose (phaseShifterTransmission θ)

@[simp] theorem phaseShifterScattering_conjTranspose_mul (θ : ℝ) :
    (phaseShifterScattering θ)ᴴ * phaseShifterScattering θ = 1 :=
  matchedReciprocalScattering_conjTranspose_mul
    (phaseShifterTransmission_conjTranspose_mul θ) (phaseShifterTransmission_mul_conjTranspose θ)

@[simp] theorem phaseShifterScattering_mul_conjTranspose (θ : ℝ) :
    phaseShifterScattering θ * (phaseShifterScattering θ)ᴴ = 1 :=
  matchedReciprocalScattering_mul_conjTranspose
    (phaseShifterTransmission_conjTranspose_mul θ) (phaseShifterTransmission_mul_conjTranspose θ)

/-- Unitarity (losslessness) of the phase shifter scattering matrix for every phase shift
$\theta \in \mathbb{R}$. -/
theorem phaseShifterScattering_mem_unitaryGroup (θ : ℝ) :
    phaseShifterScattering θ ∈ Matrix.unitaryGroup (Fin 1 ⊕ Fin 1) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (phaseShifterScattering_mul_conjTranspose θ)

theorem phaseShifterScattering_add_two_pi (θ : ℝ) :
    phaseShifterScattering (θ + 2 * Real.pi) = phaseShifterScattering θ := by
  rw [phaseShifterScattering_def, phaseShifterScattering_def, phaseShifterTransmission_add_two_pi]

theorem interconnectionTransmission_eq_phaseShifterTransmission_zero :
    interconnectionTransmission = phaseShifterTransmission 0 :=
  phaseShifterTransmission_zero.symm

theorem interconnectionScattering_eq_phaseShifterScattering_zero :
    interconnectionScattering = phaseShifterScattering 0 := by
  rw [interconnectionScattering_def, phaseShifterScattering_def, phaseShifterTransmission_zero,
    transpose_one]

theorem interconnectionScattering_eq_matchedReciprocal :
    interconnectionScattering = matchedReciprocalScattering interconnectionTransmission := by
  rw [interconnectionScattering_def, matchedReciprocalScattering_def,
    interconnectionTransmission_def, transpose_one]

@[simp] theorem interconnectionScattering_transpose :
    interconnectionScatteringᵀ = interconnectionScattering := by
  rw [interconnectionScattering_eq_phaseShifterScattering_zero, phaseShifterScattering_transpose]

@[simp] theorem interconnectionScattering_conjTranspose_mul :
    interconnectionScatteringᴴ * interconnectionScattering = 1 := by
  rw [interconnectionScattering_eq_phaseShifterScattering_zero,
    phaseShifterScattering_conjTranspose_mul]

@[simp] theorem interconnectionScattering_mul_conjTranspose :
    interconnectionScattering * interconnectionScatteringᴴ = 1 := by
  rw [interconnectionScattering_eq_phaseShifterScattering_zero,
    phaseShifterScattering_mul_conjTranspose]

/-- Unitarity (losslessness) of the ideal $2$-port interconnection scattering matrix. -/
theorem interconnectionScattering_mem_unitaryGroup :
    interconnectionScattering ∈ Matrix.unitaryGroup (Fin 1 ⊕ Fin 1) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr interconnectionScattering_mul_conjTranspose

/-- Every matched symmetric ($2N$-port reciprocal) scattering matrix $\mathbf{S}$ is completely
determined by its transmission scattering matrix $\bar{\mathbf{S}} = \mathbf{S}_{21}$. -/
theorem eq_matchedReciprocalScattering_of_isMatched_of_transpose_eq {N : ℕ}
    {S : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ} (hM : IsMatchedScattering S)
    (hSymm : Sᵀ = S) : S = matchedReciprocalScattering (transmissionMatrix S) := by
  have h12 : S.toBlocks₁₂ = S.toBlocks₂₁ᵀ := by
    have h := congr_arg toBlocks₁₂ hSymm; exact h.symm
  conv_lhs => rw [← fromBlocks_toBlocks S]
  rw [hM.1, hM.2, h12]; rfl

@[simp] theorem permNetworkScattering_transpose {N : ℕ} (P : Matrix (Fin N) (Fin N) ℂ) :
    (permNetworkScattering P)ᵀ = permNetworkScattering P := matchedReciprocalScattering_transpose P

theorem permNetworkScattering_conjTranspose_mul {N : ℕ} {P : Matrix (Fin N) (Fin N) ℂ}
    (hP : Matrix.IsPermutationMatrix P) :
    (permNetworkScattering P)ᴴ * permNetworkScattering P = 1 :=
  matchedReciprocalScattering_conjTranspose_mul (isPermutationMatrix_conjTranspose_mul hP)
    (isPermutationMatrix_mul_conjTranspose hP)

theorem permNetworkScattering_mul_conjTranspose {N : ℕ} {P : Matrix (Fin N) (Fin N) ℂ}
    (hP : Matrix.IsPermutationMatrix P) :
    permNetworkScattering P * (permNetworkScattering P)ᴴ = 1 :=
  matchedReciprocalScattering_mul_conjTranspose (isPermutationMatrix_conjTranspose_mul hP)
    (isPermutationMatrix_mul_conjTranspose hP)

/-- Unitarity (losslessness) of a $2N$-port permutation network scattering matrix whenever
$\mathbf{P}$ is a permutation matrix. -/
theorem permNetworkScattering_mem_unitaryGroup {N : ℕ} {P : Matrix (Fin N) (Fin N) ℂ}
    (hP : Matrix.IsPermutationMatrix P) :
    permNetworkScattering P ∈ Matrix.unitaryGroup (Fin N ⊕ Fin N) ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (permNetworkScattering_mul_conjTranspose hP)

/-- Verification that the cyclic $4 \times 4$ shift matrix `examplePermMatrix4` is a
permutation matrix. -/
theorem isPermutationMatrix_examplePermMatrix4 :
    Matrix.IsPermutationMatrix examplePermMatrix4 := by
  refine ⟨Equiv.addRight (3 : Fin 4), ?_⟩
  ext i k; rw [examplePermMatrix4_def]; fin_cases i <;> fin_cases k <;> simp [Equiv.Perm.permMatrix]

/-- Wave action of a permutation network: reflected waves at the input and output sides satisfy
$\mathbf{b}_1 = \mathbf{P}^T \mathbf{a}_2$ and $\mathbf{b}_2 = \mathbf{P} \mathbf{a}_1$. -/
theorem permNetworkScattering_mulVec {N : ℕ} (P : Matrix (Fin N) (Fin N) ℂ)
    (a₁ a₂ : Fin N → ℂ) :
    (permNetworkScattering P).mulVec (Sum.elim a₁ a₂) =
      Sum.elim (Pᵀ.mulVec a₂) (P.mulVec a₁) := by
  ext x; rcases x with i | k <;>
    simp [permNetworkScattering_def, mulVec, dotProduct, Fintype.sum_sum_type]

/-- A permutation network with scattering matrix $\begin{bmatrix} \mathbf{0}_N & \mathbf{P}^T
\\ \mathbf{P} & \mathbf{0}_N \end{bmatrix}$ bidirectionally routes a unit incident wave
between input port $i$ (`Sum.inl i`) and output port $N + k$ (`Sum.inr k`) if and only if
$[\mathbf{P}]_{k,i} = 1$ (equivalently $[\mathbf{P}^T]_{i,k} = 1$). -/
theorem permNetwork_interconnection_iff {N : ℕ} {P : Matrix (Fin N) (Fin N) ℂ}
    (hP : Matrix.IsPermutationMatrix P) (i k : Fin N) :
    ((permNetworkScattering P).mulVec (Sum.elim (Pi.single i (1 : ℂ)) (0 : Fin N → ℂ)) =
        Sum.elim (0 : Fin N → ℂ) (Pi.single k (1 : ℂ)) ∧
      (permNetworkScattering P).mulVec (Sum.elim (0 : Fin N → ℂ) (Pi.single k (1 : ℂ))) =
        Sum.elim (Pi.single i (1 : ℂ)) (0 : Fin N → ℂ)) ↔ P k i = 1 := by
  constructor
  · rintro ⟨h1, _⟩
    have hki := congr_fun h1 (Sum.inr k)
    rw [permNetworkScattering_mulVec] at hki
    simpa [mulVec, dotProduct] using hki
  · intro hki
    rcases hP with ⟨σ, rfl⟩
    have hσ : σ k = i := by
      simpa [Equiv.Perm.permMatrix] using hki
    have hfwd : (σ.permMatrix ℂ).mulVec (Pi.single i (1 : ℂ)) = Pi.single k (1 : ℂ) := by
      rw [Matrix.permMatrix_mulVec]
      ext k'; simp only [Function.comp_apply, Pi.single_apply, ← hσ, σ.apply_eq_iff_eq]
    have hrev : (σ.permMatrix ℂ)ᵀ.mulVec (Pi.single k (1 : ℂ)) = Pi.single i (1 : ℂ) := by
      rw [Matrix.transpose_permMatrix, Matrix.permMatrix_mulVec]
      ext i'
      simp only [Function.comp_apply, Pi.single_apply, Equiv.Perm.inv_def, Equiv.symm_apply_eq,
        hσ]
    refine ⟨?_, ?_⟩
    · rw [permNetworkScattering_mulVec, mulVec_zero, hfwd]
    · rw [permNetworkScattering_mulVec, mulVec_zero, hrev]

/-- Wave action of the cyclic $4$-port permutation network `examplePermMatrix4`: input ports
$(0, 1, 2, 3)$ route to output ports $(1, 2, 3, 0)$, shifting vectors cyclically. -/
theorem examplePermMatrix4_mulVec (a₁ a₂ : Fin 4 → ℂ) :
    (permNetworkScattering examplePermMatrix4).mulVec (Sum.elim a₁ a₂) =
      Sum.elim ![a₂ 1, a₂ 2, a₂ 3, a₂ 0] ![a₁ 3, a₁ 0, a₁ 1, a₁ 2] := by
  have hP : examplePermMatrix4 = (Equiv.addRight (3 : Fin 4)).permMatrix ℂ := by
    ext i k; rw [examplePermMatrix4_def]
    fin_cases i <;> fin_cases k <;> simp [Equiv.Perm.permMatrix]
  rw [permNetworkScattering_mulVec, hP, Matrix.transpose_permMatrix, Matrix.permMatrix_mulVec,
    Matrix.permMatrix_mulVec]
  congr 1 <;> · ext i; fin_cases i <;> rfl

/-- Counterexample showing that under `permNetworkScattering` ($\mathbf{S}_{21} = \mathbf{P}$
and $\mathbf{S}_{12} = \mathbf{P}^T$), the condition $[\mathbf{P}]_{i,k} = 1$ fails to
characterize connection between input port $i$ and output port $N + k$: for the genuine
permutation matrix `examplePermMatrix4`, input port $0$ connects to output port $4 + 1$, yet
$[\mathbf{P}]_{0,1} = 0 \neq 1$ while $[\mathbf{P}]_{1,0} = [\mathbf{P}^T]_{0,1} = 1$. -/
theorem permNetwork_interconnection_erratum_counterexample :
    Matrix.IsPermutationMatrix examplePermMatrix4 ∧
      (permNetworkScattering examplePermMatrix4).mulVec
          (Sum.elim (Pi.single 0 (1 : ℂ)) (0 : Fin 4 → ℂ)) =
        Sum.elim (0 : Fin 4 → ℂ) (Pi.single 1 (1 : ℂ)) ∧
      examplePermMatrix4 0 1 = 0 ∧
      examplePermMatrix4ᵀ 0 1 = 1 ∧
      ¬ (((permNetworkScattering examplePermMatrix4).mulVec
            (Sum.elim (Pi.single 0 (1 : ℂ)) (0 : Fin 4 → ℂ)) =
          Sum.elim (0 : Fin 4 → ℂ) (Pi.single 1 (1 : ℂ))) ↔ examplePermMatrix4 0 1 = 1) := by
  have hP := isPermutationMatrix_examplePermMatrix4
  have h10 : examplePermMatrix4 1 0 = 1 := by simp [examplePermMatrix4_def]
  have hconn := ((permNetwork_interconnection_iff hP 0 1).mpr h10).1
  have h01 : examplePermMatrix4 0 1 = 0 := by simp [examplePermMatrix4_def]
  refine ⟨hP, hconn, h01, h10, fun hiff ↦ ?_⟩
  have hcontra := hiff.mp hconn
  rw [h01] at hcontra
  exact zero_ne_one hcontra

/-! ### Propositions 1 & 2 and Appendices A & B: Series and Parallel Interconnections -/

private theorem fromBlocks_mulVec_sum_elim {N : ℕ} (A B C D : Matrix (Fin N) (Fin N) ℂ)
    (x₁ x₂ : Fin N → ℂ) :
    (Matrix.fromBlocks A B C D).mulVec (Sum.elim x₁ x₂) =
      Sum.elim (A.mulVec x₁ + B.mulVec x₂) (C.mulVec x₁ + D.mulVec x₂) := by
  ext i; rcases i with i | i <;> simp [mulVec, dotProduct, Fintype.sum_sum_type, Pi.add_apply]

private theorem sum_elim_eq_mulVec_iff {N : ℕ}
    (M : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) (x₁ x₂ y₁ y₂ : Fin N → ℂ) :
    Sum.elim y₁ y₂ = M.mulVec (Sum.elim x₁ x₂) ↔
      y₁ = M.toBlocks₁₁.mulVec x₁ + M.toBlocks₁₂.mulVec x₂ ∧
      y₂ = M.toBlocks₂₁.mulVec x₁ + M.toBlocks₂₂.mulVec x₂ := by
  conv_lhs => rw [← fromBlocks_toBlocks M, fromBlocks_mulVec_sum_elim]
  refine ⟨fun h ↦ ⟨funext fun i ↦ congr_fun h (Sum.inl i),
      funext fun i ↦ congr_fun h (Sum.inr i)⟩,
    by rintro ⟨h1, h2⟩; rw [h1, h2]⟩

/-- Wave-matching derivation for the series interconnection of two $2N$-port networks $\mathbf{Q}$
and $\mathbf{R}$ under invertibility of $\mathbf{I}_N - \mathbf{R}_{11}\mathbf{Q}_{22}$. -/
theorem seriesScattering_wave_eq {N : ℕ} (Q R : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ)
    {a₁ a₂ a₃ b₁ b₂ b₃ : Fin N → ℂ} (hQ : Sum.elim b₁ b₂ = Q.mulVec (Sum.elim a₁ a₂))
    (hR : Sum.elim a₂ a₃ = R.mulVec (Sum.elim b₂ b₃))
    (hRQ : IsUnit (1 - R.toBlocks₁₁ * Q.toBlocks₂₂).det) :
    a₂ = ((1 - R.toBlocks₁₁ * Q.toBlocks₂₂)⁻¹).mulVec
      ((R.toBlocks₁₁ * Q.toBlocks₂₁).mulVec a₁ + R.toBlocks₁₂.mulVec b₃) ∧
    b₂ = ((1 - Q.toBlocks₂₂ * R.toBlocks₁₁)⁻¹).mulVec
      (Q.toBlocks₂₁.mulVec a₁ + (Q.toBlocks₂₂ * R.toBlocks₁₂).mulVec b₃) ∧
    Sum.elim b₁ a₃ = (seriesScattering Q R).mulVec (Sum.elim a₁ b₃) := by
  have hQR : IsUnit (1 - Q.toBlocks₂₂ * R.toBlocks₁₁).det := by
    rwa [Matrix.det_one_sub_mul_comm]
  obtain ⟨hb₁, hb₂⟩ := (sum_elim_eq_mulVec_iff Q a₁ a₂ b₁ b₂).mp hQ
  obtain ⟨ha₂, ha₃⟩ := (sum_elim_eq_mulVec_iff R b₂ b₃ a₂ a₃).mp hR
  have ha₂_lin : (1 - R.toBlocks₁₁ * Q.toBlocks₂₂).mulVec a₂ =
      (R.toBlocks₁₁ * Q.toBlocks₂₁).mulVec a₁ + R.toBlocks₁₂.mulVec b₃ := by
    rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]; ext i
    have h1 := congr_fun ha₂ i; have h2 := congr_arg R.toBlocks₁₁.mulVec hb₂
    have h2i := congr_fun h2 i
    rw [mulVec_add] at h2i; simp only [Pi.sub_apply, Pi.add_apply] at h1 h2i ⊢
    linear_combination h1 + h2i
  have ha₂_eq : a₂ = ((1 - R.toBlocks₁₁ * Q.toBlocks₂₂)⁻¹).mulVec
      ((R.toBlocks₁₁ * Q.toBlocks₂₁).mulVec a₁ + R.toBlocks₁₂.mulVec b₃) := by
    rw [← ha₂_lin, mulVec_mulVec, nonsing_inv_mul _ hRQ, one_mulVec]
  have hb₂_lin : (1 - Q.toBlocks₂₂ * R.toBlocks₁₁).mulVec b₂ =
      Q.toBlocks₂₁.mulVec a₁ + (Q.toBlocks₂₂ * R.toBlocks₁₂).mulVec b₃ := by
    rw [sub_mulVec, one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]; ext i
    have h1 := congr_fun hb₂ i; have h2 := congr_arg Q.toBlocks₂₂.mulVec ha₂
    have h2i := congr_fun h2 i
    rw [mulVec_add] at h2i; simp only [Pi.sub_apply, Pi.add_apply] at h1 h2i ⊢
    linear_combination h1 + h2i
  have hb₂_eq : b₂ = ((1 - Q.toBlocks₂₂ * R.toBlocks₁₁)⁻¹).mulVec
      (Q.toBlocks₂₁.mulVec a₁ + (Q.toBlocks₂₂ * R.toBlocks₁₂).mulVec b₃) := by
    rw [← hb₂_lin, mulVec_mulVec, nonsing_inv_mul _ hQR, one_mulVec]
  refine ⟨ha₂_eq, hb₂_eq, ?_⟩
  rw [seriesScattering_def, fromBlocks_mulVec_sum_elim]; congr 1
  · rw [hb₁, ha₂_eq]; simp only [mulVec_add, add_mulVec, mulVec_mulVec, Matrix.mul_assoc]; abel
  · rw [ha₃, hb₂_eq]; simp only [mulVec_add, add_mulVec, mulVec_mulVec, Matrix.mul_assoc]; abel

private theorem diagBlock_mulVec_sum_elim {N M : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (B : Matrix (Fin M) (Fin M) ℂ) (x : Fin N → ℂ) (y : Fin M → ℂ) :
    (diagBlock A B).mulVec (Sum.elim x y ∘ finSumFinEquiv.symm) =
      Sum.elim (A.mulVec x) (B.mulVec y) ∘ finSumFinEquiv.symm := by
  ext i; simp only [diagBlock_def, mulVec, dotProduct, submatrix_apply, Function.comp_apply]
  rw [← finSumFinEquiv.sum_comp]
  rcases h : finSumFinEquiv.symm i with i₁ | i₂ <;> simp [Fintype.sum_sum_type, mulVec, dotProduct]

/-- Wave-matching derivation for the parallel interconnection of $\mathbf{Q}$ and $\mathbf{R}$.
-/
theorem parallelScattering_wave_eq {N M : ℕ}
    (Q : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ)
    (R : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ)
    {a₁ a₂ b₁ b₂ : Fin N → ℂ} {a₃ a₄ b₃ b₄ : Fin M → ℂ}
    (hQ : Sum.elim b₁ b₂ = Q.mulVec (Sum.elim a₁ a₂))
    (hR : Sum.elim b₃ b₄ = R.mulVec (Sum.elim a₃ a₄)) :
    Sum.elim (Sum.elim b₁ b₃ ∘ finSumFinEquiv.symm) (Sum.elim b₂ b₄ ∘ finSumFinEquiv.symm) =
      (parallelScattering Q R).mulVec
        (Sum.elim (Sum.elim a₁ a₃ ∘ finSumFinEquiv.symm)
          (Sum.elim a₂ a₄ ∘ finSumFinEquiv.symm)) := by
  obtain ⟨hb₁, hb₂⟩ := (sum_elim_eq_mulVec_iff Q a₁ a₂ b₁ b₂).mp hQ
  obtain ⟨hb₃, hb₄⟩ := (sum_elim_eq_mulVec_iff R a₃ a₄ b₃ b₄).mp hR
  rw [parallelScattering_def, fromBlocks_mulVec_sum_elim]; simp only [diagBlock_mulVec_sum_elim]
  congr 1 <;> · ext i; rcases h : finSumFinEquiv.symm i with _ | _ <;> simp [h, hb₁, hb₂, hb₃, hb₄]

/-- Series interconnection of two matched $2N$-port networks $\mathbf{Q}$ and $\mathbf{R}$. -/
theorem seriesScattering_matched {N : ℕ} {Q R : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ}
    (hQ : IsMatchedScattering Q) (hR : IsMatchedScattering R) :
    seriesScattering Q R =
      Matrix.fromBlocks 0 (Q.toBlocks₁₂ * R.toBlocks₁₂) (R.toBlocks₂₁ * Q.toBlocks₂₁) 0 := by
  rw [seriesScattering_def, hQ.1, hQ.2, hR.1, hR.2]; simp

/-- The series interconnection of two matched networks is matched. -/
theorem IsMatchedScattering.series {N : ℕ} {Q R : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ}
    (hQ : IsMatchedScattering Q) (hR : IsMatchedScattering R) :
    IsMatchedScattering (seriesScattering Q R) := by
  rw [seriesScattering_matched hQ hR]; exact ⟨rfl, rfl⟩

/-- Transmission scattering matrix of the series of two matched networks is
$\bar{\mathbf{R}}\bar{\mathbf{Q}}$. -/
theorem transmissionMatrix_seriesScattering_matched {N : ℕ}
    {Q R : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ} (hQ : IsMatchedScattering Q)
    (hR : IsMatchedScattering R) :
    transmissionMatrix (seriesScattering Q R) = transmissionMatrix R * transmissionMatrix Q := by
  rw [seriesScattering_matched hQ hR]; rfl

@[simp] theorem seriesScattering_matchedReciprocalScattering {N : ℕ}
    (Qbar Rbar : Matrix (Fin N) (Fin N) ℂ) :
    seriesScattering (matchedReciprocalScattering Qbar) (matchedReciprocalScattering Rbar) =
      matchedReciprocalScattering (Rbar * Qbar) := by
  rw [seriesScattering_matched (isMatchedScattering_matchedReciprocalScattering Qbar)
    (isMatchedScattering_matchedReciprocalScattering Rbar)]
  simp [matchedReciprocalScattering_def, transpose_mul]

/-- Parallel interconnection of two matched networks $\mathbf{Q}$ and $\mathbf{R}$. -/
theorem parallelScattering_matched {N M : ℕ}
    {Q : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ}
    {R : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ}
    (hQ : IsMatchedScattering Q) (hR : IsMatchedScattering R) :
    parallelScattering Q R =
      Matrix.fromBlocks 0 (diagBlock Q.toBlocks₁₂ R.toBlocks₁₂)
        (diagBlock Q.toBlocks₂₁ R.toBlocks₂₁) 0 := by
  rw [parallelScattering_def, hQ.1, hQ.2, hR.1, hR.2, diagBlock_zero]

/-- The parallel interconnection of two matched networks is matched. -/
theorem IsMatchedScattering.parallel {N M : ℕ}
    {Q : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ}
    {R : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ}
    (hQ : IsMatchedScattering Q) (hR : IsMatchedScattering R) :
    IsMatchedScattering (parallelScattering Q R) := by
  rw [parallelScattering_matched hQ hR]; exact ⟨rfl, rfl⟩

/-- Transmission scattering matrix of the parallel of two matched networks is
$\mathrm{diag}(\bar{\mathbf{Q}}, \bar{\mathbf{R}})$. -/
theorem transmissionMatrix_parallelScattering_matched {N M : ℕ}
    {Q : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ}
    {R : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ}
    (hQ : IsMatchedScattering Q) (hR : IsMatchedScattering R) :
    transmissionMatrix (parallelScattering Q R) =
      diagBlock (transmissionMatrix Q) (transmissionMatrix R) := by
  rw [parallelScattering_matched hQ hR]; rfl

@[simp] theorem parallelScattering_matchedReciprocalScattering {N M : ℕ}
    (Qbar : Matrix (Fin N) (Fin N) ℂ) (Rbar : Matrix (Fin M) (Fin M) ℂ) :
    parallelScattering (matchedReciprocalScattering Qbar) (matchedReciprocalScattering Rbar) =
      matchedReciprocalScattering (diagBlock Qbar Rbar) := by
  rw [parallelScattering_matched (isMatchedScattering_matchedReciprocalScattering Qbar)
    (isMatchedScattering_matchedReciprocalScattering Rbar)]
  simp [matchedReciprocalScattering_def]

end Papers.arxiv_2603_24604
