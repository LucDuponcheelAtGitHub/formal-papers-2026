module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shanxiang Lyu, "Symplectic Barnes-Wall GKP
   Codes: Deterministic $O(N \log^2 N)$ Decoding and Logarithmic Rate Scaling", arXiv:2608.00601
   (v1), https://arxiv.org/abs/2608.00601v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Symplectic Barnes-Wall GKP Code Generators and Phase-Space Operators

This module formalizes the phase-space and mode index hierarchy, the interleaved symplectic form
$\Omega_{2^m}$, the scaled symplectic rotation $R_m = I_{2^m} + \Omega_{2^m}$, its normalized
orthogonal-symplectic counterpart $R_m / \sqrt{2}$, the recursive symplectic Barnes-Wall generator
$G_m$, its butterfly network factorization, the symmetric Gram matrix $S_m = G_m^T G_m$, the
normalized symplectic overlap matrix $K_m = G_m^T \Omega_{2^m} G_m$, and the physical GKP
generator $\tilde{M}_m = \sqrt{2\pi}\, G_m$ from `arXiv:2608.00601v1`.

Recursion levels $m \ge 1$ acting on $N = 2^{m-1}$ bosonic modes ($2^m$ phase-space dimensions) are
indexed by $n = m - 1 : \mathbb{N}$ via recursive binary-tree index types `ModeIdx n` (of
cardinality $2^n$) and `PhaseIdx n` (of cardinality $2^{n+1}$), together with canonical equivalences
to `Fin (2 ^ n)` and `Fin (2 ^ (n + 1))`.

## Main declarations

- `Papers.arxiv_2608_00601.ModeIdx`, `Papers.arxiv_2608_00601.PhaseIdx`,
  `Papers.arxiv_2608_00601.phaseModeEquiv`, `Papers.arxiv_2608_00601.modeFinEquiv`,
  `Papers.arxiv_2608_00601.phaseFinEquiv`: mode and phase-space index hierarchy.
- `Papers.arxiv_2608_00601.sympForm2`, `Papers.arxiv_2608_00601.sympForm`,
  `Papers.arxiv_2608_00601.sympFormReal`: interleaved symplectic form $\Omega_{2^m}$ and its
  skew-symmetry, orthogonality, complex-structure ($\Omega^2 = -I$), and unit-determinant laws.
- `Papers.arxiv_2608_00601.sympRotation`, `Papers.arxiv_2608_00601.sympRotationReal`,
  `Papers.arxiv_2608_00601.normSympRotation`: scaled rotation $R_m = I_{2^m} + \Omega_{2^m}$
  satisfying $R_m^T R_m = 2 I_{2^m}$, $R_m^T \Omega_{2^m} R_m = 2 \Omega_{2^m}$, and
  $\det(R_m) = 2^{2^{m-1}}$, together with orthogonality, symplecticity, and unit determinant of
  $R_m / \sqrt{2}$.
- `Papers.arxiv_2608_00601.sbwGenerator`, `Papers.arxiv_2608_00601.butterflyLayer`,
  `Papers.arxiv_2608_00601.sbwGram`, `Papers.arxiv_2608_00601.sbwOverlap`,
  `Papers.arxiv_2608_00601.sbwGeneratorReal`, `Papers.arxiv_2608_00601.gkpGenerator`:
  recursive generator $G_m$, butterfly gate factorization, Gram matrix $S_m$, overlap matrix $K_m$,
  and physical GKP generator $\tilde{M}_m = \sqrt{2\pi}\, G_m$.

## Source correspondence

Corresponds to `sbw_gkp_arxiv_merged.tex` (`arXiv:2608.00601v1`):
- Interleaved symplectic convention $\Omega_{2N} = \bigoplus_{j=1}^N [[0, 1], [-1, 0]]$ (line 152):
  `sympForm2`, `sympForm`, `sympFormReal`, `transpose_sympForm`, `sympForm_mul_self`,
  `transpose_sympForm_mul_self`, `det_sympForm`.
- Recursive symplectic Barnes-Wall generator Eqs. (1) and (2) (lines 160–167):
  `sympRotation`, `transpose_sympRotation_mul_self`, `det_sympRotation`, `normSympRotation`,
  `transpose_normSympRotation_mul_self`, `transpose_normSympRotation_mul_sympFormReal_mul_self`,
  `det_normSympRotation`, `sbwGenerator`, `sbwGenerator_zero`, `sbwGenerator_succ`.
- Butterfly network factorization Fig. 1(b) (lines 107–149):
  `butterflyLayer`, `sbwGenerator_succ_eq_butterfly`.
- Gram matrix $S_m = G_m^T G_m$, overlap matrix $K_m = G_m^T \Omega_{2^m} G_m$, and physical GKP
  generator $\tilde{M}_m = \sqrt{2\pi}\, G_m$ (lines 171–180):
  `sbwGram`, `transpose_sbwGram`, `sbwOverlap`, `gkpGenerator`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_00601

open Matrix

/-! ## 1. Mode and Phase-Space Index Hierarchy -/

/-- Recursive binary-tree index type for the $N = 2^n$ bosonic modes at recursion depth $n$
(corresponding to recursion level $m = n + 1$ in `arXiv:2608.00601v1`). -/
@[expose, reducible]
def ModeIdx : ℕ → Type
  | 0 => Unit
  | n + 1 => ModeIdx n ⊕ ModeIdx n

/-- Definitional unfolding of `ModeIdx` at depth `0`. -/
theorem modeIdx_zero : ModeIdx 0 = Unit := by rfl

/-- Definitional unfolding of `ModeIdx` at depth `n + 1`. -/
theorem modeIdx_succ (n : ℕ) : ModeIdx (n + 1) = (ModeIdx n ⊕ ModeIdx n) := by rfl

/-- Decidable equality on `ModeIdx n`. -/
instance instDecidableEqModeIdx : (n : ℕ) → DecidableEq (ModeIdx n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n + 1 =>
    @instDecidableEqSum (ModeIdx n) (ModeIdx n)
      (instDecidableEqModeIdx n) (instDecidableEqModeIdx n)

/-- Finite enumeration of the $2^n$ bosonic modes `ModeIdx n`. -/
instance instFintypeModeIdx : (n : ℕ) → Fintype (ModeIdx n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 =>
    @instFintypeSum (ModeIdx n) (ModeIdx n)
      (instFintypeModeIdx n) (instFintypeModeIdx n)

/-- Canonical base-mode inhabitant of `ModeIdx n`. -/
instance instInhabitedModeIdx : (n : ℕ) → Inhabited (ModeIdx n)
  | 0 => ⟨()⟩
  | n + 1 => ⟨Sum.inl (@default (ModeIdx n) (instInhabitedModeIdx n))⟩

/-- At recursion depth $n$ ($m = n + 1$), there are $N = 2^n$ bosonic modes. -/
@[simp]
theorem card_modeIdx (n : ℕ) : Fintype.card (ModeIdx n) = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change @Fintype.card (ModeIdx n ⊕ ModeIdx n)
      (@instFintypeSum _ _ (instFintypeModeIdx n) (instFintypeModeIdx n)) = 2 ^ (n + 1)
    rw [Fintype.card_sum, ih]
    ring

/-- Recursive binary-tree index type for the $2^{n+1}$ real phase-space quadratures at recursion
depth $n$ (corresponding to recursion level $m = n + 1$ with $2^m$ phase-space coordinates). -/
@[expose, reducible]
def PhaseIdx : ℕ → Type
  | 0 => Fin 2
  | n + 1 => PhaseIdx n ⊕ PhaseIdx n

/-- Definitional unfolding of `PhaseIdx` at depth `0`. -/
theorem phaseIdx_zero : PhaseIdx 0 = Fin 2 := by rfl

/-- Definitional unfolding of `PhaseIdx` at depth `n + 1`. -/
theorem phaseIdx_succ (n : ℕ) : PhaseIdx (n + 1) = (PhaseIdx n ⊕ PhaseIdx n) := by rfl

/-- Decidable equality on `PhaseIdx n`. -/
instance instDecidableEqPhaseIdx : (n : ℕ) → DecidableEq (PhaseIdx n)
  | 0 => inferInstanceAs (DecidableEq (Fin 2))
  | n + 1 =>
    @instDecidableEqSum (PhaseIdx n) (PhaseIdx n)
      (instDecidableEqPhaseIdx n) (instDecidableEqPhaseIdx n)

/-- Finite enumeration of the $2^{n+1}$ phase-space quadratures `PhaseIdx n`. -/
instance instFintypePhaseIdx : (n : ℕ) → Fintype (PhaseIdx n)
  | 0 => inferInstanceAs (Fintype (Fin 2))
  | n + 1 =>
    @instFintypeSum (PhaseIdx n) (PhaseIdx n)
      (instFintypePhaseIdx n) (instFintypePhaseIdx n)

/-- Canonical first-quadrature inhabitant of `PhaseIdx n`. -/
instance instInhabitedPhaseIdx : (n : ℕ) → Inhabited (PhaseIdx n)
  | 0 => ⟨(0 : Fin 2)⟩
  | n + 1 => ⟨Sum.inl (@default (PhaseIdx n) (instInhabitedPhaseIdx n))⟩

/-- At recursion depth $n$ ($m = n + 1$), the phase-space dimension is $2^{n+1} = 2^m$. -/
@[simp]
theorem card_phaseIdx (n : ℕ) : Fintype.card (PhaseIdx n) = 2 ^ (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change @Fintype.card (PhaseIdx n ⊕ PhaseIdx n)
      (@instFintypeSum _ _ (instFintypePhaseIdx n) (instFintypePhaseIdx n)) = 2 ^ (n + 2)
    rw [Fintype.card_sum, ih]
    ring

/-- Interleaved coordinate equivalence identifying each phase-space index in `PhaseIdx n` with a
mode index $j \in \mathrm{ModeIdx}(n)$ and a quadrature index $a \in \{0, 1\}$ ($q_j$ for $a = 0$,
$p_j$ for $a = 1$). -/
def phaseModeEquiv : (n : ℕ) → PhaseIdx n ≃ ModeIdx n × Fin 2
  | 0 =>
    { toFun := fun i ↦ ((), i)
      invFun := fun p ↦ p.2
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨(), _⟩ ↦ rfl }
  | n + 1 =>
    ((phaseModeEquiv n).sumCongr (phaseModeEquiv n)).trans
      (Equiv.sumProdDistrib (ModeIdx n) (ModeIdx n) (Fin 2)).symm

/-- Action of `(phaseModeEquiv 0).symm` at base depth `n = 0`. -/
theorem phaseModeEquiv_zero_symm (j : ModeIdx 0) (a : Fin 2) :
    (phaseModeEquiv 0).symm (j, a) = a := by rfl

/-- Action of `phaseModeEquiv (n + 1)` on the left half `Sum.inl i`. -/
theorem phaseModeEquiv_succ_inl (n : ℕ) (i : PhaseIdx n) :
    phaseModeEquiv (n + 1) (Sum.inl i) =
      (Sum.inl (phaseModeEquiv n i).1, (phaseModeEquiv n i).2) := by rfl

/-- Action of `phaseModeEquiv (n + 1)` on the right half `Sum.inr i`. -/
theorem phaseModeEquiv_succ_inr (n : ℕ) (i : PhaseIdx n) :
    phaseModeEquiv (n + 1) (Sum.inr i) =
      (Sum.inr (phaseModeEquiv n i).1, (phaseModeEquiv n i).2) := by rfl

/-- Action of `(phaseModeEquiv (n + 1)).symm` on `(Sum.inl j, a)`. -/
theorem phaseModeEquiv_succ_symm_inl (n : ℕ) (j : ModeIdx n) (a : Fin 2) :
    (phaseModeEquiv (n + 1)).symm (Sum.inl j, a) =
      Sum.inl ((phaseModeEquiv n).symm (j, a)) := by rfl

/-- Action of `(phaseModeEquiv (n + 1)).symm` on `(Sum.inr j, a)`. -/
theorem phaseModeEquiv_succ_symm_inr (n : ℕ) (j : ModeIdx n) (a : Fin 2) :
    (phaseModeEquiv (n + 1)).symm (Sum.inr j, a) =
      Sum.inr ((phaseModeEquiv n).symm (j, a)) := by rfl

/-- Canonical equivalence between `ModeIdx n` and `Fin (2 ^ n)`. -/
def modeFinEquiv : (n : ℕ) → ModeIdx n ≃ Fin (2 ^ n)
  | 0 => finOneEquiv.symm
  | n + 1 =>
    ((modeFinEquiv n).sumCongr (modeFinEquiv n)).trans
      (finSumFinEquiv.trans (finCongr (by ring)))

/-- Canonical equivalence between `PhaseIdx n` and `Fin (2 ^ (n + 1))`. -/
def phaseFinEquiv : (n : ℕ) → PhaseIdx n ≃ Fin (2 ^ (n + 1))
  | 0 => Equiv.refl (Fin 2)
  | n + 1 =>
    ((phaseFinEquiv n).sumCongr (phaseFinEquiv n)).trans
      (finSumFinEquiv.trans (finCongr (by ring)))

/-! ## 2. Interleaved Symplectic Form $\Omega_{2^m}$ -/

/-- The single-mode $2 \times 2$ canonical symplectic matrix
$\Omega_2 = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ over $\mathbb{Z}$. -/
def sympForm2 : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![![0, 1], ![-1, 0]]

/-- Definitional unfolding of `sympForm2`. -/
theorem sympForm2_def : sympForm2 = Matrix.of ![![0, 1], ![-1, 0]] := by rfl

/-- Entry `(0, 0)` of `sympForm2`. -/
@[simp]
theorem sympForm2_zero_zero : sympForm2 0 0 = 0 := by rfl

/-- Entry `(0, 1)` of `sympForm2`. -/
@[simp]
theorem sympForm2_zero_one : sympForm2 0 1 = 1 := by rfl

/-- Entry `(1, 0)` of `sympForm2`. -/
@[simp]
theorem sympForm2_one_zero : sympForm2 1 0 = -1 := by rfl

/-- Entry `(1, 1)` of `sympForm2`. -/
@[simp]
theorem sympForm2_one_one : sympForm2 1 1 = 0 := by rfl

/-- Skew-symmetry of the single-mode symplectic form: $\Omega_2^T = -\Omega_2$. -/
@[simp]
theorem transpose_sympForm2 : sympForm2ᵀ = -sympForm2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Complex-structure identity for the single-mode symplectic form: $\Omega_2^2 = -I_2$. -/
@[simp]
theorem sympForm2_mul_self : sympForm2 * sympForm2 = -(1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Unit determinant of the single-mode symplectic form: $\det(\Omega_2) = 1$. -/
@[simp]
theorem det_sympForm2 : sympForm2.det = 1 := by
  decide

/-- The interleaved block-diagonal symplectic matrix
$\Omega_{2^m} = \bigoplus_{j=1}^{2^{m-1}} \Omega_2$ over $\mathbb{Z}$ at recursion depth $n$
($m = n + 1$). -/
def sympForm : (n : ℕ) → Matrix (PhaseIdx n) (PhaseIdx n) ℤ
  | 0 => sympForm2
  | n + 1 => Matrix.fromBlocks (sympForm n) 0 0 (sympForm n)

/-- Base case of `sympForm` at depth `0` ($m = 1$). -/
@[simp]
theorem sympForm_zero : sympForm 0 = sympForm2 := by rfl

/-- Recursive block-diagonal decomposition $\Omega_{2^{m+1}} = \Omega_{2^m} \oplus \Omega_{2^m}$. -/
theorem sympForm_succ (n : ℕ) :
    sympForm (n + 1) = Matrix.fromBlocks (sympForm n) 0 0 (sympForm n) := by rfl

/-- Antisymmetry of the interleaved symplectic form: $\Omega_{2^m}^T = -\Omega_{2^m}$. -/
@[simp]
theorem transpose_sympForm (n : ℕ) : (sympForm n)ᵀ = -sympForm n := by
  induction n with
  | zero => exact transpose_sympForm2
  | succ n ih =>
    rw [sympForm_succ, fromBlocks_transpose, transpose_zero, ih, fromBlocks_neg, neg_zero]

/-- Complex-structure identity for the interleaved symplectic form:
$\Omega_{2^m}^2 = -I_{2^m}$. -/
@[simp]
theorem sympForm_mul_self (n : ℕ) :
    sympForm n * sympForm n = -(1 : Matrix (PhaseIdx n) (PhaseIdx n) ℤ) := by
  induction n with
  | zero => exact sympForm2_mul_self
  | succ n ih =>
    rw [sympForm_succ, fromBlocks_multiply]
    simp [ih, ← fromBlocks_one, fromBlocks_neg]

/-- Orthogonality of the interleaved symplectic form: $\Omega_{2^m}^T \Omega_{2^m} = I_{2^m}$. -/
theorem transpose_sympForm_mul_self (n : ℕ) :
    (sympForm n)ᵀ * sympForm n = (1 : Matrix (PhaseIdx n) (PhaseIdx n) ℤ) := by
  rw [transpose_sympForm, Matrix.neg_mul, sympForm_mul_self, neg_neg]

/-- Right orthogonality of the interleaved symplectic form:
$\Omega_{2^m} \Omega_{2^m}^T = I_{2^m}$. -/
theorem sympForm_mul_transpose_self (n : ℕ) :
    sympForm n * (sympForm n)ᵀ = (1 : Matrix (PhaseIdx n) (PhaseIdx n) ℤ) := by
  rw [transpose_sympForm, Matrix.mul_neg, sympForm_mul_self, neg_neg]

/-- The determinant of the interleaved symplectic form is $1$ for every level $m \ge 1$. -/
@[simp]
theorem det_sympForm (n : ℕ) : (sympForm n).det = 1 := by
  induction n with
  | zero => exact det_sympForm2
  | succ n ih =>
    rw [sympForm_succ, det_fromBlocks_zero₁₂, ih, mul_one]

/-- The real-valued interleaved symplectic matrix $\Omega_{2^m}$ over $\mathbb{R}$. -/
def sympFormReal (n : ℕ) : Matrix (PhaseIdx n) (PhaseIdx n) ℝ :=
  (sympForm n).map Int.cast

/-- Definitional unfolding of `sympFormReal`. -/
theorem sympFormReal_def (n : ℕ) : sympFormReal n = (sympForm n).map Int.cast := by rfl

/-- Real cast representation of `sympFormReal`. -/
theorem sympFormReal_eq_cast (n : ℕ) :
    sympFormReal n = (Int.castRingHom ℝ).mapMatrix (sympForm n) := by rfl

/-- Antisymmetry of `sympFormReal`: $\Omega_{2^m}^T = -\Omega_{2^m}$ over $\mathbb{R}$. -/
@[simp]
theorem transpose_sympFormReal (n : ℕ) : (sympFormReal n)ᵀ = -sympFormReal n := by
  rw [sympFormReal_def, ← transpose_map, transpose_sympForm]
  ext i j
  simp

/-- Complex-structure identity for `sympFormReal`: $\Omega_{2^m}^2 = -I_{2^m}$ over
$\mathbb{R}$. -/
@[simp]
theorem sympFormReal_mul_self (n : ℕ) :
    sympFormReal n * sympFormReal n = -(1 : Matrix (PhaseIdx n) (PhaseIdx n) ℝ) := by
  rw [sympFormReal_eq_cast, ← map_mul ((Int.castRingHom ℝ).mapMatrix), sympForm_mul_self,
    map_neg, map_one]

/-- Orthogonality of `sympFormReal`: $\Omega_{2^m}^T \Omega_{2^m} = I_{2^m}$ over $\mathbb{R}$. -/
theorem transpose_sympFormReal_mul_self (n : ℕ) :
    (sympFormReal n)ᵀ * sympFormReal n = (1 : Matrix (PhaseIdx n) (PhaseIdx n) ℝ) := by
  rw [transpose_sympFormReal, Matrix.neg_mul, sympFormReal_mul_self, neg_neg]

/-- Right orthogonality of `sympFormReal`: $\Omega_{2^m} \Omega_{2^m}^T = I_{2^m}$ over
$\mathbb{R}$. -/
theorem sympFormReal_mul_transpose_self (n : ℕ) :
    sympFormReal n * (sympFormReal n)ᵀ = (1 : Matrix (PhaseIdx n) (PhaseIdx n) ℝ) := by
  rw [transpose_sympFormReal, Matrix.mul_neg, sympFormReal_mul_self, neg_neg]

/-- Unit determinant of `sympFormReal`: $\det(\Omega_{2^m}) = 1$ over $\mathbb{R}$. -/
@[simp]
theorem det_sympFormReal (n : ℕ) : (sympFormReal n).det = 1 := by
  rw [sympFormReal_eq_cast, ← RingHom.map_det, det_sympForm, map_one]

/-! ## 3. Scaled Symplectic Rotation $R_m = I_{2^m} + \Omega_{2^m}$ -/

/-- The integer scaled symplectic rotation matrix $R_m = I_{2^m} + \Omega_{2^m}$ at recursion
depth $n$ ($m = n + 1$). -/
def sympRotation (n : ℕ) : Matrix (PhaseIdx n) (PhaseIdx n) ℤ :=
  1 + sympForm n

/-- Definitional unfolding of `sympRotation`. -/
theorem sympRotation_def (n : ℕ) : sympRotation n = 1 + sympForm n := by rfl

/-- Block-diagonal decomposition of `sympRotation`: $R_{m+1} = R_m \oplus R_m$. -/
theorem sympRotation_succ (n : ℕ) :
    sympRotation (n + 1) = Matrix.fromBlocks (sympRotation n) 0 0 (sympRotation n) := by
  rw [sympRotation_def, sympForm_succ, ← fromBlocks_one, fromBlocks_add]
  simp [sympRotation_def]

/-- Transpose of `sympRotation`: $R_m^T = I_{2^m} - \Omega_{2^m}$. -/
theorem transpose_sympRotation (n : ℕ) : (sympRotation n)ᵀ = 1 - sympForm n := by
  rw [sympRotation_def, transpose_add, transpose_one, transpose_sympForm, sub_eq_add_neg]

/-- Scaled orthogonality of $R_m$: $R_m^T R_m = 2 I_{2^m}$ (line 167). -/
@[simp]
theorem transpose_sympRotation_mul_self (n : ℕ) :
    (sympRotation n)ᵀ * sympRotation n =
      (2 : ℤ) • (1 : Matrix (PhaseIdx n) (PhaseIdx n) ℤ) := by
  rw [transpose_sympRotation, sympRotation_def, sub_mul, one_mul, mul_add,
    mul_one, sympForm_mul_self]
  ext i j
  simp
  ring

/-- Right scaled orthogonality of $R_m$: $R_m R_m^T = 2 I_{2^m}$. -/
@[simp]
theorem sympRotation_mul_transpose_self (n : ℕ) :
    sympRotation n * (sympRotation n)ᵀ =
      (2 : ℤ) • (1 : Matrix (PhaseIdx n) (PhaseIdx n) ℤ) := by
  rw [transpose_sympRotation, sympRotation_def, add_mul, one_mul, mul_sub,
    mul_one, sympForm_mul_self]
  ext i j
  simp
  ring

/-- Left symplectic product identity $\Omega_{2^m} R_m = \Omega_{2^m} - I_{2^m}$ (line 195). -/
theorem sympForm_mul_sympRotation (n : ℕ) :
    sympForm n * sympRotation n = sympForm n - 1 := by
  rw [sympRotation_def, mul_add, mul_one, sympForm_mul_self, sub_eq_add_neg]

/-- Right transpose symplectic product identity $R_m^T \Omega_{2^m} = \Omega_{2^m} + I_{2^m}$
(line 195). -/
theorem transpose_sympRotation_mul_sympForm (n : ℕ) :
    (sympRotation n)ᵀ * sympForm n = sympForm n + 1 := by
  rw [transpose_sympRotation, sub_mul, one_mul, sympForm_mul_self, sub_neg_eq_add]

/-- Commutation of $R_m$ and $\Omega_{2^m}$: $\Omega_{2^m} R_m = R_m \Omega_{2^m}$. -/
theorem sympForm_mul_sympRotation_comm (n : ℕ) :
    sympForm n * sympRotation n = sympRotation n * sympForm n := by
  rw [sympRotation_def, mul_add, add_mul, mul_one, one_mul]

/-- Scaled symplectic preservation identity $R_m^T \Omega_{2^m} R_m = 2 \Omega_{2^m}$
(line 195). -/
@[simp]
theorem transpose_sympRotation_mul_sympForm_mul_self (n : ℕ) :
    (sympRotation n)ᵀ * sympForm n * sympRotation n = (2 : ℤ) • sympForm n := by
  rw [Matrix.mul_assoc, sympForm_mul_sympRotation, transpose_sympRotation,
    sub_mul, one_mul, mul_sub, mul_one, sympForm_mul_self]
  ext i j
  simp
  ring

/-- Base determinant $\det(R_1) = 2$ at depth `0` ($m = 1$). -/
theorem det_sympRotation_zero : (sympRotation 0).det = 2 := by
  decide

/-- Exact determinant formula $\det(R_m) = 2^{2^{m-1}}$ ($= 2^{2^n}$ at depth $n = m - 1$,
line 167). -/
@[simp]
theorem det_sympRotation (n : ℕ) : (sympRotation n).det = 2 ^ (2 ^ n) := by
  induction n with
  | zero => exact det_sympRotation_zero
  | succ n ih =>
    rw [sympRotation_succ, det_fromBlocks_zero₁₂, ih, ← pow_add, pow_succ, mul_two]

/-- The real-valued scaled symplectic rotation $R_m = I_{2^m} + \Omega_{2^m}$ over $\mathbb{R}$. -/
def sympRotationReal (n : ℕ) : Matrix (PhaseIdx n) (PhaseIdx n) ℝ :=
  (sympRotation n).map Int.cast

/-- Definitional unfolding of `sympRotationReal`. -/
theorem sympRotationReal_def (n : ℕ) : sympRotationReal n = (sympRotation n).map Int.cast := by rfl

/-- Real cast representation of `sympRotationReal`. -/
theorem sympRotationReal_eq_cast (n : ℕ) :
    sympRotationReal n = (Int.castRingHom ℝ).mapMatrix (sympRotation n) := by rfl

/-- Transpose of `sympRotationReal` as the cast of `(sympRotation n)ᵀ`. -/
theorem transpose_sympRotationReal_eq_cast (n : ℕ) :
    (sympRotationReal n)ᵀ = (Int.castRingHom ℝ).mapMatrix (sympRotation n)ᵀ := by
  ext i j
  simp [sympRotationReal_def]

/-- Scaled orthogonality of `sympRotationReal`: $R_m^T R_m = 2 I_{2^m}$ over $\mathbb{R}$. -/
@[simp]
theorem transpose_sympRotationReal_mul_self (n : ℕ) :
    (sympRotationReal n)ᵀ * sympRotationReal n =
      (2 : ℝ) • (1 : Matrix (PhaseIdx n) (PhaseIdx n) ℝ) := by
  rw [transpose_sympRotationReal_eq_cast, sympRotationReal_eq_cast,
    ← map_mul ((Int.castRingHom ℝ).mapMatrix), transpose_sympRotation_mul_self,
    map_zsmul, map_one]
  ext i j
  simp [two_smul]
  ring

/-- Scaled symplectic preservation of `sympRotationReal`:
$R_m^T \Omega_{2^m} R_m = 2 \Omega_{2^m}$ over $\mathbb{R}$. -/
@[simp]
theorem transpose_sympRotationReal_mul_sympFormReal_mul_self (n : ℕ) :
    (sympRotationReal n)ᵀ * sympFormReal n * sympRotationReal n =
      (2 : ℝ) • sympFormReal n := by
  rw [transpose_sympRotationReal_eq_cast, sympFormReal_eq_cast, sympRotationReal_eq_cast,
    ← map_mul ((Int.castRingHom ℝ).mapMatrix), ← map_mul ((Int.castRingHom ℝ).mapMatrix),
    transpose_sympRotation_mul_sympForm_mul_self]
  ext i j
  simp [two_smul]
  ring

/-- Determinant of `sympRotationReal`: $\det(R_m) = 2^{2^n}$ over $\mathbb{R}$. -/
@[simp]
theorem det_sympRotationReal (n : ℕ) : (sympRotationReal n).det = (2 : ℝ) ^ (2 ^ n) := by
  rw [sympRotationReal_eq_cast, ← RingHom.map_det, det_sympRotation, map_pow, map_ofNat]

/-- The normalized real rotation matrix $R_m / \sqrt{2}$ (line 167). -/
noncomputable def normSympRotation (n : ℕ) : Matrix (PhaseIdx n) (PhaseIdx n) ℝ :=
  (1 / Real.sqrt 2) • sympRotationReal n

/-- Definitional unfolding of `normSympRotation`. -/
theorem normSympRotation_def (n : ℕ) :
    normSympRotation n = (1 / Real.sqrt 2) • sympRotationReal n := by rfl

/-- $R_m / \sqrt{2}$ is an orthogonal matrix: $(R_m / \sqrt{2})^T (R_m / \sqrt{2}) = I_{2^m}$
(line 167). -/
@[simp]
theorem transpose_normSympRotation_mul_self (n : ℕ) :
    (normSympRotation n)ᵀ * normSympRotation n = (1 : Matrix (PhaseIdx n) (PhaseIdx n) ℝ) := by
  rw [normSympRotation_def, transpose_smul, smul_mul_smul,
    transpose_sympRotationReal_mul_self, smul_smul]
  have hsqrt : 1 / Real.sqrt 2 * (1 / Real.sqrt 2) * 2 = 1 := by
    rw [one_div_mul_one_div, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_mul_self (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel two_ne_zero]
  rw [hsqrt, one_smul]

/-- $R_m / \sqrt{2}$ is a symplectic matrix:
$(R_m / \sqrt{2})^T \Omega_{2^m} (R_m / \sqrt{2}) = \Omega_{2^m}$ (line 167). -/
@[simp]
theorem transpose_normSympRotation_mul_sympFormReal_mul_self (n : ℕ) :
    (normSympRotation n)ᵀ * sympFormReal n * normSympRotation n = sympFormReal n := by
  rw [normSympRotation_def, transpose_smul, smul_mul, smul_mul_smul,
    transpose_sympRotationReal_mul_sympFormReal_mul_self, smul_smul]
  have hsqrt : 1 / Real.sqrt 2 * (1 / Real.sqrt 2) * 2 = 1 := by
    rw [one_div_mul_one_div, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_mul_self (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel two_ne_zero]
  rw [hsqrt, one_smul]

/-- $R_m / \sqrt{2}$ has unit determinant: $\det(R_m / \sqrt{2}) = 1$ (line 167). -/
@[simp]
theorem det_normSympRotation (n : ℕ) : (normSympRotation n).det = 1 := by
  rw [normSympRotation_def, det_smul, card_phaseIdx, det_sympRotationReal, pow_succ',
    pow_mul, one_div, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    inv_pow, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)]

/-! ## 4. Recursive Symplectic Barnes-Wall Generator $G_m$, Gram $S_m$, and Overlap $K_m$ -/

/-- The recursive symplectic Barnes-Wall generator matrix $G_m \in M_{2^m}(\mathbb{Z})$ at
recursion depth $n$ ($m = n + 1$), defined by $G_1 = I_2$ and
$G_{m+1} = \begin{pmatrix} G_m & 0 \\ G_m & R_m G_m \end{pmatrix}$. -/
def sbwGenerator : (n : ℕ) → Matrix (PhaseIdx n) (PhaseIdx n) ℤ
  | 0 => 1
  | n + 1 =>
    Matrix.fromBlocks (sbwGenerator n) 0 (sbwGenerator n) (sympRotation n * sbwGenerator n)

/-- Base case $G_1 = I_2$ at depth `0` ($m = 1$). -/
@[simp]
theorem sbwGenerator_zero : sbwGenerator 0 = 1 := by rfl

/-- Recursive block step $G_{m+1} = \begin{pmatrix} G_m & 0 \\ G_m & R_m G_m \end{pmatrix}$. -/
theorem sbwGenerator_succ (n : ℕ) :
    sbwGenerator (n + 1) =
      Matrix.fromBlocks (sbwGenerator n) 0 (sbwGenerator n) (sympRotation n * sbwGenerator n) := by
  rfl

/-- Single butterfly entangling layer $\begin{pmatrix} I_{2^m} & 0 \\ I_{2^m} & R_m \end{pmatrix}$
at recursion step $m \to m + 1$ (Fig. 1(b)). -/
def butterflyLayer (n : ℕ) : Matrix (PhaseIdx (n + 1)) (PhaseIdx (n + 1)) ℤ :=
  Matrix.fromBlocks 1 0 1 (sympRotation n)

/-- Definitional unfolding of `butterflyLayer`. -/
theorem butterflyLayer_def (n : ℕ) :
    butterflyLayer n = Matrix.fromBlocks 1 0 1 (sympRotation n) := by rfl

/-- Hierarchical butterfly network factorization of the generator recursion:
$G_{m+1} = \begin{pmatrix} I_{2^m} & 0 \\ I_{2^m} & R_m \end{pmatrix} (G_m \oplus G_m)$
(Fig. 1(b)). -/
theorem sbwGenerator_succ_eq_butterfly (n : ℕ) :
    sbwGenerator (n + 1) =
      butterflyLayer n * Matrix.fromBlocks (sbwGenerator n) 0 0 (sbwGenerator n) := by
  rw [sbwGenerator_succ, butterflyLayer_def, fromBlocks_multiply]
  simp

/-- The integer Gram matrix $S_m = G_m^T G_m$ at recursion depth $n$ ($m = n + 1$, line 180). -/
def sbwGram (n : ℕ) : Matrix (PhaseIdx n) (PhaseIdx n) ℤ :=
  (sbwGenerator n)ᵀ * sbwGenerator n

/-- Definitional unfolding of `sbwGram`. -/
theorem sbwGram_def (n : ℕ) : sbwGram n = (sbwGenerator n)ᵀ * sbwGenerator n := by rfl

/-- Base case $S_1 = I_2$ at depth `0` ($m = 1$). -/
@[simp]
theorem sbwGram_zero : sbwGram 0 = 1 := by
  simp [sbwGram_def]

/-- Symmetry of the Gram matrix $S_m$: $S_m^T = S_m$ (line 180). -/
@[simp]
theorem transpose_sbwGram (n : ℕ) : (sbwGram n)ᵀ = sbwGram n := by
  rw [sbwGram_def, transpose_mul, transpose_transpose]

/-- The normalized symplectic overlap matrix $K_m := G_m^T \Omega_{2^m} G_m$ over $\mathbb{Z}$ at
recursion depth $n$ ($m = n + 1$, Theorem 1, line 172). -/
def sbwOverlap (n : ℕ) : Matrix (PhaseIdx n) (PhaseIdx n) ℤ :=
  (sbwGenerator n)ᵀ * sympForm n * sbwGenerator n

/-- Definitional unfolding of `sbwOverlap`. -/
theorem sbwOverlap_def (n : ℕ) :
    sbwOverlap n = (sbwGenerator n)ᵀ * sympForm n * sbwGenerator n := by rfl

/-- Base case $K_1 = \Omega_2$ at depth `0` ($m = 1$, line 178). -/
@[simp]
theorem sbwOverlap_zero : sbwOverlap 0 = sympForm2 := by
  change (1 : Matrix (Fin 2) (Fin 2) ℤ)ᵀ * sympForm2 * 1 = sympForm2
  simp

/-- The real-valued symplectic Barnes-Wall generator $G_m$ over $\mathbb{R}$. -/
def sbwGeneratorReal (n : ℕ) : Matrix (PhaseIdx n) (PhaseIdx n) ℝ :=
  (sbwGenerator n).map Int.cast

/-- Definitional unfolding of `sbwGeneratorReal`. -/
theorem sbwGeneratorReal_def (n : ℕ) : sbwGeneratorReal n = (sbwGenerator n).map Int.cast := by rfl

/-- Real cast representation of `sbwGeneratorReal`. -/
theorem sbwGeneratorReal_eq_cast (n : ℕ) :
    sbwGeneratorReal n = (Int.castRingHom ℝ).mapMatrix (sbwGenerator n) := by rfl

/-- The physical multimode GKP stabilizer generator matrix $\tilde{M}_m = \sqrt{2\pi}\, G_m$ over
$\mathbb{R}$ at recursion depth $n$ ($m = n + 1$, Theorem 1, line 174). -/
noncomputable def gkpGenerator (n : ℕ) : Matrix (PhaseIdx n) (PhaseIdx n) ℝ :=
  Real.sqrt (2 * Real.pi) • sbwGeneratorReal n

/-- Definitional unfolding of `gkpGenerator`. -/
theorem gkpGenerator_def (n : ℕ) :
    gkpGenerator n = Real.sqrt (2 * Real.pi) • sbwGeneratorReal n := by rfl

end Papers.arxiv_2608_00601
