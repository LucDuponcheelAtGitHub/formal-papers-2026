module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grace Jolly, Rachel Nicks, Stefan Ruschel,
   Gulistan Iskenderoglu, Stephen Coombes, "Phase oscillator networks with multiple and
   state-dependent delays: A framework for exploring white matter plasticity in neurodynamics",
   arXiv:2609.08619, https://arxiv.org/abs/2609.08619. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Grace Jolly, Rachel Nicks, Stefan Ruschel,
Gulistan Iskenderoglu, and Stephen Coombes, "Phase oscillator networks with multiple and
state-dependent delays: A framework for exploring white matter plasticity in neurodynamics",
arXiv:2609.08619 (v1), https://arxiv.org/abs/2609.08619. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import PaperLib.LinearAlgebra.Matrix.Spark
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Papers.arxiv_2609_08619.SpectralDefs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Ring Networks, Twisted States, Circulant Spectra, and Order Parameters

Formalizes Section IV and Appendix B.2 of Jolly, Nicks, Ruschel, Iskenderoglu, and
Coombes (`arXiv:2609.08619v1`):

1. **Ring distance and circulant space-time connectome**: `ringSteps`, `ringDist`, cyclic
   invariance, circulant symmetric weights $W_{ij} = w(\mathrm{dist}(i,j))$, and delays
   $\tau_{ij}$ with self-delay $\tau_0$ and conduction speed $v > 0$.
2. **Synchronous, splay, and $q$-twisted states**: $\phi_i^{(q)} = 2\pi q i / N$, exact DDE
   reduction to `IsRingTwistedFreq` ($v > 0$), and reappearance under
   $\Omega d / v' = \Omega d / v + 2\pi n$ ($v, v' > 0$).
3. **Circulant Fourier eigenstructure**: representation of `delayJacobian` and `charMatrix` via
   `Matrix.rowCirculant` (`PaperLib.LinearAlgebra.Matrix.CirculantSpectral`), orthonormal
   positive-phase DFT columns of `(Matrix.dftMatrix N)ᴴ` (`PaperLib.LinearAlgebra.Matrix.Spark`),
   and exact `charDet` factorization via `Matrix.det_rowCirculant_eq_prod_eval`.
4. **Kuramoto–Daido order parameters $R_M$**: `kuramotoDaidoOrder`, bounds, shift/trajectory
   invariance, twisted-state divisibility dichotomy, cluster criterion, and $N = 30$, $q = 3$.
5. **Appendix B.2 parametric plotting**: `expDecayWeight`, `wizardHatWeight`, `selfDelayMap`
   strict monotonicity and bijectivity (including Figs. 2, 3, and 5), and `ring_parametric_iff`.

## Main declarations

- `Papers.arxiv_2609_08619.ringSteps`, `Papers.arxiv_2609_08619.ringDist`,
  `Papers.arxiv_2609_08619.ringDist_sub_eq`,
  `Papers.arxiv_2609_08619.ringDist_neg_right`, `Papers.arxiv_2609_08619.ringWeightGen`,
  `Papers.arxiv_2609_08619.ringWeightMatrix`,
  `Papers.arxiv_2609_08619.of_ringWeightMatrix_eq_circulant`,
  `Papers.arxiv_2609_08619.isSymm_of_ringWeightMatrix`,
  `Papers.arxiv_2609_08619.ringDelayGen`,
  `Papers.arxiv_2609_08619.ringDelayMatrix`, `Papers.arxiv_2609_08619.ringDelayMatrix_eq_gen`,
  `Papers.arxiv_2609_08619.of_ringDelayMatrix_eq_circulant`,
  `Papers.arxiv_2609_08619.ringDelayMatrix_nonneg`.
- `Papers.arxiv_2609_08619.twistedPhase`, `Papers.arxiv_2609_08619.splayPhase`,
  `Papers.arxiv_2609_08619.IsRingTwistedFreq`,
  `Papers.arxiv_2609_08619.isPhaseLockedState_twistedPhase_iff`,
  `Papers.arxiv_2609_08619.isPhaseNetworkDDESolution_twistedPhase_iff`,
  `Papers.arxiv_2609_08619.IsRingTwistedFreq.reappear_speed`,
  `Papers.arxiv_2609_08619.IsRingTwistedFreq.shift_inv_speed`.
- `Papers.arxiv_2609_08619.ringJacobianGen`,
  `Papers.arxiv_2609_08619.ringRowSum`, `Papers.arxiv_2609_08619.ringModeEigenvalue`,
  `Papers.arxiv_2609_08619.ringModeEigenvalue_eq_eval_circulantPoly`,
  `Papers.arxiv_2609_08619.delayJacobian_twistedPhase_eq_rowCirculant`,
  `Papers.arxiv_2609_08619.delayJacobian_twistedPhase_apply`,
  `Papers.arxiv_2609_08619.charMatrix_twistedPhase_eq_rowCirculant`,
  `Papers.arxiv_2609_08619.delayJacobian_mulVec_conjTranspose_dftMatrix_col`,
  `Papers.arxiv_2609_08619.charMatrix_mulVec_conjTranspose_dftMatrix_col`,
  `Papers.arxiv_2609_08619.charDet_twistedPhase_eq_prod`,
  `Papers.arxiv_2609_08619.erratum4_ring_splay_not_dist_symm`.
- `Papers.arxiv_2609_08619.kuramotoDaidoOrder`,
  `Papers.arxiv_2609_08619.kuramotoDaidoOrder_twistedPhase`,
  `Papers.arxiv_2609_08619.kuramotoDaidoOrder_one_twistedPhase_eq_zero`,
  `Papers.arxiv_2609_08619.kuramotoDaidoOrder_eq_one_of_equally_spaced_clusters`,
  `Papers.arxiv_2609_08619.kuramotoDaidoOrder_thirty_threeTwisted`.
- `Papers.arxiv_2609_08619.expDecayWeight`, `Papers.arxiv_2609_08619.wizardHatWeight`,
  `Papers.arxiv_2609_08619.wizardHatWeight_zero_pos`,
  `Papers.arxiv_2609_08619.wizardHatWeight_six_neg`,
  `Papers.arxiv_2609_08619.selfDelayMap`, `Papers.arxiv_2609_08619.strictMono_selfDelayMap`,
  `Papers.arxiv_2609_08619.bijective_selfDelayMap`,
  `Papers.arxiv_2609_08619.bijective_selfDelayMap_fig2`,
  `Papers.arxiv_2609_08619.bijective_selfDelayMap_fig3`,
  `Papers.arxiv_2609_08619.bijective_selfDelayMap_fig5`,
  `Papers.arxiv_2609_08619.ring_parametric_iff`,
  `Papers.arxiv_2609_08619.isRingTwistedFreq_of_parametric`.

## Source correspondence

Corresponds to Section IV (, , ,
, , , Section IV.A,
Figs. 2, 3, 5) and Appendix B.2 (,
–) of
`ChaosPaperPhaseDelays.tex`. (In Section IV.A, the paper states
$R_1 = 0$ for nontrivial twisted states $q \in \{1, \ldots, N - 1\}$, where $N \nmid q$ holds
automatically; `kuramotoDaidoOrder_twistedPhase` gives the full divisibility dichotomy.)

## Formalization Notes

- In Section IV, phase-lag and delay-Jacobian entries along a $q$-twisted state
  are written with subscript $\mathrm{dist}(i, j)$, whereas for $2q \not\equiv 0 \pmod{N}$ the
  phase lag $\phi_j^{(q)} - \phi_i^{(q)} \pmod{2\pi}$ depends on the oriented cyclic offset
  $(j - i) \bmod N$ rather than $\mathrm{dist}(i, j)$. Both `delayJacobian_twistedPhase_apply`
  and  hold verbatim when indexed by $j - i$, whereas
  `Papers.arxiv_2609_08619.erratum4_ring_splay_not_dist_symm` exhibits a phase-locked splay
  witness with symmetric distances/weights/delays yet $\mathrm{Re}(\mathcal{J}_{01}(0)) < 0 <
  \mathrm{Re}(\mathcal{J}_{10}(0))$.
-/

public section

namespace Papers.arxiv_2609_08619

open scoped Matrix

/-! ### Ring distance and circulant space-time connectome -/

section RingConnectome

/-- Discrete ring step distance $\min(|i - j|, N - |i - j|)$ on an $N$-node ring. -/
def ringSteps (N : ℕ) (i j : Fin N) : ℕ :=
  min ((i.val : ℤ) - (j.val : ℤ)).natAbs (N - ((i.val : ℤ) - (j.val : ℤ)).natAbs)

theorem ringSteps_def (N : ℕ) (i j : Fin N) :
    ringSteps N i j =
      min ((i.val : ℤ) - (j.val : ℤ)).natAbs (N - ((i.val : ℤ) - (j.val : ℤ)).natAbs) := by rfl

@[simp] theorem ringSteps_self (N : ℕ) (i : Fin N) : ringSteps N i i = 0 := by
  simp only [ringSteps_def, sub_self, Int.natAbs_zero, Nat.sub_zero, Nat.zero_min]

theorem ringSteps_comm (N : ℕ) (i j : Fin N) : ringSteps N i j = ringSteps N j i := by
  have h : ((i.val : ℤ) - (j.val : ℤ)).natAbs = ((j.val : ℤ) - (i.val : ℤ)).natAbs := by
    rw [← Int.natAbs_neg, neg_sub]
  simp only [ringSteps_def, h]

theorem ringSteps_zero_eq_min (N : ℕ) [NeZero N] (j : Fin N) :
    ringSteps N 0 j = min j.val (N - j.val) := by
  rw [ringSteps_def, Fin.val_zero, Int.ofNat_zero, zero_sub, Int.natAbs_neg, Int.natAbs_natCast]

theorem ringSteps_sub_eq (N : ℕ) [NeZero N] (i j : Fin N) :
    ringSteps N i j = ringSteps N 0 (j - i) := by
  rw [ringSteps_zero_eq_min, ringSteps_def]
  have hsub := Fin.intCast_val_sub_eq_sub_add_ite j i
  by_cases hij : i ≤ j
  · simp only [hij, ↓reduceIte] at hsub
    have hij_val : i.val ≤ j.val := hij
    rw [show ((i.val : ℤ) - (j.val : ℤ)).natAbs = j.val - i.val by omega,
      show (j - i).val = j.val - i.val by omega]
  · simp only [hij, ↓reduceIte] at hsub
    have hlt : j.val < i.val := lt_of_not_ge hij
    rw [show ((i.val : ℤ) - (j.val : ℤ)).natAbs = i.val - j.val by omega,
      show (j - i).val = N - (i.val - j.val) by omega, Nat.sub_sub_self (by omega), min_comm]

theorem ringSteps_neg_right (N : ℕ) [NeZero N] (j : Fin N) :
    ringSteps N 0 (-j) = ringSteps N 0 j := by
  have h0 := ringSteps_sub_eq N j 0; rw [zero_sub] at h0; rw [← h0, ringSteps_comm]

/-- Scaled ring distance $\mathrm{dist}(i, j) = \min(|i - j|, N - |i - j|)\,d$. -/
def ringDist (N : ℕ) (d : ℝ) (i j : Fin N) : ℝ := (ringSteps N i j : ℝ) * d

theorem ringDist_def (N : ℕ) (d : ℝ) (i j : Fin N) :
    ringDist N d i j = (ringSteps N i j : ℝ) * d := by rfl

@[simp] theorem ringDist_self (N : ℕ) (d : ℝ) (i : Fin N) : ringDist N d i i = 0 := by
  simp only [ringDist_def, ringSteps_self, Nat.cast_zero, zero_mul]

/-- Symmetry of the ring distance: $\mathrm{dist}(i, j) = \mathrm{dist}(j, i)$. -/
theorem ringDist_comm (N : ℕ) (d : ℝ) (i j : Fin N) :
    ringDist N d i j = ringDist N d j i := by simp only [ringDist_def, ringSteps_comm]

/-- Nonnegativity of the ring distance when $d \ge 0$. -/
theorem ringDist_nonneg (N : ℕ) {d : ℝ} (hd : 0 ≤ d) (i j : Fin N) :
    0 ≤ ringDist N d i j := mul_nonneg (Nat.cast_nonneg _) hd

/-- Distance from node $0$: $\mathrm{dist}(0, j) = \min(j, N - j)\,d$. -/
theorem ringDist_zero_eq_min (N : ℕ) [NeZero N] (d : ℝ) (j : Fin N) :
    ringDist N d 0 j = (min j.val (N - j.val) : ℝ) * d := by
  rw [ringDist_def, ringSteps_zero_eq_min, Nat.cast_min, Nat.cast_sub j.isLt.le]

/-- Cyclic shift invariance: $\mathrm{dist}(i, j) = \mathrm{dist}(0, j - i)$. -/
theorem ringDist_sub_eq (N : ℕ) [NeZero N] (d : ℝ) (i j : Fin N) :
    ringDist N d i j = ringDist N d 0 (j - i) := by
  rw [ringDist_def, ringSteps_sub_eq, ringDist_def]

/-- Reflection invariance around node $0$: $\mathrm{dist}(0, -j) = \mathrm{dist}(0, j)$. -/
theorem ringDist_neg_right (N : ℕ) [NeZero N] (d : ℝ) (j : Fin N) :
    ringDist N d 0 (-j) = ringDist N d 0 j := by
  rw [ringDist_def, ringSteps_neg_right, ringDist_def]

/-- First-row generator $W_j = w(\mathrm{dist}(0, j))$ of the ring coupling matrix. -/
def ringWeightGen (N : ℕ) (d : ℝ) (w : ℝ → ℝ) (j : Fin N) : ℝ := w (ringDist N d ⟨0, j.pos⟩ j)

theorem ringWeightGen_def (N : ℕ) [NeZero N] (d : ℝ) (w : ℝ → ℝ) (j : Fin N) :
    ringWeightGen N d w j = w (ringDist N d 0 j) :=
  congr_arg (fun x ↦ w (ringDist N d x j)) (Fin.ext (Fin.val_zero N).symm)

@[simp] theorem ringWeightGen_zero (N : ℕ) [NeZero N] (d : ℝ) (w : ℝ → ℝ) :
    ringWeightGen N d w 0 = w 0 := by rw [ringWeightGen_def, ringDist_self]

theorem ringWeightGen_neg (N : ℕ) [NeZero N] (d : ℝ) (w : ℝ → ℝ) (j : Fin N) :
    ringWeightGen N d w (-j) = ringWeightGen N d w j := by
  rw [ringWeightGen_def, ringWeightGen_def, ringDist_neg_right]

/-- Distance-dependent ring coupling matrix $W_{ij} = w(\mathrm{dist}(i, j))$. -/
def ringWeightMatrix (N : ℕ) (d : ℝ) (w : ℝ → ℝ) (i j : Fin N) : ℝ := w (ringDist N d i j)

theorem ringWeightMatrix_def (N : ℕ) (d : ℝ) (w : ℝ → ℝ) (i j : Fin N) :
    ringWeightMatrix N d w i j = w (ringDist N d i j) := by rfl

theorem ringWeightMatrix_eq_gen (N : ℕ) [NeZero N] (d : ℝ) (w : ℝ → ℝ) (i j : Fin N) :
    ringWeightMatrix N d w i j = ringWeightGen N d w (j - i) := by
  rw [ringWeightMatrix_def, ringWeightGen_def, ringDist_sub_eq]

/-- `Matrix.of (Papers.arxiv_2609_08619.ringWeightMatrix N d w)` equals the circulant matrix
generated
by `Papers.arxiv_2609_08619.ringWeightGen N d w`. -/
theorem of_ringWeightMatrix_eq_circulant (N : ℕ) [NeZero N] (d : ℝ) (w : ℝ → ℝ) :
    Matrix.of (ringWeightMatrix N d w) = Matrix.circulant (ringWeightGen N d w) := by
  ext i j; rw [Matrix.of_apply, Matrix.circulant_apply, ringWeightMatrix_eq_gen, ← neg_sub i j,
    ringWeightGen_neg]

/-- `Matrix.of (Papers.arxiv_2609_08619.ringWeightMatrix N d w)` is symmetric. -/
theorem isSymm_of_ringWeightMatrix (N : ℕ) (d : ℝ) (w : ℝ → ℝ) :
    (Matrix.of (ringWeightMatrix N d w)).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply, ringWeightMatrix_def, ringDist_comm]

/-- First-row generator of the ring delay matrix: $\tau_0$ at $j = 0$, and
$\mathrm{dist}(0, j) / v$ for $j \neq 0$. -/
noncomputable def ringDelayGen (N : ℕ) (d v τ₀ : ℝ) (j : Fin N) : ℝ :=
  if j.val = 0 then τ₀ else ringDist N d ⟨0, j.pos⟩ j / v

theorem ringDelayGen_def (N : ℕ) [NeZero N] (d v τ₀ : ℝ) (j : Fin N) :
    ringDelayGen N d v τ₀ j = if j.val = 0 then τ₀ else ringDist N d 0 j / v := by
  have h0 : (⟨0, j.pos⟩ : Fin N) = 0 := Fin.ext (Fin.val_zero N).symm
  change (if j.val = 0 then τ₀ else ringDist N d ⟨0, j.pos⟩ j / v) = _; rw [h0]

@[simp] theorem ringDelayGen_zero (N : ℕ) [NeZero N] (d v τ₀ : ℝ) :
    ringDelayGen N d v τ₀ 0 = τ₀ := by simp only [ringDelayGen_def, Fin.val_zero, ↓reduceIte]

theorem ringDelayGen_of_ne_zero (N : ℕ) [NeZero N] {d v τ₀ : ℝ} {j : Fin N} (hj : j.val ≠ 0) :
    ringDelayGen N d v τ₀ j = ringDist N d 0 j / v := by
  simp only [ringDelayGen_def, hj, ↓reduceIte]

theorem ringDelayGen_neg (N : ℕ) [NeZero N] (d v τ₀ : ℝ) (j : Fin N) :
    ringDelayGen N d v τ₀ (-j) = ringDelayGen N d v τ₀ j := by
  by_cases hj : j = 0
  · subst hj; simp only [neg_zero]
  · rw [ringDelayGen_of_ne_zero N (Fin.val_ne_of_ne (neg_ne_zero.mpr hj)),
      ringDelayGen_of_ne_zero N (Fin.val_ne_of_ne hj), ringDist_neg_right]

/-- Ring delay matrix $\tau_{ij}$: $\tau_0$ on $i = j$ and $\mathrm{dist}(i, j) / v$ off
the diagonal. -/
noncomputable def ringDelayMatrix (N : ℕ) (d v τ₀ : ℝ) (i j : Fin N) : ℝ :=
  if i = j then τ₀ else ringDist N d i j / v

theorem ringDelayMatrix_def (N : ℕ) (d v τ₀ : ℝ) (i j : Fin N) :
    ringDelayMatrix N d v τ₀ i j = if i = j then τ₀ else ringDist N d i j / v := by rfl

/-- Cyclic shift invariance of the ring delay matrix: $\tau_{ij} = \tau_{j - i}$. -/
theorem ringDelayMatrix_eq_gen (N : ℕ) [NeZero N] (d v τ₀ : ℝ) (i j : Fin N) :
    ringDelayMatrix N d v τ₀ i j = ringDelayGen N d v τ₀ (j - i) := by
  have hiff : i = j ↔ (j - i).val = 0 := by rw [Fin.val_eq_zero_iff, sub_eq_zero, eq_comm]
  by_cases hij : i = j
  · subst hij; rw [ringDelayMatrix_def, ringDelayGen_def]; simp
  · have hj : (j - i).val ≠ 0 := fun h ↦ hij (hiff.mpr h)
    rw [ringDelayMatrix_def, ringDelayGen_of_ne_zero N hj,
      ite_eq_right_iff.mpr fun h ↦ (hij h).elim, ringDist_sub_eq]

/-- Circulant representation of the ring delay matrix in terms of $k \mapsto \tau_{-k}$. -/
theorem of_ringDelayMatrix_eq_circulant_neg (N : ℕ) [NeZero N] (d v τ₀ : ℝ) :
    Matrix.of (ringDelayMatrix N d v τ₀) =
      Matrix.circulant (fun k ↦ ringDelayGen N d v τ₀ (-k)) := by
  ext i j; rw [Matrix.of_apply, Matrix.circulant_apply, ringDelayMatrix_eq_gen, neg_sub]

/-- Circulant representation of the ring delay matrix via
`Papers.arxiv_2609_08619.ringDelayGen`. -/
theorem of_ringDelayMatrix_eq_circulant (N : ℕ) [NeZero N] (d v τ₀ : ℝ) :
    Matrix.of (ringDelayMatrix N d v τ₀) = Matrix.circulant (ringDelayGen N d v τ₀) := by
  rw [of_ringDelayMatrix_eq_circulant_neg]; congr 1; funext k; exact ringDelayGen_neg N d v τ₀ k

/-- `Matrix.of (Papers.arxiv_2609_08619.ringDelayMatrix N d v τ₀)` is symmetric. -/
theorem isSymm_of_ringDelayMatrix (N : ℕ) (d v τ₀ : ℝ) :
    (Matrix.of (ringDelayMatrix N d v τ₀)).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply, ringDelayMatrix_def, eq_comm,
    ringDist_comm]

/-- For $d \ge 0$, $v > 0$, and $\tau_0 \ge 0$, every ring delay $\tau_{ij}$ is nonnegative. -/
theorem ringDelayMatrix_nonneg (N : ℕ) {d v τ₀ : ℝ} (hd : 0 ≤ d) (hv : 0 < v) (hτ₀ : 0 ≤ τ₀)
    (i j : Fin N) : 0 ≤ ringDelayMatrix N d v τ₀ i j := by
  rw [ringDelayMatrix_def]; split_ifs
  · exact hτ₀
  · exact div_nonneg (ringDist_nonneg N hd i j) hv.le

end RingConnectome

/-! ### Synchronous, splay, and q-twisted phase-locked states -/

section RingTwistedStates

/-- Uniformly $q$-twisted phase profile $\phi_i^{(q)} = 2\pi q i / N$ on an $N$-node ring. -/
noncomputable def twistedPhase (N : ℕ) (q : ℤ) (i : Fin N) : ℝ :=
  2 * Real.pi * (q : ℝ) * (i.val : ℝ) / (N : ℝ)

theorem twistedPhase_def (N : ℕ) (q : ℤ) (i : Fin N) :
    twistedPhase N q i = 2 * Real.pi * (q : ℝ) * (i.val : ℝ) / (N : ℝ) := by rfl

@[simp] theorem twistedPhase_zero_twist (N : ℕ) : twistedPhase N 0 = fun _ ↦ 0 := by
  funext i; simp only [twistedPhase_def, Int.cast_zero, mul_zero, zero_mul, zero_div]

@[simp] theorem twistedPhase_zero_node (N : ℕ) [NeZero N] (q : ℤ) : twistedPhase N q 0 = 0 := by
  simp only [twistedPhase_def, Fin.val_zero, Nat.cast_zero, mul_zero, zero_div]

/-- Splay phase profile $\phi_i = 2\pi i / N$ ($q = 1$) on an $N$-node ring. -/
noncomputable def splayPhase (N : ℕ) (i : Fin N) : ℝ := twistedPhase N 1 i

theorem splayPhase_def (N : ℕ) (i : Fin N) : splayPhase N i = twistedPhase N 1 i := by rfl

theorem splayPhase_eq_two_pi_div (N : ℕ) (i : Fin N) :
    splayPhase N i = 2 * Real.pi * (i.val : ℝ) / (N : ℝ) := by
  rw [splayPhase_def, twistedPhase_def, Int.cast_one, mul_one]

/-- Emergent-frequency relation for a $q$-twisted phase-locked state on the ring with conduction
speed $v > 0$:
$0 < v \land \Omega = \omega + \sigma \sum_{j=0}^{N-1} W_j H(\phi_j^{(q)} - \Omega \tau_j)$. -/
def IsRingTwistedFreq (N : ℕ) (ω σ d v τ₀ : ℝ) (w H : ℝ → ℝ) (q : ℤ) (Ω : ℝ) : Prop :=
  0 < v ∧
    Ω = ω + σ * ∑ j : Fin N,
      ringWeightGen N d w j * H (twistedPhase N q j - Ω * ringDelayGen N d v τ₀ j)

theorem isRingTwistedFreq_def (N : ℕ) (ω σ d v τ₀ : ℝ) (w H : ℝ → ℝ) (q : ℤ) (Ω : ℝ) :
    IsRingTwistedFreq N ω σ d v τ₀ w H q Ω =
      (0 < v ∧
        Ω = ω + σ * ∑ j : Fin N,
          ringWeightGen N d w j * H (twistedPhase N q j - Ω * ringDelayGen N d v τ₀ j)) := by rfl

@[simp] theorem isRingTwistedFreq_iff (N : ℕ) (ω σ d v τ₀ : ℝ) (w H : ℝ → ℝ) (q : ℤ) (Ω : ℝ) :
    IsRingTwistedFreq N ω σ d v τ₀ w H q Ω ↔
      0 < v ∧
        Ω = ω + σ * ∑ j : Fin N,
          ringWeightGen N d w j * H (twistedPhase N q j - Ω * ringDelayGen N d v τ₀ j) := Iff.rfl

/-- At $q = 0$, `Papers.arxiv_2609_08619.IsRingTwistedFreq` reduces to $0 < v$ together with the
synchronous emergent-frequency equation
$\Omega = \omega + \sigma \sum_{j=0}^{N-1} W_j H(-\Omega \tau_j)$. -/
theorem isRingTwistedFreq_zero_iff (N : ℕ) (ω σ d v τ₀ : ℝ) (w H : ℝ → ℝ) (Ω : ℝ) :
    IsRingTwistedFreq N ω σ d v τ₀ w H 0 Ω ↔
      0 < v ∧
        Ω = ω + σ * ∑ j : Fin N, ringWeightGen N d w j * H (-Ω * ringDelayGen N d v τ₀ j) := by
  simp only [isRingTwistedFreq_iff, twistedPhase_zero_twist, zero_sub, neg_mul]

/-- At $q = 1$, `Papers.arxiv_2609_08619.IsRingTwistedFreq` reduces to $0 < v$ together with the
splay-state emergent-frequency equation
$\Omega = \omega + \sigma \sum_{j=0}^{N-1} W_j H(2\pi j / N - \Omega \tau_j)$. -/
theorem isRingTwistedFreq_one_iff (N : ℕ) (ω σ d v τ₀ : ℝ) (w H : ℝ → ℝ) (Ω : ℝ) :
    IsRingTwistedFreq N ω σ d v τ₀ w H 1 Ω ↔
      0 < v ∧
        Ω = ω + σ * ∑ j : Fin N,
          ringWeightGen N d w j * H (splayPhase N j - Ω * ringDelayGen N d v τ₀ j) := by
  simp only [isRingTwistedFreq_iff, splayPhase_def]

private lemma twistedPhase_sub_eq_add_int_mul (N : ℕ) [NeZero N] (q : ℤ) (i j : Fin N) :
    ∃ k : ℤ, twistedPhase N q j - twistedPhase N q i =
      twistedPhase N q (j - i) + (k : ℝ) * (2 * Real.pi) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsub := Fin.intCast_val_sub_eq_sub_add_ite j i
  by_cases hij : i ≤ j
  · simp only [hij, ↓reduceIte] at hsub; refine ⟨0, ?_⟩
    have hval : ((j - i).val : ℝ) = (j.val : ℝ) - (i.val : ℝ) := by
      rw [← Int.cast_natCast (j - i).val, hsub]; push_cast; ring
    simp only [twistedPhase_def, hval, Int.cast_zero, zero_mul, add_zero]; ring
  · simp only [hij, ↓reduceIte] at hsub; refine ⟨-q, ?_⟩
    have hval : ((j - i).val : ℝ) = (j.val : ℝ) - (i.val : ℝ) + (N : ℝ) := by
      rw [← Int.cast_natCast (j - i).val, hsub]; push_cast; ring
    simp only [twistedPhase_def, hval, Int.cast_neg]; field_simp [hN]; ring

private lemma phaseLagMatrix_ring_twistedPhase (N : ℕ) [NeZero N] (d v τ₀ Ω : ℝ) (q : ℤ)
    (i j : Fin N) :
    ∃ k : ℤ, phaseLagMatrix (ringDelayMatrix N d v τ₀) Ω (twistedPhase N q) i j =
      (twistedPhase N q (j - i) - Ω * ringDelayGen N d v τ₀ (j - i)) +
        (k : ℝ) * (2 * Real.pi) := by
  obtain ⟨k, hk⟩ := twistedPhase_sub_eq_add_int_mul N q i j
  exact ⟨k, by rw [phaseLagMatrix_apply, hk, ringDelayMatrix_eq_gen]; ring⟩

private lemma periodic_deriv_of_periodic {H : ℝ → ℝ} {T : ℝ} (hH : Function.Periodic H T) :
    Function.Periodic (deriv H) T := fun x ↦ by rw [← deriv_comp_add_const, hH.funext]

/-- Exact DDE phase-locking reduction on the ring: for $2\pi$-periodic $H$, $v > 0$, and
$N \neq 0$, `Papers.arxiv_2609_08619.twistedPhase N q` satisfies
`Papers.arxiv_2609_08619.IsPhaseLockedState` iff
`Papers.arxiv_2609_08619.IsRingTwistedFreq` holds. -/
theorem isPhaseLockedState_twistedPhase_iff {N : ℕ} [NeZero N] {ω σ d v τ₀ Ω : ℝ} {w H : ℝ → ℝ}
    {q : ℤ} (hv : 0 < v) (hH : Function.Periodic H (2 * Real.pi)) :
    IsPhaseLockedState ω σ (ringWeightMatrix N d w) (ringDelayMatrix N d v τ₀)
        H Ω (twistedPhase N q) ↔ IsRingTwistedFreq N ω σ d v τ₀ w H q Ω := by
  have hrow (i : Fin N) :
      (∑ j : Fin N, ringWeightMatrix N d w i j *
          H (twistedPhase N q j - twistedPhase N q i - Ω * ringDelayMatrix N d v τ₀ i j)) =
        ∑ k : Fin N, ringWeightGen N d w k *
          H (twistedPhase N q k - Ω * ringDelayGen N d v τ₀ k) := by
    refine Fintype.sum_equiv (Equiv.subRight i) _ _ fun j ↦ ?_
    obtain ⟨m, hm⟩ := phaseLagMatrix_ring_twistedPhase N d v τ₀ Ω q i j
    rw [phaseLagMatrix_apply] at hm
    rw [ringWeightMatrix_eq_gen, Equiv.subRight_apply, hm, hH.int_mul m]
  rw [isPhaseLockedState_iff, isRingTwistedFreq_iff]
  exact ⟨fun h ↦ ⟨hv, by have h0 := h 0; rwa [hrow 0] at h0⟩, fun ⟨_, h⟩ i ↦ by rwa [hrow i]⟩

/-- For $v > 0$ and $2\pi$-periodic $H$, a $q$-twisted trajectory
$\theta_i(t) = \Omega t + \phi_i^{(q)}$ solves the phase-reduced ring network DDE iff
`Papers.arxiv_2609_08619.IsRingTwistedFreq` holds. -/
theorem isPhaseNetworkDDESolution_twistedPhase_iff {N : ℕ} [NeZero N] {ω σ d v τ₀ Ω : ℝ}
    {w H : ℝ → ℝ} {q : ℤ} (hv : 0 < v) (hH : Function.Periodic H (2 * Real.pi)) :
    IsPhaseNetworkDDESolution ω σ (ringWeightMatrix N d w) (ringDelayMatrix N d v τ₀)
        H (phaseLockedTrajectory Ω (twistedPhase N q)) ↔
      IsRingTwistedFreq N ω σ d v τ₀ w H q Ω :=
  (isPhaseNetworkDDESolution_phaseLockedTrajectory_iff ω σ Ω
      (ringWeightMatrix N d w) (ringDelayMatrix N d v τ₀) H (twistedPhase N q)).trans
    (isPhaseLockedState_twistedPhase_iff hv hH)

/-- Specialization of `Papers.arxiv_2609_08619.isPhaseNetworkDDESolution_twistedPhase_iff` to
the synchronous state ($q = 0$). -/
theorem isPhaseNetworkDDESolution_twistedPhase_zero_iff {N : ℕ} [NeZero N] {ω σ d v τ₀ Ω : ℝ}
    {w H : ℝ → ℝ} (hv : 0 < v) (hH : Function.Periodic H (2 * Real.pi)) :
    IsPhaseNetworkDDESolution ω σ (ringWeightMatrix N d w) (ringDelayMatrix N d v τ₀)
        H (phaseLockedTrajectory Ω (twistedPhase N 0)) ↔
      0 < v ∧ Ω = ω + σ * ∑ j : Fin N, ringWeightGen N d w j * H (-Ω * ringDelayGen N d v τ₀ j) :=
  (isPhaseNetworkDDESolution_twistedPhase_iff hv hH).trans
    (isRingTwistedFreq_zero_iff N ω σ d v τ₀ w H Ω)

/-- Specialization of `Papers.arxiv_2609_08619.isPhaseNetworkDDESolution_twistedPhase_iff` to
the splay state ($q = 1$). -/
theorem isPhaseNetworkDDESolution_splayPhase_iff {N : ℕ} [NeZero N] {ω σ d v τ₀ Ω : ℝ}
    {w H : ℝ → ℝ} (hv : 0 < v) (hH : Function.Periodic H (2 * Real.pi)) :
    IsPhaseNetworkDDESolution ω σ (ringWeightMatrix N d w) (ringDelayMatrix N d v τ₀)
        H (phaseLockedTrajectory Ω (splayPhase N)) ↔
      0 < v ∧ Ω = ω + σ * ∑ j : Fin N,
        ringWeightGen N d w j * H (splayPhase N j - Ω * ringDelayGen N d v τ₀ j) := by
  have hsplay : splayPhase N = twistedPhase N 1 := funext fun _ ↦ rfl
  rw [hsplay]
  exact (isPhaseNetworkDDESolution_twistedPhase_iff hv hH).trans
    (isRingTwistedFreq_one_iff N ω σ d v τ₀ w H Ω)

/-- Conduction-speed reappearance theorem: for $2\pi$-periodic $H$, $v > 0$, $v' > 0$, and
$q, n \in \mathbb{Z}$, if $\Omega d / v' = \Omega d / v + 2\pi n$, then
`Papers.arxiv_2609_08619.IsRingTwistedFreq` holds at speed $v$ if and only if it holds at speed
$v'$. -/
theorem IsRingTwistedFreq.reappear_speed {N : ℕ} {ω σ d v v' τ₀ Ω : ℝ} {w H : ℝ → ℝ} {q n : ℤ}
    (hv : 0 < v) (hv' : 0 < v') (hH : Function.Periodic H (2 * Real.pi))
    (hshift : Ω * d / v' = Ω * d / v + 2 * Real.pi * (n : ℝ)) :
    IsRingTwistedFreq N ω σ d v τ₀ w H q Ω ↔ IsRingTwistedFreq N ω σ d v' τ₀ w H q Ω := by
  have hterm : ∀ j : Fin N, H (twistedPhase N q j - Ω * ringDelayGen N d v' τ₀ j) =
      H (twistedPhase N q j - Ω * ringDelayGen N d v τ₀ j) := by
    intro j; have : NeZero N := j.neZero
    by_cases hj : j.val = 0
    · simp only [ringDelayGen_def, hj, ↓reduceIte]
    · rw [ringDelayGen_of_ne_zero N hj, ringDelayGen_of_ne_zero N hj, ringDist_def]
      have harg : twistedPhase N q j - Ω * ((ringSteps N 0 j : ℝ) * d / v') =
          (twistedPhase N q j - Ω * ((ringSteps N 0 j : ℝ) * d / v)) -
            (((ringSteps N 0 j : ℤ) * n : ℤ) : ℝ) * (2 * Real.pi) := by
        rw [show Ω * ((ringSteps N 0 j : ℝ) * d / v') = (ringSteps N 0 j : ℝ) * (Ω * d / v')
          by ring, hshift]; push_cast; ring
      rw [harg, hH.sub_int_mul_eq ((ringSteps N 0 j : ℤ) * n)]
  have hsum : (∑ j : Fin N, ringWeightGen N d w j *
        H (twistedPhase N q j - Ω * ringDelayGen N d v τ₀ j)) =
      ∑ j : Fin N, ringWeightGen N d w j * H (twistedPhase N q j - Ω * ringDelayGen N d v' τ₀ j) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hterm j]
  rw [isRingTwistedFreq_iff, isRingTwistedFreq_iff, hsum]
  exact ⟨fun ⟨_, h⟩ ↦ ⟨hv', h⟩, fun ⟨_, h⟩ ↦ ⟨hv, h⟩⟩

/-- Explicit inverse-speed reappearance: for $2\pi$-periodic $H$, nonzero $\Omega, d$, and
strictly positive shifted inverse speed $v^{-1} + 2\pi n / (\Omega d) > 0$, a $q$-twisted ring
solution at speed $v$ reappears at positive speed $v' = (v^{-1} + 2\pi n / (\Omega d))^{-1} > 0$. -/
theorem IsRingTwistedFreq.shift_inv_speed {N : ℕ} {ω σ d v τ₀ Ω : ℝ} {w H : ℝ → ℝ} {q n : ℤ}
    (hH : Function.Periodic H (2 * Real.pi)) (hΩ : Ω ≠ 0) (hd : d ≠ 0)
    (hinv : 0 < v⁻¹ + 2 * Real.pi * (n : ℝ) / (Ω * d))
    (h : IsRingTwistedFreq N ω σ d v τ₀ w H q Ω) :
    IsRingTwistedFreq N ω σ d (v⁻¹ + 2 * Real.pi * (n : ℝ) / (Ω * d))⁻¹ τ₀ w H q Ω := by
  have hv : 0 < v := h.1
  refine (IsRingTwistedFreq.reappear_speed (n := n) hv (inv_pos.mpr hinv) hH ?_).mp h
  rw [div_inv_eq_mul]
  field_simp [hv.ne', hΩ, hd]

end RingTwistedStates

/-! ### Circulant Fourier eigenstructure and characteristic determinant factorization -/

section RingFourierSpectrum

private lemma exp_two_pi_I_mul_div_eq_one_iff {N : ℕ} (hN : (N : ℂ) ≠ 0) (m : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ)) = 1 ↔ (N : ℤ) ∣ m := by
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hmul : 2 * Real.pi * Complex.I * (m : ℂ) =
        2 * Real.pi * Complex.I * ((k : ℂ) * (N : ℂ)) :=
      calc 2 * Real.pi * Complex.I * (m : ℂ)
          = (2 * Real.pi * Complex.I * (m : ℂ) / (N : ℂ)) * (N : ℂ) := by field_simp [hN]
        _ = 2 * Real.pi * Complex.I * ((k : ℂ) * (N : ℂ)) := by rw [hk]; ring
    refine ⟨k, ?_⟩
    have hint : m = k * (N : ℤ) := by exact_mod_cast mul_left_cancel₀ h2piI hmul
    rw [hint, mul_comm]
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [show (m : ℂ) = (N : ℂ) * (k : ℂ) by exact_mod_cast hk]; field_simp [hN]⟩

/-- First-row generator of the complex delay-Jacobian along a $q$-twisted state:
$\mathcal{J}_j(z) = \sigma W_j H'(\phi_j^{(q)} - \Omega \tau_j) \mathrm{e}^{-z \tau_j}$. -/
noncomputable def ringJacobianGen (N : ℕ) (σ d v τ₀ : ℝ) (w H : ℝ → ℝ) (q : ℤ)
    (Ω : ℝ) (z : ℂ) (j : Fin N) : ℂ :=
  ((σ * ringWeightGen N d w j *
    deriv H (twistedPhase N q j - Ω * ringDelayGen N d v τ₀ j) : ℝ) : ℂ) *
    Complex.exp (-z * (ringDelayGen N d v τ₀ j : ℂ))

theorem ringJacobianGen_def (N : ℕ) (σ d v τ₀ : ℝ) (w H : ℝ → ℝ) (q : ℤ) (Ω : ℝ) (z : ℂ)
    (j : Fin N) : ringJacobianGen N σ d v τ₀ w H q Ω z j = ((σ * ringWeightGen N d w j *
      deriv H (twistedPhase N q j - Ω * ringDelayGen N d v τ₀ j) : ℝ) : ℂ) *
      Complex.exp (-z * (ringDelayGen N d v τ₀ j : ℂ)) := by rfl

/-- Constant zero-eigenvalue row sum $k = \sum_{j=0}^{N-1} \sigma W_j H'(\phi_j^{(q)} -
\Omega \tau_j)$ along a $q$-twisted state. -/
noncomputable def ringRowSum (N : ℕ) (σ d v τ₀ : ℝ) (w H : ℝ → ℝ) (q : ℤ) (Ω : ℝ) : ℝ :=
  ∑ j : Fin N, σ * ringWeightGen N d w j *
    deriv H (twistedPhase N q j - Ω * ringDelayGen N d v τ₀ j)

theorem ringRowSum_def (N : ℕ) (σ d v τ₀ : ℝ) (w H : ℝ → ℝ) (q : ℤ) (Ω : ℝ) :
    ringRowSum N σ d v τ₀ w H q Ω = ∑ j : Fin N, σ * ringWeightGen N d w j *
      deriv H (twistedPhase N q j - Ω * ringDelayGen N d v τ₀ j) := by rfl

/-- Fourier-mode eigenvalue of the complex delay-Jacobian along a $q$-twisted state:
$\gamma_\mu(z) = \sum_{j=0}^{N-1} \mathcal{J}_j(z) \exp(2\pi \mathrm{i} \mu j / N)$. -/
noncomputable def ringModeEigenvalue (N : ℕ) (σ d v τ₀ : ℝ) (w H : ℝ → ℝ) (q : ℤ)
    (Ω : ℝ) (μ : Fin N) (z : ℂ) : ℂ :=
  ∑ j : Fin N, ringJacobianGen N σ d v τ₀ w H q Ω z j *
    Complex.exp (2 * Real.pi * Complex.I * (μ.val : ℂ) * (j.val : ℂ) / (N : ℂ))

theorem ringModeEigenvalue_def (N : ℕ) (σ d v τ₀ : ℝ) (w H : ℝ → ℝ) (q : ℤ) (Ω : ℝ) (μ : Fin N)
    (z : ℂ) : ringModeEigenvalue N σ d v τ₀ w H q Ω μ z = ∑ j : Fin N,
      ringJacobianGen N σ d v τ₀ w H q Ω z j *
        Complex.exp (2 * Real.pi * Complex.I * (μ.val : ℂ) * (j.val : ℂ) / (N : ℂ)) := by rfl

private lemma exp_prim_pow_pow (N : ℕ) (μ j : Fin N) :
    (Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) ^ (μ : ℕ)) ^ (j : ℕ) =
      Complex.exp (2 * Real.pi * Complex.I * (μ.val : ℂ) * (j.val : ℂ) / (N : ℂ)) := by
  rw [← pow_mul, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

/-- `Papers.arxiv_2609_08619.ringModeEigenvalue` equals the circulant representer polynomial
`Matrix.circulantPoly (ringJacobianGen ...)` evaluated at $\exp(2\pi \mathrm{i} / N)^\mu$. -/
theorem ringModeEigenvalue_eq_eval_circulantPoly (N : ℕ) (σ d v τ₀ : ℝ) (w H : ℝ → ℝ)
    (q : ℤ) (Ω : ℝ) (μ : Fin N) (z : ℂ) :
    ringModeEigenvalue N σ d v τ₀ w H q Ω μ z =
      (Matrix.circulantPoly (ringJacobianGen N σ d v τ₀ w H q Ω z)).eval
        (Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) ^ (μ : ℕ)) := by
  rw [ringModeEigenvalue_def, Matrix.eval_circulantPoly]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [exp_prim_pow_pow]

/-- Along a $q$-twisted state with $2\pi$-periodic $H$,
`Papers.arxiv_2609_08619.delayJacobian` is the row-circulant matrix generated by
`Papers.arxiv_2609_08619.ringJacobianGen`. -/
theorem delayJacobian_twistedPhase_eq_rowCirculant {N : ℕ} [NeZero N] {σ d v τ₀ Ω : ℝ}
    {w H : ℝ → ℝ} {q : ℤ} (hH : Function.Periodic H (2 * Real.pi)) (z : ℂ) :
    delayJacobian σ (ringWeightMatrix N d w) (ringDelayMatrix N d v τ₀) H Ω
        (twistedPhase N q) z =
      Matrix.rowCirculant (ringJacobianGen N σ d v τ₀ w H q Ω z) := by
  ext i j
  obtain ⟨k, hk⟩ := phaseLagMatrix_ring_twistedPhase N d v τ₀ Ω q i j
  rw [Matrix.rowCirculant_apply, delayJacobian_apply, hk, (periodic_deriv_of_periodic hH).int_mul k,
    ringWeightMatrix_eq_gen, ringDelayMatrix_eq_gen, ringJacobianGen_def]

/-- Entrywise circulant formula for `Papers.arxiv_2609_08619.delayJacobian` along a $q$-twisted
state in the oriented cyclic offset $j - i$. -/
theorem delayJacobian_twistedPhase_apply {N : ℕ} [NeZero N] {σ d v τ₀ Ω : ℝ} {w H : ℝ → ℝ}
    {q : ℤ} (hH : Function.Periodic H (2 * Real.pi)) (z : ℂ) (i j : Fin N) :
    delayJacobian σ (ringWeightMatrix N d w) (ringDelayMatrix N d v τ₀) H Ω
        (twistedPhase N q) z i j = ringJacobianGen N σ d v τ₀ w H q Ω z (j - i) := by
  rw [delayJacobian_twistedPhase_eq_rowCirculant hH z, Matrix.rowCirculant_apply]

/-- Along a $q$-twisted state with $2\pi$-periodic $H$, every row sum
`Papers.arxiv_2609_08619.rowSumZero` equals `Papers.arxiv_2609_08619.ringRowSum`. -/
theorem rowSumZero_twistedPhase_eq {N : ℕ} [NeZero N] {σ d v τ₀ Ω : ℝ} {w H : ℝ → ℝ}
    {q : ℤ} (hH : Function.Periodic H (2 * Real.pi)) (i : Fin N) :
    rowSumZero σ (ringWeightMatrix N d w) (ringDelayMatrix N d v τ₀) H Ω
        (twistedPhase N q) i = ringRowSum N σ d v τ₀ w H q Ω := by
  rw [rowSumZero_def, ringRowSum_def]
  refine Fintype.sum_equiv (Equiv.subRight i) _ _ fun j ↦ ?_
  obtain ⟨k, hk⟩ := phaseLagMatrix_ring_twistedPhase N d v τ₀ Ω q i j
  rw [Equiv.subRight_apply, hk, (periodic_deriv_of_periodic hH).int_mul k, ringWeightMatrix_eq_gen]

/-- Along a $q$-twisted state with $2\pi$-periodic $H$,
`Papers.arxiv_2609_08619.charMatrix` is a row-circulant matrix. -/
theorem charMatrix_twistedPhase_eq_rowCirculant {N : ℕ} [NeZero N] {σ d v τ₀ Ω : ℝ}
    {w H : ℝ → ℝ} {q : ℤ} (hH : Function.Periodic H (2 * Real.pi)) (z : ℂ) :
    charMatrix σ (ringWeightMatrix N d w) (ringDelayMatrix N d v τ₀) H Ω
        (twistedPhase N q) z =
      Matrix.rowCirculant (fun j : Fin N ↦
        (if j = 0 then z + (ringRowSum N σ d v τ₀ w H q Ω : ℂ) else 0) -
          ringJacobianGen N σ d v τ₀ w H q Ω z j) := by
  ext i j
  rw [charMatrix_apply, rowSumZero_twistedPhase_eq hH i,
    delayJacobian_twistedPhase_apply hH z i j, Matrix.rowCirculant_apply]
  by_cases h : i = j
  · subst h; simp only [sub_self, ↓reduceIte]
  · have hji : j - i ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    simp only [h, hji, ↓reduceIte]

private lemma conjTranspose_dftMatrix_col_eq (N : ℕ) (μ : Fin N) :
    (fun j : Fin N ↦ (Matrix.dftMatrix N)ᴴ j μ) =
      ((Real.sqrt N : ℂ)⁻¹) •
        fun j : Fin N ↦ (Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) ^ (μ : ℕ)) ^ (j : ℕ) := by
  ext j
  simp only [Matrix.conjTranspose_apply, Matrix.dftMatrix_apply, Pi.smul_apply, smul_eq_mul,
    RCLike.star_def, map_mul, map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj, exp_prim_pow_pow]
  congr 2
  simp [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]

/-- Eigenvector relation for `Papers.arxiv_2609_08619.delayJacobian` along the $\mu$-th column
$p_\mu$ of the orthonormal inverse-DFT matrix `(Matrix.dftMatrix N)ᴴ`:
$\mathcal{J}(z) p_\mu = \gamma_\mu(z) p_\mu$. -/
theorem delayJacobian_mulVec_conjTranspose_dftMatrix_col {N : ℕ} [NeZero N] {σ d v τ₀ Ω : ℝ}
    {w H : ℝ → ℝ} {q : ℤ} (hH : Function.Periodic H (2 * Real.pi)) (μ : Fin N) (z : ℂ) :
    (delayJacobian σ (ringWeightMatrix N d w) (ringDelayMatrix N d v τ₀) H Ω
        (twistedPhase N q) z).mulVec (fun j : Fin N ↦ (Matrix.dftMatrix N)ᴴ j μ) =
      ringModeEigenvalue N σ d v τ₀ w H q Ω μ z •
        (fun j : Fin N ↦ (Matrix.dftMatrix N)ᴴ j μ) := by
  have hprim := Complex.isPrimitiveRoot_exp N (NeZero.ne N)
  have hr : (Complex.exp (2 * Real.pi * Complex.I / (N : ℂ)) ^ (μ : ℕ)) ^ N = 1 := by
    rw [← pow_mul, mul_comm (μ : ℕ) N, pow_mul, hprim.pow_eq_one, one_pow]
  rw [delayJacobian_twistedPhase_eq_rowCirculant hH z, conjTranspose_dftMatrix_col_eq N μ,
    Matrix.mulVec_smul, Matrix.rowCirculant_mulVec_pow hr,
    ← ringModeEigenvalue_eq_eval_circulantPoly, smul_comm]

/-- Eigenvector relation for `Papers.arxiv_2609_08619.charMatrix` along the $\mu$-th column
$p_\mu$ of `(Matrix.dftMatrix N)ᴴ`:
$(z I_N + \mathcal{L}(z)) p_\mu = (z + k - \gamma_\mu(z)) p_\mu$. -/
theorem charMatrix_mulVec_conjTranspose_dftMatrix_col {N : ℕ} [NeZero N] {σ d v τ₀ Ω : ℝ}
    {w H : ℝ → ℝ} {q : ℤ} (hH : Function.Periodic H (2 * Real.pi)) (μ : Fin N) (z : ℂ) :
    (charMatrix σ (ringWeightMatrix N d w) (ringDelayMatrix N d v τ₀) H Ω
        (twistedPhase N q) z).mulVec (fun j : Fin N ↦ (Matrix.dftMatrix N)ᴴ j μ) =
      (z + (ringRowSum N σ d v τ₀ w H q Ω : ℂ) -
        ringModeEigenvalue N σ d v τ₀ w H q Ω μ z) •
        (fun j : Fin N ↦ (Matrix.dftMatrix N)ᴴ j μ) := by
  ext i
  have hJ : (delayJacobian σ (ringWeightMatrix N d w) (ringDelayMatrix N d v τ₀) H Ω
      (twistedPhase N q) z).mulVec (fun j : Fin N ↦ (Matrix.dftMatrix N)ᴴ j μ) i =
      (ringModeEigenvalue N σ d v τ₀ w H q Ω μ z •
        (fun j : Fin N ↦ (Matrix.dftMatrix N)ᴴ j μ)) i :=
    congrFun (delayJacobian_mulVec_conjTranspose_dftMatrix_col hH μ z) i
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hJ
  rw [charMatrix_mulVec_apply, rowSumZero_twistedPhase_eq hH i, hJ, Pi.smul_apply, smul_eq_mul]
  ring

/-- Exact factorization of the characteristic determinant along a $q$-twisted state via
`Matrix.det_rowCirculant_eq_prod_eval`:
$\mathcal{E}(z) = \prod_{\mu = 0}^{N - 1} \bigl(z + k - \gamma_\mu(z)\bigr)$. -/
theorem charDet_twistedPhase_eq_prod {N : ℕ} [NeZero N] {σ d v τ₀ Ω : ℝ} {w H : ℝ → ℝ}
    {q : ℤ} (hH : Function.Periodic H (2 * Real.pi)) (z : ℂ) :
    charDet σ (ringWeightMatrix N d w) (ringDelayMatrix N d v τ₀) H Ω (twistedPhase N q) z =
      ∏ μ : Fin N, (z + (ringRowSum N σ d v τ₀ w H q Ω : ℂ) -
        ringModeEigenvalue N σ d v τ₀ w H q Ω μ z) := by
  rw [charDet_def, charMatrix_twistedPhase_eq_rowCirculant hH z,
    Matrix.det_rowCirculant_eq_prod_eval (Complex.isPrimitiveRoot_exp N (NeZero.ne N))]
  refine Finset.prod_congr rfl fun μ _ ↦ ?_
  rw [Matrix.eval_circulantPoly]
  simp only [sub_mul, Finset.sum_sub_distrib]
  rw [← Matrix.eval_circulantPoly (ringJacobianGen N σ d v τ₀ w H q Ω z),
    ← ringModeEigenvalue_eq_eval_circulantPoly, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj; simp [hj]
  · exact fun h ↦ absurd (Finset.mem_univ 0) h

end RingFourierSpectrum

/-! ### Kuramoto-Daido order parameters -/

section KuramotoDaidoOrder

/-- $M$-th Kuramoto–Daido order parameter
$R_M(\theta) = \left|\frac{1}{N} \sum_{n=0}^{N-1} \mathrm{e}^{\mathrm{i} M \theta_n}\right|$. -/
noncomputable def kuramotoDaidoOrder {N : ℕ} (M : ℕ) (θ : Fin N → ℝ) : ℝ :=
  Dynamics.kuramotoOrderParam N (fun n ↦ (M : ℝ) * θ n)

theorem kuramotoDaidoOrder_def {N : ℕ} (M : ℕ) (θ : Fin N → ℝ) :
    kuramotoDaidoOrder M θ = Dynamics.kuramotoOrderParam N (fun n ↦ (M : ℝ) * θ n) := by rfl

/-- Every Kuramoto–Daido order parameter is nonnegative. -/
theorem kuramotoDaidoOrder_nonneg {N : ℕ} (M : ℕ) (θ : Fin N → ℝ) :
    0 ≤ kuramotoDaidoOrder M θ := Dynamics.kuramotoOrderParam_nonneg N _

/-- Every Kuramoto–Daido order parameter is bounded above by $1$. -/
theorem kuramotoDaidoOrder_le_one {N : ℕ} (M : ℕ) (θ : Fin N → ℝ) :
    kuramotoDaidoOrder M θ ≤ 1 := Dynamics.kuramotoOrderParam_le_one N _

/-- Kuramoto–Daido order parameters are invariant under uniform phase translations. -/
@[simp] theorem kuramotoDaidoOrder_add_const {N : ℕ} (M : ℕ) (θ : Fin N → ℝ) (c : ℝ) :
    kuramotoDaidoOrder M (fun n ↦ θ n + c) = kuramotoDaidoOrder M θ := by
  rw [kuramotoDaidoOrder_def, kuramotoDaidoOrder_def,
    show (fun n ↦ (M : ℝ) * (θ n + c)) = fun n ↦ (M : ℝ) * θ n + (M : ℝ) * c by funext n; ring,
    Dynamics.kuramotoOrderParam_add_const]

/-- Along any phase-locked trajectory $\theta_i(t) = \Omega t + \phi_i$, every Kuramoto–Daido
order parameter equals $R_M(\phi)$. -/
@[simp] theorem kuramotoDaidoOrder_phaseLockedTrajectory {N : ℕ} (M : ℕ) (Ω : ℝ) (ϕ : Fin N → ℝ)
    (t : ℝ) : kuramotoDaidoOrder M (phaseLockedTrajectory Ω ϕ t) = kuramotoDaidoOrder M ϕ := by
  rw [show phaseLockedTrajectory Ω ϕ t = fun n ↦ ϕ n + Ω * t by
    funext n; rw [phaseLockedTrajectory_apply, add_comm], kuramotoDaidoOrder_add_const]

/-- If $N \mid M q$, then the $M$-th Kuramoto–Daido order parameter of a $q$-twisted trajectory
equals $1$. -/
theorem kuramotoDaidoOrder_twistedPhase_eq_one {N : ℕ} [NeZero N] {M : ℕ} {q : ℤ}
    (hdvd : (N : ℤ) ∣ (M : ℤ) * q) (Ω t : ℝ) :
    kuramotoDaidoOrder M (phaseLockedTrajectory Ω (twistedPhase N q) t) = 1 := by
  rw [kuramotoDaidoOrder_phaseLockedTrajectory, kuramotoDaidoOrder_def,
    Dynamics.kuramotoOrderParam_def, Dynamics.kuramotoMeanField_def]
  obtain ⟨k, hk⟩ := hdvd
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hterm : ∀ n : Fin N, Complex.exp (Complex.I * (((M : ℝ) * twistedPhase N q n : ℝ) : ℂ)) =
      1 := by
    intro n
    have hkC : (M : ℂ) * (q : ℂ) = (N : ℂ) * (k : ℂ) := by exact_mod_cast hk
    have harg : Complex.I * (((M : ℝ) * twistedPhase N q n : ℝ) : ℂ) =
        ((k * (n.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [twistedPhase_def]; push_cast
      rw [show Complex.I * ((M : ℂ) * (2 * ↑Real.pi * (q : ℂ) * (n.val : ℂ) / (N : ℂ))) =
        2 * ↑Real.pi * Complex.I * (((M : ℂ) * (q : ℂ)) * (n.val : ℂ)) / (N : ℂ) by ring, hkC]
      field_simp [hN_ne]
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Complex.ofReal_natCast, inv_mul_cancel₀ hN_ne, norm_one]

/-- If $N \nmid M q$, then the $M$-th Kuramoto–Daido order parameter of a $q$-twisted trajectory
equals $0$. -/
theorem kuramotoDaidoOrder_twistedPhase_eq_zero {N : ℕ} [NeZero N] {M : ℕ} {q : ℤ}
    (hndvd : ¬ ((N : ℤ) ∣ (M : ℤ) * q)) (Ω t : ℝ) :
    kuramotoDaidoOrder M (phaseLockedTrajectory Ω (twistedPhase N q) t) = 0 := by
  rw [kuramotoDaidoOrder_phaseLockedTrajectory, kuramotoDaidoOrder_def,
    Dynamics.kuramotoOrderParam_def, Dynamics.kuramotoMeanField_def]
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((M : ℤ) * q : ℤ) : ℂ) / (N : ℂ))
  have hterm : ∀ n : Fin N, Complex.exp (Complex.I * (((M : ℝ) * twistedPhase N q n : ℝ) : ℂ)) =
      ζ ^ n.val := fun n ↦ by
    rw [twistedPhase_def]; simp only [ζ, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hζ_ne : ζ ≠ 1 := by rwa [ne_eq, exp_two_pi_I_mul_div_eq_one_iff hN_ne]
  have hζ_pow : ζ ^ N = 1 := by
    simp only [ζ, ← Complex.exp_nat_mul]
    rw [show (N : ℂ) * (2 * Real.pi * Complex.I * (((M : ℤ) * q : ℤ) : ℂ) / (N : ℂ)) =
        (((M : ℤ) * q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hN_ne],
      Complex.exp_int_mul_two_pi_mul_I]
  simp only [hterm]
  rw [Fin.sum_univ_eq_sum_range, geom_sum_eq hζ_ne, hζ_pow, sub_self, zero_div, mul_zero,
    norm_zero]

/-- Complete divisibility dichotomy for $R_M$ along a $q$-twisted phase-locked trajectory:
$R_M = 1$ if $N \mid M q$ and $R_M = 0$ if $N \nmid M q$. -/
theorem kuramotoDaidoOrder_twistedPhase (N : ℕ) [NeZero N] (M : ℕ) (q : ℤ) (Ω t : ℝ) :
    ((N : ℤ) ∣ (M : ℤ) * q →
      kuramotoDaidoOrder M (phaseLockedTrajectory Ω (twistedPhase N q) t) = 1) ∧
    (¬ ((N : ℤ) ∣ (M : ℤ) * q) →
      kuramotoDaidoOrder M (phaseLockedTrajectory Ω (twistedPhase N q) t) = 0) :=
  ⟨fun hdvd ↦ kuramotoDaidoOrder_twistedPhase_eq_one hdvd Ω t,
   fun hndvd ↦ kuramotoDaidoOrder_twistedPhase_eq_zero hndvd Ω t⟩

/-- Characteristic property of nontrivial twisted states: for every $1 \le q < N$, $R_1(t) = 0$.
-/
theorem kuramotoDaidoOrder_one_twistedPhase_eq_zero
    {N : ℕ} [NeZero N] {q : ℤ} (hq_pos : 1 ≤ q) (hq_lt : q < (N : ℤ)) (Ω t : ℝ) :
    kuramotoDaidoOrder 1 (phaseLockedTrajectory Ω (twistedPhase N q) t) = 0 := by
  refine kuramotoDaidoOrder_twistedPhase_eq_zero ?_ Ω t
  rw [Nat.cast_one, one_mul]; intro ⟨k, hk⟩
  have hN_pos : (0 : ℤ) < N := Int.natCast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  rcases le_or_gt k 0 with hk0 | hk1 <;> nlinarith

/-- If $M \ge 1$ and every oscillator phase lies in one of $M$ equally spaced clusters
$\theta_n = \theta_0 + 2\pi c_n / M$ ($c_n \in \mathbb{Z}$), then $R_M(\theta) = 1$. -/
theorem kuramotoDaidoOrder_eq_one_of_equally_spaced_clusters
    {N M : ℕ} [NeZero N] (hM : 1 ≤ M) {θ : Fin N → ℝ}
    (hcluster : ∀ n : Fin N, ∃ c : ℤ, θ n = θ 0 + 2 * Real.pi * (c : ℝ) / (M : ℝ)) :
    kuramotoDaidoOrder M θ = 1 := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [kuramotoDaidoOrder_def, Dynamics.kuramotoOrderParam_def, Dynamics.kuramotoMeanField_def]
  have hterm : ∀ n : Fin N, Complex.exp (Complex.I * (((M : ℝ) * θ n : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (((M : ℝ) * θ 0 : ℝ) : ℂ)) := by
    intro n; obtain ⟨c, hc⟩ := hcluster n
    rw [show (M : ℝ) * θ n = (M : ℝ) * θ 0 + (c : ℝ) * (2 * Real.pi)
      by rw [hc]; field_simp [hM_ne], Complex.ofReal_add, mul_add, Complex.exp_add,
      show Complex.I * (((c : ℝ) * (2 * Real.pi) : ℝ) : ℂ) = (c : ℂ) * (2 * Real.pi * Complex.I)
      by push_cast; ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Complex.ofReal_natCast, ← mul_assoc, inv_mul_cancel₀ hN_ne, one_mul,
    Complex.norm_exp_I_mul_ofReal]

/-- Concrete $N = 30$, $q = 3$ specialization: the $3$-twisted state forms $10$ clusters, giving
$R_1(t) = 0$ and $R_{10}(t) = 1$. -/
theorem kuramotoDaidoOrder_thirty_threeTwisted (Ω t : ℝ) :
    kuramotoDaidoOrder 1 (phaseLockedTrajectory Ω (twistedPhase 30 3) t) = 0 ∧
      kuramotoDaidoOrder 10 (phaseLockedTrajectory Ω (twistedPhase 30 3) t) = 1 :=
  ⟨kuramotoDaidoOrder_one_twistedPhase_eq_zero (N := 30) (by norm_num) (by norm_num) Ω t,
   kuramotoDaidoOrder_twistedPhase_eq_one (N := 30) (M := 10) (q := 3) ⟨1, by norm_num⟩ Ω t⟩

end KuramotoDaidoOrder

/-! ### Connectivity kernels, self-delay map bijectivity, and parametric plotting -/

section ParametricPlotting

/-- Exponential-decay connectivity kernel $w(x) = \exp(-|x|) / 2$. -/
noncomputable def expDecayWeight (x : ℝ) : ℝ := Real.exp (-|x|) / 2

theorem expDecayWeight_def (x : ℝ) : expDecayWeight x = Real.exp (-|x|) / 2 := by rfl

@[simp] theorem expDecayWeight_zero : expDecayWeight 0 = 1 / 2 := by
  simp only [expDecayWeight_def, abs_zero, neg_zero, Real.exp_zero]

theorem expDecayWeight_pos (x : ℝ) : 0 < expDecayWeight x := div_pos (Real.exp_pos _) two_pos

theorem expDecayWeight_even (x : ℝ) : expDecayWeight (-x) = expDecayWeight x := by
  simp only [expDecayWeight_def, abs_neg]

/-- Wizard-hat connectivity kernel $w(x) = (1 - |x| / 3) \exp(-|x| / 3)$. -/
noncomputable def wizardHatWeight (x : ℝ) : ℝ := (1 - |x| / 3) * Real.exp (-|x| / 3)

theorem wizardHatWeight_def (x : ℝ) :
    wizardHatWeight x = (1 - |x| / 3) * Real.exp (-|x| / 3) := by rfl

@[simp] theorem wizardHatWeight_zero : wizardHatWeight 0 = 1 := by
  simp only [wizardHatWeight_def, abs_zero, zero_div, sub_zero, neg_zero, Real.exp_zero, mul_one]

/-- Witness that `Papers.arxiv_2609_08619.wizardHatWeight` is excitatory at distance $x = 0$. -/
theorem wizardHatWeight_zero_pos : 0 < wizardHatWeight 0 := by rw [wizardHatWeight_zero]; norm_num

theorem wizardHatWeight_even (x : ℝ) : wizardHatWeight (-x) = wizardHatWeight x := by
  simp only [wizardHatWeight_def, abs_neg]

theorem wizardHatWeight_pos_iff (x : ℝ) : 0 < wizardHatWeight x ↔ |x| < 3 := by
  rw [wizardHatWeight_def, mul_pos_iff_of_pos_right (Real.exp_pos _)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

theorem wizardHatWeight_neg_iff (x : ℝ) : wizardHatWeight x < 0 ↔ 3 < |x| := by
  rw [wizardHatWeight_def, mul_neg_iff]
  have hexp : 0 < Real.exp (-|x| / 3) := Real.exp_pos _
  exact ⟨by rintro (⟨_, hneg⟩ | ⟨hneg, _⟩) <;> linarith, fun h ↦ Or.inr ⟨by linarith, hexp⟩⟩

/-- Witness that `Papers.arxiv_2609_08619.wizardHatWeight` turns inhibitory at distance $x = 6$.
-/
theorem wizardHatWeight_six_neg : wizardHatWeight 6 < 0 :=
  (wizardHatWeight_neg_iff 6).mpr (by norm_num)

/-- Self-delay map $F(x) = x - \sigma W_0 H(-x \tau_0)$ for parametric plotting. -/
def selfDelayMap (σ W₀ τ₀ : ℝ) (H : ℝ → ℝ) (x : ℝ) : ℝ := x - σ * W₀ * H (-x * τ₀)

theorem selfDelayMap_def (σ W₀ τ₀ : ℝ) (H : ℝ → ℝ) (x : ℝ) :
    selfDelayMap σ W₀ τ₀ H x = x - σ * W₀ * H (-x * τ₀) := by rfl

@[simp] theorem selfDelayMap_zero_delay (σ W₀ : ℝ) (H : ℝ → ℝ) (x : ℝ) :
    selfDelayMap σ W₀ 0 H x = x - σ * W₀ * H 0 := by simp only [selfDelayMap_def, mul_zero]

@[simp] theorem selfDelayMap_zero_coupling (W₀ τ₀ : ℝ) (H : ℝ → ℝ) (x : ℝ) :
    selfDelayMap 0 W₀ τ₀ H x = x := by simp only [selfDelayMap_def, zero_mul, sub_zero]

/-- Derivative of the self-delay map: $F'(x) = 1 + \sigma W_0 \tau_0 H'(-x \tau_0)$. -/
theorem hasDerivAt_selfDelayMap {σ W₀ τ₀ x : ℝ} {H : ℝ → ℝ}
    (hH : DifferentiableAt ℝ H (-x * τ₀)) :
    HasDerivAt (selfDelayMap σ W₀ τ₀ H) (1 + σ * W₀ * τ₀ * deriv H (-x * τ₀)) x := by
  rw [show selfDelayMap σ W₀ τ₀ H = fun r ↦ r - σ * W₀ * H ((-τ₀) * r) by
    funext r; rw [selfDelayMap_def]; ring_nf]
  have harg : HasDerivAt (fun r : ℝ ↦ (-τ₀) * r) (-τ₀) x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul (-τ₀)
  have hH' : HasDerivAt H (deriv H (-x * τ₀)) ((-τ₀) * x) := by
    simpa only [neg_mul, mul_comm τ₀ x] using hH.hasDerivAt
  refine ((hasDerivAt_id' x).sub ((hH'.comp x harg).const_mul (σ * W₀))).congr_deriv ?_; ring

private lemma selfDelayMap_deriv_lower_bound {σ W₀ τ₀ L : ℝ} {H : ℝ → ℝ}
    (hbound : ∀ θ : ℝ, |deriv H θ| ≤ L) (x : ℝ) :
    1 - |σ * W₀ * τ₀| * L ≤ 1 + σ * W₀ * τ₀ * deriv H (-x * τ₀) := by
  have hterm : |σ * W₀ * τ₀ * deriv H (-x * τ₀)| ≤ |σ * W₀ * τ₀| * L := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hbound (-x * τ₀)) (abs_nonneg _)
  linarith [(abs_le.mp hterm).1]

/-- Strict monotonicity of $F(x) = x - \sigma W_0 H(-x \tau_0)$ when $H$ is differentiable with
$|H'(\theta)| \le L$ and $|\sigma W_0 \tau_0| L < 1$. -/
theorem strictMono_selfDelayMap {σ W₀ τ₀ L : ℝ} {H : ℝ → ℝ}
    (hH : Differentiable ℝ H) (hbound : ∀ θ : ℝ, |deriv H θ| ≤ L)
    (hcontr : |σ * W₀ * τ₀| * L < 1) : StrictMono (selfDelayMap σ W₀ τ₀ H) :=
  strictMono_of_hasDerivAt_pos (fun x ↦ hasDerivAt_selfDelayMap (hH (-x * τ₀))) fun x ↦
    lt_of_lt_of_le (sub_pos.mpr hcontr) (selfDelayMap_deriv_lower_bound hbound x)

/-- Global bijectivity of $F(x) = x - \sigma W_0 H(-x \tau_0)$ when $H$ is differentiable with
$|H'(\theta)| \le L$ and $|\sigma W_0 \tau_0| L < 1$. -/
theorem bijective_selfDelayMap {σ W₀ τ₀ L : ℝ} {H : ℝ → ℝ}
    (hH : Differentiable ℝ H) (hbound : ∀ θ : ℝ, |deriv H θ| ≤ L)
    (hcontr : |σ * W₀ * τ₀| * L < 1) : Function.Bijective (selfDelayMap σ W₀ τ₀ H) := by
  refine ⟨(strictMono_selfDelayMap hH hbound hcontr).injective, fun y ↦ ?_⟩
  let ε : ℝ := (1 - |σ * W₀ * τ₀| * L) / 2
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  let g : ℝ → ℝ := fun x ↦ selfDelayMap σ W₀ τ₀ H x - ε * x
  have hg_mono : StrictMono g := by
    refine strictMono_of_hasDerivAt_pos (fun x ↦ (hasDerivAt_selfDelayMap (hH (-x * τ₀))).sub
      (by simpa only [mul_one] using (hasDerivAt_id' x).const_mul ε)) fun x ↦ ?_
    have hlow := selfDelayMap_deriv_lower_bound (σ := σ) (W₀ := W₀) (τ₀ := τ₀) hbound x
    dsimp only [ε] at hε_pos ⊢; linarith
  let M : ℝ := |y - selfDelayMap σ W₀ τ₀ H 0| / ε
  have hM_nonneg : 0 ≤ M := div_nonneg (abs_nonneg _) hε_pos.le
  have hεM : ε * M = |y - selfDelayMap σ W₀ τ₀ H 0| := mul_div_cancel₀ _ hε_pos.ne'
  have hFa : selfDelayMap σ W₀ τ₀ H (-M) ≤ y := by
    have hga : g (-M) ≤ g 0 := hg_mono.monotone (by linarith)
    dsimp only [g] at hga; linarith [neg_le_abs (y - selfDelayMap σ W₀ τ₀ H 0)]
  have hFb : y ≤ selfDelayMap σ W₀ τ₀ H M := by
    have hgb : g 0 ≤ g M := hg_mono.monotone hM_nonneg
    dsimp only [g] at hgb; linarith [le_abs_self (y - selfDelayMap σ W₀ τ₀ H 0)]
  have hFcont : Continuous (selfDelayMap σ W₀ τ₀ H) := continuous_iff_continuousAt.mpr fun x ↦
    (hasDerivAt_selfDelayMap (σ := σ) (W₀ := W₀) (τ₀ := τ₀) (hH (-x * τ₀))).continuousAt
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (by linarith : -M ≤ M) hFcont.continuousOn ⟨hFa, hFb⟩
  exact ⟨x, hx⟩

/-- Bijectivity of `Papers.arxiv_2609_08619.selfDelayMap` for an $11$ -node exponentially
decaying ring at
$\sigma = 3/10$, $d = 1$, $\tau_0 = 1$, and $H = \mathrm{biharmonic}\,0\,1$. -/
theorem bijective_selfDelayMap_fig2 : Function.Bijective
    (selfDelayMap (3 / 10) (ringWeightGen 11 1 expDecayWeight 0) 1 (biharmonic 0 1)) := by
  rw [ringWeightGen_zero, expDecayWeight_zero]
  exact bijective_selfDelayMap (differentiable_biharmonic 0 1) (abs_deriv_biharmonic_le 0 1)
    (by norm_num)

/-- Bijectivity of `Papers.arxiv_2609_08619.selfDelayMap` for a $30$-node wizard-hat ring at
$\sigma = 1/10$, $d = 1$, $\tau_0 = 1/10$, and $H = \mathrm{biharmonic}\,\pi\,0$. -/
theorem bijective_selfDelayMap_fig3 : Function.Bijective
    (selfDelayMap (1 / 10) (ringWeightGen 30 1 wizardHatWeight 0) (1 / 10)
      (biharmonic Real.pi 0)) := by
  rw [ringWeightGen_zero, wizardHatWeight_zero]
  exact bijective_selfDelayMap (differentiable_biharmonic Real.pi 0)
    (abs_deriv_biharmonic_le Real.pi 0) (by norm_num)

/-- Bijectivity of `Papers.arxiv_2609_08619.selfDelayMap` for a $6$ -node exponentially decaying
ring at
$\sigma = 1/10$, $d = 1$, $\tau_0 = 1$, and $H = \mathrm{biharmonic}\,0\,1$. -/
theorem bijective_selfDelayMap_fig5 : Function.Bijective
    (selfDelayMap (1 / 10) (ringWeightGen 6 1 expDecayWeight 0) 1 (biharmonic 0 1)) := by
  rw [ringWeightGen_zero, expDecayWeight_zero]
  exact bijective_selfDelayMap (differentiable_biharmonic 0 1) (abs_deriv_biharmonic_le 0 1)
    (by norm_num)

private lemma ringTwisted_sum_split (N : ℕ) [NeZero N] (ω σ d v τ₀ Ω : ℝ)
    (w H : ℝ → ℝ) (q : ℤ) :
    ω + σ * ∑ j : Fin N,
        ringWeightGen N d w j * H (twistedPhase N q j - Ω * ringDelayGen N d v τ₀ j) =
      σ * ringWeightGen N d w 0 * H (-Ω * τ₀) +
        (ω + σ * ∑ j ∈ Finset.univ.erase 0,
          ringWeightGen N d w j * H (twistedPhase N q j - ringDist N d 0 j * (Ω / v))) := by
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun j : Fin N ↦ ringWeightGen N d w j * H (twistedPhase N q j - Ω * ringDelayGen N d v τ₀ j))
    (Finset.mem_univ (0 : Fin N))
  have hzero : ringWeightGen N d w 0 * H (twistedPhase N q 0 - Ω * ringDelayGen N d v τ₀ 0) =
      ringWeightGen N d w 0 * H (-Ω * τ₀) := by
    rw [twistedPhase_zero_node, ringDelayGen_zero, zero_sub, neg_mul]
  have herase : (∑ j ∈ Finset.univ.erase 0,
        ringWeightGen N d w j * H (twistedPhase N q j - Ω * ringDelayGen N d v τ₀ j)) =
      ∑ j ∈ Finset.univ.erase 0,
        ringWeightGen N d w j * H (twistedPhase N q j - ringDist N d 0 j * (Ω / v)) :=
    Finset.sum_congr rfl fun j hj ↦ by
      rw [ringDelayGen_of_ne_zero N (Fin.val_ne_of_ne (Finset.ne_of_mem_erase hj))]; congr 2; ring
  rw [← hsplit, hzero, herase]; ring

/-- Exact parametric plotting equivalence: for $v > 0$, $\Omega \neq 0$, and $F_{\mathrm{equiv}}$
realizing `Papers.arxiv_2609_08619.selfDelayMap`, `Papers.arxiv_2609_08619.IsRingTwistedFreq`
holds iff
$\eta_1 := \Omega / v$ satisfies $\Omega = F_{\mathrm{equiv}}^{-1}(\dots)$ and
$v^{-1} = \eta_1 / \Omega$. -/
theorem ring_parametric_iff {N : ℕ} [NeZero N] {ω σ d v τ₀ Ω : ℝ} {w H : ℝ → ℝ} {q : ℤ}
    (hv : 0 < v) (hΩ : Ω ≠ 0) (F_equiv : ℝ ≃ ℝ)
    (hF : ∀ x : ℝ, F_equiv x = selfDelayMap σ (ringWeightGen N d w 0) τ₀ H x) :
    IsRingTwistedFreq N ω σ d v τ₀ w H q Ω ↔
      let η₁ := Ω / v
      Ω = F_equiv.symm (ω + σ * ∑ j ∈ Finset.univ.erase 0,
        ringWeightGen N d w j * H (twistedPhase N q j - ringDist N d 0 j * η₁)) ∧
        v⁻¹ = η₁ / Ω := by
  dsimp only; have hinv : v⁻¹ = (Ω / v) / Ω := by field_simp [hv.ne', hΩ]
  rw [isRingTwistedFreq_iff, ringTwisted_sum_split]
  refine ⟨fun ⟨_, h⟩ ↦ ⟨?_, hinv⟩, fun ⟨h, _⟩ ↦ ⟨hv, ?_⟩⟩
  · rw [Equiv.eq_symm_apply, hF, selfDelayMap_def]; linarith
  · rw [Equiv.eq_symm_apply, hF, selfDelayMap_def] at h; linarith

/-- Forward parametric curve evaluation: setting $\Omega(\eta_1) = F_{\mathrm{equiv}}^{-1}(\dots)$
and $v = \Omega(\eta_1) / \eta_1$ yields a solution of
`Papers.arxiv_2609_08619.IsRingTwistedFreq`
whenever $\Omega(\eta_1) / \eta_1 > 0$. -/
theorem isRingTwistedFreq_of_parametric {N : ℕ} [NeZero N] {ω σ d τ₀ η₁ : ℝ} {w H : ℝ → ℝ} {q : ℤ}
    (F_equiv : ℝ ≃ ℝ) (hF : ∀ x : ℝ, F_equiv x = selfDelayMap σ (ringWeightGen N d w 0) τ₀ H x)
    (hv : 0 < F_equiv.symm (ω + σ * ∑ j ∈ Finset.univ.erase 0,
      ringWeightGen N d w j * H (twistedPhase N q j - ringDist N d 0 j * η₁)) / η₁) :
    let Ω := F_equiv.symm (ω + σ * ∑ j ∈ Finset.univ.erase 0,
      ringWeightGen N d w j * H (twistedPhase N q j - ringDist N d 0 j * η₁))
    IsRingTwistedFreq N ω σ d (Ω / η₁) τ₀ w H q Ω := by
  dsimp only
  set Ω := F_equiv.symm (ω + σ * ∑ j ∈ Finset.univ.erase 0,
    ringWeightGen N d w j * H (twistedPhase N q j - ringDist N d 0 j * η₁))
  have hΩ : Ω ≠ 0 := fun h0 ↦ by rw [h0, zero_div] at hv; exact lt_irrefl 0 hv
  have hη₁ : η₁ ≠ 0 := fun h0 ↦ by rw [h0, div_zero] at hv; exact lt_irrefl 0 hv
  rw [isRingTwistedFreq_iff, ringTwisted_sum_split]
  refine ⟨hv, ?_⟩
  have hdiv : Ω / (Ω / η₁) = η₁ := by field_simp [hΩ, hη₁]
  have hFΩ := F_equiv.apply_symm_apply (ω + σ * ∑ j ∈ Finset.univ.erase 0,
    ringWeightGen N d w j * H (twistedPhase N q j - ringDist N d 0 j * η₁))
  rw [hF, selfDelayMap_def] at hFΩ; rw [hdiv]; linarith

end ParametricPlotting

/-- Oriented cyclic offset counterexample for ring $q$-twisted phase lags and delay-Jacobians:
on a $3$-node ring with $q = 1$ (splay state), $\sigma = 1/10$, $d = 1$, $v = (2\pi)^{-1}$,
$\tau_0 = 2\pi$, $w = \mathrm{expDecayWeight}$, $H = \mathrm{biharmonic}\,(\pi / 2)\,0$,
$\Omega = 1$, and $\omega = 1 - (1 - \mathrm{e}^{-1}) / 20 > 0$:
1. $(\Omega, \mathrm{splayPhase}\,3)$ is a genuine phase-locked state of the ring network;
2. distance, coupling weights, and delays are symmetric between nodes `0` and `1`:
   `ringDist 3 1 0 1 = ringDist 3 1 1 0`,
   `ringWeightMatrix 3 1 w 0 1 = ringWeightMatrix 3 1 w 1 0`, and
   `ringDelayMatrix 3 1 v τ₀ 0 1 = ringDelayMatrix 3 1 v τ₀ 1 0`;
3. yet `delayJacobian` at $z = 0$ is strictly asymmetric across `(0, 1)` and `(1, 0)`:
   $\mathrm{Re}(\mathcal{J}_{01}(0)) < 0 < \mathrm{Re}(\mathcal{J}_{10}(0))$. -/
theorem erratum4_ring_splay_not_dist_symm :
    let σ : ℝ := 1 / 10
    let d : ℝ := 1
    let v : ℝ := (2 * Real.pi)⁻¹
    let τ₀ : ℝ := 2 * Real.pi
    let w := expDecayWeight
    let H := biharmonic (Real.pi / 2) 0
    let ω : ℝ := 1 - (1 - Real.exp (-1)) / 20
    0 < ω ∧
    IsPhaseLockedState ω σ (ringWeightMatrix 3 d w) (ringDelayMatrix 3 d v τ₀) H 1
      (splayPhase 3) ∧
    ringDist 3 d 0 1 = ringDist 3 d 1 0 ∧
    ringWeightMatrix 3 d w 0 1 = ringWeightMatrix 3 d w 1 0 ∧
    ringDelayMatrix 3 d v τ₀ 0 1 = ringDelayMatrix 3 d v τ₀ 1 0 ∧
    (delayJacobian σ (ringWeightMatrix 3 d w) (ringDelayMatrix 3 d v τ₀) H 1
      (splayPhase 3) 0 0 1).re < 0 ∧
    0 < (delayJacobian σ (ringWeightMatrix 3 d w) (ringDelayMatrix 3 d v τ₀) H 1
      (splayPhase 3) 0 1 0).re := by
  intro σ d v τ₀ w H ω
  have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hω_pos : 0 < ω := by dsimp only [ω]; linarith
  have hv_pos : 0 < v := inv_pos.mpr Real.two_pi_pos
  have hdist01 : ringDist 3 d 0 1 = 1 := by rw [ringDist_zero_eq_min]; norm_num [d]
  have hdist02 : ringDist 3 d 0 2 = 1 := by rw [ringDist_zero_eq_min]; norm_num [d]
  have hdist_sym : ringDist 3 d 0 1 = ringDist 3 d 1 0 := ringDist_comm 3 d 0 1
  have hW_sym : ringWeightMatrix 3 d w 0 1 = ringWeightMatrix 3 d w 1 0 := by
    simp only [ringWeightMatrix_def, hdist_sym]
  have hτ_sym : ringDelayMatrix 3 d v τ₀ 0 1 = ringDelayMatrix 3 d v τ₀ 1 0 := by
    simp only [ringDelayMatrix_def, zero_ne_one, one_ne_zero, ↓reduceIte, hdist_sym]
  have hW0 : ringWeightGen 3 d w 0 = 1 / 2 := by
    rw [ringWeightGen_zero]; dsimp only [w]; exact expDecayWeight_zero
  have hW1 : ringWeightGen 3 d w 1 = Real.exp (-1) / 2 := by
    rw [ringWeightGen_def, hdist01]; simp only [w, expDecayWeight_def, abs_one]
  have hW2 : ringWeightGen 3 d w 2 = Real.exp (-1) / 2 := by
    rw [ringWeightGen_def, hdist02]; simp only [w, expDecayWeight_def, abs_one]
  have hτ0 : ringDelayGen 3 d v τ₀ 0 = 2 * Real.pi := ringDelayGen_zero 3 d v τ₀
  have hτ1 : ringDelayGen 3 d v τ₀ 1 = 2 * Real.pi := by
    rw [ringDelayGen_of_ne_zero 3 (by decide), hdist01]; simp [v]
  have hτ2 : ringDelayGen 3 d v τ₀ 2 = 2 * Real.pi := by
    rw [ringDelayGen_of_ne_zero 3 (by decide), hdist02]; simp [v]
  have hH_cos : ∀ θ : ℝ, biharmonic (Real.pi / 2) 0 θ = Real.cos θ := fun θ ↦ by
    rw [biharmonic_def, Real.sin_sub_pi_div_two]; ring
  have hH'_sin : ∀ θ : ℝ, deriv (biharmonic (Real.pi / 2) 0) θ = -Real.sin θ := fun θ ↦ by
    rw [deriv_biharmonic, Real.cos_sub_pi_div_two]; ring
  have hcos23 : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hsin23 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have hlock : IsPhaseLockedState ω σ (ringWeightMatrix 3 d w) (ringDelayMatrix 3 d v τ₀) H 1
      (splayPhase 3) := by
    have hsplay : splayPhase 3 = twistedPhase 3 1 := rfl
    rw [hsplay, isPhaseLockedState_twistedPhase_iff hv_pos (periodic_biharmonic (Real.pi / 2) 0),
      isRingTwistedFreq_iff, Fin.sum_univ_three, hW0, hW1, hW2, hτ0, hτ1, hτ2]
    refine ⟨hv_pos, ?_⟩
    simp only [twistedPhase_def, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat, Int.cast_one, mul_zero, zero_div, mul_one, one_mul]
    rw [hH_cos, hH_cos, hH_cos]
    have hc0 : Real.cos (0 - 2 * Real.pi) = 1 := by simp
    have hc1 : Real.cos (2 * Real.pi / 3 - 2 * Real.pi) = -(1 / 2) := by
      rw [← hcos23, Real.cos_sub_two_pi]
    have hc2 : Real.cos (2 * Real.pi * 2 / 3 - 2 * Real.pi) = -(1 / 2) := by
      rw [show (2 * Real.pi * 2 / 3 - 2 * Real.pi : ℝ) = -(2 * Real.pi / 3) by ring,
        Real.cos_neg, hcos23]
    rw [hc0, hc1, hc2]; dsimp only [ω, σ]; ring
  have hJ01 : (delayJacobian σ (ringWeightMatrix 3 d w) (ringDelayMatrix 3 d v τ₀) H 1
      (splayPhase 3) 0 0 1).re < 0 := by
    rw [delayJacobian_zero_apply, Complex.ofReal_re, phaseLagMatrix_apply]
    have hw01 : ringWeightMatrix 3 d w 0 1 = Real.exp (-1) / 2 := by
      rw [ringWeightMatrix_def, hdist01]; simp only [w, expDecayWeight_def, abs_one]
    have ht01 : ringDelayMatrix 3 d v τ₀ 0 1 = 2 * Real.pi := by
      rw [ringDelayMatrix_eq_gen, ringDelayGen_of_ne_zero 3 (by decide), show (1 - 0 : Fin 3) = 1
        by decide, hdist01]; simp [v]
    have hs01 : splayPhase 3 1 - splayPhase 3 0 - 1 * (2 * Real.pi) =
        2 * Real.pi / 3 - 2 * Real.pi := by
      simp only [splayPhase_eq_two_pi_div, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
        Nat.cast_ofNat, mul_zero, zero_div, mul_one, sub_zero, one_mul]
    rw [hw01, ht01, hs01]; dsimp only [H]; rw [hH'_sin, Real.sin_sub_two_pi, hsin23]
    have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hprod : 0 < σ * (Real.exp (-1) / 2) * (Real.sqrt 3 / 2) :=
      mul_pos (mul_pos (by norm_num [σ]) (div_pos hexp_pos two_pos)) (div_pos hsqrt_pos two_pos)
    linarith
  have hJ10 : 0 < (delayJacobian σ (ringWeightMatrix 3 d w) (ringDelayMatrix 3 d v τ₀) H 1
      (splayPhase 3) 0 1 0).re := by
    rw [delayJacobian_zero_apply, Complex.ofReal_re, phaseLagMatrix_apply]
    have hw10 : ringWeightMatrix 3 d w 1 0 = Real.exp (-1) / 2 := by
      rw [← hW_sym, ringWeightMatrix_def, hdist01]; simp only [w, expDecayWeight_def, abs_one]
    have ht10 : ringDelayMatrix 3 d v τ₀ 1 0 = 2 * Real.pi := by
      rw [← hτ_sym, ringDelayMatrix_eq_gen, ringDelayGen_of_ne_zero 3 (by decide),
        show (1 - 0 : Fin 3) = 1 by decide, hdist01]; simp [v]
    have hs10 : splayPhase 3 0 - splayPhase 3 1 - 1 * (2 * Real.pi) =
        -(2 * Real.pi / 3) - 2 * Real.pi := by
      simp only [splayPhase_eq_two_pi_div, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
        Nat.cast_ofNat, mul_zero, zero_div, mul_one, zero_sub, one_mul]
    rw [hw10, ht10, hs10]; dsimp only [H]
    rw [hH'_sin, Real.sin_sub_two_pi, Real.sin_neg, neg_neg, hsin23]
    have hsqrt_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    exact mul_pos (mul_pos (by norm_num [σ]) (div_pos hexp_pos two_pos))
      (div_pos hsqrt_pos two_pos)
  exact ⟨hω_pos, hlock, hdist_sym, hW_sym, hτ_sym, hJ01, hJ10⟩

end Papers.arxiv_2609_08619
