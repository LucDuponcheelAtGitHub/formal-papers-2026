module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Talitha Nauta, Richard Pates, "Computing
   Scaled Relative Graphs of Discrete-time LTI Systems from Data", arXiv:2603.05239 (v2),
   https://arxiv.org/abs/2603.05239, DOI: https://doi.org/10.1109/LCSYS.2026.3700680. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.SystemLag
public import PaperLib.Optimization.Control.WillemsFundamentalLemma
public import Mathlib.Basic.Real.Basic

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Behavioral Hankel Matrices, System Lag, ARX Realization, and Willems' Fundamental Lemma

Behavioral and data-matrix foundations for discrete-time linear time-invariant (LTI) systems
in Lean with standard Lean axioms, reusing canonical carriers from
`PaperLib.Optimization.Control.WillemsFundamentalLemma` and
`PaperLib.Optimization.BehavioralControl.{Hankel,SystemLag}`:

1. **Block Hankel matrices and persistency of excitation**: `blockHankelMat` (defined directly as
   `Dynamics.hankelMatrixNat u 0 L (N + 1 - L)`, bridged to `Matrix.hankelMatrix` via
   `blockHankelMat_eq_hankelMatrix`), `IsPersistentlyExciting` (defined directly as
   `Dynamics.IsPersistentlyExciting u N L`, enforcing `L ≤ N + 1`),
   `isPersistentlyExciting_iff_le_and_vecMul_injective`, left-nullspace injectivity, sample-length
   bounds, and antitonicity.
2. **Observability block matrices and system lag**: `observabilityBlockMat` (defined directly as
   `Matrix.observabilityMatrixUpTo A C l`), `IsLagUpperBound`, and `systemLag` (preserving the
   paper's `1 ≤ l` convention), bridged to `Matrix.systemLag` via
   `systemLag_eq_max_matrix_systemLag` and `systemLag_eq_matrix_systemLag`, with monotonicity,
   observability equivalence, and state dimension bound $l = n$.
3. **Extended state vectors and trajectory data matrices**: `extendedStateVec`, `dataXi`,
   `dataXiPlus`, `dataUXi`, and `dataYXi` with zero-padded negative-time history.
4. **Difference-operator (ARX) realization and state reconstruction**: `ARXCoefficients`,
   `arxOutputMap`, `exists_arxCoefficients_causal_of_isLagUpperBound` (using
   `Matrix.impulseToeplitz` and `Matrix.stackTraj_ltiOutput_eq`), and
   `exists_arxCoefficients_of_isLagUpperBound`.
5. **Willems' Fundamental Lemma**: `dataStateXi`, `dataStateInput`, and `rank_dataStateInput_eq`.
6. **Concrete two-state benchmark witnesses**: explicit verification on a two-state system.

## Source correspondence

Corresponds to Sections III and IV of Talitha Nauta and Richard Pates, "Computing Scaled Relative
Graphs of Discrete-time LTI Systems from Data" (`arXiv:2603.05239v2`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_05239

open Matrix PaperLib

/-! ### Section 1: Block Hankel Matrices and Persistency of Excitation -/

section PersistencyOfExcitation

/-- Block Hankel matrix of depth `L` for an `m`-channel input sequence `u` of horizon `N`. -/
def blockHankelMat {m : ℕ} (u : ℕ → Fin m → ℝ) (N L : ℕ) :
    Matrix (Fin L × Fin m) (Fin (N + 1 - L)) ℝ :=
  Dynamics.hankelMatrixNat u 0 L (N + 1 - L)

theorem blockHankelMat_def {m : ℕ} (u : ℕ → Fin m → ℝ) (N L : ℕ) :
    blockHankelMat u N L = Dynamics.hankelMatrixNat u 0 L (N + 1 - L) := by
  rw [blockHankelMat]

@[simp, grind =] lemma blockHankelMat_apply {m : ℕ} (u : ℕ → Fin m → ℝ) (N L : ℕ)
    (p : Fin L × Fin m) (j : Fin (N + 1 - L)) :
    blockHankelMat u N L p j = u (p.1.1 + j.1) p.2 := by
  simp [blockHankelMat]

/-- Bridge identifying `blockHankelMat u N L` with `Matrix.hankelMatrix` when `L ≤ N`. -/
theorem blockHankelMat_eq_hankelMatrix {m : ℕ} (u : ℕ → Fin m → ℝ) {N L : ℕ} (hL : L ≤ N) :
    blockHankelMat u N L =
      (Matrix.hankelMatrix L hL (fun k : Fin N ↦ u k.1)).submatrix id
        (finCongr (Nat.sub_add_comm hL)) := by
  ext p j
  simp

/-- Congruence of `blockHankelMat` on trajectories agreeing on `0 ≤ k < N`. -/
theorem blockHankelMat_congr {m : ℕ} {u v : ℕ → Fin m → ℝ} {N L : ℕ}
    (huv : ∀ k < N, u k = v k) : blockHankelMat u N L = blockHankelMat v N L := by
  ext p j; rw [blockHankelMat_apply, blockHankelMat_apply, huv (p.1.1 + j.1) (by omega)]

/-- Persistency of excitation of order `L`: `L ≤ N + 1` and `blockHankelMat u N L` has full row
rank `L * m`. -/
def IsPersistentlyExciting {m : ℕ} (u : ℕ → Fin m → ℝ) (N L : ℕ) : Prop :=
  Dynamics.IsPersistentlyExciting u N L

theorem isPersistentlyExciting_def {m : ℕ} (u : ℕ → Fin m → ℝ) (N L : ℕ) :
    IsPersistentlyExciting u N L = Dynamics.IsPersistentlyExciting u N L := by
  rw [IsPersistentlyExciting]

@[grind =] lemma isPersistentlyExciting_iff {m : ℕ} (u : ℕ → Fin m → ℝ) (N L : ℕ) :
    IsPersistentlyExciting u N L ↔ L ≤ N + 1 ∧ Matrix.rank (blockHankelMat u N L) = L * m := by
  rw [isPersistentlyExciting_def, Dynamics.isPersistentlyExciting_iff, blockHankelMat_def,
    Fintype.card_fin, Nat.mul_comm]

/-- Persistency of excitation holds iff `L ≤ N + 1` and `vecMul` by `blockHankelMat u N L` is
injective. -/
theorem isPersistentlyExciting_iff_le_and_vecMul_injective {m : ℕ} (u : ℕ → Fin m → ℝ)
    (N L : ℕ) :
    IsPersistentlyExciting u N L ↔
      L ≤ N + 1 ∧ Function.Injective (blockHankelMat u N L).vecMul := by
  have hcard : Fintype.card (Fin L × Fin m) = L * m := by simp
  rw [isPersistentlyExciting_iff, ← hcard, Matrix.rank_eq_card_iff_vecMul_injective]

/-- Under `L ≤ N + 1`, persistency of excitation holds iff `vecMul` by `blockHankelMat u N L` is
injective. -/
theorem isPersistentlyExciting_iff_vecMul_injective {m : ℕ} (u : ℕ → Fin m → ℝ) (N L : ℕ)
    (hL : L ≤ N + 1) :
    IsPersistentlyExciting u N L ↔ Function.Injective (blockHankelMat u N L).vecMul := by
  rw [isPersistentlyExciting_iff_le_and_vecMul_injective, and_iff_right hL]

/-- Left-nullspace triviality for persistently exciting input sequences. -/
theorem vecMul_eq_zero_of_isPersistentlyExciting {m : ℕ} {u : ℕ → Fin m → ℝ} {N L : ℕ}
    (hPE : IsPersistentlyExciting u N L) (v : Fin L × Fin m → ℝ)
    (hv : v ᵥ* blockHankelMat u N L = 0) : v = 0 :=
  ((isPersistentlyExciting_iff_le_and_vecMul_injective u N L).mp hPE).2
    (hv.trans (zero_vecMul _).symm)

/-- Necessary sample-count inequality `L * m ≤ N + 1 - L` for persistency of excitation. -/
theorem le_sub_of_isPersistentlyExciting {m : ℕ} {u : ℕ → Fin m → ℝ} {N L : ℕ}
    (hPE : IsPersistentlyExciting u N L) : L * m ≤ N + 1 - L := by
  rw [← ((isPersistentlyExciting_iff u N L).mp hPE).2]
  simpa using (blockHankelMat u N L).rank_le_card_width

/-- Persistency of excitation is downward monotone in `L` for `L₁ ≤ L₂ ≤ N`. -/
theorem isPersistentlyExciting_anti {m : ℕ} {u : ℕ → Fin m → ℝ} {N L₁ L₂ : ℕ}
    (h12 : L₁ ≤ L₂) (hL₂ : L₂ ≤ N)
    (hPE : IsPersistentlyExciting u N L₂) : IsPersistentlyExciting u N L₁ := by
  rw [isPersistentlyExciting_iff_vecMul_injective u N L₁ (by omega), ← Matrix.coe_vecMulLinear,
    ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  let vExt : Fin L₂ × Fin m → ℝ := fun p ↦ if h : p.1.1 < L₁ then v (⟨p.1.1, h⟩, p.2) else 0
  have h12' : L₁ + (L₂ - L₁) = L₂ := Nat.add_sub_of_le h12
  have hvExt : vExt ᵥ* blockHankelMat u N L₂ = 0 := by
    ext j
    simp only [vecMul, dotProduct, Fintype.sum_prod_type, blockHankelMat_apply, Pi.zero_apply]
    have hsub : (∑ i : Fin L₂, ∑ c : Fin m, vExt (i, c) * u (i.1 + j.1) c) =
        ∑ i : Fin L₁, ∑ c : Fin m, v (i, c) * u (i.1 + j.1) c := by
      rw [← Fin.sum_congr' _ h12', Fin.sum_univ_add]
      have hhi : (∑ x : Fin (L₂ - L₁), ∑ c : Fin m, vExt (Fin.cast h12' (Fin.natAdd L₁ x), c) *
          u ((Fin.cast h12' (Fin.natAdd L₁ x)).1 + j.1) c) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [vExt]
      rw [hhi, add_zero]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [vExt]
    rw [hsub]
    simpa [Matrix.vecMulLinear_apply, vecMul, dotProduct, Fintype.sum_prod_type] using
      congrFun hv ⟨j.1, by omega⟩
  have hvExt0 := vecMul_eq_zero_of_isPersistentlyExciting hPE vExt hvExt
  ext ⟨i, c⟩; simpa [vExt, i.isLt] using congrFun hvExt0 (⟨i.1, lt_of_lt_of_le i.isLt h12⟩, c)

end PersistencyOfExcitation

/-! ### Section 2: Observability Block Matrix and System Lag -/

section SystemLag

/-- Finite-horizon observability block matrix of depth `l` stacking `C, C A, ..., C A^(l - 1)`. -/
def observabilityBlockMat {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (l : ℕ) : Matrix (Fin l × Fin m) (Fin n) ℝ :=
  Matrix.observabilityMatrixUpTo A C l

theorem observabilityBlockMat_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (l : ℕ) :
    observabilityBlockMat A C l = Matrix.observabilityMatrixUpTo A C l := by
  rw [observabilityBlockMat]

@[simp, grind =] lemma observabilityBlockMat_apply {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (l : ℕ) (p : Fin l × Fin m) (j : Fin n) :
    observabilityBlockMat A C l p j = (C * A ^ p.1.1) p.2 j := by
  rw [observabilityBlockMat_def, Matrix.observabilityMatrixUpTo_apply]

theorem observabilityBlockMat_mulVec_apply {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (l : ℕ) (x : Fin n → ℝ) (p : Fin l × Fin m) :
    (observabilityBlockMat A C l *ᵥ x) p = ((C * A ^ p.1.1) *ᵥ x) p.2 := by
  rw [observabilityBlockMat_def]
  exact Matrix.observabilityMatrixUpTo_mulVec_apply A C l x p

/-- Predicate stating `1 ≤ l` and `observabilityBlockMat A C l` has full column rank `n`. -/
def IsLagUpperBound {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (l : ℕ) : Prop :=
  1 ≤ l ∧ Matrix.rank (observabilityBlockMat A C l) = n

theorem isLagUpperBound_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (l : ℕ) :
    IsLagUpperBound A C l = (1 ≤ l ∧ Matrix.rank (observabilityBlockMat A C l) = n) := by
  rw [IsLagUpperBound]

@[grind =] lemma isLagUpperBound_iff {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (l : ℕ) :
    IsLagUpperBound A C l ↔ 1 ≤ l ∧ Matrix.rank (observabilityBlockMat A C l) = n := by
  rw [isLagUpperBound_def]

/-- The lag of `(A, C)`: smallest `l ≥ 1` such that `observabilityBlockMat A C l` has rank `n`. -/
noncomputable def systemLag {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) : ℕ :=
  sInf {l : ℕ | IsLagUpperBound A C l}

theorem systemLag_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin m) (Fin n) ℝ) :
    systemLag A C = sInf {l : ℕ | IsLagUpperBound A C l} := by
  rw [systemLag]

/-- Any lag upper bound implies Kalman observability of `(A, C)`. -/
theorem isObservable_of_isLagUpperBound {n m l : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} (hl : IsLagUpperBound A C l) : Matrix.IsObservable A C := by
  have h1 : (observabilityBlockMat A C l).rank ≤ Matrix.minimalOrder A C :=
    Matrix.rank_observabilityMatrixUpTo_le_minimalOrder A C l
  have h2 : Matrix.minimalOrder A C ≤ Fintype.card (Fin n) := Matrix.minimalOrder_le_card A C
  rw [hl.2] at h1
  rw [Fintype.card_fin] at h2
  exact (Matrix.minimalOrder_eq_card_iff_isObservable A C).mp (by rw [Fintype.card_fin]; omega)

/-- Monotonicity of `IsLagUpperBound` with respect to the horizon `l`. -/
theorem isLagUpperBound_mono {n m l₁ l₂ : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} (hl₁ : IsLagUpperBound A C l₁) (hle : l₁ ≤ l₂) :
    IsLagUpperBound A C l₂ := by
  refine ⟨le_trans hl₁.1 hle, le_antisymm ?_ ?_⟩
  · simpa using (observabilityBlockMat A C l₂).rank_le_card_width
  · calc
      n = (Matrix.observabilityMatrixUpTo A C l₁).rank := hl₁.2.symm
      _ ≤ (Matrix.observabilityMatrixUpTo A C l₂).rank :=
        Matrix.rank_observabilityMatrixUpTo_mono A C hle

/-- For any observable pair `(A, C)` with `1 ≤ n`, `n` is a valid lag upper bound. -/
theorem isLagUpperBound_stateDim {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} (hn : 1 ≤ n) (hObs : Matrix.IsObservable A C) :
    IsLagUpperBound A C n := by
  refine ⟨hn, ?_⟩
  have hle : Matrix.systemLag A C ≤ n := by
    simpa [Fintype.card_fin] using Matrix.systemLag_le_card A C
  rw [observabilityBlockMat_def,
    (Matrix.rank_observabilityMatrixUpTo_eq_minimalOrder_iff A C n).mpr hle]
  simpa using (Matrix.minimalOrder_eq_card_iff_isObservable A C).mpr hObs

/-- For any observable pair `(A, C)`, `max n 1` is a valid lag upper bound. -/
theorem isLagUpperBound_max_one {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} (hObs : Matrix.IsObservable A C) :
    IsLagUpperBound A C (max n 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨le_rfl, le_antisymm
      (by simpa using (observabilityBlockMat A C (max 0 1)).rank_le_card_width) (Nat.zero_le _)⟩
  · simpa [Nat.max_eq_left hn] using isLagUpperBound_stateDim hn hObs

/-- For any observable pair `(A, C)`, `systemLag A C` is itself a valid lag upper bound. -/
theorem isLagUpperBound_systemLag {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} (hObs : Matrix.IsObservable A C) :
    IsLagUpperBound A C (systemLag A C) :=
  Nat.sInf_mem (s := {l : ℕ | IsLagUpperBound A C l}) ⟨max n 1, isLagUpperBound_max_one hObs⟩

/-- Minimality of `systemLag`: every lag upper bound `l` satisfies `systemLag A C ≤ l`. -/
theorem systemLag_le_of_isLagUpperBound {n m l : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} (hl : IsLagUpperBound A C l) : systemLag A C ≤ l :=
  Nat.sInf_le hl

/-- Bridge expressing `systemLag A C` (`1 ≤ l` convention) in terms of `Matrix.systemLag A C`. -/
theorem systemLag_eq_max_matrix_systemLag {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} (hObs : Matrix.IsObservable A C) :
    systemLag A C = max (Matrix.systemLag A C) 1 := by
  have hmin : Matrix.minimalOrder A C = n := by
    simpa using (Matrix.minimalOrder_eq_card_iff_isObservable A C).mpr hObs
  have hiff : ∀ l, IsLagUpperBound A C l ↔ max (Matrix.systemLag A C) 1 ≤ l := fun l ↦ by
    have hr : (Matrix.observabilityMatrixUpTo A C l).rank = n ↔ Matrix.systemLag A C ≤ l := by
      rw [← Matrix.rank_observabilityMatrixUpTo_eq_minimalOrder_iff, hmin]
    rw [isLagUpperBound_iff, observabilityBlockMat_def, hr, and_comm, ← max_le_iff]
  exact le_antisymm (systemLag_le_of_isLagUpperBound ((hiff _).mpr le_rfl))
    ((hiff _).mp (isLagUpperBound_systemLag hObs))

/-- Bridge identifying `systemLag A C` with `Matrix.systemLag A C` whenever `1 ≤ n`. -/
theorem systemLag_eq_matrix_systemLag {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} (hn : 1 ≤ n) (hObs : Matrix.IsObservable A C) :
    systemLag A C = Matrix.systemLag A C := by
  have hpos : 1 ≤ Matrix.systemLag A C := by
    by_contra h0
    have hz : Matrix.systemLag A C = 0 := by omega
    have hrank := Matrix.rank_observabilityMatrixUpTo_systemLag A C
    have hmin : Matrix.minimalOrder A C = n := by
      simpa using (Matrix.minimalOrder_eq_card_iff_isObservable A C).mpr hObs
    rw [hz, hmin] at hrank
    have hle : (Matrix.observabilityMatrixUpTo A C 0).rank ≤ 0 := by
      simpa using (Matrix.observabilityMatrixUpTo A C 0).rank_le_card_height
    omega
  rw [systemLag_eq_max_matrix_systemLag hObs, Nat.max_eq_left hpos]

/-- Positivity of `systemLag A C` for observable systems. -/
theorem pos_systemLag_of_isObservable {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} (hObs : Matrix.IsObservable A C) : 1 ≤ systemLag A C :=
  (isLagUpperBound_systemLag hObs).1

/-- State-dimension bound `systemLag A C ≤ n` for observable systems with `1 ≤ n`. -/
theorem systemLag_le_stateDim {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {C : Matrix (Fin m) (Fin n) ℝ} (hn : 1 ≤ n) (hObs : Matrix.IsObservable A C) :
    systemLag A C ≤ n :=
  systemLag_le_of_isLagUpperBound (isLagUpperBound_stateDim hn hObs)

end SystemLag

/-! ### Section 3: Extended State Vectors and Trajectory Data Matrices -/

section ExtendedStateAndData

/-- Zero-padded integer-time extension of `f : ℕ → Fin d → ℝ` (`0` for `t < 0`). -/
def zeroPadSeq {d : ℕ} (f : ℕ → Fin d → ℝ) (t : ℤ) : Fin d → ℝ :=
  if 0 ≤ t then f t.toNat else 0

@[simp, grind =] lemma zeroPadSeq_ofNat {d : ℕ} (f : ℕ → Fin d → ℝ) (k : ℕ) :
    zeroPadSeq f (k : ℤ) = f k := by simp [zeroPadSeq]

lemma zeroPadSeq_of_neg {d : ℕ} (f : ℕ → Fin d → ℝ) {t : ℤ} (ht : t < 0) :
    zeroPadSeq f t = 0 := by simp [zeroPadSeq, show ¬ (0 : ℤ) ≤ t by omega]

lemma zeroPadSeq_of_nonneg {d : ℕ} (f : ℕ → Fin d → ℝ) {t : ℤ} (ht : 0 ≤ t) :
    zeroPadSeq f t = f t.toNat := by simp [zeroPadSeq, ht]

/-- Zero-padded lagged slice of `f : ℕ → Fin m → ℝ` at step `k` and offset `i : Fin l`. -/
def laggedSlice {m : ℕ} (f : ℕ → Fin m → ℝ) (l k : ℕ) (i : Fin l) : Fin m → ℝ :=
  if l ≤ k + i.1 then f (k + i.1 - l) else 0

@[simp, grind =] lemma laggedSlice_add {m : ℕ} (f : ℕ → Fin m → ℝ) (l k : ℕ) (i : Fin l) :
    laggedSlice f l (k + l) i = f (k + i.1) := by
  simp [laggedSlice, show l ≤ k + l + i.1 by omega, show k + l + i.1 - l = k + i.1 by omega]

theorem laggedSlice_l_add {m : ℕ} (f : ℕ → Fin m → ℝ) (l k : ℕ) (i : Fin l) :
    laggedSlice f l (l + k) i = f (k + i.1) := by rw [Nat.add_comm l k, laggedSlice_add]

theorem laggedSlice_of_le {m : ℕ} (f : ℕ → Fin m → ℝ) {l k : ℕ} (h : l ≤ k) (i : Fin l) :
    laggedSlice f l k i = f (k - l + i.1) := by
  simp [laggedSlice, show l ≤ k + i.1 by omega, show k + i.1 - l = k - l + i.1 by omega]

theorem laggedSlice_eq_zeroPadSeq {m : ℕ} (f : ℕ → Fin m → ℝ) (l k : ℕ) (i : Fin l) :
    laggedSlice f l k i = zeroPadSeq f ((k : ℤ) - l + i.1) := by
  by_cases h : l ≤ k + i.1
  · rw [zeroPadSeq_of_nonneg f (by omega), show ((k : ℤ) - l + i.1).toNat = k + i.1 - l by omega]
    simp [laggedSlice, h]
  · rw [zeroPadSeq_of_neg f (by omega)]; simp [laggedSlice, h]

/-- Extended state vector `ξ_k = [u_{k-l}^T, ..., u_{k-1}^T, y_{k-l}^T, ..., y_{k-1}^T]^T`,
zero-padded for negative indices `k - l + i < 0`. -/
def extendedStateVec {m : ℕ} (u y : ℕ → Fin m → ℝ) (l k : ℕ) :
    (Fin l × Fin m) ⊕ (Fin l × Fin m) → ℝ
  | Sum.inl p => laggedSlice u l k p.1 p.2
  | Sum.inr p => laggedSlice y l k p.1 p.2

@[grind =] lemma extendedStateVec_inl {m : ℕ} (u y : ℕ → Fin m → ℝ) (l k : ℕ)
    (p : Fin l × Fin m) : extendedStateVec u y l k (Sum.inl p) = laggedSlice u l k p.1 p.2 := by
  rw [extendedStateVec]

@[grind =] lemma extendedStateVec_inr {m : ℕ} (u y : ℕ → Fin m → ℝ) (l k : ℕ)
    (p : Fin l × Fin m) : extendedStateVec u y l k (Sum.inr p) = laggedSlice y l k p.1 p.2 := by
  rw [extendedStateVec]

@[simp, grind =] lemma extendedStateVec_add_inl {m : ℕ} (u y : ℕ → Fin m → ℝ) (l k : ℕ)
    (p : Fin l × Fin m) : extendedStateVec u y l (k + l) (Sum.inl p) = u (k + p.1.1) p.2 := by
  simp [extendedStateVec]

@[simp, grind =] lemma extendedStateVec_add_inr {m : ℕ} (u y : ℕ → Fin m → ℝ) (l k : ℕ)
    (p : Fin l × Fin m) : extendedStateVec u y l (k + l) (Sum.inr p) = y (k + p.1.1) p.2 := by
  simp [extendedStateVec]

theorem extendedStateVec_l_add_inl {m : ℕ} (u y : ℕ → Fin m → ℝ) (l k : ℕ) (p : Fin l × Fin m) :
    extendedStateVec u y l (l + k) (Sum.inl p) = u (k + p.1.1) p.2 := by
  rw [Nat.add_comm l k, extendedStateVec_add_inl]

theorem extendedStateVec_l_add_inr {m : ℕ} (u y : ℕ → Fin m → ℝ) (l k : ℕ) (p : Fin l × Fin m) :
    extendedStateVec u y l (l + k) (Sum.inr p) = y (k + p.1.1) p.2 := by
  rw [Nat.add_comm l k, extendedStateVec_add_inr]

/-- One-step shift identity on the input block of `extendedStateVec`. -/
theorem extendedStateVec_succ_inl {m : ℕ} (u y : ℕ → Fin m → ℝ) (l k : ℕ)
    (i : Fin l) (c : Fin m) :
    extendedStateVec u y l (k + 1) (Sum.inl (i, c)) =
      if h : i.1 + 1 < l then extendedStateVec u y l k (Sum.inl (⟨i.1 + 1, h⟩, c)) else u k c := by
  split_ifs with h
  · simp [extendedStateVec, laggedSlice, show k + 1 + i.1 = k + (i.1 + 1) by omega]
  · simp [extendedStateVec, laggedSlice, show l ≤ k + 1 + i.1 by omega,
      show k + 1 + i.1 - l = k by omega]

/-- One-step shift identity on the output block of `extendedStateVec`. -/
theorem extendedStateVec_succ_inr {m : ℕ} (u y : ℕ → Fin m → ℝ) (l k : ℕ)
    (i : Fin l) (c : Fin m) :
    extendedStateVec u y l (k + 1) (Sum.inr (i, c)) =
      if h : i.1 + 1 < l then extendedStateVec u y l k (Sum.inr (⟨i.1 + 1, h⟩, c)) else y k c := by
  split_ifs with h
  · simp [extendedStateVec, laggedSlice, show k + 1 + i.1 = k + (i.1 + 1) by omega]
  · simp [extendedStateVec, laggedSlice, show l ≤ k + 1 + i.1 by omega,
      show k + 1 + i.1 - l = k by omega]

/-- Extended state data matrix `Ξ = [ξ_l  ξ_{l+1}  ...  ξ_{N-1}]`. -/
def dataXi {m : ℕ} (u y : ℕ → Fin m → ℝ) (l N : ℕ) :
    Matrix ((Fin l × Fin m) ⊕ (Fin l × Fin m)) (Fin (N - l)) ℝ :=
  Matrix.of fun r j ↦ extendedStateVec u y l (l + j.1) r

/-- Shifted extended state data matrix `Ξ_+ = [ξ_{l+1}  ξ_{l+2}  ...  ξ_N]`. -/
def dataXiPlus {m : ℕ} (u y : ℕ → Fin m → ℝ) (l N : ℕ) :
    Matrix ((Fin l × Fin m) ⊕ (Fin l × Fin m)) (Fin (N - l)) ℝ :=
  Matrix.of fun r j ↦ extendedStateVec u y l (l + 1 + j.1) r

/-- Input data matrix `U_Ξ = [u_l  u_{l+1}  ...  u_{N-1}]`. -/
def dataUXi {m : ℕ} (u : ℕ → Fin m → ℝ) (l N : ℕ) : Matrix (Fin m) (Fin (N - l)) ℝ :=
  Matrix.of fun i j ↦ u (l + j.1) i

/-- Output data matrix `Y_Ξ = [y_l  y_{l+1}  ...  y_{N-1}]`. -/
def dataYXi {m : ℕ} (y : ℕ → Fin m → ℝ) (l N : ℕ) : Matrix (Fin m) (Fin (N - l)) ℝ :=
  Matrix.of fun i j ↦ y (l + j.1) i

@[simp, grind =] lemma dataXi_apply {m : ℕ} (u y : ℕ → Fin m → ℝ) (l N : ℕ)
    (r : (Fin l × Fin m) ⊕ (Fin l × Fin m)) (j : Fin (N - l)) :
    dataXi u y l N r j = extendedStateVec u y l (l + j.1) r := by
  rw [dataXi]; rfl

@[simp, grind =] lemma dataXiPlus_apply {m : ℕ} (u y : ℕ → Fin m → ℝ) (l N : ℕ)
    (r : (Fin l × Fin m) ⊕ (Fin l × Fin m)) (j : Fin (N - l)) :
    dataXiPlus u y l N r j = extendedStateVec u y l (l + 1 + j.1) r := by
  rw [dataXiPlus]; rfl

@[simp, grind =] lemma dataUXi_apply {m : ℕ} (u : ℕ → Fin m → ℝ) (l N : ℕ)
    (i : Fin m) (j : Fin (N - l)) : dataUXi u l N i j = u (l + j.1) i := by
  rw [dataUXi]; rfl

@[simp, grind =] lemma dataYXi_apply {m : ℕ} (y : ℕ → Fin m → ℝ) (l N : ℕ)
    (i : Fin m) (j : Fin (N - l)) : dataYXi y l N i j = y (l + j.1) i := by
  rw [dataYXi]; rfl

/-- Congruence of `dataXi` on trajectories agreeing on `0 ≤ k < N`. -/
theorem dataXi_congr {m : ℕ} {u₁ u₂ y₁ y₂ : ℕ → Fin m → ℝ} {l N : ℕ}
    (hu : ∀ k < N, u₁ k = u₂ k) (hy : ∀ k < N, y₁ k = y₂ k) :
    dataXi u₁ y₁ l N = dataXi u₂ y₂ l N := by
  ext (⟨i, c⟩ | ⟨i, c⟩) j
  · simp only [dataXi_apply, extendedStateVec_l_add_inl, hu (j.1 + i.1) (by omega)]
  · simp only [dataXi_apply, extendedStateVec_l_add_inr, hy (j.1 + i.1) (by omega)]

/-- Congruence of `dataXiPlus` on trajectories agreeing on `0 ≤ k < N`. -/
theorem dataXiPlus_congr {m : ℕ} {u₁ u₂ y₁ y₂ : ℕ → Fin m → ℝ} {l N : ℕ}
    (hu : ∀ k < N, u₁ k = u₂ k) (hy : ∀ k < N, y₁ k = y₂ k) :
    dataXiPlus u₁ y₁ l N = dataXiPlus u₂ y₂ l N := by
  ext (⟨i, c⟩ | ⟨i, c⟩) j
  · simp only [dataXiPlus_apply, show l + 1 + j.1 = l + (j.1 + 1) by omega,
      extendedStateVec_l_add_inl, hu (j.1 + 1 + i.1) (by omega)]
  · simp only [dataXiPlus_apply, show l + 1 + j.1 = l + (j.1 + 1) by omega,
      extendedStateVec_l_add_inr, hy (j.1 + 1 + i.1) (by omega)]

end ExtendedStateAndData

/-! ### Section 4: ARX Difference-Operator Realization and State Reconstruction -/

section ARXRealization

/-- Coefficient matrices of a lag-`l` difference-operator (ARX) realization:
`y_k = D u_k + ∑_{i=0}^{l-1} (B_i u_{k - l + i} - A_i y_{k - l + i})`. -/
@[ext]
structure ARXCoefficients (m l : ℕ) where
  /-- Autoregressive output feedback matrices `A_1, ..., A_l` indexed by `i : Fin l`. -/
  coeffA : Fin l → Matrix (Fin m) (Fin m) ℝ
  /-- Moving-average input matrices `B_1, ..., B_l` indexed by `i : Fin l`. -/
  coeffB : Fin l → Matrix (Fin m) (Fin m) ℝ
  /-- Direct feedthrough matrix `D`. -/
  coeffD : Matrix (Fin m) (Fin m) ℝ

/-- Output generated at step `k` by an `ARXCoefficients m l` model with zero-padded history. -/
def arxOutputMap {m l : ℕ} (arx : ARXCoefficients m l) (u y : ℕ → Fin m → ℝ)
    (k : ℕ) : Fin m → ℝ :=
  arx.coeffD *ᵥ u k +
    ∑ i : Fin l, (arx.coeffB i *ᵥ laggedSlice u l k i - arx.coeffA i *ᵥ laggedSlice y l k i)

theorem arxOutputMap_def {m l : ℕ} (arx : ARXCoefficients m l) (u y : ℕ → Fin m → ℝ) (k : ℕ) :
    arxOutputMap arx u y k = arx.coeffD *ᵥ u k +
      ∑ i : Fin l,
        (arx.coeffB i *ᵥ laggedSlice u l k i - arx.coeffA i *ᵥ laggedSlice y l k i) := by
  show arxOutputMap arx u y k = _; rw [arxOutputMap]

@[simp, grind =] lemma arxOutputMap_add {m l : ℕ} (arx : ARXCoefficients m l)
    (u y : ℕ → Fin m → ℝ) (k : ℕ) : arxOutputMap arx u y (k + l) = arx.coeffD *ᵥ u (k + l) +
      ∑ i : Fin l, (arx.coeffB i *ᵥ u (k + i.1) - arx.coeffA i *ᵥ y (k + i.1)) := by
  rw [arxOutputMap_def arx]; simp

theorem arxOutputMap_of_le {m l : ℕ} (arx : ARXCoefficients m l) (u y : ℕ → Fin m → ℝ)
    {k : ℕ} (hk : l ≤ k) : arxOutputMap arx u y k = arx.coeffD *ᵥ u k +
      ∑ i : Fin l,
        (arx.coeffB i *ᵥ u (k - l + i.1) - arx.coeffA i *ᵥ y (k - l + i.1)) := by
  rw [arxOutputMap_def arx]; simp [laggedSlice_of_le _ hk]

theorem arxOutputMap_eq_zeroPad {m l : ℕ} (arx : ARXCoefficients m l) (u y : ℕ → Fin m → ℝ)
    (k : ℕ) : arxOutputMap arx u y k = arx.coeffD *ᵥ zeroPadSeq u k +
      ∑ i : Fin l, (arx.coeffB i *ᵥ zeroPadSeq u ((k : ℤ) - l + i.1) -
        arx.coeffA i *ᵥ zeroPadSeq y ((k : ℤ) - l + i.1)) := by
  rw [arxOutputMap_def arx, zeroPadSeq_ofNat]
  exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by
    rw [laggedSlice_eq_zeroPadSeq u l k i, laggedSlice_eq_zeroPadSeq y l k i])

private theorem exists_leftInv_of_rank_eq_card {p n : ℕ}
    (O : Matrix (Fin p) (Fin n) ℝ) (hrank : O.rank = n) :
    ∃ L : Matrix (Fin n) (Fin p) ℝ, L * O = 1 := by
  have hinj : Function.Injective O.mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective O).mp (by simpa using hrank)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective O.mulVecLin
    (LinearMap.ker_eq_bot.mpr hinj)
  let L : Matrix (Fin n) (Fin p) ℝ := Matrix.of fun i q ↦ g (Pi.single q 1) i
  have hL : ∀ w : Fin p → ℝ, L *ᵥ w = g w := fun w ↦ by
    have hw : w = ∑ q : Fin p, w q • Pi.single q (1 : ℝ) := by ext q'; simp [Pi.single_apply]
    conv_rhs => rw [hw, map_sum]
    ext i; simp [L, Matrix.mulVec, dotProduct, mul_comm]
  refine ⟨L, Matrix.ext fun i j ↦ ?_⟩
  have hcol : (L * O) i j = (L *ᵥ (O *ᵥ Pi.single j (1 : ℝ))) i := by
    rw [Matrix.mulVec_mulVec]; simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hcol, hL]
  simpa [Pi.single_apply, Matrix.one_apply] using
    congrFun (LinearMap.congr_fun hg (Pi.single j (1 : ℝ))) i

private theorem zeroPadSeq_eq_controlTrajectory {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) (hx0 : x 0 = 0)
    {K : ℕ} (hx : ∀ t < K, x (t + 1) = A *ᵥ x t + B *ᵥ u t)
    (t₀ : ℤ) (s : ℕ) (hs : t₀ + s ≤ (K : ℤ)) :
    zeroPadSeq x (t₀ + s) =
      Matrix.controlTrajectory A B (zeroPadSeq x t₀) (fun j ↦ zeroPadSeq u (t₀ + j)) s := by
  have hstep : ∀ t : ℤ, t < (K : ℤ) →
      zeroPadSeq x (t + 1) = A *ᵥ zeroPadSeq x t + B *ᵥ zeroPadSeq u t := fun t ht ↦ by
    rcases lt_trichotomy t (-1 : ℤ) with ht1 | rfl | ht0
    · rw [zeroPadSeq_of_neg x (by omega), zeroPadSeq_of_neg x (by omega),
        zeroPadSeq_of_neg u (by omega), mulVec_zero, mulVec_zero, add_zero]
    · have h0 : (-1 : ℤ) + 1 = (0 : ℕ) := by omega
      rw [h0, zeroPadSeq_ofNat, zeroPadSeq_of_neg x (by omega),
        zeroPadSeq_of_neg u (by omega), mulVec_zero, mulVec_zero, add_zero, hx0]
    · rw [show t + 1 = ((t.toNat + 1 : ℕ) : ℤ) by omega, zeroPadSeq_ofNat,
        zeroPadSeq_of_nonneg x (by omega), zeroPadSeq_of_nonneg u (by omega)]
      exact hx t.toNat (by omega)
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, hstep (t₀ + s) (by omega), ih (by omega),
      Matrix.controlTrajectory_succ]

/-- Causal finite-horizon ARX realization and state reconstruction when `IsLagUpperBound A C l`. -/
theorem exists_arxCoefficients_causal_of_isLagUpperBound {n m l : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (D : Matrix (Fin m) (Fin m) ℝ)
    (hlag : IsLagUpperBound A C l) :
    ∃ (arx : ARXCoefficients m l)
      (M : Matrix (Fin n) ((Fin l × Fin m) ⊕ (Fin l × Fin m)) ℝ),
      arx.coeffD = D ∧
      ∀ (K : ℕ) (x : ℕ → Fin n → ℝ) (u y : ℕ → Fin m → ℝ),
        x 0 = 0 → (∀ t < K, x (t + 1) = A *ᵥ x t + B *ᵥ u t) →
        (∀ t < K, y t = C *ᵥ x t + D *ᵥ u t) →
        (∀ k ≤ K, x k = M *ᵥ extendedStateVec u y l k) ∧
        (∀ k ≤ K, y k = C *ᵥ x k + D *ᵥ u k → y k = arxOutputMap arx u y k) := by
  let e : Fin l × Fin m ≃ Fin (l * m) := finProdFinEquiv
  let Oflat : Matrix (Fin (l * m)) (Fin n) ℝ := (observabilityBlockMat A C l).submatrix e.symm id
  have hsub : observabilityBlockMat A C l = Oflat.submatrix e id := by ext p j; simp [Oflat]
  have hOflat_rank : Oflat.rank = n := by
    have h1 := Matrix.rank_submatrix_le (observabilityBlockMat A C l) e.symm id
    have h2 : (observabilityBlockMat A C l).rank ≤ Oflat.rank := by
      rw [hsub]; exact Matrix.rank_submatrix_le Oflat e id
    exact (le_antisymm h1 h2).trans hlag.2
  obtain ⟨Lflat, hLflat⟩ := exists_leftInv_of_rank_eq_card Oflat hOflat_rank
  let L : Matrix (Fin n) (Fin l × Fin m) ℝ := Lflat.submatrix id e
  have hLO : L * observabilityBlockMat A C l = 1 := by
    rw [hsub]; ext i j; simp [L, Matrix.mul_apply, ← Equiv.sum_comp e, ← hLflat]
  let Tblk : Matrix (Fin l × Fin m) (Fin l × Fin m) ℝ := Matrix.impulseToeplitz A B C D l
  let Cblk : Matrix (Fin n) (Fin l × Fin m) ℝ :=
    Matrix.of fun i q ↦ (A ^ (l - 1 - q.1.1) * B) i q.2
  let Mu : Matrix (Fin n) (Fin l × Fin m) ℝ := Cblk - A ^ l * L * Tblk
  let My : Matrix (Fin n) (Fin l × Fin m) ℝ := A ^ l * L
  let M : Matrix (Fin n) ((Fin l × Fin m) ⊕ (Fin l × Fin m)) ℝ := Matrix.fromCols Mu My
  let arx : ARXCoefficients m l :=
    { coeffA := fun i ↦ Matrix.of fun r c ↦ -(C * My) r (i, c)
      coeffB := fun i ↦ Matrix.of fun r c ↦ (C * Mu) r (i, c)
      coeffD := D }
  refine ⟨arx, M, rfl, fun K x u y hx0 hx hy ↦ ?_⟩
  have hx_state : ∀ k ≤ K, x k = M *ᵥ extendedStateVec u y l k := fun k hk ↦ by
    let t₀ : ℤ := (k : ℤ) - l
    let uWin : Fin l × Fin m → ℝ := fun p ↦ zeroPadSeq u (t₀ + p.1.1) p.2
    let yWin : Fin l × Fin m → ℝ := fun p ↦ zeroPadSeq y (t₀ + p.1.1) p.2
    have hyZ_eq : ∀ t : ℤ, t < (k : ℤ) →
        zeroPadSeq y t = C *ᵥ zeroPadSeq x t + D *ᵥ zeroPadSeq u t := fun t ht ↦ by
      by_cases ht0 : 0 ≤ t
      · rw [zeroPadSeq_of_nonneg y ht0, zeroPadSeq_of_nonneg x ht0, zeroPadSeq_of_nonneg u ht0]
        exact hy t.toNat (by omega)
      · rw [zeroPadSeq_of_neg y (by omega), zeroPadSeq_of_neg x (by omega),
          zeroPadSeq_of_neg u (by omega), mulVec_zero, mulVec_zero, add_zero]
    have hyWin_eq : yWin = observabilityBlockMat A C l *ᵥ zeroPadSeq x t₀ + Tblk *ᵥ uWin := by
      have hst : yWin = Matrix.stackTraj (fun i : Fin l ↦
          Matrix.ltiOutput A B C D (zeroPadSeq x t₀) (fun j ↦ zeroPadSeq u (t₀ + j)) i.1) := by
        ext ⟨i, c⟩
        simp only [yWin, Matrix.stackTraj_apply, Matrix.ltiOutput_apply]
        rw [← zeroPadSeq_eq_controlTrajectory A B x u hx0 hx t₀ i.1 (by omega),
          hyZ_eq (t₀ + i.1) (by omega)]
      have huSt : Matrix.stackTraj (fun k : Fin l ↦ zeroPadSeq u (t₀ + (k.1 : ℤ))) = uWin := by
        ext ⟨i, c⟩; simp [uWin, Matrix.stackTraj_apply]
      rw [hst, Matrix.stackTraj_ltiOutput_eq, huSt]
      rfl
    have hx_t0 : zeroPadSeq x t₀ = L *ᵥ yWin - (L * Tblk) *ᵥ uWin := by
      have h1 : L *ᵥ yWin = zeroPadSeq x t₀ + (L * Tblk) *ᵥ uWin := by
        rw [hyWin_eq, mulVec_add, mulVec_mulVec, hLO, Matrix.one_mulVec, mulVec_mulVec]
      exact eq_sub_of_add_eq h1.symm
    have hCblk : Cblk *ᵥ uWin =
        ∑ j ∈ Finset.range l, (A ^ (l - 1 - j) * B) *ᵥ zeroPadSeq u (t₀ + j) := by
      ext r; simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Cblk, uWin,
        Finset.sum_apply, ← Fin.sum_univ_eq_sum_range]
    have hxk_eq : x k = Mu *ᵥ uWin + My *ᵥ yWin := by
      have hk_roll := zeroPadSeq_eq_controlTrajectory A B x u hx0 hx t₀ l (by omega)
      rw [show t₀ + l = (k : ℤ) by omega, zeroPadSeq_ofNat,
        Matrix.controlTrajectory_eq_pow_add_sum, ← hCblk, hx_t0, mulVec_sub,
        mulVec_mulVec, mulVec_mulVec] at hk_roll
      rw [hk_roll, sub_mulVec, ← Matrix.mul_assoc (A ^ l) L Tblk]
      change My *ᵥ yWin - (A ^ l * L * Tblk) *ᵥ uWin + Cblk *ᵥ uWin =
        Cblk *ᵥ uWin - (A ^ l * L * Tblk) *ᵥ uWin + My *ᵥ yWin
      abel
    have hM_eq : M *ᵥ extendedStateVec u y l k = Mu *ᵥ uWin + My *ᵥ yWin := by
      rw [show uWin = fun p ↦ extendedStateVec u y l k (Sum.inl p) from
          funext fun ⟨i, c⟩ ↦ congrFun (laggedSlice_eq_zeroPadSeq u l k i).symm c,
        show yWin = fun p ↦ extendedStateVec u y l k (Sum.inr p) from
          funext fun ⟨i, c⟩ ↦ congrFun (laggedSlice_eq_zeroPadSeq y l k i).symm c]
      ext r; simp [M, Matrix.mulVec, dotProduct, Matrix.fromCols]
    exact hxk_eq.trans hM_eq.symm
  refine ⟨hx_state, fun k hk hyk ↦ ?_⟩
  rw [hyk, hx_state k hk, arxOutputMap_def]
  let uLag : Fin l × Fin m → ℝ := fun p ↦ laggedSlice u l k p.1 p.2
  let yLag : Fin l × Fin m → ℝ := fun p ↦ laggedSlice y l k p.1 p.2
  have hMu : (C * Mu) *ᵥ uLag = ∑ i : Fin l, arx.coeffB i *ᵥ laggedSlice u l k i := by
    ext r; simp [arx, uLag, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply]
  have hMy : (C * My) *ᵥ yLag = -∑ i : Fin l, arx.coeffA i *ᵥ laggedSlice y l k i := by
    ext r; simp [arx, yLag, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply,
      Finset.sum_neg_distrib]
  have hM_split : M *ᵥ extendedStateVec u y l k = Mu *ᵥ uLag + My *ᵥ yLag := by
    ext r; simp [M, uLag, yLag, Matrix.mulVec, dotProduct, Matrix.fromCols, extendedStateVec]
  rw [hM_split, mulVec_add, mulVec_mulVec, mulVec_mulVec, hMu, hMy, Finset.sum_sub_distrib]; abel

/-- ARX difference-operator realization and state reconstruction along every zero-initial-state
trajectory `(x, u, y)` when `IsLagUpperBound A C l` (holding both at shifted times `k + l` and
for all `k : ℕ` with zero-padded negative-time history). -/
theorem exists_arxCoefficients_of_isLagUpperBound {n m l : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) (D : Matrix (Fin m) (Fin m) ℝ)
    (hlag : IsLagUpperBound A C l) :
    ∃ (arx : ARXCoefficients m l) (M : Matrix (Fin n) ((Fin l × Fin m) ⊕ (Fin l × Fin m)) ℝ),
      arx.coeffD = D ∧
      ∀ (x : ℕ → Fin n → ℝ) (u y : ℕ → Fin m → ℝ),
        x 0 = 0 → (∀ k, x (k + 1) = A *ᵥ x k + B *ᵥ u k) → (∀ k, y k = C *ᵥ x k + D *ᵥ u k) →
        (∀ k, x (k + l) = M *ᵥ extendedStateVec u y l (k + l) ∧
          y (k + l) = arxOutputMap arx u y (k + l)) ∧
        (∀ k, x k = M *ᵥ extendedStateVec u y l k ∧ y k = arxOutputMap arx u y k) := by
  obtain ⟨arx, M, hD, hcausal⟩ := exists_arxCoefficients_causal_of_isLagUpperBound A B C D hlag
  refine ⟨arx, M, hD, fun x u y hx0 hx hy ↦ ?_⟩
  have hall : ∀ k, x k = M *ᵥ extendedStateVec u y l k ∧ y k = arxOutputMap arx u y k := fun k ↦
    ⟨(hcausal k x u y hx0 (fun t _ ↦ hx t) (fun t _ ↦ hy t)).1 k le_rfl,
     (hcausal k x u y hx0 (fun t _ ↦ hx t) (fun t _ ↦ hy t)).2 k le_rfl (hy k)⟩
  exact ⟨fun k ↦ hall (k + l), hall⟩

end ARXRealization

/-! ### Section 5: Willems' Fundamental Lemma for State-Input Data -/

section WillemsFundamentalLemma

/-- State trajectory data matrix `X_Ξ = [x_l  x_{l+1}  ...  x_{N-1}]`. -/
def dataStateXi {n : ℕ} (x : ℕ → Fin n → ℝ) (l N : ℕ) : Matrix (Fin n) (Fin (N - l)) ℝ :=
  Matrix.of fun i j ↦ x (l + j.1) i

@[simp, grind =] lemma dataStateXi_apply {n : ℕ} (x : ℕ → Fin n → ℝ) (l N : ℕ)
    (i : Fin n) (j : Fin (N - l)) : dataStateXi x l N i j = x (l + j.1) i := by
  rw [dataStateXi]; rfl

/-- Stacked state-input data matrix `[X_Ξ ; U_Ξ]` of size `(n + m) × (N - l)`. -/
def dataStateInput {n m : ℕ} (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) (l N : ℕ) :
    Matrix (Fin n ⊕ Fin m) (Fin (N - l)) ℝ :=
  Matrix.fromRows (dataStateXi x l N) (dataUXi u l N)

theorem dataStateInput_def {n m : ℕ} (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) (l N : ℕ) :
    dataStateInput x u l N = Matrix.fromRows (dataStateXi x l N) (dataUXi u l N) := by
  rw [dataStateInput]

@[simp, grind =] lemma dataStateInput_apply_inl {n m : ℕ} (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ)
    (l N : ℕ) (i : Fin n) (j : Fin (N - l)) :
    dataStateInput x u l N (Sum.inl i) j = x (l + j.1) i := by rw [dataStateInput_def]; rfl

@[simp, grind =] lemma dataStateInput_apply_inr {n m : ℕ} (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ)
    (l N : ℕ) (i : Fin m) (j : Fin (N - l)) :
    dataStateInput x u l N (Sum.inr i) j = u (l + j.1) i := by rw [dataStateInput_def]; rfl

/-- Factorization `X_Ξ = M * Ξ` from state reconstruction. -/
theorem dataStateXi_eq_mul_dataXi {n m l N : ℕ}
    (M : Matrix (Fin n) ((Fin l × Fin m) ⊕ (Fin l × Fin m)) ℝ)
    (x : ℕ → Fin n → ℝ) (u y : ℕ → Fin m → ℝ)
    (hx : ∀ j : Fin (N - l), x (l + j.1) = M *ᵥ extendedStateVec u y l (l + j.1)) :
    dataStateXi x l N = M * dataXi u y l N := by
  ext i j; rw [dataStateXi_apply, hx j, Matrix.mul_apply, Matrix.mulVec, dotProduct]; rfl

/-- Shifted factorization `X_{Ξ+} = M * Ξ_+` from state reconstruction. -/
theorem dataStateXi_succ_eq_mul_dataXiPlus {n m l N : ℕ}
    (M : Matrix (Fin n) ((Fin l × Fin m) ⊕ (Fin l × Fin m)) ℝ)
    (x : ℕ → Fin n → ℝ) (u y : ℕ → Fin m → ℝ)
    (hx : ∀ j : Fin (N - l), x (l + 1 + j.1) = M *ᵥ extendedStateVec u y l (l + 1 + j.1)) :
    dataStateXi (fun k ↦ x (k + 1)) l N = M * dataXiPlus u y l N := by
  ext i j
  rw [dataStateXi_apply, show l + j.1 + 1 = l + 1 + j.1 by omega, hx j,
    Matrix.mul_apply, Matrix.mulVec, dotProduct]; rfl

private lemma sum_range_succ_sum_range_sub (n : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ s ∈ Finset.range (n + 1), ∑ r ∈ Finset.range s, f r (s - 1 - r)) =
      ∑ r ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n - r), f r k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    conv_rhs => rw [Finset.sum_range_succ, Nat.sub_self, Finset.sum_range_zero, add_zero]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrn : r < n + 1 := Finset.mem_range.mp hr
    rw [show n + 1 - r = (n - r) + 1 by omega, Finset.sum_range_succ,
      show (n + 1) - 1 - r = n - r by omega]

private lemma rollout_add_eq {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x : ℕ → Fin n → ℝ) (u : ℕ → Fin m → ℝ) {N : ℕ}
    (hx : ∀ k, k + 1 < N → x (k + 1) = A *ᵥ x k + B *ᵥ u k) (t₀ s : ℕ) (hs : t₀ + s < N) :
    x (t₀ + s) = A ^ s *ᵥ x t₀ + ∑ r ∈ Finset.range s, (A ^ (s - 1 - r) * B) *ᵥ u (t₀ + r) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [← add_assoc, hx (t₀ + s) (by omega), ih (by omega), mulVec_add, mulVec_mulVec, ← pow_succ',
      Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mul, add_assoc,
      show A *ᵥ ∑ r ∈ Finset.range s, (A ^ (s - 1 - r) * B) *ᵥ u (t₀ + r) =
        ∑ r ∈ Finset.range s, A *ᵥ ((A ^ (s - 1 - r) * B) *ᵥ u (t₀ + r)) from
          map_sum A.mulVecLin _ _]
    congr 2; refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrs : r < s := Finset.mem_range.mp hr
    rw [mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ', show s - r = s - 1 - r + 1 by omega]

/-- Left-nullspace triviality of `[X_Ξ ; U_Ξ]` under controllability of `(A, B)` and
persistency of excitation of `u` of order `n + l + 1`. -/
theorem vecMul_fromRows_dataStateXi_dataUXi_eq_zero {n m l N : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {x : ℕ → Fin n → ℝ}
    {u : ℕ → Fin m → ℝ} (hCtrl : Matrix.IsControllable A B)
    (hx : ∀ k, k + 1 < N → x (k + 1) = A *ᵥ x k + B *ᵥ u k) (hN : n + l + 1 ≤ N)
    (hPE : IsPersistentlyExciting u N (n + l + 1)) (ξ : Fin n → ℝ) (η : Fin m → ℝ)
    (hzero : ξ ᵥ* dataStateXi x l N + η ᵥ* dataUXi u l N = 0) : ξ = 0 ∧ η = 0 := by
  have hcol : ∀ t : ℕ, l ≤ t → t < N → ξ ⬝ᵥ x t + η ⬝ᵥ u t = 0 := fun t hlt htN ↦ by
    simpa [vecMul, dotProduct, show l + (t - l) = t by omega] using congrFun hzero ⟨t - l, by omega⟩
  let c : ℕ → ℝ := fun s ↦ A.charpoly.coeff s
  have hchar : ∑ s ∈ Finset.range (n + 1), c s • A ^ s = 0 := by
    have h := Matrix.aeval_self_charpoly A
    rwa [Polynomial.aeval_eq_sum_range, A.charpoly_natDegree_eq_dim, Fintype.card_fin] at h
  have hcn : c n = 1 := by
    have h := A.charpoly_monic.leadingCoeff
    rwa [Polynomial.leadingCoeff, A.charpoly_natDegree_eq_dim, Fintype.card_fin] at h
  let vBlk : ℕ → Fin m → ℝ := fun r ↦
    c r • η + ∑ k ∈ Finset.range (n - r), c (r + 1 + k) • (ξ ᵥ* (A ^ k * B))
  have hvBlk_sum : ∀ j : Fin (N + 1 - (n + l + 1)),
      (∑ r ∈ Finset.range (n + 1), vBlk r ⬝ᵥ u (l + j.1 + r)) = 0 := fun j ↦ by
    have hs_eq : ∀ s ∈ Finset.range (n + 1), c s * ((ξ ᵥ* A ^ s) ⬝ᵥ x (l + j.1)) +
        (∑ r ∈ Finset.range s, c s * ((ξ ᵥ* (A ^ (s - 1 - r) * B)) ⬝ᵥ u (l + j.1 + r))) +
        c s * (η ⬝ᵥ u (l + j.1 + s)) = 0 := fun s hs ↦ by
      have hsn : s < n + 1 := Finset.mem_range.mp hs
      have hcs := hcol (l + j.1 + s) (by omega) (by omega)
      rw [rollout_add_eq A B x u hx (l + j.1) s (by omega), dotProduct_add, dotProduct_sum,
        dotProduct_mulVec, Finset.sum_congr rfl fun r _ ↦ dotProduct_mulVec _ _ _] at hcs
      have hmul := congrArg (c s * ·) hcs
      rwa [mul_zero, mul_add, mul_add, Finset.mul_sum] at hmul
    have htot := Finset.sum_eq_zero hs_eq
    simp only [Finset.sum_add_distrib] at htot
    have hchar_term : (∑ s ∈ Finset.range (n + 1), c s * ((ξ ᵥ* A ^ s) ⬝ᵥ x (l + j.1))) = 0 := by
      rw [show (∑ s ∈ Finset.range (n + 1), c s * ((ξ ᵥ* A ^ s) ⬝ᵥ x (l + j.1))) =
          (ξ ᵥ* ∑ s ∈ Finset.range (n + 1), c s • A ^ s) ⬝ᵥ x (l + j.1) from by
        rw [vecMul_sum, sum_dotProduct]
        exact Finset.sum_congr rfl fun s _ ↦ by rw [vecMul_smul, smul_dotProduct, smul_eq_mul],
        hchar, vecMul_zero, zero_dotProduct]
    have hswap : (∑ s ∈ Finset.range (n + 1), ∑ r ∈ Finset.range s,
        c s * ((ξ ᵥ* (A ^ (s - 1 - r) * B)) ⬝ᵥ u (l + j.1 + r))) =
        ∑ r ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n - r),
          c (r + 1 + k) * ((ξ ᵥ* (A ^ k * B)) ⬝ᵥ u (l + j.1 + r)) := by
      rw [← sum_range_succ_sum_range_sub n
        (fun r k ↦ c (r + 1 + k) * ((ξ ᵥ* (A ^ k * B)) ⬝ᵥ u (l + j.1 + r)))]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r hr ↦ ?_
      have hrs : r < s := Finset.mem_range.mp hr
      rw [show r + 1 + (s - 1 - r) = s by omega]
    rw [hchar_term, zero_add, hswap, ← Finset.sum_add_distrib] at htot
    rw [← htot]
    exact Finset.sum_congr rfl fun r _ ↦ by
      simp [vBlk, add_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul, add_comm]
  let v : Fin (n + l + 1) × Fin m → ℝ := fun p ↦ if l ≤ p.1.1 then vBlk (p.1.1 - l) p.2 else 0
  have hv_zero : v ᵥ* blockHankelMat u N (n + l + 1) = 0 := by
    ext j
    simp only [vecMul, dotProduct, Fintype.sum_prod_type, blockHankelMat_apply, Pi.zero_apply]
    have hsplit : (∑ t : Fin (n + l + 1), ∑ d : Fin m, v (t, d) * u (t.1 + j.1) d) =
        ∑ r : Fin (n + 1), vBlk r.1 ⬝ᵥ u (l + j.1 + r.1) := by
      have hcast : l + (n + 1) = n + l + 1 := by omega
      rw [← Fin.sum_congr' _ hcast, Fin.sum_univ_add,
        Finset.sum_eq_zero (fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [v]), zero_add]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
      simp only [v, show l ≤ (Fin.cast hcast (Fin.natAdd l r)).1 by simp, ↓reduceIte,
        show (Fin.cast hcast (Fin.natAdd l r)).1 - l = r.1 by simp,
        show (Fin.cast hcast (Fin.natAdd l r)).1 + j.1 = l + j.1 + r.1 by simp; omega]
    rw [hsplit, Fin.sum_univ_eq_sum_range (fun r ↦ vBlk r ⬝ᵥ u (l + j.1 + r)) (n + 1)]
    exact hvBlk_sum j
  have hv0 : v = 0 := vecMul_eq_zero_of_isPersistentlyExciting hPE v hv_zero
  have hvBlk0 : ∀ r ≤ n, vBlk r = 0 := fun r hr ↦ by
    ext d; have hrd := congrFun hv0 (⟨l + r, by omega⟩, d)
    change (if l ≤ l + r then vBlk (l + r - l) d else 0) = 0 at hrd
    simpa [show l ≤ l + r by omega, show l + r - l = r by omega] using hrd
  have heta : η = 0 := by simpa [vBlk, hcn] using hvBlk0 n le_rfl
  have hxi_pow : ∀ k < n, ξ ᵥ* (A ^ k * B) = 0 := fun k hk ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      have hvr := hvBlk0 (n - 1 - k) (by omega)
      dsimp only [vBlk] at hvr
      rw [heta, smul_zero, zero_add, show n - (n - 1 - k) = k + 1 by omega,
        Finset.sum_range_succ, Finset.sum_eq_zero (fun t ht ↦ by
          rw [ih t (Finset.mem_range.mp ht) (lt_trans (Finset.mem_range.mp ht) hk), smul_zero]),
        zero_add, show n - 1 - k + 1 + k = n by omega, hcn, one_smul] at hvr
      exact hvr
  have hxi : ξ = 0 := by
    have htop : reachableSubmoduleUpTo A B n = ⊤ := by
      have h := (Matrix.isControllable_iff_reachableSubmoduleUpTo_card (A := A) (B := B)).mp hCtrl
      simpa using h
    obtain ⟨u₀, hu₀⟩ := Matrix.mem_reachableSubmoduleUpTo_iff_exists_control.mp
      (htop ▸ Submodule.mem_top : ξ ∈ reachableSubmoduleUpTo A B n)
    rw [Matrix.controlTrajectory_eq_pow_add_sum, Matrix.mulVec_zero, zero_add] at hu₀
    refine dotProduct_self_eq_zero.mp ?_
    conv_lhs => rhs; rw [← hu₀]
    rw [dotProduct_sum]
    exact Finset.sum_eq_zero fun k hk ↦ by
      have hk' : k < n := Finset.mem_range.mp hk
      rw [dotProduct_mulVec, hxi_pow (n - 1 - k) (by omega), zero_dotProduct]
  exact ⟨hxi, heta⟩

/-- Finite-horizon Willems' Fundamental Lemma: `[X_Ξ ; U_Ξ]` has full row rank `n + m`. -/
theorem rank_dataStateInput_eq_of_lt {n m l N : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ}
    {x : ℕ → Fin n → ℝ} {u : ℕ → Fin m → ℝ}
    (hCtrl : Matrix.IsControllable A B)
    (hx : ∀ k, k + 1 < N → x (k + 1) = A *ᵥ x k + B *ᵥ u k)
    (hN : n + l + 1 ≤ N) (hPE : IsPersistentlyExciting u N (n + l + 1)) :
    Matrix.rank (dataStateInput x u l N) = n + m := by
  have hinj : Function.Injective (dataStateInput x u l N).vecMul := by
    rw [← Matrix.coe_vecMulLinear, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have hzero : (fun i ↦ w (Sum.inl i)) ᵥ* dataStateXi x l N +
        (fun i ↦ w (Sum.inr i)) ᵥ* dataUXi u l N = 0 := by
      ext j
      simpa [dataStateInput, Matrix.vecMulLinear_apply, vecMul, dotProduct,
        Fintype.sum_sum_type] using congrFun hw j
    obtain ⟨hξ, hη⟩ := vecMul_fromRows_dataStateXi_dataUXi_eq_zero hCtrl hx hN hPE _ _ hzero
    ext (i | i)
    · exact congrFun hξ i
    · exact congrFun hη i
  exact ((Matrix.rank_eq_card_iff_vecMul_injective _).mpr hinj).trans (by simp)

/-- **Willems' Fundamental Lemma**: if `(A, B)` is controllable, `n + l + 1 ≤ N`, and `u` is
persistently exciting of order `n + l + 1`, then `[X_Ξ ; U_Ξ]` has full row rank `n + m`. -/
theorem rank_dataStateInput_eq {n m l N : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {x : ℕ → Fin n → ℝ}
    {u : ℕ → Fin m → ℝ} (hCtrl : Matrix.IsControllable A B)
    (hx : ∀ k, x (k + 1) = A *ᵥ x k + B *ᵥ u k) (hN : n + l + 1 ≤ N)
    (hPE : IsPersistentlyExciting u N (n + l + 1)) :
    Matrix.rank (dataStateInput x u l N) = n + m :=
  rank_dataStateInput_eq_of_lt hCtrl (fun k _ ↦ hx k) hN hPE

/-- Full row rank of `Matrix.fromRows (dataStateXi x l N) (dataUXi u l N)`. -/
theorem rank_fromRows_dataStateXi_dataUXi_eq {n m l N : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {x : ℕ → Fin n → ℝ}
    {u : ℕ → Fin m → ℝ} (hCtrl : Matrix.IsControllable A B)
    (hx : ∀ k, x (k + 1) = A *ᵥ x k + B *ᵥ u k) (hN : n + l + 1 ≤ N)
    (hPE : IsPersistentlyExciting u N (n + l + 1)) :
    Matrix.rank (Matrix.fromRows (dataStateXi x l N) (dataUXi u l N)) = n + m :=
  rank_dataStateInput_eq hCtrl hx hN hPE

/-- Injectivity of `vecMul` by `dataStateInput x u l N`. -/
theorem injective_vecMul_dataStateInput {n m l N : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {x : ℕ → Fin n → ℝ}
    {u : ℕ → Fin m → ℝ} (hCtrl : Matrix.IsControllable A B)
    (hx : ∀ k, x (k + 1) = A *ᵥ x k + B *ᵥ u k) (hN : n + l + 1 ≤ N)
    (hPE : IsPersistentlyExciting u N (n + l + 1)) :
    Function.Injective (dataStateInput x u l N).vecMul :=
  (Matrix.rank_eq_card_iff_vecMul_injective _).mp
    ((rank_dataStateInput_eq hCtrl hx hN hPE).trans (by simp))

/-- Injectivity of `mulVec` by the transpose `(dataStateInput x u l N)ᵀ`. -/
theorem injective_mulVec_transpose_dataStateInput {n m l N : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {x : ℕ → Fin n → ℝ}
    {u : ℕ → Fin m → ℝ} (hCtrl : Matrix.IsControllable A B)
    (hx : ∀ k, x (k + 1) = A *ᵥ x k + B *ᵥ u k) (hN : n + l + 1 ≤ N)
    (hPE : IsPersistentlyExciting u N (n + l + 1)) :
    Function.Injective (dataStateInput x u l N)ᵀ.mulVec := fun v₁ v₂ h ↦
  injective_vecMul_dataStateInput hCtrl hx hN hPE (by
    change v₁ ᵥ* dataStateInput x u l N = v₂ ᵥ* dataStateInput x u l N
    rwa [← Matrix.mulVec_transpose, ← Matrix.mulVec_transpose])

/-- Left-nullspace triviality `v ᵥ* dataStateInput x u l N = 0 → v = 0`. -/
theorem vecMul_dataStateInput_eq_zero {n m l N : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {x : ℕ → Fin n → ℝ}
    {u : ℕ → Fin m → ℝ} (hCtrl : Matrix.IsControllable A B)
    (hx : ∀ k, x (k + 1) = A *ᵥ x k + B *ᵥ u k) (hN : n + l + 1 ≤ N)
    (hPE : IsPersistentlyExciting u N (n + l + 1))
    (v : Fin n ⊕ Fin m → ℝ) (hv : v ᵥ* dataStateInput x u l N = 0) : v = 0 :=
  injective_vecMul_dataStateInput hCtrl hx hN hPE (hv.trans (zero_vecMul _).symm)

/-- Transpose kernel triviality `(dataStateInput x u l N)ᵀ *ᵥ v = 0 → v = 0`. -/
theorem mulVec_transpose_dataStateInput_eq_zero {n m l N : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {x : ℕ → Fin n → ℝ}
    {u : ℕ → Fin m → ℝ} (hCtrl : Matrix.IsControllable A B)
    (hx : ∀ k, x (k + 1) = A *ᵥ x k + B *ᵥ u k) (hN : n + l + 1 ≤ N)
    (hPE : IsPersistentlyExciting u N (n + l + 1))
    (v : Fin n ⊕ Fin m → ℝ) (hv : (dataStateInput x u l N)ᵀ *ᵥ v = 0) : v = 0 :=
  vecMul_dataStateInput_eq_zero hCtrl hx hN hPE v (by rwa [← Matrix.mulVec_transpose])

end WillemsFundamentalLemma

/-! ### Section 6: Concrete Two-State Benchmark Witnesses -/

section BenchmarkWitnesses

/-- Concrete controllable, observable two-state shift system `(A, B, C, D)` with lag `2`,
ARX coefficients, and impulse input sequence of horizon `9` persistently exciting of order `5`. -/
theorem exists_behavioral_hankel_fin_two_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 1) ℝ)
      (C : Matrix (Fin 1) (Fin 2) ℝ) (D : Matrix (Fin 1) (Fin 1) ℝ)
      (u : ℕ → Fin 1 → ℝ) (arx : ARXCoefficients 1 2),
      Matrix.IsControllable A B ∧ Matrix.IsObservable A C ∧
      ¬ IsLagUpperBound A C 1 ∧ IsLagUpperBound A C 2 ∧ systemLag A C = 2 ∧
      IsPersistentlyExciting u 9 5 ∧
      Matrix.rank (dataStateInput (Matrix.controlTrajectory A B 0 u) u 2 9) = 3 ∧
      (∀ k, C *ᵥ Matrix.controlTrajectory A B 0 u k + D *ᵥ u k =
        arxOutputMap arx u (fun t ↦ C *ᵥ Matrix.controlTrajectory A B 0 u t + D *ᵥ u t) k) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let D : Matrix (Fin 1) (Fin 1) ℝ := 0
  let u : ℕ → Fin 1 → ℝ := fun k _ ↦ if k = 4 then 1 else 0
  have hCtrl : Matrix.IsControllable A B := by
    rw [Matrix.isControllable_iff_reachableSubmoduleUpTo_card, Submodule.eq_top_iff']
    intro z
    rw [Fintype.card_fin, Matrix.mem_reachableSubmoduleUpTo_iff_exists_control]
    refine ⟨fun k _ ↦ if k = 0 then z 0 else z 1, ?_⟩
    rw [Matrix.controlTrajectory_eq_pow_add_sum, Matrix.mulVec_zero, zero_add,
      Finset.sum_range_succ, Finset.sum_range_one]
    ext i; fin_cases i <;> simp [A, B, Matrix.mulVec, Matrix.mul_apply, dotProduct]
  have hLag2 : IsLagUpperBound A C 2 := by
    refine ⟨by decide, ?_⟩
    have hinj : Function.Injective (observabilityBlockMat A C 2).mulVec := fun x₁ x₂ h ↦ by
      ext i; fin_cases i
      · simpa [A, C, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun h (0, 0)
      · simpa [A, C, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
          congrFun h (1, 0)
    exact ((Matrix.rank_eq_card_iff_mulVec_injective _).mpr hinj).trans (Fintype.card_fin 2)
  have hObs : Matrix.IsObservable A C := isObservable_of_isLagUpperBound hLag2
  have hNotLag1 : ¬ IsLagUpperBound A C 1 := by
    rintro ⟨_, hrank⟩
    have hinj : Function.Injective (observabilityBlockMat A C 1).mulVec :=
      (Matrix.rank_eq_card_iff_mulVec_injective _).mp (by simpa using hrank)
    have h1 := congrFun (hinj (by
      ext ⟨i, c⟩; fin_cases i; fin_cases c; simp [A, C, Matrix.mulVec, dotProduct] :
      (observabilityBlockMat A C 1) *ᵥ (Pi.single 1 (1 : ℝ)) =
        (observabilityBlockMat A C 1) *ᵥ 0)) 1
    simp at h1
  have hSysLag : systemLag A C = 2 := by
    refine le_antisymm (systemLag_le_of_isLagUpperBound hLag2) ?_
    have hpos := pos_systemLag_of_isObservable hObs
    by_contra hlt
    exact hNotLag1 (isLagUpperBound_mono (isLagUpperBound_systemLag hObs) (by omega))
  have hPE : IsPersistentlyExciting u 9 5 := by
    rw [isPersistentlyExciting_iff_vecMul_injective u 9 5 (by decide), ← Matrix.coe_vecMulLinear,
      ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv; ext ⟨i, c⟩; fin_cases c
    have hvj := congrFun hv ⟨4 - i.1, by omega⟩
    simp only [Matrix.vecMulLinear_apply, vecMul, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_one, blockHankelMat_apply, u, Pi.zero_apply] at hvj
    rw [Finset.sum_eq_single i] at hvj
    · simpa [show i.1 + (4 - i.1) = 4 by omega] using hvj
    · intro k _ hki; simp [show k.1 + (4 - i.1) ≠ 4 from fun h ↦ hki (Fin.ext (by omega))]
    · exact fun h ↦ False.elim (h (Finset.mem_univ i))
  have hRank := rank_dataStateInput_eq (x := Matrix.controlTrajectory A B 0 u) (u := u)
    (l := 2) (N := 9) hCtrl (fun k ↦ rfl) (by omega) hPE
  obtain ⟨arx, _, _, harx⟩ := exists_arxCoefficients_of_isLagUpperBound A B C D hLag2
  exact ⟨A, B, C, D, u, arx, hCtrl, hObs, hNotLag1, hLag2, hSysLag, hPE, hRank, fun k ↦
    ((harx (Matrix.controlTrajectory A B 0 u) u
      (fun t ↦ C *ᵥ Matrix.controlTrajectory A B 0 u t + D *ᵥ u t)
      rfl (fun _ ↦ rfl) (fun _ ↦ rfl)).2 k).2⟩

end BenchmarkWitnesses

end Papers.arxiv_2603_05239
