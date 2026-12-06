module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karol Bartkiewicz, Patrycja Tulewicz,
   "Context-Verified, Error-Budget-Aware Decomposition Selection for Toffoli Networks",
   arXiv:2606.31791v1, https://arxiv.org/abs/2606.31791v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Measurement.Readout
public import Cslib.Probability.StatisticalDistance
import CslibFrontier.Foundations.Quantum.Measurement.Overlap

/-!
# Core Definitions for Context-Verified Toffoli Decomposition Selection

This module formalizes the quantum-circuit semantics, computational-basis measurement
distributions, observational equivalence (`def:obs`), reachable basis sets and subspaces
(Section 4.1), and decomposition admissibility (`def:adm`) from Bartkiewicz and Tulewicz,
*Context-Verified, Error-Budget-Aware Decomposition Selection for Toffoli Networks*
(`arXiv:2606.31791`, Section 4.4).

We build directly on the canonical quantum circuit and measurement carriers from
`CslibFrontier`: `Cslib.Quantum.Qubits`, `Cslib.Quantum.Gate`, `Cslib.Quantum.PlacedGate`,
`Cslib.Quantum.Circuit`, `Cslib.Quantum.Gate.toffoli`, `Cslib.Quantum.measureProb`, and
`Cslib.Quantum.measureOut`.

## Main definitions

* `Papers.arxiv_2606_31791.readout`, `outputFiber`, `outputProj`: computational-basis
  measurement readout and orthogonal projection `Π_y` onto a designated subset `M` of output qubits.
* `Papers.arxiv_2606_31791.stateOutputProb`, `outputProb`, `outputPMF`: output probabilities
  `Pr_C[y | x] = ‖Π_y U_C |x⟩‖²` and output probability mass functions.
* `Papers.arxiv_2606_31791.ObsEquiv`: observational equivalence `C ≡_R C'` (`def:obs`).
* `Papers.arxiv_2606_31791.IsDiagonalUnitary`, `diagonalUnitary`: diagonal unitaries in the
  computational basis.
* `Papers.arxiv_2606_31791.IsBasisPermGate`, `toffoliGate`: basis-permuting gates and placed
  Toffoli (`CCX`) gates.
* `Papers.arxiv_2606_31791.reachableSubspace`, `exactReachableBasis`: the reachable subspace
  `span {|x⟩ : x ∈ S}` and exact computational-basis support reaching a gate after prefix `V`.
* `Papers.arxiv_2606_31791.Admissible`, `ApproxAdmissible`: repaired subspace-level
  admissibility and its bounded-approximate variant (`def:adm`, Section 4.1 & Section 4.4).
* `Papers.arxiv_2606_31791.AdmissibleLiteral`: the literal basis-state-quantified reading of
  `def:adm` (P)(ii), retained for the formal counterexample in `Soundness.lean`.
-/

public section

namespace Papers.arxiv_2606_31791

open Cslib.Quantum Finset Matrix
open scoped ComplexConjugate Cslib.Probability.PMF

variable {n : ℕ}

/-! ### Computational-basis output measurement on designated qubits -/

/-- Restriction of an `n`-qubit basis bitstring to the designated subset `M` of measured qubits. -/
@[nolint defsWithUnderscore]
def readout (M : Finset (Fin n)) (z : Fin n → Bool) : M → Bool :=
  fun i ↦ z i.1

/-- Coordinate evaluation of `readout`. -/
theorem readout_apply (M : Finset (Fin n)) (z : Fin n → Bool) (i : M) :
    readout M z i = z i.1 := by
  rfl

/-- The set of `n`-qubit computational basis states matching outcome string `y` on qubits `M`. -/
@[nolint defsWithUnderscore]
def outputFiber (M : Finset (Fin n)) (y : M → Bool) : Finset (Fin n → Bool) :=
  univ.filter fun z ↦ readout M z = y

@[simp] theorem mem_outputFiber {M : Finset (Fin n)} {y : M → Bool} {z : Fin n → Bool} :
    z ∈ outputFiber M y ↔ readout M z = y := by
  simp [outputFiber]

/-- The orthogonal projector `Π_y` onto the subspace spanned by basis strings matching `y` on the
measured qubits `M`. -/
@[nolint defsWithUnderscore]
noncomputable def outputProj (M : Finset (Fin n)) (y : M → Bool) : Qubits n →L[ℂ] Qubits n :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ WithLp.toLp 2 fun z ↦ if readout M z = y then ψ.ofLp z else 0
      map_add' := fun ψ φ ↦ by
        ext z
        by_cases hz : readout M z = y <;> simp [hz]
      map_smul' := fun c ψ ↦ by
        ext z
        by_cases hz : readout M z = y <;> simp [hz] }
    1
    (fun ψ ↦ by
      rw [one_mul]
      change ‖WithLp.toLp 2 (fun z : Fin n → Bool ↦
          if readout M z = y then ψ.ofLp z else 0)‖ ≤ ‖ψ‖
      have hsq :
          ‖WithLp.toLp 2 (fun z : Fin n → Bool ↦
              if readout M z = y then ψ.ofLp z else 0)‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_le_sum fun z _ ↦ ?_
        by_cases hz : readout M z = y
        · simp [hz]
        · simp [hz]
      nlinarith [norm_nonneg ψ,
        norm_nonneg (WithLp.toLp 2 (fun z : Fin n → Bool ↦
          if readout M z = y then ψ.ofLp z else 0))])

@[simp] theorem outputProj_apply (M : Finset (Fin n)) (y : M → Bool) (ψ : Qubits n)
    (z : Fin n → Bool) :
    (outputProj M y ψ).ofLp z = if readout M z = y then ψ.ofLp z else 0 := by
  simp [outputProj]

/-- Probability of measuring outcome `y` on the designated qubits `M` in quantum state `ψ`. -/
@[nolint defsWithUnderscore]
noncomputable def stateOutputProb (M : Finset (Fin n)) (ψ : Qubits n) (y : M → Bool) : ℝ :=
  measureProb ψ (outputFiber M y)

/-- `stateOutputProb` is `measureProb` on the output fiber `outputFiber M y`. -/
theorem stateOutputProb_eq_measureProb (M : Finset (Fin n)) (ψ : Qubits n) (y : M → Bool) :
    stateOutputProb M ψ y = measureProb ψ (outputFiber M y) := by
  rfl

/-- `stateOutputProb` coincides with `‖Π_y ψ‖²`, matching `main.tex:531`. -/
theorem norm_outputProj_sq_eq_stateOutputProb (M : Finset (Fin n)) (ψ : Qubits n) (y : M → Bool) :
    ‖outputProj M y ψ‖ ^ 2 = stateOutputProb M ψ y := by
  rw [EuclideanSpace.norm_sq_eq, stateOutputProb, measureProb, outputFiber, Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases hz : readout M z = y <;> simp [hz]

theorem stateOutputProb_nonneg (M : Finset (Fin n)) (ψ : Qubits n) (y : M → Bool) :
    0 ≤ stateOutputProb M ψ y :=
  measureProb_nonneg ψ (outputFiber M y)

/-- Scaling a state by a unit-modulus global phase leaves all output probabilities unchanged. -/
theorem stateOutputProb_smul_of_norm_eq_one (M : Finset (Fin n)) {c : ℂ} (hc : ‖c‖ = 1)
    (ψ : Qubits n) (y : M → Bool) :
    stateOutputProb M (c • ψ) y = stateOutputProb M ψ y := by
  simp [stateOutputProb, measureProb_smul, hc]

/-- Output probability `Pr_C[y | x] = ‖Π_y U_C |x⟩‖²` of circuit `C` on computational-basis input
`x` when measuring qubits `M`. -/
@[nolint defsWithUnderscore]
noncomputable def outputProb (C : Circuit n) (M : Finset (Fin n)) (x : Fin n → Bool)
    (y : M → Bool) : ℝ :=
  stateOutputProb M (C.run x) y

/-- `outputProb` evaluates `stateOutputProb` on the circuit's output state `C.run x`. -/
theorem outputProb_eq_stateOutputProb (C : Circuit n) (M : Finset (Fin n)) (x : Fin n → Bool)
    (y : M → Bool) :
    outputProb C M x y = stateOutputProb M (C.run x) y := by
  rfl

theorem outputProb_eq_norm_outputProj_sq (C : Circuit n) (M : Finset (Fin n)) (x : Fin n → Bool)
    (y : M → Bool) :
    outputProb C M x y = ‖outputProj M y (C.run x)‖ ^ 2 :=
  (norm_outputProj_sq_eq_stateOutputProb M (C.run x) y).symm

theorem outputProb_nonneg (C : Circuit n) (M : Finset (Fin n)) (x : Fin n → Bool)
    (y : M → Bool) :
    0 ≤ outputProb C M x y :=
  stateOutputProb_nonneg M (C.run x) y

/-- The output probability mass function of circuit `C` on basis input `x` over measured qubits
`M`, constructed via `Cslib.Quantum.measureOut`. -/
@[nolint defsWithUnderscore]
noncomputable def outputPMF (C : Circuit n) (M : Finset (Fin n)) (x : Fin n → Bool) :
    PMF (M → Bool) :=
  measureOut (C.run x) (C.norm_run x) (readout M)

/-- Point masses of `outputPMF` equal `ENNReal.ofReal` of `outputProb`. -/
theorem outputPMF_apply (C : Circuit n) (M : Finset (Fin n)) (x : Fin n → Bool)
    (y : M → Bool) :
    outputPMF C M x y = ENNReal.ofReal (outputProb C M x y) := by
  simpa [outputPMF, outputProb, stateOutputProb, outputFiber] using
    measureOut_eq_ofReal_measureProb (C.run x) (C.norm_run x) (readout M) y

/-- Total variation distance between two readout distributions is bounded by the Euclidean
distance between the underlying unit states. -/
theorem dist_measureOut_le_norm_sub {ψ φ : Qubits n} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1)
    (M : Finset (Fin n)) :
    dist (measureOut ψ hψ (readout M)) (measureOut φ hφ (readout M)) ≤ ‖ψ - φ‖ := by
  classical
  rw [Cslib.Probability.PMF.dist_eq]
  set p : (M → Bool) → ℝ := fun y ↦ stateOutputProb M ψ y
  set q : (M → Bool) → ℝ := fun y ↦ stateOutputProb M φ y
  have hp_eq : ∀ y, (measureOut ψ hψ (readout M) y).toReal = p y := fun y ↦ by
    rw [measureOut_eq_ofReal_measureProb]
    exact ENNReal.toReal_ofReal (stateOutputProb_nonneg M ψ y)
  have hq_eq : ∀ y, (measureOut φ hφ (readout M) y).toReal = q y := fun y ↦ by
    rw [measureOut_eq_ofReal_measureProb]
    exact ENNReal.toReal_ofReal (stateOutputProb_nonneg M φ y)
  simp_rw [hp_eq, hq_eq]
  have hsum_set : ∀ T : Finset (M → Bool),
      ∑ y ∈ T, p y = measureProb ψ (univ.filter fun z ↦ readout M z ∈ T) := by
    intro T
    simp only [p, stateOutputProb, outputFiber, measureProb]
    rw [← Finset.sum_biUnion]
    · congr 1
      ext z
      simp
    · intro y₁ _ y₂ _ hne
      refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ hne ?_
      rw [Finset.mem_filter] at hz₁ hz₂
      exact hz₁.2.symm.trans hz₂.2
  have hsum_set_q : ∀ T : Finset (M → Bool),
      ∑ y ∈ T, q y = measureProb φ (univ.filter fun z ↦ readout M z ∈ T) := by
    intro T
    simp only [q, stateOutputProb, outputFiber, measureProb]
    rw [← Finset.sum_biUnion]
    · congr 1
      ext z
      simp
    · intro y₁ _ y₂ _ hne
      refine Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ hne ?_
      rw [Finset.mem_filter] at hz₁ hz₂
      exact hz₁.2.symm.trans hz₂.2
  have htot_p : ∑ y, p y = 1 := by
    rw [hsum_set]
    have hfilt : (univ.filter fun z : Fin n → Bool ↦ readout M z ∈ (univ : Finset (M → Bool))) =
        univ := by ext z; simp
    rw [hfilt, measureProb_univ, hψ, one_pow]
  have htot_q : ∑ y, q y = 1 := by
    rw [hsum_set_q]
    have hfilt : (univ.filter fun z : Fin n → Bool ↦ readout M z ∈ (univ : Finset (M → Bool))) =
        univ := by ext z; simp
    rw [hfilt, measureProb_univ, hφ, one_pow]
  set T := univ.filter fun y : M → Bool ↦ q y ≤ p y
  have hsplit : ∑ y, |p y - q y| = ∑ y ∈ T, (p y - q y) + ∑ y ∈ Tᶜ, (q y - p y) := by
    rw [← Finset.sum_add_sum_compl T (fun y ↦ |p y - q y|)]
    congr 1
    · refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hle : q y ≤ p y := (Finset.mem_filter.mp hy).2
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    · refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hlt : p y < q y := not_le.mp fun hle ↦ (Finset.mem_compl.mp hy) (by simp [T, hle])
      rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
  have hzero : ∑ y ∈ T, (p y - q y) - ∑ y ∈ Tᶜ, (q y - p y) = 0 := by
    have h1 : ∑ y ∈ T, (p y - q y) + ∑ y ∈ Tᶜ, (p y - q y) = ∑ y, (p y - q y) :=
      Finset.sum_add_sum_compl T (fun y ↦ p y - q y)
    have h2 : ∑ y, (p y - q y) = 0 := by
      rw [Finset.sum_sub_distrib, htot_p, htot_q, sub_self]
    have h3 : ∑ y ∈ Tᶜ, (q y - p y) = - ∑ y ∈ Tᶜ, (p y - q y) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ by ring
    linarith
  have hhalf : (∑ y, |p y - q y|) / 2 = ∑ y ∈ T, (p y - q y) := by linarith
  rw [hhalf, Finset.sum_sub_distrib, hsum_set, hsum_set_q]
  exact (le_abs_self _).trans (abs_measureProb_sub_le_norm_sub hψ hφ _)

/-- Total variation distance between two circuit output distributions is bounded by the Euclidean
distance between their final states. -/
theorem dist_outputPMF_le_norm_sub (C C' : Circuit n) (M : Finset (Fin n)) (x : Fin n → Bool) :
    dist (outputPMF C M x) (outputPMF C' M x) ≤ ‖C.run x - C'.run x‖ :=
  dist_measureOut_le_norm_sub (C.norm_run x) (C'.norm_run x) M

/-! ### Observational equivalence (`def:obs`, `main.tex:534-540`) -/

/-- **Definition 1 (`def:obs`)**: Two circuits `C, C'` on the same `n` qubits with measured
outputs `M` are *observationally equivalent on `R`*, written `C ≡_R C'`, iff
`Pr_C[y | x] = Pr_{C'}[y | x]` for every reachable basis input `x ∈ R` and every output string
`y : M → Bool`. -/
@[nolint defsWithUnderscore]
def ObsEquiv (M : Finset (Fin n)) (R : Set (Fin n → Bool)) (C C' : Circuit n) : Prop :=
  ∀ x ∈ R, ∀ y : M → Bool, outputProb C M x y = outputProb C' M x y

/-- Introduce `ObsEquiv` from pointwise equality of output probabilities. -/
theorem ObsEquiv.of_forall {M : Finset (Fin n)} {R : Set (Fin n → Bool)} {C C' : Circuit n}
    (h : ∀ x ∈ R, ∀ y : M → Bool, outputProb C M x y = outputProb C' M x y) :
    ObsEquiv M R C C' :=
  h

/-- Extract pointwise equality of output probabilities from `ObsEquiv`. -/
theorem ObsEquiv.apply {M : Finset (Fin n)} {R : Set (Fin n → Bool)} {C C' : Circuit n}
    (h : ObsEquiv M R C C') {x : Fin n → Bool} (hx : x ∈ R) (y : M → Bool) :
    outputProb C M x y = outputProb C' M x y :=
  h x hx y

theorem ObsEquiv.refl (M : Finset (Fin n)) (R : Set (Fin n → Bool)) (C : Circuit n) :
    ObsEquiv M R C C :=
  fun _ _ _ ↦ rfl

theorem ObsEquiv.symm {M : Finset (Fin n)} {R : Set (Fin n → Bool)} {C C' : Circuit n}
    (h : ObsEquiv M R C C') : ObsEquiv M R C' C :=
  fun x hx y ↦ (h x hx y).symm

theorem ObsEquiv.trans {M : Finset (Fin n)} {R : Set (Fin n → Bool)} {C₁ C₂ C₃ : Circuit n}
    (h₁₂ : ObsEquiv M R C₁ C₂) (h₂₃ : ObsEquiv M R C₂ C₃) : ObsEquiv M R C₁ C₃ :=
  fun x hx y ↦ (h₁₂ x hx y).trans (h₂₃ x hx y)

/-- Observational equivalence coincides with equality of `outputPMF` on all `x ∈ R`. -/
theorem obsEquiv_iff_outputPMF (M : Finset (Fin n)) (R : Set (Fin n → Bool)) (C C' : Circuit n) :
    ObsEquiv M R C C' ↔ ∀ x ∈ R, outputPMF C M x = outputPMF C' M x := by
  constructor
  · intro h x hx
    ext y
    rw [outputPMF_apply, outputPMF_apply, h x hx y]
  · intro h x hx y
    have hy := congrArg (fun μ : PMF (M → Bool) ↦ (μ y).toReal) (h x hx)
    simp only [outputPMF_apply, ENNReal.toReal_ofReal (outputProb_nonneg _ _ _ _)] at hy
    exact hy

/-- Unconditional unitary equivalence implies observational equivalence on every input set `R`. -/
theorem obsEquiv_of_matrix_eq {M : Finset (Fin n)} {R : Set (Fin n → Bool)} {C C' : Circuit n}
    (h : C.matrix = C'.matrix) : ObsEquiv M R C C' := by
  intro x _ y
  simp [outputProb, Circuit.run, Circuit.eval, h]

/-- A global phase (`U_{C'} = c U_C` with `‖c‖ = 1`) is unobservable under `ObsEquiv`
(`main.tex:544-546`). -/
theorem obsEquiv_of_global_phase {M : Finset (Fin n)} {R : Set (Fin n → Bool)} {C C' : Circuit n}
    {c : ℂ} (hc : ‖c‖ = 1) (h : ∀ x ∈ R, C'.run x = c • C.run x) : ObsEquiv M R C C' := by
  intro x hx y
  rw [outputProb, outputProb, h x hx, stateOutputProb_smul_of_norm_eq_one M hc]

/-! ### Diagonal unitaries and basis-permuting gates -/

/-- A unitary matrix on `n` qubits is diagonal in the computational basis if all off-diagonal
entries vanish. -/
@[nolint defsWithUnderscore]
def IsDiagonalUnitary (D : unitaryGroup (Fin n → Bool) ℂ) : Prop :=
  ∀ y x : Fin n → Bool, y ≠ x → (D : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x = 0

/-- Construct a diagonal unitary matrix from a family of unit-modulus phases. -/
@[nolint defsWithUnderscore]
noncomputable def diagonalUnitary (d : (Fin n → Bool) → ℂ) (hd : ∀ x, ‖d x‖ = 1) :
    unitaryGroup (Fin n → Bool) ℂ :=
  ⟨Matrix.diagonal d, by
    rw [Matrix.diagonal_mem_unitary]
    refine ⟨?_, ?_⟩
    · ext x
      simp only [Pi.mul_apply, Pi.star_apply, Pi.one_apply, Complex.star_def,
        Complex.conj_mul', hd x, Complex.ofReal_one, one_pow]
    · ext x
      simp only [Pi.mul_apply, Pi.star_apply, Pi.one_apply, Complex.star_def,
        Complex.mul_conj', hd x, Complex.ofReal_one, one_pow]⟩

theorem isDiagonalUnitary_one : IsDiagonalUnitary (1 : unitaryGroup (Fin n → Bool) ℂ) := by
  intro y x hyx
  simp [hyx]

theorem isDiagonalUnitary_diagonalUnitary (d : (Fin n → Bool) → ℂ) (hd : ∀ x, ‖d x‖ = 1) :
    IsDiagonalUnitary (diagonalUnitary d hd) := by
  intro y x hyx
  simp [diagonalUnitary, Matrix.diagonal_apply_ne _ hyx]

theorem diagonalUnitary_apply_diag (d : (Fin n → Bool) → ℂ) (hd : ∀ x, ‖d x‖ = 1)
    (x : Fin n → Bool) :
    (diagonalUnitary d hd : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) x x = d x := by
  simp [diagonalUnitary]

/-- Action of a diagonal unitary on an arbitrary state multiplies each basis amplitude by its
diagonal entry. -/
theorem unitaryEquiv_of_isDiagonalUnitary {D : unitaryGroup (Fin n → Bool) ℂ}
    (hD : IsDiagonalUnitary D) (ψ : Qubits n) (y : Fin n → Bool) :
    (unitaryEquiv D ψ).ofLp y = (D : Matrix _ _ ℂ) y y * ψ.ofLp y := by
  rw [unitaryEquiv_apply, mulVec, dotProduct]
  rw [Finset.sum_eq_single y]
  · intro z _ hzy
    rw [hD y z hzy.symm, zero_mul]
  · simp

/-- Each diagonal entry of a diagonal unitary has modulus `1`. -/
theorem norm_diag_of_isDiagonalUnitary {D : unitaryGroup (Fin n → Bool) ℂ}
    (hD : IsDiagonalUnitary D) (x : Fin n → Bool) :
    ‖(D : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) x x‖ = 1 := by
  have h1 : ‖unitaryEquiv D (ket x)‖ = 1 := by
    rw [(unitaryEquiv D).norm_map, norm_ket]
  have h2 : unitaryEquiv D (ket x) = (D : Matrix _ _ ℂ) x x • ket x := by
    ext y
    rw [unitaryEquiv_of_isDiagonalUnitary hD, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      ket_apply]
    by_cases hyx : y = x
    · subst hyx; simp
    · simp [hyx]
  rw [h2, norm_smul, norm_ket, mul_one] at h1
  exact h1

/-- Action of a diagonal unitary on a computational basis state `|x⟩`. -/
theorem unitaryEquiv_ket_of_isDiagonalUnitary {D : unitaryGroup (Fin n → Bool) ℂ}
    (hD : IsDiagonalUnitary D) (x : Fin n → Bool) :
    unitaryEquiv D (ket x) = (D : Matrix _ _ ℂ) x x • ket x := by
  ext y
  rw [unitaryEquiv_of_isDiagonalUnitary hD, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    ket_apply]
  by_cases hyx : y = x
  · subst hyx; simp
  · simp [hyx]

/-- A diagonal unitary applied immediately before computational-basis measurement leaves every
output probability invariant. -/
theorem stateOutputProb_unitaryEquiv_of_isDiagonalUnitary (M : Finset (Fin n))
    {D : unitaryGroup (Fin n → Bool) ℂ} (hD : IsDiagonalUnitary D) (ψ : Qubits n)
    (y : M → Bool) :
    stateOutputProb M (unitaryEquiv D ψ) y = stateOutputProb M ψ y := by
  simp only [stateOutputProb, measureProb]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [unitaryEquiv_of_isDiagonalUnitary hD, norm_mul, norm_diag_of_isDiagonalUnitary hD, one_mul]

/-- A placed gate is basis-permuting if it sends computational basis states to computational basis
states via a permutation `σ` of `{0,1}^n`. -/
@[nolint defsWithUnderscore]
def IsBasisPermGate (g : PlacedGate n) : Prop :=
  ∃ σ : Equiv.Perm (Fin n → Bool), ∀ x : Fin n → Bool, g.eval (ket x) = ket (σ x)

/-- Eliminator for `IsBasisPermGate`, preserving abstraction across modules. -/
theorem IsBasisPermGate.elim {g : PlacedGate n} {P : Prop} (hg : IsBasisPermGate g)
    (h : ∀ σ : Equiv.Perm (Fin n → Bool), (∀ x : Fin n → Bool, g.eval (ket x) = ket (σ x)) → P) :
    P := by
  rcases hg with ⟨σ, hσ⟩
  exact h σ hσ

/-- A placed Toffoli (`CCX`) gate on three distinct wires `A : Fin 3 ↪ Fin n`, reusing
`Cslib.Quantum.Gate.toffoli`. -/
@[nolint defsWithUnderscore]
noncomputable def toffoliGate (A : Fin 3 ↪ Fin n) : PlacedGate n :=
  ⟨3, Gate.toffoli, A⟩

/-- Matrix of a placed Toffoli gate is `place A Gate.toffoli`. -/
theorem toffoliGate_matrix (A : Fin 3 ↪ Fin n) :
    (toffoliGate A).matrix = place A Gate.toffoli := by
  rfl

/-- Every classical involutive gate is self-inverse (`U² = I`). -/
theorem ofInvolutive_mul_self {k : ℕ} (f : (Fin k → Bool) → Fin k → Bool)
    (hf : Function.Involutive f) :
    Gate.ofInvolutive f hf * Gate.ofInvolutive f hf = 1 := by
  apply Subtype.ext
  change (hf.toPerm f)⁻¹.permMatrix ℂ * (hf.toPerm f)⁻¹.permMatrix ℂ = 1
  rw [← permMatrix_mul]
  have hsq : (hf.toPerm f)⁻¹ * (hf.toPerm f)⁻¹ = 1 := by
    ext x
    simp [Function.Involutive.toPerm_symm, hf x]
  rw [hsq, permMatrix_one]

/-- The Toffoli gate is self-inverse (`U_CCX² = I`). -/
theorem toffoli_mul_self : Gate.toffoli * Gate.toffoli = 1 :=
  ofInvolutive_mul_self _ _

/-- A placed Toffoli gate is self-inverse on the full `n`-qubit register. -/
theorem toffoliGate_matrix_mul_self (A : Fin 3 ↪ Fin n) :
    (toffoliGate A).matrix * (toffoliGate A).matrix = 1 := by
  rw [toffoliGate, PlacedGate.matrix, ← map_mul, toffoli_mul_self, map_one]

/-- Every placed classical permutation gate `Gate.ofPerm σ` is basis-permuting. -/
theorem isBasisPermGate_ofPerm {k : ℕ} (σ : Equiv.Perm (Fin k → Bool)) (A : Fin k ↪ Fin n) :
    IsBasisPermGate ⟨k, Gate.ofPerm σ, A⟩ := by
  refine ⟨(splitEquiv A).trans ((Equiv.prodCongr σ (Equiv.refl _)).trans (splitEquiv A).symm),
    fun x ↦ ?_⟩
  simpa [Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map] using PlacedGate.eval_ofPerm_ket σ A x

/-- Every placed Toffoli gate is basis-permuting. -/
theorem isBasisPermGate_toffoliGate (A : Fin 3 ↪ Fin n) : IsBasisPermGate (toffoliGate A) :=
  isBasisPermGate_ofPerm _ A

/-- Basis-state action of a placed Toffoli gate on wires `A = (c₀, c₁, t)`: it flips bit `A 2`
iff both control bits `A 0` and `A 1` are `true`. -/
theorem eval_toffoliGate_ket (A : Fin 3 ↪ Fin n) (x : Fin n → Bool) :
    (toffoliGate A).eval (ket x) =
      ket (Function.update x (A 2) (x (A 2) ^^ (x (A 0) && x (A 1)))) := by
  have h1 := PlacedGate.eval_ofPerm_ket
    (Function.Involutive.toPerm (fun v : Fin 3 → Bool ↦ Function.update v 2 (v 2 ^^ (v 0 && v 1)))
      (fun v ↦ by funext i; fin_cases i <;> simp [Function.update])) A x
  change (toffoliGate A).eval (ket x) = _ at h1
  rw [h1]
  congr 1
  funext j
  by_cases hj : ∃ i : Fin 3, A i = j
  · rcases hj with ⟨i, rfl⟩
    rw [splitEquiv_symm_apply_wire]
    change Function.update (x ∘ A) 2 ((x ∘ A) 2 ^^ ((x ∘ A) 0 && (x ∘ A) 1)) i = _
    fin_cases i
    · have h02 : A 0 ≠ A 2 := fun h ↦ by have := A.injective h; simp at this
      simp [Function.update, h02]
    · have h12 : A 1 ≠ A 2 := fun h ↦ by have := A.injective h; simp at this
      simp [Function.update, h12]
    · simp [Function.update]
  · rw [splitEquiv_symm_apply_of_not A _ _ j hj, splitEquiv_apply_snd]
    have hj2 : j ≠ A 2 := fun h ↦ hj ⟨2, h.symm⟩
    simp [Function.update, hj2]

/-- A diagonal unitary matrix has zero off-diagonal entries. -/
theorem IsDiagonalUnitary.apply_ne {D : unitaryGroup (Fin n → Bool) ℂ} (hD : IsDiagonalUnitary D)
    {y x : Fin n → Bool} (hyx : y ≠ x) :
    (D : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x = 0 :=
  hD y x hyx

/-- Product of two diagonal unitaries is diagonal. -/
theorem IsDiagonalUnitary.mul {D₁ D₂ : unitaryGroup (Fin n → Bool) ℂ}
    (h₁ : IsDiagonalUnitary D₁) (h₂ : IsDiagonalUnitary D₂) :
    IsDiagonalUnitary (D₁ * D₂) := by
  intro y x hyx
  simp only [Submonoid.coe_mul, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun z _ ↦ ?_
  by_cases hyz : y = z
  · subst hyz
    rw [h₂ y x hyx, mul_zero]
  · rw [h₁ y z hyz, zero_mul]

/-- The inverse (`star`) of a diagonal unitary is diagonal. -/
theorem IsDiagonalUnitary.inv {D : unitaryGroup (Fin n → Bool) ℂ} (hD : IsDiagonalUnitary D) :
    IsDiagonalUnitary (D⁻¹) := by
  intro y x hyx
  change (star (D : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) y x = 0
  rw [Matrix.star_apply, hD x y hyx.symm, star_zero]

/-- Conjugating a diagonal unitary by a basis-permuting gate yields a diagonal unitary. -/
theorem IsDiagonalUnitary.conj_basisPerm {g : PlacedGate n} (hg : IsBasisPermGate g)
    {D : unitaryGroup (Fin n → Bool) ℂ} (hD : IsDiagonalUnitary D) :
    IsDiagonalUnitary (g.matrix * D * g.matrix⁻¹) := by
  rcases hg with ⟨σ, hσ⟩
  intro y x hyx
  have hket :
      (unitaryEquiv (g.matrix * D * g.matrix⁻¹) (ket x)).ofLp y =
        ((g.matrix * D * g.matrix⁻¹ : unitaryGroup _ ℂ) : Matrix _ _ ℂ) y x := by
    simp [unitaryEquiv_apply, mulVec, dotProduct]
  rw [← hket]
  have hinv : unitaryEquiv g.matrix⁻¹ (ket x) = ket (σ.symm x) := by
    apply (unitaryEquiv g.matrix).injective
    rw [← unitaryEquiv_mul, mul_inv_cancel, unitaryEquiv_one]
    change ket x = g.eval (ket (σ.symm x))
    rw [hσ, Equiv.apply_symm_apply]
  rw [unitaryEquiv_mul, unitaryEquiv_mul, hinv, unitaryEquiv_ket_of_isDiagonalUnitary hD,
    map_smul]
  change ((D : Matrix _ _ ℂ) (σ.symm x) (σ.symm x) • g.eval (ket (σ.symm x))).ofLp y = 0
  rw [hσ, Equiv.apply_symm_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ket_apply]
  simp [hyx]

/-! ### Reachable basis sets and reachable subspaces (Section 4.1 & Section 4.4) -/

/-- The reachable subspace `R(g) = span {|x⟩ : x ∈ S}` generated by a set `S` of computational
basis states (`main.tex:424, 445`). -/
@[nolint defsWithUnderscore]
noncomputable def reachableSubspace (S : Set (Fin n → Bool)) : Submodule ℂ (Qubits n) :=
  Submodule.span ℂ (ket '' S)

/-- A state lies in `reachableSubspace S` iff its amplitudes vanish outside `S`. -/
theorem mem_reachableSubspace_iff {S : Set (Fin n → Bool)} {ψ : Qubits n} :
    ψ ∈ reachableSubspace S ↔ ∀ x : Fin n → Bool, x ∉ S → ψ.ofLp x = 0 := by
  classical
  constructor
  · intro hψ
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hψ
    · rintro _ ⟨z, hzS, rfl⟩ x hxS
      have hxz : x ≠ z := fun h ↦ hxS (h ▸ hzS)
      simp [ket_apply, hxz]
    · intro x _; simp
    · intro u v _ _ hu hv x hx
      simp [hu x hx, hv x hx]
    · intro c u _ hu x hx
      simp [hu x hx]
  · intro hsupp
    rw [← sum_smul_ket ψ]
    refine Submodule.sum_mem _ fun x _ ↦ ?_
    by_cases hx : x ∈ S
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩)
    · rw [hsupp x hx, zero_smul]
      exact Submodule.zero_mem _

theorem ket_mem_reachableSubspace {S : Set (Fin n → Bool)} {x : Fin n → Bool} (hx : x ∈ S) :
    ket x ∈ reachableSubspace S :=
  Submodule.subset_span ⟨x, hx, rfl⟩

/-- Monotonicity of reachable subspaces under inclusion of basis sets. -/
theorem reachableSubspace_mono {S T : Set (Fin n → Bool)} (hST : S ⊆ T) :
    reachableSubspace S ≤ reachableSubspace T :=
  Submodule.span_mono (Set.image_mono hST)

/-- The exact set of computational basis states with nonzero amplitude in `V |x⟩` for some
reachable input `x ∈ R`. -/
@[nolint defsWithUnderscore]
def exactReachableBasis (V : Circuit n) (R : Set (Fin n → Bool)) : Set (Fin n → Bool) :=
  { x' : Fin n → Bool | ∃ x ∈ R, (V.run x).ofLp x' ≠ 0 }

/-- Membership characterization of `exactReachableBasis`. -/
theorem mem_exactReachableBasis_iff {V : Circuit n} {R : Set (Fin n → Bool)} {x' : Fin n → Bool} :
    x' ∈ exactReachableBasis V R ↔ ∃ x ∈ R, (V.run x).ofLp x' ≠ 0 :=
  Iff.rfl

/-- Every state `V |x⟩` (`x ∈ R`) entering the gate after prefix `V` lies in the reachable
subspace spanned by `exactReachableBasis V R`. -/
theorem run_mem_reachableSubspace_exact (V : Circuit n) (R : Set (Fin n → Bool))
    {x : Fin n → Bool} (hx : x ∈ R) :
    V.run x ∈ reachableSubspace (exactReachableBasis V R) := by
  rw [mem_reachableSubspace_iff]
  intro x' hx'
  by_contra hne
  exact hx' ⟨x, hx, hne⟩

/-- If `S` over-approximates `exactReachableBasis V R`, then `V |x⟩ ∈ reachableSubspace S` for
every reachable input `x ∈ R`. -/
theorem run_mem_reachableSubspace_of_subset {V : Circuit n} {R S : Set (Fin n → Bool)}
    (hS : exactReachableBasis V R ⊆ S) {x : Fin n → Bool} (hx : x ∈ R) :
    V.run x ∈ reachableSubspace S :=
  reachableSubspace_mono hS (run_mem_reachableSubspace_exact V R hx)

/-! ### Admissibility of a decomposition (`def:adm`, `main.tex:554-579`) -/

/-- **Definition 2 (`def:adm`, subspace-quantified repair)**: A decomposition `d : Circuit n` is
*admissible* for placed gate `g` in suffix context `W` with measured qubits `M` and reachable
basis set `S` iff either:
* **(E)** `d` is unconditionally unitary-equivalent to `g` (`d.matrix = g.matrix`); or
* **(P)** there exists a diagonal unitary `D` such that
  (i) `d` agrees with `D U_g` on every basis state `x ∈ S`, and
  (ii) `D` is unobservable downstream on the reachable subspace `span {|x⟩ : x ∈ S}`: for every
  unit state `ψ ∈ reachableSubspace S`, `M W D U_g ψ` and `M W U_g ψ` yield identical output
  probabilities.

Quantifying (P)(ii) over unit states in `reachableSubspace S` aligns `def:adm` with the paper's
Section 4.1 definition of `R(g) = span {|x⟩ : x ∈ S}` and the proof of Lemma 1 (`lem:gate`);
see `gate_soundness_literal_counterexample` in `Soundness.lean` for why literal basis-state
quantification fails when the prefix prepares a superposition. -/
@[nolint defsWithUnderscore]
def Admissible (M : Finset (Fin n)) (S : Set (Fin n → Bool)) (g : PlacedGate n)
    (W : Circuit n) (d : Circuit n) : Prop :=
  d.matrix = g.matrix ∨
    ∃ D : unitaryGroup (Fin n → Bool) ℂ,
      IsDiagonalUnitary D ∧
      (∀ x ∈ S, d.eval (ket x) = unitaryEquiv D (g.eval (ket x))) ∧
      (∀ ψ ∈ reachableSubspace S, ‖ψ‖ = 1 →
        ∀ y : M → Bool,
          stateOutputProb M (W.eval (unitaryEquiv D (g.eval ψ))) y =
            stateOutputProb M (W.eval (g.eval ψ)) y)

/-- Case (E) constructor: any exact decomposition is admissible in every context. -/
theorem Admissible.of_exact (M : Finset (Fin n)) (S : Set (Fin n → Bool)) (g : PlacedGate n)
    (W d : Circuit n) (h : d.matrix = g.matrix) : Admissible M S g W d :=
  Or.inl h

/-- Case (P) constructor for `Admissible`. -/
theorem Admissible.of_phase {M : Finset (Fin n)} {S : Set (Fin n → Bool)} {g : PlacedGate n}
    {W d : Circuit n} (D : unitaryGroup (Fin n → Bool) ℂ) (hD : IsDiagonalUnitary D)
    (hact : ∀ x ∈ S, d.eval (ket x) = unitaryEquiv D (g.eval (ket x)))
    (hunobs : ∀ ψ ∈ reachableSubspace S, ‖ψ‖ = 1 →
      ∀ y : M → Bool,
        stateOutputProb M (W.eval (unitaryEquiv D (g.eval ψ))) y =
          stateOutputProb M (W.eval (g.eval ψ)) y) :
    Admissible M S g W d :=
  Or.inr ⟨D, hD, hact, hunobs⟩

/-- Eliminator for `Admissible`, preserving abstraction across modules. -/
theorem Admissible.elim {M : Finset (Fin n)} {S : Set (Fin n → Bool)} {g : PlacedGate n}
    {W d : Circuit n} {P : Prop} (h : Admissible M S g W d)
    (hE : d.matrix = g.matrix → P)
    (hP : ∀ D : unitaryGroup (Fin n → Bool) ℂ,
      IsDiagonalUnitary D →
      (∀ x ∈ S, d.eval (ket x) = unitaryEquiv D (g.eval (ket x))) →
      (∀ ψ ∈ reachableSubspace S, ‖ψ‖ = 1 →
        ∀ y : M → Bool,
          stateOutputProb M (W.eval (unitaryEquiv D (g.eval ψ))) y =
            stateOutputProb M (W.eval (g.eval ψ)) y) → P) : P := by
  rcases h with h1 | ⟨D, hD, hact, hunobs⟩
  · exact hE h1
  · exact hP D hD hact hunobs

/-- **Bounded-approximate variant of Definition 2 (`def:adm`, `main.tex:576-578`, `cor:approx`)**:
`d` is `ε`-admissible on `S` if `0 ≤ ε` and there is a diagonal unitary `D` such that on every
unit state `ψ ∈ reachableSubspace S`, `‖(Ũ_d - D U_g) ψ‖ ≤ ε` and the residual phase `D` is
`ε`-unobservable downstream (`|Pr(M W D U_g ψ = y) - Pr(M W U_g ψ = y)| ≤ ε`). Setting `D = 1`
captures pure reachable-subspace approximation `‖(Ũ_d - U_g) ψ‖ ≤ ε`, and setting `ε = 0`
recovers Case (P) of `Admissible`. -/
@[nolint defsWithUnderscore]
def ApproxAdmissible (M : Finset (Fin n)) (S : Set (Fin n → Bool)) (g : PlacedGate n)
    (W : Circuit n) (d : Circuit n) (ε : ℝ) : Prop :=
  0 ≤ ε ∧
    ∃ D : unitaryGroup (Fin n → Bool) ℂ,
      IsDiagonalUnitary D ∧
      (∀ ψ ∈ reachableSubspace S, ‖ψ‖ = 1 →
        ‖d.eval ψ - unitaryEquiv D (g.eval ψ)‖ ≤ ε) ∧
      (∀ ψ ∈ reachableSubspace S, ‖ψ‖ = 1 →
        ∀ y : M → Bool,
          |stateOutputProb M (W.eval (unitaryEquiv D (g.eval ψ))) y -
            stateOutputProb M (W.eval (g.eval ψ)) y| ≤ ε)

/-- Constructor for `ApproxAdmissible`. -/
theorem ApproxAdmissible.mk {M : Finset (Fin n)} {S : Set (Fin n → Bool)} {g : PlacedGate n}
    {W d : Circuit n} {ε : ℝ} (hε : 0 ≤ ε) (D : unitaryGroup (Fin n → Bool) ℂ)
    (hD : IsDiagonalUnitary D)
    (hnorm : ∀ ψ ∈ reachableSubspace S, ‖ψ‖ = 1 →
      ‖d.eval ψ - unitaryEquiv D (g.eval ψ)‖ ≤ ε)
    (hunobs : ∀ ψ ∈ reachableSubspace S, ‖ψ‖ = 1 →
      ∀ y : M → Bool,
        |stateOutputProb M (W.eval (unitaryEquiv D (g.eval ψ))) y -
          stateOutputProb M (W.eval (g.eval ψ)) y| ≤ ε) :
    ApproxAdmissible M S g W d ε :=
  ⟨hε, D, hD, hnorm, hunobs⟩

/-- Eliminator for `ApproxAdmissible`. -/
theorem ApproxAdmissible.elim {M : Finset (Fin n)} {S : Set (Fin n → Bool)} {g : PlacedGate n}
    {W d : Circuit n} {ε : ℝ} {P : Prop} (h : ApproxAdmissible M S g W d ε)
    (hP : 0 ≤ ε → ∀ D : unitaryGroup (Fin n → Bool) ℂ,
      IsDiagonalUnitary D →
      (∀ ψ ∈ reachableSubspace S, ‖ψ‖ = 1 →
        ‖d.eval ψ - unitaryEquiv D (g.eval ψ)‖ ≤ ε) →
      (∀ ψ ∈ reachableSubspace S, ‖ψ‖ = 1 →
        ∀ y : M → Bool,
          |stateOutputProb M (W.eval (unitaryEquiv D (g.eval ψ))) y -
            stateOutputProb M (W.eval (g.eval ψ)) y| ≤ ε) → P) : P := by
  rcases h with ⟨hε, D, hD, hnorm, hunobs⟩
  exact hP hε D hD hnorm hunobs

/-- Every pure reachable-subspace `ε`-approximation (`‖(Ũ_d - U_g) ψ‖ ≤ ε` on unit vectors in
`reachableSubspace S`) is `ApproxAdmissible` with `D = 1`. -/
theorem ApproxAdmissible.of_norm_bound {M : Finset (Fin n)} {S : Set (Fin n → Bool)}
    {g : PlacedGate n} {W d : Circuit n} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ ψ ∈ reachableSubspace S, ‖ψ‖ = 1 → ‖d.eval ψ - g.eval ψ‖ ≤ ε) :
    ApproxAdmissible M S g W d ε := by
  refine ⟨hε, 1, isDiagonalUnitary_one, ?_, ?_⟩
  · intro ψ hψ hnorm
    simpa using h ψ hψ hnorm
  · intro ψ _ _ y
    simpa using hε

/-- **Literal basis-state reading of Definition 2 (`def:adm`, `main.tex:554-575`)**, where
condition (P)(ii) quantifies only over individual computational basis states `ket x` (`x ∈ S`)
rather than over unit superpositions in `reachableSubspace S`. Used in `Soundness.lean` to
exhibit a counterexample to Lemma 1 under the literal basis-state reading. -/
@[nolint defsWithUnderscore]
def AdmissibleLiteral (M : Finset (Fin n)) (S : Set (Fin n → Bool)) (g : PlacedGate n)
    (W : Circuit n) (d : Circuit n) : Prop :=
  d.matrix = g.matrix ∨
    ∃ D : unitaryGroup (Fin n → Bool) ℂ,
      IsDiagonalUnitary D ∧
      (∀ x ∈ S, d.eval (ket x) = unitaryEquiv D (g.eval (ket x))) ∧
      (∀ x ∈ S, ∀ y : M → Bool,
        stateOutputProb M (W.eval (unitaryEquiv D (g.eval (ket x)))) y =
          stateOutputProb M (W.eval (g.eval (ket x))) y)

/-- Case (P) constructor for `AdmissibleLiteral`. -/
theorem AdmissibleLiteral.of_phase {M : Finset (Fin n)} {S : Set (Fin n → Bool)}
    {g : PlacedGate n} {W d : Circuit n} (D : unitaryGroup (Fin n → Bool) ℂ)
    (hD : IsDiagonalUnitary D)
    (hact : ∀ x ∈ S, d.eval (ket x) = unitaryEquiv D (g.eval (ket x)))
    (hunobs : ∀ x ∈ S, ∀ y : M → Bool,
      stateOutputProb M (W.eval (unitaryEquiv D (g.eval (ket x)))) y =
        stateOutputProb M (W.eval (g.eval (ket x))) y) :
    AdmissibleLiteral M S g W d :=
  Or.inr ⟨D, hD, hact, hunobs⟩

/-- Eliminator for `AdmissibleLiteral`. -/
theorem AdmissibleLiteral.elim {M : Finset (Fin n)} {S : Set (Fin n → Bool)} {g : PlacedGate n}
    {W d : Circuit n} {P : Prop} (h : AdmissibleLiteral M S g W d)
    (hE : d.matrix = g.matrix → P)
    (hP : ∀ D : unitaryGroup (Fin n → Bool) ℂ,
      IsDiagonalUnitary D →
      (∀ x ∈ S, d.eval (ket x) = unitaryEquiv D (g.eval (ket x))) →
      (∀ x ∈ S, ∀ y : M → Bool,
        stateOutputProb M (W.eval (unitaryEquiv D (g.eval (ket x)))) y =
          stateOutputProb M (W.eval (g.eval (ket x))) y) → P) : P := by
  rcases h with h1 | ⟨D, hD, hact, hunobs⟩
  · exact hE h1
  · exact hP D hD hact hunobs

end Papers.arxiv_2606_31791
