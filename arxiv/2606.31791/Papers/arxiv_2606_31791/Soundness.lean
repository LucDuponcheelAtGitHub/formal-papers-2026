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

public import Papers.arxiv_2606_31791.Defs
import CslibFrontier.Foundations.Quantum.Measurement.Overlap

/-!
# Soundness Theorems for Context-Verified Decomposition Selection

This module proves the main soundness results from Section 4.4 of Bartkiewicz and Tulewicz,
*Context-Verified, Error-Budget-Aware Decomposition Selection for Toffoli Networks*
(`arXiv:2606.31791`), under standard Lean axioms:

* **Lemma 1 (`lem:gate`, `main.tex:588-627`)**: `gate_soundness` (exact and relative-phase
  single-gate soundness) and `gate_soundness_approx` (bounded-approximate single-gate bound
  `≤ 2ε`, together with the sharper `≤ ε` bound and total-variation bound for pure reachable
  approximation).
* **Corollary 1 (`cor:approx`, `main.tex:629-649`)**: `bounded_approx_composition`, showing that
  a chain of `m` bounded-approximate single-gate substitutions with tolerances `ε_i` shifts every
  output probability by at most `2 ∑ i, ε i`.
* **Lemma 2 (`lem:over`, `main.tex:658-681`)**: `reachable_overapprox_soundness` and
  `reachable_overapprox_soundness_approx`, showing that verifying admissibility against any
  superset `S' ⊇ S` implies admissibility on `S`.
* **Theorem 1 (`thm:sound`, `main.tex:683-718`)**: `compositional_soundness` and
  `compositional_soundness_reflTransGen`, proving that any sequence of verified single-gate
  substitutions preserves observational equivalence with the all-exact circuit `C₀^{ex}`.
* **Formalization Note Counterexample**: `diagonal_phase_unobservable_on_basis` and
  `gate_soundness_literal_counterexample` prove that under the literal basis-state quantification
  of `def:adm` (P)(ii) (`AdmissibleLiteral`), Lemma 1 fails when the prefix creates a
  superposition (whereas `gate_soundness_literal_of_classical_prefix` proves it holds for
  classical-basis-preserving prefixes).
-/

public section

namespace Papers.arxiv_2606_31791

open Cslib.Quantum Finset Matrix
open scoped Cslib.Probability.PMF

variable {n : ℕ}

/-! ### Linearity on the reachable subspace and diagonal phase factorization -/

/-- If two linear operators agree on every basis state `ket x` (`x ∈ S`), then they agree on the
entire reachable subspace `reachableSubspace S`. -/
theorem eval_eq_on_reachableSubspace_of_ket {S : Set (Fin n → Bool)} {g : PlacedGate n}
    {d : Circuit n} {D : unitaryGroup (Fin n → Bool) ℂ}
    (hact : ∀ x ∈ S, d.eval (ket x) = unitaryEquiv D (g.eval (ket x))) :
    ∀ ψ ∈ reachableSubspace S, d.eval ψ = unitaryEquiv D (g.eval ψ) := by
  classical
  intro ψ hψ
  rw [← sum_smul_ket ψ, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ S
  · rw [map_smul, map_smul, map_smul, hact x hx]
  · have hzero : ψ.ofLp x = 0 := (mem_reachableSubspace_iff.mp hψ) x hx
    rw [hzero, zero_smul, map_zero, map_zero, map_zero]

/-- **Diagonal phase factorization (`main.tex:606-613`)**: if `g` is a basis-permuting gate (such
as a placed Toffoli gate) and `d` agrees with `g` up to a unit-modulus phase on every basis state
`x ∈ S`, then there exists a diagonal unitary `D` such that `d.eval ψ = D (g.eval ψ)` for every
state `ψ ∈ reachableSubspace S`. -/
theorem exists_diagonalUnitary_of_pointwise_phase {S : Set (Fin n → Bool)} {g : PlacedGate n}
    (hg : IsBasisPermGate g) {d : Circuit n}
    (hphase : ∀ x ∈ S, ∃ c : ℂ, ‖c‖ = 1 ∧ d.eval (ket x) = c • g.eval (ket x)) :
    ∃ D : unitaryGroup (Fin n → Bool) ℂ,
      IsDiagonalUnitary D ∧ ∀ ψ ∈ reachableSubspace S, d.eval ψ = unitaryEquiv D (g.eval ψ) := by
  classical
  refine hg.elim fun σ hσ ↦ ?_
  choose c hc_norm hc_eq using hphase
  let diagEntry : (Fin n → Bool) → ℂ := fun z ↦
    if hz : σ.symm z ∈ S then c (σ.symm z) hz else 1
  have hdiag_norm : ∀ z, ‖diagEntry z‖ = 1 := fun z ↦ by
    by_cases hz : σ.symm z ∈ S
    · simp only [diagEntry, hz, ↓reduceDIte]
      exact hc_norm (σ.symm z) hz
    · simp [diagEntry, hz]
  refine ⟨diagonalUnitary diagEntry hdiag_norm,
    isDiagonalUnitary_diagonalUnitary diagEntry hdiag_norm, ?_⟩
  refine eval_eq_on_reachableSubspace_of_ket fun x hx ↦ ?_
  rw [hc_eq x hx, hσ x, unitaryEquiv_ket_of_isDiagonalUnitary
    (isDiagonalUnitary_diagonalUnitary diagEntry hdiag_norm), diagonalUnitary_apply_diag]
  simp only [diagEntry, Equiv.symm_apply_apply, hx, ↓reduceDIte]

/-- **Pointwise-phase characterization of `Admissible` (`def:adm`, `main.tex:566-574`)**:
for any basis-permuting gate `g`, if `d` agrees with `g` up to a unit-modulus phase on every
basis state `x ∈ S` and produces identical output probabilities downstream on `reachableSubspace S`,
then `d` is `Admissible` on `S`. -/
theorem admissible_of_pointwise_phase {M : Finset (Fin n)} {S : Set (Fin n → Bool)}
    {g : PlacedGate n} (hg : IsBasisPermGate g) {W d : Circuit n}
    (hphase : ∀ x ∈ S, ∃ c : ℂ, ‖c‖ = 1 ∧ d.eval (ket x) = c • g.eval (ket x))
    (hunobs : ∀ ψ ∈ reachableSubspace S, ‖ψ‖ = 1 →
      ∀ y : M → Bool, stateOutputProb M (W.eval (d.eval ψ)) y =
        stateOutputProb M (W.eval (g.eval ψ)) y) :
    Admissible M S g W d := by
  rcases exists_diagonalUnitary_of_pointwise_phase hg hphase with ⟨D, hD, hD_eq⟩
  refine Admissible.of_phase D hD (fun x hx ↦ hD_eq (ket x) (ket_mem_reachableSubspace hx)) ?_
  intro ψ hψ hnorm y
  rw [← hD_eq ψ hψ]
  exact hunobs ψ hψ hnorm y

/-! ### Lemma 1 (`lem:gate`, `main.tex:588-627`): Gate soundness -/

/-- **Lemma 1 (`lem:gate`) with arbitrary sound over-approximation `S`**: replacing a single gate
`g` in `C = V ++ [g] ++ W` by an admissible decomposition `d` preserves observational equivalence
on `R`. -/
theorem gate_soundness_of_overapprox {M : Finset (Fin n)} {R S : Set (Fin n → Bool)}
    {V W d : Circuit n} {g : PlacedGate n}
    (hS : exactReachableBasis V R ⊆ S)
    (hadm : Admissible M S g W d) :
    ObsEquiv M R (V ++ [g] ++ W) (V ++ d ++ W) := by
  refine hadm.elim ?_ ?_
  · intro hmat
    refine obsEquiv_of_matrix_eq ?_
    simp [Circuit.matrix_append, hmat]
  · intro D _ hact hunobs
    refine ObsEquiv.of_forall fun x hx y ↦ ?_
    have hφ_mem : V.run x ∈ reachableSubspace S := run_mem_reachableSubspace_of_subset hS hx
    have hφ_norm : ‖V.run x‖ = 1 := V.norm_run x
    have hact_φ : d.eval (V.run x) = unitaryEquiv D (g.eval (V.run x)) :=
      eval_eq_on_reachableSubspace_of_ket hact (V.run x) hφ_mem
    have hrunC : (V ++ [g] ++ W).run x = W.eval (g.eval (V.run x)) := by
      simp [Circuit.run, Circuit.eval_append]
    have hrunC' : (V ++ d ++ W).run x = W.eval (d.eval (V.run x)) := by
      simp [Circuit.run, Circuit.eval_append]
    rw [outputProb_eq_stateOutputProb, outputProb_eq_stateOutputProb, hrunC, hrunC', hact_φ]
    exact (hunobs (V.run x) hφ_mem hφ_norm y).symm

/-- **Lemma 1 (`lem:gate`, `main.tex:588-592`)**: replacing a single gate `g` in `C = V ++ [g] ++ W`
by a decomposition `d` admissible on the exact reachable basis `exactReachableBasis V R` yields
an observationally equivalent circuit `V ++ d ++ W`. -/
theorem gate_soundness {M : Finset (Fin n)} {R : Set (Fin n → Bool)}
    {V W d : Circuit n} {g : PlacedGate n}
    (hadm : Admissible M (exactReachableBasis V R) g W d) :
    ObsEquiv M R (V ++ [g] ++ W) (V ++ d ++ W) :=
  gate_soundness_of_overapprox Set.Subset.rfl hadm

/-- **Lemma 1, bounded-approximate variant (`main.tex:622-626`)**: if `d` is `ApproxAdmissible`
with tolerance `ε` on an over-approximation `S` of `exactReachableBasis V R`, then every output
probability shifts by at most `2 * ε`. -/
theorem gate_soundness_approx {M : Finset (Fin n)} {R S : Set (Fin n → Bool)}
    {V W d : Circuit n} {g : PlacedGate n} {ε : ℝ}
    (hS : exactReachableBasis V R ⊆ S)
    (hadm : ApproxAdmissible M S g W d ε) :
    ∀ x ∈ R, ∀ y : M → Bool,
      |outputProb (V ++ d ++ W) M x y - outputProb (V ++ [g] ++ W) M x y| ≤ 2 * ε := by
  refine hadm.elim fun _ D _ hnorm hunobs x hx y ↦ ?_
  have hφ_mem : V.run x ∈ reachableSubspace S := run_mem_reachableSubspace_of_subset hS hx
  have hφ_norm : ‖V.run x‖ = 1 := V.norm_run x
  have hrunC : (V ++ [g] ++ W).run x = W.eval (g.eval (V.run x)) := by
    simp [Circuit.run, Circuit.eval_append]
  have hrunC' : (V ++ d ++ W).run x = W.eval (d.eval (V.run x)) := by
    simp [Circuit.run, Circuit.eval_append]
  set ψ₁ : Qubits n := W.eval (d.eval (V.run x))
  set ψ₂ : Qubits n := W.eval (unitaryEquiv D (g.eval (V.run x)))
  set ψ₃ : Qubits n := W.eval (g.eval (V.run x))
  have hψ₁ : ‖ψ₁‖ = 1 := by simp [ψ₁, hφ_norm]
  have hψ₂ : ‖ψ₂‖ = 1 := by
    simp [ψ₂, (unitaryEquiv D).norm_map, g.eval.norm_map, hφ_norm]
  have hterm1 : |stateOutputProb M ψ₁ y - stateOutputProb M ψ₂ y| ≤ ε := by
    have hdist : |stateOutputProb M ψ₁ y - stateOutputProb M ψ₂ y| ≤ ‖ψ₁ - ψ₂‖ := by
      rw [stateOutputProb_eq_measureProb, stateOutputProb_eq_measureProb]
      exact abs_measureProb_sub_le_norm_sub hψ₁ hψ₂ (outputFiber M y)
    have hW : ‖ψ₁ - ψ₂‖ = ‖d.eval (V.run x) - unitaryEquiv D (g.eval (V.run x))‖ := by
      rw [← map_sub W.eval, Circuit.norm_eval]
    exact hdist.trans (hW.le.trans (hnorm (V.run x) hφ_mem hφ_norm))
  have hterm2 : |stateOutputProb M ψ₂ y - stateOutputProb M ψ₃ y| ≤ ε :=
    hunobs (V.run x) hφ_mem hφ_norm y
  rw [outputProb_eq_stateOutputProb, outputProb_eq_stateOutputProb, hrunC', hrunC]
  calc
    |stateOutputProb M ψ₁ y - stateOutputProb M ψ₃ y|
        = |(stateOutputProb M ψ₁ y - stateOutputProb M ψ₂ y) +
            (stateOutputProb M ψ₂ y - stateOutputProb M ψ₃ y)| := by ring_nf
    _ ≤ |stateOutputProb M ψ₁ y - stateOutputProb M ψ₂ y| +
          |stateOutputProb M ψ₂ y - stateOutputProb M ψ₃ y| := abs_add_le _ _
    _ ≤ ε + ε := add_le_add hterm1 hterm2
    _ = 2 * ε := by ring

/-- Sharper single-step total-variation distance bound for pure reachable-subspace approximation:
if `‖d.eval ψ - g.eval ψ‖ ≤ ε` for all unit `ψ ∈ reachableSubspace S`, then the output
distributions have total variation distance at most `ε` (and each output probability shifts by
at most `ε`). -/
theorem gate_soundness_approx_dist {M : Finset (Fin n)} {R S : Set (Fin n → Bool)}
    {V W d : Circuit n} {g : PlacedGate n} {ε : ℝ}
    (hS : exactReachableBasis V R ⊆ S)
    (hnorm : ∀ ψ ∈ reachableSubspace S, ‖ψ‖ = 1 → ‖d.eval ψ - g.eval ψ‖ ≤ ε) :
    ∀ x ∈ R, dist (outputPMF (V ++ d ++ W) M x) (outputPMF (V ++ [g] ++ W) M x) ≤ ε := by
  intro x hx
  have hφ_mem : V.run x ∈ reachableSubspace S := run_mem_reachableSubspace_of_subset hS hx
  have hφ_norm : ‖V.run x‖ = 1 := V.norm_run x
  have hrunC : (V ++ [g] ++ W).run x = W.eval (g.eval (V.run x)) := by
    simp [Circuit.run, Circuit.eval_append]
  have hrunC' : (V ++ d ++ W).run x = W.eval (d.eval (V.run x)) := by
    simp [Circuit.run, Circuit.eval_append]
  calc
    dist (outputPMF (V ++ d ++ W) M x) (outputPMF (V ++ [g] ++ W) M x)
        ≤ ‖(V ++ d ++ W).run x - (V ++ [g] ++ W).run x‖ := dist_outputPMF_le_norm_sub _ _ M x
    _ = ‖W.eval (d.eval (V.run x) - g.eval (V.run x))‖ := by rw [hrunC', hrunC, map_sub]
    _ = ‖d.eval (V.run x) - g.eval (V.run x)‖ := Circuit.norm_eval W _
    _ ≤ ε := hnorm (V.run x) hφ_mem hφ_norm

/-! ### Lemma 2 (`lem:over`, `main.tex:658-681`): Reachable over-approximation soundness -/

/-- **Lemma 2 (`lem:over`, `main.tex:658-664`)**: if `S ⊆ S'` and `d` is admissible on the
over-approximation `S'`, then `d` is admissible on `S`. -/
theorem reachable_overapprox_soundness {M : Finset (Fin n)} {S S' : Set (Fin n → Bool)}
    {g : PlacedGate n} {W d : Circuit n}
    (hsub : S ⊆ S') (hadm : Admissible M S' g W d) :
    Admissible M S g W d :=
  hadm.elim
    (fun hE ↦ Admissible.of_exact M S g W d hE)
    (fun D hD hact hunobs ↦
      Admissible.of_phase D hD
        (fun x hx ↦ hact x (hsub hx))
        (fun ψ hψ hnorm y ↦ hunobs ψ (reachableSubspace_mono hsub hψ) hnorm y))

/-- Over-approximation monotonicity for bounded-approximate admissibility (`ApproxAdmissible`). -/
theorem reachable_overapprox_soundness_approx {M : Finset (Fin n)} {S S' : Set (Fin n → Bool)}
    {g : PlacedGate n} {W d : Circuit n} {ε : ℝ}
    (hsub : S ⊆ S') (hadm : ApproxAdmissible M S' g W d ε) :
    ApproxAdmissible M S g W d ε :=
  hadm.elim fun hε D hD hnorm hunobs ↦
    ApproxAdmissible.mk hε D hD
      (fun ψ hψ hnormψ ↦ hnorm ψ (reachableSubspace_mono hsub hψ) hnormψ)
      (fun ψ hψ hnormψ y ↦ hunobs ψ (reachableSubspace_mono hsub hψ) hnormψ y)

/-! ### Corollary 1 (`cor:approx`, `main.tex:629-649`): Bounded-approximate composition -/

/-- A single-gate bounded-approximate substitution step with reachable tolerance `ε`, possibly
certified against a sound over-approximation `S ⊇ exactReachableBasis V R`. -/
@[nolint defsWithUnderscore]
def ApproxStep (M : Finset (Fin n)) (R : Set (Fin n → Bool))
    (C C' : Circuit n) (ε : ℝ) : Prop :=
  ∃ V W d : Circuit n, ∃ g : PlacedGate n, ∃ S : Set (Fin n → Bool),
    C = V ++ [g] ++ W ∧ C' = V ++ d ++ W ∧
      exactReachableBasis V R ⊆ S ∧ ApproxAdmissible M S g W d ε

/-- Constructor for `ApproxStep`, preserving abstraction across modules. -/
theorem ApproxStep.mk {M : Finset (Fin n)} {R : Set (Fin n → Bool)}
    {C C' : Circuit n} {ε : ℝ} (V W d : Circuit n) (g : PlacedGate n) (S : Set (Fin n → Bool))
    (hC : C = V ++ [g] ++ W) (hC' : C' = V ++ d ++ W)
    (hS : exactReachableBasis V R ⊆ S) (hadm : ApproxAdmissible M S g W d ε) :
    ApproxStep M R C C' ε :=
  ⟨V, W, d, g, S, hC, hC', hS, hadm⟩

/-- **Corollary 1 (`cor:approx`, `main.tex:629-640`)**: across a sequence of `m` single-gate
bounded-approximate substitutions `C 0 → C 1 → ⋯ → C m` with per-step tolerances `ε i`, every
output probability of `C m` deviates from `C 0` by at most `2 ∑ i, ε i`. -/
theorem bounded_approx_composition {M : Finset (Fin n)} {R : Set (Fin n → Bool)}
    {m : ℕ} (C : Fin (m + 1) → Circuit n) (ε : Fin m → ℝ)
    (hsteps : ∀ i : Fin m, ApproxStep M R (C i.castSucc) (C i.succ) (ε i)) :
    ∀ x ∈ R, ∀ y : M → Bool,
      |outputProb (C (Fin.last m)) M x y - outputProb (C 0) M x y| ≤ 2 * ∑ i : Fin m, ε i := by
  induction m with
  | zero =>
    intro x _ y
    simp
  | succ k ih =>
    intro x hx y
    let C' : Fin (k + 1) → Circuit n := fun i ↦ C i.castSucc
    let ε' : Fin k → ℝ := fun i ↦ ε i.castSucc
    have hprev := ih C' ε' (fun i ↦ hsteps i.castSucc) x hx y
    have hlast_step : ApproxStep M R (C (Fin.last k).castSucc) (C (Fin.last k).succ)
        (ε (Fin.last k)) := hsteps (Fin.last k)
    rcases hlast_step with ⟨V, W, d, g, S, hC_eq, hC'_eq, hS, hadm⟩
    have hstep_bound :
        |outputProb (C (Fin.last (k + 1))) M x y -
          outputProb (C (Fin.last k).castSucc) M x y| ≤ 2 * ε (Fin.last k) := by
      have hsucc : (Fin.last k).succ = Fin.last (k + 1) := rfl
      rw [← hsucc, hC'_eq, hC_eq]
      exact gate_soundness_approx hS hadm x hx y
    have hsum : ∑ i : Fin (k + 1), ε i = (∑ i : Fin k, ε' i) + ε (Fin.last k) :=
      Fin.sum_univ_castSucc ε
    calc
      |outputProb (C (Fin.last (k + 1))) M x y - outputProb (C 0) M x y|
          = |(outputProb (C (Fin.last (k + 1))) M x y -
                outputProb (C (Fin.last k).castSucc) M x y) +
              (outputProb (C (Fin.last k).castSucc) M x y - outputProb (C 0) M x y)| := by
            ring_nf
      _ ≤ |outputProb (C (Fin.last (k + 1))) M x y -
              outputProb (C (Fin.last k).castSucc) M x y| +
            |outputProb (C (Fin.last k).castSucc) M x y - outputProb (C 0) M x y| :=
          abs_add_le _ _
      _ ≤ 2 * ε (Fin.last k) + 2 * ∑ i : Fin k, ε' i := add_le_add hstep_bound hprev
      _ = 2 * ∑ i : Fin (k + 1), ε i := by rw [hsum]; ring

/-- Pure reachable-subspace norm-bound substitution step (special case of `ApproxStep` with
`D = 1`). -/
@[nolint defsWithUnderscore]
def ApproxNormStep (R : Set (Fin n → Bool))
    (C C' : Circuit n) (ε : ℝ) : Prop :=
  ∃ V W d : Circuit n, ∃ g : PlacedGate n, ∃ S : Set (Fin n → Bool),
    C = V ++ [g] ++ W ∧ C' = V ++ d ++ W ∧
      exactReachableBasis V R ⊆ S ∧
      0 ≤ ε ∧ ∀ ψ ∈ reachableSubspace S, ‖ψ‖ = 1 → ‖d.eval ψ - g.eval ψ‖ ≤ ε

/-- Total variation distance composition bound for pure reachable-subspace approximations:
`dist (outputPMF (C m) M x) (outputPMF (C 0) M x) ≤ ∑ i, ε i`. -/
theorem bounded_approx_composition_dist {M : Finset (Fin n)} {R : Set (Fin n → Bool)}
    {m : ℕ} (C : Fin (m + 1) → Circuit n) (ε : Fin m → ℝ)
    (hsteps : ∀ i : Fin m, ApproxNormStep R (C i.castSucc) (C i.succ) (ε i)) :
    ∀ x ∈ R, dist (outputPMF (C (Fin.last m)) M x) (outputPMF (C 0) M x) ≤ ∑ i : Fin m, ε i := by
  induction m with
  | zero =>
    intro x _
    simp
  | succ k ih =>
    intro x hx
    let C' : Fin (k + 1) → Circuit n := fun i ↦ C i.castSucc
    let ε' : Fin k → ℝ := fun i ↦ ε i.castSucc
    have hprev := ih C' ε' (fun i ↦ hsteps i.castSucc) x hx
    rcases hsteps (Fin.last k) with ⟨V, W, d, g, S, hC_eq, hC'_eq, hS, _, hnorm⟩
    have hstep :
        dist (outputPMF (C (Fin.last (k + 1))) M x)
          (outputPMF (C (Fin.last k).castSucc) M x) ≤ ε (Fin.last k) := by
      have hsucc : (Fin.last k).succ = Fin.last (k + 1) := rfl
      rw [← hsucc, hC'_eq, hC_eq]
      exact gate_soundness_approx_dist hS hnorm x hx
    have hsum : ∑ i : Fin (k + 1), ε i = (∑ i : Fin k, ε' i) + ε (Fin.last k) :=
      Fin.sum_univ_castSucc ε
    calc
      dist (outputPMF (C (Fin.last (k + 1))) M x) (outputPMF (C 0) M x)
          ≤ dist (outputPMF (C (Fin.last (k + 1))) M x)
              (outputPMF (C (Fin.last k).castSucc) M x) +
            dist (outputPMF (C (Fin.last k).castSucc) M x) (outputPMF (C 0) M x) :=
          dist_triangle _ _ _
      _ ≤ ε (Fin.last k) + ∑ i : Fin k, ε' i := add_le_add hstep hprev
      _ = ∑ i : Fin (k + 1), ε i := by rw [hsum, add_comm]

/-! ### Theorem 1 (`thm:sound`, `main.tex:683-718`): Compositional soundness of the pass -/

/-- The all-exact decomposed circuit `C₀^{ex}` obtained by replacing every gate `g` in `C` with
a chosen exact decomposition `exactDecomp g`. -/
@[nolint defsWithUnderscore]
def allExact (C : Circuit n) (exactDecomp : PlacedGate n → Circuit n) : Circuit n :=
  C.flatMap exactDecomp

/-- Replacing every gate by an exact decomposition preserves the exact circuit unitary. -/
theorem allExact_matrix_eq (C : Circuit n) (exactDecomp : PlacedGate n → Circuit n)
    (hexact : ∀ g ∈ C, (exactDecomp g).matrix = g.matrix) :
    (allExact C exactDecomp).matrix = C.matrix := by
  induction C with
  | nil =>
    simp [allExact]
  | cons g rest ih =>
    have hg : (exactDecomp g).matrix = g.matrix := hexact g (List.mem_cons_self ..)
    have hrest : ∀ g' ∈ rest, (exactDecomp g').matrix = g'.matrix :=
      fun g' hg' ↦ hexact g' (List.mem_cons_of_mem g hg')
    simp only [allExact, List.flatMap_cons, Circuit.matrix_append, Circuit.matrix_cons]
    change (allExact rest exactDecomp).matrix * (exactDecomp g).matrix = _
    rw [ih hrest, hg]

/-- The original circuit `C` is observationally equivalent to its all-exact decomposition
`allExact C exactDecomp`. -/
theorem allExact_obsEquiv {M : Finset (Fin n)} {R : Set (Fin n → Bool)}
    (C : Circuit n) (exactDecomp : PlacedGate n → Circuit n)
    (hexact : ∀ g ∈ C, (exactDecomp g).matrix = g.matrix) :
    ObsEquiv M R C (allExact C exactDecomp) :=
  obsEquiv_of_matrix_eq (allExact_matrix_eq C exactDecomp hexact).symm

/-- A single verified substitution step `C → C'` replacing one gate `g` by a decomposition `d`
that is admissible against a sound over-approximation `S ⊇ exactReachableBasis V R`. -/
@[nolint defsWithUnderscore]
def AdmissibleStep (M : Finset (Fin n)) (R : Set (Fin n → Bool)) (C C' : Circuit n) : Prop :=
  ∃ V W d : Circuit n, ∃ g : PlacedGate n, ∃ S : Set (Fin n → Bool),
    C = V ++ [g] ++ W ∧ C' = V ++ d ++ W ∧
      exactReachableBasis V R ⊆ S ∧ Admissible M S g W d

/-- Constructor for `AdmissibleStep`, preserving abstraction across modules. -/
theorem AdmissibleStep.mk {M : Finset (Fin n)} {R : Set (Fin n → Bool)}
    {C C' : Circuit n} (V W d : Circuit n) (g : PlacedGate n) (S : Set (Fin n → Bool))
    (hC : C = V ++ [g] ++ W) (hC' : C' = V ++ d ++ W)
    (hS : exactReachableBasis V R ⊆ S) (hadm : Admissible M S g W d) :
    AdmissibleStep M R C C' :=
  ⟨V, W, d, g, S, hC, hC', hS, hadm⟩

/-- Every single `AdmissibleStep` preserves observational equivalence on `R`. -/
theorem obsEquiv_of_admissibleStep {M : Finset (Fin n)} {R : Set (Fin n → Bool)}
    {C C' : Circuit n} (hstep : AdmissibleStep M R C C') :
    ObsEquiv M R C C' := by
  rcases hstep with ⟨V, W, d, g, S, rfl, rfl, hS, hadm⟩
  exact gate_soundness_of_overapprox hS hadm

/-- **Theorem 1 (`thm:sound`, `main.tex:683-694`)**: if `C₀ → C₁ → ⋯ → Cₖ` is a sequence of
single-gate substitutions, each admissible against a sound over-approximation of its reachable
basis set, then the emitted circuit `Cₖ` is observationally equivalent on `R` to the all-exact
circuit `allExact C₀ exactDecomp`. -/
theorem compositional_soundness {M : Finset (Fin n)} {R : Set (Fin n → Bool)}
    {k : ℕ} (C : Fin (k + 1) → Circuit n) (exactDecomp : PlacedGate n → Circuit n)
    (hexact : ∀ g ∈ C 0, (exactDecomp g).matrix = g.matrix)
    (hsteps : ∀ i : Fin k, AdmissibleStep M R (C i.castSucc) (C i.succ)) :
    ObsEquiv M R (C (Fin.last k)) (allExact (C 0) exactDecomp) := by
  have hchain : ObsEquiv M R (C 0) (C (Fin.last k)) := by
    induction k with
    | zero => exact ObsEquiv.refl M R (C 0)
    | succ m ih =>
      have hprev : ObsEquiv M R (C 0) (C (Fin.last m).castSucc) :=
        ih (fun i ↦ C i.castSucc) hexact (fun i ↦ hsteps i.castSucc)
      have hlast : ObsEquiv M R (C (Fin.last m).castSucc) (C (Fin.last (m + 1))) :=
        obsEquiv_of_admissibleStep (hsteps (Fin.last m))
      exact hprev.trans hlast
  exact hchain.symm.trans (allExact_obsEquiv (C 0) exactDecomp hexact)

/-- Reflexive-transitive closure form of Theorem 1 (`thm:sound`). -/
theorem compositional_soundness_reflTransGen {M : Finset (Fin n)} {R : Set (Fin n → Bool)}
    {C₀ Ck : Circuit n} (exactDecomp : PlacedGate n → Circuit n)
    (hexact : ∀ g ∈ C₀, (exactDecomp g).matrix = g.matrix)
    (hsteps : Relation.ReflTransGen (AdmissibleStep M R) C₀ Ck) :
    ObsEquiv M R Ck (allExact C₀ exactDecomp) := by
  have hchain : ObsEquiv M R C₀ Ck := by
    induction hsteps with
    | refl => exact ObsEquiv.refl M R C₀
    | tail _ hstep ih => exact ih.trans (obsEquiv_of_admissibleStep hstep)
  exact hchain.symm.trans (allExact_obsEquiv C₀ exactDecomp hexact)

/-! ### Formalization Note: Counterexample to literal basis-state `def:adm` (P)(ii) -/

/-- Under the literal basis-state quantification of `def:adm` (P)(ii), ANY diagonal unitary `D`
applied after ANY basis-permuting gate `g` (in particular any Toffoli) is automatically
unobservable on every single computational basis state `ket x`, regardless of the suffix `W`. -/
theorem diagonal_phase_unobservable_on_basis (M : Finset (Fin n))
    {D : unitaryGroup (Fin n → Bool) ℂ} (hD : IsDiagonalUnitary D)
    {g : PlacedGate n} (hg : IsBasisPermGate g) (W : Circuit n) (x : Fin n → Bool)
    (y : M → Bool) :
    stateOutputProb M (W.eval (unitaryEquiv D (g.eval (ket x)))) y =
      stateOutputProb M (W.eval (g.eval (ket x))) y := by
  refine hg.elim fun σ hσ ↦ ?_
  rw [hσ x, unitaryEquiv_ket_of_isDiagonalUnitary hD, map_smul]
  exact stateOutputProb_smul_of_norm_eq_one M (norm_diag_of_isDiagonalUnitary hD (σ x)) _ y

/-- Positive scope characterization: when the prefix `V` maps every reachable input `x ∈ R` to a
single computational basis state (e.g., a purely classical reversible prefix), literal basis-state
admissibility `AdmissibleLiteral` does imply observational equivalence. -/
theorem gate_soundness_literal_of_classical_prefix {M : Finset (Fin n)} {R : Set (Fin n → Bool)}
    {V W d : Circuit n} {g : PlacedGate n}
    (hclass : ∀ x ∈ R, ∃ x' : Fin n → Bool, V.run x = ket x')
    (hadm : AdmissibleLiteral M (exactReachableBasis V R) g W d) :
    ObsEquiv M R (V ++ [g] ++ W) (V ++ d ++ W) := by
  refine hadm.elim ?_ ?_
  · intro hmat
    refine obsEquiv_of_matrix_eq ?_
    simp [Circuit.matrix_append, hmat]
  · intro D _ hact hunobs
    refine ObsEquiv.of_forall fun x hx y ↦ ?_
    rcases hclass x hx with ⟨x', hx'⟩
    have hx'_mem : x' ∈ exactReachableBasis V R := by
      rw [mem_exactReachableBasis_iff]
      refine ⟨x, hx, ?_⟩
      simp [hx']
    have hrunC : (V ++ [g] ++ W).run x = W.eval (g.eval (ket x')) := by
      simp only [Circuit.run, Circuit.eval_append, Circuit.eval_cons, Circuit.eval_nil]
      change W.eval (g.eval (V.run x)) = W.eval (g.eval (ket x'))
      rw [hx']
    have hrunC' : (V ++ d ++ W).run x = W.eval (d.eval (ket x')) := by
      simp only [Circuit.run, Circuit.eval_append]
      change W.eval (d.eval (V.run x)) = W.eval (d.eval (ket x'))
      rw [hx']
    rw [outputProb_eq_stateOutputProb, outputProb_eq_stateOutputProb, hrunC, hrunC',
      hact x' hx'_mem]
    exact (hunobs x' hx'_mem y).symm

/-- Wire embedding placing a 1-qubit gate on qubit `2` of a 3-qubit register. -/
private def wire2Emb : Fin 1 ↪ Fin 3 :=
  ⟨fun _ ↦ 2, fun a b _ ↦ Subsingleton.elim a b⟩

/-- Placed Hadamard gate on qubit `2` of a 3-qubit register. -/
private noncomputable def hadamardOn2 : PlacedGate 3 :=
  ⟨1, Gate.hadamard, wire2Emb⟩

private theorem hadamardOn2_matrix_mul_self : hadamardOn2.matrix * hadamardOn2.matrix = 1 := by
  rw [hadamardOn2, PlacedGate.matrix, ← map_mul, Gate.hadamard_mul_self, map_one]

private theorem hadamardOn2_eval_ket (b : Bool) :
    hadamardOn2.eval (ket ![true, true, b]) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (ket ![true, true, false] + (if b then (-1 : ℂ) else 1) • ket ![true, true, true]) := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
  change (if ∀ j : Fin 3, (¬∃ i : Fin 1, wire2Emb i = j) →
        y j = (![true, true, b] : Fin 3 → Bool) j
      then (Gate.hadamard : Matrix _ _ ℂ) (y ∘ wire2Emb)
        ((![true, true, b] : Fin 3 → Bool) ∘ wire2Emb)
      else 0) = _
  have hnot : (∀ j : Fin 3, (¬∃ i : Fin 1, wire2Emb i = j) →
      y j = (![true, true, b] : Fin 3 → Bool) j) ↔ y 0 = true ∧ y 1 = true := by
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · exact h 0 (fun ⟨_, hi⟩ ↦ by change (2 : Fin 3) = 0 at hi; omega)
      · exact h 1 (fun ⟨_, hi⟩ ↦ by change (2 : Fin 3) = 1 at hi; omega)
    · rintro ⟨h0, h1⟩ j hj
      fin_cases j
      · exact h0
      · exact h1
      · exfalso; exact hj ⟨0, rfl⟩
  have hy0 : (y = ![true, true, false]) ↔ (y 0 = true ∧ y 1 = true ∧ y 2 = false) := by
    constructor
    · rintro rfl; simp
    · rintro ⟨h0, h1, h2⟩; funext i; fin_cases i <;> simp [h0, h1, h2]
  have hy1 : (y = ![true, true, true]) ↔ (y 0 = true ∧ y 1 = true ∧ y 2 = true) := by
    constructor
    · rintro rfl; simp
    · rintro ⟨h0, h1, h2⟩; funext i; fin_cases i <;> simp [h0, h1, h2]
  have hw : wire2Emb 0 = (2 : Fin 3) := rfl
  simp only [hnot, Gate.hadamard_apply, Function.comp_apply, hw, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_add,
    Pi.add_apply, smul_eq_mul, ket_apply, hy0, hy1]
  cases b <;> cases h0 : y 0 <;> cases h1 : y 1 <;> cases h2 : y 2 <;> simp

private theorem hadamardOn2_eval_ket_110 :
    hadamardOn2.eval (ket ![true, true, false]) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (ket ![true, true, false] + ket ![true, true, true]) := by
  simpa using hadamardOn2_eval_ket false

private theorem hadamardOn2_eval_ket_111 :
    hadamardOn2.eval (ket ![true, true, true]) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (ket ![true, true, false] - ket ![true, true, true]) := by
  simpa [sub_eq_add_neg] using hadamardOn2_eval_ket true

/-- Diagonal phase unitary `D = diag(1, …, 1, -1)` flipping the phase of `|1, 1, 1⟩` on 3 qubits. -/
private noncomputable def phase111 : unitaryGroup (Fin 3 → Bool) ℂ :=
  diagonalUnitary (fun x ↦ if x = ![true, true, true] then (-1 : ℂ) else 1) fun x ↦ by
    split_ifs <;> simp

/-- **Counterexample to Lemma 1 under the literal basis-state reading of `def:adm` (P)(ii)**
(`main.tex:554-575, 588-627`): on 3 qubits `(q₀, q₁, a)` with data qubits `(q₀, q₁)` free and
ancilla `a = 2` pinned to `|0⟩` (`R = {x | x 2 = false}`, measured qubit `M = {2}`), taking
prefix `V = [H_a]`, Toffoli `g = CCX(0, 1, 2)`, suffix `W = [H_a]`, and relative-phase Toffoli
`d` with `Ũ_d = D U_CCX` (`D = diag(1, …, 1, -1)`):
1. `R` is non-degenerate (`|1, 1, 0⟩ ∈ R`);
2. `d` satisfies `AdmissibleLiteral` on `exactReachableBasis V R` (indeed on `Set.univ`);
3. Yet `C = V ++ [g] ++ W` and `C' = V ++ d ++ W` are NOT observationally equivalent on `R`
   (`Pr_C[0 | 110] = 1 ≠ 0 = Pr_{C'}[0 | 110]`). -/
theorem gate_soundness_literal_counterexample :
    ∃ (M : Finset (Fin 3)) (R : Set (Fin 3 → Bool)) (V W d : Circuit 3) (g : PlacedGate 3),
      g = toffoliGate (Equiv.refl (Fin 3)).toEmbedding ∧
      R = { x : Fin 3 → Bool | x 2 = false } ∧
      (![true, true, false] : Fin 3 → Bool) ∈ R ∧
      AdmissibleLiteral M (exactReachableBasis V R) g W d ∧
      ¬ ObsEquiv M R (V ++ [g] ++ W) (V ++ d ++ W) := by
  let M : Finset (Fin 3) := {2}
  let R : Set (Fin 3 → Bool) := { x : Fin 3 → Bool | x 2 = false }
  let A : Fin 3 ↪ Fin 3 := (Equiv.refl (Fin 3)).toEmbedding
  let g : PlacedGate 3 := toffoliGate A
  let V : Circuit 3 := [hadamardOn2]
  let W : Circuit 3 := [hadamardOn2]
  let rpGate : PlacedGate 3 := ⟨3, phase111 * Gate.toffoli, A⟩
  let d : Circuit 3 := [rpGate]
  have hplaceA : ∀ U : Gate 3, place A U = U := fun U ↦ by
    apply Subtype.ext
    ext y x
    rw [place_apply]
    have hvac : ∀ j : Fin 3, (¬∃ i : Fin 3, A i = j) → y j = x j :=
      fun j hj ↦ absurd ⟨j, rfl⟩ hj
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hvac h]
    rfl
  have hrp_mat : d.matrix = phase111 * g.matrix := by
    simp only [d, Circuit.matrix_cons, Circuit.matrix_nil, one_mul, rpGate, g]
    rw [toffoliGate_matrix, PlacedGate.matrix, hplaceA, hplaceA]
  have hrp_eval : ∀ ψ : Qubits 3, d.eval ψ = unitaryEquiv phase111 (g.eval ψ) := fun ψ ↦ by
    simp only [Circuit.eval, PlacedGate.eval, hrp_mat, unitaryEquiv_mul]
  have hD : IsDiagonalUnitary phase111 := isDiagonalUnitary_diagonalUnitary _ _
  have hadmLit : AdmissibleLiteral M (exactReachableBasis V R) g W d :=
    AdmissibleLiteral.of_phase phase111 hD
      (fun x _ ↦ hrp_eval (ket x))
      (fun x _ y ↦ diagonal_phase_unobservable_on_basis M hD (isBasisPermGate_toffoliGate A) W x y)
  have hg_110 : g.eval (ket ![true, true, false]) = ket ![true, true, true] := by
    rw [show g = toffoliGate A from rfl, eval_toffoliGate_ket]
    congr 1; funext i; fin_cases i <;> simp [A, Function.update]
  have hg_111 : g.eval (ket ![true, true, true]) = ket ![true, true, false] := by
    rw [show g = toffoliGate A from rfl, eval_toffoliGate_ket]
    congr 1; funext i; fin_cases i <;> simp [A, Function.update]
  have hH_inv : ∀ ψ : Qubits 3, hadamardOn2.eval (hadamardOn2.eval ψ) = ψ := fun ψ ↦ by
    simp only [PlacedGate.eval, ← unitaryEquiv_mul, hadamardOn2_matrix_mul_self, unitaryEquiv_one]
  have hrunC : (V ++ [g] ++ W).run ![true, true, false] = ket ![true, true, false] := by
    simp only [Circuit.run, Circuit.eval_append, V, W, Circuit.eval_cons, Circuit.eval_nil]
    rw [hadamardOn2_eval_ket_110, map_smul, map_add, hg_110, hg_111, add_comm,
      ← hadamardOn2_eval_ket_110, hH_inv]
  have hrunC' : (V ++ d ++ W).run ![true, true, false] = ket ![true, true, true] := by
    simp only [Circuit.run, Circuit.eval_append, V, W, Circuit.eval_cons, Circuit.eval_nil]
    rw [hadamardOn2_eval_ket_110, hrp_eval, map_smul, map_smul, map_add, map_add, hg_110, hg_111,
      unitaryEquiv_ket_of_isDiagonalUnitary hD, unitaryEquiv_ket_of_isDiagonalUnitary hD]
    have h111 : (phase111 : Matrix _ _ ℂ) ![true, true, true] ![true, true, true] = -1 := by
      simp [phase111, diagonalUnitary_apply_diag]
    have h110 : (phase111 : Matrix _ _ ℂ) ![true, true, false] ![true, true, false] = 1 := by
      have hne : (![true, true, false] : Fin 3 → Bool) ≠ ![true, true, true] := by
        intro h; exact Bool.false_ne_true (congrFun h 2)
      simp [phase111, diagonalUnitary_apply_diag, hne]
    rw [h111, h110, neg_one_smul, one_smul, add_comm, ← sub_eq_add_neg,
      ← hadamardOn2_eval_ket_111, hH_inv]
  refine ⟨M, R, V, W, d, g, rfl, rfl, by simp [R], hadmLit, ?_⟩
  intro hobs
  let y0 : M → Bool := fun _ ↦ false
  have heq := hobs.apply (show (![true, true, false] : Fin 3 → Bool) ∈ R by simp [R]) y0
  rw [outputProb_eq_stateOutputProb, outputProb_eq_stateOutputProb, hrunC, hrunC',
    stateOutputProb_eq_measureProb, stateOutputProb_eq_measureProb,
    measureProb_ket, measureProb_ket] at heq
  have hmem0 : (![true, true, false] : Fin 3 → Bool) ∈ outputFiber M y0 := by
    rw [mem_outputFiber]
    funext ⟨i, hi⟩
    have hi2 : i = 2 := Finset.mem_singleton.mp hi
    subst hi2
    simp [readout_apply, y0]
  have hmem1 : (![true, true, true] : Fin 3 → Bool) ∉ outputFiber M y0 := by
    rw [mem_outputFiber]
    intro h
    have h2 := congrFun h ⟨2, Finset.mem_singleton_self 2⟩
    simp [readout_apply, y0] at h2
  simp [hmem0, hmem1] at heq

end Papers.arxiv_2606_31791
