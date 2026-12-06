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

public import Papers.arxiv_2606_31791.Soundness

/-!
# Context Analysis, Error-Budget Selection, Pass Soundness, and Running Examples

This module formalizes the remaining mathematical results of Bartkiewicz and Tulewicz,
*Context-Verified, Error-Budget-Aware Decomposition Selection for Toffoli Networks*
(`arXiv:2606.31791`), under standard Lean axioms:

* **Forward set-propagation reachability (Section 4.1, `main.tex:433-453`)**: `imgGate`,
  `forwardReach`, exactness on classical permutation gates (`imgGate_basisPerm_eq`), and soundness
  as an over-approximation (`exactReachableBasis_subset_forwardReach`).
* **Hardware error / fidelity model (Section 3.3, `main.tex:319-348`)**: `additiveInfidelity`,
  `exactInfidelity`, the union bound and quadratic error estimate
  (`additiveInfidelity_sub_exactInfidelity_le`), uniform-error order preservation
  (`uniform_infidelity_order_preserving`), heterogeneous counterexample
  (`heterogeneous_infidelity_not_order_preserving`), and gap-based order preservation
  (`heterogeneous_infidelity_order_preserving_of_gap`).
* **Error-budget selection (Section 4.2, `main.tex:455-483`)**: `circuitBudget` and global
  optimality of per-gate greedy selection in the separable regime (`separable_greedy_optimal`,
  `exists_separable_greedy_optimum`).
* **Structural reduction and Algorithm 1 (`alg:pass`, `main.tex:365-395`)**: adjacent Toffoli-pair
  annihilation (`annihilateAdjacentPairs_matrix_eq`), the verified selection pass (`verifiedPass`),
  its end-to-end observational equivalence for any sound (possibly incomplete) verifier
  (`verifiedPass_sound`), and its certified budget bound (`verifiedPassBudget_le_exact`).
* **Compute/uncompute cancellation & Figure 1 witnesses (Section 4.5, `main.tex:731-791`)**:
  `compute_uncompute_exact_cancel`, `fig1a_compute_uncompute_witness` (a concrete 4-qubit
  non-degenerate joint-hypothesis witness for `Admissible` and `compositional_soundness`),
  `fig1b_literal_hadamard_admissible` (showing the literal Fig. 1(b) circuit with `V = []` and
  `a = |0⟩` remains phase-unobservable), and `phase_sensitive_hadamard_not_admissible` (rejection
  when upstream superposition `V = [H_2]` reaches the downstream Hadamard).
* **Exact-on-reachable control-drop & `√2` deviation quantization (Section 5.2,
  `main.tex:1096-1157`)**: `control_drop_identity_admissible`, `control_drop_cnot_fst_admissible`,
  `control_drop_identity_deviation_quantized`, `control_drop_cnot_fst_deviation_quantized`, and
  `control_drop_identity_approx_threshold`.
-/

public section

namespace Papers.arxiv_2606_31791

open Cslib.Quantum Finset Matrix

variable {n : ℕ}

/-! ### Forward set-propagation reachability (Section 4.1, `main.tex:433-453`) -/

/-- Basis-state support image of a set `S` under a single placed gate `g`: all basis states `y`
receiving nonzero transition amplitude from some `x ∈ S`. -/
@[nolint defsWithUnderscore]
def imgGate (g : PlacedGate n) (S : Set (Fin n → Bool)) : Set (Fin n → Bool) :=
  { y : Fin n → Bool | ∃ x ∈ S, (g.matrix : Matrix _ _ ℂ) y x ≠ 0 }

/-- Forward set-propagation through a circuit `C`, updating the support set gate-by-gate. -/
@[nolint defsWithUnderscore]
def forwardReach : Circuit n → Set (Fin n → Bool) → Set (Fin n → Bool)
  | [], S => S
  | g :: rest, S => forwardReach rest (imgGate g S)

theorem imgGate_mono (g : PlacedGate n) {S T : Set (Fin n → Bool)} (hST : S ⊆ T) :
    imgGate g S ⊆ imgGate g T := by
  rintro y ⟨x, hx, hne⟩
  exact ⟨x, hST hx, hne⟩

theorem forwardReach_mono (C : Circuit n) {S T : Set (Fin n → Bool)} (hST : S ⊆ T) :
    forwardReach C S ⊆ forwardReach C T := by
  induction C generalizing S T with
  | nil => exact hST
  | cons g rest ih => exact ih (imgGate_mono g hST)

theorem forwardReach_append (C₁ C₂ : Circuit n) (S : Set (Fin n → Bool)) :
    forwardReach (C₁ ++ C₂) S = forwardReach C₂ (forwardReach C₁ S) := by
  induction C₁ generalizing S with
  | nil => rfl
  | cons g rest ih => exact ih (imgGate g S)

/-- Single-gate soundness of forward set-propagation: if `ψ` is supported in `S`, then `g.eval ψ`
is supported in `imgGate g S`. -/
theorem eval_mem_reachableSubspace_imgGate (g : PlacedGate n) {S : Set (Fin n → Bool)}
    {ψ : Qubits n} (hψ : ψ ∈ reachableSubspace S) :
    g.eval ψ ∈ reachableSubspace (imgGate g S) := by
  rw [mem_reachableSubspace_iff] at hψ ⊢
  intro y hy
  rw [PlacedGate.eval, unitaryEquiv_apply, mulVec, dotProduct]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  by_cases hx : x ∈ S
  · have hzero : (g.matrix : Matrix _ _ ℂ) y x = 0 := by
      by_contra hne
      exact hy ⟨x, hx, hne⟩
    rw [hzero, zero_mul]
  · rw [hψ x hx, mul_zero]

/-- Multi-gate soundness of forward set-propagation: `V.eval` maps `reachableSubspace S` into
`reachableSubspace (forwardReach V S)`. -/
theorem eval_mem_reachableSubspace_forwardReach (V : Circuit n) {S : Set (Fin n → Bool)}
    {ψ : Qubits n} (hψ : ψ ∈ reachableSubspace S) :
    V.eval ψ ∈ reachableSubspace (forwardReach V S) := by
  induction V generalizing S ψ with
  | nil => simpa [forwardReach] using hψ
  | cons g rest ih =>
    rw [Circuit.eval_cons, forwardReach]
    exact ih (eval_mem_reachableSubspace_imgGate g hψ)

/-- **Soundness of forward set-propagation (`main.tex:450-453`)**: `forwardReach V R` is always a
superset of the exact reachable basis set `exactReachableBasis V R`. -/
theorem exactReachableBasis_subset_forwardReach (V : Circuit n) (R : Set (Fin n → Bool)) :
    exactReachableBasis V R ⊆ forwardReach V R := by
  intro y hy
  rw [mem_exactReachableBasis_iff] at hy
  rcases hy with ⟨x, hx, hne⟩
  have hmem : V.run x ∈ reachableSubspace (forwardReach V R) :=
    eval_mem_reachableSubspace_forwardReach V (ket_mem_reachableSubspace hx)
  by_contra hy_not
  exact hne ((mem_reachableSubspace_iff.mp hmem) y hy_not)

/-- **Exactness on classical reversible gates (`main.tex:440-441`)**: for any basis-permuting gate
`g` implementing permutation `σ`, `imgGate g S` equals the exact image `σ '' S`. -/
theorem imgGate_basisPerm_eq {g : PlacedGate n} {σ : Equiv.Perm (Fin n → Bool)}
    (hσ : ∀ x, g.eval (ket x) = ket (σ x)) (S : Set (Fin n → Bool)) :
    imgGate g S = σ '' S := by
  ext y
  constructor
  · rintro ⟨x, hx, hne⟩
    rw [← PlacedGate.eval_ket_apply, hσ x, ket_apply] at hne
    have hyx : y = σ x := by
      by_contra h
      exact hne (by simp [h])
    exact ⟨x, hx, hyx.symm⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x, hx, ?_⟩
    rw [← PlacedGate.eval_ket_apply, hσ x, ket_apply]
    simp

/-- Soundness of forward set-propagation combined with coarsening (`main.tex:446-453`) and
Lemma 2 (`lem:over`): certifying admissibility on any coarsened superset `Shat ⊇ forwardReach V R`
ensures observational equivalence. -/
theorem gate_soundness_of_forwardReach_coarsening {M : Finset (Fin n)}
    {R Shat : Set (Fin n → Bool)} {V W d : Circuit n} {g : PlacedGate n}
    (hcoarse : forwardReach V R ⊆ Shat)
    (hadm : Admissible M Shat g W d) :
    ObsEquiv M R (V ++ [g] ++ W) (V ++ d ++ W) :=
  gate_soundness_of_overapprox
    ((exactReachableBasis_subset_forwardReach V R).trans hcoarse) hadm

/-! ### Hardware error / fidelity model (Section 3.3, `main.tex:319-348`) -/

/-- First-order additive infidelity surrogate `I(d) = ∑_{e ∈ 2q(d)} ε_e` (`main.tex:325`). -/
@[nolint defsWithUnderscore]
def additiveInfidelity (errs : List ℝ) : ℝ :=
  errs.sum

/-- Exact multiplicative infidelity `1 - ∏_{e ∈ 2q(d)} (1 - ε_e)` under independent per-gate
depolarizing errors (`main.tex:337-338`). -/
@[nolint defsWithUnderscore]
def exactInfidelity (errs : List ℝ) : ℝ :=
  1 - (errs.map fun ε ↦ 1 - ε).prod

/-- Product survival probability lies in `[0, 1]` when each gate error lies in `[0, 1]`. -/
private theorem prod_one_sub_mem_Icc (errs : List ℝ)
    (herr : ∀ ε ∈ errs, 0 ≤ ε ∧ ε ≤ 1) :
    0 ≤ (errs.map fun ε ↦ 1 - ε).prod ∧ (errs.map fun ε ↦ 1 - ε).prod ≤ 1 := by
  induction errs with
  | nil => simp
  | cons a rest ih =>
    have ha := herr a (List.mem_cons_self ..)
    have hrest := ih (fun ε hε ↦ herr ε (List.mem_cons_of_mem a hε))
    simp only [List.map_cons, List.prod_cons]
    constructor
    · exact mul_nonneg (by linarith) hrest.1
    · nlinarith

/-- Union bound: exact multiplicative infidelity never exceeds the additive surrogate when
`ε_e ∈ [0, 1]`. -/
theorem exactInfidelity_le_additiveInfidelity (errs : List ℝ)
    (herr : ∀ ε ∈ errs, 0 ≤ ε ∧ ε ≤ 1) :
    exactInfidelity errs ≤ additiveInfidelity errs := by
  induction errs with
  | nil => simp [exactInfidelity, additiveInfidelity]
  | cons a rest ih =>
    have ha := herr a (List.mem_cons_self ..)
    have hrest_err : ∀ ε ∈ rest, 0 ≤ ε ∧ ε ≤ 1 :=
      fun ε hε ↦ herr ε (List.mem_cons_of_mem a hε)
    have hih := ih hrest_err
    have hprod := prod_one_sub_mem_Icc rest hrest_err
    simp only [exactInfidelity, additiveInfidelity, List.map_cons, List.prod_cons,
      List.sum_cons] at hih ⊢
    nlinarith

/-- **Quadratic approximation error (`main.tex:340-341`)**: for `ε_e ∈ [0, 1]`, the additive
surrogate `∑ ε_e` approximates `1 - ∏ (1 - ε_e)` from above with discrepancy at most
`(∑ ε_e)² / 2`. -/
theorem additiveInfidelity_sub_exactInfidelity_le (errs : List ℝ)
    (herr : ∀ ε ∈ errs, 0 ≤ ε ∧ ε ≤ 1) :
    0 ≤ additiveInfidelity errs - exactInfidelity errs ∧
      additiveInfidelity errs - exactInfidelity errs ≤ (additiveInfidelity errs) ^ 2 / 2 := by
  refine ⟨sub_nonneg.mpr (exactInfidelity_le_additiveInfidelity errs herr), ?_⟩
  induction errs with
  | nil => simp [exactInfidelity, additiveInfidelity]
  | cons a rest ih =>
    have ha := herr a (List.mem_cons_self ..)
    have hrest_err : ∀ ε ∈ rest, 0 ≤ ε ∧ ε ≤ 1 :=
      fun ε hε ↦ herr ε (List.mem_cons_of_mem a hε)
    have hih := ih hrest_err
    have hle := exactInfidelity_le_additiveInfidelity rest hrest_err
    simp only [exactInfidelity, additiveInfidelity, List.map_cons, List.prod_cons,
      List.sum_cons] at hih hle ⊢
    nlinarith [sq_nonneg a]

/-- **Order preservation under uniform two-qubit error rate (`main.tex:341-342`)**: when all
two-qubit gates share calibrated infidelity `p ∈ (0, 1)`, the additive surrogate and exact
multiplicative infidelity induce the same ordering (and both coincide with two-qubit gate count). -/
theorem uniform_infidelity_order_preserving {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k₁ k₂ : ℕ) :
    (additiveInfidelity (List.replicate k₁ p) ≤ additiveInfidelity (List.replicate k₂ p) ↔
      k₁ ≤ k₂) ∧
    (exactInfidelity (List.replicate k₁ p) ≤ exactInfidelity (List.replicate k₂ p) ↔
      k₁ ≤ k₂) := by
  have hadd : ∀ k : ℕ, additiveInfidelity (List.replicate k p) = (k : ℝ) * p := fun k ↦ by
    simp [additiveInfidelity]
  have hexact : ∀ k : ℕ, exactInfidelity (List.replicate k p) = 1 - (1 - p) ^ k := fun k ↦ by
    simp [exactInfidelity]
  constructor
  · rw [hadd, hadd]
    constructor
    · intro h
      have h' : (k₁ : ℝ) ≤ (k₂ : ℝ) := le_of_mul_le_mul_right h hp0
      exact Nat.cast_le.mp h'
    · intro h
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hp0.le
  · rw [hexact, hexact]
    constructor
    · intro h
      have hpow : (1 - p) ^ k₂ ≤ (1 - p) ^ k₁ := by linarith
      by_contra hlt
      have hk : k₂ < k₁ := Nat.lt_of_not_ge hlt
      have hstrict : (1 - p) ^ k₁ < (1 - p) ^ k₂ :=
        pow_lt_pow_right_of_lt_one₀ (by linarith) (by linarith) hk
      linarith
    · intro h
      have hpow : (1 - p) ^ k₂ ≤ (1 - p) ^ k₁ :=
        pow_le_pow_of_le_one (by linarith) (by linarith) h
      linarith

/-- **Failure of order preservation for heterogeneous error rates (`main.tex:340-342`)**:
for any `δ > 0`, there exist two gate-error lists with every entry in `(0, δ) ∩ (0, 1)` for
which the additive surrogate `additiveInfidelity` and exact multiplicative infidelity
`exactInfidelity` reverse their strict order. Thus exact order-preservation holds under uniform
error rates (`uniform_infidelity_order_preserving`) rather than arbitrary heterogeneous rates. -/
theorem heterogeneous_infidelity_not_order_preserving {δ : ℝ} (hδ : 0 < δ) :
    ∃ errs₁ errs₂ : List ℝ,
      (∀ ε ∈ errs₁, 0 < ε ∧ ε < δ ∧ ε < 1) ∧
      (∀ ε ∈ errs₂, 0 < ε ∧ ε < δ ∧ ε < 1) ∧
      additiveInfidelity errs₁ < additiveInfidelity errs₂ ∧
      exactInfidelity errs₂ < exactInfidelity errs₁ := by
  let r : ℝ := min (δ / 3) (1 / 4)
  have hr0 : 0 < r := lt_min (by positivity) (by norm_num)
  have hr_lt_delta3 : r ≤ δ / 3 := min_le_left _ _
  have hr_le_quarter : r ≤ 1 / 4 := min_le_right _ _
  let errs₁ : List ℝ := [2 * r - r ^ 2 / 2]
  let errs₂ : List ℝ := [r, r]
  refine ⟨errs₁, errs₂, ?_, ?_, ?_, ?_⟩
  · intro ε hε
    simp only [errs₁, List.mem_singleton] at hε
    subst hε
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  · intro ε hε
    simp only [errs₂, List.mem_cons, List.not_mem_nil, or_false] at hε
    rcases hε with rfl | rfl <;> exact ⟨hr0, by linarith, by linarith⟩
  · simp only [errs₁, errs₂, additiveInfidelity, List.sum_cons, List.sum_nil, add_zero]
    nlinarith
  · simp only [errs₁, errs₂, exactInfidelity, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    nlinarith

/-- **Approximate order preservation for heterogeneous rates (`main.tex:340-342`)**:
whenever the additive infidelity gap between `errs₁` and `errs₂` exceeds the quadratic bound
`(additiveInfidelity errs₂) ^ 2 / 2`, exact multiplicative infidelity preserves the ranking. -/
theorem heterogeneous_infidelity_order_preserving_of_gap {errs₁ errs₂ : List ℝ}
    (herr₁ : ∀ ε ∈ errs₁, 0 ≤ ε ∧ ε ≤ 1) (herr₂ : ∀ ε ∈ errs₂, 0 ≤ ε ∧ ε ≤ 1)
    (hgap : additiveInfidelity errs₁ + (additiveInfidelity errs₂) ^ 2 / 2 ≤
      additiveInfidelity errs₂) :
    exactInfidelity errs₁ ≤ exactInfidelity errs₂ := by
  have h₁ := exactInfidelity_le_additiveInfidelity errs₁ herr₁
  have h₂ := (additiveInfidelity_sub_exactInfidelity_le errs₂ herr₂).2
  linarith

/-! ### Error-budget selection and separable greedy optimality (Section 4.2, `main.tex:455-483`) -/

/-- Total circuit error budget `B(d) = ∑_g I(d_g)` (`main.tex:326, 460`). -/
@[nolint defsWithUnderscore]
def circuitBudget {ι α : Type*} [Fintype ι] (cost : α → ℝ) (choice : ι → α) : ℝ :=
  ∑ g : ι, cost (choice g)

/-- **Greedy is optimal in the separable case (`main.tex:463-473`)**: when admissible sets `A g`
are independent across gate sites `g : ι`, choosing a per-gate minimizer `dStar g ∈ A g` attains
the global minimum of the separable error budget `circuitBudget cost`. -/
theorem separable_greedy_optimal {ι α : Type*} [Fintype ι] (A : ι → Set α) (cost : α → ℝ)
    (dStar : ι → α)
    (hmin : ∀ g : ι, ∀ d ∈ A g, cost (dStar g) ≤ cost d)
    {d : ι → α} (hd : ∀ g : ι, d g ∈ A g) :
    circuitBudget cost dStar ≤ circuitBudget cost d :=
  Finset.sum_le_sum fun g _ ↦ hmin g (d g) (hd g)

/-- Existence of a globally budget-optimal selection whenever every site has a nonempty finite
admissible set `A g`. -/
theorem exists_separable_greedy_optimum {ι α : Type*} [Fintype ι] (A : ι → Finset α)
    (hA : ∀ g : ι, (A g).Nonempty) (cost : α → ℝ) :
    ∃ dStar : ι → α, (∀ g : ι, dStar g ∈ A g) ∧
      ∀ d : ι → α, (∀ g : ι, d g ∈ A g) → circuitBudget cost dStar ≤ circuitBudget cost d := by
  classical
  have hsite : ∀ g : ι, ∃ d₀ ∈ A g, ∀ d ∈ A g, cost d₀ ≤ cost d := fun g ↦
    Finset.exists_min_image (A g) cost (hA g)
  choose dStar hdStar_mem hdStar_min using hsite
  exact ⟨dStar, hdStar_mem, fun d hd ↦
    separable_greedy_optimal (fun g ↦ (A g : Set α)) cost dStar hdStar_min hd⟩

/-! ### Structural reduction and Algorithm 1 (`alg:pass`, `main.tex:365-395`) -/

/-- A pure Toffoli network represented as a list of 3-qubit wire embeddings. -/
@[nolint defsWithUnderscore]
abbrev ToffoliNetwork (n : ℕ) := List (Fin 3 ↪ Fin n)

/-- Realize a `ToffoliNetwork` as a quantum `Circuit n`. -/
@[nolint defsWithUnderscore]
noncomputable def toffoliNetworkToCircuit (net : ToffoliNetwork n) : Circuit n :=
  net.map toffoliGate

/-- Adjacent CCX-pair annihilation (`main.tex:365, 377-378`): cancel any two adjacent Toffoli
gates acting on the exact same ordered triple of wires. -/
@[nolint defsWithUnderscore]
def annihilateAdjacentPairs : ToffoliNetwork n → ToffoliNetwork n
  | [] => []
  | [A] => [A]
  | A :: B :: rest =>
    if (A : Fin 3 → Fin n) = (B : Fin 3 → Fin n) then
      annihilateAdjacentPairs rest
    else
      A :: annihilateAdjacentPairs (B :: rest)

/-- Adjacent Toffoli-pair annihilation preserves the exact circuit unitary. -/
theorem annihilateAdjacentPairs_matrix_eq (net : ToffoliNetwork n) :
    (toffoliNetworkToCircuit (annihilateAdjacentPairs net)).matrix =
      (toffoliNetworkToCircuit net).matrix := by
  match net with
  | [] => rfl
  | [_] => rfl
  | A :: B :: rest =>
    by_cases hAB : (A : Fin 3 → Fin n) = (B : Fin 3 → Fin n)
    · have hEq : A = B := DFunLike.coe_injective hAB
      subst hEq
      have ih := annihilateAdjacentPairs_matrix_eq rest
      simp only [annihilateAdjacentPairs, ↓reduceIte, toffoliNetworkToCircuit, List.map_cons,
        Circuit.matrix_cons] at ih ⊢
      rw [ih, mul_assoc, toffoliGate_matrix_mul_self, mul_one]
    · have ih := annihilateAdjacentPairs_matrix_eq (B :: rest)
      simp only [annihilateAdjacentPairs, hAB, ↓reduceIte, toffoliNetworkToCircuit, List.map_cons,
        Circuit.matrix_cons] at ih ⊢
      rw [ih]

/-- **Algorithm 1 (`alg:pass`, `main.tex:371-395`)**: recursive helper processing remaining gates
`rem` after committed prefix `acc`. At each gate `g`, it computes an over-approximated reachable
set `reach acc`, proposes a budget-selected decomposition `select acc g rest S`, runs the
per-instance verification gate `verify S g rest proposed`, and commits `proposed` iff it passes,
falling back to `exactDecomp g` otherwise. -/
@[nolint defsWithUnderscore]
def verifiedPassAux (reach : Circuit n → Set (Fin n → Bool))
    (select : Circuit n → PlacedGate n → Circuit n → Set (Fin n → Bool) → Circuit n)
    (verify : Set (Fin n → Bool) → PlacedGate n → Circuit n → Circuit n → Bool)
    (exactDecomp : PlacedGate n → Circuit n) :
    Circuit n → Circuit n → Circuit n
  | acc, [] => acc
  | acc, g :: rest =>
    let S := reach acc
    let proposed := select acc g rest S
    let chosen := if verify S g rest proposed then proposed else exactDecomp g
    verifiedPassAux reach select verify exactDecomp (acc ++ chosen) rest

/-- Run the verified decomposition pass on an input circuit `C₀`. -/
@[nolint defsWithUnderscore]
def verifiedPass (reach : Circuit n → Set (Fin n → Bool))
    (select : Circuit n → PlacedGate n → Circuit n → Set (Fin n → Bool) → Circuit n)
    (verify : Set (Fin n → Bool) → PlacedGate n → Circuit n → Circuit n → Bool)
    (exactDecomp : PlacedGate n → Circuit n) (C₀ : Circuit n) : Circuit n :=
  verifiedPassAux reach select verify exactDecomp [] C₀

/-- Auxiliary invariant: `verifiedPassAux` reaches its output from `acc ++ rem` via a sequence of
`AdmissibleStep` transitions whenever `reach` is a sound over-approximation and `verify` is a
sound (possibly incomplete) verifier. -/
private theorem verifiedPassAux_reflTransGen {M : Finset (Fin n)} {R : Set (Fin n → Bool)}
    (reach : Circuit n → Set (Fin n → Bool))
    (select : Circuit n → PlacedGate n → Circuit n → Set (Fin n → Bool) → Circuit n)
    (verify : Set (Fin n → Bool) → PlacedGate n → Circuit n → Circuit n → Bool)
    (exactDecomp : PlacedGate n → Circuit n)
    (hreach : ∀ V : Circuit n, exactReachableBasis V R ⊆ reach V)
    (hverify : ∀ S g W d, verify S g W d = true → Admissible M S g W d)
    (acc rem : Circuit n)
    (hexact : ∀ g ∈ rem, (exactDecomp g).matrix = g.matrix) :
    Relation.ReflTransGen (AdmissibleStep M R) (acc ++ rem)
      (verifiedPassAux reach select verify exactDecomp acc rem) := by
  induction rem generalizing acc with
  | nil =>
    simpa [verifiedPassAux] using Relation.ReflTransGen.refl
  | cons g rest ih =>
    simp only [verifiedPassAux]
    set S := reach acc
    set proposed := select acc g rest S
    set chosen := if verify S g rest proposed then proposed else exactDecomp g
    have hadm : Admissible M S g rest chosen := by
      by_cases hv : verify S g rest proposed = true
      · simp only [chosen, hv, ↓reduceIte]
        exact hverify S g rest proposed hv
      · simp only [chosen, hv, Bool.false_eq_true, ↓reduceIte]
        exact Admissible.of_exact M S g rest (exactDecomp g) (hexact g (List.mem_cons_self ..))
    have hstep : AdmissibleStep M R (acc ++ (g :: rest)) ((acc ++ chosen) ++ rest) :=
      AdmissibleStep.mk acc rest chosen g S (by simp) rfl (hreach acc) hadm
    have hrest_exact : ∀ g' ∈ rest, (exactDecomp g').matrix = g'.matrix :=
      fun g' hg' ↦ hexact g' (List.mem_cons_of_mem g hg')
    exact Relation.ReflTransGen.head hstep (ih (acc ++ chosen) hrest_exact)

/-- **End-to-end soundness of Algorithm 1 (`alg:pass` + `thm:sound`, `main.tex:371-395, 683-718,
1200-1209`)**: for ANY sound reachability over-approximation `reach` (e.g., `forwardReach`), ANY
budget selector `select`, and ANY sound (possibly incomplete, e.g. QCEC/ZX) verification gate
`verify`, the emitted circuit is observationally equivalent on `R` to `allExact C₀ exactDecomp`. -/
theorem verifiedPass_sound {M : Finset (Fin n)} {R : Set (Fin n → Bool)}
    (reach : Circuit n → Set (Fin n → Bool))
    (select : Circuit n → PlacedGate n → Circuit n → Set (Fin n → Bool) → Circuit n)
    (verify : Set (Fin n → Bool) → PlacedGate n → Circuit n → Circuit n → Bool)
    (exactDecomp : PlacedGate n → Circuit n) (C₀ : Circuit n)
    (hreach : ∀ V : Circuit n, exactReachableBasis V R ⊆ reach V)
    (hverify : ∀ S g W d, verify S g W d = true → Admissible M S g W d)
    (hexact : ∀ g ∈ C₀, (exactDecomp g).matrix = g.matrix) :
    ObsEquiv M R (verifiedPass reach select verify exactDecomp C₀) (allExact C₀ exactDecomp) := by
  have hrtg : Relation.ReflTransGen (AdmissibleStep M R) C₀
      (verifiedPass reach select verify exactDecomp C₀) := by
    simpa [verifiedPass] using
      verifiedPassAux_reflTransGen reach select verify exactDecomp hreach hverify [] C₀ hexact
  exact compositional_soundness_reflTransGen exactDecomp hexact hrtg

/-- Certified budget accumulator mirroring the final line of Algorithm 1 (`main.tex:393`). -/
@[nolint defsWithUnderscore]
def verifiedPassBudget (reach : Circuit n → Set (Fin n → Bool))
    (select : Circuit n → PlacedGate n → Circuit n → Set (Fin n → Bool) → Circuit n)
    (verify : Set (Fin n → Bool) → PlacedGate n → Circuit n → Circuit n → Bool)
    (exactDecomp : PlacedGate n → Circuit n) (cost : Circuit n → ℝ) :
    Circuit n → Circuit n → ℝ
  | _, [] => 0
  | acc, g :: rest =>
    let S := reach acc
    let proposed := select acc g rest S
    let chosen := if verify S g rest proposed then proposed else exactDecomp g
    cost chosen + verifiedPassBudget reach select verify exactDecomp cost (acc ++ chosen) rest

/-- When the selector never proposes a decomposition more expensive than `exactDecomp g`, the
certified error budget emitted by Algorithm 1 never exceeds the all-exact budget. -/
theorem verifiedPassBudget_le_exact (reach : Circuit n → Set (Fin n → Bool))
    (select : Circuit n → PlacedGate n → Circuit n → Set (Fin n → Bool) → Circuit n)
    (verify : Set (Fin n → Bool) → PlacedGate n → Circuit n → Circuit n → Bool)
    (exactDecomp : PlacedGate n → Circuit n) (cost : Circuit n → ℝ)
    (hselect : ∀ acc g rest S, cost (select acc g rest S) ≤ cost (exactDecomp g))
    (acc rem : Circuit n) :
    verifiedPassBudget reach select verify exactDecomp cost acc rem ≤
      (rem.map fun g ↦ cost (exactDecomp g)).sum := by
  induction rem generalizing acc with
  | nil => simp [verifiedPassBudget]
  | cons g rest ih =>
    simp only [verifiedPassBudget, List.map_cons, List.sum_cons]
    set S := reach acc
    set proposed := select acc g rest S
    set chosen := if verify S g rest proposed then proposed else exactDecomp g
    have hchosen : cost chosen ≤ cost (exactDecomp g) := by
      by_cases hv : verify S g rest proposed = true
      · simp only [chosen, hv, ↓reduceIte]
        exact hselect acc g rest S
      · simp [chosen, hv]
    exact add_le_add hchosen (ih (acc ++ chosen))

/-- Full pipeline soundness on a `ToffoliNetwork`: structural reduction (`annihilateAdjacentPairs`)
followed by `verifiedPass` preserves observational equivalence with `allExact`. -/
theorem structuralReduce_and_verifiedPass_sound {M : Finset (Fin n)} {R : Set (Fin n → Bool)}
    (reach : Circuit n → Set (Fin n → Bool))
    (select : Circuit n → PlacedGate n → Circuit n → Set (Fin n → Bool) → Circuit n)
    (verify : Set (Fin n → Bool) → PlacedGate n → Circuit n → Circuit n → Bool)
    (exactDecomp : PlacedGate n → Circuit n) (net : ToffoliNetwork n)
    (hreach : ∀ V : Circuit n, exactReachableBasis V R ⊆ reach V)
    (hverify : ∀ S g W d, verify S g W d = true → Admissible M S g W d)
    (hexact : ∀ g : PlacedGate n, (exactDecomp g).matrix = g.matrix) :
    ObsEquiv M R
      (verifiedPass reach select verify exactDecomp
        (toffoliNetworkToCircuit (annihilateAdjacentPairs net)))
      (allExact (toffoliNetworkToCircuit net) exactDecomp) := by
  have h1 := verifiedPass_sound reach select verify exactDecomp
    (toffoliNetworkToCircuit (annihilateAdjacentPairs net)) hreach hverify (fun g _ ↦ hexact g)
  have h2 : ObsEquiv M R (allExact (toffoliNetworkToCircuit (annihilateAdjacentPairs net))
      exactDecomp) (toffoliNetworkToCircuit (annihilateAdjacentPairs net)) :=
    (allExact_obsEquiv _ exactDecomp (fun g _ ↦ hexact g)).symm
  have h3 : ObsEquiv M R (toffoliNetworkToCircuit (annihilateAdjacentPairs net))
      (toffoliNetworkToCircuit net) :=
    obsEquiv_of_matrix_eq (annihilateAdjacentPairs_matrix_eq net)
  have h4 : ObsEquiv M R (toffoliNetworkToCircuit net)
      (allExact (toffoliNetworkToCircuit net) exactDecomp) :=
    allExact_obsEquiv (toffoliNetworkToCircuit net) exactDecomp (fun g _ ↦ hexact g)
  exact ((h1.trans h2).trans h3).trans h4

/-! ### Compute/uncompute cancellation and Figure 1 running examples (Section 4.5) -/

/-- **Compute/uncompute exact phase cancellation (`main.tex:411-415, 724-726, 733-741`,
`1021-1027`)**: if `g` is self-inverse (`g.matrix * g.matrix = 1`, e.g. any Toffoli), `d₁`
implements `D g`, `d₂` implements `g D⁻¹` (the adjoint relative-phase decomposition), and the
middle circuit `mid` commutes with `D`, then replacing the pair `(g, g)` by `(d₁, d₂)` yields
exact unitary equivalence. -/
theorem compute_uncompute_exact_cancel {g : PlacedGate n} {mid d₁ d₂ : Circuit n}
    {D : unitaryGroup (Fin n → Bool) ℂ}
    (hd₁ : d₁.matrix = D * g.matrix)
    (hd₂ : d₂.matrix = g.matrix * D⁻¹)
    (hcomm : mid.matrix * D = D * mid.matrix) :
    Circuit.matrix (d₁ ++ mid ++ d₂) = Circuit.matrix ([g] ++ mid ++ [g]) := by
  simp only [Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil, one_mul, hd₁, hd₂]
  calc
    g.matrix * D⁻¹ * (mid.matrix * (D * g.matrix))
        = g.matrix * (D⁻¹ * (mid.matrix * D)) * g.matrix := by group
    _ = g.matrix * (D⁻¹ * (D * mid.matrix)) * g.matrix := by rw [hcomm]
    _ = g.matrix * (mid.matrix * g.matrix) := by group

/-- A placed CNOT (`CX`) gate on two distinct wires `A : Fin 2 ↪ Fin n`, reusing
`Cslib.Quantum.Gate.cnot`. -/
@[nolint defsWithUnderscore]
noncomputable def cnotGate (A : Fin 2 ↪ Fin n) : PlacedGate n :=
  ⟨2, Gate.cnot, A⟩

/-- Every placed CNOT gate is basis-permuting. -/
theorem isBasisPermGate_cnotGate (A : Fin 2 ↪ Fin n) : IsBasisPermGate (cnotGate A) :=
  isBasisPermGate_ofPerm _ A

/-- Basis-state action of a placed CNOT gate on wires `A = (c, t)`: flips target `A 1` iff
control `A 0` is `true`. -/
theorem eval_cnotGate_ket (A : Fin 2 ↪ Fin n) (x : Fin n → Bool) :
    (cnotGate A).eval (ket x) =
      ket (Function.update x (A 1) (x (A 1) ^^ x (A 0))) := by
  have h1 := PlacedGate.eval_ofPerm_ket
    (Function.Involutive.toPerm (fun v : Fin 2 → Bool ↦ Function.update v 1 (v 1 ^^ v 0))
      (fun v ↦ by funext i; fin_cases i <;> simp [Function.update])) A x
  change (cnotGate A).eval (ket x) = _ at h1
  rw [h1]
  congr 1
  funext j
  by_cases hj : ∃ i : Fin 2, A i = j
  · rcases hj with ⟨i, rfl⟩
    rw [splitEquiv_symm_apply_wire]
    change Function.update (x ∘ A) 1 ((x ∘ A) 1 ^^ (x ∘ A) 0) i = _
    fin_cases i
    · have h01 : A 0 ≠ A 1 := fun h ↦ by have := A.injective h; simp at this
      simp [Function.update, h01]
    · simp [Function.update]
  · rw [splitEquiv_symm_apply_of_not A _ _ j hj, splitEquiv_apply_snd]
    have hj1 : j ≠ A 1 := fun h ↦ hj ⟨1, h.symm⟩
    simp [Function.update, hj1]

/-- Any circuit made solely of basis-permuting gates conjugates every diagonal unitary to a
diagonal unitary. -/
theorem isDiagonalUnitary_conj_of_basisPerm_circuit (W : Circuit n)
    (hW : ∀ g ∈ W, IsBasisPermGate g) {D : unitaryGroup (Fin n → Bool) ℂ}
    (hD : IsDiagonalUnitary D) :
    IsDiagonalUnitary (W.matrix * D * W.matrix⁻¹) := by
  induction W generalizing D with
  | nil => simpa using hD
  | cons g rest ih =>
    have hg := hW g (List.mem_cons_self ..)
    have hrest : ∀ g' ∈ rest, IsBasisPermGate g' :=
      fun g' hg' ↦ hW g' (List.mem_cons_of_mem g hg')
    have hD' : IsDiagonalUnitary (g.matrix * D * g.matrix⁻¹) := hD.conj_basisPerm hg
    have hstep := ih hrest hD'
    have heq : Circuit.matrix (g :: rest) * D * (Circuit.matrix (g :: rest))⁻¹ =
        Circuit.matrix rest * (g.matrix * D * g.matrix⁻¹) * (Circuit.matrix rest)⁻¹ := by
      simp only [Circuit.matrix_cons, _root_.mul_inv_rev]
      group
    rwa [heq]

/-- If the suffix `W` consists solely of basis-permuting gates, then ANY diagonal phase `D` is
unobservable downstream of `g` on the entire state space (hence every relative-phase
decomposition `d` with `d.matrix = D * g.matrix` is `Admissible`). -/
theorem admissible_of_basisPerm_suffix {M : Finset (Fin n)} {S : Set (Fin n → Bool)}
    {g : PlacedGate n} {W d : Circuit n} {D : unitaryGroup (Fin n → Bool) ℂ}
    (hD : IsDiagonalUnitary D) (hW : ∀ g' ∈ W, IsBasisPermGate g')
    (hd : d.matrix = D * g.matrix) :
    Admissible M S g W d := by
  refine Admissible.of_phase D hD (fun x _ ↦ ?_) (fun ψ _ _ y ↦ ?_)
  · simp only [Circuit.eval, PlacedGate.eval, hd, unitaryEquiv_mul]
  · set D' : unitaryGroup (Fin n → Bool) ℂ := W.matrix * D * W.matrix⁻¹
    have hD' : IsDiagonalUnitary D' := isDiagonalUnitary_conj_of_basisPerm_circuit W hW hD
    have hcomm : W.eval (unitaryEquiv D (g.eval ψ)) = unitaryEquiv D' (W.eval (g.eval ψ)) := by
      simp only [Circuit.eval, ← unitaryEquiv_mul, D']
      congr 1
      group
    rw [hcomm, stateOutputProb_unitaryEquiv_of_isDiagonalUnitary M hD']

/-- Wire embedding `(0, 1, 2) ↪ Fin 4` for the 4-qubit running example (`fig:method`(a)). -/
@[nolint defsWithUnderscore]
def fig1aToffoliWires : Fin 3 ↪ Fin 4 :=
  ⟨fun i ↦ ⟨i.1, by omega⟩, fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩

/-- Wire embedding `(2, 3) ↪ Fin 4` for `CX(a, t)` in `fig:method`(a). -/
@[nolint defsWithUnderscore]
def fig1aCnotWires : Fin 2 ↪ Fin 4 :=
  ⟨fun i ↦ if i = 0 then 2 else 3, fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp at h ⊢⟩

/-- Margolus-style diagonal phase on qubits `(q₀, q₁, a)` of a 4-qubit register (independent of
target `t = 3`): puts `-1` when `q₀ = 1, q₁ = 0, a = 1`, and `+1` elsewhere. -/
private noncomputable def fig1aPhase : unitaryGroup (Fin 4 → Bool) ℂ :=
  diagonalUnitary (fun x ↦ if x 0 && !x 1 && x 2 then (-1 : ℂ) else 1) fun x ↦ by
    split_ifs <;> simp

/-- **Concrete 4-qubit non-degenerate witness for Figure 1(a) (`fig:method`(a), `main.tex:733-766`),
Lemma 1 (`lem:gate`), and Theorem 1 (`thm:sound`)**:
On 4 qubits `(q₀, q₁, a, t)` with ancilla `a = 2` pinned to `|0⟩`, measured qubit `M = {3}`, and
circuit `C₀ = [CCX(q₀, q₁, a), CX(a, t), CCX(q₀, q₁, a)]`, replacing the two Toffoli gates step
by step with the relative-phase decomposition `d₁ = D · U_CCX` and its adjoint
`d₂ = U_CCX · D⁻¹`:
1. Both steps are non-exact (`d₁.matrix ≠ g.matrix`) yet genuinely `AdmissibleStep`s;
2. The 2-step sequence satisfies `compositional_soundness` (`ObsEquiv M R C₂ C₀`);
3. The final circuit `C₂` achieves exact unitary cancellation `C₂.matrix = C₀.matrix`! -/
theorem fig1a_compute_uncompute_witness :
    ∃ (M : Finset (Fin 4)) (R : Set (Fin 4 → Bool)) (C : Fin 3 → Circuit 4),
      M = {3} ∧
      R = { x : Fin 4 → Bool | x 2 = false } ∧
      (∀ i : Fin 2, AdmissibleStep M R (C i.castSucc) (C i.succ)) ∧
      C 0 = [toffoliGate fig1aToffoliWires, cnotGate fig1aCnotWires,
        toffoliGate fig1aToffoliWires] ∧
      (C 1).matrix ≠ (C 0).matrix ∧
      (C 2).matrix = (C 0).matrix ∧
      ObsEquiv M R (C 2) (allExact (C 0) fun g ↦ [g]) := by
  let M : Finset (Fin 4) := {3}
  let R : Set (Fin 4 → Bool) := { x : Fin 4 → Bool | x 2 = false }
  let g : PlacedGate 4 := toffoliGate fig1aToffoliWires
  let cx : PlacedGate 4 := cnotGate fig1aCnotWires
  let id4 : Fin 4 ↪ Fin 4 := (Equiv.refl (Fin 4)).toEmbedding
  have hplace4 : ∀ U : Gate 4, place id4 U = U := fun U ↦ by
    apply Subtype.ext
    ext y x
    rw [place_apply]
    have hvac : ∀ j : Fin 4, (¬∃ i : Fin 4, id4 i = j) → y j = x j :=
      fun j hj ↦ absurd ⟨j, rfl⟩ hj
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hvac h]
    rfl
  let g1 : PlacedGate 4 := ⟨4, fig1aPhase * g.matrix, id4⟩
  let g2 : PlacedGate 4 := ⟨4, g.matrix * fig1aPhase⁻¹, id4⟩
  let d₁ : Circuit 4 := [g1]
  let d₂ : Circuit 4 := [g2]
  have hd₁ : d₁.matrix = fig1aPhase * g.matrix := by
    simp only [d₁, Circuit.matrix_cons, Circuit.matrix_nil, one_mul, g1, PlacedGate.matrix, hplace4]
  have hd₂ : d₂.matrix = g.matrix * fig1aPhase⁻¹ := by
    simp only [d₂, Circuit.matrix_cons, Circuit.matrix_nil, one_mul, g2, PlacedGate.matrix, hplace4]
  have hD : IsDiagonalUnitary fig1aPhase := isDiagonalUnitary_diagonalUnitary _ _
  have hD_inv : IsDiagonalUnitary fig1aPhase⁻¹ := hD.inv
  have hD'_diag : IsDiagonalUnitary (g.matrix * fig1aPhase⁻¹ * g.matrix⁻¹) :=
    hD_inv.conj_basisPerm (isBasisPermGate_toffoliGate fig1aToffoliWires)
  have hd₂_alt : d₂.matrix = (g.matrix * fig1aPhase⁻¹ * g.matrix⁻¹) * g.matrix := by
    rw [hd₂]; group
  let mid : Circuit 4 := [cx]
  have hcomm : mid.matrix * fig1aPhase = fig1aPhase * mid.matrix := by
    apply Subtype.ext
    ext y x
    have hact : ∀ z : Fin 4 → Bool,
        unitaryEquiv (mid.matrix * fig1aPhase) (ket z) =
          unitaryEquiv (fig1aPhase * mid.matrix) (ket z) := fun z ↦ by
      rw [unitaryEquiv_mul, unitaryEquiv_mul, unitaryEquiv_ket_of_isDiagonalUnitary hD, map_smul]
      have hmid_eval : ∀ ψ : Qubits 4, unitaryEquiv mid.matrix ψ = cx.eval ψ := fun ψ ↦ by
        simp [mid, PlacedGate.eval]
      rw [hmid_eval, show cx = cnotGate fig1aCnotWires from rfl, eval_cnotGate_ket,
        unitaryEquiv_ket_of_isDiagonalUnitary hD]
      congr 1
      have hc0 : fig1aCnotWires 0 = 2 := rfl
      have hc1 : fig1aCnotWires 1 = 3 := rfl
      rw [hc0, hc1]
      simp only [fig1aPhase, diagonalUnitary_apply_diag]
      have h03 : (0 : Fin 4) ≠ 3 := by decide
      have h13 : (1 : Fin 4) ≠ 3 := by decide
      have h23 : (2 : Fin 4) ≠ 3 := by decide
      simp [Function.update, h03, h13, h23]
    have hxy := congrArg (fun ψ : Qubits 4 ↦ ψ.ofLp y) (hact x)
    simpa [unitaryEquiv_apply, mulVec, dotProduct] using hxy
  let C : Fin 3 → Circuit 4
    | ⟨0, _⟩ => [g, cx, g]
    | ⟨1, _⟩ => d₁ ++ mid ++ [g]
    | ⟨2, _⟩ => d₁ ++ mid ++ d₂
  have hstep0 : AdmissibleStep M R (C 0) (C 1) := by
    refine AdmissibleStep.mk [] [cx, g] d₁ g Set.univ rfl rfl (Set.subset_univ _) ?_
    refine admissible_of_basisPerm_suffix hD ?_ hd₁
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact isBasisPermGate_cnotGate fig1aCnotWires
    · exact isBasisPermGate_toffoliGate fig1aToffoliWires
  have hstep1 : AdmissibleStep M R (C 1) (C 2) := by
    refine AdmissibleStep.mk (d₁ ++ mid) [] d₂ g Set.univ (by simp [C]) (by simp [C])
      (Set.subset_univ _) ?_
    exact admissible_of_basisPerm_suffix hD'_diag (fun _ hu ↦ by simp at hu) hd₂_alt
  have hsteps : ∀ i : Fin 2, AdmissibleStep M R (C i.castSucc) (C i.succ) := fun i ↦ by
    fin_cases i
    · exact hstep0
    · exact hstep1
  have hcancel : (C 2).matrix = (C 0).matrix :=
    compute_uncompute_exact_cancel hd₁ hd₂ hcomm
  have hne : (C 1).matrix ≠ (C 0).matrix := by
    intro heq
    have hD1 : fig1aPhase = 1 := by
      have h1 : g.matrix * (mid.matrix * (fig1aPhase * g.matrix)) =
          g.matrix * (mid.matrix * g.matrix) := by
        simpa [C, mid, Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil, hd₁]
          using heq
      have h2 := mul_left_cancel h1
      have h3 := mul_left_cancel h2
      exact mul_eq_right.mp h3
    have hval := congrArg (fun U : unitaryGroup (Fin 4 → Bool) ℂ ↦
      (U : Matrix _ _ ℂ) ![true, false, true, false] ![true, false, true, false]) hD1
    simp only [fig1aPhase, diagonalUnitary_apply_diag, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Bool.not_false, Bool.and_self,
      ↓reduceIte, Submonoid.coe_one, Matrix.one_apply_eq] at hval
    norm_num at hval
  have hobs : ObsEquiv M R (C 2) (allExact (C 0) fun u ↦ [u]) :=
    compositional_soundness C (fun u ↦ [u]) (fun _ _ ↦ by simp) hsteps
  exact ⟨M, R, C, rfl, rfl, hsteps, rfl, hne, hcancel, hobs⟩

/-- Wire embedding placing a 1-qubit gate on qubit `2` of a 3-qubit register. -/
private def wire2EmbCP : Fin 1 ↪ Fin 3 :=
  ⟨fun _ ↦ 2, fun a b _ ↦ Subsingleton.elim a b⟩

/-- Placed Hadamard gate on qubit `2` of a 3-qubit register. -/
private noncomputable def hadamardOn2CP : PlacedGate 3 :=
  ⟨1, Gate.hadamard, wire2EmbCP⟩

private theorem hadamardOn2CP_matrix_mul_self :
    hadamardOn2CP.matrix * hadamardOn2CP.matrix = 1 := by
  rw [hadamardOn2CP, PlacedGate.matrix, ← map_mul, Gate.hadamard_mul_self, map_one]

private theorem hadamardOn2CP_eval_ket (b : Bool) :
    hadamardOn2CP.eval (ket ![true, true, b]) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (ket ![true, true, false] + (if b then (-1 : ℂ) else 1) • ket ![true, true, true]) := by
  ext y
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
  change (if ∀ j : Fin 3, (¬∃ i : Fin 1, wire2EmbCP i = j) →
        y j = (![true, true, b] : Fin 3 → Bool) j
      then (Gate.hadamard : Matrix _ _ ℂ) (y ∘ wire2EmbCP)
        ((![true, true, b] : Fin 3 → Bool) ∘ wire2EmbCP)
      else 0) = _
  have hnot : (∀ j : Fin 3, (¬∃ i : Fin 1, wire2EmbCP i = j) →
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
  have hw : wire2EmbCP 0 = (2 : Fin 3) := rfl
  simp only [hnot, Gate.hadamard_apply, Function.comp_apply, hw, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_add,
    Pi.add_apply, smul_eq_mul, ket_apply, hy0, hy1]
  cases b <;> cases h0 : y 0 <;> cases h1 : y 1 <;> cases h2 : y 2 <;> simp

private theorem hadamardOn2CP_eval_ket_110 :
    hadamardOn2CP.eval (ket ![true, true, false]) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (ket ![true, true, false] + ket ![true, true, true]) := by
  simpa using hadamardOn2CP_eval_ket false

private theorem hadamardOn2CP_eval_ket_111 :
    hadamardOn2CP.eval (ket ![true, true, true]) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (ket ![true, true, false] - ket ![true, true, true]) := by
  simpa [sub_eq_add_neg] using hadamardOn2CP_eval_ket true

/-- Diagonal phase unitary `D = diag(1, …, 1, -1)` flipping the phase of `|1, 1, 1⟩` on 3 qubits. -/
private noncomputable def phase111CP : unitaryGroup (Fin 3 → Bool) ℂ :=
  diagonalUnitary (fun x ↦ if x = ![true, true, true] then (-1 : ℂ) else 1) fun x ↦ by
    split_ifs <;> simp

/-- **Literal Figure 1(b) circuit without upstream superposition (`main.tex:770-774`)**:
when `V = []`, ancilla `a = 2` is pinned to `|0⟩` (`R = {x | x 2 = false}`), `g = CCX(0, 1, 2)`,
and `W = [H_2]`, ANY diagonal phase `D` on `g` remains both `Admissible` (even on the full
reachable subspace `span {|x⟩ : x ∈ R}`) and observationally equivalent on `R` for every
measurement set `M`. Because `a = |0⟩` before `CCX`, `CCX |ψ⟩` has at most one nonzero component
per `(q₀, q₁)` fiber, so `H_2` cannot interfere `|q₀, q₁, 0⟩` with `|q₀, q₁, 1⟩`. -/
theorem fig1b_literal_hadamard_admissible (M : Finset (Fin 3)) (emb : Fin 1 ↪ Fin 3)
    (hemb : emb 0 = 2) {D : unitaryGroup (Fin 3 → Bool) ℂ} (hD : IsDiagonalUnitary D)
    {d : Circuit 3}
    (hd : ∀ x : Fin 3 → Bool, x 2 = false →
      d.eval (ket x) =
        unitaryEquiv D ((toffoliGate (Equiv.refl (Fin 3)).toEmbedding).eval (ket x))) :
    Admissible M (exactReachableBasis ([] : Circuit 3) { x : Fin 3 → Bool | x 2 = false })
      (toffoliGate (Equiv.refl (Fin 3)).toEmbedding) [⟨1, Gate.hadamard, emb⟩] d ∧
    ObsEquiv M { x : Fin 3 → Bool | x 2 = false }
      (([] : Circuit 3) ++ [toffoliGate (Equiv.refl (Fin 3)).toEmbedding] ++
        [⟨1, Gate.hadamard, emb⟩])
      (([] : Circuit 3) ++ d ++ [⟨1, Gate.hadamard, emb⟩]) := by
  let R : Set (Fin 3 → Bool) := { x : Fin 3 → Bool | x 2 = false }
  let A : Fin 3 ↪ Fin 3 := (Equiv.refl (Fin 3)).toEmbedding
  let g : PlacedGate 3 := toffoliGate A
  let had : PlacedGate 3 := ⟨1, Gate.hadamard, emb⟩
  have hS : exactReachableBasis ([] : Circuit 3) R = R := by
    ext x
    simp only [mem_exactReachableBasis_iff, Circuit.run, Circuit.eval_nil]
    constructor
    · rintro ⟨x₀, hx₀, hne⟩
      have hx_eq : x = x₀ := by
        by_contra h
        exact hne (by simp [ket_apply, h])
      rwa [hx_eq]
    · intro hx
      exact ⟨x, hx, by simp [ket_apply]⟩
  have hsupport : ∀ ψ ∈ reachableSubspace R, ∀ z : Fin 3 → Bool,
      z 2 ≠ (z 0 && z 1) → (g.eval ψ).ofLp z = 0 := by
    intro ψ hψ z hz
    rw [← sum_smul_ket ψ, map_sum]
    simp_rw [map_smul]
    have hsum : (∑ x : Fin 3 → Bool, ψ.ofLp x • g.eval (ket x)).ofLp z =
        ∑ x : Fin 3 → Bool, (ψ.ofLp x • g.eval (ket x)).ofLp z := by
      simp
    rw [hsum]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hxR : x ∈ R
    · have hx2 : x 2 = false := hxR
      rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        show g = toffoliGate A from rfl, eval_toffoliGate_ket, ket_apply]
      have hne : z ≠ Function.update x (A 2) (x (A 2) ^^ (x (A 0) && x (A 1))) := by
        rintro rfl
        apply hz
        have hA0 : A 0 = 0 := rfl
        have hA1 : A 1 = 1 := rfl
        have hA2 : A 2 = 2 := rfl
        rw [hA0, hA1, hA2]
        change Function.update x 2 (x 2 ^^ (x 0 && x 1)) 2 =
          (Function.update x 2 (x 2 ^^ (x 0 && x 1)) 0 &&
            Function.update x 2 (x 2 ^^ (x 0 && x 1)) 1)
        simp [hx2]
      simp [hne]
    · have hzero : ψ.ofLp x = 0 := (mem_reachableSubspace_iff.mp hψ) x hxR
      simp [hzero]
  have hhad_zero : ∀ y x : Fin 3 → Bool, (x 0 ≠ y 0 ∨ x 1 ≠ y 1) →
      (had.matrix : Matrix _ _ ℂ) y x = 0 := by
    intro y x hxy
    rw [show had = ⟨1, Gate.hadamard, emb⟩ from rfl, PlacedGate.matrix_apply]
    have hnot : ¬ (∀ j : Fin 3, ¬emb 0 = j → y j = x j) := by
      intro h
      rcases hxy with h0 | h1
      · exact h0.symm (h 0 (by rw [hemb]; decide))
      · exact h1.symm (h 1 (by rw [hemb]; decide))
    simp [hnot]
  have heval_eq : ∀ (φ : Qubits 3) (y : Fin 3 → Bool),
      (∀ z : Fin 3 → Bool, z 2 ≠ (z 0 && z 1) → φ.ofLp z = 0) →
      (had.eval φ).ofLp y =
        (had.matrix : Matrix _ _ ℂ) y (Function.update y 2 (y 0 && y 1)) *
          φ.ofLp (Function.update y 2 (y 0 && y 1)) := by
    intro φ y hφ
    rw [PlacedGate.eval, unitaryEquiv_apply, mulVec, dotProduct]
    refine Finset.sum_eq_single (Function.update y 2 (y 0 && y 1)) (fun x _ hne ↦ ?_) (by simp)
    by_cases h01 : x 0 = y 0 ∧ x 1 = y 1
    · have hz2 : x 2 ≠ (x 0 && x 1) := by
        intro heq
        apply hne
        funext i
        fin_cases i
        · exact h01.1
        · exact h01.2
        · simpa [Function.update, h01.1, h01.2] using heq
      rw [hφ x hz2, mul_zero]
    · have hor : x 0 ≠ y 0 ∨ x 1 ≠ y 1 := not_and_or.mp h01
      rw [hhad_zero y x hor, zero_mul]
  have hadm : Admissible M (exactReachableBasis ([] : Circuit 3) R) g [had] d := by
    rw [hS]
    refine Admissible.of_phase D hD hd fun ψ hψ _ out ↦ ?_
    have hsupp_g : ∀ z : Fin 3 → Bool, z 2 ≠ (z 0 && z 1) → (g.eval ψ).ofLp z = 0 :=
      hsupport ψ hψ
    have hsupp_Dg : ∀ z : Fin 3 → Bool, z 2 ≠ (z 0 && z 1) →
        (unitaryEquiv D (g.eval ψ)).ofLp z = 0 := fun z hz ↦ by
      rw [unitaryEquiv_of_isDiagonalUnitary hD, hsupp_g z hz, mul_zero]
    have hnorm_sq : ∀ y : Fin 3 → Bool,
        ‖(had.eval (unitaryEquiv D (g.eval ψ))).ofLp y‖ ^ 2 =
          ‖(had.eval (g.eval ψ)).ofLp y‖ ^ 2 := fun y ↦ by
      rw [heval_eq (unitaryEquiv D (g.eval ψ)) y hsupp_Dg, heval_eq (g.eval ψ) y hsupp_g,
        unitaryEquiv_of_isDiagonalUnitary hD]
      set z : Fin 3 → Bool := Function.update y 2 (y 0 && y 1)
      have hmul :
          (had.matrix : Matrix _ _ ℂ) y z * ((D : Matrix _ _ ℂ) z z * (g.eval ψ).ofLp z) =
            (D : Matrix _ _ ℂ) z z * ((had.matrix : Matrix _ _ ℂ) y z * (g.eval ψ).ofLp z) := by
        ring
      rw [hmul, norm_mul, norm_diag_of_isDiagonalUnitary hD z, one_mul]
    simp only [Circuit.eval_cons, Circuit.eval_nil, stateOutputProb_eq_measureProb, measureProb]
    exact Finset.sum_congr rfl fun y _ ↦ hnorm_sq y
  exact ⟨hadm, gate_soundness hadm⟩

/-- **Rejection under downstream phase-sensitive interference (`fig:method`(b) / Section 5.1)**:
for the 3-qubit circuit with `M = {2}`, `R = {x | x 2 = false}`, `V = [H_2]`, `g = CCX`,
`W = [H_2]`, and relative-phase decomposition `d = [phase111 * CCX]`, literal basis-state
`AdmissibleLiteral` holds, yet `d` is non-exact (`d.matrix ≠ g.matrix`), observational equivalence
fails, and repaired subspace-level `Admissible` is FALSE, so the verification gate rejects the
unsafe substitution. -/
theorem phase_sensitive_hadamard_not_admissible :
    ∃ (M : Finset (Fin 3)) (R : Set (Fin 3 → Bool)) (V W d : Circuit 3) (g : PlacedGate 3)
      (D : unitaryGroup (Fin 3 → Bool) ℂ),
      M = {2} ∧
      R = { x : Fin 3 → Bool | x 2 = false } ∧
      g = toffoliGate (Equiv.refl (Fin 3)).toEmbedding ∧
      (∃ emb : Fin 1 ↪ Fin 3, emb 0 = 2 ∧
        V = [⟨1, Gate.hadamard, emb⟩] ∧ W = [⟨1, Gate.hadamard, emb⟩]) ∧
      IsDiagonalUnitary D ∧
      d.matrix = D * g.matrix ∧
      d.matrix ≠ g.matrix ∧
      AdmissibleLiteral M (exactReachableBasis V R) g W d ∧
      ¬ ObsEquiv M R (V ++ [g] ++ W) (V ++ d ++ W) ∧
      ¬ Admissible M (exactReachableBasis V R) g W d := by
  let M : Finset (Fin 3) := {2}
  let R : Set (Fin 3 → Bool) := { x : Fin 3 → Bool | x 2 = false }
  let A : Fin 3 ↪ Fin 3 := (Equiv.refl (Fin 3)).toEmbedding
  let g : PlacedGate 3 := toffoliGate A
  let V : Circuit 3 := [hadamardOn2CP]
  let W : Circuit 3 := [hadamardOn2CP]
  let rpGate : PlacedGate 3 := ⟨3, phase111CP * Gate.toffoli, A⟩
  let d : Circuit 3 := [rpGate]
  have hplaceA : ∀ U : Gate 3, place A U = U := fun U ↦ by
    apply Subtype.ext
    ext y x
    rw [place_apply]
    have hvac : ∀ j : Fin 3, (¬∃ i : Fin 3, A i = j) → y j = x j :=
      fun j hj ↦ absurd ⟨j, rfl⟩ hj
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hvac h]
    rfl
  have hrp_mat : d.matrix = phase111CP * g.matrix := by
    simp only [d, Circuit.matrix_cons, Circuit.matrix_nil, one_mul, rpGate, g]
    rw [toffoliGate_matrix, PlacedGate.matrix, hplaceA, hplaceA]
  have hrp_eval : ∀ ψ : Qubits 3, d.eval ψ = unitaryEquiv phase111CP (g.eval ψ) := fun ψ ↦ by
    simp only [Circuit.eval, PlacedGate.eval, hrp_mat, unitaryEquiv_mul]
  have hD : IsDiagonalUnitary phase111CP := isDiagonalUnitary_diagonalUnitary _ _
  have hne : d.matrix ≠ g.matrix := by
    intro heq
    have hD1 : phase111CP = 1 := mul_eq_right.mp (hrp_mat ▸ heq)
    have hval := congrArg (fun U : unitaryGroup (Fin 3 → Bool) ℂ ↦
      (U : Matrix _ _ ℂ) ![true, true, true] ![true, true, true]) hD1
    simp only [phase111CP, diagonalUnitary_apply_diag, ↓reduceIte,
      Submonoid.coe_one, Matrix.one_apply_eq] at hval
    norm_num at hval
  have hadmLit : AdmissibleLiteral M (exactReachableBasis V R) g W d :=
    AdmissibleLiteral.of_phase phase111CP hD
      (fun x _ ↦ hrp_eval (ket x))
      (fun x _ y ↦ diagonal_phase_unobservable_on_basis M hD (isBasisPermGate_toffoliGate A) W x y)
  have hg_110 : g.eval (ket ![true, true, false]) = ket ![true, true, true] := by
    rw [show g = toffoliGate A from rfl, eval_toffoliGate_ket]
    congr 1; funext i; fin_cases i <;> simp [A, Function.update]
  have hg_111 : g.eval (ket ![true, true, true]) = ket ![true, true, false] := by
    rw [show g = toffoliGate A from rfl, eval_toffoliGate_ket]
    congr 1; funext i; fin_cases i <;> simp [A, Function.update]
  have hH_inv : ∀ ψ : Qubits 3, hadamardOn2CP.eval (hadamardOn2CP.eval ψ) = ψ := fun ψ ↦ by
    simp only [PlacedGate.eval, ← unitaryEquiv_mul, hadamardOn2CP_matrix_mul_self, unitaryEquiv_one]
  have hrunC : (V ++ [g] ++ W).run ![true, true, false] = ket ![true, true, false] := by
    simp only [Circuit.run, Circuit.eval_append, V, W, Circuit.eval_cons, Circuit.eval_nil]
    rw [hadamardOn2CP_eval_ket_110, map_smul, map_add, hg_110, hg_111, add_comm,
      ← hadamardOn2CP_eval_ket_110, hH_inv]
  have hrunC' : (V ++ d ++ W).run ![true, true, false] = ket ![true, true, true] := by
    simp only [Circuit.run, Circuit.eval_append, V, W, Circuit.eval_cons, Circuit.eval_nil]
    rw [hadamardOn2CP_eval_ket_110, hrp_eval, map_smul, map_smul, map_add, map_add, hg_110,
      hg_111, unitaryEquiv_ket_of_isDiagonalUnitary hD, unitaryEquiv_ket_of_isDiagonalUnitary hD]
    have h111 : (phase111CP : Matrix _ _ ℂ) ![true, true, true] ![true, true, true] = -1 := by
      simp [phase111CP, diagonalUnitary_apply_diag]
    have h110 : (phase111CP : Matrix _ _ ℂ) ![true, true, false] ![true, true, false] = 1 := by
      have hne' : (![true, true, false] : Fin 3 → Bool) ≠ ![true, true, true] := by
        intro h; exact Bool.false_ne_true (congrFun h 2)
      simp [phase111CP, diagonalUnitary_apply_diag, hne']
    rw [h111, h110, neg_one_smul, one_smul, add_comm, ← sub_eq_add_neg,
      ← hadamardOn2CP_eval_ket_111, hH_inv]
  have hnotObs : ¬ ObsEquiv M R (V ++ [g] ++ W) (V ++ d ++ W) := by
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
  exact ⟨M, R, V, W, d, g, phase111CP, rfl, rfl, rfl, ⟨wire2EmbCP, rfl, rfl, rfl⟩,
    hD, hrp_mat, hne, hadmLit, hnotObs, fun hadm ↦ hnotObs (gate_soundness hadm)⟩

/-! ### Exact-on-reachable control-drop & `√2` quantization (Section 5.2, `main.tex:1096-1157`) -/

/-- Drop the first control wire `A 0` of a 3-wire Toffoli embedding `A`, retaining `(A 1, A 2)`. -/
@[nolint defsWithUnderscore]
def dropControl0 (A : Fin 3 ↪ Fin n) : Fin 2 ↪ Fin n :=
  ⟨fun i ↦ if i = 0 then A 1 else A 2, fun a b h ↦ by
    fin_cases a <;> fin_cases b
    · rfl
    · simp only [Fin.zero_eta, ↓reduceIte, Fin.mk_one, one_ne_zero] at h
      exact absurd (A.injective h) (by decide)
    · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte, Fin.zero_eta] at h
      exact absurd (A.injective h) (by decide)
    · rfl⟩

/-- Drop the second control wire `A 1` of a 3-wire Toffoli embedding `A`, retaining `(A 0, A 2)`. -/
@[nolint defsWithUnderscore]
def dropControl1 (A : Fin 3 ↪ Fin n) : Fin 2 ↪ Fin n :=
  ⟨fun i ↦ if i = 0 then A 0 else A 2, fun a b h ↦ by
    fin_cases a <;> fin_cases b
    · rfl
    · simp only [Fin.zero_eta, ↓reduceIte, Fin.mk_one, one_ne_zero] at h
      exact absurd (A.injective h) (by decide)
    · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte, Fin.zero_eta] at h
      exact absurd (A.injective h) (by decide)
    · rfl⟩

/-- **Exact-on-reachable control-drop to identity (`main.tex:1096-1102`)**: if on every reachable
basis state `x ∈ S`, at least one control of `CCX(A)` is `false`, then the empty circuit `[]`
(0 two-qubit gates) is admissible for `toffoliGate A` in every suffix context `W`. -/
theorem control_drop_identity_admissible {M : Finset (Fin n)} {S : Set (Fin n → Bool)}
    (A : Fin 3 ↪ Fin n) (W : Circuit n)
    (hctrl : ∀ x ∈ S, x (A 0) = false ∨ x (A 1) = false) :
    Admissible M S (toffoliGate A) W [] := by
  refine Admissible.of_phase 1 isDiagonalUnitary_one ?_ (fun ψ _ _ y ↦ by simp)
  intro x hx
  rw [Circuit.eval_nil, unitaryEquiv_one, eval_toffoliGate_ket]
  congr 1
  rcases hctrl x hx with h0 | h1
  · simp [h0]
  · simp [h1]

/-- **Exact-on-reachable control-drop to CNOT (`main.tex:1096-1102`)**: if on every reachable basis
state `x ∈ S`, the first control `A 0` is `true`, then the single CNOT `[cnotGate (dropControl0 A)]`
(1 two-qubit gate) is admissible for `toffoliGate A` in every suffix context `W`. -/
theorem control_drop_cnot_fst_admissible {M : Finset (Fin n)} {S : Set (Fin n → Bool)}
    (A : Fin 3 ↪ Fin n) (W : Circuit n)
    (hctrl : ∀ x ∈ S, x (A 0) = true) :
    Admissible M S (toffoliGate A) W [cnotGate (dropControl0 A)] := by
  refine Admissible.of_phase 1 isDiagonalUnitary_one ?_ (fun ψ _ _ y ↦ by simp)
  intro x hx
  have hd0 : dropControl0 A 0 = A 1 := rfl
  have hd1 : dropControl0 A 1 = A 2 := rfl
  rw [Circuit.eval_cons, Circuit.eval_nil, unitaryEquiv_one, eval_cnotGate_ket,
    eval_toffoliGate_ket, hctrl x hx, hd0, hd1]
  simp

/-- Symmetric exact-on-reachable control-drop to CNOT when the second control `A 1` is `true` on
`S`. -/
theorem control_drop_cnot_snd_admissible {M : Finset (Fin n)} {S : Set (Fin n → Bool)}
    (A : Fin 3 ↪ Fin n) (W : Circuit n)
    (hctrl : ∀ x ∈ S, x (A 1) = true) :
    Admissible M S (toffoliGate A) W [cnotGate (dropControl1 A)] := by
  refine Admissible.of_phase 1 isDiagonalUnitary_one ?_ (fun ψ _ _ y ↦ by simp)
  intro x hx
  have hd0 : dropControl1 A 0 = A 0 := rfl
  have hd1 : dropControl1 A 1 = A 2 := rfl
  rw [Circuit.eval_cons, Circuit.eval_nil, unitaryEquiv_one, eval_cnotGate_ket,
    eval_toffoliGate_ket, hctrl x hx, hd0, hd1]
  simp

/-- Norm of the difference of two distinct computational basis states is `√2`. -/
private theorem norm_ket_sub_ket_of_ne {x y : Fin n → Bool} (hxy : x ≠ y) :
    ‖ket x - ket y‖ = Real.sqrt 2 := by
  have hsq : ‖ket x - ket y‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ z : Fin n → Bool,
        ‖(ket x - ket y).ofLp z‖ ^ 2 = (if z = x then (1 : ℝ) else 0) +
          (if z = y then (1 : ℝ) else 0) := fun z ↦ by
      simp only [WithLp.ofLp_sub, Pi.sub_apply, ket_apply]
      by_cases hzx : z = x
      · subst hzx
        simp [hxy]
      · by_cases hzy : z = y
        · subst hzy
          simp [hxy.symm]
        · simp [hzx, hzy]
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    norm_num
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- **Per-basis-state `{0, √2}` deviation quantization for identity control-drop
(`main.tex:1148-1151`)**: on each basis state `|x⟩`, `‖(I - U_CCX) |x⟩‖` equals `√2` if both
controls are `true`, and `0` otherwise. -/
theorem control_drop_identity_deviation_quantized (A : Fin 3 ↪ Fin n) (x : Fin n → Bool) :
    ‖Circuit.eval ([] : Circuit n) (ket x) - (toffoliGate A).eval (ket x)‖ =
      if x (A 0) && x (A 1) then Real.sqrt 2 else 0 := by
  rw [Circuit.eval_nil, eval_toffoliGate_ket]
  by_cases hc : (x (A 0) && x (A 1)) = true
  · simp only [hc, ↓reduceIte, Bool.xor_true]
    refine norm_ket_sub_ket_of_ne fun heq ↦ ?_
    have hval := congrFun heq (A 2)
    simp [Function.update] at hval
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, Bool.xor_false, Function.update_eq_self,
      sub_self, norm_zero]

/-- **Per-basis-state `{0, √2}` deviation quantization for CNOT control-drop
(`main.tex:1148-1151`)**: on each basis state `|x⟩`, `‖(CX(A 1, A 2) - CCX(A)) |x⟩‖` equals
`√2` if `x (A 0) = false` and `x (A 1) = true`, and `0` otherwise. -/
theorem control_drop_cnot_fst_deviation_quantized (A : Fin 3 ↪ Fin n) (x : Fin n → Bool) :
    ‖Circuit.eval [cnotGate (dropControl0 A)] (ket x) - (toffoliGate A).eval (ket x)‖ =
      if !x (A 0) && x (A 1) then Real.sqrt 2 else 0 := by
  rw [Circuit.eval_cons, Circuit.eval_nil, eval_cnotGate_ket, eval_toffoliGate_ket]
  have hd0 : dropControl0 A 0 = A 1 := rfl
  have hd1 : dropControl0 A 1 = A 2 := rfl
  rw [hd0, hd1]
  cases h0 : x (A 0) <;> cases h1 : x (A 1)
  · simp
  · simp only [Bool.not_false, Bool.and_self, ↓reduceIte, Bool.xor_true]
    refine norm_ket_sub_ket_of_ne fun heq ↦ ?_
    have hval := congrFun heq (A 2)
    simp [Function.update] at hval
  · simp
  · simp

/-- **Threshold for set-based approximate admission (`main.tex:1149-1151`)**: if some reachable
basis state `x ∈ S` has both controls active (`x (A 0) = true ∧ x (A 1) = true`), then any pure
reachable-subspace approximation tolerance `ε` admitting the identity drop must satisfy
`√2 ≤ ε`. -/
theorem control_drop_identity_approx_threshold {S : Set (Fin n → Bool)} (A : Fin 3 ↪ Fin n)
    {ε : ℝ} (hactive : ∃ x ∈ S, x (A 0) = true ∧ x (A 1) = true)
    (hbound : ∀ ψ ∈ reachableSubspace S, ‖ψ‖ = 1 →
      ‖Circuit.eval ([] : Circuit n) ψ - (toffoliGate A).eval ψ‖ ≤ ε) :
    Real.sqrt 2 ≤ ε := by
  rcases hactive with ⟨x, hxS, h0, h1⟩
  have hle := hbound (ket x) (ket_mem_reachableSubspace hxS) (norm_ket x)
  rw [control_drop_identity_deviation_quantized, h0, h1] at hle
  simpa using hle

/-- **Concrete 3-qubit non-degenerate witness for `ApproxAdmissible`, `ApproxStep`, and
Corollary 1 (`cor:approx`)**: a small-angle relative-phase perturbation `c = 24/25 + (7/25) i`
(`‖c‖ = 1`, `‖c - 1‖ = √2 / 5 ≤ 3/10`) on `|1, 1, 1⟩` yields a non-exact decomposition
`d` (`d.matrix ≠ g.matrix`) satisfying `ApproxAdmissible` and `ApproxStep` with `ε = 3/10`,
so Corollary 1 bounds every output probability deviation by `2 * (3/10) = 3/5`. -/
theorem approx_composition_witness :
    ∃ (M : Finset (Fin 3)) (R : Set (Fin 3 → Bool))
      (C : Fin 2 → Circuit 3) (ε : Fin 1 → ℝ),
      M = {2} ∧
      R = { x : Fin 3 → Bool | x 2 = false } ∧
      ε 0 = 3 / 10 ∧
      (C 1).matrix ≠ (C 0).matrix ∧
      (∀ i : Fin 1, ApproxStep M R (C i.castSucc) (C i.succ) (ε i)) ∧
      (∀ x ∈ R, ∀ y : M → Bool,
        |outputProb (C (Fin.last 1)) M x y - outputProb (C 0) M x y| ≤ 2 * ∑ i : Fin 1, ε i) := by
  let M : Finset (Fin 3) := {2}
  let R : Set (Fin 3 → Bool) := { x : Fin 3 → Bool | x 2 = false }
  let A : Fin 3 ↪ Fin 3 := (Equiv.refl (Fin 3)).toEmbedding
  let g : PlacedGate 3 := toffoliGate A
  let c : ℂ := ⟨24 / 25, 7 / 25⟩
  have hc_norm : ‖c‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [c]
    norm_num
  have hc_sub_sq : ‖c - 1‖ ^ 2 = 2 / 25 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [c, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im]
    norm_num
  have hc_sub_le : ‖c - 1‖ ≤ 3 / 10 := by
    have hsq : ‖c - 1‖ ^ 2 ≤ (3 / 10 : ℝ) ^ 2 := by rw [hc_sub_sq]; norm_num
    nlinarith [norm_nonneg (c - 1)]
  let D : unitaryGroup (Fin 3 → Bool) ℂ :=
    diagonalUnitary (fun x ↦ if x = ![true, true, true] then c else 1) fun x ↦ by
      split_ifs
      · exact hc_norm
      · simp
  have hD : IsDiagonalUnitary D := isDiagonalUnitary_diagonalUnitary _ _
  have hplaceA : ∀ U : Gate 3, place A U = U := fun U ↦ by
    apply Subtype.ext
    ext y x
    rw [place_apply]
    have hvac : ∀ j : Fin 3, (¬∃ i : Fin 3, A i = j) → y j = x j :=
      fun j hj ↦ absurd ⟨j, rfl⟩ hj
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hvac h]
    rfl
  let dGate : PlacedGate 3 := ⟨3, D * Gate.toffoli, A⟩
  let d : Circuit 3 := [dGate]
  have hd_mat : d.matrix = D * g.matrix := by
    simp only [d, Circuit.matrix_cons, Circuit.matrix_nil, one_mul, dGate, g]
    rw [toffoliGate_matrix, PlacedGate.matrix, hplaceA, hplaceA]
  have hnorm_bound : ∀ ψ ∈ reachableSubspace (Set.univ : Set (Fin 3 → Bool)), ‖ψ‖ = 1 →
      ‖d.eval ψ - g.eval ψ‖ ≤ 3 / 10 := by
    intro ψ _ hψ
    have hsq : ‖d.eval ψ - g.eval ψ‖ ^ 2 ≤ (3 / 10 : ℝ) ^ 2 := by
      have heq : d.eval ψ - g.eval ψ = unitaryEquiv D (g.eval ψ) - g.eval ψ := by
        simp only [Circuit.eval, PlacedGate.eval, hd_mat, unitaryEquiv_mul]
      rw [heq, EuclideanSpace.norm_sq_eq]
      have hterm : ∀ z : Fin 3 → Bool,
          ‖(unitaryEquiv D (g.eval ψ) - g.eval ψ).ofLp z‖ ^ 2 ≤
            (3 / 10 : ℝ) ^ 2 * ‖(g.eval ψ).ofLp z‖ ^ 2 := fun z ↦ by
        rw [WithLp.ofLp_sub, Pi.sub_apply, unitaryEquiv_of_isDiagonalUnitary hD,
          ← sub_one_mul, norm_mul, mul_pow]
        have hdiag : ‖(D : Matrix _ _ ℂ) z z - 1‖ ≤ 3 / 10 := by
          simp only [D, diagonalUnitary_apply_diag]
          split_ifs
          · exact hc_sub_le
          · norm_num
        have hdiag_sq : ‖(D : Matrix _ _ ℂ) z z - 1‖ ^ 2 ≤ (3 / 10 : ℝ) ^ 2 := by
          nlinarith [norm_nonneg ((D : Matrix _ _ ℂ) z z - 1)]
        exact mul_le_mul_of_nonneg_right hdiag_sq (sq_nonneg _)
      calc
        ∑ z : Fin 3 → Bool, ‖(unitaryEquiv D (g.eval ψ) - g.eval ψ).ofLp z‖ ^ 2
            ≤ ∑ z : Fin 3 → Bool, (3 / 10 : ℝ) ^ 2 * ‖(g.eval ψ).ofLp z‖ ^ 2 :=
              Finset.sum_le_sum fun z _ ↦ hterm z
        _ = (3 / 10 : ℝ) ^ 2 * ∑ z : Fin 3 → Bool, ‖(g.eval ψ).ofLp z‖ ^ 2 := by
              rw [← Finset.mul_sum]
        _ = (3 / 10 : ℝ) ^ 2 * ‖g.eval ψ‖ ^ 2 := by rw [← EuclideanSpace.norm_sq_eq]
        _ = (3 / 10 : ℝ) ^ 2 := by rw [g.eval.norm_map, hψ, one_pow, mul_one]
    nlinarith [norm_nonneg (d.eval ψ - g.eval ψ)]
  let C : Fin 2 → Circuit 3
    | ⟨0, _⟩ => [g]
    | ⟨1, _⟩ => d
  let ε : Fin 1 → ℝ := fun _ ↦ 3 / 10
  have hstep : ∀ i : Fin 1, ApproxStep M R (C i.castSucc) (C i.succ) (ε i) := fun i ↦ by
    fin_cases i
    exact ApproxStep.mk [] [] d g Set.univ rfl (by simp [C]) (Set.subset_univ _)
      (ApproxAdmissible.of_norm_bound (by norm_num) hnorm_bound)
  have hne : (C 1).matrix ≠ (C 0).matrix := by
    intro heq
    have hD1 : D = 1 := by
      have h1 : D * g.matrix = g.matrix := by
        simpa [C, hd_mat, Circuit.matrix_cons, Circuit.matrix_nil] using heq
      exact mul_eq_right.mp h1
    have hval := congrArg (fun U : unitaryGroup (Fin 3 → Bool) ℂ ↦
      ((U : Matrix _ _ ℂ) ![true, true, true] ![true, true, true]).re) hD1
    simp only [D, diagonalUnitary_apply_diag, ↓reduceIte, c, Submonoid.coe_one,
      Matrix.one_apply_eq, Complex.one_re] at hval
    norm_num at hval
  exact ⟨M, R, C, ε, rfl, rfl, rfl, hne, hstep, bounded_approx_composition C ε hstep⟩

end Papers.arxiv_2606_31791
