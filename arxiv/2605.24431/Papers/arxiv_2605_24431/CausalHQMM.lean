module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdessatar Souissi, Amenallah Andolsi,
   "AKLT State is Indeed the Observation Process of a causal Hidden quantum Markov Model",
   arXiv:2605.24431 (v2), https://arxiv.org/abs/2605.24431. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.Analysis.CStarAlgebra.QuantumSpin.LocalAlgebra
public import TauCeti.Analysis.CStarAlgebra.State.Space
public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels
public import PaperLib.InformationTheory.QuantumEntropy.Multipartite

/-!
# Causal Hidden Quantum Markov Models and Kraus Representation

This module develops the operator-algebraic framework of causal hidden quantum Markov models
(causal HQMMs) on finite-dimensional matrix algebras under standard Lean axioms, together with
the Kraus representation of finite-time joint expectations and the isometric valence-bond hidden
transition architecture.

## Main declarations

- `Papers.arxiv_2605_24431.IsTransitionExpectation`,
  `Papers.arxiv_2605_24431.IsTransitionExpectation.isQuantumChannel_adjointMap`,
  `Papers.arxiv_2605_24431.densityFunctional`: completely positive unital transition
  expectations, their Hilbert–Schmidt dual quantum channels, and density-operator states.
- `Papers.arxiv_2605_24431.CausalHQMM`,
  `Papers.arxiv_2605_24431.CausalHQMM.convBlockMap`,
  `Papers.arxiv_2605_24431.CausalHQMM.causalBlockMap`: causal hidden quantum Markov models and
  conventional vs. causal one-step Heisenberg block maps, including unitality and positivity.
- `Papers.arxiv_2605_24431.extendRightOne`,
  `Papers.arxiv_2605_24431.CausalHQMM.jointLocalFunctional`,
  `Papers.arxiv_2605_24431.CausalHQMM.hiddenLocalFunctional`,
  `Papers.arxiv_2605_24431.CausalHQMM.observableLocalFunctional`: `n`-site joint, hidden, and
  observable `ℂ`-linear expectation functionals, evaluation on factorized Kronecker products,
  positivity, unitality, and projective consistency.
- `Papers.arxiv_2605_24431.krausEmissionMap`,
  `Papers.arxiv_2605_24431.isTransitionExpectation_krausEmissionMap`,
  `Papers.arxiv_2605_24431.causal_state_kraus`: Kraus emission expectations and the explicit
  nested Kraus expansion of finite-time causal HQMM expectations proved via suffix induction.
- `Papers.arxiv_2605_24431.singletVec`, `Papers.arxiv_2605_24431.tripletVec`,
  `Papers.arxiv_2605_24431.valenceBondIsometry`,
  `Papers.arxiv_2605_24431.isometricHiddenTransition`,
  `Papers.arxiv_2605_24431.valenceBondCausalUpdate_eq`,
  `Papers.arxiv_2605_24431.valenceBondCausalHQMM`: singlet–triplet valence-bond isometry and
  conventional vs. causal Kraus block-map expansions.

## Source correspondence

Corresponds to `AKLT_as_observation_of_HQMM.tex`:
- Appendix B (Eq. (24), Eq. (25), Eq. (26), Definition B.1, and Eq. (27)).
- Section 3 (Eq. (14), Theorem 3.1, Eq. (15), and the isometric valence-bond hidden
  transition example in lines 558–642).
-/

public section

noncomputable section

namespace Papers.arxiv_2605_24431

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

/-! ### 1. Transition Expectations, Density Functionals, and Dual Quantum Channels -/

/-- A `ℂ`-linear map `E : Matrix (α × β) (α × β) ℂ →ₗ[ℂ] Matrix α α ℂ` is a **transition
expectation** if it is completely positive and unital (`E 1 = 1`). -/
def IsTransitionExpectation {α β : Type*} [DecidableEq α] [DecidableEq β]
    (E : Matrix (α × β) (α × β) ℂ →ₗ[ℂ] Matrix α α ℂ) : Prop :=
  Matrix.IsCompletelyPositiveMap E ∧ E 1 = 1

/-- Definitional expansion of `IsTransitionExpectation`. -/
theorem isTransitionExpectation_def {α β : Type*} [DecidableEq α] [DecidableEq β]
    (E : Matrix (α × β) (α × β) ℂ →ₗ[ℂ] Matrix α α ℂ) :
    IsTransitionExpectation E = (Matrix.IsCompletelyPositiveMap E ∧ E 1 = 1) := by
  rfl

/-- Characterization of `IsTransitionExpectation`. -/
@[grind =]
theorem isTransitionExpectation_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    {E : Matrix (α × β) (α × β) ℂ →ₗ[ℂ] Matrix α α ℂ} :
    IsTransitionExpectation E ↔ Matrix.IsCompletelyPositiveMap E ∧ E 1 = 1 := by
  rfl

/-- Every transition expectation is completely positive. -/
theorem IsTransitionExpectation.isCompletelyPositiveMap {α β : Type*}
    [DecidableEq α] [DecidableEq β]
    {E : Matrix (α × β) (α × β) ℂ →ₗ[ℂ] Matrix α α ℂ} (hE : IsTransitionExpectation E) :
    Matrix.IsCompletelyPositiveMap E :=
  hE.1

/-- Every transition expectation is a positive map. -/
theorem IsTransitionExpectation.isPositiveMap {α β : Type*} [DecidableEq α] [DecidableEq β]
    {E : Matrix (α × β) (α × β) ℂ →ₗ[ℂ] Matrix α α ℂ} (hE : IsTransitionExpectation E) :
    Matrix.IsPositiveMap E :=
  hE.1.isPositiveMap

/-- Every transition expectation is unital (`E 1 = 1`). -/
theorem IsTransitionExpectation.map_one {α β : Type*} [DecidableEq α] [DecidableEq β]
    {E : Matrix (α × β) (α × β) ℂ →ₗ[ℂ] Matrix α α ℂ} (hE : IsTransitionExpectation E) :
    E 1 = 1 :=
  hE.2

/-- Unitality of a transition expectation on `1 ⊗ₖ 1`. -/
theorem IsTransitionExpectation.map_one_kronecker_one {α β : Type*}
    [DecidableEq α] [DecidableEq β]
    {E : Matrix (α × β) (α × β) ℂ →ₗ[ℂ] Matrix α α ℂ} (hE : IsTransitionExpectation E) :
    E ((1 : Matrix α α ℂ) ⊗ₖ (1 : Matrix β β ℂ)) = 1 := by
  rw [Matrix.one_kronecker_one, hE.2]

private lemma idTensorMap_adjointMap {m n : Type*} [DecidableEq m] [Fintype n]
    (k : ℕ) (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    Matrix.idTensorMap (Fin k) (Matrix.adjointMap Φ) =
      Matrix.adjointMap (Matrix.idTensorMap (Fin k) Φ) := by
  ext1 P
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [Matrix.idTensorMap_apply, Matrix.adjointMap_apply]
  have hsub (p q : Fin k) :
      (Matrix.single (b, j) (a, i) (1 : ℂ)).submatrix (p, ·) (q, ·) =
        if p = b ∧ q = a then Matrix.single j i 1 else 0 := by
    ext u v
    split_ifs with hpq
    · rcases hpq with ⟨rfl, rfl⟩
      simp [Matrix.single]
    · simp only [Matrix.submatrix_apply, Matrix.zero_apply]
      apply Matrix.single_apply_of_ne
      rintro ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      exact hpq ⟨rfl, rfl⟩
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Matrix.mul_apply,
    Matrix.idTensorMap_apply, hsub]
  symm
  calc ∑ p : Fin k, ∑ u : n, ∑ q : Fin k, ∑ v : n,
        P (p, u) (q, v) * Φ (if q = b ∧ p = a then Matrix.single j i 1 else 0) v u
      = ∑ u : n, ∑ v : n, P (a, u) (b, v) * Φ (Matrix.single j i 1) v u := by
        rw [Finset.sum_eq_single a]
        · refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [Finset.sum_eq_single b]
          · simp
          · intro q _ hqb
            simp [hqb]
          · simp
        · intro p _ hpa
          refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
          simp [hpa]
        · simp
    _ = ∑ u : n, ∑ v : n, P.submatrix (a, ·) (b, ·) u v * Φ (Matrix.single j i 1) v u := rfl

/-- The Hilbert–Schmidt dual `Matrix.adjointMap E` of a transition expectation `E` is a quantum
channel (CPTP map). -/
theorem IsTransitionExpectation.isQuantumChannel_adjointMap {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {E : Matrix (α × β) (α × β) ℂ →ₗ[ℂ] Matrix α α ℂ} (hE : IsTransitionExpectation E) :
    Matrix.IsQuantumChannel (Matrix.adjointMap E) := by
  refine ⟨fun k ↦ ?_, fun ρ ↦ ?_⟩
  · rw [idTensorMap_adjointMap]
    exact (hE.1 k).adjointMap
  · calc (Matrix.adjointMap E ρ).trace
        = (Matrix.adjointMap E ρ * 1).trace := by rw [Matrix.mul_one]
      _ = (ρ * E 1).trace := Matrix.trace_mul_adjointMap_eq E ρ 1
      _ = ρ.trace := by rw [hE.2, Matrix.mul_one]

/-- The `ℂ`-linear expectation functional `X ↦ (ρ * X).trace` induced by a matrix `ρ`. -/
def densityFunctional {α : Type*} [Fintype α] (ρ : Matrix α α ℂ) :
    Matrix α α ℂ →ₗ[ℂ] ℂ where
  toFun X := (ρ * X).trace
  map_add' X Y := by rw [Matrix.mul_add, Matrix.trace_add]
  map_smul' c X := by rw [Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply]

/-- Evaluation of `densityFunctional`. -/
@[simp, grind =]
theorem densityFunctional_apply {α : Type*} [Fintype α] (ρ X : Matrix α α ℂ) :
    densityFunctional ρ X = (ρ * X).trace := by rfl

/-- A density matrix induces a positive linear functional. -/
theorem densityFunctional_pos {α : Type*} [Fintype α]
    {ρ : Matrix α α ℂ} (hρ : ρ.IsDensityMatrix) (X : Matrix α α ℂ) (hX : X.PosSemidef) :
    0 ≤ densityFunctional ρ X := by
  classical
  rw [densityFunctional_apply]
  let S : Matrix α α ℂ := CFC.sqrt ρ
  have hS : Sᴴ = S := (CFC.sqrt_nonneg (a := ρ)).posSemidef.isHermitian.eq
  have hSS : S * S = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg
  have htr : (ρ * X).trace = (S * X * Sᴴ).trace := by
    calc (ρ * X).trace = (S * (S * X)).trace := by rw [← hSS, Matrix.mul_assoc]
      _ = (S * X * S).trace := Matrix.trace_mul_comm S (S * X)
      _ = (S * X * Sᴴ).trace := by conv_rhs => rw [hS]
  rw [htr]
  exact (hX.mul_mul_conjTranspose_same S).trace_nonneg

/-- A density matrix induces a unital linear functional (`densityFunctional ρ 1 = 1`). -/
theorem densityFunctional_one {α : Type*} [Fintype α] [DecidableEq α]
    {ρ : Matrix α α ℂ} (hρ : ρ.IsDensityMatrix) :
    densityFunctional ρ 1 = 1 := by
  rw [densityFunctional_apply, Matrix.mul_one, hρ.trace]

/-! ### 2. Causal Hidden Quantum Markov Models and One-Step Block Maps -/

/-- A **causal hidden quantum Markov model** with hidden dimension `dH` and observation dimension
`dO`, specified by a positive unital initial hidden functional `initFunctional`, hidden transition
expectations `hiddenTransition`, and emission transition expectations `emissionTransition`. -/
structure CausalHQMM (dH dO : ℕ) where
  /-- Initial positive unital `ℂ`-linear functional on the hidden matrix algebra. -/
  initFunctional : Matrix (Fin dH) (Fin dH) ℂ →ₗ[ℂ] ℂ
  /-- Positivity of the initial hidden functional on positive semidefinite matrices. -/
  initFunctional_pos : ∀ X : Matrix (Fin dH) (Fin dH) ℂ, X.PosSemidef → 0 ≤ initFunctional X
  /-- Unitality of the initial hidden functional. -/
  initFunctional_one : initFunctional 1 = 1
  /-- Family of one-step hidden transition expectations indexed by discrete time `n : ℕ`. -/
  hiddenTransition :
    ℕ → Matrix (Fin dH × Fin dH) (Fin dH × Fin dH) ℂ →ₗ[ℂ] Matrix (Fin dH) (Fin dH) ℂ
  /-- Complete positivity and unitality of each hidden transition expectation. -/
  isTransitionExpectation_hiddenTransition :
    ∀ n : ℕ, IsTransitionExpectation (hiddenTransition n)
  /-- Family of one-step emission transition expectations indexed by discrete time `n : ℕ`. -/
  emissionTransition :
    ℕ → Matrix (Fin dH × Fin dO) (Fin dH × Fin dO) ℂ →ₗ[ℂ] Matrix (Fin dH) (Fin dH) ℂ
  /-- Complete positivity and unitality of each emission transition expectation. -/
  isTransitionExpectation_emissionTransition :
    ∀ n : ℕ, IsTransitionExpectation (emissionTransition n)

namespace CausalHQMM

variable {dH dO : ℕ}

/-- The hidden Hilbert-space dimension `dH` of any `CausalHQMM dH dO` is strictly positive. -/
theorem dH_pos (Ξ : CausalHQMM dH dO) : 0 < dH := by
  by_contra h
  obtain rfl : dH = 0 := Nat.eq_zero_of_not_pos h
  have h10 : (1 : Matrix (Fin 0) (Fin 0) ℂ) = 0 := Subsingleton.elim _ _
  have h01 : (0 : ℂ) = 1 := by
    calc (0 : ℂ) = Ξ.initFunctional 0 := (map_zero _).symm
      _ = Ξ.initFunctional 1 := by rw [h10]
      _ = 1 := Ξ.initFunctional_one
  exact zero_ne_one h01

/-- The observation Hilbert-space dimension `dO` of any `CausalHQMM dH dO` is strictly positive. -/
theorem dO_pos (Ξ : CausalHQMM dH dO) : 0 < dO := by
  by_contra h
  obtain rfl : dO = 0 := Nat.eq_zero_of_not_pos h
  have h10 : (1 : Matrix (Fin dH × Fin 0) (Fin dH × Fin 0) ℂ) = 0 := Subsingleton.elim _ _
  have hid0 : (1 : Matrix (Fin dH) (Fin dH) ℂ) = 0 := by
    calc (1 : Matrix (Fin dH) (Fin dH) ℂ) = Ξ.emissionTransition 0 1 :=
          (Ξ.isTransitionExpectation_emissionTransition 0).2.symm
      _ = Ξ.emissionTransition 0 0 := by rw [h10]
      _ = 0 := map_zero _
  have h01 : (0 : ℂ) = 1 := by
    calc (0 : ℂ) = Ξ.initFunctional 0 := (map_zero _).symm
      _ = Ξ.initFunctional 1 := by rw [hid0]
      _ = 1 := Ξ.initFunctional_one
  exact zero_ne_one h01

@[simp]
theorem initFunctional_apply_one (Ξ : CausalHQMM dH dO) : Ξ.initFunctional 1 = 1 :=
  Ξ.initFunctional_one

@[simp]
theorem hiddenTransition_one (Ξ : CausalHQMM dH dO) (n : ℕ) : Ξ.hiddenTransition n 1 = 1 :=
  (Ξ.isTransitionExpectation_hiddenTransition n).2

@[simp]
theorem emissionTransition_one (Ξ : CausalHQMM dH dO) (n : ℕ) : Ξ.emissionTransition n 1 = 1 :=
  (Ξ.isTransitionExpectation_emissionTransition n).2

/-- Construct a time-homogeneous (stationary) `CausalHQMM` from time-independent transition and
emission expectations. -/
def stationary
    (initFunctional : Matrix (Fin dH) (Fin dH) ℂ →ₗ[ℂ] ℂ)
    (initFunctional_pos : ∀ X, X.PosSemidef → 0 ≤ initFunctional X)
    (initFunctional_one : initFunctional 1 = 1)
    (hidden : Matrix (Fin dH × Fin dH) (Fin dH × Fin dH) ℂ →ₗ[ℂ] Matrix (Fin dH) (Fin dH) ℂ)
    (hHidden : IsTransitionExpectation hidden)
    (emission : Matrix (Fin dH × Fin dO) (Fin dH × Fin dO) ℂ →ₗ[ℂ] Matrix (Fin dH) (Fin dH) ℂ)
    (hEmission : IsTransitionExpectation emission) : CausalHQMM dH dO where
  initFunctional := initFunctional
  initFunctional_pos := initFunctional_pos
  initFunctional_one := initFunctional_one
  hiddenTransition _ := hidden
  isTransitionExpectation_hiddenTransition _ := hHidden
  emissionTransition _ := emission
  isTransitionExpectation_emissionTransition _ := hEmission

section Stationary

variable
    (initFunctional : Matrix (Fin dH) (Fin dH) ℂ →ₗ[ℂ] ℂ)
    (initFunctional_pos : ∀ X, X.PosSemidef → 0 ≤ initFunctional X)
    (initFunctional_one : initFunctional 1 = 1)
    (hidden : Matrix (Fin dH × Fin dH) (Fin dH × Fin dH) ℂ →ₗ[ℂ] Matrix (Fin dH) (Fin dH) ℂ)
    (hHidden : IsTransitionExpectation hidden)
    (emission : Matrix (Fin dH × Fin dO) (Fin dH × Fin dO) ℂ →ₗ[ℂ] Matrix (Fin dH) (Fin dH) ℂ)
    (hEmission : IsTransitionExpectation emission)

/-- Definitional expansion of `CausalHQMM.stationary`. -/
theorem stationary_def :
    stationary initFunctional initFunctional_pos initFunctional_one hidden hHidden emission
        hEmission =
      { initFunctional := initFunctional
        initFunctional_pos := initFunctional_pos
        initFunctional_one := initFunctional_one
        hiddenTransition := fun _ ↦ hidden
        isTransitionExpectation_hiddenTransition := fun _ ↦ hHidden
        emissionTransition := fun _ ↦ emission
        isTransitionExpectation_emissionTransition := fun _ ↦ hEmission } := by rfl

@[simp]
theorem stationary_initFunctional :
    (stationary initFunctional initFunctional_pos initFunctional_one hidden hHidden emission
      hEmission).initFunctional = initFunctional := by rfl

@[simp]
theorem stationary_hiddenTransition (n : ℕ) :
    (stationary initFunctional initFunctional_pos initFunctional_one hidden hHidden emission
      hEmission).hiddenTransition n = hidden := by rfl

@[simp]
theorem stationary_emissionTransition (n : ℕ) :
    (stationary initFunctional initFunctional_pos initFunctional_one hidden hHidden emission
      hEmission).emissionTransition n = emission := by rfl

end Stationary

/-- Conventional (emission-then-transition) one-step Heisenberg block map
`X ↦ E_{H;n}(E_{H,O;n}(a ⊗ₖ b) ⊗ₖ X)` as a `ℂ`-linear map in `X`. -/
def convBlockMap (Ξ : CausalHQMM dH dO) (n : ℕ)
    (a : Matrix (Fin dH) (Fin dH) ℂ) (b : Matrix (Fin dO) (Fin dO) ℂ) :
    Matrix (Fin dH) (Fin dH) ℂ →ₗ[ℂ] Matrix (Fin dH) (Fin dH) ℂ where
  toFun X := Ξ.hiddenTransition n ((Ξ.emissionTransition n (a ⊗ₖ b)) ⊗ₖ X)
  map_add' X Y := by rw [Matrix.kronecker_add, map_add]
  map_smul' c X := by rw [Matrix.kronecker_smul, map_smul, RingHom.id_apply]

/-- Definitional expansion of `CausalHQMM.convBlockMap`. -/
theorem convBlockMap_def (Ξ : CausalHQMM dH dO) (n : ℕ)
    (a : Matrix (Fin dH) (Fin dH) ℂ) (b : Matrix (Fin dO) (Fin dO) ℂ) :
    Ξ.convBlockMap n a b =
      { toFun := fun X ↦ Ξ.hiddenTransition n ((Ξ.emissionTransition n (a ⊗ₖ b)) ⊗ₖ X)
        map_add' := fun X Y ↦ by rw [Matrix.kronecker_add, map_add]
        map_smul' := fun c X ↦ by rw [Matrix.kronecker_smul, map_smul, RingHom.id_apply] } := by
  rfl

/-- Evaluation of `CausalHQMM.convBlockMap`. -/
@[simp, grind =]
theorem convBlockMap_apply (Ξ : CausalHQMM dH dO) (n : ℕ)
    (a : Matrix (Fin dH) (Fin dH) ℂ) (b : Matrix (Fin dO) (Fin dO) ℂ)
    (X : Matrix (Fin dH) (Fin dH) ℂ) :
    Ξ.convBlockMap n a b X = Ξ.hiddenTransition n ((Ξ.emissionTransition n (a ⊗ₖ b)) ⊗ₖ X) := by
  rfl

/-- Unitality of the conventional block map at `a = 1`, `b = 1`, `X = 1`. -/
theorem convBlockMap_one_one (Ξ : CausalHQMM dH dO) (n : ℕ) :
    Ξ.convBlockMap n 1 1 1 = 1 := by
  simp

/-- Positivity of the conventional block map for positive semidefinite `a`, `b`, `X`. -/
theorem convBlockMap_pos (Ξ : CausalHQMM dH dO) (n : ℕ)
    {a : Matrix (Fin dH) (Fin dH) ℂ} {b : Matrix (Fin dO) (Fin dO) ℂ}
    {X : Matrix (Fin dH) (Fin dH) ℂ}
    (ha : a.PosSemidef) (hb : b.PosSemidef) (hX : X.PosSemidef) :
    (Ξ.convBlockMap n a b X).PosSemidef := by
  rw [convBlockMap_apply]
  have hab : (Ξ.emissionTransition n (a ⊗ₖ b)).PosSemidef :=
    (Ξ.isTransitionExpectation_emissionTransition n).isPositiveMap (ha.kronecker hb)
  exact (Ξ.isTransitionExpectation_hiddenTransition n).isPositiveMap (hab.kronecker hX)

/-- Causal (transition-then-emission) one-step Heisenberg block map
`X ↦ E_{H,O;n}(E_{H;n}(a ⊗ₖ X) ⊗ₖ b)` as a `ℂ`-linear map in `X`. -/
def causalBlockMap (Ξ : CausalHQMM dH dO) (n : ℕ)
    (a : Matrix (Fin dH) (Fin dH) ℂ) (b : Matrix (Fin dO) (Fin dO) ℂ) :
    Matrix (Fin dH) (Fin dH) ℂ →ₗ[ℂ] Matrix (Fin dH) (Fin dH) ℂ where
  toFun X := Ξ.emissionTransition n ((Ξ.hiddenTransition n (a ⊗ₖ X)) ⊗ₖ b)
  map_add' X Y := by rw [Matrix.kronecker_add, map_add, Matrix.add_kronecker, map_add]
  map_smul' c X := by
    rw [Matrix.kronecker_smul, map_smul, Matrix.smul_kronecker, map_smul, RingHom.id_apply]

/-- Definitional expansion of `CausalHQMM.causalBlockMap`. -/
theorem causalBlockMap_def (Ξ : CausalHQMM dH dO) (n : ℕ)
    (a : Matrix (Fin dH) (Fin dH) ℂ) (b : Matrix (Fin dO) (Fin dO) ℂ) :
    Ξ.causalBlockMap n a b =
      { toFun := fun X ↦ Ξ.emissionTransition n ((Ξ.hiddenTransition n (a ⊗ₖ X)) ⊗ₖ b)
        map_add' := fun X Y ↦ by
          rw [Matrix.kronecker_add, map_add, Matrix.add_kronecker, map_add]
        map_smul' := fun c X ↦ by
          rw [Matrix.kronecker_smul, map_smul, Matrix.smul_kronecker, map_smul,
            RingHom.id_apply] } := by
  rfl

/-- Evaluation of `CausalHQMM.causalBlockMap`. -/
@[simp, grind =]
theorem causalBlockMap_apply (Ξ : CausalHQMM dH dO) (n : ℕ)
    (a : Matrix (Fin dH) (Fin dH) ℂ) (b : Matrix (Fin dO) (Fin dO) ℂ)
    (X : Matrix (Fin dH) (Fin dH) ℂ) :
    Ξ.causalBlockMap n a b X = Ξ.emissionTransition n ((Ξ.hiddenTransition n (a ⊗ₖ X)) ⊗ₖ b) := by
  rfl

/-- Unitality of the causal block map at `a = 1`, `b = 1`, `X = 1`. -/
theorem causalBlockMap_one_one (Ξ : CausalHQMM dH dO) (n : ℕ) :
    Ξ.causalBlockMap n 1 1 1 = 1 := by
  simp

/-- Positivity of the causal block map for positive semidefinite `a`, `b`, `X`. -/
theorem causalBlockMap_pos (Ξ : CausalHQMM dH dO) (n : ℕ)
    {a : Matrix (Fin dH) (Fin dH) ℂ} {b : Matrix (Fin dO) (Fin dO) ℂ}
    {X : Matrix (Fin dH) (Fin dH) ℂ}
    (ha : a.PosSemidef) (hb : b.PosSemidef) (hX : X.PosSemidef) :
    (Ξ.causalBlockMap n a b X).PosSemidef := by
  rw [causalBlockMap_apply]
  have haX : (Ξ.hiddenTransition n (a ⊗ₖ X)).PosSemidef :=
    (Ξ.isTransitionExpectation_hiddenTransition n).isPositiveMap (ha.kronecker hX)
  exact (Ξ.isTransitionExpectation_emissionTransition n).isPositiveMap (haX.kronecker hb)

end CausalHQMM

/-! ### 3. Finite-Time Joint, Hidden, and Observable Local Functionals -/

private lemma matrix_linearMap_ext_single {I V : Type*} [Finite I] [DecidableEq I]
    [AddCommMonoid V] [Module ℂ V] {L₁ L₂ : Matrix I I ℂ →ₗ[ℂ] V}
    (h : ∀ σ τ : I, L₁ (Matrix.single σ τ 1) = L₂ (Matrix.single σ τ 1)) :
    L₁ = L₂ := by
  cases nonempty_fintype I
  ext1 M
  rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
  have hs : Matrix.single σ τ (M σ τ) = M σ τ • Matrix.single σ τ (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hs, map_smul, map_smul, h]

private def submatrixEquivLM {m m' : Type*} (e : m' ≃ m) :
    Matrix m m ℂ →ₗ[ℂ] Matrix m' m' ℂ where
  toFun M := M.submatrix e e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma isCompletelyPositiveMap_submatrixEquivLM {m m' : Type*} (e : m' ≃ m) :
    Matrix.IsCompletelyPositiveMap (submatrixEquivLM e) := by
  intro k X hX
  let ek : Fin k × m' ≃ Fin k × m := (Equiv.refl (Fin k)).prodCongr e
  have heq : Matrix.idTensorMap (Fin k) (submatrixEquivLM e) X = X.submatrix ek ek := by
    ext ⟨p, i⟩ ⟨q, j⟩
    rfl
  rw [heq]
  exact hX.submatrix ek

private lemma isCompletelyPositiveMap_comp {m n p : Type*}
    {Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix p p ℂ} {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hΨ : Matrix.IsCompletelyPositiveMap Ψ) (hΦ : Matrix.IsCompletelyPositiveMap Φ) :
    Matrix.IsCompletelyPositiveMap (Ψ.comp Φ) := by
  intro k X hX
  rw [Matrix.idTensorMap_comp, LinearMap.comp_apply]
  exact hΨ k (hΦ k hX)

private lemma isCompletelyPositiveMap_idTensorMap {ι m n : Type*} [Finite ι]
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} (hΦ : Matrix.IsCompletelyPositiveMap Φ) :
    Matrix.IsCompletelyPositiveMap (Matrix.idTensorMap ι Φ) := by
  intro k X hX
  let eA : (Fin k × ι) × m ≃ Fin k × (ι × m) := Equiv.prodAssoc (Fin k) ι m
  let eB : (Fin k × ι) × n ≃ Fin k × (ι × n) := Equiv.prodAssoc (Fin k) ι n
  have heq : Matrix.idTensorMap (Fin k) (Matrix.idTensorMap ι Φ) X =
      (Matrix.idTensorMap (Fin k × ι) Φ (X.submatrix eA eA)).submatrix eB.symm eB.symm := by
    ext ⟨p, i, a⟩ ⟨q, j, b⟩
    rfl
  rw [heq]
  exact (hΦ.isPositiveMap_idTensorMap (Fin k × ι) (hX.submatrix eA)).submatrix eB.symm

private lemma idTensorMap_kronecker {k m n : Type*} (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (Y : Matrix k k ℂ) (Z : Matrix m m ℂ) :
    Matrix.idTensorMap k Φ (Y ⊗ₖ Z) = Y ⊗ₖ Φ Z := by
  ext ⟨p, i⟩ ⟨q, j⟩
  have hsub : (Y ⊗ₖ Z).submatrix (p, ·) (q, ·) = Y p q • Z := by
    ext u v
    simp
  simp [Matrix.idTensorMap_apply, hsub]

private def causalShuffleEquiv (dH dO : ℕ) :
    Fin dO × (Fin dH × Fin dH) ≃ (Fin dH × Fin dO) × Fin dH where
  toFun := fun (iO, iH, jH) ↦ ((iH, iO), jH)
  invFun := fun ((iH, iO), jH) ↦ (iO, iH, jH)
  left_inv := fun (_, _, _) ↦ rfl
  right_inv := fun ((_, _), _) ↦ rfl

private def finConsEquiv (α : Type*) (n : ℕ) : α × (Fin n → α) ≃ (Fin (n + 1) → α) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, f ∘ Fin.succ)
  left_inv p := by
    ext1
    · simp
    · ext i; simp
  right_inv f := by
    ext i
    cases i using Fin.cases <;> simp

private def finSnocEquiv (α : Type*) (n : ℕ) : (Fin n → α) × α ≃ (Fin (n + 1) → α) where
  toFun p := Fin.snoc p.1 p.2
  invFun f := (f ∘ Fin.castSucc, f (Fin.last n))
  left_inv p := by
    ext1
    · ext i; simp
    · simp
  right_inv f := by
    ext i
    cases i using Fin.lastCases <;> simp

/-- Unital `⋆`-algebra embedding `M ↦ M ⊗ 1` of the `n`-site algebra into the `(n + 1)`-site
algebra by inserting the identity matrix at site `Fin.last n`. -/
def extendRightOne {α : Type*} [Fintype α] [DecidableEq α] (n : ℕ) :
    Matrix (Fin n → α) (Fin n → α) ℂ →⋆ₐ[ℂ] Matrix (Fin (n + 1) → α) (Fin (n + 1) → α) ℂ where
  toFun M := (M ⊗ₖ (1 : Matrix α α ℂ)).submatrix (finSnocEquiv α n).symm (finSnocEquiv α n).symm
  map_one' := by
    rw [Matrix.one_kronecker_one]
    exact Matrix.submatrix_one_equiv (finSnocEquiv α n).symm
  map_mul' M N := by
    calc ((M * N) ⊗ₖ (1 : Matrix α α ℂ)).submatrix
            (finSnocEquiv α n).symm (finSnocEquiv α n).symm
        = ((M * N) ⊗ₖ ((1 : Matrix α α ℂ) * 1)).submatrix
            (finSnocEquiv α n).symm (finSnocEquiv α n).symm := by rw [Matrix.one_mul]
      _ = ((M ⊗ₖ (1 : Matrix α α ℂ)) * (N ⊗ₖ (1 : Matrix α α ℂ))).submatrix
            (finSnocEquiv α n).symm (finSnocEquiv α n).symm := by rw [Matrix.mul_kronecker_mul]
      _ = _ := (Matrix.submatrix_mul_equiv _ _ _ (finSnocEquiv α n).symm _).symm
  map_zero' := by ext σ τ; simp
  map_add' M N := by ext σ τ; simp [Matrix.add_kronecker]
  commutes' c := by
    ext σ τ
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.submatrix_apply, Matrix.smul_apply]
    rw [Matrix.smul_kronecker, Matrix.one_kronecker_one, Matrix.smul_apply]
    congr 1
    exact congr_fun₂ (Matrix.submatrix_one_equiv (finSnocEquiv α n).symm) σ τ
  map_star' M := by
    rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

/-- Entrywise evaluation of `extendRightOne`. -/
@[simp, grind =]
theorem extendRightOne_apply {α : Type*} [Fintype α] [DecidableEq α] (n : ℕ)
    (M : Matrix (Fin n → α) (Fin n → α) ℂ) (σ τ : Fin (n + 1) → α) :
    extendRightOne n M σ τ =
      M (σ ∘ Fin.castSucc) (τ ∘ Fin.castSucc) *
        (1 : Matrix α α ℂ) (σ (Fin.last n)) (τ (Fin.last n)) := by
  rfl

/-- `extendRightOne` sends a factorized Kronecker product `Matrix.piKronecker f` to
`Matrix.piKronecker (Fin.snoc f 1)`. -/
@[simp]
theorem extendRightOne_piKronecker {α : Type*} [Fintype α] [DecidableEq α] (n : ℕ)
    (f : Fin n → Matrix α α ℂ) :
    extendRightOne n (Matrix.piKronecker f) = Matrix.piKronecker (Fin.snoc f 1) := by
  ext σ τ
  rw [extendRightOne_apply, Matrix.piKronecker_apply, Matrix.piKronecker_apply,
    Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [Fin.snoc_castSucc]
  · simp [Fin.snoc_last]

/-- `extendRightOne` preserves positive semidefiniteness. -/
theorem extendRightOne_posSemidef {α : Type*} [Fintype α] [DecidableEq α] (n : ℕ)
    {M : Matrix (Fin n → α) (Fin n → α) ℂ} (hM : M.PosSemidef) :
    (extendRightOne n M).PosSemidef :=
  (hM.kronecker Matrix.PosSemidef.one).submatrix (finSnocEquiv α n).symm

namespace CausalHQMM

variable {dH dO : ℕ}

private def causalStepMap (Ξ : CausalHQMM dH dO) (t : ℕ) :
    Matrix ((Fin dH × Fin dO) × Fin dH) ((Fin dH × Fin dO) × Fin dH) ℂ →ₗ[ℂ]
      Matrix (Fin dH) (Fin dH) ℂ :=
  (Ξ.emissionTransition t).comp <|
    (submatrixEquivLM (Equiv.prodComm (Fin dH) (Fin dO))).comp <|
      (Matrix.idTensorMap (Fin dO) (Ξ.hiddenTransition t)).comp
        (submatrixEquivLM (causalShuffleEquiv dH dO))

private lemma isCompletelyPositiveMap_causalStepMap (Ξ : CausalHQMM dH dO) (t : ℕ) :
    Matrix.IsCompletelyPositiveMap (causalStepMap Ξ t) :=
  isCompletelyPositiveMap_comp (Ξ.isTransitionExpectation_emissionTransition t).1 <|
    isCompletelyPositiveMap_comp (isCompletelyPositiveMap_submatrixEquivLM _) <|
      isCompletelyPositiveMap_comp
        (isCompletelyPositiveMap_idTensorMap (Ξ.isTransitionExpectation_hiddenTransition t).1)
        (isCompletelyPositiveMap_submatrixEquivLM _)

private lemma causalStepMap_kronecker (Ξ : CausalHQMM dH dO) (t : ℕ)
    (a : Matrix (Fin dH) (Fin dH) ℂ) (b : Matrix (Fin dO) (Fin dO) ℂ)
    (X : Matrix (Fin dH) (Fin dH) ℂ) :
    causalStepMap Ξ t ((a ⊗ₖ b) ⊗ₖ X) = Ξ.causalBlockMap t a b X := by
  have hshuf :
      (((a ⊗ₖ b) ⊗ₖ X).submatrix (causalShuffleEquiv dH dO) (causalShuffleEquiv dH dO)) =
        b ⊗ₖ (a ⊗ₖ X) := by
    ext ⟨iO, iH, jH⟩ ⟨kO, kH, lH⟩
    simp only [Matrix.submatrix_apply, causalShuffleEquiv, Equiv.coe_fn_mk,
      Matrix.kronecker_apply]
    ring
  have hswap (W : Matrix (Fin dH) (Fin dH) ℂ) :
      ((b ⊗ₖ W).submatrix (Equiv.prodComm (Fin dH) (Fin dO))
          (Equiv.prodComm (Fin dH) (Fin dO))) =
        W ⊗ₖ b := by
    ext ⟨iH, iO⟩ ⟨kH, kO⟩
    simp only [Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
      Matrix.kronecker_apply]
    ring
  simp only [causalStepMap, LinearMap.comp_apply, submatrixEquivLM]
  change Ξ.emissionTransition t
    ((Matrix.idTensorMap (Fin dO) (Ξ.hiddenTransition t)
      (((a ⊗ₖ b) ⊗ₖ X).submatrix (causalShuffleEquiv dH dO)
        (causalShuffleEquiv dH dO))).submatrix
      (Equiv.prodComm (Fin dH) (Fin dO)) (Equiv.prodComm (Fin dH) (Fin dO))) = _
  rw [hshuf, idTensorMap_kronecker, hswap, causalBlockMap_apply]

/-- Iterated `n`-step causal Heisenberg map starting at discrete time `t`, mapping any `n`-site
joint hidden–observable matrix to an operator on the hidden space at time `t`. -/
def causalChainMap (Ξ : CausalHQMM dH dO) :
    ∀ (_t n : ℕ),
      Matrix (Fin n → Fin dH × Fin dO) (Fin n → Fin dH × Fin dO) ℂ →ₗ[ℂ]
        Matrix (Fin dH) (Fin dH) ℂ
  | _, 0 =>
      { toFun := fun M ↦ M Fin.elim0 Fin.elim0 • 1
        map_add' := fun M N ↦ by simp [add_smul]
        map_smul' := fun c M ↦ by simp [mul_smul] }
  | t, n + 1 =>
      (causalStepMap Ξ t).comp <|
        (Matrix.idTensorMap (Fin dH × Fin dO) (causalChainMap Ξ (t + 1) n)).comp
          (submatrixEquivLM (finConsEquiv (Fin dH × Fin dO) n))

/-- Complete positivity of `CausalHQMM.causalChainMap`. -/
theorem isCompletelyPositiveMap_causalChainMap (Ξ : CausalHQMM dH dO) (t n : ℕ) :
    Matrix.IsCompletelyPositiveMap (Ξ.causalChainMap t n) := by
  induction n generalizing t with
  | zero =>
    intro k X hX
    let X₀ : Matrix (Fin k) (Fin k) ℂ :=
      X.submatrix (fun p ↦ (p, Fin.elim0)) (fun p ↦ (p, Fin.elim0))
    have hX₀ : X₀.PosSemidef := hX.submatrix _
    have heq : Matrix.idTensorMap (Fin k) (Ξ.causalChainMap t 0) X =
        X₀ ⊗ₖ (1 : Matrix (Fin dH) (Fin dH) ℂ) := by
      ext ⟨p, i⟩ ⟨q, j⟩
      simp [causalChainMap, Matrix.idTensorMap_apply, X₀]
    rw [heq]
    exact hX₀.kronecker Matrix.PosSemidef.one
  | succ n ih =>
    exact isCompletelyPositiveMap_comp (isCompletelyPositiveMap_causalStepMap Ξ t) <|
      isCompletelyPositiveMap_comp (isCompletelyPositiveMap_idTensorMap (ih (t + 1)))
        (isCompletelyPositiveMap_submatrixEquivLM _)

/-- Evaluation of `CausalHQMM.causalChainMap` on a factorized Kronecker product. -/
theorem causalChainMap_kron (Ξ : CausalHQMM dH dO) (t n : ℕ)
    (a : Fin n → Matrix (Fin dH) (Fin dH) ℂ)
    (b : Fin n → Matrix (Fin dO) (Fin dO) ℂ) :
    Ξ.causalChainMap t n (Matrix.piKronecker fun m ↦ a m ⊗ₖ b m) =
      Fin.foldr n (fun m X ↦ Ξ.causalBlockMap (t + m) (a m) (b m) X) 1 := by
  induction n generalizing t with
  | zero =>
    simp [causalChainMap, Matrix.piKronecker_apply]
  | succ n ih =>
    have hcons :
        ((Matrix.piKronecker fun m : Fin (n + 1) ↦ a m ⊗ₖ b m).submatrix
            (finConsEquiv (Fin dH × Fin dO) n) (finConsEquiv (Fin dH × Fin dO) n)) =
          (a 0 ⊗ₖ b 0) ⊗ₖ Matrix.piKronecker (fun m : Fin n ↦ a m.succ ⊗ₖ b m.succ) := by
      ext ⟨x, σ⟩ ⟨y, τ⟩
      simp only [Matrix.submatrix_apply, finConsEquiv, Equiv.coe_fn_mk,
        Matrix.piKronecker_apply, Matrix.kronecker_apply]
      rw [Fin.prod_univ_succ]
      simp
    simp only [causalChainMap, LinearMap.comp_apply, submatrixEquivLM]
    change causalStepMap Ξ t
      (Matrix.idTensorMap (Fin dH × Fin dO) (Ξ.causalChainMap (t + 1) n)
        ((Matrix.piKronecker fun m : Fin (n + 1) ↦ a m ⊗ₖ b m).submatrix
          (finConsEquiv (Fin dH × Fin dO) n) (finConsEquiv (Fin dH × Fin dO) n))) = _
    have ht0 : t + ((0 : Fin (n + 1)) : ℕ) = t := by simp
    rw [hcons, idTensorMap_kronecker, causalStepMap_kronecker, ih (t + 1), Fin.foldr_succ, ht0]
    congr 1
    refine congrArg (fun f ↦ Fin.foldr n f 1) (funext fun m ↦ funext fun X ↦ ?_)
    have hidx : t + 1 + (m : ℕ) = t + (m.succ : ℕ) := by simp [Fin.val_succ]; omega
    rw [hidx]

/-- Finite-time `n`-site joint `ℂ`-linear expectation functional `ψ_{H,O}` of a causal HQMM. -/
def jointLocalFunctional (Ξ : CausalHQMM dH dO) (n : ℕ) :
    Matrix (Fin n → Fin dH × Fin dO) (Fin n → Fin dH × Fin dO) ℂ →ₗ[ℂ] ℂ :=
  Ξ.initFunctional.comp (Ξ.causalChainMap 0 n)

/-- Definitional expansion of `CausalHQMM.jointLocalFunctional`. -/
theorem jointLocalFunctional_def (Ξ : CausalHQMM dH dO) (n : ℕ) :
    Ξ.jointLocalFunctional n = Ξ.initFunctional.comp (Ξ.causalChainMap 0 n) := by
  rfl

/-- Evaluation of `CausalHQMM.jointLocalFunctional` via `CausalHQMM.causalChainMap`. -/
theorem jointLocalFunctional_apply (Ξ : CausalHQMM dH dO) (n : ℕ)
    (M : Matrix (Fin n → Fin dH × Fin dO) (Fin n → Fin dH × Fin dO) ℂ) :
    Ξ.jointLocalFunctional n M = Ξ.initFunctional (Ξ.causalChainMap 0 n M) := by
  rfl

/-- Evaluation of `CausalHQMM.jointLocalFunctional` on factorized local tensors
`⨂_{m=0}^{n-1} (a_m ⊗ₖ b_m)`. -/
@[simp]
theorem jointLocalFunctional_kron (Ξ : CausalHQMM dH dO) (n : ℕ)
    (a : Fin n → Matrix (Fin dH) (Fin dH) ℂ)
    (b : Fin n → Matrix (Fin dO) (Fin dO) ℂ) :
    Ξ.jointLocalFunctional n (Matrix.piKronecker fun m ↦ a m ⊗ₖ b m) =
      Ξ.initFunctional (Fin.foldr n (fun m X ↦ Ξ.causalBlockMap m (a m) (b m) X) 1) := by
  rw [jointLocalFunctional_apply, causalChainMap_kron]
  congr 2
  exact funext fun m ↦ funext fun X ↦ by rw [Nat.zero_add]

private lemma single_eq_piKronecker_kronecker (n : ℕ)
    (σ τ : Fin n → Fin dH × Fin dO) :
    Matrix.single σ τ (1 : ℂ) =
      Matrix.piKronecker (fun m : Fin n ↦
        Matrix.single (σ m).1 (τ m).1 (1 : ℂ) ⊗ₖ
          Matrix.single (σ m).2 (τ m).2 (1 : ℂ)) := by
  ext u v
  rw [Matrix.piKronecker_apply]
  by_cases huv : σ = u ∧ τ = v
  · rcases huv with ⟨rfl, rfl⟩
    rw [Matrix.single_apply_same, Finset.prod_eq_one]
    intro m _
    simp
  · rw [Matrix.single_apply, ite_eq_right_iff.mpr fun h ↦ (huv h).elim]
    symm
    have hex : ∃ m : Fin n, ¬((σ m).1 = (u m).1 ∧ (τ m).1 = (v m).1 ∧
        (σ m).2 = (u m).2 ∧ (τ m).2 = (v m).2) := by
      by_contra hall
      push Not at hall
      exact huv ⟨funext fun m ↦ Prod.ext (hall m).1 (hall m).2.2.1,
        funext fun m ↦ Prod.ext (hall m).2.1 (hall m).2.2.2⟩
    obtain ⟨m, hm⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ m) ?_
    rw [Matrix.kroneckerMap_apply]
    by_cases h1 : (σ m).1 = (u m).1 ∧ (τ m).1 = (v m).1
    · have h2 : ¬((σ m).2 = (u m).2 ∧ (τ m).2 = (v m).2) := fun h2 ↦
        hm ⟨h1.1, h1.2, h2.1, h2.2⟩
      rw [Matrix.single_apply (σ m).2, ite_eq_right_iff.mpr fun h ↦ (h2 h).elim, mul_zero]
    · rw [Matrix.single_apply (σ m).1, ite_eq_right_iff.mpr fun h ↦ (h1 h).elim, zero_mul]

/-- Evaluation of `CausalHQMM.jointLocalFunctional` on a standard basis matrix unit
`Matrix.single σ τ 1`. -/
theorem jointLocalFunctional_single (Ξ : CausalHQMM dH dO) (n : ℕ)
    (σ τ : Fin n → Fin dH × Fin dO) :
    Ξ.jointLocalFunctional n (Matrix.single σ τ 1) =
      Ξ.initFunctional
        (Fin.foldr n
          (fun m X ↦
            Ξ.causalBlockMap m
              (Matrix.single (σ m).1 (τ m).1 1)
              (Matrix.single (σ m).2 (τ m).2 1) X)
          1) := by
  rw [single_eq_piKronecker_kronecker, jointLocalFunctional_kron]

private lemma foldr_causalBlockMap_one (Ξ : CausalHQMM dH dO) :
    ∀ (t n : ℕ), Fin.foldr n (fun m X ↦ Ξ.causalBlockMap (t + m) 1 1 X) 1 = 1
  | _, 0 => rfl
  | t, n + 1 => by
      rw [Fin.foldr_succ]
      have htail :
          Fin.foldr n (fun m X ↦ Ξ.causalBlockMap (t + (m.succ : ℕ)) 1 1 X) 1 = 1 := by
        convert foldr_causalBlockMap_one Ξ (t + 1) n using 2
        ext m X
        have hidx : t + (m.succ : ℕ) = t + 1 + (m : ℕ) := by simp [Fin.val_succ]; omega
        rw [hidx]
      rw [htail, causalBlockMap_one_one]

/-- Unitality of `CausalHQMM.jointLocalFunctional`. -/
@[simp]
theorem jointLocalFunctional_one (Ξ : CausalHQMM dH dO) (n : ℕ) :
    Ξ.jointLocalFunctional n 1 = 1 := by
  have hone :
      (1 : Matrix (Fin n → Fin dH × Fin dO) (Fin n → Fin dH × Fin dO) ℂ) =
        Matrix.piKronecker (fun _ : Fin n ↦
          (1 : Matrix (Fin dH) (Fin dH) ℂ) ⊗ₖ (1 : Matrix (Fin dO) (Fin dO) ℂ)) := by
    simp_rw [Matrix.one_kronecker_one]
    exact Matrix.piKronecker_one.symm
  rw [hone, jointLocalFunctional_kron]
  have hf : Fin.foldr n (fun m X ↦ Ξ.causalBlockMap m 1 1 X) 1 = 1 := by
    simpa using foldr_causalBlockMap_one Ξ 0 n
  rw [hf, Ξ.initFunctional_one]

/-- Positivity of `CausalHQMM.jointLocalFunctional` on positive semidefinite `n`-site operators. -/
theorem jointLocalFunctional_pos (Ξ : CausalHQMM dH dO) (n : ℕ)
    (M : Matrix (Fin n → Fin dH × Fin dO) (Fin n → Fin dH × Fin dO) ℂ)
    (hM : M.PosSemidef) :
    0 ≤ Ξ.jointLocalFunctional n M := by
  rw [jointLocalFunctional_apply]
  exact Ξ.initFunctional_pos _ ((Ξ.isCompletelyPositiveMap_causalChainMap 0 n).isPositiveMap hM)

/-- Projective consistency of `CausalHQMM.jointLocalFunctional`: inserting `1` at site `n`
(`Fin.last n`) recovers `Ξ.jointLocalFunctional n`. -/
@[simp]
theorem jointLocalFunctional_consistent (Ξ : CausalHQMM dH dO) (n : ℕ)
    (M : Matrix (Fin n → Fin dH × Fin dO) (Fin n → Fin dH × Fin dO) ℂ) :
    Ξ.jointLocalFunctional (n + 1) (extendRightOne n M) = Ξ.jointLocalFunctional n M := by
  suffices hLM :
      (Ξ.jointLocalFunctional (n + 1)).comp (extendRightOne n).toLinearMap =
        Ξ.jointLocalFunctional n from
    LinearMap.congr_fun hLM M
  refine matrix_linearMap_ext_single fun σ τ ↦ ?_
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, StarAlgHom.coe_toAlgHom]
  let a : Fin n → Matrix (Fin dH) (Fin dH) ℂ :=
    fun m ↦ Matrix.single (σ m).1 (τ m).1 1
  let b : Fin n → Matrix (Fin dO) (Fin dO) ℂ :=
    fun m ↦ Matrix.single (σ m).2 (τ m).2 1
  rw [single_eq_piKronecker_kronecker n σ τ, extendRightOne_piKronecker]
  have hsnoc :
      Fin.snoc (α := fun _ ↦ Matrix (Fin dH × Fin dO) (Fin dH × Fin dO) ℂ)
          (fun m ↦ a m ⊗ₖ b m) 1 =
        fun m : Fin (n + 1) ↦
          Fin.snoc (α := fun _ ↦ Matrix (Fin dH) (Fin dH) ℂ) a 1 m ⊗ₖ
            Fin.snoc (α := fun _ ↦ Matrix (Fin dO) (Fin dO) ℂ) b 1 m := by
    ext1 m
    cases m using Fin.lastCases with
    | last =>
      rw [Fin.snoc_last, Fin.snoc_last, Fin.snoc_last, Matrix.one_kronecker_one]
    | cast i => simp [Fin.snoc_castSucc]
  rw [hsnoc, jointLocalFunctional_kron, jointLocalFunctional_kron, Fin.foldr_succ_last]
  simp [Fin.snoc_last, Fin.snoc_castSucc, a, b]

end CausalHQMM

private def arrowProdEquiv (α β γ : Type*) : (γ → α × β) ≃ (γ → α) × (γ → β) where
  toFun f := (fun i ↦ (f i).1, fun i ↦ (f i).2)
  invFun p i := (p.1 i, p.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Unital `⋆`-algebra embedding `Y ↦ 1^{\otimes n} ⊗ Y` of the `n`-site observable algebra into
the `n`-site joint hidden–observable algebra. -/
def observableEmbed (dH dO n : ℕ) :
    Matrix (Fin n → Fin dO) (Fin n → Fin dO) ℂ →⋆ₐ[ℂ]
      Matrix (Fin n → Fin dH × Fin dO) (Fin n → Fin dH × Fin dO) ℂ where
  toFun Y :=
    ((1 : Matrix (Fin n → Fin dH) (Fin n → Fin dH) ℂ) ⊗ₖ Y).submatrix
      (arrowProdEquiv (Fin dH) (Fin dO) (Fin n))
      (arrowProdEquiv (Fin dH) (Fin dO) (Fin n))
  map_one' := by
    rw [Matrix.one_kronecker_one]
    exact Matrix.submatrix_one_equiv _
  map_mul' Y₁ Y₂ := by
    calc ((1 : Matrix (Fin n → Fin dH) (Fin n → Fin dH) ℂ) ⊗ₖ (Y₁ * Y₂)).submatrix _ _
        = (((1 : Matrix (Fin n → Fin dH) (Fin n → Fin dH) ℂ) * 1) ⊗ₖ (Y₁ * Y₂)).submatrix _ _ := by
          rw [Matrix.one_mul]
      _ = (((1 : Matrix (Fin n → Fin dH) (Fin n → Fin dH) ℂ) ⊗ₖ Y₁) *
            ((1 : Matrix (Fin n → Fin dH) (Fin n → Fin dH) ℂ) ⊗ₖ Y₂)).submatrix _ _ := by
          rw [Matrix.mul_kronecker_mul]
      _ = _ := (Matrix.submatrix_mul_equiv _ _ _ (arrowProdEquiv (Fin dH) (Fin dO) (Fin n)) _).symm
  map_zero' := by ext σ τ; simp
  map_add' Y₁ Y₂ := by ext σ τ; simp [Matrix.kronecker_add]
  commutes' c := by
    ext σ τ
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.submatrix_apply, Matrix.smul_apply]
    rw [Matrix.kronecker_smul, Matrix.one_kronecker_one, Matrix.smul_apply]
    congr 1
    exact congr_fun₂ (Matrix.submatrix_one_equiv _) σ τ
  map_star' Y := by
    rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

@[simp]
theorem observableEmbed_apply (dH dO n : ℕ)
    (Y : Matrix (Fin n → Fin dO) (Fin n → Fin dO) ℂ) (σ τ : Fin n → Fin dH × Fin dO) :
    observableEmbed dH dO n Y σ τ =
      (1 : Matrix (Fin n → Fin dH) (Fin n → Fin dH) ℂ) (fun m ↦ (σ m).1) (fun m ↦ (τ m).1) *
        Y (fun m ↦ (σ m).2) (fun m ↦ (τ m).2) := by rfl

/-- `observableEmbed` sends `Matrix.piKronecker b` to `Matrix.piKronecker (fun m ↦ 1 ⊗ₖ b m)`. -/
@[simp]
theorem observableEmbed_piKronecker (dH dO n : ℕ)
    (b : Fin n → Matrix (Fin dO) (Fin dO) ℂ) :
    observableEmbed dH dO n (Matrix.piKronecker b) =
      Matrix.piKronecker (fun m : Fin n ↦ (1 : Matrix (Fin dH) (Fin dH) ℂ) ⊗ₖ b m) := by
  have h1 :
      (1 : Matrix (Fin n → Fin dH) (Fin n → Fin dH) ℂ) =
        Matrix.piKronecker (fun _ : Fin n ↦ (1 : Matrix (Fin dH) (Fin dH) ℂ)) :=
    Matrix.piKronecker_one.symm
  ext σ τ
  change (((1 : Matrix (Fin n → Fin dH) (Fin n → Fin dH) ℂ) ⊗ₖ Matrix.piKronecker b)
      (fun m ↦ (σ m).1, fun m ↦ (σ m).2) (fun m ↦ (τ m).1, fun m ↦ (τ m).2)) = _
  rw [Matrix.kronecker_apply, h1, Matrix.piKronecker_apply, Matrix.piKronecker_apply,
    Matrix.piKronecker_apply, ← Finset.prod_mul_distrib]
  rfl

/-- `observableEmbed` preserves positive semidefiniteness. -/
theorem observableEmbed_posSemidef (dH dO n : ℕ)
    {Y : Matrix (Fin n → Fin dO) (Fin n → Fin dO) ℂ} (hY : Y.PosSemidef) :
    (observableEmbed dH dO n Y).PosSemidef :=
  (Matrix.PosSemidef.one.kronecker hY).submatrix _

/-- `observableEmbed` commutes with `extendRightOne`. -/
theorem observableEmbed_extendRightOne (dH dO n : ℕ)
    (Y : Matrix (Fin n → Fin dO) (Fin n → Fin dO) ℂ) :
    observableEmbed dH dO (n + 1) (extendRightOne n Y) =
      extendRightOne n (observableEmbed dH dO n Y) := by
  ext σ τ
  change ((1 : Matrix (Fin (n + 1) → Fin dH) (Fin (n + 1) → Fin dH) ℂ)
      (fun m ↦ (σ m).1) (fun m ↦ (τ m).1) *
      (Y (fun m ↦ (σ m.castSucc).2) (fun m ↦ (τ m.castSucc).2) *
        (1 : Matrix (Fin dO) (Fin dO) ℂ) (σ (Fin.last n)).2 (τ (Fin.last n)).2)) =
    (((1 : Matrix (Fin n → Fin dH) (Fin n → Fin dH) ℂ)
        (fun m ↦ (σ m.castSucc).1) (fun m ↦ (τ m.castSucc).1) *
        Y (fun m ↦ (σ m.castSucc).2) (fun m ↦ (τ m.castSucc).2)) *
      (1 : Matrix (Fin dH × Fin dO) (Fin dH × Fin dO) ℂ) (σ (Fin.last n)) (τ (Fin.last n)))
  have hH :
      (1 : Matrix (Fin (n + 1) → Fin dH) (Fin (n + 1) → Fin dH) ℂ)
          (fun m ↦ (σ m).1) (fun m ↦ (τ m).1) =
        (1 : Matrix (Fin n → Fin dH) (Fin n → Fin dH) ℂ)
          (fun m ↦ (σ m.castSucc).1) (fun m ↦ (τ m.castSucc).1) *
          (1 : Matrix (Fin dH) (Fin dH) ℂ) (σ (Fin.last n)).1 (τ (Fin.last n)).1 := by
    have heq := congr_fun₂
      (extendRightOne_piKronecker n (fun _ : Fin n ↦ (1 : Matrix (Fin dH) (Fin dH) ℂ)))
      (fun m ↦ (σ m).1) (fun m ↦ (τ m).1)
    have hsnoc : Fin.snoc (fun _ : Fin n ↦ (1 : Matrix (Fin dH) (Fin dH) ℂ)) 1 =
        fun _ : Fin (n + 1) ↦ (1 : Matrix (Fin dH) (Fin dH) ℂ) := by
      ext1 m; cases m using Fin.lastCases <;> simp
    rw [Matrix.piKronecker_one, hsnoc, Matrix.piKronecker_one] at heq
    exact heq.symm
  have hHO :
      (1 : Matrix (Fin dH × Fin dO) (Fin dH × Fin dO) ℂ) (σ (Fin.last n)) (τ (Fin.last n)) =
        (1 : Matrix (Fin dH) (Fin dH) ℂ) (σ (Fin.last n)).1 (τ (Fin.last n)).1 *
          (1 : Matrix (Fin dO) (Fin dO) ℂ) (σ (Fin.last n)).2 (τ (Fin.last n)).2 := by
    rw [← Matrix.one_kronecker_one]
    rfl
  rw [hH, hHO]
  ring

/-- Unital `⋆`-algebra embedding `X ↦ X ⊗ 1^{\otimes n}` of the `n`-site hidden algebra into the
`n`-site joint hidden–observable algebra. -/
def hiddenEmbed (dH dO n : ℕ) :
    Matrix (Fin n → Fin dH) (Fin n → Fin dH) ℂ →⋆ₐ[ℂ]
      Matrix (Fin n → Fin dH × Fin dO) (Fin n → Fin dH × Fin dO) ℂ where
  toFun X :=
    (X ⊗ₖ (1 : Matrix (Fin n → Fin dO) (Fin n → Fin dO) ℂ)).submatrix
      (arrowProdEquiv (Fin dH) (Fin dO) (Fin n))
      (arrowProdEquiv (Fin dH) (Fin dO) (Fin n))
  map_one' := by
    rw [Matrix.one_kronecker_one]
    exact Matrix.submatrix_one_equiv _
  map_mul' X₁ X₂ := by
    calc ((X₁ * X₂) ⊗ₖ (1 : Matrix (Fin n → Fin dO) (Fin n → Fin dO) ℂ)).submatrix _ _
        = ((X₁ * X₂) ⊗ₖ ((1 : Matrix (Fin n → Fin dO) (Fin n → Fin dO) ℂ) * 1)).submatrix _ _ := by
          rw [Matrix.one_mul]
      _ = ((X₁ ⊗ₖ (1 : Matrix (Fin n → Fin dO) (Fin n → Fin dO) ℂ)) *
            (X₂ ⊗ₖ (1 : Matrix (Fin n → Fin dO) (Fin n → Fin dO) ℂ))).submatrix _ _ := by
          rw [Matrix.mul_kronecker_mul]
      _ = _ := (Matrix.submatrix_mul_equiv _ _ _ (arrowProdEquiv (Fin dH) (Fin dO) (Fin n)) _).symm
  map_zero' := by ext σ τ; simp
  map_add' X₁ X₂ := by ext σ τ; simp [Matrix.add_kronecker]
  commutes' c := by
    ext σ τ
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.submatrix_apply, Matrix.smul_apply]
    rw [Matrix.smul_kronecker, Matrix.one_kronecker_one, Matrix.smul_apply]
    congr 1
    exact congr_fun₂ (Matrix.submatrix_one_equiv _) σ τ
  map_star' X := by
    rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

@[simp]
theorem hiddenEmbed_apply (dH dO n : ℕ)
    (X : Matrix (Fin n → Fin dH) (Fin n → Fin dH) ℂ) (σ τ : Fin n → Fin dH × Fin dO) :
    hiddenEmbed dH dO n X σ τ =
      X (fun m ↦ (σ m).1) (fun m ↦ (τ m).1) *
        (1 : Matrix (Fin n → Fin dO) (Fin n → Fin dO) ℂ) (fun m ↦ (σ m).2) (fun m ↦ (τ m).2) := by
  rfl

namespace CausalHQMM

variable {dH dO : ℕ}

/-- Marginal `n`-site hidden `ℂ`-linear expectation functional `ψ_H` of a causal HQMM, obtained by
restricting `ψ_{H,O}` to `B_H^{\otimes n} ⊗ 1^{\otimes n}`. -/
def hiddenLocalFunctional (Ξ : CausalHQMM dH dO) (n : ℕ) :
    Matrix (Fin n → Fin dH) (Fin n → Fin dH) ℂ →ₗ[ℂ] ℂ :=
  (Ξ.jointLocalFunctional n).comp (hiddenEmbed dH dO n).toLinearMap

/-- Definitional expansion of `CausalHQMM.hiddenLocalFunctional`. -/
theorem hiddenLocalFunctional_def (Ξ : CausalHQMM dH dO) (n : ℕ) :
    Ξ.hiddenLocalFunctional n =
      (Ξ.jointLocalFunctional n).comp (hiddenEmbed dH dO n).toLinearMap := by
  rfl

/-- Evaluation of `CausalHQMM.hiddenLocalFunctional`. -/
@[simp, grind =]
theorem hiddenLocalFunctional_apply (Ξ : CausalHQMM dH dO) (n : ℕ)
    (X : Matrix (Fin n → Fin dH) (Fin n → Fin dH) ℂ) :
    Ξ.hiddenLocalFunctional n X = Ξ.jointLocalFunctional n (hiddenEmbed dH dO n X) := by
  rfl

/-- Unitality of `CausalHQMM.hiddenLocalFunctional`. -/
theorem hiddenLocalFunctional_one (Ξ : CausalHQMM dH dO) (n : ℕ) :
    Ξ.hiddenLocalFunctional n 1 = 1 := by
  simp

/-- Marginal `n`-site observable `ℂ`-linear expectation functional `ψ_O` (the observation process)
of a causal HQMM, obtained by setting `a_m = 1` across all hidden tensor factors. -/
def observableLocalFunctional (Ξ : CausalHQMM dH dO) (n : ℕ) :
    Matrix (Fin n → Fin dO) (Fin n → Fin dO) ℂ →ₗ[ℂ] ℂ :=
  (Ξ.jointLocalFunctional n).comp (observableEmbed dH dO n).toLinearMap

/-- Definitional expansion of `CausalHQMM.observableLocalFunctional`. -/
theorem observableLocalFunctional_def (Ξ : CausalHQMM dH dO) (n : ℕ) :
    Ξ.observableLocalFunctional n =
      (Ξ.jointLocalFunctional n).comp (observableEmbed dH dO n).toLinearMap := by
  rfl

/-- Evaluation of `CausalHQMM.observableLocalFunctional`. -/
@[simp, grind =]
theorem observableLocalFunctional_apply (Ξ : CausalHQMM dH dO) (n : ℕ)
    (Y : Matrix (Fin n → Fin dO) (Fin n → Fin dO) ℂ) :
    Ξ.observableLocalFunctional n Y = Ξ.jointLocalFunctional n (observableEmbed dH dO n Y) := by
  rfl

/-- Evaluation of `CausalHQMM.observableLocalFunctional` on factorized local observables
`⨂_{m=0}^{n-1} b_m`. -/
theorem observableLocalFunctional_kron (Ξ : CausalHQMM dH dO) (n : ℕ)
    (b : Fin n → Matrix (Fin dO) (Fin dO) ℂ) :
    Ξ.observableLocalFunctional n (Matrix.piKronecker b) =
      Ξ.initFunctional (Fin.foldr n (fun m X ↦ Ξ.causalBlockMap m 1 (b m) X) 1) := by
  rw [observableLocalFunctional_apply, observableEmbed_piKronecker, jointLocalFunctional_kron]

/-- Unitality of `CausalHQMM.observableLocalFunctional`. -/
theorem observableLocalFunctional_one (Ξ : CausalHQMM dH dO) (n : ℕ) :
    Ξ.observableLocalFunctional n 1 = 1 := by
  simp

/-- Positivity of `CausalHQMM.observableLocalFunctional` on positive semidefinite observables. -/
theorem observableLocalFunctional_pos (Ξ : CausalHQMM dH dO) (n : ℕ)
    (Y : Matrix (Fin n → Fin dO) (Fin n → Fin dO) ℂ) (hY : Y.PosSemidef) :
    0 ≤ Ξ.observableLocalFunctional n Y := by
  rw [observableLocalFunctional_apply]
  exact Ξ.jointLocalFunctional_pos n _ (observableEmbed_posSemidef dH dO n hY)

/-- Projective consistency of `CausalHQMM.observableLocalFunctional`: inserting `1` at site `n`
(`Fin.last n`) recovers `Ξ.observableLocalFunctional n`. -/
theorem observableLocalFunctional_consistent (Ξ : CausalHQMM dH dO) (n : ℕ)
    (Y : Matrix (Fin n → Fin dO) (Fin n → Fin dO) ℂ) :
    Ξ.observableLocalFunctional (n + 1) (extendRightOne n Y) =
      Ξ.observableLocalFunctional n Y := by
  rw [observableLocalFunctional_apply, observableEmbed_extendRightOne,
    jointLocalFunctional_consistent, observableLocalFunctional_apply]

end CausalHQMM

/-! ### 4. Kraus Emission Map and Nested Kraus Formula -/

/-- General Kraus emission map `M ↦ ∑ k, ∑ l, A k * M.submatrix (·, k) (·, l) * (A l)ᴴ`
associated with a family of Kraus matrices `A : β → Matrix α α ℂ`. -/
def krausEmissionMap {α β : Type*} [Fintype α] [Fintype β]
    (A : β → Matrix α α ℂ) : Matrix (α × β) (α × β) ℂ →ₗ[ℂ] Matrix α α ℂ where
  toFun M := ∑ k : β, ∑ l : β, A k * M.submatrix (·, k) (·, l) * (A l)ᴴ
  map_add' M N := by
    simp only [show ∀ k l, (M + N).submatrix (·, k) (·, l) =
        M.submatrix (·, k) (·, l) + N.submatrix (·, k) (·, l) from fun _ _ ↦ rfl,
      Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c M := by
    simp only [show ∀ k l, (c • M).submatrix (·, k) (·, l) =
        c • M.submatrix (·, k) (·, l) from fun _ _ ↦ rfl,
      Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, RingHom.id_apply]

/-- Underlying function expansion of `krausEmissionMap`. -/
theorem krausEmissionMap_def {α β : Type*} [Fintype α] [Fintype β]
    (A : β → Matrix α α ℂ) :
    ⇑(krausEmissionMap A) = fun M ↦ ∑ k : β, ∑ l : β, A k * M.submatrix (·, k) (·, l) * (A l)ᴴ := by
  rfl

/-- Evaluation of `krausEmissionMap`. -/
@[simp, grind =]
theorem krausEmissionMap_apply {α β : Type*} [Fintype α] [Fintype β]
    (A : β → Matrix α α ℂ) (M : Matrix (α × β) (α × β) ℂ) :
    krausEmissionMap A M = ∑ k : β, ∑ l : β, A k * M.submatrix (·, k) (·, l) * (A l)ᴴ := by
  rfl

/-- Evaluation of `krausEmissionMap` on a Kronecker product `X ⊗ₖ Y`. -/
theorem krausEmissionMap_kron {α β : Type*} [Fintype α] [Fintype β]
    (A : β → Matrix α α ℂ) (X : Matrix α α ℂ) (Y : Matrix β β ℂ) :
    krausEmissionMap A (X ⊗ₖ Y) = ∑ k : β, ∑ l : β, Y k l • (A k * X * (A l)ᴴ) := by
  rw [krausEmissionMap_apply]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  have hsub : (X ⊗ₖ Y).submatrix (·, k) (·, l) = Y k l • X := by
    ext i j
    simp [mul_comm]
  rw [hsub, Matrix.mul_smul, Matrix.smul_mul]

private lemma krausEmissionMap_eq_unitaryChannel {α β : Type*} [Fintype α] [Fintype β]
    (A : β → Matrix α α ℂ) :
    krausEmissionMap A =
      Matrix.unitaryChannel (Matrix.of fun i (p : α × β) ↦ A p.2 i p.1) := by
  ext1 M
  ext i₁ i₂
  simp only [krausEmissionMap_apply, Matrix.unitaryChannel_apply, Matrix.sum_apply,
    Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply, Matrix.conjTranspose_apply,
    Matrix.submatrix_apply]
  calc ∑ k : β, ∑ l : β, ∑ j₂ : α, (∑ j₁ : α, A k i₁ j₁ * M (j₁, k) (j₂, l)) * star (A l i₂ j₂)
      = ∑ l : β, ∑ j₂ : α, ∑ k : β,
          (∑ j₁ : α, A k i₁ j₁ * M (j₁, k) (j₂, l)) * star (A l i₂ j₂) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm
    _ = ∑ j₂ : α, ∑ l : β,
          (∑ j₁ : α, ∑ k : β, A k i₁ j₁ * M (j₁, k) (j₂, l)) * star (A l i₂ j₂) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j₂ _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          rw [← Finset.sum_mul]
          exact congrArg (· * star (A l i₂ j₂)) Finset.sum_comm

private lemma isCompletelyPositiveMap_unitaryChannel {m n : Type*} [Fintype m]
    (W : Matrix n m ℂ) :
    Matrix.IsCompletelyPositiveMap (Matrix.unitaryChannel W) := by
  intro k X hX
  have heq : Matrix.idTensorMap (Fin k) (Matrix.unitaryChannel W) X =
      ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ W) * X *
        ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ W)ᴴ := by
    have hleft (a : Fin k) (i : n) (d : Fin k) (q : m) :
        (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ W) * X) (a, i) (d, q) =
          ∑ p : m, W i p * X (a, p) (d, q) := by
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply,
        Matrix.one_apply]
      rw [Finset.sum_eq_single a]
      · simp
      · intro c _ hca; simp [hca.symm]
      · simp
    ext ⟨a, i⟩ ⟨b, j⟩
    simp only [Matrix.idTensorMap_apply, Matrix.unitaryChannel_apply, Matrix.mul_apply,
      Fintype.sum_prod_type, hleft, Matrix.conjTranspose_apply, Matrix.kronecker_apply,
      Matrix.one_apply, Matrix.submatrix_apply]
    rw [Finset.sum_eq_single b]
    · simp [Finset.sum_mul, mul_assoc]
    · intro d _ hdb; simp [hdb.symm]
    · simp
  rw [heq]
  exact hX.mul_mul_conjTranspose_same ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ W)

/-- `krausEmissionMap A` is completely positive for every Kraus family `A`. -/
theorem isCompletelyPositiveMap_krausEmissionMap {α β : Type*} [Fintype α] [Fintype β]
    (A : β → Matrix α α ℂ) :
    Matrix.IsCompletelyPositiveMap (krausEmissionMap A) := by
  rw [krausEmissionMap_eq_unitaryChannel]
  exact isCompletelyPositiveMap_unitaryChannel _

/-- Evaluation of `krausEmissionMap A` at `1`. -/
theorem krausEmissionMap_one {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (A : β → Matrix α α ℂ) :
    krausEmissionMap A 1 = ∑ k : β, A k * (A k)ᴴ := by
  rw [← Matrix.one_kronecker_one, krausEmissionMap_kron]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single k]
  · simp
  · intro l _ hlk
    simp [Matrix.one_apply_ne hlk.symm]
  · simp

/-- Whenever the Kraus operators satisfy the gauge normalization `∑ k, A k * (A k)ᴴ = 1`,
`krausEmissionMap A` is a transition expectation. -/
theorem isTransitionExpectation_krausEmissionMap {α β : Type*}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {A : β → Matrix α α ℂ} (hA : ∑ k : β, A k * (A k)ᴴ = 1) :
    IsTransitionExpectation (krausEmissionMap A) :=
  ⟨isCompletelyPositiveMap_krausEmissionMap A, (krausEmissionMap_one A).trans hA⟩

/-- Suffix operator `T_r` for the last `r` steps (`n - r, ..., n - 1`) of a causal HQMM on
factorized tensors `(a_m, b_m)`. -/
def causalSuffixOp {dH dO n : ℕ} (Ξ : CausalHQMM dH dO)
    (a : Fin n → Matrix (Fin dH) (Fin dH) ℂ)
    (b : Fin n → Matrix (Fin dO) (Fin dO) ℂ)
    (r : ℕ) (hr : r ≤ n) : Matrix (Fin dH) (Fin dH) ℂ :=
  Fin.foldr r
    (fun i X ↦
      Ξ.causalBlockMap (n - r + i) (a ⟨n - r + i, by omega⟩) (b ⟨n - r + i, by omega⟩) X)
    1

@[simp]
theorem causalSuffixOp_zero {dH dO n : ℕ} (Ξ : CausalHQMM dH dO)
    (a : Fin n → Matrix (Fin dH) (Fin dH) ℂ)
    (b : Fin n → Matrix (Fin dO) (Fin dO) ℂ) :
    causalSuffixOp Ξ a b 0 (Nat.zero_le n) = 1 := by
  rfl

theorem causalSuffixOp_succ {dH dO n : ℕ} (Ξ : CausalHQMM dH dO)
    (a : Fin n → Matrix (Fin dH) (Fin dH) ℂ)
    (b : Fin n → Matrix (Fin dO) (Fin dO) ℂ)
    (r : ℕ) (hr : r + 1 ≤ n) :
    causalSuffixOp Ξ a b (r + 1) hr =
      Ξ.causalBlockMap (n - (r + 1))
        (a ⟨n - (r + 1), by omega⟩) (b ⟨n - (r + 1), by omega⟩)
        (causalSuffixOp Ξ a b r (by omega)) := by
  unfold causalSuffixOp
  rw [Fin.foldr_succ]
  simp only [Fin.val_zero, Nat.add_zero]
  congr 1
  refine congrArg (fun f ↦ Fin.foldr r f 1) (funext fun i ↦ funext fun X ↦ ?_)
  have hidx : n - (r + 1) + (i.succ : ℕ) = n - r + (i : ℕ) := by simp [Fin.val_succ]; omega
  have hfin : (⟨n - (r + 1) + (i.succ : ℕ), by omega⟩ : Fin n) = ⟨n - r + (i : ℕ), by omega⟩ :=
    Fin.ext hidx
  rw [hfin, hidx]

/-- Inductive Kraus expansion of the suffix operator `causalSuffixOp` for `0 ≤ r ≤ n`. -/
theorem causalSuffixOp_eq_kraus_sum {dH dO n : ℕ} (Ξ : CausalHQMM dH dO)
    (A : Fin dO → Matrix (Fin dH) (Fin dH) ℂ)
    (hE : ∀ m : Fin n, Ξ.emissionTransition m = krausEmissionMap A)
    (a : Fin n → Matrix (Fin dH) (Fin dH) ℂ)
    (b : Fin n → Matrix (Fin dO) (Fin dO) ℂ)
    (r : ℕ) (hr : r ≤ n) :
    causalSuffixOp Ξ a b r hr =
      ∑ k : Fin r → Fin dO, ∑ l : Fin r → Fin dO,
        (∏ i : Fin r, b ⟨n - r + i, by omega⟩ (k i) (l i)) •
          Fin.foldr r
            (fun i X ↦
              A (k i) *
                Ξ.hiddenTransition (n - r + i) (a ⟨n - r + i, by omega⟩ ⊗ₖ X) *
                (A (l i))ᴴ)
            1 := by
  induction r with
  | zero =>
    simp [causalSuffixOp_zero]
  | succ r ih =>
    rw [causalSuffixOp_succ Ξ a b r hr]
    let m₀ : Fin n := ⟨n - (r + 1), by omega⟩
    change Ξ.causalBlockMap m₀ (a m₀) (b m₀) (causalSuffixOp Ξ a b r (by omega)) = _
    rw [CausalHQMM.causalBlockMap_apply, hE m₀, krausEmissionMap_kron, ih (by omega)]
    have hstep (k₀ l₀ : Fin dO) :
        b m₀ k₀ l₀ •
            (A k₀ *
              Ξ.hiddenTransition m₀
                (a m₀ ⊗ₖ
                  ∑ k' : Fin r → Fin dO, ∑ l' : Fin r → Fin dO,
                    (∏ i : Fin r, b ⟨n - r + i, by omega⟩ (k' i) (l' i)) •
                      Fin.foldr r
                        (fun i X ↦
                          A (k' i) *
                            Ξ.hiddenTransition (n - r + i) (a ⟨n - r + i, by omega⟩ ⊗ₖ X) *
                            (A (l' i))ᴴ)
                        1) *
              (A l₀)ᴴ) =
          ∑ k' : Fin r → Fin dO, ∑ l' : Fin r → Fin dO,
            (b m₀ k₀ l₀ * ∏ i : Fin r, b ⟨n - r + i, by omega⟩ (k' i) (l' i)) •
              (A k₀ *
                Ξ.hiddenTransition m₀
                  (a m₀ ⊗ₖ
                    Fin.foldr r
                      (fun i X ↦
                        A (k' i) *
                          Ξ.hiddenTransition (n - r + i) (a ⟨n - r + i, by omega⟩ ⊗ₖ X) *
                          (A (l' i))ᴴ)
                      1) *
                (A l₀)ᴴ) := by
      let L : Matrix (Fin dH) (Fin dH) ℂ →ₗ[ℂ] Matrix (Fin dH) (Fin dH) ℂ :=
        { toFun := fun X ↦ A k₀ * Ξ.hiddenTransition m₀ (a m₀ ⊗ₖ X) * (A l₀)ᴴ
          map_add' := fun X Y ↦ by
            rw [Matrix.kronecker_add, map_add, Matrix.mul_add, Matrix.add_mul]
          map_smul' := fun c X ↦ by
            rw [Matrix.kronecker_smul, map_smul, Matrix.mul_smul, Matrix.smul_mul,
              RingHom.id_apply] }
      change b m₀ k₀ l₀ • L (∑ k', ∑ l', _ • _) = _
      simp only [map_sum, map_smul, Finset.smul_sum, smul_smul]
      rfl
    simp_rw [hstep]
    symm
    rw [← (finConsEquiv (Fin dO) r).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k₀ _ ↦ ?_
    simp_rw [← (finConsEquiv (Fin dO) r).sum_comp, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l₀ _ ↦ Finset.sum_congr rfl fun k' _ ↦
      Finset.sum_congr rfl fun l' _ ↦ ?_
    dsimp only [finConsEquiv, Equiv.coe_fn_mk]
    have hm₀_val : n - (r + 1) + (0 : Fin (r + 1)) = (m₀ : ℕ) := by simp [m₀]
    have hm₀_fin : (⟨n - (r + 1) + (0 : Fin (r + 1)), by omega⟩ : Fin n) = m₀ :=
      Fin.ext hm₀_val
    have hidx (i : Fin r) : n - (r + 1) + (i.succ : ℕ) = n - r + (i : ℕ) := by
      simp [Fin.val_succ]; omega
    have hfin (i : Fin r) :
        (⟨n - (r + 1) + (i.succ : ℕ), by omega⟩ : Fin n) = ⟨n - r + (i : ℕ), by omega⟩ :=
      Fin.ext (hidx i)
    congr 1
    · rw [Fin.prod_univ_succ, hm₀_fin, Fin.cons_zero, Fin.cons_zero]
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [hfin i, Fin.cons_succ, Fin.cons_succ]
    · rw [Fin.foldr_succ, hm₀_fin, hm₀_val, Fin.cons_zero, Fin.cons_zero]
      congr 2
      congr 1
      congr 1
      refine congrArg (fun f ↦ Fin.foldr r f 1) (funext fun i ↦ funext fun X ↦ ?_)
      rw [hfin i, hidx i, Fin.cons_succ, Fin.cons_succ]

/-- **Nested Kraus representation of finite-time causal HQMM expectations**
(Theorem 3.1, Eq. (15)): when every emission
transition expectation `Ξ.emissionTransition m` (`m < n`) is given by `krausEmissionMap A`, the
`n`-site joint expectation on a factorized tensor `⨂_{m=0}^{n-1} (a_m ⊗ₖ b_m)` expands into the
nested Kraus sum over `k, l : Fin n → Fin dO`. -/
theorem causal_state_kraus {dH dO n : ℕ} (Ξ : CausalHQMM dH dO)
    (A : Fin dO → Matrix (Fin dH) (Fin dH) ℂ)
    (hE : ∀ m : Fin n, Ξ.emissionTransition m = krausEmissionMap A)
    (a : Fin n → Matrix (Fin dH) (Fin dH) ℂ)
    (b : Fin n → Matrix (Fin dO) (Fin dO) ℂ) :
    Ξ.jointLocalFunctional n (Matrix.piKronecker fun m ↦ a m ⊗ₖ b m) =
      ∑ k : Fin n → Fin dO, ∑ l : Fin n → Fin dO,
        (∏ m : Fin n, b m (k m) (l m)) *
          Ξ.initFunctional
            (Fin.foldr n
              (fun m X ↦
                A (k m) * Ξ.hiddenTransition m (a m ⊗ₖ X) * (A (l m))ᴴ)
              1) := by
  rw [CausalHQMM.jointLocalFunctional_kron]
  have hsuf :
      Fin.foldr n (fun m X ↦ Ξ.causalBlockMap m (a m) (b m) X) 1 =
        causalSuffixOp Ξ a b n le_rfl := by
    unfold causalSuffixOp
    refine congrArg (fun f ↦ Fin.foldr n f 1) (funext fun m ↦ funext fun X ↦ ?_)
    have h0 : n - n + (m : ℕ) = (m : ℕ) := by omega
    have hf : (⟨n - n + (m : ℕ), by omega⟩ : Fin n) = m := Fin.ext h0
    rw [hf, h0]
  rw [hsuf, causalSuffixOp_eq_kraus_sum Ξ A hE a b n le_rfl, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, smul_eq_mul]
  congr 1
  · refine Finset.prod_congr rfl fun m _ ↦ ?_
    have hf : (⟨n - n + (m : ℕ), by omega⟩ : Fin n) = m := Fin.ext (by simp)
    rw [hf]
  · congr 1
    refine congrArg (fun f ↦ Fin.foldr n f 1) (funext fun m ↦ funext fun X ↦ ?_)
    have h0 : n - n + (m : ℕ) = (m : ℕ) := by omega
    have hf : (⟨n - n + (m : ℕ), by omega⟩ : Fin n) = m := Fin.ext h0
    rw [hf, h0]

/-! ### 5. Isometric Valence-Bond Hidden Transition Example -/

/-- Isometric hidden transition expectation `X ↦ Vᴴ * X * V` associated with a matrix
`V : Matrix (α × α) α ℂ`. -/
def isometricHiddenTransition {α : Type*} [Fintype α]
    (V : Matrix (α × α) α ℂ) : Matrix (α × α) (α × α) ℂ →ₗ[ℂ] Matrix α α ℂ :=
  Matrix.unitaryChannel (Vᴴ)

/-- Definitional expansion of `isometricHiddenTransition`. -/
theorem isometricHiddenTransition_def {α : Type*} [Fintype α]
    (V : Matrix (α × α) α ℂ) :
    isometricHiddenTransition V = Matrix.unitaryChannel (Vᴴ) := by
  rfl

/-- Evaluation of `isometricHiddenTransition`. -/
@[simp, grind =]
theorem isometricHiddenTransition_apply {α : Type*} [Fintype α]
    (V : Matrix (α × α) α ℂ) (X : Matrix (α × α) (α × α) ℂ) :
    isometricHiddenTransition V X = Vᴴ * X * V := by
  simp [isometricHiddenTransition_def, Matrix.unitaryChannel_apply]

/-- Whenever `V : Matrix (α × α) α ℂ` is an isometry (`Vᴴ * V = 1`), `isometricHiddenTransition V`
is a transition expectation. -/
theorem isTransitionExpectation_isometricHiddenTransition {α : Type*}
    [Fintype α] [DecidableEq α] {V : Matrix (α × α) α ℂ} (hV : Vᴴ * V = 1) :
    IsTransitionExpectation (isometricHiddenTransition V) := by
  refine ⟨isCompletelyPositiveMap_unitaryChannel (Vᴴ), ?_⟩
  rw [isometricHiddenTransition_apply, Matrix.mul_one, hV]

/-- Maximally entangled spin-1/2 singlet vector `ψ⁻ = 2⁻¹/² (|↑↓⟩ - |↓↑⟩)` in `ℂ^{Fin 2 × Fin 2}`.
-/
def singletVec : Fin 2 × Fin 2 → ℂ
  | (0, 1) => ((Real.sqrt 2 : ℂ))⁻¹
  | (1, 0) => -((Real.sqrt 2 : ℂ))⁻¹
  | _ => 0

/-- Symmetric `S^z = 0` spin-1/2 triplet vector `ψ⁺ = 2⁻¹/² (|↑↓⟩ + |↓↑⟩)` in `ℂ^{Fin 2 × Fin 2}`.
-/
def tripletVec : Fin 2 × Fin 2 → ℂ
  | (0, 1) => ((Real.sqrt 2 : ℂ))⁻¹
  | (1, 0) => ((Real.sqrt 2 : ℂ))⁻¹
  | _ => 0

/-- Valence-bond isometry `V : ℂ^2 → ℂ^2 ⊗ ℂ^2` mapping `|↑⟩ ↦ ψ⁻` and `|↓⟩ ↦ ψ⁺`. -/
def valenceBondIsometry : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ :=
  Matrix.of fun p j ↦ if j = 0 then singletVec p else tripletVec p

/-- `valenceBondIsometry` maps `|↑⟩ = ![1, 0]` to `singletVec`. -/
@[simp]
theorem valenceBondIsometry_mulVec_up :
    valenceBondIsometry *ᵥ ![1, 0] = singletVec := by
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [valenceBondIsometry, Matrix.mulVec, dotProduct]

/-- `valenceBondIsometry` maps `|↓⟩ = ![0, 1]` to `tripletVec`. -/
@[simp]
theorem valenceBondIsometry_mulVec_down :
    valenceBondIsometry *ᵥ ![0, 1] = tripletVec := by
  ext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [valenceBondIsometry, Matrix.mulVec, dotProduct]

/-- Isometry normalization `Vᴴ * V = 1` for `valenceBondIsometry`. -/
@[simp]
theorem valenceBondIsometry_conjTranspose_mul_self :
    valenceBondIsometryᴴ * valenceBondIsometry = 1 := by
  have hsq : (((Real.sqrt 2 : ℂ))⁻¹) * (((Real.sqrt 2 : ℂ))⁻¹) = (2 : ℂ)⁻¹ := by
    have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)
    have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast Real.sqrt_ne_zero'.mpr (by positivity : (0 : ℝ) < 2)
    field_simp [hne]
    exact h2.symm
  ext i j
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue,
    Matrix.conjTranspose_apply, valenceBondIsometry, Matrix.of_apply, singletVec, tripletVec]
  fin_cases i <;> fin_cases j <;>
    simp [Fin.isValue, hsq] <;> norm_num

/-- `isometricHiddenTransition valenceBondIsometry` is a transition expectation. -/
theorem isTransitionExpectation_valenceBond :
    IsTransitionExpectation (isometricHiddenTransition valenceBondIsometry) :=
  isTransitionExpectation_isometricHiddenTransition valenceBondIsometry_conjTranspose_mul_self

/-- Explicit Kraus expansion of the conventional HQMM update
`F_{a,b}(x) = E_H(E_{H,O}(a ⊗ₖ b) ⊗ₖ x)` for an isometric hidden transition `V` and Kraus emission
`A`. -/
theorem convBlockMap_isometric_kraus {dH dO : ℕ} (Ξ : CausalHQMM dH dO) (n : ℕ)
    (V : Matrix (Fin dH × Fin dH) (Fin dH) ℂ)
    (A : Fin dO → Matrix (Fin dH) (Fin dH) ℂ)
    (hH : Ξ.hiddenTransition n = isometricHiddenTransition V)
    (hE : Ξ.emissionTransition n = krausEmissionMap A)
    (a x : Matrix (Fin dH) (Fin dH) ℂ) (b : Matrix (Fin dO) (Fin dO) ℂ) :
    Ξ.convBlockMap n a b x =
      ∑ k : Fin dO, ∑ l : Fin dO, b k l • (Vᴴ * ((A k * a * (A l)ᴴ) ⊗ₖ x) * V) := by
  rw [CausalHQMM.convBlockMap_apply, hH, hE, krausEmissionMap_kron]
  have hsum :
      (∑ k : Fin dO, ∑ l : Fin dO, b k l • (A k * a * (A l)ᴴ)) ⊗ₖ x =
        ∑ k : Fin dO, ∑ l : Fin dO, b k l • ((A k * a * (A l)ᴴ) ⊗ₖ x) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul, mul_assoc]
  rw [hsum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, isometricHiddenTransition_apply]

/-- Explicit Kraus expansion of `CausalHQMM.causalBlockMap` for an isometric hidden transition `V`
and Kraus emission `A`. -/
theorem causalBlockMap_isometric_kraus {dH dO : ℕ} (Ξ : CausalHQMM dH dO) (n : ℕ)
    (V : Matrix (Fin dH × Fin dH) (Fin dH) ℂ)
    (A : Fin dO → Matrix (Fin dH) (Fin dH) ℂ)
    (hH : Ξ.hiddenTransition n = isometricHiddenTransition V)
    (hE : Ξ.emissionTransition n = krausEmissionMap A)
    (a x : Matrix (Fin dH) (Fin dH) ℂ) (b : Matrix (Fin dO) (Fin dO) ℂ) :
    Ξ.causalBlockMap n a b x =
      ∑ k : Fin dO, ∑ l : Fin dO, b k l • (A k * (Vᴴ * (a ⊗ₖ x) * V) * (A l)ᴴ) := by
  rw [CausalHQMM.causalBlockMap_apply, hH, hE, krausEmissionMap_kron,
    isometricHiddenTransition_apply]

/-- Explicit Kraus expansion of the valence-bond causal block update
`G_{a,b}(x) = E_{H,O}(E_H(x ⊗ₖ a) ⊗ₖ b)` retaining `x ↦ Vᴴ * (x ⊗ₖ a) * V` inside each Kraus
sandwich. -/
theorem valenceBondCausalUpdate_eq {dH dO : ℕ}
    (V : Matrix (Fin dH × Fin dH) (Fin dH) ℂ)
    (A : Fin dO → Matrix (Fin dH) (Fin dH) ℂ)
    (a x : Matrix (Fin dH) (Fin dH) ℂ) (b : Matrix (Fin dO) (Fin dO) ℂ) :
    krausEmissionMap A (isometricHiddenTransition V (x ⊗ₖ a) ⊗ₖ b) =
      ∑ k : Fin dO, ∑ l : Fin dO, b k l • (A k * (Vᴴ * (x ⊗ₖ a) * V) * (A l)ᴴ) := by
  rw [krausEmissionMap_kron, isometricHiddenTransition_apply]

/-- Stationary spin-1/2 causal HQMM driven by `valenceBondIsometry`, the maximally mixed initial
density `2⁻¹ • 1`, and any Kraus emission family `A : Fin dO → Matrix (Fin 2) (Fin 2) ℂ`
satisfying `∑ k, A k * (A k)ᴴ = 1`. -/
def valenceBondCausalHQMM {dO : ℕ}
    (A : Fin dO → Matrix (Fin 2) (Fin 2) ℂ)
    (hA : ∑ k : Fin dO, A k * (A k)ᴴ = 1) : CausalHQMM 2 dO :=
  have hρ : (((Fintype.card (Fin 2) : ℝ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).IsDensityMatrix :=
    Matrix.isDensityMatrix_inv_card_smul_one
  CausalHQMM.stationary
    (densityFunctional (((Fintype.card (Fin 2) : ℝ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℂ)))
    (densityFunctional_pos hρ)
    (densityFunctional_one hρ)
    (isometricHiddenTransition valenceBondIsometry)
    isTransitionExpectation_valenceBond
    (krausEmissionMap A)
    (isTransitionExpectation_krausEmissionMap hA)

end Papers.arxiv_2605_24431
