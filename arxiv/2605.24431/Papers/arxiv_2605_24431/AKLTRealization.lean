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

public import Papers.arxiv_2605_24431.AKLTState

/-!
# Causal HQMM Realization of the Infinite-Volume AKLT State

This module formalizes Section 3 and the infinite-volume quasi-local
C*-algebraic state extensions of Definition B.1, Theorem 3.1, and Theorem 3.2 of
Abdessatar Souissi and Amenallah Andolsi, *"AKLT State is Indeed the Observation Process of a
causal Hidden quantum Markov Model"* (`arXiv:2605.24431v2`), verified under standard Lean axioms.

## Main definitions

- `Papers.arxiv_2605_24431.CausalHQMM.jointWeakState`,
  `Papers.arxiv_2605_24431.CausalHQMM.observableWeakState`,
  `Papers.arxiv_2605_24431.CausalHQMM.hiddenWeakState`: local C*-algebra states in
  `TauCeti.stateSpace` induced by a causal HQMM.
- `Papers.arxiv_2605_24431.akltEmissionExpectation`: AKLT Kraus emission expectation
  `E_{O,H}(X ⊗ Y) = ∑_{k, l} ⟨k|Y|l⟩ A_k X A_lᴴ` (Eq. (14)).
- `Papers.arxiv_2605_24431.akltHiddenExpectation`: rank-one maximally-mixing hidden transition
  expectation `E_H(X ⊗ Z) = (1/2) Tr(X) Z` (Eq. (16)).
- `Papers.arxiv_2605_24431.akltInitState` and `Papers.arxiv_2605_24431.akltCausalHQMM`:
  normalized trace state `φ_{H,1} = (1/2) Tr` and the stationary AKLT causal HQMM on
  `B(H_{1/2}) ⊗ B(H_1)`.

## Main results

- `Papers.arxiv_2605_24431.CausalHQMM.existsUnique_jointInfiniteState`,
  `Papers.arxiv_2605_24431.existsUnique_observableInfiniteEmbed`,
  `Papers.arxiv_2605_24431.existsUnique_hiddenInfiniteEmbed`, and
  `Papers.arxiv_2605_24431.CausalHQMM.pullback_jointInfiniteState_observable`: unique extension
  of `ψ_{H,O}` to the bipartite quasi-local C*-algebra `(B_H ⊗ B_O)^{⊗ ℕ}` and identification of
  its observable marginal `ψ_O = ψ_{H,O}|_{B_O^{⊗ ℕ}}` (Definition B.1).
- `Papers.arxiv_2605_24431.causal_state_kraus_infinite_aklt`: Theorem 3.1
  (Eq. (15)) for the infinite-volume
  joint state `Ψ_{H,O}` on `(B(H_{1/2}) ⊗ B(H_1))^{⊗ ℕ}` with AKLT emission expectations.
- `Papers.arxiv_2605_24431.akltCausalHQMM_jointLocalFunctional_kron`,
  `Papers.arxiv_2605_24431.akltCausalHQMM_observableLocalFunctional_kron`,
  `Papers.arxiv_2605_24431.akltCausalHQMM_observableLocalFunctional_kron_transposed`,
  `Papers.arxiv_2605_24431.akltCausalHQMM_observableLocalFunctional_eq_akltLocalState`,
  `Papers.arxiv_2605_24431.akltInfiniteState_eq_causalHQMM_observationProcess`, and
  `Papers.arxiv_2605_24431.exists_aklt_causalHQMM_infinite_realization`: Theorem 3.2
  (Eq. (19)), proving that
  the infinite-volume AKLT state is the exact observation process of `akltCausalHQMM` both locally
  and on the full quasi-local C*-algebra `B(H_1)^{⊗ ℕ}`.
-/

public section

noncomputable section

open Matrix Complex
open scoped ComplexOrder Kronecker MatrixOrder

namespace Papers.arxiv_2605_24431

/-! ### 1. Infinite-Volume Quasi-Local C*-States and Marginals of a Causal HQMM -/

/-- `hiddenEmbed` preserves positive semidefiniteness. -/
theorem hiddenEmbed_posSemidef (dH dO n : ℕ)
    {X : Matrix (Fin n → Fin dH) (Fin n → Fin dH) ℂ} (hX : X.PosSemidef) :
    (hiddenEmbed dH dO n X).PosSemidef := by
  have heq :
      hiddenEmbed dH dO n X =
        (X ⊗ₖ (1 : Matrix (Fin n → Fin dO) (Fin n → Fin dO) ℂ)).submatrix
          (fun f ↦ (fun m ↦ (f m).1, fun m ↦ (f m).2))
          (fun f ↦ (fun m ↦ (f m).1, fun m ↦ (f m).2)) := by
    ext σ τ
    simp
  rw [heq]
  exact (hX.kronecker Matrix.PosSemidef.one).submatrix _

/-- `hiddenEmbed` commutes with `extendRightOne`. -/
theorem hiddenEmbed_extendRightOne (dH dO n : ℕ)
    (X : Matrix (Fin n → Fin dH) (Fin n → Fin dH) ℂ) :
    hiddenEmbed dH dO (n + 1) (extendRightOne n X) =
      extendRightOne n (hiddenEmbed dH dO n X) := by
  ext σ τ
  simp only [hiddenEmbed_apply, extendRightOne_apply]
  have hO :
      (1 : Matrix (Fin (n + 1) → Fin dO) (Fin (n + 1) → Fin dO) ℂ)
          (fun m ↦ (σ m).2) (fun m ↦ (τ m).2) =
        (1 : Matrix (Fin n → Fin dO) (Fin n → Fin dO) ℂ)
          (fun m ↦ (σ m.castSucc).2) (fun m ↦ (τ m.castSucc).2) *
          (1 : Matrix (Fin dO) (Fin dO) ℂ) (σ (Fin.last n)).2 (τ (Fin.last n)).2 := by
    have heq := congr_fun₂
      (extendRightOne_piKronecker n (fun _ : Fin n ↦ (1 : Matrix (Fin dO) (Fin dO) ℂ)))
      (fun m ↦ (σ m).2) (fun m ↦ (τ m).2)
    have hsnoc : Fin.snoc (fun _ : Fin n ↦ (1 : Matrix (Fin dO) (Fin dO) ℂ)) 1 =
        fun _ : Fin (n + 1) ↦ (1 : Matrix (Fin dO) (Fin dO) ℂ) := by
      ext1 m; cases m using Fin.lastCases <;> simp
    rw [Matrix.piKronecker_one, hsnoc, Matrix.piKronecker_one, extendRightOne_apply] at heq
    exact heq.symm
  have hHO :
      (1 : Matrix (Fin dH × Fin dO) (Fin dH × Fin dO) ℂ) (σ (Fin.last n)) (τ (Fin.last n)) =
        (1 : Matrix (Fin dH) (Fin dH) ℂ) (σ (Fin.last n)).1 (τ (Fin.last n)).1 *
          (1 : Matrix (Fin dO) (Fin dO) ℂ) (σ (Fin.last n)).2 (τ (Fin.last n)).2 := by
    rw [← Matrix.one_kronecker_one]
    rfl
  have hc1 (f : Fin (n + 1) → Fin dH × Fin dO) :
      (fun m ↦ (f m).1) ∘ Fin.castSucc = fun m ↦ (f m.castSucc).1 := rfl
  have hc2 (f : Fin (n + 1) → Fin dH × Fin dO) :
      (fun m ↦ ((f ∘ Fin.castSucc) m).2) = fun m ↦ (f m.castSucc).2 := rfl
  have hc3 (f : Fin (n + 1) → Fin dH × Fin dO) :
      (fun m ↦ ((f ∘ Fin.castSucc) m).1) = fun m ↦ (f m.castSucc).1 := rfl
  rw [hO, hHO, hc1, hc1, hc2, hc2, hc3, hc3]
  ring

/-- Injectivity of `observableEmbed dH dO n` when `0 < dH`. -/
theorem observableEmbed_injective {dH dO : ℕ} (hdH : 0 < dH) (n : ℕ) :
    Function.Injective (observableEmbed dH dO n) := by
  rw [injective_iff_map_eq_zero]
  intro Y hY
  let i₀ : Fin dH := ⟨0, hdH⟩
  ext σ τ
  have happ := congr_fun₂ hY (fun m ↦ (i₀, σ m)) (fun m ↦ (i₀, τ m))
  rw [observableEmbed_apply, Matrix.zero_apply] at happ
  simpa using happ

/-- Injectivity of `hiddenEmbed dH dO n` when `0 < dO`. -/
theorem hiddenEmbed_injective {dH dO : ℕ} (hdO : 0 < dO) (n : ℕ) :
    Function.Injective (hiddenEmbed dH dO n) := by
  rw [injective_iff_map_eq_zero]
  intro X hX
  let j₀ : Fin dO := ⟨0, hdO⟩
  ext σ τ
  have happ := congr_fun₂ hX (fun m ↦ (σ m, j₀)) (fun m ↦ (τ m, j₀))
  rw [hiddenEmbed_apply, Matrix.zero_apply] at happ
  simpa using happ

/-- Observable local C*-algebra embedding `1_H ⊗ ·` on `SpinLocalAlgebra`. -/
def cstarObservableEmbed (dH dO n : ℕ) :
    SpinLocalAlgebra (Fin n → Fin dO) →⋆ₐ[ℂ] SpinLocalAlgebra (Fin n → Fin dH × Fin dO) :=
  ((SpinLocalAlgebra.ofMatrix (I := Fin n → Fin dH × Fin dO)).toStarAlgHom.comp
    (observableEmbed dH dO n)).comp
    (SpinLocalAlgebra.ofMatrix (I := Fin n → Fin dO)).symm.toStarAlgHom

@[simp]
theorem cstarObservableEmbed_ofMatrix (dH dO n : ℕ)
    (Y : Matrix (Fin n → Fin dO) (Fin n → Fin dO) ℂ) :
    cstarObservableEmbed dH dO n (SpinLocalAlgebra.ofMatrix Y) =
      SpinLocalAlgebra.ofMatrix (observableEmbed dH dO n Y) := by
  simp [cstarObservableEmbed]

@[simp]
theorem ofMatrix_symm_cstarObservableEmbed (dH dO n : ℕ)
    (Y : SpinLocalAlgebra (Fin n → Fin dO)) :
    SpinLocalAlgebra.ofMatrix.symm (cstarObservableEmbed dH dO n Y) =
      observableEmbed dH dO n (SpinLocalAlgebra.ofMatrix.symm Y) := by
  simp [cstarObservableEmbed]

theorem cstarObservableEmbed_injective {dH dO : ℕ} (hdH : 0 < dH) (n : ℕ) :
    Function.Injective (cstarObservableEmbed dH dO n) := by
  exact ((EquivLike.injective SpinLocalAlgebra.ofMatrix).comp
    (observableEmbed_injective hdH n)).comp
    (EquivLike.injective SpinLocalAlgebra.ofMatrix.symm)

theorem cstarObservableEmbed_cstarExtendRightOne (dH dO n : ℕ)
    (Y : SpinLocalAlgebra (Fin n → Fin dO)) :
    cstarObservableEmbed dH dO (n + 1) (cstarExtendRightOne n Y) =
      cstarExtendRightOne n (cstarObservableEmbed dH dO n Y) := by
  apply EquivLike.injective SpinLocalAlgebra.ofMatrix.symm
  rw [ofMatrix_symm_cstarObservableEmbed, ofMatrix_symm_cstarExtendRightOne,
    ofMatrix_symm_cstarExtendRightOne, ofMatrix_symm_cstarObservableEmbed,
    observableEmbed_extendRightOne]

/-- Hidden local C*-algebra embedding `· ⊗ 1_O` on `SpinLocalAlgebra`. -/
def cstarHiddenEmbed (dH dO n : ℕ) :
    SpinLocalAlgebra (Fin n → Fin dH) →⋆ₐ[ℂ] SpinLocalAlgebra (Fin n → Fin dH × Fin dO) :=
  ((SpinLocalAlgebra.ofMatrix (I := Fin n → Fin dH × Fin dO)).toStarAlgHom.comp
    (hiddenEmbed dH dO n)).comp
    (SpinLocalAlgebra.ofMatrix (I := Fin n → Fin dH)).symm.toStarAlgHom

@[simp]
theorem cstarHiddenEmbed_ofMatrix (dH dO n : ℕ)
    (X : Matrix (Fin n → Fin dH) (Fin n → Fin dH) ℂ) :
    cstarHiddenEmbed dH dO n (SpinLocalAlgebra.ofMatrix X) =
      SpinLocalAlgebra.ofMatrix (hiddenEmbed dH dO n X) := by
  simp [cstarHiddenEmbed]

@[simp]
theorem ofMatrix_symm_cstarHiddenEmbed (dH dO n : ℕ)
    (X : SpinLocalAlgebra (Fin n → Fin dH)) :
    SpinLocalAlgebra.ofMatrix.symm (cstarHiddenEmbed dH dO n X) =
      hiddenEmbed dH dO n (SpinLocalAlgebra.ofMatrix.symm X) := by
  simp [cstarHiddenEmbed]

theorem cstarHiddenEmbed_injective {dH dO : ℕ} (hdO : 0 < dO) (n : ℕ) :
    Function.Injective (cstarHiddenEmbed dH dO n) := by
  exact ((EquivLike.injective SpinLocalAlgebra.ofMatrix).comp
    (hiddenEmbed_injective hdO n)).comp
    (EquivLike.injective SpinLocalAlgebra.ofMatrix.symm)

theorem cstarHiddenEmbed_cstarExtendRightOne (dH dO n : ℕ)
    (X : SpinLocalAlgebra (Fin n → Fin dH)) :
    cstarHiddenEmbed dH dO (n + 1) (cstarExtendRightOne n X) =
      cstarExtendRightOne n (cstarHiddenEmbed dH dO n X) := by
  apply EquivLike.injective SpinLocalAlgebra.ofMatrix.symm
  rw [ofMatrix_symm_cstarHiddenEmbed, ofMatrix_symm_cstarExtendRightOne,
    ofMatrix_symm_cstarExtendRightOne, ofMatrix_symm_cstarHiddenEmbed,
    hiddenEmbed_extendRightOne]

namespace CausalHQMM

variable {dH dO : ℕ}

/-- Positivity of `CausalHQMM.hiddenLocalFunctional` on positive semidefinite operators. -/
theorem hiddenLocalFunctional_pos (Ξ : CausalHQMM dH dO) (n : ℕ)
    (X : Matrix (Fin n → Fin dH) (Fin n → Fin dH) ℂ) (hX : X.PosSemidef) :
    0 ≤ Ξ.hiddenLocalFunctional n X := by
  rw [hiddenLocalFunctional_apply]
  exact Ξ.jointLocalFunctional_pos n _ (hiddenEmbed_posSemidef dH dO n hX)

/-- Projective consistency of `CausalHQMM.hiddenLocalFunctional`. -/
theorem hiddenLocalFunctional_consistent (Ξ : CausalHQMM dH dO) (n : ℕ)
    (X : Matrix (Fin n → Fin dH) (Fin n → Fin dH) ℂ) :
    Ξ.hiddenLocalFunctional (n + 1) (extendRightOne n X) = Ξ.hiddenLocalFunctional n X := by
  rw [hiddenLocalFunctional_apply, hiddenEmbed_extendRightOne, jointLocalFunctional_consistent,
    hiddenLocalFunctional_apply]

/-- Local `n`-site joint state in `WeakDual ℂ` induced by `Ξ`. -/
def jointWeakState (Ξ : CausalHQMM dH dO) (n : ℕ) :
    WeakDual ℂ (SpinLocalAlgebra (Fin n → Fin dH × Fin dO)) :=
  matrixToWeakDual (Ξ.jointLocalFunctional n)

@[simp]
theorem jointWeakState_apply (Ξ : CausalHQMM dH dO) (n : ℕ)
    (M : SpinLocalAlgebra (Fin n → Fin dH × Fin dO)) :
    Ξ.jointWeakState n M = Ξ.jointLocalFunctional n (SpinLocalAlgebra.ofMatrix.symm M) := by
  exact matrixToWeakDual_apply (Ξ.jointLocalFunctional n) M

theorem jointWeakState_mem_stateSpace (Ξ : CausalHQMM dH dO) (n : ℕ) :
    Ξ.jointWeakState n ∈
      TauCeti.stateSpace (SpinLocalAlgebra (Fin n → Fin dH × Fin dO)) := by
  exact matrixToWeakDual_mem_stateSpace (Ξ.jointLocalFunctional_pos n)
    (Ξ.jointLocalFunctional_one n)

/-- Local `n`-site observable state in `WeakDual ℂ` induced by `Ξ`. -/
def observableWeakState (Ξ : CausalHQMM dH dO) (n : ℕ) :
    WeakDual ℂ (SpinLocalAlgebra (Fin n → Fin dO)) :=
  matrixToWeakDual (Ξ.observableLocalFunctional n)

@[simp]
theorem observableWeakState_apply (Ξ : CausalHQMM dH dO) (n : ℕ)
    (Y : SpinLocalAlgebra (Fin n → Fin dO)) :
    Ξ.observableWeakState n Y =
      Ξ.observableLocalFunctional n (SpinLocalAlgebra.ofMatrix.symm Y) := by
  exact matrixToWeakDual_apply (Ξ.observableLocalFunctional n) Y

theorem observableWeakState_mem_stateSpace (Ξ : CausalHQMM dH dO) (n : ℕ) :
    Ξ.observableWeakState n ∈
      TauCeti.stateSpace (SpinLocalAlgebra (Fin n → Fin dO)) := by
  exact matrixToWeakDual_mem_stateSpace (Ξ.observableLocalFunctional_pos n)
    (Ξ.observableLocalFunctional_one n)

/-- Local `n`-site hidden state in `WeakDual ℂ` induced by `Ξ`. -/
def hiddenWeakState (Ξ : CausalHQMM dH dO) (n : ℕ) :
    WeakDual ℂ (SpinLocalAlgebra (Fin n → Fin dH)) :=
  matrixToWeakDual (Ξ.hiddenLocalFunctional n)

@[simp]
theorem hiddenWeakState_apply (Ξ : CausalHQMM dH dO) (n : ℕ)
    (X : SpinLocalAlgebra (Fin n → Fin dH)) :
    Ξ.hiddenWeakState n X = Ξ.hiddenLocalFunctional n (SpinLocalAlgebra.ofMatrix.symm X) := by
  exact matrixToWeakDual_apply (Ξ.hiddenLocalFunctional n) X

theorem hiddenWeakState_mem_stateSpace (Ξ : CausalHQMM dH dO) (n : ℕ) :
    Ξ.hiddenWeakState n ∈
      TauCeti.stateSpace (SpinLocalAlgebra (Fin n → Fin dH)) := by
  exact matrixToWeakDual_mem_stateSpace (Ξ.hiddenLocalFunctional_pos n)
    (Ξ.hiddenLocalFunctional_one n)

/-- **Definition B.1 (Eq. (27)):** unique extension of the
finite-time causal HQMM expectations `Ξ.jointWeakState n` to a state `Ψ_{H,O}` on any
C*-algebra inductive limit `(A_HO_inf, j_HO)` of `(B_H ⊗ B_O)^{⊗ ℕ}`. -/
theorem existsUnique_jointInfiniteState (Ξ : CausalHQMM dH dO)
    {A_HO_inf : Type*} [CStarAlgebra A_HO_inf] [PartialOrder A_HO_inf] [StarOrderedRing A_HO_inf]
    (j_HO : ∀ n, SpinLocalAlgebra (Fin n → Fin dH × Fin dO) →⋆ₐ[ℂ] A_HO_inf)
    (hj_inj : ∀ n, Function.Injective (j_HO n))
    (hj_compat : ∀ n, (j_HO (n + 1)).comp (cstarExtendRightOne n) = j_HO n)
    (hdense : Dense (⋃ n, Set.range (j_HO n))) :
    ∃! Ψ_HO : WeakDual ℂ A_HO_inf,
      Ψ_HO ∈ TauCeti.stateSpace A_HO_inf ∧
        ∀ n (M : SpinLocalAlgebra (Fin n → Fin dH × Fin dO)),
          Ψ_HO (j_HO n M) = Ξ.jointWeakState n M := by
  refine CStarAlgebra.existsUnique_state_of_compatible cstarExtendRightOne j_HO hj_inj hj_compat
    hdense Ξ.jointWeakState Ξ.jointWeakState_mem_stateSpace fun n M ↦ ?_
  rw [jointWeakState_apply, jointWeakState_apply, ofMatrix_symm_cstarExtendRightOne,
    jointLocalFunctional_consistent]

/-- Unique extension of the observable marginal `ψ_O` to any C*-inductive limit `(A_O_inf, j_O)` of
`B_O^{⊗ ℕ}`. -/
theorem existsUnique_observableInfiniteState (Ξ : CausalHQMM dH dO)
    {A_O_inf : Type*} [CStarAlgebra A_O_inf] [PartialOrder A_O_inf] [StarOrderedRing A_O_inf]
    (j_O : ∀ n, SpinLocalAlgebra (Fin n → Fin dO) →⋆ₐ[ℂ] A_O_inf)
    (hj_inj : ∀ n, Function.Injective (j_O n))
    (hj_compat : ∀ n, (j_O (n + 1)).comp (cstarExtendRightOne n) = j_O n)
    (hdense : Dense (⋃ n, Set.range (j_O n))) :
    ∃! ψ_O : WeakDual ℂ A_O_inf,
      ψ_O ∈ TauCeti.stateSpace A_O_inf ∧
        ∀ n (Y : SpinLocalAlgebra (Fin n → Fin dO)),
          ψ_O (j_O n Y) = Ξ.observableWeakState n Y := by
  refine CStarAlgebra.existsUnique_state_of_compatible cstarExtendRightOne j_O hj_inj hj_compat
    hdense Ξ.observableWeakState Ξ.observableWeakState_mem_stateSpace fun n Y ↦ ?_
  rw [observableWeakState_apply, observableWeakState_apply, ofMatrix_symm_cstarExtendRightOne,
    observableLocalFunctional_consistent]

/-- Unique extension of the hidden marginal `ψ_H` to any C*-inductive limit `(A_H_inf, j_H)` of
`B_H^{⊗ ℕ}`. -/
theorem existsUnique_hiddenInfiniteState (Ξ : CausalHQMM dH dO)
    {A_H_inf : Type*} [CStarAlgebra A_H_inf] [PartialOrder A_H_inf] [StarOrderedRing A_H_inf]
    (j_H : ∀ n, SpinLocalAlgebra (Fin n → Fin dH) →⋆ₐ[ℂ] A_H_inf)
    (hj_inj : ∀ n, Function.Injective (j_H n))
    (hj_compat : ∀ n, (j_H (n + 1)).comp (cstarExtendRightOne n) = j_H n)
    (hdense : Dense (⋃ n, Set.range (j_H n))) :
    ∃! ψ_H : WeakDual ℂ A_H_inf,
      ψ_H ∈ TauCeti.stateSpace A_H_inf ∧
        ∀ n (X : SpinLocalAlgebra (Fin n → Fin dH)),
          ψ_H (j_H n X) = Ξ.hiddenWeakState n X := by
  refine CStarAlgebra.existsUnique_state_of_compatible cstarExtendRightOne j_H hj_inj hj_compat
    hdense Ξ.hiddenWeakState Ξ.hiddenWeakState_mem_stateSpace fun n X ↦ ?_
  rw [hiddenWeakState_apply, hiddenWeakState_apply, ofMatrix_symm_cstarExtendRightOne,
    hiddenLocalFunctional_consistent]

end CausalHQMM

/-- Canonical C*-algebra embedding `ι_{O,∞} : B_O^{⊗ ℕ} →⋆ₐ[ℂ] (B_H ⊗ B_O)^{⊗ ℕ}` induced by
`cstarObservableEmbed dH dO`. -/
theorem existsUnique_observableInfiniteEmbed {dH dO : ℕ} (hdH : 0 < dH)
    {A_O_inf : Type*} [CStarAlgebra A_O_inf] [PartialOrder A_O_inf] [StarOrderedRing A_O_inf]
    {A_HO_inf : Type*} [CStarAlgebra A_HO_inf] [PartialOrder A_HO_inf] [StarOrderedRing A_HO_inf]
    (j_O : ∀ n, SpinLocalAlgebra (Fin n → Fin dO) →⋆ₐ[ℂ] A_O_inf)
    (hj_O_inj : ∀ n, Function.Injective (j_O n))
    (hj_O_compat : ∀ n, (j_O (n + 1)).comp (cstarExtendRightOne n) = j_O n)
    (hdense_O : Dense (⋃ n, Set.range (j_O n)))
    (j_HO : ∀ n, SpinLocalAlgebra (Fin n → Fin dH × Fin dO) →⋆ₐ[ℂ] A_HO_inf)
    (hj_HO_inj : ∀ n, Function.Injective (j_HO n))
    (hj_HO_compat : ∀ n, (j_HO (n + 1)).comp (cstarExtendRightOne n) = j_HO n) :
    ∃! ι_O : A_O_inf →⋆ₐ[ℂ] A_HO_inf,
      Function.Injective ι_O ∧
        ∀ n (Y : SpinLocalAlgebra (Fin n → Fin dO)),
          ι_O (j_O n Y) = j_HO n (cstarObservableEmbed dH dO n Y) := by
  have hcompat :
      ∀ n, ((j_HO (n + 1)).comp (cstarObservableEmbed dH dO (n + 1))).comp
          (cstarExtendRightOne n) =
        (j_HO n).comp (cstarObservableEmbed dH dO n) := by
    intro n
    ext Y : 1
    simp only [StarAlgHom.comp_apply, cstarObservableEmbed_cstarExtendRightOne]
    exact DFunLike.congr_fun (hj_HO_compat n) (cstarObservableEmbed dH dO n Y)
  obtain ⟨ι_O, hι_O, huniq⟩ :=
    CStarAlgebra.existsUnique_starAlgHom_of_compatible cstarExtendRightOne j_O hj_O_inj hj_O_compat
      hdense_O (fun n ↦ (j_HO n).comp (cstarObservableEmbed dH dO n)) hcompat
  have hinj : Function.Injective ι_O :=
    CStarAlgebra.starAlgHom_injective_of_compatible j_O hj_O_inj hdense_O
      (fun n ↦ (j_HO n).comp (cstarObservableEmbed dH dO n))
      (fun n ↦ (hj_HO_inj n).comp (cstarObservableEmbed_injective hdH n)) ι_O hι_O
  exact ⟨ι_O, ⟨hinj, hι_O⟩, fun β ⟨_, hβ⟩ ↦ huniq β hβ⟩

/-- Canonical C*-algebra embedding `ι_{H,∞} : B_H^{⊗ ℕ} →⋆ₐ[ℂ] (B_H ⊗ B_O)^{⊗ ℕ}` induced by
`cstarHiddenEmbed dH dO`. -/
theorem existsUnique_hiddenInfiniteEmbed {dH dO : ℕ} (hdO : 0 < dO)
    {A_H_inf : Type*} [CStarAlgebra A_H_inf] [PartialOrder A_H_inf] [StarOrderedRing A_H_inf]
    {A_HO_inf : Type*} [CStarAlgebra A_HO_inf] [PartialOrder A_HO_inf] [StarOrderedRing A_HO_inf]
    (j_H : ∀ n, SpinLocalAlgebra (Fin n → Fin dH) →⋆ₐ[ℂ] A_H_inf)
    (hj_H_inj : ∀ n, Function.Injective (j_H n))
    (hj_H_compat : ∀ n, (j_H (n + 1)).comp (cstarExtendRightOne n) = j_H n)
    (hdense_H : Dense (⋃ n, Set.range (j_H n)))
    (j_HO : ∀ n, SpinLocalAlgebra (Fin n → Fin dH × Fin dO) →⋆ₐ[ℂ] A_HO_inf)
    (hj_HO_inj : ∀ n, Function.Injective (j_HO n))
    (hj_HO_compat : ∀ n, (j_HO (n + 1)).comp (cstarExtendRightOne n) = j_HO n) :
    ∃! ι_H : A_H_inf →⋆ₐ[ℂ] A_HO_inf,
      Function.Injective ι_H ∧
        ∀ n (X : SpinLocalAlgebra (Fin n → Fin dH)),
          ι_H (j_H n X) = j_HO n (cstarHiddenEmbed dH dO n X) := by
  have hcompat :
      ∀ n, ((j_HO (n + 1)).comp (cstarHiddenEmbed dH dO (n + 1))).comp
          (cstarExtendRightOne n) =
        (j_HO n).comp (cstarHiddenEmbed dH dO n) := by
    intro n
    ext X : 1
    simp only [StarAlgHom.comp_apply, cstarHiddenEmbed_cstarExtendRightOne]
    exact DFunLike.congr_fun (hj_HO_compat n) (cstarHiddenEmbed dH dO n X)
  obtain ⟨ι_H, hι_H, huniq⟩ :=
    CStarAlgebra.existsUnique_starAlgHom_of_compatible cstarExtendRightOne j_H hj_H_inj hj_H_compat
      hdense_H (fun n ↦ (j_HO n).comp (cstarHiddenEmbed dH dO n)) hcompat
  have hinj : Function.Injective ι_H :=
    CStarAlgebra.starAlgHom_injective_of_compatible j_H hj_H_inj hdense_H
      (fun n ↦ (j_HO n).comp (cstarHiddenEmbed dH dO n))
      (fun n ↦ (hj_HO_inj n).comp (cstarHiddenEmbed_injective hdO n)) ι_H hι_H
  exact ⟨ι_H, ⟨hinj, hι_H⟩, fun β ⟨_, hβ⟩ ↦ huniq β hβ⟩

/-- Restriction `ψ_{H,O}|_{B_O^{⊗ ℕ}} = TauCeti.pullbackFunctional A_O_inf ι_O Ψ_HO` evaluates on
every local observable `j_O n Y` as `Ξ.observableWeakState n Y` (Definition B.1). -/
theorem CausalHQMM.pullback_jointInfiniteState_observable {dH dO : ℕ} (Ξ : CausalHQMM dH dO)
    {A_O_inf A_HO_inf : Type*}
    [CStarAlgebra A_O_inf] [PartialOrder A_O_inf] [StarOrderedRing A_O_inf]
    [CStarAlgebra A_HO_inf] [PartialOrder A_HO_inf] [StarOrderedRing A_HO_inf]
    (j_O : ∀ n, SpinLocalAlgebra (Fin n → Fin dO) →⋆ₐ[ℂ] A_O_inf)
    (j_HO : ∀ n, SpinLocalAlgebra (Fin n → Fin dH × Fin dO) →⋆ₐ[ℂ] A_HO_inf)
    {ι_O : A_O_inf →⋆ₐ[ℂ] A_HO_inf}
    (hι_O : ∀ n Y, ι_O (j_O n Y) = j_HO n (cstarObservableEmbed dH dO n Y))
    {Ψ_HO : WeakDual ℂ A_HO_inf}
    (hΨ_HO : ∀ n M, Ψ_HO (j_HO n M) = Ξ.jointWeakState n M)
    (n : ℕ) (Y : SpinLocalAlgebra (Fin n → Fin dO)) :
    TauCeti.pullbackFunctional A_O_inf ι_O Ψ_HO (j_O n Y) =
      Ξ.observableWeakState n Y := by
  rw [TauCeti.pullbackFunctional_apply, hι_O n Y, hΨ_HO n, CausalHQMM.jointWeakState_apply,
    CausalHQMM.observableWeakState_apply, ofMatrix_symm_cstarObservableEmbed,
    observableLocalFunctional_apply]

/-! ### 2. AKLT Emission & Hidden Expectations and Theorem 3.1 -/

/-- AKLT emission transition expectation `\mathcal{E}_{O,H} : B_H ⊗ B_O → B_H` defined on
`X ⊗ Y` by `∑_{k, l} ⟨k|Y|l⟩ A_k X A_lᴴ` (Eq. (14)). -/
def akltEmissionExpectation :
    Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  krausEmissionMap akltA

/-- Definitional expansion of `akltEmissionExpectation`. -/
theorem akltEmissionExpectation_def :
    akltEmissionExpectation = krausEmissionMap akltA := by rfl

/-- Evaluation of `akltEmissionExpectation` on `X ⊗ₖ Y` (Eq. (14)). -/
@[simp]
theorem akltEmissionExpectation_kron (X : Matrix (Fin 2) (Fin 2) ℂ)
    (Y : Matrix (Fin 3) (Fin 3) ℂ) :
    akltEmissionExpectation (X ⊗ₖ Y) =
      ∑ k : Fin 3, ∑ l : Fin 3, Y k l • (akltA k * X * (akltA l)ᴴ) := by
  exact krausEmissionMap_kron akltA X Y

/-- `akltEmissionExpectation` is a completely positive unital transition expectation
(`AKLT_as_observation_of_HQMM.tex:480-488`). -/
theorem isTransitionExpectation_akltEmissionExpectation :
    IsTransitionExpectation akltEmissionExpectation := by
  exact isTransitionExpectation_krausEmissionMap sum_akltA_mul_conjTranspose

/-- **Theorem 3.1 (Eq. (15)):** for any
causal HQMM `Ξ : CausalHQMM 2 3` on `(B(H_{1/2}) ⊗ B(H_1))^{⊗ ℕ}` whose emission expectations are
given by `akltEmissionExpectation`, the infinite-volume joint state `Ψ_{H,O}` evaluates on every
factorized `n`-site tensor `⨂_{m=0}^{n-1} (a_m ⊗ b_m)` via the nested AKLT Kraus formula. -/
theorem causal_state_kraus_infinite_aklt (Ξ : CausalHQMM 2 3)
    {A_HO_inf : Type*} [CStarAlgebra A_HO_inf]
    (j_HO : ∀ n, SpinLocalAlgebra (Fin n → Fin 2 × Fin 3) →⋆ₐ[ℂ] A_HO_inf)
    {Ψ_HO : WeakDual ℂ A_HO_inf}
    (hΨ_HO : ∀ n M, Ψ_HO (j_HO n M) = Ξ.jointWeakState n M)
    (n : ℕ)
    (hE : ∀ m : Fin n, Ξ.emissionTransition m = akltEmissionExpectation)
    (a : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (b : Fin n → Matrix (Fin 3) (Fin 3) ℂ) :
    Ψ_HO (j_HO n (SpinLocalAlgebra.ofMatrix (Matrix.piKronecker fun m ↦ a m ⊗ₖ b m))) =
      ∑ k : Fin n → Fin 3, ∑ l : Fin n → Fin 3,
        (∏ m : Fin n, b m (k m) (l m)) *
          Ξ.initFunctional
            (Fin.foldr n
              (fun m X ↦
                akltA (k m) * Ξ.hiddenTransition m (a m ⊗ₖ X) * (akltA (l m))ᴴ)
              1) := by
  rw [hΨ_HO, CausalHQMM.jointWeakState_apply, SpinLocalAlgebra.ofMatrix.symm_apply_apply]
  exact causal_state_kraus Ξ akltA hE a b

private def akltHiddenKraus (i : Fin 2) : Matrix (Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun a p ↦ if p.1 = i ∧ p.2 = a then ((Real.sqrt 2 : ℂ))⁻¹ else 0

/-- Maximally-mixing hidden transition expectation `\mathcal{E}_H : B_H ⊗ B_H → B_H` realizing
`\mathcal{E}_H(X ⊗ Z) = (1/2) Tr(X) Z` (Eq. (16)). -/
def akltHiddenExpectation :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.krausChannel akltHiddenKraus

/-- Explicit partial-trace formula for `akltHiddenExpectation`. -/
theorem akltHiddenExpectation_apply (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (a b : Fin 2) :
    akltHiddenExpectation M a b = (1 / 2 : ℂ) * ∑ i : Fin 2, M (i, a) (i, b) := by
  have hsq : (((Real.sqrt 2 : ℂ))⁻¹) * star (((Real.sqrt 2 : ℂ))⁻¹) = (1 / 2 : ℂ) := by
    have hstar : star (((Real.sqrt 2 : ℂ))⁻¹) = ((Real.sqrt 2 : ℂ))⁻¹ := by simp
    rw [hstar]
    have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)
    have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast Real.sqrt_ne_zero'.mpr (by positivity : (0 : ℝ) < 2)
    field_simp [hne]
    exact h2.symm
  change (Matrix.krausChannel akltHiddenKraus M) a b = _
  rw [Matrix.krausChannel_apply, Matrix.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hleft (q : Fin 2 × Fin 2) :
      (akltHiddenKraus i * M) a q = ((Real.sqrt 2 : ℂ))⁻¹ * M (i, a) q := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single a]
      · simp [akltHiddenKraus]
      · intro u _ hua; simp [akltHiddenKraus, hua]
      · simp
    · intro u _ hui
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      simp [akltHiddenKraus, hui]
    · simp
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single b]
    · rw [hleft]
      simp only [Matrix.conjTranspose_apply, akltHiddenKraus, Matrix.of_apply, and_self,
        ↓reduceIte]
      calc (((Real.sqrt 2 : ℂ))⁻¹ * M (i, a) (i, b)) * star (((Real.sqrt 2 : ℂ))⁻¹)
          = ((((Real.sqrt 2 : ℂ))⁻¹) * star (((Real.sqrt 2 : ℂ))⁻¹)) * M (i, a) (i, b) := by ring
        _ = (1 / 2 : ℂ) * M (i, a) (i, b) := by rw [hsq]
    · intro v _ hvb; simp [akltHiddenKraus, hvb]
    · simp
  · intro u _ hui
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    simp [akltHiddenKraus, hui]
  · simp

/-- Evaluation of `akltHiddenExpectation` on `X ⊗ₖ Z`:
`\mathcal{E}_H(X ⊗ Z) = ((1/2) * Tr(X)) • Z` (Eq. (16)). -/
@[simp]
theorem akltHiddenExpectation_kron (X Z : Matrix (Fin 2) (Fin 2) ℂ) :
    akltHiddenExpectation (X ⊗ₖ Z) = ((1 / 2 : ℂ) * X.trace) • Z := by
  ext a b
  rw [akltHiddenExpectation_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace]
  simp only [Matrix.kroneckerMap_apply, Matrix.diag_apply, ← Finset.sum_mul, mul_assoc]

/-- Complete positivity and unitality of `akltHiddenExpectation`. -/
theorem isTransitionExpectation_akltHiddenExpectation :
    IsTransitionExpectation akltHiddenExpectation := by
  rw [isTransitionExpectation_iff]
  refine ⟨fun k P hP ↦ ?_, ?_⟩
  · have hsum :
        Matrix.idTensorMap (Fin k) akltHiddenExpectation P =
          ∑ i : Fin 2,
            ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ akltHiddenKraus i) * P *
              ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ akltHiddenKraus i)ᴴ := by
      have hunit (i : Fin 2) :
          Matrix.idTensorMap (Fin k) (Matrix.unitaryChannel (akltHiddenKraus i)) P =
            ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ akltHiddenKraus i) * P *
              ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ akltHiddenKraus i)ᴴ := by
        have hleft (a : Fin k) (u : Fin 2) (d : Fin k) (q : Fin 2 × Fin 2) :
            (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ akltHiddenKraus i) * P) (a, u) (d, q) =
              ∑ p : Fin 2 × Fin 2, akltHiddenKraus i u p * P (a, p) (d, q) := by
          simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
            Matrix.one_apply]
          rw [Finset.sum_eq_single a]
          · simp
          · intro c _ hca; simp [hca.symm]
          · simp
        ext ⟨a, u⟩ ⟨b, v⟩
        simp only [Matrix.idTensorMap_apply, Matrix.unitaryChannel_apply, Matrix.mul_apply,
          Fintype.sum_prod_type, hleft, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
          Matrix.one_apply, Matrix.submatrix_apply]
        rw [Finset.sum_eq_single b]
        · simp
        · intro d _ hdb; simp [hdb.symm]
        · simp
      ext ⟨a, u⟩ ⟨b, v⟩
      rw [Matrix.sum_apply]
      simp_rw [← hunit]
      simp [akltHiddenExpectation, Matrix.idTensorMap_apply, Matrix.krausChannel_apply,
        Matrix.sum_apply]
    rw [hsum]
    exact Matrix.nonneg_iff_posSemidef.mp
      (Finset.sum_nonneg fun i _ ↦
        Matrix.nonneg_iff_posSemidef.mpr
          (hP.mul_mul_conjTranspose_same ((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ akltHiddenKraus i)))
  · rw [← Matrix.one_kronecker_one, akltHiddenExpectation_kron, Matrix.trace_one]
    simp

/-- Normalized trace initial hidden state `φ_{H,1}(X) = (1/2) Tr(X)` on `Matrix (Fin 2) (Fin 2) ℂ`
(`AKLT_as_observation_of_HQMM.tex:697`). -/
def akltInitState : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ :=
  densityFunctional (((Fintype.card (Fin 2) : ℝ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℂ))

/-- Explicit evaluation `akltInitState X = (1 / 2) * X.trace`. -/
@[simp]
theorem akltInitState_apply (X : Matrix (Fin 2) (Fin 2) ℂ) :
    akltInitState X = (1 / 2 : ℂ) * X.trace := by
  rw [akltInitState, densityFunctional_apply, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul]
  simp [Complex.real_smul]

private lemma akltInitState_pos (X : Matrix (Fin 2) (Fin 2) ℂ) (hX : X.PosSemidef) :
    0 ≤ akltInitState X := by
  rw [akltInitState]
  exact densityFunctional_pos Matrix.isDensityMatrix_inv_card_smul_one X hX

theorem akltInitState_one : akltInitState 1 = 1 := by
  rw [akltInitState]
  exact densityFunctional_one Matrix.isDensityMatrix_inv_card_smul_one

/-- Stationary AKLT causal HQMM on `B(H_{1/2}) ⊗ B(H_1)` (Theorem 3.2,
`AKLT_as_observation_of_HQMM.tex:695-705`). -/
def akltCausalHQMM : CausalHQMM 2 3 :=
  CausalHQMM.stationary
    akltInitState
    akltInitState_pos
    akltInitState_one
    akltHiddenExpectation
    isTransitionExpectation_akltHiddenExpectation
    akltEmissionExpectation
    isTransitionExpectation_akltEmissionExpectation

@[simp]
theorem akltCausalHQMM_initFunctional : akltCausalHQMM.initFunctional = akltInitState := by
  rw [akltCausalHQMM, CausalHQMM.stationary_initFunctional]

@[simp]
theorem akltCausalHQMM_hiddenTransition (t : ℕ) :
    akltCausalHQMM.hiddenTransition t = akltHiddenExpectation := by
  rw [akltCausalHQMM, CausalHQMM.stationary_hiddenTransition]

@[simp]
theorem akltCausalHQMM_emissionTransition (t : ℕ) :
    akltCausalHQMM.emissionTransition t = akltEmissionExpectation := by
  rw [akltCausalHQMM, CausalHQMM.stationary_emissionTransition]

/-- Explicit Kraus formula for the single-step Heisenberg block map `\mathcal{G}_{X_t, Y_t}(Z)` of
`akltCausalHQMM` (Eq. (17)). -/
theorem akltCausalHQMM_causalBlockMap_apply (t : ℕ)
    (X_t Z : Matrix (Fin 2) (Fin 2) ℂ) (Y_t : Matrix (Fin 3) (Fin 3) ℂ) :
    akltCausalHQMM.causalBlockMap t X_t Y_t Z =
      ((1 / 2 : ℂ) * X_t.trace) •
        ∑ k : Fin 3, ∑ l : Fin 3, Y_t k l • (akltA k * Z * (akltA l)ᴴ) := by
  rw [CausalHQMM.causalBlockMap_apply, akltCausalHQMM_hiddenTransition,
    akltCausalHQMM_emissionTransition, akltHiddenExpectation_kron, Matrix.smul_kronecker,
    map_smul, akltEmissionExpectation_kron]

/-! ### 3. Theorem 3.2: AKLT State as Causal HQMM
Observation Process -/

private lemma aklt_nested_foldr_eq :
    ∀ (n : ℕ) (a : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (k l : Fin n → Fin 3),
      Fin.foldr n
        (fun m X ↦ akltA (k m) * akltHiddenExpectation (a m ⊗ₖ X) * (akltA (l m))ᴴ) 1 =
      (((1 / 2 : ℂ) ^ n * ∏ m : Fin n, (a m).trace)) • (akltProd n k * (akltProd n l)ᴴ)
  | 0, _, _, _ => by simp
  | n + 1, a, k, l => by
      rw [Fin.foldr_succ,
        aklt_nested_foldr_eq n (fun i ↦ a i.succ) (fun i ↦ k i.succ) (fun i ↦ l i.succ),
        akltHiddenExpectation_kron]
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Fin.prod_univ_succ, akltProd_succ,
        Matrix.conjTranspose_mul]
      congr 1
      · rw [pow_succ]
        ring
      · simp only [Matrix.mul_assoc]
        rfl

/-- Evaluation of the nested hidden expectation in the proof of Theorem 3.2
(Eq. (21), `AKLT_as_observation_of_HQMM.tex:736-777`). -/
theorem akltInitState_nested_foldr_eq (n : ℕ)
    (a : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (k l : Fin n → Fin 3) :
    akltInitState
      (Fin.foldr n
        (fun m X ↦ akltA (k m) * akltHiddenExpectation (a m ⊗ₖ X) * (akltA (l m))ᴴ) 1) =
      ((1 : ℂ) / 2 ^ (n + 1)) * (∏ m : Fin n, (a m).trace) *
        (akltProd n k * (akltProd n l)ᴴ).trace := by
  rw [aklt_nested_foldr_eq, map_smul, akltInitState_apply, smul_eq_mul, _root_.one_div_pow,
    pow_succ]
  ring

/-- Closed Kraus expansion of the `n`-site joint expectation of `akltCausalHQMM`
(Eq. (22), `AKLT_as_observation_of_HQMM.tex:780-790`). -/
theorem akltCausalHQMM_jointLocalFunctional_kron (n : ℕ)
    (a : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (b : Fin n → Matrix (Fin 3) (Fin 3) ℂ) :
    akltCausalHQMM.jointLocalFunctional n (Matrix.piKronecker fun m ↦ a m ⊗ₖ b m) =
      ((1 : ℂ) / 2 ^ (n + 1)) *
        ∑ k : Fin n → Fin 3, ∑ l : Fin n → Fin 3,
          (∏ m : Fin n, (a m).trace * b m (k m) (l m)) *
            (akltProd n k * (akltProd n l)ᴴ).trace := by
  have hE : ∀ m : Fin n, akltCausalHQMM.emissionTransition m = krausEmissionMap akltA :=
    fun m ↦ (akltCausalHQMM_emissionTransition m).trans akltEmissionExpectation_def
  rw [causal_state_kraus akltCausalHQMM akltA hE a b, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [akltCausalHQMM_initFunctional, akltCausalHQMM_hiddenTransition]
  rw [akltInitState_nested_foldr_eq, Finset.prod_mul_distrib]
  ring

/-- Factorized `n`-site observation process formula of `akltCausalHQMM`
(Eq. (23), `AKLT_as_observation_of_HQMM.tex:809-815`). -/
theorem akltCausalHQMM_observableLocalFunctional_kron (n : ℕ)
    (b : Fin n → Matrix (Fin 3) (Fin 3) ℂ) :
    akltCausalHQMM.observableLocalFunctional n (Matrix.piKronecker b) =
      (1 / 2 : ℂ) *
        ∑ k : Fin n → Fin 3, ∑ l : Fin n → Fin 3,
          (∏ m : Fin n, b m (k m) (l m)) * (akltProd n k * (akltProd n l)ᴴ).trace := by
  rw [CausalHQMM.observableLocalFunctional_apply, observableEmbed_piKronecker,
    akltCausalHQMM_jointLocalFunctional_kron]
  have hprod (k l : Fin n → Fin 3) :
      (∏ m : Fin n, (1 : Matrix (Fin 2) (Fin 2) ℂ).trace * b m (k m) (l m)) =
        (2 : ℂ) ^ n * ∏ m : Fin n, b m (k m) (l m) := by
    rw [Finset.prod_mul_distrib]
    simp
  simp_rw [hprod, mul_assoc, ← Finset.mul_sum]
  rw [← mul_assoc]
  have hpow : ((1 : ℂ) / 2 ^ (n + 1)) * (2 : ℂ) ^ n = 1 / 2 := by
    have h2 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    rw [pow_succ]
    field_simp [h2]
  rw [hpow]

/-- Factorized `n`-site observation process formula with transposed matrix elements `⟨l_m|b_m|k_m⟩`
(Eq. (19), `AKLT_as_observation_of_HQMM.tex:684-691`), holding
identically by reality of `akltA`. -/
theorem akltCausalHQMM_observableLocalFunctional_kron_transposed (n : ℕ)
    (b : Fin n → Matrix (Fin 3) (Fin 3) ℂ) :
    akltCausalHQMM.observableLocalFunctional n (Matrix.piKronecker b) =
      (1 / 2 : ℂ) *
        ∑ k : Fin n → Fin 3, ∑ l : Fin n → Fin 3,
          (∏ m : Fin n, b m (l m) (k m)) * (akltProd n k * (akltProd n l)ᴴ).trace := by
  rw [akltCausalHQMM_observableLocalFunctional_kron, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [trace_akltProd_mul_conjTranspose_comm]

/-- **Theorem 3.2, local equality:** for every site
count `n : ℕ` and every (possibly entangled) local observable `Y` on `n` sites, the observation
process of `akltCausalHQMM` coincides with `akltLocalState`:
`akltCausalHQMM.observableLocalFunctional n = akltLocalState n`. -/
theorem akltCausalHQMM_observableLocalFunctional_eq_akltLocalState (n : ℕ) :
    akltCausalHQMM.observableLocalFunctional n = akltLocalState n := by
  ext1 Y
  rw [Matrix.matrix_eq_sum_single Y, map_sum, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have hs : Matrix.single σ τ (Y σ τ) = Y σ τ • Matrix.single σ τ (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  have hsingle :
      Matrix.single σ τ (1 : ℂ) =
        Matrix.piKronecker (fun m : Fin n ↦ Matrix.single (σ m) (τ m) (1 : ℂ)) := by
    ext u v
    rw [Matrix.piKronecker_apply]
    by_cases huv : σ = u ∧ τ = v
    · rcases huv with ⟨rfl, rfl⟩
      rw [Matrix.single_apply_same, Finset.prod_eq_one]
      intro m _; simp
    · rw [Matrix.single_apply, ite_eq_right_iff.mpr fun h ↦ (huv h).elim]
      symm
      have hex : ∃ m : Fin n, ¬(σ m = u m ∧ τ m = v m) := by
        by_contra hall
        push Not at hall
        exact huv ⟨funext fun m ↦ (hall m).1, funext fun m ↦ (hall m).2⟩
      obtain ⟨m, hm⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ m) ?_
      rw [Matrix.single_apply, ite_eq_right_iff.mpr fun h ↦ (hm h).elim]
  rw [hs, map_smul, map_smul, hsingle, akltCausalHQMM_observableLocalFunctional_kron,
    akltLocalState_apply]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.piKronecker_apply]

/-- Pointwise form of `akltCausalHQMM_observableLocalFunctional_eq_akltLocalState`. -/
theorem akltCausalHQMM_observableLocalFunctional_apply_eq (n : ℕ)
    (Y : Matrix (Fin n → Fin 3) (Fin n → Fin 3) ℂ) :
    akltCausalHQMM.observableLocalFunctional n Y = akltLocalState n Y := by
  exact LinearMap.congr_fun (akltCausalHQMM_observableLocalFunctional_eq_akltLocalState n) Y

/-- **Theorem 3.2, quasi-local C*-algebra equality:**
on any C*-algebra inductive limit `(A_O_inf, j_O)` of `B(H_1)^{⊗ ℕ}` and `(A_HO_inf, j_HO)` of
`(B(H_{1/2}) ⊗ B(H_1))^{⊗ ℕ}`, the observation process `ψ_O = Ψ_{H,O}|_{B(H_1)^{⊗ ℕ}}` of
`akltCausalHQMM` equals the infinite-volume AKLT state `ω_AKLT` across the entire quasi-local
C*-algebra `A_O_inf`. -/
theorem akltInfiniteState_eq_causalHQMM_observationProcess
    {A_O_inf A_HO_inf : Type*}
    [CStarAlgebra A_O_inf] [PartialOrder A_O_inf] [StarOrderedRing A_O_inf]
    [CStarAlgebra A_HO_inf] [PartialOrder A_HO_inf] [StarOrderedRing A_HO_inf]
    (j_O : ∀ n, SpinLocalAlgebra (Fin n → Fin 3) →⋆ₐ[ℂ] A_O_inf)
    (hdense_O : Dense (⋃ n, Set.range (j_O n)))
    (j_HO : ∀ n, SpinLocalAlgebra (Fin n → Fin 2 × Fin 3) →⋆ₐ[ℂ] A_HO_inf)
    {ι_O : A_O_inf →⋆ₐ[ℂ] A_HO_inf}
    (hι_O : ∀ n Y, ι_O (j_O n Y) = j_HO n (cstarObservableEmbed 2 3 n Y))
    {Ψ_HO : WeakDual ℂ A_HO_inf}
    (hΨ_HO : ∀ n M, Ψ_HO (j_HO n M) = akltCausalHQMM.jointWeakState n M)
    {ω_AKLT : WeakDual ℂ A_O_inf}
    (hω : ∀ n Y, ω_AKLT (j_O n Y) = akltLocalWeakState n Y) :
    TauCeti.pullbackFunctional A_O_inf ι_O Ψ_HO = ω_AKLT := by
  refine CStarAlgebra.state_eq_of_inductiveLimit_eq j_O hdense_O fun n Y ↦ ?_
  rw [akltCausalHQMM.pullback_jointInfiniteState_observable j_O j_HO hι_O hΨ_HO n Y,
    CausalHQMM.observableWeakState_apply, akltCausalHQMM_observableLocalFunctional_apply_eq,
    hω n Y, akltLocalWeakState_apply]

/-- **Unconditional existence of the infinite-volume C*-algebra realization** of Theorems
2.3, 3.1, and 3.2: constructs concrete unital C*-algebra inductive limits
`A_O_inf` of `B(H_1)^{⊗ ℕ}` and `A_HO_inf` of `(B(H_{1/2}) ⊗ B(H_1))^{⊗ ℕ}`, the injective
embedding `ι_O : A_O_inf →⋆ₐ[ℂ] A_HO_inf`, the shift endomorphism `τ_O : A_O_inf →⋆ₐ[ℂ] A_O_inf`,
the translation-invariant infinite-volume AKLT state `ω_AKLT ∈ TauCeti.stateSpace A_O_inf`, and
the causal HQMM state `Ψ_HO ∈ TauCeti.stateSpace A_HO_inf` whose observable marginal
`TauCeti.pullbackFunctional A_O_inf ι_O Ψ_HO` equals `ω_AKLT`. -/
theorem exists_aklt_causalHQMM_infinite_realization :
    ∃ (A_O_inf A_HO_inf : Type)
      (_ : CStarAlgebra A_O_inf) (_ : PartialOrder A_O_inf) (_ : StarOrderedRing A_O_inf)
      (_ : CStarAlgebra A_HO_inf) (_ : PartialOrder A_HO_inf) (_ : StarOrderedRing A_HO_inf)
      (j_O : ∀ n, SpinLocalAlgebra (Fin n → Fin 3) →⋆ₐ[ℂ] A_O_inf)
      (j_HO : ∀ n, SpinLocalAlgebra (Fin n → Fin 2 × Fin 3) →⋆ₐ[ℂ] A_HO_inf)
      (ι_O : A_O_inf →⋆ₐ[ℂ] A_HO_inf)
      (τ_O : A_O_inf →⋆ₐ[ℂ] A_O_inf)
      (ω_AKLT : WeakDual ℂ A_O_inf)
      (Ψ_HO : WeakDual ℂ A_HO_inf),
      (∀ n, Function.Injective (j_O n)) ∧
      (∀ n, (j_O (n + 1)).comp (cstarExtendRightOne n) = j_O n) ∧
      Dense (⋃ n, Set.range (j_O n)) ∧
      (∀ n, Function.Injective (j_HO n)) ∧
      (∀ n, (j_HO (n + 1)).comp (cstarExtendRightOne n) = j_HO n) ∧
      Dense (⋃ n, Set.range (j_HO n)) ∧
      Function.Injective ι_O ∧
      (∀ n Y, ι_O (j_O n Y) = j_HO n (cstarObservableEmbed 2 3 n Y)) ∧
      (∀ n Y, τ_O (j_O n Y) = j_O (n + 1) (cstarExtendLeftOne n Y)) ∧
      ω_AKLT ∈ TauCeti.stateSpace A_O_inf ∧
      (∀ n Y, ω_AKLT (j_O n Y) = akltLocalWeakState n Y) ∧
      TauCeti.pullbackFunctional A_O_inf τ_O ω_AKLT = ω_AKLT ∧
      Ψ_HO ∈ TauCeti.stateSpace A_HO_inf ∧
      (∀ n M, Ψ_HO (j_HO n M) = akltCausalHQMM.jointWeakState n M) ∧
      TauCeti.pullbackFunctional A_O_inf ι_O Ψ_HO = ω_AKLT := by
  obtain ⟨A_O_inf, instCO, j_O, hj_O_inj, hj_O_compat, hdense_O⟩ :=
    CStarAlgebra.exists_cstarInductiveLimit
      (A := fun n ↦ SpinLocalAlgebra (Fin n → Fin 3))
      cstarExtendRightOne cstarExtendRightOne_injective
  obtain ⟨A_HO_inf, instCHO, j_HO, hj_HO_inj, hj_HO_compat, hdense_HO⟩ :=
    CStarAlgebra.exists_cstarInductiveLimit
      (A := fun n ↦ SpinLocalAlgebra (Fin n → Fin 2 × Fin 3))
      cstarExtendRightOne cstarExtendRightOne_injective
  let instPO : PartialOrder A_O_inf := CStarAlgebra.spectralOrder A_O_inf
  let instSO : StarOrderedRing A_O_inf := CStarAlgebra.spectralOrderedRing A_O_inf
  let instPHO : PartialOrder A_HO_inf := CStarAlgebra.spectralOrder A_HO_inf
  let instSHO : StarOrderedRing A_HO_inf := CStarAlgebra.spectralOrderedRing A_HO_inf
  obtain ⟨ι_O, ⟨hι_O_inj, hι_O⟩, _⟩ :=
    existsUnique_observableInfiniteEmbed (by decide : 0 < 2) j_O hj_O_inj hj_O_compat hdense_O
      j_HO hj_HO_inj hj_HO_compat
  obtain ⟨τ_O, hτ_O, _⟩ := existsUnique_spinShiftEndo j_O hj_O_inj hj_O_compat hdense_O
  obtain ⟨ω_AKLT, ⟨hω_mem, hω_eq⟩, _⟩ :=
    existsUnique_akltInfiniteState j_O hj_O_inj hj_O_compat hdense_O
  obtain ⟨Ψ_HO, ⟨hΨ_mem, hΨ_eq⟩, _⟩ :=
    akltCausalHQMM.existsUnique_jointInfiniteState j_HO hj_HO_inj hj_HO_compat hdense_HO
  have hshift := akltInfiniteState_shift_invariant j_O hdense_O hω_eq hτ_O
  have hobs :=
    akltInfiniteState_eq_causalHQMM_observationProcess j_O hdense_O j_HO hι_O hΨ_eq hω_eq
  exact ⟨A_O_inf, A_HO_inf, instCO, instPO, instSO, instCHO, instPHO, instSHO, j_O, j_HO,
    ι_O, τ_O, ω_AKLT, Ψ_HO, hj_O_inj, hj_O_compat, hdense_O, hj_HO_inj, hj_HO_compat, hdense_HO,
    hι_O_inj, hι_O, hτ_O, hω_mem, hω_eq, hshift, hΨ_mem, hΨ_eq, hobs⟩

end Papers.arxiv_2605_24431
