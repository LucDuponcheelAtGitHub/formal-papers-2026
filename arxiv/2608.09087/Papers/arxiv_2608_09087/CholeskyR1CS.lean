module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sriram Nagaraj, "Joint Lyapunov
   Certificates for K-Agent Generative AI Governance: Stochastic Stability, Emergent Ensemble
   Risk, and Zero-Knowledge Governance Attestation", arXiv:2608.09087v1,
   https://arxiv.org/abs/2608.09087. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.MinimalCholesky
public import PaperLib.Computability.Complexity.RankOneCS
public import Papers.arxiv_2608_09087.Defs
public import Papers.arxiv_2608_09087.Poseidon
import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
# Cholesky Spectral Certificate and Width-`t ≥ 3` Poseidon Sponge R1CS

This module formalizes the real Cholesky characterization of the static spectral governance
certificate and the explicit rank-1 constraint system (`R1CS`) for Section 6 of
`arXiv:2608.09087v1` under standard Lean axioms:

- **Real Cholesky equivalence**: characterization of `S.PosDef` via existence of a
  lower-triangular Cholesky factor `L` with positive diagonal (and equivalently nonzero diagonal)
  satisfying `L * Lᵀ = S`, specializing to
  `γ < gammaCert α_self A ↔ ∃ L, L.IsPosDiagLowerTriangular ∧ L * Lᵀ = α_self • 1 + γ • symPart A`.
- **Field symmetric part**: construction of `fieldSymPart`, paired with the genuine width-`t ≥ 3`
  MDS-matrix HADES Poseidon sponge hash `poseidonSpongeHash` (defined in `Poseidon.lean`) absorbing
  `(A, γ, key)` over any commutative ring or field `F`.
- **Explicit R1CS circuit**: construction of `choleskyCertR1CS K params` with
  `choleskyCertNumWit K t Rf Rp` private witnesses and
  `choleskyCertConstraints K t Rf Rp` constraints (`O(K ^ 3 + R * K ^ 2)`), canonical witness
  assembly `choleskyCertWitness` with `@[simp]` extractors, exact satisfiability and language
  characterizations over any field with `2 ≠ 0`, and real positive-definiteness / spectral
  certification soundness.
-/

public section

namespace Papers.arxiv_2608_09087

open scoped BigOperators Matrix
open Computability

/-! ### Section 1: Real Cholesky Equivalence and Spectral Certificate -/

/-- A real `K × K` matrix `S` is positive definite if and only if it admits a lower-triangular
Cholesky factorization `S = L * Lᵀ` with strictly positive diagonal entries. -/
theorem posDef_iff_exists_posDiagLowerTriangular_mul_transpose {K : ℕ}
    (S : Matrix (Fin K) (Fin K) ℝ) :
    S.PosDef ↔ ∃ L : Matrix (Fin K) (Fin K) ℝ, L.IsPosDiagLowerTriangular ∧ L * Lᵀ = S := by
  constructor
  · intro hS
    exact ⟨hS.posSemidef.minimalCholesky,
      Matrix.PosSemidef.minimalCholesky_isPosDiag_of_posDef hS,
      hS.posSemidef.minimalCholesky_mul_transpose⟩
  · rintro ⟨L, hL, hLL⟩
    have hrec := (TauCeti.choleskyReconstruction hL.toTauCeti).2
    rwa [TauCeti.choleskyReconstruction_coe, Matrix.IsPosDiagLowerTriangular.coe_toTauCeti,
      hLL] at hrec

/-- A real `K × K` matrix `S` is positive definite if and only if it admits a lower-triangular
factorization `S = L * Lᵀ` with nonzero diagonal entries (sign normalization of columns restores
strictly positive diagonals). -/
theorem posDef_iff_exists_nonzeroDiagLowerTriangular_mul_transpose {K : ℕ}
    (S : Matrix (Fin K) (Fin K) ℝ) :
    S.PosDef ↔ ∃ L : Matrix (Fin K) (Fin K) ℝ,
      L.IsLowerTriangular ∧ (∀ i, L i i ≠ 0) ∧ L * Lᵀ = S := by
  rw [posDef_iff_exists_posDiagLowerTriangular_mul_transpose]
  constructor
  · rintro ⟨L, hL, hLL⟩
    exact ⟨L, hL.isLowerTriangular, hL.diag_ne_zero, hLL⟩
  · rintro ⟨L, htri, hdiag, hLL⟩
    let L' : Matrix (Fin K) (Fin K) ℝ :=
      Matrix.of fun i j ↦ if 0 < L j j then L i j else -L i j
    refine ⟨L', Matrix.isPosDiagLowerTriangular_iff.mpr ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩, ?_⟩
    · simp only [L', Matrix.of_apply, htri hij, neg_zero, ite_self]
    · simp only [L', Matrix.of_apply]
      split_ifs with hpos
      · exact hpos
      · have hlt : L i i < 0 := lt_of_le_of_ne (not_lt.mp hpos) (hdiag i)
        linarith
    · rw [← hLL]
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, L', Matrix.of_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> ring

/-- Static spectral certificate characterization: for `2 ≤ K`, `0 < α_self`, `0 ≤ γ`, and an
admissible interaction matrix `A`, `γ < gammaCert α_self A` holds if and only if
`α_self • 1 + γ • symPart A` admits a real positive-diagonal Cholesky factor. -/
theorem lt_gammaCert_iff_cholesky {K : ℕ} (hK : 2 ≤ K) {α_self γ : ℝ} (hα : 0 < α_self)
    (hγ : 0 ≤ γ) {A : Matrix (Fin K) (Fin K) ℝ} (hA : IsAdmissibleAdjacency A) :
    γ < gammaCert α_self A ↔ ∃ L : Matrix (Fin K) (Fin K) ℝ,
      L.IsPosDiagLowerTriangular ∧
        L * Lᵀ = α_self • (1 : Matrix (Fin K) (Fin K) ℝ) + γ • symPart A := by
  rw [lt_gammaCert_iff_posDef hK hα hγ hA, posDef_iff_exists_posDiagLowerTriangular_mul_transpose]

/-- Nonzero-diagonal Cholesky form of the static spectral certificate characterization. -/
theorem lt_gammaCert_iff_nonzeroDiag_cholesky {K : ℕ} (hK : 2 ≤ K) {α_self γ : ℝ}
    (hα : 0 < α_self) (hγ : 0 ≤ γ) {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : IsAdmissibleAdjacency A) :
    γ < gammaCert α_self A ↔ ∃ L : Matrix (Fin K) (Fin K) ℝ,
      L.IsLowerTriangular ∧ (∀ i, L i i ≠ 0) ∧
        L * Lᵀ = α_self • (1 : Matrix (Fin K) (Fin K) ℝ) + γ • symPart A := by
  rw [lt_gammaCert_iff_posDef hK hα hγ hA,
    posDef_iff_exists_nonzeroDiagLowerTriangular_mul_transpose]

/-! ### Section 2: Field Symmetric Part -/

/-- Symmetric part `(2 : F)⁻¹ • (A + Aᵀ)` of a square matrix over a field `F`. -/
@[nolint defsWithUnderscore]
noncomputable def fieldSymPart {F : Type*} [Field F] {K : ℕ}
    (A : Matrix (Fin K) (Fin K) F) : Matrix (Fin K) (Fin K) F :=
  (2 : F)⁻¹ • (A + Aᵀ)

/-- Definitional expansion of `fieldSymPart`. -/
theorem fieldSymPart_def {F : Type*} [Field F] {K : ℕ} (A : Matrix (Fin K) (Fin K) F) :
    fieldSymPart A = (2 : F)⁻¹ • (A + Aᵀ) := by rfl

/-- Entrywise evaluation of `fieldSymPart`. -/
@[simp] theorem fieldSymPart_apply {F : Type*} [Field F] {K : ℕ}
    (A : Matrix (Fin K) (Fin K) F) (i j : Fin K) :
    fieldSymPart A i j = (2 : F)⁻¹ * (A i j + A j i) := by
  simp [fieldSymPart]

/-- Over `ℝ`, `fieldSymPart` coincides with `symPart`. -/
@[simp] theorem fieldSymPart_real_eq_symPart {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) :
    fieldSymPart A = symPart A := by
  ext i j; simp [fieldSymPart_apply, symPart_apply]

/-- One absorption round of the simplified width-1 cubic sponge `s ↦ (s + m + rc) ^ 3`
(a minimal algebraic reference alongside the width-`t ≥ 3` MDS-matrix Poseidon permutation
`poseidonPerm`). -/
def spongeStep {F : Type*} [CommRing F] (rc m s : F) : F := (s + m + rc) ^ 3

/-- Definitional expansion of `spongeStep`. -/
theorem spongeStep_def {F : Type*} [CommRing F] (rc m s : F) :
    spongeStep rc m s = (s + m + rc) ^ 3 := by rfl

/-- Evaluation of `spongeStep`. -/
@[simp] theorem spongeStep_apply {F : Type*} [CommRing F] (rc m s : F) :
    spongeStep rc m s = (s + m + rc) ^ 3 := by rfl

/-- Iterated cubic sponge state after absorbing the first `n` message elements. -/
def spongeState {F : Type*} [CommRing F] {K : ℕ} (rc msg : Fin (K * K + 2) → F) : ℕ → F
  | 0 => 0
  | n + 1 =>
    if hn : n < K * K + 2 then
      spongeStep (rc ⟨n, hn⟩) (msg ⟨n, hn⟩) (spongeState rc msg n)
    else spongeState rc msg n

/-- Base state of `spongeState`. -/
@[simp] theorem spongeState_zero {F : Type*} [CommRing F] {K : ℕ}
    (rc msg : Fin (K * K + 2) → F) : spongeState rc msg 0 = 0 := by rfl

/-- One-step recurrence of `spongeState` for in-range absorption indices `n < K * K + 2`. -/
theorem spongeState_succ_of_lt {F : Type*} [CommRing F] {K : ℕ}
    (rc msg : Fin (K * K + 2) → F) {n : ℕ} (hn : n < K * K + 2) :
    spongeState rc msg (n + 1) =
      (spongeState rc msg n + msg ⟨n, hn⟩ + rc ⟨n, hn⟩) ^ 3 := by
  simp [spongeState, hn]

/-- Simplified width-1 iterated cubic sponge hash absorbing `(A, γ, key)` (note that over primes
`p` with `3 ∣ (p - 1)`, such as `p = 1009`, `x ↦ x ^ 3` is 3-to-1 rather than a permutation;
`choleskyCertR1CS` and `choleskyRangeR1CS` use `poseidonSpongeHash` from `Poseidon.lean`). -/
def cubicSpongeHash {F : Type*} [CommRing F] {K : ℕ}
    (rc : Fin (K * K + 2) → F) (A : Matrix (Fin K) (Fin K) F) (γ key : F) : F :=
  spongeState rc (hashMsg A γ key) (K * K + 2)

/-- Definitional expansion of `cubicSpongeHash`. -/
theorem cubicSpongeHash_def {F : Type*} [CommRing F] {K : ℕ}
    (rc : Fin (K * K + 2) → F) (A : Matrix (Fin K) (Fin K) F) (γ key : F) :
    cubicSpongeHash rc A γ key = spongeState rc (hashMsg A γ key) (K * K + 2) := by rfl

/-! ### Section 3: Explicit R1CS Circuit Construction for the Cholesky Certificate -/

/-- Number of private witness wires in `choleskyCertR1CS K params`. -/
@[nolint defsWithUnderscore]
def choleskyCertNumWit (K t Rf Rp : ℕ) : ℕ :=
  K ^ 3 + 3 * K ^ 2 + K + 1 + poseidonNumWit K t Rf Rp

/-- Definitional expansion of `choleskyCertNumWit`. -/
theorem choleskyCertNumWit_def (K t Rf Rp : ℕ) :
    choleskyCertNumWit K t Rf Rp = K ^ 3 + 3 * K ^ 2 + K + 1 + poseidonNumWit K t Rf Rp := by
  rfl

/-- Number of rank-1 constraints in `choleskyCertR1CS K params`. -/
@[nolint defsWithUnderscore]
def choleskyCertConstraints (K t Rf Rp : ℕ) : ℕ :=
  K ^ 3 + 3 * K ^ 2 + K + poseidonConstraints K t Rf Rp

/-- Definitional expansion of `choleskyCertConstraints`. -/
theorem choleskyCertConstraints_def (K t Rf Rp : ℕ) :
    choleskyCertConstraints K t Rf Rp = K ^ 3 + 3 * K ^ 2 + K + poseidonConstraints K t Rf Rp := by
  rfl

/-- Explicit `O(K ^ 3)` polynomial constraint-count bound independent of model dimension `d`
and live weights. -/
theorem choleskyCertConstraints_le {K : ℕ} (_hK : 1 ≤ K) (t Rf Rp : ℕ) :
    choleskyCertConstraints K t Rf Rp ≤
      (8 * Rf * t + Rp * (3 + t) + 5) * K ^ 3 + 2 * (8 * Rf * t + Rp * (3 + t)) + 1 := by
  dsimp [choleskyCertConstraints]
  rw [poseidonConstraints_def]
  have h1 : K ≤ K ^ 2 := by nlinarith
  have h2 : K ^ 2 ≤ K ^ 3 := by nlinarith
  have hsq : K * K = K ^ 2 := (sq K).symm
  have h3 : (K * K + 2) * (8 * Rf * t + Rp * (3 + t)) ≤
      (8 * Rf * t + Rp * (3 + t)) * K ^ 3 + 2 * (8 * Rf * t + Rp * (3 + t)) := by
    have h4 : K * K + 2 ≤ K ^ 3 + 2 := by linarith [hsq, h2]
    have h5 := Nat.mul_le_mul_right (8 * Rf * t + Rp * (3 + t)) h4
    linarith [h5]
  linarith [h1, h2, h3]

/-- Structured index type for the private witness wires `(A, L, S, P, inv, key, poseidon)`. -/
private abbrev CholeskyWitIdx (K t Rf Rp : ℕ) : Type :=
  (Fin K × Fin K) ⊕ (Fin K × Fin K) ⊕ (Fin K × Fin K) ⊕
    (Fin K × Fin K × Fin K) ⊕ Fin K ⊕ Unit ⊕ PoseidonWit K t Rf Rp

/-- Structured index type for the 6 constraint blocks of `choleskyCertR1CS K params`. -/
private abbrev CholeskyRowIdx (K t Rf Rp : ℕ) : Type :=
  (Fin K × Fin K) ⊕ (Fin K × Fin K) ⊕ (Fin K × Fin K × Fin K) ⊕
    (Fin K × Fin K) ⊕ Fin K ⊕ PoseidonRow K t Rf Rp

private lemma card_choleskyWitIdx (K t Rf Rp : ℕ) :
    Fintype.card (CholeskyWitIdx K t Rf Rp) = choleskyCertNumWit K t Rf Rp := by
  dsimp only [CholeskyWitIdx, choleskyCertNumWit]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  rw [poseidonNumWit_def]
  ring

private lemma card_choleskyRowIdx (K t Rf Rp : ℕ) :
    Fintype.card (CholeskyRowIdx K t Rf Rp) = choleskyCertConstraints K t Rf Rp := by
  dsimp only [CholeskyRowIdx, choleskyCertConstraints]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  rw [poseidonConstraints_def]
  ring

private noncomputable def witEquiv (K t Rf Rp : ℕ) :
    CholeskyWitIdx K t Rf Rp ≃ Fin (choleskyCertNumWit K t Rf Rp) :=
  Fintype.equivFinOfCardEq (card_choleskyWitIdx K t Rf Rp)

private noncomputable def rowEquiv (K t Rf Rp : ℕ) :
    CholeskyRowIdx K t Rf Rp ≃ Fin (choleskyCertConstraints K t Rf Rp) :=
  Fintype.equivFinOfCardEq (card_choleskyRowIdx K t Rf Rp)

private def witA {K t Rf Rp : ℕ} (i j : Fin K) : CholeskyWitIdx K t Rf Rp := Sum.inl (i, j)
private def witL {K t Rf Rp : ℕ} (i j : Fin K) : CholeskyWitIdx K t Rf Rp :=
  Sum.inr (Sum.inl (i, j))
private def witS {K t Rf Rp : ℕ} (i j : Fin K) : CholeskyWitIdx K t Rf Rp :=
  Sum.inr (Sum.inr (Sum.inl (i, j)))
private def witP {K t Rf Rp : ℕ} (i j k : Fin K) : CholeskyWitIdx K t Rf Rp :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j, k))))
private def witInv {K t Rf Rp : ℕ} (i : Fin K) : CholeskyWitIdx K t Rf Rp :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))
private def witKey {K t Rf Rp : ℕ} : CholeskyWitIdx K t Rf Rp :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))
private def witPoseidon {K t Rf Rp : ℕ} (idx : PoseidonWit K t Rf Rp) :
    CholeskyWitIdx K t Rf Rp :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr idx)))))

/-- Extract the private interaction matrix `A` from a witness vector `w`. -/
@[nolint defsWithUnderscore]
noncomputable def extractA {F : Type*} {K t Rf Rp : ℕ}
    (w : Fin (choleskyCertNumWit K t Rf Rp) → F) : Matrix (Fin K) (Fin K) F :=
  Matrix.of fun i j ↦ w (witEquiv K t Rf Rp (witA i j))

/-- Extract the private Cholesky factor `L` from a witness vector `w`. -/
@[nolint defsWithUnderscore]
noncomputable def extractL {F : Type*} {K t Rf Rp : ℕ}
    (w : Fin (choleskyCertNumWit K t Rf Rp) → F) : Matrix (Fin K) (Fin K) F :=
  Matrix.of fun i j ↦ w (witEquiv K t Rf Rp (witL i j))

/-- Extract the symmetric certificate matrix `S` from a witness vector `w`. -/
@[nolint defsWithUnderscore]
noncomputable def extractS {F : Type*} {K t Rf Rp : ℕ}
    (w : Fin (choleskyCertNumWit K t Rf Rp) → F) : Matrix (Fin K) (Fin K) F :=
  Matrix.of fun i j ↦ w (witEquiv K t Rf Rp (witS i j))

/-- Extract the Cholesky product witness entries `P (i, j, k)` from `w`. -/
@[nolint defsWithUnderscore]
noncomputable def extractP {F : Type*} {K t Rf Rp : ℕ}
    (w : Fin (choleskyCertNumWit K t Rf Rp) → F) (i j k : Fin K) : F :=
  w (witEquiv K t Rf Rp (witP i j k))

/-- Extract the diagonal pivot inverse witness entries `inv i` from `w`. -/
@[nolint defsWithUnderscore]
noncomputable def extractInv {F : Type*} {K t Rf Rp : ℕ}
    (w : Fin (choleskyCertNumWit K t Rf Rp) → F) (i : Fin K) : F :=
  w (witEquiv K t Rf Rp (witInv i))

/-- Extract the commitment secret key `key` from a witness vector `w`. -/
@[nolint defsWithUnderscore]
noncomputable def extractKey {F : Type*} {K t Rf Rp : ℕ}
    (w : Fin (choleskyCertNumWit K t Rf Rp) → F) : F :=
  w (witEquiv K t Rf Rp witKey)

/-- Extract the Poseidon sponge intermediate wire `idx` from a witness vector `w`. -/
@[nolint defsWithUnderscore]
noncomputable def extractPoseidon {F : Type*} {K t Rf Rp : ℕ}
    (w : Fin (choleskyCertNumWit K t Rf Rp) → F) (idx : PoseidonWit K t Rf Rp) : F :=
  w (witEquiv K t Rf Rp (witPoseidon idx))

/-- Extract a Poseidon full-round squaring wire `(step, f, j)` from a witness vector `w`. -/
@[nolint defsWithUnderscore]
noncomputable def extractSq {F : Type*} {K t Rf Rp : ℕ}
    (w : Fin (choleskyCertNumWit K t Rf Rp) → F)
    (step : Fin (K * K + 2)) (f : Fin (2 * Rf)) (j : Fin t) : F :=
  extractPoseidon w (step, .inl (.inl (0, f, j)))

/-- Extract a Poseidon post-round state wire `(step, ℓ, j)` from a witness vector `w`. -/
@[nolint defsWithUnderscore]
noncomputable def extractSt {F : Type*} {K t Rf Rp : ℕ}
    (w : Fin (choleskyCertNumWit K t Rf Rp) → F)
    (step : Fin (K * K + 2)) (ℓ : Fin (2 * Rf + Rp)) (j : Fin t) : F :=
  extractPoseidon w (step, .inr (ℓ, j))

/-- Assemble a canonical R1CS private witness from `(A, L, α_self, γ, key)` over a field `F`. -/
@[nolint defsWithUnderscore]
noncomputable def choleskyCertWitness {F : Type*} [Field F] {K t Rf Rp : ℕ}
    (params : PoseidonParams F t Rf Rp) (A L : Matrix (Fin K) (Fin K) F)
    (α_self γ key : F) : Fin (choleskyCertNumWit K t Rf Rp) → F :=
  let S : Matrix (Fin K) (Fin K) F := α_self • 1 + γ • fieldSymPart A
  fun idx ↦
    match (witEquiv K t Rf Rp).symm idx with
    | Sum.inl (i, j) => A i j
    | Sum.inr (Sum.inl (i, j)) => L i j
    | Sum.inr (Sum.inr (Sum.inl (i, j))) => S i j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j, k)))) => L i k * L j k
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) => (L i i)⁻¹
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))))) => key
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr pidx))))) =>
        poseidonWitAssign params A γ key pidx

/-- Extracting `A` from `choleskyCertWitness` recovers `A`. -/
@[simp] theorem extractA_choleskyCertWitness {F : Type*} [Field F] {K t Rf Rp : ℕ}
    (params : PoseidonParams F t Rf Rp) (A L : Matrix (Fin K) (Fin K) F) (α_self γ key : F) :
    extractA (choleskyCertWitness params A L α_self γ key) = A := by
  ext i j
  change choleskyCertWitness params A L α_self γ key (witEquiv K t Rf Rp (witA i j)) = A i j
  simp [choleskyCertWitness, witA]

/-- Extracting `L` from `choleskyCertWitness` recovers `L`. -/
@[simp] theorem extractL_choleskyCertWitness {F : Type*} [Field F] {K t Rf Rp : ℕ}
    (params : PoseidonParams F t Rf Rp) (A L : Matrix (Fin K) (Fin K) F) (α_self γ key : F) :
    extractL (choleskyCertWitness params A L α_self γ key) = L := by
  ext i j
  change choleskyCertWitness params A L α_self γ key (witEquiv K t Rf Rp (witL i j)) = L i j
  simp [choleskyCertWitness, witL]

/-- Extracting `S` from `choleskyCertWitness` recovers `α_self • 1 + γ • fieldSymPart A`. -/
@[simp] theorem extractS_choleskyCertWitness {F : Type*} [Field F] {K t Rf Rp : ℕ}
    (params : PoseidonParams F t Rf Rp) (A L : Matrix (Fin K) (Fin K) F) (α_self γ key : F) :
    extractS (choleskyCertWitness params A L α_self γ key) = α_self • 1 + γ • fieldSymPart A := by
  ext i j
  change choleskyCertWitness params A L α_self γ key (witEquiv K t Rf Rp (witS i j)) =
    (α_self • 1 + γ • fieldSymPart A) i j
  simp [choleskyCertWitness, witS]

/-- Extracting `P` from `choleskyCertWitness` recovers `L i k * L j k`. -/
@[simp] theorem extractP_choleskyCertWitness {F : Type*} [Field F] {K t Rf Rp : ℕ}
    (params : PoseidonParams F t Rf Rp) (A L : Matrix (Fin K) (Fin K) F) (α_self γ key : F)
    (i j k : Fin K) :
    extractP (choleskyCertWitness params A L α_self γ key) i j k = L i k * L j k := by
  change choleskyCertWitness params A L α_self γ key (witEquiv K t Rf Rp (witP i j k)) =
    L i k * L j k
  simp [choleskyCertWitness, witP]

/-- Extracting `inv` from `choleskyCertWitness` recovers `(L i i)⁻¹`. -/
@[simp] theorem extractInv_choleskyCertWitness {F : Type*} [Field F] {K t Rf Rp : ℕ}
    (params : PoseidonParams F t Rf Rp) (A L : Matrix (Fin K) (Fin K) F) (α_self γ key : F)
    (i : Fin K) :
    extractInv (choleskyCertWitness params A L α_self γ key) i = (L i i)⁻¹ := by
  change choleskyCertWitness params A L α_self γ key (witEquiv K t Rf Rp (witInv i)) = (L i i)⁻¹
  simp [choleskyCertWitness, witInv]

/-- Extracting `key` from `choleskyCertWitness` recovers `key`. -/
@[simp] theorem extractKey_choleskyCertWitness {F : Type*} [Field F] {K t Rf Rp : ℕ}
    (params : PoseidonParams F t Rf Rp) (A L : Matrix (Fin K) (Fin K) F) (α_self γ key : F) :
    extractKey (choleskyCertWitness params A L α_self γ key) = key := by
  change choleskyCertWitness params A L α_self γ key (witEquiv K t Rf Rp witKey) = key
  simp [choleskyCertWitness, witKey]

/-- Extracting a Poseidon intermediate wire from `choleskyCertWitness` recovers
`poseidonWitAssign`. -/
@[simp] theorem extractPoseidon_choleskyCertWitness {F : Type*} [Field F] {K t Rf Rp : ℕ}
    (params : PoseidonParams F t Rf Rp) (A L : Matrix (Fin K) (Fin K) F) (α_self γ key : F)
    (pidx : PoseidonWit K t Rf Rp) :
    extractPoseidon (choleskyCertWitness params A L α_self γ key) pidx =
      poseidonWitAssign params A γ key pidx := by
  change choleskyCertWitness params A L α_self γ key (witEquiv K t Rf Rp (witPoseidon pidx)) =
    poseidonWitAssign params A γ key pidx
  simp [choleskyCertWitness, witPoseidon]

/-- Extracting a Poseidon full-round squaring wire from `choleskyCertWitness` recovers the
squared round input. -/
@[simp] theorem extractSq_choleskyCertWitness {F : Type*} [Field F] {K t Rf Rp : ℕ}
    (params : PoseidonParams F t Rf Rp) (A L : Matrix (Fin K) (Fin K) F) (α_self γ key : F)
    (step : Fin (K * K + 2)) (f : Fin (2 * Rf)) (j : Fin t) :
    extractSq (choleskyCertWitness params A L α_self γ key) step f j =
      (poseidonStepRoundIn params (hashMsg A γ key) step
        (fullIdxToRound Rf Rp f) j) ^ 2 := by
  simp [extractSq]

/-- Extracting a Poseidon post-round state wire from `choleskyCertWitness` recovers the
post-round state. -/
@[simp] theorem extractSt_choleskyCertWitness {F : Type*} [Field F] {K t Rf Rp : ℕ}
    (params : PoseidonParams F t Rf Rp) (A L : Matrix (Fin K) (Fin K) F) (α_self γ key : F)
    (step : Fin (K * K + 2)) (ℓ : Fin (2 * Rf + Rp)) (j : Fin t) :
    extractSt (choleskyCertWitness params A L α_self γ key) step ℓ j =
      poseidonRoundSeq params
        (poseidonSpongeState params (hashMsg A γ key) step.1 +
          Pi.single ⟨0, by have := params.ht; omega⟩ (hashMsg A γ key step))
        (ℓ.1 + 1) j := by
  simp [extractSt]

private def cWire (K t Rf Rp : ℕ) : Fin (1 + 3 + choleskyCertNumWit K t Rf Rp) := 0
private def pAlpha (K t Rf Rp : ℕ) : Fin (1 + 3 + choleskyCertNumWit K t Rf Rp) :=
  RankOneCS.pubIdx 0
private def pGamma (K t Rf Rp : ℕ) : Fin (1 + 3 + choleskyCertNumWit K t Rf Rp) :=
  RankOneCS.pubIdx 1
private def pHash (K t Rf Rp : ℕ) : Fin (1 + 3 + choleskyCertNumWit K t Rf Rp) :=
  RankOneCS.pubIdx 2
private noncomputable def wWire {K t Rf Rp : ℕ} (idx : CholeskyWitIdx K t Rf Rp) :
    Fin (1 + 3 + choleskyCertNumWit K t Rf Rp) :=
  RankOneCS.witIdx (witEquiv K t Rf Rp idx)

private noncomputable def choleskyPoseidonWireMap (K t Rf Rp : ℕ) :
    PoseidonWireMap (1 + 3 + choleskyCertNumWit K t Rf Rp) K t Rf Rp where
  cWire := cWire K t Rf Rp
  gammaWire := pGamma K t Rf Rp
  hashWire := pHash K t Rf Rp
  keyWire := wWire witKey
  aWire i j := wWire (witA i j)
  pWire pidx := wWire (witPoseidon pidx)

private noncomputable def rowU {F : Type*} [CommRing F] (K t Rf Rp : ℕ)
    (params : PoseidonParams F t Rf Rp) :
    CholeskyRowIdx K t Rf Rp → Fin (1 + 3 + choleskyCertNumWit K t Rf Rp) → F
  | Sum.inl (_, _) => Pi.single (pGamma K t Rf Rp) 1
  | Sum.inr (Sum.inl (i, j)) => if i < j then Pi.single (cWire K t Rf Rp) 1 else 0
  | Sum.inr (Sum.inr (Sum.inl (i, _, k))) => Pi.single (wWire (witL i k)) 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (_, _)))) => Pi.single (cWire K t Rf Rp) 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) => Pi.single (wWire (witL i i)) 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr r)))) =>
      poseidonRowU params (choleskyPoseidonWireMap K t Rf Rp) r

private noncomputable def rowV {F : Type*} [CommRing F] (K t Rf Rp : ℕ)
    (params : PoseidonParams F t Rf Rp) :
    CholeskyRowIdx K t Rf Rp → Fin (1 + 3 + choleskyCertNumWit K t Rf Rp) → F
  | Sum.inl (i, j) => Pi.single (wWire (witA i j)) 1 + Pi.single (wWire (witA j i)) 1
  | Sum.inr (Sum.inl (i, j)) => if i < j then Pi.single (wWire (witL i j)) 1 else 0
  | Sum.inr (Sum.inr (Sum.inl (_, j, k))) => Pi.single (wWire (witL j k)) 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j)))) =>
      ∑ k : Fin K, Pi.single (wWire (witP i j k)) 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) => Pi.single (wWire (witInv i)) 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr r)))) =>
      poseidonRowV params (choleskyPoseidonWireMap K t Rf Rp) r

private noncomputable def rowW {F : Type*} [CommRing F] (K t Rf Rp : ℕ) :
    CholeskyRowIdx K t Rf Rp → Fin (1 + 3 + choleskyCertNumWit K t Rf Rp) → F
  | Sum.inl (i, j) =>
      Pi.single (wWire (witS i j)) 2 - (if i = j then Pi.single (pAlpha K t Rf Rp) 2 else 0)
  | Sum.inr (Sum.inl (_, _)) => 0
  | Sum.inr (Sum.inr (Sum.inl (i, j, k))) => Pi.single (wWire (witP i j k)) 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j)))) => Pi.single (wWire (witS i j)) 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => Pi.single (cWire K t Rf Rp) 1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr r)))) =>
      poseidonRowW (choleskyPoseidonWireMap K t Rf Rp) r

/-- Explicit rank-1 constraint system encoding the Cholesky spectral certificate
`L * Lᵀ = α_self • 1 + γ • fieldSymPart A`, lower-triangularity and non-vanishing pivots of `L`,
and the width-`t ≥ 3` Poseidon sponge commitment `poseidonSpongeHash params A γ key = H_pub`, with
3 public inputs `![α_self, γ, H_pub]`. -/
@[nolint defsWithUnderscore]
noncomputable def choleskyCertR1CS {F : Type*} [CommRing F] (K : ℕ) {t Rf Rp : ℕ}
    (params : PoseidonParams F t Rf Rp) :
    RankOneCS F (choleskyCertConstraints K t Rf Rp) 3 (choleskyCertNumWit K t Rf Rp) where
  matU := Matrix.of fun q k ↦ rowU K t Rf Rp params ((rowEquiv K t Rf Rp).symm q) k
  matV := Matrix.of fun q k ↦ rowV K t Rf Rp params ((rowEquiv K t Rf Rp).symm q) k
  matW := Matrix.of fun q k ↦ rowW K t Rf Rp ((rowEquiv K t Rf Rp).symm q) k

private lemma single_dotProduct_fullVec {F : Type*} [CommRing F] {K t Rf Rp : ℕ}
    (x : Fin 3 → F) (w : Fin (choleskyCertNumWit K t Rf Rp) → F)
    (k : Fin (1 + 3 + choleskyCertNumWit K t Rf Rp)) (c : F) :
    Pi.single k c ⬝ᵥ RankOneCS.fullVec x w = c * RankOneCS.fullVec x w k := by
  rw [dotProduct, Finset.sum_eq_single k]
  · simp
  · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

/-- Exact characterization of R1CS satisfaction for `choleskyCertR1CS K params` over any field `F`
with `(2 : F) ≠ 0`, describing both the algebraic certificate clauses and the auxiliary wire
assignments. -/
theorem choleskyCertR1CS_satisfies_iff {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {K t Rf Rp : ℕ}
    (params : PoseidonParams F t Rf Rp) (α_self γ H_pub : F)
    (w : Fin (choleskyCertNumWit K t Rf Rp) → F) :
    (choleskyCertR1CS K params).Satisfies ![α_self, γ, H_pub] w ↔
      extractS w = α_self • 1 + γ • fieldSymPart (extractA w) ∧
      (extractL w).IsLowerTriangular ∧
      (∀ i, extractL w i i ≠ 0) ∧
      extractL w * (extractL w)ᵀ = extractS w ∧
      poseidonSpongeHash params (extractA w) γ (extractKey w) = H_pub ∧
      (∀ i j k, extractP w i j k = extractL w i k * extractL w j k) ∧
      (∀ i, extractInv w i = (extractL w i i)⁻¹) ∧
      (∀ pidx : PoseidonWit K t Rf Rp,
        extractPoseidon w pidx =
          poseidonWitAssign params (extractA w) γ (extractKey w) pidx) := by
  let x : Fin 3 → F := ![α_self, γ, H_pub]
  let z := RankOneCS.fullVec x w
  let wm := choleskyPoseidonWireMap K t Rf Rp
  have hrow : (choleskyCertR1CS K params).Satisfies x w ↔
      ∀ r : CholeskyRowIdx K t Rf Rp,
        (rowU K t Rf Rp params r ⬝ᵥ z) * (rowV K t Rf Rp params r ⬝ᵥ z) =
          rowW K t Rf Rp r ⬝ᵥ z := by
    rw [RankOneCS.satisfies_iff]
    constructor
    · intro h r; simpa [choleskyCertR1CS, Matrix.mulVec, z] using h (rowEquiv K t Rf Rp r)
    · intro h q
      simpa [choleskyCertR1CS, Matrix.mulVec, z] using h ((rowEquiv K t Rf Rp).symm q)
  rw [hrow]
  have hzA : (Matrix.of fun i j ↦ z (wm.aWire i j)) = extractA w := by
    ext i j; simp [wm, choleskyPoseidonWireMap, wWire, z, extractA]
  have hzg : z wm.gammaWire = γ := by simp [wm, choleskyPoseidonWireMap, pGamma, x, z]
  have hzk : z wm.keyWire = extractKey w := by
    simp [wm, choleskyPoseidonWireMap, wWire, z, extractKey]
  have hzh : z wm.hashWire = H_pub := by simp [wm, choleskyPoseidonWireMap, pHash, x, z]
  have hzp (pidx : PoseidonWit K t Rf Rp) : z (wm.pWire pidx) = extractPoseidon w pidx := by
    simp [wm, choleskyPoseidonWireMap, wWire, z, extractPoseidon]
  have hpos :
      (∀ r : PoseidonRow K t Rf Rp,
        (poseidonRowU params wm r ⬝ᵥ z) * (poseidonRowV params wm r ⬝ᵥ z) =
          poseidonRowW wm r ⬝ᵥ z) ↔
      poseidonSpongeHash params (extractA w) γ (extractKey w) = H_pub ∧
        ∀ pidx : PoseidonWit K t Rf Rp,
          extractPoseidon w pidx =
            poseidonWitAssign params (extractA w) γ (extractKey w) pidx := by
    have hp := poseidonRows_satisfies_iff params wm z
      (by simp [wm, choleskyPoseidonWireMap, cWire, z])
    simpa only [hzA, hzg, hzk, hzh, hzp] using hp
  have heval : (∀ r : CholeskyRowIdx K t Rf Rp,
      (rowU K t Rf Rp params r ⬝ᵥ z) * (rowV K t Rf Rp params r ⬝ᵥ z) =
        rowW K t Rf Rp r ⬝ᵥ z) ↔
      (∀ i j : Fin K, γ * (extractA w i j + extractA w j i) =
        2 * extractS w i j - (if i = j then 2 * α_self else 0)) ∧
      (∀ i j : Fin K, i < j → extractL w i j = 0) ∧
      (∀ i j k : Fin K, extractL w i k * extractL w j k = extractP w i j k) ∧
      (∀ i j : Fin K, (∑ k : Fin K, extractP w i j k) = extractS w i j) ∧
      (∀ i : Fin K, extractL w i i * extractInv w i = 1) ∧
      (poseidonSpongeHash params (extractA w) γ (extractKey w) = H_pub ∧
        ∀ pidx : PoseidonWit K t Rf Rp,
          extractPoseidon w pidx =
            poseidonWitAssign params (extractA w) γ (extractKey w) pidx) := by
    have hsplit : (∀ r : CholeskyRowIdx K t Rf Rp,
        (rowU K t Rf Rp params r ⬝ᵥ z) * (rowV K t Rf Rp params r ⬝ᵥ z) =
          rowW K t Rf Rp r ⬝ᵥ z) ↔
        (∀ i j : Fin K,
          (rowU K t Rf Rp params (Sum.inl (i, j)) ⬝ᵥ z) *
            (rowV K t Rf Rp params (Sum.inl (i, j)) ⬝ᵥ z) =
            rowW K t Rf Rp (Sum.inl (i, j)) ⬝ᵥ z) ∧
        (∀ i j : Fin K,
          (rowU K t Rf Rp params (Sum.inr (Sum.inl (i, j))) ⬝ᵥ z) *
            (rowV K t Rf Rp params (Sum.inr (Sum.inl (i, j))) ⬝ᵥ z) =
            rowW K t Rf Rp (Sum.inr (Sum.inl (i, j))) ⬝ᵥ z) ∧
        (∀ i j k : Fin K,
          (rowU K t Rf Rp params (Sum.inr (Sum.inr (Sum.inl (i, j, k)))) ⬝ᵥ z) *
            (rowV K t Rf Rp params (Sum.inr (Sum.inr (Sum.inl (i, j, k)))) ⬝ᵥ z) =
            rowW K t Rf Rp (Sum.inr (Sum.inr (Sum.inl (i, j, k)))) ⬝ᵥ z) ∧
        (∀ i j : Fin K,
          (rowU K t Rf Rp params (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j))))) ⬝ᵥ z) *
            (rowV K t Rf Rp params (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j))))) ⬝ᵥ z) =
            rowW K t Rf Rp (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j))))) ⬝ᵥ z) ∧
        (∀ i : Fin K,
          (rowU K t Rf Rp params (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))) ⬝ᵥ z) *
            (rowV K t Rf Rp params (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))) ⬝ᵥ z) =
            rowW K t Rf Rp (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))) ⬝ᵥ z) ∧
        (∀ r : PoseidonRow K t Rf Rp,
          (poseidonRowU params wm r ⬝ᵥ z) * (poseidonRowV params wm r ⬝ᵥ z) =
            poseidonRowW wm r ⬝ᵥ z) := by
      constructor
      · intro h
        exact ⟨fun i j ↦ h _, fun i j ↦ h _, fun i j k ↦ h _, fun i j ↦ h _, fun i ↦ h _,
          fun r ↦ h (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr r)))))⟩
      · rintro ⟨h1, h2', h3, h4, h5, h6⟩
        rintro (⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j, k⟩ | ⟨i, j⟩ | i | r)
        · exact h1 i j
        · exact h2' i j
        · exact h3 i j k
        · exact h4 i j
        · exact h5 i
        · exact h6 r
    rw [hsplit]
    refine and_congr (forall₂_congr fun i j ↦ ?_) (and_congr ?_ (and_congr
      (forall₃_congr fun i j k ↦ ?_) (and_congr (forall₂_congr fun i j ↦ ?_) (and_congr
      (forall_congr' fun i ↦ ?_) hpos))))
    · dsimp only [rowU, rowV, rowW]
      rw [add_dotProduct, sub_dotProduct, single_dotProduct_fullVec, single_dotProduct_fullVec,
        single_dotProduct_fullVec, single_dotProduct_fullVec]
      by_cases heq : i = j <;>
        simp only [heq, ↓reduceIte, single_dotProduct_fullVec, zero_dotProduct, pGamma, pAlpha,
          wWire, RankOneCS.fullVec_pubIdx, RankOneCS.fullVec_witIdx, one_mul, x, z, extractA,
          extractS, Matrix.of_apply] <;>
        rfl
    · constructor
      · intro h i j hij
        have h' := h i j
        dsimp only [rowU, rowV, rowW] at h'
        simpa [hij, cWire, wWire, z, extractL] using h'
      · intro h i j
        dsimp only [rowU, rowV, rowW]
        split_ifs with hij
        · simpa [cWire, wWire, z, extractL] using h i j hij
        · simp
    · dsimp only [rowU, rowV, rowW]
      simp [wWire, z, extractL, extractP]
    · dsimp only [rowU, rowV, rowW]
      rw [sum_dotProduct, single_dotProduct_fullVec, single_dotProduct_fullVec]
      simp [cWire, wWire, z, extractP, extractS]
    · dsimp only [rowU, rowV, rowW]
      simp [cWire, wWire, z, extractL, extractInv]
  rw [heval]
  constructor
  · rintro ⟨h1, h2a, h2b, h2c, h3, hhash, hpidx⟩
    have hS : extractS w = α_self • 1 + γ • fieldSymPart (extractA w) := by
      ext i j
      have hij := h1 i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, fieldSymPart_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero]
      apply mul_left_cancel₀ h2
      by_cases heq : i = j
      · simp only [heq, ↓reduceIte] at hij ⊢
        calc 2 * extractS w j j = 2 * α_self + γ * (extractA w j j + extractA w j j) := by
              linear_combination -hij
          _ = 2 * (α_self + γ * ((2 : F)⁻¹ * (extractA w j j + extractA w j j))) := by
              field_simp [h2]
      · simp only [heq, ↓reduceIte, sub_zero, zero_add] at hij ⊢
        calc 2 * extractS w i j = γ * (extractA w i j + extractA w j i) := hij.symm
          _ = 2 * (γ * ((2 : F)⁻¹ * (extractA w i j + extractA w j i))) := by
              field_simp [h2]
    have htri : (extractL w).IsLowerTriangular := fun i j hij ↦ h2a i j hij
    have hdiag : ∀ i, extractL w i i ≠ 0 := fun i h0 ↦ by
      have hi := h3 i; rw [h0, zero_mul] at hi; exact zero_ne_one hi
    have hinv : ∀ i, extractInv w i = (extractL w i i)⁻¹ := fun i ↦ by
      apply mul_left_cancel₀ (hdiag i); rw [h3 i, mul_inv_cancel₀ (hdiag i)]
    have hLL : extractL w * (extractL w)ᵀ = extractS w := by
      ext i j
      rw [Matrix.mul_apply, ← h2c i j]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.transpose_apply, h2b i j k]
    exact ⟨hS, htri, hdiag, hLL, hhash, fun i j k ↦ (h2b i j k).symm, hinv, hpidx⟩
  · rintro ⟨hS, htri, hdiag, hLL, hhash, hP, hinv, hpidx⟩
    refine ⟨?_, fun i j hij ↦ htri hij, fun i j k ↦ (hP i j k).symm, ?_, ?_, hhash, hpidx⟩
    · intro i j
      have hSij := congr_fun₂ hS i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, fieldSymPart_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero] at hSij
      rw [hSij]
      split_ifs <;> field_simp [h2] <;> ring
    · intro i j
      have hLLij := congr_fun₂ hLL i j
      rw [← hLLij, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hP i j k, Matrix.transpose_apply]
    · intro i; rw [hinv i, mul_inv_cancel₀ (hdiag i)]

/-- The canonical witness `choleskyCertWitness` satisfies `choleskyCertR1CS K params` whenever `L`
is lower-triangular with nonzero diagonal, `L * Lᵀ = α_self • 1 + γ • fieldSymPart A`, and
`poseidonSpongeHash params A γ key = H_pub`. -/
theorem choleskyCertR1CS_satisfies_witness {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {K t Rf Rp : ℕ} (params : PoseidonParams F t Rf Rp) {A L : Matrix (Fin K) (Fin K) F}
    {α_self γ key H_pub : F} (htri : L.IsLowerTriangular) (hdiag : ∀ i, L i i ≠ 0)
    (hLL : L * Lᵀ = α_self • 1 + γ • fieldSymPart A)
    (hhash : poseidonSpongeHash params A γ key = H_pub) :
    (choleskyCertR1CS K params).Satisfies ![α_self, γ, H_pub]
      (choleskyCertWitness params A L α_self γ key) := by
  rw [choleskyCertR1CS_satisfies_iff h2]
  refine ⟨by simp, by simpa using htri, by simpa using hdiag, by simpa using hLL,
    by simpa using hhash, by simp, by simp, by simp⟩

/-- Exact language characterization of `choleskyCertR1CS K params` over any field `F` with
`2 ≠ 0`. -/
theorem mem_language_choleskyCertR1CS_iff {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {K t Rf Rp : ℕ}
    (params : PoseidonParams F t Rf Rp) (α_self γ H_pub : F) :
    (![α_self, γ, H_pub] : Fin 3 → F) ∈ (choleskyCertR1CS K params).language ↔
      ∃ (A L : Matrix (Fin K) (Fin K) F) (key : F),
        L.IsLowerTriangular ∧ (∀ i, L i i ≠ 0) ∧
        L * Lᵀ = α_self • 1 + γ • fieldSymPart A ∧
        poseidonSpongeHash params A γ key = H_pub := by
  rw [RankOneCS.mem_language]
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨hS, htri, hdiag, hLL, hhash, -⟩ :=
      (choleskyCertR1CS_satisfies_iff h2 params _ _ _ w).mp hw
    exact ⟨extractA w, extractL w, extractKey w, htri, hdiag, hLL.trans hS, hhash⟩
  · rintro ⟨A, L, key, htri, hdiag, hLL, hhash⟩
    exact ⟨choleskyCertWitness params A L α_self γ key,
      choleskyCertR1CS_satisfies_witness h2 params htri hdiag hLL hhash⟩

/-- Over `ℝ`, every satisfying witness of `choleskyCertR1CS K params` certifies positive
definiteness of `α_self • 1 + γ • symPart (extractA w)` and Poseidon hash binding. -/
theorem posDef_of_choleskyCertR1CS_satisfies_real {K t Rf Rp : ℕ}
    (params : PoseidonParams ℝ t Rf Rp) {α_self γ H_pub : ℝ}
    {w : Fin (choleskyCertNumWit K t Rf Rp) → ℝ}
    (hSat : (choleskyCertR1CS K params).Satisfies ![α_self, γ, H_pub] w) :
    (α_self • (1 : Matrix (Fin K) (Fin K) ℝ) + γ • symPart (extractA w)).PosDef ∧
      poseidonSpongeHash params (extractA w) γ (extractKey w) = H_pub := by
  obtain ⟨hS, htri, hdiag, hLL, hhash, -⟩ :=
    (choleskyCertR1CS_satisfies_iff (by norm_num : (2 : ℝ) ≠ 0) params α_self γ H_pub w).mp hSat
  rw [fieldSymPart_real_eq_symPart] at hS
  exact ⟨(posDef_iff_exists_nonzeroDiagLowerTriangular_mul_transpose _).mpr
    ⟨extractL w, htri, hdiag, hLL.trans hS⟩, hhash⟩

/-- Over `ℝ`, satisfying `choleskyCertR1CS K params` with an admissible interaction matrix implies
`γ < gammaCert α_self (extractA w)`. -/
theorem lt_gammaCert_of_choleskyCertR1CS_satisfies_real {K t Rf Rp : ℕ} (hK : 2 ≤ K)
    (params : PoseidonParams ℝ t Rf Rp) {α_self γ H_pub : ℝ} (hα : 0 < α_self) (hγ : 0 ≤ γ)
    {w : Fin (choleskyCertNumWit K t Rf Rp) → ℝ}
    (hSat : (choleskyCertR1CS K params).Satisfies ![α_self, γ, H_pub] w)
    (hA : IsAdmissibleAdjacency (extractA w)) :
    γ < gammaCert α_self (extractA w) :=
  (lt_gammaCert_iff_posDef hK hα hγ hA).mpr
    (posDef_of_choleskyCertR1CS_satisfies_real params hSat).1

/-- For `1 ≤ K`, the zero-parameter input `![0, 0, H_pub]` never belongs to
`(choleskyCertR1CS K params).language` over any field `F` with `2 ≠ 0`. -/
theorem zero_notMem_language_choleskyCertR1CS {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {K t Rf Rp : ℕ} (hK : 1 ≤ K) (params : PoseidonParams F t Rf Rp) (H_pub : F) :
    (![0, 0, H_pub] : Fin 3 → F) ∉ (choleskyCertR1CS K params).language := by
  rw [mem_language_choleskyCertR1CS_iff h2]
  rintro ⟨A, L, _, htri, hdiag, hLL, -⟩
  let z0 : Fin K := ⟨0, by omega⟩
  have h00 := congr_fun₂ hLL z0 z0
  simp only [Matrix.mul_apply, Matrix.transpose_apply, zero_smul, add_zero,
    Matrix.zero_apply] at h00
  rw [Finset.sum_eq_single z0] at h00
  · exact hdiag z0 (mul_self_eq_zero.mp h00)
  · intro k _ hkz
    have hlt : z0 < k := lt_of_le_of_ne (Fin.mk_le_mk.mpr (Nat.zero_le k.1)) hkz.symm
    rw [htri hlt, zero_mul]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ z0))

end Papers.arxiv_2608_09087

end
