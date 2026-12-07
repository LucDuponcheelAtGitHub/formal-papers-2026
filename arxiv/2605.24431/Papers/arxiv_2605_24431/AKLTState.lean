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

public import Papers.arxiv_2605_24431.AKLTMatrices
public import Papers.arxiv_2605_24431.CausalHQMM
public import TauCeti.Analysis.CStarAlgebra.CStarMatrix
public import TauCeti.Analysis.CStarAlgebra.MatrixOrder
public import PaperLib.Analysis.CStarAlgebra.InductiveLimitState
public import PaperLib.Analysis.CStarModelTheory.ChangLosSuszko
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Finite-Volume AKLT MPS and Infinite-Volume Finitely Correlated State

This module formalizes Section 2 and Appendix A of
Abdessatar Souissi and Amenallah Andolsi, *"AKLT State is Indeed the Observation Process of a
causal Hidden quantum Markov Model"* (`arXiv:2605.24431v2`), verified under standard Lean axioms.

## Main definitions

- `Papers.arxiv_2605_24431.akltBondHamiltonian`: two-site spin-1 AKLT interaction
  `S_1 · S_2 + (1/3) (S_1 · S_2)^2`.
- `Papers.arxiv_2605_24431.akltProd`, `Papers.arxiv_2605_24431.akltMPS`,
  `Papers.arxiv_2605_24431.akltFiniteExpectation`: ordered AKLT matrix-word products, finite
  periodic MPS wave function `|ψ_AKLT^(n)⟩` (Eq. (2)), and finite-volume
  expectation functional `ω_n(Y) = ⟨ψ_AKLT^(n)|Y|ψ_AKLT^(n)⟩`.
- `Papers.arxiv_2605_24431.superopTrace`: superoperator trace (Eq. (5))
  and its basis-independent identification with `LinearMap.trace`.
- `Papers.arxiv_2605_24431.akltHatOp`, `Papers.arxiv_2605_24431.blockTensor`,
  `Papers.arxiv_2605_24431.bulkEmbed`: dual Kraus insertion superoperator `\widehat{Y}`
  (Eq. (6)) and spatial block concatenation.
- `Papers.arxiv_2605_24431.akltLocalState`, `Papers.arxiv_2605_24431.akltLocalWeakState`,
  `Papers.arxiv_2605_24431.extendLeftOne`: infinite-volume local AKLT expectation functional
  (Eq. (10)), C*-state wrapper in `TauCeti.stateSpace`,
  and left-shift algebra embedding `Y ↦ 1 ⊗ Y`.
- `Papers.arxiv_2605_24431.akltFCSTransition`, `Papers.arxiv_2605_24431.akltFCSSlice`:
  finitely-correlated-state transition expectation (Eq. (12)) and local observable
  slice maps `\mathbb{E}_Y`.

## Main results

- `Papers.arxiv_2605_24431.superopTrace_eq_linearMap_trace` and
  `Papers.arxiv_2605_24431.superopTrace_eq_hs_sum`: basis-independence of `superopTrace`.
- `Papers.arxiv_2605_24431.akltFiniteExpectation_eq_superopTrace_akltHatOp`,
  `Papers.arxiv_2605_24431.akltHatOp_one`,
  `Papers.arxiv_2605_24431.akltFiniteExpectation_one_eq_superopTrace_pow`, and
  `Papers.arxiv_2605_24431.akltHatOp_blockTensor`: Lemma 2.2 (parts (a) and sharp
  contravariant (b), matching Appendix A line 1009).
- `Papers.arxiv_2605_24431.tendsto_akltFiniteExpectation_bulkEmbed`,
  `Papers.arxiv_2605_24431.existsUnique_akltInfiniteState`, and
  `Papers.arxiv_2605_24431.akltInfiniteState_shift_invariant`: Theorem 2.3
  (Eq. (9) and Eq. (10)), proving two-sided thermodynamic convergence
  independent of how `(m, p) → (∞, ∞)` and unique extension to a translation-invariant state on
  the quasi-local C*-algebra `B(H_1)^{⊗ ℕ}`.
- `Papers.arxiv_2605_24431.isTransitionExpectation_akltFCSTransition` and
  `Papers.arxiv_2605_24431.akltLocalState_piKronecker_eq_fcs`: complete positivity and unitality
  of the repaired FCS transition expectation (Eq. (12)), and the normalized FCS
  representation (Eq. (13)).
-/

public section

noncomputable section

open Matrix Complex Filter
open scoped ComplexOrder Kronecker MatrixOrder

namespace Papers.arxiv_2605_24431

/-! ### 1. Two-Site AKLT Spin-1 Bond Hamiltonian -/

/-- Spin-1 Heisenberg exchange operator `S_1 · S_2 = S^x ⊗ S^x + S^y ⊗ S^y + S^z ⊗ S^z` on
`ℂ³ ⊗ ℂ³`. -/
def spinOneDot : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  spinOneX ⊗ₖ spinOneX + spinOneY ⊗ₖ spinOneY + spinOneZ ⊗ₖ spinOneZ

/-- Two-site AKLT bond Hamiltonian `S_1 · S_2 + (1/3) (S_1 · S_2)^2`. -/
def akltBondHamiltonian : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  spinOneDot + ((1 / 3 : ℂ)) • (spinOneDot * spinOneDot)

/-- Definitional expansion of `akltBondHamiltonian`. -/
theorem akltBondHamiltonian_def :
    akltBondHamiltonian = spinOneDot + ((1 / 3 : ℂ)) • (spinOneDot * spinOneDot) := by rfl

/-! ### 2. AKLT Matrix-Word Products and Reality / Trace Symmetries -/

/-- Ordered product `A_{k_0} A_{k_1} ⋯ A_{k_{n-1}}` of `n` AKLT Kraus matrices on `ℂ²`. -/
def akltProd : ∀ (n : ℕ), (Fin n → Fin 3) → Matrix (Fin 2) (Fin 2) ℂ
  | 0, _ => 1
  | n + 1, k => akltA (k 0) * akltProd n (k ∘ Fin.succ)

@[simp]
theorem akltProd_zero (k : Fin 0 → Fin 3) : akltProd 0 k = 1 := by rfl

@[simp]
theorem akltProd_succ (n : ℕ) (k : Fin (n + 1) → Fin 3) :
    akltProd (n + 1) k = akltA (k 0) * akltProd n (k ∘ Fin.succ) := by rfl

/-- Right-appending a symbol `x : Fin 3` via `Fin.snoc` multiplies `akltProd` on the right by
`akltA x`. -/
theorem akltProd_snoc (n : ℕ) (k : Fin n → Fin 3) (x : Fin 3) :
    akltProd (n + 1) (Fin.snoc k x) = akltProd n k * akltA x := by
  induction n with
  | zero =>
    rw [akltProd_succ, akltProd_zero, akltProd_zero, Matrix.mul_one, Matrix.one_mul]
    rfl
  | succ n ih =>
    rw [akltProd_succ]
    have h0 : Fin.snoc (α := fun _ ↦ Fin 3) k x 0 = k 0 := by
      rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
    have htail : Fin.snoc k x ∘ Fin.succ = Fin.snoc (k ∘ Fin.succ) x := by
      funext i
      cases i using Fin.lastCases with
      | last => simp
      | cast j => simp only [Function.comp_apply, Fin.succ_castSucc, Fin.snoc_castSucc]
    rw [h0, htail, ih, akltProd_succ, Matrix.mul_assoc]

/-- Left-prepending a symbol `x : Fin 3` via `Fin.cons` multiplies `akltProd` on the left by
`akltA x`. -/
theorem akltProd_cons (n : ℕ) (x : Fin 3) (k : Fin n → Fin 3) :
    akltProd (n + 1) (Fin.cons x k) = akltA x * akltProd n k := by
  rw [akltProd_succ, Fin.cons_zero]
  congr 2

/-- Because every AKLT matrix has real entries, the conjugate transpose of `akltProd n k` equals
its transpose. -/
theorem akltProd_conjTranspose_eq_transpose (n : ℕ) (k : Fin n → Fin 3) :
    (akltProd n k)ᴴ = (akltProd n k)ᵀ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [akltProd_succ, Matrix.conjTranspose_mul, Matrix.transpose_mul, ih,
      akltA_conjTranspose_eq_transpose]

/-- Trace of the conjugate transpose of `akltProd n k` equals the trace of `akltProd n k`. -/
theorem trace_akltProd_conjTranspose (n : ℕ) (k : Fin n → Fin 3) :
    (akltProd n k)ᴴ.trace = (akltProd n k).trace := by
  rw [akltProd_conjTranspose_eq_transpose, Matrix.trace_transpose]

/-- Complex conjugation fixes `(akltProd n k).trace`. -/
@[simp]
theorem star_trace_akltProd (n : ℕ) (k : Fin n → Fin 3) :
    star (akltProd n k).trace = (akltProd n k).trace := by
  rw [← Matrix.trace_conjTranspose, trace_akltProd_conjTranspose]

/-- Reality of `akltA` equates `Tr((akltProd n k)ᴴ * akltProd n l)` and
`Tr(akltProd n k * (akltProd n l)ᴴ)`. -/
theorem trace_akltProd_conjTranspose_mul_eq (n : ℕ) (k l : Fin n → Fin 3) :
    ((akltProd n k)ᴴ * akltProd n l).trace = (akltProd n k * (akltProd n l)ᴴ).trace := by
  calc ((akltProd n k)ᴴ * akltProd n l).trace
      = ((akltProd n k)ᵀ * akltProd n l).trace := by rw [akltProd_conjTranspose_eq_transpose]
    _ = (((akltProd n k)ᵀ * akltProd n l)ᵀ).trace := (Matrix.trace_transpose _).symm
    _ = ((akltProd n l)ᵀ * akltProd n k).trace := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    _ = (akltProd n k * (akltProd n l)ᵀ).trace := Matrix.trace_mul_comm _ _
    _ = (akltProd n k * (akltProd n l)ᴴ).trace := by rw [akltProd_conjTranspose_eq_transpose]

/-- Symmetry `Tr(akltProd n l * (akltProd n k)ᴴ) = Tr(akltProd n k * (akltProd n l)ᴴ)`. -/
theorem trace_akltProd_mul_conjTranspose_comm (n : ℕ) (k l : Fin n → Fin 3) :
    (akltProd n l * (akltProd n k)ᴴ).trace = (akltProd n k * (akltProd n l)ᴴ).trace := by
  calc (akltProd n l * (akltProd n k)ᴴ).trace
      = ((akltProd n k)ᴴ * akltProd n l).trace := Matrix.trace_mul_comm _ _
    _ = (akltProd n k * (akltProd n l)ᴴ).trace := trace_akltProd_conjTranspose_mul_eq n k l

private def snocCfgEquiv (α : Type*) (n : ℕ) : (Fin n → α) × α ≃ (Fin (n + 1) → α) where
  toFun p := Fin.snoc p.1 p.2
  invFun f := (f ∘ Fin.castSucc, f (Fin.last n))
  left_inv p := by
    ext1
    · ext i; simp
    · simp
  right_inv f := by
    ext i
    cases i using Fin.lastCases <;> simp

/-- Iterated unitality gauge identity `∑ k, akltProd n k * (akltProd n k)ᴴ = 1`
(`X_n = 1_2` in the proof of Theorem 2.3). -/
@[simp]
theorem sum_akltProd_mul_conjTranspose (n : ℕ) :
    ∑ k : Fin n → Fin 3, akltProd n k * (akltProd n k)ᴴ = 1 := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [← (snocCfgEquiv (Fin 3) n).sum_comp, Fintype.sum_prod_type]
    dsimp only [snocCfgEquiv, Equiv.coe_fn_mk]
    have hstep (k : Fin n → Fin 3) :
        ∑ x : Fin 3, akltProd (n + 1) (Fin.snoc k x) * (akltProd (n + 1) (Fin.snoc k x))ᴴ =
          akltProd n k * (akltProd n k)ᴴ := by
      simp_rw [akltProd_snoc, Matrix.conjTranspose_mul]
      calc ∑ x : Fin 3, akltProd n k * akltA x * ((akltA x)ᴴ * (akltProd n k)ᴴ)
          = ∑ x : Fin 3, akltProd n k * (akltA x * (akltA x)ᴴ) * (akltProd n k)ᴴ := by
              refine Finset.sum_congr rfl fun x _ ↦ by simp only [Matrix.mul_assoc]
        _ = akltProd n k * (∑ x : Fin 3, akltA x * (akltA x)ᴴ) * (akltProd n k)ᴴ := by
              rw [Matrix.mul_sum, Matrix.sum_mul]
        _ = akltProd n k * (akltProd n k)ᴴ := by rw [sum_akltA_mul_conjTranspose, Matrix.mul_one]
    simp_rw [hstep, ih]

/-- Iterated isometry gauge identity `∑ k, (akltProd n k)ᴴ * akltProd n k = 1`. -/
@[simp]
theorem sum_akltProd_conjTranspose_mul (n : ℕ) :
    ∑ k : Fin n → Fin 3, (akltProd n k)ᴴ * akltProd n k = 1 := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [← (snocCfgEquiv (Fin 3) n).sum_comp, Fintype.sum_prod_type]
    dsimp only [snocCfgEquiv, Equiv.coe_fn_mk]
    rw [Finset.sum_comm]
    have hstep (x : Fin 3) :
        ∑ k : Fin n → Fin 3, (akltProd (n + 1) (Fin.snoc k x))ᴴ * akltProd (n + 1) (Fin.snoc k x) =
          (akltA x)ᴴ * akltA x := by
      simp_rw [akltProd_snoc, Matrix.conjTranspose_mul]
      calc ∑ k : Fin n → Fin 3, (akltA x)ᴴ * (akltProd n k)ᴴ * (akltProd n k * akltA x)
          = ∑ k : Fin n → Fin 3, (akltA x)ᴴ * ((akltProd n k)ᴴ * akltProd n k) * akltA x := by
              refine Finset.sum_congr rfl fun k _ ↦ by simp only [Matrix.mul_assoc]
        _ = (akltA x)ᴴ * (∑ k : Fin n → Fin 3, (akltProd n k)ᴴ * akltProd n k) * akltA x := by
              rw [Matrix.mul_sum, Matrix.sum_mul]
        _ = (akltA x)ᴴ * akltA x := by rw [ih, Matrix.mul_one]
    simp_rw [hstep, sum_akltA_conjTranspose_mul]

/-! ### 3. Block Concatenation of Spin Configurations and Observables -/

/-- Concatenation `(k, r) ↦ k ++ r` of spin configurations of lengths `n` and `m`, defined by
recursion on `m` so that `n + 0 = n` and `n + (m + 1) = (n + m) + 1` hold definitionally. -/
def appendCfg {α : Type*} : ∀ {n m : ℕ}, (Fin n → α) → (Fin m → α) → (Fin (n + m) → α)
  | _, 0, k, _ => k
  | _, m + 1, k, r => Fin.snoc (appendCfg k (r ∘ Fin.castSucc)) (r (Fin.last m))

@[simp]
theorem appendCfg_zero {α : Type*} {n : ℕ} (k : Fin n → α) (r : Fin 0 → α) :
    appendCfg k r = k := by rfl

@[simp]
theorem appendCfg_succ {α : Type*} {n m : ℕ} (k : Fin n → α) (r : Fin (m + 1) → α) :
    appendCfg k r = Fin.snoc (appendCfg k (r ∘ Fin.castSucc)) (r (Fin.last m)) := by rfl

/-- Equivalence `(Fin n → α) × (Fin m → α) ≃ (Fin (n + m) → α)` induced by `appendCfg`. -/
def appendCfgEquiv (α : Type*) (n : ℕ) : ∀ (m : ℕ), (Fin n → α) × (Fin m → α) ≃ (Fin (n + m) → α)
  | 0 =>
    { toFun := fun p ↦ p.1
      invFun := fun f ↦ (f, Fin.elim0)
      left_inv := fun _ ↦ Prod.ext rfl (Subsingleton.elim _ _)
      right_inv := fun _ ↦ rfl }
  | m + 1 =>
    ((Equiv.refl (Fin n → α)).prodCongr (snocCfgEquiv α m).symm).trans <|
      (Equiv.prodAssoc (Fin n → α) (Fin m → α) α).symm.trans <|
        ((appendCfgEquiv α n m).prodCongr (Equiv.refl α)).trans (snocCfgEquiv α (n + m))

@[simp]
theorem appendCfgEquiv_apply (α : Type*) (n m : ℕ) (p : (Fin n → α) × (Fin m → α)) :
    appendCfgEquiv α n m p = appendCfg p.1 p.2 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rcases p with ⟨k, r⟩
    have hpair :
        appendCfgEquiv α n (m + 1) (k, r) =
          Fin.snoc (appendCfgEquiv α n m (k, r ∘ Fin.castSucc)) (r (Fin.last m)) := rfl
    rw [hpair, ih, appendCfg_succ]

/-- Multiplicativity of `akltProd` under `appendCfg`:
`akltProd (n + m) (appendCfg k r) = akltProd n k * akltProd m r`. -/
@[simp]
theorem akltProd_appendCfg (n m : ℕ) (k : Fin n → Fin 3) (r : Fin m → Fin 3) :
    akltProd (n + m) (appendCfg k r) = akltProd n k * akltProd m r := by
  induction m with
  | zero =>
    rw [appendCfg_zero, akltProd_zero, Matrix.mul_one]
    rfl
  | succ m ih =>
    have hr : r = Fin.snoc (r ∘ Fin.castSucc) (r (Fin.last m)) :=
      ((snocCfgEquiv (Fin 3) m).right_inv r).symm
    rw [appendCfg_succ]
    change akltProd ((n + m) + 1) (Fin.snoc (appendCfg k (r ∘ Fin.castSucc)) (r (Fin.last m))) = _
    rw [akltProd_snoc, ih, Matrix.mul_assoc]
    conv_rhs => rw [hr, akltProd_snoc]

/-- Spatial tensor product `Y ⊗ Z` of observables on disjoint consecutive blocks of lengths `n`
and `m`. -/
def blockTensor {α : Type*} (n m : ℕ)
    (Y : Matrix (Fin n → α) (Fin n → α) ℂ) (Z : Matrix (Fin m → α) (Fin m → α) ℂ) :
    Matrix (Fin (n + m) → α) (Fin (n + m) → α) ℂ :=
  (Y ⊗ₖ Z).submatrix (appendCfgEquiv α n m).symm (appendCfgEquiv α n m).symm

/-- Matrix elements of `blockTensor` on concatenated basis states `appendCfg`. -/
@[simp]
theorem blockTensor_appendCfg {α : Type*} (n m : ℕ)
    (Y : Matrix (Fin n → α) (Fin n → α) ℂ) (Z : Matrix (Fin m → α) (Fin m → α) ℂ)
    (k l : Fin n → α) (r s : Fin m → α) :
    blockTensor n m Y Z (appendCfg k r) (appendCfg l s) = Y k l * Z r s := by
  rw [← appendCfgEquiv_apply α n m (k, r), ← appendCfgEquiv_apply α n m (l, s)]
  unfold blockTensor
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rfl

@[simp]
theorem blockTensor_one_one {α : Type*} [DecidableEq α] (n m : ℕ) :
    blockTensor n m (1 : Matrix (Fin n → α) (Fin n → α) ℂ)
      (1 : Matrix (Fin m → α) (Fin m → α) ℂ) = 1 := by
  unfold blockTensor
  rw [Matrix.one_kronecker_one]
  exact Matrix.submatrix_one_equiv _

/-- Two-sided bulk embedding `1^{⊗ m} ⊗ Y ⊗ 1^{⊗ p}` of an `n`-site observable `Y` into the
`(m + n + p)`-site chain (Eq. (9)). -/
def bulkEmbed {α : Type*} [DecidableEq α] (m n p : ℕ)
    (Y : Matrix (Fin n → α) (Fin n → α) ℂ) :
    Matrix (Fin (m + n + p) → α) (Fin (m + n + p) → α) ℂ :=
  blockTensor (m + n) p (blockTensor m n 1 Y) 1

/-- Definitional expansion of `bulkEmbed`. -/
theorem bulkEmbed_def {α : Type*} [DecidableEq α] (m n p : ℕ)
    (Y : Matrix (Fin n → α) (Fin n → α) ℂ) :
    bulkEmbed m n p Y = blockTensor (m + n) p (blockTensor m n 1 Y) 1 := by rfl

/-! ### 4. Superoperator Trace and Basis Independence -/

/-- Superoperator trace `\mathrm{Tr}_{\mathrm{so}}(F) = ∑ α, ∑ β, ⟨α|F(|α⟩⟨β|)|β⟩` of a
linear map `F : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ` (Eq. (5)). -/
def superopTrace {d : Type*} [Fintype d] [DecidableEq d] :
    (Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) →ₗ[ℂ] ℂ where
  toFun F := ∑ α : d, ∑ β : d, F (Matrix.single α β 1) α β
  map_add' F G := by
    simp only [LinearMap.add_apply, Matrix.add_apply, Finset.sum_add_distrib]
  map_smul' c F := by
    simp only [LinearMap.smul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
      RingHom.id_apply]

/-- Evaluation of `superopTrace`. -/
@[simp, grind =]
theorem superopTrace_apply {d : Type*} [Fintype d] [DecidableEq d]
    (F : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) :
    superopTrace F = ∑ α : d, ∑ β : d, F (Matrix.single α β 1) α β := by rfl

/-- Basis-independence of `superopTrace`: `superopTrace F` coincides with the canonical module
endomorphism trace `LinearMap.trace ℂ (Matrix d d ℂ) F`. -/
theorem superopTrace_eq_linearMap_trace {d : Type*} [Fintype d] [DecidableEq d]
    (F : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) :
    superopTrace F = LinearMap.trace ℂ (Matrix d d ℂ) F := by
  let b : Module.Basis (d × d) ℂ (Matrix d d ℂ) := Matrix.stdBasis ℂ d d
  have hrepr (M : Matrix d d ℂ) (p : d × d) : b.repr M p = M p.1 p.2 := by
    have hsum := b.sum_repr M
    have happ := congr_fun₂ hsum p.1 p.2
    rw [Matrix.sum_apply, Fintype.sum_prod_type] at happ
    have hterm (i j : d) :
        (b.repr M (i, j) • b (i, j)) p.1 p.2 =
          if i = p.1 ∧ j = p.2 then b.repr M (i, j) else 0 := by
      simp [b, Matrix.stdBasis_eq_single, Matrix.single_apply]
    simp_rw [hterm] at happ
    rw [Finset.sum_eq_single p.1] at happ
    · rw [Finset.sum_eq_single p.2] at happ
      · simpa using happ
      · intro j _ hjp; simp [hjp]
      · simp
    · intro i _ hip
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [hip]
    · simp
  rw [LinearMap.trace_eq_matrix_trace ℂ b F, Matrix.trace, Fintype.sum_prod_type,
    superopTrace_apply]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hrepr]
  simp [b, Matrix.stdBasis_eq_single]

/-- Hilbert–Schmidt inner-product expansion
`superopTrace F = ∑ α, ∑ β, Tr((|α⟩⟨β|)ᴴ * F(|α⟩⟨β|))` (`AKLT_as_observation_of_HQMM.tex:205`). -/
theorem superopTrace_eq_hs_sum {d : Type*} [Fintype d] [DecidableEq d]
    (F : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) :
    superopTrace F =
      ∑ α : d, ∑ β : d, ((Matrix.single α β (1 : ℂ))ᴴ * F (Matrix.single α β 1)).trace := by
  rw [superopTrace_apply]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  rw [Matrix.conjTranspose_single, star_one, Matrix.trace]
  symm
  rw [Finset.sum_eq_single β]
  · simp [Matrix.diag_apply]
  · intro γ _ hγβ
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun δ _ ↦ ?_
    simp [hγβ.symm]
  · simp

private def sandwichMap {d : Type*} [Fintype d] (B C : Matrix d d ℂ) :
    Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ where
  toFun M := B * M * C
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

private lemma superopTrace_sandwichMap {d : Type*} [Fintype d] [DecidableEq d]
    (B C : Matrix d d ℂ) :
    superopTrace (sandwichMap B C) = B.trace * C.trace := by
  rw [superopTrace_apply, Matrix.trace, Matrix.trace, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  simp only [sandwichMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.diag_apply]
  rw [Matrix.mul_apply, Finset.sum_eq_single β]
  · simp [Matrix.mul_apply, Matrix.single_apply]
  · intro γ _ hγβ
    have h0 : (B * Matrix.single α β (1 : ℂ)) α γ = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun δ _ ↦ ?_
      simp [hγβ.symm]
    rw [h0, zero_mul]
  · simp

theorem superopTrace_id {d : Type*} [Fintype d] [DecidableEq d] :
    superopTrace (LinearMap.id : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) = (Fintype.card d : ℂ) ^ 2 := by
  have hid : (LinearMap.id : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ) = sandwichMap 1 1 := by
    ext1 M; simp [sandwichMap]
  rw [hid, superopTrace_sandwichMap, Matrix.trace_one, sq]

theorem superopTrace_akltLimitChannel : superopTrace akltLimitChannel = 1 := by
  rw [superopTrace_apply, Fin.sum_univ_two]
  simp [Fin.sum_univ_two, akltLimitChannel_apply, Matrix.trace_fin_two]
  norm_num

/-! ### 5. Finite-Volume AKLT MPS and Lemma 2.2 -/

/-- Length-`n` periodic AKLT matrix product state vector `|ψ_AKLT^(n)⟩` in the spin-1 basis
`Fin n → Fin 3` (Eq. (2)). -/
def akltMPS (n : ℕ) : (Fin n → Fin 3) → ℂ :=
  fun k ↦ (akltProd n k).trace

/-- Definitional evaluation of `akltMPS`. -/
@[simp, grind =]
theorem akltMPS_apply (n : ℕ) (k : Fin n → Fin 3) :
    akltMPS n k = (akltProd n k).trace := by rfl

/-- Finite-volume unnormalized AKLT expectation functional
`ω_n(Y) = ⟨ψ_AKLT^(n)|Y|ψ_AKLT^(n)⟩` on `Matrix (Fin n → Fin 3) (Fin n → Fin 3) ℂ`. -/
def akltFiniteExpectation (n : ℕ) :
    Matrix (Fin n → Fin 3) (Fin n → Fin 3) ℂ →ₗ[ℂ] ℂ where
  toFun Y := ∑ k : Fin n → Fin 3, ∑ l : Fin n → Fin 3, star (akltMPS n k) * Y k l * akltMPS n l
  map_add' Y₁ Y₂ := by
    simp only [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c Y := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- Evaluation of `akltFiniteExpectation`. -/
@[simp, grind =]
theorem akltFiniteExpectation_apply (n : ℕ)
    (Y : Matrix (Fin n → Fin 3) (Fin n → Fin 3) ℂ) :
    akltFiniteExpectation n Y =
      ∑ k : Fin n → Fin 3, ∑ l : Fin n → Fin 3, star (akltMPS n k) * Y k l * akltMPS n l := by
  rfl

/-- Expansion of `akltFiniteExpectation` on factorized tensors `Matrix.piKronecker Y`
(`AKLT_as_observation_of_HQMM.tex:258-263`). -/
theorem akltFiniteExpectation_piKronecker (n : ℕ)
    (Y : Fin n → Matrix (Fin 3) (Fin 3) ℂ) :
    akltFiniteExpectation n (Matrix.piKronecker Y) =
      ∑ k : Fin n → Fin 3, ∑ l : Fin n → Fin 3,
        (∏ m : Fin n, Y m (k m) (l m)) *
          (akltProd n k).trace * star (akltProd n l).trace := by
  rw [akltFiniteExpectation_apply]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.piKronecker_apply, akltMPS_apply, akltMPS_apply, star_trace_akltProd,
    star_trace_akltProd]
  ring

/-- Dual Kraus insertion superoperator `\widehat{Y}` associated with an `n`-site observable `Y`
(Eq. (6)). -/
def akltHatOp (n : ℕ) (Y : Matrix (Fin n → Fin 3) (Fin n → Fin 3) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun M :=
    ∑ k : Fin n → Fin 3, ∑ l : Fin n → Fin 3,
      Y k l • ((akltProd n k)ᴴ * M * akltProd n l)
  map_add' M₁ M₂ := by
    simp only [Matrix.mul_add, Matrix.add_mul, smul_add, Finset.sum_add_distrib]
  map_smul' c M := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ smul_comm _ _ _

/-- Evaluation of `akltHatOp`. -/
@[simp, grind =]
theorem akltHatOp_apply (n : ℕ) (Y : Matrix (Fin n → Fin 3) (Fin n → Fin 3) ℂ)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    akltHatOp n Y M =
      ∑ k : Fin n → Fin 3, ∑ l : Fin n → Fin 3,
        Y k l • ((akltProd n k)ᴴ * M * akltProd n l) := by
  rfl

/-- **Lemma 2.2(a), first identity (Eq. (7)):** for every `n`-site observable `Y`,
`⟨ψ_AKLT^(n)|Y|ψ_AKLT^(n)⟩ = Tr_so(\widehat{Y})`. -/
theorem akltFiniteExpectation_eq_superopTrace_akltHatOp (n : ℕ)
    (Y : Matrix (Fin n → Fin 3) (Fin n → Fin 3) ℂ) :
    akltFiniteExpectation n Y = superopTrace (akltHatOp n Y) := by
  have hhat :
      akltHatOp n Y =
        ∑ k : Fin n → Fin 3, ∑ l : Fin n → Fin 3,
          Y k l • sandwichMap ((akltProd n k)ᴴ) (akltProd n l) := by
    ext1 M
    simp [akltHatOp_apply, sandwichMap, LinearMap.sum_apply]
  rw [hhat, map_sum, akltFiniteExpectation_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, smul_eq_mul, superopTrace_sandwichMap, akltMPS_apply, akltMPS_apply,
    ← Matrix.trace_conjTranspose]
  ring

/-- **Lemma 2.2(a), identity observable:**
`\widehat{1^{⊗ n}} = Φ^n`, where `Φ = akltChannel` is the AKLT transfer channel. -/
@[simp]
theorem akltHatOp_one (n : ℕ) :
    akltHatOp n (1 : Matrix (Fin n → Fin 3) (Fin n → Fin 3) ℂ) = akltChannel ^ n := by
  induction n with
  | zero =>
    ext1 M
    simp [akltHatOp_apply]
  | succ n ih =>
    ext1 M
    have hdiag (k : Fin (n + 1) → Fin 3) :
        ∑ l : Fin (n + 1) → Fin 3,
          (1 : Matrix (Fin (n + 1) → Fin 3) (Fin (n + 1) → Fin 3) ℂ) k l •
            ((akltProd (n + 1) k)ᴴ * M * akltProd (n + 1) l) =
          (akltProd (n + 1) k)ᴴ * M * akltProd (n + 1) k := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hlk
        rw [Matrix.one_apply_ne hlk.symm, zero_smul]
      · simp
    rw [akltHatOp_apply]
    simp_rw [hdiag]
    rw [← (snocCfgEquiv (Fin 3) n).sum_comp, Fintype.sum_prod_type]
    dsimp only [snocCfgEquiv, Equiv.coe_fn_mk]
    rw [Finset.sum_comm, pow_succ']
    change _ = akltChannel ((akltChannel ^ n) M)
    rw [← ih, akltChannel_eq_dual_sum, akltHatOp_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hdiag_n (k : Fin n → Fin 3) :
        ∑ l : Fin n → Fin 3,
          (1 : Matrix (Fin n → Fin 3) (Fin n → Fin 3) ℂ) k l •
            ((akltProd n k)ᴴ * M * akltProd n l) =
          (akltProd n k)ᴴ * M * akltProd n k := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hlk
        rw [Matrix.one_apply_ne hlk.symm, zero_smul]
      · simp
    simp_rw [hdiag_n, akltProd_snoc, Matrix.conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by simp only [Matrix.mul_assoc]

/-- **Lemma 2.2(a), squared norm identity:**
`⟨ψ_AKLT^(n)|ψ_AKLT^(n)⟩ = Tr_so(Φ^n)`. -/
theorem akltFiniteExpectation_one_eq_superopTrace_pow (n : ℕ) :
    akltFiniteExpectation n 1 = superopTrace (akltChannel ^ n) := by
  rw [akltFiniteExpectation_eq_superopTrace_akltHatOp, akltHatOp_one]

/-- Exact closed formula `⟨ψ_AKLT^(n)|ψ_AKLT^(n)⟩ = 1 + 3 * (-1/3)^n`, showing that the finite
periodic AKLT states are not projectively consistent (`ω_1(1) = 0 ≠ 4/3 = ω_2(1)`). -/
theorem akltFiniteExpectation_one_eq (n : ℕ) :
    akltFiniteExpectation n 1 = 1 + 3 * (-(1 / 3 : ℂ)) ^ n := by
  have hpow :
      akltChannel ^ n =
        akltLimitChannel + ((-(1 / 3 : ℂ)) ^ n) • (LinearMap.id - akltLimitChannel) := by
    ext1 M
    simp [akltChannel_iterate_eq, akltLimitChannel_apply]
  rw [akltFiniteExpectation_one_eq_superopTrace_pow, hpow, map_add, map_smul, map_sub,
    superopTrace_akltLimitChannel, superopTrace_id]
  simp [smul_eq_mul]
  ring

/-- Non-projective consistency of the finite-volume periodic AKLT expectations
(`AKLT_as_observation_of_HQMM.tex:266`). -/
theorem akltFiniteExpectation_not_consistent :
    akltFiniteExpectation 2 (extendRightOne 1 1) ≠ akltFiniteExpectation 1 1 := by
  rw [map_one (extendRightOne 1), akltFiniteExpectation_one_eq, akltFiniteExpectation_one_eq]
  norm_num

/-- **Lemma 2.2(b), sharp contravariant composition (Appendix A line 1009):** for observables `Y` on
`n` sites and `Z` on the next `m` consecutive sites,
`\widehat{Y ⊗ Z} = \widehat{Z} ∘ \widehat{Y}`. -/
theorem akltHatOp_blockTensor (n m : ℕ)
    (Y : Matrix (Fin n → Fin 3) (Fin n → Fin 3) ℂ)
    (Z : Matrix (Fin m → Fin 3) (Fin m → Fin 3) ℂ) :
    akltHatOp (n + m) (blockTensor n m Y Z) = (akltHatOp m Z).comp (akltHatOp n Y) := by
  ext1 M
  rw [LinearMap.comp_apply, akltHatOp_apply, akltHatOp_apply, akltHatOp_apply]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    Finset.smul_sum, smul_smul]
  rw [← (appendCfgEquiv (Fin 3) n m).sum_comp, Fintype.sum_prod_type]
  simp_rw [← (appendCfgEquiv (Fin 3) n m).sum_comp, Fintype.sum_prod_type, appendCfgEquiv_apply,
    blockTensor_appendCfg, akltProd_appendCfg, Matrix.conjTranspose_mul]
  calc ∑ k, ∑ r, ∑ l, ∑ s,
        (Y k l * Z r s) • ((akltProd m r)ᴴ * (akltProd n k)ᴴ * M * (akltProd n l * akltProd m s))
      = ∑ r, ∑ k, ∑ s, ∑ l,
        (Z r s * Y k l) •
          ((akltProd m r)ᴴ * ((akltProd n k)ᴴ * M * akltProd n l) * akltProd m s) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
          rw [mul_comm (Y k l) (Z r s)]
          congr 1
          simp only [Matrix.mul_assoc]
    _ = ∑ r, ∑ s, ∑ k, ∑ l,
        (Z r s * Y k l) •
          ((akltProd m r)ᴴ * ((akltProd n k)ᴴ * M * akltProd n l) * akltProd m s) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_comm]

/-- Finite-chain transfer-operator identity (Eq. (11)):
`⟨ψ_AKLT^(m+n+p)| 1^{⊗ m} ⊗ Y ⊗ 1^{⊗ p} |ψ_AKLT^(m+n+p)⟩ = Tr_so(Φ^p ∘ \widehat{Y} ∘ Φ^m)`. -/
theorem akltFiniteExpectation_bulkEmbed (m n p : ℕ)
    (Y : Matrix (Fin n → Fin 3) (Fin n → Fin 3) ℂ) :
    akltFiniteExpectation (m + n + p) (bulkEmbed m n p Y) =
      superopTrace ((akltChannel ^ p).comp ((akltHatOp n Y).comp (akltChannel ^ m))) := by
  rw [akltFiniteExpectation_eq_superopTrace_akltHatOp, bulkEmbed_def, akltHatOp_blockTensor,
    akltHatOp_blockTensor, akltHatOp_one, akltHatOp_one]

/-! ### 6. Theorem 2.3: Infinite-Volume AKLT State -/

/-- Closed-form infinite-volume local AKLT expectation functional
(Eq. (10)):
`ω(Y) = (1/2) ∑_{k, l} Y_{k, l} Tr(A_{k_1} ⋯ A_{k_n} A_{l_n}ᴴ ⋯ A_{l_1}ᴴ)`. -/
def akltLocalState (n : ℕ) :
    Matrix (Fin n → Fin 3) (Fin n → Fin 3) ℂ →ₗ[ℂ] ℂ where
  toFun Y :=
    (1 / 2 : ℂ) *
      ∑ k : Fin n → Fin 3, ∑ l : Fin n → Fin 3,
        Y k l * (akltProd n k * (akltProd n l)ᴴ).trace
  map_add' Y₁ Y₂ := by
    simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' c Y := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

/-- Evaluation of `akltLocalState`. -/
@[simp, grind =]
theorem akltLocalState_apply (n : ℕ) (Y : Matrix (Fin n → Fin 3) (Fin n → Fin 3) ℂ) :
    akltLocalState n Y =
      (1 / 2 : ℂ) *
        ∑ k : Fin n → Fin 3, ∑ l : Fin n → Fin 3,
          Y k l * (akltProd n k * (akltProd n l)ᴴ).trace := by
  rfl

/-- Compact representation `ω(Y) = (1/2) Tr(\widehat{Y}(1_2))`
(`AKLT_as_observation_of_HQMM.tex:362`). -/
theorem akltLocalState_eq_half_trace_akltHatOp_one (n : ℕ)
    (Y : Matrix (Fin n → Fin 3) (Fin n → Fin 3) ℂ) :
    akltLocalState n Y = (1 / 2 : ℂ) * (akltHatOp n Y 1).trace := by
  rw [akltLocalState_apply, akltHatOp_apply, Matrix.trace_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.trace_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.trace_smul, smul_eq_mul, Matrix.mul_one, trace_akltProd_conjTranspose_mul_eq]

/-- Asymptotic superoperator-trace representation
`Tr_so(Φ_∞ ∘ \widehat{Y} ∘ Φ_∞) = akltLocalState n Y`
(`AKLT_as_observation_of_HQMM.tex:352-359`). -/
theorem superopTrace_akltLimitChannel_comp_akltHatOp (n : ℕ)
    (Y : Matrix (Fin n → Fin 3) (Fin n → Fin 3) ℂ) :
    superopTrace (akltLimitChannel.comp ((akltHatOp n Y).comp akltLimitChannel)) =
      akltLocalState n Y := by
  have hcomp :
      akltLimitChannel.comp ((akltHatOp n Y).comp akltLimitChannel) =
        (((1 / 2 : ℂ) * (akltHatOp n Y 1).trace)) • akltLimitChannel := by
    ext1 M
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, akltLimitChannel_apply, map_smul,
      smul_smul]
    congr 1
    ring
  rw [hcomp, map_smul, superopTrace_akltLimitChannel, smul_eq_mul, mul_one,
    akltLocalState_eq_half_trace_akltHatOp_one]

/-- Exact finite-size decomposition of `ω_{m+n+p}(1^{⊗ m} ⊗ Y ⊗ 1^{⊗ p})` around
`akltLocalState n Y`. -/
theorem akltFiniteExpectation_bulkEmbed_decomp (m n p : ℕ)
    (Y : Matrix (Fin n → Fin 3) (Fin n → Fin 3) ℂ) :
    let Δ := LinearMap.id - akltLimitChannel
    akltFiniteExpectation (m + n + p) (bulkEmbed m n p Y) =
      akltLocalState n Y +
        (-(1 / 3 : ℂ)) ^ m * superopTrace (akltLimitChannel.comp ((akltHatOp n Y).comp Δ)) +
        (-(1 / 3 : ℂ)) ^ p * superopTrace (Δ.comp ((akltHatOp n Y).comp akltLimitChannel)) +
        (-(1 / 3 : ℂ)) ^ (m + p) * superopTrace (Δ.comp ((akltHatOp n Y).comp Δ)) := by
  intro Δ
  have hpow (r : ℕ) : akltChannel ^ r = akltLimitChannel + ((-(1 / 3 : ℂ)) ^ r) • Δ := by
    ext1 M
    simp [Δ, akltChannel_iterate_eq, akltLimitChannel_apply]
  have hexpand :
      (akltChannel ^ p).comp ((akltHatOp n Y).comp (akltChannel ^ m)) =
        akltLimitChannel.comp ((akltHatOp n Y).comp akltLimitChannel) +
          ((-(1 / 3 : ℂ)) ^ m) • (akltLimitChannel.comp ((akltHatOp n Y).comp Δ)) +
          ((-(1 / 3 : ℂ)) ^ p) • (Δ.comp ((akltHatOp n Y).comp akltLimitChannel)) +
          ((-(1 / 3 : ℂ)) ^ (m + p)) • (Δ.comp ((akltHatOp n Y).comp Δ)) := by
    rw [hpow p, hpow m]
    ext1 M
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
      smul_add, smul_smul, pow_add]
    ring_nf
    abel
  rw [akltFiniteExpectation_bulkEmbed, hexpand, map_add, map_add, map_add,
    superopTrace_akltLimitChannel_comp_akltHatOp, map_smul, map_smul, map_smul]
  simp only [smul_eq_mul]

private lemma tendsto_neg_one_third_pow :
    Tendsto (fun k : ℕ ↦ (-(1 / 3 : ℂ)) ^ k) atTop (nhds 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm (k : ℕ) : ‖(-(1 / 3 : ℂ)) ^ k - 0‖ = (1 / 3 : ℝ) ^ k := by
    rw [sub_zero, norm_pow]
    have h1 : ‖(-(1 / 3 : ℂ))‖ = (1 / 3 : ℝ) := by norm_num
    rw [h1]
  simp_rw [hnorm]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)

/-- **Theorem 2.3, joint thermodynamic limit (Eq. (9)):** for every `n`-site observable `Y`,
the two-sided bulk expectation
`ω_{m+n+p}(1^{⊗ m} ⊗ Y ⊗ 1^{⊗ p})` converges to `akltLocalState n Y` along the product filter
`atTop ×ˢ atTop` on `ℕ × ℕ` (independently of how `m, p → ∞`). -/
theorem tendsto_akltFiniteExpectation_bulkEmbed (n : ℕ)
    (Y : Matrix (Fin n → Fin 3) (Fin n → Fin 3) ℂ) :
    Tendsto
      (fun mp : ℕ × ℕ ↦ akltFiniteExpectation (mp.1 + n + mp.2) (bulkEmbed mp.1 n mp.2 Y))
      (atTop ×ˢ atTop)
      (nhds (akltLocalState n Y)) := by
  let Δ := LinearMap.id - akltLimitChannel
  let c₁ : ℂ := superopTrace (akltLimitChannel.comp ((akltHatOp n Y).comp Δ))
  let c₂ : ℂ := superopTrace (Δ.comp ((akltHatOp n Y).comp akltLimitChannel))
  let c₃ : ℂ := superopTrace (Δ.comp ((akltHatOp n Y).comp Δ))
  have hfst : Tendsto (fun mp : ℕ × ℕ ↦ (-(1 / 3 : ℂ)) ^ mp.1) (atTop ×ˢ atTop) (nhds 0) :=
    tendsto_neg_one_third_pow.comp tendsto_fst
  have hsnd : Tendsto (fun mp : ℕ × ℕ ↦ (-(1 / 3 : ℂ)) ^ mp.2) (atTop ×ˢ atTop) (nhds 0) :=
    tendsto_neg_one_third_pow.comp tendsto_snd
  have hboth :
      Tendsto (fun mp : ℕ × ℕ ↦ (-(1 / 3 : ℂ)) ^ (mp.1 + mp.2)) (atTop ×ˢ atTop) (nhds 0) := by
    simp_rw [pow_add]
    simpa using hfst.mul hsnd
  have hsum :
      Tendsto
        (fun mp : ℕ × ℕ ↦
          akltLocalState n Y + (-(1 / 3 : ℂ)) ^ mp.1 * c₁ + (-(1 / 3 : ℂ)) ^ mp.2 * c₂ +
            (-(1 / 3 : ℂ)) ^ (mp.1 + mp.2) * c₃)
        (atTop ×ˢ atTop)
        (nhds (akltLocalState n Y + 0 * c₁ + 0 * c₂ + 0 * c₃)) :=
    (((tendsto_const_nhds.add (hfst.mul_const c₁)).add (hsnd.mul_const c₂)).add
      (hboth.mul_const c₃))
  have hfun :
      (fun mp : ℕ × ℕ ↦ akltFiniteExpectation (mp.1 + n + mp.2) (bulkEmbed mp.1 n mp.2 Y)) =
        fun mp : ℕ × ℕ ↦
          akltLocalState n Y + (-(1 / 3 : ℂ)) ^ mp.1 * c₁ + (-(1 / 3 : ℂ)) ^ mp.2 * c₂ +
            (-(1 / 3 : ℂ)) ^ (mp.1 + mp.2) * c₃ :=
    funext fun mp ↦ akltFiniteExpectation_bulkEmbed_decomp mp.1 n mp.2 Y
  have hlim : akltLocalState n Y + 0 * c₁ + 0 * c₂ + 0 * c₃ = akltLocalState n Y := by ring
  rw [hlim] at hsum
  rwa [hfun]

/-- Unitality of `akltLocalState` (`AKLT_as_observation_of_HQMM.tex:383-406`). -/
theorem akltLocalState_one (n : ℕ) : akltLocalState n 1 = 1 := by
  rw [akltLocalState_apply]
  have hdiag (k : Fin n → Fin 3) :
      ∑ l : Fin n → Fin 3,
        (1 : Matrix (Fin n → Fin 3) (Fin n → Fin 3) ℂ) k l *
          (akltProd n k * (akltProd n l)ᴴ).trace =
        (akltProd n k * (akltProd n k)ᴴ).trace := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hlk
      rw [Matrix.one_apply_ne hlk.symm, zero_mul]
    · simp
  simp_rw [hdiag, ← Matrix.trace_sum, sum_akltProd_mul_conjTranspose, Matrix.trace_one]
  norm_num

/-- Positivity of `akltLocalState` on positive semidefinite observables. -/
theorem akltLocalState_pos (n : ℕ)
    {Y : Matrix (Fin n → Fin 3) (Fin n → Fin 3) ℂ} (hY : Y.PosSemidef) :
    0 ≤ akltLocalState n Y := by
  rw [akltLocalState_eq_half_trace_akltHatOp_one]
  let W : Matrix (Fin 2) ((Fin n → Fin 3) × Fin 2) ℂ :=
    Matrix.of fun i p ↦ (akltProd n p.1)ᴴ i p.2
  have hhat_eq :
      akltHatOp n Y 1 = W * (Y ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * Wᴴ := by
    have hleft (i : Fin 2) (l : Fin n → Fin 3) (v : Fin 2) :
        (W * (Y ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) i (l, v) =
          ∑ k : Fin n → Fin 3, Y k l * (akltProd n k)ᴴ i v := by
      simp only [W, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.of_apply,
        Matrix.kroneckerMap_apply, Matrix.one_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single v]
      · simp [mul_comm]
      · intro u _ huv
        simp [huv]
      · simp
    have hW_adj (l : Fin n → Fin 3) (v j : Fin 2) : Wᴴ (l, v) j = akltProd n l v j := by
      simp [W]
    ext i j
    symm
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [hleft, hW_adj, Finset.sum_mul]
    rw [akltHatOp_apply]
    simp only [Matrix.mul_one, Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
    calc ∑ l, ∑ v, ∑ k, Y k l * (akltProd n k)ᴴ i v * akltProd n l v j
        = ∑ l, ∑ k, ∑ v, Y k l * ((akltProd n k)ᴴ i v * akltProd n l v j) := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun v _ ↦ mul_assoc _ _ _
      _ = ∑ k, ∑ l, Y k l * ∑ v, (akltProd n k)ᴴ i v * akltProd n l v j := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦
              (Finset.mul_sum _ _ _).symm
  have hpsd : (akltHatOp n Y 1).PosSemidef := by
    rw [hhat_eq]
    exact (hY.kronecker Matrix.PosSemidef.one).mul_mul_conjTranspose_same W
  have hhalf : (0 : ℂ) ≤ 1 / 2 := by simp
  exact mul_nonneg hhalf hpsd.trace_nonneg

/-! ### 7. Shift Embeddings, Projective Consistency, and Infinite-Volume C*-State -/

private def consCfgEquiv (α : Type*) (n : ℕ) : α × (Fin n → α) ≃ (Fin (n + 1) → α) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, f ∘ Fin.succ)
  left_inv p := by
    ext1
    · simp
    · ext i; simp
  right_inv f := by
    ext i
    cases i using Fin.cases <;> simp

/-- Injectivity of `extendRightOne n` for any nonempty site alphabet `α`. -/
theorem extendRightOne_injective {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] (n : ℕ) :
    Function.Injective (extendRightOne (α := α) n) := by
  rw [injective_iff_map_eq_zero]
  intro M hM
  obtain ⟨a₀⟩ := ‹Nonempty α›
  ext σ τ
  have happ := congr_fun₂ hM (Fin.snoc σ a₀) (Fin.snoc τ a₀)
  rw [extendRightOne_apply, Matrix.zero_apply] at happ
  have hcast_σ : Fin.snoc σ a₀ ∘ Fin.castSucc = σ := by ext i; simp
  have hcast_τ : Fin.snoc τ a₀ ∘ Fin.castSucc = τ := by ext i; simp
  rw [hcast_σ, hcast_τ, Fin.snoc_last, Fin.snoc_last, Matrix.one_apply_eq a₀, mul_one] at happ
  exact happ

/-- Unital `⋆`-algebra left-shift embedding `Y ↦ 1 ⊗ Y` of the `n`-site algebra into the
`(n + 1)`-site algebra by inserting `1` at site `0`. -/
def extendLeftOne {α : Type*} [Fintype α] [DecidableEq α] (n : ℕ) :
    Matrix (Fin n → α) (Fin n → α) ℂ →⋆ₐ[ℂ] Matrix (Fin (n + 1) → α) (Fin (n + 1) → α) ℂ where
  toFun M := ((1 : Matrix α α ℂ) ⊗ₖ M).submatrix (consCfgEquiv α n).symm (consCfgEquiv α n).symm
  map_one' := by
    rw [Matrix.one_kronecker_one]
    exact Matrix.submatrix_one_equiv (consCfgEquiv α n).symm
  map_mul' M N := by
    calc (((1 : Matrix α α ℂ) ⊗ₖ (M * N)).submatrix
            (consCfgEquiv α n).symm (consCfgEquiv α n).symm)
        = ((((1 : Matrix α α ℂ) * 1) ⊗ₖ (M * N)).submatrix
            (consCfgEquiv α n).symm (consCfgEquiv α n).symm) := by rw [Matrix.one_mul]
      _ = ((((1 : Matrix α α ℂ) ⊗ₖ M) * ((1 : Matrix α α ℂ) ⊗ₖ N)).submatrix
            (consCfgEquiv α n).symm (consCfgEquiv α n).symm) := by rw [Matrix.mul_kronecker_mul]
      _ = _ := (Matrix.submatrix_mul_equiv _ _ _ (consCfgEquiv α n).symm _).symm
  map_zero' := by ext σ τ; simp
  map_add' M N := by ext σ τ; simp [Matrix.kronecker_add]
  commutes' c := by
    ext σ τ
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.submatrix_apply, Matrix.smul_apply]
    rw [Matrix.kronecker_smul, Matrix.one_kronecker_one, Matrix.smul_apply]
    congr 1
    exact congr_fun₂ (Matrix.submatrix_one_equiv (consCfgEquiv α n).symm) σ τ
  map_star' M := by
    rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix,
      Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

/-- Entrywise evaluation of `extendLeftOne`. -/
@[simp, grind =]
theorem extendLeftOne_apply {α : Type*} [Fintype α] [DecidableEq α] (n : ℕ)
    (M : Matrix (Fin n → α) (Fin n → α) ℂ) (σ τ : Fin (n + 1) → α) :
    extendLeftOne n M σ τ =
      (1 : Matrix α α ℂ) (σ 0) (τ 0) * M (σ ∘ Fin.succ) (τ ∘ Fin.succ) := by
  rfl

/-- Injectivity of `extendLeftOne n` for any nonempty site alphabet `α`. -/
theorem extendLeftOne_injective {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] (n : ℕ) :
    Function.Injective (extendLeftOne (α := α) n) := by
  rw [injective_iff_map_eq_zero]
  intro M hM
  obtain ⟨a₀⟩ := ‹Nonempty α›
  ext σ τ
  have happ := congr_fun₂ hM (Fin.cons a₀ σ) (Fin.cons a₀ τ)
  rw [extendLeftOne_apply, Matrix.zero_apply] at happ
  have htail_σ : Fin.cons a₀ σ ∘ Fin.succ = σ := by ext i; simp
  have htail_τ : Fin.cons a₀ τ ∘ Fin.succ = τ := by ext i; simp
  rw [Fin.cons_zero, Fin.cons_zero, Matrix.one_apply_eq a₀, one_mul, htail_σ, htail_τ] at happ
  exact happ

/-- Commutation of left-shift `extendLeftOne` and right-extension `extendRightOne`:
`1 ⊗ (M ⊗ 1) = (1 ⊗ M) ⊗ 1`. -/
theorem extendLeftOne_comp_extendRightOne {α : Type*} [Fintype α] [DecidableEq α] (n : ℕ) :
    (extendLeftOne (α := α) (n + 1)).comp (extendRightOne n) =
      (extendRightOne (n + 1)).comp (extendLeftOne n) := by
  ext M σ τ
  simp only [StarAlgHom.comp_apply, extendLeftOne_apply, extendRightOne_apply]
  have h0 (f : Fin (n + 2) → α) : (f ∘ Fin.castSucc) 0 = f 0 := rfl
  have hlast (f : Fin (n + 2) → α) : (f ∘ Fin.succ) (Fin.last n) = f (Fin.last (n + 1)) := rfl
  have hmid (f : Fin (n + 2) → α) :
      (f ∘ Fin.succ) ∘ Fin.castSucc = (f ∘ Fin.castSucc) ∘ Fin.succ := by
    ext i
    simp
  rw [h0 σ, h0 τ, hlast σ, hlast τ, hmid σ, hmid τ, mul_assoc]

/-- Right projective consistency of `akltLocalState`: `ω(Y ⊗ 1) = ω(Y)`. -/
theorem akltLocalState_extendRightOne (n : ℕ)
    (Y : Matrix (Fin n → Fin 3) (Fin n → Fin 3) ℂ) :
    akltLocalState (n + 1) (extendRightOne n Y) = akltLocalState n Y := by
  rw [akltLocalState_apply, akltLocalState_apply]
  congr 1
  rw [← (snocCfgEquiv (Fin 3) n).sum_comp, Fintype.sum_prod_type]
  simp_rw [← (snocCfgEquiv (Fin 3) n).sum_comp, Fintype.sum_prod_type]
  dsimp only [snocCfgEquiv, Equiv.coe_fn_mk]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcast (f : Fin n → Fin 3) (x : Fin 3) : Fin.snoc f x ∘ Fin.castSucc = f := by
    ext i; simp
  have hlast (f : Fin n → Fin 3) (x : Fin 3) :
      Fin.snoc (α := fun _ ↦ Fin 3) f x (Fin.last n) = x := by simp
  have hinner (x : Fin 3) (l : Fin n → Fin 3) :
      ∑ y : Fin 3,
        extendRightOne n Y (Fin.snoc k x) (Fin.snoc l y) *
          (akltProd (n + 1) (Fin.snoc k x) * (akltProd (n + 1) (Fin.snoc l y))ᴴ).trace =
        Y k l * (akltProd n k * (akltA x * (akltA x)ᴴ) * (akltProd n l)ᴴ).trace := by
    rw [Finset.sum_eq_single x]
    · rw [extendRightOne_apply, hcast, hcast, hlast, hlast, Matrix.one_apply_eq x, mul_one,
        akltProd_snoc, akltProd_snoc, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    · intro y _ hyx
      rw [extendRightOne_apply, hlast, hlast, Matrix.one_apply_ne hyx.symm, mul_zero, zero_mul]
    · simp
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp_rw [hinner, ← Finset.mul_sum, ← Matrix.trace_sum, ← Matrix.sum_mul, ← Matrix.mul_sum,
    sum_akltA_mul_conjTranspose, Matrix.mul_one]

/-- Left-shift (translation) invariance of `akltLocalState`: `ω(1 ⊗ Y) = ω(Y)`. -/
theorem akltLocalState_extendLeftOne (n : ℕ)
    (Y : Matrix (Fin n → Fin 3) (Fin n → Fin 3) ℂ) :
    akltLocalState (n + 1) (extendLeftOne n Y) = akltLocalState n Y := by
  rw [akltLocalState_apply, akltLocalState_apply]
  congr 1
  rw [← (consCfgEquiv (Fin 3) n).sum_comp, Fintype.sum_prod_type]
  simp_rw [← (consCfgEquiv (Fin 3) n).sum_comp, Fintype.sum_prod_type]
  dsimp only [consCfgEquiv, Equiv.coe_fn_mk]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have htail (x : Fin 3) (f : Fin n → Fin 3) : Fin.cons x f ∘ Fin.succ = f := by
    ext i; simp
  have hinner (x : Fin 3) (l : Fin n → Fin 3) :
      ∑ y : Fin 3,
        extendLeftOne n Y (Fin.cons x k) (Fin.cons y l) *
          (akltProd (n + 1) (Fin.cons x k) * (akltProd (n + 1) (Fin.cons y l))ᴴ).trace =
        Y k l * (((akltA x)ᴴ * akltA x) * (akltProd n k * (akltProd n l)ᴴ)).trace := by
    rw [Finset.sum_eq_single x]
    · rw [extendLeftOne_apply, Fin.cons_zero, Fin.cons_zero, htail, htail,
        Matrix.one_apply_eq x, one_mul, akltProd_cons, akltProd_cons, Matrix.conjTranspose_mul]
      congr 1
      calc (akltA x * akltProd n k * ((akltProd n l)ᴴ * (akltA x)ᴴ)).trace
          = ((akltA x * (akltProd n k * (akltProd n l)ᴴ)) * (akltA x)ᴴ).trace := by
              simp only [Matrix.mul_assoc]
        _ = ((akltA x)ᴴ * (akltA x * (akltProd n k * (akltProd n l)ᴴ))).trace :=
              Matrix.trace_mul_comm _ _
        _ = (((akltA x)ᴴ * akltA x) * (akltProd n k * (akltProd n l)ᴴ)).trace := by
              rw [Matrix.mul_assoc]
    · intro y _ hyx
      rw [extendLeftOne_apply, Fin.cons_zero, Fin.cons_zero, Matrix.one_apply_ne hyx.symm,
        zero_mul, zero_mul]
    · simp
  have hswap :
      ∑ x : Fin 3, ∑ y : Fin 3, ∑ l : Fin n → Fin 3,
          extendLeftOne n Y (Fin.cons x k) (Fin.cons y l) *
            (akltProd (n + 1) (Fin.cons x k) * (akltProd (n + 1) (Fin.cons y l))ᴴ).trace =
        ∑ l : Fin n → Fin 3, ∑ x : Fin 3, ∑ y : Fin 3,
          extendLeftOne n Y (Fin.cons x k) (Fin.cons y l) *
            (akltProd (n + 1) (Fin.cons x k) * (akltProd (n + 1) (Fin.cons y l))ᴴ).trace := by
    calc ∑ x : Fin 3, ∑ y : Fin 3, ∑ l : Fin n → Fin 3, _
        = ∑ x : Fin 3, ∑ l : Fin n → Fin 3, ∑ y : Fin 3, _ :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ l : Fin n → Fin 3, ∑ x : Fin 3, ∑ y : Fin 3, _ := Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp_rw [hinner, ← Finset.mul_sum, ← Matrix.trace_sum, ← Matrix.sum_mul,
    sum_akltA_conjTranspose_mul, Matrix.one_mul]

/-- Finite-dimensional C*-algebra of `I × I` complex matrices equipped with its operator-norm
`CStarAlgebra`, spectral `PartialOrder`, and `StarOrderedRing` instances. -/
def SpinLocalAlgebra (I : Type*) : Type _ := CStarMatrix I I ℂ

instance (I : Type*) [Fintype I] [DecidableEq I] : CStarAlgebra (SpinLocalAlgebra I) :=
  inferInstanceAs (CStarAlgebra (CStarMatrix I I ℂ))

instance (I : Type*) [Fintype I] : PartialOrder (SpinLocalAlgebra I) :=
  inferInstanceAs (PartialOrder (CStarMatrix I I ℂ))

instance (I : Type*) [Fintype I] [DecidableEq I] : StarOrderedRing (SpinLocalAlgebra I) :=
  inferInstanceAs (StarOrderedRing (CStarMatrix I I ℂ))

/-- Canonical unital `⋆`-algebra equivalence `Matrix I I ℂ ≃⋆ₐ[ℂ] SpinLocalAlgebra I`. -/
def SpinLocalAlgebra.ofMatrix {I : Type*} [Fintype I] [DecidableEq I] :
    Matrix I I ℂ ≃⋆ₐ[ℂ] SpinLocalAlgebra I :=
  CStarMatrix.ofMatrixStarAlgEquiv (n := I) (A := ℂ)

/-- Canonical continuous linear equivalence `Matrix I I ℂ ≃L[ℂ] SpinLocalAlgebra I`. -/
def SpinLocalAlgebra.ofMatrixL {I : Type*} [Fintype I] [DecidableEq I] :
    Matrix I I ℂ ≃L[ℂ] SpinLocalAlgebra I :=
  CStarMatrix.ofMatrixL (m := I) (n := I) (A := ℂ)

theorem SpinLocalAlgebra.ofMatrixL_symm_apply {I : Type*} [Fintype I] [DecidableEq I]
    (M : SpinLocalAlgebra I) :
    SpinLocalAlgebra.ofMatrixL.symm M = SpinLocalAlgebra.ofMatrix.symm M := by
  rfl

/-- Nonnegativity in `SpinLocalAlgebra I` coincides with matrix positive semidefiniteness. -/
theorem SpinLocalAlgebra.nonneg_iff_posSemidef {I : Type*} [Fintype I] [DecidableEq I]
    {M : SpinLocalAlgebra I} :
    0 ≤ M ↔ (SpinLocalAlgebra.ofMatrix.symm M).PosSemidef := by
  exact CStarMatrix.nonneg_iff_posSemidef

attribute [irreducible] SpinLocalAlgebra

/-- Right-extension `M ↦ M ⊗ 1` lifted to `SpinLocalAlgebra (Fin n → α)`. -/
def cstarExtendRightOne {α : Type*} [Fintype α] [DecidableEq α] (n : ℕ) :
    SpinLocalAlgebra (Fin n → α) →⋆ₐ[ℂ] SpinLocalAlgebra (Fin (n + 1) → α) :=
  ((SpinLocalAlgebra.ofMatrix (I := Fin (n + 1) → α)).toStarAlgHom.comp
    (extendRightOne n)).comp
    (SpinLocalAlgebra.ofMatrix (I := Fin n → α)).symm.toStarAlgHom

@[simp]
theorem cstarExtendRightOne_ofMatrix {α : Type*} [Fintype α] [DecidableEq α] (n : ℕ)
    (M : Matrix (Fin n → α) (Fin n → α) ℂ) :
    cstarExtendRightOne n (SpinLocalAlgebra.ofMatrix M) =
      SpinLocalAlgebra.ofMatrix (extendRightOne n M) := by
  simp [cstarExtendRightOne]

@[simp]
theorem ofMatrix_symm_cstarExtendRightOne {α : Type*} [Fintype α] [DecidableEq α] (n : ℕ)
    (M : SpinLocalAlgebra (Fin n → α)) :
    SpinLocalAlgebra.ofMatrix.symm (cstarExtendRightOne n M) =
      extendRightOne n (SpinLocalAlgebra.ofMatrix.symm M) := by
  simp [cstarExtendRightOne]

theorem cstarExtendRightOne_injective {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (n : ℕ) : Function.Injective (cstarExtendRightOne (α := α) n) := by
  exact ((EquivLike.injective SpinLocalAlgebra.ofMatrix).comp (extendRightOne_injective n)).comp
    (EquivLike.injective SpinLocalAlgebra.ofMatrix.symm)

/-- Left-shift `M ↦ 1 ⊗ M` lifted to `SpinLocalAlgebra (Fin n → α)`. -/
def cstarExtendLeftOne {α : Type*} [Fintype α] [DecidableEq α] (n : ℕ) :
    SpinLocalAlgebra (Fin n → α) →⋆ₐ[ℂ] SpinLocalAlgebra (Fin (n + 1) → α) :=
  ((SpinLocalAlgebra.ofMatrix (I := Fin (n + 1) → α)).toStarAlgHom.comp
    (extendLeftOne n)).comp
    (SpinLocalAlgebra.ofMatrix (I := Fin n → α)).symm.toStarAlgHom

@[simp]
theorem cstarExtendLeftOne_ofMatrix {α : Type*} [Fintype α] [DecidableEq α] (n : ℕ)
    (M : Matrix (Fin n → α) (Fin n → α) ℂ) :
    cstarExtendLeftOne n (SpinLocalAlgebra.ofMatrix M) =
      SpinLocalAlgebra.ofMatrix (extendLeftOne n M) := by
  simp [cstarExtendLeftOne]

@[simp]
theorem ofMatrix_symm_cstarExtendLeftOne {α : Type*} [Fintype α] [DecidableEq α] (n : ℕ)
    (M : SpinLocalAlgebra (Fin n → α)) :
    SpinLocalAlgebra.ofMatrix.symm (cstarExtendLeftOne n M) =
      extendLeftOne n (SpinLocalAlgebra.ofMatrix.symm M) := by
  simp [cstarExtendLeftOne]

theorem cstarExtendLeftOne_comp_cstarExtendRightOne {α : Type*} [Fintype α] [DecidableEq α]
    (n : ℕ) :
    (cstarExtendLeftOne (α := α) (n + 1)).comp (cstarExtendRightOne (α := α) n) =
      (cstarExtendRightOne (α := α) (n + 1)).comp (cstarExtendLeftOne (α := α) n) := by
  ext M
  apply EquivLike.injective SpinLocalAlgebra.ofMatrix.symm
  simp only [StarAlgHom.comp_apply, ofMatrix_symm_cstarExtendLeftOne,
    ofMatrix_symm_cstarExtendRightOne]
  rw [← StarAlgHom.comp_apply, extendLeftOne_comp_extendRightOne, StarAlgHom.comp_apply]

/-- Canonical promotion of a `ℂ`-linear functional on `Matrix I I ℂ` to
`WeakDual ℂ (SpinLocalAlgebra I)`. -/
def matrixToWeakDual {I : Type*} [Fintype I] [DecidableEq I]
    (φ : Matrix I I ℂ →ₗ[ℂ] ℂ) : WeakDual ℂ (SpinLocalAlgebra I) :=
  StrongDual.toWeakDual
    (φ.toContinuousLinearMap.comp
      (SpinLocalAlgebra.ofMatrixL (I := I)).symm.toContinuousLinearMap)

@[simp, grind =]
theorem matrixToWeakDual_apply {I : Type*} [Fintype I] [DecidableEq I]
    (φ : Matrix I I ℂ →ₗ[ℂ] ℂ) (M : SpinLocalAlgebra I) :
    matrixToWeakDual φ M = φ (SpinLocalAlgebra.ofMatrix.symm M) := by
  change φ (SpinLocalAlgebra.ofMatrixL.symm M) = _
  rw [SpinLocalAlgebra.ofMatrixL_symm_apply]

/-- Any positive unital `ℂ`-linear functional on `Matrix I I ℂ` defines a C*-algebra state in
`TauCeti.stateSpace (SpinLocalAlgebra I)`. -/
theorem matrixToWeakDual_mem_stateSpace {I : Type*} [Fintype I] [DecidableEq I]
    {φ : Matrix I I ℂ →ₗ[ℂ] ℂ}
    (hpos : ∀ M : Matrix I I ℂ, M.PosSemidef → 0 ≤ φ M)
    (hone : φ 1 = 1) :
    matrixToWeakDual φ ∈ TauCeti.stateSpace (SpinLocalAlgebra I) := by
  rw [TauCeti.mem_stateSpace_iff_map_one]
  refine ⟨fun M hM ↦ ?_, ?_⟩
  · rw [matrixToWeakDual_apply]
    exact hpos _ (SpinLocalAlgebra.nonneg_iff_posSemidef.mp hM)
  · rw [matrixToWeakDual_apply, map_one]
    exact hone

/-- Finite-volume `n`-site local AKLT state in `WeakDual ℂ (SpinLocalAlgebra (Fin n → Fin 3))`. -/
def akltLocalWeakState (n : ℕ) : WeakDual ℂ (SpinLocalAlgebra (Fin n → Fin 3)) :=
  matrixToWeakDual (akltLocalState n)

@[simp]
theorem akltLocalWeakState_apply (n : ℕ)
    (Y : SpinLocalAlgebra (Fin n → Fin 3)) :
    akltLocalWeakState n Y = akltLocalState n (SpinLocalAlgebra.ofMatrix.symm Y) :=
  matrixToWeakDual_apply (akltLocalState n) Y

/-- `akltLocalWeakState n` belongs to `TauCeti.stateSpace`. -/
theorem akltLocalWeakState_mem_stateSpace (n : ℕ) :
    akltLocalWeakState n ∈ TauCeti.stateSpace (SpinLocalAlgebra (Fin n → Fin 3)) := by
  exact matrixToWeakDual_mem_stateSpace (fun _ hY ↦ akltLocalState_pos n hY) (akltLocalState_one n)

/-- **Theorem 2.3, unique quasi-local C*-state extension:**
on any C*-algebra inductive limit `(A_inf, j)` of the spin-1 local C*-algebras
`n ↦ SpinLocalAlgebra (Fin n → Fin 3)` along `cstarExtendRightOne`, there exists a unique state
`ω ∈ TauCeti.stateSpace A_inf` extending `akltLocalState`. -/
theorem existsUnique_akltInfiniteState
    {A_inf : Type*} [CStarAlgebra A_inf] [PartialOrder A_inf] [StarOrderedRing A_inf]
    (j : ∀ n, SpinLocalAlgebra (Fin n → Fin 3) →⋆ₐ[ℂ] A_inf)
    (hj_inj : ∀ n, Function.Injective (j n))
    (hj_compat : ∀ n, (j (n + 1)).comp (cstarExtendRightOne n) = j n)
    (hdense : Dense (⋃ n, Set.range (j n))) :
    ∃! ω : WeakDual ℂ A_inf,
      ω ∈ TauCeti.stateSpace A_inf ∧
        ∀ n (Y : SpinLocalAlgebra (Fin n → Fin 3)),
          ω (j n Y) = akltLocalWeakState n Y := by
  refine CStarAlgebra.existsUnique_state_of_compatible cstarExtendRightOne j hj_inj hj_compat
    hdense akltLocalWeakState akltLocalWeakState_mem_stateSpace fun n Y ↦ ?_
  rw [akltLocalWeakState_apply, akltLocalWeakState_apply, ofMatrix_symm_cstarExtendRightOne,
    akltLocalState_extendRightOne]

/-- Unique lattice right-shift unital `⋆`-endomorphism `τ_inf : A_inf →⋆ₐ[ℂ] A_inf` on any
C*-inductive limit `(A_inf, j)` of `n ↦ SpinLocalAlgebra (Fin n → α)`. -/
theorem existsUnique_spinShiftEndo
    {α : Type*} [Fintype α] [DecidableEq α]
    {A_inf : Type*} [CStarAlgebra A_inf] [PartialOrder A_inf] [StarOrderedRing A_inf]
    (j : ∀ n, SpinLocalAlgebra (Fin n → α) →⋆ₐ[ℂ] A_inf)
    (hj_inj : ∀ n, Function.Injective (j n))
    (hj_compat : ∀ n, (j (n + 1)).comp (cstarExtendRightOne n) = j n)
    (hdense : Dense (⋃ n, Set.range (j n))) :
    ∃! τ_inf : A_inf →⋆ₐ[ℂ] A_inf,
      ∀ n (Y : SpinLocalAlgebra (Fin n → α)),
        τ_inf (j n Y) = j (n + 1) (cstarExtendLeftOne n Y) := by
  exact CStarAlgebra.existsUnique_inductiveLimitEndo cstarExtendRightOne j hj_inj hj_compat hdense
    cstarExtendLeftOne cstarExtendLeftOne_comp_cstarExtendRightOne

/-- **Theorem 2.3, translation invariance:** the
infinite-volume AKLT state `ω` on `A_inf` is invariant under the lattice shift endomorphism
`τ_inf` (`TauCeti.pullbackFunctional A_inf τ_inf ω = ω`, i.e. `∀ x, ω (τ_inf x) = ω x`). -/
theorem akltInfiniteState_shift_invariant
    {A_inf : Type*} [CStarAlgebra A_inf] [PartialOrder A_inf] [StarOrderedRing A_inf]
    (j : ∀ n, SpinLocalAlgebra (Fin n → Fin 3) →⋆ₐ[ℂ] A_inf)
    (hdense : Dense (⋃ n, Set.range (j n)))
    {ω : WeakDual ℂ A_inf}
    (hω : ∀ n (Y : SpinLocalAlgebra (Fin n → Fin 3)),
      ω (j n Y) = akltLocalWeakState n Y)
    {τ_inf : A_inf →⋆ₐ[ℂ] A_inf}
    (hτ : ∀ n (Y : SpinLocalAlgebra (Fin n → Fin 3)),
      τ_inf (j n Y) = j (n + 1) (cstarExtendLeftOne n Y)) :
    TauCeti.pullbackFunctional A_inf τ_inf ω = ω := by
  refine CStarAlgebra.state_eq_of_inductiveLimit_eq j hdense fun n Y ↦ ?_
  rw [TauCeti.pullbackFunctional_apply, hτ n Y, hω (n + 1), hω n Y, akltLocalWeakState_apply,
    akltLocalWeakState_apply, ofMatrix_symm_cstarExtendLeftOne, akltLocalState_extendLeftOne]

/-! ### 8. C*-Finitely Correlated State Representation (Eq. (12), Eq. (13)) -/

/-- Repaired FCS transition expectation `\mathbb{E} : B_H ⊗ B_O → B_H` given on `X ⊗ Y` by
`∑ k, ∑ k', ⟨k|Y|k'⟩ A_kᴴ X A_{k'}` (repairing the transposed matrix-element typo `⟨k'|Y|k⟩` in
Eq. (12) so that `\mathbb{E}` is completely positive as claimed at
`AKLT_as_observation_of_HQMM.tex:431`; see `README.md#formalization-notes` and
`ErrataCounterexamples.lean`). -/
def akltFCSTransition :
    Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  krausEmissionMap (fun k : Fin 3 ↦ (akltA k)ᴴ)

/-- Definitional expansion of `akltFCSTransition`. -/
theorem akltFCSTransition_def :
    akltFCSTransition = krausEmissionMap (fun k : Fin 3 ↦ (akltA k)ᴴ) := by rfl

/-- Entrywise Kraus formula for `akltFCSTransition`. -/
theorem akltFCSTransition_apply (M : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℂ) :
    akltFCSTransition M =
      ∑ k : Fin 3, ∑ k' : Fin 3, (akltA k)ᴴ * M.submatrix (·, k) (·, k') * akltA k' := by
  rw [akltFCSTransition_def, krausEmissionMap_apply]
  simp only [Matrix.conjTranspose_conjTranspose]

/-- Evaluation of `akltFCSTransition` on `X ⊗ₖ Y` (repaired Eq. (12)). -/
@[simp]
theorem akltFCSTransition_kron (X : Matrix (Fin 2) (Fin 2) ℂ) (Y : Matrix (Fin 3) (Fin 3) ℂ) :
    akltFCSTransition (X ⊗ₖ Y) =
      ∑ k : Fin 3, ∑ k' : Fin 3, Y k k' • ((akltA k)ᴴ * X * akltA k') := by
  rw [akltFCSTransition_def, krausEmissionMap_kron]
  simp only [Matrix.conjTranspose_conjTranspose]

/-- Complete positivity and unitality of `akltFCSTransition`
(`AKLT_as_observation_of_HQMM.tex:431-438`). -/
theorem isTransitionExpectation_akltFCSTransition :
    IsTransitionExpectation akltFCSTransition := by
  refine isTransitionExpectation_krausEmissionMap ?_
  simp only [Matrix.conjTranspose_conjTranspose, sum_akltA_conjTranspose_mul]

/-- Complete positivity of `akltFCSTransition` (`AKLT_as_observation_of_HQMM.tex:431`). -/
theorem isCompletelyPositiveMap_akltFCSTransition :
    Matrix.IsCompletelyPositiveMap akltFCSTransition :=
  isTransitionExpectation_akltFCSTransition.isCompletelyPositiveMap

/-- Unitality `\mathbb{E}(1_2 ⊗ 1_3) = 1_2` (`AKLT_as_observation_of_HQMM.tex:433-438`). -/
@[simp]
theorem akltFCSTransition_one : akltFCSTransition 1 = 1 :=
  isTransitionExpectation_akltFCSTransition.map_one

/-- Local FCS observable slice map `\mathbb{E}_Y(X) = \mathbb{E}(X ⊗ Y)`
(`AKLT_as_observation_of_HQMM.tex:441-446`). -/
def akltFCSSlice (Y : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun X := akltFCSTransition (X ⊗ₖ Y)
  map_add' X₁ X₂ := by rw [Matrix.add_kronecker, map_add]
  map_smul' c X := by rw [Matrix.smul_kronecker, map_smul, RingHom.id_apply]

@[simp]
theorem akltFCSSlice_apply (Y : Matrix (Fin 3) (Fin 3) ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    akltFCSSlice Y X = ∑ k : Fin 3, ∑ k' : Fin 3, Y k k' • ((akltA k)ᴴ * X * akltA k') :=
  akltFCSTransition_kron X Y

/-- `\mathbb{E}_{1_3} = Φ* = Φ` (`AKLT_as_observation_of_HQMM.tex:447`). -/
@[simp]
theorem akltFCSSlice_one : akltFCSSlice 1 = akltChannel := by
  ext1 X
  rw [akltFCSSlice_apply, akltChannel_eq_dual_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_eq_single k]
  · simp
  · intro k' _ hk'
    rw [Matrix.one_apply_ne hk'.symm, zero_smul]
  · simp

private def spinFlipSymplectic : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; -1, 0]

private lemma spinFlipSymplectic_mul_neg :
    spinFlipSymplectic * (-spinFlipSymplectic) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spinFlipSymplectic, Matrix.mul_apply, Fin.sum_univ_two]

private lemma neg_mul_spinFlipSymplectic :
    (-spinFlipSymplectic) * spinFlipSymplectic = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spinFlipSymplectic, Matrix.mul_apply, Fin.sum_univ_two]

private lemma spinFlip_conj_akltA (x : Fin 3) :
    spinFlipSymplectic * akltA x * (-spinFlipSymplectic) = -(akltA x)ᴴ := by
  fin_cases x
  · change spinFlipSymplectic * akltA 0 * (-spinFlipSymplectic) = -(akltA 0)ᴴ
    rw [akltA_conjTranspose_zero, neg_neg, akltA_zero_eq, akltA_two_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [spinFlipSymplectic, Matrix.mul_apply, Fin.sum_univ_two]
  · change spinFlipSymplectic * akltA 1 * (-spinFlipSymplectic) = -(akltA 1)ᴴ
    rw [akltA_conjTranspose_one, akltA_one_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [spinFlipSymplectic, Matrix.mul_apply, Fin.sum_univ_two]
  · change spinFlipSymplectic * akltA 2 * (-spinFlipSymplectic) = -(akltA 2)ᴴ
    rw [akltA_conjTranspose_two, neg_neg, akltA_two_eq, akltA_zero_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [spinFlipSymplectic, Matrix.mul_apply, Fin.sum_univ_two]

private lemma spinFlip_conj_akltA_conjTranspose (x : Fin 3) :
    spinFlipSymplectic * (akltA x)ᴴ * (-spinFlipSymplectic) = -akltA x := by
  fin_cases x
  · change spinFlipSymplectic * (akltA 0)ᴴ * (-spinFlipSymplectic) = -akltA 0
    rw [akltA_conjTranspose_zero, akltA_two_eq, akltA_zero_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [spinFlipSymplectic, Matrix.mul_apply, Fin.sum_univ_two]
  · change spinFlipSymplectic * (akltA 1)ᴴ * (-spinFlipSymplectic) = -akltA 1
    rw [akltA_conjTranspose_one, akltA_one_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [spinFlipSymplectic, Matrix.mul_apply, Fin.sum_univ_two]
  · change spinFlipSymplectic * (akltA 2)ᴴ * (-spinFlipSymplectic) = -akltA 2
    rw [akltA_conjTranspose_two, akltA_zero_eq, akltA_two_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [spinFlipSymplectic, Matrix.mul_apply, Fin.sum_univ_two]

private lemma fcs_foldr_term_eq (m : ℕ) (Y : Fin (m + 1) → Matrix (Fin 3) (Fin 3) ℂ)
    (k₀ l₀ : Fin 3) :
    Y 0 k₀ l₀ •
        (akltA k₀ *
          (∑ k : Fin m → Fin 3, ∑ l : Fin m → Fin 3,
            (∏ i : Fin m, Y i.succ (k i) (l i)) • (akltProd m k * (akltProd m l)ᴴ)) *
          (akltA l₀)ᴴ) =
      ∑ k' : Fin m → Fin 3, ∑ l' : Fin m → Fin 3,
        (∏ i : Fin (m + 1),
            Y i (Fin.cons (α := fun _ ↦ Fin 3) k₀ k' i)
              (Fin.cons (α := fun _ ↦ Fin 3) l₀ l' i)) •
          (akltProd (m + 1) (Fin.cons k₀ k') * (akltProd (m + 1) (Fin.cons l₀ l'))ᴴ) := by
  rw [Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k' _ ↦ ?_
  rw [Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l' _ ↦ ?_
  rw [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_zero, akltProd_cons, akltProd_cons,
    Matrix.conjTranspose_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  have htail_prod :
      (∏ i : Fin m,
          Y i.succ (Fin.cons (α := fun _ ↦ Fin 3) k₀ k' i.succ)
            (Fin.cons (α := fun _ ↦ Fin 3) l₀ l' i.succ)) =
        ∏ i : Fin m, Y i.succ (k' i) (l' i) := by
    simp
  rw [htail_prod]
  congr 1
  simp only [Matrix.mul_assoc]

private lemma spinFlip_conj_fcs_foldr :
    ∀ (m : ℕ) (Y : Fin m → Matrix (Fin 3) (Fin 3) ℂ),
      spinFlipSymplectic * (Fin.foldr m (fun i X ↦ akltFCSSlice (Y i) X) 1) *
          (-spinFlipSymplectic) =
        ∑ k : Fin m → Fin 3, ∑ l : Fin m → Fin 3,
          (∏ i : Fin m, Y i (k i) (l i)) • (akltProd m k * (akltProd m l)ᴴ)
  | 0, Y => by
      rw [Fin.foldr_zero, Matrix.mul_one, spinFlipSymplectic_mul_neg]
      simp
  | m + 1, Y => by
      rw [Fin.foldr_succ, akltFCSSlice_apply, Matrix.mul_sum, Matrix.sum_mul]
      set M₀ := Fin.foldr m (fun i X ↦ akltFCSSlice (Y i.succ) X) 1
      have hM₀ :
          spinFlipSymplectic * M₀ * (-spinFlipSymplectic) =
            ∑ k : Fin m → Fin 3, ∑ l : Fin m → Fin 3,
              (∏ i : Fin m, Y i.succ (k i) (l i)) • (akltProd m k * (akltProd m l)ᴴ) :=
        spinFlip_conj_fcs_foldr m (Y ∘ Fin.succ)
      have hterm (k₀ l₀ : Fin 3) :
          spinFlipSymplectic * (Y 0 k₀ l₀ • ((akltA k₀)ᴴ * M₀ * akltA l₀)) *
              (-spinFlipSymplectic) =
            Y 0 k₀ l₀ •
              (akltA k₀ * (spinFlipSymplectic * M₀ * (-spinFlipSymplectic)) * (akltA l₀)ᴴ) := by
        rw [Matrix.mul_smul, Matrix.smul_mul]
        congr 1
        calc spinFlipSymplectic * ((akltA k₀)ᴴ * M₀ * akltA l₀) * (-spinFlipSymplectic)
            = (spinFlipSymplectic * (akltA k₀)ᴴ * (-spinFlipSymplectic)) *
                (spinFlipSymplectic * M₀ * (-spinFlipSymplectic)) *
                (spinFlipSymplectic * akltA l₀ * (-spinFlipSymplectic)) := by
                  simp only [Matrix.mul_assoc]
                  rw [← Matrix.mul_assoc (-spinFlipSymplectic) spinFlipSymplectic,
                    neg_mul_spinFlipSymplectic, Matrix.one_mul,
                    ← Matrix.mul_assoc (-spinFlipSymplectic) spinFlipSymplectic,
                    neg_mul_spinFlipSymplectic, Matrix.one_mul]
          _ = (-akltA k₀) * (spinFlipSymplectic * M₀ * (-spinFlipSymplectic)) * -(akltA l₀)ᴴ := by
                rw [spinFlip_conj_akltA_conjTranspose, spinFlip_conj_akltA]
          _ = akltA k₀ * (spinFlipSymplectic * M₀ * (-spinFlipSymplectic)) * (akltA l₀)ᴴ := by
                simp
      have hsum_step (k₀ : Fin 3) :
          spinFlipSymplectic * (∑ l₀ : Fin 3, Y 0 k₀ l₀ • ((akltA k₀)ᴴ * M₀ * akltA l₀)) *
              (-spinFlipSymplectic) =
            ∑ l₀ : Fin 3,
              Y 0 k₀ l₀ •
                (akltA k₀ *
                  (∑ k : Fin m → Fin 3, ∑ l : Fin m → Fin 3,
                    (∏ i : Fin m, Y i.succ (k i) (l i)) • (akltProd m k * (akltProd m l)ᴴ)) *
                  (akltA l₀)ᴴ) := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun l₀ _ ↦ ?_
        rw [hterm k₀ l₀, hM₀]
      simp_rw [hsum_step, fcs_foldr_term_eq]
      symm
      rw [← (consCfgEquiv (Fin 3) m).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k₀ _ ↦ ?_
      simp_rw [← (consCfgEquiv (Fin 3) m).sum_comp, Fintype.sum_prod_type]
      dsimp only [consCfgEquiv, Equiv.coe_fn_mk]
      exact Finset.sum_comm

/-- **Normalized C*-finitely correlated state formula (Eq. (13) with
normalized trace `(1/2) Tr`):** for every `m : ℕ` and factorized observable
`Y_0 ⊗ ⋯ ⊗ Y_{m-1}`, `ω_AKLT(Y_0 ⊗ ⋯ ⊗ Y_{m-1}) = (1/2) Tr(E_{Y_0} ∘ ⋯ ∘ E_{Y_{m-1}}(1_2))`. -/
theorem akltLocalState_piKronecker_eq_fcs (m : ℕ) (Y : Fin m → Matrix (Fin 3) (Fin 3) ℂ) :
    akltLocalState m (Matrix.piKronecker Y) =
      (1 / 2 : ℂ) * (Fin.foldr m (fun i X ↦ akltFCSSlice (Y i) X) 1).trace := by
  let F := Fin.foldr m (fun i X ↦ akltFCSSlice (Y i) X) 1
  have htr : F.trace = (spinFlipSymplectic * F * (-spinFlipSymplectic)).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, neg_mul_spinFlipSymplectic, Matrix.one_mul]
  rw [htr, spinFlip_conj_fcs_foldr, Matrix.trace_sum, akltLocalState_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.trace_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.trace_smul, smul_eq_mul, Matrix.piKronecker_apply]

end Papers.arxiv_2605_24431
