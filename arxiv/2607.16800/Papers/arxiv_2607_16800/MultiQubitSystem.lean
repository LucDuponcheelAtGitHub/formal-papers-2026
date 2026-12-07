module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Athanasios Hadjidimoulas, Tirthak Patel,
   Anastasios Kyrillidis, "Identity-Paired Progressive Depth Training: When Trainability
   Persists Beyond Expressibility", arXiv:2607.16800 (v2), https://arxiv.org/abs/2607.16800.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.LinearAlgebra.QuantumInformation.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2607_16800.SingleQubitGates

/-!
# Multi-Qubit Hilbert Space, Cyclic CNOT Rings, Rotation Layers, and VQE Energy

This module formalizes the $n$-qubit Hilbert space, $n$-fold Kronecker products, right-to-left
cyclic CNOT rings and their exact inverses, parallel single-qubit rotation layers covering
$\mathrm{SU}(2)^{\otimes n}$, and the VQE Rayleigh–Ritz variational principle from Sections 2
and 3.3 of Hadjidimoulas, Patel, and Kyrillidis, *Identity-Paired Progressive Depth Training: When
Trainability Persists Beyond Expressibility* (`arXiv:2607.16800v2`).

## Main declarations

* `Papers.arxiv_2607_16800.NQuBitState`, `Papers.arxiv_2607_16800.NQuBitMatrix`,
  `Papers.arxiv_2607_16800.tensorProdMat`, `Papers.arxiv_2607_16800.tensorProdMat_mul`,
  `Papers.arxiv_2607_16800.tensorProdState`, `Papers.arxiv_2607_16800.ketZero`:
  $n$-qubit states and matrices, $n$-fold Kronecker product and mixed-product property, product
  states, and all-zeros initial state $|0^n\rangle$.
* `Papers.arxiv_2607_16800.cnotGate`, `Papers.arxiv_2607_16800.cnotRing`,
  `Papers.arxiv_2607_16800.cnotRingRev`, `Papers.arxiv_2607_16800.cnotRing_mul_cnotRingRev`,
  `Papers.arxiv_2607_16800.cnotRingRev_mul_cnotRing`:
  two-qubit CNOT gates, right-to-left cyclic CNOT ring $\mathbf{U}_{\mathrm{ent}}$ and reverse
  ring $\mathbf{U}_{\mathrm{ent}}^-1$, and exact two-sided cancellation.
* `Papers.arxiv_2607_16800.LayerParams`, `Papers.arxiv_2607_16800.rotFwdLayer`,
  `Papers.arxiv_2607_16800.rotInvLayer`, `Papers.arxiv_2607_16800.rotFwdLayer_mul_rotInvLayer`,
  `Papers.arxiv_2607_16800.localSU2Subgroup`,
  `Papers.arxiv_2607_16800.range_rotFwdLayer_eq_localSU2Subgroup`,
  `Papers.arxiv_2607_16800.range_rotInvLayer_eq_localSU2Subgroup`:
  parallel $n$-qubit forward and inverse rotation layers, mutual inversion, and surjectivity onto
  $\mathrm{SU}(2)^{\otimes n}$.
* `Papers.arxiv_2607_16800.vqeStateEnergy`, `Papers.arxiv_2607_16800.vqeEnergy`,
  `Papers.arxiv_2607_16800.expectationValue_toEuclideanLin_eq_sum_eigenvalues`,
  `Papers.arxiv_2607_16800.le_vqeEnergy_of_isHermitian`:
  VQE objective functional, Hermitian eigenbasis spectral expansion, and Rayleigh–Ritz bounds.

## Source correspondence

Read against `IP-PDT_new.tex` (`arXiv:2607.16800v2`):

* Section 2 $n$-qubit system, tensor products, CNOT ring, rotation layers, VQE energy:
  `tensorProdMat_mul`, `cnotRing`, `cnotRingRev`, `cnotRing_mul_cnotRingRev`,
  `cnotRingRev_mul_cnotRing`, `rotFwdLayer`, `rotInvLayer`,
  `expectationValue_toEuclideanLin_eq_sum_eigenvalues`, `le_vqeEnergy_of_isHermitian`.
* Section 3.3 Proposition 3.3:
  `rotFwdLayer_mul_rotInvLayer`, `rotInvLayer_mul_rotFwdLayer`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2607_16800

/-! ### 1. $n$-Qubit States, Tensor Products, and Computational Basis -/

/-- The $n$-qubit Hilbert space $\mathcal{H} = (\mathbb{C}^2)^{\otimes n} \cong
\ell^2(\mathrm{Fin}\,n \to \mathrm{Fin}\,2, \mathbb{C})$. -/
abbrev NQuBitState (n : ℕ) : Type := EuclideanSpace ℂ (Fin n → Fin 2)

/-- The algebra of $2^n \times 2^n$ complex matrices indexed by `Fin n → Fin 2`. -/
abbrev NQuBitMatrix (n : ℕ) : Type := Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ

/-- The $n$-fold Kronecker product $\bigotimes_{q=0}^{n-1} U_q$ of single-qubit $2 \times 2$
matrices $U : \mathrm{Fin}\,n \to \mathrm{Mat}_{2 \times 2}(\mathbb{C})$. -/
noncomputable def tensorProdMat {n : ℕ} (U : Fin n → Matrix (Fin 2) (Fin 2) ℂ) : NQuBitMatrix n :=
  Matrix.of (fun x y ↦ ∏ i : Fin n, U i (x i) (y i))

@[simp] lemma tensorProdMat_apply {n : ℕ} (U : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (x y : Fin n → Fin 2) :
    tensorProdMat U x y = ∏ i : Fin n, U i (x i) (y i) := rfl

@[simp] lemma tensorProdMat_one (n : ℕ) :
    tensorProdMat (fun _ : Fin n ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext x y; simp only [tensorProdMat_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · simp only [h, ↓reduceIte]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Mixed-product property of $n$-fold tensor products:
$(\bigotimes_{q} \mathbf{A}_q)(\bigotimes_{q} \mathbf{B}_q)
  = \bigotimes_{q} (\mathbf{A}_q \mathbf{B}_q)$. -/
theorem tensorProdMat_mul {n : ℕ} (A B : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    tensorProdMat A * tensorProdMat B = tensorProdMat (fun i ↦ A i * B i) := by
  ext x z; simp only [Matrix.mul_apply, tensorProdMat_apply]; rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun y _ ↦ Finset.prod_mul_distrib.symm

/-- Conjugate transposition distributes over $n$-fold tensor products. -/
lemma tensorProdMat_conjTranspose {n : ℕ} (U : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    (tensorProdMat U).conjTranspose = tensorProdMat (fun i ↦ (U i).conjTranspose) := by
  ext x y; simp [Matrix.conjTranspose_apply]

/-- The $n$-fold tensor product of unitary $2 \times 2$ matrices is unitary on `NQuBitState n`. -/
lemma tensorProdMat_mem_unitaryGroup {n : ℕ} {U : Fin n → Matrix (Fin 2) (Fin 2) ℂ}
    (hU : ∀ i, U i ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    tensorProdMat U ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change tensorProdMat U * (tensorProdMat U).conjTranspose = 1
  rw [tensorProdMat_conjTranspose, tensorProdMat_mul]
  have h1 : (fun i ↦ U i * (U i).conjTranspose) = fun _ ↦ 1 :=
    funext fun i ↦ Matrix.mem_unitaryGroup_iff.mp (hU i)
  rw [h1, tensorProdMat_one]

/-- The $n$-fold tensor product state $\bigotimes_{q=0}^{n-1} |v_q\rangle \in \mathcal{H}$ built
from single-qubit vectors $v : \mathrm{Fin}\,n \to \ell^2(\mathrm{Fin}\,2, \mathbb{C})$. -/
noncomputable def tensorProdState {n : ℕ} (v : Fin n → EuclideanSpace ℂ (Fin 2)) : NQuBitState n :=
  WithLp.toLp 2 (fun x : Fin n → Fin 2 ↦ ∏ q : Fin n, (v q).ofLp (x q))

@[simp] lemma tensorProdState_apply {n : ℕ} (v : Fin n → EuclideanSpace ℂ (Fin 2))
    (x : Fin n → Fin 2) :
    (tensorProdState v).ofLp x = ∏ q : Fin n, (v q).ofLp (x q) := rfl

/-- Squared Euclidean norm of a product state equals the product of single-qubit squared norms. -/
lemma norm_tensorProdState_sq {n : ℕ} (v : Fin n → EuclideanSpace ℂ (Fin 2)) :
    ‖tensorProdState v‖ ^ 2 = ∏ q : Fin n, ‖v q‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp_rw [EuclideanSpace.norm_sq_eq, tensorProdState_apply, norm_prod]
  symm
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.prod_pow Finset.univ 2 _

/-- A product of normalized single-qubit states is normalized. -/
lemma isNormalizedState_tensorProdState {n : ℕ} {v : Fin n → EuclideanSpace ℂ (Fin 2)}
    (hv : ∀ q, QuantumInformation.IsNormalizedState (v q)) :
    QuantumInformation.IsNormalizedState (tensorProdState v) := by
  rw [QuantumInformation.isNormalizedState_iff]
  have hsq : ‖tensorProdState v‖ ^ 2 = 1 := by
    rw [norm_tensorProdState_sq]
    exact Finset.prod_eq_one fun q _ ↦ (hv q).norm_sq_eq_one
  nlinarith [norm_nonneg (tensorProdState v)]

/-- The all-zeros $n$-qubit initial state $|0^n\rangle \in \mathcal{H}$. -/
noncomputable def ketZero (n : ℕ) : NQuBitState n :=
  EuclideanSpace.single (0 : Fin n → Fin 2) 1

/-- The all-zeros state $|0^n\rangle$ has unit norm (`QuantumInformation.IsNormalizedState`). -/
lemma isNormalizedState_ketZero (n : ℕ) :
    QuantumInformation.IsNormalizedState (ketZero n) := by simp [ketZero]

/-- Factorization of $|0^n\rangle$ as $|0\rangle^{\otimes n}$. -/
lemma ketZero_eq_tensorProdState (n : ℕ) :
    ketZero n = tensorProdState (fun _ : Fin n ↦ EuclideanSpace.single (0 : Fin 2) 1) := by
  ext x
  rw [tensorProdState_apply]
  by_cases hx : x = 0
  · subst hx; simp [ketZero]
  · obtain ⟨q, hq⟩ := Function.ne_iff.mp hx
    have h0 : (ketZero n).ofLp x = 0 := by simp [ketZero, hx]
    have hq' : x q ≠ 0 := by simpa using hq
    have hq0 : (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)).ofLp (x q) = 0 := by simp [hq']
    rw [h0, Finset.prod_eq_zero (Finset.mem_univ q) hq0]

/-- Action of a $2^n \times 2^n$ matrix $U$ on an $n$-qubit state vector $\psi$ via
`Matrix.toEuclideanLin`. -/
noncomputable def applyMat {n : ℕ} (U : NQuBitMatrix n) (ψ : NQuBitState n) : NQuBitState n :=
  Matrix.toEuclideanLin U ψ

@[simp] lemma applyMat_one {n : ℕ} (ψ : NQuBitState n) :
    applyMat (1 : NQuBitMatrix n) ψ = ψ := by simp [applyMat]

/-- Matrix multiplication corresponds to composition of `applyMat`:
$(U V)|\psi\rangle = U(V|\psi\rangle)$. -/
lemma applyMat_mul {n : ℕ} (U V : NQuBitMatrix n) (ψ : NQuBitState n) :
    applyMat (U * V) ψ = applyMat U (applyMat V ψ) := by
  ext x; simp [applyMat, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- Wire-by-wire action of `tensorProdMat U` on `tensorProdState v`. -/
lemma applyMat_tensorProdMat_tensorProdState {n : ℕ}
    (U : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (v : Fin n → EuclideanSpace ℂ (Fin 2)) :
    applyMat (tensorProdMat U) (tensorProdState v) =
      tensorProdState (fun q ↦ Matrix.toEuclideanLin (U q) (v q)) := by
  ext x
  simp only [applyMat, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, tensorProdMat_apply,
    tensorProdState_apply]
  symm
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun y _ ↦ Finset.prod_mul_distrib

/-- Applying a unitary matrix $U \in \mathrm{U}(2^n)$ preserves the inner product on
`NQuBitState n`. -/
lemma inner_applyMat_of_mem_unitaryGroup {n : ℕ} {U : NQuBitMatrix n}
    (hU : U ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ) (ψ φ : NQuBitState n) :
    ⟪applyMat U ψ, applyMat U φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  have hstar : U.conjTranspose * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  simp only [applyMat, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply,
    Matrix.star_mulVec]
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hstar, Matrix.vecMul_one,
    dotProduct_comm]

/-- Applying a unitary matrix $U \in \mathrm{U}(2^n)$ preserves the norm of any $n$-qubit state. -/
lemma norm_applyMat_of_mem_unitaryGroup {n : ℕ} {U : NQuBitMatrix n}
    (hU : U ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ) (ψ : NQuBitState n) :
    ‖applyMat U ψ‖ = ‖ψ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ),
    inner_applyMat_of_mem_unitaryGroup hU]

/-- Applying a unitary matrix $U \in \mathrm{U}(2^n)$ to a normalized state yields a normalized
state. -/
lemma isNormalizedState_applyMat_of_mem_unitaryGroup {n : ℕ} {U : NQuBitMatrix n}
    (hU : U ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ) {ψ : NQuBitState n}
    (hψ : QuantumInformation.IsNormalizedState ψ) :
    QuantumInformation.IsNormalizedState (applyMat U ψ) := by
  rw [QuantumInformation.isNormalizedState_iff, norm_applyMat_of_mem_unitaryGroup hU]; exact hψ

/-! ### 2. Permutation Matrices, CNOT Gates, and Cyclic CNOT Ring -/

/-- The permutation matrix $P_\sigma \in \mathrm{Mat}_{\alpha \times \alpha}(\mathbb{C})$
associated to $\sigma \in \mathrm{Perm}(\alpha)$, with entries
$(P_\sigma)_{x, y} = \delta_{x, \sigma(y)}$. -/
def permMatrix {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) : Matrix α α ℂ :=
  Matrix.of (fun x y ↦ if x = σ y then 1 else 0)

@[simp] lemma permMatrix_apply {α : Type*} [DecidableEq α]
    (σ : Equiv.Perm α) (x y : α) :
    permMatrix σ x y = if x = σ y then 1 else 0 := rfl

@[simp] lemma permMatrix_one {α : Type*} [DecidableEq α] :
    permMatrix (1 : Equiv.Perm α) = 1 := rfl

/-- Functoriality of `permMatrix`: $P_\sigma P_\tau = P_{\sigma \tau}$. -/
lemma permMatrix_mul {α : Type*} [Fintype α] [DecidableEq α] (σ τ : Equiv.Perm α) :
    permMatrix σ * permMatrix τ = permMatrix (σ * τ) := by
  ext x z; simp [Matrix.mul_apply, permMatrix_apply, mul_ite]; rfl

/-- The conjugate transpose of $P_\sigma$ is $P_{\sigma^{-1}}$. -/
lemma permMatrix_conjTranspose {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) :
    (permMatrix σ).conjTranspose = permMatrix σ⁻¹ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, permMatrix_apply, apply_ite star, star_one, star_zero]
  have h : (y = σ x) ↔ (x = σ⁻¹ y) := by
    rw [eq_comm, Equiv.Perm.inv_def, ← Equiv.eq_symm_apply, eq_comm]
  simp [h]

@[simp] lemma permMatrix_mul_inv {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    permMatrix σ * permMatrix σ⁻¹ = 1 := by
  rw [permMatrix_mul, mul_inv_cancel, permMatrix_one]

@[simp] lemma permMatrix_inv_mul {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    permMatrix σ⁻¹ * permMatrix σ = 1 := by
  rw [permMatrix_mul, inv_mul_cancel, permMatrix_one]

/-- Every permutation matrix $P_\sigma$ is unitary. -/
lemma permMatrix_mem_unitary {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    permMatrix σ ∈ Matrix.unitaryGroup α ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change permMatrix σ * (permMatrix σ).conjTranspose = 1
  rw [permMatrix_conjTranspose, permMatrix_mul_inv]

/-- Coordinate evaluation of `applyMat (permMatrix σ)` on an $n$-qubit state vector. -/
@[simp] lemma applyMat_permMatrix_apply {n : ℕ} (σ : Equiv.Perm (Fin n → Fin 2))
    (ψ : NQuBitState n) (x : Fin n → Fin 2) :
    (applyMat (permMatrix σ) ψ).ofLp x = ψ.ofLp (σ⁻¹ x) := by
  simp only [applyMat, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, permMatrix_apply]
  have h : ∀ y, (if x = σ y then (1 : ℂ) else 0) * ψ.ofLp y =
      if y = σ⁻¹ x then ψ.ofLp y else 0 := fun y ↦ by
    have heq : (x = σ y) ↔ (y = σ⁻¹ x) := by
      rw [eq_comm, Equiv.Perm.inv_def, ← Equiv.eq_symm_apply, eq_comm]
    by_cases hy : y = σ⁻¹ x <;> simp [heq, hy]
  simp_rw [h]
  simp

private lemma fin_two_add_add_cancel (a b : Fin 2) : a + b + b = a := by
  fin_cases a <;> fin_cases b <;> rfl

/-- Computational-basis bitstring map of a CNOT gate with control $c$ and target $t$:
$|x\rangle \mapsto |x[t \mapsto x_t \oplus x_c]\rangle$. -/
def cnotFun {n : ℕ} (c t : Fin n) (x : Fin n → Fin 2) : Fin n → Fin 2 :=
  Function.update x t (x t + x c)

/-- When $c \ne t$, `cnotFun c t` is an involution on $n$-qubit computational-basis bitstrings. -/
lemma cnotFun_involutive {n : ℕ} (c t : Fin n) (hct : c ≠ t) :
    Function.Involutive (cnotFun c t) := by
  intro x; dsimp [cnotFun]
  rw [Function.update_of_ne hct, Function.update_self, Function.update_idem,
    fin_two_add_add_cancel, Function.update_eq_self]

/-- The computational-basis permutation induced by $\mathrm{CNOT}_{c \to t}$ for $c \ne t$. -/
def cnotPerm {n : ℕ} (c t : Fin n) (hct : c ≠ t) : Equiv.Perm (Fin n → Fin 2) where
  toFun := cnotFun c t
  invFun := cnotFun c t
  left_inv := cnotFun_involutive c t hct
  right_inv := cnotFun_involutive c t hct

@[simp] lemma cnotPerm_inv {n : ℕ} (c t : Fin n) (hct : c ≠ t) :
    (cnotPerm c t hct)⁻¹ = cnotPerm c t hct := rfl

@[simp] lemma cnotPerm_mul_self {n : ℕ} (c t : Fin n) (hct : c ≠ t) :
    cnotPerm c t hct * cnotPerm c t hct = 1 := by
  nth_rw 2 [← cnotPerm_inv c t hct]; exact mul_inv_cancel (cnotPerm c t hct)

/-- The $n$-qubit controlled-NOT gate matrix $\mathrm{CNOT}_{c \to t} \in \mathrm{NQuBitMatrix}(n)$
with control qubit $c$ and target qubit $t$ ($c \ne t$). -/
def cnotGate {n : ℕ} (c t : Fin n) (hct : c ≠ t) : NQuBitMatrix n :=
  permMatrix (cnotPerm c t hct)

@[simp] lemma cnotGate_mul_self {n : ℕ} (c t : Fin n) (hct : c ≠ t) :
    cnotGate c t hct * cnotGate c t hct = 1 := by
  dsimp [cnotGate]; rw [permMatrix_mul, cnotPerm_mul_self, permMatrix_one]

@[simp] lemma cnotGate_conjTranspose {n : ℕ} (c t : Fin n) (hct : c ≠ t) :
    (cnotGate c t hct).conjTranspose = cnotGate c t hct := by
  dsimp [cnotGate]; rw [permMatrix_conjTranspose, cnotPerm_inv]

/-- Every CNOT gate is Hermitian. -/
lemma cnotGate_isHermitian {n : ℕ} (c t : Fin n) (hct : c ≠ t) :
    (cnotGate c t hct).IsHermitian :=
  cnotGate_conjTranspose c t hct

/-- Every CNOT gate is unitary: $\mathrm{CNOT}_{c \to t} \in \mathrm{U}(2^n)$. -/
lemma cnotGate_mem_unitaryGroup {n : ℕ} (c t : Fin n) (hct : c ≠ t) :
    cnotGate c t hct ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ :=
  permMatrix_mem_unitary (cnotPerm c t hct)

/-- For $n \ge 2$ and qubit index $q \in \mathrm{Fin}\,n$, the cyclic successor qubit
$(q + 1) \bmod n \in \mathrm{Fin}\,n$. -/
def nextQubit {n : ℕ} (hn : 2 ≤ n) (q : Fin n) : Fin n :=
  ⟨(q.val + 1) % n, Nat.mod_lt _ (by omega)⟩

/-- For $n \ge 2$, every qubit $q \in \mathrm{Fin}\,n$ is distinct from its cyclic successor. -/
lemma q_ne_nextQubit {n : ℕ} (hn : 2 ≤ n) (q : Fin n) : q ≠ nextQubit hn q := by
  intro h
  have hval : q.val = (q.val + 1) % n := congr_arg Fin.val h
  have hlt : q.val < n := q.isLt
  by_cases h1 : q.val + 1 < n
  · rw [Nat.mod_eq_of_lt h1] at hval; omega
  · have h2 : q.val + 1 = n := by omega
    rw [h2, Nat.mod_self] at hval; omega

/-- Time-ordered list of CNOT gates in the $n$-qubit cyclic ring for $n \ge 2$, ordered from
leftmost (last applied, $q = n - 1$) to rightmost (first applied, $q = 0$). -/
def cnotRingList {n : ℕ} (hn : 2 ≤ n) : List (NQuBitMatrix n) :=
  (List.finRange n).reverse.map
    (fun q : Fin n ↦ cnotGate q (nextQubit hn q) (q_ne_nextQubit hn q))

private lemma list_prod_mul_reverse_prod {R : Type*} [Monoid R] (L : List R)
    (hL : ∀ x ∈ L, x * x = 1) :
    L.prod * L.reverse.prod = 1 := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.prod_cons, List.reverse_cons, List.prod_append, List.prod_nil, mul_one]
    have hhd : hd * hd = 1 := hL hd List.mem_cons_self
    have htl : tl.prod * tl.reverse.prod = 1 :=
      ih (fun x hx ↦ hL x (List.mem_cons_of_mem hd hx))
    calc
      hd * tl.prod * (tl.reverse.prod * hd)
        = hd * (tl.prod * tl.reverse.prod) * hd := by simp only [mul_assoc]
      _ = hd * hd := by rw [htl, mul_one]
      _ = 1 := hhd

private lemma list_reverse_prod_mul_prod {R : Type*} [Monoid R] (L : List R)
    (hL : ∀ x ∈ L, x * x = 1) :
    L.reverse.prod * L.prod = 1 := by
  have hrev : ∀ x ∈ L.reverse, x * x = 1 := fun x hx ↦ hL x (List.mem_reverse.mp hx)
  simpa using list_prod_mul_reverse_prod L.reverse hrev

private lemma list_prod_conjTranspose {n : ℕ} (L : List (NQuBitMatrix n))
    (hL : ∀ M ∈ L, M.conjTranspose = M) :
    (L.prod).conjTranspose = L.reverse.prod := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.prod_cons, Matrix.conjTranspose_mul, List.reverse_cons, List.prod_append,
      List.prod_nil, mul_one]
    rw [ih (fun M hM ↦ hL M (List.mem_cons_of_mem hd hM)), hL hd List.mem_cons_self]

/-- The forward cyclic CNOT ring $\mathbf{U}_{\mathrm{ent}}$: for $n \ge 2$, the time-ordered
product $\mathrm{CNOT}_{(n-1)\to 0} \cdots \mathrm{CNOT}_{0\to 1}$ in which $\mathrm{CNOT}_{0\to 1}$
is rightmost (applied first) and $\mathrm{CNOT}_{(n-1)\to 0}$ is leftmost (applied last); for
$n < 2$, the identity matrix $1$. -/
def cnotRing (n : ℕ) : NQuBitMatrix n :=
  if hn : 2 ≤ n then (cnotRingList hn).prod else 1

/-- The reverse cyclic CNOT ring $\mathbf{U}_{\mathrm{ent}}^{-1}$: for $n \ge 2$, the reversed
product $\mathrm{CNOT}_{0\to 1} \cdots \mathrm{CNOT}_{(n-1)\to 0}$; for $n < 2$, $1$. -/
def cnotRingRev (n : ℕ) : NQuBitMatrix n :=
  if hn : 2 ≤ n then (cnotRingList hn).reverse.prod else 1

/-- Forward–reverse CNOT ring cancellation:
$\mathbf{U}_{\mathrm{ent}}\mathbf{U}_{\mathrm{ent}}^{-1} = \mathbf{I}_{2^n}$. -/
@[simp] theorem cnotRing_mul_cnotRingRev (n : ℕ) : cnotRing n * cnotRingRev n = 1 := by
  dsimp [cnotRing, cnotRingRev]; split_ifs with hn
  · apply list_prod_mul_reverse_prod
    intro M hM; simp only [cnotRingList, List.mem_map] at hM
    obtain ⟨q, _, rfl⟩ := hM; exact cnotGate_mul_self _ _ _
  · exact mul_one 1

/-- Reverse–forward CNOT ring cancellation:
$\mathbf{U}_{\mathrm{ent}}^{-1}\mathbf{U}_{\mathrm{ent}} = \mathbf{I}_{2^n}$. -/
@[simp] theorem cnotRingRev_mul_cnotRing (n : ℕ) : cnotRingRev n * cnotRing n = 1 := by
  dsimp [cnotRing, cnotRingRev]; split_ifs with hn
  · apply list_reverse_prod_mul_prod
    intro M hM; simp only [cnotRingList, List.mem_map] at hM
    obtain ⟨q, _, rfl⟩ := hM; exact cnotGate_mul_self _ _ _
  · exact mul_one 1

/-- The reverse CNOT ring is the conjugate transpose of the forward CNOT ring:
$\mathbf{U}_{\mathrm{ent}}^{-1} = \mathbf{U}_{\mathrm{ent}}^\dagger$. -/
theorem cnotRingRev_eq_conjTranspose (n : ℕ) : cnotRingRev n = (cnotRing n).conjTranspose := by
  dsimp [cnotRing, cnotRingRev]; split_ifs with hn
  · refine (list_prod_conjTranspose (cnotRingList hn) ?_).symm
    intro M hM; simp only [cnotRingList, List.mem_map] at hM
    obtain ⟨q, _, rfl⟩ := hM; exact cnotGate_conjTranspose _ _ _
  · exact Matrix.conjTranspose_one.symm

/-- The forward CNOT ring $\mathbf{U}_{\mathrm{ent}}$ is unitary. -/
lemma cnotRing_mem_unitaryGroup (n : ℕ) :
    cnotRing n ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change cnotRing n * (cnotRing n).conjTranspose = 1
  rw [← cnotRingRev_eq_conjTranspose, cnotRing_mul_cnotRingRev]

/-- The reverse CNOT ring $\mathbf{U}_{\mathrm{ent}}^{-1}$ is unitary. -/
lemma cnotRingRev_mem_unitaryGroup (n : ℕ) :
    cnotRingRev n ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ := by
  rw [cnotRingRev_eq_conjTranspose]
  exact conjTranspose_mem_unitaryGroup (cnotRing_mem_unitaryGroup n)

/-- Explicit two-qubit factorization of `cnotRing 2`:
$\mathbf{U}_{\mathrm{ent}} = \mathrm{CNOT}_{1 \to 0}\mathrm{CNOT}_{0 \to 1}$
($\mathrm{CNOT}_{0\to 1}$ applied first on the right, $\mathrm{CNOT}_{1\to 0}$ applied last on the
left). -/
lemma cnotRing_two :
    cnotRing 2 =
      cnotGate (1 : Fin 2) (0 : Fin 2) (by decide) *
        cnotGate (0 : Fin 2) (1 : Fin 2) (by decide) := by
  have hfin : List.finRange 2 = [(0 : Fin 2), (1 : Fin 2)] := by decide
  simp [cnotRing, cnotRingList, hfin, nextQubit]

/-! ### 3. Parallel Rotation Layers, $\mathrm{SU}(2)^{\otimes n}$, and VQE Energy -/

/-- A single-layer parameter block $\boldsymbol{\theta}^{(d)} \in (\mathbb{R}^3)^n$, assigning an
Euler angle triple to each of the $n$ qubits. -/
abbrev LayerParams (n : ℕ) : Type := Fin n → EulerAngles

/-- The $n$-qubit forward rotation layer
$\mathcal{R}^{\mathrm{fwd}}(\boldsymbol{\theta})
  = \bigotimes_{q=0}^{n-1} \mathbf{R}^{\mathrm{fwd}}(\boldsymbol{\theta}_q)$. -/
noncomputable def rotFwdLayer {n : ℕ} (θ : LayerParams n) : NQuBitMatrix n :=
  tensorProdMat (fun q ↦ rotFwd (θ q))

lemma rotFwdLayer_def {n : ℕ} (θ : LayerParams n) :
    rotFwdLayer θ = tensorProdMat (fun q ↦ rotFwd (θ q)) := rfl

/-- The $n$-qubit inverse rotation layer
$\mathcal{R}^{\mathrm{inv}}(\boldsymbol{\varphi})
  = \bigotimes_{q=0}^{n-1} \mathbf{R}^{\mathrm{inv}}(\boldsymbol{\varphi}_q)$. -/
noncomputable def rotInvLayer {n : ℕ} (φ : LayerParams n) : NQuBitMatrix n :=
  tensorProdMat (fun q ↦ rotInv (φ q))

lemma rotInvLayer_def {n : ℕ} (φ : LayerParams n) :
    rotInvLayer φ = tensorProdMat (fun q ↦ rotInv (φ q)) := rfl

@[simp] lemma rotFwdLayer_zero (n : ℕ) : rotFwdLayer (0 : LayerParams n) = 1 := by
  simp [rotFwdLayer]

@[simp] lemma rotInvLayer_zero (n : ℕ) : rotInvLayer (0 : LayerParams n) = 1 := by
  simp [rotInvLayer]

/-- Layerwise forward–inverse cancellation:
$\mathcal{R}^{\mathrm{fwd}}(\boldsymbol{\theta})\mathcal{R}^{\mathrm{inv}}(\boldsymbol{\theta})
  = \mathbf{I}_{2^n}$. -/
@[simp] theorem rotFwdLayer_mul_rotInvLayer {n : ℕ} (θ : LayerParams n) :
    rotFwdLayer θ * rotInvLayer θ = 1 := by
  dsimp [rotFwdLayer, rotInvLayer]; rw [tensorProdMat_mul]; simp

/-- Layerwise inverse–forward cancellation:
$\mathcal{R}^{\mathrm{inv}}(\boldsymbol{\theta})\mathcal{R}^{\mathrm{fwd}}(\boldsymbol{\theta})
  = \mathbf{I}_{2^n}$. -/
@[simp] theorem rotInvLayer_mul_rotFwdLayer {n : ℕ} (θ : LayerParams n) :
    rotInvLayer θ * rotFwdLayer θ = 1 := by
  dsimp [rotFwdLayer, rotInvLayer]; rw [tensorProdMat_mul]; simp

/-- The inverse rotation layer is the conjugate transpose of the forward rotation layer:
$\mathcal{R}^{\mathrm{inv}}(\boldsymbol{\theta}) =
  [\mathcal{R}^{\mathrm{fwd}}(\boldsymbol{\theta})]^\dagger$. -/
theorem rotInvLayer_eq_conjTranspose_rotFwdLayer {n : ℕ} (θ : LayerParams n) :
    rotInvLayer θ = (rotFwdLayer θ).conjTranspose := by
  dsimp [rotFwdLayer, rotInvLayer]; rw [tensorProdMat_conjTranspose]
  congr 1; funext q; exact rotInv_eq_conjTranspose_rotFwd (θ q)

/-- Every forward rotation layer $\mathcal{R}^{\mathrm{fwd}}(\boldsymbol{\theta})$ is unitary. -/
lemma rotFwdLayer_mem_unitaryGroup {n : ℕ} (θ : LayerParams n) :
    rotFwdLayer θ ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ :=
  tensorProdMat_mem_unitaryGroup (fun q ↦ rotFwd_mem_unitaryGroup (θ q))

/-- Every inverse rotation layer $\mathcal{R}^{\mathrm{inv}}(\boldsymbol{\varphi})$ is unitary. -/
lemma rotInvLayer_mem_unitaryGroup {n : ℕ} (φ : LayerParams n) :
    rotInvLayer φ ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ :=
  tensorProdMat_mem_unitaryGroup (fun q ↦ rotInv_mem_unitaryGroup (φ q))

/-- The $n$-fold tensor-product local-unitary set $\mathrm{SU}(2)^{\otimes n} \subseteq
\mathrm{Mat}_{2^n \times 2^n}(\mathbb{C})$. -/
def localSU2Subgroup (n : ℕ) : Set (NQuBitMatrix n) :=
  {W | ∃ U : Fin n → Matrix (Fin 2) (Fin 2) ℂ,
    (∀ q, U q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧ W = tensorProdMat U}

lemma mem_localSU2Subgroup_iff {n : ℕ} {W : NQuBitMatrix n} :
    W ∈ localSU2Subgroup n ↔
      ∃ U : Fin n → Matrix (Fin 2) (Fin 2) ℂ,
        (∀ q, U q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) ∧ W = tensorProdMat U := Iff.rfl

/-- Every forward rotation layer belongs to $\mathrm{SU}(2)^{\otimes n}$. -/
lemma rotFwdLayer_mem_localSU2Subgroup {n : ℕ} (θ : LayerParams n) :
    rotFwdLayer θ ∈ localSU2Subgroup n :=
  ⟨fun q ↦ rotFwd (θ q), fun q ↦ rotFwd_mem_specialUnitaryGroup (θ q), rfl⟩

/-- Every inverse rotation layer belongs to $\mathrm{SU}(2)^{\otimes n}$. -/
lemma rotInvLayer_mem_localSU2Subgroup {n : ℕ} (φ : LayerParams n) :
    rotInvLayer φ ∈ localSU2Subgroup n :=
  ⟨fun q ↦ rotInv (φ q), fun q ↦ rotInv_mem_specialUnitaryGroup (φ q), rfl⟩

/-- Every element of $\mathrm{SU}(2)^{\otimes n}$ belongs to $\mathrm{U}(2^n)$. -/
lemma mem_unitaryGroup_of_mem_localSU2Subgroup {n : ℕ} {W : NQuBitMatrix n}
    (hW : W ∈ localSU2Subgroup n) :
    W ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ := by
  rcases hW with ⟨U, hU, rfl⟩
  exact tensorProdMat_mem_unitaryGroup (fun q ↦ (hU q).1)

/-- The range of $\mathcal{R}^{\mathrm{fwd}}$ equals $\mathrm{SU}(2)^{\otimes n}$. -/
theorem range_rotFwdLayer_eq_localSU2Subgroup (n : ℕ) :
    Set.range (rotFwdLayer (n := n)) = localSU2Subgroup n := by
  ext W; simp only [Set.mem_range, localSU2Subgroup, Set.mem_ofPred_eq]
  refine ⟨fun ⟨θ, hθ⟩ ↦ hθ ▸ rotFwdLayer_mem_localSU2Subgroup θ, ?_⟩
  rintro ⟨U, hU, rfl⟩
  choose θ hθ using fun q ↦ rotFwd_surjective (U q) (hU q)
  refine ⟨θ, ?_⟩; dsimp [rotFwdLayer]; congr 1; funext q; exact hθ q

/-- The range of $\mathcal{R}^{\mathrm{inv}}$ equals $\mathrm{SU}(2)^{\otimes n}$. -/
theorem range_rotInvLayer_eq_localSU2Subgroup (n : ℕ) :
    Set.range (rotInvLayer (n := n)) = localSU2Subgroup n := by
  ext W; simp only [Set.mem_range, localSU2Subgroup, Set.mem_ofPred_eq]
  refine ⟨fun ⟨φ, hφ⟩ ↦ hφ ▸ rotInvLayer_mem_localSU2Subgroup φ, ?_⟩
  rintro ⟨U, hU, rfl⟩
  choose φ hφ using fun q ↦ rotInv_surjective (U q) (hU q)
  refine ⟨φ, ?_⟩; dsimp [rotInvLayer]; congr 1; funext q; exact hφ q

/-- The $2^n \times 2^n$ identity matrix belongs to $\mathrm{SU}(2)^{\otimes n}$. -/
lemma one_mem_localSU2Subgroup (n : ℕ) : (1 : NQuBitMatrix n) ∈ localSU2Subgroup n :=
  ⟨fun _ ↦ 1, fun _ ↦ OneMemClass.one_mem _, (tensorProdMat_one n).symm⟩

/-- $\mathrm{SU}(2)^{\otimes n}$ is closed under matrix multiplication. -/
lemma mul_mem_localSU2Subgroup {n : ℕ} {W₁ W₂ : NQuBitMatrix n}
    (h₁ : W₁ ∈ localSU2Subgroup n) (h₂ : W₂ ∈ localSU2Subgroup n) :
    W₁ * W₂ ∈ localSU2Subgroup n := by
  rcases h₁ with ⟨U₁, hU₁, rfl⟩; rcases h₂ with ⟨U₂, hU₂, rfl⟩
  exact ⟨fun q ↦ U₁ q * U₂ q, fun q ↦ Submonoid.mul_mem _ (hU₁ q) (hU₂ q),
    tensorProdMat_mul U₁ U₂⟩

/-- $\mathrm{SU}(2)^{\otimes n}$ is closed under conjugate transposition. -/
lemma conjTranspose_mem_localSU2Subgroup {n : ℕ} {W : NQuBitMatrix n}
    (hW : W ∈ localSU2Subgroup n) :
    W.conjTranspose ∈ localSU2Subgroup n := by
  rcases hW with ⟨U, hU, rfl⟩
  exact ⟨fun q ↦ (U q).conjTranspose, fun q ↦ conjTranspose_mem_specialUnitaryGroup (hU q),
    tensorProdMat_conjTranspose U⟩

/-- The VQE energy $\langle \psi | \mathbf{H} | \psi \rangle =
\mathrm{Re}\langle \psi, \mathbf{H}\psi \rangle_{\mathbb{C}}$ of a Hamiltonian matrix $\mathbf{H}$
in an $n$-qubit state $|\psi\rangle$. -/
noncomputable def vqeStateEnergy {n : ℕ} (H : NQuBitMatrix n) (ψ : NQuBitState n) : ℝ :=
  QuantumInformation.expectationValue (Matrix.toEuclideanLin H) ψ

lemma vqeStateEnergy_def {n : ℕ} (H : NQuBitMatrix n) (ψ : NQuBitState n) :
    vqeStateEnergy H ψ = QuantumInformation.expectationValue (Matrix.toEuclideanLin H) ψ := rfl

/-- The VQE circuit energy $\langle \psi_0 | \mathbf{U}^\dagger \mathbf{H} \mathbf{U} | \psi_0
\rangle$ for a circuit unitary $\mathbf{U}$ acting on a reference state $|\psi_0\rangle$. -/
noncomputable def vqeCircuitEnergy {n : ℕ} (H U : NQuBitMatrix n) (ψ₀ : NQuBitState n) : ℝ :=
  vqeStateEnergy H (applyMat U ψ₀)

lemma vqeCircuitEnergy_def {n : ℕ} (H U : NQuBitMatrix n) (ψ₀ : NQuBitState n) :
    vqeCircuitEnergy H U ψ₀ = vqeStateEnergy H (applyMat U ψ₀) := rfl

/-- The VQE energy function
$E(\mathbf{U}) = \langle 0^n | \mathbf{U}^\dagger \mathbf{H} \mathbf{U} | 0^n \rangle$. -/
noncomputable def vqeEnergy {n : ℕ} (H U : NQuBitMatrix n) : ℝ :=
  vqeCircuitEnergy H U (ketZero n)

lemma vqeEnergy_def {n : ℕ} (H U : NQuBitMatrix n) :
    vqeEnergy H U = vqeStateEnergy H (applyMat U (ketZero n)) := rfl

private lemma toEuclideanLin_eigenvectorBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (i : ι) :
    Matrix.toEuclideanLin H (hH.eigenvectorBasis i) =
      (hH.eigenvalues i : ℂ) • hH.eigenvectorBasis i := by
  ext j; simpa [Matrix.toLpLin_apply] using congr_fun (hH.mulVec_eigenvectorBasis i) j

/-- Spectral expansion of the quantum expectation value: for any Hermitian matrix
$H \in \mathrm{Mat}_{\iota \times \iota}(\mathbb{C})$ with eigenvalues $\lambda_i$ and orthonormal
eigenbasis $\{|\mathbf{v}_i\rangle\}_{i \in \iota}$,
$\langle \psi | H | \psi \rangle =
  \sum_{i \in \iota} \lambda_i |\langle \mathbf{v}_i | \psi \rangle|^2$. -/
theorem expectationValue_toEuclideanLin_eq_sum_eigenvalues
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (ψ : EuclideanSpace ℂ ι) :
    QuantumInformation.expectationValue (Matrix.toEuclideanLin H) ψ =
      ∑ i : ι, hH.eigenvalues i * ‖⟪hH.eigenvectorBasis i, ψ⟫_ℂ‖ ^ 2 := by
  rw [QuantumInformation.expectationValue_apply,
    ← hH.eigenvectorBasis.sum_inner_mul_inner ψ (Matrix.toEuclideanLin H ψ), Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsymm : (Matrix.toEuclideanLin H).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  rw [← hsymm (hH.eigenvectorBasis i) ψ, toEuclideanLin_eigenvectorBasis hH i,
    inner_smul_left, Complex.conj_ofReal]
  have hmul :
      ⟪ψ, hH.eigenvectorBasis i⟫_ℂ * ((hH.eigenvalues i : ℂ) * ⟪hH.eigenvectorBasis i, ψ⟫_ℂ) =
        (hH.eigenvalues i : ℂ) *
          (⟪ψ, hH.eigenvectorBasis i⟫_ℂ * ⟪hH.eigenvectorBasis i, ψ⟫_ℂ) := by ring
  rw [hmul, Complex.re_ofReal_mul]; congr 1
  change RCLike.re (⟪ψ, hH.eigenvectorBasis i⟫_ℂ * ⟪hH.eigenvectorBasis i, ψ⟫_ℂ) =
    ‖⟪hH.eigenvectorBasis i, ψ⟫_ℂ‖ ^ 2
  rw [inner_mul_symm_re_eq_norm, norm_mul, ← inner_conj_symm ψ, starRingEnd_apply, norm_star,
    ← pow_two]

/-- Rayleigh–Ritz variational lower bound for Hermitian matrices on normalized states. -/
theorem le_expectationValue_toEuclideanLin_of_isHermitian
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {ψ : EuclideanSpace ℂ ι}
    (hψ : QuantumInformation.IsNormalizedState ψ) {μ_min : ℝ}
    (hμ : ∀ i : ι, μ_min ≤ hH.eigenvalues i) :
    μ_min ≤ QuantumInformation.expectationValue (Matrix.toEuclideanLin H) ψ := by
  have hsum : ∑ i : ι, ‖⟪hH.eigenvectorBasis i, ψ⟫_ℂ‖ ^ 2 = 1 := by
    rw [hH.eigenvectorBasis.sum_sq_norm_inner_right, hψ, one_pow]
  rw [expectationValue_toEuclideanLin_eq_sum_eigenvalues hH ψ]
  calc
    μ_min = μ_min * ∑ i : ι, ‖⟪hH.eigenvectorBasis i, ψ⟫_ℂ‖ ^ 2 := by rw [hsum, mul_one]
    _ = ∑ i : ι, μ_min * ‖⟪hH.eigenvectorBasis i, ψ⟫_ℂ‖ ^ 2 := by rw [Finset.mul_sum]
    _ ≤ ∑ i : ι, hH.eigenvalues i * ‖⟪hH.eigenvectorBasis i, ψ⟫_ℂ‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hμ i) (sq_nonneg _)

/-- Rayleigh–Ritz variational upper bound for Hermitian matrices on normalized states. -/
theorem expectationValue_toEuclideanLin_le_of_isHermitian
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {ψ : EuclideanSpace ℂ ι}
    (hψ : QuantumInformation.IsNormalizedState ψ) {μ_max : ℝ}
    (hμ : ∀ i : ι, hH.eigenvalues i ≤ μ_max) :
    QuantumInformation.expectationValue (Matrix.toEuclideanLin H) ψ ≤ μ_max := by
  have hsum : ∑ i : ι, ‖⟪hH.eigenvectorBasis i, ψ⟫_ℂ‖ ^ 2 = 1 := by
    rw [hH.eigenvectorBasis.sum_sq_norm_inner_right, hψ, one_pow]
  rw [expectationValue_toEuclideanLin_eq_sum_eigenvalues hH ψ]
  calc
    ∑ i : ι, hH.eigenvalues i * ‖⟪hH.eigenvectorBasis i, ψ⟫_ℂ‖ ^ 2
      ≤ ∑ i : ι, μ_max * ‖⟪hH.eigenvectorBasis i, ψ⟫_ℂ‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hμ i) (sq_nonneg _)
    _ = μ_max * ∑ i : ι, ‖⟪hH.eigenvectorBasis i, ψ⟫_ℂ‖ ^ 2 := by rw [← Finset.mul_sum]
    _ = μ_max := by rw [hsum, mul_one]

/-- VQE circuit-energy variational lower bound: for any $n$-qubit Hermitian Hamiltonian $H$ and
unitary circuit $U \in \mathrm{U}(2^n)$, if $\mu_{\min} \le \lambda_i$ for all eigenvalues of $H$,
then $\mu_{\min} \le E(U)$. -/
theorem le_vqeEnergy_of_isHermitian {n : ℕ} {H U : NQuBitMatrix n} (hH : H.IsHermitian)
    (hU : U ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ) {μ_min : ℝ}
    (hμ : ∀ x : Fin n → Fin 2, μ_min ≤ hH.eigenvalues x) :
    μ_min ≤ vqeEnergy H U :=
  le_expectationValue_toEuclideanLin_of_isHermitian hH
    (isNormalizedState_applyMat_of_mem_unitaryGroup hU (isNormalizedState_ketZero n)) hμ

/-- VQE circuit-energy variational upper bound: for any $n$-qubit Hermitian Hamiltonian $H$ and
unitary circuit $U \in \mathrm{U}(2^n)$, if $\lambda_i \le \mu_{\max}$ for all eigenvalues of $H$,
then $E(U) \le \mu_{\max}$. -/
theorem vqeEnergy_le_of_isHermitian {n : ℕ} {H U : NQuBitMatrix n} (hH : H.IsHermitian)
    (hU : U ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ) {μ_max : ℝ}
    (hμ : ∀ x : Fin n → Fin 2, hH.eigenvalues x ≤ μ_max) :
    vqeEnergy H U ≤ μ_max :=
  expectationValue_toEuclideanLin_le_of_isHermitian hH
    (isNormalizedState_applyMat_of_mem_unitaryGroup hU (isNormalizedState_ketZero n)) hμ

end Papers.arxiv_2607_16800
