module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa Bakr, Robin Wopalenski, "Exact
   Multimode Quantization of Superconducting Circuits via Boundary Admittance and Continued
   Fractions", arXiv:2601.04407 (v3), https://arxiv.org/abs/2601.04407. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Interlacing
public import Mathlib.Data.Finsupp.Defs
public import Papers.arxiv_2601_04407.CosineFock
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.L2OpNorm

import PaperLib.Analysis.Matrix.AscendingWeyl
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Two-Parameter Fock-Space Truncation and Convergence Theory

Formalizes Sections 6.5–6.6 of `arXiv:2601.04407v3` (with the block-tridiagonal matrix continued
fraction of Theorem 6.6 developed in `Papers.arxiv_2601_04407.BlockContinuedFraction`):

- Definition 6.5: two-parameter truncated Hamiltonian `H^{(N, P)}` and
  full-bandwidth Hamiltonian `H^{(N, ∞)}`, Hermiticity, exact agreement for `N ≤ 2P`, parity
  block-diagonalization, and principal-submatrix nesting.
- Theorem 6.7: Euclidean operator-to-Frobenius norm bound
  and fixed-cutoff bandwidth convergence `‖H^{(N, ∞)} - H^{(N, P)}‖ → 0` as `P → ∞`.
- Theorem 6.8: Cauchy interlacing monotonicity
  `E_k^{(N+1, P)} ≤ E_k^{(N, P)}`, uniform lower bound `-|EJ| (2P + 1)`, monotone variational
  convergence `E_k^{(N, P)} ↓ E_k`, and equality with the infinite-dimensional Courant–Fischer
  min-max infimum on finitely supported Fock states `ℕ →₀ ℝ`.
- Lemma 6.9: a posteriori projector leakage residual and spectral-distance
  error bounds across all larger Fock cutoffs `M ≥ N`.
- Theorem 6.10: Weyl perturbation bound in `ℓ²` operator norm and
  two-truncation total eigenvalue error decomposition.

## Formalization Notes

None for Definitions/Theorems 6.5 and 6.7–6.10 (`\label{eq:H_NP}`,
`\label{thm:bandwidth_convergence}`–`\label{thm:two_truncation}`). For the block-tridiagonal
matrix continued fraction in Theorem 6.6, see
`Papers.arxiv_2601_04407.BlockContinuedFraction` and `Papers.arxiv_2601_04407.Errata`.
-/

@[expose] public section

namespace Papers.arxiv_2601_04407

open Matrix Filter Topology

private lemma natAbs_sub_comm (a b : ℤ) : (a - b).natAbs = (b - a).natAbs := by
  rw [← Int.natAbs_neg, neg_sub]

/-! ## Section 1: Two-Parameter Truncated Hamiltonian (Definition 6.5) -/

/-- Two-parameter truncated Fock-space Hamiltonian `H^{(N, P)}` restricting to Fock states `n ≤ N`
and retaining cosine couplings only for `|m - n| ≤ 2P` (Definition 6.5, Eq. 1532). -/
noncomputable def truncatedHamiltonian (ℏω EJ lam : ℝ) (N P : ℕ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun m n ↦
    (if m = n then (m.1 : ℝ) * ℏω else 0) -
      EJ * (if Int.natAbs ((m.1 : ℤ) - (n.1 : ℤ)) ≤ 2 * P then
        cosineMatrixElem lam m.1 n.1 else 0)

/-- Full-bandwidth Fock-space Hamiltonian `H^{(N, ∞)}` on Fock states `n ≤ N`. -/
noncomputable def fullBandwidthHamiltonian (ℏω EJ lam : ℝ) (N : ℕ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun m n ↦
    (if m = n then (m.1 : ℝ) * ℏω else 0) - EJ * cosineMatrixElem lam m.1 n.1

@[simp]
theorem truncatedHamiltonian_apply (ℏω EJ lam : ℝ) (N P : ℕ) (m n : Fin (N + 1)) :
    truncatedHamiltonian ℏω EJ lam N P m n =
      (if m = n then (m.1 : ℝ) * ℏω else 0) -
        EJ * (if Int.natAbs ((m.1 : ℤ) - (n.1 : ℤ)) ≤ 2 * P then
          cosineMatrixElem lam m.1 n.1 else 0) :=
  rfl

@[simp]
theorem fullBandwidthHamiltonian_apply (ℏω EJ lam : ℝ) (N : ℕ) (m n : Fin (N + 1)) :
    fullBandwidthHamiltonian ℏω EJ lam N m n =
      (if m = n then (m.1 : ℝ) * ℏω else 0) - EJ * cosineMatrixElem lam m.1 n.1 :=
  rfl

/-- `H^{(N, P)}` is real symmetric (Hermitian). -/
theorem isHermitian_truncatedHamiltonian (ℏω EJ lam : ℝ) (N P : ℕ) :
    (truncatedHamiltonian ℏω EJ lam N P).IsHermitian := by
  ext m n
  simp only [conjTranspose_apply, star_trivial, truncatedHamiltonian_apply,
    natAbs_sub_comm (n.1 : ℤ) (m.1 : ℤ), cosineMatrixElem_symm lam n.1 m.1]
  by_cases h : m = n
  · subst h; simp
  · simp [h, Ne.symm h]

/-- `H^{(N, ∞)}` is real symmetric (Hermitian). -/
theorem isHermitian_fullBandwidthHamiltonian (ℏω EJ lam : ℝ) (N : ℕ) :
    (fullBandwidthHamiltonian ℏω EJ lam N).IsHermitian := by
  ext m n
  simp only [conjTranspose_apply, star_trivial, fullBandwidthHamiltonian_apply,
    cosineMatrixElem_symm lam n.1 m.1]
  by_cases h : m = n
  · subst h; simp
  · simp [h, Ne.symm h]

/-- When `N ≤ 2P`, bandwidth truncation is inactive and `H^{(N, P)} = H^{(N, ∞)}`. -/
theorem truncatedHamiltonian_eq_fullBandwidth_of_le (ℏω EJ lam : ℝ) {N P : ℕ} (hNP : N ≤ 2 * P) :
    truncatedHamiltonian ℏω EJ lam N P = fullBandwidthHamiltonian ℏω EJ lam N := by
  ext m n
  have hle : Int.natAbs ((m.1 : ℤ) - (n.1 : ℤ)) ≤ 2 * P := by omega
  simp [hle]

/-- Parity block-diagonalization: `H^{(N, P)}_{mn} = 0` whenever `m` and `n` have opposite
parity. -/
theorem truncatedHamiltonian_eq_zero_of_parity_ne (ℏω EJ lam : ℝ) (N P : ℕ)
    {m n : Fin (N + 1)} (hpar : m.1 % 2 ≠ n.1 % 2) :
    truncatedHamiltonian ℏω EJ lam N P m n = 0 := by
  have hne : m ≠ n := fun h ↦ hpar (congrArg (fun x : Fin (N + 1) ↦ x.1 % 2) h)
  have hodd : ¬ Even (max m.1 n.1 - min m.1 n.1) := by rw [Nat.even_iff]; omega
  simp [hne, cosineMatrixElem_eq_zero_of_odd_sub hodd]

/-- Parity block-diagonalization for the full-bandwidth Hamiltonian `H^{(N, ∞)}`. -/
theorem fullBandwidthHamiltonian_eq_zero_of_parity_ne (ℏω EJ lam : ℝ) (N : ℕ)
    {m n : Fin (N + 1)} (hpar : m.1 % 2 ≠ n.1 % 2) :
    fullBandwidthHamiltonian ℏω EJ lam N m n = 0 := by
  have hne : m ≠ n := fun h ↦ hpar (congrArg (fun x : Fin (N + 1) ↦ x.1 % 2) h)
  have hodd : ¬ Even (max m.1 n.1 - min m.1 n.1) := by rw [Nat.even_iff]; omega
  simp [hne, cosineMatrixElem_eq_zero_of_odd_sub hodd]

/-- Principal-submatrix nesting: `H^{(N, P)}` is the leading `(N+1) × (N+1)` principal submatrix
of `H^{(N+1, P)}`. -/
theorem truncatedHamiltonian_submatrix_castSucc (ℏω EJ lam : ℝ) (N P : ℕ) :
    (truncatedHamiltonian ℏω EJ lam (N + 1) P).submatrix Fin.castSucc Fin.castSucc =
      truncatedHamiltonian ℏω EJ lam N P := by
  ext m n; simp [Fin.castSucc_inj]

/-- Ascending `k`-th eigenvalue `E_k^{(N, P)}` of `H^{(N, P)}`. -/
noncomputable def truncatedEigenvalue (ℏω EJ lam : ℝ) (N P : ℕ) (k : Fin (N + 1)) : ℝ :=
  (isHermitian_truncatedHamiltonian ℏω EJ lam N P).eigenvaluesInc
    (Fin.cast (Fintype.card_fin (N + 1)).symm k)

/-- Ascending `k`-th eigenvalue `E_k^{(N, ∞)}` of `H^{(N, ∞)}`. -/
noncomputable def fullBandwidthEigenvalue (ℏω EJ lam : ℝ) (N : ℕ) (k : Fin (N + 1)) : ℝ :=
  (isHermitian_fullBandwidthHamiltonian ℏω EJ lam N).eigenvaluesInc
    (Fin.cast (Fintype.card_fin (N + 1)).symm k)

theorem truncatedEigenvalue_def (ℏω EJ lam : ℝ) (N P : ℕ) (k : Fin (N + 1)) :
    truncatedEigenvalue ℏω EJ lam N P k =
      (isHermitian_truncatedHamiltonian ℏω EJ lam N P).eigenvaluesInc
        (Fin.cast (Fintype.card_fin (N + 1)).symm k) :=
  rfl

theorem fullBandwidthEigenvalue_def (ℏω EJ lam : ℝ) (N : ℕ) (k : Fin (N + 1)) :
    fullBandwidthEigenvalue ℏω EJ lam N k =
      (isHermitian_fullBandwidthHamiltonian ℏω EJ lam N).eigenvaluesInc
        (Fin.cast (Fintype.card_fin (N + 1)).symm k) :=
  rfl

/-! ## Section 2: Bandwidth Convergence (Theorem 6.7) -/

open scoped Matrix.Norms.Frobenius in
/-- Euclidean `ℓ²` operator norm is bounded above by the Frobenius (Hilbert–Schmidt) norm. -/
theorem l2_opNorm_le_frobenius_norm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    @Norm.norm (Matrix m n ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm A ≤ ‖A‖ := by
  have hdef : @Norm.norm (Matrix m n ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm A =
      ‖(Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans
        LinearMap.toContinuousLinearMap A‖ := rfl
  rw [hdef]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg A) (norm_nonneg x))).mp ?_
  have hfrob : ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, (A i j) ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℝ), Matrix.frobenius_real_inner_eq_sum_mul, RCLike.re_to_real]
    simp_rw [sq]
  rw [mul_pow, hfrob, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi : ‖((Matrix.toEuclideanLin (𝕜 := ℝ) (m := m) (n := n)).trans
      LinearMap.toContinuousLinearMap A x).ofLp i‖ ^ 2 =
      (∑ j : n, A i j * x.ofLp j) ^ 2 := by
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]
  rw [hi]
  simpa only [Real.norm_eq_abs, sq_abs] using
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n) (fun j ↦ A i j) (fun j ↦ x.ofLp j)

open scoped Matrix.Norms.Frobenius in
/-- **Theorem 6.7(i)**: For every fixed `N` and `P`, the operator-norm bandwidth truncation error
is bounded by the Hilbert–Schmidt (Frobenius) norm. -/
theorem bandwidth_convergence_opNorm_le_frobenius (ℏω EJ lam : ℝ) (N P : ℕ) :
    @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm
        (fullBandwidthHamiltonian ℏω EJ lam N - truncatedHamiltonian ℏω EJ lam N P) ≤
      ‖fullBandwidthHamiltonian ℏω EJ lam N - truncatedHamiltonian ℏω EJ lam N P‖ :=
  l2_opNorm_le_frobenius_norm _

open scoped Matrix.Norms.Frobenius in
/-- **Theorem 6.7(ii)**: For fixed finite Fock cutoff `N`, the Hilbert–Schmidt and `ℓ²` operator
norms of `H^{(N, ∞)} - H^{(N, P)}` both converge to `0` as `P → ∞`. -/
theorem bandwidth_convergence_tendsto (ℏω EJ lam : ℝ) (N : ℕ) :
    Filter.Tendsto
        (fun P ↦ ‖fullBandwidthHamiltonian ℏω EJ lam N - truncatedHamiltonian ℏω EJ lam N P‖)
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun P ↦ @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm
          (fullBandwidthHamiltonian ℏω EJ lam N - truncatedHamiltonian ℏω EJ lam N P))
        Filter.atTop (nhds 0) := by
  have hev : ∀ᶠ P in Filter.atTop,
      fullBandwidthHamiltonian ℏω EJ lam N - truncatedHamiltonian ℏω EJ lam N P = 0 :=
    Filter.eventually_atTop.mpr ⟨N, fun P hP ↦ by
      rw [truncatedHamiltonian_eq_fullBandwidth_of_le ℏω EJ lam (by omega), sub_self]⟩
  refine ⟨tendsto_const_nhds.congr' (hev.mono fun P hP ↦ by dsimp only; rw [hP, norm_zero]),
    tendsto_const_nhds.congr' (hev.mono fun P hP ↦ ?_)⟩
  dsimp only; rw [hP]
  exact (@norm_zero _
    Matrix.instL2OpNormedAddCommGroup.toSeminormedAddCommGroup.toSeminormedAddGroup).symm

/-! ## Section 3: Fock Cutoff Variational Convergence (Theorem 6.8) -/

/-- **Theorem 6.8(i): Monotonicity** in the Fock cutoff `N`: by Cauchy interlacing,
`E_k^{(N+1, P)} ≤ E_k^{(N, P)}` for all `k ≤ N`. -/
theorem eigenvaluesInc_truncatedHamiltonian_antitone (ℏω EJ lam : ℝ) {N P k : ℕ} (hk : k ≤ N) :
    truncatedEigenvalue ℏω EJ lam (N + 1) P ⟨k, by omega⟩ ≤
      truncatedEigenvalue ℏω EJ lam N P ⟨k, by omega⟩ := by
  have hinter := Matrix.Interlaces.submatrix
    (isHermitian_truncatedHamiltonian ℏω EJ lam (N + 1) P) (Fin.castSuccEmb (n := N + 1))
  have hle := hinter.le_eigenvaluesInc (Fin.cast (Fintype.card_fin (N + 1)).symm ⟨k, by omega⟩)
  have hsub := truncatedHamiltonian_submatrix_castSucc ℏω EJ lam N P
  have hrhs : ((isHermitian_truncatedHamiltonian ℏω EJ lam (N + 1) P).submatrix
      (Fin.castSuccEmb (n := N + 1))).eigenvaluesInc
      (Fin.cast (Fintype.card_fin (N + 1)).symm ⟨k, by omega⟩) =
      truncatedEigenvalue ℏω EJ lam N P ⟨k, by omega⟩ :=
    congrFun (Matrix.IsHermitian.eigenvaluesInc_congr hsub _ _) _
  rw [hrhs] at hle
  rw [truncatedEigenvalue_def]
  exact (le_of_eq (congrArg _ (Fin.ext (by simp)))).trans hle

private lemma quadraticForm_truncatedHamiltonian_ge {ℏω : ℝ} (hω : 0 ≤ ℏω) (EJ lam : ℝ)
    (N P : ℕ) (x : Fin (N + 1) → ℝ) :
    -(|EJ| * (2 * P + 1 : ℝ)) * (x ⬝ᵥ x) ≤
      x ⬝ᵥ truncatedHamiltonian ℏω EJ lam N P *ᵥ x := by
  let S : Fin (N + 1) → Finset (Fin (N + 1)) := fun m ↦
    Finset.univ.filter fun n ↦ Int.natAbs ((m.1 : ℤ) - (n.1 : ℤ)) ≤ 2 * P ∧ m.1 % 2 = n.1 % 2
  have hcard : ∀ m : Fin (N + 1), (S m).card ≤ 2 * P + 1 := fun m ↦ by
    let f : {n : Fin (N + 1) // n ∈ S m} → Fin (2 * P + 1) := fun ⟨n, hn⟩ ↦
      ⟨(n.1 + 2 * P - m.1) / 2, by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hn; omega⟩
    have hf : Function.Injective f := fun ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩ heq ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hn₁ hn₂
      have hv : (n₁.1 + 2 * P - m.1) / 2 = (n₂.1 + 2 * P - m.1) / 2 := congrArg Fin.val heq
      have hval : n₁.1 = n₂.1 := by omega
      exact Subtype.ext (Fin.ext hval)
    simpa [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f hf
  have hdiag : 0 ≤ ∑ m : Fin (N + 1), (m.1 : ℝ) * ℏω * (x m) ^ 2 :=
    Finset.sum_nonneg fun m _ ↦ by positivity
  have hsplit : x ⬝ᵥ truncatedHamiltonian ℏω EJ lam N P *ᵥ x =
      (∑ m : Fin (N + 1), (m.1 : ℝ) * ℏω * (x m) ^ 2) -
        EJ * ∑ m : Fin (N + 1), ∑ n ∈ S m, cosineMatrixElem lam m.1 n.1 * x m * x n := by
    simp only [dotProduct, Matrix.mulVec, truncatedHamiltonian_apply, Finset.mul_sum, sub_mul,
      mul_sub, Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_eq_single m]
      · simp [sq]; ring
      · intro n _ hnm; simp [Ne.symm hnm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      by_cases h1 : Int.natAbs ((m.1 : ℤ) - (n.1 : ℤ)) ≤ 2 * P
      · by_cases h2 : m.1 % 2 = n.1 % 2
        · simp [h1, h2]; ring
        · have hodd : ¬ Even (max m.1 n.1 - min m.1 n.1) := by rw [Nat.even_iff]; omega
          simp [h1, h2, cosineMatrixElem_eq_zero_of_odd_sub hodd]
      · simp [h1]
  have hcos_le : |EJ * ∑ m : Fin (N + 1), ∑ n ∈ S m, cosineMatrixElem lam m.1 n.1 * x m * x n| ≤
      |EJ| * (2 * P + 1 : ℝ) * (x ⬝ᵥ x) := by
    rw [abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg EJ)
    have h1 : |∑ m : Fin (N + 1), ∑ n ∈ S m, cosineMatrixElem lam m.1 n.1 * x m * x n| ≤
        ∑ m : Fin (N + 1), ∑ n ∈ S m, ((x m) ^ 2 + (x n) ^ 2) / 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_))
      rw [abs_mul, abs_mul]
      have hxm : |cosineMatrixElem lam m.1 n.1| * |x m| * |x n| ≤ |x m| * |x n| := by
        calc _ ≤ 1 * |x m| * |x n| := by gcongr; exact abs_cosineMatrixElem_le_one lam m.1 n.1
          _ = |x m| * |x n| := by ring
      nlinarith [sq_nonneg (|x m| - |x n|), sq_abs (x m), sq_abs (x n)]
    have h2 : ∑ m : Fin (N + 1), ∑ n ∈ S m, ((x m) ^ 2 + (x n) ^ 2) / 2 =
        ∑ m : Fin (N + 1), ((S m).card : ℝ) * (x m) ^ 2 := by
      have hswap : ∑ m : Fin (N + 1), ∑ n ∈ S m, (x n) ^ 2 =
          ∑ m : Fin (N + 1), ∑ n ∈ S m, (x m) ^ 2 := by
        simp only [S, Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
        have hiff : (Int.natAbs ((m.1 : ℤ) - (n.1 : ℤ)) ≤ 2 * P ∧ m.1 % 2 = n.1 % 2) ↔
            (Int.natAbs ((n.1 : ℤ) - (m.1 : ℤ)) ≤ 2 * P ∧ n.1 % 2 = m.1 % 2) := by
          rw [natAbs_sub_comm, eq_comm]
        simp only [hiff]
      have hhalf : ∑ m : Fin (N + 1), ∑ n ∈ S m, ((x m) ^ 2 + (x n) ^ 2) / 2 =
          ((∑ m : Fin (N + 1), ∑ n ∈ S m, (x m) ^ 2) +
            (∑ m : Fin (N + 1), ∑ n ∈ S m, (x n) ^ 2)) / 2 := by
        simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div]
      rw [hhalf, hswap, ← two_mul, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
      simp only [Finset.sum_const, nsmul_eq_mul]
    calc _ ≤ ∑ m : Fin (N + 1), ((S m).card : ℝ) * (x m) ^ 2 := h2 ▸ h1
      _ ≤ ∑ m : Fin (N + 1), (2 * P + 1 : ℝ) * (x m) ^ 2 :=
          Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right
            (by exact_mod_cast hcard m) (sq_nonneg _)
      _ = (2 * P + 1 : ℝ) * (x ⬝ᵥ x) := by
          rw [← Finset.mul_sum]; simp only [dotProduct, sq]
  linarith [(abs_le.mp hcos_le).2]

/-- **Theorem 6.8(ii): Uniform lower bound**: for `0 ≤ ℏω`, every eigenvalue of `H^{(N, P)}` is
bounded below uniformly in `N` by `-|EJ| * (2P + 1)`. -/
theorem bddBelow_eigenvaluesInc_truncatedHamiltonian {ℏω : ℝ} (hω : 0 ≤ ℏω)
    (EJ lam : ℝ) (N P : ℕ) (k : Fin (N + 1)) :
    -(|EJ| * (2 * P + 1 : ℝ)) ≤ truncatedEigenvalue ℏω EJ lam N P k := by
  let c : ℝ := |EJ| * (2 * P + 1 : ℝ)
  let H := truncatedHamiltonian ℏω EJ lam N P
  have hH := isHermitian_truncatedHamiltonian ℏω EJ lam N P
  have hpsd : (c • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) + (1 : ℝ) • H).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hH.smul_one_add_smul_real c 1, fun x ↦ ?_⟩
    simp only [star_trivial, one_smul, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
    linarith [quadraticForm_truncatedHamiltonian_ge hω EJ lam N P x]
  have hnn := hpsd.eigenvaluesInc_nonneg (Fin.cast (Fintype.card_fin (N + 1)).symm k)
  rw [hH.eigenvaluesInc_smul_one_add_real_of_nonneg c zero_le_one hpsd.isHermitian] at hnn
  rw [truncatedEigenvalue_def]
  linarith

/-- Variational limit eigenvalue `E_k = inf_{N ≥ k} E_k^{(N, P)}` at fixed bandwidth `P`. -/
noncomputable def variationalEigenvalue (ℏω EJ lam : ℝ) (P k : ℕ) : ℝ :=
  ⨅ m : ℕ, truncatedEigenvalue ℏω EJ lam (k + m) P ⟨k, by omega⟩

/-- **Theorem 6.8(iii-a): Variational upper bound**: `E_k ≤ E_k^{(N, P)}` for all `N ≥ k`. -/
theorem variationalEigenvalue_le_truncatedEigenvalue {ℏω : ℝ} (hω : 0 ≤ ℏω)
    (EJ lam : ℝ) {N P k : ℕ} (hk : k ≤ N) :
    variationalEigenvalue ℏω EJ lam P k ≤ truncatedEigenvalue ℏω EJ lam N P ⟨k, by omega⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hbdd : BddBelow (Set.range fun r : ℕ ↦
      truncatedEigenvalue ℏω EJ lam (k + r) P ⟨k, by omega⟩) :=
    ⟨-(|EJ| * (2 * P + 1 : ℝ)), by
      rintro _ ⟨r, rfl⟩; exact bddBelow_eigenvaluesInc_truncatedHamiltonian hω EJ lam _ P _⟩
  exact ciInf_le hbdd m

/-- **Theorem 6.8(iii-b): Monotone convergence**: `E_k^{(k + m, P)} ↓ E_k` as `m → ∞`. -/
theorem tendsto_eigenvaluesInc_truncatedHamiltonian {ℏω : ℝ} (hω : 0 ≤ ℏω)
    (EJ lam : ℝ) (P k : ℕ) :
    Filter.Tendsto (fun m : ℕ ↦ truncatedEigenvalue ℏω EJ lam (k + m) P ⟨k, by omega⟩)
      Filter.atTop (nhds (variationalEigenvalue ℏω EJ lam P k)) := by
  have hanti : Antitone (fun m : ℕ ↦ truncatedEigenvalue ℏω EJ lam (k + m) P ⟨k, by omega⟩) :=
    antitone_nat_of_succ_le fun m ↦
      eigenvaluesInc_truncatedHamiltonian_antitone ℏω EJ lam (N := k + m) (P := P) (by omega)
  have hbdd : BddBelow (Set.range fun m : ℕ ↦
      truncatedEigenvalue ℏω EJ lam (k + m) P ⟨k, by omega⟩) :=
    ⟨-(|EJ| * (2 * P + 1 : ℝ)), by
      rintro _ ⟨m, rfl⟩; exact bddBelow_eigenvaluesInc_truncatedHamiltonian hω EJ lam _ P _⟩
  exact tendsto_atTop_ciInf hanti hbdd

/-- Quadratic form `⟨x, H^{(∞, P)} x⟩` on finitely supported Fock-state sequences `ℕ →₀ ℝ`. -/
noncomputable def fockBandQuadraticForm (ℏω EJ lam : ℝ) (P : ℕ) (x : ℕ →₀ ℝ) : ℝ :=
  (∑ m ∈ x.support, (m : ℝ) * ℏω * (x m) ^ 2) -
    EJ * ∑ m ∈ x.support, ∑ n ∈ x.support,
      (if Int.natAbs ((m : ℤ) - (n : ℤ)) ≤ 2 * P then cosineMatrixElem lam m n else 0) *
        x m * x n

/-- Squared `ℓ²` norm of a finitely supported Fock-state sequence `ℕ →₀ ℝ`. -/
def finsuppNormSq (x : ℕ →₀ ℝ) : ℝ := ∑ m ∈ x.support, (x m) ^ 2

/-- Rayleigh quotient of `H^{(∞, P)}` on finitely supported Fock states `ℕ →₀ ℝ`. -/
noncomputable def fockBandRayleigh (ℏω EJ lam : ℝ) (P : ℕ) (x : ℕ →₀ ℝ) : ℝ :=
  fockBandQuadraticForm ℏω EJ lam P x / finsuppNormSq x

/-- Infinite-dimensional Courant–Fischer min-max infimum over `(k + 1)`-dimensional subspaces of
finitely supported Fock states `ℕ →₀ ℝ`. -/
noncomputable def fockBandMinMax (ℏω EJ lam : ℝ) (P k : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ F : Submodule ℝ (ℕ →₀ ℝ), Module.finrank ℝ F = k + 1 ∧
    sSup {q : ℝ | ∃ x ∈ F, x ≠ 0 ∧ fockBandRayleigh ℏω EJ lam P x = q} = r}

private noncomputable def embedFinsupp (N : ℕ) : (Fin (N + 1) → ℝ) →ₗ[ℝ] (ℕ →₀ ℝ) where
  toFun v :=
    Finsupp.onFinset (Finset.range (N + 1))
      (fun n ↦ if h : n ≤ N then v ⟨n, Nat.lt_succ_of_le h⟩ else 0)
      fun n hn ↦ Finset.mem_range.mpr (by
        by_contra h; simp [show ¬ n ≤ N by omega] at hn)
  map_add' u v := by ext n; by_cases h : n ≤ N <;> simp [h]
  map_smul' c v := by ext n; by_cases h : n ≤ N <;> simp [h]

private lemma embedFinsupp_injective (N : ℕ) : Function.Injective (embedFinsupp N) := by
  intro u v huv; ext i
  have hi : i.1 ≤ N := Nat.lt_succ_iff.mp i.2
  simpa [embedFinsupp, hi] using congrArg (fun f : ℕ →₀ ℝ ↦ f i.1) huv

private lemma fockBandRayleigh_embedFinsupp (ℏω EJ lam : ℝ) (N P : ℕ) (v : Fin (N + 1) → ℝ) :
    fockBandRayleigh ℏω EJ lam P (embedFinsupp N v) =
      Matrix.rayleighQuotient (truncatedHamiltonian ℏω EJ lam N P) v := by
  have hsub : (embedFinsupp N v).support ⊆ Finset.range (N + 1) := by
    dsimp [embedFinsupp]; exact Finsupp.support_onFinset_subset
  have hnorm : finsuppNormSq (embedFinsupp N v) = v ⬝ᵥ v := by
    rw [finsuppNormSq, Finset.sum_subset hsub (fun m _ hm ↦ by
      rw [Finsupp.notMem_support_iff.mp hm]; simp), Finset.sum_range]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm : m.1 ≤ N := Nat.lt_succ_iff.mp m.2
    simp [embedFinsupp, hm, sq]
  have hquad : fockBandQuadraticForm ℏω EJ lam P (embedFinsupp N v) =
      v ⬝ᵥ truncatedHamiltonian ℏω EJ lam N P *ᵥ v := by
    have h1 : ∑ m ∈ (embedFinsupp N v).support, (m : ℝ) * ℏω * (embedFinsupp N v m) ^ 2 =
        ∑ m : Fin (N + 1), (m.1 : ℝ) * ℏω * (v m) ^ 2 := by
      rw [Finset.sum_subset hsub (fun m _ hm ↦ by
        rw [Finsupp.notMem_support_iff.mp hm]; simp), Finset.sum_range]
      refine Finset.sum_congr rfl fun m _ ↦ by
        simp [embedFinsupp, Nat.lt_succ_iff.mp m.2]
    have h2 : ∑ m ∈ (embedFinsupp N v).support, ∑ n ∈ (embedFinsupp N v).support,
        (if Int.natAbs ((m : ℤ) - (n : ℤ)) ≤ 2 * P then cosineMatrixElem lam m n else 0) *
          embedFinsupp N v m * embedFinsupp N v n =
        ∑ m : Fin (N + 1), ∑ n : Fin (N + 1),
          (if Int.natAbs ((m.1 : ℤ) - (n.1 : ℤ)) ≤ 2 * P then
            cosineMatrixElem lam m.1 n.1 else 0) * v m * v n := by
      rw [Finset.sum_subset hsub (fun m _ hm ↦ by
        rw [Finsupp.notMem_support_iff.mp hm]; simp)]
      trans ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
        (if Int.natAbs ((m : ℤ) - (n : ℤ)) ≤ 2 * P then cosineMatrixElem lam m n else 0) *
          embedFinsupp N v m * embedFinsupp N v n
      · refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_subset hsub fun n _ hn ↦ by
          rw [Finsupp.notMem_support_iff.mp hn]; simp
      · rw [Finset.sum_range]; refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_range]; refine Finset.sum_congr rfl fun n _ ↦ by
          simp [embedFinsupp, Nat.lt_succ_iff.mp m.2, Nat.lt_succ_iff.mp n.2]
    rw [fockBandQuadraticForm, h1, h2]
    simp only [dotProduct, Matrix.mulVec, truncatedHamiltonian_apply, Finset.mul_sum, sub_mul,
      mul_sub, Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_eq_single m]
      · simp [sq]; ring
      · intro n _ hnm; simp [Ne.symm hnm]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      refine Finset.sum_congr rfl fun n _ ↦ by ring
  rw [fockBandRayleigh, Matrix.rayleighQuotient_def, hnorm, hquad]

private lemma exists_cutoff_of_finrank_eq {k : ℕ} {F : Submodule ℝ (ℕ →₀ ℝ)}
    (hF : Module.finrank ℝ F = k + 1) :
    ∃ N : ℕ, k ≤ N ∧ ∃ G : Submodule ℝ (Fin (N + 1) → ℝ),
      G.map (embedFinsupp N) = F ∧ Module.finrank ℝ G = k + 1 := by
  have : FiniteDimensional ℝ F := Module.finite_of_finrank_pos (by omega)
  let b := Module.finBasisOfFinrankEq ℝ F hF
  let N : ℕ := max k (Finset.univ.sup fun i : Fin (k + 1) ↦ (b i).1.support.sup id)
  have hFr : F ≤ LinearMap.range (embedFinsupp N) := fun x hx ↦ by
    have hmem : ∀ m ∈ x.support, m ≤ N := fun m hm ↦ by
      have hx_eq : (⟨x, hx⟩ : F) = ∑ i : Fin (k + 1), b.repr ⟨x, hx⟩ i • b i :=
        (b.sum_repr _).symm
      have hsum_apply : ∀ (s : Finset (Fin (k + 1))) (g : Fin (k + 1) → ℕ →₀ ℝ),
          (∑ i ∈ s, g i) m = ∑ i ∈ s, g i m := fun s g ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a t ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
      have hval : x m = ∑ i : Fin (k + 1), b.repr ⟨x, hx⟩ i * (b i).1 m := by
        have hcoe : x m = (∑ i : Fin (k + 1), b.repr ⟨x, hx⟩ i • (b i : ℕ →₀ ℝ)) m := by
          have h1 := congrArg (fun y : F ↦ y.1 m) hx_eq
          rwa [Submodule.coe_sum] at h1
        rw [hcoe, hsum_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Finsupp.smul_apply, smul_eq_mul]
      obtain ⟨i, _, hi⟩ : ∃ i ∈ (Finset.univ : Finset (Fin (k + 1))),
          b.repr ⟨x, hx⟩ i * (b i).1 m ≠ 0 := by
        by_contra hall; push Not at hall
        exact Finsupp.mem_support_iff.mp hm (hval.trans (Finset.sum_eq_zero hall))
      have hmi : m ∈ (b i).1.support := Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hi)
      exact (Finset.le_sup (f := id) hmi).trans
        ((Finset.le_sup (f := fun j : Fin (k + 1) ↦ (b j).1.support.sup id)
          (Finset.mem_univ i)).trans (le_max_right _ _))
    refine ⟨fun j ↦ x j.1, ?_⟩
    ext m
    by_cases hm : m ≤ N
    · simp [embedFinsupp, hm]
    · simp only [embedFinsupp, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.onFinset_apply, hm,
        ↓reduceDIte]
      by_contra hnz
      exact hm (hmem m (Finsupp.mem_support_iff.mpr (Ne.symm hnz)))
  let G : Submodule ℝ (Fin (N + 1) → ℝ) := F.comap (embedFinsupp N)
  have hGmap : G.map (embedFinsupp N) = F := by
    rw [Submodule.map_comap_eq, inf_eq_right]; exact hFr
  have hGdim : Module.finrank ℝ G = k + 1 := by
    have h := (Submodule.equivMapOfInjective (embedFinsupp N)
      (embedFinsupp_injective N) G).finrank_eq
    rwa [hGmap, hF] at h
  exact ⟨N, le_max_left _ _, G, hGmap, hGdim⟩

/-- **Theorem 6.8(iii-c): Infinite-dimensional Courant–Fischer variational characterization**:
`variationalEigenvalue` equals the min-max infimum of `fockBandRayleigh` over
`(k + 1)`-dimensional subspaces of finitely supported Fock states `ℕ →₀ ℝ`. -/
theorem variationalEigenvalue_eq_fockBandMinMax {ℏω : ℝ} (hω : 0 ≤ ℏω)
    (EJ lam : ℝ) (P k : ℕ) :
    variationalEigenvalue ℏω EJ lam P k = fockBandMinMax ℏω EJ lam P k := by
  let S_inf : Set ℝ := {r : ℝ | ∃ F : Submodule ℝ (ℕ →₀ ℝ), Module.finrank ℝ F = k + 1 ∧
    sSup {q : ℝ | ∃ x ∈ F, x ≠ 0 ∧ fockBandRayleigh ℏω EJ lam P x = q} = r}
  have hmap_sup : ∀ (N : ℕ) (G : Submodule ℝ (Fin (N + 1) → ℝ)),
      sSup {q : ℝ | ∃ x ∈ G.map (embedFinsupp N), x ≠ 0 ∧ fockBandRayleigh ℏω EJ lam P x = q} =
        Matrix.subspaceSupNonZero (Matrix.rayleighQuotient (truncatedHamiltonian ℏω EJ lam N P))
          G := fun N G ↦ by
    rw [Matrix.subspaceSupNonZero_def]
    congr 1; ext q
    simp only [Set.mem_ofPred_eq, Submodule.mem_map]
    refine ⟨fun ⟨_, ⟨v, hvG, rfl⟩, hne, hq⟩ ↦
      ⟨v, hvG, fun hv0 ↦ hne (by simp [hv0]), (fockBandRayleigh_embedFinsupp ..).symm.trans hq⟩,
      fun ⟨v, hvG, hv0, hq⟩ ↦ ⟨embedFinsupp N v, ⟨v, hvG, rfl⟩,
        fun h0 ↦ hv0 (embedFinsupp_injective N (h0.trans (map_zero _).symm)),
        (fockBandRayleigh_embedFinsupp ..).trans hq⟩⟩
  have hlow_sub : ∀ (N : ℕ) (G : Submodule ℝ (Fin (N + 1) → ℝ)), Module.finrank ℝ G = k + 1 →
      -(|EJ| * (2 * P + 1 : ℝ)) ≤
        Matrix.subspaceSupNonZero (Matrix.rayleighQuotient (truncatedHamiltonian ℏω EJ lam N P))
          G := fun N G hGk ↦ by
    have hH := isHermitian_truncatedHamiltonian ℏω EJ lam N P
    obtain ⟨v, hvG, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := G) fun hbot ↦ by
      rw [hbot, finrank_bot] at hGk; omega
    exact ((Matrix.le_rayleighQuotient_iff hv0).mpr
      (quadraticForm_truncatedHamiltonian_ge hω EJ lam N P v)).trans
      (le_csSup (hH.bddAbove_rayleighQuotient G) ⟨v, hvG, hv0, rfl⟩)
  have hS_ne : S_inf.Nonempty := by
    refine ⟨_, (⊤ : Submodule ℝ (Fin (k + 1) → ℝ)).map (embedFinsupp k), ?_, rfl⟩
    have htop := (Submodule.equivMapOfInjective (embedFinsupp k)
      (embedFinsupp_injective k) ⊤).finrank_eq
    rw [← htop, finrank_top, Module.finrank_pi, Fintype.card_fin]
  have hS_bdd : BddBelow S_inf := by
    refine ⟨-(|EJ| * (2 * P + 1 : ℝ)), ?_⟩
    rintro _ ⟨F, hFk, rfl⟩
    obtain ⟨N, _, G, hGmap, hGdim⟩ := exists_cutoff_of_finrank_eq hFk
    rw [← hGmap, hmap_sup N G]
    exact hlow_sub N G hGdim
  refine le_antisymm ?_ ?_
  · refine le_csInf hS_ne ?_
    rintro _ ⟨F, hFk, rfl⟩
    obtain ⟨N, hkN, G, hGmap, hGdim⟩ := exists_cutoff_of_finrank_eq hFk
    rw [← hGmap, hmap_sup N G]
    have hH := isHermitian_truncatedHamiltonian ℏω EJ lam N P
    have hcf := hH.eigenvaluesInc_eq_minMaxFunctional
      (Fin.cast (Fintype.card_fin (N + 1)).symm ⟨k, by omega⟩)
    have hval : (Fin.cast (Fintype.card_fin (N + 1)).symm ⟨k, by omega⟩ :
        Fin (Fintype.card (Fin (N + 1)))).1 = k := rfl
    rw [hval, Matrix.minMaxFunctional_def] at hcf
    have hbddG : BddBelow {r : ℝ | ∃ G' : Submodule ℝ (Fin (N + 1) → ℝ),
        Module.finrank ℝ G' = k + 1 ∧
        Matrix.subspaceSupNonZero (Matrix.rayleighQuotient (truncatedHamiltonian ℏω EJ lam N P))
          G' = r} :=
      ⟨-(|EJ| * (2 * P + 1 : ℝ)), by rintro _ ⟨G', hG'k, rfl⟩; exact hlow_sub N G' hG'k⟩
    exact (variationalEigenvalue_le_truncatedEigenvalue hω EJ lam hkN).trans
      (hcf.trans_le (csInf_le hbddG ⟨G, hGdim, rfl⟩))
  · refine le_ciInf fun m ↦ ?_
    let N := k + m
    have hH := isHermitian_truncatedHamiltonian ℏω EJ lam N P
    have hcf := hH.eigenvaluesInc_eq_minMaxFunctional
      (Fin.cast (Fintype.card_fin (N + 1)).symm ⟨k, by omega⟩)
    have hval : (Fin.cast (Fintype.card_fin (N + 1)).symm ⟨k, by omega⟩ :
        Fin (Fintype.card (Fin (N + 1)))).1 = k := rfl
    rw [hval, Matrix.minMaxFunctional_def] at hcf
    rw [truncatedEigenvalue_def, hcf]
    have hneG : {r : ℝ | ∃ G : Submodule ℝ (Fin (N + 1) → ℝ), Module.finrank ℝ G = k + 1 ∧
        Matrix.subspaceSupNonZero (Matrix.rayleighQuotient (truncatedHamiltonian ℏω EJ lam N P))
          G = r}.Nonempty := by
      obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank
        (by rw [Module.finrank_pi, Fintype.card_fin]; omega :
          k + 1 ≤ Module.finrank ℝ (Fin (N + 1) → ℝ))
      exact ⟨_, Submodule.span ℝ (Set.range v),
        by rw [finrank_span_eq_card hv, Fintype.card_fin], rfl⟩
    refine le_csInf hneG ?_
    rintro _ ⟨G, hGk, rfl⟩
    rw [← hmap_sup N G]
    refine csInf_le hS_bdd ⟨G.map (embedFinsupp N), ?_, rfl⟩
    rw [← (Submodule.equivMapOfInjective (embedFinsupp N)
      (embedFinsupp_injective N) G).finrank_eq, hGk]

/-! ## Section 4: A Posteriori Projector Leakage Error Bound (Lemma 6.9) -/

/-- Projector leakage `η = ∑_{n > N - 2P} |⟨n | ψ⟩|²` written without `ℕ` subtraction as
`∑_{n : N < n + 2P} (ψ n)²` (Lemma 6.9). -/
def projectorLeakage (N P : ℕ) (ψ : Fin (N + 1) → ℝ) : ℝ :=
  ∑ n : Fin (N + 1), if N < n.1 + 2 * P then (ψ n) ^ 2 else 0

/-- Zero-padding embedding of a Fock vector from `Fin (N + 1)` into `Fin (M + 1)`. -/
def embedVec (N M : ℕ) (ψ : Fin (N + 1) → ℝ) : Fin (M + 1) → ℝ :=
  fun n ↦ if h : n.1 < N + 1 then ψ ⟨n.1, h⟩ else 0

theorem projectorLeakage_nonneg (N P : ℕ) (ψ : Fin (N + 1) → ℝ) :
    0 ≤ projectorLeakage N P ψ :=
  Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

private lemma sum_fin_prefix_of_eq_zero {N M : ℕ} (hNM : N ≤ M) {f : Fin (M + 1) → ℝ}
    (hf : ∀ m : Fin (M + 1), ¬ m.1 < N + 1 → f m = 0) :
    ∑ m : Fin (M + 1), f m = ∑ n : Fin (N + 1), f ⟨n.1, by omega⟩ := by
  have hflt : ∑ m : Fin (M + 1), f m =
      ∑ m ∈ Finset.univ.filter (fun m : Fin (M + 1) ↦ m.1 < N + 1), f m := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun m _ ↦ by by_cases h : m.1 < N + 1 <;> simp [h, hf]
  rw [hflt]
  exact Finset.sum_bij (fun m hm ↦ ⟨m.1, (Finset.mem_filter.mp hm).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (N + 1) → ℕ) h))
    (fun n _ ↦ ⟨⟨n.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, n.2⟩, rfl⟩)
    (fun _ _ ↦ rfl)

/-- **Lemma 6.9(i): Exact leakage residual bound**: for any eigenpair `(E, ψ)` of `H^{(N, P)}`
and any larger Fock cutoff `M ≥ N`, the squared residual norm of the embedded vector is bounded by
`(2P |EJ|)² η`. -/
theorem residual_norm_sq_le_projectorLeakage (ℏω EJ lam E : ℝ) {N M P : ℕ} (hNM : N ≤ M)
    {ψ : Fin (N + 1) → ℝ} (heig : truncatedHamiltonian ℏω EJ lam N P *ᵥ ψ = E • ψ) :
    ∑ m : Fin (M + 1),
        ((truncatedHamiltonian ℏω EJ lam M P *ᵥ embedVec N M ψ - E • embedVec N M ψ) m) ^ 2 ≤
      ((2 * P : ℝ) * |EJ|) ^ 2 * projectorLeakage N P ψ := by
  let ψM := embedVec N M ψ
  have hmul_eq : ∀ m : Fin (M + 1),
      (truncatedHamiltonian ℏω EJ lam M P *ᵥ ψM) m =
        ∑ n : Fin (N + 1),
          truncatedHamiltonian ℏω EJ lam M P m ⟨n.1, by omega⟩ * ψ n := fun m ↦ by
    rw [Matrix.mulVec, dotProduct, sum_fin_prefix_of_eq_zero hNM (fun n hn ↦ by
      simp [ψM, embedVec, hn])]
    exact Finset.sum_congr rfl fun n _ ↦ by simp [ψM, embedVec, n.2]
  have hzero_le : ∀ m : Fin (M + 1), m.1 < N + 1 →
      (truncatedHamiltonian ℏω EJ lam M P *ᵥ ψM - E • ψM) m = 0 := fun m hm ↦ by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hmul_eq m]
    have hrow : ∑ n : Fin (N + 1),
        truncatedHamiltonian ℏω EJ lam M P m ⟨n.1, by omega⟩ * ψ n =
        (truncatedHamiltonian ℏω EJ lam N P *ᵥ ψ) ⟨m.1, hm⟩ := by
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun n _ ↦ by
        congr 1; simp only [truncatedHamiltonian_apply, Fin.ext_iff]
    rw [hrow, heig]; simp [ψM, embedVec, hm]
  let Srow : Fin (M + 1) → Finset (Fin (N + 1)) := fun m ↦
    Finset.univ.filter fun n ↦ m.1 ≤ n.1 + 2 * P
  have hrow_card : ∀ m : Fin (M + 1), N < m.1 → (Srow m).card ≤ 2 * P := fun m hm ↦ by
    let f : {n : Fin (N + 1) // n ∈ Srow m} → Fin (2 * P) := fun ⟨n, hn⟩ ↦
      ⟨m.1 - 1 - n.1, by
        simp only [Srow, Finset.mem_filter, Finset.mem_univ, true_and] at hn; omega⟩
    have hf : Function.Injective f := fun ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩ heq ↦ by
      simp only [Srow, Finset.mem_filter, Finset.mem_univ, true_and] at hn₁ hn₂
      have hv : m.1 - 1 - n₁.1 = m.1 - 1 - n₂.1 := congrArg Fin.val heq
      have hval : n₁.1 = n₂.1 := by omega
      exact Subtype.ext (Fin.ext hval)
    simpa [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f hf
  have hrow_bd : ∀ m : Fin (M + 1),
      ((truncatedHamiltonian ℏω EJ lam M P *ᵥ ψM - E • ψM) m) ^ 2 ≤
        if N < m.1 then (2 * P : ℝ) * EJ ^ 2 * ∑ n ∈ Srow m, (ψ n) ^ 2 else 0 := fun m ↦ by
    by_cases hm : N < m.1
    · simp only [hm, ↓reduceIte, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hmul_eq m]
      rw [show ψM m = 0 by simp [ψM, embedVec, show ¬ m.1 < N + 1 by omega], mul_zero, sub_zero]
      have hsum : ∑ n : Fin (N + 1), truncatedHamiltonian ℏω EJ lam M P m ⟨n.1, by omega⟩ * ψ n =
          -EJ * ∑ n ∈ Srow m, cosineMatrixElem lam m.1 n.1 * ψ n := by
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hne : m ≠ ⟨n.1, by omega⟩ := fun h ↦ by
          have := congrArg Fin.val h; dsimp at this; omega
        have habs : Int.natAbs ((m.1 : ℤ) - (n.1 : ℤ)) ≤ 2 * P ↔ m.1 ≤ n.1 + 2 * P := by omega
        by_cases hle : m.1 ≤ n.1 + 2 * P
        · simp [hne, habs.mpr hle, hle]; ring
        · simp [hne, mt habs.mp hle, hle]
      rw [hsum, mul_pow, neg_sq]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Srow m) (fun _ ↦ (1 : ℝ))
        (fun n ↦ cosineMatrixElem lam m.1 n.1 * ψ n)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
      have hcos : ∑ n ∈ Srow m, (cosineMatrixElem lam m.1 n.1 * ψ n) ^ 2 ≤
          ∑ n ∈ Srow m, (ψ n) ^ 2 := Finset.sum_le_sum fun n _ ↦ by
        rw [mul_pow]
        have hc : (cosineMatrixElem lam m.1 n.1) ^ 2 ≤ 1 := by
          rw [← sq_abs]
          nlinarith [abs_cosineMatrixElem_le_one lam m.1 n.1,
            abs_nonneg (cosineMatrixElem lam m.1 n.1)]
        nlinarith [sq_nonneg (cosineMatrixElem lam m.1 n.1), sq_nonneg (ψ n)]
      have hstep : (∑ n ∈ Srow m, cosineMatrixElem lam m.1 n.1 * ψ n) ^ 2 ≤
          (2 * P : ℝ) * ∑ n ∈ Srow m, (ψ n) ^ 2 :=
        hcs.trans ((mul_le_mul_of_nonneg_left hcos (Nat.cast_nonneg _)).trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hrow_card m hm)
            (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
      nlinarith [sq_nonneg EJ]
    · simp only [hm, ↓reduceIte, hzero_le m (by omega)]; norm_num
  let Scol : Fin (N + 1) → Finset (Fin (M + 1)) := fun n ↦
    Finset.univ.filter fun m ↦ N < m.1 ∧ m.1 ≤ n.1 + 2 * P
  have hcol_card : ∀ n : Fin (N + 1), (Scol n).card ≤ 2 * P := fun n ↦ by
    let f : {m : Fin (M + 1) // m ∈ Scol n} → Fin (2 * P) := fun ⟨m, hm⟩ ↦
      ⟨m.1 - (N + 1), by
        simp only [Scol, Finset.mem_filter, Finset.mem_univ, true_and] at hm; omega⟩
    have hf : Function.Injective f := fun ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ heq ↦ by
      simp only [Scol, Finset.mem_filter, Finset.mem_univ, true_and] at hm₁ hm₂
      have hv : m₁.1 - (N + 1) = m₂.1 - (N + 1) := congrArg Fin.val heq
      have hval : m₁.1 = m₂.1 := by omega
      exact Subtype.ext (Fin.ext hval)
    simpa [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective f hf
  calc ∑ m : Fin (M + 1), ((truncatedHamiltonian ℏω EJ lam M P *ᵥ ψM - E • ψM) m) ^ 2
      ≤ ∑ m : Fin (M + 1),
          if N < m.1 then (2 * P : ℝ) * EJ ^ 2 * ∑ n ∈ Srow m, (ψ n) ^ 2 else 0 :=
        Finset.sum_le_sum fun m _ ↦ hrow_bd m
    _ = (2 * P : ℝ) * EJ ^ 2 * ∑ n : Fin (N + 1), ((Scol n).card : ℝ) * (ψ n) ^ 2 := by
        have hl : (∑ m : Fin (M + 1),
            if N < m.1 then (2 * P : ℝ) * EJ ^ 2 * ∑ n ∈ Srow m, (ψ n) ^ 2 else 0) =
            (2 * P : ℝ) * EJ ^ 2 * ∑ m : Fin (M + 1), ∑ n : Fin (N + 1),
              if N < m.1 ∧ m.1 ≤ n.1 + 2 * P then (ψ n) ^ 2 else 0 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ ↦ by
            by_cases hm : N < m.1 <;> simp [hm, Srow, Finset.sum_filter]
        rw [hl, Finset.sum_comm]; congr 1
        exact Finset.sum_congr rfl fun n _ ↦ by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * P : ℝ) * EJ ^ 2 * ∑ n : Fin (N + 1),
          if N < n.1 + 2 * P then (2 * P : ℝ) * (ψ n) ^ 2 else 0 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ ?_) (by positivity)
        by_cases hn : N < n.1 + 2 * P
        · simp only [hn, ↓reduceIte]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcol_card n) (sq_nonneg _)
        · simp only [hn, ↓reduceIte]
          have hemp : Scol n = ∅ :=
            Finset.filter_eq_empty_iff.mpr fun m _ ⟨h1, h2⟩ ↦ hn (lt_of_lt_of_le h1 h2)
          simp [hemp]
    _ = ((2 * P : ℝ) * |EJ|) ^ 2 * projectorLeakage N P ψ := by
        have hr : ∑ n : Fin (N + 1), (if N < n.1 + 2 * P then (2 * P : ℝ) * (ψ n) ^ 2 else 0) =
            (2 * P : ℝ) * projectorLeakage N P ψ := by
          rw [projectorLeakage, Finset.mul_sum]
          exact Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> ring
        rw [hr, mul_pow, sq_abs]; ring

/-- **Lemma 6.9(ii): A posteriori spectral distance bound**: if `ψ` is a normalized eigenvector
of `H^{(N, P)}` with eigenvalue `E`, then every larger truncation `H^{(M, P)}` (`M ≥ N`) has an
eigenvalue `E'` within `(2P |EJ|) √η` of `E`. -/
theorem exists_eigenvalue_dist_le_sqrt_projectorLeakage (ℏω EJ lam E : ℝ) {N M P : ℕ}
    (hNM : N ≤ M) {ψ : Fin (N + 1) → ℝ}
    (heig : truncatedHamiltonian ℏω EJ lam N P *ᵥ ψ = E • ψ)
    (hnorm : ∑ n : Fin (N + 1), (ψ n) ^ 2 = 1) :
    ∃ j : Fin (M + 1),
      |truncatedEigenvalue ℏω EJ lam M P j - E| ≤
        (2 * P : ℝ) * |EJ| * Real.sqrt (projectorLeakage N P ψ) := by
  let H := truncatedHamiltonian ℏω EJ lam M P
  have hH := isHermitian_truncatedHamiltonian ℏω EJ lam M P
  let v : EuclideanSpace ℝ (Fin (M + 1)) := WithLp.toLp 2 (embedVec N M ψ)
  have hv_sq : ‖v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, sum_fin_prefix_of_eq_zero hNM (fun m hm ↦ by
      simp [v, embedVec, hm])]
    exact (Finset.sum_congr rfl fun n _ ↦ by
      simp [v, embedVec, n.2, Real.norm_eq_abs, sq_abs]).trans hnorm
  let b := hH.eigenvectorBasis
  have hparseval_v : ∑ i : Fin (M + 1), ‖b.repr v i‖ ^ 2 = 1 := by
    have := b.sum_sq_norm_inner_right v
    simp_rw [← b.repr_apply_apply] at this; rw [this, hv_sq]
  let r : EuclideanSpace ℝ (Fin (M + 1)) :=
    WithLp.toLp 2 (H *ᵥ embedVec N M ψ - E • embedVec N M ψ)
  have hr_repr : ∀ i : Fin (M + 1), b.repr r i = (hH.eigenvalues i - E) * b.repr v i := fun i ↦ by
    rw [b.repr_apply_apply, b.repr_apply_apply]
    have hinner : ∀ x y : EuclideanSpace ℝ (Fin (M + 1)), inner ℝ x y = x.ofLp ⬝ᵥ y.ofLp :=
      fun x y ↦ by simp [PiLp.inner_apply, dotProduct, mul_comm]
    rw [hinner, hinner]
    change (⇑(b i)) ⬝ᵥ (H *ᵥ embedVec N M ψ - E • embedVec N M ψ) =
      (hH.eigenvalues i - E) * ((⇑(b i)) ⬝ᵥ embedVec N M ψ)
    have hHsym : Hᵀ = H := by simpa [conjTranspose_eq_transpose_of_trivial] using hH.eq
    rw [dotProduct_sub, dotProduct_smul, dotProduct_mulVec, ← mulVec_transpose, hHsym,
      hH.mulVec_eigenvectorBasis i, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    ring
  have hparseval_r : ∑ i : Fin (M + 1), (hH.eigenvalues i - E) ^ 2 * ‖b.repr v i‖ ^ 2 =
      ∑ m : Fin (M + 1), ((H *ᵥ embedVec N M ψ - E • embedVec N M ψ) m) ^ 2 := by
    have h1 := b.sum_sq_norm_inner_right r
    simp_rw [← b.repr_apply_apply, hr_repr, norm_mul, mul_pow, Real.norm_eq_abs, sq_abs] at h1
    simp_rw [Real.norm_eq_abs, sq_abs]
    rw [h1, EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun m _ ↦ by simp [r, Real.norm_eq_abs, sq_abs]
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ
    (fun i : Fin (M + 1) ↦ |hH.eigenvalues i - E|) Finset.univ_nonempty
  have hsq_le : (hH.eigenvalues i₀ - E) ^ 2 ≤
      ((2 * P : ℝ) * |EJ|) ^ 2 * projectorLeakage N P ψ :=
    calc (hH.eigenvalues i₀ - E) ^ 2
        = ∑ i : Fin (M + 1), (hH.eigenvalues i₀ - E) ^ 2 * ‖b.repr v i‖ ^ 2 := by
          rw [← Finset.mul_sum, hparseval_v, mul_one]
      _ ≤ ∑ i : Fin (M + 1), (hH.eigenvalues i - E) ^ 2 * ‖b.repr v i‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
            (by rw [← sq_abs (hH.eigenvalues i₀ - E), ← sq_abs (hH.eigenvalues i - E)]
                exact pow_le_pow_left₀ (abs_nonneg _) (hi₀ i (Finset.mem_univ _)) 2) (sq_nonneg _)
      _ = ∑ m : Fin (M + 1), ((H *ᵥ embedVec N M ψ - E • embedVec N M ψ) m) ^ 2 := hparseval_r
      _ ≤ ((2 * P : ℝ) * |EJ|) ^ 2 * projectorLeakage N P ψ :=
          residual_norm_sq_le_projectorLeakage ℏω EJ lam E hNM heig
  let e : Fin (Fintype.card (Fin (M + 1))) ≃ Fin (M + 1) :=
    Fintype.equivOfCardEq (Fintype.card_fin _)
  let j : Fin (M + 1) := Fin.cast (Fintype.card_fin (M + 1)) (e.symm i₀).rev
  have hj : truncatedEigenvalue ℏω EJ lam M P j = hH.eigenvalues i₀ := by
    rw [truncatedEigenvalue_def]
    have hcast : Fin.cast (Fintype.card_fin (M + 1)).symm j = (e.symm i₀).rev := Fin.ext rfl
    rw [hcast, hH.eigenvaluesInc_rev_eq_eigenvalues₀]; rfl
  refine ⟨j, ?_⟩
  rw [hj]
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)] at hsqrt
  exact hsqrt

/-! ## Section 5: Two-Truncation Error Bound via Weyl's Inequality (Theorem 6.10) -/

/-- **Weyl's perturbation bound** for ascending eigenvalues of real symmetric matrices in `ℓ²`
operator norm. -/
theorem abs_eigenvaluesInc_sub_le_l2_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (k : Fin (Fintype.card ι)) :
    |hA.eigenvaluesInc k - hB.eigenvaluesInc k| ≤
      @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm (A - B) := by
  rw [hA.eigenvaluesInc_def, hB.eigenvaluesInc_def]
  exact hA.abs_eigenvalues₀_sub_le_norm hB k.rev

open scoped Matrix.Norms.Frobenius in
/-- **Weyl bandwidth perturbation bound** on `H^{(N, ∞)}` vs. `H^{(N, P)}`:
`|E_k^{(N, ∞)} - E_k^{(N, P)}| ≤ ‖H^{(N, ∞)} - H^{(N, P)}‖_op ≤ ‖H^{(N, ∞)} - H^{(N, P)}‖_F`. -/
theorem abs_fullBandwidthEigenvalue_sub_truncatedEigenvalue_le (ℏω EJ lam : ℝ) (N P : ℕ)
    (k : Fin (N + 1)) :
    |fullBandwidthEigenvalue ℏω EJ lam N k - truncatedEigenvalue ℏω EJ lam N P k| ≤
        @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm
          (fullBandwidthHamiltonian ℏω EJ lam N - truncatedHamiltonian ℏω EJ lam N P) ∧
      @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm
          (fullBandwidthHamiltonian ℏω EJ lam N - truncatedHamiltonian ℏω EJ lam N P) ≤
        ‖fullBandwidthHamiltonian ℏω EJ lam N - truncatedHamiltonian ℏω EJ lam N P‖ :=
  ⟨abs_eigenvaluesInc_sub_le_l2_opNorm
      (isHermitian_fullBandwidthHamiltonian ℏω EJ lam N)
      (isHermitian_truncatedHamiltonian ℏω EJ lam N P)
      (Fin.cast (Fintype.card_fin (N + 1)).symm k),
    bandwidth_convergence_opNorm_le_frobenius ℏω EJ lam N P⟩

open scoped Matrix.Norms.Frobenius in
/-- **Theorem 6.10: Two-truncation total eigenvalue error bound** (Eq. 1604): triangle
decomposition into Fock-cutoff error and bandwidth-truncation error, with the bandwidth error
bounded via Weyl's inequality and the Hilbert–Schmidt norm. -/
theorem two_truncation_error_bound (ℏω EJ lam : ℝ) (N P : ℕ) (k : Fin (N + 1)) (E : ℝ) :
    |E - truncatedEigenvalue ℏω EJ lam N P k| ≤
        |E - fullBandwidthEigenvalue ℏω EJ lam N k| +
          |fullBandwidthEigenvalue ℏω EJ lam N k - truncatedEigenvalue ℏω EJ lam N P k| ∧
      |E - truncatedEigenvalue ℏω EJ lam N P k| ≤
        |E - fullBandwidthEigenvalue ℏω EJ lam N k| +
          @Norm.norm _ Matrix.instL2OpNormedAddCommGroup.toNorm
            (fullBandwidthHamiltonian ℏω EJ lam N - truncatedHamiltonian ℏω EJ lam N P) ∧
      |E - truncatedEigenvalue ℏω EJ lam N P k| ≤
        |E - fullBandwidthEigenvalue ℏω EJ lam N k| +
          ‖fullBandwidthHamiltonian ℏω EJ lam N - truncatedHamiltonian ℏω EJ lam N P‖ := by
  have htri : |E - truncatedEigenvalue ℏω EJ lam N P k| ≤
      |E - fullBandwidthEigenvalue ℏω EJ lam N k| +
        |fullBandwidthEigenvalue ℏω EJ lam N k - truncatedEigenvalue ℏω EJ lam N P k| := by
    calc |E - truncatedEigenvalue ℏω EJ lam N P k|
        = |(E - fullBandwidthEigenvalue ℏω EJ lam N k) +
            (fullBandwidthEigenvalue ℏω EJ lam N k - truncatedEigenvalue ℏω EJ lam N P k)| := by
          ring_nf
      _ ≤ _ := abs_add_le _ _
  obtain ⟨hweyl, hfrob⟩ := abs_fullBandwidthEigenvalue_sub_truncatedEigenvalue_le ℏω EJ lam N P k
  exact ⟨htri, htri.trans (add_le_add_right hweyl _),
    (htri.trans (add_le_add_right hweyl _)).trans (add_le_add_right hfrob _)⟩

end Papers.arxiv_2601_04407
