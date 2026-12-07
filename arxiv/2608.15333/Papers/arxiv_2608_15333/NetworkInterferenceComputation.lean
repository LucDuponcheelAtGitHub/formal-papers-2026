module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinglong Zhao, "Optimal Control Variates
   for Survey Sampling and Causal Inference", arXiv:2608.15333 (v2),
   https://arxiv.org/abs/2608.15333v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_15333.NetworkInterferenceOptimality

import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Order.Monotone.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Spectral `1/2`-Approximation and Alternating Local Search under Network Interference

Formalizes the principal-eigenvector block-diagonal split, the
spectral `1/2`-approximation guarantee (Theorem 5), the alternating local
search heuristic (Algorithm 1), its monotone convergence
guarantee (Theorem 6), and the self-normalized plug-in
coefficients from Sections 3.6 and 4.2 of Jinglong
Zhao, *"Optimal Control Variates for Survey Sampling and Causal Inference"* (`arXiv:2608.15333v2`),
under standard Lean axioms.

## Main declarations

- Section 3.6 spectral `1/2`-approximation: `netApproxVec`, `netApproxVec_def`,
  `netApproxBlockBasis`, `netApproxBlockBasis_def`, `isNetBlockDiag_netApproxBlockBasis`,
  `sortedEigenvalue_zero_le_netTraceObj_netApproxBlockBasis`,
  `half_netTraceObj_le_netApproxBlockBasis`.
- Section 3.6 alternating local search & monotone convergence: `netPsi`, `netPsi_def`,
  `netPsi_smul`, `IsAlternatingLocalSearchSeq`, `isAlternatingLocalSearchSeq_def`,
  `exists_max_netPsi_left`, `exists_max_netPsi_right`, `alternatingLocalSearchSeq`,
  `netBlockBasis_alternatingLocalSearchSeq_zero`,
  `isAlternatingLocalSearchSeq_alternatingLocalSearchSeq`, `alternatingLocalSearch_convergence`,
  `alternatingLocalSearchSeq_convergence`.
- Section 4.2 self-normalized plug-in coefficients: `netSelfNormalizedGammaHat`,
  `netSelfNormalizedGammaHat_def`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2608.15333v2`):
- Section 3.6 (`main.tex:1268–1353`): feasible rank-1 split
  (Eq. (11), `main.tex:1290–1294`), Theorem 5 (`main.tex:1299–1305`; proof `main.tex:3739–3809`),
  Algorithm 1 (`main.tex:1323–1337`), and Theorem 6 (`main.tex:1346–1353`; proof
  `main.tex:3812–3841`).
- Section 4.2 (Eq. (12), `main.tex:1418–1427`):
  `netSelfNormalizedGammaHat`.
-/

public section

namespace Papers.arxiv_2608_15333

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix NNReal ProbabilityTheory Topology

/-! ### 1. Spectral `1/2`-Approximation (Section 3.6, Theorem 5) -/

section Computation

private lemma dotProduct_mulVec_left_transpose {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (x : ι → ℝ) (y : κ → ℝ) :
    dotProduct (Aᵀ.mulVec x) y = dotProduct x (A.mulVec y) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]

private lemma dotProduct_mulVec_left_symm {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (x y : ι → ℝ) :
    dotProduct (A.mulVec x) y = dotProduct x (A.mulVec y) := by
  simpa only [hA.eq] using dotProduct_mulVec_left_transpose A x y

/-- Principal-eigenvector rank-1 solution $\widetilde{b} = c \, \Omega^{-1/2} u_1(M)$ to the
unconstrained Rayleigh-quotient relaxation. -/
noncomputable def netApproxVec {n : ℕ} (Ωmat M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (hn : 0 < n) (c : ℝ) : Fin (2 * n) → ℝ :=
  c • (psdInvSqrt Ωmat).mulVec (sortedEigenvector M ⟨0, by omega⟩)
/-- Definitional unfolding of `netApproxVec`. -/
theorem netApproxVec_def {n : ℕ} (Ωmat M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (hn : 0 < n) (c : ℝ) :
    netApproxVec Ωmat M hn c =
      c • (psdInvSqrt Ωmat).mulVec (sortedEigenvector M ⟨0, by omega⟩) := by rfl
@[simp, grind =] theorem netApproxVec_apply {n : ℕ} (Ωmat M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (hn : 0 < n) (c : ℝ) (k : Fin (2 * n)) :
    netApproxVec Ωmat M hn c k =
      c * ((psdInvSqrt Ωmat).mulVec (sortedEigenvector M ⟨0, by omega⟩)) k := by rfl

/-- Feasible block-diagonal basis matrix $\widetilde{B} = \mathrm{diag}(\widetilde{b}_1,
\widetilde{b}_2)$ splitting `netApproxVec Ωmat M hn c` into its two `n`-blocks. -/
noncomputable def netApproxBlockBasis {n : ℕ} (Ωmat M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (hn : 0 < n) (c : ℝ) : Matrix (Fin (2 * n)) (Fin 2) ℝ :=
  netBlockBasis (fun i ↦ netApproxVec Ωmat M hn c (netFirstIdx i))
    (fun i ↦ netApproxVec Ωmat M hn c (netSecondIdx i))
/-- Definitional unfolding of `netApproxBlockBasis`. -/
theorem netApproxBlockBasis_def {n : ℕ} (Ωmat M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (hn : 0 < n) (c : ℝ) :
    netApproxBlockBasis Ωmat M hn c =
      netBlockBasis (fun i ↦ netApproxVec Ωmat M hn c (netFirstIdx i))
        (fun i ↦ netApproxVec Ωmat M hn c (netSecondIdx i)) := by rfl
/-- `netApproxBlockBasis Ωmat M hn c` satisfies the block-diagonal constraint `IsNetBlockDiag`. -/
theorem isNetBlockDiag_netApproxBlockBasis {n : ℕ}
    (Ωmat M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (hn : 0 < n) (c : ℝ) :
    IsNetBlockDiag (netApproxBlockBasis Ωmat M hn c) := by
  exact isNetBlockDiag_netBlockBasis _ _

private lemma mul_psdRangeProj_transpose_mul_self {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) : X * psdRangeProj (Xᵀ * X) = X := by
  have hG : (Xᵀ * X).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self X
  let D : Matrix ι κ ℝ := X - X * psdRangeProj (Xᵀ * X)
  have hDtD : Dᵀ * D = 0 := by
    have hPG : (Xᵀ * X) * psdRangeProj (Xᵀ * X) = Xᵀ * X := self_mul_psdRangeProj hG
    have hGP : psdRangeProj (Xᵀ * X) * (Xᵀ * X) = Xᵀ * X := psdRangeProj_mul_self_right hG
    have hsymP : (psdRangeProj (Xᵀ * X))ᵀ = psdRangeProj (Xᵀ * X) :=
      (isSymm_psdRangeProj (by
        rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose])).eq
    calc (X - X * psdRangeProj (Xᵀ * X))ᵀ * (X - X * psdRangeProj (Xᵀ * X))
      _ = Xᵀ * X - Xᵀ * X * psdRangeProj (Xᵀ * X) - psdRangeProj (Xᵀ * X) * (Xᵀ * X) +
            psdRangeProj (Xᵀ * X) * ((Xᵀ * X) * psdRangeProj (Xᵀ * X)) := by
        simp only [Matrix.transpose_sub, Matrix.transpose_mul, hsymP, Matrix.sub_mul,
          Matrix.mul_sub, Matrix.mul_assoc]; abel
      _ = 0 := by rw [hPG, hGP, sub_self, zero_sub, neg_add_cancel]
  have hD0 : D = 0 := by
    ext k r
    have hdiag : (Dᵀ * D) r r = 0 := by rw [hDtD, Matrix.zero_apply]
    rw [Matrix.mul_apply] at hdiag
    have hsq : ∑ l : ι, (D l r) ^ 2 = 0 := by simpa only [Matrix.transpose_apply, sq] using hdiag
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ sq_nonneg (D l r)).mp
      hsq k (Finset.mem_univ k))
  exact (sub_eq_zero.mp hD0).symm

private lemma netTraceObj_nonneg {N p : ℕ} {Ωmat M : Matrix (Fin N) (Fin N) ℝ}
    (hΩ : Ωmat.PosSemidef) (hM : M.PosSemidef) (B : Matrix (Fin N) (Fin p) ℝ) :
    0 ≤ netTraceObj Ωmat M B := by
  let X := psdSqrt Ωmat * B
  have hG : (Xᵀ * X).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self X
  have hgram : Bᵀ * Ωmat * B = Xᵀ * X := by
    calc Bᵀ * Ωmat * B
      _ = Bᵀ * (psdSqrt Ωmat * psdSqrt Ωmat) * B := by rw [psdSqrt_mul_self hΩ]
      _ = Xᵀ * X := by
        simp only [X, Matrix.transpose_mul, (isSymm_psdSqrt Ωmat).eq, Matrix.mul_assoc]
  have hnum : Bᵀ * psdSqrt Ωmat * M * psdSqrt Ωmat * B = Xᵀ * M * X := by
    simp only [X, Matrix.transpose_mul, (isSymm_psdSqrt Ωmat).eq, Matrix.mul_assoc]
  let S := psdInvSqrt (Xᵀ * X) * (Xᵀ * M * X) * psdInvSqrt (Xᵀ * X)
  have htr : netTraceObj Ωmat M B = S.trace := by
    calc netTraceObj Ωmat M B
      _ = (psdInvSqrt (Xᵀ * X) * (psdInvSqrt (Xᵀ * X) * (Xᵀ * M * X))).trace := by
        rw [netTraceObj_def, hgram, hnum, ← psdInvSqrt_mul_self hG, Matrix.mul_assoc]
      _ = S.trace := by
        simpa only [S, Matrix.mul_assoc] using Matrix.trace_mul_comm (psdInvSqrt (Xᵀ * X))
          (psdInvSqrt (Xᵀ * X) * (Xᵀ * M * X))
  have hXM : (Xᵀ * M * X).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hM.conjTranspose_mul_mul_same X
  have hS : S.PosSemidef := by
    have hform : S = psdInvSqrt (Xᵀ * X) * (Xᵀ * M * X) * (psdInvSqrt (Xᵀ * X))ᴴ := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, (isSymm_psdInvSqrt (Xᵀ * X)).eq]
    rw [hform]; exact hXM.mul_mul_conjTranspose_same (psdInvSqrt (Xᵀ * X))
  rw [htr, Matrix.trace]
  exact Finset.sum_nonneg fun r _ ↦ by simpa using hS.diag_nonneg (i := r)

/-- Principal-eigenvalue lower bound $\lambda_1(M) \le \mathrm{netTraceObj}\ \Omega\ M\
\widetilde{B}$ for the feasible split `netApproxBlockBasis Ωmat M hn c` (`c ≠ 0`). -/
theorem sortedEigenvalue_zero_le_netTraceObj_netApproxBlockBasis {n : ℕ} (hn : 0 < n)
    {Ωmat E M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hΩ : Ωmat.PosSemidef) (hE : E.IsSymm)
    (hM_eq : M = psdSqrt Ωmat * E * psdSqrt Ωmat) (hM : M.PosSemidef) {c : ℝ} (hc : c ≠ 0) :
    sortedEigenvalue M ⟨0, by omega⟩ ≤ netTraceObj Ωmat M (netApproxBlockBasis Ωmat M hn c) := by
  let idx0 : Fin (2 * n) := ⟨0, by omega⟩
  let lam0 := sortedEigenvalue M idx0
  let B_tilde := netApproxBlockBasis Ωmat M hn c
  by_cases hlam0 : 0 < lam0
  · have hlam0' : 0 < sortedEigenvalue (psdSqrt Ωmat * E * psdSqrt Ωmat) idx0 := by rwa [← hM_eq]
    let b_tilde := netApproxVec Ωmat M hn c
    have hB_ones : B_tilde.mulVec ![1, 1] = b_tilde := by
      ext k; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rcases fin_two_mul_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
        simp [B_tilde, b_tilde, netApproxBlockBasis_def]
    let X := psdSqrt Ωmat * B_tilde
    let G := Xᵀ * X
    have hG : G.PosSemidef := by
      simpa only [G, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self X
    have hgram : B_tildeᵀ * Ωmat * B_tilde = G := by
      calc B_tildeᵀ * Ωmat * B_tilde
        _ = B_tildeᵀ * (psdSqrt Ωmat * psdSqrt Ωmat) * B_tilde := by rw [psdSqrt_mul_self hΩ]
        _ = G := by
          simp only [G, X, Matrix.transpose_mul, (isSymm_psdSqrt Ωmat).eq, Matrix.mul_assoc]
    have hnum : B_tildeᵀ * psdSqrt Ωmat * M * psdSqrt Ωmat * B_tilde = Xᵀ * M * X := by
      simp only [X, Matrix.transpose_mul, (isSymm_psdSqrt Ωmat).eq, Matrix.mul_assoc]
    let S := psdInvSqrt G * (Xᵀ * M * X) * psdInvSqrt G
    have htr : netTraceObj Ωmat M B_tilde = S.trace := by
      calc netTraceObj Ωmat M B_tilde
        _ = (psdInvSqrt G * (psdInvSqrt G * (Xᵀ * M * X))).trace := by
          rw [netTraceObj_def, hgram, hnum, ← psdInvSqrt_mul_self hG, Matrix.mul_assoc]
        _ = S.trace := by
          simpa only [S, Matrix.mul_assoc] using
            Matrix.trace_mul_comm (psdInvSqrt G) (psdInvSqrt G * (Xᵀ * M * X))
    have hMsymm : M.IsSymm := hM_eq ▸ isSymm_psdSqrt_mul_mul_psdSqrt Ωmat hE
    have hSsymm : S.IsSymm := by
      rw [Matrix.IsSymm]
      simp only [S, Matrix.transpose_mul, (isSymm_psdInvSqrt G).eq, Matrix.transpose_transpose,
        hMsymm.eq, Matrix.mul_assoc]
    have hXM : (Xᵀ * M * X).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hM.conjTranspose_mul_mul_same X
    have hSpsd : S.PosSemidef := by
      have hform : S = psdInvSqrt G * (Xᵀ * M * X) * (psdInvSqrt G)ᴴ := by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial, (isSymm_psdInvSqrt G).eq]
      rw [hform]; exact hXM.mul_mul_conjTranspose_same (psdInvSqrt G)
    let e : Fin 2 → ℝ := ![1, 1]
    let y : Fin 2 → ℝ := (psdSqrt G).mulVec e
    have hyy : dotProduct y y = c ^ 2 := by
      have hbΩb : dotProduct b_tilde (Ωmat.mulVec b_tilde) = c ^ 2 := by
        dsimp only [b_tilde]
        rw [netApproxVec_def, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          smul_eq_mul]
        have h1 := dotProduct_psdInvSqrt_sortedEigenvector_self_of_pos hΩ hE hlam0'
        simp only [← hM_eq] at h1; rw [h1]; ring
      calc dotProduct ((psdSqrt G).mulVec e) ((psdSqrt G).mulVec e)
        _ = dotProduct e ((psdSqrt G * psdSqrt G).mulVec e) := by
          rw [dotProduct_mulVec_left_symm (isSymm_psdSqrt G), Matrix.mulVec_mulVec]
        _ = dotProduct e ((B_tildeᵀ * Ωmat * B_tilde).mulVec e) := by
          rw [psdSqrt_mul_self hG, ← hgram]
        _ = dotProduct (B_tilde.mulVec e) (Ωmat.mulVec (B_tilde.mulVec e)) := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← dotProduct_mulVec_left_transpose,
            Matrix.transpose_transpose, ← Matrix.mulVec_mulVec]
        _ = c ^ 2 := by rw [hB_ones, hbΩb]
    have hsqrt_b : (psdSqrt Ωmat).mulVec b_tilde = c • sortedEigenvector M idx0 := by
      rw [show b_tilde = c • (psdInvSqrt Ωmat).mulVec (sortedEigenvector M idx0) from rfl,
        Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← psdRangeProj_eq_psdSqrt_mul_psdInvSqrt hΩ]
      have hfix := psdRangeProj_mulVec_sortedEigenvector_of_pos hΩ hE hlam0'
      simp only [← hM_eq] at hfix; rw [hfix]
    have hySy : dotProduct y (S.mulVec y) = lam0 * c ^ 2 := by
      have hInvY : (psdInvSqrt G).mulVec y = (psdRangeProj G).mulVec e := by
        dsimp only [y]; rw [Matrix.mulVec_mulVec, ← psdRangeProj_eq_psdInvSqrt_mul_psdSqrt hG]
      have hXproj : X.mulVec ((psdRangeProj G).mulVec e) = (psdSqrt Ωmat).mulVec b_tilde := by
        rw [Matrix.mulVec_mulVec, mul_psdRangeProj_transpose_mul_self X]
        dsimp only [X, e]; rw [← Matrix.mulVec_mulVec, hB_ones]
      calc dotProduct y ((psdInvSqrt G * (Xᵀ * M * X) * psdInvSqrt G).mulVec y)
        _ = dotProduct ((psdInvSqrt G).mulVec y)
              ((Xᵀ * M * X).mulVec ((psdInvSqrt G).mulVec y)) := by
          rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
            ← dotProduct_mulVec_left_symm (isSymm_psdInvSqrt G), ← Matrix.mulVec_mulVec]
        _ = dotProduct (X.mulVec ((psdRangeProj G).mulVec e))
              (M.mulVec (X.mulVec ((psdRangeProj G).mulVec e))) := by
          rw [hInvY, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← dotProduct_mulVec_left_transpose,
            Matrix.transpose_transpose, ← Matrix.mulVec_mulVec]
          dsimp only [X]; simp only [← Matrix.mulVec_mulVec]
        _ = dotProduct (c • sortedEigenvector M idx0)
              (M.mulVec (c • sortedEigenvector M idx0)) := by rw [hXproj, hsqrt_b]
        _ = lam0 * c ^ 2 := by
          rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
            (rayleighQuotient_sortedEigenvector_zero hMsymm (by omega)).2]; ring
    have hrq := rayleighQuotient_le_sortedEigenvalue_zero hSsymm (by decide : 0 < 2) y
    rw [hySy, hyy] at hrq
    have hle_s0 : lam0 ≤ sortedEigenvalue S ⟨0, by decide⟩ :=
      le_of_mul_le_mul_right hrq (sq_pos_of_ne_zero hc)
    have hs1_nn : 0 ≤ sortedEigenvalue S ⟨1, by decide⟩ :=
      sortedEigenvalue_nonneg_of_posSemidef hSpsd ⟨1, by decide⟩
    have htrS : S.trace =
        sortedEigenvalue S ⟨0, by decide⟩ + sortedEigenvalue S ⟨1, by decide⟩ := by
      rw [trace_eq_sum_sortedEigenvalue hSsymm, Fin.sum_univ_two]; rfl
    rw [htr, htrS]; linarith
  · exact (not_lt.mp hlam0).trans (netTraceObj_nonneg hΩ hM B_tilde)

/-- Spectral `1/2`-approximation guarantee: `netApproxBlockBasis Ωmat M hn c` (`c ≠ 0`) achieves
at least `1/2` of `netTraceObj Ωmat M B` for every `2n × 2` matrix `B`, and at least `1/2` of the
constrained supremum over `{B | IsNetBlockDiag B}`. -/
theorem half_netTraceObj_le_netApproxBlockBasis {n : ℕ} (hn : 0 < n)
    {Ωmat E M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hΩ : Ωmat.PosSemidef) (hE : E.IsSymm)
    (hM_eq : M = psdSqrt Ωmat * E * psdSqrt Ωmat) (hM : M.PosSemidef) {c : ℝ} (hc : c ≠ 0) :
    (∀ B : Matrix (Fin (2 * n)) (Fin 2) ℝ,
      (1 / 2 : ℝ) * netTraceObj Ωmat M B ≤
        netTraceObj Ωmat M (netApproxBlockBasis Ωmat M hn c)) ∧
      (1 / 2 : ℝ) * sSup (netTraceObj Ωmat M '' {B | IsNetBlockDiag B}) ≤
        netTraceObj Ωmat M (netApproxBlockBasis Ωmat M hn c) := by
  have hMsymm : M.IsSymm := hM_eq ▸ isSymm_psdSqrt_mul_mul_psdSqrt Ωmat hE
  have hlo := sortedEigenvalue_zero_le_netTraceObj_netApproxBlockBasis hn hΩ hE hM_eq hM hc
  have hanti : sortedEigenvalue M ⟨1, by omega⟩ ≤ sortedEigenvalue M ⟨0, by omega⟩ :=
    sortedEigenvalue_antitone hMsymm (Fin.mk_le_mk.mpr (by omega))
  have hpt : ∀ B : Matrix (Fin (2 * n)) (Fin 2) ℝ,
      netTraceObj Ωmat M B ≤ 2 * netTraceObj Ωmat M (netApproxBlockBasis Ωmat M hn c) := fun B ↦ by
    linarith [netTraceObj_le_sum_sortedEigenvalue hn hΩ hM B]
  refine ⟨fun B ↦ by linarith [hpt B], ?_⟩
  have hne : (netTraceObj Ωmat M '' {B | IsNetBlockDiag B}).Nonempty :=
    ⟨netTraceObj Ωmat M (netBlockBasis 0 0), netBlockBasis 0 0, isNetBlockDiag_netBlockBasis 0 0,
      rfl⟩
  linarith [csSup_le hne (by rintro _ ⟨B, _, rfl⟩; exact hpt B)]

/-! ### 2. Alternating Local Search and Monotone Convergence (Section 3.6, Algorithm 1 & Theorem 6)
-/

/-- Two-direction trace objective $\psi(b_1, b_2) = \mathrm{netTraceObj}\ \Omega\ M\
(\mathrm{netBlockBasis}\ b_1\ b_2)$. -/
noncomputable def netPsi {n : ℕ} (Ωmat M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (b₁ b₂ : Fin n → ℝ) : ℝ :=
  netTraceObj Ωmat M (netBlockBasis b₁ b₂)
/-- Definitional unfolding of `netPsi`. -/
theorem netPsi_def {n : ℕ} (Ωmat M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (b₁ b₂ : Fin n → ℝ) :
    netPsi Ωmat M b₁ b₂ = netTraceObj Ωmat M (netBlockBasis b₁ b₂) := by rfl

private noncomputable def safeRayleigh {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (v : Fin N → ℝ) : ℝ :=
  if dotProduct v v = 0 then 0 else dotProduct v (M.mulVec v) / dotProduct v v

private noncomputable def orthProjCompl {N : ℕ} (x₂ x₁ : Fin N → ℝ) : Fin N → ℝ :=
  if dotProduct x₂ x₂ = 0 then x₁ else x₁ - (dotProduct x₁ x₂ / dotProduct x₂ x₂) • x₂

private lemma dotProduct_self_eq_zero_iff {N : ℕ} (v : Fin N → ℝ) :
    dotProduct v v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ funext fun k ↦ ?_, fun h ↦ by simp [h]⟩
  have hsq : ∑ l : Fin N, (v l) ^ 2 = 0 := by simpa only [dotProduct, sq] using h
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ sq_nonneg (v l)).mp
    hsq k (Finset.mem_univ k))

private lemma safeRayleigh_smul {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) {c : ℝ} (hc : c ≠ 0)
    (v : Fin N → ℝ) : safeRayleigh M (c • v) = safeRayleigh M v := by
  dsimp only [safeRayleigh]
  have hvv : dotProduct (c • v) (c • v) = c ^ 2 * dotProduct v v := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  have hvMv : dotProduct (c • v) (M.mulVec (c • v)) = c ^ 2 * dotProduct v (M.mulVec v) := by
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  rw [hvv, hvMv]
  by_cases hv0 : dotProduct v v = 0
  · simp [hv0]
  · simp [hv0, mul_ne_zero hc2 hv0, mul_div_mul_left _ _ hc2]

private lemma orthProjCompl_smul {N : ℕ} {c₁ c₀ : ℝ} (hc₀ : c₀ ≠ 0) (x₂ x₁ : Fin N → ℝ) :
    orthProjCompl (c₀ • x₂) (c₁ • x₁) = c₁ • orthProjCompl x₂ x₁ := by
  dsimp only [orthProjCompl]
  have hx₂ : dotProduct (c₀ • x₂) (c₀ • x₂) = c₀ ^ 2 * dotProduct x₂ x₂ := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  rw [hx₂]
  by_cases h0 : dotProduct x₂ x₂ = 0
  · simp [h0]
  · have hc02 : c₀ ^ 2 * dotProduct x₂ x₂ ≠ 0 := mul_ne_zero (pow_ne_zero 2 hc₀) h0
    simp only [h0, hc02, ↓reduceIte, smul_sub]
    congr 1
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_smul, smul_smul]
    congr 1; field_simp [hc₀, h0]

private lemma trace_psdPinv_two_cols_eq {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (x₁ x₂ : Fin N → ℝ) :
    let X : Matrix (Fin N) (Fin 2) ℝ := Matrix.of fun k r ↦ if r = 0 then x₁ k else x₂ k
    (psdPinv (Xᵀ * X) * (Xᵀ * M * X)).trace =
      safeRayleigh M (orthProjCompl x₂ x₁) + safeRayleigh M x₂ := by
  intro X
  let w := orthProjCompl x₂ x₁
  let W : Matrix (Fin N) (Fin 2) ℝ := Matrix.of fun k r ↦ if r = 0 then w k else x₂ k
  let c : ℝ := if dotProduct x₂ x₂ = 0 then 0 else dotProduct x₁ x₂ / dotProduct x₂ x₂
  let R : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun r s ↦ if r = 0 then (if s = 0 then 1 else 0) else (if s = 0 then c else 1)
  let Rinv : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun r s ↦ if r = 0 then (if s = 0 then 1 else 0) else (if s = 0 then -c else 1)
  have hRR : R * Rinv = 1 := by
    ext r s; fin_cases r <;> fin_cases s <;> simp [R, Rinv, Matrix.mul_apply, Fin.sum_univ_two]
  have hRinvR : Rinv * R = 1 := by
    ext r s; fin_cases r <;> fin_cases s <;> simp [R, Rinv, Matrix.mul_apply, Fin.sum_univ_two]
  have hR_unit : IsUnit R := ⟨⟨R, Rinv, hRR, hRinvR⟩, rfl⟩
  have hdecomp : x₁ = w + c • x₂ := by
    dsimp only [w, orthProjCompl, c]
    split_ifs with hx₂
    · simp
    · rw [sub_add_cancel]
  have hXR : X = W * R := by
    ext k r; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases r
    · simp only [Fin.zero_eta, ↓reduceIte, X, W, R, Matrix.of_apply, one_ne_zero, mul_one, hdecomp,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · simp [X, W, R]
  have hwx₂ : dotProduct w x₂ = 0 := by
    dsimp only [w, orthProjCompl]
    split_ifs with hx₂
    · rw [(dotProduct_self_eq_zero_iff x₂).mp hx₂, dotProduct_zero]
    · rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, div_mul_cancel₀ _ hx₂, sub_self]
  let a₀ := dotProduct w w
  let a₁ := dotProduct x₂ x₂
  have hWtW : Wᵀ * W = Matrix.diagonal ![a₀, a₁] := by
    ext r s
    have hent : (Wᵀ * W) r s = dotProduct (fun k ↦ W k r) (fun k ↦ W k s) := rfl
    rw [hent]
    fin_cases r <;> fin_cases s
    · rfl
    · exact hwx₂
    · rw [dotProduct_comm]; exact hwx₂
    · rfl
  let N₀ := Wᵀ * M * W
  have hN₀_ent : ∀ r s : Fin 2,
      N₀ r s = dotProduct (fun k ↦ W k r) (M.mulVec (fun k ↦ W k s)) := fun r s ↦ by
    simp only [N₀, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hz₀ : a₀ = 0 → ∀ j, N₀ 0 j = 0 ∧ N₀ j 0 = 0 := fun ha₀0 j ↦ by
    have hw0 : w = 0 := (dotProduct_self_eq_zero_iff w).mp ha₀0
    have hcol0 : (fun k ↦ W k 0) = 0 := funext fun k ↦ by simp [W, hw0]
    rw [hN₀_ent 0 j, hN₀_ent j 0, hcol0, zero_dotProduct, Matrix.mulVec_zero, dotProduct_zero]
    exact ⟨rfl, rfl⟩
  have hz₁ : a₁ = 0 → ∀ j, N₀ 1 j = 0 ∧ N₀ j 1 = 0 := fun ha₁0 j ↦ by
    have hx₂0 : x₂ = 0 := (dotProduct_self_eq_zero_iff x₂).mp ha₁0
    have hcol1 : (fun k ↦ W k 1) = 0 := funext fun k ↦ by simp [W, hx₂0]
    rw [hN₀_ent 1 j, hN₀_ent j 1, hcol1, zero_dotProduct, Matrix.mulVec_zero, dotProduct_zero]
    exact ⟨rfl, rfl⟩
  have hgram : Xᵀ * X = Rᵀ * Matrix.diagonal ![a₀, a₁] * R := by
    calc Xᵀ * X
      _ = Rᵀ * (Wᵀ * W) * R := by rw [hXR]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Rᵀ * Matrix.diagonal ![a₀, a₁] * R := by rw [hWtW]
  have hnum : Xᵀ * M * X = Rᵀ * N₀ * R := by
    rw [hXR]; simp only [N₀, Matrix.transpose_mul, Matrix.mul_assoc]
  have ha₀_nn : 0 ≤ a₀ := Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (w k)
  have ha₁_nn : 0 ≤ a₁ := Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (x₂ k)
  rw [hgram, hnum, trace_psdPinv_congr_diag_two ha₀_nn ha₁_nn hz₀ hz₁ hR_unit,
    hN₀_ent 0 0, hN₀_ent 1 1]
  have hc0 : (fun k ↦ W k 0) = w := rfl
  have hc1 : (fun k ↦ W k 1) = x₂ := rfl
  rw [hc0, hc1]; rfl

private lemma trace_psdPinv_two_cols_swap {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (x₁ x₂ : Fin N → ℝ) :
    let X₁₂ : Matrix (Fin N) (Fin 2) ℝ := Matrix.of fun k r ↦ if r = 0 then x₁ k else x₂ k
    let X₂₁ : Matrix (Fin N) (Fin 2) ℝ := Matrix.of fun k r ↦ if r = 0 then x₂ k else x₁ k
    (psdPinv (X₂₁ᵀ * X₂₁) * (X₂₁ᵀ * M * X₂₁)).trace =
      (psdPinv (X₁₂ᵀ * X₁₂) * (X₁₂ᵀ * M * X₁₂)).trace := by
  intro X₁₂ X₂₁
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun r s ↦ if r = s then 0 else 1
  have hPt : Pᵀ = P := by ext r s; fin_cases r <;> fin_cases s <;> rfl
  have hPP : P * P = 1 := by
    ext r s; fin_cases r <;> fin_cases s <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
  have hXP : X₂₁ = X₁₂ * P := by
    ext k r; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases r <;> simp [X₁₂, X₂₁, P]
  let A := X₁₂ᵀ * X₁₂
  have hpinv : psdPinv (P * A * P) = P * psdPinv A * P := by
    rw [psdPinv_def, psdPinv_def, Matrix.pinv_eq_iff_isMoorePenroseInverse]
    have hMP := Matrix.isMoorePenroseInverse_pinv A
    rw [Matrix.isMoorePenroseInverse_iff] at hMP ⊢
    rcases hMP with ⟨h1, h2, h3, h4⟩
    have hmul1 : (P * A * P) * (P * A.pinv * P) = P * (A * A.pinv) * P := by
      calc (P * A * P) * (P * A.pinv * P)
        _ = P * A * (P * P) * A.pinv * P := by simp only [Matrix.mul_assoc]
        _ = P * (A * A.pinv) * P := by rw [hPP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have hmul2 : (P * A.pinv * P) * (P * A * P) = P * (A.pinv * A) * P := by
      calc (P * A.pinv * P) * (P * A * P)
        _ = P * A.pinv * (P * P) * A * P := by simp only [Matrix.mul_assoc]
        _ = P * (A.pinv * A) * P := by rw [hPP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc (P * A * P) * (P * A.pinv * P) * (P * A * P)
        _ = P * (A * A.pinv * (P * P) * A) * P := by rw [hmul1]; simp only [Matrix.mul_assoc]
        _ = P * A * P := by rw [hPP, Matrix.mul_one, h1, Matrix.mul_assoc]
    · calc (P * A.pinv * P) * (P * A * P) * (P * A.pinv * P)
        _ = P * (A.pinv * A * (P * P) * A.pinv) * P := by rw [hmul2]; simp only [Matrix.mul_assoc]
        _ = P * A.pinv * P := by rw [hPP, Matrix.mul_one, h2, Matrix.mul_assoc]
    · rw [hmul1, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_mul, Matrix.transpose_mul, hPt]
      have h3t : (A * A.pinv)ᵀ = A * A.pinv := by simpa [Matrix.IsHermitian] using h3
      rw [h3t]; simp only [Matrix.mul_assoc]
    · rw [hmul2, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_mul, Matrix.transpose_mul, hPt]
      have h4t : (A.pinv * A)ᵀ = A.pinv * A := by simpa [Matrix.IsHermitian] using h4
      rw [h4t]; simp only [Matrix.mul_assoc]
  have hgram : X₂₁ᵀ * X₂₁ = P * A * P := by
    simp only [hXP, A, Matrix.transpose_mul, hPt, Matrix.mul_assoc]
  have hnum : X₂₁ᵀ * M * X₂₁ = P * (X₁₂ᵀ * M * X₁₂) * P := by
    simp only [hXP, Matrix.transpose_mul, hPt, Matrix.mul_assoc]
  rw [hgram, hnum, hpinv]
  calc (P * psdPinv A * P * (P * (X₁₂ᵀ * M * X₁₂) * P)).trace
    _ = (P * (psdPinv A * (P * P) * (X₁₂ᵀ * M * X₁₂) * P)).trace := by
      simp only [Matrix.mul_assoc]
    _ = (psdPinv A * (X₁₂ᵀ * M * X₁₂) * P * P).trace := by
      rw [hPP, Matrix.mul_one, Matrix.trace_mul_comm P]
    _ = (psdPinv A * (X₁₂ᵀ * M * X₁₂)).trace := by
      rw [Matrix.mul_assoc, hPP, Matrix.mul_one]

private lemma netPsi_eq_trace_two_cols {n : ℕ} {Ωmat : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    (hΩ : Ωmat.PosSemidef) (M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (b₁ b₂ : Fin n → ℝ) :
    let x₁ : Fin (2 * n) → ℝ := (psdSqrt Ωmat).mulVec (fun k ↦ netBlockBasis b₁ 0 k 0)
    let x₂ : Fin (2 * n) → ℝ := (psdSqrt Ωmat).mulVec (fun k ↦ netBlockBasis 0 b₂ k 1)
    let X : Matrix (Fin (2 * n)) (Fin 2) ℝ := Matrix.of fun k r ↦ if r = 0 then x₁ k else x₂ k
    netPsi Ωmat M b₁ b₂ = (psdPinv (Xᵀ * X) * (Xᵀ * M * X)).trace := by
  intro x₁ x₂ X
  have hB : psdSqrt Ωmat * netBlockBasis b₁ b₂ = X := by
    ext k r; rw [Matrix.mul_apply]
    fin_cases r
    · simp only [Fin.zero_eta, ↓reduceIte, X, x₁, Matrix.of_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun l _ ↦ congrArg (psdSqrt Ωmat k l * ·) ?_
      rcases fin_two_mul_cases l with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp
    · simp only [Fin.mk_one, one_ne_zero, ↓reduceIte, X, x₂, Matrix.of_apply, Matrix.mulVec,
        dotProduct]
      refine Finset.sum_congr rfl fun l _ ↦ congrArg (psdSqrt Ωmat k l * ·) ?_
      rcases fin_two_mul_cases l with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp
  have hgram : (netBlockBasis b₁ b₂)ᵀ * Ωmat * netBlockBasis b₁ b₂ = Xᵀ * X := by
    calc (netBlockBasis b₁ b₂)ᵀ * Ωmat * netBlockBasis b₁ b₂
      _ = (netBlockBasis b₁ b₂)ᵀ * (psdSqrt Ωmat * psdSqrt Ωmat) * netBlockBasis b₁ b₂ := by
        rw [psdSqrt_mul_self hΩ]
      _ = (psdSqrt Ωmat * netBlockBasis b₁ b₂)ᵀ * (psdSqrt Ωmat * netBlockBasis b₁ b₂) := by
        simp only [Matrix.transpose_mul, (isSymm_psdSqrt Ωmat).eq, Matrix.mul_assoc]
      _ = Xᵀ * X := by rw [hB]
  have hnum : (netBlockBasis b₁ b₂)ᵀ * psdSqrt Ωmat * M * psdSqrt Ωmat * netBlockBasis b₁ b₂ =
      Xᵀ * M * X := by
    calc (netBlockBasis b₁ b₂)ᵀ * psdSqrt Ωmat * M * psdSqrt Ωmat * netBlockBasis b₁ b₂
      _ = (psdSqrt Ωmat * netBlockBasis b₁ b₂)ᵀ * M * (psdSqrt Ωmat * netBlockBasis b₁ b₂) := by
        simp only [Matrix.transpose_mul, (isSymm_psdSqrt Ωmat).eq, Matrix.mul_assoc]
      _ = Xᵀ * M * X := by rw [hB]
  rw [netPsi_def, netTraceObj_def, hgram, hnum]

/-- Scale invariance of `netPsi`: for positive-semidefinite `Ωmat`, scaling `b₁` and `b₂` by
nonzero scalars `c₁, c₀ ≠ 0` leaves `netPsi Ωmat M` unchanged. -/
theorem netPsi_smul {n : ℕ} {Ωmat : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hΩ : Ωmat.PosSemidef)
    (M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) {c₁ c₀ : ℝ} (hc₁ : c₁ ≠ 0) (hc₀ : c₀ ≠ 0)
    (b₁ b₂ : Fin n → ℝ) :
    netPsi Ωmat M (c₁ • b₁) (c₀ • b₂) = netPsi Ωmat M b₁ b₂ := by
  have hx₁ : (psdSqrt Ωmat).mulVec (fun k ↦ netBlockBasis (c₁ • b₁) 0 k 0) =
      c₁ • (psdSqrt Ωmat).mulVec (fun k ↦ netBlockBasis b₁ 0 k 0) := by
    rw [← Matrix.mulVec_smul]
    exact congrArg (psdSqrt Ωmat).mulVec (funext fun k ↦ by
      rcases fin_two_mul_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp)
  have hx₂ : (psdSqrt Ωmat).mulVec (fun k ↦ netBlockBasis 0 (c₀ • b₂) k 1) =
      c₀ • (psdSqrt Ωmat).mulVec (fun k ↦ netBlockBasis 0 b₂ k 1) := by
    rw [← Matrix.mulVec_smul]
    exact congrArg (psdSqrt Ωmat).mulVec (funext fun k ↦ by
      rcases fin_two_mul_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp)
  rw [netPsi_eq_trace_two_cols hΩ, netPsi_eq_trace_two_cols hΩ,
    trace_psdPinv_two_cols_eq M, trace_psdPinv_two_cols_eq M, hx₁, hx₂,
    orthProjCompl_smul hc₀, safeRayleigh_smul M hc₁, safeRayleigh_smul M hc₀]

/-- Predicate characterizing an unstopped trajectory `(a₁ k, a₀ k)_{k ≥ 0}` of the alternating
local search algorithm: at each iteration `k + 1`, `a₁ (k + 1)` globally maximizes
`b₁ ↦ netPsi Ωmat M b₁ (a₀ k)` and `a₀ (k + 1)` globally maximizes
`b₀ ↦ netPsi Ωmat M (a₁ (k + 1)) b₀`. -/
def IsAlternatingLocalSearchSeq {n : ℕ} (Ωmat M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (a₁ a₀ : ℕ → Fin n → ℝ) : Prop :=
  ∀ k : ℕ,
    (∀ b₁ : Fin n → ℝ, netPsi Ωmat M b₁ (a₀ k) ≤ netPsi Ωmat M (a₁ (k + 1)) (a₀ k)) ∧
      (∀ b₀ : Fin n → ℝ, netPsi Ωmat M (a₁ (k + 1)) b₀ ≤ netPsi Ωmat M (a₁ (k + 1)) (a₀ (k + 1)))

/-- Definitional unfolding of `IsAlternatingLocalSearchSeq`. -/
theorem isAlternatingLocalSearchSeq_def {n : ℕ} (Ωmat M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (a₁ a₀ : ℕ → Fin n → ℝ) :
    IsAlternatingLocalSearchSeq Ωmat M a₁ a₀ =
      ∀ k : ℕ,
        (∀ b₁ : Fin n → ℝ, netPsi Ωmat M b₁ (a₀ k) ≤ netPsi Ωmat M (a₁ (k + 1)) (a₀ k)) ∧
          (∀ b₀ : Fin n → ℝ,
            netPsi Ωmat M (a₁ (k + 1)) b₀ ≤ netPsi Ωmat M (a₁ (k + 1)) (a₀ (k + 1))) := by rfl

@[simp] theorem isAlternatingLocalSearchSeq_iff {n : ℕ}
    (Ωmat M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (a₁ a₀ : ℕ → Fin n → ℝ) :
    IsAlternatingLocalSearchSeq Ωmat M a₁ a₀ ↔
      ∀ k : ℕ,
        (∀ b₁ : Fin n → ℝ, netPsi Ωmat M b₁ (a₀ k) ≤ netPsi Ωmat M (a₁ (k + 1)) (a₀ k)) ∧
          (∀ b₀ : Fin n → ℝ,
            netPsi Ωmat M (a₁ (k + 1)) b₀ ≤ netPsi Ωmat M (a₁ (k + 1)) (a₀ (k + 1))) := by
  exact Iff.rfl

private lemma continuous_sum_fin {X : Type*} [TopologicalSpace X] :
    ∀ {m : ℕ} (g : Fin m → X → ℝ), (∀ i, Continuous (g i)) →
      Continuous (fun x ↦ ∑ i : Fin m, g i x)
  | 0, _, _ => by simpa using continuous_const
  | _ + 1, g, hg => by
    simp_rw [Fin.sum_univ_succ]
    exact (hg 0).add (continuous_sum_fin (fun i ↦ g i.succ) fun i ↦ hg i.succ)

private lemma exists_max_safeRayleigh_comp_linear {n N : ℕ} {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.PosSemidef) (T : (Fin n → ℝ) →ₗ[ℝ] (Fin N → ℝ)) :
    ∃ b_star : Fin n → ℝ, ∀ b : Fin n → ℝ,
      safeRayleigh M (T b) ≤ safeRayleigh M (T b_star) := by
  by_cases hex : ∃ b₀ : Fin n → ℝ, T b₀ ≠ 0
  · rcases hex with ⟨b₀, hb₀⟩
    let V : Submodule ℝ (Fin N → ℝ) := LinearMap.range T
    let S : Set (Fin N → ℝ) := {w | dotProduct w w = 1}
    let K : Set (Fin N → ℝ) := (V : Set (Fin N → ℝ)) ∩ S
    have hS_closed : IsClosed S := isClosed_eq
      (continuous_sum_fin (fun k (w : Fin N → ℝ) ↦ w k * w k) fun k ↦
        (continuous_apply k).mul (continuous_apply k))
      continuous_const
    have hK_closed : IsClosed K := V.isClosed_of_finiteDimensional.inter hS_closed
    have hK_sub : K ⊆ Metric.closedBall (0 : Fin N → ℝ) 1 := fun w hw ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k ↦ ?_
      rw [Real.norm_eq_abs]
      have hle : w k * w k ≤ dotProduct w w :=
        Finset.single_le_sum (f := fun l ↦ w l * w l) (fun l _ ↦ mul_self_nonneg (w l))
          (Finset.mem_univ k)
      exact abs_le_one_iff_mul_self_le_one.mpr (hle.trans_eq hw.2)
    have hK_compact : IsCompact K :=
      (isCompact_closedBall (0 : Fin N → ℝ) 1).of_isClosed_subset hK_closed hK_sub
    have hTb₀_pos : 0 < dotProduct (T b₀) (T b₀) :=
      lt_of_le_of_ne (Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (T b₀ k))
        (Ne.symm fun h0 ↦ hb₀ ((dotProduct_self_eq_zero_iff (T b₀)).mp h0))
    let r₀ := Real.sqrt (dotProduct (T b₀) (T b₀))
    have hr₀ : 0 < r₀ := Real.sqrt_pos.mpr hTb₀_pos
    have hK_ne : K.Nonempty := ⟨r₀⁻¹ • T b₀, V.smul_mem r₀⁻¹ ⟨b₀, rfl⟩, by
      change dotProduct (r₀⁻¹ • T b₀) (r₀⁻¹ • T b₀) = 1
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have hsq : r₀ * r₀ = dotProduct (T b₀) (T b₀) := Real.mul_self_sqrt hTb₀_pos.le
      rw [← hsq]; field_simp [hr₀.ne']⟩
    let q : (Fin N → ℝ) → ℝ := fun w ↦ dotProduct w (M.mulVec w)
    have hq_cont : Continuous q :=
      continuous_sum_fin (fun k (w : Fin N → ℝ) ↦ w k * ∑ l : Fin N, M k l * w l) fun k ↦
        (continuous_apply k).mul
          (continuous_sum_fin (fun l (w : Fin N → ℝ) ↦ M k l * w l) fun l ↦
            continuous_const.mul (continuous_apply l))
    obtain ⟨w_star, ⟨⟨b_star, rfl⟩, hw_unit⟩, hmax⟩ :=
      hK_compact.exists_isMaxOn hK_ne hq_cont.continuousOn
    have hwu : dotProduct (T b_star) (T b_star) = 1 := hw_unit
    have hrq_star : safeRayleigh M (T b_star) = q (T b_star) := by simp [safeRayleigh, hwu, q]
    have hq_nn : 0 ≤ q (T b_star) := by
      simpa only [star_trivial, q] using
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 (T b_star)
    refine ⟨b_star, fun b ↦ ?_⟩
    rw [hrq_star]
    by_cases hTb : dotProduct (T b) (T b) = 0
    · simp [safeRayleigh, hTb, hq_nn]
    · have hTb_pos : 0 < dotProduct (T b) (T b) :=
        lt_of_le_of_ne (Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (T b k)) (Ne.symm hTb)
      let r := Real.sqrt (dotProduct (T b) (T b))
      have hr : 0 < r := Real.sqrt_pos.mpr hTb_pos
      have hw_mem : r⁻¹ • T b ∈ K := ⟨V.smul_mem r⁻¹ ⟨b, rfl⟩, by
        change dotProduct (r⁻¹ • T b) (r⁻¹ • T b) = 1
        rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        have hsq : r * r = dotProduct (T b) (T b) := Real.mul_self_sqrt hTb_pos.le
        rw [← hsq]; field_simp [hr.ne']⟩
      have hrq_w : safeRayleigh M (T b) = q (r⁻¹ • T b) := by
        rw [← safeRayleigh_smul M (inv_ne_zero hr.ne') (T b)]
        have hu : dotProduct (r⁻¹ • T b) (r⁻¹ • T b) = 1 := hw_mem.2
        simp [safeRayleigh, hu, q]
      rw [hrq_w]; exact hmax hw_mem
  · push Not at hex
    exact ⟨0, fun b ↦ by rw [hex b, hex 0]⟩

private noncomputable def orthProjComplLinear {N : ℕ} (x₂ : Fin N → ℝ) :
    (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ) where
  toFun := orthProjCompl x₂
  map_add' u v := by
    dsimp only [orthProjCompl]; split_ifs with h0
    · rfl
    · rw [add_dotProduct, add_div, add_smul]; abel
  map_smul' c u := by
    dsimp only [orthProjCompl, RingHom.id_apply]; split_ifs with h0
    · rfl
    · rw [smul_dotProduct, smul_eq_mul, mul_div_assoc, smul_sub, mul_smul]

/-- Existence of an exact global maximizer `b₁*` of `b₁ ↦ netPsi Ωmat M b₁ b₂` for any fixed `b₂`
whenever `Ωmat` and `M` are positive semidefinite. -/
theorem exists_max_netPsi_left {n : ℕ} {Ωmat M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    (hΩ : Ωmat.PosSemidef) (hM : M.PosSemidef) (b₂ : Fin n → ℝ) :
    ∃ b₁_star : Fin n → ℝ, ∀ b₁ : Fin n → ℝ,
      netPsi Ωmat M b₁ b₂ ≤ netPsi Ωmat M b₁_star b₂ := by
  let x₂ : Fin (2 * n) → ℝ := (psdSqrt Ωmat).mulVec (fun k ↦ netBlockBasis 0 b₂ k 1)
  let L₁ : (Fin n → ℝ) →ₗ[ℝ] (Fin (2 * n) → ℝ) :=
    { toFun := fun b₁ ↦ (psdSqrt Ωmat).mulVec (fun k ↦ netBlockBasis b₁ 0 k 0)
      map_add' := fun u v ↦ by
        rw [← Matrix.mulVec_add]; exact congrArg (psdSqrt Ωmat).mulVec (funext fun k ↦ by
          rcases fin_two_mul_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp)
      map_smul' := fun c u ↦ by
        dsimp only [RingHom.id_apply]; rw [← Matrix.mulVec_smul]
        exact congrArg (psdSqrt Ωmat).mulVec (funext fun k ↦ by
          rcases fin_two_mul_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp) }
  obtain ⟨b₁_star, hmax⟩ :=
    exists_max_safeRayleigh_comp_linear hM ((orthProjComplLinear x₂).comp L₁)
  refine ⟨b₁_star, fun b₁ ↦ ?_⟩
  rw [netPsi_eq_trace_two_cols hΩ M b₁ b₂, netPsi_eq_trace_two_cols hΩ M b₁_star b₂,
    trace_psdPinv_two_cols_eq M, trace_psdPinv_two_cols_eq M]
  have hb := hmax b₁
  dsimp only [LinearMap.comp_apply, orthProjComplLinear, LinearMap.coe_mk, AddHom.coe_mk, L₁,
    x₂] at hb
  linarith

/-- Existence of an exact global maximizer `b₀*` of `b₀ ↦ netPsi Ωmat M b₁ b₀` for any fixed `b₁`
whenever `Ωmat` and `M` are positive semidefinite. -/
theorem exists_max_netPsi_right {n : ℕ} {Ωmat M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    (hΩ : Ωmat.PosSemidef) (hM : M.PosSemidef) (b₁ : Fin n → ℝ) :
    ∃ b₀_star : Fin n → ℝ, ∀ b₀ : Fin n → ℝ,
      netPsi Ωmat M b₁ b₀ ≤ netPsi Ωmat M b₁ b₀_star := by
  let x₁ : Fin (2 * n) → ℝ := (psdSqrt Ωmat).mulVec (fun k ↦ netBlockBasis b₁ 0 k 0)
  let L₀ : (Fin n → ℝ) →ₗ[ℝ] (Fin (2 * n) → ℝ) :=
    { toFun := fun b₀ ↦ (psdSqrt Ωmat).mulVec (fun k ↦ netBlockBasis 0 b₀ k 1)
      map_add' := fun u v ↦ by
        rw [← Matrix.mulVec_add]; exact congrArg (psdSqrt Ωmat).mulVec (funext fun k ↦ by
          rcases fin_two_mul_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp)
      map_smul' := fun c u ↦ by
        dsimp only [RingHom.id_apply]; rw [← Matrix.mulVec_smul]
        exact congrArg (psdSqrt Ωmat).mulVec (funext fun k ↦ by
          rcases fin_two_mul_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> simp) }
  obtain ⟨b₀_star, hmax⟩ :=
    exists_max_safeRayleigh_comp_linear hM ((orthProjComplLinear x₁).comp L₀)
  refine ⟨b₀_star, fun b₀ ↦ ?_⟩
  rw [netPsi_eq_trace_two_cols hΩ M b₁ b₀, netPsi_eq_trace_two_cols hΩ M b₁ b₀_star,
    ← trace_psdPinv_two_cols_swap M, ← trace_psdPinv_two_cols_swap M x₁,
    trace_psdPinv_two_cols_eq M, trace_psdPinv_two_cols_eq M]
  have hb := hmax b₀
  dsimp only [LinearMap.comp_apply, orthProjComplLinear, LinearMap.coe_mk, AddHom.coe_mk, L₀,
    x₁] at hb
  linarith

private noncomputable def chooseMaxLeft {n : ℕ} (Ωmat M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (b₂ : Fin n → ℝ) : Fin n → ℝ := by
  classical
  exact if h : ∃ b₁_star : Fin n → ℝ, ∀ b₁, netPsi Ωmat M b₁ b₂ ≤ netPsi Ωmat M b₁_star b₂
    then h.choose else 0

private noncomputable def chooseMaxRight {n : ℕ} (Ωmat M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)
    (b₁ : Fin n → ℝ) : Fin n → ℝ := by
  classical
  exact if h : ∃ b₀_star : Fin n → ℝ, ∀ b₀, netPsi Ωmat M b₁ b₀ ≤ netPsi Ωmat M b₁ b₀_star
    then h.choose else 0

private lemma chooseMaxLeft_spec {n : ℕ} {Ωmat M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    (hΩ : Ωmat.PosSemidef) (hM : M.PosSemidef) (b₂ b₁ : Fin n → ℝ) :
    netPsi Ωmat M b₁ b₂ ≤ netPsi Ωmat M (chooseMaxLeft Ωmat M b₂) b₂ := by
  classical
  have hex := exists_max_netPsi_left hΩ hM b₂
  simp only [chooseMaxLeft, hex, ↓reduceDIte]
  exact hex.choose_spec b₁

private lemma chooseMaxRight_spec {n : ℕ} {Ωmat M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    (hΩ : Ωmat.PosSemidef) (hM : M.PosSemidef) (b₁ b₀ : Fin n → ℝ) :
    netPsi Ωmat M b₁ b₀ ≤ netPsi Ωmat M b₁ (chooseMaxRight Ωmat M b₁) := by
  classical
  have hex := exists_max_netPsi_right hΩ hM b₁
  simp only [chooseMaxRight, hex, ↓reduceDIte]
  exact hex.choose_spec b₀

/-- Canonical unstopped alternating local search sequence `(a₁^k, a₀^k)_{k ≥ 0}` initialized at the
`1/2`-approximate split of `netApproxVec Ωmat M hn c`. -/
noncomputable def alternatingLocalSearchSeq {n : ℕ}
    (Ωmat M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (hn : 0 < n) (c : ℝ) :
    ℕ → (Fin n → ℝ) × (Fin n → ℝ)
  | 0 => (fun i ↦ netApproxVec Ωmat M hn c (netFirstIdx i),
      fun i ↦ netApproxVec Ωmat M hn c (netSecondIdx i))
  | k + 1 =>
    let prev := alternatingLocalSearchSeq Ωmat M hn c k
    let a₁_next := chooseMaxLeft Ωmat M prev.2
    let a₀_next := chooseMaxRight Ωmat M a₁_next
    (a₁_next, a₀_next)

/-- Initial iterate of `alternatingLocalSearchSeq` reproduces `netApproxBlockBasis Ωmat M hn c`. -/
theorem netBlockBasis_alternatingLocalSearchSeq_zero {n : ℕ}
    (Ωmat M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (hn : 0 < n) (c : ℝ) :
    netBlockBasis (alternatingLocalSearchSeq Ωmat M hn c 0).1
        (alternatingLocalSearchSeq Ωmat M hn c 0).2 =
      netApproxBlockBasis Ωmat M hn c := by
  simp only [alternatingLocalSearchSeq]
  rfl

/-- For positive-semidefinite `Ωmat` and `M`, `alternatingLocalSearchSeq Ωmat M hn c` satisfies
`IsAlternatingLocalSearchSeq`. -/
theorem isAlternatingLocalSearchSeq_alternatingLocalSearchSeq {n : ℕ}
    {Ωmat M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hΩ : Ωmat.PosSemidef) (hM : M.PosSemidef)
    (hn : 0 < n) (c : ℝ) :
    IsAlternatingLocalSearchSeq Ωmat M
      (fun k ↦ (alternatingLocalSearchSeq Ωmat M hn c k).1)
      (fun k ↦ (alternatingLocalSearchSeq Ωmat M hn c k).2) := by
  intro k
  simp only [alternatingLocalSearchSeq]
  exact ⟨fun b₁ ↦ chooseMaxLeft_spec hΩ hM _ b₁, fun b₀ ↦ chooseMaxRight_spec hΩ hM _ b₀⟩

/-- Monotone convergence of alternating local search: for any sequence `(a₁, a₀)` satisfying
`IsAlternatingLocalSearchSeq Ωmat M a₁ a₀` with `0 < n` and positive-semidefinite `Ωmat, M`, the
objective sequence `k ↦ netPsi Ωmat M (a₁ k) (a₀ k)` is nondecreasing, uniformly bounded above by
`λ₁(M) + λ₂(M)`, and converges to a finite limit `ψ_inf`. -/
theorem alternatingLocalSearch_convergence {n : ℕ} (hn : 0 < n)
    {Ωmat M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hΩ : Ωmat.PosSemidef) (hM : M.PosSemidef)
    {a₁ a₀ : ℕ → Fin n → ℝ} (hseq : IsAlternatingLocalSearchSeq Ωmat M a₁ a₀) :
    Monotone (fun k ↦ netPsi Ωmat M (a₁ k) (a₀ k)) ∧
      (∀ k : ℕ, netPsi Ωmat M (a₁ k) (a₀ k) ≤
        sortedEigenvalue M ⟨0, by omega⟩ + sortedEigenvalue M ⟨1, by omega⟩) ∧
      ∃ ψ_inf : ℝ, Tendsto (fun k ↦ netPsi Ωmat M (a₁ k) (a₀ k)) atTop (𝓝 ψ_inf) := by
  have hmono : Monotone (fun k ↦ netPsi Ωmat M (a₁ k) (a₀ k)) :=
    monotone_nat_of_le_succ fun k ↦ ((hseq k).1 (a₁ k)).trans ((hseq k).2 (a₀ k))
  have hbdd_pt : ∀ k : ℕ, netPsi Ωmat M (a₁ k) (a₀ k) ≤
      sortedEigenvalue M ⟨0, by omega⟩ + sortedEigenvalue M ⟨1, by omega⟩ := fun k ↦
    netTraceObj_le_sum_sortedEigenvalue hn hΩ hM (netBlockBasis (a₁ k) (a₀ k))
  have hbdd : BddAbove (Set.range fun k ↦ netPsi Ωmat M (a₁ k) (a₀ k)) :=
    ⟨sortedEigenvalue M ⟨0, by omega⟩ + sortedEigenvalue M ⟨1, by omega⟩,
      by rintro _ ⟨k, rfl⟩; exact hbdd_pt k⟩
  exact ⟨hmono, hbdd_pt, ⟨⨆ k, netPsi Ωmat M (a₁ k) (a₀ k), tendsto_atTop_ciSup hmono hbdd⟩⟩

/-- Instantiated monotone convergence and `1/2`-optimality guarantee for the canonical trajectory
`alternatingLocalSearchSeq Ωmat M hn c` initialized at `netApproxBlockBasis Ωmat M hn c`. -/
theorem alternatingLocalSearchSeq_convergence {n : ℕ} (hn : 0 < n)
    {Ωmat E M : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ} (hΩ : Ωmat.PosSemidef) (hE : E.IsSymm)
    (hM_eq : M = psdSqrt Ωmat * E * psdSqrt Ωmat) (hM : M.PosSemidef) {c : ℝ} (hc : c ≠ 0) :
    let seq := alternatingLocalSearchSeq Ωmat M hn c
    let ψ : ℕ → ℝ := fun k ↦ netPsi Ωmat M (seq k).1 (seq k).2
    Monotone ψ ∧
      (∀ k : ℕ, (1 / 2 : ℝ) * sSup (netTraceObj Ωmat M '' {B | IsNetBlockDiag B}) ≤ ψ k ∧
        ψ k ≤ sortedEigenvalue M ⟨0, by omega⟩ + sortedEigenvalue M ⟨1, by omega⟩) ∧
      ∃ ψ_inf : ℝ, Tendsto ψ atTop (𝓝 ψ_inf) ∧
        (1 / 2 : ℝ) * sSup (netTraceObj Ωmat M '' {B | IsNetBlockDiag B}) ≤ ψ_inf ∧
        ψ_inf ≤ sortedEigenvalue M ⟨0, by omega⟩ + sortedEigenvalue M ⟨1, by omega⟩ := by
  intro seq ψ
  have hals := isAlternatingLocalSearchSeq_alternatingLocalSearchSeq hΩ hM hn c
  rcases alternatingLocalSearch_convergence hn hΩ hM hals with ⟨hmono, hhi, ⟨ψ_inf, htend⟩⟩
  have hlo0 : (1 / 2 : ℝ) * sSup (netTraceObj Ωmat M '' {B | IsNetBlockDiag B}) ≤ ψ 0 := by
    change (1 / 2 : ℝ) * sSup (netTraceObj Ωmat M '' {B | IsNetBlockDiag B}) ≤
      netTraceObj Ωmat M (netBlockBasis (seq 0).1 (seq 0).2)
    rw [netBlockBasis_alternatingLocalSearchSeq_zero]
    exact (half_netTraceObj_le_netApproxBlockBasis hn hΩ hE hM_eq hM hc).2
  have hlo : ∀ k : ℕ, (1 / 2 : ℝ) * sSup (netTraceObj Ωmat M '' {B | IsNetBlockDiag B}) ≤ ψ k :=
    fun k ↦ hlo0.trans (hmono (Nat.zero_le k))
  exact ⟨hmono, fun k ↦ ⟨hlo k, hhi k⟩, ψ_inf, htend, ge_of_tendsto' htend hlo,
    le_of_tendsto' htend hhi⟩

end Computation

/-! ### 3. Self-Normalized Plug-In Coefficients (Section 4.2, Eq. (12), `main.tex:1418–1427`)
-/

section SelfNormalized
variable {Ω : Type*} {n : ℕ} {Δ : Fin n → Type*} [MeasurableSpace Ω] [∀ i, DecidableEq (Δ i)]

/-- Self-normalized plug-in control variate coefficients
$\widehat{\gamma}^{\mathrm{Hajek}}(1) = \widehat{\gamma}^{\mathrm{HT}}(1) / \widehat{1}(\delta_1)$
and $\widehat{\gamma}^{\mathrm{Hajek}}(0) = \widehat{\gamma}^{\mathrm{HT}}(0) /
\widehat{1}(\delta_0)$. -/
noncomputable def netSelfNormalizedGammaHat (P : Measure Ω) (W : Fin n → Ω → Bool)
    (Yfull : Fin n → (Fin n → Bool) → ℝ) (f : (i : Fin n) → (Fin n → Bool) → Δ i)
    (d₁ d₀ : ∀ i, Δ i) (a₁ a₀ : Fin n → ℝ) (ω : Ω) : Fin 2 → ℝ :=
  fun r ↦
    if r = 0 then netGammaHat P W Yfull f d₁ d₀ a₁ a₀ ω 0 / netHatOne₁ P W f d₁ ω
    else netGammaHat P W Yfull f d₁ d₀ a₁ a₀ ω 1 / netHatOne₀ P W f d₀ ω

/-- Definitional unfolding of `netSelfNormalizedGammaHat`. -/
theorem netSelfNormalizedGammaHat_def (P : Measure Ω) (W : Fin n → Ω → Bool)
    (Yfull : Fin n → (Fin n → Bool) → ℝ) (f : (i : Fin n) → (Fin n → Bool) → Δ i)
    (d₁ d₀ : ∀ i, Δ i) (a₁ a₀ : Fin n → ℝ) :
    netSelfNormalizedGammaHat P W Yfull f d₁ d₀ a₁ a₀ = fun ω r ↦
      if r = 0 then netGammaHat P W Yfull f d₁ d₀ a₁ a₀ ω 0 / netHatOne₁ P W f d₁ ω
      else netGammaHat P W Yfull f d₁ d₀ a₁ a₀ ω 1 / netHatOne₀ P W f d₀ ω := by rfl

@[simp, grind =] theorem netSelfNormalizedGammaHat_apply (P : Measure Ω) (W : Fin n → Ω → Bool)
    (Yfull : Fin n → (Fin n → Bool) → ℝ) (f : (i : Fin n) → (Fin n → Bool) → Δ i)
    (d₁ d₀ : ∀ i, Δ i) (a₁ a₀ : Fin n → ℝ) (ω : Ω) (r : Fin 2) :
    netSelfNormalizedGammaHat P W Yfull f d₁ d₀ a₁ a₀ ω r =
      if r = 0 then netGammaHat P W Yfull f d₁ d₀ a₁ a₀ ω 0 / netHatOne₁ P W f d₁ ω
      else netGammaHat P W Yfull f d₁ d₀ a₁ a₀ ω 1 / netHatOne₀ P W f d₀ ω := by rfl

end SelfNormalized

end Papers.arxiv_2608_15333
