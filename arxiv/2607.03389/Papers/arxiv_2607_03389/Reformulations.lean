module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdolrasoul Sakhaei Gharagezlou, Pouya
   Mobaraki, Mehdi Monemi, Nhan T. Nguyen, Mehdi Rasti, Samad Ali, Matti Latva-aho,
   "Deep-Unfolded Wideband ISAC Beamforming for DMA Under Frequency-Selective Lorentzian Model",
   arXiv:2607.03389 (v1), https://arxiv.org/abs/2607.03389. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03389.Defs
public import TauCeti.Analysis.Complex.Wirtinger.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Vectorized Reformulations, Lorentzian Derivatives, and Wirtinger Calculus Helpers

This module establishes the algebraic reformulations of user SINR and radar SNR in terms of
the reduced active Lorentzian response vector $\hat{\mathbf{q}}_m$ (`eq27`, `eq27.1`, `eq28`),
proves the exact closed-form derivatives $b_{m,i,l}$ and $p_{m,i,l}$ of the Lorentzian element
response (`eqA1`, `eqB1`), and develops general Wirtinger-derivative lemmas via
`TauCeti.conjWirtingerDeriv`.

## Main declarations

- `vecMatrix`, `kroneckerRowChannel`, `reducedChannelVec`, `userSINR_eq_vec`, and
  `userSINR_eq_reduced`: column-major vectorization and reduced-support reformulation of
  $\gamma_{m,k}^{\mathsf u}$ (`eq27`, `eq27.1`).
- `radarMatE`, `precodingGramB`, `allOnesMatrix`, and `radarSNR_eq_quad`: quadratic-form
  reformulation of $\gamma_m^{\mathsf r}$ in terms of $\hat{\mathbf{q}}_m$ (sharp repair of
  `eq28`).
- `radarSNR_eq28_counterexample`, `radarSNR_eq28_complex_counterexample`,
  `radarSNR_eq28_lorentzian_counterexample`, and `radarSNR_eq28_complex_lorentzian_counterexample`:
  genuine-carrier (and Lorentzian-feasible) counterexamples showing why
  $(\mathbf{B}_m \otimes \mathbf{I}_{N^{\mathsf e}})$ in Eq. (33) must be
  $(\mathbf{B}_m^T \otimes \mathbf{J}_{N^{\mathsf e}})$ (`README.md#formalization-notes`).
- `lorentzDerivFR`, `lorentzDerivKappa`, `hasDerivAt_lorentzResponse_fR`, and
  `hasDerivAt_lorentzResponse_kappa`: closed-form partial derivatives of the Lorentzian
  frequency response with respect to $f_{i,l}^{\mathsf R}$ and $\kappa_{i,l}$ (`eqA1`, `eqB1`).
- `fderiv_re_eq_two_re_conjWirtingerDeriv`, `deriv_comp_eq_two_re_conjWirtingerDeriv`,
  `conjWirtingerDeriv_normSq_linear`, `conjWirtingerDeriv_hermitianQuad`, and
  `conjWirtingerDeriv_realDiv`: Wirtinger calculus identities bridging
  `TauCeti.conjWirtingerDeriv` to `fderiv ℝ` and `deriv`.

## Source correspondence

- `main.tex` (`arXiv:2607.03389v1`), Appendix A (Eqs. (31), (32), (33), (34)) and Appendix B
  (Eq. (38)).

## Formalization Notes

- Equation (33) (`main.tex:688-690`, and downstream Eqs. (17) and (21))
  writes $(\mathbf{B}_m \otimes \mathbf{I}_{N^{\mathsf e}}) \odot \mathbf{E}_m$ instead of
  $(\mathbf{B}_m^T \otimes \mathbf{J}_{N^{\mathsf e}}) \odot \mathbf{E}_m$, where
  $\mathbf{J}_{N^{\mathsf e}}$ is the $N^{\mathsf e} \times N^{\mathsf e}$ all-ones matrix.
  See `radarSNR_eq28_counterexample`, `radarSNR_eq28_complex_counterexample`, and
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2607_03389

open scoped Matrix ComplexConjugate Topology

/-- Column-major vectorization $\mathrm{vec}(\mathbf{Q}) \in \mathbb{C}^{n \times m}$ of a
matrix $\mathbf{Q} \in \mathbb{C}^{m \times n}$ (`Appendix A`). -/
def vecMatrix {m n : Type*} (Q : Matrix m n ℂ) : n × m → ℂ :=
  fun p ↦ Q p.2 p.1

@[simp]
lemma vecMatrix_apply {m n : Type*} (Q : Matrix m n ℂ) (p : n × m) :
    vecMatrix Q p = Q p.2 p.1 := by
  simp only [vecMatrix]

/-- Kronecker-product row vector
$\mathbf{z} = \mathbf{w}^T \otimes ((\mathbf{g}^{\mathsf u})^H \mathbf{H})$
in $\mathbb{C}^{1 \times N^{\mathsf d} N}$ (`Theorem 1`, `Appendix A`). -/
def kroneckerRowChannel {Nd Ne : ℕ}
    (w : Fin Nd → ℂ) (gu : Fin Nd × Fin Ne → ℂ)
    (H : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ) :
    Fin Nd × (Fin Nd × Fin Ne) → ℂ :=
  fun p ↦ w p.1 * (∑ r : Fin Nd × Fin Ne, star (gu r) * H r p.2)

@[simp]
lemma kroneckerRowChannel_apply {Nd Ne : ℕ}
    (w : Fin Nd → ℂ) (gu : Fin Nd × Fin Ne → ℂ)
    (H : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (p : Fin Nd × (Fin Nd × Fin Ne)) :
    kroneckerRowChannel w gu H p =
      w p.1 * (∑ r : Fin Nd × Fin Ne, star (gu r) * H r p.2) := by
  simp only [kroneckerRowChannel]

/-- Reduced channel vector $\hat{\mathbf{z}} \in \mathbb{C}^{N}$ obtained by restricting
$\mathbf{z}$ to the active support indices $\mathcal{I}_m = \{ (i, (i, l)) \}$ of
$\mathrm{vec}(\mathbf{Q}_m)$ (`Theorem 1`, `Appendix A`). -/
def reducedChannelVec {Nd Ne : ℕ}
    (w : Fin Nd → ℂ) (gu : Fin Nd × Fin Ne → ℂ)
    (H : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ) :
    Fin Nd × Fin Ne → ℂ :=
  fun p ↦ w p.1 * (∑ r : Fin Nd × Fin Ne, star (gu r) * H r p)

@[simp]
lemma reducedChannelVec_apply {Nd Ne : ℕ}
    (w : Fin Nd → ℂ) (gu : Fin Nd × Fin Ne → ℂ)
    (H : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (p : Fin Nd × Fin Ne) :
    reducedChannelVec w gu H p =
      w p.1 * (∑ r : Fin Nd × Fin Ne, star (gu r) * H r p) := by
  simp only [reducedChannelVec]

/-- Inner product identity $\mathbf{v}_{m,k} \mathbf{w} = \mathbf{z} \, \mathrm{vec}(\mathbf{Q}_m)$
for the block-diagonal DMA weight matrix $\mathbf{Q}_m$ (`eq27`). -/
theorem effUserChannel_dot_eq_vec {Nd Ne : ℕ}
    (w : Fin Nd → ℂ) (gu : Fin Nd × Fin Ne → ℂ)
    (H : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : ℝ)
    (fR κ : Fin Nd → Fin Ne → ℝ) :
    (∑ n : Fin Nd, effUserChannel gu H (dmaWeightMatrix F fm fR κ) n * w n) =
      ∑ p : Fin Nd × (Fin Nd × Fin Ne),
        kroneckerRowChannel w gu H p * vecMatrix (dmaWeightMatrix F fm fR κ) p := by
  simp only [effUserChannel_apply, Matrix.mul_apply, kroneckerRowChannel_apply, vecMatrix_apply]
  have hexpand :
      (∑ n : Fin Nd, (∑ p : Fin Nd × Fin Ne, star (gu p) *
          ∑ p' : Fin Nd × Fin Ne, H p p' * dmaWeightMatrix F fm fR κ p' n) * w n) =
        ∑ n : Fin Nd, ∑ p' : Fin Nd × Fin Ne,
          w n * (∑ p : Fin Nd × Fin Ne, star (gu p) * H p p') *
            dmaWeightMatrix F fm fR κ p' n := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.sum_mul]
    have hinner :
        (∑ p : Fin Nd × Fin Ne,
            (star (gu p) * ∑ p' : Fin Nd × Fin Ne, H p p' * dmaWeightMatrix F fm fR κ p' n) *
              w n) =
          ∑ p : Fin Nd × Fin Ne, ∑ p' : Fin Nd × Fin Ne,
            w n * (star (gu p) * H p p') * dmaWeightMatrix F fm fR κ p' n := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p' _ ↦ ?_
      ring
    rw [hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p' _ ↦ ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum]
  rw [hexpand, ← Fintype.sum_prod_type']

/-- Reduced-support inner product identity
$\mathbf{v}_{m,k} \mathbf{w} = \hat{\mathbf{z}} \, \hat{\mathbf{q}}_m$
eliminating the zero entries of $\mathbf{Q}_m$ (`eq27.1`). -/
theorem effUserChannel_dot_eq_reduced {Nd Ne : ℕ}
    (w : Fin Nd → ℂ) (gu : Fin Nd × Fin Ne → ℂ)
    (H : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : ℝ)
    (fR κ : Fin Nd → Fin Ne → ℝ) :
    (∑ n : Fin Nd, effUserChannel gu H (dmaWeightMatrix F fm fR κ) n * w n) =
      ∑ p : Fin Nd × Fin Ne, reducedChannelVec w gu H p * qHat F fm fR κ p := by
  rw [effUserChannel_dot_eq_vec]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_eq_single p.1]
  · simp [kroneckerRowChannel_apply, reducedChannelVec_apply, vecMatrix_apply,
      dmaWeightMatrix_apply, qHat_apply]
  · intro n _ hne
    simp [vecMatrix_apply, dmaWeightMatrix_apply, hne.symm]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- Vectorized user SINR identity (`eq27`). -/
theorem userSINR_eq_vec {Nd Ne K : ℕ}
    (gu : Fin Nd × Fin Ne → ℂ)
    (H : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : ℝ)
    (fR κ : Fin Nd → Fin Ne → ℝ)
    (Wu : Matrix (Fin Nd) (Fin K) ℂ)
    (Wr : Matrix (Fin Nd) (Fin Nd) ℂ)
    (σSq : ℝ) (k : Fin K) :
    let Q := dmaWeightMatrix F fm fR κ
    let q := vecMatrix Q
    userSINR (effUserChannel gu H Q) Wu Wr σSq k =
      Complex.normSq (∑ p, kroneckerRowChannel (fun n ↦ Wu n k) gu H p * q p) /
        ((∑ i ∈ Finset.univ.erase k,
            Complex.normSq (∑ p, kroneckerRowChannel (fun n ↦ Wu n i) gu H p * q p)) +
          (∑ j : Fin Nd,
            Complex.normSq (∑ p, kroneckerRowChannel (fun n ↦ Wr n j) gu H p * q p)) + σSq) := by
  simp only [userSINR_def, userSINRDenom_def, effUserChannel_dot_eq_vec]

/-- Reduced-support user SINR identity in terms of $\hat{\mathbf{q}}_m$ (`eq27.1`). -/
theorem userSINR_eq_reduced {Nd Ne K : ℕ}
    (gu : Fin Nd × Fin Ne → ℂ)
    (H : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : ℝ)
    (fR κ : Fin Nd → Fin Ne → ℝ)
    (Wu : Matrix (Fin Nd) (Fin K) ℂ)
    (Wr : Matrix (Fin Nd) (Fin Nd) ℂ)
    (σSq : ℝ) (k : Fin K) :
    let Q := dmaWeightMatrix F fm fR κ
    let qh := qHat F fm fR κ
    userSINR (effUserChannel gu H Q) Wu Wr σSq k =
      Complex.normSq (∑ p, reducedChannelVec (fun n ↦ Wu n k) gu H p * qh p) /
        ((∑ i ∈ Finset.univ.erase k,
            Complex.normSq (∑ p, reducedChannelVec (fun n ↦ Wu n i) gu H p * qh p)) +
          (∑ j : Fin Nd,
            Complex.normSq (∑ p, reducedChannelVec (fun n ↦ Wr n j) gu H p * qh p)) + σSq) := by
  simp only [userSINR_def, userSINRDenom_def, effUserChannel_dot_eq_reduced]

/-- Radar channel Gram matrix
$\mathbf{E}_m = \mathbf{H}_m^H (\mathbf{G}_m^{\mathsf r})^H \mathbf{G}_m^{\mathsf r} \mathbf{H}_m$
in $\mathbb{C}^{N \times N}$ (`Theorem 1`, `Appendix A`). -/
def radarMatE {Nd Ne : ℕ}
    (Gr H : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ) :
    Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ :=
  Hᴴ * Grᴴ * Gr * H

lemma radarMatE_def {Nd Ne : ℕ}
    (Gr H : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ) :
    radarMatE Gr H = Hᴴ * Grᴴ * Gr * H := by
  simp only [radarMatE]

/-- Precoding Gram matrix
$\mathbf{B}_m = \mathbf{W}_m \mathbf{W}_m^H \in \mathbb{C}^{N^{\mathsf d} \times N^{\mathsf d}}$
(`Theorem 1`, `Appendix A`). -/
def precodingGramB {Nd K : ℕ}
    (W : Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ) : Matrix (Fin Nd) (Fin Nd) ℂ :=
  W * Wᴴ

lemma precodingGramB_def {Nd K : ℕ}
    (W : Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ) :
    precodingGramB W = W * Wᴴ := by
  simp only [precodingGramB]

/-- All-ones matrix
$\mathbf{J}_{N^{\mathsf e}} \in \mathbb{C}^{N^{\mathsf e} \times N^{\mathsf e}}$
whose entries are all $1$. -/
def allOnesMatrix (Ne : ℕ) : Matrix (Fin Ne) (Fin Ne) ℂ :=
  fun _ _ ↦ 1

@[simp]
lemma allOnesMatrix_apply (Ne : ℕ) (i j : Fin Ne) :
    allOnesMatrix Ne i j = 1 := by
  simp only [allOnesMatrix]

/-- Hermitian property of $\mathbf{E}_m = \mathbf{H}_m^H (\mathbf{G}_m^{\mathsf r})^H
\mathbf{G}_m^{\mathsf r} \mathbf{H}_m$. -/
lemma radarMatE_isHermitian {Nd Ne : ℕ}
    (Gr H : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ) :
    (radarMatE Gr H)ᴴ = radarMatE Gr H := by
  simp [radarMatE_def, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Hermitian property of $\mathbf{B}_m = \mathbf{W}_m \mathbf{W}_m^H$. -/
lemma precodingGramB_isHermitian {Nd K : ℕ}
    (W : Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ) :
    (precodingGramB W)ᴴ = precodingGramB W := by
  simp [precodingGramB_def, Matrix.conjTranspose_mul]

/-- Hermitian property of the radar quadratic kernel
$\mathbf{C}_m = (\mathbf{B}_m^T \otimes \mathbf{J}_{N^{\mathsf e}}) \odot \mathbf{E}_m$. -/
lemma radarQuadKernel_isHermitian {Nd Ne K : ℕ}
    (Gr H : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (W : Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ) :
    ((Matrix.kronecker (precodingGramB W)ᵀ (allOnesMatrix Ne)) ⊙ radarMatE Gr H)ᴴ =
      (Matrix.kronecker (precodingGramB W)ᵀ (allOnesMatrix Ne)) ⊙ radarMatE Gr H := by
  ext p₁ p₂
  simp only [Matrix.conjTranspose_apply, Matrix.hadamard_apply, Matrix.kronecker,
    Matrix.kroneckerMap_apply, Matrix.transpose_apply, allOnesMatrix_apply,
    star_mul', mul_one]
  have hB : star (precodingGramB W p₁.1 p₂.1) = precodingGramB W p₂.1 p₁.1 := by
    simpa [Matrix.conjTranspose_apply] using
      congrFun (congrFun (precodingGramB_isHermitian W) p₂.1) p₁.1
  have hE : star (radarMatE Gr H p₂ p₁) = radarMatE Gr H p₁ p₂ := by
    simpa [Matrix.conjTranspose_apply] using
      congrFun (congrFun (radarMatE_isHermitian Gr H) p₁) p₂
  rw [hB, hE]

/-- Trace identity
$\mathrm{tr}(\mathbf{G}_m^{\mathsf r} \mathbf{R}_m (\mathbf{G}_m^{\mathsf r})^H) =
  \hat{\mathbf{q}}_m^H
    \left[(\mathbf{B}_m^T \otimes \mathbf{J}_{N^{\mathsf e}}) \odot \mathbf{E}_m\right]
    \hat{\mathbf{q}}_m$
(sharp repair of Eq. (33)). -/
theorem trace_radarCov_eq_quad {Nd Ne K : ℕ}
    (Gr H : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : ℝ)
    (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ) :
    let Q := dmaWeightMatrix F fm fR κ
    let qh := qHat F fm fR κ
    let C := (Matrix.kronecker (precodingGramB W)ᵀ (allOnesMatrix Ne)) ⊙ radarMatE Gr H
    Matrix.trace (Gr * transmitCovMatrix H Q W * Grᴴ) =
      ∑ p₁ : Fin Nd × Fin Ne, ∑ p₂ : Fin Nd × Fin Ne, star (qh p₁) * C p₁ p₂ * qh p₂ := by
  intro Q qh C
  have hcyc :
      Matrix.trace (Gr * transmitCovMatrix H Q W * Grᴴ) =
        Matrix.trace (precodingGramB W * (Qᴴ * radarMatE Gr H * Q)) := by
    rw [transmitCovMatrix_def, precodingGramB_def, radarMatE_def]
    have h1 :
        Gr * (H * Q * W * Wᴴ * Qᴴ * Hᴴ) * Grᴴ =
          (Gr * H * Q) * (W * Wᴴ * Qᴴ * Hᴴ * Grᴴ) := by
      simp [Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm]
    have h2 :
        W * Wᴴ * Qᴴ * Hᴴ * Grᴴ * (Gr * H * Q) =
          W * Wᴴ * (Qᴴ * (Hᴴ * Grᴴ * Gr * H) * Q) := by
      simp [Matrix.mul_assoc]
    rw [h2]
  rw [hcyc]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    C, Matrix.hadamard_apply]
  have hrearrange :
      ∑ n₁ : Fin Nd, ∑ n₂ : Fin Nd,
          precodingGramB W n₁ n₂ *
            ∑ p₂ : Fin Nd × Fin Ne,
              (∑ p₁ : Fin Nd × Fin Ne, star (Q p₁ n₂) * radarMatE Gr H p₁ p₂) * Q p₂ n₁ =
        ∑ p₁ : Fin Nd × Fin Ne, ∑ p₂ : Fin Nd × Fin Ne,
          ∑ n₁ : Fin Nd, ∑ n₂ : Fin Nd,
            star (Q p₁ n₂) * (precodingGramB W n₁ n₂ * radarMatE Gr H p₁ p₂) * Q p₂ n₁ := by
    calc
      ∑ n₁ : Fin Nd, ∑ n₂ : Fin Nd,
          precodingGramB W n₁ n₂ *
            ∑ p₂ : Fin Nd × Fin Ne,
              (∑ p₁ : Fin Nd × Fin Ne, star (Q p₁ n₂) * radarMatE Gr H p₁ p₂) * Q p₂ n₁
        = ∑ n₁ : Fin Nd, ∑ n₂ : Fin Nd, ∑ p₂ : Fin Nd × Fin Ne, ∑ p₁ : Fin Nd × Fin Ne,
            star (Q p₁ n₂) * (precodingGramB W n₁ n₂ * radarMatE Gr H p₁ p₂) * Q p₂ n₁ := by
          refine Finset.sum_congr rfl fun n₁ _ ↦ Finset.sum_congr rfl fun n₂ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
          ring
      _ = ∑ n₁ : Fin Nd, ∑ n₂ : Fin Nd, ∑ p₁ : Fin Nd × Fin Ne, ∑ p₂ : Fin Nd × Fin Ne,
            star (Q p₁ n₂) * (precodingGramB W n₁ n₂ * radarMatE Gr H p₁ p₂) * Q p₂ n₁ := by
          refine Finset.sum_congr rfl fun (n₁ : Fin Nd) _ ↦
            Finset.sum_congr rfl fun (n₂ : Fin Nd) _ ↦ ?_
          exact Finset.sum_comm
      _ = ∑ p₁ : Fin Nd × Fin Ne, ∑ p₂ : Fin Nd × Fin Ne,
            ∑ n₁ : Fin Nd, ∑ n₂ : Fin Nd,
              star (Q p₁ n₂) * (precodingGramB W n₁ n₂ * radarMatE Gr H p₁ p₂) * Q p₂ n₁ := by
          conv_lhs =>
            rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
          conv_rhs =>
            rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
          refine Fintype.sum_equiv
            (((Equiv.prodAssoc (Fin Nd × Fin Nd) (Fin Nd × Fin Ne) (Fin Nd × Fin Ne)).trans
              (Equiv.prodComm (Fin Nd × Fin Nd) ((Fin Nd × Fin Ne) × (Fin Nd × Fin Ne)))).trans
              (Equiv.prodAssoc ((Fin Nd × Fin Ne) × (Fin Nd × Fin Ne)) (Fin Nd) (Fin Nd)).symm)
            _ _ (fun _ ↦ rfl)
  rw [hrearrange]
  refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ ?_
  rw [Finset.sum_eq_single p₂.1]
  · rw [Finset.sum_eq_single p₁.1]
    · simp [Q, qh, dmaWeightMatrix_apply, qHat_apply, Matrix.kronecker,
        Matrix.kroneckerMap_apply, Matrix.transpose_apply, allOnesMatrix_apply]
    · intro n₂ _ hn₂
      simp [Q, dmaWeightMatrix_apply, hn₂.symm]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  · intro n₁ _ hn₁
    refine Finset.sum_eq_zero fun n₂ _ ↦ ?_
    simp [Q, dmaWeightMatrix_apply, hn₁.symm]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- Quadratic-form radar SNR formula (`eq28` sharp repair):
$\gamma_m^{\mathsf r} = \frac{1}{N \tilde{\sigma}_m^2}
  \mathrm{Re}\!\left(\hat{\mathbf{q}}_m^H
    \left[(\mathbf{B}_m^T \otimes \mathbf{J}_{N^{\mathsf e}}) \odot \mathbf{E}_m\right]
    \hat{\mathbf{q}}_m\right)$. -/
theorem radarSNR_eq_quad {Nd Ne K : ℕ} (σtildeSq : ℝ)
    (Gr H : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ)
    (F : Fin Nd → Fin Ne → ℝ) (fm : ℝ)
    (fR κ : Fin Nd → Fin Ne → ℝ)
    (W : Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ) :
    let Q := dmaWeightMatrix F fm fR κ
    let qh := qHat F fm fR κ
    let C := (Matrix.kronecker (precodingGramB W)ᵀ (allOnesMatrix Ne)) ⊙ radarMatE Gr H
    radarSNR σtildeSq Gr H Q W =
      (1 / (((Nd * Ne : ℕ) : ℝ) * σtildeSq)) *
        Complex.re (∑ p₁ : Fin Nd × Fin Ne, ∑ p₂ : Fin Nd × Fin Ne,
          star (qh p₁) * C p₁ p₂ * qh p₂) := by
  simp only [radarSNR_def, trace_radarCov_eq_quad]

/-- Counterexample to un-repaired Eq. (33) (`main.tex:688-690`) for $N^{\mathsf d} = 1$,
$N^{\mathsf e} = 2$ ($N = 2$): with $\mathbf{H}_m = \mathbf{I}_2$, $\mathbf{W}_m = [1\ 0]$,
$\mathbf{g}_m^{\mathsf r} = [1, 1]^T$, $\zeta_m^{\mathsf r} = 1$, $\tilde{\sigma}_m^2 = 1$, and
$\hat{\mathbf{q}}_m = [1, 1]^T$, the true radar SNR (Eq. (10)) equals $4$, whereas replacing
$\mathbf{B}_m^T \otimes \mathbf{J}_{N^{\mathsf e}}$ with
$\mathbf{B}_m \otimes \mathbf{I}_{N^{\mathsf e}}$ yields $2 \neq 4$. -/
theorem radarSNR_eq28_counterexample :
    let Nd := 1
    let Ne := 2
    let K := 1
    let H : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ := 1
    let Gr : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ := radarChannelMatrix 1 (fun _ ↦ 1)
    let W : Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ := fun _ c ↦ match c with
      | Sum.inl _ => 1
      | Sum.inr _ => 0
    let Q : Matrix (Fin Nd × Fin Ne) (Fin Nd) ℂ := fun _ _ ↦ 1
    let qh : Fin Nd × Fin Ne → ℂ := fun _ ↦ 1
    let C_paper :=
      (Matrix.kronecker (precodingGramB W) (1 : Matrix (Fin Ne) (Fin Ne) ℂ)) ⊙ radarMatE Gr H
    radarSNR 1 Gr H Q W = 4 ∧
      (1 / (((Nd * Ne : ℕ) : ℝ) * 1)) *
        Complex.re (∑ p₁, ∑ p₂, star (qh p₁) * C_paper p₁ p₂ * qh p₂) = 2 := by
  intro Nd Ne K H Gr W Q qh C_paper
  have hGr_val : ∀ p₁ p₂, Gr p₁ p₂ = 1 := fun p₁ p₂ ↦ by
    simp [Gr, radarChannelMatrix_apply]
  have hHQW : ∀ p c, (Gr * H * Q * W) p c = match c with
      | Sum.inl _ => (2 : ℂ)
      | Sum.inr _ => 0 := by
    intro p c
    dsimp only [Nd, Ne, K]
    have hHQ : H * Q = Q := Matrix.one_mul Q
    have hGrHQ : ∀ r n, (Gr * Q) r n = 2 := fun r n ↦ by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp [hGr_val, Q]
      norm_num
    rw [Matrix.mul_assoc Gr H Q, hHQ, Matrix.mul_apply, Fin.sum_univ_one]
    cases c with
    | inl j => simp [W, hGrHQ]
    | inr k => simp [W, hGrHQ]
  have hfrob : frobNormSq (Gr * H * Q * W) = 8 := by
    dsimp only [Nd, Ne, K]
    rw [frobNormSq_def, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two]
    simp [Fintype.sum_sum_type, hHQW]
    norm_num
  constructor
  · rw [radarSNR_def, trace_radarCov_eq_frobNormSq, Complex.ofReal_re, hfrob]
    norm_num [Nd, Ne]
  · have hB : precodingGramB W 0 0 = 1 := by
      dsimp only [Nd, K]
      rw [precodingGramB_def, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
        Fin.sum_univ_one]
      rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply]
      simp [W]
    have hE : ∀ p₁ p₂, radarMatE Gr H p₁ p₂ = 2 := fun p₁ p₂ ↦ by
      dsimp only [Nd, Ne]
      rw [radarMatE_def, Matrix.mul_assoc Hᴴ Grᴴ Gr, Matrix.mul_assoc Hᴴ (Grᴴ * Gr) H]
      simp only [H, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp [Matrix.conjTranspose_apply, hGr_val]
      norm_num
    have hsum : (∑ p₁, ∑ p₂, star (qh p₁) * C_paper p₁ p₂ * qh p₂) = 4 := by
      dsimp only [Nd, Ne]
      simp only [qh, star_one, one_mul, mul_one, C_paper, Matrix.hadamard_apply,
        Matrix.kronecker, Matrix.kroneckerMap_apply, hE, Fintype.sum_prod_type]
      simp [Matrix.one_apply, hB]
      norm_num
    rw [hsum]
    norm_num [Nd, Ne]

/-- Complex Hermitian counterexample to Eq. (33) (`main.tex:688-690`) even when
$N^{\mathsf e} = 1$, $N^{\mathsf d} = 2$ ($N = 2$): with $\mathbf{W}_m = [1, j]^T$ so
$\mathbf{B}_m = \begin{pmatrix} 1 & -j \\ j & 1 \end{pmatrix}$ is Hermitian non-symmetric,
$\mathbf{g}_m^{\mathsf r} = [1, j]^T$, $\mathbf{H}_m = \mathbf{I}_2$, $\zeta_m^{\mathsf r} = 1$,
$\tilde{\sigma}_m^2 = 1$, and $\hat{\mathbf{q}}_m = [1, 1]^T$, the true radar SNR (Eq. (10))
equals $4$, whereas $(\mathbf{B}_m \otimes \mathbf{I}_1) \odot \mathbf{E}_m$ gives $0 \neq 4$. -/
theorem radarSNR_eq28_complex_counterexample :
    let Nd := 2
    let Ne := 1
    let K := 1
    let H : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ := 1
    let gr : Fin Nd × Fin Ne → ℂ := fun p ↦ if p.1 = 0 then 1 else Complex.I
    let Gr : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ := radarChannelMatrix 1 gr
    let W : Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ := fun n c ↦ match c with
      | Sum.inl j => if j = 0 then (if n = 0 then 1 else Complex.I) else 0
      | Sum.inr _ => 0
    let Q : Matrix (Fin Nd × Fin Ne) (Fin Nd) ℂ := fun p n ↦ if p.1 = n then 1 else 0
    let qh : Fin Nd × Fin Ne → ℂ := fun _ ↦ 1
    let C_paper :=
      (Matrix.kronecker (precodingGramB W) (1 : Matrix (Fin Ne) (Fin Ne) ℂ)) ⊙ radarMatE Gr H
    radarSNR 1 Gr H Q W = 4 ∧
      (1 / (((Nd * Ne : ℕ) : ℝ) * 1)) *
        Complex.re (∑ p₁, ∑ p₂, star (qh p₁) * C_paper p₁ p₂ * qh p₂) = 0 := by
  intro Nd Ne K H gr Gr W Q qh C_paper
  have hGr_val : ∀ p₁ p₂, Gr p₁ p₂ = gr p₁ * star (gr p₂) := fun p₁ p₂ ↦ by
    simp [Gr, radarChannelMatrix_apply]
  have hQW : ∀ p c, (Q * W) p c = match c with
      | Sum.inl j => if j = 0 then (if p.1 = 0 then 1 else Complex.I) else 0
      | Sum.inr _ => 0 := by
    intro p c
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    cases c with
    | inl j =>
      fin_cases j
      · fin_cases p <;> simp [Q, W]
      · simp [W]
    | inr k => simp [W]
  have hGrHQW : ∀ p c, (Gr * H * Q * W) p c = match c with
      | Sum.inl j => if j = 0 then (2 : ℂ) * gr p else 0
      | Sum.inr _ => 0 := by
    intro p c
    rw [Matrix.mul_assoc Gr H Q, show H * Q = Q from Matrix.one_mul Q, Matrix.mul_assoc]
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one]
    simp only [hGr_val, hQW]
    cases c with
    | inl j =>
      fin_cases j
      · fin_cases p <;> simp [gr] <;> ring
      · simp
    | inr k => simp
  have hfrob : frobNormSq (Gr * H * Q * W) = 8 := by
    dsimp only [Nd, Ne, K]
    rw [frobNormSq_def, Fintype.sum_prod_type]
    simp only [hGrHQW, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_one, gr]
    norm_num [Complex.normSq_I]
  constructor
  · rw [radarSNR_def, trace_radarCov_eq_frobNormSq, Complex.ofReal_re, hfrob]
    norm_num [Nd, Ne]
  · have hE : ∀ p₁ p₂, radarMatE Gr H p₁ p₂ = 2 * gr p₁ * star (gr p₂) := by
      intro p₁ p₂
      dsimp only [Nd, Ne]
      rw [radarMatE_def, Matrix.mul_assoc Hᴴ Grᴴ Gr, Matrix.mul_assoc Hᴴ (Grᴴ * Gr) H]
      simp only [H, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one]
      simp only [Matrix.conjTranspose_apply, hGr_val]
      rcases p₁ with ⟨i₁, l₁⟩
      rcases p₂ with ⟨i₂, l₂⟩
      fin_cases i₁ <;> fin_cases i₂ <;> simp [gr, Complex.conj_I, mul_assoc, Complex.I_mul_I]
      all_goals ring
    have hB : ∀ i j : Fin 2, precodingGramB W i j =
        (if i = 0 then 1 else Complex.I) * star (if j = 0 then 1 else Complex.I) := by
      intro i j
      dsimp only [Nd, K]
      rw [precodingGramB_def, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
        Fin.sum_univ_one]
      simp only [Matrix.conjTranspose_apply]
      fin_cases i <;> fin_cases j <;> simp [W, Complex.conj_I]
    have hsum : (∑ p₁, ∑ p₂, star (qh p₁) * C_paper p₁ p₂ * qh p₂) = 0 := by
      dsimp only [Nd, Ne]
      simp only [qh, star_one, one_mul, mul_one, C_paper, Matrix.hadamard_apply,
        Matrix.kronecker, Matrix.kroneckerMap_apply, hB, hE, Fintype.sum_prod_type]
      simp [Fin.sum_univ_two, Matrix.one_apply, gr, Complex.conj_I, mul_assoc, Complex.I_mul_I]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hsum]
    norm_num [Nd, Ne]

/-- Lorentzian-feasible counterexample to un-repaired Eq. (33) (`main.tex:688-690`) for
$N^{\mathsf d} = 1$, $N^{\mathsf e} = 2$ ($N = 2$): with $F_{i,l} = f_m = f_{i,l}^{\mathsf R} =
\kappa_{i,l} = 1$ (so $\hat{q}_{m,i,l} = j \in \mathcal{Q}_{m,i,l}$ satisfies Eq. (13c)),
$\mathbf{H}_m = \mathbf{I}_2$, $\mathbf{W}_m = [1\ 0]$, $\mathbf{g}_m^{\mathsf r} = [1, 1]^T$,
$\zeta_m^{\mathsf r} = 1$, and $\tilde{\sigma}_m^2 = 1$, the true radar SNR (Eq. (10)) equals $4$,
whereas replacing $\mathbf{B}_m^T \otimes \mathbf{J}_{N^{\mathsf e}}$ with
$\mathbf{B}_m \otimes \mathbf{I}_{N^{\mathsf e}}$ yields $2 \neq 4$. -/
theorem radarSNR_eq28_lorentzian_counterexample :
    let Nd := 1
    let Ne := 2
    let K := 1
    let F : Fin Nd → Fin Ne → ℝ := fun _ _ ↦ 1
    let fm : ℝ := 1
    let fR : Fin Nd → Fin Ne → ℝ := fun _ _ ↦ 1
    let κ : Fin Nd → Fin Ne → ℝ := fun _ _ ↦ 1
    let H : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ := 1
    let Gr : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ := radarChannelMatrix 1 (fun _ ↦ 1)
    let W : Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ := fun _ c ↦ match c with
      | Sum.inl _ => 1
      | Sum.inr _ => 0
    let Q := dmaWeightMatrix F fm fR κ
    let qh := qHat F fm fR κ
    let C_paper :=
      (Matrix.kronecker (precodingGramB W) (1 : Matrix (Fin Ne) (Fin Ne) ℂ)) ⊙ radarMatE Gr H
    (0 < fm ∧ ∀ i l, 0 < F i l ∧ 0 < fR i l ∧ 0 < κ i l) ∧
      (∀ i l, qh (i, l) ∈ lorentzFeasibleSet (F i l) fm) ∧
      radarSNR 1 Gr H Q W = 4 ∧
      (1 / (((Nd * Ne : ℕ) : ℝ) * 1)) *
        Complex.re (∑ p₁, ∑ p₂, star (qh p₁) * C_paper p₁ p₂ * qh p₂) = 2 := by
  intro Nd Ne K F fm fR κ H Gr W Q qh C_paper
  have hI : lorentzResponse 1 1 1 1 = Complex.I := by
    rw [lorentzResponse_def]
    apply Complex.ext <;> simp
  have hB : precodingGramB W 0 0 = 1 := by
    simp only [precodingGramB_def, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_sum_type]
    simp [W]
  refine ⟨⟨one_pos, fun _ _ ↦ ⟨one_pos, one_pos, one_pos⟩⟩,
    fun i l ↦ by
      dsimp only [qh, F, fm, fR, κ]
      rw [qHat_apply]
      exact lorentzResponse_mem_lorentzFeasibleSet 1 1 one_pos one_pos,
    ?_, ?_⟩
  · dsimp only [Q]
    rw [radarSNR_eq_quad]
    simp only [radarMatE_def]
    dsimp only [Nd, Ne, K, F, fm, fR, κ, H, Gr]
    simp [qHat_apply, Matrix.mul_apply, Fintype.sum_prod_type, hI, hB]
    norm_num
  · dsimp only [C_paper, qh]
    simp only [radarMatE_def]
    dsimp only [Nd, Ne, K, F, fm, fR, κ, H, Gr]
    simp [qHat_apply, Matrix.mul_apply, Fintype.sum_prod_type, hI, hB]
    norm_num

/-- Lorentzian-feasible complex Hermitian counterexample to Eq. (33) (`main.tex:688-690`) even
when $N^{\mathsf e} = 1$, $N^{\mathsf d} = 2$ ($N = 2$): with $F_{i,l} = f_m = f_{i,l}^{\mathsf R} =
\kappa_{i,l} = 1$ ($\hat{q}_{m,i,l} = j \in \mathcal{Q}_{m,i,l}$), $\mathbf{W}_m = [1, j]^T$,
$\mathbf{g}_m^{\mathsf r} = [1, j]^T$, $\mathbf{H}_m = \mathbf{I}_2$, $\zeta_m^{\mathsf r} = 1$,
and $\tilde{\sigma}_m^2 = 1$, the true radar SNR (Eq. (10)) equals $4$, whereas
$(\mathbf{B}_m \otimes \mathbf{I}_1) \odot \mathbf{E}_m$ gives $0 \neq 4$. -/
theorem radarSNR_eq28_complex_lorentzian_counterexample :
    let Nd := 2
    let Ne := 1
    let K := 1
    let F : Fin Nd → Fin Ne → ℝ := fun _ _ ↦ 1
    let fm : ℝ := 1
    let fR : Fin Nd → Fin Ne → ℝ := fun _ _ ↦ 1
    let κ : Fin Nd → Fin Ne → ℝ := fun _ _ ↦ 1
    let H : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ := 1
    let gr : Fin Nd × Fin Ne → ℂ := fun p ↦ if p.1 = 0 then 1 else Complex.I
    let Gr : Matrix (Fin Nd × Fin Ne) (Fin Nd × Fin Ne) ℂ := radarChannelMatrix 1 gr
    let W : Matrix (Fin Nd) (Fin Nd ⊕ Fin K) ℂ := fun n c ↦ match c with
      | Sum.inl j => if j = 0 then (if n = 0 then 1 else Complex.I) else 0
      | Sum.inr _ => 0
    let Q := dmaWeightMatrix F fm fR κ
    let qh := qHat F fm fR κ
    let C_paper :=
      (Matrix.kronecker (precodingGramB W) (1 : Matrix (Fin Ne) (Fin Ne) ℂ)) ⊙ radarMatE Gr H
    (0 < fm ∧ ∀ i l, 0 < F i l ∧ 0 < fR i l ∧ 0 < κ i l) ∧
      (∀ i l, qh (i, l) ∈ lorentzFeasibleSet (F i l) fm) ∧
      radarSNR 1 Gr H Q W = 4 ∧
      (1 / (((Nd * Ne : ℕ) : ℝ) * 1)) *
        Complex.re (∑ p₁, ∑ p₂, star (qh p₁) * C_paper p₁ p₂ * qh p₂) = 0 := by
  intro Nd Ne K F fm fR κ H gr Gr W Q qh C_paper
  have hI : lorentzResponse 1 1 1 1 = Complex.I := by
    rw [lorentzResponse_def]
    apply Complex.ext <;> simp
  have hB : ∀ i j : Fin 2, precodingGramB W i j =
      (if i = 0 then 1 else Complex.I) * star (if j = 0 then 1 else Complex.I) := by
    intro i j
    dsimp only [Nd, K]
    rw [precodingGramB_def, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      Fin.sum_univ_one]
    simp only [Matrix.conjTranspose_apply]
    fin_cases i <;> fin_cases j <;> simp [W]
  refine ⟨⟨one_pos, fun _ _ ↦ ⟨one_pos, one_pos, one_pos⟩⟩,
    fun i l ↦ by
      dsimp only [qh, F, fm, fR, κ]
      rw [qHat_apply]
      exact lorentzResponse_mem_lorentzFeasibleSet 1 1 one_pos one_pos,
    ?_, ?_⟩
  · dsimp only [Q]
    rw [radarSNR_eq_quad]
    simp only [radarMatE_def]
    dsimp only [Nd, Ne, K, F, fm, fR, κ, H, gr, Gr]
    simp [qHat_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, hI, hB]
    norm_num
  · dsimp only [C_paper, qh]
    simp only [radarMatE_def]
    dsimp only [Nd, Ne, K, F, fm, fR, κ, H, gr, Gr]
    simp [qHat_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, hI, hB]

/-- Closed-form partial derivative
$b_{m,i,l} = -\frac{2 f_{i,l}^{\mathsf R} (F_{i,l} f_m^2)}{((f_{i,l}^{\mathsf R})^2 - f_m^2 -
j \kappa_{i,l} f_m)^2}$ of the Lorentzian response wrt $f_{i,l}^{\mathsf R}$ (`eqA1`). -/
noncomputable def lorentzDerivFR (F fm fR κ : ℝ) : ℂ :=
  -(2 * (fR : ℂ) * ((F : ℂ) * (fm : ℂ) ^ 2)) /
    (((fR : ℂ) ^ 2 - (fm : ℂ) ^ 2) - Complex.I * (κ : ℂ) * (fm : ℂ)) ^ 2

lemma lorentzDerivFR_def (F fm fR κ : ℝ) :
    lorentzDerivFR F fm fR κ =
      -(2 * (fR : ℂ) * ((F : ℂ) * (fm : ℂ) ^ 2)) /
        (((fR : ℂ) ^ 2 - (fm : ℂ) ^ 2) - Complex.I * (κ : ℂ) * (fm : ℂ)) ^ 2 := by
  simp only [lorentzDerivFR]

/-- Closed-form partial derivative
$p_{m,i,l} = \frac{j F_{i,l} f_m^3}{((f_{i,l}^{\mathsf R})^2 - f_m^2 - j \kappa_{i,l} f_m)^2}$
of the Lorentzian element response with respect to $\kappa_{i,l}$ (`Theorem 2`, `eqB1`). -/
noncomputable def lorentzDerivKappa (F fm fR κ : ℝ) : ℂ :=
  Complex.I * (F : ℂ) * (fm : ℂ) ^ 3 /
    (((fR : ℂ) ^ 2 - (fm : ℂ) ^ 2) - Complex.I * (κ : ℂ) * (fm : ℂ)) ^ 2

lemma lorentzDerivKappa_def (F fm fR κ : ℝ) :
    lorentzDerivKappa F fm fR κ =
      Complex.I * (F : ℂ) * (fm : ℂ) ^ 3 /
        (((fR : ℂ) ^ 2 - (fm : ℂ) ^ 2) - Complex.I * (κ : ℂ) * (fm : ℂ)) ^ 2 := by
  simp only [lorentzDerivKappa]

private lemma hasDerivAt_ofReal_comp (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (x : ℂ)) (1 : ℂ) t :=
  Complex.ofRealCLM.hasFDerivAt.hasDerivAt

/-- Derivative of $f^{\mathsf R} \mapsto q_m(f^{\mathsf R}, \kappa)$ (`eqA1`). -/
theorem hasDerivAt_lorentzResponse_fR (F : ℝ) {fm fR κ : ℝ}
    (hfm : 0 < fm) (hκ : 0 < κ) :
    HasDerivAt (fun x : ℝ ↦ lorentzResponse F fm x κ) (lorentzDerivFR F fm fR κ) fR := by
  have hfun :
      (fun x : ℝ ↦ lorentzResponse F fm x κ) =
        fun x : ℝ ↦ (F : ℂ) * (fm : ℂ) ^ 2 /
          (((x : ℂ) ^ 2 - (fm : ℂ) ^ 2) - Complex.I * (κ : ℂ) * (fm : ℂ)) := by
    ext x; exact lorentzResponse_def F fm x κ
  rw [hfun]
  have hden_ne := lorentzDenom_ne_zero (fR := fR) hfm hκ
  have hofReal : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) (1 : ℂ) fR := hasDerivAt_ofReal_comp fR
  have hsq : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ 2) (2 * (fR : ℂ) ^ (2 - 1) * 1) fR :=
    hofReal.pow 2
  have hden :
      HasDerivAt
        (fun x : ℝ ↦ (((x : ℂ) ^ 2 - (fm : ℂ) ^ 2) - Complex.I * (κ : ℂ) * (fm : ℂ)))
        (2 * (fR : ℂ)) fR := by
    have h0 := (hsq.sub_const ((fm : ℂ) ^ 2)).sub_const (Complex.I * (κ : ℂ) * (fm : ℂ))
    have hder : (2 * (fR : ℂ) ^ (2 - 1) * 1 : ℂ) = 2 * (fR : ℂ) := by ring
    exact hder ▸ h0
  have hnum : HasDerivAt (fun _ : ℝ ↦ (F : ℂ) * (fm : ℂ) ^ 2) (0 : ℂ) fR :=
    hasDerivAt_const fR _
  have hdiv := hnum.div hden hden_ne
  refine hdiv.congr_deriv ?_
  rw [lorentzDerivFR_def]
  ring

/-- Derivative of $\kappa \mapsto q_m(f^{\mathsf R}, \kappa)$ (`eqB1`). -/
theorem hasDerivAt_lorentzResponse_kappa (F : ℝ) {fm fR κ : ℝ}
    (hfm : 0 < fm) (hκ : 0 < κ) :
    HasDerivAt (fun y : ℝ ↦ lorentzResponse F fm fR y) (lorentzDerivKappa F fm fR κ) κ := by
  have hfun :
      (fun y : ℝ ↦ lorentzResponse F fm fR y) =
        fun y : ℝ ↦ (F : ℂ) * (fm : ℂ) ^ 2 /
          (((fR : ℂ) ^ 2 - (fm : ℂ) ^ 2) - Complex.I * (y : ℂ) * (fm : ℂ)) := by
    ext y; exact lorentzResponse_def F fm fR y
  rw [hfun]
  have hden_ne := lorentzDenom_ne_zero (fR := fR) hfm hκ
  have hofReal : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) (1 : ℂ) κ := hasDerivAt_ofReal_comp κ
  have hterm : HasDerivAt (fun y : ℝ ↦ Complex.I * (y : ℂ) * (fm : ℂ))
      (Complex.I * (1 : ℂ) * (fm : ℂ)) κ :=
    (hofReal.const_mul Complex.I).mul_const (fm : ℂ)
  have hden :
      HasDerivAt
        (fun y : ℝ ↦ (((fR : ℂ) ^ 2 - (fm : ℂ) ^ 2) - Complex.I * (y : ℂ) * (fm : ℂ)))
        (-(Complex.I * (fm : ℂ))) κ := by
    have h0 := (hterm.const_mul (-1 : ℂ)).add_const ((fR : ℂ) ^ 2 - (fm : ℂ) ^ 2)
    have hfun0 :
        (fun y : ℝ ↦ -1 * (Complex.I * (y : ℂ) * (fm : ℂ)) + ((fR : ℂ) ^ 2 - (fm : ℂ) ^ 2)) =
          fun y : ℝ ↦ (((fR : ℂ) ^ 2 - (fm : ℂ) ^ 2) - Complex.I * (y : ℂ) * (fm : ℂ)) := by
      ext y; ring
    rw [hfun0] at h0
    have hder : -1 * (Complex.I * 1 * (fm : ℂ)) = -(Complex.I * (fm : ℂ)) := by ring
    exact hder ▸ h0
  have hnum : HasDerivAt (fun _ : ℝ ↦ (F : ℂ) * (fm : ℂ) ^ 2) (0 : ℂ) κ :=
    hasDerivAt_const κ _
  have hdiv := hnum.div hden hden_ne
  refine hdiv.congr_deriv ?_
  rw [lorentzDerivKappa_def]
  ring

/-- Real directional derivative identity
$Df(x)[v] = 2\,\mathrm{Re}\!\left(\frac{\partial f}{\partial z^*}(x)[v]\right)$
for any real-valued `ℝ`-differentiable function $f : V \to \mathbb{R}$ on a complex normed
space $V$, using `TauCeti.conjWirtingerDeriv`. -/
theorem fderiv_re_eq_two_re_conjWirtingerDeriv
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {g : V → ℝ} {x : V} (hg : DifferentiableAt ℝ g x) (v : V) :
    fderiv ℝ g x v =
      2 * (TauCeti.conjWirtingerDeriv (fun y ↦ (g y : ℂ)) x v).re := by
  let G : V → ℂ := fun y ↦ (g y : ℂ)
  have hG : HasFDerivAt G (Complex.ofRealCLM.comp (fderiv ℝ g x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hg.hasFDerivAt
  have hsum :
      TauCeti.wirtingerDeriv G x v + TauCeti.conjWirtingerDeriv G x v =
        (fderiv ℝ g x v : ℂ) := by
    rw [TauCeti.wirtingerDeriv_add_conjWirtingerDeriv, hG.fderiv]
    rfl
  have hconj :
      TauCeti.conjWirtingerDeriv G x v = star (TauCeti.wirtingerDeriv G x v) :=
    TauCeti.conjWirtingerDeriv_ofReal_comp_apply g x v
  have hre := congrArg Complex.re hsum
  simp only [Complex.add_re, Complex.ofReal_re] at hre
  have hre_conj :
      (TauCeti.wirtingerDeriv G x v).re = (TauCeti.conjWirtingerDeriv G x v).re := by
    rw [hconj, Complex.star_def, Complex.conj_re]
  linarith

/-- Real-parameter chain rule via Wirtinger derivative:
$\frac{d}{dt} g(q(t)) = 2\,\mathrm{Re}\!\left(\frac{\partial g}{\partial z^*}(q(t))[q'(t)]\right)$
(`eqA1`, `eqA2`, `eqB1`, `eqB2`). -/
theorem deriv_comp_eq_two_re_conjWirtingerDeriv
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {g : V → ℝ} {q : ℝ → V} {t : ℝ}
    (hg : DifferentiableAt ℝ g (q t)) (hq : DifferentiableAt ℝ q t) :
    deriv (fun s ↦ g (q s)) t =
      2 * (TauCeti.conjWirtingerDeriv (fun y ↦ (g y : ℂ)) (q t) (deriv q t)).re := by
  have hcomp : HasDerivAt (g ∘ q) (fderiv ℝ g (q t) (deriv q t)) t :=
    hg.hasFDerivAt.comp_hasDerivAt t hq.hasDerivAt
  change deriv (g ∘ q) t = _
  rw [hcomp.deriv, fderiv_re_eq_two_re_conjWirtingerDeriv hg]

/-- Conjugate Wirtinger derivative of the squared modulus of a `ℂ`-linear functional
$L : V \to_L[\mathbb{C}] \mathbb{C}$:
$\frac{\partial}{\partial z^*} \vert L(z) \vert^2 [v] = L(x)\,\overline{L(v)}$. -/
theorem conjWirtingerDeriv_normSq_linear
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (L : V →L[ℂ] ℂ) (x v : V) :
    TauCeti.conjWirtingerDeriv (fun y ↦ (Complex.normSq (L y) : ℂ)) x v =
      L x * star (L v) := by
  have hfun : (fun y ↦ (Complex.normSq (L y) : ℂ)) = fun y ↦ L y * star (L y) := by
    ext y
    rw [Complex.star_def, Complex.mul_conj]
  rw [hfun]
  have hL_holo : DifferentiableAt ℂ L x := L.differentiableAt
  have hL_real : DifferentiableAt ℝ L x := hL_holo.restrictScalars ℝ
  have hstar_real : DifferentiableAt ℝ (fun y ↦ star (L y)) x :=
    Complex.conjCLE.differentiableAt.comp x hL_real
  have hprod := TauCeti.conjWirtingerDeriv_fun_mul hL_real hstar_real
  have h1 : TauCeti.conjWirtingerDeriv L x = 0 := hL_holo.conjWirtingerDeriv_eq_zero
  have hstar_lin :
      HasFDerivAt (fun y ↦ star (L y))
        (Complex.conjCLE.toContinuousLinearMap.comp (L.restrictScalars ℝ)) x :=
    Complex.conjCLE.hasFDerivAt.comp x (L.hasFDerivAt.restrictScalars ℝ)
  have h2 : TauCeti.conjWirtingerDeriv (fun y ↦ star (L y)) x v = star (L v) := by
    rw [TauCeti.conjWirtingerDeriv_apply, hstar_lin.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      Complex.conjCLE_apply, ContinuousLinearMap.coe_restrictScalars']
    change (2 : ℂ)⁻¹ • (star (L v) + Complex.I • star (L (Complex.I • v))) = star (L v)
    simp only [L.map_smul, smul_eq_mul, Complex.star_def, map_mul, Complex.conj_I]
    calc
      (2 : ℂ)⁻¹ * ((starRingEnd ℂ) (L v) + Complex.I * (-Complex.I * (starRingEnd ℂ) (L v)))
        = (2 : ℂ)⁻¹ * ((1 - Complex.I * Complex.I) * (starRingEnd ℂ) (L v)) := by ring
      _ = (starRingEnd ℂ) (L v) := by rw [Complex.I_mul_I]; ring
  have happ := congrArg (fun f : V →L⋆[ℂ] ℂ ↦ f v) hprod
  simp only [smul_apply, h1, smul_zero, add_zero, h2, smul_eq_mul] at happ
  exact happ

/-- Conjugate Wirtinger derivative of a quadratic form
$q \mapsto \sum_{i, j} \overline{q_i} C_{i,j} q_j$ (`XXXX`):
$\frac{\partial (q^H C q)}{\partial q^*}[v] = \sum_{i, j} \overline{v_i} C_{i,j} q_j$. -/
theorem conjWirtingerDeriv_hermitianQuad {ι : Type*} [Fintype ι]
    (C : Matrix ι ι ℂ) (q₀ v : ι → ℂ) :
    TauCeti.conjWirtingerDeriv
        (fun q : ι → ℂ ↦ ∑ i : ι, ∑ j : ι, star (q i) * C i j * q j) q₀ v =
      ∑ i : ι, ∑ j : ι, star (v i) * C i j * q₀ j := by
  let L : ι → ((ι → ℂ) →L[ℂ] ℂ) := fun i ↦ ContinuousLinearMap.proj i
  have hterm : ∀ (i j : ι),
      TauCeti.conjWirtingerDeriv
          (fun q : ι → ℂ ↦ C i j * (star (q i) * q j)) q₀ v =
        C i j * (star (v i) * q₀ j) := by
    intro i j
    have h1 : DifferentiableAt ℝ (fun q : ι → ℂ ↦ star (q i)) q₀ :=
      Complex.conjCLE.differentiableAt.comp q₀ ((L i).differentiableAt.restrictScalars ℝ)
    have h2 : DifferentiableAt ℝ (fun q : ι → ℂ ↦ q j) q₀ :=
      (L j).differentiableAt.restrictScalars ℝ
    have hmul := TauCeti.conjWirtingerDeriv_fun_mul h1 h2
    have h1_val :
        TauCeti.conjWirtingerDeriv (fun q : ι → ℂ ↦ star (q i)) q₀ v = star (v i) := by
      have hf :
          HasFDerivAt (fun q : ι → ℂ ↦ star (q i))
            (Complex.conjCLE.toContinuousLinearMap.comp ((L i).restrictScalars ℝ)) q₀ :=
        Complex.conjCLE.hasFDerivAt.comp q₀ ((L i).hasFDerivAt.restrictScalars ℝ)
      rw [TauCeti.conjWirtingerDeriv_apply, hf.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        Complex.conjCLE_apply, ContinuousLinearMap.coe_restrictScalars']
      change (2 : ℂ)⁻¹ • (star (v i) + Complex.I • star (L i (Complex.I • v))) = star (v i)
      simp only [L, ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul,
        Complex.star_def, map_mul, Complex.conj_I]
      calc
        (2 : ℂ)⁻¹ * ((starRingEnd ℂ) (v i) + Complex.I * (-Complex.I * (starRingEnd ℂ) (v i)))
          = (2 : ℂ)⁻¹ * ((1 - Complex.I * Complex.I) * (starRingEnd ℂ) (v i)) := by ring
        _ = (starRingEnd ℂ) (v i) := by rw [Complex.I_mul_I]; ring
    have h2_val :
        TauCeti.conjWirtingerDeriv (fun q : ι → ℂ ↦ q j) q₀ = 0 :=
      (L j).differentiableAt.conjWirtingerDeriv_eq_zero
    have hsmul :
        (fun q : ι → ℂ ↦ C i j * (star (q i) * q j)) =
          C i j • (fun q : ι → ℂ ↦ star (q i) * q j) := rfl
    rw [hsmul, TauCeti.conjWirtingerDeriv_const_smul, smul_apply,
      congrArg (fun f : (ι → ℂ) →L⋆[ℂ] ℂ ↦ f v) hmul]
    simp only [smul_apply, h2_val, smul_zero, zero_add, smul_eq_mul, h1_val]
    ring
  have hsum_eq :
      (fun q : ι → ℂ ↦ ∑ i : ι, ∑ j : ι, star (q i) * C i j * q j) =
        fun q : ι → ℂ ↦ ∑ p : ι × ι, C p.1 p.2 * (star (q p.1) * q p.2) := by
    ext q
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum_eq, TauCeti.conjWirtingerDeriv_fun_sum]
  · simp only [sum_apply, hterm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  · intro p _
    exact ((Complex.conjCLE.differentiableAt.comp q₀
      ((L p.1).differentiableAt.restrictScalars ℝ)).mul
      ((L p.2).differentiableAt.restrictScalars ℝ)).const_mul _

/-- Quotient rule for the conjugate Wirtinger derivative of a ratio of two real-valued
differentiable functions (`eqA1`). -/
theorem conjWirtingerDeriv_realDiv
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {num den : V → ℝ} {x : V}
    (hnum : DifferentiableAt ℝ num x) (hden : DifferentiableAt ℝ den x)
    (hden_ne : den x ≠ 0) (v : V) :
    TauCeti.conjWirtingerDeriv (fun y ↦ ((num y / den y : ℝ) : ℂ)) x v =
      ((den x : ℂ) * TauCeti.conjWirtingerDeriv (fun y ↦ (num y : ℂ)) x v -
        (num x : ℂ) * TauCeti.conjWirtingerDeriv (fun y ↦ (den y : ℂ)) x v) /
          (den x : ℂ) ^ 2 := by
  let N : V → ℂ := fun y ↦ (num y : ℂ)
  let D : V → ℂ := fun y ↦ (den y : ℂ)
  have hN : DifferentiableAt ℝ N x := Complex.ofRealCLM.differentiableAt.comp x hnum
  have hD : DifferentiableAt ℝ D x := Complex.ofRealCLM.differentiableAt.comp x hden
  have hD_ne : D x ≠ 0 := Complex.ofReal_ne_zero.mpr hden_ne
  have hqReal : DifferentiableAt ℝ (fun y ↦ (num y) * (den y)⁻¹) x :=
    hnum.mul (hden.inv hden_ne)
  have hq0 : DifferentiableAt ℝ (fun y ↦ num y / den y) x := by
    simpa only [div_eq_mul_inv] using hqReal
  have hq : DifferentiableAt ℝ (fun y ↦ ((num y / den y : ℝ) : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x hq0
  have hfun : (fun y ↦ ((num y / den y : ℝ) : ℂ)) = fun y ↦ N y / D y := by
    ext y; exact Complex.ofReal_div (num y) (den y)
  rw [hfun] at hq ⊢
  have hev : N =ᶠ[𝓝 x] fun y ↦ (N y / D y) * D y := by
    filter_upwards [hD.continuousAt.eventually_ne hD_ne] with y hy
    exact (div_mul_cancel₀ _ hy).symm
  have hprod := TauCeti.conjWirtingerDeriv_fun_mul hq hD
  have heq : TauCeti.conjWirtingerDeriv N x v =
      TauCeti.conjWirtingerDeriv (fun y ↦ (N y / D y) * D y) x v :=
    congrArg (fun f : V →L⋆[ℂ] ℂ ↦ f v) hev.conjWirtingerDeriv_eq
  have happ : TauCeti.conjWirtingerDeriv N x v =
      (N x / D x) * TauCeti.conjWirtingerDeriv D x v +
        D x * TauCeti.conjWirtingerDeriv (fun y ↦ N y / D y) x v := by
    simpa [heq, smul_eq_mul] using congrArg (fun f : V →L⋆[ℂ] ℂ ↦ f v) hprod
  have hmul :
      (TauCeti.conjWirtingerDeriv (fun y ↦ N y / D y) x v) * D x ^ 2 =
        D x * TauCeti.conjWirtingerDeriv N x v - N x * TauCeti.conjWirtingerDeriv D x v := by
    have hmul1 := congrArg (· * D x) happ
    simp only [add_mul] at hmul1
    have hdx : (N x / D x) * TauCeti.conjWirtingerDeriv D x v * D x =
        N x * TauCeti.conjWirtingerDeriv D x v := by
      rw [mul_right_comm, div_mul_cancel₀ _ hD_ne]
    rw [hdx] at hmul1
    linear_combination -hmul1
  exact eq_div_of_mul_eq (pow_ne_zero 2 hD_ne) hmul

end Papers.arxiv_2607_03389
