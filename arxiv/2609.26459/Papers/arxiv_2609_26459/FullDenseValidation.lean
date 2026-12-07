module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Wildt, Wolfgang Nowak, "Fast
   Karhunen-Loève Expansions via FFT-Accelerated Toeplitz Operators", arXiv:2609.26459,
   https://arxiv.org/abs/2609.26459v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_26459.KernelValidation

/-!
# Full-Dense Spectral Reference Validation of Matrix-Free BTTB Lanczos (Table 1)

Formalizes the direct comparison of matrix-free BTTB and masked-FFT Lanczos against the full-dense
eigendecomposition reference `hK : K.IsHermitian` from Section 3 and Table 1 (`tbl-validation`,
`fft_kld.tex`, lines 268--327) of `arXiv:2609.26459`:

1. **Full-dense reference targets**: `fullDenseTopValues` (`λ₁^full ≥ ... ≥ λ_m^full`) and
   `fullDenseTopBasisMatrix` (`Q_full` with orthonormal full-dense eigenvectors).
2. **Convergence & exact-arithmetic agreement against Full Dense**:
   - `Table1FullDenseSpectralAgreement` / `Table1FullDenseAgreement` (single-seed Lanczos) and
     `Table1SubspaceFullDenseSpectralAgreement` / `Table1SubspaceFullDenseAgreement` /
     `Table1SubspaceFullDenseContract` (block/subspace Rayleigh--Ritz via `matvecCols mv Q`,
     handling repeated eigenvalues without vacuity).
   - `lanczos_breakdown_normalizedResidual_eq_zero_fullDense`: exact breakdown yields zero
     residual against `K` normalized by the true full-dense `λ₁^full`.
   - `invariant_krylov_table1_vs_fullDense`: any `k`-step exact-breakdown Lanczos run whose Krylov
     subspace contains the top `k` full-dense modes achieves exact eigenvalue, residual, and
     (under a spectral gap at rank `m`) principal-angle agreement against Full Dense.
   - `invariant_subspace_table1_vs_fullDense` and `table1SubspaceFullDenseContract_of_posDef`:
     unconditionally non-vacuous block/subspace agreement for arbitrary `K.PosDef` (including
     degenerate spectra).
   - `full_krylov_table1_vs_fullDense`, `full_krylov_table1_vs_fullDense_of_simple_spectrum`, and
     `distinct_top_eigenvalues_krylov_vs_fullDense` (`k ≤ N` constructive eigenvector-combination
     convergence without running to `k = N`).
3. **Table 1 & non-vacuous witnesses**: `TensorGrid.paper_table1_fullDense_validation` and the
   unconditional simple-spectrum `3`-cell witness
   `TensorGrid.unitGrid3_negSpec_fullDense_validation_witness`.

## Main declarations

- `fullDenseTopValues`, `fullDenseTopBasisMatrix`, `fullDenseTopBasisMatrix_transpose_mul_self`,
  `Table1FullDenseSpectralAgreement`, `Table1FullDenseAgreement`,
  `Table1SubspaceFullDenseSpectralAgreement`, `Table1SubspaceFullDenseAgreement`,
  `Table1SubspaceFullDenseContract`.
- `lanczos_breakdown_normalizedResidual_eq_zero_fullDense`,
  `invariant_krylov_table1_vs_fullDense`, `invariant_subspace_table1_vs_fullDense`,
  `table1SubspaceFullDenseContract_of_posDef`, `full_krylov_table1_vs_fullDense`,
  `full_krylov_table1_vs_fullDense_of_simple_spectrum`,
  `distinct_top_eigenvalues_krylov_vs_fullDense`.
- `TensorGrid.paper_table1_fullDense_validation`,
  `TensorGrid.unitGrid3_negSpec_fullDense_validation_witness`.

## Source correspondence

- `fft_kld.tex` (`arXiv:2609.26459`): Section 3 (lines 268--327, Table 1).

## Formalization Notes

Because Lean formalizes exact real arithmetic rather than IEEE-754 floating-point execution or
ARPACK/LAPACK calls, exact convergence (`maxRelEigenvalueErr = 0`, `maxNormalizedResidualNorm = 0`,
and `maxPrincipalAngle = 0` under a spectral gap at rank `m`) holds upon Krylov breakdown on an
invariant subspace containing the top `k` eigenmodes (in particular at `k = N` when the spectrum
is simple, or at smaller `k` for seeds spanning the top `k` distinct eigenvalues), and universally
via `Table1SubspaceFullDenseContract` (block/subspace Rayleigh--Ritz) even when symmetries produce
repeated eigenvalues.

None other.
-/

public section

namespace Papers.arxiv_2609_26459

open Matrix
open scoped InnerProductSpace RealInnerProductSpace MatrixOrder

section FullDenseComparison

/-- Leading `m ≤ Fintype.card I` sorted full-dense eigenvalues of a Hermitian matrix `K`. -/
@[expose] noncomputable def fullDenseTopValues {I : Type*} [Fintype I] [DecidableEq I]
    {K : Matrix I I ℝ} (hK : K.IsHermitian) (m : ℕ) (hmN : m ≤ Fintype.card I) :
    Fin m → ℝ :=
  fun i ↦ hK.eigenvalues₀ ⟨i.1, i.2.trans_le hmN⟩

theorem fullDenseTopValues_def {I : Type*} [Fintype I] [DecidableEq I]
    {K : Matrix I I ℝ} (hK : K.IsHermitian) (m : ℕ) (hmN : m ≤ Fintype.card I) :
    fullDenseTopValues hK m hmN = fun i ↦ hK.eigenvalues₀ ⟨i.1, i.2.trans_le hmN⟩ := rfl

@[simp] theorem fullDenseTopValues_apply {I : Type*} [Fintype I] [DecidableEq I]
    {K : Matrix I I ℝ} (hK : K.IsHermitian) (m : ℕ) (hmN : m ≤ Fintype.card I) (i : Fin m) :
    fullDenseTopValues hK m hmN i = hK.eigenvalues₀ ⟨i.1, i.2.trans_le hmN⟩ := rfl

/-- Full-dense `I × Fin m` eigenvector matrix `Q_full` whose columns are the leading `m`
orthonormal eigenvectors of `hK : K.IsHermitian`. -/
@[expose] noncomputable def fullDenseTopBasisMatrix {I : Type*} [Fintype I] [DecidableEq I]
    {K : Matrix I I ℝ} (hK : K.IsHermitian) (m : ℕ) (hmN : m ≤ Fintype.card I) :
    Matrix I (Fin m) ℝ :=
  let e : Fin (Fintype.card I) ≃ I := Fintype.equivOfCardEq (Fintype.card_fin _)
  Matrix.of fun p (i : Fin m) ↦ (hK.eigenvectorBasis (e ⟨i.1, i.2.trans_le hmN⟩)).ofLp p

theorem fullDenseTopBasisMatrix_def {I : Type*} [Fintype I] [DecidableEq I]
    {K : Matrix I I ℝ} (hK : K.IsHermitian) (m : ℕ) (hmN : m ≤ Fintype.card I) :
    fullDenseTopBasisMatrix hK m hmN =
      let e : Fin (Fintype.card I) ≃ I := Fintype.equivOfCardEq (Fintype.card_fin _)
      Matrix.of fun p (i : Fin m) ↦ (hK.eigenvectorBasis (e ⟨i.1, i.2.trans_le hmN⟩)).ofLp p :=
  rfl

@[simp] theorem fullDenseTopBasisMatrix_apply {I : Type*} [Fintype I] [DecidableEq I]
    {K : Matrix I I ℝ} (hK : K.IsHermitian) (m : ℕ) (hmN : m ≤ Fintype.card I)
    (p : I) (i : Fin m) :
    fullDenseTopBasisMatrix hK m hmN p i =
      (hK.eigenvectorBasis
        ((Fintype.equivOfCardEq (Fintype.card_fin _)) ⟨i.1, i.2.trans_le hmN⟩)).ofLp p :=
  rfl

/-- The columns of `fullDenseTopBasisMatrix hK m hmN` are orthonormal: `Q_fullᵀ * Q_full = 1`. -/
theorem fullDenseTopBasisMatrix_transpose_mul_self {I : Type*} [Fintype I] [DecidableEq I]
    {K : Matrix I I ℝ} (hK : K.IsHermitian) (m : ℕ) (hmN : m ≤ Fintype.card I) :
    (fullDenseTopBasisMatrix hK m hmN)ᵀ * fullDenseTopBasisMatrix hK m hmN = 1 := by
  let e : Fin (Fintype.card I) ≃ I := Fintype.equivOfCardEq (Fintype.card_fin _)
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
    fullDenseTopBasisMatrix_apply]
  have hinner :
      (∑ p : I,
        (hK.eigenvectorBasis (e ⟨i.1, i.2.trans_le hmN⟩)).ofLp p *
          (hK.eigenvectorBasis (e ⟨j.1, j.2.trans_le hmN⟩)).ofLp p) =
        ⟪hK.eigenvectorBasis (e ⟨j.1, j.2.trans_le hmN⟩),
          hK.eigenvectorBasis (e ⟨i.1, i.2.trans_le hmN⟩)⟫_ℝ := by
    simp [PiLp.inner_apply, RCLike.inner_apply]
  rw [hinner]
  by_cases hij : i = j
  · subst hij; simp [hK.eigenvectorBasis.orthonormal.1]
  · have hne : e ⟨j.1, j.2.trans_le hmN⟩ ≠ e ⟨i.1, i.2.trans_le hmN⟩ := fun h ↦ by
      have := congrArg Fin.val (e.injective h); exact hij (Fin.ext (by simpa using this.symm))
    simp [hij, hK.eigenvectorBasis.orthonormal.2 hne]

/-- Eigenvalue and residual Table 1 agreement of matrix-free Lanczos (`mv`) against the full-dense
eigendecomposition `hK : K.IsHermitian` (used both when spectra are simple and when repeated
eigenvalues straddle truncation rank `m`). -/
@[expose] def Table1FullDenseSpectralAgreement {I : Type*} [Fintype I] [DecidableEq I]
    (K : Matrix I I ℝ) (hK : K.IsHermitian) (mv : (I → ℝ) → (I → ℝ))
    (v₀ : EuclideanSpace ℝ I) (k m : ℕ) (hm : 0 < m) (hmN : m ≤ Fintype.card I)
    (hmk : m ≤ k) : Prop :=
  let L₂ := fun v : EuclideanSpace ℝ I ↦ WithLp.toLp 2 (mv v.ofLp)
  ∃ (hH₂ : (arnoldiH L₂ v₀ k).IsHermitian),
    let lam_full := fullDenseTopValues hK m hmN
    let lam_bttb := topRitzValues hH₂ m hmk
    let Q_bttb := topRitzBasisMatrix (arnoldiQ L₂ v₀ k) hH₂ m hmk
    let v_bttb := topRitzVectors (arnoldiQ L₂ v₀ k) hH₂ m hmk
    (∀ i, 0 < lam_full i) ∧
      maxRelEigenvalueErr lam_full lam_bttb = 0 ∧
      Q_bttbᵀ * Q_bttb = 1 ∧
      maxNormalizedResidualNorm K (lam_full ⟨0, hm⟩) lam_bttb v_bttb = 0

/-- Full three-column Table 1 agreement of matrix-free Lanczos (`mv`) against the full-dense
eigendecomposition `hK : K.IsHermitian`: zero relative eigenvalue error, zero largest principal
angle between top-`m` subspaces, and zero normalized residual norm against `K` and `λ₁^full`. -/
@[expose] def Table1FullDenseAgreement {I : Type*} [Fintype I] [DecidableEq I]
    (K : Matrix I I ℝ) (hK : K.IsHermitian) (mv : (I → ℝ) → (I → ℝ))
    (v₀ : EuclideanSpace ℝ I) (k m : ℕ) (hm : 0 < m) (hmN : m ≤ Fintype.card I)
    (hmk : m ≤ k) : Prop :=
  let L₂ := fun v : EuclideanSpace ℝ I ↦ WithLp.toLp 2 (mv v.ofLp)
  ∃ (hH₂ : (arnoldiH L₂ v₀ k).IsHermitian),
    let lam_full := fullDenseTopValues hK m hmN
    let Q_full := fullDenseTopBasisMatrix hK m hmN
    let lam_bttb := topRitzValues hH₂ m hmk
    let Q_bttb := topRitzBasisMatrix (arnoldiQ L₂ v₀ k) hH₂ m hmk
    let v_bttb := topRitzVectors (arnoldiQ L₂ v₀ k) hH₂ m hmk
    (∀ i, 0 < lam_full i) ∧
      maxRelEigenvalueErr lam_full lam_bttb = 0 ∧
      Q_fullᵀ * Q_full = 1 ∧ Q_bttbᵀ * Q_bttb = 1 ∧
      (LinearMap.range Q_full.toEuclideanLin).maxPrincipalAngle
        (LinearMap.range Q_bttb.toEuclideanLin) = 0 ∧
      maxNormalizedResidualNorm K (lam_full ⟨0, hm⟩) lam_bttb v_bttb = 0

theorem table1FullDenseAgreement_toSpectral {I : Type*} [Fintype I] [DecidableEq I]
    {K : Matrix I I ℝ} {hK : K.IsHermitian} {mv : (I → ℝ) → (I → ℝ)}
    {v₀ : EuclideanSpace ℝ I} {k m : ℕ} {hm : 0 < m} {hmN : m ≤ Fintype.card I}
    {hmk : m ≤ k} (h : Table1FullDenseAgreement K hK mv v₀ k m hm hmN hmk) :
    Table1FullDenseSpectralAgreement K hK mv v₀ k m hm hmN hmk := by
  rcases h with ⟨hH₂, hpos, herr, _, hQb, _, hres⟩
  exact ⟨hH₂, hpos, herr, hQb, hres⟩

/-- Eigenvalue and residual Table 1 agreement of matrix-free block/subspace Rayleigh--Ritz (`mv`
acting columnwise via `matvecCols mv Q` on an orthonormal basis `Q : Matrix I (Fin r) ℝ`) against
the full-dense eigendecomposition `hK : K.IsHermitian`. -/
@[expose] def Table1SubspaceFullDenseSpectralAgreement {I : Type*} [Fintype I] [DecidableEq I]
    (K : Matrix I I ℝ) (hK : K.IsHermitian) (mv : (I → ℝ) → (I → ℝ)) {r : ℕ}
    (Q : Matrix I (Fin r) ℝ) (m : ℕ) (hm : 0 < m) (hmN : m ≤ Fintype.card I)
    (hmr : m ≤ r) : Prop :=
  let B := Qᵀ * matvecCols mv Q
  ∃ (hB : B.IsHermitian),
    let lam_full := fullDenseTopValues hK m hmN
    let lam_bttb := topRitzValues hB m hmr
    let Q_bttb := topRitzBasisMatrix Q hB m hmr
    let v_bttb := topRitzVectors Q hB m hmr
    (∀ i, 0 < lam_full i) ∧
      maxRelEigenvalueErr lam_full lam_bttb = 0 ∧
      Q_bttbᵀ * Q_bttb = 1 ∧
      maxNormalizedResidualNorm K (lam_full ⟨0, hm⟩) lam_bttb v_bttb = 0

/-- Full three-column Table 1 agreement of matrix-free block/subspace Rayleigh--Ritz (`mv` acting
via `matvecCols mv Q`) against the full-dense eigendecomposition `hK : K.IsHermitian`: zero
relative eigenvalue error, zero largest principal angle, and zero normalized residual norm. -/
@[expose] def Table1SubspaceFullDenseAgreement {I : Type*} [Fintype I] [DecidableEq I]
    (K : Matrix I I ℝ) (hK : K.IsHermitian) (mv : (I → ℝ) → (I → ℝ)) {r : ℕ}
    (Q : Matrix I (Fin r) ℝ) (m : ℕ) (hm : 0 < m) (hmN : m ≤ Fintype.card I)
    (hmr : m ≤ r) : Prop :=
  let B := Qᵀ * matvecCols mv Q
  ∃ (hB : B.IsHermitian),
    let lam_full := fullDenseTopValues hK m hmN
    let Q_full := fullDenseTopBasisMatrix hK m hmN
    let lam_bttb := topRitzValues hB m hmr
    let Q_bttb := topRitzBasisMatrix Q hB m hmr
    let v_bttb := topRitzVectors Q hB m hmr
    (∀ i, 0 < lam_full i) ∧
      maxRelEigenvalueErr lam_full lam_bttb = 0 ∧
      Q_fullᵀ * Q_full = 1 ∧ Q_bttbᵀ * Q_bttb = 1 ∧
      (LinearMap.range Q_full.toEuclideanLin).maxPrincipalAngle
        (LinearMap.range Q_bttb.toEuclideanLin) = 0 ∧
      maxNormalizedResidualNorm K (lam_full ⟨0, hm⟩) lam_bttb v_bttb = 0

/-- Non-vacuous Table 1 Full-Dense validation contract for matrix-free `mv` at rank `m`:
every orthonormal `r`-column basis `Q` (`m ≤ r ≤ |I|`) covering the top `r` eigenmodes of `K`
agrees identically with Full Dense (and achieves zero principal angle under a spectral gap at `m`),
and such an orthonormal basis unconditionally exists even when symmetries cause repeated
eigenvalues. -/
@[expose] def Table1SubspaceFullDenseContract {I : Type*} [Fintype I] [DecidableEq I]
    (K : Matrix I I ℝ) (hK : K.IsHermitian) (mv : (I → ℝ) → (I → ℝ))
    (m : ℕ) (hm : 0 < m) (hmN : m ≤ Fintype.card I) : Prop :=
  (∀ {r : ℕ} (hmr : m ≤ r) (hrN : r ≤ Fintype.card I) (Q : Matrix I (Fin r) ℝ),
    Qᵀ * Q = 1 →
    (∀ j : Fin r,
      hK.eigenvectorBasis
          ((Fintype.equivOfCardEq (Fintype.card_fin _)) ⟨j.1, j.2.trans_le hrN⟩) ∈
        LinearMap.range Q.toEuclideanLin) →
    Table1SubspaceFullDenseSpectralAgreement K hK mv Q m hm hmN hmr ∧
      ((∀ h : m < Fintype.card I,
          hK.eigenvalues₀ ⟨m, h⟩ <
            hK.eigenvalues₀ ⟨m - 1, Nat.lt_of_le_of_lt (Nat.sub_le m 1) h⟩) →
        Table1SubspaceFullDenseAgreement K hK mv Q m hm hmN hmr)) ∧
  (∃ Q : Matrix I (Fin m) ℝ, Qᵀ * Q = 1 ∧
    Table1SubspaceFullDenseSpectralAgreement K hK mv Q m hm hmN le_rfl ∧
    ((∀ h : m < Fintype.card I,
        hK.eigenvalues₀ ⟨m, h⟩ <
          hK.eigenvalues₀ ⟨m - 1, Nat.lt_of_le_of_lt (Nat.sub_le m 1) h⟩) →
      Table1SubspaceFullDenseAgreement K hK mv Q m hm hmN le_rfl))

private lemma fullDenseTopValues_pos {I : Type*} [Fintype I] [DecidableEq I]
    {K : Matrix I I ℝ} (hKpd : K.PosDef) (m : ℕ) (hmN : m ≤ Fintype.card I)
    (i : Fin m) : 0 < fullDenseTopValues hKpd.isHermitian m hmN i := by
  let e : Fin (Fintype.card I) ≃ I := Fintype.equivOfCardEq (Fintype.card_fin _)
  have heq : fullDenseTopValues hKpd.isHermitian m hmN i =
      hKpd.isHermitian.eigenvalues (e ⟨i.1, i.2.trans_le hmN⟩) := by
    change hKpd.isHermitian.eigenvalues₀ ⟨i.1, i.2.trans_le hmN⟩ =
      hKpd.isHermitian.eigenvalues₀ (e.symm (e ⟨i.1, i.2.trans_le hmN⟩))
    rw [Equiv.symm_apply_apply]
  rw [heq]; exact hKpd.eigenvalues_pos _

/-- Whenever `k`-step matrix-free Lanczos (`∀ v, mv v = K *ᵥ v`, `0 < m ≤ k`) reaches exact
breakdown `arnoldiSubdiag L₁ v₀ (k - 1) = 0`, every Ritz pair is an exact eigenpair of `K` and
has zero `maxNormalizedResidualNorm` normalized by the true full-dense `λ₁^full`. -/
theorem lanczos_breakdown_normalizedResidual_eq_zero_fullDense {I : Type*} [Fintype I]
    [DecidableEq I] {K : Matrix I I ℝ} (hKpd : K.PosDef) {mv : (I → ℝ) → (I → ℝ)}
    (hmv : ∀ v, mv v = K *ᵥ v) {v₀ : EuclideanSpace ℝ I} (hv₀ : v₀ ≠ 0) {k m : ℕ}
    (hm : 0 < m) (hmN : m ≤ Fintype.card I) (hmk : m ≤ k)
    (hnd : ∀ j, j + 1 < k →
      arnoldiSubdiag (fun v ↦ WithLp.toLp 2 (K *ᵥ v.ofLp)) v₀ j ≠ 0)
    (hbd : arnoldiSubdiag (fun v ↦ WithLp.toLp 2 (K *ᵥ v.ofLp)) v₀ (k - 1) = 0) :
    let L₂ := fun v : EuclideanSpace ℝ I ↦ WithLp.toLp 2 (mv v.ofLp)
    ∃ hH₂ : (arnoldiH L₂ v₀ k).IsHermitian,
      maxNormalizedResidualNorm K (fullDenseTopValues hKpd.isHermitian m hmN ⟨0, hm⟩)
        (topRitzValues hH₂ m hmk) (topRitzVectors (arnoldiQ L₂ v₀ k) hH₂ m hmk) = 0 := by
  classical
  have hk : 0 < k := hm.trans_le hmk
  let L₁ := fun v : EuclideanSpace ℝ I ↦ WithLp.toLp 2 (K *ᵥ v.ofLp)
  let L₂ := fun v : EuclideanSpace ℝ I ↦ WithLp.toLp 2 (mv v.ofLp)
  obtain ⟨-, hH₁, hH₂, hrest⟩ :=
    symmetric_ritz_substitution_invariant hKpd.isHermitian.isSymm (fun _ ↦ rfl) hmv hv₀ hk hnd
  have hlam_eq : topRitzValues hH₂ m hmk = topRitzValues hH₁ m hmk := by
    ext i; exact congrFun (hrest hH₁ hH₂).1.symm _
  have hQ_eq : topRitzBasisMatrix (arnoldiQ L₁ v₀ k) hH₁ m hmk =
      topRitzBasisMatrix (arnoldiQ L₂ v₀ k) hH₂ m hmk := by
    ext p i; exact congrFun ((hrest hH₁ hH₂).2 _).1 p
  have hv_eq : topRitzVectors (arnoldiQ L₂ v₀ k) hH₂ m hmk =
      topRitzVectors (arnoldiQ L₁ v₀ k) hH₁ m hmk :=
    funext fun i ↦ WithLp.ofLp_injective 2
      (funext fun p ↦ congrArg (fun M : Matrix I (Fin m) ℝ ↦ M p i) hQ_eq.symm)
  have hL : ∀ v : EuclideanSpace ℝ I, L₁ v = K.toEuclideanLin v := fun _ ↦ rfl
  have hdecomp := isArnoldiDecomp_arnoldi hL hv₀ hk hnd
  have hv_eig : ∀ i : Fin m, K *ᵥ (topRitzVectors (arnoldiQ L₂ v₀ k) hH₂ m hmk i).ofLp =
      topRitzValues hH₂ m hmk i • (topRitzVectors (arnoldiQ L₂ v₀ k) hH₂ m hmk i).ofLp :=
    fun i ↦ by
      rw [hv_eq, hlam_eq]
      let idx : Fin (Fintype.card (Fin k)) :=
        ⟨i.1, by rw [Fintype.card_fin]; exact i.2.trans_le hmk⟩
      let j : Fin k := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin k)))) idx
      have hcol : (topRitzVectors (arnoldiQ L₁ v₀ k) hH₁ m hmk i).ofLp =
          arnoldiQ L₁ v₀ k *ᵥ ⇑(hH₁.eigenvectorBasis j) := by ext p; rfl
      have hlam_i : topRitzValues hH₁ m hmk i = hH₁.eigenvalues j := by
        change hH₁.eigenvalues₀ idx =
          hH₁.eigenvalues₀
            ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin k)))).symm j)
        rw [Equiv.symm_apply_apply]
      rw [hcol, hlam_i]
      exact isArnoldiDecomp_mulVec_ritzVec_eq_of_subdiag_eq_zero hk hdecomp hbd
        (hH₁.mulVec_eigenvectorBasis j)
  exact ⟨hH₂, maxNormalizedResidualNorm_eigenvectors (fullDenseTopValues_pos hKpd m hmN ⟨0, hm⟩)
    hv_eig⟩

private lemma fullDense_eigenvectorBasis_of_apply_eq {I : Type*} [Fintype I] [DecidableEq I]
    {K : Matrix I I ℝ} (hK : K.IsHermitian) {k m : ℕ} (hmk : m ≤ k) (hkN : k ≤ Fintype.card I)
    {w : Fin m → EuclideanSpace ℝ I} (hw_orth : Orthonormal ℝ w)
    (hw_eig : ∀ i : Fin m, K.toEuclideanLin (w i) = fullDenseTopValues hK m (hmk.trans hkN) i • w i)
    (hgap : ∀ h : m < Fintype.card I,
      hK.eigenvalues₀ ⟨m, h⟩ <
        hK.eigenvalues₀ ⟨m - 1, Nat.lt_of_le_of_lt (Nat.sub_le m 1) h⟩) :
    LinearMap.range (fullDenseTopBasisMatrix hK m (hmk.trans hkN)).toEuclideanLin =
      Submodule.span ℝ (Set.range w) := by
  let e : Fin (Fintype.card I) ≃ I := Fintype.equivOfCardEq (Fintype.card_fin _)
  let hmN : m ≤ Fintype.card I := hmk.trans hkN
  let u : Fin (Fintype.card I) → EuclideanSpace ℝ I := fun j ↦ hK.eigenvectorBasis (e j)
  let Qfull := fullDenseTopBasisMatrix hK m hmN
  have hQfull_orth : Qfullᵀ * Qfull = 1 := fullDenseTopBasisMatrix_transpose_mul_self hK m hmN
  have hu_eig : ∀ j, K.toEuclideanLin (u j) = hK.eigenvalues₀ j • u j := fun j ↦
    WithLp.ofLp_injective 2 (by simpa [u, Matrix.IsHermitian.eigenvalues, e] using
      hK.mulVec_eigenvectorBasis (e j))
  have hrange_Qfull : LinearMap.range Qfull.toEuclideanLin =
      Submodule.span ℝ (Set.range fun i : Fin m ↦ u ⟨i.1, i.2.trans_le hmN⟩) := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      have hvec : Qfull.toEuclideanLin x =
          ∑ i : Fin m, x.ofLp i • u ⟨i.1, i.2.trans_le hmN⟩ := by
        ext p
        simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Qfull,
          fullDenseTopBasisMatrix_apply, u, e, mul_comm]
      rw [hvec]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
      refine ⟨EuclideanSpace.single i (1 : ℝ), ?_⟩
      ext p
      simp [Matrix.toLpLin_apply, EuclideanSpace.single, Qfull,
        fullDenseTopBasisMatrix_apply, u, e]
  have hw_le : Submodule.span ℝ (Set.range w) ≤ LinearMap.range Qfull.toEuclideanLin := by
    rw [hrange_Qfull, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hrepr : w i = ∑ j : Fin (Fintype.card I), ⟪u j, w i⟫_ℝ • u j := by
      have hs := (hK.eigenvectorBasis.sum_repr' (w i)).symm
      exact hs.trans (Fintype.sum_equiv e (fun j ↦ ⟪u j, w i⟫_ℝ • u j)
        (fun r ↦ ⟪hK.eigenvectorBasis r, w i⟫_ℝ • hK.eigenvectorBasis r) fun _ ↦ rfl).symm
    have hzero : ∀ j : Fin (Fintype.card I), m ≤ j.1 → ⟪u j, w i⟫_ℝ = 0 := fun j hj ↦ by
      have hm_lt : m < Fintype.card I := hj.trans_lt j.2
      have hgap_m := hgap hm_lt
      have hi_ge : hK.eigenvalues₀ ⟨m - 1, Nat.lt_of_le_of_lt (Nat.sub_le m 1) hm_lt⟩ ≤
          fullDenseTopValues hK m hmN i :=
        hK.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by omega))
      have hj_le : hK.eigenvalues₀ j ≤ hK.eigenvalues₀ ⟨m, hm_lt⟩ :=
        hK.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hj)
      have hne : hK.eigenvalues₀ j ≠ fullDenseTopValues hK m hmN i := by linarith
      have hsym : ⟪K.toEuclideanLin (u j), w i⟫_ℝ = ⟪u j, K.toEuclideanLin (w i)⟫_ℝ :=
        (isSymmetric_toEuclideanLin_iff.mpr hK) (u j) (w i)
      rw [hu_eig j, hw_eig i, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at hsym
      have hmul : (hK.eigenvalues₀ j - fullDenseTopValues hK m hmN i) * ⟪u j, w i⟫_ℝ = 0 := by
        linarith
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)
    let S : Finset (Fin (Fintype.card I)) := Finset.univ.filter fun j ↦ j.1 < m
    have hsum_eq : ∑ j : Fin (Fintype.card I), ⟪u j, w i⟫_ℝ • u j =
        ∑ j ∈ S, ⟪u j, w i⟫_ℝ • u j := by
      rw [← Finset.sum_add_sum_compl S]
      have hc : ∑ j ∈ Sᶜ, ⟪u j, w i⟫_ℝ • u j = 0 := Finset.sum_eq_zero fun j hj ↦ by
        have hge : m ≤ j.1 := by
          have : ¬ j.1 < m := by simpa [S] using Finset.mem_compl.mp hj
          omega
        rw [hzero j hge, zero_smul]
      rw [hc, add_zero]
    rw [hrepr, hsum_eq]
    refine Submodule.sum_mem _ fun j hj ↦ ?_
    have hj_lt : j.1 < m := (Finset.mem_filter.mp hj).2
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j.1, hj_lt⟩, rfl⟩)
  have hdim_w : Module.finrank ℝ (Submodule.span ℝ (Set.range w)) = m := by
    rw [finrank_span_eq_card hw_orth.linearIndependent, Fintype.card_fin]
  have hdim_Q : Module.finrank ℝ (LinearMap.range Qfull.toEuclideanLin) = m :=
    finrank_range_toEuclideanLin_of_transpose_mul_self hQfull_orth
  exact (Submodule.eq_of_le_of_finrank_eq hw_le (hdim_w.trans hdim_Q.symm)).symm

/-- **Invariant-subspace convergence of matrix-free Lanczos to Full Dense** (`m ≤ k ≤ N`):
if `K.PosDef`, `∀ v, mv v = K *ᵥ v`, `k`-step Lanczos breaks down at `k - 1`, and its Krylov
basis `range (arnoldiQ L₁ v₀ k)` contains the top `k` full-dense eigenvectors of `K`, then
1. `Table1FullDenseSpectralAgreement` (`maxRelEigenvalueErr = 0`, `maxNormalizedResidualNorm = 0`
   normalized by `λ₁^full`) holds unconditionally;
2. under a spectral gap `λ_{m+1}^full < λ_m^full` (when `m < N`), full `Table1FullDenseAgreement`
   (including `maxPrincipalAngle = 0` against `fullDenseTopBasisMatrix`) holds. -/
theorem invariant_krylov_table1_vs_fullDense {I : Type*} [Fintype I] [DecidableEq I]
    {K : Matrix I I ℝ} (hKpd : K.PosDef) {mv : (I → ℝ) → (I → ℝ)} (hmv : ∀ v, mv v = K *ᵥ v)
    {v₀ : EuclideanSpace ℝ I} (hv₀ : v₀ ≠ 0) {k m : ℕ} (hm : 0 < m)
    (hmk : m ≤ k) (hkN : k ≤ Fintype.card I)
    (hnd : ∀ j, j + 1 < k →
      arnoldiSubdiag (fun v ↦ WithLp.toLp 2 (K *ᵥ v.ofLp)) v₀ j ≠ 0)
    (hbd : arnoldiSubdiag (fun v ↦ WithLp.toLp 2 (K *ᵥ v.ofLp)) v₀ (k - 1) = 0)
    (hcov : ∀ j : Fin k,
      hKpd.isHermitian.eigenvectorBasis
          ((Fintype.equivOfCardEq (Fintype.card_fin _)) ⟨j.1, j.2.trans_le hkN⟩) ∈
        LinearMap.range
          (arnoldiQ (fun v ↦ WithLp.toLp 2 (K *ᵥ v.ofLp)) v₀ k).toEuclideanLin) :
    Table1FullDenseSpectralAgreement K hKpd.isHermitian mv v₀ k m hm (hmk.trans hkN) hmk ∧
      ((∀ h : m < Fintype.card I,
          hKpd.isHermitian.eigenvalues₀ ⟨m, h⟩ <
            hKpd.isHermitian.eigenvalues₀ ⟨m - 1, Nat.lt_of_le_of_lt (Nat.sub_le m 1) h⟩) →
        Table1FullDenseAgreement K hKpd.isHermitian mv v₀ k m hm (hmk.trans hkN) hmk) := by
  classical
  have hk : 0 < k := hm.trans_le hmk
  let hK := hKpd.isHermitian
  let hmN : m ≤ Fintype.card I := hmk.trans hkN
  let L₁ := fun v : EuclideanSpace ℝ I ↦ WithLp.toLp 2 (K *ᵥ v.ofLp)
  let L₂ := fun v : EuclideanSpace ℝ I ↦ WithLp.toLp 2 (mv v.ofLp)
  let Q₁ := arnoldiQ L₁ v₀ k
  let Q₂ := arnoldiQ L₂ v₀ k
  obtain ⟨hHeq, hH₁, hH₂, hrest⟩ :=
    symmetric_ritz_substitution_invariant hK.isSymm (fun _ ↦ rfl) hmv hv₀ hk hnd
  have hQ₁_orth : Q₁ᵀ * Q₁ = 1 := arnoldiQ_transpose_mul_self L₁ hv₀ hnd
  have hL : ∀ v : EuclideanSpace ℝ I, L₁ v = K.toEuclideanLin v := fun _ ↦ rfl
  have hdecomp := isArnoldiDecomp_arnoldi hL hv₀ hk hnd
  have hHeq₁ : arnoldiH L₁ v₀ k = Q₁ᵀ * K * Q₁ := by
    have hcomp := hdecomp.conjTranspose_mul_mul
    change Q₁ᴴ * K * Q₁ = arnoldiH L₁ v₀ k at hcomp
    rwa [show Q₁ᴴ = Q₁ᵀ from by ext; simp, eq_comm] at hcomp
  let e : Fin (Fintype.card I) ≃ I := Fintype.equivOfCardEq (Fintype.card_fin _)
  let u : Fin k → EuclideanSpace ℝ I := fun j ↦ hK.eigenvectorBasis (e ⟨j.1, j.2.trans_le hkN⟩)
  let μ : Fin k → ℝ := fun j ↦ hK.eigenvalues₀ ⟨j.1, j.2.trans_le hkN⟩
  have hu_orth : Orthonormal ℝ u :=
    hK.eigenvectorBasis.orthonormal.comp _ fun a b hab ↦
      Fin.ext (by simpa using congrArg Fin.val (e.injective hab))
  have hu_proj : ∀ j : Fin k, Q₁.toEuclideanLin (Q₁ᵀ.toEuclideanLin (u j)) = u j := fun j ↦ by
    obtain ⟨y, hy⟩ := hcov j
    have hy' : Q₁.toEuclideanLin y = u j := hy
    calc Q₁.toEuclideanLin (Q₁ᵀ.toEuclideanLin (u j))
        = Q₁.toEuclideanLin (Q₁ᵀ.toEuclideanLin (Q₁.toEuclideanLin y)) := by rw [hy']
      _ = Q₁.toEuclideanLin ((Q₁ᵀ * Q₁).toEuclideanLin y) := by
            rw [← LinearMap.comp_apply (f := Q₁ᵀ.toEuclideanLin) (g := Q₁.toEuclideanLin),
              ← Matrix.toLpLin_mul_same 2 Q₁ᵀ Q₁]
      _ = u j := by rw [hQ₁_orth, Matrix.toLpLin_one, LinearMap.id_apply, hy']
  let f : Fin k → EuclideanSpace ℝ (Fin k) := fun j ↦ Q₁ᵀ.toEuclideanLin (u j)
  have hf_inner : ∀ a b : Fin k, ⟪f a, f b⟫_ℝ = ⟪u a, u b⟫_ℝ := fun a b ↦ by
    have hadj : ⟪Q₁ᵀ.toEuclideanLin (u a), Q₁ᵀ.toEuclideanLin (u b)⟫_ℝ =
        ⟪u a, Q₁.toEuclideanLin (Q₁ᵀ.toEuclideanLin (u b))⟫_ℝ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply]
      calc ∑ i : Fin k, (Q₁ᵀ *ᵥ (u b).ofLp) i * (Q₁ᵀ *ᵥ (u a).ofLp) i
          = (Q₁ᵀ *ᵥ (u b).ofLp) ⬝ᵥ (Q₁ᵀ *ᵥ (u a).ofLp) := rfl
        _ = (Q₁ *ᵥ (Q₁ᵀ *ᵥ (u b).ofLp)) ⬝ᵥ (u a).ofLp := by
              rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        _ = ∑ p : I, (Q₁ *ᵥ (Q₁ᵀ *ᵥ (u b).ofLp)) p * (u a).ofLp p := rfl
    rw [show f a = Q₁ᵀ.toEuclideanLin (u a) from rfl,
      show f b = Q₁ᵀ.toEuclideanLin (u b) from rfl, hadj, hu_proj b]
  have hf_orth : Orthonormal ℝ f := orthonormal_iff_ite.mpr fun a b ↦ by
    rw [hf_inner a b]; simpa using orthonormal_iff_ite.mp hu_orth a b
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let onb : OrthonormalBasis (Fin k) ℝ (EuclideanSpace ℝ (Fin k)) :=
    OrthonormalBasis.mk hf_orth
      (hf_orth.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge
  have hμ_anti : Antitone μ := fun a b hab ↦
    hK.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hab)
  have hf_eig : ∀ j : Fin k, (arnoldiH L₁ v₀ k).toEuclideanLin (onb j) = μ j • onb j := fun j ↦ by
    have hu_eig : K.toEuclideanLin (u j) = μ j • u j :=
      WithLp.ofLp_injective 2 (by simpa [u, μ, Matrix.IsHermitian.eigenvalues, e] using
        hK.mulVec_eigenvectorBasis (e ⟨j.1, j.2.trans_le hkN⟩))
    have honb_j : onb j = f j := by simp [onb]
    rw [honb_j, hHeq₁, Matrix.mul_assoc]
    change (Q₁ᵀ * (K * Q₁)).toEuclideanLin (Q₁ᵀ.toEuclideanLin (u j)) =
      μ j • Q₁ᵀ.toEuclideanLin (u j)
    rw [Matrix.toLpLin_mul_same 2 Q₁ᵀ (K * Q₁), LinearMap.comp_apply,
      Matrix.toLpLin_mul_same 2 K Q₁, LinearMap.comp_apply, hu_proj j, hu_eig, map_smul]
  have hH₁_eig : hH₁.eigenvalues₀ =
      fun j : Fin (Fintype.card (Fin k)) ↦ μ ⟨j.1, by simpa using j.2⟩ := by
    have heq := (isSymmetric_toEuclideanLin_iff.mpr hH₁).eigenvalues_eq_of_eigenbasis
      finrank_euclideanSpace_fin onb hμ_anti hf_eig
    ext j
    have hcast := (isSymmetric_toEuclideanLin_iff.mpr hH₁).eigenvalues_cast finrank_euclideanSpace
      finrank_euclideanSpace_fin (Fintype.card_fin k) j
    exact hcast.trans (congrFun heq ⟨j.1, by simpa using j.2⟩)
  have hlam_eq : topRitzValues hH₂ m hmk = fullDenseTopValues hK m hmN := by
    ext i
    have h1 := congrFun (hrest hH₁ hH₂).1.symm
      ⟨i.1, by rw [Fintype.card_fin]; exact i.2.trans_le hmk⟩
    change topRitzValues hH₂ m hmk i =
      hH₁.eigenvalues₀ ⟨i.1, by rw [Fintype.card_fin]; exact i.2.trans_le hmk⟩ at h1
    rw [h1, hH₁_eig]; rfl
  have hQ₂_orth : (topRitzBasisMatrix Q₂ hH₂ m hmk)ᵀ * topRitzBasisMatrix Q₂ hH₂ m hmk = 1 := by
    have hQm1 := topRitzBasisMatrix_transpose_mul_self hQ₁_orth hH₁ m hmk
    have hQeq : topRitzBasisMatrix Q₁ hH₁ m hmk = topRitzBasisMatrix Q₂ hH₂ m hmk := by
      ext p i; exact congrFun ((hrest hH₁ hH₂).2 _).1 p
    rw [← hQeq]; exact hQm1
  obtain ⟨hH₂', hres⟩ := lanczos_breakdown_normalizedResidual_eq_zero_fullDense hKpd hmv hv₀ hm hmN
    hmk hnd hbd
  have hres' : maxNormalizedResidualNorm K (fullDenseTopValues hK m hmN ⟨0, hm⟩)
      (topRitzValues hH₂ m hmk) (topRitzVectors Q₂ hH₂ m hmk) = 0 := by
    simpa [L₂] using hres
  have hspec : Table1FullDenseSpectralAgreement K hK mv v₀ k m hm hmN hmk := by
    refine ⟨hH₂, fullDenseTopValues_pos hKpd m hmN, ?_, hQ₂_orth, hres'⟩
    rw [hlam_eq, maxRelEigenvalueErr_self]
  refine ⟨hspec, fun hgap ↦ ?_⟩
  refine ⟨hH₂, fullDenseTopValues_pos hKpd m hmN, ?_,
    fullDenseTopBasisMatrix_transpose_mul_self hK m hmN, hQ₂_orth, ?_, hres'⟩
  · rw [hlam_eq, maxRelEigenvalueErr_self]
  · let w : Fin m → EuclideanSpace ℝ I := topRitzVectors Q₂ hH₂ m hmk
    have hw_orth : Orthonormal ℝ w := orthonormal_iff_ite.mpr fun a b ↦ by
      have hdot : ⟪w a, w b⟫_ℝ = ((topRitzBasisMatrix Q₂ hH₂ m hmk)ᵀ *
          topRitzBasisMatrix Q₂ hH₂ m hmk) b a := by
        simp [PiLp.inner_apply, RCLike.inner_apply, Matrix.mul_apply, w]
      rw [hdot, hQ₂_orth, Matrix.one_apply]
      by_cases hab : a = b <;> simp [hab, eq_comm]
    have hw_eig : ∀ i : Fin m, K.toEuclideanLin (w i) = fullDenseTopValues hK m hmN i • w i := by
      intro i
      have h0 : normalizedResidualNorm K (fullDenseTopValues hK m hmN ⟨0, hm⟩)
          (topRitzValues hH₂ m hmk i) (w i) = 0 :=
        le_antisymm
          ((normalizedResidualNorm_le_maxNormalizedResidualNorm K _ _ _ i).trans_eq hres')
          (normalizedResidualNorm_nonneg K (fullDenseTopValues_pos hKpd m hmN ⟨0, hm⟩) _ _)
      have hev := (normalizedResidualNorm_eq_zero_iff K
        (fullDenseTopValues_pos hKpd m hmN ⟨0, hm⟩) (topRitzValues hH₂ m hmk i) (w i)).mp h0
      rw [hlam_eq] at hev
      exact WithLp.ofLp_injective 2 hev
    have hrange_w : LinearMap.range (topRitzBasisMatrix Q₂ hH₂ m hmk).toEuclideanLin =
        Submodule.span ℝ (Set.range w) := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨x, rfl⟩
        have hvec : (topRitzBasisMatrix Q₂ hH₂ m hmk).toEuclideanLin x =
            ∑ i : Fin m, x.ofLp i • w i := by
          ext p
          simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, w, mul_comm]
        rw [hvec]
        exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
        refine ⟨EuclideanSpace.single i (1 : ℝ), ?_⟩
        ext p
        simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, EuclideanSpace.single, w]
    have hrange_eq : LinearMap.range (fullDenseTopBasisMatrix hK m hmN).toEuclideanLin =
        LinearMap.range (topRitzBasisMatrix Q₂ hH₂ m hmk).toEuclideanLin :=
      (fullDense_eigenvectorBasis_of_apply_eq hK hmk hkN hw_orth hw_eig hgap).trans hrange_w.symm
    exact (Submodule.maxPrincipalAngle_eq_zero_iff _ _).mpr hrange_eq

/-- **Full-dimension (`k = N`) convergence of matrix-free Lanczos to Full Dense**:
when `k = Fintype.card I` and no prior breakdown occurs (`j + 1 < N → arnoldiSubdiag L₁ v₀ j ≠ 0`),
exact breakdown at `N - 1` and full-space coverage hold automatically, yielding
`Table1FullDenseSpectralAgreement` unconditionally and full `Table1FullDenseAgreement` under a
spectral gap at rank `m`. -/
theorem full_krylov_table1_vs_fullDense {I : Type*} [Fintype I] [DecidableEq I]
    {K : Matrix I I ℝ} (hKpd : K.PosDef) {mv : (I → ℝ) → (I → ℝ)} (hmv : ∀ v, mv v = K *ᵥ v)
    {v₀ : EuclideanSpace ℝ I} (hv₀ : v₀ ≠ 0) {m : ℕ} (hm : 0 < m)
    (hmN : m ≤ Fintype.card I)
    (hnd : ∀ j, j + 1 < Fintype.card I →
      arnoldiSubdiag (fun v ↦ WithLp.toLp 2 (K *ᵥ v.ofLp)) v₀ j ≠ 0) :
    Table1FullDenseSpectralAgreement K hKpd.isHermitian mv v₀ (Fintype.card I) m hm hmN hmN ∧
      ((∀ h : m < Fintype.card I,
          hKpd.isHermitian.eigenvalues₀ ⟨m, h⟩ <
            hKpd.isHermitian.eigenvalues₀ ⟨m - 1, Nat.lt_of_le_of_lt (Nat.sub_le m 1) h⟩) →
        Table1FullDenseAgreement K hKpd.isHermitian mv v₀ (Fintype.card I) m hm hmN hmN) := by
  classical
  let N := Fintype.card I
  let L₁ := fun v : EuclideanSpace ℝ I ↦ WithLp.toLp 2 (K *ᵥ v.ofLp)
  let Q₁ := arnoldiQ L₁ v₀ N
  have hQ₁_orth : Q₁ᵀ * Q₁ = 1 := arnoldiQ_transpose_mul_self L₁ hv₀ hnd
  have hN_pos : 0 < N := hm.trans_le hmN
  let iso : EuclideanSpace ℝ (Fin N) →ₗᵢ[ℝ] EuclideanSpace ℝ I :=
    { toLinearMap := Q₁.toEuclideanLin
      norm_map' := fun x ↦ by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply]
        have hdot : (∑ i : I, (Q₁ *ᵥ x.ofLp) i * (Q₁ *ᵥ x.ofLp) i) =
            x.ofLp ⬝ᵥ ((Q₁ᵀ * Q₁) *ᵥ x.ofLp) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]; rfl
        rw [hdot, hQ₁_orth, Matrix.one_mulVec]; rfl }
  have hsurj : Function.Surjective Q₁.toEuclideanLin :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [finrank_euclideanSpace_fin, finrank_euclideanSpace])).mp iso.injective
  have hrange_top : LinearMap.range Q₁.toEuclideanLin = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  have hcov : ∀ j : Fin N,
      hKpd.isHermitian.eigenvectorBasis ((Fintype.equivOfCardEq (Fintype.card_fin _)) j) ∈
        LinearMap.range Q₁.toEuclideanLin := fun j ↦ by
    rw [hrange_top]; exact Submodule.mem_top
  have hbd : arnoldiSubdiag L₁ v₀ (N - 1) = 0 := by
    by_contra hsub
    have hnd_succ : ∀ j, j + 1 < N + 1 → arnoldiSubdiag L₁ v₀ j ≠ 0 := fun j hj ↦ by
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | heq
      · exact hnd j hlt
      · have hj' : j = N - 1 := by omega
        subst hj'; exact hsub
    have hQnext_orth := arnoldiQ_transpose_mulVec_next L₁ hv₀ hnd
    have hnext_norm : ‖arnoldiBasis L₁ v₀ N‖ = 1 := by
      have hQ1 := arnoldiQ_transpose_mul_self L₁ hv₀ hnd_succ
      have hdiag := congrFun (congrFun hQ1 ⟨N, Nat.lt_succ_self N⟩) ⟨N, Nat.lt_succ_self N⟩
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
        arnoldiQ_apply] at hdiag
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [EuclideanSpace.real_norm_sq_eq, one_pow]
      convert hdiag using 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sq]
    obtain ⟨y, hy⟩ := hsurj (arnoldiBasis L₁ v₀ N)
    have hzero_vec : (Q₁ᵀ * Q₁) *ᵥ y.ofLp = 0 := by
      rw [← Matrix.mulVec_mulVec]
      have hy_of : Q₁ *ᵥ y.ofLp = (arnoldiBasis L₁ v₀ N).ofLp := congrArg WithLp.ofLp hy
      rw [hy_of]
      exact hQnext_orth
    rw [hQ₁_orth, Matrix.one_mulVec] at hzero_vec
    have hy0 : y = 0 := WithLp.ofLp_injective 2 hzero_vec
    rw [hy0, map_zero] at hy
    rw [← hy, norm_zero] at hnext_norm
    exact zero_ne_one hnext_norm
  exact invariant_krylov_table1_vs_fullDense hKpd hmv hv₀ hm hmN le_rfl hnd hbd hcov

/-- **Simple-spectrum unconditional convergence to Full Dense**: for any `K.PosDef` with simple
spectrum (`Function.Injective hKpd.isHermitian.eigenvalues₀`), there exists `v₀ ≠ 0` such that
`N`-step matrix-free Lanczos realizes full `Table1FullDenseAgreement` against Full Dense. -/
theorem full_krylov_table1_vs_fullDense_of_simple_spectrum {I : Type*} [Fintype I] [DecidableEq I]
    {K : Matrix I I ℝ} (hKpd : K.PosDef) {mv : (I → ℝ) → (I → ℝ)} (hmv : ∀ v, mv v = K *ᵥ v)
    (hsimple : Function.Injective hKpd.isHermitian.eigenvalues₀) {m : ℕ} (hm : 0 < m)
    (hmN : m ≤ Fintype.card I) :
    ∃ v₀ : EuclideanSpace ℝ I, v₀ ≠ 0 ∧
      Table1FullDenseAgreement K hKpd.isHermitian mv v₀ (Fintype.card I) m hm hmN hmN := by
  let hK := hKpd.isHermitian
  let e : Fin (Fintype.card I) ≃ I := Fintype.equivOfCardEq (Fintype.card_fin _)
  have hinj : Function.Injective (fun j : Fin (Fintype.card I) ↦ hK.eigenvalues (e j)) := by
    intro a b hab
    change hK.eigenvalues₀ (e.symm (e a)) = hK.eigenvalues₀ (e.symm (e b)) at hab
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hab
    exact hsimple hab
  obtain ⟨hv₀, hnd⟩ := arnoldiSubdiag_ne_zero_of_distinct_eigenvalues hK (hm.trans_le hmN) hinj
  have hgap : ∀ h : m < Fintype.card I,
      hK.eigenvalues₀ ⟨m, h⟩ <
        hK.eigenvalues₀ ⟨m - 1, Nat.lt_of_le_of_lt (Nat.sub_le m 1) h⟩ := fun h ↦ by
    have hle : hK.eigenvalues₀ ⟨m, h⟩ ≤
        hK.eigenvalues₀ ⟨m - 1, Nat.lt_of_le_of_lt (Nat.sub_le m 1) h⟩ :=
      hK.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (Nat.sub_le m 1))
    have hne : hK.eigenvalues₀ ⟨m, h⟩ ≠
        hK.eigenvalues₀ ⟨m - 1, Nat.lt_of_le_of_lt (Nat.sub_le m 1) h⟩ := fun heq ↦ by
      have := congrArg Fin.val (hsimple heq); dsimp at this; omega
    exact lt_of_le_of_ne hle hne
  exact ⟨_, hv₀, (full_krylov_table1_vs_fullDense hKpd hmv hv₀ hm hmN hnd).2 hgap⟩

/-- **Early (`k ≤ N`) convergence on top `k` distinct eigenvalues**: whenever the top `k`
eigenvalues of `K.PosDef` are pairwise distinct (`0 < m ≤ k ≤ |I|`), the uniform combination of
the top `k` eigenvectors `v₀ = ∑ r : Fin k, u_r` terminates at step `k - 1` and reproduces the
full-dense top-`m` eigenvalues and residuals (`Table1FullDenseSpectralAgreement`), plus zero
principal angle (`Table1FullDenseAgreement`) whenever `λ_m^full < λ_{m-1}^full`. -/
theorem distinct_top_eigenvalues_krylov_vs_fullDense {I : Type*} [Fintype I] [DecidableEq I]
    {K : Matrix I I ℝ} (hKpd : K.PosDef) {mv : (I → ℝ) → (I → ℝ)} (hmv : ∀ v, mv v = K *ᵥ v)
    {k m : ℕ} (hm : 0 < m) (hmk : m ≤ k) (hkN : k ≤ Fintype.card I)
    (hdist : Function.Injective
      (fun r : Fin k ↦ hKpd.isHermitian.eigenvalues₀ ⟨r.1, r.2.trans_le hkN⟩)) :
    let e : Fin (Fintype.card I) ≃ I := Fintype.equivOfCardEq (Fintype.card_fin _)
    let v₀ : EuclideanSpace ℝ I :=
      ∑ r : Fin k, hKpd.isHermitian.eigenvectorBasis (e ⟨r.1, r.2.trans_le hkN⟩)
    v₀ ≠ 0 ∧
      Table1FullDenseSpectralAgreement K hKpd.isHermitian mv v₀ k m hm (hmk.trans hkN) hmk ∧
      ((∀ h : m < Fintype.card I,
          hKpd.isHermitian.eigenvalues₀ ⟨m, h⟩ <
            hKpd.isHermitian.eigenvalues₀ ⟨m - 1, Nat.lt_of_le_of_lt (Nat.sub_le m 1) h⟩) →
        Table1FullDenseAgreement K hKpd.isHermitian mv v₀ k m hm (hmk.trans hkN) hmk) := by
  classical
  let hK := hKpd.isHermitian
  let e : Fin (Fintype.card I) ≃ I := Fintype.equivOfCardEq (Fintype.card_fin _)
  let idx : Fin k → I := fun r ↦ e ⟨r.1, r.2.trans_le hkN⟩
  have hk : 0 < k := hm.trans_le hmk
  have hinj : Function.Injective (fun r : Fin k ↦ hK.eigenvalues (idx r)) := fun a b hab ↦ by
    change hK.eigenvalues₀ (e.symm (idx a)) = hK.eigenvalues₀ (e.symm (idx b)) at hab
    simp only [idx, Equiv.symm_apply_apply] at hab
    exact hdist hab
  obtain ⟨hv₀, hnd⟩ := arnoldiSubdiag_ne_zero_of_distinct_eigenvalues hK hk hinj
  let v₀ : EuclideanSpace ℝ I := ∑ r : Fin k, hK.eigenvectorBasis (idx r)
  let L₁ := fun v : EuclideanSpace ℝ I ↦ WithLp.toLp 2 (K *ᵥ v.ofLp)
  let Wk : Submodule ℝ (EuclideanSpace ℝ I) :=
    Submodule.span ℝ (Set.range fun r : Fin k ↦ hK.eigenvectorBasis (idx r))
  have hWk_inv : ∀ x ∈ Wk, L₁ x ∈ Wk := fun x hx ↦ by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨r, rfl⟩ := hy
      have heig : L₁ (hK.eigenvectorBasis (idx r)) =
          hK.eigenvalues (idx r) • hK.eigenvectorBasis (idx r) :=
        WithLp.ofLp_injective 2 (hK.mulVec_eigenvectorBasis (idx r))
      rw [heig]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
    | zero => simp [L₁]
    | add x₁ y₁ _ _ ha hb =>
      have : L₁ (x₁ + y₁) = L₁ x₁ + L₁ y₁ := (K.toEuclideanLin).map_add x₁ y₁
      rw [this]; exact Submodule.add_mem _ ha hb
    | smul c x₁ _ ha =>
      have : L₁ (c • x₁) = c • L₁ x₁ := (K.toEuclideanLin).map_smul c x₁
      rw [this]; exact Submodule.smul_mem _ _ ha
  have hv₀_mem : v₀ ∈ Wk := Submodule.sum_mem _ fun r _ ↦ Submodule.subset_span ⟨r, rfl⟩
  have hbasis_mem : ∀ j : ℕ, arnoldiBasis L₁ v₀ j ∈ Wk := fun j ↦ by
    induction j using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero =>
        rw [arnoldiBasis_zero]
        exact Submodule.smul_mem _ _ hv₀_mem
      | succ m' =>
        rw [arnoldiBasis_succ, arnoldiResidualVec_def]
        refine Submodule.smul_mem _ _ (Submodule.sub_mem _ (hWk_inv _ (ih m' (Nat.lt_succ_self m')))
          (Submodule.sum_mem _ fun i hi ↦ ?_))
        exact Submodule.smul_mem _ _ (ih i ((Finset.mem_range.mp hi).trans_le le_rfl))
  let Q₁ := arnoldiQ L₁ v₀ k
  have hQ₁_orth : Q₁ᵀ * Q₁ = 1 := arnoldiQ_transpose_mul_self L₁ hv₀ hnd
  have hrange_le : LinearMap.range Q₁.toEuclideanLin ≤ Wk := by
    rintro _ ⟨x, rfl⟩
    have hvec : Q₁.toEuclideanLin x = ∑ j : Fin k, x.ofLp j • arnoldiBasis L₁ v₀ j := by
      ext p; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Q₁, mul_comm]
    rw [hvec]; exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hbasis_mem j)
  have hWk_orth : Orthonormal ℝ (fun r : Fin k ↦ hK.eigenvectorBasis (idx r)) :=
    hK.eigenvectorBasis.orthonormal.comp _ fun a b hab ↦
      Fin.ext (by simpa [idx] using congrArg Fin.val (e.injective hab))
  have hdim_Wk : Module.finrank ℝ Wk = k := by
    rw [finrank_span_eq_card hWk_orth.linearIndependent, Fintype.card_fin]
  have hdim_Q₁ : Module.finrank ℝ (LinearMap.range Q₁.toEuclideanLin) = k :=
    finrank_range_toEuclideanLin_of_transpose_mul_self hQ₁_orth
  have hrange_eq : LinearMap.range Q₁.toEuclideanLin = Wk :=
    Submodule.eq_of_le_of_finrank_eq hrange_le (hdim_Q₁.trans hdim_Wk.symm)
  have hcov : ∀ r : Fin k, hK.eigenvectorBasis (idx r) ∈ LinearMap.range Q₁.toEuclideanLin :=
    fun r ↦ hrange_eq ▸ Submodule.subset_span ⟨r, rfl⟩
  have hbd : arnoldiSubdiag L₁ v₀ (k - 1) = 0 := by
    have hres_mem : arnoldiResidualVec L₁ v₀ (k - 1) ∈ Wk := by
      rw [arnoldiResidualVec_def]
      refine Submodule.sub_mem _ (hWk_inv _ (hbasis_mem (k - 1)))
        (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hbasis_mem i))
    rw [← hrange_eq] at hres_mem
    obtain ⟨y, hy⟩ := hres_mem
    have hy' : Q₁.toEuclideanLin y = arnoldiResidualVec L₁ v₀ (k - 1) := hy
    have horth_res :
        ∀ j : Fin k, ⟪arnoldiResidualVec L₁ v₀ (k - 1), arnoldiBasis L₁ v₀ j⟫_ℝ = 0 := by
      intro j
      by_cases hsub0 : arnoldiSubdiag L₁ v₀ (k - 1) = 0
      · have hvec0 : arnoldiResidualVec L₁ v₀ (k - 1) = 0 := norm_eq_zero.mp hsub0
        rw [hvec0, inner_zero_left]
      · have hQnext := congrFun (arnoldiQ_transpose_mulVec_next L₁ hv₀ hnd) j
        simp only [Matrix.mulVec_transpose, Matrix.vecMul, dotProduct, arnoldiQ_apply,
          Pi.zero_apply] at hQnext
        have hinner_next : ⟪arnoldiBasis L₁ v₀ k, arnoldiBasis L₁ v₀ j⟫_ℝ = 0 := by
          simpa [PiLp.inner_apply, RCLike.inner_apply, mul_comm] using hQnext
        have hk_eq : (k - 1) + 1 = k := Nat.sub_add_cancel hk
        have hinner_succ : ⟪arnoldiBasis L₁ v₀ ((k - 1) + 1), arnoldiBasis L₁ v₀ j⟫_ℝ = 0 := by
          simpa [hk_eq] using hinner_next
        rw [arnoldiBasis_succ, inner_smul_left, RCLike.conj_to_real, mul_eq_zero] at hinner_succ
        exact hinner_succ.resolve_left (inv_ne_zero (by simpa [arnoldiSubdiag_def] using hsub0))
    have hnorm0 : ⟪arnoldiResidualVec L₁ v₀ (k - 1), arnoldiResidualVec L₁ v₀ (k - 1)⟫_ℝ = 0 := by
      have hvec : Q₁.toEuclideanLin y = ∑ j : Fin k, y.ofLp j • arnoldiBasis L₁ v₀ j := by
        ext p; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Q₁, mul_comm]
      calc ⟪arnoldiResidualVec L₁ v₀ (k - 1), arnoldiResidualVec L₁ v₀ (k - 1)⟫_ℝ
          = ⟪arnoldiResidualVec L₁ v₀ (k - 1), ∑ j : Fin k, y.ofLp j • arnoldiBasis L₁ v₀ j⟫_ℝ := by
              rw [← hy', hvec]
        _ = ∑ j : Fin k, y.ofLp j * ⟪arnoldiResidualVec L₁ v₀ (k - 1), arnoldiBasis L₁ v₀ j⟫_ℝ := by
              rw [inner_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by rw [inner_smul_right]
        _ = 0 := Finset.sum_eq_zero fun j _ ↦ by rw [horth_res j, mul_zero]
    rw [arnoldiSubdiag_def]
    exact norm_eq_zero.mpr (inner_self_eq_zero.mp hnorm0)
  exact ⟨hv₀, invariant_krylov_table1_vs_fullDense hKpd hmv hv₀ hm hmk hkN hnd hbd hcov⟩

/-- **Invariant-subspace block/subspace Rayleigh--Ritz convergence to Full Dense** (`m ≤ r ≤ N`):
for any `K.PosDef` (including matrices with repeated eigenvalues), any `mv` with
`∀ v, mv v = K *ᵥ v`, and any orthonormal `r`-column basis `Q : Matrix I (Fin r) ℝ` (`Qᵀ * Q = 1`)
whose range contains the top `r` full-dense eigenvectors of `K`, matrix-free Rayleigh--Ritz
achieves:
1. `Table1SubspaceFullDenseSpectralAgreement` (`maxRelEigenvalueErr = 0`,
   `maxNormalizedResidualNorm = 0` normalized by `λ₁^full`) unconditionally;
2. `Table1SubspaceFullDenseAgreement` (`maxPrincipalAngle = 0`) under a spectral gap
   `λ_{m+1}^full < λ_m^full`. -/
theorem invariant_subspace_table1_vs_fullDense {I : Type*} [Fintype I] [DecidableEq I]
    {K : Matrix I I ℝ} (hKpd : K.PosDef) {mv : (I → ℝ) → (I → ℝ)} (hmv : ∀ v, mv v = K *ᵥ v)
    {r m : ℕ} (hm : 0 < m) (hmr : m ≤ r) (hrN : r ≤ Fintype.card I)
    {Q : Matrix I (Fin r) ℝ} (hQ : Qᵀ * Q = 1)
    (hcov : ∀ j : Fin r,
      hKpd.isHermitian.eigenvectorBasis
          ((Fintype.equivOfCardEq (Fintype.card_fin _)) ⟨j.1, j.2.trans_le hrN⟩) ∈
        LinearMap.range Q.toEuclideanLin) :
    Table1SubspaceFullDenseSpectralAgreement K hKpd.isHermitian mv Q m hm (hmr.trans hrN) hmr ∧
      ((∀ h : m < Fintype.card I,
          hKpd.isHermitian.eigenvalues₀ ⟨m, h⟩ <
            hKpd.isHermitian.eigenvalues₀ ⟨m - 1, Nat.lt_of_le_of_lt (Nat.sub_le m 1) h⟩) →
        Table1SubspaceFullDenseAgreement K hKpd.isHermitian mv Q m hm (hmr.trans hrN) hmr) := by
  classical
  have hr : 0 < r := hm.trans_le hmr
  let hK := hKpd.isHermitian
  let hmN : m ≤ Fintype.card I := hmr.trans hrN
  let B : Matrix (Fin r) (Fin r) ℝ := Qᵀ * matvecCols mv Q
  have hBeq : B = Qᵀ * K * Q := by
    simp only [B, matvecCols_eq_mul hmv, Matrix.mul_assoc]
  have hBsymm : B.IsSymm := by
    rw [IsSymm, hBeq, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hK.isSymm.eq, Matrix.mul_assoc]
  have hB : B.IsHermitian := isHermitian_iff_isSymm.mpr hBsymm
  let e : Fin (Fintype.card I) ≃ I := Fintype.equivOfCardEq (Fintype.card_fin _)
  let u : Fin r → EuclideanSpace ℝ I := fun j ↦ hK.eigenvectorBasis (e ⟨j.1, j.2.trans_le hrN⟩)
  let μ : Fin r → ℝ := fun j ↦ hK.eigenvalues₀ ⟨j.1, j.2.trans_le hrN⟩
  have hu_orth : Orthonormal ℝ u :=
    hK.eigenvectorBasis.orthonormal.comp _ fun a b hab ↦
      Fin.ext (by simpa using congrArg Fin.val (e.injective hab))
  have hu_proj : ∀ j : Fin r, Q.toEuclideanLin (Qᵀ.toEuclideanLin (u j)) = u j := fun j ↦ by
    obtain ⟨y, hy⟩ := hcov j
    have hy' : Q.toEuclideanLin y = u j := hy
    calc Q.toEuclideanLin (Qᵀ.toEuclideanLin (u j))
        = Q.toEuclideanLin (Qᵀ.toEuclideanLin (Q.toEuclideanLin y)) := by rw [hy']
      _ = Q.toEuclideanLin ((Qᵀ * Q).toEuclideanLin y) := by
            rw [← LinearMap.comp_apply (f := Qᵀ.toEuclideanLin) (g := Q.toEuclideanLin),
              ← Matrix.toLpLin_mul_same 2 Qᵀ Q]
      _ = u j := by rw [hQ, Matrix.toLpLin_one, LinearMap.id_apply, hy']
  let f : Fin r → EuclideanSpace ℝ (Fin r) := fun j ↦ Qᵀ.toEuclideanLin (u j)
  have hf_inner : ∀ a b : Fin r, ⟪f a, f b⟫_ℝ = ⟪u a, u b⟫_ℝ := fun a b ↦ by
    have hadj : ⟪Qᵀ.toEuclideanLin (u a), Qᵀ.toEuclideanLin (u b)⟫_ℝ =
        ⟪u a, Q.toEuclideanLin (Qᵀ.toEuclideanLin (u b))⟫_ℝ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply]
      calc ∑ i : Fin r, (Qᵀ *ᵥ (u b).ofLp) i * (Qᵀ *ᵥ (u a).ofLp) i
          = (Qᵀ *ᵥ (u b).ofLp) ⬝ᵥ (Qᵀ *ᵥ (u a).ofLp) := rfl
        _ = (Q *ᵥ (Qᵀ *ᵥ (u b).ofLp)) ⬝ᵥ (u a).ofLp := by
              rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        _ = ∑ p : I, (Q *ᵥ (Qᵀ *ᵥ (u b).ofLp)) p * (u a).ofLp p := rfl
    rw [show f a = Qᵀ.toEuclideanLin (u a) from rfl,
      show f b = Qᵀ.toEuclideanLin (u b) from rfl, hadj, hu_proj b]
  have hf_orth : Orthonormal ℝ f := orthonormal_iff_ite.mpr fun a b ↦ by
    rw [hf_inner a b]; simpa using orthonormal_iff_ite.mp hu_orth a b
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  let onb : OrthonormalBasis (Fin r) ℝ (EuclideanSpace ℝ (Fin r)) :=
    OrthonormalBasis.mk hf_orth
      (hf_orth.linearIndependent.span_eq_top_of_card_eq_finrank (by simp)).ge
  have hμ_anti : Antitone μ := fun a b hab ↦
    hK.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hab)
  have hu_eig : ∀ j : Fin r, K.toEuclideanLin (u j) = μ j • u j := fun j ↦
    WithLp.ofLp_injective 2 (by simpa [u, μ, Matrix.IsHermitian.eigenvalues, e] using
      hK.mulVec_eigenvectorBasis (e ⟨j.1, j.2.trans_le hrN⟩))
  have hf_eig : ∀ j : Fin r, B.toEuclideanLin (onb j) = μ j • onb j := fun j ↦ by
    have honb_j : onb j = f j := by simp [onb]
    rw [honb_j, hBeq, Matrix.mul_assoc]
    change (Qᵀ * (K * Q)).toEuclideanLin (Qᵀ.toEuclideanLin (u j)) =
      μ j • Qᵀ.toEuclideanLin (u j)
    rw [Matrix.toLpLin_mul_same 2 Qᵀ (K * Q), LinearMap.comp_apply,
      Matrix.toLpLin_mul_same 2 K Q, LinearMap.comp_apply, hu_proj j, hu_eig j, map_smul]
  have hB_eig : hB.eigenvalues₀ =
      fun j : Fin (Fintype.card (Fin r)) ↦ μ ⟨j.1, by simpa using j.2⟩ := by
    have heq := (isSymmetric_toEuclideanLin_iff.mpr hB).eigenvalues_eq_of_eigenbasis
      finrank_euclideanSpace_fin onb hμ_anti hf_eig
    ext j
    have hcast := (isSymmetric_toEuclideanLin_iff.mpr hB).eigenvalues_cast finrank_euclideanSpace
      finrank_euclideanSpace_fin (Fintype.card_fin r) j
    exact hcast.trans (congrFun heq ⟨j.1, by simpa using j.2⟩)
  have hlam_eq : topRitzValues hB m hmr = fullDenseTopValues hK m hmN := by
    ext i
    change hB.eigenvalues₀ ⟨i.1, by rw [Fintype.card_fin]; exact i.2.trans_le hmr⟩ =
      hK.eigenvalues₀ ⟨i.1, i.2.trans_le hmN⟩
    rw [hB_eig]
  have hQ_bttb_orth : (topRitzBasisMatrix Q hB m hmr)ᵀ * topRitzBasisMatrix Q hB m hmr = 1 :=
    topRitzBasisMatrix_transpose_mul_self hQ hB m hmr
  have hrange_eq_span : LinearMap.range Q.toEuclideanLin = Submodule.span ℝ (Set.range u) := by
    have hle : Submodule.span ℝ (Set.range u) ≤ LinearMap.range Q.toEuclideanLin := by
      rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩; exact hcov j
    have hdim_u : Module.finrank ℝ (Submodule.span ℝ (Set.range u)) = r := by
      rw [finrank_span_eq_card hu_orth.linearIndependent, Fintype.card_fin]
    have hdim_Q : Module.finrank ℝ (LinearMap.range Q.toEuclideanLin) = r :=
      finrank_range_toEuclideanLin_of_transpose_mul_self hQ
    exact (Submodule.eq_of_le_of_finrank_eq hle (hdim_u.trans hdim_Q.symm)).symm
  have hQ_inv : ∀ y : EuclideanSpace ℝ (Fin r),
      K.toEuclideanLin (Q.toEuclideanLin y) ∈ LinearMap.range Q.toEuclideanLin := fun y ↦ by
    have hy : Q.toEuclideanLin y ∈ Submodule.span ℝ (Set.range u) := by
      rw [← hrange_eq_span]; exact ⟨y, rfl⟩
    rw [hrange_eq_span]
    have hinv_span : ∀ z ∈ Submodule.span ℝ (Set.range u),
        K.toEuclideanLin z ∈ Submodule.span ℝ (Set.range u) := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem _ hmem =>
        obtain ⟨j, rfl⟩ := hmem
        rw [hu_eig j]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      | zero => simp
      | add _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
      | smul c _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha
    exact hinv_span _ hy
  have hQ_proj_K : ∀ y : EuclideanSpace ℝ (Fin r),
      Q.toEuclideanLin (Qᵀ.toEuclideanLin (K.toEuclideanLin (Q.toEuclideanLin y))) =
        K.toEuclideanLin (Q.toEuclideanLin y) := fun y ↦ by
    obtain ⟨z, hz⟩ := hQ_inv y
    have hz' : Q.toEuclideanLin z = K.toEuclideanLin (Q.toEuclideanLin y) := hz
    calc Q.toEuclideanLin (Qᵀ.toEuclideanLin (K.toEuclideanLin (Q.toEuclideanLin y)))
        = Q.toEuclideanLin (Qᵀ.toEuclideanLin (Q.toEuclideanLin z)) := by rw [hz']
      _ = Q.toEuclideanLin ((Qᵀ * Q).toEuclideanLin z) := by
            rw [← LinearMap.comp_apply (f := Qᵀ.toEuclideanLin) (g := Q.toEuclideanLin),
              ← Matrix.toLpLin_mul_same 2 Qᵀ Q]
      _ = K.toEuclideanLin (Q.toEuclideanLin y) := by
            rw [hQ, Matrix.toLpLin_one, LinearMap.id_apply, hz']
  let w : Fin m → EuclideanSpace ℝ I := topRitzVectors Q hB m hmr
  have hv_eig : ∀ i : Fin m, K *ᵥ (w i).ofLp = topRitzValues hB m hmr i • (w i).ofLp := fun i ↦ by
    let idx : Fin (Fintype.card (Fin r)) :=
      ⟨i.1, by rw [Fintype.card_fin]; exact i.2.trans_le hmr⟩
    let j : Fin r := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin r)))) idx
    let y : EuclideanSpace ℝ (Fin r) := hB.eigenvectorBasis j
    have hwy : w i = Q.toEuclideanLin y := by
      ext p; rfl
    have hlam_i : topRitzValues hB m hmr i = hB.eigenvalues j := by
      change hB.eigenvalues₀ idx =
        hB.eigenvalues₀ ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin r)))).symm j)
      rw [Equiv.symm_apply_apply]
    have hy_eig : B.toEuclideanLin y = hB.eigenvalues j • y :=
      WithLp.ofLp_injective 2 (hB.mulVec_eigenvectorBasis j)
    have hKQ_lin : K.toEuclideanLin (Q.toEuclideanLin y) =
        hB.eigenvalues j • Q.toEuclideanLin y := by
      calc K.toEuclideanLin (Q.toEuclideanLin y)
          = Q.toEuclideanLin (Qᵀ.toEuclideanLin (K.toEuclideanLin (Q.toEuclideanLin y))) :=
              (hQ_proj_K y).symm
        _ = Q.toEuclideanLin ((Qᵀ * (K * Q)).toEuclideanLin y) := by
              rw [Matrix.toLpLin_mul_same 2 Qᵀ (K * Q), LinearMap.comp_apply,
                Matrix.toLpLin_mul_same 2 K Q, LinearMap.comp_apply]
        _ = Q.toEuclideanLin (B.toEuclideanLin y) := by rw [← Matrix.mul_assoc, ← hBeq]
        _ = Q.toEuclideanLin (hB.eigenvalues j • y) := by rw [hy_eig]
        _ = hB.eigenvalues j • Q.toEuclideanLin y := map_smul _ _ _
    rw [hwy, hlam_i]
    exact congrArg WithLp.ofLp hKQ_lin
  have hres : maxNormalizedResidualNorm K (fullDenseTopValues hK m hmN ⟨0, hm⟩)
      (topRitzValues hB m hmr) w = 0 :=
    maxNormalizedResidualNorm_eigenvectors (fullDenseTopValues_pos hKpd m hmN ⟨0, hm⟩) hv_eig
  have hspec : Table1SubspaceFullDenseSpectralAgreement K hK mv Q m hm hmN hmr := by
    refine ⟨hB, fullDenseTopValues_pos hKpd m hmN, ?_, hQ_bttb_orth, hres⟩
    rw [hlam_eq, maxRelEigenvalueErr_self]
  refine ⟨hspec, fun hgap ↦ ?_⟩
  refine ⟨hB, fullDenseTopValues_pos hKpd m hmN, ?_,
    fullDenseTopBasisMatrix_transpose_mul_self hK m hmN, hQ_bttb_orth, ?_, hres⟩
  · rw [hlam_eq, maxRelEigenvalueErr_self]
  · have hw_orth : Orthonormal ℝ w := orthonormal_iff_ite.mpr fun a b ↦ by
      have hdot : ⟪w a, w b⟫_ℝ = ((topRitzBasisMatrix Q hB m hmr)ᵀ *
          topRitzBasisMatrix Q hB m hmr) b a := by
        simp [PiLp.inner_apply, RCLike.inner_apply, Matrix.mul_apply, w]
      rw [hdot, hQ_bttb_orth, Matrix.one_apply]
      by_cases hab : a = b <;> simp [hab, eq_comm]
    have hw_eig_lin : ∀ i : Fin m, K.toEuclideanLin (w i) = fullDenseTopValues hK m hmN i • w i :=
      fun i ↦ WithLp.ofLp_injective 2
        ((hv_eig i).trans (congrArg (· • (w i).ofLp) (congrFun hlam_eq i)))
    have hrange_w : LinearMap.range (topRitzBasisMatrix Q hB m hmr).toEuclideanLin =
        Submodule.span ℝ (Set.range w) := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨x, rfl⟩
        have hvec : (topRitzBasisMatrix Q hB m hmr).toEuclideanLin x =
            ∑ i : Fin m, x.ofLp i • w i := by
          ext p
          simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, w, mul_comm]
        rw [hvec]
        exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
        refine ⟨EuclideanSpace.single i (1 : ℝ), ?_⟩
        ext p
        simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, EuclideanSpace.single, w]
    have hrange_eq : LinearMap.range (fullDenseTopBasisMatrix hK m hmN).toEuclideanLin =
        LinearMap.range (topRitzBasisMatrix Q hB m hmr).toEuclideanLin :=
      (fullDense_eigenvectorBasis_of_apply_eq hK hmr hrN hw_orth hw_eig_lin hgap).trans
        hrange_w.symm
    exact (Submodule.maxPrincipalAngle_eq_zero_iff _ _).mpr hrange_eq

/-- **Unconditional non-vacuous Table 1 Full-Dense contract** for any `K.PosDef` and pointwise
matvec `mv` (`∀ v, mv v = K *ᵥ v`): holds universally across all top-`r` invariant orthonormal
bases and is constructively witnessed at `r = m` (even when symmetries force repeated eigenvalues).
-/
theorem table1SubspaceFullDenseContract_of_posDef {I : Type*} [Fintype I] [DecidableEq I]
    {K : Matrix I I ℝ} (hKpd : K.PosDef) {mv : (I → ℝ) → (I → ℝ)} (hmv : ∀ v, mv v = K *ᵥ v)
    {m : ℕ} (hm : 0 < m) (hmN : m ≤ Fintype.card I) :
    Table1SubspaceFullDenseContract K hKpd.isHermitian mv m hm hmN := by
  refine ⟨fun hmr hrN Q hQ hcov ↦
    invariant_subspace_table1_vs_fullDense hKpd hmv hm hmr hrN hQ hcov, ?_⟩
  let Q₀ := fullDenseTopBasisMatrix hKpd.isHermitian m hmN
  have hQ₀ : Q₀ᵀ * Q₀ = 1 := fullDenseTopBasisMatrix_transpose_mul_self hKpd.isHermitian m hmN
  have hcov₀ : ∀ j : Fin m,
      hKpd.isHermitian.eigenvectorBasis
          ((Fintype.equivOfCardEq (Fintype.card_fin _)) ⟨j.1, j.2.trans_le hmN⟩) ∈
        LinearMap.range Q₀.toEuclideanLin := fun j ↦ by
    refine ⟨EuclideanSpace.single j (1 : ℝ), ?_⟩
    ext p
    simp [Matrix.toLpLin_apply, EuclideanSpace.single, Q₀, fullDenseTopBasisMatrix_apply]
  exact ⟨Q₀, hQ₀, invariant_subspace_table1_vs_fullDense hKpd hmv hm le_rfl hmN hQ₀ hcov₀⟩

end FullDenseComparison

namespace TensorGrid

/-- **Table 1 Full-Dense spectral and subspace validation summary**: on every configuration of
Table 1 (`grid256OneD`, `grid4096OneD`, `grid32x32`, `grid8x8x8`, `grid20x20`, `lShapeMask`, and
`circularCutoutMask`), BTTB / masked-FFT matrix-free evaluation satisfies the non-vacuous
`Table1SubspaceFullDenseContract` against the full-dense eigendecomposition `hK : K.IsHermitian`:
zero relative eigenvalue error, zero normalized residual norm, zero largest principal angle under
a spectral gap at rank `m`, and an unconditional orthonormal witness for every row (including
$C_4$-degenerate domains). -/
theorem paper_table1_fullDense_validation :
    Table1SubspaceFullDenseContract
      (grid256OneD.stationaryCovMatrix (squaredExpKernel 0.05))
      paper_table1_grids_posDef.1.isHermitian
      (grid256OneD.bttbRealMatvec grid256OneD.minPaddedShape (squaredExpKernel 0.05))
      15 (by decide) (by rw [card_gridIdx, grid256_1D_cellCount]; decide) ∧
    Table1SubspaceFullDenseContract
      (grid4096OneD.stationaryCovMatrix (squaredExpKernel 0.05))
      paper_table1_grids_posDef.2.1.isHermitian
      (grid4096OneD.bttbRealMatvec grid4096OneD.minPaddedShape (squaredExpKernel 0.05))
      15 (by decide) (by rw [card_gridIdx, grid4096_1D_cellCount]; decide) ∧
    Table1SubspaceFullDenseContract
      (grid32x32.stationaryCovMatrix (squaredExpKernel 0.2))
      paper_table1_grids_posDef.2.2.1.isHermitian
      (grid32x32.bttbRealMatvec grid32x32.minPaddedShape (squaredExpKernel 0.2))
      15 (by decide) (by rw [card_gridIdx, grid32x32_cellCount]; decide) ∧
    Table1SubspaceFullDenseContract
      (grid8x8x8.stationaryCovMatrix (squaredExpKernel 0.2))
      paper_table1_grids_posDef.2.2.2.1.isHermitian
      (grid8x8x8.bttbRealMatvec grid8x8x8.minPaddedShape (squaredExpKernel 0.2))
      10 (by decide) (by rw [card_gridIdx, grid8x8x8_cellCount]; decide) ∧
    Table1SubspaceFullDenseContract
      (grid20x20.stationaryCovMatrix paperNonsepKernel)
      paper_table1_grids_posDef.2.2.2.2.1.isHermitian
      (grid20x20.bttbRealMatvec grid20x20.minPaddedShape paperNonsepKernel)
      12 (by decide) (by rw [card_gridIdx, grid20x20_cellCount]; decide) ∧
    Table1SubspaceFullDenseContract
      (grid48x48.maskedCovMatrix lShapeMask (squaredExpKernel 0.15))
      paper_table1_grids_posDef.2.2.2.2.2.1.isHermitian
      (grid48x48.maskedFFTMatvec lShapeMask grid48x48.minPaddedShape (squaredExpKernel 0.15))
      6 (by decide) (by rw [Fintype.card_coe, card_lShapeMask]; decide) ∧
    Table1SubspaceFullDenseContract
      (grid48x48.maskedCovMatrix circularCutoutMask (squaredExpKernel 0.15))
      paper_table1_grids_posDef.2.2.2.2.2.2.1.isHermitian
      (grid48x48.maskedFFTMatvec circularCutoutMask grid48x48.minPaddedShape
        (squaredExpKernel 0.15))
      6 (by decide) (by rw [Fintype.card_coe, card_circularCutoutMask]; decide) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact table1SubspaceFullDenseContract_of_posDef paper_table1_grids_posDef.1
      (fun v ↦ (grid256OneD.stationaryCovMatrix_mulVec_eq_bttbRealMatvec_of_even
        grid256OneD.two_mul_shape_sub_one_le_minPaddedShape (squaredExpKernel_neg 0.05) v).symm)
      (by decide) (by rw [card_gridIdx, grid256_1D_cellCount]; decide)
  · exact table1SubspaceFullDenseContract_of_posDef paper_table1_grids_posDef.2.1
      (fun v ↦ (grid4096OneD.stationaryCovMatrix_mulVec_eq_bttbRealMatvec_of_even
        grid4096OneD.two_mul_shape_sub_one_le_minPaddedShape (squaredExpKernel_neg 0.05) v).symm)
      (by decide) (by rw [card_gridIdx, grid4096_1D_cellCount]; decide)
  · exact table1SubspaceFullDenseContract_of_posDef paper_table1_grids_posDef.2.2.1
      (fun v ↦ (grid32x32.stationaryCovMatrix_mulVec_eq_bttbRealMatvec_of_even
        grid32x32.two_mul_shape_sub_one_le_minPaddedShape (squaredExpKernel_neg 0.2) v).symm)
      (by decide) (by rw [card_gridIdx, grid32x32_cellCount]; decide)
  · exact table1SubspaceFullDenseContract_of_posDef paper_table1_grids_posDef.2.2.2.1
      (fun v ↦ (grid8x8x8.stationaryCovMatrix_mulVec_eq_bttbRealMatvec_of_even
        grid8x8x8.two_mul_shape_sub_one_le_minPaddedShape (squaredExpKernel_neg 0.2) v).symm)
      (by decide) (by rw [card_gridIdx, grid8x8x8_cellCount]; decide)
  · exact table1SubspaceFullDenseContract_of_posDef paper_table1_grids_posDef.2.2.2.2.1
      (fun v ↦ (grid20x20.stationaryCovMatrix_mulVec_eq_bttbRealMatvec_of_even
        grid20x20.two_mul_shape_sub_one_le_minPaddedShape
        (mahalanobisGaussianKernel_neg paperNonsepMatrix) v).symm)
      (by decide) (by rw [card_gridIdx, grid20x20_cellCount]; decide)
  · exact table1SubspaceFullDenseContract_of_posDef paper_table1_grids_posDef.2.2.2.2.2.1
      (fun v ↦ grid48x48.maskedFFTMatvec_eq_maskedCovMatrix_mulVec lShapeMask
        grid48x48.two_mul_shape_sub_one_le_minPaddedShape (squaredExpKernel 0.15) v)
      (by decide) (by rw [Fintype.card_coe, card_lShapeMask]; decide)
  · exact table1SubspaceFullDenseContract_of_posDef paper_table1_grids_posDef.2.2.2.2.2.2.1
      (fun v ↦ grid48x48.maskedFFTMatvec_eq_maskedCovMatrix_mulVec circularCutoutMask
        grid48x48.two_mul_shape_sub_one_le_minPaddedShape (squaredExpKernel 0.15) v)
      (by decide) (by rw [Fintype.card_coe, card_circularCutoutMask]; decide)

/-- **Unconditional Full-Dense validation witness (`unitGrid3`, `k = 3, m = 2`)**: the positive
definite `3`-cell Toeplitz covariance `K = unitGrid3.stationaryCovMatrix negSpecRealKernel` has
simple spectrum `λ₀ > λ₁ = 4/5 > λ₂ > 0`, so `3`-step BTTB Lanczos from
`v₀ = EuclideanSpace.single i₀ 1` satisfies full `Table1FullDenseAgreement` (`maxRelEigenvalueErr`
and `maxPrincipalAngle` and `maxNormalizedResidualNorm` normalized by `λ₁^full` all equal `0`)
against `hK : K.IsHermitian` with zero un-discharged hypotheses. -/
theorem unitGrid3_negSpec_fullDense_validation_witness :
    let i₀ : GridIdx unitGrid3 := fun k ↦ ⟨0, unitGrid3.shape_pos k⟩
    let v₀ : EuclideanSpace ℝ (GridIdx unitGrid3) := EuclideanSpace.single i₀ 1
    let K := unitGrid3.stationaryCovMatrix negSpecRealKernel
    ∃ (hK : K.IsHermitian),
      Function.Injective hK.eigenvalues₀ ∧
      Table1FullDenseAgreement K hK (unitGrid3.bttbRealMatvec (fun _ ↦ 6) negSpecRealKernel)
        v₀ 3 2 (by decide) (by rw [card_gridIdx, unitGrid3_cellCount]; decide) (by decide) := by
  intro i₀ v₀ K
  have hpd := posDef_stationaryCovMatrix_unitGrid3_negSpec
  let hK := hpd.isHermitian
  let i₁ : GridIdx unitGrid3 :=
    fun k ↦ ⟨1, by obtain rfl : k = 0 := Fin.eq_zero k; rw [unitGrid3_shape_zero]; decide⟩
  let i₂ : GridIdx unitGrid3 :=
    fun k ↦ ⟨2, by obtain rfl : k = 0 := Fin.eq_zero k; rw [unitGrid3_shape_zero]; decide⟩
  have h10 : i₁ ≠ i₀ := fun h ↦ by
    have := congrArg (fun f : GridIdx unitGrid3 ↦ (f 0).val) h; simp [i₀, i₁] at this
  have h20 : i₂ ≠ i₀ := fun h ↦ by
    have := congrArg (fun f : GridIdx unitGrid3 ↦ (f 0).val) h; simp [i₀, i₂] at this
  have h12 : i₁ ≠ i₂ := fun h ↦ by
    have := congrArg (fun f : GridIdx unitGrid3 ↦ (f 0).val) h; simp [i₁, i₂] at this
  have hsum : ∀ f : GridIdx unitGrid3 → ℝ,
      ∑ j : GridIdx unitGrid3, f j = f i₀ + f i₁ + f i₂ := fun f ↦ by
    let e : Fin 3 ≃ GridIdx unitGrid3 := (finOneGridIdxEquiv unitGrid3).symm
    rw [← e.sum_comp, Fin.sum_univ_three]; rfl
  have hK_entry : K i₀ i₀ = 1 ∧ K i₁ i₀ = 3 / 4 ∧ K i₂ i₀ = 1 / 5 ∧
      K i₁ i₁ = 1 ∧ K i₁ i₂ = 3 / 4 ∧ K i₂ i₁ = 3 / 4 ∧ K i₂ i₂ = 1 ∧ K i₀ i₁ = 3 / 4 ∧
      K i₀ i₂ = 1 / 5 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [K, stationaryCovMatrix_apply, negSpecRealKernel_apply, i₀, i₁, i₂] <;> norm_num
  have hsimple : Function.Injective hK.eigenvalues₀ := by
    let u₁ : EuclideanSpace ℝ (GridIdx unitGrid3) :=
      WithLp.toLp 2 fun j ↦ if j = i₀ then 1 else if j = i₂ then -1 else 0
    have hu₁_vals : u₁.ofLp i₀ = 1 ∧ u₁.ofLp i₁ = 0 ∧ u₁.ofLp i₂ = -1 :=
      ⟨by simp [u₁], by simp [u₁, h10, h12], by simp [u₁, h20]⟩
    have hu₁_eig : K *ᵥ u₁.ofLp = (4 / 5 : ℝ) • u₁.ofLp := by
      have hmul : ∀ p : GridIdx unitGrid3,
          (K *ᵥ u₁.ofLp) p = K p i₀ * 1 + K p i₁ * 0 + K p i₂ * (-1) := fun p ↦ by
        simp only [Matrix.mulVec, dotProduct]
        rw [hsum, hu₁_vals.1, hu₁_vals.2.1, hu₁_vals.2.2]
      ext p
      have hp : p = i₀ ∨ p = i₁ ∨ p = i₂ := by
        have hlt : (p 0).val < 3 := by simpa only [unitGrid3_shape_zero] using (p 0).isLt
        interval_cases h0 : (p 0).val
        · left; ext k; obtain rfl := Fin.eq_zero k; exact h0
        · right; left; ext k; obtain rfl := Fin.eq_zero k; exact h0
        · right; right; ext k; obtain rfl := Fin.eq_zero k; exact h0
      rcases hp with rfl | rfl | rfl <;>
        simp [hmul, hu₁_vals, hK_entry] <;> norm_num
    by_contra hnot
    obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp hnot
    let μ := hK.eigenvalues₀ a
    let e : Fin (Fintype.card (GridIdx unitGrid3)) ≃ GridIdx unitGrid3 :=
      Fintype.equivOfCardEq (Fintype.card_fin _)
    let ea := hK.eigenvectorBasis (e a)
    let eb := hK.eigenvectorBasis (e b)
    have hea : K *ᵥ ea.ofLp = μ • ea.ofLp := by
      simpa [ea, μ, Matrix.IsHermitian.eigenvalues, e] using hK.mulVec_eigenvectorBasis (e a)
    have heb : K *ᵥ eb.ofLp = μ • eb.ofLp := by
      simpa [eb, μ, hab, Matrix.IsHermitian.eigenvalues, e] using hK.mulVec_eigenvectorBasis (e b)
    have horth_both_false : ¬ (⟪u₁, ea⟫_ℝ = 0 ∧ ⟪u₁, eb⟫_ℝ = 0) := fun horth_ab ↦ by
      have ha_orth : ea.ofLp i₀ = ea.ofLp i₂ := by
        have h0 : ⟪u₁, ea⟫_ℝ = ea.ofLp i₀ - ea.ofLp i₂ := by
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
          rw [hsum]; simp [hu₁_vals]; ring
        linarith [horth_ab.1]
      have hb_orth : eb.ofLp i₀ = eb.ofLp i₂ := by
        have h0 : ⟪u₁, eb⟫_ℝ = eb.ofLp i₀ - eb.ofLp i₂ := by
          simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
          rw [hsum]; simp [hu₁_vals]; ring
        linarith [horth_ab.2]
      have hmul_ea : (K *ᵥ ea.ofLp) i₀ = (6 / 5 : ℝ) * ea.ofLp i₀ + (3 / 4 : ℝ) * ea.ofLp i₁ := by
        simp only [Matrix.mulVec, dotProduct]
        rw [hsum, hK_entry.1, hK_entry.2.2.2.2.2.2.2.1, hK_entry.2.2.2.2.2.2.2.2, ha_orth]; ring
      have hmul_eb : (K *ᵥ eb.ofLp) i₀ = (6 / 5 : ℝ) * eb.ofLp i₀ + (3 / 4 : ℝ) * eb.ofLp i₁ := by
        simp only [Matrix.mulVec, dotProduct]
        rw [hsum, hK_entry.1, hK_entry.2.2.2.2.2.2.2.1, hK_entry.2.2.2.2.2.2.2.2, hb_orth]; ring
      have hea0 := congrFun hea i₀
      have heb0 := congrFun heb i₀
      simp only [Pi.smul_apply, smul_eq_mul] at hea0 heb0
      rw [hmul_ea] at hea0; rw [hmul_eb] at heb0
      have hmul_elim : (3 / 4 : ℝ) * (eb.ofLp i₀ * ea.ofLp i₁ - ea.ofLp i₀ * eb.ofLp i₁) = 0 := by
        linear_combination (eb.ofLp i₀) * hea0 - (ea.ofLp i₀) * heb0
      have hcollinear : eb.ofLp i₀ * ea.ofLp i₁ - ea.ofLp i₀ * eb.ofLp i₁ = 0 := by linarith
      have horth : ⟪ea, eb⟫_ℝ = 0 :=
        hK.eigenvectorBasis.orthonormal.2 (fun heq ↦ hne (e.injective heq))
      have hdot_ab : ⟪ea, eb⟫_ℝ = 2 * (ea.ofLp i₀ * eb.ofLp i₀) + ea.ofLp i₁ * eb.ofLp i₁ := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        rw [hsum, ← ha_orth, ← hb_orth]; ring
      have hnorm_a : 2 * ea.ofLp i₀ ^ 2 + ea.ofLp i₁ ^ 2 = 1 := by
        have := hK.eigenvectorBasis.orthonormal.1 (e a)
        have h1 : ⟪ea, ea⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, this, one_pow]
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at h1
        rw [hsum, ← ha_orth] at h1; linarith
      have hnorm_b : 2 * eb.ofLp i₀ ^ 2 + eb.ofLp i₁ ^ 2 = 1 := by
        have := hK.eigenvectorBasis.orthonormal.1 (e b)
        have h1 : ⟪eb, eb⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, this, one_pow]
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at h1
        rw [hsum, ← hb_orth] at h1; linarith
      have hlag : 2 * (eb.ofLp i₀ * ea.ofLp i₁ - ea.ofLp i₀ * eb.ofLp i₁) ^ 2 +
          (2 * (ea.ofLp i₀ * eb.ofLp i₀) + ea.ofLp i₁ * eb.ofLp i₁) ^ 2 =
          (2 * ea.ofLp i₀ ^ 2 + ea.ofLp i₁ ^ 2) * (2 * eb.ofLp i₀ ^ 2 + eb.ofLp i₁ ^ 2) := by ring
      rw [hcollinear, hnorm_a, hnorm_b, ← hdot_ab, horth] at hlag
      norm_num at hlag
    let c₀ := ⟪u₁, eb⟫_ℝ
    let c₁ := -⟪u₁, ea⟫_ℝ
    let x : EuclideanSpace ℝ (GridIdx unitGrid3) := c₀ • ea + c₁ • eb
    have hx_ne : x ≠ 0 := fun hx0 ↦ by
      have horth := hK.eigenvectorBasis.orthonormal.2 (fun heq ↦ hne (e.injective heq))
      have hx_a : ⟪ea, x⟫_ℝ = 0 := by rw [hx0, inner_zero_right]
      have hx_b : ⟪eb, x⟫_ℝ = 0 := by rw [hx0, inner_zero_right]
      rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
        hK.eigenvectorBasis.orthonormal.1 (e a), horth] at hx_a
      have hba : ⟪eb, ea⟫_ℝ = 0 := by rw [real_inner_comm]; exact horth
      rw [inner_add_right, inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
        hK.eigenvectorBasis.orthonormal.1 (e b), hba] at hx_b
      exact horth_both_false ⟨by linarith, by linarith⟩
    have hx_orth : ⟪u₁, x⟫_ℝ = 0 := by
      simp [x, c₀, c₁, inner_add_right, inner_smul_right]; ring
    have hx_symm : x.ofLp i₀ = x.ofLp i₂ := by
      have h0 : ⟪u₁, x⟫_ℝ = x.ofLp i₀ - x.ofLp i₂ := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        rw [hsum]; simp [hu₁_vals]; ring
      linarith
    have hx_eig : K *ᵥ x.ofLp = μ • x.ofLp := by
      change K *ᵥ (c₀ • ea.ofLp + c₁ • eb.ofLp) = μ • (c₀ • ea.ofLp + c₁ • eb.ofLp)
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hea, heb]
      ext p; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    by_cases h45 : μ = 4 / 5
    · have hmul0 : (K *ᵥ x.ofLp) i₀ = (6 / 5 : ℝ) * x.ofLp i₀ + (3 / 4 : ℝ) * x.ofLp i₁ := by
        simp only [Matrix.mulVec, dotProduct]
        rw [hsum, hK_entry.1, hK_entry.2.2.2.2.2.2.2.1, hK_entry.2.2.2.2.2.2.2.2, hx_symm]; ring
      have hmul1 : (K *ᵥ x.ofLp) i₁ = (3 / 2 : ℝ) * x.ofLp i₀ + x.ofLp i₁ := by
        simp only [Matrix.mulVec, dotProduct]
        rw [hsum, hK_entry.2.1, hK_entry.2.2.2.1, hK_entry.2.2.2.2.1, hx_symm]; ring
      have hx0 := congrFun hx_eig i₀
      have hx1 := congrFun hx_eig i₁
      simp only [Pi.smul_apply, smul_eq_mul, h45] at hx0 hx1
      rw [hmul0] at hx0; rw [hmul1] at hx1
      have hx0_z : x.ofLp i₀ = 0 := by linarith
      have hx1_z : x.ofLp i₁ = 0 := by linarith
      have hx2_z : x.ofLp i₂ = 0 := by linarith
      exact hx_ne (WithLp.ofLp_injective 2 (funext fun p ↦ by
        have hlt : (p 0).val < 3 := by simpa only [unitGrid3_shape_zero] using (p 0).isLt
        interval_cases h0 : (p 0).val
        · rw [show p = i₀ from funext fun k ↦ by obtain rfl := Fin.eq_zero k; exact Fin.ext h0,
            hx0_z]; rfl
        · rw [show p = i₁ from funext fun k ↦ by obtain rfl := Fin.eq_zero k; exact Fin.ext h0,
            hx1_z]; rfl
        · rw [show p = i₂ from funext fun k ↦ by obtain rfl := Fin.eq_zero k; exact Fin.ext h0,
            hx2_z]; rfl))
    · have hsym_eig : ∀ y : EuclideanSpace ℝ (GridIdx unitGrid3),
          K *ᵥ y.ofLp = μ • y.ofLp → ⟪u₁, y⟫_ℝ = 0 := fun y hy ↦ by
        have h45_eig : K.toEuclideanLin u₁ = (4 / 5 : ℝ) • u₁ := WithLp.ofLp_injective 2 hu₁_eig
        have hy_eig : K.toEuclideanLin y = μ • y := WithLp.ofLp_injective 2 hy
        have hsym := (isSymmetric_toEuclideanLin_iff.mpr hK) u₁ y
        rw [h45_eig, hy_eig, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at hsym
        have hmul : (4 / 5 - μ) * ⟪u₁, y⟫_ℝ = 0 := by linarith
        exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (Ne.symm h45))
      exact horth_both_false ⟨hsym_eig ea hea, hsym_eig eb heb⟩
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by
    have h := congrFun (congrArg (WithLp.ofLp (p := 2)) h0) i₀
    simp [v₀] at h
  have hv1 : (K.toEuclideanLin v₀).ofLp i₁ = 3 / 4 ∧ (K.toEuclideanLin v₀).ofLp i₂ = 1 / 5 ∧
      (K.toEuclideanLin v₀).ofLp i₀ = 1 := by
    have hmul : ∀ p : GridIdx unitGrid3, (K.toEuclideanLin v₀).ofLp p = K p i₀ := fun p ↦ by
      simp [Matrix.toLpLin_apply, v₀, EuclideanSpace.single]
    refine ⟨by rw [hmul, hK_entry.2.1], by rw [hmul, hK_entry.2.2.1], by rw [hmul, hK_entry.1]⟩
  have hv2 : (K.toEuclideanLin (K.toEuclideanLin v₀)).ofLp i₁ = 33 / 20 ∧
      (K.toEuclideanLin (K.toEuclideanLin v₀)).ofLp i₂ = 77 / 80 := by
    have hmul2 : ∀ p : GridIdx unitGrid3,
        (K.toEuclideanLin (K.toEuclideanLin v₀)).ofLp p =
          K p i₀ * 1 + K p i₁ * (3 / 4) + K p i₂ * (1 / 5) := fun p ↦
      calc (K.toEuclideanLin (K.toEuclideanLin v₀)).ofLp p
          = ∑ j : GridIdx unitGrid3, K p j * (K.toEuclideanLin v₀).ofLp j := rfl
        _ = K p i₀ * (K.toEuclideanLin v₀).ofLp i₀ +
              K p i₁ * (K.toEuclideanLin v₀).ofLp i₁ +
              K p i₂ * (K.toEuclideanLin v₀).ofLp i₂ := hsum _
        _ = K p i₀ * 1 + K p i₁ * (3 / 4) + K p i₂ * (1 / 5) := by
              rw [hv1.2.2, hv1.1, hv1.2.1]
    refine ⟨?_, ?_⟩
    · rw [hmul2 i₁, hK_entry.2.1, hK_entry.2.2.2.1, hK_entry.2.2.2.2.1]; norm_num
    · rw [hmul2 i₂, hK_entry.2.2.1, hK_entry.2.2.2.2.2.1, hK_entry.2.2.2.2.2.2.1]; norm_num
  have hlin : LinearIndependent ℝ (fun t : Fin 3 ↦ (K.toEuclideanLin^[t.1]) v₀) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc0 := congrFun (congrArg (WithLp.ofLp (p := 2)) hc) i₀
    have hc1 := congrFun (congrArg (WithLp.ofLp (p := 2)) hc) i₁
    have hc2 := congrFun (congrArg (WithLp.ofLp (p := 2)) hc) i₂
    simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, Function.iterate_zero,
      Function.iterate_succ_apply', id_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.zero_apply] at hc0 hc1 hc2
    have hv0_0 : v₀.ofLp i₀ = 1 := by simp [v₀]
    have hv0_1 : v₀.ofLp i₁ = 0 := by simp [v₀, EuclideanSpace.single, h10]
    have hv0_2 : v₀.ofLp i₂ = 0 := by simp [v₀, EuclideanSpace.single, h20]
    change c 0 * v₀.ofLp i₀ + c 1 * (K.toEuclideanLin v₀).ofLp i₀ +
        c 2 * (K.toEuclideanLin (K.toEuclideanLin v₀)).ofLp i₀ = 0 at hc0
    change c 0 * v₀.ofLp i₁ + c 1 * (K.toEuclideanLin v₀).ofLp i₁ +
        c 2 * (K.toEuclideanLin (K.toEuclideanLin v₀)).ofLp i₁ = 0 at hc1
    change c 0 * v₀.ofLp i₂ + c 1 * (K.toEuclideanLin v₀).ofLp i₂ +
        c 2 * (K.toEuclideanLin (K.toEuclideanLin v₀)).ofLp i₂ = 0 at hc2
    rw [hv0_0, hv1.2.2] at hc0; rw [hv0_1, hv1.1, hv2.1] at hc1; rw [hv0_2, hv1.2.1, hv2.2] at hc2
    have hc2_0 : c 2 = 0 := by linarith
    have hc1_0 : c 1 = 0 := by linarith
    have hc0_0 : c 0 = 0 := by rw [hc1_0, hc2_0] at hc0; linarith
    intro t; fin_cases t <;> assumption
  have hnd : ∀ j, j + 1 < 3 → arnoldiSubdiag
      (fun v ↦ WithLp.toLp 2 (K *ᵥ v.ofLp)) v₀ j ≠ 0 :=
    arnoldiSubdiag_ne_zero_of_linearIndependent_iterate K.toEuclideanLin hlin
  have hM6 : ∀ r : Fin 1, 2 * unitGrid3.shape r - 1 ≤ (fun _ ↦ 6 : Fin 1 → ℕ) r := fun r ↦ by
    fin_cases r; decide
  have hcard3 : Fintype.card (GridIdx unitGrid3) = 3 := by
    rw [card_gridIdx, unitGrid3_cellCount]
  have hgap : ∀ h : 2 < Fintype.card (GridIdx unitGrid3),
      hpd.isHermitian.eigenvalues₀ ⟨2, h⟩ <
        hpd.isHermitian.eigenvalues₀ ⟨1, Nat.lt_of_le_of_lt (by decide : 1 ≤ 2) h⟩ := fun h ↦ by
    have hle : hpd.isHermitian.eigenvalues₀ ⟨2, h⟩ ≤
        hpd.isHermitian.eigenvalues₀ ⟨1, Nat.lt_of_le_of_lt (by decide : 1 ≤ 2) h⟩ :=
      hpd.isHermitian.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by decide : 1 ≤ 2))
    have hne : hpd.isHermitian.eigenvalues₀ ⟨2, h⟩ ≠
        hpd.isHermitian.eigenvalues₀ ⟨1, Nat.lt_of_le_of_lt (by decide : 1 ≤ 2) h⟩ := fun heq ↦ by
      have := congrArg Fin.val (hsimple heq); dsimp at this; omega
    exact lt_of_le_of_ne hle hne
  have hfull := (full_krylov_table1_vs_fullDense hpd
    (fun v ↦ (unitGrid3.stationaryCovMatrix_mulVec_eq_bttbRealMatvec_of_even hM6
      negSpecRealKernel_even v).symm)
    hv₀_ne (by decide) (by rw [hcard3]; decide)
    (by simpa [hcard3] using hnd)).2 hgap
  refine ⟨hpd.isHermitian, hsimple, ?_⟩
  simpa [hcard3] using hfull

end TensorGrid

end Papers.arxiv_2609_26459
