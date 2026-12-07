module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pravesh K. Kothari, Andrew D. Lin, "An
   Approximate Cauchy-Schwarz Inequality and Improved Bounds for Sherali-Adams Refutation of
   Semirandom CSPs", arXiv:2608.18048v1, https://arxiv.org/abs/2608.18048. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18048.OS19Refutation

/-!
# Zero-Row-Tolerant and Tensor-Power O'Donnell–Schramm Sherali–Adams Refutation

This module extends `Papers.arxiv_2608_18048.OS19Refutation` with zero-row support reduction,
tensor-power quadratic-form Sherali–Adams refutation (Lemma 3.9),
and explicit locality upper bounds for integer-entry matrices.

## Main declarations

- `os19PosRowSupport`, `os19PosSubmatrix`, `os19PosLocality`, `two_le_os19PosLocality`,
  `os19_two_xor_refutation_allow_zero_rows`.
- `os19TensorLocality`, `os19TensorPosLocality`, `os19_tensor_quadForm_refutation`,
  `os19_tensor_quadForm_refutation_allow_zero_rows`.
- `os19PosLocality_le_of_int_bounds`.

## Source correspondence

- `main.tex` (`arXiv:2608.18048v1`):
  - Section 3 & Appendix A, Lemma 3.9 (lines 461–464, 719–735):
    `os19TensorLocality`, `os19TensorPosLocality`, `os19_tensor_quadForm_refutation`,
    `os19_tensor_quadForm_refutation_allow_zero_rows`.
-/

public section
noncomputable section

namespace Papers.arxiv_2608_18048

open Finset Cslib.BitString
open scoped BigOperators ENNReal NNReal

local notation "Ω[" ι "]" => (ι → Bool)

/-- Subset of rows of $A$ with strictly positive $\ell_1$ norm. -/
@[expose] def os19PosRowSupport {α : Type*} [Fintype α] (A : Matrix α α ℝ) : Finset α :=
  Finset.univ.filter fun u ↦ 0 < rowL1Norm A u

/-- Principal submatrix of $A$ restricted to rows with strictly positive $\ell_1$ norm. -/
@[expose] def os19PosSubmatrix {α : Type*} [Fintype α] (A : Matrix α α ℝ) :
    Matrix ↥(os19PosRowSupport A) ↥(os19PosRowSupport A) ℝ :=
  A.submatrix Subtype.val Subtype.val

/-- Sherali–Adams locality for symmetric matrices allowing zero rows: equals
`os19Locality (os19PosSubmatrix A) η` when $A$ has a positive row and $2$ when $A = 0$. -/
@[expose] def os19PosLocality {α : Type*} [Fintype α] [DecidableEq α] (A : Matrix α α ℝ)
    (η : ℝ) : ℕ :=
  if (os19PosRowSupport A).Nonempty then os19Locality (os19PosSubmatrix A) η else 2

lemma two_le_os19PosLocality {α : Type*} [Fintype α] [DecidableEq α] (A : Matrix α α ℝ)
    {η : ℝ} (hη0 : 0 < η) : 2 ≤ os19PosLocality A η := by
  unfold os19PosLocality
  split_ifs with hne
  · exact two_le_os19Locality (os19PosSubmatrix A) hη0
  · omega

private lemma eq_zero_of_rowL1Norm_eq_zero {α : Type*} [Fintype α] {A : Matrix α α ℝ}
    {u : α} (hu : rowL1Norm A u = 0) (v : α) : A u v = 0 := by
  rw [rowL1Norm_def] at hu
  have hsum := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ ↦ abs_nonneg (A u w))).mp hu
  exact abs_eq_zero.mp (hsum v (Finset.mem_univ v))

private lemma eq_zero_of_notMem_os19PosRowSupport {α : Type*} [Fintype α] {A : Matrix α α ℝ}
    (hA : A.IsSymm) {u : α} (hu : u ∉ os19PosRowSupport A) (v : α) :
    A u v = 0 ∧ A v u = 0 := by
  have h0 : rowL1Norm A u = 0 :=
    le_antisymm (not_lt.mp fun hlt ↦ hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hlt⟩))
      (rowL1Norm_nonneg A u)
  have huv : A u v = 0 := eq_zero_of_rowL1Norm_eq_zero h0 v
  exact ⟨huv, by rw [hA.apply u v]; exact huv⟩

private lemma rowL1Norm_os19PosSubmatrix {α : Type*} [Fintype α] {A : Matrix α α ℝ}
    (hA : A.IsSymm) (u : ↥(os19PosRowSupport A)) :
    rowL1Norm (os19PosSubmatrix A) u = rowL1Norm A u.1 := by
  classical
  rw [rowL1Norm_def, rowL1Norm_def, Finset.univ_eq_attach]
  simp only [os19PosSubmatrix, Matrix.submatrix_apply]
  rw [Finset.sum_attach (os19PosRowSupport A) (fun v ↦ |A u.1 v|)]
  refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
  simp [(eq_zero_of_notMem_os19PosRowSupport hA hv u.1).2]

private lemma matrixL1Norm_os19PosSubmatrix {α : Type*} [Fintype α] {A : Matrix α α ℝ}
    (hA : A.IsSymm) :
    matrixL1Norm (os19PosSubmatrix A) = matrixL1Norm A := by
  classical
  rw [matrixL1Norm_eq_sum_rowL1Norm, matrixL1Norm_eq_sum_rowL1Norm, Finset.univ_eq_attach,
    Finset.sum_congr rfl fun u _ ↦ rowL1Norm_os19PosSubmatrix hA u,
    Finset.sum_attach (os19PosRowSupport A) (fun u ↦ rowL1Norm A u)]
  refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ ?_
  exact le_antisymm (not_lt.mp fun hlt ↦ hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hlt⟩))
    (rowL1Norm_nonneg A u)

private lemma realMatrixSpectralRadius_normWalkMatrix_os19PosSubmatrix {α : Type*} [Fintype α]
    [DecidableEq α] {A : Matrix α α ℝ} (hA : A.IsSymm) :
    realMatrixSpectralRadius (normWalkMatrix (os19PosSubmatrix A)) =
      realMatrixSpectralRadius (normWalkMatrix A) := by
  classical
  let S := os19PosRowSupport A
  let K := normWalkMatrix A
  let Kpos := normWalkMatrix (os19PosSubmatrix A)
  let KC : Matrix α α ℂ := K.map (Complex.ofRealHom : ℝ →+* ℂ)
  let KposC : Matrix ↥S ↥S ℂ := Kpos.map (Complex.ofRealHom : ℝ →+* ℂ)
  have hK_entry : ∀ u v : ↥S, Kpos u v = K u.1 v.1 := fun u v ↦ by
    dsimp only [Kpos, K]
    rw [normWalkMatrix_apply, normWalkMatrix_apply, rowL1Norm_os19PosSubmatrix hA u]
    rfl
  have hK_zero_left : ∀ {u : α}, u ∉ S → ∀ w : α, K u w = 0 := fun hu w ↦ by
    simp [K, normWalkMatrix_apply, (eq_zero_of_notMem_os19PosRowSupport hA hu w).1]
  have hK_zero_right : ∀ {w : α}, w ∉ S → ∀ u : α, K u w = 0 := fun hw u ↦ by
    simp [K, normWalkMatrix_apply, (eq_zero_of_notMem_os19PosRowSupport hA hw u).2]
  have hsub_le : spectralRadius ℂ KposC ≤ spectralRadius ℂ KC := by
    rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital]
    refine iSup₂_le fun μ hμ ↦ ?_
    obtain ⟨v, hv, heig⟩ := (mem_spectrum_complex_matrix_iff KposC μ).mp hμ
    let vext : α → ℂ := fun u ↦ if h : u ∈ S then v ⟨u, h⟩ else 0
    have hvext : vext ≠ 0 := by
      intro h0
      apply hv
      ext u
      have hu := congrFun h0 u.1
      simpa [vext, u.2] using hu
    have hmem : μ ∈ spectrum ℂ KC := by
      rw [mem_spectrum_complex_matrix_iff]
      refine ⟨vext, hvext, ?_⟩
      ext u
      simp only [KC, Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofRealHom_eq_coe,
        Pi.smul_apply, smul_eq_mul]
      by_cases hu : u ∈ S
      · have heigu := congrFun heig ⟨u, hu⟩
        simp only [KposC, Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofRealHom_eq_coe,
          Pi.smul_apply, smul_eq_mul] at heigu
        simp only [vext, hu, ↓reduceDIte]
        rw [← heigu]
        symm
        rw [Finset.univ_eq_attach]
        calc (∑ w ∈ S.attach, (Kpos ⟨u, hu⟩ w : ℂ) * v w)
            = ∑ w ∈ S.attach, (K u w.1 : ℂ) * if h : w.1 ∈ S then v ⟨w.1, h⟩ else 0 :=
              Finset.sum_congr rfl fun w _ ↦ by rw [hK_entry ⟨u, hu⟩ w]; simp [w.2]
          _ = ∑ w ∈ S, (K u w : ℂ) * if h : w ∈ S then v ⟨w, h⟩ else 0 :=
              Finset.sum_attach S (fun w ↦ (K u w : ℂ) * if h : w ∈ S then v ⟨w, h⟩ else 0)
          _ = ∑ w : α, (K u w : ℂ) * vext w :=
              Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦ by simp [hw]
      · simp [vext, hu, hK_zero_left hu]
    exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ KC) ↦ (‖k‖₊ : ℝ≥0∞)) μ hmem
  have hle_sub : spectralRadius ℂ KC ≤ spectralRadius ℂ KposC := by
    rw [spectralRadius_eq_of_unital, spectralRadius_eq_of_unital]
    refine iSup₂_le fun μ hμ ↦ ?_
    by_cases hμ0 : μ = 0
    · subst hμ0; simp
    · obtain ⟨v, hv, heig⟩ := (mem_spectrum_complex_matrix_iff KC μ).mp hμ
      have hv_supp : ∀ {u : α}, u ∉ S → v u = 0 := by
        intro u hu
        have hi := congrFun heig u
        simp only [KC, Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofRealHom_eq_coe,
          Pi.smul_apply, smul_eq_mul, hK_zero_left hu, Complex.ofReal_zero, zero_mul,
          Finset.sum_const_zero] at hi
        exact (mul_eq_zero.mp hi.symm).resolve_left hμ0
      let vres : ↥S → ℂ := fun u ↦ v u.1
      have hvres : vres ≠ 0 := by
        intro h0
        apply hv
        ext u
        by_cases hu : u ∈ S
        · exact congrFun h0 ⟨u, hu⟩
        · exact hv_supp hu
      have hmem : μ ∈ spectrum ℂ KposC := by
        rw [mem_spectrum_complex_matrix_iff]
        refine ⟨vres, hvres, ?_⟩
        ext u
        have heigu := congrFun heig u.1
        simp only [KC, Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofRealHom_eq_coe,
          Pi.smul_apply, smul_eq_mul] at heigu
        simp only [KposC, Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofRealHom_eq_coe,
          Pi.smul_apply, smul_eq_mul, vres]
        rw [← heigu, Finset.univ_eq_attach,
          Finset.sum_congr rfl fun w _ ↦ by rw [hK_entry u w],
          Finset.sum_attach S (fun w ↦ (K u.1 w : ℂ) * v w)]
        refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦ ?_
        simp [hK_zero_right hw]
      exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ KposC) ↦ (‖k‖₊ : ℝ≥0∞)) μ hmem
  rw [realMatrixSpectralRadius_def, realMatrixSpectralRadius_def, le_antisymm hsub_le hle_sub]

/-- Zero-row-tolerant O'Donnell–Schramm $2$-XOR Sherali–Adams spectral refutation theorem:
drops zero rows cleanly and applies `os19_two_xor_refutation` to the positive-row principal
submatrix `os19PosSubmatrix A`. -/
theorem os19_two_xor_refutation_allow_zero_rows {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} (hA : A.IsSymm) {η : ℝ}
    (hρ : (5 / 2 : ℝ) * realMatrixSpectralRadius (normWalkMatrix A) < η)
    {D : Ω[α] → ℝ} (hD : IsLocalPseudoDist (os19PosLocality A η) D) :
    |pseudoExpect D (fun x ↦ matrixQuadForm A (boolSignVec x))| ≤ η * matrixL1Norm A := by
  classical
  have hη0 : 0 < η := lt_of_le_of_lt
    (mul_nonneg (by norm_num) (realMatrixSpectralRadius_nonneg _)) hρ
  by_cases hne : (os19PosRowSupport A).Nonempty
  · have : Nonempty ↥(os19PosRowSupport A) := hne.coe_sort
    let Apos := os19PosSubmatrix A
    have hApos_symm : Apos.IsSymm := by
      ext u v; simpa [Apos, os19PosSubmatrix] using hA.apply u.1 v.1
    have hmin_pos : 0 < minRowL1Norm Apos := by
      simp only [minRowL1Norm_def, Finset.univ_nonempty, ↓reduceDIte]
      refine (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun u _ ↦ ?_
      rw [rowL1Norm_os19PosSubmatrix hA u]
      exact (Finset.mem_filter.mp u.2).2
    have hρ_pos : (5 / 2 : ℝ) * realMatrixSpectralRadius (normWalkMatrix Apos) < η := by
      rwa [realMatrixSpectralRadius_normWalkMatrix_os19PosSubmatrix hA]
    let proj : Ω[α] → Ω[↥(os19PosRowSupport A)] := fun x u ↦ x u.1
    let D' : Ω[↥(os19PosRowSupport A)] → ℝ := pushforwardPseudoDist proj D
    have hD' : IsLocalPseudoDist (os19Locality Apos η) D' := by
      have hD_loc : IsLocalPseudoDist (1 * os19Locality Apos η) D := by
        simpa [os19PosLocality, hne] using hD
      exact hD_loc.pushforward fun u ↦
        ⟨{u.1}, by simp, fun _ _ hxy ↦ hxy u.1 (Finset.mem_singleton_self _)⟩
    have hqf_eq : (fun x : Ω[α] ↦ matrixQuadForm A (boolSignVec x)) =
        fun x ↦ matrixQuadForm Apos (boolSignVec (proj x)) := funext fun x ↦ by
      rw [matrixQuadForm_def, matrixQuadForm_def]
      have hinner : ∀ u (hu : u ∈ os19PosRowSupport A),
          (∑ v : ↥(os19PosRowSupport A),
            boolSignVec (proj x) ⟨u, hu⟩ * Apos ⟨u, hu⟩ v * boolSignVec (proj x) v) =
          ∑ v : α, boolSignVec x u * A u v * boolSignVec x v := fun u hu ↦ by
        rw [Finset.univ_eq_attach]
        simp only [Apos, os19PosSubmatrix, Matrix.submatrix_apply, boolSignVec_apply, proj]
        rw [Finset.sum_attach (os19PosRowSupport A)
            (fun v ↦ signVal (x u) * A u v * signVal (x v))]
        exact Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ by
          simp [(eq_zero_of_notMem_os19PosRowSupport hA hv u).2]
      calc (∑ u : α, ∑ v : α, boolSignVec x u * A u v * boolSignVec x v)
          = ∑ u ∈ os19PosRowSupport A, ∑ v : α, boolSignVec x u * A u v * boolSignVec x v := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu ↦ ?_
            refine Finset.sum_eq_zero fun v _ ↦ ?_
            simp [(eq_zero_of_notMem_os19PosRowSupport hA hu v).1]
        _ = ∑ u : ↥(os19PosRowSupport A), ∑ v : α,
              boolSignVec x u.1 * A u.1 v * boolSignVec x v := by
            rw [Finset.univ_eq_attach, Finset.sum_attach (os19PosRowSupport A)
              (fun u ↦ ∑ v : α, boolSignVec x u * A u v * boolSignVec x v)]
        _ = ∑ u : ↥(os19PosRowSupport A),
              ∑ v : ↥(os19PosRowSupport A),
                boolSignVec (proj x) u * Apos u v * boolSignVec (proj x) v :=
            Finset.sum_congr rfl fun u _ ↦ (hinner u.1 u.2).symm
    rw [hqf_eq, ← pseudoExpect_pushforwardPseudoDist (g := proj)
      (h := fun y ↦ matrixQuadForm Apos (boolSignVec y)), ← matrixL1Norm_os19PosSubmatrix hA]
    exact os19_two_xor_refutation hApos_symm hmin_pos hρ_pos hD'
  · have hA0 : ∀ u v : α, A u v = 0 := fun u v ↦
      (eq_zero_of_notMem_os19PosRowSupport hA (fun hu ↦ hne ⟨u, hu⟩) v).1
    have hqf0 : (fun x : Ω[α] ↦ matrixQuadForm A (boolSignVec x)) = 0 := funext fun x ↦ by
      simp [matrixQuadForm_def, hA0]
    rw [hqf0, pseudoExpect_zero, abs_zero]
    exact mul_nonneg hη0.le (matrixL1Norm_nonneg A)

/-- Sherali–Adams locality $R(A, \eta) := t \cdot (p \ell + 1)$ for tensor-power quadratic forms
$(x^{\odot t})^\top A x^{\odot t}$. -/
@[expose] def os19TensorLocality {n : ℕ} (t : ℕ) (A : Matrix (Fin t → Fin n) (Fin t → Fin n) ℝ)
    (η : ℝ) : ℕ :=
  t * os19Locality A η

/-- Zero-row-tolerant Sherali–Adams locality $t \cdot R_{\mathrm{pos}}(A, \eta)$ for tensor-power
quadratic forms. -/
@[expose] def os19TensorPosLocality {n : ℕ} (t : ℕ) (A : Matrix (Fin t → Fin n) (Fin t → Fin n) ℝ)
    (η : ℝ) : ℕ :=
  t * os19PosLocality A η

/-- Lemma 3.9: tensor-power Sherali–Adams spectral quadratic-form
refutation for a symmetric matrix $A$ on $[n]^t$ with strictly positive minimum row $\ell_1$ norm
and threshold $\eta > \frac{5}{2} \rho(D^{-1} A)$. -/
theorem os19_tensor_quadForm_refutation {n t : ℕ}
    {A : Matrix (Fin t → Fin n) (Fin t → Fin n) ℝ} (hA : A.IsSymm)
    (hmin : 0 < minRowL1Norm A) {η : ℝ}
    (hρ : (5 / 2 : ℝ) * realMatrixSpectralRadius (normWalkMatrix A) < η)
    {D : Ω[Fin n] → ℝ} (hD : IsLocalPseudoDist (os19TensorLocality t A η) D) :
    |pseudoExpect D (fun x ↦ matrixQuadForm A (tensorVec x))| ≤ η * matrixL1Norm A := by
  have : Nonempty (Fin t → Fin n) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : minRowL1Norm A = 0 := by
      have hempty : ¬ (Finset.univ : Finset (Fin t → Fin n)).Nonempty := by
        simp
      simp only [minRowL1Norm_def, hempty, ↓reduceDIte]
    linarith
  let D' : Ω[Fin t → Fin n] → ℝ := pushforwardPseudoDist (tupleParityMap id) D
  have hD' : IsLocalPseudoDist (os19Locality A η) D' := hD.pushforward_tupleParityMap
  have hqf : (fun x : Ω[Fin n] ↦ matrixQuadForm A (tensorVec x)) =
      fun x ↦ matrixQuadForm A (boolSignVec (tupleParityMap id x)) := funext fun x ↦ by
    congr 1; ext S
    simp [tensorVec_def, tupleMonomial_def, boolSignVec_apply]
  rw [hqf, ← pseudoExpect_pushforwardPseudoDist (g := tupleParityMap id)
    (h := fun y ↦ matrixQuadForm A (boolSignVec y))]
  exact os19_two_xor_refutation hA hmin hρ hD'

/-- Zero-row-tolerant tensor-power Sherali–Adams spectral quadratic-form refutation (Lemma 3.9):
drops any zero rows of $A$ before applying the
O'Donnell–Schramm $2$-XOR bound. -/
theorem os19_tensor_quadForm_refutation_allow_zero_rows {n t : ℕ}
    {A : Matrix (Fin t → Fin n) (Fin t → Fin n) ℝ} (hA : A.IsSymm) {η : ℝ}
    (hρ : (5 / 2 : ℝ) * realMatrixSpectralRadius (normWalkMatrix A) < η)
    {D : Ω[Fin n] → ℝ} (hD : IsLocalPseudoDist (os19TensorPosLocality t A η) D) :
    |pseudoExpect D (fun x ↦ matrixQuadForm A (tensorVec x))| ≤ η * matrixL1Norm A := by
  let D' : Ω[Fin t → Fin n] → ℝ := pushforwardPseudoDist (tupleParityMap id) D
  have hD' : IsLocalPseudoDist (os19PosLocality A η) D' := hD.pushforward_tupleParityMap
  have hqf : (fun x : Ω[Fin n] ↦ matrixQuadForm A (tensorVec x)) =
      fun x ↦ matrixQuadForm A (boolSignVec (tupleParityMap id x)) := funext fun x ↦ by
    congr 1; ext S
    simp [tensorVec_def, tupleMonomial_def, boolSignVec_apply]
  rw [hqf, ← pseudoExpect_pushforwardPseudoDist (g := tupleParityMap id)
    (h := fun y ↦ matrixQuadForm A (boolSignVec y))]
  exact os19_two_xor_refutation_allow_zero_rows hA hρ hD'

/-- Explicit step-count and locality bound for any integer-entry symmetric matrix whose
$\ell_1$ norm is at most $M$ and walk spectral radius is at most $\rho_{\mathrm{ub}}$. -/
theorem os19PosLocality_le_of_int_bounds {α : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} (hA : A.IsSymm) (hAint : ∀ u v : α, ∃ z : ℤ, A u v = (z : ℝ))
    {M ρ_ub η : ℝ} (hM : 1 ≤ M) (hL1 : matrixL1Norm A ≤ M)
    (hρ_le : realMatrixSpectralRadius (normWalkMatrix A) ≤ ρ_ub)
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hρ_ub : (5 / 2 : ℝ) * ρ_ub < η) :
    os19PosLocality A η ≤
      os19SampleCount η (os19StepCount (1 / M) ρ_ub η) * os19StepCount (1 / M) ρ_ub η + 2 := by
  unfold os19PosLocality
  split_ifs with hne
  · have : Nonempty ↥(os19PosRowSupport A) := hne.coe_sort
    let Apos := os19PosSubmatrix A
    have hmin_ge1 : 1 ≤ minRowL1Norm Apos := by
      simp only [minRowL1Norm_def, Finset.univ_nonempty, ↓reduceDIte]
      refine (Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun u _ ↦ ?_
      rw [rowL1Norm_os19PosSubmatrix hA u]
      have hu_pos : 0 < rowL1Norm A u.1 := (Finset.mem_filter.mp u.2).2
      have hne0 : ∃ v : α, A u.1 v ≠ 0 := by
        by_contra hall
        push Not at hall
        have : rowL1Norm A u.1 = 0 := by simp [rowL1Norm_def, hall]
        linarith
      obtain ⟨v, hv⟩ := hne0
      obtain ⟨z, hz⟩ := hAint u.1 v
      have hz0 : z ≠ 0 := fun h0 ↦ hv (by simp [hz, h0])
      have habs : (1 : ℝ) ≤ |A u.1 v| := by
        rw [hz, ← Int.cast_abs]
        exact_mod_cast Int.one_le_abs hz0
      rw [rowL1Norm_def]
      exact habs.trans (Finset.single_le_sum (fun w _ ↦ abs_nonneg (A u.1 w)) (Finset.mem_univ v))
    have hL1_pos : 0 < matrixL1Norm Apos := by
      rw [matrixL1Norm_os19PosSubmatrix hA]
      obtain ⟨u₀, hu₀⟩ := hne
      exact lt_of_lt_of_le (Finset.mem_filter.mp hu₀).2
        (by rw [matrixL1Norm_eq_sum_rowL1Norm]
            exact Finset.single_le_sum (fun u _ ↦ rowL1Norm_nonneg A u) (Finset.mem_univ u₀))
    have hL1_leM : matrixL1Norm Apos ≤ M := by
      rwa [matrixL1Norm_os19PosSubmatrix hA]
    have hπ_ge : 1 / M ≤ minRowL1Norm Apos / matrixL1Norm Apos := by
      rw [div_le_div_iff₀ (by positivity) hL1_pos, one_mul]
      exact hL1_leM.trans (by nlinarith)
    have hπ_le1 : minRowL1Norm Apos / matrixL1Norm Apos ≤ 1 := by
      obtain ⟨u₀⟩ := ‹Nonempty ↥(os19PosRowSupport A)›
      rw [div_le_one hL1_pos, matrixL1Norm_eq_sum_rowL1Norm]
      exact (minRowL1Norm_le Apos u₀).trans
        (Finset.single_le_sum (fun u _ ↦ rowL1Norm_nonneg Apos u) (Finset.mem_univ u₀))
    have hρ_eq : realMatrixSpectralRadius (normWalkMatrix Apos) =
        realMatrixSpectralRadius (normWalkMatrix A) :=
      realMatrixSpectralRadius_normWalkMatrix_os19PosSubmatrix hA
    have hpos : ∀ u : ↥(os19PosRowSupport A), 0 < rowL1Norm Apos u := fun u ↦ by
      rw [rowL1Norm_os19PosSubmatrix hA u]
      exact (Finset.mem_filter.mp u.2).2
    have hsymm : Apos.IsSymm := by
      ext u v; simpa [Apos, os19PosSubmatrix] using hA.apply u.1 v.1
    have hρ_pos : 0 < realMatrixSpectralRadius (normWalkMatrix Apos) :=
      realMatrixSpectralRadius_normWalkMatrix_pos_of_symm hsymm hpos
    have hstep_le : os19StepCount (minRowL1Norm Apos / matrixL1Norm Apos)
        (realMatrixSpectralRadius (normWalkMatrix Apos)) η ≤ os19StepCount (1 / M) ρ_ub η :=
      os19StepCount_le_of_le (by positivity) hπ_ge hπ_le1 hρ_pos (hρ_eq ▸ hρ_le) hη0 hη1 hρ_ub
    have hsamp_le :
        os19SampleCount η (os19StepCount (minRowL1Norm Apos / matrixL1Norm Apos)
          (realMatrixSpectralRadius (normWalkMatrix Apos)) η) ≤
        os19SampleCount η (os19StepCount (1 / M) ρ_ub η) :=
      os19SampleCount_mono hη0 hη1 hstep_le
    have hmul := Nat.mul_le_mul hsamp_le hstep_le
    have hloc : os19Locality Apos η =
        os19SampleCount η (os19StepCount (minRowL1Norm Apos / matrixL1Norm Apos)
          (realMatrixSpectralRadius (normWalkMatrix Apos)) η) *
        os19StepCount (minRowL1Norm Apos / matrixL1Norm Apos)
          (realMatrixSpectralRadius (normWalkMatrix Apos)) η + 1 := rfl
    dsimp only [Apos] at hmul hloc
    omega
  · omega

end Papers.arxiv_2608_18048
