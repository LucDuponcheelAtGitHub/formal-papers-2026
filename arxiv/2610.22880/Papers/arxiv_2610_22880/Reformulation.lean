module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Van-Bong Nguyen, Thi Ngan Nguyen, "Solving
   the Tikhonov Regularization of the Total Least Squares Problem by matrix simultaneous
   diagonalization via congruence", arXiv:2610.22880, https://arxiv.org/abs/2610.22880. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_22880.Defs

/-!
# Simultaneous Congruence Reformulation of `(P)`

Formalizes the Section 1 numerator range observation and the Section 2 simultaneous congruence
diagonalization reduction of *Solving the Tikhonov Regularization of the Total Least Squares
Problem by matrix simultaneous diagonalization via congruence* (`arXiv:2610.22880`).

## Main declarations

- `Papers.arxiv_2610_22880.probOptVal_comp_equiv`,
  `Papers.arxiv_2610_22880.isMinOn_univ_comp_equiv_iff`,
  `Papers.arxiv_2610_22880.isProbAttained_comp_equiv`: invariance of optimal values and
  attainment under bijective change of variables.
- `Papers.arxiv_2610_22880.posDef_transpose_mul_self_submatrix`: positive definiteness of
  reindexed `Pᵀ * P` for invertible `P`.
- `Papers.arxiv_2610_22880.range_of_quad_linear_nonneg`: nonnegativity of
  `x ↦ xᵀ W x - 2 aᵀ x + α` for symmetric `W` implies `a ∈ range(W)`.
- `Papers.arxiv_2610_22880.lemma1_simultaneous_congruence_formats`: Lemma 1,
  simultaneous congruence diagonalization of positive semidefinite `B` (singular) and `W` into
  the three canonical block forms Eq. (9), Eq. (10), and Eq. (11).
- `Papers.arxiv_2610_22880.genTrls_format1_congruence_bridge`,
  `Papers.arxiv_2610_22880.genTrls_format3_congruence_bridge`,
  `Papers.arxiv_2610_22880.genTrls_format2_congruence_bridge`: explicit change-of-variables
  bridges for the three diagonal congruence formats.
- `Papers.arxiv_2610_22880.genTrls_congruence_reduction`: Section 2 reformulation of `(P)`
  under `x = P y` into one of the three reduced problems Eq. (20), Eq. (21), or Eq. (22).

## Source correspondence

Corresponds to `13-03-26.tex`:
- Section 1 (line 169): `range_of_quad_linear_nonneg`.
- Section 2 (Lemma 1, lines 197–274):
  `lemma1_simultaneous_congruence_formats`.
- Section 2 (equations Eq. (20), Eq. (21), Eq. (22),
  lines 276–315): `genTrls_congruence_reduction`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for Section 3 notes on
Lemma 4, Corollary 1, and the `(TRTLS)` two-format reduction.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2610_22880

section EquivInvariance

/-- Precomposing an objective `f : Y → ℝ` with an equivalence `Φ : X ≃ Y` preserves the global
infimum `probOptVal`. -/
theorem probOptVal_comp_equiv {X Y : Type*} (f : Y → ℝ) (Φ : X ≃ Y) :
    probOptVal (f ∘ Φ) = probOptVal f := by
  rw [probOptVal_def, probOptVal_def]
  congr 1
  ext y
  simp only [Set.mem_range, Function.comp_apply]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨Φ x, hx⟩, fun ⟨z, hz⟩ ↦ ⟨Φ.symm z, by simp [hz]⟩⟩

/-- `x₀` is a global minimizer of `f ∘ Φ` if and only if `Φ x₀` is a global minimizer of `f`. -/
theorem isMinOn_univ_comp_equiv_iff {X Y : Type*} (f : Y → ℝ) (Φ : X ≃ Y) (x₀ : X) :
    IsMinOn (f ∘ Φ) Set.univ x₀ ↔ IsMinOn f Set.univ (Φ x₀) := by
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_univ,
    forall_true_left, Function.comp_apply]
  exact ⟨fun h y ↦ by simpa using h (Φ.symm y), fun h x ↦ h (Φ x)⟩

/-- Precomposing an objective `f : Y → ℝ` with an equivalence `Φ : X ≃ Y` preserves global
attainment `IsProbAttained`. -/
theorem isProbAttained_comp_equiv {X Y : Type*} (f : Y → ℝ) (Φ : X ≃ Y) :
    IsProbAttained (f ∘ Φ) ↔ IsProbAttained f := by
  simp only [isProbAttained_iff]
  exact ⟨fun ⟨x₀, hx₀⟩ ↦ ⟨Φ x₀, (isMinOn_univ_comp_equiv_iff f Φ x₀).mp hx₀⟩,
    fun ⟨y₀, hy₀⟩ ↦ ⟨Φ.symm y₀, (isMinOn_univ_comp_equiv_iff f Φ (Φ.symm y₀)).mpr (by simpa)⟩⟩

end EquivInvariance

section PrivateHelpers

private lemma dotProduct_mulVec_left {m n : Type*} [Fintype m] [Fintype n]
    (P : Matrix n m ℝ) (a : n → ℝ) (z : m → ℝ) :
    a ⬝ᵥ (P *ᵥ z) = (Pᵀ *ᵥ a) ⬝ᵥ z := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

private lemma quad_mulVec_congr {m n : Type*} [Fintype m] [Fintype n]
    (P : Matrix n m ℝ) (A : Matrix n n ℝ) (z : m → ℝ) :
    (P *ᵥ z) ⬝ᵥ A *ᵥ (P *ᵥ z) = z ⬝ᵥ (Pᵀ * A * P) *ᵥ z := by
  rw [dotProduct_comm, dotProduct_mulVec_left, dotProduct_comm,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

private lemma quad_submatrix_equiv {m n : Type*} [Fintype m] [Fintype n]
    (e : m ≃ n) (M : Matrix n n ℝ) (y : m → ℝ) :
    (y ∘ e.symm) ⬝ᵥ M *ᵥ (y ∘ e.symm) = y ⬝ᵥ (M.submatrix e e) *ᵥ y := by
  simp only [dotProduct, Matrix.mulVec, Function.comp_apply, Matrix.submatrix_apply]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [e.symm_apply_apply, ← e.sum_comp]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [e.symm_apply_apply]

private lemma dotProduct_comp_equiv {m n : Type*} [Fintype m] [Fintype n]
    (e : m ≃ n) (b : n → ℝ) (y : m → ℝ) :
    b ⬝ᵥ (y ∘ e.symm) = (b ∘ e) ⬝ᵥ y := by
  simp only [dotProduct, Function.comp_apply]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [e.symm_apply_apply]

private lemma diagonal_sumElim_quad {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂]
    (d₁ : ι₁ → ℝ) (d₂ : ι₂ → ℝ) (u : ι₁ → ℝ) (v : ι₂ → ℝ) :
    (Sum.elim u v) ⬝ᵥ (Matrix.diagonal (Sum.elim d₁ d₂)) *ᵥ (Sum.elim u v) =
      u ⬝ᵥ (Matrix.diagonal d₁) *ᵥ u + v ⬝ᵥ (Matrix.diagonal d₂) *ᵥ v := by
  simp [dotProduct, Matrix.mulVec_diagonal, Fintype.sum_sum_type]

private lemma diagonal_zero_quad {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℝ) :
    v ⬝ᵥ (Matrix.diagonal (fun _ : ι ↦ (0 : ℝ))) *ᵥ v = 0 := by
  simp [dotProduct]

private lemma sumElim_dotProduct_sumElim {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (p : ι₁ → ℝ) (q : ι₂ → ℝ) (u : ι₁ → ℝ) (v : ι₂ → ℝ) :
    (Sum.elim p q) ⬝ᵥ (Sum.elim u v) = p ⬝ᵥ u + q ⬝ᵥ v := by
  simp [dotProduct, Fintype.sum_sum_type]

private def linearChangeEquiv {m n : Type*} [Fintype n] [DecidableEq n]
    (P : Matrix n n ℝ) (hP : IsUnit P) (e : m ≃ n) : (m → ℝ) ≃ (n → ℝ) where
  toFun y := P *ᵥ (y ∘ e.symm)
  invFun x := (P⁻¹ *ᵥ x) ∘ e
  left_inv y := by
    have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
    ext i
    simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hdet]
  right_inv x := by
    have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
    have hcomp : ((P⁻¹ *ᵥ x) ∘ e) ∘ e.symm = P⁻¹ *ᵥ x := by
      ext j; simp
    change P *ᵥ (((P⁻¹ *ᵥ x) ∘ e) ∘ e.symm) = x
    rw [hcomp, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P hdet, Matrix.one_mulVec]

private lemma quad_linear_change_of_submatrix_diagonal {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] {W : Matrix n n ℝ} {a : n → ℝ} {α : ℝ} {P : Matrix n n ℝ} (e : m ≃ n)
    {d : m → ℝ} (hPWP : (Pᵀ * W * P).submatrix e e = Matrix.diagonal d) (y : m → ℝ) :
    (P *ᵥ (y ∘ e.symm)) ⬝ᵥ W *ᵥ (P *ᵥ (y ∘ e.symm)) - 2 * (a ⬝ᵥ (P *ᵥ (y ∘ e.symm))) + α =
      y ⬝ᵥ (Matrix.diagonal d) *ᵥ y - 2 * (((Pᵀ *ᵥ a) ∘ e) ⬝ᵥ y) + α := by
  rw [quad_mulVec_congr P W (y ∘ e.symm), quad_submatrix_equiv e (Pᵀ * W * P) y, hPWP,
    dotProduct_mulVec_left P a (y ∘ e.symm), dotProduct_comp_equiv e (Pᵀ *ᵥ a) y]

end PrivateHelpers

section SectionOneAndTwo

/-- For any invertible matrix `P : Matrix n n ℝ` and index equivalence `e : m ≃ n`, the
reindexed congruence matrix `(Pᵀ * P).submatrix e e` is positive definite. -/
theorem posDef_transpose_mul_self_submatrix {m n : Type*} [Fintype n]
    [DecidableEq n] {P : Matrix n n ℝ} (hP : IsUnit P) (e : m ≃ n) :
    ((Pᵀ * P).submatrix e e).PosDef := by
  let _ := Fintype.ofEquiv n e.symm
  have hdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hPTP : (Pᵀ * P).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr (by ext i j; simp [Matrix.mul_apply, mul_comm]))
      fun z hz ↦ ?_
    have hPz : P *ᵥ z ≠ 0 := by
      intro h0
      apply hz
      calc
        z = (P⁻¹ * P) *ᵥ z := by rw [Matrix.nonsing_inv_mul P hdet, Matrix.one_mulVec]
        _ = P⁻¹ *ᵥ (P *ᵥ z) := (Matrix.mulVec_mulVec z P⁻¹ P).symm
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    have hsq : z ⬝ᵥ (Pᵀ * P) *ᵥ z = (P *ᵥ z) ⬝ᵥ (P *ᵥ z) := by
      rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_left, Matrix.transpose_transpose]
    have hpos : 0 < (P *ᵥ z) ⬝ᵥ (P *ᵥ z) := by
      rw [dotProduct]
      refine Finset.sum_pos' (fun i _ ↦ mul_self_nonneg _) ?_
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hPz
      exact ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
    simpa only [star_trivial, hsq] using hpos
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (by ext i j; simp [Matrix.mul_apply, mul_comm]))
    fun y hy ↦ ?_
  have hy' : y ∘ e.symm ≠ 0 := fun h0 ↦ hy (by ext i; simpa using congrFun h0 (e i))
  simpa only [star_trivial, ← quad_submatrix_equiv] using hPTP.dotProduct_mulVec_pos hy'

/-- **Range membership from quadratic-linear nonnegativity** (Section 1, line 169):
if `W` is real symmetric and `0 ≤ xᵀ W x - 2 aᵀ x + α` for all `x`, then `a ∈ range(W)`. -/
theorem range_of_quad_linear_nonneg {n : Type*} [Fintype n]
    {W : Matrix n n ℝ} (hW : W.IsSymm) {a : n → ℝ} {α : ℝ}
    (hg : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ W *ᵥ x - 2 * (a ⬝ᵥ x) + α) :
    ∃ x₀ : n → ℝ, W *ᵥ x₀ = a := by
  classical
  have hWh : W.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hW
  let U : Matrix n n ℝ := (hWh.eigenvectorUnitary : Matrix n n ℝ)
  let σ : n → ℝ := hWh.eigenvalues
  have hUU : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hWh.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hUTWU : Uᵀ * W * U = Matrix.diagonal σ := by
    have h := hWh.conjStarAlgAut_star_eigenvectorUnitary
    simpa [U, σ, Unitary.conjStarAlgAut_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using h
  have hy_nonneg : ∀ y : n → ℝ,
      0 ≤ y ⬝ᵥ (Matrix.diagonal σ) *ᵥ y - 2 * ((Uᵀ *ᵥ a) ⬝ᵥ y) + α := by
    intro y
    have h := hg (U *ᵥ y)
    rwa [quad_mulVec_congr U W y, hUTWU, dotProduct_mulVec_left U a y] at h
  have hnull : ∀ i : n, σ i = 0 → (Uᵀ *ᵥ a) i = 0 := by
    intro i hσi
    by_contra hai
    have h2 : 2 * (Uᵀ *ᵥ a) i ≠ 0 := mul_ne_zero two_ne_zero hai
    let t : ℝ := (α + 1) / (2 * (Uᵀ *ᵥ a) i)
    have hstep := hy_nonneg (Pi.single i t)
    have hdiag_i : (Pi.single i t) ⬝ᵥ (Matrix.diagonal σ) *ᵥ (Pi.single i t) = 0 := by
      simp [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply, hσi]
    have hlin_i : (Uᵀ *ᵥ a) ⬝ᵥ (Pi.single i t) = (Uᵀ *ᵥ a) i * t := by
      simp [dotProduct, Pi.single_apply]
    rw [hdiag_i, hlin_i] at hstep
    have hval : 2 * (Uᵀ *ᵥ a) i * t = α + 1 := mul_div_cancel₀ (α + 1) h2
    linarith
  let y₀ : n → ℝ := fun i ↦ if σ i = 0 then 0 else (Uᵀ *ᵥ a) i / σ i
  refine ⟨U *ᵥ y₀, ?_⟩
  have hdiag_y₀ : (Matrix.diagonal σ) *ᵥ y₀ = Uᵀ *ᵥ a := by
    ext i
    rw [Matrix.mulVec_diagonal]
    by_cases hσi : σ i = 0
    · simp [y₀, hσi, hnull i hσi]
    · simp [y₀, hσi, mul_div_cancel₀ _ hσi]
  calc
    W *ᵥ (U *ᵥ y₀) = (W * U) *ᵥ y₀ := by rw [← Matrix.mulVec_mulVec]
    _ = ((U * Uᵀ) * (W * U)) *ᵥ y₀ := by rw [hUU, Matrix.one_mul]
    _ = (U * (Uᵀ * W * U)) *ᵥ y₀ := by simp only [Matrix.mul_assoc]
    _ = U *ᵥ ((Matrix.diagonal σ) *ᵥ y₀) := by rw [hUTWU, Matrix.mulVec_mulVec]
    _ = U *ᵥ (Uᵀ *ᵥ a) := by rw [hdiag_y₀]
    _ = (U * Uᵀ) *ᵥ a := by rw [← Matrix.mulVec_mulVec]
    _ = a := by rw [hUU, Matrix.one_mulVec]

private lemma eq_zero_of_diagonal_submatrix_range {m n : Type*} [Fintype n]
    [DecidableEq m] {W : Matrix n n ℝ} {a : n → ℝ} {α : ℝ}
    (hg : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ W *ᵥ x - 2 * (a ⬝ᵥ x) + α)
    {P : Matrix n n ℝ} (e : m ≃ n) {d : m → ℝ}
    (hPWP : (Pᵀ * W * P).submatrix e e = Matrix.diagonal d)
    {i : m} (hdi : d i = 0) : ((Pᵀ *ᵥ a) ∘ e) i = 0 := by
  let _ := Fintype.ofEquiv n e.symm
  have hg' : ∀ y : m → ℝ,
      0 ≤ y ⬝ᵥ (Matrix.diagonal d) *ᵥ y - 2 * (((Pᵀ *ᵥ a) ∘ e) ⬝ᵥ y) + α := by
    intro y
    rw [← quad_linear_change_of_submatrix_diagonal e hPWP y]
    exact hg (P *ᵥ (y ∘ e.symm))
  obtain ⟨y₀, hy₀⟩ := range_of_quad_linear_nonneg (Matrix.isSymm_diagonal d) hg'
  have hi := congrFun hy₀ i
  simpa [Matrix.mulVec_diagonal, hdi] using hi.symm

/-- **Simultaneous congruence diagonalization formats** (Lemma 1, lines 197–210):
for positive semidefinite `B` and `W` with `B` singular, there exist `k < Fintype.card n`, an
invertible matrix `P`, and vectors `α, β : Fin k → ℝ` (`α_i > 0`, `β_i ≥ 0`) putting `Pᵀ B P`
into `diag(α, 0)` and `Pᵀ W P` into one of the three canonical diagonal forms Eq. (9),
Eq. (10), or Eq. (11). -/
theorem lemma1_simultaneous_congruence_formats {n : Type*} [Fintype n] [DecidableEq n]
    {B W : Matrix n n ℝ} (hB : B.PosSemidef) (hW : W.PosSemidef) (hB_sing : ¬ IsUnit B) :
    ∃ (k : ℕ) (P : Matrix n n ℝ) (α β : Fin k → ℝ),
      k < Fintype.card n ∧ IsUnit P ∧ (∀ i, 0 < α i) ∧ (∀ i, 0 ≤ β i) ∧
        ((∃ (r : ℕ) (e : Fin k ⊕ Fin r ≃ n),
            0 < r ∧
            (Pᵀ * B * P).submatrix e e = Matrix.diagonal (Sum.elim α (fun _ ↦ 0)) ∧
            (Pᵀ * W * P).submatrix e e = Matrix.diagonal (Sum.elim β (fun _ ↦ 0))) ∨
         (∃ (s r : ℕ) (e : Fin k ⊕ Fin s ⊕ Fin r ≃ n) (γ : Fin s → ℝ),
            0 < s ∧ 0 < r ∧ (∀ j, 0 < γ j) ∧
            (Pᵀ * B * P).submatrix e e =
              Matrix.diagonal (Sum.elim α (Sum.elim (fun _ ↦ 0) (fun _ ↦ 0))) ∧
            (Pᵀ * W * P).submatrix e e =
              Matrix.diagonal (Sum.elim β (Sum.elim γ (fun _ ↦ 0)))) ∨
         (∃ (s : ℕ) (e : Fin k ⊕ Fin s ≃ n) (γ : Fin s → ℝ),
            0 < s ∧ (∀ j, 0 < γ j) ∧
            (Pᵀ * B * P).submatrix e e = Matrix.diagonal (Sum.elim α (fun _ ↦ 0)) ∧
            (Pᵀ * W * P).submatrix e e = Matrix.diagonal (Sum.elim β γ))) := by
  obtain ⟨k, s, r, e₃, P, α, β, γ, hP, hα, hβ, hγ, hB₃, hW₃⟩ :=
    hB.exists_simultaneous_congruence_block_diag hW
  have hcard : k + (s + r) = Fintype.card n := by
    have hc := Fintype.card_congr e₃
    simpa [Fintype.card_sum, Fintype.card_fin] using hc
  have hsr_pos : 0 < s + r := by
    by_contra h0
    have hs0 : s = 0 := by omega
    have hr0 : r = 0 := by omega
    have hdiag_pos : ∀ x : Fin k ⊕ Fin s ⊕ Fin r,
        0 < Sum.elim α (Sum.elim (fun _ : Fin s ↦ (0 : ℝ)) (fun _ : Fin r ↦ (0 : ℝ))) x := by
      rintro (i | j | l)
      · exact hα i
      · exact Fin.elim0 (hs0 ▸ j)
      · exact Fin.elim0 (hr0 ▸ l)
    have hsub_pd : ((Pᵀ * B * P).submatrix e₃ e₃).PosDef := by
      rw [hB₃]
      exact Matrix.posDef_diagonal_iff.mpr hdiag_pos
    have hsub_unit : IsUnit ((Pᵀ * B * P).submatrix e₃ e₃) := hsub_pd.isUnit
    have hPBP_unit : IsUnit (Pᵀ * B * P) := by
      have hre : Matrix.reindex e₃ e₃ ((Pᵀ * B * P).submatrix e₃ e₃) = Pᵀ * B * P := by
        ext a b; simp
      rw [← hre]
      exact (Matrix.isUnit_iff_isUnit_det _).mpr <| by
        rw [Matrix.det_reindex_self]
        exact (Matrix.isUnit_iff_isUnit_det _).mp hsub_unit
    have hP_det : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
    have hPt_det : IsUnit Pᵀ.det := by simpa only [Matrix.det_transpose] using hP_det
    have hPBP_det : IsUnit (Pᵀ * B * P).det := (Matrix.isUnit_iff_isUnit_det _).mp hPBP_unit
    rw [Matrix.det_mul, Matrix.det_mul] at hPBP_det
    have hB_det : IsUnit B.det :=
      IsUnit.of_mul_eq_one (Pᵀ.det * P.det * ((hPBP_det.unit⁻¹ : ℝˣ) : ℝ)) <| by
        calc
          B.det * (Pᵀ.det * P.det * ((hPBP_det.unit⁻¹ : ℝˣ) : ℝ))
            = (Pᵀ.det * B.det * P.det) * ((hPBP_det.unit⁻¹ : ℝˣ) : ℝ) := by ring
          _ = 1 := hPBP_det.mul_val_inv
    exact hB_sing ((Matrix.isUnit_iff_isUnit_det B).mpr hB_det)
  have hk : k < Fintype.card n := by omega
  refine ⟨k, P, α, β, hk, hP, hα, hβ, ?_⟩
  by_cases hs : s = 0
  · have hr : 0 < r := by omega
    have : IsEmpty (Fin s) := hs ▸ Fin.isEmpty
    let e : Fin k ⊕ Fin r ≃ n :=
      ((Equiv.refl (Fin k)).sumCongr (Equiv.emptySum (Fin s) (Fin r)).symm).trans e₃
    refine Or.inl ⟨r, e, hr, ?_, ?_⟩
    · ext (i | j) (i' | j')
      · have h := congrFun (congrFun hB₃ (Sum.inl i)) (Sum.inl i')
        simpa [e, Matrix.submatrix_apply, Matrix.diagonal_apply] using h
      · have h := congrFun (congrFun hB₃ (Sum.inl i)) (Sum.inr (Sum.inr j'))
        simpa [e, Matrix.submatrix_apply, Matrix.diagonal_apply] using h
      · have h := congrFun (congrFun hB₃ (Sum.inr (Sum.inr j))) (Sum.inl i')
        simpa [e, Matrix.submatrix_apply, Matrix.diagonal_apply] using h
      · have h := congrFun (congrFun hB₃ (Sum.inr (Sum.inr j))) (Sum.inr (Sum.inr j'))
        simpa [e, Matrix.submatrix_apply, Matrix.diagonal_apply] using h
    · ext (i | j) (i' | j')
      · have h := congrFun (congrFun hW₃ (Sum.inl i)) (Sum.inl i')
        simpa [e, Matrix.submatrix_apply, Matrix.diagonal_apply] using h
      · have h := congrFun (congrFun hW₃ (Sum.inl i)) (Sum.inr (Sum.inr j'))
        simpa [e, Matrix.submatrix_apply, Matrix.diagonal_apply] using h
      · have h := congrFun (congrFun hW₃ (Sum.inr (Sum.inr j))) (Sum.inl i')
        simpa [e, Matrix.submatrix_apply, Matrix.diagonal_apply] using h
      · have h := congrFun (congrFun hW₃ (Sum.inr (Sum.inr j))) (Sum.inr (Sum.inr j'))
        simpa [e, Matrix.submatrix_apply, Matrix.diagonal_apply] using h
  · by_cases hr : r = 0
    · have : IsEmpty (Fin r) := hr ▸ Fin.isEmpty
      let e : Fin k ⊕ Fin s ≃ n :=
        ((Equiv.refl (Fin k)).sumCongr (Equiv.sumEmpty (Fin s) (Fin r)).symm).trans e₃
      refine Or.inr (Or.inr ⟨s, e, γ, Nat.pos_of_ne_zero hs, hγ, ?_, ?_⟩)
      · ext (i | j) (i' | j')
        · have h := congrFun (congrFun hB₃ (Sum.inl i)) (Sum.inl i')
          simpa [e, Matrix.submatrix_apply, Matrix.diagonal_apply] using h
        · have h := congrFun (congrFun hB₃ (Sum.inl i)) (Sum.inr (Sum.inl j'))
          simpa [e, Matrix.submatrix_apply, Matrix.diagonal_apply] using h
        · have h := congrFun (congrFun hB₃ (Sum.inr (Sum.inl j))) (Sum.inl i')
          simpa [e, Matrix.submatrix_apply, Matrix.diagonal_apply] using h
        · have h := congrFun (congrFun hB₃ (Sum.inr (Sum.inl j))) (Sum.inr (Sum.inl j'))
          simpa [e, Matrix.submatrix_apply, Matrix.diagonal_apply] using h
      · ext (i | j) (i' | j')
        · have h := congrFun (congrFun hW₃ (Sum.inl i)) (Sum.inl i')
          simpa [e, Matrix.submatrix_apply, Matrix.diagonal_apply] using h
        · have h := congrFun (congrFun hW₃ (Sum.inl i)) (Sum.inr (Sum.inl j'))
          simpa [e, Matrix.submatrix_apply, Matrix.diagonal_apply] using h
        · have h := congrFun (congrFun hW₃ (Sum.inr (Sum.inl j))) (Sum.inl i')
          simpa [e, Matrix.submatrix_apply, Matrix.diagonal_apply] using h
        · have h := congrFun (congrFun hW₃ (Sum.inr (Sum.inl j))) (Sum.inr (Sum.inl j'))
          simpa [e, Matrix.submatrix_apply, Matrix.diagonal_apply] using h
    · exact Or.inr (Or.inl ⟨s, r, e₃, γ, Nat.pos_of_ne_zero hs, Nat.pos_of_ne_zero hr,
        hγ, hB₃, hW₃⟩)

/-- **Format 1 congruence bridge**: constructs `p`, `M ≻ 0`, and `Φ : (Fin k → ℝ) × (Fin r → ℝ) ≃
(n → ℝ)` reducing `genTrlsObj W B a α` to `format1Obj (diagonal β) (diagonal δ) p α M` under a
Format 1 simultaneous congruence Eq. (9). -/
theorem genTrls_format1_congruence_bridge {n : Type*} [Fintype n] [DecidableEq n]
    {W B : Matrix n n ℝ} (a : n → ℝ) (α : ℝ)
    (hg : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ W *ᵥ x - 2 * (a ⬝ᵥ x) + α)
    {k r : ℕ} {P : Matrix n n ℝ} (hP : IsUnit P) (e : Fin k ⊕ Fin r ≃ n)
    {δ β : Fin k → ℝ}
    (hB_diag : (Pᵀ * B * P).submatrix e e = Matrix.diagonal (Sum.elim δ (fun _ ↦ 0)))
    (hW_diag : (Pᵀ * W * P).submatrix e e = Matrix.diagonal (Sum.elim β (fun _ ↦ 0))) :
    ∃ (p : Fin k → ℝ) (M : Matrix (Fin k ⊕ Fin r) (Fin k ⊕ Fin r) ℝ)
      (Φ : (Fin k → ℝ) × (Fin r → ℝ) ≃ (n → ℝ)),
      M.PosDef ∧
      (∀ u : Fin k → ℝ, 0 ≤ u ⬝ᵥ (Matrix.diagonal β) *ᵥ u - 2 * (p ⬝ᵥ u) + α) ∧
      (∀ u v, genTrlsObj W B a α (Φ (u, v)) =
        format1Obj (Matrix.diagonal β) (Matrix.diagonal δ) p α M u v) ∧
      probOptVal (Function.uncurry (format1Obj (Matrix.diagonal β) (Matrix.diagonal δ) p α M)) =
        probOptVal (genTrlsObj W B a α) ∧
      (IsProbAttained
          (Function.uncurry (format1Obj (Matrix.diagonal β) (Matrix.diagonal δ) p α M)) ↔
        IsProbAttained (genTrlsObj W B a α)) := by
  let A₁ : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal β
  let D₁ : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal δ
  let M : Matrix (Fin k ⊕ Fin r) (Fin k ⊕ Fin r) ℝ := (Pᵀ * P).submatrix e e
  have hM : M.PosDef := posDef_transpose_mul_self_submatrix hP e
  let abar : Fin k ⊕ Fin r → ℝ := (Pᵀ *ᵥ a) ∘ e
  let p : Fin k → ℝ := fun i ↦ abar (Sum.inl i)
  have hq : ∀ j : Fin r, abar (Sum.inr j) = 0 := fun j ↦
    eq_zero_of_diagonal_submatrix_range hg e hW_diag (i := Sum.inr j) rfl
  let Φ : (Fin k → ℝ) × (Fin r → ℝ) ≃ (n → ℝ) :=
    ((Equiv.sumArrowEquivProdArrow (Fin k) (Fin r) ℝ).symm).trans (linearChangeEquiv P hP e)
  have hobj : ∀ (u : Fin k → ℝ) (v : Fin r → ℝ),
      genTrlsObj W B a α (Φ (u, v)) = format1Obj A₁ D₁ p α M u v := by
    intro u v
    have hΦ : Φ (u, v) = P *ᵥ ((Sum.elim u v) ∘ e.symm) := rfl
    rw [genTrlsObj_def, format1Obj_def, hΦ]
    have hden : (P *ᵥ ((Sum.elim u v) ∘ e.symm)) ⬝ᵥ (P *ᵥ ((Sum.elim u v) ∘ e.symm)) =
        (Sum.elim u v) ⬝ᵥ M *ᵥ (Sum.elim u v) := by
      have h1 := quad_mulVec_congr P (1 : Matrix n n ℝ) ((Sum.elim u v) ∘ e.symm)
      simp only [Matrix.one_mulVec, Matrix.mul_one] at h1
      exact h1.trans (quad_submatrix_equiv e (Pᵀ * P) (Sum.elim u v))
    have hpen : (P *ᵥ ((Sum.elim u v) ∘ e.symm)) ⬝ᵥ B *ᵥ (P *ᵥ ((Sum.elim u v) ∘ e.symm)) =
        u ⬝ᵥ D₁ *ᵥ u := by
      rw [quad_mulVec_congr, quad_submatrix_equiv, hB_diag, diagonal_sumElim_quad,
        diagonal_zero_quad, add_zero]
    have hnum : (P *ᵥ ((Sum.elim u v) ∘ e.symm)) ⬝ᵥ W *ᵥ (P *ᵥ ((Sum.elim u v) ∘ e.symm)) -
        2 * (a ⬝ᵥ (P *ᵥ ((Sum.elim u v) ∘ e.symm))) + α =
        u ⬝ᵥ A₁ *ᵥ u - 2 * (p ⬝ᵥ u) + α := by
      rw [quad_linear_change_of_submatrix_diagonal e hW_diag (Sum.elim u v),
        diagonal_sumElim_quad, diagonal_zero_quad, add_zero]
      have habar : (Pᵀ *ᵥ a) ∘ e = Sum.elim p (fun j ↦ abar (Sum.inr j)) := by
        ext (i | j) <;> rfl
      rw [habar, sumElim_dotProduct_sumElim]
      simp [dotProduct, hq, A₁]
    rw [hden, hpen, hnum]
  have hnum_nonneg : ∀ u : Fin k → ℝ, 0 ≤ u ⬝ᵥ A₁ *ᵥ u - 2 * (p ⬝ᵥ u) + α := by
    intro u
    have h := hg (Φ (u, 0))
    have hΦ : Φ (u, 0) = P *ᵥ ((Sum.elim u (0 : Fin r → ℝ)) ∘ e.symm) := rfl
    rw [hΦ, quad_linear_change_of_submatrix_diagonal e hW_diag (Sum.elim u (0 : Fin r → ℝ)),
      diagonal_sumElim_quad, diagonal_zero_quad, add_zero] at h
    have habar : (Pᵀ *ᵥ a) ∘ e = Sum.elim p (fun j ↦ abar (Sum.inr j)) := by
      ext (i | j) <;> rfl
    rw [habar, sumElim_dotProduct_sumElim] at h
    simpa [dotProduct, hq] using h
  have hcomp : genTrlsObj W B a α ∘ Φ = Function.uncurry (format1Obj A₁ D₁ p α M) := by
    ext ⟨u, v⟩; exact hobj u v
  refine ⟨p, M, Φ, hM, hnum_nonneg, hobj, ?_, ?_⟩
  · rw [← hcomp]; exact probOptVal_comp_equiv (genTrlsObj W B a α) Φ
  · rw [← hcomp]; exact isProbAttained_comp_equiv (genTrlsObj W B a α) Φ

/-- **Format 3 congruence bridge**: constructs `p`, `q`, `M ≻ 0`, and
`Φ : (Fin k → ℝ) × (Fin s → ℝ) × (Fin r → ℝ) ≃ (n → ℝ)` reducing `genTrlsObj W B a α` to
`format3Obj (diagonal β) (diagonal δ) (diagonal γ) p q α M` under a Format 3 congruence
Eq. (10). -/
theorem genTrls_format3_congruence_bridge {n : Type*} [Fintype n] [DecidableEq n]
    {W B : Matrix n n ℝ} (a : n → ℝ) (α : ℝ)
    (hg : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ W *ᵥ x - 2 * (a ⬝ᵥ x) + α)
    {k s r : ℕ} {P : Matrix n n ℝ} (hP : IsUnit P) (e : Fin k ⊕ Fin s ⊕ Fin r ≃ n)
    {δ β : Fin k → ℝ} {γ : Fin s → ℝ}
    (hB_diag : (Pᵀ * B * P).submatrix e e =
      Matrix.diagonal (Sum.elim δ (Sum.elim (fun _ ↦ 0) (fun _ ↦ 0))))
    (hW_diag : (Pᵀ * W * P).submatrix e e =
      Matrix.diagonal (Sum.elim β (Sum.elim γ (fun _ ↦ 0)))) :
    ∃ (p : Fin k → ℝ) (q : Fin s → ℝ)
      (M : Matrix (Fin k ⊕ Fin s ⊕ Fin r) (Fin k ⊕ Fin s ⊕ Fin r) ℝ)
      (Φ : (Fin k → ℝ) × (Fin s → ℝ) × (Fin r → ℝ) ≃ (n → ℝ)),
      M.PosDef ∧
      (∀ (u : Fin k → ℝ) (v : Fin s → ℝ),
        0 ≤ u ⬝ᵥ (Matrix.diagonal β) *ᵥ u - 2 * (p ⬝ᵥ u) +
          v ⬝ᵥ (Matrix.diagonal γ) *ᵥ v - 2 * (q ⬝ᵥ v) + α) ∧
      (∀ u v ω, genTrlsObj W B a α (Φ (u, v, ω)) =
        format3Obj (Matrix.diagonal β) (Matrix.diagonal δ) (Matrix.diagonal γ) p q α M u v ω) ∧
      probOptVal (fun z : (Fin k → ℝ) × (Fin s → ℝ) × (Fin r → ℝ) ↦
        format3Obj (Matrix.diagonal β) (Matrix.diagonal δ) (Matrix.diagonal γ)
          p q α M z.1 z.2.1 z.2.2) = probOptVal (genTrlsObj W B a α) ∧
      (IsProbAttained (fun z : (Fin k → ℝ) × (Fin s → ℝ) × (Fin r → ℝ) ↦
        format3Obj (Matrix.diagonal β) (Matrix.diagonal δ) (Matrix.diagonal γ)
          p q α M z.1 z.2.1 z.2.2) ↔ IsProbAttained (genTrlsObj W B a α)) := by
  let A₁ : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal β
  let D₁ : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal δ
  let W₃ : Matrix (Fin s) (Fin s) ℝ := Matrix.diagonal γ
  let M : Matrix (Fin k ⊕ Fin s ⊕ Fin r) (Fin k ⊕ Fin s ⊕ Fin r) ℝ := (Pᵀ * P).submatrix e e
  have hM : M.PosDef := posDef_transpose_mul_self_submatrix hP e
  let abar : Fin k ⊕ Fin s ⊕ Fin r → ℝ := (Pᵀ *ᵥ a) ∘ e
  let p : Fin k → ℝ := fun i ↦ abar (Sum.inl i)
  let q : Fin s → ℝ := fun j ↦ abar (Sum.inr (Sum.inl j))
  have hd : ∀ l : Fin r, abar (Sum.inr (Sum.inr l)) = 0 := fun l ↦
    eq_zero_of_diagonal_submatrix_range hg e hW_diag (i := Sum.inr (Sum.inr l)) rfl
  let Φ : (Fin k → ℝ) × (Fin s → ℝ) × (Fin r → ℝ) ≃ (n → ℝ) :=
    ((Equiv.refl (Fin k → ℝ)).prodCongr
        (Equiv.sumArrowEquivProdArrow (Fin s) (Fin r) ℝ).symm).trans
      (((Equiv.sumArrowEquivProdArrow (Fin k) (Fin s ⊕ Fin r) ℝ).symm).trans
        (linearChangeEquiv P hP e))
  have hobj : ∀ u v ω, genTrlsObj W B a α (Φ (u, v, ω)) = format3Obj A₁ D₁ W₃ p q α M u v ω := by
    intro u v ω
    have hΦ : Φ (u, v, ω) = P *ᵥ ((Sum.elim u (Sum.elim v ω)) ∘ e.symm) := rfl
    rw [genTrlsObj_def, format3Obj_def, hΦ]
    have hden :
        (P *ᵥ ((Sum.elim u (Sum.elim v ω)) ∘ e.symm)) ⬝ᵥ
          (P *ᵥ ((Sum.elim u (Sum.elim v ω)) ∘ e.symm)) =
        (Sum.elim u (Sum.elim v ω)) ⬝ᵥ M *ᵥ (Sum.elim u (Sum.elim v ω)) := by
      have h1 := quad_mulVec_congr P (1 : Matrix n n ℝ) ((Sum.elim u (Sum.elim v ω)) ∘ e.symm)
      simp only [Matrix.one_mulVec, Matrix.mul_one] at h1
      exact h1.trans (quad_submatrix_equiv e (Pᵀ * P) (Sum.elim u (Sum.elim v ω)))
    have hpen :
        (P *ᵥ ((Sum.elim u (Sum.elim v ω)) ∘ e.symm)) ⬝ᵥ B *ᵥ
          (P *ᵥ ((Sum.elim u (Sum.elim v ω)) ∘ e.symm)) = u ⬝ᵥ D₁ *ᵥ u := by
      rw [quad_mulVec_congr, quad_submatrix_equiv, hB_diag, diagonal_sumElim_quad,
        diagonal_sumElim_quad, diagonal_zero_quad, diagonal_zero_quad, add_zero, add_zero]
    have hnum :
        (P *ᵥ ((Sum.elim u (Sum.elim v ω)) ∘ e.symm)) ⬝ᵥ W *ᵥ
          (P *ᵥ ((Sum.elim u (Sum.elim v ω)) ∘ e.symm)) -
          2 * (a ⬝ᵥ (P *ᵥ ((Sum.elim u (Sum.elim v ω)) ∘ e.symm))) + α =
        u ⬝ᵥ A₁ *ᵥ u - 2 * (p ⬝ᵥ u) + v ⬝ᵥ W₃ *ᵥ v - 2 * (q ⬝ᵥ v) + α := by
      rw [quad_linear_change_of_submatrix_diagonal e hW_diag (Sum.elim u (Sum.elim v ω)),
        diagonal_sumElim_quad, diagonal_sumElim_quad, diagonal_zero_quad, add_zero]
      have habar :
          (Pᵀ *ᵥ a) ∘ e = Sum.elim p (Sum.elim q (fun l ↦ abar (Sum.inr (Sum.inr l)))) := by
        ext (i | j | l) <;> rfl
      rw [habar, sumElim_dotProduct_sumElim, sumElim_dotProduct_sumElim]
      have hd0 : (fun l ↦ abar (Sum.inr (Sum.inr l))) ⬝ᵥ ω = 0 := by simp [dotProduct, hd]
      rw [hd0, add_zero]
      ring
    rw [hden, hpen, hnum]
  have hnum_nonneg : ∀ (u : Fin k → ℝ) (v : Fin s → ℝ),
      0 ≤ u ⬝ᵥ A₁ *ᵥ u - 2 * (p ⬝ᵥ u) + v ⬝ᵥ W₃ *ᵥ v - 2 * (q ⬝ᵥ v) + α := by
    intro u v
    have h := hg (Φ (u, v, 0))
    have hΦ : Φ (u, v, 0) = P *ᵥ ((Sum.elim u (Sum.elim v (0 : Fin r → ℝ))) ∘ e.symm) := rfl
    rw [hΦ, quad_linear_change_of_submatrix_diagonal e hW_diag
        (Sum.elim u (Sum.elim v (0 : Fin r → ℝ))),
      diagonal_sumElim_quad, diagonal_sumElim_quad, diagonal_zero_quad, add_zero] at h
    have habar :
        (Pᵀ *ᵥ a) ∘ e = Sum.elim p (Sum.elim q (fun l ↦ abar (Sum.inr (Sum.inr l)))) := by
      ext (i | j | l) <;> rfl
    rw [habar, sumElim_dotProduct_sumElim, sumElim_dotProduct_sumElim] at h
    have hd0 : (fun l ↦ abar (Sum.inr (Sum.inr l))) ⬝ᵥ (0 : Fin r → ℝ) = 0 := by simp [dotProduct]
    rw [hd0, add_zero] at h
    linarith
  have hcomp : genTrlsObj W B a α ∘ Φ =
      fun z : (Fin k → ℝ) × (Fin s → ℝ) × (Fin r → ℝ) ↦
        format3Obj A₁ D₁ W₃ p q α M z.1 z.2.1 z.2.2 := by
    ext ⟨u, v, ω⟩; exact hobj u v ω
  refine ⟨p, q, M, Φ, hM, hnum_nonneg, hobj, ?_, ?_⟩
  · rw [← hcomp]; exact probOptVal_comp_equiv (genTrlsObj W B a α) Φ
  · rw [← hcomp]; exact isProbAttained_comp_equiv (genTrlsObj W B a α) Φ

/-- **Format 2 congruence bridge**: constructs `p`, `q`, `M ≻ 0`, and
`Φ : (Fin k → ℝ) × (Fin s → ℝ) ≃ (n → ℝ)` reducing `genTrlsObj W B a α` to
`format2Obj (diagonal β) (diagonal δ) (diagonal γ) p q α M` under a Format 2 congruence
Eq. (11). -/
theorem genTrls_format2_congruence_bridge {n : Type*} [Fintype n] [DecidableEq n]
    {W B : Matrix n n ℝ} (a : n → ℝ) (α : ℝ)
    (hg : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ W *ᵥ x - 2 * (a ⬝ᵥ x) + α)
    {k s : ℕ} {P : Matrix n n ℝ} (hP : IsUnit P) (e : Fin k ⊕ Fin s ≃ n)
    {δ β : Fin k → ℝ} {γ : Fin s → ℝ}
    (hB_diag : (Pᵀ * B * P).submatrix e e = Matrix.diagonal (Sum.elim δ (fun _ ↦ 0)))
    (hW_diag : (Pᵀ * W * P).submatrix e e = Matrix.diagonal (Sum.elim β γ)) :
    ∃ (p : Fin k → ℝ) (q : Fin s → ℝ) (M : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℝ)
      (Φ : (Fin k → ℝ) × (Fin s → ℝ) ≃ (n → ℝ)),
      M.PosDef ∧
      (∀ (u : Fin k → ℝ) (v : Fin s → ℝ),
        0 ≤ u ⬝ᵥ (Matrix.diagonal β) *ᵥ u - 2 * (p ⬝ᵥ u) +
          v ⬝ᵥ (Matrix.diagonal γ) *ᵥ v - 2 * (q ⬝ᵥ v) + α) ∧
      (∀ u v, genTrlsObj W B a α (Φ (u, v)) =
        format2Obj (Matrix.diagonal β) (Matrix.diagonal δ) (Matrix.diagonal γ) p q α M u v) ∧
      probOptVal (Function.uncurry
          (format2Obj (Matrix.diagonal β) (Matrix.diagonal δ) (Matrix.diagonal γ) p q α M)) =
        probOptVal (genTrlsObj W B a α) ∧
      (IsProbAttained (Function.uncurry
          (format2Obj (Matrix.diagonal β) (Matrix.diagonal δ) (Matrix.diagonal γ) p q α M)) ↔
        IsProbAttained (genTrlsObj W B a α)) := by
  let A₁ : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal β
  let D₁ : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal δ
  let W₃ : Matrix (Fin s) (Fin s) ℝ := Matrix.diagonal γ
  let M : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℝ := (Pᵀ * P).submatrix e e
  have hM : M.PosDef := posDef_transpose_mul_self_submatrix hP e
  let abar : Fin k ⊕ Fin s → ℝ := (Pᵀ *ᵥ a) ∘ e
  let p : Fin k → ℝ := fun i ↦ abar (Sum.inl i)
  let q : Fin s → ℝ := fun j ↦ abar (Sum.inr j)
  let Φ : (Fin k → ℝ) × (Fin s → ℝ) ≃ (n → ℝ) :=
    ((Equiv.sumArrowEquivProdArrow (Fin k) (Fin s) ℝ).symm).trans (linearChangeEquiv P hP e)
  have hobj : ∀ u v, genTrlsObj W B a α (Φ (u, v)) = format2Obj A₁ D₁ W₃ p q α M u v := by
    intro u v
    have hΦ : Φ (u, v) = P *ᵥ ((Sum.elim u v) ∘ e.symm) := rfl
    rw [genTrlsObj_def, format2Obj_def, hΦ]
    have hden : (P *ᵥ ((Sum.elim u v) ∘ e.symm)) ⬝ᵥ (P *ᵥ ((Sum.elim u v) ∘ e.symm)) =
        (Sum.elim u v) ⬝ᵥ M *ᵥ (Sum.elim u v) := by
      have h1 := quad_mulVec_congr P (1 : Matrix n n ℝ) ((Sum.elim u v) ∘ e.symm)
      simp only [Matrix.one_mulVec, Matrix.mul_one] at h1
      exact h1.trans (quad_submatrix_equiv e (Pᵀ * P) (Sum.elim u v))
    have hpen : (P *ᵥ ((Sum.elim u v) ∘ e.symm)) ⬝ᵥ B *ᵥ (P *ᵥ ((Sum.elim u v) ∘ e.symm)) =
        u ⬝ᵥ D₁ *ᵥ u := by
      rw [quad_mulVec_congr, quad_submatrix_equiv, hB_diag, diagonal_sumElim_quad,
        diagonal_zero_quad, add_zero]
    have hnum : (P *ᵥ ((Sum.elim u v) ∘ e.symm)) ⬝ᵥ W *ᵥ (P *ᵥ ((Sum.elim u v) ∘ e.symm)) -
        2 * (a ⬝ᵥ (P *ᵥ ((Sum.elim u v) ∘ e.symm))) + α =
        u ⬝ᵥ A₁ *ᵥ u - 2 * (p ⬝ᵥ u) + v ⬝ᵥ W₃ *ᵥ v - 2 * (q ⬝ᵥ v) + α := by
      rw [quad_linear_change_of_submatrix_diagonal e hW_diag (Sum.elim u v), diagonal_sumElim_quad]
      have habar : (Pᵀ *ᵥ a) ∘ e = Sum.elim p q := by ext (i | j) <;> rfl
      rw [habar, sumElim_dotProduct_sumElim]
      ring
    rw [hden, hpen, hnum]
  have hnum_nonneg : ∀ (u : Fin k → ℝ) (v : Fin s → ℝ),
      0 ≤ u ⬝ᵥ A₁ *ᵥ u - 2 * (p ⬝ᵥ u) + v ⬝ᵥ W₃ *ᵥ v - 2 * (q ⬝ᵥ v) + α := by
    intro u v
    have h := hg (Φ (u, v))
    have hΦ : Φ (u, v) = P *ᵥ ((Sum.elim u v) ∘ e.symm) := rfl
    rw [hΦ, quad_linear_change_of_submatrix_diagonal e hW_diag (Sum.elim u v),
      diagonal_sumElim_quad] at h
    have habar : (Pᵀ *ᵥ a) ∘ e = Sum.elim p q := by ext (i | j) <;> rfl
    rw [habar, sumElim_dotProduct_sumElim] at h
    linarith
  have hcomp : genTrlsObj W B a α ∘ Φ = Function.uncurry (format2Obj A₁ D₁ W₃ p q α M) := by
    ext ⟨u, v⟩; exact hobj u v
  refine ⟨p, q, M, Φ, hM, hnum_nonneg, hobj, ?_, ?_⟩
  · rw [← hcomp]; exact probOptVal_comp_equiv (genTrlsObj W B a α) Φ
  · rw [← hcomp]; exact isProbAttained_comp_equiv (genTrlsObj W B a α) Φ

/-- **Simultaneous congruence reduction of `(P)`** (Section 2, lines 276–315):
under the invertible linear change of variables `x = P *ᵥ y`, problem `(P)` (`genTrlsObj W B a α`)
transforms via an explicit bijection `Φ` preserving `probOptVal` and `IsProbAttained` into one
of the three reduced problems Eq. (20) (`format1Obj`), Eq. (21) (`format3Obj`), or
Eq. (22) (`format2Obj`), with diagonal `A₁ = diagonal β`, `D₁ = diagonal δ`, and
`W₃ = diagonal γ` (in Formats 2 and 3), `D₁.PosDef`, `A₁.PosSemidef`, `M.PosDef`, `W₃.PosDef`,
and global nonnegativity of the reduced numerator. -/
theorem genTrls_congruence_reduction {n : Type*} [Fintype n] [DecidableEq n]
    {B W : Matrix n n ℝ} (hB : B.PosSemidef) (hW : W.PosSemidef) (hB_sing : ¬ IsUnit B)
    (a : n → ℝ) (α : ℝ)
    (hg : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ W *ᵥ x - 2 * (a ⬝ᵥ x) + α) :
    ∃ (k : ℕ) (δ β : Fin k → ℝ) (A₁ D₁ : Matrix (Fin k) (Fin k) ℝ),
      k < Fintype.card n ∧ (∀ i, 0 < δ i) ∧ (∀ i, 0 ≤ β i) ∧
        A₁ = Matrix.diagonal β ∧ D₁ = Matrix.diagonal δ ∧ A₁.PosSemidef ∧ D₁.PosDef ∧
        ((∃ (r : ℕ) (p : Fin k → ℝ)
            (M : Matrix (Fin k ⊕ Fin r) (Fin k ⊕ Fin r) ℝ)
            (Φ : (Fin k → ℝ) × (Fin r → ℝ) ≃ (n → ℝ)),
            0 < r ∧ M.PosDef ∧
            (∀ u : Fin k → ℝ, 0 ≤ u ⬝ᵥ A₁ *ᵥ u - 2 * (p ⬝ᵥ u) + α) ∧
            (∀ u v, genTrlsObj W B a α (Φ (u, v)) = format1Obj A₁ D₁ p α M u v) ∧
            probOptVal (Function.uncurry (format1Obj A₁ D₁ p α M)) =
              probOptVal (genTrlsObj W B a α) ∧
            (IsProbAttained (Function.uncurry (format1Obj A₁ D₁ p α M)) ↔
              IsProbAttained (genTrlsObj W B a α))) ∨
         (∃ (s r : ℕ) (γ : Fin s → ℝ) (W₃ : Matrix (Fin s) (Fin s) ℝ)
            (p : Fin k → ℝ) (q : Fin s → ℝ)
            (M : Matrix (Fin k ⊕ Fin s ⊕ Fin r) (Fin k ⊕ Fin s ⊕ Fin r) ℝ)
            (Φ : (Fin k → ℝ) × (Fin s → ℝ) × (Fin r → ℝ) ≃ (n → ℝ)),
            0 < s ∧ 0 < r ∧ (∀ j, 0 < γ j) ∧
            W₃ = Matrix.diagonal γ ∧ W₃.PosDef ∧ M.PosDef ∧
            (∀ (u : Fin k → ℝ) (v : Fin s → ℝ),
              0 ≤ u ⬝ᵥ A₁ *ᵥ u - 2 * (p ⬝ᵥ u) + v ⬝ᵥ W₃ *ᵥ v - 2 * (q ⬝ᵥ v) + α) ∧
            (∀ u v ω, genTrlsObj W B a α (Φ (u, v, ω)) = format3Obj A₁ D₁ W₃ p q α M u v ω) ∧
            probOptVal (fun z : (Fin k → ℝ) × (Fin s → ℝ) × (Fin r → ℝ) ↦
              format3Obj A₁ D₁ W₃ p q α M z.1 z.2.1 z.2.2) =
              probOptVal (genTrlsObj W B a α) ∧
            (IsProbAttained (fun z : (Fin k → ℝ) × (Fin s → ℝ) × (Fin r → ℝ) ↦
              format3Obj A₁ D₁ W₃ p q α M z.1 z.2.1 z.2.2) ↔
              IsProbAttained (genTrlsObj W B a α))) ∨
         (∃ (s : ℕ) (γ : Fin s → ℝ) (W₃ : Matrix (Fin s) (Fin s) ℝ)
            (p : Fin k → ℝ) (q : Fin s → ℝ)
            (M : Matrix (Fin k ⊕ Fin s) (Fin k ⊕ Fin s) ℝ)
            (Φ : (Fin k → ℝ) × (Fin s → ℝ) ≃ (n → ℝ)),
            0 < s ∧ (∀ j, 0 < γ j) ∧
            W₃ = Matrix.diagonal γ ∧ W₃.PosDef ∧ M.PosDef ∧
            (∀ (u : Fin k → ℝ) (v : Fin s → ℝ),
              0 ≤ u ⬝ᵥ A₁ *ᵥ u - 2 * (p ⬝ᵥ u) + v ⬝ᵥ W₃ *ᵥ v - 2 * (q ⬝ᵥ v) + α) ∧
            (∀ u v, genTrlsObj W B a α (Φ (u, v)) = format2Obj A₁ D₁ W₃ p q α M u v) ∧
            probOptVal (Function.uncurry (format2Obj A₁ D₁ W₃ p q α M)) =
              probOptVal (genTrlsObj W B a α) ∧
            (IsProbAttained (Function.uncurry (format2Obj A₁ D₁ W₃ p q α M)) ↔
              IsProbAttained (genTrlsObj W B a α)))) := by
  obtain ⟨k, P, δ, β, hk, hP, hδ, hβ, hcases⟩ :=
    lemma1_simultaneous_congruence_formats hB hW hB_sing
  refine ⟨k, δ, β, Matrix.diagonal β, Matrix.diagonal δ, hk, hδ, hβ, rfl, rfl,
    Matrix.posSemidef_diagonal_iff.mpr hβ, Matrix.posDef_diagonal_iff.mpr hδ, ?_⟩
  rcases hcases with ⟨r, e, hr, hB_diag, hW_diag⟩ |
    ⟨s, r, e, γ, hs, hr, hγ, hB_diag, hW_diag⟩ |
    ⟨s, e, γ, hs, hγ, hB_diag, hW_diag⟩
  · obtain ⟨p, M, Φ, hM, hnum, hobj, hopt, hatt⟩ :=
      genTrls_format1_congruence_bridge a α hg hP e hB_diag hW_diag
    exact Or.inl ⟨r, p, M, Φ, hr, hM, hnum, hobj, hopt, hatt⟩
  · obtain ⟨p, q, M, Φ, hM, hnum, hobj, hopt, hatt⟩ :=
      genTrls_format3_congruence_bridge a α hg hP e hB_diag hW_diag
    exact Or.inr (Or.inl ⟨s, r, γ, Matrix.diagonal γ, p, q, M, Φ, hs, hr, hγ, rfl,
      Matrix.posDef_diagonal_iff.mpr hγ, hM, hnum, hobj, hopt, hatt⟩)
  · obtain ⟨p, q, M, Φ, hM, hnum, hobj, hopt, hatt⟩ :=
      genTrls_format2_congruence_bridge a α hg hP e hB_diag hW_diag
    exact Or.inr (Or.inr ⟨s, γ, Matrix.diagonal γ, p, q, M, Φ, hs, hγ, rfl,
      Matrix.posDef_diagonal_iff.mpr hγ, hM, hnum, hobj, hopt, hatt⟩)

end SectionOneAndTwo

end Papers.arxiv_2610_22880
