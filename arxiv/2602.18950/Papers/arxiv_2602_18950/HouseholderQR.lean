module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Maly, Korbinian Neuner, Samarth
   Vadia, "Efficient computation of the singular value decomposition with linear photonic
   circuits", arXiv:2602.18950 (v2), https://arxiv.org/abs/2602.18950. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder

/-!
# Constructive Householder QR Decomposition

This module formalizes the block-diagonal trailing Householder reflections and the constructive
Householder QR decomposition (Algorithm 2) of Maly, Neuner, and Vadia (`arXiv:2602.18950v2`)
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_18950.embedTrailingBlock`: block-diagonal trailing embedding
  `diag(I_k, M)` into `Matrix (Fin m) (Fin m) ℝ`, with orthogonality, transpose, multiplication,
  and leading-row/column preservation lemmas.
* `Papers.arxiv_2602_18950.householderSubVec`, `Papers.arxiv_2602_18950.householderPaperSub`:
  the Householder reflection `U_{a - ‖a‖₂ e_1}`, proving unconditional compression
  `U_{a - ‖a‖₂ e_1} a = ‖a‖₂ e_1` and zero-coordinate axis invariance.
* `Papers.arxiv_2602_18950.algQRDecomposition`: constructive Householder QR decomposition,
  proving orthogonality `Q ∈ O(m)`, upper trapezoidality of `R`, nonnegativity of main-diagonal
  entries of `R`, exact reconstruction `Q * R = A`, and coordinate-subspace block invariance
  (`algQRDecomposition_zero_outside_support`).

## Source correspondence

* `main.tex` (`arXiv:2602.18950v2`), Appendix B, Algorithm 2 (lines 808–835) and Section 2.2
  (lines 438–453): `embedTrailingBlock`, `householderSubVec`, `householderPaperSub`,
  `algHouseholderMat`, `algQRState`, `algQRDecomposition`,
  `algQRDecomposition_Q_mem_orthogonalGroup`, `algQRDecomposition_R_isUpperTrapezoidal`,
  `algQRDecomposition_R_diag_nonneg`, `algQRDecomposition_mul`,
  `algQRDecomposition_zero_outside_support`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2602_18950

/-! ### 1. Block-diagonal trailing embeddings -/

/-- Block-diagonal embedding `[[I_{k × k}, 0], [0, M]]` of a `(m - k) × (m - k)` matrix `M` into
`Matrix (Fin m) (Fin m) ℝ`. -/
def embedTrailingBlock (m k : ℕ) (M : Matrix (Fin (m - k)) (Fin (m - k)) ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun (i j : Fin m) ↦
    if hi : k ≤ (i : ℕ) then
      if hj : k ≤ (j : ℕ) then
        M ⟨(i : ℕ) - k, Nat.sub_lt_left_of_lt_add hi (by omega)⟩
          ⟨(j : ℕ) - k, Nat.sub_lt_left_of_lt_add hj (by omega)⟩
      else 0
    else if (i : ℕ) = (j : ℕ) then 1 else 0

/-- Definitional formula for `embedTrailingBlock`. -/
theorem embedTrailingBlock_def (m k : ℕ) (M : Matrix (Fin (m - k)) (Fin (m - k)) ℝ) :
    embedTrailingBlock m k M =
      Matrix.of fun (i j : Fin m) ↦
        if hi : k ≤ (i : ℕ) then
          if hj : k ≤ (j : ℕ) then
            M ⟨(i : ℕ) - k, Nat.sub_lt_left_of_lt_add hi (by omega)⟩
              ⟨(j : ℕ) - k, Nat.sub_lt_left_of_lt_add hj (by omega)⟩
          else 0
        else if (i : ℕ) = (j : ℕ) then 1 else 0 := by rfl

@[simp]
theorem embedTrailingBlock_apply_lt_left {m k : ℕ} (M : Matrix (Fin (m - k)) (Fin (m - k)) ℝ)
    {i : Fin m} (hi : (i : ℕ) < k) (j : Fin m) :
    embedTrailingBlock m k M i j = if (i : ℕ) = (j : ℕ) then 1 else 0 := by
  simp [embedTrailingBlock, Nat.not_le.mpr hi]

@[simp]
theorem embedTrailingBlock_apply_lt_right {m k : ℕ} (M : Matrix (Fin (m - k)) (Fin (m - k)) ℝ)
    (i : Fin m) {j : Fin m} (hj : (j : ℕ) < k) :
    embedTrailingBlock m k M i j = if (i : ℕ) = (j : ℕ) then 1 else 0 := by
  simp only [embedTrailingBlock, Matrix.of_apply]
  by_cases hi : k ≤ (i : ℕ)
  · have hne : (i : ℕ) ≠ (j : ℕ) := by omega
    simp [hi, Nat.not_le.mpr hj, hne]
  · simp [hi]

@[simp]
theorem embedTrailingBlock_apply_ge {m k : ℕ} (M : Matrix (Fin (m - k)) (Fin (m - k)) ℝ)
    {i j : Fin m} (hi : k ≤ (i : ℕ)) (hj : k ≤ (j : ℕ)) :
    embedTrailingBlock m k M i j =
      M ⟨(i : ℕ) - k, Nat.sub_lt_left_of_lt_add hi (by omega)⟩
        ⟨(j : ℕ) - k, Nat.sub_lt_left_of_lt_add hj (by omega)⟩ := by
  simp [embedTrailingBlock, hi, hj]

@[simp]
theorem embedTrailingBlock_one (m k : ℕ) :
    embedTrailingBlock m k 1 = 1 := by
  ext i j
  by_cases hi : k ≤ (i : ℕ)
  · by_cases hj : k ≤ (j : ℕ)
    · rw [embedTrailingBlock_apply_ge 1 hi hj, Matrix.one_apply, Matrix.one_apply]
      by_cases heq : (i : ℕ) = (j : ℕ)
      · have hij_eq : i = j := Fin.ext heq
        simp [hij_eq]
      · have hij_ne : i ≠ j := fun h ↦ heq (congrArg Fin.val h)
        have hsub : (⟨(i : ℕ) - k, Nat.sub_lt_left_of_lt_add hi (by omega)⟩ : Fin (m - k)) ≠
            ⟨(j : ℕ) - k, Nat.sub_lt_left_of_lt_add hj (by omega)⟩ := by
          intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
        simp [hij_ne, hsub]
    · rw [embedTrailingBlock_apply_lt_right 1 i (Nat.lt_of_not_ge hj), Matrix.one_apply]
      simp [Fin.ext_iff]
  · rw [embedTrailingBlock_apply_lt_left 1 (Nat.lt_of_not_ge hi) j, Matrix.one_apply]
    simp [Fin.ext_iff]

@[simp]
theorem embedTrailingBlock_transpose (m k : ℕ) (M : Matrix (Fin (m - k)) (Fin (m - k)) ℝ) :
    (embedTrailingBlock m k M)ᵀ = embedTrailingBlock m k Mᵀ := by
  ext i j
  rw [Matrix.transpose_apply]
  by_cases hi : k ≤ (i : ℕ) <;> by_cases hj : k ≤ (j : ℕ)
  · simp [hi, hj]
  · rw [embedTrailingBlock_apply_lt_left M (Nat.lt_of_not_ge hj) i,
      embedTrailingBlock_apply_lt_right Mᵀ i (Nat.lt_of_not_ge hj)]
    simp [eq_comm]
  · rw [embedTrailingBlock_apply_lt_right M j (Nat.lt_of_not_ge hi),
      embedTrailingBlock_apply_lt_left Mᵀ (Nat.lt_of_not_ge hi) j]
    simp [eq_comm]
  · rw [embedTrailingBlock_apply_lt_left M (Nat.lt_of_not_ge hj) i,
      embedTrailingBlock_apply_lt_left Mᵀ (Nat.lt_of_not_ge hi) j]
    simp [eq_comm]

private lemma sum_fin_trailing {m k : ℕ} (f : Fin m → ℝ)
    (hf : ∀ l : Fin m, (l : ℕ) < k → f l = 0) :
    ∑ l : Fin m, f l = ∑ t : Fin (m - k), f ⟨k + t, by omega⟩ := by
  have hsub : ∑ l : Fin m, f l =
      ∑ l ∈ Finset.univ.filter (fun l : Fin m ↦ k ≤ (l : ℕ)), f l := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun l _ hl ↦ ?_
    rw [Finset.mem_filter] at hl
    exact hf l (Nat.lt_of_not_ge fun hle ↦ hl ⟨Finset.mem_univ l, hle⟩)
  rw [hsub]
  symm
  refine Finset.sum_bij (fun (t : Fin (m - k)) _ ↦ (⟨k + t, by omega⟩ : Fin m))
    (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
    (fun a _ b _ hab ↦ by apply Fin.ext; have := congrArg Fin.val hab; dsimp at this; omega)
    (fun l hl ↦ by
      have hkl : k ≤ (l : ℕ) := (Finset.mem_filter.mp hl).2
      exact ⟨⟨(l : ℕ) - k, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
    (fun _ _ ↦ rfl)

@[simp]
theorem embedTrailingBlock_mul (m k : ℕ)
    (M N : Matrix (Fin (m - k)) (Fin (m - k)) ℝ) :
    embedTrailingBlock m k M * embedTrailingBlock m k N = embedTrailingBlock m k (M * N) := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : k ≤ (i : ℕ)
  · by_cases hj : k ≤ (j : ℕ)
    · rw [embedTrailingBlock_apply_ge (M * N) hi hj, Matrix.mul_apply,
        sum_fin_trailing _ fun l hl ↦ by
          rw [embedTrailingBlock_apply_lt_right M i hl]
          have hne : (i : ℕ) ≠ (l : ℕ) := by omega
          simp [hne]]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hkt : k ≤ (⟨k + t, by omega⟩ : Fin m).1 := by dsimp; omega
      rw [embedTrailingBlock_apply_ge M hi hkt, embedTrailingBlock_apply_ge N hkt hj]
      congr 2 <;> apply Fin.ext <;> dsimp <;> omega
    · rw [embedTrailingBlock_apply_lt_right (M * N) i (Nat.lt_of_not_ge hj)]
      have hne : (i : ℕ) ≠ (j : ℕ) := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      by_cases hl : k ≤ (l : ℕ)
      · rw [embedTrailingBlock_apply_lt_right N l (Nat.lt_of_not_ge hj)]
        have hln : (l : ℕ) ≠ (j : ℕ) := by omega
        simp [hln]
      · rw [embedTrailingBlock_apply_lt_right M i (Nat.lt_of_not_ge hl)]
        have hin : (i : ℕ) ≠ (l : ℕ) := by omega
        simp [hin]
  · rw [embedTrailingBlock_apply_lt_left (M * N) (Nat.lt_of_not_ge hi) j,
      Finset.sum_eq_single i]
    · rw [embedTrailingBlock_apply_lt_left M (Nat.lt_of_not_ge hi) i,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_mul,
        embedTrailingBlock_apply_lt_left N (Nat.lt_of_not_ge hi) j]
    · intro l _ hli
      rw [embedTrailingBlock_apply_lt_left M (Nat.lt_of_not_ge hi) l]
      have hne : (i : ℕ) ≠ (l : ℕ) := fun h ↦ hli (Fin.ext h.symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ i) h

/-- Block-diagonal trailing embedding preserves membership in `Matrix.orthogonalGroup`. -/
theorem embedTrailingBlock_mem_orthogonalGroup {m k : ℕ}
    {M : Matrix (Fin (m - k)) (Fin (m - k)) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin (m - k)) ℝ) :
    embedTrailingBlock m k M ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, embedTrailingBlock_transpose,
    embedTrailingBlock_mul]
  have hMtM : Mᵀ * M = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hM
  rw [hMtM, embedTrailingBlock_one]

/-- Left multiplication by `embedTrailingBlock m k M` leaves rows `< k` unchanged. -/
theorem embedTrailingBlock_mul_apply_lt {m n k : ℕ}
    (M : Matrix (Fin (m - k)) (Fin (m - k)) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    {i : Fin m} (hi : (i : ℕ) < k) (j : Fin n) :
    (embedTrailingBlock m k M * A) i j = A i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp [embedTrailingBlock_apply_lt_left M hi i]
  · intro l _ hli
    have hne : (i : ℕ) ≠ (l : ℕ) := fun h ↦ hli (Fin.ext h.symm)
    simp [embedTrailingBlock_apply_lt_left M hi l, hne]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Right multiplication by `embedTrailingBlock n k M` leaves columns `< k` unchanged. -/
theorem mul_embedTrailingBlock_apply_lt {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (M : Matrix (Fin (n - k)) (Fin (n - k)) ℝ)
    (i : Fin m) {j : Fin n} (hj : (j : ℕ) < k) :
    (A * embedTrailingBlock n k M) i j = A i j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · simp [embedTrailingBlock_apply_lt_right M j hj]
  · intro l _ hlj
    have hne : (l : ℕ) ≠ (j : ℕ) := fun h ↦ hlj (Fin.ext h)
    simp [embedTrailingBlock_apply_lt_right M l hj, hne]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- Left multiplication by `embedTrailingBlock m k M` applies `M` to trailing rows `≥ k`. -/
theorem embedTrailingBlock_mul_apply_ge {m n k : ℕ}
    (M : Matrix (Fin (m - k)) (Fin (m - k)) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    {i : Fin m} (hi : k ≤ (i : ℕ)) (j : Fin n) :
    (embedTrailingBlock m k M * A) i j =
      (M *ᵥ fun t : Fin (m - k) ↦ A ⟨k + t, by omega⟩ j)
        ⟨(i : ℕ) - k, Nat.sub_lt_left_of_lt_add hi (by omega)⟩ := by
  rw [Matrix.mul_apply, Matrix.mulVec, dotProduct,
    sum_fin_trailing _ fun l hl ↦ by
      rw [embedTrailingBlock_apply_lt_right M i hl]
      have hne : (i : ℕ) ≠ (l : ℕ) := by omega
      simp [hne]]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hkt : k ≤ (⟨k + t, by omega⟩ : Fin m).1 := by dsimp; omega
  rw [embedTrailingBlock_apply_ge M hi hkt]
  congr 2
  apply Fin.ext; dsimp; omega

/-! ### 2. Householder reflection `U_{a - ‖a‖₂ e_1}` -/

/-- Householder reflection vector `a - ‖a‖₂ e_1` in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def householderSubVec {d : ℕ} (hd : 0 < d) (a : Fin d → ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 a - ‖WithLp.toLp 2 a‖ • EuclideanSpace.single ⟨0, hd⟩ 1

/-- Definitional formula for `householderSubVec`. -/
theorem householderSubVec_def {d : ℕ} (hd : 0 < d) (a : Fin d → ℝ) :
    householderSubVec hd a =
      WithLp.toLp 2 a - ‖WithLp.toLp 2 a‖ • EuclideanSpace.single ⟨0, hd⟩ 1 := by rfl

/-- Householder reflection matrix `U_{a - ‖a‖₂ e_1} = I - (2 / ‖v‖₂²) v vᵀ` (`= I` when `v = 0`),
constructed via canonical `Matrix.householder`. -/
noncomputable def householderPaperSub {d : ℕ} (hd : 0 < d) (a : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.householder (householderSubVec hd a)

/-- Definitional formula for `householderPaperSub`. -/
theorem householderPaperSub_def {d : ℕ} (hd : 0 < d) (a : Fin d → ℝ) :
    householderPaperSub hd a = Matrix.householder (householderSubVec hd a) := by rfl

@[simp]
theorem householderPaperSub_transpose {d : ℕ} (hd : 0 < d) (a : Fin d → ℝ) :
    (householderPaperSub hd a)ᵀ = householderPaperSub hd a := by
  simpa [householderPaperSub] using Matrix.conjTranspose_householder (householderSubVec hd a)

@[simp]
theorem householderPaperSub_mul_self {d : ℕ} (hd : 0 < d) (a : Fin d → ℝ) :
    householderPaperSub hd a * householderPaperSub hd a = 1 :=
  Matrix.householder_mul_self (householderSubVec hd a)

/-- Membership of `householderPaperSub hd a` in `Matrix.orthogonalGroup`. -/
theorem householderPaperSub_mem_orthogonalGroup {d : ℕ} (hd : 0 < d) (a : Fin d → ℝ) :
    householderPaperSub hd a ∈ Matrix.orthogonalGroup (Fin d) ℝ :=
  Matrix.householder_mem_unitaryGroup (householderSubVec hd a)

/-- Over `ℝ`, `U_{a - ‖a‖₂ e_1}` maps **every** vector `a : Fin d → ℝ` (`0 < d`) to
`‖a‖₂ • e_0` unconditionally. -/
@[simp]
theorem householderPaperSub_mulVec_self {d : ℕ} (hd : 0 < d) (a : Fin d → ℝ) :
    householderPaperSub hd a *ᵥ a = ‖WithLp.toLp 2 a‖ • Pi.single ⟨0, hd⟩ 1 := by
  set aL : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 a
  set e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  set v : EuclideanSpace ℝ (Fin d) := householderSubVec hd a
  by_cases hv : v = 0
  · have haL : aL = ‖aL‖ • e₀ := sub_eq_zero.mp hv
    have hH : householderPaperSub hd a = 1 := by simp [householderPaperSub, v, hv]
    rw [hH, Matrix.one_mulVec]
    exact congrArg WithLp.ofLp haL
  · have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    have hinner_e₀ : @inner ℝ _ _ aL e₀ = a ⟨0, hd⟩ := by
      rw [PiLp.inner_apply, Finset.sum_eq_single ⟨0, hd⟩]
      · simp [e₀, aL]
      · intro j _ hj; simp [e₀, hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hv_sq : ‖v‖ ^ 2 = 2 * ‖aL‖ * (‖aL‖ - a ⟨0, hd⟩) := by
      have hsub : ‖aL - ‖aL‖ • e₀‖ ^ 2 =
          ‖aL‖ ^ 2 - 2 * @inner ℝ _ _ aL (‖aL‖ • e₀) + ‖‖aL‖ • e₀‖ ^ 2 := by
        simpa using @norm_sub_sq ℝ _ _ _ _ aL (‖aL‖ • e₀)
      rw [show v = aL - ‖aL‖ • e₀ from rfl, hsub, inner_smul_right, hinner_e₀, norm_smul,
        he₀_norm, mul_one, Real.norm_eq_abs, abs_norm]
      ring
    have hv_nz : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
    have hdot : v.ofLp ⬝ᵥ a = ‖aL‖ * (‖aL‖ - a ⟨0, hd⟩) := by
      have h1 : v.ofLp ⬝ᵥ a = @inner ℝ _ _ v aL := by
        rw [PiLp.inner_apply]; simp [dotProduct, mul_comm, aL]
      have hinner_e₀' : @inner ℝ _ _ e₀ aL = a ⟨0, hd⟩ := by rwa [real_inner_comm]
      rw [h1, show v = aL - ‖aL‖ • e₀ from rfl, inner_sub_left, real_inner_self_eq_norm_sq,
        inner_smul_left, hinner_e₀']
      simp; ring
    ext j
    rw [householderPaperSub, Matrix.householder_of_ne_zero hv, Matrix.sub_mulVec,
      Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, star_trivial, hdot]
    simp only [Pi.sub_apply, Pi.smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
      smul_eq_mul]
    have hcoeff : 2 / ‖v‖ ^ 2 * (v.ofLp j * (‖aL‖ * (‖aL‖ - a ⟨0, hd⟩))) = v.ofLp j := by
      have hprod_nz : ‖aL‖ * (‖aL‖ - a ⟨0, hd⟩) ≠ 0 := by
        intro h0; apply hv_nz; rw [hv_sq]; linear_combination 2 * h0
      have h2 : 2 / ‖v‖ ^ 2 * (‖aL‖ * (‖aL‖ - a ⟨0, hd⟩)) = 1 := by
        rw [hv_sq]
        calc 2 / (2 * ‖aL‖ * (‖aL‖ - a ⟨0, hd⟩)) * (‖aL‖ * (‖aL‖ - a ⟨0, hd⟩))
            = (2 * (‖aL‖ * (‖aL‖ - a ⟨0, hd⟩))) / (2 * (‖aL‖ * (‖aL‖ - a ⟨0, hd⟩))) := by ring
          _ = 1 := div_self (mul_ne_zero two_ne_zero hprod_nz)
      calc 2 / ‖v‖ ^ 2 * (v.ofLp j * (‖aL‖ * (‖aL‖ - a ⟨0, hd⟩)))
          = (2 / ‖v‖ ^ 2 * (‖aL‖ * (‖aL‖ - a ⟨0, hd⟩))) * v.ofLp j := by ring
        _ = v.ofLp j := by rw [h2, one_mul]
    rw [hcoeff]
    simp [v, householderSubVec, aL, Pi.single_apply]

/-- When `a = 0`, `householderPaperSub hd a = 1`. -/
@[simp]
theorem householderPaperSub_zero {d : ℕ} (hd : 0 < d) :
    householderPaperSub hd (0 : Fin d → ℝ) = 1 := by
  have hv : householderSubVec hd (0 : Fin d → ℝ) = 0 := by
    ext i; simp [householderSubVec]
  simp [householderPaperSub, hv]

/-- Coordinate invariance: if `a i = 0` at a non-initial coordinate `(i : ℕ) ≠ 0`, then
`householderPaperSub hd a` acts as the identity on row and column `i`. -/
theorem householderPaperSub_apply_of_zero_coord {d : ℕ} (hd : 0 < d) {a : Fin d → ℝ}
    {i : Fin d} (hi0 : (i : ℕ) ≠ 0) (hai : a i = 0) (j : Fin d) :
    householderPaperSub hd a i j = (if i = j then 1 else 0) ∧
      householderPaperSub hd a j i = (if j = i then 1 else 0) := by
  have hvi : (householderSubVec hd a).ofLp i = 0 := by
    have hne : i ≠ ⟨0, hd⟩ := fun h ↦ hi0 (congrArg Fin.val h)
    simp [householderSubVec, hai, hne]
  by_cases hv : householderSubVec hd a = 0
  · simp [householderPaperSub, hv, Matrix.one_apply]
  · refine ⟨?_, ?_⟩
    · simp [householderPaperSub, Matrix.householder_apply, hv, hvi, Matrix.one_apply]
    · simp [householderPaperSub, Matrix.householder_apply, hv, hvi, Matrix.one_apply]

/-! ### 3. Constructive Householder QR Decomposition -/

/-- Step-`k` embedded Householder matrix acting on column `k` from row `k` downward. -/
noncomputable def algHouseholderMat {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    Matrix (Fin m) (Fin m) ℝ :=
  if hk : k < min m n then
    have hmk : 0 < m - k := by omega
    let a : Fin (m - k) → ℝ := fun t ↦ B ⟨k + t, by omega⟩ ⟨k, by omega⟩
    embedTrailingBlock m k (householderPaperSub hmk a)
  else 1

/-- Every step-`k` Householder matrix belongs to `Matrix.orthogonalGroup`. -/
theorem algHouseholderMat_mem_orthogonalGroup {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    algHouseholderMat B k ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
  simp only [algHouseholderMat]
  split_ifs with hk
  · exact embedTrailingBlock_mem_orthogonalGroup (householderPaperSub_mem_orthogonalGroup _ _)
  · exact Submonoid.one_mem _

@[simp]
theorem algHouseholderMat_transpose {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    (algHouseholderMat B k)ᵀ = algHouseholderMat B k := by
  simp only [algHouseholderMat]
  split_ifs with hk
  · simp
  · exact Matrix.transpose_one

@[simp]
theorem algHouseholderMat_mul_self {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    algHouseholderMat B k * algHouseholderMat B k = 1 := by
  simp only [algHouseholderMat]
  split_ifs with hk
  · rw [embedTrailingBlock_mul, householderPaperSub_mul_self, embedTrailingBlock_one]
  · exact Matrix.mul_one 1

/-- Intermediate pair `(A^{(k)}, Q^{(k)})` after `k` Householder QR steps. -/
noncomputable def algQRState {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ℕ → Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin m) ℝ
  | 0 => (A, 1)
  | k + 1 =>
      let st := algQRState A k
      let U := algHouseholderMat st.1 k
      (U * st.1, st.2 * U)

/-- Constructive Householder QR decomposition `(Q, R)` of `A` after `min m n` column reflections. -/
noncomputable def algQRDecomposition {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin m) ℝ × Matrix (Fin m) (Fin n) ℝ :=
  let st := algQRState A (min m n)
  (st.2, st.1)

/-- Definitional formula for `algQRDecomposition`. -/
theorem algQRDecomposition_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    algQRDecomposition A = ((algQRState A (min m n)).2, (algQRState A (min m n)).1) := by rfl

private lemma algQRState_invariants {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (k : ℕ)
    (hk : k ≤ min m n) :
    let st := algQRState A k
    st.2 ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧
      st.2 * st.1 = A ∧
      (∀ (i : Fin m) (j : Fin n), (j : ℕ) < k → (j : ℕ) < (i : ℕ) → st.1 i j = 0) ∧
      (∀ (i : Fin m) (j : Fin n), (j : ℕ) < k → (i : ℕ) = (j : ℕ) → 0 ≤ st.1 i j) := by
  induction k with
  | zero =>
    refine ⟨Submonoid.one_mem _, Matrix.one_mul A, ?_, ?_⟩ <;> intro i j hj <;> omega
  | succ k ih =>
    have hkle : k ≤ min m n := Nat.le_of_succ_le hk
    have hklt : k < min m n := hk
    rcases ih hkle with ⟨hQ, hmul, htrap, hdiag⟩
    set B := (algQRState A k).1
    set Q := (algQRState A k).2
    set U := algHouseholderMat B k
    have hU_orth : U ∈ Matrix.orthogonalGroup (Fin m) ℝ := algHouseholderMat_mem_orthogonalGroup B k
    refine ⟨Submonoid.mul_mem _ hQ hU_orth, ?_, ?_, ?_⟩
    · calc (Q * U) * (U * B)
          = Q * (U * U) * B := by simp only [Matrix.mul_assoc]
        _ = Q * B := by rw [algHouseholderMat_mul_self, Matrix.mul_one]
        _ = A := hmul
    · intro i j hj hji
      have hmk : 0 < m - k := by omega
      let a : Fin (m - k) → ℝ := fun t ↦ B ⟨k + t, by omega⟩ ⟨k, by omega⟩
      have hU_eq : U = embedTrailingBlock m k (householderPaperSub hmk a) := by
        simp [U, algHouseholderMat, hklt, a]
      rw [show (algQRState A (k + 1)).1 = U * B from rfl, hU_eq]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjlt | hjeq
      · by_cases hi : (i : ℕ) < k
        · rw [embedTrailingBlock_mul_apply_lt _ _ hi]
          exact htrap i j hjlt hji
        · have hige : k ≤ (i : ℕ) := Nat.le_of_not_lt hi
          rw [embedTrailingBlock_mul_apply_ge _ _ hige]
          have hvec0 : (fun t : Fin (m - k) ↦ B ⟨k + t, by omega⟩ j) = 0 := by
            ext t
            exact htrap ⟨k + t, by omega⟩ j hjlt (by dsimp; omega)
          simp [hvec0]
      · have hige : k ≤ (i : ℕ) := by omega
        rw [embedTrailingBlock_mul_apply_ge _ _ hige]
        have hj_fin : j = ⟨k, by omega⟩ := Fin.ext hjeq
        rw [hj_fin, show (fun t : Fin (m - k) ↦ B ⟨k + t, by omega⟩ ⟨k, by omega⟩) = a from rfl,
          householderPaperSub_mulVec_self]
        have hne : (⟨(i : ℕ) - k, Nat.sub_lt_left_of_lt_add hige (by omega)⟩ : Fin (m - k)) ≠
            ⟨0, hmk⟩ := by
          intro heq
          have hv := congrArg Fin.val heq
          dsimp at hv; omega
        simp [hne]
    · intro i j hj hij
      have hmk : 0 < m - k := by omega
      let a : Fin (m - k) → ℝ := fun t ↦ B ⟨k + t, by omega⟩ ⟨k, by omega⟩
      have hU_eq : U = embedTrailingBlock m k (householderPaperSub hmk a) := by
        simp [U, algHouseholderMat, hklt, a]
      rw [show (algQRState A (k + 1)).1 = U * B from rfl, hU_eq]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjlt | hjeq
      · have hilt : (i : ℕ) < k := by omega
        rw [embedTrailingBlock_mul_apply_lt _ _ hilt]
        exact hdiag i j hjlt hij
      · have hige : k ≤ (i : ℕ) := by omega
        rw [embedTrailingBlock_mul_apply_ge _ _ hige]
        have hj_fin : j = ⟨k, by omega⟩ := Fin.ext hjeq
        rw [hj_fin, show (fun t : Fin (m - k) ↦ B ⟨k + t, by omega⟩ ⟨k, by omega⟩) = a from rfl,
          householderPaperSub_mulVec_self]
        have heq0 : (⟨(i : ℕ) - k, Nat.sub_lt_left_of_lt_add hige (by omega)⟩ : Fin (m - k)) =
            ⟨0, hmk⟩ := by
          apply Fin.ext; dsimp; omega
        rw [heq0]
        simp [norm_nonneg]

/-- The left factor `Q = (algQRDecomposition A).1` belongs to `Matrix.orthogonalGroup`. -/
theorem algQRDecomposition_Q_mem_orthogonalGroup {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (algQRDecomposition A).1 ∈ Matrix.orthogonalGroup (Fin m) ℝ :=
  (algQRState_invariants A (min m n) (le_refl _)).1

/-- The right factor `R = (algQRDecomposition A).2` is upper trapezoidal. -/
theorem algQRDecomposition_R_isUpperTrapezoidal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (algQRDecomposition A).2.IsUpperTrapezoidal := by
  rw [Matrix.isUpperTrapezoidal_iff]
  intro i j hji
  have hj : (j : ℕ) < min m n := lt_min (lt_trans hji i.2) j.2
  exact (algQRState_invariants A (min m n) (le_refl _)).2.2.1 i j hj hji

/-- Every main-diagonal entry `(i : ℕ) = (j : ℕ)` of `(algQRDecomposition A).2` is nonnegative. -/
theorem algQRDecomposition_R_diag_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) (hij : (i : ℕ) = (j : ℕ)) :
    0 ≤ (algQRDecomposition A).2 i j := by
  have hj : (j : ℕ) < min m n := lt_min (hij ▸ i.2) j.2
  exact (algQRState_invariants A (min m n) (le_refl _)).2.2.2 i j hj hij

/-- Exact factorization `Q * R = A` for `algQRDecomposition`. -/
@[simp]
theorem algQRDecomposition_mul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (algQRDecomposition A).1 * (algQRDecomposition A).2 = A :=
  (algQRState_invariants A (min m n) (le_refl _)).2.1

/-- Coordinate-subspace block invariance of `algQRDecomposition`: if `A` vanishes outside
`Idx × Idx`, then `Q = (algQRDecomposition A).1` acts as the identity outside `Idx` and
`R = (algQRDecomposition A).2` vanishes outside `Idx × Idx`. -/
theorem algQRDecomposition_zero_outside_support {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {Idx : Finset ℕ}
    (hA : ∀ (i : Fin m) (j : Fin n), ((i : ℕ) ∉ Idx ∨ (j : ℕ) ∉ Idx) → A i j = 0) :
    (∀ (i j : Fin m), ((i : ℕ) ∉ Idx ∨ (j : ℕ) ∉ Idx) →
      (algQRDecomposition A).1 i j = if i = j then 1 else 0) ∧
    (∀ (i : Fin m) (j : Fin n), ((i : ℕ) ∉ Idx ∨ (j : ℕ) ∉ Idx) →
      (algQRDecomposition A).2 i j = 0) := by
  suffices hstep : ∀ k ≤ min m n,
      (∀ (i j : Fin m), ((i : ℕ) ∉ Idx ∨ (j : ℕ) ∉ Idx) →
        (algQRState A k).2 i j = if i = j then 1 else 0) ∧
      (∀ (i : Fin m) (j : Fin n), ((i : ℕ) ∉ Idx ∨ (j : ℕ) ∉ Idx) →
        (algQRState A k).1 i j = 0) by
    exact hstep (min m n) (le_refl _)
  intro k hk
  induction k with
  | zero =>
    refine ⟨fun i j _ ↦ by simp [algQRState, Matrix.one_apply], fun i j hij ↦ hA i j hij⟩
  | succ k ih =>
    rcases ih (Nat.le_of_succ_le hk) with ⟨hQ, hB⟩
    set B := (algQRState A k).1
    set Q := (algQRState A k).2
    set U := algHouseholderMat B k
    have hU : ∀ (i j : Fin m), ((i : ℕ) ∉ Idx ∨ (j : ℕ) ∉ Idx) →
        U i j = if i = j then 1 else 0 := by
      have hklt : k < min m n := hk
      have hmk : 0 < m - k := by omega
      let a : Fin (m - k) → ℝ := fun t ↦ B ⟨k + t, by omega⟩ ⟨k, by omega⟩
      have hU_eq : U = embedTrailingBlock m k (householderPaperSub hmk a) := by
        simp [U, algHouseholderMat, hklt, a]
      intro i j hij
      rw [hU_eq]
      by_cases hkIdx : k ∈ Idx
      · by_cases hi : k ≤ (i : ℕ)
        · by_cases hj : k ≤ (j : ℕ)
          · rw [embedTrailingBlock_apply_ge _ hi hj]
            have hsub_iff :
                ((⟨(i : ℕ) - k, Nat.sub_lt_left_of_lt_add hi (by omega)⟩ : Fin (m - k)) =
                  ⟨(j : ℕ) - k, Nat.sub_lt_left_of_lt_add hj (by omega)⟩) ↔ i = j := by
              constructor <;> intro h
              · have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)
              · subst h; rfl
            rcases hij with hiOut | hjOut
            · have hit_ne : (⟨(i : ℕ) - k, by omega⟩ : Fin (m - k)).1 ≠ 0 := by
                dsimp; intro h0
                exact hiOut (by convert hkIdx; omega)
              have hat : a ⟨(i : ℕ) - k, by omega⟩ = 0 := by
                dsimp [a]
                have hidx : (⟨k + ((i : ℕ) - k), by omega⟩ : Fin m) = i :=
                  Fin.ext (by dsimp; omega)
                rw [hidx]; exact hB i ⟨k, by omega⟩ (Or.inl hiOut)
              rw [(householderPaperSub_apply_of_zero_coord hmk hit_ne hat _).1]
              simp [hsub_iff]
            · have hjt_ne : (⟨(j : ℕ) - k, by omega⟩ : Fin (m - k)).1 ≠ 0 := by
                dsimp; intro h0
                exact hjOut (by convert hkIdx; omega)
              have hat : a ⟨(j : ℕ) - k, by omega⟩ = 0 := by
                dsimp [a]
                have hidx : (⟨k + ((j : ℕ) - k), by omega⟩ : Fin m) = j :=
                  Fin.ext (by dsimp; omega)
                rw [hidx]; exact hB j ⟨k, by omega⟩ (Or.inl hjOut)
              rw [(householderPaperSub_apply_of_zero_coord hmk hjt_ne hat _).2]
              simp [hsub_iff]
          · rw [embedTrailingBlock_apply_lt_right _ i (Nat.lt_of_not_ge hj)]
            simp [Fin.ext_iff]
        · rw [embedTrailingBlock_apply_lt_left _ (Nat.lt_of_not_ge hi) j]
          simp [Fin.ext_iff]
      · have ha0 : a = 0 := by
          ext t; exact hB ⟨k + t, by omega⟩ ⟨k, by omega⟩ (Or.inr hkIdx)
        rw [ha0, householderPaperSub_zero, embedTrailingBlock_one, Matrix.one_apply]
    refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · change (Q * U) i j = if i = j then 1 else 0
      rw [Matrix.mul_apply]
      rcases hij with hiOut | hjOut
      · rw [Finset.sum_eq_single i]
        · rw [hQ i i (Or.inl hiOut), ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_mul,
            hU i j (Or.inl hiOut)]
        · intro l _ hli
          rw [hQ i l (Or.inl hiOut), ite_eq_right_iff.mpr fun h ↦ absurd h.symm hli, zero_mul]
        · intro h; exact absurd (Finset.mem_univ i) h
      · rw [Finset.sum_eq_single j]
        · rw [hU j j (Or.inr hjOut), ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one,
            hQ i j (Or.inr hjOut)]
        · intro l _ hlj
          rw [hU l j (Or.inr hjOut), ite_eq_right_iff.mpr fun h ↦ absurd h hlj, mul_zero]
        · intro h; exact absurd (Finset.mem_univ j) h
    · change (U * B) i j = 0
      rw [Matrix.mul_apply]
      rcases hij with hiOut | hjOut
      · rw [Finset.sum_eq_single i]
        · rw [hU i i (Or.inl hiOut), ite_eq_left_iff.mpr fun h ↦ absurd rfl h, one_mul,
            hB i j (Or.inl hiOut)]
        · intro l _ hli
          rw [hU i l (Or.inl hiOut), ite_eq_right_iff.mpr fun h ↦ absurd h.symm hli, zero_mul]
        · intro h; exact absurd (Finset.mem_univ i) h
      · refine Finset.sum_eq_zero fun l _ ↦ ?_
        rw [hB l j (Or.inr hjOut), mul_zero]

end Papers.arxiv_2602_18950
