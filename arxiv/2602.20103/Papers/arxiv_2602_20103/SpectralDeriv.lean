module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shucheng Kang, Heng Yang, "Local
   Second-Order Limit Dynamics of the Alternating Direction Method of Multipliers for
   Semidefinite Programming", arXiv:2602.20103 (v3), https://arxiv.org/abs/2602.20103. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_20103.SpectralBase

/-!
# Parabolic Second-Order Directional Derivative of General Spectral Functions

This module formalizes the global Cayley transform perturbation expansion, divided-difference
operators (`gamma1`, `gamma2`, `gamma3`), and Appendix A Theorem A.1 (`app:thm:general-second-dd`)
of Kang & Yang (`arXiv:2602.20103v3`) on `Matrix.SymmFrobenius n`.
-/

@[expose] public section

namespace Papers.arxiv_2602_20103

open Filter Topology
open Matrix (SymmFrobenius orthogonalGroup)
open scoped Matrix

/-! ### 1. Global Cayley transform for skew-symmetric real matrices -/

section CayleyTransform

variable {n : Type*}

private lemma skew_quad_curve {K₁ K₂ : Matrix n n ℝ} (hK₁ : K₁ᵀ = -K₁) (hK₂ : K₂ᵀ = -K₂) (t : ℝ) :
    (((2⁻¹ : ℝ) * t) • K₁ + ((4⁻¹ : ℝ) * t ^ 2) • K₂)ᵀ =
      -(((2⁻¹ : ℝ) * t) • K₁ + ((4⁻¹ : ℝ) * t ^ 2) • K₂) := by
  simp only [Matrix.transpose_add, Matrix.transpose_smul, hK₁, hK₂, smul_neg]; abel
variable [Fintype n]
private lemma dotProduct_skew_mulVec_self {A : Matrix n n ℝ} (hA : Aᵀ = -A) (v : n → ℝ) :
    v ⬝ᵥ (A *ᵥ v) = 0 := by
  have : v ⬝ᵥ (A *ᵥ v) = -(v ⬝ᵥ (A *ᵥ v)) := by
    conv_lhs => rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA,
      Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
  linarith
variable [DecidableEq n]
private lemma dotProduct_self_le_one_sub_skew_mulVec {A : Matrix n n ℝ} (hA : Aᵀ = -A) (v : n → ℝ) :
    v ⬝ᵥ v ≤ ((1 - A) *ᵥ v) ⬝ᵥ ((1 - A) *ᵥ v) := by
  rw [show (1 - A) *ᵥ v = v - A *ᵥ v by simp [Matrix.sub_mulVec], sub_dotProduct, dotProduct_sub,
    dotProduct_sub, dotProduct_skew_mulVec_self hA v, dotProduct_comm (A *ᵥ v) v,
    dotProduct_skew_mulVec_self hA v]
  linarith [show 0 ≤ (A *ᵥ v) ⬝ᵥ (A *ᵥ v) from Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _]
/-- For any skew-symmetric real matrix `A`, `1 - A` is invertible (`IsUnit (1 - A)`). -/
theorem isUnit_one_sub_of_skew {A : Matrix n n ℝ} (hA : Aᵀ = -A) : IsUnit (1 - A) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]; intro u v huv
  have hle := dotProduct_self_le_one_sub_skew_mulVec hA (u - v)
  rw [Matrix.mulVec_sub, huv, sub_self, zero_dotProduct] at hle
  have hsum : ∑ i : n, (u i - v i) ^ 2 = 0 :=
    le_antisymm (by simpa [dotProduct, sq] using hle) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  ext i; exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum i (Finset.mem_univ i)))
private lemma skew_one_sub_facts {A : Matrix n n ℝ} (hA : Aᵀ = -A) :
    IsUnit (1 - A).det ∧ IsUnit (1 + A).det ∧ (1 - A)ᵀ = 1 + A ∧ (1 + A)ᵀ = 1 - A ∧
      (1 - A) * (1 + A) = (1 + A) * (1 - A) :=
  ⟨(Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_sub_of_skew hA),
   (Matrix.isUnit_iff_isUnit_det _).mp (by
     rw [← sub_neg_eq_add]; exact isUnit_one_sub_of_skew (by rw [Matrix.transpose_neg, hA])),
   by rw [Matrix.transpose_sub, Matrix.transpose_one, hA, sub_neg_eq_add],
   by rw [Matrix.transpose_add, Matrix.transpose_one, hA, ← sub_eq_add_neg],
   by simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub,
     Matrix.one_mul, Matrix.mul_one]; abel⟩
/-- Global Cayley transform `(1 - A)⁻¹ * (1 + A)` of a skew-symmetric real matrix `A`. -/
noncomputable def cayley (A : Matrix n n ℝ) (hA : Aᵀ = -A) : orthogonalGroup n ℝ :=
  ⟨(1 - A)⁻¹ * (1 + A), by
    obtain ⟨hu1, hu2, htr, htr', hcomm⟩ := skew_one_sub_facts hA
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_mul, htr', Matrix.transpose_nonsing_inv,
      htr, ← Matrix.mul_assoc, Matrix.mul_assoc (1 - A)⁻¹, ← hcomm]
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu2, Matrix.mul_one]
    exact Matrix.nonsing_inv_mul _ hu1⟩
private lemma cayley_neg {A : Matrix n n ℝ} (hA : Aᵀ = -A) :
    cayley (-A) (by rw [Matrix.transpose_neg, hA]) = (cayley A hA)⁻¹ := by
  apply Subtype.ext; obtain ⟨_, hu2, htr, htr', hcomm⟩ := skew_one_sub_facts hA
  have hci : (1 + A)⁻¹ * (1 - A) = (1 - A) * (1 + A)⁻¹ := by
    have hstep := congrArg ((1 + A)⁻¹ * ·) (show (1 + A) * ((1 + A)⁻¹ * (1 - A)) =
      (1 + A) * ((1 - A) * (1 + A)⁻¹) by
        rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu2, Matrix.one_mul, ← Matrix.mul_assoc,
          ← hcomm, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu2, Matrix.mul_one])
    simpa only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu2, Matrix.one_mul] using hstep
  rw [orth_inv_val]; change (1 - -A)⁻¹ * (1 + -A) = ((1 - A)⁻¹ * (1 + A))ᵀ
  rw [Matrix.transpose_mul, htr', Matrix.transpose_nonsing_inv, htr, sub_neg_eq_add,
    ← sub_eq_add_neg, hci]
open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_inv_one_sub_mul_le {A : Matrix n n ℝ} (hA : Aᵀ = -A)
    (M : Matrix n n ℝ) : ‖(1 - A)⁻¹ * M‖ ≤ ‖M‖ := by
  let N := (1 - A)⁻¹ * M
  have hMN : (1 - A) * N = M := by
    dsimp [N]; rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (skew_one_sub_facts hA).1,
      Matrix.one_mul]
  refine le_of_sq_le_sq ?_ (norm_nonneg M)
  have hsq : ∀ B : Matrix n n ℝ, ‖B‖ ^ 2 = ∑ j : n, ∑ i : n, (B i j) ^ 2 := fun B ↦ by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
    simp [sq]
  rw [hsq N, hsq M]; refine Finset.sum_le_sum fun j _ ↦ ?_
  have hle := dotProduct_self_le_one_sub_skew_mulVec hA (fun i ↦ N i j)
  rw [show (1 - A) *ᵥ (fun i ↦ N i j) = fun i ↦ M i j by
    ext i; rw [← hMN, Matrix.mul_apply]; rfl] at hle; simpa [dotProduct, sq] using hle
open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_mul_inv_one_add_le {A : Matrix n n ℝ} (hA : Aᵀ = -A)
    (M : Matrix n n ℝ) : ‖M * (1 + A)⁻¹‖ ≤ ‖M‖ := by
  rw [← Matrix.frobenius_norm_transpose, Matrix.transpose_mul, Matrix.transpose_nonsing_inv,
    (skew_one_sub_facts hA).2.2.2.1]
  exact (frobenius_norm_inv_one_sub_mul_le hA Mᵀ).trans (by rw [Matrix.frobenius_norm_transpose])
open scoped Matrix.Norms.Frobenius in
private lemma exists_norm_conjOrth_cayley_le {K₁ K₂ : Matrix n n ℝ}
    (hK₁ : K₁ᵀ = -K₁) (hK₂ : K₂ᵀ = -K₂) {M₀ M₁ M₂ C₁ C₂ : SymmFrobenius n}
    (hC₁ : M₁.toMatrix + (K₁ * M₀.toMatrix - M₀.toMatrix * K₁) = C₁.toMatrix)
    (hC₂ : M₂.toMatrix + (K₁ * M₁.toMatrix - M₁.toMatrix * K₁) +
      (K₁ * C₁.toMatrix - C₁.toMatrix * K₁) + (K₂ * M₀.toMatrix - M₀.toMatrix * K₂) =
      C₂.toMatrix) :
    ∃ C ≥ 0, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖conjOrth (cayley (((2⁻¹ : ℝ) * t) • K₁ + ((4⁻¹ : ℝ) * t ^ 2) • K₂)
          (skew_quad_curve hK₁ hK₂ t)) (M₀ + t • M₁ + ((2⁻¹ : ℝ) * t ^ 2) • M₂) -
        (M₀ + t • C₁ + ((2⁻¹ : ℝ) * t ^ 2) • C₂)‖ ≤ C * t ^ 3 := by
  let R₃ := (4⁻¹ : ℝ) • (K₁ * (M₂.toMatrix + C₂.toMatrix) - (M₂.toMatrix + C₂.toMatrix) * K₁ +
    K₂ * (M₁.toMatrix + C₁.toMatrix) - (M₁.toMatrix + C₁.toMatrix) * K₂)
  let R₄ := (8⁻¹ : ℝ) • (K₂ * (M₂.toMatrix + C₂.toMatrix) - (M₂.toMatrix + C₂.toMatrix) * K₂)
  let CA := (2⁻¹ : ℝ) * ‖K₁‖ + (4⁻¹ : ℝ) * ‖K₂‖
  let CΔ := ‖M₁.toMatrix - C₁.toMatrix‖ + (2⁻¹ : ℝ) * ‖M₂.toMatrix - C₂.toMatrix‖
  refine ⟨‖R₃‖ + ‖R₄‖ + CA ^ 2 * CΔ, by positivity, fun t ⟨ht0, ht1⟩ ↦ ?_⟩
  let A := ((2⁻¹ : ℝ) * t) • K₁ + ((4⁻¹ : ℝ) * t ^ 2) • K₂
  have hA : Aᵀ = -A := skew_quad_curve hK₁ hK₂ t
  obtain ⟨hu1, hu2, htr, htr', _⟩ := skew_one_sub_facts hA
  let Mt := (M₀ + t • M₁ + ((2⁻¹ : ℝ) * t ^ 2) • M₂).toMatrix
  let Ct := (M₀ + t • C₁ + ((2⁻¹ : ℝ) * t ^ 2) • C₂).toMatrix
  let Δ := t • (M₁.toMatrix - C₁.toMatrix) + ((2⁻¹ : ℝ) * t ^ 2) • (M₂.toMatrix - C₂.toMatrix)
  let Smt := (2 : ℝ) • M₀.toMatrix + t • (M₁.toMatrix + C₁.toMatrix) +
    ((2⁻¹ : ℝ) * t ^ 2) • (M₂.toMatrix + C₂.toMatrix)
  have hid : (cayley A hA).1 * Mt * (cayley A hA).1ᵀ - Ct =
      (1 - A)⁻¹ * (Δ + (A * Smt - Smt * A) - A * Δ * A) * (1 + A)⁻¹ := by
    rw [show (cayley A hA).1 * Mt * (cayley A hA).1ᵀ =
          (1 - A)⁻¹ * ((1 + A) * Mt * (1 - A)) * (1 + A)⁻¹ by
        simp only [cayley, Matrix.transpose_mul, htr', Matrix.transpose_nonsing_inv, htr,
          Matrix.mul_assoc],
      show Ct = (1 - A)⁻¹ * ((1 - A) * Ct * (1 + A)) * (1 + A)⁻¹ by
        simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu2, Matrix.mul_one]
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu1, Matrix.one_mul],
      ← Matrix.sub_mul, ← Matrix.mul_sub,
      show (1 + A) * Mt * (1 - A) - (1 - A) * Ct * (1 + A) =
        Δ + (A * Smt - Smt * A) - A * Δ * A by
      rw [show Δ = Mt - Ct by dsimp [Mt, Ct, Δ]; simp only [map_add, map_smul]; ext i j; simp; ring,
        show Smt = Mt + Ct by
          dsimp [Mt, Ct, Smt]; simp only [map_add, map_smul]; ext i j; simp; ring]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.one_mul, Matrix.mul_one]; abel]
  have hlin : Δ + (A * Smt - Smt * A) = t ^ 3 • R₃ + t ^ 4 • R₄ := by
    dsimp [Δ, A, Smt, R₃, R₄]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
      smul_sub, smul_smul]; ext i j
    have e1 := congrFun (congrFun hC₁ i) j; have e2 := congrFun (congrFun hC₂ i) j
    simp only [Matrix.add_apply, Matrix.sub_apply] at e1 e2
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [← e1, ← e2]; ring
  have hnorm_le : ‖conjOrth (cayley A hA) (M₀ + t • M₁ + ((2⁻¹ : ℝ) * t ^ 2) • M₂) -
      (M₀ + t • C₁ + ((2⁻¹ : ℝ) * t ^ 2) • C₂)‖ ≤ ‖t ^ 3 • R₃ + t ^ 4 • R₄‖ + ‖A‖ * ‖Δ‖ * ‖A‖ := by
    rw [← norm_toMatrix_eq, map_sub, conjOrth_toMatrix]
    change ‖(cayley A hA).1 * Mt * (cayley A hA).1ᵀ - Ct‖ ≤ _; rw [hid, hlin]
    refine (frobenius_norm_mul_inv_one_add_le hA _).trans <|
      (frobenius_norm_inv_one_sub_mul_le hA _).trans <| (norm_sub_le _ _).trans ?_
    linarith [mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul A Δ) (norm_nonneg A),
      Matrix.frobenius_norm_mul (A * Δ) A]
  have h2t : ∀ (X Y : Matrix n n ℝ) (a b : ℝ), 0 ≤ a → 0 ≤ b →
      ‖(a * t) • X + (b * t ^ 2) • Y‖ ≤ (a * ‖X‖ + b * ‖Y‖) * t := fun X Y a b ha hb ↦ by
    have h1 := norm_add_le ((a * t) • X) ((b * t ^ 2) • Y)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity)] at h1
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (show t ^ 2 ≤ t by nlinarith)
      hb) (norm_nonneg Y)]
  have hAn : ‖A‖ ≤ CA * t := h2t K₁ K₂ 2⁻¹ 4⁻¹ (by positivity) (by positivity)
  have hΔn : ‖Δ‖ ≤ CΔ * t := by
    simpa [Δ, CΔ] using h2t (M₁.toMatrix - C₁.toMatrix) (M₂.toMatrix - C₂.toMatrix) 1 2⁻¹
      zero_le_one (by positivity)
  have hR : ‖t ^ 3 • R₃ + t ^ 4 • R₄‖ ≤ (‖R₃‖ + ‖R₄‖) * t ^ 3 := by
    have h1 := norm_add_le (t ^ 3 • R₃) (t ^ 4 • R₄)
    have ht4 : t ^ 4 ≤ t ^ 3 := pow_le_pow_of_le_one ht0.le ht1 (by decide)
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos ht0 3),
      abs_of_pos (pow_pos ht0 4)] at h1; nlinarith [norm_nonneg R₃, norm_nonneg R₄]
  have hADA := mul_le_mul (mul_le_mul hAn hΔn (norm_nonneg _) (by positivity)) hAn
    (norm_nonneg _) (by positivity)
  exact hnorm_le.trans (by
    linarith [show (CA * t) * (CΔ * t) * (CA * t) = CA ^ 2 * CΔ * t ^ 3 by ring])
private lemma exists_norm_sub_conjOrth_cayley_le {K₁ K₂ : Matrix n n ℝ}
    (hK₁ : K₁ᵀ = -K₁) (hK₂ : K₂ᵀ = -K₂) {M₀ M₁ M₂ C₁ C₂ : SymmFrobenius n}
    (hC₁ : M₁.toMatrix + ((-K₁) * M₀.toMatrix - M₀.toMatrix * (-K₁)) = C₁.toMatrix)
    (hC₂ : M₂.toMatrix + ((-K₁) * M₁.toMatrix - M₁.toMatrix * (-K₁)) +
      ((-K₁) * C₁.toMatrix - C₁.toMatrix * (-K₁)) + ((-K₂) * M₀.toMatrix - M₀.toMatrix * (-K₂)) =
      C₂.toMatrix) :
    ∃ C ≥ 0, ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖(M₀ + t • M₁ + ((2⁻¹ : ℝ) * t ^ 2) • M₂) -
        conjOrth (cayley (((2⁻¹ : ℝ) * t) • K₁ + ((4⁻¹ : ℝ) * t ^ 2) • K₂)
          (skew_quad_curve hK₁ hK₂ t)) (M₀ + t • C₁ + ((2⁻¹ : ℝ) * t ^ 2) • C₂)‖ ≤ C * t ^ 3 := by
  have hK₁n : (-K₁)ᵀ = -(-K₁) := by rw [Matrix.transpose_neg, hK₁]
  have hK₂n : (-K₂)ᵀ = -(-K₂) := by rw [Matrix.transpose_neg, hK₂]
  obtain ⟨C, hC, hbd⟩ := exists_norm_conjOrth_cayley_le hK₁n hK₂n hC₁ hC₂
  refine ⟨C, hC, fun t ht ↦ ?_⟩
  let Qt := cayley (((2⁻¹ : ℝ) * t) • K₁ + ((4⁻¹ : ℝ) * t ^ 2) • K₂) (skew_quad_curve hK₁ hK₂ t)
  rw [← norm_conjOrth Qt⁻¹, conjOrth_sub, conjOrth_inv_conjOrth,
    show Qt⁻¹ = cayley (((2⁻¹ : ℝ) * t) • (-K₁) + ((4⁻¹ : ℝ) * t ^ 2) • (-K₂))
      (skew_quad_curve hK₁n hK₂n t) by
      rw [← cayley_neg (skew_quad_curve hK₁ hK₂ t)]; congr 1; simp only [smul_neg]; abel]
  exact hbd t ht
private lemma tendsto_conjOrth_cayley_secondOrder {K₁ K₂ : Matrix n n ℝ}
    (hK₁ : K₁ᵀ = -K₁) (hK₂ : K₂ᵀ = -K₂)
    {Y : ℝ → SymmFrobenius n} {F₀ F₁ F₂ D₁ D₂ : SymmFrobenius n}
    (hY : Tendsto (fun t : ℝ ↦ ((2⁻¹ : ℝ) * t ^ 2)⁻¹ • (Y t - F₀ - t • F₁)) (𝓝[>] 0) (𝓝 F₂))
    (hD₁ : F₁.toMatrix + (K₁ * F₀.toMatrix - F₀.toMatrix * K₁) = D₁.toMatrix)
    (hD₂ : F₂.toMatrix + (K₁ * F₁.toMatrix - F₁.toMatrix * K₁) +
      (K₁ * D₁.toMatrix - D₁.toMatrix * K₁) + (K₂ * F₀.toMatrix - F₀.toMatrix * K₂) =
      D₂.toMatrix) :
    Tendsto (fun t : ℝ ↦ ((2⁻¹ : ℝ) * t ^ 2)⁻¹ •
      (conjOrth (cayley (((2⁻¹ : ℝ) * t) • K₁ + ((4⁻¹ : ℝ) * t ^ 2) • K₂)
        (skew_quad_curve hK₁ hK₂ t)) (Y t) - F₀ - t • D₁)) (𝓝[>] 0) (𝓝 D₂) := by
  let Q : ℝ → orthogonalGroup n ℝ := fun t ↦
    cayley (((2⁻¹ : ℝ) * t) • K₁ + ((4⁻¹ : ℝ) * t ^ 2) • K₂) (skew_quad_curve hK₁ hK₂ t)
  obtain ⟨C, _, hQpoly⟩ := exists_norm_conjOrth_cayley_le hK₁ hK₂ hD₁ hD₂
  have hpoly_rem : Tendsto (fun t : ℝ ↦ ((2⁻¹ : ℝ) * t ^ 2)⁻¹ •
      (conjOrth (Q t) (F₀ + t • F₁ + ((2⁻¹ : ℝ) * t ^ 2) • F₂) -
        (F₀ + t • D₁ + ((2⁻¹ : ℝ) * t ^ 2) • D₂))) (𝓝[>] 0) (𝓝 0) := by
    have h2 := (tendsto_inv_pow_smul_zero (p := 2) (C := C)
      (Eventually.mono (Ioc_mem_nhdsGT zero_lt_one) hQpoly)).const_smul (2 : ℝ)
    rw [smul_zero] at h2; exact h2.congr fun _ ↦ by rw [smul_smul, mul_inv, inv_inv]
  have herr_lim : Tendsto (fun t : ℝ ↦ ((2⁻¹ : ℝ) * t ^ 2)⁻¹ •
      (conjOrth (Q t) (Y t) - conjOrth (Q t) (F₀ + t • F₁ + ((2⁻¹ : ℝ) * t ^ 2) • F₂)))
      (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (fun t : ℝ ↦ ‖((2⁻¹ : ℝ) * t ^ 2)⁻¹ •
        (Y t - (F₀ + t • F₁ + ((2⁻¹ : ℝ) * t ^ 2) • F₂))‖) (𝓝[>] 0) (𝓝 0) := by
      rw [← tendsto_zero_iff_norm_tendsto_zero]; have h2 := hY.sub_const F₂; rw [sub_self] at h2
      refine h2.congr' <| Eventually.mono self_mem_nhdsWithin fun t (ht : 0 < t) ↦ by
        dsimp only; conv_rhs =>
          rw [show Y t - (F₀ + t • F₁ + ((2⁻¹ : ℝ) * t ^ 2) • F₂) =
              (Y t - F₀ - t • F₁) - ((2⁻¹ : ℝ) * t ^ 2) • F₂ by abel,
            smul_sub, inv_smul_smul₀ (by positivity)]
    exact h1.congr fun t ↦ by rw [← conjOrth_sub, ← conjOrth_smul, norm_conjOrth]
  have hsum := ((tendsto_const_nhds (x := D₂) (f := 𝓝[>] (0 : ℝ))).add hpoly_rem).add herr_lim
  rw [add_zero, add_zero] at hsum
  refine hsum.congr' <| Eventually.mono self_mem_nhdsWithin fun t (ht : 0 < t) ↦ by
    dsimp only; symm
    rw [show conjOrth (Q t) (Y t) - F₀ - t • D₁ =
        ((2⁻¹ : ℝ) * t ^ 2) • D₂ + (conjOrth (Q t) (F₀ + t • F₁ + ((2⁻¹ : ℝ) * t ^ 2) • F₂) -
          (F₀ + t • D₁ + ((2⁻¹ : ℝ) * t ^ 2) • D₂)) + (conjOrth (Q t) (Y t) -
            conjOrth (Q t) (F₀ + t • F₁ + ((2⁻¹ : ℝ) * t ^ 2) • F₂)) by abel,
      smul_add, smul_add, inv_smul_smul₀ (by positivity)]

end CayleyTransform

/-! ### 2. Divided differences, block operators, and first- and second-order spectral derivatives -/

section DividedDiffs

/-- First divided difference `f^{[1]}(x, y) = (f x - f y) / (x - y)`. -/
noncomputable def divDiff1 (f : ℝ → ℝ) (x y : ℝ) : ℝ := (f x - f y) / (x - y)
/-- Second divided difference `f^{[2]}(x, y, z) = (f^{[1]}(x, y) - f^{[1]}(x, z)) / (y - z)`. -/
noncomputable def divDiff2 (f : ℝ → ℝ) (x y z : ℝ) : ℝ :=
  (divDiff1 f x y - divDiff1 f x z) / (y - z)
/-- Symmetry of the first divided difference. -/
theorem divDiff1_comm (f : ℝ → ℝ) (x y : ℝ) : divDiff1 f x y = divDiff1 f y x := by
  unfold divDiff1; rw [← neg_sub (f y), ← neg_sub y, neg_div_neg_eq]
/-- Partial-fraction expansion of the second divided difference for distinct arguments. -/
theorem divDiff2_eq_sum {f : ℝ → ℝ} {x y z : ℝ} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    divDiff2 f x y z =
      f x / ((x - y) * (x - z)) + f y / ((y - x) * (y - z)) + f z / ((z - x) * (z - y)) := by
  unfold divDiff2 divDiff1
  have h1 := sub_ne_zero.mpr hxy; have h2 := sub_ne_zero.mpr hyz; have h3 := sub_ne_zero.mpr hxz
  have h4 := sub_ne_zero.mpr hxy.symm; have h5 := sub_ne_zero.mpr hxz.symm
  have h6 := sub_ne_zero.mpr hyz.symm; field_simp [h1, h2, h3, h4, h5, h6]; ring
/-- Symmetry of `divDiff2` in its first two distinct arguments. -/
theorem divDiff2_comm_left {f : ℝ → ℝ} {x y z : ℝ} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    divDiff2 f x y z = divDiff2 f y x z := by
  rw [divDiff2_eq_sum hxy hyz hxz, divDiff2_eq_sum hxy.symm hxz hyz]; ring
/-- `key`-block-diagonal projection of a symmetric matrix. -/
def blockDiagPart {n α : Type*} [DecidableEq α] (key : n → α) (X : SymmFrobenius n) :
    SymmFrobenius n :=
  SymmFrobenius.ofIsSymm (Matrix.of fun i j ↦ if key i = key j then X.toMatrix i j else 0) <| by
    ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply, eq_comm (a := key j)]
    by_cases h : key i = key j <;> simp [h, X.toMatrix_apply_comm]
/-- Entry `(i, j)` of `blockDiagPart`. -/
@[simp] lemma toMatrix_blockDiagPart_apply {n α : Type*} [DecidableEq α] (key : n → α)
    (X : SymmFrobenius n) (i j : n) :
    (blockDiagPart key X).toMatrix i j = if key i = key j then X.toMatrix i j else 0 := rfl
/-- Second-order Schur-complement perturbation matrix `V_k(H, W)` (`eq:psd:V`). -/
noncomputable def schurPerturb {n : Type*} [Fintype n] (d : n → ℝ) (H W : SymmFrobenius n) :
    SymmFrobenius n :=
  SymmFrobenius.ofIsSymm (Matrix.of fun i j ↦
      if d i = d j then W.toMatrix i j + ∑ k ∈ Finset.univ.filter (fun k : n ↦ d k ≠ d i),
        (2 / (d i - d k)) * H.toMatrix i k * H.toMatrix k j else 0) <| by
    ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply]
    by_cases h : d i = d j
    · simp only [h, ↓reduceIte]; rw [W.toMatrix_apply_comm j i]
      exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ by
        rw [H.toMatrix_apply_comm j k, H.toMatrix_apply_comm k i]; ring)
    · simp only [h, Ne.symm h, ↓reduceIte]
/-- Entry `(i, j)` of `schurPerturb d H W`. -/
@[simp] lemma toMatrix_schurPerturb_apply {n : Type*} [Fintype n] (d : n → ℝ)
    (H W : SymmFrobenius n) (i j : n) : (schurPerturb d H W).toMatrix i j =
      if d i = d j then W.toMatrix i j + ∑ k ∈ Finset.univ.filter (fun k : n ↦ d k ≠ d i),
        (2 / (d i - d k)) * H.toMatrix i k * H.toMatrix k j else 0 := rfl
/-- Off-block divided-difference operator for a diagonal spectrum `η`. -/
noncomputable def offBlockDivDiffDiag {n : Type*} (g : ℝ → ℝ) (η : n → ℝ) (B : SymmFrobenius n) :
    SymmFrobenius n :=
  SymmFrobenius.ofIsSymm
    (Matrix.of fun i j ↦ if η i ≠ η j then divDiff1 g (η i) (η j) * B.toMatrix i j else 0) <| by
    ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply]
    by_cases h : η i = η j
    · simp [h]
    · simp only [h, Ne.symm h, ne_eq, not_false_eq_true, ↓reduceIte]
      rw [divDiff1_comm, B.toMatrix_apply_comm]
/-- Entry `(i, j)` of `offBlockDivDiffDiag`. -/
@[simp] lemma toMatrix_offBlockDivDiffDiag_apply {n : Type*} (g : ℝ → ℝ) (η : n → ℝ)
    (B : SymmFrobenius n) (i j : n) : (offBlockDivDiffDiag g η B).toMatrix i j =
      if η i ≠ η j then divDiff1 g (η i) (η j) * B.toMatrix i j else 0 := rfl
/-- Same-`d`-block, distinct-`η` divided-difference operator of `firstDirDeriv f (d i)`. -/
noncomputable def sameBlockOffDivDiff {n : Type*} (f : ℝ → ℝ) (d η : n → ℝ)
    (B : SymmFrobenius n) : SymmFrobenius n :=
  SymmFrobenius.ofIsSymm (Matrix.of fun i j ↦ if d i = d j ∧ η i ≠ η j then
      divDiff1 (firstDirDeriv f (d i)) (η i) (η j) * B.toMatrix i j else 0) <| by
    ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply]; split_ifs with h1 h2 h2
    · rw [h2.1, divDiff1_comm, B.toMatrix_apply_comm]
    · exact absurd ⟨h1.1.symm, h1.2.symm⟩ h2
    · exact absurd ⟨h2.1.symm, h2.2.symm⟩ h1
    · rfl
/-- Entry `(i, j)` of `sameBlockOffDivDiff`. -/
@[simp] lemma toMatrix_sameBlockOffDivDiff_apply {n : Type*} (f : ℝ → ℝ) (d η : n → ℝ)
    (B : SymmFrobenius n) (i j : n) : (sameBlockOffDivDiff f d η B).toMatrix i j =
      if d i = d j ∧ η i ≠ η j then
        divDiff1 (firstDirDeriv f (d i)) (η i) (η j) * B.toMatrix i j else 0 := rfl
/-- First-term matrix `Γ₁(H, W)` (`app:eq:psd:Gamma-1`) in Theorem A.1. -/
noncomputable def gamma1 {n : Type*} [Fintype n] (f : ℝ → ℝ) (d : n → ℝ) (H W : SymmFrobenius n) :
    SymmFrobenius n :=
  SymmFrobenius.ofIsSymm (Matrix.of fun i j ↦
      if d i = d j then -∑ k ∈ Finset.univ.filter (fun k : n ↦ d k ≠ d i),
          (2 * (f (d i) - f (d k)) / (d i - d k) ^ 2) * H.toMatrix i k * H.toMatrix k j
      else divDiff1 f (d i) (d j) * W.toMatrix i j +
          ∑ k ∈ Finset.univ.filter (fun k : n ↦ d k ≠ d i ∧ d k ≠ d j),
            2 * divDiff2 f (d i) (d j) (d k) * H.toMatrix i k * H.toMatrix k j -
          (2 * (f (d i) - f (d j)) / (d i - d j) ^ 2) *
            ((blockDiagPart d H).toMatrix * H.toMatrix -
              H.toMatrix * (blockDiagPart d H).toMatrix) i j) <| by
    ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply]
    by_cases h : d i = d j
    · simp only [h, ↓reduceIte]; exact congrArg Neg.neg (Finset.sum_congr rfl fun k _ ↦ by
        rw [H.toMatrix_apply_comm j k, H.toMatrix_apply_comm k i]; ring)
    · simp only [h, Ne.symm h, ↓reduceIte]
      rw [divDiff1_comm f (d j) (d i), W.toMatrix_apply_comm j i]
      have hsum :
          (∑ k ∈ Finset.univ.filter (fun k : n ↦ d k ≠ d j ∧ d k ≠ d i),
            2 * divDiff2 f (d j) (d i) (d k) * H.toMatrix j k * H.toMatrix k i) =
          ∑ k ∈ Finset.univ.filter (fun k : n ↦ d k ≠ d i ∧ d k ≠ d j),
            2 * divDiff2 f (d i) (d j) (d k) * H.toMatrix i k * H.toMatrix k j :=
        Finset.sum_congr (by ext k; simp [and_comm]) fun k hk ↦ by
          obtain ⟨hki, hkj⟩ := (Finset.mem_filter.mp hk).2
          rw [divDiff2_comm_left (Ne.symm h) hki.symm hkj.symm, H.toMatrix_apply_comm j k,
            H.toMatrix_apply_comm k i]; ring
      have hT : ((blockDiagPart d H).toMatrix * H.toMatrix -
          H.toMatrix * (blockDiagPart d H).toMatrix) j i = -((blockDiagPart d H).toMatrix *
            H.toMatrix - H.toMatrix * (blockDiagPart d H).toMatrix) i j := by
        simp only [Matrix.sub_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib,
          ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [(blockDiagPart d H).toMatrix_apply_comm j k, H.toMatrix_apply_comm k i,
            H.toMatrix_apply_comm j k, (blockDiagPart d H).toMatrix_apply_comm k i]; ring
      rw [hsum, hT, show (d j - d i) ^ 2 = (d i - d j) ^ 2 by ring]; ring
/-- Diagonal-block entry (`d i = d j`) of `gamma1`. -/
theorem toMatrix_gamma1_of_eq {n : Type*} [Fintype n] (f : ℝ → ℝ) (d : n → ℝ)
    (H W : SymmFrobenius n) {i j : n} (hij : d i = d j) : (gamma1 f d H W).toMatrix i j =
      -∑ k ∈ Finset.univ.filter (fun k : n ↦ d k ≠ d i),
        (2 * (f (d i) - f (d k)) / (d i - d k) ^ 2) * H.toMatrix i k * H.toMatrix k j := by
  simp [gamma1, hij]
/-- Off-block entry (`d i ≠ d j`) of `gamma1`. -/
theorem toMatrix_gamma1_of_ne {n : Type*} [Fintype n] (f : ℝ → ℝ) (d : n → ℝ)
    (H W : SymmFrobenius n) {i j : n} (hij : d i ≠ d j) : (gamma1 f d H W).toMatrix i j =
      divDiff1 f (d i) (d j) * W.toMatrix i j +
        ∑ k ∈ Finset.univ.filter (fun k : n ↦ d k ≠ d i ∧ d k ≠ d j),
          2 * divDiff2 f (d i) (d j) (d k) * H.toMatrix i k * H.toMatrix k j -
        (2 * (f (d i) - f (d j)) / (d i - d j) ^ 2) * ((blockDiagPart d H).toMatrix * H.toMatrix -
            H.toMatrix * (blockDiagPart d H).toMatrix) i j := by simp [gamma1, hij]

end DividedDiffs

section SpectralDerivMain

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- On-block spectral operator: applies `spectralFun (ψ a)` on each eigenspace `{i | key i = a}`. -/
noncomputable def onBlockSpectralDiag {α : Type*} [DecidableEq α] (ψ : α → ℝ → ℝ) (key : n → α)
    (B : SymmFrobenius n) : SymmFrobenius n :=
  let h := exists_blockDiag_conjOrth_eq_diagSymm key (blockDiagPart key B) (fun _ _ e ↦ by simp [e])
  conjOrth (Classical.choose h)
    (diagSymm fun i ↦ ψ (key i) (Classical.choose (Classical.choose_spec h) i))
/-- Well-definedness of `onBlockSpectralDiag`. -/
theorem onBlockSpectralDiag_eq {α : Type*} [DecidableEq α] (ψ : α → ℝ → ℝ) (key : n → α)
    (B : SymmFrobenius n) (S : orthogonalGroup n ℝ) (ζ : n → ℝ)
    (hS : ∀ i j, key i ≠ key j → S.1 i j = 0) (hB : blockDiagPart key B = conjOrth S (diagSymm ζ)) :
    onBlockSpectralDiag ψ key B = conjOrth S (diagSymm fun i ↦ ψ (key i) (ζ i)) := by
  unfold onBlockSpectralDiag; dsimp only
  set h := exists_blockDiag_conjOrth_eq_diagSymm key (blockDiagPart key B) (fun _ _ e ↦ by simp [e])
  set S₁ := Classical.choose h; set ζ₁ := Classical.choose (Classical.choose_spec h)
  obtain ⟨hS₁, hB₁⟩ := Classical.choose_spec (Classical.choose_spec h)
  let W : orthogonalGroup n ℝ := S₁⁻¹ * S
  have hW_blk : ∀ i j, key i ≠ key j → W.1 i j = 0 := fun i j hij ↦ by
    change (S₁.1ᵀ * S.1) i j = 0; rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : key k = key i
    · rw [hS k j (by rwa [hki]), mul_zero]
    · rw [Matrix.transpose_apply, hS₁ k i hki, zero_mul]
  have hψcomm : Matrix.diagonal (fun i ↦ ψ (key i) (ζ₁ i)) * W.1 =
      W.1 * Matrix.diagonal (fun i ↦ ψ (key i) (ζ i)) := by
    ext i j; simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hkey : key i = key j
    · by_cases hζ : ζ₁ i = ζ j
      · rw [hkey, hζ, mul_comm]
      · rw [orth_comm_diag_zero (hB₁.symm.trans hB) hζ, mul_zero, zero_mul]
    · simp [hW_blk i j hkey]
  rw [show diagSymm (fun i ↦ ψ (key i) (ζ₁ i)) = conjOrth W (diagSymm fun i ↦ ψ (key i) (ζ i))
      from SymmFrobenius.toMatrix_injective <| by
        simp only [toMatrix_diagSymm, conjOrth_toMatrix]
        rw [← Matrix.mul_one (Matrix.diagonal _), ← orth_mul_transpose W,
          ← Matrix.mul_assoc, hψcomm], ← conjOrth_mul, mul_inv_cancel_left]
/-- Off-block entries of `onBlockSpectralDiag` vanish. -/
theorem toMatrix_onBlockSpectralDiag_of_ne {α : Type*} [DecidableEq α] (ψ : α → ℝ → ℝ)
    (key : n → α) (B : SymmFrobenius n) {i j : n} (hij : key i ≠ key j) :
    (onBlockSpectralDiag ψ key B).toMatrix i j = 0 := by
  obtain ⟨S, ζ, hS, hB⟩ :=
    exists_blockDiag_conjOrth_eq_diagSymm key (blockDiagPart key B) (fun _ _ e ↦ by simp [e])
  rw [onBlockSpectralDiag_eq ψ key B S ζ hS hB, conjOrth_toMatrix, toMatrix_diagSymm,
    Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [Matrix.mul_diagonal]
  by_cases hik : key i = key k
  · simp [Matrix.transpose_apply, hS j k fun h ↦ hij (hik.trans h.symm)]
  · simp [hS i k hik]
/-- Principal submatrix of `onBlockSpectralDiag ψ key B` on `{i | key i = a}`. -/
theorem principalSubmatrix_onBlockSpectralDiag {α : Type*} [DecidableEq α] (ψ : α → ℝ → ℝ)
    (key : n → α) (B : SymmFrobenius n) (a : α) :
    principalSubmatrix (fun i ↦ key i = a) (onBlockSpectralDiag ψ key B) =
      spectralFun (ψ a) (principalSubmatrix (fun i ↦ key i = a) B) := by
  obtain ⟨S, ζ, hS, hB⟩ :=
    exists_blockDiag_conjOrth_eq_diagSymm key (blockDiagPart key B) (fun _ _ e ↦ by simp [e])
  have hBa : principalSubmatrix (fun i ↦ key i = a) B =
      conjOrth (blockSubmatrixOrth key a S hS) (diagSymm fun k ↦ ζ k.1) := by
    rw [show principalSubmatrix (fun i ↦ key i = a) B =
        principalSubmatrix (fun i ↦ key i = a) (blockDiagPart key B) by ext i j; simp [i.2, j.2],
      hB, principalSubmatrix_conjOrth_of_blockDiag key a S hS]
    congr 1; ext i j; by_cases hij : i = j <;> simp [hij, Subtype.coe_inj]
  rw [hBa, spectralFun_conjOrth_diag, onBlockSpectralDiag_eq ψ key B S ζ hS hB,
    principalSubmatrix_conjOrth_of_blockDiag key a S hS]; congr 1; ext i j
  by_cases hij : i = j
  · subst hij; simp [i.2]
  · simp [hij, Subtype.coe_inj]
/-- First-order directional derivative matrix `F'(diagSymm d; H)` of a general spectral function. -/
noncomputable def firstDirDerivSpectralDiag (f : ℝ → ℝ) (d : n → ℝ) (H : SymmFrobenius n) :
    SymmFrobenius n := offBlockDivDiffDiag f d H + onBlockSpectralDiag (firstDirDeriv f) d H
/-- Off-block entry `(i, j)` (`d i ≠ d j`) of `firstDirDerivSpectralDiag`. -/
theorem toMatrix_firstDirDerivSpectralDiag_of_ne (f : ℝ → ℝ) (d : n → ℝ) (H : SymmFrobenius n)
    {i j : n} (hij : d i ≠ d j) :
    (firstDirDerivSpectralDiag f d H).toMatrix i j = divDiff1 f (d i) (d j) * H.toMatrix i j := by
  simp [firstDirDerivSpectralDiag, toMatrix_onBlockSpectralDiag_of_ne _ _ _ hij, hij]
/-- On-block principal submatrix of `firstDirDerivSpectralDiag` on `{i | d i = μ}`. -/
theorem principalSubmatrix_firstDirDerivSpectralDiag (f : ℝ → ℝ) (d : n → ℝ) (H : SymmFrobenius n)
    (μ : ℝ) : principalSubmatrix (fun i ↦ d i = μ) (firstDirDerivSpectralDiag f d H) =
      spectralFun (firstDirDeriv f μ) (principalSubmatrix (fun i ↦ d i = μ) H) := by
  rw [← principalSubmatrix_onBlockSpectralDiag (firstDirDeriv f) d H μ]
  ext i j; simp [firstDirDerivSpectralDiag, i.2, j.2]
/-- Off-block component of `Γ₂(H, W)` (`app:eq:psd:Gamma-2`). -/
noncomputable def gamma2Off (f : ℝ → ℝ) (d : n → ℝ) (H : SymmFrobenius n) : SymmFrobenius n :=
  let F₁ := onBlockSpectralDiag (firstDirDeriv f) d H
  SymmFrobenius.ofIsSymm (Matrix.of fun i j ↦ if d i ≠ d j then
      (2 / (d i - d j)) * (F₁.toMatrix * H.toMatrix) i j +
        (2 / (d j - d i)) * (H.toMatrix * F₁.toMatrix) i j else 0) <| by
    ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply]
    by_cases h : d i = d j
    · simp [h]
    · simp only [h, Ne.symm h, ne_eq, not_false_eq_true, ↓reduceIte, Matrix.mul_apply]
      rw [add_comm]; congr 1 <;> exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ by
        rw [F₁.toMatrix_apply_comm, H.toMatrix_apply_comm]; ring)
/-- On-block component of `Γ₂(H, W)` (`app:eq:psd:Gamma-2`). -/
noncomputable def gamma2On (f : ℝ → ℝ) (d : n → ℝ) (H W : SymmFrobenius n) : SymmFrobenius n :=
  let h := exists_blockDiag_conjOrth_eq_diagSymm d (blockDiagPart d H) (fun _ _ e ↦ by simp [e])
  conjOrth (Classical.choose h)
    (sameBlockOffDivDiff f d (Classical.choose (Classical.choose_spec h))
      (conjOrth (Classical.choose h)⁻¹ (schurPerturb d H W)))
/-- Second-term matrix `Γ₂(H, W)` (`app:eq:psd:Gamma-2`) in Theorem A.1. -/
noncomputable def gamma2 (f : ℝ → ℝ) (d : n → ℝ) (H W : SymmFrobenius n) : SymmFrobenius n :=
  gamma2Off f d H + gamma2On f d H W
/-- Third-term matrix `Γ₃(H, W)` (`app:eq:psd:Gamma-3`) in Theorem A.1. -/
noncomputable def gamma3 (f : ℝ → ℝ) (d : n → ℝ) (H W : SymmFrobenius n) : SymmFrobenius n :=
  let h := exists_blockDiag_conjOrth_eq_diagSymm d (blockDiagPart d H) (fun _ _ e ↦ by simp [e])
  conjOrth (Classical.choose h) (onBlockSpectralDiag (fun p z ↦ secondDirDeriv f p.1 p.2 z)
    (fun i ↦ (d i, Classical.choose (Classical.choose_spec h) i))
    (conjOrth (Classical.choose h)⁻¹ (schurPerturb d H W)))
private lemma toMatrix_conjOrth_of_blockDiag_ne {α : Type*} (key : n → α)
    (Q : orthogonalGroup n ℝ) (hQ : ∀ i j, key i ≠ key j → Q.1 i j = 0)
    (X : SymmFrobenius n) (hX : ∀ i j, key i ≠ key j → X.toMatrix i j = 0)
    {i j : n} (hij : key i ≠ key j) : (conjOrth Q X).toMatrix i j = 0 := by
  rw [conjOrth_toMatrix, Matrix.mul_apply]; refine Finset.sum_eq_zero fun b _ ↦ ?_
  by_cases hbj : key b = key j
  · rw [Matrix.mul_apply, Finset.sum_eq_zero fun a _ ↦ ?_, zero_mul]
    by_cases hai : key a = key i
    · rw [hX a b (by rwa [hai, hbj]), mul_zero]
    · rw [hQ i a (Ne.symm hai), zero_mul]
  · rw [Matrix.transpose_apply, hQ j b (Ne.symm hbj), mul_zero]
/-- On-block entry (`d i = d j`) of `gamma2Off` vanishes. -/
theorem toMatrix_gamma2Off_of_eq (f : ℝ → ℝ) (d : n → ℝ) (H : SymmFrobenius n)
    {i j : n} (hij : d i = d j) : (gamma2Off f d H).toMatrix i j = 0 := by simp [gamma2Off, hij]
/-- Off-block entry (`d i ≠ d j`) of `gamma2`. -/
theorem toMatrix_gamma2_of_ne (f : ℝ → ℝ) (d : n → ℝ) (H W : SymmFrobenius n)
    {i j : n} (hij : d i ≠ d j) : (gamma2 f d H W).toMatrix i j =
      (2 / (d i - d j)) * ((onBlockSpectralDiag (firstDirDeriv f) d H).toMatrix * H.toMatrix) i j +
        (2 / (d j - d i)) *
          (H.toMatrix * (onBlockSpectralDiag (firstDirDeriv f) d H).toMatrix) i j := by
  rw [gamma2, map_add, Matrix.add_apply]
  have h2on : (gamma2On f d H W).toMatrix i j = 0 := by
    unfold gamma2On; dsimp only
    set h := exists_blockDiag_conjOrth_eq_diagSymm d (blockDiagPart d H) (fun _ _ e ↦ by simp [e])
    exact toMatrix_conjOrth_of_blockDiag_ne d (Classical.choose h)
      (Classical.choose_spec (Classical.choose_spec h)).1 _ (fun _ _ hab ↦ by simp [hab]) hij
  rw [h2on, add_zero]; simp [gamma2Off, hij]
/-- Off-block entry (`d i ≠ d j`) of `gamma3` vanishes. -/
theorem toMatrix_gamma3_of_ne (f : ℝ → ℝ) (d : n → ℝ) (H W : SymmFrobenius n)
    {i j : n} (hij : d i ≠ d j) : (gamma3 f d H W).toMatrix i j = 0 := by
  unfold gamma3; dsimp only
  set h := exists_blockDiag_conjOrth_eq_diagSymm d (blockDiagPart d H) (fun _ _ e ↦ by simp [e])
  exact toMatrix_conjOrth_of_blockDiag_ne d (Classical.choose h)
    (Classical.choose_spec (Classical.choose_spec h)).1 _
    (fun _ _ hab ↦ toMatrix_onBlockSpectralDiag_of_ne _ _ _ fun heq ↦ hab (congrArg Prod.fst heq))
    hij

private noncomputable def skewOff (d : n → ℝ) (M : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ if d i ≠ d j then M i j / (d j - d i) else 0
private noncomputable def outerM (d : n → ℝ) (H W : SymmFrobenius n) : Matrix n n ℝ :=
  let K₁ := skewOff d H.toMatrix; let B₁ := blockDiagPart d H
  W.toMatrix + (H.toMatrix * K₁ - K₁ * H.toMatrix) + (B₁.toMatrix * K₁ - K₁ * B₁.toMatrix)
omit [Fintype n] [DecidableEq n] in
private lemma skewOff_transpose (d : n → ℝ) (M : Matrix n n ℝ) (hM : Mᵀ = M) :
    (skewOff d M)ᵀ = -skewOff d M := by
  ext i j; simp only [skewOff, Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
  by_cases h : d i = d j
  · simp [h]
  · simp only [h, Ne.symm h, ne_eq, not_false_eq_true, ↓reduceIte]
    rw [show M j i = M i j from congrFun (congrFun hM i) j, ← neg_div_neg_eq, neg_sub]; ring
omit [DecidableEq n] in
private lemma outerM_transpose (d : n → ℝ) (H W : SymmFrobenius n) :
    (outerM d H W)ᵀ = outerM d H W := by
  dsimp [outerM]; rw [Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_sub,
    Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_mul, W.transpose_toMatrix, H.transpose_toMatrix,
    (blockDiagPart d H).transpose_toMatrix, skewOff_transpose d H.toMatrix H.transpose_toMatrix]
  simp only [Matrix.neg_mul, Matrix.mul_neg]; abel
omit [DecidableEq n] in
private lemma outerM_apply (d : n → ℝ) (H W : SymmFrobenius n) (i j : n) :
    outerM d H W i j = W.toMatrix i j + ∑ k : n,
      (H.toMatrix i k * skewOff d H.toMatrix k j - skewOff d H.toMatrix i k * H.toMatrix k j +
        (blockDiagPart d H).toMatrix i k * skewOff d H.toMatrix k j -
        skewOff d H.toMatrix i k * (blockDiagPart d H).toMatrix k j) := by
  dsimp only [outerM]; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply]
  rw [add_assoc, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)
private lemma comm_skew_diag_eq_blockDiag (d : n → ℝ) (H : SymmFrobenius n) :
    H.toMatrix + ((-skewOff d H.toMatrix) * (diagSymm d).toMatrix -
      (diagSymm d).toMatrix * (-skewOff d H.toMatrix)) = (blockDiagPart d H).toMatrix := by
  ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_mul, Matrix.mul_neg,
    Matrix.neg_apply, toMatrix_diagSymm, Matrix.mul_diagonal, Matrix.diagonal_mul,
    toMatrix_blockDiagPart_apply, skewOff, Matrix.of_apply]
  by_cases h : d i = d j
  · simp [h]
  · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte]
    have hji := sub_ne_zero.mpr (Ne.symm h); field_simp [hji]; ring
private lemma comm_skew_diag_f_eq_firstDirDeriv (f : ℝ → ℝ) (d : n → ℝ) (H : SymmFrobenius n) :
    (onBlockSpectralDiag (firstDirDeriv f) d H).toMatrix +
      (skewOff d H.toMatrix * (diagSymm (f ∘ d)).toMatrix -
        (diagSymm (f ∘ d)).toMatrix * skewOff d H.toMatrix) =
      (firstDirDerivSpectralDiag f d H).toMatrix := by
  ext i j; simp only [firstDirDerivSpectralDiag, map_add, Matrix.add_apply, Matrix.sub_apply,
    toMatrix_offBlockDivDiffDiag_apply, toMatrix_diagSymm, Matrix.mul_diagonal,
    Matrix.diagonal_mul, skewOff, Matrix.of_apply, Function.comp_apply, divDiff1]
  by_cases h : d i = d j
  · simp [h]
  · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte]
    have hji := sub_ne_zero.mpr (Ne.symm h); have hij := sub_ne_zero.mpr h
    have : H.toMatrix i j / (d j - d i) * f (d j) - f (d i) * (H.toMatrix i j / (d j - d i)) =
        (f (d i) - f (d j)) / (d i - d j) * H.toMatrix i j := by field_simp [hji, hij]; ring
    linarith
private lemma outer_second_order_cancel (d : n → ℝ) (H W : SymmFrobenius n) :
    let K₁ := skewOff d H.toMatrix; let K₂ := skewOff d (outerM d H W)
    W.toMatrix + ((-K₁) * H.toMatrix - H.toMatrix * (-K₁)) +
      ((-K₁) * (blockDiagPart d H).toMatrix - (blockDiagPart d H).toMatrix * (-K₁)) +
      ((-K₂) * (diagSymm d).toMatrix - (diagSymm d).toMatrix * (-K₂)) =
      (schurPerturb d H W).toMatrix := by
  intro K₁ K₂
  rw [show W.toMatrix + ((-K₁) * H.toMatrix - H.toMatrix * (-K₁)) +
      ((-K₁) * (blockDiagPart d H).toMatrix - (blockDiagPart d H).toMatrix * (-K₁)) +
      ((-K₂) * (diagSymm d).toMatrix - (diagSymm d).toMatrix * (-K₂)) =
      outerM d H W + ((diagSymm d).toMatrix * K₂ - K₂ * (diagSymm d).toMatrix) by
    dsimp only [outerM, K₁]; simp only [Matrix.neg_mul, Matrix.mul_neg]; abel]
  ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, toMatrix_diagSymm, Matrix.diagonal_mul,
    Matrix.mul_diagonal, K₂, skewOff, Matrix.of_apply, toMatrix_schurPerturb_apply]
  by_cases h : d i = d j
  · simp only [h, ne_eq, not_true_eq_false, ↓reduceIte, mul_zero, zero_mul, sub_self, add_zero]
    rw [outerM_apply, Finset.sum_filter]; refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
    simp only [skewOff, Matrix.of_apply, toMatrix_blockDiagPart_apply, ← h]
    by_cases hk : d k = d i
    · simp [hk]
    · simp only [hk, Ne.symm hk, ne_eq, not_false_eq_true, ↓reduceIte]
      have h1 := sub_ne_zero.mpr (Ne.symm hk); have h2 := sub_ne_zero.mpr hk
      field_simp [h1, h2]; ring
  · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte]
    have hji := sub_ne_zero.mpr (Ne.symm h); field_simp [hji]; ring
private lemma gamma2Off_eq_comm (f : ℝ → ℝ) (d : n → ℝ) (H : SymmFrobenius n) :
    let K₁ := skewOff d H.toMatrix; let F₁ := onBlockSpectralDiag (firstDirDeriv f) d H
    (2 : ℝ) • (K₁ * F₁.toMatrix - F₁.toMatrix * K₁) = (gamma2Off f d H).toMatrix := by
  intro K₁ F₁; ext i j
  have hF₁ : ∀ a b, d a ≠ d b → (onBlockSpectralDiag (firstDirDeriv f) d H).toMatrix a b = 0 :=
    fun _ _ hab ↦ toMatrix_onBlockSpectralDiag_of_ne _ _ _ hab
  dsimp only [F₁]; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, gamma2Off,
    SymmFrobenius.toMatrix_ofIsSymm, Matrix.of_apply, smul_eq_mul]
  by_cases h : d i = d j
  · simp only [h, ne_eq, not_true_eq_false, ↓reduceIte, mul_sub, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : d i = d k
    · simp [K₁, skewOff, hk, hk.symm.trans h]
    · simp [hF₁ i k hk, hF₁ k j fun e ↦ hk (h.trans e.symm)]
  · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte, Finset.mul_sum, mul_sub,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hki : d i = d k <;> by_cases hkj : d k = d j
    · exact absurd (hki.trans hkj) h
    · rw [hF₁ k j hkj]; simp only [K₁, skewOff, Matrix.of_apply, ← hki, h, ne_eq,
        not_true_eq_false, not_false_eq_true, ↓reduceIte]
      have h1 := sub_ne_zero.mpr (Ne.symm h); have h2 := sub_ne_zero.mpr h
      field_simp [h1, h2]; ring
    · rw [hF₁ i k hki]; simp only [K₁, skewOff, Matrix.of_apply, hkj, h, ne_eq,
        not_true_eq_false, not_false_eq_true, ↓reduceIte]; ring
    · rw [hF₁ i k hki, hF₁ k j hkj]; ring
private lemma gamma1_eq_comm (f : ℝ → ℝ) (d : n → ℝ) (H W : SymmFrobenius n) :
    let K₁ := skewOff d H.toMatrix; let K₂ := skewOff d (outerM d H W)
    (K₁ * (offBlockDivDiffDiag f d H).toMatrix - (offBlockDivDiffDiag f d H).toMatrix * K₁) +
      (K₂ * (diagSymm (f ∘ d)).toMatrix - (diagSymm (f ∘ d)).toMatrix * K₂) =
      (gamma1 f d H W).toMatrix := by
  intro K₁ K₂; ext i j
  rw [Matrix.add_apply, Matrix.sub_apply, Matrix.sub_apply, toMatrix_diagSymm, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Matrix.mul_apply, Matrix.mul_apply]; simp only [Function.comp_apply]
  by_cases h : d i = d j
  · rw [toMatrix_gamma1_of_eq f d H W h]
    simp only [K₂, skewOff, Matrix.of_apply, h, ne_eq, not_true_eq_false, ↓reduceIte, zero_mul,
      mul_zero, sub_self, add_zero]
    rw [← Finset.sum_sub_distrib, Finset.sum_filter, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [K₁, skewOff, Matrix.of_apply, toMatrix_offBlockDivDiffDiag_apply, h, divDiff1]
    by_cases hk : d k = d j
    · simp [hk]
    · simp only [hk, Ne.symm hk, ne_eq, not_false_eq_true, ↓reduceIte]
      have h1 := sub_ne_zero.mpr hk; have h2 := sub_ne_zero.mpr (Ne.symm hk)
      field_simp [h1, h2]; ring
  · rw [toMatrix_gamma1_of_ne f d H W h]
    have hji := sub_ne_zero.mpr (Ne.symm h); have hij := sub_ne_zero.mpr h
    have hK₂f : K₂ i j * f (d j) - f (d i) * K₂ i j =
        divDiff1 f (d i) (d j) * outerM d H W i j := by
      dsimp only [K₂, skewOff]; simp only [Matrix.of_apply, h, ne_eq, not_false_eq_true, ↓reduceIte,
        divDiff1]; field_simp [hji, hij]; ring
    rw [hK₂f, outerM_apply, mul_add, Finset.mul_sum, Finset.sum_filter,
      show ((blockDiagPart d H).toMatrix * H.toMatrix - H.toMatrix * (blockDiagPart d H).toMatrix)
        i j = ∑ k : n, ((blockDiagPart d H).toMatrix i k * H.toMatrix k j -
          H.toMatrix i k * (blockDiagPart d H).toMatrix k j) by
        simp only [Matrix.sub_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib],
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    suffices hsum : (∑ k : n, (K₁ i k * (offBlockDivDiffDiag f d H).toMatrix k j -
          (offBlockDivDiffDiag f d H).toMatrix i k * K₁ k j)) +
        ∑ k : n, divDiff1 f (d i) (d j) * (H.toMatrix i k * K₁ k j - K₁ i k * H.toMatrix k j +
          (blockDiagPart d H).toMatrix i k * K₁ k j - K₁ i k * (blockDiagPart d H).toMatrix k j) =
        (∑ k : n, if d k ≠ d i ∧ d k ≠ d j then
          2 * divDiff2 f (d i) (d j) (d k) * H.toMatrix i k * H.toMatrix k j else 0) -
        ∑ k : n, (2 * (f (d i) - f (d j)) / (d i - d j) ^ 2) * ((blockDiagPart d H).toMatrix i k *
          H.toMatrix k j - H.toMatrix i k * (blockDiagPart d H).toMatrix k j) by linarith
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [K₁, skewOff, Matrix.of_apply, toMatrix_blockDiagPart_apply,
      toMatrix_offBlockDivDiffDiag_apply]
    by_cases hki : d k = d i
    · simp only [hki, h, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte, false_and,
        divDiff1]; field_simp [hji, hij]; ring
    · by_cases hkj : d k = d j
      · simp only [hkj, h, Ne.symm h, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte,
          and_false, divDiff1]; field_simp [hji, hij]; ring
      · rw [divDiff2_eq_sum h (Ne.symm hkj) (Ne.symm hki)]
        simp only [hki, hkj, Ne.symm hki, ne_eq, not_false_eq_true, and_self, ↓reduceIte, divDiff1]
        have hd1 := sub_ne_zero.mpr hki; have hd2 := sub_ne_zero.mpr (Ne.symm hkj)
        have hd3 := sub_ne_zero.mpr (Ne.symm hki); have hd4 := sub_ne_zero.mpr hkj
        field_simp [hij, hji, hd1, hd2, hd3, hd4]; ring
private theorem tendsto_secondDirDeriv_spectralFun_diag {f : ℝ → ℝ} {d : n → ℝ}
    (hf : ∀ i : n, IsSecondDirDiffAt f (d i)) (H W : SymmFrobenius n) :
    Tendsto (fun t : ℝ ↦ ((2⁻¹ : ℝ) * t ^ 2)⁻¹ •
      (spectralFun f (diagSymm d + t • H + ((2⁻¹ : ℝ) * t ^ 2) • W) -
        spectralFun f (diagSymm d) - t • firstDirDerivSpectralDiag f d H))
      (𝓝[>] 0) (𝓝 (gamma1 f d H W + gamma2 f d H W + gamma3 f d H W)) := by
  let B₁ := blockDiagPart d H; let V := schurPerturb d H W
  let F₀ := diagSymm (f ∘ d); let F₁ := onBlockSpectralDiag (firstDirDeriv f) d H
  let K₁ := skewOff d H.toMatrix; let K₂ := skewOff d (outerM d H W)
  have hK₁ : K₁ᵀ = -K₁ := skewOff_transpose d H.toMatrix H.transpose_toMatrix
  have hK₂ : K₂ᵀ = -K₂ := skewOff_transpose d (outerM d H W) (outerM_transpose d H W)
  let Q : ℝ → orthogonalGroup n ℝ := fun t ↦
    cayley (((2⁻¹ : ℝ) * t) • K₁ + ((4⁻¹ : ℝ) * t ^ 2) • K₂) (skew_quad_curve hK₁ hK₂ t)
  let Y₁ : ℝ → SymmFrobenius n := fun t ↦ diagSymm d + t • B₁ + ((2⁻¹ : ℝ) * t ^ 2) • V
  obtain ⟨C_out, hC_out, hQ_out_bd⟩ := exists_norm_sub_conjOrth_cayley_le hK₁ hK₂
    (comm_skew_diag_eq_blockDiag d H) (outer_second_order_cancel d H W)
  set hQH_ex := exists_blockDiag_conjOrth_eq_diagSymm d B₁ (fun _ _ e ↦ by simp [B₁, e])
  set QH := Classical.choose hQH_ex; set η := Classical.choose (Classical.choose_spec hQH_ex)
  obtain ⟨hQH, hB₁_diag⟩ := Classical.choose_spec (Classical.choose_spec hQH_ex)
  let Vh := conjOrth QH⁻¹ V
  have hVh_blk : ∀ i j, d i ≠ d j → Vh.toMatrix i j = 0 := fun i j hij ↦
    toMatrix_conjOrth_of_blockDiag_ne d QH⁻¹ (fun a b e ↦ by
      rw [orth_inv_val, Matrix.transpose_apply]; exact hQH b a e.symm)
      V (fun _ _ e ↦ by simp [V, e]) hij
  let L : Matrix n n ℝ := Matrix.of fun i j ↦
    if d i = d j ∧ η i ≠ η j then Vh.toMatrix i j / (2 * (η j - η i)) else 0
  have hL : Lᵀ = -L := by
    ext i j; simp only [L, Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
    split_ifs with h1 h2 h2
    · rw [Vh.toMatrix_apply_comm j i]
      have ha := sub_ne_zero.mpr h2.2.symm; have hb := sub_ne_zero.mpr h2.2
      field_simp [ha, hb]; ring
    · exact absurd ⟨h1.1.symm, h1.2.symm⟩ h2
    · exact absurd ⟨h2.1.symm, h2.2.symm⟩ h1
    · simp
  have hL_comm : ∀ g : ℝ → ℝ,
      L * (diagSymm (g ∘ d)).toMatrix - (diagSymm (g ∘ d)).toMatrix * L = 0 := fun g ↦ by
    ext i j; simp only [Matrix.sub_apply, toMatrix_diagSymm, Matrix.mul_diagonal,
      Matrix.diagonal_mul, Matrix.zero_apply, Function.comp_apply, L, Matrix.of_apply]
    by_cases h : d i = d j ∧ η i ≠ η j
    · simp only [eq_true h, ↓reduceIte]; rw [h.1]; ring
    · simp only [eq_false h, ↓reduceIte]; ring
  have h0 : (0 : Matrix n n ℝ)ᵀ = -0 := by simp
  let R : ℝ → orthogonalGroup n ℝ := fun t ↦ cayley
    (((2⁻¹ : ℝ) * t) • L + ((4⁻¹ : ℝ) * t ^ 2) • (0 : Matrix n n ℝ)) (skew_quad_curve hL h0 t)
  let Cblk := blockDiagPart (fun i ↦ (d i, η i)) Vh
  have hC₁_in : (diagSymm η).toMatrix +
      ((-L) * (diagSymm d).toMatrix - (diagSymm d).toMatrix * (-L)) = (diagSymm η).toMatrix := by
    have h0L : L * (diagSymm d).toMatrix - (diagSymm d).toMatrix * L = 0 := hL_comm id
    rw [Matrix.neg_mul, Matrix.mul_neg, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, h0L]; simp
  have hC₂_in : Vh.toMatrix + ((-L) * (diagSymm η).toMatrix - (diagSymm η).toMatrix * (-L)) +
      ((-L) * (diagSymm η).toMatrix - (diagSymm η).toMatrix * (-L)) +
      ((-0) * (diagSymm d).toMatrix - (diagSymm d).toMatrix * (-0)) = Cblk.toMatrix := by
    ext i j; simp only [neg_zero, Matrix.zero_mul, Matrix.mul_zero, sub_self, Matrix.add_apply,
      Matrix.sub_apply, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_apply, Matrix.zero_apply,
      add_zero, toMatrix_diagSymm, Matrix.mul_diagonal, Matrix.diagonal_mul, Cblk,
      toMatrix_blockDiagPart_apply, Prod.mk.injEq, L, Matrix.of_apply]
    by_cases hd : d i = d j
    · by_cases hη : η i = η j
      · simp [hd, hη]
      · simp only [hd, hη, ne_eq, not_false_eq_true, and_self, ↓reduceIte, and_false]
        have hji := sub_ne_zero.mpr (Ne.symm hη); field_simp [hji]; ring
    · simp [hd, hVh_blk i j hd]
  let U : ℝ → SymmFrobenius n := fun t ↦ diagSymm d + t • diagSymm η + ((2⁻¹ : ℝ) * t ^ 2) • Cblk
  obtain ⟨C_in, hC_in, hR_raw⟩ := exists_norm_sub_conjOrth_cayley_le hL h0 hC₁_in hC₂_in
  let Y₂ : ℝ → SymmFrobenius n := fun t ↦ conjOrth (QH * R t) (U t)
  have hQHd : conjOrth QH (diagSymm d) = diagSymm d := conjOrth_diag_of_blockDiag d id QH hQH
  have hQHF₀ : conjOrth QH F₀ = F₀ := conjOrth_diag_of_blockDiag d f QH hQH
  have hR_bd : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖Y₁ t - Y₂ t‖ ≤ C_in * t ^ 3 := fun t ht ↦ by
    have hY₁ : Y₁ t = conjOrth QH (diagSymm d + t • diagSymm η + ((2⁻¹ : ℝ) * t ^ 2) • Vh) := by
      dsimp [Y₁, Vh]; rw [conjOrth_add, conjOrth_add, conjOrth_smul, conjOrth_smul,
        hQHd, hB₁_diag, conjOrth_conjOrth_inv]
    rw [hY₁, show Y₂ t = conjOrth QH (conjOrth (R t) (U t)) by rw [← conjOrth_mul],
      ← conjOrth_sub, norm_conjOrth]; exact hR_raw t ht
  obtain ⟨S, ζ, hS, hCblk⟩ := exists_blockDiag_conjOrth_eq_diagSymm (fun i ↦ (d i, η i)) Cblk
    (fun _ _ e ↦ by simp [Cblk, e])
  let Fh₁ := diagSymm fun i ↦ firstDirDeriv f (d i) (η i)
  let Gh₃ := onBlockSpectralDiag (fun p z ↦ secondDirDeriv f p.1 p.2 z) (fun i ↦ (d i, η i)) Vh
  have hFU_lim : Tendsto (fun t : ℝ ↦ ((2⁻¹ : ℝ) * t ^ 2)⁻¹ •
      (spectralFun f (U t) - F₀ - t • Fh₁)) (𝓝[>] 0) (𝓝 Gh₃) := by
    have hSd := fun g ↦ conjOrth_diag_of_blockDiag (fun i ↦ (d i, η i)) g S hS
    have hSF₀ : conjOrth S F₀ = F₀ := hSd (fun p ↦ f p.1)
    have hSFh₁ : conjOrth S Fh₁ = Fh₁ := hSd (fun p ↦ firstDirDeriv f p.1 p.2)
    have hL := ((conjOrthLinearIsometryEquiv S).continuous.tendsto _).comp <|
      tendsto_diagSymm fun i ↦ by simpa [smul_eq_mul] using ((hf i).hasSecondDirDeriv (η i) (ζ i)).2
    dsimp only [Gh₃]; rw [onBlockSpectralDiag_eq _ _ Vh S ζ hS hCblk]; refine hL.congr fun t ↦ ?_
    have hUd : U t = conjOrth S (diagSymm fun i ↦ d i + t * η i + (2⁻¹ : ℝ) * t ^ 2 * ζ i) := by
      dsimp [U]; rw [← hSd Prod.fst, ← hSd Prod.snd, hCblk, ← conjOrth_smul, ← conjOrth_smul,
        ← conjOrth_add, ← conjOrth_add]; congr 1; ext i j; by_cases hij : i = j <;> simp [hij]
    rw [Function.comp_apply, conjOrthLinearIsometryEquiv_apply, hUd, spectralFun_conjOrth_diag,
      ← hSF₀, ← hSFh₁, ← conjOrth_smul, ← conjOrth_sub, ← conjOrth_sub, ← conjOrth_smul]
    congr 1; ext i j; by_cases hij : i = j <;> simp [hij, F₀, Fh₁]
  have hD₂_in : Gh₃.toMatrix + (L * Fh₁.toMatrix - Fh₁.toMatrix * L) +
      (L * Fh₁.toMatrix - Fh₁.toMatrix * L) +
      ((0 : Matrix n n ℝ) * F₀.toMatrix - F₀.toMatrix * 0) =
      (sameBlockOffDivDiff f d η Vh + Gh₃).toMatrix := by
    ext i j; simp only [Matrix.zero_mul, Matrix.mul_zero, sub_self, map_add, Matrix.add_apply,
      Matrix.sub_apply, Matrix.zero_apply, add_zero, Fh₁, toMatrix_diagSymm, Matrix.mul_diagonal,
      Matrix.diagonal_mul, toMatrix_sameBlockOffDivDiff_apply, L, Matrix.of_apply, divDiff1]
    by_cases h : d i = d j ∧ η i ≠ η j
    · simp only [eq_true h, ↓reduceIte]; rw [h.1]
      have hji := sub_ne_zero.mpr h.2.symm; have hij := sub_ne_zero.mpr h.2
      have : (Vh.toMatrix i j / (2 * (η j - η i)) * firstDirDeriv f (d j) (η j) -
          firstDirDeriv f (d j) (η i) * (Vh.toMatrix i j / (2 * (η j - η i)))) * 2 =
          (firstDirDeriv f (d j) (η i) - firstDirDeriv f (d j) (η j)) / (η i - η j) *
            Vh.toMatrix i j := by field_simp [hji, hij]; ring
      linarith
    · simp only [eq_false h, ↓reduceIte]; ring
  have hY₂_lim : Tendsto (fun t : ℝ ↦ ((2⁻¹ : ℝ) * t ^ 2)⁻¹ • (spectralFun f (Y₂ t) - F₀ - t • F₁))
      (𝓝[>] 0) (𝓝 (gamma2On f d H W + gamma3 f d H W)) := by
    have hL := ((conjOrthLinearIsometryEquiv QH).continuous.tendsto _).comp <|
      tendsto_conjOrth_cayley_secondOrder hL h0 hFU_lim (by rw [hL_comm f, add_zero]) hD₂_in
    rw [conjOrthLinearIsometryEquiv_apply, conjOrth_add] at hL; refine hL.congr fun t ↦ ?_
    simp only [Function.comp_apply, conjOrthLinearIsometryEquiv_apply, Y₂, spectralFun_conjOrth]
    rw [conjOrth_smul, conjOrth_sub, conjOrth_sub, conjOrth_smul, hQHF₀,
      (onBlockSpectralDiag_eq (firstDirDeriv f) d H QH η hQH hB₁_diag).symm, ← conjOrth_mul]
  have hQ_lim := tendsto_conjOrth_cayley_secondOrder
    (D₂ := gamma1 f d H W + gamma2 f d H W + gamma3 f d H W) hK₁ hK₂ hY₂_lim
    (comm_skew_diag_f_eq_firstDirDeriv f d H) <| by
      rw [show (gamma2On f d H W + gamma3 f d H W).toMatrix +
          (K₁ * F₁.toMatrix - F₁.toMatrix * K₁) + (K₁ * (firstDirDerivSpectralDiag f d H).toMatrix -
            (firstDirDerivSpectralDiag f d H).toMatrix * K₁) +
          (K₂ * F₀.toMatrix - F₀.toMatrix * K₂) = (gamma2On f d H W + gamma3 f d H W).toMatrix +
            (2 : ℝ) • (K₁ * F₁.toMatrix - F₁.toMatrix * K₁) +
            ((K₁ * (offBlockDivDiffDiag f d H).toMatrix -
              (offBlockDivDiffDiag f d H).toMatrix * K₁) + (K₂ * F₀.toMatrix - F₀.toMatrix * K₂)) by
        simp only [firstDirDerivSpectralDiag, map_add, Matrix.mul_add, Matrix.add_mul, two_smul]
        abel, gamma2Off_eq_comm f d H, gamma1_eq_comm f d H W, gamma2]; simp only [map_add]; abel
  let Xt : ℝ → SymmFrobenius n := fun t ↦ diagSymm d + t • H + ((2⁻¹ : ℝ) * t ^ 2) • W
  have hdist : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖Xt t - conjOrth (Q t) (Y₂ t)‖ ≤ (C_out + C_in) * t ^ 3 :=
    fun t ht ↦ by
      have h1 : ‖Xt t - conjOrth (Q t) (Y₁ t)‖ ≤ C_out * t ^ 3 := hQ_out_bd t ht
      have h2 : ‖conjOrth (Q t) (Y₁ t) - conjOrth (Q t) (Y₂ t)‖ ≤ C_in * t ^ 3 := by
        rw [← conjOrth_sub, norm_conjOrth]; exact hR_bd t ht
      linarith [norm_sub_le_norm_sub_add_norm_sub (Xt t) (conjOrth (Q t) (Y₁ t))
        (conjOrth (Q t) (Y₂ t))]
  have hHW : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖Xt t - diagSymm d‖ ≤ (‖H‖ + ‖W‖) * t := fun t ⟨ht0, ht1⟩ ↦ by
    rw [show Xt t - diagSymm d = t • H + ((2⁻¹ : ℝ) * t ^ 2) • W by dsimp [Xt]; abel]
    have h1 := norm_add_le (t • H) (((2⁻¹ : ℝ) * t ^ 2) • W)
    simp only [norm_smul, Real.norm_eq_abs, abs_of_pos ht0,
      abs_of_pos (by positivity : 0 < (2⁻¹ : ℝ) * t ^ 2)] at h1
    linarith [mul_le_mul_of_nonneg_right (show (2⁻¹ : ℝ) * t ^ 2 ≤ t by nlinarith) (norm_nonneg W)]
  have hdiff := tendsto_spectralFun_sub_div_sq hf (C := ‖H‖ + ‖W‖ + (C_out + C_in)) (by positivity)
    (Eventually.mono (Ioc_mem_nhdsGT zero_lt_one) fun t ht ↦ by
      have : 0 ≤ (C_out + C_in) * t := mul_nonneg (by linarith) ht.1.le; linarith [hHW t ht])
    (Eventually.mono (Ioc_mem_nhdsGT zero_lt_one) fun t ht ↦ by
      have htri := norm_sub_le_norm_sub_add_norm_sub (conjOrth (Q t) (Y₂ t)) (Xt t) (diagSymm d)
      rw [norm_sub_rev (conjOrth (Q t) (Y₂ t)) (Xt t)] at htri
      have : (C_out + C_in) * t ^ 3 ≤ (C_out + C_in) * t :=
        mul_le_mul_of_nonneg_left (by nlinarith [ht.1, ht.2, sq_nonneg t]) (by linarith)
      linarith [hHW t ht, hdist t ht])
    (tendsto_inv_pow_smul_zero (p := 2) (C := C_out + C_in)
      (Eventually.mono (Ioc_mem_nhdsGT zero_lt_one) hdist))
  have hsum := (by simpa only [spectralFun_conjOrth, spectralFun_diag] using hQ_lim :
      Tendsto (fun t : ℝ ↦ ((2⁻¹ : ℝ) * t ^ 2)⁻¹ •
        (spectralFun f (conjOrth (Q t) (Y₂ t)) - spectralFun f (diagSymm d) -
          t • firstDirDerivSpectralDiag f d H))
        (𝓝[>] 0) (𝓝 (gamma1 f d H W + gamma2 f d H W + gamma3 f d H W))).add hdiff
  rw [add_zero] at hsum; exact hsum.congr fun _ ↦ by module

/-- First-order directional derivative of a general spectral function at `diagSymm d`. -/
theorem hasFirstDirDeriv_spectralFun_diag {f : ℝ → ℝ} {d : n → ℝ}
    (hf : ∀ i : n, IsSecondDirDiffAt f (d i)) (H : SymmFrobenius n) :
    HasFirstDirDeriv (spectralFun f) (diagSymm d) H (firstDirDerivSpectralDiag f d H) :=
  hasFirstDirDeriv_of_tendsto_second <| by
    simpa only [smul_zero, add_zero] using tendsto_secondDirDeriv_spectralFun_diag hf H 0
/-- Orthogonal equivariance of the first-order directional derivative of a spectral function. -/
theorem hasFirstDirDeriv_spectralFun_conjOrth {f : ℝ → ℝ} {d : n → ℝ}
    (hf : ∀ i : n, IsSecondDirDiffAt f (d i)) (Q : orthogonalGroup n ℝ) (H : SymmFrobenius n) :
    HasFirstDirDeriv (spectralFun f) (conjOrth Q (diagSymm d)) H
      (conjOrth Q (firstDirDerivSpectralDiag f d (conjOrth Q⁻¹ H))) :=
  (((conjOrthLinearIsometryEquiv Q).continuous.tendsto _).comp
    (hasFirstDirDeriv_spectralFun_diag hf (conjOrth Q⁻¹ H))).congr fun _ ↦ by
      simp [conjOrth_smul, conjOrth_sub, ← spectralFun_conjOrth, conjOrth_add,
        spectralFun_conjOrth_diag]
/-- **Theorem A.1 (`app:thm:general-second-dd`)**: Parabolic second-order directional derivative
of a general spectral function `spectralFun f` at a diagonal symmetric matrix `diagSymm d`. -/
theorem hasSecondDirDeriv_spectralFun_diag {f : ℝ → ℝ} {d : n → ℝ}
    (hf : ∀ i : n, IsSecondDirDiffAt f (d i)) (H W : SymmFrobenius n) :
    HasSecondDirDeriv (spectralFun f) (diagSymm d) H W (firstDirDerivSpectralDiag f d H)
      (gamma1 f d H W + gamma2 f d H W + gamma3 f d H W) :=
  ⟨hasFirstDirDeriv_spectralFun_diag hf H, tendsto_secondDirDeriv_spectralFun_diag hf H W⟩
/-- Orthogonal equivariance of the second-order directional derivative of a spectral function. -/
theorem hasSecondDirDeriv_spectralFun_conjOrth {f : ℝ → ℝ} {d : n → ℝ}
    (hf : ∀ i : n, IsSecondDirDiffAt f (d i)) (Q : orthogonalGroup n ℝ) (H W : SymmFrobenius n) :
    HasSecondDirDeriv (spectralFun f) (conjOrth Q (diagSymm d)) H W
      (conjOrth Q (firstDirDerivSpectralDiag f d (conjOrth Q⁻¹ H)))
      (conjOrth Q (gamma1 f d (conjOrth Q⁻¹ H) (conjOrth Q⁻¹ W) +
        gamma2 f d (conjOrth Q⁻¹ H) (conjOrth Q⁻¹ W) +
        gamma3 f d (conjOrth Q⁻¹ H) (conjOrth Q⁻¹ W))) :=
  ⟨hasFirstDirDeriv_spectralFun_conjOrth hf Q H,
    (((conjOrthLinearIsometryEquiv Q).continuous.tendsto _).comp
      (hasSecondDirDeriv_spectralFun_diag hf (conjOrth Q⁻¹ H) (conjOrth Q⁻¹ W)).2).congr fun _ ↦ by
        simp [conjOrth_smul, conjOrth_sub, ← spectralFun_conjOrth, conjOrth_add,
          spectralFun_conjOrth_diag]⟩

end SpectralDerivMain

end Papers.arxiv_2602_20103
