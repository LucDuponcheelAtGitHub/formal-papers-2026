module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Teng-Chao Sun, Tiexiang Li, Wen-Wei Lin,
   Xing-Long Lyu, "Null-Space-Free 6D Spectral Embedding with Local Rayleigh Quotient Recovery
   for 3D Quasiperiodic Maxwell's Eigenproblems", arXiv:2609.06965,
   https://arxiv.org/abs/2609.06965. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06965.NullSpaceFree
public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning

import PaperLib.Analysis.Matrix.UnitarySVD

/-! # Inverse Lanczos Method with Orthogonalized Inner Solves

This module formalizes Section 4 of Sun, Li, Lin, and Lyu
(`arXiv:2609.06965`):
- modewise row permutation and block partitioning `V = [V_1; V_2] = U_r Q_r^{1/2}` with
  nonsingular `V_1`, Schur weight `W = V_1^{-*} V_2^*`, positive definiteness of
  `S_M = M_2 - M_3^* W - W^* M_3 + W^* M_1 W`, and the explicit inverse representation
  `K_r^{-1} = V_1^{-1} (M_1 - (M_3 - M_1 W) S_M^{-1} (M_3^* - W^* M_1)) V_1^{-*}`;
- orthogonalized inner system `H = I + W^* W = R_H^* R_H`, `Q̃ = [-W; I] R_H^{-1}`,
  compressed mass matrix `M̂ = Q̃^* M Q̃`, and
  `K_r^{-1} = V_1^{-1} M_1 V_1^{-*} - B_r M̂^{-1} B_r^*`;
- spectral bounds `ε_{min,N} = λ_min(M) ≤ λ_min(M̂) ≤ λ_max(M̂) ≤ λ_max(M) = ε_{max,N}` and
  `κ_2(M̂) ≤ κ_2(M) ≤ ε_max / ε_min` (`thm_condition_number_Mhat`);
- inexact inner CG perturbation bounds, Ritz residual bound (`thm_inverse_lanczos_ritz_bound`),
  and Fourier eigenvector recovery (`alg_inverse_lanczos_recovery`).

## Main declarations

- `Papers.arxiv_2609_06965.transverseScaledBasis`, `modewiseRowEquiv`,
  `exists_modewise_perm_top_block_isUnit`, `schurWeight`, `blockNegWId`, `schurComplement`,
  `schurComplement_posDef`, `reducedStiffnessMatrix_inv_eq_explicit`
- `Papers.arxiv_2609_06965.exists_factor_one_add_conjTranspose_mul_self`, `orthoSchurBasis`,
  `compressedMass`, `orthoSchurRightFactor`, `reducedStiffnessMatrix_inv_eq_orthogonalized`
- `Papers.arxiv_2609_06965.thm_condition_number_Mhat`,
  `Papers.arxiv_2609_06965.thm_inverse_lanczos_ritz_bound`,
  `Papers.arxiv_2609_06965.alg_inverse_lanczos_recovery`

## Source correspondence

- `main_arxiv.tex` (Section 4, Eqs. (4.1)–(4.9), Eqs. (4.14)–(4.18)).

## Formalization Notes

None.
-/

public section

open Matrix Finset BigOperators
open scoped ComplexOrder InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2609_06965

/-! ### Block Partition and Modewise Row Permutation -/

section BlockPartition

variable {ι : Type*}

private theorem reducedCurlDiagSqrt_eq [DecidableEq ι] (q : ι → Fin 3 → ℝ) :
    reducedCurlDiagSqrt q = Matrix.diagonal fun ⟨_, ξ⟩ ↦ ((Real.sqrt (normSq q ξ) : ℝ) : ℂ) :=
  reducedCurlDiagSqrt_def q

private theorem transverseBasis1_eq [DecidableEq ι] (q : ι → Fin 3 → ℝ) :
    transverseBasis1 q = Matrix.of fun ⟨c, ξ₁⟩ ξ₂ ↦ if ξ₁ = ξ₂ then
      (((normSq q ξ₁ - q ξ₁ c * (q ξ₁ 0 + q ξ₁ 1 + q ξ₁ 2)) / Real.sqrt (u1Denom q ξ₁) : ℝ) : ℂ)
    else 0 :=
  transverseBasis1_def q

private theorem transverseBasis2_eq [DecidableEq ι] (q : ι → Fin 3 → ℝ) :
    transverseBasis2 q = Matrix.of fun ⟨c, ξ₁⟩ ξ₂ ↦ if ξ₁ = ξ₂ then (((match c with
      | 0 => q ξ₁ 2 - q ξ₁ 1 | 1 => q ξ₁ 0 - q ξ₁ 2 | 2 => q ξ₁ 1 - q ξ₁ 0) /
      Real.sqrt (transverseDenom q ξ₁) : ℝ) : ℂ) else 0 :=
  transverseBasis2_def q

private theorem transverseBasis_eq [DecidableEq ι] (q : ι → Fin 3 → ℝ) :
    transverseBasis q = Matrix.of fun ⟨c, ξ₁⟩ ⟨k, ξ₂⟩ ↦
      match k with | 0 => transverseBasis1 q (c, ξ₁) ξ₂ | 1 => transverseBasis2 q (c, ξ₁) ξ₂ :=
  transverseBasis_def q

private theorem reducedStiffnessMatrix_eq [Fintype ι] [DecidableEq ι]
    (q : ι → Fin 3 → ℝ) (M : Matrix (Fin 3 × ι) (Fin 3 × ι) ℂ) :
    reducedStiffnessMatrix q M = reducedCurlDiagSqrt q * (transverseBasis q)ᴴ * M⁻¹ *
      transverseBasis q * reducedCurlDiagSqrt q :=
  reducedStiffnessMatrix_def q M

private theorem gridPermittivityMatrix_eq
    (N : ℕ) (T : Fin 6 → ℝ) (E : (Fin 6 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) :
    gridPermittivityMatrix N T E = Matrix.of fun ⟨c₁, m₁⟩ ⟨c₂, m₂⟩ ↦
      if m₁ = m₂ then (E (gridPoint6D T N m₁) c₁ c₂ : ℂ) else 0 :=
  gridPermittivityMatrix_def N T E

private theorem pseudospectralMass_eq
    (N : ℕ) (T : Fin 6 → ℝ) (E : (Fin 6 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) :
    pseudospectralMass N T E = blockDft6D N * gridPermittivityMatrix N T E * (blockDft6D N)ᴴ :=
  pseudospectralMass_def N T E

/-- Scaled transverse basis `V = U_r Q_r^{1/2} ∈ ℂ^{3N_F × 2N_F}` (Eq. (4.1a)). -/
@[nolint defsWithUnderscore]
noncomputable def transverseScaledBasis [Fintype ι] [DecidableEq ι] (q : ι → Fin 3 → ℝ) :
    Matrix (Fin 3 × ι) (Fin 2 × ι) ℂ :=
  transverseBasis q * reducedCurlDiagSqrt q

theorem transverseScaledBasis_def [Fintype ι] [DecidableEq ι] (q : ι → Fin 3 → ℝ) :
    transverseScaledBasis q = transverseBasis q * reducedCurlDiagSqrt q := by rfl

@[simp]
theorem transverseScaledBasis_apply [Fintype ι] [DecidableEq ι]
    (q : ι → Fin 3 → ℝ) (r : Fin 3 × ι) (j : Fin 2 × ι) :
    transverseScaledBasis q r j =
      transverseBasis q r j * ((Real.sqrt (normSq q j.2) : ℝ) : ℂ) := by
  rw [transverseScaledBasis_def, Matrix.mul_apply, reducedCurlDiagSqrt_eq]
  simp only [Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]

/-- Modewise row permutation equivalence `(Fin 2 × ι) ⊕ ι ≃ Fin 3 × ι` induced by
`σ : ι → Equiv.Perm (Fin 3)`. -/
@[nolint defsWithUnderscore]
def modewiseRowEquiv (σ : ι → Equiv.Perm (Fin 3)) : (Fin 2 × ι) ⊕ ι ≃ Fin 3 × ι where
  toFun
    | Sum.inl (r, ξ) => (σ ξ r.castSucc, ξ)
    | Sum.inr ξ => (σ ξ 2, ξ)
  invFun := fun (c, ξ) ↦
    let i := (σ ξ).symm c
    if h : i.val < 2 then Sum.inl (⟨i.val, h⟩, ξ) else Sum.inr ξ
  left_inv
    | Sum.inl (r, ξ) => by simp [Fin.val_castSucc, r.isLt]
    | Sum.inr ξ => by simp
  right_inv := fun (c, ξ) ↦ by
    dsimp only
    split_ifs with h
    · have hi : (⟨((σ ξ).symm c).val, h⟩ : Fin 2).castSucc = (σ ξ).symm c := by ext; simp
      simp [hi]
    · have hi : (2 : Fin 3) = (σ ξ).symm c := by
        ext; have hlt := ((σ ξ).symm c).isLt; dsimp; omega
      simp [hi]

@[simp]
theorem modewiseRowEquiv_apply_inl (σ : ι → Equiv.Perm (Fin 3)) (r : Fin 2) (ξ : ι) :
    modewiseRowEquiv σ (Sum.inl (r, ξ)) = (σ ξ r.castSucc, ξ) := by rfl

@[simp]
theorem modewiseRowEquiv_apply_inr (σ : ι → Equiv.Perm (Fin 3)) (ξ : ι) :
    modewiseRowEquiv σ (Sum.inr ξ) = (σ ξ 2, ξ) := by rfl

/-- Top block `V_1 ∈ ℂ^{α × 2N_F}` after row partition `e : α ⊕ β ≃ Fin 3 × ι`
(Eq. (4.1a)). -/
@[nolint defsWithUnderscore]
noncomputable def permutedTopBasis [Fintype ι] [DecidableEq ι] {α β : Type*}
    (q : ι → Fin 3 → ℝ) (e : α ⊕ β ≃ Fin 3 × ι) : Matrix α (Fin 2 × ι) ℂ :=
  Matrix.of fun a j ↦ transverseScaledBasis q (e (Sum.inl a)) j

theorem permutedTopBasis_def [Fintype ι] [DecidableEq ι] {α β : Type*}
    (q : ι → Fin 3 → ℝ) (e : α ⊕ β ≃ Fin 3 × ι) :
    permutedTopBasis q e = Matrix.of fun a j ↦ transverseScaledBasis q (e (Sum.inl a)) j := by rfl

@[simp]
theorem permutedTopBasis_apply [Fintype ι] [DecidableEq ι] {α β : Type*}
    (q : ι → Fin 3 → ℝ) (e : α ⊕ β ≃ Fin 3 × ι) (a : α) (j : Fin 2 × ι) :
    permutedTopBasis q e a j = transverseScaledBasis q (e (Sum.inl a)) j := by rfl

/-- Bottom block `V_2 ∈ ℂ^{β × 2N_F}` after row partition `e : α ⊕ β ≃ Fin 3 × ι`
(Eq. (4.1a)). -/
@[nolint defsWithUnderscore]
noncomputable def permutedBottomBasis [Fintype ι] [DecidableEq ι] {α β : Type*}
    (q : ι → Fin 3 → ℝ) (e : α ⊕ β ≃ Fin 3 × ι) : Matrix β (Fin 2 × ι) ℂ :=
  Matrix.of fun b j ↦ transverseScaledBasis q (e (Sum.inr b)) j

theorem permutedBottomBasis_def [Fintype ι] [DecidableEq ι] {α β : Type*}
    (q : ι → Fin 3 → ℝ) (e : α ⊕ β ≃ Fin 3 × ι) :
    permutedBottomBasis q e =
      Matrix.of fun b j ↦ transverseScaledBasis q (e (Sum.inr b)) j := by rfl

@[simp]
theorem permutedBottomBasis_apply [Fintype ι] [DecidableEq ι] {α β : Type*}
    (q : ι → Fin 3 → ℝ) (e : α ⊕ β ≃ Fin 3 × ι) (b : β) (j : Fin 2 × ι) :
    permutedBottomBasis q e b j = transverseScaledBasis q (e (Sum.inr b)) j := by rfl

/-- Top-left mass block `M_1 ∈ ℂ^{α × α}` (Eq. (4.1b)). -/
@[nolint defsWithUnderscore]
def permutedMassTopLeft {α β : Type*} (M : Matrix (Fin 3 × ι) (Fin 3 × ι) ℂ)
    (e : α ⊕ β ≃ Fin 3 × ι) : Matrix α α ℂ :=
  Matrix.of fun a₁ a₂ ↦ M (e (Sum.inl a₁)) (e (Sum.inl a₂))

@[simp]
theorem permutedMassTopLeft_apply {α β : Type*} (M : Matrix (Fin 3 × ι) (Fin 3 × ι) ℂ)
    (e : α ⊕ β ≃ Fin 3 × ι) (a₁ a₂ : α) :
    permutedMassTopLeft M e a₁ a₂ = M (e (Sum.inl a₁)) (e (Sum.inl a₂)) := by rfl

/-- Bottom-right mass block `M_2 ∈ ℂ^{β × β}` (Eq. (4.1b)). -/
@[nolint defsWithUnderscore]
def permutedMassBottomRight {α β : Type*} (M : Matrix (Fin 3 × ι) (Fin 3 × ι) ℂ)
    (e : α ⊕ β ≃ Fin 3 × ι) : Matrix β β ℂ :=
  Matrix.of fun b₁ b₂ ↦ M (e (Sum.inr b₁)) (e (Sum.inr b₂))

@[simp]
theorem permutedMassBottomRight_apply {α β : Type*} (M : Matrix (Fin 3 × ι) (Fin 3 × ι) ℂ)
    (e : α ⊕ β ≃ Fin 3 × ι) (b₁ b₂ : β) :
    permutedMassBottomRight M e b₁ b₂ = M (e (Sum.inr b₁)) (e (Sum.inr b₂)) := by rfl

/-- Top-right mass block `M_3 ∈ ℂ^{α × β}` (Eq. (4.1b)). -/
@[nolint defsWithUnderscore]
def permutedMassTopRight {α β : Type*} (M : Matrix (Fin 3 × ι) (Fin 3 × ι) ℂ)
    (e : α ⊕ β ≃ Fin 3 × ι) : Matrix α β ℂ :=
  Matrix.of fun a b ↦ M (e (Sum.inl a)) (e (Sum.inr b))

@[simp]
theorem permutedMassTopRight_apply {α β : Type*} (M : Matrix (Fin 3 × ι) (Fin 3 × ι) ℂ)
    (e : α ⊕ β ≃ Fin 3 × ι) (a : α) (b : β) :
    permutedMassTopRight M e a b = M (e (Sum.inl a)) (e (Sum.inr b)) := by rfl

private lemma transverseBasis_mode_eq_ofReal [DecidableEq ι] (q : ι → Fin 3 → ℝ) (ξ : ι) :
    ∃ r : Fin 2 → Fin 3 → ℝ, ∀ k c, transverseBasis q (c, ξ) (k, ξ) = (r k c : ℂ) := by
  refine ⟨fun k c ↦ match k with
    | 0 => (normSq q ξ - q ξ c * (q ξ 0 + q ξ 1 + q ξ 2)) / Real.sqrt (u1Denom q ξ)
    | 1 => (match c with
        | 0 => q ξ 2 - q ξ 1
        | 1 => q ξ 0 - q ξ 2
        | 2 => q ξ 1 - q ξ 0) / Real.sqrt (transverseDenom q ξ), fun k c ↦ ?_⟩
  rw [transverseBasis_eq, transverseBasis1_eq, transverseBasis2_eq]
  fin_cases k <;> fin_cases c <;> simp

/-- Existence of a modewise row permutation making the top `2 × 2` block of `V = U_r Q_r^{1/2}`
nonsingular at every retained mode `ξ` under `NonParallelAllOnes q`. -/
theorem exists_modewise_perm_top_block_isUnit [Fintype ι] [DecidableEq ι]
    {q : ι → Fin 3 → ℝ} (hq : NonParallelAllOnes q) (ξ : ι) :
    ∃ σ : Equiv.Perm (Fin 3),
      IsUnit (Matrix.of fun (r k : Fin 2) ↦ transverseScaledBasis q (σ r.castSucc, ξ) (k, ξ)) := by
  obtain ⟨r, hr⟩ := transverseBasis_mode_eq_ofReal q ξ
  let a := r 0
  let b := r 1
  have h_entry (k₁ k₂ : Fin 2) :
      ∑ c : Fin 3, star (transverseBasis q (c, ξ) (k₁, ξ)) *
        transverseBasis q (c, ξ) (k₂, ξ) = if k₁ = k₂ then 1 else 0 := by
    have h := congrFun (congrFun (transverseBasis_conjTranspose_mul_self hq) (k₁, ξ)) (k₂, ξ)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.conjTranspose_apply,
      Matrix.one_apply, Prod.mk.injEq, and_true] at h
    have hcol (c : Fin 3) :
        (∑ ξ' : ι, star (transverseBasis q (c, ξ') (k₁, ξ)) *
          transverseBasis q (c, ξ') (k₂, ξ)) =
        star (transverseBasis q (c, ξ) (k₁, ξ)) * transverseBasis q (c, ξ) (k₂, ξ) := by
      refine Finset.sum_eq_single ξ (fun ξ' _ hξ ↦ ?_) (fun hm ↦ absurd (Finset.mem_univ ξ) hm)
      rw [transverseBasis_eq, transverseBasis1_eq, transverseBasis2_eq]
      fin_cases k₁ <;> simp [hξ]
    calc
      ∑ c : Fin 3, star (transverseBasis q (c, ξ) (k₁, ξ)) * transverseBasis q (c, ξ) (k₂, ξ)
          = ∑ c : Fin 3, ∑ ξ' : ι, star (transverseBasis q (c, ξ') (k₁, ξ)) *
              transverseBasis q (c, ξ') (k₂, ξ) := Finset.sum_congr rfl fun c _ ↦ (hcol c).symm
      _ = if k₁ = k₂ then 1 else 0 := h
  have hre (k₁ k₂ : Fin 2) :
      ∑ c : Fin 3, r k₁ c * r k₂ c = if k₁ = k₂ then (1 : ℝ) else 0 := by
    have h := congrArg Complex.re (h_entry k₁ k₂)
    simp only [hr, RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      ← Complex.ofReal_sum, Complex.ofReal_re] at h
    split_ifs at h ⊢ <;> simpa using h
  have hnorm_a : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1 := by
    have h := hre 0 0; simp only [Fin.sum_univ_three, ↓reduceIte] at h; nlinarith
  have hnorm_b : b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 = 1 := by
    have h := hre 1 1; simp only [Fin.sum_univ_three, ↓reduceIte] at h; nlinarith
  have hdot_ab : a 0 * b 0 + a 1 * b 1 + a 2 * b 2 = 0 := by
    have h := hre 0 1; simpa [Fin.sum_univ_three] using h
  have hlagrange :
      (a 0 * b 1 - a 1 * b 0) ^ 2 + (a 0 * b 2 - a 2 * b 0) ^ 2 +
        (a 2 * b 1 - a 1 * b 2) ^ 2 = 1 := by
    nlinarith [hnorm_a, hnorm_b, hdot_ab,
      sq (a 0 * b 1 - a 1 * b 0), sq (a 0 * b 2 - a 2 * b 0), sq (a 2 * b 1 - a 1 * b 2)]
  have hsqrt_ne : (Real.sqrt (normSq q ξ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (normSq_pos hq ξ)).ne'
  have hunit_of (σ : Equiv.Perm (Fin 3))
      (hdet : a (σ 0) * b (σ 1) - a (σ 1) * b (σ 0) ≠ 0) :
      IsUnit (Matrix.of fun (r k : Fin 2) ↦ transverseScaledBasis q (σ r.castSucc, ξ) (k, ξ)) := by
    refine (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit ?_)
    have hr0 : ((0 : Fin 2).castSucc : Fin 3) = 0 := rfl
    have hr1 : ((1 : Fin 2).castSucc : Fin 3) = 1 := rfl
    simp only [Matrix.det_fin_two, Matrix.of_apply, transverseScaledBasis_apply, hr0, hr1, hr]
    have heq : (a (σ 0) : ℂ) * ↑(Real.sqrt (normSq q ξ)) *
        ((b (σ 1) : ℂ) * ↑(Real.sqrt (normSq q ξ))) -
        (b (σ 0) : ℂ) * ↑(Real.sqrt (normSq q ξ)) *
        ((a (σ 1) : ℂ) * ↑(Real.sqrt (normSq q ξ))) =
        ((a (σ 0) * b (σ 1) - a (σ 1) * b (σ 0) : ℝ) : ℂ) *
        (↑(Real.sqrt (normSq q ξ)) * ↑(Real.sqrt (normSq q ξ))) := by push_cast; ring
    rw [heq]
    exact mul_ne_zero (by exact_mod_cast hdet) (mul_ne_zero hsqrt_ne hsqrt_ne)
  by_cases h01 : a 0 * b 1 - a 1 * b 0 ≠ 0
  · exact ⟨Equiv.refl _, hunit_of (Equiv.refl _) h01⟩
  · by_cases h02 : a 0 * b 2 - a 2 * b 0 ≠ 0
    · exact ⟨Equiv.swap 1 2, hunit_of (Equiv.swap 1 2) (by
        have hs0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
        have hs1 : (Equiv.swap (1 : Fin 3) 2) 1 = 2 := by decide
        simpa [hs0, hs1] using h02)⟩
    · have h12 : a 2 * b 1 - a 1 * b 2 ≠ 0 := by
        push Not at h01 h02
        intro h120
        rw [h01, h02, h120] at hlagrange
        norm_num at hlagrange
      exact ⟨Equiv.swap 0 2, hunit_of (Equiv.swap 0 2) (by
        have hs0 : (Equiv.swap (0 : Fin 3) 2) 0 = 2 := by decide
        have hs1 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by decide
        simpa [hs0, hs1] using h12)⟩

/-- Global nonsingularity of `V_1 = permutedTopBasis q (modewiseRowEquiv σ)` when each modewise
`2 × 2` top block is nonsingular. -/
theorem isUnit_permutedTopBasis_modewiseRowEquiv [Fintype ι] [DecidableEq ι]
    (q : ι → Fin 3 → ℝ) (σ : ι → Equiv.Perm (Fin 3))
    (hσ : ∀ ξ : ι, IsUnit (Matrix.of fun (r k : Fin 2) ↦
      transverseScaledBasis q (σ ξ r.castSucc, ξ) (k, ξ))) :
    IsUnit (permutedTopBasis q (modewiseRowEquiv σ)) := by
  let B : ι → Matrix (Fin 2) (Fin 2) ℂ := fun ξ ↦
    Matrix.of fun r k ↦ transverseScaledBasis q (σ ξ r.castSucc, ξ) (k, ξ)
  let V1inv : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ :=
    Matrix.of fun ⟨k, ξ₁⟩ ⟨r, ξ₂⟩ ↦ if ξ₁ = ξ₂ then (B ξ₁)⁻¹ k r else 0
  have hentry (r : Fin 2) (ξ₁ : ι) (k : Fin 2) (ξ₂ : ι) :
      permutedTopBasis q (modewiseRowEquiv σ) (r, ξ₁) (k, ξ₂) =
        if ξ₁ = ξ₂ then B ξ₁ r k else 0 := by
    simp only [permutedTopBasis_apply, modewiseRowEquiv_apply_inl, transverseScaledBasis_apply, B,
      Matrix.of_apply]
    by_cases hξ : ξ₁ = ξ₂
    · subst hξ; simp
    · rw [transverseBasis_eq, transverseBasis1_eq, transverseBasis2_eq]
      fin_cases k <;> simp [hξ]
  have hmul : permutedTopBasis q (modewiseRowEquiv σ) * V1inv = 1 := by
    ext ⟨r₁, ξ₁⟩ ⟨r₂, ξ₂⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, hentry, V1inv, Matrix.of_apply,
      Matrix.one_apply, Prod.mk.injEq]
    by_cases hξ : ξ₁ = ξ₂
    · subst hξ
      simp only [and_true]
      have hB : B ξ₁ * (B ξ₁)⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hσ ξ₁))
      simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hB r₁) r₂
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hξ]
      refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun ξ _ ↦ ?_
      by_cases h1 : ξ₁ = ξ
      · subst h1; simp [hξ]
      · simp [h1]
  have hd := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_one] at hd
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_left (hd ▸ isUnit_one))

end BlockPartition

/-! ### Schur Weight, Positive-Definite Schur Complement, and Explicit Inverse -/

section ExplicitInverse

/-- Schur coupling weight `W = V_1^{-*} V_2^* ∈ ℂ^{α × β}` (`V₁ : Matrix α α ℂ`). -/
@[nolint defsWithUnderscore]
noncomputable def schurWeight {α β : Type*} [Fintype α] [DecidableEq α]
    (V₁ : Matrix α α ℂ) (V₂ : Matrix β α ℂ) : Matrix α β ℂ :=
  V₁⁻¹ᴴ * V₂ᴴ

theorem schurWeight_def {α β : Type*} [Fintype α] [DecidableEq α]
    (V₁ : Matrix α α ℂ) (V₂ : Matrix β α ℂ) :
    schurWeight V₁ V₂ = V₁⁻¹ᴴ * V₂ᴴ := by rfl

@[simp]
theorem schurWeight_apply {α β : Type*} [Fintype α] [DecidableEq α]
    (V₁ : Matrix α α ℂ) (V₂ : Matrix β α ℂ) (a : α) (b : β) :
    schurWeight V₁ V₂ a b = ∑ j : α, V₁⁻¹ᴴ a j * V₂ᴴ j b := by
  rw [schurWeight_def, Matrix.mul_apply]

/-- Block matrix `[-W; I] ∈ ℂ^{(α ⊕ β) × β}` appearing in Eq. (4.2b) and
Eq. (4.6). -/
@[nolint defsWithUnderscore]
def blockNegWId {α β : Type*} [DecidableEq β] (W : Matrix α β ℂ) : Matrix (α ⊕ β) β ℂ :=
  Matrix.of fun r b ↦
    match r with
    | Sum.inl a => -W a b
    | Sum.inr b' => (1 : Matrix β β ℂ) b' b

theorem blockNegWId_def {α β : Type*} [DecidableEq β] (W : Matrix α β ℂ) :
    blockNegWId W = Matrix.of fun r b ↦
      match r with
      | Sum.inl a => -W a b
      | Sum.inr b' => (1 : Matrix β β ℂ) b' b := by rfl

@[simp]
theorem blockNegWId_apply_inl {α β : Type*} [DecidableEq β] (W : Matrix α β ℂ) (a : α) (b : β) :
    blockNegWId W (Sum.inl a) b = -W a b := by rfl

@[simp]
theorem blockNegWId_apply_inr {α β : Type*} [DecidableEq β] (W : Matrix α β ℂ) (b' b : β) :
    blockNegWId W (Sum.inr b') b = if b' = b then 1 else 0 :=
  Matrix.one_apply

theorem blockNegWId_conjTranspose_mul_self {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (W : Matrix α β ℂ) :
    (blockNegWId W)ᴴ * blockNegWId W = 1 + Wᴴ * W := by
  ext b₁ b₂
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.conjTranspose_apply,
    blockNegWId_apply_inl, blockNegWId_apply_inr, star_neg, neg_mul_neg,
    apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.add_apply, Matrix.one_apply]
  abel

theorem blockNegWId_mulVec_injective {α β : Type*} [Fintype β] [DecidableEq β]
    (W : Matrix α β ℂ) :
    Function.Injective (blockNegWId W).mulVec := by
  intro x y hxy
  ext b
  simpa [mulVec, dotProduct, Fintype.sum_sum_type] using congrFun hxy (Sum.inr b)

/-- Mass Schur complement `S_M = M_2 - M_3^* W - W^* M_3 + W^* M_1 W ∈ ℂ^{β × β}`
(Eq. (4.2b)). -/
@[nolint defsWithUnderscore]
def schurComplement {α β : Type*} [Fintype α]
    (M₁ : Matrix α α ℂ) (M₂ : Matrix β β ℂ) (M₃ : Matrix α β ℂ) (W : Matrix α β ℂ) :
    Matrix β β ℂ :=
  M₂ - M₃ᴴ * W - Wᴴ * M₃ + Wᴴ * M₁ * W

theorem schurComplement_def {α β : Type*} [Fintype α]
    (M₁ : Matrix α α ℂ) (M₂ : Matrix β β ℂ) (M₃ : Matrix α β ℂ) (W : Matrix α β ℂ) :
    schurComplement M₁ M₂ M₃ W = M₂ - M₃ᴴ * W - Wᴴ * M₃ + Wᴴ * M₁ * W := by rfl

/-- Factorization `S_M = [-W^*, I] [[M_1, M_3], [M_3^*, M_2]] [-W; I]` (Eq. (4.2b)). -/
theorem schurComplement_eq_conjTranspose_fromBlocks_mul {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq β]
    (M₁ : Matrix α α ℂ) (M₂ : Matrix β β ℂ) (M₃ : Matrix α β ℂ) (W : Matrix α β ℂ) :
    schurComplement M₁ M₂ M₃ W =
      (blockNegWId W)ᴴ * Matrix.fromBlocks M₁ M₃ M₃ᴴ M₂ * blockNegWId W := by
  ext b₁ b₂
  simp only [schurComplement_def, sub_eq_add_neg, Matrix.add_apply, Matrix.neg_apply,
    Matrix.mul_apply, Fintype.sum_sum_type, Matrix.conjTranspose_apply,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, blockNegWId_apply_inl, blockNegWId_apply_inr, star_neg,
    apply_ite star, star_one, star_zero, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_neg, neg_mul,
    Finset.sum_neg_distrib]
  simp only [add_mul, Finset.sum_add_distrib]
  norm_num
  simp_rw [Finset.sum_mul]
  abel

private lemma posDef_reindex {m n : Type*}
    {M : Matrix n n ℂ} (hM : M.PosDef) (e : n ≃ m) :
    (M.reindex e e).PosDef := by
  simpa [Matrix.reindex_apply] using hM.submatrix e.symm.injective

private lemma reindex_eq_fromBlocks_of_isHermitian {ι α β : Type*}
    {M : Matrix (Fin 3 × ι) (Fin 3 × ι) ℂ} (hM : M.IsHermitian) (e : α ⊕ β ≃ Fin 3 × ι) :
    M.reindex e.symm e.symm =
      Matrix.fromBlocks (permutedMassTopLeft M e) (permutedMassTopRight M e)
        (permutedMassTopRight M e)ᴴ (permutedMassBottomRight M e) := by
  ext r₁ r₂
  rcases r₁ with a₁ | b₁ <;> rcases r₂ with a₂ | b₂
  · simp [Matrix.reindex_apply, permutedMassTopLeft_apply]
  · simp [Matrix.reindex_apply, permutedMassTopRight_apply]
  · simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.fromBlocks_apply₂₁,
      Matrix.conjTranspose_apply, permutedMassTopRight_apply]
    simpa [Matrix.conjTranspose_apply] using
      (congrFun (congrFun hM.eq (e (Sum.inr b₁))) (e (Sum.inl a₂))).symm
  · simp [Matrix.reindex_apply, permutedMassBottomRight_apply]

/-- Positive definiteness of the mass Schur complement `S_M` (Eq. (4.2b)). -/
theorem schurComplement_posDef {ι α β : Type*} [Fintype α] [Finite β]
    {M : Matrix (Fin 3 × ι) (Fin 3 × ι) ℂ} (hM : M.PosDef)
    (e : α ⊕ β ≃ Fin 3 × ι) (W : Matrix α β ℂ) :
    (schurComplement (permutedMassTopLeft M e) (permutedMassBottomRight M e)
      (permutedMassTopRight M e) W).PosDef := by
  classical
  have := Fintype.ofFinite β
  rw [schurComplement_eq_conjTranspose_fromBlocks_mul,
    ← reindex_eq_fromBlocks_of_isHermitian hM.isHermitian e]
  exact (posDef_reindex hM e.symm).conjTranspose_mul_mul_same (blockNegWId_mulVec_injective W)

/-- **Explicit inverse representation** (Eq. (4.2a)):
`K_r^{-1} = V_1^{-1} (M_1 - (M_3 - M_1 W) S_M^{-1} (M_3^* - W^* M_1)) V_1^{-*}`. -/
theorem reducedStiffnessMatrix_inv_eq_explicit {ι β : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
    {q : ι → Fin 3 → ℝ} {M : Matrix (Fin 3 × ι) (Fin 3 × ι) ℂ} (hM : M.PosDef)
    (e : (Fin 2 × ι) ⊕ β ≃ Fin 3 × ι)
    (hV₁ : IsUnit (permutedTopBasis q e)) :
    let V₁ := permutedTopBasis q e
    let V₂ := permutedBottomBasis q e
    let M₁ := permutedMassTopLeft M e
    let M₂ := permutedMassBottomRight M e
    let M₃ := permutedMassTopRight M e
    let W := schurWeight V₁ V₂
    let S_M := schurComplement M₁ M₂ M₃ W
    (reducedStiffnessMatrix q M)⁻¹ =
      V₁⁻¹ * (M₁ - (M₃ - M₁ * W) * S_M⁻¹ * (M₃ᴴ - Wᴴ * M₁)) * V₁⁻¹ᴴ := by
  set V₁ := permutedTopBasis q e
  set V₂ := permutedBottomBasis q e
  set M₁ := permutedMassTopLeft M e
  set M₂ := permutedMassBottomRight M e
  set M₃ := permutedMassTopRight M e
  set W := schurWeight V₁ V₂
  set S_M := schurComplement M₁ M₂ M₃ W
  set X := V₁⁻¹ * (M₁ - (M₃ - M₁ * W) * S_M⁻¹ * (M₃ᴴ - Wᴴ * M₁)) * V₁⁻¹ᴴ
  change (reducedStiffnessMatrix q M)⁻¹ = X
  have hS_pos : S_M.PosDef := schurComplement_posDef hM e W
  have hV₁_det : IsUnit V₁.det := (Matrix.isUnit_iff_isUnit_det V₁).mp hV₁
  have hS_det : IsUnit S_M.det := (Matrix.isUnit_iff_isUnit_det S_M).mp hS_pos.isUnit
  have hV₁H_mul_invH : V₁ᴴ * V₁⁻¹ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, Matrix.nonsing_inv_mul V₁ hV₁_det, Matrix.conjTranspose_one]
  have hV₁H_W : V₁ᴴ * W = V₂ᴴ := by
    have hW : W = V₁⁻¹ᴴ * V₂ᴴ := schurWeight_def V₁ V₂
    rw [hW, ← Matrix.mul_assoc, hV₁H_mul_invH, Matrix.one_mul]
  have hWH_V₁ : Wᴴ * V₁ = V₂ := by
    simpa [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hV₁H_W
  set Φ₂ : Matrix β (Fin 2 × ι) ℂ := S_M⁻¹ * (Wᴴ * M₁ - M₃ᴴ) * V₁⁻¹ᴴ
  set Φ₁ : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ := V₁⁻¹ᴴ - W * Φ₂
  have hV₁X : V₁ * X = (M₁ - (M₃ - M₁ * W) * S_M⁻¹ * (M₃ᴴ - Wᴴ * M₁)) * V₁⁻¹ᴴ := by
    simp only [X, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv V₁ hV₁_det, Matrix.one_mul]
  have h_eq1 : M₁ * Φ₁ + M₃ * Φ₂ = V₁ * X := by
    have h1 : M₁ * Φ₁ + M₃ * Φ₂ = M₁ * V₁⁻¹ᴴ + (M₃ - M₁ * W) * Φ₂ := by
      simp only [Φ₁, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
    have hneg : Wᴴ * M₁ - M₃ᴴ = -(M₃ᴴ - Wᴴ * M₁) := (neg_sub _ _).symm
    rw [h1, hV₁X]
    simp only [Φ₂, hneg, Matrix.mul_neg, Matrix.neg_mul, Matrix.sub_mul, Matrix.mul_assoc]
    abel_nf
  have h_eq2 : M₃ᴴ * Φ₁ + M₂ * Φ₂ = V₂ * X := by
    have hSΦ₂ : S_M * Φ₂ = (Wᴴ * M₁ - M₃ᴴ) * V₁⁻¹ᴴ := by
      simp only [Φ₂, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv S_M hS_det, Matrix.one_mul]
    have hdiff : M₃ᴴ * Φ₁ + M₂ * Φ₂ - Wᴴ * (M₁ * Φ₁ + M₃ * Φ₂) = 0 := by
      have hexp : M₃ᴴ * Φ₁ + M₂ * Φ₂ - Wᴴ * (M₁ * Φ₁ + M₃ * Φ₂) =
          (M₃ᴴ - Wᴴ * M₁) * V₁⁻¹ᴴ + S_M * Φ₂ := by
        simp only [Φ₁, S_M, schurComplement_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add,
          Matrix.add_mul, Matrix.mul_assoc]
        abel
      rw [hexp, hSΦ₂, ← Matrix.add_mul]; simp
    rw [← hWH_V₁, Matrix.mul_assoc, ← h_eq1]
    exact sub_eq_zero.mp hdiff
  have h_eq3 : V₁ᴴ * Φ₁ + V₂ᴴ * Φ₂ = 1 := by
    have h1 : V₁ᴴ * Φ₁ + V₂ᴴ * Φ₂ = V₁ᴴ * V₁⁻¹ᴴ + (V₂ᴴ - V₁ᴴ * W) * Φ₂ := by
      simp only [Φ₁, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel
    rw [h1, hV₁H_mul_invH, hV₁H_W, sub_self, Matrix.zero_mul, add_zero]
  let Φ : Matrix ((Fin 2 × ι) ⊕ β) (Fin 2 × ι) ℂ := Matrix.of fun r j ↦
    match r with | Sum.inl a => Φ₁ a j | Sum.inr b => Φ₂ b j
  let Ve : Matrix ((Fin 2 × ι) ⊕ β) (Fin 2 × ι) ℂ :=
    (transverseScaledBasis q).reindex e.symm (Equiv.refl _)
  let Me : Matrix ((Fin 2 × ι) ⊕ β) ((Fin 2 × ι) ⊕ β) ℂ := M.reindex e.symm e.symm
  have hMeΦ : Me * Φ = Ve * X := by
    rw [show Me = Matrix.fromBlocks M₁ M₃ M₃ᴴ M₂ from
      reindex_eq_fromBlocks_of_isHermitian hM.isHermitian e]
    ext r j
    cases r with
    | inl a => simpa [Φ, Ve, V₁, Matrix.mul_apply, Fintype.sum_sum_type] using
        congrFun (congrFun h_eq1 a) j
    | inr b => simpa [Φ, Ve, V₂, Matrix.mul_apply, Fintype.sum_sum_type] using
        congrFun (congrFun h_eq2 b) j
  have hVeΦ : Veᴴ * Φ = 1 := by
    ext j₁ j₂
    simpa [Φ, Ve, V₁, V₂, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.conjTranspose_apply] using
      congrFun (congrFun h_eq3 j₁) j₂
  have hMe_det : IsUnit Me.det :=
    (Matrix.isUnit_iff_isUnit_det Me).mp (posDef_reindex hM e.symm).isUnit
  have hΦ_eq : Φ = Me⁻¹ * (Ve * X) := by
    rw [← hMeΦ, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul Me hMe_det, Matrix.one_mul]
  have hKr_eq : reducedStiffnessMatrix q M = Veᴴ * Me⁻¹ * Ve := by
    have hMinv_e : Me⁻¹ = M⁻¹.reindex e.symm e.symm := Matrix.inv_reindex e.symm e.symm M
    have hKr_V : reducedStiffnessMatrix q M =
        (transverseScaledBasis q)ᴴ * M⁻¹ * transverseScaledBasis q := by
      rw [reducedStiffnessMatrix_eq]
      simp only [transverseScaledBasis_def, Matrix.conjTranspose_mul,
        reducedCurlDiagSqrt_conjTranspose, Matrix.mul_assoc]
    rw [hKr_V]
    ext j₁ j₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Ve, hMinv_e,
      Matrix.reindex_apply, Equiv.symm_symm, Equiv.refl_symm, Finset.sum_mul]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Equiv.sum_comp e]
    rfl
  refine Matrix.inv_eq_right_inv ?_
  rw [hKr_eq, Matrix.mul_assoc, Matrix.mul_assoc, ← hΦ_eq, hVeΦ]

end ExplicitInverse

/-! ### Orthogonalized Inner System
(Eqs. (4.6)–(4.9)) -/

section OrthogonalizedInnerSystem

/-- `H = I + W^* W` is Hermitian positive definite (Eq. (4.6)). -/
theorem one_add_conjTranspose_mul_self_posDef {α β : Type*} [Fintype α] [Finite β] [DecidableEq β]
    (W : Matrix α β ℂ) :
    (1 + Wᴴ * W).PosDef := by
  have := Fintype.ofFinite β
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun v hv ↦ ?_⟩
  · exact Matrix.isHermitian_one.add (Matrix.isHermitian_conjTranspose_mul_self W)
  · rw [add_mulVec, one_mulVec, dotProduct_add]
    have h1 : 0 < star v ⬝ᵥ v := by simpa using Matrix.PosDef.one.dotProduct_mulVec_pos hv
    have h2 : 0 ≤ star v ⬝ᵥ ((Wᴴ * W) *ᵥ v) :=
      (Matrix.posSemidef_conjTranspose_mul_self W).dotProduct_mulVec_nonneg v
    exact add_pos_of_pos_of_nonneg h1 h2

/-- Existence and uniqueness of the upper-triangular Cholesky factor `R_H` with positive real
diagonal satisfying `R_H^* R_H = I + W^* W` and `IsUnit R_H` (Eq. (4.6)). -/
theorem exists_factor_one_add_conjTranspose_mul_self {α β : Type*}
    [Fintype α] [Fintype β] [LinearOrder β] (W : Matrix α β ℂ) :
    ∃! R_H : Matrix β β ℂ,
      R_H.IsUpperTriangular ∧ (∀ i : β, 0 < R_H i i) ∧
      IsUnit R_H ∧ R_Hᴴ * R_H = 1 + Wᴴ * W := by
  have hH : (1 + Wᴴ * W).PosDef := one_add_conjTranspose_mul_self_posDef W
  obtain ⟨R_H, ⟨hUt, hdiag, hgram⟩, huniq⟩ :=
    hH.existsUnique_isUpperTriangular_conjTranspose_mul_self
  refine ⟨R_H, ⟨hUt, hdiag, hH.isUnit_of_eq_conjTranspose_mul_self hgram.symm, hgram⟩, ?_⟩
  rintro R' ⟨hUt', hdiag', _, hgram'⟩
  exact huniq R' ⟨hUt', hdiag', hgram'⟩

/-- Orthogonalized block basis `Q̃ = [-W; I] R_H^{-1} ∈ ℂ^{(α ⊕ β) × β}`
(Eq. (4.6)). -/
@[nolint defsWithUnderscore]
noncomputable def orthoSchurBasis {α β : Type*} [Fintype β] [DecidableEq β]
    (W : Matrix α β ℂ) (R_H : Matrix β β ℂ) : Matrix (α ⊕ β) β ℂ :=
  blockNegWId W * R_H⁻¹

theorem orthoSchurBasis_def {α β : Type*} [Fintype β] [DecidableEq β]
    (W : Matrix α β ℂ) (R_H : Matrix β β ℂ) :
    orthoSchurBasis W R_H = blockNegWId W * R_H⁻¹ := by rfl

@[simp]
theorem orthoSchurBasis_apply {α β : Type*} [Fintype β] [DecidableEq β]
    (W : Matrix α β ℂ) (R_H : Matrix β β ℂ) (r : α ⊕ β) (b : β) :
    orthoSchurBasis W R_H r b = ∑ b' : β, blockNegWId W r b' * R_H⁻¹ b' b := by
  rw [orthoSchurBasis_def, Matrix.mul_apply]

/-- Orthogonally compressed mass matrix `M̂ = Q̃^* M Q̃ ∈ ℂ^{β × β}` (Eq. (4.7)). -/
@[nolint defsWithUnderscore]
noncomputable def compressedMass {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (M : Matrix (α ⊕ β) (α ⊕ β) ℂ) (W : Matrix α β ℂ) (R_H : Matrix β β ℂ) :
    Matrix β β ℂ :=
  (orthoSchurBasis W R_H)ᴴ * M * orthoSchurBasis W R_H

theorem compressedMass_def {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (M : Matrix (α ⊕ β) (α ⊕ β) ℂ) (W : Matrix α β ℂ) (R_H : Matrix β β ℂ) :
    compressedMass M W R_H = (orthoSchurBasis W R_H)ᴴ * M * orthoSchurBasis W R_H := by rfl

/-- Right factor `B_r = V_1^{-1} (M_3 - M_1 W) R_H^{-1} ∈ ℂ^{α × β}` in
Eq. (4.9). -/
@[nolint defsWithUnderscore]
noncomputable def orthoSchurRightFactor {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (V₁ : Matrix α α ℂ) (M₁ : Matrix α α ℂ) (M₃ : Matrix α β ℂ)
    (W : Matrix α β ℂ) (R_H : Matrix β β ℂ) : Matrix α β ℂ :=
  V₁⁻¹ * (M₃ - M₁ * W) * R_H⁻¹

theorem orthoSchurRightFactor_def {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (V₁ : Matrix α α ℂ) (M₁ : Matrix α α ℂ) (M₃ : Matrix α β ℂ)
    (W : Matrix α β ℂ) (R_H : Matrix β β ℂ) :
    orthoSchurRightFactor V₁ M₁ M₃ W R_H = V₁⁻¹ * (M₃ - M₁ * W) * R_H⁻¹ := by rfl

/-- Column orthonormality `Q̃^* Q̃ = I` (Eq. (4.6)). -/
theorem orthoSchurBasis_conjTranspose_mul_self {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq β]
    (W : Matrix α β ℂ) {R_H : Matrix β β ℂ} (hR : IsUnit R_H)
    (hHR : R_Hᴴ * R_H = 1 + Wᴴ * W) :
    (orthoSchurBasis W R_H)ᴴ * orthoSchurBasis W R_H = 1 := by
  have hR_det : IsUnit R_H.det := (Matrix.isUnit_iff_isUnit_det R_H).mp hR
  calc
    (orthoSchurBasis W R_H)ᴴ * orthoSchurBasis W R_H
        = R_H⁻¹ᴴ * ((blockNegWId W)ᴴ * blockNegWId W) * R_H⁻¹ := by
            simp only [orthoSchurBasis_def, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = R_H⁻¹ᴴ * (R_Hᴴ * R_H) * R_H⁻¹ := by rw [blockNegWId_conjTranspose_mul_self, ← hHR]
    _ = (R_H * R_H⁻¹)ᴴ * (R_H * R_H⁻¹) := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.mul_nonsing_inv R_H hR_det, Matrix.conjTranspose_one, Matrix.one_mul]

/-- Positive definiteness of the compressed mass matrix `M̂ = Q̃^* M Q̃`. -/
theorem compressedMass_posDef {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {M : Matrix (α ⊕ β) (α ⊕ β) ℂ} (hM : M.PosDef)
    (W : Matrix α β ℂ) {R_H : Matrix β β ℂ} (hR : IsUnit R_H)
    (hHR : R_Hᴴ * R_H = 1 + Wᴴ * W) :
    (compressedMass M W R_H).PosDef := by
  have hQ_orth := orthoSchurBasis_conjTranspose_mul_self W hR hHR
  rw [compressedMass_def]
  refine hM.conjTranspose_mul_mul_same fun x y hxy ↦ ?_
  have h1 := congrArg (fun z ↦ (orthoSchurBasis W R_H)ᴴ *ᵥ z) hxy
  simpa only [mulVec_mulVec, hQ_orth, one_mulVec] using h1

/-- Orthogonal factorization `S_M = R_H^* M̂ R_H` (Eq. (4.8)). -/
theorem schurComplement_eq_conjTranspose_mul_compressedMass_mul {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq β]
    (M₁ : Matrix α α ℂ) (M₂ : Matrix β β ℂ) (M₃ : Matrix α β ℂ)
    (W : Matrix α β ℂ) {R_H : Matrix β β ℂ} (hR : IsUnit R_H) :
    schurComplement M₁ M₂ M₃ W =
      R_Hᴴ * compressedMass (Matrix.fromBlocks M₁ M₃ M₃ᴴ M₂) W R_H * R_H := by
  have hR_det : IsUnit R_H.det := (Matrix.isUnit_iff_isUnit_det R_H).mp hR
  have hQ : blockNegWId W = orthoSchurBasis W R_H * R_H := by
    rw [orthoSchurBasis_def, Matrix.mul_assoc, Matrix.nonsing_inv_mul R_H hR_det, Matrix.mul_one]
  rw [schurComplement_eq_conjTranspose_fromBlocks_mul]
  conv_lhs => rw [hQ]
  simp only [compressedMass_def, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Inverse factorization `S_M^{-1} = R_H^{-1} M̂^{-1} R_H^{-*}`
(Eq. (4.8)). -/
theorem schurComplement_inv_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (M₁ : Matrix α α ℂ) (M₂ : Matrix β β ℂ) (M₃ : Matrix α β ℂ)
    (W : Matrix α β ℂ) {R_H : Matrix β β ℂ} (hR : IsUnit R_H)
    (hMhat : IsUnit (compressedMass (Matrix.fromBlocks M₁ M₃ M₃ᴴ M₂) W R_H)) :
    (schurComplement M₁ M₂ M₃ W)⁻¹ =
      R_H⁻¹ * (compressedMass (Matrix.fromBlocks M₁ M₃ M₃ᴴ M₂) W R_H)⁻¹ * R_H⁻¹ᴴ := by
  set Mhat := compressedMass (Matrix.fromBlocks M₁ M₃ M₃ᴴ M₂) W R_H
  have hR_det : IsUnit R_H.det := (Matrix.isUnit_iff_isUnit_det R_H).mp hR
  have hMhat_det : IsUnit Mhat.det := (Matrix.isUnit_iff_isUnit_det Mhat).mp hMhat
  rw [schurComplement_eq_conjTranspose_mul_compressedMass_mul M₁ M₂ M₃ W hR]
  refine Matrix.inv_eq_right_inv ?_
  calc
    (R_Hᴴ * Mhat * R_H) * (R_H⁻¹ * Mhat⁻¹ * R_H⁻¹ᴴ)
        = R_Hᴴ * (Mhat * ((R_H * R_H⁻¹) * Mhat⁻¹)) * R_H⁻¹ᴴ := by simp only [Matrix.mul_assoc]
    _ = (R_H⁻¹ * R_H)ᴴ := by
          rw [Matrix.mul_nonsing_inv R_H hR_det, Matrix.one_mul,
            Matrix.mul_nonsing_inv Mhat hMhat_det, Matrix.mul_one, Matrix.conjTranspose_mul]
    _ = 1 := by rw [Matrix.nonsing_inv_mul R_H hR_det, Matrix.conjTranspose_one]

/-- **Orthogonalized explicit inverse representation** (Eq. (4.9)):
`K_r^{-1} = V_1^{-1} M_1 V_1^{-*} - B_r M̂^{-1} B_r^*`. -/
theorem reducedStiffnessMatrix_inv_eq_orthogonalized {ι β : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
    {q : ι → Fin 3 → ℝ} {M : Matrix (Fin 3 × ι) (Fin 3 × ι) ℂ} (hM : M.PosDef)
    (e : (Fin 2 × ι) ⊕ β ≃ Fin 3 × ι)
    (hV₁ : IsUnit (permutedTopBasis q e))
    {R_H : Matrix β β ℂ} (hR : IsUnit R_H)
    (hHR : R_Hᴴ * R_H =
      1 + (schurWeight (permutedTopBasis q e) (permutedBottomBasis q e))ᴴ *
        schurWeight (permutedTopBasis q e) (permutedBottomBasis q e)) :
    let V₁ := permutedTopBasis q e
    let V₂ := permutedBottomBasis q e
    let M₁ := permutedMassTopLeft M e
    let M₃ := permutedMassTopRight M e
    let W := schurWeight V₁ V₂
    let Mhat := compressedMass (M.reindex e.symm e.symm) W R_H
    let B_r := orthoSchurRightFactor V₁ M₁ M₃ W R_H
    (reducedStiffnessMatrix q M)⁻¹ = V₁⁻¹ * M₁ * V₁⁻¹ᴴ - B_r * Mhat⁻¹ * B_rᴴ := by
  intro V₁ V₂ M₁ M₃ W Mhat B_r
  set M₂ := permutedMassBottomRight M e
  have hMhat_pos : Mhat.PosDef := compressedMass_posDef (posDef_reindex hM e.symm) W hR hHR
  have hblocks : M.reindex e.symm e.symm = Matrix.fromBlocks M₁ M₃ M₃ᴴ M₂ :=
    reindex_eq_fromBlocks_of_isHermitian hM.isHermitian e
  have hS_inv : (schurComplement M₁ M₂ M₃ W)⁻¹ = R_H⁻¹ * Mhat⁻¹ * R_H⁻¹ᴴ := by
    have hMhat_eq : compressedMass (Matrix.fromBlocks M₁ M₃ M₃ᴴ M₂) W R_H = Mhat := by
      simp only [Mhat, hblocks]
    rw [schurComplement_inv_eq M₁ M₂ M₃ W hR (hMhat_eq ▸ hMhat_pos.isUnit), hMhat_eq]
  have hM₁_herm : M₁.IsHermitian := by
    ext a₁ a₂
    simpa [M₁, Matrix.conjTranspose_apply, permutedMassTopLeft_apply] using
      congrFun (congrFun hM.isHermitian.eq (e (Sum.inl a₁))) (e (Sum.inl a₂))
  have hBrH : B_rᴴ = R_H⁻¹ᴴ * (M₃ᴴ - Wᴴ * M₁) * V₁⁻¹ᴴ := by
    simp only [B_r, orthoSchurRightFactor_def, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_sub, hM₁_herm.eq, Matrix.mul_assoc]
  have hExp : (reducedStiffnessMatrix q M)⁻¹ =
      V₁⁻¹ * (M₁ - (M₃ - M₁ * W) * (schurComplement M₁ M₂ M₃ W)⁻¹ * (M₃ᴴ - Wᴴ * M₁)) * V₁⁻¹ᴴ :=
    reducedStiffnessMatrix_inv_eq_explicit hM e hV₁
  rw [hExp, hS_inv, hBrH]
  simp only [B_r, orthoSchurRightFactor_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

end OrthogonalizedInnerSystem

/-! ### Eigenvalue Interlacing and Condition-Number Bounds -/

section ConditioningBounds

private lemma euclideanSpace_inner_eq_dotProduct {n : Type*} [Fintype n]
    (u v : EuclideanSpace ℂ n) :
    ⟪u, v⟫_ℂ = star u.ofLp ⬝ᵥ v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

private lemma euclideanSpace_norm_isometry_of_conjTranspose_mul_self {m β : Type*}
    [Fintype m] [Fintype β] [DecidableEq β]
    {Q : Matrix m β ℂ} (hQ : Qᴴ * Q = 1) (x : EuclideanSpace ℂ β) :
    ‖Q.toEuclideanLin x‖ = ‖x‖ := by
  have hsq : ‖Q.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
      euclideanSpace_inner_eq_dotProduct, euclideanSpace_inner_eq_dotProduct]
    have hdot : star (Q *ᵥ x.ofLp) ⬝ᵥ (Q *ᵥ x.ofLp) = star x.ofLp ⬝ᵥ x.ofLp := by
      calc
        star (Q *ᵥ x.ofLp) ⬝ᵥ (Q *ᵥ x.ofLp)
            = (star x.ofLp ᵥ* Qᴴ) ⬝ᵥ (Q *ᵥ x.ofLp) := by rw [star_mulVec]
        _ = star x.ofLp ⬝ᵥ (Qᴴ *ᵥ (Q *ᵥ x.ofLp)) := (dotProduct_mulVec _ _ _).symm
        _ = star x.ofLp ⬝ᵥ ((Qᴴ * Q) *ᵥ x.ofLp) := by rw [mulVec_mulVec]
        _ = star x.ofLp ⬝ᵥ x.ofLp := by rw [hQ, one_mulVec]
    exact congrArg Complex.re hdot
  nlinarith [norm_nonneg (Q.toEuclideanLin x), norm_nonneg x]

private lemma euclideanSpace_re_inner_conjTranspose_mul_mul {m β : Type*}
    [Fintype m] [DecidableEq m] [Fintype β] [DecidableEq β]
    (M : Matrix m m ℂ) (Q : Matrix m β ℂ) (x : EuclideanSpace ℂ β) :
    Complex.re ⟪x, (Qᴴ * M * Q).toEuclideanLin x⟫_ℂ =
      Complex.re ⟪Q.toEuclideanLin x, M.toEuclideanLin (Q.toEuclideanLin x)⟫_ℂ := by
  rw [euclideanSpace_inner_eq_dotProduct, euclideanSpace_inner_eq_dotProduct]
  congr 1
  change star x.ofLp ⬝ᵥ ((Qᴴ * M * Q) *ᵥ x.ofLp) = star (Q *ᵥ x.ofLp) ⬝ᵥ (M *ᵥ (Q *ᵥ x.ofLp))
  have hdot : (star x.ofLp ᵥ* Qᴴ) ⬝ᵥ (M *ᵥ (Q *ᵥ x.ofLp)) =
      star x.ofLp ⬝ᵥ (Qᴴ *ᵥ (M *ᵥ (Q *ᵥ x.ofLp))) :=
    (dotProduct_mulVec (star x.ofLp) Qᴴ (M *ᵥ (Q *ᵥ x.ofLp))).symm
  rw [star_mulVec, hdot]
  simp only [mulVec_mulVec, Matrix.mul_assoc]

private lemma re_inner_eigenvector_min_max {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (∃ x : EuclideanSpace ℂ n, ‖x‖ = 1 ∧
      Complex.re ⟪x, A.toEuclideanLin x⟫_ℂ = hA.minEigenvalue) ∧
    (∃ y : EuclideanSpace ℂ n, ‖y‖ = 1 ∧
      Complex.re ⟪y, A.toEuclideanLin y⟫_ℂ = hA.maxEigenvalue) := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hA
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let r_min : Fin (Fintype.card n) :=
    ⟨Fintype.card n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let r_max : Fin (Fintype.card n) := ⟨0, Fintype.card_pos⟩
  have heval (r : Fin (Fintype.card n)) :
      ‖b r‖ = 1 ∧ Complex.re ⟪b r, A.toEuclideanLin (b r)⟫_ℂ = hA.eigenvalues₀ r := by
    refine ⟨b.norm_eq_one r, ?_⟩
    have heig : A.toEuclideanLin (b r) = (hA.eigenvalues₀ r : ℂ) • b r :=
      hT.apply_eigenvectorBasis finrank_euclideanSpace r
    have hbb : ⟪b r, b r⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, b.norm_eq_one r]; simp
    rw [heig, inner_smul_right, hbb, mul_one, Complex.ofReal_re]
  refine ⟨⟨b r_min, (heval r_min).1, ?_⟩, ⟨b r_max, (heval r_max).1, ?_⟩⟩
  · rw [(heval r_min).2, hA.minEigenvalue_eq_eigenvalues₀_last]
  · rw [(heval r_max).2, hA.maxEigenvalue_def]

/-- Positive definiteness and Rayleigh-quotient eigenvalue interlacing for any isometric
compression `M̂ = Q̃^* M Q̃` with `Q̃^* Q̃ = I` and `M > 0`. -/
theorem isometry_conjTranspose_mul_mul_eigenvalue_bounds {m β : Type*}
    [Fintype m] [DecidableEq m] [Nonempty m]
    [Fintype β] [DecidableEq β] [Nonempty β]
    {M : Matrix m m ℂ} (hM : M.PosDef) {Q : Matrix m β ℂ} (hQ : Qᴴ * Q = 1) :
    let Mhat := Qᴴ * M * Q
    ∃ hMhat : Mhat.PosDef,
      hM.isHermitian.minEigenvalue ≤ hMhat.isHermitian.minEigenvalue ∧
      hMhat.isHermitian.minEigenvalue ≤ hMhat.isHermitian.maxEigenvalue ∧
      hMhat.isHermitian.maxEigenvalue ≤ hM.isHermitian.maxEigenvalue ∧
      Mhat.l2CondNumber ≤ M.l2CondNumber := by
  set Mhat := Qᴴ * M * Q
  have hMhat : Mhat.PosDef := hM.conjTranspose_mul_mul_same fun x y hxy ↦ by
    have h1 := congrArg (fun z ↦ Qᴴ *ᵥ z) hxy
    simpa only [mulVec_mulVec, hQ, one_mulVec] using h1
  obtain ⟨⟨x, hx_norm, hx_quad⟩, ⟨y, hy_norm, hy_quad⟩⟩ :=
    re_inner_eigenvector_min_max hMhat.isHermitian
  have hmin_le : hM.isHermitian.minEigenvalue ≤ hMhat.isHermitian.minEigenvalue := by
    have h1 := hM.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner (Q.toEuclideanLin x)
    rw [euclideanSpace_norm_isometry_of_conjTranspose_mul_self hQ, hx_norm, one_pow, mul_one] at h1
    change _ ≤ Complex.re ⟪Q.toEuclideanLin x, M.toEuclideanLin (Q.toEuclideanLin x)⟫_ℂ at h1
    rwa [← euclideanSpace_re_inner_conjTranspose_mul_mul, hx_quad] at h1
  have hmax_le : hMhat.isHermitian.maxEigenvalue ≤ hM.isHermitian.maxEigenvalue := by
    have h1 := hM.isHermitian.re_inner_le_maxEigenvalue_mul_norm_sq (Q.toEuclideanLin y)
    rw [euclideanSpace_norm_isometry_of_conjTranspose_mul_self hQ, hy_norm, one_pow, mul_one] at h1
    change Complex.re ⟪Q.toEuclideanLin y, M.toEuclideanLin (Q.toEuclideanLin y)⟫_ℂ ≤ _ at h1
    rwa [← euclideanSpace_re_inner_conjTranspose_mul_mul, hy_quad] at h1
  have hcond_le : Mhat.l2CondNumber ≤ M.l2CondNumber := by
    have hMmax_nonneg : 0 ≤ hM.isHermitian.maxEigenvalue :=
      (hM.minEigenvalue_pos.trans_le hM.isHermitian.minEigenvalue_le_maxEigenvalue).le
    rw [Matrix.l2CondNumber_def, Matrix.l2CondNumber_def,
      hMhat.l2_opNorm_mul_l2_opNorm_inv, hM.l2_opNorm_mul_l2_opNorm_inv]
    exact div_le_div₀ hMmax_nonneg hmax_le hM.minEigenvalue_pos hmin_le
  exact ⟨hMhat, hmin_le, hMhat.isHermitian.minEigenvalue_le_maxEigenvalue, hmax_le, hcond_le⟩

/-- Grid minimum permittivity eigenvalue `ε_{min,N} = min_m λ_min(ℰ(x_m))`. -/
@[nolint defsWithUnderscore]
noncomputable def gridMinPermittivityEig (N : ℕ) (hN : 0 < N) (T : Fin 6 → ℝ)
    (E : (Fin 6 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (hE : ∀ m : GridPointIdx N, (E (gridPoint6D T N m)).PosDef) : ℝ :=
  Finset.univ.inf' ⟨fun _ ↦ ⟨0, by omega⟩, Finset.mem_univ _⟩
    fun m : GridPointIdx N ↦ (hE m).isHermitian.minEigenvalue

theorem gridMinPermittivityEig_def (N : ℕ) (hN : 0 < N) (T : Fin 6 → ℝ)
    (E : (Fin 6 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (hE : ∀ m : GridPointIdx N, (E (gridPoint6D T N m)).PosDef) :
    gridMinPermittivityEig N hN T E hE =
      Finset.univ.inf' ⟨fun _ ↦ ⟨0, by omega⟩, Finset.mem_univ _⟩
        fun m : GridPointIdx N ↦ (hE m).isHermitian.minEigenvalue := by rfl

/-- Grid maximum permittivity eigenvalue `ε_{max,N} = max_m λ_max(ℰ(x_m))`. -/
@[nolint defsWithUnderscore]
noncomputable def gridMaxPermittivityEig (N : ℕ) (hN : 0 < N) (T : Fin 6 → ℝ)
    (E : (Fin 6 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (hE : ∀ m : GridPointIdx N, (E (gridPoint6D T N m)).PosDef) : ℝ :=
  Finset.univ.sup' ⟨fun _ ↦ ⟨0, by omega⟩, Finset.mem_univ _⟩
    fun m : GridPointIdx N ↦ (hE m).isHermitian.maxEigenvalue

theorem gridMaxPermittivityEig_def (N : ℕ) (hN : 0 < N) (T : Fin 6 → ℝ)
    (E : (Fin 6 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (hE : ∀ m : GridPointIdx N, (E (gridPoint6D T N m)).PosDef) :
    gridMaxPermittivityEig N hN T E hE =
      Finset.univ.sup' ⟨fun _ ↦ ⟨0, by omega⟩, Finset.mem_univ _⟩
        fun m : GridPointIdx N ↦ (hE m).isHermitian.maxEigenvalue := by rfl

private lemma real_matrix_map_ofReal_quad_bounds
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.PosDef) (v : Fin 3 → ℂ) :
    hA.isHermitian.minEigenvalue * Complex.re (star v ⬝ᵥ v) ≤
        Complex.re (star v ⬝ᵥ (A.map Complex.ofReal *ᵥ v)) ∧
      Complex.re (star v ⬝ᵥ (A.map Complex.ofReal *ᵥ v)) ≤
        hA.isHermitian.maxEigenvalue * Complex.re (star v ⬝ᵥ v) := by
  let vr : Fin 3 → ℝ := fun c ↦ (v c).re
  let vi : Fin 3 → ℝ := fun c ↦ (v c).im
  have h01 : A 1 0 = A 0 1 := hA.1.apply 0 1
  have h02 : A 2 0 = A 0 2 := hA.1.apply 0 2
  have h12 : A 2 1 = A 1 2 := hA.1.apply 1 2
  have hquad : Complex.re (star v ⬝ᵥ (A.map Complex.ofReal *ᵥ v)) =
      vr ⬝ᵥ (A *ᵥ vr) + vi ⬝ᵥ (A *ᵥ vi) := by
    simp [dotProduct, mulVec, Matrix.map_apply, Fin.sum_univ_three,
      Complex.mul_re, vr, vi, h01, h02, h12]; ring
  have hnorm : Complex.re (star v ⬝ᵥ v) = vr ⬝ᵥ vr + vi ⬝ᵥ vi := by
    simp [dotProduct, Fin.sum_univ_three, Complex.mul_re, vr, vi]; ring
  rw [hquad, hnorm]
  exact ⟨by linarith [hA.isHermitian.minEigenvalue_mul_dotProduct_le vr,
      hA.isHermitian.minEigenvalue_mul_dotProduct_le vi],
    by linarith [hA.isHermitian.dotProduct_le_maxEigenvalue_mul vr,
      hA.isHermitian.dotProduct_le_maxEigenvalue_mul vi]⟩

private lemma real_matrix_unit_eigenvector_real
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.PosDef) (r : Fin (Fintype.card (Fin 3))) :
    ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ (A *ᵥ v) = hA.isHermitian.eigenvalues₀ r := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
  let v : Fin 3 → ℝ := (hT.eigenvectorBasis finrank_euclideanSpace r).ofLp
  have hv_norm : v ⬝ᵥ v = 1 := by
    have hsq : ‖hT.eigenvectorBasis finrank_euclideanSpace r‖ ^ 2 = 1 := by
      rw [(hT.eigenvectorBasis finrank_euclideanSpace).norm_eq_one r]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [v, dotProduct, Real.norm_eq_abs, sq_abs, ← sq] using hsq
  have hv_eig : A *ᵥ v = hA.isHermitian.eigenvalues₀ r • v :=
    congrArg (WithLp.ofLp (p := 2)) (hT.apply_eigenvectorBasis finrank_euclideanSpace r)
  refine ⟨v, hv_norm, ?_⟩
  rw [hv_eig, dotProduct_smul, smul_eq_mul, hv_norm, mul_one]

private lemma gridPermittivityMatrix_posDef
    (N : ℕ) (hN : 0 < N) (T : Fin 6 → ℝ) (E : (Fin 6 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (hE : ∀ m : GridPointIdx N, (E (gridPoint6D T N m)).PosDef) :
    (gridPermittivityMatrix N T E).PosDef := by
  have hD : (pseudospectralMass N T E).PosDef := pseudospectralMass_posDef N hN T E hE
  have hF : (blockDft6D N)ᴴ * blockDft6D N = 1 := blockDft6D_conjTranspose_mul_self N hN
  have hD_eq : gridPermittivityMatrix N T E =
      (blockDft6D N)ᴴ * pseudospectralMass N T E * blockDft6D N := by
    have h1 : (blockDft6D N)ᴴ * pseudospectralMass N T E * blockDft6D N =
        ((blockDft6D N)ᴴ * blockDft6D N) * gridPermittivityMatrix N T E *
          ((blockDft6D N)ᴴ * blockDft6D N) := by
      rw [pseudospectralMass_eq]
      simp only [Matrix.mul_assoc]
    rw [h1, hF, Matrix.one_mul, Matrix.mul_one]
  rw [hD_eq]
  exact hD.conjTranspose_mul_mul_same fun x y hxy ↦ by
    have h1 := congrArg (fun z ↦ (blockDft6D N)ᴴ *ᵥ z) hxy
    simpa only [mulVec_mulVec, hF, one_mulVec] using h1

private lemma gridPermittivityMatrix_quad_eq
    (N : ℕ) (T : Fin 6 → ℝ) (E : (Fin 6 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (x : EuclideanSpace ℂ (Fin 3 × GridPointIdx N)) :
    Complex.re ⟪x, (gridPermittivityMatrix N T E).toEuclideanLin x⟫_ℂ =
      ∑ m : GridPointIdx N, Complex.re (star (fun c ↦ x.ofLp (c, m)) ⬝ᵥ
        ((E (gridPoint6D T N m)).map Complex.ofReal *ᵥ (fun c ↦ x.ofLp (c, m)))) := by
  rw [euclideanSpace_inner_eq_dotProduct]
  change Complex.re (star x.ofLp ⬝ᵥ (gridPermittivityMatrix N T E *ᵥ x.ofLp)) = _
  have hsum : star x.ofLp ⬝ᵥ (gridPermittivityMatrix N T E *ᵥ x.ofLp) =
      ∑ m : GridPointIdx N, (fun c ↦ star (x.ofLp (c, m))) ⬝ᵥ
        ((E (gridPoint6D T N m)).map Complex.ofReal *ᵥ (fun c ↦ x.ofLp (c, m))) := by
    rw [gridPermittivityMatrix_eq]
    simp only [dotProduct, mulVec, Fintype.sum_prod_type, Matrix.of_apply, Matrix.map_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3)))
      (t := (Finset.univ : Finset (GridPointIdx N)))]; rfl
  rw [hsum]; exact Complex.re_sum _ _

private lemma gridPermittivityMatrix_norm_sq_eq (N : ℕ)
    (x : EuclideanSpace ℂ (Fin 3 × GridPointIdx N)) :
    ‖x‖ ^ 2 = ∑ m : GridPointIdx N,
      Complex.re (star (fun c ↦ x.ofLp (c, m)) ⬝ᵥ (fun c ↦ x.ofLp (c, m))) := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), euclideanSpace_inner_eq_dotProduct]
  have hsum : star x.ofLp ⬝ᵥ x.ofLp =
      ∑ m : GridPointIdx N, (fun c ↦ star (x.ofLp (c, m))) ⬝ᵥ (fun c ↦ x.ofLp (c, m)) := by
    simp only [dotProduct, Fintype.sum_prod_type]; rw [Finset.sum_comm]; rfl
  rw [hsum]; exact Complex.re_sum _ _

private lemma re_star_dot_self_nonneg {α : Type*} [Fintype α] (w : α → ℂ) :
    0 ≤ Complex.re (star w ⬝ᵥ w) := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have h : (star (w i) * w i).re = (w i).re * (w i).re + (w i).im * (w i).im := by
    simp [Complex.mul_re]
  rw [h]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

private lemma gridPermittivityMatrix_mode_vec
    (N : ℕ) (T : Fin 6 → ℝ) (E : (Fin 6 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (m₀ : GridPointIdx N) (v : Fin 3 → ℝ) (hv_norm : v ⬝ᵥ v = 1) :
    let x₀ : EuclideanSpace ℂ (Fin 3 × GridPointIdx N) :=
      WithLp.toLp 2 fun ⟨c, m⟩ ↦ if m = m₀ then (v c : ℂ) else 0
    ‖x₀‖ ^ 2 = 1 ∧
      Complex.re ⟪x₀, (gridPermittivityMatrix N T E).toEuclideanLin x₀⟫_ℂ =
        v ⬝ᵥ (E (gridPoint6D T N m₀) *ᵥ v) := by
  classical
  let u : Fin 3 → ℂ := fun c ↦ (v c : ℂ)
  let x₀ : EuclideanSpace ℂ (Fin 3 × GridPointIdx N) :=
    WithLp.toLp 2 fun ⟨c, m⟩ ↦ if m = m₀ then u c else 0
  have hreal_star (r : ℝ) : star (r : ℂ) = (r : ℂ) := by
    rw [RCLike.star_def, Complex.conj_ofReal]
  have hu_norm : Complex.re (star u ⬝ᵥ u) = 1 := by
    have hc : star u ⬝ᵥ u = ((v ⬝ᵥ v : ℝ) : ℂ) := by
      simp [u, dotProduct, hreal_star, Fin.sum_univ_three]
    rw [hc, hv_norm, Complex.ofReal_one, Complex.one_re]
  have hu_quad : Complex.re (star u ⬝ᵥ ((E (gridPoint6D T N m₀)).map Complex.ofReal *ᵥ u)) =
      v ⬝ᵥ (E (gridPoint6D T N m₀) *ᵥ v) := by
    have hmul : (E (gridPoint6D T N m₀)).map Complex.ofReal *ᵥ u =
        fun c ↦ ((E (gridPoint6D T N m₀) *ᵥ v) c : ℂ) := by
      ext c; simp [u, mulVec, dotProduct, Matrix.map_apply, Fin.sum_univ_three]
    have hdot : star u ⬝ᵥ ((E (gridPoint6D T N m₀)).map Complex.ofReal *ᵥ u) =
        ((v ⬝ᵥ (E (gridPoint6D T N m₀) *ᵥ v) : ℝ) : ℂ) := by
      rw [hmul]; simp [u, dotProduct, hreal_star, Fin.sum_univ_three]
    rw [hdot, Complex.ofReal_re]
  have hx_m0 : (fun c ↦ x₀.ofLp (c, m₀)) = u := by
    ext c; simp [x₀]
  have hx_ne (m : GridPointIdx N) (hm : m ≠ m₀) : (fun c ↦ x₀.ofLp (c, m)) = 0 := by
    ext c; simp [x₀, hm]
  refine ⟨?_, ?_⟩
  · rw [gridPermittivityMatrix_norm_sq_eq, Finset.sum_eq_single m₀]
    · exact hx_m0 ▸ hu_norm
    · intro m _ hm; rw [hx_ne m hm]; simp
    · intro hmem; exact absurd (Finset.mem_univ m₀) hmem
  · rw [gridPermittivityMatrix_quad_eq, Finset.sum_eq_single m₀]
    · exact hx_m0 ▸ hu_quad
    · intro m _ hm; rw [hx_ne m hm]; simp
    · intro hmem; exact absurd (Finset.mem_univ m₀) hmem

private lemma gridPermittivityMatrix_min_max_eigenvalue_eq
    (N : ℕ) (hN : 0 < N) (T : Fin 6 → ℝ)
    (E : (Fin 6 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (hE : ∀ m : GridPointIdx N, (E (gridPoint6D T N m)).PosDef) :
    have : Nonempty (GridPointIdx N) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
    let hD := gridPermittivityMatrix_posDef N hN T E hE
    gridMinPermittivityEig N hN T E hE = hD.isHermitian.minEigenvalue ∧
      gridMaxPermittivityEig N hN T E hE = hD.isHermitian.maxEigenvalue := by
  classical
  have : Nonempty (GridPointIdx N) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  set D := gridPermittivityMatrix N T E
  have hD := gridPermittivityMatrix_posDef N hN T E hE
  obtain ⟨⟨bx, hbx_norm, hbx_quad⟩, ⟨by_, hby_norm, hby_quad⟩⟩ :=
    re_inner_eigenvector_min_max hD.isHermitian
  have hεMin_le_D : gridMinPermittivityEig N hN T E hE ≤ hD.isHermitian.minEigenvalue := by
    rw [← hbx_quad, gridPermittivityMatrix_quad_eq]
    have hnorm1 : ‖bx‖ ^ 2 = 1 := by rw [hbx_norm]; norm_num
    rw [gridPermittivityMatrix_norm_sq_eq] at hnorm1
    have h1 : gridMinPermittivityEig N hN T E hE *
          ∑ m : GridPointIdx N, Complex.re (star (fun c ↦ bx.ofLp (c, m)) ⬝ᵥ
            (fun c ↦ bx.ofLp (c, m))) ≤
        ∑ m : GridPointIdx N, (hE m).isHermitian.minEigenvalue *
          Complex.re (star (fun c ↦ bx.ofLp (c, m)) ⬝ᵥ (fun c ↦ bx.ofLp (c, m))) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right
        (Finset.inf'_le _ (Finset.mem_univ m)) (re_star_dot_self_nonneg _)
    have h2 : ∑ m : GridPointIdx N, (hE m).isHermitian.minEigenvalue *
          Complex.re (star (fun c ↦ bx.ofLp (c, m)) ⬝ᵥ (fun c ↦ bx.ofLp (c, m))) ≤
        ∑ m : GridPointIdx N, Complex.re (star (fun c ↦ bx.ofLp (c, m)) ⬝ᵥ
          ((E (gridPoint6D T N m)).map Complex.ofReal *ᵥ (fun c ↦ bx.ofLp (c, m)))) :=
      Finset.sum_le_sum fun m _ ↦
        (real_matrix_map_ofReal_quad_bounds (hE m) (fun c ↦ bx.ofLp (c, m))).1
    rw [hnorm1, mul_one] at h1
    exact h1.trans h2
  have hD_le_εMin : hD.isHermitian.minEigenvalue ≤ gridMinPermittivityEig N hN T E hE := by
    rw [gridMinPermittivityEig_def]
    refine Finset.le_inf' Finset.univ_nonempty _ fun m₀ _ ↦ ?_
    let r₂ : Fin (Fintype.card (Fin 3)) :=
      ⟨Fintype.card (Fin 3) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    obtain ⟨v, hv_norm, hv_quad⟩ := real_matrix_unit_eigenvector_real (hE m₀) r₂
    let x₀ : EuclideanSpace ℂ (Fin 3 × GridPointIdx N) :=
      WithLp.toLp 2 fun ⟨c, m⟩ ↦ if m = m₀ then (v c : ℂ) else 0
    obtain ⟨hx₀_norm, hx₀_quad⟩ := gridPermittivityMatrix_mode_vec N T E m₀ v hv_norm
    have hbound := hD.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner x₀
    change hD.isHermitian.minEigenvalue * ‖x₀‖ ^ 2 ≤ Complex.re ⟪x₀, D.toEuclideanLin x₀⟫_ℂ
      at hbound
    rwa [hx₀_norm, mul_one, hx₀_quad, hv_quad,
      ← (hE m₀).isHermitian.minEigenvalue_eq_eigenvalues₀_last] at hbound
  have hD_le_εMax : hD.isHermitian.maxEigenvalue ≤ gridMaxPermittivityEig N hN T E hE := by
    rw [← hby_quad, gridPermittivityMatrix_quad_eq]
    have hnorm1 : ‖by_‖ ^ 2 = 1 := by rw [hby_norm]; norm_num
    rw [gridPermittivityMatrix_norm_sq_eq] at hnorm1
    have h1 : ∑ m : GridPointIdx N, Complex.re (star (fun c ↦ by_.ofLp (c, m)) ⬝ᵥ
          ((E (gridPoint6D T N m)).map Complex.ofReal *ᵥ (fun c ↦ by_.ofLp (c, m)))) ≤
        ∑ m : GridPointIdx N, (hE m).isHermitian.maxEigenvalue *
          Complex.re (star (fun c ↦ by_.ofLp (c, m)) ⬝ᵥ (fun c ↦ by_.ofLp (c, m))) :=
      Finset.sum_le_sum fun m _ ↦
        (real_matrix_map_ofReal_quad_bounds (hE m) (fun c ↦ by_.ofLp (c, m))).2
    have h2 : ∑ m : GridPointIdx N, (hE m).isHermitian.maxEigenvalue *
          Complex.re (star (fun c ↦ by_.ofLp (c, m)) ⬝ᵥ (fun c ↦ by_.ofLp (c, m))) ≤
        gridMaxPermittivityEig N hN T E hE *
          ∑ m : GridPointIdx N, Complex.re (star (fun c ↦ by_.ofLp (c, m)) ⬝ᵥ
            (fun c ↦ by_.ofLp (c, m))) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right
        (Finset.le_sup' (fun m' : GridPointIdx N ↦ (hE m').isHermitian.maxEigenvalue)
          (Finset.mem_univ m)) (re_star_dot_self_nonneg _)
    rw [hnorm1, mul_one] at h2
    exact h1.trans h2
  have hεMax_le_D : gridMaxPermittivityEig N hN T E hE ≤ hD.isHermitian.maxEigenvalue := by
    rw [gridMaxPermittivityEig_def]
    refine Finset.sup'_le Finset.univ_nonempty _ fun m₀ _ ↦ ?_
    let r₀ : Fin (Fintype.card (Fin 3)) := ⟨0, Fintype.card_pos⟩
    obtain ⟨v, hv_norm, hv_quad⟩ := real_matrix_unit_eigenvector_real (hE m₀) r₀
    let x₀ : EuclideanSpace ℂ (Fin 3 × GridPointIdx N) :=
      WithLp.toLp 2 fun ⟨c, m⟩ ↦ if m = m₀ then (v c : ℂ) else 0
    obtain ⟨hx₀_norm, hx₀_quad⟩ := gridPermittivityMatrix_mode_vec N T E m₀ v hv_norm
    have hbound := hD.isHermitian.re_inner_le_maxEigenvalue_mul_norm_sq x₀
    change Complex.re ⟪x₀, D.toEuclideanLin x₀⟫_ℂ ≤ hD.isHermitian.maxEigenvalue * ‖x₀‖ ^ 2
      at hbound
    rwa [hx₀_norm, mul_one, hx₀_quad, hv_quad,
      ← (hE m₀).isHermitian.maxEigenvalue_def] at hbound
  exact ⟨le_antisymm hεMin_le_D hD_le_εMin, le_antisymm hεMax_le_D hD_le_εMax⟩

private lemma maxEigenvalue_congr_matrix {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A B : Matrix n n ℂ} (h : A = B) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    hA.maxEigenvalue = hB.maxEigenvalue := by
  subst h; rfl

private lemma unitary_conjTranspose_mul_mul_eigenvalues {m n : Type*}
    [Fintype m] [DecidableEq m] [Nonempty m]
    [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix m m ℂ} (hA : A.PosDef) {U : Matrix m n ℂ}
    (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) :
    let B := Uᴴ * A * U
    ∃ hB : B.PosDef,
      hA.isHermitian.minEigenvalue = hB.isHermitian.minEigenvalue ∧
      hA.isHermitian.maxEigenvalue = hB.isHermitian.maxEigenvalue := by
  set B := Uᴴ * A * U
  have hU_star : (Uᴴ)ᴴ * Uᴴ = 1 := by
    rwa [Matrix.conjTranspose_conjTranspose]
  have hA_eq : A = (Uᴴ)ᴴ * B * Uᴴ := by
    calc
      A = (U * Uᴴ) * A * (U * Uᴴ) := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
      _ = (Uᴴ)ᴴ * (Uᴴ * A * U) * Uᴴ := by
            simp only [Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  obtain ⟨hB, hA_le_B_min, _, hB_le_A_max, _⟩ :=
    isometry_conjTranspose_mul_mul_eigenvalue_bounds hA hU1
  obtain ⟨hA', hB_le_A_min, _, hA_le_B_max, _⟩ :=
    isometry_conjTranspose_mul_mul_eigenvalue_bounds hB hU_star
  refine ⟨hB, le_antisymm hA_le_B_min ?_, le_antisymm ?_ hB_le_A_max⟩
  · exact (Matrix.IsHermitian.minEigenvalue_congr hA_eq.symm hA'.isHermitian hA.isHermitian) ▸
      hB_le_A_min
  · exact (maxEigenvalue_congr_matrix hA_eq.symm hA'.isHermitian hA.isHermitian) ▸ hA_le_B_max

/-- Exact spectral endpoints `ε_{min,N} = λ_min(M)` and `ε_{max,N} = λ_max(M)` for the
pseudospectral mass matrix `M = (I_3 ⊗ ℱ_N) 𝒟_ℰ (I_3 ⊗ ℱ_N)^*`
(Eq. (4.10)). -/
theorem pseudospectralMass_min_max_eigenvalue_eq
    (N : ℕ) (hN : 0 < N) (T : Fin 6 → ℝ)
    (E : (Fin 6 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (hE : ∀ m : GridPointIdx N, (E (gridPoint6D T N m)).PosDef) :
    have : Nonempty (FourierModeIdx N) := ⟨fun _ ↦ ⟨0, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩⟩
    let hM := pseudospectralMass_posDef N hN T E hE
    gridMinPermittivityEig N hN T E hE = hM.isHermitian.minEigenvalue ∧
      gridMaxPermittivityEig N hN T E hE = hM.isHermitian.maxEigenvalue := by
  have : Nonempty (GridPointIdx N) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  have : Nonempty (FourierModeIdx N) := ⟨fun _ ↦ ⟨0, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩⟩
  have hM := pseudospectralMass_posDef N hN T E hE
  have hD := gridPermittivityMatrix_posDef N hN T E hE
  let U := (blockDft6D N)ᴴ
  have hU1 : Uᴴ * U = 1 := by
    dsimp [U]; rw [Matrix.conjTranspose_conjTranspose]
    exact blockDft6D_mul_conjTranspose_self N hN
  have hU2 : U * Uᴴ = 1 := by
    dsimp [U]; rw [Matrix.conjTranspose_conjTranspose]
    exact blockDft6D_conjTranspose_mul_self N hN
  obtain ⟨hM', hD_eq_M_min, hD_eq_M_max⟩ :=
    unitary_conjTranspose_mul_mul_eigenvalues hD hU1 hU2
  have hM_eq : Uᴴ * gridPermittivityMatrix N T E * U = pseudospectralMass N T E := by
    rw [pseudospectralMass_eq N T E]
    dsimp [U]
    rw [Matrix.conjTranspose_conjTranspose]
  have hmin_DM : hD.isHermitian.minEigenvalue = hM.isHermitian.minEigenvalue :=
    hD_eq_M_min.trans (Matrix.IsHermitian.minEigenvalue_congr hM_eq hM'.isHermitian hM.isHermitian)
  have hmax_DM : hD.isHermitian.maxEigenvalue = hM.isHermitian.maxEigenvalue :=
    hD_eq_M_max.trans (maxEigenvalue_congr_matrix hM_eq hM'.isHermitian hM.isHermitian)
  obtain ⟨hεMin_D, hεMax_D⟩ := gridPermittivityMatrix_min_max_eigenvalue_eq N hN T E hE
  exact ⟨hεMin_D.trans hmin_DM, hεMax_D.trans hmax_DM⟩

/-- **Theorem 4.1**: for any isometric compression
`M̂ = Q̃^* M Q̃` (`Q̃^* Q̃ = I`) of `M = pseudospectralMass N T E`, `M̂` is Hermitian positive
definite with
`ε_{min,N} = λ_min(M) ≤ λ_min(M̂) ≤ λ_max(M̂) ≤ λ_max(M) = ε_{max,N}`,
`κ_2(M̂) ≤ κ_2(M) = ε_{max,N} / ε_{min,N}`, and under `IsUniformlySPD E εMin εMax`,
`κ_2(M̂) ≤ κ_2(M) ≤ εMax / εMin`. -/
theorem thm_condition_number_Mhat {β : Type*} [Fintype β] [DecidableEq β] [Nonempty β]
    (N : ℕ) (hN : 0 < N) (T : Fin 6 → ℝ)
    (E : (Fin 6 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ)
    (hE : ∀ m : GridPointIdx N, (E (gridPoint6D T N m)).PosDef)
    {Qtilde : Matrix (Fin 3 × FourierModeIdx N) β ℂ} (hQ : Qtildeᴴ * Qtilde = 1) :
    have : Nonempty (FourierModeIdx N) := ⟨fun _ ↦ ⟨0, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩⟩
    let M := pseudospectralMass N T E
    let Mhat := Qtildeᴴ * M * Qtilde
    let hM := pseudospectralMass_posDef N hN T E hE
    let εMinN := gridMinPermittivityEig N hN T E hE
    let εMaxN := gridMaxPermittivityEig N hN T E hE
    ∃ hMhat : Mhat.PosDef,
      εMinN = hM.isHermitian.minEigenvalue ∧
      hM.isHermitian.minEigenvalue ≤ hMhat.isHermitian.minEigenvalue ∧
      hMhat.isHermitian.minEigenvalue ≤ hMhat.isHermitian.maxEigenvalue ∧
      hMhat.isHermitian.maxEigenvalue ≤ hM.isHermitian.maxEigenvalue ∧
      hM.isHermitian.maxEigenvalue = εMaxN ∧
      Mhat.l2CondNumber ≤ M.l2CondNumber ∧
      M.l2CondNumber = εMaxN / εMinN ∧
      (∀ {εMin εMax : ℝ}, IsUniformlySPD E εMin εMax →
        Mhat.l2CondNumber ≤ M.l2CondNumber ∧ M.l2CondNumber ≤ εMax / εMin) := by
  have : Nonempty (GridPointIdx N) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  have : Nonempty (FourierModeIdx N) := ⟨fun _ ↦ ⟨0, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩⟩
  set M := pseudospectralMass N T E
  have hM := pseudospectralMass_posDef N hN T E hE
  obtain ⟨hMhat, hmin_le, hmin_max, hmax_le, hcond_le⟩ :=
    isometry_conjTranspose_mul_mul_eigenvalue_bounds hM hQ
  obtain ⟨hεMin_eq, hεMax_eq⟩ := pseudospectralMass_min_max_eigenvalue_eq N hN T E hE
  have hM_cond : M.l2CondNumber =
      gridMaxPermittivityEig N hN T E hE / gridMinPermittivityEig N hN T E hE := by
    rw [Matrix.l2CondNumber_def, hM.l2_opNorm_mul_l2_opNorm_inv, hεMin_eq, hεMax_eq]
  refine ⟨hMhat, hεMin_eq, hmin_le, hmin_max, hmax_le, hεMax_eq.symm, hcond_le, hM_cond, ?_⟩
  intro εMin εMax hspd_all
  obtain ⟨hεMin_pos, hspd⟩ := (isUniformlySPD_iff E εMin εMax).mp hspd_all
  refine ⟨hcond_le, ?_⟩
  have hlow : εMin ≤ gridMinPermittivityEig N hN T E hE := by
    refine (Finset.le_inf'_iff _ _).mpr fun m _ ↦ ?_
    let r₂ : Fin (Fintype.card (Fin 3)) :=
      ⟨Fintype.card (Fin 3) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    obtain ⟨v, hv_dot, hv_quad⟩ := real_matrix_unit_eigenvector_real (hE m) r₂
    have hbound := ((hspd (gridPoint6D T N m)).2 v).1
    rwa [hv_dot, mul_one, hv_quad,
      ← (hE m).isHermitian.minEigenvalue_eq_eigenvalues₀_last] at hbound
  have hhigh : gridMaxPermittivityEig N hN T E hE ≤ εMax := by
    refine Finset.sup'_le _ _ fun m _ ↦ ?_
    let r₀ : Fin (Fintype.card (Fin 3)) := ⟨0, Fintype.card_pos⟩
    obtain ⟨v, hv_dot, hv_quad⟩ := real_matrix_unit_eigenvector_real (hE m) r₀
    have hbound := ((hspd (gridPoint6D T N m)).2 v).2
    rwa [hv_dot, mul_one, hv_quad, ← (hE m).isHermitian.maxEigenvalue_def] at hbound
  have hεMaxN_nonneg : 0 ≤ gridMaxPermittivityEig N hN T E hE :=
    ((hM.minEigenvalue_pos.trans_le hM.isHermitian.minEigenvalue_le_maxEigenvalue).trans_eq
      hεMax_eq.symm).le
  rw [hM_cond]
  exact div_le_div₀ (hεMaxN_nonneg.trans hhigh) hhigh hεMin_pos hlow

end ConditioningBounds

/-! ### Inexact CG Perturbation, Ritz Residual Bound, and Eigenvector Recovery -/

section InexactCGAndRitzBound

private lemma inexact_cg_inverse_action_alg {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    {Kinv A : Matrix α α ℂ} {B : Matrix α β ℂ} {Mhat : Matrix β β ℂ} (hMhat : Mhat.PosDef)
    (hK : Kinv = A - B * Mhat⁻¹ * Bᴴ) (z : α → ℂ) (c : β → ℂ) :
    A *ᵥ z - B *ᵥ c = Kinv *ᵥ z + B *ᵥ (Mhat⁻¹ *ᵥ (Bᴴ *ᵥ z - Mhat *ᵥ c)) := by
  have hMhat_det : IsUnit Mhat.det := (Matrix.isUnit_iff_isUnit_det Mhat).mp hMhat.isUnit
  rw [hK, sub_mulVec, mulVec_sub, mulVec_sub, mulVec_mulVec c Mhat⁻¹ Mhat,
    Matrix.nonsing_inv_mul Mhat hMhat_det, one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  abel

/-- Exact perturbation identity Eq. (4.15) for a single inexact
inner solve `r_j = B_r^* z_j - M̂ c̃_j`:
`p̃_j = K_r^{-1} z_j + f_j` with `f_j = B_r M̂^{-1} r_j`. -/
theorem inexact_cg_inverse_action_eq {ι β : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
    {q : ι → Fin 3 → ℝ} {M : Matrix (Fin 3 × ι) (Fin 3 × ι) ℂ} (hM : M.PosDef)
    (e : (Fin 2 × ι) ⊕ β ≃ Fin 3 × ι)
    (hV₁ : IsUnit (permutedTopBasis q e))
    {R_H : Matrix β β ℂ} (hR : IsUnit R_H)
    (hHR : R_Hᴴ * R_H =
      1 + (schurWeight (permutedTopBasis q e) (permutedBottomBasis q e))ᴴ *
        schurWeight (permutedTopBasis q e) (permutedBottomBasis q e))
    (z_j : Fin 2 × ι → ℂ) (ctilde_j : β → ℂ) :
    let V₁ := permutedTopBasis q e
    let V₂ := permutedBottomBasis q e
    let M₁ := permutedMassTopLeft M e
    let M₃ := permutedMassTopRight M e
    let W := schurWeight V₁ V₂
    let Mhat := compressedMass (M.reindex e.symm e.symm) W R_H
    let B_r := orthoSchurRightFactor V₁ M₁ M₃ W R_H
    let bhat_j := B_rᴴ *ᵥ z_j
    let r_j := bhat_j - Mhat *ᵥ ctilde_j
    let ptilde_j := (V₁⁻¹ * M₁ * V₁⁻¹ᴴ) *ᵥ z_j - B_r *ᵥ ctilde_j
    let f_j := B_r *ᵥ (Mhat⁻¹ *ᵥ r_j)
    ptilde_j = (reducedStiffnessMatrix q M)⁻¹ *ᵥ z_j + f_j :=
  inexact_cg_inverse_action_alg
    (compressedMass_posDef (posDef_reindex hM e.symm) _ hR hHR)
    (reducedStiffnessMatrix_inv_eq_orthogonalized hM e hV₁ hR hHR) z_j ctilde_j

/-- Residual-to-perturbation norm bound Eq. (4.16):
`‖f_j‖_2 ≤ (‖B_r‖_2 / λ_min(M̂)) ‖r_j‖_2`. -/
theorem inexact_cg_perturbation_norm_le {ι β : Type*}
    [Fintype ι] [Fintype β] [DecidableEq β] [Nonempty β]
    {Mhat : Matrix β β ℂ} (hMhat : Mhat.PosDef)
    (B_r : Matrix (Fin 2 × ι) β ℂ) (r_j : β → ℂ) :
    ‖WithLp.toLp 2 (B_r *ᵥ (Mhat⁻¹ *ᵥ r_j))‖ ≤
      (‖B_r‖ / hMhat.isHermitian.minEigenvalue) * ‖WithLp.toLp 2 r_j‖ := by
  classical
  have h1 := B_r.l2_opNorm_mulVec (WithLp.toLp 2 (Mhat⁻¹ *ᵥ r_j))
  have h2 := Mhat⁻¹.l2_opNorm_mulVec (WithLp.toLp 2 r_j)
  rw [hMhat.l2_opNorm_inv_eq_inv_minEigenvalue] at h2
  calc
    ‖WithLp.toLp 2 (B_r *ᵥ (Mhat⁻¹ *ᵥ r_j))‖
        ≤ ‖B_r‖ * ‖WithLp.toLp 2 (Mhat⁻¹ *ᵥ r_j)‖ := h1
    _ ≤ ‖B_r‖ * (hMhat.isHermitian.minEigenvalue⁻¹ * ‖WithLp.toLp 2 r_j‖) :=
          mul_le_mul_of_nonneg_left h2 (norm_nonneg B_r)
    _ = (‖B_r‖ / hMhat.isHermitian.minEigenvalue) * ‖WithLp.toLp 2 r_j‖ := by
          rw [div_eq_mul_inv, mul_assoc]

/-- Stopping-tolerance perturbation bound Eq. (4.17):
if `‖r_j‖_2 ≤ τ_CG ‖B_r^* z_j‖_2` and `‖z_j‖_2 = 1`, then
`‖f_j‖_2 ≤ (‖B_r‖_2^2 / λ_min(M̂)) τ_CG`. -/
theorem inexact_cg_perturbation_norm_le_tol {ι β : Type*}
    [Fintype ι] [Fintype β] [DecidableEq β] [Nonempty β]
    {Mhat : Matrix β β ℂ} (hMhat : Mhat.PosDef)
    (B_r : Matrix (Fin 2 × ι) β ℂ) (z_j : Fin 2 × ι → ℂ) (r_j : β → ℂ)
    {τ_CG : ℝ} (hτ : 0 ≤ τ_CG)
    (hz : ‖WithLp.toLp 2 z_j‖ = 1)
    (hr : ‖WithLp.toLp 2 r_j‖ ≤ τ_CG * ‖WithLp.toLp 2 (B_rᴴ *ᵥ z_j)‖) :
    ‖WithLp.toLp 2 (B_r *ᵥ (Mhat⁻¹ *ᵥ r_j))‖ ≤
      (‖B_r‖ ^ 2 / hMhat.isHermitian.minEigenvalue) * τ_CG := by
  classical
  have hb : ‖WithLp.toLp 2 (B_rᴴ *ᵥ z_j)‖ ≤ ‖B_r‖ := by
    have h1 := B_rᴴ.l2_opNorm_mulVec (WithLp.toLp 2 z_j)
    change ‖WithLp.toLp 2 (B_rᴴ *ᵥ z_j)‖ ≤ ‖B_rᴴ‖ * ‖WithLp.toLp 2 z_j‖ at h1
    rwa [hz, mul_one, Matrix.l2_opNorm_conjTranspose] at h1
  calc
    ‖WithLp.toLp 2 (B_r *ᵥ (Mhat⁻¹ *ᵥ r_j))‖
        ≤ (‖B_r‖ / hMhat.isHermitian.minEigenvalue) * ‖WithLp.toLp 2 r_j‖ :=
          inexact_cg_perturbation_norm_le hMhat B_r r_j
    _ ≤ (‖B_r‖ / hMhat.isHermitian.minEigenvalue) * (τ_CG * ‖B_r‖) :=
          mul_le_mul_of_nonneg_left (hr.trans (mul_le_mul_of_nonneg_left hb hτ))
            (div_nonneg (norm_nonneg B_r) hMhat.minEigenvalue_pos.le)
    _ = (‖B_r‖ ^ 2 / hMhat.isHermitian.minEigenvalue) * τ_CG := by ring

/-- **Theorem 4.2**: for one cycle of fully
reorthogonalized inverse Lanczos `K_r^{-1} Z_m + F_m = Z_m (T_m + C_m) + β_m z_{m+1} e_m^T`
with `Z_m^* Z_m = I_m`, `‖z_{m+1}‖_2 = 1`, columnwise perturbation bound `‖f_j‖_2 ≤ η`, and
Ritz pair `T_m s = θ s` (`‖s‖_2 = 1`, `v = Z_m s`),
`‖K_r^{-1} v - θ v‖_2 ≤ |β_m e_m^T s| + ‖C_m s‖_2 + √m η`. -/
theorem thm_inverse_lanczos_ritz_bound {ι : Type*} [Fintype ι]
    {m : ℕ} [NeZero m]
    (Kinv : Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ)
    (Z_m : Matrix (Fin 2 × ι) (Fin m) ℂ) (hZ : Z_mᴴ * Z_m = 1)
    (z_next : Fin 2 × ι → ℂ) (hz_next : ‖WithLp.toLp 2 z_next‖ = 1)
    (T_m C_m : Matrix (Fin m) (Fin m) ℂ) (β_m : ℂ)
    (F_m : Matrix (Fin 2 × ι) (Fin m) ℂ) {η : ℝ}
    (hF : ∀ j : Fin m, ‖WithLp.toLp 2 (fun i ↦ F_m i j)‖ ≤ η)
    (hrec : Kinv * Z_m + F_m =
      Z_m * (T_m + C_m) +
        Matrix.vecMulVec (β_m • z_next)
          (Pi.single ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩ 1))
    {s : Fin m → ℂ} {θ : ℂ}
    (hs_eig : T_m *ᵥ s = θ • s)
    (hs_norm : ‖WithLp.toLp 2 s‖ = 1) :
    let lastIdx : Fin m := ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩
    let v : Fin 2 × ι → ℂ := Z_m *ᵥ s
    ‖WithLp.toLp 2 (Kinv *ᵥ v - θ • v)‖ ≤
      ‖β_m * s lastIdx‖ + ‖WithLp.toLp 2 (C_m *ᵥ s)‖ + Real.sqrt m * η := by
  classical
  let lastIdx : Fin m := ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩
  set v : Fin 2 × ι → ℂ := Z_m *ᵥ s
  have hrec_s := congrArg (fun A ↦ A *ᵥ s) hrec
  rw [add_mulVec, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, add_mulVec, mulVec_add,
    hs_eig, mulVec_smul] at hrec_s
  have houter :
      Matrix.vecMulVec (β_m • z_next) (Pi.single lastIdx (1 : ℂ)) *ᵥ s =
        (β_m * s lastIdx) • z_next := by
    ext i
    simp only [Matrix.vecMulVec, Matrix.of_apply, mulVec, dotProduct, Pi.smul_apply,
      smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    ring
  rw [houter] at hrec_s
  have hres : Kinv *ᵥ v - θ • v =
      Z_m *ᵥ (C_m *ᵥ s) + (β_m * s lastIdx) • z_next - F_m *ᵥ s := by
    change Kinv *ᵥ (Z_m *ᵥ s) - θ • (Z_m *ᵥ s) = _
    linear_combination (norm := abel) hrec_s
  have htri :
      ‖WithLp.toLp 2 (Kinv *ᵥ v - θ • v)‖ ≤
        ‖WithLp.toLp 2 (Z_m *ᵥ (C_m *ᵥ s))‖ +
          ‖WithLp.toLp 2 ((β_m * s lastIdx) • z_next)‖ +
          ‖WithLp.toLp 2 (F_m *ᵥ s)‖ := by
    rw [hres]
    have h1 := norm_sub_le (WithLp.toLp 2 (Z_m *ᵥ (C_m *ᵥ s) + (β_m * s lastIdx) • z_next))
      (WithLp.toLp 2 (F_m *ᵥ s))
    have h2 := norm_add_le (WithLp.toLp 2 (Z_m *ᵥ (C_m *ᵥ s)))
      (WithLp.toLp 2 ((β_m * s lastIdx) • z_next))
    change ‖WithLp.toLp 2 (Z_m *ᵥ (C_m *ᵥ s) + (β_m * s lastIdx) • z_next - F_m *ᵥ s)‖ ≤
        ‖WithLp.toLp 2 (Z_m *ᵥ (C_m *ᵥ s) + (β_m * s lastIdx) • z_next)‖ +
          ‖WithLp.toLp 2 (F_m *ᵥ s)‖ at h1
    change ‖WithLp.toLp 2 (Z_m *ᵥ (C_m *ᵥ s) + (β_m * s lastIdx) • z_next)‖ ≤
        ‖WithLp.toLp 2 (Z_m *ᵥ (C_m *ᵥ s))‖ +
          ‖WithLp.toLp 2 ((β_m * s lastIdx) • z_next)‖ at h2
    linarith
  have hZ_iso : ‖WithLp.toLp 2 (Z_m *ᵥ (C_m *ᵥ s))‖ = ‖WithLp.toLp 2 (C_m *ᵥ s)‖ := by
    have hsq : ‖WithLp.toLp 2 (Z_m *ᵥ (C_m *ᵥ s))‖ ^ 2 = ‖WithLp.toLp 2 (C_m *ᵥ s)‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
        euclideanSpace_inner_eq_dotProduct, euclideanSpace_inner_eq_dotProduct]
      have hdot : star (Z_m *ᵥ (C_m *ᵥ s)) ⬝ᵥ (Z_m *ᵥ (C_m *ᵥ s)) =
          star (C_m *ᵥ s) ⬝ᵥ (C_m *ᵥ s) := by
        calc
          star (Z_m *ᵥ (C_m *ᵥ s)) ⬝ᵥ (Z_m *ᵥ (C_m *ᵥ s))
              = (star (C_m *ᵥ s) ᵥ* Z_mᴴ) ⬝ᵥ (Z_m *ᵥ (C_m *ᵥ s)) := by rw [star_mulVec]
          _ = star (C_m *ᵥ s) ⬝ᵥ (Z_mᴴ *ᵥ (Z_m *ᵥ (C_m *ᵥ s))) :=
                (dotProduct_mulVec _ _ _).symm
          _ = star (C_m *ᵥ s) ⬝ᵥ ((Z_mᴴ * Z_m) *ᵥ (C_m *ᵥ s)) := by rw [mulVec_mulVec]
          _ = star (C_m *ᵥ s) ⬝ᵥ (C_m *ᵥ s) := by rw [hZ, one_mulVec]
      exact congrArg Complex.re hdot
    nlinarith [norm_nonneg (WithLp.toLp 2 (Z_m *ᵥ (C_m *ᵥ s))),
      norm_nonneg (WithLp.toLp 2 (C_m *ᵥ s))]
  have hβ_norm : ‖WithLp.toLp 2 ((β_m * s lastIdx) • z_next)‖ = ‖β_m * s lastIdx‖ := by
    change ‖(β_m * s lastIdx) • WithLp.toLp 2 z_next‖ = _
    rw [norm_smul, hz_next, mul_one]
  have hFs_norm : ‖WithLp.toLp 2 (F_m *ᵥ s)‖ ≤ Real.sqrt m * η := by
    have hsum_vec : (WithLp.toLp 2 (F_m *ᵥ s) : EuclideanSpace ℂ (Fin 2 × ι)) =
        ∑ j : Fin m, s j • WithLp.toLp 2 (fun i ↦ F_m i j) := by
      apply WithLp.ofLp_injective 2; ext i; simp [mulVec, dotProduct, mul_comm]
    have hle1 : ‖WithLp.toLp 2 (F_m *ᵥ s)‖ ≤ ∑ j : Fin m, ‖s j‖ * η := by
      rw [hsum_vec]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hF j) (norm_nonneg (s j))
    have hη_nonneg : 0 ≤ η := (norm_nonneg _).trans (hF ⟨0, NeZero.pos m⟩)
    have hsq_cs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
      (fun j ↦ ‖s j‖) (fun _ ↦ η)
    have hs_sq : ∑ j : Fin m, ‖s j‖ ^ 2 = 1 := by
      have h1 : ‖WithLp.toLp 2 s‖ ^ 2 = 1 := by rw [hs_norm]; norm_num
      rw [EuclideanSpace.norm_sq_eq] at h1
      simpa using h1
    rw [hs_sq, one_mul, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsq_cs
    have hsqrt_eq : Real.sqrt ((m : ℝ) * η ^ 2) = Real.sqrt m * η := by
      rw [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq hη_nonneg]
    exact hle1.trans (hsqrt_eq ▸ Real.le_sqrt_of_sq_le hsq_cs)
  rw [hZ_iso, hβ_norm] at htri
  linarith

/-- **Algorithm 1** eigenvector and eigenvalue recovery:
if `K_r^{-1} v_i = θ_i v_i` with `θ_i ≠ 0`, `λ̃_i = θ_i^{-1}`, and
`M U_i = U_r Q_r^{1/2} v_i`, then `K U_i = λ̃_i M U_i`. -/
theorem alg_inverse_lanczos_recovery {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ι → Fin 3 → ℝ} (hq : NonParallelAllOnes q)
    {M : Matrix (Fin 3 × ι) (Fin 3 × ι) ℂ} (hM : M.PosDef)
    (v_i : Fin 2 × ι → ℂ) (θ_i : ℂ) (hθ : θ_i ≠ 0)
    (hv_eig : (reducedStiffnessMatrix q M)⁻¹ *ᵥ v_i = θ_i • v_i)
    (U_i : Fin 3 × ι → ℂ)
    (hMU : M *ᵥ U_i = (transverseBasis q * reducedCurlDiagSqrt q) *ᵥ v_i) :
    stiffnessMatrix q *ᵥ U_i = θ_i⁻¹ • (M *ᵥ U_i) := by
  have hKr_det : IsUnit (reducedStiffnessMatrix q M).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (reducedStiffnessMatrix_posDef hq hM).isUnit
  have hM_det : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit
  have hKr_v : reducedStiffnessMatrix q M *ᵥ v_i = θ_i⁻¹ • v_i := by
    have h1 := congrArg (fun w ↦ reducedStiffnessMatrix q M *ᵥ w) hv_eig
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hKr_det, one_mulVec, mulVec_smul] at h1
    calc
      reducedStiffnessMatrix q M *ᵥ v_i
          = θ_i⁻¹ • (θ_i • (reducedStiffnessMatrix q M *ᵥ v_i)) := by
              rw [smul_smul, inv_mul_cancel₀ hθ, one_smul]
      _ = θ_i⁻¹ • v_i := by rw [← h1]
  let V : Matrix (Fin 3 × ι) (Fin 2 × ι) ℂ := transverseBasis q * reducedCurlDiagSqrt q
  have hK_fac : stiffnessMatrix q = V * Vᴴ := by
    obtain ⟨_, _, _, hK_decomp, _, _⟩ := thm_null_space_free_basis hq
    calc
      stiffnessMatrix q = transverseBasis q * reducedCurlDiag q * (transverseBasis q)ᴴ := hK_decomp
      _ = transverseBasis q * (reducedCurlDiagSqrt q * reducedCurlDiagSqrt q) *
            (transverseBasis q)ᴴ := by rw [reducedCurlDiagSqrt_mul_self hq]
      _ = V * Vᴴ := by
            simp only [V, Matrix.conjTranspose_mul, reducedCurlDiagSqrt_conjTranspose,
              Matrix.mul_assoc]
  have hU_eq : U_i = M⁻¹ *ᵥ (V *ᵥ v_i) := by
    rw [← hMU, mulVec_mulVec, Matrix.nonsing_inv_mul M hM_det, one_mulVec]
  calc
    stiffnessMatrix q *ᵥ U_i = (V * Vᴴ) *ᵥ (M⁻¹ *ᵥ (V *ᵥ v_i)) := by rw [hK_fac, hU_eq]
    _ = V *ᵥ ((Vᴴ * M⁻¹ * V) *ᵥ v_i) := by simp only [mulVec_mulVec, Matrix.mul_assoc]
    _ = V *ᵥ (reducedStiffnessMatrix q M *ᵥ v_i) := by
          rw [reducedStiffnessMatrix_eq]
          simp only [V, Matrix.conjTranspose_mul,
            reducedCurlDiagSqrt_conjTranspose, Matrix.mul_assoc]
    _ = V *ᵥ (θ_i⁻¹ • v_i) := by rw [hKr_v]
    _ = θ_i⁻¹ • (M *ᵥ U_i) := by rw [mulVec_smul, hMU]

end InexactCGAndRitzBound

/-- Non-vacuity witness for `exists_factor_one_add_conjTranspose_mul_self` and Theorem 4.1. -/
theorem witness_inverseLanczos_nondegenerate :
    let W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun _ _ ↦ 1
    let j0 : FourierModeIdx 1 := fun _ ↦ ⟨0, Finset.mem_Ico.mpr ⟨by norm_num, by norm_num⟩⟩
    let Qtilde : Matrix (Fin 3 × FourierModeIdx 1) (Fin 2) ℂ :=
      Matrix.of fun ⟨c, j⟩ b ↦ if c = b.castSucc ∧ j = j0 then 1 else 0
    let E : (Fin 6 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ :=
      fun x ↦ Matrix.diagonal ![1 + (Real.cos (x 0)) ^ 2, 2, 3]
    (∃! R_H : Matrix (Fin 2) (Fin 2) ℂ, R_H.IsUpperTriangular ∧ (∀ i, 0 < R_H i i) ∧
        IsUnit R_H ∧ R_Hᴴ * R_H = 1 + Wᴴ * W) ∧
      (Qtildeᴴ * Qtilde = 1 ∧
        (Qtildeᴴ * pseudospectralMass 1 (fun _ ↦ 2 * Real.pi) E * Qtilde).l2CondNumber ≤ 3) := by
  intro W j0 Qtilde E
  refine ⟨exists_factor_one_add_conjTranspose_mul_self W, ?_⟩
  have hQ : Qtildeᴴ * Qtilde = 1 := by
    ext b₁ b₂; fin_cases b₁ <;> fin_cases b₂ <;>
      simp [Qtilde, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
  have hE : ∀ m : GridPointIdx 1, (E (gridPoint6D (fun _ ↦ 2 * Real.pi) 1 m)).PosDef := fun m ↦
    Matrix.posDef_diagonal_iff.mpr fun c ↦ by
      fin_cases c <;> [exact add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _); norm_num; norm_num]
  obtain ⟨_, _, _, _, _, _, _, _, hbound⟩ :=
    thm_condition_number_Mhat 1 Nat.one_pos (fun _ ↦ 2 * Real.pi) E hE hQ
  obtain ⟨hle1, hle2⟩ := hbound (witness_projectionGrid_nondegenerate).2.2.2.1
  exact ⟨hQ, (hle1.trans hle2).trans (by norm_num)⟩
end Papers.arxiv_2609_06965
