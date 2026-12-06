module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Morris Ang, Gefei Cai, Jesper Lykke
   Jacobsen, Rongvoram Nivesvivat, Paul Roux, Xin Sun, Baojun Wu, "Exact solution of three-point
   functions in critical loop models", arXiv:2604.05503 (v1), https://arxiv.org/abs/2604.05503v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_05503.Defs

/-! # Symmetries, Diagonal Reduction, and Special Cases of Structure Constants

This module establishes the fundamental algebraic and analytic properties of the three-point
structure constants $C_{123}$ and normalized ratios $\omega_{123}$ in 2D critical loop models.

## Main declarations

* **Permutation & sign-reflection symmetries**: `threePointAdmissible_swap₁₂`,
  `threePointAdmissible_swap₂₃`, `structureConstant_swap₁₂`, `structureConstant_swap₂₃`,
  `structureConstant_cycle`, `structureConstant_neg_s`, `normalizedThreePointRatioSq_swap₁₂`,
  `normalizedThreePointRatioSq_swap₂₃`.
* **Diagonal reduction to imaginary DOZZ**: `imaginaryDOZZ`, `structureConstant_diagonal`.
* **Field-renormalization invariance & normalization**: `renormalizeStructureConstant`,
  `renormalizedRatioSq_invariant`, `normalizedThreePointRatioSq_identity_self`,
  `normalizedThreePointRatioSq_twoPoint`.
* **Closed-form special cases & Barnes shift relations**: `structureConstant_twoLegWatermelon_eq`,
  `structureConstant_identity_self_eq`, `structureConstant_identity_twoLeg_eq`,
  `doubleGamma_two_sub_inv_eq`, `doubleGamma_two_inv_sub_eq`, `doubleGamma_self_eq_mul_add_inv`,
  `doubleGamma_inv_eq_mul_add`, `structureConstant_identity_self_shifted`.

## Source correspondence

* `main-text.tex` (`arXiv:2604.05503v1`), Section
  *Three-point functions*, plus special-case
  evaluations used in *Transfer matrix*, *Conformal bootstrap*, and *The probabilistic method*.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Real Finset

namespace Papers.arxiv_2604_05503

/-! ### 1. Permutation and Sign-Reflection Symmetries -/

section Symmetry

/-- Admissibility is symmetric under swapping the first two primary labels. -/
theorem threePointAdmissible_swap₁₂ (V₁ V₂ V₃ : PrimaryLabel) :
    ThreePointAdmissible V₁ V₂ V₃ ↔ ThreePointAdmissible V₂ V₁ V₃ := by
  simp only [threePointAdmissible_iff, Nat.add_comm V₁.twoR V₂.twoR]
  tauto

/-- Admissibility is symmetric under swapping the last two primary labels. -/
theorem threePointAdmissible_swap₂₃ (V₁ V₂ V₃ : PrimaryLabel) :
    ThreePointAdmissible V₁ V₂ V₃ ↔ ThreePointAdmissible V₁ V₃ V₂ := by
  simp only [threePointAdmissible_iff, Nat.add_right_comm V₁.twoR V₂.twoR V₃.twoR]
  tauto

/-- Admissibility is invariant under cyclic permutation of the three labels. -/
theorem threePointAdmissible_cycle (V₁ V₂ V₃ : PrimaryLabel) :
    ThreePointAdmissible V₁ V₂ V₃ ↔ ThreePointAdmissible V₂ V₃ V₁ :=
  (threePointAdmissible_swap₁₂ V₁ V₂ V₃).trans (threePointAdmissible_swap₂₃ V₂ V₁ V₃)

/-- Swapping the first two labels permutes `(ε₁, ε₂, ε₃) ↦ (ε₂, ε₁, ε₃)` in `threePointArg`. -/
theorem threePointArg_swap₁₂ (β : ℝ) (V₁ V₂ V₃ : PrimaryLabel) (ε : SignTriple) :
    threePointArg β V₁ V₂ V₃ ε = threePointArg β V₂ V₁ V₃ (ε.2.1, ε.1, ε.2.2) := by
  simp only [threePointArg_def]
  congr 1
  · congr 1
    · congr 1
      norm_cast
      congr 1
      ring
  · congr 1
    ring

/-- Swapping the last two labels permutes `(ε₁, ε₂, ε₃) ↦ (ε₁, ε₃, ε₂)` in `threePointArg`. -/
theorem threePointArg_swap₂₃ (β : ℝ) (V₁ V₂ V₃ : PrimaryLabel) (ε : SignTriple) :
    threePointArg β V₁ V₂ V₃ ε = threePointArg β V₁ V₃ V₂ (ε.1, ε.2.2, ε.2.1) := by
  simp only [threePointArg_def]
  congr 1
  · congr 1
    · congr 1
      norm_cast
      congr 1
      ring
  · congr 1
    ring

/-- Negating all three momentum parameters `(s₁, s₂, s₃) ↦ (-s₁, -s₂, -s₃)` corresponds to
flipping all three signs `(ε₁, ε₂, ε₃) ↦ (!ε₁, !ε₂, !ε₃)` in `threePointArg`. -/
theorem threePointArg_neg_s (β : ℝ) (V₁ V₂ V₃ : PrimaryLabel) (ε : SignTriple) :
    threePointArg β ⟨V₁.twoR, -V₁.s⟩ ⟨V₂.twoR, -V₂.s⟩ ⟨V₃.twoR, -V₃.s⟩ ε =
      threePointArg β V₁ V₂ V₃ (!ε.1, !ε.2.1, !ε.2.2) := by
  simp only [threePointArg_def, signVal_not, Complex.ofReal_neg]
  have habs :
      |signVal ε.1 * ((V₁.twoR : ℝ) / 2) + signVal ε.2.1 * ((V₂.twoR : ℝ) / 2) +
          signVal ε.2.2 * ((V₃.twoR : ℝ) / 2)| =
        |-signVal ε.1 * ((V₁.twoR : ℝ) / 2) + -signVal ε.2.1 * ((V₂.twoR : ℝ) / 2) +
          -signVal ε.2.2 * ((V₃.twoR : ℝ) / 2)| := by
    rw [← abs_neg]
    congr 1
    ring
  rw [habs]
  congr 1
  ring

private def swap₁₂SignEquiv : SignTriple ≃ SignTriple where
  toFun ε := (ε.2.1, ε.1, ε.2.2)
  invFun ε := (ε.2.1, ε.1, ε.2.2)
  left_inv ε := by rcases ε with ⟨a, b, c⟩; rfl
  right_inv ε := by rcases ε with ⟨a, b, c⟩; rfl

private def swap₂₃SignEquiv : SignTriple ≃ SignTriple where
  toFun ε := (ε.1, ε.2.2, ε.2.1)
  invFun ε := (ε.1, ε.2.2, ε.2.1)
  left_inv ε := by rcases ε with ⟨a, b, c⟩; rfl
  right_inv ε := by rcases ε with ⟨a, b, c⟩; rfl

private def negSignEquiv : SignTriple ≃ SignTriple where
  toFun ε := (!ε.1, !ε.2.1, !ε.2.2)
  invFun ε := (!ε.1, !ε.2.1, !ε.2.2)
  left_inv ε := by rcases ε with ⟨a, b, c⟩; simp
  right_inv ε := by rcases ε with ⟨a, b, c⟩; simp

/-- Structure constant symmetry $C_{123} = C_{213}$ under swapping the first two fields. -/
theorem structureConstant_swap₁₂ (β : ℝ) (V₁ V₂ V₃ : PrimaryLabel) :
    structureConstant β V₁ V₂ V₃ = structureConstant β V₂ V₁ V₃ := by
  rw [structureConstant_def, structureConstant_def]
  rw [← Equiv.prod_comp swap₁₂SignEquiv
    (fun ε ↦ (Complex.doubleGamma β (threePointArg β V₂ V₁ V₃ ε))⁻¹)]
  refine Finset.prod_congr rfl fun ε _ ↦ ?_
  dsimp [swap₁₂SignEquiv]
  rw [threePointArg_swap₁₂]

/-- Structure constant symmetry $C_{123} = C_{132}$ under swapping the last two fields. -/
theorem structureConstant_swap₂₃ (β : ℝ) (V₁ V₂ V₃ : PrimaryLabel) :
    structureConstant β V₁ V₂ V₃ = structureConstant β V₁ V₃ V₂ := by
  rw [structureConstant_def, structureConstant_def]
  rw [← Equiv.prod_comp swap₂₃SignEquiv
    (fun ε ↦ (Complex.doubleGamma β (threePointArg β V₁ V₃ V₂ ε))⁻¹)]
  refine Finset.prod_congr rfl fun ε _ ↦ ?_
  dsimp [swap₂₃SignEquiv]
  rw [threePointArg_swap₂₃]

/-- Cyclic symmetry $C_{123} = C_{231}$ of the three-point structure constant. -/
theorem structureConstant_cycle (β : ℝ) (V₁ V₂ V₃ : PrimaryLabel) :
    structureConstant β V₁ V₂ V₃ = structureConstant β V₂ V₃ V₁ := by
  rw [structureConstant_swap₁₂, structureConstant_swap₂₃]

/-- Sign-reflection invariance
$C_{(r_1,-s_1)(r_2,-s_2)(r_3,-s_3)} = C_{(r_1,s_1)(r_2,s_2)(r_3,s_3)}$
under reversing all three momentum parameters. -/
theorem structureConstant_neg_s (β : ℝ) (V₁ V₂ V₃ : PrimaryLabel) :
    structureConstant β ⟨V₁.twoR, -V₁.s⟩ ⟨V₂.twoR, -V₂.s⟩ ⟨V₃.twoR, -V₃.s⟩ =
      structureConstant β V₁ V₂ V₃ := by
  rw [structureConstant_def, structureConstant_def]
  rw [← Equiv.prod_comp negSignEquiv
    (fun ε ↦ (Complex.doubleGamma β (threePointArg β V₁ V₂ V₃ ε))⁻¹)]
  refine Finset.prod_congr rfl fun ε _ ↦ ?_
  dsimp [negSignEquiv]
  rw [threePointArg_neg_s]

/-- Normalized ratio squared $\omega_{123}^2$ is invariant under swapping the first two labels. -/
theorem normalizedThreePointRatioSq_swap₁₂ (β : ℝ) (V₁ V₂ V₃ : PrimaryLabel) :
    normalizedThreePointRatioSq β V₁ V₂ V₃ = normalizedThreePointRatioSq β V₂ V₁ V₃ := by
  rw [normalizedThreePointRatioSq_def, normalizedThreePointRatioSq_def,
    structureConstant_swap₁₂ β V₁ V₂ V₃]
  ring

/-- Normalized ratio squared $\omega_{123}^2$ is invariant under swapping the last two labels. -/
theorem normalizedThreePointRatioSq_swap₂₃ (β : ℝ) (V₁ V₂ V₃ : PrimaryLabel) :
    normalizedThreePointRatioSq β V₁ V₂ V₃ = normalizedThreePointRatioSq β V₁ V₃ V₂ := by
  rw [normalizedThreePointRatioSq_def, normalizedThreePointRatioSq_def,
    structureConstant_swap₂₃ β V₁ V₂ V₃]
  ring

/-- Normalized ratio squared $\omega_{123}^2$ is invariant under cyclic permutation of labels. -/
theorem normalizedThreePointRatioSq_cycle (β : ℝ) (V₁ V₂ V₃ : PrimaryLabel) :
    normalizedThreePointRatioSq β V₁ V₂ V₃ = normalizedThreePointRatioSq β V₂ V₃ V₁ := by
  rw [normalizedThreePointRatioSq_swap₁₂, normalizedThreePointRatioSq_swap₂₃]

end Symmetry

/-! ### 2. Diagonal Reduction to the Imaginary DOZZ Formula -/

section Diagonal

/-- The imaginary DOZZ structure constant for three diagonal fields $V_{(0,s_1)}$, $V_{(0,s_2)}$,
$V_{(0,s_3)}$ (`\label{C123}` at $r_1 = r_2 = r_3 = 0$):
$$C^{\mathrm{imDOZZ}}_\beta(s_1, s_2, s_3) =
  \prod_{\epsilon_1, \epsilon_2, \epsilon_3 \in \{\pm 1\}}
  \Gamma_\beta^{-1}\!\left(\frac{Q(\beta)}{2}
  + \frac{\beta^{-1}}{2}(\epsilon_1 s_1 + \epsilon_2 s_2 + \epsilon_3 s_3)\right).$$ -/
@[expose] def imaginaryDOZZ (β : ℝ) (s₁ s₂ s₃ : ℂ) : ℂ :=
  ∏ ε : SignTriple,
    (Complex.doubleGamma β
      (Complex.doubleGammaQ β / 2 +
        ((β⁻¹ : ℝ) : ℂ) / 2 *
          ((signVal ε.1 : ℂ) * s₁ + (signVal ε.2.1 : ℂ) * s₂ +
            (signVal ε.2.2 : ℂ) * s₃)))⁻¹

theorem imaginaryDOZZ_def (β : ℝ) (s₁ s₂ s₃ : ℂ) :
    imaginaryDOZZ β s₁ s₂ s₃ =
      ∏ ε : SignTriple,
        (Complex.doubleGamma β
          (Complex.doubleGammaQ β / 2 +
            ((β⁻¹ : ℝ) : ℂ) / 2 *
              ((signVal ε.1 : ℂ) * s₁ + (signVal ε.2.1 : ℂ) * s₂ +
                (signVal ε.2.2 : ℂ) * s₃)))⁻¹ := rfl

/-- On diagonal fields ($r_1 = r_2 = r_3 = 0$), the $|\sum_i \epsilon_i r_i|$ term in
`threePointArg` vanishes identically. -/
theorem threePointArg_diagonal (β : ℝ) (s₁ s₂ s₃ : ℂ) (ε : SignTriple) :
    threePointArg β ⟨0, s₁⟩ ⟨0, s₂⟩ ⟨0, s₃⟩ ε =
      Complex.doubleGammaQ β / 2 +
        ((β⁻¹ : ℝ) : ℂ) / 2 *
          ((signVal ε.1 : ℂ) * s₁ + (signVal ε.2.1 : ℂ) * s₂ +
            (signVal ε.2.2 : ℂ) * s₃) := by
  simp [threePointArg_def]

/-- Setting $r_1 = r_2 = r_3 = 0$ in `\label{C123}` recovers the imaginary DOZZ three-point
structure constant. -/
theorem structureConstant_diagonal (β : ℝ) (s₁ s₂ s₃ : ℂ) :
    structureConstant β ⟨0, s₁⟩ ⟨0, s₂⟩ ⟨0, s₃⟩ = imaginaryDOZZ β s₁ s₂ s₃ := by
  rw [structureConstant_def, imaginaryDOZZ_def]
  refine Finset.prod_congr rfl fun ε _ ↦ ?_
  rw [threePointArg_diagonal]

/-- Symmetry of the imaginary DOZZ formula under swapping the first two momentum parameters. -/
theorem imaginaryDOZZ_swap₁₂ (β : ℝ) (s₁ s₂ s₃ : ℂ) :
    imaginaryDOZZ β s₁ s₂ s₃ = imaginaryDOZZ β s₂ s₁ s₃ := by
  rw [← structureConstant_diagonal, ← structureConstant_diagonal, structureConstant_swap₁₂]

/-- Symmetry of the imaginary DOZZ formula under swapping the last two momentum parameters. -/
theorem imaginaryDOZZ_swap₂₃ (β : ℝ) (s₁ s₂ s₃ : ℂ) :
    imaginaryDOZZ β s₁ s₂ s₃ = imaginaryDOZZ β s₁ s₃ s₂ := by
  rw [← structureConstant_diagonal, ← structureConstant_diagonal, structureConstant_swap₂₃]

/-- Sign-reflection invariance of the imaginary DOZZ formula under $(s_1, s_2, s_3) \mapsto
(-s_1, -s_2, -s_3)$. -/
theorem imaginaryDOZZ_neg (β : ℝ) (s₁ s₂ s₃ : ℂ) :
    imaginaryDOZZ β (-s₁) (-s₂) (-s₃) = imaginaryDOZZ β s₁ s₂ s₃ := by
  rw [← structureConstant_diagonal, ← structureConstant_diagonal]
  exact structureConstant_neg_s β ⟨0, s₁⟩ ⟨0, s₂⟩ ⟨0, s₃⟩

end Diagonal

/-! ### 3. Field-Renormalization Invariance and Normalization -/

section Renormalization

/-- Action of a diagonal field renormalization $V_{(r,s)} \mapsto \lambda_{(r,s)} V_{(r,s)}$ on
three-point structure constants $C_{123} \mapsto \lambda_1 \lambda_2 \lambda_3 C_{123}$. -/
@[expose] def renormalizeStructureConstant (lam : PrimaryLabel → ℂ)
    (C : PrimaryLabel → PrimaryLabel → PrimaryLabel → ℂ)
    (V₁ V₂ V₃ : PrimaryLabel) : ℂ :=
  lam V₁ * lam V₂ * lam V₃ * C V₁ V₂ V₃

theorem renormalizeStructureConstant_def (lam : PrimaryLabel → ℂ)
    (C : PrimaryLabel → PrimaryLabel → PrimaryLabel → ℂ)
    (V₁ V₂ V₃ : PrimaryLabel) :
    renormalizeStructureConstant lam C V₁ V₂ V₃ =
      lam V₁ * lam V₂ * lam V₃ * C V₁ V₂ V₃ := rfl

/-- The squared normalized ratio $\frac{C_{123}^2 C_{000}}{C_{011} C_{022} C_{033}}$ is
invariant under arbitrary nonvanishing field rescalings
$V_{(r,s)} \mapsto \lambda_{(r,s)} V_{(r,s)}$. -/
theorem renormalizedRatioSq_invariant
    (lam : PrimaryLabel → ℂ)
    (C : PrimaryLabel → PrimaryLabel → PrimaryLabel → ℂ)
    {V₀ V₁ V₂ V₃ : PrimaryLabel}
    (h₀ : lam V₀ ≠ 0) (h₁ : lam V₁ ≠ 0) (h₂ : lam V₂ ≠ 0) (h₃ : lam V₃ ≠ 0) :
    (renormalizeStructureConstant lam C V₁ V₂ V₃) ^ 2 *
        renormalizeStructureConstant lam C V₀ V₀ V₀ /
      (renormalizeStructureConstant lam C V₀ V₁ V₁ *
        renormalizeStructureConstant lam C V₀ V₂ V₂ *
        renormalizeStructureConstant lam C V₀ V₃ V₃) =
    (C V₁ V₂ V₃) ^ 2 * C V₀ V₀ V₀ /
      (C V₀ V₁ V₁ * C V₀ V₂ V₂ * C V₀ V₃ V₃) := by
  simp only [renormalizeStructureConstant_def]
  set scale : ℂ := lam V₀ ^ 3 * lam V₁ ^ 2 * lam V₂ ^ 2 * lam V₃ ^ 2
  have hscale : scale ≠ 0 := by
    dsimp [scale]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 h₀) (pow_ne_zero 2 h₁))
      (pow_ne_zero 2 h₂)) (pow_ne_zero 2 h₃)
  have hnum :
      (lam V₁ * lam V₂ * lam V₃ * C V₁ V₂ V₃) ^ 2 *
          (lam V₀ * lam V₀ * lam V₀ * C V₀ V₀ V₀) =
        scale * ((C V₁ V₂ V₃) ^ 2 * C V₀ V₀ V₀) := by
    dsimp [scale]; ring
  have hden :
      (lam V₀ * lam V₁ * lam V₁ * C V₀ V₁ V₁) *
          (lam V₀ * lam V₂ * lam V₂ * C V₀ V₂ V₂) *
          (lam V₀ * lam V₃ * lam V₃ * C V₀ V₃ V₃) =
        scale * (C V₀ V₁ V₁ * C V₀ V₂ V₂ * C V₀ V₃ V₃) := by
    dsimp [scale]; ring
  rw [hnum, hden, mul_div_mul_left _ _ hscale]

/-- Self-normalization $\omega_{000}^2 = 1$ at the degenerate identity field
$V_0 = V_{(0, 1 - \beta^2)}$ whenever $C_{000} \neq 0$. -/
theorem normalizedThreePointRatioSq_identity_self {β : ℝ}
    (h₀ : structureConstant β (identityLabel (β : ℂ)) (identityLabel (β : ℂ))
      (identityLabel (β : ℂ)) ≠ 0) :
    normalizedThreePointRatioSq β (identityLabel (β : ℂ)) (identityLabel (β : ℂ))
      (identityLabel (β : ℂ)) = 1 := by
  rw [normalizedThreePointRatioSq_def]
  set C₀ := structureConstant β (identityLabel (β : ℂ)) (identityLabel (β : ℂ))
    (identityLabel (β : ℂ))
  have hden : C₀ * C₀ * C₀ ≠ 0 := mul_ne_zero (mul_ne_zero h₀ h₀) h₀
  rw [show C₀ ^ 2 * C₀ = C₀ * C₀ * C₀ by ring, div_self hden]

/-- Two-point normalization $\omega_{0VV}^2 = 1$ whenever $C_{000} \neq 0$ and
$C_{0VV} \neq 0$. -/
theorem normalizedThreePointRatioSq_twoPoint {β : ℝ} {V : PrimaryLabel}
    (h₀ : structureConstant β (identityLabel (β : ℂ)) (identityLabel (β : ℂ))
      (identityLabel (β : ℂ)) ≠ 0)
    (hV : structureConstant β (identityLabel (β : ℂ)) V V ≠ 0) :
    normalizedThreePointRatioSq β (identityLabel (β : ℂ)) V V = 1 := by
  rw [normalizedThreePointRatioSq_def]
  set C₀ := structureConstant β (identityLabel (β : ℂ)) (identityLabel (β : ℂ))
    (identityLabel (β : ℂ))
  set Cᵥ := structureConstant β (identityLabel (β : ℂ)) V V
  have hden : C₀ * Cᵥ * Cᵥ ≠ 0 := mul_ne_zero (mul_ne_zero h₀ hV) hV
  rw [show Cᵥ ^ 2 * C₀ = C₀ * Cᵥ * Cᵥ by ring, div_self hden]

end Renormalization

/-! ### 4. Closed-Form 8-Factor Expansions and Barnes Shift Identities -/

section SpecialCases

private theorem prod_signTriple (f : SignTriple → ℂ) :
    (∏ ε : SignTriple, f ε) =
      (f (true, true, true) * f (true, true, false)) *
        ((f (true, false, true) * f (true, false, false)) *
          ((f (false, true, true) * f (false, true, false)) *
            (f (false, false, true) * f (false, false, false)))) := by
  rw [Fintype.prod_prod_type]
  simp only [Fintype.prod_bool, Fintype.prod_prod_type]
  ring

private theorem threePointArg_identity_eval {β : ℝ} (hβ : 0 < β) (ε : SignTriple) :
    threePointArg β (identityLabel (β : ℂ)) (identityLabel (β : ℂ))
      (identityLabel (β : ℂ)) ε =
      ((β : ℂ) + ((β⁻¹ : ℝ) : ℂ)) / 2 +
        ((signVal ε.1 : ℂ) + (signVal ε.2.1 : ℂ) + (signVal ε.2.2 : ℂ)) *
          (((β⁻¹ : ℝ) : ℂ) - (β : ℂ)) / 2 := by
  have hbC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have hbinv : ((β⁻¹ : ℝ) : ℂ) * (β : ℂ) = 1 := by
    rw [Complex.ofReal_inv]
    exact inv_mul_cancel₀ hbC
  have hQ : Complex.doubleGammaQ β = (β : ℂ) + ((β⁻¹ : ℝ) : ℂ) := by
    rw [Complex.doubleGammaQ_def]
    push_cast
    rfl
  simp only [threePointArg_def, identityLabel_twoR, identityLabel_s, Nat.cast_zero, zero_div,
    mul_zero, add_zero, abs_zero, Complex.ofReal_zero, hQ]
  linear_combination
    -(((signVal ε.1 : ℂ) + (signVal ε.2.1 : ℂ) + (signVal ε.2.2 : ℂ)) * (β : ℂ) / 2) * hbinv

private theorem threePointArg_identity_twoLeg_eval {β : ℝ} (hβ : 0 < β) (ε : SignTriple) :
    threePointArg β (identityLabel (β : ℂ)) twoLegWatermelon twoLegWatermelon ε =
      ((β : ℂ) + ((β⁻¹ : ℝ) : ℂ)) / 2 +
        ((β : ℂ) / 2) * ((|signVal ε.2.1 + signVal ε.2.2| : ℝ) : ℂ) +
        (signVal ε.1 : ℂ) * (((β⁻¹ : ℝ) : ℂ) - (β : ℂ)) / 2 := by
  have hbC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have hbinv : ((β⁻¹ : ℝ) : ℂ) * (β : ℂ) = 1 := by
    rw [Complex.ofReal_inv]
    exact inv_mul_cancel₀ hbC
  have hQ : Complex.doubleGammaQ β = (β : ℂ) + ((β⁻¹ : ℝ) : ℂ) := by
    rw [Complex.doubleGammaQ_def]
    push_cast
    rfl
  simp only [threePointArg_def, identityLabel_twoR, identityLabel_s, twoLegWatermelon_twoR,
    twoLegWatermelon_s, Nat.cast_zero, Nat.cast_ofNat, zero_div,
    div_self (two_ne_zero : (2 : ℝ) ≠ 0), mul_zero, zero_add, mul_one, hQ]
  linear_combination -((signVal ε.1 : ℂ) * (β : ℂ) / 2) * hbinv

/-- Closed-form 8-factor evaluation of the three-leg watermelon structure constant
$C_{(1,0)(1,0)(1,0)}$ (`\label{C123}` at $V_1 = V_2 = V_3 = V_{(1,0)}$):
$$C_{(1,0)(1,0)(1,0)} = \Gamma_\beta^{-2}\!\left(\frac{Q(\beta)}{2} + \frac{3\beta}{2}\right)
  \Gamma_\beta^{-6}\!\left(\frac{Q(\beta)}{2} + \frac{\beta}{2}\right).$$ -/
theorem structureConstant_twoLegWatermelon_eq (β : ℝ) :
    structureConstant β twoLegWatermelon twoLegWatermelon twoLegWatermelon =
      (Complex.doubleGamma β (Complex.doubleGammaQ β / 2 + 3 * (β : ℂ) / 2))⁻¹ ^ 2 *
        (Complex.doubleGamma β (Complex.doubleGammaQ β / 2 + (β : ℂ) / 2))⁻¹ ^ 6 := by
  rw [structureConstant_def, prod_signTriple]
  simp only [threePointArg_def, twoLegWatermelon_twoR, twoLegWatermelon_s, signVal_true,
    signVal_false]
  norm_num
  have h1 : Complex.doubleGammaQ β / 2 + (β : ℂ) / 2 * 3 =
      Complex.doubleGammaQ β / 2 + 3 * (β : ℂ) / 2 := by ring
  rw [h1]
  ring

/-- Closed-form 8-factor evaluation of the identity three-point constant $C_{000}$
($V_0 = V_{(0, 1 - \beta^2)}$) for $\beta > 0$:
$$C_{000} = \Gamma_\beta^{-1}(2\beta^{-1} - \beta)\, \Gamma_\beta^{-3}(\beta^{-1})\,
  \Gamma_\beta^{-3}(\beta)\, \Gamma_\beta^{-1}(2\beta - \beta^{-1}).$$ -/
theorem structureConstant_identity_self_eq {β : ℝ} (hβ : 0 < β) :
    structureConstant β (identityLabel (β : ℂ)) (identityLabel (β : ℂ))
      (identityLabel (β : ℂ)) =
      (Complex.doubleGamma β (2 * ((β⁻¹ : ℝ) : ℂ) - (β : ℂ)))⁻¹ *
        (Complex.doubleGamma β ((β⁻¹ : ℝ) : ℂ))⁻¹ ^ 3 *
        (Complex.doubleGamma β (β : ℂ))⁻¹ ^ 3 *
        (Complex.doubleGamma β (2 * (β : ℂ) - ((β⁻¹ : ℝ) : ℂ)))⁻¹ := by
  rw [structureConstant_def, prod_signTriple]
  simp only [threePointArg_identity_eval hβ, signVal_true, signVal_false, Complex.ofReal_one,
    Complex.ofReal_neg]
  ring_nf

/-- Closed-form 8-factor evaluation of the two-point structure constant
$C_{0,(1,0),(1,0)}$ ($V_0 = V_{(0, 1 - \beta^2)}$) for $\beta > 0$:
$$C_{0,(1,0),(1,0)} = \Gamma_\beta^{-2}(\beta + \beta^{-1})\,
  \Gamma_\beta^{-2}(2\beta)\, \Gamma_\beta^{-2}(\beta^{-1})\, \Gamma_\beta^{-2}(\beta).$$ -/
theorem structureConstant_identity_twoLeg_eq {β : ℝ} (hβ : 0 < β) :
    structureConstant β (identityLabel (β : ℂ)) twoLegWatermelon twoLegWatermelon =
      (Complex.doubleGamma β ((β : ℂ) + ((β⁻¹ : ℝ) : ℂ)))⁻¹ ^ 2 *
        (Complex.doubleGamma β (2 * (β : ℂ)))⁻¹ ^ 2 *
        (Complex.doubleGamma β ((β⁻¹ : ℝ) : ℂ))⁻¹ ^ 2 *
        (Complex.doubleGamma β (β : ℂ))⁻¹ ^ 2 := by
  rw [structureConstant_def, prod_signTriple]
  simp only [threePointArg_identity_twoLeg_eval hβ, signVal_true, signVal_false,
    Complex.ofReal_one, Complex.ofReal_neg]
  norm_num
  ring_nf

/-- Barnes shift relation shifting $\Gamma_\beta(2\beta - \beta^{-1})$ by $+\beta^{-1}$ to
$\Gamma_\beta(2\beta)$. -/
theorem doubleGamma_two_sub_inv_eq {β : ℝ} (hβ : 0 < β) :
    Complex.doubleGamma β (2 * (β : ℂ) - ((β⁻¹ : ℝ) : ℂ)) =
      Complex.doubleGamma β (2 * (β : ℂ)) *
        Complex.doubleGammaShiftFactor β⁻¹ (2 * (β : ℂ) - ((β⁻¹ : ℝ) : ℂ)) := by
  have h := Complex.doubleGamma_eq_mul_shift_inv hβ (2 * (β : ℂ) - ((β⁻¹ : ℝ) : ℂ))
  rwa [sub_add_cancel] at h

/-- Barnes shift relation shifting $\Gamma_\beta(2\beta^{-1} - \beta)$ by $+\beta$ to
$\Gamma_\beta(2\beta^{-1})$. -/
theorem doubleGamma_two_inv_sub_eq {β : ℝ} (hβ : 0 < β) :
    Complex.doubleGamma β (2 * ((β⁻¹ : ℝ) : ℂ) - (β : ℂ)) =
      Complex.doubleGamma β (2 * ((β⁻¹ : ℝ) : ℂ)) *
        Complex.doubleGammaShiftFactor β (2 * ((β⁻¹ : ℝ) : ℂ) - (β : ℂ)) := by
  have h := Complex.doubleGamma_eq_mul_shift hβ (2 * ((β⁻¹ : ℝ) : ℂ) - (β : ℂ))
  rwa [sub_add_cancel] at h

/-- Explicit evaluation of the shift factor $S_{\beta^{-1}}(2\beta - \beta^{-1})$. -/
theorem doubleGammaShiftFactor_two_sub_inv {β : ℝ} (hβ : 0 < β) :
    Complex.doubleGammaShiftFactor β⁻¹ (2 * (β : ℂ) - ((β⁻¹ : ℝ) : ℂ)) =
      (2 * Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) *
        Complex.Gamma (2 - ((β⁻¹ : ℝ) : ℂ) ^ 2) *
        ((β⁻¹ : ℝ) : ℂ) ^ (((β⁻¹ : ℝ) : ℂ) ^ 2 - 3 / 2) := by
  have hbC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have hbinv : (β : ℂ)⁻¹ * (β : ℂ) = 1 := inv_mul_cancel₀ hbC
  simp only [Complex.doubleGammaShiftFactor_def, Complex.ofReal_inv]
  have harg : (β : ℂ)⁻¹ * (2 * (β : ℂ) - (β : ℂ)⁻¹) = 2 - (β : ℂ)⁻¹ ^ 2 := by
    calc (β : ℂ)⁻¹ * (2 * (β : ℂ) - (β : ℂ)⁻¹)
        = 2 * ((β : ℂ)⁻¹ * (β : ℂ)) - (β : ℂ)⁻¹ ^ 2 := by ring
      _ = 2 - (β : ℂ)⁻¹ ^ 2 := by rw [hbinv, mul_one]
  have hexp : -(β : ℂ)⁻¹ * (2 * (β : ℂ) - (β : ℂ)⁻¹) + 1 / 2 = (β : ℂ)⁻¹ ^ 2 - 3 / 2 := by
    linear_combination -2 * hbinv
  rw [harg, hexp]

/-- Explicit evaluation of the shift factor $S_\beta(2\beta^{-1} - \beta)$. -/
theorem doubleGammaShiftFactor_two_inv_sub {β : ℝ} (hβ : 0 < β) :
    Complex.doubleGammaShiftFactor β (2 * ((β⁻¹ : ℝ) : ℂ) - (β : ℂ)) =
      (2 * Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) *
        Complex.Gamma (2 - (β : ℂ) ^ 2) *
        (β : ℂ) ^ ((β : ℂ) ^ 2 - 3 / 2) := by
  have hbC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have hbinv : (β : ℂ) * (β : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hbC
  simp only [Complex.doubleGammaShiftFactor_def, Complex.ofReal_inv]
  have harg : (β : ℂ) * (2 * (β : ℂ)⁻¹ - (β : ℂ)) = 2 - (β : ℂ) ^ 2 := by
    calc (β : ℂ) * (2 * (β : ℂ)⁻¹ - (β : ℂ))
        = 2 * ((β : ℂ) * (β : ℂ)⁻¹) - (β : ℂ) ^ 2 := by ring
      _ = 2 - (β : ℂ) ^ 2 := by rw [hbinv, mul_one]
  have hexp : -(β : ℂ) * (2 * (β : ℂ)⁻¹ - (β : ℂ)) + 1 / 2 = (β : ℂ) ^ 2 - 3 / 2 := by
    linear_combination -2 * hbinv
  rw [harg, hexp]

/-- Barnes shift relation $\Gamma_\beta(\beta) = \Gamma_\beta(\beta + \beta^{-1})
(2\pi)^{-1/2} \beta^{1/2}$ shifting $\Gamma_\beta(\beta)$ by $+\beta^{-1}$. -/
theorem doubleGamma_self_eq_mul_add_inv {β : ℝ} (hβ : 0 < β) :
    Complex.doubleGamma β (β : ℂ) =
      Complex.doubleGamma β ((β : ℂ) + ((β⁻¹ : ℝ) : ℂ)) *
        ((2 * Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) * (β : ℂ) ^ (1 / 2 : ℂ)) := by
  have hbC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have hbiC : ((β⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_pos.mpr hβ).ne'
  have harg : (β : ℂ)⁻¹ * (β : ℂ) = 1 := inv_mul_cancel₀ hbC
  have hpow : (β : ℂ)⁻¹ ^ (-(1 / 2 : ℂ)) = (β : ℂ) ^ (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_inv, Complex.cpow_def_of_ne_zero hbiC, Complex.cpow_def_of_ne_zero hbC,
      ← Complex.ofReal_log (inv_pos.mpr hβ).le, ← Complex.ofReal_log hβ.le, Real.log_inv]
    congr 1
    push_cast
    ring
  rw [Complex.doubleGamma_eq_mul_shift_inv hβ (β : ℂ), Complex.doubleGammaShiftFactor_def,
    Complex.ofReal_inv, harg, Complex.Gamma_one, mul_one,
    show -(β : ℂ)⁻¹ * (β : ℂ) + 1 / 2 = -(1 / 2 : ℂ) by rw [neg_mul, harg]; ring, hpow]

/-- Barnes shift relation $\Gamma_\beta(\beta^{-1}) = \Gamma_\beta(\beta + \beta^{-1})
(2\pi)^{-1/2} \beta^{-1/2}$ shifting $\Gamma_\beta(\beta^{-1})$ by $+\beta$. -/
theorem doubleGamma_inv_eq_mul_add {β : ℝ} (hβ : 0 < β) :
    Complex.doubleGamma β ((β⁻¹ : ℝ) : ℂ) =
      Complex.doubleGamma β ((β : ℂ) + ((β⁻¹ : ℝ) : ℂ)) *
        ((2 * Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) * (β : ℂ) ^ (-(1 / 2 : ℂ))) := by
  have hbC : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ.ne'
  have harg : (β : ℂ) * (β : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hbC
  rw [Complex.doubleGamma_eq_mul_shift hβ ((β⁻¹ : ℝ) : ℂ), add_comm ((β⁻¹ : ℝ) : ℂ) (β : ℂ),
    Complex.doubleGammaShiftFactor_def, Complex.ofReal_inv, harg, Complex.Gamma_one, mul_one,
    show -(β : ℂ) * (β : ℂ)⁻¹ + 1 / 2 = -(1 / 2 : ℂ) by rw [neg_mul, harg]; ring]

/-- Shifted representation of $C_{000}$ expressing $\Gamma_\beta(2\beta - \beta^{-1})$,
$\Gamma_\beta(2\beta^{-1} - \beta)$, $\Gamma_\beta(\beta)$, and $\Gamma_\beta(\beta^{-1})$
in terms of $\Gamma_\beta(2\beta)$, $\Gamma_\beta(2\beta^{-1})$, and
$\Gamma_\beta(\beta + \beta^{-1})$. -/
theorem structureConstant_identity_self_shifted {β : ℝ} (hβ : 0 < β) :
    structureConstant β (identityLabel (β : ℂ)) (identityLabel (β : ℂ))
      (identityLabel (β : ℂ)) =
      (Complex.doubleGamma β (2 * ((β⁻¹ : ℝ) : ℂ)) *
          Complex.doubleGammaShiftFactor β (2 * ((β⁻¹ : ℝ) : ℂ) - (β : ℂ)))⁻¹ *
        (Complex.doubleGamma β ((β : ℂ) + ((β⁻¹ : ℝ) : ℂ)) *
          ((2 * Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) * (β : ℂ) ^ (-(1 / 2 : ℂ))))⁻¹ ^ 3 *
        (Complex.doubleGamma β ((β : ℂ) + ((β⁻¹ : ℝ) : ℂ)) *
          ((2 * Real.pi : ℂ) ^ (-(1 / 2 : ℂ)) * (β : ℂ) ^ (1 / 2 : ℂ)))⁻¹ ^ 3 *
        (Complex.doubleGamma β (2 * (β : ℂ)) *
          Complex.doubleGammaShiftFactor β⁻¹ (2 * (β : ℂ) - ((β⁻¹ : ℝ) : ℂ)))⁻¹ := by
  rw [structureConstant_identity_self_eq hβ, doubleGamma_two_inv_sub_eq hβ,
    doubleGamma_inv_eq_mul_add hβ, doubleGamma_self_eq_mul_add_inv hβ,
    doubleGamma_two_sub_inv_eq hβ]

/-- Exact evaluation $C_{000} = 1$ at $\beta = 1$ ($c = 1$, $n = 2$), using $\Gamma_1(1) = 1$. -/
theorem structureConstant_identity_self_one :
    structureConstant 1 (identityLabel (1 : ℂ)) (identityLabel (1 : ℂ))
      (identityLabel (1 : ℂ)) = 1 := by
  have h := structureConstant_identity_self_eq (β := 1) one_pos
  simp only [Complex.ofReal_one] at h
  rw [h]
  norm_num [Complex.doubleGamma_one_one]

/-- Exact evaluation $C_{0,(1,0),(1,0)} = (2\pi)^{-2}$ at $\beta = 1$ ($c = 1$, $n = 2$),
using $\Gamma_1(1) = 1$ and $\Gamma_1(2) = \sqrt{2\pi}$. -/
theorem structureConstant_identity_twoLeg_one :
    structureConstant 1 (identityLabel (1 : ℂ)) twoLegWatermelon twoLegWatermelon =
      ((2 * Real.pi : ℂ)⁻¹) ^ 2 := by
  have h := structureConstant_identity_twoLeg_eq (β := 1) one_pos
  simp only [Complex.ofReal_one, mul_one, inv_one] at h
  rw [h, show (1 : ℂ) + 1 = 2 by norm_num,
    Complex.doubleGamma_one_one, Complex.doubleGamma_one_two]
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hsq : (Real.sqrt (2 * Real.pi) : ℂ) ^ 2 = (2 * Real.pi : ℂ) := by
    exact_mod_cast Real.sq_sqrt hpi
  calc
    (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ ^ 2 * (Real.sqrt (2 * Real.pi) : ℂ)⁻¹ ^ 2 *
        (1 : ℂ)⁻¹ ^ 2 * (1 : ℂ)⁻¹ ^ 2
        = (((Real.sqrt (2 * Real.pi) : ℂ) ^ 2)⁻¹) ^ 2 := by
          rw [inv_pow, inv_one, one_pow]; ring
    _ = ((2 * Real.pi : ℂ)⁻¹) ^ 2 := by rw [hsq]

/-- Nonvanishing of $C_{(1,0)(1,0)(1,0)}$ for every $\beta > 0$, via
`Complex.doubleGamma_ne_zero`. -/
theorem structureConstant_twoLegWatermelon_ne_zero {β : ℝ} (hβ : 0 < β) :
    structureConstant β twoLegWatermelon twoLegWatermelon twoLegWatermelon ≠ 0 := by
  rw [structureConstant_twoLegWatermelon_eq]
  have hne : ∀ {x : ℝ}, 0 < x → Complex.doubleGamma β (x : ℂ) ≠ 0 := by
    intro x hx
    apply Complex.doubleGamma_ne_zero hβ
    intro m n heq
    have hre := congrArg Complex.re heq
    simp only [Complex.ofReal_re, Complex.sub_re, Complex.neg_re, Complex.mul_re,
      Complex.natCast_re, Complex.natCast_im, Complex.ofReal_im, mul_zero, sub_zero] at hre
    have hnonneg : 0 ≤ (m : ℝ) * β + (n : ℝ) * β⁻¹ := by positivity
    linarith
  have hx1 : (0 : ℝ) < (β + β⁻¹) / 2 + 3 * β / 2 := by positivity
  have hx2 : (0 : ℝ) < (β + β⁻¹) / 2 + β / 2 := by positivity
  have h1 : Complex.doubleGamma β (Complex.doubleGammaQ β / 2 + 3 * (β : ℂ) / 2) ≠ 0 := by
    have heq : Complex.doubleGammaQ β / 2 + 3 * (β : ℂ) / 2 =
        (((β + β⁻¹) / 2 + 3 * β / 2 : ℝ) : ℂ) := by
      rw [Complex.doubleGammaQ_def]; push_cast; ring
    rw [heq]; exact hne hx1
  have h2 : Complex.doubleGamma β (Complex.doubleGammaQ β / 2 + (β : ℂ) / 2) ≠ 0 := by
    have heq : Complex.doubleGammaQ β / 2 + (β : ℂ) / 2 =
        (((β + β⁻¹) / 2 + β / 2 : ℝ) : ℂ) := by
      rw [Complex.doubleGammaQ_def]; push_cast; ring
    rw [heq]; exact hne hx2
  exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero h1)) (pow_ne_zero 6 (inv_ne_zero h2))

/-- Joint non-vacuity check at $\beta = 1$: $C_{000} \neq 0$, $C_{0,(1,0),(1,0)} \neq 0$,
$C_{(1,0)(1,0)(1,0)} \neq 0$, $\omega_{000}^2 = 1$, and $\omega_{0,(1,0),(1,0)}^2 = 1$. -/
theorem normalizedThreePointRatioSq_nonvacuous_one :
    structureConstant 1 (identityLabel (1 : ℂ)) (identityLabel (1 : ℂ))
        (identityLabel (1 : ℂ)) ≠ 0 ∧
      structureConstant 1 (identityLabel (1 : ℂ)) twoLegWatermelon twoLegWatermelon ≠ 0 ∧
      structureConstant 1 twoLegWatermelon twoLegWatermelon twoLegWatermelon ≠ 0 ∧
      normalizedThreePointRatioSq 1 (identityLabel (1 : ℂ)) (identityLabel (1 : ℂ))
        (identityLabel (1 : ℂ)) = 1 ∧
      normalizedThreePointRatioSq 1 (identityLabel (1 : ℂ)) twoLegWatermelon
        twoLegWatermelon = 1 := by
  have h0 : structureConstant 1 (identityLabel (1 : ℂ)) (identityLabel (1 : ℂ))
      (identityLabel (1 : ℂ)) ≠ 0 := by
    rw [structureConstant_identity_self_one]; exact one_ne_zero
  have h2 : structureConstant 1 (identityLabel (1 : ℂ)) twoLegWatermelon
      twoLegWatermelon ≠ 0 := by
    rw [structureConstant_identity_twoLeg_one]
    exact pow_ne_zero 2 (inv_ne_zero (by norm_num [Real.pi_ne_zero]))
  exact ⟨h0, h2, structureConstant_twoLegWatermelon_ne_zero one_pos,
    normalizedThreePointRatioSq_identity_self h0,
    normalizedThreePointRatioSq_twoPoint h0 h2⟩

/-- Translation invariance of the sphere three-point correlator
$\langle V_1(z_1 + w) V_2(z_2 + w) V_3(z_3 + w) \rangle =
\langle V_1(z_1) V_2(z_2) V_3(z_3) \rangle$. -/
theorem threePointCorrelator_translate (β : ℝ) (V₁ V₂ V₃ : PrimaryLabel)
    (z₁ z₂ z₃ w : ℂ) :
    threePointCorrelator β V₁ V₂ V₃ (z₁ + w) (z₂ + w) (z₃ + w) =
      threePointCorrelator β V₁ V₂ V₃ z₁ z₂ z₃ := by
  simp only [threePointCorrelator_def, add_sub_add_right_eq_sub]

/-- Global rotation invariance of the sphere three-point correlator under $z_i \mapsto u z_i$ for
unit complex phase $u$ with $\|u\| = 1$. -/
theorem threePointCorrelator_rotate (β : ℝ) (V₁ V₂ V₃ : PrimaryLabel)
    (z₁ z₂ z₃ u : ℂ) (hu : ‖u‖ = 1) :
    threePointCorrelator β V₁ V₂ V₃ (u * z₁) (u * z₂) (u * z₃) =
      threePointCorrelator β V₁ V₂ V₃ z₁ z₂ z₃ := by
  simp only [threePointCorrelator_def, ← mul_sub, norm_mul, hu, one_mul]

/-- Conformal scaling covariance of the sphere three-point correlator at real positive scale
$a > 0$: rescaling $z_i \mapsto a z_i$ multiplies the correlator by
$a^{-2(\Delta_1 + \Delta_2 + \Delta_3)}$. -/
theorem threePointCorrelator_scale (β : ℝ) (V₁ V₂ V₃ : PrimaryLabel)
    (z₁ z₂ z₃ : ℂ) {a : ℝ} (ha : 0 < a) (h12 : z₁ ≠ z₂) (h13 : z₁ ≠ z₃) (h23 : z₂ ≠ z₃) :
    threePointCorrelator β V₁ V₂ V₃ ((a : ℂ) * z₁) ((a : ℂ) * z₂) ((a : ℂ) * z₃) =
      (a : ℂ) ^ (-2 * (conformalDim (β : ℂ) V₁ + conformalDim (β : ℂ) V₂ +
        conformalDim (β : ℂ) V₃)) *
        threePointCorrelator β V₁ V₂ V₃ z₁ z₂ z₃ := by
  simp only [threePointCorrelator_def, ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg ha.le]
  have n12 : 0 < ‖z₁ - z₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h12)
  have n13 : 0 < ‖z₁ - z₃‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h13)
  have n23 : 0 < ‖z₂ - z₃‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h23)
  push_cast
  rw [Complex.mul_cpow_ofReal_nonneg ha.le n12.le,
    Complex.mul_cpow_ofReal_nonneg ha.le n13.le,
    Complex.mul_cpow_ofReal_nonneg ha.le n23.le]
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  set d₁ := conformalDim (β : ℂ) V₁
  set d₂ := conformalDim (β : ℂ) V₂
  set d₃ := conformalDim (β : ℂ) V₃
  have hsum :
      ((a : ℂ) ^ (-2 * (d₁ + d₂ - d₃)) * (a : ℂ) ^ (-2 * (d₁ + d₃ - d₂))) *
          (a : ℂ) ^ (-2 * (d₂ + d₃ - d₁)) =
        (a : ℂ) ^ (-2 * (d₁ + d₂ + d₃)) := by
    rw [← Complex.cpow_add _ _ haC, ← Complex.cpow_add _ _ haC]
    congr 1
    ring
  calc
    structureConstant β V₁ V₂ V₃ *
        (((a : ℂ) ^ (-2 * (d₁ + d₂ - d₃)) * (‖z₁ - z₂‖ : ℂ) ^ (-2 * (d₁ + d₂ - d₃))) *
          ((a : ℂ) ^ (-2 * (d₁ + d₃ - d₂)) * (‖z₁ - z₃‖ : ℂ) ^ (-2 * (d₁ + d₃ - d₂))) *
          ((a : ℂ) ^ (-2 * (d₂ + d₃ - d₁)) * (‖z₂ - z₃‖ : ℂ) ^ (-2 * (d₂ + d₃ - d₁))))
        = (((a : ℂ) ^ (-2 * (d₁ + d₂ - d₃)) * (a : ℂ) ^ (-2 * (d₁ + d₃ - d₂))) *
            (a : ℂ) ^ (-2 * (d₂ + d₃ - d₁))) *
            (structureConstant β V₁ V₂ V₃ *
              ((‖z₁ - z₂‖ : ℂ) ^ (-2 * (d₁ + d₂ - d₃)) *
                (‖z₁ - z₃‖ : ℂ) ^ (-2 * (d₁ + d₃ - d₂)) *
                (‖z₂ - z₃‖ : ℂ) ^ (-2 * (d₂ + d₃ - d₁)))) := by ring
    _ = (a : ℂ) ^ (-2 * (d₁ + d₂ + d₃)) *
          (structureConstant β V₁ V₂ V₃ *
            ((‖z₁ - z₂‖ : ℂ) ^ (-2 * (d₁ + d₂ - d₃)) *
              (‖z₁ - z₃‖ : ℂ) ^ (-2 * (d₁ + d₃ - d₂)) *
              (‖z₂ - z₃‖ : ℂ) ^ (-2 * (d₂ + d₃ - d₁)))) := by rw [hsum]

end SpecialCases

end Papers.arxiv_2604_05503
