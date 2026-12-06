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

public import Papers.arxiv_2609_06965.YeeReconstruction

/-! # Local Weighted Rayleigh Quotients and Physical-Space Consistency

This module formalizes Subsection 5.3 of Sun, Li, Lin, and Lyu (`arXiv:2609.06965`):
- the cropped global Rayleigh quotient `R_{Ω_n}(û) = Re(û_o^* Â û) / (û_o^* B̂ û_o)` on the
  interior box `Ω_n`;
- neighborhood-supported Gaussian weights `w̃_{ζ η}` and normalized partition-of-unity weights
  `w_{ζ η}` summing to `1` over `ζ ∈ Ω_n`, weighted local energy `E_ζ`, weighted local mass `M_ζ`,
  local weighted Rayleigh quotient `ρ_ζ = E_ζ / M_ζ`, mass-weighted probability `p_ζ`, and
  LWRQ expectation `λ̂_{LWRQ} = ∑_ζ p_ζ ρ_ζ`;
- Theorem 5.1 (`thm_weighted_local_RQ_to_global_RQ`): exact equivalence `λ̂_{LWRQ} = R_{Ω_n}(û)`;
- Theorem 5.2 (`thm_weighted_local_RQ_smoothness`): spatial Lipschitz stability of `ρ_ζ` in
  weight total variation `ω_w(ζ, ζ')`;
- Theorem 5.3 (`thm_error_bound_weighted_LRQ`): residual-based eigenvalue consistency bound
  `|λ̂_{LWRQ} - ϑ| ≤ (C_u / c_B) e_max`;
- Remark 5.4 (`remark_Taylor_error_in_residual`): splitting `e = e_disc + e_rec` separating
  discretization residual from Taylor reconstruction error;
- Algorithm 2 (`alg_physical_reconstruction_LWRQ`): end-to-end physical-space reconstruction and
  LWRQ spectral recovery bound.

## Main declarations

- `Papers.arxiv_2609_06965.croppedGlobalRQ`, `unnormGaussianWeight`,
  `normalizedGaussianWeight`, `normalizedGaussianWeight_sum_eq_one`
- `Papers.arxiv_2609_06965.weightedLocalEnergy`, `weightedLocalMass`, `localWeightedRQ`,
  `massWeightProb`, `lwrqExpectation`
- `Papers.arxiv_2609_06965.thm_weighted_local_RQ_to_global_RQ`,
  `weightVariation`, `thm_weighted_local_RQ_smoothness`,
  `thm_error_bound_weighted_LRQ`, `remark_Taylor_error_in_residual`,
  `alg_physical_reconstruction_LWRQ`

## Source correspondence

- `main_arxiv.tex` (Section 5, Eq. (5.10)–Algorithm 2).

## Formalization Notes

None.
-/

public section

open Matrix Finset BigOperators

namespace Papers.arxiv_2609_06965

open scoped Papers.arxiv_2609_06965

/-! ### Cropped Global Rayleigh Quotient and Partition-of-Unity Gaussian Weights -/

/-- Interior Hermitian inner product `∑_{η ∈ Ω_n} u_η^* v_η` on 3-component fields over `Ω_n`. -/
@[nolint defsWithUnderscore]
noncomputable def interiorInner {n : ℕ} (u v : InteriorBox n → Fin 3 → ℂ) : ℂ :=
  ∑ η : InteriorBox n, ∑ c : Fin 3, star (u η c) * v η c

/-- Definitional expansion of `interiorInner`. -/
theorem interiorInner_def {n : ℕ} (u v : InteriorBox n → Fin 3 → ℂ) :
    interiorInner u v = ∑ η : InteriorBox n, ∑ c : Fin 3, star (u η c) * v η c := by
  simp [interiorInner]

/-- Pointwise inner-product density `Re(u_η^* v_η)` at interior cell `η ∈ Ω_n`. -/
@[nolint defsWithUnderscore]
noncomputable def cellEnergyDensity {n : ℕ}
    (Ahat : (EnlargedBox n → Fin 3 → ℂ) → InteriorBox n → Fin 3 → ℂ)
    (u : EnlargedBox n → Fin 3 → ℂ) (η : InteriorBox n) : ℝ :=
  (∑ c : Fin 3, star (restrictToInterior u η c) * Ahat u η c).re

/-- Definitional expansion of `cellEnergyDensity`. -/
theorem cellEnergyDensity_def {n : ℕ}
    (Ahat : (EnlargedBox n → Fin 3 → ℂ) → InteriorBox n → Fin 3 → ℂ)
    (u : EnlargedBox n → Fin 3 → ℂ) (η : InteriorBox n) :
    cellEnergyDensity Ahat u η =
      (∑ c : Fin 3, star (restrictToInterior u η c) * Ahat u η c).re := by
  simp [cellEnergyDensity]

/-- Pointwise mass density `Re(û_η^* (B̂ û_o)_η)` at interior cell `η ∈ Ω_n`. -/
@[nolint defsWithUnderscore]
noncomputable def cellMassDensity {n : ℕ}
    (Bhat : (InteriorBox n → Fin 3 → ℂ) → InteriorBox n → Fin 3 → ℂ)
    (u : EnlargedBox n → Fin 3 → ℂ) (η : InteriorBox n) : ℝ :=
  (∑ c : Fin 3, star (restrictToInterior u η c) * Bhat (restrictToInterior u) η c).re

/-- Definitional expansion of `cellMassDensity`. -/
theorem cellMassDensity_def {n : ℕ}
    (Bhat : (InteriorBox n → Fin 3 → ℂ) → InteriorBox n → Fin 3 → ℂ)
    (u : EnlargedBox n → Fin 3 → ℂ) (η : InteriorBox n) :
    cellMassDensity Bhat u η =
      (∑ c : Fin 3, star (restrictToInterior u η c) * Bhat (restrictToInterior u) η c).re := by
  simp [cellMassDensity]

/-- Cropped global Rayleigh quotient
`R_{Ω_n}(û) = Re(û_o^* Â û) / Re(û_o^* B̂ û_o)` (Eq. (5.10)). -/
@[nolint defsWithUnderscore]
noncomputable def croppedGlobalRQ {n : ℕ}
    (Ahat : (EnlargedBox n → Fin 3 → ℂ) → InteriorBox n → Fin 3 → ℂ)
    (Bhat : (InteriorBox n → Fin 3 → ℂ) → InteriorBox n → Fin 3 → ℂ)
    (u : EnlargedBox n → Fin 3 → ℂ) : ℝ :=
  (interiorInner (restrictToInterior u) (Ahat u)).re /
    (interiorInner (restrictToInterior u) (Bhat (restrictToInterior u))).re

/-- Definitional expansion of `croppedGlobalRQ`. -/
theorem croppedGlobalRQ_def {n : ℕ}
    (Ahat : (EnlargedBox n → Fin 3 → ℂ) → InteriorBox n → Fin 3 → ℂ)
    (Bhat : (InteriorBox n → Fin 3 → ℂ) → InteriorBox n → Fin 3 → ℂ)
    (u : EnlargedBox n → Fin 3 → ℂ) :
    croppedGlobalRQ Ahat Bhat u =
      (interiorInner (restrictToInterior u) (Ahat u)).re /
        (interiorInner (restrictToInterior u) (Bhat (restrictToInterior u))).re := by
  simp [croppedGlobalRQ]

theorem croppedGlobalRQ_eq_sum_densities {n : ℕ}
    (Ahat : (EnlargedBox n → Fin 3 → ℂ) → InteriorBox n → Fin 3 → ℂ)
    (Bhat : (InteriorBox n → Fin 3 → ℂ) → InteriorBox n → Fin 3 → ℂ)
    (u : EnlargedBox n → Fin 3 → ℂ) :
    croppedGlobalRQ Ahat Bhat u =
      (∑ η : InteriorBox n, cellEnergyDensity Ahat u η) /
        (∑ η : InteriorBox n, cellMassDensity Bhat u η) := by
  simp [croppedGlobalRQ, interiorInner, cellEnergyDensity, cellMassDensity, Complex.re_sum]

/-- Squared Euclidean norm `‖r_ζ - r_η‖_2^2` between representative cell coordinates in `ℝ^3`. -/
@[nolint defsWithUnderscore]
noncomputable def distSq3 (r₁ r₂ : Fin 3 → ℝ) : ℝ :=
  ∑ d : Fin 3, (r₁ d - r₂ d) ^ 2

/-- Unnormalized neighborhood-supported Gaussian weight `w̃_{ζ η}`
(Eq. (5.13)). -/
@[nolint defsWithUnderscore]
noncomputable def unnormGaussianWeight {n : ℕ}
    (r : InteriorBox n → Fin 3 → ℝ) (σ : ℝ)
    (N : InteriorBox n → Finset (InteriorBox n))
    (ζ η : InteriorBox n) : ℝ :=
  if η ∈ N ζ then Real.exp (-distSq3 (r ζ) (r η) / σ ^ 2) else 0

/-- Definitional expansion of `unnormGaussianWeight`. -/
theorem unnormGaussianWeight_def {n : ℕ}
    (r : InteriorBox n → Fin 3 → ℝ) (σ : ℝ)
    (N : InteriorBox n → Finset (InteriorBox n))
    (ζ η : InteriorBox n) :
    unnormGaussianWeight r σ N ζ η =
      if η ∈ N ζ then Real.exp (-distSq3 (r ζ) (r η) / σ ^ 2) else 0 := by
  simp [unnormGaussianWeight]

/-- Nonnegativity of `unnormGaussianWeight`. -/
theorem unnormGaussianWeight_nonneg {n : ℕ}
    (r : InteriorBox n → Fin 3 → ℝ) (σ : ℝ)
    (N : InteriorBox n → Finset (InteriorBox n))
    (ζ η : InteriorBox n) :
    0 ≤ unnormGaussianWeight r σ N ζ η := by
  unfold unnormGaussianWeight
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

/-- Strict positivity of `unnormGaussianWeight r σ N η η` whenever `η ∈ N η`. -/
theorem unnormGaussianWeight_self_pos {n : ℕ}
    (r : InteriorBox n → Fin 3 → ℝ) (σ : ℝ)
    (N : InteriorBox n → Finset (InteriorBox n))
    {η : InteriorBox n} (hη : η ∈ N η) :
    0 < unnormGaussianWeight r σ N η η := by
  unfold unnormGaussianWeight
  rw [ite_eq_left_iff.mpr (fun hnot ↦ (hnot hη).elim)]
  exact Real.exp_pos _

/-- Normalized partition-of-unity Gaussian weight `w_{ζ η}`
(Eq. (5.13)). -/
@[nolint defsWithUnderscore]
noncomputable def normalizedGaussianWeight {n : ℕ}
    (r : InteriorBox n → Fin 3 → ℝ) (σ : ℝ)
    (N : InteriorBox n → Finset (InteriorBox n))
    (ζ η : InteriorBox n) : ℝ :=
  unnormGaussianWeight r σ N ζ η /
    ∑ ζ' : InteriorBox n, unnormGaussianWeight r σ N ζ' η

/-- Definitional expansion of `normalizedGaussianWeight`. -/
theorem normalizedGaussianWeight_def {n : ℕ}
    (r : InteriorBox n → Fin 3 → ℝ) (σ : ℝ)
    (N : InteriorBox n → Finset (InteriorBox n))
    (ζ η : InteriorBox n) :
    normalizedGaussianWeight r σ N ζ η =
      unnormGaussianWeight r σ N ζ η /
        ∑ ζ' : InteriorBox n, unnormGaussianWeight r σ N ζ' η := by
  simp [normalizedGaussianWeight]

/-- Nonnegativity of `normalizedGaussianWeight`. -/
theorem normalizedGaussianWeight_nonneg {n : ℕ}
    (r : InteriorBox n → Fin 3 → ℝ) (σ : ℝ)
    (N : InteriorBox n → Finset (InteriorBox n))
    (ζ η : InteriorBox n) :
    0 ≤ normalizedGaussianWeight r σ N ζ η := by
  unfold normalizedGaussianWeight
  exact div_nonneg (unnormGaussianWeight_nonneg r σ N ζ η)
    (Finset.sum_nonneg fun ζ' _ ↦ unnormGaussianWeight_nonneg r σ N ζ' η)

/-- Zero vanishing of `normalizedGaussianWeight` outside `N ζ`. -/
theorem normalizedGaussianWeight_eq_zero_of_not_mem {n : ℕ}
    (r : InteriorBox n → Fin 3 → ℝ) (σ : ℝ)
    (N : InteriorBox n → Finset (InteriorBox n))
    {ζ η : InteriorBox n} (hη : η ∉ N ζ) :
    normalizedGaussianWeight r σ N ζ η = 0 := by
  simp [normalizedGaussianWeight, unnormGaussianWeight, hη]

/-- Partition-of-unity property: `∑_{ζ ∈ Ω_n} w_{ζ η} = 1` whenever `η ∈ N η`
(Eq. (5.13)). -/
theorem normalizedGaussianWeight_sum_eq_one {n : ℕ}
    (r : InteriorBox n → Fin 3 → ℝ) (σ : ℝ)
    (N : InteriorBox n → Finset (InteriorBox n))
    {η : InteriorBox n} (hη : η ∈ N η) :
    ∑ ζ : InteriorBox n, normalizedGaussianWeight r σ N ζ η = 1 := by
  have hden_pos : 0 < ∑ ζ' : InteriorBox n, unnormGaussianWeight r σ N ζ' η :=
    Finset.sum_pos' (fun ζ' _ ↦ unnormGaussianWeight_nonneg r σ N ζ' η)
      ⟨η, Finset.mem_univ η, unnormGaussianWeight_self_pos r σ N hη⟩
  simp only [normalizedGaussianWeight]
  rw [← Finset.sum_div]
  exact div_self hden_pos.ne'

/-! ### Weighted Local Energies, Masses, LWRQs, and Theorems 5.1–5.3, Remark 5.4, Algorithm 2 -/

/-- Weighted local energy `E_ζ = ∑_{η ∈ Ω_n} w_{ζ η} Re(û_η^* (Â û)_η)`
(Eq. (5.11)). -/
@[nolint defsWithUnderscore]
noncomputable def weightedLocalEnergy {n : ℕ}
    (Ahat : (EnlargedBox n → Fin 3 → ℂ) → InteriorBox n → Fin 3 → ℂ)
    (u : EnlargedBox n → Fin 3 → ℂ)
    (w : InteriorBox n → InteriorBox n → ℝ)
    (ζ : InteriorBox n) : ℝ :=
  ∑ η : InteriorBox n, w ζ η * cellEnergyDensity Ahat u η

/-- Definitional expansion of `weightedLocalEnergy`. -/
theorem weightedLocalEnergy_def {n : ℕ}
    (Ahat : (EnlargedBox n → Fin 3 → ℂ) → InteriorBox n → Fin 3 → ℂ)
    (u : EnlargedBox n → Fin 3 → ℂ)
    (w : InteriorBox n → InteriorBox n → ℝ)
    (ζ : InteriorBox n) :
    weightedLocalEnergy Ahat u w ζ =
      ∑ η : InteriorBox n, w ζ η * cellEnergyDensity Ahat u η := by
  simp [weightedLocalEnergy]

/-- Weighted local mass `M_ζ = ∑_{η ∈ Ω_n} w_{ζ η} Re(û_η^* (B̂ û_o)_η)`
(Eq. (5.11)). -/
@[nolint defsWithUnderscore]
noncomputable def weightedLocalMass {n : ℕ}
    (Bhat : (InteriorBox n → Fin 3 → ℂ) → InteriorBox n → Fin 3 → ℂ)
    (u : EnlargedBox n → Fin 3 → ℂ)
    (w : InteriorBox n → InteriorBox n → ℝ)
    (ζ : InteriorBox n) : ℝ :=
  ∑ η : InteriorBox n, w ζ η * cellMassDensity Bhat u η

/-- Definitional expansion of `weightedLocalMass`. -/
theorem weightedLocalMass_def {n : ℕ}
    (Bhat : (InteriorBox n → Fin 3 → ℂ) → InteriorBox n → Fin 3 → ℂ)
    (u : EnlargedBox n → Fin 3 → ℂ)
    (w : InteriorBox n → InteriorBox n → ℝ)
    (ζ : InteriorBox n) :
    weightedLocalMass Bhat u w ζ =
      ∑ η : InteriorBox n, w ζ η * cellMassDensity Bhat u η := by
  simp [weightedLocalMass]

/-- Local weighted Rayleigh quotient `ρ_ζ = E_ζ / M_ζ` (Eq. (5.12)). -/
@[nolint defsWithUnderscore]
noncomputable def localWeightedRQ {n : ℕ}
    (Ahat : (EnlargedBox n → Fin 3 → ℂ) → InteriorBox n → Fin 3 → ℂ)
    (Bhat : (InteriorBox n → Fin 3 → ℂ) → InteriorBox n → Fin 3 → ℂ)
    (u : EnlargedBox n → Fin 3 → ℂ)
    (w : InteriorBox n → InteriorBox n → ℝ)
    (ζ : InteriorBox n) : ℝ :=
  weightedLocalEnergy Ahat u w ζ / weightedLocalMass Bhat u w ζ

/-- Definitional expansion of `localWeightedRQ`. -/
theorem localWeightedRQ_def {n : ℕ}
    (Ahat : (EnlargedBox n → Fin 3 → ℂ) → InteriorBox n → Fin 3 → ℂ)
    (Bhat : (InteriorBox n → Fin 3 → ℂ) → InteriorBox n → Fin 3 → ℂ)
    (u : EnlargedBox n → Fin 3 → ℂ)
    (w : InteriorBox n → InteriorBox n → ℝ)
    (ζ : InteriorBox n) :
    localWeightedRQ Ahat Bhat u w ζ =
      weightedLocalEnergy Ahat u w ζ / weightedLocalMass Bhat u w ζ := by
  simp [localWeightedRQ]

/-- Mass-weighted probability `p_ζ = M_ζ / ∑_{η ∈ Ω_n} M_η`
(Eq. (5.14)). -/
@[nolint defsWithUnderscore]
noncomputable def massWeightProb {n : ℕ}
    (Bhat : (InteriorBox n → Fin 3 → ℂ) → InteriorBox n → Fin 3 → ℂ)
    (u : EnlargedBox n → Fin 3 → ℂ)
    (w : InteriorBox n → InteriorBox n → ℝ)
    (ζ : InteriorBox n) : ℝ :=
  weightedLocalMass Bhat u w ζ /
    ∑ η : InteriorBox n, weightedLocalMass Bhat u w η

/-- Definitional expansion of `massWeightProb`. -/
theorem massWeightProb_def {n : ℕ}
    (Bhat : (InteriorBox n → Fin 3 → ℂ) → InteriorBox n → Fin 3 → ℂ)
    (u : EnlargedBox n → Fin 3 → ℂ)
    (w : InteriorBox n → InteriorBox n → ℝ)
    (ζ : InteriorBox n) :
    massWeightProb Bhat u w ζ =
      weightedLocalMass Bhat u w ζ /
        ∑ η : InteriorBox n, weightedLocalMass Bhat u w η := by
  simp [massWeightProb]

/-- Mass-weighted LWRQ expectation `λ̂_{LWRQ} = ∑_{ζ ∈ Ω_n} p_ζ ρ_ζ`
(Eq. (5.14)). -/
@[nolint defsWithUnderscore]
noncomputable def lwrqExpectation {n : ℕ}
    (Ahat : (EnlargedBox n → Fin 3 → ℂ) → InteriorBox n → Fin 3 → ℂ)
    (Bhat : (InteriorBox n → Fin 3 → ℂ) → InteriorBox n → Fin 3 → ℂ)
    (u : EnlargedBox n → Fin 3 → ℂ)
    (w : InteriorBox n → InteriorBox n → ℝ) : ℝ :=
  ∑ ζ : InteriorBox n, massWeightProb Bhat u w ζ * localWeightedRQ Ahat Bhat u w ζ

/-- Definitional expansion of `lwrqExpectation`. -/
theorem lwrqExpectation_def {n : ℕ}
    (Ahat : (EnlargedBox n → Fin 3 → ℂ) → InteriorBox n → Fin 3 → ℂ)
    (Bhat : (InteriorBox n → Fin 3 → ℂ) → InteriorBox n → Fin 3 → ℂ)
    (u : EnlargedBox n → Fin 3 → ℂ)
    (w : InteriorBox n → InteriorBox n → ℝ) :
    lwrqExpectation Ahat Bhat u w =
      ∑ ζ : InteriorBox n, massWeightProb Bhat u w ζ * localWeightedRQ Ahat Bhat u w ζ := by
  simp [lwrqExpectation]

/-- **Theorem 5.1**:
If the weights satisfy the partition-of-unity identity `∑_ζ w_{ζ η} = 1` for every `η ∈ Ω_n` and
every local mass `M_ζ` is strictly positive, then `λ̂_{LWRQ}` coincides with the cropped global
Rayleigh quotient `R_{Ω_n}(û)`. -/
theorem thm_weighted_local_RQ_to_global_RQ {n : ℕ}
    (Ahat : (EnlargedBox n → Fin 3 → ℂ) → InteriorBox n → Fin 3 → ℂ)
    (Bhat : (InteriorBox n → Fin 3 → ℂ) → InteriorBox n → Fin 3 → ℂ)
    (u : EnlargedBox n → Fin 3 → ℂ)
    (w : InteriorBox n → InteriorBox n → ℝ)
    (hw_sum : ∀ η : InteriorBox n, ∑ ζ : InteriorBox n, w ζ η = 1)
    (hM_pos : ∀ ζ : InteriorBox n, 0 < weightedLocalMass Bhat u w ζ) :
    lwrqExpectation Ahat Bhat u w = croppedGlobalRQ Ahat Bhat u := by
  have hterm : ∀ ζ : InteriorBox n,
      massWeightProb Bhat u w ζ * localWeightedRQ Ahat Bhat u w ζ =
        weightedLocalEnergy Ahat u w ζ / ∑ η : InteriorBox n, weightedLocalMass Bhat u w η := by
    intro ζ
    have hM_ne : weightedLocalMass Bhat u w ζ ≠ 0 := (hM_pos ζ).ne'
    simp only [massWeightProb, localWeightedRQ]
    rw [div_mul_div_cancel₀' hM_ne]
  have hE_sum :
      ∑ ζ : InteriorBox n, weightedLocalEnergy Ahat u w ζ =
        ∑ η : InteriorBox n, cellEnergyDensity Ahat u η := by
    simp only [weightedLocalEnergy]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    rw [← Finset.sum_mul, hw_sum η, one_mul]
  have hM_sum :
      ∑ ζ : InteriorBox n, weightedLocalMass Bhat u w ζ =
        ∑ η : InteriorBox n, cellMassDensity Bhat u η := by
    simp only [weightedLocalMass]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    rw [← Finset.sum_mul, hw_sum η, one_mul]
  rw [lwrqExpectation, Finset.sum_congr rfl fun ζ _ ↦ hterm ζ, ← Finset.sum_div,
    hE_sum, hM_sum, croppedGlobalRQ_eq_sum_densities]

/-- Weight total variation `ω_w(ζ, ζ') = ∑_{η ∈ Ω_n} |w_{ζ' η} - w_{ζ η}|`
(Eq. (5.16)). -/
@[nolint defsWithUnderscore]
noncomputable def weightVariation {n : ℕ}
    (w : InteriorBox n → InteriorBox n → ℝ) (ζ ζ' : InteriorBox n) : ℝ :=
  ∑ η : InteriorBox n, |w ζ' η - w ζ η|

/-- Definitional expansion of `weightVariation`. -/
theorem weightVariation_def {n : ℕ}
    (w : InteriorBox n → InteriorBox n → ℝ) (ζ ζ' : InteriorBox n) :
    weightVariation w ζ ζ' = ∑ η : InteriorBox n, |w ζ' η - w ζ η| := by
  simp [weightVariation]

/-- Nonnegativity of `weightVariation`. -/
theorem weightVariation_nonneg {n : ℕ}
    (w : InteriorBox n → InteriorBox n → ℝ) (ζ ζ' : InteriorBox n) :
    0 ≤ weightVariation w ζ ζ' :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- **Theorem 5.2**:
Spatial smoothness of the local weighted Rayleigh quotient `ρ_ζ` in terms of the weight total
variation `ω_w(ζ, ζ')` (Eq. (5.18)). -/
theorem thm_weighted_local_RQ_smoothness {n : ℕ}
    (Ahat : (EnlargedBox n → Fin 3 → ℂ) → InteriorBox n → Fin 3 → ℂ)
    (Bhat : (InteriorBox n → Fin 3 → ℂ) → InteriorBox n → Fin 3 → ℂ)
    (u : EnlargedBox n → Fin 3 → ℂ)
    (w : InteriorBox n → InteriorBox n → ℝ)
    {C_a C_b C_0 c : ℝ}
    (ha : ∀ η : InteriorBox n, |cellEnergyDensity Ahat u η| ≤ C_a)
    (hb : ∀ η : InteriorBox n, 0 ≤ cellMassDensity Bhat u η ∧ cellMassDensity Bhat u η ≤ C_b)
    (hw_nonneg : ∀ ξ η : InteriorBox n, 0 ≤ w ξ η)
    (hw_bound : ∀ ξ : InteriorBox n, ∑ η : InteriorBox n, w ξ η ≤ C_0)
    (hc_pos : 0 < c)
    {ζ ζ' : InteriorBox n}
    (hM_ζ : c ≤ weightedLocalMass Bhat u w ζ)
    (hM_ζ' : c ≤ weightedLocalMass Bhat u w ζ') :
    |localWeightedRQ Ahat Bhat u w ζ' - localWeightedRQ Ahat Bhat u w ζ| ≤
      (C_a * (c + C_0 * C_b) / c ^ 2) * weightVariation w ζ ζ' := by
  let z0 : InteriorBox n := fun _ ↦ ⟨0, by simp⟩
  have hCa_nonneg : 0 ≤ C_a := (abs_nonneg _).trans (ha z0)
  have hCb_nonneg : 0 ≤ C_b := (hb z0).1.trans (hb z0).2
  have hC0_nonneg : 0 ≤ C_0 := (Finset.sum_nonneg fun η _ ↦ hw_nonneg ζ η).trans (hw_bound ζ)
  have hE_diff :
      |weightedLocalEnergy Ahat u w ζ' - weightedLocalEnergy Ahat u w ζ| ≤
        C_a * weightVariation w ζ ζ' := by
    have hrewrite :
        weightedLocalEnergy Ahat u w ζ' - weightedLocalEnergy Ahat u w ζ =
          ∑ η : InteriorBox n, (w ζ' η - w ζ η) * cellEnergyDensity Ahat u η := by
      simp only [weightedLocalEnergy, ← Finset.sum_sub_distrib, sub_mul]
    rw [hrewrite, weightVariation, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun η _ ↦ ?_)
    rw [abs_mul, mul_comm C_a]
    exact mul_le_mul_of_nonneg_left (ha η) (abs_nonneg _)
  have hM_diff :
      |weightedLocalMass Bhat u w ζ' - weightedLocalMass Bhat u w ζ| ≤
        C_b * weightVariation w ζ ζ' := by
    have hrewrite :
        weightedLocalMass Bhat u w ζ' - weightedLocalMass Bhat u w ζ =
          ∑ η : InteriorBox n, (w ζ' η - w ζ η) * cellMassDensity Bhat u η := by
      simp only [weightedLocalMass, ← Finset.sum_sub_distrib, sub_mul]
    rw [hrewrite, weightVariation, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun η _ ↦ ?_)
    rw [abs_mul, mul_comm C_b, abs_of_nonneg (hb η).1]
    exact mul_le_mul_of_nonneg_left (hb η).2 (abs_nonneg _)
  have hE_bound : |weightedLocalEnergy Ahat u w ζ| ≤ C_a * C_0 := by
    calc
      |weightedLocalEnergy Ahat u w ζ|
          ≤ ∑ η : InteriorBox n, |w ζ η * cellEnergyDensity Ahat u η| :=
            Finset.abs_sum_le_sum_abs _ _
      _ = ∑ η : InteriorBox n, w ζ η * |cellEnergyDensity Ahat u η| := by
            refine Finset.sum_congr rfl fun η _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (hw_nonneg ζ η)]
      _ ≤ ∑ η : InteriorBox n, w ζ η * C_a :=
            Finset.sum_le_sum fun η _ ↦ mul_le_mul_of_nonneg_left (ha η) (hw_nonneg ζ η)
      _ = C_a * ∑ η : InteriorBox n, w ζ η := by
            rw [← Finset.sum_mul, mul_comm]
      _ ≤ C_a * C_0 := mul_le_mul_of_nonneg_left (hw_bound ζ) hCa_nonneg
  have hMζ_pos : 0 < weightedLocalMass Bhat u w ζ := hc_pos.trans_le hM_ζ
  have hMζ'_pos : 0 < weightedLocalMass Bhat u w ζ' := hc_pos.trans_le hM_ζ'
  have hdiff_eq :
      localWeightedRQ Ahat Bhat u w ζ' - localWeightedRQ Ahat Bhat u w ζ =
        ((weightedLocalEnergy Ahat u w ζ' - weightedLocalEnergy Ahat u w ζ) *
            weightedLocalMass Bhat u w ζ -
          weightedLocalEnergy Ahat u w ζ *
            (weightedLocalMass Bhat u w ζ' - weightedLocalMass Bhat u w ζ)) /
          (weightedLocalMass Bhat u w ζ' * weightedLocalMass Bhat u w ζ) := by
    simp only [localWeightedRQ]
    field_simp [hMζ'_pos.ne', hMζ_pos.ne']
    ring
  rw [hdiff_eq, abs_div, abs_of_pos (mul_pos hMζ'_pos hMζ_pos)]
  have hnum_le :
      |(weightedLocalEnergy Ahat u w ζ' - weightedLocalEnergy Ahat u w ζ) *
          weightedLocalMass Bhat u w ζ -
        weightedLocalEnergy Ahat u w ζ *
          (weightedLocalMass Bhat u w ζ' - weightedLocalMass Bhat u w ζ)| ≤
        (C_a * weightVariation w ζ ζ') * weightedLocalMass Bhat u w ζ +
          (C_a * C_0) * (C_b * weightVariation w ζ ζ') := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hMζ_pos]
    refine add_le_add ?_ ?_
    · exact mul_le_mul_of_nonneg_right hE_diff hMζ_pos.le
    · exact mul_le_mul hE_bound hM_diff (abs_nonneg _) (mul_nonneg hCa_nonneg hC0_nonneg)
  have hden_le : c * weightedLocalMass Bhat u w ζ ≤
      weightedLocalMass Bhat u w ζ' * weightedLocalMass Bhat u w ζ :=
    mul_le_mul_of_nonneg_right hM_ζ' hMζ_pos.le
  have hdiv_step1 :
      |(weightedLocalEnergy Ahat u w ζ' - weightedLocalEnergy Ahat u w ζ) *
          weightedLocalMass Bhat u w ζ -
        weightedLocalEnergy Ahat u w ζ *
          (weightedLocalMass Bhat u w ζ' - weightedLocalMass Bhat u w ζ)| /
        (weightedLocalMass Bhat u w ζ' * weightedLocalMass Bhat u w ζ) ≤
      ((C_a * weightVariation w ζ ζ') * weightedLocalMass Bhat u w ζ +
        (C_a * C_0) * (C_b * weightVariation w ζ ζ')) /
        (c * weightedLocalMass Bhat u w ζ) :=
    div_le_div₀
      (add_nonneg
        (mul_nonneg (mul_nonneg hCa_nonneg (weightVariation_nonneg w ζ ζ')) hMζ_pos.le)
        (mul_nonneg (mul_nonneg hCa_nonneg hC0_nonneg)
          (mul_nonneg hCb_nonneg (weightVariation_nonneg w ζ ζ'))))
      hnum_le (mul_pos hc_pos hMζ_pos) hden_le
  have hdiv_step2 :
      ((C_a * weightVariation w ζ ζ') * weightedLocalMass Bhat u w ζ +
        (C_a * C_0) * (C_b * weightVariation w ζ ζ')) /
        (c * weightedLocalMass Bhat u w ζ) ≤
      (C_a * (c + C_0 * C_b) / c ^ 2) * weightVariation w ζ ζ' := by
    have hsplit :
        ((C_a * weightVariation w ζ ζ') * weightedLocalMass Bhat u w ζ +
          (C_a * C_0) * (C_b * weightVariation w ζ ζ')) /
          (c * weightedLocalMass Bhat u w ζ) =
        (C_a / c) * weightVariation w ζ ζ' +
          ((C_a * C_0 * C_b) * weightVariation w ζ ζ') /
            (c * weightedLocalMass Bhat u w ζ) := by
      field_simp [hc_pos.ne', hMζ_pos.ne']
    have hterm2 :
        ((C_a * C_0 * C_b) * weightVariation w ζ ζ') /
            (c * weightedLocalMass Bhat u w ζ) ≤
          ((C_a * C_0 * C_b) * weightVariation w ζ ζ') / (c * c) := by
      refine div_le_div_of_nonneg_left ?_ (mul_pos hc_pos hc_pos)
        (mul_le_mul_of_nonneg_left hM_ζ hc_pos.le)
      exact mul_nonneg (mul_nonneg (mul_nonneg hCa_nonneg hC0_nonneg) hCb_nonneg)
        (weightVariation_nonneg w ζ ζ')
    have hrhs :
        (C_a / c) * weightVariation w ζ ζ' +
            ((C_a * C_0 * C_b) * weightVariation w ζ ζ') / (c * c) =
          (C_a * (c + C_0 * C_b) / c ^ 2) * weightVariation w ζ ζ' := by
      field_simp [hc_pos.ne']
    rw [hsplit]
    exact (add_le_add_right hterm2 _).trans_eq hrhs
  exact hdiv_step1.trans hdiv_step2

/-- Corollary of Theorem 5.2: if `ω_w(ζ, ζ') ≤ C_w h` (`0 ≤ C`), then `|ρ_{ζ'} - ρ_ζ| ≤ C h`. -/
theorem thm_weighted_local_RQ_smoothness_mesh {n : ℕ}
    (Ahat : (EnlargedBox n → Fin 3 → ℂ) → InteriorBox n → Fin 3 → ℂ)
    (Bhat : (InteriorBox n → Fin 3 → ℂ) → InteriorBox n → Fin 3 → ℂ)
    (u : EnlargedBox n → Fin 3 → ℂ)
    (w : InteriorBox n → InteriorBox n → ℝ)
    {C_a C_b C_0 c C_w h : ℝ}
    (ha : ∀ η : InteriorBox n, |cellEnergyDensity Ahat u η| ≤ C_a)
    (hb : ∀ η : InteriorBox n, 0 ≤ cellMassDensity Bhat u η ∧ cellMassDensity Bhat u η ≤ C_b)
    (hw_nonneg : ∀ ξ η : InteriorBox n, 0 ≤ w ξ η)
    (hw_bound : ∀ ξ : InteriorBox n, ∑ η : InteriorBox n, w ξ η ≤ C_0)
    (hc_pos : 0 < c)
    {ζ ζ' : InteriorBox n}
    (hM_ζ : c ≤ weightedLocalMass Bhat u w ζ)
    (hM_ζ' : c ≤ weightedLocalMass Bhat u w ζ')
    (hω : weightVariation w ζ ζ' ≤ C_w * h) :
    |localWeightedRQ Ahat Bhat u w ζ' - localWeightedRQ Ahat Bhat u w ζ| ≤
      ((C_a * (c + C_0 * C_b) / c ^ 2) * C_w) * h := by
  have hcoeff_nonneg : 0 ≤ C_a * (c + C_0 * C_b) / c ^ 2 := by
    let z0 : InteriorBox n := fun _ ↦ ⟨0, by simp⟩
    have hCa_nonneg : 0 ≤ C_a := (abs_nonneg _).trans (ha z0)
    have hC0_nonneg : 0 ≤ C_0 := (Finset.sum_nonneg fun η _ ↦ hw_nonneg ζ η).trans (hw_bound ζ)
    have hCb_nonneg : 0 ≤ C_b := (hb z0).1.trans (hb z0).2
    positivity
  refine (thm_weighted_local_RQ_smoothness Ahat Bhat u w ha hb hw_nonneg hw_bound hc_pos
    hM_ζ hM_ζ').trans ?_
  calc
    (C_a * (c + C_0 * C_b) / c ^ 2) * weightVariation w ζ ζ'
        ≤ (C_a * (c + C_0 * C_b) / c ^ 2) * (C_w * h) :=
          mul_le_mul_of_nonneg_left hω hcoeff_nonneg
    _ = ((C_a * (c + C_0 * C_b) / c ^ 2) * C_w) * h := by ring

/-- **Theorem 5.3**:
If `Â û = ϑ B̂ û_o + e` with residual sup-bound `‖e_ζ‖_∞ ≤ e_max`, field L1-bound
`∑_ζ ‖û_ζ‖_1 ≤ C_u`, and positive mass quadratic form `Re(û_o^* B̂ û_o) ≥ c_B > 0`, then
`|𝔼_p[{ρ_ζ}] - ϑ| ≤ (C_u / c_B) e_max`. -/
theorem thm_error_bound_weighted_LRQ {n : ℕ}
    (Ahat : (EnlargedBox n → Fin 3 → ℂ) → InteriorBox n → Fin 3 → ℂ)
    (Bhat : (InteriorBox n → Fin 3 → ℂ) → InteriorBox n → Fin 3 → ℂ)
    (u : EnlargedBox n → Fin 3 → ℂ)
    (w : InteriorBox n → InteriorBox n → ℝ)
    (hw_sum : ∀ η : InteriorBox n, ∑ ζ : InteriorBox n, w ζ η = 1)
    (hM_pos : ∀ ζ : InteriorBox n, 0 < weightedLocalMass Bhat u w ζ)
    (ϑ : ℝ) (e : InteriorBox n → Fin 3 → ℂ)
    (hres : ∀ ζ : InteriorBox n, ∀ c : Fin 3,
      Ahat u ζ c = (ϑ : ℂ) * Bhat (restrictToInterior u) ζ c + e ζ c)
    {e_max C_u c_B : ℝ}
    (he_max : ∀ ζ : InteriorBox n, ∀ c : Fin 3, ‖e ζ c‖ ≤ e_max)
    (hC_u : ∑ ζ : InteriorBox n, ∑ c : Fin 3, ‖restrictToInterior u ζ c‖ ≤ C_u)
    (hc_B_pos : 0 < c_B)
    (hc_B : c_B ≤ (interiorInner (restrictToInterior u) (Bhat (restrictToInterior u))).re) :
    |lwrqExpectation Ahat Bhat u w - ϑ| ≤ (C_u / c_B) * e_max := by
  have hB_pos : 0 < (interiorInner (restrictToInterior u) (Bhat (restrictToInterior u))).re :=
    hc_B_pos.trans_le hc_B
  have h_eq : lwrqExpectation Ahat Bhat u w - ϑ =
      (interiorInner (restrictToInterior u) e).re /
        (interiorInner (restrictToInterior u) (Bhat (restrictToInterior u))).re := by
    rw [thm_weighted_local_RQ_to_global_RQ Ahat Bhat u w hw_sum hM_pos, croppedGlobalRQ]
    have hsplit :
        (interiorInner (restrictToInterior u) (Ahat u)).re =
          ϑ * (interiorInner (restrictToInterior u) (Bhat (restrictToInterior u))).re +
            (interiorInner (restrictToInterior u) e).re := by
      have hexp :
          interiorInner (restrictToInterior u) (Ahat u) =
            (ϑ : ℂ) * interiorInner (restrictToInterior u) (Bhat (restrictToInterior u)) +
              interiorInner (restrictToInterior u) e := by
        simp only [interiorInner, hres, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun ζ _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
      rw [hexp, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
    rw [hsplit]
    field_simp [hB_pos.ne']
    ring
  rw [h_eq, abs_div, abs_of_pos hB_pos]
  have hnum : |(interiorInner (restrictToInterior u) e).re| ≤ C_u * e_max := by
    have hre_le : |(interiorInner (restrictToInterior u) e).re| ≤
        ‖interiorInner (restrictToInterior u) e‖ := Complex.abs_re_le_norm _
    have hnorm_le : ‖interiorInner (restrictToInterior u) e‖ ≤
        ∑ ζ : InteriorBox n, ∑ c : Fin 3, ‖restrictToInterior u ζ c‖ * ‖e ζ c‖ := by
      unfold interiorInner
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ζ _ ↦ ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
      rw [norm_mul, norm_star]
    have he_nonneg : 0 ≤ e_max := by
      let z0 : InteriorBox n := fun _ ↦ ⟨0, by simp⟩
      exact (norm_nonneg _).trans (he_max z0 0)
    have hterm_le :
        ∑ ζ : InteriorBox n, ∑ c : Fin 3, ‖restrictToInterior u ζ c‖ * ‖e ζ c‖ ≤
          C_u * e_max := by
      calc
        ∑ ζ : InteriorBox n, ∑ c : Fin 3, ‖restrictToInterior u ζ c‖ * ‖e ζ c‖
            ≤ ∑ ζ : InteriorBox n, ∑ c : Fin 3, ‖restrictToInterior u ζ c‖ * e_max :=
              Finset.sum_le_sum fun ζ _ ↦ Finset.sum_le_sum fun c _ ↦
                mul_le_mul_of_nonneg_left (he_max ζ c) (norm_nonneg _)
        _ = (∑ ζ : InteriorBox n, ∑ c : Fin 3, ‖restrictToInterior u ζ c‖) * e_max := by
              simp_rw [← Finset.sum_mul]
        _ ≤ C_u * e_max := mul_le_mul_of_nonneg_right hC_u he_nonneg
    exact hre_le.trans (hnorm_le.trans hterm_le)
  calc
    |(interiorInner (restrictToInterior u) e).re| /
        (interiorInner (restrictToInterior u) (Bhat (restrictToInterior u))).re
        ≤ (C_u * e_max) /
            (interiorInner (restrictToInterior u) (Bhat (restrictToInterior u))).re :=
          div_le_div_of_nonneg_right hnum hB_pos.le
    _ ≤ (C_u * e_max) / c_B := by
          have he_nonneg : 0 ≤ e_max := by
            let z0 : InteriorBox n := fun _ ↦ ⟨0, by simp⟩
            exact (norm_nonneg _).trans (he_max z0 0)
          have hCu_nonneg : 0 ≤ C_u :=
            (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _).trans hC_u
          exact div_le_div_of_nonneg_left (mul_nonneg hCu_nonneg he_nonneg) hc_B_pos hc_B
    _ = (C_u / c_B) * e_max := by ring

/-- **Remark 5.4**:
If `δû = û_T - û_dir` and `Â û_dir = ϑ B̂ û_{dir,o} + e_disc`, then for a linear stiffness
operator `Â` and linear mass operator `B̂`, the residual decomposes as `e = e_disc + e_rec` with
`e_rec = Â δû - ϑ B̂ δû_o`, and its sup-norm satisfies
`‖e_ζ‖_∞ ≤ e_disc,max + (‖Â‖_∞ + |ϑ| ‖B̂‖_∞) ‖δû‖_∞`. -/
theorem remark_Taylor_error_in_residual {n : ℕ}
    (Ahat : (EnlargedBox n → Fin 3 → ℂ) → InteriorBox n → Fin 3 → ℂ)
    (Bhat : (InteriorBox n → Fin 3 → ℂ) → InteriorBox n → Fin 3 → ℂ)
    (hA_lin : ∀ u v, ∀ ζ c, Ahat (u + v) ζ c = Ahat u ζ c + Ahat v ζ c)
    (hB_lin : ∀ u v, ∀ ζ c, Bhat (u + v) ζ c = Bhat u ζ c + Bhat v ζ c)
    (uT uDir : EnlargedBox n → Fin 3 → ℂ)
    (ϑ : ℝ) (eDisc : InteriorBox n → Fin 3 → ℂ)
    (hDir : ∀ ζ : InteriorBox n, ∀ c : Fin 3,
      Ahat uDir ζ c = (ϑ : ℂ) * Bhat (restrictToInterior uDir) ζ c + eDisc ζ c)
    {eDisc_max normA normB δ_max : ℝ}
    (heDisc : ∀ ζ : InteriorBox n, ∀ c : Fin 3, ‖eDisc ζ c‖ ≤ eDisc_max)
    (hδ : ∀ ζ : EnlargedBox n, ∀ c : Fin 3, ‖uT ζ c - uDir ζ c‖ ≤ δ_max)
    (hA_bound : ∀ v : EnlargedBox n → Fin 3 → ℂ, ∀ M : ℝ,
      (∀ ζ c, ‖v ζ c‖ ≤ M) → ∀ ζ c, ‖Ahat v ζ c‖ ≤ normA * M)
    (hB_bound : ∀ v : InteriorBox n → Fin 3 → ℂ, ∀ M : ℝ,
      (∀ ζ c, ‖v ζ c‖ ≤ M) → ∀ ζ c, ‖Bhat v ζ c‖ ≤ normB * M) :
    let δu : EnlargedBox n → Fin 3 → ℂ := uT - uDir
    let eRec : InteriorBox n → Fin 3 → ℂ :=
      fun ζ c ↦ Ahat δu ζ c - (ϑ : ℂ) * Bhat (restrictToInterior δu) ζ c
    (∀ ζ c, Ahat uT ζ c = (ϑ : ℂ) * Bhat (restrictToInterior uT) ζ c + (eDisc ζ c + eRec ζ c)) ∧
      (∀ ζ c, ‖eDisc ζ c + eRec ζ c‖ ≤ eDisc_max + (normA + |ϑ| * normB) * δ_max) := by
  intro δu eRec
  have huT_split : uT = uDir + δu := by
    ext ζ c
    simp [δu]
  have hresT_split : restrictToInterior uT = restrictToInterior uDir + restrictToInterior δu := by
    ext ζ c
    simp [restrictToInterior_apply, δu]
  constructor
  · intro ζ c
    calc
      Ahat uT ζ c = Ahat (uDir + δu) ζ c := by rw [huT_split]
      _ = Ahat uDir ζ c + Ahat δu ζ c := hA_lin uDir δu ζ c
      _ = ((ϑ : ℂ) * Bhat (restrictToInterior uDir) ζ c + eDisc ζ c) + Ahat δu ζ c := by
            rw [hDir ζ c]
      _ = (ϑ : ℂ) * (Bhat (restrictToInterior uDir) ζ c + Bhat (restrictToInterior δu) ζ c) +
            (eDisc ζ c + (Ahat δu ζ c - (ϑ : ℂ) * Bhat (restrictToInterior δu) ζ c)) := by
            ring
      _ = (ϑ : ℂ) * Bhat (restrictToInterior uT) ζ c + (eDisc ζ c + eRec ζ c) := by
            rw [hresT_split, hB_lin]
  · intro ζ c
    have hA_δ : ‖Ahat δu ζ c‖ ≤ normA * δ_max := hA_bound δu δ_max hδ ζ c
    have hB_δ : ‖Bhat (restrictToInterior δu) ζ c‖ ≤ normB * δ_max := by
      refine hB_bound (restrictToInterior δu) δ_max ?_ ζ c
      intro η c'
      rw [restrictToInterior_apply]
      exact hδ (interiorToEnlarged η) c'
    have heRec_le : ‖eRec ζ c‖ ≤ (normA + |ϑ| * normB) * δ_max := by
      have htri := norm_sub_le (Ahat δu ζ c) ((ϑ : ℂ) * Bhat (restrictToInterior δu) ζ c)
      refine htri.trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc
        ‖Ahat δu ζ c‖ + |ϑ| * ‖Bhat (restrictToInterior δu) ζ c‖
            ≤ normA * δ_max + |ϑ| * (normB * δ_max) :=
              add_le_add hA_δ (mul_le_mul_of_nonneg_left hB_δ (abs_nonneg _))
        _ = (normA + |ϑ| * normB) * δ_max := by ring
    exact (norm_add_le (eDisc ζ c) (eRec ζ c)).trans (add_le_add (heDisc ζ c) heRec_le)

/-- **Algorithm 2**:
End-to-end physical-space reconstruction and LWRQ recovery theorem combining Steps 1–5 of
Algorithm 2 (partition-of-unity Gaussian weights, Theorem 5.1 global RQ identity, and Theorem 5.3
spectral error bound with Taylor-reconstructed residual decomposition). -/
theorem alg_physical_reconstruction_LWRQ
    (P : Matrix (Fin 6) (Fin 3) ℝ) (T : Fin 6 → ℝ) (k : Fin 6 → ℝ)
    (N : ℕ) (h : ℝ) (n : ℕ)
    (ε : Fin 3 → (Fin 3 → ℝ) → ℝ)
    (U : Fin 3 × FourierModeIdx N → ℂ) (p : ℕ)
    (Ωs : Fin 3 → EnlargedBox n → Finset (Fin 3 → ℤ))
    (r₀ : Fin 3 → EnlargedBox n → (Fin 3 → ℝ))
    (hmem : ∀ c : Fin 3, ∀ ζ : EnlargedBox n, enlargedToGrid ζ ∈ Ωs c ζ)
    (rCenter : InteriorBox n → Fin 3 → ℝ) (σ : ℝ)
    (Nbh : InteriorBox n → Finset (InteriorBox n))
    (hNbh_self : ∀ η : InteriorBox n, η ∈ Nbh η)
    (lamTilde : ℝ)
    (eDisc : InteriorBox n → Fin 3 → ℂ)
    {eDisc_max normA normB C_u c_B r_ph : ℝ}
    (hr_ph : ∀ c : Fin 3, ∀ ζ : EnlargedBox n,
      centeredPhaseRadius P T k N h c (Ωs c ζ) (r₀ c ζ) ≤ r_ph)
    (hresDir : ∀ ζ : InteriorBox n, ∀ c : Fin 3,
      croppedYeeA h n (fun η c' ↦ directYeeField P T k N h U c' (enlargedToGrid η)) ζ c =
        (lamTilde : ℂ) *
          croppedYeeB h ε n
            (restrictToInterior (fun η c' ↦ directYeeField P T k N h U c' (enlargedToGrid η)))
            ζ c +
          eDisc ζ c)
    (heDisc : ∀ ζ : InteriorBox n, ∀ c : Fin 3, ‖eDisc ζ c‖ ≤ eDisc_max)
    (hA_bound : ∀ v : EnlargedBox n → Fin 3 → ℂ, ∀ M : ℝ,
      (∀ ζ c, ‖v ζ c‖ ≤ M) → ∀ ζ c, ‖croppedYeeA h n v ζ c‖ ≤ normA * M)
    (hB_bound : ∀ v : InteriorBox n → Fin 3 → ℂ, ∀ M : ℝ,
      (∀ ζ c, ‖v ζ c‖ ≤ M) → ∀ ζ c, ‖croppedYeeB h ε n v ζ c‖ ≤ normB * M)
    (hC_u : ∑ ζ : InteriorBox n, ∑ c : Fin 3,
      ‖restrictToInterior
        (fun η c' ↦
          taylorYeeField P T k N U p c' (r₀ c' η) (yeePoint h c' (enlargedToGrid η)))
        ζ c‖ ≤ C_u)
    (hc_B_pos : 0 < c_B)
    (hc_B : c_B ≤ (interiorInner
      (restrictToInterior
        (fun η c' ↦
          taylorYeeField P T k N U p c' (r₀ c' η) (yeePoint h c' (enlargedToGrid η))))
      (croppedYeeB h ε n (restrictToInterior
        (fun η c' ↦
          taylorYeeField P T k N U p c' (r₀ c' η)
            (yeePoint h c' (enlargedToGrid η)))))).re)
    (hM_pos : ∀ ζ : InteriorBox n,
      0 < weightedLocalMass (croppedYeeB h ε n)
        (fun η c' ↦ taylorYeeField P T k N U p c' (r₀ c' η) (yeePoint h c' (enlargedToGrid η)))
        (normalizedGaussianWeight rCenter σ Nbh) ζ)
    {U_l1 : ℝ}
    (hU_l1 : ∀ c : Fin 3, ∑ j : FourierModeIdx N, ‖U (c, j)‖ ≤ U_l1) :
    let uT : EnlargedBox n → Fin 3 → ℂ :=
      fun η c' ↦ taylorYeeField P T k N U p c' (r₀ c' η) (yeePoint h c' (enlargedToGrid η))
    let w : InteriorBox n → InteriorBox n → ℝ := normalizedGaussianWeight rCenter σ Nbh
    lwrqExpectation (croppedYeeA h n) (croppedYeeB h ε n) uT w =
        croppedGlobalRQ (croppedYeeA h n) (croppedYeeB h ε n) uT ∧
      |lwrqExpectation (croppedYeeA h n) (croppedYeeB h ε n) uT w - lamTilde| ≤
        (C_u / c_B) *
          (eDisc_max +
            (normA + |lamTilde| * normB) * ((r_ph ^ (p + 1) / (p + 1).factorial) * U_l1)) := by
  intro uT w
  have hw_sum : ∀ η : InteriorBox n, ∑ ζ : InteriorBox n, w ζ η = 1 :=
    fun η ↦ normalizedGaussianWeight_sum_eq_one rCenter σ Nbh (hNbh_self η)
  have h1 : lwrqExpectation (croppedYeeA h n) (croppedYeeB h ε n) uT w =
      croppedGlobalRQ (croppedYeeA h n) (croppedYeeB h ε n) uT :=
    thm_weighted_local_RQ_to_global_RQ (croppedYeeA h n) (croppedYeeB h ε n) uT w hw_sum hM_pos
  refine ⟨h1, ?_⟩
  let uDir : EnlargedBox n → Fin 3 → ℂ :=
    fun η c' ↦ directYeeField P T k N h U c' (enlargedToGrid η)
  have hA_lin : ∀ u v, ∀ ζ c, croppedYeeA h n (u + v) ζ c =
      croppedYeeA h n u ζ c + croppedYeeA h n v ζ c := by
    intro u v ζ c
    simp only [croppedYeeA_apply, yeeCurlCurl_apply, extendEnlargedZero_add]
    have hdiff_add : ∀ d f g x,
        yeeFwdDiff h d (f + g) x = yeeFwdDiff h d f x + yeeFwdDiff h d g x := by
      intro d f g x
      simp only [yeeFwdDiff_apply, Pi.add_apply]
      ring
    have hadj_add : ∀ d f g x,
        yeeAdjDiff h d (f + g) x = yeeAdjDiff h d f x + yeeAdjDiff h d g x := by
      intro d f g x
      simp only [yeeAdjDiff_apply, Pi.add_apply]
      ring
    have hcurl_add : yeeCurl h (extendEnlargedZero u + extendEnlargedZero v) =
        yeeCurl h (extendEnlargedZero u) + yeeCurl h (extendEnlargedZero v) := by
      ext c' x
      fin_cases c'
      · simp [yeeCurl_zero]; ring
      · simp [yeeCurl_one]; ring
      · simp [yeeCurl_two]; ring
    rw [hcurl_add]
    fin_cases c
    · simp [yeeAdjCurl_zero]; ring
    · simp [yeeAdjCurl_one]; ring
    · simp [yeeAdjCurl_two]; ring
  have hB_lin : ∀ u v, ∀ ζ c, croppedYeeB h ε n (u + v) ζ c =
      croppedYeeB h ε n u ζ c + croppedYeeB h ε n v ζ c := by
    intro u v ζ c
    simp only [croppedYeeB_apply, Pi.add_apply]
    ring
  have hδ : ∀ ζ : EnlargedBox n, ∀ c : Fin 3,
      ‖uT ζ c - uDir ζ c‖ ≤ (r_ph ^ (p + 1) / (p + 1).factorial) * U_l1 := by
    intro ζ c
    rw [norm_sub_rev]
    have htri := taylorYeeField_error_le P T k N h U p c (Ωs c ζ) (r₀ c ζ) (hmem c ζ)
    refine htri.trans ?_
    have hr_nonneg : 0 ≤ centeredPhaseRadius P T k N h c (Ωs c ζ) (r₀ c ζ) :=
      centeredPhaseRadius_nonneg P T k N h c (Ωs c ζ) (r₀ c ζ)
    have hpow : centeredPhaseRadius P T k N h c (Ωs c ζ) (r₀ c ζ) ^ (p + 1) / (p + 1).factorial ≤
        r_ph ^ (p + 1) / (p + 1).factorial := by
      gcongr
      exact hr_ph c ζ
    exact mul_le_mul hpow (hU_l1 c) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (div_nonneg (pow_nonneg (hr_nonneg.trans (hr_ph c ζ)) _) (Nat.cast_nonneg _))
  obtain ⟨hres, hbound⟩ :=
    remark_Taylor_error_in_residual (croppedYeeA h n) (croppedYeeB h ε n) hA_lin hB_lin
      uT uDir lamTilde eDisc hresDir heDisc hδ hA_bound hB_bound
  exact thm_error_bound_weighted_LRQ (croppedYeeA h n) (croppedYeeB h ε n) uT w hw_sum hM_pos
    lamTilde _ hres hbound hC_u hc_B_pos hc_B

/-! ### Non-Vacuity and Non-Collapse Witnesses -/

/-- Non-vacuity and non-collapse witness on `n = 1` (`InteriorBox 1` with 27 cells), establishing
nonzero evaluations of `croppedGlobalRQ`, `normalizedGaussianWeight`, `localWeightedRQ`, and
`massWeightProb`, alongside Theorems 5.1 and 5.3. -/
theorem witness_lwrq_nondegenerate :
    let Ahat : (EnlargedBox 1 → Fin 3 → ℂ) → InteriorBox 1 → Fin 3 → ℂ :=
      fun u ζ c ↦ 3 * restrictToInterior u ζ c
    let Bhat : (InteriorBox 1 → Fin 3 → ℂ) → InteriorBox 1 → Fin 3 → ℂ :=
      fun u ζ c ↦ 2 * u ζ c
    let u : EnlargedBox 1 → Fin 3 → ℂ := fun _ _ ↦ 1
    let rCenter : InteriorBox 1 → Fin 3 → ℝ := fun ζ d ↦ (ζ d : ℝ)
    let Nbh : InteriorBox 1 → Finset (InteriorBox 1) := fun η ↦ {η}
    let w : InteriorBox 1 → InteriorBox 1 → ℝ := normalizedGaussianWeight rCenter 1 Nbh
    let z0 : InteriorBox 1 := fun _ ↦ ⟨0, by simp⟩
    w z0 z0 ≠ 0 ∧
      croppedGlobalRQ Ahat Bhat u = 3 / 2 ∧
      localWeightedRQ Ahat Bhat u w z0 ≠ 0 ∧
      massWeightProb Bhat u w z0 ≠ 0 ∧
      lwrqExpectation Ahat Bhat u w = croppedGlobalRQ Ahat Bhat u ∧
      |lwrqExpectation Ahat Bhat u w - (3 / 2 : ℝ)| ≤ (81 / 162) * 0 := by
  dsimp only
  set Ahat : (EnlargedBox 1 → Fin 3 → ℂ) → InteriorBox 1 → Fin 3 → ℂ :=
    fun u ζ c ↦ 3 * restrictToInterior u ζ c
  set Bhat : (InteriorBox 1 → Fin 3 → ℂ) → InteriorBox 1 → Fin 3 → ℂ :=
    fun u ζ c ↦ 2 * u ζ c
  set u : EnlargedBox 1 → Fin 3 → ℂ := fun _ _ ↦ 1
  set rCenter : InteriorBox 1 → Fin 3 → ℝ := fun ζ d ↦ (ζ d : ℝ)
  set Nbh : InteriorBox 1 → Finset (InteriorBox 1) := fun η ↦ {η}
  set w : InteriorBox 1 → InteriorBox 1 → ℝ := normalizedGaussianWeight rCenter 1 Nbh
  set z0 : InteriorBox 1 := fun _ ↦ ⟨0, by simp⟩
  have hw_diag : ∀ ζ η : InteriorBox 1, w ζ η = if ζ = η then 1 else 0 := by
    intro ζ η
    by_cases hζη : ζ = η
    · subst hζη
      simp [w, normalizedGaussianWeight, unnormGaussianWeight, distSq3, Nbh]
    · simp [w, normalizedGaussianWeight, unnormGaussianWeight, Nbh, Ne.symm hζη, hζη]
  have hw_sum : ∀ η : InteriorBox 1, ∑ ζ : InteriorBox 1, w ζ η = 1 := fun η ↦
    normalizedGaussianWeight_sum_eq_one rCenter 1 Nbh (Finset.mem_singleton_self η)
  have hcard : Fintype.card (InteriorBox 1) = 27 := by
    simp
  have hM_eq : ∀ ζ : InteriorBox 1, weightedLocalMass Bhat u w ζ = 6 := by
    intro ζ
    simp [weightedLocalMass, cellMassDensity, Bhat, u, restrictToInterior_apply, hw_diag]
    norm_num
  have hM_pos : ∀ ζ : InteriorBox 1, 0 < weightedLocalMass Bhat u w ζ := fun ζ ↦ by
    rw [hM_eq ζ]; norm_num
  have hE_eq : ∀ ζ : InteriorBox 1, weightedLocalEnergy Ahat u w ζ = 9 := by
    intro ζ
    simp [weightedLocalEnergy, cellEnergyDensity, Ahat, u, restrictToInterior_apply, hw_diag]
    norm_num
  have hcrq : croppedGlobalRQ Ahat Bhat u = 3 / 2 := by
    simp only [croppedGlobalRQ, interiorInner, Ahat, Bhat, u, restrictToInterior_apply]
    simp [hcard]; norm_num
  have hlwrq : localWeightedRQ Ahat Bhat u w z0 = 3 / 2 := by
    rw [localWeightedRQ_def, hE_eq z0, hM_eq z0]
    norm_num
  have hprob : massWeightProb Bhat u w z0 = 1 / 27 := by
    rw [massWeightProb_def, hM_eq z0]
    simp only [hM_eq, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    norm_num
  have hthm51 : lwrqExpectation Ahat Bhat u w = croppedGlobalRQ Ahat Bhat u :=
    thm_weighted_local_RQ_to_global_RQ Ahat Bhat u w hw_sum hM_pos
  have hres : ∀ ζ : InteriorBox 1, ∀ c : Fin 3,
      Ahat u ζ c = ((3 / 2 : ℝ) : ℂ) * Bhat (restrictToInterior u) ζ c + 0 := by
    intro ζ c
    simp [Ahat, Bhat, restrictToInterior_apply]
    ring
  have hCu : ∑ ζ : InteriorBox 1, ∑ c : Fin 3, ‖restrictToInterior u ζ c‖ ≤ 81 := by
    simp [u, restrictToInterior_apply, hcard]
    norm_num
  have hcB : (162 : ℝ) ≤
      (interiorInner (restrictToInterior u) (Bhat (restrictToInterior u))).re := by
    simp [interiorInner, Bhat, u, restrictToInterior_apply, hcard]
    norm_num
  have hthm53 := thm_error_bound_weighted_LRQ Ahat Bhat u w hw_sum hM_pos (3 / 2 : ℝ)
    (fun _ _ ↦ 0) hres (e_max := 0) (C_u := 81) (c_B := 162) (fun _ _ ↦ by norm_num) hCu
    (by norm_num) hcB
  refine ⟨?_, hcrq, ?_, ?_, hthm51, hthm53⟩
  · rw [hw_diag z0 z0]; simp
  · rw [hlwrq]; norm_num
  · rw [hprob]; norm_num

end Papers.arxiv_2609_06965
