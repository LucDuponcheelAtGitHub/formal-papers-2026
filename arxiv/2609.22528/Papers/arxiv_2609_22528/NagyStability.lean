module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jyoti, Ruchi, Lalit Kumar Vashisht, "Nagy
   and Pollard-Hilding-Type Stability of Hilbert-Schmidt Frames", arXiv:2609.22528v1,
   https://arxiv.org/abs/2609.22528v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_22528.Preliminaries

import PaperLib.Analysis.GeneralizedFrame.Perturbation

/-!
# Nagy-Type Stability of Hilbert–Schmidt Frames

Formalizes Section 3 of Jyoti, Ruchi, and Lalit Kumar Vashisht,
*Nagy and Pollard-Hilding-Type Stability of Hilbert-Schmidt Frames* (`arXiv:2609.22528v1`).

## Main declarations

- Frame-operator Nagy-type stability (Theorem 3.1, Eq. (3.1)):
  `IsHSFrameWithBounds.of_nagy_frame_perturbation`,
  `IsHSFrame.of_nagy_frame_perturbation`, `hsFrame_of_nagy_frame_perturbation`.
- Optimal $\epsilon$-parameterization and asymptotic frame bounds:
  `nagyOptimalEps`, `nagyOptimalEps_def`, `nagyOptimalParam`, `nagyOptimalParam_def`,
  `nagyOptimalEps_pos`, `nagyOptimalParam_nonneg`, `nagyOptimalParam_sq`,
  `lam_add_mu_mul_nagyOptimalEps`, `nu_add_mu_div_four_nagyOptimalEps`,
  `max_lam_nu_nagyOptimalEps_eq`, `nagyOptimalParam_sq_le_max`,
  `nagyOptimalParam_lt_one_iff`, `IsHSFrameWithBounds.of_nagy_frame_perturbation_optimal`,
  `tendsto_nagy_optimal_lower_bound`, `tendsto_nagy_optimal_upper_bound`.
- Pre-frame-operator Nagy-type stability (Theorem 3.4, Eq. (3.3)):
  `IsHSFrameWithBounds.of_nagy_preframe_perturbation`,
  `IsHSFrame.of_nagy_preframe_perturbation`, `hsFrame_of_nagy_preframe_perturbation`,
  `IsHSFrameWithBounds.of_nagy_preframe_perturbation_optimal`,
  `tendsto_nagy_optimal_preframe_lower_bound`, `tendsto_nagy_optimal_preframe_upper_bound`.

## Source correspondence

From `LalitKV.tex` (`arXiv:2609.22528v1`):

- Theorem 3.1 (Eq. (3.1), lines 218–228): Nagy-type stability under mixed
  quadratic perturbations of finite frame-operator sums
  (`IsHSFrameWithBounds.of_nagy_frame_perturbation`, `hsFrame_of_nagy_frame_perturbation`).
- Remark 3.2 (lines 276–290): optimal parameter $\epsilon$ (`nagyOptimalEps`), unified
  contraction parameter $c$ (`nagyOptimalParam`), global optimality (`max_lam_nu_nagyOptimalEps_eq`,
  `nagyOptimalParam_sq_le_max`), simplified frame bounds
  (`IsHSFrameWithBounds.of_nagy_frame_perturbation_optimal`), and convergence as $c \to 0$
  (`tendsto_nagy_optimal_lower_bound`, `tendsto_nagy_optimal_upper_bound`).
- Theorem 3.4 (Eq. (3.3), lines 349–359): Nagy-type stability under mixed
  quadratic perturbations of finite pre-frame-operator sums
  (`IsHSFrameWithBounds.of_nagy_preframe_perturbation`, `hsFrame_of_nagy_preframe_perturbation`).
-/

public section

open Filter Set Topology InnerProductSpace TauCeti
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2609_22528

/-! ### Quadratic-to-linear perturbation reduction -/

section QuadraticReduction

private theorem norm_le_sqrt_mul_add_sqrt_mul_of_sq_le
    {lam mu nu eps d a b : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hnu : 0 ≤ nu) (heps : 0 < eps)
    (hd : 0 ≤ d) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsq : d ^ 2 ≤ lam * a ^ 2 + mu * a * b + nu * b ^ 2) :
    d ≤ Real.sqrt (lam + mu * eps) * a + Real.sqrt (nu + mu / (4 * eps)) * b := by
  set α : ℝ := Real.sqrt (lam + mu * eps)
  set β : ℝ := Real.sqrt (nu + mu / (4 * eps))
  have hα_sq : α ^ 2 = lam + mu * eps := Real.sq_sqrt (by positivity)
  have hβ_sq : β ^ 2 = nu + mu / (4 * eps) := Real.sq_sqrt (by positivity)
  have hyoung : a * b ≤ eps * a ^ 2 + (1 / (4 * eps)) * b ^ 2 :=
    mul_le_eps_sq_add heps a b
  have hmul : mu * a * b ≤ (mu * eps) * a ^ 2 + (mu / (4 * eps)) * b ^ 2 := by
    calc mu * a * b = mu * (a * b) := by ring
      _ ≤ mu * (eps * a ^ 2 + (1 / (4 * eps)) * b ^ 2) :=
          mul_le_mul_of_nonneg_left hyoung hmu
      _ = (mu * eps) * a ^ 2 + (mu / (4 * eps)) * b ^ 2 := by ring
  have hcross : 0 ≤ 2 * (α * a) * (β * b) := by
    have hα0 : 0 ≤ α := Real.sqrt_nonneg _
    have hβ0 : 0 ≤ β := Real.sqrt_nonneg _
    positivity
  have hdsq : d ^ 2 ≤ (α * a + β * b) ^ 2 := by
    calc d ^ 2 ≤ lam * a ^ 2 + mu * a * b + nu * b ^ 2 := hsq
      _ ≤ (lam + mu * eps) * a ^ 2 + (nu + mu / (4 * eps)) * b ^ 2 := by linarith
      _ = α ^ 2 * a ^ 2 + β ^ 2 * b ^ 2 := by rw [hα_sq, hβ_sq]
      _ ≤ (α * a + β * b) ^ 2 := by nlinarith
  have hsum_nonneg : 0 ≤ α * a + β * b := by
    have hα0 : 0 ≤ α := Real.sqrt_nonneg _
    have hβ0 : 0 ≤ β := Real.sqrt_nonneg _
    positivity
  calc d = Real.sqrt (d ^ 2) := (Real.sqrt_sq hd).symm
    _ ≤ Real.sqrt ((α * a + β * b) ^ 2) := Real.sqrt_le_sqrt hdsq
    _ = α * a + β * b := Real.sqrt_sq hsum_nonneg

private theorem sqrt_add_mul_lt_one
    {lam mu nu eps : ℝ}
    (hmax : max (lam + mu * eps) (nu + mu / (4 * eps)) < 1) :
    Real.sqrt (lam + mu * eps) < 1 := by
  have hlt : lam + mu * eps < 1 := (le_max_left _ _).trans_lt hmax
  exact (Real.sqrt_lt' zero_lt_one).mpr (by linarith)

private theorem sqrt_add_div_lt_one
    {lam mu nu eps : ℝ}
    (hmax : max (lam + mu * eps) (nu + mu / (4 * eps)) < 1) :
    Real.sqrt (nu + mu / (4 * eps)) < 1 := by
  have hlt : nu + mu / (4 * eps) < 1 := (le_max_right _ _).trans_lt hmax
  exact (Real.sqrt_lt' zero_lt_one).mpr (by linarith)

end QuadraticReduction

/-! ### Nagy-type stability for frame operator perturbations -/

section FrameOperatorStability

variable {𝕜 H K ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
  {G Hfam : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K} {A B : ℝ}

/-- Nagy-type stability under quadratic perturbations of finite frame-operator sums: if `G` is
an `(A, B)`-HS-frame and `Hfam` satisfies the mixed quadratic perturbation bound with
`λ, μ, ν ≥ 0` and `max (λ + μ * ε) (ν + μ / (4 * ε)) < 1` for some `ε > 0`, then `Hfam` is an
HS-frame with lower bound `A * ((1 - √(λ + μ * ε)) / (1 + √(ν + μ / (4 * ε))))` and upper bound
`B * ((1 + √(λ + μ * ε)) / (1 - √(ν + μ / (4 * ε))))`. -/
theorem IsHSFrameWithBounds.of_nagy_frame_perturbation
    (hG : IsHSFrameWithBounds G A B)
    {lam mu nu eps : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hnu : 0 ≤ nu) (heps : 0 < eps)
    (hmax : max (lam + mu * eps) (nu + mu / (4 * eps)) < 1)
    (hpert : ∀ (J : Finset ι) (x : H),
      ‖∑ i ∈ J, ((G i).adjoint (G i x) - (Hfam i).adjoint (Hfam i x))‖ ^ 2 ≤
        lam * ‖∑ i ∈ J, (G i).adjoint (G i x)‖ ^ 2 +
          mu * ‖∑ i ∈ J, (G i).adjoint (G i x)‖ * ‖∑ i ∈ J, (Hfam i).adjoint (Hfam i x)‖ +
          nu * ‖∑ i ∈ J, (Hfam i).adjoint (Hfam i x)‖ ^ 2) :
    IsHSFrameWithBounds Hfam
      (A * ((1 - Real.sqrt (lam + mu * eps)) / (1 + Real.sqrt (nu + mu / (4 * eps)))))
      (B * ((1 + Real.sqrt (lam + mu * eps)) / (1 - Real.sqrt (nu + mu / (4 * eps))))) := by
  refine InnerProductSpace.IsGFrameWithBounds.of_finset_frame_sub_le hG
    (Real.sqrt_nonneg _) (sqrt_add_mul_lt_one hmax)
    (Real.sqrt_nonneg _) (sqrt_add_div_lt_one hmax) fun J x ↦ ?_
  exact norm_le_sqrt_mul_add_sqrt_mul_of_sq_le hlam hmu hnu heps
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (hpert J x)

/-- Existential `IsHSFrame` version of Nagy-type frame-operator perturbation stability. -/
theorem IsHSFrame.of_nagy_frame_perturbation
    (hG : IsHSFrame G)
    {lam mu nu eps : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hnu : 0 ≤ nu) (heps : 0 < eps)
    (hmax : max (lam + mu * eps) (nu + mu / (4 * eps)) < 1)
    (hpert : ∀ (J : Finset ι) (x : H),
      ‖∑ i ∈ J, ((G i).adjoint (G i x) - (Hfam i).adjoint (Hfam i x))‖ ^ 2 ≤
        lam * ‖∑ i ∈ J, (G i).adjoint (G i x)‖ ^ 2 +
          mu * ‖∑ i ∈ J, (G i).adjoint (G i x)‖ * ‖∑ i ∈ J, (Hfam i).adjoint (Hfam i x)‖ +
          nu * ‖∑ i ∈ J, (Hfam i).adjoint (Hfam i x)‖ ^ 2) :
    IsHSFrame Hfam :=
  let ⟨_, _, hAB⟩ := isHSFrame_iff.mp hG
  (hAB.of_nagy_frame_perturbation hlam hmu hnu heps hmax hpert).isHSFrame

/-- Standalone form of Nagy-type frame-operator perturbation stability for HS-frames. -/
theorem hsFrame_of_nagy_frame_perturbation
    (hG : IsHSFrame G)
    {lam mu nu eps : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hnu : 0 ≤ nu) (heps : 0 < eps)
    (hmax : max (lam + mu * eps) (nu + mu / (4 * eps)) < 1)
    (hpert : ∀ (J : Finset ι) (x : H),
      ‖∑ i ∈ J, ((G i).adjoint (G i x) - (Hfam i).adjoint (Hfam i x))‖ ^ 2 ≤
        lam * ‖∑ i ∈ J, (G i).adjoint (G i x)‖ ^ 2 +
          mu * ‖∑ i ∈ J, (G i).adjoint (G i x)‖ * ‖∑ i ∈ J, (Hfam i).adjoint (Hfam i x)‖ +
          nu * ‖∑ i ∈ J, (Hfam i).adjoint (Hfam i x)‖ ^ 2) :
    IsHSFrame Hfam :=
  hG.of_nagy_frame_perturbation hlam hmu hnu heps hmax hpert

end FrameOperatorStability

/-! ### Optimal parameter selection and simplified frame bounds -/

section OptimalNagyParameters

/-- The optimal balancing parameter
`ε = ((ν - λ) + √((ν - λ)^2 + μ^2)) / (2 * μ)` equalizing `λ + μ * ε` and `ν + μ / (4 * ε)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def nagyOptimalEps (lam mu nu : ℝ) : ℝ :=
  ((nu - lam) + Real.sqrt ((nu - lam) ^ 2 + mu ^ 2)) / (2 * mu)

/-- Definitional formula for `nagyOptimalEps`. -/
theorem nagyOptimalEps_def (lam mu nu : ℝ) :
    nagyOptimalEps lam mu nu =
      ((nu - lam) + Real.sqrt ((nu - lam) ^ 2 + mu ^ 2)) / (2 * mu) := rfl

/-- The unified Nagy contraction parameter
`c = √((λ + ν + √((ν - λ)^2 + μ^2)) / 2)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def nagyOptimalParam (lam mu nu : ℝ) : ℝ :=
  Real.sqrt ((lam + nu + Real.sqrt ((nu - lam) ^ 2 + mu ^ 2)) / 2)

/-- Definitional formula for `nagyOptimalParam`. -/
theorem nagyOptimalParam_def (lam mu nu : ℝ) :
    nagyOptimalParam lam mu nu =
      Real.sqrt ((lam + nu + Real.sqrt ((nu - lam) ^ 2 + mu ^ 2)) / 2) := rfl

/-- Nonnegativity of `nagyOptimalParam`. -/
theorem nagyOptimalParam_nonneg (lam mu nu : ℝ) :
    0 ≤ nagyOptimalParam lam mu nu :=
  Real.sqrt_nonneg _

/-- Positivity of `nagyOptimalEps` whenever `μ > 0`. -/
theorem nagyOptimalEps_pos {lam mu nu : ℝ} (hmu : 0 < mu) :
    0 < nagyOptimalEps lam mu nu := by
  rw [nagyOptimalEps_def]
  have habs : |nu - lam| < Real.sqrt ((nu - lam) ^ 2 + mu ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [sq_pos_of_pos hmu])
  have hneg : -(nu - lam) ≤ |nu - lam| := neg_le_abs _
  have hnum : 0 < (nu - lam) + Real.sqrt ((nu - lam) ^ 2 + mu ^ 2) := by linarith
  exact div_pos hnum (by linarith)

/-- Squared identity `(nagyOptimalParam lam mu nu) ^ 2 = (λ + ν + √((ν - λ)^2 + μ^2)) / 2`
for `λ, ν ≥ 0`. -/
theorem nagyOptimalParam_sq {lam mu nu : ℝ} (hlam : 0 ≤ lam) (hnu : 0 ≤ nu) :
    (nagyOptimalParam lam mu nu) ^ 2 =
      (lam + nu + Real.sqrt ((nu - lam) ^ 2 + mu ^ 2)) / 2 := by
  rw [nagyOptimalParam_def, Real.sq_sqrt]
  have hrt : 0 ≤ Real.sqrt ((nu - lam) ^ 2 + mu ^ 2) := Real.sqrt_nonneg _
  linarith

/-- First balancing identity `λ + μ * nagyOptimalEps lam mu nu = (nagyOptimalParam lam mu nu) ^ 2`
for `λ, ν ≥ 0` and `μ > 0`. -/
theorem lam_add_mu_mul_nagyOptimalEps {lam mu nu : ℝ}
    (hlam : 0 ≤ lam) (hnu : 0 ≤ nu) (hmu : 0 < mu) :
    lam + mu * nagyOptimalEps lam mu nu = (nagyOptimalParam lam mu nu) ^ 2 := by
  rw [nagyOptimalEps_def, nagyOptimalParam_sq hlam hnu]
  have hmu_ne : mu ≠ 0 := hmu.ne'
  field_simp [hmu_ne]
  ring

/-- Second balancing identity
`ν + μ / (4 * nagyOptimalEps lam mu nu) = (nagyOptimalParam lam mu nu) ^ 2`
for `λ, ν ≥ 0` and `μ > 0`. -/
theorem nu_add_mu_div_four_nagyOptimalEps {lam mu nu : ℝ}
    (hlam : 0 ≤ lam) (hnu : 0 ≤ nu) (hmu : 0 < mu) :
    nu + mu / (4 * nagyOptimalEps lam mu nu) = (nagyOptimalParam lam mu nu) ^ 2 := by
  rw [nagyOptimalParam_sq hlam hnu]
  have heps_pos : 0 < nagyOptimalEps lam mu nu := nagyOptimalEps_pos hmu
  rw [nagyOptimalEps_def] at heps_pos ⊢
  set R : ℝ := Real.sqrt ((nu - lam) ^ 2 + mu ^ 2)
  have hR_sq : R ^ 2 = (nu - lam) ^ 2 + mu ^ 2 := Real.sq_sqrt (by positivity)
  have hden_ne : 4 * (((nu - lam) + R) / (2 * mu)) ≠ 0 := mul_ne_zero (by norm_num) heps_pos.ne'
  have hsum_ne : (nu - lam) + R ≠ 0 := by
    have hmu2 : 0 < 2 * mu := by linarith
    have : 0 < (nu - lam) + R := (div_pos_iff_of_pos_right hmu2).mp heps_pos
    exact this.ne'
  field_simp [hden_ne, hsum_ne]
  linear_combination -4 * hR_sq

/-- Balancing equality
`max (λ + μ * nagyOptimalEps λ μ ν) (ν + μ / (4 * nagyOptimalEps λ μ ν)) =`
`(nagyOptimalParam λ μ ν) ^ 2` for `λ, ν ≥ 0` and `μ > 0`. -/
theorem max_lam_nu_nagyOptimalEps_eq {lam mu nu : ℝ}
    (hlam : 0 ≤ lam) (hnu : 0 ≤ nu) (hmu : 0 < mu) :
    max (lam + mu * nagyOptimalEps lam mu nu)
      (nu + mu / (4 * nagyOptimalEps lam mu nu)) = (nagyOptimalParam lam mu nu) ^ 2 := by
  rw [lam_add_mu_mul_nagyOptimalEps hlam hnu hmu,
    nu_add_mu_div_four_nagyOptimalEps hlam hnu hmu, max_self]

/-- Global optimality of `nagyOptimalEps`: for every `ε > 0`,
`(nagyOptimalParam λ μ ν) ^ 2 ≤ max (λ + μ * ε) (ν + μ / (4 * ε))` (`λ, ν ≥ 0`, `μ > 0`). -/
theorem nagyOptimalParam_sq_le_max {lam mu nu eps : ℝ}
    (hlam : 0 ≤ lam) (hnu : 0 ≤ nu) (hmu : 0 < mu) (heps : 0 < eps) :
    (nagyOptimalParam lam mu nu) ^ 2 ≤ max (lam + mu * eps) (nu + mu / (4 * eps)) := by
  rcases le_total (nagyOptimalEps lam mu nu) eps with hle | hle
  · have hmul : mu * nagyOptimalEps lam mu nu ≤ mu * eps :=
      mul_le_mul_of_nonneg_left hle hmu.le
    calc (nagyOptimalParam lam mu nu) ^ 2
        = lam + mu * nagyOptimalEps lam mu nu :=
          (lam_add_mu_mul_nagyOptimalEps hlam hnu hmu).symm
      _ ≤ lam + mu * eps := by linarith
      _ ≤ max (lam + mu * eps) (nu + mu / (4 * eps)) := le_max_left _ _
  · have hden_le : 4 * eps ≤ 4 * nagyOptimalEps lam mu nu := by linarith
    have hdiv_le : mu / (4 * nagyOptimalEps lam mu nu) ≤ mu / (4 * eps) :=
      div_le_div_of_nonneg_left hmu.le (by positivity) hden_le
    calc (nagyOptimalParam lam mu nu) ^ 2
        = nu + mu / (4 * nagyOptimalEps lam mu nu) :=
          (nu_add_mu_div_four_nagyOptimalEps hlam hnu hmu).symm
      _ ≤ nu + mu / (4 * eps) := by linarith
      _ ≤ max (lam + mu * eps) (nu + mu / (4 * eps)) := le_max_right _ _

/-- Sub-unit characterization `nagyOptimalParam lam mu nu < 1 ↔ μ^2 < 4 * (1 - λ) * (1 - ν)`
for `λ, ν < 1`. -/
theorem nagyOptimalParam_lt_one_iff {lam mu nu : ℝ}
    (hlam1 : lam < 1) (hnu1 : nu < 1) :
    nagyOptimalParam lam mu nu < 1 ↔ mu ^ 2 < 4 * (1 - lam) * (1 - nu) := by
  rw [nagyOptimalParam_def, Real.sqrt_lt' zero_lt_one]
  have h2 : 0 < 2 - (lam + nu) := by linarith
  have hiff1 : (lam + nu + Real.sqrt ((nu - lam) ^ 2 + mu ^ 2)) / 2 < 1 ^ 2 ↔
      Real.sqrt ((nu - lam) ^ 2 + mu ^ 2) < 2 - (lam + nu) := by
    constructor <;> intro h <;> linarith
  rw [hiff1, Real.sqrt_lt' h2]
  constructor <;> intro h <;> nlinarith

/-- Simplified frame bounds `A * ((1 - c) / (1 + c))` and `B * ((1 + c) / (1 - c))` with
`c = nagyOptimalParam lam mu nu` under the optimal Nagy parameter choice. -/
theorem IsHSFrameWithBounds.of_nagy_frame_perturbation_optimal
    {𝕜 H K ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
    {G Hfam : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K} {A B : ℝ}
    (hG : IsHSFrameWithBounds G A B)
    {lam mu nu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hnu : 0 ≤ nu)
    (hc : nagyOptimalParam lam mu nu < 1)
    (hpert : ∀ (J : Finset ι) (x : H),
      ‖∑ i ∈ J, ((G i).adjoint (G i x) - (Hfam i).adjoint (Hfam i x))‖ ^ 2 ≤
        lam * ‖∑ i ∈ J, (G i).adjoint (G i x)‖ ^ 2 +
          mu * ‖∑ i ∈ J, (G i).adjoint (G i x)‖ * ‖∑ i ∈ J, (Hfam i).adjoint (Hfam i x)‖ +
          nu * ‖∑ i ∈ J, (Hfam i).adjoint (Hfam i x)‖ ^ 2) :
    IsHSFrameWithBounds Hfam
      (A * ((1 - nagyOptimalParam lam mu nu) / (1 + nagyOptimalParam lam mu nu)))
      (B * ((1 + nagyOptimalParam lam mu nu) / (1 - nagyOptimalParam lam mu nu))) := by
  set c : ℝ := nagyOptimalParam lam mu nu
  have hc0 : 0 ≤ c := nagyOptimalParam_nonneg lam mu nu
  rcases eq_or_lt_of_le hmu with rfl | hmu_pos
  · refine InnerProductSpace.IsGFrameWithBounds.of_finset_frame_sub_le hG hc0 hc hc0 hc
      fun J x ↦ ?_
    have hcsq : c ^ 2 = max lam nu := by
      have hsq := nagyOptimalParam_sq (mu := 0) hlam hnu
      have habs : Real.sqrt ((nu - lam) ^ 2 + 0 ^ 2) = |nu - lam| := by
        simpa using Real.sqrt_sq_eq_abs (nu - lam)
      rw [habs] at hsq
      rcases le_total lam nu with hln | hnl
      · rw [abs_of_nonneg (sub_nonneg.mpr hln)] at hsq
        rw [max_eq_right hln]
        linarith
      · rw [abs_of_nonpos (sub_nonpos.mpr hnl)] at hsq
        rw [max_eq_left hnl]
        linarith
    have hlam_le : lam ≤ c ^ 2 := hcsq ▸ le_max_left lam nu
    have hnu_le : nu ≤ c ^ 2 := hcsq ▸ le_max_right lam nu
    set d : ℝ := ‖∑ i ∈ J, ((G i).adjoint (G i x) - (Hfam i).adjoint (Hfam i x))‖
    set a : ℝ := ‖∑ i ∈ J, (G i).adjoint (G i x)‖
    set b : ℝ := ‖∑ i ∈ J, (Hfam i).adjoint (Hfam i x)‖
    have ha0 : 0 ≤ a := norm_nonneg _
    have hb0 : 0 ≤ b := norm_nonneg _
    have hdsq : d ^ 2 ≤ (c * a + c * b) ^ 2 := by
      have hp := hpert J x
      have h1 : lam * a ^ 2 ≤ c ^ 2 * a ^ 2 :=
        mul_le_mul_of_nonneg_right hlam_le (sq_nonneg a)
      have h2 : nu * b ^ 2 ≤ c ^ 2 * b ^ 2 :=
        mul_le_mul_of_nonneg_right hnu_le (sq_nonneg b)
      have hcross : 0 ≤ 2 * (c * a) * (c * b) := by positivity
      nlinarith
    calc d = Real.sqrt (d ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((c * a + c * b) ^ 2) := Real.sqrt_le_sqrt hdsq
      _ = c * a + c * b := Real.sqrt_sq (by positivity)
  · set eps : ℝ := nagyOptimalEps lam mu nu
    have heps : 0 < eps := nagyOptimalEps_pos hmu_pos
    have h1 : lam + mu * eps = c ^ 2 := lam_add_mu_mul_nagyOptimalEps hlam hnu hmu_pos
    have h2 : nu + mu / (4 * eps) = c ^ 2 := nu_add_mu_div_four_nagyOptimalEps hlam hnu hmu_pos
    have hcsq_lt : c ^ 2 < 1 := by nlinarith
    have hmax : max (lam + mu * eps) (nu + mu / (4 * eps)) < 1 := by
      rw [h1, h2, max_self]; exact hcsq_lt
    have hres := hG.of_nagy_frame_perturbation hlam hmu_pos.le hnu heps hmax hpert
    have hsqrt1 : Real.sqrt (lam + mu * eps) = c := by rw [h1, Real.sqrt_sq hc0]
    have hsqrt2 : Real.sqrt (nu + mu / (4 * eps)) = c := by rw [h2, Real.sqrt_sq hc0]
    simpa only [hsqrt1, hsqrt2] using hres

/-- As `c → 0`, the simplified lower frame bound `A * ((1 - c) / (1 + c))` converges to `A`. -/
theorem tendsto_nagy_optimal_lower_bound (A : ℝ) :
    Tendsto (fun c : ℝ ↦ A * ((1 - c) / (1 + c))) (𝓝 0) (𝓝 A) := by
  have hcont : ContinuousAt (fun c : ℝ ↦ A * ((1 - c) / (1 + c))) 0 := by
    fun_prop (disch := norm_num)
  simpa using hcont.tendsto

/-- As `c → 0`, the simplified upper frame bound `B * ((1 + c) / (1 - c))` converges to `B`. -/
theorem tendsto_nagy_optimal_upper_bound (B : ℝ) :
    Tendsto (fun c : ℝ ↦ B * ((1 + c) / (1 - c))) (𝓝 0) (𝓝 B) := by
  have hcont : ContinuousAt (fun c : ℝ ↦ B * ((1 + c) / (1 - c))) 0 := by
    fun_prop (disch := norm_num)
  simpa using hcont.tendsto

end OptimalNagyParameters

/-! ### Nagy-type stability for pre-frame operator perturbations -/

section PreFrameOperatorStability

variable {𝕜 H K ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace 𝕜 K] [CompleteSpace K]
  {G Hfam : ι → H →L[𝕜] TauCeti.HilbertSchmidtOp 𝕜 K K} {A B : ℝ}

/-- Nagy-type stability under quadratic perturbations of finite pre-frame-operator sums: if `G`
is an `(A, B)`-HS-frame and `Hfam` satisfies the mixed quadratic synthesis perturbation bound
with `λ, μ, ν ≥ 0` and `max (λ + μ * ε) (ν + μ / (4 * ε)) < 1` for some `ε > 0`, then `Hfam` is
an HS-frame with lower bound `A * ((1 - √(λ + μ * ε)) / (1 + √(ν + μ / (4 * ε)))) ^ 2` and upper
bound `B * ((1 + √(λ + μ * ε)) / (1 - √(ν + μ / (4 * ε)))) ^ 2`. -/
theorem IsHSFrameWithBounds.of_nagy_preframe_perturbation
    (hG : IsHSFrameWithBounds G A B)
    {lam mu nu eps : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hnu : 0 ≤ nu) (heps : 0 < eps)
    (hmax : max (lam + mu * eps) (nu + mu / (4 * eps)) < 1)
    (hpert : ∀ (J : Finset ι) (C : ι → TauCeti.HilbertSchmidtOp 𝕜 K K),
      ‖∑ i ∈ J, ((G i).adjoint (C i) - (Hfam i).adjoint (C i))‖ ^ 2 ≤
        lam * ‖∑ i ∈ J, (G i).adjoint (C i)‖ ^ 2 +
          mu * ‖∑ i ∈ J, (G i).adjoint (C i)‖ * ‖∑ i ∈ J, (Hfam i).adjoint (C i)‖ +
          nu * ‖∑ i ∈ J, (Hfam i).adjoint (C i)‖ ^ 2) :
    IsHSFrameWithBounds Hfam
      (A * ((1 - Real.sqrt (lam + mu * eps)) / (1 + Real.sqrt (nu + mu / (4 * eps)))) ^ 2)
      (B * ((1 + Real.sqrt (lam + mu * eps)) / (1 - Real.sqrt (nu + mu / (4 * eps)))) ^ 2) := by
  refine InnerProductSpace.IsGFrameWithBounds.of_finset_synthesis_sub_le hG
    (Real.sqrt_nonneg _) (sqrt_add_mul_lt_one hmax)
    (Real.sqrt_nonneg _) (sqrt_add_div_lt_one hmax) fun J C ↦ ?_
  exact norm_le_sqrt_mul_add_sqrt_mul_of_sq_le hlam hmu hnu heps
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (hpert J C)

/-- Existential `IsHSFrame` version of Nagy-type pre-frame-operator perturbation stability. -/
theorem IsHSFrame.of_nagy_preframe_perturbation
    (hG : IsHSFrame G)
    {lam mu nu eps : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hnu : 0 ≤ nu) (heps : 0 < eps)
    (hmax : max (lam + mu * eps) (nu + mu / (4 * eps)) < 1)
    (hpert : ∀ (J : Finset ι) (C : ι → TauCeti.HilbertSchmidtOp 𝕜 K K),
      ‖∑ i ∈ J, ((G i).adjoint (C i) - (Hfam i).adjoint (C i))‖ ^ 2 ≤
        lam * ‖∑ i ∈ J, (G i).adjoint (C i)‖ ^ 2 +
          mu * ‖∑ i ∈ J, (G i).adjoint (C i)‖ * ‖∑ i ∈ J, (Hfam i).adjoint (C i)‖ +
          nu * ‖∑ i ∈ J, (Hfam i).adjoint (C i)‖ ^ 2) :
    IsHSFrame Hfam :=
  let ⟨_, _, hAB⟩ := isHSFrame_iff.mp hG
  (hAB.of_nagy_preframe_perturbation hlam hmu hnu heps hmax hpert).isHSFrame

/-- Standalone form of Nagy-type pre-frame-operator perturbation stability for HS-frames. -/
theorem hsFrame_of_nagy_preframe_perturbation
    (hG : IsHSFrame G)
    {lam mu nu eps : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hnu : 0 ≤ nu) (heps : 0 < eps)
    (hmax : max (lam + mu * eps) (nu + mu / (4 * eps)) < 1)
    (hpert : ∀ (J : Finset ι) (C : ι → TauCeti.HilbertSchmidtOp 𝕜 K K),
      ‖∑ i ∈ J, ((G i).adjoint (C i) - (Hfam i).adjoint (C i))‖ ^ 2 ≤
        lam * ‖∑ i ∈ J, (G i).adjoint (C i)‖ ^ 2 +
          mu * ‖∑ i ∈ J, (G i).adjoint (C i)‖ * ‖∑ i ∈ J, (Hfam i).adjoint (C i)‖ +
          nu * ‖∑ i ∈ J, (Hfam i).adjoint (C i)‖ ^ 2) :
    IsHSFrame Hfam :=
  hG.of_nagy_preframe_perturbation hlam hmu hnu heps hmax hpert

/-- Simplified squared frame bounds `A * ((1 - c) / (1 + c)) ^ 2` and
`B * ((1 + c) / (1 - c)) ^ 2` with `c = nagyOptimalParam lam mu nu` for pre-frame
perturbations. -/
theorem IsHSFrameWithBounds.of_nagy_preframe_perturbation_optimal
    (hG : IsHSFrameWithBounds G A B)
    {lam mu nu : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hnu : 0 ≤ nu)
    (hc : nagyOptimalParam lam mu nu < 1)
    (hpert : ∀ (J : Finset ι) (C : ι → TauCeti.HilbertSchmidtOp 𝕜 K K),
      ‖∑ i ∈ J, ((G i).adjoint (C i) - (Hfam i).adjoint (C i))‖ ^ 2 ≤
        lam * ‖∑ i ∈ J, (G i).adjoint (C i)‖ ^ 2 +
          mu * ‖∑ i ∈ J, (G i).adjoint (C i)‖ * ‖∑ i ∈ J, (Hfam i).adjoint (C i)‖ +
          nu * ‖∑ i ∈ J, (Hfam i).adjoint (C i)‖ ^ 2) :
    IsHSFrameWithBounds Hfam
      (A * ((1 - nagyOptimalParam lam mu nu) / (1 + nagyOptimalParam lam mu nu)) ^ 2)
      (B * ((1 + nagyOptimalParam lam mu nu) / (1 - nagyOptimalParam lam mu nu)) ^ 2) := by
  set c : ℝ := nagyOptimalParam lam mu nu
  have hc0 : 0 ≤ c := nagyOptimalParam_nonneg lam mu nu
  rcases eq_or_lt_of_le hmu with rfl | hmu_pos
  · refine InnerProductSpace.IsGFrameWithBounds.of_finset_synthesis_sub_le hG hc0 hc hc0 hc
      fun J C ↦ ?_
    have hcsq : c ^ 2 = max lam nu := by
      have hsq := nagyOptimalParam_sq (mu := 0) hlam hnu
      have habs : Real.sqrt ((nu - lam) ^ 2 + 0 ^ 2) = |nu - lam| := by
        simpa using Real.sqrt_sq_eq_abs (nu - lam)
      rw [habs] at hsq
      rcases le_total lam nu with hln | hnl
      · rw [abs_of_nonneg (sub_nonneg.mpr hln)] at hsq
        rw [max_eq_right hln]
        linarith
      · rw [abs_of_nonpos (sub_nonpos.mpr hnl)] at hsq
        rw [max_eq_left hnl]
        linarith
    have hlam_le : lam ≤ c ^ 2 := hcsq ▸ le_max_left lam nu
    have hnu_le : nu ≤ c ^ 2 := hcsq ▸ le_max_right lam nu
    set d : ℝ := ‖∑ i ∈ J, ((G i).adjoint (C i) - (Hfam i).adjoint (C i))‖
    set a : ℝ := ‖∑ i ∈ J, (G i).adjoint (C i)‖
    set b : ℝ := ‖∑ i ∈ J, (Hfam i).adjoint (C i)‖
    have ha0 : 0 ≤ a := norm_nonneg _
    have hb0 : 0 ≤ b := norm_nonneg _
    have hdsq : d ^ 2 ≤ (c * a + c * b) ^ 2 := by
      have hp := hpert J C
      have h1 : lam * a ^ 2 ≤ c ^ 2 * a ^ 2 :=
        mul_le_mul_of_nonneg_right hlam_le (sq_nonneg a)
      have h2 : nu * b ^ 2 ≤ c ^ 2 * b ^ 2 :=
        mul_le_mul_of_nonneg_right hnu_le (sq_nonneg b)
      have hcross : 0 ≤ 2 * (c * a) * (c * b) := by positivity
      nlinarith
    calc d = Real.sqrt (d ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((c * a + c * b) ^ 2) := Real.sqrt_le_sqrt hdsq
      _ = c * a + c * b := Real.sqrt_sq (by positivity)
  · set eps : ℝ := nagyOptimalEps lam mu nu
    have heps : 0 < eps := nagyOptimalEps_pos hmu_pos
    have h1 : lam + mu * eps = c ^ 2 := lam_add_mu_mul_nagyOptimalEps hlam hnu hmu_pos
    have h2 : nu + mu / (4 * eps) = c ^ 2 := nu_add_mu_div_four_nagyOptimalEps hlam hnu hmu_pos
    have hcsq_lt : c ^ 2 < 1 := by nlinarith
    have hmax : max (lam + mu * eps) (nu + mu / (4 * eps)) < 1 := by
      rw [h1, h2, max_self]; exact hcsq_lt
    have hres := hG.of_nagy_preframe_perturbation hlam hmu_pos.le hnu heps hmax hpert
    have hsqrt1 : Real.sqrt (lam + mu * eps) = c := by rw [h1, Real.sqrt_sq hc0]
    have hsqrt2 : Real.sqrt (nu + mu / (4 * eps)) = c := by rw [h2, Real.sqrt_sq hc0]
    simpa only [hsqrt1, hsqrt2] using hres

/-- As `c → 0`, the simplified pre-frame lower bound `A * ((1 - c) / (1 + c)) ^ 2` converges
to `A`. -/
theorem tendsto_nagy_optimal_preframe_lower_bound (A : ℝ) :
    Tendsto (fun c : ℝ ↦ A * ((1 - c) / (1 + c)) ^ 2) (𝓝 0) (𝓝 A) := by
  have hcont : ContinuousAt (fun c : ℝ ↦ A * ((1 - c) / (1 + c)) ^ 2) 0 := by
    fun_prop (disch := norm_num)
  simpa using hcont.tendsto

/-- As `c → 0`, the simplified pre-frame upper bound `B * ((1 + c) / (1 - c)) ^ 2` converges
to `B`. -/
theorem tendsto_nagy_optimal_preframe_upper_bound (B : ℝ) :
    Tendsto (fun c : ℝ ↦ B * ((1 + c) / (1 - c)) ^ 2) (𝓝 0) (𝓝 B) := by
  have hcont : ContinuousAt (fun c : ℝ ↦ B * ((1 + c) / (1 - c)) ^ 2) 0 := by
    fun_prop (disch := norm_num)
  simpa using hcont.tendsto

end PreFrameOperatorStability

end Papers.arxiv_2609_22528
