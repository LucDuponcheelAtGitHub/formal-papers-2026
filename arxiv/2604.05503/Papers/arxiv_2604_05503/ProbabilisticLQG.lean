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
public import PaperLib.Probability.SpinGlassConformalKPZ.SchrammLoewnerSmirnov

/-! # Probabilistic $\mathrm{CLE}_\kappa$ and Liouville Quantum Gravity Approach

This module formalizes the probabilistic $\mathrm{CLE}_\kappa$ / Liouville quantum gravity (LQG)
and conformal welding equations for critical $O(n)$ loop models:

1. **$\mathrm{CLE}_\kappa$ parameter correspondence and Liouville central charge balance**:
   - `cleKappa` ($\kappa = 4\beta^{-2}$) and `cleKappaReal` ($\kappa = 4 / \beta^2$), proving the
     interval equivalence `cleKappaReal_mem_Ioo_iff` ($\kappa \in (8/3, 8) \iff \beta^2 \in
     (1/2, 3/2)$) and the critical triangular percolation identification
     `percolation_cleKappaReal_and_fugacity` ($\kappa = 6$, $n = 1$ at $\beta^2 = 2/3$).
   - `liouvilleCentralCharge` ($c_{\mathrm{L}} = 1 + 6(b + b^{-1})^2$) and
     `liouville_plus_loop_centralCharge_eq_26` ($c_{\mathrm{L}} + c_\beta = 26 \iff
     b^2 \in \{\beta^2, \beta^{-2}\}$), with dilute ($b = \beta^{-1} = \sqrt{\kappa}/2 \in (0, 1)$)
     and dense ($b = \beta = 2/\sqrt{\kappa} \in (0, 1)$) specializations.
2. **Beffara Hausdorff dimension, KPZ relation, and erratum counterexample**:
   - `liouvilleScalingDim` ($d_{\mathrm{L}}(\alpha) = \frac{\alpha}{2}(Q - \frac{\alpha}{2})$).
   - `two_sub_two_mul_conformalDim_twoLeg_eq_beffaraDimension` linking $2 - 2\Delta_{(1,0)}$ to
     `ProbabilityTheory.beffaraDimension κ`, quadratic KPZ root equivalence
     `kpz_twoLeg_quadratic_iff` ($\alpha = b$ or $\alpha = 2Q - b$), and the compiling
     counterexample `kpz_unscaled_conformalDim_counterexample` at $\kappa = 3$.
3. **DOZZ $\Upsilon_b$ function and LQG welding double-gamma structure**:
   - `upsilonB` ($\Upsilon_b(z) = (\Gamma_b(z)\Gamma_b(Q - z))^{-1}$) with $b \leftrightarrow
     b^{-1}$ duality `upsilonB_inv`, reflection `upsilonB_refl`, and `dozzThreePointCore`.
   - Exact Barnes double-gamma expansion `dozzThreePointCore_self_eq` at
     $\alpha_1 = \alpha_2 = \alpha_3 = b$, `structureConstant_twoLeg_eq_doubleGamma_inv` for
     $C_{(1,0)(1,0)(1,0)}$ at $b = \beta^{-1}$, and complete LQG conformal welding cancellation
     `dozzThreePointCore_mul_structureConstant_twoLeg`.

## Source correspondence

* `main-text.tex` (`arXiv:2604.05503v1`), Section
  *The probabilistic method* (`\label{weld}`, lines 538–580).

## Formalization Notes

* In `main-text.tex` (lines 572–576), the KPZ relation for the bulk two-leg watermelon operator
  $V_{(1,0)}$ is printed as $2 d_{\mathrm{L}}(\alpha) + \Delta_{(1,0)} = 2$ with
  $2 - \Delta_{(1,0)} = 1 + \kappa/8$, omitting the factor of $2$ multiplying the chiral
  conformal dimension $\Delta_{(1,0)}$ in the total scaling dimension
  $\Delta_{(1,0)} + \bar\Delta_{(1,0)} = 2\Delta_{(1,0)}$. Theorem
  `kpz_unscaled_conformalDim_counterexample` exhibits the discrepancy at $\kappa = 3$, and
  `two_sub_two_mul_conformalDim_twoLeg_eq_beffaraDimension` establishes the corrected identity
  $2 - 2\Delta_{(1,0)} = d_{\mathrm{SLE}}(\kappa)$.
-/

@[expose] public section

noncomputable section

open Complex Real Set

namespace Papers.arxiv_2604_05503

/-! ### 1. $\mathrm{CLE}_\kappa$ Correspondence and Bosonic String Central Charge Balance -/

section CLEAndCentralCharge

/-- The $\mathrm{CLE}_\kappa$ / $\mathrm{SLE}_\kappa$ diffusivity parameter $\kappa = 4\beta^{-2}$
associated with the critical loop model coupling $\beta \in \mathbb{C} \setminus \{0\}$. -/
def cleKappa (β : ℂ) : ℂ :=
  4 * (β ^ 2)⁻¹

theorem cleKappa_def (β : ℂ) :
    cleKappa β = 4 * (β ^ 2)⁻¹ := rfl

/-- Fundamental relation $\kappa \beta^2 = 4$ for $\beta \neq 0$. -/
theorem cleKappa_mul_sq {β : ℂ} (hβ : β ≠ 0) :
    cleKappa β * β ^ 2 = 4 := by
  rw [cleKappa_def, mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hβ), mul_one]

/-- Dual coupling inversion $\kappa(\beta^{-1}) = 4\beta^2$. -/
theorem cleKappa_inv (β : ℂ) :
    cleKappa β⁻¹ = 4 * β ^ 2 := by
  rw [cleKappa_def, inv_pow, inv_inv]

/-- Real $\mathrm{CLE}_\kappa$ diffusivity parameter $\kappa(\beta^2) = 4 / \beta^2$ for
$\beta^2 > 0$. -/
def cleKappaReal (βSq : ℝ) : ℝ :=
  4 / βSq

theorem cleKappaReal_def (βSq : ℝ) :
    cleKappaReal βSq = 4 / βSq := rfl

theorem cleKappa_ofReal (β : ℝ) :
    cleKappa (β : ℂ) = (cleKappaReal (β ^ 2) : ℂ) := by
  rw [cleKappa_def, cleKappaReal_def, div_eq_mul_inv]
  push_cast
  rfl

theorem cleKappaReal_pos {βSq : ℝ} (hβ : 0 < βSq) :
    0 < cleKappaReal βSq := by
  rw [cleKappaReal_def]
  positivity

@[simp, grind =]
theorem cleKappaReal_inv_two : cleKappaReal 2⁻¹ = 8 := by
  rw [cleKappaReal_def]; norm_num

theorem cleKappaReal_half : cleKappaReal (1 / 2) = 8 := by
  rw [cleKappaReal_def]; norm_num

@[simp, grind =]
theorem cleKappaReal_one : cleKappaReal 1 = 4 := by
  rw [cleKappaReal_def]; norm_num

@[simp, grind =]
theorem cleKappaReal_three_halves : cleKappaReal (3 / 2) = 8 / 3 := by
  rw [cleKappaReal_def]; norm_num

@[simp, grind =]
theorem cleKappaReal_two_thirds : cleKappaReal (2 / 3) = 6 := by
  rw [cleKappaReal_def]; norm_num

@[simp, grind =]
theorem cleKappaReal_four_thirds : cleKappaReal (4 / 3) = 3 := by
  rw [cleKappaReal_def]; norm_num

/-- The $\mathrm{CLE}_\kappa$ existence window $\kappa \in (8/3, 8)$ corresponds bijectively
under $\kappa = 4 / \beta^2$ to the critical loop coupling interval $\beta^2 \in (1/2, 3/2)$. -/
theorem cleKappaReal_mem_Ioo_iff {βSq : ℝ} (hβ : 0 < βSq) :
    cleKappaReal βSq ∈ Set.Ioo (8 / 3) 8 ↔ βSq ∈ Set.Ioo (1 / 2) (3 / 2) := by
  rw [cleKappaReal_def, Set.mem_Ioo, Set.mem_Ioo, lt_div_iff₀ hβ, div_lt_iff₀ hβ]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- Closed interval correspondence: $\kappa \in [8/3, 8] \iff \beta^2 \in [1/2, 3/2]$. -/
theorem cleKappaReal_mem_Icc_iff {βSq : ℝ} (hβ : 0 < βSq) :
    cleKappaReal βSq ∈ Set.Icc (8 / 3) 8 ↔ IsCriticalLoopCoupling βSq := by
  rw [cleKappaReal_def, isCriticalLoopCoupling_iff, Set.mem_Icc, le_div_iff₀ hβ, div_le_iff₀ hβ]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- Dense phase correspondence: $\kappa \in [4, 8] \iff \beta^2 \in [1/2, 1]$. -/
theorem cleKappaReal_dense_iff {βSq : ℝ} (hβ : 0 < βSq) :
    cleKappaReal βSq ∈ Set.Icc 4 8 ↔ IsDensePhase βSq := by
  rw [cleKappaReal_def, Set.mem_Icc, le_div_iff₀ hβ, div_le_iff₀ hβ]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- Dilute phase correspondence: $\kappa \in [8/3, 4] \iff \beta^2 \in [1, 3/2]$. -/
theorem cleKappaReal_dilute_iff {βSq : ℝ} (hβ : 0 < βSq) :
    cleKappaReal βSq ∈ Set.Icc (8 / 3) 4 ↔ IsDilutePhase βSq := by
  rw [cleKappaReal_def, Set.mem_Icc, le_div_iff₀ hβ, div_le_iff₀ hβ]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- Critical triangular site percolation ($\beta^2 = 2/3$) corresponds to $\mathrm{CLE}_6$
($\kappa = 6$) with unit loop fugacity $n = 1$. -/
theorem percolation_cleKappaReal_and_fugacity :
    cleKappaReal (2 / 3) = 6 ∧ loopFugacityReal (2 / 3) = 1 :=
  ⟨cleKappaReal_two_thirds, loopFugacityReal_two_thirds⟩

/-- Liouville CFT central charge $c_{\mathrm{L}}(b) = 1 + 6(b + b^{-1})^2$ with background
charge $Q = b + b^{-1}$. -/
def liouvilleCentralCharge (b : ℂ) : ℂ :=
  1 + 6 * (b + b⁻¹) ^ 2

theorem liouvilleCentralCharge_def (b : ℂ) :
    liouvilleCentralCharge b = 1 + 6 * (b + b⁻¹) ^ 2 := rfl

@[simp, grind =]
theorem liouvilleCentralCharge_inv (b : ℂ) :
    liouvilleCentralCharge b⁻¹ = liouvilleCentralCharge b := by
  simp only [liouvilleCentralCharge_def, inv_inv]
  ring

/-- Real Liouville CFT central charge $c_{\mathrm{L}}(b) = 1 + 6(b + b^{-1})^2$. -/
def liouvilleCentralChargeReal (b : ℝ) : ℝ :=
  1 + 6 * (b + b⁻¹) ^ 2

theorem liouvilleCentralChargeReal_def (b : ℝ) :
    liouvilleCentralChargeReal b = 1 + 6 * (b + b⁻¹) ^ 2 := rfl

@[simp, grind =]
theorem liouvilleCentralChargeReal_inv (b : ℝ) :
    liouvilleCentralChargeReal b⁻¹ = liouvilleCentralChargeReal b := by
  simp only [liouvilleCentralChargeReal_def, inv_inv]
  ring

/-- Critical bosonic string central charge balance $c_{\mathrm{L}}(b) + c_\beta = 26$ holds for
nonzero $b, \beta \in \mathbb{C}$ if and only if $b^2 = \beta^2$ or $b^2 = \beta^{-2}$. -/
theorem liouville_plus_loop_centralCharge_eq_26 {b β : ℂ} (hb : b ≠ 0) (hβ : β ≠ 0) :
    liouvilleCentralCharge b + centralCharge β = 26 ↔
      b ^ 2 = β ^ 2 ∨ b ^ 2 = (β ^ 2)⁻¹ := by
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
  have hβ2 : β ^ 2 ≠ 0 := pow_ne_zero 2 hβ
  have hpoly : liouvilleCentralCharge b + centralCharge β - 26 =
      6 * (b ^ 2 - β ^ 2) * (b ^ 2 * β ^ 2 - 1) / (b ^ 2 * β ^ 2) := by
    rw [liouvilleCentralCharge_def, centralCharge_def]
    field_simp [hb, hβ, hb2, hβ2]
    ring
  rw [← sub_eq_zero, hpoly, div_eq_zero_iff]
  have hden : b ^ 2 * β ^ 2 ≠ 0 := mul_ne_zero hb2 hβ2
  constructor
  · intro h
    rcases h with hnum | hzero
    · rcases mul_eq_zero.mp hnum with h1 | h2
      · rcases mul_eq_zero.mp h1 with h6 | hdiff
        · norm_num at h6
        · exact Or.inl (sub_eq_zero.mp hdiff)
      · exact Or.inr (eq_inv_of_mul_eq_one_left (sub_eq_zero.mp h2))
    · exact absurd hzero hden
  · intro h
    left
    rcases h with h1 | h2
    · simp [h1]
    · simp [h2, inv_mul_cancel₀ hβ2]

/-- Real critical central charge balance $c_{\mathrm{L}}(b) + c(\beta^2) = 26$ for nonzero real
$b, \beta^2$. -/
theorem liouville_plus_loop_centralChargeReal_eq_26 {b βSq : ℝ} (hb : b ≠ 0) (hβ : βSq ≠ 0) :
    liouvilleCentralChargeReal b + centralChargeReal βSq = 26 ↔
      b ^ 2 = βSq ∨ b ^ 2 = βSq⁻¹ := by
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
  have hpoly : liouvilleCentralChargeReal b + centralChargeReal βSq - 26 =
      6 * (b ^ 2 - βSq) * (b ^ 2 * βSq - 1) / (b ^ 2 * βSq) := by
    rw [liouvilleCentralChargeReal_def, centralChargeReal_def]
    field_simp [hb, hβ, hb2]
    ring
  rw [← sub_eq_zero, hpoly, div_eq_zero_iff]
  have hden : b ^ 2 * βSq ≠ 0 := mul_ne_zero hb2 hβ
  constructor
  · intro h
    rcases h with hnum | hzero
    · rcases mul_eq_zero.mp hnum with h1 | h2
      · rcases mul_eq_zero.mp h1 with h6 | hdiff
        · norm_num at h6
        · exact Or.inl (sub_eq_zero.mp hdiff)
      · exact Or.inr (eq_inv_of_mul_eq_one_left (sub_eq_zero.mp h2))
    · exact absurd hzero hden
  · intro h
    left
    rcases h with h1 | h2
    · simp [h1]
    · simp [h2, inv_mul_cancel₀ hβ]

/-- Dilute phase ($\beta^2 \in (1, 3/2)$) LQG coupling: setting $b = \sqrt{\kappa}/2 = \beta^{-1}$
gives $b \in (0, 1)$, $b^2 = (\beta^2)^{-1}$, and $c_{\mathrm{L}}(b) + c(\beta^2) = 26$. -/
theorem dilute_lqg_coupling_spec {βSq : ℝ} (hβ : βSq ∈ Ioo 1 (3 / 2)) :
    let κ := cleKappaReal βSq
    let b := Real.sqrt κ / 2
    b ∈ Ioo 0 1 ∧ b ^ 2 = βSq⁻¹ ∧
      liouvilleCentralChargeReal b + centralChargeReal βSq = 26 := by
  rcases hβ with ⟨hlo, hhi⟩
  have hβpos : 0 < βSq := by linarith
  have hκpos : 0 < cleKappaReal βSq := cleKappaReal_pos hβpos
  have hκlt4 : cleKappaReal βSq < 4 := by
    rw [cleKappaReal_def, div_lt_iff₀ hβpos]
    linarith
  have hbsq : (Real.sqrt (cleKappaReal βSq) / 2) ^ 2 = βSq⁻¹ := by
    rw [div_pow, Real.sq_sqrt hκpos.le, cleKappaReal_def]
    ring
  have hbpos : 0 < Real.sqrt (cleKappaReal βSq) / 2 := by positivity
  have hblt1 : Real.sqrt (cleKappaReal βSq) / 2 < 1 := by
    have hsqrt : Real.sqrt (cleKappaReal βSq) < 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt hκpos.le hκlt4
    linarith
  refine ⟨⟨hbpos, hblt1⟩, hbsq, ?_⟩
  exact (liouville_plus_loop_centralChargeReal_eq_26 hbpos.ne' hβpos.ne').mpr (Or.inr hbsq)

/-- Dense phase ($\beta^2 \in (1/2, 1)$) LQG coupling: setting $b = 2 / \sqrt{\kappa} = \beta$
gives $b \in (0, 1)$, $b^2 = \beta^2$, and $c_{\mathrm{L}}(b) + c(\beta^2) = 26$. -/
theorem dense_lqg_coupling_spec {βSq : ℝ} (hβ : βSq ∈ Ioo (1 / 2) 1) :
    let κ := cleKappaReal βSq
    let b := 2 / Real.sqrt κ
    b ∈ Ioo 0 1 ∧ b ^ 2 = βSq ∧
      liouvilleCentralChargeReal b + centralChargeReal βSq = 26 := by
  rcases hβ with ⟨hlo, hhi⟩
  have hβpos : 0 < βSq := by linarith
  have hκpos : 0 < cleKappaReal βSq := cleKappaReal_pos hβpos
  have h4ltκ : 4 < cleKappaReal βSq := by
    rw [cleKappaReal_def, lt_div_iff₀ hβpos]
    linarith
  have hsqrt_pos : 0 < Real.sqrt (cleKappaReal βSq) := Real.sqrt_pos.mpr hκpos
  have hbsq : (2 / Real.sqrt (cleKappaReal βSq)) ^ 2 = βSq := by
    rw [div_pow, Real.sq_sqrt hκpos.le, cleKappaReal_def, div_div_eq_mul_div]
    field_simp
    norm_num
  have hbpos : 0 < 2 / Real.sqrt (cleKappaReal βSq) := by positivity
  have hblt1 : 2 / Real.sqrt (cleKappaReal βSq) < 1 := by
    rw [div_lt_one hsqrt_pos, show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) h4ltκ
  refine ⟨⟨hbpos, hblt1⟩, hbsq, ?_⟩
  exact (liouville_plus_loop_centralChargeReal_eq_26 hbpos.ne' hβpos.ne').mpr (Or.inl hbsq)

end CLEAndCentralCharge

/-! ### 2. Beffara Dimension, KPZ Relation, and Erratum Counterexample -/

section BeffaraAndKPZ

/-- Liouville CFT holomorphic scaling dimension $d_{\mathrm{L}}(\alpha) =
\frac{\alpha}{2}(Q - \frac{\alpha}{2})$ of an exponential vertex insertion $e^{\alpha \phi}$
with background charge $Q = b + b^{-1}$. -/
def liouvilleScalingDim (b α : ℂ) : ℂ :=
  (α / 2) * ((b + b⁻¹) - α / 2)

theorem liouvilleScalingDim_def (b α : ℂ) :
    liouvilleScalingDim b α = (α / 2) * ((b + b⁻¹) - α / 2) := rfl

@[simp, grind =]
theorem liouvilleScalingDim_inv (b α : ℂ) :
    liouvilleScalingDim b⁻¹ α = liouvilleScalingDim b α := by
  simp only [liouvilleScalingDim_def, inv_inv]
  ring

/-- At the boundary/bulk cosmological insertion $\alpha = b$, the Liouville scaling dimension
evaluates to $d_{\mathrm{L}}(b) = \frac{1}{2} + \frac{1}{4}b^2$ for $b \neq 0$. -/
theorem liouvilleScalingDim_self {b : ℂ} (hb : b ≠ 0) :
    liouvilleScalingDim b b = 1 / 2 + b ^ 2 / 4 := by
  rw [liouvilleScalingDim_def]
  have hbinv : b * b⁻¹ = 1 := mul_inv_cancel₀ hb
  calc
    (b / 2) * (b + b⁻¹ - b / 2) = b ^ 2 / 4 + (b * b⁻¹) / 2 := by ring
    _ = 1 / 2 + b ^ 2 / 4 := by rw [hbinv]; ring

/-- Under $\kappa = 4 / \beta^2 \in (0, 8]$, the total two-leg watermelon scaling dimension
$2\Delta_{(1,0)} = \Delta_{(1,0)} + \bar\Delta_{(1,0)}$ satisfies
$2 - 2\Delta_{(1,0)} = 1 + \kappa / 8 = d_{\mathrm{SLE}}(\kappa)$, matching Beffara's
Hausdorff dimension formula `ProbabilityTheory.beffaraDimension κ`. -/
theorem two_sub_two_mul_conformalDim_twoLeg_eq_beffaraDimension {κ : ℝ}
    (hκ0 : 0 < κ) (hκ8 : κ ≤ 8) (β : ℂ) (hβ : β ^ 2 = 4 / (κ : ℂ)) :
    2 - 2 * conformalDim β twoLegWatermelon = (ProbabilityTheory.beffaraDimension κ : ℂ) := by
  have hκc : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ0.ne'
  have hβ2 : β ^ 2 ≠ 0 := by
    rw [hβ]
    exact div_ne_zero (by norm_num) hκc
  have hβ0 : β ≠ 0 := by
    intro h0
    simp [h0] at hβ2
  have hbef : ProbabilityTheory.beffaraDimension κ = 1 + κ / 8 := by
    rw [ProbabilityTheory.beffaraDimension_def]
    exact min_eq_left (by linarith)
  rw [conformalDim_twoLegWatermelon hβ0, hβ, hbef]
  push_cast
  field_simp [hκc]
  ring

/-- Quadratic KPZ equation $d_{\mathrm{L}}(\alpha) + (\frac{1}{2} - \frac{1}{4}b^2) = 1$
(i.e. $2 d_{\mathrm{L}}(\alpha) + 2\Delta_{(1,0)} = 2$ for $b = \beta^{-1}$): for $b \neq 0$,
the two solutions are $\alpha = b$ and its reflection dual $\alpha = 2Q - b$. -/
theorem kpz_twoLeg_quadratic_iff {b α : ℂ} (hb : b ≠ 0) :
    liouvilleScalingDim b α + (1 / 2 - b ^ 2 / 4) = 1 ↔
      α = b ∨ α = 2 * (b + b⁻¹) - b := by
  have hfac : liouvilleScalingDim b α + (1 / 2 - b ^ 2 / 4) - 1 =
      -(1 / 4 : ℂ) * (α - b) * (α - (2 * (b + b⁻¹) - b)) := by
    rw [liouvilleScalingDim_def]
    field_simp [hb]
    ring
  rw [← sub_eq_zero, hfac]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h1 | h2
    · rcases mul_eq_zero.mp h1 with hc | hdiff
      · norm_num at hc
      · exact Or.inl (sub_eq_zero.mp hdiff)
    · exact Or.inr (sub_eq_zero.mp h2)
  · intro h
    rcases h with h1 | h2
    · simp [h1]
    · simp [h2]

/-- The Liouville insertion weight $\alpha = b$ solves the two-leg KPZ equation
$d_{\mathrm{L}}(b) + (\frac{1}{2} - \frac{1}{4}b^2) = 1$ for every $b \neq 0$. -/
theorem kpz_twoLeg_solves_at_b {b : ℂ} (hb : b ≠ 0) :
    liouvilleScalingDim b b + (1 / 2 - b ^ 2 / 4) = 1 :=
  (kpz_twoLeg_quadratic_iff hb).mpr (Or.inl rfl)

/-- Compiling erratum counterexample (`main-text.tex`, lines 572–576): at $\kappa = 3$
($\beta = \sqrt{4/3}$, $\beta^2 = 4/3$, dilute Ising domain walls), the unscaled chiral expression
$2 - \Delta_{(1,0)}$ evaluates to $27 / 16$, whereas the Beffara fractal dimension of
$\mathrm{SLE}_3$ is $d_{\mathrm{SLE}}(3) = 1 + 3/8 = 11 / 8 \neq 27 / 16$. Restoring the factor
of $2$ in the total scaling dimension $2\Delta_{(1,0)}$ gives
$2 - 2\Delta_{(1,0)} = 11 / 8 = d_{\mathrm{SLE}}(3)$. -/
theorem kpz_unscaled_conformalDim_counterexample :
    let κ : ℝ := 3
    let β : ℝ := Real.sqrt (4 / 3)
    (β : ℂ) ^ 2 = 4 / 3 ∧
      2 - conformalDim (β : ℂ) twoLegWatermelon = 27 / 16 ∧
      (ProbabilityTheory.beffaraDimension κ : ℂ) = 11 / 8 ∧
      2 - conformalDim (β : ℂ) twoLegWatermelon ≠ (ProbabilityTheory.beffaraDimension κ : ℂ) ∧
      2 - 2 * conformalDim (β : ℂ) twoLegWatermelon =
        (ProbabilityTheory.beffaraDimension κ : ℂ) := by
  dsimp only
  have hβsq : (Real.sqrt (4 / 3) : ℂ) ^ 2 = 4 / 3 := by
    norm_cast
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hβ0 : (Real.sqrt (4 / 3) : ℂ) ≠ 0 := by
    intro h0
    rw [h0] at hβsq
    norm_num at hβsq
  have hΔ : conformalDim (Real.sqrt (4 / 3) : ℂ) twoLegWatermelon = 5 / 16 := by
    rw [conformalDim_twoLegWatermelon hβ0, hβsq]
    norm_num
  have hbef : (ProbabilityTheory.beffaraDimension 3 : ℂ) = 11 / 8 := by
    rw [ProbabilityTheory.beffaraDimension_three]
    push_cast
    norm_num
  refine ⟨hβsq, ?_, hbef, ?_, ?_⟩
  · rw [hΔ]
    norm_num
  · rw [hΔ, hbef]
    norm_num
  · rw [hΔ, hbef]
    norm_num

end BeffaraAndKPZ

/-! ### 3. DOZZ $\Upsilon_b$ Function and LQG Conformal Welding Structure -/

section DOZZAndWelding

/-- The Dorn–Otto–Zamolodchikov–Zamolodchikov (DOZZ) upsilon function
$$\Upsilon_b(z) = \frac{1}{\Gamma_b(z)\,\Gamma_b(Q - z)}, \qquad Q = b + b^{-1},$$
defined in terms of Barnes' double gamma function `Complex.doubleGamma`. -/
def upsilonB (b : ℝ) (z : ℂ) : ℂ :=
  (Complex.doubleGamma b z * Complex.doubleGamma b (Complex.doubleGammaQ b - z))⁻¹

theorem upsilonB_def (b : ℝ) (z : ℂ) :
    upsilonB b z =
      (Complex.doubleGamma b z * Complex.doubleGamma b (Complex.doubleGammaQ b - z))⁻¹ := rfl

/-- Self-duality $\Upsilon_{b^{-1}}(z) = \Upsilon_b(z)$ inherited from `Complex.doubleGamma_inv`
and `Complex.doubleGammaQ_inv`. -/
@[simp, grind =]
theorem upsilonB_inv (b : ℝ) (z : ℂ) :
    upsilonB b⁻¹ z = upsilonB b z := by
  simp only [upsilonB_def, Complex.doubleGamma_inv, Complex.doubleGammaQ_inv]

/-- Reflection symmetry $\Upsilon_b(Q - z) = \Upsilon_b(z)$ across the background charge
$Q = b + b^{-1}$. -/
theorem upsilonB_refl (b : ℝ) (z : ℂ) :
    upsilonB b (Complex.doubleGammaQ b - z) = upsilonB b z := by
  simp only [upsilonB_def, sub_sub_cancel, mul_comm]

/-- Normalization $\Upsilon_b(Q / 2) = 1$ for $b > 0$. -/
theorem upsilonB_half_Q {b : ℝ} (hb : 0 < b) :
    upsilonB b (Complex.doubleGammaQ b / 2) = 1 := by
  have hhalf : Complex.doubleGammaQ b - Complex.doubleGammaQ b / 2 =
      Complex.doubleGammaQ b / 2 := by ring
  rw [upsilonB_def, hhalf, Complex.doubleGamma_half_Q hb, mul_one, inv_one]

/-- The ratio of $\Upsilon_b$ factors appearing in the DOZZ Liouville CFT sphere three-point
correlation function $\langle e^{\alpha_1 \phi} e^{\alpha_2 \phi} e^{\alpha_3 \phi} \rangle$
in the paper's $e^{\alpha \phi}$ convention
($d_{\mathrm{L}}(\alpha) = \frac{\alpha}{2}(Q - \frac{\alpha}{2})$):
$$\frac{\Upsilon_b(\alpha_1)\Upsilon_b(\alpha_2)\Upsilon_b(\alpha_3)}
  {\Upsilon_b\!\left(\frac{\alpha_1+\alpha_2+\alpha_3-2Q}{2}\right)
   \Upsilon_b\!\left(\frac{\alpha_1+\alpha_2-\alpha_3}{2}\right)
   \Upsilon_b\!\left(\frac{\alpha_2+\alpha_3-\alpha_1}{2}\right)
   \Upsilon_b\!\left(\frac{\alpha_3+\alpha_1-\alpha_2}{2}\right)}.$$ -/
def dozzThreePointCore (b : ℝ) (α₁ α₂ α₃ : ℂ) : ℂ :=
  (upsilonB b α₁ * upsilonB b α₂ * upsilonB b α₃) /
    (upsilonB b ((α₁ + α₂ + α₃ - 2 * Complex.doubleGammaQ b) / 2) *
     upsilonB b ((α₁ + α₂ - α₃) / 2) *
     upsilonB b ((α₂ + α₃ - α₁) / 2) *
     upsilonB b ((α₃ + α₁ - α₂) / 2))

theorem dozzThreePointCore_def (b : ℝ) (α₁ α₂ α₃ : ℂ) :
    dozzThreePointCore b α₁ α₂ α₃ =
      (upsilonB b α₁ * upsilonB b α₂ * upsilonB b α₃) /
        (upsilonB b ((α₁ + α₂ + α₃ - 2 * Complex.doubleGammaQ b) / 2) *
         upsilonB b ((α₁ + α₂ - α₃) / 2) *
         upsilonB b ((α₂ + α₃ - α₁) / 2) *
         upsilonB b ((α₃ + α₁ - α₂) / 2)) := rfl

/-- Self-duality of `dozzThreePointCore` under $b \mapsto b^{-1}$. -/
@[simp, grind =]
theorem dozzThreePointCore_inv (b : ℝ) (α₁ α₂ α₃ : ℂ) :
    dozzThreePointCore b⁻¹ α₁ α₂ α₃ = dozzThreePointCore b α₁ α₂ α₃ := by
  simp only [dozzThreePointCore_def, upsilonB_inv, Complex.doubleGammaQ_inv]

/-- Weyl reflection covariance of `dozzThreePointCore` under $\alpha_1 \mapsto 2Q - \alpha_1$:
the four $\Upsilon_b$ denominator factors permute among themselves via $\Upsilon_b(Q - z) =
\Upsilon_b(z)$, leaving the ratio covariant with the single numerator factor
$\Upsilon_b(\alpha_1)$. -/
theorem dozzThreePointCore_refl₁ (b : ℝ) (α₁ α₂ α₃ : ℂ) :
    dozzThreePointCore b (2 * Complex.doubleGammaQ b - α₁) α₂ α₃ * upsilonB b α₁ =
      dozzThreePointCore b α₁ α₂ α₃ * upsilonB b (2 * Complex.doubleGammaQ b - α₁) := by
  rw [dozzThreePointCore_def, dozzThreePointCore_def]
  have h1 : (2 * Complex.doubleGammaQ b - α₁ + α₂ + α₃ - 2 * Complex.doubleGammaQ b) / 2 =
      (α₂ + α₃ - α₁) / 2 := by ring
  have h2 : (2 * Complex.doubleGammaQ b - α₁ + α₂ - α₃) / 2 =
      Complex.doubleGammaQ b - (α₃ + α₁ - α₂) / 2 := by ring
  have h3 : (α₂ + α₃ - (2 * Complex.doubleGammaQ b - α₁)) / 2 =
      (α₁ + α₂ + α₃ - 2 * Complex.doubleGammaQ b) / 2 := by ring
  have h4 : (α₃ + (2 * Complex.doubleGammaQ b - α₁) - α₂) / 2 =
      Complex.doubleGammaQ b - (α₁ + α₂ - α₃) / 2 := by ring
  rw [h1, h2, h3, h4, upsilonB_refl, upsilonB_refl]
  have hden :
      upsilonB b ((α₂ + α₃ - α₁) / 2) * upsilonB b ((α₃ + α₁ - α₂) / 2) *
          upsilonB b ((α₁ + α₂ + α₃ - 2 * Complex.doubleGammaQ b) / 2) *
          upsilonB b ((α₁ + α₂ - α₃) / 2) =
        upsilonB b ((α₁ + α₂ + α₃ - 2 * Complex.doubleGammaQ b) / 2) *
          upsilonB b ((α₁ + α₂ - α₃) / 2) *
          upsilonB b ((α₂ + α₃ - α₁) / 2) *
          upsilonB b ((α₃ + α₁ - α₂) / 2) := by ring
  rw [hden]
  ring

/-- Explicit Barnes double-gamma expansion of `dozzThreePointCore b b b b` at the equal KPZ
insertion weights $\alpha_1 = \alpha_2 = \alpha_3 = b$ (`main-text.tex`, line 578). -/
theorem dozzThreePointCore_self_eq (b : ℝ) :
    dozzThreePointCore b (b : ℂ) (b : ℂ) (b : ℂ) =
      (Complex.doubleGamma b ((b : ℂ) / 2 - ((b⁻¹ : ℝ) : ℂ)) *
        Complex.doubleGamma b ((b : ℂ) / 2 + 2 * ((b⁻¹ : ℝ) : ℂ)) *
        (Complex.doubleGamma b ((b : ℂ) / 2) *
          Complex.doubleGamma b ((b : ℂ) / 2 + ((b⁻¹ : ℝ) : ℂ))) ^ 3) /
        (Complex.doubleGamma b (b : ℂ) * Complex.doubleGamma b ((b⁻¹ : ℝ) : ℂ)) ^ 3 := by
  rw [dozzThreePointCore_def, upsilonB_def, upsilonB_def, upsilonB_def, Complex.doubleGammaQ_def]
  have h1 : ((b + b⁻¹ : ℝ) : ℂ) - (b : ℂ) = ((b⁻¹ : ℝ) : ℂ) := by
    push_cast
    ring
  have h2 : ((b : ℂ) + (b : ℂ) + (b : ℂ) - 2 * ((b + b⁻¹ : ℝ) : ℂ)) / 2 =
      (b : ℂ) / 2 - ((b⁻¹ : ℝ) : ℂ) := by
    push_cast
    ring
  have h3 : ((b + b⁻¹ : ℝ) : ℂ) - ((b : ℂ) / 2 - ((b⁻¹ : ℝ) : ℂ)) =
      (b : ℂ) / 2 + 2 * ((b⁻¹ : ℝ) : ℂ) := by
    push_cast
    ring
  have h4 : ((b : ℂ) + (b : ℂ) - (b : ℂ)) / 2 = (b : ℂ) / 2 := by ring
  have h5 : ((b + b⁻¹ : ℝ) : ℂ) - (b : ℂ) / 2 = (b : ℂ) / 2 + ((b⁻¹ : ℝ) : ℂ) := by
    push_cast
    ring
  rw [h1, h2, h3, h4, h5]
  rw [div_eq_mul_inv]
  simp only [mul_inv, inv_inv]
  ring

private lemma threePointArg_twoLeg_eval (β : ℝ) (b₁ b₂ b₃ : Bool) :
    threePointArg β twoLegWatermelon twoLegWatermelon twoLegWatermelon (b₁, b₂, b₃) =
      Complex.doubleGammaQ β / 2 +
        ((β : ℂ) / 2) * ((|signVal b₁ + signVal b₂ + signVal b₃| : ℝ) : ℂ) := by
  rw [threePointArg_def, twoLegWatermelon_def]
  simp only [Nat.cast_ofNat, mul_zero, add_zero]
  ring_nf

/-- Barnes double-gamma expansion of the three-leg watermelon structure constant
$C_{(1,0)(1,0)(1,0)}$ into two $\Gamma_\beta(2\beta + \frac{1}{2}\beta^{-1})^{-1}$ factors and
six $\Gamma_\beta(\beta + \frac{1}{2}\beta^{-1})^{-1}$ factors. -/
theorem structureConstant_twoLeg_eq_doubleGamma (β : ℝ) :
    structureConstant β twoLegWatermelon twoLegWatermelon twoLegWatermelon =
      ((Complex.doubleGamma β (2 * (β : ℂ) + ((β⁻¹ : ℝ) : ℂ) / 2))⁻¹) ^ 2 *
        ((Complex.doubleGamma β ((β : ℂ) + ((β⁻¹ : ℝ) : ℂ) / 2))⁻¹) ^ 6 := by
  rw [structureConstant_def, Fintype.prod_prod_type]
  simp only [Fintype.prod_prod_type, Fintype.prod_bool, threePointArg_twoLeg_eval,
    signVal_true, signVal_false, Complex.doubleGammaQ_def]
  have ha1 : (|1 + 1 + 1| : ℝ) = 3 := by norm_num
  have ha2 : (|1 + 1 + -1| : ℝ) = 1 := by norm_num
  have ha3 : (|1 + -1 + 1| : ℝ) = 1 := by norm_num
  have ha4 : (|1 + -1 + -1| : ℝ) = 1 := by norm_num
  have ha5 : (|-1 + 1 + 1| : ℝ) = 1 := by norm_num
  have ha6 : (|-1 + 1 + -1| : ℝ) = 1 := by norm_num
  have ha7 : (|-1 + -1 + 1| : ℝ) = 1 := by norm_num
  have ha8 : (|-1 + -1 + -1| : ℝ) = 3 := by norm_num
  rw [ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8]
  have harg3 : ((β + β⁻¹ : ℝ) : ℂ) / 2 + ((β : ℂ) / 2) * ((3 : ℝ) : ℂ) =
      2 * (β : ℂ) + ((β⁻¹ : ℝ) : ℂ) / 2 := by
    push_cast
    ring
  have harg1 : ((β + β⁻¹ : ℝ) : ℂ) / 2 + ((β : ℂ) / 2) * ((1 : ℝ) : ℂ) =
      (β : ℂ) + ((β⁻¹ : ℝ) : ℂ) / 2 := by
    push_cast
    ring
  rw [harg3, harg1]
  ring

/-- Dual Liouville-parameter form of $C_{(1,0)(1,0)(1,0)}$ at $b = \beta^{-1}$ via
`Complex.doubleGamma_inv` (`main-text.tex`, line 579). -/
theorem structureConstant_twoLeg_eq_doubleGamma_inv (β : ℝ) :
    structureConstant β twoLegWatermelon twoLegWatermelon twoLegWatermelon =
      ((Complex.doubleGamma β⁻¹ ((β⁻¹ : ℂ) / 2 + 2 * (((β⁻¹)⁻¹ : ℝ) : ℂ)))⁻¹) ^ 2 *
        ((Complex.doubleGamma β⁻¹ ((β⁻¹ : ℂ) / 2 + (((β⁻¹)⁻¹ : ℝ) : ℂ)))⁻¹) ^ 6 := by
  rw [structureConstant_twoLeg_eq_doubleGamma]
  have hinv : ((β⁻¹)⁻¹ : ℝ) = β := inv_inv β
  have h1 : Complex.doubleGamma β (2 * (β : ℂ) + ((β⁻¹ : ℝ) : ℂ) / 2) =
      Complex.doubleGamma β⁻¹ ((β⁻¹ : ℂ) / 2 + 2 * (((β⁻¹)⁻¹ : ℝ) : ℂ)) := by
    rw [Complex.doubleGamma_inv, hinv]
    congr 1
    push_cast
    ring
  have h2 : Complex.doubleGamma β ((β : ℂ) + ((β⁻¹ : ℝ) : ℂ) / 2) =
      Complex.doubleGamma β⁻¹ ((β⁻¹ : ℂ) / 2 + (((β⁻¹)⁻¹ : ℝ) : ℂ)) := by
    rw [Complex.doubleGamma_inv, hinv]
    congr 1
    push_cast
    ring
  rw [h1, h2]

private lemma doubleGamma_half_add_inv_eq {b : ℝ} (hb : 0 < b) :
    Complex.doubleGamma b ((b : ℂ) / 2 + ((b⁻¹ : ℝ) : ℂ)) =
      Complex.doubleGamma b ((b : ℂ) / 2 + 2 * ((b⁻¹ : ℝ) : ℂ)) *
        Complex.doubleGammaShiftFactor b⁻¹ ((b : ℂ) / 2 + ((b⁻¹ : ℝ) : ℂ)) := by
  have h := Complex.doubleGamma_eq_mul_shift_inv hb ((b : ℂ) / 2 + ((b⁻¹ : ℝ) : ℂ))
  have harg : (b : ℂ) / 2 + ((b⁻¹ : ℝ) : ℂ) + ((b⁻¹ : ℝ) : ℂ) =
      (b : ℂ) / 2 + 2 * ((b⁻¹ : ℝ) : ℂ) := by ring
  rwa [harg] at h

private lemma doubleGamma_half_eq {b : ℝ} (hb : 0 < b) :
    Complex.doubleGamma b ((b : ℂ) / 2) =
      Complex.doubleGamma b ((b : ℂ) / 2 + ((b⁻¹ : ℝ) : ℂ)) *
        Complex.doubleGammaShiftFactor b⁻¹ ((b : ℂ) / 2) := by
  exact Complex.doubleGamma_eq_mul_shift_inv hb ((b : ℂ) / 2)

private lemma doubleGamma_half_sub_inv_eq {b : ℝ} (hb : 0 < b) :
    Complex.doubleGamma b ((b : ℂ) / 2 - ((b⁻¹ : ℝ) : ℂ)) =
      Complex.doubleGamma b ((b : ℂ) / 2) *
        Complex.doubleGammaShiftFactor b⁻¹ ((b : ℂ) / 2 - ((b⁻¹ : ℝ) : ℂ)) := by
  have h := Complex.doubleGamma_eq_mul_shift_inv hb ((b : ℂ) / 2 - ((b⁻¹ : ℝ) : ℂ))
  have harg : (b : ℂ) / 2 - ((b⁻¹ : ℝ) : ℂ) + ((b⁻¹ : ℝ) : ℂ) = (b : ℂ) / 2 := by ring
  rwa [harg] at h

private lemma doubleGamma_ofReal_pos_ne_zero {b x : ℝ} (hb : 0 < b) (hx : 0 < x) :
    Complex.doubleGamma b (x : ℂ) ≠ 0 := by
  apply Complex.doubleGamma_ne_zero hb
  intro m n heq
  have hre := congrArg Complex.re heq
  simp only [Complex.ofReal_re, Complex.sub_re, Complex.neg_re, Complex.mul_re,
    Complex.natCast_re, Complex.natCast_im, Complex.ofReal_im, mul_zero, sub_zero] at hre
  have hnonneg : 0 ≤ (m : ℝ) * b + (n : ℝ) * b⁻¹ := by positivity
  linarith

/-- Exact LQG conformal welding cancellation identity (`main-text.tex`, line 579):
for $b = \beta^{-1} > 0$, substituting the Barnes shift relations
$\Gamma_b(b/2 + b^{-1}) = \Gamma_b(b/2 + 2b^{-1})\,S_{b^{-1}}(b/2 + b^{-1})$,
$\Gamma_b(b/2) = \Gamma_b(b/2 + b^{-1})\,S_{b^{-1}}(b/2)$, and
$\Gamma_b(b/2 - b^{-1}) = \Gamma_b(b/2)\,S_{b^{-1}}(b/2 - b^{-1})$ into
`dozzThreePointCore b b b b * structureConstant β V_{(1,0)} V_{(1,0)} V_{(1,0)}`
cancels all eight $\Gamma_b(b/2 + k b^{-1})$ factors between the numerator and denominator,
reducing the product to elementary Barnes shift factors over $(\Gamma_b(b)\Gamma_b(b^{-1}))^3$. -/
theorem dozzThreePointCore_mul_structureConstant_twoLeg {β : ℝ} (hβ : 0 < β) :
    let b := β⁻¹
    dozzThreePointCore b (b : ℂ) (b : ℂ) (b : ℂ) *
        structureConstant β twoLegWatermelon twoLegWatermelon twoLegWatermelon =
      (Complex.doubleGammaShiftFactor b⁻¹ ((b : ℂ) / 2 - ((b⁻¹ : ℝ) : ℂ)) *
        (Complex.doubleGammaShiftFactor b⁻¹ ((b : ℂ) / 2)) ^ 4 *
        Complex.doubleGammaShiftFactor b⁻¹ ((b : ℂ) / 2 + ((b⁻¹ : ℝ) : ℂ))) /
        (Complex.doubleGamma b (b : ℂ) * Complex.doubleGamma b ((b⁻¹ : ℝ) : ℂ)) ^ 3 := by
  intro b
  have hb : 0 < b := inv_pos.mpr hβ
  have hdg1_ne : Complex.doubleGamma b ((b : ℂ) / 2 + ((b⁻¹ : ℝ) : ℂ)) ≠ 0 := by
    have heq : (b : ℂ) / 2 + ((b⁻¹ : ℝ) : ℂ) = ((b / 2 + b⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [heq]
    exact doubleGamma_ofReal_pos_ne_zero hb (by positivity)
  have hdg2_ne : Complex.doubleGamma b ((b : ℂ) / 2 + 2 * ((b⁻¹ : ℝ) : ℂ)) ≠ 0 := by
    have heq : (b : ℂ) / 2 + 2 * ((b⁻¹ : ℝ) : ℂ) = ((b / 2 + 2 * b⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [heq]
    exact doubleGamma_ofReal_pos_ne_zero hb (by positivity)
  rw [dozzThreePointCore_self_eq, structureConstant_twoLeg_eq_doubleGamma_inv]
  have harg1 : (β⁻¹ : ℂ) / 2 + 2 * (((β⁻¹)⁻¹ : ℝ) : ℂ) =
      (b : ℂ) / 2 + 2 * ((b⁻¹ : ℝ) : ℂ) := by
    dsimp [b]; push_cast; rfl
  have harg2 : (β⁻¹ : ℂ) / 2 + (((β⁻¹)⁻¹ : ℝ) : ℂ) =
      (b : ℂ) / 2 + ((b⁻¹ : ℝ) : ℂ) := by
    dsimp [b]; push_cast; rfl
  rw [show Complex.doubleGamma β⁻¹ ((β⁻¹ : ℂ) / 2 + 2 * (((β⁻¹)⁻¹ : ℝ) : ℂ)) =
      Complex.doubleGamma b ((b : ℂ) / 2 + 2 * ((b⁻¹ : ℝ) : ℂ)) from congrArg _ harg1,
    show Complex.doubleGamma β⁻¹ ((β⁻¹ : ℂ) / 2 + (((β⁻¹)⁻¹ : ℝ) : ℂ)) =
      Complex.doubleGamma b ((b : ℂ) / 2 + ((b⁻¹ : ℝ) : ℂ)) from congrArg _ harg2]
  rw [doubleGamma_half_sub_inv_eq hb, doubleGamma_half_eq hb, doubleGamma_half_add_inv_eq hb]
  set Gb : ℂ := Complex.doubleGamma b (b : ℂ)
  set Gbi : ℂ := Complex.doubleGamma b ((b⁻¹ : ℝ) : ℂ)
  set G₂ : ℂ := Complex.doubleGamma b ((b : ℂ) / 2 + 2 * ((b⁻¹ : ℝ) : ℂ))
  set S₁ : ℂ := Complex.doubleGammaShiftFactor b⁻¹ ((b : ℂ) / 2 + ((b⁻¹ : ℝ) : ℂ))
  set S₀ : ℂ := Complex.doubleGammaShiftFactor b⁻¹ ((b : ℂ) / 2)
  set Sm : ℂ := Complex.doubleGammaShiftFactor b⁻¹ ((b : ℂ) / 2 - ((b⁻¹ : ℝ) : ℂ))
  have hS₁ : S₁ ≠ 0 := by
    intro hzero
    apply hdg1_ne
    rw [doubleGamma_half_add_inv_eq hb]
    change G₂ * S₁ = 0
    rw [hzero, mul_zero]
  have hG₂ : G₂ ≠ 0 := hdg2_ne
  change ((((G₂ * S₁ * S₀) * Sm) * G₂ * ((G₂ * S₁ * S₀) * (G₂ * S₁)) ^ 3) / (Gb * Gbi) ^ 3) *
      (G₂⁻¹ ^ 2 * (G₂ * S₁)⁻¹ ^ 6) =
    (Sm * S₀ ^ 4 * S₁) / (Gb * Gbi) ^ 3
  field_simp [hG₂, hS₁]

end DOZZAndWelding

end Papers.arxiv_2604_05503
