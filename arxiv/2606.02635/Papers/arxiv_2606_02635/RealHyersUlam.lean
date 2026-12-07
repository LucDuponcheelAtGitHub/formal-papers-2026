module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas R. Anderson, "Equilibrium stability
   for a continuous time scale with discrete uniform gaps", arXiv:2606.02635,
   https://arxiv.org/abs/2606.02635. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
import Papers.arxiv_2606_02635.TimeScale
public import Papers.arxiv_2606_02635.NablaCalculus
public import Papers.arxiv_2606_02635.NablaExp
public import Papers.arxiv_2606_02635.Defs
public import Papers.arxiv_2606_02635.NablaIntegral
public import Papers.arxiv_2606_02635.RealEquilibrium
public import Papers.arxiv_2606_02635.ComplexHyersUlam
public import PaperLib.Analysis.SpecialFunctions.ComplexLambertW

/-!
# Real Nabla Hyers–Ulam Stability on `ℙ_{α, β}`

This module formalizes Theorems 4.4 and 4.2 of Anderson
(`arXiv:2606.02635`, Section 4):

- Specialization of the complex Hyers–Ulam constants in Theorem 4.3 to real eigenvalues `λ ∈ ℝ`
  across both `1 - β λ > 0` (`theorem_4_4_pos_one_sub`, yielding `K = 1 / |λ|`) and `1 - β λ < 0`
  (`theorem_4_4_neg_one_sub`, yielding `K = K̂_ℝ`).
- Complete sharp real nabla Hyers–Ulam stability classification across the small-gap
  (`0 < β < α / W_0(e^{-1})`), critical-gap (`β = α / W_0(e^{-1})`), and large-gap
  (`β > α / W_0(e^{-1})`) regimes (`theorem_4_2_small_gap_*`, `theorem_4_2_crit_gap_*`,
  `theorem_4_2_large_gap_*`), including non-stability at the critical eigenvalues `λ = 0`,
  `λ = λ̂_0`, and `λ = λ̂_{-1}`, and optimality of the best Hyers–Ulam constants.

## Main declarations

- `Papers.arxiv_2606_02635.theorem_4_4_pos_one_sub`,
  `Papers.arxiv_2606_02635.theorem_4_4_neg_one_sub`: Theorem 4.4 specialization of complex HUS
  constants to real `λ`.
- `Papers.arxiv_2606_02635.nablaCritLambdaNegOne`,
  `Papers.arxiv_2606_02635.nablaCritLambdaZero`:
  critical nabla eigenvalues `λ̂_{-1}` and `λ̂_0` in the large-gap regime.
- `Papers.arxiv_2606_02635.theorem_4_2_small_gap_a`,
  `Papers.arxiv_2606_02635.theorem_4_2_small_gap_b`,
  `Papers.arxiv_2606_02635.theorem_4_2_small_gap_c`,
  `Papers.arxiv_2606_02635.theorem_4_2_crit_gap_a`,
  `Papers.arxiv_2606_02635.theorem_4_2_crit_gap_b`,
  `Papers.arxiv_2606_02635.theorem_4_2_crit_gap_c`,
  `Papers.arxiv_2606_02635.theorem_4_2_large_gap_a`,
  `Papers.arxiv_2606_02635.theorem_4_2_large_gap_b`,
  `Papers.arxiv_2606_02635.theorem_4_2_large_gap_c`: Theorem 4.2.

## Source correspondence

Corresponds to `Equilibrium-DashGap.tex`, Section 4 (Theorem 4.4 and Theorem 4.2).

## Formalization Notes

See `README.md#formalization-notes` (Theorem 4.4 proof sign in `ρ = (β λ - 1)⁻¹ e^{α λ}`).
-/

public section

open Filter Topology
open scoped Topology

namespace Papers.arxiv_2606_02635

/-! ### 4. Equivalence of Real and Complex HUS Constants (Theorem 4.4) -/

/-- Theorem 4.4 (positive `1 - β λ` branch): when `lam ∈ ℝ \ {0}` satisfies `1 - β λ > 0` and
`ρ = (1 - β λ)⁻¹ e^{α λ} ≠ 1`, both complex HUS constants `complexNablaHUSConstGtOne` (for `ρ > 1`)
and `complexNablaHUSConstLtOne` (for `0 < ρ < 1`) specialize to `1 / |lam|`. -/
theorem theorem_4_4_pos_one_sub {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β) (hlam0 : lam ≠ 0)
    (hpos : 0 < 1 - β * lam) :
    let ρ := (1 - β * lam)⁻¹ * Real.exp (α * lam)
    (1 < ρ → complexNablaHUSConstGtOne α β ρ (lam : ℂ) = 1 / |lam|) ∧
      (0 < ρ → ρ < 1 → complexNablaHUSConstLtOne α β ρ (lam : ℂ) = 1 / |lam|) := by
  dsimp only; set ρ := (1 - β * lam)⁻¹ * Real.exp (α * lam)
  have hval : ∀ {u : ℝ}, ρ ≠ 1 → u = 0 ∨ u = α →
      complexNablaHUSIntegrand α β ρ lam u = 1 / lam := by
    intro u hρ1 hu
    have hden : -1 + lam * β + Real.exp (lam * α) ≠ 0 := by
      intro h0; apply hρ1; dsimp [ρ]
      have hexp : Real.exp (α * lam) = 1 - β * lam := by
        rw [mul_comm α lam, mul_comm β lam]; linarith
      rw [hexp]; exact inv_mul_cancel₀ hpos.ne'
    rcases hu with rfl | rfl
    · rw [complexNablaHUSIntegrand_def]; simp only [zero_mul, Real.exp_zero, zero_sub]
      have hexp : Real.exp (-α * lam) = (Real.exp (α * lam))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      dsimp [ρ]; rw [hexp]
      field_simp [sub_ne_zero.mpr hρ1, hpos.ne', hlam0, Real.exp_ne_zero]
      ring_nf; field_simp [hden]; ring
    · rw [complexNablaHUSIntegrand_def]; simp only [sub_self, zero_mul, Real.exp_zero, mul_one]
      dsimp [ρ]; field_simp [sub_ne_zero.mpr hρ1, hpos.ne', hlam0]
      ring_nf; field_simp [hden]; ring
  refine ⟨fun hρ_gt ↦ ?_, fun _ hρ_lt ↦ ?_⟩
  · have hlam_pos : 0 < lam := by
      by_contra hle; push Not at hle
      have hlam_neg : lam < 0 := lt_of_le_of_ne hle hlam0
      have h1 : 1 < 1 - β * lam := by nlinarith
      have h2 : Real.exp (α * lam) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      have hρ_le : ρ < 1 :=
        (mul_lt_mul_of_pos_left h2 (inv_pos.mpr hpos)).trans (by
          rw [mul_one, inv_lt_one_iff₀]; exact Or.inr h1)
      linarith
    rw [complexNablaHUSConstGtOne_def, Complex.ofReal_re, ite_eq_right hlam0,
      hval hρ_gt.ne' (Or.inl rfl), hval hρ_gt.ne' (Or.inr rfl), max_self, abs_of_pos hlam_pos]
  · have hlam_neg : lam < 0 := by
      by_contra hge; push Not at hge
      have hlam_pos : 0 < lam := lt_of_le_of_ne hge hlam0.symm
      have h1 : 1 - β * lam < 1 := by nlinarith
      have h2 : 1 < Real.exp (α * lam) := Real.one_lt_exp_iff.mpr (by nlinarith)
      have hρ_ge : 1 < ρ :=
        ((one_lt_inv₀ hpos).mpr h1).trans (by
          simpa using mul_lt_mul_of_pos_left h2 (inv_pos.mpr hpos))
      linarith
    rw [complexNablaHUSConstLtOne_def, Complex.ofReal_re, ite_eq_right hlam0,
      neg_complexNablaHUSIntegrand_eq hρ_lt.ne hlam0 0,
      neg_complexNablaHUSIntegrand_eq hρ_lt.ne hlam0 α,
      hval hρ_lt.ne (Or.inl rfl), hval hρ_lt.ne (Or.inr rfl), max_self, abs_of_neg hlam_neg]
    ring

/-- Theorem 4.4 (negative `1 - β λ` branch): when `lam ∈ ℝ` satisfies `1 - β λ < 0` and
`ρ = (β λ - 1)⁻¹ e^{α λ} ≠ 1`, `complexNablaHUSConstGtOne` (for `ρ > 1`) specializes to
`realNablaHUSConst α β lam`, and `complexNablaHUSConstLtOne` (for `0 < ρ < 1`) specializes to
`|realNablaHUSConst α β lam|`. -/
theorem theorem_4_4_neg_one_sub {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β) (hneg : 1 - β * lam < 0) :
    let ρ := (β * lam - 1)⁻¹ * Real.exp (α * lam)
    (1 < ρ → complexNablaHUSConstGtOne α β ρ (lam : ℂ) = realNablaHUSConst α β lam) ∧
      (0 < ρ → ρ < 1 →
        complexNablaHUSConstLtOne α β ρ (lam : ℂ) = |realNablaHUSConst α β lam|) := by
  dsimp only; set ρ := (β * lam - 1)⁻¹ * Real.exp (α * lam)
  have hblam : 0 < β * lam - 1 := by linarith
  have hlam_pos : 0 < lam := by nlinarith
  have hlam0 : lam ≠ 0 := hlam_pos.ne'
  have hval_α : ∀ (hρ1 : ρ ≠ 1),
      complexNablaHUSIntegrand α β ρ lam α = realNablaHUSConst α β lam := by
    intro hρ1
    have hρ_eq : ρ - 1 = (Real.exp (α * lam) - (β * lam - 1)) / (β * lam - 1) := by
      dsimp [ρ]; field_simp [hblam.ne']
    have hden : β * lam - 1 - Real.exp (α * lam) ≠ 0 := fun heq ↦ sub_ne_zero.mpr hρ1
      (by rw [hρ_eq]; linear_combination -heq / (β * lam - 1))
    have hden1 : 1 - lam * β + Real.exp (lam * α) ≠ 0 := by
      rw [mul_comm lam β, mul_comm lam α]; intro h0; apply hden; linarith
    have hden2 : -1 + lam * β - Real.exp (lam * α) ≠ 0 := by
      rw [mul_comm lam β, mul_comm lam α]; intro h0; apply hden; linarith
    rw [complexNablaHUSIntegrand_def, realNablaHUSConst_def]
    simp only [sub_self, zero_mul, Real.exp_zero, mul_one]
    dsimp [ρ]; field_simp [sub_ne_zero.mpr hρ1, hblam.ne', hlam0]
    ring_nf; field_simp [hden1, hden2]; ring
  have hρ_exp : ρ * (Real.exp (α * lam))⁻¹ * (β * lam - 1) = 1 := by
    dsimp [ρ]; field_simp [hblam.ne', Real.exp_ne_zero]
  have hdiff : ∀ (hρ1 : ρ ≠ 1),
      complexNablaHUSIntegrand α β ρ lam α - complexNablaHUSIntegrand α β ρ lam 0 =
        2 * (Real.exp (α * lam) - 1) / ((ρ - 1) * lam) := by
    intro hρ1
    rw [complexNablaHUSIntegrand_def, complexNablaHUSIntegrand_def]
    simp only [sub_self, zero_mul, Real.exp_zero, mul_one, zero_sub]
    have hexp : Real.exp (-α * lam) = (Real.exp (α * lam))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    have hρ_eq2 : ρ * (β * lam - 1) = Real.exp (α * lam) := by
      dsimp [ρ]; field_simp [hblam.ne']
    rw [hexp, hρ_exp, hρ_eq2]; ring
  have hexp_gt : 1 < Real.exp (α * lam) := Real.one_lt_exp_iff.mpr (by nlinarith)
  refine ⟨fun hρ_gt ↦ ?_, fun hρ_pos hρ_lt ↦ ?_⟩
  · have hle : complexNablaHUSIntegrand α β ρ lam 0 ≤ complexNablaHUSIntegrand α β ρ lam α := by
      have hd : 0 < 2 * (Real.exp (α * lam) - 1) / ((ρ - 1) * lam) :=
        div_pos (by linarith) (mul_pos (sub_pos.mpr hρ_gt) hlam_pos)
      linarith [hdiff hρ_gt.ne']
    rw [complexNablaHUSConstGtOne_def, Complex.ofReal_re, ite_eq_right hlam0, max_eq_right hle,
      hval_α hρ_gt.ne']
  · have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ_lt
    have hneg0 : 0 < -complexNablaHUSIntegrand α β ρ lam 0 := by
      rw [← neg_complexNablaHUSIntegrand_eq hρ_lt.ne hlam0 0]
      simp only [zero_mul, Real.exp_zero, zero_sub]
      have hexp : Real.exp (-α * lam) = (Real.exp (α * lam))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [hexp, hρ_exp]
      have halg : (ρ - 1 + 1 + 1) / ((1 - ρ) * lam) = (ρ + 1) / ((1 - ρ) * lam) := by ring
      rw [halg]; positivity
    have hle : -complexNablaHUSIntegrand α β ρ lam 0 ≤ -complexNablaHUSIntegrand α β ρ lam α := by
      have hd : 2 * (Real.exp (α * lam) - 1) / ((ρ - 1) * lam) < 0 :=
        div_neg_of_pos_of_neg (by linarith) (mul_neg_of_neg_of_pos (sub_neg.mpr hρ_lt) hlam_pos)
      linarith [hdiff hρ_lt.ne]
    have hneg_val : realNablaHUSConst α β lam < 0 := by rw [← hval_α hρ_lt.ne]; linarith
    rw [complexNablaHUSConstLtOne_def, Complex.ofReal_re, ite_eq_right hlam0,
      neg_complexNablaHUSIntegrand_eq hρ_lt.ne hlam0 0,
      neg_complexNablaHUSIntegrand_eq hρ_lt.ne hlam0 α,
      max_eq_right hle, hval_α hρ_lt.ne, abs_of_neg hneg_val]

/-! ### 5. Real Eigenvalues and Theorem 4.2 -/

/-- Critical eigenvalue `λ̂_{-1}` arising from the `W_{-1}` branch in the
large-gap regime `β > α / W_0(e⁻¹)`. -/
noncomputable def nablaCritLambdaNegOne (α β : ℝ) : ℝ :=
  1 / β - (1 / α) * Real.lambertWNeg (-(α / β) * Real.exp (α / β))

theorem nablaCritLambdaNegOne_def (α β : ℝ) :
    nablaCritLambdaNegOne α β =
      1 / β - (1 / α) * Real.lambertWNeg (-(α / β) * Real.exp (α / β)) := by rfl

/-- Critical eigenvalue `λ̂_0` arising from the principal branch `W_0` in
the large-gap regime `β > α / W_0(e⁻¹)`. -/
noncomputable def nablaCritLambdaZero (α β : ℝ) : ℝ :=
  1 / β - (1 / α) * Real.lambertW (-(α / β) * Real.exp (α / β))

theorem nablaCritLambdaZero_def (α β : ℝ) :
    nablaCritLambdaZero α β =
      1 / β - (1 / α) * Real.lambertW (-(α / β) * Real.exp (α / β)) := by rfl

private lemma norm_nablaBase_ofReal_abs (α β lam : ℝ) :
    ‖nablaBase α β (lam : ℂ)‖ = |(1 - β * lam)⁻¹ * Real.exp (α * lam)| := by
  rw [norm_nablaBase, Complex.ofReal_re, ← Complex.ofReal_mul, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_inv,
    abs_of_pos (Real.exp_pos _)]

private lemma norm_nablaBase_of_neg_one_sub {α β lam : ℝ} (hneg : 1 - β * lam < 0) :
    ‖nablaBase α β (lam : ℂ)‖ = (β * lam - 1)⁻¹ * Real.exp (α * lam) := by
  rw [norm_nablaBase_ofReal_abs,
    abs_of_neg (mul_neg_of_neg_of_pos (inv_lt_zero.mpr hneg) (Real.exp_pos _))]
  field_simp [hneg.ne, (show β * lam - 1 ≠ 0 by linarith)]; ring

private lemma not_hus_of_zero {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ¬ IsNablaHyersUlamStable α β (0 : ℂ) :=
  theorem_4_3_eq_one hα hβ
    (fun heq ↦ one_div_ne_zero (Complex.ofReal_ne_zero.mpr hβ.ne') heq.symm) (by simp)

private lemma inv_abs_le_of_hasNablaHUSConstant {α β lam K' : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hlam0 : lam ≠ 0) (hlamβ : lam ≠ 1 / β)
    (hρ1 : ‖nablaBase α β (lam : ℂ)‖ ≠ 1)
    (hK' : HasNablaHUSConstant α β (lam : ℂ) K') :
    1 / |lam| ≤ K' := by
  obtain ⟨_, hK'⟩ := (hasNablaHUSConstant_iff α β (lam : ℂ) K').mp hK'
  have hlamC : (lam : ℂ) ≠ 1 / (β : ℂ) := fun heq ↦ hlamβ (by exact_mod_cast heq)
  let φ : ℝ → ℂ := fun _ ↦ -1 / (lam : ℂ)
  obtain ⟨hφ_diff, hφ_nd⟩ := isNablaDifferentiableOn_of_hasNablaDerivAt hα hβ
    (hasNablaDerivAt_of_piecewise hα hβ
      (fun _ ↦ ⟨φ, fun _ _ ↦ rfl, fun s _ ↦ hasDerivAt_const s (-1 / (lam : ℂ))⟩)
      (fun _ _ ↦ by simp [φ]))
  have hres : ∀ t ∈ timeScale α β, ‖nablaDeriv α β φ t - (lam : ℂ) * φ t‖ ≤ 1 := by
    intro t ht; rw [hφ_nd t ht]
    have halg : (0 : ℂ) - (lam : ℂ) * (-1 / (lam : ℂ)) = 1 := by
      field_simp [Complex.ofReal_ne_zero.mpr hlam0]; ring
    rw [halg, norm_one]
  obtain ⟨x, hx_sol, hx_est⟩ := hK' 1 zero_lt_one φ hφ_diff
    (ContinuousOn.isLdContinuous (continuousOn_const.congr fun t ht ↦ hφ_nd t ht)) hres
  have hx_eq := (isNablaSolution_iff_eq_mul_nablaExp hα hβ hlamC x).mp hx_sol
  set ρ := ‖nablaBase α β (lam : ℂ)‖
  have hρ0 : 0 < ρ := norm_pos_iff.mpr (nablaBase_ne_zero hβ hlamC)
  have hstep_est : ∀ k : ℕ, ‖-1 / (lam : ℂ) - x 0 * nablaBase α β (lam : ℂ) ^ k‖ ≤ K' := by
    intro k; have htk := mul_period_mem_timeScale (β := β) hα.le k
    have h1 := hx_est _ htk; rwa [mul_one, hx_eq _ htk, nablaExp_step hα hβ (lam : ℂ) k] at h1
  have hnorm_c : ‖-1 / (lam : ℂ)‖ = 1 / |lam| := by
    rw [norm_div, norm_neg, norm_one, Complex.norm_real, Real.norm_eq_abs]
  rcases lt_or_gt_of_ne hρ1 with hρ_lt | hρ_gt
  · have htend : Filter.Tendsto (fun k : ℕ ↦ ‖-1 / (lam : ℂ) - x 0 * nablaBase α β (lam : ℂ) ^ k‖)
        Filter.atTop (𝓝 (1 / |lam|)) := by
      have h0 : Filter.Tendsto (fun k : ℕ ↦ ‖x 0 * nablaBase α β (lam : ℂ) ^ k‖)
          Filter.atTop (𝓝 0) := by
        simp_rw [norm_mul, norm_pow]
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ_lt).const_mul ‖x 0‖
      have h1 : Filter.Tendsto (fun k : ℕ ↦ -1 / (lam : ℂ) - x 0 * nablaBase α β (lam : ℂ) ^ k)
          Filter.atTop (𝓝 (-1 / (lam : ℂ))) := by
        simpa using tendsto_const_nhds.sub (tendsto_zero_iff_norm_tendsto_zero.mpr h0)
      simpa [hnorm_c] using h1.norm
    exact le_of_tendsto' htend hstep_est
  · have hx0 : x 0 = 0 := by
      by_contra hx0_ne
      obtain ⟨k, hk⟩ := ((Filter.Tendsto.const_mul_atTop (norm_pos_iff.mpr hx0_ne)
        (tendsto_pow_atTop_atTop_of_one_lt hρ_gt)).eventually_gt_atTop (1 / |lam| + K')).exists
      have htri : ‖x 0 * nablaBase α β (lam : ℂ) ^ k‖ ≤
          ‖-1 / (lam : ℂ)‖ + ‖-1 / (lam : ℂ) - x 0 * nablaBase α β (lam : ℂ) ^ k‖ := by
        calc
          ‖x 0 * nablaBase α β (lam : ℂ) ^ k‖ =
              ‖-(-1 / (lam : ℂ) - x 0 * nablaBase α β (lam : ℂ) ^ k) + -1 / (lam : ℂ)‖ := by
                ring_nf
          _ ≤ ‖-(-1 / (lam : ℂ) - x 0 * nablaBase α β (lam : ℂ) ^ k)‖ + ‖-1 / (lam : ℂ)‖ :=
                norm_add_le _ _
          _ = ‖-1 / (lam : ℂ)‖ + ‖-1 / (lam : ℂ) - x 0 * nablaBase α β (lam : ℂ) ^ k‖ := by
                rw [norm_neg, add_comm]
      rw [norm_mul, norm_pow, hnorm_c] at htri; linarith [hstep_est k]
    have h0 := hstep_est 0; rwa [hx0, zero_mul, sub_zero, hnorm_c] at h0

private lemma isBestNablaHUSConstant_inv_abs_of_pos_one_sub {α β lam : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hlam0 : lam ≠ 0) (hpos : 0 < 1 - β * lam) :
    IsBestNablaHUSConstant α β (lam : ℂ) (1 / |lam|) := by
  have hlamβ : lam ≠ 1 / β := fun heq ↦
    lt_irrefl (0 : ℝ) (by rw [heq, mul_one_div_cancel hβ.ne', sub_self] at hpos; exact hpos)
  have hlamC : (lam : ℂ) ≠ 1 / (β : ℂ) := fun heq ↦ hlamβ (by exact_mod_cast heq)
  set ρ := (1 - β * lam)⁻¹ * Real.exp (α * lam)
  have hρ_pos : 0 < ρ := mul_pos (inv_pos.mpr hpos) (Real.exp_pos _)
  have hρ_norm : ‖nablaBase α β (lam : ℂ)‖ = ρ := by
    rw [norm_nablaBase_ofReal_abs, abs_of_pos hρ_pos]
  have hρ1 : ρ ≠ 1 := by
    intro heq
    have hexp : Real.exp (α * lam) = 1 - β * lam := by
      have h1 : (1 - β * lam) * ρ = Real.exp (α * lam) := by
        dsimp [ρ]; rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
      rw [heq, mul_one] at h1; exact h1.symm
    rcases lt_or_gt_of_ne hlam0 with hneg | hgt
    · have : Real.exp (α * lam) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith); nlinarith
    · have : 1 < Real.exp (α * lam) := Real.one_lt_exp_iff.mpr (by nlinarith); nlinarith
  rw [isBestNablaHUSConstant_iff]
  refine ⟨?_, fun K' hK' ↦ inv_abs_le_of_hasNablaHUSConstant hα hβ hlam0 hlamβ (hρ_norm ▸ hρ1) hK'⟩
  change HasNablaHUSConstant α β (lam : ℂ) (1 / |lam|)
  rcases lt_or_gt_of_ne hρ1 with hlt | hgt
  · have h1 := theorem_4_3_lt_one hα hβ hlamC (hρ_norm ▸ hρ_pos) (hρ_norm ▸ hlt)
    rwa [hρ_norm, (theorem_4_4_pos_one_sub hα hβ hlam0 hpos).2 hρ_pos hlt] at h1
  · have h1 := theorem_4_3_gt_one hα hβ hlamC (hρ_norm ▸ hgt)
    rwa [hρ_norm, (theorem_4_4_pos_one_sub hα hβ hlam0 hpos).1 hgt] at h1

private lemma neg_one_div_pow (r : ℝ) (m : ℕ) : (-1 / r) ^ m = (-1 : ℝ) ^ m * (r ^ m)⁻¹ := by
  rw [neg_div, neg_eq_neg_one_mul, mul_pow, one_div, inv_pow]

private lemma abs_realNablaHUSConst_le_of_hasNablaHUSConstant {α β lam K' : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hneg : 1 - β * lam < 0)
    (hρ1 : ‖nablaBase α β (lam : ℂ)‖ ≠ 1)
    (hK' : HasNablaHUSConstant α β (lam : ℂ) K') :
    |realNablaHUSConst α β lam| ≤ K' := by
  obtain ⟨_, hK'⟩ := (hasNablaHUSConstant_iff α β (lam : ℂ) K').mp hK'
  have hblam : 0 < β * lam - 1 := by linarith
  have hlam_pos : 0 < lam := by nlinarith
  have hlam0 : lam ≠ 0 := hlam_pos.ne'
  have hlamβ : lam ≠ 1 / β := fun heq ↦ by rw [heq, mul_one_div_cancel hβ.ne'] at hneg; linarith
  have hlamC : (lam : ℂ) ≠ 1 / (β : ℂ) := fun heq ↦ hlamβ (by exact_mod_cast heq)
  obtain ⟨r, hr_def⟩ : ∃ r, r = (1 - β * lam)⁻¹ * Real.exp (α * lam) := ⟨_, rfl⟩
  have hr_neg : r < 0 := hr_def ▸ mul_neg_of_neg_of_pos (inv_lt_zero.mpr hneg) (Real.exp_pos _)
  have hr0 : r ≠ 0 := hr_neg.ne
  have hr_norm : ‖nablaBase α β (lam : ℂ)‖ = -r := by
    rw [norm_nablaBase_ofReal_abs, ← hr_def, abs_of_neg hr_neg]
  have hr_ne_neg1 : r ≠ -1 := fun heq ↦ hρ1 (by rw [hr_norm, heq, neg_neg])
  have hr1_ne : r + 1 ≠ 0 := fun heq ↦ hr_ne_neg1 (by linarith)
  have hr_exp : Real.exp (α * lam) = r * (1 - β * lam) := by
    have h1 : (1 - β * lam) * r = Real.exp (α * lam) := by
      rw [hr_def, ← mul_assoc, mul_inv_cancel₀ hneg.ne, one_mul]
    linarith
  have hK_eq : realNablaHUSConst α β lam = -(r * (1 - 2 * β * lam) - 1) / (lam * (r + 1)) := by
    rw [realNablaHUSConst_def, hr_exp]
    have hden : -1 + β * lam + β * lam * r - r ≠ 0 := by
      rw [show -1 + β * lam + β * lam * r - r = (β * lam - 1) * (r + 1) by ring]
      exact mul_ne_zero hblam.ne' hr1_ne
    field_simp [hblam.ne', hlam0, hr1_ne]; ring_nf; field_simp [hden]; ring
  obtain ⟨ρ, hρ_def⟩ : ∃ ρ, ρ = -r := ⟨_, rfl⟩
  have hρ_pos : 0 < ρ := by linarith
  have hρ_ne : ρ ≠ 1 := by rw [hρ_def, ← hr_norm]; exact hρ1
  let B_err : ℝ := (2 * Real.exp (α * lam)) * (if ρ < 1 then 1 / (1 - ρ) else ρ / (ρ - 1))
  have hB_nonneg : 0 ≤ B_err := by
    dsimp [B_err]; split_ifs with hρ_lt
    · have : 0 < 1 - ρ := sub_pos.mpr hρ_lt; positivity
    · have : 0 < ρ - 1 := sub_pos.mpr (lt_of_le_of_ne (not_lt.mp hρ_lt) hρ_ne.symm); positivity
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let η : ℝ := min (α / 2) (δ / (B_err + 1))
  have hη_pos : 0 < η := lt_min (half_pos hα) (div_pos hδ (by linarith))
  have hη_lt_α : η < α := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hα)
  have hη_B : B_err * η ≤ δ := by
    have h1 : B_err * η ≤ B_err * (δ / (B_err + 1)) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hB_nonneg
    have h2 : B_err * (δ / (B_err + 1)) ≤ δ := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
    linarith
  let ramp : ℝ → ℝ := fun j ↦ max 0 (min 1 (j / η))
  have hramp0 : ramp 0 = 0 := by simp [ramp]
  have hramp_of_ge : ∀ {j : ℝ}, η ≤ j → ramp j = 1 := fun hj ↦ by
    dsimp [ramp]; rw [min_eq_left ((one_le_div hη_pos).mpr hj), max_eq_right zero_le_one]
  let q_real : ℝ → ℝ := fun s ↦
    if stepIndex α β s = 0 then 1
    else (-1 : ℝ) ^ (stepIndex α β s - 1) * (1 - 2 * ramp (stepOffset α β s))
  let q : ℝ → ℂ := fun s ↦ (q_real s : ℂ)
  let h : ℝ → ℂ := fun s ↦ q s / nablaExp α β (lam : ℂ) (backwardJump α β s)
  have hq_abs_le : ∀ s, |q_real s| ≤ 1 := by
    intro s; dsimp [q_real]; split_ifs
    · norm_num
    · rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_le]
      have hr0' : 0 ≤ ramp (stepOffset α β s) := le_max_left _ _
      have hr1' : ramp (stepOffset α β s) ≤ 1 := max_le zero_le_one (min_le_left _ _)
      constructor <;> linarith
  let Qm : ℕ → ℝ → ℝ := fun m s ↦
    if m = 0 then 1 else (-1 : ℝ) ^ (m - 1) * (1 - 2 * ramp (s - (m : ℝ) * (α + β)))
  have hQm_cont : ∀ m : ℕ, Continuous (Qm m) := by
    intro m; dsimp [Qm]; split_ifs
    · exact continuous_const
    · exact continuous_const.mul (continuous_const.sub (continuous_const.mul
        ((continuous_const.max (continuous_const.min
          ((continuous_id.sub continuous_const).div_const η))))))
  have hq_dash : ∀ (m : ℕ) {s : ℝ}, s ∈ dashIcc α β m → q_real s = Qm m s := by
    intro m s hs
    have hsj : s - (m : ℝ) * (α + β) ∈ Set.Icc 0 α := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hs_eq : s = (m : ℝ) * (α + β) + (s - (m : ℝ) * (α + β)) := by ring
    dsimp [q_real, Qm]; conv_lhs => rw [hs_eq]
    rw [stepIndex_add_offset hα hβ m hsj, stepOffset_add_offset hα hβ m hsj]
  have hbase_eq : nablaBase α β (lam : ℂ) = (r : ℂ) := by
    rw [nablaBase_def, hr_def]; push_cast; rfl
  let φ : ℝ → ℂ := fun t ↦ nablaIntegral α β h t * nablaExp α β (lam : ℂ) t
  have hh_deriv : ∀ t ∈ timeScale α β, HasNablaDerivAt α β (nablaIntegral α β h) (h t) t := by
    intro t ht
    refine hasNablaDerivAt_nablaIntegral hα hβ ht fun m ↦ ⟨fun s ↦
      (Qm m s : ℂ) / ((r : ℂ) ^ m * Complex.exp ((lam : ℂ) * ((s - (m : ℝ) * (α + β) : ℝ) : ℂ))),
      ((Complex.continuous_ofReal.comp (hQm_cont m)).continuousOn).div
        (Continuous.continuousOn (by fun_prop))
        (fun _ _ ↦ mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr0))
          (Complex.exp_ne_zero _)),
      fun s hs ↦ by
        dsimp [h, q]; rw [hq_dash m (Set.Ioc_subset_Icc_self hs),
          nablaExp_backwardJump_of_mem_dashIoc hα hβ hs, hbase_eq],
      by rintro rfl; simp [h, q, q_real, Qm]⟩
  obtain ⟨hφ_diff, hφ_nd0⟩ := isNablaDifferentiableOn_of_hasNablaDerivAt hα hβ fun t ht ↦
    (hh_deriv t ht).mul ht
      ((isNablaSolution_iff α β (lam : ℂ) _).mp (isNablaSolution_nablaExp hα hβ hlamC) t ht)
  have hφ_nd : ∀ t ∈ timeScale α β, nablaDeriv α β φ t = (lam : ℂ) * φ t + q t := fun t ht ↦ by
    rw [hφ_nd0 t ht]; dsimp [φ, h]
    rw [div_mul_cancel₀ _ (nablaExp_ne_zero hα hβ hlamC (backwardJump_mem_timeScale hα hβ ht))]
    ring
  have hφ_has : ∀ t ∈ timeScale α β, HasNablaDerivAt α β φ (nablaDeriv α β φ t) t :=
    (isNablaDifferentiableOn_iff α β φ).mp hφ_diff
  have hq_cont_T : ContinuousOn q (timeScale α β) :=
    continuousOn_timeScale_of_piecewise hα hβ fun m ↦ ⟨fun s ↦ (Qm m s : ℂ),
      (Complex.continuous_ofReal.comp (hQm_cont m)).continuousOn,
      fun s hs ↦ by dsimp [q]; rw [hq_dash m hs]⟩
  have hφ_deriv_cont : ContinuousOn (nablaDeriv α β φ) (timeScale α β) := by
    have hcont_rhs : ContinuousOn (fun t ↦ (lam : ℂ) * φ t + q t) (timeScale α β) :=
      (continuousOn_const.mul (fun t ht ↦ HasNablaDerivAt.continuousWithinAt ht (hφ_has t ht))).add
        hq_cont_T
    exact hcont_rhs.congr hφ_nd
  have hres : ∀ t ∈ timeScale α β, ‖nablaDeriv α β φ t - (lam : ℂ) * φ t‖ ≤ 1 := by
    intro t ht; rw [hφ_nd t ht, add_sub_cancel_left]
    dsimp [q]; rw [Complex.norm_real, Real.norm_eq_abs]; exact hq_abs_le t
  obtain ⟨x, hx_sol, hx_est⟩ :=
    hK' 1 zero_lt_one φ hφ_diff (ContinuousOn.isLdContinuous hφ_deriv_cont) hres
  have hx_eq := (isNablaSolution_iff_eq_mul_nablaExp hα hβ hlamC x).mp hx_sol
  let J_dash : ℕ → ℝ := fun m ↦ (-1 / r) ^ m * ((1 - Real.exp (-α * lam)) / lam)
  let J_jump : ℕ → ℝ := fun m ↦ (-1 / r) ^ m * (β * Real.exp (-α * lam))
  let err : ℕ → ℂ := fun m ↦
    (∫ s in ((m : ℝ) * (α + β))..((m : ℝ) * (α + β) + α), h s) - (J_dash m : ℂ)
  have herr_bound : ∀ m : ℕ, ‖err m‖ ≤ (2 * (ρ ^ m)⁻¹) * η := by
    intro m; set a := (m : ℝ) * (α + β)
    have hQm_abs : ∀ s, |Qm m s| ≤ 1 := by
      intro s; dsimp [Qm]; split_ifs
      · norm_num
      · rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_le]
        have hr0' : 0 ≤ ramp (s - a) := le_max_left _ _
        have hr1' : ramp (s - a) ≤ 1 := max_le zero_le_one (min_le_left _ _)
        constructor <;> linarith
    have hQm_eq_pow : ∀ {s : ℝ}, a + η ≤ s → Qm m s = (-1 : ℝ) ^ m := by
      intro s hs; dsimp [Qm]; split_ifs with hm0
      · subst hm0; simp
      · rw [hramp_of_ge (by linarith), show (1 : ℝ) - 2 * 1 = -1 by ring,
          ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)]
    let f₁ : ℝ → ℝ := fun s ↦ Qm m s * (r ^ m)⁻¹ * Real.exp (-(s - a) * lam)
    let f₂ : ℝ → ℝ := fun s ↦ (-1 : ℝ) ^ m * (r ^ m)⁻¹ * Real.exp (-(s - a) * lam)
    have hf₁_cont : Continuous f₁ := (((hQm_cont m).mul continuous_const).mul (by fun_prop))
    have hf₂_cont : Continuous f₂ := by dsimp [f₂]; fun_prop
    have hh_eq_f₁ : (∫ s in a..(a + α), h s) = ((∫ s in a..(a + α), f₁ s : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun s hs ↦ ?_)
      rw [Set.uIoc_of_le (by linarith)] at hs
      dsimp [h, q, f₁]; rw [hq_dash m (Set.Ioc_subset_Icc_self hs),
        nablaExp_backwardJump_of_mem_dashIoc hα hβ hs, hbase_eq]
      rw [div_eq_mul_inv, mul_inv, ← Complex.exp_neg, ← mul_assoc]
      push_cast; congr 2; dsimp only [a]; push_cast; ring
    have hJ_eq_f₂ : J_dash m = ∫ s in a..(a + α), f₂ s := by
      have hshift : (∫ s in a..(a + α), f₂ s) =
          (-1 : ℝ) ^ m * (r ^ m)⁻¹ * ∫ u in (0 : ℝ)..α, Real.exp (-u * lam) := by
        dsimp [f₂]; rw [intervalIntegral.integral_const_mul]; congr 1
        simpa using intervalIntegral.integral_comp_sub_right
          (fun u : ℝ ↦ Real.exp (-u * lam)) a (a := a) (b := a + α)
      rw [hshift, integral_exp_neg_mul, ite_eq_right hlam0]; dsimp [J_dash]; rw [neg_one_div_pow]
    have herr_real : err m = ((∫ s in a..(a + α), (f₁ s - f₂ s) : ℝ) : ℂ) := by
      dsimp [err]; rw [hh_eq_f₁, hJ_eq_f₂, ← Complex.ofReal_sub,
        intervalIntegral.integral_sub (hf₁_cont.intervalIntegrable _ _)
          (hf₂_cont.intervalIntegrable _ _)]
    have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      ((hf₁_cont.sub hf₂_cont).intervalIntegrable a (a + η))
      ((hf₁_cont.sub hf₂_cont).intervalIntegrable (a + η) (a + α))
    simp only [Pi.sub_apply] at hadj
    rw [herr_real, Complex.norm_real, ← hadj]
    have htail0 : (∫ s in (a + η)..(a + α), (f₁ s - f₂ s)) = 0 := by
      have hcongr : Set.EqOn (fun s ↦ f₁ s - f₂ s) (fun _ ↦ (0 : ℝ))
          (Set.uIcc (a + η) (a + α)) := by
        intro s hs
        rw [Set.uIcc_of_le (by linarith)] at hs; dsimp [f₁, f₂]; rw [hQm_eq_pow hs.1, sub_self]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
    rw [htail0, add_zero]
    calc
      ‖∫ s in a..(a + η), (f₁ s - f₂ s)‖
          ≤ (2 * (ρ ^ m)⁻¹) * |(a + η) - a| :=
            intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
              rw [Set.uIoc_of_le (by linarith)] at hs
              have hdiff_le : |Qm m s - (-1 : ℝ) ^ m| ≤ 2 :=
                (abs_sub _ _).trans (by
                  rw [abs_pow, abs_neg, abs_one, one_pow]; linarith [hQm_abs s])
              have hexp_le : Real.exp (-(s - a) * lam) ≤ 1 :=
                Real.exp_le_one_iff.mpr (by nlinarith [hs.1, hlam_pos])
              have hr_inv_abs : |(r ^ m)⁻¹| = (ρ ^ m)⁻¹ := by
                rw [abs_inv, abs_pow, abs_of_neg hr_neg, hρ_def]
              dsimp [f₁, f₂]; rw [← sub_mul, ← sub_mul, abs_mul, abs_mul,
                hr_inv_abs, abs_of_pos (Real.exp_pos _)]
              exact (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hdiff_le (by positivity)) (by positivity)).trans
                (by simpa using mul_le_mul_of_nonneg_left hexp_le (by positivity))
      _ = (2 * (ρ ^ m)⁻¹) * η := by
            have habs : |(a + η) - a| = η := by
              have : (a + η) - a = η := by ring
              rw [this, abs_of_pos hη_pos]
            rw [habs]
  have hjump_val : ∀ m : ℕ,
      (β : ℂ) * h (((m + 1 : ℕ) : ℝ) * (α + β)) = (J_jump m : ℂ) := by
    intro m
    have hs_eq : ((m + 1 : ℕ) : ℝ) * (α + β) = ((m + 1 : ℕ) : ℝ) * (α + β) + 0 := by ring
    dsimp [h, q, q_real, J_jump]; conv_lhs => rw [hs_eq]
    rw [stepIndex_add_offset hα hβ (m + 1) (Set.left_mem_Icc.mpr hα.le),
      stepOffset_add_offset hα hβ (m + 1) (Set.left_mem_Icc.mpr hα.le),
      ite_eq_right (Nat.succ_ne_zero m), Nat.succ_sub_one, hramp0]
    conv_lhs => rw [← hs_eq]
    rw [backwardJump_of_left_endpoint_pred hα hβ (Nat.succ_pos m), Nat.succ_sub_one,
      nablaExp_add_offset hα hβ (lam : ℂ) m ⟨hα.le, le_rfl⟩, hbase_eq]
    rw [div_eq_mul_inv, mul_inv, ← Complex.exp_neg, neg_one_div_pow]
    have hexp_comm : Complex.exp (-((lam : ℂ) * (α : ℂ))) = Complex.exp (-(α : ℂ) * (lam : ℂ)) := by
      congr 1; ring
    rw [hexp_comm]; push_cast; ring
  let C_const : ℝ :=
    Real.exp (α * lam) * (r / (r + 1)) *
      ((1 - Real.exp (-α * lam)) / lam + β * Real.exp (-α * lam))
  let c₀ : ℝ := C_const - Real.exp (α * lam) * (x 0).re
  have hk_est : ∀ k : ℕ, 1 ≤ k →
      ρ ^ k * (∑ m ∈ Finset.range (k + 1), (ρ ^ m)⁻¹) ≤
        (if ρ < 1 then 1 / (1 - ρ) else ρ / (ρ - 1)) →
      |(-1 : ℝ) ^ (k + 1) * realNablaHUSConst α β lam + c₀ * r ^ k| ≤ K' + δ := by
    intro k hk1 hgeom_le; set tk : ℝ := (k : ℝ) * (α + β) + α
    have htk : tk ∈ timeScale α β := dashIcc_subset_timeScale k ⟨by linarith, le_rfl⟩
    have h_est := hx_est _ htk; rw [mul_one] at h_est
    have hexp_tk : nablaExp α β (lam : ℂ) tk = ((r ^ k * Real.exp (α * lam) : ℝ) : ℂ) := by
      dsimp [tk]; rw [nablaExp_add_offset hα hβ (lam : ℂ) k ⟨hα.le, le_rfl⟩, hbase_eq]
      push_cast; simp [mul_comm (lam : ℂ) (α : ℂ)]
    have hint_tk : nablaIntegral α β h tk =
        (((∑ m ∈ Finset.range (k + 1), J_dash m) + ∑ m ∈ Finset.range k, J_jump m : ℝ) : ℂ) +
          ∑ m ∈ Finset.range (k + 1), err m := by
      dsimp [tk]; rw [nablaIntegral_add_offset hα hβ h k ⟨hα.le, le_rfl⟩]
      have h1 : ∀ m ∈ Finset.range k,
          (∫ s in ((m : ℝ) * (α + β))..((m : ℝ) * (α + β) + α), h s) =
            (J_dash m : ℂ) + err m := fun m _ ↦ by dsimp [err]; ring
      have h2 : (∫ s in ((k : ℝ) * (α + β))..((k : ℝ) * (α + β) + α), h s) =
          (J_dash k : ℂ) + err k := by dsimp [err]; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl fun m _ ↦ hjump_val m, h2,
        Finset.sum_add_distrib, Finset.sum_range_succ, Finset.sum_range_succ]
      push_cast; ring
    have hq_ratio : (-1 / r) ≠ 1 := fun heq ↦ hr1_ne (by field_simp [hr0] at heq; linarith)
    have hmain_id : (r ^ k * Real.exp (α * lam)) *
        ((∑ m ∈ Finset.range (k + 1), J_dash m) + ∑ m ∈ Finset.range k, J_jump m) =
        (-1 : ℝ) ^ (k + 1) * realNablaHUSConst α β lam + C_const * r ^ k := by
      dsimp [J_dash, J_jump, C_const]
      rw [← Finset.sum_mul, ← Finset.sum_mul, geom_sum_eq hq_ratio (k + 1),
        geom_sum_eq hq_ratio k, hK_eq, neg_one_div_pow, neg_one_div_pow]
      have hexp_neg : Real.exp (-α * lam) = (Real.exp (α * lam))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [pow_succ (-1 : ℝ) k, pow_succ r k, hexp_neg, hr_exp]
      field_simp [hr0, hr1_ne, hlam0, hneg.ne, pow_ne_zero k hr0]; ring
    have hdiff_re : ((φ tk - x tk).re) =
        (-1 : ℝ) ^ (k + 1) * realNablaHUSConst α β lam + c₀ * r ^ k +
          (r ^ k * Real.exp (α * lam)) * (∑ m ∈ Finset.range (k + 1), err m).re := by
      have hdiff : φ tk - x tk = nablaExp α β (lam : ℂ) tk * (nablaIntegral α β h tk - x 0) := by
        dsimp [φ]; rw [hx_eq _ htk]; ring
      rw [hdiff, hexp_tk, hint_tk, Complex.re_ofReal_mul]
      simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re]
      rw [mul_sub, mul_add, hmain_id]; dsimp [c₀]; ring
    have htri : |(-1 : ℝ) ^ (k + 1) * realNablaHUSConst α β lam + c₀ * r ^ k| ≤
        |(φ tk - x tk).re| +
          |(r ^ k * Real.exp (α * lam)) * (∑ m ∈ Finset.range (k + 1), err m).re| := by
      simpa [hdiff_re, sub_add_cancel] using abs_add_le
        ((-1 : ℝ) ^ (k + 1) * realNablaHUSConst α β lam + c₀ * r ^ k +
          (r ^ k * Real.exp (α * lam)) * (∑ m ∈ Finset.range (k + 1), err m).re)
        (-(r ^ k * Real.exp (α * lam)) * (∑ m ∈ Finset.range (k + 1), err m).re)
    have hre_le : |(φ tk - x tk).re| ≤ K' := (Complex.abs_re_le_norm _).trans h_est
    have herr_sum_le :
        |(r ^ k * Real.exp (α * lam)) * (∑ m ∈ Finset.range (k + 1), err m).re| ≤ δ := by
      have hsum_norm : ‖∑ m ∈ Finset.range (k + 1), err m‖ ≤
          ∑ m ∈ Finset.range (k + 1), (2 * (ρ ^ m)⁻¹) * η :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ herr_bound m)
      have habs_rk : |r ^ k * Real.exp (α * lam)| = ρ ^ k * Real.exp (α * lam) := by
        rw [abs_mul, abs_pow, abs_of_neg hr_neg, abs_of_pos (Real.exp_pos _), hρ_def]
      rw [abs_mul, habs_rk]
      calc
        (ρ ^ k * Real.exp (α * lam)) * |(∑ m ∈ Finset.range (k + 1), err m).re|
            ≤ (ρ ^ k * Real.exp (α * lam)) * ‖∑ m ∈ Finset.range (k + 1), err m‖ :=
              mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)
        _ ≤ (ρ ^ k * Real.exp (α * lam)) *
              (∑ m ∈ Finset.range (k + 1), (2 * (ρ ^ m)⁻¹) * η) :=
              mul_le_mul_of_nonneg_left hsum_norm (by positivity)
        _ = (2 * Real.exp (α * lam) * (ρ ^ k * ∑ m ∈ Finset.range (k + 1), (ρ ^ m)⁻¹)) * η := by
              rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
        _ ≤ B_err * η := by
              dsimp [B_err]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hgeom_le (by positivity)) hη_pos.le
        _ ≤ δ := hη_B
    linarith
  by_cases hρ_lt : ρ < 1
  · have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ_lt
    have hk_unif : ∀ k : ℕ, 1 ≤ k →
        |(-1 : ℝ) ^ (k + 1) * realNablaHUSConst α β lam + c₀ * r ^ k| ≤ K' + δ := by
      intro k hk1
      have hgeom : ρ ^ k * (∑ m ∈ Finset.range (k + 1), (ρ ^ m)⁻¹) ≤ 1 / (1 - ρ) := by
        rw [geom_sum_inv_pow hρ_pos.ne' hρ_ne (k + 1)]
        have halg : ρ ^ k * (ρ * (ρ ^ (k + 1) - 1) / (ρ ^ (k + 1) * (ρ - 1))) =
            (1 - ρ ^ (k + 1)) / (1 - ρ) := by
          rw [pow_succ]; field_simp [pow_ne_zero k hρ_pos.ne', h1ρ.ne', sub_ne_zero.mpr hρ_ne]; ring
        rw [halg]; exact div_le_div_of_nonneg_right (by linarith [pow_pos hρ_pos (k + 1)]) h1ρ.le
      exact hk_est k hk1 (by rwa [ite_eq_left hρ_lt])
    have hlow : ∀ k : ℕ, 1 ≤ k → |realNablaHUSConst α β lam| - |c₀| * ρ ^ k ≤ K' + δ := by
      intro k hk1
      have h1 : |(-1 : ℝ) ^ (k + 1) * realNablaHUSConst α β lam| = |realNablaHUSConst α β lam| := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have h2 : |c₀ * r ^ k| = |c₀| * ρ ^ k := by
        rw [abs_mul, abs_pow, abs_of_neg hr_neg, hρ_def]
      have h3 : |(-1 : ℝ) ^ (k + 1) * realNablaHUSConst α β lam| - |c₀ * r ^ k| ≤
          |(-1 : ℝ) ^ (k + 1) * realNablaHUSConst α β lam + c₀ * r ^ k| := by
        simpa using abs_sub_abs_le_abs_sub
          ((-1 : ℝ) ^ (k + 1) * realNablaHUSConst α β lam) (-(c₀ * r ^ k))
      linarith [hk_unif k hk1]
    have htend : Filter.Tendsto (fun k : ℕ ↦ |realNablaHUSConst α β lam| - |c₀| * ρ ^ k)
        Filter.atTop (𝓝 |realNablaHUSConst α β lam|) := by
      simpa using tendsto_const_nhds.sub
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ_pos.le hρ_lt).const_mul |c₀|)
    exact le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨1, hlow⟩)
  · have hρ_gt : 1 < ρ := lt_of_le_of_ne (not_lt.mp hρ_lt) hρ_ne.symm
    have hρ1 : 0 < ρ - 1 := sub_pos.mpr hρ_gt
    have hB_eq : B_err = (2 * Real.exp (α * lam)) * (ρ / (ρ - 1)) := by
      dsimp [B_err]; rw [ite_eq_right hρ_lt]
    let u : ℕ → ℂ := fun m ↦ (J_dash m : ℂ) + err m + (J_jump m : ℂ)
    let C₁ : ℝ := |(1 - Real.exp (-α * lam)) / lam| + 2 * η + |β * Real.exp (-α * lam)|
    have hu_norm : ∀ m : ℕ, ‖u m‖ ≤ C₁ * (ρ⁻¹) ^ m := by
      intro m
      have habs_inv : |(-1 / r) ^ m| = (ρ⁻¹) ^ m := by
        rw [neg_one_div_pow, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_inv, abs_pow, abs_of_neg hr_neg, hρ_def, inv_pow]
      have hjd : ‖(J_dash m : ℂ)‖ = |(1 - Real.exp (-α * lam)) / lam| * (ρ⁻¹) ^ m := by
        dsimp [J_dash]; rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, habs_inv, mul_comm]
      have hjj : ‖(J_jump m : ℂ)‖ = |β * Real.exp (-α * lam)| * (ρ⁻¹) ^ m := by
        dsimp [J_jump]; rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, habs_inv, mul_comm]
      have her : ‖err m‖ ≤ (2 * η) * (ρ⁻¹) ^ m :=
        (herr_bound m).trans_eq (by rw [inv_pow]; ring)
      have htri_u : ‖u m‖ ≤ ‖(J_dash m : ℂ)‖ + ‖err m‖ + ‖(J_jump m : ℂ)‖ := by
        dsimp [u]; exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      dsimp [C₁]; linarith
    have hu_summable : Summable u :=
      ((summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hρ_gt)).mul_left
        C₁).of_norm_bounded hu_norm
    let S_inf : ℂ := ∑' m : ℕ, u m
    have hx0_eq : x 0 = S_inf := by
      have hint_lim : Filter.Tendsto (fun k : ℕ ↦ nablaIntegral α β h ((k : ℝ) * (α + β) + α))
          Filter.atTop (𝓝 S_inf) := by
        have hdecomp : ∀ k : ℕ, nablaIntegral α β h ((k : ℝ) * (α + β) + α) =
            (∑ m ∈ Finset.range k, u m) + ((J_dash k : ℂ) + err k) := by
          intro k; rw [nablaIntegral_add_offset hα hβ h k ⟨hα.le, le_rfl⟩]
          have h1 : ∀ m ∈ Finset.range k,
              (∫ s in ((m : ℝ) * (α + β))..((m : ℝ) * (α + β) + α), h s) =
                (J_dash m : ℂ) + err m := fun m _ ↦ by dsimp [err]; ring
          rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl fun m _ ↦ hjump_val m]
          dsimp [u]; simp only [Finset.sum_add_distrib]; ring
        have htail_lim : Filter.Tendsto
            (fun k : ℕ ↦ (J_dash k : ℂ) + err k) Filter.atTop (𝓝 0) := by
          refine tendsto_zero_iff_norm_tendsto_zero.mpr
            (squeeze_zero (g := fun k : ℕ ↦
                |(1 - Real.exp (-α * lam)) / lam| * (ρ ^ k)⁻¹ + 2 * (ρ ^ k)⁻¹ * η)
              (fun _ ↦ norm_nonneg _)
              (fun k ↦ (norm_add_le _ _).trans (add_le_add ?_ (herr_bound k))) ?_)
          · dsimp [J_dash]; rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, neg_one_div_pow,
              abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_inv, abs_pow,
              abs_of_neg hr_neg, hρ_def, mul_comm]
          · have hlim0 : Filter.Tendsto
                (fun k : ℕ ↦ (|(1 - Real.exp (-α * lam)) / lam| + 2 * η) * (ρ⁻¹) ^ k)
                Filter.atTop (𝓝 0) := by
              simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
                (inv_lt_one_of_one_lt₀ hρ_gt)).const_mul _
            exact hlim0.congr fun k ↦ by rw [inv_pow]; ring
        simp_rw [hdecomp]; simpa using hu_summable.hasSum.tendsto_sum_nat.add htail_lim
      have hdiff_lim : Filter.Tendsto
          (fun k : ℕ ↦ ‖nablaIntegral α β h ((k : ℝ) * (α + β) + α) - x 0‖)
          Filter.atTop (𝓝 0) := by
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
          (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
            (inv_lt_one_of_one_lt₀ hρ_gt)).const_mul (K' / Real.exp (α * lam)))
        set tk : ℝ := (k : ℝ) * (α + β) + α
        have htk : tk ∈ timeScale α β := dashIcc_subset_timeScale k ⟨by linarith, le_rfl⟩
        have h1 := hx_est _ htk; rw [mul_one] at h1
        have hdiff : φ tk - x tk = nablaExp α β (lam : ℂ) tk * (nablaIntegral α β h tk - x 0) := by
          dsimp [φ]; rw [hx_eq _ htk]; ring
        have hexp_norm : ‖nablaExp α β (lam : ℂ) tk‖ = ρ ^ k * Real.exp (α * lam) := by
          dsimp [tk]; rw [nablaExp_add_offset hα hβ (lam : ℂ) k ⟨hα.le, le_rfl⟩, hbase_eq,
            norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_neg hr_neg,
            Complex.norm_exp]; simp [Complex.ofReal_re, hρ_def, mul_comm lam α]
        rw [hdiff, norm_mul, hexp_norm] at h1
        have hpos_den : 0 < ρ ^ k * Real.exp (α * lam) := by positivity
        refine ((le_div_iff₀' hpos_den).mpr h1).trans_eq ?_
        field_simp [pow_ne_zero k hρ_pos.ne', Real.exp_ne_zero]
      exact (sub_eq_zero.mp (norm_eq_zero.mp
        (tendsto_nhds_unique (hint_lim.sub_const (x 0)).norm hdiff_lim))).symm
    set t1 : ℝ := ((1 : ℕ) : ℝ) * (α + β) + α
    have ht1 : t1 ∈ timeScale α β := dashIcc_subset_timeScale 1 ⟨by linarith, le_rfl⟩
    have h1_est := hx_est _ ht1; rw [mul_one] at h1_est
    have hsum_split : S_inf = u 0 + u 1 + ∑' m : ℕ, u (m + 2) := by
      simpa [Finset.sum_range_succ, add_assoc] using (hu_summable.sum_add_tsum_nat_add 2).symm
    have hgeom_summ := summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hρ_gt)
    have herr_tsum_summable : Summable (fun m : ℕ ↦ err (m + 2)) :=
      (hgeom_summ.mul_left (2 * η * (ρ⁻¹) ^ 2)).of_norm_bounded fun m ↦ by
        refine (herr_bound (m + 2)).trans_eq ?_
        rw [pow_add, mul_inv, ← inv_pow, ← inv_pow]; ring
    let L_tail : ℝ := (-1 / r) ^ 2 * (r / (r + 1)) *
      ((1 - Real.exp (-α * lam)) / lam + β * Real.exp (-α * lam))
    have hlin_tsum :
        (∑' m : ℕ, ((J_dash (m + 2) : ℂ) + (J_jump (m + 2) : ℂ))) = (L_tail : ℂ) := by
      have hq_lt : ‖(-1 / r : ℂ)‖ < 1 := by
        rw [Complex.norm_div, norm_neg, norm_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_neg hr_neg, one_div, ← hρ_def]
        exact inv_lt_one_of_one_lt₀ hρ_gt
      have hgeomC := summable_geometric_of_norm_lt_one hq_lt
      let c_fac : ℂ := (((1 - Real.exp (-α * lam)) / lam + β * Real.exp (-α * lam) : ℝ) : ℂ)
      have hterm : (fun m : ℕ ↦ ((J_dash (m + 2) : ℂ) + (J_jump (m + 2) : ℂ))) =
          fun m : ℕ ↦ ((-1 / r : ℂ) ^ 2 * c_fac) * (-1 / r : ℂ) ^ m := by
        ext m; dsimp [J_dash, J_jump, c_fac]; push_cast; rw [pow_add]; ring
      rw [hterm, hgeomC.tsum_mul_left, tsum_geometric_of_norm_lt_one hq_lt]
      have h1rC : (1 : ℂ) - (-1 / r : ℂ) = (((r + 1) / r : ℝ) : ℂ) := by
        push_cast; field_simp [Complex.ofReal_ne_zero.mpr hr0]; ring
      rw [h1rC]; dsimp [L_tail, c_fac]; push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hr0, Complex.ofReal_ne_zero.mpr hr1_ne]
    have hu_shift_eq : (∑' m : ℕ, u (m + 2)) = (L_tail : ℂ) + ∑' m : ℕ, err (m + 2) := by
      have h1 : Summable (fun m : ℕ ↦ (J_dash (m + 2) : ℂ) + (J_jump (m + 2) : ℂ)) :=
        ((hu_summable.comp_injective (add_left_injective 2)).sub herr_tsum_summable).congr
          fun m ↦ by dsimp [u]; ring
      have hrew : (fun m : ℕ ↦ u (m + 2)) =
          fun m : ℕ ↦ ((J_dash (m + 2) : ℂ) + (J_jump (m + 2) : ℂ)) + err (m + 2) := by
        ext m; dsimp [u]; ring
      rw [hrew, h1.tsum_add herr_tsum_summable, hlin_tsum]
    have hdiff_t1 : φ t1 - x t1 =
        (realNablaHUSConst α β lam : ℂ) -
          ((r * Real.exp (α * lam) : ℝ) : ℂ) * ∑' m : ℕ, err (m + 2) := by
      have hdiff : φ t1 - x t1 = nablaExp α β (lam : ℂ) t1 * (nablaIntegral α β h t1 - S_inf) := by
        dsimp [φ]; rw [hx_eq _ ht1, hx0_eq]; ring
      have hexp_t1 : nablaExp α β (lam : ℂ) t1 = ((r * Real.exp (α * lam) : ℝ) : ℂ) := by
        dsimp [t1]; rw [nablaExp_add_offset hα hβ (lam : ℂ) 1 ⟨hα.le, le_rfl⟩, hbase_eq]
        push_cast; simp [mul_comm (lam : ℂ) (α : ℂ)]
      have hint_t1 : nablaIntegral α β h t1 = u 0 + u 1 - (J_jump 1 : ℂ) := by
        dsimp [t1]; rw [nablaIntegral_add_offset hα hβ h 1 ⟨hα.le, le_rfl⟩, Finset.sum_range_one,
          Finset.sum_range_one, hjump_val 0]
        have h0 : (∫ s in ((0 : ℕ) : ℝ) * (α + β)..(((0 : ℕ) : ℝ) * (α + β) + α), h s) =
            (J_dash 0 : ℂ) + err 0 := by dsimp [err]; ring
        have h1 : (∫ s in ((1 : ℕ) : ℝ) * (α + β)..(((1 : ℕ) : ℝ) * (α + β) + α), h s) =
            (J_dash 1 : ℂ) + err 1 := by dsimp [err]; ring
        rw [h0, h1]; dsimp [u]; ring
      rw [hdiff, hexp_t1, hint_t1, hsum_split, hu_shift_eq]
      have halg : ((r * Real.exp (α * lam) : ℝ) : ℂ) * (-(J_jump 1 : ℂ) - (L_tail : ℂ)) =
          (realNablaHUSConst α β lam : ℂ) := by
        rw [← Complex.ofReal_neg, ← Complex.ofReal_sub, ← Complex.ofReal_mul]; congr 1
        dsimp [J_jump, L_tail]; rw [hK_eq, neg_one_div_pow]
        have hexp_neg : Real.exp (-α * lam) = (Real.exp (α * lam))⁻¹ := by
          rw [← Real.exp_neg]; congr 1; ring
        rw [hexp_neg, hr_exp]; field_simp [hr0, hr1_ne, hlam0, hneg.ne]; ring
      calc
        ((r * Real.exp (α * lam) : ℝ) : ℂ) *
            (u 0 + u 1 - (J_jump 1 : ℂ) - (u 0 + u 1 + ((L_tail : ℂ) + ∑' m : ℕ, err (m + 2)))) =
            ((r * Real.exp (α * lam) : ℝ) : ℂ) * (-(J_jump 1 : ℂ) - (L_tail : ℂ)) -
              ((r * Real.exp (α * lam) : ℝ) : ℂ) * ∑' m : ℕ, err (m + 2) := by ring
        _ = (realNablaHUSConst α β lam : ℂ) -
              ((r * Real.exp (α * lam) : ℝ) : ℂ) * ∑' m : ℕ, err (m + 2) := by rw [halg]
    have herr_tail_le :
        ‖((r * Real.exp (α * lam) : ℝ) : ℂ) * ∑' m : ℕ, err (m + 2)‖ ≤ δ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_neg hr_neg,
        abs_of_pos (Real.exp_pos _), ← hρ_def]
      have htsum_norm : ‖∑' m : ℕ, err (m + 2)‖ ≤ (2 * η * (ρ⁻¹) ^ 2) * (1 - ρ⁻¹)⁻¹ := by
        refine (norm_tsum_le_tsum_norm herr_tsum_summable.norm).trans
          ((Summable.tsum_le_tsum (fun m ↦ ?_) herr_tsum_summable.norm
            (hgeom_summ.mul_left (2 * η * (ρ⁻¹) ^ 2))).trans_eq ?_)
        · refine (herr_bound (m + 2)).trans_eq ?_; rw [pow_add, mul_inv, ← inv_pow, ← inv_pow]; ring
        · rw [hgeom_summ.tsum_mul_left,
            tsum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hρ_gt)]
      have halg : (ρ * Real.exp (α * lam)) * ((2 * η * (ρ⁻¹) ^ 2) * (1 - ρ⁻¹)⁻¹) ≤
          (2 * Real.exp (α * lam) * (ρ / (ρ - 1))) * η := by
        have heq : (ρ * Real.exp (α * lam)) * ((2 * η * (ρ⁻¹) ^ 2) * (1 - ρ⁻¹)⁻¹) =
            (2 * Real.exp (α * lam) * (1 / (ρ - 1))) * η := by
          rw [inv_eq_one_div, one_sub_div hρ_pos.ne']; field_simp [hρ_pos.ne', hρ1.ne']
        rw [heq]
        have h1le : 1 / (ρ - 1) ≤ ρ / (ρ - 1) := div_le_div_of_nonneg_right hρ_gt.le hρ1.le
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1le (by positivity)) hη_pos.le
      have hδ_bound : (2 * Real.exp (α * lam) * (ρ / (ρ - 1))) * η ≤ δ := by
        rw [← hB_eq]; exact hη_B
      exact (mul_le_mul_of_nonneg_left htsum_norm (by positivity)).trans (halg.trans hδ_bound)
    have htri1 : ‖(realNablaHUSConst α β lam : ℂ)‖ ≤
        ‖φ t1 - x t1‖ + ‖((r * Real.exp (α * lam) : ℝ) : ℂ) * ∑' m : ℕ, err (m + 2)‖ := by
      simpa [hdiff_t1, sub_add_cancel] using norm_add_le
        (φ t1 - x t1) (((r * Real.exp (α * lam) : ℝ) : ℂ) * ∑' m : ℕ, err (m + 2))
    rw [Complex.norm_real, Real.norm_eq_abs] at htri1; linarith

private lemma isBestNablaHUSConstant_abs_real_of_neg_one_sub {α β lam : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hneg : 1 - β * lam < 0)
    (hρ1 : ‖nablaBase α β (lam : ℂ)‖ ≠ 1) :
    IsBestNablaHUSConstant α β (lam : ℂ) |realNablaHUSConst α β lam| := by
  have hlamβ : lam ≠ 1 / β := fun heq ↦ by rw [heq, mul_one_div_cancel hβ.ne'] at hneg; linarith
  have hlamC : (lam : ℂ) ≠ 1 / (β : ℂ) := fun heq ↦ hlamβ (by exact_mod_cast heq)
  set ρ := (β * lam - 1)⁻¹ * Real.exp (α * lam)
  have hρ_pos : 0 < ρ := mul_pos (inv_pos.mpr (by linarith)) (Real.exp_pos _)
  have hρ_norm : ‖nablaBase α β (lam : ℂ)‖ = ρ := norm_nablaBase_of_neg_one_sub hneg
  rw [isBestNablaHUSConstant_iff]
  refine ⟨?_, fun K' hK' ↦ abs_realNablaHUSConst_le_of_hasNablaHUSConstant hα hβ hneg hρ1 hK'⟩
  change HasNablaHUSConstant α β (lam : ℂ) |realNablaHUSConst α β lam|
  rcases lt_or_gt_of_ne (hρ_norm ▸ hρ1) with hlt | hgt
  · have h1 := theorem_4_3_lt_one hα hβ hlamC (hρ_norm ▸ hρ_pos) (hρ_norm ▸ hlt)
    rwa [hρ_norm, (theorem_4_4_neg_one_sub hα hβ hneg).2 hρ_pos hlt] at h1
  · have h1 := theorem_4_3_gt_one hα hβ hlamC (hρ_norm ▸ hgt)
    have hpos : 0 < realNablaHUSConst α β lam := by
      rw [← (theorem_4_4_neg_one_sub hα hβ hneg).1 hgt]
      exact complexNablaHUSConstGtOne_pos hα hβ hgt _
    rwa [hρ_norm, (theorem_4_4_neg_one_sub hα hβ hneg).1 hgt, ← abs_of_pos hpos] at h1

private lemma isBestNablaHUSConstant_real_of_neg_one_sub_gt_one {α β lam : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hneg : 1 - β * lam < 0)
    (hρ_gt : 1 < (β * lam - 1)⁻¹ * Real.exp (α * lam)) :
    IsBestNablaHUSConstant α β (lam : ℂ) (realNablaHUSConst α β lam) := by
  have hρ_norm := norm_nablaBase_of_neg_one_sub (α := α) hneg
  have hpos : 0 < realNablaHUSConst α β lam := by
    rw [← (theorem_4_4_neg_one_sub hα hβ hneg).1 hρ_gt]
    exact complexNablaHUSConstGtOne_pos hα hβ hρ_gt _
  have hbest := isBestNablaHUSConstant_abs_real_of_neg_one_sub hα hβ hneg (hρ_norm ▸ hρ_gt.ne')
  rwa [abs_of_pos hpos] at hbest

private lemma not_hus_of_mul_exp_eq_neg_one {α β lam : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hlamβ : lam ≠ 1 / β)
    (heq : (1 - β * lam)⁻¹ * Real.exp (α * lam) = -1) :
    ¬ IsNablaHyersUlamStable α β (lam : ℂ) :=
  theorem_4_3_eq_one hα hβ (fun hC ↦ hlamβ (by exact_mod_cast hC))
    (by rw [norm_nablaBase_ofReal_abs, heq, abs_neg, abs_one])

private lemma neg_one_sub_mul_exp_eq_neg_one_iff_w {α β lam : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hlamβ : lam ≠ 1 / β) :
    (1 - β * lam)⁻¹ * Real.exp (α * lam) = -1 ↔
      (α / β - α * lam) * Real.exp (α / β - α * lam) = -(α / β) * Real.exp (α / β) := by
  have h1β : 1 - β * lam ≠ 0 := fun h0 ↦ hlamβ (by
    have : β * lam = 1 := by linarith
    field_simp [hβ.ne']; linarith)
  have hexp_split : Real.exp (α / β - α * lam) = Real.exp (α / β) * (Real.exp (α * lam))⁻¹ := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg]
  rw [inv_mul_eq_iff_eq_mul₀ h1β, hexp_split]
  constructor <;> intro h
  · have h' : Real.exp (α * lam) = -(1 - β * lam) := by linarith
    rw [h']; field_simp [hα.ne', hβ.ne']
  · have h' : Real.exp (α * lam) ≠ 0 := Real.exp_ne_zero _
    field_simp [hα.ne', hβ.ne', h'] at h; linarith

private lemma one_lt_norm_nablaBase_of_mul_exp_gt {α β lam : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hgt : 1 / β < lam)
    (hprod : Real.exp (-1) < (α / β) * Real.exp (α / β) ∨
      ((α / β) * Real.exp (α / β) = Real.exp (-1) ∧ α * lam - α / β ≠ 1)) :
    1 < (β * lam - 1)⁻¹ * Real.exp (α * lam) := by
  have hblam : 0 < β * lam - 1 := by
    have : 1 < lam * β := (div_lt_iff₀ hβ).mp hgt; nlinarith
  set u : ℝ := α * lam - α / β
  have hu_pos : 0 < u := by
    dsimp [u]; rw [sub_pos, div_lt_iff₀ hβ]; have := (div_lt_iff₀ hβ).mp hgt; nlinarith
  have h_id : (β * lam - 1)⁻¹ * Real.exp (α * lam) =
      ((α / β) * Real.exp (α / β)) * (Real.exp u / u) := by
    have hu_eq : u = (α / β) * (β * lam - 1) := by dsimp [u]; field_simp [hβ.ne']
    have hexp_eq : Real.exp (α * lam) = Real.exp (α / β) * Real.exp u := by
      rw [← Real.exp_add]; congr 1; dsimp [u]; ring
    rw [hexp_eq, hu_eq]; field_simp [hα.ne', hβ.ne', hblam.ne']
  have h_exp_div : Real.exp 1 ≤ Real.exp u / u := by
    have h1 : u ≤ Real.exp (u - 1) := by linarith [Real.add_one_le_exp (u - 1)]
    have h2 : Real.exp (u - 1) = Real.exp u / Real.exp 1 := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, div_eq_mul_inv]
    rw [h2, le_div_iff₀ (Real.exp_pos 1)] at h1
    exact (le_div_iff₀ hu_pos).mpr (by linarith)
  rw [h_id]
  rcases hprod with hstrict | ⟨heq, hu1⟩
  · calc
      (1 : ℝ) = Real.exp (-1) * Real.exp 1 := by rw [← Real.exp_add]; simp
      _ < ((α / β) * Real.exp (α / β)) * Real.exp 1 :=
        mul_lt_mul_of_pos_right hstrict (Real.exp_pos 1)
      _ ≤ ((α / β) * Real.exp (α / β)) * (Real.exp u / u) :=
        mul_le_mul_of_nonneg_left h_exp_div (by positivity)
  · have h_lt_exp : u < Real.exp (u - 1) := by
      have h1 := Real.add_one_lt_exp (sub_ne_zero.mpr hu1); linarith
    have h2 : Real.exp (u - 1) = Real.exp u / Real.exp 1 := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, div_eq_mul_inv]
    rw [h2, lt_div_iff₀ (Real.exp_pos 1)] at h_lt_exp
    have h_strict_u : Real.exp 1 < Real.exp u / u := (lt_div_iff₀ hu_pos).mpr (by linarith)
    rw [heq]
    calc
      (1 : ℝ) = Real.exp (-1) * Real.exp 1 := by rw [← Real.exp_add]; simp
      _ < Real.exp (-1) * (Real.exp u / u) := mul_lt_mul_of_pos_left h_strict_u (Real.exp_pos _)

private lemma pos_mul_exp_strictMono :
    StrictMonoOn (fun x : ℝ ↦ x * Real.exp x) (Set.Ioi 0) :=
  fun _ hx _ _ hxy ↦
    mul_lt_mul'' hxy (Real.exp_lt_exp.mpr hxy) (Set.mem_Ioi.mp hx).le (Real.exp_pos _).le

private lemma div_rel_lambertW_exp_neg_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    let w₀ := Real.lambertW (Real.exp (-1))
    (β < α / w₀ ↔ Real.exp (-1) < (α / β) * Real.exp (α / β)) ∧
      (β = α / w₀ ↔ (α / β) * Real.exp (α / β) = Real.exp (-1)) ∧
      (α / w₀ < β ↔ (α / β) * Real.exp (α / β) < Real.exp (-1)) := by
  dsimp only; set w₀ := Real.lambertW (Real.exp (-1))
  have hw₀_pos : 0 < w₀ := Real.lambertW_pos (Real.exp_pos _)
  have hw₀_eq : w₀ * Real.exp w₀ = Real.exp (-1) :=
    Real.lambertW_mul_exp (by linarith [Real.exp_pos (-1)])
  have hu_pos : 0 < α / β := div_pos hα hβ
  have hmono := pos_mul_exp_strictMono
  have h_lt : w₀ < α / β ↔ β < α / w₀ := by
    rw [lt_div_iff₀ hβ, lt_div_iff₀ hw₀_pos, mul_comm w₀ β]
  have h_eq : α / β = w₀ ↔ β = α / w₀ := by
    rw [div_eq_iff hβ.ne', eq_div_iff hw₀_pos.ne', eq_comm, mul_comm β w₀]
  have h_gt : α / β < w₀ ↔ α / w₀ < β := by
    rw [div_lt_iff₀ hβ, div_lt_iff₀ hw₀_pos, mul_comm β w₀]
  rw [← hw₀_eq, ← h_lt, ← h_eq, ← h_gt]
  exact ⟨(hmono.lt_iff_lt hw₀_pos hu_pos).symm,
    ⟨fun h ↦ by rw [h], fun h ↦ hmono.injOn hu_pos hw₀_pos h⟩,
    (hmono.lt_iff_lt hu_pos hw₀_pos).symm⟩

private lemma large_gap_c_bounds {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hβ_gt : α / Real.lambertW (Real.exp (-1)) < β) :
    -Real.exp (-1) < -(α / β) * Real.exp (α / β) ∧ -(α / β) * Real.exp (α / β) < 0 := by
  have hprod_lt : (α / β) * Real.exp (α / β) < Real.exp (-1) :=
    (div_rel_lambertW_exp_neg_one hα hβ).2.2.1 hβ_gt
  have hp : 0 < (α / β) * Real.exp (α / β) := by positivity
  exact ⟨by linarith, by linarith⟩

private lemma large_gap_crit_order {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hβ_gt : α / Real.lambertW (Real.exp (-1)) < β) :
    1 / β < nablaCritLambdaZero α β ∧ nablaCritLambdaZero α β < nablaCritLambdaNegOne α β := by
  obtain ⟨hc1, hc2⟩ := large_gap_c_bounds hα hβ hβ_gt
  have hW0_neg : Real.lambertW (-(α / β) * Real.exp (α / β)) < 0 := by
    rw [← Real.lambertW_zero]
    exact Real.lambertW_strictMonoOn (Set.mem_Ici.mpr hc1.le)
      (Set.mem_Ici.mpr (by linarith [Real.exp_pos (-1)])) hc2
  have hW_lt := Real.lambertWNeg_lt_lambertW hc1 hc2
  rw [nablaCritLambdaZero, nablaCritLambdaNegOne]
  exact ⟨by have : (1 / α) * Real.lambertW (-(α / β) * Real.exp (α / β)) < 0 :=
      mul_neg_of_pos_of_neg (one_div_pos.mpr hα) hW0_neg; linarith,
    by have := mul_lt_mul_of_pos_left hW_lt (one_div_pos.mpr hα); linarith⟩

private lemma isBestNablaHUSConstant_inv_abs_of_lt_inv_beta {α β lam : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hlam : lam ∈ Set.Iio 0 ∪ Set.Ioo 0 (1 / β)) :
    IsBestNablaHUSConstant α β (lam : ℂ) (1 / |lam|) := by
  rcases hlam with hneg | ⟨hpos0, hlt⟩
  · have hneg' : lam < 0 := hneg
    exact isBestNablaHUSConstant_inv_abs_of_pos_one_sub hα hβ hneg'.ne (by nlinarith)
  · exact isBestNablaHUSConstant_inv_abs_of_pos_one_sub hα hβ hpos0.ne'
      (by have : lam * β < 1 := (lt_div_iff₀ hβ).mp hlt; nlinarith)

/-- Theorem 4.2 (1)(a): in the small-gap regime
`0 < β < α / W_0(e⁻¹)`, for `λ ∈ (-∞, 0) ∪ (0, 1/β)`, `x^∇(t) = λ x(t)` is Hyers–Ulam stable
with best HUS constant `1 / |λ|`. -/
theorem theorem_4_2_small_gap_a {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (_hβ_lt : β < α / Real.lambertW (Real.exp (-1)))
    (hlam : lam ∈ Set.Iio 0 ∪ Set.Ioo 0 (1 / β)) :
    IsBestNablaHUSConstant α β (lam : ℂ) (1 / |lam|) :=
  isBestNablaHUSConstant_inv_abs_of_lt_inv_beta hα hβ hlam

/-- Theorem 4.2 (1)(b): in the small-gap regime
`0 < β < α / W_0(e⁻¹)`, at `λ = 0`, `x^∇(t) = λ x(t)` is not Hyers–Ulam stable. -/
theorem theorem_4_2_small_gap_b {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (_hβ_lt : β < α / Real.lambertW (Real.exp (-1))) (hlam : lam = 0) :
    ¬ IsNablaHyersUlamStable α β (lam : ℂ) := by
  subst hlam; simpa using not_hus_of_zero hα hβ

/-- Theorem 4.2 (1)(c): in the small-gap regime
`0 < β < α / W_0(e⁻¹)`, for `λ ∈ (1/β, ∞)`, `x^∇(t) = λ x(t)` is Hyers–Ulam stable with best
HUS constant `realNablaHUSConst α β lam`. -/
theorem theorem_4_2_small_gap_c {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hβ_lt : β < α / Real.lambertW (Real.exp (-1))) (hlam : lam ∈ Set.Ioi (1 / β)) :
    IsBestNablaHUSConstant α β (lam : ℂ) (realNablaHUSConst α β lam) :=
  isBestNablaHUSConstant_real_of_neg_one_sub_gt_one hα hβ
    (by have : 1 < lam * β := (div_lt_iff₀ hβ).mp hlam; nlinarith)
    (one_lt_norm_nablaBase_of_mul_exp_gt hα hβ hlam
      (Or.inl ((div_rel_lambertW_exp_neg_one hα hβ).1.1 hβ_lt)))

/-- Theorem 4.2 (2)(a): in the critical-gap regime
`β = α / W_0(e⁻¹)`, for `λ ∈ (-∞, 0) ∪ (0, W_0(e⁻¹)/α)`, `x^∇(t) = λ x(t)` is Hyers–Ulam stable
with best HUS constant `1 / |λ|`. -/
theorem theorem_4_2_crit_gap_a {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hβ_eq : β = α / Real.lambertW (Real.exp (-1)))
    (hlam : lam ∈ Set.Iio 0 ∪ Set.Ioo 0 (Real.lambertW (Real.exp (-1)) / α)) :
    IsBestNablaHUSConstant α β (lam : ℂ) (1 / |lam|) := by
  have hinv : Real.lambertW (Real.exp (-1)) / α = 1 / β := by
    rw [hβ_eq]; field_simp [hα.ne', (Real.lambertW_pos (Real.exp_pos (-1))).ne']
  rw [hinv] at hlam; exact isBestNablaHUSConstant_inv_abs_of_lt_inv_beta hα hβ hlam

/-- Theorem 4.2 (2)(b): in the critical-gap regime
`β = α / W_0(e⁻¹)`, at `λ = 0` and at `λ = (1/α)(1 + W_0(e⁻¹))`, `x^∇(t) = λ x(t)` is not
Hyers–Ulam stable. -/
theorem theorem_4_2_crit_gap_b {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hβ_eq : β = α / Real.lambertW (Real.exp (-1)))
    (hlam : lam = 0 ∨ lam = (1 / α) * (1 + Real.lambertW (Real.exp (-1)))) :
    ¬ IsNablaHyersUlamStable α β (lam : ℂ) := by
  rcases hlam with rfl | rfl
  · simpa using not_hus_of_zero hα hβ
  · set w₀ := Real.lambertW (Real.exp (-1))
    have hw₀_pos : 0 < w₀ := Real.lambertW_pos (Real.exp_pos _)
    have hw₀_eq : w₀ * Real.exp w₀ = Real.exp (-1) :=
      Real.lambertW_mul_exp (by linarith [Real.exp_pos (-1)])
    have hlamβ : (1 / α) * (1 + w₀) ≠ 1 / β := by
      rw [hβ_eq]; intro heq
      have h1 : (1 + w₀) / α = w₀ / α := by
        convert heq using 1 <;> field_simp [hα.ne', hw₀_pos.ne']
      linarith [(div_left_inj₀ hα.ne').mp h1]
    refine not_hus_of_mul_exp_eq_neg_one hα hβ hlamβ ?_
    rw [neg_one_sub_mul_exp_eq_neg_one_iff_w hα hβ hlamβ]
    have hw_eq : α / β - α * ((1 / α) * (1 + w₀)) = -1 := by
      rw [hβ_eq]; field_simp [hα.ne', hw₀_pos.ne']; ring
    have hu_eq : α / β = w₀ := by rw [hβ_eq]; field_simp [hα.ne', hw₀_pos.ne']
    rw [hw_eq, hu_eq]; linarith [hw₀_eq]

/-- Theorem 4.2 (2)(c): in the critical-gap regime
`β = α / W_0(e⁻¹)`, for `λ ∈ (W_0(e⁻¹)/α, (1/α)(1 + W_0(e⁻¹))) ∪ ((1/α)(1 + W_0(e⁻¹)), ∞)`,
`x^∇(t) = λ x(t)` is Hyers–Ulam stable with best HUS constant `realNablaHUSConst α β lam`. -/
theorem theorem_4_2_crit_gap_c {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hβ_eq : β = α / Real.lambertW (Real.exp (-1)))
    (hlam : lam ∈
      Set.Ioo (Real.lambertW (Real.exp (-1)) / α) ((1 / α) * (1 + Real.lambertW (Real.exp (-1)))) ∪
        Set.Ioi ((1 / α) * (1 + Real.lambertW (Real.exp (-1))))) :
    IsBestNablaHUSConstant α β (lam : ℂ) (realNablaHUSConst α β lam) := by
  set w₀ := Real.lambertW (Real.exp (-1))
  have hw₀_pos : 0 < w₀ := Real.lambertW_pos (Real.exp_pos _)
  have hinv : w₀ / α = 1 / β := by rw [hβ_eq]; field_simp [hα.ne', hw₀_pos.ne']
  have hcrit_gt : 1 / β < (1 / α) * (1 + w₀) := by rw [← hinv]; field_simp [hα.ne']; linarith
  have hgt : 1 / β < lam ∧ lam ≠ (1 / α) * (1 + w₀) := by
    rcases hlam with ⟨h1, h2⟩ | h1
    · exact ⟨hinv ▸ h1, h2.ne⟩
    · exact ⟨hcrit_gt.trans h1, h1.ne'⟩
  have hu1 : α * lam - α / β ≠ 1 := by
    intro heq; apply hgt.2
    have hdiv : α / (α / w₀) = w₀ := by field_simp [hα.ne', hw₀_pos.ne']
    have h1 : α * lam - w₀ = 1 := by rwa [hβ_eq, hdiv] at heq
    field_simp [hα.ne']; linarith
  exact isBestNablaHUSConstant_real_of_neg_one_sub_gt_one hα hβ
    (by have : 1 < lam * β := (div_lt_iff₀ hβ).mp hgt.1; nlinarith)
    (one_lt_norm_nablaBase_of_mul_exp_gt hα hβ hgt.1
      (Or.inr ⟨(div_rel_lambertW_exp_neg_one hα hβ).2.1.1 hβ_eq, hu1⟩))

/-- Theorem 4.2 (3)(a): in the large-gap regime
`β > α / W_0(e⁻¹)`, for `λ ∈ (-∞, 0) ∪ (0, 1/β)`, `x^∇(t) = λ x(t)` is Hyers–Ulam stable with
best HUS constant `1 / |λ|`. -/
theorem theorem_4_2_large_gap_a {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (_hβ_gt : α / Real.lambertW (Real.exp (-1)) < β)
    (hlam : lam ∈ Set.Iio 0 ∪ Set.Ioo 0 (1 / β)) :
    IsBestNablaHUSConstant α β (lam : ℂ) (1 / |lam|) :=
  isBestNablaHUSConstant_inv_abs_of_lt_inv_beta hα hβ hlam

/-- Theorem 4.2 (3)(b): in the large-gap regime
`β > α / W_0(e⁻¹)`, at `λ = 0`, `λ = λ̂_0`, and `λ = λ̂_{-1}`, `x^∇(t) = λ x(t)` is not
Hyers–Ulam stable. -/
theorem theorem_4_2_large_gap_b {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hβ_gt : α / Real.lambertW (Real.exp (-1)) < β)
    (hlam : lam = 0 ∨ lam = nablaCritLambdaZero α β ∨ lam = nablaCritLambdaNegOne α β) :
    ¬ IsNablaHyersUlamStable α β (lam : ℂ) := by
  rcases hlam with rfl | hcrit
  · simpa using not_hus_of_zero hα hβ
  · obtain ⟨h0_gt, h_lt⟩ := large_gap_crit_order hα hβ hβ_gt
    obtain ⟨hc1, hc2⟩ := large_gap_c_bounds hα hβ hβ_gt
    have hlamβ : lam ≠ 1 / β := by
      rcases hcrit with rfl | rfl
      · exact h0_gt.ne'
      · exact (h0_gt.trans h_lt).ne'
    refine not_hus_of_mul_exp_eq_neg_one hα hβ hlamβ ?_
    rw [neg_one_sub_mul_exp_eq_neg_one_iff_w hα hβ hlamβ]
    rcases hcrit with rfl | rfl
    · have hw : α / β - α * nablaCritLambdaZero α β =
          Real.lambertW (-(α / β) * Real.exp (α / β)) := by
        rw [nablaCritLambdaZero]; field_simp [hα.ne', hβ.ne']; ring
      rw [hw]; exact Real.lambertW_mul_exp hc1.le
    · have hw : α / β - α * nablaCritLambdaNegOne α β =
          Real.lambertWNeg (-(α / β) * Real.exp (α / β)) := by
        rw [nablaCritLambdaNegOne]; field_simp [hα.ne', hβ.ne']; ring
      rw [hw]; exact Real.lambertWNeg_mul_exp hc1.le hc2

/-- Theorem 4.2 (3)(c): in the large-gap regime
`β > α / W_0(e⁻¹)`, for `λ ∈ (1/β, λ̂_0) ∪ (λ̂_0, λ̂_{-1}) ∪ (λ̂_{-1}, ∞)`, `x^∇(t) = λ x(t)` is
Hyers–Ulam stable with best HUS constant `|realNablaHUSConst α β lam|`. -/
theorem theorem_4_2_large_gap_c {α β lam : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hβ_gt : α / Real.lambertW (Real.exp (-1)) < β)
    (hlam : lam ∈
      Set.Ioo (1 / β) (nablaCritLambdaZero α β) ∪
        Set.Ioo (nablaCritLambdaZero α β) (nablaCritLambdaNegOne α β) ∪
        Set.Ioi (nablaCritLambdaNegOne α β)) :
    IsBestNablaHUSConstant α β (lam : ℂ) |realNablaHUSConst α β lam| := by
  obtain ⟨h0_gt, h_lt⟩ := large_gap_crit_order hα hβ hβ_gt
  obtain ⟨hc1, hc2⟩ := large_gap_c_bounds hα hβ hβ_gt
  have hgt : 1 / β < lam ∧ lam ≠ nablaCritLambdaZero α β ∧ lam ≠ nablaCritLambdaNegOne α β := by
    rcases hlam with (⟨h1, h2⟩ | ⟨h1, h2⟩) | h1
    · exact ⟨h1, h2.ne, (h2.trans h_lt).ne⟩
    · exact ⟨h0_gt.trans h1, h1.ne', h2.ne⟩
    · exact ⟨(h0_gt.trans h_lt).trans h1, (h_lt.trans h1).ne', h1.ne'⟩
  have hlamβ : lam ≠ 1 / β := hgt.1.ne'
  have hneg : 1 - β * lam < 0 := by
    have : 1 < lam * β := (div_lt_iff₀ hβ).mp hgt.1; nlinarith
  have hρ1 : ‖nablaBase α β (lam : ℂ)‖ ≠ 1 := by
    intro heq; rw [norm_nablaBase_ofReal_abs, abs_eq zero_le_one] at heq
    rcases heq with hpos1 | hneg1
    · have : (1 - β * lam)⁻¹ * Real.exp (α * lam) < 0 :=
        mul_neg_of_neg_of_pos (inv_lt_zero.mpr hneg) (Real.exp_pos _)
      linarith
    · rw [neg_one_sub_mul_exp_eq_neg_one_iff_w hα hβ hlamβ] at hneg1
      rcases (Real.mul_exp_eq_iff_of_neg_exp_neg_one_lt hc1 hc2 _).mp hneg1 with hw0 | hw1
      · apply hgt.2.1; rw [nablaCritLambdaZero]
        have h1 : α * lam = α / β - Real.lambertW (-(α / β) * Real.exp (α / β)) := by linarith
        field_simp [hα.ne', hβ.ne'] at h1 ⊢; linarith
      · apply hgt.2.2; rw [nablaCritLambdaNegOne]
        have h1 : α * lam = α / β - Real.lambertWNeg (-(α / β) * Real.exp (α / β)) := by linarith
        field_simp [hα.ne', hβ.ne'] at h1 ⊢; linarith
  exact isBestNablaHUSConstant_abs_real_of_neg_one_sub hα hβ hneg hρ1

end Papers.arxiv_2606_02635
