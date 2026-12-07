module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nimai Sarkar, Gobinda Ghosh, "Kernel-Type
   Fractional Extensions of Reverse Callebaut, Rogers Hölder and Cauchy Schwarz Inequalities on
   Time Scales", arXiv:2607.22670v1, https://arxiv.org/abs/2607.22670v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.TimeScales.Integral
public import Mathlib.Analysis.MeanInequalities

/-!
# Definitions, Reverse Young Lemmas, and Kernel Operator API

Foundational definitions and operator properties for Nimai Sarkar and Gobinda Ghosh,
*Kernel-Type Fractional Extensions of Reverse Callebaut, Rogers Hölder and Cauchy Schwarz
Inequalities on Time Scales* (`arXiv:2607.22670v1`, Sections 2–3):
1. **Kernel-type diamond-alpha operator & weights**: `kernelDiamondAlphaIntegral`
   ($\mathcal{I}_K^\alpha h(t) = \int_a^t K(t, s) h(s) \diamond_\alpha s$), `kernelWeight`
   ($\Omega_t(s) = K(t, s) |w(s)|$), `reverseYoungLowerWeight`
   ($\beta = \min\{1 - \delta, \delta\}$), `reverseYoungUpperWeight`
   ($\gamma = \max\{1 - \delta, \delta\}$), `kantorovichRatio` ($K(h) = (h + 1)^2 / (4 h)$), and
   `boundedHolderGapFactor` ($\Lambda$).
2. **Preliminary reverse Young inequalities**: `lemma_2_1_reverse_young`,
   `lemma_2_2_bounded_reverse_young`, and `lemma_2_3_kantorovich_reverse_young`.
3. **Linearity, monotonicity, integrability & iterated-product identities** for
   `kernelDiamondAlphaIntegral`.

## Main declarations

`Papers.arxiv_2607_22670.kernelDiamondAlphaIntegral`,
`Papers.arxiv_2607_22670.kernelWeight`,
`Papers.arxiv_2607_22670.reverseYoungLowerWeight`,
`Papers.arxiv_2607_22670.reverseYoungUpperWeight`,
`Papers.arxiv_2607_22670.kantorovichRatio`,
`Papers.arxiv_2607_22670.boundedHolderGapFactor`,
`Papers.arxiv_2607_22670.lemma_2_1_reverse_young`,
`Papers.arxiv_2607_22670.lemma_2_2_bounded_reverse_young`,
`Papers.arxiv_2607_22670.lemma_2_3_kantorovich_reverse_young`,
`Papers.arxiv_2607_22670.iterated_kernelWeight_product`.

## Source correspondence

* `main.tex` (Section 2, lines 155–238; Section 3, lines 241–255):
  * Lemma 2.1 (`main.tex:158-173`): `lemma_2_1_reverse_young`
  * Lemma 2.2 (`main.tex:177-188`): `lemma_2_2_bounded_reverse_young`
  * Kantorovich ratio (`main.tex:190-195`): `kantorovichRatio`
  * Lemma 2.3 (`main.tex:197-213`): `lemma_2_3_kantorovich_reverse_young`
  * Kernel-type diamond-$\alpha$ integral operator (`main.tex:215-228`):
    `kernelDiamondAlphaIntegral`
  * Auxiliary weight $\Omega_t(s)$ (`main.tex:246`): `kernelWeight`
-/

public section

open Filter MeasureTheory Set

namespace Papers.arxiv_2607_22670

/-! ### 1. Core Definitions -/

section CoreDefinitions

/-- The kernel-type diamond-$\alpha$ integral operator
$\mathcal{I}_K^\alpha h(t) = \int_a^t K(t, s) h(s) \diamond_\alpha s$ on a time scale `𝕋`. -/
@[expose] noncomputable def kernelDiamondAlphaIntegral (𝕋 : TimeScale) (α a : ℝ)
    (K : ℝ → ℝ → ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  𝕋.diamondAlphaIntegral α a t (fun s ↦ K t s * h s)

/-- Definitional expansion of `kernelDiamondAlphaIntegral`. -/
theorem kernelDiamondAlphaIntegral_def (𝕋 : TimeScale) (α a : ℝ) (K : ℝ → ℝ → ℝ)
    (h : ℝ → ℝ) (t : ℝ) :
    kernelDiamondAlphaIntegral 𝕋 α a K h t =
      𝕋.diamondAlphaIntegral α a t (fun s ↦ K t s * h s) := rfl

/-- The kernel-weighted measure density $\Omega_t(s) = K(t, s) |w(s)|$. -/
@[expose] def kernelWeight (K : ℝ → ℝ → ℝ) (w : ℝ → ℝ) (t s : ℝ) : ℝ :=
  K t s * |w s|

/-- Definitional expansion of `kernelWeight`. -/
@[simp, grind =]
theorem kernelWeight_def (K : ℝ → ℝ → ℝ) (w : ℝ → ℝ) (t s : ℝ) :
    kernelWeight K w t s = K t s * |w s| := rfl

/-- The lower reverse Young weight $\beta = \min\{1 - \delta, \delta\}$. -/
@[expose] def reverseYoungLowerWeight (δ : ℝ) : ℝ :=
  min (1 - δ) δ

/-- Definitional expansion of `reverseYoungLowerWeight`. -/
@[simp, grind =]
theorem reverseYoungLowerWeight_def (δ : ℝ) :
    reverseYoungLowerWeight δ = min (1 - δ) δ := rfl

/-- The upper reverse Young weight $\gamma = \max\{1 - \delta, \delta\}$. -/
@[expose] def reverseYoungUpperWeight (δ : ℝ) : ℝ :=
  max (1 - δ) δ

/-- Definitional expansion of `reverseYoungUpperWeight`. -/
@[simp, grind =]
theorem reverseYoungUpperWeight_def (δ : ℝ) :
    reverseYoungUpperWeight δ = max (1 - δ) δ := rfl

/-- The Kantorovich ratio $K(h) = \frac{(h + 1)^2}{4 h}$. -/
@[expose] noncomputable def kantorovichRatio (h : ℝ) : ℝ :=
  (h + 1) ^ 2 / (4 * h)

/-- Definitional expansion of `kantorovichRatio`. -/
theorem kantorovichRatio_def (h : ℝ) :
    kantorovichRatio h = (h + 1) ^ 2 / (4 * h) := rfl

/-- The oscillation constant
$\Lambda = \max\{(M/m)^{p/2}, (N/n)^{q/2}\} - \min\{(m/M)^{p/2}, (n/N)^{q/2}\}$
appearing in the bounded reverse Rogers--Hölder inequality. -/
@[expose] noncomputable def boundedHolderGapFactor (p q m M n N : ℝ) : ℝ :=
  max ((M / m) ^ (p / 2)) ((N / n) ^ (q / 2)) - min ((m / M) ^ (p / 2)) ((n / N) ^ (q / 2))

/-- Definitional expansion of `boundedHolderGapFactor`. -/
theorem boundedHolderGapFactor_def (p q m M n N : ℝ) :
    boundedHolderGapFactor p q m M n N =
      max ((M / m) ^ (p / 2)) ((N / n) ^ (q / 2)) -
        min ((m / M) ^ (p / 2)) ((n / N) ^ (q / 2)) := rfl

end CoreDefinitions

/-! ### 2. Preliminary Reverse Young Inequalities (Section 2) -/

section PreliminaryInequalities

private lemma log_le_sub_one {x : ℝ} (hx : 0 < x) : Real.log x ≤ x - 1 := by
  have h := Real.add_one_le_exp (Real.log x)
  rw [Real.exp_log hx] at h
  linarith

private lemma reverse_young_of_le_half {Φ Ψ δ : ℝ} (hΦ : 0 ≤ Φ) (hΨ : 0 ≤ Ψ)
    (hδ0 : 0 ≤ δ) (hδhalf : δ ≤ 1 / 2) :
    reverseYoungLowerWeight δ * (√Φ - √Ψ) ^ 2 ≤
      (1 - δ) * Φ + δ * Ψ - Φ ^ (1 - δ) * Ψ ^ δ ∧
    (1 - δ) * Φ + δ * Ψ - Φ ^ (1 - δ) * Ψ ^ δ ≤
      reverseYoungUpperWeight δ * (√Φ - √Ψ) ^ 2 := by
  have hβ : reverseYoungLowerWeight δ = δ := min_eq_right (by linarith)
  have hγ : reverseYoungUpperWeight δ = 1 - δ := max_eq_left (by linarith)
  rw [hβ, hγ]
  rcases eq_or_lt_of_le hδ0 with rfl | hδ_pos
  · simp only [sub_zero, one_mul, zero_mul, add_zero, Real.rpow_one, Real.rpow_zero,
      mul_one, sub_self]
    exact ⟨le_rfl, sq_nonneg _⟩
  have h1d : 0 < 1 - δ := by linarith
  have h1d_ne : 1 - δ ≠ 0 := h1d.ne'
  rcases eq_or_lt_of_le hΦ with rfl | hΦ_pos
  · rw [Real.zero_rpow h1d_ne, zero_mul, mul_zero, zero_add, sub_zero, Real.sqrt_zero,
      zero_sub, neg_sq, Real.sq_sqrt hΨ]
    exact ⟨le_rfl, mul_le_mul_of_nonneg_right (by linarith) hΨ⟩
  rcases eq_or_lt_of_le hΨ with rfl | hΨ_pos
  · rw [Real.zero_rpow hδ_pos.ne', mul_zero, mul_zero, add_zero, sub_zero, Real.sqrt_zero,
      sub_zero, Real.sq_sqrt hΦ_pos.le]
    exact ⟨mul_le_mul_of_nonneg_right (by linarith) hΦ_pos.le, le_rfl⟩
  have hsq : (√Φ - √Ψ) ^ 2 = Φ - 2 * (√Φ * √Ψ) + Ψ := by
    rw [sub_sq, Real.sq_sqrt hΦ_pos.le, Real.sq_sqrt hΨ_pos.le]
    ring
  constructor
  · have hamgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 - 2 * δ) (w₂ := 2 * δ)
      (p₁ := Φ) (p₂ := √Φ * √Ψ) (by linarith) (by linarith) hΦ_pos.le
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by ring)
    have hlhs : Φ ^ (1 - 2 * δ) * (√Φ * √Ψ) ^ (2 * δ) = Φ ^ (1 - δ) * Ψ ^ δ := by
      rw [Real.mul_rpow (Real.sqrt_nonneg Φ) (Real.sqrt_nonneg Ψ),
        Real.sqrt_eq_rpow Φ, Real.sqrt_eq_rpow Ψ,
        ← Real.rpow_mul hΦ_pos.le, ← Real.rpow_mul hΨ_pos.le,
        ← mul_assoc, ← Real.rpow_add hΦ_pos]
      congr 1 <;> congr 1 <;> ring
    rw [hlhs] at hamgm
    rw [hsq]
    have hdiff : ((1 - δ) * Φ + δ * Ψ - Φ ^ (1 - δ) * Ψ ^ δ) -
        δ * (Φ - 2 * (√Φ * √Ψ) + Ψ) =
        (1 - 2 * δ) * Φ + 2 * δ * (√Φ * √Ψ) - Φ ^ (1 - δ) * Ψ ^ δ := by ring
    linarith
  · have hamgm := Real.geom_mean_le_arith_mean2_weighted
      (w₁ := 1 / (2 * (1 - δ))) (w₂ := (1 - 2 * δ) / (2 * (1 - δ)))
      (p₁ := Φ ^ (1 - δ) * Ψ ^ δ) (p₂ := Ψ)
      (by positivity) (div_nonneg (by linarith) (by positivity))
      (mul_nonneg (Real.rpow_nonneg hΦ_pos.le _) (Real.rpow_nonneg hΨ_pos.le _))
      hΨ_pos.le (by field_simp [h1d_ne]; ring)
    have hlhs : (Φ ^ (1 - δ) * Ψ ^ δ) ^ (1 / (2 * (1 - δ))) *
        Ψ ^ ((1 - 2 * δ) / (2 * (1 - δ))) = √Φ * √Ψ := by
      rw [Real.mul_rpow (Real.rpow_nonneg hΦ_pos.le _) (Real.rpow_nonneg hΨ_pos.le _),
        ← Real.rpow_mul hΦ_pos.le, ← Real.rpow_mul hΨ_pos.le,
        mul_assoc, ← Real.rpow_add hΨ_pos, Real.sqrt_eq_rpow Φ, Real.sqrt_eq_rpow Ψ]
      congr 1
      · congr 1; field_simp [h1d_ne]
      · congr 1; field_simp [h1d_ne]; ring
    rw [hlhs] at hamgm
    have hmul := mul_le_mul_of_nonneg_left hamgm (by linarith : 0 ≤ 2 * (1 - δ))
    have hmul_rhs : 2 * (1 - δ) * (1 / (2 * (1 - δ)) * (Φ ^ (1 - δ) * Ψ ^ δ) +
        (1 - 2 * δ) / (2 * (1 - δ)) * Ψ) = Φ ^ (1 - δ) * Ψ ^ δ + (1 - 2 * δ) * Ψ := by
      field_simp [h1d_ne]
    rw [hmul_rhs] at hmul
    rw [hsq]
    have hdiff : (1 - δ) * (Φ - 2 * (√Φ * √Ψ) + Ψ) -
        ((1 - δ) * Φ + δ * Ψ - Φ ^ (1 - δ) * Ψ ^ δ) =
        Φ ^ (1 - δ) * Ψ ^ δ + (1 - 2 * δ) * Ψ - 2 * (1 - δ) * (√Φ * √Ψ) := by ring
    linarith

private lemma reverse_young_nonneg_aux {Φ Ψ δ : ℝ} (hΦ : 0 ≤ Φ) (hΨ : 0 ≤ Ψ)
    (hδ : δ ∈ Set.Icc 0 1) :
    reverseYoungLowerWeight δ * (√Φ - √Ψ) ^ 2 ≤
      (1 - δ) * Φ + δ * Ψ - Φ ^ (1 - δ) * Ψ ^ δ ∧
    (1 - δ) * Φ + δ * Ψ - Φ ^ (1 - δ) * Ψ ^ δ ≤
      reverseYoungUpperWeight δ * (√Φ - √Ψ) ^ 2 := by
  rcases le_total δ (1 / 2) with hle | hge
  · exact reverse_young_of_le_half hΦ hΨ hδ.1 hle
  · have h := reverse_young_of_le_half (δ := 1 - δ) hΨ hΦ (by linarith [hδ.2]) (by linarith)
    have hβ : reverseYoungLowerWeight (1 - δ) = reverseYoungLowerWeight δ := by
      simp only [reverseYoungLowerWeight_def, sub_sub_cancel, min_comm]
    have hγ : reverseYoungUpperWeight (1 - δ) = reverseYoungUpperWeight δ := by
      simp only [reverseYoungUpperWeight_def, sub_sub_cancel, max_comm]
    have hsq : (√Ψ - √Φ) ^ 2 = (√Φ - √Ψ) ^ 2 := by ring
    have hmid : (1 - (1 - δ)) * Ψ + (1 - δ) * Φ - Ψ ^ (1 - (1 - δ)) * Φ ^ (1 - δ) =
        (1 - δ) * Φ + δ * Ψ - Φ ^ (1 - δ) * Ψ ^ δ := by
      rw [sub_sub_cancel]
      ring
    rw [hβ, hγ, hsq, hmid] at h
    exact h

private lemma kantorovich_endpoint {L δ : ℝ} (hL : 1 ≤ L) (hδ : δ ∈ Set.Icc 0 1) :
    (1 - δ) * L ^ δ + δ * L ^ (δ - 1) ≤
      kantorovichRatio L ^ reverseYoungUpperWeight δ := by
  have hLpos : 0 < L := by linarith
  have hL1pos : 0 < L + 1 := by linarith
  have hKL_pos : 0 < kantorovichRatio L := by rw [kantorovichRatio_def]; positivity
  let a : ℝ := 1 - δ + δ * L⁻¹
  have hLinv_le : L⁻¹ ≤ 1 := by rw [← one_div, div_le_iff₀ hLpos]; linarith
  have ha_ge : L⁻¹ ≤ a := by
    dsimp only [a]
    nlinarith [mul_nonneg (sub_nonneg.mpr hδ.2) (sub_nonneg.mpr hLinv_le)]
  have ha_pos : 0 < a := lt_of_lt_of_le (inv_pos.mpr hLpos) ha_ge
  have hfac : (1 - δ) * L ^ δ + δ * L ^ (δ - 1) = L ^ δ * a := by
    dsimp only [a]
    rw [Real.rpow_sub hLpos, Real.rpow_one, div_eq_mul_inv]
    ring
  let aHalf : ℝ := (L + 1) / (2 * L)
  have haHalf_pos : 0 < aHalf := by positivity
  let u : ℝ := (L - 1) / (L + 1)
  have h1mu : 1 - u = 2 / (L + 1) := by dsimp only [u]; field_simp [hL1pos.ne']; ring
  have h1pu : 1 + u = 2 * L / (L + 1) := by dsimp only [u]; field_simp [hL1pos.ne']; ring
  have h1mu_pos : 0 < 1 - u := by rw [h1mu]; positivity
  have h1pu_pos : 0 < 1 + u := by rw [h1pu]; positivity
  have hratio : a / aHalf - 1 = 2 * (1 / 2 - δ) * u := by
    dsimp only [a, aHalf, u]
    field_simp [hLpos.ne', hL1pos.ne']
    ring
  have hlog_a : Real.log a - Real.log aHalf ≤ 2 * (1 / 2 - δ) * u := by
    rw [← Real.log_div ha_pos.ne' haHalf_pos.ne', ← hratio]
    exact log_le_sub_one (div_pos ha_pos haHalf_pos)
  have hhalf_id : (1 / 2 : ℝ) * Real.log L + Real.log aHalf =
      (1 / 2 : ℝ) * Real.log (kantorovichRatio L) := by
    have hsq : L * aHalf ^ 2 = kantorovichRatio L := by
      dsimp only [aHalf]; rw [kantorovichRatio_def]; field_simp [hLpos.ne']; ring
    have hlog := congr_arg Real.log hsq
    rw [Real.log_mul hLpos.ne' (pow_ne_zero 2 haHalf_pos.ne'), Real.log_pow] at hlog
    push_cast at hlog
    linarith
  have hlog_mul : Real.log L + Real.log (kantorovichRatio L) = -2 * Real.log (1 - u) := by
    have h : L * kantorovichRatio L = ((1 - u) ^ 2)⁻¹ := by
      rw [kantorovichRatio_def, h1mu]; field_simp [hLpos.ne', hL1pos.ne']; ring
    have hlog := congr_arg Real.log h
    rw [Real.log_mul hLpos.ne' hKL_pos.ne', Real.log_inv, Real.log_pow] at hlog
    push_cast at hlog
    linarith
  have hlog_div : Real.log L - Real.log (kantorovichRatio L) = 2 * Real.log (1 + u) := by
    have h : L / kantorovichRatio L = (1 + u) ^ 2 := by
      rw [kantorovichRatio_def, h1pu]; field_simp [hLpos.ne', hL1pos.ne']; ring
    have hlog := congr_arg Real.log h
    rw [Real.log_div hLpos.ne' hKL_pos.ne', Real.log_pow] at hlog
    push_cast at hlog
    linarith
  have hlog_le : δ * Real.log L + Real.log a ≤
      reverseYoungUpperWeight δ * Real.log (kantorovichRatio L) := by
    rcases le_total δ (1 / 2) with hle | hge
    · have hγ : reverseYoungUpperWeight δ = 1 - δ := max_eq_left (by linarith)
      rw [hγ]
      have hlu : Real.log (1 - u) ≤ -u := by linarith [log_le_sub_one h1mu_pos]
      have hmul_id : (1 / 2 - δ) * (Real.log L + Real.log (kantorovichRatio L)) =
          2 * (1 / 2 - δ) * (-Real.log (1 - u)) := by
        rw [hlog_mul]; ring
      have hstep : 2 * (1 / 2 - δ) * Real.log (1 - u) ≤ 2 * (1 / 2 - δ) * (-u) :=
        mul_le_mul_of_nonneg_left hlu (by linarith)
      have hdecomp : δ * Real.log L + Real.log a - (1 - δ) * Real.log (kantorovichRatio L) =
          -((1 / 2 - δ) * (Real.log L + Real.log (kantorovichRatio L))) +
          (Real.log a - Real.log aHalf) +
          ((1 / 2 : ℝ) * Real.log L + Real.log aHalf -
            (1 / 2 : ℝ) * Real.log (kantorovichRatio L)) := by
        ring
      rw [hmul_id, hhalf_id] at hdecomp
      have hring : -(2 * (1 / 2 - δ) * (-Real.log (1 - u))) =
          2 * (1 / 2 - δ) * Real.log (1 - u) := by ring
      have hneg : 2 * (1 / 2 - δ) * (-u) = -(2 * (1 / 2 - δ) * u) := by ring
      linarith
    · have hγ : reverseYoungUpperWeight δ = δ := max_eq_right (by linarith)
      rw [hγ]
      have hlu : Real.log (1 + u) ≤ u := by linarith [log_le_sub_one h1pu_pos]
      have hstep : 2 * (δ - 1 / 2) * Real.log (1 + u) ≤ 2 * (δ - 1 / 2) * u :=
        mul_le_mul_of_nonneg_left hlu (by linarith)
      have hdecomp : δ * Real.log L + Real.log a - δ * Real.log (kantorovichRatio L) =
          (δ - 1 / 2) * (Real.log L - Real.log (kantorovichRatio L)) +
          (Real.log a - Real.log aHalf) +
          ((1 / 2 : ℝ) * Real.log L + Real.log aHalf -
            (1 / 2 : ℝ) * Real.log (kantorovichRatio L)) := by
        ring
      rw [hlog_div, hhalf_id] at hdecomp
      have hring : (δ - 1 / 2) * (2 * Real.log (1 + u)) =
          2 * (δ - 1 / 2) * Real.log (1 + u) := by ring
      have hneg : 2 * (1 / 2 - δ) * u = -(2 * (δ - 1 / 2) * u) := by ring
      linarith
  rw [hfac]
  have hpos_lhs : 0 < L ^ δ * a := mul_pos (Real.rpow_pos_of_pos hLpos δ) ha_pos
  have hpos_rhs : 0 < kantorovichRatio L ^ reverseYoungUpperWeight δ :=
    Real.rpow_pos_of_pos hKL_pos _
  rw [← Real.exp_log hpos_lhs, ← Real.exp_log hpos_rhs]
  apply Real.exp_le_exp.mpr
  rw [Real.log_mul (Real.rpow_pos_of_pos hLpos δ).ne' ha_pos.ne',
    Real.log_rpow hLpos, Real.log_rpow hKL_pos]
  exact hlog_le

private lemma kantorovichRatio_mono {t L : ℝ} (ht : 1 ≤ t) (htL : t ≤ L) :
    kantorovichRatio t ≤ kantorovichRatio L := by
  have htpos : 0 < t := by linarith
  have hLpos : 0 < L := by linarith
  rw [kantorovichRatio_def, kantorovichRatio_def, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : 0 ≤ L - t := by linarith
  have h2 : 0 ≤ L * t - 1 := by nlinarith
  have hdiff : (L + 1) ^ 2 * (4 * t) - (t + 1) ^ 2 * (4 * L) = 4 * (L - t) * (L * t - 1) := by
    ring
  nlinarith [mul_nonneg h1 h2]

private lemma kantorovich_reverse_young_aux {Φ Ψ δ L : ℝ} (hΦ : 0 < Φ) (hΨ : 0 < Ψ)
    (hδ : δ ∈ Set.Icc 0 1) (hL : 1 ≤ L) (hlo : L⁻¹ ≤ Φ / Ψ) (hhi : Φ / Ψ ≤ L) :
    (1 - δ) * Φ + δ * Ψ ≤
      kantorovichRatio L ^ reverseYoungUpperWeight δ * (Φ ^ (1 - δ) * Ψ ^ δ) := by
  let t : ℝ := Φ / Ψ
  have htpos : 0 < t := div_pos hΦ hΨ
  have hpow_pos : 0 < Φ ^ (1 - δ) * Ψ ^ δ :=
    mul_pos (Real.rpow_pos_of_pos hΦ _) (Real.rpow_pos_of_pos hΨ _)
  have hγ_nonneg : 0 ≤ reverseYoungUpperWeight δ := le_trans hδ.1 (le_max_right _ _)
  have hlhs_eq : ((1 - δ) * t ^ δ + δ * t ^ (δ - 1)) * (Φ ^ (1 - δ) * Ψ ^ δ) =
      (1 - δ) * Φ + δ * Ψ := by
    dsimp only [t]
    rw [Real.div_rpow hΦ.le hΨ.le, Real.div_rpow hΦ.le hΨ.le]
    have hΨδ : Ψ ^ δ ≠ 0 := (Real.rpow_pos_of_pos hΨ δ).ne'
    have hΦ1 : Φ ^ δ * Φ ^ (1 - δ) = Φ := by
      rw [← Real.rpow_add hΦ, show δ + (1 - δ) = 1 by ring, Real.rpow_one]
    have hΦ2 : Φ ^ (δ - 1) * Φ ^ (1 - δ) = 1 := by
      rw [← Real.rpow_add hΦ, show (δ - 1) + (1 - δ) = 0 by ring, Real.rpow_zero]
    have hΨ2 : Ψ ^ δ / Ψ ^ (δ - 1) = Ψ := by
      rw [← Real.rpow_sub hΨ, show δ - (δ - 1) = 1 by ring, Real.rpow_one]
    rw [add_mul]
    have ht1 : (1 - δ) * (Φ ^ δ / Ψ ^ δ) * (Φ ^ (1 - δ) * Ψ ^ δ) = (1 - δ) * Φ := by
      calc (1 - δ) * (Φ ^ δ / Ψ ^ δ) * (Φ ^ (1 - δ) * Ψ ^ δ)
          = (1 - δ) * (Φ ^ δ * Φ ^ (1 - δ)) * (Ψ ^ δ / Ψ ^ δ) := by ring
        _ = (1 - δ) * Φ := by rw [hΦ1, div_self hΨδ, mul_one]
    have ht2 : δ * (Φ ^ (δ - 1) / Ψ ^ (δ - 1)) * (Φ ^ (1 - δ) * Ψ ^ δ) = δ * Ψ := by
      calc δ * (Φ ^ (δ - 1) / Ψ ^ (δ - 1)) * (Φ ^ (1 - δ) * Ψ ^ δ)
          = δ * (Φ ^ (δ - 1) * Φ ^ (1 - δ)) * (Ψ ^ δ / Ψ ^ (δ - 1)) := by ring
        _ = δ * Ψ := by rw [hΦ2, hΨ2, mul_one]
    rw [ht1, ht2]
  have hmain : (1 - δ) * t ^ δ + δ * t ^ (δ - 1) ≤
      kantorovichRatio L ^ reverseYoungUpperWeight δ := by
    rcases le_total 1 t with ht1 | ht1
    · have h1 := kantorovich_endpoint ht1 hδ
      have h2 := kantorovichRatio_mono ht1 hhi
      have hKt_nonneg : 0 ≤ kantorovichRatio t := by rw [kantorovichRatio_def]; positivity
      exact h1.trans (Real.rpow_le_rpow hKt_nonneg h2 hγ_nonneg)
    · let s : ℝ := t⁻¹
      have hs1 : 1 ≤ s := by dsimp only [s]; rw [← one_div, le_div_iff₀ htpos]; linarith
      have hsL : s ≤ L := by
        dsimp only [s]
        rw [← one_div, div_le_iff₀ htpos]
        have hmul := mul_le_mul_of_nonneg_left hlo (by linarith : 0 ≤ L)
        rw [mul_inv_cancel₀ (by linarith)] at hmul
        linarith
      have hδ' : 1 - δ ∈ Set.Icc 0 1 := ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
      have h1 := kantorovich_endpoint hs1 hδ'
      have heq_lhs : (1 - (1 - δ)) * s ^ (1 - δ) + (1 - δ) * s ^ ((1 - δ) - 1) =
          (1 - δ) * t ^ δ + δ * t ^ (δ - 1) := by
        dsimp only [s]
        rw [Real.inv_rpow htpos.le, Real.inv_rpow htpos.le, ← Real.rpow_neg htpos.le,
          ← Real.rpow_neg htpos.le]
        have he1 : -(1 - δ) = δ - 1 := by ring
        have he2 : -((1 - δ) - 1) = δ := by ring
        rw [he1, he2]
        ring
      have hγ_eq : reverseYoungUpperWeight (1 - δ) = reverseYoungUpperWeight δ := by
        simp only [reverseYoungUpperWeight_def, sub_sub_cancel, max_comm]
      rw [heq_lhs, hγ_eq] at h1
      have h2 := kantorovichRatio_mono hs1 hsL
      have hKs_nonneg : 0 ≤ kantorovichRatio s := by rw [kantorovichRatio_def]; positivity
      exact h1.trans (Real.rpow_le_rpow hKs_nonneg h2 hγ_nonneg)
  have hmul := mul_le_mul_of_nonneg_right hmain hpow_pos.le
  rw [hlhs_eq] at hmul
  exact hmul

/-- **Refined reverse Young inequality** (Kittaneh--Manasrah): for $\Phi, \Psi > 0$ and
$\delta \in [0, 1]$,
$\beta (\sqrt{\Phi} - \sqrt{\Psi})^2 \le
(1 - \delta)\Phi + \delta\Psi - \Phi^{1 - \delta}\Psi^\delta \le
\gamma (\sqrt{\Phi} - \sqrt{\Psi})^2$. -/
theorem lemma_2_1_reverse_young {Φ Ψ δ : ℝ} (hΦ : 0 < Φ) (hΨ : 0 < Ψ) (hδ : δ ∈ Set.Icc 0 1) :
    reverseYoungLowerWeight δ * (√Φ - √Ψ) ^ 2 ≤
      (1 - δ) * Φ + δ * Ψ - Φ ^ (1 - δ) * Ψ ^ δ ∧
      (1 - δ) * Φ + δ * Ψ - Φ ^ (1 - δ) * Ψ ^ δ ≤
        reverseYoungUpperWeight δ * (√Φ - √Ψ) ^ 2 :=
  reverse_young_nonneg_aux hΦ.le hΨ.le hδ

/-- Nonnegative-argument extension of `lemma_2_1_reverse_young` for $\Phi, \Psi \ge 0$. -/
theorem lemma_2_1_reverse_young_nonneg {Φ Ψ δ : ℝ} (hΦ : 0 ≤ Φ) (hΨ : 0 ≤ Ψ)
    (hδ : δ ∈ Set.Icc 0 1) :
    reverseYoungLowerWeight δ * (√Φ - √Ψ) ^ 2 ≤
      (1 - δ) * Φ + δ * Ψ - Φ ^ (1 - δ) * Ψ ^ δ ∧
      (1 - δ) * Φ + δ * Ψ - Φ ^ (1 - δ) * Ψ ^ δ ≤
        reverseYoungUpperWeight δ * (√Φ - √Ψ) ^ 2 :=
  reverse_young_nonneg_aux hΦ hΨ hδ

/-- **Bounded reverse Young inequality**: for $0 < m$, $\Phi, \Psi \in [m, M]$, and
$\delta \in [0, 1]$,
$(1 - \delta)\Phi + \delta\Psi - \Phi^{1 - \delta}\Psi^\delta \le
\gamma (\sqrt{M} - \sqrt{m})^2$. -/
theorem lemma_2_2_bounded_reverse_young {Φ Ψ m M δ : ℝ} (hm : 0 < m)
    (hΦ : Φ ∈ Set.Icc m M) (hΨ : Ψ ∈ Set.Icc m M) (hδ : δ ∈ Set.Icc 0 1) :
    (1 - δ) * Φ + δ * Ψ - Φ ^ (1 - δ) * Ψ ^ δ ≤
      reverseYoungUpperWeight δ * (√M - √m) ^ 2 := by
  have hΦpos : 0 < Φ := lt_of_lt_of_le hm hΦ.1
  have hΨpos : 0 < Ψ := lt_of_lt_of_le hm hΨ.1
  have hkm := (lemma_2_1_reverse_young hΦpos hΨpos hδ).2
  have hγ : 0 ≤ reverseYoungUpperWeight δ := le_trans hδ.1 (le_max_right _ _)
  have h1 : √m ≤ √Φ := Real.sqrt_le_sqrt hΦ.1
  have h2 : √Φ ≤ √M := Real.sqrt_le_sqrt hΦ.2
  have h3 : √m ≤ √Ψ := Real.sqrt_le_sqrt hΨ.1
  have h4 : √Ψ ≤ √M := Real.sqrt_le_sqrt hΨ.2
  have hsq : (√Φ - √Ψ) ^ 2 ≤ (√M - √m) ^ 2 := by
    have hp := mul_nonneg (show 0 ≤ (√M - √Φ) + (√Ψ - √m) by linarith)
      (show 0 ≤ (√M - √Ψ) + (√Φ - √m) by linarith)
    nlinarith
  exact hkm.trans (mul_le_mul_of_nonneg_left hsq hγ)

/-- **Kantorovich-type reverse Young inequality**: for $\Phi, \Psi > 0$, $\delta \in [0, 1]$,
$L > 1$, and $L^{-1} \le \Phi / \Psi \le L$,
$(1 - \delta)\Phi + \delta\Psi \le K^{\gamma}(L)\Phi^{1 - \delta}\Psi^\delta$. -/
theorem lemma_2_3_kantorovich_reverse_young {Φ Ψ δ L : ℝ} (hΦ : 0 < Φ) (hΨ : 0 < Ψ)
    (hδ : δ ∈ Set.Icc 0 1) (hL : 1 < L) (hlo : L⁻¹ ≤ Φ / Ψ) (hhi : Φ / Ψ ≤ L) :
    (1 - δ) * Φ + δ * Ψ ≤
      kantorovichRatio L ^ reverseYoungUpperWeight δ * (Φ ^ (1 - δ) * Ψ ^ δ) :=
  kantorovich_reverse_young_aux hΦ hΨ hδ hL.le hlo hhi

/-- Non-strict $1 \le L$ version of `lemma_2_3_kantorovich_reverse_young`. -/
theorem kantorovich_reverse_young_of_one_le {Φ Ψ δ L : ℝ} (hΦ : 0 < Φ) (hΨ : 0 < Ψ)
    (hδ : δ ∈ Set.Icc 0 1) (hL : 1 ≤ L) (hlo : L⁻¹ ≤ Φ / Ψ) (hhi : Φ / Ψ ≤ L) :
    (1 - δ) * Φ + δ * Ψ ≤
      kantorovichRatio L ^ reverseYoungUpperWeight δ * (Φ ^ (1 - δ) * Ψ ^ δ) :=
  kantorovich_reverse_young_aux hΦ hΨ hδ hL hlo hhi

end PreliminaryInequalities

/-! ### 3. Kernel-Type Diamond-Alpha Operator API -/

section KernelOperatorAPI

/-- When $K(t, s) = 1$ identically, `kernelDiamondAlphaIntegral` reduces to the ordinary
diamond-$\alpha$ integral on $[a, t]_{\mathbb{T}}$. -/
theorem kernelDiamondAlphaIntegral_one_kernel (𝕋 : TimeScale) (α a : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    kernelDiamondAlphaIntegral 𝕋 α a (fun _ _ ↦ 1) h t = 𝕋.diamondAlphaIntegral α a t h := by
  rw [kernelDiamondAlphaIntegral_def]
  simp only [one_mul]

/-- Pointwise congruence on $[a, t]_{\mathbb{T}}$ preserves `kernelDiamondAlphaIntegral`. -/
theorem kernelDiamondAlphaIntegral_congr {𝕋 : TimeScale} {α a t : ℝ} {K : ℝ → ℝ → ℝ}
    {h₁ h₂ : ℝ → ℝ} (hh : ∀ s ∈ 𝕋.Icc a t, h₁ s = h₂ s) :
    kernelDiamondAlphaIntegral 𝕋 α a K h₁ t = kernelDiamondAlphaIntegral 𝕋 α a K h₂ t := by
  rw [kernelDiamondAlphaIntegral_def, kernelDiamondAlphaIntegral_def]
  exact 𝕋.diamondAlphaIntegral_congr fun s hs ↦ by rw [hh s hs]

/-- Additivity of `kernelDiamondAlphaIntegral`. -/
theorem kernelDiamondAlphaIntegral_add {𝕋 : TimeScale} {α a t : ℝ} {K : ℝ → ℝ → ℝ}
    {h₁ h₂ : ℝ → ℝ}
    (hh₁ : 𝕋.DiamondAlphaIntegrableOn a t (fun s ↦ K t s * h₁ s))
    (hh₂ : 𝕋.DiamondAlphaIntegrableOn a t (fun s ↦ K t s * h₂ s)) :
    kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ h₁ s + h₂ s) t =
      kernelDiamondAlphaIntegral 𝕋 α a K h₁ t + kernelDiamondAlphaIntegral 𝕋 α a K h₂ t := by
  rw [kernelDiamondAlphaIntegral_def, kernelDiamondAlphaIntegral_def,
    kernelDiamondAlphaIntegral_def]
  have hcongr : 𝕋.diamondAlphaIntegral α a t (fun s ↦ K t s * (h₁ s + h₂ s)) =
      𝕋.diamondAlphaIntegral α a t (fun s ↦ K t s * h₁ s + K t s * h₂ s) :=
    𝕋.diamondAlphaIntegral_congr fun s _ ↦ mul_add (K t s) (h₁ s) (h₂ s)
  rw [hcongr, 𝕋.diamondAlphaIntegral_add hh₁ hh₂]

/-- Subtractivity of `kernelDiamondAlphaIntegral`. -/
theorem kernelDiamondAlphaIntegral_sub {𝕋 : TimeScale} {α a t : ℝ} {K : ℝ → ℝ → ℝ}
    {h₁ h₂ : ℝ → ℝ}
    (hh₁ : 𝕋.DiamondAlphaIntegrableOn a t (fun s ↦ K t s * h₁ s))
    (hh₂ : 𝕋.DiamondAlphaIntegrableOn a t (fun s ↦ K t s * h₂ s)) :
    kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ h₁ s - h₂ s) t =
      kernelDiamondAlphaIntegral 𝕋 α a K h₁ t - kernelDiamondAlphaIntegral 𝕋 α a K h₂ t := by
  rw [kernelDiamondAlphaIntegral_def, kernelDiamondAlphaIntegral_def,
    kernelDiamondAlphaIntegral_def]
  have hcongr : 𝕋.diamondAlphaIntegral α a t (fun s ↦ K t s * (h₁ s - h₂ s)) =
      𝕋.diamondAlphaIntegral α a t (fun s ↦ K t s * h₁ s - K t s * h₂ s) :=
    𝕋.diamondAlphaIntegral_congr fun s _ ↦ mul_sub (K t s) (h₁ s) (h₂ s)
  rw [hcongr, 𝕋.diamondAlphaIntegral_sub hh₁ hh₂]

/-- Left scalar linearity of `kernelDiamondAlphaIntegral`. -/
theorem kernelDiamondAlphaIntegral_const_mul (𝕋 : TimeScale) (α a c : ℝ) (K : ℝ → ℝ → ℝ)
    (h : ℝ → ℝ) (t : ℝ) :
    kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ c * h s) t =
      c * kernelDiamondAlphaIntegral 𝕋 α a K h t := by
  rw [kernelDiamondAlphaIntegral_def, kernelDiamondAlphaIntegral_def]
  have hcongr : 𝕋.diamondAlphaIntegral α a t (fun s ↦ K t s * (c * h s)) =
      𝕋.diamondAlphaIntegral α a t (fun s ↦ c * (K t s * h s)) :=
    𝕋.diamondAlphaIntegral_congr fun s _ ↦ by ring
  rw [hcongr, 𝕋.diamondAlphaIntegral_const_mul]

/-- Nonnegativity of `kernelDiamondAlphaIntegral` for $\alpha \in [0, 1]$, $K(t, s) \ge 0$, and
$h(s) \ge 0$ on $[a, t]_{\mathbb{T}}$. -/
theorem kernelDiamondAlphaIntegral_nonneg {𝕋 : TimeScale} {α a t : ℝ} (hα : α ∈ Set.Icc 0 1)
    {K : ℝ → ℝ → ℝ} (hK : ∀ s ∈ 𝕋.Icc a t, 0 ≤ K t s)
    {h : ℝ → ℝ} (hh : ∀ s ∈ 𝕋.Icc a t, 0 ≤ h s) :
    0 ≤ kernelDiamondAlphaIntegral 𝕋 α a K h t := by
  rw [kernelDiamondAlphaIntegral_def]
  exact 𝕋.diamondAlphaIntegral_nonneg hα fun s hs ↦ mul_nonneg (hK s hs) (hh s hs)

/-- Monotonicity of `kernelDiamondAlphaIntegral` for $\alpha \in [0, 1]$ and $K(t, s) \ge 0$. -/
theorem kernelDiamondAlphaIntegral_mono {𝕋 : TimeScale} {α a t : ℝ} (hα : α ∈ Set.Icc 0 1)
    {K : ℝ → ℝ → ℝ} (hK : ∀ s ∈ 𝕋.Icc a t, 0 ≤ K t s) {h₁ h₂ : ℝ → ℝ}
    (hh₁ : 𝕋.DiamondAlphaIntegrableOn a t (fun s ↦ K t s * h₁ s))
    (hh₂ : 𝕋.DiamondAlphaIntegrableOn a t (fun s ↦ K t s * h₂ s))
    (h12 : ∀ s ∈ 𝕋.Icc a t, h₁ s ≤ h₂ s) :
    kernelDiamondAlphaIntegral 𝕋 α a K h₁ t ≤ kernelDiamondAlphaIntegral 𝕋 α a K h₂ t := by
  rw [kernelDiamondAlphaIntegral_def, kernelDiamondAlphaIntegral_def]
  exact 𝕋.diamondAlphaIntegral_mono hα hh₁ hh₂ fun s hs ↦
    mul_le_mul_of_nonneg_left (h12 s hs) (hK s hs)

/-- Product of `kernelWeight K w t` with any continuous function `u` on `𝕋.Icc a t` is
$\diamond_\alpha$-integrable whenever `K t ·` is $\diamond_\alpha$-integrable on `[a, t]_𝕋` and
`w` is continuous on `𝕋.Icc a t`. -/
theorem diamondAlphaIntegrableOn_kernelWeight_mul {𝕋 : TimeScale} {a t : ℝ}
    {K : ℝ → ℝ → ℝ} {w u : ℝ → ℝ}
    (hK : 𝕋.DiamondAlphaIntegrableOn a t (fun s ↦ K t s))
    (hw : ContinuousOn w (𝕋.Icc a t)) (hu : ContinuousOn u (𝕋.Icc a t)) :
    𝕋.DiamondAlphaIntegrableOn a t (fun s ↦ kernelWeight K w t s * u s) := by
  have hwu : ContinuousOn (fun s ↦ |w s| * u s) (𝕋.Icc a t) := hw.abs.mul hu
  have hcongr : (fun s ↦ kernelWeight K w t s * u s) =
      (fun s ↦ K t s * (|w s| * u s)) := by
    ext s
    rw [kernelWeight_def, mul_assoc]
  rw [hcongr]
  exact hK.mul_continuousOn hwu

/-- Kernel-weighted representation
$\mathcal{I}_K^\alpha(|w| u)(t) = \int_a^t \Omega_t(s) u(s) \diamond_\alpha s$. -/
theorem kernelDiamondAlphaIntegral_abs_mul_eq {𝕋 : TimeScale} (α a t : ℝ) (K : ℝ → ℝ → ℝ)
    (w u : ℝ → ℝ) :
    kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * u s) t =
      𝕋.diamondAlphaIntegral α a t (fun s ↦ kernelWeight K w t s * u s) := by
  rw [kernelDiamondAlphaIntegral_def]
  exact 𝕋.diamondAlphaIntegral_congr fun s _ ↦ by rw [kernelWeight_def, mul_assoc]

/-- Double-integral factorization identity for the kernel-weighted measure $\Omega_t$:
$\int_a^t \left(\int_a^t \Omega_t(s) \Omega_t(r) u(s) v(r) \diamond_\alpha s\right)
  \diamond_\alpha r = \mathcal{I}_K^\alpha(|w| u)(t) \, \mathcal{I}_K^\alpha(|w| v)(t)$. -/
theorem iterated_kernelWeight_product (𝕋 : TimeScale) (α a t : ℝ) (K : ℝ → ℝ → ℝ)
    (w u v : ℝ → ℝ) :
    𝕋.diamondAlphaIntegral α a t
        (fun r ↦ 𝕋.diamondAlphaIntegral α a t
          (fun s ↦ kernelWeight K w t s * kernelWeight K w t r * (u s * v r))) =
      kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * u s) t *
        kernelDiamondAlphaIntegral 𝕋 α a K (fun r ↦ |w r| * v r) t := by
  have hinner : ∀ r : ℝ,
      𝕋.diamondAlphaIntegral α a t
          (fun s ↦ kernelWeight K w t s * kernelWeight K w t r * (u s * v r)) =
        (kernelWeight K w t r * v r) *
          kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * u s) t := by
    intro r
    have h1 : 𝕋.diamondAlphaIntegral α a t
          (fun s ↦ kernelWeight K w t s * kernelWeight K w t r * (u s * v r)) =
        𝕋.diamondAlphaIntegral α a t
          (fun s ↦ (kernelWeight K w t r * v r) * (kernelWeight K w t s * u s)) :=
      𝕋.diamondAlphaIntegral_congr fun s _ ↦ by ring
    rw [h1, 𝕋.diamondAlphaIntegral_const_mul, kernelDiamondAlphaIntegral_abs_mul_eq]
  have houter : 𝕋.diamondAlphaIntegral α a t
        (fun r ↦ 𝕋.diamondAlphaIntegral α a t
          (fun s ↦ kernelWeight K w t s * kernelWeight K w t r * (u s * v r))) =
      𝕋.diamondAlphaIntegral α a t
        (fun r ↦ (kernelWeight K w t r * v r) *
          kernelDiamondAlphaIntegral 𝕋 α a K (fun s ↦ |w s| * u s) t) :=
    𝕋.diamondAlphaIntegral_congr fun r _ ↦ hinner r
  rw [houter, 𝕋.diamondAlphaIntegral_mul_const, kernelDiamondAlphaIntegral_abs_mul_eq,
    kernelDiamondAlphaIntegral_abs_mul_eq, mul_comm]

end KernelOperatorAPI

end Papers.arxiv_2607_22670
