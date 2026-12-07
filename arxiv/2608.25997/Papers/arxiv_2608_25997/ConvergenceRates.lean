module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifei Xiong, Nianqiao Phyllis Ju, Vinayak
   Rao, "Statistical Properties of Nonparametric MLE under Laplace Noise", arXiv:2608.25997,
   https://arxiv.org/abs/2608.25997. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.EmpiricalDensityBernstein
public import PaperLib.Statistics.Asymptotic.UStatisticConcentration
public import Papers.arxiv_2608_25997.HellingerPeeling

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Hellinger and 1-Wasserstein Convergence Rates of the Laplace NPMLE

Formalizes the convergence rate results of Section 5 and Appendix C of Yifei Xiong,
Nianqiao Phyllis Ju, and Vinayak Rao, "Statistical Properties of Nonparametric MLE under Laplace
Noise" (`arXiv:2608.25997`) under standard Lean axioms:

1. **Hellinger convergence rate (Theorem 5.1, Eq. (16))**:
   `hellingerRate`, `hellingerDist_npmle_isBigOInProbability_uniform`,
   `hellingerDist_npmle_isBigOInProbability_pnat`,
   `hellingerDist_npmle_isBigOInProbabilityAt`.
2. **Privatized $L^1$ density rate and 1-Wasserstein rate (Corollary 5.2, Eq. (17))**:
   `l1DensityDist_npmle_isBigOInProbability_uniform`,
   `l1DensityDist_npmle_isBigOInProbability_pnat`,
   `l1DensityDist_npmle_isBigOInProbabilityAt`,
   `w1Dist_npmle_isBigOInProbabilityAt`,
   `w1Dist_npmle_isBigOInProbabilityAt_expanded`,
   `w1Dist_npmle_isBigOInProbabilityAt_fixed`.
3. **Growing privacy noise scale and consistency boundary (Corollary 5.3, Eq. (18), Eq. (19))**:
   `w1Dist_npmle_isBigOInProbabilityAt_growing`,
   `tendsto_inProbability_w1Dist_npmle_of_b_growth`,
   `tendsto_inProbability_w1Dist_npmle_of_privacyBudget`,
   `monotone_b_iff_antitone_privacyBudget`, `monotoneOn_b_iff_antitoneOn_privacyBudget`,
   `b_growth_iff_privacyBudget_growth`,
   `tendsto_inProbability_w1Dist_npmle_of_privacyBudget_of_antitoneOn`.
4. **General `IsNPMLE`-predicate corollaries**: `*_of_isNPMLE` counterparts for any selector
   satisfying `IsNPMLE`, together with joint-hypothesis non-degeneracy witnesses
   `exists_nontrivial_b_growth_witness` and `exists_nontrivial_isNPMLE_privacyBudget_witness`.

## Source correspondence

* `main.tex` (`arXiv:2608.25997`, `CC BY 4.0`):
  - Theorem 5.1, Eq. (16) (L539–545, L1399–1445).
  - Corollary 5.2, Eq. (17) (L555–589).
  - Corollary 5.3, Eq. (18), Eq. (19) (L594–608, L1449–1466).

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal MeasureTheory NNReal Topology

namespace Papers.arxiv_2608_25997

/-! ### 1. Rate helpers and asymptotic NPMLE wrapper -/

section RateDefinitions

/-- Hellinger convergence rate `r_n(a, b) = (1 + a / b)^(1/4) * exp (a / (2 * b)) * n^(-3/8)`
from Theorem 5.1 (Eq. (16), Eq. (17)). -/
def hellingerRate (a b : ℝ) (n : ℕ) : ℝ :=
  (1 + a / b) ^ (1 / 4 : ℝ) * Real.exp (a / (2 * b)) * (n : ℝ) ^ (-3 / 8 : ℝ)

/-- Definitional unfolding of `hellingerRate`. -/
theorem hellingerRate_def (a b : ℝ) (n : ℕ) :
    hellingerRate a b n =
      (1 + a / b) ^ (1 / 4 : ℝ) * Real.exp (a / (2 * b)) * (n : ℝ) ^ (-3 / 8 : ℝ) := by rfl

/-- Positivity of `hellingerRate a b n` for `a ≥ 0`, `b > 0`, and `n > 0`. -/
theorem hellingerRate_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) {n : ℕ} (hn : 0 < n) :
    0 < hellingerRate a b n := by
  dsimp only [hellingerRate]
  have h1 : 0 < 1 + a / b := by linarith [div_nonneg ha hb.le]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  positivity

/-- Lower bound `(n : ℝ) ^ (-3 / 8 : ℝ) ≤ hellingerRate a b n` when `a ≥ 0` and `b > 0`. -/
theorem rpow_neg_three_eighths_le_hellingerRate {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (n : ℕ) :
    (n : ℝ) ^ (-3 / 8 : ℝ) ≤ hellingerRate a b n := by
  dsimp only [hellingerRate]
  have h1 : 1 ≤ (1 + a / b) ^ (1 / 4 : ℝ) :=
    Real.one_le_rpow (by linarith [div_nonneg ha hb.le]) (by norm_num)
  have h2 : 1 ≤ Real.exp (a / (2 * b)) := Real.one_le_exp (div_nonneg ha (by positivity))
  have hpref : 1 ≤ (1 + a / b) ^ (1 / 4 : ℝ) * Real.exp (a / (2 * b)) :=
    one_le_mul_of_one_le_of_one_le h1 h2
  exact le_mul_of_one_le_left (Real.rpow_nonneg (Nat.cast_nonneg n) _) hpref

/-- Asymptotic NPMLE on `Fin n → ℝ`: equals `npmle hn ha hb X` for `n > 0`, and falls back to
`g₀` at the vacuous index `n = 0`. -/
def npmleAt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a)
    (n : ℕ) (X : Fin n → ℝ) : MeasureTheory.WassersteinIcc 1 (-a) a :=
  if hn : 0 < n then npmle hn ha hb X else g₀

/-- Unfolding of `npmleAt` when `0 < n`. -/
@[simp]
theorem npmleAt_of_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) {n : ℕ} (hn : 0 < n) (X : Fin n → ℝ) :
    npmleAt ha hb g₀ n X = npmle hn ha hb X := by
  simp [npmleAt, hn]

end RateDefinitions

/-! ### 2. Hellinger convergence rate (Theorem 5.1, Eq. (16)) -/

section HellingerRate

/-- Uniform non-asymptotic Hellinger `O_p(r_n)` tail control (Theorem 5.1, Eq. (16)):
for every `ε > 0`, there is `M > 0` independent of `(n, a, b, g₀)`
such that for all `n ≥ 1`, `a ≥ 0`, `b > 0`, and `g₀ ∈ 𝒫([-a, a])`,
`P(M · |r_n| < |H(m_{npmle(X)}, m_{g₀})|) ≤ ε`. -/
theorem hellingerDist_npmle_isBigOInProbability_uniform :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 0 ≤ a)
      (hb : 0 < b) (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a),
      (Measure.pi (fun _ : Fin n ↦ mixtureMeasure b g₀)).real
        {X : Fin n → ℝ |
          M * |hellingerRate a b n| <
            |hellingerDist (mixtureMeasure b (npmle hn ha hb X)) (mixtureMeasure b g₀)|} ≤ ε := by
  obtain ⟨C_rate, hC_pos, htail⟩ := hellingerDist_npmle_tail_le
  intro ε hε
  let M : ℝ := max 1 (C_rate / ε)
  have hM_ge1 : 1 ≤ M := le_max_left _ _
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
  refine ⟨M, hM_pos, fun {n} hn {a b} ha hb g₀ ↦ ?_⟩
  have : IsProbabilityMeasure (mixtureMeasure b g₀) := isProbabilityMeasure_mixtureMeasure hb g₀
  have hprob := htail hn ha hb g₀ (t := M) hM_ge1
  have hsub :
      {X : Fin n → ℝ | M * |hellingerRate a b n| <
          |hellingerDist (mixtureMeasure b (npmle hn ha hb X)) (mixtureMeasure b g₀)|} ⊆
        {X : Fin n → ℝ | M * hellingerRate a b n ≤
          hellingerDist (mixtureMeasure b (npmle hn ha hb X)) (mixtureMeasure b g₀)} := by
    intro X hX
    have hX' : M * |hellingerRate a b n| <
        |hellingerDist (mixtureMeasure b (npmle hn ha hb X)) (mixtureMeasure b g₀)| := hX
    rw [abs_of_pos (hellingerRate_pos ha hb hn),
      abs_of_nonneg (hellingerDist_nonneg _ _)] at hX'
    exact hX'.le
  refine (measureReal_mono hsub).trans (hprob.trans ?_)
  have hCε : C_rate / ε ≤ M := le_max_right _ _
  calc C_rate * M⁻¹ ≤ C_rate * (C_rate / ε)⁻¹ :=
        mul_le_mul_of_nonneg_left (inv_anti₀ (div_pos hC_pos hε) hCε) hC_pos.le
    _ = ε := by field_simp [hC_pos.ne', hε.ne']

/-- Uniform `IsBigOInProbability` over all positive sample sizes `n : ℕ+` for Hellinger error
(Theorem 5.1, Eq. (16)). -/
theorem hellingerDist_npmle_isBigOInProbability_pnat {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) :
    IsBigOInProbability
      (fun n : ℕ+ ↦ Measure.pi (fun _ : Fin (n : ℕ) ↦ mixtureMeasure b g₀))
      (fun (n : ℕ+) (X : Fin (n : ℕ) → ℝ) ↦
        hellingerDist (mixtureMeasure b (npmle n.pos ha hb X)) (mixtureMeasure b g₀))
      (fun n : ℕ+ ↦ hellingerRate a b n) := fun ε hε ↦ by
  obtain ⟨M, hM, htail⟩ := hellingerDist_npmle_isBigOInProbability_uniform ε hε
  exact ⟨M, hM, fun n ↦ htail n.pos ha hb g₀⟩

/-- **Theorem (Theorem 5.1, Eq. (16))**:
for `(a, b, g₀)` with `0 ≤ a`, `0 < b`, and `g₀ ∈ 𝒫([-a, a])`,
`H(m_{npmle(X)}, m_{g₀}) = O_p((1 + a/b)^(1/4) e^{a/(2b)} n^{-3/8})` along `Filter.atTop`. -/
theorem hellingerDist_npmle_isBigOInProbabilityAt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) :
    IsBigOInProbabilityAt atTop
      (fun n : ℕ ↦ Measure.pi (fun _ : Fin n ↦ mixtureMeasure b g₀))
      (fun (n : ℕ) (X : Fin n → ℝ) ↦
        hellingerDist (mixtureMeasure b (npmleAt ha hb g₀ n X)) (mixtureMeasure b g₀))
      (fun n : ℕ ↦ hellingerRate a b n) := fun ε hε ↦ by
  obtain ⟨M, hM, htail⟩ := hellingerDist_npmle_isBigOInProbability_uniform ε hε
  refine ⟨M, hM, eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_⟩
  have hpos : 0 < n := hn
  simpa only [npmleAt_of_pos ha hb g₀ hpos] using htail hpos ha hb g₀

end HellingerRate

/-! ### 3. Privatized $L^1$ rate and 1-Wasserstein rate (Corollary 5.2, Eq. (17)) -/

section WassersteinRate

/-- Uniform non-asymptotic $L^1$ privatized-density `O_p(r_n)` tail control
(Corollary 5.2). -/
theorem l1DensityDist_npmle_isBigOInProbability_uniform :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 0 ≤ a)
      (hb : 0 < b) (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a),
      (Measure.pi (fun _ : Fin n ↦ mixtureMeasure b g₀)).real
        {X : Fin n → ℝ |
          M * |hellingerRate a b n| <
            |l1DensityDist b (npmle hn ha hb X) g₀|} ≤ ε := by
  intro ε hε
  obtain ⟨M₀, hM₀, htail⟩ := hellingerDist_npmle_isBigOInProbability_uniform ε hε
  let c : ℝ := 2 * Real.sqrt 2
  have hc_pos : 0 < c := by positivity
  refine ⟨c * M₀, mul_pos hc_pos hM₀, fun {n} hn {a b} ha hb g₀ ↦ ?_⟩
  have : IsProbabilityMeasure (mixtureMeasure b g₀) := isProbabilityMeasure_mixtureMeasure hb g₀
  refine (measureReal_mono fun X hX ↦ ?_).trans (htail hn ha hb g₀)
  have hX' : (c * M₀) * |hellingerRate a b n| < |l1DensityDist b (npmle hn ha hb X) g₀| := hX
  rw [abs_of_nonneg (l1DensityDist_nonneg b _ _)] at hX'
  have hbd := l1DensityDist_le_two_sqrt_two_mul_hellingerDist hb (npmle hn ha hb X) g₀
  have hlt : c * (M₀ * |hellingerRate a b n|) <
      c * hellingerDist (mixtureMeasure b (npmle hn ha hb X)) (mixtureMeasure b g₀) := by
    linarith [show (c * M₀) * |hellingerRate a b n| = c * (M₀ * |hellingerRate a b n|) by ring]
  change M₀ * |hellingerRate a b n| <
    |hellingerDist (mixtureMeasure b (npmle hn ha hb X)) (mixtureMeasure b g₀)|
  rw [abs_of_nonneg (hellingerDist_nonneg _ _)]
  exact lt_of_mul_lt_mul_left hlt hc_pos.le

/-- Uniform `IsBigOInProbability` over `n : ℕ+` for the privatized density $L^1$ error
(Corollary 5.2). -/
theorem l1DensityDist_npmle_isBigOInProbability_pnat {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) :
    IsBigOInProbability
      (fun n : ℕ+ ↦ Measure.pi (fun _ : Fin (n : ℕ) ↦ mixtureMeasure b g₀))
      (fun (n : ℕ+) (X : Fin (n : ℕ) → ℝ) ↦
        l1DensityDist b (npmle n.pos ha hb X) g₀)
      (fun n : ℕ+ ↦ hellingerRate a b n) := fun ε hε ↦ by
  obtain ⟨M, hM, htail⟩ := l1DensityDist_npmle_isBigOInProbability_uniform ε hε
  exact ⟨M, hM, fun n ↦ htail n.pos ha hb g₀⟩

/-- Asymptotic $L^1$ convergence rate for the privatized observation density
(Corollary 5.2): `‖m_{npmle(X)} - m_{g₀}‖₁ = O_p((1 + a/b)^(1/4) e^{a/(2b)} n^{-3/8})`. -/
theorem l1DensityDist_npmle_isBigOInProbabilityAt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) :
    IsBigOInProbabilityAt atTop
      (fun n : ℕ ↦ Measure.pi (fun _ : Fin n ↦ mixtureMeasure b g₀))
      (fun (n : ℕ) (X : Fin n → ℝ) ↦ l1DensityDist b (npmleAt ha hb g₀ n X) g₀)
      (fun n : ℕ ↦ hellingerRate a b n) := fun ε hε ↦ by
  obtain ⟨M, hM, htail⟩ := l1DensityDist_npmle_isBigOInProbability_uniform ε hε
  refine ⟨M, hM, eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_⟩
  have hpos : 0 < n := hn
  simpa only [npmleAt_of_pos ha hb g₀ hpos] using htail hpos ha hb g₀

private lemma mul_log_inv_le_two_mul_of_le {d r M : ℝ} (hd0 : 0 < d) (hM : 1 ≤ M)
    (hd_le : d ≤ M * r) (hu_le : M * r ≤ Real.exp (-1)) :
    d * Real.log (1 / d) ≤ 2 * M * (r * Real.log (1 / r)) := by
  set u : ℝ := M * r
  have hu_pos : 0 < u := lt_of_lt_of_le hd0 hd_le
  have hr_pos : 0 < r := pos_of_mul_pos_right hu_pos (by linarith)
  have h1u : Real.exp 1 ≤ 1 / u := by
    rw [one_div, le_inv_comm₀ (Real.exp_pos 1) hu_pos, ← Real.exp_neg]
    exact hu_le
  have hlog_u_ge1 : 1 ≤ Real.log (1 / u) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h1u
  set t : ℝ := u / d
  have ht1 : 1 ≤ t := (one_le_div hd0).mpr hd_le
  have hd_eq : d = u / t := by dsimp only [t]; field_simp [hd0.ne', hu_pos.ne']
  have hinv_eq : 1 / d = (1 / u) * t := by rw [hd_eq]; field_simp [hd0.ne', hu_pos.ne']
  have hlog_eq : Real.log (1 / d) = Real.log (1 / u) + Real.log t := by
    rw [hinv_eq, Real.log_mul (one_div_ne_zero hu_pos.ne') (by linarith)]
  have hlog_t_le : Real.log t ≤ t := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h1 : Real.log (1 / u) / t ≤ Real.log (1 / u) := div_le_self (by linarith) ht1
  have h2 : Real.log t / t ≤ Real.log (1 / u) :=
    (div_le_one (by linarith)).mpr hlog_t_le |>.trans hlog_u_ge1
  have hstep1 : d * Real.log (1 / d) ≤ 2 * (u * Real.log (1 / u)) := by
    calc d * Real.log (1 / d)
        = u * (Real.log (1 / u) / t + Real.log t / t) := by rw [hlog_eq, hd_eq]; ring
      _ ≤ u * (Real.log (1 / u) + Real.log (1 / u)) := by gcongr
      _ = 2 * (u * Real.log (1 / u)) := by ring
  have hlog_M : 0 ≤ Real.log M := Real.log_nonneg hM
  have hinv_u : 1 / u = (1 / r) * M⁻¹ := by dsimp only [u]; ring
  have hlog_u_le : Real.log (1 / u) ≤ Real.log (1 / r) := by
    rw [hinv_u, Real.log_mul (one_div_ne_zero hr_pos.ne') (inv_ne_zero (by linarith)),
      Real.log_inv]
    linarith
  have hstep2 : u * Real.log (1 / u) ≤ M * (r * Real.log (1 / r)) := by
    calc u * Real.log (1 / u) = M * (r * Real.log (1 / u)) := by dsimp only [u]; ring
      _ ≤ M * (r * Real.log (1 / r)) := by gcongr
  linarith

private lemma w1Dist_npmleAt_isBigOInProbabilityAt_of_tail {a : ℝ} (ha : 0 ≤ a)
    {b r : ℕ → ℝ} (hb : ∀ n, 0 < b n) (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a)
    (hr_pos : ∀ᶠ n in atTop, 0 < r n) (hr_tend : Tendsto r atTop (𝓝 0))
    (htail : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop,
      (Measure.pi (fun _ : Fin n ↦ mixtureMeasure (b n) g₀)).real
        {X : Fin n → ℝ | M * |r n| < |l1DensityDist (b n) (npmleAt ha (hb n) g₀ n X) g₀|} ≤ ε) :
    IsBigOInProbabilityAt atTop
      (fun n : ℕ ↦ Measure.pi (fun _ : Fin n ↦ mixtureMeasure (b n) g₀))
      (fun (n : ℕ) (X : Fin n → ℝ) ↦ dist (npmleAt ha (hb n) g₀ n X) g₀)
      (fun n : ℕ ↦ a * r n + b n * Real.sqrt (r n * Real.log (1 / r n))) := by
  obtain ⟨d₀, hd₀, C, hC, hdeconv⟩ := deconv_optimized
  intro ε hε
  obtain ⟨M₀, hM₀, hM₀_tail⟩ := htail ε hε
  let M : ℝ := max 1 M₀
  have hM_ge1 : 1 ≤ M := le_max_left _ _
  have hM_geM0 : M₀ ≤ M := le_max_right _ _
  let K : ℝ := C * max M (Real.sqrt (2 * M))
  have hK_pos : 0 < K := mul_pos hC (lt_of_lt_of_le zero_lt_one (hM_ge1.trans (le_max_left _ _)))
  let δ₀ : ℝ := min d₀ (Real.exp (-1))
  have hδ₀_pos : 0 < δ₀ := lt_min hd₀.1 (Real.exp_pos (-1))
  have hr_small : ∀ᶠ n in atTop, M * r n ≤ δ₀ := by
    have hlim : Tendsto (fun n ↦ M * r n) atTop (𝓝 0) := by
      simpa using hr_tend.const_mul M
    exact (tendsto_order.mp hlim).2 δ₀ hδ₀_pos |>.mono fun _ h ↦ h.le
  refine ⟨K, hK_pos, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hr_pos, hr_small, hM₀_tail]
    with n hn hrn_pos hrn_le htn
  have : IsProbabilityMeasure (mixtureMeasure (b n) g₀) :=
    isProbabilityMeasure_mixtureMeasure (hb n) g₀
  have hr_le_exp : r n ≤ Real.exp (-1) := by
    have := hrn_le.trans (min_le_right _ _)
    nlinarith
  have hrate_nn : 0 ≤ a * r n + b n * Real.sqrt (r n * Real.log (1 / r n)) :=
    add_nonneg (mul_nonneg ha hrn_pos.le) (mul_nonneg (hb n).le (Real.sqrt_nonneg _))
  refine (measureReal_mono fun X hX ↦ ?_).trans htn
  have hX' : K * |a * r n + b n * Real.sqrt (r n * Real.log (1 / r n))| <
      |dist (npmleAt ha (hb n) g₀ n X) g₀| := hX
  rw [abs_of_nonneg hrate_nn, abs_of_nonneg dist_nonneg] at hX'
  change M₀ * |r n| < |l1DensityDist (b n) (npmleAt ha (hb n) g₀ n X) g₀|
  by_contra! hle
  have hd_le_M : l1DensityDist (b n) (npmleAt ha (hb n) g₀ n X) g₀ ≤ M * r n := by
    rw [abs_of_nonneg (l1DensityDist_nonneg (b n) _ _), abs_of_pos hrn_pos] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right hM_geM0 hrn_pos.le)
  have hd_le_d0 : l1DensityDist (b n) (npmleAt ha (hb n) g₀ n X) g₀ ≤ d₀ :=
    hd_le_M.trans (hrn_le.trans (min_le_left _ _))
  have hw_le : dist (npmleAt ha (hb n) g₀ n X) g₀ ≤
      K * (a * r n + b n * Real.sqrt (r n * Real.log (1 / r n))) := by
    set d := l1DensityDist (b n) (npmleAt ha (hb n) g₀ n X) g₀
    rcases eq_or_lt_of_le (l1DensityDist_nonneg (b n) (npmleAt ha (hb n) g₀ n X) g₀)
        with hd0 | hd_pos
    · rw [wassersteinDist_eq_zero_of_l1DensityDist_eq_zero (hb n) _ _ hd0.symm]
      exact mul_nonneg hK_pos.le hrate_nn
    · have hopt := hdeconv (hb n) (npmleAt ha (hb n) g₀ n X) g₀ hd_pos.le hd_le_d0
      have hlog_bd := mul_log_inv_le_two_mul_of_le hd_pos hM_ge1 hd_le_M
        (hrn_le.trans (min_le_right _ _))
      have hsqrt_bd : Real.sqrt (d * Real.log (1 / d)) ≤
          Real.sqrt (2 * M) * Real.sqrt (r n * Real.log (1 / r n)) := by
        calc Real.sqrt (d * Real.log (1 / d))
            ≤ Real.sqrt ((2 * M) * (r n * Real.log (1 / r n))) := Real.sqrt_le_sqrt hlog_bd
          _ = Real.sqrt (2 * M) * Real.sqrt (r n * Real.log (1 / r n)) :=
              Real.sqrt_mul (by positivity) _
      let M' : ℝ := max M (Real.sqrt (2 * M))
      have hM_le : M ≤ M' := le_max_left _ _
      have hsq_le : Real.sqrt (2 * M) ≤ M' := le_max_right _ _
      have hinner : a * d + b n * Real.sqrt (d * Real.log (1 / d)) ≤
          M' * (a * r n + b n * Real.sqrt (r n * Real.log (1 / r n))) := by
        calc a * d + b n * Real.sqrt (d * Real.log (1 / d))
            ≤ a * (M * r n) +
                b n * (Real.sqrt (2 * M) * Real.sqrt (r n * Real.log (1 / r n))) :=
              add_le_add (mul_le_mul_of_nonneg_left hd_le_M ha)
                (mul_le_mul_of_nonneg_left hsqrt_bd (hb n).le)
          _ ≤ M' * (a * r n) + M' * (b n * Real.sqrt (r n * Real.log (1 / r n))) := by
              have ha_le : a * (M * r n) ≤ M' * (a * r n) := by
                calc a * (M * r n) = M * (a * r n) := by ring
                  _ ≤ M' * (a * r n) := mul_le_mul_of_nonneg_right hM_le (mul_nonneg ha hrn_pos.le)
              have hb_le : b n * (Real.sqrt (2 * M) * Real.sqrt (r n * Real.log (1 / r n))) ≤
                  M' * (b n * Real.sqrt (r n * Real.log (1 / r n))) := by
                calc b n * (Real.sqrt (2 * M) * Real.sqrt (r n * Real.log (1 / r n)))
                    = Real.sqrt (2 * M) * (b n * Real.sqrt (r n * Real.log (1 / r n))) := by ring
                  _ ≤ M' * (b n * Real.sqrt (r n * Real.log (1 / r n))) :=
                      mul_le_mul_of_nonneg_right hsq_le
                        (mul_nonneg (hb n).le (Real.sqrt_nonneg _))
              exact add_le_add ha_le hb_le
          _ = M' * (a * r n + b n * Real.sqrt (r n * Real.log (1 / r n))) := by ring
      exact hopt.trans ((mul_le_mul_of_nonneg_left hinner hC.le).trans_eq (by dsimp only [K]; ring))
  exact not_lt_of_ge hw_le hX'

private lemma tendsto_hellingerRate_zero {a b : ℝ} :
    Tendsto (hellingerRate a b) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-3 / 8 : ℝ)) atTop (𝓝 0) := by
    rw [show (-3 / 8 : ℝ) = -(3 / 8 : ℝ) by norm_num]
    exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 8)).comp
      tendsto_natCast_atTop_atTop
  rw [show hellingerRate a b = fun n : ℕ ↦
      (1 + a / b) ^ (1 / 4 : ℝ) * Real.exp (a / (2 * b)) * (n : ℝ) ^ (-3 / 8 : ℝ) from
    funext (hellingerRate_def a b)]
  simpa [mul_zero] using h1.const_mul
    ((1 + a / b) ^ (1 / 4 : ℝ) * Real.exp (a / (2 * b)))

/-- **Corollary (Corollary 5.2, Eq. (17))**:
for `0 ≤ a`, `0 < b`, and `g₀ ∈ 𝒫([-a, a])`,
`W₁(npmle(X), g₀) = O_p(a * r_n + b * √(r_n * log (1 / r_n)))` where
`r_n = (1 + a/b)^(1/4) e^{a/(2b)} n^{-3/8}`. -/
theorem w1Dist_npmle_isBigOInProbabilityAt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) :
    IsBigOInProbabilityAt atTop
      (fun n : ℕ ↦ Measure.pi (fun _ : Fin n ↦ mixtureMeasure b g₀))
      (fun (n : ℕ) (X : Fin n → ℝ) ↦ dist (npmleAt ha hb g₀ n X) g₀)
      (fun n : ℕ ↦ a * hellingerRate a b n +
        b * Real.sqrt (hellingerRate a b n * Real.log (1 / hellingerRate a b n))) := by
  refine w1Dist_npmleAt_isBigOInProbabilityAt_of_tail ha (fun _ ↦ hb) g₀
    (eventually_ge_atTop 1 |>.mono fun n hn ↦ hellingerRate_pos ha hb hn)
    tendsto_hellingerRate_zero fun ε hε ↦ ?_
  obtain ⟨M, hM, htail⟩ := l1DensityDist_npmle_isBigOInProbability_uniform ε hε
  refine ⟨M, hM, eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_⟩
  have hpos : 0 < n := hn
  simpa only [npmleAt_of_pos ha hb g₀ hpos] using htail hpos ha hb g₀

private lemma hellingerRate_mul_log_inv_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) {n : ℕ}
    (hn : 1 ≤ n) :
    hellingerRate a b n * Real.log (1 / hellingerRate a b n) ≤
      (3 / 8 : ℝ) * ((1 + a / b) ^ (1 / 4 : ℝ) * Real.exp (a / (2 * b))) *
        (n : ℝ) ^ (-3 / 8 : ℝ) * Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog_inv : Real.log (1 / hellingerRate a b n) ≤ (3 / 8 : ℝ) * Real.log (n : ℝ) := by
    have hr_ge := rpow_neg_three_eighths_le_hellingerRate ha hb n
    have hr_pos : 0 < hellingerRate a b n := hellingerRate_pos ha hb hn
    have hinv_le : 1 / hellingerRate a b n ≤ (n : ℝ) ^ (3 / 8 : ℝ) := by
      have h1 : 1 / hellingerRate a b n ≤ 1 / (n : ℝ) ^ (-3 / 8 : ℝ) :=
        one_div_le_one_div_of_le (Real.rpow_pos_of_pos hn_pos _) hr_ge
      have hneg : (-3 / 8 : ℝ) = -(3 / 8 : ℝ) := by norm_num
      rw [hneg, one_div, Real.rpow_neg hn_pos.le] at h1
      simpa only [one_div, inv_inv] using h1
    exact (Real.log_le_log (one_div_pos.mpr hr_pos) hinv_le).trans_eq (Real.log_rpow hn_pos _)
  have hnn : 0 ≤ hellingerRate a b n := (hellingerRate_pos ha hb hn).le
  refine (mul_le_mul_of_nonneg_left hlog_inv hnn).trans_eq ?_
  dsimp only [hellingerRate]; ring

private lemma sqrt_rpow_neg_three_eighths {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt ((n : ℝ) ^ (-3 / 8 : ℝ)) = (n : ℝ) ^ (-3 / 16 : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]
  norm_num

/-- Expanded 1-Wasserstein convergence rate (Corollary 5.2):
`W₁(npmle(X), g₀) = O_p(a(1+a/b)^{1/4} e^{a/(2b)} n^{-3/8} +
b(1+a/b)^{1/8} e^{a/(4b)} n^{-3/16} √(log n))`. -/
theorem w1Dist_npmle_isBigOInProbabilityAt_expanded {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) :
    IsBigOInProbabilityAt atTop
      (fun n : ℕ ↦ Measure.pi (fun _ : Fin n ↦ mixtureMeasure b g₀))
      (fun (n : ℕ) (X : Fin n → ℝ) ↦ dist (npmleAt ha hb g₀ n X) g₀)
      (fun n : ℕ ↦
        a * (1 + a / b) ^ (1 / 4 : ℝ) * Real.exp (a / (2 * b)) * (n : ℝ) ^ (-3 / 8 : ℝ) +
          b * (1 + a / b) ^ (1 / 8 : ℝ) * Real.exp (a / (4 * b)) * (n : ℝ) ^ (-3 / 16 : ℝ) *
            Real.sqrt (Real.log (n : ℝ))) := by
  have : IsProbabilityMeasure (mixtureMeasure b g₀) := isProbabilityMeasure_mixtureMeasure hb g₀
  refine (w1Dist_npmle_isBigOInProbabilityAt ha hb g₀).mono (C := 1) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn1 : 1 ≤ n := by omega
  have h1ab : 0 ≤ 1 + a / b := by linarith [div_nonneg ha hb.le]
  have hsqrt_le : Real.sqrt (hellingerRate a b n * Real.log (1 / hellingerRate a b n)) ≤
      (1 + a / b) ^ (1 / 8 : ℝ) * Real.exp (a / (4 * b)) * (n : ℝ) ^ (-3 / 16 : ℝ) *
        Real.sqrt (Real.log (n : ℝ)) := by
    have hbd := hellingerRate_mul_log_inv_le ha hb hn1
    have hA_nn : 0 ≤ (1 + a / b) ^ (1 / 4 : ℝ) * Real.exp (a / (2 * b)) := by positivity
    have hn_rpow_nn : 0 ≤ (n : ℝ) ^ (-3 / 8 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    have hbd1 : hellingerRate a b n * Real.log (1 / hellingerRate a b n) ≤
        ((1 + a / b) ^ (1 / 4 : ℝ) * Real.exp (a / (2 * b))) *
          ((n : ℝ) ^ (-3 / 8 : ℝ) * Real.log (n : ℝ)) := by
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
      calc hellingerRate a b n * Real.log (1 / hellingerRate a b n)
          ≤ (3 / 8 : ℝ) * ((1 + a / b) ^ (1 / 4 : ℝ) * Real.exp (a / (2 * b))) *
              (n : ℝ) ^ (-3 / 8 : ℝ) * Real.log (n : ℝ) := hbd
        _ ≤ 1 * ((1 + a / b) ^ (1 / 4 : ℝ) * Real.exp (a / (2 * b))) *
              (n : ℝ) ^ (-3 / 8 : ℝ) * Real.log (n : ℝ) := by gcongr; norm_num
        _ = ((1 + a / b) ^ (1 / 4 : ℝ) * Real.exp (a / (2 * b))) *
              ((n : ℝ) ^ (-3 / 8 : ℝ) * Real.log (n : ℝ)) := by ring
    refine (Real.sqrt_le_sqrt hbd1).trans_eq ?_
    rw [Real.sqrt_mul hA_nn, Real.sqrt_mul hn_rpow_nn, sqrt_rpow_neg_three_eighths hn1,
      Real.sqrt_mul (Real.rpow_nonneg h1ab _), Real.sqrt_eq_rpow, ← Real.rpow_mul h1ab,
      Real.sqrt_eq_rpow, ← Real.exp_mul,
      show (1 / 4 : ℝ) * (1 / 2) = 1 / 8 by norm_num,
      show a / (2 * b) * (1 / 2) = a / (4 * b) by ring]
    ring
  have hfirst : a * hellingerRate a b n =
      a * (1 + a / b) ^ (1 / 4 : ℝ) * Real.exp (a / (2 * b)) * (n : ℝ) ^ (-3 / 8 : ℝ) := by
    dsimp only [hellingerRate]; ring
  have hr_nn : 0 ≤ a * hellingerRate a b n +
      b * Real.sqrt (hellingerRate a b n * Real.log (1 / hellingerRate a b n)) :=
    add_nonneg (mul_nonneg ha (hellingerRate_pos ha hb hn1).le)
      (mul_nonneg hb.le (Real.sqrt_nonneg _))
  have hs_nn : 0 ≤ a * (1 + a / b) ^ (1 / 4 : ℝ) * Real.exp (a / (2 * b)) *
        (n : ℝ) ^ (-3 / 8 : ℝ) +
      b * (1 + a / b) ^ (1 / 8 : ℝ) * Real.exp (a / (4 * b)) * (n : ℝ) ^ (-3 / 16 : ℝ) *
        Real.sqrt (Real.log (n : ℝ)) := by positivity
  rw [abs_of_nonneg hr_nn, abs_of_nonneg hs_nn, one_mul, hfirst]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left hsqrt_le hb.le).trans_eq (by ring))

/-- Fixed-`(a, b)` leading-order 1-Wasserstein convergence rate (Corollary 5.2):
`W₁(npmle(X), g₀) = O_p(n^{-3/16} √(log n))`. -/
theorem w1Dist_npmle_isBigOInProbabilityAt_fixed {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) :
    IsBigOInProbabilityAt atTop
      (fun n : ℕ ↦ Measure.pi (fun _ : Fin n ↦ mixtureMeasure b g₀))
      (fun (n : ℕ) (X : Fin n → ℝ) ↦ dist (npmleAt ha hb g₀ n X) g₀)
      (fun n : ℕ ↦ (n : ℝ) ^ (-3 / 16 : ℝ) * Real.sqrt (Real.log (n : ℝ))) := by
  have : IsProbabilityMeasure (mixtureMeasure b g₀) := isProbabilityMeasure_mixtureMeasure hb g₀
  let C₁ : ℝ := a * (1 + a / b) ^ (1 / 4 : ℝ) * Real.exp (a / (2 * b)) *
    (Real.sqrt (Real.log 2))⁻¹
  let C₂ : ℝ := b * (1 + a / b) ^ (1 / 8 : ℝ) * Real.exp (a / (4 * b))
  refine (w1Dist_npmle_isBigOInProbabilityAt_expanded ha hb g₀).mono (C := C₁ + C₂) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn1 : 1 ≤ n := by omega
  have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log zero_lt_two hn_ge2
  have hsqrt_ge : Real.sqrt (Real.log 2) ≤ Real.sqrt (Real.log (n : ℝ)) :=
    Real.sqrt_le_sqrt hlog_ge
  have hone_le_div : 1 ≤ Real.sqrt (Real.log (n : ℝ)) * (Real.sqrt (Real.log 2))⁻¹ := by
    rw [← div_eq_mul_inv, one_le_div (Real.sqrt_pos.mpr hlog2)]
    exact hsqrt_ge
  have hn_rpow_le1 : (n : ℝ) ^ (-3 / 16 : ℝ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (by norm_num)
  have hpow_split : (n : ℝ) ^ (-3 / 8 : ℝ) = (n : ℝ) ^ (-3 / 16 : ℝ) * (n : ℝ) ^ (-3 / 16 : ℝ) := by
    rw [← Real.rpow_add (Nat.cast_pos.mpr hn1)]; norm_num
  have hrpow_bd : (n : ℝ) ^ (-3 / 8 : ℝ) ≤
      (Real.sqrt (Real.log 2))⁻¹ * ((n : ℝ) ^ (-3 / 16 : ℝ) * Real.sqrt (Real.log (n : ℝ))) := by
    rw [hpow_split]
    calc (n : ℝ) ^ (-3 / 16 : ℝ) * (n : ℝ) ^ (-3 / 16 : ℝ)
        ≤ (n : ℝ) ^ (-3 / 16 : ℝ) * (1 * (Real.sqrt (Real.log (n : ℝ)) *
            (Real.sqrt (Real.log 2))⁻¹)) := by
          refine mul_le_mul_of_nonneg_left (hn_rpow_le1.trans ?_)
            (Real.rpow_nonneg (Nat.cast_nonneg n) _)
          simpa using hone_le_div
      _ = (Real.sqrt (Real.log 2))⁻¹ * ((n : ℝ) ^ (-3 / 16 : ℝ) *
            Real.sqrt (Real.log (n : ℝ))) := by ring
  have hr_nn : 0 ≤ a * (1 + a / b) ^ (1 / 4 : ℝ) * Real.exp (a / (2 * b)) *
        (n : ℝ) ^ (-3 / 8 : ℝ) +
      b * (1 + a / b) ^ (1 / 8 : ℝ) * Real.exp (a / (4 * b)) * (n : ℝ) ^ (-3 / 16 : ℝ) *
        Real.sqrt (Real.log (n : ℝ)) := by positivity
  have hs_nn : 0 ≤ (n : ℝ) ^ (-3 / 16 : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by positivity
  rw [abs_of_nonneg hr_nn, abs_of_nonneg hs_nn]
  have h1ab : 0 ≤ a * (1 + a / b) ^ (1 / 4 : ℝ) * Real.exp (a / (2 * b)) := by positivity
  calc a * (1 + a / b) ^ (1 / 4 : ℝ) * Real.exp (a / (2 * b)) * (n : ℝ) ^ (-3 / 8 : ℝ) +
        b * (1 + a / b) ^ (1 / 8 : ℝ) * Real.exp (a / (4 * b)) * (n : ℝ) ^ (-3 / 16 : ℝ) *
          Real.sqrt (Real.log (n : ℝ))
      ≤ a * (1 + a / b) ^ (1 / 4 : ℝ) * Real.exp (a / (2 * b)) *
          ((Real.sqrt (Real.log 2))⁻¹ * ((n : ℝ) ^ (-3 / 16 : ℝ) *
            Real.sqrt (Real.log (n : ℝ)))) +
          C₂ * ((n : ℝ) ^ (-3 / 16 : ℝ) * Real.sqrt (Real.log (n : ℝ))) := by
        refine add_le_add (mul_le_mul_of_nonneg_left hrpow_bd h1ab) ?_
        dsimp only [C₂]; linarith [show b * (1 + a / b) ^ (1 / 8 : ℝ) * Real.exp (a / (4 * b)) *
          (n : ℝ) ^ (-3 / 16 : ℝ) * Real.sqrt (Real.log (n : ℝ)) =
          b * (1 + a / b) ^ (1 / 8 : ℝ) * Real.exp (a / (4 * b)) *
            ((n : ℝ) ^ (-3 / 16 : ℝ) * Real.sqrt (Real.log (n : ℝ))) by ring]
    _ = (C₁ + C₂) * ((n : ℝ) ^ (-3 / 16 : ℝ) * Real.sqrt (Real.log (n : ℝ))) := by
        dsimp only [C₁]; ring

end WassersteinRate

/-! ### 4. Growing privacy scale and consistency boundary (Corollary 5.3) -/

section GrowingScale

/-- **Corollary (Corollary 5.3, Eq. (18))**:
for fixed `a > 0`, `g₀ ∈ 𝒫([-a, a])`, and a positive nondecreasing sequence `b_n`,
`W₁(npmle(X), g₀) = O_p(a n^{-3/8} + b_n n^{-3/16} √(log n))` along `Filter.atTop`. -/
theorem w1Dist_npmle_isBigOInProbabilityAt_growing {a : ℝ} (ha : 0 < a) {b : ℕ → ℝ}
    (hb_pos : ∀ n, 0 < b n) (hb_mono : Monotone b)
    (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) :
    IsBigOInProbabilityAt atTop
      (fun n : ℕ ↦ Measure.pi (fun _ : Fin n ↦ mixtureMeasure (b n) g₀))
      (fun (n : ℕ) (X : Fin n → ℝ) ↦ dist (npmleAt ha.le (hb_pos n) g₀ n X) g₀)
      (fun n : ℕ ↦ a * (n : ℝ) ^ (-3 / 8 : ℝ) +
        b n * (n : ℝ) ^ (-3 / 16 : ℝ) * Real.sqrt (Real.log (n : ℝ))) := by
  have : ∀ n, IsProbabilityMeasure (mixtureMeasure (b n) g₀) := fun n ↦
    isProbabilityMeasure_mixtureMeasure (hb_pos n) g₀
  let r : ℕ → ℝ := fun n ↦ hellingerRate a (b n) n
  have hb0 : 0 < b 0 := hb_pos 0
  let K₀ : ℝ := (1 + a / b 0) ^ (1 / 4 : ℝ) * Real.exp (a / (2 * b 0))
  have hK₀_pos : 0 < K₀ := by positivity
  have hr_le : ∀ n : ℕ, r n ≤ K₀ * (n : ℝ) ^ (-3 / 8 : ℝ) := fun n ↦ by
    have hbn := hb_pos n
    have hb0_le : b 0 ≤ b n := hb_mono (Nat.zero_le n)
    have hdiv : a / b n ≤ a / b 0 := div_le_div_of_nonneg_left ha.le hb0 hb0_le
    have hpow : (1 + a / b n) ^ (1 / 4 : ℝ) ≤ (1 + a / b 0) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    have hexp : Real.exp (a / (2 * b n)) ≤ Real.exp (a / (2 * b 0)) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_left ha.le (by positivity) (by linarith))
    have hpref : (1 + a / b n) ^ (1 / 4 : ℝ) * Real.exp (a / (2 * b n)) ≤ K₀ :=
      mul_le_mul hpow hexp (Real.exp_nonneg _) (by positivity)
    exact mul_le_mul_of_nonneg_right hpref (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hr_tend : Tendsto r atTop (𝓝 0) := by
    have hpow_tend : Tendsto (fun n : ℕ ↦ K₀ * (n : ℝ) ^ (-3 / 8 : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-3 / 8 : ℝ)) atTop (𝓝 0) := by
        rw [show (-3 / 8 : ℝ) = -(3 / 8 : ℝ) by norm_num]
        exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 8)).comp
          tendsto_natCast_atTop_atTop
      simpa using h1.const_mul K₀
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow_tend
      (fun n ↦ ?_) hr_le
    have := hb_pos n
    dsimp only [r, hellingerRate]; positivity
  have htail : ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop,
      (Measure.pi (fun _ : Fin n ↦ mixtureMeasure (b n) g₀)).real
        {X : Fin n → ℝ | M * |r n| < |l1DensityDist (b n) (npmleAt ha.le (hb_pos n) g₀ n X) g₀|}
        ≤ ε := fun ε hε ↦ by
    obtain ⟨M, hM, hprob⟩ := l1DensityDist_npmle_isBigOInProbability_uniform ε hε
    refine ⟨M, hM, eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_⟩
    have hpos : 0 < n := hn
    simpa only [npmleAt_of_pos ha.le (hb_pos n) g₀ hpos] using hprob hpos ha.le (hb_pos n) g₀
  have hbase := w1Dist_npmleAt_isBigOInProbabilityAt_of_tail ha.le hb_pos g₀
    (eventually_ge_atTop 1 |>.mono fun n hn ↦ hellingerRate_pos ha.le (hb_pos n) hn)
    hr_tend htail
  let C : ℝ := max K₀ (Real.sqrt (3 / 8 * K₀))
  refine hbase.mono (C := C) ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hbn := hb_pos n
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hr_ge : (n : ℝ) ^ (-3 / 8 : ℝ) ≤ r n :=
    rpow_neg_three_eighths_le_hellingerRate ha.le hbn n
  have hr_pos : 0 < r n := hellingerRate_pos ha.le hbn hn1
  have hlog_inv : Real.log (1 / r n) ≤ (3 / 8 : ℝ) * Real.log (n : ℝ) := by
    have hinv_le : 1 / r n ≤ (n : ℝ) ^ (3 / 8 : ℝ) := by
      have h1 : 1 / r n ≤ 1 / (n : ℝ) ^ (-3 / 8 : ℝ) :=
        one_div_le_one_div_of_le (Real.rpow_pos_of_pos hn_pos _) hr_ge
      have hneg : (-3 / 8 : ℝ) = -(3 / 8 : ℝ) := by norm_num
      rw [hneg, one_div, Real.rpow_neg hn_pos.le] at h1
      simpa only [one_div, inv_inv] using h1
    exact (Real.log_le_log (one_div_pos.mpr hr_pos) hinv_le).trans_eq (Real.log_rpow hn_pos _)
  have hmul_le : r n * Real.log (1 / r n) ≤
      (3 / 8 * K₀) * ((n : ℝ) ^ (-3 / 8 : ℝ) * Real.log (n : ℝ)) := by
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
    calc r n * Real.log (1 / r n)
        ≤ r n * ((3 / 8 : ℝ) * Real.log (n : ℝ)) := mul_le_mul_of_nonneg_left hlog_inv hr_pos.le
      _ ≤ (K₀ * (n : ℝ) ^ (-3 / 8 : ℝ)) * ((3 / 8 : ℝ) * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (hr_le n) (by positivity)
      _ = (3 / 8 * K₀) * ((n : ℝ) ^ (-3 / 8 : ℝ) * Real.log (n : ℝ)) := by ring
  have hsqrt_le : Real.sqrt (r n * Real.log (1 / r n)) ≤
      Real.sqrt (3 / 8 * K₀) * ((n : ℝ) ^ (-3 / 16 : ℝ) * Real.sqrt (Real.log (n : ℝ))) := by
    refine (Real.sqrt_le_sqrt hmul_le).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (Real.rpow_nonneg hn_pos.le _),
      sqrt_rpow_neg_three_eighths hn1]
  have h1 : a * r n ≤ C * (a * (n : ℝ) ^ (-3 / 8 : ℝ)) := by
    calc a * r n ≤ a * (K₀ * (n : ℝ) ^ (-3 / 8 : ℝ)) := mul_le_mul_of_nonneg_left (hr_le n) ha.le
      _ = K₀ * (a * (n : ℝ) ^ (-3 / 8 : ℝ)) := by ring
      _ ≤ C * (a * (n : ℝ) ^ (-3 / 8 : ℝ)) := mul_le_mul_of_nonneg_right (le_max_left _ _)
          (by positivity)
  have h2 : b n * Real.sqrt (r n * Real.log (1 / r n)) ≤
      C * (b n * (n : ℝ) ^ (-3 / 16 : ℝ) * Real.sqrt (Real.log (n : ℝ))) := by
    calc b n * Real.sqrt (r n * Real.log (1 / r n))
        ≤ b n * (Real.sqrt (3 / 8 * K₀) *
            ((n : ℝ) ^ (-3 / 16 : ℝ) * Real.sqrt (Real.log (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left hsqrt_le hbn.le
      _ = Real.sqrt (3 / 8 * K₀) *
            (b n * (n : ℝ) ^ (-3 / 16 : ℝ) * Real.sqrt (Real.log (n : ℝ))) := by ring
      _ ≤ C * (b n * (n : ℝ) ^ (-3 / 16 : ℝ) * Real.sqrt (Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _)
            (mul_nonneg (mul_nonneg hbn.le (Real.rpow_nonneg hn_pos.le _))
              (Real.sqrt_nonneg _))
  have hr_nn : 0 ≤ a * r n + b n * Real.sqrt (r n * Real.log (1 / r n)) := by positivity
  have hs_nn : 0 ≤ a * (n : ℝ) ^ (-3 / 8 : ℝ) +
      b n * (n : ℝ) ^ (-3 / 16 : ℝ) * Real.sqrt (Real.log (n : ℝ)) := by positivity
  rw [abs_of_nonneg hr_nn, abs_of_nonneg hs_nn, mul_add]
  exact add_le_add h1 h2

/-- **Consistency in probability (Corollary 5.3, Eq. (19))**:
under `a > 0`, `b_n > 0` nondecreasing, and `b_n = o(n^{3/16} (log n)^{-1/2})`,
`W₁(npmle(X), g₀) → 0` in probability for every `g₀ ∈ 𝒫([-a, a])`. -/
theorem tendsto_inProbability_w1Dist_npmle_of_b_growth {a : ℝ} (ha : 0 < a) {b : ℕ → ℝ}
    (hb_pos : ∀ n, 0 < b n) (hb_mono : Monotone b)
    (hb_small : Tendsto (fun n : ℕ ↦
      b n / ((n : ℝ) ^ (3 / 16 : ℝ) * (Real.log (n : ℝ)) ^ (-(1 / 2 : ℝ)))) atTop (𝓝 0))
    (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      (Measure.pi (fun _ : Fin n ↦ mixtureMeasure (b n) g₀)).real
        {X : Fin n → ℝ | ε ≤ dist (npmleAt ha.le (hb_pos n) g₀ n X) g₀}) atTop (𝓝 0) := by
  let rate : ℕ → ℝ := fun n ↦
    a * (n : ℝ) ^ (-3 / 8 : ℝ) + b n * (n : ℝ) ^ (-3 / 16 : ℝ) * Real.sqrt (Real.log (n : ℝ))
  have h1 : Tendsto (fun n : ℕ ↦ a * (n : ℝ) ^ (-3 / 8 : ℝ)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-3 / 8 : ℝ)) atTop (𝓝 0) := by
      rw [show (-3 / 8 : ℝ) = -(3 / 8 : ℝ) by norm_num]
      exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 8)).comp
        tendsto_natCast_atTop_atTop
    simpa using hpow.const_mul a
  have h2 : Tendsto
      (fun n : ℕ ↦ b n * (n : ℝ) ^ (-3 / 16 : ℝ) * Real.sqrt (Real.log (n : ℝ)))
      atTop (𝓝 0) := by
    refine hb_small.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    have hneg16 : (-3 / 16 : ℝ) = -(3 / 16 : ℝ) := by norm_num
    rw [Real.rpow_neg hlog_pos.le, ← Real.sqrt_eq_rpow, hneg16,
      Real.rpow_neg hn_pos.le, div_eq_mul_inv, mul_inv, inv_inv]
    ring
  have hrate_tend : Tendsto rate atTop (𝓝 0) := by
    simpa [rate] using h1.add h2
  have hbigO := w1Dist_npmle_isBigOInProbabilityAt_growing ha hb_pos hb_mono g₀
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨M, hM, htail⟩ := hbigO (min (δ / 2) 1) (lt_min (half_pos hδ) zero_lt_one)
  have hM_rate : ∀ᶠ n : ℕ in atTop, M * |rate n| < ε := by
    have hlim : Tendsto (fun n : ℕ ↦ M * |rate n|) atTop (𝓝 0) := by
      simpa using (hrate_tend.abs).const_mul M
    exact (tendsto_order.mp hlim).2 ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htail.and hM_rate)
  refine ⟨N, fun n hn ↦ ?_⟩
  have : IsProbabilityMeasure (mixtureMeasure (b n) g₀) :=
    isProbabilityMeasure_mixtureMeasure (hb_pos n) g₀
  obtain ⟨htn, hmn⟩ := hN n hn
  have hsub : {X : Fin n → ℝ | ε ≤ dist (npmleAt ha.le (hb_pos n) g₀ n X) g₀} ⊆
      {X : Fin n → ℝ | M * |rate n| < |dist (npmleAt ha.le (hb_pos n) g₀ n X) g₀|} := by
    intro X hX
    have hX' : ε ≤ dist (npmleAt ha.le (hb_pos n) g₀ n X) g₀ := hX
    change M * |rate n| < |dist (npmleAt ha.le (hb_pos n) g₀ n X) g₀|
    rw [abs_of_nonneg dist_nonneg]
    exact lt_of_lt_of_le hmn hX'
  have hprob_le : (Measure.pi (fun _ : Fin n ↦ mixtureMeasure (b n) g₀)).real
      {X : Fin n → ℝ | ε ≤ dist (npmleAt ha.le (hb_pos n) g₀ n X) g₀} ≤ min (δ / 2) 1 :=
    (measureReal_mono hsub).trans htn
  have hlt_δ : (Measure.pi (fun _ : Fin n ↦ mixtureMeasure (b n) g₀)).real
      {X : Fin n → ℝ | ε ≤ dist (npmleAt ha.le (hb_pos n) g₀ n X) g₀} < δ :=
    lt_of_le_of_lt hprob_le ((min_le_left _ _).trans_lt (half_lt_self hδ))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact hlt_δ

/-- Privacy-budget reformulation (Corollary 5.3): if `ε_n = 2a / b_n` is positive,
nonincreasing, and `n^{-3/16} (log n)^{1/2} = o(ε_n)`, then `W₁(npmle(X), g₀) → 0` in
probability. -/
theorem tendsto_inProbability_w1Dist_npmle_of_privacyBudget {a : ℝ} (ha : 0 < a) {b : ℕ → ℝ}
    (hb_pos : ∀ n, 0 < b n) (hε_anti : Antitone (fun n ↦ 2 * a / b n))
    (hε_large : Tendsto (fun n : ℕ ↦
      ((n : ℝ) ^ (-3 / 16 : ℝ) * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ)) / (2 * a / b n))
      atTop (𝓝 0))
    (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      (Measure.pi (fun _ : Fin n ↦ mixtureMeasure (b n) g₀)).real
        {X : Fin n → ℝ | ε ≤ dist (npmleAt ha.le (hb_pos n) g₀ n X) g₀}) atTop (𝓝 0) := by
  have hb_mono : Monotone b := fun m n hmn ↦ by
    have hdiv := hε_anti hmn
    have h2a : 0 < 2 * a := by positivity
    exact (div_le_div_iff_of_pos_left h2a (hb_pos n) (hb_pos m)).mp hdiv
  have hb_small : Tendsto (fun n : ℕ ↦
      b n / ((n : ℝ) ^ (3 / 16 : ℝ) * (Real.log (n : ℝ)) ^ (-(1 / 2 : ℝ)))) atTop (𝓝 0) := by
    have h2a := hε_large.const_mul (2 * a)
    rw [mul_zero] at h2a
    refine h2a.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    have hneg16 : (-3 / 16 : ℝ) = -(3 / 16 : ℝ) := by norm_num
    rw [hneg16, Real.rpow_neg hn_pos.le, Real.rpow_neg hlog_pos.le]
    field_simp [ha.ne', (hb_pos n).ne']
  exact tendsto_inProbability_w1Dist_npmle_of_b_growth ha hb_pos hb_mono hb_small g₀ hε

private lemma pos_and_monotone_shiftZero {b : ℕ → ℝ} (hb_pos : ∀ n, 0 < b n)
    (hb_mono : MonotoneOn b (Set.Ici 1)) :
    (∀ n, 0 < if n = 0 then b 1 else b n) ∧ Monotone (fun n ↦ if n = 0 then b 1 else b n) := by
  refine ⟨fun n ↦ ?_, fun m n hmn ↦ ?_⟩
  · split_ifs
    · exact hb_pos 1
    · exact hb_pos n
  · by_cases hm : m = 0
    · subst hm
      by_cases hn : n = 0
      · subst hn; exact le_rfl
      · simp only [↓reduceIte, hn]
        exact hb_mono (le_rfl : (1 : ℕ) ≤ 1) (Nat.one_le_iff_ne_zero.mpr hn)
          (Nat.one_le_iff_ne_zero.mpr hn)
    · have hn : n ≠ 0 := by omega
      simp only [hm, ↓reduceIte, hn]
      exact hb_mono (Nat.one_le_iff_ne_zero.mpr hm) (Nat.one_le_iff_ne_zero.mpr hn) hmn

/-- Growing-scale 1-Wasserstein rate (Corollary 5.3, Eq. (18)) when
`b_n` is positive and nondecreasing on `n ≥ 1`. -/
theorem w1Dist_npmle_isBigOInProbabilityAt_growing_of_monotoneOn {a : ℝ} (ha : 0 < a)
    {b : ℕ → ℝ} (hb_pos : ∀ n, 0 < b n) (hb_mono : MonotoneOn b (Set.Ici 1))
    (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) :
    IsBigOInProbabilityAt atTop
      (fun n : ℕ ↦ Measure.pi (fun _ : Fin n ↦ mixtureMeasure (b n) g₀))
      (fun (n : ℕ) (X : Fin n → ℝ) ↦ dist (npmleAt ha.le (hb_pos n) g₀ n X) g₀)
      (fun n : ℕ ↦ a * (n : ℝ) ^ (-3 / 8 : ℝ) +
        b n * (n : ℝ) ^ (-3 / 16 : ℝ) * Real.sqrt (Real.log (n : ℝ))) := by
  let b' : ℕ → ℝ := fun n ↦ if n = 0 then b 1 else b n
  obtain ⟨hb'_pos, hb'_mono⟩ := pos_and_monotone_shiftZero hb_pos hb_mono
  have hbigO := w1Dist_npmle_isBigOInProbabilityAt_growing ha hb'_pos hb'_mono g₀
  rw [isBigOInProbabilityAt_iff] at hbigO ⊢
  intro ε hε
  obtain ⟨M, hM, htail⟩ := hbigO ε hε
  refine ⟨M, hM, ?_⟩
  filter_upwards [htail, eventually_ge_atTop 1] with n htn hn
  have hpos : 0 < n := hn
  have hb_eq : (if n = 0 then b 1 else b n) = b n := ite_eq_right (fun h ↦ by omega)
  simp only [npmleAt_of_pos _ _ _ hpos, hb_eq] at htn
  simpa only [npmleAt_of_pos _ _ _ hpos] using htn

/-- Consistency in probability (Corollary 5.3, Eq. (19)) when
`b_n` is positive and nondecreasing on `n ≥ 1`. -/
theorem tendsto_inProbability_w1Dist_npmle_of_b_growth_of_monotoneOn {a : ℝ} (ha : 0 < a)
    {b : ℕ → ℝ} (hb_pos : ∀ n, 0 < b n) (hb_mono : MonotoneOn b (Set.Ici 1))
    (hb_small : Tendsto (fun n : ℕ ↦
      b n / ((n : ℝ) ^ (3 / 16 : ℝ) * (Real.log (n : ℝ)) ^ (-(1 / 2 : ℝ)))) atTop (𝓝 0))
    (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      (Measure.pi (fun _ : Fin n ↦ mixtureMeasure (b n) g₀)).real
        {X : Fin n → ℝ | ε ≤ dist (npmleAt ha.le (hb_pos n) g₀ n X) g₀}) atTop (𝓝 0) := by
  let b' : ℕ → ℝ := fun n ↦ if n = 0 then b 1 else b n
  obtain ⟨hb'_pos, hb'_mono⟩ := pos_and_monotone_shiftZero hb_pos hb_mono
  have hb'_small : Tendsto (fun n : ℕ ↦
      b' n / ((n : ℝ) ^ (3 / 16 : ℝ) * (Real.log (n : ℝ)) ^ (-(1 / 2 : ℝ)))) atTop (𝓝 0) := by
    refine hb_small.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hb_eq : b' n = b n := ite_eq_right (fun h ↦ by omega)
    simp only [hb_eq]
  have htend := tendsto_inProbability_w1Dist_npmle_of_b_growth ha hb'_pos hb'_mono hb'_small g₀ hε
  refine htend.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hpos : 0 < n := hn
  have hb_eq' : (if n = 0 then b 1 else b n) = b n := ite_eq_right (fun h ↦ by omega)
  simp only [npmleAt_of_pos _ _ _ hpos, hb_eq']

/-- Unconditional non-degenerate joint-hypothesis witness for Corollary 5.3
(`tendsto_inProbability_w1Dist_npmle_of_b_growth` and
`tendsto_inProbability_w1Dist_npmle_of_privacyBudget`) using `a = 1`, the Section 6 schedule
`b n = ((n + 1 : ℝ) / 50) ^ (1 / 8 : ℝ)`, and `g₀ = uniform [-1, 1]`. -/
theorem exists_nontrivial_b_growth_witness :
    ∃ (a : ℝ) (b : ℕ → ℝ) (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) (ha : 0 < a),
      Nontrivial (MeasureTheory.WassersteinIcc 1 (-a) a) ∧
        g₀ ≠ MeasureTheory.WassersteinIcc.dirac 0 ⟨by linarith, ha.le⟩ ∧
        (∀ n, 0 < b n) ∧ Monotone b ∧ Antitone (fun n ↦ 2 * a / b n) ∧
        Tendsto (fun n : ℕ ↦
          b n / ((n : ℝ) ^ (3 / 16 : ℝ) * (Real.log (n : ℝ)) ^ (-(1 / 2 : ℝ))))
          atTop (𝓝 0) := by
  let b : ℕ → ℝ := fun n ↦ ((n + 1 : ℝ) / 50) ^ (1 / 8 : ℝ)
  have hb_pos : ∀ n, 0 < b n := fun n ↦ by dsimp only [b]; positivity
  have hb_mono : Monotone b := fun m n hmn ↦
    Real.rpow_le_rpow (by positivity) (by gcongr) (by norm_num)
  let h0 : (0 : ℝ) ∈ Set.Icc (-1) 1 := ⟨by norm_num, by norm_num⟩
  have hne : MeasureTheory.WassersteinIcc.uniform (p := 1) (by norm_num : (-1 : ℝ) < 1) ≠
      MeasureTheory.WassersteinIcc.dirac 0 h0 := by
    intro h_eq
    have hcdf := congrFun (congrArg MeasureTheory.WassersteinIcc.cdf h_eq) (-(1 / 2 : ℝ))
    rw [MeasureTheory.WassersteinIcc.cdf_uniform,
      MeasureTheory.WassersteinIcc.cdf_dirac 0 h0] at hcdf
    norm_num at hcdf
  refine ⟨1, b, MeasureTheory.WassersteinIcc.uniform (by norm_num : (-1 : ℝ) < 1),
    zero_lt_one, MeasureTheory.WassersteinIcc.nontrivial_of_lt 1 (by norm_num : (-1 : ℝ) < 1),
    hne, hb_pos, hb_mono, fun m n hmn ↦
      div_le_div_of_nonneg_left (by norm_num) (hb_pos m) (hb_mono hmn), ?_⟩
  have hupper_tend : Tendsto (fun n : ℕ ↦
      (32 * (1 / 25 : ℝ) ^ (1 / 8 : ℝ)) * (n : ℝ) ^ (-(1 / 32 : ℝ))) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 32 : ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 32)).comp tendsto_natCast_atTop_atTop
    simpa using hpow.const_mul (32 * (1 / 25 : ℝ) ^ (1 / 8 : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tend ?_ ?_
  · filter_upwards [eventually_ge_atTop 4] with n hn
    have hbn := hb_pos n
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    positivity
  · filter_upwards [eventually_ge_atTop 4] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      rw [Real.exp_neg] at h1
      have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
      have hmul : (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤ 1 := by
        simpa [inv_mul_cancel₀ hpos.ne'] using mul_le_mul_of_nonneg_right h1 hpos.le
      linarith
    have hexp1 : Real.exp 1 ≤ 4 := by
      rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hlog1 : 1 ≤ Real.log (n : ℝ) := (Real.le_log_iff_exp_le hn_pos).mpr (hexp1.trans hn4)
    have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans_le hlog1
    have hsqrt_le : Real.sqrt (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) :=
      Real.sqrt_le_iff.mpr ⟨hlog_pos.le, by nlinarith⟩
    have hlog_le : Real.log (n : ℝ) ≤ 32 * (n : ℝ) ^ (1 / 32 : ℝ) := by
      have h := Real.log_le_rpow_div hn_pos.le (by norm_num : (0 : ℝ) < 1 / 32)
      linarith [show (n : ℝ) ^ (1 / 32 : ℝ) / (1 / 32 : ℝ) = 32 * (n : ℝ) ^ (1 / 32 : ℝ) by ring]
    have hb_le : b n ≤ (1 / 25 : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) := by
      have harg : (n + 1 : ℝ) / 50 ≤ (1 / 25 : ℝ) * (n : ℝ) := by linarith
      exact (Real.rpow_le_rpow (by positivity) harg (by norm_num)).trans_eq
        (Real.mul_rpow (by norm_num) hn_pos.le)
    have hrew : b n / ((n : ℝ) ^ (3 / 16 : ℝ) * (Real.log (n : ℝ)) ^ (-(1 / 2 : ℝ))) =
        b n * (n : ℝ) ^ (-(3 / 16 : ℝ)) * Real.sqrt (Real.log (n : ℝ)) := by
      rw [Real.rpow_neg hlog_pos.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv, mul_inv, inv_inv,
        ← Real.rpow_neg hn_pos.le]
      ring
    rw [hrew]
    calc b n * (n : ℝ) ^ (-(3 / 16 : ℝ)) * Real.sqrt (Real.log (n : ℝ))
        ≤ ((1 / 25 : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ)) *
            (n : ℝ) ^ (-(3 / 16 : ℝ)) * (32 * (n : ℝ) ^ (1 / 32 : ℝ)) := by
          gcongr
          exact hsqrt_le.trans hlog_le
      _ = (32 * (1 / 25 : ℝ) ^ (1 / 8 : ℝ)) *
            ((n : ℝ) ^ (1 / 8 : ℝ) * (n : ℝ) ^ (-(3 / 16 : ℝ)) * (n : ℝ) ^ (1 / 32 : ℝ)) := by
          ring
      _ = (32 * (1 / 25 : ℝ) ^ (1 / 8 : ℝ)) * (n : ℝ) ^ (-(1 / 32 : ℝ)) := by
          rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
          norm_num

end GrowingScale

/-! ### 5. Privacy-budget equivalences and `AntitoneOn` consistency -/

section PrivacyBudgetEquivalence

/-- Equivalence between monotonicity of `b` and antitonicity of the privacy budget
`ε n = 2 * a / b n` for `a > 0` and `∀ n, 0 < b n`. -/
theorem monotone_b_iff_antitone_privacyBudget {a : ℝ} (ha : 0 < a) {b : ℕ → ℝ}
    (hb_pos : ∀ n, 0 < b n) :
    Monotone b ↔ Antitone (fun n ↦ 2 * a / b n) := by
  have h2a : 0 < 2 * a := by positivity
  exact ⟨fun hb _ _ hmn ↦ (div_le_div_iff_of_pos_left h2a (hb_pos _) (hb_pos _)).mpr (hb hmn),
    fun hε _ _ hmn ↦ (div_le_div_iff_of_pos_left h2a (hb_pos _) (hb_pos _)).mp (hε hmn)⟩

/-- Equivalence between monotonicity of `b` on `Set.Ici 1` and antitonicity of the privacy
budget `ε n = 2 * a / b n` on `Set.Ici 1` for `a > 0` and `∀ n, 0 < b n`. -/
theorem monotoneOn_b_iff_antitoneOn_privacyBudget {a : ℝ} (ha : 0 < a) {b : ℕ → ℝ}
    (hb_pos : ∀ n, 0 < b n) :
    MonotoneOn b (Set.Ici 1) ↔ AntitoneOn (fun n ↦ 2 * a / b n) (Set.Ici 1) := by
  have h2a : 0 < 2 * a := by positivity
  exact ⟨fun hb _ hm _ hn hmn ↦
      (div_le_div_iff_of_pos_left h2a (hb_pos _) (hb_pos _)).mpr (hb hm hn hmn),
    fun hε _ hm _ hn hmn ↦
      (div_le_div_iff_of_pos_left h2a (hb_pos _) (hb_pos _)).mp (hε hm hn hmn)⟩

/-- Exact equivalence between the noise-scale growth condition Eq. (19)
`b n = o(n^{3/16} (log n)^{-1/2})` and the privacy-budget boundary condition
`n^{-3/16} (log n)^{1/2} = o(2 * a / b n)` (Corollary 5.3) for `a > 0` and
`∀ n, 0 < b n`. -/
theorem b_growth_iff_privacyBudget_growth {a : ℝ} (ha : 0 < a) {b : ℕ → ℝ}
    (hb_pos : ∀ n, 0 < b n) :
    Tendsto (fun n : ℕ ↦
      b n / ((n : ℝ) ^ (3 / 16 : ℝ) * (Real.log (n : ℝ)) ^ (-(1 / 2 : ℝ)))) atTop (𝓝 0) ↔
    Tendsto (fun n : ℕ ↦
      ((n : ℝ) ^ (-3 / 16 : ℝ) * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ)) / (2 * a / b n))
      atTop (𝓝 0) := by
  have hratio : ∀ᶠ n : ℕ in atTop,
      ((n : ℝ) ^ (-3 / 16 : ℝ) * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ)) / (2 * a / b n) =
        (2 * a)⁻¹ *
          (b n / ((n : ℝ) ^ (3 / 16 : ℝ) * (Real.log (n : ℝ)) ^ (-(1 / 2 : ℝ)))) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
    have hneg16 : (-3 / 16 : ℝ) = -(3 / 16 : ℝ) := by norm_num
    rw [hneg16, Real.rpow_neg hn_pos.le, Real.rpow_neg hlog_pos.le]
    field_simp [ha.ne', (hb_pos n).ne', (Real.rpow_pos_of_pos hn_pos _).ne',
      (Real.rpow_pos_of_pos hlog_pos _).ne']
  constructor
  · intro hb_small
    have hlim := hb_small.const_mul (2 * a)⁻¹
    rw [mul_zero] at hlim
    exact hlim.congr' (hratio.mono fun _ h ↦ h.symm)
  · intro hε_large
    have hlim := hε_large.const_mul (2 * a)
    rw [mul_zero] at hlim
    refine hlim.congr' (hratio.mono fun n h ↦ ?_)
    rw [h, ← mul_assoc, mul_inv_cancel₀ (by positivity : (2 * a : ℝ) ≠ 0), one_mul]

/-- Combined equivalence between global monotonicity + growth of `b` and global antitonicity +
boundary growth of `ε n = 2 * a / b n`. -/
theorem monotone_and_b_growth_iff_antitone_and_privacyBudget_growth {a : ℝ} (ha : 0 < a)
    {b : ℕ → ℝ} (hb_pos : ∀ n, 0 < b n) :
    (Monotone b ∧ Tendsto (fun n : ℕ ↦
      b n / ((n : ℝ) ^ (3 / 16 : ℝ) * (Real.log (n : ℝ)) ^ (-(1 / 2 : ℝ)))) atTop (𝓝 0)) ↔
    (Antitone (fun n ↦ 2 * a / b n) ∧ Tendsto (fun n : ℕ ↦
      ((n : ℝ) ^ (-3 / 16 : ℝ) * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ)) / (2 * a / b n))
      atTop (𝓝 0)) :=
  (monotone_b_iff_antitone_privacyBudget ha hb_pos).and
    (b_growth_iff_privacyBudget_growth ha hb_pos)

/-- Combined equivalence between `MonotoneOn ... (Set.Ici 1)` + growth of `b` and
`AntitoneOn ... (Set.Ici 1)` + boundary growth of `ε n = 2 * a / b n`. -/
theorem monotoneOn_and_b_growth_iff_antitoneOn_and_privacyBudget_growth {a : ℝ} (ha : 0 < a)
    {b : ℕ → ℝ} (hb_pos : ∀ n, 0 < b n) :
    (MonotoneOn b (Set.Ici 1) ∧ Tendsto (fun n : ℕ ↦
      b n / ((n : ℝ) ^ (3 / 16 : ℝ) * (Real.log (n : ℝ)) ^ (-(1 / 2 : ℝ)))) atTop (𝓝 0)) ↔
    (AntitoneOn (fun n ↦ 2 * a / b n) (Set.Ici 1) ∧ Tendsto (fun n : ℕ ↦
      ((n : ℝ) ^ (-3 / 16 : ℝ) * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ)) / (2 * a / b n))
      atTop (𝓝 0)) :=
  (monotoneOn_b_iff_antitoneOn_privacyBudget ha hb_pos).and
    (b_growth_iff_privacyBudget_growth ha hb_pos)

/-- Growing-scale 1-Wasserstein rate (Corollary 5.3, Eq. (18)) when
`ε_n = 2a / b_n` is positive and nonincreasing on `n ≥ 1`. -/
theorem w1Dist_npmle_isBigOInProbabilityAt_growing_of_antitoneOn {a : ℝ} (ha : 0 < a)
    {b : ℕ → ℝ} (hb_pos : ∀ n, 0 < b n)
    (hε_anti : AntitoneOn (fun n ↦ 2 * a / b n) (Set.Ici 1))
    (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) :
    IsBigOInProbabilityAt atTop
      (fun n : ℕ ↦ Measure.pi (fun _ : Fin n ↦ mixtureMeasure (b n) g₀))
      (fun (n : ℕ) (X : Fin n → ℝ) ↦ dist (npmleAt ha.le (hb_pos n) g₀ n X) g₀)
      (fun n : ℕ ↦ a * (n : ℝ) ^ (-3 / 8 : ℝ) +
        b n * (n : ℝ) ^ (-3 / 16 : ℝ) * Real.sqrt (Real.log (n : ℝ))) :=
  w1Dist_npmle_isBigOInProbabilityAt_growing_of_monotoneOn ha hb_pos
    ((monotoneOn_b_iff_antitoneOn_privacyBudget ha hb_pos).mpr hε_anti) g₀

/-- Privacy-budget reformulation (Corollary 5.3) when `ε_n = 2a / b_n` is
positive, nonincreasing on `n ≥ 1`, and `n^{-3/16} (log n)^{1/2} = o(ε_n)`. -/
theorem tendsto_inProbability_w1Dist_npmle_of_privacyBudget_of_antitoneOn {a : ℝ} (ha : 0 < a)
    {b : ℕ → ℝ} (hb_pos : ∀ n, 0 < b n)
    (hε_anti : AntitoneOn (fun n ↦ 2 * a / b n) (Set.Ici 1))
    (hε_large : Tendsto (fun n : ℕ ↦
      ((n : ℝ) ^ (-3 / 16 : ℝ) * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ)) / (2 * a / b n))
      atTop (𝓝 0))
    (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      (Measure.pi (fun _ : Fin n ↦ mixtureMeasure (b n) g₀)).real
        {X : Fin n → ℝ | ε ≤ dist (npmleAt ha.le (hb_pos n) g₀ n X) g₀}) atTop (𝓝 0) :=
  tendsto_inProbability_w1Dist_npmle_of_b_growth_of_monotoneOn ha hb_pos
    ((monotoneOn_b_iff_antitoneOn_privacyBudget ha hb_pos).mpr hε_anti)
    ((b_growth_iff_privacyBudget_growth ha hb_pos).mpr hε_large) g₀ hε

end PrivacyBudgetEquivalence

/-! ### 6. General `IsNPMLE`-predicate convergence rate corollaries -/

section GeneralNPMLECorollaries

private lemma isBigOInProbabilityAt_of_isNPMLE_congr {a : ℝ} (ha : 0 ≤ a) {b : ℕ → ℝ}
    (hb : ∀ n, 0 < b n) (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a)
    {gHat : (n : ℕ) → (Fin n → ℝ) → MeasureTheory.WassersteinIcc 1 (-a) a}
    (hgHat : ∀ n, 0 < n → ∀ X : Fin n → ℝ, IsNPMLE (b n) X (gHat n X))
    (F : MeasureTheory.WassersteinIcc 1 (-a) a → ℝ) {r : ℕ → ℝ}
    (hnpmle : IsBigOInProbabilityAt atTop
      (fun n : ℕ ↦ Measure.pi (fun _ : Fin n ↦ mixtureMeasure (b n) g₀))
      (fun (n : ℕ) (X : Fin n → ℝ) ↦ F (npmleAt ha (hb n) g₀ n X)) r) :
    IsBigOInProbabilityAt atTop
      (fun n : ℕ ↦ Measure.pi (fun _ : Fin n ↦ mixtureMeasure (b n) g₀))
      (fun (n : ℕ) (X : Fin n → ℝ) ↦ F (gHat n X)) r := fun ε hε ↦ by
  obtain ⟨M, hM, htail⟩ := hnpmle ε hε
  refine ⟨M, hM, ?_⟩
  filter_upwards [htail, eventually_ge_atTop 1] with n htn hn
  have hpos : 0 < n := hn
  have h_eq : gHat n = npmleAt ha (hb n) g₀ n := funext fun X ↦
    (npmle_eq_of_isNPMLE hpos ha (hb n) (hgHat n hpos X)).trans
      (npmleAt_of_pos ha (hb n) g₀ hpos X).symm
  simpa only [h_eq] using htn

private lemma tendsto_inProbability_of_isNPMLE_congr {a : ℝ} (ha : 0 ≤ a) {b : ℕ → ℝ}
    (hb : ∀ n, 0 < b n) (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a)
    {gHat : (n : ℕ) → (Fin n → ℝ) → MeasureTheory.WassersteinIcc 1 (-a) a}
    (hgHat : ∀ n, 0 < n → ∀ X : Fin n → ℝ, IsNPMLE (b n) X (gHat n X))
    {ε : ℝ}
    (hnpmle : Tendsto (fun n : ℕ ↦
      (Measure.pi (fun _ : Fin n ↦ mixtureMeasure (b n) g₀)).real
        {X : Fin n → ℝ | ε ≤ dist (npmleAt ha (hb n) g₀ n X) g₀}) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
      (Measure.pi (fun _ : Fin n ↦ mixtureMeasure (b n) g₀)).real
        {X : Fin n → ℝ | ε ≤ dist (gHat n X) g₀}) atTop (𝓝 0) := by
  refine hnpmle.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hpos : 0 < n := hn
  have h_eq : gHat n = npmleAt ha (hb n) g₀ n := funext fun X ↦
    (npmle_eq_of_isNPMLE hpos ha (hb n) (hgHat n hpos X)).trans
      (npmleAt_of_pos ha (hb n) g₀ hpos X).symm
  simp only [h_eq]

/-- Uniform non-asymptotic Hellinger `O_p(r_n)` tail control (Theorem 5.1,
Eq. (16)) for any estimator `gHat` satisfying `IsNPMLE`. -/
theorem hellingerDist_isBigOInProbability_uniform_of_isNPMLE :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ {n : ℕ}, 0 < n → ∀ {a b : ℝ}, 0 ≤ a → 0 < b →
      ∀ (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a)
      (gHat : (Fin n → ℝ) → MeasureTheory.WassersteinIcc 1 (-a) a),
      (∀ X : Fin n → ℝ, IsNPMLE b X (gHat X)) →
      (Measure.pi (fun _ : Fin n ↦ mixtureMeasure b g₀)).real
        {X : Fin n → ℝ |
          M * |hellingerRate a b n| <
            |hellingerDist (mixtureMeasure b (gHat X)) (mixtureMeasure b g₀)|} ≤ ε := by
  intro ε hε
  obtain ⟨M, hM, htail⟩ := hellingerDist_npmle_isBigOInProbability_uniform ε hε
  refine ⟨M, hM, fun {n} hn {a b} ha hb g₀ gHat hgHat ↦ ?_⟩
  have h_eq : gHat = npmle hn ha hb := funext fun X ↦ npmle_eq_of_isNPMLE hn ha hb (hgHat X)
  simpa only [h_eq] using htail hn ha hb g₀

/-- Uniform `IsBigOInProbability` over `n : ℕ+` for Hellinger error (Theorem 5.1,
Eq. (16)) for any estimator `gHat` satisfying `IsNPMLE`. -/
theorem hellingerDist_isBigOInProbability_pnat_of_isNPMLE {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a)
    (gHat : (n : ℕ+) → (Fin (n : ℕ) → ℝ) → MeasureTheory.WassersteinIcc 1 (-a) a)
    (hgHat : ∀ (n : ℕ+) (X : Fin (n : ℕ) → ℝ), IsNPMLE b X (gHat n X)) :
    IsBigOInProbability
      (fun n : ℕ+ ↦ Measure.pi (fun _ : Fin (n : ℕ) ↦ mixtureMeasure b g₀))
      (fun (n : ℕ+) (X : Fin (n : ℕ) → ℝ) ↦
        hellingerDist (mixtureMeasure b (gHat n X)) (mixtureMeasure b g₀))
      (fun n : ℕ+ ↦ hellingerRate a b n) := fun ε hε ↦ by
  obtain ⟨M, hM, htail⟩ := hellingerDist_isBigOInProbability_uniform_of_isNPMLE ε hε
  exact ⟨M, hM, fun n ↦ htail n.pos ha hb g₀ (gHat n) (hgHat n)⟩

/-- **Theorem (Theorem 5.1, Eq. (16))**:
for any estimator `gHat` satisfying `IsNPMLE` for `n > 0`,
`H(m_{gHat_n(X)}, m_{g₀}) = O_p((1 + a/b)^(1/4) e^{a/(2b)} n^{-3/8})`. -/
theorem hellingerDist_isBigOInProbabilityAt_of_isNPMLE {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a)
    (gHat : (n : ℕ) → (Fin n → ℝ) → MeasureTheory.WassersteinIcc 1 (-a) a)
    (hgHat : ∀ n, 0 < n → ∀ X : Fin n → ℝ, IsNPMLE b X (gHat n X)) :
    IsBigOInProbabilityAt atTop
      (fun n : ℕ ↦ Measure.pi (fun _ : Fin n ↦ mixtureMeasure b g₀))
      (fun (n : ℕ) (X : Fin n → ℝ) ↦
        hellingerDist (mixtureMeasure b (gHat n X)) (mixtureMeasure b g₀))
      (fun n : ℕ ↦ hellingerRate a b n) :=
  isBigOInProbabilityAt_of_isNPMLE_congr ha (fun _ ↦ hb) g₀ (fun n hn X ↦ hgHat n hn X)
    (fun g ↦ hellingerDist (mixtureMeasure b g) (mixtureMeasure b g₀))
    (hellingerDist_npmle_isBigOInProbabilityAt ha hb g₀)

/-- Uniform non-asymptotic $L^1$ privatized-density `O_p(r_n)` tail control
(Corollary 5.2) for any estimator `gHat` satisfying `IsNPMLE`. -/
theorem l1DensityDist_isBigOInProbability_uniform_of_isNPMLE :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∀ {n : ℕ}, 0 < n → ∀ {a b : ℝ}, 0 ≤ a → 0 < b →
      ∀ (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a)
      (gHat : (Fin n → ℝ) → MeasureTheory.WassersteinIcc 1 (-a) a),
      (∀ X : Fin n → ℝ, IsNPMLE b X (gHat X)) →
      (Measure.pi (fun _ : Fin n ↦ mixtureMeasure b g₀)).real
        {X : Fin n → ℝ | M * |hellingerRate a b n| < |l1DensityDist b (gHat X) g₀|} ≤ ε := by
  intro ε hε
  obtain ⟨M, hM, htail⟩ := l1DensityDist_npmle_isBigOInProbability_uniform ε hε
  refine ⟨M, hM, fun {n} hn {a b} ha hb g₀ gHat hgHat ↦ ?_⟩
  have h_eq : gHat = npmle hn ha hb := funext fun X ↦ npmle_eq_of_isNPMLE hn ha hb (hgHat X)
  simpa only [h_eq] using htail hn ha hb g₀

/-- Uniform `IsBigOInProbability` over `n : ℕ+` for privatized density $L^1$ error
(Corollary 5.2) for any estimator `gHat` satisfying `IsNPMLE`. -/
theorem l1DensityDist_isBigOInProbability_pnat_of_isNPMLE {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a)
    (gHat : (n : ℕ+) → (Fin (n : ℕ) → ℝ) → MeasureTheory.WassersteinIcc 1 (-a) a)
    (hgHat : ∀ (n : ℕ+) (X : Fin (n : ℕ) → ℝ), IsNPMLE b X (gHat n X)) :
    IsBigOInProbability
      (fun n : ℕ+ ↦ Measure.pi (fun _ : Fin (n : ℕ) ↦ mixtureMeasure b g₀))
      (fun (n : ℕ+) (X : Fin (n : ℕ) → ℝ) ↦ l1DensityDist b (gHat n X) g₀)
      (fun n : ℕ+ ↦ hellingerRate a b n) := fun ε hε ↦ by
  obtain ⟨M, hM, htail⟩ := l1DensityDist_isBigOInProbability_uniform_of_isNPMLE ε hε
  exact ⟨M, hM, fun n ↦ htail n.pos ha hb g₀ (gHat n) (hgHat n)⟩

/-- Asymptotic $L^1$ convergence rate for the privatized observation density (Corollary 5.2)
for any estimator `gHat` satisfying `IsNPMLE` for `n > 0`. -/
theorem l1DensityDist_isBigOInProbabilityAt_of_isNPMLE {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a)
    (gHat : (n : ℕ) → (Fin n → ℝ) → MeasureTheory.WassersteinIcc 1 (-a) a)
    (hgHat : ∀ n, 0 < n → ∀ X : Fin n → ℝ, IsNPMLE b X (gHat n X)) :
    IsBigOInProbabilityAt atTop
      (fun n : ℕ ↦ Measure.pi (fun _ : Fin n ↦ mixtureMeasure b g₀))
      (fun (n : ℕ) (X : Fin n → ℝ) ↦ l1DensityDist b (gHat n X) g₀)
      (fun n : ℕ ↦ hellingerRate a b n) :=
  isBigOInProbabilityAt_of_isNPMLE_congr ha (fun _ ↦ hb) g₀ (fun n hn X ↦ hgHat n hn X)
    (fun g ↦ l1DensityDist b g g₀) (l1DensityDist_npmle_isBigOInProbabilityAt ha hb g₀)

/-- **Corollary (Corollary 5.2, Eq. (17))**:
for any estimator `gHat` satisfying `IsNPMLE` for `n > 0`,
`W₁(gHat_n(X), g₀) = O_p(a * r_n + b * √(r_n * log (1 / r_n)))`. -/
theorem w1Dist_isBigOInProbabilityAt_of_isNPMLE {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a)
    (gHat : (n : ℕ) → (Fin n → ℝ) → MeasureTheory.WassersteinIcc 1 (-a) a)
    (hgHat : ∀ n, 0 < n → ∀ X : Fin n → ℝ, IsNPMLE b X (gHat n X)) :
    IsBigOInProbabilityAt atTop
      (fun n : ℕ ↦ Measure.pi (fun _ : Fin n ↦ mixtureMeasure b g₀))
      (fun (n : ℕ) (X : Fin n → ℝ) ↦ dist (gHat n X) g₀)
      (fun n : ℕ ↦ a * hellingerRate a b n +
        b * Real.sqrt (hellingerRate a b n * Real.log (1 / hellingerRate a b n))) :=
  isBigOInProbabilityAt_of_isNPMLE_congr ha (fun _ ↦ hb) g₀ (fun n hn X ↦ hgHat n hn X)
    (fun g ↦ dist g g₀) (w1Dist_npmle_isBigOInProbabilityAt ha hb g₀)

/-- Expanded 1-Wasserstein convergence rate (Corollary 5.2) for any estimator `gHat`
satisfying `IsNPMLE` for `n > 0`. -/
theorem w1Dist_isBigOInProbabilityAt_expanded_of_isNPMLE {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a)
    (gHat : (n : ℕ) → (Fin n → ℝ) → MeasureTheory.WassersteinIcc 1 (-a) a)
    (hgHat : ∀ n, 0 < n → ∀ X : Fin n → ℝ, IsNPMLE b X (gHat n X)) :
    IsBigOInProbabilityAt atTop
      (fun n : ℕ ↦ Measure.pi (fun _ : Fin n ↦ mixtureMeasure b g₀))
      (fun (n : ℕ) (X : Fin n → ℝ) ↦ dist (gHat n X) g₀)
      (fun n : ℕ ↦
        a * (1 + a / b) ^ (1 / 4 : ℝ) * Real.exp (a / (2 * b)) * (n : ℝ) ^ (-3 / 8 : ℝ) +
          b * (1 + a / b) ^ (1 / 8 : ℝ) * Real.exp (a / (4 * b)) * (n : ℝ) ^ (-3 / 16 : ℝ) *
            Real.sqrt (Real.log (n : ℝ))) :=
  isBigOInProbabilityAt_of_isNPMLE_congr ha (fun _ ↦ hb) g₀ (fun n hn X ↦ hgHat n hn X)
    (fun g ↦ dist g g₀) (w1Dist_npmle_isBigOInProbabilityAt_expanded ha hb g₀)

/-- Fixed-`(a, b)` leading-order 1-Wasserstein convergence rate (Corollary 5.2):
`W₁(gHat_n(X), g₀) = O_p(n^{-3/16} √(log n))` for any `gHat` satisfying `IsNPMLE` for `n > 0`. -/
theorem w1Dist_isBigOInProbabilityAt_fixed_of_isNPMLE {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a)
    (gHat : (n : ℕ) → (Fin n → ℝ) → MeasureTheory.WassersteinIcc 1 (-a) a)
    (hgHat : ∀ n, 0 < n → ∀ X : Fin n → ℝ, IsNPMLE b X (gHat n X)) :
    IsBigOInProbabilityAt atTop
      (fun n : ℕ ↦ Measure.pi (fun _ : Fin n ↦ mixtureMeasure b g₀))
      (fun (n : ℕ) (X : Fin n → ℝ) ↦ dist (gHat n X) g₀)
      (fun n : ℕ ↦ (n : ℝ) ^ (-3 / 16 : ℝ) * Real.sqrt (Real.log (n : ℝ))) :=
  isBigOInProbabilityAt_of_isNPMLE_congr ha (fun _ ↦ hb) g₀ (fun n hn X ↦ hgHat n hn X)
    (fun g ↦ dist g g₀) (w1Dist_npmle_isBigOInProbabilityAt_fixed ha hb g₀)

/-- Growing-scale 1-Wasserstein rate (Corollary 5.3, Eq. (18)) for any
`gHat` satisfying `IsNPMLE` for `n > 0` under `Monotone b`. -/
theorem w1Dist_isBigOInProbabilityAt_growing_of_isNPMLE {a : ℝ} (ha : 0 < a) {b : ℕ → ℝ}
    (hb_pos : ∀ n, 0 < b n) (hb_mono : Monotone b)
    (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a)
    (gHat : (n : ℕ) → (Fin n → ℝ) → MeasureTheory.WassersteinIcc 1 (-a) a)
    (hgHat : ∀ n, 0 < n → ∀ X : Fin n → ℝ, IsNPMLE (b n) X (gHat n X)) :
    IsBigOInProbabilityAt atTop
      (fun n : ℕ ↦ Measure.pi (fun _ : Fin n ↦ mixtureMeasure (b n) g₀))
      (fun (n : ℕ) (X : Fin n → ℝ) ↦ dist (gHat n X) g₀)
      (fun n : ℕ ↦ a * (n : ℝ) ^ (-3 / 8 : ℝ) +
        b n * (n : ℝ) ^ (-3 / 16 : ℝ) * Real.sqrt (Real.log (n : ℝ))) :=
  isBigOInProbabilityAt_of_isNPMLE_congr ha.le hb_pos g₀ hgHat (fun g ↦ dist g g₀)
    (w1Dist_npmle_isBigOInProbabilityAt_growing ha hb_pos hb_mono g₀)

/-- Growing-scale 1-Wasserstein rate (Corollary 5.3, Eq. (18)) for any
`gHat` satisfying `IsNPMLE` for `n > 0` under `MonotoneOn b (Set.Ici 1)`. -/
theorem w1Dist_isBigOInProbabilityAt_growing_of_monotoneOn_of_isNPMLE {a : ℝ} (ha : 0 < a)
    {b : ℕ → ℝ} (hb_pos : ∀ n, 0 < b n) (hb_mono : MonotoneOn b (Set.Ici 1))
    (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a)
    (gHat : (n : ℕ) → (Fin n → ℝ) → MeasureTheory.WassersteinIcc 1 (-a) a)
    (hgHat : ∀ n, 0 < n → ∀ X : Fin n → ℝ, IsNPMLE (b n) X (gHat n X)) :
    IsBigOInProbabilityAt atTop
      (fun n : ℕ ↦ Measure.pi (fun _ : Fin n ↦ mixtureMeasure (b n) g₀))
      (fun (n : ℕ) (X : Fin n → ℝ) ↦ dist (gHat n X) g₀)
      (fun n : ℕ ↦ a * (n : ℝ) ^ (-3 / 8 : ℝ) +
        b n * (n : ℝ) ^ (-3 / 16 : ℝ) * Real.sqrt (Real.log (n : ℝ))) :=
  isBigOInProbabilityAt_of_isNPMLE_congr ha.le hb_pos g₀ hgHat (fun g ↦ dist g g₀)
    (w1Dist_npmle_isBigOInProbabilityAt_growing_of_monotoneOn ha hb_pos hb_mono g₀)

/-- Consistency in probability (Corollary 5.3, Eq. (19)) for any
estimator `gHat` satisfying `IsNPMLE` for `n > 0` under `Monotone b`. -/
theorem tendsto_inProbability_w1Dist_of_b_growth_of_isNPMLE {a : ℝ} (ha : 0 < a) {b : ℕ → ℝ}
    (hb_pos : ∀ n, 0 < b n) (hb_mono : Monotone b)
    (hb_small : Tendsto (fun n : ℕ ↦
      b n / ((n : ℝ) ^ (3 / 16 : ℝ) * (Real.log (n : ℝ)) ^ (-(1 / 2 : ℝ)))) atTop (𝓝 0))
    (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a)
    (gHat : (n : ℕ) → (Fin n → ℝ) → MeasureTheory.WassersteinIcc 1 (-a) a)
    (hgHat : ∀ n, 0 < n → ∀ X : Fin n → ℝ, IsNPMLE (b n) X (gHat n X))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      (Measure.pi (fun _ : Fin n ↦ mixtureMeasure (b n) g₀)).real
        {X : Fin n → ℝ | ε ≤ dist (gHat n X) g₀}) atTop (𝓝 0) :=
  tendsto_inProbability_of_isNPMLE_congr ha.le hb_pos g₀ hgHat
    (tendsto_inProbability_w1Dist_npmle_of_b_growth ha hb_pos hb_mono hb_small g₀ hε)

/-- Consistency in probability (Corollary 5.3, Eq. (19)) for any
estimator `gHat` satisfying `IsNPMLE` for `n > 0` under `MonotoneOn b (Set.Ici 1)`. -/
theorem tendsto_inProbability_w1Dist_of_b_growth_of_monotoneOn_of_isNPMLE {a : ℝ} (ha : 0 < a)
    {b : ℕ → ℝ} (hb_pos : ∀ n, 0 < b n) (hb_mono : MonotoneOn b (Set.Ici 1))
    (hb_small : Tendsto (fun n : ℕ ↦
      b n / ((n : ℝ) ^ (3 / 16 : ℝ) * (Real.log (n : ℝ)) ^ (-(1 / 2 : ℝ)))) atTop (𝓝 0))
    (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a)
    (gHat : (n : ℕ) → (Fin n → ℝ) → MeasureTheory.WassersteinIcc 1 (-a) a)
    (hgHat : ∀ n, 0 < n → ∀ X : Fin n → ℝ, IsNPMLE (b n) X (gHat n X))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      (Measure.pi (fun _ : Fin n ↦ mixtureMeasure (b n) g₀)).real
        {X : Fin n → ℝ | ε ≤ dist (gHat n X) g₀}) atTop (𝓝 0) :=
  tendsto_inProbability_of_isNPMLE_congr ha.le hb_pos g₀ hgHat
    (tendsto_inProbability_w1Dist_npmle_of_b_growth_of_monotoneOn ha hb_pos hb_mono hb_small g₀ hε)

/-- Privacy-budget reformulation (Corollary 5.3) for any estimator `gHat`
satisfying `IsNPMLE` for `n > 0` under global `Antitone (fun n ↦ 2 * a / b n)`. -/
theorem tendsto_inProbability_w1Dist_of_privacyBudget_of_isNPMLE {a : ℝ} (ha : 0 < a) {b : ℕ → ℝ}
    (hb_pos : ∀ n, 0 < b n) (hε_anti : Antitone (fun n ↦ 2 * a / b n))
    (hε_large : Tendsto (fun n : ℕ ↦
      ((n : ℝ) ^ (-3 / 16 : ℝ) * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ)) / (2 * a / b n))
      atTop (𝓝 0))
    (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a)
    (gHat : (n : ℕ) → (Fin n → ℝ) → MeasureTheory.WassersteinIcc 1 (-a) a)
    (hgHat : ∀ n, 0 < n → ∀ X : Fin n → ℝ, IsNPMLE (b n) X (gHat n X))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      (Measure.pi (fun _ : Fin n ↦ mixtureMeasure (b n) g₀)).real
        {X : Fin n → ℝ | ε ≤ dist (gHat n X) g₀}) atTop (𝓝 0) :=
  tendsto_inProbability_of_isNPMLE_congr ha.le hb_pos g₀ hgHat
    (tendsto_inProbability_w1Dist_npmle_of_privacyBudget ha hb_pos hε_anti hε_large g₀ hε)

/-- Privacy-budget reformulation (Corollary 5.3) for any estimator `gHat`
satisfying `IsNPMLE` for `n > 0` under `AntitoneOn (fun n ↦ 2 * a / b n) (Set.Ici 1)`. -/
theorem tendsto_inProbability_w1Dist_of_privacyBudget_of_antitoneOn_of_isNPMLE {a : ℝ} (ha : 0 < a)
    {b : ℕ → ℝ} (hb_pos : ∀ n, 0 < b n)
    (hε_anti : AntitoneOn (fun n ↦ 2 * a / b n) (Set.Ici 1))
    (hε_large : Tendsto (fun n : ℕ ↦
      ((n : ℝ) ^ (-3 / 16 : ℝ) * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ)) / (2 * a / b n))
      atTop (𝓝 0))
    (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a)
    (gHat : (n : ℕ) → (Fin n → ℝ) → MeasureTheory.WassersteinIcc 1 (-a) a)
    (hgHat : ∀ n, 0 < n → ∀ X : Fin n → ℝ, IsNPMLE (b n) X (gHat n X))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      (Measure.pi (fun _ : Fin n ↦ mixtureMeasure (b n) g₀)).real
        {X : Fin n → ℝ | ε ≤ dist (gHat n X) g₀}) atTop (𝓝 0) :=
  tendsto_inProbability_of_isNPMLE_congr ha.le hb_pos g₀ hgHat
    (tendsto_inProbability_w1Dist_npmle_of_privacyBudget_of_antitoneOn ha hb_pos hε_anti hε_large
      g₀ hε)

/-- Extended unconditional non-degenerate joint-hypothesis witness exercising
`b_growth_iff_privacyBudget_growth`, `monotoneOn_b_iff_antitoneOn_privacyBudget`, `IsNPMLE`,
`w1Dist_isBigOInProbabilityAt_growing_of_isNPMLE`, and
`tendsto_inProbability_w1Dist_of_privacyBudget_of_antitoneOn_of_isNPMLE`. -/
theorem exists_nontrivial_isNPMLE_privacyBudget_witness :
    ∃ (a : ℝ) (b : ℕ → ℝ) (g₀ : MeasureTheory.WassersteinIcc 1 (-a) a)
      (gHat : (n : ℕ) → (Fin n → ℝ) → MeasureTheory.WassersteinIcc 1 (-a) a) (ha : 0 < a),
      Nontrivial (MeasureTheory.WassersteinIcc 1 (-a) a) ∧
        g₀ ≠ MeasureTheory.WassersteinIcc.dirac 0 ⟨by linarith, ha.le⟩ ∧
        (∀ n, 0 < b n) ∧ MonotoneOn b (Set.Ici 1) ∧
        AntitoneOn (fun n ↦ 2 * a / b n) (Set.Ici 1) ∧
        Tendsto (fun n : ℕ ↦
          ((n : ℝ) ^ (-3 / 16 : ℝ) * (Real.log (n : ℝ)) ^ (1 / 2 : ℝ)) / (2 * a / b n))
          atTop (𝓝 0) ∧
        (∀ n, 0 < n → ∀ X : Fin n → ℝ, IsNPMLE (b n) X (gHat n X)) ∧
        IsBigOInProbabilityAt atTop
          (fun n : ℕ ↦ Measure.pi (fun _ : Fin n ↦ mixtureMeasure (b n) g₀))
          (fun (n : ℕ) (X : Fin n → ℝ) ↦ dist (gHat n X) g₀)
          (fun n : ℕ ↦ a * (n : ℝ) ^ (-3 / 8 : ℝ) +
            b n * (n : ℝ) ^ (-3 / 16 : ℝ) * Real.sqrt (Real.log (n : ℝ))) ∧
        (∀ {ε : ℝ}, 0 < ε → Tendsto (fun n : ℕ ↦
          (Measure.pi (fun _ : Fin n ↦ mixtureMeasure (b n) g₀)).real
            {X : Fin n → ℝ | ε ≤ dist (gHat n X) g₀}) atTop (𝓝 0)) := by
  obtain ⟨a, b, g₀, ha, hnt, hne, hb_pos, hb_mono, hε_anti, hb_small⟩ :=
    exists_nontrivial_b_growth_witness
  let gHat : (n : ℕ) → (Fin n → ℝ) → MeasureTheory.WassersteinIcc 1 (-a) a :=
    fun n X ↦ npmleAt ha.le (hb_pos n) g₀ n X
  have hb_monoOn : MonotoneOn b (Set.Ici 1) := hb_mono.monotoneOn _
  have hε_antiOn : AntitoneOn (fun n ↦ 2 * a / b n) (Set.Ici 1) := hε_anti.antitoneOn _
  have hε_large := (b_growth_iff_privacyBudget_growth ha hb_pos).mp hb_small
  have hgHat : ∀ n, 0 < n → ∀ X : Fin n → ℝ, IsNPMLE (b n) X (gHat n X) := fun n hn X ↦ by
    dsimp only [gHat]
    rw [npmleAt_of_pos ha.le (hb_pos n) g₀ hn]
    exact isNPMLE_npmle hn ha.le (hb_pos n) X
  refine ⟨a, b, g₀, gHat, ha, hnt, hne, hb_pos, hb_monoOn, hε_antiOn, hε_large, hgHat,
    w1Dist_isBigOInProbabilityAt_growing_of_isNPMLE ha hb_pos hb_mono g₀ gHat hgHat,
    fun hε ↦ tendsto_inProbability_w1Dist_of_privacyBudget_of_antitoneOn_of_isNPMLE ha hb_pos
      hε_antiOn hε_large g₀ gHat hgHat hε⟩

end GeneralNPMLECorollaries

end Papers.arxiv_2608_25997
