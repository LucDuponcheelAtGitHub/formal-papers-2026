module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thi Anh Thu Doan, Dinh-Thi Nguyen, "Local
   Density Approximation and Other Limit Regimes for a Homogeneous Bose Gas with Repulsive
   Three-Body Interactions in Low-Dimensional Space", arXiv:2608.29876v1,
   https://arxiv.org/abs/2608.29876v1, DOI: https://doi.org/10.1007/s10013-026-00811-z. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29876.Symmetry
public import Papers.arxiv_2608_29876.WeinsteinAndTF

/-!
# Quantitative Radial Thomas--Fermi Stability and $L^1 \cap L^3$ Profile Convergence

Proves explicit quantitative $L^1(\mathbb{R}^d)$ and $L^3(\mathbb{R}^d)$ stability bounds for
radially nonincreasing admissible Thomas--Fermi densities ($d \ge 1$) in terms of the
Thomas--Fermi energy defect $6(\mathcal{E}_{1,1}^{\mathrm{TF}}[\varrho] - E_{1,1}^{\mathrm{TF}})$,
deduces strong $L^1 \cap L^3(\mathbb{R}^d)$ convergence of radially nonincreasing minimizing
sequences to the canonical Thomas--Fermi minimizer $\varrho_{1,1}^{\mathrm{TF}}$, and applies
this stability estimate together with moving-plane radial symmetry of NLS minimizers to obtain
strong $L^1 \cap L^3(\mathbb{R}^d)$ convergence of translated rescaled NLS minimizer densities
whenever $(b_n / a_n^2) E_{a_n, b_n}^{\mathrm{NLS}} \to E_{1,1}^{\mathrm{TF}}$. All results
are proved under standard Lean axioms.

## Main declarations

* **Quantitative radial Thomas--Fermi stability and $L^1 \cap L^3$ convergence**:
  `tf_radial_stability_bounds`,
  `tendsto_tf_radial_L1_L3`,
  `tendsto_tf_radial_eLpNorm_L1_L3`.
* **Rescaled NLS minimizer density and energy comparison**:
  `tfRescaledDensity`,
  `tfRescaledDensity_def`,
  `tfRescaledDensity_apply`,
  `tfAdmissible_tfRescaledDensity`,
  `tfEnergy_tfRescaledDensity_le`,
  `tfRescaledDensity_translateUniv_ae`.
* **Thomas--Fermi profile limit for NLS minimizers**:
  `exists_translate_tendsto_tf_of_energy_tendsto`,
  `exists_translate_tfRescaledDensity_tendsto_of_energy_tendsto`.

## Source correspondence

From `1D-2D-Homogeneous-Bose-Gases_Ver-3.tex` (`arXiv:2608.29876`):

* `\label{cv:minimizer-TF}` (Theorem 1.2, L143, and Section 3.1, L341--362) —
  `tf_radial_stability_bounds`,
  `tendsto_tf_radial_L1_L3`,
  `tendsto_tf_radial_eLpNorm_L1_L3`,
  `tfRescaledDensity`,
  `tfAdmissible_tfRescaledDensity`,
  `tfEnergy_tfRescaledDensity_le`,
  `exists_translate_tendsto_tf_of_energy_tendsto`,
  `exists_translate_tfRescaledDensity_tendsto_of_energy_tendsto`.
-/

public section
noncomputable section

namespace Papers.arxiv_2608_29876

open TauCeti MeasureTheory Filter Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology Pointwise

local notation "ℝ^[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "⊤Ω[" d "]" => (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
local notation "H₀¹(" Ω ")" => TauCeti.W1p0 volume Ω 2
local notation "H¹(" Ω ")" => TauCeti.W1p volume Ω 2

section RadialStability

private lemma nontrivial_euclideanSpace {d : ℕ} (hd : 1 ≤ d) : Nontrivial ℝ^[d] := by
  let e₀ : ℝ^[d] := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
  refine nontrivial_of_ne e₀ 0 fun h0 ↦ ?_
  have hnorm := congrArg norm h0
  rw [PiLp.norm_single, norm_one, norm_zero] at hnorm
  norm_num at hnorm

private lemma integrable_ball_indicator_const {d : ℕ} (hd : 1 ≤ d) (r c : ℝ) (hr : 0 ≤ r) :
    Integrable ((Metric.ball (0 : ℝ^[d]) r).indicator (fun _ ↦ c)) volume := by
  have hvol : volume (Metric.ball (0 : ℝ^[d]) r) ≠ ⊤ := by
    rw [volume_ball_eq_unitBallVolume hd 0 hr]
    exact ENNReal.ofReal_ne_top
  exact memLp_one_iff_integrable.mp
    (memLp_indicator_const 1 measurableSet_ball.nullMeasurableSet c (Or.inr hvol))

private lemma memLp_ball_indicator_const {d : ℕ} (hd : 1 ≤ d) (p : ℝ≥0∞) (r c : ℝ) (hr : 0 ≤ r) :
    MemLp ((Metric.ball (0 : ℝ^[d]) r).indicator (fun _ ↦ c)) p volume := by
  have hvol : volume (Metric.ball (0 : ℝ^[d]) r) ≠ ⊤ := by
    rw [volume_ball_eq_unitBallVolume hd 0 hr]
    exact ENNReal.ofReal_ne_top
  exact memLp_indicator_const p measurableSet_ball.nullMeasurableSet c (Or.inr hvol)

private lemma integral_ball_indicator_const {d : ℕ} (r c : ℝ) :
    (∫ x : ℝ^[d], (Metric.ball (0 : ℝ^[d]) r).indicator (fun _ ↦ c) x) =
      volume.real (Metric.ball (0 : ℝ^[d]) r) * c := by
  rw [integral_indicator_const _ measurableSet_ball, smul_eq_mul]

private lemma volume_real_ball_eq {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.ball (0 : ℝ^[d]) r) = r ^ d * unitBallVolume d := by
  rw [measureReal_def, volume_ball_eq_unitBallVolume hd 0 hr,
    ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hr d) (unitBallVolume_pos d).le)]

private lemma defect_integrable {d : ℕ} {φ : ℝ^[d] → ℝ} (hφ : tfAdmissible d φ) :
    Integrable (fun x : ℝ^[d] ↦ φ x * (φ x - 3 / 2) ^ 2) volume := by
  have hexp : (fun x : ℝ^[d] ↦ φ x * (φ x - 3 / 2) ^ 2) =
      fun x ↦ φ x ^ 3 + (-3 : ℝ) * φ x ^ 2 + (9 / 4 : ℝ) * φ x := by
    ext x; ring
  rw [hexp]
  exact (hφ.integrable_pow_three.add (hφ.integrable_sq.const_mul _)).add
    (hφ.integrable.const_mul _)

private lemma defect_integral_eq {d : ℕ} (hd : 1 ≤ d) {φ : ℝ^[d] → ℝ} (hφ : tfAdmissible d φ) :
    (∫ x : ℝ^[d], φ x * (φ x - 3 / 2) ^ 2) =
      6 * (tfEnergy d 1 1 φ - tfInfEnergy d 1 1) := by
  have he := tfEnergy_eq_add_integral_sq (a := 1) one_pos hφ
  have hinf := tfInfEnergy_eq hd one_pos one_pos
  have hsub : (3 * (1 : ℝ) / (2 * 1)) = 3 / 2 := by norm_num
  rw [hsub] at he
  linarith

private lemma lt_three_fourths_linear {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 3 / 4) :
    t ≤ (16 / 9) * (t * (t - 3 / 2) ^ 2) := by
  have hsq : (9 / 16 : ℝ) ≤ (t - 3 / 2) ^ 2 := by nlinarith
  nlinarith

private lemma lt_three_fourths_cube {t : ℝ} (ht0 : 0 ≤ t) (ht : t < 3 / 4) :
    t ^ 3 ≤ t * (t - 3 / 2) ^ 2 := by
  have hsq : t ^ 2 ≤ (t - 3 / 2) ^ 2 := by nlinarith
  nlinarith

private lemma ge_three_fourths_sq {t : ℝ} (ht : 3 / 4 ≤ t) :
    (t - 3 / 2) ^ 2 ≤ (4 / 3) * (t * (t - 3 / 2) ^ 2) := by
  nlinarith [sq_nonneg (t - 3 / 2)]

private lemma ge_three_fourths_abs_cube {t : ℝ} (ht : 3 / 4 ≤ t) :
    |t - 3 / 2| ^ 3 ≤ t * (t - 3 / 2) ^ 2 := by
  have habs : |t - 3 / 2| ≤ t := abs_le.mpr ⟨by linarith, by linarith⟩
  have hpow : |t - 3 / 2| ^ 3 = |t - 3 / 2| * (t - 3 / 2) ^ 2 := by
    rw [pow_succ', sq_abs]
  rw [hpow]
  exact mul_le_mul_of_nonneg_right habs (sq_nonneg _)

private lemma abs_add_cube_le (u v : ℝ) : |u + v| ^ 3 ≤ 4 * (|u| ^ 3 + |v| ^ 3) := by
  have h1 : |u + v| ^ 3 ≤ (|u| + |v|) ^ 3 :=
    pow_le_pow_left₀ (abs_nonneg _) (abs_add_le u v) 3
  have h2 : (|u| + |v|) ^ 3 ≤ 4 * (|u| ^ 3 + |v| ^ 3) := by
    nlinarith [sq_nonneg (|u| - |v|), abs_nonneg u, abs_nonneg v]
  exact h1.trans h2

private lemma threshold_radius_props {d : ℕ} (hd : 1 ≤ d) {φ : ℝ^[d] → ℝ}
    (hφ : tfAdmissible d φ) {ψ : ℝ → ℝ} (hanti : AntitoneOn ψ (Ici 0))
    (hφ_eq : ∀ x : ℝ^[d], φ x = ψ ‖x‖) :
    ∃ r₀ : ℝ, 0 ≤ r₀ ∧
      (∀ x : ℝ^[d], x ∈ Metric.ball (0 : ℝ^[d]) r₀ → (3 / 4 : ℝ) ≤ φ x) ∧
      (∀ x : ℝ^[d], x ∉ Metric.closedBall (0 : ℝ^[d]) r₀ → φ x < 3 / 4) ∧
      volume.real (Metric.ball (0 : ℝ^[d]) r₀) ≤ 4 / 3 := by
  let S : Set ℝ := {r : ℝ | 0 ≤ r ∧ (3 / 4 : ℝ) ≤ ψ r}
  have hbdd : BddAbove S := by
    refine ⟨max 1 (4 / (3 * unitBallVolume d)), ?_⟩
    rintro r ⟨hr0, hrψ⟩
    have hle : (Metric.ball (0 : ℝ^[d]) r).indicator (fun _ ↦ (3 / 4 : ℝ)) ≤ φ := by
      intro x
      by_cases hx : x ∈ Metric.ball (0 : ℝ^[d]) r
      · rw [indicator_of_mem hx, hφ_eq]
        rw [Metric.mem_ball, dist_zero_right] at hx
        exact hrψ.trans (hanti (norm_nonneg x) hr0 hx.le)
      · rw [indicator_of_notMem hx]
        exact hφ.nonneg x
    have hint := integral_mono (integrable_ball_indicator_const hd r (3 / 4) hr0)
      hφ.integrable hle
    rw [integral_ball_indicator_const r (3 / 4), volume_real_ball_eq hd hr0,
      (tfAdmissible_iff.mp hφ).2.2.2] at hint
    have hω : 0 < unitBallVolume d := unitBallVolume_pos d
    have hrd : r ^ d ≤ 4 / (3 * unitBallVolume d) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    by_cases hr1 : r ≤ 1
    · exact hr1.trans (le_max_left _ _)
    · push Not at hr1
      have hpow : r ≤ r ^ d := by
        simpa only [pow_one] using pow_le_pow_right₀ hr1.le hd
      exact (hpow.trans hrd).trans (le_max_right _ _)
  let r₀ : ℝ := sSup S
  have hr₀_nn : 0 ≤ r₀ := by
    by_cases hne : S.Nonempty
    · obtain ⟨r, hr⟩ := hne
      exact hr.1.trans (le_csSup hbdd hr)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      dsimp only [r₀]
      rw [hne, Real.sSup_empty]
  have hball : ∀ x : ℝ^[d], x ∈ Metric.ball (0 : ℝ^[d]) r₀ → (3 / 4 : ℝ) ≤ φ x := by
    intro x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hne : S.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hr0 : r₀ = 0 := by dsimp only [r₀]; rw [hempty, Real.sSup_empty]
      linarith [norm_nonneg x]
    obtain ⟨r, hrS, hxr⟩ := exists_lt_of_lt_csSup hne hx
    rw [hφ_eq]
    exact hrS.2.trans (hanti (norm_nonneg x) hrS.1 hxr.le)
  have hout : ∀ x : ℝ^[d], x ∉ Metric.closedBall (0 : ℝ^[d]) r₀ → φ x < 3 / 4 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    by_contra hge
    push Not at hge
    have hmem : ‖x‖ ∈ S := ⟨norm_nonneg x, by rwa [← hφ_eq]⟩
    exact hx.not_ge (le_csSup hbdd hmem)
  have hvol : volume.real (Metric.ball (0 : ℝ^[d]) r₀) ≤ 4 / 3 := by
    have hle : (Metric.ball (0 : ℝ^[d]) r₀).indicator (fun _ ↦ (3 / 4 : ℝ)) ≤ φ := by
      intro x
      by_cases hx : x ∈ Metric.ball (0 : ℝ^[d]) r₀
      · rw [indicator_of_mem hx]; exact hball x hx
      · rw [indicator_of_notMem hx]; exact hφ.nonneg x
    have hint := integral_mono (integrable_ball_indicator_const hd r₀ (3 / 4) hr₀_nn)
      hφ.integrable hle
    rw [integral_ball_indicator_const r₀ (3 / 4),
      (tfAdmissible_iff.mp hφ).2.2.2] at hint
    linarith
  exact ⟨r₀, hr₀_nn, hball, hout, hvol⟩

private lemma setIntegral_abs_sub_le_sqrt {d : ℕ} (hd : 1 ≤ d) {φ : ℝ^[d] → ℝ}
    (hφ : tfAdmissible d φ) {r₀ : ℝ} (hr₀ : 0 ≤ r₀)
    (hball : ∀ x : ℝ^[d], x ∈ Metric.ball (0 : ℝ^[d]) r₀ → (3 / 4 : ℝ) ≤ φ x)
    (hvol : volume.real (Metric.ball (0 : ℝ^[d]) r₀) ≤ 4 / 3) :
    (∫ x in Metric.ball (0 : ℝ^[d]) r₀, |φ x - 3 / 2|) ≤
      (4 / 3) * √(∫ x : ℝ^[d], φ x * (φ x - 3 / 2) ^ 2) := by
  let B : Set ℝ^[d] := Metric.ball (0 : ℝ^[d]) r₀
  let I : ℝ := ∫ x : ℝ^[d], φ x * (φ x - 3 / 2) ^ 2
  have hI_nn : 0 ≤ I := integral_nonneg fun x ↦ mul_nonneg (hφ.nonneg x) (sq_nonneg _)
  have hB_fin : volume B < ⊤ := by
    dsimp only [B]
    rw [volume_ball_eq_unitBallVolume hd 0 hr₀]
    exact ENNReal.ofReal_lt_top
  have hconst_int : IntegrableOn (fun _ : ℝ^[d] ↦ (3 / 2 : ℝ)) B volume :=
    integrableOn_const hB_fin.ne
  have habs_int : IntegrableOn (fun x : ℝ^[d] ↦ |φ x - 3 / 2|) B volume :=
    (hφ.integrable.integrableOn.sub hconst_int).abs
  have hsq_int : IntegrableOn (fun x : ℝ^[d] ↦ (φ x - 3 / 2) ^ 2) B volume := by
    have hexp : (fun x : ℝ^[d] ↦ (φ x - 3 / 2) ^ 2) =
        fun x ↦ φ x ^ 2 + (-3 : ℝ) * φ x + (9 / 4 : ℝ) := by
      ext x; ring
    rw [hexp]
    exact ((hφ.integrable_sq.integrableOn.add
      (hφ.integrable.integrableOn.const_mul _)).add (integrableOn_const hB_fin.ne))
  have hD_int : Integrable (fun x : ℝ^[d] ↦ φ x * (φ x - 3 / 2) ^ 2) volume :=
    defect_integrable hφ
  have hsq_le : (∫ x in B, (φ x - 3 / 2) ^ 2) ≤ (4 / 3) * I := by
    have h1 : (∫ x in B, (φ x - 3 / 2) ^ 2) ≤
        ∫ x in B, (4 / 3) * (φ x * (φ x - 3 / 2) ^ 2) := by
      refine setIntegral_mono_on hsq_int (hD_int.const_mul (4 / 3)).integrableOn
        measurableSet_ball fun x hx ↦ ge_three_fourths_sq (hball x hx)
    rw [integral_const_mul] at h1
    have h2 : (∫ x in B, φ x * (φ x - 3 / 2) ^ 2) ≤ I :=
      setIntegral_le_integral hD_int
        (Eventually.of_forall fun x ↦ mul_nonneg (hφ.nonneg x) (sq_nonneg _))
    linarith
  have hquad : ∀ δ : ℝ, 0 < δ →
      (∫ x in B, |φ x - 3 / 2|) ≤ (2 / 3) * (I / δ + δ) := by
    intro δ hδ
    have hpt : ∀ x : ℝ^[d],
        |φ x - 3 / 2| ≤ (1 / (2 * δ)) * (φ x - 3 / 2) ^ 2 + δ / 2 := by
      intro x
      have h0 : 0 ≤ (|φ x - 3 / 2| - δ) ^ 2 := sq_nonneg _
      have hsq : |φ x - 3 / 2| ^ 2 = (φ x - 3 / 2) ^ 2 := sq_abs _
      have hmul : 2 * δ * |φ x - 3 / 2| ≤ (φ x - 3 / 2) ^ 2 + δ ^ 2 := by nlinarith
      have hdiv : |φ x - 3 / 2| ≤ ((φ x - 3 / 2) ^ 2 + δ ^ 2) / (2 * δ) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      calc |φ x - 3 / 2|
          ≤ ((φ x - 3 / 2) ^ 2 + δ ^ 2) / (2 * δ) := hdiv
        _ = (1 / (2 * δ)) * (φ x - 3 / 2) ^ 2 + δ / 2 := by field_simp [hδ.ne']
    have hint_rhs : IntegrableOn
        (fun x : ℝ^[d] ↦ (1 / (2 * δ)) * (φ x - 3 / 2) ^ 2 + δ / 2) B volume :=
      (hsq_int.const_mul _).add (integrableOn_const hB_fin.ne)
    have hmono := setIntegral_mono_on habs_int hint_rhs measurableSet_ball fun x _ ↦ hpt x
    rw [integral_add (hsq_int.const_mul _) (integrableOn_const hB_fin.ne),
      integral_const_mul, setIntegral_const, smul_eq_mul] at hmono
    have hterm1 : (1 / (2 * δ)) * (∫ x in B, (φ x - 3 / 2) ^ 2) ≤ (2 / 3) * (I / δ) := by
      have := mul_le_mul_of_nonneg_left hsq_le (by positivity : (0 : ℝ) ≤ 1 / (2 * δ))
      calc (1 / (2 * δ)) * (∫ x in B, (φ x - 3 / 2) ^ 2)
          ≤ (1 / (2 * δ)) * ((4 / 3) * I) := this
        _ = (2 / 3) * (I / δ) := by ring
    have hterm2 : volume.real B * (δ / 2) ≤ (2 / 3) * δ := by
      nlinarith
    linarith
  change (∫ x in B, |φ x - 3 / 2|) ≤ (4 / 3) * √I
  rcases hI_nn.eq_or_lt with hI0 | hIpos
  · rw [← hI0, Real.sqrt_zero, mul_zero]
    by_contra hgt
    push Not at hgt
    have hq := hquad (∫ x in B, |φ x - 3 / 2|) hgt
    rw [← hI0, zero_div, zero_add] at hq
    linarith
  · have hδ : 0 < √I := Real.sqrt_pos.mpr hIpos
    have hq := hquad √I hδ
    have hdiv : I / √I = √I := by
      rw [div_eq_iff hδ.ne', Real.mul_self_sqrt hI_nn]
    rw [hdiv] at hq
    linarith

private lemma concentric_ball_indicator_bounds {d : ℕ} (hd : 1 ≤ d) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) :
    let g := (Metric.ball (0 : ℝ^[d]) r₀).indicator (fun _ ↦ (3 / 2 : ℝ))
    let f₁ := tfCanonicalMinimizer d 1 1
    (∫ x : ℝ^[d], |g x - f₁ x|) = |(3 / 2) * volume.real (Metric.ball (0 : ℝ^[d]) r₀) - 1| ∧
      (∫ x : ℝ^[d], |g x - f₁ x| ^ 3) =
        (9 / 4) * |(3 / 2) * volume.real (Metric.ball (0 : ℝ^[d]) r₀) - 1| := by
  intro g f₁
  have hg_int : Integrable g volume := integrable_ball_indicator_const hd r₀ (3 / 2) hr₀
  have hf₁_adm : tfAdmissible d f₁ := tfCanonicalMinimizer_admissible hd one_pos one_pos
  have hf₁_int : Integrable f₁ volume := hf₁_adm.integrable
  have hg_val : (∫ x : ℝ^[d], g x) = (3 / 2) * volume.real (Metric.ball (0 : ℝ^[d]) r₀) := by
    dsimp only [g]
    rw [integral_ball_indicator_const r₀ (3 / 2), mul_comm]
  have hf₁_val : (∫ x : ℝ^[d], f₁ x) = 1 := (tfAdmissible_iff.mp hf₁_adm).2.2.2
  have hf₁_eq : f₁ =
      (Metric.ball (0 : ℝ^[d]) (tfRadius d 1 1)).indicator (fun _ ↦ (3 / 2 : ℝ)) := by
    dsimp only [f₁]
    rw [tfCanonicalMinimizer_def]
    congr 1; ext x; norm_num
  rcases le_total r₀ (tfRadius d 1 1) with hle | hle
  · have hsub : Metric.ball (0 : ℝ^[d]) r₀ ⊆ Metric.ball (0 : ℝ^[d]) (tfRadius d 1 1) :=
      Metric.ball_subset_ball hle
    have habs : (fun x : ℝ^[d] ↦ |g x - f₁ x|) = fun x ↦ f₁ x - g x := by
      ext x
      dsimp only [g]
      rw [hf₁_eq]
      by_cases hx : x ∈ Metric.ball (0 : ℝ^[d]) r₀
      · simp [hx, hsub hx]
      · by_cases hx₁ : x ∈ Metric.ball (0 : ℝ^[d]) (tfRadius d 1 1)
        · simp [hx, hx₁]; norm_num
        · simp [hx, hx₁]
    have hcube : (fun x : ℝ^[d] ↦ |g x - f₁ x| ^ 3) = fun x ↦ (9 / 4 : ℝ) * (f₁ x - g x) := by
      ext x
      dsimp only [g]
      rw [hf₁_eq]
      by_cases hx : x ∈ Metric.ball (0 : ℝ^[d]) r₀
      · simp [hx, hsub hx]
      · by_cases hx₁ : x ∈ Metric.ball (0 : ℝ^[d]) (tfRadius d 1 1)
        · simp [hx, hx₁]; norm_num
        · simp [hx, hx₁]
    have hg_le : (∫ x : ℝ^[d], g x) ≤ ∫ x : ℝ^[d], f₁ x := by
      refine integral_mono hg_int hf₁_int fun x ↦ ?_
      dsimp only [g]; rw [hf₁_eq]
      by_cases hx : x ∈ Metric.ball (0 : ℝ^[d]) r₀
      · simp [hx, hsub hx]
      · rw [indicator_of_notMem hx]
        exact indicator_nonneg (fun _ _ ↦ by norm_num) x
    have hdiff : (∫ x : ℝ^[d], f₁ x - g x) =
        |(3 / 2) * volume.real (Metric.ball (0 : ℝ^[d]) r₀) - 1| := by
      rw [hg_val, hf₁_val] at hg_le
      rw [integral_sub hf₁_int hg_int, hf₁_val, hg_val, abs_of_nonpos (by linarith)]
      ring
    exact ⟨by rw [habs, hdiff], by rw [hcube, integral_const_mul, hdiff]⟩
  · have hsub : Metric.ball (0 : ℝ^[d]) (tfRadius d 1 1) ⊆ Metric.ball (0 : ℝ^[d]) r₀ :=
      Metric.ball_subset_ball hle
    have habs : (fun x : ℝ^[d] ↦ |g x - f₁ x|) = fun x ↦ g x - f₁ x := by
      ext x
      dsimp only [g]
      rw [hf₁_eq]
      by_cases hx₁ : x ∈ Metric.ball (0 : ℝ^[d]) (tfRadius d 1 1)
      · simp [hx₁, hsub hx₁]
      · by_cases hx : x ∈ Metric.ball (0 : ℝ^[d]) r₀
        · simp [hx, hx₁]; norm_num
        · simp [hx, hx₁]
    have hcube : (fun x : ℝ^[d] ↦ |g x - f₁ x| ^ 3) = fun x ↦ (9 / 4 : ℝ) * (g x - f₁ x) := by
      ext x
      dsimp only [g]
      rw [hf₁_eq]
      by_cases hx₁ : x ∈ Metric.ball (0 : ℝ^[d]) (tfRadius d 1 1)
      · simp [hx₁, hsub hx₁]
      · by_cases hx : x ∈ Metric.ball (0 : ℝ^[d]) r₀
        · simp [hx, hx₁]; norm_num
        · simp [hx, hx₁]
    have hf₁_le : (∫ x : ℝ^[d], f₁ x) ≤ ∫ x : ℝ^[d], g x := by
      refine integral_mono hf₁_int hg_int fun x ↦ ?_
      dsimp only [g]; rw [hf₁_eq]
      by_cases hx₁ : x ∈ Metric.ball (0 : ℝ^[d]) (tfRadius d 1 1)
      · simp [hx₁, hsub hx₁]
      · rw [indicator_of_notMem hx₁]
        exact indicator_nonneg (fun _ _ ↦ by norm_num) x
    have hdiff : (∫ x : ℝ^[d], g x - f₁ x) =
        |(3 / 2) * volume.real (Metric.ball (0 : ℝ^[d]) r₀) - 1| := by
      rw [hf₁_val, hg_val] at hf₁_le
      rw [integral_sub hg_int hf₁_int, hf₁_val, hg_val, abs_of_nonneg (by linarith)]
    exact ⟨by rw [habs, hdiff], by rw [hcube, integral_const_mul, hdiff]⟩

private lemma tf_radial_stability_bounds_exact {d : ℕ} (hd : 1 ≤ d) {φ : ℝ^[d] → ℝ}
    (hφ : tfAdmissible d φ) {ψ : ℝ → ℝ} (hanti : AntitoneOn ψ (Ici 0))
    (hφ_eq : ∀ x : ℝ^[d], φ x = ψ ‖x‖) :
    let I := 6 * (tfEnergy d 1 1 φ - tfInfEnergy d 1 1)
    (∫ x : ℝ^[d], |φ x - tfCanonicalMinimizer d 1 1 x|) ≤
        (8 / 3) * √I + (32 / 9) * I ∧
      (∫ x : ℝ^[d], |φ x - tfCanonicalMinimizer d 1 1 x| ^ 3) ≤
        4 * I + 9 * ((4 / 3) * √I + (16 / 9) * I) := by
  intro I
  have hI_eq : (∫ x : ℝ^[d], φ x * (φ x - 3 / 2) ^ 2) = I := defect_integral_eq hd hφ
  have hD_int : Integrable (fun x : ℝ^[d] ↦ φ x * (φ x - 3 / 2) ^ 2) volume :=
    defect_integrable hφ
  obtain ⟨r₀, hr₀_nn, hball, hout, hvol⟩ := threshold_radius_props hd hφ hanti hφ_eq
  let B : Set ℝ^[d] := Metric.ball (0 : ℝ^[d]) r₀
  let g : ℝ^[d] → ℝ := B.indicator (fun _ ↦ (3 / 2 : ℝ))
  let f₁ : ℝ^[d] → ℝ := tfCanonicalMinimizer d 1 1
  have : Nontrivial ℝ^[d] := nontrivial_euclideanSpace hd
  have hsph_null : volume (Metric.sphere (0 : ℝ^[d]) r₀) = 0 :=
    Measure.addHaar_sphere volume (0 : ℝ^[d]) r₀
  have hae_off : ∀ᵐ x : ℝ^[d], x ∉ Metric.sphere (0 : ℝ^[d]) r₀ := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hsph_null
  have hg_int : Integrable g volume := integrable_ball_indicator_const hd r₀ (3 / 2) hr₀_nn
  have hg_L3 : MemLp g 3 volume := memLp_ball_indicator_const hd 3 r₀ (3 / 2) hr₀_nn
  have hf₁_adm : tfAdmissible d f₁ := tfCanonicalMinimizer_admissible hd one_pos one_pos
  have hf₁_int : Integrable f₁ volume := hf₁_adm.integrable
  have hf₁_L3 : MemLp f₁ 3 volume := (tfAdmissible_iff.mp hf₁_adm).2.2.1
  have hφ_L3 : MemLp φ 3 volume := (tfAdmissible_iff.mp hφ).2.2.1
  have hdiff_L1_int : Integrable (fun x : ℝ^[d] ↦ |φ x - g x|) volume :=
    (hφ.integrable.sub hg_int).abs
  have hdiff_L3_int : Integrable (fun x : ℝ^[d] ↦ |φ x - g x| ^ 3) volume := by
    have hmem := (hφ_L3.sub hg_L3).integrable_norm_pow (by decide : (3 : ℕ) ≠ 0)
    exact hmem.congr (Eventually.of_forall fun x ↦ by
      dsimp only; rw [Real.norm_eq_abs, Pi.sub_apply])
  have hgf_L1_int : Integrable (fun x : ℝ^[d] ↦ |g x - f₁ x|) volume :=
    (hg_int.sub hf₁_int).abs
  have hgf_L3_int : Integrable (fun x : ℝ^[d] ↦ |g x - f₁ x| ^ 3) volume := by
    have hmem := (hg_L3.sub hf₁_L3).integrable_norm_pow (by decide : (3 : ℕ) ≠ 0)
    exact hmem.congr (Eventually.of_forall fun x ↦ by
      dsimp only; rw [Real.norm_eq_abs, Pi.sub_apply])
  have hφf_L1_int : Integrable (fun x : ℝ^[d] ↦ |φ x - f₁ x|) volume :=
    (hφ.integrable.sub hf₁_int).abs
  have hφf_L3_int : Integrable (fun x : ℝ^[d] ↦ |φ x - f₁ x| ^ 3) volume := by
    have hmem := (hφ_L3.sub hf₁_L3).integrable_norm_pow (by decide : (3 : ℕ) ≠ 0)
    exact hmem.congr (Eventually.of_forall fun x ↦ by
      dsimp only; rw [Real.norm_eq_abs, Pi.sub_apply])
  have h_in_L1 : (∫ x in B, |φ x - g x|) ≤ (4 / 3) * √I := by
    have hcongr : (∫ x in B, |φ x - g x|) = ∫ x in B, |φ x - 3 / 2| := by
      refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
      dsimp only [g]
      rw [indicator_of_mem hx]
    rw [hcongr, ← hI_eq]
    exact setIntegral_abs_sub_le_sqrt hd hφ hr₀_nn hball hvol
  have h_out_L1 : (∫ x in Bᶜ, |φ x - g x|) ≤ (16 / 9) * I := by
    have hae_le : (fun x : ℝ^[d] ↦ |φ x - g x|) ≤ᵐ[volume.restrict Bᶜ]
        fun x ↦ (16 / 9) * (φ x * (φ x - 3 / 2) ^ 2) := by
      filter_upwards [ae_restrict_of_ae hae_off,
        ae_restrict_mem measurableSet_ball.compl] with x hx_sph hx_out
      have hnot_cl : x ∉ Metric.closedBall (0 : ℝ^[d]) r₀ := by
        intro hcl
        have hle : dist x 0 ≤ r₀ := Metric.mem_closedBall.mp hcl
        have hge : r₀ ≤ dist x 0 := not_lt.mp (by simpa [B, Metric.mem_ball] using hx_out)
        exact hx_sph (Metric.mem_sphere.mpr (le_antisymm hle hge))
      have hlt : φ x < 3 / 4 := hout x hnot_cl
      dsimp only [g]
      rw [indicator_of_notMem hx_out, sub_zero, abs_of_nonneg (hφ.nonneg x)]
      exact lt_three_fourths_linear (hφ.nonneg x) hlt
    have h1 := integral_mono_ae hdiff_L1_int.integrableOn
      (hD_int.const_mul (16 / 9)).integrableOn hae_le
    rw [integral_const_mul] at h1
    have h2 : (∫ x in Bᶜ, φ x * (φ x - 3 / 2) ^ 2) ≤ I := by
      rw [← hI_eq]
      exact setIntegral_le_integral hD_int
        (Eventually.of_forall fun x ↦ mul_nonneg (hφ.nonneg x) (sq_nonneg _))
    linarith
  have hφg_L1 : (∫ x : ℝ^[d], |φ x - g x|) ≤ (4 / 3) * √I + (16 / 9) * I := by
    rw [← integral_add_compl (s := B) measurableSet_ball hdiff_L1_int]
    linarith
  have hφg_L3 : (∫ x : ℝ^[d], |φ x - g x| ^ 3) ≤ I := by
    rw [← hI_eq]
    refine integral_mono_ae hdiff_L3_int hD_int ?_
    filter_upwards [hae_off] with x hx_sph
    by_cases hx : x ∈ B
    · dsimp only [g]
      rw [indicator_of_mem hx]
      exact ge_three_fourths_abs_cube (hball x hx)
    · have hnot_cl : x ∉ Metric.closedBall (0 : ℝ^[d]) r₀ := by
        intro hcl
        have hle : dist x 0 ≤ r₀ := Metric.mem_closedBall.mp hcl
        have hge : r₀ ≤ dist x 0 := not_lt.mp (by simpa [B, Metric.mem_ball] using hx)
        exact hx_sph (Metric.mem_sphere.mpr (le_antisymm hle hge))
      dsimp only [g]
      rw [indicator_of_notMem hx, sub_zero, abs_of_nonneg (hφ.nonneg x)]
      exact lt_three_fourths_cube (hφ.nonneg x) (hout x hnot_cl)
  have hvol_match : |(3 / 2) * volume.real B - 1| ≤ (4 / 3) * √I + (16 / 9) * I := by
    have hg_int_eq : (∫ x : ℝ^[d], g x) = (3 / 2) * volume.real B := by
      dsimp only [g]
      rw [integral_ball_indicator_const r₀ (3 / 2), mul_comm]
    have hsub_eq : (3 / 2) * volume.real B - 1 = ∫ x : ℝ^[d], (g x - φ x) := by
      rw [integral_sub hg_int hφ.integrable, hg_int_eq, (tfAdmissible_iff.mp hφ).2.2.2]
    calc |(3 / 2) * volume.real B - 1|
        = |∫ x : ℝ^[d], (g x - φ x)| := by rw [hsub_eq]
      _ ≤ ∫ x : ℝ^[d], |g x - φ x| := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x ↦ g x - φ x)
      _ = ∫ x : ℝ^[d], |φ x - g x| := by
          refine integral_congr_ae (Eventually.of_forall fun x ↦ abs_sub_comm _ _)
      _ ≤ (4 / 3) * √I + (16 / 9) * I := hφg_L1
  obtain ⟨hgf_L1_eq, hgf_L3_eq⟩ := concentric_ball_indicator_bounds hd hr₀_nn
  constructor
  · have htri : (∫ x : ℝ^[d], |φ x - f₁ x|) ≤
        (∫ x : ℝ^[d], |φ x - g x|) + ∫ x : ℝ^[d], |g x - f₁ x| := by
      rw [← integral_add hdiff_L1_int hgf_L1_int]
      refine integral_mono hφf_L1_int (hdiff_L1_int.add hgf_L1_int) fun x ↦ ?_
      simpa only [sub_add_sub_cancel] using abs_add_le (φ x - g x) (g x - f₁ x)
    linarith [hgf_L1_eq]
  · have htri3 : (∫ x : ℝ^[d], |φ x - f₁ x| ^ 3) ≤
        4 * (∫ x : ℝ^[d], |φ x - g x| ^ 3) + 4 * ∫ x : ℝ^[d], |g x - f₁ x| ^ 3 := by
      rw [← mul_add, ← integral_add hdiff_L3_int hgf_L3_int, ← integral_const_mul]
      refine integral_mono hφf_L3_int ((hdiff_L3_int.add hgf_L3_int).const_mul 4) fun x ↦ ?_
      simpa only [sub_add_sub_cancel] using abs_add_cube_le (φ x - g x) (g x - f₁ x)
    linarith [hgf_L3_eq]

/-- **Quantitative $L^1 \cap L^3(\mathbb{R}^d)$ stability of radially nonincreasing
Thomas--Fermi densities**: for every $d \ge 1$ and every admissible density $\varrho$ agreeing
almost everywhere with a radially nonincreasing profile $\psi(\|x\|)$, the $L^1$ and $L^3$
deviations of $\varrho$ from the canonical Thomas--Fermi minimizer $\varrho_{1,1}^{\mathrm{TF}}$
are explicitly bounded by the Thomas--Fermi energy defect
$I = 6\bigl(\mathcal{E}_{1,1}^{\mathrm{TF}}[\varrho] - E_{1,1}^{\mathrm{TF}}\bigr)$. -/
theorem tf_radial_stability_bounds {d : ℕ} (hd : 1 ≤ d) {ρ : ℝ^[d] → ℝ}
    (hρ : tfAdmissible d ρ) {ψ : ℝ → ℝ} (hanti : AntitoneOn ψ (Ici 0))
    (hae : ρ =ᵐ[volume] fun x ↦ ψ ‖x‖) :
    let I := 6 * (tfEnergy d 1 1 ρ - tfInfEnergy d 1 1)
    (∫ x : ℝ^[d], |ρ x - tfCanonicalMinimizer d 1 1 x|) ≤
        (8 / 3) * √I + (32 / 9) * I ∧
      (∫ x : ℝ^[d], |ρ x - tfCanonicalMinimizer d 1 1 x| ^ 3) ≤
        4 * I + 9 * ((4 / 3) * √I + (16 / 9) * I) := by
  let ψ' : ℝ → ℝ := fun r ↦ max (ψ r) 0
  let φ : ℝ^[d] → ℝ := fun x ↦ ψ' ‖x‖
  have hanti' : AntitoneOn ψ' (Ici 0) :=
    fun r₁ hr₁ r₂ hr₂ hr₁₂ ↦ max_le_max_right 0 (hanti hr₁ hr₂ hr₁₂)
  have hρ_ae_φ : ρ =ᵐ[volume] φ := by
    filter_upwards [hae] with x hx
    dsimp only [φ, ψ']
    rw [← hx, max_eq_left (hρ.nonneg x)]
  have hφ_adm : tfAdmissible d φ := by
    rw [tfAdmissible_iff] at hρ ⊢
    exact ⟨fun x ↦ le_max_right _ _, hρ.2.1.ae_eq hρ_ae_φ, hρ.2.2.1.ae_eq hρ_ae_φ,
      (integral_congr_ae hρ_ae_φ).symm.trans hρ.2.2.2⟩
  have hE_eq : tfEnergy d 1 1 φ = tfEnergy d 1 1 ρ := by
    rw [tfEnergy_def, tfEnergy_def]
    exact integral_congr_ae (hρ_ae_φ.symm.mono fun x hx ↦ by dsimp only; rw [hx])
  have hL1_eq : (∫ x : ℝ^[d], |ρ x - tfCanonicalMinimizer d 1 1 x|) =
      ∫ x : ℝ^[d], |φ x - tfCanonicalMinimizer d 1 1 x| :=
    integral_congr_ae (hρ_ae_φ.mono fun x hx ↦ by dsimp only; rw [hx])
  have hL3_eq : (∫ x : ℝ^[d], |ρ x - tfCanonicalMinimizer d 1 1 x| ^ 3) =
      ∫ x : ℝ^[d], |φ x - tfCanonicalMinimizer d 1 1 x| ^ 3 :=
    integral_congr_ae (hρ_ae_φ.mono fun x hx ↦ by dsimp only; rw [hx])
  have hres := tf_radial_stability_bounds_exact hd hφ_adm hanti' (fun _ ↦ rfl)
  dsimp only at hres ⊢
  rw [hE_eq] at hres
  rw [hL1_eq, hL3_eq]
  exact hres

/-- **Strong $L^1 \cap L^3(\mathbb{R}^d)$ convergence of radially nonincreasing Thomas--Fermi
minimizing sequences** ($d \ge 1$): if $\varrho_n$ are admissible, radially nonincreasing a.e.,
and $\mathcal{E}_{1,1}^{\mathrm{TF}}[\varrho_n] \to E_{1,1}^{\mathrm{TF}}$, then
$\int |\varrho_n - \varrho_{1,1}^{\mathrm{TF}}| \to 0$ and
$\int |\varrho_n - \varrho_{1,1}^{\mathrm{TF}}|^3 \to 0$. -/
theorem tendsto_tf_radial_L1_L3 {d : ℕ} (hd : 1 ≤ d) {ρ : ℕ → ℝ^[d] → ℝ}
    (hρ : ∀ n, tfAdmissible d (ρ n))
    (hrad : ∀ n, ∃ ψ : ℝ → ℝ, AntitoneOn ψ (Ici 0) ∧ (ρ n =ᵐ[volume] fun x ↦ ψ ‖x‖))
    (hE : Tendsto (fun n ↦ tfEnergy d 1 1 (ρ n)) atTop (𝓝 (tfInfEnergy d 1 1))) :
    Tendsto (fun n ↦ ∫ x : ℝ^[d], |ρ n x - tfCanonicalMinimizer d 1 1 x|) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∫ x : ℝ^[d], |ρ n x - tfCanonicalMinimizer d 1 1 x| ^ 3) atTop (𝓝 0) := by
  let I : ℕ → ℝ := fun n ↦ 6 * (tfEnergy d 1 1 (ρ n) - tfInfEnergy d 1 1)
  have hI_lim : Tendsto I atTop (𝓝 0) := by
    have hsub : Tendsto (fun n ↦ tfEnergy d 1 1 (ρ n) - tfInfEnergy d 1 1) atTop (𝓝 0) := by
      simpa only [sub_self] using hE.sub (tendsto_const_nhds (x := tfInfEnergy d 1 1))
    simpa only [I, mul_zero] using hsub.const_mul 6
  have hsqrt_lim : Tendsto (fun n ↦ √(I n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hI_lim
  have hupper1 : Tendsto (fun n ↦ (8 / 3 : ℝ) * √(I n) + (32 / 9 : ℝ) * I n) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (hsqrt_lim.const_mul (8 / 3 : ℝ)).add (hI_lim.const_mul (32 / 9 : ℝ))
  have hupper3 : Tendsto
      (fun n ↦ 4 * I n + 9 * ((4 / 3 : ℝ) * √(I n) + (16 / 9 : ℝ) * I n)) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (hI_lim.const_mul (4 : ℝ)).add
        (((hsqrt_lim.const_mul (4 / 3 : ℝ)).add (hI_lim.const_mul (16 / 9 : ℝ))).const_mul 9)
  have hbounds : ∀ n,
      (∫ x : ℝ^[d], |ρ n x - tfCanonicalMinimizer d 1 1 x|) ≤
          (8 / 3) * √(I n) + (32 / 9) * I n ∧
        (∫ x : ℝ^[d], |ρ n x - tfCanonicalMinimizer d 1 1 x| ^ 3) ≤
          4 * I n + 9 * ((4 / 3) * √(I n) + (16 / 9) * I n) := by
    intro n
    obtain ⟨ψ, hanti, hae⟩ := hrad n
    exact tf_radial_stability_bounds hd (hρ n) hanti hae
  constructor
  · exact squeeze_zero (fun n ↦ integral_nonneg fun _ ↦ abs_nonneg _)
      (fun n ↦ (hbounds n).1) hupper1
  · exact squeeze_zero (fun n ↦ integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 3)
      (fun n ↦ (hbounds n).2) hupper3

private lemma eLpNorm_one_eq_ofReal_integral_abs {d : ℕ} {f : ℝ^[d] → ℝ}
    (hf : Integrable f volume) :
    eLpNorm f 1 volume = ENNReal.ofReal (∫ x : ℝ^[d], |f x|) := by
  rw [eLpNorm_one_eq_lintegral_eNorm, ← ofReal_integral_norm_eq_lintegral_eNorm hf]
  · simp only [Real.norm_eq_abs]
  · exact hf.aestronglyMeasurable

private lemma eLpNorm_three_eq_ofReal_integral_abs_cube {d : ℕ} {f : ℝ^[d] → ℝ}
    (hf : MemLp f 3 volume) :
    eLpNorm f 3 volume = (ENNReal.ofReal (∫ x : ℝ^[d], |f x| ^ 3)) ^ ((1 : ℝ) / 3) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
    hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  congr 1
  have hint : Integrable (fun x : ℝ^[d] ↦ |f x| ^ 3) volume := by
    have h := hf.integrable_norm_pow (by decide : (3 : ℕ) ≠ 0)
    exact h.congr (Eventually.of_forall fun x ↦ by dsimp only; rw [Real.norm_eq_abs])
  rw [ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ ↦ pow_nonneg (abs_nonneg _) 3)]
  refine lintegral_congr fun x ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
  congr 1
  exact_mod_cast Real.rpow_natCast |f x| 3

/-- **`eLpNorm` form of strong $L^1 \cap L^3(\mathbb{R}^d)$ convergence** for radially
nonincreasing Thomas--Fermi minimizing sequences ($d \ge 1$). -/
theorem tendsto_tf_radial_eLpNorm_L1_L3 {d : ℕ} (hd : 1 ≤ d) {ρ : ℕ → ℝ^[d] → ℝ}
    (hρ : ∀ n, tfAdmissible d (ρ n))
    (hrad : ∀ n, ∃ ψ : ℝ → ℝ, AntitoneOn ψ (Ici 0) ∧ (ρ n =ᵐ[volume] fun x ↦ ψ ‖x‖))
    (hE : Tendsto (fun n ↦ tfEnergy d 1 1 (ρ n)) atTop (𝓝 (tfInfEnergy d 1 1))) :
    Tendsto (fun n ↦ eLpNorm (fun x ↦ ρ n x - tfCanonicalMinimizer d 1 1 x) 1 volume)
        atTop (𝓝 0) ∧
      Tendsto (fun n ↦ eLpNorm (fun x ↦ ρ n x - tfCanonicalMinimizer d 1 1 x) 3 volume)
        atTop (𝓝 0) := by
  obtain ⟨hL1, hL3⟩ := tendsto_tf_radial_L1_L3 hd hρ hrad hE
  have hf₁_adm : tfAdmissible d (tfCanonicalMinimizer d 1 1) :=
    tfCanonicalMinimizer_admissible hd one_pos one_pos
  constructor
  · have heq : (fun n ↦ eLpNorm (fun x ↦ ρ n x - tfCanonicalMinimizer d 1 1 x) 1 volume) =
        fun n ↦ ENNReal.ofReal (∫ x : ℝ^[d], |ρ n x - tfCanonicalMinimizer d 1 1 x|) := by
      ext n
      exact eLpNorm_one_eq_ofReal_integral_abs ((hρ n).integrable.sub hf₁_adm.integrable)
    rw [heq]
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hL1
  · have heq : (fun n ↦ eLpNorm (fun x ↦ ρ n x - tfCanonicalMinimizer d 1 1 x) 3 volume) =
        fun n ↦ (ENNReal.ofReal (∫ x : ℝ^[d], |ρ n x - tfCanonicalMinimizer d 1 1 x| ^ 3)) ^
          ((1 : ℝ) / 3) := by
      ext n
      exact eLpNorm_three_eq_ofReal_integral_abs_cube
        ((tfAdmissible_iff.mp (hρ n)).2.2.1.sub (tfAdmissible_iff.mp hf₁_adm).2.2.1)
    rw [heq]
    have hofReal : Tendsto
        (fun n ↦ ENNReal.ofReal (∫ x : ℝ^[d], |ρ n x - tfCanonicalMinimizer d 1 1 x| ^ 3))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hL3
    have hrpow : Tendsto (fun z : ℝ≥0∞ ↦ z ^ ((1 : ℝ) / 3)) (𝓝 0) (𝓝 0) := by
      simpa only [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 3)] using
        (ENNReal.continuous_rpow_const (y := (1 : ℝ) / 3)).tendsto 0
    exact hrpow.comp hofReal

end RadialStability

section RescaledNLS

/-- Thomas--Fermi rescaled density
$\varrho_{a,b}[u](x) = \frac{b}{a} u\bigl((b/a)^{1/d} x\bigr)^2$. -/
def tfRescaledDensity (d : ℕ) (a b : ℝ) (u : H₀¹(⊤Ω[d])) (x : ℝ^[d]) : ℝ :=
  (b / a) * W1p.value (u : H¹(⊤Ω[d])) ((b / a) ^ (1 / (d : ℝ)) • x) ^ 2

/-- Definitional equality for `tfRescaledDensity`. -/
theorem tfRescaledDensity_def (d : ℕ) (a b : ℝ) (u : H₀¹(⊤Ω[d])) :
    tfRescaledDensity d a b u =
      fun x ↦ (b / a) * W1p.value (u : H¹(⊤Ω[d])) ((b / a) ^ (1 / (d : ℝ)) • x) ^ 2 := by rfl

/-- Evaluation formula for `tfRescaledDensity`. -/
@[simp, grind =] theorem tfRescaledDensity_apply (d : ℕ) (a b : ℝ) (u : H₀¹(⊤Ω[d]))
    (x : ℝ^[d]) :
    tfRescaledDensity d a b u x =
      (b / a) * W1p.value (u : H¹(⊤Ω[d])) ((b / a) ^ (1 / (d : ℝ)) • x) ^ 2 := by rfl

private lemma rpow_inv_nat_pow {d : ℕ} (hd : 1 ≤ d) {c : ℝ} (hc : 0 < c) :
    (c ^ (1 / (d : ℝ))) ^ d = c := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hc.le, one_div_mul_cancel hd_ne, Real.rpow_one]

private lemma tfRescaledDensity_ae_dilateUniv {d : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (u : H₀¹(⊤Ω[d])) :
    let t := (b / a) ^ (1 / (d : ℝ))
    let ht : 0 < t := Real.rpow_pos_of_pos (div_pos hb ha) _
    tfRescaledDensity d a b u =ᵐ[volume]
      fun x ↦ (b / a) * W1p.value (W1p0.dilateUniv (N := d) t ht u : H¹(⊤Ω[d])) x ^ 2 := by
  intro t ht
  filter_upwards [W1p0.value_dilateUniv_ae t ht u] with x hx
  rw [tfRescaledDensity_apply, hx]

private lemma integral_tfRescaledDensity_pow {d : ℕ} (hd : 1 ≤ d) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (k : ℕ) (u : H₀¹(⊤Ω[d])) :
    (∫ x : ℝ^[d], tfRescaledDensity d a b u x ^ k) =
      (b / a) ^ k * (b / a)⁻¹ * ∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ (2 * k) := by
  let t : ℝ := (b / a) ^ (1 / (d : ℝ))
  have ht : 0 < t := Real.rpow_pos_of_pos (div_pos hb ha) _
  have htd : t ^ d = b / a := rpow_inv_nat_pow hd (div_pos hb ha)
  have hpow : (fun x : ℝ^[d] ↦ tfRescaledDensity d a b u x ^ k) =
      fun x ↦ (b / a) ^ k * W1p.value (u : H¹(⊤Ω[d])) (t • x) ^ (2 * k) := by
    ext x
    rw [tfRescaledDensity_apply, mul_pow, ← pow_mul]
  have h1 : (∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) (t • x) ^ (2 * k)) =
      (b / a)⁻¹ * ∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ (2 * k) := by
    have hsm := Measure.integral_comp_smul_of_nonneg volume
      (fun x : ℝ^[d] ↦ W1p.value (u : H¹(⊤Ω[d])) x ^ (2 * k)) t (hR := ht.le)
    rwa [finrank_euclideanSpace_fin, smul_eq_mul, htd] at hsm
  exact ((congrArg (fun f : ℝ^[d] → ℝ ↦ ∫ x, f x) hpow).trans
    (integral_const_mul _ _)).trans ((congrArg ((b / a) ^ k * ·) h1).trans (mul_assoc _ _ _).symm)

/-- Admissibility of the Thomas--Fermi rescaled density $\varrho_{a,b}[u]$ for $1 \le d \le 2$,
$a, b > 0$, and $u \in S_1(\mathbb{R}^d)$. -/
theorem tfAdmissible_tfRescaledDensity {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) {u : H₀¹(⊤Ω[d])} (hu : u ∈ massSphere ⊤Ω[d] 1) :
    tfAdmissible d (tfRescaledDensity d a b u) := by
  let t : ℝ := (b / a) ^ (1 / (d : ℝ))
  have ht : 0 < t := Real.rpow_pos_of_pos (div_pos hb ha) _
  let w : H₀¹(⊤Ω[d]) := W1p0.dilateUniv (N := d) t ht u
  have hae : tfRescaledDensity d a b u =ᵐ[volume]
      fun x ↦ (b / a) * W1p.value (w : H¹(⊤Ω[d])) x ^ 2 :=
    tfRescaledDensity_ae_dilateUniv ha hb u
  have h2w : Integrable (fun x : ℝ^[d] ↦ W1p.value (w : H¹(⊤Ω[d])) x ^ 2) volume :=
    integrable_pow_two_value w
  have h6w : Integrable (fun x : ℝ^[d] ↦ W1p.value (w : H¹(⊤Ω[d])) x ^ 6) volume :=
    integrable_pow_six_value hd1 hd2 w
  have hwL1 : MemLp (fun x : ℝ^[d] ↦ (b / a) * W1p.value (w : H¹(⊤Ω[d])) x ^ 2) 1 volume :=
    (memLp_one_iff_integrable.mpr h2w).const_mul (b / a)
  have hwL3 : MemLp (fun x : ℝ^[d] ↦ (b / a) * W1p.value (w : H¹(⊤Ω[d])) x ^ 2) 3 volume := by
    have hL3w : MemLp (fun x : ℝ^[d] ↦ W1p.value (w : H¹(⊤Ω[d])) x ^ 2) 3 volume := by
      refine (integrable_norm_rpow_iff h2w.aestronglyMeasurable
        (by norm_num : (3 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top).mp ?_
      refine h6w.congr (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [Real.norm_of_nonneg (sq_nonneg _), ENNReal.toReal_ofNat,
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact hL3w.const_mul (b / a)
  refine tfAdmissible_iff.mpr ⟨?_, hwL1.ae_eq hae.symm, hwL3.ae_eq hae.symm, ?_⟩
  · intro x
    rw [tfRescaledDensity_apply]
    exact mul_nonneg (div_nonneg hb.le ha.le) (sq_nonneg _)
  · have h1 := integral_tfRescaledDensity_pow hd1 ha hb 1 u
    simp only [pow_one, mul_one] at h1
    rw [h1, mul_inv_cancel₀ (div_pos hb ha).ne', one_mul,
      integral_pow_two_value_eq u, mem_massSphere_iff.mp hu, one_pow]

/-- Pointwise comparison between the unit-parameter Thomas--Fermi energy of the rescaled density
and the rescaled NLS energy:
$\mathcal{E}_{1,1}^{\mathrm{TF}}[\varrho_{a,b}[u]] \le
\frac{b}{a^2} \mathcal{E}_{a,b}^{\mathrm{NLS}}[u]$
for $1 \le d \le 2$, $a, b > 0$, and $u \in S_1(\mathbb{R}^d)$. -/
theorem tfEnergy_tfRescaledDensity_le {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) {u : H₀¹(⊤Ω[d])} (hu : u ∈ massSphere ⊤Ω[d] 1) :
    tfEnergy d 1 1 (tfRescaledDensity d a b u) ≤ (b / a ^ 2) * nlsEnergy d a b u := by
  have hadm := tfAdmissible_tfRescaledDensity hd1 hd2 ha hb hu
  have h2 := hadm.integrable_sq
  have h3 := hadm.integrable_pow_three
  have hi2 := integral_tfRescaledDensity_pow hd1 ha hb 2 u
  have hi3 := integral_tfRescaledDensity_pow hd1 ha hb 3 u
  rw [show (2 * 2 : ℕ) = 4 by rfl] at hi2
  rw [show (2 * 3 : ℕ) = 6 by rfl] at hi3
  have htf_eq : tfEnergy d 1 1 (tfRescaledDensity d a b u) =
      -(1 / 2) * ((b / a) ^ 2 * (b / a)⁻¹ *
        ∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 4) +
      (1 / 6) * ((b / a) ^ 3 * (b / a)⁻¹ *
        ∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 6) := by
    rw [tfEnergy_def, integral_add (h2.const_mul _) (h3.const_mul _),
      integral_const_mul, integral_const_mul, hi2, hi3]
  have halg : -(1 / 2) * ((b / a) ^ 2 * (b / a)⁻¹ *
        ∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 4) +
      (1 / 6) * ((b / a) ^ 3 * (b / a)⁻¹ *
        ∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 6) =
      (b / a ^ 2) * (-(a / 2) * (∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 4) +
        (b / 6) * ∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 6) := by
    field_simp [ha.ne', hb.ne']
  rw [htf_eq, halg, nlsEnergy_def]
  have hkin : 0 ≤ (b / a ^ 2) * ‖W1p.gradient (u : H¹(⊤Ω[d]))‖ ^ 2 := by positivity
  linarith [show (b / a ^ 2) * (‖W1p.gradient (u : H¹(⊤Ω[d]))‖ ^ 2 -
      (a / 2) * (∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 4) +
      (b / 6) * ∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 6) =
      (b / a ^ 2) * ‖W1p.gradient (u : H¹(⊤Ω[d]))‖ ^ 2 +
        (b / a ^ 2) * (-(a / 2) * (∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 4) +
          (b / 6) * ∫ x : ℝ^[d], W1p.value (u : H¹(⊤Ω[d])) x ^ 6) by ring]

private lemma quasiMeasurePreserving_smul_pos {d : ℕ} {t : ℝ} (ht : 0 < t) :
    QuasiMeasurePreserving (fun x : ℝ^[d] ↦ t • x) volume volume := by
  refine ⟨(continuous_const_smul t).measurable.aemeasurable, ?_⟩
  refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
  have hpre : (fun x : ℝ^[d] ↦ t • x) ⁻¹' s = t⁻¹ • s := by
    ext x
    simp only [Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero ht.ne'), inv_inv]
  rw [Measure.map_apply (continuous_const_smul t).measurable hs, hpre,
    Measure.addHaar_smul_of_nonneg volume (inv_nonneg.mpr ht.le) s, h0, mul_zero]

/-- Almost-everywhere commutation of `tfRescaledDensity` with spatial translation:
translating `u` by `y` translates `tfRescaledDensity d a b u` by `(a/b)^{1/d} • y`. -/
theorem tfRescaledDensity_translateUniv_ae {d : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (y : ℝ^[d]) (u : H₀¹(⊤Ω[d])) :
    tfRescaledDensity d a b (W1p0.translateUniv y u) =ᵐ[volume]
      fun x ↦ tfRescaledDensity d a b u (x - (a / b) ^ (1 / (d : ℝ)) • y) := by
  let t : ℝ := (b / a) ^ (1 / (d : ℝ))
  have ht : 0 < t := Real.rpow_pos_of_pos (div_pos hb ha) _
  have hcomp := (quasiMeasurePreserving_smul_pos (d := d) ht).ae_eq_comp
    (W1p0.value_translateUniv_ae y u)
  have hprod : t * (a / b) ^ (1 / (d : ℝ)) = 1 := by
    dsimp only [t]
    rw [← Real.mul_rpow (div_nonneg hb.le ha.le) (div_nonneg ha.le hb.le)]
    have h1 : (b / a) * (a / b) = 1 := by field_simp [ha.ne', hb.ne']
    rw [h1, Real.one_rpow]
  filter_upwards [hcomp] with x hx
  dsimp only [Function.comp_apply] at hx
  rw [tfRescaledDensity_apply, tfRescaledDensity_apply, hx, smul_sub, smul_smul, hprod, one_smul]

private lemma tfRescaledDensity_translate_radial_ae {d : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {y : ℝ^[d]} {u : H₀¹(⊤Ω[d])} {ψ : ℝ → ℝ} (hanti : AntitoneOn ψ (Ici 0))
    (hae : (fun x : ℝ^[d] ↦ W1p.value (W1p0.translateUniv y u : H¹(⊤Ω[d])) x ^ 2)
      =ᵐ[volume] fun x ↦ ψ ‖x‖) :
    ∃ ψ₀ : ℝ → ℝ, AntitoneOn ψ₀ (Ici 0) ∧
      (tfRescaledDensity d a b (W1p0.translateUniv y u) =ᵐ[volume] fun x ↦ ψ₀ ‖x‖) := by
  let t : ℝ := (b / a) ^ (1 / (d : ℝ))
  have ht : 0 < t := Real.rpow_pos_of_pos (div_pos hb ha) _
  refine ⟨fun r ↦ (b / a) * ψ (t * r), ?_, ?_⟩
  · intro r₁ hr₁ r₂ hr₂ hr₁₂
    exact mul_le_mul_of_nonneg_left
      (hanti (mul_nonneg ht.le hr₁) (mul_nonneg ht.le hr₂)
        (mul_le_mul_of_nonneg_left hr₁₂ ht.le))
      (div_nonneg hb.le ha.le)
  · have hcomp := (quasiMeasurePreserving_smul_pos (d := d) ht).ae_eq_comp hae
    filter_upwards [hcomp] with x hx
    dsimp only [Function.comp_apply] at hx
    rw [tfRescaledDensity_apply, hx, norm_smul, Real.norm_of_nonneg ht.le]

private lemma tfRescaledDensity_translates_admissible_radial_energy {d : ℕ} (hd1 : 1 ≤ d)
    (hd2 : d ≤ 2) {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    {u : ℕ → H₀¹(⊤Ω[d])} (hu : ∀ n, IsNLSMinimizer d (a n) (b n) (u n))
    (hE : Tendsto (fun n ↦ (b n / a n ^ 2) * nlsInfEnergy d (a n) (b n))
      atTop (𝓝 (tfInfEnergy d 1 1)))
    (y : ℕ → ℝ^[d])
    (hψ_all : ∀ n, ∃ ψ : ℝ → ℝ, (∀ r : ℝ, 0 ≤ r → 0 < ψ r) ∧ AntitoneOn ψ (Ici 0) ∧
      ((fun x : ℝ^[d] ↦ W1p.value (W1p0.translateUniv (y n) (u n) : H¹(⊤Ω[d])) x ^ 2)
        =ᵐ[volume] fun x ↦ ψ ‖x‖)) :
    let ρ := fun n ↦ tfRescaledDensity d (a n) (b n) (W1p0.translateUniv (y n) (u n))
    (∀ n, tfAdmissible d (ρ n)) ∧
      (∀ n, ∃ ψ₀ : ℝ → ℝ, AntitoneOn ψ₀ (Ici 0) ∧ (ρ n =ᵐ[volume] fun x ↦ ψ₀ ‖x‖)) ∧
      Tendsto (fun n ↦ tfEnergy d 1 1 (ρ n)) atTop (𝓝 (tfInfEnergy d 1 1)) := by
  let ρ : ℕ → ℝ^[d] → ℝ :=
    fun n ↦ tfRescaledDensity d (a n) (b n) (W1p0.translateUniv (y n) (u n))
  have hρ_adm : ∀ n, tfAdmissible d (ρ n) := fun n ↦
    tfAdmissible_tfRescaledDensity hd1 hd2 (ha n) (hb n)
      ((hu n).translateUniv (y n)).mem_massSphere
  have hρ_rad : ∀ n, ∃ ψ₀ : ℝ → ℝ, AntitoneOn ψ₀ (Ici 0) ∧ (ρ n =ᵐ[volume] fun x ↦ ψ₀ ‖x‖) :=
    fun n ↦ by
      obtain ⟨ψ, _, hψ_anti, hψ_ae⟩ := hψ_all n
      exact tfRescaledDensity_translate_radial_ae (ha n) (hb n) hψ_anti hψ_ae
  have hρ_E : Tendsto (fun n ↦ tfEnergy d 1 1 (ρ n)) atTop (𝓝 (tfInfEnergy d 1 1)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hE ?_ ?_
    · intro n
      rw [tfInfEnergy_def]
      exact csInf_le (bddBelow_tfEnergy 1 one_pos) ⟨_, hρ_adm n, rfl⟩
    · intro n
      dsimp only
      have hle := tfEnergy_tfRescaledDensity_le hd1 hd2 (ha n) (hb n)
        ((hu n).translateUniv (y n)).mem_massSphere
      exact hle.trans_eq (congrArg ((b n / a n ^ 2) * ·) ((hu n).translateUniv (y n)).energy_eq)
  exact ⟨hρ_adm, hρ_rad, hρ_E⟩

/-- **Thomas--Fermi profile limit for rescaled NLS minimizers** (in the `W1p0.translateUniv`
form): for $1 \le d \le 2$, positive parameter sequences $a_n, b_n > 0$, and NLS minimizers
$u_n$ of $E_{a_n, b_n}^{\mathrm{NLS}}$ satisfying
$(b_n / a_n^2) E_{a_n, b_n}^{\mathrm{NLS}} \to E_{1,1}^{\mathrm{TF}}$, there exist spatial
translations $y_n \in \mathbb{R}^d$ such that the rescaled densities
$\varrho_n = \varrho_{a_n, b_n}[u_n(\cdot - y_n)]$ converge strongly in
$L^1(\mathbb{R}^d) \cap L^3(\mathbb{R}^d)$ (both in integral and `eLpNorm` form) to the
canonical Thomas--Fermi minimizer $\varrho_{1,1}^{\mathrm{TF}}$. -/
theorem exists_translate_tendsto_tf_of_energy_tendsto {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ 2)
    {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    {u : ℕ → H₀¹(⊤Ω[d])} (hu : ∀ n, IsNLSMinimizer d (a n) (b n) (u n))
    (hE : Tendsto (fun n ↦ (b n / a n ^ 2) * nlsInfEnergy d (a n) (b n))
      atTop (𝓝 (tfInfEnergy d 1 1))) :
    ∃ y : ℕ → ℝ^[d],
      let ρ := fun n ↦ tfRescaledDensity d (a n) (b n) (W1p0.translateUniv (y n) (u n))
      Tendsto (fun n ↦ ∫ x : ℝ^[d], |ρ n x - tfCanonicalMinimizer d 1 1 x|) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ ∫ x : ℝ^[d], |ρ n x - tfCanonicalMinimizer d 1 1 x| ^ 3)
          atTop (𝓝 0) ∧
        Tendsto (fun n ↦ eLpNorm (fun x ↦ ρ n x - tfCanonicalMinimizer d 1 1 x) 1 volume)
          atTop (𝓝 0) ∧
        Tendsto (fun n ↦ eLpNorm (fun x ↦ ρ n x - tfCanonicalMinimizer d 1 1 x) 3 volume)
          atTop (𝓝 0) := by
  have hex : ∀ n, ∃ (y : ℝ^[d]) (ψ : ℝ → ℝ),
      (∀ r : ℝ, 0 ≤ r → 0 < ψ r) ∧ AntitoneOn ψ (Ici 0) ∧
      ((fun x : ℝ^[d] ↦ W1p.value (W1p0.translateUniv y (u n) : H¹(⊤Ω[d])) x ^ 2)
        =ᵐ[volume] fun x ↦ ψ ‖x‖) := fun n ↦
    exists_translate_sq_ae_radial_antitone_of_isNLSMinimizer hd1 hd2 (hb n).le
      (bddBelow_nlsEnergy_massSphere hd1 hd2 (a n) (hb n).le (Or.inr (Or.inl (hb n)))) (hu n)
  obtain ⟨y, hy⟩ := Classical.axiomOfChoice hex
  let ρ : ℕ → ℝ^[d] → ℝ :=
    fun n ↦ tfRescaledDensity d (a n) (b n) (W1p0.translateUniv (y n) (u n))
  have hρ_all :=
    tfRescaledDensity_translates_admissible_radial_energy hd1 hd2 ha hb hu hE y hy
  have h1 := @tendsto_tf_radial_L1_L3 d hd1 ρ hρ_all.1 hρ_all.2.1 hρ_all.2.2
  have h2 := @tendsto_tf_radial_eLpNorm_L1_L3 d hd1 ρ hρ_all.1 hρ_all.2.1 hρ_all.2.2
  exact ⟨y, h1.1, h1.2, h2.1, h2.2⟩

/-- **Thomas--Fermi profile limit for rescaled NLS minimizers** (translated-density form):
under the hypotheses of `exists_translate_tendsto_tf_of_energy_tendsto`, there exist spatial
shifts $z_n \in \mathbb{R}^d$ such that the shifted rescaled densities
$x \mapsto \varrho_{a_n, b_n}[u_n](x - z_n)$ converge strongly in
$L^1(\mathbb{R}^d) \cap L^3(\mathbb{R}^d)$ to $\varrho_{1,1}^{\mathrm{TF}}$. -/
theorem exists_translate_tfRescaledDensity_tendsto_of_energy_tendsto {d : ℕ} (hd1 : 1 ≤ d)
    (hd2 : d ≤ 2) {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    {u : ℕ → H₀¹(⊤Ω[d])} (hu : ∀ n, IsNLSMinimizer d (a n) (b n) (u n))
    (hE : Tendsto (fun n ↦ (b n / a n ^ 2) * nlsInfEnergy d (a n) (b n))
      atTop (𝓝 (tfInfEnergy d 1 1))) :
    ∃ z : ℕ → ℝ^[d],
      let ρ := fun n x ↦ tfRescaledDensity d (a n) (b n) (u n) (x - z n)
      Tendsto (fun n ↦ ∫ x : ℝ^[d], |ρ n x - tfCanonicalMinimizer d 1 1 x|) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ ∫ x : ℝ^[d], |ρ n x - tfCanonicalMinimizer d 1 1 x| ^ 3)
          atTop (𝓝 0) ∧
        Tendsto (fun n ↦ eLpNorm (fun x ↦ ρ n x - tfCanonicalMinimizer d 1 1 x) 1 volume)
          atTop (𝓝 0) ∧
        Tendsto (fun n ↦ eLpNorm (fun x ↦ ρ n x - tfCanonicalMinimizer d 1 1 x) 3 volume)
          atTop (𝓝 0) := by
  obtain ⟨y, hL1, hL3, heL1, heL3⟩ :=
    exists_translate_tendsto_tf_of_energy_tendsto hd1 hd2 ha hb hu hE
  refine ⟨fun n ↦ (a n / b n) ^ (1 / (d : ℝ)) • y n, ?_, ?_, ?_, ?_⟩
  · refine hL1.congr fun n ↦ integral_congr_ae ?_
    exact (tfRescaledDensity_translateUniv_ae (ha n) (hb n) (y n) (u n)).mono
      fun x hx ↦ by dsimp only; rw [hx]
  · refine hL3.congr fun n ↦ integral_congr_ae ?_
    exact (tfRescaledDensity_translateUniv_ae (ha n) (hb n) (y n) (u n)).mono
      fun x hx ↦ by dsimp only; rw [hx]
  · refine heL1.congr fun n ↦ eLpNorm_congr_ae ?_
    exact (tfRescaledDensity_translateUniv_ae (ha n) (hb n) (y n) (u n)).mono
      fun x hx ↦ by dsimp only; rw [hx]
  · refine heL3.congr fun n ↦ eLpNorm_congr_ae ?_
    exact (tfRescaledDensity_translateUniv_ae (ha n) (hb n) (y n) (u n)).mono
      fun x hx ↦ by dsimp only; rw [hx]

end RescaledNLS

end Papers.arxiv_2608_29876
