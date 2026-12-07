module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuyuan Wang, Donglin Han, "A Replica
   Exchange Markov Chain Monte Carlo Method for Disconnected Implicit Manifolds via Tubular
   Relaxation", arXiv:2604.22055 (v1), https://arxiv.org/abs/2604.22055. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.DriftTVConvergence
public import PaperLib.Probability.MarkovChain.HarrisErgodic
public import Papers.arxiv_2604_22055.ReplicaExchangeMarkov

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import PaperLib.Probability.MarkovChain.HarrisContraction
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Foster–Lyapunov Drift Ergodicity and Non-Compact Replica Exchange (`arXiv:2604.22055v1`)

Replaces global Doeblin minorization on unbounded `ℝ^n` in Theorem 4.5 using Foster–Lyapunov
drift plus sublevel small-set minorization (`DriftTVConvergence` + explicit Hairer–Mattingly
weighted oscillation contraction); see `Papers.arxiv_2604_22055.ReplicaExchangeNonCompact` for
the non-compact extension of Theorem 4.4 without `IsCompact (implicitManifold ξ)`:

- `Papers.arxiv_2604_22055.HotDriftSamplerAssumptions`,
  `Papers.arxiv_2604_22055.HotSamplerAssumptions.toHotDriftSamplerAssumptions`,
  `Papers.arxiv_2604_22055.HotDriftSamplerAssumptions.hot_harris`: Foster–Lyapunov drift +
  sublevel minorization on `ℝ^n`, subsuming global `HotSamplerAssumptions` as the `W = 0` case.
- `Papers.arxiv_2604_22055.ColdDriftSamplerAssumptions`: Foster–Lyapunov drift and norm coercivity
  on `↥M` without assuming `IsCompact M`.
- `Papers.arxiv_2604_22055.hairer_mattingly_perturbation_tvDist_le`: explicit `ε`-uniform
  Hairer–Mattingly stationary perturbation bound from 2-step drift + small-set minorization.
- `Papers.arxiv_2604_22055.gramReplicaExchange_tvDist_bias_le_of_drift`: **Repaired Theorem 4.5**
  under `ε`-uniform `HotDriftSamplerAssumptions` (without global Doeblin on `ℝ^n`).
-/

public section

namespace Papers.arxiv_2604_22055

open Filter Function MeasureTheory Metric ProbabilityTheory Set Topology TauCeti
open TauCeti.Probability
open scoped ENNReal InnerProductSpace

section DriftAssumptions

variable {n m : ℕ}

/-- Foster–Lyapunov drift and sublevel-set minorization assumptions on the ambient hot sampler
`P_hot` targeting `relaxedMeasure V ξ ε` on unbounded `ℝ^n`. Replaces global Doeblin minorization
on `ℝ^n` in Theorem 4.5 while subsuming `HotSamplerAssumptions` as the `W ≡ 0` special case. -/
structure HotDriftSamplerAssumptions
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ε : ℝ) (P_hot : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (K : ℕ) (W : EuclideanSpace ℝ (Fin n) → ℝ) (γ b R_s δ_s : ℝ) : Prop where
  hot_isMarkov : IsMarkovKernel P_hot
  hot_reversible : P_hot.IsReversible (relaxedMeasure V ξ ε)
  W_measurable : Measurable W
  W_nonneg : ∀ x, 0 ≤ W x
  W_integrable : Integrable W (relaxedMeasure V ξ ε)
  gamma_nonneg : 0 ≤ γ
  gamma_lt_one : γ < 1
  b_nonneg : 0 ≤ b
  hot_drift : ∀ x, Integrable W ((P_hot ^ K) x) ∧ ∫ y, W y ∂((P_hot ^ K) x) ≤ γ * W x + b
  R_s_pos : 0 < R_s
  delta_s_pos : 0 < δ_s
  sublevel_pos : 0 < relaxedMeasure V ξ ε {y | W y ≤ R_s}
  hot_sublevel_minorized : ∀ x, W x ≤ R_s →
    ∀ ⦃B : Set (EuclideanSpace ℝ (Fin n))⦄, MeasurableSet B →
      ENNReal.ofReal δ_s * (relaxedMeasure V ξ ε).restrict {y | W y ≤ R_s} B ≤
        (P_hot ^ K) x B

/-- Global `HotSamplerAssumptions` is the degenerate `W ≡ 0, γ = 0, b = 0, R_s = 1` special case
of `HotDriftSamplerAssumptions`. -/
theorem HotSamplerAssumptions.toHotDriftSamplerAssumptions
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {ε : ℝ} {P_hot : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    {K : ℕ} {δ_h : ℝ}
    (hV : PotentialAssumptions V) (hξ : Continuous ξ) (hε : 0 < ε)
    (hhot : HotSamplerAssumptions V ξ ε P_hot K δ_h) :
    HotDriftSamplerAssumptions V ξ ε P_hot K (fun _ ↦ 0) 0 0 1 δ_h := by
  have := hhot.hot_isMarkov
  have : IsProbabilityMeasure (relaxedMeasure V ξ ε) :=
    isProbabilityMeasure_relaxedMeasure hV hξ hε
  refine ⟨hhot.hot_isMarkov, hhot.hot_reversible, measurable_const, fun _ ↦ le_rfl,
    integrable_zero _ _ _, le_rfl, zero_lt_one, le_rfl,
    fun x ↦ ⟨integrable_zero _ _ _, by simp⟩, zero_lt_one, hhot.delta_hot_pos, ?_, ?_⟩
  · simp [measure_univ]
  · intro x _ B hB
    have hsub : {y : EuclideanSpace ℝ (Fin n) | (0 : ℝ) ≤ 1} = univ := by ext y; simp
    rw [hsub, Measure.restrict_univ]
    exact (isDoeblinMinorized_iff.mp hhot.hot_minorized).2.2 x hB

/-- Foster–Lyapunov drift and norm-coercivity assumptions on a `μ`-reversible cold kernel `P_cold`
on a possibly non-compact implicit manifold `↥(implicitManifold ξ)`. -/
structure ColdDriftSamplerAssumptions
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (P_cold : Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ)))
    (K : ℕ) (W_c : ↥(implicitManifold ξ) → ℝ) (γ_c b_c : ℝ) : Prop where
  cold_isMarkov : IsMarkovKernel P_cold
  cold_reversible : P_cold.IsReversible (manifoldTargetMeasure V ξ)
  W_c_measurable : Measurable W_c
  W_c_nonneg : ∀ q, 0 ≤ W_c q
  W_c_coercive : ∀ R : ℝ, 0 ≤ R → ∃ R_M : ℝ, 0 ≤ R_M ∧ ∀ q, W_c q ≤ R → ‖q.1‖ ≤ R_M
  gamma_c_nonneg : 0 ≤ γ_c
  gamma_c_lt_one : γ_c < 1
  b_c_nonneg : 0 ≤ b_c
  cold_drift : ∀ q, Integrable W_c ((P_cold ^ K) q) ∧
    ∫ q', W_c q' ∂((P_cold ^ K) q) ≤ γ_c * W_c q + b_c

private lemma drift_rescale_params {γ K R_s : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hK0 : 0 ≤ K)
    (hR : 2 * K / (1 - γ) < R_s) :
    let lam : ℝ := (γ + 1) / 2
    let c : ℝ := (1 - γ) / ((1 - γ) * R_s - 2 * K)
    let b_d : ℝ := 1 - γ + c * K
    0 ≤ lam ∧ lam < 1 ∧ 0 ≤ b_d ∧ 0 < c ∧ b_d / (1 - lam) - 1 < 1 + c * R_s ∧
      ∀ w : ℝ, 0 ≤ w → (R_s < w → γ * (1 + c * w) + b_d ≤ lam * (1 + c * w)) ∧
        γ * (1 + c * w) + b_d ≤ lam * (1 + c * w) + b_d := by
  intro lam c b_d
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hden : 0 < (1 - γ) * R_s - 2 * K := by
    have hlt : 2 * K < R_s * (1 - γ) := (div_lt_iff₀ h1γ).mp hR
    linarith
  have hc_pos : 0 < c := div_pos h1γ hden
  have hlam0 : 0 ≤ lam := by dsimp [lam]; linarith
  have hlam1 : lam < 1 := by dsimp [lam]; linarith
  have hbd0 : 0 ≤ b_d := by dsimp [b_d]; positivity
  have h1lam : 1 - lam = (1 - γ) / 2 := by dsimp [lam]; ring
  have hbd_eq : b_d = (1 - lam) * (1 + c * R_s) := by
    have hc_mul : c * ((1 - γ) * R_s - 2 * K) = 1 - γ := by
      dsimp [c]; field_simp [hden.ne']
    rw [h1lam]
    dsimp [b_d]
    linarith
  have hlt_d : b_d / (1 - lam) - 1 < 1 + c * R_s := by
    have h1l_pos : 0 < 1 - lam := sub_pos.mpr hlam1
    rw [hbd_eq, mul_div_cancel_left₀ _ h1l_pos.ne']
    linarith
  refine ⟨hlam0, hlam1, hbd0, hc_pos, hlt_d, fun w hw ↦ ⟨fun hRw ↦ ?_, ?_⟩⟩
  · have h1l_pos : 0 < 1 - lam := sub_pos.mpr hlam1
    have hbd_le : b_d ≤ (1 - lam) * (1 + c * w) := by
      rw [hbd_eq]
      exact mul_le_mul_of_nonneg_left (by nlinarith) h1l_pos.le
    have hlam_sub : 1 - lam = lam - γ := by dsimp [lam]; ring
    have h1 : γ * (1 + c * w) + b_d ≤ γ * (1 + c * w) + (1 - lam) * (1 + c * w) :=
      add_le_add_right hbd_le _
    have h2 : γ * (1 + c * w) + (1 - lam) * (1 + c * w) = lam * (1 + c * w) := by
      rw [hlam_sub]; ring
    exact h1.trans_eq h2
  · have hlam_ge : γ ≤ lam := by dsimp [lam]; linarith
    have hw_pos : 0 ≤ 1 + c * w := by positivity
    linarith [mul_le_mul_of_nonneg_right hlam_ge hw_pos]

lemma satisfiesUnivariateDrift_of_linear_drift {E : Type*} [MeasurableSpace E]
    {κ : Kernel E E} [IsMarkovKernel κ] {W : E → ℝ} (hW : Measurable W) (hW0 : ∀ x, 0 ≤ W x)
    {γ K R_s : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hK0 : 0 ≤ K) (hR : 2 * K / (1 - γ) < R_s)
    (hdrift : ∀ x, Integrable W (κ x) ∧ ∫ y, W y ∂κ x ≤ γ * W x + K) :
    let lam : ℝ := (γ + 1) / 2
    let c : ℝ := (1 - γ) / ((1 - γ) * R_s - 2 * K)
    let b_d : ℝ := 1 - γ + c * K
    let V_d : E → ℝ := fun x ↦ 1 + c * W x
    0 < c ∧ b_d / (1 - lam) - 1 < 1 + c * R_s ∧
      SatisfiesUnivariateDrift κ {x | W x ≤ R_s} V_d lam b_d := by
  intro lam c b_d V_d
  obtain ⟨hlam0, hlam1, hbd0, hc_pos, hlt_d, hstep⟩ := drift_rescale_params hγ0 hγ1 hK0 hR
  refine ⟨hc_pos, hlt_d, hlam0, hlam1, hbd0, measurable_const.add (hW.const_mul c),
    fun x ↦ by dsimp [V_d]; linarith [mul_nonneg hc_pos.le (hW0 x)],
    fun x ↦ (integrable_const (1 : ℝ)).add ((hdrift x).1.const_mul c),
    fun x _ ↦ ?_, fun x hx ↦ ?_⟩
  · have hI : ∫ y, V_d y ∂κ x = 1 + c * ∫ y, W y ∂κ x := by
      dsimp [V_d]
      rw [integral_add (integrable_const _) ((hdrift x).1.const_mul c), integral_const,
        probReal_univ, one_smul, integral_const_mul]
    have hle : ∫ y, V_d y ∂κ x ≤ γ * V_d x + b_d := by
      rw [hI]; dsimp [V_d, b_d]; nlinarith [(hdrift x).2]
    exact hle.trans (hstep (W x) (hW0 x)).2
  · have hx_gt : R_s < W x := lt_of_not_ge (by simpa using hx)
    have hI : ∫ y, V_d y ∂κ x = 1 + c * ∫ y, W y ∂κ x := by
      dsimp [V_d]
      rw [integral_add (integrable_const _) ((hdrift x).1.const_mul c), integral_const,
        probReal_univ, one_smul, integral_const_mul]
    have hle : ∫ y, V_d y ∂κ x ≤ γ * V_d x + b_d := by
      rw [hI]; dsimp [V_d, b_d]; nlinarith [(hdrift x).2]
    exact hle.trans ((hstep (W x) (hW0 x)).1 hx_gt)

/-- Every hot sampler satisfying `HotDriftSamplerAssumptions` (even with `R_s` sufficiently large
for its drift threshold `2 * b / (1 - γ) < R_s`) is Harris-recurrent wrt `relaxedMeasure V ξ ε`. -/
theorem HotDriftSamplerAssumptions.hot_harris
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {ε : ℝ} {P_hot : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    {K : ℕ} {W : EuclideanSpace ℝ (Fin n) → ℝ} {γ b R_s δ_s : ℝ}
    (hV : PotentialAssumptions V) (hξ : Continuous ξ) (hε : 0 < ε)
    (hhot : HotDriftSamplerAssumptions V ξ ε P_hot K W γ b R_s δ_s)
    (hR_s : 2 * b / (1 - γ) < R_s) :
    have := hhot.hot_isMarkov
    (P_hot ^ K).IsHarrisRecurrent (relaxedMeasure V ξ ε) := by
  have := hhot.hot_isMarkov
  have : IsProbabilityMeasure (relaxedMeasure V ξ ε) :=
    isProbabilityMeasure_relaxedMeasure hV hξ hε
  obtain ⟨hc_pos, hlt_d, hdrift⟩ := satisfiesUnivariateDrift_of_linear_drift
    hhot.W_measurable hhot.W_nonneg hhot.gamma_nonneg hhot.gamma_lt_one hhot.b_nonneg hR_s
    hhot.hot_drift
  let C : Set (EuclideanSpace ℝ (Fin n)) := {y | W y ≤ R_s}
  have hC : MeasurableSet C := hhot.W_measurable measurableSet_Iic
  let π := relaxedMeasure V ξ ε
  have hπC_pos : 0 < π C := hhot.sublevel_pos
  have hπC_ne_top : π C ≠ ⊤ := (measure_lt_top _ _).ne
  let ν : Measure (EuclideanSpace ℝ (Fin n)) := (π C)⁻¹ • π.restrict C
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    rw [_root_.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter, smul_eq_mul,
      ENNReal.inv_mul_cancel hπC_pos.ne' hπC_ne_top]⟩
  let δ_eff : ℝ := δ_s * π.real C
  have hπC_real : 0 < π.real C := ENNReal.toReal_pos hπC_pos.ne' hπC_ne_top
  have hδ_eff : 0 < δ_eff := mul_pos hhot.delta_s_pos hπC_real
  have hmin : IsSmallSetDoeblinMinorized (P_hot ^ K) C δ_eff ν := by
    refine isSmallSetDoeblinMinorized_iff.mpr ⟨hδ_eff.le, hν_prob, fun x hx B hB ↦ ?_⟩
    have hmul_eq : ENNReal.ofReal δ_eff * ν B = ENNReal.ofReal δ_s * π.restrict C B := by
      dsimp only [δ_eff, ν]
      rw [ENNReal.ofReal_mul hhot.delta_s_pos.le, Measure.real, ENNReal.ofReal_toReal hπC_ne_top,
        _root_.smul_apply, smul_eq_mul, mul_assoc, ← mul_assoc (π C) (π C)⁻¹,
        ENNReal.mul_inv_cancel hπC_pos.ne' hπC_ne_top, one_mul]
    rw [hmul_eq]
    exact hhot.hot_sublevel_minorized x hx hB
  let K_C : ℝ := 1 + ((1 - γ) / ((1 - γ) * R_s - 2 * b)) * R_s
  obtain ⟨π', ρ, _, hinv_pi', huniq, _, _, hρ0, hρ1, _, htv_pt⟩ :=
    hdrift.exists_tvDist_geometric_of_isSmallSetDoeblinMinorized hC hmin hδ_eff
      (K_C := K_C) (d := K_C)
      (fun x hx ↦ by
        dsimp [K_C]
        linarith [mul_le_mul_of_nonneg_left hx hc_pos.le])
      (fun x hx ↦ by
        have hxgt : R_s < W x := lt_of_not_ge (by simpa [C] using hx)
        dsimp [K_C]
        linarith [mul_le_mul_of_nonneg_left hxgt.le hc_pos.le])
      hlt_d
  have hinv_K : (P_hot ^ K).Invariant π := hhot.hot_reversible.invariant.pow K
  have hpi_eq : π' = π := (huniq π inferInstance hinv_K).symm
  have hinv_pi'_K : (P_hot ^ K).Invariant π' := hpi_eq ▸ hinv_K
  rw [show relaxedMeasure V ξ ε = π' from hpi_eq.symm]
  refine Kernel.isHarrisRecurrent_of_tendsto_tvDist hinv_pi'_K fun x ↦ ?_
  have h1 : Tendsto (fun n : ℕ ↦ 2 * (ρ ^ n *
      (1 + (1 + (1 - γ) / ((1 - γ) * R_s - 2 * b) * W x) +
        (1 - γ + (1 - γ) / ((1 - γ) * R_s - 2 * b) * b) / (1 - (γ + 1) / 2))))
      atTop (𝓝 0) := by
    simpa only [zero_mul, mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one
      hρ0 hρ1).mul_const _).const_mul 2
  exact squeeze_zero (fun _ ↦ tvDist_nonneg) (fun n ↦ by
    have hle := htv_pt x n
    linarith) h1

end DriftAssumptions

section ExplicitHairerMattinglyPerturbation

variable {E : Type*} [MeasurableSpace E]

private lemma integrable_of_osc_bound_loc {μ : Measure E} [IsFiniteMeasure μ]
    {V : E → ℝ} (hVμ : Integrable V μ) {β : ℝ} {φ : E → ℝ} (hφ : Measurable φ)
    {M : ℝ} (hosc : ∀ x y : E, |φ x - φ y| ≤ M * (2 + β * V x + β * V y)) (x₀ : E) :
    Integrable φ μ := by
  have hdom : Integrable (fun z ↦ |M| * (2 + |β| * |V z| + |β| * |V x₀|) + |φ x₀|) μ :=
    ((((integrable_const (2 : ℝ)).add (hVμ.norm.const_mul |β|)).add
      (integrable_const _)).const_mul |M|).add (integrable_const _)
  refine hdom.mono' hφ.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs]
  have h1 : |φ z| ≤ |φ z - φ x₀| + |φ x₀| := by
    simpa only [sub_add_cancel] using abs_add_le (φ z - φ x₀) (φ x₀)
  have h2 : M * (2 + β * V z + β * V x₀) ≤ |M * (2 + β * V z + β * V x₀)| := le_abs_self _
  have h3 : |M * (2 + β * V z + β * V x₀)| ≤ |M| * (2 + |β| * |V z| + |β| * |V x₀|) := by
    rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg M)
    have ha : |2 + β * V z + β * V x₀| ≤ |2 + β * V z| + |β * V x₀| := abs_add_le _ _
    have hb : |2 + β * V z| ≤ 2 + |β * V z| := by
      simpa only [abs_of_pos (zero_lt_two : (0 : ℝ) < 2)] using abs_add_le (2 : ℝ) (β * V z)
    rw [abs_mul] at ha; rw [abs_mul] at hb; linarith
  linarith [hosc z x₀]

private lemma integral_const_add_mul_loc {μ : Measure E} [IsFiniteMeasure μ]
    {V : E → ℝ} (hV : Integrable V μ) (a b : ℝ) :
    ∫ x, (a + b * V x) ∂μ = a * μ.real univ + b * ∫ x, V x ∂μ := by
  rw [integral_add (integrable_const a) (hV.const_mul b), integral_const, integral_const_mul,
    smul_eq_mul, mul_comm (μ.real univ) a]

private lemma integral_diff_bound_of_finite_loc {μ₁ μ₂ : Measure E}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {V : E → ℝ} (hV1 : Integrable V μ₁) (hV2 : Integrable V μ₂)
    {β M : ℝ} (_hM : 0 ≤ M) {φ : E → ℝ} (hφ : Measurable φ)
    (hosc : ∀ u w : E, |φ u - φ w| ≤ M * (2 + β * V u + β * V w)) (x₀ : E) :
    |μ₂.real univ * (∫ z, φ z ∂μ₁) - μ₁.real univ * (∫ w, φ w ∂μ₂)| ≤
      M * (2 * μ₁.real univ * μ₂.real univ +
        μ₂.real univ * β * (∫ z, V z ∂μ₁) + μ₁.real univ * β * (∫ w, V w ∂μ₂)) := by
  have hφ1 := integrable_of_osc_bound_loc hV1 hφ hosc x₀
  have hφ2 := integrable_of_osc_bound_loc hV2 hφ hosc x₀
  let g : E → ℝ := fun w ↦ ∫ z, (φ z - φ w) ∂μ₁
  have hg_eq : ∀ w, g w = (∫ z, φ z ∂μ₁) - μ₁.real univ * φ w := fun w ↦ by
    dsimp only [g]; rw [integral_sub hφ1 (integrable_const _), integral_const, smul_eq_mul]
  have hlhs : μ₂.real univ * (∫ z, φ z ∂μ₁) - μ₁.real univ * (∫ w, φ w ∂μ₂) = ∫ w, g w ∂μ₂ := by
    simp_rw [hg_eq]
    rw [integral_sub (integrable_const _) (hφ2.const_mul _), integral_const, integral_const_mul,
      smul_eq_mul]
  have hg_le : ∀ w, |g w| ≤ M * ((2 + β * V w) * μ₁.real univ + β * ∫ z, V z ∂μ₁) := fun w ↦ by
    have hdom1 : Integrable (fun z ↦ M * (2 + β * V z + β * V w)) μ₁ :=
      (((integrable_const (2 : ℝ)).add (hV1.const_mul β)).add (integrable_const _)).const_mul M
    have hlin1 : (fun z ↦ 2 + β * V z + β * V w) = fun z ↦ (2 + β * V w) + β * V z :=
      funext fun _ ↦ by ring
    calc |g w| ≤ ∫ z, |φ z - φ w| ∂μ₁ := abs_integral_le_integral_abs
      _ ≤ ∫ z, M * (2 + β * V z + β * V w) ∂μ₁ :=
          integral_mono (hφ1.sub (integrable_const _)).norm hdom1 fun z ↦ hosc z w
      _ = M * ((2 + β * V w) * μ₁.real univ + β * ∫ z, V z ∂μ₁) := by
          rw [integral_const_mul, hlin1, integral_const_add_mul_loc hV1]
  have hg_int : Integrable (fun w ↦ |g w|) μ₂ := by
    simpa only [hg_eq, Pi.sub_apply, Real.norm_eq_abs] using
      ((integrable_const (∫ z, φ z ∂μ₁)).sub (hφ2.const_mul (μ₁.real univ))).norm
  have hdom2 : Integrable (fun w ↦ M * ((2 + β * V w) * μ₁.real univ + β * ∫ z, V z ∂μ₁)) μ₂ :=
    (((((integrable_const (2 : ℝ)).add (hV2.const_mul β)).mul_const _)).add
      (integrable_const _)).const_mul M
  have hlin2 : (fun w ↦ (2 + β * V w) * μ₁.real univ + β * ∫ z, V z ∂μ₁) =
      fun w ↦ (2 * μ₁.real univ + β * ∫ z, V z ∂μ₁) + (μ₁.real univ * β) * V w :=
    funext fun _ ↦ by ring
  rw [hlhs]
  calc |∫ w, g w ∂μ₂| ≤ ∫ w, |g w| ∂μ₂ := abs_integral_le_integral_abs
    _ ≤ ∫ w, M * ((2 + β * V w) * μ₁.real univ + β * ∫ z, V z ∂μ₁) ∂μ₂ :=
        integral_mono hg_int hdom2 hg_le
    _ = M * (2 * μ₁.real univ * μ₂.real univ +
          μ₂.real univ * β * (∫ z, V z ∂μ₁) + μ₁.real univ * β * (∫ w, V w ∂μ₂)) := by
        rw [integral_const_mul, hlin2, integral_const_add_mul_loc hV2]; ring

/-- Explicit-constant form of Hairer–Mattingly one-step weighted oscillation contraction:
the scale `β > 0` and contraction rate `ρ ∈ (0, 1)` depend **only** on `(γ, K, R, α)` (not on
`κ`, `V`, or `ν`). -/
theorem osc_contraction_of_drift_minorization_explicit {κ : Kernel E E} [IsMarkovKernel κ]
    {V : E → ℝ} (hV0 : ∀ x, 0 ≤ V x)
    {γ K R α : ℝ} {ν : Measure E} [IsProbabilityMeasure ν]
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hK0 : 0 ≤ K) (hR : 2 * K / (1 - γ) < R) (hα0 : 0 < α)
    (hdrift : ∀ x, Integrable V (κ x) ∧ ∫ y, V y ∂κ x ≤ γ * V x + K)
    (hmin : ∀ x, V x ≤ R → ENNReal.ofReal α • ν ≤ κ x) :
    let β : ℝ := α / (2 * (K + 1))
    let γbar : ℝ := γ + 2 * K / R
    let ρ₁ : ℝ := (2 + β * γbar * R) / (2 + β * R)
    let ρ : ℝ := max ρ₁ (max (1 - α / 2) γ)
    0 < β ∧ ρ ∈ Ioo (0 : ℝ) 1 ∧
      ∀ (φ : E → ℝ) (M : ℝ), Measurable φ → 0 ≤ M →
        (∀ x y : E, |φ x - φ y| ≤ M * (2 + β * V x + β * V y)) →
        ∀ x y : E, |(∫ z, φ z ∂κ x) - (∫ z, φ z ∂κ y)| ≤
          (ρ * M) * (2 + β * V x + β * V y) := by
  intro β γbar ρ₁ ρ
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hRpos : 0 < R := lt_of_le_of_lt (div_nonneg (by linarith) h1γ.le) hR
  have hβpos : 0 < β := div_pos hα0 (by linarith)
  have hβR : 0 < β * R := mul_pos hβpos hRpos
  have hβK : β * K ≤ α / 2 := by
    have hK1 : 0 < K + 1 := by linarith
    have heq : β * K = (α / 2) * (K / (K + 1)) := by dsimp [β]; field_simp [hK1.ne']
    rw [heq]; have hfrac : K / (K + 1) ≤ 1 := (div_le_one hK1).mpr (by linarith); nlinarith
  have hγbar0 : 0 ≤ γbar := add_nonneg hγ0 (div_nonneg (by linarith) hRpos.le)
  have hγbar1 : γbar < 1 := by
    have h2K : 2 * K < R * (1 - γ) := (div_lt_iff₀ h1γ).mp hR
    have hdiv : 2 * K / R < 1 - γ := (div_lt_iff₀ hRpos).mpr (by linarith); linarith
  have hρ1_pos : 0 < ρ₁ := div_pos (by nlinarith) (by linarith)
  have hρ1_lt1 : ρ₁ < 1 := (div_lt_one (by linarith)).mpr (by nlinarith)
  have hρ_mem : ρ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le hρ1_pos (le_max_left _ _), max_lt hρ1_lt1 (max_lt (by linarith) hγ1)⟩
  refine ⟨hβpos, hρ_mem, fun φ M hφ hM hosc x y ↦ ?_⟩
  have hVx := (hdrift x).1; have hVy := (hdrift y).1
  by_cases hC : V x + V y < R
  · have hxR : V x ≤ R := by linarith [hV0 y]
    have hyR : V y ≤ R := by linarith [hV0 x]
    have hα_le1 : α ≤ 1 := by
      have hle := hmin x hxR univ
      rw [smul_apply, smul_eq_mul, measure_univ, mul_one, measure_univ] at hle
      exact ENNReal.ofReal_le_one.mp hle
    set σ : Measure E := ENNReal.ofReal α • ν
    set μx : Measure E := κ x - σ; set μy : Measure E := κ y - σ
    have hfinσ : IsFiniteMeasure σ :=
      ⟨by rw [smul_apply, smul_eq_mul, measure_univ, mul_one]; exact ENNReal.ofReal_lt_top⟩
    have hfinx : IsFiniteMeasure μx := isFiniteMeasure_of_le (κ x) Measure.sub_le
    have hfiny : IsFiniteMeasure μy := isFiniteMeasure_of_le (κ y) Measure.sub_le
    have hκx_eq : μx + σ = κ x := Measure.sub_add_cancel_of_le (hmin x hxR)
    have hκy_eq : μy + σ = κ y := Measure.sub_add_cancel_of_le (hmin y hyR)
    have hφx := integrable_of_osc_bound_loc hVx hφ hosc x
    have hφy := integrable_of_osc_bound_loc hVy hφ hosc x
    have hcancel : (∫ z, φ z ∂κ x) - (∫ z, φ z ∂κ y) = (∫ z, φ z ∂μx) - (∫ z, φ z ∂μy) := by
      rw [← hκx_eq, ← hκy_eq,
        integral_add_measure (hφx.mono_measure Measure.sub_le) (hφx.mono_measure (hmin x hxR)),
        integral_add_measure (hφy.mono_measure Measure.sub_le) (hφy.mono_measure (hmin y hyR))]
      ring
    have hσ_univ : σ.real univ = α := by
      rw [Measure.real, smul_apply, smul_eq_mul, measure_univ, mul_one,
        ENNReal.toReal_ofReal hα0.le]
    have hμx_univ : μx.real univ = 1 - α := by
      have h1 : (μx + σ).real univ = (κ x).real univ := by rw [hκx_eq]
      rw [Measure.real_def, add_apply,
        ENNReal.toReal_add (measure_ne_top μx _) (measure_ne_top σ _),
        ← Measure.real_def, ← Measure.real_def, hσ_univ, probReal_univ (μ := κ x)] at h1; linarith
    have hμy_univ : μy.real univ = 1 - α := by
      have h1 : (μy + σ).real univ = (κ y).real univ := by rw [hκy_eq]
      rw [Measure.real_def, add_apply,
        ENNReal.toReal_add (measure_ne_top μy _) (measure_ne_top σ _),
        ← Measure.real_def, ← Measure.real_def, hσ_univ, probReal_univ (μ := κ y)] at h1; linarith
    rw [hcancel]
    rcases eq_or_lt_of_le hα_le1 with rfl | hα_lt1
    · rw [Measure.real_def, sub_self] at hμx_univ hμy_univ
      have hx0 : μx = 0 := Measure.measure_univ_eq_zero.mp
        ((ENNReal.toReal_eq_zero_iff _).mp hμx_univ |>.resolve_right (measure_ne_top μx _))
      have hy0 : μy = 0 := Measure.measure_univ_eq_zero.mp
        ((ENNReal.toReal_eq_zero_iff _).mp hμy_univ |>.resolve_right (measure_ne_top μy _))
      rw [hx0, hy0, integral_zero_measure, sub_self, abs_zero]
      have h2_pos : 0 ≤ 2 + β * V x + β * V y := by
        linarith [mul_nonneg hβpos.le (hV0 x), mul_nonneg hβpos.le (hV0 y)]
      exact mul_nonneg (mul_nonneg hρ_mem.1.le hM) h2_pos
    · have h1α : 0 < 1 - α := sub_pos.mpr hα_lt1
      have hbd := integral_diff_bound_of_finite_loc (μ₁ := μx) (μ₂ := μy)
        (hVx.mono_measure Measure.sub_le) (hVy.mono_measure Measure.sub_le) hM hφ hosc x
      rw [hμx_univ, hμy_univ, ← mul_sub, abs_mul, abs_of_pos h1α] at hbd
      have hVx_sub : ∫ z, V z ∂μx ≤ γ * V x + K :=
        (integral_mono_measure Measure.sub_le (ae_of_all _ hV0) hVx).trans (hdrift x).2
      have hVy_sub : ∫ w, V w ∂μy ≤ γ * V y + K :=
        (integral_mono_measure Measure.sub_le (ae_of_all _ hV0) hVy).trans (hdrift y).2
      have hsumV : (1 - α) * β * (∫ z, V z ∂μx + ∫ w, V w ∂μy) ≤
          (1 - α) * β * (γ * (V x + V y) + 2 * K) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg h1α.le hβpos.le)
      have hfactor : 2 * (1 - α) * (1 - α) + (1 - α) * β * ∫ z, V z ∂μx +
          (1 - α) * β * ∫ w, V w ∂μy ≤
          (1 - α) * (2 * (1 - α) + 2 * β * K + β * γ * (V x + V y)) := by linarith
      have hbd' : (1 - α) * |(∫ z, φ z ∂μx) - (∫ z, φ z ∂μy)| ≤
          (1 - α) * (M * (2 * (1 - α) + 2 * β * K + β * γ * (V x + V y))) :=
        hbd.trans ((mul_le_mul_of_nonneg_left hfactor hM).trans_eq (by ring))
      have hdiv := le_of_mul_le_mul_left hbd' h1α
      have h1a_ρ : 1 - α / 2 ≤ ρ := (le_max_left _ _).trans (le_max_right _ _)
      have hγ_ρ : γ ≤ ρ := (le_max_right _ _).trans (le_max_right _ _)
      have hS0 : 0 ≤ V x + V y := add_nonneg (hV0 x) (hV0 y)
      have h1 : γ * (β * (V x + V y)) ≤ ρ * (β * (V x + V y)) :=
        mul_le_mul_of_nonneg_right hγ_ρ (mul_nonneg hβpos.le hS0)
      have h2 : 2 * (1 - α / 2) ≤ 2 * ρ := mul_le_mul_of_nonneg_left h1a_ρ zero_le_two
      have hstep : 2 * (1 - α) + 2 * β * K + β * γ * (V x + V y) ≤
          ρ * (2 + β * V x + β * V y) := by linarith
      exact hdiv.trans ((mul_le_mul_of_nonneg_left hstep hM).trans_eq (by ring))
  · have hSge : R ≤ V x + V y := not_lt.mp hC
    have hbd := integral_diff_bound_of_finite_loc hVx hVy hM hφ hosc x
    rw [probReal_univ (μ := κ x), probReal_univ (μ := κ y), one_mul, one_mul] at hbd
    have hinner : 2 * 1 * 1 + 1 * β * (∫ z, V z ∂κ x) + 1 * β * (∫ w, V w ∂κ y) ≤
        2 + β * γ * (V x + V y) + 2 * β * K := by
      have := (hdrift x).2; have := (hdrift y).2; nlinarith [hβpos]
    have hbd1 : |(∫ z, φ z ∂κ x) - (∫ w, φ w ∂κ y)| ≤
        M * (2 + β * γ * (V x + V y) + 2 * β * K) :=
      hbd.trans (mul_le_mul_of_nonneg_left hinner hM)
    have h2K_le : 2 * K ≤ (2 * K / R) * (V x + V y) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hRpos]; nlinarith
    have hγS : 2 + β * γ * (V x + V y) + 2 * β * K ≤ 2 + β * γbar * (V x + V y) := by
      dsimp only [γbar]; nlinarith
    have hden : 0 < 2 + β * R := by linarith
    have hmain : 2 + β * γbar * (V x + V y) ≤ ρ₁ * (2 + β * (V x + V y)) := by
      have hdiff_ge : 0 ≤ 2 * β * (1 - γbar) * (V x + V y - R) :=
        mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hβpos.le) (by linarith)) (by linarith)
      have hprod : (2 + β * γbar * (V x + V y)) * (2 + β * R) ≤
          (2 + β * γbar * R) * (2 + β * (V x + V y)) := by nlinarith
      dsimp only [ρ₁]
      exact ((le_div_iff₀ hden).mpr (by linarith)).trans_eq (div_mul_eq_mul_div _ _ _).symm
    have hW_pos : 0 ≤ 2 + β * (V x + V y) := by
      linarith [mul_nonneg hβpos.le (add_nonneg (hV0 x) (hV0 y))]
    have hstep : 2 + β * γ * (V x + V y) + 2 * β * K ≤ ρ * (2 + β * V x + β * V y) := by
      calc 2 + β * γ * (V x + V y) + 2 * β * K ≤ 2 + β * γbar * (V x + V y) := hγS
        _ ≤ ρ₁ * (2 + β * (V x + V y)) := hmain
        _ ≤ ρ * (2 + β * (V x + V y)) := mul_le_mul_of_nonneg_right (le_max_left _ _) hW_pos
        _ = ρ * (2 + β * V x + β * V y) := by ring
    exact hbd1.trans (by nlinarith)

private lemma integrable_of_bdd_one_loc {μ : Measure E} [IsFiniteMeasure μ]
    {φ : E → ℝ} (hφ : Measurable φ) (hbdd : ∀ z, |φ z| ≤ 1) : Integrable φ μ :=
  Integrable.of_bound hφ.aestronglyMeasurable 1
    (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hbdd z)

private lemma integral_kernel_comp_of_bdd_loc (η ξ : Kernel E E) [IsMarkovKernel η]
    [IsMarkovKernel ξ] {φ : E → ℝ} (hφ : Measurable φ) (hbdd : ∀ z, |φ z| ≤ 1) (x : E) :
    ∫ z, φ z ∂((η ∘ₖ ξ) x) = ∫ y, (∫ z, φ z ∂η y) ∂(ξ x) := by
  rw [Kernel.comp_apply]
  have hcomp : η ∘ₘ (ξ x) = (η ∘ₖ Kernel.const Unit (ξ x)) () := Measure.comp_eq_comp_const_apply
  have hf : Integrable φ ((η ∘ₖ Kernel.const Unit (ξ x)) ()) := by
    rw [← hcomp]; exact integrable_of_bdd_one_loc hφ hbdd
  rw [hcomp]; simpa only [Kernel.const_apply] using Kernel.integral_comp hf

private lemma integral_comp_measure_of_bdd_loc (η : Kernel E E) [IsMarkovKernel η]
    (μ : Measure E) [IsFiniteMeasure μ] {φ : E → ℝ} (hφ : Measurable φ) (hbdd : ∀ z, |φ z| ≤ 1) :
    ∫ z, φ z ∂(η ∘ₘ μ) = ∫ y, (∫ z, φ z ∂η y) ∂μ := by
  have hcomp : η ∘ₘ μ = (η ∘ₖ Kernel.const Unit μ) () := Measure.comp_eq_comp_const_apply
  have hf : Integrable φ ((η ∘ₖ Kernel.const Unit μ) ()) := by
    rw [← hcomp]; exact integrable_of_bdd_one_loc hφ hbdd
  rw [hcomp]; simpa only [Kernel.const_apply] using Kernel.integral_comp hf

private lemma abs_integral_prob_le_one_loc (μ : Measure E) [IsProbabilityMeasure μ]
    {φ : E → ℝ} (hbdd : ∀ z, |φ z| ≤ 1) : |∫ z, φ z ∂μ| ≤ 1 := by
  by_cases hint : Integrable φ μ
  · calc |∫ z, φ z ∂μ| ≤ ∫ z, |φ z| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _, (1 : ℝ) ∂μ := integral_mono hint.abs (integrable_const 1) hbdd
      _ = 1 := by rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
  · rw [integral_undef hint, abs_zero]; exact zero_le_one

private lemma restrict_compl_eq_of_exchange_outside
    {R R_hat : Kernel E E} {π₀ : Measure E}
    {D : Set E} (hD : MeasurableSet D)
    (hout : ∀ z ∉ D, R_hat z = Measure.dirac z ∧ R z = Measure.dirac z)
    (hin : ∀ z ∈ D, R_hat z Dᶜ = 0 ∧ R z Dᶜ = 0) :
    (R_hat ∘ₘ π₀).restrict Dᶜ = (R ∘ₘ π₀).restrict Dᶜ := by
  ext B hB
  rw [Measure.restrict_apply hB, Measure.restrict_apply hB,
    Measure.bind_apply (hB.inter hD.compl) R_hat.aemeasurable,
    Measure.bind_apply (hB.inter hD.compl) R.aemeasurable]
  refine lintegral_congr fun z ↦ ?_
  by_cases hz : z ∈ D
  · have h1 : R_hat z (B ∩ Dᶜ) = 0 :=
      le_antisymm ((measure_mono inter_subset_right).trans (hin z hz).1.le) bot_le
    have h2 : R z (B ∩ Dᶜ) = 0 :=
      le_antisymm ((measure_mono inter_subset_right).trans (hin z hz).2.le) bot_le
    rw [h1, h2]
  · rw [(hout z hz).1, (hout z hz).2]

private lemma abs_integral_sub_restricted_le
    {μ₁ μ₂ : Measure E} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {D : Set E} (hD : MeasurableSet D) (hcompl : μ₁.restrict Dᶜ = μ₂.restrict Dᶜ)
    {g : E → ℝ} (hg : Measurable g) (hbdd : ∀ z, |g z| ≤ 1)
    {c M_g : ℝ} (hM_g : 0 ≤ M_g) (hD_bd : ∀ z ∈ D, |g z - c| ≤ M_g) :
    |∫ z, g z ∂μ₁ - ∫ z, g z ∂μ₂| ≤ M_g * tvDist μ₁ μ₂ := by
  have h1_int := integrable_of_bdd_one_loc (μ := μ₁) hg hbdd
  have h2_int := integrable_of_bdd_one_loc (μ := μ₂) hg hbdd
  have hshift_eq : ∫ z, g z ∂μ₁ - ∫ z, g z ∂μ₂ =
      ∫ z, (g z - c) ∂μ₁ - ∫ z, (g z - c) ∂μ₂ := by
    rw [integral_sub h1_int (integrable_const c), integral_sub h2_int (integrable_const c),
      integral_const, integral_const, probReal_univ (μ := μ₁), probReal_univ (μ := μ₂),
      smul_eq_mul, one_mul]
    ring
  have hsplit : ∀ (μ : Measure E) [IsProbabilityMeasure μ],
      ∫ z, (g z - c) ∂μ = ∫ z, (g z - c) ∂(μ.restrict D) + ∫ z, (g z - c) ∂(μ.restrict Dᶜ) := by
    intro μ _
    have h1 : Integrable (fun z ↦ g z - c) μ :=
      (integrable_of_bdd_one_loc (μ := μ) hg hbdd).sub (integrable_const c)
    rw [← integral_add_compl hD h1]
  have huniv : (μ₁.restrict D) univ = (μ₂.restrict D) univ := by
    have h1 : (μ₁.restrict D) univ + (μ₁.restrict Dᶜ) univ = 1 := by
      rw [Measure.restrict_apply MeasurableSet.univ, Measure.restrict_apply MeasurableSet.univ,
        univ_inter, univ_inter, measure_add_measure_compl hD, measure_univ]
    have h2 : (μ₂.restrict D) univ + (μ₂.restrict Dᶜ) univ = 1 := by
      rw [Measure.restrict_apply MeasurableSet.univ, Measure.restrict_apply MeasurableSet.univ,
        univ_inter, univ_inter, measure_add_measure_compl hD, measure_univ]
    rw [hcompl] at h1
    have hfin : (μ₂.restrict Dᶜ) univ ≠ ⊤ := (measure_lt_top _ _).ne
    exact (ENNReal.add_left_inj hfin).mp (h1.trans h2.symm)
  rw [hshift_eq, hsplit μ₁, hsplit μ₂, hcompl]
  have hsub_eq :
      (∫ z, (g z - c) ∂(μ₁.restrict D) + ∫ z, (g z - c) ∂(μ₂.restrict Dᶜ)) -
        (∫ z, (g z - c) ∂(μ₂.restrict D) + ∫ z, (g z - c) ∂(μ₂.restrict Dᶜ)) =
      ∫ z, (g z - c + M_g) ∂(μ₁.restrict D) - ∫ z, (g z - c + M_g) ∂(μ₂.restrict D) := by
    have h1D : Integrable (fun z ↦ g z - c) (μ₁.restrict D) :=
      (h1_int.sub (integrable_const c)).restrict
    have h2D : Integrable (fun z ↦ g z - c) (μ₂.restrict D) :=
      (h2_int.sub (integrable_const c)).restrict
    rw [integral_add h1D (integrable_const M_g), integral_add h2D (integrable_const M_g),
      integral_const, integral_const, Measure.real, Measure.real, huniv]
    ring
  rw [hsub_eq]
  let f_pos : E → ℝ := D.indicator (fun z ↦ g z - c + M_g)
  have hf_meas : Measurable f_pos := ((hg.sub measurable_const).add measurable_const).indicator hD
  have hf_eq : ∀ (μ : Measure E),
      ∫ z, (g z - c + M_g) ∂(μ.restrict D) = ∫ z, f_pos z ∂(μ.restrict D) := fun μ ↦ by
    refine integral_congr_ae ((ae_restrict_iff' hD).mpr (ae_of_all _ fun z hz ↦ ?_))
    simp [f_pos, hz]
  rw [hf_eq μ₁, hf_eq μ₂]
  have hf_nonneg : ∀ z, 0 ≤ f_pos z := fun z ↦ by
    by_cases hz : z ∈ D
    · simp only [f_pos, indicator_of_mem hz]
      linarith [(abs_le.mp (hD_bd z hz)).1]
    · simp [f_pos, hz]
  have hf_le : ∀ z, f_pos z ≤ 2 * M_g := fun z ↦ by
    by_cases hz : z ∈ D
    · simp only [f_pos, indicator_of_mem hz]
      linarith [(abs_le.mp (hD_bd z hz)).2]
    · simp [f_pos, hz]; linarith
  have htv_res : tvDist (μ₁.restrict D) (μ₂.restrict D) ≤ tvDist μ₁ μ₂ := by
    have huniv_12 : μ₁ univ = μ₂ univ := by rw [measure_univ, measure_univ]
    let c : ℝ≥0∞ := ⨆ (A : Set E) (_ : MeasurableSet A), μ₁ A - μ₂ A
    have hetv_eq : etvDist μ₁ μ₂ = 2 * c := etvDist_eq_two_mul_iSup_sub huniv_12
    have hetv : etvDist (μ₁.restrict D) (μ₂.restrict D) ≤ etvDist μ₁ μ₂ := by
      rw [hetv_eq, etvDist_le_two_mul_iff huniv]
      intro B hB
      rw [Measure.restrict_apply hB, Measure.restrict_apply hB]
      have hsub_le : μ₁ (B ∩ D) - μ₂ (B ∩ D) ≤ c :=
        le_iSup₂ (f := fun A (_ : MeasurableSet A) ↦ μ₁ A - μ₂ A) (B ∩ D) (hB.inter hD)
      exact le_add_tsub.trans (add_le_add_right hsub_le _)
    exact ENNReal.toReal_mono (etvDist_ne_top μ₁ μ₂) hetv
  calc |∫ z, f_pos z ∂(μ₁.restrict D) - ∫ z, f_pos z ∂(μ₂.restrict D)|
    _ ≤ (2 * M_g) * (tvDist (μ₁.restrict D) (μ₂.restrict D) / 2) :=
        abs_integral_sub_le_tvDist_div_two_mul huniv hf_meas hf_nonneg hf_le
    _ ≤ (2 * M_g) * (tvDist μ₁ μ₂ / 2) := by gcongr
    _ = M_g * tvDist μ₁ μ₂ := by ring

private lemma sum_range_two_mul_div_two (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n), f (k / 2) = 2 * ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have h1 : (2 * m) / 2 = m := by omega
    have h2 : (2 * m + 1) / 2 = m := by omega
    rw [h1, h2]
    ring

/-- **Explicit Hairer–Mattingly stationary perturbation bound**:
given `P = R ∘ₖ Q` leaving `π₀` invariant (`Q ∘ₘ π₀ = π₀`) and `P_hat = R_hat ∘ₖ Q` leaving
`π_hat` invariant, if `P_hat` satisfies 1-step drift `(γ₁, b₁)` and `P_hat ^ 2` satisfies 2-step
drift `(γ₂, K₂)` plus sublevel minorization on `{V ≤ R₂}` (`2 * K₂ / (1 - γ₂) < R₂`), and `R_hat`
and `R` act as `dirac` outside `D` and keep `D` invariant with `V ≤ W_D` on `D`, then
`tvDist π_hat π₀ ≤ (4 * M₀ / (1 - ρ)) * tvDist (R_hat ∘ₘ π₀) (R ∘ₘ π₀)`. -/
theorem hairer_mattingly_perturbation_tvDist_le
    {X : Type*} [MeasurableSpace X] [Nonempty X]
    {P P_hat Q R R_hat : Kernel X X}
    [IsMarkovKernel P_hat] [IsMarkovKernel R] [IsMarkovKernel R_hat]
    (hP_eq : P = R ∘ₖ Q) (hP_hat_eq : P_hat = R_hat ∘ₖ Q)
    {π₀ π_hat ν : Measure X} [IsProbabilityMeasure π₀] [IsProbabilityMeasure π_hat]
    [IsProbabilityMeasure ν]
    (hQ_inv : Q.Invariant π₀) (hP_inv : P.Invariant π₀) (hP_hat_inv : P_hat.Invariant π_hat)
    {V : X → ℝ} (hV0 : ∀ x, 0 ≤ V x)
    (hV_pi0 : Integrable V π₀) (hV_pihat : Integrable V π_hat)
    {γ₁ b₁ γ₂ K₂ R₂ α₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hb₁ : 0 ≤ b₁)
    (hγ₂0 : 0 ≤ γ₂) (hγ₂1 : γ₂ < 1) (hK₂0 : 0 ≤ K₂) (hR₂ : 2 * K₂ / (1 - γ₂) < R₂)
    (hα₂ : 0 < α₂)
    (hdrift1 : ∀ x, Integrable V (P_hat x) ∧ ∫ y, V y ∂(P_hat x) ≤ γ₁ * V x + b₁)
    (hdrift2 : ∀ x, Integrable V ((P_hat ^ 2) x) ∧ ∫ y, V y ∂((P_hat ^ 2) x) ≤ γ₂ * V x + K₂)
    (hmin2 : ∀ x, V x ≤ R₂ → ENNReal.ofReal α₂ • ν ≤ (P_hat ^ 2) x)
    {D : Set X} (hD : MeasurableSet D) {W_D : ℝ} (hW_D0 : 0 ≤ W_D)
    (hD_V : ∀ z ∈ D, V z ≤ W_D)
    (hout : ∀ z ∉ D, R_hat z = Measure.dirac z ∧ R z = Measure.dirac z)
    (hin : ∀ z ∈ D, R_hat z Dᶜ = 0 ∧ R z Dᶜ = 0) :
    let β : ℝ := α₂ / (2 * (K₂ + 1))
    let γbar : ℝ := γ₂ + 2 * K₂ / R₂
    let ρ₁ : ℝ := (2 + β * γbar * R₂) / (2 + β * R₂)
    let ρ : ℝ := max ρ₁ (max (1 - α₂ / 2) γ₂)
    let M₀ : ℝ := 2 + 2 * β * (W_D + γ₁ * W_D + b₁)
    tvDist π_hat π₀ ≤ (4 * M₀ / (1 - ρ)) * tvDist (R_hat ∘ₘ π₀) (R ∘ₘ π₀) := by
  intro β γbar ρ₁ ρ M₀
  obtain ⟨hβ_pos, hρ_mem, hosc_step⟩ := osc_contraction_of_drift_minorization_explicit
    hV0 hγ₂0 hγ₂1 hK₂0 hR₂ hα₂ hdrift2 hmin2
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ_mem.2
  have hM₀_pos : 0 < M₀ := by dsimp [M₀]; positivity
  let C_pert : ℝ := (2 * M₀ / (1 - ρ)) * tvDist (R_hat ∘ₘ π₀) (R ∘ₘ π₀)
  have hC_nn : 0 ≤ C_pert := mul_nonneg (div_nonneg (by linarith) h1ρ.le) tvDist_nonneg
  have hmeas_bound : ∀ ⦃A : Set X⦄, MeasurableSet A → |π_hat.real A - π₀.real A| ≤ C_pert := by
    intro A hA
    let φ : X → ℝ := A.indicator (1 : X → ℝ)
    have hφ_meas : Measurable φ := measurable_one.indicator hA
    have hφ_bdd : ∀ z, |φ z| ≤ 1 := fun z ↦ by
      by_cases hz : z ∈ A <;> simp [φ, hz]
    let ψ : ℕ → X → ℝ := fun k x ↦ ((P_hat ^ k : Kernel X X) x).real A
    have hψ_eq : ∀ k x, ψ k x = ∫ z, φ z ∂((P_hat ^ k : Kernel X X) x) := fun k x ↦ by
      dsimp only [ψ, φ]; rw [integral_indicator_one hA]
    have hψ_meas : ∀ k, Measurable (ψ k) := fun k ↦
      ((P_hat ^ k : Kernel X X).measurable_coe hA).ennreal_toReal
    have hψ_bdd : ∀ k x, |ψ k x| ≤ 1 := fun k x ↦ by
      dsimp only [ψ]
      rw [abs_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (subset_univ A)).trans_eq probReal_univ
    have hψ_even : ∀ j x, ψ (2 * (j + 1)) x = ∫ y, ψ (2 * j) y ∂((P_hat ^ 2) x) := fun j x ↦ by
      rw [hψ_eq, show (2 * (j + 1) : ℕ) = 2 * j + 2 by ring, Kernel.pow_add,
        integral_kernel_comp_of_bdd_loc _ _ hφ_meas hφ_bdd]
      refine integral_congr_ae (ae_of_all _ fun y ↦ (hψ_eq (2 * j) y).symm)
    have hψ_odd : ∀ j x, ψ (2 * j + 1) x = ∫ y, ψ (2 * j) y ∂(P_hat x) := fun j x ↦ by
      rw [hψ_eq, Kernel.pow_add, pow_one, integral_kernel_comp_of_bdd_loc _ _ hφ_meas hφ_bdd]
      refine integral_congr_ae (ae_of_all _ fun y ↦ (hψ_eq (2 * j) y).symm)
    have hψ_osc : ∀ j x y, |ψ (2 * j) x - ψ (2 * j) y| ≤ ρ ^ j * (2 + β * V x + β * V y) := by
      intro j
      induction j with
      | zero =>
        intro x y
        have h0x : ψ 0 x = φ x := by
          rw [hψ_eq, pow_zero, Kernel.one_def, Kernel.id_apply,
            integral_dirac' _ _ hφ_meas.stronglyMeasurable]
        have h0y : ψ 0 y = φ y := by
          rw [hψ_eq, pow_zero, Kernel.one_def, Kernel.id_apply,
            integral_dirac' _ _ hφ_meas.stronglyMeasurable]
        rw [h0x, h0y, pow_zero, one_mul]
        have hdiff : |φ x - φ y| ≤ 1 := by
          by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp [φ, hx, hy]
        linarith [mul_nonneg hβ_pos.le (hV0 x), mul_nonneg hβ_pos.le (hV0 y)]
      | succ j ih =>
        intro x y
        rw [hψ_even j x, hψ_even j y]
        have hstep := hosc_step (ψ (2 * j)) (ρ ^ j) (hψ_meas (2 * j))
          (pow_nonneg hρ_mem.1.le j) ih x y
        simpa only [pow_succ'] using hstep
    obtain ⟨x_any⟩ := ‹Nonempty X›
    have htail : ∀ n : ℕ, |π_hat.real A - ∫ z, φ z ∂((P_hat ^ (2 * n) : Kernel X X) ∘ₘ π₀)| ≤
        ρ ^ n * (2 + β * (∫ z, V z ∂π_hat) + β * (∫ z, V z ∂π₀)) := fun n ↦ by
      have hhat_eq : π_hat.real A = ∫ x, ψ (2 * n) x ∂π_hat := by
        conv_lhs =>
          rw [← integral_indicator_one (μ := π_hat) hA, ← (hP_hat_inv.pow (2 * n)).def,
            integral_comp_measure_of_bdd_loc _ _ hφ_meas hφ_bdd]
        refine integral_congr_ae (ae_of_all _ fun x ↦ (hψ_eq (2 * n) x).symm)
      have h0_eq : ∫ z, φ z ∂((P_hat ^ (2 * n) : Kernel X X) ∘ₘ π₀) = ∫ y, ψ (2 * n) y ∂π₀ := by
        rw [integral_comp_measure_of_bdd_loc _ _ hφ_meas hφ_bdd]
        refine integral_congr_ae (ae_of_all _ fun y ↦ (hψ_eq (2 * n) y).symm)
      rw [hhat_eq, h0_eq]
      have hbd := integral_diff_bound_of_finite_loc hV_pihat hV_pi0 (pow_nonneg hρ_mem.1.le n)
        (hψ_meas (2 * n)) (hψ_osc n) x_any
      simpa only [probReal_univ, one_mul, mul_one] using hbd
    by_cases hD_ne : D.Nonempty
    · obtain ⟨z₀, hz₀⟩ := hD_ne
      have hψ_D : ∀ k z, z ∈ D → |ψ k z - ψ k z₀| ≤ ρ ^ (k / 2) * M₀ := fun k z hz ↦ by
        rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · rw [show (j + j) / 2 = j by omega, show j + j = 2 * j by omega]
          have h1 := hψ_osc j z z₀
          have hVz : β * V z ≤ β * W_D := mul_le_mul_of_nonneg_left (hD_V z hz) hβ_pos.le
          have hVz0 : β * V z₀ ≤ β * W_D := mul_le_mul_of_nonneg_left (hD_V z₀ hz₀) hβ_pos.le
          have hgb : 0 ≤ β * (γ₁ * W_D + b₁) :=
            mul_nonneg hβ_pos.le (add_nonneg (mul_nonneg hγ₁ hW_D0) hb₁)
          have h2 : 2 + β * V z + β * V z₀ ≤ M₀ := by
            dsimp [M₀]; linarith
          exact h1.trans (mul_le_mul_of_nonneg_left h2 (pow_nonneg hρ_mem.1.le j))
        · rw [show (2 * j + 1) / 2 = j by omega, hψ_odd j z, hψ_odd j z₀]
          have hbd := integral_diff_bound_of_finite_loc (hdrift1 z).1 (hdrift1 z₀).1
            (pow_nonneg hρ_mem.1.le j) (hψ_meas (2 * j)) (hψ_osc j) z₀
          simp only [probReal_univ, one_mul, mul_one] at hbd
          have hVz1 : γ₁ * V z ≤ γ₁ * W_D := mul_le_mul_of_nonneg_left (hD_V z hz) hγ₁
          have hVz2 : γ₁ * V z₀ ≤ γ₁ * W_D := mul_le_mul_of_nonneg_left (hD_V z₀ hz₀) hγ₁
          have hIz : β * ∫ u, V u ∂(P_hat z) ≤ β * (γ₁ * W_D + b₁) :=
            mul_le_mul_of_nonneg_left (by linarith [(hdrift1 z).2]) hβ_pos.le
          have hIz0 : β * ∫ u, V u ∂(P_hat z₀) ≤ β * (γ₁ * W_D + b₁) :=
            mul_le_mul_of_nonneg_left (by linarith [(hdrift1 z₀).2]) hβ_pos.le
          have hWD0 : 0 ≤ β * W_D := mul_nonneg hβ_pos.le hW_D0
          have h2 : 2 + β * ∫ u, V u ∂(P_hat z) + β * ∫ u, V u ∂(P_hat z₀) ≤ M₀ := by
            dsimp [M₀]; linarith
          exact hbd.trans (mul_le_mul_of_nonneg_left h2 (pow_nonneg hρ_mem.1.le j))
      have hcompl := restrict_compl_eq_of_exchange_outside (π₀ := π₀) hD hout hin
      have hRhat_pi : P_hat ∘ₘ π₀ = R_hat ∘ₘ π₀ := by
        rw [hP_hat_eq, ← Measure.comp_assoc, hQ_inv.def]
      have hR_pi : R ∘ₘ π₀ = π₀ := by
        calc R ∘ₘ π₀ = R ∘ₘ (Q ∘ₘ π₀) := by rw [hQ_inv.def]
          _ = (R ∘ₖ Q) ∘ₘ π₀ := Measure.comp_assoc
          _ = P ∘ₘ π₀ := by rw [hP_eq]
          _ = π₀ := hP_inv.def
      have hstep_diff : ∀ k : ℕ,
          |(∫ z, φ z ∂((P_hat ^ (k + 1) : Kernel X X) ∘ₘ π₀)) -
            (∫ z, φ z ∂((P_hat ^ k : Kernel X X) ∘ₘ π₀))| ≤
          (ρ ^ (k / 2) * M₀) * tvDist (R_hat ∘ₘ π₀) (R ∘ₘ π₀) := fun k ↦ by
        have h1 : ∫ z, φ z ∂((P_hat ^ (k + 1) : Kernel X X) ∘ₘ π₀) =
            ∫ y, ψ k y ∂(R_hat ∘ₘ π₀) := by
          rw [Kernel.pow_add, pow_one, ← Measure.comp_assoc, hRhat_pi,
            integral_comp_measure_of_bdd_loc _ _ hφ_meas hφ_bdd]
          refine integral_congr_ae (ae_of_all _ fun y ↦ (hψ_eq k y).symm)
        have h2 : ∫ z, φ z ∂((P_hat ^ k : Kernel X X) ∘ₘ π₀) = ∫ y, ψ k y ∂(R ∘ₘ π₀) := by
          conv_lhs => rw [← hR_pi]
          rw [integral_comp_measure_of_bdd_loc _ _ hφ_meas hφ_bdd]
          refine integral_congr_ae (ae_of_all _ fun y ↦ (hψ_eq k y).symm)
        rw [h1, h2]
        exact abs_integral_sub_restricted_le hD hcompl (hψ_meas k) (hψ_bdd k)
          (mul_nonneg (pow_nonneg hρ_mem.1.le (k / 2)) hM₀_pos.le) (hψ_D k)
      have htele : ∀ n : ℕ,
          |(∫ z, φ z ∂((P_hat ^ (2 * n) : Kernel X X) ∘ₘ π₀)) - π₀.real A| ≤ C_pert := by
        intro n
        have hpi0_real : π₀.real A = ∫ z, φ z ∂((P_hat ^ 0 : Kernel X X) ∘ₘ π₀) := by
          rw [pow_zero, Kernel.one_def, Measure.id_comp, ← integral_indicator_one hA]
        rw [hpi0_real]
        have hsum_eq : (∫ z, φ z ∂((P_hat ^ (2 * n) : Kernel X X) ∘ₘ π₀)) -
              (∫ z, φ z ∂((P_hat ^ 0 : Kernel X X) ∘ₘ π₀)) =
            ∑ k ∈ Finset.range (2 * n),
              ((∫ z, φ z ∂((P_hat ^ (k + 1) : Kernel X X) ∘ₘ π₀)) -
                (∫ z, φ z ∂((P_hat ^ k : Kernel X X) ∘ₘ π₀))) := by
          simpa using (Finset.sum_range_sub
            (fun k ↦ ∫ z, φ z ∂((P_hat ^ k : Kernel X X) ∘ₘ π₀)) (2 * n)).symm
        rw [hsum_eq]
        calc |∑ k ∈ Finset.range (2 * n),
              ((∫ z, φ z ∂((P_hat ^ (k + 1) : Kernel X X) ∘ₘ π₀)) -
                (∫ z, φ z ∂((P_hat ^ k : Kernel X X) ∘ₘ π₀)))|
          _ ≤ ∑ k ∈ Finset.range (2 * n),
                |(∫ z, φ z ∂((P_hat ^ (k + 1) : Kernel X X) ∘ₘ π₀)) -
                  (∫ z, φ z ∂((P_hat ^ k : Kernel X X) ∘ₘ π₀))| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.range (2 * n),
                (ρ ^ (k / 2) * M₀) * tvDist (R_hat ∘ₘ π₀) (R ∘ₘ π₀) :=
              Finset.sum_le_sum fun k _ ↦ hstep_diff k
          _ = (∑ k ∈ Finset.range (2 * n), ρ ^ (k / 2)) *
                (M₀ * tvDist (R_hat ∘ₘ π₀) (R ∘ₘ π₀)) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ by ring
          _ = (2 * ∑ j ∈ Finset.range n, ρ ^ j) * (M₀ * tvDist (R_hat ∘ₘ π₀) (R ∘ₘ π₀)) := by
              rw [sum_range_two_mul_div_two]
          _ ≤ (2 / (1 - ρ)) * (M₀ * tvDist (R_hat ∘ₘ π₀) (R ∘ₘ π₀)) := by
              have hgeo : ∑ j ∈ Finset.range n, ρ ^ j ≤ 1 / (1 - ρ) := by
                rw [geom_sum_eq (ne_of_lt hρ_mem.2), ← neg_div_neg_eq, neg_sub, neg_sub]
                exact div_le_div_of_nonneg_right
                  (sub_le_self 1 (pow_nonneg hρ_mem.1.le n)) h1ρ.le
              exact mul_le_mul_of_nonneg_right
                ((mul_le_mul_of_nonneg_left hgeo zero_le_two).trans_eq (by ring))
                (mul_nonneg hM₀_pos.le tvDist_nonneg)
          _ = C_pert := by simp only [C_pert]; ring
      have hlim : Tendsto (fun n : ℕ ↦
          C_pert + ρ ^ n * (2 + β * (∫ z, V z ∂π_hat) + β * (∫ z, V z ∂π₀))) atTop (𝓝 C_pert) := by
        simpa only [zero_mul, add_zero] using tendsto_const_nhds.add
          ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ_mem.1.le hρ_mem.2).mul_const _)
      refine ge_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
      have htri : |π_hat.real A - π₀.real A| ≤
          |π_hat.real A - ∫ z, φ z ∂((P_hat ^ (2 * n) : Kernel X X) ∘ₘ π₀)| +
            |(∫ z, φ z ∂((P_hat ^ (2 * n) : Kernel X X) ∘ₘ π₀)) - π₀.real A| := by
        simpa only [sub_add_sub_cancel] using abs_add_le
          (π_hat.real A - ∫ z, φ z ∂((P_hat ^ (2 * n) : Kernel X X) ∘ₘ π₀))
          ((∫ z, φ z ∂((P_hat ^ (2 * n) : Kernel X X) ∘ₘ π₀)) - π₀.real A)
      linarith [htail n, htele n]
    · have hD_emp : D = ∅ := not_nonempty_iff_eq_empty.mp hD_ne
      have hR_eq : R_hat = R := by
        ext z B hB
        have hz : z ∉ D := by simp [hD_emp]
        rw [(hout z hz).1, (hout z hz).2]
      have hP_eq_Phat : P_hat = P := by rw [hP_hat_eq, hR_eq, hP_eq]
      have hPhat_pi0 : P_hat.Invariant π₀ := hP_eq_Phat ▸ hP_inv
      have hlim : Tendsto (fun n : ℕ ↦
          ρ ^ n * (2 + β * (∫ z, V z ∂π_hat) + β * (∫ z, V z ∂π₀))) atTop (𝓝 0) := by
        simpa only [zero_mul] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_mem.1.le hρ_mem.2).mul_const _
      have hzero : |π_hat.real A - π₀.real A| ≤ 0 := by
        refine ge_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
        have ht := htail n
        rwa [(hPhat_pi0.pow (2 * n)).def, integral_indicator_one hA] at ht
      exact hzero.trans hC_nn
  have hetv : etvDist π_hat π₀ ≤ 2 * ENNReal.ofReal C_pert := by
    refine (etvDist_le_two_mul_iff (by simp)).mpr fun A hA ↦ ?_
    have hle : π_hat.real A ≤ π₀.real A + C_pert := by
      linarith [(abs_le.mp (hmeas_bound hA)).2]
    rw [← ENNReal.ofReal_toReal (measure_ne_top π_hat A),
      ← ENNReal.ofReal_toReal (measure_ne_top π₀ A),
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg hC_nn]
    exact ENNReal.ofReal_le_ofReal hle
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top)
    hetv
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hC_nn, ← tvDist] at htr
  exact htr.trans_eq (by simp only [C_pert]; ring)

end ExplicitHairerMattinglyPerturbation

section Theorem45Drift

variable {n m : ℕ}

private lemma gramReplicaExchange_drift_one_step
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hV : PotentialAssumptions V)
    {ε τ : ℝ} (hτ : 0 < τ) (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    {P_cold : Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ))}
    {P_hot : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))} {K : ℕ}
    [IsMarkovKernel P_cold]
    {W : EuclideanSpace ℝ (Fin n) → ℝ} {γ b R_s δ_s : ℝ}
    (hhot : HotDriftSamplerAssumptions V ξ ε P_hot K W γ b R_s δ_s)
    {R_M W_D : ℝ} (hM_bdd : ∀ q ∈ implicitManifold ξ, ‖q‖ ≤ R_M)
    (hW_D0 : 0 ≤ W_D)
    (hW_ball : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (R_M + τ), W x ≤ W_D)
    (z : StateSpace ξ) :
    let P_hat := gramReplicaExchangeKernel V ξ τ ε P_cold P_hot K
    have := hhot.hot_isMarkov
    Integrable (fun y : StateSpace ξ ↦ W y.2) (P_hat z) ∧
      ∫ y, W y.2 ∂(P_hat z) ≤ γ * W z.2 + (b + W_D) := by
  have := hhot.hot_isMarkov
  let R_hat := gramExchangeKernel V ξ τ ε
  let Q := indepEvolutionKernel P_cold P_hot K
  have : IsMarkovKernel R_hat :=
    isMarkovKernel_gramExchangeKernel hξ hM hV.smooth.continuous ε hτ hreach
  have : IsMarkovKernel Q := isMarkovKernel_indepEvolutionKernel P_cold P_hot K
  have hW_meas : Measurable (fun y : StateSpace ξ ↦ W y.2) := hhot.W_measurable.comp measurable_snd
  have hW_ofReal : Measurable (fun y : StateSpace ξ ↦ ENNReal.ofReal (W y.2)) :=
    ENNReal.measurable_ofReal.comp hW_meas
  have hR_le : ∀ z₁ : StateSpace ξ,
      ∫⁻ y, ENNReal.ofReal (W y.2) ∂(R_hat z₁) ≤ ENNReal.ofReal (W z₁.2 + W_D) := fun z₁ ↦ by
    by_cases hz₁ : z₁ ∈ manifoldInvolutiveTube ξ τ
    · have hS_tube : (manifoldExchangeMap ξ τ z₁).2 ∈ tubularDomain (implicitManifold ξ) τ := by
        have hS_in := manifoldExchangeMap_mem_manifoldInvolutiveTube hξ hM hτ hreach hz₁
        exact (mem_involutiveTube_iff.mp (mem_manifoldInvolutiveTube_iff.mp hS_in)).2.1
      have hS_ball : (manifoldExchangeMap ξ τ z₁).2 ∈
          closedBall (0 : EuclideanSpace ℝ (Fin n)) (R_M + τ) :=
        tubularDomain_subset_closedBall hM hM_bdd hS_tube
      have hWS : W (manifoldExchangeMap ξ τ z₁).2 ≤ W_D := hW_ball _ hS_ball
      have hR_app := gramExchangeKernel_apply hξ hM hV.smooth.continuous ε hτ hreach z₁
      let α₁ := gramExchangeAcceptProb V ξ τ ε z₁
      rw [hR_app, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
        lintegral_dirac' _ hW_ofReal, lintegral_dirac' _ hW_ofReal, smul_eq_mul, smul_eq_mul]
      have h1 : α₁ * ENNReal.ofReal (W (manifoldExchangeMap ξ τ z₁).2) ≤ α₁ * ENNReal.ofReal W_D :=
        mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hWS) bot_le
      have h2 : (1 - α₁) * ENNReal.ofReal (W z₁.2) ≤ 1 * ENNReal.ofReal (W z₁.2) :=
        mul_le_mul_of_nonneg_right tsub_le_self bot_le
      have hα₁_le : α₁ ≤ 1 := gramExchangeAcceptProb_le_one V ξ τ ε z₁
      calc α₁ * ENNReal.ofReal (W (manifoldExchangeMap ξ τ z₁).2) +
            (1 - α₁) * ENNReal.ofReal (W z₁.2)
        _ ≤ α₁ * ENNReal.ofReal W_D + 1 * ENNReal.ofReal (W z₁.2) := add_le_add h1 h2
        _ ≤ 1 * ENNReal.ofReal W_D + ENNReal.ofReal (W z₁.2) := by
            rw [one_mul]; gcongr
        _ = ENNReal.ofReal (W z₁.2 + W_D) := by
            rw [one_mul, add_comm, ENNReal.ofReal_add (hhot.W_nonneg z₁.2) hW_D0]
    · rw [gramExchangeKernel_apply_not_mem hξ hM hV.smooth.continuous ε hτ hreach hz₁,
        lintegral_dirac' _ hW_ofReal]
      exact ENNReal.ofReal_le_ofReal (by linarith)
  have hQ_int :
      ∫⁻ y, ENNReal.ofReal (W y.2) ∂((gramReplicaExchangeKernel V ξ τ ε P_cold P_hot K) z) ≤
        ENNReal.ofReal (γ * W z.2 + (b + W_D)) := by
    rw [gramReplicaExchangeKernel_def, Kernel.comp_apply,
      Measure.lintegral_bind (Kernel.aemeasurable _) hW_ofReal.aemeasurable]
    calc ∫⁻ z₁, ∫⁻ y, ENNReal.ofReal (W y.2) ∂(R_hat z₁) ∂(Q z)
      _ ≤ ∫⁻ z₁, ENNReal.ofReal (W z₁.2 + W_D) ∂(Q z) := lintegral_mono hR_le
      _ = ∫⁻ z₁, ENNReal.ofReal (W z₁.2) + ENNReal.ofReal W_D ∂(Q z) := by
          refine lintegral_congr fun z₁ ↦ ENNReal.ofReal_add (hhot.W_nonneg z₁.2) hW_D0
      _ = (∫⁻ z₁, ENNReal.ofReal (W z₁.2) ∂(Q z)) + ENNReal.ofReal W_D := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      _ = (∫⁻ x₁, ENNReal.ofReal (W x₁) ∂((P_hot ^ K) z.2)) + ENNReal.ofReal W_D := by
          congr 1
          rw [indepEvolutionKernel_apply, MeasureTheory.lintegral_prod _ hW_ofReal.aemeasurable]
          dsimp only
          rw [lintegral_const, measure_univ, mul_one]
      _ = ENNReal.ofReal (∫ x₁, W x₁ ∂((P_hot ^ K) z.2)) + ENNReal.ofReal W_D := by
          congr 1
          exact (ofReal_integral_eq_lintegral_ofReal (hhot.hot_drift z.2).1
            (ae_of_all _ hhot.W_nonneg)).symm
      _ ≤ ENNReal.ofReal (γ * W z.2 + b) + ENNReal.ofReal W_D := by
          gcongr; exact (hhot.hot_drift z.2).2
      _ = ENNReal.ofReal (γ * W z.2 + (b + W_D)) := by
          have hnn : 0 ≤ γ * W z.2 + b :=
            add_nonneg (mul_nonneg hhot.gamma_nonneg (hhot.W_nonneg z.2)) hhot.b_nonneg
          rw [← ENNReal.ofReal_add hnn hW_D0, add_assoc]
  have hint_P : Integrable (fun y : StateSpace ξ ↦ W y.2)
      ((gramReplicaExchangeKernel V ξ τ ε P_cold P_hot K) z) := by
    refine ⟨hW_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : (fun y : StateSpace ξ ↦ ‖W y.2‖ₑ) = fun y ↦ ENNReal.ofReal (W y.2) := by
      ext y; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hhot.W_nonneg y.2)]
    rw [heq]
    exact hQ_int.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint_P, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg hhot.gamma_nonneg (hhot.W_nonneg z.2))
    (add_nonneg hhot.b_nonneg hW_D0)),
    ofReal_integral_eq_lintegral_ofReal hint_P (ae_of_all _ fun y ↦ hhot.W_nonneg y.2)]
  exact hQ_int

private lemma gramReplicaExchange_drift_two_step
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hV : PotentialAssumptions V)
    {ε τ : ℝ} (hτ : 0 < τ) (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    {P_cold : Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ))}
    {P_hot : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))} {K : ℕ}
    [IsMarkovKernel P_cold]
    {W : EuclideanSpace ℝ (Fin n) → ℝ} {γ b R_s δ_s : ℝ}
    (hhot : HotDriftSamplerAssumptions V ξ ε P_hot K W γ b R_s δ_s)
    {R_M W_D : ℝ} (hM_bdd : ∀ q ∈ implicitManifold ξ, ‖q‖ ≤ R_M)
    (hW_D0 : 0 ≤ W_D)
    (hW_ball : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (R_M + τ), W x ≤ W_D)
    (z : StateSpace ξ) :
    let P_hat := gramReplicaExchangeKernel V ξ τ ε P_cold P_hot K
    have := hhot.hot_isMarkov
    Integrable (fun y : StateSpace ξ ↦ W y.2) ((P_hat ^ 2) z) ∧
      ∫ y, W y.2 ∂((P_hat ^ 2) z) ≤ γ ^ 2 * W z.2 + (γ + 1) * (b + W_D) := by
  have := hhot.hot_isMarkov
  let P_hat := gramReplicaExchangeKernel V ξ τ ε P_cold P_hot K
  have : IsMarkovKernel P_hat :=
    isMarkovKernel_gramReplicaExchangeKernel hξ hM hV.smooth.continuous ε hτ hreach P_cold P_hot K
  have h1 : ∀ z' : StateSpace ξ, Integrable (fun y : StateSpace ξ ↦ W y.2) (P_hat z') ∧
      ∫ y, W y.2 ∂(P_hat z') ≤ γ * W z'.2 + (b + W_D) := fun z' ↦
    gramReplicaExchange_drift_one_step hξ hM hV hτ hreach hhot hM_bdd hW_D0 hW_ball z'
  have hW_meas : Measurable (fun y : StateSpace ξ ↦ W y.2) := hhot.W_measurable.comp measurable_snd
  have hW_ofReal : Measurable (fun y : StateSpace ξ ↦ ENNReal.ofReal (W y.2)) :=
    ENNReal.measurable_ofReal.comp hW_meas
  have h2_lin : ∫⁻ y, ENNReal.ofReal (W y.2) ∂((P_hat ^ 2) z) ≤
      ENNReal.ofReal (γ ^ 2 * W z.2 + (γ + 1) * (b + W_D)) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Kernel.pow_add, pow_one, Kernel.comp_apply,
      Measure.lintegral_bind (Kernel.aemeasurable _) hW_ofReal.aemeasurable]
    calc ∫⁻ z₁, ∫⁻ y, ENNReal.ofReal (W y.2) ∂(P_hat z₁) ∂(P_hat z)
      _ = ∫⁻ z₁, ENNReal.ofReal (∫ y, W y.2 ∂(P_hat z₁)) ∂(P_hat z) := by
          refine lintegral_congr fun z₁ ↦ (ofReal_integral_eq_lintegral_ofReal (h1 z₁).1
            (ae_of_all _ fun y ↦ hhot.W_nonneg y.2)).symm
      _ ≤ ∫⁻ z₁, ENNReal.ofReal (γ * W z₁.2 + (b + W_D)) ∂(P_hat z) :=
          lintegral_mono fun z₁ ↦ ENNReal.ofReal_le_ofReal (h1 z₁).2
      _ = ∫⁻ z₁, ENNReal.ofReal γ * ENNReal.ofReal (W z₁.2) +
            ENNReal.ofReal (b + W_D) ∂(P_hat z) := by
          refine lintegral_congr fun z₁ ↦ ?_
          rw [ENNReal.ofReal_add (mul_nonneg hhot.gamma_nonneg (hhot.W_nonneg z₁.2))
            (add_nonneg hhot.b_nonneg hW_D0), ENNReal.ofReal_mul hhot.gamma_nonneg]
      _ = ENNReal.ofReal γ * (∫⁻ z₁, ENNReal.ofReal (W z₁.2) ∂(P_hat z)) +
            ENNReal.ofReal (b + W_D) := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hW_ofReal,
            lintegral_const, measure_univ, mul_one]
      _ = ENNReal.ofReal γ * ENNReal.ofReal (∫ z₁, W z₁.2 ∂(P_hat z)) +
            ENNReal.ofReal (b + W_D) := by
          rw [ofReal_integral_eq_lintegral_ofReal (h1 z).1
            (ae_of_all _ fun y ↦ hhot.W_nonneg y.2)]
      _ ≤ ENNReal.ofReal γ * ENNReal.ofReal (γ * W z.2 + (b + W_D)) +
            ENNReal.ofReal (b + W_D) := by
          gcongr; exact (h1 z).2
      _ = ENNReal.ofReal (γ ^ 2 * W z.2 + (γ + 1) * (b + W_D)) := by
          have hnn1 : 0 ≤ γ * W z.2 + (b + W_D) :=
            add_nonneg (mul_nonneg hhot.gamma_nonneg (hhot.W_nonneg z.2))
              (add_nonneg hhot.b_nonneg hW_D0)
          rw [← ENNReal.ofReal_mul hhot.gamma_nonneg,
            ← ENNReal.ofReal_add (mul_nonneg hhot.gamma_nonneg hnn1)
              (add_nonneg hhot.b_nonneg hW_D0)]
          congr 1; ring
  have hint2 : Integrable (fun y : StateSpace ξ ↦ W y.2) ((P_hat ^ 2) z) := by
    refine ⟨hW_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : (fun y : StateSpace ξ ↦ ‖W y.2‖ₑ) = fun y ↦ ENNReal.ofReal (W y.2) := by
      ext y; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hhot.W_nonneg y.2)]
    rw [heq]
    exact h2_lin.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint2, ?_⟩
  have hnn2 : 0 ≤ γ ^ 2 * W z.2 + (γ + 1) * (b + W_D) :=
    add_nonneg (mul_nonneg (sq_nonneg _) (hhot.W_nonneg z.2))
      (mul_nonneg (by linarith [hhot.gamma_nonneg]) (add_nonneg hhot.b_nonneg hW_D0))
  rw [← ENNReal.ofReal_le_ofReal_iff hnn2,
    ofReal_integral_eq_lintegral_ofReal hint2 (ae_of_all _ fun y ↦ hhot.W_nonneg y.2)]
  exact h2_lin

/-- **Repaired Theorem 4.5 (Foster–Lyapunov drift version, no global Doeblin on `ℝ^n`)**:
for sufficiently small `ε ∈ Ioc 0 ε₀`, assuming only `[IsMarkovKernel P_cold]`,
`P_cold.Invariant (manifoldTargetMeasure V ξ)`, and `ε`-uniform `HotDriftSamplerAssumptions`
(replacing global Doeblin minorization on unbounded `ℝ^n` by Foster–Lyapunov drift `W` and
sublevel minorization on `{W ≤ R_s}` covering `closedBall 0 (R_M + τ)`
(with `2 * (b + W_D) / (1 - γ) < R_s`),
the Gram-approximated chain `\widehat{P}` admits a unique stationary probability measure
`\widehat{\Pi}`, converges geometrically in total variation from every initial state `z`, and
satisfies the `ε`-uniform `O(√ε)` perturbation bound `‖\widehat{\Pi} - \Pi‖_TV ≤ C_bias * √ε`. -/
theorem gramReplicaExchange_tvDist_bias_le_of_drift
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) (hM : (implicitManifold ξ).Nonempty)
    (hM_comp : IsCompact (implicitManifold ξ)) (hV : PotentialAssumptions V)
    (hcoer : ExteriorCoercive ξ) {τ : ℝ} (hτ : 0 < τ)
    (hreach : ENNReal.ofReal τ ≤ federerReachEdist (implicitManifold ξ))
    (hE_bd : ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      ‖normalGrad ξ q v‖ < τ → ‖tangentHessianOp ξ q v‖ ≤ 1 / 2)
    {P_cold : Kernel (↥(implicitManifold ξ)) (↥(implicitManifold ξ))}
    {P_hot : ℝ → Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))} {K : ℕ}
    {ε_h : ℝ} [IsMarkovKernel P_cold]
    (hcold_inv : P_cold.Invariant (manifoldTargetMeasure V ξ))
    (hε_h : 0 < ε_h)
    {W : EuclideanSpace ℝ (Fin n) → ℝ} {γ b R_s δ_s W_D : ℝ}
    (hW_D0 : 0 ≤ W_D)
    (hW_tube : ∃ R_M : ℝ, (∀ q ∈ implicitManifold ξ, ‖q‖ ≤ R_M) ∧
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) (R_M + τ), W x ≤ W_D)
    (hR_s : 2 * (b + W_D) / (1 - γ) < R_s)
    (hhot : ∀ ε ∈ Ioc 0 ε_h, HotDriftSamplerAssumptions V ξ ε (P_hot ε) K W γ b R_s δ_s) :
    ∃ ε₀ C_bias : ℝ, 0 < ε₀ ∧ 0 < C_bias ∧
      ∀ ε ∈ Ioc 0 ε₀,
        ∃ π_hat : Measure (StateSpace ξ),
          IsProbabilityMeasure π_hat ∧
          (gramReplicaExchangeKernel V ξ τ ε P_cold (P_hot ε) K).Invariant π_hat ∧
          (∀ π' : Measure (StateSpace ξ), IsProbabilityMeasure π' →
            (gramReplicaExchangeKernel V ξ τ ε P_cold (P_hot ε) K).Invariant π' →
            π' = π_hat) ∧
          (∀ z : StateSpace ξ, Tendsto
            (fun N : ℕ ↦ tvDist
              (((gramReplicaExchangeKernel V ξ τ ε P_cold (P_hot ε) K ^ N :
                  Kernel (StateSpace ξ) (StateSpace ξ))) ∘ₘ Measure.dirac z)
              π_hat)
            atTop (𝓝 0)) ∧
          tvDist π_hat (jointTargetMeasure V ξ ε) ≤ C_bias * Real.sqrt ε := by
  have hjac := hjac_of_tangentHessianOp_le hξ hE_bd
  obtain ⟨R_M, hM_bdd, hW_ball⟩ := hW_tube
  obtain ⟨ε_u, c_q, c_α, c_mass_all, _, hε_u, hc_q, hc_α, _, hcm_all, _, htube⟩ :=
    total_tube_proj_pushforward_of_uniform hξ hM hM_comp hV hcoer hτ hreach hE_bd
  obtain ⟨ε_2, C_err, hε_2, hC_err, herr_bd⟩ :=
    gram_approximation_weighted_error_of_isCompact hξ hM hM_comp hV hcoer hτ hreach hE_bd
  have hhot_ref := hhot ε_h ⟨hε_h, le_rfl⟩
  have hγ0 : 0 ≤ γ := hhot_ref.gamma_nonneg
  have hγ1 : γ < 1 := hhot_ref.gamma_lt_one
  have hb0 : 0 ≤ b := hhot_ref.b_nonneg
  have hδ_s : 0 < δ_s := hhot_ref.delta_s_pos
  have hW_meas_base : Measurable W := hhot_ref.W_measurable
  have hW_nn : ∀ x, 0 ≤ W x := hhot_ref.W_nonneg
  have hWD_lt_Rs : W_D < R_s := by
    have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
    have h2 : W_D ≤ 2 * (b + W_D) / (1 - γ) := by
      rw [le_div_iff₀ h1γ]; nlinarith
    exact h2.trans_lt hR_s
  let δ_mid : ℝ := δ_s * (c_α * δ_s * c_q)
  let δ_hat : ℝ := δ_mid * c_mass_all
  have hδ_mid : 0 < δ_mid := mul_pos hδ_s (mul_pos (mul_pos hc_α hδ_s) hc_q)
  have hδ_hat : 0 < δ_hat := mul_pos hδ_mid hcm_all
  let γ₂ : ℝ := γ ^ 2
  let K₂ : ℝ := (γ + 1) * (b + W_D)
  have hγ₂0 : 0 ≤ γ₂ := sq_nonneg γ
  have hγ₂1 : γ₂ < 1 := by nlinarith
  have hK₂0 : 0 ≤ K₂ := mul_nonneg (by linarith) (add_nonneg hb0 hW_D0)
  have hR₂ : 2 * K₂ / (1 - γ₂) < R_s := by
    have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
    have hγ1p : 0 < γ + 1 := by linarith
    have heq : 2 * K₂ / (1 - γ₂) = 2 * (b + W_D) / (1 - γ) := by
      dsimp [K₂, γ₂]
      have hfac : 1 - γ ^ 2 = (1 - γ) * (γ + 1) := by ring
      rw [hfac]; field_simp [h1γ.ne', hγ1p.ne']
    rwa [heq]
  let β : ℝ := δ_hat / (2 * (K₂ + 1))
  let γbar : ℝ := γ₂ + 2 * K₂ / R_s
  let ρ₁ : ℝ := (2 + β * γbar * R_s) / (2 + β * R_s)
  let ρ : ℝ := max ρ₁ (max (1 - δ_hat / 2) γ₂)
  let M₀ : ℝ := 2 + 2 * β * (W_D + γ * W_D + (b + W_D))
  have h1γ₂ : 0 < 1 - γ₂ := sub_pos.mpr hγ₂1
  have hR_s_pos : 0 < R_s := lt_of_le_of_lt (div_nonneg (by linarith) h1γ₂.le) hR₂
  have hβ_pos : 0 < β := div_pos hδ_hat (by linarith)
  have hγbar1 : γbar < 1 := by
    have hlt : 2 * K₂ < R_s * (1 - γ₂) := (div_lt_iff₀ h1γ₂).mp hR₂
    have hdiv : 2 * K₂ / R_s < 1 - γ₂ := (div_lt_iff₀ hR_s_pos).mpr (by linarith)
    dsimp [γbar]; linarith
  have hρ1_lt1 : ρ₁ < 1 := (div_lt_one (by positivity)).mpr (by
    have h1 : 0 < β * R_s := mul_pos hβ_pos hR_s_pos
    nlinarith)
  have hρ_lt1 : ρ < 1 := max_lt hρ1_lt1 (max_lt (by linarith) hγ₂1)
  have hM₀_pos : 0 < M₀ := by dsimp [M₀]; positivity
  let C_bias : ℝ := (4 * M₀ / (1 - ρ)) * (2 * C_err)
  let ε₀ : ℝ := min ε_u (min ε_2 ε_h)
  have hε₀ : 0 < ε₀ := lt_min hε_u (lt_min hε_2 hε_h)
  have hC_bias : 0 < C_bias := mul_pos (div_pos (by positivity) (sub_pos.mpr hρ_lt1))
    (mul_pos zero_lt_two hC_err)
  have ⟨q₀, hq₀⟩ := hM
  have : Nonempty (StateSpace ξ) := ⟨(⟨q₀, hq₀⟩, 0)⟩
  refine ⟨ε₀, C_bias, hε₀, hC_bias, fun ε hε ↦ ?_⟩
  have hε_u_in : ε ∈ Ioc 0 ε_u := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  have hε_2_in : ε ∈ Ioc 0 ε_2 := ⟨hε.1, hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hε_h_in : ε ∈ Ioc 0 ε_h := ⟨hε.1, hε.2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hhot_ε := hhot ε hε_h_in
  have := hhot_ε.hot_isMarkov
  let P := replicaExchangeKernel V ξ τ ε P_cold (P_hot ε) K
  let P_hat := gramReplicaExchangeKernel V ξ τ ε P_cold (P_hot ε) K
  let R_ex := exactExchangeKernel V ξ τ ε
  let R_hat := gramExchangeKernel V ξ τ ε
  let Q := indepEvolutionKernel P_cold (P_hot ε) K
  have : IsMarkovKernel R_ex :=
    isMarkovKernel_exactExchangeKernel hξ hM hV.smooth.continuous ε hτ hreach hjac
  have : IsMarkovKernel R_hat :=
    isMarkovKernel_gramExchangeKernel hξ hM hV.smooth.continuous ε hτ hreach
  have : IsMarkovKernel Q := isMarkovKernel_indepEvolutionKernel P_cold (P_hot ε) K
  have : IsMarkovKernel P :=
    isMarkovKernel_replicaExchangeKernel hξ hM hV.smooth.continuous ε hτ hreach hjac
      P_cold (P_hot ε) K
  have : IsMarkovKernel P_hat :=
    isMarkovKernel_gramReplicaExchangeKernel hξ hM hV.smooth.continuous ε hτ hreach
      P_cold (P_hot ε) K
  have hint := integrable_exp_neg_of_isCompact hξ hM hM_comp hV.smooth.continuous
  have : IsProbabilityMeasure (manifoldTargetMeasure V ξ) :=
    isProbabilityMeasure_manifoldTargetMeasure hξ hM hV.smooth.continuous hint
  have : IsProbabilityMeasure (relaxedMeasure V ξ ε) :=
    isProbabilityMeasure_relaxedMeasure hV hξ.smooth.continuous hε.1
  let π₀ := jointTargetMeasure V ξ ε
  have : IsProbabilityMeasure π₀ := isProbabilityMeasure_jointTargetMeasure hξ hM hV hint hε.1
  obtain ⟨T_all, hTa_m, hTa_tub, hTa_t, hTa_mass, hTa_inv, hTa_push⟩ := htube ε hε_u_in
  let S_hot : Set (EuclideanSpace ℝ (Fin n)) := {y | W y ≤ R_s}
  have hS_hot_meas : MeasurableSet S_hot := hhot_ε.W_measurable measurableSet_Iic
  have hTa_sub_S : T_all ⊆ S_hot := fun x hx ↦
    (hW_ball x (tubularDomain_subset_closedBall hM hM_bdd (hTa_tub hx))).trans hWD_lt_Rs.le
  have hR_lb : ∀ z : StateSpace ξ, ∀ {B : Set (StateSpace ξ)}, MeasurableSet B →
      gramExchangeAcceptProb V ξ τ ε z * B.indicator 1 (manifoldExchangeMap ξ τ z) ≤
        R_hat z B := fun z B hB ↦ by
    rw [gramExchangeKernel_apply hξ hM hV.smooth.continuous ε hτ hreach z, add_apply, smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ hB]
    exact le_self_add
  have hmid := two_step_indep_minorized_of_invariant_on hξ hM hM_comp hV hε.1 hτ hreach hcold_inv
    hδ_s hhot_ε.hot_sublevel_minorized hc_α hTa_m hTa_sub_S hTa_t
    (fun z hz ↦ hTa_sub_S (hTa_inv z hz).2.1) hR_lb (fun z hz ↦ (hTa_inv z hz).1) hTa_push
  let U_S : Set (StateSpace ξ) := univ ×ˢ S_hot
  have hU_S_meas : MeasurableSet U_S := MeasurableSet.univ.prod hS_hot_meas
  have hπ_US_lb : ENNReal.ofReal c_mass_all ≤ π₀ U_S := by
    have hsub_u : (univ : Set (↥(implicitManifold ξ))) ×ˢ T_all ⊆ U_S :=
      prod_mono subset_rfl hTa_sub_S
    have hprod_eq : π₀ (univ ×ˢ T_all) = relaxedMeasure V ξ ε T_all := by
      simp [π₀, jointTargetMeasure_def, Measure.prod_prod, measure_univ, one_mul]
    exact hTa_mass.trans (hprod_eq ▸ measure_mono hsub_u)
  have hπ_US_pos : 0 < π₀ U_S := (ENNReal.ofReal_pos.mpr hcm_all).trans_le hπ_US_lb
  have hπ_US_ne_top : π₀ U_S ≠ ⊤ := (measure_lt_top _ _).ne
  let ν_S : Measure (StateSpace ξ) := (π₀ U_S)⁻¹ • π₀.restrict U_S
  have hν_S_prob : IsProbabilityMeasure ν_S := ⟨by
    rw [_root_.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter, smul_eq_mul,
      ENNReal.inv_mul_cancel hπ_US_pos.ne' hπ_US_ne_top]⟩
  let ν_ε : Measure (StateSpace ξ) := R_hat ∘ₘ ν_S
  have hν_ε_prob : IsProbabilityMeasure ν_ε := inferInstance
  have hmin2 : ∀ z₀ : StateSpace ξ, W z₀.2 ≤ R_s →
      ENNReal.ofReal δ_hat • ν_ε ≤ (P_hat ^ 2) z₀ := fun z₀ hz₀ ↦ by
    refine Measure.le_iff.mpr fun B hB ↦ ?_
    have hz₀_U : z₀ ∈ U_S := ⟨mem_univ _, hz₀⟩
    have hmid_ν : ∀ {S : Set (StateSpace ξ)}, MeasurableSet S →
        ENNReal.ofReal δ_hat * ν_S S ≤ (Q ∘ₖ (R_hat ∘ₖ Q)) z₀ S := by
      intro S hS
      have hmul_eq : ENNReal.ofReal δ_hat * ν_S S ≤
          ENNReal.ofReal δ_mid * π₀.restrict U_S S := by
        dsimp only [δ_hat, ν_S]
        rw [ENNReal.ofReal_mul hδ_mid.le, _root_.smul_apply, smul_eq_mul, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ bot_le
        calc ENNReal.ofReal c_mass_all * ((π₀ U_S)⁻¹ * π₀.restrict U_S S)
          _ ≤ π₀ U_S * ((π₀ U_S)⁻¹ * π₀.restrict U_S S) :=
              mul_le_mul_of_nonneg_right hπ_US_lb bot_le
          _ = π₀.restrict U_S S := by
              rw [← mul_assoc, ENNReal.mul_inv_cancel hπ_US_pos.ne' hπ_US_ne_top, one_mul]
      exact hmul_eq.trans (hmid z₀ hz₀_U hS)
    have hsq : (P_hat ^ 2 : Kernel (StateSpace ξ) (StateSpace ξ)) =
        R_hat ∘ₖ (Q ∘ₖ (R_hat ∘ₖ Q)) := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, Kernel.pow_add, pow_one]
      dsimp only [P_hat, R_hat, Q]
      rw [gramReplicaExchangeKernel_def, Kernel.comp_assoc]
    dsimp only [ν_ε]
    rw [_root_.smul_apply, smul_eq_mul, Measure.bind_apply hB R_hat.aemeasurable, ← smul_eq_mul,
      ← lintegral_smul_measure, hsq, Kernel.comp_apply' _ _ _ hB]
    exact lintegral_mono' (Measure.le_iff.mpr fun S hS ↦ hmid_ν hS) le_rfl
  let V_tot : StateSpace ξ → ℝ := fun z ↦ W z.2
  have hV_tot_meas : Measurable V_tot := hhot_ε.W_measurable.comp measurable_snd
  have hV_tot_nn : ∀ z, 0 ≤ V_tot z := fun z ↦ hW_nn z.2
  have hdrift1 : ∀ z : StateSpace ξ, Integrable (fun y : StateSpace ξ ↦ W y.2) (P_hat z) ∧
      ∫ y, W y.2 ∂(P_hat z) ≤ γ * W z.2 + (b + W_D) := fun z ↦
    gramReplicaExchange_drift_one_step hξ hM hV hτ hreach hhot_ε hM_bdd hW_D0 hW_ball z
  have hdrift2 : ∀ z : StateSpace ξ,
      Integrable (fun y : StateSpace ξ ↦ W y.2) ((P_hat ^ 2) z) ∧
        ∫ y, W y.2 ∂((P_hat ^ 2) z) ≤ γ ^ 2 * W z.2 + (γ + 1) * (b + W_D) := fun z ↦
    gramReplicaExchange_drift_two_step hξ hM hV hτ hreach hhot_ε hM_bdd hW_D0 hW_ball z
  obtain ⟨hc_pos, hlt_d, hdrift_sq⟩ := satisfiesUnivariateDrift_of_linear_drift hV_tot_meas
    hV_tot_nn hγ₂0 hγ₂1 hK₂0 hR₂ hdrift2
  let C_sq : Set (StateSpace ξ) := {z | V_tot z ≤ R_s}
  have hC_sq : MeasurableSet C_sq := hV_tot_meas measurableSet_Iic
  have hmin_sq : IsSmallSetDoeblinMinorized (P_hat ^ 2) C_sq δ_hat ν_ε :=
    isSmallSetDoeblinMinorized_iff.mpr ⟨hδ_hat.le, hν_ε_prob, fun z₀ hz₀ B hB ↦
      hmin2 z₀ hz₀ B⟩
  let K_C : ℝ := 1 + ((1 - γ₂) / ((1 - γ₂) * R_s - 2 * K₂)) * R_s
  obtain ⟨π_hat, ρ_sq, hπ_hat_prob, hπ_hat_sq_inv, hπ_hat_sq_uniq, hV_d_int, _, hρ_sq0, hρ_sq1,
      _, htv_sq_pt⟩ :=
    hdrift_sq.exists_tvDist_geometric_of_isSmallSetDoeblinMinorized hC_sq hmin_sq hδ_hat
      (K_C := K_C) (d := K_C)
      (fun z hz ↦ by dsimp [K_C]; linarith [mul_le_mul_of_nonneg_left hz hc_pos.le])
      (fun z hz ↦ by
        have hzgt : R_s < V_tot z := lt_of_not_ge (by simpa [C_sq] using hz)
        dsimp [K_C]; linarith [mul_le_mul_of_nonneg_left hzgt.le hc_pos.le])
      hlt_d
  have hP_hat_inv : P_hat.Invariant π_hat := by
    have hpow : (P_hat ^ 2 : Kernel (StateSpace ξ) (StateSpace ξ)) ∘ₘ (P_hat ∘ₘ π_hat) =
        P_hat ∘ₘ π_hat := by
      have hcomm : (P_hat ^ 2 : Kernel _ _) ∘ₖ P_hat = P_hat ∘ₖ (P_hat ^ 2) := by
        calc (P_hat ^ 2 : Kernel _ _) ∘ₖ P_hat
          _ = (P_hat ^ 2 : Kernel _ _) ∘ₖ (P_hat ^ 1) := by rw [pow_one]
          _ = P_hat ^ (2 + 1) := (Kernel.pow_add _ _ _).symm
          _ = P_hat ^ (1 + 2) := by rw [Nat.add_comm 2 1]
          _ = (P_hat ^ 1 : Kernel _ _) ∘ₖ (P_hat ^ 2) := Kernel.pow_add _ _ _
          _ = P_hat ∘ₖ (P_hat ^ 2) := by rw [pow_one]
      calc (P_hat ^ 2 : Kernel _ _) ∘ₘ (P_hat ∘ₘ π_hat)
        _ = ((P_hat ^ 2 : Kernel _ _) ∘ₖ P_hat) ∘ₘ π_hat := Measure.comp_assoc
        _ = (P_hat ∘ₖ (P_hat ^ 2)) ∘ₘ π_hat := by rw [hcomm]
        _ = P_hat ∘ₘ ((P_hat ^ 2 : Kernel _ _) ∘ₘ π_hat) := (Measure.comp_assoc).symm
        _ = P_hat ∘ₘ π_hat := by rw [hπ_hat_sq_inv.def]
    exact hπ_hat_sq_uniq (P_hat ∘ₘ π_hat) inferInstance (by simpa [Kernel.Invariant] using hpow)
  have hπ_hat_uniq : ∀ π' : Measure (StateSpace ξ), IsProbabilityMeasure π' →
      P_hat.Invariant π' → π' = π_hat := fun π' _ hπ' ↦
    hπ_hat_sq_uniq π' inferInstance (hπ'.pow 2)
  have hconv_z : ∀ z : StateSpace ξ, Tendsto
      (fun N : ℕ ↦ tvDist (((P_hat ^ N : Kernel (StateSpace ξ) (StateSpace ξ))) ∘ₘ Measure.dirac z)
        π_hat) atTop (𝓝 0) := fun z ↦ by
    have htv_pt_z : ∀ w : StateSpace ξ,
        Tendsto (fun m : ℕ ↦ tvDist (((P_hat ^ 2) ^ m) w) π_hat) atTop (𝓝 0) := fun w ↦ by
      have hlim : Tendsto (fun m : ℕ ↦ 2 * (ρ_sq ^ m *
          (1 + (1 + ((1 - γ₂) / ((1 - γ₂) * R_s - 2 * K₂)) * V_tot w) +
            (1 - γ₂ + ((1 - γ₂) / ((1 - γ₂) * R_s - 2 * K₂)) * K₂) / (1 - (γ₂ + 1) / 2))))
          atTop (𝓝 0) := by
        simpa only [zero_mul, mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one
          hρ_sq0 hρ_sq1).mul_const _).const_mul 2
      exact squeeze_zero (fun _ ↦ tvDist_nonneg) (fun m ↦ by linarith [htv_sq_pt w m]) hlim
    have htv_even : Tendsto (fun m : ℕ ↦ tvDist ((P_hat ^ (2 * m)) ∘ₘ Measure.dirac z) π_hat)
        atTop (𝓝 0) := by
      simpa only [← pow_mul, Measure.dirac_bind (Kernel.measurable _)] using htv_pt_z z
    have htv_odd : Tendsto (fun m : ℕ ↦ tvDist ((P_hat ^ (2 * m + 1)) ∘ₘ Measure.dirac z) π_hat)
        atTop (𝓝 0) := by
      have hcomp_pt : ∀ m : ℕ,
          (P_hat ^ (2 * m + 1)) ∘ₘ Measure.dirac z =
            ((P_hat ^ 2) ^ m : Kernel _ _) ∘ₘ (P_hat z) := by
        intro m
        have hpow_m : (P_hat ^ (2 * m) : Kernel _ _) = (P_hat ^ 2) ^ m := pow_mul P_hat 2 m
        rw [Kernel.pow_add, pow_one, hpow_m, ← Measure.comp_assoc,
          Measure.dirac_bind P_hat.measurable]
      simp_rw [hcomp_pt]
      exact tendsto_tvDist_pow_comp_of_forall_tendsto htv_pt_z (P_hat z)
    rw [Metric.tendsto_atTop] at htv_even htv_odd ⊢
    intro ε_tv hε_tv
    obtain ⟨N_e, hNe⟩ := htv_even ε_tv hε_tv
    obtain ⟨N_o, hNo⟩ := htv_odd ε_tv hε_tv
    refine ⟨2 * max N_e N_o + 1, fun N hN ↦ ?_⟩
    rcases Nat.even_or_odd N with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact hNe m (by omega) |> fun h ↦ by simpa [two_mul] using h
    · exact hNo m (by omega)
  refine ⟨π_hat, hπ_hat_prob, hP_hat_inv, hπ_hat_uniq, hconv_z, ?_⟩
  have hQ_inv : Q.Invariant π₀ := by
    rw [show π₀ = (manifoldTargetMeasure V ξ).prod (relaxedMeasure V ξ ε) from
      jointTargetMeasure_def _ _ _]
    exact indepEvolutionKernel_invariant hcold_inv hhot_ε.hot_reversible.invariant K
  have hP_inv : P.Invariant π₀ :=
    replicaExchangeKernel_invariant hξ hM hV hint hε.1 hτ hreach hjac K hcold_inv
      hhot_ε.hot_reversible.invariant
  have hV_pi0 : Integrable V_tot π₀ := by
    refine ⟨hV_tot_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hV_enorm : (fun z ↦ ‖V_tot z‖ₑ) = fun z ↦ ENNReal.ofReal (W z.2) := by
      ext z; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hV_tot_nn z)]
    have hW_enorm : (fun x ↦ ENNReal.ofReal (W x)) = fun x ↦ ‖W x‖ₑ := by
      ext x; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hW_nn x)]
    have hmeas_w : Measurable (fun z : StateSpace ξ ↦ ENNReal.ofReal (W z.2)) :=
      ENNReal.measurable_ofReal.comp (hhot_ε.W_measurable.comp measurable_snd)
    rw [hV_enorm]
    dsimp only [π₀]
    rw [jointTargetMeasure_def, MeasureTheory.lintegral_prod _ hmeas_w.aemeasurable]
    dsimp only
    rw [lintegral_const, measure_univ, mul_one, hW_enorm]
    exact hhot_ε.W_integrable.hasFiniteIntegral
  have hV_pihat : Integrable V_tot π_hat := by
    have heq : V_tot = fun z ↦ (((1 - γ₂) / ((1 - γ₂) * R_s - 2 * K₂))⁻¹ *
        ((1 + ((1 - γ₂) / ((1 - γ₂) * R_s - 2 * K₂)) * V_tot z) - 1)) := by
      ext z; rw [add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
    rw [heq]
    exact (hV_d_int.sub (integrable_const 1)).const_mul _
  have hD_meas : MeasurableSet (manifoldInvolutiveTube ξ τ) :=
    measurableSet_manifoldInvolutiveTube hξ hM hτ hreach
  have hD_V : ∀ z ∈ manifoldInvolutiveTube ξ τ, V_tot z ≤ W_D := fun z hz ↦ by
    have hxt : z.2 ∈ tubularDomain (implicitManifold ξ) τ :=
      (mem_involutiveTube_iff.mp (mem_manifoldInvolutiveTube_iff.mp hz)).2.1
    exact hW_ball z.2 (tubularDomain_subset_closedBall hM hM_bdd hxt)
  have hout : ∀ z ∉ manifoldInvolutiveTube ξ τ,
      R_hat z = Measure.dirac z ∧ R_ex z = Measure.dirac z := fun z hz ↦
    ⟨gramExchangeKernel_apply_not_mem hξ hM hV.smooth.continuous ε hτ hreach hz,
      exactExchangeKernel_apply_not_mem hξ hM hV.smooth.continuous ε hτ hreach hjac hz⟩
  have hin : ∀ z ∈ manifoldInvolutiveTube ξ τ,
      R_hat z (manifoldInvolutiveTube ξ τ)ᶜ = 0 ∧
        R_ex z (manifoldInvolutiveTube ξ τ)ᶜ = 0 := fun z hz ↦ by
    have hSz : manifoldExchangeMap ξ τ z ∈ manifoldInvolutiveTube ξ τ :=
      manifoldExchangeMap_mem_manifoldInvolutiveTube hξ hM hτ hreach hz
    have hS0 : Measure.dirac (manifoldExchangeMap ξ τ z) (manifoldInvolutiveTube ξ τ)ᶜ = 0 := by
      rw [Measure.dirac_apply' _ hD_meas.compl, indicator_of_notMem (by simp [hSz])]
    have hz0 : Measure.dirac z (manifoldInvolutiveTube ξ τ)ᶜ = 0 := by
      rw [Measure.dirac_apply' _ hD_meas.compl, indicator_of_notMem (by simp [hz])]
    refine ⟨?_, ?_⟩
    · rw [gramExchangeKernel_apply hξ hM hV.smooth.continuous ε hτ hreach z, add_apply,
        smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hS0, hz0, mul_zero, mul_zero, add_zero]
    · rw [exactExchangeKernel_apply hξ hM hV.smooth.continuous ε hτ hreach hjac z, add_apply,
        smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hS0, hz0, mul_zero, mul_zero, add_zero]
  have hpert := hairer_mattingly_perturbation_tvDist_le
    (replicaExchangeKernel_def V ξ τ ε P_cold (P_hot ε) K)
    (gramReplicaExchangeKernel_def V ξ τ ε P_cold (P_hot ε) K)
    hQ_inv hP_inv hP_hat_inv hV_tot_nn hV_pi0 hV_pihat hγ0 (add_nonneg hb0 hW_D0)
    hγ₂0 hγ₂1 hK₂0 hR₂ hδ_hat hdrift1 hdrift2
    (fun z hz ↦ hmin2 z (by simpa [V_tot] using hz)) hD_meas hW_D0 hD_V hout hin
  have htv_ex := (tvDist_gramExchange_exactExchange_comp_le hξ hM hM_comp hV hε.1 hτ hreach
    hjac).trans (mul_le_mul_of_nonneg_left (herr_bd ε hε_2_in) zero_le_two)
  calc tvDist π_hat π₀
    _ ≤ (4 * M₀ / (1 - ρ)) * tvDist (R_hat ∘ₘ π₀) (R_ex ∘ₘ π₀) := hpert
    _ ≤ (4 * M₀ / (1 - ρ)) * (2 * (C_err * Real.sqrt ε)) :=
        mul_le_mul_of_nonneg_left htv_ex (div_nonneg (by positivity) (sub_pos.mpr hρ_lt1).le)
    _ = C_bias * Real.sqrt ε := by simp only [C_bias]; ring

end Theorem45Drift

end Papers.arxiv_2604_22055
