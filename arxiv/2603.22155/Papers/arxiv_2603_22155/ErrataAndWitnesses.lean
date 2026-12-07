module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhankun Luo, M. Berk Sahin, Antesh
   Upadhyay, Behzad Sharif, Abolfazl Hashemi, "RAMPAGE: RAndomized Mid-Point for debiAsed
   Gradient Extrapolation", arXiv:2603.22155 (v2), https://arxiv.org/abs/2603.22155. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2603_22155.EstimationError
public import Papers.arxiv_2603_22155.MinMaxDeterministic
public import Papers.arxiv_2603_22155.MinMaxStochastic
public import Papers.arxiv_2603_22155.RampagePlusRootFinding
public import Papers.arxiv_2603_22155.RampageRootFinding
public import Papers.arxiv_2603_22155.ScaledIntegration
public import Papers.arxiv_2603_22155.VariationalInequality

import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Positivity

/-!
# Divergence Counterexamples and Joint Non-Vacuity Witnesses

Machine-checked genuine-carrier counterexamples documenting the remaining mathematical discrepancies
in `arXiv.tex` (`arXiv:2603.22155v2`), together with joint
non-vacuity witnesses verifying that every theorem family's standing hypotheses are jointly
satisfiable on non-degenerate operators, constrained VIs, rotational saddle games, and noisy
stochastic first-order oracles.

## Main declarations

- **Concrete models**: `rotOp`, `noisyBilinearFhat`.
- **Counterexamples**: `erratum_thm2_missing_eta_sq`, `erratum_thm8_missing_eta_sq`,
  `erratum_prop3_missing_d3f`.
- **Joint non-vacuity witnesses**: `witness_esrmp_cocoercive`, `witness_es_rmp_convergence`,
  `witness_rampage_alpha_monotone`, `witness_rampagePlus_root_finding`,
  `witness_variational_inequality`, `witness_minmax_deterministic`, `witness_minmax_stochastic`,
  `witness_asymptotics_and_scale`.

## Source correspondence

Read against `arXiv.tex` (`arXiv:2603.22155v2`):
- `witness_esrmp_cocoercive`, `witness_es_rmp_convergence`, `witness_rampage_alpha_monotone`:
  joint satisfiability of Appendix E.1 (Theorems 7–9: `thm:esrmp_cocoercive`,
  `thm:es_rmp_convergence`, `thm:rampage_alpha_monotone`) and Section 3.1 Remark 2
  (`rem:alpha_rampage`).
- `witness_rampagePlus_root_finding`: joint satisfiability of Section 3.1 (Theorems 1–3:
  `thm:esramp_cocoercive`, `thm:es_ramp_general`, `thm:rampage_plus_alpha_monotone`).
- `witness_variational_inequality`: joint satisfiability of Section 3.2 and Appendix E.2
  (Theorem 4 `thm:cp_ramp_monotone`, Corollary 1 `cor:best_iterate_gap`, Theorem 10
  `thm:cp_rmp_monotone`, Corollary 2 `cor:cp_rmp_gap`).
- `witness_minmax_deterministic`, `witness_minmax_stochastic`: joint satisfiability of Section 3.3
  and Appendix E.3 (Theorems 5–6 `thm:ergodic_esramp`, `thm:sfo_ergodic_rampage_plus`;
  Theorems 11–12 `thm:ergodic_esrmp`, `thm:sfo_ergodic_rampage`).
- `witness_asymptotics_and_scale`: joint satisfiability of Section 1.2 Proposition 1
  (`prop:estimation_error1`) and Appendices C–D (`prop:estimation_error`, `app:scale`).

## Source divergence notes

Each `erratum_*` theorem disproves a compiled display in `arXiv.tex` (`arXiv:2603.22155v2`):
- `erratum_thm2_missing_eta_sq`: Theorem 2 (`thm:es_ramp_general`, line 289; cf. proof line 875).
- `erratum_thm8_missing_eta_sq`: Theorem 8 (`thm:es_rmp_convergence`, line 664 & proof line 1274).
- `erratum_prop3_missing_d3f`: Proposition 3 (`prop:estimation_error`, `eq:error_comparison` at
  line 522 & proof lines 551, 564).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace RealInnerProductSpace ENNReal

namespace Papers.arxiv_2603_22155

section SharedModelHelpers

private noncomputable def unifZeroOne : Measure ℝ :=
  TauCeti.Probability.uniformMeasure 0 1

private lemma instUnifProb : IsProbabilityMeasure unifZeroOne :=
  TauCeti.Probability.isProbabilityMeasure_uniformMeasure_zero_one

private noncomputable def unifSeqMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ unifZeroOne)

private lemma instUnifSeqProb : IsProbabilityMeasure unifSeqMeasure := by
  have : IsProbabilityMeasure unifZeroOne := instUnifProb
  change IsProbabilityMeasure (Measure.infinitePi (fun _ : ℕ ↦ unifZeroOne))
  infer_instance

private lemma unifSeq_indep :
    iIndepFun (fun i (ω : ℕ → ℝ) ↦ ω i) unifSeqMeasure := by
  have : IsProbabilityMeasure unifZeroOne := instUnifProb
  exact ProbabilityTheory.iIndepFun_infinitePi (P := fun _ ↦ unifZeroOne) fun _ ↦ measurable_id

private lemma unifSeq_hasLaw (i : ℕ) :
    HasLaw (fun (ω : ℕ → ℝ) ↦ ω i) unifZeroOne unifSeqMeasure := by
  have : IsProbabilityMeasure unifZeroOne := instUnifProb
  exact ⟨(measurable_pi_apply i).aemeasurable,
    Measure.infinitePi_map_eval (fun _ ↦ unifZeroOne) i⟩

/-- Planar `90°` rotation operator `rotOp (x, y) = (-y, x)` on `WithLp 2 (ℝ × ℝ)`:
`1`-Lipschitz, monotone, and skew-adjoint (not co-coercive). -/
@[expose]
def rotOp (p : WithLp 2 (ℝ × ℝ)) : WithLp 2 (ℝ × ℝ) :=
  WithLp.toLp 2 (-p.snd, p.fst)

private lemma rotOp_lipschitz : IsLipschitzOp 1 rotOp := by
  refine ⟨zero_lt_one, fun p q ↦ ?_⟩
  rw [one_mul]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  simp only [rotOp, WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd,
    WithLp.toLp_fst, WithLp.toLp_snd, Real.norm_eq_abs, sq_abs]
  exact le_of_eq (by ring)

private lemma rotOp_monotone : IsMonotoneOp rotOp := by
  rw [isMonotoneOp_iff]
  intro p q
  rw [WithLp.prod_inner_apply]
  simp only [rotOp, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub,
    WithLp.fst, WithLp.snd, RCLike.inner_apply, conj_trivial]
  exact le_of_eq (by ring)

private lemma rotOp_not_cocoercive {μ : ℝ} (hμ : 0 < μ) : ¬ IsCocoerciveOp μ rotOp := by
  rw [isCocoerciveOp_iff]
  rintro ⟨_, hc⟩
  have h := hc (WithLp.toLp 2 (1, 0)) 0
  have h0 : (0 : WithLp 2 (ℝ × ℝ)).fst = 0 ∧ (0 : WithLp 2 (ℝ × ℝ)).snd = 0 := ⟨rfl, rfl⟩
  rw [WithLp.prod_inner_apply, WithLp.prod_norm_sq_eq_of_L2] at h
  simp only [rotOp, WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd,
    h0.1, h0.2, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs] at h
  norm_num at h
  linarith

private lemma rotOp_norm_sq (p : WithLp 2 (ℝ × ℝ)) : ‖rotOp p‖ ^ 2 = ‖p‖ ^ 2 := by
  simp only [rotOp, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd,
    Real.norm_eq_abs, sq_abs]
  ring

private lemma rotOp_norm (p : WithLp 2 (ℝ × ℝ)) : ‖rotOp p‖ = ‖p‖ :=
  le_antisymm (le_of_sq_le_sq (rotOp_norm_sq p).le (norm_nonneg _))
    (le_of_sq_le_sq (rotOp_norm_sq p).symm.le (norm_nonneg _))

private lemma rotOp_add (p q : WithLp 2 (ℝ × ℝ)) : rotOp (p + q) = rotOp p + rotOp q := by
  apply WithLp.ofLp_injective (p := 2)
  ext <;> simp [rotOp, add_comm]

private lemma rotOp_smul (c : ℝ) (p : WithLp 2 (ℝ × ℝ)) : rotOp (c • p) = c • rotOp p := by
  apply WithLp.ofLp_injective (p := 2)
  ext <;> simp [rotOp]

private noncomputable def rotOpCLM : WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ) :=
  { toLinearMap :=
      { toFun := rotOp
        map_add' := rotOp_add
        map_smul' := rotOp_smul }
    cont := rotOp_lipschitz.continuous }

private lemma rotOpCLM_adjoint : rotOpCLM.adjoint = -rotOpCLM := by
  rw [ContinuousLinearMap.ext_iff]
  intro p
  rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq]
  set q := rotOpCLM.adjoint p - (-rotOpCLM) p
  have h1 : ⟪q, q⟫_ℝ = ⟪rotOpCLM.adjoint p, q⟫_ℝ + ⟪rotOpCLM p, q⟫_ℝ := by
    change ⟪rotOpCLM.adjoint p - (-rotOpCLM p), q⟫_ℝ = _
    rw [sub_neg_eq_add, inner_add_left]
  have h2 : ⟪rotOpCLM.adjoint p, q⟫_ℝ = ⟪p, rotOp q⟫_ℝ :=
    ContinuousLinearMap.adjoint_inner_left rotOpCLM q p
  have h3 : ⟪p, rotOp q⟫_ℝ + ⟪rotOp p, q⟫_ℝ = 0 := by
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    simp only [rotOp, WithLp.ofLp_toLp, WithLp.fst, WithLp.snd, RCLike.inner_apply, conj_trivial]
    ring
  rw [h1, h2]
  exact h3

private lemma rotOp_alphaSymmetric : IsAlphaSymmetricLipschitz 1 1 (1 / 2) rotOp := by
  refine isAlphaSymmetricLipschitz_of_continuous zero_le_one zero_le_one
    ⟨by norm_num, by norm_num⟩ rotOp_lipschitz.continuous fun x y ↦ ?_
  have hs_nn : 0 ≤ sSup ((fun γ : ℝ ↦ ‖rotOp (γ • x + (1 - γ) • y)‖ ^ (1 / 2 : ℝ)) ''
      Set.Icc 0 1) :=
    Real.sSup_nonneg fun _ ⟨_, _, hγ⟩ ↦ by rw [← hγ]; positivity
  have hlip := rotOp_lipschitz.norm_sub_le x y
  rw [one_mul] at hlip
  nlinarith [norm_nonneg (x - y)]

private lemma alpha_half_unit_consts :
    prop1K0 1 (1 / 2) = Real.sqrt 2 + 1 ∧
      prop1K1 1 (1 / 2) = Real.sqrt 2 ∧
      prop1K2 1 (1 / 2) = Real.sqrt 2 * Real.sqrt 3 / 2 ∧
      alphaC 1 (1 / 2) = Real.sqrt 2 + Real.sqrt 2 * Real.sqrt 3 := by
  have hsq2 : (2 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt 2 := (Real.sqrt_eq_rpow 2).symm
  have hsq3 : (3 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt 3 := (Real.sqrt_eq_rpow 3).symm
  have hK0 : prop1K0 1 (1 / 2) = Real.sqrt 2 + 1 := by
    rw [prop1K0_def, show ((1 / 2 : ℝ) ^ 2 / (1 - 1 / 2)) = 1 / 2 by norm_num, hsq2, one_mul]
  have hK1 : prop1K1 1 (1 / 2) = Real.sqrt 2 := by
    rw [prop1K1_def, show ((1 / 2 : ℝ) ^ 2 / (1 - 1 / 2)) = 1 / 2 by norm_num, hsq2, one_mul]
  have hK2 : prop1K2 1 (1 / 2) = Real.sqrt 2 * Real.sqrt 3 / 2 := by
    rw [prop1K2_def, Real.one_rpow, one_mul,
      show ((1 / 2 : ℝ) ^ 2 / (1 - 1 / 2)) = 1 / 2 by norm_num,
      show ((1 / 2 : ℝ) / (1 - 1 / 2)) = 1 by norm_num,
      show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, hsq2, hsq3, Real.rpow_one]
    ring
  have hC : alphaC 1 (1 / 2) = Real.sqrt 2 + Real.sqrt 2 * Real.sqrt 3 := by
    rw [alphaC_def, hK1, hK2, show ((1 / 2 : ℝ) / (1 - 1 / 2)) = 1 by norm_num, Real.rpow_one]
    ring
  exact ⟨hK0, hK1, hK2, hC⟩

private lemma alpha_half_unit_nu_bounds {ν : ℝ} (hν : ν ≤ 1 / 100) :
    ν ≤ min (alphaC 1 (1 / 2) / (8 * (alphaC 1 (1 / 2) + prop1K1 1 (1 / 2))))
        (alphaC 1 (1 / 2) *
          (1 / (8 * (alphaC 1 (1 / 2) - prop1K1 1 (1 / 2)))) ^ (1 - (1 / 2 : ℝ))) ∧
      ν ≤ min (Real.sqrt 6 * alphaC 1 (1 / 2) / (16 * (alphaC 1 (1 / 2) + prop1K1 1 (1 / 2))))
        (alphaC 1 (1 / 2) *
          (Real.sqrt 6 / (16 * (alphaC 1 (1 / 2) - prop1K1 1 (1 / 2)))) ^ (1 - (1 / 2 : ℝ))) := by
  obtain ⟨_, hK1, _, hC⟩ := alpha_half_unit_consts
  have hs2_lo : (1 : ℝ) < Real.sqrt 2 :=
    lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg 2) (by rw [Real.sq_sqrt zero_le_two]; norm_num)
  have hs2_hi : Real.sqrt 2 < 3 / 2 :=
    lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [Real.sq_sqrt zero_le_two]; norm_num)
  have hs3_lo : (3 / 2 : ℝ) < Real.sqrt 3 :=
    lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg 3) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  have hs3_hi : Real.sqrt 3 < 2 :=
    lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  have hs6_lo : (2 : ℝ) < Real.sqrt 6 :=
    lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg 6) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  have hC_lo : (5 / 2 : ℝ) < alphaC 1 (1 / 2) := by rw [hC]; nlinarith
  have hC_hi : alphaC 1 (1 / 2) < 9 / 2 := by rw [hC]; nlinarith
  have hCK_lo : (3 / 2 : ℝ) < alphaC 1 (1 / 2) - prop1K1 1 (1 / 2) := by rw [hC, hK1]; nlinarith
  have hCK_hi : alphaC 1 (1 / 2) - prop1K1 1 (1 / 2) < 3 := by rw [hC, hK1]; nlinarith
  have hsum_pos : 0 < alphaC 1 (1 / 2) + prop1K1 1 (1 / 2) := by rw [hC, hK1]; positivity
  have hb1 : (1 / 100 : ℝ) ≤ alphaC 1 (1 / 2) / (8 * (alphaC 1 (1 / 2) + prop1K1 1 (1 / 2))) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hb2 : (1 / 100 : ℝ) ≤ alphaC 1 (1 / 2) *
      (1 / (8 * (alphaC 1 (1 / 2) - prop1K1 1 (1 / 2)))) ^ (1 - (1 / 2 : ℝ)) := by
    rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    have hsqrt_gt : (1 / 5 : ℝ) ≤ Real.sqrt (1 / (8 * (alphaC 1 (1 / 2) - prop1K1 1 (1 / 2)))) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    nlinarith
  have hb3 : (1 / 100 : ℝ) ≤
      Real.sqrt 6 * alphaC 1 (1 / 2) / (16 * (alphaC 1 (1 / 2) + prop1K1 1 (1 / 2))) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hb4 : (1 / 100 : ℝ) ≤ alphaC 1 (1 / 2) *
      (Real.sqrt 6 / (16 * (alphaC 1 (1 / 2) - prop1K1 1 (1 / 2)))) ^ (1 - (1 / 2 : ℝ)) := by
    rw [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    have hsqrt_gt :
        (1 / 5 : ℝ) ≤ Real.sqrt (Real.sqrt 6 / (16 * (alphaC 1 (1 / 2) - prop1K1 1 (1 / 2)))) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    nlinarith
  exact ⟨hν.trans (le_min hb1 hb2), hν.trans (le_min hb3 hb4)⟩

private lemma bilinear_convex (y : ℝ) : ConvexOn ℝ Set.univ (fun x : ℝ ↦ x * y) :=
  ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by dsimp only [smul_eq_mul]; ring_nf; rfl⟩

private lemma bilinear_concave (x : ℝ) : ConcaveOn ℝ Set.univ (fun y : ℝ ↦ x * y) :=
  ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by dsimp only [smul_eq_mul]; ring_nf; rfl⟩

private lemma bilinear_dx (x y : ℝ) : HasFDerivAt (fun x' : ℝ ↦ x' * y) (innerSL ℝ y) x := by
  have hd := ((hasDerivAt_id x).mul_const y).hasFDerivAt
  rwa [show ContinuousLinearMap.toSpanSingleton ℝ (1 * y) = innerSL ℝ y from
    ContinuousLinearMap.ext fun t ↦ by simp [innerSL_apply_apply, mul_comm]] at hd

private lemma bilinear_dy (x y : ℝ) : HasFDerivAt (fun y' : ℝ ↦ x * y') (innerSL ℝ x) y := by
  have hd := ((hasDerivAt_id y).const_mul x).hasFDerivAt
  rwa [show ContinuousLinearMap.toSpanSingleton ℝ (x * 1) = innerSL ℝ x from
    ContinuousLinearMap.ext fun t ↦ by simp [innerSL_apply_apply]] at hd

private lemma bilinear_saddle_lipschitz : IsLipschitzOp 1
    (Optimization.saddleGradOp (fun (_ : ℝ) (y : ℝ) ↦ y) (fun (x : ℝ) (_ : ℝ) ↦ x)) := by
  refine ⟨zero_lt_one, fun p q ↦ ?_⟩
  rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg _)
  simp only [WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd,
    Optimization.saddleGradOp_fst, Optimization.saddleGradOp_snd, Real.norm_eq_abs, sq_abs]
  exact le_of_eq (by ring)

/-- Noisy unbiased variance-`1/3 ≤ 1` stochastic first-order oracle on the bilinear saddle
game `f(x, y) = x * y` driven by `ξ ~ Unif([0, 1])`. -/
@[expose]
def noisyBilinearFhat (p : WithLp 2 (ℝ × ℝ)) (ξ : ℝ) : WithLp 2 (ℝ × ℝ) :=
  Optimization.saddleGradOp (fun (_ : ℝ) (y : ℝ) ↦ y) (fun (x : ℝ) (_ : ℝ) ↦ x) p +
    WithLp.toLp 2 (2 * ξ - 1, 0)

private lemma noisyBilinearFhat_sfo :
    IsStochasticFirstOrderOracle noisyBilinearFhat
      (Optimization.saddleGradOp (fun (_ : ℝ) (y : ℝ) ↦ y) (fun (x : ℝ) (_ : ℝ) ↦ x))
      unifZeroOne 1 := by
  let F := Optimization.saddleGradOp (fun (_ : ℝ) (y : ℝ) ↦ y) (fun (x : ℝ) (_ : ℝ) ↦ x)
  have hcont : Continuous (Function.uncurry noisyBilinearFhat) := by
    have h1 : Continuous (fun q : WithLp 2 (ℝ × ℝ) × ℝ ↦ F q.1) :=
      bilinear_saddle_lipschitz.continuous.comp continuous_fst
    have h2 : Continuous (fun q : WithLp 2 (ℝ × ℝ) × ℝ ↦ WithLp.toLp 2 (2 * q.2 - 1, (0 : ℝ))) :=
      (WithLp.homeomorphProd 2 ℝ ℝ).continuous_symm.comp
        (((continuous_const.mul continuous_snd).sub continuous_const).prodMk continuous_const)
    exact h1.add h2
  have hdev_sq : ∀ θ ξ, ‖noisyBilinearFhat θ ξ - F θ‖ ^ 2 = (2 * ξ - 1) ^ 2 := fun θ ξ ↦ by
    simp [noisyBilinearFhat, F]
  have hdev_int : ∀ θ, Integrable (fun ξ ↦ ‖noisyBilinearFhat θ ξ - F θ‖ ^ 2) unifZeroOne :=
    fun θ ↦ by
      simp_rw [hdev_sq]
      exact TauCeti.Probability.integrable_uniformMeasure
        ((((continuous_const.mul continuous_id).sub continuous_const).pow 2).continuousOn
          |>.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
  have h_unb : ∀ θ, ∫ ξ, noisyBilinearFhat θ ξ ∂unifZeroOne = F θ := fun θ ↦ by
    have : IsProbabilityMeasure unifZeroOne := instUnifProb
    let e₁ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, 0)
    have hsm : ∀ ξ : ℝ, noisyBilinearFhat θ ξ = F θ + (2 * ξ - 1) • e₁ := fun ξ ↦ by
      apply WithLp.ofLp_injective (p := 2)
      ext <;> simp [noisyBilinearFhat, F, e₁]
    have hint1 : Integrable (fun _ : ℝ ↦ F θ) unifZeroOne := integrable_const _
    have hint2 : Integrable (fun ξ : ℝ ↦ (2 * ξ - 1) • e₁) unifZeroOne :=
      (TauCeti.Probability.integrable_uniformMeasure
        (((continuous_const.mul continuous_id).sub continuous_const).continuousOn
          |>.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)).smul_const e₁
    simp_rw [hsm]
    rw [integral_add hint1 hint2, integral_const, probReal_univ, one_smul, integral_smul_const]
    have hmean : ∫ ξ : ℝ, (2 * ξ - 1) ∂unifZeroOne = 0 := by
      have heq : (fun ξ : ℝ ↦ 2 * ξ - 1) = fun ξ ↦ -1 + 2 * ξ + 0 * ξ ^ 2 + 0 * ξ ^ 3 +
          0 * ξ ^ 4 := funext fun _ ↦ by ring
      rw [heq]; unfold unifZeroOne; rw [integral_uniform_poly4]; norm_num
    rw [hmean, zero_smul, add_zero]
  have hvar : ∀ θ, ∫ ξ, ‖noisyBilinearFhat θ ξ - F θ‖ ^ 2 ∂unifZeroOne ≤ 1 ^ 2 := fun θ ↦ by
    simp_rw [hdev_sq]
    have heq : (fun ξ : ℝ ↦ (2 * ξ - 1) ^ 2) = fun ξ ↦
        1 + (-4) * ξ + 4 * ξ ^ 2 + 0 * ξ ^ 3 + 0 * ξ ^ 4 := funext fun _ ↦ by ring
    rw [heq]; unfold unifZeroOne; rw [integral_uniform_poly4]; norm_num
  exact ⟨zero_le_one, hcont.stronglyMeasurable, hdev_int, h_unb, hvar⟩

end SharedModelHelpers

section ErrataCounterexamples

/-- Counterexample showing that omitting `η²` from the Theorem 2 RAMPAGE+ convergence denominator
(`thm:es_ramp_general`, `arXiv.tex` line 289; cf. proof line 875) breaks the squared-norm bound on
`F(x) = x` (`L = 1`, `ρ = 0`, `η = 1/10`, `u ≡ 1/2`, `k = 1`). -/
theorem erratum_thm2_missing_eta_sq :
    let F : ℝ → ℝ := fun x ↦ x
    let L : ℝ := 1; let ρ : ℝ := 0; let η : ℝ := 1 / 10; let θ₀ : ℝ := 1; let θStar : ℝ := 0
    let k : ℕ := 1; let u : ℕ → ℝ := fun _ ↦ 1 / 2
    let θ := rampagePlusSeq F (fun _ ↦ η) u θ₀
    IsLipschitzOp L F ∧ IsCohypomonotoneOp ρ F ∧ F θStar = 0 ∧
      0 < rampagePlusCohypoConst L ρ η ∧ (∀ t, u t ∈ Set.Icc (0 : ℝ) 1) ∧
      ¬ (((k + 1 : ℕ) : ℝ)⁻¹ * ∑ l ∈ Finset.range (k + 1), ‖F (θ l)‖ ^ 2 ≤
          ‖θ₀ - θStar‖ ^ 2 / (rampagePlusCohypoConst L ρ η * ((k : ℝ) + 1))) := by
  intro F L ρ η θ₀ θStar k u θ
  have hLip : IsLipschitzOp L F := ⟨zero_lt_one, fun x y ↦ by rw [one_mul]⟩
  have hCohypo : IsCohypomonotoneOp ρ F :=
    (isMonotoneOp_iff.mpr fun _ _ ↦ real_inner_self_nonneg).isCohypomonotoneOp_zero
  have hC : rampagePlusCohypoConst L ρ η = 69 / 100 := by
    rw [rampagePlusCohypoConst_def]; norm_num [L, ρ, η]
  refine ⟨hLip, hCohypo, rfl, by rw [hC]; norm_num, fun _ ↦ ⟨by norm_num, by norm_num⟩, ?_⟩
  have h0 : θ 0 = 1 := rfl
  have h1 : θ 1 = 91 / 100 := by
    dsimp only [θ]
    rw [rampagePlusSeq_succ, rampagePlusSeq_zero, rampagePlusStep_apply,
      rampagePlusField_apply, rampagePlusAntiMid_apply, rampageMid_apply]
    norm_num [F, η, u]
  rw [hC, Finset.sum_range_succ, Finset.sum_range_one, h0, h1]
  norm_num [F, θ₀, θStar, k]

/-- Counterexample showing that omitting the `η²` factor from the Theorem 8 RAMPAGE convergence
denominator (`thm:es_rmp_convergence`, `arXiv.tex` line 664 & proof line 1274) breaks the bound
on `F(x) = x` (`L = 1`, `ρ = 0`, `η = 1/10`, `k = 2`). -/
theorem erratum_thm8_missing_eta_sq :
    let F : ℝ → ℝ := fun x ↦ x
    let L : ℝ := 1; let ρ : ℝ := 0; let η : ℝ := 1 / 10; let θ₀ : ℝ := 1; let θStar : ℝ := 0
    let k : ℕ := 2
    let θ := fun t (ω : ℕ → ℝ) ↦ rampageSeq F (fun _ ↦ η) (fun i ↦ ω i) θ₀ t
    IsLipschitzOp L F ∧ IsCohypomonotoneOp ρ F ∧ F θStar = 0 ∧ 0 < rampageCohypoConst L ρ η ∧
      ¬ (((k : ℝ) + 1)⁻¹ * ∑ l ∈ Finset.range (k + 1),
        ∫ ω, ‖F (θ l ω)‖ ^ 2
          ∂Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1) ≤
          ‖θ₀ - θStar‖ ^ 2 / (rampageCohypoConst L ρ η * ((k : ℝ) + 1))) := by
  intro F L ρ η θ₀ θStar k θ
  have hLip : IsLipschitzOp L F := ⟨zero_lt_one, fun x y ↦ by rw [one_mul]⟩
  have hCohypo : IsCohypomonotoneOp ρ F :=
    (isMonotoneOp_iff.mpr fun _ _ ↦ real_inner_self_nonneg).isCohypomonotoneOp_zero
  have hC : rampageCohypoConst L ρ η = 46 / 100 := by
    rw [rampageCohypoConst_def]; norm_num [L, ρ, η]
  refine ⟨hLip, hCohypo, rfl, by rw [hC]; norm_num, fun hle ↦ ?_⟩
  have : IsProbabilityMeasure unifZeroOne := instUnifProb
  have : IsProbabilityMeasure unifSeqMeasure := instUnifSeqProb
  have hint := fun t ↦ (thm_es_rmp_monotone (isMonotoneOp_iff.mpr fun _ _ ↦
    real_inner_self_nonneg) hLip rfl (by norm_num : 0 < η)
    (by
      rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 4 * L)]
      have : (η * (4 * L)) ^ 2 < Real.sqrt 2 ^ 2 := by
        rw [Real.sq_sqrt zero_le_two]; norm_num [L, η]
      exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg 2) this)
    unifSeq_indep unifSeq_hasLaw θ₀ k).2.1 t
  have hae : ∀ᵐ ω ∂unifSeqMeasure, ∀ t ∈ Finset.range (k + 1), ω t ∈ Set.Icc (0 : ℝ) 1 :=
    (ae_ball_iff (Finset.range (k + 1)).countable_toSet).mpr fun i _ ↦
      ae_mem_Icc_of_hasLaw_uniformMeasure (unifSeq_hasLaw i)
  have hae_bd : ∀ᵐ ω ∂unifSeqMeasure, (24661 / 10000 : ℝ) ≤
      ∑ l ∈ Finset.range (k + 1), ‖F (θ l ω)‖ ^ 2 := hae.mono fun ω hω ↦ by
    have hu0 := hω 0 (Finset.mem_range.mpr (by omega))
    have hu1 := hω 1 (Finset.mem_range.mpr (by omega))
    have h0 : θ 0 ω = 1 := rfl
    have h1 : (9 / 10 : ℝ) ≤ θ 1 ω := by
      change (9 / 10 : ℝ) ≤ rampageStep F η (ω 0) (θ 0 ω)
      rw [rampageStep_apply, h0]; dsimp only [F, η]; simp only [smul_eq_mul]
      nlinarith [hu0.1, hu0.2]
    have h2 : (81 / 100 : ℝ) ≤ θ 2 ω := by
      change (81 / 100 : ℝ) ≤ rampageStep F η (ω 1) (θ 1 ω)
      rw [rampageStep_apply]; dsimp only [F, η]; simp only [smul_eq_mul]
      nlinarith [h1, hu1.1, hu1.2]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [F, Real.norm_eq_abs, sq_abs, h0]; nlinarith
  have hsum_ge : (24661 / 10000 : ℝ) ≤
      ∫ ω, ∑ l ∈ Finset.range (k + 1), ‖F (θ l ω)‖ ^ 2 ∂unifSeqMeasure := by
    simpa [integral_const] using integral_mono_ae (integrable_const _)
      (integrable_finsetSum _ fun l _ ↦ hint l) hae_bd
  rw [integral_finsetSum _ fun l _ ↦ hint l] at hsum_ge
  change ((k : ℝ) + 1)⁻¹ * ∑ l ∈ Finset.range (k + 1),
      ∫ ω, ‖F (θ l ω)‖ ^ 2 ∂unifSeqMeasure ≤
    ‖θ₀ - θStar‖ ^ 2 / (rampageCohypoConst L ρ η * ((k : ℝ) + 1)) at hle
  dsimp only [θ, F] at hsum_ge hle
  simp only [Real.norm_eq_abs, sq_abs] at hsum_ge
  rw [hC] at hle
  norm_num [θ₀, θStar, k, Real.norm_eq_abs] at hsum_ge hle
  linarith only [hsum_ge, hle]

/-- Counterexample on `F(x) = x³` at `θ = 1` showing that Proposition 3 (`prop:estimation_error`,
`eq:error_comparison` at `arXiv.tex` line 522 and proof lines 551, 564) omits the `O(η⁴)`
third-derivative cross term `+(2/5) ⟪J₁, D³F[F, F, F]⟫ η⁴`. -/
theorem erratum_prop3_missing_d3f :
    let F : ℝ → ℝ := fun x ↦ x ^ 3
    let θ : ℝ := 1
    let J₁ := fderiv ℝ F θ (F θ)
    let H₂ := iteratedFDeriv ℝ 2 F θ ![F θ, F θ]
    let T₃ := iteratedFDeriv ℝ 3 F θ ![F θ, F θ, F θ]
    ContDiff ℝ 4 F ∧ J₁ = 3 ∧ H₂ = 6 ∧ T₃ = 6 ∧
      ¬ ((fun η : ℝ ↦
        (∫ u, ‖rampageField F η u θ - scaledLineIntegral F 2 η θ‖ ^ 2
            ∂TauCeti.Probability.uniformMeasure 0 1) -
          ((1 / 3 : ℝ) * η ^ 2 * ‖J₁‖ ^ 2 - (2 / 3 : ℝ) * η ^ 3 * ⟪J₁, H₂⟫_ℝ +
            (16 / 45 : ℝ) * η ^ 4 * ‖H₂‖ ^ 2)) =O[nhds (0 : ℝ)] (fun η : ℝ ↦ η ^ 5)) := by
  intro F θ J₁ H₂ T₃
  have hF_c4 : ContDiff ℝ 4 F := (contDiff_id.pow 3 : ContDiff ℝ 4 F)
  have hF1 : F θ = 1 := by norm_num [F, θ]
  have hJ1 : J₁ = 3 := by
    have hd : HasDerivAt F 3 θ := by simpa [F, θ] using hasDerivAt_pow 3 (1 : ℝ)
    dsimp only [J₁]
    rw [hF1, hd.hasFDerivAt.fderiv]
    simp
  have hH2 : H₂ = 6 := by
    dsimp only [H₂]; rw [hF1, iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_one, one_smul, F, iteratedDeriv_pow, θ]
    norm_num [Nat.descFactorial]
  have hT3 : T₃ = 6 := by
    dsimp only [T₃]; rw [hF1, iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, F, iteratedDeriv_pow, θ]
    norm_num [Nat.descFactorial]
  refine ⟨hF_c4, hJ1, hH2, hT3, fun hwrong ↦ ?_⟩
  have hright := prop_estimation_error_rampage_c4 hF_c4 θ
  dsimp only at hright
  have hdiff := hwrong.sub hright
  have hcross : (fun η : ℝ ↦ ((2 / 5 : ℝ) * ⟪J₁, T₃⟫_ℝ) * η ^ 4) =O[nhds (0 : ℝ)]
      (fun η : ℝ ↦ η ^ 5) := by
    refine hdiff.congr' (Filter.Eventually.of_forall fun η ↦ ?_) Filter.EventuallyEq.rfl
    dsimp only; ring
  have hc_ne : (2 / 5 : ℝ) * ⟪J₁, T₃⟫_ℝ ≠ 0 := by rw [hJ1, hT3]; norm_num
  have hpow : (fun η : ℝ ↦ η ^ 4) =O[nhds (0 : ℝ)] (fun η : ℝ ↦ η ^ 5) :=
    (hcross.const_mul_left ((2 / 5 : ℝ) * ⟪J₁, T₃⟫_ℝ)⁻¹).congr'
      (Filter.Eventually.of_forall fun η ↦ by field_simp [hc_ne]) Filter.EventuallyEq.rfl
  rw [Asymptotics.isBigO_iff] at hpow
  obtain ⟨C, hC⟩ := hpow
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp hC
  let η₀ : ℝ := min (δ / 2) (1 / (2 * (|C| + 1)))
  have hη₀_pos : 0 < η₀ := lt_min (by positivity) (by positivity)
  have hη₀_lt : dist η₀ 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hη₀_pos]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hbd := hball hη₀_lt
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow, abs_of_pos hη₀_pos] at hbd
  have hη₀_le : η₀ ≤ 1 / (2 * (|C| + 1)) := min_le_right _ _
  have hη4_pos : 0 < η₀ ^ 4 := pow_pos hη₀_pos 4
  have hCη : C * η₀ ≤ |C| * η₀ := mul_le_mul_of_nonneg_right (le_abs_self C) hη₀_pos.le
  have hCη2 : |C| * η₀ ≤ 1 / 2 := by
    calc |C| * η₀ ≤ (|C| + 1) * (1 / (2 * (|C| + 1))) :=
          mul_le_mul (by linarith) hη₀_le hη₀_pos.le (by positivity)
      _ = 1 / 2 := by field_simp
  have h1 : η₀ ^ 4 ≤ (1 / 2) * η₀ ^ 4 := by
    calc η₀ ^ 4 ≤ C * η₀ ^ 5 := hbd
      _ = (C * η₀) * η₀ ^ 4 := by ring
      _ ≤ (1 / 2) * η₀ ^ 4 := mul_le_mul_of_nonneg_right (hCη.trans hCη2) hη4_pos.le
  linarith

end ErrataCounterexamples

section JointWitnesses

/-- Joint non-vacuity witness for `esrmp_cocoercive` on `F(x) = x`. -/
theorem witness_esrmp_cocoercive :
    let F : ℝ → ℝ := fun x ↦ x
    let L : ℝ := 1; let μ : ℝ := 1; let η : ℝ := 1 / 2; let θ₀ : ℝ := 1; let θStar : ℝ := 0
    let k : ℕ := 1
    let θ := fun t (ω : ℕ → ℝ) ↦ rampageSeq F (fun _ ↦ η) (fun i ↦ ω i) θ₀ t
    IsCocoerciveOp μ F ∧ 0 < rampageCocoerciveConst L η ∧
      (∀ t, Integrable (fun ω ↦ ‖F (θ t ω)‖ ^ 2)
        (Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1))) ∧
      ((k : ℝ) + 1)⁻¹ * ∑ l ∈ Finset.range (k + 1),
        ∫ ω, ‖F (θ l ω)‖ ^ 2
          ∂Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1) ≤
        ‖θ₀ - θStar‖ ^ 2 / (rampageCocoerciveConst L η * ((k : ℝ) + 1)) := by
  have : IsProbabilityMeasure unifZeroOne := instUnifProb
  have : IsProbabilityMeasure unifSeqMeasure := instUnifSeqProb
  have hCoco : IsCocoerciveOp 1 (fun x : ℝ ↦ x) :=
    isCocoerciveOp_iff.mpr ⟨zero_lt_one, fun x y ↦ by rw [one_mul, real_inner_self_eq_norm_sq]⟩
  have h := esrmp_cocoercive (P := unifSeqMeasure) (F := fun x : ℝ ↦ x) (L := 1) (μ := 1)
    (η := 1 / 2) ⟨zero_lt_one, fun x y ↦ by rw [one_mul]⟩ hCoco
    (θStar := 0) rfl (by norm_num) (by norm_num)
    (by
      rw [lt_div_iff₀ (mul_pos (Real.sqrt_pos.mpr zero_lt_two) zero_lt_one)]
      nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2])
    unifSeq_indep unifSeq_hasLaw 1 1
  exact ⟨hCoco, h.1, h.2.1, h.2.2.1⟩

/-- Joint non-vacuity witness for `es_rmp_convergence` on the non-cocoercive rotational
operator `rotOp` (`ρ = 0`, `L = 1`, `η = 1 / 4`, `θ₀ = (1, 0)`). -/
theorem witness_es_rmp_convergence :
    let F := rotOp
    let L : ℝ := 1; let ρ : ℝ := 0; let η : ℝ := 1 / 4
    let θ₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, 0); let θStar : WithLp 2 (ℝ × ℝ) := 0
    let k : ℕ := 1
    let θ := fun t (ω : ℕ → ℝ) ↦ rampageSeq F (fun _ ↦ η) (fun i ↦ ω i) θ₀ t
    (∀ μ > 0, ¬ IsCocoerciveOp μ F) ∧ 0 < rampageCohypoConst L ρ η ∧
      ((k : ℝ) + 1)⁻¹ * ∑ l ∈ Finset.range (k + 1),
        ∫ ω, ‖F (θ l ω)‖ ^ 2
          ∂Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1) ≤
        ‖θ₀ - θStar‖ ^ 2 / (η ^ 2 * rampageCohypoConst L ρ η * ((k : ℝ) + 1)) := by
  have : IsProbabilityMeasure unifZeroOne := instUnifProb
  have : IsProbabilityMeasure unifSeqMeasure := instUnifSeqProb
  have hC : 0 < rampageCohypoConst 1 0 (1 / 4) := by rw [rampageCohypoConst_zero]; norm_num
  have h := es_rmp_convergence (P := unifSeqMeasure) (F := rotOp) (L := 1) (ρ := 0) (η := 1 / 4)
    rotOp_lipschitz rotOp_monotone.isCohypomonotoneOp_zero (θStar := (0 : WithLp 2 (ℝ × ℝ)))
    (by apply WithLp.ofLp_injective (p := 2); ext <;> simp [rotOp]) (by norm_num) hC
    unifSeq_indep unifSeq_hasLaw (WithLp.toLp 2 (1, 0)) 1
  exact ⟨fun _ hμ ↦ rotOp_not_cocoercive hμ, hC, h.2.1⟩

/-- Joint non-vacuity witness for `rampage_alpha_monotone`,
`rampage_alpha_monotone_exists_tendstoInMeasure`, and `rampage_alpha_monotone_half_rate` on
`rotOp` (`L₀ = 1`, `L₁ = 1`, `α = 1 / 2`, `ν = 1 / 100`). -/
theorem witness_rampage_alpha_monotone :
    let F := rotOp
    let L₀ : ℝ := 1; let L₁ : ℝ := 1; let α : ℝ := 1 / 2; let ν : ℝ := 1 / 100
    let θ₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, 0); let θStar : WithLp 2 (ℝ × ℝ) := 0
    let ηFun := alphaStepSize L₀ L₁ α ν F
    let θ := fun t (ω : ℕ → ℝ) ↦ rampageSeq F ηFun (fun i ↦ ω i) θ₀ t
    ∃ lStar : ℕ → ℕ, (∀ k, lStar k ≤ k ∧
        ∫ ω, ηFun (θ (lStar k) ω) ^ 2 * ‖F (θ (lStar k) ω)‖ ^ 2
            ∂Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1) ≤
          4 * ‖θ₀ - θStar‖ ^ 2 / ((k : ℝ) + 1)) ∧
      TendstoInMeasure (Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1))
        (fun k ω ↦ ‖F (θ (lStar k) ω)‖) Filter.atTop 0 := by
  have : IsProbabilityMeasure unifZeroOne := instUnifProb
  have : IsProbabilityMeasure unifSeqMeasure := instUnifSeqProb
  have hν_bd := (alpha_half_unit_nu_bounds (le_refl (1 / 100 : ℝ))).1
  obtain ⟨lStar, hlStar, htend⟩ := rampage_alpha_monotone_exists_tendstoInMeasure
    (P := unifSeqMeasure) (F := rotOp) (L₀ := 1) (L₁ := 1) (α := 1 / 2) (ν := 1 / 100)
    rotOp_monotone rotOp_alphaSymmetric ⟨by norm_num, by norm_num⟩ zero_lt_one
    (θStar := (0 : WithLp 2 (ℝ × ℝ)))
    (by apply WithLp.ofLp_injective (p := 2); ext <;> simp [rotOp]) (by norm_num) hν_bd
    unifSeq_indep unifSeq_hasLaw (WithLp.toLp 2 (1, 0))
  exact ⟨lStar, fun k ↦ ⟨(hlStar k).1, (hlStar k).2.2⟩, htend⟩

/-- Joint non-vacuity witness for all RAMPAGE+ root-finding theorems (`rampagePlus_cocoercive`,
`rampagePlus_general`, and `rampagePlus_alpha_monotone_exists_best_iterate`) on `F(x) = x` and the
non-cocoercive rotational operator `rotOp`. -/
theorem witness_rampagePlus_root_finding :
    let u : ℕ → ℝ := fun _ ↦ 1 / 2
    let θ₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, 0)
    ((1 / 2 : ℝ) * ∑ l ∈ Finset.range 2,
        ‖rampagePlusSeq (fun x : ℝ ↦ x) (fun _ ↦ (1 / 3 : ℝ)) u 1 l‖ ^ 2 ≤
      1 / (rampagePlusCocoerciveConst 1 (1 / 3) * 2)) ∧
    ((1 / 2 : ℝ) * ∑ l ∈ Finset.range 2,
        ‖rotOp (rampagePlusSeq rotOp (fun _ ↦ (1 / 4 : ℝ)) u θ₀ l)‖ ^ 2 ≤
      ‖θ₀ - 0‖ ^ 2 / ((1 / 4 : ℝ) ^ 2 * rampagePlusCohypoConst 1 0 (1 / 4) * 2)) ∧
    (∃ lStar : ℕ → ℕ, (∀ k, lStar k ≤ k) ∧
      TendstoInMeasure (Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1))
        (fun k ω ↦ ‖rotOp (rampagePlusSeq rotOp
          (alphaStepSize 1 1 (1 / 2) (1 / 100) rotOp) (fun i ↦ ω i) θ₀ (lStar k))‖)
        Filter.atTop 0) := by
  have : IsProbabilityMeasure unifZeroOne := instUnifProb
  have : IsProbabilityMeasure unifSeqMeasure := instUnifSeqProb
  have hc1 := (rampagePlus_cocoercive (F := fun x : ℝ ↦ x) (L := 1) (μ := 1) (η := 1 / 3)
    ⟨zero_lt_one, fun x y ↦ by rw [one_mul]⟩
    (isCocoerciveOp_iff.mpr ⟨zero_lt_one, fun x y ↦ by rw [one_mul, real_inner_self_eq_norm_sq]⟩)
    (θStar := 0) rfl (by norm_num) (by norm_num)
    (by
      rw [lt_div_iff₀ (mul_pos (Real.sqrt_pos.mpr (by norm_num)) zero_lt_one)]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3])
    (u := fun _ ↦ 1 / 2) (fun _ ↦ ⟨by norm_num, by norm_num⟩) 1 1).2
  have hC : 0 < rampagePlusCohypoConst 1 0 (1 / 4) := by rw [rampagePlusCohypoConst_zero]; norm_num
  have hc2 := (rampagePlus_general (F := rotOp) (L := 1) (ρ := 0) (η := 1 / 4)
    rotOp_lipschitz rotOp_monotone.isCohypomonotoneOp_zero (θStar := (0 : WithLp 2 (ℝ × ℝ)))
    (by apply WithLp.ofLp_injective (p := 2); ext <;> simp [rotOp]) (by norm_num) hC
    (u := fun _ ↦ 1 / 2) (fun _ ↦ ⟨by norm_num, by norm_num⟩) (WithLp.toLp 2 (1, 0)) 1).2
  have hν_bd := (alpha_half_unit_nu_bounds (le_refl (1 / 100 : ℝ))).2
  obtain ⟨lStar, hlStar, _, htend⟩ := rampagePlus_alpha_monotone_exists_best_iterate
    (P := unifSeqMeasure) (F := rotOp) (L₀ := 1) (L₁ := 1) (α := 1 / 2) (ν := 1 / 100)
    rotOp_monotone rotOp_alphaSymmetric ⟨by norm_num, by norm_num⟩ zero_lt_one
    (θStar := (0 : WithLp 2 (ℝ × ℝ)))
    (by apply WithLp.ofLp_injective (p := 2); ext <;> simp [rotOp]) (by norm_num) hν_bd
    unifSeq_indep unifSeq_hasLaw (WithLp.toLp 2 (1, 0))
  refine ⟨?_, ?_, ⟨lStar, hlStar, htend⟩⟩
  · norm_num at hc1 ⊢; exact hc1
  · norm_num at hc2 ⊢; exact hc2

/-- Joint non-vacuity witness for `thm_cp_rmp_monotone`, `cor_cp_rmp_gap`, `cor_cp_rmp_gap_unif`,
`thm_cp_ramp_monotone`, and `cor_best_iterate_gap` on the constrained box `X = B = Icc (-1) 1`. -/
theorem witness_variational_inequality :
    let X : Set ℝ := Set.Icc (-1) 1; let B : Set ℝ := Set.Icc (-1) 1
    let F : ℝ → ℝ := fun x ↦ x; let L : ℝ := 1; let η : ℝ := 1 / 4
    let θ₀ : ℝ := 1; let θStar : ℝ := 0; let k : ℕ := 1
    ∃ (hne : X.Nonempty) (hcomp : IsComplete X) (hconv : Convex ℝ X)
      (lRmp : ℕ) (lUnif : ℕ) (lRamp : ℕ), lRmp ≤ k ∧ lUnif ≤ k ∧ lRamp ≤ k ∧
      ∫ ω, restrictedGap F B
          (ssRampageSeq X hne hcomp hconv F η (fun i ↦ ω i) θ₀ lRmp)
          ∂Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1) ≤
        (1 + 2 / η) * Real.sqrt 2 * ‖θ₀ - θStar‖ / Real.sqrt (ssConst L η * ((k : ℝ) + 1)) ∧
      ∫ ω, restrictedGap F B
          (ssRampageSeq X hne hcomp hconv F η (fun i ↦ ω i) θ₀ lUnif)
          ∂Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure (1 / 2) 1) ≤
        ∫ ω, (1 + 2 / (2 * η * ω lUnif)) *
            (‖θ₀ - θStar‖ / Real.sqrt (ssConst L η * ((k : ℝ) + 1)))
          ∂Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure (1 / 2) 1) ∧
      restrictedGap F B (ssRampagePlusSeq X hne hcomp hconv F η (fun _ ↦ 1 / 2) θ₀ lRamp) ≤
        (1 + 2 / η) * Real.sqrt 2 * ‖θ₀ - θStar‖ / Real.sqrt (ssConst L η * ((k : ℝ) + 1)) := by
  intro X B F L η θ₀ θStar k
  have : IsProbabilityMeasure unifZeroOne := instUnifProb
  have : IsProbabilityMeasure unifSeqMeasure := instUnifSeqProb
  have hne : X.Nonempty := ⟨0, by norm_num, by norm_num⟩
  have hcomp : IsComplete X := isClosed_Icc.isComplete
  have hconv : Convex ℝ X := convex_Icc (-1) 1
  have hLip : IsLipschitzOp L F := ⟨zero_lt_one, fun x y ↦ by rw [one_mul]⟩
  have hMono : GameTheory.IsMonotoneOperatorOn X F :=
    fun x _ y _ ↦ by dsimp only [F]; exact real_inner_self_nonneg
  have hSol : GameTheory.IsVariationalInequalitySol X F θStar :=
    ⟨⟨by norm_num, by norm_num⟩, fun _ _ ↦ by simp [F, θStar]⟩
  have hθ0 : θ₀ ∈ X := ⟨by norm_num, by norm_num⟩
  let θRmp := fun t (ω : ℕ → ℝ) ↦ ssRampageSeq X hne hcomp hconv F η (fun i ↦ ω i) θ₀ t
  let yRmp := fun t (ω : ℕ → ℝ) ↦ ssRampageMid X hne hcomp hconv F η (ω t) (θRmp t ω)
  obtain ⟨lRmp, hlRmp_m, hlRmp_min⟩ := Finset.exists_min_image (Finset.range (k + 1))
    (fun l ↦ ∫ ω, ‖θRmp l ω - yRmp l ω‖ ^ 2 ∂unifSeqMeasure)
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
  have hGapRmp := cor_cp_rmp_gap (P := unifSeqMeasure) hne hcomp hconv Subset.rfl hne hLip hMono
    hSol hθ0 (by norm_num [η]) (by norm_num [η, L]) unifSeq_indep unifSeq_hasLaw k
    (G_B := 1) (D_B := 2)
    (fun l _ ↦ ae_of_all _ fun ω ↦ by
      have hm := ssRampageSeq_mem hne hcomp hconv F η (fun i ↦ ω i) hθ0 l
      simp only [F, Real.norm_eq_abs, abs_le]; exact ⟨by linarith [hm.1], by linarith [hm.2]⟩)
    (fun l _ ↦ ae_of_all _ fun ω v hv ↦ by
      have hm := ssRampageSeq_mem hne hcomp hconv F η (fun i ↦ ω i) hθ0 l
      simp only [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hm.1, hv.2], by linarith [hm.2, hv.1]⟩)
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hlRmp_m))
    (fun l hl ↦ hlRmp_min l (Finset.mem_range.mpr (Nat.lt_succ_of_le hl)))
  let μHalf : Measure ℝ := TauCeti.Probability.uniformMeasure (1 / 2) 1
  have : IsProbabilityMeasure μHalf :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num : (1 / 2 : ℝ) < 1)
  let PUnif : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ μHalf)
  have : IsProbabilityMeasure PUnif := by dsimp only [PUnif]; infer_instance
  have hUnifIndep : iIndepFun (fun i (ω : ℕ → ℝ) ↦ ω i) PUnif :=
    ProbabilityTheory.iIndepFun_infinitePi (P := fun _ ↦ μHalf) fun _ ↦ measurable_id
  have hUnifLaw : ∀ i : ℕ, HasLaw (fun (ω : ℕ → ℝ) ↦ ω i) μHalf PUnif := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval (fun _ ↦ μHalf) i⟩
  let θUnif := fun t (ω : ℕ → ℝ) ↦ ssRampageSeq X hne hcomp hconv F η (fun i ↦ ω i) θ₀ t
  let yUnif := fun t (ω : ℕ → ℝ) ↦ ssRampageMid X hne hcomp hconv F η (ω t) (θUnif t ω)
  obtain ⟨lUnif, hlUnif_m, hlUnif_min⟩ := Finset.exists_min_image (Finset.range (k + 1))
    (fun l ↦ ∫ ω, ‖θUnif l ω - yUnif l ω‖ ^ 2 ∂PUnif)
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
  have hGapUnif := cor_cp_rmp_gap_unif (P := PUnif) hne hcomp hconv Subset.rfl hne hLip hMono
    hSol hθ0 (by norm_num [η]) (by norm_num [η, L])
    (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Ioo 0 1) hUnifIndep hUnifLaw k
    (G_B := 1) (D_B := 2)
    (fun l _ ↦ ae_of_all _ fun ω ↦ by
      have hm := ssRampageSeq_mem hne hcomp hconv F η (fun i ↦ ω i) hθ0 l
      simp only [F, Real.norm_eq_abs, abs_le]; exact ⟨by linarith [hm.1], by linarith [hm.2]⟩)
    (fun l _ ↦ ae_of_all _ fun ω v hv ↦ by
      have hm := ssRampageSeq_mem hne hcomp hconv F η (fun i ↦ ω i) hθ0 l
      simp only [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hm.1, hv.2], by linarith [hm.2, hv.1]⟩)
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hlUnif_m))
    (fun l hl ↦ hlUnif_min l (Finset.mem_range.mpr (Nat.lt_succ_of_le hl)))
  let θPlus := ssRampagePlusSeq X hne hcomp hconv F η (fun _ ↦ 1 / 2) θ₀
  let yPlus := fun t ↦ ssRampageMid X hne hcomp hconv F η (1 / 2) (θPlus t)
  let yTPlus := fun t ↦ ssRampagePlusAntiMid X hne hcomp hconv F η (1 / 2) (θPlus t)
  obtain ⟨lRamp, hlRamp_m, hlRamp_min⟩ := Finset.exists_min_image (Finset.range (k + 1))
    (fun l ↦ ‖θPlus l - yPlus l‖ ^ 2 + ‖θPlus l - yTPlus l‖ ^ 2)
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩
  have hGapPlus := cor_best_iterate_gap hne hcomp hconv Subset.rfl hne hLip hMono hSol hθ0
    (by norm_num [η]) (by norm_num [η, L]) (u := fun _ ↦ 1 / 2) k
    (fun _ _ ↦ ⟨by norm_num, by norm_num⟩) (G_B := 1) (D_B := 2)
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hlRamp_m))
    (fun l hl ↦ hlRamp_min l (Finset.mem_range.mpr (Nat.lt_succ_of_le hl)))
    (fun l _ ↦ by
      have hm := ssRampagePlusSeq_mem hne hcomp hconv F η (fun _ ↦ 1 / 2) hθ0 l
      simp only [F, Real.norm_eq_abs, abs_le]; exact ⟨by linarith [hm.1], by linarith [hm.2]⟩)
    (fun l _ v hv ↦ by
      have hm := ssRampagePlusSeq_mem hne hcomp hconv F η (fun _ ↦ 1 / 2) hθ0 l
      simp only [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [hm.1, hv.2], by linarith [hm.2, hv.1]⟩)
  exact ⟨hne, hcomp, hconv, lRmp, lUnif, lRamp,
    Nat.lt_succ_iff.mp (Finset.mem_range.mp hlRmp_m),
    Nat.lt_succ_iff.mp (Finset.mem_range.mp hlUnif_m),
    Nat.lt_succ_iff.mp (Finset.mem_range.mp hlRamp_m), hGapRmp, hGapUnif, hGapPlus⟩

/-- Joint non-vacuity witness for `ergodic_esrmp` and `ergodic_esramp` on the bilinear
saddle game `f(x, y) = x * y`. -/
theorem witness_minmax_deterministic :
    let f : ℝ → ℝ → ℝ := fun x y ↦ x * y
    let gx : ℝ → ℝ → ℝ := fun _ y ↦ y; let gy : ℝ → ℝ → ℝ := fun x _ ↦ x
    let F := Optimization.saddleGradOp gx gy
    let L : ℝ := 1; let η : ℝ := 1 / 4; let θ₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, 0)
    let w : WithLp 2 (ℝ × ℝ) := 0; let k : ℕ := 1
    let yRmp := fun t (ω : ℕ → ℝ) ↦ rampageMid F η (ω t)
      (rampageSeq F (fun _ ↦ η) (fun i ↦ ω i) θ₀ t)
    let yBar := fun ω ↦ Optimization.ergodicAvg (fun t ↦ yRmp t ω) (k + 1)
    let uDet : ℕ → ℝ := fun _ ↦ 1 / 2
    let θPlus := rampagePlusSeq F (fun _ ↦ η) uDet θ₀
    let θHat := Optimization.ergodicAvg (fun t ↦ (1 / 2 : ℝ) •
      (rampageMid F η (uDet t) (θPlus t) + rampagePlusAntiMid F η (uDet t) (θPlus t))) (k + 1)
    IsLipschitzOp L F ∧
      Integrable (fun ω ↦ f (yBar ω).fst w.snd - f w.fst (yBar ω).snd)
        (Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1)) ∧
      ∫ ω, (f (yBar ω).fst w.snd - f w.fst (yBar ω).snd)
          ∂Measure.infinitePi (fun _ : ℕ ↦ TauCeti.Probability.uniformMeasure 0 1) ≤
        ‖θ₀ - w‖ ^ 2 / (2 * η * ((k : ℝ) + 1)) ∧
      f θHat.fst w.snd - f w.fst θHat.snd ≤ ‖θ₀ - w‖ ^ 2 / (2 * η * ((k : ℝ) + 1)) := by
  have : IsProbabilityMeasure unifZeroOne := instUnifProb
  have : IsProbabilityMeasure unifSeqMeasure := instUnifSeqProb
  have h1 := ergodic_esrmp (P := unifSeqMeasure) bilinear_convex bilinear_concave bilinear_dx
    bilinear_dy bilinear_saddle_lipschitz (η := 1 / 4) (by norm_num) (by norm_num)
    unifSeq_indep unifSeq_hasLaw (WithLp.toLp 2 (1, 0)) 0 1
  have h2 := ergodic_esramp bilinear_convex bilinear_concave bilinear_dx bilinear_dy
    bilinear_saddle_lipschitz (η := 1 / 4) (by norm_num)
    (by
      rw [le_div_iff₀ (mul_pos two_pos zero_lt_one)]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3])
    (u := fun _ ↦ 1 / 2) (fun _ ↦ ⟨by norm_num, by norm_num⟩) (WithLp.toLp 2 (1, 0)) 0 1
  exact ⟨bilinear_saddle_lipschitz, h1.1, h1.2, h2⟩

/-- Joint non-vacuity witness for `sfo_ergodic_rampage` and `sfo_ergodic_rampage_plus` on the
bilinear saddle game `f(x, y) = x * y` with noisy variance-`1/3 ≤ 1` oracle `noisyBilinearFhat`. -/
theorem witness_minmax_stochastic :
    let f : ℝ → ℝ → ℝ := fun x y ↦ x * y
    let gx : ℝ → ℝ → ℝ := fun _ y ↦ y; let gy : ℝ → ℝ → ℝ := fun x _ ↦ x
    let F := Optimization.saddleGradOp gx gy
    let L : ℝ := 1; let σ : ℝ := 1; let η : ℝ := 1 / 10
    let θ₀ : WithLp 2 (ℝ × ℝ) := WithLp.toLp 2 (1, 0); let w : WithLp 2 (ℝ × ℝ) := 0; let k : ℕ := 1
    let μ₃ := (TauCeti.Probability.uniformMeasure 0 1).prod
      ((TauCeti.Probability.uniformMeasure 0 1).prod (TauCeti.Probability.uniformMeasure 0 1))
    let P₃ := Measure.infinitePi (fun _ : ℕ ↦ μ₃)
    let yBar := fun (ω : ℕ → ℝ × ℝ × ℝ) ↦ Optimization.ergodicAvg (fun t ↦
      sfoRampageMid noisyBilinearFhat η (ω t).1 (ω t).2.1
        (sfoRampageSeq noisyBilinearFhat η (fun i ↦ (ω i).1) (fun i ↦ (ω i).2.1)
          (fun i ↦ (ω i).2.2) θ₀ t)) (k + 1)
    let μ₄ := (TauCeti.Probability.uniformMeasure 0 1).prod
      ((TauCeti.Probability.uniformMeasure 0 1).prod
        ((TauCeti.Probability.uniformMeasure 0 1).prod (TauCeti.Probability.uniformMeasure 0 1)))
    let P₄ := Measure.infinitePi (fun _ : ℕ ↦ μ₄)
    let θHat := fun (ω : ℕ → ℝ × ℝ × ℝ × ℝ) ↦ Optimization.ergodicAvg (fun t ↦
      let θt := sfoRampagePlusSeq noisyBilinearFhat η (fun i ↦ (ω i).1) (fun i ↦ (ω i).2.1)
        (fun i ↦ (ω i).2.2.1) (fun i ↦ (ω i).2.2.2) θ₀ t
      (1 / 2 : ℝ) • (sfoRampageMid noisyBilinearFhat η (ω t).1 (ω t).2.1 θt +
        sfoRampagePlusAntiMid noisyBilinearFhat η (ω t).1 (ω t).2.1 θt)) (k + 1)
    IsStochasticFirstOrderOracle noisyBilinearFhat F (TauCeti.Probability.uniformMeasure 0 1) σ ∧
      ∫ ω, (f (yBar ω).fst w.snd - f w.fst (yBar ω).snd) ∂P₃ ≤
        ‖θ₀ - w‖ ^ 2 / (2 * η * ((k : ℝ) + 1)) +
          η * (2 + η ^ 2 * L ^ 2 * (22 / 5)) / 2 * σ ^ 2 ∧
      ∫ ω, (f (θHat ω).fst w.snd - f w.fst (θHat ω).snd) ∂P₄ ≤
        ‖θ₀ - w‖ ^ 2 / (2 * η * ((k : ℝ) + 1)) +
          η * (3 / 2 + η ^ 2 * L ^ 2 * (22 / 3)) / 2 * σ ^ 2 := by
  intro f gx gy F L σ η θ₀ w k μ₃ P₃ yBar μ₄ P₄ θHat
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure 0 1) := instUnifProb
  have : IsProbabilityMeasure μ₃ := by dsimp only [μ₃]; infer_instance
  have : IsProbabilityMeasure P₃ := by dsimp only [P₃]; infer_instance
  have : IsProbabilityMeasure μ₄ := by dsimp only [μ₄]; infer_instance
  have : IsProbabilityMeasure P₄ := by dsimp only [P₄]; infer_instance
  have h1 := sfo_ergodic_rampage (P := P₃) (D := TauCeti.Probability.uniformMeasure 0 1)
    bilinear_convex bilinear_concave bilinear_dx bilinear_dy bilinear_saddle_lipschitz
    noisyBilinearFhat_sfo (η := η) (by norm_num [η])
    (by
      rw [le_div_iff₀ (mul_pos zero_lt_one (Real.sqrt_pos.mpr (by norm_num)))]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 * (22 / 5)),
        Real.sqrt_nonneg (2 * (22 / 5))])
    (ProbabilityTheory.iIndepFun_infinitePi (P := fun _ ↦ μ₃) fun _ ↦ measurable_id)
    (fun i ↦ ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩) θ₀ w k
  have h2 := sfo_ergodic_rampage_plus (P := P₄) (D := TauCeti.Probability.uniformMeasure 0 1)
    bilinear_convex bilinear_concave bilinear_dx bilinear_dy bilinear_saddle_lipschitz
    noisyBilinearFhat_sfo (η := η) (by norm_num [η])
    (by
      rw [le_div_iff₀ (mul_pos (mul_pos two_pos zero_lt_one) (Real.sqrt_pos.mpr (by norm_num)))]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 22 / 3), Real.sqrt_nonneg (22 / 3)])
    (ProbabilityTheory.iIndepFun_infinitePi (P := fun _ ↦ μ₄) fun _ ↦ measurable_id)
    (fun i ↦ ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval _ i⟩) θ₀ w k
  exact ⟨noisyBilinearFhat_sfo, h1.2, h2.2⟩

/-- Joint non-vacuity witness for `prop_estimation_error_eg`, `prop_estimation_error_eg_mse`,
`prop_estimation_error_rampage_c4`, `prop_estimation_error_rampage_plus`,
`app_scale_conservative_hilbert`, and `app_scale_skew_contraction`. -/
theorem witness_asymptotics_and_scale :
    let F : ℝ → ℝ := fun x ↦ x ^ 3
    let H : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    (∀ η : ℝ, ∫ _u : ℝ, ‖egField F η 1 - egField F η 1‖ ^ 2
        ∂TauCeti.Probability.uniformMeasure 0 1 = 0) ∧
      ((fun η : ℝ ↦
        (∫ _u : ℝ, ‖egField F η 1 - scaledLineIntegral F 2 η 1‖ ^ 2
            ∂TauCeti.Probability.uniformMeasure 0 1) -
          (1 / 36 : ℝ) * η ^ 4 * ‖iteratedFDeriv ℝ 2 F 1 ![F 1, F 1]‖ ^ 2) =O[nhds (0 : ℝ)]
        (fun η : ℝ ↦ η ^ 5)) ∧
      ((fun η : ℝ ↦
        (∫ u, ‖rampageField F η u 1 - scaledLineIntegral F 2 η 1‖ ^ 2
            ∂TauCeti.Probability.uniformMeasure 0 1) -
          ((1 / 3 : ℝ) * η ^ 2 * ‖fderiv ℝ F 1 (F 1)‖ ^ 2 -
            (2 / 3 : ℝ) * η ^ 3 * ⟪fderiv ℝ F 1 (F 1), iteratedFDeriv ℝ 2 F 1 ![F 1, F 1]⟫_ℝ +
            ((16 / 45 : ℝ) * ‖iteratedFDeriv ℝ 2 F 1 ![F 1, F 1]‖ ^ 2 +
              (2 / 5 : ℝ) * ⟪fderiv ℝ F 1 (F 1),
                iteratedFDeriv ℝ 3 F 1 ![F 1, F 1, F 1]⟫_ℝ) * η ^ 4)) =O[nhds (0 : ℝ)]
        (fun η : ℝ ↦ η ^ 5)) ∧
      ((fun η : ℝ ↦
        (∫ u, ‖rampagePlusField F η u 1 - scaledLineIntegral F 2 η 1‖ ^ 2
            ∂TauCeti.Probability.uniformMeasure 0 1) -
          (1 / 45 : ℝ) * η ^ 4 * ‖iteratedFDeriv ℝ 2 F 1 ![F 1, F 1]‖ ^ 2) =O[nhds (0 : ℝ)]
        (fun η : ℝ ↦ η ^ 5)) ∧
      (∀ x : ℝ, ‖x - (1 : ℝ) • scaledLineIntegral (fun v ↦ H v) 1 1 x‖ ≤ ‖x‖) ∧
      (∀ p : WithLp 2 (ℝ × ℝ),
        ‖p - (1 : ℝ) • scaledLineIntegral rotOp 2 1 p‖ ≤ ‖p‖) := by
  have hF_c4 : ContDiff ℝ 4 (fun x : ℝ ↦ x ^ 3) := contDiff_id.pow 3
  have hF_c3 : ContDiff ℝ 3 (fun x : ℝ ↦ x ^ 3) := hF_c4.of_le (by norm_num)
  have hEG := prop_estimation_error_eg hF_c3 (1 : ℝ)
  have hEGMse := prop_estimation_error_eg_mse hF_c3 (1 : ℝ)
  have hRmp := prop_estimation_error_rampage_c4 hF_c4 (1 : ℝ)
  have hPlus := prop_estimation_error_rampage_plus hF_c3 (1 : ℝ)
  have hCons := fun x : ℝ ↦ app_scale_conservative_hilbert (H := ContinuousLinearMap.id ℝ ℝ)
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun _ _ ↦ rfl)
    (fun _ ↦ real_inner_self_nonneg) (L := 1) (c := 1) (η := 1) zero_lt_one
    (by norm_num) zero_le_one (by norm_num) (fun v ↦ by simp) x
  have hSkew := fun p : WithLp 2 (ℝ × ℝ) ↦ app_scale_skew_contraction rotOpCLM_adjoint
    (L := 1) (c := 2) (η := 1) zero_lt_one one_lt_two zero_le_one (by norm_num)
    (fun v ↦ by simp [rotOpCLM, rotOp_norm]) p
  exact ⟨hEG.2, hEGMse, hRmp, hPlus, hCons, hSkew⟩

end JointWitnesses

end Papers.arxiv_2603_22155
