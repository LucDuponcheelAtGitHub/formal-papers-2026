module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahbod Abtahi, Hamed Rahimian, Amin
   Khademi, "A Two-Stage Stochastic Facility Location Problem with Endogenous Demand Learning",
   arXiv:2609.37489v1, https://arxiv.org/abs/2609.37489. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_37489.ComparativeStatics

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Comparative Statics Witnesses and Curvature Counterexamples

Intended-domain non-vacuity witnesses on `benchmarkStdDev` and flat-curvature non-differentiability
counterexamples for Section 4 (`thm:cs_min`, `thm:cs_value`) of Abtahi, Rahimian, and Khademi,
*A Two-Stage Stochastic Facility Location Problem with Endogenous Demand Learning*
(`arXiv:2609.37489v1`).

## Main declarations

- `Papers.arxiv_2609_37489.contDiffOn_benchmarkStdDev_prod`: joint `C²` regularity of
  `benchmarkStdDev ω` on `(0, ∞) × (0, ∞)`.
- `Papers.arxiv_2609_37489.benchmark_isLocalRegularAt_witness`: joint intended-domain
  non-vacuity witness for the `d_j` comparative statics theorems on `benchmarkStdDev 1`.
- `Papers.arxiv_2609_37489.benchmark_sigma_isLocalRegularAt_witness`: joint intended-domain
  non-vacuity witness for the `σ_j` comparative statics theorems on `benchmarkStdDev 1`.
- `Papers.arxiv_2609_37489.thm_cs_min_flat_nondiff_counterexample`: `C^∞` counterexample on
  `flatLearningStdDev` showing `n*` fails differentiability in both `d` and `σ` when
  `φ''(n*) = 0`.

## Source correspondence

- `thm:cs_min` (`README.md#formalization-notes` #3): `thm_cs_min_flat_nondiff_counterexample`.
- `thm:cs_min`, `thm:cs_value`: `benchmark_isLocalRegularAt_witness`,
  `benchmark_sigma_isLocalRegularAt_witness`.

## Formalization Notes

Documents `README.md#formalization-notes` #3 for `thm:cs_min` (`main_IJOC.tex:443-449, 460-469`):
the implicit-function
derivative formulas for `n*(θ)` require `C²` regularity and `φ''(n*(θ₀)) > 0`, failing even on the
jointly `C^∞` intended-domain witness `flatLearningStdDev` with `g = 0` at `n* = 1`.
-/

public section

open Filter ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2609_37489

/-! ### Joint Intended-Domain Non-Vacuity Witnesses on `benchmarkStdDev` -/

/-- The benchmark learning function `(σ, n) ↦ σ / √(1 + ω n)` (`ω > 0`) is `C^2` jointly on
`(0, ∞) × (0, ∞)`. -/
theorem contDiffOn_benchmarkStdDev_prod {ω : ℝ} (hω : 0 < ω) :
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ benchmarkStdDev ω p.2 p.1) (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
  have harg : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ 1 + ω * p.2) (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
    contDiffOn_const.add (contDiffOn_const.mul contDiffOn_snd)
  have hsqrt : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ Real.sqrt (1 + ω * p.2))
      (Set.Ioi 0 ×ˢ Set.Ioi 0) :=
    harg.sqrt fun p hp ↦ by have : 0 < p.2 := hp.2; positivity
  exact contDiffOn_fst.div hsqrt fun p hp ↦ by
    have : 0 < p.2 := hp.2
    exact (Real.sqrt_pos.2 (by positivity)).ne'

private lemma deriv_deriv_benchmarkStdDev_pos {ω n σ : ℝ} (hω : 0 < ω) (hσ : 0 < σ) (hn : 0 < n) :
    0 < deriv (fun t ↦ deriv (fun s ↦ benchmarkStdDev ω s σ) t) n := by
  have hneg_lt : -(1 / ω) < 0 := neg_neg_iff_pos.2 (div_pos one_pos hω)
  have heq : (fun s ↦ benchmarkStdDev ω s σ) =ᶠ[𝓝 n]
      fun s ↦ σ * (1 + ω * s) ^ (-(1 / 2 : ℝ)) := by
    filter_upwards [Ioi_mem_nhds (by linarith : -(1 / ω) < n)] with s hs
    have hpos : 0 < 1 + ω * s := by
      have : -1 < ω * s := by
        calc -1 = ω * (-(1 / ω)) := by field_simp [hω.ne']
          _ < ω * s := mul_lt_mul_of_pos_left hs hω
      linarith
    simp only [benchmarkStdDev_def, Real.sqrt_eq_rpow, div_eq_mul_inv, Real.rpow_neg hpos.le]
  have hev_d1 : (fun t ↦ deriv (fun s ↦ benchmarkStdDev ω s σ) t) =ᶠ[𝓝 n]
      fun t ↦ -(σ * ω / 2) * (1 + ω * t) ^ (-(3 / 2 : ℝ)) := by
    filter_upwards [Ioi_mem_nhds (by linarith : -(1 / ω) < n)] with t ht
    have hpos : 0 < 1 + ω * t := by
      have : -1 < ω * t := by
        calc -1 = ω * (-(1 / ω)) := by field_simp [hω.ne']
          _ < ω * t := mul_lt_mul_of_pos_left ht hω
      linarith
    have hlin : HasDerivAt (fun s ↦ 1 + ω * s) ω t := by
      simpa using ((hasDerivAt_id' t).const_mul ω).const_add 1
    have hpow := (hlin.rpow_const (p := (-(1 / 2 : ℝ))) (Or.inl hpos.ne')).const_mul σ
    have hderiv_at : HasDerivAt (fun s ↦ benchmarkStdDev ω s σ)
        (-(σ * ω / 2) * (1 + ω * t) ^ (-(3 / 2 : ℝ))) t := by
      refine (hpow.congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards [Ioi_mem_nhds ht] with s hs
        have hpos_s : 0 < 1 + ω * s := by
          have : -1 < ω * s := by
            calc -1 = ω * (-(1 / ω)) := by field_simp [hω.ne']
              _ < ω * s := mul_lt_mul_of_pos_left hs hω
          linarith
        simp only [benchmarkStdDev_def, Real.sqrt_eq_rpow, div_eq_mul_inv, Real.rpow_neg hpos_s.le]
      · rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]; ring
    exact hderiv_at.deriv
  have hpos_n : 0 < 1 + ω * n := by positivity
  have hlin2 : HasDerivAt (fun t ↦ 1 + ω * t) ω n := by
    simpa using ((hasDerivAt_id' n).const_mul ω).const_add 1
  have hpow2 := (hlin2.rpow_const (p := (-(3 / 2 : ℝ)))
    (Or.inl hpos_n.ne')).const_mul (-(σ * ω / 2))
  have hderiv2 := hpow2.congr_of_eventuallyEq hev_d1
  rw [hderiv2.deriv]
  have hpow_pos : 0 < (1 + ω * n) ^ (-(3 / 2 : ℝ) - 1) := Real.rpow_pos_of_pos hpos_n _
  nlinarith [mul_pos hσ hω, mul_pos hω hpow_pos]

/-- Joint intended-domain non-vacuity witness for the `d_j` comparative statics theorems on
`benchmarkStdDev 1` (`m = 1, k = 1, b = 10, σ = 1, θ₀ = c₀ / 8`): all hypotheses of
`isLocalRegularAt_abstractObj_deriv_eq_zero`, `hasDerivAt_nStar_d_and_neg`, and
`hasDerivAt_valueStar_d_and_pos` hold simultaneously on a genuine non-degenerate instance. -/
theorem benchmark_isLocalRegularAt_witness :
    let c₀ : ℝ := (2 * Real.sqrt (2 * Real.pi))⁻¹
    let θ₀ : ℝ := c₀ / 8
    let T : Set ℝ := Set.Ioo (c₀ / 27) (c₀ / 4)
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
    let r : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-100 : ℝ))
    let h : Fin 1 → ℝ → ℝ → ℝ := fun _ ↦ benchmarkStdDev 1
    let q : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let g : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ _ ↦ 0
    let σ : Fin 1 → ℝ := fun _ ↦ 1
    let nStar : ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun θ ↦ WithLp.toLp 2 (fun _ ↦ (c₀ / θ) ^ (2 / 3 : ℝ) - 1)
    IsLocalRegularAt (fun θ x n ↦ abstractObj 0 (fun _ ↦ θ) r h q g σ x n)
        (facilitySet 1 1) 10 T θ₀ x₀ nStar ∧
      (∀ l, IsLearningStdDev (h l)) ∧ (∀ l, 0 < σ l) ∧ (∀ l i, 0 < q l i) ∧
      ContDiffAt ℝ 2 (fun t ↦ h 0 t (σ 0)) (nStar θ₀ 0) ∧
      0 < deriv (fun t ↦ deriv (fun s ↦ h 0 s (σ 0)) t) (nStar θ₀ 0) := by
  intro c₀ θ₀ T x₀ r h q g σ nStar
  have hc₀_pos : 0 < c₀ := by
    dsimp [c₀]
    exact inv_pos.2 (mul_pos two_pos (Real.sqrt_pos.2 (by positivity)))
  have hθ₀_mem : θ₀ ∈ T := ⟨by dsimp [θ₀]; linarith, by dsimp [θ₀]; linarith⟩
  have hh : ∀ l, IsLearningStdDev (h l) := fun _ ↦ isLearningStdDev_benchmarkStdDev zero_lt_one
  have hx₀_mem : x₀ ∈ facilitySet 1 1 := by
    refine ⟨fun _ ↦ Or.inr rfl, ?_⟩
    simp [x₀]
  have hr_min : ∀ x ∈ facilitySet 1 1, inner ℝ r x₀ ≤ inner ℝ r x := by
    intro x hx
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, x₀, r]
    rcases hx.1 0 with h0 | h1
    · rw [h0]; norm_num
    · rw [h1]
  have hroot_all : ∀ θ ∈ T, 0 < nStar θ 0 ∧ nStar θ 0 < 10 ∧ 0 < θ ∧
      θ < criticalSamplingCost (h 0) (q 0) (fun i ↦ g 0 i x₀) (σ 0) ∧
      deriv (customerSubproblemObj θ (h 0) (q 0) (fun i ↦ g 0 i x₀) (σ 0)) (nStar θ 0) = 0 := by
    intro θ hθ
    have hθ_pos : 0 < θ := lt_trans (by positivity) hθ.1
    have hratio_gt : 4 < c₀ / θ := (lt_div_iff₀ hθ_pos).2 (by linarith [hθ.2])
    have hratio_lt : c₀ / θ < 27 := (div_lt_iff₀ hθ_pos).2 (by linarith [hθ.1])
    have h1_lt : (1 : ℝ) < (c₀ / θ) ^ (2 / 3 : ℝ) := by
      have : (1 : ℝ) = (1 : ℝ) ^ (2 / 3 : ℝ) := by norm_num
      rw [this]
      exact Real.rpow_lt_rpow zero_le_one (by linarith) (by norm_num)
    have hlt_9 : (c₀ / θ) ^ (2 / 3 : ℝ) < 9 := by
      have h27 : (27 : ℝ) ^ (2 / 3 : ℝ) = 9 := by
        rw [show (27 : ℝ) = 3 ^ 3 by norm_num, ← Real.rpow_natCast (3 : ℝ) 3,
          ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [← h27]
      exact Real.rpow_lt_rpow (by linarith) hratio_lt (by norm_num)
    have hn_pos : 0 < nStar θ 0 := by dsimp [nStar]; linarith
    have hn_lt : nStar θ 0 < 10 := by dsimp [nStar]; linarith
    have hderiv_1 : HasDerivAt (fun t ↦ benchmarkStdDev 1 t 1)
        (-(1 / 2 : ℝ) * (1 + nStar θ 0)⁻¹ * (Real.sqrt (1 + nStar θ 0))⁻¹) (nStar θ 0) := by
      have hpos_arg : 0 < 1 + nStar θ 0 := by linarith
      have hlin : HasDerivAt (fun t : ℝ ↦ 1 + 1 * t) 1 (nStar θ 0) := by
        simpa using ((hasDerivAt_id' (nStar θ 0)).const_mul 1).const_add 1
      have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + 1 * t))
          (1 / (2 * Real.sqrt (1 + 1 * nStar θ 0))) (nStar θ 0) :=
        hlin.sqrt (by simpa using hpos_arg.ne')
      have hinv := hsqrt.inv (Real.sqrt_pos.2 (by simpa using hpos_arg)).ne'
      refine (hinv.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
      · simp [benchmarkStdDev_def, div_eq_mul_inv]
      · field_simp
        rw [Real.sq_sqrt (by simpa using hpos_arg.le)]
    have hderiv_0 : HasDerivAt (fun t ↦ benchmarkStdDev 1 t 1) (-(1 / 2 : ℝ)) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ 1 + 1 * t) 1 (0 : ℝ) := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul 1).const_add 1
      have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + 1 * t))
          (1 / (2 * Real.sqrt (1 + 1 * 0))) 0 := hlin.sqrt (by norm_num)
      have hinv := hsqrt.inv (by norm_num)
      refine (hinv.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
      · simp [benchmarkStdDev_def, div_eq_mul_inv]
      · norm_num
    have hcrit : criticalSamplingCost (h 0) (q 0) (fun i ↦ g 0 i x₀) (σ 0) = c₀ := by
      rw [criticalSamplingCost_def, customerSumA_def]
      have hd0 : derivWithin (fun t ↦ h 0 t (σ 0)) (Set.Ici 0) 0 = -(1 / 2 : ℝ) := by
        rw [(hderiv_0.hasDerivWithinAt).derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)]
      rw [hd0]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, q, g, zero_div,
        TauCeti.Probability.gaussianPDFReal_zero_one, zero_pow two_ne_zero, zero_div, neg_zero,
        Real.exp_zero, mul_one, one_mul, c₀]
      ring
    have hpow_eq : (1 + nStar θ 0) * Real.sqrt (1 + nStar θ 0) = c₀ / θ := by
      have h1n : 1 + nStar θ 0 = (c₀ / θ) ^ (2 / 3 : ℝ) := by dsimp [nStar]; ring
      have hrpos : 0 < c₀ / θ := div_pos hc₀_pos hθ_pos
      calc (1 + nStar θ 0) * Real.sqrt (1 + nStar θ 0)
          = (c₀ / θ) ^ (2 / 3 : ℝ) * ((c₀ / θ) ^ (2 / 3 : ℝ)) ^ (1 / 2 : ℝ) := by
            rw [h1n, Real.sqrt_eq_rpow]
        _ = (c₀ / θ) ^ (2 / 3 : ℝ) * (c₀ / θ) ^ (1 / 3 : ℝ) := by
            rw [← Real.rpow_mul hrpos.le]; norm_num
        _ = (c₀ / θ) ^ ((2 / 3 : ℝ) + 1 / 3) := by rw [← Real.rpow_add hrpos]
        _ = c₀ / θ := by norm_num
    have hroot : deriv (customerSubproblemObj θ (h 0) (q 0) (fun i ↦ g 0 i x₀) (σ 0))
        (nStar θ 0) = 0 := by
      rw [deriv_customerSubproblemObj_of_pos _ _ _ (hh 0) zero_lt_one hn_pos,
        derivWithin_of_mem_nhds (Ici_mem_nhds hn_pos), hderiv_1.deriv, customerSumA_def]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, q, g, zero_div,
        TauCeti.Probability.gaussianPDFReal_zero_one, zero_pow two_ne_zero, zero_div, neg_zero,
        Real.exp_zero, mul_one, one_mul]
      have hmul_inv : ((1 + nStar θ 0)⁻¹ * (Real.sqrt (1 + nStar θ 0))⁻¹) = (c₀ / θ)⁻¹ := by
        rw [← mul_inv, hpow_eq]
      calc θ + -(1 / 2 : ℝ) * (1 + nStar θ 0)⁻¹ *
            (Real.sqrt (1 + nStar θ 0))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹
          = θ + -(1 / 2 : ℝ) * ((1 + nStar θ 0)⁻¹ * (Real.sqrt (1 + nStar θ 0))⁻¹) *
              (Real.sqrt (2 * Real.pi))⁻¹ := by ring
        _ = θ + -(1 / 2 : ℝ) * (c₀ / θ)⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ := by rw [hmul_inv]
        _ = 0 := by
            rw [inv_div]
            dsimp [c₀]
            field_simp [(Real.sqrt_pos.2 (by positivity)).ne']
            ring
    exact ⟨hn_pos, hn_lt, hθ_pos, by linarith [hcrit, hθ.2], hroot⟩
  refine ⟨⟨isOpen_Ioo, hθ₀_mem, fun θ hθ ↦ ?_⟩, hh, fun _ ↦ zero_lt_one, fun _ _ ↦ zero_lt_one,
      ?_, ?_⟩
  · obtain ⟨hn_pos, hn_lt, hθ_pos, hθ_crit, hroot⟩ := hroot_all θ hθ
    have hmin_1d := (subproblem_root_uniqueMin_iff θ (fun i ↦ g 0 i x₀) (hh 0) zero_lt_one
      (fun _ ↦ zero_lt_one) hn_pos).2 ⟨hθ_pos, hθ_crit, hroot⟩
    have hn_box : nStar θ ∈ learningBox 1 10 := fun l ↦ by
      fin_cases l; exact ⟨hn_pos.le, hn_lt.le⟩
    refine ⟨⟨hx₀_mem, hn_box, fun x hx ↦ ?_, 1, zero_lt_one, fun n hn ↦ ?_⟩, fun l ↦ ?_⟩
    · simp only [abstractObj_eq_sum_customerSubproblemObj, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, g]
      linarith [hr_min x hx]
    · simp only [abstractObj_eq_sum_customerSubproblemObj, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton]
      have hle := hmin_1d.1 (hn.1 0).1
      change customerSubproblemObj θ (h 0) (q 0) (fun i ↦ g 0 i x₀) (σ 0) (nStar θ 0) ≤
        customerSubproblemObj θ (h 0) (q 0) (fun i ↦ g 0 i x₀) (σ 0) (n 0) at hle
      linarith
    · fin_cases l; exact ⟨hn_pos, hn_lt⟩
  · have hn₀_pos := (hroot_all θ₀ hθ₀_mem).1
    have hcd := (contDiffOn_benchmarkStdDev_prod zero_lt_one).contDiffAt
      ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds (Set.mk_mem_prod zero_lt_one hn₀_pos))
    exact hcd.comp (nStar θ₀ 0) (contDiffAt_const.prodMk contDiffAt_id)
  · exact deriv_deriv_benchmarkStdDev_pos zero_lt_one zero_lt_one (hroot_all θ₀ hθ₀_mem).1

/-- Joint intended-domain non-vacuity witness for the `σ_j` comparative statics theorems on
`benchmarkStdDev 1` (`m = 1, k = 1, b = 10, d = c₀ / 8, θ₀ = 1`): all hypotheses of
`strictMonoOn_nStar_sigma`, `hasDerivAt_nStar_sigma_and_pos`, and
`hasDerivAt_valueStar_sigma_and_pos` hold simultaneously on a genuine non-degenerate instance. -/
theorem benchmark_sigma_isLocalRegularAt_witness :
    let c₀ : ℝ := (2 * Real.sqrt (2 * Real.pi))⁻¹
    let d₀ : Fin 1 → ℝ := fun _ ↦ c₀ / 8
    let T : Set ℝ := Set.Ioo (1 / 2 : ℝ) 2
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
    let r : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-100 : ℝ))
    let h : Fin 1 → ℝ → ℝ → ℝ := fun _ ↦ benchmarkStdDev 1
    let q : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let g : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ _ ↦ 0
    let nStar : ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun σ ↦ WithLp.toLp 2 (fun _ ↦ 4 * σ ^ (2 / 3 : ℝ) - 1)
    IsLocalRegularAt (fun θ x n ↦ abstractObj 0 d₀ r h q g (fun _ ↦ θ) x n)
        (facilitySet 1 1) 10 T 1 x₀ nStar ∧
      (∀ l, IsLearningStdDev (h l)) ∧ (∀ θ ∈ T, ∀ l, 0 < (fun _ : Fin 1 ↦ θ) l) ∧
      (∀ l i, 0 < q l i) ∧
      ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ h 0 p.2 p.1) (Set.Ioi 0 ×ˢ Set.Ioi 0) ∧
      0 < deriv (fun t ↦ deriv (fun s ↦ h 0 s 1) t) (nStar 1 0) := by
  intro c₀ d₀ T x₀ r h q g nStar
  have hc₀_pos : 0 < c₀ := by
    dsimp [c₀]
    exact inv_pos.2 (mul_pos two_pos (Real.sqrt_pos.2 (by positivity)))
  have hh : ∀ l, IsLearningStdDev (h l) := fun _ ↦ isLearningStdDev_benchmarkStdDev zero_lt_one
  have hx₀_mem : x₀ ∈ facilitySet 1 1 := by
    refine ⟨fun _ ↦ Or.inr rfl, ?_⟩
    simp [x₀]
  have hr_min : ∀ x ∈ facilitySet 1 1, inner ℝ r x₀ ≤ inner ℝ r x := by
    intro x hx
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, x₀, r]
    rcases hx.1 0 with h0 | h1
    · rw [h0]; norm_num
    · rw [h1]
  have hroot_all : ∀ θ ∈ T, 0 < nStar θ 0 ∧ nStar θ 0 < 10 ∧
      d₀ 0 < criticalSamplingCost (h 0) (q 0) (fun i ↦ g 0 i x₀) θ ∧
      deriv (customerSubproblemObj (d₀ 0) (h 0) (q 0) (fun i ↦ g 0 i x₀) θ) (nStar θ 0) = 0 := by
    intro θ hθ
    have hθ_pos : 0 < θ := lt_trans (by norm_num) hθ.1
    have hgt_quarter : (1 / 4 : ℝ) < θ ^ (2 / 3 : ℝ) := by
      have h14 : (1 / 4 : ℝ) = (1 / 8 : ℝ) ^ (2 / 3 : ℝ) := by
        rw [show (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ 3 by norm_num, ← Real.rpow_natCast (1 / 2 : ℝ) 3,
          ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [h14]
      exact Real.rpow_lt_rpow (by norm_num) (by linarith [hθ.1]) (by norm_num)
    have hlt_2 : θ ^ (2 / 3 : ℝ) < 2 := by
      have hlt_pow : θ ^ (2 / 3 : ℝ) < (2 : ℝ) ^ (2 / 3 : ℝ) :=
        Real.rpow_lt_rpow hθ_pos.le hθ.2 (by norm_num)
      have h2_bound : (2 : ℝ) ^ (2 / 3 : ℝ) < 2 := by
        have h1 : (2 : ℝ) ^ (2 / 3 : ℝ) < (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
        simpa using h1
      exact hlt_pow.trans h2_bound
    have hn_pos : 0 < nStar θ 0 := by dsimp [nStar]; linarith
    have hn_lt : nStar θ 0 < 10 := by dsimp [nStar]; linarith
    have hderiv_1 : HasDerivAt (fun t ↦ benchmarkStdDev 1 t θ)
        (-(θ / 2 : ℝ) * (1 + nStar θ 0)⁻¹ * (Real.sqrt (1 + nStar θ 0))⁻¹) (nStar θ 0) := by
      have hpos_arg : 0 < 1 + nStar θ 0 := by linarith
      have hlin : HasDerivAt (fun t : ℝ ↦ 1 + 1 * t) 1 (nStar θ 0) := by
        simpa using ((hasDerivAt_id' (nStar θ 0)).const_mul 1).const_add 1
      have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + 1 * t))
          (1 / (2 * Real.sqrt (1 + 1 * nStar θ 0))) (nStar θ 0) :=
        hlin.sqrt (by simpa using hpos_arg.ne')
      have hinv := (hsqrt.inv (Real.sqrt_pos.2 (by simpa using hpos_arg)).ne').const_mul θ
      refine (hinv.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
      · simp [benchmarkStdDev_def, div_eq_mul_inv]
      · field_simp
        rw [Real.sq_sqrt (by simpa using hpos_arg.le)]
    have hderiv_0 : HasDerivAt (fun t ↦ benchmarkStdDev 1 t θ) (-(θ / 2 : ℝ)) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ 1 + 1 * t) 1 (0 : ℝ) := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul 1).const_add 1
      have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + 1 * t))
          (1 / (2 * Real.sqrt (1 + 1 * 0))) 0 := hlin.sqrt (by norm_num)
      have hinv := (hsqrt.inv (by norm_num)).const_mul θ
      refine (hinv.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
      · simp [benchmarkStdDev_def, div_eq_mul_inv]
      · norm_num; ring
    have hcrit : criticalSamplingCost (h 0) (q 0) (fun i ↦ g 0 i x₀) θ = θ * c₀ := by
      rw [criticalSamplingCost_def, customerSumA_def]
      have hd0 : derivWithin (fun t ↦ h 0 t θ) (Set.Ici 0) 0 = -(θ / 2 : ℝ) := by
        rw [(hderiv_0.hasDerivWithinAt).derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)]
      rw [hd0]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, q, g, zero_div,
        TauCeti.Probability.gaussianPDFReal_zero_one, zero_pow two_ne_zero, zero_div, neg_zero,
        Real.exp_zero, mul_one, one_mul, c₀]
      ring
    have hpow_eq : (1 + nStar θ 0) * Real.sqrt (1 + nStar θ 0) = 8 * θ := by
      have h1n : 1 + nStar θ 0 = 4 * θ ^ (2 / 3 : ℝ) := by dsimp [nStar]; ring
      have hsqrt4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      rw [h1n, Real.sqrt_mul (by norm_num), hsqrt4, Real.sqrt_eq_rpow]
      calc (4 * θ ^ (2 / 3 : ℝ)) * (2 * (θ ^ (2 / 3 : ℝ)) ^ (1 / 2 : ℝ))
          = 8 * (θ ^ (2 / 3 : ℝ) * θ ^ (1 / 3 : ℝ)) := by
            rw [← Real.rpow_mul hθ_pos.le]; norm_num; ring
        _ = 8 * θ ^ ((2 / 3 : ℝ) + 1 / 3) := by rw [← Real.rpow_add hθ_pos]
        _ = 8 * θ := by norm_num
    have hroot : deriv (customerSubproblemObj (d₀ 0) (h 0) (q 0) (fun i ↦ g 0 i x₀) θ)
        (nStar θ 0) = 0 := by
      rw [deriv_customerSubproblemObj_of_pos _ _ _ (hh 0) hθ_pos hn_pos,
        derivWithin_of_mem_nhds (Ici_mem_nhds hn_pos), hderiv_1.deriv, customerSumA_def]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, q, g, zero_div,
        TauCeti.Probability.gaussianPDFReal_zero_one, zero_pow two_ne_zero, zero_div, neg_zero,
        Real.exp_zero, mul_one, one_mul]
      have hmul_inv : ((1 + nStar θ 0)⁻¹ * (Real.sqrt (1 + nStar θ 0))⁻¹) = (8 * θ)⁻¹ := by
        rw [← mul_inv, hpow_eq]
      calc d₀ 0 + -(θ / 2) * (1 + nStar θ 0)⁻¹ *
            (Real.sqrt (1 + nStar θ 0))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹
          = d₀ 0 + -(θ / 2) * ((1 + nStar θ 0)⁻¹ * (Real.sqrt (1 + nStar θ 0))⁻¹) *
              (Real.sqrt (2 * Real.pi))⁻¹ := by ring
        _ = d₀ 0 + -(θ / 2) * (8 * θ)⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ := by rw [hmul_inv]
        _ = 0 := by
            dsimp [d₀, c₀]
            field_simp [hθ_pos.ne', (Real.sqrt_pos.2 (by positivity)).ne']
            ring
    exact ⟨hn_pos, hn_lt, by rw [hcrit]; dsimp [d₀]; nlinarith [hθ.1, hc₀_pos], hroot⟩
  refine ⟨⟨isOpen_Ioo, ⟨by norm_num, by norm_num⟩, fun θ hθ ↦ ?_⟩, hh,
      fun θ hθ _ ↦ lt_trans (by norm_num) hθ.1, fun _ _ ↦ zero_lt_one,
      contDiffOn_benchmarkStdDev_prod zero_lt_one, ?_⟩
  · obtain ⟨hn_pos, hn_lt, hd_lt, hroot⟩ := hroot_all θ hθ
    have hθ_pos : 0 < θ := lt_trans (by norm_num) hθ.1
    have hmin_1d := (subproblem_root_uniqueMin_iff (d₀ 0) (fun i ↦ g 0 i x₀) (hh 0) hθ_pos
      (fun _ ↦ zero_lt_one) hn_pos).2 ⟨by dsimp [d₀]; positivity, hd_lt, hroot⟩
    have hn_box : nStar θ ∈ learningBox 1 10 := fun l ↦ by
      fin_cases l; exact ⟨hn_pos.le, hn_lt.le⟩
    refine ⟨⟨hx₀_mem, hn_box, fun x hx ↦ ?_, 1, zero_lt_one, fun n hn ↦ ?_⟩, fun l ↦ ?_⟩
    · simp only [abstractObj_eq_sum_customerSubproblemObj, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton, g]
      linarith [hr_min x hx]
    · simp only [abstractObj_eq_sum_customerSubproblemObj, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton]
      have hle := hmin_1d.1 (hn.1 0).1
      change customerSubproblemObj (d₀ 0) (h 0) (q 0) (fun i ↦ g 0 i x₀) θ (nStar θ 0) ≤
        customerSubproblemObj (d₀ 0) (h 0) (q 0) (fun i ↦ g 0 i x₀) θ (n 0) at hle
      linarith
    · fin_cases l; exact ⟨hn_pos, hn_lt⟩
  · exact deriv_deriv_benchmarkStdDev_pos zero_lt_one zero_lt_one
      (hroot_all 1 ⟨by norm_num, by norm_num⟩).1

/-! ### Flat-Curvature Counterexample to `thm:cs_min` Differentiability (`Note #3`) -/

private lemma hasDerivAt_flat_n (σ t : ℝ) :
    HasDerivAt (fun s ↦ flatLearningStdDev s σ) (σ * (-(t ^ 2 + 1) * Real.exp (-t))) t := by
  have hpoly : HasDerivAt (fun s : ℝ ↦ s ^ 2 + 2 * s + 3) (2 * t + 2) t := by
    have h1 := ((hasDerivAt_id' t).fun_pow 2).add ((hasDerivAt_id' t).const_mul 2)
    simpa [add_assoc] using (h1.add_const 3).congr_deriv (by ring)
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_id' t).neg.exp
  have hbase : HasDerivAt (fun s : ℝ ↦ (s ^ 2 + 2 * s + 3) * Real.exp (-s))
      (-(t ^ 2 + 1) * Real.exp (-t)) t :=
    (hpoly.mul hexp).congr_deriv (by ring)
  exact ((hbase.const_add 1).const_mul σ).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ (flatLearningStdDev_def _ _).symm)

private lemma hasDerivAt_flat_deriv (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ -(s ^ 2 + 1) * Real.exp (-s))
      ((t - 1) ^ 2 * Real.exp (-t)) t := by
  have hpoly : HasDerivAt (fun s : ℝ ↦ -(s ^ 2 + 1)) (-(2 * t)) t := by
    have h1 := (((hasDerivAt_id' t).fun_pow 2).add_const 1).neg
    exact h1.congr_deriv (by simp)
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_id' t).neg.exp
  exact (hpoly.mul hexp).congr_deriv (by ring)

private lemma flat_criticalSamplingCost (σ : ℝ) :
    criticalSamplingCost flatLearningStdDev (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 0) σ =
      σ * gaussianPDFReal 0 1 0 := by
  rw [criticalSamplingCost_def, customerSumA_def]
  have hd0 : derivWithin (fun t ↦ flatLearningStdDev t σ) (Set.Ici 0) 0 = -σ := by
    rw [(hasDerivAt_flat_n σ 0).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)]
    simp
  rw [hd0]
  simp [zero_div]

private lemma exists_unique_flat_root_Ioo {d σ : ℝ} (hσ : 0 < σ) (hd_pos : 0 < d)
    (hd_lt : d < σ * gaussianPDFReal 0 1 0)
    (hd_gt4 : σ * 17 * Real.exp (-4) * gaussianPDFReal 0 1 0 < d) :
    ∃! n : ℝ, n ∈ Set.Ioo 0 4 ∧
      deriv (customerSubproblemObj d flatLearningStdDev (fun _ : Fin 1 ↦ 1)
        (fun _ : Fin 1 ↦ 0) σ) n = 0 := by
  have hh := isLearningStdDev_flatLearningStdDev
  have hcrit : d < criticalSamplingCost flatLearningStdDev (fun _ : Fin 1 ↦ 1)
      (fun _ : Fin 1 ↦ 0) σ := by
    rwa [flat_criticalSamplingCost]
  obtain ⟨n, ⟨hn_pos, hn_root⟩, hn_uniq⟩ :=
    (subproblem_existsUnique_root_iff d (fun _ : Fin 1 ↦ 0) hh hσ (fun _ ↦ one_pos)).2
      ⟨hd_pos, hcrit⟩
  have h4_pos : (0 : ℝ) < 4 := by norm_num
  have hderiv4 : deriv (customerSubproblemObj d flatLearningStdDev (fun _ : Fin 1 ↦ 1)
      (fun _ : Fin 1 ↦ 0) σ) 4 =
      d - σ * 17 * Real.exp (-4) * gaussianPDFReal 0 1 0 := by
    rw [deriv_customerSubproblemObj_of_pos d (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 0) hh hσ h4_pos,
      derivWithin_of_mem_nhds (Ici_mem_nhds h4_pos), (hasDerivAt_flat_n σ 4).deriv,
      customerSumA_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul, zero_div]
    ring
  have hmono := (subproblem_strictConvexOn_and_strictMonoOn_derivWithin d (fun _ : Fin 1 ↦ 0)
    hh hσ (fun _ ↦ one_pos)).2
  have hn_lt4 : n < 4 := by
    by_contra! hge4
    have h4_gt0 : 0 < deriv (customerSubproblemObj d flatLearningStdDev (fun _ : Fin 1 ↦ 1)
        (fun _ : Fin 1 ↦ 0) σ) 4 := by linarith
    rw [← derivWithin_of_mem_nhds (Ici_mem_nhds h4_pos)] at h4_gt0
    rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hn_pos)] at hn_root
    rcases eq_or_lt_of_le hge4 with rfl | hlt4
    · linarith
    · have := hmono (Set.mem_Ici.2 h4_pos.le) (Set.mem_Ici.2 hn_pos.le) hlt4
      linarith
  exact ⟨n, ⟨⟨hn_pos, hn_lt4⟩, hn_root⟩, fun y ⟨hy, hyr⟩ ↦ hn_uniq y ⟨hy.1, hyr⟩⟩

/-- **Note #3 (`thm:cs_min`) counterexample**: under `flatLearningStdDev` (which satisfies
`IsLearningStdDev` and joint `ContDiff ℝ 2` smoothness) and `g = 0`, at `dStar = 2 e⁻¹ φ(0)` and
`σ₀ = 1`, `IsLocalRegularAt` holds on open neighborhoods `T_d ∋ dStar` and `T_σ ∋ 1` with
`n*(dStar) = 1` and `n*(1) = 1`, yet `n*` fails differentiability in both `d` (at `dStar`) and `σ`
(at `1`) because `φ''(1) = 0`. -/
theorem thm_cs_min_flat_nondiff_counterexample :
    let h : Fin 1 → ℝ → ℝ → ℝ := fun _ ↦ flatLearningStdDev
    let q : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 1
    let g : Fin 1 → Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ _ ↦ 0
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
    let r : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-100 : ℝ))
    let c₀ : ℝ := gaussianPDFReal 0 1 0
    let dStar : ℝ := 2 * Real.exp (-1) * c₀
    (∀ l, IsLearningStdDev (h l)) ∧
      ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ h 0 p.2 p.1) ∧
      (∃ (T_d : Set ℝ) (nStar_d : ℝ → EuclideanSpace ℝ (Fin 1)),
        IsLocalRegularAt (fun θ x n ↦ abstractObj 0 (fun _ ↦ θ) r h q g (fun _ ↦ 1) x n)
          (facilitySet 1 1) 4 T_d dStar x₀ nStar_d ∧
        nStar_d dStar 0 = 1 ∧
        ¬ DifferentiableAt ℝ (fun θ ↦ nStar_d θ 0) dStar) ∧
      (∃ (T_σ : Set ℝ) (nStar_σ : ℝ → EuclideanSpace ℝ (Fin 1)),
        IsLocalRegularAt (fun θ x n ↦ abstractObj 0 (fun _ ↦ dStar) r h q g (fun _ ↦ θ) x n)
          (facilitySet 1 1) 4 T_σ 1 x₀ nStar_σ ∧
        (∀ θ ∈ T_σ, ∀ l, 0 < (fun _ : Fin 1 ↦ θ) l) ∧
        nStar_σ 1 0 = 1 ∧
        ¬ DifferentiableAt ℝ (fun θ ↦ nStar_σ θ 0) 1) := by
  intro h q g x₀ r c₀ dStar
  have hh_flat : IsLearningStdDev flatLearningStdDev := isLearningStdDev_flatLearningStdDev
  have hh : ∀ l, IsLearningStdDev (h l) := fun _ ↦ hh_flat
  have hc₀_pos : 0 < c₀ := by
    dsimp [c₀]
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    positivity
  have hdStar_pos : 0 < dStar := by dsimp [dStar]; positivity
  have h2_lt_e : 2 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he3_eq : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    norm_num
  have h17_lt_e3 : 17 < Real.exp 3 := by
    have h27 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hsq : (2.7 : ℝ) * 2.7 < Real.exp 1 * Real.exp 1 := mul_lt_mul' h27.le h27 (by positivity)
      (by positivity)
    have hcb : (2.7 : ℝ) * 2.7 * 2.7 < Real.exp 1 * Real.exp 1 * Real.exp 1 :=
      mul_lt_mul' hsq.le h27 (by positivity) (by positivity)
    linarith
  have h17e4_lt : 17 * Real.exp (-4) < Real.exp (-1) := by
    have hmul := mul_lt_mul_of_pos_right h17_lt_e3 (Real.exp_pos (-4))
    rwa [← Real.exp_add, show (3 : ℝ) + -4 = -1 by norm_num] at hmul
  have hdStar_lt_c0 : dStar < c₀ := by
    have h2e : 2 * Real.exp (-1) < 1 := by
      have hmul := mul_lt_mul_of_pos_right h2_lt_e (Real.exp_pos (-1))
      rwa [← Real.exp_add, show (1 : ℝ) + -1 = 0 by norm_num, Real.exp_zero] at hmul
    dsimp [dStar]
    nlinarith
  have hx₀_mem : x₀ ∈ facilitySet 1 1 := ⟨fun _ ↦ Or.inr rfl, by simp [x₀]⟩
  have hr_min : ∀ x ∈ facilitySet 1 1, inner ℝ r x₀ ≤ inner ℝ r x := fun x hx ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, x₀, r]
    rcases hx.1 0 with h0 | h1
    · rw [h0]; norm_num
    · rw [h1]
  have hfoc_eq : ∀ d σ t : ℝ, 0 < σ → 0 < t →
      deriv (customerSubproblemObj d flatLearningStdDev (fun _ : Fin 1 ↦ 1)
        (fun _ : Fin 1 ↦ 0) σ) t =
        d + σ * (-(t ^ 2 + 1) * Real.exp (-t)) * c₀ := fun d σ t hσ ht ↦ by
    rw [deriv_customerSubproblemObj_of_pos d _ _ hh_flat hσ ht,
      derivWithin_of_mem_nhds (Ici_mem_nhds ht), (hasDerivAt_flat_n σ t).deriv, customerSumA_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul, zero_div, c₀]
  have hroot_1 : deriv (customerSubproblemObj dStar flatLearningStdDev (fun _ : Fin 1 ↦ 1)
      (fun _ : Fin 1 ↦ 0) 1) 1 = 0 := by
    rw [hfoc_eq dStar 1 1 one_pos one_pos]
    dsimp [dStar]
    ring
  refine ⟨hh, contDiff_flatLearningStdDev, ?_, ?_⟩
  · classical
    let T_d : Set ℝ := Set.Ioo (dStar / 2) ((dStar + c₀) / 2)
    have hd_spec : ∀ θ ∈ T_d,
        0 < θ ∧ θ < 1 * gaussianPDFReal 0 1 0 ∧
          1 * 17 * Real.exp (-4) * gaussianPDFReal 0 1 0 < θ := fun θ hθ ↦ by
      refine ⟨lt_trans (half_pos hdStar_pos) hθ.1, ?_, ?_⟩
      · have : θ < c₀ := by linarith [hθ.2, hdStar_lt_c0]
        simpa [c₀] using this
      · have : 17 * Real.exp (-4) * c₀ < dStar / 2 := by
          dsimp [dStar]
          nlinarith [h17e4_lt, hc₀_pos]
        simpa [c₀] using this.trans hθ.1
    let nStar_d : ℝ → EuclideanSpace ℝ (Fin 1) := fun θ ↦
      WithLp.toLp 2 fun _ : Fin 1 ↦
        if hθ : θ ∈ T_d then
          Classical.choose (exists_unique_flat_root_Ioo one_pos
            (hd_spec θ hθ).1 (hd_spec θ hθ).2.1 (hd_spec θ hθ).2.2)
        else 1
    have hn_d_prop : ∀ θ (hθ : θ ∈ T_d), nStar_d θ 0 ∈ Set.Ioo (0 : ℝ) 4 ∧
        deriv (customerSubproblemObj θ flatLearningStdDev (fun _ : Fin 1 ↦ 1)
          (fun _ : Fin 1 ↦ 0) 1) (nStar_d θ 0) = 0 := fun θ hθ ↦ by
      have hch := Classical.choose_spec (exists_unique_flat_root_Ioo one_pos
        (hd_spec θ hθ).1 (hd_spec θ hθ).2.1 (hd_spec θ hθ).2.2)
      have hval : nStar_d θ 0 = Classical.choose (exists_unique_flat_root_Ioo one_pos
          (hd_spec θ hθ).1 (hd_spec θ hθ).2.1 (hd_spec θ hθ).2.2) := by
        change (if hθ' : θ ∈ T_d then _ else 1) = _
        split_ifs
        rfl
      rw [hval]
      exact hch.1
    have hdStar_mem : dStar ∈ T_d := ⟨by linarith, by linarith⟩
    have hn_d_at_1 : nStar_d dStar 0 = 1 := by
      have huniq := (Classical.choose_spec (exists_unique_flat_root_Ioo one_pos
        (hd_spec dStar hdStar_mem).1 (hd_spec dStar hdStar_mem).2.1
        (hd_spec dStar hdStar_mem).2.2)).2
      have h1 : (1 : ℝ) ∈ Set.Ioo (0 : ℝ) 4 ∧
          deriv (customerSubproblemObj dStar flatLearningStdDev (fun _ : Fin 1 ↦ 1)
            (fun _ : Fin 1 ↦ 0) 1) 1 = 0 := ⟨⟨by norm_num, by norm_num⟩, hroot_1⟩
      have heq := (huniq 1 h1).symm
      have hval : nStar_d dStar 0 = Classical.choose (exists_unique_flat_root_Ioo one_pos
          (hd_spec dStar hdStar_mem).1 (hd_spec dStar hdStar_mem).2.1
          (hd_spec dStar hdStar_mem).2.2) := by
        change (if hθ' : dStar ∈ T_d then _ else 1) = _
        split_ifs
        rfl
      exact hval.trans heq
    have hreg_d : IsLocalRegularAt
        (fun θ x n ↦ abstractObj 0 (fun _ ↦ θ) r h q g (fun _ ↦ 1) x n)
        (facilitySet 1 1) 4 T_d dStar x₀ nStar_d := by
      refine ⟨isOpen_Ioo, hdStar_mem, fun θ hθ ↦ ?_⟩
      obtain ⟨⟨hn_pos, hn_lt4⟩, hroot⟩ := hn_d_prop θ hθ
      have hcrit : θ < criticalSamplingCost flatLearningStdDev (fun _ : Fin 1 ↦ 1)
          (fun _ : Fin 1 ↦ 0) 1 := by
        rw [flat_criticalSamplingCost, one_mul]
        simpa only [one_mul] using (hd_spec θ hθ).2.1
      have hmin_1d := (subproblem_root_uniqueMin_iff θ (fun _ : Fin 1 ↦ 0) hh_flat one_pos
        (fun _ ↦ one_pos) hn_pos).2 ⟨(hd_spec θ hθ).1, hcrit, hroot⟩
      have hn_box : nStar_d θ ∈ learningBox 1 4 := fun l ↦ by
        fin_cases l; exact ⟨hn_pos.le, hn_lt4.le⟩
      refine ⟨⟨hx₀_mem, hn_box, fun x hx ↦ ?_, 1, one_pos, fun n hn ↦ ?_⟩, fun l ↦ ?_⟩
      · simp only [abstractObj_eq_sum_customerSubproblemObj, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton, g]
        linarith [hr_min x hx]
      · simp only [abstractObj_eq_sum_customerSubproblemObj, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton]
        have hle := hmin_1d.1 (hn.1 0).1
        change customerSubproblemObj θ (h 0) (q 0) (fun i ↦ g 0 i x₀) 1 (nStar_d θ 0) ≤
          customerSubproblemObj θ (h 0) (q 0) (fun i ↦ g 0 i x₀) 1 (n 0) at hle
        linarith
      · fin_cases l; exact ⟨hn_pos, hn_lt4⟩
    refine ⟨T_d, nStar_d, hreg_d, hn_d_at_1, fun hdiff ↦ ?_⟩
    let F_d : ℝ → ℝ := fun θ ↦
      θ + (-(nStar_d θ 0 ^ 2 + 1) * Real.exp (-(nStar_d θ 0))) * c₀
    have hFd_zero : F_d =ᶠ[𝓝 dStar] 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds hdStar_mem] with θ hθ
      have hp := hn_d_prop θ hθ
      have hf := hfoc_eq θ 1 (nStar_d θ 0) one_pos hp.1.1
      rw [one_mul] at hf
      dsimp [F_d]
      rw [← hf]
      exact hp.2
    have hd0 : HasDerivAt F_d 0 dStar :=
      (hasDerivAt_const dStar (0 : ℝ)).congr_of_eventuallyEq hFd_zero
    have hcomp : HasDerivAt (fun θ ↦ -(nStar_d θ 0 ^ 2 + 1) * Real.exp (-(nStar_d θ 0)))
        0 dStar := by
      have hc := (hasDerivAt_flat_deriv (nStar_d dStar 0)).comp dStar hdiff.hasDerivAt
      refine (hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      rw [hn_d_at_1]
      ring
    have hd1 : HasDerivAt F_d 1 dStar := by
      refine (((hasDerivAt_id' dStar).add (hcomp.mul_const c₀)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      ring
    exact one_ne_zero (hd1.unique hd0)
  · classical
    let T_σ : Set ℝ := Set.Ioo (4 / 5 : ℝ) (3 / 2 : ℝ)
    have hσ_spec : ∀ θ ∈ T_σ, 0 < θ ∧ dStar < θ * gaussianPDFReal 0 1 0 ∧
        θ * 17 * Real.exp (-4) * gaussianPDFReal 0 1 0 < dStar := fun θ hθ ↦ by
      have hθ_pos : 0 < θ := lt_trans (by norm_num) hθ.1
      have h2e_lt_45 : 2 * Real.exp (-1) < 4 / 5 := by
        have h10 : 10 < 4 * Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hmul := mul_lt_mul_of_pos_right h10 (Real.exp_pos (-1))
        have he1 : Real.exp 1 * Real.exp (-1) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        rw [mul_assoc, he1, mul_one] at hmul
        linarith
      have h51_lt : (3 / 2 : ℝ) * 17 * Real.exp (-4) < 2 * Real.exp (-1) := by
        have hmul := mul_lt_mul_of_pos_right (show (51 / 2 : ℝ) < 2 * Real.exp 3 by linarith)
          (Real.exp_pos (-4))
        have he : Real.exp 3 * Real.exp (-4) = Real.exp (-1) := by
          rw [← Real.exp_add]; norm_num
        rw [mul_assoc, he] at hmul
        linarith
      refine ⟨hθ_pos, ?_, ?_⟩
      · have : 2 * Real.exp (-1) < θ := h2e_lt_45.trans hθ.1
        dsimp [dStar]
        nlinarith [hc₀_pos]
      · have h1 : θ * 17 * Real.exp (-4) < (3 / 2 : ℝ) * 17 * Real.exp (-4) := by
          nlinarith [hθ.2, Real.exp_pos (-4)]
        have h2 := h1.trans h51_lt
        dsimp [dStar]
        nlinarith [hc₀_pos]
    let nStar_σ : ℝ → EuclideanSpace ℝ (Fin 1) := fun θ ↦
      WithLp.toLp 2 fun _ : Fin 1 ↦
        if hθ : θ ∈ T_σ then
          Classical.choose (exists_unique_flat_root_Ioo (hσ_spec θ hθ).1
            hdStar_pos (hσ_spec θ hθ).2.1 (hσ_spec θ hθ).2.2)
        else 1
    have hn_σ_prop : ∀ θ (hθ : θ ∈ T_σ), nStar_σ θ 0 ∈ Set.Ioo (0 : ℝ) 4 ∧
        deriv (customerSubproblemObj dStar flatLearningStdDev (fun _ : Fin 1 ↦ 1)
          (fun _ : Fin 1 ↦ 0) θ) (nStar_σ θ 0) = 0 := fun θ hθ ↦ by
      have hch := Classical.choose_spec (exists_unique_flat_root_Ioo (hσ_spec θ hθ).1
        hdStar_pos (hσ_spec θ hθ).2.1 (hσ_spec θ hθ).2.2)
      have hval : nStar_σ θ 0 = Classical.choose (exists_unique_flat_root_Ioo (hσ_spec θ hθ).1
          hdStar_pos (hσ_spec θ hθ).2.1 (hσ_spec θ hθ).2.2) := by
        change (if hθ' : θ ∈ T_σ then _ else 1) = _
        split_ifs
        rfl
      rw [hval]
      exact hch.1
    have h1_mem : (1 : ℝ) ∈ T_σ := ⟨by norm_num, by norm_num⟩
    have hn_σ_at_1 : nStar_σ 1 0 = 1 := by
      have huniq := (Classical.choose_spec (exists_unique_flat_root_Ioo (hσ_spec 1 h1_mem).1
        hdStar_pos (hσ_spec 1 h1_mem).2.1 (hσ_spec 1 h1_mem).2.2)).2
      have h1 : (1 : ℝ) ∈ Set.Ioo (0 : ℝ) 4 ∧
          deriv (customerSubproblemObj dStar flatLearningStdDev (fun _ : Fin 1 ↦ 1)
            (fun _ : Fin 1 ↦ 0) 1) 1 = 0 := ⟨⟨by norm_num, by norm_num⟩, hroot_1⟩
      have heq := (huniq 1 h1).symm
      have hval : nStar_σ 1 0 = Classical.choose (exists_unique_flat_root_Ioo (hσ_spec 1 h1_mem).1
          hdStar_pos (hσ_spec 1 h1_mem).2.1 (hσ_spec 1 h1_mem).2.2) := by
        change (if hθ' : (1 : ℝ) ∈ T_σ then _ else 1) = _
        split_ifs
        rfl
      exact hval.trans heq
    have hreg_σ : IsLocalRegularAt
        (fun θ x n ↦ abstractObj 0 (fun _ ↦ dStar) r h q g (fun _ ↦ θ) x n)
        (facilitySet 1 1) 4 T_σ 1 x₀ nStar_σ := by
      refine ⟨isOpen_Ioo, h1_mem, fun θ hθ ↦ ?_⟩
      obtain ⟨⟨hn_pos, hn_lt4⟩, hroot⟩ := hn_σ_prop θ hθ
      have hcrit : dStar < criticalSamplingCost flatLearningStdDev (fun _ : Fin 1 ↦ 1)
          (fun _ : Fin 1 ↦ 0) θ := by
        rw [flat_criticalSamplingCost]
        exact (hσ_spec θ hθ).2.1
      have hmin_1d := (subproblem_root_uniqueMin_iff dStar (fun _ : Fin 1 ↦ 0) hh_flat
        (hσ_spec θ hθ).1 (fun _ ↦ one_pos) hn_pos).2 ⟨hdStar_pos, hcrit, hroot⟩
      have hn_box : nStar_σ θ ∈ learningBox 1 4 := fun l ↦ by
        fin_cases l; exact ⟨hn_pos.le, hn_lt4.le⟩
      refine ⟨⟨hx₀_mem, hn_box, fun x hx ↦ ?_, 1, one_pos, fun n hn ↦ ?_⟩, fun l ↦ ?_⟩
      · simp only [abstractObj_eq_sum_customerSubproblemObj, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton, g]
        linarith [hr_min x hx]
      · simp only [abstractObj_eq_sum_customerSubproblemObj, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton]
        have hle := hmin_1d.1 (hn.1 0).1
        change customerSubproblemObj dStar (h 0) (q 0) (fun i ↦ g 0 i x₀) θ (nStar_σ θ 0) ≤
          customerSubproblemObj dStar (h 0) (q 0) (fun i ↦ g 0 i x₀) θ (n 0) at hle
        linarith
      · fin_cases l; exact ⟨hn_pos, hn_lt4⟩
    refine ⟨T_σ, nStar_σ, hreg_σ, fun θ hθ _ ↦ (hσ_spec θ hθ).1, hn_σ_at_1, fun hdiff ↦ ?_⟩
    let F_σ : ℝ → ℝ := fun θ ↦
      dStar + θ * (-(nStar_σ θ 0 ^ 2 + 1) * Real.exp (-(nStar_σ θ 0))) * c₀
    have hFσ_zero : F_σ =ᶠ[𝓝 1] 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds h1_mem] with θ hθ
      have hp := hn_σ_prop θ hθ
      dsimp [F_σ]
      rw [← hfoc_eq dStar θ (nStar_σ θ 0) (hσ_spec θ hθ).1 hp.1.1]
      exact hp.2
    have hd0 : HasDerivAt F_σ 0 1 :=
      (hasDerivAt_const (1 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hFσ_zero
    have hcomp : HasDerivAt (fun θ ↦ -(nStar_σ θ 0 ^ 2 + 1) * Real.exp (-(nStar_σ θ 0))) 0 1 := by
      have hc := (hasDerivAt_flat_deriv (nStar_σ 1 0)).comp (1 : ℝ) hdiff.hasDerivAt
      refine (hc.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      rw [hn_σ_at_1]
      ring
    have hmul0 := (((hasDerivAt_id' (1 : ℝ)).mul hcomp).mul_const c₀).const_add dStar
    have hmul : HasDerivAt F_σ (-(2 * Real.exp (-1)) * c₀) 1 := by
      refine (hmul0.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      rw [hn_σ_at_1]
      ring
    have hd_val := hmul.unique hd0
    have hpos_val : 0 < 2 * Real.exp (-1) * c₀ := by positivity
    linarith

end Papers.arxiv_2609_37489
