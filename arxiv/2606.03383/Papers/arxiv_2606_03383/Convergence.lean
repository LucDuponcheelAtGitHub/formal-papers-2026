module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcel Kaiser, Tobias Sutter, "A Recursive
   Domain- and Objective-Adaptive Frank-Wolfe Algorithm", arXiv:2606.03383 (v2),
   https://arxiv.org/abs/2606.03383. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_03383.AnalysisTools
public import Papers.arxiv_2606_03383.RandomTools

/-!
# Convergence and Convergence Rate Results for Algorithm 2 (Section 3.3)

Formalizes Section 3.3 (`SEC:theoreticalResults`) of Kaiser–Sutter (`arXiv:2606.03383v2`):
union bounds, event measurability, uniform-continuity descent (`curv_modulus_bound`), unconditional
Theorem 1 (`asymptoticConvergence`, `adaptedAsymptoticConvergence`), rate-to-limit implications,
Theorem 2 (`convergenceRate`, `convergenceRate_explicit`), and `REM:adaptedConvergenceRate`.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_03383

open MeasureTheory Set TopologicalSpace Filter
open scoped Topology Pointwise RealInnerProductSpace ENNReal

variable {Ω H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

section

variable [MeasurableSpace Ω]

/-- Union bound on two events (`A` measurable): `P (A ∩ B) ≥ 1 - (a + b)`. -/
theorem prob_inter_ge_sub_add {P : Measure Ω} [IsProbabilityMeasure P] {A B : Set Ω}
    (hA_meas : MeasurableSet A) {a b : ℝ}
    (hA : ENNReal.ofReal (1 - a) ≤ P A) (hB : ENNReal.ofReal (1 - b) ≤ P B) :
    ENNReal.ofReal (1 - (a + b)) ≤ P (A ∩ B) := by
  by_cases hab : 1 - (a + b) ≤ 0
  · rw [ENNReal.ofReal_of_nonpos hab]; exact zero_le
  · have hsum : P (A ∪ B) + P (A ∩ B) = P A + P B := by
      rw [Set.union_comm, Set.inter_comm, add_comm (P A)]; exact measure_union_add_inter B hA_meas
    have hlhs : 1 + ENNReal.ofReal (1 - (a + b)) ≤
        ENNReal.ofReal (1 - a) + ENNReal.ofReal (1 - b) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (not_le.mp hab).le,
        show (1 : ℝ) + (1 - (a + b)) = (1 - a) + (1 - b) by ring]
      exact ENNReal.ofReal_add_le
    exact (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp (hlhs.trans ((add_le_add hA hB).trans
      (hsum ▸ add_le_add_left ((measure_mono (subset_univ _)).trans_eq measure_univ) _)))

/-- Union bound on three events (`A, B` measurable): `P (A ∩ B ∩ C) ≥ 1 - (a + b + c)`. -/
theorem prob_inter_three_ge {P : Measure Ω} [IsProbabilityMeasure P] {A B C : Set Ω}
    (hA_meas : MeasurableSet A) (hB_meas : MeasurableSet B) {a b c : ℝ}
    (hA : ENNReal.ofReal (1 - a) ≤ P A) (hB : ENNReal.ofReal (1 - b) ≤ P B)
    (hC : ENNReal.ofReal (1 - c) ≤ P C) :
    ENNReal.ofReal (1 - (a + b + c)) ≤ P (A ∩ B ∩ C) :=
  prob_inter_ge_sub_add (hA_meas.inter hB_meas) (prob_inter_ge_sub_add hA_meas hA hB) hC

private lemma measurableSet_limsup_dist_aux {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {u : ℕ → Ω → X} (hu : ∀ n, Measurable (u n)) (x : X) (η : ℝ) :
    MeasurableSet {ω : Ω | Filter.limsup
      (fun n : ℕ ↦ ENNReal.ofReal (dist (u (n + 1) ω) x)) atTop ≤ ENNReal.ofReal η} :=
  measurableSet_le (Measurable.limsup fun n ↦ ENNReal.measurable_ofReal.comp
    ((continuous_id.dist continuous_const).measurable.comp (hu (n + 1)))) measurable_const

/-- Measurability of the asymptotic Hausdorff concentration event from Assumption 1. -/
theorem measurableSet_limsup_dist_le [MeasurableSpace (ConvexBody H)] [BorelSpace (ConvexBody H)]
    {Dproc : ℕ → Ω → ConvexBody H} (hD : ∀ n, Measurable (Dproc n)) (D : ConvexBody H) (η₁ : ℝ) :
    MeasurableSet {ω : Ω | Filter.limsup
      (fun n : ℕ ↦ ENNReal.ofReal (dist (Dproc (n + 1) ω) D)) atTop ≤ ENNReal.ofReal η₁} :=
  measurableSet_limsup_dist_aux hD D η₁

/-- Measurability of the asymptotic $C^1$-norm concentration event from Assumption 3. -/
theorem measurableSet_limsup_func_le {E : ConvexBody H}
    {Fproc : ℕ → Ω → C1Convex E} (hF : ∀ n, Measurable (Fproc n)) (fE : C1Convex E) (η₂ : ℝ) :
    MeasurableSet {ω : Ω | Filter.limsup
      (fun n : ℕ ↦ ENNReal.ofReal (dist (Fproc (n + 1) ω) fE)) atTop ≤ ENNReal.ofReal η₂} :=
  measurableSet_limsup_dist_aux hF fE η₂

private lemma measurableSet_forall_le {φ : ℕ → Ω → ℝ} (hφ : ∀ n, Measurable (φ n))
    (b : ℕ → ℝ) (k : ℕ := 0) : MeasurableSet {ω : Ω | ∀ n : ℕ, k ≤ n → φ n ω ≤ b n} := by
  simpa only [ofPred_forall] using MeasurableSet.iInter fun n ↦
    MeasurableSet.iInter fun _ ↦ measurableSet_le (hφ n) measurable_const

/-- Measurability of the domain convergence-rate event `eventDomainRate` (Assumption 4). -/
theorem measurableSet_eventDomainRate [MeasurableSpace (ConvexBody H)] [BorelSpace (ConvexBody H)]
    {Dproc : ℕ → Ω → ConvexBody H} (hD : ∀ n, Measurable (Dproc n)) (D : ConvexBody H)
    (c₁ r₁ η₁ : ℝ) : MeasurableSet (eventDomainRate Dproc D c₁ r₁ η₁) := by
  rw [eventDomainRate_def]
  exact measurableSet_forall_le
    (fun n ↦ (continuous_id.dist continuous_const).measurable.comp (hD (n + 1))) _ 1

/-- Measurability of the gradient convergence-rate event `eventGradRate` (Assumption 4). -/
theorem measurableSet_eventGradRate {E : ConvexBody H}
    {Fproc : ℕ → Ω → C1Convex E} (hF : ∀ n, Measurable (Fproc n)) (fE : C1Convex E)
    (c₂ r₂ η₂ : ℝ) : MeasurableSet (eventGradRate Fproc fE c₂ r₂ η₂) := by
  rw [eventGradRate_def]
  exact measurableSet_forall_le
    (fun n ↦ (continuous_gradDist fE).measurable.comp (hF (n + 1))) _ 1

end

/-- Uniform-continuity descent modulus on $E \subseteq \mathrm{dom}(f)$: for every $\varepsilon > 0$
there exists $\delta > 0$ such that $f(x + \lambda (s - x)) - f(x) \le
\lambda \langle s - x \mid \nabla f(x) \rangle + \varepsilon \lambda$ whenever $x, s \in E$,
$\lambda \in [0, 1]$, and $\lambda\,\mathrm{diam}(E) < \delta$. -/
theorem curv_modulus_bound {domF : Set H} {f : H → ℝ} {gradF : H → H}
    (hf : IsC1ConvexOn domF f gradF) {E : ConvexBody H} (hEdom : (E : Set H) ⊆ domF)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ E, ∀ s ∈ E, ∀ l ∈ Set.Icc (0 : ℝ) 1,
      l * Metric.diam (E : Set H) < δ →
      f (x + l • (s - x)) - f x ≤ l * ⟪s - x, gradF x⟫ + ε * l := by
  set Δ := Metric.diam (E : Set H); have hΔ_nn : 0 ≤ Δ := Metric.diam_nonneg
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (E.isCompact.uniformContinuousOn_of_continuous (hf.continuousOn_grad.mono hEdom))
    (ε / (Δ + 1)) (div_pos hε (by linarith))
  refine ⟨δ, hδpos, fun x hx s hs l hl hlδ ↦ ?_⟩
  let g := hf.restrictToConvexBody hEdom; let xp : BodyPt E := ⟨x, hx⟩; let sp : BodyPt E := ⟨s, hs⟩
  have hftc : f (x + l • (s - x)) - f x =
      ∫ u in (0 : ℝ)..l, ⟪s - x, gradF (segPoint E xp sp u).val⟫ := by
    simpa [g, xp, sp, segPoint_val_eq_add_smul hl.1 hl.2] using
      g.sub_eq_integral_segment xp sp hl.1 hl.2
  have hcont : Continuous (fun u ↦ ⟪s - x, gradF (segPoint E xp sp u).val⟫) := by
    simp_rw [show ∀ u, gradF (segPoint E xp sp u).val = g.grad (segPoint E xp sp u) from
      fun _ ↦ (IsC1ConvexOn.restrictToConvexBody_grad hf hEdom _).symm]
    exact continuous_const.inner (g.grad.continuous.comp (continuous_segPoint E xp sp))
  have hsx : ‖s - x‖ ≤ Δ := by
    simpa [dist_eq_norm] using Metric.dist_le_diam_of_mem E.isCompact.isBounded hs hx
  have hpt : ∀ u ∈ Set.Icc (0 : ℝ) l,
      ⟪s - x, gradF (segPoint E xp sp u).val⟫ ≤ ⟪s - x, gradF x⟫ + ε := fun u hu ↦ by
    have hdist : dist (segPoint E xp sp u).val x < δ := by
      rw [dist_eq_norm, segPoint_val_eq_add_smul hu.1 (hu.2.trans hl.2), add_sub_cancel_left,
        norm_smul, Real.norm_of_nonneg hu.1]
      exact (mul_le_mul hu.2 hsx (norm_nonneg _) hl.1).trans_lt hlδ
    have hgd := (hδ _ (segPoint E xp sp u).mem x hx hdist).le; rw [dist_eq_norm] at hgd
    have := (real_inner_le_norm (s - x) (gradF (segPoint E xp sp u).val - gradF x)).trans
      (mul_le_mul hsx hgd (norm_nonneg _) hΔ_nn)
    have : Δ * (ε / (Δ + 1)) ≤ ε :=
      (mul_le_mul_of_nonneg_right (by linarith) (div_pos hε (by linarith)).le).trans_eq
        (mul_div_cancel₀ ε (by linarith))
    rw [inner_sub_right] at *; linarith
  have hint := intervalIntegral.integral_mono_on hl.1
    (hcont.intervalIntegrable (μ := volume) 0 l) intervalIntegrable_const hpt
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint; rw [hftc]; linarith

private lemma err_abs_le_lip_mul_diam {domF : Set H} {f : H → ℝ} {gradF : H → H}
    (hf : IsC1ConvexOn domF f gradF) {D E : ConvexBody H} (hDE : (D : Set H) ⊆ (E : Set H))
    (hEdom : (E : Set H) ⊆ domF) {x : H} (hx : x ∈ E) :
    |f x - optVal f D| ≤ lipschitzBound gradF E * Metric.diam (E : Set H) := by
  obtain ⟨xstar, hxstarD, hopt, _⟩ :=
    exists_minimizer_optVal (hf.continuousOn_val.mono (hDE.trans hEdom))
  rw [← hopt]; refine (abs_sub_le_lipschitzBound hf hEdom (hDE hxstarD) hx).trans
    (mul_le_mul_of_nonneg_left ?_ (lipschitzBound_nonneg gradF E))
  rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem E.isCompact.isBounded hx (hDE hxstarD)

private lemma bounded_err_of_mem_body {domF : Set H} {f : H → ℝ} {gradF : H → H}
    (hf : IsC1ConvexOn domF f gradF) {D E : ConvexBody H} (hDE : (D : Set H) ⊆ (E : Set H))
    (hEdom : (E : Set H) ⊆ domF) {xseq : ℕ → H} (hx : ∀ n, xseq n ∈ E) :
    IsBoundedUnder (· ≤ ·) atTop (fun n ↦ f (xseq n) - optVal f D) ∧
    IsBoundedUnder (· ≥ ·) atTop (fun n ↦ f (xseq n) - optVal f D) :=
  let h n := abs_le.mp (err_abs_le_lip_mul_diam hf hDE hEdom (hx n))
  ⟨⟨_, eventually_map.mpr (Eventually.of_forall fun n ↦ (h n).2)⟩,
   ⟨_, eventually_map.mpr (Eventually.of_forall fun n ↦ (h n).1)⟩⟩

/-- On $N$, $n \mapsto f(\mathbf{X}_n(\omega)) - \mathrm{P}^\star$ is bounded above and below. -/
theorem isBoundedUnder_err_on_eventN [MeasurableSpace Ω] [MeasurableSpace H]
    {domF : Set H} {f : H → ℝ} {gradF : H → H} (hf : IsC1ConvexOn domF f gradF)
    {Dproc : ℕ → Ω → ConvexBody H} {D E : ConvexBody H} {Fproc : ℕ → Ω → C1Convex E}
    {X0 : Ω → H} (hDE : (D : Set H) ⊆ (E : Set H)) (hEdom : (E : Set H) ⊆ domF)
    (run : StochasticFWRun Dproc E Fproc X0) {ω : Ω} (hω : ω ∈ eventN Dproc E X0) :
    IsBoundedUnder (· ≤ ·) atTop (fun n ↦ f (run.Xproc n ω) - optVal f D) ∧
    IsBoundedUnder (· ≥ ·) atTop (fun n ↦ f (run.Xproc n ω) - optVal f D) :=
  bounded_err_of_mem_body hf hDE hEdom fun n ↦ run.X_mem_E n ω hω

/-- On $N_0$, $n \mapsto f(\mathbf{X}_n(\omega)) - \mathrm{P}^\star$ is bounded above and below. -/
theorem isBoundedUnder_err_on_eventN0 [MeasurableSpace Ω] [MeasurableSpace H]
    {domF : Set H} {f : H → ℝ} {gradF : H → H} (hf : IsC1ConvexOn domF f gradF)
    {Dproc : ℕ → Ω → ConvexBody H} {D : ConvexBody H} {Eproc : Ω → ConvexBody H} {X0 : Ω → H}
    (run : KnownObjFWRun Dproc D Eproc domF gradF X0) {ω : Ω}
    (hω : ω ∈ eventN0 Dproc D Eproc domF X0) :
    IsBoundedUnder (· ≤ ·) atTop (fun n ↦ f (run.Xproc n ω) - optVal f D) ∧
    IsBoundedUnder (· ≥ ·) atTop (fun n ↦ f (run.Xproc n ω) - optVal f D) :=
  bounded_err_of_mem_body hf (mem_eventN0_iff.mp hω).2.1 (mem_eventN0_iff.mp hω).2.2.1
    fun n ↦ run.X_mem_Eproc n ω hω

private lemma infDist_le_diam_of_mem {D E : ConvexBody H} (hDE : (D : Set H) ⊆ (E : Set H))
    {x : H} (hx : x ∈ E) : Metric.infDist x (D : Set H) ≤ Metric.diam (E : Set H) :=
  let ⟨_, hyD⟩ := D.nonempty
  (Metric.infDist_le_dist_of_mem hyD).trans
    (Metric.dist_le_diam_of_mem E.isCompact.isBounded hx (hDE hyD))

private lemma eventually_lt_of_limsup_ofReal_le {u : ℕ → ℝ} {η γ : ℝ} (hη : 0 ≤ η) (hγ : 0 < γ)
    (hlim : Filter.limsup (fun n ↦ ENNReal.ofReal (u n)) atTop ≤ ENNReal.ofReal η) :
    ∀ᶠ n in atTop, u n < η + γ :=
  (Filter.eventually_lt_of_limsup_lt (hlim.trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)))).mono
    fun _ hn ↦ (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hn

private lemma limsup_infDist_le_of_step {Dproc : ℕ → Ω → ConvexBody H} {D : ConvexBody H}
    {Xproc Sproc : ℕ → Ω → H} {ω : Ω} {η₁ : ℝ} (hη₁ : 0 ≤ η₁)
    (hX_succ : ∀ n, Xproc (n + 1) ω = Xproc n ω + fwStepSize n • (Sproc (n + 1) ω - Xproc n ω))
    (hS_mem : ∀ n, Sproc (n + 1) ω ∈ Dproc (n + 1) ω)
    (hD_lim : Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal (dist (Dproc (n + 1) ω) D)) atTop ≤
      ENNReal.ofReal η₁) :
    Filter.limsup (fun n ↦ Metric.infDist (Xproc n ω) (D : Set H)) atTop ≤ η₁ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp
    (eventually_lt_of_limsup_ofReal_le hη₁ (half_pos hε) hD_lim)
  exact (Filter.limsup_le_of_le (isCoboundedUnder_le_of_le atTop fun _ ↦ Metric.infDist_nonneg)
    (generalInductionBound_eventually_le (T := fun n ↦ Metric.infDist (Xproc n ω) (D : Set H))
      (r := 1) (A₁ := 0) (A₂ := η₁ + ε / 2) (m := m) ⟨zero_lt_one, le_rfl⟩ le_rfl (by linarith)
      (fun n hn ↦ by
        have hstep := infDist_add_smul_sub_le_hausdorffDist D (Dproc (n + 1) ω) (Xproc n ω)
          (hS_mem n) (fwStepSize_pos n).le (fwStepSize_le_one n)
        rw [← hX_succ n] at hstep
        have := mul_le_mul_of_nonneg_left (hm n hn).le (fwStepSize_pos n).le; linarith)
      (half_pos hε))).trans (by linarith)

private lemma liminf_err_ge_of_limsup_infDist {domF : Set H} {f : H → ℝ} {gradF : H → H}
    (hf : IsC1ConvexOn domF f gradF) {D E : ConvexBody H} (hDE : (D : Set H) ⊆ (E : Set H))
    (hEdom : (E : Set H) ⊆ domF) {xseq : ℕ → H} (hx : ∀ n, xseq n ∈ E) {η₁ : ℝ}
    (hinf : Filter.limsup (fun n ↦ Metric.infDist (xseq n) (D : Set H)) atTop ≤ η₁) :
    -η₁ * lipschitzBound gradF E ≤ Filter.liminf (fun n ↦ f (xseq n) - optVal f D) atTop := by
  set L := lipschitzBound gradF E; have hL : 0 ≤ L := lipschitzBound_nonneg gradF E
  have hbdd_e := bounded_err_of_mem_body hf hDE hEdom hx
  have hbdd_h : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ Metric.infDist (xseq n) (D : Set H)) :=
    ⟨Metric.diam (E : Set H), eventually_map.mpr
      (Eventually.of_forall fun n ↦ infDist_le_diam_of_mem hDE (hx n))⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hev := Filter.eventually_lt_of_limsup_lt (hinf.trans_lt
    (by linarith [div_pos hε (by linarith : 0 < L + 1)] : η₁ < η₁ + ε / (L + 1))) hbdd_h
  have hlim_ge : -((η₁ + ε / (L + 1)) * L) ≤
      Filter.liminf (fun n ↦ f (xseq n) - optVal f D) atTop :=
    Filter.le_liminf_of_le hbdd_e.1.isCoboundedUnder_ge (hev.mono fun n hn ↦ by
      have := mul_le_mul_of_nonneg_right hn.le hL
      linarith [lowerBoundError_pointwise hf hDE hEdom (hx n)])
  have : (ε / (L + 1)) * L ≤ ε :=
    (mul_le_mul_of_nonneg_left (by linarith) (div_pos hε (by linarith)).le).trans_eq
      (div_mul_cancel₀ ε (by linarith))
  linarith

private lemma inner_sub_le_of_lmo {D D' E : ConvexBody H} {gradF : H → H}
    (hgrad : ContinuousOn gradF (E : Set H)) (hD'E : (D' : Set H) ⊆ (E : Set H))
    {A : Set Ω} {Xproc : ℕ → Ω → H} {n : ℕ} {ω : Ω} (hω : ω ∈ A) (hxE : Xproc n ω ∈ E)
    {s gApprox : H} (hsD' : s ∈ D') (hopt : ∀ y ∈ D', ⟪s, gApprox⟫ ≤ ⟪y, gApprox⟫) :
    ⟪s - Xproc n ω, gradF (Xproc n ω)⟫ ≤ -suboptGap D gradF A Xproc n ω +
      dist D' D * lipschitzBound gradF E +
        2 * Metric.diam (E : Set H) * ‖gApprox - gradF (Xproc n ω)‖ := by
  set x := Xproc n ω; set Δ := Metric.diam (E : Set H)
  obtain ⟨sStar, hsStarD, hsStar_eq⟩ := exists_attains_suboptGap (D := D) (gradF := gradF)
    (Xproc := Xproc) (n := n) hω
  obtain ⟨u, huD', hsu⟩ := D'.isCompact.exists_infDist_eq_dist D'.nonempty sStar
  have hsu_le : ‖u - sStar‖ ≤ dist D' D := by
    rw [← dist_eq_norm, dist_comm, ← hsu, ← hausdorffDist_convexBody_eq_dist,
      Metric.hausdorffDist_comm]
    exact Metric.infDist_le_hausdorffDist_of_mem hsStarD ConvexBody.hausdorffEDist_ne_top
  have herr : ∀ {z}, z ∈ E → |⟪z - x, gApprox - gradF x⟫| ≤ Δ * ‖gApprox - gradF x‖ := fun hz ↦
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (by
      simpa [dist_eq_norm] using Metric.dist_le_diam_of_mem E.isCompact.isBounded hz hxE)
      (norm_nonneg _))
  have h1 := (abs_le.mp (herr (hD'E hsD'))).1; have h3 := (abs_le.mp (herr (hD'E huD'))).2
  have h2 : ⟪s - x, gApprox⟫ ≤ ⟪u - x, gApprox⟫ := by
    rw [inner_sub_left, inner_sub_left]; linarith [hopt u huD']
  have h4 : ⟪u - x, gradF x⟫ = -suboptGap D gradF A Xproc n ω + ⟪u - sStar, gradF x⟫ := by
    rw [← hsStar_eq, ← inner_neg_left, neg_sub, ← inner_add_left,
      show sStar - x + (u - sStar) = u - x by abel]
  have := (real_inner_le_norm (u - sStar) (gradF x)).trans
    (mul_le_mul hsu_le (norm_grad_le_lipschitzBound hgrad hxE) (norm_nonneg _) dist_nonneg)
  rw [inner_sub_right] at h1 h3; linarith

section

private lemma limsup_err_le_of_modulus {domF : Set H} {f : H → ℝ} {gradF : H → H}
    (hf : IsC1ConvexOn domF f gradF) {D E : ConvexBody H} (hDE : (D : Set H) ⊆ (E : Set H))
    (hEdom : (E : Set H) ⊆ domF) {Xproc Sproc : ℕ → Ω → H} {ω : Ω} {B : ℝ} (hB : 0 ≤ B)
    (hX_succ : ∀ n, Xproc (n + 1) ω = Xproc n ω + fwStepSize n • (Sproc (n + 1) ω - Xproc n ω))
    (hX_mem : ∀ n, Xproc n ω ∈ E) (hS_mem : ∀ n, Sproc (n + 1) ω ∈ E)
    (hinner_ev : ∀ α > 0, ∀ᶠ n in atTop,
      ⟪Sproc (n + 1) ω - Xproc n ω, gradF (Xproc n ω)⟫ ≤ -(f (Xproc n ω) - optVal f D) + B + α) :
    Filter.limsup (fun n ↦ f (Xproc n ω) - optVal f D) atTop ≤ B := by
  have hbdd := bounded_err_of_mem_body hf hDE hEdom hX_mem
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hα : 0 < ε / 3 := by linarith
  obtain ⟨δ, hδpos, hδ⟩ := curv_modulus_bound hf hEdom hα
  have hstep_lim : Tendsto (fun n : ℕ ↦ fwStepSize n * Metric.diam (E : Set H)) atTop (𝓝 0) := by
    simpa [Real.rpow_one] using
      (tendsto_fwStepSize_rpow_zero zero_lt_one).mul_const (Metric.diam (E : Set H))
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp
    ((hstep_lim.eventually (gt_mem_nhds hδpos)).and (hinner_ev (ε / 3) hα))
  exact (Filter.limsup_le_of_le hbdd.2.isCoboundedUnder_le (generalInductionBound_eventually_le
    (T := fun n ↦ f (Xproc n ω) - optVal f D) (r := 1) (A₁ := 0) (A₂ := B + 2 * (ε / 3))
    (m := m) ⟨zero_lt_one, le_rfl⟩ le_rfl (by linarith)
    (fun n hn ↦ by
      have hcurv := hδ _ (hX_mem n) _ (hS_mem n) (fwStepSize n)
        ⟨(fwStepSize_pos n).le, fwStepSize_le_one n⟩ (hm n hn).1
      rw [← hX_succ n] at hcurv
      have := mul_le_mul_of_nonneg_left (hm n hn).2 (fwStepSize_pos n).le; linarith)
    hα)).trans (by linarith)

variable [MeasurableSpace Ω] [MeasurableSpace H]
  {domF : Set H} {f : H → ℝ} {gradF : H → H}
  {Dproc : ℕ → Ω → ConvexBody H} {D : ConvexBody H} {X0 : Ω → H}

private lemma limsup_ereal_le_of_le {u : ℕ → ℝ} {c : ℝ}
    (hbdd : IsBoundedUnder (· ≤ ·) atTop u) (h : Filter.limsup u atTop ≤ c) :
    Filter.limsup (fun n ↦ (u n : EReal)) atTop ≤ (c : EReal) := by
  have hall : ∀ ε > 0, Filter.limsup (fun n ↦ (u n : EReal)) atTop ≤ ((c + ε : ℝ) : EReal) :=
    fun ε hε ↦ Filter.limsup_le_of_le (by isBoundedDefault)
      ((Filter.eventually_lt_of_limsup_lt (h.trans_lt (by linarith)) hbdd).mono
        fun _ hn ↦ EReal.coe_le_coe_iff.mpr hn.le)
  by_cases htop : Filter.limsup (fun n ↦ (u n : EReal)) atTop = ⊤
  · exact (not_lt_of_ge (htop ▸ hall 1 zero_lt_one) (EReal.coe_lt_top _)).elim
  · by_cases hbot : Filter.limsup (fun n ↦ (u n : EReal)) atTop = ⊥
    · rw [hbot]; exact bot_le
    · rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff]
      exact le_of_forall_pos_le_add fun ε hε ↦
        EReal.coe_le_coe_iff.mp (EReal.coe_toReal htop hbot ▸ hall ε hε)

private lemma coe_le_liminf_ereal_of_le {u : ℕ → ℝ} {c : ℝ}
    (hbdd : IsBoundedUnder (· ≥ ·) atTop u) (h : c ≤ Filter.liminf u atTop) :
    (c : EReal) ≤ Filter.liminf (fun n ↦ (u n : EReal)) atTop := by
  have hall : ∀ ε > 0, ((c - ε : ℝ) : EReal) ≤ Filter.liminf (fun n ↦ (u n : EReal)) atTop :=
    fun ε hε ↦ Filter.le_liminf_of_le (by isBoundedDefault)
      ((Filter.eventually_lt_of_lt_liminf (by linarith : c - ε < Filter.liminf u atTop) hbdd).mono
        fun _ hn ↦ EReal.coe_le_coe_iff.mpr hn.le)
  by_cases htop : Filter.liminf (fun n ↦ (u n : EReal)) atTop = ⊤
  · rw [htop]; exact le_top
  · by_cases hbot : Filter.liminf (fun n ↦ (u n : EReal)) atTop = ⊥
    · exact (not_lt_of_ge (hbot ▸ hall 1 zero_lt_one) (EReal.bot_lt_coe _)).elim
    · rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff]
      exact le_of_forall_pos_le_add fun ε hε ↦ by
        linarith [EReal.coe_le_coe_iff.mp (EReal.coe_toReal htop hbot ▸ hall ε hε)]

/-- `THM:convergenceWithAdditionalAssumption` (pointwise deterministic form, unconditional —
no finite uniform curvature assumed): gives the extended-real asymptotic error bounds and
`EQ:THM1.6`. -/
theorem asymptoticConvergence_pointwise (hf : IsC1ConvexOn domF f gradF)
    {E : ConvexBody H} {Fproc : ℕ → Ω → C1Convex E}
    (hDE : (D : Set H) ⊆ (E : Set H)) (hEdom : (E : Set H) ⊆ domF)
    (run : StochasticFWRun Dproc E Fproc X0) {η₁ η₂ : ℝ} (hη₁ : 0 ≤ η₁) (hη₂ : 0 ≤ η₂)
    {ω : Ω} (hωN : ω ∈ eventN Dproc E X0)
    (hD_lim : Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal (dist (Dproc (n + 1) ω) D)) atTop ≤
      ENNReal.ofReal η₁)
    (hF_lim : Filter.limsup
      (fun n : ℕ ↦ ENNReal.ofReal (dist (Fproc (n + 1) ω) (hf.restrictToConvexBody hEdom)))
      atTop ≤ ENNReal.ofReal η₂) :
    ((-η₁ * lipschitzBound gradF E : ℝ) : EReal) ≤
      Filter.liminf (fun n ↦ ((f (run.Xproc n ω) - optVal f D : ℝ) : EReal)) atTop ∧
    Filter.liminf (fun n ↦ ((f (run.Xproc n ω) - optVal f D : ℝ) : EReal)) atTop ≤
      Filter.limsup (fun n ↦ ((f (run.Xproc n ω) - optVal f D : ℝ) : EReal)) atTop ∧
    Filter.limsup (fun n ↦ ((f (run.Xproc n ω) - optVal f D : ℝ) : EReal)) atTop ≤
      ((η₁ * lipschitzBound gradF E + 2 * η₂ * Metric.diam (E : Set H) : ℝ) : EReal) ∧
    Filter.limsup (fun n ↦ ((Metric.infDist (run.Xproc n ω) (D : Set H) : ℝ) : EReal)) atTop ≤
      (η₁ : EReal) := by
  set L := lipschitzBound gradF E; set Δ := Metric.diam (E : Set H)
  have hL : 0 ≤ L := lipschitzBound_nonneg gradF E; have hΔ : 0 ≤ Δ := Metric.diam_nonneg
  have hbdd := isBoundedUnder_err_on_eventN hf hDE hEdom run hωN
  have hbdd_h : IsBoundedUnder (· ≤ ·) atTop
      (fun n ↦ Metric.infDist (run.Xproc n ω) (D : Set H)) :=
    ⟨Δ, eventually_map.mpr (Eventually.of_forall fun n ↦
      infDist_le_diam_of_mem hDE (run.X_mem_E n ω hωN))⟩
  have hinf := limsup_infDist_le_of_step hη₁ (fun n ↦ run.X_succ n ω)
    (fun n ↦ run.S_mem_D n ω) hD_lim
  have hlimsup : Filter.limsup (fun n ↦ f (run.Xproc n ω) - optVal f D) atTop ≤
      η₁ * L + 2 * η₂ * Δ := by
    refine limsup_err_le_of_modulus hf hDE hEdom (by positivity) (fun n ↦ run.X_succ n ω)
      (fun n ↦ run.X_mem_E n ω hωN) (fun n ↦ run.S_mem_E n hωN) fun α hα ↦ ?_
    set γ : ℝ := α / (L + 2 * Δ + 1); have hγ : 0 < γ := div_pos hα (by linarith)
    filter_upwards [eventually_lt_of_limsup_ofReal_le hη₁ hγ hD_lim,
      eventually_lt_of_limsup_ofReal_le hη₂ hγ hF_lim] with n hDn hFn
    have hxE := run.X_mem_E n ω hωN
    have := inner_sub_le_of_lmo (D := D) (hf.continuousOn_grad.mono hEdom)
      ((mem_eventN_iff.mp hωN).1 n) hωN hxE (run.S_mem_D n ω) (run.S_optim n ω hωN)
    have hgrad : ‖(Fproc (n + 1) ω).grad ⟨run.Xproc n ω, hxE⟩ - gradF (run.Xproc n ω)‖ ≤
        η₂ + γ := by
      have h1 := norm_grad_sub_le_gradDist (Fproc (n + 1) ω) (hf.restrictToConvexBody hEdom)
        ⟨run.Xproc n ω, hxE⟩
      simp only [IsC1ConvexOn.restrictToConvexBody_grad] at h1
      exact (h1.trans (gradDist_le_dist _ _)).trans hFn.le
    have := suboptGap_ge_subopt_on_eventN hf hDE hEdom run n hωN
    have := mul_le_mul_of_nonneg_right hDn.le hL
    have := mul_le_mul_of_nonneg_left hgrad (by linarith : (0 : ℝ) ≤ 2 * Δ)
    have : γ * (L + 2 * Δ) ≤ α :=
      (mul_le_mul_of_nonneg_left (by linarith) hγ.le).trans_eq (div_mul_cancel₀ α (by linarith))
    linarith
  exact ⟨coe_le_liminf_ereal_of_le hbdd.2
      (liminf_err_ge_of_limsup_infDist hf hDE hEdom (fun n ↦ run.X_mem_E n ω hωN) hinf),
    Filter.liminf_le_limsup,
    limsup_ereal_le_of_le hbdd.1 hlimsup,
    limsup_ereal_le_of_le hbdd_h hinf⟩

/-- `THM:convergenceWithAdditionalAssumption` (Theorem 1, unconditional): asymptotic convergence
of Algorithm 2 in $\overline{\mathbb{R}}$ with probability at least
$1 - (\beta_1 + \beta_2 + \varepsilon)$. -/
theorem asymptoticConvergence [MeasurableSpace (ConvexBody H)] [BorelSpace (ConvexBody H)]
    {P : Measure Ω} [IsProbabilityMeasure P] (hf : IsC1ConvexOn domF f gradF)
    {E : ConvexBody H}
    {Fproc : ℕ → Ω → C1Convex E} {β₁ η₁ β₂ η₂ ε : ℝ}
    (hD_meas : ∀ n, Measurable (Dproc n)) (hF_meas : ∀ n, Measurable (Fproc n))
    (hHaus : AssumpHausdorffConv P Dproc D β₁ η₁)
    (hExt : AssumpUnifDomainExt P Dproc D E domF ε)
    (hFunc : AssumpFuncConv P Fproc (hf.restrictToConvexBody hExt.E_subset_domF) β₂ η₂)
    (hX0_ae : ∀ᵐ ω ∂P, X0 ω ∈ (E : Set H)) (run : StochasticFWRun Dproc E Fproc X0) :
    ENNReal.ofReal (1 - (β₁ + β₂ + ε)) ≤ P {ω : Ω |
      ((-η₁ * lipschitzBound gradF E : ℝ) : EReal) ≤
        Filter.liminf (fun n ↦ ((f (run.Xproc n ω) - optVal f D : ℝ) : EReal)) atTop ∧
      Filter.liminf (fun n ↦ ((f (run.Xproc n ω) - optVal f D : ℝ) : EReal)) atTop ≤
        Filter.limsup (fun n ↦ ((f (run.Xproc n ω) - optVal f D : ℝ) : EReal)) atTop ∧
      Filter.limsup (fun n ↦ ((f (run.Xproc n ω) - optVal f D : ℝ) : EReal)) atTop ≤
        ((η₁ * lipschitzBound gradF E + 2 * η₂ * Metric.diam (E : Set H) : ℝ) : EReal)} := by
  have hH' := assumpHausdorffConv_iff.mp hHaus; have hF' := assumpFuncConv_iff.mp hFunc
  refine (prob_inter_three_ge (measurableSet_limsup_dist_le hD_meas D η₁)
    (measurableSet_limsup_func_le hF_meas (hf.restrictToConvexBody hExt.E_subset_domF) η₂)
    hH'.2.2 hF'.2.2 (prob_eventN_ge hExt hX0_ae)).trans (measure_mono fun ω ⟨⟨hωD, hωF⟩, hωN⟩ ↦ ?_)
  have hpt := asymptoticConvergence_pointwise hf hExt.D_subset_E hExt.E_subset_domF run
    hH'.2.1 hF'.2.1 hωN hωD hωF
  exact ⟨hpt.1, hpt.2.1, hpt.2.2.1⟩

/-- `REM:adaptedAsymptoticConvergence` (pointwise, unconditional): when $f$ is known,
$\limsup_{n \to \infty} |f(\mathbf{X}_n(\omega)) - \mathrm{P}^\star| \le \eta_1 \mathbf{L}(\omega)$
in $\overline{\mathbb{R}}$ on $M_1 \cap N_0$. -/
theorem adaptedAsymptoticConvergence_pointwise (hf : IsC1ConvexOn domF f gradF)
    {Eproc : Ω → ConvexBody H} (run : KnownObjFWRun Dproc D Eproc domF gradF X0)
    {η₁ : ℝ} (hη₁ : 0 ≤ η₁) {ω : Ω} (hωN0 : ω ∈ eventN0 Dproc D Eproc domF X0)
    (hD_lim : Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal (dist (Dproc (n + 1) ω) D)) atTop ≤
      ENNReal.ofReal η₁) :
    Filter.limsup (fun n ↦ ((|f (run.Xproc n ω) - optVal f D| : ℝ) : EReal)) atTop ≤
      ((η₁ * randLipschitzBound gradF Eproc (eventN0 Dproc D Eproc domF X0) ω : ℝ) : EReal) := by
  have hDE := (mem_eventN0_iff.mp hωN0).2.1; have hEdom := (mem_eventN0_iff.mp hωN0).2.2.1
  set L := lipschitzBound gradF (Eproc ω); rw [randLipschitzBound_of_mem hωN0]
  have hL : 0 ≤ L := lipschitzBound_nonneg gradF (Eproc ω)
  have hbdd_e := isBoundedUnder_err_on_eventN0 hf run hωN0
  have hbdd_abs : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ |f (run.Xproc n ω) - optVal f D|) :=
    ⟨_, eventually_map.mpr (Eventually.of_forall fun n ↦
      err_abs_le_lip_mul_diam hf hDE hEdom (run.X_mem_Eproc n ω hωN0))⟩
  have hliminf := liminf_err_ge_of_limsup_infDist hf hDE hEdom (fun n ↦ run.X_mem_Eproc n ω hωN0)
    (limsup_infDist_le_of_step hη₁ (fun n ↦ run.X_succ n ω) (fun n ↦ run.S_mem_D n ω) hD_lim)
  have hlimsup : Filter.limsup (fun n ↦ f (run.Xproc n ω) - optVal f D) atTop ≤ η₁ * L := by
    refine limsup_err_le_of_modulus hf hDE hEdom (mul_nonneg hη₁ hL) (fun n ↦ run.X_succ n ω)
      (fun n ↦ run.X_mem_Eproc n ω hωN0) (fun n ↦ run.S_mem_Eproc n hωN0) fun α hα ↦ ?_
    set γ : ℝ := α / (L + 1); have hγ : 0 < γ := div_pos hα (by linarith)
    filter_upwards [eventually_lt_of_limsup_ofReal_le hη₁ hγ hD_lim] with n hDn
    have hinner := inner_sub_le_of_lmo (D := D) (hf.continuousOn_grad.mono hEdom)
      ((mem_eventN0_iff.mp hωN0).1 n) hωN0 (run.X_mem_Eproc n ω hωN0)
      (run.S_mem_D n ω) (run.S_optim n ω hωN0)
    simp only [sub_self, norm_zero, mul_zero, add_zero] at hinner
    have := suboptGap_ge_subopt_on_eventN0 hf run n hωN0
    have := mul_le_mul_of_nonneg_right hDn.le hL
    have : γ * L ≤ α :=
      (mul_le_mul_of_nonneg_left (by linarith) hγ.le).trans_eq (div_mul_cancel₀ α (by linarith))
    linarith
  refine limsup_ereal_le_of_le hbdd_abs (le_of_forall_pos_le_add fun ε hε ↦ Filter.limsup_le_of_le
    (isCoboundedUnder_le_of_le atTop fun _ ↦ abs_nonneg _) ?_)
  filter_upwards [Filter.eventually_lt_of_limsup_lt (hlimsup.trans_lt
      (by linarith : η₁ * L < η₁ * L + ε)) hbdd_e.1,
    Filter.eventually_lt_of_lt_liminf (by linarith : -(η₁ * L + ε) <
      Filter.liminf (fun n ↦ f (run.Xproc n ω) - optVal f D) atTop) hbdd_e.2] with n h1 h2
  exact abs_le.mpr ⟨h2.le, h1.le⟩

/-- `REM:adaptedAsymptoticConvergence` (probabilistic, unconditional): when $f$ is known,
$\mathbb{P}[\limsup_{n \to \infty} |f(\mathbf{X}_n) - \mathrm{P}^\star| \le \eta_1 \mathbf{L}]
\ge 1 - (\beta_1 + \varepsilon_0)$ in $\overline{\mathbb{R}}$. -/
theorem adaptedAsymptoticConvergence [MeasurableSpace (ConvexBody H)] [BorelSpace (ConvexBody H)]
    {P : Measure Ω} [IsProbabilityMeasure P] (hf : IsC1ConvexOn domF f gradF)
    {Eproc : Ω → ConvexBody H} {β₁ η₁ ε₀ : ℝ} (hD_meas : ∀ n, Measurable (Dproc n))
    (hHaus : AssumpHausdorffConv P Dproc D β₁ η₁)
    (hN0Plus : ENNReal.ofReal (1 - ε₀) ≤ P (eventN0Plus Dproc D Eproc domF))
    (hX0_ae : ∀ᵐ ω ∂P, X0 ω ∈ (Eproc ω : Set H))
    (run : KnownObjFWRun Dproc D Eproc domF gradF X0) :
    ENNReal.ofReal (1 - (β₁ + ε₀)) ≤ P {ω : Ω |
      Filter.limsup (fun n ↦ ((|f (run.Xproc n ω) - optVal f D| : ℝ) : EReal)) atTop ≤
        ((η₁ * randLipschitzBound gradF Eproc (eventN0 Dproc D Eproc domF X0) ω : ℝ) : EReal)} := by
  have hH' := assumpHausdorffConv_iff.mp hHaus
  exact (prob_inter_ge_sub_add (measurableSet_limsup_dist_le hD_meas D η₁) hH'.2.2
    (prob_eventN0_ge hN0Plus hX0_ae)).trans (measure_mono fun _ ⟨hωD, hωN0⟩ ↦
      adaptedAsymptoticConvergence_pointwise hf run hH'.2.1 hωN0 hωD)

end

private lemma limsup_ofReal_le_of_rate {u : ℕ → ℝ} {c r η : ℝ} (hr : 0 < r)
    (hu : ∀ n, 1 ≤ n → u n ≤ c * (fwStepSize n) ^ r + η) :
    Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal (u n)) atTop ≤ ENNReal.ofReal η := by
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (c * (fwStepSize n) ^ r + η)) atTop
      (𝓝 (ENNReal.ofReal (c * 0 + η))) := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    ((tendsto_const_nhds.mul (tendsto_fwStepSize_rpow_zero hr)).add tendsto_const_nhds)
  simp only [mul_zero, zero_add] at hlim; rw [← hlim.limsup_eq]
  exact Filter.limsup_le_limsup
    (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ENNReal.ofReal_le_ofReal (hu n hn)⟩)

/-- Section 3.3 (L1323–1326): `AssumpDomainRate` implies `AssumpHausdorffConv`. -/
theorem assumpHausdorffConv_of_assumpDomainRate [MeasurableSpace Ω] {P : Measure Ω}
    {Dproc : ℕ → Ω → ConvexBody H} {D : ConvexBody H} {β₁ r₁ η₁ c₁ : ℝ}
    (hRate : AssumpDomainRate P Dproc D β₁ r₁ η₁ c₁) : AssumpHausdorffConv P Dproc D β₁ η₁ := by
  obtain ⟨hβ₁, hr₁, hη₁, _, hP⟩ := assumpDomainRate_iff.mp hRate
  exact assumpHausdorffConv_iff.mpr ⟨hβ₁, hη₁, hP.trans (measure_mono fun _ hω ↦
    limsup_ofReal_le_of_rate hr₁.1 (mem_eventDomainRate_iff.mp hω))⟩

/-- Section 3.3 (L1327–1331): `AssumpGradRate` implies asymptotic gradient concentration with
probability at least $1 - \beta_2$. -/
theorem limsup_gradDist_le_of_assumpGradRate [MeasurableSpace Ω] {P : Measure Ω}
    {E : ConvexBody H} {Fproc : ℕ → Ω → C1Convex E} {fE : C1Convex E} {β₂ r₂ η₂ c₂ : ℝ}
    (hRate : AssumpGradRate P Fproc fE β₂ r₂ η₂ c₂) :
    ENNReal.ofReal (1 - β₂) ≤ P {ω : Ω | Filter.limsup
      (fun n : ℕ ↦ ENNReal.ofReal (gradDist (Fproc (n + 1) ω) fE)) atTop ≤ ENNReal.ofReal η₂} := by
  obtain ⟨_, hr₂, _, _, hP⟩ := assumpGradRate_iff.mp hRate
  exact hP.trans (measure_mono fun _ hω ↦
    limsup_ofReal_le_of_rate hr₂.1 (mem_eventGradRate_iff.mp hω))

private lemma ereal_eq_coe_toReal {x : EReal} (h0 : (0 : EReal) ≤ x) (htop : x ≠ ⊤) :
    x = (x.toReal : EReal) :=
  (EReal.coe_toReal htop (ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) h0))).symm

private lemma err_step_alg {e0 e1 opt g dL bF C c₁L b₂Δ r₁ r₂ η₁L b₂η₂ : ℝ} {n : ℕ}
    (hr₁ : r₁ ≤ 1) (hc₁L : 0 ≤ c₁L) (hb₂Δ : 0 ≤ b₂Δ) (hC : 0 ≤ C) (he0 : e0 - opt ≤ g)
    (hstep : e1 - e0 ≤
      -g * fwStepSize n + (dL + bF) * fwStepSize n + (C / 2) * (fwStepSize n) ^ 2)
    (hd : dL ≤ c₁L * (fwStepSize n) ^ r₁ + η₁L) (hf : bF ≤ b₂Δ * (fwStepSize n) ^ r₂ + b₂η₂) :
    e1 - opt ≤ (1 - fwStepSize n) * (e0 - opt) +
      (c₁L + b₂Δ + C / 2) * (fwStepSize n) ^ (1 + min r₁ r₂) +
      (η₁L + b₂η₂) * fwStepSize n := by
  set l := fwStepSize n; set r := min r₁ r₂
  have hl0 := fwStepSize_pos n; have hl1 := fwStepSize_le_one n
  have := mul_le_mul_of_nonneg_right he0 hl0.le
  have := mul_le_mul_of_nonneg_right (add_le_add hd hf) hl0.le
  have hp : ∀ s : ℝ, l ^ s * l = l ^ (1 + s) := fun s ↦ by
    rw [Real.rpow_add hl0, Real.rpow_one, mul_comm]
  have hrpow : ∀ s, 1 + r ≤ 1 + s → l ^ (1 + s) ≤ l ^ (1 + r) :=
    fun _ h ↦ Real.rpow_le_rpow_of_exponent_ge hl0 hl1 h
  have := mul_le_mul_of_nonneg_left (hrpow r₁ (by linarith [min_le_left r₁ r₂])) hc₁L
  have := mul_le_mul_of_nonneg_left (hrpow r₂ (by linarith [min_le_right r₁ r₂])) hb₂Δ
  have h2 : l ^ 2 ≤ l ^ (1 + r) := by
    rw [← Real.rpow_two, show (2 : ℝ) = 1 + 1 by norm_num]
    exact hrpow 1 (by linarith [min_le_left r₁ r₂])
  have := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ C / 2)
  have : (c₁L * l ^ r₁ + η₁L + (b₂Δ * l ^ r₂ + b₂η₂)) * l =
      c₁L * l ^ (1 + r₁) + b₂Δ * l ^ (1 + r₂) + (η₁L + b₂η₂) * l := by rw [← hp, ← hp]; ring
  linarith

private lemma infDist_rec_of_rate {Dproc : ℕ → Ω → ConvexBody H} {D : ConvexBody H}
    {Xproc Sproc : ℕ → Ω → H} {c₁ r₁ η₁ : ℝ} {ω : Ω} {n : ℕ}
    (hX : Xproc (n + 1) ω = Xproc n ω + fwStepSize n • (Sproc (n + 1) ω - Xproc n ω))
    (hS : Sproc (n + 1) ω ∈ Dproc (n + 1) ω)
    (hD : dist (Dproc (n + 1) ω) D ≤ c₁ * (fwStepSize n) ^ r₁ + η₁) :
    Metric.infDist (Xproc (n + 1) ω) (D : Set H) ≤ (1 - fwStepSize n) *
      Metric.infDist (Xproc n ω) (D : Set H) + c₁ * (fwStepSize n) ^ (1 + r₁) +
      η₁ * fwStepSize n := by
  have hstep := infDist_add_smul_sub_le_hausdorffDist D (Dproc (n + 1) ω) (Xproc n ω)
    hS (fwStepSize_pos n).le (fwStepSize_le_one n)
  rw [← hX] at hstep; have := mul_le_mul_of_nonneg_left hD (fwStepSize_pos n).le
  have : fwStepSize n * (c₁ * (fwStepSize n) ^ r₁ + η₁) =
      c₁ * (fwStepSize n) ^ (1 + r₁) + η₁ * fwStepSize n := by
    rw [Real.rpow_add (fwStepSize_pos n), Real.rpow_one]; ring
  linarith

private lemma infDist_bound_one {Dproc : ℕ → Ω → ConvexBody H} {D E : ConvexBody H}
    {Xproc Sproc : ℕ → Ω → H} {c₁ r₁ η₁ : ℝ} {ω : Ω}
    (hr₁ : r₁ ∈ Set.Icc (0 : ℝ) 1) (hc₁ : 0 ≤ c₁) (hη₁ : 0 ≤ η₁) (hDE : (D : Set H) ⊆ (E : Set H))
    (hX : ∀ k, Xproc (k + 1) ω = Xproc k ω + fwStepSize k • (Sproc (k + 1) ω - Xproc k ω))
    (hS : ∀ k, Sproc (k + 1) ω ∈ Dproc (k + 1) ω) (hX1 : Xproc 1 ω ∈ E)
    (hD : ∀ k, 1 ≤ k → dist (Dproc (k + 1) ω) D ≤ c₁ * (fwStepSize k) ^ r₁ + η₁) :
    ∀ n, 1 ≤ n → Metric.infDist (Xproc n ω) (D : Set H) ≤
      4 * max (Metric.diam (E : Set H)) c₁ * (fwStepSize n) ^ r₁ + η₁ := fun n hn ↦ by
  have := generalInductionBound_one (T := fun k ↦ Metric.infDist (Xproc k ω) (D : Set H))
    hr₁ hc₁ hη₁ (fun k hk ↦ infDist_rec_of_rate (hX k) (hS k) (hD k hk)) n hn
  have h1 : |Metric.infDist (Xproc 1 ω) (D : Set H)| ≤ Metric.diam (E : Set H) := by
    rw [abs_of_nonneg Metric.infDist_nonneg]; exact infDist_le_diam_of_mem hDE hX1
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (max_le_max_right c₁ h1)
    (by norm_num : (0 : ℝ) ≤ 4)) (Real.rpow_nonneg (fwStepSize_pos n).le r₁)
  linarith

private lemma continuous_diam_convexBody :
    Continuous (fun K : ConvexBody H ↦ Metric.diam (K : Set H)) := by
  refine Metric.continuous_iff.mpr fun K ε hε ↦ ⟨ε / 2, half_pos hε, fun K' hK' ↦ ?_⟩
  have hle : ∀ X Y : ConvexBody H, Metric.diam (X : Set H) ≤ Metric.diam (Y : Set H) +
      2 * dist X Y := fun X Y ↦ Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ by
    obtain ⟨x', hx', hxx'⟩ := Y.isCompact.exists_infDist_eq_dist Y.nonempty x
    obtain ⟨y', hy', hyy'⟩ := Y.isCompact.exists_infDist_eq_dist Y.nonempty y
    have hinf : ∀ {z w}, z ∈ X → Metric.infDist z (Y : Set H) = dist z w → dist z w ≤ dist X Y :=
      fun hz heq ↦ by rw [← heq, ← hausdorffDist_convexBody_eq_dist]; exact
        Metric.infDist_le_hausdorffDist_of_mem hz ConvexBody.hausdorffEDist_ne_top
    linarith [hinf hx hxx', hinf hy hyy', dist_triangle4 x x' y' y, dist_comm y y',
      Metric.dist_le_diam_of_mem Y.isCompact.isBounded hx' hy']
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hle K K', hle K' K, dist_comm K' K]

section

variable [MeasurableSpace Ω] [MeasurableSpace H]
  {domF : Set H} {f : H → ℝ} {gradF : H → H}
  {Dproc : ℕ → Ω → ConvexBody H} {D : ConvexBody H} {X0 : Ω → H}

private lemma err_rec_stoch (hf : IsC1ConvexOn domF f gradF) {E : ConvexBody H}
    {Fproc : ℕ → Ω → C1Convex E} (hDE : (D : Set H) ⊆ (E : Set H)) (hEdom : (E : Set H) ⊆ domF)
    (run : StochasticFWRun Dproc E Fproc X0) {C c₁ c₂ r₁ r₂ η₁ η₂ : ℝ}
    (hC : unifCurvConst f gradF E ≤ (C : EReal)) (hr₁ : r₁ ≤ 1) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {ω : Ω} (hωN : ω ∈ eventN Dproc E X0) {n : ℕ}
    (hDn : dist (Dproc (n + 1) ω) D ≤ c₁ * (fwStepSize n) ^ r₁ + η₁)
    (hFn : gradDist (Fproc (n + 1) ω) (hf.restrictToConvexBody hEdom) ≤
      c₂ * (fwStepSize n) ^ r₂ + η₂) :
    f (run.Xproc (n + 1) ω) - optVal f D ≤ (1 - fwStepSize n) * (f (run.Xproc n ω) - optVal f D) +
      (c₁ * lipschitzBound gradF E + 2 * c₂ * Metric.diam (E : Set H) + C / 2) *
        (fwStepSize n) ^ (1 + min r₁ r₂) +
      (η₁ * lipschitzBound gradF E + 2 * η₂ * Metric.diam (E : Set H)) * fwStepSize n := by
  have hL := lipschitzBound_nonneg gradF E; have hΔ : 0 ≤ Metric.diam (E : Set H) := by positivity
  have hstep := upperBoundIterationDifference_gradDist_real (D := D) hf hEdom run hC
    (fwStepSize_pos n).le (fwStepSize_le_one n) n hωN
  rw [← run.X_succ n ω] at hstep
  refine err_step_alg hr₁ (by positivity) (by positivity)
    (EReal.coe_le_coe_iff.mp ((unifCurvConst_nonneg f gradF E).trans hC))
    (suboptGap_ge_subopt_on_eventN hf hDE hEdom run n hωN) hstep
    (by linarith [mul_le_mul_of_nonneg_right hDn hL])
    (by linarith [mul_le_mul_of_nonneg_left hFn (by positivity : (0 : ℝ) ≤ 2 * Metric.diam _)])

private lemma err_rec_known (hf : IsC1ConvexOn domF f gradF) {Eproc : Ω → ConvexBody H}
    (run : KnownObjFWRun Dproc D Eproc domF gradF X0) {c₁ r₁ η₁ C : ℝ} (hr₁ : r₁ ≤ 1)
    (hc₁ : 0 < c₁) {ω : Ω} (hωN0 : ω ∈ eventN0 Dproc D Eproc domF X0)
    (hC : randCurvConst f gradF Eproc (eventN0 Dproc D Eproc domF X0) ω ≤ (C : EReal))
    {n : ℕ} (hDn : dist (Dproc (n + 1) ω) D ≤ c₁ * (fwStepSize n) ^ r₁ + η₁) :
    f (run.Xproc (n + 1) ω) - optVal f D ≤ (1 - fwStepSize n) * (f (run.Xproc n ω) - optVal f D) +
      (c₁ * randLipschitzBound gradF Eproc (eventN0 Dproc D Eproc domF X0) ω + C / 2) *
        (fwStepSize n) ^ (1 + r₁) +
      (η₁ * randLipschitzBound gradF Eproc (eventN0 Dproc D Eproc domF X0) ω) * fwStepSize n := by
  have hL := randLipschitzBound_nonneg gradF Eproc (eventN0 Dproc D Eproc domF X0) ω
  have hC0 : 0 ≤ C := EReal.coe_le_coe_iff.mp ((randCurvConst_nonneg f gradF Eproc _ ω).trans hC)
  have hstep := upperBoundIterationDifference_knownObj_real hf run
    (fwStepSize_pos n).le (fwStepSize_le_one n) n hωN0 hC
  rw [← run.X_succ n ω] at hstep
  simpa only [min_self, add_zero] using err_step_alg (r₂ := r₁) (bF := 0) (b₂Δ := 0) (b₂η₂ := 0)
    hr₁ (by positivity) le_rfl hC0 (suboptGap_ge_subopt_on_eventN0 hf run n hωN0)
    (by simpa only [add_zero] using hstep)
    (by linarith [mul_le_mul_of_nonneg_right hDn hL]) (by simp)

variable [MeasurableSpace (ConvexBody H)] [BorelSpace (ConvexBody H)]
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- `THM:errorBoundWithAdditionalAssumption` (Theorem 2, under `unifCurvConst f gradF E < ⊤`):
deterministic $A, B \ge 0$ give the $n \ge 1$ bounds with prob. $\ge 1 - (\beta_1 + \beta_2 +
\varepsilon)$. -/
theorem convergenceRate (hf : IsC1ConvexOn domF f gradF)
    {E : ConvexBody H}
    {Fproc : ℕ → Ω → C1Convex E} {β₁ r₁ η₁ c₁ β₂ r₂ η₂ c₂ ε : ℝ}
    (hD_meas : ∀ n, Measurable (Dproc n)) (hF_meas : ∀ n, Measurable (Fproc n))
    (hDRate : AssumpDomainRate P Dproc D β₁ r₁ η₁ c₁)
    (hExt : AssumpUnifDomainExt P Dproc D E domF ε)
    (hFRate : AssumpGradRate P Fproc (hf.restrictToConvexBody hExt.E_subset_domF) β₂ r₂ η₂ c₂)
    (hCurv : unifCurvConst f gradF E < ⊤) (hX0_ae : ∀ᵐ ω ∂P, X0 ω ∈ (E : Set H))
    (run : StochasticFWRun Dproc E Fproc X0) :
    ∃ A ≥ 0, ∃ B ≥ 0, ENNReal.ofReal (1 - (β₁ + β₂ + ε)) ≤ P {ω : Ω | ∀ n : ℕ, 1 ≤ n →
      -A * (fwStepSize n) ^ r₁ - η₁ * lipschitzBound gradF E ≤ f (run.Xproc n ω) - optVal f D ∧
      f (run.Xproc n ω) - optVal f D ≤ B * (fwStepSize n) ^ min r₁ r₂ +
        η₁ * lipschitzBound gradF E + 2 * η₂ * Metric.diam (E : Set H)} := by
  obtain ⟨_, hr₁, hη₁, hc₁, hPD⟩ := assumpDomainRate_iff.mp hDRate
  obtain ⟨_, hr₂, hη₂, hc₂, hPF⟩ := assumpGradRate_iff.mp hFRate
  set C := (unifCurvConst f gradF E).toReal; set L := lipschitzBound gradF E
  set Δ := Metric.diam (E : Set H)
  have hC_eq := ereal_eq_coe_toReal (unifCurvConst_nonneg f gradF E) hCurv.ne
  have hC0 : 0 ≤ C := EReal.coe_le_coe_iff.mp (hC_eq ▸ unifCurvConst_nonneg f gradF E)
  have hL : 0 ≤ L := lipschitzBound_nonneg gradF E; have hΔ : 0 ≤ Δ := Metric.diam_nonneg
  set A₁_e := c₁ * L + 2 * c₂ * Δ + C / 2
  refine ⟨4 * max Δ c₁ * L, by positivity, 4 * max (L * Δ) A₁_e, by positivity,
    (prob_inter_three_ge (measurableSet_eventDomainRate hD_meas D c₁ r₁ η₁)
      (measurableSet_eventGradRate hF_meas (hf.restrictToConvexBody hExt.E_subset_domF) c₂ r₂ η₂)
      hPD hPF (prob_eventN_ge hExt hX0_ae)).trans
      (measure_mono fun ω ⟨⟨hωD, hωF⟩, hωN⟩ n hn ↦ ?_)⟩
  have := mul_le_mul_of_nonneg_right (infDist_bound_one ⟨hr₁.1.le, hr₁.2⟩ hc₁.le hη₁
    hExt.D_subset_E (fun k ↦ run.X_succ k ω) (fun k ↦ run.S_mem_D k ω) (run.X_mem_E 1 ω hωN)
    (mem_eventDomainRate_iff.mp hωD) n hn) hL
  have := lowerBoundError hf hExt.D_subset_E hExt.E_subset_domF run n hωN
  have := generalInductionBound_one (T := fun k ↦ f (run.Xproc k ω) - optVal f D)
    ⟨le_min hr₁.1.le hr₂.1.le, (min_le_left _ _).trans hr₁.2⟩ (by positivity) (by positivity)
    (fun k hk ↦ err_rec_stoch hf hExt.D_subset_E hExt.E_subset_domF run (le_of_eq hC_eq)
      hr₁.2 hc₁ hc₂ hωN (mem_eventDomainRate_iff.mp hωD k hk)
      (mem_eventGradRate_iff.mp hωF k hk)) n hn
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (max_le_max_right A₁_e
    (err_abs_le_lip_mul_diam hf hExt.D_subset_E hExt.E_subset_domF (run.X_mem_E 1 ω hωN)))
    (by norm_num : (0 : ℝ) ≤ 4)) (Real.rpow_nonneg (fwStepSize_pos n).le (min r₁ r₂))
  exact ⟨by linarith, by linarith⟩

/-- Explicit-constant Theorem 2 (proof L1366–1391): with $n = 0$-indexed rate bounds and
`unifCurvConst f gradF E ≤ C`, $A = 2 c_1 L$ and $B = 2 c_1 L + 4 c_2 \Delta + C$ hold. -/
theorem convergenceRate_explicit (hf : IsC1ConvexOn domF f gradF)
    {E : ConvexBody H}
    {Fproc : ℕ → Ω → C1Convex E} {β₁ r₁ η₁ c₁ β₂ r₂ η₂ c₂ ε C : ℝ}
    (hD_meas : ∀ n, Measurable (Dproc n)) (hF_meas : ∀ n, Measurable (Fproc n))
    (hr₁ : r₁ ∈ Set.Ioc (0 : ℝ) 1) (hr₂ : r₂ ∈ Set.Ioc (0 : ℝ) 1)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hExt : AssumpUnifDomainExt P Dproc D E domF ε)
    (hPD0 : ENNReal.ofReal (1 - β₁) ≤
      P {ω : Ω | ∀ n : ℕ, dist (Dproc (n + 1) ω) D ≤ c₁ * (fwStepSize n) ^ r₁ + η₁})
    (hPF0 : ENNReal.ofReal (1 - β₂) ≤ P {ω : Ω | ∀ n : ℕ,
      gradDist (Fproc (n + 1) ω) (hf.restrictToConvexBody hExt.E_subset_domF) ≤
        c₂ * (fwStepSize n) ^ r₂ + η₂})
    (hC : unifCurvConst f gradF E ≤ (C : EReal)) (hX0_ae : ∀ᵐ ω ∂P, X0 ω ∈ (E : Set H))
    (run : StochasticFWRun Dproc E Fproc X0) :
    ENNReal.ofReal (1 - (β₁ + β₂ + ε)) ≤ P {ω : Ω | ∀ n : ℕ, 1 ≤ n →
      -(2 * c₁ * lipschitzBound gradF E) * (fwStepSize n) ^ r₁ -
        η₁ * lipschitzBound gradF E ≤ f (run.Xproc n ω) - optVal f D ∧
      f (run.Xproc n ω) - optVal f D ≤
        (2 * c₁ * lipschitzBound gradF E + 4 * c₂ * Metric.diam (E : Set H) + C) *
          (fwStepSize n) ^ min r₁ r₂ +
        η₁ * lipschitzBound gradF E + 2 * η₂ * Metric.diam (E : Set H)} := by
  have hC0 : 0 ≤ C := EReal.coe_le_coe_iff.mp ((unifCurvConst_nonneg f gradF E).trans hC)
  have hL := lipschitzBound_nonneg gradF E; have hΔ : 0 ≤ Metric.diam (E : Set H) := by positivity
  refine (prob_inter_three_ge
    (by simpa using measurableSet_forall_le (fun n ↦
      (continuous_id.dist (continuous_const (y := D))).measurable.comp (hD_meas (n + 1))) _ 0)
    (by simpa using measurableSet_forall_le (fun n ↦ (continuous_gradDist
      (hf.restrictToConvexBody hExt.E_subset_domF)).measurable.comp (hF_meas (n + 1))) _ 0)
    hPD0 hPF0 (prob_eventN_ge hExt hX0_ae)).trans (measure_mono fun ω ⟨⟨hωD, hωF⟩, hωN⟩ n hn ↦ ?_)
  have := mul_le_mul_of_nonneg_right (generalInductionBound_zero
    (T := fun k ↦ Metric.infDist (run.Xproc k ω) (D : Set H)) ⟨hr₁.1.le, hr₁.2⟩ hc₁.le
    (fun k ↦ infDist_rec_of_rate (run.X_succ k ω) (run.S_mem_D k ω) (hωD k)) n hn) hL
  have := lowerBoundError hf hExt.D_subset_E hExt.E_subset_domF run n hωN
  have := generalInductionBound_zero (T := fun k ↦ f (run.Xproc k ω) - optVal f D)
    ⟨le_min hr₁.1.le hr₂.1.le, (min_le_left _ _).trans hr₁.2⟩
    (by positivity : 0 ≤ c₁ * lipschitzBound gradF E + 2 * c₂ * Metric.diam (E : Set H) + C / 2)
    (fun k ↦ err_rec_stoch hf hExt.D_subset_E hExt.E_subset_domF run hC hr₁.2 hc₁ hc₂
      hωN (hωD k) (hωF k)) n hn
  exact ⟨by linarith, by linarith⟩

variable {Eproc : Ω → ConvexBody H} {β₁ r₁ η₁ c₁ ε₀ : ℝ}

/-- `REM:adaptedConvergenceRate` (unconditional `EReal` form for $n = 0$-indexed rate) with exact
random variable $\mathbf{A}(\omega) = 2 c_1 \mathbf{L}(\omega) + \mathbf{C}(\omega)$. -/
theorem adaptedConvergenceRate_zero_ereal (hf : IsC1ConvexOn domF f gradF)
    (hD_meas : ∀ n, Measurable (Dproc n)) (hr₁ : r₁ ∈ Set.Ioc (0 : ℝ) 1) (hc₁ : 0 < c₁)
    (hPD0 : ENNReal.ofReal (1 - β₁) ≤
      P {ω : Ω | ∀ n : ℕ, dist (Dproc (n + 1) ω) D ≤ c₁ * (fwStepSize n) ^ r₁ + η₁})
    (hN0Plus : ENNReal.ofReal (1 - ε₀) ≤ P (eventN0Plus Dproc D Eproc domF))
    (hX0_ae : ∀ᵐ ω ∂P, X0 ω ∈ (Eproc ω : Set H))
    (run : KnownObjFWRun Dproc D Eproc domF gradF X0) :
    ENNReal.ofReal (1 - (β₁ + ε₀)) ≤ P {ω : Ω | ∀ n : ℕ, 1 ≤ n →
      ((|f (run.Xproc n ω) - optVal f D| : ℝ) : EReal) ≤
        (((2 * c₁ * randLipschitzBound gradF Eproc (eventN0 Dproc D Eproc domF X0) ω : ℝ) :
            EReal) + randCurvConst f gradF Eproc (eventN0 Dproc D Eproc domF X0) ω) *
          (((fwStepSize n) ^ r₁ : ℝ) : EReal) +
        ((η₁ * randLipschitzBound gradF Eproc (eventN0 Dproc D Eproc domF X0) ω : ℝ) : EReal)} := by
  refine (prob_inter_ge_sub_add (by simpa using measurableSet_forall_le (fun n ↦
      (continuous_id.dist (continuous_const (y := D))).measurable.comp (hD_meas (n + 1))) _ 0)
    hPD0 (prob_eventN0_ge hN0Plus hX0_ae)).trans (measure_mono fun ω ⟨hωD, hωN0⟩ n hn ↦ ?_)
  set N0 := eventN0 Dproc D Eproc domF X0; set L := randLipschitzBound gradF Eproc N0 ω
  have hL : 0 ≤ L := randLipschitzBound_nonneg gradF Eproc N0 ω
  by_cases htop : randCurvConst f gradF Eproc N0 ω = ⊤
  · rw [htop, EReal.coe_add_top,
      EReal.top_mul_coe_of_pos (Real.rpow_pos_of_pos (fwStepSize_pos n) r₁), EReal.top_add_coe]
    exact le_top
  · have hC_eq := ereal_eq_coe_toReal (randCurvConst_nonneg f gradF Eproc N0 ω) htop
    set C := (randCurvConst f gradF Eproc N0 ω).toReal
    have hC0 : 0 ≤ C := EReal.coe_le_coe_iff.mp (hC_eq ▸ randCurvConst_nonneg f gradF Eproc N0 ω)
    have := mul_le_mul_of_nonneg_right (generalInductionBound_zero
      (T := fun k ↦ Metric.infDist (run.Xproc k ω) (D : Set H)) ⟨hr₁.1.le, hr₁.2⟩ hc₁.le
      (fun k ↦ infDist_rec_of_rate (run.X_succ k ω) (run.S_mem_D k ω) (hωD k)) n hn) hL
    have hlb : -Metric.infDist (run.Xproc n ω) (D : Set H) * L ≤
        f (run.Xproc n ω) - optVal f D := lowerBoundError_knownObj hf run n hωN0
    have hub : f (run.Xproc n ω) - optVal f D ≤
        2 * (c₁ * L + C / 2) * (fwStepSize n) ^ r₁ + η₁ * L :=
      generalInductionBound_zero (T := fun k ↦ f (run.Xproc k ω) - optVal f D)
        ⟨hr₁.1.le, hr₁.2⟩ (by positivity : 0 ≤ c₁ * L + C / 2)
        (fun k ↦ err_rec_known hf run hr₁.2 hc₁ hωN0 (le_of_eq hC_eq) (hωD k)) n hn
    have hCr : 0 ≤ C * (fwStepSize n) ^ r₁ :=
      mul_nonneg hC0 (Real.rpow_nonneg (fwStepSize_pos n).le r₁)
    rw [hC_eq, ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- `REM:adaptedConvergenceRate` (unconditional `EReal` form under `AssumpDomainRate`, $n \ge 1$):
nonnegative $\mathbf{A} : \Omega \to \overline{\mathbb{R}}$, measurable when
$\mathbf{L}, \mathbf{C}, \mathbf{E}$ are measurable, and finite wherever $\mathbf{C} < \infty$. -/
theorem adaptedConvergenceRate_ereal (hf : IsC1ConvexOn domF f gradF)
    (hD_meas : ∀ n, Measurable (Dproc n)) (hDRate : AssumpDomainRate P Dproc D β₁ r₁ η₁ c₁)
    (hN0Plus : ENNReal.ofReal (1 - ε₀) ≤ P (eventN0Plus Dproc D Eproc domF))
    (hX0_ae : ∀ᵐ ω ∂P, X0 ω ∈ (Eproc ω : Set H))
    (run : KnownObjFWRun Dproc D Eproc domF gradF X0) :
    ∃ A : Ω → EReal, (∀ ω, 0 ≤ A ω) ∧
      (Measurable (randLipschitzBound gradF Eproc (eventN0 Dproc D Eproc domF X0)) →
        Measurable (randCurvConst f gradF Eproc (eventN0 Dproc D Eproc domF X0)) →
        Measurable Eproc → Measurable A) ∧
      (∀ ω, randCurvConst f gradF Eproc (eventN0 Dproc D Eproc domF X0) ω < ⊤ → A ω < ⊤) ∧
      ENNReal.ofReal (1 - (β₁ + ε₀)) ≤ P {ω : Ω | ∀ n : ℕ, 1 ≤ n →
        ((|f (run.Xproc n ω) - optVal f D| : ℝ) : EReal) ≤
          A ω * (((fwStepSize n) ^ r₁ : ℝ) : EReal) +
          ((η₁ * randLipschitzBound gradF Eproc (eventN0 Dproc D Eproc domF X0) ω : ℝ) :
            EReal)} := by
  obtain ⟨_, hr₁, hη₁, hc₁, hPD⟩ := assumpDomainRate_iff.mp hDRate
  set N0 := eventN0 Dproc D Eproc domF X0; let Lf := randLipschitzBound gradF Eproc N0
  let Δf : Ω → ℝ := fun ω ↦ Metric.diam (Eproc ω : Set H)
  let A : Ω → EReal := fun ω ↦ (((4 * (Δf ω * Lf ω + c₁ * Lf ω) : ℝ) : EReal) +
    ((2 : ℝ) : EReal) * randCurvConst f gradF Eproc N0 ω)
  refine ⟨A, fun ω ↦ add_nonneg (EReal.coe_nonneg.mpr (by
      have := Metric.diam_nonneg (s := (Eproc ω : Set H))
      have := randLipschitzBound_nonneg gradF Eproc N0 ω; positivity))
    (mul_nonneg (EReal.coe_nonneg.mpr (by norm_num)) (randCurvConst_nonneg f gradF Eproc N0 ω)),
    fun hL_m hC_m hE_m ↦ ((((continuous_diam_convexBody.measurable.comp hE_m).mul hL_m).add
      (measurable_const.mul hL_m)).const_mul 4).coe_real_ereal.add (measurable_const.mul hC_m),
    fun ω hfin ↦ by
      dsimp only [A]; rw [ereal_eq_coe_toReal (randCurvConst_nonneg f gradF Eproc N0 ω) hfin.ne,
        ← EReal.coe_mul, ← EReal.coe_add]; exact EReal.coe_lt_top _,
    (prob_inter_ge_sub_add (measurableSet_eventDomainRate hD_meas D c₁ r₁ η₁) hPD
      (prob_eventN0_ge hN0Plus hX0_ae)).trans (measure_mono fun ω ⟨hωD, hωN0⟩ n hn ↦ ?_)⟩
  have hDE := (mem_eventN0_iff.mp hωN0).2.1; have hEdom := (mem_eventN0_iff.mp hωN0).2.2.1
  have hL0 : 0 ≤ Lf ω := randLipschitzBound_nonneg gradF Eproc N0 ω
  have hΔ0 : 0 ≤ Δf ω := Metric.diam_nonneg
  by_cases htop : randCurvConst f gradF Eproc N0 ω = ⊤
  · dsimp only [A]; rw [htop, EReal.coe_mul_top_of_pos (by norm_num : (0 : ℝ) < 2),
      EReal.coe_add_top, EReal.top_mul_coe_of_pos (Real.rpow_pos_of_pos (fwStepSize_pos n) r₁),
      EReal.top_add_coe]; exact le_top
  · have hC_eq := ereal_eq_coe_toReal (randCurvConst_nonneg f gradF Eproc N0 ω) htop
    set C := (randCurvConst f gradF Eproc N0 ω).toReal
    have hC0 : 0 ≤ C := EReal.coe_le_coe_iff.mp (hC_eq ▸ randCurvConst_nonneg f gradF Eproc N0 ω)
    have := mul_le_mul_of_nonneg_right (infDist_bound_one ⟨hr₁.1.le, hr₁.2⟩ hc₁.le hη₁ hDE
      (fun k ↦ run.X_succ k ω) (fun k ↦ run.S_mem_D k ω) (run.X_mem_Eproc 1 ω hωN0)
      (mem_eventDomainRate_iff.mp hωD) n hn) hL0
    have hlb : -Metric.infDist (run.Xproc n ω) (D : Set H) * Lf ω ≤
        f (run.Xproc n ω) - optVal f D := lowerBoundError_knownObj hf run n hωN0
    have := generalInductionBound_one (T := fun k ↦ f (run.Xproc k ω) - optVal f D)
      ⟨hr₁.1.le, hr₁.2⟩ (by positivity : 0 ≤ c₁ * Lf ω + C / 2) (by positivity : 0 ≤ η₁ * Lf ω)
      (fun k hk ↦ err_rec_known hf run hr₁.2 hc₁ hωN0 (le_of_eq hC_eq)
        (mem_eventDomainRate_iff.mp hωD k hk)) n hn
    have h1_e : |f (run.Xproc 1 ω) - optVal f D| ≤ Lf ω * Δf ω := by
      dsimp only [Lf]; rw [randLipschitzBound_of_mem hωN0]
      exact err_abs_le_lip_mul_diam hf hDE hEdom (run.X_mem_Eproc 1 ω hωN0)
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (max_le
      (by linarith : Δf ω ≤ Δf ω + c₁) (by linarith : c₁ ≤ Δf ω + c₁)) (by norm_num : (0 : ℝ) ≤ 4))
      (mul_nonneg (Real.rpow_nonneg (fwStepSize_pos n).le r₁) hL0)
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (max_le
      (by nlinarith : |f (run.Xproc 1 ω) - optVal f D| ≤ Δf ω * Lf ω + c₁ * Lf ω + C / 2)
      (by nlinarith : c₁ * Lf ω + C / 2 ≤ Δf ω * Lf ω + c₁ * Lf ω + C / 2))
      (by norm_num : (0 : ℝ) ≤ 4)) (Real.rpow_nonneg (fwStepSize_pos n).le r₁)
    have hCr : 0 ≤ C * (fwStepSize n) ^ r₁ :=
      mul_nonneg hC0 (Real.rpow_nonneg (fwStepSize_pos n).le r₁)
    dsimp only [A]
    rw [hC_eq, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_mul, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- `REM:adaptedConvergenceRate` (real-valued corollary): when `randCurvConst` is finite
everywhere, a nonnegative $\mathbf{A} : \Omega \to \mathbb{R}$ bounds
$|f(\mathbf{X}_n) - \mathrm{P}^\star| \le \mathbf{A} \lambda_n^{r_1} + \eta_1 \mathbf{L}$
for all $n \ge 1$ with probability at least $1 - (\beta_1 + \varepsilon_0)$. -/
theorem adaptedConvergenceRate (hf : IsC1ConvexOn domF f gradF)
    (hD_meas : ∀ n, Measurable (Dproc n)) (hDRate : AssumpDomainRate P Dproc D β₁ r₁ η₁ c₁)
    (hN0Plus : ENNReal.ofReal (1 - ε₀) ≤ P (eventN0Plus Dproc D Eproc domF))
    (hX0_ae : ∀ᵐ ω ∂P, X0 ω ∈ (Eproc ω : Set H))
    (hCurv_fin : ∀ ω, randCurvConst f gradF Eproc (eventN0 Dproc D Eproc domF X0) ω < ⊤)
    (run : KnownObjFWRun Dproc D Eproc domF gradF X0) :
    ∃ A : Ω → ℝ, (∀ ω, 0 ≤ A ω) ∧
      (Measurable (randLipschitzBound gradF Eproc (eventN0 Dproc D Eproc domF X0)) →
        Measurable (randCurvConst f gradF Eproc (eventN0 Dproc D Eproc domF X0)) →
        Measurable Eproc → Measurable A) ∧
      ENNReal.ofReal (1 - (β₁ + ε₀)) ≤ P {ω : Ω | ∀ n : ℕ, 1 ≤ n →
        |f (run.Xproc n ω) - optVal f D| ≤ A ω * (fwStepSize n) ^ r₁ +
          η₁ * randLipschitzBound gradF Eproc (eventN0 Dproc D Eproc domF X0) ω} := by
  obtain ⟨Ae, hAe_nn, hAe_meas, hAe_fin, hP⟩ :=
    adaptedConvergenceRate_ereal hf hD_meas hDRate hN0Plus hX0_ae run
  refine ⟨fun ω ↦ (Ae ω).toReal, fun ω ↦ EReal.toReal_nonneg (hAe_nn ω),
    fun hL hC hE ↦ (hAe_meas hL hC hE).ereal_toReal, hP.trans (measure_mono fun ω hω n hn ↦ ?_)⟩
  have h := hω n hn
  rw [ereal_eq_coe_toReal (hAe_nn ω) (hAe_fin ω (hCurv_fin ω)).ne,
    ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  exact h

end

end Papers.arxiv_2606_03383
