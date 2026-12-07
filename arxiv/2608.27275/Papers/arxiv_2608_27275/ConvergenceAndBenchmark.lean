module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Rubén Aylwin and José Pinto,
"A Multilevel Interacting Particle System Method for the estimation of Failure Probabilities",
arXiv:2608.27275 (v1), https://arxiv.org/abs/2608.27275.
Original paper copyright (c) 2026 Rubén Aylwin and José Pinto, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2608_27275.MLIPSAlgorithm

/-!
# MLIPS Convergence Theorem, Sample Schedule, and Radial Benchmark Synthesis

Optimal multilevel sample allocation, complexity theorem, $L = 0$ critical/subcritical boundary
counterexamples, and Section 5.1 two-dimensional radial benchmark synthesis from Rubén Aylwin and
José Pinto, *A Multilevel Interacting Particle System Method for the estimation of Failure
Probabilities* (`arXiv:2608.27275v1`, Section 4.4 (Theorem 20), Appendix A, and Section 5.1):

1. **Three-regime MLIPS work envelopes**: `mlipsPaperWorkEnvelope` (the literal envelope from
   Theorem 20) and `mlipsUniformWorkEnvelope` (positive at $L = 0$), with
   `mlipsUniformWorkEnvelope_le_sixteen_mul_paperWorkEnvelope` for $L \ge 1$.
2. **$L = 0$ counterexamples for $q \le r / 2$**: `not_exists_mlips_paperWorkEnvelope_at_zero_of_le`
   and concrete realizations `symmetricUnitInterval_mlips_zero_counterexample` ($q = 1, r = 2$ and
   $q = 1, r = 3$) on `Set.Icc (-1 : ℝ) 1`.
3. **Appendix A sample schedule & Main Theorem**: `exists_mlips_sample_rate_of_given_kernels`,
   `exists_mlips_sample_rate_uniform` (constructing minorized subset-resampling kernels under
   `HasTwoSidedThresholdRegularity`), and `exists_mlips_sample_rate_of_one_le` (recovering the
   literal paper work envelope for $L \ge 1$).
4. **Section 5.1 radial benchmark MLIPS convergence**:
   `exists_mlips_sample_rate_shiftedRadialBenchmark` proving $O((1 / 2)^{q L})$ RMSE convergence to
   $\pi \vartheta$ under `mlipsUniformWorkEnvelope (1 / 2) q r L` cost.
-/

public section

open Finset MeasureTheory Set
open scoped ENNReal ProbabilityTheory BigOperators

namespace Papers.arxiv_2608_27275

open ProbabilityTheory

/-! ### 1. Three-regime MLIPS work envelopes and $L = 0$ counterexamples -/

section WorkEnvelopes

/-- Literal three-regime MLIPS computational-work envelope from Theorem 20 of
`arXiv:2608.27275v1`: $\alpha^{-2 q L}$ when $q > r / 2$, $L^4 \alpha^{-2 q L}$ when
$q = r / 2$, and $L \alpha^{-r L}$ when $q < r / 2$. -/
noncomputable def mlipsPaperWorkEnvelope (α q r : ℝ) (L : ℕ) : ℝ :=
  if r / 2 < q then α ^ (-2 * q * (L : ℝ))
  else if q = r / 2 then (L : ℝ) ^ 4 * α ^ (-2 * q * (L : ℝ))
  else (L : ℝ) * α ^ (-r * (L : ℝ))

lemma mlipsPaperWorkEnvelope_def (α q r : ℝ) (L : ℕ) :
    mlipsPaperWorkEnvelope α q r L =
      if r / 2 < q then α ^ (-2 * q * (L : ℝ))
      else if q = r / 2 then (L : ℝ) ^ 4 * α ^ (-2 * q * (L : ℝ))
      else (L : ℝ) * α ^ (-r * (L : ℝ)) := by rfl

lemma mlipsPaperWorkEnvelope_of_gt (α : ℝ) {q r : ℝ} (h : r / 2 < q) (L : ℕ) :
    mlipsPaperWorkEnvelope α q r L = α ^ (-2 * q * (L : ℝ)) := by
  simp [mlipsPaperWorkEnvelope_def, h]

lemma mlipsPaperWorkEnvelope_of_eq (α : ℝ) {q r : ℝ} (h : q = r / 2) (L : ℕ) :
    mlipsPaperWorkEnvelope α q r L = (L : ℝ) ^ 4 * α ^ (-2 * q * (L : ℝ)) := by
  simp [mlipsPaperWorkEnvelope_def, h]

lemma mlipsPaperWorkEnvelope_of_lt (α : ℝ) {q r : ℝ} (h : q < r / 2) (L : ℕ) :
    mlipsPaperWorkEnvelope α q r L = (L : ℝ) * α ^ (-r * (L : ℝ)) := by
  have h1 : ¬ r / 2 < q := not_lt_of_gt h
  simp [mlipsPaperWorkEnvelope_def, h1, h.ne]

@[simp]
lemma mlipsPaperWorkEnvelope_zero_of_le (α : ℝ) {q r : ℝ} (h : q ≤ r / 2) :
    mlipsPaperWorkEnvelope α q r 0 = 0 := by
  rcases lt_or_eq_of_le h with hlt | heq
  · rw [mlipsPaperWorkEnvelope_of_lt α hlt 0]; simp
  · rw [mlipsPaperWorkEnvelope_of_eq α heq 0]; simp

/-- Uniform all-$L \in \mathbb{N}$ three-regime MLIPS computational-work envelope:
$\alpha^{-2 q L}$ when $q > r / 2$, $(L + 1)^4 \alpha^{-2 q L}$ when $q = r / 2$, and
$(L + 1) \alpha^{-r L}$ when $q < r / 2$. -/
noncomputable def mlipsUniformWorkEnvelope (α q r : ℝ) (L : ℕ) : ℝ :=
  if r / 2 < q then α ^ (-2 * q * (L : ℝ))
  else if q = r / 2 then ((L : ℝ) + 1) ^ 4 * α ^ (-2 * q * (L : ℝ))
  else ((L : ℝ) + 1) * α ^ (-r * (L : ℝ))

lemma mlipsUniformWorkEnvelope_def (α q r : ℝ) (L : ℕ) :
    mlipsUniformWorkEnvelope α q r L =
      if r / 2 < q then α ^ (-2 * q * (L : ℝ))
      else if q = r / 2 then ((L : ℝ) + 1) ^ 4 * α ^ (-2 * q * (L : ℝ))
      else ((L : ℝ) + 1) * α ^ (-r * (L : ℝ)) := by rfl

lemma mlipsUniformWorkEnvelope_of_gt (α : ℝ) {q r : ℝ} (h : r / 2 < q) (L : ℕ) :
    mlipsUniformWorkEnvelope α q r L = α ^ (-2 * q * (L : ℝ)) := by
  simp [mlipsUniformWorkEnvelope_def, h]

lemma mlipsUniformWorkEnvelope_of_eq (α : ℝ) {q r : ℝ} (h : q = r / 2) (L : ℕ) :
    mlipsUniformWorkEnvelope α q r L = ((L : ℝ) + 1) ^ 4 * α ^ (-2 * q * (L : ℝ)) := by
  simp [mlipsUniformWorkEnvelope_def, h]

lemma mlipsUniformWorkEnvelope_of_lt (α : ℝ) {q r : ℝ} (h : q < r / 2) (L : ℕ) :
    mlipsUniformWorkEnvelope α q r L = ((L : ℝ) + 1) * α ^ (-r * (L : ℝ)) := by
  have h1 : ¬ r / 2 < q := not_lt_of_gt h
  simp [mlipsUniformWorkEnvelope_def, h1, h.ne]

/-- For every finest level $L \ge 1$ and $\alpha > 0$, `mlipsUniformWorkEnvelope` is at most
$16$ times `mlipsPaperWorkEnvelope`. -/
theorem mlipsUniformWorkEnvelope_le_sixteen_mul_paperWorkEnvelope {α : ℝ} (hα : 0 < α)
    (q r : ℝ) {L : ℕ} (hL : 1 ≤ L) :
    mlipsUniformWorkEnvelope α q r L ≤ 16 * mlipsPaperWorkEnvelope α q r L := by
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  rcases lt_trichotomy (r / 2) q with hrq | hrq | hqr
  · rw [mlipsUniformWorkEnvelope_of_gt α hrq, mlipsPaperWorkEnvelope_of_gt α hrq]
    have hpos := Real.rpow_pos_of_pos hα (-2 * q * (L : ℝ))
    linarith
  · rw [mlipsUniformWorkEnvelope_of_eq α hrq.symm, mlipsPaperWorkEnvelope_of_eq α hrq.symm]
    have hpos := Real.rpow_pos_of_pos hα (-2 * q * (L : ℝ))
    have hL2 : (L : ℝ) + 1 ≤ 2 * (L : ℝ) := by linarith
    have h4 : ((L : ℝ) + 1) ^ 4 ≤ 16 * (L : ℝ) ^ 4 := by
      calc ((L : ℝ) + 1) ^ 4 ≤ (2 * (L : ℝ)) ^ 4 :=
            pow_le_pow_left₀ (by positivity) hL2 4
        _ = 16 * (L : ℝ) ^ 4 := by ring
    calc ((L : ℝ) + 1) ^ 4 * α ^ (-2 * q * (L : ℝ))
        ≤ (16 * (L : ℝ) ^ 4) * α ^ (-2 * q * (L : ℝ)) :=
          mul_le_mul_of_nonneg_right h4 hpos.le
      _ = 16 * ((L : ℝ) ^ 4 * α ^ (-2 * q * (L : ℝ))) := by ring
  · rw [mlipsUniformWorkEnvelope_of_lt α hqr, mlipsPaperWorkEnvelope_of_lt α hqr]
    have hpos := Real.rpow_pos_of_pos hα (-r * (L : ℝ))
    have hL16 : (L : ℝ) + 1 ≤ 16 * (L : ℝ) := by linarith
    calc ((L : ℝ) + 1) * α ^ (-r * (L : ℝ))
        ≤ (16 * (L : ℝ)) * α ^ (-r * (L : ℝ)) := mul_le_mul_of_nonneg_right hL16 hpos.le
      _ = 16 * ((L : ℝ) * α ^ (-r * (L : ℝ))) := by ring

/-- When $q \le r / 2$, $W_0 > 0$, and $N_{0, 0} \ge 1$, no real constant $C_{\mathrm{wk}}$
satisfies $\mathrm{mlmcWork}(0, N_0, W) \le C_{\mathrm{wk}} \cdot
\mathrm{mlipsPaperWorkEnvelope}(\alpha, q, r, 0)$ because the literal envelope vanishes at
$L = 0$. -/
theorem not_exists_mlips_paperWorkEnvelope_at_zero_of_le (α : ℝ) {q r : ℝ} (hqr : q ≤ r / 2)
    {W : ℕ → ℝ} (hW0 : 0 < W 0) {N : ℕ → ℕ → ℕ} (hN0 : 0 < N 0 0) :
    ¬ ∃ Cwk : ℝ, mlmcWork 0 (N 0) W ≤ Cwk * mlipsPaperWorkEnvelope α q r 0 := by
  rintro ⟨Cwk, hle⟩
  rw [mlmcWork_zero, mlipsPaperWorkEnvelope_zero_of_le α hqr, mul_zero] at hle
  have hpos : 0 < (N 0 0 : ℝ) * W 0 := mul_pos (Nat.cast_pos.mpr hN0) hW0
  linarith

/-- Concrete instances on `Set.Icc (-1 : ℝ) 1` equipped with `symmetricUnitIntervalMeasure`
($G(y) = y$, $G_\ell(y) = y$, $\alpha = 1/2$, $q = 1$, $C_G = 1/12$, $\varepsilon_0 = 1$,
$M_p$ minorized subset-resampling kernels) satisfying all multilevel QoI, work, two-sided
regularity, and pairwise minorization hypotheses at both $r = 2$ ($q = r / 2$) and $r = 3$
($q < r / 2$), while refuting the unrestricted $L \in \mathbb{N}$ literal work bound of
Theorem 20 at $L = 0$. -/
theorem symmetricUnitInterval_mlips_zero_counterexample :
    let P := Set.Icc (-1 : ℝ) 1
    let μ := symmetricUnitIntervalMeasure
    let G : P → ℝ := Subtype.val
    let GApprox : ℕ → P → ℝ := fun _ y ↦ y.1
    let A : ℕ → Set P := mlipsActiveSet GApprox (1 / 12) (1 / 2) 1
    let M : ℕ → Kernel P P :=
      fun p ↦ subsetAcceptRejectKernel (subsetCondResampleKernel μ (A p)) (A p)
    HasQoIApproxRate G GApprox (1 / 12) (1 / 2) 1 ∧
      HasTwoSidedThresholdRegularity μ G 1 (1 / 12) ∧
      (∀ p : ℕ, IsMarkovKernel (M p)) ∧
      (∀ p : ℕ, M p ∘ₘ μ.restrict (A p) = μ.restrict (A p)) ∧
      IsPairwiseMinorizedOnActiveSets M A (1 / 2) ∧
      (HasLevelWorkBound (fun ℓ ↦ (4 : ℝ) ^ ℓ) (1 / 2) 2 ∧
        ¬ ∃ (N : ℕ → ℕ → ℕ) (Cwk : ℝ), (∀ L ℓ : ℕ, 0 < N L ℓ) ∧
          ∀ L : ℕ, mlmcWork L (N L) (fun ℓ ↦ (4 : ℝ) ^ ℓ) ≤
            Cwk * mlipsPaperWorkEnvelope (1 / 2) 1 2 L) ∧
      (HasLevelWorkBound (fun ℓ ↦ (8 : ℝ) ^ ℓ) (1 / 2) 3 ∧
        ¬ ∃ (N : ℕ → ℕ → ℕ) (Cwk : ℝ), (∀ L ℓ : ℕ, 0 < N L ℓ) ∧
          ∀ L : ℕ, mlmcWork L (N L) (fun ℓ ↦ (8 : ℝ) ^ ℓ) ≤
            Cwk * mlipsPaperWorkEnvelope (1 / 2) 1 3 L) := by
  dsimp only
  let P := Set.Icc (-1 : ℝ) 1
  let μ := symmetricUnitIntervalMeasure
  let G : P → ℝ := Subtype.val
  let GApprox : ℕ → P → ℝ := fun _ y ↦ y.1
  let A : ℕ → Set P := mlipsActiveSet GApprox (1 / 12) (1 / 2) 1
  let M : ℕ → Kernel P P :=
    fun p ↦ subsetAcceptRejectKernel (subsetCondResampleKernel μ (A p)) (A p)
  have hGApprox_meas : ∀ ℓ : ℕ, Measurable (GApprox ℓ) := fun _ ↦ measurable_subtype_coe
  have happrox : HasQoIApproxRate G GApprox (1 / 12) (1 / 2) 1 := by
    rw [hasQoIApproxRate_iff]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, fun ℓ y ↦ ?_⟩
    simp only [G, GApprox, sub_self, abs_zero]; positivity
  have hIoo_eq : ∀ ε : ℝ, 0 < ε → ε < 1 →
      μ.real {z : P | G z ∈ Set.Ioo (-ε) ε} = ε := fun ε hε0 hε1 ↦ by
    dsimp only [μ]
    rw [Measure.real, symmetricUnitIntervalMeasure_def, smul_apply, smul_eq_mul]
    have hemb : MeasurableEmbedding (Subtype.val : Set.Icc (-1 : ℝ) 1 → ℝ) :=
      MeasurableEmbedding.subtype_coe measurableSet_Icc
    rw [hemb.comap_apply]
    have himg : (Subtype.val '' {y : P | G y ∈ Set.Ioo (-ε) ε}) = Set.Ioo (-ε) ε := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩; exact hy
      · rintro ⟨h1, h2⟩; exact ⟨⟨x, by linarith, by linarith⟩, ⟨h1, h2⟩, rfl⟩
    have hsub : Set.Ioo (-ε) ε ⊆ Set.Icc (-1 : ℝ) 1 :=
      fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [himg, Measure.restrict_apply measurableSet_Ioo, inter_eq_self_of_subset_left hsub,
      Real.volume_Ioo, show ε - -ε = 2 * ε by ring, ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_ofNat, ENNReal.inv_mul_cancel_left (by norm_num) (by norm_num),
      ENNReal.toReal_ofReal hε0.le]
  have hreg2 : HasTwoSidedThresholdRegularity μ G 1 (1 / 12) := by
    rw [hasTwoSidedThresholdRegularity_iff, hasThresholdRegularity_iff]
    refine ⟨⟨zero_lt_one, by norm_num, 1, zero_lt_one, fun ε hε0 hε1 ↦ by
        rw [one_mul, hIoo_eq ε hε0 hε1]⟩,
      1, zero_lt_one, fun ε hε0 hε1 ↦ by rw [one_mul, hIoo_eq ε hε0 hε1]⟩
  obtain ⟨hM_markov, _, hM_res, hmin⟩ :=
    exists_isPairwiseMinorized_subsetResample_mlipsFamily hGApprox_meas happrox hreg2
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hwk2 : HasLevelWorkBound (fun ℓ ↦ (4 : ℝ) ^ ℓ) (1 / 2) 2 := by
    rw [hasLevelWorkBound_iff]
    refine ⟨fun _ ↦ by positivity, pow_right_mono₀ (by norm_num : (1 : ℝ) ≤ 4),
      by norm_num, 1, zero_lt_one, fun ℓ ↦ ?_⟩
    rw [one_mul, show (1 / 2 : ℝ) ^ (-(2 : ℝ) * (ℓ : ℝ)) =
        ((1 / 2 : ℝ) ^ (-2 : ℝ)) ^ (ℓ : ℝ) by rw [← Real.rpow_mul (by norm_num)],
      show (1 / 2 : ℝ) ^ (-2 : ℝ) = 4 by norm_num, Real.rpow_natCast]
  have hwk3 : HasLevelWorkBound (fun ℓ ↦ (8 : ℝ) ^ ℓ) (1 / 2) 3 := by
    rw [hasLevelWorkBound_iff]
    refine ⟨fun _ ↦ by positivity, pow_right_mono₀ (by norm_num : (1 : ℝ) ≤ 8),
      by norm_num, 1, zero_lt_one, fun ℓ ↦ ?_⟩
    rw [one_mul, show (1 / 2 : ℝ) ^ (-(3 : ℝ) * (ℓ : ℝ)) =
        ((1 / 2 : ℝ) ^ (-3 : ℝ)) ^ (ℓ : ℝ) by rw [← Real.rpow_mul (by norm_num)],
      show (1 / 2 : ℝ) ^ (-3 : ℝ) = 8 by norm_num, Real.rpow_natCast]
  refine ⟨happrox, hreg2, hM_markov, hM_res, hmin, ⟨hwk2, ?_⟩, ⟨hwk3, ?_⟩⟩
  · rintro ⟨N, Cwk, hN, hle⟩
    exact not_exists_mlips_paperWorkEnvelope_at_zero_of_le (1 / 2) (by norm_num)
      (by norm_num : (0 : ℝ) < (4 : ℝ) ^ 0) (hN 0 0) ⟨Cwk, hle 0⟩
  · rintro ⟨N, Cwk, hN, hle⟩
    exact not_exists_mlips_paperWorkEnvelope_at_zero_of_le (1 / 2) (by norm_num)
      (by norm_num : (0 : ℝ) < (8 : ℝ) ^ 0) (hN 0 0) ⟨Cwk, hle 0⟩

end WorkEnvelopes

/-! ### 2. Appendix A sample schedule and Main MLIPS Convergence Theorem -/

section MLIPSConvergence

private lemma sum_range_pow_le_inv_sub {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (n : ℕ) :
    ∑ k ∈ range n, β ^ k ≤ (1 - β)⁻¹ := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hid : (1 - β) * ∑ k ∈ range n, β ^ k = 1 - β ^ n := by
    induction n with
    | zero => simp
    | succ m ih => rw [sum_range_succ, mul_add, ih, pow_succ]; ring
  calc ∑ k ∈ range n, β ^ k = (1 - β)⁻¹ * ((1 - β) * ∑ k ∈ range n, β ^ k) := by
        rw [← mul_assoc, inv_mul_cancel₀ h1β.ne', one_mul]
    _ ≤ (1 - β)⁻¹ * 1 := mul_le_mul_of_nonneg_left (by linarith [pow_nonneg hβ0 n]) (by positivity)
    _ = (1 - β)⁻¹ := mul_one _

private lemma sum_range_succ_mul_pow_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (n : ℕ) :
    ∑ k ∈ range n, ((k : ℝ) + 1) * β ^ k ≤ (1 - β)⁻¹ ^ 2 := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hid : (1 - β) * ∑ k ∈ range n, ((k : ℝ) + 1) * β ^ k =
      ∑ k ∈ range n, β ^ k - (n : ℝ) * β ^ n := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, sum_range_succ, mul_add, ih, pow_succ]
      push_cast; ring
  have hle : (1 - β) * ∑ k ∈ range n, ((k : ℝ) + 1) * β ^ k ≤ (1 - β)⁻¹ := by
    have hm : 0 ≤ (n : ℝ) * β ^ n := mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hβ0 n)
    linarith [sum_range_pow_le_inv_sub hβ0 hβ1 n]
  calc ∑ k ∈ range n, ((k : ℝ) + 1) * β ^ k
      ≤ (1 - β)⁻¹ * (1 - β)⁻¹ := (le_inv_mul_iff₀ h1β).mpr hle
    _ = (1 - β)⁻¹ ^ 2 := (sq _).symm

private lemma succ_mul_pow_le_inv_sq {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (L : ℕ) :
    ((L : ℝ) + 1) * β ^ L ≤ (1 - β)⁻¹ ^ 2 := by
  have hmem : L ∈ range (L + 1) := mem_range.mpr (Nat.lt_succ_self L)
  have hterm : ((L : ℝ) + 1) * β ^ L ≤ ∑ k ∈ range (L + 1), ((k : ℝ) + 1) * β ^ k :=
    single_le_sum (f := fun k : ℕ ↦ ((k : ℝ) + 1) * β ^ k)
      (fun k _ ↦ mul_nonneg (by positivity) (pow_nonneg hβ0 k)) hmem
  exact hterm.trans (sum_range_succ_mul_pow_le hβ0 hβ1 (L + 1))

private noncomputable def mlipsTargetSampleReal (α q r : ℝ) (L k : ℕ) : ℝ :=
  if r / 2 < q then ((k : ℝ) + 1) * α ^ (-2 * q * (L : ℝ) + (2 / 3 : ℝ) * (q + r) * (k : ℝ))
  else if q = r / 2 then
    ((L : ℝ) + 1) ^ 2 * ((k : ℝ) + 1) * α ^ (-2 * q * ((L : ℝ) - (k : ℝ)))
  else ((k : ℝ) + 1) * α ^ ((2 / 3 : ℝ) * (q + r) * ((k : ℝ) - (L : ℝ)))

private lemma mlipsTargetSampleReal_of_gt {α q r : ℝ} (h : r / 2 < q) (L k : ℕ) :
    mlipsTargetSampleReal α q r L k =
      ((k : ℝ) + 1) * α ^ (-2 * q * (L : ℝ) + (2 / 3 : ℝ) * (q + r) * (k : ℝ)) := by
  simp [mlipsTargetSampleReal, h]

private lemma mlipsTargetSampleReal_of_eq {α q r : ℝ} (h : q = r / 2) (L k : ℕ) :
    mlipsTargetSampleReal α q r L k =
      ((L : ℝ) + 1) ^ 2 * ((k : ℝ) + 1) * α ^ (-2 * q * ((L : ℝ) - (k : ℝ))) := by
  simp [mlipsTargetSampleReal, h]

private lemma mlipsTargetSampleReal_of_lt {α q r : ℝ} (h : q < r / 2) (L k : ℕ) :
    mlipsTargetSampleReal α q r L k =
      ((k : ℝ) + 1) * α ^ ((2 / 3 : ℝ) * (q + r) * ((k : ℝ) - (L : ℝ))) := by
  have h1 : ¬ r / 2 < q := not_lt_of_gt h
  simp [mlipsTargetSampleReal, h1, h.ne]

private noncomputable def mlipsSampleNat (α q r : ℝ) (L ℓ : ℕ) : ℕ :=
  if ℓ ≤ L then ∑ k ∈ Finset.Icc ℓ L, max (k + 1) ⌈mlipsTargetSampleReal α q r L k⌉₊ else 1

private lemma mlipsTargetSampleReal_pos {α : ℝ} (hα0 : 0 < α) (q r : ℝ) (L k : ℕ) :
    0 < mlipsTargetSampleReal α q r L k := by
  dsimp [mlipsTargetSampleReal]
  split_ifs <;> positivity

private lemma mlipsSampleNat_pos (α q r : ℝ) (L ℓ : ℕ) :
    0 < mlipsSampleNat α q r L ℓ := by
  dsimp [mlipsSampleNat]
  split_ifs with hℓ
  · exact lt_of_lt_of_le (Nat.succ_pos ℓ)
      ((le_max_left (ℓ + 1) ⌈mlipsTargetSampleReal α q r L ℓ⌉₊).trans
        (single_le_sum (f := fun k ↦ max (k + 1) ⌈mlipsTargetSampleReal α q r L k⌉₊)
          (fun _ _ ↦ Nat.zero_le _) (mem_Icc.mpr ⟨le_rfl, hℓ⟩)))
  · exact zero_lt_one

private lemma mlipsSampleNat_antitone (α q r : ℝ) (L : ℕ) :
    ∀ p q' : ℕ, p ≤ q' → q' ≤ L → mlipsSampleNat α q r L q' ≤ mlipsSampleNat α q r L p := by
  intro p q' hpq hqL
  dsimp [mlipsSampleNat]
  rw [ite_eq_left hqL, ite_eq_left (hpq.trans hqL)]
  exact sum_le_sum_of_subset (Icc_subset_Icc_left hpq)

private lemma le_mlipsSampleNat_of_le (α q r : ℝ) {L ℓ : ℕ} (hℓ : ℓ ≤ L) :
    (ℓ : ℝ) ≤ 1 * (mlipsSampleNat α q r L ℓ : ℝ) := by
  rw [one_mul, mlipsSampleNat, ite_eq_left hℓ]
  have h0 : ℓ ≤ ∑ k ∈ Finset.Icc ℓ L, max (k + 1) ⌈mlipsTargetSampleReal α q r L k⌉₊ :=
    (Nat.le_succ ℓ).trans <|
      (le_max_left (ℓ + 1) ⌈mlipsTargetSampleReal α q r L ℓ⌉₊).trans
        (single_le_sum (f := fun k ↦ max (k + 1) ⌈mlipsTargetSampleReal α q r L k⌉₊)
          (fun _ _ ↦ Nat.zero_le _) (mem_Icc.mpr ⟨le_rfl, hℓ⟩))
  exact_mod_cast h0

private lemma mlipsTargetSampleReal_le_mlipsSampleNat (α q r : ℝ) {L ℓ : ℕ} (hℓ : ℓ ≤ L) :
    mlipsTargetSampleReal α q r L ℓ ≤ (mlipsSampleNat α q r L ℓ : ℝ) := by
  rw [mlipsSampleNat, ite_eq_left hℓ]
  have hnat : ⌈mlipsTargetSampleReal α q r L ℓ⌉₊ ≤
      ∑ k ∈ Finset.Icc ℓ L, max (k + 1) ⌈mlipsTargetSampleReal α q r L k⌉₊ :=
    (le_max_right (ℓ + 1) ⌈mlipsTargetSampleReal α q r L ℓ⌉₊).trans
      (single_le_sum (f := fun k ↦ max (k + 1) ⌈mlipsTargetSampleReal α q r L k⌉₊)
        (fun _ _ ↦ Nat.zero_le _) (mem_Icc.mpr ⟨le_rfl, hℓ⟩))
  exact (Nat.le_ceil _).trans (by exact_mod_cast hnat)

private lemma mlipsSampleNat_le_sum_Icc {α : ℝ} (hα0 : 0 < α) (q r : ℝ) {L ℓ : ℕ} (hℓ : ℓ ≤ L) :
    (mlipsSampleNat α q r L ℓ : ℝ) ≤
      ∑ k ∈ Finset.Icc ℓ L, (2 * ((k : ℝ) + 1) + mlipsTargetSampleReal α q r L k) := by
  rw [mlipsSampleNat, ite_eq_left hℓ, Nat.cast_sum]
  refine sum_le_sum fun k _ ↦ ?_
  have hceil : (⌈mlipsTargetSampleReal α q r L k⌉₊ : ℝ) <
      mlipsTargetSampleReal α q r L k + 1 :=
    Nat.ceil_lt_add_one (mlipsTargetSampleReal_pos hα0 q r L k).le
  have hmax : max (k + 1) ⌈mlipsTargetSampleReal α q r L k⌉₊ ≤
      (k + 1) + ⌈mlipsTargetSampleReal α q r L k⌉₊ :=
    max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have hmaxr : ((max (k + 1) ⌈mlipsTargetSampleReal α q r L k⌉₊ : ℕ) : ℝ) ≤
      ((k : ℝ) + 1) + (⌈mlipsTargetSampleReal α q r L k⌉₊ : ℝ) := by
    calc ((max (k + 1) ⌈mlipsTargetSampleReal α q r L k⌉₊ : ℕ) : ℝ)
        ≤ (((k + 1) + ⌈mlipsTargetSampleReal α q r L k⌉₊ : ℕ) : ℝ) := Nat.cast_le.mpr hmax
      _ = ((k : ℝ) + 1) + (⌈mlipsTargetSampleReal α q r L k⌉₊ : ℝ) := by push_cast; ring
  have hkpos : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  linarith

private lemma sum_range_inv_rpow_le {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hr : 0 < r) (k : ℕ) :
    ∑ ℓ ∈ range (k + 1), α ^ (-r * (ℓ : ℝ)) ≤ (1 - α ^ r)⁻¹ * α ^ (-r * (k : ℝ)) := by
  let β : ℝ := α ^ r
  have hβ0 : 0 ≤ β := Real.rpow_nonneg hα0.le r
  have hβ1 : β < 1 := Real.rpow_lt_one hα0.le hα1 hr
  have hterm : ∀ ℓ ∈ range (k + 1),
      α ^ (-r * (ℓ : ℝ)) = α ^ (-r * (k : ℝ)) * β ^ (k - ℓ) := fun ℓ hℓ ↦ by
    have hℓk : ℓ ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hℓ)
    have hcast : ((k - ℓ : ℕ) : ℝ) = (k : ℝ) - (ℓ : ℝ) := by
      simpa using Nat.cast_sub (R := ℝ) hℓk
    rw [← Real.rpow_natCast, show β = α ^ r from rfl, ← Real.rpow_mul hα0.le,
      ← Real.rpow_add hα0, hcast]
    congr 1; ring
  have hrefl : ∑ ℓ ∈ range (k + 1), β ^ (k - ℓ) = ∑ j ∈ range (k + 1), β ^ j := by
    simpa [Nat.succ_sub_succ_eq_sub, tsub_zero] using sum_range_reflect (fun j ↦ β ^ j) (k + 1)
  rw [sum_congr rfl hterm, ← mul_sum, hrefl, mul_comm (1 - α ^ r)⁻¹]
  exact mul_le_mul_of_nonneg_left (sum_range_pow_le_inv_sub hβ0 hβ1 (k + 1))
    (Real.rpow_nonneg hα0.le _)

private lemma exists_mlips_err_sum_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (q r : ℝ) :
    ∃ Ce > 0, ∀ L : ℕ,
      ∑ ℓ ∈ range (L + 1), (mlipsSampleNat α q r L ℓ : ℝ) ^ (-(1 : ℝ) / 2) *
          ((ℓ : ℝ) + 1) ^ ((1 : ℝ) / 2) * α ^ (q * (ℓ : ℝ)) ≤
        Ce * α ^ (q * (L : ℝ)) := by
  rcases lt_trichotomy (r / 2) q with hrq | hrq | hqr
  · let β : ℝ := α ^ ((2 * q - r) / 3)
    have hβ0 : 0 ≤ β := Real.rpow_nonneg hα0.le _
    have hβ1 : β < 1 := Real.rpow_lt_one hα0.le hα1 (by linarith)
    refine ⟨(1 - β)⁻¹, inv_pos.mpr (sub_pos.mpr hβ1), fun L ↦ ?_⟩
    have hterm : ∀ ℓ ∈ range (L + 1),
        (mlipsSampleNat α q r L ℓ : ℝ) ^ (-(1 : ℝ) / 2) * ((ℓ : ℝ) + 1) ^ ((1 : ℝ) / 2) *
          α ^ (q * (ℓ : ℝ)) ≤ α ^ (q * (L : ℝ)) * β ^ ℓ := fun ℓ hℓ ↦ by
      have hℓL : ℓ ≤ L := Nat.lt_succ_iff.mp (mem_range.mp hℓ)
      have ht_pos : 0 < mlipsTargetSampleReal α q r L ℓ := mlipsTargetSampleReal_pos hα0 q r L ℓ
      have hN_ge : mlipsTargetSampleReal α q r L ℓ ≤ (mlipsSampleNat α q r L ℓ : ℝ) :=
        mlipsTargetSampleReal_le_mlipsSampleNat α q r hℓL
      have hrpow_le : (mlipsSampleNat α q r L ℓ : ℝ) ^ (-(1 : ℝ) / 2) ≤
          (mlipsTargetSampleReal α q r L ℓ) ^ (-(1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos ht_pos hN_ge (by norm_num)
      have heq : (mlipsTargetSampleReal α q r L ℓ) ^ (-(1 : ℝ) / 2) *
          ((ℓ : ℝ) + 1) ^ ((1 : ℝ) / 2) * α ^ (q * (ℓ : ℝ)) = α ^ (q * (L : ℝ)) * β ^ ℓ := by
        rw [mlipsTargetSampleReal_of_gt hrq,
          Real.mul_rpow (by positivity) (Real.rpow_nonneg hα0.le _)]
        have hℓ1 : ((ℓ : ℝ) + 1) ^ (-(1 : ℝ) / 2) * ((ℓ : ℝ) + 1) ^ ((1 : ℝ) / 2) = 1 := by
          rw [← Real.rpow_add (by positivity : (0 : ℝ) < (ℓ : ℝ) + 1)]; norm_num
        rw [← Real.rpow_mul hα0.le, ← Real.rpow_natCast β ℓ,
          show β = α ^ ((2 * q - r) / 3) from rfl, ← Real.rpow_mul hα0.le, ← Real.rpow_add hα0]
        calc ((ℓ : ℝ) + 1) ^ (-(1 : ℝ) / 2) *
              α ^ ((-2 * q * (L : ℝ) + (2 / 3 : ℝ) * (q + r) * (ℓ : ℝ)) * (-(1 : ℝ) / 2)) *
              ((ℓ : ℝ) + 1) ^ ((1 : ℝ) / 2) * α ^ (q * (ℓ : ℝ))
            = (((ℓ : ℝ) + 1) ^ (-(1 : ℝ) / 2) * ((ℓ : ℝ) + 1) ^ ((1 : ℝ) / 2)) *
                (α ^ ((-2 * q * (L : ℝ) + (2 / 3 : ℝ) * (q + r) * (ℓ : ℝ)) * (-(1 : ℝ) / 2)) *
                  α ^ (q * (ℓ : ℝ))) := by ring
          _ = α ^ (q * (L : ℝ) + (2 * q - r) / 3 * (ℓ : ℝ)) := by
              rw [hℓ1, one_mul, ← Real.rpow_add hα0]; congr 1; ring
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrpow_le (by positivity))
        (Real.rpow_nonneg hα0.le _)).trans_eq heq
    calc ∑ ℓ ∈ range (L + 1), (mlipsSampleNat α q r L ℓ : ℝ) ^ (-(1 : ℝ) / 2) *
            ((ℓ : ℝ) + 1) ^ ((1 : ℝ) / 2) * α ^ (q * (ℓ : ℝ))
        ≤ ∑ ℓ ∈ range (L + 1), α ^ (q * (L : ℝ)) * β ^ ℓ := sum_le_sum hterm
      _ = α ^ (q * (L : ℝ)) * ∑ ℓ ∈ range (L + 1), β ^ ℓ := (mul_sum _ _ _).symm
      _ ≤ α ^ (q * (L : ℝ)) * (1 - β)⁻¹ :=
          mul_le_mul_of_nonneg_left (sum_range_pow_le_inv_sub hβ0 hβ1 (L + 1))
            (Real.rpow_nonneg hα0.le _)
      _ = (1 - β)⁻¹ * α ^ (q * (L : ℝ)) := mul_comm _ _
  · refine ⟨1, zero_lt_one, fun L ↦ ?_⟩
    rw [one_mul]
    have hterm : ∀ ℓ ∈ range (L + 1),
        (mlipsSampleNat α q r L ℓ : ℝ) ^ (-(1 : ℝ) / 2) * ((ℓ : ℝ) + 1) ^ ((1 : ℝ) / 2) *
          α ^ (q * (ℓ : ℝ)) ≤ ((L : ℝ) + 1)⁻¹ * α ^ (q * (L : ℝ)) := fun ℓ hℓ ↦ by
      have hℓL : ℓ ≤ L := Nat.lt_succ_iff.mp (mem_range.mp hℓ)
      have ht_pos : 0 < mlipsTargetSampleReal α q r L ℓ := mlipsTargetSampleReal_pos hα0 q r L ℓ
      have hN_ge : mlipsTargetSampleReal α q r L ℓ ≤ (mlipsSampleNat α q r L ℓ : ℝ) :=
        mlipsTargetSampleReal_le_mlipsSampleNat α q r hℓL
      have hrpow_le : (mlipsSampleNat α q r L ℓ : ℝ) ^ (-(1 : ℝ) / 2) ≤
          (mlipsTargetSampleReal α q r L ℓ) ^ (-(1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos ht_pos hN_ge (by norm_num)
      have heq : (mlipsTargetSampleReal α q r L ℓ) ^ (-(1 : ℝ) / 2) *
          ((ℓ : ℝ) + 1) ^ ((1 : ℝ) / 2) * α ^ (q * (ℓ : ℝ)) =
          ((L : ℝ) + 1)⁻¹ * α ^ (q * (L : ℝ)) := by
        rw [mlipsTargetSampleReal_of_eq hrq.symm,
          Real.mul_rpow (by positivity) (Real.rpow_nonneg hα0.le _),
          Real.mul_rpow (by positivity) (by positivity)]
        have hL1 : (((L : ℝ) + 1) ^ (2 : ℕ)) ^ (-(1 : ℝ) / 2) = ((L : ℝ) + 1)⁻¹ := by
          rw [← Real.rpow_natCast ((L : ℝ) + 1) 2, ← Real.rpow_mul (by positivity)]
          norm_num; exact Real.rpow_neg_one ((L : ℝ) + 1)
        have hℓ1 : ((ℓ : ℝ) + 1) ^ (-(1 : ℝ) / 2) * ((ℓ : ℝ) + 1) ^ ((1 : ℝ) / 2) = 1 := by
          rw [← Real.rpow_add (by positivity : (0 : ℝ) < (ℓ : ℝ) + 1)]; norm_num
        rw [hL1, ← Real.rpow_mul hα0.le]
        calc (((L : ℝ) + 1)⁻¹ * ((ℓ : ℝ) + 1) ^ (-(1 : ℝ) / 2)) *
              α ^ ((-2 * q * ((L : ℝ) - (ℓ : ℝ))) * (-(1 : ℝ) / 2)) *
              ((ℓ : ℝ) + 1) ^ ((1 : ℝ) / 2) * α ^ (q * (ℓ : ℝ))
            = ((L : ℝ) + 1)⁻¹ *
                (((ℓ : ℝ) + 1) ^ (-(1 : ℝ) / 2) * ((ℓ : ℝ) + 1) ^ ((1 : ℝ) / 2)) *
                (α ^ ((-2 * q * ((L : ℝ) - (ℓ : ℝ))) * (-(1 : ℝ) / 2)) *
                  α ^ (q * (ℓ : ℝ))) := by ring
          _ = ((L : ℝ) + 1)⁻¹ * α ^ (q * (L : ℝ)) := by
              rw [hℓ1, mul_one, ← Real.rpow_add hα0]; congr 2; ring
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrpow_le (by positivity))
        (Real.rpow_nonneg hα0.le _)).trans_eq heq
    calc ∑ ℓ ∈ range (L + 1), (mlipsSampleNat α q r L ℓ : ℝ) ^ (-(1 : ℝ) / 2) *
            ((ℓ : ℝ) + 1) ^ ((1 : ℝ) / 2) * α ^ (q * (ℓ : ℝ))
        ≤ ∑ _ℓ ∈ range (L + 1), ((L : ℝ) + 1)⁻¹ * α ^ (q * (L : ℝ)) := sum_le_sum hterm
      _ = α ^ (q * (L : ℝ)) := by
          rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, ← mul_assoc,
            mul_inv_cancel₀ (by positivity), one_mul]
  · let β : ℝ := α ^ ((r - 2 * q) / 3)
    have hβ0 : 0 ≤ β := Real.rpow_nonneg hα0.le _
    have hβ1 : β < 1 := Real.rpow_lt_one hα0.le hα1 (by linarith)
    refine ⟨(1 - β)⁻¹, inv_pos.mpr (sub_pos.mpr hβ1), fun L ↦ ?_⟩
    have hterm : ∀ ℓ ∈ range (L + 1),
        (mlipsSampleNat α q r L ℓ : ℝ) ^ (-(1 : ℝ) / 2) * ((ℓ : ℝ) + 1) ^ ((1 : ℝ) / 2) *
          α ^ (q * (ℓ : ℝ)) ≤ α ^ (q * (L : ℝ)) * β ^ (L - ℓ) := fun ℓ hℓ ↦ by
      have hℓL : ℓ ≤ L := Nat.lt_succ_iff.mp (mem_range.mp hℓ)
      have ht_pos : 0 < mlipsTargetSampleReal α q r L ℓ := mlipsTargetSampleReal_pos hα0 q r L ℓ
      have hN_ge : mlipsTargetSampleReal α q r L ℓ ≤ (mlipsSampleNat α q r L ℓ : ℝ) :=
        mlipsTargetSampleReal_le_mlipsSampleNat α q r hℓL
      have hrpow_le : (mlipsSampleNat α q r L ℓ : ℝ) ^ (-(1 : ℝ) / 2) ≤
          (mlipsTargetSampleReal α q r L ℓ) ^ (-(1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos ht_pos hN_ge (by norm_num)
      have hcast : ((L - ℓ : ℕ) : ℝ) = (L : ℝ) - (ℓ : ℝ) := by
        simpa using Nat.cast_sub (R := ℝ) hℓL
      have heq : (mlipsTargetSampleReal α q r L ℓ) ^ (-(1 : ℝ) / 2) *
          ((ℓ : ℝ) + 1) ^ ((1 : ℝ) / 2) * α ^ (q * (ℓ : ℝ)) =
          α ^ (q * (L : ℝ)) * β ^ (L - ℓ) := by
        rw [mlipsTargetSampleReal_of_lt hqr,
          Real.mul_rpow (by positivity) (Real.rpow_nonneg hα0.le _)]
        have hℓ1 : ((ℓ : ℝ) + 1) ^ (-(1 : ℝ) / 2) * ((ℓ : ℝ) + 1) ^ ((1 : ℝ) / 2) = 1 := by
          rw [← Real.rpow_add (by positivity : (0 : ℝ) < (ℓ : ℝ) + 1)]; norm_num
        rw [← Real.rpow_mul hα0.le, ← Real.rpow_natCast β (L - ℓ),
          show β = α ^ ((r - 2 * q) / 3) from rfl, ← Real.rpow_mul hα0.le, ← Real.rpow_add hα0,
          hcast]
        calc ((ℓ : ℝ) + 1) ^ (-(1 : ℝ) / 2) *
              α ^ (((2 / 3 : ℝ) * (q + r) * ((ℓ : ℝ) - (L : ℝ))) * (-(1 : ℝ) / 2)) *
              ((ℓ : ℝ) + 1) ^ ((1 : ℝ) / 2) * α ^ (q * (ℓ : ℝ))
            = (((ℓ : ℝ) + 1) ^ (-(1 : ℝ) / 2) * ((ℓ : ℝ) + 1) ^ ((1 : ℝ) / 2)) *
                (α ^ (((2 / 3 : ℝ) * (q + r) * ((ℓ : ℝ) - (L : ℝ))) * (-(1 : ℝ) / 2)) *
                  α ^ (q * (ℓ : ℝ))) := by ring
          _ = α ^ (q * (L : ℝ) + (r - 2 * q) / 3 * ((L : ℝ) - (ℓ : ℝ))) := by
              rw [hℓ1, one_mul, ← Real.rpow_add hα0]; congr 1; ring
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrpow_le (by positivity))
        (Real.rpow_nonneg hα0.le _)).trans_eq heq
    have hrefl (L : ℕ) :
        ∑ ℓ ∈ range (L + 1), β ^ (L - ℓ) = ∑ j ∈ range (L + 1), β ^ j := by
      simpa [Nat.succ_sub_succ_eq_sub, tsub_zero] using sum_range_reflect (fun j ↦ β ^ j) (L + 1)
    calc ∑ ℓ ∈ range (L + 1), (mlipsSampleNat α q r L ℓ : ℝ) ^ (-(1 : ℝ) / 2) *
            ((ℓ : ℝ) + 1) ^ ((1 : ℝ) / 2) * α ^ (q * (ℓ : ℝ))
        ≤ ∑ ℓ ∈ range (L + 1), α ^ (q * (L : ℝ)) * β ^ (L - ℓ) := sum_le_sum hterm
      _ = α ^ (q * (L : ℝ)) * ∑ ℓ ∈ range (L + 1), β ^ (L - ℓ) := (mul_sum _ _ _).symm
      _ = α ^ (q * (L : ℝ)) * ∑ j ∈ range (L + 1), β ^ j := by rw [hrefl L]
      _ ≤ α ^ (q * (L : ℝ)) * (1 - β)⁻¹ :=
          mul_le_mul_of_nonneg_left (sum_range_pow_le_inv_sub hβ0 hβ1 (L + 1))
            (Real.rpow_nonneg hα0.le _)
      _ = (1 - β)⁻¹ * α ^ (q * (L : ℝ)) := mul_comm _ _

private lemma exists_mlips_work_sum_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {q r : ℝ} (hr : 0 < r) :
    ∃ Cg > 0, ∀ L : ℕ,
      ∑ ℓ ∈ range (L + 1), (mlipsSampleNat α q r L ℓ : ℝ) * α ^ (-r * (ℓ : ℝ)) ≤
        Cg * mlipsUniformWorkEnvelope α q r L := by
  have h1r : 0 < 1 - α ^ r := sub_pos.mpr (Real.rpow_lt_one hα0.le hα1 hr)
  have hswap (L : ℕ) :
      ∑ ℓ ∈ range (L + 1), (mlipsSampleNat α q r L ℓ : ℝ) * α ^ (-r * (ℓ : ℝ)) ≤
        (1 - α ^ r)⁻¹ * ∑ k ∈ range (L + 1),
          (2 * ((k : ℝ) + 1) + mlipsTargetSampleReal α q r L k) * α ^ (-r * (k : ℝ)) := by
    let F : ℕ → ℝ := fun k ↦ 2 * ((k : ℝ) + 1) + mlipsTargetSampleReal α q r L k
    have hF_nonneg : ∀ k : ℕ, 0 ≤ F k := fun k ↦
      add_nonneg (by positivity) (mlipsTargetSampleReal_pos hα0 q r L k).le
    have hstep1 : ∑ ℓ ∈ range (L + 1), (mlipsSampleNat α q r L ℓ : ℝ) * α ^ (-r * (ℓ : ℝ)) ≤
        ∑ ℓ ∈ range (L + 1), (∑ k ∈ Finset.Icc ℓ L, F k) * α ^ (-r * (ℓ : ℝ)) :=
      sum_le_sum fun ℓ hℓ ↦ mul_le_mul_of_nonneg_right
        (mlipsSampleNat_le_sum_Icc hα0 q r (Nat.lt_succ_iff.mp (mem_range.mp hℓ)))
        (Real.rpow_nonneg hα0.le _)
    have hfilt1 : ∀ ℓ ∈ range (L + 1),
        (∑ k ∈ Finset.Icc ℓ L, F k) =
          ∑ k ∈ range (L + 1), if ℓ ≤ k then F k else 0 := fun ℓ hℓ ↦ by
      have hℓL : ℓ ≤ L := Nat.lt_succ_iff.mp (mem_range.mp hℓ)
      rw [← Finset.sum_filter]
      refine sum_congr ?_ fun _ _ ↦ rfl
      ext k; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]; omega
    have hfilt2 : ∀ k ∈ range (L + 1),
        (∑ ℓ ∈ range (L + 1), if ℓ ≤ k then F k * α ^ (-r * (ℓ : ℝ)) else 0) =
          F k * ∑ ℓ ∈ range (k + 1), α ^ (-r * (ℓ : ℝ)) := fun k hk ↦ by
      have hkL : k ≤ L := Nat.lt_succ_iff.mp (mem_range.mp hk)
      have hs : (range (L + 1)).filter (· ≤ k) = range (k + 1) := by
        ext ℓ; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [← Finset.sum_filter, hs, ← mul_sum]
    calc ∑ ℓ ∈ range (L + 1), (mlipsSampleNat α q r L ℓ : ℝ) * α ^ (-r * (ℓ : ℝ))
        ≤ ∑ ℓ ∈ range (L + 1), (∑ k ∈ Finset.Icc ℓ L, F k) * α ^ (-r * (ℓ : ℝ)) := hstep1
      _ = ∑ ℓ ∈ range (L + 1), ∑ k ∈ range (L + 1),
            if ℓ ≤ k then F k * α ^ (-r * (ℓ : ℝ)) else 0 := by
          refine sum_congr rfl fun ℓ hℓ ↦ ?_
          rw [hfilt1 ℓ hℓ, sum_mul]
          refine sum_congr rfl fun k _ ↦ by split_ifs <;> ring
      _ = ∑ k ∈ range (L + 1), ∑ ℓ ∈ range (L + 1),
            if ℓ ≤ k then F k * α ^ (-r * (ℓ : ℝ)) else 0 := Finset.sum_comm
      _ = ∑ k ∈ range (L + 1), F k * ∑ ℓ ∈ range (k + 1), α ^ (-r * (ℓ : ℝ)) :=
          sum_congr rfl hfilt2
      _ ≤ ∑ k ∈ range (L + 1), F k * ((1 - α ^ r)⁻¹ * α ^ (-r * (k : ℝ))) :=
          sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
            (sum_range_inv_rpow_le hα0 hα1 hr k) (hF_nonneg k)
      _ = (1 - α ^ r)⁻¹ * ∑ k ∈ range (L + 1), F k * α ^ (-r * (k : ℝ)) := by
          rw [mul_sum]; refine sum_congr rfl fun _ _ ↦ by ring
  have hextra : ∀ L : ℕ,
      ∑ k ∈ range (L + 1), 2 * ((k : ℝ) + 1) * α ^ (-r * (k : ℝ)) ≤
        2 * (1 - α ^ r)⁻¹ * (((L : ℝ) + 1) * α ^ (-r * (L : ℝ))) := fun L ↦ by
    calc ∑ k ∈ range (L + 1), 2 * ((k : ℝ) + 1) * α ^ (-r * (k : ℝ))
        ≤ ∑ k ∈ range (L + 1), (2 * ((L : ℝ) + 1)) * α ^ (-r * (k : ℝ)) := by
          refine sum_le_sum fun k hk ↦ ?_
          have hkL : (k : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hk)
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hα0.le _)
      _ = (2 * ((L : ℝ) + 1)) * ∑ k ∈ range (L + 1), α ^ (-r * (k : ℝ)) := (mul_sum _ _ _).symm
      _ ≤ (2 * ((L : ℝ) + 1)) * ((1 - α ^ r)⁻¹ * α ^ (-r * (L : ℝ))) :=
          mul_le_mul_of_nonneg_left (sum_range_inv_rpow_le hα0 hα1 hr L) (by positivity)
      _ = 2 * (1 - α ^ r)⁻¹ * (((L : ℝ) + 1) * α ^ (-r * (L : ℝ))) := by ring
  rcases lt_trichotomy (r / 2) q with hrq | hrq | hqr
  · let γ : ℝ := α ^ (2 * q - r)
    have hγ0 : 0 ≤ γ := Real.rpow_nonneg hα0.le _
    have hγ1 : γ < 1 := Real.rpow_lt_one hα0.le hα1 (by linarith)
    let β : ℝ := α ^ ((2 * q - r) / 3)
    have hβ0 : 0 ≤ β := Real.rpow_nonneg hα0.le _
    have hβ1 : β < 1 := Real.rpow_lt_one hα0.le hα1 (by linarith)
    let Cg : ℝ := (1 - α ^ r)⁻¹ * (2 * (1 - α ^ r)⁻¹ * (1 - γ)⁻¹ ^ 2 + (1 - β)⁻¹ ^ 2)
    refine ⟨Cg, by positivity, fun L ↦ ?_⟩
    rw [mlipsUniformWorkEnvelope_of_gt α hrq]
    have hex1 : ((L : ℝ) + 1) * α ^ (-r * (L : ℝ)) ≤ (1 - γ)⁻¹ ^ 2 * α ^ (-2 * q * (L : ℝ)) := by
      have heq : ((L : ℝ) + 1) * α ^ (-r * (L : ℝ)) =
          (((L : ℝ) + 1) * γ ^ L) * α ^ (-2 * q * (L : ℝ)) := by
        rw [← Real.rpow_natCast γ L, show γ = α ^ (2 * q - r) from rfl, ← Real.rpow_mul hα0.le,
          mul_assoc ((L : ℝ) + 1), ← Real.rpow_add hα0]
        congr 2; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right (succ_mul_pow_le_inv_sq hγ0 hγ1 L)
        (Real.rpow_nonneg hα0.le _)
    have hmain : ∑ k ∈ range (L + 1), mlipsTargetSampleReal α q r L k * α ^ (-r * (k : ℝ)) ≤
        (1 - β)⁻¹ ^ 2 * α ^ (-2 * q * (L : ℝ)) := by
      have hterm : ∀ k : ℕ, mlipsTargetSampleReal α q r L k * α ^ (-r * (k : ℝ)) =
          α ^ (-2 * q * (L : ℝ)) * (((k : ℝ) + 1) * β ^ k) := fun k ↦ by
        rw [mlipsTargetSampleReal_of_gt hrq, ← Real.rpow_natCast β k,
          show β = α ^ ((2 * q - r) / 3) from rfl, ← Real.rpow_mul hα0.le]
        calc ((k : ℝ) + 1) * α ^ (-2 * q * (L : ℝ) + (2 / 3 : ℝ) * (q + r) * (k : ℝ)) *
              α ^ (-r * (k : ℝ))
            = ((k : ℝ) + 1) * (α ^ (-2 * q * (L : ℝ) + (2 / 3 : ℝ) * (q + r) * (k : ℝ)) *
                α ^ (-r * (k : ℝ))) := by ring
          _ = ((k : ℝ) + 1) * (α ^ (-2 * q * (L : ℝ)) * α ^ ((2 * q - r) / 3 * (k : ℝ))) := by
              rw [← Real.rpow_add hα0, ← Real.rpow_add hα0]; congr 2; ring
          _ = α ^ (-2 * q * (L : ℝ)) * (((k : ℝ) + 1) * α ^ ((2 * q - r) / 3 * (k : ℝ))) := by ring
      simp_rw [hterm, ← mul_sum]
      rw [mul_comm ((1 - β)⁻¹ ^ 2)]
      exact mul_le_mul_of_nonneg_left (sum_range_succ_mul_pow_le hβ0 hβ1 (L + 1))
        (Real.rpow_nonneg hα0.le _)
    refine (hswap L).trans ?_
    have hsplit : ∑ k ∈ range (L + 1),
        (2 * ((k : ℝ) + 1) + mlipsTargetSampleReal α q r L k) * α ^ (-r * (k : ℝ)) =
        (∑ k ∈ range (L + 1), 2 * ((k : ℝ) + 1) * α ^ (-r * (k : ℝ))) +
          (∑ k ∈ range (L + 1), mlipsTargetSampleReal α q r L k * α ^ (-r * (k : ℝ))) := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit]
    have h2 : ∑ k ∈ range (L + 1), 2 * ((k : ℝ) + 1) * α ^ (-r * (k : ℝ)) ≤
        (2 * (1 - α ^ r)⁻¹ * (1 - γ)⁻¹ ^ 2) * α ^ (-2 * q * (L : ℝ)) :=
      (hextra L).trans ((mul_le_mul_of_nonneg_left hex1 (by positivity)).trans_eq (by ring))
    calc (1 - α ^ r)⁻¹ *
          ((∑ k ∈ range (L + 1), 2 * ((k : ℝ) + 1) * α ^ (-r * (k : ℝ))) +
            ∑ k ∈ range (L + 1), mlipsTargetSampleReal α q r L k * α ^ (-r * (k : ℝ)))
        ≤ (1 - α ^ r)⁻¹ *
            ((2 * (1 - α ^ r)⁻¹ * (1 - γ)⁻¹ ^ 2) * α ^ (-2 * q * (L : ℝ)) +
              (1 - β)⁻¹ ^ 2 * α ^ (-2 * q * (L : ℝ))) :=
          mul_le_mul_of_nonneg_left (add_le_add h2 hmain) (inv_nonneg.mpr h1r.le)
      _ = Cg * α ^ (-2 * q * (L : ℝ)) := by dsimp [Cg]; ring
  · let Cg : ℝ := (1 - α ^ r)⁻¹ * (2 * (1 - α ^ r)⁻¹ + 1)
    refine ⟨Cg, by positivity, fun L ↦ ?_⟩
    rw [mlipsUniformWorkEnvelope_of_eq α hrq.symm]
    have hL1 : (1 : ℝ) ≤ (L : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) L]
    have hex1 : ((L : ℝ) + 1) * α ^ (-r * (L : ℝ)) ≤
        ((L : ℝ) + 1) ^ 4 * α ^ (-2 * q * (L : ℝ)) := by
      have hr2q : -r * (L : ℝ) = -2 * q * (L : ℝ) := by
        calc -r * (L : ℝ) = -(2 * (r / 2)) * (L : ℝ) := by ring
          _ = -2 * q * (L : ℝ) := by rw [hrq]; ring
      rw [hr2q]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hα0.le _)
      calc (L : ℝ) + 1 = ((L : ℝ) + 1) * 1 := (mul_one _).symm
        _ ≤ ((L : ℝ) + 1) * ((L : ℝ) + 1) ^ 3 :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ hL1) (by positivity)
        _ = ((L : ℝ) + 1) ^ 4 := by ring
    have hmain : ∑ k ∈ range (L + 1), mlipsTargetSampleReal α q r L k * α ^ (-r * (k : ℝ)) ≤
        ((L : ℝ) + 1) ^ 4 * α ^ (-2 * q * (L : ℝ)) := by
      have hterm : ∀ k ∈ range (L + 1),
          mlipsTargetSampleReal α q r L k * α ^ (-r * (k : ℝ)) ≤
            ((L : ℝ) + 1) ^ 3 * α ^ (-2 * q * (L : ℝ)) := fun k hk ↦ by
        have hkL : (k : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hk)
        rw [mlipsTargetSampleReal_of_eq hrq.symm]
        have hr2q : -r * (k : ℝ) = -(2 * q) * (k : ℝ) := by
          calc -r * (k : ℝ) = -(2 * (r / 2)) * (k : ℝ) := by ring
            _ = -(2 * q) * (k : ℝ) := by rw [hrq]
        have heq : ((L : ℝ) + 1) ^ 2 * ((k : ℝ) + 1) * α ^ (-2 * q * ((L : ℝ) - (k : ℝ))) *
            α ^ (-r * (k : ℝ)) =
            ((L : ℝ) + 1) ^ 2 * ((k : ℝ) + 1) * α ^ (-2 * q * (L : ℝ)) := by
          rw [hr2q, mul_assoc (((L : ℝ) + 1) ^ 2 * ((k : ℝ) + 1)), ← Real.rpow_add hα0]
          congr 2; ring
        rw [heq]
        exact mul_le_mul_of_nonneg_right
          (by calc ((L : ℝ) + 1) ^ 2 * ((k : ℝ) + 1)
                ≤ ((L : ℝ) + 1) ^ 2 * ((L : ℝ) + 1) :=
                  mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
              _ = ((L : ℝ) + 1) ^ 3 := by ring)
          (Real.rpow_nonneg hα0.le _)
      calc ∑ k ∈ range (L + 1), mlipsTargetSampleReal α q r L k * α ^ (-r * (k : ℝ))
          ≤ ∑ _k ∈ range (L + 1), ((L : ℝ) + 1) ^ 3 * α ^ (-2 * q * (L : ℝ)) := sum_le_sum hterm
        _ = ((L : ℝ) + 1) ^ 4 * α ^ (-2 * q * (L : ℝ)) := by
            rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
    refine (hswap L).trans ?_
    have hsplit : ∑ k ∈ range (L + 1),
        (2 * ((k : ℝ) + 1) + mlipsTargetSampleReal α q r L k) * α ^ (-r * (k : ℝ)) =
        (∑ k ∈ range (L + 1), 2 * ((k : ℝ) + 1) * α ^ (-r * (k : ℝ))) +
          (∑ k ∈ range (L + 1), mlipsTargetSampleReal α q r L k * α ^ (-r * (k : ℝ))) := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit]
    have h2 := (hextra L).trans (mul_le_mul_of_nonneg_left hex1 (by positivity))
    calc (1 - α ^ r)⁻¹ *
          ((∑ k ∈ range (L + 1), 2 * ((k : ℝ) + 1) * α ^ (-r * (k : ℝ))) +
            ∑ k ∈ range (L + 1), mlipsTargetSampleReal α q r L k * α ^ (-r * (k : ℝ)))
        ≤ (1 - α ^ r)⁻¹ *
            (2 * (1 - α ^ r)⁻¹ * (((L : ℝ) + 1) ^ 4 * α ^ (-2 * q * (L : ℝ))) +
              ((L : ℝ) + 1) ^ 4 * α ^ (-2 * q * (L : ℝ))) :=
          mul_le_mul_of_nonneg_left (add_le_add h2 hmain) (inv_nonneg.mpr h1r.le)
      _ = Cg * (((L : ℝ) + 1) ^ 4 * α ^ (-2 * q * (L : ℝ))) := by dsimp [Cg]; ring
  · let β : ℝ := α ^ ((r - 2 * q) / 3)
    have hβ0 : 0 ≤ β := Real.rpow_nonneg hα0.le _
    have hβ1 : β < 1 := Real.rpow_lt_one hα0.le hα1 (by linarith)
    let Cg : ℝ := (1 - α ^ r)⁻¹ * (2 * (1 - α ^ r)⁻¹ + (1 - β)⁻¹)
    refine ⟨Cg, by positivity, fun L ↦ ?_⟩
    rw [mlipsUniformWorkEnvelope_of_lt α hqr]
    have hmain : ∑ k ∈ range (L + 1), mlipsTargetSampleReal α q r L k * α ^ (-r * (k : ℝ)) ≤
        (1 - β)⁻¹ * (((L : ℝ) + 1) * α ^ (-r * (L : ℝ))) := by
      have hterm : ∀ k ∈ range (L + 1), mlipsTargetSampleReal α q r L k * α ^ (-r * (k : ℝ)) ≤
          ((L : ℝ) + 1) * α ^ (-r * (L : ℝ)) * β ^ (L - k) := fun k hk ↦ by
        have hkL : k ≤ L := Nat.lt_succ_iff.mp (mem_range.mp hk)
        have hcast : ((L - k : ℕ) : ℝ) = (L : ℝ) - (k : ℝ) := by
          simpa using Nat.cast_sub (R := ℝ) hkL
        have heq : mlipsTargetSampleReal α q r L k * α ^ (-r * (k : ℝ)) =
            ((k : ℝ) + 1) * α ^ (-r * (L : ℝ)) * β ^ (L - k) := by
          rw [mlipsTargetSampleReal_of_lt hqr,
            ← Real.rpow_natCast β (L - k), show β = α ^ ((r - 2 * q) / 3) from rfl,
            ← Real.rpow_mul hα0.le, hcast, mul_assoc ((k : ℝ) + 1), mul_assoc ((k : ℝ) + 1),
            ← Real.rpow_add hα0, ← Real.rpow_add hα0]
          congr 2; ring
        rw [heq]
        have hkLr : (k : ℝ) ≤ (L : ℝ) := by exact_mod_cast hkL
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hα0.le _)) (pow_nonneg hβ0 _)
      have hrefl (L : ℕ) :
          ∑ k ∈ range (L + 1), β ^ (L - k) = ∑ j ∈ range (L + 1), β ^ j := by
        simpa [Nat.succ_sub_succ_eq_sub, tsub_zero] using
          sum_range_reflect (fun j ↦ β ^ j) (L + 1)
      calc ∑ k ∈ range (L + 1), mlipsTargetSampleReal α q r L k * α ^ (-r * (k : ℝ))
          ≤ ∑ k ∈ range (L + 1), ((L : ℝ) + 1) * α ^ (-r * (L : ℝ)) * β ^ (L - k) :=
            sum_le_sum hterm
        _ = ((L : ℝ) + 1) * α ^ (-r * (L : ℝ)) * ∑ k ∈ range (L + 1), β ^ (L - k) :=
            (mul_sum _ _ _).symm
        _ = ((L : ℝ) + 1) * α ^ (-r * (L : ℝ)) * ∑ j ∈ range (L + 1), β ^ j := by rw [hrefl L]
        _ ≤ ((L : ℝ) + 1) * α ^ (-r * (L : ℝ)) * (1 - β)⁻¹ :=
            mul_le_mul_of_nonneg_left (sum_range_pow_le_inv_sub hβ0 hβ1 (L + 1)) (by positivity)
        _ = (1 - β)⁻¹ * (((L : ℝ) + 1) * α ^ (-r * (L : ℝ))) := mul_comm _ _
    refine (hswap L).trans ?_
    have hsplit : ∑ k ∈ range (L + 1),
        (2 * ((k : ℝ) + 1) + mlipsTargetSampleReal α q r L k) * α ^ (-r * (k : ℝ)) =
        (∑ k ∈ range (L + 1), 2 * ((k : ℝ) + 1) * α ^ (-r * (k : ℝ))) +
          (∑ k ∈ range (L + 1), mlipsTargetSampleReal α q r L k * α ^ (-r * (k : ℝ))) := by
      rw [← sum_add_distrib]; refine sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit]
    calc (1 - α ^ r)⁻¹ *
          ((∑ k ∈ range (L + 1), 2 * ((k : ℝ) + 1) * α ^ (-r * (k : ℝ))) +
            ∑ k ∈ range (L + 1), mlipsTargetSampleReal α q r L k * α ^ (-r * (k : ℝ)))
        ≤ (1 - α ^ r)⁻¹ *
            (2 * (1 - α ^ r)⁻¹ * (((L : ℝ) + 1) * α ^ (-r * (L : ℝ))) +
              (1 - β)⁻¹ * (((L : ℝ) + 1) * α ^ (-r * (L : ℝ)))) :=
          mul_le_mul_of_nonneg_left (add_le_add (hextra L) hmain) (inv_nonneg.mpr h1r.le)
      _ = Cg * (((L : ℝ) + 1) * α ^ (-r * (L : ℝ))) := by dsimp [Cg]; ring

/-- Main MLIPS complexity theorem (Theorem 20 and Appendix A,
`arXiv:2608.27275v1`) for explicit Markov transitions $M_t$ preserving $\mu|_{A_t}$, pairwise
Doeblin minorization `IsPairwiseMinorizedOnActiveSets`, and uniform conditional survival
$q_{\min} > 0$: there exists a nonincreasing positive sample schedule $N_L(\ell)$ achieving
$O(\alpha^{q L})$ root-mean-squared error and `mlipsUniformWorkEnvelope α q r L` computational
cost across all $L \in \mathbb{N}$. -/
theorem exists_mlips_sample_rate_of_given_kernels {P : Type*} [MeasurableSpace P] {μ : Measure P}
    [IsProbabilityMeasure μ] {G : P → ℝ} (hG : Measurable G) {GApprox : ℕ → P → ℝ}
    (hGApprox : ∀ k : ℕ, Measurable (GApprox k)) {W : ℕ → ℝ} {CG α q r ε₀ : ℝ}
    (hmw : HasMultilevelApproxAndWork G GApprox W CG α q r)
    (hreg : HasThresholdRegularity μ G ε₀ CG) {M : ℕ → Kernel P P}
    (hM : ∀ t : ℕ, IsMarkovKernel (M t))
    (hM_inv : ∀ t : ℕ,
      M t ∘ₘ μ.restrict (mlipsActiveSet GApprox CG α q t) =
        μ.restrict (mlipsActiveSet GApprox CG α q t))
    {c : ℝ} (hmin : IsPairwiseMinorizedOnActiveSets M (mlipsActiveSet GApprox CG α q) c)
    {qmin : ℝ} (hqmin0 : 0 < qmin)
    (hqmin_A0 : qmin ≤ μ.real (mlipsActiveSet GApprox CG α q 0))
    (hqmin_step : ∀ p : ℕ,
      qmin * μ.real (mlipsActiveSet GApprox CG α q p) ≤
        μ.real (mlipsActiveSet GApprox CG α q (p + 1))) :
    ∃ (N : ℕ → ℕ → ℕ) (Cerr Cwk : ℝ),
      (∀ L ℓ : ℕ, 0 < N L ℓ) ∧
      (∀ L p q' : ℕ, p ≤ q' → q' ≤ L → N L q' ≤ N L p) ∧
      0 < Cerr ∧ 0 < Cwk ∧
      (∀ L : ℕ,
        (∫ ω, |(∫ y, failureIndicator G y ∂μ) -
            mlipsApprox (mlipsActiveSet GApprox CG α q) GApprox L (N L) ω| ^ 2
          ∂feynmanKacParticleMeasure μ M
            (fun k ↦ (mlipsActiveSet GApprox CG α q k).indicator 1) (N L) L) ^ ((1 : ℝ) / 2) ≤
          Cerr * α ^ (q * (L : ℝ))) ∧
      (∀ L : ℕ, mlmcWork L (N L) W ≤ Cwk * mlipsUniformWorkEnvelope α q r L) := by
  obtain ⟨happrox, hwork⟩ := hasMultilevelApproxAndWork_iff.mp hmw
  obtain ⟨_, hα0, hα1, _, _⟩ := hasQoIApproxRate_iff.mp happrox
  obtain ⟨hW_pos, hW_mono, hr, CW, hCW_pos, hW_bound⟩ := hasLevelWorkBound_iff.mp hwork
  obtain ⟨Cbias, Cpart, hCbias_pos, hCpart_pos, hrmse⟩ :=
    rmse_mlipsApprox_le_of_feynmanKac hG hGApprox happrox hreg hM hM_inv hmin
      hqmin0 hqmin_A0 hqmin_step (CN := 1) zero_le_one
  obtain ⟨Ce, hCe_pos, hCe⟩ := exists_mlips_err_sum_le hα0 hα1 q r
  obtain ⟨Cg, hCg_pos, hCg⟩ := exists_mlips_work_sum_le hα0 hα1 hr
  let N : ℕ → ℕ → ℕ := mlipsSampleNat α q r
  refine ⟨N, Cbias + Cpart * Ce, 2 * CW * Cg, mlipsSampleNat_pos α q r,
    mlipsSampleNat_antitone α q r, by positivity, by positivity, fun L ↦ ?_, fun L ↦ ?_⟩
  · have herr_L := hrmse (L := L) (N := N L) (fun p _ ↦ mlipsSampleNat_pos α q r L p)
      (mlipsSampleNat_antitone α q r L) (fun ℓ hℓ ↦ le_mlipsSampleNat_of_le α q r hℓ)
    calc (∫ ω, |(∫ y, failureIndicator G y ∂μ) -
            mlipsApprox (mlipsActiveSet GApprox CG α q) GApprox L (N L) ω| ^ 2
          ∂feynmanKacParticleMeasure μ M
            (fun k ↦ (mlipsActiveSet GApprox CG α q k).indicator 1) (N L) L) ^ ((1 : ℝ) / 2)
        ≤ Cbias * α ^ (q * (L : ℝ)) + Cpart * ∑ ℓ ∈ range (L + 1),
            (N L ℓ : ℝ) ^ (-(1 : ℝ) / 2) * ((ℓ : ℝ) + 1) ^ ((1 : ℝ) / 2) * α ^ (q * (ℓ : ℝ)) :=
          herr_L
      _ ≤ Cbias * α ^ (q * (L : ℝ)) + Cpart * (Ce * α ^ (q * (L : ℝ))) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (hCe L) hCpart_pos.le)
      _ = (Cbias + Cpart * Ce) * α ^ (q * (L : ℝ)) := by ring
  · calc mlmcWork L (N L) W
        ≤ 2 * ∑ ℓ ∈ range (L + 1), (N L ℓ : ℝ) * W ℓ :=
          mlmcWork_le_two_mul_sum L (N L) (hW_pos 0).le hW_mono
      _ ≤ 2 * ∑ ℓ ∈ range (L + 1), (N L ℓ : ℝ) * (CW * α ^ (-r * (ℓ : ℝ))) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun ℓ _ ↦
            mul_le_mul_of_nonneg_left (hW_bound ℓ) (Nat.cast_nonneg _)) zero_le_two
      _ = 2 * CW * ∑ ℓ ∈ range (L + 1), (N L ℓ : ℝ) * α ^ (-r * (ℓ : ℝ)) := by
          rw [mul_sum]; rw [mul_sum]; refine sum_congr rfl fun _ _ ↦ by ring
      _ ≤ 2 * CW * (Cg * mlipsUniformWorkEnvelope α q r L) :=
          mul_le_mul_of_nonneg_left (hCg L) (by positivity)
      _ = 2 * CW * Cg * mlipsUniformWorkEnvelope α q r L := by ring

/-- Uniform all-$L \in \mathbb{N}$ MLIPS convergence theorem (Theorem 20 in
`arXiv:2608.27275v1`): under `HasMultilevelApproxAndWork` and `HasTwoSidedThresholdRegularity`,
the canonical subset accept–reject Markov family `subsetAcceptRejectKernel (subsetCondResampleKernel
μ (A p)) (A p)` preserves both $\mu$ and $\mu|_{A_p}$, satisfies `IsPairwiseMinorizedOnActiveSets`
with constant $1 / 2$, and achieves $O(\alpha^{q L})$ root-mean-squared error with work bounded by
`mlipsUniformWorkEnvelope α q r L`. -/
theorem exists_mlips_sample_rate_uniform {P : Type*} [MeasurableSpace P] {μ : Measure P}
    [IsProbabilityMeasure μ] {G : P → ℝ} (hG : Measurable G) {GApprox : ℕ → P → ℝ}
    (hGApprox : ∀ k : ℕ, Measurable (GApprox k)) {W : ℕ → ℝ} {CG α q r ε₀ : ℝ}
    (hmw : HasMultilevelApproxAndWork G GApprox W CG α q r)
    (hreg2 : HasTwoSidedThresholdRegularity μ G ε₀ CG) :
    let A : ℕ → Set P := mlipsActiveSet GApprox CG α q
    let M : ℕ → Kernel P P :=
      fun p ↦ subsetAcceptRejectKernel (subsetCondResampleKernel μ (A p)) (A p)
    (∀ p : ℕ, IsMarkovKernel (M p)) ∧
      (∀ p : ℕ, Kernel.Invariant (M p) μ) ∧
      (∀ p : ℕ, M p ∘ₘ μ.restrict (A p) = μ.restrict (A p)) ∧
      IsPairwiseMinorizedOnActiveSets M A (1 / 2) ∧
      ∃ (N : ℕ → ℕ → ℕ) (Cerr Cwk : ℝ),
        (∀ L ℓ : ℕ, 0 < N L ℓ) ∧
        (∀ L p q' : ℕ, p ≤ q' → q' ≤ L → N L q' ≤ N L p) ∧
        0 < Cerr ∧ 0 < Cwk ∧
        (∀ L : ℕ,
          (∫ ω, |(∫ y, failureIndicator G y ∂μ) - mlipsApprox A GApprox L (N L) ω| ^ 2
            ∂feynmanKacParticleMeasure μ M (fun k ↦ (A k).indicator 1) (N L) L) ^ ((1 : ℝ) / 2) ≤
            Cerr * α ^ (q * (L : ℝ))) ∧
        (∀ L : ℕ, mlmcWork L (N L) W ≤ Cwk * mlipsUniformWorkEnvelope α q r L) := by
  dsimp only
  have happrox := (hasMultilevelApproxAndWork_iff.mp hmw).1
  obtain ⟨hM_markov, hM_inv, hM_res, hmin⟩ :=
    exists_isPairwiseMinorized_subsetResample_mlipsFamily hGApprox happrox hreg2
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨qmin, hqmin0, _, hqmin_A0, hqmin_step⟩ :=
    exists_condSurvival_lower_bound_of_twoSided happrox hreg2
  refine ⟨hM_markov, hM_inv, hM_res, hmin,
    exists_mlips_sample_rate_of_given_kernels hG hGApprox hmw
      (hasTwoSidedThresholdRegularity_iff.mp hreg2).1 hM_markov hM_res hmin hqmin0 hqmin_A0
      hqmin_step⟩

/-- MLIPS convergence theorem with the literal paper work envelope `mlipsPaperWorkEnvelope α q r L`
for all $L \ge 1$ (Theorem 20 in `arXiv:2608.27275v1`). -/
theorem exists_mlips_sample_rate_of_one_le {P : Type*} [MeasurableSpace P] {μ : Measure P}
    [IsProbabilityMeasure μ] {G : P → ℝ} (hG : Measurable G) {GApprox : ℕ → P → ℝ}
    (hGApprox : ∀ k : ℕ, Measurable (GApprox k)) {W : ℕ → ℝ} {CG α q r ε₀ : ℝ}
    (hmw : HasMultilevelApproxAndWork G GApprox W CG α q r)
    (hreg2 : HasTwoSidedThresholdRegularity μ G ε₀ CG) :
    let A : ℕ → Set P := mlipsActiveSet GApprox CG α q
    let M : ℕ → Kernel P P :=
      fun p ↦ subsetAcceptRejectKernel (subsetCondResampleKernel μ (A p)) (A p)
    ∃ (N : ℕ → ℕ → ℕ) (Cerr Cwk : ℝ),
      (∀ L ℓ : ℕ, 0 < N L ℓ) ∧
      (∀ L p q' : ℕ, p ≤ q' → q' ≤ L → N L q' ≤ N L p) ∧
      0 < Cerr ∧ 0 < Cwk ∧
      (∀ L : ℕ,
        (∫ ω, |(∫ y, failureIndicator G y ∂μ) - mlipsApprox A GApprox L (N L) ω| ^ 2
          ∂feynmanKacParticleMeasure μ M (fun k ↦ (A k).indicator 1) (N L) L) ^ ((1 : ℝ) / 2) ≤
          Cerr * α ^ (q * (L : ℝ))) ∧
      (∀ L : ℕ, 1 ≤ L → mlmcWork L (N L) W ≤ Cwk * mlipsPaperWorkEnvelope α q r L) := by
  dsimp only
  obtain ⟨_, _, _, _, N, Cerr, Cwk, hN, hN_mono, hCerr, hCwk, herr, hwk⟩ :=
    exists_mlips_sample_rate_uniform hG hGApprox hmw hreg2
  have hα0 : 0 < α := (hasQoIApproxRate_iff.mp (hasMultilevelApproxAndWork_iff.mp hmw).1).2.1
  refine ⟨N, Cerr, 16 * Cwk, hN, hN_mono, hCerr, by positivity, herr, fun L hL ↦ ?_⟩
  calc mlmcWork L (N L) W
      ≤ Cwk * mlipsUniformWorkEnvelope α q r L := hwk L
    _ ≤ Cwk * (16 * mlipsPaperWorkEnvelope α q r L) :=
        mul_le_mul_of_nonneg_left
          (mlipsUniformWorkEnvelope_le_sixteen_mul_paperWorkEnvelope hα0 q r hL) hCwk.le
    _ = 16 * Cwk * mlipsPaperWorkEnvelope α q r L := by ring

end MLIPSConvergence

/-! ### 3. Section 5.1 radial benchmark MLIPS convergence synthesis -/

section RadialBenchmarkMLIPS

/-- End-to-end MLIPS convergence synthesis for the Section 5.1 two-dimensional radial benchmark
$\mathcal{G}_\vartheta(y) = (y_1^2 + y_2^2) / 4 - \vartheta$ on `UnitSquareParam`: for
$\vartheta \in (0, 1 / 4)$, $0 < \varepsilon < \min(\vartheta, 1 / 4 - \vartheta)$, and
$q, r > 0$, the minorized subset accept–reject MLIPS estimator converges to the exact failure
probability $\pi \vartheta$ in $L^2$ at rate $O((1 / 2)^{q L})$ with total computational work
bounded by `mlipsUniformWorkEnvelope (1 / 2) q r L`. -/
theorem exists_mlips_sample_rate_shiftedRadialBenchmark {ϑ ε q r : ℝ}
    (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1 / 4) (hε0 : 0 < ε) (hε1 : ε < min ϑ (1 / 4 - ϑ))
    (hq : 0 < q) (hr : 0 < r) :
    let GApprox := shiftedRadialBenchmarkApprox ϑ ε q
    let A := mlipsActiveSet GApprox ε (1 / 2) q
    let M : ℕ → Kernel UnitSquareParam UnitSquareParam :=
      fun p ↦ subsetAcceptRejectKernel (subsetCondResampleKernel unitSquareMeasure (A p)) (A p)
    (∀ p : ℕ, IsMarkovKernel (M p)) ∧
      (∀ p : ℕ, Kernel.Invariant (M p) unitSquareMeasure) ∧
      (∀ p : ℕ, M p ∘ₘ unitSquareMeasure.restrict (A p) = unitSquareMeasure.restrict (A p)) ∧
      IsPairwiseMinorizedOnActiveSets M A (1 / 2) ∧
      ∃ (N : ℕ → ℕ → ℕ) (Cerr Cwk : ℝ),
        (∀ L ℓ : ℕ, 0 < N L ℓ) ∧
        (∀ L p q' : ℕ, p ≤ q' → q' ≤ L → N L q' ≤ N L p) ∧
        0 < Cerr ∧ 0 < Cwk ∧
        (∀ L : ℕ,
          (∫ ω, |Real.pi * ϑ - mlipsApprox A GApprox L (N L) ω| ^ 2
            ∂feynmanKacParticleMeasure unitSquareMeasure M (fun k ↦ (A k).indicator 1) (N L) L) ^
              ((1 : ℝ) / 2) ≤
            Cerr * (1 / 2 : ℝ) ^ (q * (L : ℝ))) ∧
        (∀ L : ℕ, mlmcWork L (N L) (dyadicLevelWork r) ≤
          Cwk * mlipsUniformWorkEnvelope (1 / 2) q r L) := by
  dsimp only
  have hmw := hasMultilevelApproxAndWork_shiftedRadialBenchmark ϑ hε0 hq hr
  have hreg2 := hasTwoSidedThresholdRegularity_shiftedRadialBenchmarkQoI hϑ0 hϑ1 hε1
  obtain ⟨hM, hM_inv, hM_res, hmin, N, Cerr, Cwk, hN, hN_mono, hCerr, hCwk, herr, hwk⟩ :=
    exists_mlips_sample_rate_uniform (measurable_shiftedRadialBenchmarkQoI ϑ)
      (measurable_shiftedRadialBenchmarkApprox ϑ ε q) hmw hreg2
  have hint_eq :
      (∫ y, failureIndicator (shiftedRadialBenchmarkQoI ϑ) y ∂unitSquareMeasure) = Real.pi * ϑ := by
    rw [← measureReal_lt_zero_eq_integral_failureIndicator unitSquareMeasure
      (measurable_shiftedRadialBenchmarkQoI ϑ),
      unitSquareMeasure_shiftedRadialBenchmarkQoI_lt_zero_eq hϑ0 hϑ1]
  rw [hint_eq] at herr
  exact ⟨hM, hM_inv, hM_res, hmin, N, Cerr, Cwk, hN, hN_mono, hCerr, hCwk, herr, hwk⟩

end RadialBenchmarkMLIPS

end Papers.arxiv_2608_27275
