module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tehila Dahan, Bassel Hamoud, Roie Reshef,
   Martin Jaggi, Kfir Y. Levy, "Local MixVR: Breaking the Communication-Sample Dependence in
   Distributed Learning", arXiv:2606.01128v1, https://arxiv.org/abs/2606.01128. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01128.Defs
public import Papers.arxiv_2606_01128.ErrorBound
public import Papers.arxiv_2606_01128.HuberInterval
public import Papers.arxiv_2606_01128.MainTheorem
public import Papers.arxiv_2606_01128.Probability
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Papers.arxiv_2606_01128.Smoothness
import TauCeti.Analysis.Calculus.Gradient
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples for source discrepancies and joint non-vacuity witness (`arXiv:2606.01128v1`)

This module proves:
1. **`counterexample_lemma_dist_unrepaired`**: formal disproof (under all standing and local
   hypotheses, including `η = 1 / (2 L)`) of the literal statement of **Lemma D.2 (`lem:dist`,
   `main.tex:947-955`)**, both pathwise and in expectation, at `T = 50`, `δ = 31 / 1250`.
2. **`counterexample_lemma_error_bound_unrepaired`**: formal disproof (under all standing and
   local hypotheses, including pointwise convexity and
   `η ≤ min(1/(2L), 1/(8 σ_L t √(2 K_loc + 3 t / M)))`) of the literal statement of
   **Lemma 3.1 (`lem:error-bound`, `main.tex:634-641`)** at `T = 775`, `δ = 11 / 1000`.
3. **`nonvacuity_witness_theorem_final`**: an unconditional, non-degenerate, multi-worker 2D
   stochastic convex optimization witness (`E = EuclideanSpace ℝ (Fin 2)`, `M = 2`, `R = 2`,
   `K = 4`, `D₁ = 1 > 0`, `σ = σ_L = 1/4 > 0`) jointly satisfying all hypotheses of
   **Theorem 3.2** (`theorem_final_explicit`, `theorem_final`) and all repaired main lemmas.
-/

public section

open MeasureTheory Finset InnerProductSpace Cslib.MachineLearning Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal Gradient

namespace Papers.arxiv_2606_01128

/-! ### 1. Disproof #1: literal Lemma D.2 (`lem:dist`, `main.tex:947-955`) -/

section CounterexampleDist

/-- **Formal disproof of literal Lemma D.2 (`lem:dist`, `main.tex:947-955`)**:
There exists a 1-smooth convex objective `f(x) = E_{z ∼ D}[f(x; z)]` on `ℝ` with global minimizer
`xStar = 0`, `D₁ = ‖x₀ - xStar‖ = 1 > 0`, bounded gradient variance (`σ = 1 > 0`), and `L = 1`
smoothness (`σ_L = 0 ≤ L`), such that Algorithm 3 with `M = 1`, `K = 1` (`α = 1/2`, `K_loc = 0`,
`K_avg = 1`), `β_t = 1/t`, `γ_t = 2/(t+2)`, `η_t = t · η`, and `η = 1 / 2 = 1 / (2 L)` strictly
violates BOTH the pathwise and expected forms of `lem:dist` at `t = 50`:
`D̃_{50}² < ‖x_{50} - xStar‖²` for every sample `S`, and `D̃_{50}² < E[‖x_{50} - xStar‖²]`. -/
theorem counterexample_lemma_dist_unrepaired :
    ∃ (f_stoch : ℝ → Unit → ℝ) (D : Measure Unit) (_ : IsProbabilityMeasure D)
      (L : ℝ≥0) (x₀ xStar : ℝ) (σ σ_L η : ℝ),
      0 < (L : ℝ) ∧ 0 < σ ∧ 0 ≤ σ_L ∧ 0 < η ∧ η ≤ 1 / (2 * (L : ℝ)) ∧
      0 < ‖x₀ - xStar‖ ∧
      Measurable (Function.uncurry f_stoch) ∧
      Measurable (Function.uncurry fun x z => ∇ (fun u => f_stoch u z) x) ∧
      (∀ z, Differentiable ℝ (fun u => f_stoch u z)) ∧
      (∀ z, ConvexOn ℝ Set.univ (fun u => f_stoch u z)) ∧
      (∀ z, LipschitzWith L (fun x => ∇ (fun u => f_stoch u z) x)) ∧
      Integrable (fun z => f_stoch x₀ z) D ∧
      MemLp (fun z => ∇ (fun u => f_stoch u z) x₀) 2 D ∧
      ConvexOn ℝ Set.univ (trueRisk f_stoch D) ∧
      (∀ y, trueRisk f_stoch D xStar ≤ trueRisk f_stoch D y) ∧
      (∀ x, ∫ z, ‖∇ (fun u => f_stoch u z) x - ∇ (trueRisk f_stoch D) x‖ ^ 2 ∂D ≤ σ ^ 2) ∧
      (∀ x y, ∫ z, ‖(∇ (fun u => f_stoch u z) x - ∇ (trueRisk f_stoch D) x) -
          (∇ (fun u => f_stoch u z) y - ∇ (trueRisk f_stoch D) y)‖ ^ 2 ∂D ≤
        σ_L ^ 2 * ‖x - y‖ ^ 2) ∧
      (∀ S : SampleSpace 50 1 (kAvg (1 / 2 : ℝ) 1) Unit,
        tildeDSqPathwise (fun x z => ∇ (fun u => f_stoch u z) x) (∇ (trueRisk f_stoch D))
          (kLoc (1 / 2 : ℝ) 1) (kLoc_half_pos_kAvg le_rfl) (etaSched η) betaSched gammaSched
          x₀ xStar η S 50 <
        ‖xIter (fun x z => ∇ (fun u => f_stoch u z) x)
          (kLoc (1 / 2 : ℝ) 1) (kLoc_half_pos_kAvg le_rfl) (etaSched η) betaSched gammaSched
          x₀ S 50 0 - xStar‖ ^ 2) ∧
      (tildeDSq (T := 50) (M := 1) (K_avg := kAvg (1 / 2 : ℝ) 1) D
          (fun x z => ∇ (fun u => f_stoch u z) x) (∇ (trueRisk f_stoch D))
          (kLoc (1 / 2 : ℝ) 1) (kLoc_half_pos_kAvg le_rfl) (etaSched η) betaSched gammaSched
          x₀ xStar η 50 <
        ∫ S, ‖xIter (fun x z => ∇ (fun u => f_stoch u z) x)
          (kLoc (1 / 2 : ℝ) 1) (kLoc_half_pos_kAvg le_rfl) (etaSched η) betaSched gammaSched
          x₀ S 50 0 - xStar‖ ^ 2 ∂sampleMeasure 50 1 (kAvg (1 / 2 : ℝ) 1) D) := by
  set δ : ℝ := 31 / 1250
  have hδ : 0 ≤ δ := by norm_num [δ]
  set f_stoch : ℝ → Unit → ℝ := fun x _ => huberLoss δ x
  refine ⟨f_stoch, Measure.dirac (), inferInstance, 1, 1, 0, 1, 0, 1 / 2, ?_⟩
  have htr : trueRisk f_stoch (Measure.dirac ()) = huberLoss δ := by
    ext x; rw [trueRisk_def]; simp [f_stoch]
  have hgrad_z : ∀ z, (fun x => ∇ (fun u => f_stoch u z) x) = huberGrad δ := fun _ => by
    ext x; exact gradient_huberLoss hδ x
  have hgrad_f : ∇ (trueRisk f_stoch (Measure.dirac ())) = huberGrad δ := by
    rw [htr]; ext x; exact gradient_huberLoss hδ x
  have hgf : (fun x (z : Unit) => ∇ (fun u => f_stoch u z) x) = fun x _ => huberGrad δ x := by
    ext x z; exact gradient_huberLoss hδ x
  have hgt_two : 2 < (detHuberRun δ 49).1 ^ 2 := detHuber_dist_cert
  have heps_zero : ∀ (S : SampleSpace 50 1 1 Unit) (k : ℕ), 1 ≤ k → k ≤ 50 →
      epsIter (fun x (_ : Unit) => huberGrad δ x) (huberGrad δ) 0 Nat.one_pos
        (etaSched (1 / 2)) betaSched gammaSched (1 : ℝ) S k 0 = 0 := by
    intro S k hk1 hk50
    have hsync : isSync 0 k := isSync_zero k
    have hrun_k := localMixVRRun_det_huber δ S k hk50
    have hrun_km := localMixVRRun_det_huber δ S (k - 1) (by omega)
    have hstep_d : dIter (fun x (_ : Unit) => huberGrad δ x) 0 Nat.one_pos
        (etaSched (1 / 2)) betaSched gammaSched (1 : ℝ) S k 0 =
        huberGrad δ (detHuberRun δ (k - 1)).2 := by
      have hk0 : k ≠ 0 := by omega
      rw [dIter_eq_run]
      simpa [hk0] using hrun_k.2.2.1
    have hbx_km : bxAvg (fun x (_ : Unit) => huberGrad δ x) 0 Nat.one_pos
        (etaSched (1 / 2)) betaSched gammaSched (1 : ℝ) S k = (detHuberRun δ (k - 1)).2 := by
      rw [bxAvg_eq_avg]
      simp only [Fin.sum_univ_one, Nat.cast_one, inv_one, one_smul, bxIter_eq_run]
      exact hrun_km.2.1
    rw [epsIter_eq_sub, evalPoint_of_isSync _ _ _ _ _ _ _ _ hsync, hstep_d, hbx_km, sub_self]
  have hx50 : ∀ (S : SampleSpace 50 1 1 Unit),
      xIter (fun x (_ : Unit) => huberGrad δ x) 0 Nat.one_pos
        (etaSched (1 / 2)) betaSched gammaSched (1 : ℝ) S 50 0 = (detHuberRun δ 49).1 :=
    fun S => (localMixVRRun_det_huber δ S 49 (by norm_num)).1
  have hpath : ∀ S : SampleSpace 50 1 1 Unit,
      tildeDSqPathwise (fun x (_ : Unit) => huberGrad δ x) (huberGrad δ) 0 Nat.one_pos
          (etaSched (1 / 2)) betaSched gammaSched (1 : ℝ) 0 (1 / 2) S 50 <
        ‖xIter (fun x (_ : Unit) => huberGrad δ x) 0 Nat.one_pos
          (etaSched (1 / 2)) betaSched gammaSched (1 : ℝ) S 50 0 - 0‖ ^ 2 := by
    intro S
    rw [tildeDSqPathwise_eq_add]
    have hsum0 : ∑ i : Fin 1, ∑ k ∈ Finset.Icc (1 : ℕ) 50,
        (k : ℝ) ^ 2 * ‖epsIter (fun x (_ : Unit) => huberGrad δ x) (huberGrad δ) 0 Nat.one_pos
          (etaSched (1 / 2)) betaSched gammaSched (1 : ℝ) S k i‖ ^ 2 = 0 := by
      rw [Fin.sum_univ_one]
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [heps_zero S k (Finset.mem_Icc.1 hk).1 (Finset.mem_Icc.1 hk).2]
      simp
    rw [hsum0, mul_zero, add_zero, hx50 S, sub_zero, sub_zero, Real.norm_eq_abs, abs_one, one_pow,
      mul_one, Real.norm_eq_abs, sq_abs]
    exact hgt_two
  have hexp :
      tildeDSq (T := 50) (M := 1) (K_avg := 1) (Measure.dirac ())
          (fun x (_ : Unit) => huberGrad δ x) (huberGrad δ) 0 Nat.one_pos
          (etaSched (1 / 2)) betaSched gammaSched (1 : ℝ) 0 (1 / 2) 50 <
        ∫ S, ‖xIter (fun x (_ : Unit) => huberGrad δ x) 0 Nat.one_pos
          (etaSched (1 / 2)) betaSched gammaSched (1 : ℝ) S 50 0 - 0‖ ^ 2
          ∂sampleMeasure 50 1 1 (Measure.dirac ()) := by
    rw [tildeDSq_eq_add]
    have hsum0 : ∑ i : Fin 1, ∑ k ∈ Finset.Icc (1 : ℕ) 50,
        (k : ℝ) ^ 2 * ∫ S, ‖epsIter (fun x (_ : Unit) => huberGrad δ x) (huberGrad δ) 0 Nat.one_pos
          (etaSched (1 / 2)) betaSched gammaSched (1 : ℝ) S k i‖ ^ 2
          ∂sampleMeasure 50 1 1 (Measure.dirac ()) = 0 := by
      rw [Fin.sum_univ_one]
      refine Finset.sum_eq_zero fun k hk => ?_
      have h0 : ∀ S, ‖epsIter (fun x (_ : Unit) => huberGrad δ x) (huberGrad δ) 0 Nat.one_pos
          (etaSched (1 / 2)) betaSched gammaSched (1 : ℝ) S k 0‖ ^ 2 = 0 := fun S => by
        rw [heps_zero S k (Finset.mem_Icc.1 hk).1 (Finset.mem_Icc.1 hk).2]; simp
      simp_rw [h0, integral_zero, mul_zero]
    rw [hsum0, mul_zero, add_zero, sub_zero, Real.norm_eq_abs, abs_one, one_pow, mul_one]
    have hconst : ∀ S, ‖xIter (fun x (_ : Unit) => huberGrad δ x) 0 Nat.one_pos
        (etaSched (1 / 2)) betaSched gammaSched (1 : ℝ) S 50 0 - 0‖ ^ 2 =
        (detHuberRun δ 49).1 ^ 2 := fun S => by
      rw [hx50 S, sub_zero, Real.norm_eq_abs, sq_abs]
    simp_rw [hconst, integral_const, probReal_univ, one_smul]
    exact hgt_two
  refine ⟨by norm_num, by norm_num, le_rfl, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (continuous_huberLoss hδ).comp continuous_fst |>.measurable
  · have hEq : (Function.uncurry fun x (z : Unit) => ∇ (fun u => f_stoch u z) x) =
        fun p : ℝ × Unit => huberGrad δ p.1 := by
      ext ⟨x, z⟩; exact gradient_huberLoss hδ x
    rw [hEq]
    exact (continuous_huberGrad δ).comp continuous_fst |>.measurable
  · intro _; exact differentiable_huberLoss hδ
  · intro _; exact convexOn_huberLoss hδ
  · intro z; rw [hgrad_z z]; exact lipschitzWith_huberGrad δ
  · exact integrable_dirac (by simp)
  · have hEq : (fun z : Unit => ∇ (fun u => f_stoch u z) 1) = fun _ => huberGrad δ 1 := by
      ext z; exact gradient_huberLoss hδ 1
    rw [hEq]
    exact memLp_const _
  · rw [htr]; exact convexOn_huberLoss hδ
  · intro y; rw [htr]; exact huberLoss_min hδ y
  · intro x; rw [hgrad_f]; simp [hgrad_z]
  · intro x y; rw [hgrad_f]; simp [hgrad_z]
  · rw [hgf, hgrad_f]
    have hgen : ∀ (kl ka : ℕ) (hka : 0 < ka), kl = 0 → ka = 1 →
        ∀ S : SampleSpace 50 1 ka Unit,
          tildeDSqPathwise (fun x (_ : Unit) => huberGrad δ x) (huberGrad δ) kl hka
            (etaSched (1 / 2)) betaSched gammaSched (1 : ℝ) 0 (1 / 2) S 50 <
          ‖xIter (fun x (_ : Unit) => huberGrad δ x) kl hka
            (etaSched (1 / 2)) betaSched gammaSched (1 : ℝ) S 50 0 - 0‖ ^ 2 := by
      rintro _ _ _ rfl rfl; exact hpath
    exact hgen _ _ _ kLoc_half_one kAvg_half_one
  · rw [hgf, hgrad_f]
    have hgen : ∀ (kl ka : ℕ) (hka : 0 < ka), kl = 0 → ka = 1 →
        tildeDSq (T := 50) (M := 1) (K_avg := ka) (Measure.dirac ())
            (fun x (_ : Unit) => huberGrad δ x) (huberGrad δ) kl hka
            (etaSched (1 / 2)) betaSched gammaSched (1 : ℝ) 0 (1 / 2) 50 <
          ∫ S, ‖xIter (fun x (_ : Unit) => huberGrad δ x) kl hka
            (etaSched (1 / 2)) betaSched gammaSched (1 : ℝ) S 50 0 - 0‖ ^ 2
            ∂sampleMeasure 50 1 ka (Measure.dirac ()) := by
      rintro _ _ _ rfl rfl; exact hexp
    exact hgen _ _ _ kLoc_half_one kAvg_half_one

end CounterexampleDist

/-! ### 2. Disproof #2: literal Lemma 3.1 (`lem:error-bound`, `main.tex:634-641`) -/

section CounterexampleErrorBound

/-- Uniform probability measure on `Bool`: `(1/2) • δ_true + (1/2) • δ_false`. -/
@[expose] noncomputable def uniformBoolMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private theorem isProbabilityMeasure_uniformBool : IsProbabilityMeasure uniformBoolMeasure := by
  refine ⟨?_⟩
  simp only [uniformBoolMeasure, add_apply, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  exact ENNReal.add_halves 1

private theorem integral_uniformBool {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (h : Bool → E) :
    ∫ z, h z ∂uniformBoolMeasure = (1 / 2 : ℝ) • h true + (1 / 2 : ℝ) • h false := by
  have hint : ∀ b : Bool, Integrable h ((1 / 2 : ℝ≥0∞) • Measure.dirac b) := fun b =>
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [uniformBoolMeasure, integral_add_measure (hint true) (hint false),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  have hhalf : ((1 / 2 : ℝ≥0∞).toReal) = (1 / 2 : ℝ) := by norm_num
  rw [hhalf]

/-- Sign function `true ↦ 1`, `false ↦ -1`. -/
private def boolSign (z : Bool) : ℝ := if z then 1 else -1

private theorem boolSign_sq (z : Bool) : boolSign z ^ 2 = 1 := by
  cases z <;> simp [boolSign]

private theorem abs_boolSign (z : Bool) : |boolSign z| = 1 := by
  cases z <;> simp [boolSign]

/-- Pointwise-convex perturbed 1D stochastic Huber loss parameterized by `ε ∈ [0, 1/2]`. -/
private noncomputable def pertHuber (δ ε x : ℝ) (z : Bool) : ℝ :=
  (1 - 2 * ε) * huberLoss δ x + ε * (1 + boolSign z) * huberLoss 1 x

private noncomputable def pertHuberGrad (δ ε x : ℝ) (z : Bool) : ℝ :=
  (1 - 2 * ε) * huberGrad δ x + ε * (1 + boolSign z) * huberGrad 1 x

private theorem hasDerivAt_const_mul_aux {f : ℝ → ℝ} {f' x : ℝ} (c : ℝ) (hf : HasDerivAt f f' x) :
    HasDerivAt (fun u => c * f u) (c * f') x :=
  HasDerivAt.const_mul c hf

private theorem gradient_pertHuber {δ : ℝ} (hδ : 0 ≤ δ) (ε : ℝ) (z : Bool) (x : ℝ) :
    ∇ (fun u => pertHuber δ ε u z) x = pertHuberGrad δ ε x z := by
  have h1 : HasDerivAt (fun u => (1 - 2 * ε) * huberLoss δ u)
      ((1 - 2 * ε) * huberGrad δ x) x :=
    hasDerivAt_const_mul_aux (1 - 2 * ε) (hasDerivAt_huberLoss hδ x)
  have h2 : HasDerivAt (fun u => ε * (1 + boolSign z) * huberLoss 1 u)
      (ε * (1 + boolSign z) * huberGrad 1 x) x :=
    hasDerivAt_const_mul_aux (ε * (1 + boolSign z)) (hasDerivAt_huberLoss zero_le_one x)
  exact (h1.add h2).hasGradientAt'.gradient

private theorem convexOn_pertHuber {δ ε : ℝ} (hδ : 0 ≤ δ) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (z : Bool) : ConvexOn ℝ Set.univ (fun x => pertHuber δ ε x z) := by
  have h1 : ConvexOn ℝ Set.univ (fun x => (1 - 2 * ε) * huberLoss δ x) :=
    (convexOn_huberLoss hδ).smul (by linarith)
  have h2_coeff : 0 ≤ ε * (1 + boolSign z) := by
    cases z
    · simp only [boolSign, Bool.false_eq_true, ite_false]; positivity
    · simp only [boolSign, ite_true]; positivity
  have h2 : ConvexOn ℝ Set.univ (fun x => ε * (1 + boolSign z) * huberLoss 1 x) := by
    simpa only [smul_eq_mul] using (convexOn_huberLoss zero_le_one).smul h2_coeff
  exact h1.add h2

private theorem trueRisk_pertHuber {δ : ℝ} (ε x : ℝ) :
    trueRisk (pertHuber δ ε) uniformBoolMeasure x =
      (1 - 2 * ε) * huberLoss δ x + ε * huberLoss 1 x := by
  rw [trueRisk_def, integral_uniformBool]
  simp only [pertHuber, boolSign, ite_true, Bool.false_eq_true, ite_false, smul_eq_mul]
  ring

/-- Uniform pointwise Lipschitz stability of the `M = 1, K_loc = 0, K_avg = 1` trajectory in `ε`,
independent of the sample `S`. -/
private theorem pertHuber_trajectory_lipschitz {T : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∀ n ≤ T, ∃ C : ℝ, 0 ≤ C ∧
      ∀ ε ∈ Set.Icc (0 : ℝ) 1, ∀ S : SampleSpace T 1 1 Bool,
        |(localMixVRRun (pertHuberGrad δ ε) 0 Nat.one_pos (etaSched (1 / 2)) betaSched gammaSched
            (1 : ℝ) S n).x 0 - (detHuberRun δ n).1| ≤ C * ε ∧
        |(localMixVRRun (pertHuberGrad δ ε) 0 Nat.one_pos (etaSched (1 / 2)) betaSched gammaSched
            (1 : ℝ) S n).bx 0 - (detHuberRun δ n).2| ≤ C * ε ∧
        |(localMixVRRun (pertHuberGrad δ ε) 0 Nat.one_pos (etaSched (1 / 2)) betaSched gammaSched
            (1 : ℝ) S n).dPrev 0 -
          (if n = 0 then 0 else huberGrad δ (detHuberRun δ (n - 1)).2)| ≤ C * ε ∧
        |(localMixVRRun (pertHuberGrad δ ε) 0 Nat.one_pos (etaSched (1 / 2)) betaSched gammaSched
            (1 : ℝ) S n).prevBx 0 -
          (if n = 0 then 1 else (detHuberRun δ (n - 1)).2)| ≤ C * ε := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨0, le_rfl, fun ε _ S => ?_⟩
    simp [localMixVRRun_zero, LocalMixVRState.init_x, LocalMixVRState.init_bx,
      LocalMixVRState.init_dPrev, LocalMixVRState.init_prevBx, detHuberRun_zero]
  | succ m ih =>
    intro hmT
    obtain ⟨C, hC0, hC⟩ := ih (Nat.le_of_succ_le hmT)
    have hg_diff : ∀ ε ∈ Set.Icc (0 : ℝ) 1, ∀ (x y : ℝ) (z : Bool),
        |pertHuberGrad δ ε x z - huberGrad δ y| ≤ |x - y| + 4 * ε := by
      intro ε hε x y z
      have hre : pertHuberGrad δ ε x z - huberGrad δ y =
          (huberGrad δ x - huberGrad δ y) +
            ε * ((1 + boolSign z) * huberGrad 1 x - 2 * huberGrad δ x) := by
        unfold pertHuberGrad; ring
      rw [hre]
      have h1 : |huberGrad δ x - huberGrad δ y| ≤ |x - y| := by
        simpa [Real.dist_eq] using (lipschitzWith_huberGrad δ).dist_le_mul x y
      have h2 : |(1 + boolSign z) * huberGrad 1 x - 2 * huberGrad δ x| ≤ 4 := by
        have hb1 : |huberGrad 1 x| ≤ 1 := abs_huberGrad_le zero_le_one x
        have hb2 : |huberGrad δ x| ≤ δ := abs_huberGrad_le hδ0 x
        have hbs : |1 + boolSign z| ≤ 2 := by
          cases z
          · simp only [boolSign, Bool.false_eq_true, ite_false]; norm_num
          · simp only [boolSign, ite_true]; norm_num
        calc |(1 + boolSign z) * huberGrad 1 x - 2 * huberGrad δ x|
            ≤ |(1 + boolSign z) * huberGrad 1 x| + |2 * huberGrad δ x| := abs_sub _ _
          _ = |1 + boolSign z| * |huberGrad 1 x| + 2 * |huberGrad δ x| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          _ ≤ 2 * 1 + 2 * δ := add_le_add (mul_le_mul hbs hb1 (abs_nonneg _) (by norm_num))
              (mul_le_mul_of_nonneg_left hb2 (by norm_num))
          _ ≤ 4 := by linarith
      calc |(huberGrad δ x - huberGrad δ y) +
              ε * ((1 + boolSign z) * huberGrad 1 x - 2 * huberGrad δ x)|
          ≤ |huberGrad δ x - huberGrad δ y| +
              |ε * ((1 + boolSign z) * huberGrad 1 x - 2 * huberGrad δ x)| := abs_add_le _ _
        _ = |huberGrad δ x - huberGrad δ y| +
              |ε| * |(1 + boolSign z) * huberGrad 1 x - 2 * huberGrad δ x| := by rw [abs_mul]
        _ ≤ |x - y| + ε * 4 := by
              rw [abs_of_nonneg hε.1]
              exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 hε.1)
        _ = |x - y| + 4 * ε := by ring
    set k : ℕ := m + 1
    set C' : ℝ := (1 + ((k : ℝ) / 2) * 3) * C + (4 * (k : ℝ) + 8) + 3 * C
    have hC_le_C' : C ≤ C' := by
      simp only [C']; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have h3C8_le_C' : 3 * C + 8 ≤ C' := by
      simp only [C']; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    refine ⟨C', by linarith, fun ε hε S => ?_⟩
    obtain ⟨hx, hbx, hd, hpbx⟩ := hC ε hε S
    have hmlt : m < T := hmT
    have hsync : isSync 0 k := isSync_zero k
    set st := localMixVRRun (pertHuberGrad δ ε) 0 Nat.one_pos (etaSched (1 / 2)) betaSched
      gammaSched (1 : ℝ) S m
    set z : Bool := S ⟨m, hmlt⟩ 0 0
    have hst : localMixVRRun (pertHuberGrad δ ε) 0 Nat.one_pos (etaSched (1 / 2)) betaSched
        gammaSched (1 : ℝ) S (m + 1) =
        localMixVRStep (pertHuberGrad δ ε) 0 Nat.one_pos (etaSched (1 / 2) k) (betaSched k)
          (gammaSched k) k (S ⟨m, hmlt⟩) st :=
      localMixVRRun_succ_of_lt _ _ _ _ _ _ _ _ hmlt
    have hst_d :
        (localMixVRRun (pertHuberGrad δ ε) 0 Nat.one_pos (etaSched (1 / 2)) betaSched gammaSched
          (1 : ℝ) S (m + 1)).dPrev 0 =
        pertHuberGrad δ ε (st.bx 0) z +
          (1 - betaSched k) * (st.dPrev 0 - pertHuberGrad δ ε (st.prevBx 0) z) := by
      rw [hst, localMixVRStep_dPrev_of_isSync _ _ _ _ _ _ hsync]
      simp only [Fin.sum_univ_one, Nat.cast_one, inv_one, accumulationStep_eq_add, smul_eq_mul,
        one_mul, z]
    have h1mb_nn : 0 ≤ 1 - betaSched k := one_sub_betaSched_nonneg (Nat.succ_pos m)
    have h1mb_le1 : 1 - betaSched k ≤ 1 := one_sub_betaSched_le_one k
    have hd_bd :
        |(localMixVRRun (pertHuberGrad δ ε) 0 Nat.one_pos (etaSched (1 / 2)) betaSched gammaSched
            (1 : ℝ) S (m + 1)).dPrev 0 - huberGrad δ (detHuberRun δ m).2| ≤
          (3 * C + 8) * ε := by
      rw [hst_d]
      cases m with
      | zero =>
        have hb1 : 1 - betaSched 1 = 0 := by rw [betaSched_one, sub_self]
        simp only [k, zero_add, hb1, zero_mul, add_zero]
        have h := hg_diff ε hε (st.bx 0) (detHuberRun δ 0).2 z
        nlinarith [hε.1]
      | succ r =>
        have hre :
            pertHuberGrad δ ε (st.bx 0) z +
                (1 - betaSched k) * (st.dPrev 0 - pertHuberGrad δ ε (st.prevBx 0) z) -
              huberGrad δ (detHuberRun δ (r + 1)).2 =
            (pertHuberGrad δ ε (st.bx 0) z - huberGrad δ (detHuberRun δ (r + 1)).2) +
              (1 - betaSched k) *
                ((st.dPrev 0 - huberGrad δ (detHuberRun δ r).2) -
                  (pertHuberGrad δ ε (st.prevBx 0) z - huberGrad δ (detHuberRun δ r).2)) := by
          ring
        rw [hre]
        have h1 := hg_diff ε hε (st.bx 0) (detHuberRun δ (r + 1)).2 z
        have h2 := hg_diff ε hε (st.prevBx 0) (detHuberRun δ r).2 z
        have hd' : |st.dPrev 0 - huberGrad δ (detHuberRun δ r).2| ≤ C * ε := by simpa using hd
        have hpbx' : |st.prevBx 0 - (detHuberRun δ r).2| ≤ C * ε := by simpa using hpbx
        calc |(pertHuberGrad δ ε (st.bx 0) z - huberGrad δ (detHuberRun δ (r + 1)).2) +
                (1 - betaSched k) *
                  ((st.dPrev 0 - huberGrad δ (detHuberRun δ r).2) -
                    (pertHuberGrad δ ε (st.prevBx 0) z - huberGrad δ (detHuberRun δ r).2))|
            ≤ |pertHuberGrad δ ε (st.bx 0) z - huberGrad δ (detHuberRun δ (r + 1)).2| +
                |(1 - betaSched k) *
                  ((st.dPrev 0 - huberGrad δ (detHuberRun δ r).2) -
                    (pertHuberGrad δ ε (st.prevBx 0) z - huberGrad δ (detHuberRun δ r).2))| :=
              abs_add_le _ _
          _ ≤ (|st.bx 0 - (detHuberRun δ (r + 1)).2| + 4 * ε) +
                1 * (|st.dPrev 0 - huberGrad δ (detHuberRun δ r).2| +
                  |pertHuberGrad δ ε (st.prevBx 0) z - huberGrad δ (detHuberRun δ r).2|) := by
              rw [abs_mul, abs_of_nonneg h1mb_nn]
              refine add_le_add h1 ?_
              exact (mul_le_mul_of_nonneg_right h1mb_le1 (abs_nonneg _)).trans
                (mul_le_mul_of_nonneg_left (abs_sub _ _) zero_le_one)
          _ ≤ (3 * C + 8) * ε := by linarith
    have hx_bd :
        |(localMixVRRun (pertHuberGrad δ ε) 0 Nat.one_pos (etaSched (1 / 2)) betaSched gammaSched
            (1 : ℝ) S (m + 1)).x 0 - (detHuberRun δ (m + 1)).1| ≤ C' * ε := by
      have hxeq :
          (localMixVRRun (pertHuberGrad δ ε) 0 Nat.one_pos (etaSched (1 / 2)) betaSched gammaSched
            (1 : ℝ) S (m + 1)).x 0 =
          st.x 0 - ((k : ℝ) / 2) *
            (localMixVRRun (pertHuberGrad δ ε) 0 Nat.one_pos (etaSched (1 / 2)) betaSched
              gammaSched (1 : ℝ) S (m + 1)).dPrev 0 := by
        rw [hst, localMixVRStep_x_of_isSync _ _ _ _ _ _ hsync, ← hst]
        simp only [Fin.sum_univ_one, Nat.cast_one, inv_one, etaSched_eq_mul, smul_eq_mul]
        ring
      rw [hxeq, detHuberRun_succ, detHuberStep_fst]
      have hre :
          st.x 0 - (k : ℝ) / 2 * (localMixVRRun (pertHuberGrad δ ε) 0 Nat.one_pos
              (etaSched (1 / 2)) betaSched gammaSched (1 : ℝ) S (m + 1)).dPrev 0 -
            ((detHuberRun δ m).1 - (k : ℝ) / 2 * huberGrad δ (detHuberRun δ m).2) =
          (st.x 0 - (detHuberRun δ m).1) -
            ((k : ℝ) / 2) * ((localMixVRRun (pertHuberGrad δ ε) 0 Nat.one_pos (etaSched (1 / 2))
              betaSched gammaSched (1 : ℝ) S (m + 1)).dPrev 0 -
              huberGrad δ (detHuberRun δ m).2) := by
        ring
      rw [hre]
      have hsub := abs_sub (st.x 0 - (detHuberRun δ m).1)
        (((k : ℝ) / 2) * ((localMixVRRun (pertHuberGrad δ ε) 0 Nat.one_pos (etaSched (1 / 2))
          betaSched gammaSched (1 : ℝ) S (m + 1)).dPrev 0 - huberGrad δ (detHuberRun δ m).2))
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) / 2)] at hsub
      have hk_mul := mul_le_mul_of_nonneg_left hd_bd (by positivity : (0 : ℝ) ≤ (k : ℝ) / 2)
      have hC_le : C * ε + (k : ℝ) / 2 * ((3 * C + 8) * ε) ≤ C' * ε := by
        simp only [C']
        have : 0 ≤ (3 * C + 8) * ε := mul_nonneg (by positivity) hε.1
        nlinarith
      linarith
    have hbx_bd :
        |(localMixVRRun (pertHuberGrad δ ε) 0 Nat.one_pos (etaSched (1 / 2)) betaSched gammaSched
            (1 : ℝ) S (m + 1)).bx 0 - (detHuberRun δ (m + 1)).2| ≤ C' * ε := by
      have hbxeq :
          (localMixVRRun (pertHuberGrad δ ε) 0 Nat.one_pos (etaSched (1 / 2)) betaSched gammaSched
            (1 : ℝ) S (m + 1)).bx 0 =
          gammaSched k *
              (localMixVRRun (pertHuberGrad δ ε) 0 Nat.one_pos (etaSched (1 / 2)) betaSched
                gammaSched (1 : ℝ) S (m + 1)).x 0 +
            (1 - gammaSched k) * st.bx 0 := by
        rw [hst, localMixVRStep_bx_of_isSync _ _ _ _ _ _ hsync, ← hst]
        simp only [Fin.sum_univ_one, Nat.cast_one, inv_one, smul_eq_mul, one_mul]
      have hdeteq : (detHuberRun δ (m + 1)).2 =
          gammaSched k * (detHuberRun δ (m + 1)).1 +
            (1 - gammaSched k) * (detHuberRun δ m).2 := by
        rw [detHuberRun_succ, detHuberStep_snd, ← detHuberRun_succ,
          one_sub_gammaSched_eq_div, gammaSched_eq_div]
      rw [hbxeq, hdeteq]
      have hre :
          gammaSched k * (localMixVRRun (pertHuberGrad δ ε) 0 Nat.one_pos (etaSched (1 / 2))
              betaSched gammaSched (1 : ℝ) S (m + 1)).x 0 + (1 - gammaSched k) * st.bx 0 -
            (gammaSched k * (detHuberRun δ (m + 1)).1 +
              (1 - gammaSched k) * (detHuberRun δ m).2) =
          gammaSched k * ((localMixVRRun (pertHuberGrad δ ε) 0 Nat.one_pos (etaSched (1 / 2))
              betaSched gammaSched (1 : ℝ) S (m + 1)).x 0 - (detHuberRun δ (m + 1)).1) +
            (1 - gammaSched k) * (st.bx 0 - (detHuberRun δ m).2) := by ring
      rw [hre]
      have hg_nn : 0 ≤ gammaSched k := gammaSched_nonneg k
      have h1g_nn : 0 ≤ 1 - gammaSched k := one_sub_gammaSched_nonneg k
      have hCε_le : C * ε ≤ C' * ε := mul_le_mul_of_nonneg_right hC_le_C' hε.1
      calc |gammaSched k * ((localMixVRRun (pertHuberGrad δ ε) 0 Nat.one_pos (etaSched (1 / 2))
              betaSched gammaSched (1 : ℝ) S (m + 1)).x 0 - (detHuberRun δ (m + 1)).1) +
              (1 - gammaSched k) * (st.bx 0 - (detHuberRun δ m).2)|
          ≤ |gammaSched k * ((localMixVRRun (pertHuberGrad δ ε) 0 Nat.one_pos (etaSched (1 / 2))
              betaSched gammaSched (1 : ℝ) S (m + 1)).x 0 - (detHuberRun δ (m + 1)).1)| +
              |(1 - gammaSched k) * (st.bx 0 - (detHuberRun δ m).2)| := abs_add_le _ _
        _ = gammaSched k * |(localMixVRRun (pertHuberGrad δ ε) 0 Nat.one_pos (etaSched (1 / 2))
              betaSched gammaSched (1 : ℝ) S (m + 1)).x 0 - (detHuberRun δ (m + 1)).1| +
              (1 - gammaSched k) * |st.bx 0 - (detHuberRun δ m).2| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hg_nn, abs_of_nonneg h1g_nn]
        _ ≤ gammaSched k * (C' * ε) + (1 - gammaSched k) * (C' * ε) :=
            add_le_add (mul_le_mul_of_nonneg_left hx_bd hg_nn)
              (mul_le_mul_of_nonneg_left (hbx.trans hCε_le) h1g_nn)
        _ = C' * ε := by ring
    have hd_bd' :
        |(localMixVRRun (pertHuberGrad δ ε) 0 Nat.one_pos (etaSched (1 / 2)) betaSched gammaSched
            (1 : ℝ) S (m + 1)).dPrev 0 -
          (if m + 1 = 0 then 0 else huberGrad δ (detHuberRun δ (m + 1 - 1)).2)| ≤ C' * ε := by
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
      exact hd_bd.trans (mul_le_mul_of_nonneg_right h3C8_le_C' hε.1)
    have hpbx_bd :
        |(localMixVRRun (pertHuberGrad δ ε) 0 Nat.one_pos (etaSched (1 / 2)) betaSched gammaSched
            (1 : ℝ) S (m + 1)).prevBx 0 -
          (if m + 1 = 0 then 1 else (detHuberRun δ (m + 1 - 1)).2)| ≤ C' * ε := by
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
      have hp : (localMixVRRun (pertHuberGrad δ ε) 0 Nat.one_pos (etaSched (1 / 2)) betaSched
          gammaSched (1 : ℝ) S (m + 1)).prevBx 0 = st.bx 0 := by
        rw [hst, localMixVRStep_prevBx_of_isSync _ _ _ _ _ _ hsync]
        simp only [Fin.sum_univ_one, Nat.cast_one, inv_one, one_smul]
      rw [hp]
      exact hbx.trans (mul_le_mul_of_nonneg_right hC_le_C' hε.1)
    exact ⟨hx_bd, hbx_bd, hd_bd', hpbx_bd⟩

/-- **Formal disproof of literal Lemma 3.1 (`lem:error-bound`, `main.tex:634-641`)**:
There exists a 1-smooth pointwise-convex stochastic objective `f(x) = E_{z ∼ D}[f(x; z)]` on `ℝ`
with global minimizer `xStar = 0`, `D₁ = ‖x₀ - xStar‖ = 1 > 0`, bounded gradient variance
(`σ > 0`), and `L = 1` smoothness (`σ_L > 0`), such that Algorithm 3 with `M = 1`, `K = 1`
(`α = 1/2`, `K_loc = 0`, `K_avg = 1`), `β_t = 1/t`, `γ_t = 2/(t+2)`, `η_t = t · η`, and
`η = 1 / 2 ≤ min(1 / (2 L), 1 / (8 σ_L t √(2 K_loc + 3 t / M)))` strictly violates the stated
bound of `lem:error-bound` at `t = 775`:
`2 K_loc (2 σ² + 32 σ_L² D₁²) + 3 t (2 σ² + 32 σ_L² D₁²) / M < (1 / M) ∑_i t² E‖ε_t^(i)‖²`. -/
theorem counterexample_lemma_error_bound_unrepaired :
    ∃ (f_stoch : ℝ → Bool → ℝ) (D : Measure Bool) (_ : IsProbabilityMeasure D)
      (L : ℝ≥0) (x₀ xStar : ℝ) (σ σ_L η : ℝ),
      0 < (L : ℝ) ∧ 0 < σ ∧ 0 < σ_L ∧ 0 < η ∧
      η ≤ min (1 / (2 * (L : ℝ)))
        (1 / (8 * σ_L * (775 : ℝ) *
          Real.sqrt (2 * (kLoc (1 / 2 : ℝ) 1 : ℝ) + 3 * (775 : ℝ) / (1 : ℝ)))) ∧
      0 < ‖x₀ - xStar‖ ∧
      Measurable (Function.uncurry f_stoch) ∧
      Measurable (Function.uncurry fun x z => ∇ (fun u => f_stoch u z) x) ∧
      (∀ z, Differentiable ℝ (fun u => f_stoch u z)) ∧
      (∀ z, ConvexOn ℝ Set.univ (fun u => f_stoch u z)) ∧
      (∀ z, LipschitzWith L (fun x => ∇ (fun u => f_stoch u z) x)) ∧
      Integrable (fun z => f_stoch x₀ z) D ∧
      MemLp (fun z => ∇ (fun u => f_stoch u z) x₀) 2 D ∧
      ConvexOn ℝ Set.univ (trueRisk f_stoch D) ∧
      (∀ y, trueRisk f_stoch D xStar ≤ trueRisk f_stoch D y) ∧
      (∀ x, ∫ z, ‖∇ (fun u => f_stoch u z) x - ∇ (trueRisk f_stoch D) x‖ ^ 2 ∂D ≤ σ ^ 2) ∧
      (∀ x y, ∫ z, ‖(∇ (fun u => f_stoch u z) x - ∇ (trueRisk f_stoch D) x) -
          (∇ (fun u => f_stoch u z) y - ∇ (trueRisk f_stoch D) y)‖ ^ 2 ∂D ≤
        σ_L ^ 2 * ‖x - y‖ ^ 2) ∧
      (2 * (kLoc (1 / 2 : ℝ) 1 : ℝ) * (2 * σ ^ 2 + 32 * σ_L ^ 2 * ‖x₀ - xStar‖ ^ 2) +
          3 * (775 : ℝ) * (2 * σ ^ 2 + 32 * σ_L ^ 2 * ‖x₀ - xStar‖ ^ 2) / (1 : ℝ) <
        ((1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 1, (775 : ℝ) ^ 2 *
          ∫ S, ‖epsIter (fun x z => ∇ (fun u => f_stoch u z) x) (∇ (trueRisk f_stoch D))
              (kLoc (1 / 2 : ℝ) 1) (kLoc_half_pos_kAvg le_rfl) (etaSched η) betaSched gammaSched
              x₀ S 775 i‖ ^ 2
            ∂sampleMeasure 775 1 (kAvg (1 / 2 : ℝ) 1) D) := by
  let : IsProbabilityMeasure uniformBoolMeasure := isProbabilityMeasure_uniformBool
  set δ : ℝ := 11 / 1000
  have hδ0 : 0 ≤ δ := by norm_num [δ]
  have hδ1 : δ ≤ 1 := by norm_num [δ]
  -- Extract a uniform Lipschitz constant `C ≥ 1` valid for all `n ≤ 775`
  have hall : ∀ n ∈ Finset.range 776, ∃ C : ℝ, 0 ≤ C ∧
      ∀ ε ∈ Set.Icc (0 : ℝ) 1, ∀ S : SampleSpace 775 1 1 Bool,
        |(localMixVRRun (pertHuberGrad δ ε) 0 Nat.one_pos (etaSched (1 / 2)) betaSched gammaSched
            (1 : ℝ) S n).bx 0 - (detHuberRun δ n).2| ≤ C * ε := by
    intro n hn
    obtain ⟨C, hC0, hC⟩ := pertHuber_trajectory_lipschitz (T := 775) hδ0 hδ1 n
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))
    exact ⟨C, hC0, fun ε hε S => (hC ε hε S).2.1⟩
  choose Cfn hCfn0 hCfn using hall
  set gC : ℕ → ℝ := fun n => if h : n ∈ Finset.range 776 then Cfn n h else 0
  have hgC0 : ∀ n, 0 ≤ gC n := fun n => by
    simp only [gC]
    split_ifs with h
    · exact hCfn0 n h
    · exact le_rfl
  set C : ℝ := 1 + ∑ n ∈ Finset.range 776, gC n
  have hC_ge1 : 1 ≤ C := by
    have hsum : 0 ≤ ∑ n ∈ Finset.range 776, gC n := Finset.sum_nonneg fun n _ => hgC0 n
    linarith
  have hCpos : 0 < C := by linarith
  have hC_unif : ∀ n ≤ 775, ∀ ε ∈ Set.Icc (0 : ℝ) 1, ∀ S : SampleSpace 775 1 1 Bool,
      |(localMixVRRun (pertHuberGrad δ ε) 0 Nat.one_pos (etaSched (1 / 2)) betaSched gammaSched
          (1 : ℝ) S n).bx 0 - (detHuberRun δ n).2| ≤ C * ε := by
    intro n hn ε hε S
    have hmem : n ∈ Finset.range 776 := Finset.mem_range.2 (Nat.lt_succ_of_le hn)
    have hCle : Cfn n hmem ≤ C := by
      have hle : gC n ≤ ∑ m ∈ Finset.range 776, gC m :=
        Finset.single_le_sum (fun m _ => hgC0 m) hmem
      simp only [gC, hmem, dite_true] at hle
      linarith
    exact (hCfn n hmem ε hε S).trans (mul_le_mul_of_nonneg_right hCle hε.1)
  -- Choose `ε > 0` small enough for both the step-size bound and the `1 / 10` per-step budget
  set ε : ℝ := min (1 / (4 * (775 : ℝ) * Real.sqrt (3 * (775 : ℝ))))
    (1 / ((10 ^ 12 : ℝ) * C))
  have hε_pos : 0 < ε := by positivity
  have hε_le1 : ε ≤ 1 / (4 * (775 : ℝ) * Real.sqrt (3 * (775 : ℝ))) := min_le_left _ _
  have hε_le2 : ε ≤ 1 / ((10 ^ 12 : ℝ) * C) := min_le_right _ _
  have hε_le_half : ε ≤ 1 / 2 := by
    refine hε_le2.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hε_mem : ε ∈ Set.Icc (0 : ℝ) 1 := ⟨hε_pos.le, by linarith⟩
  -- Basic properties of `pertHuber δ ε`
  set f_stoch : ℝ → Bool → ℝ := pertHuber δ ε
  have htr : trueRisk f_stoch uniformBoolMeasure =
      fun x => (1 - 2 * ε) * huberLoss δ x + ε * huberLoss 1 x := by
    ext x; exact trueRisk_pertHuber ε x
  have hgrad_z : ∀ z, (fun x => ∇ (fun u => f_stoch u z) x) = fun x => pertHuberGrad δ ε x z :=
    fun z => by ext x; exact gradient_pertHuber hδ0 ε z x
  have hgrad_f : ∇ (trueRisk f_stoch uniformBoolMeasure) =
      fun x => (1 - 2 * ε) * huberGrad δ x + ε * huberGrad 1 x := by
    rw [htr]; ext x
    have h1 := hasDerivAt_const_mul_aux (1 - 2 * ε) (hasDerivAt_huberLoss hδ0 x)
    have h2 := hasDerivAt_const_mul_aux ε (hasDerivAt_huberLoss zero_le_one x)
    exact (h1.add h2).hasGradientAt'.gradient
  have hdiff_z : ∀ z, Differentiable ℝ (fun u => f_stoch u z) := fun z x =>
    ((hasDerivAt_const_mul_aux (1 - 2 * ε) (hasDerivAt_huberLoss hδ0 x)).add
      (hasDerivAt_const_mul_aux (ε * (1 + boolSign z))
        (hasDerivAt_huberLoss zero_le_one x))).differentiableAt
  have hLip_z : ∀ z, LipschitzWith 1 (fun x => ∇ (fun u => f_stoch u z) x) := by
    intro z
    rw [hgrad_z z, lipschitzWith_iff_dist_le_mul]
    intro x y
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, pertHuberGrad]
    have hre : ((1 - 2 * ε) * huberGrad δ x + ε * (1 + boolSign z) * huberGrad 1 x) -
        ((1 - 2 * ε) * huberGrad δ y + ε * (1 + boolSign z) * huberGrad 1 y) =
        (1 - 2 * ε) * (huberGrad δ x - huberGrad δ y) +
          (ε * (1 + boolSign z)) * (huberGrad 1 x - huberGrad 1 y) := by ring
    rw [hre]
    have h1 : |huberGrad δ x - huberGrad δ y| ≤ |x - y| := by
      simpa [Real.dist_eq] using (lipschitzWith_huberGrad δ).dist_le_mul x y
    have h2 : |huberGrad 1 x - huberGrad 1 y| ≤ |x - y| := by
      simpa [Real.dist_eq] using (lipschitzWith_huberGrad 1).dist_le_mul x y
    have hcoeff0 : 0 ≤ ε * (1 + boolSign z) := by
      cases z
      · simp only [boolSign, Bool.false_eq_true, ite_false]; positivity
      · simp only [boolSign, ite_true]; positivity
    have hcoeff2 : ε * (1 + boolSign z) ≤ 2 * ε := by
      cases z
      · simp only [boolSign, Bool.false_eq_true, ite_false]; linarith
      · simp only [boolSign, ite_true]; linarith
    calc |(1 - 2 * ε) * (huberGrad δ x - huberGrad δ y) +
            ε * (1 + boolSign z) * (huberGrad 1 x - huberGrad 1 y)|
        ≤ |(1 - 2 * ε) * (huberGrad δ x - huberGrad δ y)| +
            |ε * (1 + boolSign z) * (huberGrad 1 x - huberGrad 1 y)| := abs_add_le _ _
      _ = (1 - 2 * ε) * |huberGrad δ x - huberGrad δ y| +
            (ε * (1 + boolSign z)) * |huberGrad 1 x - huberGrad 1 y| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hcoeff0]
      _ ≤ (1 - 2 * ε) * |x - y| + (ε * (1 + boolSign z)) * |x - y| :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (by linarith))
            (mul_le_mul_of_nonneg_left h2 hcoeff0)
      _ ≤ (1 - 2 * ε) * |x - y| + (2 * ε) * |x - y| := by
          gcongr
      _ = |x - y| := by ring
  have hLipF : LipschitzWith 1 (∇ (trueRisk f_stoch uniformBoolMeasure)) := by
    rw [hgrad_f, lipschitzWith_iff_dist_le_mul]
    intro x y
    simp only [NNReal.coe_one, one_mul, Real.dist_eq]
    have hre : ((1 - 2 * ε) * huberGrad δ x + ε * huberGrad 1 x) -
        ((1 - 2 * ε) * huberGrad δ y + ε * huberGrad 1 y) =
        (1 - 2 * ε) * (huberGrad δ x - huberGrad δ y) + ε * (huberGrad 1 x - huberGrad 1 y) := by
      ring
    rw [hre]
    have h1 : |huberGrad δ x - huberGrad δ y| ≤ |x - y| := by
      simpa [Real.dist_eq] using (lipschitzWith_huberGrad δ).dist_le_mul x y
    have h2 : |huberGrad 1 x - huberGrad 1 y| ≤ |x - y| := by
      simpa [Real.dist_eq] using (lipschitzWith_huberGrad 1).dist_le_mul x y
    calc |(1 - 2 * ε) * (huberGrad δ x - huberGrad δ y) +
            ε * (huberGrad 1 x - huberGrad 1 y)|
        ≤ |(1 - 2 * ε) * (huberGrad δ x - huberGrad δ y)| +
            |ε * (huberGrad 1 x - huberGrad 1 y)| := abs_add_le _ _
      _ = (1 - 2 * ε) * |huberGrad δ x - huberGrad δ y| +
            ε * |huberGrad 1 x - huberGrad 1 y| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hε_pos.le]
      _ ≤ (1 - 2 * ε) * |x - y| + ε * |x - y| :=
          add_le_add (mul_le_mul_of_nonneg_left h1 (by linarith))
            (mul_le_mul_of_nonneg_left h2 hε_pos.le)
      _ = (1 - ε) * |x - y| := by ring
      _ ≤ |x - y| := by nlinarith [abs_nonneg (x - y)]
  have hmeas_f : Measurable (Function.uncurry f_stoch) :=
    measurable_uncurry_of_continuous_of_measurable (fun z => (hdiff_z z).continuous)
      (fun _ => Measurable.of_discrete)
  have hmeas_g : Measurable (Function.uncurry fun x z => ∇ (fun u => f_stoch u z) x) :=
    measurable_uncurry_of_continuous_of_measurable (fun z => (hLip_z z).continuous)
      (fun _ => Measurable.of_discrete)
  have hmeas_g' : Measurable (Function.uncurry (pertHuberGrad δ ε)) := by
    have hEq : (Function.uncurry fun x z => ∇ (fun u => f_stoch u z) x) =
        Function.uncurry (pertHuberGrad δ ε) := by
      ext ⟨x, z⟩; exact gradient_pertHuber hδ0 ε z x
    rwa [← hEq]
  have hf0 : Integrable (fun z => f_stoch 1 z) uniformBoolMeasure := Integrable.of_finite
  have hg0 : MemLp (fun z => ∇ (fun u => f_stoch u z) 1) 2 uniformBoolMeasure :=
    MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable
      (max ‖∇ (fun u => f_stoch u true) 1‖ ‖∇ (fun u => f_stoch u false) 1‖)
      (Filter.Eventually.of_forall fun z => by cases z <;> simp)
  have hg0' : MemLp (fun z => pertHuberGrad δ ε 1 z) 2 uniformBoolMeasure := by
    have hEq : (fun z => ∇ (fun u => f_stoch u z) 1) = fun z => pertHuberGrad δ ε 1 z := by
      ext z; exact gradient_pertHuber hδ0 ε z 1
    rwa [← hEq]
  have hunbiased : ∀ x, ∫ z, pertHuberGrad δ ε x z ∂uniformBoolMeasure =
      (1 - 2 * ε) * huberGrad δ x + ε * huberGrad 1 x := by
    intro x
    rw [integral_uniformBool]
    simp only [pertHuberGrad, boolSign, ite_true, Bool.false_eq_true, ite_false, smul_eq_mul]
    ring
  -- Kernel-certified deterministic sum > 79200 and `|bx_τ^(0)| ≤ 1` for all `1 ≤ τ ≤ 775`
  obtain ⟨hbx0_le1, hsum_gt⟩ := detHuber_error_bound_cert
  -- Lower-bound `775² E‖ε_{775}‖²` using `lemma_unroll_error` and pointwise stability
  have hviolation :
      (3 * (775 : ℝ) * (2 * ε ^ 2 + 32 * ε ^ 2 * (1 : ℝ) ^ 2)) <
        (775 : ℝ) ^ 2 * ∫ S, ‖epsIter (pertHuberGrad δ ε)
            (fun x => (1 - 2 * ε) * huberGrad δ x + ε * huberGrad 1 x)
            0 Nat.one_pos (etaSched (1 / 2)) betaSched gammaSched (1 : ℝ) S 775 0‖ ^ 2
          ∂sampleMeasure 775 1 1 uniformBoolMeasure := by
    have hunr := lemma_unroll_error (T := 775) (M := 1) (K_avg := 1) (D := uniformBoolMeasure)
      Nat.one_pos hmeas_g' (fun z => by simpa [hgrad_z] using hLip_z z)
      (by simpa [hgrad_f] using hLipF) hg0' hunbiased 0 Nat.one_pos
      (etaSched (1 / 2)) gammaSched le_rfl (0 : Fin 1)
    have hls : lastSync 0 775 = 775 := lastSync_zero 775
    rw [hls] at hunr
    have hempty : Finset.Icc (775 + 1) 775 = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty, add_zero, Fin.sum_univ_one] at hunr
    simp only [Nat.cast_one, Nat.cast_ofNat, one_pow, inv_one, one_mul] at hunr
    rw [hunr]
    have hxi_term : ∀ τ ∈ Finset.Icc (1 : ℕ) 775,
        ε ^ 2 * (((τ : ℝ) * (detHuberRun δ (τ - 1)).2 -
            ((τ - 1 : ℕ) : ℝ) * (if τ = 1 then (0 : ℝ) else (detHuberRun δ (τ - 2)).2)) ^ 2 -
            (1 / 10 : ℝ)) ≤
          ∫ S, ‖xiIter (pertHuberGrad δ ε)
              (fun x => (1 - 2 * ε) * huberGrad δ x + ε * huberGrad 1 x) 0 Nat.one_pos
              (etaSched (1 / 2)) betaSched gammaSched (1 : ℝ) S τ 0‖ ^ 2
            ∂sampleMeasure 775 1 1 uniformBoolMeasure := by
      intro τ hτ
      have hτ1 := (Finset.mem_Icc.1 hτ).1
      have hτ775 := (Finset.mem_Icc.1 hτ).2
      have hsync : isSync 0 τ := isSync_zero τ
      set a₀ : ℝ := (τ : ℝ) * (detHuberRun δ (τ - 1)).2 -
        ((τ - 1 : ℕ) : ℝ) * (if τ = 1 then (0 : ℝ) else (detHuberRun δ (τ - 2)).2)
      have ha₀_bd : |a₀| ≤ 2 * (775 : ℝ) := by
        have h1 : |(detHuberRun δ (τ - 1)).2| ≤ 1 := hbx0_le1 (τ - 1) (by omega)
        have h2 : |(if τ = 1 then (0 : ℝ) else (detHuberRun δ (τ - 2)).2)| ≤ 1 := by
          split_ifs with h
          · simp
          · exact hbx0_le1 (τ - 2) (by omega)
        have hτR : (τ : ℝ) ≤ 775 := by exact_mod_cast hτ775
        have hτmR : ((τ - 1 : ℕ) : ℝ) ≤ 775 := by exact_mod_cast (by omega : τ - 1 ≤ 775)
        calc |a₀| ≤ |(τ : ℝ) * (detHuberRun δ (τ - 1)).2| +
              |((τ - 1 : ℕ) : ℝ) * (if τ = 1 then (0 : ℝ) else (detHuberRun δ (τ - 2)).2)| :=
            abs_sub _ _
          _ = (τ : ℝ) * |(detHuberRun δ (τ - 1)).2| +
              ((τ - 1 : ℕ) : ℝ) * |(if τ = 1 then (0 : ℝ) else (detHuberRun δ (τ - 2)).2)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) τ),
              abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (τ - 1))]
          _ ≤ 775 * 1 + 775 * 1 := by nlinarith
          _ = 2 * 775 := by ring
      have hpt : ∀ S : SampleSpace 775 1 1 Bool,
          ε ^ 2 * (a₀ ^ 2 - (1 / 10 : ℝ)) ≤
            ‖xiIter (pertHuberGrad δ ε)
              (fun x => (1 - 2 * ε) * huberGrad δ x + ε * huberGrad 1 x) 0 Nat.one_pos
              (etaSched (1 / 2)) betaSched gammaSched (1 : ℝ) S τ 0‖ ^ 2 := by
        intro S
        have hlt : τ - 1 < 775 := by omega
        set z : Bool := S ⟨τ - 1, hlt⟩ 0 0
        set bxCurr : ℝ := (localMixVRRun (pertHuberGrad δ ε) 0 Nat.one_pos (etaSched (1 / 2))
          betaSched gammaSched (1 : ℝ) S (τ - 1)).bx 0
        set bxPrev : ℝ := (localMixVRRun (pertHuberGrad δ ε) 0 Nat.one_pos (etaSched (1 / 2))
          betaSched gammaSched (1 : ℝ) S (τ - 1)).prevBx 0
        have heval : evalPoint (pertHuberGrad δ ε) 0 Nat.one_pos (etaSched (1 / 2)) betaSched
            gammaSched (1 : ℝ) S τ 0 = bxCurr := by
          rw [evalPoint_of_isSync _ _ _ _ _ _ _ _ hsync, bxAvg_eq_avg]
          simp only [Fin.sum_univ_one, Nat.cast_one, inv_one, one_smul, bxIter_eq_run, bxCurr]
        have hprev : prevBxIter (pertHuberGrad δ ε) 0 Nat.one_pos (etaSched (1 / 2)) betaSched
            gammaSched (1 : ℝ) S τ 0 = bxPrev := rfl
        have hv : vIter (pertHuberGrad δ ε)
            (fun x => (1 - 2 * ε) * huberGrad δ x + ε * huberGrad 1 x) 0 Nat.one_pos
            (etaSched (1 / 2)) betaSched gammaSched (1 : ℝ) S τ 0 =
            ε * boolSign z * huberGrad 1 bxCurr := by
          rw [vIter_of_isSync _ _ _ _ _ _ _ _ _ hτ1 hτ775 hsync]
          simp only [Fin.sum_univ_one, Nat.cast_one, inv_one, one_smul, heval, pertHuberGrad, z]
          ring
        have hvt : vTildeIter (pertHuberGrad δ ε)
            (fun x => (1 - 2 * ε) * huberGrad δ x + ε * huberGrad 1 x) 0 Nat.one_pos
            (etaSched (1 / 2)) betaSched gammaSched (1 : ℝ) S τ 0 =
            ε * boolSign z * huberGrad 1 bxPrev := by
          rw [vTildeIter_of_isSync _ _ _ _ _ _ _ _ _ hτ1 hτ775 hsync]
          simp only [Fin.sum_univ_one, Nat.cast_one, inv_one, one_smul, hprev, pertHuberGrad, z]
          ring
        set aε : ℝ := (τ : ℝ) * huberGrad 1 bxCurr - ((τ - 1 : ℕ) : ℝ) * huberGrad 1 bxPrev
        have hxi_sq :
            ‖xiIter (pertHuberGrad δ ε)
                (fun x => (1 - 2 * ε) * huberGrad δ x + ε * huberGrad 1 x) 0 Nat.one_pos
                (etaSched (1 / 2)) betaSched gammaSched (1 : ℝ) S τ 0‖ ^ 2 =
              ε ^ 2 * aε ^ 2 := by
          rw [xiIter_eq_sub, hv, hvt]
          simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs]
          have hfac : (τ : ℝ) * (ε * boolSign z * huberGrad 1 bxCurr) -
              ((τ - 1 : ℕ) : ℝ) * (ε * boolSign z * huberGrad 1 bxPrev) =
              ε * boolSign z * aε := by simp only [aε]; ring
          rw [hfac, mul_pow, mul_pow, boolSign_sq, mul_one]
        rw [hxi_sq]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg ε)
        have hdiff_curr : |huberGrad 1 bxCurr - (detHuberRun δ (τ - 1)).2| ≤ C * ε := by
          rw [← huberGrad_eq_self (hbx0_le1 (τ - 1) (by omega))]
          have hlip : |huberGrad 1 bxCurr - huberGrad 1 (detHuberRun δ (τ - 1)).2| ≤
              |bxCurr - (detHuberRun δ (τ - 1)).2| := by
            simpa [Real.dist_eq] using (lipschitzWith_huberGrad 1).dist_le_mul _ _
          exact hlip.trans (hC_unif (τ - 1) (by omega) ε hε_mem S)
        have hdiff_prev :
            |((τ - 1 : ℕ) : ℝ) * huberGrad 1 bxPrev -
              ((τ - 1 : ℕ) : ℝ) * (if τ = 1 then (0 : ℝ) else (detHuberRun δ (τ - 2)).2)| ≤
              (775 : ℝ) * (C * ε) := by
          by_cases hτ_eq1 : τ = 1
          · subst hτ_eq1
            simp only [Nat.sub_self, Nat.cast_zero, zero_mul, ite_true, sub_self, abs_zero]
            positivity
          · simp only [hτ_eq1, ite_false]
            have hprev_eq : bxPrev = (localMixVRRun (pertHuberGrad δ ε) 0 Nat.one_pos
                (etaSched (1 / 2)) betaSched gammaSched (1 : ℝ) S (τ - 2)).bx 0 := by
              have hτ2 : τ - 1 = (τ - 2) + 1 := by omega
              have hlt2 : τ - 2 < 775 := by omega
              have hsync2 : isSync 0 ((τ - 2) + 1) := isSync_zero _
              simp only [bxPrev, hτ2]
              rw [localMixVRRun_succ_of_lt _ _ _ _ _ _ _ _ hlt2,
                localMixVRStep_prevBx_of_isSync _ _ _ _ _ _ hsync2]
              simp only [Fin.sum_univ_one, Nat.cast_one, inv_one, one_smul]
            rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), hprev_eq,
              ← huberGrad_eq_self (hbx0_le1 (τ - 2) (by omega))]
            have hlip : |huberGrad 1 ((localMixVRRun (pertHuberGrad δ ε) 0 Nat.one_pos
                  (etaSched (1 / 2)) betaSched gammaSched (1 : ℝ) S (τ - 2)).bx 0) -
                huberGrad 1 (detHuberRun δ (τ - 2)).2| ≤ C * ε := by
              have h1 : |huberGrad 1 ((localMixVRRun (pertHuberGrad δ ε) 0 Nat.one_pos
                    (etaSched (1 / 2)) betaSched gammaSched (1 : ℝ) S (τ - 2)).bx 0) -
                  huberGrad 1 (detHuberRun δ (τ - 2)).2| ≤
                  |(localMixVRRun (pertHuberGrad δ ε) 0 Nat.one_pos (etaSched (1 / 2)) betaSched
                    gammaSched (1 : ℝ) S (τ - 2)).bx 0 - (detHuberRun δ (τ - 2)).2| := by
                simpa [Real.dist_eq] using (lipschitzWith_huberGrad 1).dist_le_mul _ _
              exact h1.trans (hC_unif (τ - 2) (by omega) ε hε_mem S)
            have hτmR : ((τ - 1 : ℕ) : ℝ) ≤ 775 := by exact_mod_cast (by omega : τ - 1 ≤ 775)
            exact mul_le_mul hτmR hlip (abs_nonneg _) (by norm_num)
        have ha_diff : |aε - a₀| ≤ 2 * (775 : ℝ) * (C * ε) := by
          have hre : aε - a₀ =
              (τ : ℝ) * (huberGrad 1 bxCurr - (detHuberRun δ (τ - 1)).2) -
                (((τ - 1 : ℕ) : ℝ) * huberGrad 1 bxPrev -
                  ((τ - 1 : ℕ) : ℝ) * (if τ = 1 then (0 : ℝ) else (detHuberRun δ (τ - 2)).2)) := by
            simp only [aε, a₀]; ring
          rw [hre]
          have hτR : (τ : ℝ) ≤ 775 := by exact_mod_cast hτ775
          have h1 : |(τ : ℝ) * (huberGrad 1 bxCurr - (detHuberRun δ (τ - 1)).2)| ≤
              775 * (C * ε) := by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            exact mul_le_mul hτR hdiff_curr (abs_nonneg _) (by norm_num)
          exact (abs_sub _ _).trans (by linarith)
        have hCε : C * ε ≤ 1 / (10 ^ 12 : ℝ) := by
          have := mul_le_mul_of_nonneg_left hε_le2 hCpos.le
          have hre : C * (1 / ((10 ^ 12 : ℝ) * C)) = 1 / (10 ^ 12 : ℝ) := by field_simp
          linarith
        have hdiff_tiny : |aε - a₀| ≤ 2 * 775 / (10 ^ 12 : ℝ) := by
          calc |aε - a₀| ≤ 2 * 775 * (C * ε) := ha_diff
            _ ≤ 2 * 775 * (1 / (10 ^ 12 : ℝ)) := by linarith
            _ = 2 * 775 / (10 ^ 12 : ℝ) := by ring
        have hsq_diff : a₀ ^ 2 - aε ^ 2 ≤ 2 * |a₀| * |aε - a₀| := by
          have h : aε ^ 2 = a₀ ^ 2 + 2 * a₀ * (aε - a₀) + (aε - a₀) ^ 2 := by ring
          have hprod : -(2 * |a₀| * |aε - a₀|) ≤ 2 * a₀ * (aε - a₀) := by
            have := neg_abs_le (2 * a₀ * (aε - a₀))
            rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at this
            linarith
          nlinarith [sq_nonneg (aε - a₀)]
        have h2a : 2 * |a₀| * |aε - a₀| ≤ 1 / 10 := by
          have h1 : 2 * |a₀| * |aε - a₀| ≤ 2 * (2 * 775) * (2 * 775 / (10 ^ 12 : ℝ)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left ha₀_bd (by norm_num)) hdiff_tiny
              (abs_nonneg _) (by norm_num)
          linarith [h1, show 2 * (2 * (775 : ℝ)) * (2 * 775 / (10 ^ 12 : ℝ)) ≤ 1 / 10 by norm_num]
        linarith
      have hq := memLp_iter_quantities (T := 775) (M := 1) (K_avg := 1) (D := uniformBoolMeasure)
        hmeas_g' (fun z => by simpa [hgrad_z] using hLip_z z) (by simpa [hgrad_f] using hLipF)
        hg0' 0 Nat.one_pos (etaSched (1 / 2)) betaSched gammaSched τ 0
      have hi_xi : Integrable (fun S =>
          ‖xiIter (pertHuberGrad δ ε)
              (fun x => (1 - 2 * ε) * huberGrad δ x + ε * huberGrad 1 x) 0 Nat.one_pos
            (etaSched (1 / 2)) betaSched gammaSched (1 : ℝ) S τ 0‖ ^ 2)
          (sampleMeasure 775 1 1 uniformBoolMeasure) :=
        hq.2.2.2.2.integrable_norm_pow (by norm_num)
      have hmono := integral_mono (integrable_const _) hi_xi hpt
      simpa [integral_const, probReal_univ] using hmono
    have hsum_bd := Finset.sum_le_sum hxi_term
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
      Nat.add_sub_cancel, nsmul_eq_mul] at hsum_bd
    have hdet_eq : ∑ τ ∈ Finset.Icc (1 : ℕ) 775,
        ((τ : ℝ) * (detHuberRun δ (τ - 1)).2 -
          ((τ - 1 : ℕ) : ℝ) * (if τ = 1 then (0 : ℝ) else (detHuberRun δ (τ - 2)).2)) ^ 2 =
        detHuberWeightedSum δ 774 := rfl
    rw [hdet_eq] at hsum_bd
    have hcoeff : 3 * (775 : ℝ) * (2 * ε ^ 2 + 32 * ε ^ 2 * (1 : ℝ) ^ 2) =
        ε ^ 2 * 79050 := by ring
    rw [hcoeff]
    have hlt : ε ^ 2 * 79050 < ε ^ 2 * (detHuberWeightedSum δ 774 - (775 : ℝ) * (1 / 10)) := by
      refine mul_lt_mul_of_pos_left ?_ (sq_pos_of_pos hε_pos)
      linarith
    exact lt_of_lt_of_le hlt hsum_bd
  -- Package the existential witness
  refine ⟨f_stoch, uniformBoolMeasure, isProbabilityMeasure_uniformBool, 1, 1, 0, ε, ε, 1 / 2,
    by norm_num, hε_pos, hε_pos, by norm_num, ?_, by norm_num, hmeas_f, hmeas_g, hdiff_z, ?_,
    hLip_z, hf0, hg0, ?_, ?_, ?_, ?_, ?_⟩
  · refine le_min (by norm_num) ?_
    rw [kLoc_half_one]
    simp only [Nat.cast_zero, mul_zero, zero_add, div_one]
    rw [le_div_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hε_le1
      (by positivity : 0 ≤ (1 / 2 : ℝ) * (8 * (775 : ℝ) * Real.sqrt (3 * (775 : ℝ))))
    have hre : (1 / 2 : ℝ) * (8 * (775 : ℝ) * Real.sqrt (3 * (775 : ℝ))) *
        (1 / (4 * (775 : ℝ) * Real.sqrt (3 * (775 : ℝ)))) = 1 := by
      have hsq : Real.sqrt (3 * (775 : ℝ)) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
      field_simp; ring
    have hre2 : (1 / 2 : ℝ) * (8 * ε * (775 : ℝ) * Real.sqrt (3 * (775 : ℝ))) =
        (1 / 2 : ℝ) * (8 * (775 : ℝ) * Real.sqrt (3 * (775 : ℝ))) * ε := by ring
    linarith only [h1, hre, hre2]
  · intro z
    exact convexOn_pertHuber hδ0 hε_pos.le hε_le_half z
  · rw [htr]
    exact ((convexOn_huberLoss hδ0).smul (by linarith)).add
      ((convexOn_huberLoss zero_le_one).smul hε_pos.le)
  · intro y
    rw [htr]
    exact add_le_add (mul_le_mul_of_nonneg_left (huberLoss_min hδ0 y) (by linarith))
      (mul_le_mul_of_nonneg_left (huberLoss_min zero_le_one y) hε_pos.le)
  · intro x
    rw [hgrad_f]
    simp_rw [hgrad_z]
    rw [integral_uniformBool]
    have hbd : ∀ z : Bool,
        ‖pertHuberGrad δ ε x z - ((1 - 2 * ε) * huberGrad δ x + ε * huberGrad 1 x)‖ ^ 2 ≤
          ε ^ 2 := by
      intro z
      have hre : pertHuberGrad δ ε x z - ((1 - 2 * ε) * huberGrad δ x + ε * huberGrad 1 x) =
          ε * boolSign z * huberGrad 1 x := by unfold pertHuberGrad; ring
      rw [hre, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow, boolSign_sq, mul_one]
      have h1 : huberGrad 1 x ^ 2 ≤ 1 := by
        have := pow_le_pow_left₀ (abs_nonneg _) (abs_huberGrad_le zero_le_one x) 2
        simpa [sq_abs] using this
      simpa [mul_one] using mul_le_mul_of_nonneg_left h1 (sq_nonneg ε)
    simp only [smul_eq_mul]
    linarith only [hbd true, hbd false]
  · intro x y
    rw [hgrad_f]
    simp_rw [hgrad_z]
    rw [integral_uniformBool]
    have hbd : ∀ z : Bool,
        ‖(pertHuberGrad δ ε x z - ((1 - 2 * ε) * huberGrad δ x + ε * huberGrad 1 x)) -
          (pertHuberGrad δ ε y z - ((1 - 2 * ε) * huberGrad δ y + ε * huberGrad 1 y))‖ ^ 2 ≤
          ε ^ 2 * ‖x - y‖ ^ 2 := by
      intro z
      have hre : (pertHuberGrad δ ε x z - ((1 - 2 * ε) * huberGrad δ x + ε * huberGrad 1 x)) -
          (pertHuberGrad δ ε y z - ((1 - 2 * ε) * huberGrad δ y + ε * huberGrad 1 y)) =
          ε * boolSign z * (huberGrad 1 x - huberGrad 1 y) := by unfold pertHuberGrad; ring
      rw [hre, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow, mul_pow, boolSign_sq,
        mul_one]
      have h1 : (huberGrad 1 x - huberGrad 1 y) ^ 2 ≤ (x - y) ^ 2 := by
        have hlip : |huberGrad 1 x - huberGrad 1 y| ≤ |x - y| := by
          simpa [Real.dist_eq] using (lipschitzWith_huberGrad 1).dist_le_mul x y
        have := pow_le_pow_left₀ (abs_nonneg _) hlip 2
        simpa [sq_abs] using this
      exact mul_le_mul_of_nonneg_left h1 (sq_nonneg ε)
    simp only [smul_eq_mul]
    linarith only [hbd true, hbd false]
  · have hgf : (fun x z => ∇ (fun u => f_stoch u z) x) = pertHuberGrad δ ε := by
      ext x z; exact gradient_pertHuber hδ0 ε z x
    rw [hgf, hgrad_f]
    have hgen : ∀ (kl ka : ℕ) (hka : 0 < ka), kl = 0 → ka = 1 →
        2 * (kl : ℝ) * (2 * ε ^ 2 + 32 * ε ^ 2 * ‖(1 : ℝ) - 0‖ ^ 2) +
            3 * (775 : ℝ) * (2 * ε ^ 2 + 32 * ε ^ 2 * ‖(1 : ℝ) - 0‖ ^ 2) / (1 : ℝ) <
          ((1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin 1, (775 : ℝ) ^ 2 *
            ∫ S, ‖epsIter (pertHuberGrad δ ε)
                (fun x => (1 - 2 * ε) * huberGrad δ x + ε * huberGrad 1 x)
                kl hka (etaSched (1 / 2)) betaSched gammaSched (1 : ℝ) S 775 i‖ ^ 2
              ∂sampleMeasure 775 1 ka uniformBoolMeasure := by
      rintro _ _ _ rfl rfl
      rw [Fin.sum_univ_one]
      simpa only [Nat.cast_zero, Nat.cast_one, inv_one, one_mul, mul_zero, zero_mul, zero_add,
        sub_zero, Real.norm_eq_abs, abs_one, div_one] using hviolation
    exact hgen _ _ _ kLoc_half_one kAvg_half_one

end CounterexampleErrorBound

/-! ### 3. Non-degenerate multi-worker witness (`E = ℝ²`, `M = 2`, `R = 2`, `K = 4`) -/

section NonvacuityWitness

/-- Canonical 2D Euclidean space `ℝ²` (`EuclideanSpace ℝ (Fin 2)`). -/
private abbrev Vec2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def e0 : Vec2 := EuclideanSpace.single 0 1
private noncomputable def e1 : Vec2 := EuclideanSpace.single 1 1

private theorem norm_e0 : ‖e0‖ = 1 := by simp [e0]
private theorem norm_e1 : ‖e1‖ = 1 := by simp [e1]
private theorem inner_e0_e1 : ⟪e0, e1⟫ = 0 := by
  simp [e0, e1, EuclideanSpace.inner_single_left]

private theorem norm_sq_lincomb_e0_e1 (a b : ℝ) :
    ‖a • e0 + b • e1‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, norm_e0, norm_e1, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, inner_e0_e1]
  ring

private theorem inner_sq_add_inner_sq_le_norm_sq (v : Vec2) :
    ⟪e0, v⟫ ^ 2 + ⟪e1, v⟫ ^ 2 ≤ ‖v‖ ^ 2 := by
  have h : 0 ≤ ‖v - (⟪e0, v⟫ • e0 + ⟪e1, v⟫ • e1)‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, norm_sq_lincomb_e0_e1, inner_add_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_comm v e0, real_inner_comm v e1] at h
  have hc0 : ⟪e0, v⟫ = ⟪v, e0⟫ := real_inner_comm v e0
  have hc1 : ⟪e1, v⟫ = ⟪v, e1⟫ := real_inner_comm v e1
  rw [← hc0, ← hc1] at h
  nlinarith

private theorem hasGradientAt_const_mul_vec {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {f' x : E} (c : ℝ)
    (hf : HasGradientAt f f' x) :
    HasGradientAt (fun u => c * f u) (c • f') x :=
  (by simpa using (hasDerivAt_const_mul_aux c (hasDerivAt_id (f x))) :
    HasDerivAt (fun t : ℝ => c * t) c (f x)).comp_hasGradientAt hf

private theorem hasGradientAt_add_vec {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f g : E → ℝ} {f' g' x : E}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun u => f u + g u) (f' + g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  exact (hasGradientAt_iff_hasFDerivAt.1 hf).add (hasGradientAt_iff_hasFDerivAt.1 hg)

/-- Non-degenerate 2D multi-worker stochastic convex objective:
`f(x; z) = (1/2) H₁(x₀) + (1/2) H₁(x₁) + (1/4) s(z) H₁(x₀)` on `ℝ² × Bool`. -/
private noncomputable def witnessObj (x : Vec2) (z : Bool) : ℝ :=
  (1 / 2) * huberLoss 1 ⟪e0, x⟫ + (1 / 2) * huberLoss 1 ⟪e1, x⟫ +
    (1 / 4) * boolSign z * huberLoss 1 ⟪e0, x⟫

private noncomputable def witnessGrad (x : Vec2) (z : Bool) : Vec2 :=
  ((1 / 2 + (1 / 4) * boolSign z) * huberGrad 1 ⟪e0, x⟫) • e0 +
    ((1 / 2) * huberGrad 1 ⟪e1, x⟫) • e1

private theorem hasGradientAt_witnessObj (z : Bool) (x : Vec2) :
    HasGradientAt (fun u => witnessObj u z) (witnessGrad x z) x := by
  have h0 : HasGradientAt (fun u : Vec2 => huberLoss 1 ⟪e0, u⟫) (huberGrad 1 ⟪e0, x⟫ • e0) x :=
    (hasDerivAt_huberLoss zero_le_one ⟪e0, x⟫).comp_hasGradientAt
      (TauCeti.hasGradientAt_inner_const_left e0 x)
  have h1 : HasGradientAt (fun u : Vec2 => huberLoss 1 ⟪e1, u⟫) (huberGrad 1 ⟪e1, x⟫ • e1) x :=
    (hasDerivAt_huberLoss zero_le_one ⟪e1, x⟫).comp_hasGradientAt
      (TauCeti.hasGradientAt_inner_const_left e1 x)
  have hsum := hasGradientAt_add_vec
    (hasGradientAt_add_vec (hasGradientAt_const_mul_vec (1 / 2) h0)
      (hasGradientAt_const_mul_vec (1 / 2) h1))
    (hasGradientAt_const_mul_vec ((1 / 4) * boolSign z) h0)
  have hgrad_eq :
      (1 / 2 : ℝ) • huberGrad 1 ⟪e0, x⟫ • e0 + (1 / 2 : ℝ) • huberGrad 1 ⟪e1, x⟫ • e1 +
        ((1 / 4) * boolSign z) • huberGrad 1 ⟪e0, x⟫ • e0 = witnessGrad x z := by
    simp only [witnessGrad, smul_smul, add_mul, add_smul]
    abel
  rwa [hgrad_eq] at hsum

private theorem gradient_witnessObj (z : Bool) (x : Vec2) :
    ∇ (fun u => witnessObj u z) x = witnessGrad x z :=
  (hasGradientAt_witnessObj z x).gradient

/-- **Unconditional non-degenerate multi-worker joint witness** for **Theorem 3.2**
(`theorem_final_explicit`, `theorem_final`) and all repaired lemmas: `E = ℝ²`, `M = 2` workers,
`R = 2` communication rounds, `K = 4` steps per round (`K_loc = 2`, `K_avg = 2`, `T = 6`),
`L = 1`, `σ = 1/4 > 0`, `σ_L = 1/4 > 0`, `x₀ = e₀`, `xStar = 0` (`D₁ = 1 > 0`). -/
theorem nonvacuity_witness_theorem_final :
    ∃ (f_stoch : EuclideanSpace ℝ (Fin 2) → Bool → ℝ) (D : Measure Bool)
      (_ : IsProbabilityMeasure D) (L : ℝ≥0) (x₀ xStar : EuclideanSpace ℝ (Fin 2)) (σ σ_L : ℝ),
      0 < (L : ℝ) ∧ 0 < σ ∧ 0 < σ_L ∧ 0 < ‖x₀ - xStar‖ ∧
      Measurable (Function.uncurry f_stoch) ∧
      Measurable (Function.uncurry fun x z => ∇ (fun u => f_stoch u z) x) ∧
      (∀ z, Differentiable ℝ (fun u => f_stoch u z)) ∧
      (∀ z, LipschitzWith L (fun x => ∇ (fun u => f_stoch u z) x)) ∧
      Integrable (fun z => f_stoch x₀ z) D ∧
      MemLp (fun z => ∇ (fun u => f_stoch u z) x₀) 2 D ∧
      ConvexOn ℝ Set.univ (trueRisk f_stoch D) ∧
      (∀ y, trueRisk f_stoch D xStar ≤ trueRisk f_stoch D y) ∧
      (∀ x, ∫ z, ‖∇ (fun u => f_stoch u z) x - ∇ (trueRisk f_stoch D) x‖ ^ 2 ∂D ≤ σ ^ 2) ∧
      (∀ x y, ∫ z, ‖(∇ (fun u => f_stoch u z) x - ∇ (trueRisk f_stoch D) x) -
          (∇ (fun u => f_stoch u z) y - ∇ (trueRisk f_stoch D) y)‖ ^ 2 ∂D ≤
        σ_L ^ 2 * ‖x - y‖ ^ 2) ∧
      (let K_loc := kLoc (1 / 2 : ℝ) 4
       let K_avg := kAvg (1 / 2 : ℝ) 4
       let T := 2 * (K_loc + 1)
       let D₁ := ‖x₀ - xStar‖
       let η := theoremFinalEta (L : ℝ) σ σ_L D₁ 2 2 4
       ∫ S, deltaGlobal (fun x z => ∇ (fun u => f_stoch u z) x) (trueRisk f_stoch D) xStar
             K_loc (kLoc_half_pos_kAvg (by norm_num : 1 ≤ 4)) (etaSched η) betaSched gammaSched
             x₀ S T
           ∂sampleMeasure T 2 K_avg D ≤
         64 * (L : ℝ) * D₁ ^ 2 / ((4 : ℝ) * (2 : ℝ)) +
           8 * D₁ * (σ + 4 * σ_L * D₁) *
             (5 / (Real.sqrt (4 : ℝ) * (2 : ℝ)) +
               6 / Real.sqrt ((2 : ℝ) * (4 : ℝ) * (2 : ℝ)))) := by
  let : IsProbabilityMeasure uniformBoolMeasure := isProbabilityMeasure_uniformBool
  have htr : trueRisk witnessObj uniformBoolMeasure =
      fun x => (1 / 2) * huberLoss 1 ⟪e0, x⟫ + (1 / 2) * huberLoss 1 ⟪e1, x⟫ := by
    ext x
    rw [trueRisk_def, integral_uniformBool]
    simp only [witnessObj, boolSign, ite_true, Bool.false_eq_true, ite_false, smul_eq_mul]
    ring
  have hgrad_f : ∇ (trueRisk witnessObj uniformBoolMeasure) =
      fun x => ((1 / 2) * huberGrad 1 ⟪e0, x⟫) • e0 + ((1 / 2) * huberGrad 1 ⟪e1, x⟫) • e1 := by
    rw [htr]; funext x
    have h0 : HasGradientAt (fun u : Vec2 => huberLoss 1 ⟪e0, u⟫) (huberGrad 1 ⟪e0, x⟫ • e0) x :=
      (hasDerivAt_huberLoss zero_le_one ⟪e0, x⟫).comp_hasGradientAt
        (TauCeti.hasGradientAt_inner_const_left e0 x)
    have h1 : HasGradientAt (fun u : Vec2 => huberLoss 1 ⟪e1, u⟫) (huberGrad 1 ⟪e1, x⟫ • e1) x :=
      (hasDerivAt_huberLoss zero_le_one ⟪e1, x⟫).comp_hasGradientAt
        (TauCeti.hasGradientAt_inner_const_left e1 x)
    have hsum := hasGradientAt_add_vec
      (hasGradientAt_const_mul_vec (1 / 2) h0)
      (hasGradientAt_const_mul_vec (1 / 2) h1)
    have heq := hsum.gradient
    simp only [smul_smul] at heq
    exact heq
  have hdiff_z : ∀ z, Differentiable ℝ (fun u => witnessObj u z) :=
    fun z x => (hasGradientAt_witnessObj z x).differentiableAt
  have hLip_z : ∀ z, LipschitzWith 1 (fun x => ∇ (fun u => witnessObj u z) x) := by
    intro z
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, gradient_witnessObj]
    have hsub : witnessGrad x z - witnessGrad y z =
        ((1 / 2 + (1 / 4) * boolSign z) * (huberGrad 1 ⟪e0, x⟫ - huberGrad 1 ⟪e0, y⟫)) • e0 +
          ((1 / 2) * (huberGrad 1 ⟪e1, x⟫ - huberGrad 1 ⟪e1, y⟫)) • e1 := by
      simp only [witnessGrad, mul_sub, sub_smul]; abel
    have hsq : ‖witnessGrad x z - witnessGrad y z‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      rw [hsub, norm_sq_lincomb_e0_e1]
      have h0 : (huberGrad 1 ⟪e0, x⟫ - huberGrad 1 ⟪e0, y⟫) ^ 2 ≤ ⟪e0, x - y⟫ ^ 2 := by
        have hlip : |huberGrad 1 ⟪e0, x⟫ - huberGrad 1 ⟪e0, y⟫| ≤ |⟪e0, x⟫ - ⟪e0, y⟫| := by
          simpa [Real.dist_eq] using (lipschitzWith_huberGrad 1).dist_le_mul _ _
        rw [← inner_sub_right] at hlip
        have := pow_le_pow_left₀ (abs_nonneg _) hlip 2
        simpa [sq_abs] using this
      have h1 : (huberGrad 1 ⟪e1, x⟫ - huberGrad 1 ⟪e1, y⟫) ^ 2 ≤ ⟪e1, x - y⟫ ^ 2 := by
        have hlip : |huberGrad 1 ⟪e1, x⟫ - huberGrad 1 ⟪e1, y⟫| ≤ |⟪e1, x⟫ - ⟪e1, y⟫| := by
          simpa [Real.dist_eq] using (lipschitzWith_huberGrad 1).dist_le_mul _ _
        rw [← inner_sub_right] at hlip
        have := pow_le_pow_left₀ (abs_nonneg _) hlip 2
        simpa [sq_abs] using this
      have hc0 : (1 / 2 + (1 / 4) * boolSign z) ^ 2 ≤ 1 := by
        cases z <;> simp [boolSign] <;> norm_num
      have hxy := inner_sq_add_inner_sq_le_norm_sq (x - y)
      rw [mul_pow, mul_pow]
      nlinarith [sq_nonneg (huberGrad 1 ⟪e0, x⟫ - huberGrad 1 ⟪e0, y⟫),
        sq_nonneg (huberGrad 1 ⟪e1, x⟫ - huberGrad 1 ⟪e1, y⟫)]
    nlinarith [norm_nonneg (witnessGrad x z - witnessGrad y z), norm_nonneg (x - y)]
  have hmeas_f : Measurable (Function.uncurry witnessObj) :=
    measurable_uncurry_of_continuous_of_measurable (fun z => (hdiff_z z).continuous)
      (fun _ => Measurable.of_discrete)
  have hmeas_g : Measurable (Function.uncurry fun x z => ∇ (fun u => witnessObj u z) x) :=
    measurable_uncurry_of_continuous_of_measurable (fun z => (hLip_z z).continuous)
      (fun _ => Measurable.of_discrete)
  have hf0 : Integrable (fun z => witnessObj e0 z) uniformBoolMeasure := Integrable.of_finite
  have hg0 : MemLp (fun z => ∇ (fun u => witnessObj u z) e0) 2 uniformBoolMeasure :=
    MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable
      (max ‖∇ (fun u => witnessObj u true) e0‖ ‖∇ (fun u => witnessObj u false) e0‖)
      (Filter.Eventually.of_forall fun z => by cases z <;> simp)
  have hconv : ConvexOn ℝ Set.univ (trueRisk witnessObj uniformBoolMeasure) := by
    rw [htr]
    have hcomp : ∀ v : Vec2, ConvexOn ℝ Set.univ (fun x : Vec2 => huberLoss 1 ⟪v, x⟫) := by
      intro v
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
      dsimp only
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      exact (convexOn_huberLoss zero_le_one).2 trivial trivial ha hb hab
    exact ((hcomp e0).smul (by norm_num)).add ((hcomp e1).smul (by norm_num))
  have hmin : ∀ y, trueRisk witnessObj uniformBoolMeasure 0 ≤
      trueRisk witnessObj uniformBoolMeasure y := by
    intro y
    rw [htr]
    simp only [inner_zero_right]
    linarith [huberLoss_min zero_le_one ⟪e0, y⟫, huberLoss_min zero_le_one ⟪e1, y⟫]
  have hvar : ∀ x, ∫ z, ‖∇ (fun u => witnessObj u z) x -
      ∇ (trueRisk witnessObj uniformBoolMeasure) x‖ ^ 2 ∂uniformBoolMeasure ≤ (1 / 4 : ℝ) ^ 2 := by
    intro x
    rw [hgrad_f, integral_uniformBool]
    have hbd : ∀ z : Bool, ‖∇ (fun u => witnessObj u z) x -
        (((1 / 2) * huberGrad 1 ⟪e0, x⟫) • e0 + ((1 / 2) * huberGrad 1 ⟪e1, x⟫) • e1)‖ ^ 2 ≤
        (1 / 4 : ℝ) ^ 2 := by
      intro z
      rw [gradient_witnessObj]
      have hre : witnessGrad x z -
          (((1 / 2) * huberGrad 1 ⟪e0, x⟫) • e0 + ((1 / 2) * huberGrad 1 ⟪e1, x⟫) • e1) =
          ((1 / 4) * boolSign z * huberGrad 1 ⟪e0, x⟫) • e0 := by
        simp only [witnessGrad, add_smul, add_mul]; abel
      rw [hre, norm_smul, norm_e0, mul_one, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow,
        boolSign_sq, mul_one]
      have h1 : huberGrad 1 ⟪e0, x⟫ ^ 2 ≤ 1 := by
        have := pow_le_pow_left₀ (abs_nonneg _) (abs_huberGrad_le zero_le_one ⟪e0, x⟫) 2
        simpa [sq_abs] using this
      simpa [mul_one] using mul_le_mul_of_nonneg_left h1 (sq_nonneg (1 / 4 : ℝ))
    simp only [smul_eq_mul]
    linarith only [hbd true, hbd false]
  have hsigL : ∀ x y, ∫ z, ‖(∇ (fun u => witnessObj u z) x -
        ∇ (trueRisk witnessObj uniformBoolMeasure) x) -
      (∇ (fun u => witnessObj u z) y -
        ∇ (trueRisk witnessObj uniformBoolMeasure) y)‖ ^ 2 ∂uniformBoolMeasure ≤
      (1 / 4 : ℝ) ^ 2 * ‖x - y‖ ^ 2 := by
    intro x y
    rw [hgrad_f, integral_uniformBool]
    have hbd : ∀ z : Bool,
        ‖(∇ (fun u => witnessObj u z) x -
            (((1 / 2) * huberGrad 1 ⟪e0, x⟫) • e0 + ((1 / 2) * huberGrad 1 ⟪e1, x⟫) • e1)) -
          (∇ (fun u => witnessObj u z) y -
            (((1 / 2) * huberGrad 1 ⟪e0, y⟫) • e0 + ((1 / 2) * huberGrad 1 ⟪e1, y⟫) • e1))‖ ^ 2 ≤
          (1 / 4 : ℝ) ^ 2 * ‖x - y‖ ^ 2 := by
      intro z
      rw [gradient_witnessObj, gradient_witnessObj]
      have hre : (witnessGrad x z -
            (((1 / 2) * huberGrad 1 ⟪e0, x⟫) • e0 + ((1 / 2) * huberGrad 1 ⟪e1, x⟫) • e1)) -
          (witnessGrad y z -
            (((1 / 2) * huberGrad 1 ⟪e0, y⟫) • e0 + ((1 / 2) * huberGrad 1 ⟪e1, y⟫) • e1)) =
          ((1 / 4) * boolSign z * (huberGrad 1 ⟪e0, x⟫ - huberGrad 1 ⟪e0, y⟫)) • e0 := by
        simp only [witnessGrad, add_smul, sub_smul, add_mul, mul_sub]; abel
      rw [hre, norm_smul, norm_e0, mul_one, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow,
        boolSign_sq, mul_one]
      have h1 : (huberGrad 1 ⟪e0, x⟫ - huberGrad 1 ⟪e0, y⟫) ^ 2 ≤ ‖x - y‖ ^ 2 := by
        have hlip : |huberGrad 1 ⟪e0, x⟫ - huberGrad 1 ⟪e0, y⟫| ≤ |⟪e0, x - y⟫| := by
          rw [inner_sub_right]
          simpa [Real.dist_eq] using (lipschitzWith_huberGrad 1).dist_le_mul _ _
        have hcs : |⟪e0, x - y⟫| ≤ ‖x - y‖ := by
          calc |⟪e0, x - y⟫| ≤ ‖e0‖ * ‖x - y‖ := abs_real_inner_le_norm e0 (x - y)
            _ = ‖x - y‖ := by rw [norm_e0, one_mul]
        have := pow_le_pow_left₀ (abs_nonneg _) (hlip.trans hcs) 2
        simpa [sq_abs] using this
      exact mul_le_mul_of_nonneg_left h1 (sq_nonneg (1 / 4 : ℝ))
    simp only [smul_eq_mul]
    linarith only [hbd true, hbd false]
  have hmain := theorem_final_explicit (M := 2) (R := 2) (K := 4) (by norm_num) (by norm_num)
    (by norm_num) (D := uniformBoolMeasure) (f_stoch := witnessObj) (L := 1) (x₀ := e0)
    (xStar := 0) (σ := 1 / 4) (σ_L := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
    hmeas_f hmeas_g hdiff_z hLip_z hf0 hg0 hconv hmin hvar hsigL
  refine ⟨witnessObj, uniformBoolMeasure, isProbabilityMeasure_uniformBool, 1, e0, 0, 1 / 4, 1 / 4,
    by norm_num, by norm_num, by norm_num, ?_, hmeas_f, hmeas_g, hdiff_z, hLip_z, hf0, hg0,
    hconv, hmin, hvar, hsigL, hmain⟩
  rw [sub_zero, norm_e0]
  norm_num

end NonvacuityWitness

end Papers.arxiv_2606_01128
