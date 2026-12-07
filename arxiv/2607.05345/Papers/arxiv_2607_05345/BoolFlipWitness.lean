module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Pedrotti, Justin Salez, "The
   local product condition implies cutoff", arXiv:2607.05345, https://arxiv.org/abs/2607.05345.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05345.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Symmetric Two-State Continuous-Time Flip Semigroup Witness (`arXiv:2607.05345v2`)

Concrete non-degenerate continuous-time two-state flip semigroup on `Bool` witnessing
`Papers.arxiv_2607_05345.IsGeneratorAlgebra` with sharp Poincaré constant $2$, Bakry–Émery
curvature $2$, and initial sub-commutation constant $\psi(0) = 1$, for Francesco Pedrotti and
Justin Salez, *The local product condition implies cutoff* (`arXiv:2607.05345v2`).

## Main declarations

* `Papers.arxiv_2607_05345.boolFlipSemigroup`,
  `Papers.arxiv_2607_05345.boolFlipGenerator`,
  `Papers.arxiv_2607_05345.boolUniformMeasure`: symmetric continuous-time flip semigroup on
  `Bool`, its generator $(L f)(b) = f(\neg b) - f(b)$, and the uniform Bernoulli invariant law.
* `Papers.arxiv_2607_05345.isGeneratorAlgebra_boolFlipSemigroup`,
  `Papers.arxiv_2607_05345.bakryEmeryCurvature_boolFlipGenerator`,
  `Papers.arxiv_2607_05345.subCommConst_zero_boolFlipSemigroup`,
  `Papers.arxiv_2607_05345.poincareConst_boolFlipGenerator`: non-degenerate inhabitation of
  `IsGeneratorAlgebra` and sharp computation of $\kappa = 2$, $\psi(0) = 1$, and $\gamma = 2$.

## Source correspondence

In `main.tex` (`arXiv:2607.05345v2`):
* Section 1 standing assumptions (lines 90–95) and Section 2 definitions (Eq. (3),
  lines 179, 253, 275, 283): non-degenerate finite-state
  realization of `IsGeneratorAlgebra`, `poincareConst`, `subCommConst`, `HasCurvatureBound`, and
  `bakryEmeryCurvature`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology ProbabilityTheory

namespace Papers.arxiv_2607_05345

section BoolFlipSemigroupWitness

/-- Symmetric continuous-time flip semigroup on `Bool`, sending $b$ to $\neg b$ with probability
$\frac{1}{2}(1 - e^{-2 \max(t, 0)})$ and keeping $b$ unchanged with complementary probability. -/
noncomputable def boolFlipSemigroup (t : ℝ) : Kernel Bool Bool :=
  boolFlipKernel ((1 - Real.exp (-2 * max t 0)) / 2)
lemma boolFlipSemigroup_def (t : ℝ) :
    boolFlipSemigroup t = boolFlipKernel ((1 - Real.exp (-2 * max t 0)) / 2) := by rfl
@[simp, grind =] lemma boolFlipSemigroup_apply (t : ℝ) (b : Bool) :
    boolFlipSemigroup t b = boolFlipKernel ((1 - Real.exp (-2 * max t 0)) / 2) b := by rfl

private lemma boolFlipRate_bounds (t : ℝ) :
    0 ≤ (1 - Real.exp (-2 * max t 0)) / 2 ∧ (1 - Real.exp (-2 * max t 0)) / 2 ≤ 1 := by
  have hexp_le : Real.exp (-2 * max t 0) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [le_max_right t 0])
  have hexp_pos : 0 < Real.exp (-2 * max t 0) := Real.exp_pos _
  exact ⟨by linarith, by linarith⟩

/-- Uniform Bernoulli probability measure $\frac{1}{2}\delta_{\mathrm{false}} +
\frac{1}{2}\delta_{\mathrm{true}}$ on `Bool`. -/
noncomputable def boolUniformMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true
lemma boolUniformMeasure_def :
    boolUniformMeasure =
      (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true := by rfl

/-- `boolUniformMeasure` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureBoolUniformMeasure :
    IsProbabilityMeasure boolUniformMeasure where
  measure_univ := by
    rw [boolUniformMeasure_def, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
    simp only [indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.add_halves 1

/-- Continuous-time flip generator $(L f)(b) = f(\neg b) - f(b)$ on `Bool`. -/
def boolFlipGenerator (f : Bool → ℝ) (b : Bool) : ℝ := f (!b) - f b
lemma boolFlipGenerator_def (f : Bool → ℝ) :
    boolFlipGenerator f = fun b ↦ f (!b) - f b := by rfl
@[simp, grind =] lemma boolFlipGenerator_apply (f : Bool → ℝ) (b : Bool) :
    boolFlipGenerator f b = f (!b) - f b := by rfl

/-- `boolFlipSemigroup` is a continuous-time Markov semigroup on `Bool`. -/
theorem isMarkovSemigroup_boolFlipSemigroup : IsMarkovSemigroup boolFlipSemigroup := by
  refine ⟨fun t _ ↦ isMarkovKernel_boolFlipKernel (boolFlipRate_bounds t).1
    (boolFlipRate_bounds t).2, ?_, fun s hs t ht ↦ ?_⟩
  · ext b E _
    rw [boolFlipSemigroup_apply, max_self, mul_zero, Real.exp_zero, sub_self, zero_div,
      boolFlipKernel_zero, Kernel.id_apply]
  · ext b E hE
    rw [Kernel.comp_apply, Measure.bind_apply hE (boolFlipSemigroup t).aemeasurable]
    simp only [boolFlipSemigroup_apply, max_eq_left hs, max_eq_left ht,
      max_eq_left (add_nonneg hs ht)]
    set p : ℝ := (1 - Real.exp (-2 * s)) / 2
    set q : ℝ := (1 - Real.exp (-2 * t)) / 2
    set r : ℝ := (1 - Real.exp (-2 * (s + t))) / 2
    have hp0 : 0 ≤ p := by dsimp [p]; linarith [Real.exp_le_one_iff.mpr (by linarith : -2 * s ≤ 0)]
    have hp1 : p ≤ 1 := by dsimp [p]; linarith [Real.exp_pos (-2 * s)]
    have hq0 : 0 ≤ q := by dsimp [q]; linarith [Real.exp_le_one_iff.mpr (by linarith : -2 * t ≤ 0)]
    have hq1 : q ≤ 1 := by dsimp [q]; linarith [Real.exp_pos (-2 * t)]
    rw [boolFlipKernel_apply p b, lintegral_add_measure, lintegral_smul_measure,
      lintegral_smul_measure, lintegral_dirac' _ Measurable.of_discrete,
      lintegral_dirac' _ Measurable.of_discrete, boolFlipKernel_apply q b,
      boolFlipKernel_apply q (!b), Bool.not_not, boolFlipKernel_apply r b]
    simp only [add_apply, smul_apply, smul_eq_mul]
    have hexp : Real.exp (-2 * (s + t)) = Real.exp (-2 * s) * Real.exp (-2 * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have hstay : (1 - p) * (1 - q) + p * q = 1 - r := by dsimp only [p, q, r]; rw [hexp]; ring
    have hflip : (1 - p) * q + p * (1 - q) = r := by dsimp only [p, q, r]; rw [hexp]; ring
    have hc1 : ENNReal.ofReal (1 - p) * (ENNReal.ofReal (1 - q) * Measure.dirac b E +
          ENNReal.ofReal q * Measure.dirac (!b) E) +
        ENNReal.ofReal p * (ENNReal.ofReal (1 - q) * Measure.dirac (!b) E +
          ENNReal.ofReal q * Measure.dirac b E) =
        (ENNReal.ofReal (1 - p) * ENNReal.ofReal (1 - q) +
          ENNReal.ofReal p * ENNReal.ofReal q) * Measure.dirac b E +
        (ENNReal.ofReal (1 - p) * ENNReal.ofReal q +
          ENNReal.ofReal p * ENNReal.ofReal (1 - q)) * Measure.dirac (!b) E := by ring
    rw [hc1, ← ENNReal.ofReal_mul (sub_nonneg.mpr hp1), ← ENNReal.ofReal_mul hp0,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr hp1), ← ENNReal.ofReal_mul hp0,
      ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hp1) (sub_nonneg.mpr hq1))
        (mul_nonneg hp0 hq0),
      ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hp1) hq0)
        (mul_nonneg hp0 (sub_nonneg.mpr hq1)),
      hstay, hflip]

/-- `boolUniformMeasure` is invariant under `boolFlipSemigroup t` for every $t \in \mathbb{R}$. -/
theorem invariant_boolFlipSemigroup_boolUniformMeasure (t : ℝ) :
    (boolFlipSemigroup t).Invariant boolUniformMeasure := by
  ext E hE
  rw [Measure.bind_apply hE (boolFlipSemigroup t).aemeasurable, boolUniformMeasure_def,
    lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ Measurable.of_discrete, lintegral_dirac' _ Measurable.of_discrete,
    boolFlipSemigroup_apply, boolFlipSemigroup_apply, boolFlipKernel_apply, boolFlipKernel_apply]
  have hp := boolFlipRate_bounds t
  set p : ℝ := (1 - Real.exp (-2 * max t 0)) / 2
  simp only [Bool.not_false, Bool.not_true, add_apply, smul_apply, smul_eq_mul]
  have h1p : ENNReal.ofReal (1 - p) + ENNReal.ofReal p = 1 := by
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp.2) hp.1, sub_add_cancel, ENNReal.ofReal_one]
  calc (1 / 2 : ℝ≥0∞) * (ENNReal.ofReal (1 - p) * Measure.dirac false E +
          ENNReal.ofReal p * Measure.dirac true E) +
        (1 / 2 : ℝ≥0∞) * (ENNReal.ofReal (1 - p) * Measure.dirac true E +
          ENNReal.ofReal p * Measure.dirac false E)
      = (1 / 2 : ℝ≥0∞) * ((ENNReal.ofReal (1 - p) + ENNReal.ofReal p) * Measure.dirac false E) +
          (1 / 2 : ℝ≥0∞) * ((ENNReal.ofReal p + ENNReal.ofReal (1 - p)) *
            Measure.dirac true E) := by ring
    _ = (1 / 2 : ℝ≥0∞) * Measure.dirac false E + (1 / 2 : ℝ≥0∞) * Measure.dirac true E := by
        rw [add_comm (ENNReal.ofReal p), h1p, one_mul, one_mul]

/-- Concrete non-degenerate `IsGeneratorAlgebra` witness on `Bool` given by `boolFlipSemigroup`,
`boolFlipGenerator`, `boolUniformMeasure`, and the full observable algebra `⊤`. -/
theorem isGeneratorAlgebra_boolFlipSemigroup :
    IsGeneratorAlgebra boolFlipSemigroup boolFlipGenerator boolUniformMeasure ⊤ := by
  have hmemLp_bool : ∀ u : Bool → ℝ, MemLp u ⊤ boolUniformMeasure := fun u ↦ by
    obtain ⟨M, hM⟩ := (isBoundedMeasurable_of_bool u).exists_abs_le
    exact memLp_top_of_bound Measurable.of_discrete.aestronglyMeasurable M
      (Eventually.of_forall fun b ↦ (Real.norm_eq_abs _).trans_le (hM b))
  rw [isGeneratorAlgebra_iff]
  refine ⟨isMarkovSemigroup_boolFlipSemigroup, inferInstance,
    fun t _ ↦ invariant_boolFlipSemigroup_boolUniformMeasure t,
    fun f _ ↦ ⟨Measurable.of_discrete, hmemLp_bool f⟩,
    fun f _ ↦ ⟨Measurable.of_discrete, (hmemLp_bool (boolFlipGenerator f)).mono_exponent le_top,
      ?_⟩,
    fun _ _ _ _ ↦ Algebra.mem_top,
    fun g _ ε hε ↦ ⟨g, Algebra.mem_top, by simp [ENNReal.ofReal_pos.mpr hε]⟩⟩
  let φ : ℝ → ℝ := fun t ↦ (1 - Real.exp (-2 * t)) / (2 * t) - 1
  have hφ_tend : Tendsto φ (𝓝[>] 0) (𝓝 0) := by
    have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (-2 * t)) (-2) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ -2 * t) (-2) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-2 : ℝ)
      simpa using hlin.exp
    have hrew_tend : Tendsto (fun t : ℝ ↦ (-1 / 2 : ℝ) * (t⁻¹ • (Real.exp (-2 * t) - 1)) - 1)
        (𝓝[>] 0) (𝓝 ((-1 / 2 : ℝ) * (-2) - 1)) := by
      refine (Tendsto.const_mul (-1 / 2 : ℝ) ?_).sub tendsto_const_nhds
      simpa only [zero_add, mul_zero, Real.exp_zero] using hd.tendsto_slope_zero_right
    have hnum : (-1 / 2 : ℝ) * (-2) - 1 = 0 := by norm_num
    rw [hnum] at hrew_tend
    refine hrew_tend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    dsimp only [φ, smul_eq_mul]; field_simp [ht.ne']; ring
  have hL2 : MemLp (boolFlipGenerator f) 2 boolUniformMeasure :=
    (hmemLp_bool (boolFlipGenerator f)).mono_exponent le_top
  have hnorm_tend : Tendsto
      (fun t : ℝ ↦ ENNReal.ofReal |φ t| * eLpNorm (boolFlipGenerator f) 2 boolUniformMeasure)
      (𝓝[>] 0) (𝓝 0) := by
    have hc : Tendsto (fun t ↦ ENNReal.ofReal |φ t|) (𝓝[>] 0) (𝓝 0) := by
      have h0 : ENNReal.ofReal |(0 : ℝ)| = 0 := by simp
      exact h0 ▸ ((ENNReal.continuous_ofReal.comp continuous_abs).continuousAt.tendsto.comp
        hφ_tend)
    have hm := ENNReal.Tendsto.mul_const hc (Or.inr hL2.eLpNorm_lt_top.ne)
    rwa [zero_mul] at hm
  refine hnorm_tend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hp := boolFlipRate_bounds t
  have hfn : (fun b : Bool ↦ t⁻¹ * (markovStepOp (boolFlipSemigroup t) f b - f b) -
      boolFlipGenerator f b) = φ t • boolFlipGenerator f := by
    ext b
    rw [boolFlipSemigroup_def, markovStepOp_boolFlipKernel hp.1 hp.2, max_eq_left ht.le,
      Pi.smul_apply, smul_eq_mul, boolFlipGenerator_apply]
    dsimp only [φ]; field_simp [ht.ne']; ring
  rw [hfn, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs]

/-- Closed-form diagonal carré du champ of `boolFlipGenerator`:
$\Gamma f(b) = \frac{1}{2}(f(\neg b) - f(b))^2$. -/
lemma carreDuChamp_boolFlipGenerator (f : Bool → ℝ) (b : Bool) :
    carreDuChamp boolFlipGenerator f b = (1 / 2 : ℝ) * (f (!b) - f b) ^ 2 := by
  rw [carreDuChamp_apply, boolFlipGenerator_apply, boolFlipGenerator_apply,
    Pi.pow_apply, Pi.pow_apply]; ring
/-- Closed-form iterated carré du champ $\Gamma_2 f(b) = 2\,\Gamma f(b)$. -/
lemma iterCarreDuChamp_boolFlipGenerator (f : Bool → ℝ) (b : Bool) :
    iterCarreDuChamp boolFlipGenerator f b = 2 * carreDuChamp boolFlipGenerator f b := by
  cases b <;>
    simp only [iterCarreDuChamp_apply, carreDuChamp_apply, bilinearCarreDuChamp_apply,
      boolFlipGenerator_apply, Pi.pow_apply, Pi.mul_apply, Bool.not_false, Bool.not_true] <;> ring
/-- Non-degeneracy witness: `boolFlipGenerator` has non-zero carré du champ. -/
theorem exists_not_carreDuChamp_boolFlipGenerator_ae_zero :
    ∃ f ∈ (⊤ : Subalgebra ℝ (Bool → ℝ)),
      ¬ (carreDuChamp boolFlipGenerator f =ᵐ[boolUniformMeasure] 0) := by
  refine ⟨fun b ↦ if b then 1 else 0, Algebra.mem_top, fun hae ↦ ?_⟩
  obtain ⟨S, hS_mem, hS_eq⟩ := eventuallyEq_iff_exists_mem.mp hae
  rw [mem_ae_iff] at hS_mem
  have hfalse : false ∈ S := by
    by_contra hfS
    have hle : boolUniformMeasure {false} ≤ boolUniformMeasure Sᶜ :=
      measure_mono (singleton_subset_iff.mpr hfS)
    rw [hS_mem, boolUniformMeasure_def] at hle; simp at hle
  have hval := hS_eq hfalse
  rw [carreDuChamp_boolFlipGenerator] at hval; norm_num at hval
/-- Sharp Bakry–Émery curvature $\kappa = 2$ for `boolFlipGenerator`. -/
theorem bakryEmeryCurvature_boolFlipGenerator :
    bakryEmeryCurvature boolFlipGenerator boolUniformMeasure ⊤ = ((2 : ℝ) : EReal) := by
  refine le_antisymm (bakryEmeryCurvature_le_iff.mpr fun κ hκ ↦ ?_)
    (coe_le_bakryEmeryCurvature (hasCurvatureBound_iff.mpr fun f _ ↦
      Eventually.of_forall fun b ↦ ?_))
  · let f : Bool → ℝ := fun b ↦ if b then 1 else 0
    have hae := hasCurvatureBound_iff.mp hκ f Algebra.mem_top
    rw [Filter.Eventually, mem_ae_iff] at hae
    have hfalse : κ * carreDuChamp boolFlipGenerator f false ≤
        iterCarreDuChamp boolFlipGenerator f false := by
      by_contra hnot
      have hle : boolUniformMeasure {false} ≤
          boolUniformMeasure {x | κ * carreDuChamp boolFlipGenerator f x ≤
            iterCarreDuChamp boolFlipGenerator f x}ᶜ :=
        measure_mono (singleton_subset_iff.mpr hnot)
      rw [hae, boolUniformMeasure_def] at hle; simp at hle
    rw [iterCarreDuChamp_boolFlipGenerator, carreDuChamp_boolFlipGenerator] at hfalse
    exact EReal.coe_le_coe_iff.mpr (by norm_num [f] at hfalse; linarith)
  · rw [iterCarreDuChamp_boolFlipGenerator]
/-- Sharp initial sub-commutation constant $\psi(0) = 1$ for `boolFlipSemigroup`. -/
theorem subCommConst_zero_boolFlipSemigroup :
    subCommConst boolFlipSemigroup boolFlipGenerator boolUniformMeasure ⊤ 0 = 1 :=
  subCommConst_zero_eq_one isGeneratorAlgebra_boolFlipSemigroup
    exists_not_carreDuChamp_boolFlipGenerator_ae_zero
/-- Sharp Poincaré constant $\gamma = 2$ for `boolFlipGenerator` under `boolUniformMeasure`. -/
theorem poincareConst_boolFlipGenerator :
    poincareConst boolFlipGenerator ⊤ boolUniformMeasure = 2 := by
  have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [one_div, one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
  have hev : ∀ f : Bool → ℝ,
      evariance f boolUniformMeasure = ENNReal.ofReal ((1 / 4 : ℝ) * (f true - f false) ^ 2) := by
    intro f
    have hmean : boolUniformMeasure[f] = (1 / 2 : ℝ) * (f false + f true) := by
      have hf1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
        (integrable_dirac (a := false) (by simp [eNorm_lt_top])).smul_measure (by norm_num)
      have hf2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
        (integrable_dirac (a := true) (by simp [eNorm_lt_top])).smul_measure (by norm_num)
      rw [boolUniformMeasure_def, integral_add_measure hf1 hf2, integral_smul_measure,
        integral_smul_measure, integral_dirac, integral_dirac]
      simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat, smul_eq_mul]; ring
    rw [evariance, hmean, boolUniformMeasure_def, lintegral_add_measure, lintegral_smul_measure,
      lintegral_smul_measure, lintegral_dirac' _ Measurable.of_discrete,
      lintegral_dirac' _ Measurable.of_discrete, smul_eq_mul, smul_eq_mul,
      Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
      ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, sq_abs, hhalf,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  have hΓ : ∀ f : Bool → ℝ, ∫⁻ x, ENNReal.ofReal (carreDuChamp boolFlipGenerator f x)
      ∂boolUniformMeasure = ENNReal.ofReal ((1 / 2 : ℝ) * (f true - f false) ^ 2) := fun f ↦ by
    rw [boolUniformMeasure_def, lintegral_add_measure, lintegral_smul_measure,
      lintegral_smul_measure, lintegral_dirac' _ Measurable.of_discrete,
      lintegral_dirac' _ Measurable.of_discrete, smul_eq_mul, smul_eq_mul,
      carreDuChamp_boolFlipGenerator, carreDuChamp_boolFlipGenerator,
      Bool.not_false, Bool.not_true, hhalf, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  refine le_antisymm ?_ (le_poincareConst_iff.mpr fun f _ ↦ ?_)
  · rw [poincareConst_def]
    refine sSup_le fun c hc ↦ ?_
    have h1 := hc (fun b ↦ if b then 1 else 0) Algebra.mem_top
    rw [hev, hΓ] at h1; norm_num at h1
    have h4 : ENNReal.ofReal (1 / 4 : ℝ) = (4 : ℝ≥0∞)⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    have h2 : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    rw [h4, h2] at h1
    have hmul := mul_le_mul_of_nonneg_right h1 (zero_le : 0 ≤ (4 : ℝ≥0∞))
    rwa [mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one,
      show (2 : ℝ≥0∞)⁻¹ * 4 = 2 by
        rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ← mul_assoc,
          ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]] at hmul
  · rw [hev f, hΓ f, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
    exact le_of_eq (congrArg ENNReal.ofReal (by ring))

end BoolFlipSemigroupWitness

end Papers.arxiv_2607_05345

end
