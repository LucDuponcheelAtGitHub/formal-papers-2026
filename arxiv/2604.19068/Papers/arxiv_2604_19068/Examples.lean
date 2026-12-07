module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingwei Zhang and Chee Yap,
   "Taylor Tube Method for Validated IVP", arXiv:2604.19068v1 (2026-04-21, pap3-arxiv.tex),
   https://arxiv.org/abs/2604.19068v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2604_19068.Enclosures

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Benchmark IVP Models, Volume Ratio Metric, and Verified Non-Vacuity Witnesses

Formalization of Section 5 (Table 1, volume ratio) and concrete intended-domain
instantiations of *Taylor Tube Method for Validated IVP*:

1. **Benchmark ODE Systems and Initial Boxes (Table 1, Section 5)**:
   * **Eg 1 (Volterra)**: $\mathbf{x}' = (a x (1 - y),\ -b y (1 - x))$ with $(a, b) = (2, 1)$
     and $B_0 = \mathrm{Box}_{(1, 3)}(0.1)$ (`volterraField`, `volterraInitBox`).
   * **Eg 2 (Van der Pol)**: $\mathbf{x}' = (y,\ -c(1 - x^2)y - x)$ with $c = 1$ and
     $B_0 = \mathrm{Box}_{(-3, 3)}(0.1)$ (`vanDerPolField`, `vanDerPolInitBox`).
   * **Eg 3 (Asymptote)**: $\mathbf{x}' = (x^2,\ -y^2 + 7x)$ and
     $B_0 = \mathrm{Box}_{(-1.5, 8.5)}(0.01)$ (`asymptoteField`, `asymptoteInitBox`).
   * **Eg 4 (Lorenz)**: $\mathbf{x}' = (\sigma(y - x),\ x(\rho - z) - y,\ x y - \beta z)$ with
     $(\sigma, \rho, \beta) = (10, 28, 8/3)$ and $B_0 = \mathrm{Box}_{(15, 15, 36)}(0.001)$
     (`lorenzField`, `lorenzInitBox`).
   * **Eg 5 (Rössler)**: $\mathbf{x}' = (-y - z,\ x + a y,\ b + z(x - c))$ with
     $(a, b, c) = (0.2, 0.2, 5.7)$ and $B_0 = \mathrm{Box}_{(1, 2, 3)}(0.1)$
     (`rosslerField`, `rosslerInitBox`).
2. **Smoothness (`ContDiff ℝ ⊤`) of the Benchmark Fields**: proofs that all five polynomial
   vector fields are $C^\infty$ on Euclidean space (`contDiff_volterraField`,
   `contDiff_vanDerPolField`, `contDiff_asymptoteField`, `contDiff_lorenzField`,
   `contDiff_rosslerField`).
3. **Full-Enclosure Volume Ratio (Section 5)**:
   `enclosureVolumeRatio` $\sigma = \mathrm{vol}(\mathrm{Direct}(E_0, [0, \bar{h}], F_1)) /
   \mathrm{vol}(E_1([0, \bar{h}]))$ and proof that $\sigma \ge 1$ whenever the hybrid enclosure
   refines the Direct Method enclosure (`one_le_enclosureVolumeRatio`).
4. **Joint Intended-Domain Non-Vacuity Witnesses**:
   concrete verification of all hypotheses of Lemma 1 (`norm_sub_le_r_mul_exp_of_mem_closedBall`),
   Lemma 2 (`taylorCurve_inTubeRegion`), Theorem 1(a) (`taylorTube_endEnclosure`),
   Theorem 1(b) (`taylorTube_fullEnclosure`), and `AdmissibleScaffold` (`isEndEnclosure_terminal`,
   `refineStage`, `restrictInit`) on a non-degenerate 2D dissipative coupled oscillator ODE
   `dampedOscillatorField` ($\mathbf{x}' = (-x_0 + x_1,\ -x_0 - x_1)$, exact logarithmic norm
   $\mu_2 = -1 < 0$).

## Main declarations

* `Papers.«arxiv-2604.19068».volterraField`, `Papers.«arxiv-2604.19068».volterraInitBox`,
  `Papers.«arxiv-2604.19068».vanDerPolField`, `Papers.«arxiv-2604.19068».vanDerPolInitBox`,
  `Papers.«arxiv-2604.19068».asymptoteField`, `Papers.«arxiv-2604.19068».asymptoteInitBox`,
  `Papers.«arxiv-2604.19068».lorenzField`, `Papers.«arxiv-2604.19068».lorenzInitBox`,
  `Papers.«arxiv-2604.19068».rosslerField`, `Papers.«arxiv-2604.19068».rosslerInitBox`.
* `Papers.«arxiv-2604.19068».enclosureVolumeRatio`,
  `Papers.«arxiv-2604.19068».one_le_enclosureVolumeRatio`.
* `Papers.«arxiv-2604.19068».dampedOscillatorField`,
  `Papers.«arxiv-2604.19068».dampedOscillator_isLogNormBound`,
  `Papers.«arxiv-2604.19068».dampedOscillator_taylorTube_endEnclosure`,
  `Papers.«arxiv-2604.19068».dampedOscillator_taylorTube_fullEnclosure`,
  `Papers.«arxiv-2604.19068».dampedOscillatorScaffold`.

## Source correspondence

* `inc/5-experiment.tex` (`Section 5: Experiments`, Table 1, volume ratio) ->
  `volterraField`..`rosslerField`, `enclosureVolumeRatio`, `one_le_enclosureVolumeRatio`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2604_19068

noncomputable section

/-! ### 1. Benchmark ODE Systems and Initial Boxes (Table 1) -/

section BenchmarkODEs

/-- Helper constructor for vectors in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

/-- Helper constructor for vectors in `EuclideanSpace ℝ (Fin 3)`. -/
@[expose] def vec3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x, y, z]

@[simp, grind =]
theorem vec2_zero (x y : ℝ) : vec2 x y 0 = x := rfl

@[simp, grind =]
theorem vec2_one (x y : ℝ) : vec2 x y 1 = y := rfl

@[simp, grind =]
theorem vec3_zero (x y z : ℝ) : vec3 x y z 0 = x := rfl

@[simp, grind =]
theorem vec3_one (x y z : ℝ) : vec3 x y z 1 = y := rfl

@[simp, grind =]
theorem vec3_two (x y z : ℝ) : vec3 x y z 2 = z := rfl

private lemma contDiff_coord {n : ℕ} (i : Fin n) :
    ContDiff ℝ (⊤ : ℕ∞ω) (fun u : EuclideanSpace ℝ (Fin n) ↦ u i) :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff

private lemma contDiff_vec2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₀ f₁ : E → ℝ} (hf₀ : ContDiff ℝ (⊤ : ℕ∞ω) f₀) (hf₁ : ContDiff ℝ (⊤ : ℕ∞ω) f₁) :
    ContDiff ℝ (⊤ : ℕ∞ω) (fun u ↦ vec2 (f₀ u) (f₁ u)) := by
  have heq : (fun u ↦ vec2 (f₀ u) (f₁ u)) =
      fun u ↦ f₀ u • vec2 1 0 + f₁ u • vec2 0 1 := by
    ext u i
    fin_cases i <;> simp [vec2]
  rw [heq]
  exact (hf₀.smul contDiff_const).add (hf₁.smul contDiff_const)

private lemma contDiff_vec3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₀ f₁ f₂ : E → ℝ}
    (hf₀ : ContDiff ℝ (⊤ : ℕ∞ω) f₀) (hf₁ : ContDiff ℝ (⊤ : ℕ∞ω) f₁)
    (hf₂ : ContDiff ℝ (⊤ : ℕ∞ω) f₂) :
    ContDiff ℝ (⊤ : ℕ∞ω) (fun u ↦ vec3 (f₀ u) (f₁ u) (f₂ u)) := by
  have heq : (fun u ↦ vec3 (f₀ u) (f₁ u) (f₂ u)) =
      fun u ↦ f₀ u • vec3 1 0 0 + f₁ u • vec3 0 1 0 + f₂ u • vec3 0 0 1 := by
    ext u i
    fin_cases i <;> simp [vec3]
  rw [heq]
  exact ((hf₀.smul contDiff_const).add (hf₁.smul contDiff_const)).add
    (hf₂.smul contDiff_const)

/-- **Eg 1 (Volterra)** (Table 1):
$\mathbf{f}(x, y) = (a x (1 - y),\ -b y (1 - x))$. -/
@[expose] def volterraField (a b : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  vec2 (a * u 0 * (1 - u 1)) (-b * u 1 * (1 - u 0))

/-- Defining formula for `volterraField`. -/
theorem volterraField_def (a b : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    volterraField a b u = vec2 (a * u 0 * (1 - u 1)) (-b * u 1 * (1 - u 0)) := rfl

/-- Initial box $B_0 = \mathrm{Box}_{(1, 3)}(0.1)$ for Volterra (Table 1). -/
@[expose] def volterraInitBox : IntervalBox 2 :=
  IntervalBox.centered (vec2 1 3) (1 / 10)

/-- Defining formula for `volterraInitBox`. -/
theorem volterraInitBox_def :
    volterraInitBox = IntervalBox.centered (vec2 1 3) (1 / 10) := rfl

/-- Smoothness (`ContDiff ℝ ⊤`) of `volterraField`. -/
theorem contDiff_volterraField (a b : ℝ) : ContDiff ℝ (⊤ : ℕ∞ω) (volterraField a b) := by
  have hx := contDiff_coord (n := 2) 0
  have hy := contDiff_coord (n := 2) 1
  exact contDiff_vec2
    (((contDiff_const.mul hx).mul (contDiff_const.sub hy)))
    (((contDiff_const.mul hy).mul (contDiff_const.sub hx)))

/-- **Eg 2 (Van der Pol)** (Table 1):
$\mathbf{f}(x, y) = (y,\ -c(1 - x^2)y - x)$. -/
@[expose] def vanDerPolField (c : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  vec2 (u 1) (-c * (1 - (u 0) ^ 2) * u 1 - u 0)

/-- Defining formula for `vanDerPolField`. -/
theorem vanDerPolField_def (c : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    vanDerPolField c u = vec2 (u 1) (-c * (1 - (u 0) ^ 2) * u 1 - u 0) := rfl

/-- Initial box $B_0 = \mathrm{Box}_{(-3, 3)}(0.1)$ for Van der Pol (Table 1). -/
@[expose] def vanDerPolInitBox : IntervalBox 2 :=
  IntervalBox.centered (vec2 (-3) 3) (1 / 10)

/-- Defining formula for `vanDerPolInitBox`. -/
theorem vanDerPolInitBox_def :
    vanDerPolInitBox = IntervalBox.centered (vec2 (-3) 3) (1 / 10) := rfl

/-- Smoothness (`ContDiff ℝ ⊤`) of `vanDerPolField`. -/
theorem contDiff_vanDerPolField (c : ℝ) : ContDiff ℝ (⊤ : ℕ∞ω) (vanDerPolField c) := by
  have hx := contDiff_coord (n := 2) 0
  have hy := contDiff_coord (n := 2) 1
  exact contDiff_vec2 hy
    (((contDiff_const.mul (contDiff_const.sub (hx.pow 2))).mul hy).sub hx)

/-- **Eg 3 (Asymptote)** (Table 1):
$\mathbf{f}(x, y) = (x^2,\ -y^2 + 7x)$. -/
@[expose] def asymptoteField (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  vec2 ((u 0) ^ 2) (-(u 1) ^ 2 + 7 * u 0)

/-- Defining formula for `asymptoteField`. -/
theorem asymptoteField_def (u : EuclideanSpace ℝ (Fin 2)) :
    asymptoteField u = vec2 ((u 0) ^ 2) (-(u 1) ^ 2 + 7 * u 0) := rfl

/-- Initial box $B_0 = \mathrm{Box}_{(-1.5, 8.5)}(0.01)$ for Asymptote (Table 1). -/
@[expose] def asymptoteInitBox : IntervalBox 2 :=
  IntervalBox.centered (vec2 (-3 / 2) (17 / 2)) (1 / 100)

/-- Defining formula for `asymptoteInitBox`. -/
theorem asymptoteInitBox_def :
    asymptoteInitBox = IntervalBox.centered (vec2 (-3 / 2) (17 / 2)) (1 / 100) := rfl

/-- Smoothness (`ContDiff ℝ ⊤`) of `asymptoteField`. -/
theorem contDiff_asymptoteField : ContDiff ℝ (⊤ : ℕ∞ω) asymptoteField := by
  have hx := contDiff_coord (n := 2) 0
  have hy := contDiff_coord (n := 2) 1
  exact contDiff_vec2 (hx.pow 2) ((hy.pow 2).neg.add (contDiff_const.mul hx))

/-- **Eg 4 (Lorenz)** (Table 1):
$\mathbf{f}(x, y, z) = (\sigma(y - x),\ x(\rho - z) - y,\ x y - \beta z)$. -/
@[expose] def lorenzField (σ ρ β : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  vec3 (σ * (u 1 - u 0)) (u 0 * (ρ - u 2) - u 1) (u 0 * u 1 - β * u 2)

/-- Defining formula for `lorenzField`. -/
theorem lorenzField_def (σ ρ β : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    lorenzField σ ρ β u =
      vec3 (σ * (u 1 - u 0)) (u 0 * (ρ - u 2) - u 1) (u 0 * u 1 - β * u 2) := rfl

/-- Initial box $B_0 = \mathrm{Box}_{(15, 15, 36)}(0.001)$ for Lorenz (Table 1). -/
@[expose] def lorenzInitBox : IntervalBox 3 :=
  IntervalBox.centered (vec3 15 15 36) (1 / 1000)

/-- Defining formula for `lorenzInitBox`. -/
theorem lorenzInitBox_def :
    lorenzInitBox = IntervalBox.centered (vec3 15 15 36) (1 / 1000) := rfl

/-- Smoothness (`ContDiff ℝ ⊤`) of `lorenzField`. -/
theorem contDiff_lorenzField (σ ρ β : ℝ) : ContDiff ℝ (⊤ : ℕ∞ω) (lorenzField σ ρ β) := by
  have hx := contDiff_coord (n := 3) 0
  have hy := contDiff_coord (n := 3) 1
  have hz := contDiff_coord (n := 3) 2
  exact contDiff_vec3
    (contDiff_const.mul (hy.sub hx))
    ((hx.mul (contDiff_const.sub hz)).sub hy)
    ((hx.mul hy).sub (contDiff_const.mul hz))

/-- **Eg 5 (Rössler)** (Table 1):
$\mathbf{f}(x, y, z) = (-y - z,\ x + a y,\ b + z(x - c))$. -/
@[expose] def rosslerField (a b c : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  vec3 (-u 1 - u 2) (u 0 + a * u 1) (b + u 2 * (u 0 - c))

/-- Defining formula for `rosslerField`. -/
theorem rosslerField_def (a b c : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    rosslerField a b c u = vec3 (-u 1 - u 2) (u 0 + a * u 1) (b + u 2 * (u 0 - c)) := rfl

/-- Initial box $B_0 = \mathrm{Box}_{(1, 2, 3)}(0.1)$ for Rössler (Table 1). -/
@[expose] def rosslerInitBox : IntervalBox 3 :=
  IntervalBox.centered (vec3 1 2 3) (1 / 10)

/-- Defining formula for `rosslerInitBox`. -/
theorem rosslerInitBox_def :
    rosslerInitBox = IntervalBox.centered (vec3 1 2 3) (1 / 10) := rfl

/-- Smoothness (`ContDiff ℝ ⊤`) of `rosslerField`. -/
theorem contDiff_rosslerField (a b c : ℝ) : ContDiff ℝ (⊤ : ℕ∞ω) (rosslerField a b c) := by
  have hx := contDiff_coord (n := 3) 0
  have hy := contDiff_coord (n := 3) 1
  have hz := contDiff_coord (n := 3) 2
  exact contDiff_vec3
    (hy.neg.sub hz)
    (hx.add (contDiff_const.mul hy))
    (contDiff_const.add (hz.mul (hx.sub contDiff_const)))

end BenchmarkODEs

/-! ### 2. Enclosure Volume Ratio (Section 5) -/

section VolumeRatio

/-- Relative volume ratio
$\sigma = \mathrm{vol}(B_{\mathrm{direct}}) / \mathrm{vol}(B_{\mathrm{hybrid}})$ comparing the
Direct Method full-enclosure against the Taylor Tube combined full-enclosure
(Section 5, `inc/5-experiment.tex`). -/
@[expose] def enclosureVolumeRatio {n : ℕ} (directBox hybridBox : IntervalBox n) : ℝ :=
  directBox.volume / hybridBox.volume

/-- Defining formula for `enclosureVolumeRatio`. -/
theorem enclosureVolumeRatio_def {n : ℕ} (directBox hybridBox : IntervalBox n) :
    enclosureVolumeRatio directBox hybridBox = directBox.volume / hybridBox.volume := rfl

/-- When `hybridBox ⊆ directBox` and `0 < hybridBox.volume`, the volume ratio satisfies
`1 ≤ enclosureVolumeRatio directBox hybridBox` (`\sigma \ge 1`). -/
theorem one_le_enclosureVolumeRatio {n : ℕ} {directBox hybridBox : IntervalBox n}
    (hsub : (hybridBox : Set (EuclideanSpace ℝ (Fin n))) ⊆
      (directBox : Set (EuclideanSpace ℝ (Fin n))))
    (hvol : 0 < hybridBox.volume) :
    1 ≤ enclosureVolumeRatio directBox hybridBox := by
  rw [enclosureVolumeRatio_def, one_le_div hvol]
  exact IntervalBox.volume_mono hsub

end VolumeRatio

/-! ### 3. Joint Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Concrete 2D dissipative coupled oscillator $\mathbf{f}(x, y) = (-x + y,\ -x - y)$ on
`EuclideanSpace ℝ (Fin 2)`, with Jacobian $\begin{pmatrix} -1 & 1 \\ -1 & -1 \end{pmatrix}$
and exact Euclidean logarithmic norm $\mu_2 = -1 < 0$. -/
@[expose] def dampedOscillatorField (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (-u 0 + u 1) (-u 0 - u 1)

/-- Continuous linear map $L(v_0, v_1) = (-v_0 + v_1,\ -v_0 - v_1)$ on
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def dampedOscillatorCLM :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := dampedOscillatorField
      map_add' := fun u v ↦ by
        ext i
        fin_cases i <;> simp [dampedOscillatorField, vec2] <;> ring
      map_smul' := fun c u ↦ by
        ext i
        fin_cases i <;> simp [dampedOscillatorField, vec2] <;> ring }

@[simp]
theorem dampedOscillatorCLM_apply (v : EuclideanSpace ℝ (Fin 2)) :
    dampedOscillatorCLM v = dampedOscillatorField v := rfl

/-- Exact Fréchet derivative of `dampedOscillatorField` at every point `x`. -/
theorem dampedOscillatorField_hasFDerivAt (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt dampedOscillatorField dampedOscillatorCLM x :=
  dampedOscillatorCLM.hasFDerivAt

/-- Smoothness (`ContDiff ℝ ⊤`) of `dampedOscillatorField`. -/
theorem dampedOscillatorField_contDiff : ContDiff ℝ (⊤ : ℕ∞ω) dampedOscillatorField :=
  dampedOscillatorCLM.contDiff

/-- Exact quadratic form `⟪v, dampedOscillatorCLM v⟫_ℝ = -‖v‖ ^ 2`. -/
theorem inner_dampedOscillatorCLM_self (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪v, dampedOscillatorCLM v⟫_ℝ = -‖v‖ ^ 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.real_norm_sq_eq]
  simp only [Fin.sum_univ_two, star_trivial, dotProduct, dampedOscillatorCLM_apply,
    dampedOscillatorField, vec2_zero, vec2_one]
  ring

/-- Operator norm bound `‖dampedOscillatorCLM‖ ≤ 2`. -/
theorem norm_dampedOscillatorCLM_le_two : ‖dampedOscillatorCLM‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
  have hsq : ‖dampedOscillatorCLM v‖ ^ 2 = 2 * ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_two, dampedOscillatorCLM_apply, dampedOscillatorField,
      vec2_zero, vec2_one]
    ring
  nlinarith [norm_nonneg (dampedOscillatorCLM v), norm_nonneg v]

/-- `-1` is a valid global logarithmic-norm bound for `dampedOscillatorField` on `Set.univ`
(`IsLogNormBound dampedOscillatorField Set.univ (-1)`). -/
theorem dampedOscillatorField_isLogNormBound :
    IsLogNormBound dampedOscillatorField Set.univ (-1) := by
  intro x _
  rw [(dampedOscillatorField_hasFDerivAt x).fderiv,
    ContinuousLinearMap.logNorm_eq_sSup_inner_sphere]
  have hu₀ : vec2 1 0 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    have hsq : ‖vec2 1 0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [vec2]
    nlinarith [norm_nonneg (vec2 1 0)]
  refine csSup_le ⟨_, vec2 1 0, hu₀, rfl⟩ ?_
  rintro _ ⟨v, hv, rfl⟩
  dsimp only
  have hv1 : ‖v‖ = 1 := by simpa using hv
  rw [inner_dampedOscillatorCLM_self, hv1]
  norm_num

/-- Global well-posedness of `dampedOscillatorField` on any closed ball `Metric.closedBall q₀ r₀`
and any horizon `h > 0`. -/
theorem dampedOscillatorField_isIVPWellPosed (q₀ : EuclideanSpace ℝ (Fin 2))
    {r₀ h : ℝ} (_hr₀ : 0 ≤ r₀) (hh : 0 < h) :
    IsIVPWellPosed dampedOscillatorField (Metric.closedBall q₀ r₀) h := by
  refine ⟨hh, fun p₀ _ ↦ ?_⟩
  have hlip : LipschitzWith 2 dampedOscillatorCLM :=
    dampedOscillatorCLM.lipschitzWith.weaken (NNReal.coe_le_coe.mp norm_dampedOscillatorCLM_le_two)
  let x := ODE.globalSolution dampedOscillatorCLM hlip p₀
  have hx : IsIVPSolution dampedOscillatorField {p₀} h x :=
    ⟨by simp [x],
      fun t _ ↦ (ODE.hasDerivAt_globalSolution dampedOscillatorCLM hlip p₀ t).hasDerivWithinAt⟩
  refine ⟨x, hx, fun y hy t ht ↦ ?_⟩
  have hsep := norm_sub_le_mul_exp_of_isIVPSolution
    (dampedOscillatorField_contDiff.of_le le_top) convex_univ hy hx
    (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _)
    dampedOscillatorField_isLogNormBound ht
  have h0 : y 0 - x 0 = 0 := by rw [hy.1, hx.1, sub_self]
  rw [h0, norm_zero, zero_mul] at hsep
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hsep)

/-- Zero trajectory `fun _ ↦ 0` is an IVP solution for `dampedOscillatorField` starting at `0`. -/
theorem dampedOscillatorField_zero_sol {h : ℝ} :
    IsIVPSolution dampedOscillatorField {(0 : EuclideanSpace ℝ (Fin 2))} h (fun _ ↦ 0) := by
  refine ⟨Set.mem_singleton _, fun t _ ↦ ?_⟩
  have hz : dampedOscillatorField 0 = 0 := by
    ext i
    fin_cases i <;> simp [dampedOscillatorField, vec2]
  rw [hz]
  exact (hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 2))).hasDerivWithinAt

/-- Forward invariance of `Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r` for
`dampedOscillatorField`: `IsFullEnclosure dampedOscillatorField (Metric.closedBall 0 r) h
(Metric.closedBall 0 r)`. -/
theorem dampedOscillatorField_isFullEnclosure_closedBall {r h : ℝ} (hr : 0 ≤ r) (_hh : 0 < h) :
    IsFullEnclosure dampedOscillatorField
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) h
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) := by
  rintro z ⟨x, hx, t, ht, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsep := norm_sub_le_mul_exp_of_isIVPSolution
    (dampedOscillatorField_contDiff.of_le le_top)
    convex_univ
    hx dampedOscillatorField_zero_sol
    (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _)
    dampedOscillatorField_isLogNormBound ht
  simp only [sub_zero] at hsep
  have hx0 : ‖x 0‖ ≤ r := by
    simpa [dist_zero_right] using Metric.mem_closedBall.mp hx.1
  have hexp_le : Real.exp (-1 * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [ht.1])
  exact hsep.trans ((mul_le_mul_of_nonneg_right hx0 (Real.exp_nonneg _)).trans
    (mul_le_of_le_one_right hr hexp_le))

/-- Derivative bound `‖normalizedTaylorCoeff dampedOscillatorField 3 y‖ ≤ 2` for
`y ∈ Metric.closedBall 0 1`. -/
theorem dampedOscillatorField_coeff3_bound {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ‖normalizedTaylorCoeff dampedOscillatorField 3 y‖ ≤ 2 := by
  have hy_norm : ‖y‖ ≤ 1 := by simpa using hy
  have hjet1 : ODE.autonomousJet dampedOscillatorField 1 = dampedOscillatorCLM := by
    ext z
    rw [ODE.autonomousJet_one]
    rfl
  have hjet2 : ODE.autonomousJet dampedOscillatorField 2 =
      fun z ↦ dampedOscillatorCLM (dampedOscillatorCLM z) := by
    ext z
    rw [ODE.autonomousJet_succ, hjet1, dampedOscillatorCLM.fderiv]
    rfl
  have hjet3 : ODE.autonomousJet dampedOscillatorField 3 y =
      dampedOscillatorCLM (dampedOscillatorCLM (dampedOscillatorCLM y)) := by
    rw [ODE.autonomousJet_succ, hjet2]
    have hcomp : (fun z ↦ dampedOscillatorCLM (dampedOscillatorCLM z)) =
        (dampedOscillatorCLM.comp dampedOscillatorCLM :
          EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) := rfl
    rw [hcomp, ContinuousLinearMap.fderiv]
    rfl
  rw [norm_normalizedTaylorCoeff_eq, hjet3]
  have h1 : ‖dampedOscillatorCLM y‖ ≤ 2 * 1 := by
    calc ‖dampedOscillatorCLM y‖ ≤ ‖dampedOscillatorCLM‖ * ‖y‖ := dampedOscillatorCLM.le_opNorm y
      _ ≤ 2 * 1 := mul_le_mul norm_dampedOscillatorCLM_le_two hy_norm (norm_nonneg y) (by norm_num)
  have h2 : ‖dampedOscillatorCLM (dampedOscillatorCLM y)‖ ≤ 2 * (2 * 1) := by
    calc ‖dampedOscillatorCLM (dampedOscillatorCLM y)‖
        ≤ ‖dampedOscillatorCLM‖ * ‖dampedOscillatorCLM y‖ := dampedOscillatorCLM.le_opNorm _
      _ ≤ 2 * (2 * 1) :=
          mul_le_mul norm_dampedOscillatorCLM_le_two h1 (norm_nonneg _) (by norm_num)
  have hnorm3 : ‖dampedOscillatorCLM (dampedOscillatorCLM (dampedOscillatorCLM y))‖ ≤ 8 := by
    calc ‖dampedOscillatorCLM (dampedOscillatorCLM (dampedOscillatorCLM y))‖
        ≤ ‖dampedOscillatorCLM‖ * ‖dampedOscillatorCLM (dampedOscillatorCLM y)‖ :=
          dampedOscillatorCLM.le_opNorm _
      _ ≤ 2 * (2 * (2 * 1)) :=
          mul_le_mul norm_dampedOscillatorCLM_le_two h2 (norm_nonneg _) (by norm_num)
      _ = 8 := by norm_num
  have hfac : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
  rw [hfac]
  linarith

/-- Concrete verified step-size bound check `1 / 16 ≤ hTaylor 2 (1 / 2) 2 (-1) (1 / 4)` for
`dampedOscillatorField` in the negative logarithmic-norm regime (`μ = -1 < 0`). -/
theorem dampedOscillator_step_le_hTaylor :
    (1 / 16 : ℝ) ≤ hTaylor 2 (1 / 2) 2 (-1) (1 / 4) := by
  rw [hTaylor_of_neg (by norm_num : (-1 : ℝ) < 0), le_min_iff]
  refine ⟨?_, by norm_num⟩
  have hsq : ((1 / 16 : ℝ)) ^ (2 : ℝ) ≤
      (-1) * (1 / 4) / (2 * 2 * (Real.exp (-1 * (1 / 2)) - 1)) := by
    have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (-1 * (1 / 2)) := by
      have h1 := Real.add_one_le_exp (-1 * (1 / 2) : ℝ)
      linarith
    have hexp_neg : Real.exp (-1 * (1 / 2)) - 1 < 0 :=
      sub_neg.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    have hden_neg : 2 * 2 * (Real.exp (-1 * (1 / 2)) - 1) < 0 :=
      mul_neg_of_pos_of_neg (by norm_num) hexp_neg
    rw [le_div_iff_of_neg hden_neg]
    norm_num at *
    linarith
  calc (1 / 16 : ℝ) = (((1 / 16 : ℝ)) ^ (2 : ℝ)) ^ ((2 : ℕ) : ℝ)⁻¹ := by
        rw [← Real.rpow_mul (by norm_num)]
        norm_num
    _ ≤ ((-1) * (1 / 4) / (2 * 2 * (Real.exp (-1 * (1 / 2)) - 1))) ^ ((2 : ℕ) : ℝ)⁻¹ :=
        Real.rpow_le_rpow (by norm_num) hsq (by norm_num)

/-- Single-stage admissibility quad for `dampedOscillatorField` on `IntervalBox.centered 0 (1 / 2)`
over step `1 / 2` with full-enclosure `IntervalBox.centered 0 1` and contracted end-enclosure
`IntervalBox.centered 0 (1 / 2)`. -/
theorem dampedOscillator_admissibleQuad :
    IsAdmissibleQuad dampedOscillatorField
      (IntervalBox.centered 0 (1 / 2) : IntervalBox 2) (1 / 2)
      ((IntervalBox.centered 0 1 : IntervalBox 2) : Set (EuclideanSpace ℝ (Fin 2)))
      ((IntervalBox.centered 0 (1 / 2) : IntervalBox 2) : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hbox_ball : ((IntervalBox.centered 0 (1 / 2) : IntervalBox 2) :
      Set (EuclideanSpace ℝ (Fin 2))) ⊆ Metric.closedBall 0 (3 / 4) := by
    intro x hx
    have hc : ∀ i : Fin 2, |x i| ≤ 1 / 2 := by
      simpa [SetLike.mem_coe] using (IntervalBox.mem_centered_iff (by norm_num)).mp hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      have h0 : |x 0| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [abs_nonneg (x 0), hc 0]
      have h1 : |x 1| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [abs_nonneg (x 1), hc 1]
      rw [sq_abs] at h0 h1
      linarith
    nlinarith [norm_nonneg x]
  have hball_box : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4) ⊆
      ((IntervalBox.centered 0 1 : IntervalBox 2) : Set (EuclideanSpace ℝ (Fin 2))) :=
    (IntervalBox.closedBall_subset_centered 0 (3 / 4)).trans
      (IntervalBox.centered_mono 0 (by norm_num))
  refine ⟨⟨(dampedOscillatorField_isIVPWellPosed 0 (by norm_num) (by norm_num)).mono_init
        hbox_ball,
      ((dampedOscillatorField_isFullEnclosure_closedBall (by norm_num : (0 : ℝ) ≤ 3 / 4)
          (by norm_num)).mono hball_box).mono_init hbox_ball⟩, ?_⟩
  rintro z ⟨x, hx, rfl⟩
  apply IntervalBox.closedBall_subset_centered 0 (1 / 2)
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsep := norm_sub_le_mul_exp_of_isIVPSolution
    (dampedOscillatorField_contDiff.of_le le_top)
    convex_univ
    (hx.mono_init hbox_ball) dampedOscillatorField_zero_sol
    (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _)
    dampedOscillatorField_isLogNormBound ⟨by norm_num, le_rfl⟩
  simp only [sub_zero] at hsep
  have hx0 : ‖x 0‖ ≤ 3 / 4 := by
    simpa [dist_zero_right] using Metric.mem_closedBall.mp (hbox_ball hx.1)
  have hexp_le : Real.exp (-1 * (1 / 2 : ℝ)) ≤ 2 / 3 := by
    have h1 := Real.add_one_le_exp (1 / 2 : ℝ)
    have hinv : Real.exp (-1 * (1 / 2)) = (Real.exp (1 / 2))⁻¹ := by
      rw [← Real.exp_neg]
      ring_nf
    rw [hinv, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  calc ‖x (1 / 2)‖ ≤ ‖x 0‖ * Real.exp (-1 * (1 / 2)) := hsep
    _ ≤ (3 / 4) * (2 / 3) := mul_le_mul hx0 hexp_le (Real.exp_nonneg _) (by norm_num)
    _ = 1 / 2 := by norm_num

/-- Concrete verified 2-stage `AdmissibleScaffold` for `dampedOscillatorField` starting on
`IntervalBox.centered 0 (1 / 2)` over total time `1`. -/
@[expose] def dampedOscillatorScaffold : AdmissibleScaffold dampedOscillatorField where
  E₀ := IntervalBox.centered 0 (1 / 2)
  stages :=
    [ { h := 1 / 2
        F := IntervalBox.centered 0 1
        E := IntervalBox.centered 0 (1 / 2)
        hh := by norm_num },
      { h := 1 / 2
        F := IntervalBox.centered 0 1
        E := IntervalBox.centered 0 (1 / 2)
        hh := by norm_num } ]
  admissible k := by
    fin_cases k
    · exact dampedOscillator_admissibleQuad
    · exact dampedOscillator_admissibleQuad

/-- Initial box of `dampedOscillatorScaffold`. -/
theorem dampedOscillatorScaffold_E₀ :
    dampedOscillatorScaffold.E₀ = IntervalBox.centered 0 (1 / 2) := rfl

/-- Stage list of `dampedOscillatorScaffold`. -/
theorem dampedOscillatorScaffold_stages :
    dampedOscillatorScaffold.stages =
      [ { h := 1 / 2
          F := IntervalBox.centered 0 1
          E := IntervalBox.centered 0 (1 / 2)
          hh := by norm_num },
        { h := 1 / 2
          F := IntervalBox.centered 0 1
          E := IntervalBox.centered 0 (1 / 2)
          hh := by norm_num } ] := rfl

/-- Number of stages of `dampedOscillatorScaffold`. -/
theorem dampedOscillatorScaffold_numStages :
    dampedOscillatorScaffold.numStages = 2 := rfl

/-- Total elapsed time of `dampedOscillatorScaffold`. -/
theorem dampedOscillatorScaffold_totalTime :
    dampedOscillatorScaffold.totalTime = 1 := by
  simp only [AdmissibleScaffold.totalTime_def, dampedOscillatorScaffold_stages]
  norm_num

/-- Terminal box of `dampedOscillatorScaffold`. -/
theorem dampedOscillatorScaffold_terminalBox :
    dampedOscillatorScaffold.terminalBox = IntervalBox.centered 0 (1 / 2) := rfl

private lemma dampedOscillator_taylorSeq_zero (i : ℕ) :
    taylorSeq dampedOscillatorField 2 0 (1 / 16) i = 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [taylorSeq_succ, ih]
    have hz : dampedOscillatorField 0 = 0 := by
      ext j
      fin_cases j <;> simp [dampedOscillatorField, vec2]
    have hjet : ∀ m, ODE.autonomousJet dampedOscillatorField (m + 1) 0 = 0 := by
      intro m
      have hconst : ODE.autonomousJet dampedOscillatorField (m + 1) =
          fun z ↦ (dampedOscillatorCLM ^ (m + 1)) z := by
        induction m with
        | zero =>
          ext z
          rw [ODE.autonomousJet_one]
          simp [pow_one]
        | succ m ihc =>
          ext z
          rw [ODE.autonomousJet_succ, ihc, ContinuousLinearMap.fderiv]
          simp [pow_succ]
      rw [hconst]
      exact map_zero _
    rw [taylorPoly_def, ODE.autonomousTaylorStep_def]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero,
      ODE.autonomousJet_zero, hjet, smul_zero, add_zero]

private lemma dampedOscillator_step_image_subset :
    ∀ i ≤ Nat.floor ((1 / 2 : ℝ) / (1 / 16)),
      IsIVPWellPosed dampedOscillatorField
        {taylorSeq dampedOscillatorField 2 0 (1 / 16) i} (1 / 16) ∧
        imageSet dampedOscillatorField {taylorSeq dampedOscillatorField 2 0 (1 / 16) i} (1 / 16) ⊆
          Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  intro i _
  rw [dampedOscillator_taylorSeq_zero i]
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2) :=
    Metric.mem_closedBall_self (by norm_num)
  refine ⟨(dampedOscillatorField_isIVPWellPosed 0 (by norm_num) (by norm_num)).mono_init
      (Set.singleton_subset_iff.mpr h0_mem), ?_⟩
  exact ((dampedOscillatorField_isFullEnclosure_closedBall le_rfl
      (by norm_num : (0 : ℝ) < 1 / 16)).mono_init
    (by simp)).mono (Metric.closedBall_subset_closedBall zero_le_one)

/-- Concrete intended-domain instantiation of Theorem 1(a) (`taylorTube_endEnclosure`,
Section 4) for `dampedOscillatorField` (`μbar = -1 < 0`, `p = 2`, `h = 1 / 2`,
`hbar = 1 / 16`, `r₀ = 3 / 4`, `δ = 1 / 4`, `Mbar = 2`). -/
theorem dampedOscillator_taylorTube_endEnclosure :
    IsEndEnclosure dampedOscillatorField
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4)) (1 / 2)
      (Metric.closedBall (taylorCurve dampedOscillatorField 2 0 (1 / 16) (1 / 2))
        ((3 / 4) * Real.exp (-1 * (1 / 2)) + 1 / 4)) :=
  taylorTube_endEnclosure (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (dampedOscillatorField_contDiff.of_le le_top)
    (convex_closedBall 0 1)
    (dampedOscillatorField_isIVPWellPosed 0 (by norm_num) (by norm_num))
    ((dampedOscillatorField_isFullEnclosure_closedBall (by norm_num : (0 : ℝ) ≤ 3 / 4)
        (by norm_num)).mono (Metric.closedBall_subset_closedBall (by norm_num)))
    (dampedOscillatorField_isLogNormBound.mono (Set.subset_univ _))
    (fun _ hy ↦ dampedOscillatorField_coeff3_bound hy)
    dampedOscillator_step_le_hTaylor
    dampedOscillator_step_image_subset

/-- Concrete intended-domain instantiation of Theorem 1(b) (`taylorTube_fullEnclosure`,
Section 4) for `dampedOscillatorField`. -/
theorem dampedOscillator_taylorTube_fullEnclosure :
    IsFullEnclosure dampedOscillatorField
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4)) (1 / 2)
      (taylorTubeFullSet dampedOscillatorField 2 0 (1 / 16) (1 / 2) (3 / 4) (-1) (1 / 4)) :=
  taylorTube_fullEnclosure (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (dampedOscillatorField_contDiff.of_le le_top)
    (convex_closedBall 0 1)
    (dampedOscillatorField_isIVPWellPosed 0 (by norm_num) (by norm_num))
    ((dampedOscillatorField_isFullEnclosure_closedBall (by norm_num : (0 : ℝ) ≤ 3 / 4)
        (by norm_num)).mono (Metric.closedBall_subset_closedBall (by norm_num)))
    (dampedOscillatorField_isLogNormBound.mono (Set.subset_univ _))
    (fun _ hy ↦ dampedOscillatorField_coeff3_bound hy)
    dampedOscillator_step_le_hTaylor
    dampedOscillator_step_image_subset

end NonVacuityWitnesses

end

end Papers.arxiv_2604_19068
