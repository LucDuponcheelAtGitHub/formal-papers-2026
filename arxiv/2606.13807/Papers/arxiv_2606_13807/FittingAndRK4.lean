module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliane Rosemeier, Rupert Klein, "A
   WKB-related time-stepping scheme for differential equations describing oscillatory systems",
   arXiv:2606.13807, https://arxiv.org/abs/2606.13807. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.AnnularSector
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import PaperLib.NumericalAnalysis.TimeIntegration.PerturbedRungeKutta

import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.Taylor

/-!
# Amplitude-Phase Extraction, Linear Least-Squares Fitting, and Classical RK4

Formalization of the numerical building blocks for the WKB-related multiscale time-stepping
scheme from Rosemeier and Klein (`arXiv:2606.13807`), under standard Lean axioms:

1. **Amplitude and phase extraction (Section 4.2, eqs. (28)–(29), Appendix B.3, Algorithms 7–8)**:
   Cartesian-to-polar amplitude extraction `findAmplitude`, four-quadrant wrapped angle evaluation
   `findWrappedAngle` via `Real.arctan2`, incremental $2\pi$ phase unwrapping `unwrapStep` and
   `unwrapAngles` via `toIocMod`, scaled phase recovery `findPhi`, non-negativity, tangent
   identities, increment interval bounds, and exact polar phase unwrapping recovery under step
   increments strictly smaller than $\pi$.
2. **Linear least-squares fitting and Euler connection (Section 4.4, eq. (33), Remark 4.1)**:
   Affine design matrix `linearDesignMatrix`, variational least-squares predicate
   `IsLinearLeastSquaresFit` bridged to `Matrix.IsLeastSquaresSol`, sample statistics
   `sampleMean`, `linearFitVariance`, `linearFitCovariance`, `linearFitSlope`, and
   `linearFitIntercept`, normal equations characterization, existence and uniqueness when the time
   nodes are not all equal, exactness on affine data, and the quantitative
   $\mathcal{O}(L^2 + L \Delta T)$ Taylor-expansion bound `abs_linearFit_extrapolate_sub_euler_le`
   comparing extrapolated linear least-squares fits on $[t_0, t_0 + L]$ against explicit Euler.
3. **Classical fourth-order Runge–Kutta integrator (Section 4.1, Algorithms 5–6)**:
   Four-stage explicit Butcher tableau `rk4Tableau`, verification of explicitness, node consistency,
   classical order conditions up to order 3, linear-autonomous order 4
   (`IsLinearAutonomousOrder 4`) and sharpness at order 5, closed-form explicit four-stage update
   `rk4Step` (`rk4Step_eq_explicit`), rollout trajectory `rk4Integrate`, and unconditional
   Lipschitz increment regularity `rk4Step_hasLipschitzIncrement`.

## Main declarations

- `findAmplitude`, `findAmplitude_nonneg`, `findAmplitude_polar`, `findAmplitude_polar_neg`,
  `findWrappedAngle`, `tan_findWrappedAngle`, `tan_findWrappedAngle_neg`,
  `tan_findWrappedAngle_neg_snd`, `unwrapStep`, `unwrapAngles`, `unwrapAngles_increment_mem`,
  `unwrapAngles_recover_le`, `unwrapAngles_recover`, `findPhi`, `findPhi_polar_recover`,
  `findPhi_polar_recover_sub`.
- `linearDesignMatrix`, `IsLinearLeastSquaresFit`, `sampleMean`, `linearFitVariance`,
  `linearFitCovariance`, `linearFitSlope`, `linearFitIntercept`,
  `isLinearLeastSquaresFit_iff_normal_eq`, `isLinearLeastSquaresFit_of_pos_variance`,
  `existsUnique_isLinearLeastSquaresFit`, `linearFit_affine_exact`,
  `abs_linearFit_extrapolate_sub_euler_le`,
  `abs_linearFit_extrapolate_sub_euler_le_of_contDiff`.
- `rk4Tableau`, `rk4Tableau_isExplicit`, `rk4Tableau_isNodeConsistent`,
  `rk4Tableau_isOrderOne`, `rk4Tableau_isOrderTwo`, `rk4Tableau_isOrderThree`,
  `rk4Tableau_isLinearAutonomousOrder_four`, `not_rk4Tableau_isLinearAutonomousOrder_five`,
  `rk4Step`, `rk4Step_eq_explicit`, `rk4Integrate`, `rk4Step_linearMap_eq_taylor`,
  `rk4Step_hasLipschitzIncrement`.

## Source correspondence

- Section 4.1 (`Algorithms 5–6`): `rk4Tableau`, `rk4Tableau_isExplicit`,
  `rk4Tableau_isNodeConsistent`, `rk4Tableau_isOrderOne`, `rk4Tableau_isOrderTwo`,
  `rk4Tableau_isOrderThree`, `rk4Tableau_isLinearAutonomousOrder_four`,
  `not_rk4Tableau_isLinearAutonomousOrder_five`, `rk4Step`, `rk4Step_eq_explicit`,
  `rk4Integrate`, `rk4Step_linearMap_eq_taylor`, `rk4Step_hasLipschitzIncrement`.
- Section 4.2 (`eqs. (28)–(29)`, `Appendix B.3`, `Algorithms 7–8`): `findAmplitude`,
  `findAmplitude_nonneg`, `findAmplitude_polar`, `findWrappedAngle`, `tan_findWrappedAngle_neg`,
  `unwrapStep`, `unwrapAngles`, `unwrapAngles_increment_mem`, `unwrapAngles_recover`, `findPhi`,
  `findPhi_polar_recover`, `findPhi_polar_recover_sub`.
- Section 4.4 (`eq. (33)`, `Remark 4.1`): `linearDesignMatrix`, `IsLinearLeastSquaresFit`,
  `sampleMean`, `linearFitVariance`, `linearFitCovariance`, `linearFitSlope`,
  `linearFitIntercept`, `isLinearLeastSquaresFit_iff_normal_eq`,
  `isLinearLeastSquaresFit_of_pos_variance`, `existsUnique_isLinearLeastSquaresFit`,
  `linearFit_affine_exact`, `abs_linearFit_extrapolate_sub_euler_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_13807

/-! ### Amplitude and Phase Extraction -/

section AmplitudePhase

private lemma two_pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity

/-- Extract the polar amplitude $a = \frac{1}{\sqrt{2}} \sqrt{y_1^2 + y_2^2}$ from Cartesian
coordinates $(y_1, y_2)$. -/
@[expose]
noncomputable def findAmplitude (y1 y2 : ℝ) : ℝ :=
  (1 / Real.sqrt 2) * Real.sqrt (y1 ^ 2 + y2 ^ 2)

/-- Definitional unfolding of `findAmplitude`. -/
lemma findAmplitude_def (y1 y2 : ℝ) :
    findAmplitude y1 y2 = (1 / Real.sqrt 2) * Real.sqrt (y1 ^ 2 + y2 ^ 2) := rfl

/-- Evaluation formula for `findAmplitude`. -/
@[simp, grind =]
lemma findAmplitude_apply (y1 y2 : ℝ) :
    findAmplitude y1 y2 = (1 / Real.sqrt 2) * Real.sqrt (y1 ^ 2 + y2 ^ 2) := rfl

/-- Extracted amplitudes are always non-negative. -/
theorem findAmplitude_nonneg (y1 y2 : ℝ) : 0 ≤ findAmplitude y1 y2 := by
  rw [findAmplitude_def]; positivity

/-- Exact amplitude recovery on polar coordinates $(\sqrt{2} a \cos \theta, \sqrt{2} a \sin \theta)$
for any non-negative amplitude $a \ge 0$ and angle $\theta \in \mathbb{R}$. -/
theorem findAmplitude_polar (a θ : ℝ) (ha : 0 ≤ a) :
    findAmplitude (Real.sqrt 2 * a * Real.cos θ) (Real.sqrt 2 * a * Real.sin θ) = a := by
  rw [findAmplitude_def]
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsum :
      (Real.sqrt 2 * a * Real.cos θ) ^ 2 + (Real.sqrt 2 * a * Real.sin θ) ^ 2 =
        (Real.sqrt 2 * a) ^ 2 := by
    calc
      (Real.sqrt 2 * a * Real.cos θ) ^ 2 + (Real.sqrt 2 * a * Real.sin θ) ^ 2
          = Real.sqrt 2 ^ 2 * a ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = Real.sqrt 2 ^ 2 * a ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
      _ = (Real.sqrt 2 * a) ^ 2 := by ring
  rw [hsum, Real.sqrt_sq (mul_nonneg hsqrt2_pos.le ha)]
  field_simp [hsqrt2_pos.ne']

/-- Exact amplitude recovery on negatively oriented polar coordinates
$(\sqrt{2} a \cos \theta, -\sqrt{2} a \sin \theta)$ for $a \ge 0$. -/
theorem findAmplitude_polar_neg (a θ : ℝ) (ha : 0 ≤ a) :
    findAmplitude (Real.sqrt 2 * a * Real.cos θ) (-(Real.sqrt 2 * a * Real.sin θ)) = a := by
  rw [findAmplitude_def, neg_sq, ← findAmplitude_def]
  exact findAmplitude_polar a θ ha

/-- Four-quadrant wrapped angle $\mathrm{arctan2}(y_2, y_1) \in (-\pi, \pi]$ from Cartesian
coordinates $(y_1, y_2)$. -/
@[expose]
noncomputable def findWrappedAngle (y1 y2 : ℝ) : ℝ := Real.arctan2 y2 y1

/-- Definitional unfolding of `findWrappedAngle`. -/
lemma findWrappedAngle_def (y1 y2 : ℝ) : findWrappedAngle y1 y2 = Real.arctan2 y2 y1 := rfl

/-- Evaluation formula for `findWrappedAngle`. -/
@[simp, grind =]
lemma findWrappedAngle_apply (y1 y2 : ℝ) : findWrappedAngle y1 y2 = Real.arctan2 y2 y1 := rfl

/-- Values of `findWrappedAngle` lie in $(-\pi, \pi]$. -/
theorem findWrappedAngle_mem_Ioc (y1 y2 : ℝ) :
    findWrappedAngle y1 y2 ∈ Set.Ioc (-Real.pi) Real.pi :=
  Real.arctan2_mem_Ioc y2 y1

/-- Tangent identity for the wrapped angle when $y_1 \neq 0$:
$\cos(\mathrm{findWrappedAngle}(y_1, y_2)) \neq 0$ and
$\tan(\mathrm{findWrappedAngle}(y_1, y_2)) = y_2 / y_1$. -/
theorem tan_findWrappedAngle {y1 : ℝ} (hy1 : y1 ≠ 0) (y2 : ℝ) :
    Real.tan (findWrappedAngle y1 y2) = y2 / y1 := by
  let z : ℂ := (y1 : ℂ) + (y2 : ℂ) * Complex.I
  have hre : z.re = y1 := by simp [z]
  have him : z.im = y2 := by simp [z]
  have hz : z ≠ 0 := fun h ↦ hy1 (by simpa [hre] using congrArg Complex.re h)
  have hnorm : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  rw [findWrappedAngle_def, Real.arctan2_def]
  change Real.tan z.arg = y2 / y1
  rw [Real.tan_eq_sin_div_cos, Complex.sin_arg z, Complex.cos_arg hz, hre, him]
  field_simp [hy1, hnorm]

/-- Negated-angle tangent identity $\tan(-\mathrm{findWrappedAngle}(y_1, y_2)) = -y_2 / y_1$
for $y_1 \neq 0$. -/
theorem tan_findWrappedAngle_neg {y1 : ℝ} (hy1 : y1 ≠ 0) (y2 : ℝ) :
    Real.tan (-findWrappedAngle y1 y2) = -y2 / y1 := by
  rw [Real.tan_neg, tan_findWrappedAngle hy1 y2, neg_div]

/-- Negated second-argument tangent identity
$\tan(\mathrm{findWrappedAngle}(y_1, -y_2)) = -y_2 / y_1$ for $y_1 \neq 0$. -/
theorem tan_findWrappedAngle_neg_snd {y1 : ℝ} (hy1 : y1 ≠ 0) (y2 : ℝ) :
    Real.tan (findWrappedAngle y1 (-y2)) = -y2 / y1 :=
  tan_findWrappedAngle hy1 (-y2)

/-- Single step of $2\pi$-phase unwrapping: given previous unwrapped angle `uPrev` and next wrapped
angle `wNext`, adjust `wNext` by an integer multiple of $2\pi$ so the increment lies in
$(-\pi, \pi]$. -/
@[expose]
noncomputable def unwrapStep (uPrev wNext : ℝ) : ℝ :=
  uPrev + toIocMod (by positivity : (0 : ℝ) < 2 * Real.pi) (-Real.pi) (wNext - uPrev)

/-- Definitional unfolding of `unwrapStep`. -/
lemma unwrapStep_def (uPrev wNext : ℝ) :
    unwrapStep uPrev wNext =
      uPrev + toIocMod (by positivity : (0 : ℝ) < 2 * Real.pi) (-Real.pi) (wNext - uPrev) := rfl

/-- Evaluation formula for `unwrapStep`. -/
@[simp, grind =]
lemma unwrapStep_apply (uPrev wNext : ℝ) :
    unwrapStep uPrev wNext =
      uPrev + toIocMod (by positivity : (0 : ℝ) < 2 * Real.pi) (-Real.pi) (wNext - uPrev) := rfl

/-- Sequential $2\pi$-phase unwrapping of a sequence of wrapped angles `w : ℕ → ℝ`. -/
@[expose]
noncomputable def unwrapAngles (w : ℕ → ℝ) : ℕ → ℝ
  | 0 => w 0
  | k + 1 => unwrapStep (unwrapAngles w k) (w (k + 1))

/-- Base value `unwrapAngles w 0 = w 0`. -/
@[simp, grind =]
lemma unwrapAngles_zero (w : ℕ → ℝ) : unwrapAngles w 0 = w 0 := rfl

/-- Recursive step `unwrapAngles w (k + 1) = unwrapStep (unwrapAngles w k) (w (k + 1))`. -/
@[simp, grind =]
lemma unwrapAngles_succ (w : ℕ → ℝ) (k : ℕ) :
    unwrapAngles w (k + 1) = unwrapStep (unwrapAngles w k) (w (k + 1)) := rfl

/-- Every consecutive increment of `unwrapAngles w` lies in the half-open interval $(-\pi, \pi]$. -/
theorem unwrapAngles_increment_mem (w : ℕ → ℝ) (k : ℕ) :
    unwrapAngles w (k + 1) - unwrapAngles w k ∈ Set.Ioc (-Real.pi) Real.pi := by
  rw [unwrapAngles_succ, unwrapStep_def, add_sub_cancel_left]
  simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using
    toIocMod_mem_Ioc two_pi_pos (-Real.pi) (w (k + 1) - unwrapAngles w k)

private lemma unwrapStep_eq_of_sub_mem_Ioc {uPrev wNext θNext : ℝ}
    (hmod : ∃ m : ℤ, wNext = θNext + (m : ℝ) * (2 * Real.pi))
    (hdiff : θNext - uPrev ∈ Set.Ioc (-Real.pi) Real.pi) :
    unwrapStep uPrev wNext = θNext := by
  obtain ⟨m, hm⟩ := hmod
  have hmem : θNext - uPrev ∈ Set.Ioc (-Real.pi) (-Real.pi + 2 * Real.pi) := by
    simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using hdiff
  have hquot : wNext - uPrev = (θNext - uPrev) + m • (2 * Real.pi) := by
    rw [zsmul_eq_mul, hm]; ring
  rw [unwrapStep_def, (toIocMod_eq_iff two_pi_pos).mpr ⟨hmem, m, hquot⟩, add_sub_cancel]

/-- Finite-horizon exact phase unwrapping recovery: if `w` agrees with `phi` modulo $2\pi$ up to
index `N`, matches at `0`, and consecutive differences satisfy `|phi (k + 1) - phi k| < π`, then
`unwrapAngles w k = phi k` for all `k ≤ N`. -/
theorem unwrapAngles_recover_le {w phi : ℕ → ℝ} {N : ℕ}
    (h0 : w 0 = phi 0)
    (hmod : ∀ k ≤ N, ∃ m : ℤ, w k = phi k + (m : ℝ) * (2 * Real.pi))
    (hstep : ∀ k < N, |phi (k + 1) - phi k| < Real.pi) :
    ∀ k ≤ N, unwrapAngles w k = phi k := by
  intro k hk
  induction k with
  | zero => exact h0
  | succ j ih =>
    have hjN : j < N := Nat.lt_of_succ_le hk
    rw [unwrapAngles_succ, ih hjN.le]
    have habs := abs_lt.mp (hstep j hjN)
    exact unwrapStep_eq_of_sub_mem_Ioc (hmod (j + 1) hk) ⟨habs.1, habs.2.le⟩

/-- Exact phase unwrapping recovery: if `w` agrees with `phi` modulo $2\pi$ at every index,
matches at `0`, and `|phi (k + 1) - phi k| < π` for all `k : ℕ`, then `unwrapAngles w k = phi k`
for every `k : ℕ`. -/
theorem unwrapAngles_recover {w phi : ℕ → ℝ}
    (h0 : w 0 = phi 0)
    (hmod : ∀ k : ℕ, ∃ m : ℤ, w k = phi k + (m : ℝ) * (2 * Real.pi))
    (hstep : ∀ k : ℕ, |phi (k + 1) - phi k| < Real.pi) (k : ℕ) :
    unwrapAngles w k = phi k :=
  unwrapAngles_recover_le h0 (fun j _ ↦ hmod j) (fun j _ ↦ hstep j) k le_rfl

/-- Extract and unwrap the scaled phase
$\phi_k = \varepsilon \cdot \mathrm{Unwrap}(\mathrm{arctan2}(y_{2,k}, y_{1,k}))$
from a Cartesian trajectory `(y1, y2)` and scale parameter `eps`. -/
@[expose]
noncomputable def findPhi (y1 y2 : ℕ → ℝ) (eps : ℝ) (k : ℕ) : ℝ :=
  eps * unwrapAngles (fun j ↦ findWrappedAngle (y1 j) (y2 j)) k

/-- Definitional unfolding of `findPhi`. -/
lemma findPhi_def (y1 y2 : ℕ → ℝ) (eps : ℝ) :
    findPhi y1 y2 eps = fun k ↦ eps * unwrapAngles (fun j ↦ findWrappedAngle (y1 j) (y2 j)) k :=
  rfl

/-- Evaluation formula for `findPhi`. -/
@[simp, grind =]
lemma findPhi_apply (y1 y2 : ℕ → ℝ) (eps : ℝ) (k : ℕ) :
    findPhi y1 y2 eps k = eps * unwrapAngles (fun j ↦ findWrappedAngle (y1 j) (y2 j)) k := rfl

private lemma findWrappedAngle_polar_mod {r θ : ℝ} (hr : 0 < r) :
    ∃ m : ℤ, findWrappedAngle (r * Real.cos θ) (r * Real.sin θ) = θ + (m : ℝ) * (2 * Real.pi) := by
  let θw : ℝ := toIocMod two_pi_pos (-Real.pi) θ
  let q : ℤ := toIocDiv two_pi_pos (-Real.pi) θ
  have hmem : θw ∈ Set.Ioc (-Real.pi) Real.pi := by
    simpa [θw, show -Real.pi + 2 * Real.pi = Real.pi by ring] using
      toIocMod_mem_Ioc two_pi_pos (-Real.pi) θ
  have hdecomp : θ = θw + (q : ℝ) * (2 * Real.pi) := by
    have h := (toIocMod_add_toIocDiv_zsmul two_pi_pos (-Real.pi) θ).symm
    rwa [zsmul_eq_mul] at h
  refine ⟨-q, ?_⟩
  rw [findWrappedAngle_def,
    show Real.cos θ = Real.cos θw by rw [hdecomp, Real.cos_add_int_mul_two_pi],
    show Real.sin θ = Real.sin θw by rw [hdecomp, Real.sin_add_int_mul_two_pi],
    Real.arctan2_mul_sin_cos hr hmem]
  push_cast; linarith

/-- Exact polar phase recovery up to initial branch offset: for any positive amplitude sequence
`a k > 0`, scale `eps > 0`, and phase sequence `phi` with `|phi (k + 1) - phi k| < eps * π`,
the difference `findPhi ... k - findPhi ... 0` equals `phi k - phi 0` for all `k : ℕ`. -/
theorem findPhi_polar_recover_sub {a phi : ℕ → ℝ} {eps : ℝ}
    (heps : 0 < eps) (ha : ∀ k : ℕ, 0 < a k)
    (hstep : ∀ k : ℕ, |phi (k + 1) - phi k| < eps * Real.pi) (k : ℕ) :
    findPhi (fun j ↦ Real.sqrt 2 * a j * Real.cos (phi j / eps))
        (fun j ↦ Real.sqrt 2 * a j * Real.sin (phi j / eps)) eps k -
      findPhi (fun j ↦ Real.sqrt 2 * a j * Real.cos (phi j / eps))
        (fun j ↦ Real.sqrt 2 * a j * Real.sin (phi j / eps)) eps 0 =
      phi k - phi 0 := by
  let y1 : ℕ → ℝ := fun j ↦ Real.sqrt 2 * a j * Real.cos (phi j / eps)
  let y2 : ℕ → ℝ := fun j ↦ Real.sqrt 2 * a j * Real.sin (phi j / eps)
  let w : ℕ → ℝ := fun j ↦ findWrappedAngle (y1 j) (y2 j)
  have hr : ∀ j : ℕ, 0 < Real.sqrt 2 * a j :=
    fun j ↦ mul_pos (Real.sqrt_pos.mpr zero_lt_two) (ha j)
  obtain ⟨m₀, hm₀⟩ := findWrappedAngle_polar_mod (θ := phi 0 / eps) (hr 0)
  let θshift : ℕ → ℝ := fun j ↦ phi j / eps + (m₀ : ℝ) * (2 * Real.pi)
  have hmod : ∀ j : ℕ, ∃ m : ℤ, w j = θshift j + (m : ℝ) * (2 * Real.pi) := fun j ↦ by
    obtain ⟨mj, hmj⟩ := findWrappedAngle_polar_mod (θ := phi j / eps) (hr j)
    exact ⟨mj - m₀, by dsimp only [w, y1, y2, θshift]; push_cast; linarith⟩
  have hθstep : ∀ j : ℕ, |θshift (j + 1) - θshift j| < Real.pi := fun j ↦ by
    rw [show θshift (j + 1) - θshift j = (phi (j + 1) - phi j) / eps by dsimp only [θshift]; ring,
      abs_div, abs_of_pos heps, div_lt_iff₀ heps, mul_comm]
    exact hstep j
  have hunwrap := unwrapAngles_recover hm₀ hmod hθstep
  change eps * unwrapAngles w k - eps * unwrapAngles w 0 = phi k - phi 0
  rw [hunwrap k, hunwrap 0]
  dsimp only [θshift]; field_simp [heps.ne']; ring

/-- Exact polar phase recovery: when `phi 0 / eps ∈ (-π, π]` and `|phi (k + 1) - phi k| < eps * π`
for all `k : ℕ` (with `eps > 0` and `a k > 0`), `findPhi` recovers `phi k` identically for every
`k : ℕ`. -/
theorem findPhi_polar_recover {a phi : ℕ → ℝ} {eps : ℝ}
    (heps : 0 < eps) (ha : ∀ k : ℕ, 0 < a k)
    (h0 : phi 0 / eps ∈ Set.Ioc (-Real.pi) Real.pi)
    (hstep : ∀ k : ℕ, |phi (k + 1) - phi k| < eps * Real.pi) (k : ℕ) :
    findPhi (fun j ↦ Real.sqrt 2 * a j * Real.cos (phi j / eps))
        (fun j ↦ Real.sqrt 2 * a j * Real.sin (phi j / eps)) eps k = phi k := by
  have hsub := findPhi_polar_recover_sub heps ha hstep k
  have hr0 : 0 < Real.sqrt 2 * a 0 := mul_pos (Real.sqrt_pos.mpr zero_lt_two) (ha 0)
  have hphi0 :
      findPhi (fun j ↦ Real.sqrt 2 * a j * Real.cos (phi j / eps))
          (fun j ↦ Real.sqrt 2 * a j * Real.sin (phi j / eps)) eps 0 = phi 0 := by
    rw [findPhi_apply, unwrapAngles_zero, findWrappedAngle_apply,
      Real.arctan2_mul_sin_cos hr0 h0, mul_div_cancel₀ _ heps.ne']
  linarith

end AmplitudePhase

/-! ### Linear Least-Squares Fitting and Explicit Euler Connection -/

section LinearLeastSquares

/-- Design matrix $A \in \mathbb{R}^{M \times 2}$ with first column $1$ and second column `t` for
fitting the affine model $y_j \approx c_0 + c_1 t_j$. -/
@[expose]
def linearDesignMatrix {M : ℕ} (t : Fin M → ℝ) : Matrix (Fin M) (Fin 2) ℝ :=
  Matrix.of fun j k ↦ if k = 0 then 1 else t j

/-- Definitional unfolding of `linearDesignMatrix`. -/
lemma linearDesignMatrix_def {M : ℕ} (t : Fin M → ℝ) :
    linearDesignMatrix t = Matrix.of fun j k ↦ if k = 0 then 1 else t j := rfl

/-- First column entry `(linearDesignMatrix t) j 0 = 1`. -/
@[simp, grind =]
lemma linearDesignMatrix_apply_zero {M : ℕ} (t : Fin M → ℝ) (j : Fin M) :
    linearDesignMatrix t j 0 = 1 := rfl

/-- Second column entry `(linearDesignMatrix t) j 1 = t j`. -/
@[simp, grind =]
lemma linearDesignMatrix_apply_one {M : ℕ} (t : Fin M → ℝ) (j : Fin M) :
    linearDesignMatrix t j 1 = t j := rfl

/-- Predicate stating that intercept `c₀` and slope `c₁` form a Euclidean linear least-squares fit
for data `(t, y)` with respect to `linearDesignMatrix t`. -/
@[expose]
def IsLinearLeastSquaresFit {M : ℕ} (t y : Fin M → ℝ) (c₀ c₁ : ℝ) : Prop :=
  (linearDesignMatrix t).IsLeastSquaresSol (WithLp.toLp 2 y) (WithLp.toLp 2 ![c₀, c₁])

/-- Definitional unfolding of `IsLinearLeastSquaresFit`. -/
lemma isLinearLeastSquaresFit_def {M : ℕ} (t y : Fin M → ℝ) (c₀ c₁ : ℝ) :
    IsLinearLeastSquaresFit t y c₀ c₁ =
      (linearDesignMatrix t).IsLeastSquaresSol (WithLp.toLp 2 y) (WithLp.toLp 2 ![c₀, c₁]) := rfl

/-- Characterization of `IsLinearLeastSquaresFit` in terms of `Matrix.IsLeastSquaresSol`. -/
@[simp, grind =]
lemma isLinearLeastSquaresFit_iff {M : ℕ} (t y : Fin M → ℝ) (c₀ c₁ : ℝ) :
    IsLinearLeastSquaresFit t y c₀ c₁ ↔
      (linearDesignMatrix t).IsLeastSquaresSol (WithLp.toLp 2 y) (WithLp.toLp 2 ![c₀, c₁]) :=
  Iff.rfl

/-- Arithmetic sample mean $\bar{x} = \frac{1}{M} \sum_{j=0}^{M-1} x_j$ (`0` when `M = 0`). -/
@[expose]
noncomputable def sampleMean {M : ℕ} (x : Fin M → ℝ) : ℝ := (∑ j : Fin M, x j) / (M : ℝ)

/-- Definitional unfolding of `sampleMean`. -/
lemma sampleMean_def {M : ℕ} (x : Fin M → ℝ) : sampleMean x = (∑ j : Fin M, x j) / (M : ℝ) := rfl

/-- Centered sum of squares $S_{tt} = \sum_{j=0}^{M-1} (t_j - \bar{t})^2$. -/
@[expose]
noncomputable def linearFitVariance {M : ℕ} (t : Fin M → ℝ) : ℝ :=
  ∑ j : Fin M, (t j - sampleMean t) ^ 2

/-- Definitional unfolding of `linearFitVariance`. -/
lemma linearFitVariance_def {M : ℕ} (t : Fin M → ℝ) :
    linearFitVariance t = ∑ j : Fin M, (t j - sampleMean t) ^ 2 := rfl

/-- The centered sum of squares `linearFitVariance t` is always non-negative. -/
theorem linearFitVariance_nonneg {M : ℕ} (t : Fin M → ℝ) : 0 ≤ linearFitVariance t := by
  rw [linearFitVariance_def]
  exact Finset.sum_nonneg fun j _ ↦ sq_nonneg (t j - sampleMean t)

/-- Centered cross-product sum $S_{ty} = \sum_{j=0}^{M-1} (t_j - \bar{t})(y_j - \bar{y})$. -/
@[expose]
noncomputable def linearFitCovariance {M : ℕ} (t y : Fin M → ℝ) : ℝ :=
  ∑ j : Fin M, (t j - sampleMean t) * (y j - sampleMean y)

/-- Definitional unfolding of `linearFitCovariance`. -/
lemma linearFitCovariance_def {M : ℕ} (t y : Fin M → ℝ) :
    linearFitCovariance t y = ∑ j : Fin M, (t j - sampleMean t) * (y j - sampleMean y) := rfl

/-- Ordinary least-squares slope $c_1 = S_{ty} / S_{tt}$. -/
@[expose]
noncomputable def linearFitSlope {M : ℕ} (t y : Fin M → ℝ) : ℝ :=
  linearFitCovariance t y / linearFitVariance t

/-- Definitional unfolding of `linearFitSlope`. -/
lemma linearFitSlope_def {M : ℕ} (t y : Fin M → ℝ) :
    linearFitSlope t y = linearFitCovariance t y / linearFitVariance t := rfl

/-- Ordinary least-squares intercept $c_0 = \bar{y} - c_1 \bar{t}$. -/
@[expose]
noncomputable def linearFitIntercept {M : ℕ} (t y : Fin M → ℝ) : ℝ :=
  sampleMean y - linearFitSlope t y * sampleMean t

/-- Definitional unfolding of `linearFitIntercept`. -/
lemma linearFitIntercept_def {M : ℕ} (t y : Fin M → ℝ) :
    linearFitIntercept t y = sampleMean y - linearFitSlope t y * sampleMean t := rfl

/-- Normal equations characterization of `IsLinearLeastSquaresFit`. -/
theorem isLinearLeastSquaresFit_iff_normal_eq {M : ℕ} (t y : Fin M → ℝ) (c₀ c₁ : ℝ) :
    IsLinearLeastSquaresFit t y c₀ c₁ ↔
      (M : ℝ) * c₀ + (∑ j : Fin M, t j) * c₁ = ∑ j : Fin M, y j ∧
        (∑ j : Fin M, t j) * c₀ + (∑ j : Fin M, t j ^ 2) * c₁ = ∑ j : Fin M, t j * y j := by
  rw [isLinearLeastSquaresFit_iff, Matrix.isLeastSquaresSol_iff_normal_mulVec,
    funext_iff, Fin.forall_fin_two]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
    star_trivial, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    linearDesignMatrix_apply_zero, linearDesignMatrix_apply_one]
  have h00 : (∑ x : Fin M, (1 : ℝ)) = (M : ℝ) := by simp
  have h11 : (∑ x : Fin M, t x * t x) = ∑ x : Fin M, t x ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [one_mul, mul_one, h00, h11]

private lemma sum_sub_sampleMean {M : ℕ} (x : Fin M → ℝ) (hM : 0 < M) :
    ∑ j : Fin M, (x j - sampleMean x) = 0 := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    sampleMean_def, mul_div_cancel₀ _ hM_ne, sub_self]

private lemma linearFitVariance_eq_sum_sq_sub {M : ℕ} (t : Fin M → ℝ) (hM : 0 < M) :
    linearFitVariance t = (∑ j : Fin M, t j ^ 2) - (∑ j : Fin M, t j) * sampleMean t := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hsum_t : (M : ℝ) * sampleMean t = ∑ j : Fin M, t j := by
    rw [sampleMean_def, mul_div_cancel₀ _ hM_ne]
  rw [linearFitVariance_def]
  calc
    ∑ j : Fin M, (t j - sampleMean t) ^ 2
        = ∑ j : Fin M, (t j ^ 2 - 2 * sampleMean t * t j + sampleMean t ^ 2) :=
          Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (∑ j : Fin M, t j ^ 2) - 2 * sampleMean t * (∑ j : Fin M, t j) +
          (M : ℝ) * sampleMean t ^ 2 := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (∑ j : Fin M, t j ^ 2) - (∑ j : Fin M, t j) * sampleMean t := by
          rw [show (M : ℝ) * sampleMean t ^ 2 = ((M : ℝ) * sampleMean t) * sampleMean t by ring,
            hsum_t]; ring

private lemma linearFitCovariance_eq_sum_mul_sub {M : ℕ} (t y : Fin M → ℝ) (hM : 0 < M) :
    linearFitCovariance t y = (∑ j : Fin M, t j * y j) - (∑ j : Fin M, t j) * sampleMean y := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hsum_y : ∑ j : Fin M, y j = (M : ℝ) * sampleMean y := by
    rw [sampleMean_def, mul_div_cancel₀ _ hM_ne]
  rw [linearFitCovariance_def]
  calc
    ∑ j : Fin M, (t j - sampleMean t) * (y j - sampleMean y)
        = ∑ j : Fin M, (t j * y j - sampleMean y * t j - sampleMean t * y j +
            sampleMean t * sampleMean y) :=
          Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (∑ j : Fin M, t j * y j) - sampleMean y * (∑ j : Fin M, t j) -
          sampleMean t * (∑ j : Fin M, y j) + (M : ℝ) * (sampleMean t * sampleMean y) := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ = (∑ j : Fin M, t j * y j) - (∑ j : Fin M, t j) * sampleMean y := by rw [hsum_y]; ring

private lemma isLinearLeastSquaresFit_iff_centered_of_pos {M : ℕ} (t y : Fin M → ℝ)
    (c₀ c₁ : ℝ) (hM : 0 < M) :
    IsLinearLeastSquaresFit t y c₀ c₁ ↔
      c₀ + c₁ * sampleMean t = sampleMean y ∧
        c₁ * linearFitVariance t = linearFitCovariance t y := by
  rw [isLinearLeastSquaresFit_iff_normal_eq, linearFitVariance_eq_sum_sq_sub t hM,
    linearFitCovariance_eq_sum_mul_sub t y hM]
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hsum_t : ∑ j : Fin M, t j = (M : ℝ) * sampleMean t := by
    rw [sampleMean_def, mul_div_cancel₀ _ hM_ne]
  have hsum_y : ∑ j : Fin M, y j = (M : ℝ) * sampleMean y := by
    rw [sampleMean_def, mul_div_cancel₀ _ hM_ne]
  constructor
  · rintro ⟨heq1, heq2⟩
    have hc0 : c₀ + c₁ * sampleMean t = sampleMean y := by
      apply mul_left_cancel₀ hM_ne
      calc
        (M : ℝ) * (c₀ + c₁ * sampleMean t)
            = (M : ℝ) * c₀ + ((M : ℝ) * sampleMean t) * c₁ := by ring
        _ = (M : ℝ) * c₀ + (∑ j : Fin M, t j) * c₁ := by rw [hsum_t]
        _ = ∑ j : Fin M, y j := heq1
        _ = (M : ℝ) * sampleMean y := hsum_y
    refine ⟨hc0, ?_⟩
    rw [eq_sub_of_add_eq hc0] at heq2; linarith
  · rintro ⟨hc0, hc1⟩
    refine ⟨?_, ?_⟩
    · calc
        (M : ℝ) * c₀ + (∑ j : Fin M, t j) * c₁
            = (M : ℝ) * (c₀ + c₁ * sampleMean t) := by rw [hsum_t]; ring
        _ = (M : ℝ) * sampleMean y := by rw [hc0]
        _ = ∑ j : Fin M, y j := hsum_y.symm
    · rw [eq_sub_of_add_eq hc0]; linarith

private lemma pos_card_of_pos_variance {M : ℕ} {t : Fin M → ℝ}
    (hvar : 0 < linearFitVariance t) : 0 < M := by
  by_contra hM
  have hM0 : M = 0 := Nat.eq_zero_of_not_pos hM
  subst hM0; simp [linearFitVariance_def] at hvar

/-- When `0 < linearFitVariance t`, the pair `(linearFitIntercept t y, linearFitSlope t y)`
is a Euclidean linear least-squares fit for `(t, y)`. -/
theorem isLinearLeastSquaresFit_of_pos_variance {M : ℕ} {t y : Fin M → ℝ}
    (hvar : 0 < linearFitVariance t) :
    IsLinearLeastSquaresFit t y (linearFitIntercept t y) (linearFitSlope t y) := by
  have hM : 0 < M := pos_card_of_pos_variance hvar
  rw [isLinearLeastSquaresFit_iff_centered_of_pos t y _ _ hM]
  exact ⟨by rw [linearFitIntercept_def]; ring,
    by rw [linearFitSlope_def, div_mul_cancel₀ _ hvar.ne']⟩

/-- Whenever two time nodes `t j₁ ≠ t j₂` are distinct, `0 < linearFitVariance t`. -/
theorem linearFitVariance_pos_of_ne {M : ℕ} {t : Fin M → ℝ}
    (hne : ∃ j₁ j₂ : Fin M, t j₁ ≠ t j₂) : 0 < linearFitVariance t := by
  obtain ⟨j₁, j₂, hne⟩ := hne
  have hdiff_ne : (t j₁ - sampleMean t) - (t j₂ - sampleMean t) ≠ 0 := fun h ↦ hne (by linarith)
  have hterm_pos : ∃ j₀ : Fin M, 0 < (t j₀ - sampleMean t) ^ 2 := by
    by_cases h1 : t j₁ - sampleMean t = 0
    · exact ⟨j₂, sq_pos_of_ne_zero fun h2 ↦ hdiff_ne (by rw [h1, h2, sub_zero])⟩
    · exact ⟨j₁, sq_pos_of_ne_zero h1⟩
  obtain ⟨j₀, hj₀⟩ := hterm_pos
  rw [linearFitVariance_def]
  exact lt_of_lt_of_le hj₀
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (t j - sampleMean t)) (Finset.mem_univ j₀))

/-- Uniqueness of the linear least-squares fit when `0 < linearFitVariance t`. -/
theorem eq_linearFit_of_isLinearLeastSquaresFit {M : ℕ} {t y : Fin M → ℝ} {c₀ c₁ : ℝ}
    (hvar : 0 < linearFitVariance t) (hfit : IsLinearLeastSquaresFit t y c₀ c₁) :
    c₀ = linearFitIntercept t y ∧ c₁ = linearFitSlope t y := by
  have hM : 0 < M := pos_card_of_pos_variance hvar
  rw [isLinearLeastSquaresFit_iff_centered_of_pos t y c₀ c₁ hM] at hfit
  have hc1 : c₁ = linearFitSlope t y := by
    rw [linearFitSlope_def, eq_div_iff hvar.ne']; exact hfit.2
  refine ⟨?_, hc1⟩
  rw [linearFitIntercept_def, ← hc1]; exact eq_sub_of_add_eq hfit.1

/-- Existence and uniqueness (`∃!`) of the linear least-squares fit whenever `t` takes at least
two distinct values. -/
theorem existsUnique_isLinearLeastSquaresFit {M : ℕ} (t y : Fin M → ℝ)
    (hne : ∃ j₁ j₂ : Fin M, t j₁ ≠ t j₂) :
    ∃! p : ℝ × ℝ, IsLinearLeastSquaresFit t y p.1 p.2 := by
  have hvar : 0 < linearFitVariance t := linearFitVariance_pos_of_ne hne
  refine ⟨(linearFitIntercept t y, linearFitSlope t y),
    isLinearLeastSquaresFit_of_pos_variance hvar, ?_⟩
  rintro ⟨c₀, c₁⟩ hfit
  obtain ⟨hc0, hc1⟩ := eq_linearFit_of_isLinearLeastSquaresFit hvar hfit
  exact Prod.ext hc0 hc1

/-- Exactness of linear least-squares fitting on affine data `y j = a + b * t j`. -/
theorem linearFit_affine_exact {M : ℕ} {t : Fin M → ℝ}
    (hvar : 0 < linearFitVariance t) (a b : ℝ) :
    linearFitSlope t (fun j ↦ a + b * t j) = b ∧
      linearFitIntercept t (fun j ↦ a + b * t j) = a := by
  have hM : 0 < M := pos_card_of_pos_variance hvar
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hmean : sampleMean (fun j ↦ a + b * t j) = a + b * sampleMean t := by
    rw [sampleMean_def, sampleMean_def]
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hM_ne]
  have hcov : linearFitCovariance t (fun j ↦ a + b * t j) = b * linearFitVariance t := by
    rw [linearFitCovariance_def, linearFitVariance_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hmean]; ring
  have hslope : linearFitSlope t (fun j ↦ a + b * t j) = b := by
    rw [linearFitSlope_def, hcov, mul_div_cancel_right₀ _ hvar.ne']
  refine ⟨hslope, ?_⟩
  rw [linearFitIntercept_def, hslope, hmean]; ring

private lemma abs_derivWithin_sub_le_of_contDiffOn {f : ℝ → ℝ} {t₀ L M₂ : ℝ}
    (hL : 0 < L) (hf : ContDiffOn ℝ 2 f (Set.Icc t₀ (t₀ + L)))
    (hM₂ : ∀ s ∈ Set.Icc t₀ (t₀ + L), |iteratedDerivWithin 2 f (Set.Icc t₀ (t₀ + L)) s| ≤ M₂)
    {a x : ℝ} (ha : a ∈ Set.Icc t₀ (t₀ + L)) (hx : x ∈ Set.Icc t₀ (t₀ + L)) :
    |iteratedDerivWithin 1 f (Set.Icc t₀ (t₀ + L)) x -
        iteratedDerivWithin 1 f (Set.Icc t₀ (t₀ + L)) a| ≤ M₂ * |x - a| := by
  let I : Set ℝ := Set.Icc t₀ (t₀ + L)
  have hU : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by linarith)
  have hdiff1 : DifferentiableOn ℝ (iteratedDerivWithin 1 f I) I :=
    hf.differentiableOn_iteratedDerivWithin (by norm_num) hU
  have hbound : ∀ y ∈ I, ‖derivWithin (iteratedDerivWithin 1 f I) I y‖ ≤ M₂ := fun y hy ↦ by
    rw [← iteratedDerivWithin_succ, Real.norm_eq_abs]; exact hM₂ y hy
  simpa [Real.norm_eq_abs] using
    (convex_Icc t₀ (t₀ + L)).norm_image_sub_le_of_norm_derivWithin_le hdiff1 hbound ha hx

private lemma abs_sub_linear_taylor_le {f : ℝ → ℝ} {t₀ L M₂ : ℝ}
    (hL : 0 < L) (hf : ContDiffOn ℝ 2 f (Set.Icc t₀ (t₀ + L)))
    (hM₂ : ∀ s ∈ Set.Icc t₀ (t₀ + L), |iteratedDerivWithin 2 f (Set.Icc t₀ (t₀ + L)) s| ≤ M₂)
    {a x : ℝ} (ha : a ∈ Set.Icc t₀ (t₀ + L)) (hx : x ∈ Set.Icc t₀ (t₀ + L)) :
    |f x - f a - (x - a) * iteratedDerivWithin 1 f (Set.Icc t₀ (t₀ + L)) a| ≤
      M₂ * (x - a) ^ 2 / 2 := by
  let I : Set ℝ := Set.Icc t₀ (t₀ + L)
  let f₁ : ℝ → ℝ := iteratedDerivWithin 1 f I
  let γ : ℝ → ℝ := fun s ↦ a + s * (x - a)
  let h : ℝ → ℝ := fun s ↦ f (γ s) - f a - s * (x - a) * f₁ a
  let B : ℝ → ℝ := fun s ↦ M₂ * (x - a) ^ 2 * s ^ 2 / 2
  have hγ_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∈ I := fun s hs ↦ by
    rw [show γ s = (1 - s) • a + s • x by dsimp only [γ, smul_eq_mul]; ring]
    exact (convex_Icc t₀ (t₀ + L)) ha hx (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
  have hh_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt h ((x - a) * (f₁ (γ s) - f₁ a)) (Set.Icc (0 : ℝ) 1) s := fun s hs ↦ by
    have hf_d : HasDerivWithinAt f (f₁ (γ s)) I (γ s) := by
      dsimp only [f₁]; rw [iteratedDerivWithin_one]
      exact (hf.differentiableOn (by norm_num) (γ s) (hγ_mem s hs)).hasDerivWithinAt
    have hγ_d : HasDerivWithinAt γ (x - a) (Set.Icc (0 : ℝ) 1) s := by
      simpa [γ] using ((hasDerivWithinAt_id s (Set.Icc (0 : ℝ) 1)).mul_const (x - a)).const_add a
    have hsub_d : HasDerivWithinAt (fun u : ℝ ↦ u * (x - a) * f₁ a) ((x - a) * f₁ a)
        (Set.Icc (0 : ℝ) 1) s := by
      simpa using ((hasDerivWithinAt_id s (Set.Icc (0 : ℝ) 1)).mul_const (x - a)).mul_const (f₁ a)
    exact (((hf_d.comp s hγ_d hγ_mem).sub_const (f a)).sub hsub_d).congr_deriv (by ring)
  have hB_deriv : ∀ s : ℝ, HasDerivAt B (M₂ * (x - a) ^ 2 * s) s := fun s ↦
    (((hasDerivAt_pow 2 s).const_mul (M₂ * (x - a) ^ 2)).div_const 2).congr_deriv (by ring)
  have hle : ∀ s ∈ Set.Ico (0 : ℝ) 1, ‖(x - a) * (f₁ (γ s) - f₁ a)‖ ≤ M₂ * (x - a) ^ 2 * s := by
    intro s hs; rw [Real.norm_eq_abs, abs_mul]
    have hd := abs_derivWithin_sub_le_of_contDiffOn hL hf hM₂ ha
      (hγ_mem s (Set.Ico_subset_Icc_self hs))
    have hγ_sub : |γ s - a| = s * |x - a| := by
      rw [show γ s - a = s * (x - a) by dsimp only [γ]; ring, abs_mul, abs_of_nonneg hs.1]
    rw [hγ_sub] at hd
    calc
      |x - a| * |f₁ (γ s) - f₁ a| ≤ |x - a| * (M₂ * (s * |x - a|)) :=
        mul_le_mul_of_nonneg_left hd (abs_nonneg _)
      _ = M₂ * (x - a) ^ 2 * s := by rw [← sq_abs (x - a)]; ring
  have hbound := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun s hs ↦ (hh_deriv s hs).continuousWithinAt)
    (fun s hs ↦ (hh_deriv s (Set.Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs))
    (by simp [h, B, γ]) hB_deriv hle ⟨zero_le_one, le_rfl⟩
  rw [show ‖h 1‖ = |f x - f a - (x - a) * f₁ a| by simp [h, γ, Real.norm_eq_abs],
    show B 1 = M₂ * (x - a) ^ 2 / 2 by simp [B]] at hbound
  exact hbound

private lemma sampleMean_mem_Icc {M : ℕ} {t : Fin M → ℝ} {a b : ℝ}
    (hM : 0 < M) (ht : ∀ j : Fin M, t j ∈ Set.Icc a b) : sampleMean t ∈ Set.Icc a b := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hlo : (M : ℝ) * a ≤ ∑ j : Fin M, t j := by
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ (ht j).1
  have hhi : ∑ j : Fin M, t j ≤ (M : ℝ) * b := by
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ (ht j).2
  rw [sampleMean_def, Set.mem_Icc, le_div_iff₀ hM_pos, div_le_iff₀ hM_pos]
  exact ⟨by linarith, by linarith⟩

/-- Quantitative $\mathcal{O}(L^2 + L \Delta T)$ Taylor-expansion error bound comparing an
extrapolated linear least-squares fit of `f` on `[t₀, t₀ + L]` evaluated at `t_next` against the
explicit Euler update `f t₀ + (t_next - t₀) * deriv f t₀`. -/
theorem abs_linearFit_extrapolate_sub_euler_le {M : ℕ} {f : ℝ → ℝ}
    {t : Fin M → ℝ} {t₀ L M₂ t_next : ℝ}
    (hL : 0 < L) (hvar : 0 < linearFitVariance t)
    (ht : ∀ j : Fin M, t j ∈ Set.Icc t₀ (t₀ + L))
    (hf : ContDiffOn ℝ 2 f (Set.Icc t₀ (t₀ + L))) (hf0 : DifferentiableAt ℝ f t₀)
    (hM₂ : ∀ s ∈ Set.Icc t₀ (t₀ + L), |iteratedDerivWithin 2 f (Set.Icc t₀ (t₀ + L)) s| ≤ M₂) :
    |(linearFitIntercept t (fun j ↦ f (t j)) +
        linearFitSlope t (fun j ↦ f (t j)) * t_next) -
      (f t₀ + (t_next - t₀) * deriv f t₀)| ≤
      (5 / 2 : ℝ) * M₂ * L ^ 2 + (3 / 2 : ℝ) * M₂ * L * |t_next - t₀| := by
  have hM : 0 < M := pos_card_of_pos_variance hvar
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let I : Set ℝ := Set.Icc t₀ (t₀ + L)
  have hU : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by linarith)
  let tbar : ℝ := sampleMean t
  have htbar_mem : tbar ∈ I := sampleMean_mem_Icc hM ht
  have ht0_mem : t₀ ∈ I := ⟨le_rfl, by linarith⟩
  let f₁ : ℝ → ℝ := iteratedDerivWithin 1 f I
  have hf1_t0 : f₁ t₀ = deriv f t₀ := by
    dsimp only [f₁]; rw [iteratedDerivWithin_one]; exact hf0.derivWithin (hU t₀ ht0_mem)
  have hM₂_nn : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ t₀ ht0_mem)
  let r : Fin M → ℝ := fun j ↦ f (t j) - (f tbar - tbar * f₁ tbar + f₁ tbar * t j)
  have hr_bound : ∀ j : Fin M, |r j| ≤ M₂ * (t j - tbar) ^ 2 / 2 := fun j ↦ by
    rw [show r j = f (t j) - f tbar - (t j - tbar) * f₁ tbar by dsimp only [r]; ring]
    exact abs_sub_linear_taylor_le hL hf hM₂ htbar_mem (ht j)
  have ht_sub_le : ∀ j : Fin M, |t j - tbar| ≤ L := fun j ↦
    abs_le.mpr ⟨by linarith [(ht j).1, htbar_mem.2], by linarith [(ht j).2, htbar_mem.1]⟩
  have hr_L_bound : ∀ j : Fin M, |r j| ≤ M₂ * L ^ 2 / 2 := fun j ↦ by
    have hsq : (t j - tbar) ^ 2 ≤ L ^ 2 := by
      rw [← sq_abs (t j - tbar)]
      exact sq_le_sq' (by linarith [abs_nonneg (t j - tbar), ht_sub_le j]) (ht_sub_le j)
    exact (hr_bound j).trans (by gcongr)
  have hmean_y : sampleMean (fun j ↦ f (t j)) = f tbar + sampleMean r := by
    have hsplit : (fun j : Fin M ↦ f (t j)) =
        fun j ↦ (f tbar - tbar * f₁ tbar + f₁ tbar * t j) + r j := by ext j; dsimp only [r]; ring
    rw [hsplit, sampleMean_def, sampleMean_def]
    simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hsum_t : ∑ j : Fin M, t j = (M : ℝ) * tbar := by
      dsimp only [tbar]; rw [sampleMean_def, mul_div_cancel₀ _ hM_pos.ne']
    rw [hsum_t]; field_simp [hM_pos.ne']; ring
  have hcov_r : linearFitCovariance t r = ∑ j : Fin M, (t j - tbar) * r j := by
    rw [linearFitCovariance_def]
    have hsum_zero : (∑ j : Fin M, (t j - tbar)) * sampleMean r = 0 := by
      rw [sum_sub_sampleMean t hM, zero_mul]
    calc
      ∑ j : Fin M, (t j - tbar) * (r j - sampleMean r)
          = ∑ j : Fin M, ((t j - tbar) * r j - (t j - tbar) * sampleMean r) :=
            Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (∑ j : Fin M, (t j - tbar) * r j) - (∑ j : Fin M, (t j - tbar)) * sampleMean r := by
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ = ∑ j : Fin M, (t j - tbar) * r j := by rw [hsum_zero, sub_zero]
  have hcov_y : linearFitCovariance t (fun j ↦ f (t j)) =
      f₁ tbar * linearFitVariance t + linearFitCovariance t r := by
    rw [linearFitCovariance_def, linearFitVariance_def, linearFitCovariance_def, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hmean_y]; dsimp only [r]; ring
  have hslope_y : linearFitSlope t (fun j ↦ f (t j)) =
      f₁ tbar + linearFitCovariance t r / linearFitVariance t := by
    rw [linearFitSlope_def, hcov_y, add_div, mul_div_cancel_right₀ _ hvar.ne']
  have hextrap_split :
      (linearFitIntercept t (fun j ↦ f (t j)) +
          linearFitSlope t (fun j ↦ f (t j)) * t_next) -
        (f t₀ + (t_next - t₀) * deriv f t₀) =
      sampleMean r + (f tbar - f t₀ - (tbar - t₀) * f₁ t₀) +
        (t_next - tbar) * (linearFitCovariance t r / linearFitVariance t + (f₁ tbar - f₁ t₀)) := by
    rw [linearFitIntercept_def, hmean_y, hslope_y, ← hf1_t0]; dsimp only [tbar]; ring
  have hmean_r_le : |sampleMean r| ≤ M₂ * L ^ 2 / 2 := by
    rw [sampleMean_def, abs_div, abs_of_pos hM_pos, div_le_iff₀ hM_pos]
    have hsum : |∑ j : Fin M, r j| ≤ ∑ _j : Fin M, (M₂ * L ^ 2 / 2) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hr_L_bound j)
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] using hsum
  have hcov_r_le : |linearFitCovariance t r / linearFitVariance t| ≤ M₂ * L / 2 := by
    rw [abs_div, abs_of_pos hvar, div_le_iff₀ hvar, hcov_r]
    have hsum : |∑ j : Fin M, (t j - tbar) * r j| ≤
        ∑ j : Fin M, L * (M₂ * (t j - tbar) ^ 2 / 2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul]; exact mul_le_mul (ht_sub_le j) (hr_bound j) (abs_nonneg _) hL.le
    have hsimp : (∑ j : Fin M, L * (M₂ * (t j - tbar) ^ 2 / 2)) =
        (M₂ * L / 2) * linearFitVariance t := by
      rw [linearFitVariance_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    exact hsum.trans_eq hsimp
  have htbar_sub_le : |tbar - t₀| ≤ L := by
    rw [abs_of_nonneg (sub_nonneg.mpr htbar_mem.1)]; linarith [htbar_mem.2]
  have htay_tbar : |f tbar - f t₀ - (tbar - t₀) * f₁ t₀| ≤ M₂ * L ^ 2 / 2 := by
    have hsq : (tbar - t₀) ^ 2 ≤ L ^ 2 := by
      rw [← sq_abs (tbar - t₀)]
      exact sq_le_sq' (by linarith [abs_nonneg (tbar - t₀), htbar_sub_le]) htbar_sub_le
    exact (abs_sub_linear_taylor_le hL hf hM₂ ht0_mem htbar_mem).trans (by gcongr)
  have hderiv_tbar : |f₁ tbar - f₁ t₀| ≤ M₂ * L :=
    (abs_derivWithin_sub_le_of_contDiffOn hL hf hM₂ ht0_mem htbar_mem).trans
      (mul_le_mul_of_nonneg_left htbar_sub_le hM₂_nn)
  have htnext_le : |t_next - tbar| ≤ |t_next - t₀| + L := by
    rw [show t_next - tbar = (t_next - t₀) - (tbar - t₀) by ring]
    exact (abs_sub _ _).trans (add_le_add le_rfl htbar_sub_le)
  have hslope_diff_le :
      |linearFitCovariance t r / linearFitVariance t + (f₁ tbar - f₁ t₀)| ≤ (3 / 2 : ℝ) * M₂ * L :=
    (abs_add_le _ _).trans (by linarith)
  have hprod_le :
      |(t_next - tbar) * (linearFitCovariance t r / linearFitVariance t + (f₁ tbar - f₁ t₀))| ≤
        (3 / 2 : ℝ) * M₂ * L * (|t_next - t₀| + L) := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right htnext_le (abs_nonneg _)).trans
      ((mul_le_mul_of_nonneg_left hslope_diff_le (by positivity)).trans_eq (by ring))
  rw [hextrap_split]
  have htri1 := abs_add_le (sampleMean r + (f tbar - f t₀ - (tbar - t₀) * f₁ t₀))
    ((t_next - tbar) * (linearFitCovariance t r / linearFitVariance t + (f₁ tbar - f₁ t₀)))
  have htri2 := abs_add_le (sampleMean r) (f tbar - f t₀ - (tbar - t₀) * f₁ t₀)
  linarith

/-- Global $C^2$ specialization of `abs_linearFit_extrapolate_sub_euler_le` using unconstrained
`iteratedDeriv 2 f`. -/
theorem abs_linearFit_extrapolate_sub_euler_le_of_contDiff {M : ℕ} {f : ℝ → ℝ}
    {t : Fin M → ℝ} {t₀ L M₂ t_next : ℝ}
    (hL : 0 < L) (hvar : 0 < linearFitVariance t)
    (ht : ∀ j : Fin M, t j ∈ Set.Icc t₀ (t₀ + L)) (hf : ContDiff ℝ 2 f)
    (hM₂ : ∀ s ∈ Set.Icc t₀ (t₀ + L), |iteratedDeriv 2 f s| ≤ M₂) :
    |(linearFitIntercept t (fun j ↦ f (t j)) +
        linearFitSlope t (fun j ↦ f (t j)) * t_next) -
      (f t₀ + (t_next - t₀) * deriv f t₀)| ≤
      (5 / 2 : ℝ) * M₂ * L ^ 2 + (3 / 2 : ℝ) * M₂ * L * |t_next - t₀| := by
  have hU : UniqueDiffOn ℝ (Set.Icc t₀ (t₀ + L)) := uniqueDiffOn_Icc (by linarith)
  refine abs_linearFit_extrapolate_sub_euler_le hL hvar ht hf.contDiffOn
    ((hf.differentiable (by norm_num)).differentiableAt) fun s hs ↦ ?_
  rw [iteratedDerivWithin_eq_iteratedDeriv hU (hf.contDiffAt) hs]
  exact hM₂ s hs

/-- Non-vacuity witness for linear least-squares regression: on `t = ![0, 1, 2]` and affine
data `y = ![3, 5, 7]`, `(3, 2)` is the unique least-squares fit and matches `linearFitIntercept`
and `linearFitSlope`. -/
theorem exists_isLinearLeastSquaresFit_witness :
    let t : Fin 3 → ℝ := ![0, 1, 2]
    let y : Fin 3 → ℝ := ![3, 5, 7]
    (∃! p : ℝ × ℝ, IsLinearLeastSquaresFit t y p.1 p.2) ∧
      linearFitIntercept t y = 3 ∧ linearFitSlope t y = 2 := by
  intro t y
  have hvar : 0 < linearFitVariance t := linearFitVariance_pos_of_ne ⟨0, 2, by norm_num [t]⟩
  have hy : y = fun j ↦ 3 + 2 * t j := by ext j; fin_cases j <;> norm_num [t, y]
  have hex := linearFit_affine_exact hvar 3 2
  rw [← hy] at hex
  exact ⟨existsUnique_isLinearLeastSquaresFit t y ⟨0, 2, by norm_num [t]⟩, hex.2, hex.1⟩

end LinearLeastSquares

/-! ### Classical Fourth-Order Runge–Kutta Integrator -/

section ClassicalRK4

/-- Classical 4-stage explicit fourth-order Runge–Kutta (RK4) Butcher tableau with nodes
`c = (0, 1/2, 1/2, 1)`, weights `b = (1/6, 1/3, 1/3, 1/6)`, and subdiagonal entries
`a_{10} = 1/2`, `a_{21} = 1/2`, `a_{32} = 1`. -/
@[expose]
noncomputable def rk4Tableau : ButcherTableau 4 where
  matrix := Matrix.of fun i j ↦
    match i.1, j.1 with | 1, 0 => 1 / 2 | 2, 1 => 1 / 2 | 3, 2 => 1 | _, _ => 0
  weights := fun i ↦ match i.1 with | 0 => 1 / 6 | 1 => 1 / 3 | 2 => 1 / 3 | _ => 1 / 6
  nodes := fun i ↦ match i.1 with | 0 => 0 | 1 => 1 / 2 | 2 => 1 / 2 | _ => 1

/-- Definitional unfolding of `rk4Tableau`. -/
lemma rk4Tableau_def :
    rk4Tableau =
      ⟨Matrix.of fun i j ↦
          match i.1, j.1 with | 1, 0 => 1 / 2 | 2, 1 => 1 / 2 | 3, 2 => 1 | _, _ => 0,
        fun i ↦ match i.1 with | 0 => 1 / 6 | 1 => 1 / 3 | 2 => 1 / 3 | _ => 1 / 6,
        fun i ↦ match i.1 with | 0 => 0 | 1 => 1 / 2 | 2 => 1 / 2 | _ => 1⟩ := rfl

/-- Upper-triangular entries `i ≤ j` of `rk4Tableau.matrix` vanish. -/
@[simp, grind =]
lemma rk4Tableau_matrix_of_le {i j : Fin 4} (hij : i ≤ j) : rk4Tableau.matrix i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [rk4Tableau]

/-- Subdiagonal matrix entry `a_{10} = 1 / 2` of `rk4Tableau`. -/
@[simp, grind =] lemma rk4Tableau_matrix_one_zero : rk4Tableau.matrix 1 0 = 1 / 2 := rfl
/-- Subdiagonal matrix entry `a_{20} = 0` of `rk4Tableau`. -/
@[simp, grind =] lemma rk4Tableau_matrix_two_zero : rk4Tableau.matrix 2 0 = 0 := rfl
/-- Subdiagonal matrix entry `a_{21} = 1 / 2` of `rk4Tableau`. -/
@[simp, grind =] lemma rk4Tableau_matrix_two_one : rk4Tableau.matrix 2 1 = 1 / 2 := rfl
/-- Subdiagonal matrix entry `a_{30} = 0` of `rk4Tableau`. -/
@[simp, grind =] lemma rk4Tableau_matrix_three_zero : rk4Tableau.matrix 3 0 = 0 := rfl
/-- Subdiagonal matrix entry `a_{31} = 0` of `rk4Tableau`. -/
@[simp, grind =] lemma rk4Tableau_matrix_three_one : rk4Tableau.matrix 3 1 = 0 := rfl
/-- Subdiagonal matrix entry `a_{32} = 1` of `rk4Tableau`. -/
@[simp, grind =] lemma rk4Tableau_matrix_three_two : rk4Tableau.matrix 3 2 = 1 := rfl

/-- First quadrature weight `b_0 = 1 / 6` of `rk4Tableau`. -/
@[simp, grind =] lemma rk4Tableau_weights_zero : rk4Tableau.weights 0 = 1 / 6 := rfl
/-- Second quadrature weight `b_1 = 1 / 3` of `rk4Tableau`. -/
@[simp, grind =] lemma rk4Tableau_weights_one : rk4Tableau.weights 1 = 1 / 3 := rfl
/-- Third quadrature weight `b_2 = 1 / 3` of `rk4Tableau`. -/
@[simp, grind =] lemma rk4Tableau_weights_two : rk4Tableau.weights 2 = 1 / 3 := rfl
/-- Fourth quadrature weight `b_3 = 1 / 6` of `rk4Tableau`. -/
@[simp, grind =] lemma rk4Tableau_weights_three : rk4Tableau.weights 3 = 1 / 6 := rfl

/-- First stage node `c_0 = 0` of `rk4Tableau`. -/
@[simp, grind =] lemma rk4Tableau_nodes_zero : rk4Tableau.nodes 0 = 0 := rfl
/-- Second stage node `c_1 = 1 / 2` of `rk4Tableau`. -/
@[simp, grind =] lemma rk4Tableau_nodes_one : rk4Tableau.nodes 1 = 1 / 2 := rfl
/-- Third stage node `c_2 = 1 / 2` of `rk4Tableau`. -/
@[simp, grind =] lemma rk4Tableau_nodes_two : rk4Tableau.nodes 2 = 1 / 2 := rfl
/-- Fourth stage node `c_3 = 1` of `rk4Tableau`. -/
@[simp, grind =] lemma rk4Tableau_nodes_three : rk4Tableau.nodes 3 = 1 := rfl

/-- The row-sum matrix norm `‖A‖_∞` of `rk4Tableau` equals `1`. -/
@[simp, grind =]
lemma rk4Tableau_rowSumNorm : rk4Tableau.rowSumNorm = 1 := by
  rw [ButcherTableau.rowSumNorm_def]
  have hsup : (Finset.univ.sup fun i : Fin 4 ↦ ∑ j : Fin 4, ‖rk4Tableau.matrix i j‖₊) = 1 := by
    refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) ?_
    · rw [Fin.sum_univ_four]; fin_cases i <;> simp
    · have h3 : (1 : NNReal) = ∑ j : Fin 4, ‖rk4Tableau.matrix 3 j‖₊ := by
        rw [Fin.sum_univ_four]; simp
      rw [h3]
      exact Finset.le_sup (f := fun i : Fin 4 ↦ ∑ j : Fin 4, ‖rk4Tableau.matrix i j‖₊)
        (Finset.mem_univ (3 : Fin 4))
  rw [hsup, NNReal.coe_one]

/-- The weight $\ell^1$-norm `‖b‖_1` of `rk4Tableau` equals `1`. -/
@[simp, grind =]
lemma rk4Tableau_weightNorm : rk4Tableau.weightNorm = 1 := by
  rw [ButcherTableau.weightNorm_def, Fin.sum_univ_four]; norm_num

/-- The classical RK4 tableau is explicit. -/
theorem rk4Tableau_isExplicit : rk4Tableau.IsExplicit :=
  fun _ _ hij ↦ rk4Tableau_matrix_of_le hij

/-- The classical RK4 tableau is node-consistent (`c_i = ∑_j a_{ij}`). -/
theorem rk4Tableau_isNodeConsistent : rk4Tableau.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]
  intro i; rw [Fin.sum_univ_four]; fin_cases i <;> simp

/-- The classical RK4 tableau satisfies the classical order-1 Butcher condition. -/
theorem rk4Tableau_isOrderOne : rk4Tableau.IsOrderOne := by
  rw [ButcherTableau.isOrderOne_iff, Fin.sum_univ_four]; norm_num

/-- The classical RK4 tableau satisfies the classical order-2 Butcher conditions. -/
theorem rk4Tableau_isOrderTwo : rk4Tableau.IsOrderTwo := by
  rw [ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
  refine ⟨?_, ?_⟩ <;> · rw [Fin.sum_univ_four]; norm_num

/-- The classical RK4 tableau satisfies the classical order-3 Butcher conditions. -/
theorem rk4Tableau_isOrderThree : rk4Tableau.IsOrderThree := by
  rw [ButcherTableau.isOrderThree_iff]
  refine ⟨rk4Tableau_isOrderTwo, ?_, ?_⟩
  · rw [Fin.sum_univ_four]; norm_num
  · rw [Fin.sum_univ_four]; simp_rw [Fin.sum_univ_four]; norm_num

/-- The classical RK4 tableau achieves linear-autonomous order `4`. -/
theorem rk4Tableau_isLinearAutonomousOrder_four :
    rk4Tableau.IsLinearAutonomousOrder 4 := by
  rw [ButcherTableau.isLinearAutonomousOrder_iff]
  intro l hl
  have hl4 : l < 4 := Finset.mem_range.mp hl
  interval_cases l
  · norm_num [Fin.sum_univ_four]
  · norm_num [Fin.sum_univ_four, ButcherTableau.iterStageCoeff_succ]
  · norm_num [Fin.sum_univ_four, ButcherTableau.iterStageCoeff_succ]
  · norm_num [Fin.sum_univ_four, ButcherTableau.iterStageCoeff_succ]

/-- The classical RK4 tableau violates linear-autonomous order `5` (`4` is sharp). -/
theorem not_rk4Tableau_isLinearAutonomousOrder_five :
    ¬ rk4Tableau.IsLinearAutonomousOrder 5 := by
  rw [ButcherTableau.isLinearAutonomousOrder_iff]
  intro h
  have h4 := h 4 (Finset.mem_range.mpr (by omega))
  have hzero : ∀ i : Fin 4, rk4Tableau.iterStageCoeff i 4 = 0 :=
    fun i ↦ rk4Tableau.iterStageCoeff_eq_zero_of_le rk4Tableau_isExplicit (le_refl 4) i
  simp only [hzero, mul_zero, Finset.sum_const_zero] at h4
  norm_num at h4

section RK4Algebraic

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- One step of the classical fourth-order Runge–Kutta method `rk4Tableau.explicitStep rhs dt x`.
-/
@[expose]
noncomputable def rk4Step (rhs : E → E) (dt : ℝ) (x : E) : E :=
  rk4Tableau.explicitStep rhs dt x

/-- Definitional unfolding of `rk4Step`. -/
lemma rk4Step_def (rhs : E → E) (dt : ℝ) : rk4Step rhs dt = rk4Tableau.explicitStep rhs dt := rfl

/-- Evaluation formula for `rk4Step`. -/
lemma rk4Step_apply (rhs : E → E) (dt : ℝ) (x : E) :
    rk4Step rhs dt x = rk4Tableau.explicitStep rhs dt x := rfl

/-- At zero step size `dt = 0`, `rk4Step` returns the initial state `x`. -/
@[simp, grind =]
lemma rk4Step_zero_step (rhs : E → E) (x : E) : rk4Step rhs 0 x = x := by
  rw [rk4Step_apply, rk4Tableau.explicitStep_zero_step]

private lemma smul_inv_two_smul (dt : ℝ) (v : E) : dt • ((2⁻¹ : ℝ) • v) = (dt / 2) • v := by
  rw [smul_smul, div_eq_mul_inv]

private lemma rk4Tableau_explicitStages_zero (rhs : E → E) (dt : ℝ) (x : E) :
    rk4Tableau.explicitStages rhs dt x 0 = x :=
  rk4Tableau.explicitStages_zero rhs dt x

private lemma rk4Tableau_explicitStages_one (rhs : E → E) (dt : ℝ) (x : E) :
    rk4Tableau.explicitStages rhs dt x 1 = x + (dt / 2) • rhs x := by
  rw [ButcherTableau.explicitStages_apply, Fin.sum_univ_four]
  simp [smul_inv_two_smul]

private lemma rk4Tableau_explicitStages_two (rhs : E → E) (dt : ℝ) (x : E) :
    rk4Tableau.explicitStages rhs dt x 2 =
      x + (dt / 2) • rhs (x + (dt / 2) • rhs x) := by
  rw [ButcherTableau.explicitStages_apply, Fin.sum_univ_four]
  simp [rk4Tableau_explicitStages_one, smul_inv_two_smul]

private lemma rk4Tableau_explicitStages_three (rhs : E → E) (dt : ℝ) (x : E) :
    rk4Tableau.explicitStages rhs dt x 3 =
      x + dt • rhs (x + (dt / 2) • rhs (x + (dt / 2) • rhs x)) := by
  rw [ButcherTableau.explicitStages_apply, Fin.sum_univ_four]
  simp [rk4Tableau_explicitStages_two]

/-- Closed-form four-stage explicit Runge–Kutta update formula
`x + (dt / 6) • (k₁ + (2 : ℝ) • k₂ + (2 : ℝ) • k₃ + k₄)`. -/
theorem rk4Step_eq_explicit (rhs : E → E) (dt : ℝ) (x : E) :
    let k₁ := rhs x
    let k₂ := rhs (x + (dt / 2) • k₁)
    let k₃ := rhs (x + (dt / 2) • k₂)
    let k₄ := rhs (x + dt • k₃)
    rk4Step rhs dt x = x + (dt / 6) • (k₁ + (2 : ℝ) • k₂ + (2 : ℝ) • k₃ + k₄) := by
  intro k₁ k₂ k₃ k₄
  rw [rk4Step_apply, ButcherTableau.explicitStep_eq_add_smul, Fin.sum_univ_four]
  simp only [Fin.isValue, rk4Tableau_weights_zero, rk4Tableau_weights_one,
    rk4Tableau_weights_two, rk4Tableau_weights_three, rk4Tableau_explicitStages_zero,
    rk4Tableau_explicitStages_one, rk4Tableau_explicitStages_two, rk4Tableau_explicitStages_three]
  change x + dt • ((1 / 6 : ℝ) • k₁ + (1 / 3 : ℝ) • k₂ + (1 / 3 : ℝ) • k₃ + (1 / 6 : ℝ) • k₄) =
    x + (dt / 6) • (k₁ + (2 : ℝ) • k₂ + (2 : ℝ) • k₃ + k₄)
  simp only [smul_add, smul_smul]
  rw [show dt * (1 / 6 : ℝ) = dt / 6 by ring, show dt * (1 / 3 : ℝ) = (dt / 6) * 2 by ring]

/-- Constant-step RK4 time-integration trajectory generated by repeated evaluation of `rk4Step`
with step size `dt` starting from initial state `x₀`. -/
@[expose]
noncomputable def rk4Integrate (rhs : E → E) (x₀ : E) (dt : ℝ) : ℕ → E :=
  rk4Tableau.explicitRollout rhs (fun _ ↦ dt) x₀

/-- Definitional unfolding of `rk4Integrate`. -/
lemma rk4Integrate_def (rhs : E → E) (x₀ : E) (dt : ℝ) :
    rk4Integrate rhs x₀ dt = rk4Tableau.explicitRollout rhs (fun _ ↦ dt) x₀ := rfl

/-- Initial state `rk4Integrate rhs x₀ dt 0 = x₀`. -/
@[simp, grind =]
lemma rk4Integrate_zero (rhs : E → E) (x₀ : E) (dt : ℝ) : rk4Integrate rhs x₀ dt 0 = x₀ := rfl

/-- Step recurrence `rk4Integrate rhs x₀ dt (n + 1) = rk4Step rhs dt (rk4Integrate rhs x₀ dt n)`.
-/
@[simp, grind =]
lemma rk4Integrate_succ (rhs : E → E) (x₀ : E) (dt : ℝ) (n : ℕ) :
    rk4Integrate rhs x₀ dt (n + 1) = rk4Step rhs dt (rk4Integrate rhs x₀ dt n) := rfl

/-- Characterization of `rk4Integrate` as `n`-fold function iteration `(rk4Step rhs dt)^[n] x₀`.
-/
theorem rk4Integrate_eq_iterate (rhs : E → E) (x₀ : E) (dt : ℝ) (n : ℕ) :
    rk4Integrate rhs x₀ dt n = (rk4Step rhs dt)^[n] x₀ :=
  rk4Tableau.explicitRollout_const_step rhs dt x₀ n

/-- Exact degree-4 Taylor polynomial reproduction of `rk4Step` on linear autonomous systems
`A : E →ₗ[ℝ] E`. -/
theorem rk4Step_linearMap_eq_taylor (A : E →ₗ[ℝ] E) (dt : ℝ) (x : E) :
    rk4Step A dt x = ∑ l ∈ Finset.range 5, (dt ^ l / (Nat.factorial l : ℝ)) • (A ^ l) x := by
  rw [rk4Step_apply]
  exact rk4Tableau.explicitStep_linearMap_eq_taylor
    rk4Tableau_isExplicit rk4Tableau_isLinearAutonomousOrder_four A dt x

end RK4Algebraic

section RK4Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Unconditional Lipschitz increment constant `L * (1 + h₀ * L) ^ 3` for `rk4Step rhs` on
`(0, h₀]` when `rhs` is `L`-Lipschitz (`0 ≤ L`). -/
theorem rk4Step_hasLipschitzIncrement {rhs : E → E} {L : ℝ} (hL : 0 ≤ L)
    (hrhs : ∀ u v : E, ‖rhs u - rhs v‖ ≤ L * ‖u - v‖) (h₀ : ℝ) :
    HasLipschitzIncrement (rk4Step rhs) h₀ (L * (1 + h₀ * L) ^ 3) := by
  have h := rk4Tableau.hasLipschitzIncrement_explicitStep hL hrhs h₀
  rw [rk4Tableau_weightNorm, rk4Tableau_rowSumNorm, one_mul, mul_one] at h
  exact h

end RK4Normed

end ClassicalRK4

attribute [nolint defsWithUnderscore]
  IsLinearLeastSquaresFit findAmplitude findPhi findWrappedAngle linearDesignMatrix
  linearFitCovariance linearFitIntercept linearFitSlope linearFitVariance rk4Integrate rk4Step
  rk4Tableau sampleMean unwrapAngles unwrapStep

end Papers.arxiv_2606_13807
