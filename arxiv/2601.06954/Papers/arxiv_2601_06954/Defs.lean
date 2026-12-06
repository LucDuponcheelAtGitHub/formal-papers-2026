module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holger Boche, Volker Pohl, H. Vincent Poor,
   "Arithmetic Complexity of Solutions of the Dirichlet Problem", arXiv:2601.06954,
   https://arxiv.org/abs/2601.06954, DOI: https://doi.org/10.1016/j.acha.2026.101939. Original
   paper copyright (c) 2027 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskDirichletPrinciple
public import PaperLib.Computability.ComputableAnalysis.BanachStructure
public import PaperLib.Computability.ComputableAnalysis.Trigonometric
public import PaperLib.Computability.ComputableAnalysis.ZhengWeihrauch
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds


/-!
# Foundations for `arXiv:2601.06954`: Function Spaces, Computability, and Dirichlet's Principle

Definitions, Pour-El–Richards Banach computability structures, Zheng–Weihrauch hierarchy classes,
and classical Dirichlet-problem solutions corresponding to Sections 2–5 and Appendix A of
H. Boche, V. Pohl, and H. Vincent Poor, *"Arithmetic Complexity of Solutions of the Dirichlet
Problem"* (`arXiv:2601.06954`), formalized under standard Lean axioms.
-/

public section

open MeasureTheory InnerProductSpace Metric _root_.AddCircle
open PaperLib
open PaperLib.AddCircle
open PaperLib.Complex
open PaperLib.ComputableAnalysis
open PaperLib.ComputableAnalysis.ZhengWeihrauch
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2601_06954

local instance instFactTwoPiPosPaperDefs : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

noncomputable section

/-! ### Section 2: Unit Disk Geometry, Fourier Series, `H^{1/2}(∂𝔻)`, and Dirichlet Energy -/

/-- The open unit disk `𝔻 = { z ∈ ℂ : |z| < 1 }`. -/
abbrev unitDisk : Set ℂ := Metric.ball 0 1

/-- The boundary unit circle `∂𝔻 = { z ∈ ℂ : |z| = 1 }`. -/
abbrev unitCircle : Set ℂ := Metric.sphere 0 1

/-- The closed unit disk `𝔻̄ = { z ∈ ℂ : |z| ≤ 1 }`. -/
abbrev closedUnitDisk : Set ℂ := Metric.closedBall 0 1

/-- Norm characterization of membership in `closedUnitDisk`. -/
theorem mem_closedUnitDisk_iff {z : ℂ} : z ∈ closedUnitDisk ↔ ‖z‖ ≤ 1 :=
  mem_closedBall_zero_iff

/-- The periodic angle circle `ℝ / (2π ℤ)` canonically homeomorphic to `∂𝔻` via `θ ↦ e^{iθ}`. -/
abbrev CircleDomain : Type := AddCircle (2 * Real.pi)

/-- Boundary parameterization `θ ↦ e^{iθ} ∈ ∂𝔻`. -/
abbrev circlePoint (θ : ℝ) : ℂ := _root_.Complex.exp ((θ : ℂ) * _root_.Complex.I)

/-- Exponential evaluation of `circlePoint`. -/
theorem circlePoint_eq_exp (θ : ℝ) :
    circlePoint θ = _root_.Complex.exp ((θ : ℂ) * _root_.Complex.I) := by rfl

/-- Every `circlePoint θ = e^{iθ}` lies on `∂𝔻`. -/
theorem circlePoint_mem_unitCircle (θ : ℝ) : circlePoint θ ∈ unitCircle := by
  simp [circlePoint, unitCircle, _root_.Complex.norm_exp_ofReal_mul_I]

/-- Euler–Fourier cosine coefficient `aₙ(f) = π⁻¹ ∫_{-π}^{π} f(θ) cos(nθ) dθ` (`equ:FourierCoef`).
-/
abbrev fourierCosCoeff (f : CircleDomain → ℝ) (n : ℕ) : ℝ := realCosCoeff f n

/-- Euler–Fourier sine coefficient `bₙ(f) = π⁻¹ ∫_{-π}^{π} f(θ) sin(nθ) dθ` (`equ:FourierCoef`). -/
abbrev fourierSinCoeff (f : CircleDomain → ℝ) (n : ℕ) : ℝ := realSinCoeff f n

/-- Classical interval-integral representation of `aₙ(f)` and `bₙ(f)` (`equ:FourierCoef`). -/
theorem fourierCoeff_eq_intervalIntegral (f : CircleDomain → ℝ) (n : ℕ) :
    fourierCosCoeff f n =
        Real.pi⁻¹ * ∫ θ in -Real.pi..Real.pi, f (θ : CircleDomain) * Real.cos (n * θ) ∧
      fourierSinCoeff f n =
        Real.pi⁻¹ * ∫ θ in -Real.pi..Real.pi, f (θ : CircleDomain) * Real.sin (n * θ) :=
  ⟨realCosCoeff_eq_intervalIntegral f n, realSinCoeff_eq_intervalIntegral f n⟩

/-- The `N`-th real harmonic partial sum `a₀/2 + ∑_{n=1}^N (aₙ cos(nθ) + bₙ sin(nθ))`
(`equ:FourierSeries`). -/
abbrev fourierPartialSum (f : CircleDomain → ℝ) (N : ℕ) (θ : CircleDomain) : ℝ :=
  realFourierPartialSum f N θ

/-- Convergence of the real harmonic series to `f` in `L²(∂𝔻)` (`equ:FourierSeries`). -/
theorem tendsto_fourierPartialSum_l2 (f : Lp ℝ 2 (haarAddCircle (T := 2 * Real.pi))) :
    Filter.Tendsto (fun N ↦ ContinuousMap.toLp (E := ℝ) 2 (haarAddCircle (T := 2 * Real.pi)) ℝ
        ⟨fourierPartialSum f N, continuous_realFourierPartialSum f N⟩)
      Filter.atTop (nhds f) :=
  tendsto_realFourierPartialSum_Lp f

/-- Parseval's identity `‖f‖²_{L²} = (a₀/2)² + (1/2) ∑_{n=1}^∞ (aₙ² + bₙ²)` (`equ:Parseval`). -/
theorem parseval_identity {f : CircleDomain → ℝ}
    (hf : MemLp f 2 (haarAddCircle (T := 2 * Real.pi))) :
    ∫ θ, f θ ^ 2 ∂haarAddCircle =
      (fourierCosCoeff f 0 / 2) ^ 2 +
        (1 / 2 : ℝ) * ∑' n : ℕ, (fourierCosCoeff f (n + 1) ^ 2 + fourierSinCoeff f (n +
          1) ^ 2) := by
  rw [integral_sq_eq_realCosCoeff_zero_add_tsum hf]; ring

/-- Boundary Dirichlet energy `E(f) = (1/2) ∑_{n=1}^∞ n (aₙ(f)² + bₙ(f)²)` in `ℝ≥0∞`. -/
abbrev boundaryDirichletEnergy (f : CircleDomain → ℝ) : ℝ≥0∞ := circleDirichletEnergy f

/-- The fractional Sobolev Hilbert/Banach space `H^{1/2}(∂𝔻)` of `f ∈ L²(∂𝔻)` with `E(f) < ∞`. -/
abbrev HalfSobolevCircle : Type := CircleHalfSobolev

/-- Norm identity `‖f‖²_{H^{1/2}} = (a₀(f)/2)² + E(f)` on `H^{1/2}(∂𝔻)` (`equ:H12_norm`). -/
theorem halfSobolevCircle_norm_sq (f : HalfSobolevCircle) :
    ‖f‖ ^ 2 = (fourierCosCoeff (⇑f.toLp) 0 / 2) ^ 2 +
      (boundaryDirichletEnergy (⇑f.toLp)).toReal := by
  rw [CircleHalfSobolev.norm_sq_eq f]; ring

/-- Interior Dirichlet energy `E(u) = (2π)⁻¹ ∬_𝔻 ‖grad u(z)‖² dx dy` in `ℝ≥0∞`
(`equ:DirichletEnergy`). -/
abbrev dirichletEnergy (u : ℂ → ℝ) : ℝ≥0∞ := diskDirichletEnergy u

/-- Euclidean gradient-norm identity `‖fderiv ℝ u z‖² = (∂_x u(z))² + (∂_y u(z))²`. -/
theorem norm_fderiv_sq_eq_grad_sq (u : ℂ → ℝ) (z : ℂ) :
    ‖fderiv ℝ u z‖ ^ 2 = (fderiv ℝ u z 1) ^ 2 + (fderiv ℝ u z _root_.Complex.I) ^ 2 :=
  norm_fderiv_sq_eq_add_partial_sq u z

/-! ### Section 3: Computable Numbers, Sequences, and Banach Computability Structures -/

/-- Definition 1: computable sequence of rational numbers `r n = (-1)^{s n} a n / b n`. -/
abbrev IsComputableRationalSeq (r : ℕ → ℚ) : Prop := IsComputableRatSeq r

/-- Definition 2 (`equ:EffctConv`): effective convergence of a real sequence `x` to `L`. -/
abbrev EffectivelyConverges (x : ℕ → ℝ) (L : ℝ) : Prop := EffectivelyConvergesTo x L

/-- Definition 3 (`def:CompNumber`): computable real number `x ∈ Δ₁`. -/
abbrev IsComputableNumber (x : ℝ) : Prop := IsComputableReal x

/-- Definition 4: computable sequence of real numbers. -/
abbrev IsComputableNumberSeq (x : ℕ → ℝ) : Prop := IsComputableRealSeq x

/-- Definition 5 (`def:BMCompFunc`): a function `f` on `∂𝔻` is Banach–Mazur computable if it maps
every computable sequence of angles `(θₙ)` to a computable sequence `(f(e^{i θₙ}))` of reals. -/
def IsBanachMazurComputable (f : CircleDomain → ℝ) : Prop :=
  ∀ ⦃θ : ℕ → ℝ⦄, IsComputableRealSeq θ →
    IsComputableRealSeq fun n ↦ f (θ n : CircleDomain)

/-- A Banach–Mazur computable function maps every computable angle `θ ∈ Δ₁` to `f(e^{iθ}) ∈ Δ₁`. -/
theorem IsBanachMazurComputable.eval_mem_delta1 {f : CircleDomain → ℝ}
    (hf : IsBanachMazurComputable f) {θ : ℝ} (hθ : θ ∈ Delta1) :
    f (θ : CircleDomain) ∈ Delta1 :=
  (hf (IsComputableReal.constSeq hθ)).apply 0

/-- Real trigonometric polynomial `c₀ + ∑_{k=1}^d (a_{k-1} cos(kθ) + b_{k-1} sin(kθ))`. -/
def trigPoly (c₀ : ℝ) (a b : ℕ → ℝ) (d : ℕ) (θ : CircleDomain) : ℝ :=
  c₀ + ∑ k ∈ Finset.range d, (a k * realCosMode (k + 1) θ + b k * realSinMode (k + 1) θ)

/-- Continuity of `trigPoly c₀ a b d`. -/
@[fun_prop] theorem continuous_trigPoly (c₀ : ℝ) (a b : ℕ → ℝ) (d : ℕ) :
    Continuous (trigPoly c₀ a b d) := by
  unfold trigPoly; fun_prop

/-- Computable sequence of trigonometric polynomials (`equ:TrigPoly`). -/
def IsComputableTrigPolySeq (φ : ℕ → CircleDomain → ℝ) : Prop :=
  ∃ (c₀ : ℕ → ℝ) (a b : ℕ → ℕ → ℝ) (d : ℕ → ℕ),
    IsComputableRealSeq c₀ ∧ IsComputableRealDoubleSeq a ∧ IsComputableRealDoubleSeq b ∧
    Computable d ∧ ∀ n : ℕ, φ n = trigPoly (c₀ n) (a n) (b n) (d n)

/-- Fourier coefficients of `trigPoly c₀ a b d`. -/
theorem fourierCoeff_trigPoly (c₀ : ℝ) (a b : ℕ → ℝ) (d m : ℕ) :
    realCosCoeff (trigPoly c₀ a b d) m =
        (if m = 0 then 2 * c₀ else if m ≤ d then a (m - 1) else 0) ∧
      realSinCoeff (trigPoly c₀ a b d) m =
        (if m = 0 then 0 else if m ≤ d then b (m - 1) else 0) := by
  induction d with
  | zero =>
    have h0 : trigPoly c₀ a b 0 = fun _ ↦ c₀ := by ext θ; simp [trigPoly]
    rw [h0, realCosCoeff_const, realSinCoeff_const]
    rcases m with _ | m <;> simp
  | succ d ih =>
    have hstep : trigPoly c₀ a b (d + 1) = trigPoly c₀ a b d +
        (a d • realCosMode (d + 1) + b d • realSinMode (d + 1)) := by
      ext θ; simp [trigPoly, Finset.sum_range_succ]; ring
    have hi0 : Integrable (trigPoly c₀ a b d) haarAddCircle :=
      (continuous_trigPoly c₀ a b d).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hic := ((memLp_realCosMode 1 (d + 1)).integrable le_rfl).smul (a d)
    have his := ((memLp_realSinMode 1 (d + 1)).integrable le_rfl).smul (b d)
    rw [hstep, realCosCoeff_add hi0 (hic.add his), realCosCoeff_add hic his,
      realSinCoeff_add hi0 (hic.add his), realSinCoeff_add hic his,
      realCosCoeff_smul, realCosCoeff_smul, realSinCoeff_smul, realSinCoeff_smul,
      realCosCoeff_realCosMode, realCosCoeff_realSinMode,
      realSinCoeff_realCosMode, realSinCoeff_realSinMode (Nat.succ_pos d), ih.1, ih.2]
    rcases m with _ | m
    · simp
    · rcases lt_trichotomy (m + 1) (d + 1) with hlt | heq | hgt
      · simp [show m + 1 ≤ d by omega, hlt.le, show d ≠ m by omega]
      · have hmd : m = d := by omega
        subst hmd; simp
      · simp [show ¬ m + 1 ≤ d by omega, show ¬ m + 1 ≤ d + 1 by omega, show d ≠ m by omega]

/-- Exact boundary Dirichlet energy of `trigPoly c₀ a b d`. -/
theorem boundaryDirichletEnergy_trigPoly (c₀ : ℝ) (a b : ℕ → ℝ) (d : ℕ) :
    circleDirichletEnergy (trigPoly c₀ a b d) =
      ENNReal.ofReal ((1 / 2 : ℝ) * ∑ k ∈ Finset.range d,
        (k + 1 : ℝ) * (a k ^ 2 + b k ^ 2)) := by
  rw [circleDirichletEnergy_eq_tsum, tsum_eq_sum (s := Finset.range d) fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk
    rw [(fourierCoeff_trigPoly c₀ a b d (k + 1)).1, (fourierCoeff_trigPoly c₀ a b d (k + 1)).2]
    simp [show ¬ k + 1 ≤ d by omega]]
  have hcongr : ∑ k ∈ Finset.range d, ENNReal.ofReal ((k + 1 : ℝ) *
      (realCosCoeff (trigPoly c₀ a b d) (k + 1) ^ 2 +
        realSinCoeff (trigPoly c₀ a b d) (k + 1) ^ 2)) =
      ∑ k ∈ Finset.range d, ENNReal.ofReal ((k + 1 : ℝ) * (a k ^ 2 + b k ^ 2)) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [Finset.mem_range] at hk
      rw [(fourierCoeff_trigPoly c₀ a b d (k + 1)).1, (fourierCoeff_trigPoly c₀ a b d (k + 1)).2]
      simp [Nat.succ_le_of_lt hk]
  rw [hcongr, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity,
    ← ENNReal.ofReal_mul (by norm_num)]

/-- Enumeration `0 ↦ 1`, `2k+1 ↦ cos((k+1)θ)`, `2k+2 ↦ sin((k+1)θ)` of the trigonometric basis. -/
def trigBasisFn : ℕ → CircleDomain → ℝ
  | 0 => realCosMode 0
  | n + 1 => if n % 2 = 0 then realCosMode (n / 2 + 1) else realSinMode (n / 2 + 1)

@[fun_prop] private lemma continuous_trigBasisFn (m : ℕ) : Continuous (trigBasisFn m) := by
  cases m with
  | zero => exact continuous_realCosMode 0
  | succ n =>
    dsimp [trigBasisFn]; split_ifs
    · exact continuous_realCosMode _
    · exact continuous_realSinMode _

/-- The trigonometric generating sequence in `C(∂𝔻)`. -/
def trigBasisC (m : ℕ) : C(CircleDomain, ℝ) := ⟨trigBasisFn m, continuous_trigBasisFn m⟩

/-- The trigonometric generating sequence in `L²(∂𝔻)`. -/
def trigBasisL2 (m : ℕ) : Lp ℝ 2 (haarAddCircle (T := 2 * Real.pi)) :=
  ContinuousMap.toLp (E := ℝ) 2 (haarAddCircle (T := 2 * Real.pi)) ℝ (trigBasisC m)

/-- The trigonometric generating sequence in `H^{1/2}(∂𝔻)`. -/
def trigBasisH12 : ℕ → HalfSobolevCircle
  | 0 => CircleHalfSobolev.cosMode 0
  | n + 1 =>
      if n % 2 = 0 then CircleHalfSobolev.cosMode (n / 2 + 1)
      else CircleHalfSobolev.sinMode (n / 2 + 1)

private lemma toLp_trigBasisH12 (m : ℕ) : (trigBasisH12 m).toLp = trigBasisL2 m := by
  cases m with
  | zero =>
    rw [trigBasisH12, CircleHalfSobolev.toLp_cosMode, trigBasisL2]; rfl
  | succ n =>
    dsimp [trigBasisH12, trigBasisL2]
    split_ifs with h
    · rw [CircleHalfSobolev.toLp_cosMode]; congr 1; ext θ; simp [trigBasisC, trigBasisFn, h]
    · rw [CircleHalfSobolev.toLp_sinMode]; congr 1; ext θ; simp [trigBasisC, trigBasisFn, h]

/-- Lift `f : C(∂𝔻)` into `H^{1/2}(∂𝔻)` when `circleDirichletEnergy f < ⊤`. -/
def continuousToHalfSobolev (f : C(CircleDomain, ℝ)) (hE : circleDirichletEnergy f < ⊤) :
    HalfSobolevCircle :=
  ⟨ContinuousMap.toLp (E := ℝ) 2 (haarAddCircle (T := 2 * Real.pi)) ℝ f, by
    rwa [circleDirichletEnergy_congr_ae (ContinuousMap.coeFn_toLp _ f)]⟩

/-- Underlying `L²` element of `continuousToHalfSobolev f hE`. -/
@[simp] theorem toLp_continuousToHalfSobolev (f : C(CircleDomain, ℝ))
    (hE : circleDirichletEnergy f < ⊤) :
    (continuousToHalfSobolev f hE).toLp =
      ContinuousMap.toLp (E := ℝ) 2 (haarAddCircle (T := 2 * Real.pi)) ℝ f := by rfl

/-- Lift `trigPoly c₀ a b d` to `H^{1/2}(∂𝔻)`. -/
def trigPolyH12 (c₀ : ℝ) (a b : ℕ → ℝ) (d : ℕ) : HalfSobolevCircle :=
  continuousToHalfSobolev ⟨trigPoly c₀ a b d, continuous_trigPoly c₀ a b d⟩
    (by
      change circleDirichletEnergy (trigPoly c₀ a b d) < ⊤
      rw [boundaryDirichletEnergy_trigPoly]; exact ENNReal.ofReal_lt_top)

/-- Underlying `L²` element of `trigPolyH12 c₀ a b d`. -/
@[simp] theorem toLp_trigPolyH12 (c₀ : ℝ) (a b : ℕ → ℝ) (d : ℕ) :
    (trigPolyH12 c₀ a b d).toLp =
      ContinuousMap.toLp (E := ℝ) 2 (haarAddCircle (T := 2 * Real.pi)) ℝ
        ⟨trigPoly c₀ a b d, continuous_trigPoly c₀ a b d⟩ := by rfl

/-- Evaluation of `trigBasisC` at `0`, odd indices `2k + 1`, and even indices `2k + 2`. -/
@[simp] theorem trigBasisC_zero : trigBasisC 0 = ⟨realCosMode 0, continuous_realCosMode 0⟩ := by rfl

/-- Odd entries `trigBasisC (2k + 1)` are the cosine modes `cos((k + 1)θ)`. -/
@[simp] theorem trigBasisC_two_mul_add_one (k : ℕ) :
    trigBasisC (2 * k + 1) = ⟨realCosMode (k + 1), continuous_realCosMode (k + 1)⟩ := by
  ext θ; simp [trigBasisC, trigBasisFn, show (2 * k) % 2 = 0 by omega,
    show (2 * k) / 2 = k by omega]

/-- Positive even entries `trigBasisC (2k + 2)` are the sine modes `sin((k + 1)θ)`. -/
@[simp] theorem trigBasisC_two_mul_add_two (k : ℕ) :
    trigBasisC (2 * k + 2) = ⟨realSinMode (k + 1), continuous_realSinMode (k + 1)⟩ := by
  ext θ; simp [trigBasisC, trigBasisFn, show (2 * k + 1) % 2 = 1 by omega,
    show (2 * k + 1) / 2 = k by omega]

/-- Positive entries `trigBasisC (n + 1)` evaluate to `realCosMode` or `realSinMode` by parity. -/
theorem trigBasisC_succ_apply (n : ℕ) (θ : CircleDomain) :
    trigBasisC (n + 1) θ =
      if n % 2 = 0 then realCosMode (n / 2 + 1) θ else realSinMode (n / 2 + 1) θ := by
  dsimp [trigBasisC, trigBasisFn]; split_ifs <;> rfl

/-- Evaluation formula for `trigPoly`. -/
theorem trigPoly_apply (c₀ : ℝ) (a b : ℕ → ℝ) (d : ℕ) (θ : CircleDomain) :
    trigPoly c₀ a b d θ = c₀ + ∑ k ∈ Finset.range d,
      (a k * realCosMode (k + 1) θ + b k * realSinMode (k + 1) θ) := by rfl

private lemma sum_trigBasisFn_eq_trigPoly (c : ℕ → ℕ → ℝ) (d : ℕ → ℕ) :
    ∀ n θ, ∑ m ∈ Finset.range (d n + 1), c n m * trigBasisFn m θ =
      trigPoly (c n 0)
        (fun k ↦ if 2 * k + 1 ≤ d n then c n (2 * k + 1) else 0)
        (fun k ↦ if 2 * k + 2 ≤ d n then c n (2 * k + 2) else 0)
        (d n) θ := by
  intro n
  suffices ∀ D θ, ∑ m ∈ Finset.range (D + 1), c n m * trigBasisFn m θ =
      trigPoly (c n 0)
        (fun k ↦ if 2 * k + 1 ≤ D then c n (2 * k + 1) else 0)
        (fun k ↦ if 2 * k + 2 ≤ D then c n (2 * k + 2) else 0) D θ from this (d n)
  intro D
  induction D with
  | zero => intro θ; simp [trigPoly, trigBasisFn]
  | succ D ih =>
    intro θ
    rw [Finset.sum_range_succ, ih θ]
    unfold trigPoly
    rw [Finset.sum_range_succ]
    have hle_split : ∀ (m : ℕ) (v : ℝ),
        (if m ≤ D + 1 then v else 0) =
          (if m ≤ D then v else 0) + (if m = D + 1 then v else 0) := fun m v ↦ by
      by_cases h1 : m ≤ D
      · simp [h1, show m ≤ D + 1 by omega, show m ≠ D + 1 by omega]
      · by_cases h2 : m = D + 1
        · simp [h2]
        · simp [h1, h2, show ¬ m ≤ D + 1 by omega]
    have hterm : c n (D + 1) * trigBasisFn (D + 1) θ =
        (∑ k ∈ Finset.range D,
          ((if 2 * k + 1 = D + 1 then c n (2 * k + 1) else 0) * realCosMode (k + 1) θ +
            (if 2 * k + 2 = D + 1 then c n (2 * k + 2) else 0) * realSinMode (k + 1) θ)) +
        ((if 2 * D + 1 ≤ D + 1 then c n (2 * D + 1) else 0) * realCosMode (D + 1) θ +
          (if 2 * D + 2 ≤ D + 1 then c n (2 * D + 2) else 0) * realSinMode (D + 1) θ) := by
      rcases eq_or_ne (D % 2) 0 with heven | hodd
      · rcases D with _ | D'
        · simp [trigBasisFn]
        · rw [ite_eq_right (show ¬ 2 * (D' + 1) + 1 ≤ D' + 1 + 1 by omega),
            ite_eq_right (show ¬ 2 * (D' + 1) + 2 ≤ D' + 1 + 1 by omega)]
          simp only [zero_mul, add_zero, show ∀ k, ¬ (2 * k + 2 = D' + 2) by omega, ↓reduceIte]
          rw [Finset.sum_eq_single (D' / 2 + 1)]
          · simp [trigBasisFn, heven, show (D' + 1) / 2 = D' / 2 + 1 by omega,
              show 2 * (D' / 2 + 1) + 1 = D' + 2 by omega]
          · intro k _ hk'; rw [ite_eq_right (by omega), zero_mul]
          · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
      · rw [ite_eq_right (show ¬ 2 * D + 1 ≤ D + 1 by omega),
          ite_eq_right (show ¬ 2 * D + 2 ≤ D + 1 by omega)]
        simp only [zero_mul, add_zero, show ∀ k, ¬ (2 * k + 1 = D + 1) by omega, ↓reduceIte,
          zero_add]
        rw [Finset.sum_eq_single (D / 2)]
        · simp [trigBasisFn, hodd, show 2 * (D / 2) + 2 = D + 1 by omega]
        · intro k _ hk'; rw [ite_eq_right (by omega), zero_mul]
        · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
    have hsum_split :
        (∑ k ∈ Finset.range D,
          ((if 2 * k + 1 ≤ D + 1 then c n (2 * k + 1) else 0) * realCosMode (k + 1) θ +
            (if 2 * k + 2 ≤ D + 1 then c n (2 * k + 2) else 0) * realSinMode (k + 1) θ)) =
        (∑ k ∈ Finset.range D,
          ((if 2 * k + 1 ≤ D then c n (2 * k + 1) else 0) * realCosMode (k + 1) θ +
            (if 2 * k + 2 ≤ D then c n (2 * k + 2) else 0) * realSinMode (k + 1) θ)) +
        (∑ k ∈ Finset.range D,
          ((if 2 * k + 1 = D + 1 then c n (2 * k + 1) else 0) * realCosMode (k + 1) θ +
            (if 2 * k + 2 = D + 1 then c n (2 * k + 2) else 0) * realSinMode (k + 1) θ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hle_split (2 * k + 1), hle_split (2 * k + 2)]; ring
    rw [hterm, hsum_split]; ring

private lemma trigPoly_eq_sum_trigBasisFn (c₀ : ℝ) (a b : ℕ → ℝ) (d : ℕ) (θ : CircleDomain) :
    trigPoly c₀ a b d θ = ∑ m ∈ Finset.range (2 * d + 1),
      (match m with
        | 0 => c₀
        | n + 1 => if n % 2 = 0 then a (n / 2) else b (n / 2)) * trigBasisFn m θ := by
  induction d with
  | zero => simp [trigPoly, trigBasisFn]
  | succ d ih =>
    rw [show 2 * (d + 1) + 1 = (2 * d + 1) + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
    unfold trigPoly
    rw [Finset.sum_range_succ]
    simp [trigBasisFn, show (2 * d) % 2 = 0 by omega, show (2 * d) / 2 = d by omega,
      show (2 * d + 1) % 2 = 1 by omega, show (2 * d + 1) / 2 = d by omega]
    ring

private lemma isComputableTrigPolySeq_of_genComb (c : ℕ → ℕ → ℝ) (d : ℕ → ℕ)
    (hc : IsComputableRealDoubleSeq c) (hd : Computable d) :
    IsComputableTrigPolySeq fun n θ ↦ ∑ m ∈ Finset.range (d n + 1), c n m * trigBasisFn m θ := by
  have hc0 : IsComputableRealSeq fun n ↦ c n 0 :=
    (hc.comp (Primrec₂.natPair.to_comp.comp .id (.const 0))).of_eq fun n ↦ by
      simp [Nat.unpaired, Nat.unpair_pair]
  have hsel : ∀ (off : ℕ),
      IsComputableRealDoubleSeq fun n k ↦ if 2 * k + off ≤ d n then c n (2 * k + off) else 0 := by
    intro off
    have hidx : Computable fun i : ℕ ↦ 2 * i.unpair.2 + off :=
      Primrec.nat_add.to_comp.comp
        (Primrec.nat_double.to_comp.comp (Computable.snd.comp .unpair)) (.const off)
    have hval : IsComputableRealDoubleSeq fun n k ↦ c n (2 * k + off) :=
      (hc.comp (Primrec₂.natPair.to_comp.comp (Computable.fst.comp .unpair) hidx)).of_eq fun i ↦ by
        simp [Nat.unpaired, Nat.unpair_pair]
    have hind : IsComputableRealDoubleSeq fun n k ↦ if 2 * k + off ≤ d n then (1 : ℝ) else 0 := by
      have hp : Computable₂ fun n k : ℕ ↦ decide (2 * k + off ≤ d n) :=
        Primrec.nat_le.decide.to_comp.comp
          (Primrec.nat_add.to_comp.comp (Primrec.nat_double.to_comp.comp .snd) (.const off))
          (hd.comp .fst) |>.to₂
      exact (isComputableRealDoubleSeq_indicator hp).of_eq fun i ↦ by
        simp [Nat.unpaired]
    exact (hind.mul hval).of_eq fun i ↦ by dsimp [Nat.unpaired]; split_ifs <;> ring
  exact ⟨fun n ↦ c n 0, _, _, d, hc0, hsel 1, hsel 2, hd,
    fun n ↦ funext (sum_trigBasisFn_eq_trigPoly c d n)⟩

private lemma exists_genComb_of_isComputableTrigPolySeq {φ : ℕ → CircleDomain → ℝ}
    (hφ : IsComputableTrigPolySeq φ) :
    ∃ (c : ℕ → ℕ → ℝ) (D : ℕ → ℕ), IsComputableRealDoubleSeq c ∧ Computable D ∧
      ∀ n θ, φ n θ = ∑ m ∈ Finset.range (D n + 1), c n m * trigBasisFn m θ := by
  obtain ⟨c₀, a, b, d, hc₀, ha, hb, hd, heq⟩ := hφ
  let c : ℕ → ℕ → ℝ := fun n m ↦
    match m with
    | 0 => c₀ n
    | j + 1 => if j % 2 = 0 then a n (j / 2) else b n (j / 2)
  have hc : IsComputableRealDoubleSeq c := by
    have hn : Computable fun i : ℕ ↦ i.unpair.1 := Computable.fst.comp .unpair
    have hm : Computable fun i : ℕ ↦ i.unpair.2 := Computable.snd.comp .unpair
    have hj2 : Computable fun i : ℕ ↦ (i.unpair.2 - 1) / 2 :=
      Primrec.nat_div2.to_comp.comp (Primrec.pred.to_comp.comp hm)
    have h0 : IsComputableRealDoubleSeq fun n m ↦ if m = 0 then (1 : ℝ) else 0 := by
      have hp : Computable fun p : ℕ × ℕ ↦ decide (p.2 = 0) :=
        (Primrec.beq.to_comp.comp .snd (.const 0)).of_eq fun p ↦ by
          by_cases h : p.2 = 0 <;> simp [h]
      exact (isComputableRealDoubleSeq_indicator hp.to₂).of_eq fun i ↦ by simp [Nat.unpaired]
    have hmod0 : Computable fun p : ℕ × ℕ ↦ ((p.2 - 1) % 2 == 0) :=
      Primrec.beq.to_comp.comp
        (Primrec.nat_mod.to_comp.comp (Primrec.pred.to_comp.comp .snd) (.const 2)) (.const 0)
    have hne0 : Computable fun p : ℕ × ℕ ↦ !(p.2 == 0) :=
      Primrec.not.to_comp.comp (Primrec.beq.to_comp.comp .snd (.const 0))
    have h1 : IsComputableRealDoubleSeq fun n m ↦
        if m ≠ 0 ∧ (m - 1) % 2 = 0 then (1 : ℝ) else 0 := by
      have hp : Computable fun p : ℕ × ℕ ↦ decide (p.2 ≠ 0 ∧ (p.2 - 1) % 2 = 0) :=
        (Primrec.and.to_comp.comp hne0 hmod0).of_eq fun p ↦ by
          by_cases h1 : p.2 = 0 <;> by_cases h2 : (p.2 - 1) % 2 = 0 <;> simp [h1, h2]
      exact (isComputableRealDoubleSeq_indicator hp.to₂).of_eq fun i ↦ by simp [Nat.unpaired]
    have h2 : IsComputableRealDoubleSeq fun n m ↦
        if m ≠ 0 ∧ (m - 1) % 2 ≠ 0 then (1 : ℝ) else 0 := by
      have hp : Computable fun p : ℕ × ℕ ↦ decide (p.2 ≠ 0 ∧ (p.2 - 1) % 2 ≠ 0) :=
        (Primrec.and.to_comp.comp hne0 (Primrec.not.to_comp.comp hmod0)).of_eq fun p ↦ by
          by_cases h1 : p.2 = 0 <;> by_cases h2 : (p.2 - 1) % 2 = 0 <;> simp [h1, h2]
      exact (isComputableRealDoubleSeq_indicator hp.to₂).of_eq fun i ↦ by simp [Nat.unpaired]
    have vc0 : IsComputableRealDoubleSeq fun n _ ↦ c₀ n := hc₀.comp hn
    have va : IsComputableRealDoubleSeq fun n m ↦ a n ((m - 1) / 2) :=
      (ha.comp (Primrec₂.natPair.to_comp.comp hn hj2)).of_eq fun i ↦ by
        simp [Nat.unpaired, Nat.unpair_pair]
    have vb : IsComputableRealDoubleSeq fun n m ↦ b n ((m - 1) / 2) :=
      (hb.comp (Primrec₂.natPair.to_comp.comp hn hj2)).of_eq fun i ↦ by
        simp [Nat.unpaired, Nat.unpair_pair]
    refine (((h0.mul vc0).add (h1.mul va)).add (h2.mul vb)).of_eq fun i ↦ ?_
    dsimp [Nat.unpaired, c]
    rcases i.unpair.2 with _ | j
    · simp
    · rcases eq_or_ne (j % 2) 0 with h | h <;> simp [h]
  refine ⟨c, fun n ↦ 2 * d n, hc, Primrec.nat_double.to_comp.comp hd, fun n θ ↦ ?_⟩
  rw [heq n, trigPoly_eq_sum_trigBasisFn]

/-- Equivalence between `IsGenCombSeq trigBasisC` and `IsComputableTrigPolySeq` (`equ:TrigPoly`). -/
theorem isGenCombSeq_trigBasisC_iff {φ : ℕ → C(CircleDomain, ℝ)} :
    IsGenCombSeq trigBasisC φ ↔ IsComputableTrigPolySeq (fun n θ ↦ φ n θ) := by
  constructor
  · rintro ⟨c, d, hc, hd, heq⟩
    obtain ⟨c₀, a, b, d', hc₀, ha, hb, hd', h⟩ := isComputableTrigPolySeq_of_genComb c d hc hd
    refine ⟨c₀, a, b, d', hc₀, ha, hb, hd', fun n ↦ ?_⟩
    ext θ; dsimp only; rw [heq n, ContinuousMap.sum_apply]
    simpa [trigBasisC] using congrFun (h n) θ
  · intro hφ
    obtain ⟨c, D, hc, hD, heq⟩ := exists_genComb_of_isComputableTrigPolySeq hφ
    refine ⟨c, D, hc, hD, fun n ↦ ?_⟩
    ext θ; rw [heq n, ContinuousMap.sum_apply]; simp [trigBasisC]

/-- Equivalence between `IsGenCombSeq trigBasisH12` and `trigPolyH12` sequences. -/
theorem isGenCombSeq_trigBasisH12_iff {φ : ℕ → HalfSobolevCircle} :
    IsGenCombSeq trigBasisH12 φ ↔
      ∃ (c₀ : ℕ → ℝ) (a b : ℕ → ℕ → ℝ) (d : ℕ → ℕ),
        IsComputableRealSeq c₀ ∧ IsComputableRealDoubleSeq a ∧ IsComputableRealDoubleSeq b ∧
        Computable d ∧ ∀ n : ℕ, φ n = trigPolyH12 (c₀ n) (a n) (b n) (d n) := by
  have hlin : ∀ (c : ℕ → ℝ) (D : ℕ),
      (∑ m ∈ Finset.range (D + 1), c m • trigBasisH12 m).toLp =
        ContinuousMap.toLp (E := ℝ) 2 (haarAddCircle (T := 2 * Real.pi)) ℝ
          (∑ m ∈ Finset.range (D + 1), c m • trigBasisC m) := fun c D ↦ by
    induction D with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, CircleHalfSobolev.toLp_smul,
        toLp_trigBasisH12, map_smul, trigBasisL2]
    | succ D ih =>
      rw [Finset.sum_range_succ _ (D + 1), Finset.sum_range_succ _ (D + 1),
        CircleHalfSobolev.toLp_add, map_add, ih,
        CircleHalfSobolev.toLp_smul, toLp_trigBasisH12, trigBasisL2, ← map_smul]
  constructor
  · rintro ⟨c, d, hc, hd, heq⟩
    obtain ⟨c₀, a, b, d', hc₀, ha, hb, hd', h⟩ := isComputableTrigPolySeq_of_genComb c d hc hd
    refine ⟨c₀, a, b, d', hc₀, ha, hb, hd', fun n ↦ CircleHalfSobolev.toLp_injective ?_⟩
    rw [heq n, hlin]; dsimp [trigPolyH12, continuousToHalfSobolev]
    congr 1; ext θ; rw [ContinuousMap.sum_apply]; simpa [trigBasisC] using congrFun (h n) θ
  · rintro ⟨c₀, a, b, d, hc₀, ha, hb, hd, heq⟩
    obtain ⟨c, D, hc, hD, h⟩ := exists_genComb_of_isComputableTrigPolySeq
      ⟨c₀, a, b, d, hc₀, ha, hb, hd, fun _ ↦ rfl⟩
    refine ⟨c, D, hc, hD, fun n ↦ CircleHalfSobolev.toLp_injective ?_⟩
    rw [heq n, hlin]; dsimp [trigPolyH12, continuousToHalfSobolev]
    congr 1; ext θ; rw [ContinuousMap.sum_apply]; simpa [trigBasisC] using h n θ

private lemma isComputableRealSeq_norm_trigBasisC {φ : ℕ → C(CircleDomain, ℝ)}
    (hφ : IsGenCombSeq trigBasisC φ) : IsComputableRealSeq fun n ↦ ‖φ n‖ := by
  obtain ⟨c₀, a, b, d, hc₀, ha, hb, hd, heq⟩ := isGenCombSeq_trigBasisC_iff.mp hφ
  let L : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range (d n), ((k + 1 : ℝ) * (|a n k| + |b n k|))
  have hL : IsComputableRealSeq L := by
    have hk1 : IsComputableRealDoubleSeq fun _ k ↦ (k + 1 : ℝ) :=
      (isComputableRealDoubleSeq_nat (Computable.succ.comp .snd).to₂).of_eq fun i ↦ by
        simp [Nat.unpaired, Nat.cast_succ]
    exact (hk1.mul (ha.abs.add hb.abs)).sum_range hd
  obtain ⟨qL, hqL, hqL_err⟩ := isComputableRealSeq_iff_exists_rat_approx.mp hL
  let B : ℕ → ℕ := fun n ↦ (qL n 0).num.natAbs + 1
  have hB_comp : Computable B :=
    Computable.succ.comp (primrec_int_natAbs.to_comp.comp
      (hqL.comp .id (.const 0)).num)
  have hL_le : ∀ n, L n ≤ (B n : ℝ) := fun n ↦ by
    have h1 : L n - (qL n 0 : ℝ) < 1 := by simpa using (abs_lt.mp (hqL_err n 0)).2
    have h2 : (qL n 0 : ℝ) ≤ ((qL n 0).num.natAbs : ℝ) :=
      (le_abs_self _).trans (abs_rat_le_natAbs_num (qL n 0))
    dsimp [B]; push_cast; linarith
  have hlip : ∀ n (s t : ℝ), |φ n (s : CircleDomain) - φ n (t : CircleDomain)| ≤ L n * |s - t| := by
    intro n s t
    have hs : φ n (s : CircleDomain) = trigPoly (c₀ n) (a n) (b n) (d n) (s : CircleDomain) :=
      congrFun (heq n) (s : CircleDomain)
    have ht : φ n (t : CircleDomain) = trigPoly (c₀ n) (a n) (b n) (d n) (t : CircleDomain) :=
      congrFun (heq n) (t : CircleDomain)
    rw [hs, ht]
    dsimp [trigPoly, L]
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    have hc_lip : |Real.cos ((k + 1 : ℕ) * s) - Real.cos ((k + 1 : ℕ) * t)| ≤
        (k + 1 : ℝ) * |s - t| :=
      (Real.abs_cos_sub_cos_le _ _).trans_eq
        (by rw [← mul_sub, abs_mul, Nat.cast_succ, abs_of_pos (by positivity)])
    have hs_lip : |Real.sin ((k + 1 : ℕ) * s) - Real.sin ((k + 1 : ℕ) * t)| ≤
        (k + 1 : ℝ) * |s - t| :=
      (Real.abs_sin_sub_sin_le _ _).trans_eq
        (by rw [← mul_sub, abs_mul, Nat.cast_succ, abs_of_pos (by positivity)])
    simp only [realCosMode_coe, realSinMode_coe]
    rw [show a n k * Real.cos ((k + 1 : ℕ) * s) + b n k * Real.sin ((k + 1 : ℕ) * s) -
        (a n k * Real.cos ((k + 1 : ℕ) * t) + b n k * Real.sin ((k + 1 : ℕ) * t)) =
      a n k * (Real.cos ((k + 1 : ℕ) * s) - Real.cos ((k + 1 : ℕ) * t)) +
        b n k * (Real.sin ((k + 1 : ℕ) * s) - Real.sin ((k + 1 : ℕ) * t)) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul_of_nonneg_left hc_lip (abs_nonneg (a n k))
    have h2 := mul_le_mul_of_nonneg_left hs_lip (abs_nonneg (b n k))
    linarith
  let G : ℕ → ℕ → ℕ := fun n N ↦ 8 * B n * 2 ^ N
  have hG_pos : ∀ n N, 0 < G n N := fun n N ↦ by dsimp [G, B]; positivity
  have hG_comp : Computable₂ G :=
    (Primrec.nat_mul.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (.const 8) (hB_comp.comp .fst))
      (primrec_nat_pow.to_comp.comp (.const 2) .snd)).to₂
  let gridVal : ℕ → ℕ → ℝ := fun p j ↦
    let n := p.unpair.1
    let N := p.unpair.2
    let θ := 2 * Real.pi * (j : ℝ) / (G n N : ℝ)
    |c₀ n + ∑ k ∈ Finset.range (d n),
      (a n k * Real.cos ((k + 1 : ℝ) * θ) + b n k * Real.sin ((k + 1 : ℝ) * θ))|
  have hgrid_comp : IsComputableRealDoubleSeq gridVal := by
    have hn : Computable fun p : ℕ ↦ p.unpair.1 := Computable.fst.comp .unpair
    have hN : Computable fun p : ℕ ↦ p.unpair.2 := Computable.snd.comp .unpair
    have hθ : IsComputableRealDoubleSeq fun p j ↦
        2 * Real.pi * (j : ℝ) / (G p.unpair.1 p.unpair.2 : ℝ) := by
      have h2pi : IsComputableRealDoubleSeq fun _ _ ↦ 2 * Real.pi :=
        isComputableReal_two_pi.constSeq.comp (.const 0)
      have hj : IsComputableRealDoubleSeq fun _ j ↦ (j : ℝ) :=
        isComputableRealDoubleSeq_nat Computable.snd.to₂
      have hg : IsComputableRealDoubleSeq fun p _ ↦ (G p.unpair.1 p.unpair.2 : ℝ) :=
        isComputableRealDoubleSeq_nat (hG_comp.comp (hn.comp .fst) (hN.comp .fst)).to₂
      exact (h2pi.mul hj).div hg fun p _ ↦ Nat.cast_ne_zero.mpr (hG_pos _ _).ne'
    let inner : ℕ → ℕ → ℝ := fun q k ↦
      let p := q.unpair.1
      let j := q.unpair.2
      let n := p.unpair.1
      let N := p.unpair.2
      let θ := 2 * Real.pi * (j : ℝ) / (G n N : ℝ)
      a n k * Real.cos ((k + 1 : ℝ) * θ) + b n k * Real.sin ((k + 1 : ℝ) * θ)
    have hinner : IsComputableRealDoubleSeq inner := by
      have hp : Computable fun i : ℕ ↦ i.unpair.1.unpair.1 :=
        Computable.fst.comp (Computable.unpair.comp (Computable.fst.comp .unpair))
      have hj : Computable fun i : ℕ ↦ i.unpair.1.unpair.2 :=
        Computable.snd.comp (Computable.unpair.comp (Computable.fst.comp .unpair))
      have hnn : Computable fun i : ℕ ↦ i.unpair.1.unpair.1.unpair.1 :=
        Computable.fst.comp (Computable.unpair.comp hp)
      have hk : Computable fun i : ℕ ↦ i.unpair.2 := Computable.snd.comp .unpair
      have ha' : IsComputableRealDoubleSeq fun q k ↦ a q.unpair.1.unpair.1 k :=
        (ha.comp (Primrec₂.natPair.to_comp.comp hnn hk)).of_eq fun i ↦ by
          simp [Nat.unpaired, Nat.unpair_pair]
      have hb' : IsComputableRealDoubleSeq fun q k ↦ b q.unpair.1.unpair.1 k :=
        (hb.comp (Primrec₂.natPair.to_comp.comp hnn hk)).of_eq fun i ↦ by
          simp [Nat.unpaired, Nat.unpair_pair]
      have hθ' : IsComputableRealDoubleSeq fun q _ ↦
          2 * Real.pi * (q.unpair.2 : ℝ) / (G q.unpair.1.unpair.1 q.unpair.1.unpair.2 : ℝ) :=
        (hθ.comp (Primrec₂.natPair.to_comp.comp hp hj)).of_eq fun i ↦ by
          simp [Nat.unpaired]
      have hk1 : IsComputableRealDoubleSeq fun _ k ↦ (k + 1 : ℝ) :=
        (isComputableRealDoubleSeq_nat (Computable.succ.comp .snd).to₂).of_eq fun i ↦ by
          simp [Nat.unpaired]
      have hang := hk1.mul hθ'
      exact (ha'.mul hang.cos).add (hb'.mul hang.sin)
    have hsum : IsComputableRealDoubleSeq fun p j ↦
        ∑ k ∈ Finset.range (d p.unpair.1), inner (Nat.pair p j) k :=
      (hinner.sum_range (hd.comp (hn.comp (Computable.fst.comp .unpair)))).of_eq fun i ↦ by
        simp [Nat.unpaired]
    have hc0' : IsComputableRealDoubleSeq fun p _ ↦ c₀ p.unpair.1 :=
      hc₀.comp (hn.comp (Computable.fst.comp .unpair))
    exact (hc0'.add hsum).abs.of_eq fun i ↦ by
      simp [gridVal, inner, Nat.unpaired]
  let M : ℕ → ℕ → ℝ := fun n N ↦
    (Finset.range (G n N)).sup' ⟨0, Finset.mem_range.mpr (hG_pos n N)⟩ (gridVal (Nat.pair n N))
  have hM : IsComputableRealDoubleSeq M := by
    have hg1 : Computable fun p : ℕ ↦ G p.unpair.1 p.unpair.2 - 1 :=
      Primrec.pred.to_comp.comp
        (hG_comp.comp (Computable.fst.comp .unpair) (Computable.snd.comp .unpair))
    have hs := hgrid_comp.sup'_range hg1
    refine (hs.comp .id).of_eq fun p ↦ ?_
    dsimp [Nat.unpaired, M]
    have hpos := hG_pos p.unpair.1 p.unpair.2
    simp [Nat.pair_unpair, Nat.sub_add_cancel hpos]
  refine hM.effectiveLimit (Computable.snd (α := ℕ) (β := ℕ)).to₂ fun n N k hk ↦ ?_
  have hgrid_eq : ∀ j, gridVal (Nat.pair n k) j =
      |φ n ((2 * Real.pi * (j : ℝ) / (G n k : ℝ) : ℝ) : CircleDomain)| := fun j ↦ by
    have h1 : φ n ((2 * Real.pi * (j : ℝ) / (G n k : ℝ) : ℝ) : CircleDomain) =
        trigPoly (c₀ n) (a n) (b n) (d n)
          ((2 * Real.pi * (j : ℝ) / (G n k : ℝ) : ℝ) : CircleDomain) :=
      congrFun (heq n) ((2 * Real.pi * (j : ℝ) / (G n k : ℝ) : ℝ) : CircleDomain)
    rw [h1]; simp [gridVal, trigPoly, Nat.unpair_pair, Nat.cast_succ]
  have hM_le : M n k ≤ ‖φ n‖ := by
    refine Finset.sup'_le _ _ fun j _ ↦ ?_
    rw [hgrid_eq j]; simpa [Real.norm_eq_abs] using (φ n).norm_coe_le_norm _
  have hnorm_le : ‖φ n‖ ≤ M n k + (2 : ℝ) ^ (-(k : ℤ)) := by
    rw [ContinuousMap.norm_le _ (by
      have h0 : 0 ≤ M n k := (abs_nonneg _).trans
        (Finset.le_sup' (gridVal (Nat.pair n k)) (Finset.mem_range.mpr (hG_pos n k)))
      positivity)]
    intro x
    obtain ⟨t, ht, rfl⟩ := _root_.AddCircle.eq_coe_Ico (p := 2 * Real.pi) x
    have ht0 : 0 ≤ t := ht.1
    set g := G n k
    have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (hG_pos n k)
    let j : ℕ := ⌊t * (g : ℝ) / (2 * Real.pi)⌋₊
    have hj_lt : j < g := by
      have hlt : t * (g : ℝ) / (2 * Real.pi) < (g : ℝ) := by
        rw [div_lt_iff₀ Real.two_pi_pos]; nlinarith [ht.2, hg_pos]
      exact (Nat.floor_lt (by positivity)).mpr hlt
    set s := 2 * Real.pi * (j : ℝ) / (g : ℝ)
    have hts : |t - s| ≤ 2 * Real.pi / (g : ℝ) := by
      have h1 : (j : ℝ) ≤ t * (g : ℝ) / (2 * Real.pi) := Nat.floor_le (by positivity)
      have h2 : t * (g : ℝ) / (2 * Real.pi) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
      have hs_le : s ≤ t := by
        dsimp [s]; rw [div_le_iff₀ hg_pos]
        have := (le_div_iff₀ Real.two_pi_pos).mp h1; linarith
      have ht_lt : t < s + 2 * Real.pi / (g : ℝ) := by
        dsimp [s]; rw [← add_div, lt_div_iff₀ hg_pos]
        have := (div_lt_iff₀ Real.two_pi_pos).mp h2; linarith
      rw [abs_of_nonneg (sub_nonneg.mpr hs_le)]; linarith
    have hval_le : |φ n (s : CircleDomain)| ≤ M n k := by
      rw [← hgrid_eq j]
      exact Finset.le_sup' (gridVal (Nat.pair n k)) (Finset.mem_range.mpr hj_lt)
    have herr : L n * |t - s| ≤ (2 : ℝ) ^ (-(k : ℤ)) := by
      have hpi4 : 2 * Real.pi ≤ 8 := by linarith [Real.pi_le_four]
      have hL_nn : 0 ≤ L n := Finset.sum_nonneg fun _ _ ↦ by positivity
      calc L n * |t - s|
          ≤ (B n : ℝ) * (8 / (g : ℝ)) :=
            mul_le_mul (hL_le n)
              (hts.trans (div_le_div_of_nonneg_right hpi4 hg_pos.le))
              (abs_nonneg _) (Nat.cast_nonneg _)
        _ = (2 : ℝ) ^ (-(k : ℤ)) := by
            dsimp [g, G]; push_cast
            have hB0 : (B n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by dsimp [B]; omega)
            rw [zpow_neg, zpow_natCast]; field_simp
    have htri : |φ n (t : CircleDomain)| ≤
        |φ n (s : CircleDomain)| + |φ n (t : CircleDomain) - φ n (s : CircleDomain)| := by
      simpa using abs_add_le (φ n (s : CircleDomain))
        (φ n (t : CircleDomain) - φ n (s : CircleDomain))
    rw [Real.norm_eq_abs]; linarith [htri, hval_le, (hlip n t s).trans herr]
  refine (abs_le.mpr ⟨by linarith, by linarith⟩).trans ?_
  exact zpow_le_zpow_right₀ one_le_two (by omega)

private lemma isComputableRealSeq_norm_trigBasisL2
    {φ : ℕ → Lp ℝ 2 (haarAddCircle (T := 2 * Real.pi))}
    (hφ : IsGenCombSeq trigBasisL2 φ) : IsComputableRealSeq fun n ↦ ‖φ n‖ := by
  obtain ⟨c, d, hc, hd, heq⟩ := hφ
  obtain ⟨c₀, a, b, d', hc₀, ha, hb, hd', hpoly⟩ := isComputableTrigPolySeq_of_genComb c d hc hd
  have hsq : ∀ n, ‖φ n‖ ^ 2 = c₀ n ^ 2 +
      (1 / 2 : ℝ) * ∑ k ∈ Finset.range (d' n), (a n k ^ 2 + b n k ^ 2) := fun n ↦ by
    let p : C(CircleDomain, ℝ) := ⟨trigPoly (c₀ n) (a n) (b n) (d' n), continuous_trigPoly ..⟩
    have hφp : φ n = ContinuousMap.toLp (E := ℝ) 2 (haarAddCircle (T := 2 * Real.pi)) ℝ p := by
      rw [heq n]
      have hmap : ∑ m ∈ Finset.range (d n + 1), c n m • trigBasisL2 m =
          ContinuousMap.toLp (E := ℝ) 2 (haarAddCircle (T := 2 * Real.pi)) ℝ
            (∑ m ∈ Finset.range (d n + 1), c n m • trigBasisC m) := by
        dsimp [trigBasisL2]; simp [map_sum, map_smul]
      rw [hmap]; congr 1; ext θ; rw [ContinuousMap.coe_sum]
      simpa [p, trigBasisC] using congrFun (hpoly n) θ
    rw [hφp, ← real_inner_self_eq_norm_sq, L2.inner_def]
    have hae := ContinuousMap.coeFn_toLp (E := ℝ) (p := 2) (𝕜 := ℝ)
      (haarAddCircle (T := 2 * Real.pi)) p
    have hint : (∫ θ, ⟪(ContinuousMap.toLp (E := ℝ) 2 haarAddCircle ℝ p) θ,
        (ContinuousMap.toLp (E := ℝ) 2 haarAddCircle ℝ p) θ⟫_ℝ ∂haarAddCircle) =
        ∫ θ, (p θ) ^ 2 ∂haarAddCircle :=
      integral_congr_ae (hae.mono fun θ hθ ↦ by
        dsimp only; rw [real_inner_self_eq_norm_sq, hθ, Real.norm_eq_abs, sq_abs])
    rw [hint, integral_sq_eq_realCosCoeff_zero_add_tsum
      (p.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    change realCosCoeff (trigPoly (c₀ n) (a n) (b n) (d' n)) 0 ^ 2 / 4 +
        (1 / 2) * ∑' k, (realCosCoeff (trigPoly (c₀ n) (a n) (b n) (d' n)) (k + 1) ^ 2 +
          realSinCoeff (trigPoly (c₀ n) (a n) (b n) (d' n)) (k + 1) ^ 2) = _
    rw [(fourierCoeff_trigPoly (c₀ n) (a n) (b n) (d' n) 0).1,
      tsum_eq_sum (s := Finset.range (d' n)) fun k hk ↦ by
        rw [Finset.mem_range, not_lt] at hk
        simp [(fourierCoeff_trigPoly ..).1, (fourierCoeff_trigPoly ..).2,
          show ¬ k + 1 ≤ d' n by omega]]
    have hsum : ∑ k ∈ Finset.range (d' n),
        (realCosCoeff (trigPoly (c₀ n) (a n) (b n) (d' n)) (k + 1) ^ 2 +
          realSinCoeff (trigPoly (c₀ n) (a n) (b n) (d' n)) (k + 1) ^ 2) =
        ∑ k ∈ Finset.range (d' n), (a n k ^ 2 + b n k ^ 2) :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [Finset.mem_range] at hk
        simp [(fourierCoeff_trigPoly ..).1, (fourierCoeff_trigPoly ..).2,
          Nat.succ_le_of_lt hk]
    rw [hsum]; simp only [↓reduceIte]; ring
  have hsum_comp : IsComputableRealSeq fun n ↦
      c₀ n ^ 2 + (1 / 2 : ℝ) * ∑ k ∈ Finset.range (d' n), (a n k ^ 2 + b n k ^ 2) :=
    (hc₀.mul hc₀).add ((isComputableReal_rat (1 / 2)).constSeq.mul
      (((ha.mul ha).add (hb.mul hb)).sum_range hd')) |>.of_eq fun n ↦ by simp [sq]
  exact hsum_comp.sqrt.of_eq fun n ↦ by rw [← hsq n, Real.sqrt_sq (norm_nonneg _)]

private lemma isComputableRealSeq_norm_trigBasisH12 {φ : ℕ → HalfSobolevCircle}
    (hφ : IsGenCombSeq trigBasisH12 φ) : IsComputableRealSeq fun n ↦ ‖φ n‖ := by
  obtain ⟨c₀, a, b, d, hc₀, ha, hb, hd, heq⟩ := isGenCombSeq_trigBasisH12_iff.mp hφ
  have hsq : ∀ n, ‖φ n‖ ^ 2 = c₀ n ^ 2 +
      (1 / 2 : ℝ) * ∑ k ∈ Finset.range (d n), (k + 1 : ℝ) * (a n k ^ 2 + b n k ^ 2) := fun n ↦ by
    rw [heq n, CircleHalfSobolev.norm_sq_eq, toLp_trigPolyH12]
    have hae := ContinuousMap.coeFn_toLp (E := ℝ) (p := 2) (𝕜 := ℝ)
      (haarAddCircle (T := 2 * Real.pi))
      ⟨trigPoly (c₀ n) (a n) (b n) (d n), continuous_trigPoly ..⟩
    rw [realCosCoeff_congr_ae hae, circleDirichletEnergy_congr_ae hae]
    change realCosCoeff (trigPoly (c₀ n) (a n) (b n) (d n)) 0 ^ 2 / 4 +
      (circleDirichletEnergy (trigPoly (c₀ n) (a n) (b n) (d n))).toReal = _
    rw [(fourierCoeff_trigPoly ..).1, boundaryDirichletEnergy_trigPoly,
      ENNReal.toReal_ofReal (by positivity)]
    simp only [↓reduceIte]; ring
  have hk1 : IsComputableRealDoubleSeq fun _ k ↦ (k + 1 : ℝ) :=
    (isComputableRealDoubleSeq_nat (Computable.succ.comp .snd).to₂).of_eq fun i ↦ by
      simp [Nat.unpaired, Nat.cast_succ]
  have hsum_comp : IsComputableRealSeq fun n ↦ c₀ n ^ 2 +
      (1 / 2 : ℝ) * ∑ k ∈ Finset.range (d n), (k + 1 : ℝ) * (a n k ^ 2 + b n k ^ 2) :=
    ((hc₀.mul hc₀).add ((isComputableReal_rat (1 / 2)).constSeq.mul
      ((hk1.mul ((ha.mul ha).add (hb.mul hb))).sum_range hd))).of_eq fun n ↦ by simp [sq]
  exact hsum_comp.sqrt.of_eq fun n ↦ by rw [← hsq n, Real.sqrt_sq (norm_nonneg _)]

/-- Definition 7 for `C(∂𝔻)`: canonical Pour-El–Richards Banach computability structure on
`C(∂𝔻)` generated by the trigonometric basis (`Axioms 1–3`). -/
def continuousCircleComputability : BanachComputabilityStructure C(CircleDomain, ℝ) :=
  BanachComputabilityStructure.ofGeneratingSeq trigBasisC isComputableRealSeq_norm_trigBasisC

/-- Definition 7 for `L²(∂𝔻)`: canonical Pour-El–Richards Banach computability structure on
`L²(∂𝔻)` generated by the trigonometric basis (`Axioms 1–3`). -/
def l2CircleComputability :
    BanachComputabilityStructure (Lp ℝ 2 (haarAddCircle (T := 2 * Real.pi))) :=
  BanachComputabilityStructure.ofGeneratingSeq trigBasisL2 isComputableRealSeq_norm_trigBasisL2

/-- Definition 7 for `H^{1/2}(∂𝔻)`: canonical Pour-El–Richards Banach computability structure on
`H^{1/2}(∂𝔻)` generated by the trigonometric basis (`Axioms 1–3`). -/
def halfSobolevCircleComputability : BanachComputabilityStructure HalfSobolevCircle :=
  BanachComputabilityStructure.ofGeneratingSeq trigBasisH12 isComputableRealSeq_norm_trigBasisH12

/-- `C_c(∂𝔻)`: computable continuous functions on the unit circle `∂𝔻`. -/
abbrev IsComputableContinuous (f : C(CircleDomain, ℝ)) : Prop :=
  continuousCircleComputability.IsComputable f

/-- `L²_c(∂𝔻)`: computable functions in `L²(∂𝔻)`. -/
abbrev IsComputableL2 (f : Lp ℝ 2 (haarAddCircle (T := 2 * Real.pi))) : Prop :=
  l2CircleComputability.IsComputable f

/-- `H^{1/2}_c(∂𝔻)`: computable functions in `H^{1/2}(∂𝔻)`. -/
abbrev IsComputableHalfSobolev (f : HalfSobolevCircle) : Prop :=
  halfSobolevCircleComputability.IsComputable f

/-- Definition 7(1) characterization of `C_c(∂𝔻)` via effective convergence of computable
sequences of trigonometric polynomials (`equ:TrigPoly`). -/
theorem isComputableContinuous_iff (f : C(CircleDomain, ℝ)) :
    IsComputableContinuous f ↔
      ∃ φ : ℕ → C(CircleDomain, ℝ),
        IsComputableTrigPolySeq (fun n θ ↦ φ n θ) ∧ EffectivelyConvergesInNorm φ f := by
  rw [IsComputableContinuous, continuousCircleComputability,
    BanachComputabilityStructure.isComputable_ofGeneratingSeq_iff]
  exact exists_congr fun φ ↦ and_congr_left' isGenCombSeq_trigBasisC_iff

/-- Definition 7(1) characterization of `H^{1/2}_c(∂𝔻)` via effective convergence of computable
sequences of trigonometric polynomials (`equ:TrigPoly`). -/
theorem isComputableHalfSobolev_iff (f : HalfSobolevCircle) :
    IsComputableHalfSobolev f ↔
      ∃ (c₀ : ℕ → ℝ) (a b : ℕ → ℕ → ℝ) (d : ℕ → ℕ),
        IsComputableRealSeq c₀ ∧ IsComputableRealDoubleSeq a ∧ IsComputableRealDoubleSeq b ∧
        Computable d ∧
        EffectivelyConvergesInNorm (fun n ↦ trigPolyH12 (c₀ n) (a n) (b n) (d n)) f := by
  rw [IsComputableHalfSobolev, halfSobolevCircleComputability,
    BanachComputabilityStructure.isComputable_ofGeneratingSeq_iff]
  constructor
  · rintro ⟨φ, hφ, hconv⟩
    obtain ⟨c₀, a, b, d, hc₀, ha, hb, hd, heq⟩ := isGenCombSeq_trigBasisH12_iff.mp hφ
    refine ⟨c₀, a, b, d, hc₀, ha, hb, hd, ?_⟩
    simpa [funext heq] using hconv
  · rintro ⟨c₀, a, b, d, hc₀, ha, hb, hd, hconv⟩
    exact ⟨_, isGenCombSeq_trigBasisH12_iff.mpr ⟨c₀, a, b, d, hc₀, ha, hb, hd, fun _ ↦ rfl⟩,
      hconv⟩

private lemma range_trigBasisC_eq : Set.range trigBasisC = realTrigModeContinuousSet := by
  ext f; simp only [Set.mem_range, mem_realTrigModeContinuousSet_iff]
  constructor
  · rintro ⟨_ | n, rfl⟩
    · left; ext θ; simp [trigBasisC, trigBasisFn]
    · right; dsimp [trigBasisC, trigBasisFn]
      split_ifs
      · left; exact ⟨n / 2, rfl⟩
      · right; exact ⟨n / 2, rfl⟩
  · rintro (rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩)
    · exact ⟨0, by ext θ; simp [trigBasisC, trigBasisFn]⟩
    · exact ⟨2 * k + 1, by
        ext θ; simp [trigBasisC, trigBasisFn, show (2 * k) % 2 = 0 by omega,
          show (2 * k) / 2 = k by omega]⟩
    · exact ⟨2 * k + 2, by
        ext θ; simp [trigBasisC, trigBasisFn, show (2 * k + 1) % 2 = 1 by omega,
          show (2 * k + 1) / 2 = k by omega]⟩

private lemma range_trigBasisH12_eq : Set.range trigBasisH12 = CircleHalfSobolev.trigModeSet := by
  ext u; simp only [Set.mem_range, CircleHalfSobolev.mem_trigModeSet_iff]
  constructor
  · rintro ⟨_ | n, rfl⟩
    · left; rfl
    · right; dsimp [trigBasisH12]; split_ifs
      · left; exact ⟨n / 2, rfl⟩
      · right; exact ⟨n / 2, rfl⟩
  · rintro (rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨2 * k + 1, by simp [trigBasisH12, show (2 * k) % 2 = 0 by omega,
        show (2 * k) / 2 = k by omega]⟩
    · exact ⟨2 * k + 2, by simp [trigBasisH12, show (2 * k + 1) % 2 = 1 by omega,
        show (2 * k + 1) / 2 = k by omega]⟩

/-- Remark 5: `C(∂𝔻)`, `L²(∂𝔻)`, and `H^{1/2}(∂𝔻)` are effectively separable Banach spaces with
effective generating set given by the trigonometric basis `{1, cos(nθ), sin(nθ)}`. -/
theorem isEffectivelySeparable_circleSpaces :
    continuousCircleComputability.IsEffectivelySeparable ∧
      l2CircleComputability.IsEffectivelySeparable ∧
      halfSobolevCircleComputability.IsEffectivelySeparable := by
  have hdC : (Submodule.span ℝ (Set.range trigBasisC)).topologicalClosure = ⊤ := by
    rw [range_trigBasisC_eq]; exact span_real_realTrigModeContinuousSet_closure_eq_top
  have hdH : (Submodule.span ℝ (Set.range trigBasisH12)).topologicalClosure = ⊤ := by
    rw [range_trigBasisH12_eq]; exact CircleHalfSobolev.span_real_trigModeSet_closure_eq_top
  have hdL : (Submodule.span ℝ (Set.range trigBasisL2)).topologicalClosure = ⊤ := by
    rw [← Submodule.dense_iff_topologicalClosure_eq_top, Metric.dense_iff]
    intro f ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_realFourierPartialSum_Lp f) ε hε
    refine ⟨_, hN N le_rfl, ?_⟩
    have hmem : ContinuousMap.toLp (E := ℝ) 2 (haarAddCircle (T := 2 * Real.pi)) ℝ
        ⟨realFourierPartialSum f N, continuous_realFourierPartialSum f N⟩ =
        ∑ m ∈ Finset.range (2 * N + 1),
          (match m with
            | 0 => realCosCoeff f 0 / 2
            | j + 1 => if j % 2 = 0 then realCosCoeff f (j / 2 + 1)
                       else realSinCoeff f (j / 2 + 1)) • trigBasisL2 m := by
      dsimp [trigBasisL2]
      simp_rw [← map_smul]
      rw [← map_sum]; congr 1; ext θ
      have h := trigPoly_eq_sum_trigBasisFn (realCosCoeff f 0 / 2)
        (fun k ↦ realCosCoeff f (k + 1)) (fun k ↦ realSinCoeff f (k + 1)) N θ
      simpa [realFourierPartialSum_apply, trigPoly, trigBasisC] using h
    rw [hmem]
    exact Submodule.sum_mem _ fun m _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
  exact ⟨BanachComputabilityStructure.isEffectivelySeparable_ofGeneratingSeq _ _ hdC,
    BanachComputabilityStructure.isEffectivelySeparable_ofGeneratingSeq _ _ hdL,
    BanachComputabilityStructure.isEffectivelySeparable_ofGeneratingSeq _ _ hdH⟩

/-- Remark 7: every `f ∈ C_c(∂𝔻)` is Banach–Mazur computable on `∂𝔻`. -/
theorem isBanachMazurComputable_of_computableContinuous {f : C(CircleDomain, ℝ)}
    (hf : IsComputableContinuous f) : IsBanachMazurComputable f := by
  obtain ⟨φ, ⟨c₀, a, b, d, hc₀, ha, hb, hd, heq⟩, e, he, hconv⟩ :=
    (isComputableContinuous_iff f).mp hf
  intro θ hθ
  let approx : ℕ → ℕ → ℝ := fun n k ↦ φ k (θ n : CircleDomain)
  have happrox : IsComputableRealDoubleSeq approx := by
    let term : ℕ → ℕ → ℝ := fun p j ↦
      let n := p.unpair.1
      let k := p.unpair.2
      a k j * Real.cos ((j + 1 : ℝ) * θ n) + b k j * Real.sin ((j + 1 : ℝ) * θ n)
    have hterm : IsComputableRealDoubleSeq term := by
      have hn : Computable fun i : ℕ ↦ i.unpair.1.unpair.1 :=
        Computable.fst.comp (Computable.unpair.comp (Computable.fst.comp .unpair))
      have hk : Computable fun i : ℕ ↦ i.unpair.1.unpair.2 :=
        Computable.snd.comp (Computable.unpair.comp (Computable.fst.comp .unpair))
      have hj : Computable fun i : ℕ ↦ i.unpair.2 := Computable.snd.comp .unpair
      have ha' : IsComputableRealDoubleSeq fun p j ↦ a p.unpair.2 j :=
        (ha.comp (Primrec₂.natPair.to_comp.comp hk hj)).of_eq fun i ↦ by
          simp [Nat.unpaired, Nat.unpair_pair]
      have hb' : IsComputableRealDoubleSeq fun p j ↦ b p.unpair.2 j :=
        (hb.comp (Primrec₂.natPair.to_comp.comp hk hj)).of_eq fun i ↦ by
          simp [Nat.unpaired, Nat.unpair_pair]
      have hj1 : IsComputableRealDoubleSeq fun _ j ↦ (j + 1 : ℝ) :=
        (isComputableRealDoubleSeq_nat (Computable.succ.comp .snd).to₂).of_eq fun i ↦ by
          simp [Nat.unpaired, Nat.cast_succ]
      have hθ' : IsComputableRealDoubleSeq fun p _ ↦ θ p.unpair.1 := hθ.comp hn
      have hang := hj1.mul hθ'
      exact (ha'.mul hang.cos).add (hb'.mul hang.sin)
    have hsum := hterm.sum_range (hd.comp (Computable.snd.comp .unpair))
    have hc0' : IsComputableRealSeq fun p : ℕ ↦ c₀ p.unpair.2 :=
      hc₀.comp (Computable.snd.comp .unpair)
    refine (hc0'.add hsum).of_eq fun p ↦ ?_
    dsimp [Nat.unpaired, approx, term]
    have h : φ p.unpair.2 (θ p.unpair.1 : CircleDomain) =
        trigPoly (c₀ p.unpair.2) (a p.unpair.2) (b p.unpair.2) (d p.unpair.2)
          (θ p.unpair.1 : CircleDomain) :=
      congrFun (heq p.unpair.2) (θ p.unpair.1 : CircleDomain)
    rw [h]; simp [trigPoly, Nat.cast_succ]
  refine happrox.effectiveLimit (he.comp .snd).to₂ fun n N k hk ↦ ?_
  have h1 : |f (θ n : CircleDomain) - φ k (θ n : CircleDomain)| ≤ ‖f - φ k‖ := by
    simpa [Real.norm_eq_abs] using (f - φ k).norm_coe_le_norm (θ n : CircleDomain)
  rw [abs_sub_comm]; exact (h1.trans (hconv N k hk).le)

/-- Prepending a computable real `x` to a computable sequence `s` yields a computable sequence. -/
theorem isComputableRealSeq_cons {x : ℝ} (hx : IsComputableReal x) {s : ℕ → ℝ}
    (hs : IsComputableRealSeq s) :
    IsComputableRealSeq (fun n ↦ match n with | 0 => x | k + 1 => s k) := by
  have hind0 : IsComputableRealSeq fun n ↦ if n = 0 then (1 : ℝ) else 0 := by
    have hp : Computable fun p : ℕ × ℕ ↦ decide (p.1 = 0) :=
      (Primrec.beq.to_comp.comp .fst (.const 0)).of_eq fun p ↦ by
        by_cases h : p.1 = 0 <;> simp [h]
    exact ((isComputableRealDoubleSeq_indicator hp.to₂).comp
      (Primrec₂.natPair.to_comp.comp .id (.const 0))).of_eq fun n ↦ by
      simp [Nat.unpaired, Nat.unpair_pair]
  have hind1 : IsComputableRealSeq fun n ↦ if n = 0 then (0 : ℝ) else 1 :=
    (isComputableReal_one.constSeq.sub hind0).of_eq fun n ↦ by split_ifs <;> norm_num
  refine ((hind0.mul hx.constSeq).add (hind1.mul (hs.comp Primrec.pred.to_comp))).of_eq fun n ↦ ?_
  cases n <;> simp

/-- Since `haarAddCircle` is a probability measure, `‖toLp g‖_{L²} ≤ ‖g‖_∞`. -/
theorem norm_toLp_circle_le (g : C(CircleDomain, ℝ)) :
    ‖ContinuousMap.toLp (E := ℝ) 2 (haarAddCircle (T := 2 * Real.pi)) ℝ g‖ ≤ ‖g‖ := by
  have h1 := MeasureTheory.Lp.norm_le_of_ae_bound
    (f := ContinuousMap.toLp (E := ℝ) 2 (haarAddCircle (T := 2 * Real.pi)) ℝ g)
    (C := ‖g‖) (norm_nonneg _)
    ((ContinuousMap.coeFn_toLp _ g).mono fun θ hθ ↦ by rw [hθ]; exact g.norm_coe_le_norm θ)
  simpa [MeasureTheory.measureUnivNNReal] using h1

/-- Sequence computability in `continuousCircleComputability` equals `IsGenComputableSeq`. -/
theorem isComputableSeq_continuousCircle_iff {S : ℕ → C(CircleDomain, ℝ)} :
    continuousCircleComputability.IsComputableSeq S ↔ IsGenComputableSeq trigBasisC S := by
  rw [continuousCircleComputability,
    BanachComputabilityStructure.isComputableSeq_ofGeneratingSeq_iff]

/-- Sequence computability in `halfSobolevCircleComputability` equals `IsGenComputableSeq`. -/
theorem isComputableSeq_halfSobolevCircle_iff {S : ℕ → HalfSobolevCircle} :
    halfSobolevCircleComputability.IsComputableSeq S ↔ IsGenComputableSeq trigBasisH12 S := by
  rw [halfSobolevCircleComputability,
    BanachComputabilityStructure.isComputableSeq_ofGeneratingSeq_iff]

/-- Continuous computable embedding `C_c(∂𝔻) ⊆ L²_c(∂𝔻)`. -/
theorem isComputableL2_of_computableContinuous {f : C(CircleDomain, ℝ)}
    (hf : IsComputableContinuous f) :
    IsComputableL2 (ContinuousMap.toLp (E := ℝ) 2 (haarAddCircle (T := 2 * Real.pi)) ℝ f) := by
  rw [IsComputableContinuous, continuousCircleComputability,
    BanachComputabilityStructure.isComputable_ofGeneratingSeq_iff] at hf
  obtain ⟨φ, ⟨c, d, hc, hd, heq⟩, e, he, hconv⟩ := hf
  rw [IsComputableL2, l2CircleComputability,
    BanachComputabilityStructure.isComputable_ofGeneratingSeq_iff]
  refine ⟨fun n ↦ ContinuousMap.toLp (E := ℝ) 2 haarAddCircle ℝ (φ n),
    ⟨c, d, hc, hd, fun n ↦ by dsimp only; rw [heq n]; simp [trigBasisL2, map_sum, map_smul]⟩,
    e, he, fun M n hn ↦ ?_⟩
  rw [← map_sub]
  have hle : ‖ContinuousMap.toLp (E := ℝ) 2 (haarAddCircle (T := 2 * Real.pi)) ℝ (f - φ n)‖ ≤
      ‖f - φ n‖ := by
    have h1 := MeasureTheory.Lp.norm_le_of_ae_bound
      (f := ContinuousMap.toLp (E := ℝ) 2 (haarAddCircle (T := 2 * Real.pi)) ℝ (f - φ n))
      (C := ‖f - φ n‖) (norm_nonneg _)
      ((ContinuousMap.coeFn_toLp _ (f - φ n)).mono fun θ hθ ↦ by
        rw [hθ]; exact (f - φ n).norm_coe_le_norm θ)
    simpa [MeasureTheory.measureUnivNNReal] using h1
  exact hle.trans_lt (hconv M n hn)

/-- Continuous computable embedding `H^{1/2}_c(∂𝔻) ⊆ L²_c(∂𝔻)`. -/
theorem isComputableL2_of_computableHalfSobolev {f : HalfSobolevCircle}
    (hf : IsComputableHalfSobolev f) : IsComputableL2 f.toLp := by
  rw [IsComputableHalfSobolev, halfSobolevCircleComputability,
    BanachComputabilityStructure.isComputable_ofGeneratingSeq_iff] at hf
  obtain ⟨φ, ⟨c, d, hc, hd, heq⟩, e, he, hconv⟩ := hf
  rw [IsComputableL2, l2CircleComputability,
    BanachComputabilityStructure.isComputable_ofGeneratingSeq_iff]
  refine ⟨fun n ↦ (φ n).toLp, ⟨c, d, hc, hd, fun n ↦ ?_⟩, e, he, fun M n hn ↦ ?_⟩
  · dsimp only; rw [heq n]
    have : ∀ D, (∑ k ∈ Finset.range D, c n k • trigBasisH12 k).toLp =
        ∑ k ∈ Finset.range D, c n k • trigBasisL2 k := fun D ↦ by
      induction D with
      | zero => simp
      | succ D ih => simp [Finset.sum_range_succ, ih, toLp_trigBasisH12]
    exact this (d n + 1)
  · rw [← CircleHalfSobolev.toLp_sub]
    exact (CircleHalfSobolev.norm_toLp_le (f - φ n)).trans_lt (hconv M n hn)

/-- For every `f ∈ L²_c(∂𝔻)`, its Fourier coefficient sequences `(aₙ(f))` and `(bₙ(f))` are
computable sequences of real numbers. -/
theorem isComputableRealSeq_fourierCoeff_of_computableL2
    {f : Lp ℝ 2 (haarAddCircle (T := 2 * Real.pi))} (hf : IsComputableL2 f) :
    IsComputableRealSeq (fourierCosCoeff f) ∧ IsComputableRealSeq (fourierSinCoeff f) := by
  rw [IsComputableL2, l2CircleComputability,
    BanachComputabilityStructure.isComputable_ofGeneratingSeq_iff] at hf
  obtain ⟨φ, ⟨c, d, hc, hd, heq⟩, e, he, hconv⟩ := hf
  obtain ⟨c₀, a, b, d', hc₀, ha, hb, hd', hpoly⟩ := isComputableTrigPolySeq_of_genComb c d hc hd
  have hφ_ae : ∀ k, (φ k : CircleDomain → ℝ) =ᵐ[haarAddCircle]
      trigPoly (c₀ k) (a k) (b k) (d' k) := fun k ↦ by
    let p : C(CircleDomain, ℝ) := ⟨trigPoly (c₀ k) (a k) (b k) (d' k), continuous_trigPoly ..⟩
    have hφp : φ k = ContinuousMap.toLp (E := ℝ) 2 haarAddCircle ℝ p := by
      rw [heq k]; dsimp [trigBasisL2]
      simp only [← map_smul, ← map_sum]; congr 1; ext θ; rw [ContinuousMap.sum_apply]
      simpa [p, trigBasisC] using congrFun (hpoly k) θ
    rw [hφp]; exact ContinuousMap.coeFn_toLp _ p
  let ac : ℕ → ℕ → ℝ := fun m k ↦
    if m = 0 then 2 * c₀ k else if m ≤ d' k then a k (m - 1) else 0
  let bs : ℕ → ℕ → ℝ := fun m k ↦
    if m = 0 then 0 else if m ≤ d' k then b k (m - 1) else 0
  have hind0 : IsComputableRealDoubleSeq fun m _ ↦ if m = 0 then (1 : ℝ) else 0 := by
    have hp : Computable fun p : ℕ × ℕ ↦ decide (p.1 = 0) :=
      (Primrec.beq.to_comp.comp .fst (.const 0)).of_eq fun p ↦ by
        by_cases h : p.1 = 0 <;> simp [h]
    exact (isComputableRealDoubleSeq_indicator hp.to₂).of_eq fun i ↦ by simp [Nat.unpaired]
  have hind1 : IsComputableRealDoubleSeq fun m k ↦
      if m ≠ 0 ∧ m ≤ d' k then (1 : ℝ) else 0 := by
    have hle_c : Computable fun p : ℕ × ℕ ↦ decide (p.1 ≤ d' p.2) :=
      (Primrec.beq.to_comp.comp
        (Primrec.nat_sub.to_comp.comp .fst (hd'.comp .snd)) (.const 0)).of_eq fun p ↦ by
          by_cases h : p.1 ≤ d' p.2 <;> simp [Nat.sub_eq_zero_iff_le, h]
    have hp : Computable fun p : ℕ × ℕ ↦ decide (p.1 ≠ 0 ∧ p.1 ≤ d' p.2) :=
      (Primrec.and.to_comp.comp
        (Primrec.not.to_comp.comp (Primrec.beq.to_comp.comp .fst (.const 0))) hle_c).of_eq
        fun p ↦ by by_cases h1 : p.1 = 0 <;> by_cases h2 : p.1 ≤ d' p.2 <;> simp [h1, h2]
    exact (isComputableRealDoubleSeq_indicator hp.to₂).of_eq fun i ↦ by simp [Nat.unpaired]
  have hsh : ∀ {u : ℕ → ℕ → ℝ}, IsComputableRealDoubleSeq u →
      IsComputableRealDoubleSeq fun m k ↦ u k (m - 1) := fun {u} hu ↦
    (hu.comp (Primrec₂.natPair.to_comp.comp (Computable.snd.comp .unpair)
      (Primrec.pred.to_comp.comp (Computable.fst.comp .unpair)))).of_eq fun i ↦ by
        simp [Nat.unpaired, Nat.unpair_pair]
  have hac : IsComputableRealDoubleSeq ac := by
    have h2c0 : IsComputableRealDoubleSeq fun _ k ↦ 2 * c₀ k :=
      ((isComputableReal_rat 2).constSeq.mul hc₀).comp (Computable.snd.comp .unpair)
    refine ((hind0.mul h2c0).add (hind1.mul (hsh ha))).of_eq fun p ↦ ?_
    dsimp [Nat.unpaired, ac]; rcases p.unpair.1 with _ | m
    · simp
    · by_cases h : m + 1 ≤ d' p.unpair.2 <;> simp [h]
  have hbs : IsComputableRealDoubleSeq bs := by
    refine (hind1.mul (hsh hb)).of_eq fun p ↦ ?_
    dsimp [Nat.unpaired, bs]; rcases p.unpair.1 with _ | m
    · simp
    · by_cases h : m + 1 ≤ d' p.unpair.2 <;> simp [h]
  have hmod : Computable₂ fun _ N : ℕ ↦ e (N + 1) := (he.comp (Computable.succ.comp .snd)).to₂
  have hpow : ∀ N : ℕ, 2 * (2 : ℝ) ^ (-((N + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-(N : ℤ)) := fun N ↦ by
    rw [show (2 : ℝ) * (2 : ℝ) ^ (-((N + 1 : ℕ) : ℤ)) =
      (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (-((N + 1 : ℕ) : ℤ)) by rw [zpow_one],
      ← zpow_add₀ two_ne_zero]; congr 1; push_cast; omega
  have hfi := (Lp.memLp f).integrable one_le_two
  refine ⟨hac.effectiveLimit hmod fun m N k hk ↦ ?_,
    hbs.effectiveLimit hmod fun m N k hk ↦ ?_⟩
  · have hφi := (Lp.memLp (φ k)).integrable one_le_two
    have heq_ac : ac m k = realCosCoeff (φ k) m := by
      rw [realCosCoeff_congr_ae (hφ_ae k), (fourierCoeff_trigPoly ..).1]
    rw [heq_ac, fourierCosCoeff, abs_sub_comm, ← realCosCoeff_sub hfi hφi,
      ← realCosCoeff_congr_ae (Lp.coeFn_sub f (φ k))]
    exact (abs_realCosCoeff_le_two_mul_Lp_norm (f - φ k) m).trans
      ((mul_le_mul_of_nonneg_left (hconv (N + 1) k hk).le two_pos.le).trans_eq (hpow N))
  · have hφi := (Lp.memLp (φ k)).integrable one_le_two
    have heq_bs : bs m k = realSinCoeff (φ k) m := by
      rw [realSinCoeff_congr_ae (hφ_ae k), (fourierCoeff_trigPoly ..).2]
    rw [heq_bs, fourierSinCoeff, abs_sub_comm, ← realSinCoeff_sub hfi hφi,
      ← realSinCoeff_congr_ae (Lp.coeFn_sub f (φ k))]
    exact (abs_realSinCoeff_le_two_mul_Lp_norm (f - φ k) m).trans
      ((mul_le_mul_of_nonneg_left (hconv (N + 1) k hk).le two_pos.le).trans_eq (hpow N))

/-- For every `f ∈ C_c(∂𝔻)`, `(aₙ(f))` and `(bₙ(f))` are computable sequences of reals. -/
theorem isComputableRealSeq_fourierCoeff_of_computableContinuous {f : C(CircleDomain, ℝ)}
    (hf : IsComputableContinuous f) :
    IsComputableRealSeq (fourierCosCoeff f) ∧ IsComputableRealSeq (fourierSinCoeff f) := by
  obtain ⟨hc, hs⟩ := isComputableRealSeq_fourierCoeff_of_computableL2
    (isComputableL2_of_computableContinuous hf)
  have hae := ContinuousMap.coeFn_toLp (E := ℝ) (p := 2) (𝕜 := ℝ)
    (haarAddCircle (T := 2 * Real.pi)) f
  exact ⟨hc.of_eq fun n ↦ realCosCoeff_congr_ae hae n,
    hs.of_eq fun n ↦ realSinCoeff_congr_ae hae n⟩

/-! ### Section 4 and Appendix A: The Zheng–Weihrauch Hierarchy -/

/-- Proposition 1 (`prop:Delta1isUnion`): `Δ₁ = Σ₁ ∩ Π₁`. -/
theorem prop1_delta1_eq_sigma1_inter_pi1 : Delta1 = Sigma1 ∩ Pi1 :=
  delta1_eq_sigma1_inter_pi1

/-- Remark 9: strict inclusions `Δ₁ ⊂neq Σ₁` and `Δ₁ ⊂neq Π₁`. -/
theorem remark9_delta1_ssubset_sigma1_and_pi1 : Delta1 ⊂ Sigma1 ∧ Delta1 ⊂ Pi1 :=
  ⟨delta1_ssubset_sigma1, delta1_ssubset_pi1⟩

/-- Remark 10: strict inclusion `C₁ = Σ₁ ∪ Π₁ ⊂neq C₂` and `Δ₁ ⊂neq C₂`. -/
theorem remark10_semiComputable_ssubset_weaklyComputable :
    SemiComputable ⊂ WeaklyComputable ∧ Delta1 ⊂ WeaklyComputable :=
  ⟨semiComputable_ssubset_weaklyComputable, delta1_ssubset_weaklyComputable⟩

/-- Proposition 2 (`prop:Delta2isUnion`): `Δ₂ = Σ₂ ∩ Π₂`. -/
theorem prop2_delta2_eq_sigma2_inter_pi2 : Delta2 = Sigma2 ∩ Pi2 :=
  delta2_eq_sigma2_inter_pi2

/-- Appendix A (Definition 12 & Remark): consistency of the general `n`-level Zheng–Weihrauch
hierarchy `(Σₙ, Πₙ, Δₙ)` with levels `1` and `2`, and monotonicity `Δₙ ⊆ Δₙ₊₁`. -/
theorem appendixA_zhengWeihrauch_hierarchy :
    ZhengWeihrauch.Sigma 1 = Sigma1 ∧ ZhengWeihrauch.Pi 1 = Pi1 ∧
      ZhengWeihrauch.Delta 1 = Delta1 ∧
      ZhengWeihrauch.Sigma 2 = Sigma2 ∧ ZhengWeihrauch.Pi 2 = Pi2 ∧
      ZhengWeihrauch.Delta 2 = Delta2 ∧
      ∀ n : ℕ, ZhengWeihrauch.Delta n ⊆ ZhengWeihrauch.Delta (n + 1) :=
  ⟨sigma_one_eq_sigma1, pi_one_eq_pi1, delta_one_eq_delta1,
    sigma_two_eq_sigma2, pi_two_eq_pi2, delta_two_eq_delta2, delta_subset_delta_succ⟩

/-! ### Section 5: Classical Dirichlet Problem, Poisson Integral, and Dirichlet's Principle -/

/-- The polar Poisson kernel `P_r(θ) = (1 - r²) / (1 - 2 r cos θ + r²)`
(`equ:SolutionPoissionIntegral`). -/
abbrev poissonKernel (r θ : ℝ) : ℝ := diskPoissonKernel r θ

/-- The Poisson integral solution `F = P[f]` on `𝔻̄` (`equ:SolutionPoissionIntegral`). -/
abbrev poissonIntegral (f : CircleDomain → ℝ) (z : ℂ) : ℝ := diskPoissonIntegral f z

/-- The variational class `M(f) = { u ∈ C(𝔻̄) ∩ C¹(𝔻) : u|_{∂𝔻} = f }`. -/
abbrev admissibleExtensions (f : CircleDomain → ℝ) : Set (ℂ → ℝ) := dirichletAdmissibleSet f

/-- The minimum Dirichlet energy `E̲(f) = inf_{u ∈ M(f)} E(u)` (`equ:MinProblem`). -/
abbrev minDirichletEnergy (f : CircleDomain → ℝ) : ℝ≥0∞ := minDiskDirichletEnergy f

/-- Classical Dirichlet problem solution and uniqueness (`equ:DirProblem`,
`equ:SolutionPoissionIntegral`, `equ:PoissionSeries`). -/
theorem classical_dirichlet_problem (f : C(CircleDomain, ℝ)) :
    HarmonicOnNhd (poissonIntegral f) unitDisk ∧
      ContinuousOn (poissonIntegral f) closedUnitDisk ∧
      (∀ θ : ℝ, poissonIntegral f (circlePoint θ) = f (θ : CircleDomain)) ∧
      (∀ u : ℂ → ℝ, HarmonicOnNhd u unitDisk → ContinuousOn u closedUnitDisk →
        (∀ θ : ℝ, u (circlePoint θ) = f (θ : CircleDomain)) →
        Set.EqOn u (poissonIntegral f) closedUnitDisk) ∧
      (∀ r ∈ Set.Ico (0 : ℝ) 1, ∀ θ : ℝ,
        poissonIntegral f ((r : ℂ) * circlePoint θ) =
          (2 * Real.pi)⁻¹ * ∫ τ in -Real.pi..Real.pi,
            f (τ : CircleDomain) * poissonKernel r (θ - τ)) ∧
      (∀ r ∈ Set.Ico (0 : ℝ) 1, ∀ θ : ℝ,
        HasSum (fun n : ℕ ↦ r ^ (n + 1) *
            (fourierCosCoeff f (n + 1) * Real.cos ((n + 1 : ℕ) * θ) +
              fourierSinCoeff f (n + 1) * Real.sin ((n + 1 : ℕ) * θ)))
          (poissonIntegral f ((r : ℂ) * circlePoint θ) - fourierCosCoeff f 0 / 2)) :=
  ⟨harmonicOnNhd_diskPoissonIntegral f.continuous,
    continuousOn_diskPoissonIntegral f.continuous,
    diskPoissonIntegral_exp f,
    fun _ hu hc hb ↦ eqOn_diskPoissonIntegral_of_harmonicOnNhd hu hc hb,
    fun _ hr θ ↦ diskPoissonIntegral_eq_intervalIntegral f hr.1 hr.2 θ,
    fun _ hr θ ↦ hasSum_diskPoissonIntegral
      (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      hr.1 hr.2 θ⟩

/-- Dirichlet's variational principle and uniqueness of the energy minimizer (`equ:MinProblem`,
`equ:MinEnergy`). -/
theorem classical_dirichlet_principle (f : C(CircleDomain, ℝ)) :
    poissonIntegral f ∈ admissibleExtensions f ∧
      minDirichletEnergy f = dirichletEnergy (poissonIntegral f) ∧
      minDirichletEnergy f = boundaryDirichletEnergy f ∧
      (boundaryDirichletEnergy f < ⊤ →
        ∀ u ∈ admissibleExtensions f, dirichletEnergy u = minDirichletEnergy f →
          Set.EqOn u (poissonIntegral f) closedUnitDisk) := by
  obtain ⟨h1, h2⟩ := minDiskDirichletEnergy_eq f.continuous
  exact ⟨diskPoissonIntegral_mem_dirichletAdmissibleSet f.continuous, h1, h2,
    fun hE u hu huE ↦ eqOn_diskPoissonIntegral_of_diskDirichletEnergy_eq f.continuous hE hu
      (huE.trans h2)⟩

end

end Papers.arxiv_2601_06954
