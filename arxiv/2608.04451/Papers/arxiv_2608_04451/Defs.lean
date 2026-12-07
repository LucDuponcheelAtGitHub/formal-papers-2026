module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gautam Neelakantan Memana, "A
   Counterexample to Fourier Alignment in Single-Neuron Modular Addition", arXiv:2608.04451v2,
   https://arxiv.org/abs/2608.04451v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.BarronRidge
public import PaperLib.Analysis.ODE.DifferentialInclusion
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Core Definitions for Single-Neuron Modular Addition (`arXiv:2608.04451`)

This module defines the parameter carriers, single-neuron ReLU cross-entropy loss, Fourier
energy fractions, purity predicate, Clarke differential inclusion, measurable trajectory
assignment, standard Gaussian initialization measure, and Problem assertion from
`arXiv:2608.04451`.

## Main declarations

* `VecSpace`, `ParamSpace`, `TrajSpace`, `uPart`, `vPart`, `wPart`, `mkParam`, `eVec`, `onesVec`
* `preact`, `act`, `IsInitiallyActive`, `initActiveSet`, `exampleLoss`, `softmaxProb`,
  `lossSlope`, `meanWeight`, `kinkSlope`, `lossFun`, `smoothedLoss`, `gateGrad`, `reluZeroGrad`,
  `gdStep`
* `centerVec`, `cosVec`, `sinVec`, `fourierPlane`, `fourierProj`, `centeredNormSq`,
  `fourierEnergyFrac`, `IsFreqPure`
* `trajExtend`, `IsClarkeTrajectory`, `IsMeasurableTrajAssignment`, `stdGaussianParam`,
  `ProblemAssertion`

## Source correspondence

* `intro.tex` (`\label{intro::loss function}`, `\label{intro::renormalization}`,
  `\label{intro::real Fourier class}`, `\label{intro::nonzero real fourier class}`,
  `\label{intro::combined fraction}`, `\label{intro:: purity}`,
  `\label{intro::clarke inclusion}`, `\label{intro:: the problem}`)
* `appendix.tex` (`\label{app:ell}`, `\label{app:q}`, `\label{app:g}`, `\label{app:gamma}`)
-/

namespace Papers.arxiv_2608_04451

open Filter Function MeasureTheory Set
open scoped InnerProductSpace NNReal ProbabilityTheory Topology

section Carriers

/-- Real Euclidean vector space $\mathbb{R}^{C_p}$ over $C_p = \mathbb{Z}/p\mathbb{Z}$. -/
public abbrev VecSpace (p : ℕ) := EuclideanSpace ℝ (ZMod p)

/-- Parameter space $\mathbb{R}^{3p}$ carrying triples $(u, v, w) \in (\mathbb{R}^{C_p})^3$. -/
public abbrev ParamSpace (p : ℕ) := EuclideanSpace ℝ (Fin 3 × ZMod p)

/-- Trajectory path space $C([0, \infty), \mathbb{R}^{3p})$ with the compact-open topology. -/
public abbrev TrajSpace (p : ℕ) := C(Set.Ici (0 : ℝ), ParamSpace p)

end Carriers

public section

section ParamOps

/-- Coordinatewise construction of $(u, v, w) \in \mathbb{R}^{3p}$. -/
noncomputable def mkParam (p : ℕ) (u v w : VecSpace p) : ParamSpace p :=
  WithLp.toLp 2 fun k : Fin 3 × ZMod p ↦
    if k.1 = 0 then u k.2 else if k.1 = 1 then v k.2 else w k.2

/-- Definitional formula for `mkParam`. -/
theorem mkParam_def {p : ℕ} (u v w : VecSpace p) :
    mkParam p u v w = WithLp.toLp 2 fun k : Fin 3 × ZMod p ↦
      if k.1 = 0 then u k.2 else if k.1 = 1 then v k.2 else w k.2 := by rfl

/-- Continuity of `mkParam` in its three arguments. -/
@[fun_prop]
theorem continuous_mkParam {p : ℕ} :
    Continuous (fun t : VecSpace p × VecSpace p × VecSpace p ↦
      mkParam p t.1 t.2.1 t.2.2) := by
  simp_rw [mkParam_def]
  refine (PiLp.continuous_toLp 2 fun _ : Fin 3 × ZMod p ↦ ℝ).comp (continuous_pi fun ⟨i, a⟩ ↦ ?_)
  fin_cases i
  · exact (EuclideanSpace.proj a).continuous.comp continuous_fst
  · exact (EuclideanSpace.proj a).continuous.comp (continuous_fst.comp continuous_snd)
  · exact (EuclideanSpace.proj a).continuous.comp (continuous_snd.comp continuous_snd)

/-- Continuous linear projection extracting the first input-weight block $u \in \mathbb{R}^{C_p}$.
-/
noncomputable def uPart (p : ℕ) [NeZero p] : ParamSpace p →L[ℝ] VecSpace p :=
  LinearMap.mkContinuous
    { toFun := fun θ ↦ WithLp.toLp 2 fun a : ZMod p ↦ θ (0, a)
      map_add' := fun _ _ ↦ by ext a; rfl
      map_smul' := fun _ _ ↦ by ext a; rfl }
    1
    (fun θ ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      calc ∑ a : ZMod p, ‖θ (0, a)‖ ^ 2
          = ∑ k ∈ Finset.univ.image (fun a : ZMod p ↦ ((0 : Fin 3), a)), ‖θ k‖ ^ 2 := by
            rw [Finset.sum_image]
            intro a₁ _ a₂ _ h
            exact congrArg Prod.snd h
        _ ≤ ∑ k : Fin 3 × ZMod p, ‖θ k‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _)

/-- Continuous linear projection extracting the second input-weight block $v \in \mathbb{R}^{C_p}$.
-/
noncomputable def vPart (p : ℕ) [NeZero p] : ParamSpace p →L[ℝ] VecSpace p :=
  LinearMap.mkContinuous
    { toFun := fun θ ↦ WithLp.toLp 2 fun b : ZMod p ↦ θ (1, b)
      map_add' := fun _ _ ↦ by ext b; rfl
      map_smul' := fun _ _ ↦ by ext b; rfl }
    1
    (fun θ ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      calc ∑ b : ZMod p, ‖θ (1, b)‖ ^ 2
          = ∑ k ∈ Finset.univ.image (fun b : ZMod p ↦ ((1 : Fin 3), b)), ‖θ k‖ ^ 2 := by
            rw [Finset.sum_image]
            intro b₁ _ b₂ _ h
            exact congrArg Prod.snd h
        _ ≤ ∑ k : Fin 3 × ZMod p, ‖θ k‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _)

/-- Continuous linear projection extracting the output-weight block $w \in \mathbb{R}^{C_p}$. -/
noncomputable def wPart (p : ℕ) [NeZero p] : ParamSpace p →L[ℝ] VecSpace p :=
  LinearMap.mkContinuous
    { toFun := fun θ ↦ WithLp.toLp 2 fun c : ZMod p ↦ θ (2, c)
      map_add' := fun _ _ ↦ by ext c; rfl
      map_smul' := fun _ _ ↦ by ext c; rfl }
    1
    (fun θ ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      calc ∑ c : ZMod p, ‖θ (2, c)‖ ^ 2
          = ∑ k ∈ Finset.univ.image (fun c : ZMod p ↦ ((2 : Fin 3), c)), ‖θ k‖ ^ 2 := by
            rw [Finset.sum_image]
            intro c₁ _ c₂ _ h
            exact congrArg Prod.snd h
        _ ≤ ∑ k : Fin 3 × ZMod p, ‖θ k‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _)

/-- Standard unit basis vector $e_a \in \mathbb{R}^{C_p}$. -/
noncomputable def eVec (p : ℕ) (a : ZMod p) : VecSpace p :=
  WithLp.toLp 2 (Pi.single a (1 : ℝ))

/-- Definitional formula for `eVec`. -/
theorem eVec_def {p : ℕ} (a : ZMod p) : eVec p a = WithLp.toLp 2 (Pi.single a (1 : ℝ)) := by rfl

/-- Evaluation of `eVec`. -/
@[simp, grind =]
theorem eVec_apply {p : ℕ} (a b : ZMod p) : eVec p a b = if b = a then 1 else 0 := by
  rw [eVec_def, PiLp.toLp_apply, Pi.single_apply]

/-- All-ones vector $\mathbf{1} \in \mathbb{R}^{C_p}$. -/
noncomputable def onesVec (p : ℕ) : VecSpace p :=
  WithLp.toLp 2 fun _ : ZMod p ↦ (1 : ℝ)

/-- Definitional formula for `onesVec`. -/
theorem onesVec_def {p : ℕ} : onesVec p = WithLp.toLp 2 fun _ : ZMod p ↦ (1 : ℝ) := by rfl

/-- Evaluation of `onesVec`. -/
@[simp, grind =]
theorem onesVec_apply {p : ℕ} (a : ZMod p) : onesVec p a = 1 := by rfl

section ParamLemmas

variable {p : ℕ} [NeZero p]

/-- Evaluation of `uPart`. -/
@[simp, grind =]
theorem uPart_apply (θ : ParamSpace p) (a : ZMod p) : uPart p θ a = θ (0, a) := by rfl

/-- Evaluation of `vPart`. -/
@[simp, grind =]
theorem vPart_apply (θ : ParamSpace p) (b : ZMod p) : vPart p θ b = θ (1, b) := by rfl

/-- Evaluation of `wPart`. -/
@[simp, grind =]
theorem wPart_apply (θ : ParamSpace p) (c : ZMod p) : wPart p θ c = θ (2, c) := by rfl

/-- First block projection of `mkParam`. -/
@[simp, grind =]
theorem uPart_mkParam (u v w : VecSpace p) : uPart p (mkParam p u v w) = u := by
  ext a; simp [mkParam_def]

/-- Second block projection of `mkParam`. -/
@[simp, grind =]
theorem vPart_mkParam (u v w : VecSpace p) : vPart p (mkParam p u v w) = v := by
  ext b; simp [mkParam_def]

/-- Third block projection of `mkParam`. -/
@[simp, grind =]
theorem wPart_mkParam (u v w : VecSpace p) : wPart p (mkParam p u v w) = w := by
  ext c; simp [mkParam_def]

/-- Eta expansion of a parameter triple into `(u, v, w)`. -/
@[simp]
theorem mkParam_uPart_vPart_wPart (θ : ParamSpace p) :
    mkParam p (uPart p θ) (vPart p θ) (wPart p θ) = θ := by
  ext ⟨i, a⟩
  fin_cases i <;> simp [mkParam_def]

/-- Extensionality via `(uPart, vPart, wPart)` blocks. -/
theorem eq_of_parts_eq {θ₁ θ₂ : ParamSpace p} (hu : uPart p θ₁ = uPart p θ₂)
    (hv : vPart p θ₁ = vPart p θ₂) (hw : wPart p θ₁ = wPart p θ₂) : θ₁ = θ₂ := by
  rw [← mkParam_uPart_vPart_wPart θ₁, ← mkParam_uPart_vPart_wPart θ₂, hu, hv, hw]

/-- `mkParam` at zero vectors is zero. -/
@[simp]
theorem mkParam_zero : mkParam p 0 0 0 = 0 := by
  apply eq_of_parts_eq <;> simp

/-- Additivity of `mkParam`. -/
theorem mkParam_add (u₁ v₁ w₁ u₂ v₂ w₂ : VecSpace p) :
    mkParam p (u₁ + u₂) (v₁ + v₂) (w₁ + w₂) = mkParam p u₁ v₁ w₁ + mkParam p u₂ v₂ w₂ := by
  apply eq_of_parts_eq <;> simp

/-- Subtraction of `mkParam`. -/
theorem mkParam_sub (u₁ v₁ w₁ u₂ v₂ w₂ : VecSpace p) :
    mkParam p (u₁ - u₂) (v₁ - v₂) (w₁ - w₂) = mkParam p u₁ v₁ w₁ - mkParam p u₂ v₂ w₂ := by
  apply eq_of_parts_eq <;> simp

/-- Negation of `mkParam`. -/
theorem mkParam_neg (u v w : VecSpace p) :
    mkParam p (-u) (-v) (-w) = -mkParam p u v w := by
  apply eq_of_parts_eq <;> simp

/-- Scalar multiplication of `mkParam`. -/
theorem mkParam_smul (r : ℝ) (u v w : VecSpace p) :
    mkParam p (r • u) (r • v) (r • w) = r • mkParam p u v w := by
  apply eq_of_parts_eq <;> simp

/-- Squared Euclidean norm decomposes orthogonally across $(u, v, w)$. -/
theorem norm_sq_eq_parts (θ : ParamSpace p) :
    ‖θ‖ ^ 2 = ‖uPart p θ‖ ^ 2 + ‖vPart p θ‖ ^ 2 + ‖wPart p θ‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rw [Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [uPart_apply, vPart_apply, wPart_apply]

/-- Inner product decomposes across $(u, v, w)$. -/
theorem inner_eq_parts (θ₁ θ₂ : ParamSpace p) :
    ⟪θ₁, θ₂⟫_ℝ = ⟪uPart p θ₁, uPart p θ₂⟫_ℝ +
      ⟪vPart p θ₁, vPart p θ₂⟫_ℝ + ⟪wPart p θ₁, wPart p θ₂⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Fintype.sum_prod_type, Fin.sum_univ_three]
  simp only [uPart_apply, vPart_apply, wPart_apply]

/-- Operator norm bound `‖uPart p‖ ≤ 1`. -/
theorem opNorm_uPart_le_one : ‖uPart p‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Operator norm bound `‖vPart p‖ ≤ 1`. -/
theorem opNorm_vPart_le_one : ‖vPart p‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Operator norm bound `‖wPart p‖ ≤ 1`. -/
theorem opNorm_wPart_le_one : ‖wPart p‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Norm bound `‖uPart p θ‖ ≤ ‖θ‖`. -/
theorem norm_uPart_le (θ : ParamSpace p) : ‖uPart p θ‖ ≤ ‖θ‖ :=
  ((uPart p).le_opNorm θ).trans (mul_le_of_le_one_left (norm_nonneg θ) opNorm_uPart_le_one)

/-- Norm bound `‖vPart p θ‖ ≤ ‖θ‖`. -/
theorem norm_vPart_le (θ : ParamSpace p) : ‖vPart p θ‖ ≤ ‖θ‖ :=
  ((vPart p).le_opNorm θ).trans (mul_le_of_le_one_left (norm_nonneg θ) opNorm_vPart_le_one)

/-- Norm bound `‖wPart p θ‖ ≤ ‖θ‖`. -/
theorem norm_wPart_le (θ : ParamSpace p) : ‖wPart p θ‖ ≤ ‖θ‖ :=
  ((wPart p).le_opNorm θ).trans (mul_le_of_le_one_left (norm_nonneg θ) opNorm_wPart_le_one)

/-- Squared norm formula for `mkParam p u v w`. -/
theorem norm_sq_mkParam (u v w : VecSpace p) :
    ‖mkParam p u v w‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
  rw [norm_sq_eq_parts, uPart_mkParam, vPart_mkParam, wPart_mkParam]

/-- Inner product with `eVec p a` on the left extracts coordinate `a`. -/
@[simp]
theorem inner_eVec_left (a : ZMod p) (x : VecSpace p) : ⟪eVec p a, x⟫_ℝ = x a := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, eVec_apply]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ a) h

/-- Inner product with `eVec p a` on the right extracts coordinate `a`. -/
@[simp]
theorem inner_eVec_right (x : VecSpace p) (a : ZMod p) : ⟪x, eVec p a⟫_ℝ = x a := by
  rw [real_inner_comm, inner_eVec_left]

/-- Every standard basis vector `eVec p a` has unit norm. -/
@[simp]
theorem norm_eVec (a : ZMod p) : ‖eVec p a‖ = 1 := by
  have h : ‖eVec p a‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_eVec_left]
    simp [eVec_apply]
  exact (sq_eq_one_iff.mp h).resolve_right (by linarith [norm_nonneg (eVec p a)])

/-- Inner product with `onesVec p` equals the sum of coordinates. -/
@[simp]
theorem inner_onesVec_right (x : VecSpace p) : ⟪x, onesVec p⟫_ℝ = ∑ a : ZMod p, x a := by
  simp [PiLp.inner_apply, onesVec_apply]

/-- Inner product with `onesVec p` on the left equals the sum of coordinates. -/
@[simp]
theorem inner_onesVec_left (x : VecSpace p) : ⟪onesVec p, x⟫_ℝ = ∑ a : ZMod p, x a := by
  rw [real_inner_comm, inner_onesVec_right]

/-- Squared Euclidean norm of `onesVec p` equals `p`. -/
@[simp]
theorem norm_sq_onesVec : ‖onesVec p‖ ^ 2 = p := by
  simp [EuclideanSpace.norm_sq_eq, onesVec_apply, ZMod.card]

end ParamLemmas

end ParamOps

section LossDefs

/-- Gate preactivation $z_{a,b} = u(a) + v(b)$ at input pair $(a, b) \in C_p \times C_p$. -/
noncomputable def preact (p : ℕ) [NeZero p] (θ : ParamSpace p) (a b : ZMod p) : ℝ :=
  uPart p θ a + vPart p θ b

/-- Gate activation $h_{a,b} = \mathrm{ReLU}(u(a) + v(b))$. -/
noncomputable def act (p : ℕ) [NeZero p] (θ : ParamSpace p) (a b : ZMod p) : ℝ :=
  Real.relu (preact p θ a b)

/-- Activity at initialization: $u(a) + v(b) > 0$ for at least one $(a, b) \in C_p \times C_p$. -/
def IsInitiallyActive (p : ℕ) [NeZero p] (θ : ParamSpace p) : Prop :=
  ∃ a b : ZMod p, 0 < preact p θ a b

/-- The set of initially active parameter vectors in $\mathbb{R}^{3p}$. -/
def initActiveSet (p : ℕ) [NeZero p] : Set (ParamSpace p) :=
  {θ : ParamSpace p | IsInitiallyActive p θ}

/-- Single-example cross-entropy loss $\ell_y(h, w) = \log \sum_{c} e^{h w(c)} - h w(y)$. -/
noncomputable def exampleLoss (p : ℕ) [NeZero p] (y : ZMod p) (h : ℝ) (w : VecSpace p) : ℝ :=
  Real.log (∑ c : ZMod p, Real.exp (h * w c)) - h * w y

/-- Softmax probability $q_c(h, w) = e^{h w(c)} / \sum_d e^{h w(d)}$. -/
noncomputable def softmaxProb (p : ℕ) [NeZero p] (h : ℝ) (w : VecSpace p) (c : ZMod p) : ℝ :=
  Real.exp (h * w c) / ∑ d : ZMod p, Real.exp (h * w d)

/-- Scalar activation derivative $g_y(h, w) = \sum_c q_c(h, w) w(c) - w(y)$. -/
noncomputable def lossSlope (p : ℕ) [NeZero p] (y : ZMod p) (h : ℝ) (w : VecSpace p) : ℝ :=
  (∑ c : ZMod p, softmaxProb p h w c * w c) - w y

/-- Arithmetic mean $\mu(w) = p^{-1} \sum_c w(c)$ of the output weights. -/
noncomputable def meanWeight (p : ℕ) [NeZero p] (w : VecSpace p) : ℝ :=
  (p : ℝ)⁻¹ * ∑ c : ZMod p, w c

/-- Kink slope $\gamma_y(w) = \mu(w) - w(y) = g_y(0, w)$. -/
noncomputable def kinkSlope (p : ℕ) [NeZero p] (y : ZMod p) (w : VecSpace p) : ℝ :=
  meanWeight p w - w y

/-- Full-table ReLU cross-entropy loss $\mathcal{L}(u, v, w)$. -/
noncomputable def lossFun (p : ℕ) [NeZero p] (θ : ParamSpace p) : ℝ :=
  ((p : ℝ) ^ 2)⁻¹ *
    ∑ a : ZMod p, ∑ b : ZMod p, exampleLoss p (a + b) (act p θ a b) (wPart p θ)

/-- Full-table cross-entropy loss with an arbitrary scalar activation $\sigma : \mathbb{R} \to
\mathbb{R}$. -/
noncomputable def smoothedLoss (p : ℕ) [NeZero p] (σ : ℝ → ℝ) (θ : ParamSpace p) : ℝ :=
  ((p : ℝ) ^ 2)⁻¹ *
    ∑ a : ZMod p, ∑ b : ZMod p, exampleLoss p (a + b) (σ (preact p θ a b)) (wPart p θ)

/-- Gradient contribution of a single active gate `(a, b)` with preactivation `h` and output `w`.
-/
noncomputable def gateGrad (p : ℕ) [NeZero p] (a b : ZMod p) (h : ℝ) (w : VecSpace p) :
    ParamSpace p :=
  ((p : ℝ) ^ 2)⁻¹ • mkParam p
    (lossSlope p (a + b) h w • eVec p a)
    (lossSlope p (a + b) h w • eVec p b)
    (WithLp.toLp 2 fun c : ZMod p ↦ h * (softmaxProb p h w c - if c = a + b then 1 else 0))

/-- Deterministic gradient vector field under the $\mathrm{ReLU}'(0) = 0$ convention. -/
noncomputable def reluZeroGrad (p : ℕ) [NeZero p] (θ : ParamSpace p) : ParamSpace p :=
  ∑ a : ZMod p, ∑ b : ZMod p,
    if 0 < preact p θ a b then gateGrad p a b (preact p θ a b) (wPart p θ) else 0

/-- One step of full-batch gradient descent with step size $\eta$ under $\mathrm{ReLU}'(0) = 0$.
-/
noncomputable def gdStep (p : ℕ) [NeZero p] (η : ℝ) (θ : ParamSpace p) : ParamSpace p :=
  θ - η • reluZeroGrad p θ

section LossLemmas

variable {p : ℕ} [NeZero p]

/-- Definitional formula for `preact`. -/
theorem preact_def (θ : ParamSpace p) (a b : ZMod p) :
    preact p θ a b = uPart p θ a + vPart p θ b := by rfl

/-- `preact` evaluation at `mkParam`. -/
@[simp, grind =]
theorem preact_mkParam (u v w : VecSpace p) (a b : ZMod p) :
    preact p (mkParam p u v w) a b = u a + v b := by
  simp [preact_def]

/-- Continuity of `θ ↦ preact p θ a b`. -/
@[fun_prop]
theorem continuous_preact (a b : ZMod p) : Continuous (fun θ : ParamSpace p ↦ preact p θ a b) := by
  simp_rw [preact_def]
  exact ((EuclideanSpace.proj a).continuous.comp (uPart p).continuous).add
    ((EuclideanSpace.proj b).continuous.comp (vPart p).continuous)

/-- Definitional formula for `act`. -/
theorem act_def (θ : ParamSpace p) (a b : ZMod p) :
    act p θ a b = Real.relu (preact p θ a b) := by rfl

/-- Nonnegativity of ReLU activation `act`. -/
theorem act_nonneg (θ : ParamSpace p) (a b : ZMod p) : 0 ≤ act p θ a b := by
  rw [act_def]; exact Real.relu_nonneg _

/-- Continuity of `θ ↦ act p θ a b`. -/
@[fun_prop]
theorem continuous_act (a b : ZMod p) : Continuous (fun θ : ParamSpace p ↦ act p θ a b) := by
  simp_rw [act_def]
  exact Real.continuous_relu.comp (continuous_preact a b)

/-- Equivalence characterization for `IsInitiallyActive`. -/
@[simp, grind =]
theorem isInitiallyActive_iff {θ : ParamSpace p} :
    IsInitiallyActive p θ ↔ ∃ a b : ZMod p, 0 < preact p θ a b := by rfl

/-- Definitional formula for `initActiveSet`. -/
theorem initActiveSet_def :
    initActiveSet p = {θ : ParamSpace p | IsInitiallyActive p θ} := by rfl

/-- Membership characterization for `initActiveSet`. -/
@[simp, grind =]
theorem mem_initActiveSet_iff {θ : ParamSpace p} :
    θ ∈ initActiveSet p ↔ IsInitiallyActive p θ := by rfl

/-- `initActiveSet p` is open in $\mathbb{R}^{3p}$. -/
theorem isOpen_initActiveSet : IsOpen (initActiveSet p) := by
  have heq : initActiveSet p = ⋃ a : ZMod p, ⋃ b : ZMod p, {θ | 0 < preact p θ a b} := by
    ext θ; simp
  rw [heq]
  exact isOpen_iUnion fun a ↦ isOpen_iUnion fun b ↦
    isOpen_lt continuous_const (continuous_preact a b)

/-- Definitional formula for `exampleLoss`. -/
theorem exampleLoss_def (y : ZMod p) (h : ℝ) (w : VecSpace p) :
    exampleLoss p y h w = Real.log (∑ c : ZMod p, Real.exp (h * w c)) - h * w y := by rfl

/-- Denominator positivity in the log-partition sum. -/
theorem sum_exp_pos (h : ℝ) (w : VecSpace p) : 0 < ∑ c : ZMod p, Real.exp (h * w c) :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Value of `exampleLoss` at zero activation is $\log p$. -/
@[simp]
theorem exampleLoss_zero (y : ZMod p) (w : VecSpace p) :
    exampleLoss p y 0 w = Real.log p := by
  simp [exampleLoss_def, ZMod.card]

/-- Nonnegativity of `exampleLoss`. -/
theorem exampleLoss_nonneg (y : ZMod p) (h : ℝ) (w : VecSpace p) :
    0 ≤ exampleLoss p y h w := by
  rw [exampleLoss_def, sub_nonneg, Real.le_log_iff_exp_le (sum_exp_pos h w)]
  exact Finset.single_le_sum (fun c _ ↦ (Real.exp_pos (h * w c)).le) (Finset.mem_univ y)

/-- Definitional formula for `softmaxProb`. -/
theorem softmaxProb_def (h : ℝ) (w : VecSpace p) (c : ZMod p) :
    softmaxProb p h w c = Real.exp (h * w c) / ∑ d : ZMod p, Real.exp (h * w d) := by rfl

/-- Strict positivity of every softmax probability. -/
theorem softmaxProb_pos (h : ℝ) (w : VecSpace p) (c : ZMod p) :
    0 < softmaxProb p h w c := by
  rw [softmaxProb_def]
  exact div_pos (Real.exp_pos _) (sum_exp_pos h w)

/-- Upper bound `softmaxProb p h w c ≤ 1`. -/
theorem softmaxProb_le_one (h : ℝ) (w : VecSpace p) (c : ZMod p) :
    softmaxProb p h w c ≤ 1 := by
  rw [softmaxProb_def, div_le_one (sum_exp_pos h w)]
  exact Finset.single_le_sum (fun d _ ↦ (Real.exp_pos (h * w d)).le) (Finset.mem_univ c)

/-- Softmax probabilities sum to `1`. -/
@[simp]
theorem sum_softmaxProb (h : ℝ) (w : VecSpace p) :
    ∑ c : ZMod p, softmaxProb p h w c = 1 := by
  simp only [softmaxProb_def, ← Finset.sum_div]
  exact div_self (sum_exp_pos h w).ne'

/-- Softmax probabilities at `h = 0` are uniform `1 / p`. -/
@[simp]
theorem softmaxProb_zero (w : VecSpace p) (c : ZMod p) :
    softmaxProb p 0 w c = (p : ℝ)⁻¹ := by
  simp [softmaxProb_def, ZMod.card]

/-- Definitional formula for `lossSlope`. -/
theorem lossSlope_def (y : ZMod p) (h : ℝ) (w : VecSpace p) :
    lossSlope p y h w = (∑ c : ZMod p, softmaxProb p h w c * w c) - w y := by rfl

/-- Definitional formula for `meanWeight`. -/
theorem meanWeight_def (w : VecSpace p) :
    meanWeight p w = (p : ℝ)⁻¹ * ∑ c : ZMod p, w c := by rfl

/-- Mean weight is continuous linear in `w`. -/
@[fun_prop]
theorem continuous_meanWeight : Continuous (meanWeight p) := by
  change Continuous fun w ↦ meanWeight p w
  simp_rw [meanWeight_def]
  have hsum : Continuous fun w : VecSpace p ↦ ∑ c : ZMod p, w c := by
    induction (Finset.univ : Finset (ZMod p)) using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert c s hc ih =>
      simp only [Finset.sum_insert hc]
      exact (EuclideanSpace.proj c).continuous.add ih
  exact continuous_const.mul hsum

/-- Definitional formula for `kinkSlope`. -/
theorem kinkSlope_def (y : ZMod p) (w : VecSpace p) :
    kinkSlope p y w = meanWeight p w - w y := by rfl

/-- Equality `lossSlope p y 0 w = kinkSlope p y w`. -/
@[simp]
theorem lossSlope_zero (y : ZMod p) (w : VecSpace p) :
    lossSlope p y 0 w = kinkSlope p y w := by
  simp only [lossSlope_def, softmaxProb_zero, ← Finset.mul_sum, meanWeight_def, kinkSlope_def]

/-- Definitional formula for `lossFun`. -/
theorem lossFun_def (θ : ParamSpace p) :
    lossFun p θ = ((p : ℝ) ^ 2)⁻¹ *
      ∑ a : ZMod p, ∑ b : ZMod p, exampleLoss p (a + b) (act p θ a b) (wPart p θ) := by rfl

/-- Definitional formula for `smoothedLoss`. -/
theorem smoothedLoss_def (σ : ℝ → ℝ) (θ : ParamSpace p) :
    smoothedLoss p σ θ = ((p : ℝ) ^ 2)⁻¹ *
      ∑ a : ZMod p, ∑ b : ZMod p,
        exampleLoss p (a + b) (σ (preact p θ a b)) (wPart p θ) := by rfl

/-- `smoothedLoss` with `Real.relu` coincides with `lossFun`. -/
@[simp]
theorem smoothedLoss_relu : smoothedLoss p Real.relu = lossFun p := by
  ext θ; simp [smoothedLoss_def, lossFun_def, act_def]

/-- Definitional formula for `gateGrad`. -/
theorem gateGrad_def (a b : ZMod p) (h : ℝ) (w : VecSpace p) :
    gateGrad p a b h w = ((p : ℝ) ^ 2)⁻¹ • mkParam p
      (lossSlope p (a + b) h w • eVec p a)
      (lossSlope p (a + b) h w • eVec p b)
      (WithLp.toLp 2 fun c : ZMod p ↦
        h * (softmaxProb p h w c - if c = a + b then 1 else 0)) := by rfl

/-- Definitional formula for `reluZeroGrad`. -/
theorem reluZeroGrad_def (θ : ParamSpace p) :
    reluZeroGrad p θ = ∑ a : ZMod p, ∑ b : ZMod p,
      if 0 < preact p θ a b then
        gateGrad p a b (preact p θ a b) (wPart p θ)
      else 0 := by rfl

/-- Definitional formula for `gdStep`. -/
theorem gdStep_def (η : ℝ) (θ : ParamSpace p) :
    gdStep p η θ = θ - η • reluZeroGrad p θ := by rfl

end LossLemmas

end LossDefs

section FourierDefs

/-- Recentered vector $x_0 = x - p^{-1}(\sum_a x(a))\mathbf{1}$. -/
noncomputable def centerVec (p : ℕ) [NeZero p] (x : VecSpace p) : VecSpace p :=
  x - meanWeight p x • onesVec p

/-- The cosine Fourier basis vector $a \mapsto \cos(2\pi \zeta a / p)$. -/
noncomputable def cosVec (p ζ : ℕ) : VecSpace p :=
  WithLp.toLp 2 fun a : ZMod p ↦ Real.cos (2 * Real.pi * (ζ : ℝ) * (a.val : ℝ) / p)

/-- Definitional formula for `cosVec`. -/
theorem cosVec_def {p : ℕ} (ζ : ℕ) :
    cosVec p ζ =
      WithLp.toLp 2 fun a : ZMod p ↦
        Real.cos (2 * Real.pi * (ζ : ℝ) * (a.val : ℝ) / p) := by rfl

/-- Coordinatewise evaluation of `cosVec`. -/
@[simp, grind =]
theorem cosVec_apply {p : ℕ} (ζ : ℕ) (a : ZMod p) :
    cosVec p ζ a = Real.cos (2 * Real.pi * (ζ : ℝ) * (a.val : ℝ) / p) := by rfl

/-- The sine Fourier basis vector $a \mapsto \sin(2\pi \zeta a / p)$. -/
noncomputable def sinVec (p ζ : ℕ) : VecSpace p :=
  WithLp.toLp 2 fun a : ZMod p ↦ Real.sin (2 * Real.pi * (ζ : ℝ) * (a.val : ℝ) / p)

/-- Definitional formula for `sinVec`. -/
theorem sinVec_def {p : ℕ} (ζ : ℕ) :
    sinVec p ζ =
      WithLp.toLp 2 fun a : ZMod p ↦
        Real.sin (2 * Real.pi * (ζ : ℝ) * (a.val : ℝ) / p) := by rfl

/-- Coordinatewise evaluation of `sinVec`. -/
@[simp, grind =]
theorem sinVec_apply {p : ℕ} (ζ : ℕ) (a : ZMod p) :
    sinVec p ζ a = Real.sin (2 * Real.pi * (ζ : ℝ) * (a.val : ℝ) / p) := by rfl

/-- Real Fourier plane $E_\zeta = \mathrm{span}_{\mathbb{R}}\{\cos(2\pi\zeta\cdot/p),
\sin(2\pi\zeta\cdot/p)\}$. -/
noncomputable def fourierPlane (p ζ : ℕ) : Submodule ℝ (VecSpace p) :=
  Submodule.span ℝ {cosVec p ζ, sinVec p ζ}

/-- Definitional formula for `fourierPlane`. -/
theorem fourierPlane_def {p : ℕ} (ζ : ℕ) :
    fourierPlane p ζ = Submodule.span ℝ {cosVec p ζ, sinVec p ζ} := by rfl

/-- Orthogonal projection $\Pi_\zeta$ onto the real Fourier plane $E_\zeta$. -/
noncomputable def fourierProj (p ζ : ℕ) [NeZero p] (x : VecSpace p) : VecSpace p :=
  (fourierPlane p ζ).starProjection x

/-- Total squared centered norm $\|u_0\|^2 + \|v_0\|^2 + \|w_0\|^2$. -/
noncomputable def centeredNormSq (p : ℕ) [NeZero p] (θ : ParamSpace p) : ℝ :=
  ‖centerVec p (uPart p θ)‖ ^ 2 + ‖centerVec p (vPart p θ)‖ ^ 2 + ‖centerVec p (wPart p θ)‖ ^ 2

/-- Combined Fourier-energy fraction $F_\zeta(u, v, w)$ in the class $[\rho_\zeta]$. -/
noncomputable def fourierEnergyFrac (p ζ : ℕ) [NeZero p] (θ : ParamSpace p) : ℝ :=
  (‖fourierProj p ζ (centerVec p (uPart p θ))‖ ^ 2 +
    ‖fourierProj p ζ (centerVec p (vPart p θ))‖ ^ 2 +
    ‖fourierProj p ζ (centerVec p (wPart p θ))‖ ^ 2) /
    centeredNormSq p θ

/-- $(\delta, [\rho_\zeta])$-purity of $(u, v, w)$: positive centered energy and
$F_\zeta(u, v, w) \ge 1 - \delta$. -/
def IsFreqPure (p : ℕ) [NeZero p] (δ : ℝ) (ζ : ℕ) (θ : ParamSpace p) : Prop :=
  0 < centeredNormSq p θ ∧ 1 - δ ≤ fourierEnergyFrac p ζ θ

section FourierLemmas

variable {p : ℕ} [NeZero p]

/-- Definitional formula for `centerVec`. -/
theorem centerVec_def (x : VecSpace p) :
    centerVec p x = x - meanWeight p x • onesVec p := by rfl

/-- Coordinatewise evaluation of `centerVec`. -/
@[simp, grind =]
theorem centerVec_apply (x : VecSpace p) (a : ZMod p) :
    centerVec p x a = x a - meanWeight p x := by
  simp [centerVec_def, onesVec_apply]

/-- Continuity of `centerVec`. -/
@[fun_prop]
theorem continuous_centerVec : Continuous (centerVec p) := by
  change Continuous fun x ↦ centerVec p x
  simp_rw [centerVec_def]
  exact continuous_id.sub (continuous_meanWeight.smul continuous_const)

/-- Definitional formula for `fourierProj`. -/
theorem fourierProj_def (ζ : ℕ) (x : VecSpace p) :
    fourierProj p ζ x = (fourierPlane p ζ).starProjection x := by rfl

/-- `fourierProj p ζ` is continuous. -/
@[fun_prop]
theorem continuous_fourierProj (ζ : ℕ) : Continuous (fourierProj p ζ) := by
  change Continuous fun x ↦ fourierProj p ζ x
  simp_rw [fourierProj_def]
  exact (fourierPlane p ζ).starProjection.continuous

/-- Definitional formula for `centeredNormSq`. -/
theorem centeredNormSq_def (θ : ParamSpace p) :
    centeredNormSq p θ =
      ‖centerVec p (uPart p θ)‖ ^ 2 +
      ‖centerVec p (vPart p θ)‖ ^ 2 +
      ‖centerVec p (wPart p θ)‖ ^ 2 := by rfl

/-- Nonnegativity of `centeredNormSq`. -/
theorem centeredNormSq_nonneg (θ : ParamSpace p) : 0 ≤ centeredNormSq p θ := by
  rw [centeredNormSq_def]; positivity

/-- Continuity of `centeredNormSq`. -/
@[fun_prop]
theorem continuous_centeredNormSq : Continuous (centeredNormSq p) := by
  change Continuous fun θ ↦ centeredNormSq p θ
  simp_rw [centeredNormSq_def]
  exact (((continuous_centerVec.comp (uPart p).continuous).norm.pow 2).add
    ((continuous_centerVec.comp (vPart p).continuous).norm.pow 2)).add
    ((continuous_centerVec.comp (wPart p).continuous).norm.pow 2)

/-- Definitional formula for `fourierEnergyFrac`. -/
theorem fourierEnergyFrac_def (ζ : ℕ) (θ : ParamSpace p) :
    fourierEnergyFrac p ζ θ =
      (‖fourierProj p ζ (centerVec p (uPart p θ))‖ ^ 2 +
        ‖fourierProj p ζ (centerVec p (vPart p θ))‖ ^ 2 +
        ‖fourierProj p ζ (centerVec p (wPart p θ))‖ ^ 2) /
        centeredNormSq p θ := by rfl

/-- `fourierEnergyFrac p ζ` is continuous at every parameter with positive centered norm. -/
theorem continuousAt_fourierEnergyFrac (ζ : ℕ) {θ : ParamSpace p}
    (hpos : 0 < centeredNormSq p θ) :
    ContinuousAt (fourierEnergyFrac p ζ) θ := by
  change ContinuousAt (fun η ↦ fourierEnergyFrac p ζ η) θ
  simp_rw [fourierEnergyFrac_def]
  have hnum : Continuous fun η ↦
      ‖fourierProj p ζ (centerVec p (uPart p η))‖ ^ 2 +
      ‖fourierProj p ζ (centerVec p (vPart p η))‖ ^ 2 +
      ‖fourierProj p ζ (centerVec p (wPart p η))‖ ^ 2 := by
    fun_prop
  exact hnum.continuousAt.div continuous_centeredNormSq.continuousAt hpos.ne'

/-- Equivalence characterization for `IsFreqPure`. -/
@[simp, grind =]
theorem isFreqPure_iff {δ : ℝ} {ζ : ℕ} {θ : ParamSpace p} :
    IsFreqPure p δ ζ θ ↔
      0 < centeredNormSq p θ ∧ 1 - δ ≤ fourierEnergyFrac p ζ θ := by rfl

end FourierLemmas

end FourierDefs

section DynamicsDefs

/-- Totalized extension of a path in `TrajSpace p` to all $t \in \mathbb{R}$ by clamping
negative times to $0$. -/
def trajExtend {p : ℕ} (γ : TrajSpace p) (t : ℝ) : ParamSpace p :=
  γ ⟨max 0 t, Set.mem_Ici.mpr (le_max_left 0 t)⟩

/-- Definitional formula for `trajExtend`. -/
theorem trajExtend_def {p : ℕ} (γ : TrajSpace p) (t : ℝ) :
    trajExtend γ t = γ ⟨max 0 t, Set.mem_Ici.mpr (le_max_left 0 t)⟩ := by rfl

/-- Evaluation of `trajExtend` at nonnegative times. -/
@[simp, grind =]
theorem trajExtend_of_nonneg {p : ℕ} (γ : TrajSpace p) {t : ℝ} (ht : 0 ≤ t) :
    trajExtend γ t = γ ⟨t, Set.mem_Ici.mpr ht⟩ := by
  simp [trajExtend_def, max_eq_right ht]

/-- Continuity of `trajExtend γ` on all of $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_trajExtend {p : ℕ} (γ : TrajSpace p) : Continuous (trajExtend γ) := by
  change Continuous fun t ↦ trajExtend γ t
  simp_rw [trajExtend_def]
  exact γ.continuous.comp (Continuous.subtype_mk (continuous_const.max continuous_id) _)

/-- Global forward solution $\dot{\theta}(t) \in -\partial_C \mathcal{L}(\theta(t))$ on
$[0, \infty)$. -/
def IsClarkeTrajectory (p : ℕ) [NeZero p] (θ : ℝ → ParamSpace p) : Prop :=
  ODE.IsDiffInclusionSol (VariationalAnalysis.clarkeGradSubdiff (lossFun p)) θ

/-- Borel-measurable assignment of a complete Clarke trajectory to every initial parameter vector.
-/
def IsMeasurableTrajAssignment (p : ℕ) [NeZero p] (Φ : ParamSpace p → TrajSpace p) : Prop :=
  Measurable Φ ∧ ∀ θ₀ : ParamSpace p,
    Φ θ₀ ⟨0, Set.mem_Ici.mpr le_rfl⟩ = θ₀ ∧ IsClarkeTrajectory p (trajExtend (Φ θ₀))

/-- Independent standard Gaussian initialization measure on $\mathbb{R}^{3p}$. -/
noncomputable def stdGaussianParam (p : ℕ) [NeZero p] : Measure (ParamSpace p) :=
  Measure.map (EuclideanSpace.equiv (Fin 3 × ZMod p) ℝ).symm
    (Measure.pi fun _ : Fin 3 × ZMod p ↦ ProbabilityTheory.gaussianReal 0 1)

/-- Statement of Problem `intro:: the problem` (`levineMAISO60`) for a measurable trajectory
assignment `Φ`. -/
def ProblemAssertion (p : ℕ) [NeZero p] (Φ : ParamSpace p → TrajSpace p) : Prop :=
  ∀ᵐ θ₀ ∂(stdGaussianParam p)[|initActiveSet p],
    ∃ θhat : ParamSpace p,
      Tendsto (fun t : ℝ ↦ ‖trajExtend (Φ θ₀) t‖⁻¹ • trajExtend (Φ θ₀) t)
        atTop (𝓝 θhat) ∧
      ∃ ζ : ℕ, 1 ≤ ζ ∧ ζ ≤ (p - 1) / 2 ∧ ∀ δ > 0, IsFreqPure p δ ζ θhat

section DynamicsLemmas

variable {p : ℕ} [NeZero p]

/-- Equivalence characterization for `IsClarkeTrajectory`. -/
@[simp, grind =]
theorem isClarkeTrajectory_iff {θ : ℝ → ParamSpace p} :
    IsClarkeTrajectory p θ ↔
      ODE.IsDiffInclusionSol (VariationalAnalysis.clarkeGradSubdiff (lossFun p)) θ := by rfl

/-- Equivalence characterization for `IsMeasurableTrajAssignment`. -/
@[simp, grind =]
theorem isMeasurableTrajAssignment_iff {Φ : ParamSpace p → TrajSpace p} :
    IsMeasurableTrajAssignment p Φ ↔
      Measurable Φ ∧ ∀ θ₀ : ParamSpace p,
        Φ θ₀ ⟨0, Set.mem_Ici.mpr le_rfl⟩ = θ₀ ∧ IsClarkeTrajectory p (trajExtend (Φ θ₀)) := by rfl

/-- Definitional formula for `stdGaussianParam`. -/
theorem stdGaussianParam_def :
    stdGaussianParam p =
      Measure.map (EuclideanSpace.equiv (Fin 3 × ZMod p) ℝ).symm
        (Measure.pi fun _ : Fin 3 × ZMod p ↦ ProbabilityTheory.gaussianReal 0 1) := by rfl

/-- `stdGaussianParam p` is a probability measure on `ParamSpace p`. -/
instance instIsProbabilityMeasureStdGaussianParam :
    IsProbabilityMeasure (stdGaussianParam p) := by
  rw [stdGaussianParam_def, Measure.isProbabilityMeasure_map_iff]
  · infer_instance
  · exact (EuclideanSpace.equiv (Fin 3 × ZMod p) ℝ).symm.continuous.measurable.aemeasurable

/-- Every nonempty open set in `ParamSpace p` has strictly positive Gaussian measure. -/
instance instIsOpenPosMeasureStdGaussianParam :
    Measure.IsOpenPosMeasure (stdGaussianParam p) := by
  have hgauss : Measure.IsOpenPosMeasure (ProbabilityTheory.gaussianReal 0 1) :=
    (ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  have hpi : Measure.IsOpenPosMeasure
      (Measure.pi fun _ : Fin 3 × ZMod p ↦ ProbabilityTheory.gaussianReal 0 1) := by
    refine ⟨fun U hU hUne ↦ ?_⟩
    obtain ⟨x, hx⟩ := hUne
    obtain ⟨t, ht, ht_sub⟩ := isOpen_pi_iff'.mp hU x hx
    have hmeas_pi :
        Measure.pi (fun _ : Fin 3 × ZMod p ↦ ProbabilityTheory.gaussianReal 0 1)
          (Set.univ.pi t) =
          ∏ i : Fin 3 × ZMod p, ProbabilityTheory.gaussianReal 0 1 (t i) :=
      Measure.pi_pi _ t
    have hpos_prod :
        0 < ∏ i : Fin 3 × ZMod p, ProbabilityTheory.gaussianReal 0 1 (t i) := by
      rw [pos_iff_ne_zero, Finset.prod_ne_zero_iff]
      intro i _
      exact (ht i).1.measure_ne_zero _ ⟨x i, (ht i).2⟩
    exact (hpos_prod.trans_le (by rw [← hmeas_pi]; exact measure_mono ht_sub)).ne'
  rw [stdGaussianParam_def]
  exact (EuclideanSpace.equiv (Fin 3 × ZMod p) ℝ).symm.continuous.isOpenPosMeasure_map
    (EuclideanSpace.equiv (Fin 3 × ZMod p) ℝ).symm.surjective

/-- Any nonempty open set contained in `initActiveSet p` has positive conditional Gaussian
probability given initial activity. -/
theorem cond_stdGaussianParam_pos_of_open_subset {U : Set (ParamSpace p)} (hU_open : IsOpen U)
    (hU_ne : U.Nonempty) (hU_sub : U ⊆ initActiveSet p) :
    0 < (stdGaussianParam p)[U | initActiveSet p] :=
  ProbabilityTheory.cond_pos_of_inter_ne_zero isOpen_initActiveSet.measurableSet <| by
    rw [Set.inter_eq_self_of_subset_right hU_sub]
    exact hU_open.measure_ne_zero (stdGaussianParam p) hU_ne

/-- Equivalence characterization for `ProblemAssertion`. -/
@[simp, grind =]
theorem problemAssertion_iff {Φ : ParamSpace p → TrajSpace p} :
    ProblemAssertion p Φ ↔
      ∀ᵐ θ₀ ∂(stdGaussianParam p)[|initActiveSet p],
        ∃ θhat : ParamSpace p,
          Tendsto (fun t : ℝ ↦ ‖trajExtend (Φ θ₀) t‖⁻¹ • trajExtend (Φ θ₀) t)
            atTop (𝓝 θhat) ∧
          ∃ ζ : ℕ, 1 ≤ ζ ∧ ζ ≤ (p - 1) / 2 ∧ ∀ δ > 0, IsFreqPure p δ ζ θhat := by rfl

end DynamicsLemmas

end DynamicsDefs

end

end Papers.arxiv_2608_04451
