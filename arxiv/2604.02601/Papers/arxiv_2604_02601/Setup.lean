module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Sur Richard Park, Auroni Huque Hashim,
   Siu Wun Cheung, Youngsoo Choi, Yeonjong Shin, "WGFINNs: Weak formulation-based GENERIC
   formalism informed neural networks", arXiv:2604.02601 (v2), https://arxiv.org/abs/2604.02601.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Problem Setup, Weak Formulation, Test Functions, and State-RBA for WGFINNs

Formalizes the ODE problem setup, noise-free one-step ODE uniqueness, continuous and discrete weak
formulations, piecewise polynomial test functions, State-RBA, and relative $\ell_2$ test error from
Sections 2, 3, and 5 of arXiv:2604.02601v2 under standard Lean axioms.

## Main declarations

- Section 2 (`Setup.tex:3-55`): `IsODESolution`, `noisyObs`, `oneStepPrediction_noiseless_eqOn`,
  `oneStepPrediction_noiseless_eq`, `weightedNormSq`, `weightedNorm`, `strongFormLoss`.
- Section 2.2 (`Setup.tex:86-156`): `weak_formulation_identity`, `prop_weak_form_motivation_iff`,
  `prop_weak_form_motivation_integral`, `prop_weak_form_motivation_compactSupport`.
- Section 2.2.1 (`Setup.tex:164-295`): `trapezoidalWeight`, `trapezoidalRuleSum`,
  `trapezoidalRuleSum_eq_interior_sum`, `weightedFrobeniusNormSq`, `weakFormLoss`, `polyTestFunc`,
  `hasDerivAt_polyTestFunc_left`, `hasDerivAt_polyTestFunc_right`, `testFuncOverlap`,
  `testFuncCount`.
- Section 3.1 (`Method.tex:68-132`): `empiricalStateMean`, `empiricalStateVar`, `stateRBAUpdate`,
  `weakRBAResidual`, `strongRBAResidual`.
- Section 5 (`Examples.tex:8-22`): `relativeL2TestError`.
-/

public section

open scoped BigOperators ContDiff Matrix

namespace Papers.arxiv_2604_02601

/-! ### 1. Dynamical Systems, Noisy Trajectories, and Strong-Form Loss -/

/-- A trajectory $x : \mathbb{R} \to \mathbb{R}^d$ solving $\dot{\mathbf{x}}(t) =
\mathbf{f}(\mathbf{x}(t))$ on $[0, T]$ with initial state $\mathbf{x}_0$. -/
def IsODESolution {d : ℕ} (f : (Fin d → ℝ) → (Fin d → ℝ)) (x₀ : Fin d → ℝ) (T : ℝ)
    (x : ℝ → (Fin d → ℝ)) : Prop :=
  x 0 = x₀ ∧ ∀ t ∈ Set.Icc 0 T, ∀ i : Fin d,
    HasDerivWithinAt (fun s ↦ x s i) (f (x t) i) (Set.Icc 0 T) t

theorem isODESolution_def {d : ℕ} (f : (Fin d → ℝ) → (Fin d → ℝ)) (x₀ : Fin d → ℝ) (T : ℝ)
    (x : ℝ → (Fin d → ℝ)) :
    IsODESolution f x₀ T x ↔
      x 0 = x₀ ∧ ∀ t ∈ Set.Icc 0 T, ∀ i : Fin d,
        HasDerivWithinAt (fun s ↦ x s i) (f (x t) i) (Set.Icc 0 T) t := by rfl

/-- Constructing an ODE solution on $[0, T]$ from coordinatewise `HasDerivAt` on $[0, T]$. -/
theorem IsODESolution.of_hasDerivAt {d : ℕ} {f : (Fin d → ℝ) → (Fin d → ℝ)} {x₀ : Fin d → ℝ}
    {T : ℝ} {x : ℝ → (Fin d → ℝ)} (hx0 : x 0 = x₀)
    (hderiv : ∀ t ∈ Set.Icc 0 T, ∀ i : Fin d, HasDerivAt (fun s ↦ x s i) (f (x t) i) t) :
    IsODESolution f x₀ T x :=
  ⟨hx0, fun t ht i ↦ (hderiv t ht i).hasDerivWithinAt⟩

/-- An ODE solution satisfies the prescribed initial condition at $t = 0$. -/
theorem IsODESolution.initial_eq {d : ℕ} {f : (Fin d → ℝ) → (Fin d → ℝ)} {x₀ : Fin d → ℝ}
    {T : ℝ} {x : ℝ → (Fin d → ℝ)} (h : IsODESolution f x₀ T x) : x 0 = x₀ := h.1

/-- Any solution to the ODE system on $[0, T]$ is continuous on $[0, T]$. -/
theorem IsODESolution.continuousOn {d : ℕ} {f : (Fin d → ℝ) → (Fin d → ℝ)} {x₀ : Fin d → ℝ}
    {T : ℝ} {x : ℝ → (Fin d → ℝ)} (h : IsODESolution f x₀ T x) :
    ContinuousOn x (Set.Icc 0 T) :=
  continuousOn_pi.mpr fun i t ht ↦ (h.2 t ht i).continuousWithinAt

/-- Additive noisy state observation $\mathbf{y} = \mathbf{x} + \boldsymbol{\epsilon}$. -/
def noisyObs {d : ℕ} (x ε : Fin d → ℝ) : Fin d → ℝ := x + ε

theorem noisyObs_def {d : ℕ} (x ε : Fin d → ℝ) : noisyObs x ε = x + ε := by rfl

@[simp]
theorem noisyObs_apply {d : ℕ} (x ε : Fin d → ℝ) (j : Fin d) :
    noisyObs x ε j = x j + ε j := by rfl

@[simp]
theorem noisyObs_zero_right {d : ℕ} (x : Fin d → ℝ) : noisyObs x 0 = x := add_zero x

/-- Noise-free one-step prediction trajectory agreement via `ODE_solution_unique`: if $\mathbf{f}$
is globally Lipschitz, $\mathbf{x}$ solves $\dot{\mathbf{x}} = \mathbf{f}(\mathbf{x})$ on $[0, T]$,
and $\widehat{\mathbf{x}}$ solves $\dot{\widehat{\mathbf{x}}} =
\mathbf{f}_{\mathrm{NN}}(\widehat{\mathbf{x}})$ on $[0, \Delta t]$ with
$\mathbf{f}_{\mathrm{NN}} = \mathbf{f}$ and $\widehat{\mathbf{x}}(0) =
\mathbf{x}((k - 1)\Delta t)$, then $\widehat{\mathbf{x}}(s) = \mathbf{x}((k - 1)\Delta t + s)$ for
all $s \in [0, \Delta t]$. -/
theorem oneStepPrediction_noiseless_eqOn {d : ℕ} {K : NNReal}
    {f f_NN : (Fin d → ℝ) → (Fin d → ℝ)} {x xHat : ℝ → (Fin d → ℝ)}
    {x₀ y_prev : Fin d → ℝ} {T dt : ℝ} {k : ℕ}
    (hf_lip : LipschitzWith K f) (hk_lo : 0 ≤ ((k : ℝ) - 1) * dt) (hk_hi : (k : ℝ) * dt ≤ T)
    (hx : IsODESolution f x₀ T x) (hxHat : IsODESolution f_NN y_prev dt xHat)
    (hf : f_NN = f) (hy : y_prev = x (((k : ℝ) - 1) * dt)) :
    ∀ s ∈ Set.Icc 0 dt, xHat s = x (((k : ℝ) - 1) * dt + s) := by
  set t₀ : ℝ := ((k : ℝ) - 1) * dt
  have hmaps : Set.MapsTo (fun u ↦ t₀ + u) (Set.Icc 0 dt) (Set.Icc 0 T) := fun u hu ↦
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hnhds : ∀ s ∈ Set.Ico 0 dt, Set.Icc 0 dt ∈ nhdsWithin s (Set.Ici s) := fun s hs ↦ by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hs.2)] with u hu1 hu2
    exact ⟨hs.1.trans hu1, hu2.le⟩
  have hxHat' : ∀ s ∈ Set.Ico 0 dt, HasDerivWithinAt xHat (f (xHat s)) (Set.Ici s) s := fun s hs ↦
    (hasDerivWithinAt_pi.mpr fun i ↦ by simpa [hf] using hxHat.2 s ⟨hs.1, hs.2.le⟩ i
      : HasDerivWithinAt xHat (f (xHat s)) (Set.Icc 0 dt) s).mono_of_mem_nhdsWithin (hnhds s hs)
  have hshift_cont : ContinuousOn (fun s ↦ x (t₀ + s)) (Set.Icc 0 dt) :=
    hx.continuousOn.comp (continuousOn_const.add continuousOn_id) hmaps
  have hshift' : ∀ s ∈ Set.Ico 0 dt,
      HasDerivWithinAt (fun u ↦ x (t₀ + u)) (f (x (t₀ + s))) (Set.Ici s) s := by
    intro s hs
    have hadd : HasDerivWithinAt (fun u ↦ t₀ + u) 1 (Set.Icc 0 dt) s :=
      ((hasDerivAt_id s).const_add t₀).hasDerivWithinAt
    have hcomp : HasDerivWithinAt (fun u ↦ x (t₀ + u)) (f (x (t₀ + s))) (Set.Icc 0 dt) s := by
      rw [hasDerivWithinAt_pi]
      intro i
      simpa [Function.comp_def] using (hx.2 (t₀ + s) (hmaps ⟨hs.1, hs.2.le⟩) i).comp s hadd hmaps
    exact hcomp.mono_of_mem_nhdsWithin (hnhds s hs)
  exact ODE_solution_unique (v := fun _ ↦ f) (fun _ ↦ hf_lip) hxHat.continuousOn hxHat'
    hshift_cont hshift' (by rw [hxHat.1, hy, add_zero])

/-- Noise-free one-step prediction consistency: under the hypotheses of
`oneStepPrediction_noiseless_eqOn` and $\Delta t \ge 0$, $\widehat{\mathbf{x}}(\Delta t) =
\mathbf{x}(k\Delta t)$. -/
theorem oneStepPrediction_noiseless_eq {d : ℕ} {K : NNReal}
    {f f_NN : (Fin d → ℝ) → (Fin d → ℝ)} {x xHat : ℝ → (Fin d → ℝ)}
    {x₀ y_prev : Fin d → ℝ} {T dt : ℝ} {k : ℕ}
    (hf_lip : LipschitzWith K f) (hdt : 0 ≤ dt)
    (hk_lo : 0 ≤ ((k : ℝ) - 1) * dt) (hk_hi : (k : ℝ) * dt ≤ T)
    (hx : IsODESolution f x₀ T x) (hxHat : IsODESolution f_NN y_prev dt xHat)
    (hf : f_NN = f) (hy : y_prev = x (((k : ℝ) - 1) * dt)) :
    xHat dt = x ((k : ℝ) * dt) := by
  have h := oneStepPrediction_noiseless_eqOn hf_lip hk_lo hk_hi hx hxHat hf hy dt ⟨hdt, le_rfl⟩
  have htime : ((k : ℝ) - 1) * dt + dt = (k : ℝ) * dt := by ring
  rwa [htime] at h

/-- State-wise weighted squared norm $\|\mathbf{v}\|_W^2 = \sum_{j=1}^d w_j^2 v_j^2$. -/
def weightedNormSq {d : ℕ} (w v : Fin d → ℝ) : ℝ := ∑ j : Fin d, (w j) ^ 2 * (v j) ^ 2

theorem weightedNormSq_def {d : ℕ} (w v : Fin d → ℝ) :
    weightedNormSq w v = ∑ j : Fin d, (w j) ^ 2 * (v j) ^ 2 := by rfl

/-- State-wise weighted norm $\|\mathbf{v}\|_W = \sqrt{\mathbf{v}^\top W \mathbf{v}}$. -/
noncomputable def weightedNorm {d : ℕ} (w v : Fin d → ℝ) : ℝ := Real.sqrt (weightedNormSq w v)

theorem weightedNorm_def {d : ℕ} (w v : Fin d → ℝ) :
    weightedNorm w v = Real.sqrt (weightedNormSq w v) := by rfl

theorem weightedNormSq_nonneg {d : ℕ} (w v : Fin d → ℝ) : 0 ≤ weightedNormSq w v :=
  Finset.sum_nonneg fun j _ ↦ by positivity

theorem weightedNorm_nonneg {d : ℕ} (w v : Fin d → ℝ) : 0 ≤ weightedNorm w v :=
  Real.sqrt_nonneg _

@[simp]
theorem weightedNormSq_zero {d : ℕ} (w : Fin d → ℝ) : weightedNormSq w 0 = 0 := by
  simp [weightedNormSq]

@[simp]
theorem weightedNorm_zero {d : ℕ} (w : Fin d → ℝ) : weightedNorm w 0 = 0 := by
  simp [weightedNorm]

@[simp]
theorem weightedNormSq_neg {d : ℕ} (w v : Fin d → ℝ) :
    weightedNormSq w (-v) = weightedNormSq w v := by simp [weightedNormSq]

/-- Representation of the weighted squared norm as $\mathbf{v}^\top \mathrm{diag}(w_j^2)
\mathbf{v}$. -/
theorem weightedNormSq_eq_dotProduct_diagonal {d : ℕ} (w v : Fin d → ℝ) :
    weightedNormSq w v = v ⬝ᵥ (Matrix.diagonal (fun j ↦ (w j) ^ 2)).mulVec v := by
  simp only [weightedNormSq, dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Positive-definiteness of the weighted squared norm when all weights are nonzero. -/
theorem weightedNormSq_eq_zero_iff {d : ℕ} {w v : Fin d → ℝ} (hw : ∀ j : Fin d, w j ≠ 0) :
    weightedNormSq w v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact weightedNormSq_zero w⟩
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    mul_nonneg (sq_nonneg (w j)) (sq_nonneg (v j))).mp h
  ext j
  rcases mul_eq_zero.mp (hterm j (Finset.mem_univ j)) with hwj | hvj
  · exact (hw j (sq_eq_zero_iff.mp hwj)).elim
  · exact sq_eq_zero_iff.mp hvj

/-- Positive-definiteness of the weighted norm when all weights are nonzero. -/
theorem weightedNorm_eq_zero_iff {d : ℕ} {w v : Fin d → ℝ} (hw : ∀ j : Fin d, w j ≠ 0) :
    weightedNorm w v = 0 ↔ v = 0 := by
  rw [weightedNorm, Real.sqrt_eq_zero (weightedNormSq_nonneg w v), weightedNormSq_eq_zero_iff hw]

/-- Strong formulation-based MSE loss over $N_{\mathrm{traj}}$ trajectories and $K + 1$ steps. -/
noncomputable def strongFormLoss {N_traj K d : ℕ} (w : Fin d → ℝ)
    (xHat y : Fin N_traj → Fin (K + 1) → Fin d → ℝ) : ℝ :=
  (N_traj : ℝ)⁻¹ * ∑ i : Fin N_traj,
    (K : ℝ)⁻¹ * ∑ k : Fin (K + 1), (d : ℝ)⁻¹ * weightedNormSq w (xHat i k - y i k)

theorem strongFormLoss_def {N_traj K d : ℕ} (w : Fin d → ℝ)
    (xHat y : Fin N_traj → Fin (K + 1) → Fin d → ℝ) :
    strongFormLoss w xHat y = (N_traj : ℝ)⁻¹ * ∑ i : Fin N_traj,
      (K : ℝ)⁻¹ * ∑ k : Fin (K + 1), (d : ℝ)⁻¹ * weightedNormSq w (xHat i k - y i k) := by rfl

theorem strongFormLoss_nonneg {N_traj K d : ℕ} (w : Fin d → ℝ)
    (xHat y : Fin N_traj → Fin (K + 1) → Fin d → ℝ) : 0 ≤ strongFormLoss w xHat y := by
  unfold strongFormLoss
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (by positivity) (weightedNormSq_nonneg w _)))

@[simp]
theorem strongFormLoss_self {N_traj K d : ℕ} (w : Fin d → ℝ)
    (y : Fin N_traj → Fin (K + 1) → Fin d → ℝ) : strongFormLoss w y y = 0 := by
  simp [strongFormLoss]

/-- The strong-form loss vanishes iff predictions match observations at all trajectories/times. -/
theorem strongFormLoss_eq_zero_iff {N_traj K d : ℕ} {w : Fin d → ℝ}
    {xHat y : Fin N_traj → Fin (K + 1) → Fin d → ℝ}
    (hN : 0 < N_traj) (hK : 0 < K) (hd : 0 < d) (hw : ∀ j : Fin d, w j ≠ 0) :
    strongFormLoss w xHat y = 0 ↔ ∀ i : Fin N_traj, ∀ k : Fin (K + 1), xHat i k = y i k := by
  constructor
  · intro h i k
    unfold strongFormLoss at h
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ mul_nonneg (by positivity)
      (Finset.sum_nonneg fun b _ ↦ mul_nonneg (by positivity)
        (weightedNormSq_nonneg w (xHat a b - y a b)))).mp
      ((mul_eq_zero.mp h).resolve_left (by positivity)) i (Finset.mem_univ i)
    have hk := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ mul_nonneg (by positivity)
      (weightedNormSq_nonneg w (xHat i b - y i b))).mp
      ((mul_eq_zero.mp hi).resolve_left (by positivity)) k (Finset.mem_univ k)
    exact sub_eq_zero.mp ((weightedNormSq_eq_zero_iff hw).mp
      ((mul_eq_zero.mp hk).resolve_left (by positivity)))
  · intro h
    have hEq : xHat = y := by ext i k j; exact congrFun (h i k) j
    rw [hEq, strongFormLoss_self]

/-! ### 2. Continuous Weak Formulation and Equivalence along Trajectories -/

/-- Weak formulation of $\dot{\mathbf{x}}(t) = \mathbf{f}(\mathbf{x}(t))$ on $[0, T]$: for any
$C^1$ test function $\phi$ vanishing at $0$ and $T$,
$-\int_0^T \dot{\phi}(t) x_i(t)\,dt = \int_0^T f_i(\mathbf{x}(t))\phi(t)\,dt$. -/
theorem weak_formulation_identity {d : ℕ} {f : (Fin d → ℝ) → (Fin d → ℝ)}
    {x : ℝ → (Fin d → ℝ)} {φ φ' : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : Continuous f) (hx_cont : ContinuousOn x (Set.Icc 0 T))
    (hx_deriv : ∀ t ∈ Set.Icc 0 T, ∀ i : Fin d, HasDerivAt (fun s ↦ x s i) (f (x t) i) t)
    (hφ'_cont : ContinuousOn φ' (Set.Icc 0 T))
    (hφ_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt φ (φ' t) t)
    (hφ0 : φ 0 = 0) (hφT : φ T = 0) (i : Fin d) :
    - ∫ t in (0 : ℝ)..T, φ' t * x t i = ∫ t in (0 : ℝ)..T, f (x t) i * φ t := by
  have huIcc : Set.uIcc (0 : ℝ) T = Set.Icc 0 T := Set.uIcc_of_le hT
  have hφ'_int : IntervalIntegrable φ' MeasureTheory.volume 0 T :=
    (huIcc.symm ▸ hφ'_cont).intervalIntegrable
  have hfx_int : IntervalIntegrable (fun t ↦ f (x t) i) MeasureTheory.volume 0 T :=
    (huIcc.symm ▸ (((continuous_apply i).comp hf).comp_continuousOn hx_cont)).intervalIntegrable
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := φ) (v := fun s ↦ x s i) (u' := φ') (v' := fun s ↦ f (x s) i)
    (fun t ht ↦ hφ_deriv t (huIcc ▸ ht)) (fun t ht ↦ hx_deriv t (huIcc ▸ ht) i) hφ'_int hfx_int
  have hcomm : (∫ t in (0 : ℝ)..T, φ t * f (x t) i) = ∫ t in (0 : ℝ)..T, f (x t) i * φ t :=
    intervalIntegral.integral_congr fun _ _ ↦ by ring
  linarith [hibp, hcomm, show φ T * x T i - φ 0 * x 0 i = 0 by rw [hφT, hφ0]; ring]

/-- Two solutions $\mathbf{x}, \widehat{\mathbf{x}}$ on $[0, T]$ ($T > 0$) with the same initial
state $\mathbf{x}_0$ coincide on $[0, T]$ iff $\mathbf{f}(\mathbf{x}(t)) =
\mathbf{f}_{\mathrm{NN}}(\widehat{\mathbf{x}}(t))$ for all $t \in [0, T]$. -/
theorem prop_weak_form_motivation_iff {d : ℕ} {f f_NN : (Fin d → ℝ) → (Fin d → ℝ)}
    {x xHat : ℝ → (Fin d → ℝ)} {x₀ : Fin d → ℝ} {T : ℝ} (hT : 0 < T)
    (hx0 : x 0 = x₀) (hxHat0 : xHat 0 = x₀)
    (hx : ∀ t ∈ Set.Icc 0 T, ∀ i : Fin d, HasDerivAt (fun s ↦ x s i) (f (x t) i) t)
    (hxHat : ∀ t ∈ Set.Icc 0 T, ∀ i : Fin d, HasDerivAt (fun s ↦ xHat s i) (f_NN (xHat t) i) t) :
    (∀ t ∈ Set.Icc 0 T, x t = xHat t) ↔ (∀ t ∈ Set.Icc 0 T, f (x t) = f_NN (xHat t)) := by
  constructor
  · intro hEq t ht
    ext i
    have hcongr : HasDerivWithinAt (fun s ↦ x s i) (f_NN (xHat t) i) (Set.Icc 0 T) t :=
      (hxHat t ht i).hasDerivWithinAt.congr (fun s hs ↦ congrFun (hEq s hs) i)
        (congrFun (hEq t ht) i)
    have huniq := (uniqueDiffOn_Icc hT) t ht
    exact ((hx t ht i).hasDerivWithinAt.derivWithin huniq).symm.trans (hcongr.derivWithin huniq)
  · intro hF t ht
    ext i
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · rw [hx0, hxHat0]
    · have hcont : ContinuousOn (fun s ↦ x s i - xHat s i) (Set.Icc 0 t) := fun s hs ↦
        ((hx s ⟨hs.1, hs.2.trans ht.2⟩ i).continuousAt.sub
          (hxHat s ⟨hs.1, hs.2.trans ht.2⟩ i).continuousAt).continuousWithinAt
      have hdiff : ∀ s ∈ Set.Ioo 0 t,
          HasDerivAt (fun u ↦ x u i - xHat u i) ((fun _ : ℝ ↦ (0 : ℝ)) s) s := fun s hs ↦ by
        have hsT : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
        have hsub := (hx s hsT i).sub (hxHat s hsT i)
        rwa [sub_eq_zero.mpr (congrFun (hF s hsT) i)] at hsub
      obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope (fun s ↦ x s i - xHat s i)
        (fun _ : ℝ ↦ (0 : ℝ)) ht_pos hcont hdiff
      rw [show x 0 i - xHat 0 i = 0 by rw [hx0, hxHat0, sub_self], sub_zero, sub_zero, eq_comm,
        div_eq_zero_iff] at hc
      linarith [hc.resolve_right ht_pos.ne']

/-- Master weak-form equation connecting $\mathbf{x}$ and $\mathbf{f}_{\mathrm{NN}}$ whenever
$\mathbf{f}(\mathbf{x}(t)) = \mathbf{f}_{\mathrm{NN}}(\widehat{\mathbf{x}}(t))$ on $[0, T]$. -/
theorem prop_weak_form_motivation_integral {d : ℕ} {f f_NN : (Fin d → ℝ) → (Fin d → ℝ)}
    {x xHat : ℝ → (Fin d → ℝ)} {x₀ : Fin d → ℝ} {φ φ' : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hf : Continuous f) (hx0 : x 0 = x₀) (hxHat0 : xHat 0 = x₀)
    (hx : ∀ t ∈ Set.Icc 0 T, ∀ i : Fin d, HasDerivAt (fun s ↦ x s i) (f (x t) i) t)
    (hxHat : ∀ t ∈ Set.Icc 0 T, ∀ i : Fin d, HasDerivAt (fun s ↦ xHat s i) (f_NN (xHat t) i) t)
    (hmatch : ∀ t ∈ Set.Icc 0 T, f (x t) = f_NN (xHat t))
    (hφ'_cont : ContinuousOn φ' (Set.Icc 0 T))
    (hφ_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt φ (φ' t) t)
    (hφ0 : φ 0 = 0) (hφT : φ T = 0) (i : Fin d) :
    - ∫ t in (0 : ℝ)..T, φ' t * x t i = ∫ t in (0 : ℝ)..T, f_NN (x t) i * φ t := by
  have htraj := (prop_weak_form_motivation_iff hT hx0 hxHat0 hx hxHat).mpr hmatch
  rw [weak_formulation_identity hT.le hf (IsODESolution.of_hasDerivAt hx0 hx).continuousOn hx
    hφ'_cont hφ_deriv hφ0 hφT i]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have ht' : t ∈ Set.Icc 0 T := Set.uIcc_of_le hT.le ▸ ht
  rw [congrFun (hmatch t ht') i, ← htraj t ht']

/-- Compactly supported smooth ($C_c^\infty(0, T)$) specialization of Proposition 2.1: for smooth
$\phi : \mathbb{R} \to \mathbb{R}$ with $\mathrm{tsupport}(\phi) \subseteq (0, T)$,
$-\int_0^T \dot{\phi}(t) x_i(t)\,dt = \int_0^T f_{\mathrm{NN}, i}(\mathbf{x}(t))\phi(t)\,dt$. -/
theorem prop_weak_form_motivation_compactSupport {d : ℕ} {f f_NN : (Fin d → ℝ) → (Fin d → ℝ)}
    {x xHat : ℝ → (Fin d → ℝ)} {x₀ : Fin d → ℝ} {φ : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hf : Continuous f) (hx0 : x 0 = x₀) (hxHat0 : xHat 0 = x₀)
    (hx : ∀ t ∈ Set.Icc 0 T, ∀ i : Fin d, HasDerivAt (fun s ↦ x s i) (f (x t) i) t)
    (hxHat : ∀ t ∈ Set.Icc 0 T, ∀ i : Fin d, HasDerivAt (fun s ↦ xHat s i) (f_NN (xHat t) i) t)
    (hmatch : ∀ t ∈ Set.Icc 0 T, f (x t) = f_NN (xHat t))
    (hφ_smooth : ContDiff ℝ ∞ φ) (hφ_supp : tsupport φ ⊆ Set.Ioo 0 T) (i : Fin d) :
    - ∫ t in (0 : ℝ)..T, deriv φ t * x t i = ∫ t in (0 : ℝ)..T, f_NN (x t) i * φ t :=
  prop_weak_form_motivation_integral hT hf hx0 hxHat0 hx hxHat hmatch
    (hφ_smooth.continuous_deriv (by simp)).continuousOn
    (fun t _ ↦ (hφ_smooth.differentiable (by simp) t).hasDerivAt)
    (image_eq_zero_of_notMem_tsupport fun h0 ↦ (hφ_supp h0).1.false)
    (image_eq_zero_of_notMem_tsupport fun hT' ↦ (hφ_supp hT').2.false) i

/-! ### 3. Trapezoidal Quadrature, Discrete Weak-Form Loss, and Polynomial Test Functions -/

/-- Trapezoidal quadrature weights on $Q + 2$ nodes: $h / 2$ at endpoints and $h$ in the interior.
-/
noncomputable def trapezoidalWeight (Q : ℕ) (h : ℝ) (q : Fin (Q + 2)) : ℝ :=
  if q = 0 ∨ q = Fin.last (Q + 1) then h / 2 else h

theorem trapezoidalWeight_def (Q : ℕ) (h : ℝ) (q : Fin (Q + 2)) :
    trapezoidalWeight Q h q = if q = 0 ∨ q = Fin.last (Q + 1) then h / 2 else h := by rfl

@[simp]
theorem trapezoidalWeight_zero (Q : ℕ) (h : ℝ) : trapezoidalWeight Q h 0 = h / 2 := by
  simp [trapezoidalWeight]

@[simp]
theorem trapezoidalWeight_last (Q : ℕ) (h : ℝ) :
    trapezoidalWeight Q h (Fin.last (Q + 1)) = h / 2 := by simp [trapezoidalWeight]

/-- At every interior node $q \in \{1, \dots, Q\}$, the trapezoidal quadrature weight is $h$. -/
theorem trapezoidalWeight_interior (Q : ℕ) (h : ℝ) (q : Fin Q) :
    trapezoidalWeight Q h q.succ.castSucc = h := by
  unfold trapezoidalWeight
  split_ifs with hcond
  · rcases hcond with h0 | hlast
    · exact absurd (congrArg Fin.val h0) (by simp)
    · have hval := congrArg Fin.val hlast; simp at hval; omega
  · rfl

/-- Composite trapezoidal rule sum over $Q + 2$ quadrature nodes. -/
noncomputable def trapezoidalRuleSum (Q : ℕ) (h : ℝ) (g : Fin (Q + 2) → ℝ) : ℝ :=
  ∑ q : Fin (Q + 2), trapezoidalWeight Q h q * g q

theorem trapezoidalRuleSum_def (Q : ℕ) (h : ℝ) (g : Fin (Q + 2) → ℝ) :
    trapezoidalRuleSum Q h g = ∑ q : Fin (Q + 2), trapezoidalWeight Q h q * g q := by rfl

/-- When the integrand vanishes at both endpoints, the trapezoidal sum reduces to the uniform
interior sum with weight $h$. -/
theorem trapezoidalRuleSum_eq_interior_sum (Q : ℕ) (h : ℝ) (g : Fin (Q + 2) → ℝ)
    (h0 : g 0 = 0) (hlast : g (Fin.last (Q + 1)) = 0) :
    trapezoidalRuleSum Q h g = ∑ q : Fin Q, h * g q.succ.castSucc := by
  unfold trapezoidalRuleSum
  rw [Fin.sum_univ_castSucc, hlast, mul_zero, add_zero, Fin.sum_univ_succ, Fin.castSucc_zero, h0,
    mul_zero, zero_add]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [trapezoidalWeight_interior]

/-- Weighted Frobenius squared norm $\|M\|_W^2 := \sum_{j=1}^J \|M_{:, j}\|_W^2$. -/
def weightedFrobeniusNormSq {d J : ℕ} (w : Fin d → ℝ) (M : Matrix (Fin d) (Fin J) ℝ) : ℝ :=
  ∑ j : Fin J, weightedNormSq w (fun l ↦ M l j)

theorem weightedFrobeniusNormSq_def {d J : ℕ} (w : Fin d → ℝ) (M : Matrix (Fin d) (Fin J) ℝ) :
    weightedFrobeniusNormSq w M = ∑ j : Fin J, weightedNormSq w (fun l ↦ M l j) := by rfl

theorem weightedFrobeniusNormSq_nonneg {d J : ℕ} (w : Fin d → ℝ) (M : Matrix (Fin d) (Fin J) ℝ) :
    0 ≤ weightedFrobeniusNormSq w M :=
  Finset.sum_nonneg fun j _ ↦ weightedNormSq_nonneg w (fun l ↦ M l j)

@[simp]
theorem weightedFrobeniusNormSq_zero {d J : ℕ} (w : Fin d → ℝ) :
    weightedFrobeniusNormSq w (0 : Matrix (Fin d) (Fin J) ℝ) = 0 := by
  simp [weightedFrobeniusNormSq, weightedNormSq]

theorem weightedFrobeniusNormSq_eq_zero_iff {d J : ℕ} {w : Fin d → ℝ}
    {M : Matrix (Fin d) (Fin J) ℝ} (hw : ∀ l : Fin d, w l ≠ 0) :
    weightedFrobeniusNormSq w M = 0 ↔ M = 0 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; exact weightedFrobeniusNormSq_zero w⟩
  have hcols := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    weightedNormSq_nonneg w (fun l ↦ M l j)).mp h
  ext l j
  exact congrFun ((weightedNormSq_eq_zero_iff hw).mp (hcols j (Finset.mem_univ j))) l

/-- Weak formulation-based discrete MSE loss
$\mathcal{L}_W^{\mathrm{weak}}(\boldsymbol{\theta}) = \frac{1}{J d N_{\mathrm{traj}}}
\sum_{i=1}^{N_{\mathrm{traj}}} \|\mathbf{Y}^{(i)}\dot{\boldsymbol{\Phi}} +
\mathbf{F}_{\mathrm{NN}}^{(i)}\boldsymbol{\Phi}\|_W^2$. -/
noncomputable def weakFormLoss {N_traj d Q J : ℕ} (w : Fin d → ℝ)
    (Y F_NN : Fin N_traj → Matrix (Fin d) (Fin Q) ℝ)
    (Phi dotPhi : Matrix (Fin Q) (Fin J) ℝ) : ℝ :=
  ((J : ℝ) * (d : ℝ) * (N_traj : ℝ))⁻¹ *
    ∑ i : Fin N_traj, weightedFrobeniusNormSq w (Y i * dotPhi + F_NN i * Phi)

theorem weakFormLoss_def {N_traj d Q J : ℕ} (w : Fin d → ℝ)
    (Y F_NN : Fin N_traj → Matrix (Fin d) (Fin Q) ℝ)
    (Phi dotPhi : Matrix (Fin Q) (Fin J) ℝ) :
    weakFormLoss w Y F_NN Phi dotPhi = ((J : ℝ) * (d : ℝ) * (N_traj : ℝ))⁻¹ *
      ∑ i : Fin N_traj, weightedFrobeniusNormSq w (Y i * dotPhi + F_NN i * Phi) := by rfl

theorem weakFormLoss_nonneg {N_traj d Q J : ℕ} (w : Fin d → ℝ)
    (Y F_NN : Fin N_traj → Matrix (Fin d) (Fin Q) ℝ)
    (Phi dotPhi : Matrix (Fin Q) (Fin J) ℝ) : 0 ≤ weakFormLoss w Y F_NN Phi dotPhi :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ weightedFrobeniusNormSq_nonneg w _)

/-- The discrete weak-form loss vanishes iff every trajectory residual matrix vanishes. -/
theorem weakFormLoss_eq_zero_iff {N_traj d Q J : ℕ} {w : Fin d → ℝ}
    {Y F_NN : Fin N_traj → Matrix (Fin d) (Fin Q) ℝ} {Phi dotPhi : Matrix (Fin Q) (Fin J) ℝ}
    (hN : 0 < N_traj) (hd : 0 < d) (hJ : 0 < J) (hw : ∀ l : Fin d, w l ≠ 0) :
    weakFormLoss w Y F_NN Phi dotPhi = 0 ↔
      ∀ i : Fin N_traj, Y i * dotPhi + F_NN i * Phi = 0 := by
  constructor
  · intro h i
    unfold weakFormLoss at h
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      weightedFrobeniusNormSq_nonneg w _).mp ((mul_eq_zero.mp h).resolve_left (by positivity))
    exact (weightedFrobeniusNormSq_eq_zero_iff hw).mp (hi i (Finset.mem_univ i))
  · intro h; unfold weakFormLoss; simp [h]

/-- Unimodal piecewise polynomial test function on $[a, b]$ with degree parameter $p$ and
normalization $C = ((b - a) / 2)^{-2p}$ ensuring $\|\phi\|_\infty = 1$. -/
noncomputable def polyTestFunc (a b : ℝ) (p : ℕ) (t : ℝ) : ℝ :=
  if t ∈ Set.Icc a b then (((b - a) / 2) ^ (2 * p))⁻¹ * (t - a) ^ p * (b - t) ^ p else 0

theorem polyTestFunc_def (a b : ℝ) (p : ℕ) (t : ℝ) :
    polyTestFunc a b p t =
      if t ∈ Set.Icc a b then (((b - a) / 2) ^ (2 * p))⁻¹ * (t - a) ^ p * (b - t) ^ p
      else 0 := by rfl

theorem polyTestFunc_of_mem {a b : ℝ} {p : ℕ} {t : ℝ} (ht : t ∈ Set.Icc a b) :
    polyTestFunc a b p t = (((b - a) / 2) ^ (2 * p))⁻¹ * (t - a) ^ p * (b - t) ^ p := by
  unfold polyTestFunc; split_ifs; rfl

theorem polyTestFunc_of_notMem {a b : ℝ} {p : ℕ} {t : ℝ} (ht : t ∉ Set.Icc a b) :
    polyTestFunc a b p t = 0 := by unfold polyTestFunc; split_ifs; rfl

/-- The polynomial test function vanishes at its left endpoint $a$ for $p \ge 1$. -/
@[simp]
theorem polyTestFunc_left {a b : ℝ} {p : ℕ} (hp : 1 ≤ p) : polyTestFunc a b p a = 0 := by
  unfold polyTestFunc; split_ifs
  · simp [zero_pow (Nat.one_le_iff_ne_zero.mp hp)]
  · rfl

/-- The polynomial test function vanishes at its right endpoint $b$ for $p \ge 1$. -/
@[simp]
theorem polyTestFunc_right {a b : ℝ} {p : ℕ} (hp : 1 ≤ p) : polyTestFunc a b p b = 0 := by
  unfold polyTestFunc; split_ifs
  · simp [zero_pow (Nat.one_le_iff_ne_zero.mp hp)]
  · rfl

/-- At the midpoint $(a + b) / 2$ of $[a, b]$ ($a < b$), `polyTestFunc` attains peak value $1$. -/
theorem polyTestFunc_midpoint {a b : ℝ} (hab : a < b) (p : ℕ) :
    polyTestFunc a b p ((a + b) / 2) = 1 := by
  rw [polyTestFunc_of_mem ⟨by linarith, by linarith⟩,
    show (a + b) / 2 - a = (b - a) / 2 by ring, show b - (a + b) / 2 = (b - a) / 2 by ring,
    mul_assoc, ← pow_add, ← two_mul]
  exact inv_mul_cancel₀ (pow_ne_zero _ (by linarith))

/-- Symmetry of the piecewise polynomial test function about $(a + b) / 2$. -/
theorem polyTestFunc_symm (a b : ℝ) (p : ℕ) (t : ℝ) :
    polyTestFunc a b p (a + b - t) = polyTestFunc a b p t := by
  have hmem : a + b - t ∈ Set.Icc a b ↔ t ∈ Set.Icc a b := by
    simp only [Set.mem_Icc]; constructor <;> intro ⟨_, _⟩ <;> constructor <;> linarith
  by_cases ht : t ∈ Set.Icc a b
  · rw [polyTestFunc_of_mem (hmem.mpr ht), polyTestFunc_of_mem ht,
      show a + b - t - a = b - t by ring, show b - (a + b - t) = t - a by ring]; ring
  · rw [polyTestFunc_of_notMem (mt hmem.mp ht), polyTestFunc_of_notMem ht]

/-- Nonnegativity of `polyTestFunc` when $a \le b$. -/
theorem polyTestFunc_nonneg {a b : ℝ} (hab : a ≤ b) (p : ℕ) (t : ℝ) :
    0 ≤ polyTestFunc a b p t := by
  unfold polyTestFunc; split_ifs with ht
  · have : 0 ≤ t - a := sub_nonneg.mpr ht.1
    have : 0 ≤ b - t := sub_nonneg.mpr ht.2
    have : 0 ≤ (b - a) / 2 := by linarith
    positivity
  · exact le_rfl

/-- Upper bound `polyTestFunc a b p t ≤ 1` when $a < b$. -/
theorem polyTestFunc_le_one {a b : ℝ} (hab : a < b) (p : ℕ) (t : ℝ) :
    polyTestFunc a b p t ≤ 1 := by
  unfold polyTestFunc; split_ifs with ht
  · have hamgm : (t - a) * (b - t) ≤ ((b - a) / 2) ^ 2 := by
      linarith [sq_nonneg (t - (a + b) / 2)]
    have hpow : (t - a) ^ p * (b - t) ^ p ≤ ((b - a) / 2) ^ (2 * p) := by
      simpa [mul_pow, ← pow_mul] using
        pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)) hamgm p
    have hpos : 0 < ((b - a) / 2) ^ (2 * p) := pow_pos (by linarith) _
    calc (((b - a) / 2) ^ (2 * p))⁻¹ * (t - a) ^ p * (b - t) ^ p
        = (((b - a) / 2) ^ (2 * p))⁻¹ * ((t - a) ^ p * (b - t) ^ p) := by ring
      _ ≤ (((b - a) / 2) ^ (2 * p))⁻¹ * ((b - a) / 2) ^ (2 * p) :=
        mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hpos.le)
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  · norm_num

/-- Sup-norm bound $|\phi(t)| \le 1$ for all $t \in \mathbb{R}$ when $a < b$. -/
theorem abs_polyTestFunc_le_one {a b : ℝ} (hab : a < b) (p : ℕ) (t : ℝ) :
    |polyTestFunc a b p t| ≤ 1 := by
  rw [abs_of_nonneg (polyTestFunc_nonneg hab.le p t)]; exact polyTestFunc_le_one hab p t

/-- Vanishing derivative of the polynomial core at the left endpoint $t = a$ for $p \ge 2$. -/
theorem hasDerivAt_polyTestFunc_core_left (a b : ℝ) {p : ℕ} (hp : 2 ≤ p) :
    HasDerivAt (fun t ↦ (((b - a) / 2) ^ (2 * p))⁻¹ * (t - a) ^ p * (b - t) ^ p) 0 a := by
  have h1 : HasDerivAt (fun t ↦ t - a) 1 a := (hasDerivAt_id a).sub_const a
  have h2 : HasDerivAt (fun t ↦ (t - a) ^ p) 0 a := by
    convert h1.pow p using 1; simp [zero_pow (by omega : p - 1 ≠ 0)]
  have h3 : HasDerivAt (fun t ↦ (((b - a) / 2) ^ (2 * p))⁻¹ * (t - a) ^ p)
      ((((b - a) / 2) ^ (2 * p))⁻¹ * 0) a := h2.const_mul _
  have h4 : HasDerivAt (fun t ↦ b - t) (-1) a := (hasDerivAt_id a).const_sub b
  convert h3.mul (h4.pow p) using 1
  simp [zero_pow (by omega : p ≠ 0)]

/-- Vanishing derivative of the polynomial core at the right endpoint $t = b$ for $p \ge 2$. -/
theorem hasDerivAt_polyTestFunc_core_right (a b : ℝ) {p : ℕ} (hp : 2 ≤ p) :
    HasDerivAt (fun t ↦ (((b - a) / 2) ^ (2 * p))⁻¹ * (t - a) ^ p * (b - t) ^ p) 0 b := by
  have h1 : HasDerivAt (fun t ↦ t - a) 1 b := (hasDerivAt_id b).sub_const a
  have h3 : HasDerivAt (fun t ↦ (((b - a) / 2) ^ (2 * p))⁻¹ * (t - a) ^ p)
      ((((b - a) / 2) ^ (2 * p))⁻¹ * ((p : ℝ) * (b - a) ^ (p - 1) * 1)) b :=
    (h1.pow p).const_mul _
  have h4 : HasDerivAt (fun t ↦ b - t) (-1) b := (hasDerivAt_id b).const_sub b
  have h5 : HasDerivAt (fun t ↦ (b - t) ^ p) 0 b := by
    convert h4.pow p using 1; simp [zero_pow (by omega : p - 1 ≠ 0)]
  convert h3.mul h5 using 1
  simp [zero_pow (by omega : p ≠ 0)]

/-- For $a < b$ and $p \ge 2$, the piecewise polynomial test function $\phi$ is differentiable at
the left endpoint $t = a$ with derivative $0$. -/
theorem hasDerivAt_polyTestFunc_left {a b : ℝ} (hab : a < b) {p : ℕ} (hp : 2 ≤ p) :
    HasDerivAt (polyTestFunc a b p) 0 a := by
  have hleft : HasDerivWithinAt (polyTestFunc a b p) 0 (Set.Iic a) a := by
    refine (hasDerivWithinAt_const a (Set.Iic a) (0 : ℝ)).congr (fun t ht ↦ ?_)
      (polyTestFunc_left (by omega))
    rcases eq_or_lt_of_le ht with rfl | hlt
    · exact polyTestFunc_left (by omega)
    · exact polyTestFunc_of_notMem fun h ↦ hlt.not_ge h.1
  have hright : HasDerivWithinAt (polyTestFunc a b p) 0 (Set.Ici a) a := by
    have hev : polyTestFunc a b p =ᶠ[nhdsWithin a (Set.Ici a)]
        fun t ↦ (((b - a) / 2) ^ (2 * p))⁻¹ * (t - a) ^ p * (b - t) ^ p := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hab)] with t ht1 ht2
      exact polyTestFunc_of_mem ⟨ht1, ht2.le⟩
    exact (hasDerivAt_polyTestFunc_core_left a b hp).hasDerivWithinAt.congr_of_eventuallyEq hev
      (polyTestFunc_of_mem ⟨le_rfl, hab.le⟩)
  have hunion := hleft.union hright
  rw [Set.Iic_union_Ici] at hunion
  exact hasDerivWithinAt_univ.mp hunion

/-- For $a < b$ and $p \ge 2$, the piecewise polynomial test function $\phi$ is differentiable at
the right endpoint $t = b$ with derivative $0$. -/
theorem hasDerivAt_polyTestFunc_right {a b : ℝ} (hab : a < b) {p : ℕ} (hp : 2 ≤ p) :
    HasDerivAt (polyTestFunc a b p) 0 b := by
  have hleft : HasDerivAt (polyTestFunc a b p) 0 (a + b - b) := by
    simpa [add_sub_cancel_right] using hasDerivAt_polyTestFunc_left hab hp
  have hcomp : HasDerivAt (fun t ↦ polyTestFunc a b p (a + b - t)) (0 * (-1)) b :=
    hleft.comp b ((hasDerivAt_id b).const_sub (a + b))
  have heq : (fun t ↦ polyTestFunc a b p (a + b - t)) = polyTestFunc a b p :=
    funext (polyTestFunc_symm a b p)
  rw [heq, zero_mul] at hcomp
  exact hcomp

/-- Overlap length $\ell_{\mathrm{overlap}} = \lfloor \ell (1 - \sqrt{1 - s^{1/p}}) \rfloor$. -/
noncomputable def testFuncOverlap (ℓ p : ℕ) (s : ℝ) : ℤ :=
  ⌊(ℓ : ℝ) * (1 - Real.sqrt (1 - s ^ ((1 : ℝ) / (p : ℝ))))⌋

theorem testFuncOverlap_def (ℓ p : ℕ) (s : ℝ) :
    testFuncOverlap ℓ p s = ⌊(ℓ : ℝ) * (1 - Real.sqrt (1 - s ^ ((1 : ℝ) / (p : ℝ))))⌋ := by rfl

/-- When $s = 0$ and $p \ne 0$, neighboring test functions have disjoint supports. -/
@[simp]
theorem testFuncOverlap_zero (ℓ : ℕ) {p : ℕ} (hp : p ≠ 0) : testFuncOverlap ℓ p 0 = 0 := by
  unfold testFuncOverlap
  rw [Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.mpr hp))]; simp

/-- Total number of test functions
$J = 1 + \lfloor (K + 1 - \ell) / (\ell - \ell_{\mathrm{overlap}}) \rfloor$. -/
noncomputable def testFuncCount (K ℓ : ℕ) (ℓ_overlap : ℤ) : ℤ :=
  1 + ⌊((K : ℝ) + 1 - (ℓ : ℝ)) / ((ℓ : ℝ) - (ℓ_overlap : ℝ))⌋

theorem testFuncCount_def (K ℓ : ℕ) (ℓ_overlap : ℤ) :
    testFuncCount K ℓ ℓ_overlap =
      1 + ⌊((K : ℝ) + 1 - (ℓ : ℝ)) / ((ℓ : ℝ) - (ℓ_overlap : ℝ))⌋ := by rfl

/-! ### 4. State-Wise Weighting, State-RBA, and Averaged Relative $\ell_2$ Test Error -/

/-- Empirical mean $\mu_\ell$ of the $\ell$-th state component across trajectories and steps. -/
noncomputable def empiricalStateMean {N_traj K d : ℕ}
    (y : Fin N_traj → Fin (K + 1) → Fin d → ℝ) (l : Fin d) : ℝ :=
  ((N_traj : ℝ) * ((K : ℝ) + 1))⁻¹ * ∑ i : Fin N_traj, ∑ k : Fin (K + 1), y i k l

theorem empiricalStateMean_def {N_traj K d : ℕ}
    (y : Fin N_traj → Fin (K + 1) → Fin d → ℝ) (l : Fin d) :
    empiricalStateMean y l =
      ((N_traj : ℝ) * ((K : ℝ) + 1))⁻¹ * ∑ i : Fin N_traj, ∑ k : Fin (K + 1), y i k l := by rfl

/-- Empirical variance $\sigma_\ell^2$ of the $\ell$-th state component. -/
noncomputable def empiricalStateVar {N_traj K d : ℕ}
    (y : Fin N_traj → Fin (K + 1) → Fin d → ℝ) (l : Fin d) : ℝ :=
  ((N_traj : ℝ) * ((K : ℝ) + 1))⁻¹ *
    ∑ i : Fin N_traj, ∑ k : Fin (K + 1), (y i k l - empiricalStateMean y l) ^ 2

theorem empiricalStateVar_def {N_traj K d : ℕ}
    (y : Fin N_traj → Fin (K + 1) → Fin d → ℝ) (l : Fin d) :
    empiricalStateVar y l = ((N_traj : ℝ) * ((K : ℝ) + 1))⁻¹ *
      ∑ i : Fin N_traj, ∑ k : Fin (K + 1), (y i k l - empiricalStateMean y l) ^ 2 := by rfl

theorem empiricalStateVar_nonneg {N_traj K d : ℕ}
    (y : Fin N_traj → Fin (K + 1) → Fin d → ℝ) (l : Fin d) : 0 ≤ empiricalStateVar y l :=
  mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- State-RBA multiplier update $\boldsymbol{\lambda}^k = \gamma \boldsymbol{\lambda}^{k-1} +
\eta^\ast \sqrt{W}\mathbf{e}^{k-1} / \|\sqrt{W}\mathbf{e}^{k-1}\|_\infty$. -/
noncomputable def stateRBAUpdate {d : ℕ} (γ η_star : ℝ)
    (wSqrt e lambda_prev : Fin d → ℝ) : Fin d → ℝ :=
  fun l ↦ γ * lambda_prev l + η_star * (wSqrt l * e l) / (⨆ j : Fin d, |wSqrt j * e j|)

theorem stateRBAUpdate_def {d : ℕ} (γ η_star : ℝ)
    (wSqrt e lambda_prev : Fin d → ℝ) (l : Fin d) :
    stateRBAUpdate γ η_star wSqrt e lambda_prev l =
      γ * lambda_prev l + η_star * (wSqrt l * e l) / (⨆ j : Fin d, |wSqrt j * e j|) := by rfl

/-- When $\gamma = 1$ and $\eta^\ast = 0$, the State-RBA multipliers remain unchanged. -/
@[simp]
theorem stateRBAUpdate_off {d : ℕ} (wSqrt e lambda_prev : Fin d → ℝ) :
    stateRBAUpdate 1 0 wSqrt e lambda_prev = lambda_prev := by ext l; simp [stateRBAUpdate]

/-- Positivity of State-RBA multipliers under $\gamma > 0$, $\eta^\ast \ge 0$, $\sqrt{W}, \mathbf{e}
\ge 0$, and $\boldsymbol{\lambda}^{k-1} > 0$. -/
theorem stateRBAUpdate_pos {d : ℕ} {γ η_star : ℝ} {wSqrt e lambda_prev : Fin d → ℝ}
    (hγ : 0 < γ) (hη : 0 ≤ η_star) (hw : ∀ l, 0 ≤ wSqrt l) (he : ∀ l, 0 ≤ e l)
    (hlam : ∀ l, 0 < lambda_prev l) (l : Fin d) :
    0 < stateRBAUpdate γ η_star wSqrt e lambda_prev l := by
  unfold stateRBAUpdate
  have hsup : 0 ≤ ⨆ j : Fin d, |wSqrt j * e j| :=
    (abs_nonneg _).trans (le_ciSup (f := fun j : Fin d ↦ |wSqrt j * e j|)
      (Finite.bddAbove_range _) l)
  linarith [mul_pos hγ (hlam l), div_nonneg (mul_nonneg hη (mul_nonneg (hw l) (he l))) hsup]

/-- Upper bound on a State-RBA update step: $\lambda_\ell^k \le \gamma \lambda_\ell^{k-1} +
\eta^\ast$. -/
theorem stateRBAUpdate_le {d : ℕ} {γ η_star : ℝ} {wSqrt e lambda_prev : Fin d → ℝ}
    (hη : 0 ≤ η_star) (l : Fin d) :
    stateRBAUpdate γ η_star wSqrt e lambda_prev l ≤ γ * lambda_prev l + η_star := by
  unfold stateRBAUpdate
  have hle_sup : |wSqrt l * e l| ≤ ⨆ j : Fin d, |wSqrt j * e j| :=
    le_ciSup (f := fun j : Fin d ↦ |wSqrt j * e j|) (Finite.bddAbove_range _) l
  have hdiv_le : (wSqrt l * e l) / (⨆ j : Fin d, |wSqrt j * e j|) ≤ 1 := by
    rcases eq_or_lt_of_le ((abs_nonneg _).trans hle_sup) with h0 | hpos
    · rw [← h0, div_zero]; exact zero_le_one
    · rw [div_le_iff₀ hpos, one_mul]; exact (le_abs_self _).trans hle_sup
  have hmul : η_star * (wSqrt l * e l) / (⨆ j : Fin d, |wSqrt j * e j|) ≤ η_star := by
    rw [mul_div_assoc]; simpa using mul_le_mul_of_nonneg_left hdiv_le hη
  linarith

/-- Weak-form State-RBA residual vector averaged over trajectories and test functions. -/
noncomputable def weakRBAResidual {N_traj d Q J : ℕ}
    (Y F_NN : Fin N_traj → Matrix (Fin d) (Fin Q) ℝ)
    (Phi dotPhi : Matrix (Fin Q) (Fin J) ℝ) : Fin d → ℝ :=
  fun l ↦ ((N_traj : ℝ) * (J : ℝ))⁻¹ *
    ∑ i : Fin N_traj, ∑ j : Fin J, |(Y i * dotPhi + F_NN i * Phi) l j|

theorem weakRBAResidual_def {N_traj d Q J : ℕ}
    (Y F_NN : Fin N_traj → Matrix (Fin d) (Fin Q) ℝ)
    (Phi dotPhi : Matrix (Fin Q) (Fin J) ℝ) (l : Fin d) :
    weakRBAResidual Y F_NN Phi dotPhi l = ((N_traj : ℝ) * (J : ℝ))⁻¹ *
      ∑ i : Fin N_traj, ∑ j : Fin J, |(Y i * dotPhi + F_NN i * Phi) l j| := by rfl

theorem weakRBAResidual_nonneg {N_traj d Q J : ℕ}
    (Y F_NN : Fin N_traj → Matrix (Fin d) (Fin Q) ℝ)
    (Phi dotPhi : Matrix (Fin Q) (Fin J) ℝ) (l : Fin d) :
    0 ≤ weakRBAResidual Y F_NN Phi dotPhi l :=
  mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Strong-form State-RBA residual vector averaged over trajectories and time steps. -/
noncomputable def strongRBAResidual {N_traj K d : ℕ}
    (xHat y : Fin N_traj → Fin K → Fin d → ℝ) : Fin d → ℝ :=
  fun l ↦ (N_traj : ℝ)⁻¹ * ∑ i : Fin N_traj, (K : ℝ)⁻¹ * ∑ k : Fin K, |xHat i k l - y i k l|

theorem strongRBAResidual_def {N_traj K d : ℕ}
    (xHat y : Fin N_traj → Fin K → Fin d → ℝ) (l : Fin d) :
    strongRBAResidual xHat y l = (N_traj : ℝ)⁻¹ * ∑ i : Fin N_traj,
      (K : ℝ)⁻¹ * ∑ k : Fin K, |xHat i k l - y i k l| := by rfl

theorem strongRBAResidual_nonneg {N_traj K d : ℕ}
    (xHat y : Fin N_traj → Fin K → Fin d → ℝ) (l : Fin d) : 0 ≤ strongRBAResidual xHat y l :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))

/-- Averaged relative $\ell_2$ test error over $N_{\mathrm{test}}$ trajectories, $d$ components,
and $K + 1$ time steps. -/
noncomputable def relativeL2TestError {N_test K d : ℕ}
    (x xTilde : Fin N_test → Fin (K + 1) → Fin d → ℝ) : ℝ :=
  ((d : ℝ) * (N_test : ℝ))⁻¹ * ∑ i : Fin N_test, ∑ j : Fin d,
    Real.sqrt ((∑ k : Fin (K + 1), (x i k j - xTilde i k j) ^ 2) /
      (∑ k : Fin (K + 1), (x i k j) ^ 2))

theorem relativeL2TestError_def {N_test K d : ℕ}
    (x xTilde : Fin N_test → Fin (K + 1) → Fin d → ℝ) :
    relativeL2TestError x xTilde = ((d : ℝ) * (N_test : ℝ))⁻¹ * ∑ i : Fin N_test, ∑ j : Fin d,
      Real.sqrt ((∑ k : Fin (K + 1), (x i k j - xTilde i k j) ^ 2) /
        (∑ k : Fin (K + 1), (x i k j) ^ 2)) := by rfl

theorem relativeL2TestError_nonneg {N_test K d : ℕ}
    (x xTilde : Fin N_test → Fin (K + 1) → Fin d → ℝ) : 0 ≤ relativeL2TestError x xTilde :=
  mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)

@[simp]
theorem relativeL2TestError_self {N_test K d : ℕ}
    (x : Fin N_test → Fin (K + 1) → Fin d → ℝ) : relativeL2TestError x x = 0 := by
  simp [relativeL2TestError]

end Papers.arxiv_2604_02601
