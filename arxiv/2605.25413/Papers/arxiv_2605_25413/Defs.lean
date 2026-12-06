module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaquan Zhang, Caiyan Qin, Haoyu Bian,
   Libin Cai, Yi Lu, Chaoning Zhang, Wei Dong, Yuanfang Guo, Yang Yang, Heng Tao Shen,
   "Autoregression-Free Neural Operators for Time-Dependent PDEs", arXiv:2605.25413v3,
   https://arxiv.org/abs/2605.25413. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.FiniteAbelian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Topology.EMetricSpace.Lipschitz

import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Core Definitions for Autoregression-Free Neural Operators

Core mathematical definitions and API lemmas for the formalization of
*Autoregression-Free Neural Operators for Time-Dependent PDEs* (`arXiv:2605.25413v3`).

## Main declarations

* `SemigroupFlow`: continuous-time solution operator family `Φ_t` on an invariant state set `U`,
  with `SemigroupFlow.iterate_eq` establishing `Φ (n * Δt) u = (Φ Δt)^[n] u`.
* `rolloutIterate`, `rolloutError`, `localApproxError`: discrete autoregressive rollout and error.
* `eulerStep`, `latentRollout`, `latentConsistencyError`, `decodedError`, `reconResidual`:
  explicit Euler latent evolution and physical-space reconstruction residual.
* `spectralMultiplier`, `spectralConv`, `FourierLayer`, `fourierLayerMap`,
  `stackedFourierLayers`, `IsModeTruncated`: Fourier neural operator spectral layers on a finite
  abelian periodic grid via `AddChar.dft` and `AddChar.dftInv`.
* `inducedLatentFlow`, `residualSpecLayer`, `centralDiff`, `flowMatchingLoss`, `reconLoss`,
  `rolloutLoss`, `totalLoss`: latent flow operator, discrete central differences, and training
  loss functionals with non-negativity and vanishing characterizations.

## Source correspondence

* `arxiv.tex` (`arXiv:2605.25413v3`):
  - Section 3.1: `SemigroupFlow`, `SemigroupFlow.iterate_eq`, `rolloutIterate`,
    `rolloutError`, `localApproxError`, `reconResidualMap`.
  - Section 3.2 & Section 4.3: `eulerStep`, `latentRollout`,
    `latentConsistencyError`, `decodedError`, `reconResidual`, `inducedLatentFlow`,
    `flowMatchingLoss`.
  - Section 4.2 & Section 4.4: `spectralMultiplier`,
    `spectralConv`, `IsModeTruncated`, `FourierLayer`, `fourierLayerMap`,
    `stackedFourierLayers`, `residualSpecLayer`.
  - Section 4.5: `centralDiff`, `reconLoss`, `rolloutLoss`, `totalLoss`.
-/

public section

open scoped BigOperators
open Set WithLp

namespace Papers.arxiv_2605_25413

/-! ### Continuous-Time Semigroup Flow and Autoregressive Rollout -/

section SemigroupAndRollout

/-- A continuous-time PDE solution operator semigroup `{Φ_t}_{t ≥ 0}` acting on an invariant
subset `U` of admissible physical states in a space `E`. -/
@[ext]
structure SemigroupFlow {E : Type*} (U : Set E) where
  /-- Evolution map at nonnegative time `t`. -/
  toFun : ℝ → E → E
  /-- Identity at `t = 0` on `U`. -/
  id_zero' : ∀ u ∈ U, toFun 0 u = u
  /-- Semigroup composition law `Φ_{s+t} = Φ_s ∘ Φ_t` on `U` for `s, t ≥ 0`. -/
  comp_add' : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ u ∈ U, toFun (s + t) u = toFun s (toFun t u)
  /-- Positive-time invariance of the admissible state subset `U`. -/
  mapsTo' : ∀ t : ℝ, 0 ≤ t → MapsTo (toFun t) U U

attribute [nolint defsWithUnderscore] SemigroupFlow.toFun

@[nolint defsWithUnderscore]
instance {E : Type*} {U : Set E} : CoeFun (SemigroupFlow U) (fun _ ↦ ℝ → E → E) where
  coe Φ := Φ.toFun

/-- Coercion evaluation on a constructed `SemigroupFlow`. -/
@[simp]
theorem SemigroupFlow.coe_mk {E : Type*} {U : Set E} (f : ℝ → E → E)
    (h0 : ∀ u ∈ U, f 0 u = u)
    (hadd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ u ∈ U, f (s + t) u = f s (f t u))
    (hmaps : ∀ t : ℝ, 0 ≤ t → MapsTo (f t) U U) :
    ((⟨f, h0, hadd, hmaps⟩ : SemigroupFlow U) : ℝ → E → E) = f := by rfl

/-- Pointwise identity at `t = 0` for a `SemigroupFlow`. -/
@[simp]
theorem SemigroupFlow.apply_zero {E : Type*} {U : Set E} (Φ : SemigroupFlow U)
    {u : E} (hu : u ∈ U) : Φ 0 u = u :=
  Φ.id_zero' u hu

/-- Semigroup composition identity `Φ (s + t) u = Φ s (Φ t u)` on `U`. -/
theorem SemigroupFlow.apply_add {E : Type*} {U : Set E} (Φ : SemigroupFlow U)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {u : E} (hu : u ∈ U) :
    Φ (s + t) u = Φ s (Φ t u) :=
  Φ.comp_add' s t hs ht u hu

/-- Forward invariance of `U` under `Φ t` for `0 ≤ t`. -/
theorem SemigroupFlow.mapsTo {E : Type*} {U : Set E} (Φ : SemigroupFlow U)
    {t : ℝ} (ht : 0 ≤ t) : MapsTo (Φ t) U U :=
  Φ.mapsTo' t ht

/-- Uniform-step semigroup iteration: `Φ (n * Δt) u = (Φ Δt)^[n] u` for `0 ≤ Δt` and `u ∈ U`. -/
theorem SemigroupFlow.iterate_eq {E : Type*} {U : Set E} (Φ : SemigroupFlow U)
    {Δt : ℝ} (hΔt : 0 ≤ Δt) (n : ℕ) {u : E} (hu : u ∈ U) :
    Φ (n * Δt) u = (Φ Δt)^[n] u := by
  induction n with
  | zero =>
    simp [hu]
  | succ k ih =>
    have hk : 0 ≤ (k : ℝ) * Δt := mul_nonneg (Nat.cast_nonneg k) hΔt
    have hstep : ((k + 1 : ℕ) : ℝ) * Δt = Δt + (k : ℝ) * Δt := by
      push_cast
      ring
    rw [hstep, Φ.apply_add hΔt hk hu, ih, Function.iterate_succ_apply']

/-- Recursive `n`-step rollout `F^[n] u₀` of a one-step map `F`. -/
@[nolint defsWithUnderscore]
def rolloutIterate {E : Type*} (F : E → E) (u₀ : E) (n : ℕ) : E :=
  F^[n] u₀

/-- Definitional formula for `rolloutIterate`. -/
theorem rolloutIterate_def {E : Type*} (F : E → E) (u₀ : E) :
    rolloutIterate F u₀ = fun n ↦ F^[n] u₀ := by rfl

/-- Pointwise formula for `rolloutIterate`. -/
@[simp]
theorem rolloutIterate_apply {E : Type*} (F : E → E) (u₀ : E) (n : ℕ) :
    rolloutIterate F u₀ n = F^[n] u₀ := by rfl

/-- Base step of `rolloutIterate`. -/
theorem rolloutIterate_zero {E : Type*} (F : E → E) (u₀ : E) :
    rolloutIterate F u₀ 0 = u₀ := by rfl

/-- Recursive step of `rolloutIterate`. -/
theorem rolloutIterate_succ {E : Type*} (F : E → E) (u₀ : E) (n : ℕ) :
    rolloutIterate F u₀ (n + 1) = F (rolloutIterate F u₀ n) := by
  rw [rolloutIterate_apply, rolloutIterate_apply, Function.iterate_succ_apply']

/-- Rollout error `e(t) = û_t - u_t` between predicted and exact states. -/
@[nolint defsWithUnderscore]
def rolloutError {E : Type*} [Sub E] (uHat u : ℕ → E) (n : ℕ) : E :=
  uHat n - u n

/-- Definitional formula for `rolloutError`. -/
theorem rolloutError_def {E : Type*} [Sub E] (uHat u : ℕ → E) :
    rolloutError uHat u = fun n ↦ uHat n - u n := by rfl

/-- Pointwise evaluation formula for `rolloutError`. -/
@[simp]
theorem rolloutError_apply {E : Type*} [Sub E] (uHat u : ℕ → E) (n : ℕ) :
    rolloutError uHat u n = uHat n - u n := by rfl

/-- Local one-step approximation error `‖F(u_k) - Φ_step(u_k)‖`. -/
@[nolint defsWithUnderscore]
noncomputable def localApproxError {E : Type*} [NormedAddCommGroup E]
    (F ΦStep : E → E) (u : ℕ → E) (n : ℕ) : ℝ :=
  ‖F (u n) - ΦStep (u n)‖

/-- Definitional formula for `localApproxError`. -/
theorem localApproxError_def {E : Type*} [NormedAddCommGroup E]
    (F ΦStep : E → E) (u : ℕ → E) :
    localApproxError F ΦStep u = fun n ↦ ‖F (u n) - ΦStep (u n)‖ := by rfl

/-- Pointwise formula for `localApproxError`. -/
@[simp]
theorem localApproxError_apply {E : Type*} [NormedAddCommGroup E]
    (F ΦStep : E → E) (u : ℕ → E) (n : ℕ) :
    localApproxError F ΦStep u n = ‖F (u n) - ΦStep (u n)‖ := by rfl

/-- Encoder-decoder reconstruction residual `r(u) = Dec(Enc(u)) - u`. -/
@[nolint defsWithUnderscore]
def reconResidualMap {E F : Type*} [Sub E] (Enc : E → F) (Dec : F → E) (u : E) : E :=
  Dec (Enc u) - u

/-- Definitional formula for `reconResidualMap`. -/
theorem reconResidualMap_def {E F : Type*} [Sub E] (Enc : E → F) (Dec : F → E) :
    reconResidualMap Enc Dec = fun u ↦ Dec (Enc u) - u := by rfl

/-- Pointwise formula for `reconResidualMap`. -/
@[simp]
theorem reconResidualMap_apply {E F : Type*} [Sub E] (Enc : E → F) (Dec : F → E) (u : E) :
    reconResidualMap Enc Dec u = Dec (Enc u) - u := by rfl

end SemigroupAndRollout

/-! ### Latent Space Euler Evolution and Consistency Error -/

section LatentRollout

/-- Explicit Euler update `ẑ ↦ ẑ + Δt • v(ẑ, b)` in latent space. -/
@[nolint defsWithUnderscore]
def eulerStep {F B : Type*} [Add F] [SMul ℝ F] (v : F → B → F) (b : B) (Δt : ℝ)
    (z : F) : F :=
  z + Δt • v z b

/-- Definitional formula for `eulerStep`. -/
theorem eulerStep_def {F B : Type*} [Add F] [SMul ℝ F] (v : F → B → F) (b : B) (Δt : ℝ) :
    eulerStep v b Δt = fun z ↦ z + Δt • v z b := by rfl

/-- Pointwise formula for `eulerStep`. -/
@[simp]
theorem eulerStep_apply {F B : Type*} [Add F] [SMul ℝ F] (v : F → B → F) (b : B) (Δt : ℝ)
    (z : F) : eulerStep v b Δt z = z + Δt • v z b := by rfl

/-- Multi-step explicit Euler rollout in latent space starting from `z₀`. -/
@[nolint defsWithUnderscore]
def latentRollout {F B : Type*} [Add F] [SMul ℝ F] (v : F → B → F) (b : B) (Δt : ℝ)
    (z₀ : F) (n : ℕ) : F :=
  (eulerStep v b Δt)^[n] z₀

/-- Definitional formula for `latentRollout`. -/
theorem latentRollout_def {F B : Type*} [Add F] [SMul ℝ F] (v : F → B → F) (b : B)
    (Δt : ℝ) (z₀ : F) :
    latentRollout v b Δt z₀ = fun n ↦ (eulerStep v b Δt)^[n] z₀ := by rfl

/-- Pointwise formula for `latentRollout`. -/
@[simp]
theorem latentRollout_apply {F B : Type*} [Add F] [SMul ℝ F] (v : F → B → F) (b : B)
    (Δt : ℝ) (z₀ : F) (n : ℕ) :
    latentRollout v b Δt z₀ n = (eulerStep v b Δt)^[n] z₀ := by rfl

/-- Base step of `latentRollout`. -/
theorem latentRollout_zero {F B : Type*} [Add F] [SMul ℝ F] (v : F → B → F) (b : B)
    (Δt : ℝ) (z₀ : F) : latentRollout v b Δt z₀ 0 = z₀ := by rfl

/-- Recursive step of `latentRollout`. -/
theorem latentRollout_succ {F B : Type*} [Add F] [SMul ℝ F] (v : F → B → F) (b : B)
    (Δt : ℝ) (z₀ : F) (n : ℕ) :
    latentRollout v b Δt z₀ (n + 1) = eulerStep v b Δt (latentRollout v b Δt z₀ n) := by
  rw [latentRollout_apply, latentRollout_apply, Function.iterate_succ_apply']

/-- Local latent consistency error `‖z_n + Δt • v(z_n, b) - Ψ(z_n)‖`. -/
@[nolint defsWithUnderscore]
noncomputable def latentConsistencyError {F B : Type*} [NormedAddCommGroup F] [SMul ℝ F]
    (v : F → B → F) (b : B) (Δt : ℝ) (Ψ : F → F) (z : ℕ → F) (n : ℕ) : ℝ :=
  ‖eulerStep v b Δt (z n) - Ψ (z n)‖

/-- Definitional formula for `latentConsistencyError`. -/
theorem latentConsistencyError_def {F B : Type*} [NormedAddCommGroup F] [SMul ℝ F]
    (v : F → B → F) (b : B) (Δt : ℝ) (Ψ : F → F) (z : ℕ → F) :
    latentConsistencyError v b Δt Ψ z = fun n ↦ ‖eulerStep v b Δt (z n) - Ψ (z n)‖ := by rfl

/-- Pointwise formula for `latentConsistencyError`. -/
@[simp]
theorem latentConsistencyError_apply {F B : Type*} [NormedAddCommGroup F] [SMul ℝ F]
    (v : F → B → F) (b : B) (Δt : ℝ) (Ψ : F → F) (z : ℕ → F) (n : ℕ) :
    latentConsistencyError v b Δt Ψ z n = ‖eulerStep v b Δt (z n) - Ψ (z n)‖ := by rfl

/-- Decoded physical-space difference `Dec(ẑ_n) - Dec(z_n)`. -/
@[nolint defsWithUnderscore]
def decodedError {E F : Type*} [Sub E] (Dec : F → E) (zHat z : ℕ → F) (n : ℕ) : E :=
  Dec (zHat n) - Dec (z n)

/-- Definitional formula for `decodedError`. -/
theorem decodedError_def {E F : Type*} [Sub E] (Dec : F → E) (zHat z : ℕ → F) :
    decodedError Dec zHat z = fun n ↦ Dec (zHat n) - Dec (z n) := by rfl

/-- Pointwise formula for `decodedError`. -/
@[simp]
theorem decodedError_apply {E F : Type*} [Sub E] (Dec : F → E) (zHat z : ℕ → F) (n : ℕ) :
    decodedError Dec zHat z n = Dec (zHat n) - Dec (z n) := by rfl

/-- Reconstruction residual norm `‖Dec(z_n) - u_n‖` along a latent trajectory `z`. -/
@[nolint defsWithUnderscore]
noncomputable def reconResidual {E F : Type*} [NormedAddCommGroup E]
    (Dec : F → E) (z : ℕ → F) (u : ℕ → E) (n : ℕ) : ℝ :=
  ‖Dec (z n) - u n‖

/-- Definitional formula for `reconResidual`. -/
theorem reconResidual_def {E F : Type*} [NormedAddCommGroup E]
    (Dec : F → E) (z : ℕ → F) (u : ℕ → E) :
    reconResidual Dec z u = fun n ↦ ‖Dec (z n) - u n‖ := by rfl

/-- Pointwise formula for `reconResidual`. -/
@[simp]
theorem reconResidual_apply {E F : Type*} [NormedAddCommGroup E]
    (Dec : F → E) (z : ℕ → F) (u : ℕ → E) (n : ℕ) :
    reconResidual Dec z u n = ‖Dec (z n) - u n‖ := by rfl

/-- Induced one-step latent flow operator `Ψ = Enc ∘ Φ_step ∘ Dec`. -/
@[nolint defsWithUnderscore]
def inducedLatentFlow {E F : Type*} (Enc : E → F) (ΦStep : E → E) (Dec : F → E) :
    F → F :=
  Enc ∘ ΦStep ∘ Dec

/-- Definitional formula for `inducedLatentFlow`. -/
theorem inducedLatentFlow_def {E F : Type*} (Enc : E → F) (ΦStep : E → E) (Dec : F → E) :
    inducedLatentFlow Enc ΦStep Dec = Enc ∘ ΦStep ∘ Dec := by rfl

/-- Pointwise formula for `inducedLatentFlow`. -/
@[simp]
theorem inducedLatentFlow_apply {E F : Type*} (Enc : E → F) (ΦStep : E → E) (Dec : F → E)
    (z : F) : inducedLatentFlow Enc ΦStep Dec z = Enc (ΦStep (Dec z)) := by rfl

end LatentRollout

/-! ### Fourier Neural Operator Spectral Convolution and Layered Architecture -/

section ModeTruncation

variable (G V : Type*) [AddCommGroup G] [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Frequency-domain mode truncation predicate: `R` vanishes outside the active frequency
mode set `M`. -/
@[nolint defsWithUnderscore]
def IsModeTruncated (M : Set (AddChar G ℂ)) (R : AddChar G ℂ → (V →L[ℂ] V)) : Prop :=
  ∀ χ : AddChar G ℂ, χ ∉ M → R χ = 0

/-- Characterization of `IsModeTruncated`. -/
theorem isModeTruncated_iff (M : Set (AddChar G ℂ)) (R : AddChar G ℂ → (V →L[ℂ] V)) :
    IsModeTruncated G V M R ↔ ∀ χ : AddChar G ℂ, χ ∉ M → R χ = 0 := by rfl

end ModeTruncation

section SpectralLayers

variable (G V : Type*) [AddCommGroup G] [Fintype G] [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Spectral multiplier operator `u ↦ 𝓕⁻¹(χ ↦ R(χ)(𝓕 u(χ)))` on a finite abelian periodic
grid `G` with values in `V`, equipped with the discrete `L²` norm `PiLp 2`. -/
@[nolint defsWithUnderscore]
noncomputable def spectralMultiplier (R : AddChar G ℂ → (V →L[ℂ] V))
    (u : PiLp 2 (fun _ : G ↦ V)) : PiLp 2 (fun _ : G ↦ V) :=
  toLp 2 (AddChar.dftInv fun χ ↦ R χ (AddChar.dft u.ofLp χ))

/-- Definitional formula for `spectralMultiplier`. -/
theorem spectralMultiplier_def (R : AddChar G ℂ → (V →L[ℂ] V))
    (u : PiLp 2 (fun _ : G ↦ V)) :
    spectralMultiplier G V R u =
      toLp 2 (AddChar.dftInv fun χ ↦ R χ (AddChar.dft u.ofLp χ)) := by rfl

/-- Pointwise evaluation formula for `spectralMultiplier`. -/
@[simp]
theorem spectralMultiplier_apply (R : AddChar G ℂ → (V →L[ℂ] V))
    (u : PiLp 2 (fun _ : G ↦ V)) (x : G) :
    spectralMultiplier G V R u x =
      AddChar.dftInv (fun χ ↦ R χ (AddChar.dft u.ofLp χ)) x := by rfl

/-- Fourier integral convolution operator `(K u)(x) = W(u(x)) + 𝓕⁻¹(R(χ)(𝓕 u(χ)))(x)`. -/
@[nolint defsWithUnderscore]
noncomputable def spectralConv (W : V →L[ℂ] V) (R : AddChar G ℂ → (V →L[ℂ] V))
    (u : PiLp 2 (fun _ : G ↦ V)) : PiLp 2 (fun _ : G ↦ V) :=
  toLp 2 fun x ↦ W (u x) + spectralMultiplier G V R u x

/-- Definitional formula for `spectralConv`. -/
theorem spectralConv_def (W : V →L[ℂ] V) (R : AddChar G ℂ → (V →L[ℂ] V))
    (u : PiLp 2 (fun _ : G ↦ V)) :
    spectralConv G V W R u =
      toLp 2 fun x ↦ W (u x) + spectralMultiplier G V R u x := by rfl

/-- Pointwise evaluation formula for `spectralConv`. -/
@[simp]
theorem spectralConv_apply (W : V →L[ℂ] V) (R : AddChar G ℂ → (V →L[ℂ] V))
    (u : PiLp 2 (fun _ : G ↦ V)) (x : G) :
    spectralConv G V W R u x = W (u x) + spectralMultiplier G V R u x := by rfl

/-- A single Fourier Neural Operator layer consisting of a pointwise linear map `W`, a
spectral kernel `R`, a channel-wise local linear bypass `B`, and a nonlinear activation `σ`. -/
@[ext]
structure FourierLayer where
  /-- Pointwise linear operator `W` inside the spectral integral operator. -/
  W : V →L[ℂ] V
  /-- Frequency-indexed spectral kernel `R(χ)`. -/
  R : AddChar G ℂ → (V →L[ℂ] V)
  /-- Channel-wise pointwise linear bypass `B`. -/
  B : V →L[ℂ] V
  /-- Pointwise nonlinear activation function `σ`. -/
  σ : V → V

attribute [nolint defsWithUnderscore]
  FourierLayer.W FourierLayer.R FourierLayer.B FourierLayer.σ

variable {G V}

/-- Action of a single `FourierLayer`: `h ↦ (x ↦ σ (K h x + B (h x)))`. -/
@[nolint defsWithUnderscore]
noncomputable def fourierLayerMap (L : FourierLayer G V)
    (h : PiLp 2 (fun _ : G ↦ V)) : PiLp 2 (fun _ : G ↦ V) :=
  toLp 2 fun x ↦ L.σ (spectralConv G V L.W L.R h x + L.B (h x))

/-- Definitional formula for `fourierLayerMap`. -/
theorem fourierLayerMap_def (L : FourierLayer G V) (h : PiLp 2 (fun _ : G ↦ V)) :
    fourierLayerMap L h =
      toLp 2 fun x ↦ L.σ (spectralConv G V L.W L.R h x + L.B (h x)) := by rfl

/-- Pointwise evaluation formula for `fourierLayerMap`. -/
@[simp]
theorem fourierLayerMap_apply (L : FourierLayer G V) (h : PiLp 2 (fun _ : G ↦ V)) (x : G) :
    fourierLayerMap L h x = L.σ (spectralConv G V L.W L.R h x + L.B (h x)) := by rfl

/-- Stacked `L`-layer FNO encoder or decoder formed by composing a list of `FourierLayer`s. -/
@[nolint defsWithUnderscore]
noncomputable def stackedFourierLayers (layers : List (FourierLayer G V))
    (u : PiLp 2 (fun _ : G ↦ V)) : PiLp 2 (fun _ : G ↦ V) :=
  layers.foldl (fun h L ↦ fourierLayerMap L h) u

/-- Base equation for `stackedFourierLayers` on the empty list. -/
@[simp]
theorem stackedFourierLayers_nil (u : PiLp 2 (fun _ : G ↦ V)) :
    stackedFourierLayers ([] : List (FourierLayer G V)) u = u := by rfl

/-- Inductive step for `stackedFourierLayers` on `L :: layers`. -/
@[simp]
theorem stackedFourierLayers_cons (L : FourierLayer G V) (layers : List (FourierLayer G V))
    (u : PiLp 2 (fun _ : G ↦ V)) :
    stackedFourierLayers (L :: layers) u =
      stackedFourierLayers layers (fourierLayerMap L u) := by rfl

/-- Residual spectral layer of the latent vector field network `g_θ`, formed with spectral
convolution plus pointwise `1×1` convolution and activation `σ`. -/
@[nolint defsWithUnderscore]
noncomputable def residualSpecLayer (conv1x1 : V →L[ℂ] V) (R : AddChar G ℂ → (V →L[ℂ] V))
    (σ : V → V) (h : PiLp 2 (fun _ : G ↦ V)) : PiLp 2 (fun _ : G ↦ V) :=
  fourierLayerMap ⟨0, R, conv1x1, σ⟩ h

/-- Definitional formula for `residualSpecLayer`. -/
theorem residualSpecLayer_def (conv1x1 : V →L[ℂ] V) (R : AddChar G ℂ → (V →L[ℂ] V))
    (σ : V → V) (h : PiLp 2 (fun _ : G ↦ V)) :
    residualSpecLayer conv1x1 R σ h =
      fourierLayerMap ⟨0, R, conv1x1, σ⟩ h := by rfl

/-- Pointwise evaluation formula for `residualSpecLayer`. -/
@[simp]
theorem residualSpecLayer_apply (conv1x1 : V →L[ℂ] V) (R : AddChar G ℂ → (V →L[ℂ] V))
    (σ : V → V) (h : PiLp 2 (fun _ : G ↦ V)) (x : G) :
    residualSpecLayer conv1x1 R σ h x =
      σ (spectralMultiplier G V R h x + conv1x1 (h x)) := by
  simp [residualSpecLayer_def]

end SpectralLayers

/-! ### Central Differences and Training Loss Functionals -/

section Losses

/-- Discrete periodic central difference operator `(u(x + e_j) - u(x - e_j)) / (2 h)` along
coordinate direction `j : Fin d` on a `d`-dimensional periodic grid `Π i, ZMod (N i)`. -/
@[nolint defsWithUnderscore]
noncomputable def centralDiff {d : ℕ} {N : Fin d → ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (j : Fin d) (h : ℝ)
    (u : (∀ i : Fin d, ZMod (N i)) → V) (x : ∀ i : Fin d, ZMod (N i)) : V :=
  (2 * h)⁻¹ • (u (x + Pi.single j 1) - u (x - Pi.single j 1))

/-- Definitional formula for `centralDiff`. -/
theorem centralDiff_def {d : ℕ} {N : Fin d → ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (j : Fin d) (h : ℝ)
    (u : (∀ i : Fin d, ZMod (N i)) → V) :
    centralDiff j h u =
      fun x ↦ (2 * h)⁻¹ • (u (x + Pi.single j 1) - u (x - Pi.single j 1)) := by rfl

/-- Pointwise evaluation formula for `centralDiff`. -/
@[simp]
theorem centralDiff_apply {d : ℕ} {N : Fin d → ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (j : Fin d) (h : ℝ)
    (u : (∀ i : Fin d, ZMod (N i)) → V) (x : ∀ i : Fin d, ZMod (N i)) :
    centralDiff j h u x = (2 * h)⁻¹ • (u (x + Pi.single j 1) - u (x - Pi.single j 1)) := by rfl

/-- Flow-matching velocity-alignment loss `L_flow` averaged over temporal indices `T_idx`
with time step `Δt > 0`. -/
@[nolint defsWithUnderscore]
noncomputable def flowMatchingLoss {F B ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (TIdx : Finset ι) (v : F → B → F) (b : B) (Δt : ℝ) (z zNext : ι → F) : ℝ :=
  (TIdx.card : ℝ)⁻¹ * ∑ t ∈ TIdx, ‖v (z t) b - Δt⁻¹ • (zNext t - z t)‖ ^ 2

/-- Definitional formula for `flowMatchingLoss`. -/
theorem flowMatchingLoss_def {F B ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (TIdx : Finset ι) (v : F → B → F) (b : B) (Δt : ℝ) (z zNext : ι → F) :
    flowMatchingLoss TIdx v b Δt z zNext =
      (TIdx.card : ℝ)⁻¹ * ∑ t ∈ TIdx, ‖v (z t) b - Δt⁻¹ • (zNext t - z t)‖ ^ 2 := by rfl

/-- Nonnegativity of `flowMatchingLoss`. -/
theorem flowMatchingLoss_nonneg {F B ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (TIdx : Finset ι) (v : F → B → F) (b : B) (Δt : ℝ) (z zNext : ι → F) :
    0 ≤ flowMatchingLoss TIdx v b Δt z zNext := by
  rw [flowMatchingLoss_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Autoencoder reconstruction loss `L_rec = ‖u - û‖² + wH1 * ∑_j ‖∇_j u - ∇_j û‖²`
with `L²` field norm and central-difference `H¹` gradient penalty. -/
@[nolint defsWithUnderscore]
noncomputable def reconLoss {d : ℕ} {N : Fin d → ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [∀ i, NeZero (N i)]
    (wH1 hGrid : ℝ) (u uHat : PiLp 2 (fun _ : (∀ i : Fin d, ZMod (N i)) ↦ V)) : ℝ :=
  ‖u - uHat‖ ^ 2 +
    wH1 * ∑ j : Fin d, ‖toLp 2 (centralDiff j hGrid u.ofLp) -
      toLp 2 (centralDiff j hGrid uHat.ofLp)‖ ^ 2

/-- Definitional formula for `reconLoss`. -/
theorem reconLoss_def {d : ℕ} {N : Fin d → ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [∀ i, NeZero (N i)]
    (wH1 hGrid : ℝ) (u uHat : PiLp 2 (fun _ : (∀ i : Fin d, ZMod (N i)) ↦ V)) :
    reconLoss wH1 hGrid u uHat =
      ‖u - uHat‖ ^ 2 +
        wH1 * ∑ j : Fin d, ‖toLp 2 (centralDiff j hGrid u.ofLp) -
          toLp 2 (centralDiff j hGrid uHat.ofLp)‖ ^ 2 := by rfl

/-- Nonnegativity of `reconLoss` when `0 ≤ wH1`. -/
theorem reconLoss_nonneg {d : ℕ} {N : Fin d → ℕ} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [∀ i, NeZero (N i)]
    {wH1 : ℝ} (hw : 0 ≤ wH1) (hGrid : ℝ)
    (u uHat : PiLp 2 (fun _ : (∀ i : Fin d, ZMod (N i)) ↦ V)) :
    0 ≤ reconLoss wH1 hGrid u uHat := by
  rw [reconLoss_def]
  exact add_nonneg (sq_nonneg _)
    (mul_nonneg hw (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Short-horizon rollout loss `L_roll` over `K` latent Euler updates starting from `u 0`,
averaged over sample indices `S`. -/
@[nolint defsWithUnderscore]
noncomputable def rolloutLoss {E F B ι : Type*} [NormedAddCommGroup E] [Add F] [SMul ℝ F]
    (S : Finset ι) (Enc : E → F) (Dec : F → E) (v : F → B → F) (b : ι → B) (Δt : ι → ℝ)
    (K : ℕ) (u : ι → ℕ → E) : ℝ :=
  (S.card : ℝ)⁻¹ * ∑ ω ∈ S, ∑ s ∈ Finset.Icc 1 K,
    ‖u ω s - Dec (latentRollout v (b ω) (Δt ω) (Enc (u ω 0)) s)‖ ^ 2

/-- Definitional formula for `rolloutLoss`. -/
theorem rolloutLoss_def {E F B ι : Type*} [NormedAddCommGroup E] [Add F] [SMul ℝ F]
    (S : Finset ι) (Enc : E → F) (Dec : F → E) (v : F → B → F) (b : ι → B) (Δt : ι → ℝ)
    (K : ℕ) (u : ι → ℕ → E) :
    rolloutLoss S Enc Dec v b Δt K u =
      (S.card : ℝ)⁻¹ * ∑ ω ∈ S, ∑ s ∈ Finset.Icc 1 K,
        ‖u ω s - Dec (latentRollout v (b ω) (Δt ω) (Enc (u ω 0)) s)‖ ^ 2 := by rfl

/-- Nonnegativity of `rolloutLoss`. -/
theorem rolloutLoss_nonneg {E F B ι : Type*} [NormedAddCommGroup E] [Add F] [SMul ℝ F]
    (S : Finset ι) (Enc : E → F) (Dec : F → E) (v : F → B → F) (b : ι → B) (Δt : ι → ℝ)
    (K : ℕ) (u : ι → ℕ → E) :
    0 ≤ rolloutLoss S Enc Dec v b Δt K u := by
  rw [rolloutLoss_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Combined training objective `L = wRec * L_rec + wFlow * L_flow + wRoll * L_roll`. -/
@[nolint defsWithUnderscore]
def totalLoss (wRec wFlow wRoll lRec lFlow lRoll : ℝ) : ℝ :=
  wRec * lRec + wFlow * lFlow + wRoll * lRoll

/-- Definitional formula for `totalLoss`. -/
theorem totalLoss_def (wRec wFlow wRoll lRec lFlow lRoll : ℝ) :
    totalLoss wRec wFlow wRoll lRec lFlow lRoll =
      wRec * lRec + wFlow * lFlow + wRoll * lRoll := by rfl

/-- Nonnegativity of `totalLoss` for nonnegative weights and component losses. -/
theorem totalLoss_nonneg {wRec wFlow wRoll lRec lFlow lRoll : ℝ}
    (h1 : 0 ≤ wRec) (h2 : 0 ≤ wFlow) (h3 : 0 ≤ wRoll)
    (hl1 : 0 ≤ lRec) (hl2 : 0 ≤ lFlow) (hl3 : 0 ≤ lRoll) :
    0 ≤ totalLoss wRec wFlow wRoll lRec lFlow lRoll := by
  rw [totalLoss_def]
  exact add_nonneg (add_nonneg (mul_nonneg h1 hl1) (mul_nonneg h2 hl2)) (mul_nonneg h3 hl3)

/-- Vanishing characterization of `totalLoss` under strictly positive weights and
nonnegative loss terms. -/
theorem totalLoss_eq_zero_iff {wRec wFlow wRoll lRec lFlow lRoll : ℝ}
    (h1 : 0 < wRec) (h2 : 0 < wFlow) (h3 : 0 < wRoll)
    (hl1 : 0 ≤ lRec) (hl2 : 0 ≤ lFlow) (hl3 : 0 ≤ lRoll) :
    totalLoss wRec wFlow wRoll lRec lFlow lRoll = 0 ↔
      lRec = 0 ∧ lFlow = 0 ∧ lRoll = 0 := by
  rw [totalLoss_def]
  have hm1 : 0 ≤ wRec * lRec := mul_nonneg h1.le hl1
  have hm2 : 0 ≤ wFlow * lFlow := mul_nonneg h2.le hl2
  have hm3 : 0 ≤ wRoll * lRoll := mul_nonneg h3.le hl3
  constructor
  · intro hzero
    have h12 : wRec * lRec + wFlow * lFlow = 0 :=
      le_antisymm (by linarith) (add_nonneg hm1 hm2)
    have hr1 : wRec * lRec = 0 := le_antisymm (by linarith) hm1
    have hr2 : wFlow * lFlow = 0 := le_antisymm (by linarith) hm2
    have hr3 : wRoll * lRoll = 0 := le_antisymm (by linarith) hm3
    refine ⟨?_, ?_, ?_⟩
    · exact (mul_eq_zero.mp hr1).resolve_left h1.ne'
    · exact (mul_eq_zero.mp hr2).resolve_left h2.ne'
    · exact (mul_eq_zero.mp hr3).resolve_left h3.ne'
  · rintro ⟨rfl, rfl, rfl⟩
    simp

end Losses

end Papers.arxiv_2605_25413
