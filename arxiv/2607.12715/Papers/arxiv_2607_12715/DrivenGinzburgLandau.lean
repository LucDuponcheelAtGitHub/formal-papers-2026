module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longjing Li, Guanghua Ji, and Zhen Xu,
   "Mass-Conserving Saddle Dynamics via Generalized Inner Product: Theory, Algorithms, and
   Applications", arXiv:2607.12715v1 (2026-07-14), https://arxiv.org/abs/2607.12715v1.
   Original paper copyright (c) 2026 Longjing Li, Guanghua Ji, and Zhen Xu, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
   theorems, and proofs formalized in Lean 4; no endorsement by the original authors is implied.
   See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.NeumannLaplacian2D
public import PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian2D
public import Papers.arxiv_2607_12715.CGiSDDynamics
public import Papers.arxiv_2607_12715.SaddleEquivalence

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Driven Ginzburg–Landau Free Energy, Discretization, and Homogeneous Spectrum

Formalization of Section 3.1 and Section 3.3 of Longjing Li, Guanghua Ji, and Zhen Xu,
*Mass-Conserving Saddle Dynamics via Generalized Inner Product: Theory, Algorithms, and
Applications* (`arXiv:2607.12715v1`, https://arxiv.org/abs/2607.12715v1).

## Main declarations

All declarations live in `namespace Papers.arxiv_2607_12715`:

* Continuum functional (Eq. (20)): `drivenGLPotential`, `drivenGLIntegrand`,
  `drivenGLPotentialDeriv`, `drivenGLPotentialSecondDeriv`, `hasDerivAt_drivenGLPotential`,
  `deriv_drivenGLPotential`, `secondDeriv_drivenGLPotential`, `homogeneousCriticalVal`,
  `deriv_drivenGLPotential_homogeneousCriticalVal`,
  `secondDeriv_drivenGLPotential_homogeneousCriticalVal`.
* 2D Neumann and periodic operators: `neumann2DUniformWeights`, `neumann2DDiffOp`,
  `isMassConservingOperator_neumann2DDiffOp`, `neumann2DTrapWeights`,
  `not_wInner_symm_neumann2DDiffOp_trapWeights`, `periodic2DUniformWeights`, `periodic2DDiffOp`,
  `isMassConservingOperator_periodic2DDiffOp`.
* Discrete energy, gradient (`cas-sc-template.tex:664`), and Hessian
  (`cas-sc-template.tex:667`): `drivenGLEnergy`, `drivenGLEnergyFDeriv`,
  `drivenGLEnergySndFDeriv`, `hasFDerivAt_drivenGLEnergy`, `wGrad_drivenGLEnergy_apply`,
  `wGrad_drivenGLEnergy_ones_apply`, `sndFDeriv_drivenGLEnergy`.
* `H⁻¹`-SD (Eq. (24)) and semi-implicit scheme (Eq. (25)): `h1SdUField`,
  `h1SdVField`, `h1SdField`, `h1SdField_eq_cgisdField`, `semiImplicitLHS`,
  `posDef_semiImplicitLHS_neumann`, `posDef_semiImplicitLHS_periodic`,
  `bijective_mulVecLin_semiImplicitLHS_neumann`, `bijective_mulVecLin_semiImplicitLHS_periodic`,
  `semiImplicitRHSU`, `semiImplicitRHSV`, `semiImplicit_fixedPoint_iff_h1SdField_eq_zero`.
* Homogeneous critical point & spectrum (Section 3.3, `cas-sc-template.tex:776,780`):
  `wGrad_drivenGLEnergy_const_eq_zero`, `aGrad_drivenGLEnergy_const_eq_zero`,
  `drivenGLConstHessMatrix`, `neumann2DConstEig`, `neumann2DEig_drivenGL_const`,
  `periodic2DConstEig`, `periodic2DCosMode`, `periodic2DEig_drivenGL_const`,
  `continuumNeumannEig`, `continuumPeriodicEig`, `continuumPeriodicEig_index_zero_witness`,
  `continuumPeriodicEig_index_four_witness`.
-/

public section

noncomputable section

open Filter Set
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2607_12715

/-! ### 1. Continuum Driven Ginzburg–Landau Potential and Homogeneous Critical Point -/

section ContinuumPotential

/-- Local double-well plus driving potential `(1/4) L² (φ² - 1)² - (1/4) λ L² (3 φ - φ³)`. -/
def drivenGLPotential (L lam φ : ℝ) : ℝ :=
  (1 / 4 : ℝ) * L ^ 2 * (φ ^ 2 - 1) ^ 2 - (1 / 4 : ℝ) * lam * L ^ 2 * (3 * φ - φ ^ 3)

/-- Energy density `(ε² / 2) |∇φ|² + drivenGLPotential L lam φ` of Eq. (20). -/
def drivenGLIntegrand (ε L lam gSq φ : ℝ) : ℝ :=
  (ε ^ 2 / 2) * gSq + drivenGLPotential L lam φ

/-- First derivative of `drivenGLPotential L lam` with respect to `φ`. -/
def drivenGLPotentialDeriv (L lam φ : ℝ) : ℝ :=
  L ^ 2 * (φ ^ 3 - φ) - (3 / 4 : ℝ) * lam * L ^ 2 * (1 - φ ^ 2)

/-- Second derivative of `drivenGLPotential L lam` with respect to `φ`. -/
def drivenGLPotentialSecondDeriv (L lam φ : ℝ) : ℝ :=
  L ^ 2 * ((3 / 2 : ℝ) * lam * φ - 1 + 3 * φ ^ 2)

/-- Exact `HasDerivAt` formula for `drivenGLPotential L lam`. -/
theorem hasDerivAt_drivenGLPotential (L lam φ : ℝ) :
    HasDerivAt (drivenGLPotential L lam) (drivenGLPotentialDeriv L lam φ) φ := by
  have h1 := ((((hasDerivAt_id φ).pow 2).sub_const 1).pow 2).const_mul ((1 / 4 : ℝ) * L ^ 2)
  have h2 := (((hasDerivAt_id φ).const_mul 3).sub ((hasDerivAt_id φ).pow 3)).const_mul
    ((1 / 4 : ℝ) * lam * L ^ 2)
  refine (h1.sub h2).congr_deriv ?_
  dsimp only [drivenGLPotentialDeriv, id_eq]; norm_num; ring

/-- Derivative of `drivenGLPotential L lam` with respect to `φ`. -/
theorem deriv_drivenGLPotential (L lam φ : ℝ) :
    deriv (drivenGLPotential L lam) φ =
      L ^ 2 * (φ ^ 3 - φ) - (3 / 4 : ℝ) * lam * L ^ 2 * (1 - φ ^ 2) :=
  (hasDerivAt_drivenGLPotential L lam φ).deriv

/-- Exact `HasDerivAt` formula for `drivenGLPotentialDeriv L lam`. -/
theorem hasDerivAt_drivenGLPotentialDeriv (L lam φ : ℝ) :
    HasDerivAt (drivenGLPotentialDeriv L lam) (drivenGLPotentialSecondDeriv L lam φ) φ := by
  have h1 := (((hasDerivAt_id φ).pow 3).sub (hasDerivAt_id φ)).const_mul (L ^ 2)
  have h2 := (((hasDerivAt_id φ).pow 2).const_sub 1).const_mul ((3 / 4 : ℝ) * lam * L ^ 2)
  refine (h1.sub h2).congr_deriv ?_
  dsimp only [drivenGLPotentialSecondDeriv, id_eq]; norm_num; ring

/-- Second derivative of `drivenGLPotential L lam` with respect to `φ`. -/
theorem secondDeriv_drivenGLPotential (L lam φ : ℝ) :
    deriv (deriv (drivenGLPotential L lam)) φ =
      L ^ 2 * ((3 / 2 : ℝ) * lam * φ - 1 + 3 * φ ^ 2) := by
  have hfn : deriv (drivenGLPotential L lam) = drivenGLPotentialDeriv L lam :=
    funext fun x ↦ (hasDerivAt_drivenGLPotential L lam x).deriv
  rw [hfn]; exact (hasDerivAt_drivenGLPotentialDeriv L lam φ).deriv

/-- Homogeneous critical point value `φ₀ = -(3/4) λ` of Section 3.3. -/
def homogeneousCriticalVal (lam : ℝ) : ℝ := -(3 / 4 : ℝ) * lam

/-- The potential derivative vanishes at `φ₀ = -(3/4) λ`. -/
theorem deriv_drivenGLPotential_homogeneousCriticalVal (L lam : ℝ) :
    deriv (drivenGLPotential L lam) (homogeneousCriticalVal lam) = 0 := by
  rw [deriv_drivenGLPotential, homogeneousCriticalVal]; ring

/-- Second derivative of `drivenGLPotential` at `φ₀ = -(3/4) λ` equals `L² ((9/16) λ² - 1)`. -/
theorem secondDeriv_drivenGLPotential_homogeneousCriticalVal (L lam : ℝ) :
    deriv (deriv (drivenGLPotential L lam)) (homogeneousCriticalVal lam) =
      L ^ 2 * ((9 / 16 : ℝ) * lam ^ 2 - 1) := by
  rw [secondDeriv_drivenGLPotential, homogeneousCriticalVal]; ring

end ContinuumPotential

/-! ### 2. 2D Neumann and Periodic Discrete Operators and Section 3.1 Symmetry Witness -/

section DiscreteOperators2D

private theorem isMassConserving_toEuclideanCLM_of_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : ℝ} (hc : 0 < c) {M : Matrix ι ι ℝ} (hSymm : M.IsSymm) (hPSD : M.PosSemidef)
    (hKer : ∀ v : ι → ℝ, M *ᵥ v = 0 ↔ ∃ α : ℝ, v = Function.const ι α) :
    IsMassConservingOperator (fun _ : ι ↦ c) (Matrix.toEuclideanCLM (𝕜 := ℝ) M) := by
  have hdot : ∀ x y : EuclideanSpace ℝ ι,
      wInner (fun _ : ι ↦ c) x (Matrix.toEuclideanCLM (𝕜 := ℝ) M y) =
        c * (x.ofLp ⬝ᵥ (M *ᵥ y.ofLp)) := fun x y ↦ by
    rw [wInner_def, dotProduct, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    change _ = c * (x.ofLp i * (Matrix.toEuclideanCLM (𝕜 := ℝ) M y).ofLp i)
    rw [Matrix.ofLp_toEuclideanCLM]; ring
  exact
    { symm := fun u v ↦ by
        rw [wInner_comm, hdot v u, hdot u v, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          hSymm.eq, dotProduct_comm]
      posSemidef := fun u ↦ by
        rw [hdot]; exact mul_nonneg hc.le (hPSD.dotProduct_mulVec_nonneg u.ofLp)
      ker_eq_span_ones := by
        ext u; rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_span_singleton]
        constructor
        · intro hu
          have hmul : M *ᵥ u.ofLp = 0 := by
            have h := congrArg WithLp.ofLp hu; rwa [Matrix.ofLp_toEuclideanCLM] at h
          obtain ⟨α, hα⟩ := (hKer u.ofLp).mp hmul; refine ⟨α, ?_⟩
          ext i; rw [PiLp.smul_apply, smul_eq_mul, onesVec_apply, mul_one]
          exact (congrFun hα i).symm
        · rintro ⟨α, rfl⟩
          have hu : (α • (onesVec : EuclideanSpace ℝ ι)).ofLp = Function.const ι α := by
            ext i; simp [onesVec_apply]
          have hmul : M *ᵥ (α • (onesVec : EuclideanSpace ℝ ι)).ofLp = 0 := (hKer _).mpr ⟨α, hu⟩
          ext i; change (Matrix.toEuclideanCLM (𝕜 := ℝ) M (α • onesVec)).ofLp i = 0
          rw [Matrix.ofLp_toEuclideanCLM, hmul, Pi.zero_apply] }

private lemma uniform_sq_sum_eq_one {α : Type*} [Fintype α] {N : ℕ}
    (hcard : Fintype.card α = N * N) (hN : 0 < N) :
    ∑ _ : α, (1 / ((N : ℝ) ^ 2)) = 1 := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_mul]; field_simp

/-- Normalized uniform weights `1 / N²` on `Fin N × Fin N`. -/
def neumann2DUniformWeights (N : ℕ) : Fin N × Fin N → ℝ := fun _ ↦ 1 / ((N : ℝ) ^ 2)

@[simp, grind =] theorem neumann2DUniformWeights_apply (N : ℕ) (p : Fin N × Fin N) :
    neumann2DUniformWeights N p = 1 / ((N : ℝ) ^ 2) := by rfl

theorem neumann2DUniformWeights_pos {N : ℕ} (hN : 0 < N) (p : Fin N × Fin N) :
    0 < neumann2DUniformWeights N p := by rw [neumann2DUniformWeights_apply]; positivity

theorem neumann2DUniformWeights_sum {N : ℕ} (hN : 0 < N) :
    ∑ p : Fin N × Fin N, neumann2DUniformWeights N p = 1 :=
  uniform_sq_sum_eq_one (by simp) hN

/-- Discrete negated 2D Neumann Laplacian `-Δ_h` on `EuclideanSpace ℝ (Fin N × Fin N)`. -/
def neumann2DDiffOp (N : ℕ) :
    EuclideanSpace ℝ (Fin N × Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N × Fin N) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.neumannLaplacian2D N)

@[simp, grind =] theorem neumann2DDiffOp_apply (N : ℕ) (u : EuclideanSpace ℝ (Fin N × Fin N))
    (p : Fin N × Fin N) : neumann2DDiffOp N u p = (Matrix.neumannLaplacian2D N *ᵥ u.ofLp) p := by
  change (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.neumannLaplacian2D N) u).ofLp p = _
  rw [Matrix.ofLp_toEuclideanCLM]

/-- `neumann2DDiffOp N` is an admissible mass-conserving operator for `neumann2DUniformWeights N`
whenever `2 ≤ N`. -/
theorem isMassConservingOperator_neumann2DDiffOp {N : ℕ} (hN : 2 ≤ N) :
    IsMassConservingOperator (neumann2DUniformWeights N) (neumann2DDiffOp N) :=
  isMassConserving_toEuclideanCLM_of_const
    (neumann2DUniformWeights_pos (by omega) (⟨0, by omega⟩, ⟨0, by omega⟩))
    (Matrix.isSymm_neumannLaplacian2D N) (Matrix.posSemidef_neumannLaplacian2D N) fun v ↦ by
      rw [Matrix.neumannLaplacian2D_mulVec_eq_zero_iff]
      exact ⟨fun h ↦ ⟨v (⟨0, by omega⟩, ⟨0, by omega⟩), funext fun p ↦ h p _⟩,
        fun ⟨α, hα⟩ p q ↦ by simp [hα]⟩

/-- 2D trapezoidal weights on `Fin N × Fin N` (`1/4` corners, `1/2` edges, `1` interior). -/
def neumann2DTrapWeights (N : ℕ) (p : Fin N × Fin N) : ℝ :=
  (if p.1.1 = 0 ∨ p.1.1 + 1 = N then (1 / 2 : ℝ) else 1) *
    (if p.2.1 = 0 ∨ p.2.1 + 1 = N then (1 / 2 : ℝ) else 1)

@[simp, grind =] theorem neumann2DTrapWeights_apply (N : ℕ) (p : Fin N × Fin N) :
    neumann2DTrapWeights N p =
      (if p.1.1 = 0 ∨ p.1.1 + 1 = N then (1 / 2 : ℝ) else 1) *
        (if p.2.1 = 0 ∨ p.2.1 + 1 = N then (1 / 2 : ℝ) else 1) := by rfl

private lemma wInner_neumann2DDiffOp_single (N : ℕ) (w : Fin N × Fin N → ℝ)
    (p q : Fin N × Fin N) :
    wInner w (neumann2DDiffOp N (EuclideanSpace.single p 1)) (EuclideanSpace.single q 1) =
      w q * Matrix.neumannLaplacian2D N q p := by
  have hsingle : (EuclideanSpace.single p (1 : ℝ)).ofLp = Pi.single p (1 : ℝ) := by
    ext r; simp [PiLp.single_apply, Pi.single_apply]
  have hA : neumann2DDiffOp N (EuclideanSpace.single p 1) q = Matrix.neumannLaplacian2D N q p := by
    rw [neumann2DDiffOp_apply, hsingle, Matrix.mulVec_single_one, Matrix.col_apply]
  rw [wInner_def]
  have ht : ∀ r : Fin N × Fin N,
      w r * neumann2DDiffOp N (EuclideanSpace.single p 1) r * (EuclideanSpace.single q (1 : ℝ)) r =
        if r = q then w q * Matrix.neumannLaplacian2D N q p else 0 := fun r ↦ by
    by_cases hr : r = q
    · subst hr; simp [hA]
    · simp [hr]
  simp_rw [ht, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **Section 3.1 discrepancy counterexample**: for `3 ≤ N` (e.g. `N = 3, 128`),
`neumann2DDiffOp N` fails `wInner (neumann2DTrapWeights N)`-symmetry and is not
`IsMassConservingOperator (neumann2DTrapWeights N)`. -/
theorem not_wInner_symm_neumann2DDiffOp_trapWeights {N : ℕ} (hN : 3 ≤ N) :
    let u : EuclideanSpace ℝ (Fin N × Fin N) :=
      EuclideanSpace.single (⟨0, by omega⟩, ⟨0, by omega⟩) 1
    let v : EuclideanSpace ℝ (Fin N × Fin N) :=
      EuclideanSpace.single (⟨0, by omega⟩, ⟨1, by omega⟩) 1
    wInner (neumann2DTrapWeights N) (neumann2DDiffOp N u) v ≠
      wInner (neumann2DTrapWeights N) u (neumann2DDiffOp N v) := by
  intro u v
  let p0 : Fin N × Fin N := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let p1 : Fin N × Fin N := (⟨0, by omega⟩, ⟨1, by omega⟩)
  have hw0 : neumann2DTrapWeights N p0 = 1 / 4 := by
    simp only [neumann2DTrapWeights_apply, p0, true_or, ↓reduceIte]; norm_num
  have hw1 : neumann2DTrapWeights N p1 = 1 / 2 := by
    have h1 : ¬ ((1 : ℕ) = 0 ∨ 1 + 1 = N) := by omega
    simp only [neumann2DTrapWeights_apply, p1, true_or, ↓reduceIte, h1]; norm_num
  have hL : wInner (neumann2DTrapWeights N) (neumann2DDiffOp N u) v = -(1 / 2 : ℝ) := by
    rw [wInner_neumann2DDiffOp_single, hw1,
      Matrix.neumannLaplacian2D_apply_eq_neg_one (by simp)]; norm_num
  have hR : wInner (neumann2DTrapWeights N) u (neumann2DDiffOp N v) = -(1 / 4 : ℝ) := by
    rw [wInner_comm, wInner_neumann2DDiffOp_single, hw0,
      Matrix.neumannLaplacian2D_apply_eq_neg_one (by simp)]; norm_num
  rw [hL, hR]; norm_num

theorem not_isMassConservingOperator_neumann2DDiffOp_trapWeights {N : ℕ} (hN : 3 ≤ N) :
    ¬ IsMassConservingOperator (neumann2DTrapWeights N) (neumann2DDiffOp N) := fun hmc ↦
  not_wInner_symm_neumann2DDiffOp_trapWeights hN (hmc.symm _ _)

theorem not_isMassConservingOperator_neumann2DDiffOp_trapWeights_witness :
    ¬ IsMassConservingOperator (neumann2DTrapWeights 3) (neumann2DDiffOp 3) ∧
      ¬ IsMassConservingOperator (neumann2DTrapWeights 128) (neumann2DDiffOp 128) :=
  ⟨not_isMassConservingOperator_neumann2DDiffOp_trapWeights (by decide),
   not_isMassConservingOperator_neumann2DDiffOp_trapWeights (by decide)⟩

/-- Normalized uniform weights `1 / N²` on `ZMod N × ZMod N`. -/
def periodic2DUniformWeights (N : ℕ) : ZMod N × ZMod N → ℝ := fun _ ↦ 1 / ((N : ℝ) ^ 2)

@[simp, grind =] theorem periodic2DUniformWeights_apply (N : ℕ) (p : ZMod N × ZMod N) :
    periodic2DUniformWeights N p = 1 / ((N : ℝ) ^ 2) := by rfl

theorem periodic2DUniformWeights_pos (N : ℕ) [NeZero N] (p : ZMod N × ZMod N) :
    0 < periodic2DUniformWeights N p := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [periodic2DUniformWeights_apply]; positivity

theorem periodic2DUniformWeights_sum (N : ℕ) [NeZero N] :
    ∑ p : ZMod N × ZMod N, periodic2DUniformWeights N p = 1 :=
  uniform_sq_sum_eq_one (by simp) (NeZero.pos N)

/-- Discrete negated 2D periodic Laplacian `-Δ_h` on `EuclideanSpace ℝ (ZMod N × ZMod N)`. -/
def periodic2DDiffOp (N : ℕ) [NeZero N] :
    EuclideanSpace ℝ (ZMod N × ZMod N) →L[ℝ] EuclideanSpace ℝ (ZMod N × ZMod N) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.periodicLaplacian2D N)

@[simp, grind =] theorem periodic2DDiffOp_apply (N : ℕ) [NeZero N]
    (u : EuclideanSpace ℝ (ZMod N × ZMod N)) (p : ZMod N × ZMod N) :
    periodic2DDiffOp N u p = (Matrix.periodicLaplacian2D N *ᵥ u.ofLp) p := by
  change (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.periodicLaplacian2D N) u).ofLp p = _
  rw [Matrix.ofLp_toEuclideanCLM]

/-- `periodic2DDiffOp N` is an admissible mass-conserving operator for
`periodic2DUniformWeights N`. -/
theorem isMassConservingOperator_periodic2DDiffOp (N : ℕ) [NeZero N] :
    IsMassConservingOperator (periodic2DUniformWeights N) (periodic2DDiffOp N) :=
  isMassConserving_toEuclideanCLM_of_const (periodic2DUniformWeights_pos N 0)
    (Matrix.isSymm_periodicLaplacian2D N) (Matrix.posSemidef_periodicLaplacian2D N) fun v ↦ by
      rw [Matrix.periodicLaplacian2D_mulVec_eq_zero_iff]
      exact ⟨fun h ↦ ⟨v 0, funext fun p ↦ h p 0⟩, fun ⟨α, hα⟩ p q ↦ by simp [hα]⟩

end DiscreteOperators2D

/-! ### 3. Discrete Driven Ginzburg–Landau Energy, Gradient, and Hessian (Sec. 3.1) -/

section DiscreteEnergyCalculus

variable {ι : Type*} [Fintype ι]

private lemma sum_mul_single_one [DecidableEq ι] (f : ι → ℝ) (p : ι) :
    ∑ q : ι, f q * (EuclideanSpace.single p (1 : ℝ)) q = f p := by
  have hs : ∀ q : ι, f q * (EuclideanSpace.single p (1 : ℝ)) q = if q = p then f p else 0 :=
    fun q ↦ by by_cases hqp : q = p <;> simp [PiLp.single_apply, hqp]
  simp_rw [hs, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Continuous bilinear form `(u, v) ↦ uᵀ M v` on `EuclideanSpace ℝ ι`. -/
def drivenGLQuadBilin (M : Matrix ι ι ℝ) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  ({ toFun := fun u ↦
       ({ toFun := fun v ↦ u.ofLp ⬝ᵥ (M *ᵥ v.ofLp)
          map_add' := fun v₁ v₂ ↦ by
            change u.ofLp ⬝ᵥ (M *ᵥ (v₁.ofLp + v₂.ofLp)) = _
            rw [Matrix.mulVec_add, dotProduct_add]
          map_smul' := fun c v ↦ by
            change u.ofLp ⬝ᵥ (M *ᵥ (c • v.ofLp)) = _
            rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
              RingHom.id_apply] } :
         EuclideanSpace ℝ ι →ₗ[ℝ] ℝ).toContinuousLinearMap
     map_add' := fun u₁ u₂ ↦ by
       ext1 v; change (u₁.ofLp + u₂.ofLp) ⬝ᵥ (M *ᵥ v.ofLp) = _; rw [add_dotProduct]; rfl
     map_smul' := fun c u ↦ by
       ext1 v; change (c • u.ofLp) ⬝ᵥ (M *ᵥ v.ofLp) = _
       rw [smul_dotProduct, smul_eq_mul]; rfl } :
    EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ).toContinuousLinearMap

/-- Continuous coordinate evaluation functional `u ↦ u p` on `EuclideanSpace ℝ ι`. -/
def drivenGLCoordCLM (p : ι) : EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  ({ toFun := fun u ↦ u p, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
    EuclideanSpace ℝ ι →ₗ[ℝ] ℝ).toContinuousLinearMap

/-- Discrete driven Ginzburg–Landau free energy
`F(u) = (ε² / 2) uᵀ M u + ∑ p, drivenGLPotential L lam (u p)` where `M = -Δ_h`. -/
def drivenGLEnergy (M : Matrix ι ι ℝ) (ε L lam : ℝ) (u : EuclideanSpace ℝ ι) : ℝ :=
  (ε ^ 2 / 2) * (u.ofLp ⬝ᵥ (M *ᵥ u.ofLp)) + ∑ p : ι, drivenGLPotential L lam (u p)

/-- First Fréchet derivative linear functional of `drivenGLEnergy M ε L lam` at `u`. -/
def drivenGLEnergyFDeriv (M : Matrix ι ι ℝ) (ε L lam : ℝ) (u : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  ((ε ^ 2) • drivenGLQuadBilin M) u +
    ∑ p : ι, (drivenGLPotentialDeriv L lam (u p)) • drivenGLCoordCLM p

@[simp, grind =] theorem drivenGLEnergyFDeriv_apply (M : Matrix ι ι ℝ) (ε L lam : ℝ)
    (u ψ : EuclideanSpace ℝ ι) :
    drivenGLEnergyFDeriv M ε L lam u ψ =
      ε ^ 2 * (u.ofLp ⬝ᵥ (M *ᵥ ψ.ofLp)) +
        ∑ p : ι, drivenGLPotentialDeriv L lam (u p) * ψ p := by
  simp only [drivenGLEnergyFDeriv, add_apply, smul_apply, sum_apply, smul_eq_mul]; rfl

/-- Second Fréchet derivative bilinear map of `drivenGLEnergy M ε L lam` at `u`. -/
def drivenGLEnergySndFDeriv (M : Matrix ι ι ℝ) (ε L lam : ℝ) (u : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  (ε ^ 2) • drivenGLQuadBilin M +
    ∑ p : ι, (drivenGLPotentialSecondDeriv L lam (u p)) •
      ((drivenGLCoordCLM p).smulRight (drivenGLCoordCLM p))

@[simp, grind =] theorem drivenGLEnergySndFDeriv_apply (M : Matrix ι ι ℝ) (ε L lam : ℝ)
    (u ψ₁ ψ₂ : EuclideanSpace ℝ ι) :
    drivenGLEnergySndFDeriv M ε L lam u ψ₁ ψ₂ =
      ε ^ 2 * (ψ₁.ofLp ⬝ᵥ (M *ᵥ ψ₂.ofLp)) +
        ∑ p : ι, drivenGLPotentialSecondDeriv L lam (u p) * ψ₁ p * ψ₂ p := by
  simp only [drivenGLEnergySndFDeriv, add_apply, smul_apply, sum_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, mul_assoc]; rfl

/-- Exact Fréchet derivative of `drivenGLEnergy M ε L lam` for symmetric `M`. -/
theorem hasFDerivAt_drivenGLEnergy {M : Matrix ι ι ℝ} (hSymm : M.IsSymm) (ε L lam : ℝ)
    (u : EuclideanSpace ℝ ι) :
    HasFDerivAt (drivenGLEnergy M ε L lam) (drivenGLEnergyFDeriv M ε L lam u) u := by
  have hquad :=
    ((drivenGLQuadBilin M).hasFDerivAt.clm_apply (hasFDerivAt_id u)).const_mul (ε ^ 2 / 2)
  have hpot := HasFDerivAt.sum (u := Finset.univ) fun (p : ι) _ ↦
    (hasDerivAt_drivenGLPotential L lam (u p)).comp_hasFDerivAt u (drivenGLCoordCLM p).hasFDerivAt
  refine ((hquad.add hpot).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).congr_fderiv ?_
  · simp only [drivenGLEnergy, drivenGLQuadBilin, Pi.add_apply, Finset.sum_apply,
      Function.comp_apply, id_eq]; rfl
  · ext1 ψ
    rw [add_apply, smul_apply, sum_apply, drivenGLEnergyFDeriv_apply]
    have hflip : (drivenGLQuadBilin M).flip u ψ = drivenGLQuadBilin M u ψ := by
      change ψ.ofLp ⬝ᵥ (M *ᵥ u.ofLp) = u.ofLp ⬝ᵥ (M *ᵥ ψ.ofLp)
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSymm.eq, dotProduct_comm]
    congr 1
    change (ε ^ 2 / 2) * (drivenGLQuadBilin M u ψ + (drivenGLQuadBilin M).flip u ψ) = _
    rw [hflip]
    change (ε ^ 2 / 2) * (u.ofLp ⬝ᵥ (M *ᵥ ψ.ofLp) + u.ofLp ⬝ᵥ (M *ᵥ ψ.ofLp)) = _
    ring

theorem fderiv_drivenGLEnergy {M : Matrix ι ι ℝ} (hSymm : M.IsSymm) (ε L lam : ℝ)
    (u : EuclideanSpace ℝ ι) :
    fderiv ℝ (drivenGLEnergy M ε L lam) u = drivenGLEnergyFDeriv M ε L lam u :=
  (hasFDerivAt_drivenGLEnergy hSymm ε L lam u).fderiv

/-- Entrywise `w`-weighted gradient of `drivenGLEnergy M ε L lam` (`cas-sc-template.tex:664`). -/
theorem wGrad_drivenGLEnergy_apply [DecidableEq ι] {M : Matrix ι ι ℝ} (hSymm : M.IsSymm)
    (w : ι → ℝ) (ε L lam : ℝ) (u : EuclideanSpace ℝ ι) (p : ι) :
    wGrad w (drivenGLEnergy M ε L lam) u p =
      (ε ^ 2 * (M *ᵥ u.ofLp) p + L ^ 2 * (u p ^ 3 - u p) -
        (3 / 4 : ℝ) * L ^ 2 * lam * (1 - u p ^ 2)) / w p := by
  rw [wGrad_apply, fderiv_drivenGLEnergy hSymm, drivenGLEnergyFDeriv_apply,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSymm.eq, dotProduct,
    sum_mul_single_one (M *ᵥ u.ofLp) p,
    sum_mul_single_one (fun q ↦ drivenGLPotentialDeriv L lam (u q)) p,
    drivenGLPotentialDeriv]; ring

/-- With unit weights `fun _ ↦ 1`, `wGrad` of `drivenGLEnergy` matches
`cas-sc-template.tex:664` verbatim. -/
theorem wGrad_drivenGLEnergy_ones_apply [DecidableEq ι] {M : Matrix ι ι ℝ} (hSymm : M.IsSymm)
    (ε L lam : ℝ) (u : EuclideanSpace ℝ ι) (p : ι) :
    wGrad (fun _ ↦ (1 : ℝ)) (drivenGLEnergy M ε L lam) u p =
      ε ^ 2 * (M *ᵥ u.ofLp) p + L ^ 2 * (u p ^ 3 - u p) -
        (3 / 4 : ℝ) * L ^ 2 * lam * (1 - u p ^ 2) := by
  rw [wGrad_drivenGLEnergy_apply hSymm, div_one]

/-- Exact Fréchet derivative of `drivenGLEnergyFDeriv M ε L lam`. -/
theorem hasFDerivAt_drivenGLEnergyFDeriv (M : Matrix ι ι ℝ) (ε L lam : ℝ)
    (u : EuclideanSpace ℝ ι) :
    HasFDerivAt (drivenGLEnergyFDeriv M ε L lam) (drivenGLEnergySndFDeriv M ε L lam u) u := by
  have hlin := ContinuousLinearMap.hasFDerivAt ((ε ^ 2) • drivenGLQuadBilin M) (x := u)
  have hsum := HasFDerivAt.sum (u := Finset.univ) fun (p : ι) _ ↦
    ((hasDerivAt_drivenGLPotentialDeriv L lam (u p)).comp_hasFDerivAt u
      (drivenGLCoordCLM p).hasFDerivAt).smul_const (drivenGLCoordCLM p)
  refine ((hlin.add hsum).congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).congr_fderiv ?_
  · simp only [drivenGLEnergyFDeriv, Pi.add_apply, Finset.sum_apply, Function.comp_apply]; rfl
  · ext1 ψ₁; ext1 ψ₂
    simp only [add_apply, sum_apply, drivenGLEnergySndFDeriv_apply, smul_apply, smul_eq_mul]; rfl

/-- Exact second Fréchet derivative of `drivenGLEnergy` (`cas-sc-template.tex:667`). -/
theorem sndFDeriv_drivenGLEnergy {M : Matrix ι ι ℝ} (hSymm : M.IsSymm) (ε L lam : ℝ)
    (u ψ₁ ψ₂ : EuclideanSpace ℝ ι) :
    fderiv ℝ (fderiv ℝ (drivenGLEnergy M ε L lam)) u ψ₁ ψ₂ =
      ε ^ 2 * (ψ₁.ofLp ⬝ᵥ (M *ᵥ ψ₂.ofLp)) +
        L ^ 2 * ∑ p : ι, ((3 / 2 : ℝ) * lam * u p - 1 + 3 * u p ^ 2) * ψ₁ p * ψ₂ p := by
  have hfn : fderiv ℝ (drivenGLEnergy M ε L lam) = drivenGLEnergyFDeriv M ε L lam :=
    funext fun x ↦ fderiv_drivenGLEnergy hSymm ε L lam x
  rw [hfn, (hasFDerivAt_drivenGLEnergyFDeriv M ε L lam u).fderiv, drivenGLEnergySndFDeriv_apply,
    Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [drivenGLPotentialSecondDeriv]; ring

end DiscreteEnergyCalculus

/-! ### 4. `H⁻¹`-SD Vector Field (Eq. (24)) and Semi-Implicit Scheme (Eq. (25)) -/

section H1SaddleDynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `u`-component of the `H⁻¹`-SD vector field (Eq. (24)) written via `lap = -negLap`. -/
def h1SdUField (w : ι → ℝ) (negLap : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w negLap)
    (F : EuclideanSpace ℝ ι → ℝ) {k : ℕ} (u : EuclideanSpace ℝ ι)
    (v : Fin k → EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  let lap := -negLap
  let lapInvExt := -zeroMeanInvExt w negLap hw_pos hw_sum hA
  lap (wGrad w F u) + (2 : ℝ) • ∑ i, wInner w (v i) (lapInvExt (lap (wGrad w F u))) • v i

/-- The `v`-component of the `H⁻¹`-SD vector field (Eq. (24)) written via `lap = -negLap`. -/
def h1SdVField (w : ι → ℝ) (negLap : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (F : EuclideanSpace ℝ ι → ℝ) {k : ℕ} (u : EuclideanSpace ℝ ι)
    (v : Fin k → EuclideanSpace ℝ ι) (i : Fin k) : EuclideanSpace ℝ ι :=
  let lap := -negLap
  let hessV := wHessian w F u (massProj w (v i))
  lap hessV + wInner w (v i) (massProj w hessV) • v i +
    (2 : ℝ) • ∑ j ∈ Finset.Iio i, wInner w (v j) (massProj w hessV) • v j

/-- Full `H⁻¹`-SD vector field (Eq. (24)). -/
def h1SdField (w : ι → ℝ) (negLap : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w negLap)
    (F : EuclideanSpace ℝ ι → ℝ) (k : ℕ) :
    EuclideanSpace ℝ ι × (Fin k → EuclideanSpace ℝ ι) →
      EuclideanSpace ℝ ι × (Fin k → EuclideanSpace ℝ ι) :=
  fun p ↦ (h1SdUField w negLap hw_pos hw_sum hA F p.1 p.2, h1SdVField w negLap F p.1 p.2)

/-- Equivalence of `h1SdField` (Eq. (24)) and `cgisdField` with `A = -Δ_h`. -/
theorem h1SdField_eq_cgisdField (w : ι → ℝ)
    (negLap : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w negLap)
    (F : EuclideanSpace ℝ ι → ℝ) (k : ℕ) :
    h1SdField w negLap hw_pos hw_sum hA F k = cgisdField w negLap hw_pos hw_sum hA F k := by
  funext ⟨u, v⟩; refine Prod.ext ?_ (funext fun i ↦ ?_)
  · simp only [h1SdField, h1SdUField, cgisdField_apply, cgisdUField_apply, aGrad_apply,
      neg_apply, map_neg, neg_neg, aInner_def]; abel
  · have hpair : ∀ (r : Fin k) (z : EuclideanSpace ℝ ι),
        wInner w (v r) (massProj w z) =
          aInner w negLap hw_pos hw_sum hA (v r) (negLap z) := fun r z ↦ by
      have hz : zeroMeanInvExt w negLap hw_pos hw_sum hA (negLap z) = massProj w z :=
        congrArg (fun T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι ↦ T z)
          (zeroMeanInvExt_comp_left w negLap hw_pos hw_sum hA)
      rw [aInner_def, hz]
    simp only [h1SdField, h1SdVField, cgisdField_apply, cgisdVField_apply, cgisdVecProj_apply,
      aHessian_apply, neg_apply, hpair]; abel

/-- Semi-implicit linear operator `I + (ε² δt) M²` from Eq. (25) (`cas-sc-template.tex:728`). -/
def semiImplicitLHS (M : Matrix ι ι ℝ) (ε dt : ℝ) : Matrix ι ι ℝ :=
  1 + (ε ^ 2 * dt) • (M ^ 2)

theorem posDef_semiImplicitLHS_of_isSymm {M : Matrix ι ι ℝ} (hSymm : M.IsSymm) (ε : ℝ)
    {dt : ℝ} (hdt : 0 ≤ dt) : (semiImplicitLHS M ε dt).PosDef := by
  have hsq : (M ^ 2).PosSemidef := by
    rw [sq]; nth_rw 1 [← hSymm.eq]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self M
  exact Matrix.PosDef.one.add_posSemidef (hsq.smul (mul_nonneg (sq_nonneg ε) hdt))

theorem posDef_semiImplicitLHS_neumann (N : ℕ) (ε : ℝ) {dt : ℝ} (hdt : 0 ≤ dt) :
    (semiImplicitLHS (Matrix.neumannLaplacian2D N) ε dt).PosDef :=
  posDef_semiImplicitLHS_of_isSymm (Matrix.isSymm_neumannLaplacian2D N) ε hdt

theorem posDef_semiImplicitLHS_periodic (N : ℕ) [NeZero N] (ε : ℝ) {dt : ℝ} (hdt : 0 ≤ dt) :
    (semiImplicitLHS (Matrix.periodicLaplacian2D N) ε dt).PosDef :=
  posDef_semiImplicitLHS_of_isSymm (Matrix.isSymm_periodicLaplacian2D N) ε hdt

theorem bijective_mulVecLin_semiImplicitLHS_of_posDef {M : Matrix ι ι ℝ} {ε dt : ℝ}
    (hPD : (semiImplicitLHS M ε dt).PosDef) :
    Function.Bijective (semiImplicitLHS M ε dt).mulVecLin := by
  have hinj := Matrix.mulVec_injective_of_isUnit hPD.isUnit
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

theorem bijective_mulVecLin_semiImplicitLHS_neumann (N : ℕ) (ε : ℝ) {dt : ℝ} (hdt : 0 ≤ dt) :
    Function.Bijective (semiImplicitLHS (Matrix.neumannLaplacian2D N) ε dt).mulVecLin :=
  bijective_mulVecLin_semiImplicitLHS_of_posDef (posDef_semiImplicitLHS_neumann N ε hdt)

theorem bijective_mulVecLin_semiImplicitLHS_periodic (N : ℕ) [NeZero N] (ε : ℝ) {dt : ℝ}
    (hdt : 0 ≤ dt) :
    Function.Bijective (semiImplicitLHS (Matrix.periodicLaplacian2D N) ε dt).mulVecLin :=
  bijective_mulVecLin_semiImplicitLHS_of_posDef (posDef_semiImplicitLHS_periodic N ε hdt)

/-- Auxiliary operator `V₁(x) = 2 ∑ i, ⟨v_i, (-Δ_h)⁻¹ x⟩_w v_i` (`cas-sc-template.tex:727`). -/
def semiImplicitV1 (w : ι → ℝ) (negLap : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w negLap)
    {k : ℕ} (v : Fin k → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  (2 : ℝ) • ∑ i, wInner w (v i) (zeroMeanInvExt w negLap hw_pos hw_sum hA x) • v i

/-- Auxiliary operator `V₂^i(x)` (`cas-sc-template.tex:727`). -/
def semiImplicitV2 (w : ι → ℝ) (negLap : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w negLap)
    {k : ℕ} (v : Fin k → EuclideanSpace ℝ ι) (i : Fin k) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  wInner w (v i) (zeroMeanInvExt w negLap hw_pos hw_sum hA x) • v i +
    (2 : ℝ) • ∑ j ∈ Finset.Iio i, wInner w (v j) (zeroMeanInvExt w negLap hw_pos hw_sum hA x) • v j

/-- Nonlinear reaction vector `L² (u³ - u) - (3/4) L² λ (1 - u²)`
(`cas-sc-template.tex:664,727`). -/
def drivenGLReactionVec (L lam : ℝ) (u : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun p ↦ drivenGLPotentialDeriv L lam (u p)

/-- Nonlinear Hessian multiplication `L² ((3/2) λ u - 1 + 3 u²) ψ`
(`cas-sc-template.tex:667,727`). -/
def drivenGLHessMulVec (L lam : ℝ) (u ψ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun p ↦ drivenGLPotentialSecondDeriv L lam (u p) * ψ p

/-- Semi-implicit right-hand side `N₁(u, v)` from Eq. (25) (`cas-sc-template.tex:727`). -/
def semiImplicitRHSU (w : ι → ℝ) (negLap : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w negLap)
    (c ε L lam : ℝ) {k : ℕ} (u : EuclideanSpace ℝ ι) (v : Fin k → EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  let lap := -negLap
  let V1 := semiImplicitV1 w negLap hw_pos hw_sum hA v
  (ε ^ 2 * c) • V1 (negLap (negLap u)) +
    c • (lap (drivenGLReactionVec L lam u) - V1 (lap (drivenGLReactionVec L lam u)))

/-- Semi-implicit right-hand side `N₂(u, v, i)` from Eq. (25) (`cas-sc-template.tex:727`). -/
def semiImplicitRHSV (w : ι → ℝ) (negLap : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1) (hA : IsMassConservingOperator w negLap)
    (c ε L lam : ℝ) {k : ℕ} (u : EuclideanSpace ℝ ι) (v : Fin k → EuclideanSpace ℝ ι)
    (i : Fin k) : EuclideanSpace ℝ ι :=
  let lap := -negLap
  let V2 := semiImplicitV2 w negLap hw_pos hw_sum hA v i
  (ε ^ 2 * c) • V2 (negLap (negLap (v i))) +
    c • (lap (drivenGLHessMulVec L lam u (v i)) - V2 (lap (drivenGLHessMulVec L lam u (v i))))

/-- **Fixed-point consistency of Eq. (25)**: for `dt ≠ 0`, uniform normalized weights
`w = fun _ ↦ 1 / c` (`0 < c`), and zero-mean `v_i`, `(u, v)` is a fixed point of the
semi-implicit scheme iff `h1SdField ... (u, v) = 0`. -/
theorem semiImplicit_fixedPoint_iff_h1SdField_eq_zero {M : Matrix ι ι ℝ} (hSymm : M.IsSymm)
    {c : ℝ} (hc : 0 < c) {w : ι → ℝ} (hw : w = fun _ ↦ 1 / c)
    (hw_pos : ∀ i, 0 < w i) (hw_sum : ∑ i, w i = 1)
    (hA : IsMassConservingOperator w (Matrix.toEuclideanCLM (𝕜 := ℝ) M))
    (ε L lam : ℝ) {dt : ℝ} (hdt : dt ≠ 0) (k : ℕ)
    (u : EuclideanSpace ℝ ι) (v : Fin k → EuclideanSpace ℝ ι)
    (hv : ∀ i, v i ∈ zeroMeanSubspace w) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (semiImplicitLHS M (ε * Real.sqrt c) dt) u =
        u + dt • semiImplicitRHSU w (Matrix.toEuclideanCLM (𝕜 := ℝ) M) hw_pos hw_sum hA
          c ε L lam u v ∧
      ∀ i, Matrix.toEuclideanCLM (𝕜 := ℝ) (semiImplicitLHS M (ε * Real.sqrt c) dt) (v i) =
        v i + dt • semiImplicitRHSV w (Matrix.toEuclideanCLM (𝕜 := ℝ) M) hw_pos hw_sum hA
          c ε L lam u v i) ↔
      h1SdField w (Matrix.toEuclideanCLM (𝕜 := ℝ) M) hw_pos hw_sum hA
        (drivenGLEnergy M ε L lam) k (u, v) = 0 := by
  let negLap := Matrix.toEuclideanCLM (𝕜 := ℝ) M
  let lhsOp := Matrix.toEuclideanCLM (𝕜 := ℝ) (semiImplicitLHS M (ε * Real.sqrt c) dt)
  have hneg_apply : ∀ x : EuclideanSpace ℝ ι, (negLap x).ofLp = M *ᵥ x.ofLp := fun x ↦ by
    rw [Matrix.ofLp_toEuclideanCLM]
  have hlhs_apply : ∀ x : EuclideanSpace ℝ ι,
      lhsOp x = x + (dt * (ε ^ 2 * c)) • negLap (negLap x) := fun x ↦ by
    ext p; change (semiImplicitLHS M (ε * Real.sqrt c) dt *ᵥ x.ofLp) p = _
    rw [semiImplicitLHS, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      show M ^ 2 = M * M from sq M, ← Matrix.mulVec_mulVec x.ofLp M M, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      mul_pow, Real.sq_sqrt hc.le, hneg_apply, hneg_apply]; ring
  have hwGrad_eq : wGrad w (drivenGLEnergy M ε L lam) u =
      (ε ^ 2 * c) • negLap u + c • drivenGLReactionVec L lam u := by
    ext p
    rw [wGrad_drivenGLEnergy_apply hSymm, hw, one_div, div_inv_eq_mul, PiLp.add_apply,
      PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, hneg_apply]
    dsimp [drivenGLReactionVec, drivenGLPotentialDeriv]; ring
  have hwHess_eq : ∀ i : Fin k,
      wHessian w (drivenGLEnergy M ε L lam) u (massProj w (v i)) =
        (ε ^ 2 * c) • negLap (v i) + c • drivenGLHessMulVec L lam u (v i) := fun i ↦ by
    rw [massProj_apply_of_mem_zeroMeanSubspace (hv i)]
    ext p
    rw [wHessian_apply_apply, sndFDeriv_drivenGLEnergy hSymm, hw, one_div, div_inv_eq_mul,
      PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
      sum_mul_single_one (fun q ↦ ((3 / 2 : ℝ) * lam * u q - 1 + 3 * u q ^ 2) * (v i) q) p,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hSymm.eq, dotProduct,
      sum_mul_single_one (M *ᵥ (v i).ofLp) p, hneg_apply]
    dsimp [drivenGLHessMulVec, drivenGLPotentialSecondDeriv]; ring
  have hV1_lin : ∀ (a b : ℝ) (x y : EuclideanSpace ℝ ι),
      semiImplicitV1 w negLap hw_pos hw_sum hA v (a • x + b • y) =
        a • semiImplicitV1 w negLap hw_pos hw_sum hA v x +
          b • semiImplicitV1 w negLap hw_pos hw_sum hA v y := fun a b x y ↦ by
    simp only [semiImplicitV1, map_add, map_smul, wInner_add_right, wInner_smul_right,
      add_smul, Finset.sum_add_distrib, smul_add, Finset.smul_sum, smul_smul]
    congr 1 <;> exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hV2_lin : ∀ (i : Fin k) (a b : ℝ) (x y : EuclideanSpace ℝ ι),
      semiImplicitV2 w negLap hw_pos hw_sum hA v i (a • x + b • y) =
        a • semiImplicitV2 w negLap hw_pos hw_sum hA v i x +
          b • semiImplicitV2 w negLap hw_pos hw_sum hA v i y := fun i a b x y ↦ by
    simp only [semiImplicitV2, map_add, map_smul, wInner_add_right, wInner_smul_right,
      add_smul, Finset.sum_add_distrib, smul_add, Finset.smul_sum, smul_smul]
    have hs1 : ∑ j ∈ Finset.Iio i,
        (2 * (a * wInner w (v j) (zeroMeanInvExt w negLap hw_pos hw_sum hA x))) • v j =
        ∑ j ∈ Finset.Iio i,
        (a * (2 * wInner w (v j) (zeroMeanInvExt w negLap hw_pos hw_sum hA x))) • v j :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    have hs2 : ∑ j ∈ Finset.Iio i,
        (2 * (b * wInner w (v j) (zeroMeanInvExt w negLap hw_pos hw_sum hA y))) • v j =
        ∑ j ∈ Finset.Iio i,
        (b * (2 * wInner w (v j) (zeroMeanInvExt w negLap hw_pos hw_sum hA y))) • v j :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hs1, hs2]; abel
  have hu_rel : semiImplicitRHSU w negLap hw_pos hw_sum hA c ε L lam u v -
      (ε ^ 2 * c) • negLap (negLap u) =
      h1SdUField w negLap hw_pos hw_sum hA (drivenGLEnergy M ε L lam) u v := by
    have hlap_g : (-negLap) (wGrad w (drivenGLEnergy M ε L lam) u) =
        (-(ε ^ 2 * c)) • negLap (negLap u) + c • (-negLap) (drivenGLReactionVec L lam u) := by
      rw [hwGrad_eq, map_add, map_smul, map_smul]; simp only [neg_apply, smul_neg, neg_smul]
    have hU_form : h1SdUField w negLap hw_pos hw_sum hA (drivenGLEnergy M ε L lam) u v =
        (-negLap) (wGrad w (drivenGLEnergy M ε L lam) u) -
          semiImplicitV1 w negLap hw_pos hw_sum hA v
            ((-negLap) (wGrad w (drivenGLEnergy M ε L lam) u)) := by
      simp only [h1SdUField, semiImplicitV1, neg_apply, wInner_neg_right,
        neg_smul, Finset.sum_neg_distrib, smul_neg, sub_eq_add_neg]
    rw [hU_form, hlap_g, hV1_lin]
    simp only [semiImplicitRHSU, neg_smul, sub_eq_add_neg, smul_add, smul_neg]; abel
  have hv_rel : ∀ i : Fin k, semiImplicitRHSV w negLap hw_pos hw_sum hA c ε L lam u v i -
      (ε ^ 2 * c) • negLap (negLap (v i)) =
      h1SdVField w negLap (drivenGLEnergy M ε L lam) u v i := fun i ↦ by
    let z := wHessian w (drivenGLEnergy M ε L lam) u (massProj w (v i))
    have hmz : massProj w z = -zeroMeanInvExt w negLap hw_pos hw_sum hA ((-negLap) z) := by
      have hz : zeroMeanInvExt w negLap hw_pos hw_sum hA (negLap z) = massProj w z :=
        congrArg (fun T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι ↦ T z)
          (zeroMeanInvExt_comp_left w negLap hw_pos hw_sum hA)
      rw [neg_apply, map_neg, neg_neg, hz]
    have hV_form : h1SdVField w negLap (drivenGLEnergy M ε L lam) u v i =
        (-negLap) z - semiImplicitV2 w negLap hw_pos hw_sum hA v i ((-negLap) z) := by
      change (-negLap) z + wInner w (v i) (massProj w z) • v i +
        (2 : ℝ) • ∑ j ∈ Finset.Iio i, wInner w (v j) (massProj w z) • v j = _
      rw [hmz]; simp only [semiImplicitV2, wInner_neg_right, neg_smul, Finset.sum_neg_distrib,
        smul_neg, sub_eq_add_neg]; abel
    have hlap_z : (-negLap) z =
        (-(ε ^ 2 * c)) • negLap (negLap (v i)) +
          c • (-negLap) (drivenGLHessMulVec L lam u (v i)) := by
      dsimp only [z]; rw [hwHess_eq i, map_add, map_smul, map_smul]
      simp only [neg_apply, smul_neg, neg_smul]
    rw [hV_form, hlap_z, hV2_lin]
    simp only [semiImplicitRHSV, neg_smul, sub_eq_add_neg, smul_add, smul_neg]; abel
  have hu_iff :
      lhsOp u = u + dt • semiImplicitRHSU w negLap hw_pos hw_sum hA c ε L lam u v ↔
        h1SdUField w negLap hw_pos hw_sum hA (drivenGLEnergy M ε L lam) u v = 0 := by
    rw [hlhs_apply, add_left_cancel_iff, mul_smul dt (ε ^ 2 * c), eq_comm,
      ← sub_eq_zero, ← smul_sub, hu_rel, smul_eq_zero, or_iff_right hdt]
  have hv_iff : ∀ i : Fin k,
      lhsOp (v i) = v i + dt • semiImplicitRHSV w negLap hw_pos hw_sum hA c ε L lam u v i ↔
        h1SdVField w negLap (drivenGLEnergy M ε L lam) u v i = 0 := fun i ↦ by
    rw [hlhs_apply, add_left_cancel_iff, mul_smul dt (ε ^ 2 * c), eq_comm,
      ← sub_eq_zero, ← smul_sub, hv_rel i, smul_eq_zero, or_iff_right hdt]
  rw [Prod.ext_iff]
  simp only [h1SdField, Prod.fst_zero, Prod.snd_zero, funext_iff, Pi.zero_apply]
  exact and_congr hu_iff (forall_congr' hv_iff)

end H1SaddleDynamics

/-! ### 5. Homogeneous Critical Point & Eigenvalue Formulas (Section 3.3) -/

section HomogeneousSpectrum

/-- Whenever `M *ᵥ 1 = 0`, the homogeneous state `u₀ = -(3/4) λ • 1` is a critical point of
`drivenGLEnergy M ε L lam`. -/
theorem wGrad_drivenGLEnergy_const_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hSymm : M.IsSymm) (hM1 : M *ᵥ (fun _ : ι ↦ (1 : ℝ)) = 0)
    (w : ι → ℝ) (ε L lam : ℝ) :
    wGrad w (drivenGLEnergy M ε L lam) ((homogeneousCriticalVal lam) • onesVec) = 0 := by
  ext p; rw [wGrad_drivenGLEnergy_apply hSymm, PiLp.zero_apply]
  have hu : ((homogeneousCriticalVal lam) • (onesVec : EuclideanSpace ℝ ι)).ofLp =
      (homogeneousCriticalVal lam) • (fun _ : ι ↦ (1 : ℝ)) := by ext q; simp [onesVec_apply]
  have hMu : (M *ᵥ ((homogeneousCriticalVal lam) • (onesVec : EuclideanSpace ℝ ι)).ofLp) p = 0 := by
    rw [hu, Matrix.mulVec_smul, hM1, smul_zero, Pi.zero_apply]
  have hup : ((homogeneousCriticalVal lam) • (onesVec : EuclideanSpace ℝ ι)) p =
      homogeneousCriticalVal lam := by simp [onesVec_apply]
  rw [hMu, hup, homogeneousCriticalVal]; ring

/-- Consequently `aGrad w A (drivenGLEnergy M ε L lam) (-(3/4) λ • 1) = 0` whenever `M *ᵥ 1 = 0`. -/
theorem aGrad_drivenGLEnergy_const_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hSymm : M.IsSymm) (hM1 : M *ᵥ (fun _ : ι ↦ (1 : ℝ)) = 0)
    (w : ι → ℝ) (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) (ε L lam : ℝ) :
    aGrad w A (drivenGLEnergy M ε L lam) ((homogeneousCriticalVal lam) • onesVec) = 0 := by
  rw [aGrad_apply, wGrad_drivenGLEnergy_const_eq_zero hSymm hM1, map_zero]

/-- Discrete Hessian matrix `ε² M + L² ((9/16) λ² - 1) I` at `u₀ = -(3/4) λ • 1`. -/
def drivenGLConstHessMatrix {ι : Type*} [DecidableEq ι]
    (M : Matrix ι ι ℝ) (ε L lam : ℝ) : Matrix ι ι ℝ :=
  (ε ^ 2) • M + (L ^ 2 * ((9 / 16 : ℝ) * lam ^ 2 - 1)) • 1

/-- At `u₀ = -(3/4) λ • 1`, the second Fréchet derivative of `drivenGLEnergy M ε L lam` is
represented by `drivenGLConstHessMatrix M ε L lam`. -/
theorem sndFDeriv_drivenGLEnergy_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hSymm : M.IsSymm) (ε L lam : ℝ) (ψ₁ ψ₂ : EuclideanSpace ℝ ι) :
    fderiv ℝ (fderiv ℝ (drivenGLEnergy M ε L lam))
        ((homogeneousCriticalVal lam) • onesVec) ψ₁ ψ₂ =
      ψ₁.ofLp ⬝ᵥ (drivenGLConstHessMatrix M ε L lam *ᵥ ψ₂.ofLp) := by
  rw [sndFDeriv_drivenGLEnergy hSymm, drivenGLConstHessMatrix, Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul]
  congr 1
  rw [dotProduct_smul, smul_eq_mul, dotProduct, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hup : ((homogeneousCriticalVal lam) • (onesVec : EuclideanSpace ℝ ι)) p =
      homogeneousCriticalVal lam := by simp [onesVec_apply]
  rw [hup, homogeneousCriticalVal]; ring

/-- Exact `(k₁, k₂)` discrete 2D Neumann eigenvalue of `drivenGLConstHessMatrix` at `u₀`. -/
noncomputable def neumann2DConstEig (N : ℕ) (ε L lam : ℝ) (k : Fin N × Fin N) : ℝ :=
  ε ^ 2 * Matrix.neumannLaplacian2DEig N k + L ^ 2 * ((9 / 16 : ℝ) * lam ^ 2 - 1)

/-- Exact 2D tensor DCT-II spectral diagonalization of the discrete Neumann Hessian at `u₀`. -/
theorem neumann2DEig_drivenGL_const (N : ℕ) (ε L lam : ℝ) :
    drivenGLConstHessMatrix (Matrix.neumannLaplacian2D N) ε L lam =
      Matrix.dctTwoMatrix2D N * Matrix.diagonal (neumann2DConstEig N ε L lam) *
        (Matrix.dctTwoMatrix2D N)ᵀ := by
  rw [drivenGLConstHessMatrix, Matrix.neumannLaplacian2D_eq_dctTwoMatrix2D_mul_diagonal,
    ← Matrix.smul_mul, ← Matrix.smul_mul, Matrix.smul_mul (ε ^ 2), ← Matrix.mul_smul]
  have hdiag : (L ^ 2 * ((9 / 16 : ℝ) * lam ^ 2 - 1)) •
      (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ) =
      Matrix.diagonal (fun _ ↦ L ^ 2 * ((9 / 16 : ℝ) * lam ^ 2 - 1)) := by
    ext ⟨i, j⟩ ⟨k, l⟩; simp [Matrix.diagonal_apply, Matrix.one_apply]
  have hid : (L ^ 2 * ((9 / 16 : ℝ) * lam ^ 2 - 1)) •
      (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ) =
      Matrix.dctTwoMatrix2D N *
        Matrix.diagonal (fun _ ↦ L ^ 2 * ((9 / 16 : ℝ) * lam ^ 2 - 1)) *
        (Matrix.dctTwoMatrix2D N)ᵀ := by
    rw [← hdiag, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.dctTwoMatrix2D_mul_transpose]
  rw [hid, ← Matrix.add_mul, ← Matrix.mul_add]
  congr 2; ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, neumann2DConstEig,
    smul_eq_mul]
  split_ifs <;> ring

/-- Exact `(k₁, k₂)` discrete 2D periodic eigenvalue of `drivenGLConstHessMatrix` at `u₀`. -/
noncomputable def periodic2DConstEig (N : ℕ) (ε L lam : ℝ) (k : ZMod N × ZMod N) : ℝ :=
  ε ^ 2 * Matrix.periodicLaplacian2DEig N k + L ^ 2 * ((9 / 16 : ℝ) * lam ^ 2 - 1)

/-- The 2D discrete periodic cosine mode `cos(2π (k₁ p₁ + k₂ p₂) / N)` on `ZMod N × ZMod N`. -/
noncomputable def periodic2DCosMode (N : ℕ) (k p : ZMod N × ZMod N) : ℝ :=
  Real.cos (2 * Real.pi * ((k.1.val : ℝ) * (p.1.val : ℝ) + (k.2.val : ℝ) * (p.2.val : ℝ)) /
    (N : ℝ))

theorem periodic2DCosMode_ne_zero (N : ℕ) [NeZero N] (k : ZMod N × ZMod N) :
    periodic2DCosMode N k ≠ 0 := by
  intro h0; have hval := congrFun h0 (0, 0); simp [periodic2DCosMode] at hval

private lemma zmod_add_val_angle (N : ℕ) [NeZero N] (r a b : ZMod N) (θ : ℝ) :
    θ + 2 * Real.pi * (r.val : ℝ) * ((a + b).val : ℝ) / (N : ℝ) =
      (θ + 2 * Real.pi * (r.val : ℝ) * ((a.val : ℝ) + (b.val : ℝ)) / (N : ℝ)) -
        ((r.val * ((a.val + b.val) / N) : ℕ) : ℝ) * (2 * Real.pi) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hmod : (a + b).val + N * ((a.val + b.val) / N) = a.val + b.val := by
    rw [ZMod.val_add, Nat.mod_add_div]
  have hcast : ((a + b).val : ℝ) =
      (a.val : ℝ) + (b.val : ℝ) - ((a.val + b.val) / N : ℕ) * (N : ℝ) := by
    have h := congrArg (fun n : ℕ ↦ (n : ℝ)) hmod; push_cast at h; linarith
  rw [hcast]; push_cast; field_simp; ring

private lemma cos_zmod_step_sum (N : ℕ) [NeZero N] (r a : ZMod N) (θ : ℝ) :
    Real.cos (θ + 2 * Real.pi * (r.val : ℝ) * ((a + 1).val : ℝ) / (N : ℝ)) +
      Real.cos (θ + 2 * Real.pi * (r.val : ℝ) * ((a - 1).val : ℝ) / (N : ℝ)) =
      2 * Real.cos (2 * Real.pi * (r.val : ℝ) / (N : ℝ)) *
        Real.cos (θ + 2 * Real.pi * (r.val : ℝ) * (a.val : ℝ) / (N : ℝ)) := by
  let δ : ℝ := 2 * Real.pi * (r.val : ℝ) * ((1 : ZMod N).val : ℝ) / (N : ℝ)
  let φ : ℝ := θ + 2 * Real.pi * (r.val : ℝ) * (a.val : ℝ) / (N : ℝ)
  let ψ : ℝ := θ + 2 * Real.pi * (r.val : ℝ) * ((a - 1).val : ℝ) / (N : ℝ)
  have hp : Real.cos (θ + 2 * Real.pi * (r.val : ℝ) * ((a + 1).val : ℝ) / (N : ℝ)) =
      Real.cos (φ + δ) := by
    rw [zmod_add_val_angle, Real.cos_sub_nat_mul_two_pi]; congr 1; dsimp only [φ, δ]; ring
  have hψ_arg : θ + 2 * Real.pi * (r.val : ℝ) * (((a - 1).val : ℝ) + ((1 : ZMod N).val : ℝ)) /
      (N : ℝ) = ψ + δ := by dsimp only [ψ, δ]; ring
  have hψc : Real.cos (ψ + δ) = Real.cos φ := by
    have h := congrArg Real.cos (zmod_add_val_angle N r (a - 1) 1 θ)
    rw [sub_add_cancel, Real.cos_sub_nat_mul_two_pi, hψ_arg] at h; exact h.symm
  have hψs : Real.sin (ψ + δ) = Real.sin φ := by
    have h := congrArg Real.sin (zmod_add_val_angle N r (a - 1) 1 θ)
    rw [sub_add_cancel, Real.sin_sub_nat_mul_two_pi, hψ_arg] at h; exact h.symm
  have hm : Real.cos ψ = Real.cos φ * Real.cos δ + Real.sin φ * Real.sin δ := by
    have hsub : ψ = (ψ + δ) - δ := by ring
    conv_lhs => rw [hsub, Real.cos_sub, hψc, hψs]
  have hδ : Real.cos δ = Real.cos (2 * Real.pi * (r.val : ℝ) / (N : ℝ)) := by
    rcases eq_or_ne N 1 with rfl | hN1
    · have hr0 : r.val = 0 := by have := ZMod.val_lt r; omega
      simp [δ, hr0]
    · have h1N : 1 < N := Nat.lt_of_le_of_ne (NeZero.pos N) (Ne.symm hN1)
      have hv1 : (1 : ZMod N).val = 1 := @ZMod.val_one N ⟨h1N⟩
      dsimp only [δ]; rw [hv1, Nat.cast_one, mul_one]
  rw [hp]
  change Real.cos (φ + δ) + Real.cos ψ =
    2 * Real.cos (2 * Real.pi * (r.val : ℝ) / (N : ℝ)) * Real.cos φ
  rw [Real.cos_add, hm, hδ]; ring

/-- Each `periodic2DCosMode N k` is an exact eigenvector of `Matrix.periodicLaplacian2D N`. -/
theorem periodicLaplacian2D_mulVec_periodic2DCosMode (N : ℕ) [NeZero N] (k : ZMod N × ZMod N) :
    Matrix.periodicLaplacian2D N *ᵥ periodic2DCosMode N k =
      Matrix.periodicLaplacian2DEig N k • periodic2DCosMode N k := by
  ext ⟨i, j⟩
  rw [Matrix.periodicLaplacian2D_mulVec, Pi.smul_apply, smul_eq_mul,
    Matrix.periodicLaplacian2DEig_def, Matrix.periodicLaplacianEig_eq_two_sub_two_cos,
    Matrix.periodicLaplacianEig_eq_two_sub_two_cos]
  have hx : periodic2DCosMode N k (i, j + 1) + periodic2DCosMode N k (i, j - 1) =
      2 * Real.cos (2 * Real.pi * (k.2.val : ℝ) / (N : ℝ)) * periodic2DCosMode N k (i, j) := by
    have h := cos_zmod_step_sum N k.2 j (2 * Real.pi * (k.1.val : ℝ) * (i.val : ℝ) / (N : ℝ))
    have h1 : ∀ b : ZMod N, periodic2DCosMode N k (i, b) =
        Real.cos (2 * Real.pi * (k.1.val : ℝ) * (i.val : ℝ) / (N : ℝ) +
          2 * Real.pi * (k.2.val : ℝ) * (b.val : ℝ) / (N : ℝ)) := fun b ↦ by
      dsimp only [periodic2DCosMode]; ring_nf
    simpa only [h1] using h
  have hy : periodic2DCosMode N k (i + 1, j) + periodic2DCosMode N k (i - 1, j) =
      2 * Real.cos (2 * Real.pi * (k.1.val : ℝ) / (N : ℝ)) * periodic2DCosMode N k (i, j) := by
    have h := cos_zmod_step_sum N k.1 i (2 * Real.pi * (k.2.val : ℝ) * (j.val : ℝ) / (N : ℝ))
    have h2 : ∀ a : ZMod N, periodic2DCosMode N k (a, j) =
        Real.cos (2 * Real.pi * (k.2.val : ℝ) * (j.val : ℝ) / (N : ℝ) +
          2 * Real.pi * (k.1.val : ℝ) * (a.val : ℝ) / (N : ℝ)) := fun a ↦ by
      dsimp only [periodic2DCosMode]; ring_nf
    simpa only [h2] using h
  linarith

/-- Exact discrete 2D periodic eigenpair of `drivenGLConstHessMatrix` at `u₀ = -(3/4) λ • 1`. -/
theorem periodic2DEig_drivenGL_const (N : ℕ) [NeZero N] (ε L lam : ℝ) (k : ZMod N × ZMod N) :
    drivenGLConstHessMatrix (Matrix.periodicLaplacian2D N) ε L lam *ᵥ periodic2DCosMode N k =
      periodic2DConstEig N ε L lam k • periodic2DCosMode N k := by
  rw [drivenGLConstHessMatrix, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, periodicLaplacian2D_mulVec_periodic2DCosMode, smul_smul, ← add_smul,
    periodic2DConstEig]

/-- Continuum Neumann eigenvalues at `φ₀ = -(3/4) λ` (`cas-sc-template.tex:776`). -/
noncomputable def continuumNeumannEig (ε L lam : ℝ) (k m : ℕ) : ℝ :=
  ε ^ 2 * Real.pi ^ 2 * ((k : ℝ) ^ 2 + (m : ℝ) ^ 2) + L ^ 2 * ((9 / 16 : ℝ) * lam ^ 2 - 1)

/-- Continuum periodic eigenvalues at `φ₀ = -(3/4) λ` (`cas-sc-template.tex:780`). -/
noncomputable def continuumPeriodicEig (ε L lam : ℝ) (k m : ℤ) : ℝ :=
  4 * ε ^ 2 * Real.pi ^ 2 * ((k : ℝ) ^ 2 + (m : ℝ) ^ 2) + L ^ 2 * ((9 / 16 : ℝ) * lam ^ 2 - 1)

private lemma int_sq_ge_one_of_ne_zero {n : ℤ} (hn : n ≠ 0) : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
  have habs : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
  have hsq : (1 : ℤ) ≤ n ^ 2 := by nlinarith [sq_abs n]
  exact_mod_cast hsq

/-- **Section 3.3 Morse-index `0` witness**: for `λ = 1.2`, `ε² = 0.01`, and `L = 1`, every nonzero
periodic mode `(k, m) ≠ (0, 0)` has strictly positive eigenvalue. -/
theorem continuumPeriodicEig_index_zero_witness {ε : ℝ} (hε : ε ^ 2 = 1 / 100)
    {k m : ℤ} (hkm : (k, m) ≠ (0, 0)) :
    0 < continuumPeriodicEig ε 1 (6 / 5) k m := by
  rw [continuumPeriodicEig, hε]
  have hpi : 9 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hsum : (1 : ℝ) ≤ (k : ℝ) ^ 2 + (m : ℝ) ^ 2 := by
    by_cases hk : k = 0
    · have hm : m ≠ 0 := fun hm ↦ hkm (Prod.ext hk hm)
      nlinarith [int_sq_ge_one_of_ne_zero hm, sq_nonneg (k : ℝ)]
    · nlinarith [int_sq_ge_one_of_ne_zero hk, sq_nonneg (m : ℝ)]
  nlinarith

/-- **Section 3.3 Morse-index `4` witness & `cas-sc-template.tex:780` domain discrepancy**: for
`λ = 1.2`, `ε² = 0.01`, and `L = 1.5`, the four single-axis modes `(±1, 0), (0, ±1)` have strictly
negative eigenvalues while all modes with `k ≠ 0 ∧ m ≠ 0` (the index set written at
`cas-sc-template.tex:780-781`) have strictly positive eigenvalues. -/
theorem continuumPeriodicEig_index_four_witness {ε : ℝ} (hε : ε ^ 2 = 1 / 100) :
    (∀ k m : ℤ, (k, m) ∈ ({(1, 0), (-1, 0), (0, 1), (0, -1)} : Finset (ℤ × ℤ)) →
      continuumPeriodicEig ε (3 / 2) (6 / 5) k m < 0) ∧
    (∀ k m : ℤ, k ≠ 0 ∧ m ≠ 0 → 0 < continuumPeriodicEig ε (3 / 2) (6 / 5) k m) := by
  refine ⟨fun k m hmem ↦ ?_, fun k m ⟨hk, hm⟩ ↦ ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
    have hsum : (k : ℝ) ^ 2 + (m : ℝ) ^ 2 = 1 := by
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
    rw [continuumPeriodicEig, hε, hsum]
    have hpi : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
    nlinarith
  · rw [continuumPeriodicEig, hε]
    have hpi : 9 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have hsum : (2 : ℝ) ≤ (k : ℝ) ^ 2 + (m : ℝ) ^ 2 := by
      linarith [int_sq_ge_one_of_ne_zero hk, int_sq_ge_one_of_ne_zero hm]
    nlinarith

end HomogeneousSpectrum

end Papers.arxiv_2607_12715
