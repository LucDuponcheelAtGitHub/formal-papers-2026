module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicente Bosca, Robert Ghrist, "Neural
   Networks as Local-to-Global Computations", arXiv:2603.14831,
   https://arxiv.org/abs/2603.14831v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.DifferentialInclusion
public import PaperLib.Analysis.ODE.InclusionLaSalle
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2603_14831.BlockLaplacianAndGap
public import Papers.arxiv_2603_14831.Defs
public import Papers.arxiv_2603_14831.HarmonicExtension
public import Papers.arxiv_2603_14831.LossAndPotentials

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import TauCeti.Analysis.Calculus.Gradient

/-!
# Convergence with Nonlinear Final Activations

Formalizes Section 4.2 (`subsec:final-activation`, `thm:final`) and Appendix A.2
(`ap:convergence-final`) of `arXiv:2603.14831` under standard Lean axioms: the nonlinear output
edge potential `U_out(z, yHat) = (1 / 2) * ‖φ z - yHat‖ ^ 2`, its local-adjoint gradient
`((fderiv ℝ φ z).adjoint (φ z - yHat), yHat - φ z)`, the augmented Filippov/Clarke conservative
field on `FreeCoords N.widths`, sublevel coercivity and compactness under `ContDiff ℝ 1 φ` and
`HasAtMostLinearGrowth φ`, unique Clarke criticality at the forward-pass fixed point, global
existence and nonsmooth LaSalle convergence (`final_activation_convergence`), eventual interior
trapping into the classical smooth ODE, and concrete instantiations for `sigmoidVec`, `tanhVec`,
and `softmaxVec`.

## Main declarations

- `Papers.arxiv_2603_14831.outputEdgePotential`,
  `Papers.arxiv_2603_14831.hasGradientAt_outputEdgePotential_prod`,
  `Papers.arxiv_2603_14831.outputEdgeGrad`,
  `Papers.arxiv_2603_14831.hasGradientAt_outputEdgePotential_freeCoords`: output edge potential
  and local-adjoint gradient (`eq:output-potential`, `eq:final-dynamics`).
- `Papers.arxiv_2603_14831.finalActRedCoboundary`, `Papers.arxiv_2603_14831.finalActEnergy`,
  `Papers.arxiv_2603_14831.finalActFixedPoint`,
  `Papers.arxiv_2603_14831.finalActEnergy_eq_zero_iff`,
  `Papers.arxiv_2603_14831.isCompact_sublevel_finalActEnergy`: augmented Lyapunov energy,
  zero-locus, coercivity, and compact sublevels (`eq:lyapunov-final`).
- `Papers.arxiv_2603_14831.IsAdmissibleFinalGate`,
  `Papers.arxiv_2603_14831.finalActSmoothGrad`,
  `Papers.arxiv_2603_14831.finalActFilippovField`,
  `Papers.arxiv_2603_14831.isMarchaudMap_finalActFilippovField`,
  `Papers.arxiv_2603_14831.isConservativeField_finalActEnergy`,
  `Papers.arxiv_2603_14831.zero_mem_finalActFilippovField_iff`: Marchaud regularity,
  conservativity, and unique Clarke critical point (`ap:convergence-final`).
- `Papers.arxiv_2603_14831.final_activation_convergence`,
  `Papers.arxiv_2603_14831.final_activation_convergence_of_isBoundedMap`,
  `Papers.arxiv_2603_14831.final_activation_convergence_sigmoidVec`,
  `Papers.arxiv_2603_14831.final_activation_convergence_tanhVec`,
  `Papers.arxiv_2603_14831.final_activation_convergence_softmaxVec`,
  `Papers.arxiv_2603_14831.final_activation_convergence_witness_k1_sigmoid`: global convergence
  with nonlinear final activations and concrete instantiations (`thm:final`).

## Source correspondence

- `main.tex` (`arXiv:2603.14831`):
  - `\label{eq:output-potential}`: `outputEdgePotential`.
  - `\label{eq:final-dynamics}`: `outputEdgeGrad`, `hasGradientAt_outputEdgePotential_prod`,
    `hasGradientAt_outputEdgePotential_freeCoords`, `finalActSmoothGrad`.
  - `\label{eq:lyapunov-final}`: `finalActEnergy`, `finalActEnergy_eq_zero_iff`,
    `isCompact_sublevel_finalActEnergy`.
  - `\label{thm:final}`, `\label{ap:convergence-final}`: `finalActFilippovField`,
    `isMarchaudMap_finalActFilippovField`, `isConservativeField_finalActEnergy`,
    `zero_mem_finalActFilippovField_iff`, `final_activation_convergence`,
    `final_activation_convergence_of_isBoundedMap`, `final_activation_convergence_sigmoidVec`,
    `final_activation_convergence_tanhVec`, `final_activation_convergence_softmaxVec`.

## Formalization Notes

None.
-/

public section

open CellularSheaf Filter Function intervalIntegral MeasureTheory Metric Set
open scoped InnerProductSpace Matrix Pointwise Topology

namespace Papers.arxiv_2603_14831

/-! ## Private Hilbert-Space and Conservative-Field Helpers -/

private lemma sum_neuralEdge_fa {k : ℕ} {M : Type*} [AddCommMonoid M] (f : NeuralEdge k → M) :
    ∑ e : NeuralEdge k, f e =
      (∑ ℓ : Fin (k + 1), f (.ew ℓ)) + (∑ ℓ : Fin k, f (.ea ℓ)) + f .ey := by
  let e : NeuralEdge k ≃ Fin (k + 1) ⊕ Fin k ⊕ Unit :=
    { toFun := fun | .ew ℓ => .inl ℓ | .ea ℓ => .inr (.inl ℓ) | .ey => .inr (.inr ())
      invFun := fun | .inl ℓ => .ew ℓ | .inr (.inl ℓ) => .ea ℓ | .inr (.inr ()) => .ey
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun s ↦ by rcases s with ℓ | ℓ | ⟨⟩ <;> rfl }
  rw [Fintype.sum_equiv e f (fun s ↦ f (e.symm s)) (fun x ↦ congrArg f (e.left_inv x).symm)]
  simp [e, add_assoc]

private lemma sum_reducedEdge_fa {k : ℕ} {M : Type*} [AddCommMonoid M] (f : ReducedEdge k → M) :
    ∑ e : ReducedEdge k, f e = (∑ ℓ : Fin (k + 1), f (.rw ℓ)) + ∑ ℓ : Fin k, f (.ra ℓ) := by
  let e : ReducedEdge k ≃ Fin (k + 1) ⊕ Fin k :=
    { toFun := fun | .rw ℓ => .inl ℓ | .ra ℓ => .inr ℓ
      invFun := fun | .inl ℓ => .rw ℓ | .inr ℓ => .ra ℓ
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun s ↦ by rcases s with ℓ | ℓ <;> rfl }
  rw [Fintype.sum_equiv e f (fun s ↦ f (e.symm s)) (fun x ↦ congrArg f (e.left_inv x).symm)]
  simp [e]

private lemma hasGradientAt_half_norm_sq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (u : H) :
    HasGradientAt (fun y : H ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) u u := by
  simpa using TauCeti.hasGradientAt_mul_norm_sq_add (1 : ℝ) (0 : ℝ) u

private lemma isConservativeField_comp_clm {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    {f : H₂ → ℝ} {D : H₂ → Set H₂} (hf : ODE.IsConservativeField f D) (L : H₁ →L[ℝ] H₂) :
    ODE.IsConservativeField (fun x ↦ f (L x)) (fun x ↦ L.adjoint '' D (L x)) := by
  intro T hT γ v ⟨M, hM⟩ hv hrep
  have hM₂ : ∃ M₂ : ℝ, ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), ‖L (v t)‖ ≤ M₂ :=
    ⟨‖L‖ * max 0 M, hM.mono fun t ht ↦
      (L.le_opNorm (v t)).trans
        (mul_le_mul_of_nonneg_left (ht.trans (le_max_right 0 M)) (norm_nonneg L))⟩
  have hv₂ : IntervalIntegrable (fun t ↦ L (v t)) volume 0 T :=
    ⟨L.integrable_comp hv.1, L.integrable_comp hv.2⟩
  have hrep₂ : ∀ t ∈ Set.Icc 0 T, L (γ t) = L (γ 0) + ∫ s in (0 : ℝ)..t, L (v s) := fun t ht ↦ by
    have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 T :=
      Set.uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hT.le])
    rw [hrep t ht, map_add, L.intervalIntegral_comp_comm (hv.mono_set hsub)]
  obtain ⟨g, hg_int, hg_rep, hg_ae⟩ := hf T hT (fun t ↦ L (γ t)) (fun t ↦ L (v t)) hM₂ hv₂ hrep₂
  refine ⟨g, hg_int, hg_rep, ?_⟩
  filter_upwards [hg_ae] with t ht d ⟨d₀, hd₀, hd_eq⟩
  rw [← hd_eq, ContinuousLinearMap.adjoint_inner_left]
  exact ht d₀ hd₀

private lemma isConservativeField_finset_sum {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {ι : Type*} (S : Finset ι) (f : ι → H → ℝ) (D : ι → H → Set H)
    (h : ∀ i ∈ S, ODE.IsConservativeField (f i) (D i)) :
    ODE.IsConservativeField (fun x ↦ ∑ i ∈ S, f i x)
      (fun x ↦ {g | ∃ c : ι → H, (∀ i ∈ S, c i ∈ D i x) ∧ g = ∑ i ∈ S, c i}) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      have h0 : ODE.IsConservativeField (fun _ : H ↦ (0 : ℝ)) (fun _ ↦ {(0 : H)}) :=
        ODE.isConservativeField_of_hasGradientAt
          (fun x ↦ by rw [hasGradientAt_iff_hasFDerivAt]; simpa using hasFDerivAt_const (0 : ℝ) x)
          continuous_const
      exact h0.mono fun x g ⟨_, _, hg⟩ ↦ by simp [hg]
  | @insert a s has ih =>
      have hsum := (h a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))
      have hfeq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
        funext fun x ↦ Finset.sum_insert has
      rw [hfeq]
      refine hsum.mono fun x g ⟨c, hc, hg⟩ ↦ ?_
      rw [hg, Finset.sum_insert has]
      exact Set.mem_add.mpr ⟨c a, hc a (Finset.mem_insert_self a s), ∑ i ∈ s, c i,
        ⟨c, fun i hi ↦ hc i (Finset.mem_insert_of_mem hi), rfl⟩, rfl⟩

private lemma continuous_joinFreeCoords_zero {k : ℕ} (widths : Fin (k + 2) → ℕ) :
    Continuous (fun ω : ReducedFreeCoords widths ↦ joinFreeCoords ω 0) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun e ↦ by
    cases e with
    | ew ℓ =>
        have h : (fun ω : ReducedFreeCoords widths ↦ (joinFreeCoords ω 0).ofLp (.ew ℓ)) =
            fun ω ↦ ω (.rw ℓ) := funext fun ω ↦ joinFreeCoords_ew ω 0 ℓ
        rw [h]; exact (PiLp.proj (𝕜 := ℝ) 2
          (fun e : ReducedEdge k ↦ edgeStalk widths e.toNeuralEdge) (.rw ℓ)).continuous
    | ea ℓ =>
        have h : (fun ω : ReducedFreeCoords widths ↦ (joinFreeCoords ω 0).ofLp (.ea ℓ)) =
            fun ω ↦ ω (.ra ℓ) := funext fun ω ↦ joinFreeCoords_ea ω 0 ℓ
        rw [h]; exact (PiLp.proj (𝕜 := ℝ) 2
          (fun e : ReducedEdge k ↦ edgeStalk widths e.toNeuralEdge) (.ra ℓ)).continuous
    | ey =>
        have h : (fun ω : ReducedFreeCoords widths ↦ (joinFreeCoords ω 0).ofLp .ey) =
            fun _ ↦ 0 := funext fun ω ↦ joinFreeCoords_ey ω 0
        rw [h]; exact continuous_const)

/-! ## 1. Output Edge Potential and Local Adjoint Gradient (`eq:output-potential`,
`eq:final-dynamics`) -/

section OutputEdgePotential

/-- Output edge potential `U_out(z, yHat) = (1 / 2) * ‖φ z - yHat‖ ^ 2` (`eq:output-potential`). -/
noncomputable def outputEdgePotential {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (z yHat : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖φ z - yHat‖ ^ 2

theorem outputEdgePotential_def {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (z yHat : EuclideanSpace ℝ (Fin n)) :
    outputEdgePotential φ z yHat = (1 / 2 : ℝ) * ‖φ z - yHat‖ ^ 2 := by rfl

theorem outputEdgePotential_nonneg {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (z yHat : EuclideanSpace ℝ (Fin n)) : 0 ≤ outputEdgePotential φ z yHat := by
  rw [outputEdgePotential_def]; positivity

@[simp] theorem outputEdgePotential_eq_zero_iff {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (z yHat : EuclideanSpace ℝ (Fin n)) :
    outputEdgePotential φ z yHat = 0 ↔ yHat = φ z := by
  rw [outputEdgePotential_def, mul_eq_zero, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]
  simp [eq_comm]

/-- Gradient of `outputEdgePotential φ` on `WithLp 2 (ℝ^n × ℝ^n)` is the local-adjoint pair
`((fderiv ℝ φ z).adjoint (φ z - yHat), yHat - φ z)` (`eq:final-dynamics`). -/
theorem hasGradientAt_outputEdgePotential_prod {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hφ : ContDiff ℝ 1 φ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    HasGradientAt
      (fun q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
        outputEdgePotential φ q.ofLp.1 q.ofLp.2)
      (WithLp.toLp 2
        ((fderiv ℝ φ p.ofLp.1).adjoint (φ p.ofLp.1 - p.ofLp.2), p.ofLp.2 - φ p.ofLp.1)) p := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ
    (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))
  let p₁ := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin n))).comp e.toContinuousLinearMap
  let p₂ := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin n))).comp e.toContinuousLinearMap
  have hdφ : HasFDerivAt φ (fderiv ℝ φ p.ofLp.1) p.ofLp.1 :=
    (hφ.differentiable (by simp) p.ofLp.1).hasFDerivAt
  have hdiff : HasFDerivAt (fun q ↦ φ (p₁ q) - p₂ q)
      ((fderiv ℝ φ p.ofLp.1).comp p₁ - p₂) p :=
    (hdφ.comp p p₁.hasFDerivAt).sub p₂.hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((hasGradientAt_half_norm_sq (φ p.ofLp.1 - p.ofLp.2)).hasFDerivAt.comp p
    hdiff).congr_fderiv ?_
  ext h
  have hp₁ : p₁ h = h.ofLp.1 := rfl
  have hp₂ : p₂ h = h.ofLp.2 := rfl
  simp only [ContinuousLinearMap.comp_apply, sub_apply, InnerProductSpace.toDual_apply_apply,
    WithLp.prod_inner_apply, hp₁, hp₂]
  rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_left,
    show inner ℝ (p.ofLp.2 - φ p.ofLp.1) h.ofLp.2 = -inner ℝ (φ p.ofLp.1 - p.ofLp.2) h.ofLp.2 by
      rw [← inner_neg_left, neg_sub]]
  ring

section FreeCoordsGrad

variable {k : ℕ} {widths : Fin (k + 2) → ℕ}
  (φ : EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))) →
    EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))))

/-- Local-adjoint gradient of the output edge potential on `FreeCoords widths`
(`eq:final-dynamics`). -/
noncomputable def outputEdgeGrad (x : FreeCoords widths) : FreeCoords widths :=
  mkFreeCoords
    (Fin.lastCases ((fderiv ℝ φ (x (.ew (Fin.last k)))).adjoint
      (φ (x (.ew (Fin.last k))) - x .ey)) (fun _ ↦ 0))
    (fun _ ↦ 0) (x .ey - φ (x (.ew (Fin.last k))))

theorem outputEdgeGrad_def (x : FreeCoords widths) :
    outputEdgeGrad φ x =
      mkFreeCoords
        (Fin.lastCases ((fderiv ℝ φ (x (.ew (Fin.last k)))).adjoint
          (φ (x (.ew (Fin.last k))) - x .ey)) (fun _ ↦ 0))
        (fun _ ↦ 0) (x .ey - φ (x (.ew (Fin.last k)))) := by rfl

@[simp] theorem outputEdgeGrad_ew_last (x : FreeCoords widths) :
    outputEdgeGrad φ x (.ew (Fin.last k)) =
      (fderiv ℝ φ (x (.ew (Fin.last k)))).adjoint (φ (x (.ew (Fin.last k))) - x .ey) := by
  simp [outputEdgeGrad_def]

@[simp] theorem outputEdgeGrad_ew_castSucc (x : FreeCoords widths) (j : Fin k) :
    outputEdgeGrad φ x (.ew j.castSucc) = 0 := by simp [outputEdgeGrad_def]

@[simp] theorem outputEdgeGrad_ea (x : FreeCoords widths) (ℓ : Fin k) :
    outputEdgeGrad φ x (.ea ℓ) = 0 := by simp [outputEdgeGrad_def]

@[simp] theorem outputEdgeGrad_ey (x : FreeCoords widths) :
    outputEdgeGrad φ x .ey = x .ey - φ (x (.ew (Fin.last k))) := by simp [outputEdgeGrad_def]

/-- When `x .ey = φ (x (.ew (Fin.last k)))`, the output-edge gradient vanishes identically. -/
theorem outputEdgeGrad_eq_zero_of_eq {x : FreeCoords widths}
    (h : x .ey = φ (x (.ew (Fin.last k)))) : outputEdgeGrad φ x = 0 := by
  ext e : 1; rw [PiLp.zero_apply]; cases e with
  | ew ℓ =>
      induction ℓ using Fin.lastCases with
      | last => rw [outputEdgeGrad_ew_last, h, sub_self, map_zero]
      | cast j => rw [outputEdgeGrad_ew_castSucc]
  | ea ℓ => rw [outputEdgeGrad_ea]
  | ey => rw [outputEdgeGrad_ey, h, sub_self]

/-- Gradient of `x ↦ outputEdgePotential φ (x (.ew (Fin.last k))) (x .ey)` on `FreeCoords`. -/
theorem hasGradientAt_outputEdgePotential_freeCoords
    {φ : EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))) →
      EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1))))}
    (hφ : ContDiff ℝ 1 φ) (x : FreeCoords widths) :
    HasGradientAt (fun y : FreeCoords widths ↦ outputEdgePotential φ (y (.ew (Fin.last k))) (y .ey))
      (outputEdgeGrad φ x) x := by
  let pz : FreeCoords widths →L[ℝ] EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))) :=
    PiLp.proj (𝕜 := ℝ) 2 (edgeStalk widths) (.ew (Fin.last k))
  let py : FreeCoords widths →L[ℝ] EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))) :=
    PiLp.proj (𝕜 := ℝ) 2 (edgeStalk widths) .ey
  have hdφ : HasFDerivAt φ (fderiv ℝ φ (x (.ew (Fin.last k)))) (x (.ew (Fin.last k))) :=
    (hφ.differentiable (by simp) (x (.ew (Fin.last k)))).hasFDerivAt
  have hdiff : HasFDerivAt (fun y : FreeCoords widths ↦ φ (pz y) - py y)
      ((fderiv ℝ φ (x (.ew (Fin.last k)))).comp pz - py) x :=
    (hdφ.comp x pz.hasFDerivAt).sub py.hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((hasGradientAt_half_norm_sq (φ (x (.ew (Fin.last k))) - x .ey)).hasFDerivAt.comp x
    hdiff).congr_fderiv ?_
  ext h
  simp only [ContinuousLinearMap.comp_apply, sub_apply, InnerProductSpace.toDual_apply_apply,
    pz, py, PiLp.proj_apply]
  rw [PiLp.inner_apply (x := outputEdgeGrad φ x), sum_neuralEdge_fa]
  simp only [outputEdgeGrad_ea, inner_zero_left, Finset.sum_const_zero, add_zero, outputEdgeGrad_ey]
  have hsum : (∑ ℓ : Fin (k + 1), inner ℝ (outputEdgeGrad φ x (.ew ℓ)) (h (.ew ℓ))) =
      inner ℝ (outputEdgeGrad φ x (.ew (Fin.last k))) (h (.ew (Fin.last k))) := by
    rw [Fin.sum_univ_castSucc]; simp [outputEdgeGrad_ew_castSucc]
  rw [hsum, outputEdgeGrad_ew_last, inner_sub_right, ContinuousLinearMap.adjoint_inner_left,
    show inner ℝ (x .ey - φ (x (.ew (Fin.last k)))) (h .ey) =
        -inner ℝ (φ (x (.ew (Fin.last k))) - x .ey) (h .ey) by
      rw [← inner_neg_left, neg_sub]]
  ring

/-- Continuity of `outputEdgeGrad φ` when `φ` is `C¹`. -/
theorem continuous_outputEdgeGrad
    {φ : EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))) →
      EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1))))}
    (hφ : ContDiff ℝ 1 φ) : Continuous (outputEdgeGrad (k := k) (widths := widths) φ) := by
  have hcont_z : Continuous (fun x : FreeCoords widths ↦ x (.ew (Fin.last k))) :=
    (PiLp.proj (𝕜 := ℝ) 2 (edgeStalk widths) (.ew (Fin.last k))).continuous
  have hcont_y : Continuous (fun x : FreeCoords widths ↦ x .ey) :=
    (PiLp.proj (𝕜 := ℝ) 2 (edgeStalk widths) .ey).continuous
  have hcont_last : Continuous (fun x : FreeCoords widths ↦
      (fderiv ℝ φ (x (.ew (Fin.last k)))).adjoint (φ (x (.ew (Fin.last k))) - x .ey)) :=
    isBoundedBilinearMap_apply.continuous.comp
      ((ContinuousLinearMap.adjoint.continuous.comp
        ((hφ.continuous_fderiv (by simp)).comp hcont_z)).prodMk
        ((hφ.continuous.comp hcont_z).sub hcont_y))
  refine (PiLp.continuous_toLp 2 (edgeStalk widths)).comp (continuous_pi fun e ↦ ?_)
  cases e with
  | ew ℓ =>
      induction ℓ using Fin.lastCases with
      | last => exact hcont_last.congr fun x ↦ (outputEdgeGrad_ew_last φ x).symm
      | cast j => exact continuous_const.congr fun x ↦ (outputEdgeGrad_ew_castSucc φ x j).symm
  | ea ℓ => exact continuous_const.congr fun x ↦ (outputEdgeGrad_ea φ x ℓ).symm
  | ey =>
      exact (hcont_y.sub (hφ.continuous.comp hcont_z)).congr fun x ↦ (outputEdgeGrad_ey φ x).symm

/-- The singleton local-adjoint gradient field `{outputEdgeGrad φ x}` is conservative for the
output edge potential on `FreeCoords`. -/
theorem isConservativeField_outputEdgePotential
    {φ : EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1)))) →
      EuclideanSpace ℝ (Fin (widths (Fin.last (k + 1))))}
    (hφ : ContDiff ℝ 1 φ) :
    ODE.IsConservativeField
      (fun x : FreeCoords widths ↦ outputEdgePotential φ (x (.ew (Fin.last k))) (x .ey))
      (fun x ↦ {outputEdgeGrad φ x}) :=
  ODE.isConservativeField_of_hasGradientAt (hasGradientAt_outputEdgePotential_freeCoords hφ)
    (continuous_outputEdgeGrad hφ)

end FreeCoordsGrad
end OutputEdgePotential

/-! ## 2. Augmented Energy, Fixed Point, Coercivity, and Compact Sublevels (`eq:lyapunov-final`) -/

section EnergyAndCoercivity

variable {k : ℕ} (N : ReLUNetwork k) (xIn : EuclideanSpace ℝ (Fin (N.widths 0)))

/-- State-dependent reduced coboundary `δ_red(x_in, ω) : ReducedFreeCoords N.widths` collecting
weight-edge and ReLU activation-edge discords. -/
noncomputable def finalActRedCoboundary (ω : ReducedFreeCoords N.widths) :
    ReducedFreeCoords N.widths :=
  reducedPartCLM N.widths
    ((stateNeuralSheaf N (reducedEmbedState N.widths xIn 0 ω) 0).coboundary
      (reducedEmbedState N.widths xIn 0 ω))

theorem finalActRedCoboundary_def (ω : ReducedFreeCoords N.widths) :
    finalActRedCoboundary N xIn ω =
      reducedPartCLM N.widths
        ((stateNeuralSheaf N (reducedEmbedState N.widths xIn 0 ω) 0).coboundary
          (reducedEmbedState N.widths xIn 0 ω)) := by rfl

@[simp] theorem finalActRedCoboundary_rw_zero (ω : ReducedFreeCoords N.widths) :
    finalActRedCoboundary N xIn ω (.rw 0) =
      ω (.rw 0) - (WithLp.toLp 2 (N.weights 0 *ᵥ xIn.ofLp) + N.biases 0) := by
  rw [finalActRedCoboundary_def, reducedPartCLM_rw, reducedEmbedState_eq_embedState,
    stateNeuralSheaf_def, coboundary_neuralSheaf_embedState_ew_zero, joinFreeCoords_ew]

@[simp] theorem finalActRedCoboundary_rw_succ (ω : ReducedFreeCoords N.widths) (j : Fin k) :
    finalActRedCoboundary N xIn ω (.rw j.succ) =
      ω (.rw j.succ) -
        (WithLp.toLp 2 (N.weights j.succ *ᵥ (ω (.ra j)).ofLp) + N.biases j.succ) := by
  rw [finalActRedCoboundary_def, reducedPartCLM_rw, reducedEmbedState_eq_embedState,
    stateNeuralSheaf_def, coboundary_neuralSheaf_embedState_ew_succ, joinFreeCoords_ew,
    joinFreeCoords_ea]

@[simp] theorem finalActRedCoboundary_ra (ω : ReducedFreeCoords N.widths) (ℓ : Fin k) :
    finalActRedCoboundary N xIn ω (.ra ℓ) = ω (.ra ℓ) - reluVec (ω (.rw ℓ.castSucc)) := by
  rw [finalActRedCoboundary_def, reducedPartCLM_ra, reducedEmbedState_eq_embedState,
    coboundary_stateNeuralSheaf_embedState_ea, joinFreeCoords_ea, joinFreeCoords_ew]

/-- Continuity of `finalActRedCoboundary N xIn`. -/
theorem continuous_finalActRedCoboundary : Continuous (finalActRedCoboundary N xIn) := by
  let projRed (e : ReducedEdge k) :=
    PiLp.proj (𝕜 := ℝ) 2 (fun e : ReducedEdge k ↦ edgeStalk N.widths e.toNeuralEdge) e
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun e ↦ ?_)
  cases e with
  | rw ℓ =>
      induction ℓ using Fin.cases with
      | zero =>
          exact ((projRed (.rw 0)).continuous.sub continuous_const).congr
            fun ω ↦ (finalActRedCoboundary_rw_zero N xIn ω).symm
      | succ j =>
          have hc : Continuous (fun ω : ReducedFreeCoords N.widths ↦
              projRed (.rw j.succ) ω -
                ((toEuclideanLinear (N.weights j.succ)).toContinuousLinearMap
                  (projRed (.ra j) ω) + N.biases j.succ)) :=
            (projRed (.rw j.succ)).continuous.sub
              (((toEuclideanLinear (N.weights j.succ)).toContinuousLinearMap.continuous.comp
                (projRed (.ra j)).continuous).add continuous_const)
          have heq : ∀ ω : ReducedFreeCoords N.widths,
              projRed (.rw j.succ) ω -
                ((toEuclideanLinear (N.weights j.succ)).toContinuousLinearMap
                  (projRed (.ra j) ω) + N.biases j.succ) =
                finalActRedCoboundary N xIn ω (.rw j.succ) := fun ω ↦ by
            rw [finalActRedCoboundary_rw_succ]
            congr 1; ext i; simp [projRed, LinearMap.coe_toContinuousLinearMap']
          exact hc.congr heq
  | ra ℓ =>
      exact ((projRed (.ra ℓ)).continuous.sub
        (continuous_reluVec.comp (projRed (.rw ℓ.castSucc)).continuous)).congr
        fun ω ↦ (finalActRedCoboundary_ra N xIn ω ℓ).symm

/-- `finalActRedCoboundary N xIn ω = 0` iff
`ω = reducedPartCLM N.widths (forwardPassFreeCoords N xIn)`. -/
@[simp] theorem finalActRedCoboundary_eq_zero_iff (ω : ReducedFreeCoords N.widths) :
    finalActRedCoboundary N xIn ω = 0 ↔
      ω = reducedPartCLM N.widths (forwardPassFreeCoords N xIn) := by
  constructor
  · intro hδ
    have hrw : ∀ ℓ : Fin (k + 1), ω (.rw ℓ) = N.layerPreAct xIn ℓ := by
      intro ℓ; induction ℓ using Fin.induction with
      | zero =>
          have h0 := congrArg (fun c : ReducedFreeCoords N.widths ↦ c (.rw 0)) hδ
          rw [finalActRedCoboundary_rw_zero, PiLp.zero_apply, sub_eq_zero] at h0
          rw [h0, ReLUNetwork.layerPreAct_eq, ReLUNetwork.layerPostAct_zero]
      | succ j ih =>
          have hra := congrArg (fun c : ReducedFreeCoords N.widths ↦ c (.ra j)) hδ
          rw [finalActRedCoboundary_ra, PiLp.zero_apply, sub_eq_zero] at hra
          have hrw' := congrArg (fun c : ReducedFreeCoords N.widths ↦ c (.rw j.succ)) hδ
          rw [finalActRedCoboundary_rw_succ, PiLp.zero_apply, sub_eq_zero] at hrw'
          rw [hrw', hra, ih, ← ReLUNetwork.layerPostAct_succ, ← ReLUNetwork.layerPreAct_eq]
    ext e : 1; cases e with
    | rw ℓ => rw [hrw ℓ, reducedPartCLM_rw, forwardPassFreeCoords_ew]
    | ra ℓ =>
        have hra := congrArg (fun c : ReducedFreeCoords N.widths ↦ c (.ra ℓ)) hδ
        rw [finalActRedCoboundary_ra, PiLp.zero_apply, sub_eq_zero] at hra
        rw [hra, hrw ℓ.castSucc, reducedPartCLM_ra, forwardPassFreeCoords_ea,
          ReLUNetwork.layerPostAct_succ]
  · rintro rfl; ext e : 1; rw [PiLp.zero_apply]; cases e with
    | rw ℓ =>
        induction ℓ using Fin.cases with
        | zero =>
            rw [finalActRedCoboundary_rw_zero, reducedPartCLM_rw, forwardPassFreeCoords_ew,
              ReLUNetwork.layerPreAct_eq, ReLUNetwork.layerPostAct_zero, sub_self]
        | succ j =>
            rw [finalActRedCoboundary_rw_succ, reducedPartCLM_rw, reducedPartCLM_ra,
              forwardPassFreeCoords_ew, forwardPassFreeCoords_ea, ReLUNetwork.layerPreAct_eq,
              sub_self]
    | ra ℓ =>
        rw [finalActRedCoboundary_ra, reducedPartCLM_ra, reducedPartCLM_rw,
          forwardPassFreeCoords_ea, forwardPassFreeCoords_ew, ReLUNetwork.layerPostAct_succ,
          sub_self]

variable (φ : EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))) →
  EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))))

/-- Augmented Lyapunov energy `E(ω, yHat) = (1/2) ‖δ_red(ω)‖² + U_out(z^{(k+1)}, yHat)`
(`eq:lyapunov-final`). -/
noncomputable def finalActEnergy (x : FreeCoords N.widths) : ℝ :=
  (1 / 2 : ℝ) * ‖finalActRedCoboundary N xIn (reducedPartCLM N.widths x)‖ ^ 2 +
    outputEdgePotential φ (x (.ew (Fin.last k))) (x .ey)

theorem finalActEnergy_def (x : FreeCoords N.widths) :
    finalActEnergy N xIn φ x =
      (1 / 2 : ℝ) * ‖finalActRedCoboundary N xIn (reducedPartCLM N.widths x)‖ ^ 2 +
        outputEdgePotential φ (x (.ew (Fin.last k))) (x .ey) := by rfl

theorem finalActEnergy_nonneg (x : FreeCoords N.widths) : 0 ≤ finalActEnergy N xIn φ x := by
  rw [finalActEnergy_def]; exact add_nonneg (by positivity) (outputEdgePotential_nonneg _ _ _)

/-- Continuity of `finalActEnergy N xIn φ` whenever `φ` is continuous. -/
theorem continuous_finalActEnergy {φ} (hφ : Continuous φ) :
    Continuous (finalActEnergy N xIn φ) := by
  have h1 : Continuous (fun x : FreeCoords N.widths ↦
      (1 / 2 : ℝ) * ‖finalActRedCoboundary N xIn (reducedPartCLM N.widths x)‖ ^ 2) :=
    continuous_const.mul
      (((continuous_finalActRedCoboundary N xIn).comp (reducedPartCLM N.widths).continuous).norm.pow
        2)
  have h2 : Continuous (fun x : FreeCoords N.widths ↦
      outputEdgePotential φ (x (.ew (Fin.last k))) (x .ey)) :=
    continuous_const.mul
      (((hφ.comp (PiLp.proj (𝕜 := ℝ) 2 (edgeStalk N.widths) (.ew (Fin.last k))).continuous).sub
        (PiLp.proj (𝕜 := ℝ) 2 (edgeStalk N.widths) .ey).continuous).norm.pow 2)
  have heq : finalActEnergy N xIn φ = fun x ↦
      (1 / 2 : ℝ) * ‖finalActRedCoboundary N xIn (reducedPartCLM N.widths x)‖ ^ 2 +
        outputEdgePotential φ (x (.ew (Fin.last k))) (x .ey) := funext (finalActEnergy_def _ _ _)
  rw [heq]; exact h1.add h2

/-- Unique forward-pass fixed point `(ω*, φ(z^{(k+1)*}))` in `FreeCoords N.widths`. -/
noncomputable def finalActFixedPoint : FreeCoords N.widths :=
  joinFreeCoords (reducedPartCLM N.widths (forwardPassFreeCoords N xIn)) (N.forwardEval φ xIn)

theorem finalActFixedPoint_def :
    finalActFixedPoint N xIn φ =
      joinFreeCoords (reducedPartCLM N.widths (forwardPassFreeCoords N xIn))
        (N.forwardEval φ xIn) := by rfl

@[simp] theorem finalActFixedPoint_ew (ℓ : Fin (k + 1)) :
    finalActFixedPoint N xIn φ (.ew ℓ) = N.layerPreAct xIn ℓ := by
  rw [finalActFixedPoint_def, joinFreeCoords_ew, reducedPartCLM_rw, forwardPassFreeCoords_ew]

@[simp] theorem finalActFixedPoint_ea (ℓ : Fin k) :
    finalActFixedPoint N xIn φ (.ea ℓ) = N.layerPostAct xIn ℓ.succ := by
  rw [finalActFixedPoint_def, joinFreeCoords_ea, reducedPartCLM_ra, forwardPassFreeCoords_ea]

@[simp] theorem finalActFixedPoint_ey : finalActFixedPoint N xIn φ .ey = N.forwardEval φ xIn := by
  rw [finalActFixedPoint_def, joinFreeCoords_ey]

@[simp] theorem reducedPartCLM_finalActFixedPoint :
    reducedPartCLM N.widths (finalActFixedPoint N xIn φ) =
      reducedPartCLM N.widths (forwardPassFreeCoords N xIn) := by
  ext e : 1; cases e with
  | rw ℓ =>
      rw [reducedPartCLM_rw, finalActFixedPoint_ew, reducedPartCLM_rw, forwardPassFreeCoords_ew]
  | ra ℓ =>
      rw [reducedPartCLM_ra, finalActFixedPoint_ea, reducedPartCLM_ra, forwardPassFreeCoords_ea]

/-- Zero-locus characterization: `finalActEnergy N xIn φ x = 0` iff `x = finalActFixedPoint`. -/
@[simp] theorem finalActEnergy_eq_zero_iff (x : FreeCoords N.widths) :
    finalActEnergy N xIn φ x = 0 ↔ x = finalActFixedPoint N xIn φ := by
  rw [finalActEnergy_def, add_eq_zero_iff_of_nonneg (by positivity)
    (outputEdgePotential_nonneg _ _ _), mul_eq_zero, sq_eq_zero_iff, norm_eq_zero,
    finalActRedCoboundary_eq_zero_iff, outputEdgePotential_eq_zero_iff]
  simp only [one_div, inv_eq_zero, OfNat.ofNat_ne_zero, false_or]
  constructor
  · rintro ⟨hred, hey⟩
    ext e : 1; cases e with
    | ew ℓ =>
        have h := congrArg (fun c : ReducedFreeCoords N.widths ↦ c (.rw ℓ)) hred
        simpa [reducedPartCLM_rw, forwardPassFreeCoords_ew] using h
    | ea ℓ =>
        have h := congrArg (fun c : ReducedFreeCoords N.widths ↦ c (.ra ℓ)) hred
        simpa [reducedPartCLM_ra, forwardPassFreeCoords_ea] using h
    | ey =>
        have hlast := congrArg (fun c : ReducedFreeCoords N.widths ↦ c (.rw (Fin.last k))) hred
        rw [reducedPartCLM_rw, reducedPartCLM_rw, forwardPassFreeCoords_ew] at hlast
        rw [hey, hlast, finalActFixedPoint_ey, ReLUNetwork.forwardEval_eq,
          ReLUNetwork.forwardPreOut_eq]
  · rintro rfl
    refine ⟨reducedPartCLM_finalActFixedPoint N xIn φ, ?_⟩
    rw [finalActFixedPoint_ey, finalActFixedPoint_ew, ReLUNetwork.forwardEval_eq,
      ReLUNetwork.forwardPreOut_eq]

private noncomputable def redBoundaryVec : ReducedFreeCoords N.widths :=
  mkReducedFreeCoords
    (Fin.cases (-(WithLp.toLp 2 (N.weights 0 *ᵥ xIn.ofLp) + N.biases 0))
      (fun j ↦ -N.biases j.succ))
    (fun _ ↦ 0)

private lemma finalActRedCoboundary_eq_redGateCoboundary_add (ω : ReducedFreeCoords N.widths)
    (s : GatePattern N.widths)
    (hs : ∀ (ℓ : Fin k) (j : Fin (N.widths ℓ.castSucc.succ)),
      s ℓ j ∈ setValuedHeaviside ((ω (.rw ℓ.castSucc)).ofLp j)) :
    finalActRedCoboundary N xIn ω = redGateCoboundary N s ω + redBoundaryVec N xIn := by
  ext e : 1; rw [PiLp.add_apply]; cases e with
  | rw ℓ =>
      induction ℓ using Fin.cases with
      | zero =>
          rw [finalActRedCoboundary_rw_zero, redGateCoboundary_rw_zero, redBoundaryVec,
            mkReducedFreeCoords_rw, Fin.cases_zero, sub_eq_add_neg]
      | succ j =>
          rw [finalActRedCoboundary_rw_succ, redGateCoboundary_rw_succ, redBoundaryVec,
            mkReducedFreeCoords_rw, Fin.cases_succ]; abel
  | ra ℓ =>
      rw [finalActRedCoboundary_ra, redGateCoboundary_ra, redBoundaryVec, mkReducedFreeCoords_ra,
        add_zero]
      congr 1; ext j
      rw [reluVec_apply, gateLinear_apply, (mem_setValuedHeaviside_iff.mp (hs ℓ j)).2]

/-- Coercivity: under `HasAtMostLinearGrowth φ`, every sublevel `{x | finalActEnergy x ≤ c}`
is uniformly bounded in norm. -/
theorem finalActEnergy_coercive {φ} (hφ : HasAtMostLinearGrowth φ) (c : ℝ) :
    ∃ R : ℝ, ∀ x : FreeCoords N.widths, finalActEnergy N xIn φ x ≤ c → ‖x‖ ≤ R := by
  obtain ⟨C, hC, hφ_le⟩ := hasAtMostLinearGrowth_iff.mp hφ
  set c₀ : ℝ := max c 0
  have hc₀ : 0 ≤ c₀ := le_max_right c 0
  have hred_bdd : ∃ R₁ : ℝ, 0 ≤ R₁ ∧
      ∀ x : FreeCoords N.widths, finalActEnergy N xIn φ x ≤ c →
        ‖reducedPartCLM N.widths x‖ ≤ R₁ := by
    by_cases hnt : Nontrivial (ReducedFreeCoords N.widths)
    · have := hnt
      have hμ : 0 < minReducedSpectralGap N := minReducedSpectralGap_pos N
      refine ⟨Real.sqrt ((4 * c₀ + 2 * ‖redBoundaryVec N xIn‖ ^ 2) / minReducedSpectralGap N),
        Real.sqrt_nonneg _, fun x hx ↦ ?_⟩
      let ω := reducedPartCLM N.widths x
      let s : GatePattern N.widths := fun ℓ j ↦ heavisideStepScalar ((ω (.rw ℓ.castSucc)).ofLp j)
      have hs_adm : ∀ ℓ j, s ℓ j ∈ setValuedHeaviside ((ω (.rw ℓ.castSucc)).ofLp j) :=
        fun _ _ ↦ heavisideStepScalar_mem_setValuedHeaviside _
      have hs_icc : IsGateInIcc s :=
        (isGateInIcc_def s).mpr fun ℓ j ↦ (mem_setValuedHeaviside_iff.mp (hs_adm ℓ j)).1
      have hgap := minReducedSpectralGap_mul_norm_sq_le_coboundary N hs_icc ω
      have hcob : redGateCoboundary N s ω =
          finalActRedCoboundary N xIn ω - redBoundaryVec N xIn :=
        eq_sub_of_add_eq (finalActRedCoboundary_eq_redGateCoboundary_add N xIn ω s hs_adm).symm
      have hδ_le : (1 / 2 : ℝ) * ‖finalActRedCoboundary N xIn ω‖ ^ 2 ≤ c₀ := by
        have hle : (1 / 2 : ℝ) * ‖finalActRedCoboundary N xIn ω‖ ^ 2 ≤
            finalActEnergy N xIn φ x := by
          rw [finalActEnergy_def]
          linarith [outputEdgePotential_nonneg φ (x (.ew (Fin.last k))) (x .ey)]
        exact hle.trans (hx.trans (le_max_left c 0))
      have htri : ‖redGateCoboundary N s ω‖ ^ 2 ≤
          2 * ‖finalActRedCoboundary N xIn ω‖ ^ 2 + 2 * ‖redBoundaryVec N xIn‖ ^ 2 := by
        rw [hcob]
        have h2 := pow_le_pow_left₀ (norm_nonneg _)
          (norm_sub_le (finalActRedCoboundary N xIn ω) (redBoundaryVec N xIn)) 2
        nlinarith [sq_nonneg (‖finalActRedCoboundary N xIn ω‖ - ‖redBoundaryVec N xIn‖)]
      exact Real.le_sqrt_of_sq_le (by rw [le_div_iff₀ hμ]; linarith)
    · have : Subsingleton (ReducedFreeCoords N.widths) := not_nontrivial_iff_subsingleton.mp hnt
      exact ⟨0, le_rfl, fun x _ ↦ by
        rw [Subsingleton.elim (reducedPartCLM N.widths x) 0, norm_zero]⟩
  obtain ⟨R₁, hR₁, hred_le⟩ := hred_bdd
  refine ⟨R₁ + C * (1 + R₁) + Real.sqrt (2 * c₀), fun x hx ↦ ?_⟩
  have hω : ‖reducedPartCLM N.widths x‖ ≤ R₁ := hred_le x hx
  have hz : ‖x (.ew (Fin.last k))‖ ≤ R₁ := by
    rw [← reducedPartCLM_rw N.widths x (Fin.last k)]
    exact (PiLp.norm_apply_le (reducedPartCLM N.widths x) (.rw (Fin.last k))).trans hω
  have hφz : ‖φ (x (.ew (Fin.last k)))‖ ≤ C * (1 + R₁) :=
    (hφ_le _).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hz) hC.le)
  have hout : (1 / 2 : ℝ) * ‖φ (x (.ew (Fin.last k))) - x .ey‖ ^ 2 ≤ c₀ := by
    have hle : outputEdgePotential φ (x (.ew (Fin.last k))) (x .ey) ≤
        finalActEnergy N xIn φ x := by
      rw [finalActEnergy_def]
      linarith [sq_nonneg ‖finalActRedCoboundary N xIn (reducedPartCLM N.widths x)‖]
    rw [outputEdgePotential_def] at hle
    exact hle.trans (hx.trans (le_max_left c 0))
  have hdiff : ‖φ (x (.ew (Fin.last k))) - x .ey‖ ≤ Real.sqrt (2 * c₀) :=
    Real.le_sqrt_of_sq_le (by linarith)
  have hy : ‖x .ey‖ ≤ C * (1 + R₁) + Real.sqrt (2 * c₀) := by
    have h1 : ‖x .ey‖ ≤ ‖φ (x (.ew (Fin.last k)))‖ + ‖φ (x (.ew (Fin.last k))) - x .ey‖ := by
      simpa [norm_sub_rev] using norm_le_insert' (x .ey) (φ (x (.ew (Fin.last k))))
    linarith
  have hsum_nn : 0 ≤ R₁ + (C * (1 + R₁) + Real.sqrt (2 * c₀)) := by positivity
  refine le_of_sq_le_sq ?_ (by linarith)
  rw [norm_sq_freeCoords_eq]
  nlinarith [norm_nonneg (reducedPartCLM N.widths x), norm_nonneg (x .ey)]

/-- Every sublevel set `{x | finalActEnergy N xIn φ x ≤ c}` is compact when `φ` is continuous
and has at most linear growth. -/
theorem isCompact_sublevel_finalActEnergy {φ} (hφ_cont : Continuous φ)
    (hφ_grow : HasAtMostLinearGrowth φ) (c : ℝ) :
    IsCompact {x : FreeCoords N.widths | finalActEnergy N xIn φ x ≤ c} := by
  obtain ⟨R, hR⟩ := finalActEnergy_coercive N xIn hφ_grow c
  refine (isCompact_closedBall (0 : FreeCoords N.widths) R).of_isClosed_subset
    (isClosed_le (continuous_finalActEnergy N xIn hφ_cont) continuous_const) ?_
  intro x hx; simpa [Metric.mem_closedBall, dist_zero_right] using hR x hx

end EnergyAndCoercivity

/-! ## 3. Filippov/Clarke Field, Marchaud Regularity, Conservativity, and Critical Points -/

section FilippovFieldAndCriticalPoints

/-- Admissible Filippov gate pattern `s` at `x : FreeCoords widths`:
`s ℓ j ∈ setValuedHeaviside ((x (.ew ℓ.castSucc)).ofLp j)` for every hidden neuron `(ℓ, j)`. -/
def IsAdmissibleFinalGate {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (x : FreeCoords widths) (s : GatePattern widths) : Prop :=
  ∀ (ℓ : Fin k) (j : Fin (widths ℓ.castSucc.succ)),
    s ℓ j ∈ setValuedHeaviside ((x (.ew ℓ.castSucc)).ofLp j)

theorem isAdmissibleFinalGate_def {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (x : FreeCoords widths) (s : GatePattern widths) :
    IsAdmissibleFinalGate x s ↔
      ∀ (ℓ : Fin k) (j : Fin (widths ℓ.castSucc.succ)),
        s ℓ j ∈ setValuedHeaviside ((x (.ew ℓ.castSucc)).ofLp j) := Iff.rfl

theorem isGateInIcc_of_isAdmissibleFinalGate {k : ℕ} {widths : Fin (k + 2) → ℕ}
    {x : FreeCoords widths} {s : GatePattern widths} (hs : IsAdmissibleFinalGate x s) :
    IsGateInIcc s :=
  (isGateInIcc_def s).mpr fun ℓ j ↦ (mem_setValuedHeaviside_iff.mp (hs ℓ j)).1

theorem isAdmissibleFinalGate_heaviside {k : ℕ} {widths : Fin (k + 2) → ℕ}
    (x : FreeCoords widths) :
    IsAdmissibleFinalGate x (fun ℓ j ↦ heavisideStepScalar ((x (.ew ℓ.castSucc)).ofLp j)) :=
  fun _ _ ↦ heavisideStepScalar_mem_setValuedHeaviside _

variable {k : ℕ} (N : ReLUNetwork k) (xIn : EuclideanSpace ℝ (Fin (N.widths 0)))
  (φ : EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))) →
    EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))))

/-- Smooth gradient vector field for fixed gate pattern `s`, combining restricted reduced sheaf
diffusion with the local-adjoint output gradient (`eq:neural-restricted`, `eq:final-dynamics`). -/
noncomputable def finalActSmoothGrad (s : GatePattern N.widths) (x : FreeCoords N.widths) :
    FreeCoords N.widths :=
  joinFreeCoords
    ((redGateCoboundary N s).adjoint (finalActRedCoboundary N xIn (reducedPartCLM N.widths x))) 0 +
    outputEdgeGrad φ x

theorem finalActSmoothGrad_def (s : GatePattern N.widths) (x : FreeCoords N.widths) :
    finalActSmoothGrad N xIn φ s x =
      joinFreeCoords
        ((redGateCoboundary N s).adjoint (finalActRedCoboundary N xIn (reducedPartCLM N.widths x)))
        0 + outputEdgeGrad φ x := by rfl

/-- Explicit `.ey` coordinate of `finalActSmoothGrad` (`eq:final-dynamics`, second equation). -/
@[simp] theorem finalActSmoothGrad_ey (s : GatePattern N.widths) (x : FreeCoords N.widths) :
    finalActSmoothGrad N xIn φ s x .ey = x .ey - φ (x (.ew (Fin.last k))) := by
  rw [finalActSmoothGrad_def, PiLp.add_apply, joinFreeCoords_ey, zero_add, outputEdgeGrad_ey]

/-- Explicit `.ew (Fin.last k)` coordinate of `finalActSmoothGrad` (`eq:final-dynamics`, first
equation). -/
@[simp] theorem finalActSmoothGrad_ew_last (s : GatePattern N.widths) (x : FreeCoords N.widths) :
    finalActSmoothGrad N xIn φ s x (.ew (Fin.last k)) =
      Add.add (α := EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))))
        (finalActRedCoboundary N xIn (reducedPartCLM N.widths x) (.rw (Fin.last k)))
        ((fderiv ℝ φ (x (.ew (Fin.last k)))).adjoint (φ (x (.ew (Fin.last k))) - x .ey)) := by
  rw [finalActSmoothGrad_def, PiLp.add_apply, joinFreeCoords_ew, outputEdgeGrad_ew_last]
  congr 1
  refine ext_inner_left ℝ fun v ↦ ?_
  let η : ReducedFreeCoords N.widths :=
    mkReducedFreeCoords (Fin.lastCases v (fun _ ↦ 0)) (fun _ ↦ 0)
  have h1 : inner ℝ η ((redGateCoboundary N s).adjoint
      (finalActRedCoboundary N xIn (reducedPartCLM N.widths x))) =
      inner ℝ v (((redGateCoboundary N s).adjoint
        (finalActRedCoboundary N xIn (reducedPartCLM N.widths x))) (.rw (Fin.last k))) := by
    rw [PiLp.inner_apply, sum_reducedEdge_fa, Fin.sum_univ_castSucc]; simp [η]
  have h2 : inner ℝ (redGateCoboundary N s η)
      (finalActRedCoboundary N xIn (reducedPartCLM N.widths x)) =
      inner ℝ v (finalActRedCoboundary N xIn (reducedPartCLM N.widths x) (.rw (Fin.last k))) := by
    rw [PiLp.inner_apply, sum_reducedEdge_fa, Fin.sum_univ_castSucc]
    have h0 : ∀ j : Fin k, redGateCoboundary N s η (.rw j.castSucc) = 0 := fun j ↦ by
      cases k with
      | zero => exact Fin.elim0 j
      | succ m =>
          induction j using Fin.cases with
          | zero =>
              rw [show (0 : Fin (m + 1)).castSucc = 0 from rfl, redGateCoboundary_rw_zero,
                mkReducedFreeCoords_rw]
              change Fin.lastCases (motive := fun ℓ : Fin (m + 2) ↦
                EuclideanSpace ℝ (Fin (N.widths ℓ.succ))) v (fun _ ↦ 0)
                (0 : Fin (m + 1)).castSucc = 0
              rw [Fin.lastCases_castSucc]
          | succ j' =>
              rw [show j'.succ.castSucc = j'.castSucc.succ from rfl, redGateCoboundary_rw_succ,
                mkReducedFreeCoords_rw, mkReducedFreeCoords_ra, WithLp.ofLp_zero,
                Matrix.mulVec_zero, WithLp.toLp_zero, sub_zero]
              change Fin.lastCases (motive := fun ℓ : Fin (m + 2) ↦
                EuclideanSpace ℝ (Fin (N.widths ℓ.succ))) v (fun _ ↦ 0) j'.succ.castSucc = 0
              rw [Fin.lastCases_castSucc]
    have ha : ∀ ℓ : Fin k, redGateCoboundary N s η (.ra ℓ) = 0 := fun ℓ ↦ by
      rw [redGateCoboundary_ra]; simp [η]
    have hlast : redGateCoboundary N s η (.rw (Fin.last k)) = v := by
      cases k with
      | zero =>
          change redGateCoboundary N s η (.rw 0) = v
          rw [redGateCoboundary_rw_zero, mkReducedFreeCoords_rw]
          change Fin.lastCases (motive := fun ℓ : Fin 1 ↦
            EuclideanSpace ℝ (Fin (N.widths ℓ.succ))) v (fun _ ↦ 0) (Fin.last 0) = v
          rw [Fin.lastCases_last]
      | succ m =>
          change redGateCoboundary N s η (.rw (Fin.last m).succ) = v
          rw [redGateCoboundary_rw_succ, mkReducedFreeCoords_rw, mkReducedFreeCoords_ra]
          simp [Fin.lastCases_last]
    simp [h0, ha, hlast]
  rw [← h1, ContinuousLinearMap.adjoint_inner_right, h2]

/-- Filippov/Clarke conservative set-valued gradient field for `finalActEnergy`. -/
noncomputable def finalActFilippovField (x : FreeCoords N.widths) : Set (FreeCoords N.widths) :=
  {g | ∃ s : GatePattern N.widths, IsAdmissibleFinalGate x s ∧ g = finalActSmoothGrad N xIn φ s x}

theorem finalActFilippovField_def (x : FreeCoords N.widths) :
    finalActFilippovField N xIn φ x =
      {g | ∃ s : GatePattern N.widths,
        IsAdmissibleFinalGate x s ∧ g = finalActSmoothGrad N xIn φ s x} := by rfl

@[simp] theorem mem_finalActFilippovField_iff {x g : FreeCoords N.widths} :
    g ∈ finalActFilippovField N xIn φ x ↔
      ∃ s : GatePattern N.widths,
        IsAdmissibleFinalGate x s ∧ g = finalActSmoothGrad N xIn φ s x := Iff.rfl

/-- In the interior of an activation region (`∀ ℓ j, (x (.ew ℓ.castSucc)).ofLp j ≠ 0`),
`finalActFilippovField N xIn φ x` reduces to a singleton `{finalActSmoothGrad ...}`. -/
theorem finalActFilippovField_eq_singleton_of_ne_zero {x : FreeCoords N.widths}
    (hne : ∀ (ℓ : Fin k) (j : Fin (N.widths ℓ.castSucc.succ)),
      (x (.ew ℓ.castSucc)).ofLp j ≠ 0) :
    finalActFilippovField N xIn φ x =
      {finalActSmoothGrad N xIn φ
        (boolToGatePattern (patternOfPreAct fun ℓ ↦ x (.ew ℓ.castSucc))) x} := by
  have hadm : IsAdmissibleFinalGate x
      (boolToGatePattern (patternOfPreAct fun ℓ ↦ x (.ew ℓ.castSucc))) := fun ℓ j ↦ by
    rw [boolToGatePattern_apply, patternOfPreAct_apply]
    rcases lt_or_gt_of_ne (hne ℓ j) with hlt | hgt
    · simp [not_le.mpr hlt, hlt]
    · simp [hgt.le, hgt]
  ext g; simp only [mem_finalActFilippovField_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun hg ↦ ⟨_, hadm, hg⟩⟩
  rintro ⟨s, hs, rfl⟩
  congr 1; ext ℓ j
  have hs_mem := hs ℓ j
  rw [boolToGatePattern_apply, patternOfPreAct_apply]
  rcases lt_or_gt_of_ne (hne ℓ j) with hlt | hgt
  · rw [setValuedHeaviside_of_neg hlt, Set.mem_singleton_iff] at hs_mem
    simp [hs_mem, not_le.mpr hlt]
  · rw [setValuedHeaviside_of_pos hgt, Set.mem_singleton_iff] at hs_mem
    simp [hs_mem, hgt.le]

private lemma redGateCoboundary_affine (s₁ s₂ : GatePattern N.widths) {a b : ℝ} (hab : a + b = 1) :
    redGateCoboundary N (fun ℓ j ↦ a * s₁ ℓ j + b * s₂ ℓ j) =
      a • redGateCoboundary N s₁ + b • redGateCoboundary N s₂ := by
  ext ω e : 2
  cases e with
  | rw ℓ =>
      induction ℓ using Fin.cases with
      | zero =>
          simp only [add_apply, smul_apply, PiLp.add_apply, PiLp.smul_apply,
            redGateCoboundary_rw_zero]
          rw [← add_smul, hab, one_smul]
      | succ j =>
          simp only [add_apply, smul_apply, PiLp.add_apply, PiLp.smul_apply,
            redGateCoboundary_rw_succ]
          rw [← add_smul, hab, one_smul]
  | ra ℓ =>
      simp only [add_apply, smul_apply, PiLp.add_apply, PiLp.smul_apply, redGateCoboundary_ra]
      ext i
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gateLinear_apply]
      linear_combination -(ω (.ra ℓ)).ofLp i * hab

private lemma continuous_redGateCoboundary_adjoint_uncurry :
    Continuous (fun p : GatePattern N.widths × ReducedFreeCoords N.widths ↦
      (redGateCoboundary N p.1).adjoint p.2) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun e ↦
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_))
  let b : ReducedFreeCoords N.widths :=
    WithLp.toLp 2 fun e' ↦ if h : e' = e then h ▸ EuclideanSpace.single i (1 : ℝ) else 0
  have hcoord : ∀ p : GatePattern N.widths × ReducedFreeCoords N.widths,
      ((redGateCoboundary N p.1).adjoint p.2 e).ofLp i =
        inner ℝ (redGateCoboundary N p.1 b) p.2 := fun p ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply]
    have hsum : ∀ e' : ReducedEdge k, e' ≠ e →
        inner ℝ (b e') ((redGateCoboundary N p.1).adjoint p.2 e') = 0 := fun e' he' ↦ by
      simp [b, he']
    rw [Finset.sum_eq_single e (fun e' _ he' ↦ hsum e' he') (by simp)]
    have hbe : b e = EuclideanSpace.single i (1 : ℝ) := by simp [b]
    rw [hbe, EuclideanSpace.inner_single_left]
    simp
  have hb_cont : Continuous (fun s : GatePattern N.widths ↦ redGateCoboundary N s b) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun e' ↦ ?_)
    cases e' with
    | rw ℓ =>
        induction ℓ using Fin.cases with
        | zero => exact continuous_const.congr fun s ↦ (redGateCoboundary_rw_zero N s b).symm
        | succ j => exact continuous_const.congr fun s ↦ (redGateCoboundary_rw_succ N s b j).symm
    | ra ℓ =>
        refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_)
        have hcont_sℓ : Continuous fun s : GatePattern N.widths ↦ s ℓ j :=
          (continuous_apply j).comp
            (continuous_apply ℓ : Continuous fun q : GatePattern N.widths ↦ q ℓ)
        have hcont_j : Continuous (fun s : GatePattern N.widths ↦
            (b (.ra ℓ)).ofLp j - s ℓ j * (b (.rw ℓ.castSucc)).ofLp j) :=
          continuous_const.sub (hcont_sℓ.mul continuous_const)
        exact hcont_j.congr fun s ↦ by
          change _ = ((redGateCoboundary N s b) (.ra ℓ)).ofLp j
          rw [redGateCoboundary_ra, PiLp.sub_apply, gateLinear_apply]
  exact (Continuous.inner (hb_cont.comp continuous_fst) continuous_snd).congr
    fun p ↦ (hcoord p).symm

/-- Continuity of `finalActSmoothGrad N xIn φ s` for any fixed gate pattern `s`. -/
theorem continuous_finalActSmoothGrad {φ} (hφ : ContDiff ℝ 1 φ) (s : GatePattern N.widths) :
    Continuous (finalActSmoothGrad N xIn φ s) := by
  have h1 : Continuous (fun x : FreeCoords N.widths ↦
      joinFreeCoords ((redGateCoboundary N s).adjoint
        (finalActRedCoboundary N xIn (reducedPartCLM N.widths x))) 0) :=
    (continuous_joinFreeCoords_zero N.widths).comp ((redGateCoboundary N s).adjoint.continuous.comp
      ((continuous_finalActRedCoboundary N xIn).comp (reducedPartCLM N.widths).continuous))
  have heq : finalActSmoothGrad N xIn φ s = fun x ↦
      joinFreeCoords ((redGateCoboundary N s).adjoint
        (finalActRedCoboundary N xIn (reducedPartCLM N.widths x))) 0 + outputEdgeGrad φ x :=
    funext (finalActSmoothGrad_def N xIn φ s)
  rw [heq]; exact h1.add (continuous_outputEdgeGrad hφ)

/-- `finalActFilippovField N xIn φ` is a Marchaud set-valued map whenever `ContDiff ℝ 1 φ`. -/
theorem isMarchaudMap_finalActFilippovField {φ} (hφ : ContDiff ℝ 1 φ) :
    ODE.IsMarchaudMap (finalActFilippovField N xIn φ) := by
  let cube : Set (GatePattern N.widths) :=
    Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1
  have hcube_compact : IsCompact cube :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hgrad_cont : Continuous (fun p : FreeCoords N.widths × GatePattern N.widths ↦
      finalActSmoothGrad N xIn φ p.2 p.1) := by
    have h1 : Continuous (fun p : FreeCoords N.widths × GatePattern N.widths ↦
        joinFreeCoords ((redGateCoboundary N p.2).adjoint
          (finalActRedCoboundary N xIn (reducedPartCLM N.widths p.1))) 0) :=
      (continuous_joinFreeCoords_zero N.widths).comp
        ((continuous_redGateCoboundary_adjoint_uncurry N).comp
          (continuous_snd.prodMk ((continuous_finalActRedCoboundary N xIn).comp
            ((reducedPartCLM N.widths).continuous.comp continuous_fst))))
    have heq : (fun p : FreeCoords N.widths × GatePattern N.widths ↦
        finalActSmoothGrad N xIn φ p.2 p.1) = fun p ↦
        joinFreeCoords ((redGateCoboundary N p.2).adjoint
          (finalActRedCoboundary N xIn (reducedPartCLM N.widths p.1))) 0 +
          outputEdgeGrad φ p.1 := funext fun p ↦ finalActSmoothGrad_def N xIn φ p.2 p.1
    rw [heq]; exact h1.add ((continuous_outputEdgeGrad hφ).comp continuous_fst)
  rw [ODE.isMarchaudMap_iff]
  refine ⟨fun x ↦ ⟨_, _, isAdmissibleFinalGate_heaviside x, rfl⟩, ?_, ?_, ?_⟩
  · intro x g₁ hg₁ g₂ hg₂ a b ha hb hab
    obtain ⟨s₁, hs₁, rfl⟩ := hg₁
    obtain ⟨s₂, hs₂, rfl⟩ := hg₂
    refine ⟨fun ℓ j ↦ a * s₁ ℓ j + b * s₂ ℓ j, fun ℓ j ↦
      isMarchaudMap_setValuedHeaviside.convex _ (hs₁ ℓ j) (hs₂ ℓ j) ha hb hab, ?_⟩
    rw [finalActSmoothGrad_def, finalActSmoothGrad_def, finalActSmoothGrad_def,
      redGateCoboundary_affine N s₁ s₂ hab, map_add, map_smul, map_smul]
    ext e : 1; cases e with
    | ew ℓ =>
        simp only [PiLp.add_apply, PiLp.smul_apply, joinFreeCoords_ew, add_apply, smul_apply]
        rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
    | ea ℓ =>
        simp only [PiLp.add_apply, PiLp.smul_apply, joinFreeCoords_ea, add_apply, smul_apply,
          outputEdgeGrad_ea, add_zero]
    | ey =>
        simp only [PiLp.add_apply, PiLp.smul_apply, joinFreeCoords_ey, zero_add]
        rw [← add_smul, hab, one_smul]
  · rw [ODE.hasClosedGraphSetValued_iff, ← isSeqClosed_iff_isClosed]
    rintro q q₀ hq hlim
    have hx_lim := continuous_fst.continuousAt.tendsto.comp hlim
    have hg_lim := continuous_snd.continuousAt.tendsto.comp hlim
    choose s hs hsg using fun n ↦ (mem_finalActFilippovField_iff N xIn φ).mp (hq n)
    obtain ⟨s₀, hs₀_cube, ψ, hψ_mono, hs_lim⟩ :=
      hcube_compact.tendsto_subseq fun n ℓ _ j _ ↦
        (isGateInIcc_def _).mp (isGateInIcc_of_isAdmissibleFinalGate (hs n)) ℓ j
    have hψ := hψ_mono.tendsto_atTop
    have hs₀_adm : IsAdmissibleFinalGate q₀.1 s₀ := fun ℓ j ↦ by
      refine mem_setValuedHeaviside_iff.mpr ⟨hs₀_cube ℓ (Set.mem_univ _) j (Set.mem_univ _), ?_⟩
      have hz_lim : Tendsto (fun n ↦ ((q (ψ n)).1 (.ew ℓ.castSucc)).ofLp j) atTop
          (𝓝 ((q₀.1 (.ew ℓ.castSucc)).ofLp j)) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
          (PiLp.proj (𝕜 := ℝ) 2 (edgeStalk N.widths) (.ew ℓ.castSucc)).continuous
          ).continuousAt.tendsto.comp (hx_lim.comp hψ)
      have hsj_lim : Tendsto (fun n ↦ s (ψ n) ℓ j) atTop (𝓝 (s₀ ℓ j)) :=
        ((continuous_apply j).comp
          (continuous_apply ℓ : Continuous fun t : GatePattern N.widths ↦ t ℓ)
          ).continuousAt.tendsto.comp hs_lim
      exact tendsto_nhds_unique
        ((hsj_lim.mul hz_lim).congr fun n ↦ (mem_setValuedHeaviside_iff.mp (hs (ψ n) ℓ j)).2)
        (continuous_reluScalar.continuousAt.tendsto.comp hz_lim)
    have hlim_g := hgrad_cont.continuousAt.tendsto.comp ((hx_lim.comp hψ).prodMk_nhds hs_lim)
    exact (mem_finalActFilippovField_iff N xIn φ).mpr ⟨s₀, hs₀_adm,
      tendsto_nhds_unique (hg_lim.comp hψ) (hlim_g.congr fun n ↦ (hsg (ψ n)).symm)⟩
  · rw [ODE.isLocallyBoundedSetValued_iff]
    intro x₀
    obtain ⟨M, hM⟩ := ((isCompact_closedBall x₀ 1).prod hcube_compact).exists_bound_of_continuousOn
      hgrad_cont.continuousOn
    refine ⟨Metric.closedBall x₀ 1, Metric.closedBall_mem_nhds x₀ zero_lt_one, M,
      fun y hy g hg ↦ ?_⟩
    obtain ⟨s, hs, rfl⟩ := (mem_finalActFilippovField_iff N xIn φ).mp hg
    exact hM (y, s) ⟨hy, fun ℓ _ j _ ↦
      (isGateInIcc_def _).mp (isGateInIcc_of_isAdmissibleFinalGate hs) ℓ j⟩

/-- `finalActFilippovField N xIn φ` is a Bolte–Pauwels conservative set-valued field for
`finalActEnergy N xIn φ` whenever `ContDiff ℝ 1 φ`. -/
theorem isConservativeField_finalActEnergy {φ} (hφ : ContDiff ℝ 1 φ) :
    ODE.IsConservativeField (finalActEnergy N xIn φ) (finalActFilippovField N xIn φ) := by
  let WSpace := PiLp 2 (fun ℓ : Fin (k + 1) ↦ EuclideanSpace ℝ (Fin (N.widths ℓ.succ)))
  let weightLin : FreeCoords N.widths →L[ℝ] WSpace :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ WithLp.toLp 2 (Fin.cases (x (.ew 0))
          (fun j ↦ x (.ew j.succ) - toEuclideanLinear (N.weights j.succ) (x (.ea j))))
        map_add' := fun x y ↦ by
          ext ℓ : 1; simp only [PiLp.add_apply]
          induction ℓ using Fin.cases with
          | zero => rfl
          | succ j =>
              change (x (.ew j.succ) + y (.ew j.succ)) -
                  toEuclideanLinear (N.weights j.succ) (x (.ea j) + y (.ea j)) =
                (x (.ew j.succ) - toEuclideanLinear (N.weights j.succ) (x (.ea j))) +
                  (y (.ew j.succ) - toEuclideanLinear (N.weights j.succ) (y (.ea j)))
              rw [map_add]; abel
        map_smul' := fun r x ↦ by
          ext ℓ : 1; simp only [PiLp.smul_apply]
          induction ℓ using Fin.cases with
          | zero => rfl
          | succ j =>
              change r • x (.ew j.succ) -
                  toEuclideanLinear (N.weights j.succ) (r • x (.ea j)) =
                r • (x (.ew j.succ) - toEuclideanLinear (N.weights j.succ) (x (.ea j)))
              rw [map_smul, smul_sub] }
  let weightConst : WSpace :=
    WithLp.toLp 2 (Fin.cases (WithLp.toLp 2 (N.weights 0 *ᵥ xIn.ofLp) + N.biases 0)
      (fun j ↦ N.biases j.succ))
  have hweight_res : ∀ (x : FreeCoords N.widths) (ℓ : Fin (k + 1)),
      (weightLin x - weightConst) ℓ =
        finalActRedCoboundary N xIn (reducedPartCLM N.widths x) (.rw ℓ) := fun x ↦ by
    intro ℓ; induction ℓ using Fin.cases with
    | zero =>
        change x (.ew 0) - (WithLp.toLp 2 (N.weights 0 *ᵥ xIn.ofLp) + N.biases 0) = _
        rw [finalActRedCoboundary_rw_zero, reducedPartCLM_rw]
    | succ j =>
        change (x (.ew j.succ) - toEuclideanLinear (N.weights j.succ) (x (.ea j))) -
          N.biases j.succ = _
        rw [finalActRedCoboundary_rw_succ, reducedPartCLM_rw, reducedPartCLM_ra]
        ext i; simp [sub_sub]
  have hweight_lin : ∀ (v : FreeCoords N.widths) (s : GatePattern N.widths) (ℓ : Fin (k + 1)),
      weightLin v ℓ = redGateCoboundary N s (reducedPartCLM N.widths v) (.rw ℓ) := fun v s ℓ ↦ by
    induction ℓ using Fin.cases with
    | zero => change v (.ew 0) = _; rw [redGateCoboundary_rw_zero, reducedPartCLM_rw]
    | succ j =>
        change v (.ew j.succ) - toEuclideanLinear (N.weights j.succ) (v (.ea j)) = _
        rw [redGateCoboundary_rw_succ, reducedPartCLM_rw, reducedPartCLM_ra]; ext i; simp
  have hW_cons : ODE.IsConservativeField
      (fun x : FreeCoords N.widths ↦ (1 / 2 : ℝ) * ‖weightLin x - weightConst‖ ^ 2)
      (fun x ↦ {weightLin.adjoint (weightLin x - weightConst)}) := by
    refine ODE.isConservativeField_of_hasGradientAt (fun x ↦ ?_)
      (weightLin.adjoint.continuous.comp (weightLin.continuous.sub continuous_const))
    rw [hasGradientAt_iff_hasFDerivAt]
    refine ((hasGradientAt_half_norm_sq (weightLin x - weightConst)).hasFDerivAt.comp x
      (weightLin.hasFDerivAt.sub_const weightConst)).congr_fderiv ?_
    ext h; simp [ContinuousLinearMap.adjoint_inner_left]
  let PairIdx := Σ ℓ : Fin k, Fin (N.widths ℓ.castSucc.succ)
  let pairProj (p : PairIdx) : FreeCoords N.widths →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun x ↦ WithLp.toLp 2 ![(x (.ew p.1.castSucc)).ofLp p.2, (x (.ea p.1)).ofLp p.2]
        map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp }
  have hAct_cons : ODE.IsConservativeField
      (fun x : FreeCoords N.widths ↦ ∑ p : PairIdx, reluEdgePairEnergy (pairProj p x))
      (fun x ↦ {g | ∃ c : PairIdx → FreeCoords N.widths,
        (∀ p : PairIdx, c p ∈ (pairProj p).adjoint '' reluEdgePairField (pairProj p x)) ∧
        g = ∑ p : PairIdx, c p}) := by
    convert isConservativeField_finset_sum (Finset.univ : Finset PairIdx)
      (fun p x ↦ reluEdgePairEnergy (pairProj p x))
      (fun p x ↦ (pairProj p).adjoint '' reluEdgePairField (pairProj p x))
      (fun p _ ↦ isConservativeField_comp_clm isConservativeField_reluEdgePairEnergy (pairProj p))
    simp only [Finset.mem_univ, forall_true_left]
  have hE_eq : finalActEnergy N xIn φ = fun x ↦
      (((1 / 2 : ℝ) * ‖weightLin x - weightConst‖ ^ 2 +
        ∑ p : PairIdx, reluEdgePairEnergy (pairProj p x)) +
        outputEdgePotential φ (x (.ew (Fin.last k))) (x .ey)) := by
    ext x; rw [finalActEnergy_def]; congr 1
    rw [PiLp.norm_sq_eq_of_L2, sum_reducedEdge_fa, mul_add]
    congr 1
    · rw [PiLp.norm_sq_eq_of_L2]; congr 1
      exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [hweight_res x ℓ]
    · rw [Fintype.sum_sigma, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [finalActRedCoboundary_ra, reducedPartCLM_ra, reducedPartCLM_rw, EuclideanSpace.norm_sq_eq,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [reluEdgePairEnergy_def, pairProj, LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk, PiLp.sub_apply, reluVec_apply, Real.norm_eq_abs, sq_abs]
      change (1 / 2 : ℝ) * ((x (.ea ℓ)).ofLp j - reluScalar ((x (.ew ℓ.castSucc)).ofLp j)) ^ 2 =
        (1 / 2 : ℝ) * (reluScalar ((x (.ew ℓ.castSucc)).ofLp j) - (x (.ea ℓ)).ofLp j) ^ 2; ring
  rw [hE_eq]
  refine ((hW_cons.add hAct_cons).add (isConservativeField_outputEdgePotential hφ)).mono
    fun x g hg ↦ ?_
  obtain ⟨s, hs, rfl⟩ := (mem_finalActFilippovField_iff N xIn φ).mp hg
  let gp : PairIdx → EuclideanSpace ℝ (Fin 2) := fun p ↦
    WithLp.toLp 2
      ![s p.1 p.2 * (reluScalar ((x (.ew p.1.castSucc)).ofLp p.2) - (x (.ea p.1)).ofLp p.2),
        (x (.ea p.1)).ofLp p.2 - reluScalar ((x (.ew p.1.castSucc)).ofLp p.2)]
  have hgp : ∀ p : PairIdx, gp p ∈ reluEdgePairField (pairProj p x) := fun p ↦
    mem_reluEdgePairField_iff.mpr ⟨s p.1 p.2, hs p.1 p.2, rfl, rfl⟩
  have hsplit : joinFreeCoords ((redGateCoboundary N s).adjoint
      (finalActRedCoboundary N xIn (reducedPartCLM N.widths x))) 0 =
      weightLin.adjoint (weightLin x - weightConst) +
        ∑ p : PairIdx, (pairProj p).adjoint (gp p) := by
    refine ext_inner_left ℝ fun v ↦ ?_
    rw [inner_add_right, ContinuousLinearMap.adjoint_inner_right, inner_sum,
      show inner ℝ v (joinFreeCoords ((redGateCoboundary N s).adjoint
          (finalActRedCoboundary N xIn (reducedPartCLM N.widths x))) 0) =
        inner ℝ (reducedPartCLM N.widths v) ((redGateCoboundary N s).adjoint
          (finalActRedCoboundary N xIn (reducedPartCLM N.widths x))) by
        rw [PiLp.inner_apply, PiLp.inner_apply, sum_neuralEdge_fa, sum_reducedEdge_fa]; simp,
      ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, sum_reducedEdge_fa]
    congr 1
    · rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [hweight_lin v s ℓ, hweight_res x ℓ]
    · rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial, redGateCoboundary_ra, finalActRedCoboundary_ra,
        reducedPartCLM_ra, reducedPartCLM_rw, PiLp.sub_apply, gateLinear_apply, reluVec_apply,
        pairProj, gp, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_toLp]
      ring
  rw [finalActSmoothGrad_def, hsplit]
  exact Set.mem_add.mpr ⟨_, Set.mem_add.mpr ⟨_, Set.mem_singleton _, _,
    ⟨fun p ↦ (pairProj p).adjoint (gp p), fun p ↦ ⟨gp p, hgp p, rfl⟩, rfl⟩, rfl⟩,
    outputEdgeGrad φ x, Set.mem_singleton _, rfl⟩

/-- **Unique Clarke critical point**: `0 ∈ finalActFilippovField N xIn φ x` iff
`x = finalActFixedPoint N xIn φ`. -/
theorem zero_mem_finalActFilippovField_iff (x : FreeCoords N.widths) :
    (0 : FreeCoords N.widths) ∈ finalActFilippovField N xIn φ x ↔
      x = finalActFixedPoint N xIn φ := by
  constructor
  · intro h0
    obtain ⟨s, _, hgrad⟩ := (mem_finalActFilippovField_iff N xIn φ).mp h0
    have hey_eq : x .ey = φ (x (.ew (Fin.last k))) := by
      have h := congrArg (fun v : FreeCoords N.widths ↦ v .ey) hgrad.symm
      rw [finalActSmoothGrad_ey, PiLp.zero_apply, sub_eq_zero] at h; exact h
    have hout0 : outputEdgeGrad φ x = 0 := outputEdgeGrad_eq_zero_of_eq φ hey_eq
    rw [finalActSmoothGrad_def, hout0, add_zero] at hgrad
    have hadj0 : (redGateCoboundary N s).adjoint
        (finalActRedCoboundary N xIn (reducedPartCLM N.widths x)) = 0 := by
      ext e : 1; cases e with
      | rw ℓ =>
          simpa [PiLp.zero_apply] using congrArg (fun v : FreeCoords N.widths ↦ v (.ew ℓ))
            hgrad.symm
      | ra ℓ =>
          simpa [PiLp.zero_apply] using congrArg (fun v : FreeCoords N.widths ↦ v (.ea ℓ))
            hgrad.symm
    have hδ0 : finalActRedCoboundary N xIn (reducedPartCLM N.widths x) = 0 := by
      set δ := finalActRedCoboundary N xIn (reducedPartCLM N.widths x)
      obtain ⟨v, hv⟩ := (redGateCoboundary_bijective N s).2 δ
      refine (inner_self_eq_zero (𝕜 := ℝ)).mp ?_
      calc inner ℝ δ δ
          = inner ℝ (redGateCoboundary N s v) δ := by rw [hv]
        _ = inner ℝ v ((redGateCoboundary N s).adjoint δ) :=
            (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
        _ = 0 := by rw [hadj0, inner_zero_right]
    exact (finalActEnergy_eq_zero_iff N xIn φ x).mp (by
      rw [finalActEnergy_def, hδ0, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add,
        outputEdgePotential_eq_zero_iff]; exact hey_eq)
  · rintro rfl
    refine (mem_finalActFilippovField_iff N xIn φ).mpr ⟨_, isAdmissibleFinalGate_heaviside _, ?_⟩
    have hey_eq : finalActFixedPoint N xIn φ .ey =
        φ (finalActFixedPoint N xIn φ (.ew (Fin.last k))) := by
      rw [finalActFixedPoint_ey, finalActFixedPoint_ew, ReLUNetwork.forwardEval_eq,
        ReLUNetwork.forwardPreOut_eq]
    rw [finalActSmoothGrad_def, reducedPartCLM_finalActFixedPoint,
      (finalActRedCoboundary_eq_zero_iff N xIn _).mpr rfl, map_zero,
      outputEdgeGrad_eq_zero_of_eq φ hey_eq, add_zero]
    ext e : 1; cases e <;> simp [PiLp.zero_apply]

end FilippovFieldAndCriticalPoints

/-! ## 4. Theorem 4.2 (`thm:final`) and Concrete Instantiations -/

section FinalActivationConvergence

variable {k : ℕ} (N : ReLUNetwork k) (xIn : EuclideanSpace ℝ (Fin (N.widths 0)))

/-- **Theorem 4.2 (`thm:final`) — Convergence with nonlinear final activation**:
for any `k`-hidden-layer ReLU network `N`, input `xIn`, `C¹` final activation `φ` with at most
linear growth, and rate `α > 0`:
1. From every initial condition `x₀`, there exists a global Filippov solution `γ` of
   `γ̇ ∈ -α • finalActFilippovField N xIn φ γ` with `γ 0 = x₀`, monotone energy trapping
   `finalActEnergy (γ t) ≤ finalActEnergy x₀`, and convergence `γ t → finalActFixedPoint N xIn φ`.
2. Every global Filippov solution `γ` converges to `finalActFixedPoint N xIn φ`, whose `.ey` stalk
   recovers the standard forward pass `N.forwardEval φ xIn`.
3. When the forward-pass equilibrium lies in the interior of an activation region
   (`∀ ℓ j, (N.layerPreAct xIn ℓ.castSucc).ofLp j ≠ 0`), every global solution `γ` eventually
   enters and stays in that region (`∀ t ≥ T`), where `finalActFilippovField` is a singleton and
   `γ` satisfies the smooth ODE `eq:final-dynamics` classically for all `t > T`. -/
theorem final_activation_convergence
    {φ : EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))) →
      EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1))))}
    (hφ_c1 : ContDiff ℝ 1 φ) (hφ_grow : HasAtMostLinearGrowth φ)
    {α : ℝ} (hα : 0 < α) :
    (∀ x₀ : FreeCoords N.widths,
      ∃ γ : ℝ → FreeCoords N.widths,
        γ 0 = x₀ ∧
        ODE.IsDiffInclusionSol (fun x ↦ α • finalActFilippovField N xIn φ x) γ ∧
        (∀ t ≥ 0, finalActEnergy N xIn φ (γ t) ≤ finalActEnergy N xIn φ x₀) ∧
        Tendsto γ atTop (𝓝 (finalActFixedPoint N xIn φ))) ∧
    (∀ γ : ℝ → FreeCoords N.widths,
      ODE.IsDiffInclusionSol (fun x ↦ α • finalActFilippovField N xIn φ x) γ →
      Tendsto γ atTop (𝓝 (finalActFixedPoint N xIn φ)) ∧
        Tendsto (fun t ↦ γ t .ey) atTop (𝓝 (N.forwardEval φ xIn))) ∧
    ((∀ (ℓ : Fin k) (j : Fin (N.widths ℓ.castSucc.succ)),
        (N.layerPreAct xIn ℓ.castSucc).ofLp j ≠ 0) →
      ∀ γ : ℝ → FreeCoords N.widths,
        ODE.IsDiffInclusionSol (fun x ↦ α • finalActFilippovField N xIn φ x) γ →
        let σStar := patternOfPreAct fun ℓ ↦ N.layerPreAct xIn ℓ.castSucc
        ∃ T ≥ (0 : ℝ),
          (∀ t ≥ T, patternOfPreAct (fun ℓ ↦ γ t (.ew ℓ.castSucc)) = σStar ∧
            finalActFilippovField N xIn φ (γ t) =
              {finalActSmoothGrad N xIn φ (boolToGatePattern σStar) (γ t)}) ∧
          ∀ t > T, HasDerivAt γ
            (-(α • finalActSmoothGrad N xIn φ (boolToGatePattern σStar) (γ t))) t) := by
  have hmar := isMarchaudMap_finalActFilippovField N xIn hφ_c1
  have hcont := continuous_finalActEnergy N xIn hφ_c1.continuous
  have hcons := isConservativeField_finalActEnergy N xIn hφ_c1
  have hconv_all : ∀ γ : ℝ → FreeCoords N.widths,
      ODE.IsDiffInclusionSol (fun x ↦ α • finalActFilippovField N xIn φ x) γ →
      Tendsto γ atTop (𝓝 (finalActFixedPoint N xIn φ)) := fun γ hγ ↦
    ODE.tendsto_of_isConservativeField_unique_zero hmar hcont hcons hα hγ
      (isCompact_sublevel_finalActEnergy N xIn hφ_c1.continuous hφ_grow
        (finalActEnergy N xIn φ (γ 0)))
      (ODE.le_init_of_isConservativeField hmar.isLocallyBounded hcons hα hγ)
      (fun y _ h0 ↦ (zero_mem_finalActFilippovField_iff N xIn φ y).mp h0)
  refine ⟨fun x₀ ↦ ?_, fun γ hγ ↦ ?_, fun hgen γ hγ ↦ ?_⟩
  · exact ODE.exists_isDiffInclusionSol_and_tendsto_of_isCompact_sublevel hmar hcont hcons hα
      (isCompact_sublevel_finalActEnergy N xIn hφ_c1.continuous hφ_grow
        (finalActEnergy N xIn φ x₀))
      (fun y _ h0 ↦ (zero_mem_finalActFilippovField_iff N xIn φ y).mp h0)
  · have hlim := hconv_all γ hγ
    refine ⟨hlim, ?_⟩
    rw [← finalActFixedPoint_ey N xIn φ]
    exact ((PiLp.proj (𝕜 := ℝ) 2 (edgeStalk N.widths) .ey).continuous.continuousAt.tendsto.comp
      hlim).congr fun _ ↦ rfl
  · dsimp only
    let xStar := finalActFixedPoint N xIn φ
    let σStar := patternOfPreAct fun ℓ ↦ N.layerPreAct xIn ℓ.castSucc
    let U : Set (FreeCoords N.widths) :=
      ⋂ (ℓ : Fin k), ⋂ (j : Fin (N.widths ℓ.castSucc.succ)),
        {x : FreeCoords N.widths |
          if σStar ℓ j then 0 < (x (.ew ℓ.castSucc)).ofLp j
          else (x (.ew ℓ.castSucc)).ofLp j < 0}
    have hU_open : IsOpen U := isOpen_iInter_of_finite fun ℓ ↦ isOpen_iInter_of_finite fun j ↦ by
      have hproj : Continuous (fun x : FreeCoords N.widths ↦ (x (.ew ℓ.castSucc)).ofLp j) :=
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
          (PiLp.proj (𝕜 := ℝ) 2 (edgeStalk N.widths) (.ew ℓ.castSucc)).continuous
      cases h : σStar ℓ j
      · simpa [h] using isOpen_lt hproj continuous_const
      · simpa [h] using isOpen_lt continuous_const hproj
    have hU_prop : ∀ x ∈ U, patternOfPreAct (fun ℓ ↦ x (.ew ℓ.castSucc)) = σStar ∧
        ∀ (ℓ : Fin k) (j : Fin (N.widths ℓ.castSucc.succ)), (x (.ew ℓ.castSucc)).ofLp j ≠ 0 :=
      fun x hx ↦ ⟨by
        ext ℓ j
        have hmem := Set.mem_iInter.mp (Set.mem_iInter.mp hx ℓ) j
        simp only [Set.mem_ofPred_eq] at hmem
        cases hσ : σStar ℓ j <;> simp only [hσ, ↓reduceIte] at hmem
        · simp [patternOfPreAct_apply, not_le.mpr hmem]
        · simp [patternOfPreAct_apply, hmem.le],
        fun ℓ j ↦ by
          have hmem := Set.mem_iInter.mp (Set.mem_iInter.mp hx ℓ) j
          simp only [Set.mem_ofPred_eq] at hmem
          cases hσ : σStar ℓ j <;> simp only [hσ, ↓reduceIte] at hmem
          · exact hmem.ne
          · exact hmem.ne'⟩
    have hxStar_U : xStar ∈ U := by
      simp only [U, Set.mem_iInter, Set.mem_ofPred_eq, xStar, finalActFixedPoint_ew]
      intro ℓ j
      rcases lt_or_gt_of_ne (hgen ℓ j) with hlt | hgt
      · simp [σStar, patternOfPreAct_apply, not_le.mpr hlt, hlt]
      · simp [σStar, patternOfPreAct_apply, hgt.le, hgt]
    obtain ⟨T₀, hT₀⟩ :=
      eventually_atTop.mp ((hconv_all γ hγ).eventually (hU_open.mem_nhds hxStar_U))
    refine ⟨max 0 T₀, le_max_left 0 T₀, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · obtain ⟨hpat, hne_t⟩ := hU_prop (γ t) (hT₀ t ((le_max_right 0 T₀).trans ht))
      exact ⟨hpat, by rw [finalActFilippovField_eq_singleton_of_ne_zero N xIn φ hne_t, hpat]⟩
    · let T := max 0 T₀
      have hT0 : 0 ≤ T := le_max_left 0 T₀
      have hT1 : 0 < t + 1 := by linarith
      obtain ⟨hγ_cont, hγ_on⟩ := ODE.isDiffInclusionSol_iff.mp hγ
      obtain ⟨v, hv, hrep, hae⟩ := hγ_on (t + 1) hT1
      let F : FreeCoords N.widths → FreeCoords N.widths :=
        fun x ↦ -(α • finalActSmoothGrad N xIn φ (boolToGatePattern σStar) x)
      have hF_cont : Continuous F :=
        ((continuous_finalActSmoothGrad N xIn hφ_c1 (boolToGatePattern σStar)).const_smul α).neg
      have hae_eq : ∀ᵐ s ∂(volume.restrict (Set.Icc T (t + 1))), v s = F (γ s) := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_left hT0) hae,
          ae_restrict_mem measurableSet_Icc] with s hs hsmem
        obtain ⟨hpat_s, hne_s⟩ := hU_prop (γ s) (hT₀ s ((le_max_right 0 T₀).trans hsmem.1))
        rw [finalActFilippovField_eq_singleton_of_ne_zero N xIn φ hne_s, hpat_s,
          Set.smul_set_singleton, Set.mem_singleton_iff] at hs
        exact neg_eq_iff_eq_neg.mp hs
      have hrep_T : ∀ s ∈ Set.Icc T (t + 1), γ s = γ T + ∫ u in T..s, F (γ u) := fun s hs ↦ by
        have hv0T : IntervalIntegrable v volume 0 T :=
          hv.mono_set (by
            rw [uIcc_of_le hT0, uIcc_of_le hT1.le]; exact Set.Icc_subset_Icc_right (by linarith))
        have hvTs : IntervalIntegrable v volume T s :=
          hv.mono_set (by
            rw [uIcc_of_le hs.1, uIcc_of_le hT1.le]; exact Set.Icc_subset_Icc hT0 hs.2)
        have hcongr : ∫ u in T..s, v u = ∫ u in T..s, F (γ u) := by
          refine intervalIntegral.integral_congr_ae ?_
          rw [ae_restrict_iff' measurableSet_Icc] at hae_eq
          filter_upwards [hae_eq] with u hu humem
          rw [uIoc_of_le hs.1] at humem
          exact hu ⟨humem.1.le, humem.2.trans hs.2⟩
        rw [hrep s ⟨hT0.trans hs.1, hs.2⟩, hrep T ⟨hT0, by linarith⟩,
          ← intervalIntegral.integral_add_adjacent_intervals hv0T hvTs, hcongr, add_assoc]
      have hFγ_cont : ContinuousOn (fun u ↦ F (γ u)) (Set.Icc T (t + 1)) :=
        hF_cont.comp_continuousOn (hγ_cont.mono fun u hu ↦ hT0.trans hu.1)
      have hint_F : IntervalIntegrable (fun u ↦ F (γ u)) volume T t :=
        (hFγ_cont.mono (by
          rw [uIcc_of_le ht.le]; exact Set.Icc_subset_Icc_right (by linarith))).intervalIntegrable
      have hd : HasDerivAt (fun s ↦ γ T + ∫ u in T..s, F (γ u)) (F (γ t)) t := by
        simpa using (intervalIntegral.integral_hasDerivAt_right hint_F
          ((hFγ_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t
            ⟨ht, by linarith⟩)
          (hFγ_cont.continuousAt (Icc_mem_nhds ht (by linarith)))).const_add (γ T)
      exact hd.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds ht (by linarith)) fun s hs ↦
          hrep_T s ⟨hs.1.le, hs.2.le⟩)

/-- Corollary of `final_activation_convergence` for bounded `C¹` final activations. -/
theorem final_activation_convergence_of_isBoundedMap
    {φ : EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1)))) →
      EuclideanSpace ℝ (Fin (N.widths (Fin.last (k + 1))))}
    (hφ_c1 : ContDiff ℝ 1 φ) (hφ_bdd : IsBoundedMap φ) {α : ℝ} (hα : 0 < α) :
    (∀ x₀ : FreeCoords N.widths,
      ∃ γ : ℝ → FreeCoords N.widths,
        γ 0 = x₀ ∧
        ODE.IsDiffInclusionSol (fun x ↦ α • finalActFilippovField N xIn φ x) γ ∧
        (∀ t ≥ 0, finalActEnergy N xIn φ (γ t) ≤ finalActEnergy N xIn φ x₀) ∧
        Tendsto γ atTop (𝓝 (finalActFixedPoint N xIn φ))) ∧
    (∀ γ : ℝ → FreeCoords N.widths,
      ODE.IsDiffInclusionSol (fun x ↦ α • finalActFilippovField N xIn φ x) γ →
      Tendsto γ atTop (𝓝 (finalActFixedPoint N xIn φ)) ∧
        Tendsto (fun t ↦ γ t .ey) atTop (𝓝 (N.forwardEval φ xIn))) :=
  let ⟨h1, h2, _⟩ := final_activation_convergence N xIn hφ_c1
    (hasAtMostLinearGrowth_of_isBoundedMap hφ_bdd) hα
  ⟨h1, h2⟩

/-- Specialization of Theorem 4.2 (`thm:final`) to coordinatewise sigmoid (`sigmoidVec`). -/
theorem final_activation_convergence_sigmoidVec {α : ℝ} (hα : 0 < α) :
    (∀ x₀ : FreeCoords N.widths,
      ∃ γ : ℝ → FreeCoords N.widths,
        γ 0 = x₀ ∧
        ODE.IsDiffInclusionSol (fun x ↦ α • finalActFilippovField N xIn sigmoidVec x) γ ∧
        (∀ t ≥ 0, finalActEnergy N xIn sigmoidVec (γ t) ≤ finalActEnergy N xIn sigmoidVec x₀) ∧
        Tendsto γ atTop (𝓝 (finalActFixedPoint N xIn sigmoidVec))) ∧
    (∀ γ : ℝ → FreeCoords N.widths,
      ODE.IsDiffInclusionSol (fun x ↦ α • finalActFilippovField N xIn sigmoidVec x) γ →
      Tendsto γ atTop (𝓝 (finalActFixedPoint N xIn sigmoidVec)) ∧
        Tendsto (fun t ↦ γ t .ey) atTop (𝓝 (N.forwardEval sigmoidVec xIn))) :=
  final_activation_convergence_of_isBoundedMap N xIn contDiff_sigmoidVec isBoundedMap_sigmoidVec hα

/-- Specialization of Theorem 4.2 (`thm:final`) to coordinatewise hyperbolic tangent (`tanhVec`). -/
theorem final_activation_convergence_tanhVec {α : ℝ} (hα : 0 < α) :
    (∀ x₀ : FreeCoords N.widths,
      ∃ γ : ℝ → FreeCoords N.widths,
        γ 0 = x₀ ∧
        ODE.IsDiffInclusionSol (fun x ↦ α • finalActFilippovField N xIn tanhVec x) γ ∧
        (∀ t ≥ 0, finalActEnergy N xIn tanhVec (γ t) ≤ finalActEnergy N xIn tanhVec x₀) ∧
        Tendsto γ atTop (𝓝 (finalActFixedPoint N xIn tanhVec))) ∧
    (∀ γ : ℝ → FreeCoords N.widths,
      ODE.IsDiffInclusionSol (fun x ↦ α • finalActFilippovField N xIn tanhVec x) γ →
      Tendsto γ atTop (𝓝 (finalActFixedPoint N xIn tanhVec)) ∧
        Tendsto (fun t ↦ γ t .ey) atTop (𝓝 (N.forwardEval tanhVec xIn))) :=
  final_activation_convergence_of_isBoundedMap N xIn contDiff_tanhVec isBoundedMap_tanhVec hα

/-- Specialization of Theorem 4.2 (`thm:final`) to softmax (`softmaxVec`). -/
theorem final_activation_convergence_softmaxVec {α : ℝ} (hα : 0 < α) :
    (∀ x₀ : FreeCoords N.widths,
      ∃ γ : ℝ → FreeCoords N.widths,
        γ 0 = x₀ ∧
        ODE.IsDiffInclusionSol (fun x ↦ α • finalActFilippovField N xIn softmaxVec x) γ ∧
        (∀ t ≥ 0, finalActEnergy N xIn softmaxVec (γ t) ≤ finalActEnergy N xIn softmaxVec x₀) ∧
        Tendsto γ atTop (𝓝 (finalActFixedPoint N xIn softmaxVec))) ∧
    (∀ γ : ℝ → FreeCoords N.widths,
      ODE.IsDiffInclusionSol (fun x ↦ α • finalActFilippovField N xIn softmaxVec x) γ →
      Tendsto γ atTop (𝓝 (finalActFixedPoint N xIn softmaxVec)) ∧
        Tendsto (fun t ↦ γ t .ey) atTop (𝓝 (N.forwardEval softmaxVec xIn))) :=
  final_activation_convergence_of_isBoundedMap N xIn contDiff_softmaxVec isBoundedMap_softmaxVec hα

end FinalActivationConvergence

/-- Concrete `k = 1` non-vacuity witness for Theorem 4.2 (`thm:final`) with `sigmoidVec`:
identity-weight single-hidden-layer ReLU network on `xIn = 1` has strictly positive hidden
pre-activation `(N.layerPreAct xIn 0).ofLp 0 = 1 ≠ 0`, and admits a global Filippov solution
from `0` converging to `finalActFixedPoint` with eventual classical smooth ODE dynamics. -/
theorem final_activation_convergence_witness_k1_sigmoid :
    ∃ (N : ReLUNetwork 1) (xIn : EuclideanSpace ℝ (Fin (N.widths 0)))
      (γ : ℝ → FreeCoords N.widths) (T : ℝ),
      (∀ (ℓ : Fin 1) (j : Fin (N.widths ℓ.castSucc.succ)),
        (N.layerPreAct xIn ℓ.castSucc).ofLp j ≠ 0) ∧
      γ 0 = 0 ∧
      ODE.IsDiffInclusionSol (fun x ↦ (1 : ℝ) • finalActFilippovField N xIn sigmoidVec x) γ ∧
      Tendsto γ atTop (𝓝 (finalActFixedPoint N xIn sigmoidVec)) ∧
      Tendsto (fun t ↦ γ t .ey) atTop (𝓝 (N.forwardEval sigmoidVec xIn)) ∧
      0 ≤ T ∧
      ∀ t > T, HasDerivAt γ
        (-((1 : ℝ) • finalActSmoothGrad N xIn sigmoidVec
          (boolToGatePattern (patternOfPreAct fun ℓ ↦ N.layerPreAct xIn ℓ.castSucc)) (γ t))) t := by
  let N : ReLUNetwork 1 :=
    { widths := fun _ ↦ 1
      weights := fun _ ↦ 1
      biases := fun _ ↦ 0 }
  let xIn : EuclideanSpace ℝ (Fin (N.widths 0)) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hgen : ∀ (ℓ : Fin 1) (j : Fin (N.widths ℓ.castSucc.succ)),
      (N.layerPreAct xIn ℓ.castSucc).ofLp j ≠ 0 := by
    intro ℓ j; fin_cases ℓ; fin_cases j
    change (N.layerPreAct xIn 0).ofLp 0 ≠ 0
    rw [ReLUNetwork.layerPreAct_eq, ReLUNetwork.layerPostAct_zero]
    simp [N, xIn]
  obtain ⟨hex, hall, hsmooth⟩ := final_activation_convergence N xIn contDiff_sigmoidVec
    (hasAtMostLinearGrowth_of_isBoundedMap isBoundedMap_sigmoidVec) zero_lt_one
  obtain ⟨γ, hγ0, hγ_sol, _, hγ_lim⟩ := hex 0
  obtain ⟨_, hγ_ey⟩ := hall γ hγ_sol
  obtain ⟨T, hT0, _, hγ_ode⟩ := hsmooth hgen γ hγ_sol
  exact ⟨N, xIn, γ, T, hgen, hγ0, hγ_sol, hγ_lim, hγ_ey, hT0, hγ_ode⟩

end Papers.arxiv_2603_14831
