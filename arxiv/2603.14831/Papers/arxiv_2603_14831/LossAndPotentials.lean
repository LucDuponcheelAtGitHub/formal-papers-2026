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

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Analysis.ODE.DifferentialInclusion
public import PaperLib.Analysis.ODE.FilippovSignum
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# ReLU Conservative Field, Final Activations, Edge Potentials, and Cross-Entropy Cancellation

Formalizes the local activation-edge, final-activation, edge-potential, and cross-entropy modules
of `arXiv:2603.14831`.

## Main declarations

- `Papers.arxiv_2603_14831.reluScalar`, `reluVec`, `heavisideStepScalar`, `setValuedHeaviside`,
  `isMarchaudMap_setValuedHeaviside`, `reluEdgePairEnergy`, `reluEdgePairField`,
  `isMarchaudMap_reluEdgePairField`, `isConservativeField_reluEdgePairEnergy`.
- `Papers.arxiv_2603_14831.IsBoundedMap`, `HasAtMostLinearGrowth`, `sigmoidScalar`,
  `sigmoidVec`, `tanhVec`, `softmaxVec`.
- `Papers.arxiv_2603_14831.FitsDiscrepancyFramework`, `sqErrorPotential`, `l1Potential`,
  `pNormPotential`, `pNormGrad`, `huberScalar`, `clipScalar`, `huberPotential`, `huberGrad`.
- `Papers.arxiv_2603_14831.crossEntropyLoss`, `crossEntropyGrad`,
  `not_fitsDiscrepancyFramework_crossEntropy`, `adjoint_fderiv_softmaxVec_crossEntropyGrad`,
  `hasGradientAt_crossEntropyLoss_comp_softmaxVec`, `binaryCrossEntropyLoss`,
  `binaryCrossEntropyGrad`, `hasDerivAt_binaryCrossEntropyLoss_comp_sigmoidScalar`.

## Source correspondence

- `main.tex` (`arXiv:2603.14831`):
  - `\label{eq:relu-matrix}`: `heavisideStepScalar`, `heavisideStepScalar_mul_self`.
  - `\label{subsec:final-activation}`, `\label{ap:convergence-final}`:
    `IsBoundedMap`, `HasAtMostLinearGrowth`, `sigmoidVec`, `tanhVec`, `softmaxVec`,
    `reluEdgePairEnergy`, `reluEdgePairField`, `isConservativeField_reluEdgePairEnergy`.
  - `\label{sssec:loss-functions}`: `FitsDiscrepancyFramework`, `sqErrorPotential`,
    `l1Potential`, `crossEntropyLoss`, `not_fitsDiscrepancyFramework_crossEntropy`.
  - `\label{eq:ce-simplification}`: `adjoint_fderiv_softmaxVec_crossEntropyGrad`,
    `hasGradientAt_crossEntropyLoss_comp_softmaxVec`,
    `deriv_sigmoidScalar_mul_binaryCrossEntropyGrad`,
    `hasDerivAt_binaryCrossEntropyLoss_comp_sigmoidScalar`.
  - `\label{ap:edge-potentials}`,
    `\label{eq:huber-gradient}`: `pNormPotential`, `pNormGrad`, `huberScalar`, `clipScalar`,
    `huberPotential`, `huberGrad`.

## Formalization Notes

None.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped Gradient InnerProductSpace NNReal Topology

namespace Papers.arxiv_2603_14831

/-! ## 1. Scalar/Vector ReLU, Heaviside Step, and 2D ReLU-Edge Field -/

section ReluAndHeaviside

/-- Scalar rectified linear unit `t ↦ max t 0`. -/
noncomputable def reluScalar (t : ℝ) : ℝ := max t 0

/-- Definitional expansion of `reluScalar`. -/
theorem reluScalar_def (t : ℝ) : reluScalar t = max t 0 := by rfl

/-- Evaluation of `reluScalar` at `0`. -/
@[simp] theorem reluScalar_zero : reluScalar 0 = 0 := by simp [reluScalar_def]

/-- `reluScalar` agrees with the identity on nonnegative inputs. -/
theorem reluScalar_of_nonneg {t : ℝ} (ht : 0 ≤ t) : reluScalar t = t := max_eq_left ht

/-- `reluScalar` vanishes on negative inputs. -/
theorem reluScalar_of_neg {t : ℝ} (ht : t < 0) : reluScalar t = 0 := max_eq_right ht.le

/-- `reluScalar` is always nonnegative. -/
theorem reluScalar_nonneg (t : ℝ) : 0 ≤ reluScalar t := le_max_right t 0

/-- `reluScalar` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_reluScalar : LipschitzWith 1 reluScalar :=
  lipschitzWith_iff_dist_le_mul.mpr fun a b ↦ by
    simpa [Real.dist_eq, reluScalar_def] using abs_max_sub_max_le_abs a b 0

/-- `reluScalar` is continuous on `ℝ`. -/
theorem continuous_reluScalar : Continuous reluScalar := lipschitzWith_reluScalar.continuous

/-- Coordinatewise ReLU activation on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def reluVec {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ reluScalar (z.ofLp i))

/-- Definitional expansion of `reluVec`. -/
theorem reluVec_def {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    reluVec z = WithLp.toLp 2 (fun i ↦ reluScalar (z.ofLp i)) := by rfl

/-- Coordinatewise evaluation of `reluVec`. -/
@[simp, grind =] theorem reluVec_apply {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (reluVec z).ofLp i = reluScalar (z.ofLp i) := by rfl

/-- Coordinatewise ReLU is `1`-Lipschitz on `EuclideanSpace ℝ (Fin n)`. -/
theorem lipschitzWith_reluVec {n : ℕ} : LipschitzWith 1 (reluVec (n := n)) := by
  refine lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi : |reluScalar (x.ofLp i) - reluScalar (y.ofLp i)| ≤ |x.ofLp i - y.ofLp i| := by
    simpa [Real.dist_eq] using lipschitzWith_reluScalar.dist_le_mul (x.ofLp i) (y.ofLp i)
  simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (abs_nonneg _) hi 2

/-- `reluVec` is continuous on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_reluVec {n : ℕ} : Continuous (reluVec (n := n)) :=
  lipschitzWith_reluVec.continuous

/-- Nonexpansiveness of `reluVec`: `‖reluVec x - reluVec y‖ ≤ ‖x - y‖`. -/
theorem norm_reluVec_sub_le {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    ‖reluVec x - reluVec y‖ ≤ ‖x - y‖ := by
  simpa [dist_eq_norm] using lipschitzWith_reluVec.dist_le_mul x y

/-- Scalar Heaviside step selection (`1` for `t ≥ 0`, `0` for `t < 0`). -/
noncomputable def heavisideStepScalar (t : ℝ) : ℝ := if 0 ≤ t then 1 else 0

/-- Definitional expansion of `heavisideStepScalar`. -/
theorem heavisideStepScalar_def (t : ℝ) :
    heavisideStepScalar t = if 0 ≤ t then 1 else 0 := by rfl

/-- Idempotence of the scalar Heaviside step function (`R^2 = R`). -/
theorem heavisideStepScalar_mul_self (t : ℝ) :
    heavisideStepScalar t * heavisideStepScalar t = heavisideStepScalar t := by
  by_cases ht : 0 ≤ t <;> simp [heavisideStepScalar_def, ht]

/-- Multiplying `t` by `heavisideStepScalar t` recovers `reluScalar t`. -/
theorem heavisideStepScalar_mul_eq_reluScalar (t : ℝ) :
    heavisideStepScalar t * t = reluScalar t := by
  by_cases ht : 0 ≤ t
  · simp [heavisideStepScalar_def, reluScalar_of_nonneg, ht]
  · simp [heavisideStepScalar_def, reluScalar_of_neg (lt_of_not_ge ht), ht]

/-- At `t = 0`, every scalar multiple `s * t` equals `reluScalar t`. -/
theorem mul_eq_reluScalar_of_eq_zero {t : ℝ} (ht : t = 0) (s : ℝ) : s * t = reluScalar t := by
  simp [ht]

/-- Filippov set-valued Heaviside step map on `ℝ`. -/
noncomputable def setValuedHeaviside (t : ℝ) : Set ℝ :=
  if 0 < t then {1} else if t < 0 then {0} else Set.Icc 0 1

/-- Definitional expansion of `setValuedHeaviside`. -/
theorem setValuedHeaviside_def (t : ℝ) :
    setValuedHeaviside t = if 0 < t then {1} else if t < 0 then {0} else Set.Icc 0 1 := by rfl

/-- Positive branch of `setValuedHeaviside`. -/
@[simp] theorem setValuedHeaviside_of_pos {t : ℝ} (ht : 0 < t) : setValuedHeaviside t = {1} := by
  rw [setValuedHeaviside_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h]

/-- Negative branch of `setValuedHeaviside`. -/
@[simp] theorem setValuedHeaviside_of_neg {t : ℝ} (ht : t < 0) : setValuedHeaviside t = {0} := by
  rw [setValuedHeaviside_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht.le),
    ite_eq_left_iff.mpr fun h ↦ absurd ht h]

/-- Switching-surface value of `setValuedHeaviside` at `0`. -/
@[simp] theorem setValuedHeaviside_zero : setValuedHeaviside 0 = Set.Icc 0 1 := by
  simp [setValuedHeaviside_def]

/-- `setValuedHeaviside` is the affine image `(u + 1) / 2` of `ODE.setValuedSgn`. -/
theorem setValuedHeaviside_eq_image_setValuedSgn (t : ℝ) :
    setValuedHeaviside t = (fun u ↦ (u + 1) / 2) '' ODE.setValuedSgn t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [setValuedHeaviside_of_neg ht, ODE.setValuedSgn_of_neg ht, Set.image_singleton]; norm_num
  · rw [setValuedHeaviside_zero, ODE.setValuedSgn_zero]; ext s
    simp only [Set.mem_Icc, Set.mem_image]
    exact ⟨fun ⟨h0, h1⟩ ↦ ⟨2 * s - 1, ⟨by linarith, by linarith⟩, by ring⟩,
      fun ⟨u, ⟨h0, h1⟩, hu⟩ ↦ ⟨by linarith, by linarith⟩⟩
  · rw [setValuedHeaviside_of_pos ht, ODE.setValuedSgn_of_pos ht, Set.image_singleton]; norm_num

/-- Algebraic characterization of membership in `setValuedHeaviside`. -/
theorem mem_setValuedHeaviside_iff {t s : ℝ} :
    s ∈ setValuedHeaviside t ↔ s ∈ Set.Icc 0 1 ∧ s * t = reluScalar t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [setValuedHeaviside_of_neg ht, Set.mem_singleton_iff, reluScalar_of_neg ht]
    exact ⟨by rintro rfl; exact ⟨⟨le_rfl, zero_le_one⟩, zero_mul t⟩,
      fun ⟨_, hm⟩ ↦ (mul_eq_zero.mp hm).resolve_right ht.ne⟩
  · simp
  · rw [setValuedHeaviside_of_pos ht, Set.mem_singleton_iff, reluScalar_of_nonneg ht.le]
    exact ⟨by rintro rfl; exact ⟨⟨zero_le_one, le_rfl⟩, one_mul t⟩,
      fun ⟨_, hm⟩ ↦ sub_eq_zero.mp
        ((mul_eq_zero.mp (by linarith : (s - 1) * t = 0)).resolve_right ht.ne')⟩

/-- `heavisideStepScalar t` belongs to `setValuedHeaviside t` for every `t : ℝ`. -/
theorem heavisideStepScalar_mem_setValuedHeaviside (t : ℝ) :
    heavisideStepScalar t ∈ setValuedHeaviside t := by
  refine mem_setValuedHeaviside_iff.mpr ⟨?_, heavisideStepScalar_mul_eq_reluScalar t⟩
  by_cases ht : 0 ≤ t <;> simp [heavisideStepScalar_def, ht]

/-- `setValuedHeaviside` is a Marchaud set-valued map on `ℝ`. -/
theorem isMarchaudMap_setValuedHeaviside : ODE.IsMarchaudMap setValuedHeaviside := by
  rw [ODE.isMarchaudMap_iff]
  refine ⟨fun t ↦ ⟨heavisideStepScalar t, heavisideStepScalar_mem_setValuedHeaviside t⟩, ?_, ?_,
    ?_⟩
  · intro t; rcases lt_trichotomy t 0 with ht | rfl | ht
    · simp [ht]
    · rw [setValuedHeaviside_zero]; exact convex_Icc (0 : ℝ) 1
    · simp [ht]
  · rw [ODE.hasClosedGraphSetValued_iff]
    have heq : {p : ℝ × ℝ | p.2 ∈ setValuedHeaviside p.1} = {p : ℝ × ℝ | 0 ≤ p.2} ∩
        {p : ℝ × ℝ | p.2 ≤ 1} ∩ {p : ℝ × ℝ | p.2 * p.1 = reluScalar p.1} := by
      ext p; simp [mem_setValuedHeaviside_iff, and_assoc]
    rw [heq]
    exact ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le continuous_snd continuous_const)).inter
      (isClosed_eq (continuous_snd.mul continuous_fst) (continuous_reluScalar.comp continuous_fst))
  · rw [ODE.isLocallyBoundedSetValued_iff]
    refine fun _ ↦ ⟨Set.univ, Filter.univ_mem, 1, fun _ _ s hs ↦ ?_⟩
    obtain ⟨⟨hs0, hs1⟩, _⟩ := mem_setValuedHeaviside_iff.mp hs
    rwa [Real.norm_eq_abs, abs_of_nonneg hs0]

/-- Single-neuron ReLU activation-edge potential `(z, a) ↦ (1 / 2) * (reluScalar z - a) ^ 2`. -/
noncomputable def reluEdgePairEnergy (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (reluScalar (p.ofLp 0) - p.ofLp 1) ^ 2

/-- Definitional expansion of `reluEdgePairEnergy`. -/
theorem reluEdgePairEnergy_def (p : EuclideanSpace ℝ (Fin 2)) :
    reluEdgePairEnergy p = (1 / 2 : ℝ) * (reluScalar (p.ofLp 0) - p.ofLp 1) ^ 2 := by rfl

/-- Filippov set-valued gradient field of the single-neuron ReLU edge potential. -/
noncomputable def reluEdgePairField (p : EuclideanSpace ℝ (Fin 2)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {g | ∃ s ∈ setValuedHeaviside (p.ofLp 0),
    g.ofLp 0 = s * (reluScalar (p.ofLp 0) - p.ofLp 1) ∧
    g.ofLp 1 = p.ofLp 1 - reluScalar (p.ofLp 0)}

/-- Definitional expansion of `reluEdgePairField`. -/
theorem reluEdgePairField_def (p : EuclideanSpace ℝ (Fin 2)) :
    reluEdgePairField p =
      {g | ∃ s ∈ setValuedHeaviside (p.ofLp 0),
        g.ofLp 0 = s * (reluScalar (p.ofLp 0) - p.ofLp 1) ∧
        g.ofLp 1 = p.ofLp 1 - reluScalar (p.ofLp 0)} := by rfl

/-- Membership characterization for `reluEdgePairField`. -/
@[simp, grind =] theorem mem_reluEdgePairField_iff {p g : EuclideanSpace ℝ (Fin 2)} :
    g ∈ reluEdgePairField p ↔
      ∃ s ∈ setValuedHeaviside (p.ofLp 0),
        g.ofLp 0 = s * (reluScalar (p.ofLp 0) - p.ofLp 1) ∧
        g.ofLp 1 = p.ofLp 1 - reluScalar (p.ofLp 0) := by rfl

/-- Continuity of `reluEdgePairEnergy`. -/
theorem continuous_reluEdgePairEnergy : Continuous reluEdgePairEnergy := by
  rw [show reluEdgePairEnergy = fun p : EuclideanSpace ℝ (Fin 2) ↦
      (1 / 2 : ℝ) * (reluScalar (p.ofLp 0) - p.ofLp 1) ^ 2 from funext reluEdgePairEnergy_def]
  exact continuous_const.mul
    (((continuous_reluScalar.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).sub
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).pow 2)

/-- `reluEdgePairField` is a Marchaud set-valued map on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isMarchaudMap_reluEdgePairField : ODE.IsMarchaudMap reluEdgePairField := by
  rw [ODE.isMarchaudMap_iff]
  refine ⟨fun p ↦ ⟨WithLp.toLp 2 ![heavisideStepScalar (p.ofLp 0) *
      (reluScalar (p.ofLp 0) - p.ofLp 1), p.ofLp 1 - reluScalar (p.ofLp 0)],
    heavisideStepScalar (p.ofLp 0), heavisideStepScalar_mem_setValuedHeaviside _, rfl, rfl⟩,
    ?_, ?_, ?_⟩
  · intro p g₁ hg₁ g₂ hg₂ a b ha hb hab
    obtain ⟨s₁, hs₁, h₁0, h₁1⟩ := mem_reluEdgePairField_iff.mp hg₁
    obtain ⟨s₂, hs₂, h₂0, h₂1⟩ := mem_reluEdgePairField_iff.mp hg₂
    refine mem_reluEdgePairField_iff.mpr ⟨a * s₁ + b * s₂,
      isMarchaudMap_setValuedHeaviside.convex (p.ofLp 0) hs₁ hs₂ ha hb hab, ?_, ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h₁0, h₂0]; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h₁1, h₂1]
      linear_combination (p.ofLp 1 - reluScalar (p.ofLp 0)) * hab
  · rw [ODE.hasClosedGraphSetValued_iff, ← isSeqClosed_iff_isClosed]
    rintro q q₀ hq hlim
    have hp_lim := continuous_fst.continuousAt.tendsto.comp hlim
    have hg_lim := continuous_snd.continuousAt.tendsto.comp hlim
    have hk : ∀ (u : ℕ → EuclideanSpace ℝ (Fin 2)) (u₀ : EuclideanSpace ℝ (Fin 2)) (k : Fin 2),
        Tendsto u atTop (𝓝 u₀) → Tendsto (fun n ↦ (u n).ofLp k) atTop (𝓝 (u₀.ofLp k)) :=
      fun u u₀ k hu ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.continuousAt.tendsto.comp hu
    choose s hs hsg0 hsg1 using fun n ↦ mem_reluEdgePairField_iff.mp (hq n)
    obtain ⟨s₀, hs₀_mem, φ, hφ_mono, hs_lim⟩ :=
      isCompact_Icc.tendsto_subseq fun n ↦ (mem_setValuedHeaviside_iff.mp (hs n)).1
    have hφ := hφ_mono.tendsto_atTop
    have h0_lim := (hk _ _ 0 hp_lim).comp hφ
    have h1_lim := (hk _ _ 1 hp_lim).comp hφ
    have hr_lim := continuous_reluScalar.continuousAt.tendsto.comp h0_lim
    exact mem_reluEdgePairField_iff.mpr ⟨s₀, mem_setValuedHeaviside_iff.mpr ⟨hs₀_mem,
      tendsto_nhds_unique ((hs_lim.mul h0_lim).congr fun n ↦
        (mem_setValuedHeaviside_iff.mp (hs (φ n))).2) hr_lim⟩,
      tendsto_nhds_unique ((hk _ _ 0 hg_lim).comp hφ)
        ((hs_lim.mul (hr_lim.sub h1_lim)).congr fun n ↦ (hsg0 (φ n)).symm),
      tendsto_nhds_unique ((hk _ _ 1 hg_lim).comp hφ)
        ((h1_lim.sub hr_lim).congr fun n ↦ (hsg1 (φ n)).symm)⟩
  · rw [ODE.isLocallyBoundedSetValued_iff]
    refine fun p ↦ ⟨Metric.ball p 1, Metric.ball_mem_nhds p zero_lt_one, 2 * (‖p‖ + 1), ?_⟩
    intro y hy g hg
    obtain ⟨s, hs, hg0, hg1⟩ := mem_reluEdgePairField_iff.mp hg
    obtain ⟨⟨hs0, hs1⟩, _⟩ := mem_setValuedHeaviside_iff.mp hs
    have hy_norm : ‖y‖ ≤ ‖p‖ + 1 := by
      have hd : ‖y - p‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      linarith [norm_sub_norm_le y p]
    have hr_le : |reluScalar (y.ofLp 0)| ≤ |y.ofLp 0| := by
      rw [abs_of_nonneg (reluScalar_nonneg _)]; exact max_le (le_abs_self _) (abs_nonneg _)
    have hdiff : |reluScalar (y.ofLp 0) - y.ofLp 1| ≤ |y.ofLp 0| + |y.ofLp 1| :=
      (abs_sub _ _).trans (add_le_add hr_le le_rfl)
    have hg0_le : |g.ofLp 0| ≤ |y.ofLp 0| + |y.ofLp 1| := by
      rw [hg0, abs_mul, abs_of_nonneg hs0]
      exact (mul_le_of_le_one_left (abs_nonneg _) hs1).trans hdiff
    have hg1_le : |g.ofLp 1| ≤ |y.ofLp 0| + |y.ofLp 1| := by rwa [hg1, abs_sub_comm]
    refine le_of_sq_le_sq ?_ (by positivity)
    have hyn : y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2 = ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [sq_abs]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    have h0sq : g.ofLp 0 ^ 2 ≤ (|y.ofLp 0| + |y.ofLp 1|) ^ 2 := by nlinarith [abs_le.mp hg0_le]
    have h1sq : g.ofLp 1 ^ 2 ≤ (|y.ofLp 0| + |y.ofLp 1|) ^ 2 := by nlinarith [abs_le.mp hg1_le]
    have hsq_sum : (|y.ofLp 0| + |y.ofLp 1|) ^ 2 ≤ 2 * (y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2) := by
      nlinarith [sq_nonneg (|y.ofLp 0| - |y.ofLp 1|), sq_abs (y.ofLp 0), sq_abs (y.ofLp 1)]
    have hy2 : ‖y‖ ^ 2 ≤ (‖p‖ + 1) ^ 2 := by nlinarith [norm_nonneg y, norm_nonneg p]
    nlinarith

/-- Helper: at a differentiability point of both `z` and `r = reluScalar ∘ z`, any Heaviside
selection `s ∈ setValuedHeaviside (z t)` satisfies `deriv r t = s * z'`. -/
private lemma deriv_reluScalar_comp_eq_heaviside_mul {z : ℝ → ℝ} {z' t s : ℝ}
    (hz : HasDerivAt z z' t) (hr : DifferentiableAt ℝ (reluScalar ∘ z) t)
    (hs : s ∈ setValuedHeaviside (z t)) : deriv (reluScalar ∘ z) t = s * z' := by
  let r : ℝ → ℝ := reluScalar ∘ z
  rcases lt_trichotomy (z t) 0 with hzt | hzt | hzt
  · rw [setValuedHeaviside_of_neg hzt, Set.mem_singleton_iff] at hs; subst hs
    have hev : r =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) :=
      (hz.continuousAt.tendsto.eventually (Iio_mem_nhds hzt)).mono fun _ hu ↦ reluScalar_of_neg hu
    rw [hev.deriv_eq]; simp
  · have hr_min : IsLocalMin r t := Filter.Eventually.of_forall fun u ↦ by
      change reluScalar (z t) ≤ reluScalar (z u)
      rw [hzt, reluScalar_zero]; exact reluScalar_nonneg _
    have hsub_min : IsLocalMin (fun u ↦ r u - z u) t := Filter.Eventually.of_forall fun u ↦ by
      change reluScalar (z t) - z t ≤ reluScalar (z u) - z u
      rw [hzt, reluScalar_zero, sub_zero, sub_nonneg]; exact le_max_left (z u) 0
    have h0 : deriv r t = 0 := hr_min.hasDerivAt_eq_zero hr.hasDerivAt
    have h1 : deriv r t - z' = 0 := hsub_min.hasDerivAt_eq_zero (hr.hasDerivAt.sub hz)
    rw [h0, show z' = 0 by linarith, mul_zero]
  · rw [setValuedHeaviside_of_pos hzt, Set.mem_singleton_iff] at hs; subst hs
    have hev : r =ᶠ[𝓝 t] z :=
      (hz.continuousAt.tendsto.eventually (Ioi_mem_nhds hzt)).mono fun _ hu ↦
        reluScalar_of_nonneg hu.le
    rw [hev.deriv_eq, hz.deriv, one_mul]

/-- The single-neuron ReLU-edge potential `reluEdgePairEnergy` admits `reluEdgePairField` as a
Bolte–Pauwels conservative set-valued field. -/
theorem isConservativeField_reluEdgePairEnergy :
    ODE.IsConservativeField reluEdgePairEnergy reluEdgePairField := by
  intro T hT γ v ⟨M, hM⟩ hv hrep
  let Mnn : ℝ≥0 := ⟨max 0 M, le_max_left _ _⟩
  have hγ_lip : LipschitzOnWith Mnn γ (Set.Icc 0 T) :=
    ODE.IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le hv hrep
      (hM.mono fun _ ht ↦ ht.trans (le_max_right _ _))
  let p₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p₁ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  let z : ℝ → ℝ := p₀ ∘ γ
  let a : ℝ → ℝ := p₁ ∘ γ
  let r : ℝ → ℝ := reluScalar ∘ z
  have hz_lip : LipschitzOnWith (‖p₀‖₊ * Mnn) z (Set.Icc 0 T) :=
    p₀.lipschitzWith.comp_lipschitzOnWith hγ_lip
  have ha_lip : LipschitzOnWith (‖p₁‖₊ * Mnn) a (Set.Icc 0 T) :=
    p₁.lipschitzWith.comp_lipschitzOnWith hγ_lip
  have hr_ac : AbsolutelyContinuousOnInterval r 0 T := by
    have hr_lip : LipschitzOnWith (1 * (‖p₀‖₊ * Mnn)) r (Set.Icc 0 T) :=
      lipschitzWith_reluScalar.comp_lipschitzOnWith hz_lip
    rw [← uIcc_of_le hT.le] at hr_lip; exact hr_lip.absolutelyContinuousOnInterval
  have ha_ac : AbsolutelyContinuousOnInterval a 0 T := by
    rw [← uIcc_of_le hT.le] at ha_lip; exact ha_lip.absolutelyContinuousOnInterval
  have hE_ac : AbsolutelyContinuousOnInterval (reluEdgePairEnergy ∘ γ) 0 T := by
    have heq : reluEdgePairEnergy ∘ γ = fun t ↦ (1 / 2 : ℝ) * ((r t - a t) * (r t - a t)) := by
      ext t; simp [reluEdgePairEnergy_def, r, z, a, p₀, p₁, sq]
    rw [heq]
    exact ((hr_ac.sub ha_ac).mul (hr_ac.sub ha_ac)).const_mul (1 / 2 : ℝ)
  refine ⟨deriv (reluEdgePairEnergy ∘ γ), hE_ac.intervalIntegrable_deriv, fun t ht ↦ ?_, ?_⟩
  · have hsub := (hE_ac.mono (by
      rw [uIcc_of_le ht.1, uIcc_of_le hT.le]
      exact Set.Icc_subset_Icc_right ht.2)).integral_deriv_eq_sub
    simp only [Function.comp_apply] at hsub; linarith
  · have hae_r : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), DifferentiableAt ℝ r t := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hr_ac.ae_differentiableAt] with t ht htmem
      exact ht (by rwa [uIcc_of_le hT.le])
    filter_upwards [ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT.le hv hrep, hae_r]
      with t hγt hrt d hd
    have hzt : HasDerivAt z ((v t).ofLp 0) t := by
      simpa [z, p₀] using p₀.hasFDerivAt.comp_hasDerivAt t hγt
    have hat : HasDerivAt a ((v t).ofLp 1) t := by
      simpa [a, p₁] using p₁.hasFDerivAt.comp_hasDerivAt t hγt
    have hEt : HasDerivAt (reluEdgePairEnergy ∘ γ)
        ((r t - a t) * (deriv r t - (v t).ofLp 1)) t := by
      have heq : reluEdgePairEnergy ∘ γ = fun u ↦ (1 / 2 : ℝ) * (r u - a u) ^ 2 := by
        ext u; simp [reluEdgePairEnergy_def, r, z, a, p₀, p₁]
      rw [heq]
      exact (((hrt.hasDerivAt.sub hat).pow 2).const_mul (1 / 2 : ℝ)).congr_deriv
        (by simp only [Pi.sub_apply]; ring)
    obtain ⟨s, hs, hd0, hd1⟩ := mem_reluEdgePairField_iff.mp hd
    have hinner : ⟪d, v t⟫_ℝ = (r t - a t) * (s * (v t).ofLp 0 - (v t).ofLp 1) := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial, hd0, hd1, r, z, a, p₀, p₁,
        Function.comp_apply, EuclideanSpace.coe_proj]; ring
    rw [hEt.deriv, deriv_reluScalar_comp_eq_heaviside_mul hzt hrt hs, hinner]

end ReluAndHeaviside

/-! ## 2. Final Activations and Growth Conditions -/

section FinalActivations

/-- A map `φ : E → F` into a seminormed space is *bounded* if `∃ B > 0, ∀ z, ‖φ z‖ ≤ B`. -/
def IsBoundedMap {E F : Type*} [SeminormedAddCommGroup F] (φ : E → F) : Prop :=
  ∃ B > 0, ∀ z, ‖φ z‖ ≤ B

/-- Definitional expansion of `IsBoundedMap`. -/
theorem isBoundedMap_def {E F : Type*} [SeminormedAddCommGroup F] (φ : E → F) :
    IsBoundedMap φ = (∃ B > 0, ∀ z, ‖φ z‖ ≤ B) := by rfl

/-- Characterization of `IsBoundedMap`. -/
@[simp, grind =] theorem isBoundedMap_iff {E F : Type*} [SeminormedAddCommGroup F] {φ : E → F} :
    IsBoundedMap φ ↔ ∃ B, 0 < B ∧ ∀ z, ‖φ z‖ ≤ B := by rfl

/-- A map `φ : E → F` has *at most linear growth* if `∃ C > 0, ∀ z, ‖φ z‖ ≤ C * (1 + ‖z‖)`. -/
def HasAtMostLinearGrowth {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] (φ : E → F) : Prop :=
  ∃ C > 0, ∀ z, ‖φ z‖ ≤ C * (1 + ‖z‖)

/-- Definitional expansion of `HasAtMostLinearGrowth`. -/
theorem hasAtMostLinearGrowth_def {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] (φ : E → F) :
    HasAtMostLinearGrowth φ = (∃ C > 0, ∀ z, ‖φ z‖ ≤ C * (1 + ‖z‖)) := by rfl

/-- Characterization of `HasAtMostLinearGrowth`. -/
@[simp, grind =] theorem hasAtMostLinearGrowth_iff {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {φ : E → F} :
    HasAtMostLinearGrowth φ ↔ ∃ C, 0 < C ∧ ∀ z, ‖φ z‖ ≤ C * (1 + ‖z‖) := by rfl

/-- Every bounded map has at most linear growth. -/
theorem hasAtMostLinearGrowth_of_isBoundedMap {E F : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup F] {φ : E → F} (h : IsBoundedMap φ) : HasAtMostLinearGrowth φ := by
  obtain ⟨B, hB, hle⟩ := h
  exact ⟨B, hB, fun z ↦ (hle z).trans (le_mul_of_one_le_right hB.le (by linarith [norm_nonneg z]))⟩

private lemma isBoundedMap_of_abs_le_one {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hφ : ∀ z i, |(φ z).ofLp i| ≤ 1) : IsBoundedMap φ := by
  refine ⟨Real.sqrt n + 1, by positivity, fun z ↦ le_of_sq_le_sq ?_ (by positivity)⟩
  have hsum : ‖φ z‖ ^ 2 ≤ (n : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin n, ‖(φ z).ofLp i‖ ^ 2
        ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs, sq_abs]
          nlinarith [hφ z i, abs_nonneg ((φ z).ofLp i), sq_abs ((φ z).ofLp i)]
      _ = (n : ℝ) := by simp
  nlinarith [Real.sqrt_nonneg n, Real.sq_sqrt (Nat.cast_nonneg n)]

/-- Scalar logistic sigmoid function `t ↦ (1 + exp (-t))⁻¹`. -/
noncomputable def sigmoidScalar (t : ℝ) : ℝ := (1 + Real.exp (-t))⁻¹

/-- Definitional expansion of `sigmoidScalar`. -/
theorem sigmoidScalar_def (t : ℝ) : sigmoidScalar t = (1 + Real.exp (-t))⁻¹ := by rfl

/-- `sigmoidScalar` coincides with Mathlib's `Real.sigmoid`. -/
theorem sigmoidScalar_eq_sigmoid : sigmoidScalar = Real.sigmoid := by rfl

/-- `sigmoidScalar` is strictly positive everywhere. -/
theorem sigmoidScalar_pos (t : ℝ) : 0 < sigmoidScalar t := Real.sigmoid_pos t

/-- `sigmoidScalar` is strictly less than `1` everywhere. -/
theorem sigmoidScalar_lt_one (t : ℝ) : sigmoidScalar t < 1 := Real.sigmoid_lt_one t

/-- Derivative of `sigmoidScalar`: `σ'(t) = σ(t) * (1 - σ(t))`. -/
theorem hasDerivAt_sigmoidScalar (t : ℝ) :
    HasDerivAt sigmoidScalar (sigmoidScalar t * (1 - sigmoidScalar t)) t :=
  Real.hasDerivAt_sigmoid t

/-- `sigmoidScalar` is `C¹` on `ℝ`. -/
theorem contDiff_sigmoidScalar : ContDiff ℝ 1 sigmoidScalar := contDiff_sigmoid.of_le le_top

/-- Coordinatewise logistic sigmoid activation on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def sigmoidVec {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ sigmoidScalar (z.ofLp i))

/-- Definitional expansion of `sigmoidVec`. -/
theorem sigmoidVec_def {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    sigmoidVec z = WithLp.toLp 2 (fun i ↦ sigmoidScalar (z.ofLp i)) := by rfl

/-- Coordinatewise evaluation of `sigmoidVec`. -/
@[simp, grind =] theorem sigmoidVec_apply {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (sigmoidVec z).ofLp i = sigmoidScalar (z.ofLp i) := by rfl

/-- `sigmoidVec` is `C¹` on `EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_sigmoidVec {n : ℕ} : ContDiff ℝ 1 (sigmoidVec (n := n)) :=
  contDiff_piLp' 2 fun i ↦ contDiff_sigmoidScalar.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

/-- `sigmoidVec` is bounded on `EuclideanSpace ℝ (Fin n)`. -/
theorem isBoundedMap_sigmoidVec {n : ℕ} : IsBoundedMap (sigmoidVec (n := n)) :=
  isBoundedMap_of_abs_le_one _ fun z i ↦ by
    rw [sigmoidVec_apply, abs_of_pos (sigmoidScalar_pos _)]
    exact (sigmoidScalar_lt_one _).le

/-- Coordinatewise hyperbolic tangent activation on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def tanhVec {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ Real.tanh (z.ofLp i))

/-- Definitional expansion of `tanhVec`. -/
theorem tanhVec_def {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    tanhVec z = WithLp.toLp 2 (fun i ↦ Real.tanh (z.ofLp i)) := by rfl

/-- Coordinatewise evaluation of `tanhVec`. -/
@[simp, grind =] theorem tanhVec_apply {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (tanhVec z).ofLp i = Real.tanh (z.ofLp i) := by rfl

/-- `tanhVec` is `C¹` on `EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_tanhVec {n : ℕ} : ContDiff ℝ 1 (tanhVec (n := n)) :=
  contDiff_piLp' 2 fun i ↦ Real.contDiff_tanh.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

/-- `tanhVec` is bounded on `EuclideanSpace ℝ (Fin n)`. -/
theorem isBoundedMap_tanhVec {n : ℕ} : IsBoundedMap (tanhVec (n := n)) :=
  isBoundedMap_of_abs_le_one _ fun z i ↦ (Real.abs_tanh_lt_one (z.ofLp i)).le

/-- Softmax final activation on `EuclideanSpace ℝ (Fin n)`, delegating to `Finset.softmax`. -/
noncomputable def softmaxVec {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ Finset.univ.softmax z.ofLp i)

/-- Definitional expansion of `softmaxVec`. -/
theorem softmaxVec_def {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    softmaxVec z = WithLp.toLp 2 (fun i ↦ Finset.univ.softmax z.ofLp i) := by rfl

/-- Coordinatewise evaluation of `softmaxVec`. -/
@[simp, grind =] theorem softmaxVec_apply {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (softmaxVec z).ofLp i = Finset.univ.softmax z.ofLp i := by rfl

/-- `softmaxVec` is `C¹` on `EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_softmaxVec {n : ℕ} : ContDiff ℝ 1 (softmaxVec (n := n)) := by
  refine contDiff_piLp' 2 fun i ↦ ?_
  have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦ (softmaxVec z).ofLp i) =
      fun z ↦ Real.exp (z.ofLp i) / ∑ j : Fin n, Real.exp (z.ofLp j) := by
    ext z; rw [softmaxVec_apply, Finset.softmax_apply]
  rw [heq]
  exact (Real.contDiff_exp.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).div
    (ContDiff.sum fun j _ ↦ Real.contDiff_exp.comp (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff)
    fun z ↦ (Finset.sum_exp_pos ⟨i, Finset.mem_univ i⟩ z.ofLp).ne'

/-- `softmaxVec` is bounded on `EuclideanSpace ℝ (Fin n)`. -/
theorem isBoundedMap_softmaxVec {n : ℕ} : IsBoundedMap (softmaxVec (n := n)) :=
  isBoundedMap_of_abs_le_one _ fun z i ↦ by
    rw [softmaxVec_apply, abs_of_nonneg (Finset.softmax_nonneg _ _ _)]
    exact Finset.softmax_le_one z.ofLp (Finset.mem_univ i)

/-- Every coordinate of `softmaxVec z` is strictly positive when `n ≠ 0`. -/
theorem softmaxVec_pos {n : ℕ} [NeZero n] (z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    0 < (softmaxVec z).ofLp i := Finset.softmax_pos Finset.univ_nonempty z.ofLp i

/-- The coordinates of `softmaxVec z` sum to `1` when `n ≠ 0`. -/
theorem sum_softmaxVec {n : ℕ} [NeZero n] (z : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, (softmaxVec z).ofLp i = 1 := Finset.sum_softmax Finset.univ_nonempty z.ofLp

end FinalActivations

/-! ## 3. Loss Functions, Discrepancy Framework, and Edge Potentials -/

section DiscrepancyAndEdgePotentials

private lemma hasFDerivAt_proj_ofLp {n : ℕ} (i : Fin n) (d : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp i)
      (EuclideanSpace.proj (𝕜 := ℝ) i) d := by
  simpa [EuclideanSpace.coe_proj] using (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

private lemma hasFDerivAt_comp_proj_ofLp {f : ℝ → ℝ} {f' : ℝ} {n : ℕ} (i : Fin n)
    (d : EuclideanSpace ℝ (Fin n)) (hf : HasDerivAt f f' (d.ofLp i)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ f (x.ofLp i))
      (f' • EuclideanSpace.proj (𝕜 := ℝ) i) d :=
  hf.comp_hasFDerivAt d (hasFDerivAt_proj_ofLp i d)

/-- A loss function `L` fits the *discrepancy framework* if `L yHat y = f (yHat - y)` for some
globally convex function `f`. -/
def FitsDiscrepancyFramework {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ f : EuclideanSpace ℝ (Fin n) → ℝ, ConvexOn ℝ Set.univ f ∧ ∀ yHat y, L yHat y = f (yHat - y)

/-- Definitional expansion of `FitsDiscrepancyFramework`. -/
theorem fitsDiscrepancyFramework_def {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) :
    FitsDiscrepancyFramework L = (∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
      ConvexOn ℝ Set.univ f ∧ ∀ yHat y, L yHat y = f (yHat - y)) := by rfl

/-- Characterization of `FitsDiscrepancyFramework`. -/
@[simp, grind =] theorem fitsDiscrepancyFramework_iff {n : ℕ}
    {L : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} :
    FitsDiscrepancyFramework L ↔ ∃ f : EuclideanSpace ℝ (Fin n) → ℝ,
      ConvexOn ℝ Set.univ f ∧ ∀ yHat y, L yHat y = f (yHat - y) := by rfl

/-- Squared error discrepancy potential `d ↦ (1 / 2) * ‖d‖ ^ 2`. -/
noncomputable def sqErrorPotential {n : ℕ} (d : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖d‖ ^ 2

/-- Definitional expansion of `sqErrorPotential`. -/
theorem sqErrorPotential_def {n : ℕ} (d : EuclideanSpace ℝ (Fin n)) :
    sqErrorPotential d = (1 / 2 : ℝ) * ‖d‖ ^ 2 := by rfl

/-- `sqErrorPotential` is convex on `EuclideanSpace ℝ (Fin n)`. -/
theorem convexOn_sqErrorPotential {n : ℕ} : ConvexOn ℝ Set.univ (sqErrorPotential (n := n)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [sqErrorPotential_def, smul_eq_mul]
  have hid : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb, real_inner_smul_left, real_inner_smul_right]
    have ha' : a - a ^ 2 = a * b := by nlinarith
    have hb' : b - b ^ 2 = a * b := by nlinarith
    calc a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 -
          ((a * ‖x‖) ^ 2 + 2 * (a * (b * ⟪x, y⟫_ℝ)) + (b * ‖y‖) ^ 2)
        = (a - a ^ 2) * ‖x‖ ^ 2 + (b - b ^ 2) * ‖y‖ ^ 2 - 2 * (a * b) * ⟪x, y⟫_ℝ := by ring
      _ = a * b * (‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2) := by rw [ha', hb']; ring
  linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ‖x - y‖)]

/-- Squared error loss fits the discrepancy framework. -/
theorem fitsDiscrepancyFramework_sqError {n : ℕ} :
    FitsDiscrepancyFramework (fun yHat y : EuclideanSpace ℝ (Fin n) ↦
      sqErrorPotential (yHat - y)) := ⟨sqErrorPotential, convexOn_sqErrorPotential, fun _ _ ↦ rfl⟩

/-- Gradient of `sqErrorPotential`: `HasGradientAt sqErrorPotential d d`. -/
theorem hasGradientAt_sqErrorPotential {n : ℕ} (d : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt sqErrorPotential d d := by
  rw [show (sqErrorPotential (n := n)) = fun y ↦ (1 : ℝ) / 2 * ‖y‖ ^ 2 + 0 from
    funext fun y ↦ by simp [sqErrorPotential_def]]
  simpa using TauCeti.hasGradientAt_mul_norm_sq_add (1 : ℝ) 0 d

/-- `L¹` discrepancy potential `d ↦ ∑ i, |d.ofLp i|`. -/
noncomputable def l1Potential {n : ℕ} (d : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, |d.ofLp i|

/-- Definitional expansion of `l1Potential`. -/
theorem l1Potential_def {n : ℕ} (d : EuclideanSpace ℝ (Fin n)) :
    l1Potential d = ∑ i : Fin n, |d.ofLp i| := by rfl

/-- `l1Potential` is convex on `EuclideanSpace ℝ (Fin n)`. -/
theorem convexOn_l1Potential {n : ℕ} : ConvexOn ℝ Set.univ (l1Potential (n := n)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [l1Potential_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc |(a • x + b • y).ofLp i| = |a * x.ofLp i + b * y.ofLp i| := rfl
    _ ≤ |a * x.ofLp i| + |b * y.ofLp i| := abs_add_le _ _
    _ = a * |x.ofLp i| + b * |y.ofLp i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

/-- `L¹` loss fits the discrepancy framework. -/
theorem fitsDiscrepancyFramework_l1 {n : ℕ} :
    FitsDiscrepancyFramework (fun yHat y : EuclideanSpace ℝ (Fin n) ↦ l1Potential (yHat - y)) :=
  ⟨l1Potential, convexOn_l1Potential, fun _ _ ↦ rfl⟩

/-- `ODE.euclideanSetValuedSgn` is a conservative field for `l1Potential`. -/
theorem isConservativeField_l1Potential {n : ℕ} :
    ODE.IsConservativeField (l1Potential (n := n)) ODE.euclideanSetValuedSgn := by
  have hlip : ∀ x : EuclideanSpace ℝ (Fin n), ∃ r > 0, ∃ L : ℝ≥0,
      LipschitzOnWith L (l1Potential (n := n)) (Metric.ball x r) := fun x ↦
    ⟨1, zero_lt_one, n, lipschitzOnWith_iff_dist_le_mul.mpr fun u _ v _ ↦ by
      rw [Real.dist_eq, l1Potential_def, l1Potential_def, ← Finset.sum_sub_distrib, dist_eq_norm]
      calc |∑ i : Fin n, (|u.ofLp i| - |v.ofLp i|)|
          ≤ ∑ i : Fin n, |(|u.ofLp i| - |v.ofLp i|)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin n, |u.ofLp i - v.ofLp i| :=
            Finset.sum_le_sum fun i _ ↦ abs_abs_sub_abs_le_abs_sub _ _
        _ ≤ ∑ _i : Fin n, ‖u - v‖ := Finset.sum_le_sum fun i _ ↦ by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u - v) i
        _ = (n : ℝ) * ‖u - v‖ := by simp⟩
  refine (ODE.isConservativeField_subdifferential_of_convex hlip).mono fun x η hη ↦ ?_
  rw [TauCeti.mem_subdifferential_coe_iff]
  intro y
  have hinner : innerₗ (EuclideanSpace ℝ (Fin n)) (y - x) η =
      ∑ i : Fin n, (y.ofLp i - x.ofLp i) * η.ofLp i := by
    simp only [innerₗ_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hinner, l1Potential_def, l1Potential_def]
  have hterm : ∀ i : Fin n, x.ofLp i * η.ofLp i = |x.ofLp i| ∧ y.ofLp i * η.ofLp i ≤ |y.ofLp i| :=
    fun i ↦ by
      obtain ⟨habs, hmul⟩ := ODE.mem_setValuedSgn_iff.mp (hη i)
      exact ⟨hmul, (le_abs_self _).trans <| by
        rw [abs_mul]; exact (mul_le_mul_of_nonneg_left habs (abs_nonneg _)).trans_eq (mul_one _)⟩
  calc ∑ i : Fin n, |x.ofLp i| + ∑ i : Fin n, (y.ofLp i - x.ofLp i) * η.ofLp i
      = ∑ i : Fin n, (|x.ofLp i| + (y.ofLp i - x.ofLp i) * η.ofLp i) := Finset.sum_add_distrib.symm
    _ = ∑ i : Fin n, y.ofLp i * η.ofLp i :=
        Finset.sum_congr rfl fun i _ ↦ by rw [← (hterm i).1]; ring
    _ ≤ ∑ i : Fin n, |y.ofLp i| := Finset.sum_le_sum fun i _ ↦ (hterm i).2

/-- `p`-norm discrepancy potential `d ↦ p⁻¹ * ∑ i, |d.ofLp i| ^ p`. -/
noncomputable def pNormPotential {n : ℕ} (p : ℝ) (d : EuclideanSpace ℝ (Fin n)) : ℝ :=
  p⁻¹ * ∑ i : Fin n, |d.ofLp i| ^ p

/-- Definitional expansion of `pNormPotential`. -/
theorem pNormPotential_def {n : ℕ} (p : ℝ) (d : EuclideanSpace ℝ (Fin n)) :
    pNormPotential p d = p⁻¹ * ∑ i : Fin n, |d.ofLp i| ^ p := by rfl

/-- Analytic gradient formula `d ↦ (|d_i| ^ (p - 2) * d_i)` for `pNormPotential p`. -/
noncomputable def pNormGrad {n : ℕ} (p : ℝ) (d : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ |d.ofLp i| ^ (p - 2) * d.ofLp i)

/-- Definitional expansion of `pNormGrad`. -/
theorem pNormGrad_def {n : ℕ} (p : ℝ) (d : EuclideanSpace ℝ (Fin n)) :
    pNormGrad p d = WithLp.toLp 2 (fun i ↦ |d.ofLp i| ^ (p - 2) * d.ofLp i) := by rfl

/-- Coordinatewise evaluation of `pNormGrad`. -/
@[simp, grind =] theorem pNormGrad_apply {n : ℕ} (p : ℝ) (d : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : (pNormGrad p d).ofLp i = |d.ofLp i| ^ (p - 2) * d.ofLp i := by rfl

private lemma hasDerivAt_abs_rpow {p : ℝ} (hp : 1 < p) (t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ |x| ^ p) (p * (|t| ^ (p - 2) * t)) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hpow : HasDerivAt (fun x : ℝ ↦ (-x) ^ p) (p * (-t) ^ (p - 1) * (-1)) t :=
      (Real.hasDerivAt_rpow_const (Or.inl (neg_pos.mpr ht).ne')).comp t (hasDerivAt_neg t)
    refine (hpow.congr_of_eventuallyEq (Filter.eventually_of_mem (Iio_mem_nhds ht)
      fun x hx ↦ by dsimp; rw [abs_of_neg hx])).congr_deriv ?_
    rw [abs_of_neg ht, show p - 1 = (p - 2) + 1 by ring,
      Real.rpow_add (neg_pos.mpr ht), Real.rpow_one]; ring
  · rw [mul_zero, mul_zero, hasDerivAt_iff_tendsto_slope]
    have hc : ContinuousAt (fun h : ℝ ↦ |h| ^ (p - 1)) 0 :=
      (continuous_abs.rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr hp.le)).continuousAt
    have hz : |(0 : ℝ)| ^ (p - 1) = 0 := by rw [abs_zero, Real.zero_rpow (sub_pos.mpr hp).ne']
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (((hz ▸ hc.tendsto).mono_left nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    have hpos : 0 < |h| := abs_pos.mpr hh
    simp only [slope_def_field, abs_zero, Real.zero_rpow (zero_lt_one.trans hp).ne', sub_zero,
      Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg hpos.le _)]
    exact Real.rpow_sub_one hpos.ne' p
  · have hpow : HasDerivAt (fun x : ℝ ↦ x ^ p) (p * t ^ (p - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht.ne')
    refine (hpow.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds ht)
      fun x hx ↦ by dsimp; rw [abs_of_pos hx])).congr_deriv ?_
    rw [abs_of_pos ht, show p - 1 = (p - 2) + 1 by ring, Real.rpow_add ht, Real.rpow_one]

private lemma continuous_abs_rpow_mul {p : ℝ} (hp : 1 < p) :
    Continuous (fun t : ℝ ↦ |t| ^ (p - 2) * t) := by
  rw [continuous_iff_continuousAt]; intro t
  by_cases ht : t = 0
  · subst ht; rw [ContinuousAt, abs_zero, mul_zero]
    have hc : ContinuousAt (fun x : ℝ ↦ |x| ^ (p - 1)) 0 :=
      (continuous_abs.rpow_const fun _ ↦ Or.inr (sub_nonneg.mpr hp.le)).continuousAt
    have hz : |(0 : ℝ)| ^ (p - 1) = 0 := by rw [abs_zero, Real.zero_rpow (sub_pos.mpr hp).ne']
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ((hz ▸ hc.tendsto).congr fun x ↦ ?_)
    by_cases hx : x = 0
    · simp [hx, Real.zero_rpow (sub_pos.mpr hp).ne']
    · have hxpos : 0 < |x| := abs_pos.mpr hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hxpos.le _),
        ← Real.rpow_add_one hxpos.ne']; ring_nf
  · exact ((continuousAt_id.abs.rpow_const (Or.inl (abs_ne_zero.mpr ht))).mul continuousAt_id :
      ContinuousAt (fun x : ℝ ↦ |x| ^ (p - 2) * x) t)

/-- `pNormPotential p` is convex on `EuclideanSpace ℝ (Fin n)` for `1 < p`. -/
theorem convexOn_pNormPotential {n : ℕ} {p : ℝ} (hp : 1 < p) :
    ConvexOn ℝ Set.univ (pNormPotential (n := n) p) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [pNormPotential_def, smul_eq_mul]
  have hterm : ∀ i : Fin n,
      |(a • x + b • y).ofLp i| ^ p ≤ a * |x.ofLp i| ^ p + b * |y.ofLp i| ^ p :=
    fun i ↦ by
      have htri : |(a • x + b • y).ofLp i| ≤ a * |x.ofLp i| + b * |y.ofLp i| := by
        calc |(a • x + b • y).ofLp i| = |a * x.ofLp i + b * y.ofLp i| := rfl
          _ ≤ |a * x.ofLp i| + |b * y.ofLp i| := abs_add_le _ _
          _ = a * |x.ofLp i| + b * |y.ofLp i| := by
              rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      have hcv := (convexOn_rpow hp.le).2 (Set.mem_Ici.mpr (abs_nonneg (x.ofLp i)))
        (Set.mem_Ici.mpr (abs_nonneg (y.ofLp i))) ha hb hab
      simp only [smul_eq_mul] at hcv
      exact (Real.rpow_le_rpow (abs_nonneg _) htri (zero_lt_one.trans hp).le).trans hcv
  calc p⁻¹ * ∑ i : Fin n, |(a • x + b • y).ofLp i| ^ p
      ≤ p⁻¹ * ∑ i : Fin n, (a * |x.ofLp i| ^ p + b * |y.ofLp i| ^ p) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i)
            (inv_nonneg.mpr (zero_lt_one.trans hp).le)
    _ = a * (p⁻¹ * ∑ i : Fin n, |x.ofLp i| ^ p) + b * (p⁻¹ * ∑ i : Fin n, |y.ofLp i| ^ p) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring

/-- `p`-norm loss fits the discrepancy framework for `1 < p`. -/
theorem fitsDiscrepancyFramework_pNorm {n : ℕ} {p : ℝ} (hp : 1 < p) :
    FitsDiscrepancyFramework (fun yHat y : EuclideanSpace ℝ (Fin n) ↦
      pNormPotential p (yHat - y)) := ⟨pNormPotential p, convexOn_pNormPotential hp, fun _ _ ↦ rfl⟩

/-- Gradient of `pNormPotential p` for `1 < p` (including at zero coordinates when `1 < p < 2`). -/
theorem hasGradientAt_pNormPotential {n : ℕ} {p : ℝ} (hp : 1 < p)
    (d : EuclideanSpace ℝ (Fin n)) : HasGradientAt (pNormPotential p) (pNormGrad p d) d := by
  rw [hasGradientAt_iff_hasFDerivAt, show (pNormPotential (n := n) p) =
    fun y ↦ p⁻¹ * (∑ i : Fin n, fun x : EuclideanSpace ℝ (Fin n) ↦ |x.ofLp i| ^ p) y from
    funext fun y ↦ by simp [pNormPotential_def]]
  refine ((HasFDerivAt.sum fun i _ ↦
    hasFDerivAt_comp_proj_ofLp i d (hasDerivAt_abs_rpow hp (d.ofLp i))).const_mul p⁻¹).congr_fderiv
      ?_
  ext h
  simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, pNormGrad_apply, smul_apply, sum_apply, EuclideanSpace.coe_proj, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  field_simp [hp0]

/-- Continuity of `pNormGrad p` for `1 < p`. -/
theorem continuous_pNormGrad {n : ℕ} {p : ℝ} (hp : 1 < p) :
    Continuous (pNormGrad (n := n) p) := by
  rw [show (pNormGrad (n := n) p) = (EuclideanSpace.equiv (Fin n) ℝ).symm ∘
    fun d i ↦ |d.ofLp i| ^ (p - 2) * d.ofLp i from by ext d i; rw [pNormGrad_apply]; rfl]
  exact (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp
    (continuous_pi fun i ↦
      (continuous_abs_rpow_mul hp).comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous)

/-- At `p = 2`, `pNormPotential 2` equals `sqErrorPotential`. -/
theorem pNormPotential_two_eq_sqErrorPotential {n : ℕ} :
    pNormPotential (n := n) 2 = sqErrorPotential := by
  ext d; rw [pNormPotential_def, sqErrorPotential_def, EuclideanSpace.norm_sq_eq]
  simp only [one_div, Real.norm_eq_abs, sq_abs]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by norm_cast; exact sq_abs _

/-- At `p = 2`, `pNormGrad 2` is the identity map. -/
theorem pNormGrad_two_eq_id {n : ℕ} : pNormGrad (n := n) 2 = id := by
  ext d i; simp [pNormGrad_apply]

/-- Scalar Huber loss with threshold `τ`. -/
noncomputable def huberScalar (τ t : ℝ) : ℝ :=
  if |t| ≤ τ then (1 / 2 : ℝ) * t ^ 2 else τ * (|t| - (1 / 2 : ℝ) * τ)

/-- Definitional expansion of `huberScalar`. -/
theorem huberScalar_def (τ t : ℝ) :
    huberScalar τ t = if |t| ≤ τ then (1 / 2 : ℝ) * t ^ 2 else τ * (|t| - (1 / 2 : ℝ) * τ) := by rfl

/-- Relation between `huberScalar` and `VariationalAnalysis.huberLoss` for `τ > 0`. -/
theorem huberScalar_eq_mul_huberLoss {τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    huberScalar τ t = τ * VariationalAnalysis.huberLoss τ t := by
  by_cases h : |t| ≤ τ
  · rw [huberScalar_def, ite_eq_left_iff.mpr fun hc ↦ absurd h hc,
      VariationalAnalysis.huberLoss_of_abs_le h]; field_simp [hτ.ne']
  · rw [huberScalar_def, ite_eq_right_iff.mpr fun hc ↦ absurd hc h,
      VariationalAnalysis.huberLoss_of_lt_abs (lt_of_not_ge h)]; ring

/-- Scalar clipping function `max (-τ) (min τ t)`. -/
noncomputable def clipScalar (τ t : ℝ) : ℝ := max (-τ) (min τ t)

/-- Definitional expansion of `clipScalar`. -/
theorem clipScalar_def (τ t : ℝ) : clipScalar τ t = max (-τ) (min τ t) := by rfl

/-- Piecewise formula for `clipScalar` when `0 < τ`. -/
theorem clipScalar_eq_piecewise {τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    clipScalar τ t = if |t| ≤ τ then t else τ * ODE.scalarSgn t := by
  by_cases h : |t| ≤ τ
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h hc, clipScalar_def]
    obtain ⟨h1, h2⟩ := abs_le.mp h; rw [min_eq_right h2, max_eq_right h1]
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h, clipScalar_def]
    have hgt : τ < |t| := lt_of_not_ge h
    have hne : t ≠ 0 := by rintro rfl; simp at hgt; linarith
    rcases lt_or_gt_of_ne hne with ht | ht
    · rw [abs_of_neg ht] at hgt
      rw [ODE.scalarSgn_of_neg ht, min_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [abs_of_pos ht] at hgt
      rw [ODE.scalarSgn_of_pos ht, min_eq_left hgt.le, max_eq_right (by linarith), mul_one]

private lemma hasDerivAt_huberScalar_nonneg {τ : ℝ} (hτ : 0 < τ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (huberScalar τ) (clipScalar τ t) t := by
  have h1 : ∀ u, HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) u u := fun u ↦ by
    simpa [pow_one] using ((hasDerivAt_pow 2 u).const_mul (1 / 2 : ℝ))
  have h2 : HasDerivAt (fun x : ℝ ↦ τ * (x - (1 / 2 : ℝ) * τ)) τ t := by
    simpa using (((hasDerivAt_id t).sub_const ((1 / 2 : ℝ) * τ)).const_mul τ)
  rcases lt_trichotomy t τ with hlt | hEq | hgt
  · rw [clipScalar_eq_piecewise hτ,
      ite_eq_left_iff.mpr fun h ↦ absurd (by rw [abs_of_nonneg ht]; exact hlt.le) h]
    refine (h1 t).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_abs.continuousAt.tendsto.eventually
      (Iio_mem_nhds (by rwa [abs_of_nonneg ht])))] with x hx
    exact ite_eq_left_iff.mpr fun hc ↦ absurd hx.le hc
  · subst t
    rw [clipScalar_eq_piecewise hτ, ite_eq_left_iff.mpr fun h ↦ absurd (by rw [abs_of_pos hτ]) h]
    have hnhds : Set.Icc (-τ) τ ∈ 𝓝[Set.Iic τ] τ :=
      mem_nhdsWithin.mpr
        ⟨Set.Ioi (-τ), isOpen_Ioi, show -τ < τ by linarith, fun _ ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩⟩
    have hleft : HasDerivWithinAt (huberScalar τ) τ (Set.Iic τ) τ :=
      (h1 τ).hasDerivWithinAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem hnhds fun x hx ↦ by
          rw [huberScalar_def, ite_eq_left_iff.mpr fun hc ↦ absurd (abs_le.mpr hx) hc])
        (by rw [huberScalar_def, ite_eq_left_iff.mpr fun hc ↦ absurd (by rw [abs_of_pos hτ]) hc])
    have hright : HasDerivWithinAt (huberScalar τ) τ (Set.Ici τ) τ :=
      h2.hasDerivWithinAt.congr (fun x (hx : τ ≤ x) ↦ by
        rw [huberScalar_def]
        by_cases hxt : x = τ
        · subst hxt; rw [ite_eq_left_iff.mpr fun hc ↦ absurd (by rw [abs_of_pos hτ]) hc]; ring
        · have hlt' : τ < x := lt_of_le_of_ne hx (Ne.symm hxt)
          rw [ite_eq_right_iff.mpr fun hc ↦
              absurd hc (not_le.mpr (by rw [abs_of_pos (hτ.trans hlt')]; exact hlt')),
            abs_of_pos (hτ.trans hlt')])
        (by
          rw [huberScalar_def, ite_eq_left_iff.mpr fun hc ↦ absurd (by rw [abs_of_pos hτ]) hc]
          ring)
    simpa [Set.Iic_union_Ici] using hleft.union hright
  · rw [clipScalar_eq_piecewise hτ,
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (by rwa [abs_of_nonneg ht])),
      ODE.scalarSgn_of_pos (hτ.trans hgt), mul_one]
    refine h2.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun x (hx : τ < x) ↦ ?_)
    rw [huberScalar_def, ite_eq_right_iff.mpr fun hc ↦
      absurd hc (not_le.mpr (by rw [abs_of_pos (hτ.trans hx)]; exact hx)), abs_of_pos (hτ.trans hx)]

private lemma hasDerivAt_huberScalar {τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    HasDerivAt (huberScalar τ) (clipScalar τ t) t := by
  by_cases ht : 0 ≤ t
  · exact hasDerivAt_huberScalar_nonneg hτ ht
  · have hodd : clipScalar τ (-t) = -clipScalar τ t := by
      simp only [clipScalar_eq_piecewise hτ, abs_neg, ODE.scalarSgn_neg]
      by_cases h : |t| ≤ τ <;> simp [h]
    have heven : huberScalar τ ∘ Neg.neg = huberScalar τ :=
      funext fun x ↦ by simp only [Function.comp_apply, huberScalar_def, abs_neg, neg_sq]
    have hcomp : HasDerivAt (huberScalar τ ∘ Neg.neg) (clipScalar τ t) t :=
      ((hasDerivAt_huberScalar_nonneg hτ (neg_nonneg.mpr (le_of_not_ge ht))).comp t
        (hasDerivAt_neg t)).congr_deriv (by rw [hodd]; ring)
    rwa [heven] at hcomp

/-- Huber discrepancy potential `d ↦ ∑ i, huberScalar τ (d.ofLp i)`. -/
noncomputable def huberPotential {n : ℕ} (τ : ℝ) (d : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, huberScalar τ (d.ofLp i)

/-- Definitional expansion of `huberPotential`. -/
theorem huberPotential_def {n : ℕ} (τ : ℝ) (d : EuclideanSpace ℝ (Fin n)) :
    huberPotential τ d = ∑ i : Fin n, huberScalar τ (d.ofLp i) := by rfl

/-- Analytic gradient formula `d ↦ (clipScalar τ (d.ofLp i))` for `huberPotential τ`. -/
noncomputable def huberGrad {n : ℕ} (τ : ℝ) (d : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ clipScalar τ (d.ofLp i))

/-- Definitional expansion of `huberGrad`. -/
theorem huberGrad_def {n : ℕ} (τ : ℝ) (d : EuclideanSpace ℝ (Fin n)) :
    huberGrad τ d = WithLp.toLp 2 (fun i ↦ clipScalar τ (d.ofLp i)) := by rfl

/-- Coordinatewise evaluation of `huberGrad`. -/
@[simp, grind =] theorem huberGrad_apply {n : ℕ} (τ : ℝ) (d : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : (huberGrad τ d).ofLp i = clipScalar τ (d.ofLp i) := by rfl

/-- Piecewise signum formula for `huberGrad` when `0 < τ`. -/
theorem huberGrad_eq_piecewise {n : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (d : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (huberGrad τ d).ofLp i = if |d.ofLp i| ≤ τ then d.ofLp i else τ * ODE.scalarSgn (d.ofLp i) := by
  rw [huberGrad_apply, clipScalar_eq_piecewise hτ]

/-- `huberPotential τ` is convex on `EuclideanSpace ℝ (Fin n)` for `0 < τ`. -/
theorem convexOn_huberPotential {n : ℕ} {τ : ℝ} (hτ : 0 < τ) :
    ConvexOn ℝ Set.univ (huberPotential (n := n) τ) := by
  have hconv : ConvexOn ℝ Set.univ (huberScalar τ) :=
    Monotone.convexOn_univ_of_deriv (fun t ↦ (hasDerivAt_huberScalar hτ t).differentiableAt)
      fun x y hxy ↦ by
        simpa [(hasDerivAt_huberScalar hτ _).deriv, clipScalar_def] using
          max_le_max_left (-τ) (min_le_min_left τ hxy)
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [huberPotential_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦
    hconv.2 (Set.mem_univ (x.ofLp i)) (Set.mem_univ (y.ofLp i)) ha hb hab

/-- Huber loss fits the discrepancy framework for `0 < τ`. -/
theorem fitsDiscrepancyFramework_huber {n : ℕ} {τ : ℝ} (hτ : 0 < τ) :
    FitsDiscrepancyFramework (fun yHat y : EuclideanSpace ℝ (Fin n) ↦
      huberPotential τ (yHat - y)) := ⟨huberPotential τ, convexOn_huberPotential hτ, fun _ _ ↦ rfl⟩

/-- Gradient of `huberPotential τ` for `0 < τ`. -/
theorem hasGradientAt_huberPotential {n : ℕ} {τ : ℝ} (hτ : 0 < τ)
    (d : EuclideanSpace ℝ (Fin n)) : HasGradientAt (huberPotential τ) (huberGrad τ d) d := by
  rw [hasGradientAt_iff_hasFDerivAt, show (huberPotential (n := n) τ) =
    (∑ i : Fin n, fun x : EuclideanSpace ℝ (Fin n) ↦ huberScalar τ (x.ofLp i)) from
    funext fun x ↦ by simp [huberPotential_def]]
  refine (HasFDerivAt.sum fun i _ ↦ (hasDerivAt_huberScalar hτ (d.ofLp i)).comp_hasFDerivAt d
    (hasFDerivAt_proj_ofLp i d)).congr_fderiv ?_
  ext h
  simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, huberGrad_apply, mul_comm]

/-- `huberPotential τ` is `C¹` on `EuclideanSpace ℝ (Fin n)` for `0 < τ`. -/
theorem contDiff_huberPotential {n : ℕ} {τ : ℝ} (hτ : 0 < τ) :
    ContDiff ℝ 1 (huberPotential (n := n) τ) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun d ↦ (hasGradientAt_huberPotential hτ d).hasFDerivAt.differentiableAt, ?_⟩
  rw [show fderiv ℝ (huberPotential (n := n) τ) = fun d ↦
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) (huberGrad τ d) from
    funext fun d ↦ (hasGradientAt_huberPotential hτ d).hasFDerivAt.fderiv]
  have hclip_cont : Continuous (clipScalar τ) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hgrad_cont : Continuous (huberGrad (n := n) τ) := by
    rw [show (huberGrad (n := n) τ) = (EuclideanSpace.equiv (Fin n) ℝ).symm ∘
      fun d i ↦ clipScalar τ (d.ofLp i) from by ext d i; rw [huberGrad_apply]; rfl]
    exact (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ hclip_cont.comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous)
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).continuous.comp hgrad_cont

end DiscrepancyAndEdgePotentials

/-! ## 4. Cross-Entropy Non-Discrepancy and Jacobian Cancellation -/

section CrossEntropyCancellation

/-- Categorical cross-entropy loss `(yHat, y) ↦ -∑ i, y_i * log (yHat_i)`. -/
noncomputable def crossEntropyLoss {n : ℕ} (yHat y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -∑ i : Fin n, y.ofLp i * Real.log (yHat.ofLp i)

/-- Definitional expansion of `crossEntropyLoss`. -/
theorem crossEntropyLoss_def {n : ℕ} (yHat y : EuclideanSpace ℝ (Fin n)) :
    crossEntropyLoss yHat y = -∑ i : Fin n, y.ofLp i * Real.log (yHat.ofLp i) := by rfl

/-- Gradient of `q ↦ crossEntropyLoss q y` at positive predictions `yHat`. -/
noncomputable def crossEntropyGrad {n : ℕ} (yHat y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ -(y.ofLp i / yHat.ofLp i))

/-- Definitional expansion of `crossEntropyGrad`. -/
theorem crossEntropyGrad_def {n : ℕ} (yHat y : EuclideanSpace ℝ (Fin n)) :
    crossEntropyGrad yHat y = WithLp.toLp 2 (fun i ↦ -(y.ofLp i / yHat.ofLp i)) := by rfl

/-- Coordinatewise evaluation of `crossEntropyGrad`. -/
@[simp, grind =] theorem crossEntropyGrad_apply {n : ℕ} (yHat y : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : (crossEntropyGrad yHat y).ofLp i = -(y.ofLp i / yHat.ofLp i) := by rfl

/-- Cross-entropy does not fit the discrepancy framework when `n ≠ 0`. -/
theorem not_fitsDiscrepancyFramework_crossEntropy {n : ℕ} [NeZero n] :
    ¬ FitsDiscrepancyFramework (crossEntropyLoss (n := n)) := by
  rintro ⟨f, _, hf⟩
  let e0 (a b : ℝ) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ if i = 0 then a else b)
  have hce : ∀ a b c : ℝ, crossEntropyLoss (e0 a c) (e0 b 0) = -(b * Real.log a) := fun a b c ↦ by
    rw [crossEntropyLoss_def, Finset.sum_eq_single (0 : Fin n)
      (fun i _ hi ↦ by
        change (e0 b 0).ofLp i * Real.log ((e0 a c).ofLp i) = 0
        rw [show (e0 b 0).ofLp i = 0 from ite_eq_right_iff.mpr fun h ↦ absurd h hi, zero_mul])
      (fun h ↦ False.elim (h (Finset.mem_univ 0)))]
    dsimp [e0]
  have hdiff : e0 (1 / 2) 1 - e0 (1 / 4) 0 = e0 (3 / 4) 1 - e0 (1 / 2) 0 := by
    ext i; dsimp [e0]; split_ifs <;> norm_num
  have h1 := hf (e0 (1 / 2) 1) (e0 (1 / 4) 0)
  rw [hdiff, ← hf (e0 (3 / 4) 1) (e0 (1 / 2) 0), hce, hce] at h1
  have hexp := congrArg Real.exp (by linarith : Real.log (1 / 2) = Real.log (3 / 4) * 2)
  rw [Real.exp_log (by norm_num), Real.exp_mul, Real.exp_log (by norm_num)] at hexp
  norm_num at hexp

/-- Gradient of `q ↦ crossEntropyLoss q y` at any `yHat` with strictly positive entries. -/
theorem hasGradientAt_crossEntropyLoss {n : ℕ} {yHat : EuclideanSpace ℝ (Fin n)}
    (hyHat : ∀ i, 0 < yHat.ofLp i) (y : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun q ↦ crossEntropyLoss q y) (crossEntropyGrad yHat y) yHat := by
  rw [hasGradientAt_iff_hasFDerivAt, show (fun q ↦ crossEntropyLoss q y) =
    -(∑ i : Fin n, fun q : EuclideanSpace ℝ (Fin n) ↦ y.ofLp i * Real.log (q.ofLp i)) from
    funext fun q ↦ by simp [crossEntropyLoss_def]]
  have hterm : ∀ i : Fin n, HasFDerivAt (fun q : EuclideanSpace ℝ (Fin n) ↦
      y.ofLp i * Real.log (q.ofLp i))
      ((y.ofLp i * (yHat.ofLp i)⁻¹) • EuclideanSpace.proj (𝕜 := ℝ) i) yHat := fun i ↦ by
    have hlog := (Real.hasDerivAt_log (hyHat i).ne').comp_hasFDerivAt yHat
      (hasFDerivAt_proj_ofLp i yHat)
    exact (hlog.const_mul (y.ofLp i)).congr_fderiv (by ext h; simp [mul_assoc])
  refine ((HasFDerivAt.sum fun i _ ↦ hterm i).neg).congr_fderiv ?_
  ext h
  simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, crossEntropyGrad_apply, neg_apply, sum_apply, smul_apply,
    EuclideanSpace.coe_proj, smul_eq_mul, div_eq_mul_inv]
  rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma hasFDerivAt_softmaxVec {n : ℕ} [NeZero n] (z : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (softmaxVec (n := n))
      ((EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin n ↦
          ((softmaxVec z).ofLp i) • EuclideanSpace.proj (𝕜 := ℝ) i -
            ((softmaxVec z).ofLp i) •
              ∑ j : Fin n, ((softmaxVec z).ofLp j) • EuclideanSpace.proj (𝕜 := ℝ) j)) z := by
  set S : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦ ∑ j : Fin n, Real.exp (w.ofLp j)
  have hS_pos : 0 < S z := Finset.sum_exp_pos Finset.univ_nonempty z.ofLp
  have hS_term : ∀ j : Fin n, HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ Real.exp (w.ofLp j))
      (Real.exp (z.ofLp j) • EuclideanSpace.proj (𝕜 := ℝ) j) z := fun j ↦
    hasFDerivAt_comp_proj_ofLp j z (Real.hasDerivAt_exp (z.ofLp j))
  have hS_deriv : HasFDerivAt S
      (∑ j : Fin n, Real.exp (z.ofLp j) • EuclideanSpace.proj (𝕜 := ℝ) j) z := by
    rw [show S = ∑ j : Fin n, fun w : EuclideanSpace ℝ (Fin n) ↦ Real.exp (w.ofLp j) from
      funext fun w ↦ by simp [S]]
    exact HasFDerivAt.sum fun j _ ↦ hS_term j
  have hinv_deriv : HasFDerivAt (fun w ↦ (S w)⁻¹)
      (-(S z ^ 2)⁻¹ • ∑ j : Fin n, Real.exp (z.ofLp j) • EuclideanSpace.proj (𝕜 := ℝ) j) z :=
    (hasDerivAt_inv hS_pos.ne').comp_hasFDerivAt z hS_deriv
  have hcoord : ∀ i : Fin n,
      HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ Finset.univ.softmax w.ofLp i)
        (((softmaxVec z).ofLp i) • EuclideanSpace.proj (𝕜 := ℝ) i -
          ((softmaxVec z).ofLp i) •
            ∑ j : Fin n, ((softmaxVec z).ofLp j) • EuclideanSpace.proj (𝕜 := ℝ) j) z := fun i ↦ by
    rw [show (fun w : EuclideanSpace ℝ (Fin n) ↦ Finset.univ.softmax w.ofLp i) =
      fun w ↦ Real.exp (w.ofLp i) * (S w)⁻¹ from
      funext fun w ↦ by rw [Finset.softmax_apply, div_eq_mul_inv]]
    refine ((hS_term i).mul hinv_deriv).congr_fderiv ?_
    ext h
    simp only [add_apply, sub_apply, smul_apply, sum_apply, EuclideanSpace.coe_proj, smul_eq_mul,
      softmaxVec_apply, Finset.softmax_apply]
    rw [show ∑ j : Fin n, Real.exp (z.ofLp j) / S z * h.ofLp j =
      (∑ j : Fin n, Real.exp (z.ofLp j) * h.ofLp j) / S z from by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j _ ↦ by ring]
    rw [show (∑ j : Fin n, Real.exp (z.ofLp j)) = S z from rfl]
    field_simp [hS_pos.ne']; ring
  rw [show (softmaxVec (n := n)) = (EuclideanSpace.equiv (Fin n) ℝ).symm ∘
    fun w i ↦ Finset.univ.softmax w.ofLp i from by ext w i; rw [softmaxVec_apply]; rfl]
  exact (EuclideanSpace.equiv (Fin n) ℝ).symm.hasFDerivAt.comp z (hasFDerivAt_pi.mpr hcoord)

/-- Softmax–cross-entropy adjoint identity for an arbitrary target vector `y`:
`J_softmax(z)ᵀ ∇_yHat L_CE = (∑ i, y_i) • softmax(z) - y`. -/
theorem adjoint_fderiv_softmaxVec_crossEntropyGrad_sum {n : ℕ} [NeZero n]
    (z y : EuclideanSpace ℝ (Fin n)) :
    (fderiv ℝ (softmaxVec (n := n)) z).adjoint (crossEntropyGrad (softmaxVec z) y) =
      (∑ i : Fin n, y.ofLp i) • softmaxVec z - y := by
  have hF := hasFDerivAt_softmaxVec z
  refine ext_inner_right ℝ fun h ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, hF.fderiv]
  have hFh : ∀ i : Fin n,
      (((EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun k : Fin n ↦
          ((softmaxVec z).ofLp k) • EuclideanSpace.proj (𝕜 := ℝ) k -
            ((softmaxVec z).ofLp k) •
              ∑ j : Fin n, ((softmaxVec z).ofLp j) • EuclideanSpace.proj (𝕜 := ℝ) j)) h).ofLp i =
      (softmaxVec z).ofLp i * h.ofLp i -
        (softmaxVec z).ofLp i * ∑ j : Fin n, (softmaxVec z).ofLp j * h.ofLp j := fun i ↦ by
    simp [EuclideanSpace.equiv, PiLp.continuousLinearEquiv_symm_apply]
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, crossEntropyGrad_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul]
  simp_rw [hFh]
  have hcancel : ∑ i : Fin n, ((softmaxVec z).ofLp i * h.ofLp i -
      (softmaxVec z).ofLp i * ∑ j : Fin n, (softmaxVec z).ofLp j * h.ofLp j) *
      -(y.ofLp i / (softmaxVec z).ofLp i) = -∑ i : Fin n, y.ofLp i * h.ofLp i +
        (∑ i : Fin n, y.ofLp i) * ∑ j : Fin n, (softmaxVec z).ofLp j * h.ofLp j := by
    calc ∑ i : Fin n, ((softmaxVec z).ofLp i * h.ofLp i -
          (softmaxVec z).ofLp i * ∑ j : Fin n, (softmaxVec z).ofLp j * h.ofLp j) *
          -(y.ofLp i / (softmaxVec z).ofLp i)
        = ∑ i : Fin n, (-(y.ofLp i * h.ofLp i) +
            y.ofLp i * ∑ j : Fin n, (softmaxVec z).ofLp j * h.ofLp j) :=
          Finset.sum_congr rfl fun i _ ↦ by
            have hne := (softmaxVec_pos z i).ne'; field_simp [hne]; ring
      _ = -∑ i : Fin n, y.ofLp i * h.ofLp i +
            (∑ i : Fin n, y.ofLp i) * ∑ j : Fin n, (softmaxVec z).ofLp j * h.ofLp j := by
          rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul]
  rw [hcancel, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Softmax–cross-entropy Jacobian cancellation identity for simplex targets `∑ i, y_i = 1`. -/
theorem adjoint_fderiv_softmaxVec_crossEntropyGrad {n : ℕ} [NeZero n]
    (z : EuclideanSpace ℝ (Fin n)) {y : EuclideanSpace ℝ (Fin n)}
    (hy : ∑ i : Fin n, y.ofLp i = 1) :
    (fderiv ℝ (softmaxVec (n := n)) z).adjoint (crossEntropyGrad (softmaxVec z) y) =
      softmaxVec z - y := by
  rw [adjoint_fderiv_softmaxVec_crossEntropyGrad_sum, hy, one_smul]

/-- Composite gradient of cross-entropy with softmax when `∑ i, y_i = 1`. -/
theorem hasGradientAt_crossEntropyLoss_comp_softmaxVec {n : ℕ} [NeZero n]
    (z : EuclideanSpace ℝ (Fin n)) {y : EuclideanSpace ℝ (Fin n)}
    (hy : ∑ i : Fin n, y.ofLp i = 1) :
    HasGradientAt (fun w ↦ crossEntropyLoss (softmaxVec w) y) (softmaxVec z - y) z := by
  have hce := (hasGradientAt_crossEntropyLoss (softmaxVec_pos z) y).hasFDerivAt
  have hsm := hasFDerivAt_softmaxVec z
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hce.comp z hsm).congr_fderiv ?_
  rw [← adjoint_fderiv_softmaxVec_crossEntropyGrad z hy, hsm.fderiv]
  ext h
  rw [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
    InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_left]

/-- Binary cross-entropy loss `-(y * log p + (1 - y) * log (1 - p))`. -/
noncomputable def binaryCrossEntropyLoss (p y : ℝ) : ℝ :=
  -(y * Real.log p + (1 - y) * Real.log (1 - p))

/-- Definitional expansion of `binaryCrossEntropyLoss`. -/
theorem binaryCrossEntropyLoss_def (p y : ℝ) :
    binaryCrossEntropyLoss p y = -(y * Real.log p + (1 - y) * Real.log (1 - p)) := by rfl

/-- Derivative of `p ↦ binaryCrossEntropyLoss p y`: `-(y / p) + (1 - y) / (1 - p)`. -/
noncomputable def binaryCrossEntropyGrad (p y : ℝ) : ℝ := -(y / p) + (1 - y) / (1 - p)

/-- Definitional expansion of `binaryCrossEntropyGrad`. -/
theorem binaryCrossEntropyGrad_def (p y : ℝ) :
    binaryCrossEntropyGrad p y = -(y / p) + (1 - y) / (1 - p) := by rfl

/-- Sigmoid–binary cross-entropy derivative cancellation. -/
theorem deriv_sigmoidScalar_mul_binaryCrossEntropyGrad (z y : ℝ) :
    deriv sigmoidScalar z * binaryCrossEntropyGrad (sigmoidScalar z) y = sigmoidScalar z - y := by
  have hp0 : sigmoidScalar z ≠ 0 := (sigmoidScalar_pos z).ne'
  have hp1 : 1 - sigmoidScalar z ≠ 0 := sub_ne_zero.mpr (sigmoidScalar_lt_one z).ne'
  rw [(hasDerivAt_sigmoidScalar z).deriv, binaryCrossEntropyGrad_def]; field_simp [hp0, hp1]; ring

/-- Composite derivative of binary cross-entropy with `sigmoidScalar`. -/
theorem hasDerivAt_binaryCrossEntropyLoss_comp_sigmoidScalar (z y : ℝ) :
    HasDerivAt (fun w ↦ binaryCrossEntropyLoss (sigmoidScalar w) y) (sigmoidScalar z - y) z := by
  have hp0 : sigmoidScalar z ≠ 0 := (sigmoidScalar_pos z).ne'
  have hp1 : 1 - sigmoidScalar z ≠ 0 := sub_ne_zero.mpr (sigmoidScalar_lt_one z).ne'
  have hs := hasDerivAt_sigmoidScalar z
  rw [show (fun w ↦ binaryCrossEntropyLoss (sigmoidScalar w) y) =
    fun w ↦ -(y * Real.log (sigmoidScalar w) + (1 - y) * Real.log (1 - sigmoidScalar w)) from
    funext fun w ↦ binaryCrossEntropyLoss_def _ _]
  refine ((((hs.log hp0).const_mul y).add
    (((hs.const_sub 1).log hp1).const_mul (1 - y))).neg).congr_deriv ?_
  field_simp [hp0, hp1]; ring

end CrossEntropyCancellation

end Papers.arxiv_2603_14831
