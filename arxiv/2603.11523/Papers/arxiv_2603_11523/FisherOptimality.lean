module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingen Pan, "Strict Optimality of Frequency
   and Distribution Estimation Under Local Differential Privacy", arXiv:2603.11523 (v2),
   https://arxiv.org/abs/2603.11523v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2603_11523.UniformPermutation

import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import PaperLib.Statistics.Asymptotic.HajekConvolution.Convolution
import PaperLib.Statistics.Asymptotic.PitmanEfficiency
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Transforms
import TauCeti.Topology.Instances.ENNReal

/-!
# Cramér–Rao Lower Bounds, Optimal Reconstruction, and $P$-Optimality (`arXiv:2603.11523v2`)

Formalizes Sections 3.1–3.2 and Appendix B (`thm:L2_fisher`, `thm:optimized_q`,
`eq:urp_p_optimal` ($\mathcal{L}_2$ part), `thm:var_theta_to_f`, and the $\mathcal{L}_2$
$P$-optimality theorems) of Mingen Pan, *"Strict Optimality of Frequency and Distribution Estimation
Under Local Differential Privacy"* (`arXiv:2603.11523v2`). Source:
`usenix.tex` (lines 432–538, 916–1019).

## Formalization notes
- `usenix.tex:458` prints `+ \theta\theta^T`, whereas Appendix B.1 (`952, 987`) and
  `eq:urp_p_optimal` (`465, 487`) use `- \theta\theta^T`; we use `- Matrix.vecMulVec θ θ`.
- `eq:urp_p_optimal` ($\mathcal{L}_1$ part, `usenix.tex:465`), `eq:urp_l1_optimal`
  (`usenix.tex:504`), and the asymptotic $\mathcal{L}_1$ $P$-optimality claims in `usenix.tex`
  lines 507–509 and 535–537 fail for general asymmetric $P$ (disproved in `Counterexamples.lean` via
  `erratum_p_optimality_l1_asymmetric_counterexample`); accordingly `urp_optRecon_pOptimal_dist` and
  `urp_optRecon_pOptimal_freq` formalize $\mathcal{L}_2$ $P$-optimality, and `StrictLowerBound.lean`
  establishes the global $\mathcal{L}_1$ strict lower bound directly via
  `sum_sqrt_fisherConstrainedInv_diag_ge` rather than through `eq:urp_l1_optimal`.
-/

public section

open scoped BigOperators ENNReal NNReal Matrix RealInnerProductSpace Topology
open MeasureTheory ProbabilityTheory InformationTheory Convexity TauCeti.Probability

namespace Papers.arxiv_2603_11523

open scoped Papers.arxiv_2603_11523

section DefinitionsAndPredicates

variable {d m m₀ n : ℕ}

/-- Unbiased distribution estimator under kernel `M` (`usenix.tex:438-441`). -/
def IsUnbiasedDistEst {M : Fin d → Fin m → ℝ} (hM : IsDiscreteMarkovKernel M) (n : ℕ)
    (est : (Fin n → Fin m) → Fin d → ℝ) : Prop :=
  ∀ θ x, ∫ O, est O x ∂distResponseMeasure hM θ n = (θ.weights x : ℝ)
/-- Characterization of `IsUnbiasedDistEst`. -/
lemma isUnbiasedDistEst_iff {M : Fin d → Fin m → ℝ}
    {hM : IsDiscreteMarkovKernel M} {n : ℕ} {est : (Fin n → Fin m) → Fin d → ℝ} :
    IsUnbiasedDistEst hM n est ↔
      ∀ θ x, ∫ O, est O x ∂distResponseMeasure hM θ n = (θ.weights x : ℝ) := Iff.rfl
/-- Any unbiased linear estimator (`Q * P = 1`, $n \ge 1$) is unbiased for distributions. -/
lemma linearEstimator_isUnbiasedDistEst {M : Fin d → Fin m → ℝ} (hM : IsDiscreteMarkovKernel M)
    {Q : Matrix (Fin d) (Fin m) ℝ} (hQ : IsUnbiasedRecon (perturbMatrix M) Q) (hn : 1 ≤ n) :
    IsUnbiasedDistEst hM n (linearEstimator Q) :=
  fun θ x ↦ (expectation_and_var_linearEstimator_dist hM hQ θ hn x).1

/-- Unbiased frequency estimator under kernel `M` (`usenix.tex:438-441`). -/
def IsUnbiasedFreqEst {M : Fin d → Fin m → ℝ} (hM : IsDiscreteMarkovKernel M)
    (est : (Fin n → Fin m) → Fin d → ℝ) : Prop :=
  ∀ X x, ∫ O, est O x ∂clientResponseMeasure hM X = empiricalFreq X x
/-- Characterization of `IsUnbiasedFreqEst`. -/
lemma isUnbiasedFreqEst_iff {M : Fin d → Fin m → ℝ}
    {hM : IsDiscreteMarkovKernel M} {est : (Fin n → Fin m) → Fin d → ℝ} :
    IsUnbiasedFreqEst hM est ↔
      ∀ X x, ∫ O, est O x ∂clientResponseMeasure hM X = empiricalFreq X x := Iff.rfl
/-- Any unbiased linear estimator (`Q * P = 1`, $n \ge 1$) is an unbiased frequency estimator. -/
lemma linearEstimator_isUnbiasedFreqEst {M : Fin d → Fin m → ℝ} (hM : IsDiscreteMarkovKernel M)
    {Q : Matrix (Fin d) (Fin m) ℝ} (hQ : IsUnbiasedRecon (perturbMatrix M) Q) (hn : 1 ≤ n) :
    IsUnbiasedFreqEst hM (linearEstimator (n := n) Q) :=
  fun X x ↦ linearEstimator_unbiased_freq hM hQ X hn x

/-- $P$-optimality in worst-case distribution $L_2$ loss (`usenix.tex:439-441`). -/
def IsPOptimalDistL2 {M₀ : Fin d → Fin m₀ → ℝ} {M : Fin d → Fin m → ℝ}
    (hM₀ : IsDiscreteMarkovKernel M₀) (hM : IsDiscreteMarkovKernel M) (n : ℕ)
    (est₀ : (Fin n → Fin m₀) → Fin d → ℝ) : Prop :=
  IsUnbiasedDistEst hM₀ n est₀ ∧ ∀ est,
    IsUnbiasedDistEst hM n est → worstDistL2Loss hM₀ est₀ ≤ worstDistL2Loss hM est
/-- Characterization of `IsPOptimalDistL2`. -/
lemma isPOptimalDistL2_iff {M₀ : Fin d → Fin m₀ → ℝ} {M : Fin d → Fin m → ℝ}
    {hM₀ : IsDiscreteMarkovKernel M₀} {hM : IsDiscreteMarkovKernel M} {n : ℕ}
    {est₀ : (Fin n → Fin m₀) → Fin d → ℝ} : IsPOptimalDistL2 hM₀ hM n est₀ ↔
    IsUnbiasedDistEst hM₀ n est₀ ∧ ∀ est,
      IsUnbiasedDistEst hM n est → worstDistL2Loss hM₀ est₀ ≤ worstDistL2Loss hM est := Iff.rfl

/-- $P$-optimality in worst-case frequency $L_2$ loss (`usenix.tex:439-441`). -/
def IsPOptimalFreqL2 {M₀ : Fin d → Fin m₀ → ℝ} {M : Fin d → Fin m → ℝ}
    (hM₀ : IsDiscreteMarkovKernel M₀) (hM : IsDiscreteMarkovKernel M)
    (est₀ : (Fin n → Fin m₀) → Fin d → ℝ) : Prop :=
  IsUnbiasedFreqEst hM₀ est₀ ∧ ∀ est : (Fin n → Fin m) → Fin d → ℝ,
    IsUnbiasedFreqEst hM est → worstFreqL2Loss hM₀ est₀ ≤ worstFreqL2Loss hM est
/-- Characterization of `IsPOptimalFreqL2`. -/
lemma isPOptimalFreqL2_iff {M₀ : Fin d → Fin m₀ → ℝ} {M : Fin d → Fin m → ℝ}
    {hM₀ : IsDiscreteMarkovKernel M₀} {hM : IsDiscreteMarkovKernel M}
    {est₀ : (Fin n → Fin m₀) → Fin d → ℝ} : IsPOptimalFreqL2 hM₀ hM est₀ ↔
    IsUnbiasedFreqEst hM₀ est₀ ∧ ∀ est : (Fin n → Fin m) → Fin d → ℝ,
      IsUnbiasedFreqEst hM est → worstFreqL2Loss hM₀ est₀ ≤ worstFreqL2Loss hM est := Iff.rfl

/-- Asymptotic $P$-optimality in worst-case distribution $L_1$ loss (`usenix.tex:439-441`,
`465-468`, `507-509`). -/
def IsAsymptoticPOptimalDistL1 {M₀ : Fin d → Fin m₀ → ℝ} {M : Fin d → Fin m → ℝ}
    (hM₀ : IsDiscreteMarkovKernel M₀) (hM : IsDiscreteMarkovKernel M)
    (est₀ : (n : ℕ) → (Fin n → Fin m₀) → Fin d → ℝ) : Prop :=
  (∀ n, 1 ≤ n → IsUnbiasedDistEst hM₀ n (est₀ n)) ∧
    ∀ est : (n : ℕ) → (Fin n → Fin m) → Fin d → ℝ,
      (∀ n, 1 ≤ n → IsUnbiasedDistEst hM n (est n)) →
      (Filter.atTop.limsup fun n : ℕ ↦
          ENNReal.ofReal (√(n : ℝ) * worstDistL1Loss hM₀ (est₀ n))) ≤
        Filter.atTop.liminf fun n : ℕ ↦
          ENNReal.ofReal (√(n : ℝ) * worstDistL1Loss hM (est n))
/-- Characterization of `IsAsymptoticPOptimalDistL1`. -/
lemma isAsymptoticPOptimalDistL1_iff {M₀ : Fin d → Fin m₀ → ℝ}
    {M : Fin d → Fin m → ℝ} {hM₀ : IsDiscreteMarkovKernel M₀} {hM : IsDiscreteMarkovKernel M}
    {est₀ : (n : ℕ) → (Fin n → Fin m₀) → Fin d → ℝ} :
    IsAsymptoticPOptimalDistL1 hM₀ hM est₀ ↔
      (∀ n, 1 ≤ n → IsUnbiasedDistEst hM₀ n (est₀ n)) ∧
        ∀ est : (n : ℕ) → (Fin n → Fin m) → Fin d → ℝ,
          (∀ n, 1 ≤ n → IsUnbiasedDistEst hM n (est n)) →
          (Filter.atTop.limsup fun n : ℕ ↦
              ENNReal.ofReal (√(n : ℝ) * worstDistL1Loss hM₀ (est₀ n))) ≤
            Filter.atTop.liminf fun n : ℕ ↦
              ENNReal.ofReal (√(n : ℝ) * worstDistL1Loss hM (est n)) := Iff.rfl

/-- Asymptotic $P$-optimality in worst-case frequency $L_1$ loss (`usenix.tex:439-441`,
`535-537`). -/
def IsAsymptoticPOptimalFreqL1 {M₀ : Fin d → Fin m₀ → ℝ} {M : Fin d → Fin m → ℝ}
    (hM₀ : IsDiscreteMarkovKernel M₀) (hM : IsDiscreteMarkovKernel M)
    (est₀ : (n : ℕ) → (Fin n → Fin m₀) → Fin d → ℝ) : Prop :=
  (∀ n, 1 ≤ n → IsUnbiasedFreqEst hM₀ (est₀ n)) ∧
    ∀ est : (n : ℕ) → (Fin n → Fin m) → Fin d → ℝ,
      (∀ n, 1 ≤ n → IsUnbiasedFreqEst hM (est n)) →
      (Filter.atTop.limsup fun n : ℕ ↦
          ENNReal.ofReal (√(n : ℝ) * worstFreqL1Loss hM₀ (est₀ n))) ≤
        Filter.atTop.liminf fun n : ℕ ↦
          ENNReal.ofReal (√(n : ℝ) * worstFreqL1Loss hM (est n))
/-- Characterization of `IsAsymptoticPOptimalFreqL1`. -/
lemma isAsymptoticPOptimalFreqL1_iff {M₀ : Fin d → Fin m₀ → ℝ}
    {M : Fin d → Fin m → ℝ} {hM₀ : IsDiscreteMarkovKernel M₀} {hM : IsDiscreteMarkovKernel M}
    {est₀ : (n : ℕ) → (Fin n → Fin m₀) → Fin d → ℝ} :
    IsAsymptoticPOptimalFreqL1 hM₀ hM est₀ ↔
      (∀ n, 1 ≤ n → IsUnbiasedFreqEst hM₀ (est₀ n)) ∧
        ∀ est : (n : ℕ) → (Fin n → Fin m) → Fin d → ℝ,
          (∀ n, 1 ≤ n → IsUnbiasedFreqEst hM (est n)) →
          (Filter.atTop.limsup fun n : ℕ ↦
              ENNReal.ofReal (√(n : ℝ) * worstFreqL1Loss hM₀ (est₀ n))) ≤
            Filter.atTop.liminf fun n : ℕ ↦
              ENNReal.ofReal (√(n : ℝ) * worstFreqL1Loss hM (est n)) := Iff.rfl

/-- Boundedness of `distL2Loss` over the simplex. -/
lemma bddAbove_range_distL2Loss {M : Fin d → Fin m → ℝ} (hM : IsDiscreteMarkovKernel M)
    (est : (Fin n → Fin m) → Fin d → ℝ) :
    BddAbove (Set.range fun θ : StdSimplex NNReal (Fin d) ↦ distL2Loss hM est θ) := by
  refine ⟨∑ O : Fin n → Fin m, ∑ x : Fin d, (|est O x| + 1) ^ 2, ?_⟩
  rintro _ ⟨θ, rfl⟩; dsimp only; rw [distL2Loss_def]
  have hθ_sum : ∑ y : Fin d, (θ.weights y : ℝ) = 1 := by exact_mod_cast θ.total_of_fintype
  have hle_pt : ∀ O, ∑ x, (est O x - (θ.weights x : ℝ)) ^ 2 ≤
      ∑ O' : Fin n → Fin m, ∑ x : Fin d, (|est O' x| + 1) ^ 2 := fun O ↦
    (Finset.sum_le_sum fun x _ ↦ by
      have h1 : (θ.weights x : ℝ) ≤ 1 := hθ_sum ▸
        Finset.single_le_sum (fun y _ ↦ (θ.weights y).coe_nonneg) (Finset.mem_univ x)
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ((abs_sub (est O x) _).trans
        (by rw [abs_of_nonneg (θ.weights x).coe_nonneg]; linarith)) 2).trans
      (Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ O))
  exact (integral_mono Integrable.of_finite (integrable_const _) hle_pt).trans_eq (by simp)

/-- Entrywise reciprocal diagonal matrix $\mathrm{diag}(w_o^{-1})$ guarding zero entries. -/
noncomputable def invDiag (w : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal fun o ↦ (w o)⁻¹
/-- Unfolding formula for `invDiag`. -/
lemma invDiag_def (w : Fin m → ℝ) : invDiag w = Matrix.diagonal fun o ↦ (w o)⁻¹ := by rfl
/-- Entrywise evaluation of `invDiag`. -/
@[simp, grind =] lemma invDiag_apply (w : Fin m → ℝ) (i j : Fin m) :
    invDiag w i j = if i = j then (w i)⁻¹ else 0 := by rw [invDiag_def, Matrix.diagonal_apply]
/-- When all entries of `w` are nonzero, `invDiag w = (Matrix.diagonal w)⁻¹`. -/
lemma invDiag_eq_diagonal_inv {w : Fin m → ℝ} (hw : ∀ o, w o ≠ 0) :
    invDiag w = (Matrix.diagonal w)⁻¹ :=
  (Matrix.inv_eq_left_inv (by
    rw [invDiag_def, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun o ↦ inv_mul_cancel₀ (hw o)))).symm

/-- Unconstrained Fisher matrix $\mathscr{I}_U = P^T \mathrm{diag}(P\theta)^{-1} P$. -/
noncomputable def fisherUnconstrained (P : Matrix (Fin m) (Fin d) ℝ) (θ : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ := Pᵀ * invDiag (P *ᵥ θ) * P
/-- Unfolding formula for `fisherUnconstrained`. -/
lemma fisherUnconstrained_def (P : Matrix (Fin m) (Fin d) ℝ) (θ : Fin d → ℝ) :
    fisherUnconstrained P θ = Pᵀ * invDiag (P *ᵥ θ) * P := by rfl

/-- Constrained FIM generalized inverse $\mathscr{I}_C^+ = \mathscr{I}_U^{-1} - \theta\theta^T$
(`usenix.tex:952, 987`). -/
noncomputable def fisherConstrainedInv (P : Matrix (Fin m) (Fin d) ℝ) (θ : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ := (fisherUnconstrained P θ)⁻¹ - Matrix.vecMulVec θ θ
/-- Unfolding formula for `fisherConstrainedInv`. -/
lemma fisherConstrainedInv_def (P : Matrix (Fin m) (Fin d) ℝ) (θ : Fin d → ℝ) :
    fisherConstrainedInv P θ = (fisherUnconstrained P θ)⁻¹ - Matrix.vecMulVec θ θ := by rfl
/-- Entrywise evaluation of `fisherConstrainedInv`. -/
lemma fisherConstrainedInv_apply (P : Matrix (Fin m) (Fin d) ℝ) (θ : Fin d → ℝ) (x y : Fin d) :
    fisherConstrainedInv P θ x y = (fisherUnconstrained P θ)⁻¹ x y - θ x * θ y := by
  rw [fisherConstrainedInv_def, Matrix.sub_apply, Matrix.vecMulVec_apply]

/-- Theoretical $L_2$ lower bound $L_2^\downarrow(P, \theta, n) =
\frac{1}{n}\mathrm{Tr}(\mathscr{I}_C^+)$. -/
noncomputable def distL2LowerBound (P : Matrix (Fin m) (Fin d) ℝ)
    (θ : StdSimplex NNReal (Fin d)) (n : ℕ) : ℝ :=
  Matrix.trace (fisherConstrainedInv P fun x ↦ (θ.weights x : ℝ)) / (n : ℝ)
/-- Unfolding formula for `distL2LowerBound`. -/
lemma distL2LowerBound_def (P : Matrix (Fin m) (Fin d) ℝ) (θ : StdSimplex NNReal (Fin d))
    (n : ℕ) : distL2LowerBound P θ n =
    Matrix.trace (fisherConstrainedInv P fun x ↦ (θ.weights x : ℝ)) / (n : ℝ) := by rfl

/-- Theoretical asymptotic $L_1$ lower bound $L_1^\downarrow(P, \theta, n) =
\sum_x \sqrt{\frac{2}{n\pi}(\mathscr{I}_C^+)_{x,x}}$. -/
noncomputable def distL1LowerBound (P : Matrix (Fin m) (Fin d) ℝ)
    (θ : StdSimplex NNReal (Fin d)) (n : ℕ) : ℝ :=
  ∑ x : Fin d, √(2 * fisherConstrainedInv P (fun y ↦ (θ.weights y : ℝ)) x x / ((n : ℝ) * Real.pi))
/-- Unfolding formula for `distL1LowerBound`. -/
lemma distL1LowerBound_def (P : Matrix (Fin m) (Fin d) ℝ) (θ : StdSimplex NNReal (Fin d))
    (n : ℕ) : distL1LowerBound P θ n = ∑ x : Fin d,
    √(2 * fisherConstrainedInv P (fun y ↦ (θ.weights y : ℝ)) x x / ((n : ℝ) * Real.pi)) := by rfl

/-- Optimal reconstruction matrix $Q^* = (P^T \overline{P}^{-1} P)^{-1} P^T \overline{P}^{-1}$
(`thm:optimized_q`, `usenix.tex:483`). -/
noncomputable def optReconMatrix (P : Matrix (Fin m) (Fin d) ℝ) : Matrix (Fin d) (Fin m) ℝ :=
  (fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ)))⁻¹ * Pᵀ * invDiag (avgRowVec P)
/-- Unfolding formula for `optReconMatrix`. -/
lemma optReconMatrix_def (P : Matrix (Fin m) (Fin d) ℝ) : optReconMatrix P =
    (fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ)))⁻¹ * Pᵀ * invDiag (avgRowVec P) := by rfl

/-- Tangent-space perturbation of $\theta$ along $u$ by step $t$, defaulting to $\theta$ outside
the simplex. -/
noncomputable def simplexPerturb (θ : StdSimplex NNReal (Fin d)) (u : Fin d → ℝ) (t : ℝ) :
    StdSimplex NNReal (Fin d) := by
  classical
  exact if h : (∀ y : Fin d, 0 ≤ (θ.weights y : ℝ) + t * u y) ∧ ∑ y : Fin d, u y = 0 then
    { weights := Finsupp.equivFunOnFinite.symm fun y ↦ Real.toNNReal ((θ.weights y : ℝ) + t * u y)
      nonneg := fun _ ↦ bot_le
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp)]; refine NNReal.coe_injective ?_
        simp only [NNReal.coe_sum, NNReal.coe_one, Finsupp.coe_equivFunOnFinite_symm]
        rw [Finset.sum_congr rfl fun y _ ↦ Real.coe_toNNReal _ (h.1 y), Finset.sum_add_distrib,
          ← Finset.mul_sum, h.2, mul_zero, add_zero]; exact_mod_cast θ.total_of_fintype }
  else θ
/-- At $t = 0$, `simplexPerturb θ u 0 = θ`. -/
@[simp] lemma simplexPerturb_zero (θ : StdSimplex NNReal (Fin d)) (u : Fin d → ℝ) :
    simplexPerturb θ u 0 = θ := by
  classical
  dsimp only [simplexPerturb]; split_ifs
  · ext y; simp
  · rfl
/-- Coordinate weights of `simplexPerturb` when $\theta + t u \ge 0$ and $\sum u = 0$. -/
lemma simplexPerturb_weights_of_nonneg {θ : StdSimplex NNReal (Fin d)} {u : Fin d → ℝ} {t : ℝ}
    (hnn : ∀ y : Fin d, 0 ≤ (θ.weights y : ℝ) + t * u y) (hsum : ∑ y : Fin d, u y = 0)
    (y : Fin d) : ((simplexPerturb θ u t).weights y : ℝ) = (θ.weights y : ℝ) + t * u y := by
  classical
  dsimp only [simplexPerturb]; split_ifs with hc
  exacts [Real.coe_toNNReal _ (hnn y), absurd ⟨hnn, hsum⟩ hc]

end DefinitionsAndPredicates

section FisherInformationAndCramerRao

variable {d m n : ℕ}

private lemma integral_distResponseMeasure_fintype {M : Fin d → Fin m → ℝ}
    (hM : IsDiscreteMarkovKernel M) (θ : StdSimplex NNReal (Fin d)) (n : ℕ)
    (f : (Fin n → Fin m) → ℝ) : ∫ O, f O ∂distResponseMeasure hM θ n = ∑ O : Fin n → Fin m,
    (∏ i : Fin n, Matrix.mulVec (perturbMatrix M) (fun x ↦ (θ.weights x : ℝ)) (O i)) * f O := by
  rw [distResponseMeasure_def, integral_fintype Integrable.of_finite]
  simp only [sampleMeasure_real_singleton, smul_eq_mul, categoricalMeasure_real_singleton,
    pushSimplex_weights_eq_mulVec]
private lemma eq_zero_of_perturb_mulVec_eq_zero {M : Fin d → Fin m → ℝ}
    (hM : IsDiscreteMarkovKernel M) {θ : Fin d → ℝ} (hθ_pos : ∀ x : Fin d, 0 < θ x)
    {o : Fin m} (hz : (perturbMatrix M *ᵥ θ) o = 0) (x : Fin d) : perturbMatrix M o x = 0 :=
  (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ mul_nonneg
    (perturbMatrix_nonneg hM o y) (hθ_pos y).le).mp (by simpa [Matrix.mulVec_apply_eq_sum]
    using hz) x (Finset.mem_univ x))).resolve_right (hθ_pos x).ne'
private lemma mulVec_eq_zero_of_perturb_mulVec_eq_zero {M : Fin d → Fin m → ℝ}
    (hM : IsDiscreteMarkovKernel M) {θ : Fin d → ℝ} (hθ_pos : ∀ x : Fin d, 0 < θ x)
    (u : Fin d → ℝ) {o : Fin m} (hz : (perturbMatrix M *ᵥ θ) o = 0) :
    (perturbMatrix M *ᵥ u) o = 0 := by
  rw [Matrix.mulVec_apply_eq_sum]
  exact Finset.sum_eq_zero fun x _ ↦ by
    rw [eq_zero_of_perturb_mulVec_eq_zero hM hθ_pos hz x, zero_mul]
private lemma dotProduct_fisherUnconstrained_mulVec (P : Matrix (Fin m) (Fin d) ℝ)
    (θ v w : Fin d → ℝ) : v ⬝ᵥ (fisherUnconstrained P θ *ᵥ w) =
    ∑ o : Fin m, (P *ᵥ v) o * (P *ᵥ w) o * ((P *ᵥ θ) o)⁻¹ := by
  rw [fisherUnconstrained_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [dotProduct, invDiag_def, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma fisherUnconstrained_isHermitian (P : Matrix (Fin m) (Fin d) ℝ) (θ : Fin d → ℝ) :
    (fisherUnconstrained P θ).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, fisherUnconstrained_def, Matrix.IsSymm, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, invDiag_def, Matrix.diagonal_transpose,
    Matrix.mul_assoc]

/-- Positive definiteness of $\mathscr{I}_U$ when `P.mulVec` is injective and $\theta > 0$. -/
theorem fisherUnconstrained_posDef {M : Fin d → Fin m → ℝ} (hM : IsDiscreteMarkovKernel M)
    (hInj : Function.Injective (perturbMatrix M).mulVec) {θ : Fin d → ℝ}
    (hθ_pos : ∀ x : Fin d, 0 < θ x) : (fisherUnconstrained (perturbMatrix M) θ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (fisherUnconstrained_isHermitian _ _) fun v hv ↦ ?_
  simp only [star_trivial, dotProduct_fisherUnconstrained_mulVec]
  obtain ⟨o₀, ho₀⟩ := Function.ne_iff.mp fun h0 ↦ hv (hInj (h0.trans (Matrix.mulVec_zero _).symm))
  have hnn (o : Fin m) : 0 ≤ (perturbMatrix M *ᵥ θ) o := by
    rw [Matrix.mulVec_apply_eq_sum]
    exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (perturbMatrix_nonneg hM o x) (hθ_pos x).le
  exact Finset.sum_pos' (fun o _ ↦ mul_nonneg (mul_self_nonneg _) (inv_nonneg.mpr (hnn o)))
    ⟨o₀, Finset.mem_univ o₀, mul_pos (mul_self_pos.mpr ho₀) (inv_pos.mpr (lt_of_le_of_ne (hnn o₀)
      fun h0 ↦ ho₀ (mulVec_eq_zero_of_perturb_mulVec_eq_zero hM hθ_pos v h0.symm)))⟩

/-- Invertibility of `fisherUnconstrained (perturbMatrix M) θ` under `hInj` and `θ > 0`. -/
lemma fisherUnconstrained_isUnit {M : Fin d → Fin m → ℝ} (hM : IsDiscreteMarkovKernel M)
    (hInj : Function.Injective (perturbMatrix M).mulVec) {θ : Fin d → ℝ}
    (hθ_pos : ∀ x : Fin d, 0 < θ x) : IsUnit (fisherUnconstrained (perturbMatrix M) θ) :=
  (fisherUnconstrained_posDef hM hInj hθ_pos).isUnit

/-- $\mathscr{I}_U \theta = \mathbf{1}_d$ whenever $\theta > 0$ (`usenix.tex:954`). -/
lemma fisherUnconstrained_mulVec_theta {M : Fin d → Fin m → ℝ} (hM : IsDiscreteMarkovKernel M)
    {θ : Fin d → ℝ} (hθ_pos : ∀ x : Fin d, 0 < θ x) :
    fisherUnconstrained (perturbMatrix M) θ *ᵥ θ = allOnesVec d := by
  ext x; rw [fisherUnconstrained_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.mulVec_apply_eq_sum, allOnesVec_apply]
  refine (Finset.sum_congr rfl fun o _ ↦ ?_).trans (sum_perturbMatrix_col hM x)
  simp only [Matrix.transpose_apply, invDiag_def, Matrix.mulVec_diagonal]
  by_cases ho : (perturbMatrix M *ᵥ θ) o = 0
  · rw [eq_zero_of_perturb_mulVec_eq_zero hM hθ_pos ho x]; simp [ho]
  · simp [inv_mul_cancel₀ ho]

/-- $\mathscr{I}_U^{-1} \mathbf{1}_d = \theta$ (`usenix.tex:955`). -/
lemma fisherUnconstrained_inv_mulVec_allOnes {M : Fin d → Fin m → ℝ}
    (hM : IsDiscreteMarkovKernel M) (hInj : Function.Injective (perturbMatrix M).mulVec)
    {θ : Fin d → ℝ} (hθ_pos : ∀ x : Fin d, 0 < θ x) :
    (fisherUnconstrained (perturbMatrix M) θ)⁻¹ *ᵥ allOnesVec d = θ := by
  let _ := (fisherUnconstrained_isUnit hM hInj hθ_pos).invertible
  exact Matrix.inv_mulVec_eq_vec (fisherUnconstrained_mulVec_theta hM hθ_pos).symm

/-- Symmetry of `fisherConstrainedInv P θ`. -/
lemma fisherConstrainedInv_isSymm (P : Matrix (Fin m) (Fin d) ℝ) (θ : Fin d → ℝ) :
    (fisherConstrainedInv P θ).IsSymm := by
  have hs := Matrix.isHermitian_iff_isSymm.mp (fisherUnconstrained_isHermitian P θ)
  ext x y; rw [Matrix.transpose_apply, fisherConstrainedInv_apply, fisherConstrainedInv_apply,
    ← Matrix.transpose_apply (fisherUnconstrained P θ)⁻¹ y x, hs.inv.eq, mul_comm]

private lemma mulVec_vecMulVec (a b v : Fin d → ℝ) :
    Matrix.vecMulVec a b *ᵥ v = (b ⬝ᵥ v) • a := by
  ext i
  simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum, mul_left_comm, mul_comm]

/-- $\mathscr{I}_C^+ \mathbf{1}_d = 0$ when $\sum_x \theta_x = 1$ and $\theta > 0$. -/
lemma fisherConstrainedInv_mulVec_allOnes {M : Fin d → Fin m → ℝ}
    (hM : IsDiscreteMarkovKernel M) (hInj : Function.Injective (perturbMatrix M).mulVec)
    {θ : Fin d → ℝ} (hθ_pos : ∀ x : Fin d, 0 < θ x) (hθ_sum : ∑ x : Fin d, θ x = 1) :
    fisherConstrainedInv (perturbMatrix M) θ *ᵥ allOnesVec d = 0 := by
  rw [fisherConstrainedInv_def, Matrix.sub_mulVec,
    fisherUnconstrained_inv_mulVec_allOnes hM hInj hθ_pos, mulVec_vecMulVec,
    show θ ⬝ᵥ allOnesVec d = 1 by simpa [dotProduct] using hθ_sum, one_smul, sub_self]

/-- Every vector $u = \mathscr{I}_C^+ w$ lies in the simplex tangent space $\sum_x u_x = 0$. -/
lemma sum_fisherConstrainedInv_mulVec {M : Fin d → Fin m → ℝ} (hM : IsDiscreteMarkovKernel M)
    (hInj : Function.Injective (perturbMatrix M).mulVec) {θ : Fin d → ℝ}
    (hθ_pos : ∀ x : Fin d, 0 < θ x) (hθ_sum : ∑ x : Fin d, θ x = 1) (w : Fin d → ℝ) :
    ∑ x : Fin d, (fisherConstrainedInv (perturbMatrix M) θ *ᵥ w) x = 0 := by
  rw [show ∑ x, (fisherConstrainedInv (perturbMatrix M) θ *ᵥ w) x =
      allOnesVec d ⬝ᵥ (fisherConstrainedInv (perturbMatrix M) θ *ᵥ w) by simp [dotProduct],
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (fisherConstrainedInv_isSymm _ _).eq,
    fisherConstrainedInv_mulVec_allOnes hM hInj hθ_pos hθ_sum, zero_dotProduct]

/-- Key quadratic identity: $(\mathscr{I}_C^+ w)^T \mathscr{I}_U (\mathscr{I}_C^+ w) =
w^T \mathscr{I}_C^+ w$. -/
lemma dotProduct_fisherUnconstrained_fisherConstrainedInv {M : Fin d → Fin m → ℝ}
    (hM : IsDiscreteMarkovKernel M) (hInj : Function.Injective (perturbMatrix M).mulVec)
    {θ : Fin d → ℝ} (hθ_pos : ∀ x : Fin d, 0 < θ x) (hθ_sum : ∑ x : Fin d, θ x = 1)
    (w : Fin d → ℝ) : let u := fisherConstrainedInv (perturbMatrix M) θ *ᵥ w
    u ⬝ᵥ (fisherUnconstrained (perturbMatrix M) θ *ᵥ u) =
      w ⬝ᵥ (fisherConstrainedInv (perturbMatrix M) θ *ᵥ w) := by
  intro u; let _ := (fisherUnconstrained_isUnit hM hInj hθ_pos).invertible
  have hIu : fisherUnconstrained (perturbMatrix M) θ *ᵥ u = w - (θ ⬝ᵥ w) • allOnesVec d := by
    dsimp only [u]; rw [fisherConstrainedInv_def, Matrix.sub_mulVec, Matrix.mulVec_sub,
      Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec, mulVec_vecMulVec,
      Matrix.mulVec_smul, fisherUnconstrained_mulVec_theta hM hθ_pos]
  rw [hIu, dotProduct_sub, dotProduct_smul, show u ⬝ᵥ allOnesVec d = 0 by
    simpa [dotProduct] using sum_fisherConstrainedInv_mulVec hM hInj hθ_pos hθ_sum w,
    smul_zero, sub_zero, dotProduct_comm]

/-- Nonnegativity of diagonal entries $(\mathscr{I}_C^+)_{x,x} \ge 0$ when $\theta > 0$. -/
lemma fisherConstrainedInv_diag_nonneg {M : Fin d → Fin m → ℝ} (hM : IsDiscreteMarkovKernel M)
    (hInj : Function.Injective (perturbMatrix M).mulVec) (θ : StdSimplex NNReal (Fin d))
    (hθ_pos : ∀ y : Fin d, 0 < (θ.weights y : ℝ)) (x : Fin d) :
    0 ≤ fisherConstrainedInv (perturbMatrix M) (fun y ↦ (θ.weights y : ℝ)) x x := by
  have hθ_sum : ∑ y : Fin d, (θ.weights y : ℝ) = 1 := by exact_mod_cast θ.total_of_fintype
  have hq := dotProduct_fisherUnconstrained_fisherConstrainedInv hM hInj hθ_pos hθ_sum
    (Pi.single x 1)
  simp only [single_dotProduct, one_mul, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
    Matrix.col_apply] at hq
  rw [← hq]; exact (fisherUnconstrained_posDef hM hInj hθ_pos).posSemidef.dotProduct_mulVec_nonneg _

private lemma cramerRao_dir_props {M : Fin d → Fin m → ℝ} (hM : IsDiscreteMarkovKernel M)
    (hInj : Function.Injective (perturbMatrix M).mulVec) (θ : StdSimplex NNReal (Fin d))
    (hθ_pos : ∀ y : Fin d, 0 < (θ.weights y : ℝ)) (x : Fin d) :
    let P := perturbMatrix M; let θv : Fin d → ℝ := fun y ↦ (θ.weights y : ℝ)
    let u := fisherConstrainedInv P θv *ᵥ Pi.single x 1
    (∑ y : Fin d, u y = 0) ∧ u x = fisherConstrainedInv P θv x x ∧
      u ⬝ᵥ (fisherUnconstrained P θv *ᵥ u) = fisherConstrainedInv P θv x x := by
  have hθ_sum : ∑ y : Fin d, (θ.weights y : ℝ) = 1 := by exact_mod_cast θ.total_of_fintype
  refine ⟨sum_fisherConstrainedInv_mulVec hM hInj hθ_pos hθ_sum _,
    by simp [Matrix.mulVec_single, MulOpposite.op_one, one_smul], ?_⟩
  rw [dotProduct_fisherUnconstrained_fisherConstrainedInv hM hInj hθ_pos hθ_sum]
  simp [single_dotProduct, Matrix.mulVec_single, MulOpposite.op_one, one_smul]
private lemma integral_score_u_eq_zero {M : Fin d → Fin m → ℝ} (hM : IsDiscreteMarkovKernel M)
    (θ : StdSimplex NNReal (Fin d)) (hθ_pos : ∀ y : Fin d, 0 < (θ.weights y : ℝ))
    {u : Fin d → ℝ} (hu_sum : ∑ y : Fin d, u y = 0) :
    ∫ o, (perturbMatrix M *ᵥ u) o / (perturbMatrix M *ᵥ fun y ↦ (θ.weights y : ℝ)) o
      ∂categoricalMeasure (pushSimplex hM θ) = 0 := by
  rw [integral_categoricalMeasure]
  have ht (o : Fin m) : ((pushSimplex hM θ).weights o : ℝ) *
      ((perturbMatrix M *ᵥ u) o / (perturbMatrix M *ᵥ fun y ↦ (θ.weights y : ℝ)) o) =
      (perturbMatrix M *ᵥ u) o := by
    rw [pushSimplex_weights_eq_mulVec]
    by_cases ho : (perturbMatrix M *ᵥ fun y ↦ (θ.weights y : ℝ)) o = 0
    · simp [ho, mulVec_eq_zero_of_perturb_mulVec_eq_zero hM hθ_pos u ho]
    · field_simp [ho]
  simp_rw [smul_eq_mul, ht, Matrix.mulVec_apply_eq_sum]; rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sum_perturbMatrix_col hM, one_mul]; exact hu_sum
private lemma integral_score_u_sq_eq {M : Fin d → Fin m → ℝ} (hM : IsDiscreteMarkovKernel M)
    (θ : StdSimplex NNReal (Fin d)) (hθ_pos : ∀ y : Fin d, 0 < (θ.weights y : ℝ)) (u : Fin d → ℝ) :
    ∫ o, ((perturbMatrix M *ᵥ u) o / (perturbMatrix M *ᵥ fun y ↦ (θ.weights y : ℝ)) o) ^ 2
      ∂categoricalMeasure (pushSimplex hM θ) =
      u ⬝ᵥ (fisherUnconstrained (perturbMatrix M) (fun y ↦ (θ.weights y : ℝ)) *ᵥ u) := by
  rw [integral_categoricalMeasure, dotProduct_fisherUnconstrained_mulVec]
  refine Finset.sum_congr rfl fun o _ ↦ ?_; rw [pushSimplex_weights_eq_mulVec, smul_eq_mul]
  by_cases ho : (perturbMatrix M *ᵥ fun y ↦ (θ.weights y : ℝ)) o = 0
  · simp [ho, mulVec_eq_zero_of_perturb_mulVec_eq_zero hM hθ_pos u ho]
  · field_simp [ho]
private lemma integral_est_mul_score_eq {M : Fin d → Fin m → ℝ} (hM : IsDiscreteMarkovKernel M)
    {n : ℕ} {est : (Fin n → Fin m) → Fin d → ℝ} (hunb : IsUnbiasedDistEst hM n est)
    (θ : StdSimplex NNReal (Fin d)) (hθ_pos : ∀ y : Fin d, 0 < (θ.weights y : ℝ))
    (x : Fin d) {u : Fin d → ℝ} (hu_sum : ∑ y : Fin d, u y = 0) :
    let P := perturbMatrix M; let θv : Fin d → ℝ := fun y ↦ (θ.weights y : ℝ)
    ∫ O, est O x * (∑ i : Fin n, (P *ᵥ u) (O i) / (P *ᵥ θv) (O i)) ∂distResponseMeasure hM θ n =
      u x := by
  intro P θv; let s : Fin m → ℝ := fun o ↦ (P *ᵥ u) o / (P *ᵥ θv) o
  let φ : ℝ → ℝ := fun t ↦ ∑ O, (∏ i : Fin n, (P *ᵥ (θv + t • u)) (O i)) * est O x
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y : Fin d, 0 < θv y + t * u y := Filter.eventually_all.mpr
    fun y ↦ (Continuous.continuousAt (by fun_prop)).eventually
      (Ioi_mem_nhds (by simpa [θv] using hθ_pos y))
  have hφ_ev : φ =ᶠ[𝓝 0] fun t : ℝ ↦ θv x + t * u x := hev.mono fun t ht ↦ by
    have hw : (fun y : Fin d ↦ ((simplexPerturb θ u t).weights y : ℝ)) = θv + t • u :=
      funext fun y ↦ simplexPerturb_weights_of_nonneg (fun y ↦ (ht y).le) hu_sum y
    have h := (isUnbiasedDistEst_iff.mp hunb) (simplexPerturb θ u t) x
    rw [integral_distResponseMeasure_fintype, hw] at h
    have hwx := congr_fun hw x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hwx
    dsimp only; rw [← hwx, ← h]
  have hderiv_φ : HasDerivAt φ (∑ O : Fin n → Fin m,
      (∏ j : Fin n, (P *ᵥ θv) (O j)) * (est O x * ∑ i : Fin n, s (O i))) 0 := by
    refine HasDerivAt.fun_sum fun O _ ↦ ?_
    have ht : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        HasDerivAt (fun t : ℝ ↦ (P *ᵥ (θv + t • u)) (O i)) ((P *ᵥ u) (O i)) 0 := fun i _ ↦ by
      rw [show (fun t : ℝ ↦ (P *ᵥ (θv + t • u)) (O i)) = fun t ↦ (P *ᵥ θv) (O i) +
        t * (P *ᵥ u) (O i) from funext fun t ↦ by rw [Matrix.mulVec_add, Matrix.mulVec_smul]; simp]
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const ((P *ᵥ u) (O i))).const_add ((P *ᵥ θv) (O i))
    have hp := (HasDerivAt.fun_finsetProd ht).mul_const (est O x)
    simp only [smul_eq_mul, zero_smul, add_zero] at hp; refine hp.congr_deriv ?_
    have hi (i : Fin n) : (∏ j ∈ Finset.univ.erase i, (P *ᵥ θv) (O j)) * (P *ᵥ u) (O i) =
        (∏ j : Fin n, (P *ᵥ θv) (O j)) * s (O i) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ (P *ᵥ θv) (O j)) (Finset.mem_univ i)]
      by_cases ho : (P *ᵥ θv) (O i) = 0
      · simp only [s, ho, div_zero, mul_zero, mul_eq_zero]
        exact Or.inr (mulVec_eq_zero_of_perturb_mulVec_eq_zero hM hθ_pos u ho)
      · dsimp only [s]; field_simp [ho]
    simp_rw [hi, ← Finset.mul_sum]; ring
  rw [integral_distResponseMeasure_fintype]
  have hd0 : HasDerivAt (fun t : ℝ ↦ θv x + t * u x) (u x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (u x)).const_add (θv x)
  exact ((hd0.congr_of_eventuallyEq hφ_ev).unique hderiv_φ).symm
private lemma integral_and_var_sampleMeasure_sum {α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (n : ℕ) (c : ℝ)
    (g : α → ℝ) :
    (∫ X : Fin n → α, (∑ i : Fin n, c * g (X i)) ∂sampleMeasure ν n = (n : ℝ) * c * ∫ a, g a ∂ν) ∧
      Var[fun X : Fin n → α ↦ ∑ i : Fin n, c * g (X i); sampleMeasure ν n] =
        (n : ℝ) * c ^ 2 * Var[g; ν] := by
  let μ := sampleMeasure ν n; have hμ : μ = Measure.pi fun _ : Fin n ↦ ν := sampleMeasure_def ν n
  have hmean : ∫ X : Fin n → α, (∑ i : Fin n, c * g (X i)) ∂μ = (n : ℝ) * c * ∫ a, g a ∂ν := by
    rw [MeasureTheory.integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
    have hi (i : Fin n) : ∫ X, c * g (X i) ∂μ = c * ∫ a, g a ∂ν := by
      rw [integral_const_mul, hμ, integral_comp_eval (μ := fun _ : Fin n ↦ ν)
        (measurable_of_finite g).aestronglyMeasurable]
    simp_rw [hi, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_assoc]
  refine ⟨hmean, ?_⟩
  have hindep : Pairwise fun i j : Fin n ↦
      IndepFun (fun X : Fin n → α ↦ g (X i)) (fun X ↦ g (X j)) μ := fun i j hij ↦
    ((by rw [hμ]; exact iIndepFun_pi (μ := fun _ : Fin n ↦ ν) (fun _ ↦ aemeasurable_id) :
      iIndepFun (fun i (X : Fin n → α) ↦ X i) μ).indepFun hij).comp
      (measurable_of_finite g) (measurable_of_finite g)
  have hvar_i (i : Fin n) : Var[fun X : Fin n → α ↦ g (X i); μ] = Var[g; ν] :=
    (by rw [hμ]; exact measurePreserving_eval (fun _ ↦ ν) i :
      MeasurePreserving (Function.eval i) μ ν).variance_fun_comp
      (measurable_of_finite g).aemeasurable
  rw [variance_weighted_coordinate_sum (fun _ : Fin n ↦ c) (fun _ ↦ MemLp.of_discrete) hindep]
  simp_rw [hvar_i, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_assoc]

/-- Cramér–Rao coordinate variance lower bound (`thm:L2_fisher`, Appendix B.1
`usenix.tex:916-988`): $\mathrm{Var}(\hat{\theta}_x) \ge \frac{1}{n}(\mathscr{I}_C^+)_{x,x}$. -/
theorem cramerRao_var_ge {M : Fin d → Fin m → ℝ} (hM : IsDiscreteMarkovKernel M)
    (hInj : Function.Injective (perturbMatrix M).mulVec) (hn : 1 ≤ n)
    (θ : StdSimplex NNReal (Fin d)) (hθ_pos : ∀ y : Fin d, 0 < (θ.weights y : ℝ))
    {est : (Fin n → Fin m) → Fin d → ℝ} (hunb : IsUnbiasedDistEst hM n est) (x : Fin d) :
    0 ≤ fisherConstrainedInv (perturbMatrix M) (fun y ↦ (θ.weights y : ℝ)) x x ∧
      fisherConstrainedInv (perturbMatrix M) (fun y ↦ (θ.weights y : ℝ)) x x / (n : ℝ) ≤
        Var[fun O ↦ est O x; distResponseMeasure hM θ n] := by
  let P := perturbMatrix M; let θv : Fin d → ℝ := fun y ↦ (θ.weights y : ℝ)
  let μ := distResponseMeasure hM θ n; let v_xx := fisherConstrainedInv P θv x x
  let u := fisherConstrainedInv P θv *ᵥ Pi.single x 1
  obtain ⟨hu_sum, hu_x, hu_quad⟩ := cramerRao_dir_props hM hInj θ hθ_pos x
  let ω : Fin m → ℝ := fun o ↦ (P *ᵥ u) o / (P *ᵥ θv) o
  let S_u : (Fin n → Fin m) → ℝ := fun O ↦ ∑ i : Fin n, ω (O i)
  obtain ⟨hS_mean, hS_var⟩ :=
    integral_and_var_sampleMeasure_sum (categoricalMeasure (pushSimplex hM θ)) n 1 ω
  have h1 : ∫ o, ω o ∂categoricalMeasure (pushSimplex hM θ) = 0 :=
    integral_score_u_eq_zero hM θ hθ_pos hu_sum
  simp only [one_mul, one_pow, ← distResponseMeasure_def] at hS_mean hS_var
  rw [h1, mul_zero] at hS_mean
  have hS_sq : ∫ O, (S_u O) ^ 2 ∂μ = (n : ℝ) * v_xx := by
    rw [variance_eq_integral (measurable_of_finite _).aemeasurable, hS_mean,
      variance_eq_sub MemLp.of_discrete, h1] at hS_var
    simpa [S_u, μ, ω, P, θv, Pi.pow_apply, (integral_score_u_sq_eq hM θ hθ_pos u).trans hu_quad]
      using hS_var
  have hcov : ∫ O, (est O x - θv x) * S_u O ∂μ = v_xx := by
    rw [show (fun O ↦ (est O x - θv x) * S_u O) = fun O ↦ est O x * S_u O - θv x * S_u O from
      funext fun O ↦ by ring, integral_sub Integrable.of_finite Integrable.of_finite,
      integral_const_mul, hS_mean, mul_zero, sub_zero]
    exact (integral_est_mul_score_eq hM hunb θ hθ_pos x hu_sum).trans hu_x
  have hexp : ∫ O, (S_u O - (n : ℝ) * (est O x - θv x)) ^ 2 ∂μ =
      (n : ℝ) * ((n : ℝ) * Var[fun O ↦ est O x; μ] - v_xx) := by
    rw [show (fun O ↦ (S_u O - (n : ℝ) * (est O x - θv x)) ^ 2) = fun O ↦ (S_u O) ^ 2 -
        2 * (n : ℝ) * ((est O x - θv x) * S_u O) + (n : ℝ) ^ 2 * (est O x - θv x) ^ 2 from
        funext fun O ↦ by ring, integral_add Integrable.of_finite Integrable.of_finite,
      integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul,
      integral_const_mul, hS_sq, hcov, variance_eq_integral (measurable_of_finite _).aemeasurable,
      (isUnbiasedDistEst_iff.mp hunb) θ x]; ring
  have hn_pos : (0 : ℝ) < n := by positivity
  exact ⟨fisherConstrainedInv_diag_nonneg hM hInj θ hθ_pos x, (div_le_iff₀' hn_pos).mpr (by
    linarith [nonneg_of_mul_nonneg_right
      ((integral_nonneg fun _ ↦ sq_nonneg _).trans_eq hexp) hn_pos])⟩

/-- Cramér–Rao $L_2$ lower bound (`thm:L2_fisher`, `usenix.tex:455`):
$L_2^\downarrow(P, \theta, n) \le L_2(\hat{\theta}, \theta, n)$. -/
theorem cramerRao_distL2_lower_bound {M : Fin d → Fin m → ℝ} (hM : IsDiscreteMarkovKernel M)
    (hInj : Function.Injective (perturbMatrix M).mulVec) (hn : 1 ≤ n)
    (θ : StdSimplex NNReal (Fin d)) (hθ_pos : ∀ y : Fin d, 0 < (θ.weights y : ℝ))
    {est : (Fin n → Fin m) → Fin d → ℝ} (hunb : IsUnbiasedDistEst hM n est) :
    distL2LowerBound (perturbMatrix M) θ n ≤ distL2Loss hM est θ := by
  rw [distL2LowerBound_def, distL2Loss_eq_sum_var hM (isUnbiasedDistEst_iff.mp hunb) θ,
    Matrix.trace, Finset.sum_div]
  exact Finset.sum_le_sum fun x _ ↦ (cramerRao_var_ge hM hInj hn θ hθ_pos hunb x).2

end FisherInformationAndCramerRao

section AsymptoticL1LowerBound

variable {d m : ℕ}

/-- Local regularity of an estimator sequence `est` at $\theta$ with limiting laws `M_lim`. -/
def IsLocallyRegularDistEst {M : Fin d → Fin m → ℝ} (hM : IsDiscreteMarkovKernel M)
    (θ : StdSimplex NNReal (Fin d)) (est : (n : ℕ) → (Fin n → Fin m) → Fin d → ℝ)
    (M_lim : Fin d → Measure ℝ) [∀ x, IsProbabilityMeasure (M_lim x)] : Prop :=
  ∀ x u, ∑ y : Fin d, u y = 0 → ∀ h : ℝ, TendstoInDistribution (fun (n : ℕ) O ↦ √(n : ℝ) *
    (est n O x - ((simplexPerturb θ u (h / √(n : ℝ))).weights x : ℝ))) Filter.atTop
    (id : ℝ → ℝ) (fun n ↦ distResponseMeasure hM (simplexPerturb θ u (h / √(n : ℝ))) n)
    (M_lim x)
/-- Characterization of `IsLocallyRegularDistEst`. -/
lemma isLocallyRegularDistEst_iff {M : Fin d → Fin m → ℝ}
    {hM : IsDiscreteMarkovKernel M} {θ : StdSimplex NNReal (Fin d)}
    {est : (n : ℕ) → (Fin n → Fin m) → Fin d → ℝ} {M_lim : Fin d → Measure ℝ}
    [∀ x, IsProbabilityMeasure (M_lim x)] : IsLocallyRegularDistEst hM θ est M_lim ↔
      ∀ x u, ∑ y : Fin d, u y = 0 → ∀ h : ℝ, TendstoInDistribution (fun (n : ℕ) O ↦ √(n : ℝ) *
        (est n O x - ((simplexPerturb θ u (h / √(n : ℝ))).weights x : ℝ))) Filter.atTop
        (id : ℝ → ℝ) (fun n ↦ distResponseMeasure hM (simplexPerturb θ u (h / √(n : ℝ))) n)
        (M_lim x) := Iff.rfl

private lemma lintegral_ofReal_abs_gaussianReal_le_conv (v : ℝ≥0) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] : ENNReal.ofReal √(2 * (v : ℝ) / Real.pi) ≤
      ∫⁻ z, ENNReal.ofReal |z| ∂((gaussianReal 0 v).conv ν) := by
  let γ := gaussianReal (0 : ℝ) v
  have hshift (y : ℝ) : ∫⁻ z, ENNReal.ofReal |z| ∂γ ≤ ∫⁻ z, ENNReal.ofReal |z + y| ∂γ := by
    have hpt (z : ℝ) :
        2 * ENNReal.ofReal |z| ≤ ENNReal.ofReal |z + y| + ENNReal.ofReal |-z + y| := by
      rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _), ← ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_mul (by norm_num)]
      have htri : |2 * z| ≤ |z + y| + |z - y| := by
        simpa [two_mul] using abs_add_le (z + y) (z - y)
      exact ENNReal.ofReal_le_ofReal (by
        simpa [abs_mul, show |-z + y| = |z - y| by rw [← abs_neg]; ring_nf] using htri)
    have hneg : ∫⁻ z, ENNReal.ofReal |-z + y| ∂γ = ∫⁻ z, ENNReal.ofReal |z + y| ∂γ := by
      conv_rhs => rw [← (by simpa [γ] using gaussianReal_map_neg (μ := 0) (v := v) :
        γ.map (fun z ↦ -z) = γ)]
      exact (lintegral_map (f := fun z ↦ ENNReal.ofReal |z + y|) (by fun_prop) measurable_neg).symm
    exact (ENNReal.mul_le_mul_iff_right (a := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)).mp (by
      rw [← lintegral_const_mul _ (by fun_prop)]
      exact (lintegral_mono hpt).trans_eq
        (by rw [lintegral_add_left (by fun_prop), hneg, ← two_mul]))
  have hγ : ∫⁻ z, ENNReal.ofReal |z| ∂γ = ENNReal.ofReal √(2 * (v : ℝ) / Real.pi) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_abs_gaussianReal 0 v)
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _), integral_abs_gaussianReal]
  calc ENNReal.ofReal √(2 * (v : ℝ) / Real.pi)
      = ∫⁻ _, (∫⁻ z, ENNReal.ofReal |z| ∂γ) ∂ν := by rw [lintegral_const, measure_univ, mul_one, hγ]
    _ ≤ ∫⁻ y, (∫⁻ z, ENNReal.ofReal |z + y| ∂γ) ∂ν := lintegral_mono hshift
    _ = ∫⁻ z, ENNReal.ofReal |z| ∂(γ.conv ν) := by
        rw [Measure.conv, lintegral_map (by fun_prop) (by fun_prop),
          lintegral_prod_symm _ (by fun_prop : Measurable _).aemeasurable]
private lemma lintegral_ofReal_abs_le_liminf_of_tendstoInDistribution {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {Q : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (Q n)] {X : (n : ℕ) → Ω n → ℝ} {M : Measure ℝ}
    [IsProbabilityMeasure M] (hX : TendstoInDistribution X Filter.atTop (id : ℝ → ℝ) Q M) :
    ∫⁻ y, ENNReal.ofReal |y| ∂M ≤
      Filter.atTop.liminf fun n ↦ ∫⁻ ω, ENNReal.ofReal |X n ω| ∂(Q n) := by
  have hcap (k : ℕ) : ∫⁻ y, ENNReal.ofReal (min (k : ℝ) |y|) ∂M ≤
      Filter.atTop.liminf fun n ↦ ∫⁻ ω, ENNReal.ofReal |X n ω| ∂(Q n) := by
    let g := BoundedContinuousFunction.ofNormedAddCommGroup (fun y ↦ min (k : ℝ) |y|)
      (continuous_const.min continuous_abs) (k : ℝ) fun y ↦
      (Real.norm_of_nonneg (le_min (Nat.cast_nonneg k) (abs_nonneg y))).trans_le (min_le_left _ _)
    have htend := (ENNReal.continuous_ofReal.tendsto _).comp
      ((tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
        hX.forall_aemeasurable hX.aemeasurable_limit).mp hX g)
    have hle_n (n : ℕ) :
        ENNReal.ofReal (∫ ω, g (X n ω) ∂(Q n)) ≤ ∫⁻ ω, ENNReal.ofReal |X n ω| ∂(Q n) := by
      have hint : Integrable (fun ω ↦ g (X n ω)) (Q n) := Integrable.of_bound
        (g.continuous.measurable.comp_aemeasurable (hX.forall_aemeasurable n)).aestronglyMeasurable
        ‖g‖ (Filter.Eventually.of_forall fun ω ↦ g.norm_coe_le_norm _)
      rw [ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun _ ↦ le_min (Nat.cast_nonneg k) (abs_nonneg _))]
      exact lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (min_le_right _ _)
    have hlim : ENNReal.ofReal (∫ y, g y ∂M) ≤
        Filter.atTop.liminf fun n ↦ ∫⁻ ω, ENNReal.ofReal |X n ω| ∂(Q n) := by
      simpa [Function.comp_def, id_eq] using
        htend.liminf_eq ▸ Filter.liminf_le_liminf (Filter.Eventually.of_forall hle_n)
    have hint_M : Integrable (fun y ↦ g y) M :=
      Integrable.of_bound g.continuous.aestronglyMeasurable ‖g‖
        (Filter.Eventually.of_forall fun y ↦ g.norm_coe_le_norm y)
    rwa [ofReal_integral_eq_lintegral_ofReal hint_M
      (Filter.Eventually.of_forall fun _ ↦ le_min (Nat.cast_nonneg k) (abs_nonneg _))] at hlim
  have hsup : (fun y : ℝ ↦ ⨆ k : ℕ, ENNReal.ofReal (min (k : ℝ) |y|)) =
      fun y ↦ ENNReal.ofReal |y| := funext fun y ↦ le_antisymm
    (iSup_le fun k ↦ ENNReal.ofReal_le_ofReal (min_le_right _ _))
    (by obtain ⟨k, hk⟩ := exists_nat_ge |y|
        exact le_iSup_of_le k (ENNReal.ofReal_le_ofReal (le_min hk le_rfl)))
  calc ∫⁻ y, ENNReal.ofReal |y| ∂M
      = ∫⁻ y, ⨆ k : ℕ, ENNReal.ofReal (min (k : ℝ) |y|) ∂M := by rw [← hsup]
    _ = ⨆ k : ℕ, ∫⁻ y, ENNReal.ofReal (min (k : ℝ) |y|) ∂M := lintegral_iSup (fun _ ↦ by fun_prop)
          (fun _ _ hk y ↦ ENNReal.ofReal_le_ofReal (min_le_min_right _ (Nat.cast_le.mpr hk)))
    _ ≤ _ := iSup_le hcap
private lemma eventually_distResponseMeasure_eq_linearPerturbPi {M : Fin d → Fin m → ℝ}
    (hM : IsDiscreteMarkovKernel M) (θ : StdSimplex NNReal (Fin d))
    (hθ_pos : ∀ y : Fin d, 0 < (θ.weights y : ℝ)) {u : Fin d → ℝ}
    (hu_sum : ∑ y : Fin d, u y = 0) (h : EuclideanSpace ℝ (Fin 1)) :
    let P := perturbMatrix M; let θv : Fin d → ℝ := fun y ↦ (θ.weights y : ℝ)
    let ω : Fin m → ℝ := fun o ↦ (P *ᵥ u) o / (P *ᵥ θv) o
    (∀ᶠ n : ℕ in Filter.atTop, ∀ y : Fin d, 0 ≤ θv y + (h 0 / √(n : ℝ)) * u y) ∧
      ∀ᶠ n : ℕ in Filter.atTop, distResponseMeasure hM (simplexPerturb θ u (h 0 / √(n : ℝ))) n =
        linearPerturbPi (categoricalMeasure (pushSimplex hM θ)) ω n (0 + (√(n : ℝ))⁻¹ • h) := by
  intro P θv ω
  have hev_add (a b : ℝ) (ha : 0 < a) : ∀ᶠ n : ℕ in Filter.atTop, 0 ≤ a + (h 0 / √(n : ℝ)) * b :=
    ((show Filter.Tendsto (fun n : ℕ ↦ a + (h 0 / √(n : ℝ)) * b) Filter.atTop (𝓝 a) by
      simpa using tendsto_const_nhds.add ((tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).mul_const b)).eventually
      (Ioi_mem_nhds ha)).mono fun _ hn ↦ hn.le
  have hev_θ := Filter.eventually_all.mpr fun y ↦ hev_add (θv y) (u y) (hθ_pos y)
  refine ⟨hev_θ, ?_⟩
  filter_upwards [hev_θ, Filter.eventually_all.mpr fun o ↦ hev_add 1 (ω o) zero_lt_one]
    with n hnθ hnω
  let t := h 0 / √(n : ℝ)
  rw [distResponseMeasure_def, sampleMeasure_def, linearPerturbPi_def,
    show (0 + (√(n : ℝ))⁻¹ • h) 0 = t by simp [t, div_eq_inv_mul]]
  congr 1; funext _
  have hsum1 : ∫ o, (1 + t * ω o) ∂categoricalMeasure (pushSimplex hM θ) = 1 := by
    rw [integral_add (integrable_const _) (Integrable.const_mul Integrable.of_finite _),
      integral_const, probReal_univ, smul_eq_mul, mul_one, integral_const_mul]
    dsimp only [ω, P, θv]; rw [integral_score_u_eq_zero hM θ hθ_pos hu_sum, mul_zero, add_zero]
  rw [linearPerturbMeasure_eq_withDensity
    (Filter.Eventually.of_forall hnω) Integrable.of_finite hsum1]
  refine Measure.ext_iff_singleton.mpr fun o ↦ ?_
  rw [withDensity_apply _ (MeasurableSet.singleton o), MeasureTheory.lintegral_singleton,
    categoricalMeasure_singleton, categoricalMeasure_singleton]
  have hpush : ((pushSimplex hM (simplexPerturb θ u t)).weights o : ℝ) =
      (1 + t * ω o) * (P *ᵥ θv) o := by
    rw [pushSimplex_weights_eq_mulVec, show (fun y ↦ ((simplexPerturb θ u t).weights y : ℝ)) =
      θv + t • u from funext fun y ↦ simplexPerturb_weights_of_nonneg hnθ hu_sum y,
      Matrix.mulVec_add, Matrix.mulVec_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases ho : (P *ᵥ θv) o = 0
    · dsimp only [P, θv] at ho
      simp [ω, P, θv, ho, mulVec_eq_zero_of_perturb_mulVec_eq_zero hM hθ_pos u ho]
    · dsimp only [ω]; field_simp [ho]; ring
  rw [← ENNReal.ofReal_coe_nnreal, hpush, ← ENNReal.ofReal_coe_nnreal,
    pushSimplex_weights_eq_mulVec, ← ENNReal.ofReal_mul (hnω o)]
private lemma cramerRao_distL1_coord {M : Fin d → Fin m → ℝ} (hM : IsDiscreteMarkovKernel M)
    (hInj : Function.Injective (perturbMatrix M).mulVec) (θ : StdSimplex NNReal (Fin d))
    (hθ_pos : ∀ y : Fin d, 0 < (θ.weights y : ℝ))
    {est : (n : ℕ) → (Fin n → Fin m) → Fin d → ℝ} {M_lim : Fin d → Measure ℝ}
    [∀ x, IsProbabilityMeasure (M_lim x)] (hReg : IsLocallyRegularDistEst hM θ est M_lim)
    (x : Fin d) :
    ENNReal.ofReal √(2 * fisherConstrainedInv (perturbMatrix M)
        (fun y ↦ (θ.weights y : ℝ)) x x / Real.pi) ≤
      Filter.atTop.liminf fun (n : ℕ) ↦ ENNReal.ofReal (√(n : ℝ) *
        ∫ O, |est n O x - (θ.weights x : ℝ)| ∂distResponseMeasure hM θ n) := by
  let P := perturbMatrix M; let θv : Fin d → ℝ := fun y ↦ (θ.weights y : ℝ)
  let v_xx := fisherConstrainedInv P θv x x; let u := fisherConstrainedInv P θv *ᵥ Pi.single x 1
  obtain ⟨hu_sum, hu_x, hu_quad⟩ := cramerRao_dir_props hM hInj θ hθ_pos x
  have hIxx_nn : 0 ≤ v_xx := fisherConstrainedInv_diag_nonneg hM hInj θ hθ_pos x
  have hconv_base : ENNReal.ofReal √(2 * v_xx / Real.pi) ≤ ∫⁻ y, ENNReal.ofReal |y| ∂(M_lim x) := by
    rcases hIxx_nn.eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero, zero_div, Real.sqrt_zero, ENNReal.ofReal_zero]; exact bot_le
    · let μ₀ : Measure (Fin m) := categoricalMeasure (pushSimplex hM θ)
      let ω : Fin m → ℝ := fun o ↦ (P *ᵥ u) o / (P *ᵥ θv) o
      have hω_sq : ∫ o, ω o ^ 2 ∂μ₀ = v_xx := (integral_score_u_sq_eq hM θ hθ_pos u).trans hu_quad
      have hLAN := hasLAN_linearPerturbPi (measurable_of_finite ω).aemeasurable
        (integral_score_u_eq_zero hM θ hθ_pos hu_sum) ⟨∑ o : Fin m, |ω o|,
          Filter.Eventually.of_forall fun o ↦ Finset.single_le_sum (f := fun o ↦ |ω o|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ o)⟩
      have hI₀_pd : (Matrix.of ![![∫ o, ω o ^ 2 ∂μ₀]]).PosDef := hω_sq ▸
        Matrix.PosDef.of_dotProduct_mulVec_pos (by ext i j; fin_cases i; fin_cases j; simp)
          fun z hz ↦ by
            have hz0 : z 0 ≠ 0 := fun h0 ↦ hz (funext fun i ↦ by fin_cases i; exact h0)
            simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply,
              Matrix.cons_val_zero]; nlinarith [mul_self_pos.mpr hz0]
      let toLp1 : ℝ → EuclideanSpace ℝ (Fin 1) := fun r ↦ WithLp.toLp 2 ![r]
      let ψ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
        fun s ↦ toLp1 (θv x + s 0 * u x)
      let J : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![u x]]
      have hψ_dir (h : EuclideanSpace ℝ (Fin 1)) : Filter.Tendsto
          (fun n : ℕ ↦ √(n : ℝ) • (ψ (0 + (√(n : ℝ))⁻¹ • h) - ψ 0))
          Filter.atTop (𝓝 (J.toEuclideanLin h)) := tendsto_const_nhds.congr' (by
        filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with n _
        have hsn : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        ext i; obtain rfl : i = 0 := Subsingleton.elim i 0
        rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.ofLp_toEuclideanCLM]
        simp only [ψ, toLp1, J, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, zero_add,
          Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero,
          smul_eq_mul]; field_simp [hsn]; ring)
      have htoLp1_cont : Continuous toLp1 := (PiLp.continuousLinearEquiv 2 ℝ
        (fun _ : Fin 1 ↦ ℝ)).symm.continuous.comp
        (continuous_pi fun i ↦ by fin_cases i; exact continuous_id)
      let M_vec : Measure (EuclideanSpace ℝ (Fin 1)) := (M_lim x).map toLp1
      have : IsProbabilityMeasure M_vec :=
        (Measure.isProbabilityMeasure_map_iff htoLp1_cont.measurable.aemeasurable).mpr inferInstance
      have hReg_vec : IsLocallyRegularEstimator Filter.atTop (linearPerturbPi μ₀ ω) 0
          (fun n ↦ √(n : ℝ)) ψ (fun n O ↦ toLp1 (est n O x)) M_vec := fun h ↦ by
        obtain ⟨hev_θ, hev_meas⟩ :=
          eventually_distResponseMeasure_eq_linearPerturbPi hM θ hθ_pos hu_sum h
        refine ⟨fun _ ↦ (measurable_of_finite _).aemeasurable, aemeasurable_id, ?_⟩
        have hraw := ((hReg x u hu_sum (h 0)).continuous_comp htoLp1_cont).tendsto
        rw [show (⟨(M_lim x).map (toLp1 ∘ id), (Measure.isProbabilityMeasure_map_iff
            (htoLp1_cont.measurable.comp_aemeasurable aemeasurable_id)).mpr inferInstance⟩ :
            ProbabilityMeasure _) =
            ⟨M_vec.map id, (Measure.isProbabilityMeasure_map_iff
              aemeasurable_id).mpr inferInstance⟩ from by ext1; simp [M_vec]] at hraw
        refine hraw.congr' ?_; filter_upwards [hev_θ, hev_meas] with n hnθ hmeq
        congr 1; rw [hmeq]; congr 1; funext O; ext i; obtain rfl : i = 0 := Subsingleton.elim i 0
        have hx_eq : ((simplexPerturb θ u (h 0 / √(n : ℝ))).weights x : ℝ) =
            ψ (0 + (√(n : ℝ))⁻¹ • h) 0 := by
          rw [simplexPerturb_weights_of_nonneg hnθ hu_sum x]
          dsimp only [ψ, toLp1, θv]
          simp only [zero_add, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
          change (θ.weights x : ℝ) + h 0 / √(n : ℝ) * u x =
            (θ.weights x : ℝ) + (√(n : ℝ))⁻¹ * h 0 * u x
          ring
        simp [toLp1, hx_eq, smul_eq_mul]
      obtain ⟨ν, ⟨hν_prob, hconv, -⟩, -⟩ :=
        existsUnique_hajek_convolution hLAN hI₀_pd hψ_dir hReg_vec
      let _ := hν_prob; let proj0 := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 1) 0
      have hSeff_eq : J * (Matrix.of ![![∫ o, ω o ^ 2 ∂μ₀]])⁻¹ * J.transpose =
          Matrix.of ![![v_xx]] := by
        have hinv : (Matrix.of ![![v_xx]])⁻¹ = Matrix.of ![![v_xx⁻¹]] := Matrix.inv_eq_left_inv
          (by ext i j; fin_cases i; fin_cases j; simpa using inv_mul_cancel₀ hpos.ne')
        have hux : u x = v_xx := hu_x
        rw [hω_sq, hinv]; ext i j; fin_cases i; fin_cases j
        simp only [J, Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.transpose_apply,
          Fin.zero_eta, Matrix.cons_val_zero]
        rw [hux, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
      have hgauss_map : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1))
            (J * (Matrix.of ![![∫ o, ω o ^ 2 ∂μ₀]])⁻¹ * J.transpose)).map proj0 =
          gaussianReal 0 ⟨v_xx, hIxx_nn⟩ := by
        rw [hSeff_eq]; let q := toLp1 1
        have hmap := TauCeti.Probability.map_inner_multivariateGaussian 0 q
          (hω_sq ▸ hI₀_pd.posSemidef)
        rw [← (by ext z; simp [proj0, q, toLp1, EuclideanSpace.inner_eq_star_dotProduct,
          dotProduct] : (proj0 : EuclideanSpace ℝ (Fin 1) → ℝ) = fun z ↦ ⟪q, z⟫)] at hmap
        have hq_val : ⟪q, (Matrix.toEuclideanLin (Matrix.of ![![v_xx]])) q⟫ = v_xx := by
          rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.inner_toEuclideanCLM]
          simp [q, toLp1, dotProduct, Matrix.mulVec]
        rwa [inner_zero_right, hq_val, Real.toNNReal_of_nonneg hIxx_nn] at hmap
      have : IsProbabilityMeasure (ν.map proj0) :=
        (Measure.isProbabilityMeasure_map_iff proj0.continuous.measurable.aemeasurable).mpr
          inferInstance
      rw [show M_lim x = M_vec.map proj0 by
        rw [Measure.map_map proj0.continuous.measurable htoLp1_cont.measurable,
          show (proj0 ∘ toLp1) = id by ext r; simp [proj0, toLp1], Measure.map_id],
        hconv, Measure.map_conv_continuousLinearMap proj0, hgauss_map]
      exact lintegral_ofReal_abs_gaussianReal_le_conv ⟨v_xx, hIxx_nn⟩ (ν.map proj0)
  refine hconv_base.trans ((lintegral_ofReal_abs_le_liminf_of_tendstoInDistribution (by
    simpa [simplexPerturb_zero, mul_zero, zero_div] using hReg x u hu_sum 0)).trans_eq
    (congrArg (Filter.liminf · Filter.atTop) (funext fun n ↦ ?_)))
  rw [show (fun O ↦ ENNReal.ofReal |√(n : ℝ) * (est n O x - (θ.weights x : ℝ))|) =
      fun O ↦ ENNReal.ofReal (√(n : ℝ) * |est n O x - (θ.weights x : ℝ)|) from funext fun O ↦ by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)], ← integral_const_mul]
  exact (ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
    (Filter.Eventually.of_forall fun _ ↦ by positivity)).symm

/-- Asymptotic $L_1$ Cramér–Rao / Hájek–Le Cam lower bound (`thm:L2_fisher`, `usenix.tex:456,
990-993`): $\sum_x \sqrt{\frac{2}{\pi}(\mathscr{I}_C^+)_{x,x}} \le
\liminf_{n \to \infty} \sqrt{n} L_1(\hat{\theta}_n, \theta, n)$. -/
theorem cramerRao_distL1_asymptotic_lower_bound {M : Fin d → Fin m → ℝ}
    (hM : IsDiscreteMarkovKernel M) (hInj : Function.Injective (perturbMatrix M).mulVec)
    (θ : StdSimplex NNReal (Fin d)) (hθ_pos : ∀ y : Fin d, 0 < (θ.weights y : ℝ))
    {est : (n : ℕ) → (Fin n → Fin m) → Fin d → ℝ}
    {M_lim : Fin d → Measure ℝ} [∀ x, IsProbabilityMeasure (M_lim x)]
    (hReg : IsLocallyRegularDistEst hM θ est M_lim) :
    ENNReal.ofReal (∑ x : Fin d, √(2 * fisherConstrainedInv (perturbMatrix M)
        (fun y ↦ (θ.weights y : ℝ)) x x / Real.pi)) ≤
      Filter.atTop.liminf fun (n : ℕ) ↦ ENNReal.ofReal (√(n : ℝ) * distL1Loss hM (est n) θ) := by
  have hsum_le := (Finset.sum_le_sum fun x _ ↦ cramerRao_distL1_coord hM hInj θ hθ_pos hReg x).trans
    (ENNReal.sum_liminf_le_liminf_sum Finset.univ _)
  have hrhs_eq (n : ℕ) : (∑ x : Fin d, ENNReal.ofReal (√(n : ℝ) *
      ∫ O, |est n O x - (θ.weights x : ℝ)| ∂distResponseMeasure hM θ n)) =
      ENNReal.ofReal (√(n : ℝ) * distL1Loss hM (est n) θ) := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity), distL1Loss_def,
      MeasureTheory.integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite, Finset.mul_sum]
  simp_rw [hrhs_eq] at hsum_le; rwa [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.sqrt_nonneg _]

/-- Eventual real-valued form of `cramerRao_distL1_asymptotic_lower_bound`: for any
$\varepsilon > 0$, eventually as $n \to \infty$, $(1 - \varepsilon) L_1^\downarrow(P, \theta, n)
\le L_1(\hat{\theta}_n, \theta, n)$. -/
theorem cramerRao_distL1_eventually_ge {M : Fin d → Fin m → ℝ} (hM : IsDiscreteMarkovKernel M)
    (hInj : Function.Injective (perturbMatrix M).mulVec) (θ : StdSimplex NNReal (Fin d))
    (hθ_pos : ∀ y : Fin d, 0 < (θ.weights y : ℝ)) {est : (n : ℕ) → (Fin n → Fin m) → Fin d → ℝ}
    {M_lim : Fin d → Measure ℝ} [∀ x, IsProbabilityMeasure (M_lim x)]
    (hReg : IsLocallyRegularDistEst hM θ est M_lim) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (1 - ε) * distL1LowerBound (perturbMatrix M) θ n ≤ distL1Loss hM (est n) θ := by
  let C : ℝ := ∑ x : Fin d,
    √(2 * fisherConstrainedInv (perturbMatrix M) (fun y ↦ (θ.weights y : ℝ)) x x / Real.pi)
  have hdist_eq (n : ℕ) :
      1 ≤ n → distL1LowerBound (perturbMatrix M) θ n = C / √(n : ℝ) := fun _ ↦ by
    rw [distL1LowerBound_def, Finset.sum_div]; exact Finset.sum_congr rfl fun x _ ↦ by
      rw [← Real.sqrt_div (div_nonneg (mul_nonneg zero_le_two
        (fisherConstrainedInv_diag_nonneg hM hInj θ hθ_pos x)) Real.pi_pos.le) (n : ℝ),
        div_div, mul_comm (n : ℝ) Real.pi]
  by_cases hprod_le : (1 - ε) * C ≤ 0
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [hdist_eq n hn, ← mul_div_assoc]
    exact (div_nonpos_of_nonpos_of_nonneg hprod_le (Real.sqrt_nonneg _)).trans (by
      rw [distL1Loss_def]; exact integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  · have hC_pos : 0 < C := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
      fun h0 ↦ hprod_le (by simp [← h0])
    have hlt : ENNReal.ofReal ((1 - ε) * C) < Filter.atTop.liminf fun (n : ℕ) ↦
        ENNReal.ofReal (√(n : ℝ) * distL1Loss hM (est n) θ) :=
      lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hC_pos).mpr (by nlinarith))
        (cramerRao_distL1_asymptotic_lower_bound hM hInj θ hθ_pos hReg)
    filter_upwards [Filter.eventually_ge_atTop 1, Filter.eventually_lt_of_lt_liminf hlt]
      with n hn hlt_n
    rw [hdist_eq n hn, ← mul_div_assoc]
    exact (div_le_iff₀' (Real.sqrt_pos.mpr (by positivity))).mpr (not_lt.mp fun hbad ↦
      (hlt_n.trans_le (ENNReal.ofReal_le_ofReal hbad.le)).false)

private lemma simplexPerturb_weights_tendsto {d : ℕ} (θ : StdSimplex NNReal (Fin d))
    (hθ_pos : ∀ y : Fin d, 0 < (θ.weights y : ℝ)) {u : Fin d → ℝ}
    (hu_sum : ∑ y : Fin d, u y = 0) (h : ℝ) (y : Fin d) :
    Filter.Tendsto (fun n : ℕ ↦ ((simplexPerturb θ u (h / √(n : ℝ))).weights y : ℝ))
      Filter.atTop (𝓝 (θ.weights y : ℝ)) := by
  have htend (z : Fin d) : Filter.Tendsto (fun n : ℕ ↦ (θ.weights z : ℝ) +
      (h / √(n : ℝ)) * u z) Filter.atTop (𝓝 (θ.weights z : ℝ)) := by
    simpa using tendsto_const_nhds.add ((tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).mul_const (u z))
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      ∀ z : Fin d, 0 ≤ (θ.weights z : ℝ) + (h / √(n : ℝ)) * u z :=
    Filter.eventually_all.mpr fun z ↦ (htend z) (Ici_mem_nhds (hθ_pos z))
  exact (htend y).congr' (hev.mono fun n hn ↦ (simplexPerturb_weights_of_nonneg hn hu_sum y).symm)

/-- Every unbiased linear estimator `linearEstimator Q` (`Q * P = 1`) is locally regular at every
interior simplex point `θ` (`∀ y, 0 < θ y`), with Gaussian coordinate limits. -/
theorem linearEstimator_isLocallyRegularDistEst {M : Fin d → Fin m → ℝ}
    (hM : IsDiscreteMarkovKernel M) {Q : Matrix (Fin d) (Fin m) ℝ}
    (hQ : IsUnbiasedRecon (perturbMatrix M) Q) (θ : StdSimplex NNReal (Fin d))
    (hθ_pos : ∀ y : Fin d, 0 < (θ.weights y : ℝ)) :
    let v : Fin d → ℝ≥0 := fun x ↦
      ⟨Matrix.mulVec (hadamardSq Q * perturbMatrix M) (fun y ↦ (θ.weights y : ℝ)) x -
        ((θ.weights x : ℝ)) ^ 2,
      by
        have hv := (expectation_and_var_linearEstimator_dist hM hQ θ (le_refl 1) x).2
        rw [Nat.cast_one, div_one] at hv; rw [← hv]; exact variance_nonneg _ _⟩
    IsLocallyRegularDistEst hM θ (fun _ ↦ linearEstimator Q)
      (fun x ↦ gaussianReal 0 (v x)) := by
  intro v; rw [isLocallyRegularDistEst_iff]; intro x u hu_sum h
  let θn (n : ℕ) := simplexPerturb θ u (h / √(n : ℝ))
  let ν (n : ℕ) := categoricalMeasure (pushSimplex hM (θn n))
  let P (n : ℕ) := distResponseMeasure hM (θn n) n
  let Y (n j : ℕ) (O : Fin n → Fin m) : ℝ :=
    if hj : j < n then (√(n : ℝ))⁻¹ * (Q x (O ⟨j, hj⟩) - ((θn n).weights x : ℝ)) else 0
  have hQP : ∀ y : Fin d, ∑ o : Fin m, Q x o * perturbMatrix M o y = if x = y then 1 else 0 :=
    fun y ↦ by simpa [Matrix.mul_apply, Matrix.one_apply] using
      congr_fun (congr_fun (isUnbiasedRecon_iff.mp hQ) x) y
  have hmean_o (n : ℕ) : ∫ o, Q x o ∂(ν n) = ((θn n).weights x : ℝ) := by
    rw [integral_categoricalMeasure]
    calc ∑ o : Fin m, ((pushSimplex hM (θn n)).weights o : ℝ) • Q x o
        = ∑ o : Fin m, ∑ y : Fin d,
            Q x o * (perturbMatrix M o y * ((θn n).weights y : ℝ)) := by
          refine Finset.sum_congr rfl fun o _ ↦ ?_
          rw [smul_eq_mul, mul_comm, pushSimplex_weights, Finset.mul_sum]
      _ = ∑ y : Fin d, (∑ o : Fin m, Q x o * perturbMatrix M o y) * ((θn n).weights y : ℝ) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun o _ ↦ by ring
      _ = ∑ y : Fin d, (if x = y then (1 : ℝ) else 0) * ((θn n).weights y : ℝ) :=
          Finset.sum_congr rfl fun y _ ↦ by rw [hQP y]
      _ = ((θn n).weights x : ℝ) := by simp
  have hsq_o (n : ℕ) : ∫ o, (Q x o) ^ 2 ∂(ν n) =
      Matrix.mulVec (hadamardSq Q * perturbMatrix M) (fun y ↦ ((θn n).weights y : ℝ)) x := by
    rw [integral_categoricalMeasure]
    calc ∑ o : Fin m, ((pushSimplex hM (θn n)).weights o : ℝ) • (Q x o) ^ 2
        = ∑ o : Fin m, ∑ y : Fin d,
            (Q x o) ^ 2 * (perturbMatrix M o y * ((θn n).weights y : ℝ)) := by
          refine Finset.sum_congr rfl fun o _ ↦ ?_
          rw [smul_eq_mul, mul_comm, pushSimplex_weights, Finset.mul_sum]
      _ = Matrix.mulVec (hadamardSq Q * perturbMatrix M)
            (fun y ↦ ((θn n).weights y : ℝ)) x := by
          rw [Finset.sum_comm, Matrix.mulVec_apply_eq_sum]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          simp only [Matrix.mul_apply, hadamardSq_apply, Finset.sum_mul]
          exact Finset.sum_congr rfl fun o _ ↦ by ring
  have hvar_o (n : ℕ) : ∫ o, (Q x o - ((θn n).weights x : ℝ)) ^ 2 ∂(ν n) =
      Matrix.mulVec (hadamardSq Q * perturbMatrix M) (fun y ↦ ((θn n).weights y : ℝ)) x -
        ((θn n).weights x : ℝ) ^ 2 := by
    rw [show (fun o ↦ (Q x o - ((θn n).weights x : ℝ)) ^ 2) = fun o ↦
        (Q x o) ^ 2 - 2 * ((θn n).weights x : ℝ) * Q x o + ((θn n).weights x : ℝ) ^ 2 from
        funext fun o ↦ by ring, integral_add Integrable.of_finite (integrable_const _),
      integral_sub Integrable.of_finite Integrable.of_finite, integral_const_mul, hsq_o n,
      hmean_o n, integral_const, probReal_univ, smul_eq_mul, one_mul]; ring
  let B : ℝ := ∑ o : Fin m, |Q x o|
  have hB_le (o : Fin m) : |Q x o| ≤ B :=
    Finset.single_le_sum (fun o' _ ↦ abs_nonneg (Q x o')) (Finset.mem_univ o)
  have hlyap : Filter.Tendsto (fun n ↦ ∑ j ∈ Finset.range n,
      ∫ O, |Y n j O| ^ (2 + (2 : ℝ)) ∂(P n)) Filter.atTop (𝓝 0) := by
    have hdom : Filter.Tendsto (fun n : ℕ ↦ (B + 1) ^ 4 / (n : ℝ)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      (.of_forall fun n ↦ Finset.sum_nonneg fun _ _ ↦
        integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hsum_θ : ∑ y : Fin d, ((θn n).weights y : ℝ) = 1 := by
      exact_mod_cast (θn n).total_of_fintype
    have hθ_le : ((θn n).weights x : ℝ) ≤ 1 := hsum_θ ▸
      Finset.single_le_sum (fun y _ ↦ ((θn n).weights y).coe_nonneg) (Finset.mem_univ x)
    have hterm : ∀ j ∈ Finset.range n,
        ∫ O, |Y n j O| ^ (2 + (2 : ℝ)) ∂(P n) ≤ (B + 1) ^ 4 / (n : ℝ) ^ 2 := fun j hj ↦ by
      have hj' : j < n := Finset.mem_range.mp hj
      refine (integral_mono Integrable.of_finite
        (integrable_const (((√(n : ℝ))⁻¹ * (B + 1)) ^ 4)) fun O ↦ ?_).trans_eq (by
          rw [integral_const, probReal_univ, smul_eq_mul, one_mul, mul_pow, inv_pow,
            show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hn_pos.le]
          field_simp [hn_pos.ne'])
      rw [show (2 + (2 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      dsimp only [Y]
      rw [dite_eq_left hj', abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_
        (inv_nonneg.mpr (Real.sqrt_nonneg _))) 4
      exact (abs_sub _ _).trans (add_le_add (hB_le _) (by
        rw [abs_of_nonneg ((θn n).weights x).coe_nonneg]; exact hθ_le))
    exact (Finset.sum_le_sum hterm).trans_eq (by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hn_pos.ne'])
  have hP_eq (n : ℕ) : P n = Measure.pi fun _ : Fin n ↦ ν n :=
    (distResponseMeasure_def hM (θn n) n).trans (sampleMeasure_def _ n)
  have hindep (n : ℕ) : iIndepFun ((Finset.range n).restrict (Y n)) (P n) := by
    let ι : ↥(Finset.range n) → Fin n := fun j ↦ ⟨j.1, Finset.mem_range.mp j.2⟩
    have hW : iIndepFun (fun (i : Fin n) (O : Fin n → Fin m) ↦
        (√(n : ℝ))⁻¹ * (Q x (O i) - ((θn n).weights x : ℝ))) (P n) := by
      rw [hP_eq n]
      exact (iIndepFun_pi (μ := fun _ : Fin n ↦ ν n) fun _ ↦ aemeasurable_id).comp
        (fun _ o ↦ (√(n : ℝ))⁻¹ * (Q x o - ((θn n).weights x : ℝ)))
        (fun _ ↦ measurable_of_finite _)
    have hpre := hW.precomp (g := ι) fun j₁ j₂ hjj ↦ Subtype.ext (congrArg Fin.val hjj)
    rwa [show (fun (j : ↥(Finset.range n)) O ↦
        (√(n : ℝ))⁻¹ * (Q x (O (ι j)) - ((θn n).weights x : ℝ))) =
        (Finset.range n).restrict (Y n) from funext fun j ↦ funext fun O ↦ by
      dsimp only [Finset.restrict, Y, ι]; rw [dite_eq_left (Finset.mem_range.mp j.2)]] at hpre
  have hcomp (n : ℕ) (i : Fin n) (g : Fin m → ℝ) :
      ∫ O, g (O i) ∂(P n) = ∫ o, g o ∂(ν n) := by
    rw [hP_eq n]; exact integral_comp_eval (measurable_of_finite g).aestronglyMeasurable
  have hmean (n : ℕ) (j : ℕ) (hj : j < n) : ∫ O, Y n j O ∂(P n) = 0 := by
    rw [show Y n j = fun O ↦ (√(n : ℝ))⁻¹ * (Q x (O ⟨j, hj⟩) - ((θn n).weights x : ℝ)) from
        funext fun O ↦ dite_eq_left hj, integral_const_mul,
      hcomp n ⟨j, hj⟩ (fun o ↦ Q x o - ((θn n).weights x : ℝ)),
      integral_sub Integrable.of_finite (integrable_const _), hmean_o n, integral_const,
      probReal_univ, smul_eq_mul, one_mul, sub_self, mul_zero]
  have hvar : Filter.Tendsto (fun n ↦ ∑ j ∈ Finset.range n, ∫ O, Y n j O ^ 2 ∂(P n))
      Filter.atTop (𝓝 (v x : ℝ)) := by
    have ht : Filter.Tendsto (fun n : ℕ ↦
        Matrix.mulVec (hadamardSq Q * perturbMatrix M) (fun y ↦ ((θn n).weights y : ℝ)) x -
          ((θn n).weights x : ℝ) ^ 2) Filter.atTop (𝓝 (v x : ℝ)) := by
      simp_rw [Matrix.mulVec_apply_eq_sum]
      exact (tendsto_finsetSum Finset.univ fun y _ ↦
        (simplexPerturb_weights_tendsto θ hθ_pos hu_sum h y).const_mul _).sub
        ((simplexPerturb_weights_tendsto θ hθ_pos hu_sum h x).pow 2)
    refine ht.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    rw [← Fin.sum_univ_eq_sum_range]
    have hterm (i : Fin n) : ∫ O, Y n i.1 O ^ 2 ∂(P n) = (n : ℝ)⁻¹ *
        (Matrix.mulVec (hadamardSq Q * perturbMatrix M) (fun y ↦ ((θn n).weights y : ℝ)) x -
          ((θn n).weights x : ℝ) ^ 2) := by
      rw [show (fun O ↦ Y n i.1 O ^ 2) = fun O ↦
          (n : ℝ)⁻¹ * (Q x (O i) - ((θn n).weights x : ℝ)) ^ 2 from funext fun O ↦ by
          dsimp only [Y]; rw [dite_eq_left i.2, mul_pow, inv_pow, Real.sq_sqrt hn_pos.le],
        integral_const_mul, hcomp n i (fun o ↦ (Q x o - ((θn n).weights x : ℝ)) ^ 2), hvar_o n]
    simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  have hclt := tendstoInDistribution_sum_of_lyapunov (δ := 2) (by norm_num)
    (fun _ _ _ ↦ (measurable_of_finite _).aestronglyMeasurable)
    (fun _ _ _ ↦ Integrable.of_finite) hlyap hindep hmean hvar
    (⟨aemeasurable_id, Measure.map_id⟩ : HasLaw id (gaussianReal 0 (v x)) (gaussianReal 0 (v x)))
  refine hclt.congr' (fun _ ↦ (measurable_of_finite _).aestronglyMeasurable.aemeasurable) ?_
    Filter.EventuallyEq.rfl
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  refine Filter.Eventually.of_forall fun O ↦ ?_
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hlin : linearEstimator Q O x = (n : ℝ)⁻¹ * ∑ i : Fin n, Q x (O i) := by
    rw [linearEstimator_apply]
    calc ∑ o : Fin m, Q x o * responseFreq O o
        = ∑ o : Fin m, ∑ i : Fin n, (1 / (n : ℝ)) * (if O i = o then Q x o else 0) := by
          refine Finset.sum_congr rfl fun o _ ↦ ?_
          rw [responseFreq_eq_sum_indicator, mul_left_comm, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by by_cases hOi : O i = o <;> simp [hOi]
      _ = ∑ i : Fin n, ∑ o : Fin m, (1 / (n : ℝ)) * (if O i = o then Q x o else 0) :=
          Finset.sum_comm
      _ = ∑ i : Fin n, (1 / (n : ℝ)) * Q x (O i) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum]; simp
      _ = (n : ℝ)⁻¹ * ∑ i : Fin n, Q x (O i) := by rw [← Finset.mul_sum, one_div]
  dsimp only
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [fun i : Fin n ↦ show Y n i.1 O = (√(n : ℝ))⁻¹ * (Q x (O i) - ((θn n).weights x : ℝ))
    from dite_eq_left i.2, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul, hlin]
  field_simp [hsn_pos.ne', hn_pos.ne']; rw [Real.sq_sqrt hn_pos.le]

/-- Concrete non-degenerate joint witness for `IsLocallyRegularDistEst` alongside
`IsLDPMechanism`, `Function.Injective (perturbMatrix M).mulVec`, and interior `θ` (at $d = 2,
m = 2$ symmetric randomized response with $\varepsilon = \ln 2$). -/
theorem exists_isLocallyRegularDistEst_witness :
    ∃ (M : Fin 2 → Fin 2 → ℝ) (hM : IsDiscreteMarkovKernel M)
      (θ : StdSimplex NNReal (Fin 2)) (est : (n : ℕ) → (Fin n → Fin 2) → Fin 2 → ℝ)
      (M_lim : Fin 2 → Measure ℝ) (_ : ∀ x, IsProbabilityMeasure (M_lim x)),
      IsLDPMechanism M (Real.log 2) ∧ Function.Injective (perturbMatrix M).mulVec ∧
        (∀ y : Fin 2, 0 < (θ.weights y : ℝ)) ∧ IsLocallyRegularDistEst hM θ est M_lim := by
  let M : Fin 2 → Fin 2 → ℝ := fun x o ↦ if x = o then 2 / 3 else 1 / 3
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, -1], ![-1, 2]]
  let θ := uniformSimplex (d := 2) (by decide)
  have hM : IsDiscreteMarkovKernel M := isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one.mpr
    ⟨fun x o ↦ by fin_cases x <;> fin_cases o <;> norm_num [M],
     fun x ↦ by fin_cases x <;> simp [M, Fin.sum_univ_two] <;> norm_num⟩
  have hldp : IsLDPMechanism M (Real.log 2) := isLDPMechanism_iff.mpr ⟨hM, fun x x' o ↦ by
    rw [Real.exp_log (by norm_num)]
    fin_cases x <;> fin_cases x' <;> fin_cases o <;> norm_num [M]⟩
  have hQ : IsUnbiasedRecon (perturbMatrix M) Q := isUnbiasedRecon_iff.mpr <| by
    ext x y; fin_cases x <;> fin_cases y <;>
      simp [Matrix.mul_apply, Q, M, Fin.sum_univ_two] <;> norm_num
  have hInj : Function.Injective (perturbMatrix M).mulVec := fun v₁ v₂ hv ↦ by
    have h := congrArg (Q *ᵥ ·) hv
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, isUnbiasedRecon_iff.mp hQ,
      Matrix.one_mulVec, Matrix.one_mulVec] at h
  let v : Fin 2 → ℝ≥0 := fun x ↦
    ⟨Matrix.mulVec (hadamardSq Q * perturbMatrix M) (fun y ↦ (θ.weights y : ℝ)) x -
      ((θ.weights x : ℝ)) ^ 2,
    by
      have hv := (expectation_and_var_linearEstimator_dist hM hQ θ (le_refl 1) x).2
      rw [Nat.cast_one, div_one] at hv; rw [← hv]; exact variance_nonneg _ _⟩
  exact ⟨M, hM, θ, fun _ ↦ linearEstimator Q, fun x ↦ gaussianReal 0 (v x),
    fun _ ↦ inferInstance, hldp, hInj,
    fun y ↦ by rw [uniformSimplex_weights]; norm_num,
    linearEstimator_isLocallyRegularDistEst hM hQ θ fun y ↦ by
      rw [uniformSimplex_weights]; norm_num⟩

end AsymptoticL1LowerBound

section OptimizedReconstruction

variable {d m n : ℕ}

/-- $P \left(\frac{1}{d}\mathbf{1}\right) = \overline{p}$ for every matrix $P$. -/
lemma perturbMatrix_mulVec_uniform (P : Matrix (Fin m) (Fin d) ℝ) :
    P *ᵥ (fun _ ↦ 1 / (d : ℝ)) = avgRowVec P := by
  ext o; rw [Matrix.mulVec_apply_eq_sum, avgRowVec_apply, Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Unconstrained Fisher matrix at the uniform prior equals $P^T \overline{P}^{-1} P$. -/
lemma fisherUnconstrained_uniform_eq (P : Matrix (Fin m) (Fin d) ℝ) :
    fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ)) = Pᵀ * invDiag (avgRowVec P) * P := by
  rw [fisherUnconstrained_def, perturbMatrix_mulVec_uniform]
private lemma optReconMatrix_transpose (P : Matrix (Fin m) (Fin d) ℝ) :
    (optReconMatrix P)ᵀ =
      invDiag (avgRowVec P) * P * (fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ)))⁻¹ := by
  have hs := Matrix.isHermitian_iff_isSymm.mp (fisherUnconstrained_isHermitian P (fun _ ↦ 1 / d))
  rw [optReconMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    invDiag_def, Matrix.diagonal_transpose, hs.inv.eq, Matrix.mul_assoc]

/-- Optimal reconstruction matrix `optReconMatrix P` is unbiased (`Q* * P = 1`,
`thm:optimized_q`). -/
theorem optReconMatrix_isUnbiasedRecon (hd : 1 ≤ d) {M : Fin d → Fin m → ℝ}
    (hM : IsDiscreteMarkovKernel M) (hInj : Function.Injective (perturbMatrix M).mulVec) :
    IsUnbiasedRecon (perturbMatrix M) (optReconMatrix (perturbMatrix M)) := by
  let _ := (fisherUnconstrained_isUnit hM hInj (fun _ : Fin d ↦ by positivity :
    ∀ _, (0 : ℝ) < 1 / d)).invertible
  rw [isUnbiasedRecon_iff, optReconMatrix_def, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_assoc (perturbMatrix M)ᵀ _ (perturbMatrix M), ← fisherUnconstrained_uniform_eq,
    Matrix.inv_mul_of_invertible]

/-- Matrix identity $Q^* \overline{P} (Q^*)^T = (P^T \overline{P}^{-1} P)^{-1}$
(`thm:optimized_q`, `usenix.tex:500`). -/
lemma optReconMatrix_mul_avgDiag_mul_transpose (hd : 1 ≤ d) {M : Fin d → Fin m → ℝ}
    (hM : IsDiscreteMarkovKernel M) (hInj : Function.Injective (perturbMatrix M).mulVec) :
    optReconMatrix (perturbMatrix M) * avgDiag (perturbMatrix M) *
        (optReconMatrix (perturbMatrix M))ᵀ =
      (fisherUnconstrained (perturbMatrix M) (fun _ ↦ 1 / (d : ℝ)))⁻¹ := by
  let P := perturbMatrix M; let A := fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ))
  let _ := (fisherUnconstrained_isUnit hM hInj (fun _ : Fin d ↦ by positivity :
    ∀ _, (0 : ℝ) < 1 / d)).invertible
  have hdiag : invDiag (avgRowVec P) * avgDiag P * invDiag (avgRowVec P) =
      invDiag (avgRowVec P) := by
    rw [avgDiag_def, invDiag_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext o; by_cases ho : avgRowVec P o = 0
    · simp only [ho, inv_zero, zero_mul]
    · simp only [inv_mul_cancel₀ ho, one_mul]
  rw [optReconMatrix_transpose, optReconMatrix_def]
  calc A⁻¹ * Pᵀ * invDiag (avgRowVec P) * avgDiag P * (invDiag (avgRowVec P) * P * A⁻¹)
      = A⁻¹ * (Pᵀ * (invDiag (avgRowVec P) * avgDiag P * invDiag (avgRowVec P)) * P) * A⁻¹ := by
        simp [A, Matrix.mul_assoc]
    _ = A⁻¹ * A * A⁻¹ := by rw [hdiag, ← fisherUnconstrained_uniform_eq]
    _ = A⁻¹ := by rw [Matrix.inv_mul_of_invertible, Matrix.one_mul]

/-- Trace minimization (`thm:optimized_q`, `usenix.tex:480-501`): for every unbiased $Q P = I_d$,
$\mathrm{Tr}(Q^* \overline{P} (Q^*)^T) \le \mathrm{Tr}(Q \overline{P} Q^T)$. -/
theorem optReconMatrix_minimizes_trace (hd : 1 ≤ d) {M : Fin d → Fin m → ℝ}
    (hM : IsDiscreteMarkovKernel M) (hInj : Function.Injective (perturbMatrix M).mulVec)
    {Q : Matrix (Fin d) (Fin m) ℝ} (hQ : IsUnbiasedRecon (perturbMatrix M) Q) :
    Matrix.trace (optReconMatrix (perturbMatrix M) * avgDiag (perturbMatrix M) *
        (optReconMatrix (perturbMatrix M))ᵀ) ≤
      Matrix.trace (Q * avgDiag (perturbMatrix M) * Qᵀ) := by
  let P := perturbMatrix M; let Qs := optReconMatrix P; let Δ := Q - Qs
  have havg_mul : avgDiag P * invDiag (avgRowVec P) * P = P := by
    ext o x; rw [avgDiag_def, invDiag_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul]
    by_cases ho : avgRowVec P o = 0
    · have hsum0 : (∑ y : Fin d, P o y) / (d : ℝ) = 0 := by rw [← avgRowVec_apply, ho]
      have hP0 : P o x = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦
        perturbMatrix_nonneg hM o y).mp ((div_eq_zero_iff.mp hsum0).resolve_right
          (Nat.cast_ne_zero.mpr (by omega))) x (Finset.mem_univ x)
      rw [ho, zero_mul, zero_mul, hP0]
    · rw [mul_inv_cancel₀ ho, one_mul]
  have hΔP : Δ * P = 0 := by
    rw [Matrix.sub_mul, isUnbiasedRecon_iff.mp hQ,
      isUnbiasedRecon_iff.mp (optReconMatrix_isUnbiasedRecon hd hM hInj), sub_self]
  have hΔQ : Δ * avgDiag P * Qsᵀ = 0 := by
    rw [show Qs = optReconMatrix P by rfl, optReconMatrix_transpose, Matrix.mul_assoc Δ,
      ← Matrix.mul_assoc (avgDiag P), ← Matrix.mul_assoc (avgDiag P), havg_mul,
      ← Matrix.mul_assoc Δ P, hΔP, Matrix.zero_mul]
  have hQΔ : Qs * avgDiag P * Δᵀ = 0 := by
    rw [← show (Δ * avgDiag P * Qsᵀ)ᵀ = Qs * avgDiag P * Δᵀ by
      simp [Matrix.transpose_mul, Matrix.mul_assoc, avgDiag_def], hΔQ, Matrix.transpose_zero]
  have hdecomp : Q * avgDiag P * Qᵀ = Qs * avgDiag P * Qsᵀ + Δ * avgDiag P * Δᵀ := by
    rw [show Q = Qs + Δ by simp [Δ]]
    simp only [Matrix.add_mul, Matrix.transpose_add, Matrix.mul_add, hΔQ, hQΔ, add_zero, zero_add]
  have htr_nn : 0 ≤ Matrix.trace (Δ * avgDiag P * Δᵀ) := Finset.sum_nonneg fun i _ ↦ by
    simp only [Matrix.diag_apply, Matrix.mul_apply, avgDiag_def, Matrix.diagonal_apply,
      Matrix.transpose_apply]
    refine Finset.sum_nonneg fun o _ ↦ ?_
    rw [Finset.sum_eq_single o (fun _ _ hj ↦ by simp [hj]) (fun h ↦ absurd (Finset.mem_univ o) h)]
    simp only [↓reduceIte, avgRowVec_apply]; rw [mul_right_comm]
    exact mul_nonneg (mul_self_nonneg _)
      (div_nonneg (Finset.sum_nonneg fun x _ ↦ perturbMatrix_nonneg hM o x) (Nat.cast_nonneg d))
  rw [hdecomp, Matrix.trace_add]; linarith

/-- Exact worst-case distribution $\mathcal{L}_2$ loss of $\mathrm{URP}(P, Q^*)$ equals
$L_2^\downarrow(P, \frac{1}{d}\mathbf{1}, n)$ (`eq:urp_p_optimal`, `usenix.tex:465, 487`). -/
theorem urp_optRecon_worstDistL2Loss (hd : 2 ≤ d) (hn : 1 ≤ n) {M : Fin d → Fin m → ℝ}
    (hM : IsDiscreteMarkovKernel M) (hInj : Function.Injective (perturbMatrix M).mulVec) :
    let P := perturbMatrix M
    let hMU := urpPerturb_isDiscreteMarkovKernel (P := P)
      (isDiscreteMarkovKernel_perturbMatrix hM)
    worstDistL2Loss (n := n) hMU (linearEstimator (urpRecon (optReconMatrix P))) =
      distL2LowerBound P (uniformSimplex (by omega)) n := by
  intro P hMU; have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := by positivity
  rw [urp_worstDistL2Loss hd hn hM (optReconMatrix_isUnbiasedRecon hd1 hM hInj),
    optReconMatrix_mul_avgDiag_mul_transpose hd1 hM hInj, distL2LowerBound_def,
    fisherConstrainedInv_def, Matrix.trace_sub]
  have htr : Matrix.trace (Matrix.vecMulVec (fun x : Fin d ↦ ((uniformSimplex hd1).weights x : ℝ))
      (fun x ↦ ((uniformSimplex hd1).weights x : ℝ))) = 1 / (d : ℝ) := by
    rw [Matrix.trace]; simp only [Matrix.diag_apply, Matrix.vecMulVec_apply,
      uniformSimplex_weights, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hd_pos.ne']
  rw [htr, show (fun x : Fin d ↦ ((uniformSimplex hd1).weights x : ℝ)) = fun _ ↦ 1 / (d : ℝ) from
    funext fun x ↦ by rw [uniformSimplex_weights]]

/-- Exact worst-case frequency $\mathcal{L}_2$ loss of $\mathrm{URP}(P, Q^*)$ equals
$\frac{1}{n}(\mathrm{Tr}((P^T \overline{P}^{-1} P)^{-1}) - 1)$ (`usenix.tex:528`). -/
theorem urp_optRecon_worstFreqL2Loss (hd : 2 ≤ d) (hn : 1 ≤ n) {M : Fin d → Fin m → ℝ}
    (hM : IsDiscreteMarkovKernel M) (hInj : Function.Injective (perturbMatrix M).mulVec) :
    let P := perturbMatrix M
    let hMU := urpPerturb_isDiscreteMarkovKernel (P := P)
      (isDiscreteMarkovKernel_perturbMatrix hM)
    worstFreqL2Loss (n := n) hMU (linearEstimator (urpRecon (optReconMatrix P))) =
      (Matrix.trace (fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ)))⁻¹ - 1) / (n : ℝ) := by
  intro P hMU
  rw [urp_worstFreqL2Loss hd hn hM (optReconMatrix_isUnbiasedRecon (by omega) hM hInj),
    optReconMatrix_mul_avgDiag_mul_transpose (by omega) hM hInj]

end OptimizedReconstruction

section VarThetaToFAndPOptimality

variable {d m n : ℕ}

/-- Fubini decomposition of `distResponseMeasure` into i.i.d. sampling of $X \sim \theta^n$
followed by independent perturbation $O \sim M(X)$. -/
theorem integral_sampleMeasure_clientResponseMeasure {M : Fin d → Fin m → ℝ}
    (hM : IsDiscreteMarkovKernel M) (θ : StdSimplex NNReal (Fin d)) (n : ℕ)
    (f : (Fin n → Fin m) → ℝ) :
    ∫ O, f O ∂distResponseMeasure hM θ n = ∫ X : Fin n → Fin d,
      (∫ O, f O ∂clientResponseMeasure hM X) ∂sampleMeasure (categoricalMeasure θ) n := by
  rw [integral_distResponseMeasure_fintype, integral_fintype Integrable.of_finite]
  have hO (X : Fin n → Fin d) (O : Fin n → Fin m) :
      (clientResponseMeasure hM X).real {O} = ∏ i : Fin n, perturbMatrix M (O i) (X i) := by
    rw [clientResponseMeasure_def, Measure.real_def, Measure.pi_singleton, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [← Measure.real_def, hM.measureReal_toMeasure_singleton (X i) (O i), perturbMatrix_apply]
  simp_rw [sampleMeasure_real_singleton, categoricalMeasure_real_singleton, smul_eq_mul,
    integral_fintype Integrable.of_finite, hO, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun O _ ↦ ?_
  rw [show (∏ i : Fin n, (perturbMatrix M *ᵥ fun x ↦ (θ.weights x : ℝ)) (O i)) =
      ∑ X : Fin n → Fin d, ∏ i : Fin n, (θ.weights (X i) : ℝ) * perturbMatrix M (O i) (X i) by
    rw [← Fintype.prod_sum fun (i : Fin n) (x : Fin d) ↦
      (θ.weights x : ℝ) * perturbMatrix M (O i) x]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [Matrix.mulVec_apply_eq_sum]; exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun X _ ↦ by
    simp_rw [smul_eq_mul, ← mul_assoc, ← Finset.prod_mul_distrib]
private lemma integral_and_var_empiricalFreq (θ : StdSimplex NNReal (Fin d)) (hn : 1 ≤ n)
    (x : Fin d) : let μ_X := sampleMeasure (categoricalMeasure θ) n
    (∫ X : Fin n → Fin d, empiricalFreq X x ∂μ_X = (θ.weights x : ℝ)) ∧
      ∫ X : Fin n → Fin d, (empiricalFreq X x - (θ.weights x : ℝ)) ^ 2 ∂μ_X =
        ((θ.weights x : ℝ) - ((θ.weights x : ℝ)) ^ 2) / (n : ℝ) := by
  intro μ_X; have hn_pos : (0 : ℝ) < n := by positivity
  let ind : Fin d → ℝ := fun y ↦ if y = x then 1 else 0
  have hind1 : ∫ y, ind y ∂categoricalMeasure θ = (θ.weights x : ℝ) := by
    rw [integral_categoricalMeasure]; simp [ind]
  have hrew : (fun X : Fin n → Fin d ↦ empiricalFreq X x) =
      fun X ↦ ∑ i : Fin n, (n : ℝ)⁻¹ * ind (X i) := by
    ext X; rw [empiricalFreq_apply, ← Finset.mul_sum]; dsimp only [ind]
    rw [Finset.sum_boole]; field_simp [hn_pos.ne']
  obtain ⟨hm, hv⟩ := integral_and_var_sampleMeasure_sum (categoricalMeasure θ) n (n : ℝ)⁻¹ ind
  have hmean : ∫ X : Fin n → Fin d, empiricalFreq X x ∂μ_X = (θ.weights x : ℝ) := by
    rw [hrew, show μ_X = sampleMeasure (categoricalMeasure θ) n from rfl, hm, hind1]
    field_simp [hn_pos.ne']
  have hvar_eq : ∫ X : Fin n → Fin d, (empiricalFreq X x - (θ.weights x : ℝ)) ^ 2 ∂μ_X =
      Var[fun X ↦ empiricalFreq X x; μ_X] := by
    rw [variance_eq_integral (measurable_of_finite _).aemeasurable, hmean]
  refine ⟨hmean, ?_⟩
  rw [hvar_eq, hrew, show μ_X = sampleMeasure (categoricalMeasure θ) n from rfl, hv,
    variance_eq_sub MemLp.of_discrete, hind1,
    show ∫ y, (ind ^ 2) y ∂categoricalMeasure θ = (θ.weights x : ℝ) by
      rw [integral_categoricalMeasure]; simp [ind]]
  field_simp [hn_pos.ne']

/-- Every unbiased frequency estimator ($n \ge 1$) is an unbiased distribution estimator. -/
theorem isUnbiasedDistEst_of_isUnbiasedFreqEst {M : Fin d → Fin m → ℝ}
    (hM : IsDiscreteMarkovKernel M) (hn : 1 ≤ n) {est : (Fin n → Fin m) → Fin d → ℝ}
    (hunb : IsUnbiasedFreqEst hM est) : IsUnbiasedDistEst hM n est := by
  rw [isUnbiasedDistEst_iff]; intro θ x
  rw [integral_sampleMeasure_clientResponseMeasure hM θ n (fun O ↦ est O x)]
  simp_rw [(isUnbiasedFreqEst_iff.mp hunb) _ x]; exact (integral_and_var_empiricalFreq θ hn x).1

/-- Variance decomposition between frequency and distribution estimation (`thm:var_theta_to_f`,
`usenix.tex:514-520, 996-1018`). -/
theorem var_theta_to_f {M : Fin d → Fin m → ℝ} (hM : IsDiscreteMarkovKernel M) (hn : 1 ≤ n)
    {est : (Fin n → Fin m) → Fin d → ℝ} (hunb : IsUnbiasedFreqEst hM est)
    (θ : StdSimplex NNReal (Fin d)) (x : Fin d) :
    ∫ X, Var[fun O ↦ est O x; clientResponseMeasure hM X]
        ∂sampleMeasure (categoricalMeasure θ) n =
      Var[fun O ↦ est O x; distResponseMeasure hM θ n] +
        (((θ.weights x : ℝ)) ^ 2 - (θ.weights x : ℝ)) / (n : ℝ) := by
  have hunb_dist := isUnbiasedDistEst_of_isUnbiasedFreqEst hM hn hunb
  rw [variance_eq_integral (measurable_of_finite _).aemeasurable,
    (isUnbiasedDistEst_iff.mp hunb_dist) θ x, integral_sampleMeasure_clientResponseMeasure hM θ n
      (fun O ↦ (est O x - (θ.weights x : ℝ)) ^ 2)]
  have hinner (X : Fin n → Fin d) :
      ∫ O, (est O x - (θ.weights x : ℝ)) ^ 2 ∂clientResponseMeasure hM X =
        Var[fun O ↦ est O x; clientResponseMeasure hM X] +
          (empiricalFreq X x - (θ.weights x : ℝ)) ^ 2 := by
    have hc := (isUnbiasedFreqEst_iff.mp hunb) X x
    have hvar_X : ∫ O, (est O x - empiricalFreq X x) ^ 2 ∂clientResponseMeasure hM X =
        Var[fun O ↦ est O x; clientResponseMeasure hM X] := by
      rw [variance_eq_integral (measurable_of_finite _).aemeasurable, hc]
    have hcross : ∫ O, (est O x - empiricalFreq X x) ∂clientResponseMeasure hM X = 0 := by
      rw [integral_sub Integrable.of_finite (integrable_const _), hc, integral_const,
        probReal_univ, smul_eq_mul, one_mul, sub_self]
    rw [show (fun O ↦ (est O x - (θ.weights x : ℝ)) ^ 2) = fun O ↦
        (est O x - empiricalFreq X x) ^ 2 + (empiricalFreq X x - (θ.weights x : ℝ)) ^ 2 +
          2 * (empiricalFreq X x - (θ.weights x : ℝ)) * (est O x - empiricalFreq X x) from
        funext fun O ↦ by ring, integral_add Integrable.of_finite Integrable.of_finite,
      integral_add Integrable.of_finite (integrable_const _), integral_const_mul, hcross,
      mul_zero, add_zero, integral_const, probReal_univ, smul_eq_mul, one_mul, hvar_X]
  simp_rw [hinner]; rw [integral_add Integrable.of_finite Integrable.of_finite,
    (integral_and_var_empiricalFreq θ hn x).2]; ring

/-- Expected frequency $L_2$ loss equals distribution $L_2$ loss shifted by
$\frac{1}{n}(\|\theta\|_2^2 - 1)$ (`usenix.tex:523`). -/
theorem freqL2Loss_expectation_eq {M : Fin d → Fin m → ℝ} (hM : IsDiscreteMarkovKernel M)
    (hn : 1 ≤ n) {est : (Fin n → Fin m) → Fin d → ℝ} (hunb : IsUnbiasedFreqEst hM est)
    (θ : StdSimplex NNReal (Fin d)) :
    ∫ X, freqL2Loss hM est X ∂sampleMeasure (categoricalMeasure θ) n =
      distL2Loss hM est θ + (∑ x : Fin d, ((θ.weights x : ℝ)) ^ 2 - 1) / (n : ℝ) := by
  have hunb_dist := isUnbiasedDistEst_of_isUnbiasedFreqEst hM hn hunb
  simp_rw [freqL2Loss_eq_sum_var hM (isUnbiasedFreqEst_iff.mp hunb)]
  rw [MeasureTheory.integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  simp_rw [var_theta_to_f hM hn hunb θ]
  rw [Finset.sum_add_distrib, ← distL2Loss_eq_sum_var hM (isUnbiasedDistEst_iff.mp hunb_dist) θ,
    ← Finset.sum_div, Finset.sum_sub_distrib,
    show ∑ x : Fin d, (θ.weights x : ℝ) = 1 by exact_mod_cast θ.total_of_fintype]

/-- Theorem (`usenix.tex:507-509`, $\mathcal{L}_2$ part): $\mathrm{URP}(P, Q^*)$ is a
$P$-optimal distribution estimator for $\mathcal{L}_2$. The $\mathcal{L}_1$ counterpart fails for
asymmetric $P$ (`erratum_p_optimality_l1_asymmetric_counterexample`). -/
theorem urp_optRecon_pOptimal_dist (hd : 2 ≤ d) (hn : 1 ≤ n) {M : Fin d → Fin m → ℝ}
    (hM : IsDiscreteMarkovKernel M) (hInj : Function.Injective (perturbMatrix M).mulVec) :
    let P := perturbMatrix M
    let hMU := urpPerturb_isDiscreteMarkovKernel (P := P)
      (isDiscreteMarkovKernel_perturbMatrix hM)
    IsPOptimalDistL2 hMU hM n (linearEstimator (urpRecon (optReconMatrix P))) := by
  intro P hMU; have hd1 : 1 ≤ d := by omega
  have hQU : IsUnbiasedRecon (perturbMatrix (kernelOfMatrix (urpPerturb P)))
      (urpRecon (optReconMatrix P)) := by
    rw [perturbMatrix_kernelOfMatrix]
    exact urp_unbiasedRecon (optReconMatrix_isUnbiasedRecon hd1 hM hInj)
  refine ⟨linearEstimator_isUnbiasedDistEst hMU hQU hn, fun est hest ↦ ?_⟩
  rw [urp_optRecon_worstDistL2Loss hd hn hM hInj, worstDistL2Loss_def]
  exact (cramerRao_distL2_lower_bound hM hInj hn (uniformSimplex hd1)
    (fun x ↦ by rw [uniformSimplex_weights]; positivity) hest).trans
    (le_csSup (bddAbove_range_distL2Loss hM est) ⟨uniformSimplex hd1, rfl⟩)

/-- Theorem (`usenix.tex:535-537`, $\mathcal{L}_2$ part): $\mathrm{URP}(P, Q^*)$ is a $P$-optimal
frequency estimator for $\mathcal{L}_2$. The $\mathcal{L}_1$ counterpart fails for asymmetric $P$
(`erratum_p_optimality_l1_asymmetric_counterexample`). -/
theorem urp_optRecon_pOptimal_freq (hd : 2 ≤ d) (hn : 1 ≤ n) {M : Fin d → Fin m → ℝ}
    (hM : IsDiscreteMarkovKernel M) (hInj : Function.Injective (perturbMatrix M).mulVec) :
    let P := perturbMatrix M
    let hMU := urpPerturb_isDiscreteMarkovKernel (P := P)
      (isDiscreteMarkovKernel_perturbMatrix hM)
    IsPOptimalFreqL2 hMU hM (linearEstimator (n := n) (urpRecon (optReconMatrix P))) := by
  intro P hMU; have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := by positivity
  have hQU : IsUnbiasedRecon (perturbMatrix (kernelOfMatrix (urpPerturb P)))
      (urpRecon (optReconMatrix P)) := by
    rw [perturbMatrix_kernelOfMatrix]
    exact urp_unbiasedRecon (optReconMatrix_isUnbiasedRecon hd1 hM hInj)
  refine ⟨linearEstimator_isUnbiasedFreqEst hMU hQU hn, fun est hest ↦ ?_⟩
  rw [urp_optRecon_worstFreqL2Loss hd hn hM hInj]
  let θu := uniformSimplex hd1
  have hpos : ∀ x : Fin d, 0 < (θu.weights x : ℝ) := fun x ↦ by
    simp only [θu, uniformSimplex_weights]; positivity
  have hsum_sq : ∑ x : Fin d, ((θu.weights x : ℝ)) ^ 2 = 1 / (d : ℝ) := by
    simp only [θu, uniformSimplex_weights, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hd_pos.ne']
  have hcr := cramerRao_distL2_lower_bound hM hInj hn θu hpos
    (isUnbiasedDistEst_of_isUnbiasedFreqEst hM hn hest)
  have hlb_eq : distL2LowerBound P θu n + (∑ x : Fin d, ((θu.weights x : ℝ)) ^ 2 - 1) / (n : ℝ) =
      (Matrix.trace (fisherUnconstrained P (fun _ ↦ 1 / (d : ℝ)))⁻¹ - 1) / (n : ℝ) := by
    rw [← urp_optRecon_worstDistL2Loss hd hn hM hInj,
      urp_worstDistL2Loss hd hn hM (optReconMatrix_isUnbiasedRecon hd1 hM hInj),
      optReconMatrix_mul_avgDiag_mul_transpose hd1 hM hInj, hsum_sq]; ring
  have hle (X : Fin n → Fin d) : freqL2Loss hM est X ≤ worstFreqL2Loss hM est := by
    rw [worstFreqL2Loss_def]; exact le_csSup (bddAbove_range_freqL2Loss hM est) ⟨X, rfl⟩
  have havg_le : ∫ X, freqL2Loss hM est X ∂sampleMeasure (categoricalMeasure θu) n ≤
      worstFreqL2Loss hM est :=
    (integral_mono Integrable.of_finite (integrable_const _) hle).trans_eq (by simp)
  linarith [freqL2Loss_expectation_eq hM hn hest θu]

end VarThetaToFAndPOptimality

end Papers.arxiv_2603_11523
