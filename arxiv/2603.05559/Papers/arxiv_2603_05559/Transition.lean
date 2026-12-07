module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoki Yamagami, Mikio Hasegawa, Takatomo
   Mihana, Ryoichi Horisaki, Atsushi Uchida, "Autocorrelation effects in a stochastic-process
   model for solving two-armed bandit problems", arXiv:2603.05559 (v2),
   https://arxiv.org/abs/2603.05559. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.Unichain
public import Papers.arxiv_2603_05559.Model
public import TauCeti.Probability.Process.MarkovChain

/-!
# Coupled Markov Process Transitions, Master Equation, and Block Recurrences

This module formalizes Section 2.2 (`\label{modeling:subsec:stochastic}`, Eqs.
`\label{modeling:eq:cdr2}` and (7)) and Sections 4.2–4.3 (`\label{methods:subsec:details}`, Eqs.
`\label{methods:eq:transition}`–`\label{methods:eq:mu:pedge}`) of Yamagami et al.
(`arXiv:2603.05559v2`), establishing:

1. **One-step transition kernel on $\{\pm x\} \times \{-N, \dots, N\}$**: clamped upward and
   downward threshold indices (`upIndex`, `downIndex`), single-step threshold transition
   probability (`thresholdStepProb`), coupled transition operator $M$ (`jointTransition`) and its
   row-stochastic transpose (`jointRowTransition`), and realization as a homogeneous Markov chain
   `TauCeti.Probability.markovChainLaw` (`jointMarkovKernel`, `jointMarkovChainLaw`).
2. **Probability evolution and Correct Decision Rate**: symmetric initial distribution
   $\mu_1(\pm x, 0) = 1/2$ (`initialDist`), $k$-step distribution `stateDist`, and Correct
   Decision Rate `cdrSeq` with equivalence to the arm-$A$ selection probability
   `cdrSeq_eq_sum_selectArm`.
3. **$2 \times 2$ block-matrix recurrences**: diagonal reward/loss matrices $Q(i)$ and $P(i)$
   (`blockQ`, `blockP`) and interior, lower-boundary ($-N$), and upper-boundary ($+N$) block
   recurrences (`sliceVec_stateDist_succ_interior`, `sliceVec_stateDist_succ_zero`,
   `sliceVec_stateDist_succ_last`).

## Main declarations

* `Papers.arxiv_2603_05559.upIndex`, `Papers.arxiv_2603_05559.downIndex`,
  `Papers.arxiv_2603_05559.thresholdStepProb`, `Papers.arxiv_2603_05559.jointTransition`,
  `Papers.arxiv_2603_05559.jointRowTransition`,
  `Papers.arxiv_2603_05559.isStochasticMatrix_jointRowTransition`.
* `Papers.arxiv_2603_05559.jointMarkovKernel`, `Papers.arxiv_2603_05559.jointMarkovChainLaw`,
  `Papers.arxiv_2603_05559.jointMarkovChainLaw_map_eval_real_singleton`.
* `Papers.arxiv_2603_05559.initialDist`, `Papers.arxiv_2603_05559.stateDist`,
  `Papers.arxiv_2603_05559.stateDist_eq_pow_mulVec`, `Papers.arxiv_2603_05559.cdrSeq`,
  `Papers.arxiv_2603_05559.cdrSeq_eq_sum_selectArm`.
* `Papers.arxiv_2603_05559.blockQ`, `Papers.arxiv_2603_05559.blockP`,
  `Papers.arxiv_2603_05559.sliceVec`,
  `Papers.arxiv_2603_05559.sliceVec_stateDist_succ_interior`,
  `Papers.arxiv_2603_05559.sliceVec_stateDist_succ_zero`,
  `Papers.arxiv_2603_05559.sliceVec_stateDist_succ_last`.

## Source correspondence

* `00_tsdm.tex` (`arXiv:2603.05559v2`):
  * `\label{modeling:eq:cdr2}` & Eq. (7): `initialDist`, `cdrSeq`, `cdrSeq_eq_sum_selectArm`.
  * `\label{methods:subsec:details}` (Eqs. `\label{methods:eq:transition}`):
    `thresholdStepProb`, `jointTransition`, `stateDist`, `blockQ`,
    `blockP`, `sliceVec_stateDist_succ_interior`, `sliceVec_stateDist_succ_zero`,
    `sliceVec_stateDist_succ_last`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal

namespace Papers.arxiv_2603_05559

/-! ### 1. Clamped threshold step indices and transition probabilities -/

/-- Clamped upward threshold index corresponding to $\min\{i + 1, N\}$. -/
def upIndex (N : ℕ) (i : ThresholdState N) : ThresholdState N :=
  ⟨min ((i : ℕ) + 1) (2 * N), by omega⟩

/-- Definitional equality for `upIndex`. -/
theorem upIndex_def (N : ℕ) (i : ThresholdState N) :
    upIndex N i = ⟨min ((i : ℕ) + 1) (2 * N), by omega⟩ := rfl

/-- Clamped downward threshold index corresponding to $\max\{i - 1, -N\}$. -/
def downIndex (N : ℕ) (i : ThresholdState N) : ThresholdState N :=
  ⟨(i : ℕ) - 1, by omega⟩

/-- Definitional equality for `downIndex`. -/
theorem downIndex_def (N : ℕ) (i : ThresholdState N) :
    downIndex N i = ⟨(i : ℕ) - 1, by omega⟩ := rfl

lemma thresholdVal_upIndex (N : ℕ) (i : ThresholdState N) :
    thresholdVal N (upIndex N i) = min (thresholdVal N i + 1) (N : ℤ) := by
  simp only [thresholdVal_def, upIndex]
  omega

lemma thresholdVal_downIndex (N : ℕ) (i : ThresholdState N) :
    thresholdVal N (downIndex N i) = max (thresholdVal N i - 1) (-(N : ℤ)) := by
  simp only [thresholdVal_def, downIndex]
  omega

/-- For $N \ge 1$, the clamped upward and downward threshold targets are always distinct. -/
theorem upIndex_ne_downIndex {N : ℕ} (hN : 1 ≤ N) (i : ThresholdState N) :
    upIndex N i ≠ downIndex N i := by
  intro h
  have hval := congrArg Fin.val h
  simp only [upIndex, downIndex] at hval
  omega

/-- Single-step threshold transition probability $\mathbb{P}(\theta_{n+1} = j \mid
(s_n, \theta_n) = (\sigma, i))$. -/
noncomputable def thresholdStepProb (N : ℕ) (x pA pB : ℝ) (σ : Bool)
    (i j : ThresholdState N) : ℝ :=
  if j = upIndex N i then upwardProb x pA pB σ (thresholdVal N i)
  else if j = downIndex N i then 1 - upwardProb x pA pB σ (thresholdVal N i)
  else 0

/-- Definitional equality for `thresholdStepProb`. -/
theorem thresholdStepProb_def (N : ℕ) (x pA pB : ℝ) (σ : Bool) (i j : ThresholdState N) :
    thresholdStepProb N x pA pB σ i j =
      if j = upIndex N i then upwardProb x pA pB σ (thresholdVal N i)
      else if j = downIndex N i then 1 - upwardProb x pA pB σ (thresholdVal N i)
      else 0 :=
  rfl

lemma thresholdStepProb_nonneg {N : ℕ} {x pA pB : ℝ} (hpA0 : 0 ≤ pA) (hpA1 : pA ≤ 1)
    (hpB0 : 0 ≤ pB) (hpB1 : pB ≤ 1) (σ : Bool) (i j : ThresholdState N) :
    0 ≤ thresholdStepProb N x pA pB σ i j := by
  unfold thresholdStepProb
  split_ifs
  · exact upwardProb_nonneg hpA1 hpB0 σ _
  · linarith [upwardProb_le_one (x := x) hpA0 hpB1 σ (thresholdVal N i)]
  · exact le_rfl

lemma thresholdStepProb_sum_eq_one {N : ℕ} (hN : 1 ≤ N) (x pA pB : ℝ) (σ : Bool)
    (i : ThresholdState N) :
    ∑ j : ThresholdState N, thresholdStepProb N x pA pB σ i j = 1 := by
  have hne : downIndex N i ≠ upIndex N i := (upIndex_ne_downIndex hN i).symm
  rw [Finset.sum_eq_add (upIndex N i) (downIndex N i) (upIndex_ne_downIndex hN i)
    (fun j _ hj ↦ by simp [thresholdStepProb, hj.1, hj.2])
    (fun h ↦ absurd (Finset.mem_univ _) h)
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp [thresholdStepProb, hne]

/-! ### 2. Joint transition matrix, Markov chain realization, and probability evolution -/

/-- Column-stochastic transition matrix $M$ of the coupled Markov process $(s_n, \theta_n)$
(`\label{methods:eq:transition}` and `Eq. (33)`): entry `((j, τ), (i, σ))` is the one-step
transition probability from $(\sigma, i)$ to $(\tau, j)$. -/
noncomputable def jointTransition (N : ℕ) (x pA pB γ : ℝ) :
    Matrix (JointState N) (JointState N) ℝ :=
  Matrix.of fun dst src ↦
    signalMatrix γ dst.2 src.2 * thresholdStepProb N x pA pB src.2 src.1 dst.1

/-- Definitional equality for `jointTransition`. -/
theorem jointTransition_def (N : ℕ) (x pA pB γ : ℝ) :
    jointTransition N x pA pB γ =
      Matrix.of fun dst src ↦
        signalMatrix γ dst.2 src.2 * thresholdStepProb N x pA pB src.2 src.1 dst.1 :=
  rfl

@[simp]
lemma jointTransition_apply (N : ℕ) (x pA pB γ : ℝ) (dst src : JointState N) :
    jointTransition N x pA pB γ dst src =
      signalMatrix γ dst.2 src.2 * thresholdStepProb N x pA pB src.2 src.1 dst.1 :=
  rfl

/-- Row-stochastic transition matrix $M^{\mathsf{T}}$ of the coupled Markov process
$(s_n, \theta_n)$, compatible with `ProbabilityTheory.IsStochasticMatrix`. -/
noncomputable def jointRowTransition (N : ℕ) (x pA pB γ : ℝ) :
    Matrix (JointState N) (JointState N) ℝ :=
  (jointTransition N x pA pB γ)ᵀ

/-- Definitional equality for `jointRowTransition`. -/
theorem jointRowTransition_def (N : ℕ) (x pA pB γ : ℝ) :
    jointRowTransition N x pA pB γ = (jointTransition N x pA pB γ)ᵀ := rfl

@[simp]
lemma jointRowTransition_apply (N : ℕ) (x pA pB γ : ℝ) (src dst : JointState N) :
    jointRowTransition N x pA pB γ src dst =
      signalMatrix γ dst.2 src.2 * thresholdStepProb N x pA pB src.2 src.1 dst.1 :=
  rfl

/-- `jointRowTransition` is row-stochastic whenever $N \ge 1$ and $p_A, p_B, \gamma \in [0, 1]$. -/
theorem isStochasticMatrix_jointRowTransition {N : ℕ} (hN : 1 ≤ N) {x pA pB γ : ℝ}
    (hpA0 : 0 ≤ pA) (hpA1 : pA ≤ 1) (hpB0 : 0 ≤ pB) (hpB1 : pB ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    IsStochasticMatrix (jointRowTransition N x pA pB γ) := by
  have hSig := isStochasticMatrix_signalRowMatrix hγ0 hγ1
  refine ⟨fun src dst ↦ ?_, fun src ↦ ?_⟩
  · exact mul_nonneg (hSig.nonneg src.2 dst.2)
      (thresholdStepProb_nonneg hpA0 hpA1 hpB0 hpB1 src.2 src.1 dst.1)
  · simp only [jointRowTransition_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, thresholdStepProb_sum_eq_one hN x pA pB src.2 src.1, mul_one]
    simpa [signalRowMatrix_apply] using hSig.row_sum src.2

/-- Symmetric initial joint distribution $\mu_1(\pm x, 0) = 1/2$ (`Eq. (7)`). -/
noncomputable def initialDist (N : ℕ) : JointState N → ℝ :=
  fun s ↦ if s.1 = initialThreshold N then 1 / 2 else 0

/-- Definitional equality for `initialDist`. -/
theorem initialDist_def (N : ℕ) :
    initialDist N = fun s ↦ if s.1 = initialThreshold N then 1 / 2 else 0 := rfl

@[simp]
lemma initialDist_apply (N : ℕ) (s : JointState N) :
    initialDist N s = if s.1 = initialThreshold N then 1 / 2 else 0 := rfl

/-- `initialDist N` is a finite probability distribution on `JointState N`. -/
theorem isProbDist_initialDist (N : ℕ) : IsProbDist (initialDist N) := by
  refine isProbDist_iff.mpr ⟨fun s ↦ ?_, ?_⟩
  · simp only [initialDist_apply]
    split_ifs <;> norm_num
  · simp only [initialDist_apply, Fintype.sum_prod_type]
    simp

/-- Joint state distribution $\mu_{k+1}$ after $k$ transition steps from `initialDist N`. -/
noncomputable def stateDist (N : ℕ) (x pA pB γ : ℝ) : ℕ → JointState N → ℝ
  | 0 => initialDist N
  | k + 1 => jointTransition N x pA pB γ *ᵥ stateDist N x pA pB γ k

@[simp]
lemma stateDist_zero (N : ℕ) (x pA pB γ : ℝ) :
    stateDist N x pA pB γ 0 = initialDist N := rfl

@[simp]
lemma stateDist_succ (N : ℕ) (x pA pB γ : ℝ) (k : ℕ) :
    stateDist N x pA pB γ (k + 1) =
      jointTransition N x pA pB γ *ᵥ stateDist N x pA pB γ k := rfl

/-- Closed-form matrix-power expression $\mu_{k+1} = M^k \mu_1$. -/
theorem stateDist_eq_pow_mulVec (N : ℕ) (x pA pB γ : ℝ) (k : ℕ) :
    stateDist N x pA pB γ k = (jointTransition N x pA pB γ ^ k) *ᵥ initialDist N := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [stateDist_succ, ih, pow_succ', Matrix.mulVec_mulVec]

/-- Equivalent row-vector form $\mu_{k+1} = \mu_1 (M^{\mathsf{T}})^k$. -/
theorem stateDist_eq_vecMul_pow (N : ℕ) (x pA pB γ : ℝ) (k : ℕ) :
    stateDist N x pA pB γ k = initialDist N ᵥ* (jointRowTransition N x pA pB γ ^ k) := by
  rw [stateDist_eq_pow_mulVec, jointRowTransition_def, ← Matrix.transpose_pow,
    ← Matrix.vecMul_transpose]

/-- At every decision step $k$, `stateDist N x pA pB γ k` is a probability distribution. -/
theorem isProbDist_stateDist {N : ℕ} (hN : 1 ≤ N) {x pA pB γ : ℝ}
    (hpA0 : 0 ≤ pA) (hpA1 : pA ≤ 1) (hpB0 : 0 ≤ pB) (hpB1 : pB ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (k : ℕ) :
    IsProbDist (stateDist N x pA pB γ k) := by
  have hStoch := isStochasticMatrix_jointRowTransition (x := x) hN hpA0 hpA1 hpB0 hpB1 hγ0 hγ1
  induction k with
  | zero => exact isProbDist_initialDist N
  | succ k ih =>
    refine isProbDist_iff.mpr ⟨fun dst ↦ ?_, ?_⟩
    · rw [stateDist_succ, Matrix.mulVec, dotProduct]
      refine Finset.sum_nonneg fun src _ ↦ ?_
      exact mul_nonneg (hStoch.nonneg src dst) (ih.nonneg src)
    · rw [stateDist_succ]
      simp_rw [Matrix.mulVec, dotProduct]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul]
      have hrow (src : JointState N) :
          ∑ dst : JointState N, jointTransition N x pA pB γ dst src = 1 := by
        simpa [jointRowTransition_apply] using hStoch.row_sum src
      simp_rw [hrow, one_mul]
      exact ih.sum_eq_one

/-! ### 3. Realization as a `TauCeti` Markov chain on trajectories -/

/-- Homogeneous Markov transition kernel on `JointState N` induced by `jointRowTransition`. -/
noncomputable def jointMarkovKernel {N : ℕ} (hN : 1 ≤ N) {x pA pB γ : ℝ}
    (hpA0 : 0 ≤ pA) (hpA1 : pA ≤ 1) (hpB0 : 0 ≤ pB) (hpB1 : pB ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    [MeasurableSpace (JointState N)] [MeasurableSingletonClass (JointState N)] :
    Kernel (JointState N) (JointState N) :=
  Matrix.rowStochastic.toKernel
    (IsStochasticMatrix.toRowStochastic
      (isStochasticMatrix_jointRowTransition (x := x) hN hpA0 hpA1 hpB0 hpB1 hγ0 hγ1))

instance {N : ℕ} (hN : 1 ≤ N) {x pA pB γ : ℝ}
    (hpA0 : 0 ≤ pA) (hpA1 : pA ≤ 1) (hpB0 : 0 ≤ pB) (hpB1 : pB ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    [MeasurableSpace (JointState N)] [MeasurableSingletonClass (JointState N)] :
    IsMarkovKernel (jointMarkovKernel (x := x) hN hpA0 hpA1 hpB0 hpB1 hγ0 hγ1) := by
  unfold jointMarkovKernel
  infer_instance

/-- Path measure `TauCeti.Probability.markovChainLaw` on `ℕ → JointState N` started from
`initialDist N`. -/
noncomputable def jointMarkovChainLaw {N : ℕ} (hN : 1 ≤ N) {x pA pB γ : ℝ}
    (hpA0 : 0 ≤ pA) (hpA1 : pA ≤ 1) (hpB0 : 0 ≤ pB) (hpB1 : pB ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    [MeasurableSpace (JointState N)] [MeasurableSingletonClass (JointState N)] :
    Measure (ℕ → JointState N) :=
  markovChainLaw (isProbDist_initialDist N).toPMF.toMeasure
    (jointMarkovKernel (x := x) hN hpA0 hpA1 hpB0 hpB1 hγ0 hγ1)

/-- At every step $k$, the marginal probability of `jointMarkovChainLaw` at state $s$ equals
`stateDist N x pA pB γ k s`. -/
theorem jointMarkovChainLaw_map_eval_real_singleton {N : ℕ} (hN : 1 ≤ N) {x pA pB γ : ℝ}
    (hpA0 : 0 ≤ pA) (hpA1 : pA ≤ 1) (hpB0 : 0 ≤ pB) (hpB1 : pB ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    [MeasurableSpace (JointState N)] [MeasurableSingletonClass (JointState N)]
    (k : ℕ) (s : JointState N) :
    ((jointMarkovChainLaw (x := x) hN hpA0 hpA1 hpB0 hpB1 hγ0 hγ1).map
        (fun ω : ℕ → JointState N ↦ ω k)).real {s} =
      stateDist N x pA pB γ k s := by
  let hStoch := isStochasticMatrix_jointRowTransition (x := x) hN hpA0 hpA1 hpB0 hpB1 hγ0 hγ1
  let κ := jointMarkovKernel (x := x) hN hpA0 hpA1 hpB0 hpB1 hγ0 hγ1
  let ν := (isProbDist_initialDist N).toPMF.toMeasure
  have hlaw : jointMarkovChainLaw (x := x) hN hpA0 hpA1 hpB0 hpB1 hγ0 hγ1 =
      κ.markovChainKernel ∘ₘ ν :=
    Measure.markovChainLaw_eq_comp ν κ
  rw [hlaw, Measure.map_comp _ _ (measurable_pi_apply k),
    Kernel.markovChainKernel_map_eval,
    Measure.real_def, Measure.bind_apply (measurableSet_singleton s) (κ ^ k).aemeasurable,
    lintegral_fintype]
  have hterm (src : JointState N) :
      ((κ ^ k) src {s}).toReal * (ν {src}).toReal =
        initialDist N src * (jointRowTransition N x pA pB γ ^ k) src s := by
    have hk : ((κ ^ k) src {s}).toReal = (jointRowTransition N x pA pB γ ^ k) src s := by
      dsimp only [κ, jointMarkovKernel]
      rw [← Matrix.rowStochastic.toKernel_pow, Matrix.rowStochastic.toKernel_apply_singleton,
        SubmonoidClass.coe_pow, ENNReal.coe_toReal,
        IsStochasticMatrix.coe_toRowStochastic_pow_apply hStoch]
    have hν : (ν {src}).toReal = initialDist N src := by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton src),
        IsProbDist.toPMF_apply, ENNReal.toReal_ofReal ((isProbDist_initialDist N).nonneg src)]
    rw [hk, hν, mul_comm]
  rw [ENNReal.toReal_sum (fun src _ ↦ ENNReal.mul_ne_top
    (measure_ne_top _ _) (measure_ne_top _ _))]
  simp_rw [ENNReal.toReal_mul, hterm]
  rw [stateDist_eq_vecMul_pow, Matrix.vecMul, dotProduct]

/-! ### 4. Correct Decision Rate (CDR) -/

/-- Correct Decision Rate $\mathrm{CDR}_{k+1}$: probability mass on
states where arm $A$ is selected ($i \le \lfloor x \rfloor$ for $+x$ and
$i \le -\lfloor x \rfloor - 1$ for $-x$). -/
noncomputable def cdrSeq (N : ℕ) (x pA pB γ : ℝ) (k : ℕ) : ℝ :=
  (∑ i : ThresholdState N with thresholdVal N i ≤ ⌊x⌋, stateDist N x pA pB γ k (i, true)) +
    (∑ i : ThresholdState N with thresholdVal N i ≤ -⌊x⌋ - 1, stateDist N x pA pB γ k (i, false))

/-- Definitional equality for `cdrSeq`. -/
theorem cdrSeq_def (N : ℕ) (x pA pB γ : ℝ) (k : ℕ) :
    cdrSeq N x pA pB γ k =
      (∑ i : ThresholdState N with thresholdVal N i ≤ ⌊x⌋,
          stateDist N x pA pB γ k (i, true)) +
        (∑ i : ThresholdState N with thresholdVal N i ≤ -⌊x⌋ - 1,
          stateDist N x pA pB γ k (i, false)) :=
  rfl

/-- For non-integer $x \in (0, N) \setminus \mathbb{N}$, `cdrSeq` equals the total probability
of selecting arm $A$ under `selectArm`. -/
theorem cdrSeq_eq_sum_selectArm {N : ℕ} {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) N)
    (hx_nat : ∀ m : ℕ, x ≠ m) (pA pB γ : ℝ) (k : ℕ) :
    cdrSeq N x pA pB γ k =
      ∑ s : JointState N with selectArm (signalVal x s.2) (thresholdVal N s.1) = .A,
        stateDist N x pA pB γ k s := by
  classical
  have h1 :
      (∑ i : ThresholdState N with thresholdVal N i ≤ ⌊x⌋,
        stateDist N x pA pB γ k (i, true)) =
      ∑ i : ThresholdState N,
        if selectArm (signalVal x true) (thresholdVal N i) = .A then
          stateDist N x pA pB γ k (i, true)
        else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [selectArm_signalVal_true_iff hx hx_nat]
  have h2 :
      (∑ i : ThresholdState N with thresholdVal N i ≤ -⌊x⌋ - 1,
        stateDist N x pA pB γ k (i, false)) =
      ∑ i : ThresholdState N,
        if selectArm (signalVal x false) (thresholdVal N i) = .A then
          stateDist N x pA pB γ k (i, false)
        else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [selectArm_signalVal_false_iff hx hx_nat]
  rw [cdrSeq_def, h1, h2, ← Finset.sum_add_distrib, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_bool]

/-! ### 5. `2 × 2` block-matrix recurrences -/

/-- Diagonal $2 \times 2$ upward-transition matrix $Q(i) = \mathrm{diag}(q(x, i), q(-x, i))$. -/
noncomputable def blockQ (x pA pB : ℝ) (i : ℤ) : Matrix Bool Bool ℝ :=
  Matrix.diagonal fun σ ↦ upwardProb x pA pB σ i

/-- Definitional equality for `blockQ`. -/
theorem blockQ_def (x pA pB : ℝ) (i : ℤ) :
    blockQ x pA pB i = Matrix.diagonal fun σ ↦ upwardProb x pA pB σ i := rfl

@[simp]
lemma blockQ_apply (x pA pB : ℝ) (i : ℤ) (τ σ : Bool) :
    blockQ x pA pB i τ σ = if τ = σ then upwardProb x pA pB σ i else 0 := by
  simp only [blockQ, Matrix.diagonal_apply]
  split_ifs with h <;> simp [h]

/-- Diagonal $2 \times 2$ downward-transition matrix
$P(i) = \mathrm{diag}(1 - q(x, i), 1 - q(-x, i))$. -/
noncomputable def blockP (x pA pB : ℝ) (i : ℤ) : Matrix Bool Bool ℝ :=
  Matrix.diagonal fun σ ↦ 1 - upwardProb x pA pB σ i

/-- Definitional equality for `blockP`. -/
theorem blockP_def (x pA pB : ℝ) (i : ℤ) :
    blockP x pA pB i = Matrix.diagonal fun σ ↦ 1 - upwardProb x pA pB σ i := rfl

@[simp]
lemma blockP_apply (x pA pB : ℝ) (i : ℤ) (τ σ : Bool) :
    blockP x pA pB i τ σ = if τ = σ then 1 - upwardProb x pA pB σ i else 0 := by
  simp only [blockP, Matrix.diagonal_apply]
  split_ifs with h <;> simp [h]

/-- Two-component slice vector $\bfit{\mu}_n(i) = (\mu_n(x, i), \mu_n(-x, i))^{\mathsf{T}}$ at
threshold index `i` (`Eq. (23)`). -/
def sliceVec {N : ℕ} (μ : JointState N → ℝ) (i : ThresholdState N) : Bool → ℝ :=
  fun σ ↦ μ (i, σ)

/-- Definitional equality for `sliceVec`. -/
theorem sliceVec_def {N : ℕ} (μ : JointState N → ℝ) (i : ThresholdState N) :
    sliceVec μ i = fun σ ↦ μ (i, σ) := rfl

@[simp]
lemma sliceVec_apply {N : ℕ} (μ : JointState N → ℝ) (i : ThresholdState N) (σ : Bool) :
    sliceVec μ i σ = μ (i, σ) := rfl

private lemma step_sum_formula {N : ℕ} (hN : 1 ≤ N) (x pA pB γ : ℝ) (μ : JointState N → ℝ)
    (i : ThresholdState N) (τ : Bool) :
    (jointTransition N x pA pB γ *ᵥ μ) (i, τ) =
      ∑ j : ThresholdState N,
        ((signalMatrix γ * blockQ x pA pB (thresholdVal N j)) *ᵥ sliceVec μ j) τ *
          (if i = upIndex N j then 1 else 0) +
      ∑ j : ThresholdState N,
        ((signalMatrix γ * blockP x pA pB (thresholdVal N j)) *ᵥ sliceVec μ j) τ *
          (if i = downIndex N j then 1 else 0) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hne : upIndex N j ≠ downIndex N j := upIndex_ne_downIndex hN j
  simp only [jointTransition_apply, thresholdStepProb_def, Matrix.mulVec, dotProduct,
    Matrix.mul_apply, blockQ_apply, blockP_apply, signalMatrix_apply, sliceVec_apply,
    Fintype.sum_bool]
  by_cases hu : i = upIndex N j
  · cases τ <;> simp [hu, hne]
  · by_cases hd : i = downIndex N j
    · cases τ <;> simp [hd, hne.symm]
    · cases τ <;> simp [hu, hd]

/-- Interior $2 \times 2$ block recurrence for
$-N < i < N$ (i.e. $0 < i < 2N$ in `Fin (2 * N + 1)`). -/
theorem sliceVec_stateDist_succ_interior {N : ℕ} (x pA pB γ : ℝ) (k : ℕ)
    (i : ThresholdState N) (hi0 : 0 < (i : ℕ)) (hiN : (i : ℕ) < 2 * N) :
    sliceVec (stateDist N x pA pB γ (k + 1)) i =
      (signalMatrix γ * blockQ x pA pB (thresholdVal N i - 1)) *ᵥ
        sliceVec (stateDist N x pA pB γ k) ⟨(i : ℕ) - 1, by omega⟩ +
      (signalMatrix γ * blockP x pA pB (thresholdVal N i + 1)) *ᵥ
        sliceVec (stateDist N x pA pB γ k) ⟨(i : ℕ) + 1, by omega⟩ := by
  have hN : 1 ≤ N := by omega
  ext τ
  simp only [sliceVec_apply, stateDist_succ, Pi.add_apply]
  rw [step_sum_formula hN]
  let im : ThresholdState N := ⟨(i : ℕ) - 1, by omega⟩
  let ip : ThresholdState N := ⟨(i : ℕ) + 1, by omega⟩
  have hup : ∀ j : ThresholdState N, (i = upIndex N j) ↔ j = im := by
    intro j
    simp only [Fin.ext_iff, upIndex, im]
    omega
  have hdn : ∀ j : ThresholdState N, (i = downIndex N j) ↔ j = ip := by
    intro j
    simp only [Fin.ext_iff, downIndex, ip]
    omega
  have hs1 :
      (∑ j : ThresholdState N,
        ((signalMatrix γ * blockQ x pA pB (thresholdVal N j)) *ᵥ
          sliceVec (stateDist N x pA pB γ k) j) τ *
        (if i = upIndex N j then 1 else 0)) =
      ((signalMatrix γ * blockQ x pA pB (thresholdVal N im)) *ᵥ
        sliceVec (stateDist N x pA pB γ k) im) τ := by
    refine (Finset.sum_eq_single im
      (fun j _ hne ↦ by
        have hnot : ¬ (i = upIndex N j) := by rw [hup]; exact hne
        simp [hnot])
      (fun h ↦ absurd (Finset.mem_univ im) h)).trans ?_
    simp [hup]
  have hs2 :
      (∑ j : ThresholdState N,
        ((signalMatrix γ * blockP x pA pB (thresholdVal N j)) *ᵥ
          sliceVec (stateDist N x pA pB γ k) j) τ *
        (if i = downIndex N j then 1 else 0)) =
      ((signalMatrix γ * blockP x pA pB (thresholdVal N ip)) *ᵥ
        sliceVec (stateDist N x pA pB γ k) ip) τ := by
    refine (Finset.sum_eq_single ip
      (fun j _ hne ↦ by
        have hnot : ¬ (i = downIndex N j) := by rw [hdn]; exact hne
        simp [hnot])
      (fun h ↦ absurd (Finset.mem_univ ip) h)).trans ?_
    simp [hdn]
  have hval_im : thresholdVal N im = thresholdVal N i - 1 := by
    simp only [thresholdVal_def, im]; omega
  have hval_ip : thresholdVal N ip = thresholdVal N i + 1 := by
    simp only [thresholdVal_def, ip]; omega
  rw [hs1, hs2, hval_im, hval_ip]

/-- Lower-boundary $2 \times 2$ block recurrence at $i = -N$
(index `0` in `Fin (2 * N + 1)`), for $N \ge 1$. -/
theorem sliceVec_stateDist_succ_zero {N : ℕ} (hN : 1 ≤ N) (x pA pB γ : ℝ) (k : ℕ) :
    sliceVec (stateDist N x pA pB γ (k + 1)) ⟨0, by omega⟩ =
      (signalMatrix γ * blockP x pA pB (-(N : ℤ))) *ᵥ
        sliceVec (stateDist N x pA pB γ k) ⟨0, by omega⟩ +
      (signalMatrix γ * blockP x pA pB (-(N : ℤ) + 1)) *ᵥ
        sliceVec (stateDist N x pA pB γ k) ⟨1, by omega⟩ := by
  ext τ
  simp only [sliceVec_apply, stateDist_succ, Pi.add_apply]
  rw [step_sum_formula hN]
  let i0 : ThresholdState N := ⟨0, by omega⟩
  let i1 : ThresholdState N := ⟨1, by omega⟩
  have hup : ∀ j : ThresholdState N, ¬ (i0 = upIndex N j) := by
    intro j h
    have hval := congrArg Fin.val h
    simp only [i0, upIndex] at hval
    omega
  have hdn : ∀ j : ThresholdState N, (i0 = downIndex N j) ↔ j = i0 ∨ j = i1 := by
    intro j
    simp only [Fin.ext_iff, i0, i1, downIndex]
    omega
  have hs1 :
      (∑ j : ThresholdState N,
        ((signalMatrix γ * blockQ x pA pB (thresholdVal N j)) *ᵥ
          sliceVec (stateDist N x pA pB γ k) j) τ *
        (if i0 = upIndex N j then 1 else 0)) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [hup j]
  have hs2 :
      (∑ j : ThresholdState N,
        ((signalMatrix γ * blockP x pA pB (thresholdVal N j)) *ᵥ
          sliceVec (stateDist N x pA pB γ k) j) τ *
        (if i0 = downIndex N j then 1 else 0)) =
      ((signalMatrix γ * blockP x pA pB (thresholdVal N i0)) *ᵥ
        sliceVec (stateDist N x pA pB γ k) i0) τ +
      ((signalMatrix γ * blockP x pA pB (thresholdVal N i1)) *ᵥ
        sliceVec (stateDist N x pA pB γ k) i1) τ := by
    have hne : i0 ≠ i1 := by simp [Fin.ext_iff, i0, i1]
    rw [Finset.sum_eq_add i0 i1 hne
      (fun j _ hj ↦ by
        have hnot : ¬ (i0 = downIndex N j) := by rw [hdn]; exact not_or.mpr ⟨hj.1, hj.2⟩
        simp [hnot])
      (fun h ↦ absurd (Finset.mem_univ _) h)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [hdn]
  have hval0 : thresholdVal N i0 = -(N : ℤ) := by simp [thresholdVal_def, i0]
  have hval1 : thresholdVal N i1 = -(N : ℤ) + 1 := by simp [thresholdVal_def, i1]; omega
  rw [hs1, hs2, zero_add, hval0, hval1]

/-- Upper-boundary $2 \times 2$ block recurrence at $i = N$
(index `2 * N` in `Fin (2 * N + 1)`), for $N \ge 1$. -/
theorem sliceVec_stateDist_succ_last {N : ℕ} (hN : 1 ≤ N) (x pA pB γ : ℝ) (k : ℕ) :
    sliceVec (stateDist N x pA pB γ (k + 1)) ⟨2 * N, by omega⟩ =
      (signalMatrix γ * blockQ x pA pB ((N : ℤ) - 1)) *ᵥ
        sliceVec (stateDist N x pA pB γ k) ⟨2 * N - 1, by omega⟩ +
      (signalMatrix γ * blockQ x pA pB (N : ℤ)) *ᵥ
        sliceVec (stateDist N x pA pB γ k) ⟨2 * N, by omega⟩ := by
  ext τ
  simp only [sliceVec_apply, stateDist_succ, Pi.add_apply]
  rw [step_sum_formula hN]
  let iN1 : ThresholdState N := ⟨2 * N - 1, by omega⟩
  let iN : ThresholdState N := ⟨2 * N, by omega⟩
  have hdn : ∀ j : ThresholdState N, ¬ (iN = downIndex N j) := by
    intro j h
    have hval := congrArg Fin.val h
    simp only [iN, downIndex] at hval
    omega
  have hup : ∀ j : ThresholdState N, (iN = upIndex N j) ↔ j = iN1 ∨ j = iN := by
    intro j
    simp only [Fin.ext_iff, iN, iN1, upIndex]
    omega
  have hs2 :
      (∑ j : ThresholdState N,
        ((signalMatrix γ * blockP x pA pB (thresholdVal N j)) *ᵥ
          sliceVec (stateDist N x pA pB γ k) j) τ *
        (if iN = downIndex N j then 1 else 0)) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [hdn j]
  have hs1 :
      (∑ j : ThresholdState N,
        ((signalMatrix γ * blockQ x pA pB (thresholdVal N j)) *ᵥ
          sliceVec (stateDist N x pA pB γ k) j) τ *
        (if iN = upIndex N j then 1 else 0)) =
      ((signalMatrix γ * blockQ x pA pB (thresholdVal N iN1)) *ᵥ
        sliceVec (stateDist N x pA pB γ k) iN1) τ +
      ((signalMatrix γ * blockQ x pA pB (thresholdVal N iN)) *ᵥ
        sliceVec (stateDist N x pA pB γ k) iN) τ := by
    have hne : iN1 ≠ iN := by simp [Fin.ext_iff, iN1, iN]; omega
    rw [Finset.sum_eq_add iN1 iN hne
      (fun j _ hj ↦ by
        have hnot : ¬ (iN = upIndex N j) := by rw [hup]; exact not_or.mpr ⟨hj.1, hj.2⟩
        simp [hnot])
      (fun h ↦ absurd (Finset.mem_univ _) h)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [hup]
  have hvalN1 : thresholdVal N iN1 = (N : ℤ) - 1 := by simp [thresholdVal_def, iN1]; omega
  have hvalN : thresholdVal N iN = (N : ℤ) := by simp [thresholdVal_def, iN]; omega
  rw [hs1, hs2, add_zero, hvalN1, hvalN]

end Papers.arxiv_2603_05559
