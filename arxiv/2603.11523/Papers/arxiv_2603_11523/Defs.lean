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

public import PaperLib.InformationTheory.DifferentialPrivacy.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.PEquiv
public import TauCeti.Probability.Distributions.Categorical.Basic
public import TauCeti.Probability.Distributions.Multinomial.Moments
public import TauCeti.Probability.Distributions.Multinomial.Sampling
public import TauCeti.Probability.Moments.Variance

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Linear-Estimator Variances for LDP Estimation (`arXiv:2603.11523v2`)

This module formalizes Sections 2.1–2.3 of Mingen Pan, *"Strict Optimality of Frequency and
Distribution Estimation Under Local Differential Privacy"* (`arXiv:2603.11523v2`), on canonical
`PaperLib` (`InformationTheory.IsDiscreteMarkovKernel`, `InformationTheory.IsPureDP`,
`ProbabilityTheory.IsProbDist`) and `TauCeti` (`categoricalMeasure`, `sampleMeasure`,
`variance_weighted_coordinate_sum`) carriers:

- `IsLDPMechanism` (`Definition 2.1`, `usenix.tex:124`), `perturbMatrix`, `kernelOfMatrix`,
  `IsUnbiasedRecon`: $\varepsilon$-pure LDP mechanisms on $\mathrm{Fin}\,d \to \mathrm{Fin}\,m$,
  column-stochastic perturbation matrices $P$, and unbiased left-inverse reconstruction matrices
  $Q P = I_d$.
- `empiricalFreq`, `clientResponseMeasure`, `distResponseMeasure`, `responseFreq`,
  `linearEstimator` (`Definition 2.2`, `usenix.tex:174`): dataset empirical frequency $\mathbf{f}$,
  product response laws across $n$ clients, response frequency vector $\mathbf{f}_O$, and linear
  estimator $\mathrm{LN}(P, Q)$.
- `freqL1Loss`, `freqL2Loss`, `distL1Loss`, `distL2Loss`, `worstFreqL1Loss`, `worstFreqL2Loss`,
  `worstDistL1Loss`, `worstDistL2Loss`: coordinate-sum $L_1$/$L_2$ risks and worst-case losses.
- `linearEstimator_unbiased_freq` (`Theorem 2.1`, `usenix.tex:180`), `var_linearEstimator_freq`
  (`thm:var_for_any_P`), and `expectation_and_var_linearEstimator_dist` (`thm:var_theta`).

## Source correspondence
- `usenix.tex` lines 118–221 and 859–888 (`arXiv:2603.11523v2`).
-/

public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Convexity TauCeti.Probability

namespace Papers.arxiv_2603_11523

section MechanismsAndLosses

variable {d m n : ℕ}

/-- Definition 2.1 (`usenix.tex:124`): An $\varepsilon$-pure local differentially private
mechanism from `[d]` (`Fin d`) to `[m]` (`Fin m`): a discrete Markov kernel `M` satisfying
`IsPureDP (fun _ _ ↦ True) M ε`. -/
def IsLDPMechanism (M : Fin d → Fin m → ℝ) (ε : ℝ) : Prop :=
  IsDiscreteMarkovKernel M ∧ IsPureDP (fun _ _ : Fin d ↦ True) M ε

/-- Unfolding formula for `IsLDPMechanism`. -/
lemma isLDPMechanism_def (M : Fin d → Fin m → ℝ) (ε : ℝ) :
    IsLDPMechanism M ε =
      (IsDiscreteMarkovKernel M ∧ IsPureDP (fun _ _ : Fin d ↦ True) M ε) := by rfl

/-- Characterization of `IsLDPMechanism` in terms of row-stochasticity and pointwise ratios. -/
@[simp, grind =]
lemma isLDPMechanism_iff {M : Fin d → Fin m → ℝ} {ε : ℝ} :
    IsLDPMechanism M ε ↔
      IsDiscreteMarkovKernel M ∧ ∀ x x' : Fin d, ∀ o : Fin m, M x o ≤ Real.exp ε * M x' o := by
  rw [isLDPMechanism_def, isPureDP_iff_pointwise]
  simp only [forall_true_left]

/-- Perturbation matrix $P \in \mathbb{R}^{m \times d}$ of a discrete kernel $M$ on
$\mathrm{Fin}\,d \to \mathrm{Fin}\,m$, with entries $P_{o, x} = M(x, o)$. -/
def perturbMatrix (M : Fin d → Fin m → ℝ) : Matrix (Fin m) (Fin d) ℝ :=
  Matrix.of fun o x ↦ M x o

/-- Pointwise evaluation of `perturbMatrix`. -/
@[simp, grind =]
lemma perturbMatrix_apply (M : Fin d → Fin m → ℝ) (o : Fin m) (x : Fin d) :
    perturbMatrix M o x = M x o := by rfl

/-- Column $x$ of `perturbMatrix M` sums to $1$ whenever $M$ is a discrete Markov kernel. -/
lemma sum_perturbMatrix_col {M : Fin d → Fin m → ℝ} (hM : IsDiscreteMarkovKernel M) (x : Fin d) :
    ∑ o : Fin m, perturbMatrix M o x = 1 := by
  simpa [perturbMatrix_apply] using hM.sum_eq_one x

/-- Entries of `perturbMatrix M` are nonnegative whenever $M$ is a discrete Markov kernel. -/
lemma perturbMatrix_nonneg {M : Fin d → Fin m → ℝ} (hM : IsDiscreteMarkovKernel M) (o : Fin m)
    (x : Fin d) : 0 ≤ perturbMatrix M o x := by
  simpa [perturbMatrix_apply] using hM.nonneg x o

/-- Converting a perturbation matrix $P$ back to a discrete Markov kernel $M(x, o) = P_{o, x}$. -/
def kernelOfMatrix (P : Matrix (Fin m) (Fin d) ℝ) : Fin d → Fin m → ℝ :=
  fun x o ↦ P o x

/-- Pointwise evaluation of `kernelOfMatrix`. -/
@[simp, grind =]
lemma kernelOfMatrix_apply (P : Matrix (Fin m) (Fin d) ℝ) (x : Fin d) (o : Fin m) :
    kernelOfMatrix P x o = P o x := by rfl

/-- Round-trip `perturbMatrix (kernelOfMatrix P) = P`. -/
@[simp]
lemma perturbMatrix_kernelOfMatrix (P : Matrix (Fin m) (Fin d) ℝ) :
    perturbMatrix (kernelOfMatrix P) = P := by
  ext o x; simp [perturbMatrix_apply, kernelOfMatrix_apply]

/-- Round-trip `kernelOfMatrix (perturbMatrix M) = M`. -/
@[simp]
lemma kernelOfMatrix_perturbMatrix (M : Fin d → Fin m → ℝ) :
    kernelOfMatrix (perturbMatrix M) = M := by
  ext x o; simp [kernelOfMatrix_apply, perturbMatrix_apply]

/-- A matrix $Q \in \mathbb{R}^{d \times m}$ is an unbiased reconstruction matrix for perturbation
matrix $P \in \mathbb{R}^{m \times d}$ when $Q P = I_d$. -/
def IsUnbiasedRecon (P : Matrix (Fin m) (Fin d) ℝ) (Q : Matrix (Fin d) (Fin m) ℝ) : Prop :=
  Q * P = 1

/-- Unfolding formula for `IsUnbiasedRecon`. -/
lemma isUnbiasedRecon_def (P : Matrix (Fin m) (Fin d) ℝ) (Q : Matrix (Fin d) (Fin m) ℝ) :
    IsUnbiasedRecon P Q = (Q * P = 1) := by rfl

/-- Characterization of `IsUnbiasedRecon`. -/
@[simp, grind =]
lemma isUnbiasedRecon_iff {P : Matrix (Fin m) (Fin d) ℝ} {Q : Matrix (Fin d) (Fin m) ℝ} :
    IsUnbiasedRecon P Q ↔ Q * P = 1 := by rw [isUnbiasedRecon_def]

/-- All-ones matrix $J \in \mathbb{R}^{a \times b}$. -/
def allOnesMat (a b : ℕ) : Matrix (Fin a) (Fin b) ℝ :=
  Matrix.of fun _ _ ↦ 1

/-- Entrywise evaluation of `allOnesMat`. -/
@[simp, grind =]
lemma allOnesMat_apply (a b : ℕ) (i : Fin a) (j : Fin b) : allOnesMat a b i j = 1 := by rfl

/-- All-ones vector $\mathbf{1} \in \mathbb{R}^a$. -/
def allOnesVec (a : ℕ) : Fin a → ℝ := fun _ ↦ 1

/-- Entrywise evaluation of `allOnesVec`. -/
@[simp, grind =]
lemma allOnesVec_apply (a : ℕ) (i : Fin a) : allOnesVec a i = 1 := by rfl

/-- Empirical frequency $f(x) = \frac{1}{n} \sum_{i \in [n]} \mathbf{1}(X^{(i)} = x)$ of a dataset
$X : \mathrm{Fin}\,n \to \mathrm{Fin}\,d$ with $n \ge 1$. -/
noncomputable def empiricalFreq (X : Fin n → Fin d) (x : Fin d) : ℝ :=
  ((Finset.univ.filter fun i : Fin n ↦ X i = x).card : ℝ) / (n : ℝ)

/-- Pointwise evaluation of `empiricalFreq`. -/
lemma empiricalFreq_apply (X : Fin n → Fin d) (x : Fin d) :
    empiricalFreq X x = ((Finset.univ.filter fun i : Fin n ↦ X i = x).card : ℝ) / (n : ℝ) := by
  rfl

/-- Empirical frequencies are nonnegative. -/
lemma empiricalFreq_nonneg (X : Fin n → Fin d) (x : Fin d) : 0 ≤ empiricalFreq X x := by
  rw [empiricalFreq_apply]; positivity

/-- Empirical frequencies sum to $1$ whenever $1 \le n$. -/
lemma sum_empiricalFreq (X : Fin n → Fin d) (hn : 1 ≤ n) :
    ∑ x : Fin d, empiricalFreq X x = 1 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  simp only [empiricalFreq_apply, ← Finset.sum_div]
  rw [← Nat.cast_sum]
  have hpart :
      ∑ x : Fin d, (Finset.univ.filter fun i : Fin n ↦ X i = x).card = n := by
    have hcard := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin d)))
      (f := X) (fun i _ ↦ Finset.mem_univ (X i))
    simpa [Finset.card_fin] using hcard.symm
  rw [hpart, div_self hn_pos.ne']

/-- Empirical frequency satisfies `IsProbDist` whenever $1 \le n$. -/
lemma isProbDist_empiricalFreq (X : Fin n → Fin d) (hn : 1 ≤ n) :
    IsProbDist (empiricalFreq X) :=
  ⟨empiricalFreq_nonneg X, sum_empiricalFreq X hn⟩

/-- Empirical frequency distribution packaged as a standard simplex element when $1 \le n$. -/
noncomputable def empiricalSimplex (X : Fin n → Fin d) (hn : 1 ≤ n) :
    StdSimplex NNReal (Fin d) where
  weights := Finsupp.equivFunOnFinite.symm fun x ↦ Real.toNNReal (empiricalFreq X x)
  nonneg := fun _ ↦ bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    apply NNReal.coe_injective
    simp only [NNReal.coe_sum, NNReal.coe_one, Finsupp.coe_equivFunOnFinite_symm]
    calc
      ∑ x : Fin d, (Real.toNNReal (empiricalFreq X x) : ℝ) = ∑ x : Fin d, empiricalFreq X x := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        exact Real.coe_toNNReal _ (empiricalFreq_nonneg X x)
      _ = 1 := sum_empiricalFreq X hn

/-- Simplex weights of `empiricalSimplex`. -/
@[simp, grind =]
lemma empiricalSimplex_weights (X : Fin n → Fin d) (hn : 1 ≤ n) (x : Fin d) :
    ((empiricalSimplex X hn).weights x : ℝ) = empiricalFreq X x := by
  change (Real.toNNReal (empiricalFreq X x) : ℝ) = empiricalFreq X x
  exact Real.coe_toNNReal _ (empiricalFreq_nonneg X x)

/-- Product probability measure of the $n$ independent perturbed client responses
$O^{(i)} \sim M(X^{(i)})$ on $\mathrm{Fin}\,n \to \mathrm{Fin}\,m$. -/
noncomputable def clientResponseMeasure {M : Fin d → Fin m → ℝ}
    (hM : IsDiscreteMarkovKernel M) (X : Fin n → Fin d) : Measure (Fin n → Fin m) :=
  Measure.pi fun i ↦ hM.toMeasure (X i)

/-- Unfolding formula for `clientResponseMeasure`. -/
lemma clientResponseMeasure_def {M : Fin d → Fin m → ℝ} (hM : IsDiscreteMarkovKernel M)
    (X : Fin n → Fin d) :
    clientResponseMeasure hM X = Measure.pi fun i ↦ hM.toMeasure (X i) := by rfl

/-- `clientResponseMeasure` is a probability measure. -/
scoped instance isProbabilityMeasure_clientResponseMeasure {M : Fin d → Fin m → ℝ}
    (hM : IsDiscreteMarkovKernel M) (X : Fin n → Fin d) :
    IsProbabilityMeasure (clientResponseMeasure hM X) := by
  rw [clientResponseMeasure_def]; infer_instance

/-- Pushforward distribution $P \theta$ on $\mathrm{Fin}\,m$ packaged as a simplex vector. -/
noncomputable def pushSimplex {M : Fin d → Fin m → ℝ} (hM : IsDiscreteMarkovKernel M)
    (θ : StdSimplex NNReal (Fin d)) : StdSimplex NNReal (Fin m) where
  weights := Finsupp.equivFunOnFinite.symm fun o ↦
    Real.toNNReal (∑ x : Fin d, M x o * (θ.weights x : ℝ))
  nonneg := fun _ ↦ bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    apply NNReal.coe_injective
    simp only [NNReal.coe_sum, NNReal.coe_one, Finsupp.coe_equivFunOnFinite_symm]
    calc
      ∑ o : Fin m, (Real.toNNReal (∑ x : Fin d, M x o * (θ.weights x : ℝ)) : ℝ)
          = ∑ o : Fin m, ∑ x : Fin d, M x o * (θ.weights x : ℝ) := by
        refine Finset.sum_congr rfl fun o _ ↦ ?_
        exact Real.coe_toNNReal _
          (Finset.sum_nonneg fun x _ ↦ mul_nonneg (hM.nonneg x o) (θ.weights x).coe_nonneg)
      _ = ∑ x : Fin d, ∑ o : Fin m, M x o * (θ.weights x : ℝ) := Finset.sum_comm
      _ = ∑ x : Fin d, (∑ o : Fin m, M x o) * (θ.weights x : ℝ) :=
        Finset.sum_congr rfl fun x _ ↦ (Finset.sum_mul _ _ _).symm
      _ = ∑ x : Fin d, (θ.weights x : ℝ) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [hM.sum_eq_one x, one_mul]
      _ = 1 := by exact_mod_cast θ.total_of_fintype

/-- Coordinate weights of `pushSimplex` equal $P \theta$. -/
@[simp, grind =]
lemma pushSimplex_weights {M : Fin d → Fin m → ℝ} (hM : IsDiscreteMarkovKernel M)
    (θ : StdSimplex NNReal (Fin d)) (o : Fin m) :
    ((pushSimplex hM θ).weights o : ℝ) = ∑ x : Fin d, perturbMatrix M o x * (θ.weights x : ℝ) := by
  change (Real.toNNReal (∑ x : Fin d, M x o * (θ.weights x : ℝ)) : ℝ) = _
  rw [Real.coe_toNNReal _
    (Finset.sum_nonneg fun x _ ↦ mul_nonneg (hM.nonneg x o) (θ.weights x).coe_nonneg)]
  rfl

/-- Vector equality for `pushSimplex` weights. -/
lemma pushSimplex_weights_eq_mulVec {M : Fin d → Fin m → ℝ} (hM : IsDiscreteMarkovKernel M)
    (θ : StdSimplex NNReal (Fin d)) (o : Fin m) :
    ((pushSimplex hM θ).weights o : ℝ) =
      Matrix.mulVec (perturbMatrix M) (fun x ↦ (θ.weights x : ℝ)) o := by
  rw [pushSimplex_weights, Matrix.mulVec_apply_eq_sum]

/-- Product probability measure of $n$ i.i.d. perturbed client responses when raw data are drawn
i.i.d. from categorical distribution $\mathcal{C}(\theta)$. -/
noncomputable def distResponseMeasure {M : Fin d → Fin m → ℝ}
    (hM : IsDiscreteMarkovKernel M) (θ : StdSimplex NNReal (Fin d)) (n : ℕ) :
    Measure (Fin n → Fin m) :=
  sampleMeasure (categoricalMeasure (pushSimplex hM θ)) n

/-- Unfolding formula for `distResponseMeasure`. -/
lemma distResponseMeasure_def {M : Fin d → Fin m → ℝ} (hM : IsDiscreteMarkovKernel M)
    (θ : StdSimplex NNReal (Fin d)) (n : ℕ) :
    distResponseMeasure hM θ n = sampleMeasure (categoricalMeasure (pushSimplex hM θ)) n := by rfl

/-- `distResponseMeasure` is a probability measure. -/
scoped instance isProbabilityMeasure_distResponseMeasure {M : Fin d → Fin m → ℝ}
    (hM : IsDiscreteMarkovKernel M) (θ : StdSimplex NNReal (Fin d)) (n : ℕ) :
    IsProbabilityMeasure (distResponseMeasure hM θ n) := by
  rw [distResponseMeasure_def]; infer_instance

/-- Response frequency vector $\mathbf{f}_O(o) = \frac{1}{n} \sum_{i=1}^n \mathbf{1}(O^{(i)} = o)$.
-/
noncomputable def responseFreq (O : Fin n → Fin m) (o : Fin m) : ℝ :=
  ((Finset.univ.filter fun i : Fin n ↦ O i = o).card : ℝ) / (n : ℝ)

/-- Pointwise evaluation of `responseFreq`. -/
lemma responseFreq_apply (O : Fin n → Fin m) (o : Fin m) :
    responseFreq O o = ((Finset.univ.filter fun i : Fin n ↦ O i = o).card : ℝ) / (n : ℝ) := by rfl

/-- `responseFreq` written as a normalized sum of coordinate indicators. -/
lemma responseFreq_eq_sum_indicator (O : Fin n → Fin m) (o : Fin m) :
    responseFreq O o = (1 / (n : ℝ)) * ∑ i : Fin n, (if O i = o then (1 : ℝ) else 0) := by
  rw [responseFreq_apply, Finset.sum_boole, div_eq_inv_mul, one_div]

/-- Definition 2.2 (`usenix.tex:174`): Linear estimator
$\mathrm{LN}(P, Q)(\mathbf{O}) = Q \mathbf{f}_O$. -/
noncomputable def linearEstimator (Q : Matrix (Fin d) (Fin m) ℝ) (O : Fin n → Fin m) :
    Fin d → ℝ :=
  Matrix.mulVec Q (responseFreq O)

/-- Unfolding formula for `linearEstimator`. -/
lemma linearEstimator_def (Q : Matrix (Fin d) (Fin m) ℝ) (O : Fin n → Fin m) :
    linearEstimator Q O = Matrix.mulVec Q (responseFreq O) := by rfl

/-- Pointwise evaluation of `linearEstimator`. -/
@[simp, grind =]
lemma linearEstimator_apply (Q : Matrix (Fin d) (Fin m) ℝ) (O : Fin n → Fin m) (x : Fin d) :
    linearEstimator Q O x = ∑ o : Fin m, Q x o * responseFreq O o := by
  rw [linearEstimator_def, Matrix.mulVec_apply_eq_sum]

/-- Average $L_1$ loss of estimator $\hat{f}$ at true dataset $X$ under mechanism $M$. -/
noncomputable def freqL1Loss {M : Fin d → Fin m → ℝ} (hM : IsDiscreteMarkovKernel M)
    (est : (Fin n → Fin m) → Fin d → ℝ) (X : Fin n → Fin d) : ℝ :=
  ∫ O, ∑ x : Fin d, |est O x - empiricalFreq X x| ∂clientResponseMeasure hM X

/-- Unfolding formula for `freqL1Loss`. -/
lemma freqL1Loss_def {M : Fin d → Fin m → ℝ} (hM : IsDiscreteMarkovKernel M)
    (est : (Fin n → Fin m) → Fin d → ℝ) (X : Fin n → Fin d) :
    freqL1Loss hM est X =
      ∫ O, ∑ x : Fin d, |est O x - empiricalFreq X x| ∂clientResponseMeasure hM X := by rfl

/-- Average $L_2$ loss of estimator $\hat{f}$ at true dataset $X$ under mechanism $M$. -/
noncomputable def freqL2Loss {M : Fin d → Fin m → ℝ} (hM : IsDiscreteMarkovKernel M)
    (est : (Fin n → Fin m) → Fin d → ℝ) (X : Fin n → Fin d) : ℝ :=
  ∫ O, ∑ x : Fin d, (est O x - empiricalFreq X x) ^ 2 ∂clientResponseMeasure hM X

/-- Unfolding formula for `freqL2Loss`. -/
lemma freqL2Loss_def {M : Fin d → Fin m → ℝ} (hM : IsDiscreteMarkovKernel M)
    (est : (Fin n → Fin m) → Fin d → ℝ) (X : Fin n → Fin d) :
    freqL2Loss hM est X =
      ∫ O, ∑ x : Fin d, (est O x - empiricalFreq X x) ^ 2 ∂clientResponseMeasure hM X := by rfl

/-- Average $L_1$ loss of distribution estimator $\hat{\theta}$ at categorical distribution
$\theta$ under mechanism $M$. -/
noncomputable def distL1Loss {M : Fin d → Fin m → ℝ} (hM : IsDiscreteMarkovKernel M)
    (est : (Fin n → Fin m) → Fin d → ℝ) (θ : StdSimplex NNReal (Fin d)) : ℝ :=
  ∫ O, ∑ x : Fin d, |est O x - (θ.weights x : ℝ)| ∂distResponseMeasure hM θ n

/-- Unfolding formula for `distL1Loss`. -/
lemma distL1Loss_def {M : Fin d → Fin m → ℝ} (hM : IsDiscreteMarkovKernel M)
    (est : (Fin n → Fin m) → Fin d → ℝ) (θ : StdSimplex NNReal (Fin d)) :
    distL1Loss hM est θ =
      ∫ O, ∑ x : Fin d, |est O x - (θ.weights x : ℝ)| ∂distResponseMeasure hM θ n := by rfl

/-- Average $L_2$ loss of distribution estimator $\hat{\theta}$ at categorical distribution
$\theta$ under mechanism $M$. -/
noncomputable def distL2Loss {M : Fin d → Fin m → ℝ} (hM : IsDiscreteMarkovKernel M)
    (est : (Fin n → Fin m) → Fin d → ℝ) (θ : StdSimplex NNReal (Fin d)) : ℝ :=
  ∫ O, ∑ x : Fin d, (est O x - (θ.weights x : ℝ)) ^ 2 ∂distResponseMeasure hM θ n

/-- Unfolding formula for `distL2Loss`. -/
lemma distL2Loss_def {M : Fin d → Fin m → ℝ} (hM : IsDiscreteMarkovKernel M)
    (est : (Fin n → Fin m) → Fin d → ℝ) (θ : StdSimplex NNReal (Fin d)) :
    distL2Loss hM est θ =
      ∫ O, ∑ x : Fin d, (est O x - (θ.weights x : ℝ)) ^ 2 ∂distResponseMeasure hM θ n := by rfl

/-- Worst-case frequency $L_1$ loss $\mathcal{L}_1(\hat{f}, n) = \sup_X L_1(\hat{f}, \mathbf{f}(X),
n)$. -/
noncomputable def worstFreqL1Loss {M : Fin d → Fin m → ℝ} (hM : IsDiscreteMarkovKernel M)
    (est : (Fin n → Fin m) → Fin d → ℝ) : ℝ :=
  sSup (Set.range fun X : Fin n → Fin d ↦ freqL1Loss hM est X)

/-- Unfolding formula for `worstFreqL1Loss`. -/
lemma worstFreqL1Loss_def {M : Fin d → Fin m → ℝ} (hM : IsDiscreteMarkovKernel M)
    (est : (Fin n → Fin m) → Fin d → ℝ) :
    worstFreqL1Loss hM est = sSup (Set.range fun X : Fin n → Fin d ↦ freqL1Loss hM est X) := by rfl

/-- Worst-case frequency $L_2$ loss $\mathcal{L}_2(\hat{f}, n) = \sup_X L_2(\hat{f}, \mathbf{f}(X),
n)$. -/
noncomputable def worstFreqL2Loss {M : Fin d → Fin m → ℝ} (hM : IsDiscreteMarkovKernel M)
    (est : (Fin n → Fin m) → Fin d → ℝ) : ℝ :=
  sSup (Set.range fun X : Fin n → Fin d ↦ freqL2Loss hM est X)

/-- Unfolding formula for `worstFreqL2Loss`. -/
lemma worstFreqL2Loss_def {M : Fin d → Fin m → ℝ} (hM : IsDiscreteMarkovKernel M)
    (est : (Fin n → Fin m) → Fin d → ℝ) :
    worstFreqL2Loss hM est = sSup (Set.range fun X : Fin n → Fin d ↦ freqL2Loss hM est X) := by rfl

/-- Worst-case distribution $L_1$ loss $\mathcal{L}_1(\hat{\theta}, n) = \sup_\theta
L_1(\hat{\theta}, \theta, n)$. -/
noncomputable def worstDistL1Loss {M : Fin d → Fin m → ℝ} (hM : IsDiscreteMarkovKernel M)
    (est : (Fin n → Fin m) → Fin d → ℝ) : ℝ :=
  sSup (Set.range fun θ : StdSimplex NNReal (Fin d) ↦ distL1Loss hM est θ)

/-- Unfolding formula for `worstDistL1Loss`. -/
lemma worstDistL1Loss_def {M : Fin d → Fin m → ℝ} (hM : IsDiscreteMarkovKernel M)
    (est : (Fin n → Fin m) → Fin d → ℝ) :
    worstDistL1Loss hM est =
      sSup (Set.range fun θ : StdSimplex NNReal (Fin d) ↦ distL1Loss hM est θ) := by rfl

/-- Worst-case distribution $L_2$ loss $\mathcal{L}_2(\hat{\theta}, n) = \sup_\theta
L_2(\hat{\theta}, \theta, n)$. -/
noncomputable def worstDistL2Loss {M : Fin d → Fin m → ℝ} (hM : IsDiscreteMarkovKernel M)
    (est : (Fin n → Fin m) → Fin d → ℝ) : ℝ :=
  sSup (Set.range fun θ : StdSimplex NNReal (Fin d) ↦ distL2Loss hM est θ)

/-- Unfolding formula for `worstDistL2Loss`. -/
lemma worstDistL2Loss_def {M : Fin d → Fin m → ℝ} (hM : IsDiscreteMarkovKernel M)
    (est : (Fin n → Fin m) → Fin d → ℝ) :
    worstDistL2Loss hM est =
      sSup (Set.range fun θ : StdSimplex NNReal (Fin d) ↦ distL2Loss hM est θ) := by rfl

/-- Boundedness of `freqL1Loss` over all finite datasets $X : \mathrm{Fin}\,n \to \mathrm{Fin}\,d$.
-/
lemma bddAbove_range_freqL1Loss {M : Fin d → Fin m → ℝ} (hM : IsDiscreteMarkovKernel M)
    (est : (Fin n → Fin m) → Fin d → ℝ) :
    BddAbove (Set.range fun X : Fin n → Fin d ↦ freqL1Loss hM est X) :=
  (Set.Finite.bddAbove (Set.finite_range _))

/-- Boundedness of `freqL2Loss` over all finite datasets $X : \mathrm{Fin}\,n \to \mathrm{Fin}\,d$.
-/
lemma bddAbove_range_freqL2Loss {M : Fin d → Fin m → ℝ} (hM : IsDiscreteMarkovKernel M)
    (est : (Fin n → Fin m) → Fin d → ℝ) :
    BddAbove (Set.range fun X : Fin n → Fin d ↦ freqL2Loss hM est X) :=
  (Set.Finite.bddAbove (Set.finite_range _))

/-- An unbiased frequency estimator has `freqL2Loss` equal to the sum of coordinate variances. -/
lemma freqL2Loss_eq_sum_var {M : Fin d → Fin m → ℝ} (hM : IsDiscreteMarkovKernel M)
    {est : (Fin n → Fin m) → Fin d → ℝ}
    (hunb : ∀ X x, ∫ O, est O x ∂clientResponseMeasure hM X = empiricalFreq X x)
    (X : Fin n → Fin d) :
    freqL2Loss hM est X = ∑ x : Fin d, Var[fun O ↦ est O x; clientResponseMeasure hM X] := by
  have hfin : ∀ x ∈ (Finset.univ : Finset (Fin d)),
      Integrable (fun O ↦ (est O x - empiricalFreq X x) ^ 2)
        (clientResponseMeasure hM X) := fun _ _ ↦ Integrable.of_finite
  rw [freqL2Loss, MeasureTheory.integral_finsetSum Finset.univ hfin]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [variance_eq_integral (measurable_of_finite _).aemeasurable, hunb X x]

/-- An unbiased distribution estimator has `distL2Loss` equal to the sum of coordinate variances.
-/
lemma distL2Loss_eq_sum_var {M : Fin d → Fin m → ℝ} (hM : IsDiscreteMarkovKernel M)
    {est : (Fin n → Fin m) → Fin d → ℝ}
    (hunb : ∀ θ x, ∫ O, est O x ∂distResponseMeasure hM θ n = (θ.weights x : ℝ))
    (θ : StdSimplex NNReal (Fin d)) :
    distL2Loss hM est θ = ∑ x : Fin d, Var[fun O ↦ est O x; distResponseMeasure hM θ n] := by
  have hfin : ∀ x ∈ (Finset.univ : Finset (Fin d)),
      Integrable (fun O ↦ (est O x - (θ.weights x : ℝ)) ^ 2)
        (distResponseMeasure hM θ n) := fun _ _ ↦ Integrable.of_finite
  rw [distL2Loss, MeasureTheory.integral_finsetSum Finset.univ hfin]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [variance_eq_integral (measurable_of_finite _).aemeasurable, hunb θ x]

/-- Hadamard (entrywise) square $(Q \circ Q)$ of a matrix $Q$. -/
def hadamardSq (Q : Matrix (Fin d) (Fin m) ℝ) : Matrix (Fin d) (Fin m) ℝ :=
  Matrix.of fun i j ↦ (Q i j) ^ 2

/-- Entrywise evaluation of `hadamardSq`. -/
@[simp, grind =]
lemma hadamardSq_apply (Q : Matrix (Fin d) (Fin m) ℝ) (i : Fin d) (j : Fin m) :
    hadamardSq Q i j = (Q i j) ^ 2 := by rfl

end MechanismsAndLosses

section LinearEstimatorExpectationAndVariance

variable {d m n : ℕ}

/-- Rewrite `∑ o, a o * responseFreq O o` as `(1 / n) * ∑ i, a (O i)`. -/
private lemma sum_weighted_responseFreq {m n : ℕ} (a : Fin m → ℝ) (O : Fin n → Fin m) :
    ∑ o : Fin m, a o * responseFreq O o = (1 / (n : ℝ)) * ∑ i : Fin n, a (O i) := by
  calc
    ∑ o : Fin m, a o * responseFreq O o
        = ∑ o : Fin m, a o * ((1 / (n : ℝ)) * ∑ i : Fin n, if O i = o then (1 : ℝ) else 0) := by
      simp_rw [responseFreq_eq_sum_indicator]
    _ = ∑ o : Fin m, ∑ i : Fin n, (1 / (n : ℝ)) * (if O i = o then a o else (0 : ℝ)) := by
      refine Finset.sum_congr rfl fun o _ ↦ ?_
      rw [mul_left_comm, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hOi : O i = o <;> simp [hOi]
    _ = ∑ i : Fin n, ∑ o : Fin m, (1 / (n : ℝ)) * (if O i = o then a o else (0 : ℝ)) :=
      Finset.sum_comm
    _ = ∑ i : Fin n, (1 / (n : ℝ)) * a (O i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.mul_sum]
      simp
    _ = (1 / (n : ℝ)) * ∑ i : Fin n, a (O i) := (Finset.mul_sum _ _ _).symm

/-- Swap `∑ o, a o * ∑ x', P o x' * v x'` to `∑ x', (∑ o, a o * P o x') * v x'`. -/
private lemma sum_mul_sum_swap {m d : ℕ} (a : Fin m → ℝ) (P : Matrix (Fin m) (Fin d) ℝ)
    (v : Fin d → ℝ) :
    ∑ o : Fin m, a o * ∑ x' : Fin d, P o x' * v x' =
      ∑ x' : Fin d, (∑ o : Fin m, a o * P o x') * v x' := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun o _ ↦ by ring

/-- Coordinate expectation under `clientResponseMeasure`: for any weight vector $a : \mathrm{Fin}\,m
\to \mathbb{R}$, $\mathbb{E}[\sum_o a_o f_O(o)] = \frac{1}{n} \sum_{i=1}^n \sum_o a_o M(X^{(i)}, o)$
$= \sum_x \sum_o a_o P_{o, x} f(x)$. -/
private lemma integral_clientResponseMeasure_weighted_freq {M : Fin d → Fin m → ℝ}
    (hM : IsDiscreteMarkovKernel M) (X : Fin n → Fin d) (a : Fin m → ℝ) :
    ∫ O, (∑ o : Fin m, a o * responseFreq O o) ∂clientResponseMeasure hM X =
      ∑ o : Fin m, a o * ∑ x : Fin d, perturbMatrix M o x * empiricalFreq X x := by
  have hcoord : ∀ i : Fin n,
      ∫ O, a (O i) ∂clientResponseMeasure hM X = ∑ o : Fin m, a o * M (X i) o := fun i ↦ by
    have hcomp :
        ∫ O, a (O i) ∂clientResponseMeasure hM X = ∫ o, a o ∂hM.toMeasure (X i) := by
      rw [clientResponseMeasure_def]
      exact integral_comp_eval (measurable_of_finite a).aestronglyMeasurable
    rw [hcomp]
    calc
      ∫ o, a o ∂hM.toMeasure (X i) = ∑ o : Fin m, (hM.toMeasure (X i)).real {o} • a o :=
        integral_fintype (f := a) Integrable.of_finite
      _ = ∑ o : Fin m, a o * M (X i) o := by
        refine Finset.sum_congr rfl fun o _ ↦ ?_
        rw [hM.measureReal_toMeasure_singleton (X i) o, smul_eq_mul, mul_comm]
  simp_rw [sum_weighted_responseFreq]
  rw [integral_const_mul,
    MeasureTheory.integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  simp_rw [hcoord]
  calc
    (1 / (n : ℝ)) * ∑ i : Fin n, ∑ o : Fin m, a o * M (X i) o
        = (1 / (n : ℝ)) * ∑ o : Fin m, a o * ∑ i : Fin n, M (X i) o := by
      congr 1; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun o _ ↦ ?_
      rw [Finset.mul_sum]
    _ = ∑ o : Fin m, a o * ((1 / (n : ℝ)) * ∑ i : Fin n, M (X i) o) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun o _ ↦ by ring
    _ = ∑ o : Fin m, a o * ∑ x : Fin d, perturbMatrix M o x * empiricalFreq X x := by
      refine Finset.sum_congr rfl fun o _ ↦ ?_
      congr 1
      have hfib : ∑ i : Fin n, M (X i) o =
          ∑ x : Fin d, ∑ i ∈ Finset.univ.filter (fun j : Fin n ↦ X j = x), M (X i) o :=
        (Finset.sum_fiberwise Finset.univ X (fun i ↦ M (X i) o)).symm
      rw [hfib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hconst : ∑ i ∈ Finset.univ.filter (fun j : Fin n ↦ X j = x), M (X i) o =
          ((Finset.univ.filter (fun j : Fin n ↦ X j = x)).card : ℝ) * M x o := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [(Finset.mem_filter.mp hi).2]
      rw [hconst, perturbMatrix_apply, empiricalFreq_apply]
      ring

/-- Theorem 2.1 (`usenix.tex:180`): The linear estimator $\mathrm{LN}(P, Q)$ with $Q P = I_d$ is
an unbiased frequency estimator for every dataset $X : \mathrm{Fin}\,n \to \mathrm{Fin}\,d$ with
$n \ge 1$. -/
theorem linearEstimator_unbiased_freq {M : Fin d → Fin m → ℝ}
    (hM : IsDiscreteMarkovKernel M) {Q : Matrix (Fin d) (Fin m) ℝ}
    (hQ : IsUnbiasedRecon (perturbMatrix M) Q) (X : Fin n → Fin d) (_ : 1 ≤ n) (x : Fin d) :
    ∫ O, linearEstimator Q O x ∂clientResponseMeasure hM X = empiricalFreq X x := by
  simp only [linearEstimator_apply]
  rw [integral_clientResponseMeasure_weighted_freq hM X (Q x)]
  have hQP : ∀ x' : Fin d, ∑ o : Fin m, Q x o * perturbMatrix M o x' = (if x = x' then 1 else 0) :=
    fun x' ↦ by
      have h := congr_fun (congr_fun hQ x) x'
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
  calc
    ∑ o : Fin m, Q x o * ∑ x' : Fin d, perturbMatrix M o x' * empiricalFreq X x'
        = ∑ x' : Fin d, (∑ o : Fin m, Q x o * perturbMatrix M o x') * empiricalFreq X x' :=
      sum_mul_sum_swap (Q x) (perturbMatrix M) (empiricalFreq X)
    _ = ∑ x' : Fin d, (if x = x' then 1 else 0) * empiricalFreq X x' := by
      refine Finset.sum_congr rfl fun x' _ ↦ by rw [hQP x']
    _ = empiricalFreq X x := by simp

/-- Helper: single-client variance of $a(O_i)$ under Markov kernel $M(X^{(i)})$ equals
$\sum_o a_o^2 M(X^{(i)}, o) - (\sum_o a_o M(X^{(i)}, o))^2$. -/
private lemma variance_single_client_weighted {M : Fin d → Fin m → ℝ}
    (hM : IsDiscreteMarkovKernel M) (x₀ : Fin d) (a : Fin m → ℝ) :
    Var[fun o : Fin m ↦ a o; hM.toMeasure x₀] =
      ∑ o : Fin m, (a o) ^ 2 * M x₀ o - (∑ o : Fin m, a o * M x₀ o) ^ 2 := by
  have hmem : MemLp a 2 (hM.toMeasure x₀) := MemLp.of_discrete
  rw [variance_eq_sub hmem]
  have h1 : ∫ o : Fin m, a o ∂hM.toMeasure x₀ = ∑ o : Fin m, a o * M x₀ o := by
    calc
      ∫ o, a o ∂hM.toMeasure x₀ = ∑ o : Fin m, (hM.toMeasure x₀).real {o} • a o :=
        integral_fintype (f := a) Integrable.of_finite
      _ = ∑ o : Fin m, a o * M x₀ o := by
        refine Finset.sum_congr rfl fun o _ ↦ ?_
        rw [hM.measureReal_toMeasure_singleton x₀ o, smul_eq_mul, mul_comm]
  have h2 : ∫ o : Fin m, (a o) ^ 2 ∂hM.toMeasure x₀ = ∑ o : Fin m, (a o) ^ 2 * M x₀ o := by
    calc
      ∫ o, (a o) ^ 2 ∂hM.toMeasure x₀ =
          ∑ o : Fin m, (hM.toMeasure x₀).real {o} • (a o) ^ 2 :=
        integral_fintype (f := fun o ↦ (a o) ^ 2) Integrable.of_finite
      _ = ∑ o : Fin m, (a o) ^ 2 * M x₀ o := by
        refine Finset.sum_congr rfl fun o _ ↦ ?_
        rw [hM.measureReal_toMeasure_singleton x₀ o, smul_eq_mul, mul_comm]
  simpa only [Pi.pow_apply] using congrArg₂ (· - · ^ 2) h2 h1

/-- Theorem (`thm:var_for_any_P`, `usenix.tex:189`): For any dataset $X : \mathrm{Fin}\,n \to
\mathrm{Fin}\,d$ ($n \ge 1$) and unbiased linear estimator $\hat{f} = \mathrm{LN}(P, Q)$ ($QP = I$),
the coordinate variance is $\mathrm{Var}(\hat{f}(x)) = \frac{1}{n} [((Q \circ Q) P \mathbf{f})_x
- f(x)]$. -/
theorem var_linearEstimator_freq {M : Fin d → Fin m → ℝ}
    (hM : IsDiscreteMarkovKernel M) {Q : Matrix (Fin d) (Fin m) ℝ}
    (hQ : IsUnbiasedRecon (perturbMatrix M) Q) (X : Fin n → Fin d) (hn : 1 ≤ n) (x : Fin d) :
    Var[fun O ↦ linearEstimator Q O x; clientResponseMeasure hM X] =
      (Matrix.mulVec (hadamardSq Q * perturbMatrix M) (empiricalFreq X) x -
        empiricalFreq X x) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  let μ := clientResponseMeasure hM X
  let a : Fin m → ℝ := Q x
  have hrew : (fun O : Fin n → Fin m ↦ linearEstimator Q O x) =
      fun O ↦ ∑ i : Fin n, ((n : ℝ)⁻¹ * a (O i)) := by
    ext O
    rw [linearEstimator_apply, sum_weighted_responseFreq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [one_div]
  have hindep : Pairwise fun i j : Fin n ↦
      IndepFun (fun O : Fin n → Fin m ↦ a (O i)) (fun O ↦ a (O j)) μ := by
    have hpi : iIndepFun (fun i (O : Fin n → Fin m) ↦ O i) μ :=
      iIndepFun_pi (μ := fun i ↦ hM.toMeasure (X i)) (fun _ ↦ aemeasurable_id)
    intro i j hij
    exact (hpi.indepFun hij).comp (measurable_of_finite a) (measurable_of_finite a)
  rw [hrew, variance_weighted_coordinate_sum (fun _ : Fin n ↦ (n : ℝ)⁻¹)
    (fun _ ↦ MemLp.of_discrete) hindep]
  have hvar_i : ∀ i : Fin n,
      Var[fun O : Fin n → Fin m ↦ a (O i); μ] =
        ∑ o : Fin m, (a o) ^ 2 * M (X i) o - (∑ o : Fin m, a o * M (X i) o) ^ 2 := fun i ↦ by
    have hmp : MeasurePreserving (Function.eval i) μ (hM.toMeasure (X i)) :=
      measurePreserving_eval (fun j ↦ hM.toMeasure (X j)) i
    have hev : Var[fun O : Fin n → Fin m ↦ a (O i); μ] =
        Var[fun o : Fin m ↦ a o; hM.toMeasure (X i)] :=
      hmp.variance_fun_comp (measurable_of_finite a).aemeasurable
    rw [hev, variance_single_client_weighted hM (X i) a]
  have hQP_diag : ∀ x' : Fin d, ∑ o : Fin m, a o * M x' o = if x = x' then 1 else 0 :=
    fun x' ↦ by
      have h := congr_fun (congr_fun hQ x) x'
      simpa [a, Matrix.mul_apply, Matrix.one_apply, perturbMatrix_apply] using h
  have hsq_sum : ∑ i : Fin n, (∑ o : Fin m, a o * M (X i) o) ^ 2 = (n : ℝ) * empiricalFreq X x := by
    have hterm : ∀ i : Fin n, (∑ o : Fin m, a o * M (X i) o) ^ 2 =
        if X i = x then (1 : ℝ) else 0 := fun i ↦ by
      rw [hQP_diag (X i)]
      by_cases hx : X i = x
      · simp [hx]
      · simp [hx, Ne.symm hx]
    simp_rw [hterm, Finset.sum_boole, empiricalFreq_apply]
    rw [mul_div_cancel₀ _ hn_pos.ne']
  have hlin_sum : ∑ i : Fin n, ∑ o : Fin m, (a o) ^ 2 * M (X i) o =
      (n : ℝ) * Matrix.mulVec (hadamardSq Q * perturbMatrix M) (empiricalFreq X) x := by
    have hfib : ∑ i : Fin n, ∑ o : Fin m, (a o) ^ 2 * M (X i) o =
        ∑ x' : Fin d, ∑ i ∈ Finset.univ.filter (fun j : Fin n ↦ X j = x'),
          ∑ o : Fin m, (a o) ^ 2 * M (X i) o :=
      (Finset.sum_fiberwise Finset.univ X _).symm
    rw [hfib]
    have hinner : ∀ x' : Fin d,
        ∑ i ∈ Finset.univ.filter (fun j : Fin n ↦ X j = x'),
          ∑ o : Fin m, (a o) ^ 2 * M (X i) o =
          (n : ℝ) * empiricalFreq X x' * ∑ o : Fin m, (a o) ^ 2 * M x' o := by
      intro x'
      have hconst : ∑ i ∈ Finset.univ.filter (fun j : Fin n ↦ X j = x'),
          ∑ o : Fin m, (a o) ^ 2 * M (X i) o =
          ((Finset.univ.filter (fun j : Fin n ↦ X j = x')).card : ℝ) *
            ∑ o : Fin m, (a o) ^ 2 * M x' o := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [(Finset.mem_filter.mp hi).2]
      rw [hconst, empiricalFreq_apply, mul_div_cancel₀ _ hn_pos.ne']
    simp_rw [hinner]
    rw [Matrix.mulVec_apply_eq_sum]
    simp only [Matrix.mul_apply, hadamardSq_apply, perturbMatrix_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    simp only [a]; ring
  calc
    ∑ i : Fin n, ((n : ℝ)⁻¹) ^ 2 * Var[fun O ↦ a (O i); μ]
        = ((n : ℝ)⁻¹) ^ 2 * ∑ i : Fin n,
            (∑ o : Fin m, (a o) ^ 2 * M (X i) o - (∑ o : Fin m, a o * M (X i) o) ^ 2) := by
      rw [← Finset.mul_sum]
      refine congrArg (((n : ℝ)⁻¹) ^ 2 * ·) (Finset.sum_congr rfl fun i _ ↦ hvar_i i)
    _ = ((n : ℝ)⁻¹) ^ 2 *
          ((n : ℝ) * Matrix.mulVec (hadamardSq Q * perturbMatrix M) (empiricalFreq X) x -
            (n : ℝ) * empiricalFreq X x) := by
      rw [Finset.sum_sub_distrib, hlin_sum, hsq_sum]
    _ = (Matrix.mulVec (hadamardSq Q * perturbMatrix M) (empiricalFreq X) x -
          empiricalFreq X x) / (n : ℝ) := by
      field_simp [hn_pos.ne']

/-- Coordinate variance of a weighted sum over `sampleMeasure` $\nu^{\otimes n}$ reduces to a
single coordinate expectation and variance when variables are i.i.d. -/
private lemma integral_and_var_responseFreq_dist {M : Fin d → Fin m → ℝ}
    (hM : IsDiscreteMarkovKernel M) (θ : StdSimplex NNReal (Fin d)) (hn : 1 ≤ n)
    (a : Fin m → ℝ) :
    (∫ O, ∑ o : Fin m, a o * responseFreq O o ∂distResponseMeasure hM θ n =
        ∑ o : Fin m, a o * ((pushSimplex hM θ).weights o : ℝ)) ∧
      Var[fun O ↦ ∑ o : Fin m, a o * responseFreq O o; distResponseMeasure hM θ n] =
        (∑ o : Fin m, (a o) ^ 2 * ((pushSimplex hM θ).weights o : ℝ) -
          (∑ o : Fin m, a o * ((pushSimplex hM θ).weights o : ℝ)) ^ 2) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  let ν : Measure (Fin m) := categoricalMeasure (pushSimplex hM θ)
  let μ : Measure (Fin n → Fin m) := distResponseMeasure hM θ n
  have hμ_eq : μ = Measure.pi fun _ : Fin n ↦ ν := by
    rw [show μ = distResponseMeasure hM θ n by rfl, distResponseMeasure_def, sampleMeasure_def]
  have hsingle : ∀ i : Fin n, ∫ O, a (O i) ∂μ =
      ∑ o : Fin m, a o * ((pushSimplex hM θ).weights o : ℝ) := fun i ↦ by
    have hcomp : ∫ O, a (O i) ∂μ = ∫ o, a o ∂ν := by
      rw [hμ_eq]
      exact integral_comp_eval (measurable_of_finite a).aestronglyMeasurable
    rw [hcomp, integral_categoricalMeasure]
    refine Finset.sum_congr rfl fun o _ ↦ by rw [smul_eq_mul, mul_comm]
  have hsingle_sq : ∀ i : Fin n, ∫ O, (a (O i)) ^ 2 ∂μ =
      ∑ o : Fin m, (a o) ^ 2 * ((pushSimplex hM θ).weights o : ℝ) := fun i ↦ by
    have hcomp : ∫ O, (a (O i)) ^ 2 ∂μ = ∫ o, (a o) ^ 2 ∂ν := by
      rw [hμ_eq]
      exact integral_comp_eval (μ := fun _ : Fin n ↦ ν) (i := i)
        (f := fun o : Fin m ↦ (a o) ^ 2)
        (measurable_of_finite (fun o : Fin m ↦ (a o) ^ 2)).aestronglyMeasurable
    rw [hcomp, integral_categoricalMeasure]
    refine Finset.sum_congr rfl fun o _ ↦ by rw [smul_eq_mul, mul_comm]
  have hrew : (fun O : Fin n → Fin m ↦ ∑ o : Fin m, a o * responseFreq O o) =
      fun O ↦ ∑ i : Fin n, ((n : ℝ)⁻¹ * a (O i)) := by
    ext O
    rw [sum_weighted_responseFreq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [one_div]
  refine ⟨?_, ?_⟩
  · simp_rw [hrew]
    rw [MeasureTheory.integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
    simp_rw [integral_const_mul]
    rw [Finset.sum_congr rfl fun i _ ↦ by rw [hsingle i]]
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  · have hindep : Pairwise fun i j : Fin n ↦
        IndepFun (fun O : Fin n → Fin m ↦ a (O i)) (fun O ↦ a (O j)) μ := by
      have hpi : iIndepFun (fun i (O : Fin n → Fin m) ↦ O i) μ := by
        rw [hμ_eq]
        exact iIndepFun_pi (μ := fun _ : Fin n ↦ ν) (fun _ ↦ aemeasurable_id)
      intro i j hij
      exact (hpi.indepFun hij).comp (measurable_of_finite a) (measurable_of_finite a)
    rw [hrew, variance_weighted_coordinate_sum (fun _ : Fin n ↦ (n : ℝ)⁻¹)
      (fun _ ↦ MemLp.of_discrete) hindep]
    have hvar_i : ∀ i : Fin n, Var[fun O : Fin n → Fin m ↦ a (O i); μ] =
        ∑ o : Fin m, (a o) ^ 2 * ((pushSimplex hM θ).weights o : ℝ) -
          (∑ o : Fin m, a o * ((pushSimplex hM θ).weights o : ℝ)) ^ 2 := fun i ↦ by
      rw [variance_eq_sub (MemLp.of_discrete)]
      simpa only [Pi.pow_apply] using congrArg₂ (· - · ^ 2) (hsingle_sq i) (hsingle i)
    simp_rw [hvar_i, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']

/-- Theorem (`thm:var_theta`, `usenix.tex:212`): For i.i.d. draws from $\mathcal{C}(\theta)$ and
any unbiased linear estimator $\hat{\theta} = \mathrm{LN}(P, Q)$ ($QP = I$), we have
$\mathbb{E}[\hat{\theta}] = \theta$ and $\mathrm{Var}(\hat{\theta}(x)) =
\frac{1}{n} [((Q \circ Q) P \theta)_x - \theta_x^2]$. -/
theorem expectation_and_var_linearEstimator_dist {M : Fin d → Fin m → ℝ}
    (hM : IsDiscreteMarkovKernel M) {Q : Matrix (Fin d) (Fin m) ℝ}
    (hQ : IsUnbiasedRecon (perturbMatrix M) Q) (θ : StdSimplex NNReal (Fin d))
    (hn : 1 ≤ n) (x : Fin d) :
    (∫ O, linearEstimator Q O x ∂distResponseMeasure hM θ n = (θ.weights x : ℝ)) ∧
      Var[fun O ↦ linearEstimator Q O x; distResponseMeasure hM θ n] =
        (Matrix.mulVec (hadamardSq Q * perturbMatrix M) (fun x' ↦ (θ.weights x' : ℝ)) x -
          ((θ.weights x : ℝ)) ^ 2) / (n : ℝ) := by
  obtain ⟨hexp, hvar⟩ := integral_and_var_responseFreq_dist hM θ hn (Q x)
  have hQP_theta : ∑ o : Fin m, Q x o * ((pushSimplex hM θ).weights o : ℝ) = (θ.weights x : ℝ) := by
    have hQP : ∀ x' : Fin d, ∑ o : Fin m, Q x o * perturbMatrix M o x' = if x = x' then 1 else 0 :=
      fun x' ↦ by
        have h := congr_fun (congr_fun hQ x) x'
        simpa [Matrix.mul_apply, Matrix.one_apply] using h
    calc
      ∑ o : Fin m, Q x o * ((pushSimplex hM θ).weights o : ℝ)
          = ∑ o : Fin m, Q x o * ∑ x' : Fin d, perturbMatrix M o x' * (θ.weights x' : ℝ) := by
        refine Finset.sum_congr rfl fun o _ ↦ by rw [pushSimplex_weights]
      _ = ∑ x' : Fin d, (∑ o : Fin m, Q x o * perturbMatrix M o x') * (θ.weights x' : ℝ) :=
        sum_mul_sum_swap (Q x) (perturbMatrix M) (fun x' ↦ (θ.weights x' : ℝ))
      _ = ∑ x' : Fin d, (if x = x' then 1 else 0) * (θ.weights x' : ℝ) := by
        refine Finset.sum_congr rfl fun x' _ ↦ by rw [hQP x']
      _ = (θ.weights x : ℝ) := by simp
  have hsq_theta :
      ∑ o : Fin m, (Q x o) ^ 2 * ((pushSimplex hM θ).weights o : ℝ) =
        Matrix.mulVec (hadamardSq Q * perturbMatrix M) (fun x' ↦ (θ.weights x' : ℝ)) x := by
    rw [Matrix.mulVec_apply_eq_sum]
    simp only [Matrix.mul_apply, hadamardSq_apply]
    simp_rw [pushSimplex_weights]
    exact sum_mul_sum_swap (fun o ↦ (Q x o) ^ 2) (perturbMatrix M) (fun x' ↦ (θ.weights x' : ℝ))
  refine ⟨?_, ?_⟩
  · simpa only [linearEstimator_apply] using hexp.trans hQP_theta
  · simpa only [linearEstimator_apply, hQP_theta, hsq_theta] using hvar

end LinearEstimatorExpectationAndVariance

end Papers.arxiv_2603_11523

