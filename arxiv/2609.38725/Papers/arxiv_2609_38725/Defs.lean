module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adeel Mahmood, "Joint Source-Channel Coding
   of Gaussian Sources over Block Erasure Channels: Nonasymptotic Bounds and Channel-Uniform
   Normal Approximations", arXiv:2609.38725 (v2), https://arxiv.org/abs/2609.38725v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.ChannelCoding.Basic
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Probability.Distributions.PoissonBinomialCond
public import PaperLib.Probability.Ergodic.ExtendedSubadditive
public import PaperLib.Probability.GaussianTail.InverseTail
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Distributions.Uniform
public import TauCeti.Analysis.SpecialFunctions.IncompleteBeta.Basic
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.Quantile
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.PoissonBinomial.Basic

/-!
# Channel, Source, and Spherical-Cap Carriers for GMS–BLEC Coding

Foundational probability laws, information densities, rate-distortion quantities, and spherical-cap
functions for `arXiv:2609.38725v2` under standard Lean axioms:

1. **Extended-real logarithms and information densities**: `erealNegLog`, `jointInfoDensity`,
   and `auxInfoDensity` via `ENNReal.log`, `MeasureTheory.erealLog`, and Radon–Nikodym
   derivatives with the conventions $\log 0 = -\infty$ and $-\log 0 = +\infty$.
2. **Nonstationary block erasure channels (BLEC) and Poisson–binomial erasure counts**:
   `BlockSymbol`, `ErasureSymbol`, `blecChannel`, `blecBlockChannel`, `blecBlockKernel`,
   `blecUniformInput`, `blecMarginalOutput`, `blecSingleMarginal`, `unerasedPositions`,
   `unerasedCount`, `IsDecoderConsistent`, `erasureCountPMF`, `stationaryErasureCountPMF`,
   `blecMean`, `blecVariance`, and `combinedStdDev`.
3. **Gaussian memoryless sources, rate-distortion, and spherical-cap quantities**:
   `gaussianSourceMeasure`, `normalizedSourceEnergy`, `sourceEnergyPDF`,
   `gaussianRateDistortion`, `gaussianRateDispersion`, `gaussianOptimalTestChannel`,
   `distortionBall`, `sphericalCapArea`, `sphericalReproductionMeasure`, `sphericalCapProb`, and
   `maximalSourceCap`.

## Main declarations

- `Papers.arxiv_2609_38725.jointInfoDensity`, `Papers.arxiv_2609_38725.auxInfoDensity`
- `Papers.arxiv_2609_38725.blecChannel`, `Papers.arxiv_2609_38725.blecBlockChannel`,
  `Papers.arxiv_2609_38725.erasureCountPMF`, `Papers.arxiv_2609_38725.blecMean`,
  `Papers.arxiv_2609_38725.blecVariance`, `Papers.arxiv_2609_38725.combinedStdDev`
- `Papers.arxiv_2609_38725.gaussianSourceMeasure`, `Papers.arxiv_2609_38725.sourceEnergyPDF`,
  `Papers.arxiv_2609_38725.gaussianRateDistortion`, `Papers.arxiv_2609_38725.sphericalCapArea`,
  `Papers.arxiv_2609_38725.sphericalReproductionMeasure`,
  `Papers.arxiv_2609_38725.sphericalCapProb`, `Papers.arxiv_2609_38725.maximalSourceCap`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.38725v2`):
- Section II, Preliminaries (`\label{pyi}`, Table `\label{tab:parameters}`), and
- Section IV maximal source cap.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2609_38725

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

/-! ### 1. Extended-real logarithms and information densities -/

/-- Extended-real negative natural logarithm on `ℝ` with the convention $-\log x = +\infty$ (`⊤`)
for `x ≤ 0` and `(-Real.log x : EReal)` for `x > 0`. -/
def erealNegLog (x : ℝ) : EReal :=
  -MeasureTheory.erealLog x

lemma erealNegLog_def (x : ℝ) :
    erealNegLog x = -MeasureTheory.erealLog x :=
  rfl

@[simp]
theorem erealNegLog_of_nonpos {x : ℝ} (hx : x ≤ 0) : erealNegLog x = ⊤ := by
  simp [erealNegLog, MeasureTheory.erealLog_of_nonpos hx]

@[simp]
theorem erealNegLog_of_pos {x : ℝ} (hx : 0 < x) : erealNegLog x = (-Real.log x : EReal) := by
  simp [erealNegLog, MeasureTheory.erealLog_of_pos hx]

/-- Joint information density $\imath_{P_{X, Y}}(x, y) = \log \frac{d P_{X, Y}}{d(P_X \times P_Y)}$
evaluated via the Radon–Nikodym derivative of `PXY` against the product of its marginals. -/
def jointInfoDensity {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (PXY : Measure (α × β)) (xy : α × β) : EReal :=
  ENNReal.log (PXY.rnDeriv ((PXY.map Prod.fst).prod (PXY.map Prod.snd)) xy)

lemma jointInfoDensity_def {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (PXY : Measure (α × β)) (xy : α × β) :
    jointInfoDensity PXY xy =
      ENNReal.log (PXY.rnDeriv ((PXY.map Prod.fst).prod (PXY.map Prod.snd)) xy) :=
  rfl

/-- Auxiliary-output information density
$\imath_{P_{Y \mid X}, P_{\overline{Y}}}(x, y) = \log \frac{d P_{Y \mid X = x}}{d P_{\overline{Y}}}$
for a Markov kernel `W` and reference output measure `PYbar`. -/
def auxInfoDensity {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (W : Kernel α β) (PYbar : Measure β) (x : α) (y : β) : EReal :=
  ENNReal.log ((W x).rnDeriv PYbar y)

lemma auxInfoDensity_def {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (W : Kernel α β) (PYbar : Measure β) (x : α) (y : β) :
    auxInfoDensity W PYbar x y = ENNReal.log ((W x).rnDeriv PYbar y) :=
  rfl

/-! ### 2. Block erasure channel (BLEC) and Poisson–binomial erasure counts -/

/-- Binary block input alphabet $\mathcal{X} = \{0, 1\}^m$ of block size `m`. -/
abbrev BlockSymbol (m : ℕ) : Type := Fin m → Bool

/-- Block erasure channel output alphabet $\mathcal{Y} = \mathcal{X} \cup \{e\}$, where
`ErasureSymbol.erasure` denotes the erasure symbol $e$ and `ErasureSymbol.block x` denotes an
unerased block $x \in \{0, 1\}^m$. -/
inductive ErasureSymbol (m : ℕ) : Type
  | erasure : ErasureSymbol m
  | block (x : BlockSymbol m) : ErasureSymbol m
  deriving DecidableEq

/-- Equivalence between `ErasureSymbol m` and `Option (BlockSymbol m)`. -/
def erasureSymbolEquivOption (m : ℕ) : ErasureSymbol m ≃ Option (BlockSymbol m) where
  toFun
    | .erasure => none
    | .block x => some x
  invFun
    | none => .erasure
    | some x => .block x
  left_inv y := by cases y <;> rfl
  right_inv y := by cases y <;> rfl

/-- Finite type instance on `ErasureSymbol m` of cardinality `2^m + 1`. -/
instance instFintypeErasureSymbol (m : ℕ) : Fintype (ErasureSymbol m) :=
  Fintype.ofEquiv (Option (BlockSymbol m)) (erasureSymbolEquivOption m).symm

/-- Discrete measurable space structure on `ErasureSymbol m`. -/
instance instMeasurableSpaceErasureSymbol (m : ℕ) : MeasurableSpace (ErasureSymbol m) := ⊤

/-- Discrete measurability witness on `ErasureSymbol m`. -/
instance instDiscreteMeasurableSpaceErasureSymbol (m : ℕ) :
    DiscreteMeasurableSpace (ErasureSymbol m) :=
  ⟨fun _ ↦ trivial⟩

theorem card_blockSymbol (m : ℕ) : Fintype.card (BlockSymbol m) = 2 ^ m := by
  simp [BlockSymbol]

@[simp]
theorem card_erasureSymbol (m : ℕ) : Fintype.card (ErasureSymbol m) = 2 ^ m + 1 := by
  rw [Fintype.card_congr (erasureSymbolEquivOption m)]
  simp [BlockSymbol, add_comm]

/-- Single-use block erasure channel $\mathrm{BLEC}(2^m, p)$ with block size `m` and erasure
probability `p` (clamped to `[0, 1]` outside the unit interval): input `x` transitions to
`ErasureSymbol.block x` with probability `1 - p` and to `ErasureSymbol.erasure` with probability
`p`. -/
def blecChannel (m : ℕ) (p : ℝ) : DiscreteChannel (BlockSymbol m) (ErasureSymbol m) :=
  fun x ↦
    ⟨fun y ↦
        match y with
        | .erasure => ENNReal.ofReal (max 0 (min 1 p))
        | .block z => if z = x then ENNReal.ofReal (1 - max 0 (min 1 p)) else 0,
      by
        have hq : max 0 (min 1 p) ∈ Icc (0 : ℝ) 1 :=
          ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 p)⟩
        have hsum :
            (∑ y : ErasureSymbol m,
                match y with
                | .erasure => ENNReal.ofReal (max 0 (min 1 p))
                | .block z => if z = x then ENNReal.ofReal (1 - max 0 (min 1 p)) else 0) = 1 := by
          rw [← (erasureSymbolEquivOption m).symm.sum_comp, Fintype.sum_option]
          dsimp [erasureSymbolEquivOption]
          rw [Finset.sum_ite_eq' Finset.univ x]
          simp only [Finset.mem_univ, ↓reduceIte, ← ENNReal.ofReal_add hq.1 (sub_nonneg.mpr hq.2)]
          norm_num
        exact hsum ▸ hasSum_fintype _⟩

@[simp]
theorem blecChannel_apply_erasure {m : ℕ} {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (x : BlockSymbol m) :
    blecChannel m p x .erasure = ENNReal.ofReal p := by
  change ENNReal.ofReal (max 0 (min 1 p)) = ENNReal.ofReal p
  rw [min_eq_right hp.2, max_eq_right hp.1]

@[simp]
theorem blecChannel_apply_block_self {m : ℕ} {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (x : BlockSymbol m) :
    blecChannel m p x (.block x) = ENNReal.ofReal (1 - p) := by
  change (if x = x then ENNReal.ofReal (1 - max 0 (min 1 p)) else 0) = ENNReal.ofReal (1 - p)
  simp [min_eq_right hp.2, max_eq_right hp.1]

@[simp]
theorem blecChannel_apply_block_of_ne {m : ℕ} (p : ℝ) {x z : BlockSymbol m} (h : z ≠ x) :
    blecChannel m p x (.block z) = 0 := by
  change (if z = x then ENNReal.ofReal (1 - max 0 (min 1 p)) else 0) = 0
  simp [h]

/-- Nonstationary memoryless `n`-block erasure channel
$P_{Y^n \mid X^n} = \bigotimes_{i=1}^n \mathrm{BLEC}(2^m, p_i)$. -/
def blecBlockChannel (m n : ℕ) (p : Fin n → ℝ) :
    DiscreteChannel (Fin n → BlockSymbol m) (Fin n → ErasureSymbol m) :=
  fun x ↦ PMF.pi fun i ↦ blecChannel m (p i) (x i)

lemma blecBlockChannel_def (m n : ℕ) (p : Fin n → ℝ) (x : Fin n → BlockSymbol m) :
    blecBlockChannel m n p x = PMF.pi fun i ↦ blecChannel m (p i) (x i) :=
  rfl

@[simp]
theorem blecBlockChannel_apply (m n : ℕ) (p : Fin n → ℝ)
    (x : Fin n → BlockSymbol m) (y : Fin n → ErasureSymbol m) :
    blecBlockChannel m n p x y = ∏ i : Fin n, blecChannel m (p i) (x i) (y i) := by
  rw [blecBlockChannel_def, PMF.pi_apply]

/-- Markov kernel representation of the nonstationary `n`-block erasure channel. -/
def blecBlockKernel (m n : ℕ) (p : Fin n → ℝ) :
    Kernel (Fin n → BlockSymbol m) (Fin n → ErasureSymbol m) :=
  discreteChannelToKernel (blecBlockChannel m n p)

lemma blecBlockKernel_def (m n : ℕ) (p : Fin n → ℝ) :
    blecBlockKernel m n p = discreteChannelToKernel (blecBlockChannel m n p) :=
  rfl

/-- `blecBlockKernel` is a Markov kernel for every block size, blocklength, and erasure profile. -/
instance instIsMarkovKernelBlecBlockKernel (m n : ℕ) (p : Fin n → ℝ) :
    IsMarkovKernel (blecBlockKernel m n p) := by
  rw [blecBlockKernel_def]
  infer_instance

/-- Uniform channel input distribution $P_{X^n} = \mathrm{Unif}(\mathcal{X}^n)$. -/
def blecUniformInput (m n : ℕ) : PMF (Fin n → BlockSymbol m) :=
  PMF.uniformFintype (Fin n → BlockSymbol m)

lemma blecUniformInput_def (m n : ℕ) :
    blecUniformInput m n = PMF.uniformFintype (Fin n → BlockSymbol m) :=
  rfl

@[simp]
theorem blecUniformInput_apply (m n : ℕ) (x : Fin n → BlockSymbol m) :
    blecUniformInput m n x = ((2 : ℝ≥0∞) ^ (m * n))⁻¹ := by
  rw [blecUniformInput_def, PMF.uniformFintype_apply]
  simp [BlockSymbol, ← pow_mul]

/-- Marginal output distribution $P_{Y^n}$ on $\mathcal{Y}^n$ induced by `blecUniformInput` and
`blecBlockChannel`. -/
def blecMarginalOutput (m n : ℕ) (p : Fin n → ℝ) : PMF (Fin n → ErasureSymbol m) :=
  channelOutputPMF (blecUniformInput m n) (blecBlockChannel m n p)

lemma blecMarginalOutput_def (m n : ℕ) (p : Fin n → ℝ) :
    blecMarginalOutput m n p =
      channelOutputPMF (blecUniformInput m n) (blecBlockChannel m n p) :=
  rfl

/-- Single-coordinate marginal output distribution $P_{Y_i}$ of $\mathrm{BLEC}(2^m, p_i)$ under a
uniform input on $\{0, 1\}^m$: mass `p_i` at `ErasureSymbol.erasure` and `(1 - p_i) / 2^m` at each
`ErasureSymbol.block z`. -/
def blecSingleMarginal (m : ℕ) (p : ℝ) : PMF (ErasureSymbol m) :=
  channelOutputPMF (PMF.uniformFintype (BlockSymbol m)) (blecChannel m p)

lemma blecSingleMarginal_def (m : ℕ) (p : ℝ) :
    blecSingleMarginal m p =
      channelOutputPMF (PMF.uniformFintype (BlockSymbol m)) (blecChannel m p) :=
  rfl

@[simp]
theorem blecSingleMarginal_apply_erasure {m : ℕ} {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    blecSingleMarginal m p .erasure = ENNReal.ofReal p := by
  rw [blecSingleMarginal_def, channelOutputPMF_apply_fintype]
  have hcard : ((2 : ℝ≥0∞) ^ m) ≠ 0 := pow_ne_zero m (by norm_num)
  have htop : ((2 : ℝ≥0∞) ^ m) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  simp [PMF.uniformFintype_apply, BlockSymbol, hp, ← mul_assoc, ENNReal.mul_inv_cancel hcard htop]

@[simp]
theorem blecSingleMarginal_apply_block {m : ℕ} {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    (z : BlockSymbol m) :
    blecSingleMarginal m p (.block z) = ENNReal.ofReal ((1 - p) / (2 ^ m : ℝ)) := by
  rw [blecSingleMarginal_def, channelOutputPMF_apply_fintype]
  have hsum :
      (∑ x : BlockSymbol m,
          PMF.uniformFintype (BlockSymbol m) x * blecChannel m p x (.block z)) =
        ((2 : ℝ≥0∞) ^ m)⁻¹ * ENNReal.ofReal (1 - p) := by
    rw [Fintype.sum_eq_single z]
    · simp [PMF.uniformFintype_apply, BlockSymbol, hp]
    · intro x hx
      simp [blecChannel_apply_block_of_ne p hx.symm]
  rw [hsum, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two,
    ENNReal.ofReal_ofNat, div_eq_mul_inv, mul_comm]

/-- Set of unerased block positions $\mathcal{J}(y^n) = \{i \in \{1, \dots, n\} : y_i \neq e\}$. -/
def unerasedPositions {m n : ℕ} (y : Fin n → ErasureSymbol m) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ y i ≠ .erasure

lemma unerasedPositions_def {m n : ℕ} (y : Fin n → ErasureSymbol m) :
    unerasedPositions y = Finset.univ.filter fun i ↦ y i ≠ .erasure :=
  rfl

@[simp, grind =]
theorem mem_unerasedPositions {m n : ℕ} {y : Fin n → ErasureSymbol m} {i : Fin n} :
    i ∈ unerasedPositions y ↔ y i ≠ .erasure := by
  simp [unerasedPositions_def]

/-- Number of unerased blocks $j(y^n) = |\mathcal{J}(y^n)|$. -/
def unerasedCount {m n : ℕ} (y : Fin n → ErasureSymbol m) : ℕ :=
  (unerasedPositions y).card

lemma unerasedCount_def {m n : ℕ} (y : Fin n → ErasureSymbol m) :
    unerasedCount y = (unerasedPositions y).card :=
  rfl

theorem unerasedCount_le {m n : ℕ} (y : Fin n → ErasureSymbol m) : unerasedCount y ≤ n := by
  simpa [unerasedCount_def] using Finset.card_le_univ (unerasedPositions y)

/-- Predicate asserting that a channel codeword `x` agrees with a received output sequence `y` in
every unerased block position (`∀ i z, y i = .block z → x i = z`). -/
def IsDecoderConsistent {m n : ℕ} (x : Fin n → BlockSymbol m) (y : Fin n → ErasureSymbol m) :
    Prop :=
  ∀ i : Fin n, ∀ z : BlockSymbol m, y i = .block z → x i = z

lemma isDecoderConsistent_def {m n : ℕ} (x : Fin n → BlockSymbol m)
    (y : Fin n → ErasureSymbol m) :
    IsDecoderConsistent x y = (∀ i : Fin n, ∀ z : BlockSymbol m, y i = .block z → x i = z) :=
  rfl

@[simp, grind =]
theorem isDecoderConsistent_iff {m n : ℕ} {x : Fin n → BlockSymbol m}
    {y : Fin n → ErasureSymbol m} :
    IsDecoderConsistent x y ↔ ∀ i : Fin n, ∀ z : BlockSymbol m, y i = .block z → x i = z :=
  Iff.rfl

/-- Decidability of `IsDecoderConsistent` on finite block sequences. -/
instance instDecidablePredIsDecoderConsistent {m n : ℕ} (x : Fin n → BlockSymbol m)
    (y : Fin n → ErasureSymbol m) : Decidable (IsDecoderConsistent x y) := by
  unfold IsDecoderConsistent
  exact Fintype.decidableForallFintype

/-- Poisson–binomial probability mass $\pi_j$ of observing `j` unerased blocks across `n`
independent channel uses with erasure probabilities `p_1, ..., p_n`:
$\pi_j = \sum_{|A| = j} \prod_{i \in A} (1 - p_i) \prod_{k \notin A} p_k$. -/
def erasureCountPMF {n : ℕ} (p : Fin n → ℝ) (j : ℕ) : ℝ :=
  ProbabilityTheory.poissonBinomialElemPoly j (fun i ↦ 1 - p i)

lemma erasureCountPMF_def {n : ℕ} (p : Fin n → ℝ) (j : ℕ) :
    erasureCountPMF p j = ProbabilityTheory.poissonBinomialElemPoly j (fun i ↦ 1 - p i) :=
  rfl

theorem erasureCountPMF_eq_sum {n : ℕ} (p : Fin n → ℝ) (j : ℕ) :
    erasureCountPMF p j =
      ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
        (∏ i ∈ A, (1 - p i)) * ∏ i ∈ Aᶜ, p i := by
  rw [erasureCountPMF_def, ProbabilityTheory.poissonBinomialElemPoly_def]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ by ring

theorem erasureCountPMF_nonneg {n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) (j : ℕ) :
    0 ≤ erasureCountPMF p j :=
  ProbabilityTheory.poissonBinomialElemPoly_nonneg
    (fun i ↦ ⟨sub_nonneg.mpr (hp i).2, sub_le_self 1 (hp i).1⟩) j

@[simp]
theorem sum_erasureCountPMF {n : ℕ} (p : Fin n → ℝ) :
    ∑ j ∈ Finset.range (n + 1), erasureCountPMF p j = 1 := by
  simpa [erasureCountPMF_def] using
    ProbabilityTheory.sum_poissonBinomialElemPoly (fun i : Fin n ↦ 1 - p i)

/-- Stationary binomial probability mass $\widetilde{\pi}_j = \binom{n}{j} (1 - p)^j p^{n - j}$
when all erasure probabilities equal `p`. -/
def stationaryErasureCountPMF (n : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  (n.choose j : ℝ) * (1 - p) ^ j * p ^ (n - j)

lemma stationaryErasureCountPMF_def (n : ℕ) (p : ℝ) (j : ℕ) :
    stationaryErasureCountPMF n p j = (n.choose j : ℝ) * (1 - p) ^ j * p ^ (n - j) :=
  rfl

theorem erasureCountPMF_const (n : ℕ) (p : ℝ) (j : ℕ) :
    erasureCountPMF (fun _ : Fin n ↦ p) j = stationaryErasureCountPMF n p j := by
  rw [erasureCountPMF_eq_sum, stationaryErasureCountPMF_def]
  have hterm :
      ∀ A ∈ (Finset.univ : Finset (Fin n)).powersetCard j,
        (∏ _i ∈ A, (1 - p)) * (∏ _i ∈ Aᶜ, p) = (1 - p) ^ j * p ^ (n - j) := by
    intro A hA
    have hcard : A.card = j := (Finset.mem_powersetCard.mp hA).2
    have hc : Aᶜ.card = n - j := by simp [Finset.card_compl, hcard]
    simp [hcard, hc]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- First-order channel information mean $\mu_n = \log(2^m) \sum_{i=1}^n (1 - p_i)$ (in nats). -/
def blecMean (m n : ℕ) (p : Fin n → ℝ) : ℝ :=
  Real.log ((2 : ℝ) ^ m) * ∑ i : Fin n, (1 - p i)

lemma blecMean_def (m n : ℕ) (p : Fin n → ℝ) :
    blecMean m n p = Real.log ((2 : ℝ) ^ m) * ∑ i : Fin n, (1 - p i) :=
  rfl

/-- Channel information dispersion (variance) $V_n = (\log(2^m))^2 \sum_{i=1}^n p_i (1 - p_i)$
(in $\mathrm{nats}^2$). -/
def blecVariance (m n : ℕ) (p : Fin n → ℝ) : ℝ :=
  (Real.log ((2 : ℝ) ^ m)) ^ 2 * ∑ i : Fin n, p i * (1 - p i)

lemma blecVariance_def (m n : ℕ) (p : Fin n → ℝ) :
    blecVariance m n p = (Real.log ((2 : ℝ) ^ m)) ^ 2 * ∑ i : Fin n, p i * (1 - p i) :=
  rfl

theorem blecVariance_nonneg (m n : ℕ) {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) :
    0 ≤ blecVariance m n p :=
  mul_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp i).1 (sub_nonneg.mpr (hp i).2))

/-- Combined source-channel standard deviation
$S_{n, k} = \sqrt{k / 2 + (\log(2^m))^2 \sum_{i=1}^n p_i (1 - p_i)}$. -/
def combinedStdDev (m n k : ℕ) (p : Fin n → ℝ) : ℝ :=
  √((k : ℝ) / 2 + blecVariance m n p)

lemma combinedStdDev_def (m n k : ℕ) (p : Fin n → ℝ) :
    combinedStdDev m n k p = √((k : ℝ) / 2 + blecVariance m n p) :=
  rfl

theorem combinedStdDev_pos (m n : ℕ) {k : ℕ} (hk : 1 ≤ k) {p : Fin n → ℝ}
    (hp : ∀ i, p i ∈ Icc (0 : ℝ) 1) :
    0 < combinedStdDev m n k p := by
  rw [combinedStdDev_def]
  have hk_pos : (0 : ℝ) < (k : ℝ) / 2 := by positivity
  exact Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg hk_pos (blecVariance_nonneg m n hp))

/-! ### 3. Gaussian memoryless source, rate-distortion, normal tail, and spherical caps -/

/-- Memoryless i.i.d. Gaussian source distribution $P_S^{\otimes k} = \mathcal{N}(0, \sigma^2 I_k)$
on `EuclideanSpace ℝ (Fin k)`. -/
def gaussianSourceMeasure (k : ℕ) (σ : ℝ) : Measure (EuclideanSpace ℝ (Fin k)) :=
  multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin k) (Fin k) ℝ))

lemma gaussianSourceMeasure_def (k : ℕ) (σ : ℝ) :
    gaussianSourceMeasure k σ =
      multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin k) (Fin k) ℝ)) :=
  rfl

/-- `gaussianSourceMeasure` is a probability measure for every dimension and scale. -/
instance instIsProbabilityMeasureGaussianSourceMeasure (k : ℕ) (σ : ℝ) :
    IsProbabilityMeasure (gaussianSourceMeasure k σ) := by
  rw [gaussianSourceMeasure_def]
  infer_instance

/-- Equivalence between `gaussianSourceMeasure k σ` and the pushforward of `stdGaussian` by scalar
multiplication `z ↦ σ • z`. -/
theorem gaussianSourceMeasure_eq_map_stdGaussian (k : ℕ) (σ : ℝ) :
    gaussianSourceMeasure k σ =
      (stdGaussian (EuclideanSpace ℝ (Fin k))).map (fun z ↦ σ • z) := by
  have h := TauCeti.Probability.map_add_smul_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin k)) Matrix.PosSemidef.one 0 σ
  simp only [zero_add, smul_zero, multivariateGaussian_zero_one] at h
  rw [gaussianSourceMeasure_def, ← h]

/-- Normalized source energy $\upsilon = \|s^k\|^2 / (k \sigma^2)$ of a source sequence
`s : EuclideanSpace ℝ (Fin k)`. -/
def normalizedSourceEnergy {k : ℕ} (σ : ℝ) (s : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ‖s‖ ^ 2 / ((k : ℝ) * σ ^ 2)

lemma normalizedSourceEnergy_def {k : ℕ} (σ : ℝ) (s : EuclideanSpace ℝ (Fin k)) :
    normalizedSourceEnergy σ s = ‖s‖ ^ 2 / ((k : ℝ) * σ ^ 2) :=
  rfl

/-- Probability density function $p_{\Upsilon}(\upsilon) = \frac{(k/2)^{k/2}}{\Gamma(k/2)}
\upsilon^{k/2 - 1} e^{-k \upsilon / 2}$ ($\upsilon \ge 0$) of the normalized Gaussian source energy
$\Upsilon = \|S^k\|^2 / (k \sigma^2) \sim \chi_k^2 / k = \mathrm{Gamma}(k/2, k/2)$. -/
def sourceEnergyPDF (k : ℕ) (υ : ℝ) : ℝ :=
  ProbabilityTheory.gammaPDFReal ((k : ℝ) / 2) ((k : ℝ) / 2) υ

lemma sourceEnergyPDF_def (k : ℕ) (υ : ℝ) :
    sourceEnergyPDF k υ = ProbabilityTheory.gammaPDFReal ((k : ℝ) / 2) ((k : ℝ) / 2) υ :=
  rfl

@[simp]
theorem sourceEnergyPDF_of_nonneg (k : ℕ) {υ : ℝ} (hυ : 0 ≤ υ) :
    sourceEnergyPDF k υ =
      ((k : ℝ) / 2) ^ ((k : ℝ) / 2) / Real.Gamma ((k : ℝ) / 2) *
        υ ^ ((k : ℝ) / 2 - 1) * Real.exp (-((k : ℝ) * υ / 2)) := by
  rw [sourceEnergyPDF_def, TauCeti.Probability.gammaPDFReal_of_nonneg hυ]
  ring_nf

@[simp]
theorem sourceEnergyPDF_of_neg (k : ℕ) {υ : ℝ} (hυ : υ < 0) : sourceEnergyPDF k υ = 0 := by
  rw [sourceEnergyPDF_def, ProbabilityTheory.gammaPDFReal,
    ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hυ)]

theorem sourceEnergyPDF_nonneg {k : ℕ} (hk : 1 ≤ k) (υ : ℝ) : 0 ≤ sourceEnergyPDF k υ :=
  ProbabilityTheory.gammaPDFReal_nonneg (by positivity) (by positivity) υ

/-- Gaussian source rate-distortion function (in nats):
$R(d) = \frac{1}{2} \log(\sigma^2 / d)$ for $0 < d < \sigma^2$, and $0$ for $d \ge \sigma^2$. -/
def gaussianRateDistortion (σ d : ℝ) : ℝ :=
  if 0 < d ∧ d < σ ^ 2 then (1 / 2 : ℝ) * Real.log (σ ^ 2 / d) else 0

lemma gaussianRateDistortion_def (σ d : ℝ) :
    gaussianRateDistortion σ d =
      if 0 < d ∧ d < σ ^ 2 then (1 / 2 : ℝ) * Real.log (σ ^ 2 / d) else 0 :=
  rfl

@[simp]
theorem gaussianRateDistortion_of_lt {σ d : ℝ} (hd0 : 0 < d) (hd : d < σ ^ 2) :
    gaussianRateDistortion σ d = (1 / 2 : ℝ) * Real.log (σ ^ 2 / d) := by
  simp [gaussianRateDistortion_def, hd0, hd]

@[simp]
theorem gaussianRateDistortion_of_ge {σ d : ℝ} (hd : σ ^ 2 ≤ d) :
    gaussianRateDistortion σ d = 0 := by
  simp [gaussianRateDistortion_def, not_lt.mpr hd]

/-- Gaussian source rate-dispersion $V(d) = 1 / 2$ (in $\mathrm{nats}^2$) for
$d \in (0, \sigma^2)$. -/
def gaussianRateDispersion : ℝ := 1 / 2

lemma gaussianRateDispersion_def : gaussianRateDispersion = 1 / 2 := rfl

/-- Optimal forward Gaussian rate-distortion test channel
$P_{Z \mid S}^*(\cdot \mid s) = \mathcal{N}((1 - d / \sigma^2) s, d (1 - d / \sigma^2))$ for
$0 < d < \sigma^2$. -/
def gaussianOptimalTestChannel (σ d : ℝ) (s : ℝ) : Measure ℝ :=
  gaussianReal ((1 - d / σ ^ 2) * s) (d * (1 - d / σ ^ 2)).toNNReal

lemma gaussianOptimalTestChannel_def (σ d s : ℝ) :
    gaussianOptimalTestChannel σ d s =
      gaussianReal ((1 - d / σ ^ 2) * s) (d * (1 - d / σ ^ 2)).toNNReal :=
  rfl

/-- Closed squared-error distortion ball
$B_d(s^k) = \{z^k \in \mathbb{R}^k : \|s^k - z^k\|^2 \le k d\}$. -/
def distortionBall {k : ℕ} (d : ℝ) (s : EuclideanSpace ℝ (Fin k)) :
    Set (EuclideanSpace ℝ (Fin k)) :=
  {z | ‖s - z‖ ^ 2 ≤ (k : ℝ) * d}

lemma distortionBall_def {k : ℕ} (d : ℝ) (s : EuclideanSpace ℝ (Fin k)) :
    distortionBall d s = {z | ‖s - z‖ ^ 2 ≤ (k : ℝ) * d} :=
  rfl

@[simp, grind =]
theorem mem_distortionBall {k : ℕ} {d : ℝ} {s z : EuclideanSpace ℝ (Fin k)} :
    z ∈ distortionBall d s ↔ ‖s - z‖ ^ 2 ≤ (k : ℝ) * d :=
  Iff.rfl

/-- Normalized spherical-cap area function $L_k : \mathbb{R} \to [0, 1]$ giving the fraction
$\mathbb{P}[U_1 \ge t]$ of the unit sphere in $\mathbb{R}^k$ cut out at height threshold `t`,
expressed for $k \ge 2$ via `TauCeti.regularizedIncompleteBeta` and extended at $k = 1$ to the
two-point sphere $\{-1, 1\}$. -/
def sphericalCapArea (k : ℕ) (t : ℝ) : ℝ :=
  if k = 1 then
    if 1 < t then 0 else if t ≤ -1 then 1 else 1 / 2
  else
    if 1 ≤ t then 0
    else if t ≤ -1 then 1
    else if 0 ≤ t then
      (1 / 2 : ℝ) * TauCeti.regularizedIncompleteBeta (((k : ℝ) - 1) / 2) (1 / 2) (1 - t ^ 2)
    else
      1 - (1 / 2 : ℝ) * TauCeti.regularizedIncompleteBeta (((k : ℝ) - 1) / 2) (1 / 2) (1 - t ^ 2)

lemma sphericalCapArea_def (k : ℕ) (t : ℝ) :
    sphericalCapArea k t =
      if k = 1 then
        if 1 < t then 0 else if t ≤ -1 then 1 else 1 / 2
      else
        if 1 ≤ t then 0
        else if t ≤ -1 then 1
        else if 0 ≤ t then
          (1 / 2 : ℝ) * TauCeti.regularizedIncompleteBeta (((k : ℝ) - 1) / 2) (1 / 2) (1 - t ^ 2)
        else
          1 - (1 / 2 : ℝ) *
            TauCeti.regularizedIncompleteBeta (((k : ℝ) - 1) / 2) (1 / 2) (1 - t ^ 2) :=
  rfl

lemma sphericalCapArea_one (t : ℝ) :
    sphericalCapArea 1 t = if 1 < t then 0 else if t ≤ -1 then 1 else 1 / 2 := by
  simp [sphericalCapArea_def]

lemma sphericalCapArea_of_two_le {k : ℕ} (hk : 2 ≤ k) (t : ℝ) :
    sphericalCapArea k t =
      if 1 ≤ t then 0
      else if t ≤ -1 then 1
      else if 0 ≤ t then
        (1 / 2 : ℝ) * TauCeti.regularizedIncompleteBeta (((k : ℝ) - 1) / 2) (1 / 2) (1 - t ^ 2)
      else
        1 - (1 / 2 : ℝ) *
          TauCeti.regularizedIncompleteBeta (((k : ℝ) - 1) / 2) (1 / 2) (1 - t ^ 2) := by
  have hk1 : k ≠ 1 := by omega
  simp [sphericalCapArea_def, hk1]

/-- Uniform probability distribution on the sphere
$\{z^k \in \mathbb{R}^k : \frac{1}{k} \sum_{i=1}^k z_i^2 = r\}$ of radius $\sqrt{k r}$ in
`EuclideanSpace ℝ (Fin k)`. -/
def sphericalReproductionMeasure (k : ℕ) (r : ℝ) : Measure (EuclideanSpace ℝ (Fin k)) :=
  (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin k))).map
    (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦ √((k : ℝ) * r) • u.val)

lemma sphericalReproductionMeasure_def (k : ℕ) (r : ℝ) :
    sphericalReproductionMeasure k r =
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin k))).map
        (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1 ↦ √((k : ℝ) * r) • u.val) :=
  rfl

/-- `sphericalReproductionMeasure` is a probability measure in every positive dimension. -/
instance instIsProbabilityMeasureSphericalReproductionMeasure {k : ℕ} [NeZero k] (r : ℝ) :
    IsProbabilityMeasure (sphericalReproductionMeasure k r) := by
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp (NeZero.pos k)
  have : Nontrivial (EuclideanSpace ℝ (Fin k)) := inferInstance
  rw [sphericalReproductionMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- Spherical-cap distortion-ball covering probability
$\rho_{k, d}(\upsilon) = L_k\left(\frac{\upsilon + 1 - 2 \delta}{2 \sqrt{\upsilon}\sqrt{1 - \delta}}
\right)$ with $\delta = d / \sigma^2$. -/
def sphericalCapProb (k : ℕ) (σ d υ : ℝ) : ℝ :=
  let δ := d / σ ^ 2
  sphericalCapArea k ((υ + 1 - 2 * δ) / (2 * √υ * √(1 - δ)))

lemma sphericalCapProb_def (k : ℕ) (σ d υ : ℝ) :
    sphericalCapProb k σ d υ =
      sphericalCapArea k
        ((υ + 1 - 2 * (d / σ ^ 2)) / (2 * √υ * √(1 - d / σ ^ 2))) :=
  rfl

/-- Maximal fraction $\alpha_{k, d}(\upsilon)$ of the source sphere of normalized energy `υ` that
can be covered by any single distortion ball of squared radius `k d`: equal to `1` for
`υ ≤ d / σ^2` and `L_k(√(1 - (d / σ^2) / υ))` for `υ > d / σ^2`. -/
def maximalSourceCap (k : ℕ) (σ d υ : ℝ) : ℝ :=
  let δ := d / σ ^ 2
  if υ ≤ δ then 1 else sphericalCapArea k (√(1 - δ / υ))

lemma maximalSourceCap_def (k : ℕ) (σ d υ : ℝ) :
    maximalSourceCap k σ d υ =
      if υ ≤ d / σ ^ 2 then 1 else sphericalCapArea k (√(1 - (d / σ ^ 2) / υ)) :=
  rfl

end Papers.arxiv_2609_38725
