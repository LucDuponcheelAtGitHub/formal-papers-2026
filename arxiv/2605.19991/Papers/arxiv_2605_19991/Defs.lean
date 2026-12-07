module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marat V. Burnashev, "On the exact decoding
   error probability exponent of the random coding on BSC", arXiv:2605.19991 (v1),
   https://arxiv.org/abs/2605.19991. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.ChannelCoding.Basic
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.InformationTheory.Hamming
public import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Definitions for Random Coding Error Exponents on the Binary Symmetric Channel

This module defines the canonical channel, code ensemble, Hamming distance observables,
critical rates, rate-to-crossover parameterization, sphere-packing exponent, and random coding
exponent functions for the binary symmetric channel $\mathrm{BSC}(p)$.

## Main declarations

* `bscChannel`: the binary symmetric channel $\mathrm{BSC}(p)$ on `Bool` via
  `InformationTheory.binarySymmetricChannel`.
* `bscCapacity`: the Shannon capacity $C(p) = \ln 2 - h(p)$ in nats.
* `bZero`, `rCr`, `rCrit`: the Gallager critical parameter $b_0$, traditional critical rate
  $R_{\mathrm{cr}}(p)$, and auxiliary critical rate $R_{\mathrm{crit}}(p)$.
* `deltaOfRate`: the unique $\delta_R \in [p, 1/2]$ solving $\ln 2 - h(\delta_R) = R$.
* `rZero`, `spherePackingExponent`, `randomCodingExponent`: the threshold parameter $r_0$,
  sphere-packing exponent $E_{\mathrm{sp}}(p, R)$, and random coding exponent $E_r(p, R)$.
* `expectedAvgMlErrProb`, `expectedMaxMlErrProb`: ensemble-averaged average and maximal ML
  decoding error probabilities over i.i.d. uniform binary codebooks.

## Source correspondence

* `bscChannel`, `hammingDist`: Section I, Eq. (1) (`arXiv:2605.19991v1`).
* `expectedAvgMlErrProb`, `expectedMaxMlErrProb`: Section I, Eqs. (2)–(3).
* `bZero`, `rCr`, `rCrit`: Section I, Eqs. (4)–(5).
* `deltaOfRate`: Section I, Eq. (7).
* `spherePackingExponent`, `randomCodingExponent`, `paperRawExponentFormula`: Section I,
  Eqs. (8)–(10).
* `fOne`, `fTwo`, `randomWeightSum`: Section II, Eqs. (11)–(13), Eq. (24), Eq. (28).
-/

public section

namespace Papers.arxiv_2605_19991

open InformationTheory Real

/-! ### Binary Symmetric Channel and Capacity -/

/-- The binary symmetric channel $\mathrm{BSC}(p)$ on `Bool` with crossover probability
$p \in [0, 1]$. -/
noncomputable def bscChannel (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : DiscreteChannel Bool Bool :=
  binarySymmetricChannel p hp0 hp1

/-- Definitional unfolding of `bscChannel`. -/
lemma bscChannel_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bscChannel p hp0 hp1 = binarySymmetricChannel p hp0 hp1 := by
  unfold bscChannel; rfl

/-- Pointwise transition probability of `bscChannel`. -/
@[simp, grind =]
theorem bscChannel_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x y : Bool) :
    bscChannel p hp0 hp1 x y = ENNReal.ofReal (if y = x then 1 - p else p) := by
  rw [bscChannel_def, binarySymmetricChannel_apply]

/-- Real-valued pointwise transition probability of `bscChannel`. -/
theorem toReal_bscChannel_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x y : Bool) :
    (bscChannel p hp0 hp1 x y).toReal = if y = x then 1 - p else p := by
  rw [bscChannel_def, toReal_binarySymmetricChannel_apply]

/-- Shannon capacity $C(p) = \ln 2 - h(p)$ (in nats) of $\mathrm{BSC}(p)$. -/
noncomputable def bscCapacity (p : ℝ) : ℝ :=
  Real.log 2 - binEntropy p

/-- Definitional unfolding of `bscCapacity`. -/
lemma bscCapacity_def (p : ℝ) : bscCapacity p = Real.log 2 - binEntropy p := by
  unfold bscCapacity; rfl

/-- `bscCapacity p` equals `Real.log 2 * infoCapacity (bscChannel p hp0 hp1)` for $p \in [0, 1]$. -/
theorem bscCapacity_eq_log_two_mul_infoCapacity (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bscCapacity p = Real.log 2 * infoCapacity (bscChannel p hp0 hp1) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [bscCapacity_def, bscChannel_def, infoCapacity_binarySymmetricChannel p hp0 hp1,
    Real.qaryEntropyBase_def, Nat.cast_ofNat, Real.qaryEntropy_two, mul_sub, mul_one,
    mul_div_cancel₀ _ hlog2]

/-- `bscCapacity p` is nonnegative for all $p \in [0, 1]$. -/
theorem bscCapacity_nonneg (p : ℝ) : 0 ≤ bscCapacity p := by
  rw [bscCapacity_def]; exact sub_nonneg.mpr binEntropy_le_log_two

/-- `bscCapacity p` is strictly positive for $0 \leq p < 1/2$. -/
theorem bscCapacity_pos {p : ℝ} (hp1 : p < 2⁻¹) : 0 < bscCapacity p := by
  rw [bscCapacity_def]; exact sub_pos.mpr (binEntropy_lt_log_two.mpr hp1.ne)

/-- At $p = 1/2$, `bscCapacity (1 / 2) = 0`. -/
theorem bscCapacity_half : bscCapacity (1 / 2) = 0 := by
  rw [bscCapacity_def, one_div, binEntropy_two_inv, sub_self]

/-! ### Critical Rates and Rate-to-Crossover Parameterization -/

/-- Gallager's critical parameter $b_0(p) = \frac{\sqrt{p}}{\sqrt{1 - p} + \sqrt{p}}$. -/
noncomputable def bZero (p : ℝ) : ℝ :=
  Real.sqrt p / (Real.sqrt (1 - p) + Real.sqrt p)

/-- Definitional unfolding of `bZero`. -/
lemma bZero_def (p : ℝ) : bZero p = Real.sqrt p / (Real.sqrt (1 - p) + Real.sqrt p) := by
  unfold bZero; rfl

/-- Traditional critical rate $R_{\mathrm{cr}}(p) = \ln 2 - h(b_0(p))$. -/
noncomputable def rCr (p : ℝ) : ℝ :=
  Real.log 2 - binEntropy (bZero p)

/-- Definitional unfolding of `rCr`. -/
lemma rCr_def (p : ℝ) : rCr p = Real.log 2 - binEntropy (bZero p) := by
  unfold rCr; rfl

/-- Auxiliary critical rate $R_{\mathrm{crit}}(p) =
\frac{\sqrt{1 - p} - \sqrt{p}}{2(\sqrt{1 - p} + \sqrt{p})} \ln\frac{1 - p}{p}$. -/
noncomputable def rCrit (p : ℝ) : ℝ :=
  (Real.sqrt (1 - p) - Real.sqrt p) / (2 * (Real.sqrt (1 - p) + Real.sqrt p)) *
    Real.log ((1 - p) / p)

/-- Definitional unfolding of `rCrit`. -/
lemma rCrit_def (p : ℝ) :
    rCrit p = (Real.sqrt (1 - p) - Real.sqrt p) / (2 * (Real.sqrt (1 - p) + Real.sqrt p)) *
      Real.log ((1 - p) / p) := by
  unfold rCrit; rfl

/-- The inverse entropy parameter $\delta_R \in [p, 1/2]$ solving $\ln 2 - h(\delta_R) = R$
for $0 \leq p \leq 1/2$ and $0 \leq R \leq C(p)$, defined as the supremum of
$\{\delta \in [p, 1/2] \mid h(\delta) \leq \ln 2 - R\}$. -/
noncomputable def deltaOfRate (p R : ℝ) : ℝ :=
  sSup {δ : ℝ | δ ∈ Set.Icc p (1 / 2) ∧ binEntropy δ ≤ Real.log 2 - R}

/-- Definitional unfolding of `deltaOfRate`. -/
lemma deltaOfRate_def (p R : ℝ) :
    deltaOfRate p R = sSup {δ : ℝ | δ ∈ Set.Icc p (1 / 2) ∧ binEntropy δ ≤ Real.log 2 - R} := by
  unfold deltaOfRate; rfl

/-- Existence and uniqueness of $\delta_R \in [p, 1/2]$ with $\ln 2 - h(\delta_R) = R$
for $0 \leq p \leq 1/2$ and $0 \leq R \leq C(p)$. -/
theorem existsUnique_deltaOfRate {p R : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (hR0 : 0 ≤ R) (hRC : R ≤ bscCapacity p) :
    ∃! δ : ℝ, δ ∈ Set.Icc p (1 / 2) ∧ Real.log 2 - binEntropy δ = R := by
  have hp1' : p ≤ 2⁻¹ := by linarith
  have htarget_lo : binEntropy p ≤ Real.log 2 - R := by
    rw [bscCapacity_def] at hRC; linarith
  have htarget_hi : Real.log 2 - R ≤ binEntropy (2⁻¹ : ℝ) := by
    rw [binEntropy_two_inv]; linarith
  obtain ⟨δ, hδ_mem, hδ_eq⟩ := intermediate_value_Icc hp1'
    binEntropy_continuous.continuousOn ⟨htarget_lo, htarget_hi⟩
  refine ⟨δ, ⟨⟨hδ_mem.1, by linarith [hδ_mem.2]⟩, by linarith⟩, ?_⟩
  rintro δ' ⟨⟨hδ'0, hδ'1⟩, hδ'eq⟩
  have hδ_Icc : δ ∈ Set.Icc (0 : ℝ) 2⁻¹ := ⟨le_trans hp0 hδ_mem.1, hδ_mem.2⟩
  have hδ'_Icc : δ' ∈ Set.Icc (0 : ℝ) 2⁻¹ := ⟨le_trans hp0 hδ'0, by linarith⟩
  exact binEntropy_strictMonoOn.injOn hδ'_Icc hδ_Icc (by linarith)

/-- `deltaOfRate p R` lies in `[p, 1/2]` and satisfies
`Real.log 2 - binEntropy (deltaOfRate p R) = R` whenever $0 \leq p \leq 1/2$ and
$0 \leq R \leq C(p)$. -/
theorem deltaOfRate_spec {p R : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (hR0 : 0 ≤ R) (hRC : R ≤ bscCapacity p) :
    deltaOfRate p R ∈ Set.Icc p (1 / 2) ∧ Real.log 2 - binEntropy (deltaOfRate p R) = R := by
  obtain ⟨δ₀, ⟨hδ₀_mem, hδ₀_eq⟩, _⟩ := existsUnique_deltaOfRate hp0 hp1 hR0 hRC
  have hS_eq : {δ : ℝ | δ ∈ Set.Icc p (1 / 2) ∧ binEntropy δ ≤ Real.log 2 - R} = Set.Icc p δ₀ := by
    ext δ
    simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hle⟩
      refine ⟨h1, ?_⟩
      by_contra hgt
      push Not at hgt
      have hlt := binEntropy_strictMonoOn ⟨le_trans hp0 hδ₀_mem.1, by linarith [hδ₀_mem.2]⟩
        ⟨le_trans hp0 h1, by linarith⟩ hgt
      linarith
    · rintro ⟨h1, h2⟩
      refine ⟨⟨h1, le_trans h2 hδ₀_mem.2⟩, ?_⟩
      have hle := binEntropy_strictMonoOn.monotoneOn
        ⟨le_trans hp0 h1, by linarith [le_trans h2 hδ₀_mem.2]⟩
        ⟨le_trans hp0 hδ₀_mem.1, by linarith [hδ₀_mem.2]⟩ h2
      linarith
  have heq : deltaOfRate p R = δ₀ := by
    rw [deltaOfRate_def, hS_eq, csSup_Icc hδ₀_mem.1]
  rw [heq]
  exact ⟨hδ₀_mem, hδ₀_eq⟩

/-- Uniqueness characterization of `deltaOfRate p R`. -/
theorem deltaOfRate_eq_of_mem_Icc {p R δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (hR0 : 0 ≤ R) (hRC : R ≤ bscCapacity p) (hδ : δ ∈ Set.Icc p (1 / 2))
    (hEq : Real.log 2 - binEntropy δ = R) :
    deltaOfRate p R = δ := by
  obtain ⟨_, _, huniq⟩ := existsUnique_deltaOfRate hp0 hp1 hR0 hRC
  exact (huniq (deltaOfRate p R) (deltaOfRate_spec hp0 hp1 hR0 hRC)).trans (huniq δ ⟨hδ, hEq⟩).symm

/-- At $R = 0$, `deltaOfRate p 0 = 1 / 2` for $0 \leq p \leq 1/2$. -/
theorem deltaOfRate_zero {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    deltaOfRate p 0 = 1 / 2 :=
  deltaOfRate_eq_of_mem_Icc hp0 hp1 le_rfl (bscCapacity_nonneg p) ⟨hp1, le_rfl⟩
    (by rw [one_div, binEntropy_two_inv, sub_self])

/-- At $R = C(p)$, `deltaOfRate p (bscCapacity p) = p` for $0 \leq p \leq 1/2$. -/
theorem deltaOfRate_capacity {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) :
    deltaOfRate p (bscCapacity p) = p :=
  deltaOfRate_eq_of_mem_Icc hp0 hp1 (bscCapacity_nonneg p) le_rfl ⟨le_rfl, hp1⟩
    (by rw [bscCapacity_def])

/-! ### Exponent Functions and Variational Objectives -/

/-- The threshold parameter $r_0(p, R) = \frac{1}{2} + \frac{R}{\ln(p / (1 - p))}$. -/
noncomputable def rZero (p R : ℝ) : ℝ :=
  1 / 2 + R / Real.log (p / (1 - p))

/-- Definitional unfolding of `rZero`. -/
lemma rZero_def (p R : ℝ) : rZero p R = 1 / 2 + R / Real.log (p / (1 - p)) := by
  unfold rZero; rfl

/-- Sphere-packing exponent $E_{\mathrm{sp}}(p, R) =
\delta_R \ln(\delta_R / p) + (1 - \delta_R) \ln((1 - \delta_R)/(1 - p))$. -/
noncomputable def spherePackingExponent (p R : ℝ) : ℝ :=
  let δ := deltaOfRate p R
  δ * Real.log (δ / p) + (1 - δ) * Real.log ((1 - δ) / (1 - p))

/-- Definitional unfolding of `spherePackingExponent`. -/
lemma spherePackingExponent_def (p R : ℝ) :
    spherePackingExponent p R =
      deltaOfRate p R * Real.log (deltaOfRate p R / p) +
        (1 - deltaOfRate p R) * Real.log ((1 - deltaOfRate p R) / (1 - p)) := by
  unfold spherePackingExponent; rfl

/-- Channel noise exponent function $f_1(p, b) = \ln(1 - p) + h(b) + b \ln(p / (1 - p))$. -/
noncomputable def fOne (p b : ℝ) : ℝ :=
  Real.log (1 - p) + binEntropy b + b * Real.log (p / (1 - p))

/-- Definitional unfolding of `fOne`. -/
lemma fOne_def (p b : ℝ) :
    fOne p b = Real.log (1 - p) + binEntropy b + b * Real.log (p / (1 - p)) := by
  unfold fOne; rfl

/-- Joint rate-noise variational objective
$f_2(p, R, b) = -\max(0, h(\delta_R) - h(b)) + f_1(p, b)$. -/
noncomputable def fTwo (p R b : ℝ) : ℝ :=
  -max 0 (binEntropy (deltaOfRate p R) - binEntropy b) + fOne p b

/-- Definitional unfolding of `fTwo`. -/
lemma fTwo_def (p R b : ℝ) :
    fTwo p R b = -max 0 (binEntropy (deltaOfRate p R) - binEntropy b) + fOne p b := by
  unfold fTwo; rfl

/-- Straight-line Gallager random coding exponent branch
$\ln 2 - 2\ln(\sqrt{1 - p} + \sqrt{p}) - R$. -/
noncomputable def randomCodingExponentBranch2 (p R : ℝ) : ℝ :=
  Real.log 2 - 2 * Real.log (Real.sqrt (1 - p) + Real.sqrt p) - R

/-- Definitional unfolding of `randomCodingExponentBranch2`. -/
lemma randomCodingExponentBranch2_def (p R : ℝ) :
    randomCodingExponentBranch2 p R =
      Real.log 2 - 2 * Real.log (Real.sqrt (1 - p) + Real.sqrt p) - R := by
  unfold randomCodingExponentBranch2; rfl

/-- Exact random coding error probability exponent $E_r(p, R)$ of $\mathrm{BSC}(p)$ for
$0 \leq R \leq C(p)$: $\ln 2 - 2\ln(\sqrt{1 - p} + \sqrt{p}) - R$ for $R \leq R_{\mathrm{cr}}(p)$
and $E_{\mathrm{sp}}(p, R)$ for $R > R_{\mathrm{cr}}(p)$. -/
noncomputable def randomCodingExponent (p R : ℝ) : ℝ :=
  if R ≤ rCr p then randomCodingExponentBranch2 p R else spherePackingExponent p R

/-- Definitional unfolding of `randomCodingExponent`. -/
lemma randomCodingExponent_def (p R : ℝ) :
    randomCodingExponent p R =
      if R ≤ rCr p then randomCodingExponentBranch2 p R else spherePackingExponent p R := by
  unfold randomCodingExponent; rfl

/-- The literal three-branch piecewise exponent expression printed in the source paper,
retained for explicit comparison with `randomCodingExponent`. -/
noncomputable def paperRawExponentFormula (p R : ℝ) : ℝ :=
  if R ≤ rCrit p then
    2 * R - Real.log 2 + 2 * binEntropy (rZero p R) + Real.log (Real.sqrt (p * (1 - p)))
  else if R ≤ rCr p then
    randomCodingExponentBranch2 p R
  else
    spherePackingExponent p R

/-- Definitional unfolding of `paperRawExponentFormula`. -/
lemma paperRawExponentFormula_def (p R : ℝ) :
    paperRawExponentFormula p R =
      if R ≤ rCrit p then
        2 * R - Real.log 2 + 2 * binEntropy (rZero p R) + Real.log (Real.sqrt (p * (1 - p)))
      else if R ≤ rCr p then
        randomCodingExponentBranch2 p R
      else
        spherePackingExponent p R := by
  unfold paperRawExponentFormula; rfl

/-! ### Random Codebook Ensemble and ML Decoding Error Probabilities -/

/-- Hamming weight of a binary vector `x : Fin n → Bool`, measured as
`hammingDist x (fun _ ↦ false)`. -/
def boolWeight {n : ℕ} (x : Fin n → Bool) : ℕ :=
  hammingDist x (fun _ ↦ false)

/-- Definitional unfolding of `boolWeight`. -/
lemma boolWeight_def {n : ℕ} (x : Fin n → Bool) :
    boolWeight x = hammingDist x (fun _ ↦ false) := by
  unfold boolWeight; rfl

/-- Random statistical weight sum $S(z, M, n)(c) = \sum_{j=1}^M z^{w(c_j)}$ for a binary
codebook $c : \mathrm{Fin}\, M \to \mathrm{Fin}\, n \to \mathrm{Bool}$. -/
noncomputable def randomWeightSum (z : ℝ) {M n : ℕ} (c : Fin M → Fin n → Bool) : ℝ :=
  ∑ j : Fin M, z ^ boolWeight (c j)

/-- Definitional unfolding of `randomWeightSum`. -/
lemma randomWeightSum_def (z : ℝ) {M n : ℕ} (c : Fin M → Fin n → Bool) :
    randomWeightSum z c = ∑ j : Fin M, z ^ boolWeight (c j) := by
  unfold randomWeightSum; rfl

/-- Uniform probability mass function over all binary codebooks
$c : \mathrm{Fin}\, M \to \mathrm{Fin}\, n \to \mathrm{Bool}$. -/
noncomputable def uniformCodebookPMF (M n : ℕ) : PMF (Fin M → Fin n → Bool) :=
  PMF.uniformFintype (Fin M → Fin n → Bool)

/-- Definitional unfolding of `uniformCodebookPMF`. -/
lemma uniformCodebookPMF_def (M n : ℕ) :
    uniformCodebookPMF M n = PMF.uniformFintype (Fin M → Fin n → Bool) := by
  unfold uniformCodebookPMF; rfl

/-- Pointwise mass of `uniformCodebookPMF M n`. -/
@[simp]
theorem uniformCodebookPMF_apply (M n : ℕ) (c : Fin M → Fin n → Bool) :
    uniformCodebookPMF M n c = ((2 : ENNReal) ^ (n * M))⁻¹ := by
  rw [uniformCodebookPMF_def, PMF.uniformFintype_apply]
  simp [Fintype.card_bool, ← pow_mul, mul_comm]

/-- Maximal ML decoding error probability $P_{\mathrm{e}}(\mathcal{C}_n, p)$ of a codebook
$c : \mathrm{Fin}\, M \to \mathrm{Fin}\, n \to \mathrm{Bool}$ over $\mathrm{BSC}(p)^{\otimes n}$. -/
noncomputable def maxCodeMlErrProb (n M : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → Fin n → Bool) : ℝ :=
  sSup (Set.range fun m : Fin M ↦ mlErrProb (dmcExtend n (bscChannel p hp0 hp1)) c m)

/-- Definitional unfolding of `maxCodeMlErrProb`. -/
lemma maxCodeMlErrProb_def (n M : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : Fin M → Fin n → Bool) :
    maxCodeMlErrProb n M p hp0 hp1 c =
      sSup (Set.range fun m : Fin M ↦ mlErrProb (dmcExtend n (bscChannel p hp0 hp1)) c m) := by
  unfold maxCodeMlErrProb; rfl

/-- Ensemble-averaged average ML decoding error probability
$P_r(n, M, p) = \mathbf{E}_{\mathcal{C}_n}[\mathrm{avgMlErrProb}(\mathrm{BSC}(p)^{\otimes n},
\mathcal{C}_n)]$. -/
noncomputable def expectedAvgMlErrProb (n M : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ℝ :=
  ((2 : ℝ) ^ (n * M))⁻¹ *
    ∑ c : Fin M → Fin n → Bool, avgMlErrProb (dmcExtend n (bscChannel p hp0 hp1)) c

/-- Definitional unfolding of `expectedAvgMlErrProb`. -/
lemma expectedAvgMlErrProb_def (n M : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    expectedAvgMlErrProb n M p hp0 hp1 =
      ((2 : ℝ) ^ (n * M))⁻¹ *
        ∑ c : Fin M → Fin n → Bool, avgMlErrProb (dmcExtend n (bscChannel p hp0 hp1)) c := by
  unfold expectedAvgMlErrProb; rfl

/-- Ensemble-averaged maximal ML decoding error probability
$\mathbf{E}_{\mathcal{C}_n}[P_{\mathrm{e}}(\mathcal{C}_n, p)]$. -/
noncomputable def expectedMaxMlErrProb (n M : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : ℝ :=
  ((2 : ℝ) ^ (n * M))⁻¹ *
    ∑ c : Fin M → Fin n → Bool, maxCodeMlErrProb n M p hp0 hp1 c

/-- Definitional unfolding of `expectedMaxMlErrProb`. -/
lemma expectedMaxMlErrProb_def (n M : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    expectedMaxMlErrProb n M p hp0 hp1 =
      ((2 : ℝ) ^ (n * M))⁻¹ *
        ∑ c : Fin M → Fin n → Bool, maxCodeMlErrProb n M p hp0 hp1 c := by
  unfold expectedMaxMlErrProb; rfl

/-- Canonical codebook size $M_n(R) = \max(2, \lceil e^{Rn} \rceil)$ for block length $n$
and rate $R \geq 0$. -/
noncomputable def codebookSizeOfRate (R : ℝ) (n : ℕ) : ℕ :=
  max 2 ⌈Real.exp (R * (n : ℝ))⌉₊

/-- Definitional unfolding of `codebookSizeOfRate`. -/
lemma codebookSizeOfRate_def (R : ℝ) (n : ℕ) :
    codebookSizeOfRate R n = max 2 ⌈Real.exp (R * (n : ℝ))⌉₊ := by
  unfold codebookSizeOfRate; rfl

/-- `codebookSizeOfRate R n` is always at least `2`. -/
theorem two_le_codebookSizeOfRate (R : ℝ) (n : ℕ) : 2 ≤ codebookSizeOfRate R n := by
  rw [codebookSizeOfRate_def]; exact le_max_left 2 _

/-- Normalized log-cardinality $\frac{\ln M_n(R)}{n}$ converges to $R$ for every $R \geq 0$. -/
theorem tendsto_log_codebookSizeOfRate_div_nat {R : ℝ} (hR : 0 ≤ R) :
    Filter.Tendsto (fun n : ℕ ↦ Real.log (codebookSizeOfRate R n : ℝ) / (n : ℝ))
      Filter.atTop (nhds R) := by
  have h1 : ∀ᶠ n : ℕ in Filter.atTop, R ≤ Real.log (codebookSizeOfRate R n : ℝ) / (n : ℝ) := by
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [le_div_iff₀ hn_pos, ← Real.exp_le_exp]
    have hceil : Real.exp (R * (n : ℝ)) ≤ (codebookSizeOfRate R n : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_max_right 2 _))
    have hM_pos : (0 : ℝ) < (codebookSizeOfRate R n : ℝ) := by
      have h2M : (2 : ℝ) ≤ (codebookSizeOfRate R n : ℝ) :=
        Nat.cast_le.mpr (two_le_codebookSizeOfRate R n)
      linarith
    rwa [Real.exp_log hM_pos]
  have h2 : ∀ᶠ n : ℕ in Filter.atTop,
      Real.log (codebookSizeOfRate R n : ℝ) / (n : ℝ) ≤ R + Real.log 3 / (n : ℝ) := by
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [div_le_iff₀ hn_pos, add_mul, div_mul_cancel₀ _ hn_pos.ne']
    have hexp_ge : (1 : ℝ) ≤ Real.exp (R * (n : ℝ)) :=
      Real.one_le_exp (mul_nonneg hR (Nat.cast_nonneg n))
    have hM_le : (codebookSizeOfRate R n : ℝ) ≤ 3 * Real.exp (R * (n : ℝ)) := by
      rw [codebookSizeOfRate_def]
      rcases le_total 2 ⌈Real.exp (R * (n : ℝ))⌉₊ with hle | hge
      · rw [max_eq_right hle]
        have hlt : (⌈Real.exp (R * (n : ℝ))⌉₊ : ℝ) < Real.exp (R * (n : ℝ)) + 1 :=
          Nat.ceil_lt_add_one (Real.exp_nonneg (R * (n : ℝ)))
        linarith
      · rw [max_eq_left hge]
        norm_num
        linarith
    have hM_pos : (0 : ℝ) < (codebookSizeOfRate R n : ℝ) := by
      have h2M : (2 : ℝ) ≤ (codebookSizeOfRate R n : ℝ) :=
        Nat.cast_le.mpr (two_le_codebookSizeOfRate R n)
      linarith
    calc
      Real.log (codebookSizeOfRate R n : ℝ) ≤ Real.log (3 * Real.exp (R * (n : ℝ))) :=
        Real.log_le_log hM_pos hM_le
      _ = Real.log 3 + Real.log (Real.exp (R * (n : ℝ))) :=
        Real.log_mul (by norm_num) (Real.exp_ne_zero _)
      _ = R * (n : ℝ) + Real.log 3 := by rw [Real.log_exp]; ring
  have hlim_hi : Filter.Tendsto (fun n : ℕ ↦ R + Real.log 3 / (n : ℝ)) Filter.atTop (nhds R) := by
    simpa [add_zero] using
      (tendsto_const_nhds (x := R)).add
        ((tendsto_const_nhds (x := Real.log 3)).div_atTop tendsto_natCast_atTop_atTop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_hi h1 h2

end Papers.arxiv_2605_19991

end
