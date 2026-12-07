module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Larsson, "Feature Normalization under
   Finite Training Budgets", arXiv:2610.16845 (v1), https://arxiv.org/abs/2610.16845. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_16845.StochasticMoments
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.ConditionalExpectation
import TauCeti.Probability.Independence.InfinitePi

/-!
# Multi-Feature Common Block Model: Definitions, Realization, and Deterministic Recurrence

Core definitions, `Measure.infinitePi` probability-space realization (`exists_isCommonBlockSGD`),
and exact deterministic moment recurrence (`commonBlockMomentPair`) for the `m`-common-feature
extension in Appendix D (`sec:common-block-details`) of `arXiv:2610.16845v1` under standard Lean
axioms.

## Source correspondence

* `sec:common-block-details` (`main.tex` lines 1562–1657) of `arXiv:2610.16845v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_16845

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal Matrix

/-! ### 1. Multi-Feature Common-Block Definitions (`sec:common-block-details`) -/

section CommonBlockDefs

/-- Centered common-block training feature vector `x_{C,k}(ω) j = I_k(ω, j) - 1/2`. -/
noncomputable def centeredCommonFeature {Ω : Type*} {m : ℕ} (I : ℕ → Ω → Fin m → ℝ)
    (k : ℕ) (ω : Ω) : Fin m → ℝ :=
  fun j ↦ I k ω j - 1 / 2

lemma centeredCommonFeature_def {Ω : Type*} {m : ℕ} (I : ℕ → Ω → Fin m → ℝ)
    (k : ℕ) (ω : Ω) :
    centeredCommonFeature I k ω = fun j ↦ I k ω j - 1 / 2 := by rfl

@[simp]
lemma centeredCommonFeature_apply {Ω : Type*} {m : ℕ} (I : ℕ → Ω → Fin m → ℝ)
    (k : ℕ) (ω : Ω) (j : Fin m) :
    centeredCommonFeature I k ω j = I k ω j - 1 / 2 := by rfl

/-- Centered full training feature pair `(I_k - 1/2, J_k - q)` in `(Fin m → ℝ) × ℝ`. -/
noncomputable def centeredBlockFeature {Ω : Type*} {m : ℕ} (q : ℝ)
    (I : ℕ → Ω → Fin m → ℝ) (J : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : (Fin m → ℝ) × ℝ :=
  (centeredCommonFeature I k ω, J k ω - q)

lemma centeredBlockFeature_def {Ω : Type*} {m : ℕ} (q : ℝ)
    (I : ℕ → Ω → Fin m → ℝ) (J : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    centeredBlockFeature q I J k ω = (centeredCommonFeature I k ω, J k ω - q) := by rfl

@[simp]
lemma centeredBlockFeature_fst {Ω : Type*} {m : ℕ} (q : ℝ)
    (I : ℕ → Ω → Fin m → ℝ) (J : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    (centeredBlockFeature q I J k ω).1 = centeredCommonFeature I k ω := by rfl

@[simp]
lemma centeredBlockFeature_snd {Ω : Type*} {m : ℕ} (q : ℝ)
    (I : ℕ → Ω → Fin m → ℝ) (J : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    (centeredBlockFeature q I J k ω).2 = J k ω - q := by rfl

/-- Linear response `y_k = ∑ j, β*_j (I_{j,k} - 1/2) + β*_R (J_k - q) + ε_k`. -/
noncomputable def commonBlockResponse {Ω : Type*} {m : ℕ} (q : ℝ)
    (I : ℕ → Ω → Fin m → ℝ) (J ε : ℕ → Ω → ℝ) (βStarCommon : Fin m → ℝ) (βStarRare : ℝ)
    (k : ℕ) (ω : Ω) : ℝ :=
  (∑ j : Fin m, centeredCommonFeature I k ω j * βStarCommon j) +
    (J k ω - q) * βStarRare + ε k ω

lemma commonBlockResponse_def {Ω : Type*} {m : ℕ} (q : ℝ)
    (I : ℕ → Ω → Fin m → ℝ) (J ε : ℕ → Ω → ℝ) (βStarCommon : Fin m → ℝ) (βStarRare : ℝ)
    (k : ℕ) (ω : Ω) :
    commonBlockResponse q I J ε βStarCommon βStarRare k ω =
      (∑ j : Fin m, centeredCommonFeature I k ω j * βStarCommon j) +
        (J k ω - q) * βStarRare + ε k ω := by rfl

/-- Constant-rate preconditioned SGD iterates `(β_{C,k}, β_{R,k})` on the original coefficient
scale for `m` common features and one rare feature, initialized at zero. -/
noncomputable def commonBlockIterate {Ω : Type*} {m : ℕ} (A : FeatureScaling) (α q : ℝ)
    (I : ℕ → Ω → Fin m → ℝ) (J ε : ℕ → Ω → ℝ) (βStarCommon : Fin m → ℝ) (βStarRare : ℝ) :
    ℕ → Ω → (Fin m → ℝ) × ℝ
  | 0 => fun _ ↦ (0, 0)
  | k + 1 => fun ω ↦
      let xC := centeredCommonFeature I k ω
      let xR := J k ω - q
      let βk := commonBlockIterate A α q I J ε βStarCommon βStarRare k ω
      let resid := (∑ l : Fin m, xC l * βk.1 l) + xR * βk.2 -
        commonBlockResponse q I J ε βStarCommon βStarRare k ω
      (fun j ↦ βk.1 j - (4 * commonStep q α A) * xC j * resid,
        βk.2 - α * xR * resid)

@[simp]
lemma commonBlockIterate_zero {Ω : Type*} {m : ℕ} (A : FeatureScaling) (α q : ℝ)
    (I : ℕ → Ω → Fin m → ℝ) (J ε : ℕ → Ω → ℝ) (βStarCommon : Fin m → ℝ) (βStarRare : ℝ)
    (ω : Ω) :
    commonBlockIterate A α q I J ε βStarCommon βStarRare 0 ω = (0, 0) := by rfl

lemma commonBlockIterate_succ_fst {Ω : Type*} {m : ℕ} (A : FeatureScaling) (α q : ℝ)
    (I : ℕ → Ω → Fin m → ℝ) (J ε : ℕ → Ω → ℝ) (βStarCommon : Fin m → ℝ) (βStarRare : ℝ)
    (k : ℕ) (ω : Ω) (j : Fin m) :
    (commonBlockIterate A α q I J ε βStarCommon βStarRare (k + 1) ω).1 j =
      (commonBlockIterate A α q I J ε βStarCommon βStarRare k ω).1 j -
        (4 * commonStep q α A) * centeredCommonFeature I k ω j *
          ((∑ l : Fin m, centeredCommonFeature I k ω l *
              (commonBlockIterate A α q I J ε βStarCommon βStarRare k ω).1 l) +
            (J k ω - q) * (commonBlockIterate A α q I J ε βStarCommon βStarRare k ω).2 -
            commonBlockResponse q I J ε βStarCommon βStarRare k ω) := by rfl

lemma commonBlockIterate_succ_snd {Ω : Type*} {m : ℕ} (A : FeatureScaling) (α q : ℝ)
    (I : ℕ → Ω → Fin m → ℝ) (J ε : ℕ → Ω → ℝ) (βStarCommon : Fin m → ℝ) (βStarRare : ℝ)
    (k : ℕ) (ω : Ω) :
    (commonBlockIterate A α q I J ε βStarCommon βStarRare (k + 1) ω).2 =
      (commonBlockIterate A α q I J ε βStarCommon βStarRare k ω).2 -
        α * (J k ω - q) *
          ((∑ l : Fin m, centeredCommonFeature I k ω l *
              (commonBlockIterate A α q I J ε βStarCommon βStarRare k ω).1 l) +
            (J k ω - q) * (commonBlockIterate A α q I J ε βStarCommon βStarRare k ω).2 -
            commonBlockResponse q I J ε βStarCommon βStarRare k ω) := by rfl

@[simp]
lemma commonBlockIterate_rate_zero {Ω : Type*} {m : ℕ} (A : FeatureScaling) (q : ℝ)
    (I : ℕ → Ω → Fin m → ℝ) (J ε : ℕ → Ω → ℝ) (βStarCommon : Fin m → ℝ) (βStarRare : ℝ)
    (k : ℕ) (ω : Ω) :
    commonBlockIterate A 0 q I J ε βStarCommon βStarRare k ω = (0, 0) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hu : commonStep q 0 A = 0 := by cases A <;> simp
      ext j
      · rw [commonBlockIterate_succ_fst, hu, ih]; simp
      · rw [commonBlockIterate_succ_snd, ih]; simp

/-- Rare-subgroup excess prediction risk for the `m`-common-feature model. -/
noncomputable def commonBlockRareRisk {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m : ℕ}
    (A : FeatureScaling) (α q : ℝ) (I : ℕ → Ω → Fin m → ℝ) (J ε : ℕ → Ω → ℝ)
    (ITest : Ω → Fin m → ℝ) (JTest : Ω → ℝ) (βStarCommon : Fin m → ℝ) (βStarRare : ℝ)
    (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ∫ ω,
    ((∑ j : Fin m, (ITest ω j - 1 / 2) *
        ((commonBlockIterate A α q I J ε βStarCommon βStarRare k ω).1 j - βStarCommon j)) +
      (JTest ω - q) *
        ((commonBlockIterate A α q I J ε βStarCommon βStarRare k ω).2 - βStarRare)) ^ 2
    ∂(P[|{ω | JTest ω = 1}])

lemma commonBlockRareRisk_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m : ℕ}
    (A : FeatureScaling) (α q : ℝ) (I : ℕ → Ω → Fin m → ℝ) (J ε : ℕ → Ω → ℝ)
    (ITest : Ω → Fin m → ℝ) (JTest : Ω → ℝ) (βStarCommon : Fin m → ℝ) (βStarRare : ℝ)
    (k : ℕ) :
    commonBlockRareRisk P A α q I J ε ITest JTest βStarCommon βStarRare k =
      (1 / 2 : ℝ) * ∫ ω,
        ((∑ j : Fin m, (ITest ω j - 1 / 2) *
            ((commonBlockIterate A α q I J ε βStarCommon βStarRare k ω).1 j - βStarCommon j)) +
          (JTest ω - q) *
            ((commonBlockIterate A α q I J ε βStarCommon βStarRare k ω).2 - βStarRare)) ^ 2
        ∂(P[|{ω | JTest ω = 1}]) := by rfl

lemma commonBlockRareRisk_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m : ℕ}
    (A : FeatureScaling) (α q : ℝ) (I : ℕ → Ω → Fin m → ℝ) (J ε : ℕ → Ω → ℝ)
    (ITest : Ω → Fin m → ℝ) (JTest : Ω → ℝ) (βStarCommon : Fin m → ℝ) (βStarRare : ℝ)
    (k : ℕ) :
    0 ≤ commonBlockRareRisk P A α q I J ε ITest JTest βStarCommon βStarRare k :=
  mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)

/-- Unrestricted oracle rare-subgroup risk `R_A*(M; m)` over `α ≥ 0` and `k ≤ M`. -/
noncomputable def commonBlockOracleRisk {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m : ℕ}
    (A : FeatureScaling) (q : ℝ) (I : ℕ → Ω → Fin m → ℝ) (J ε : ℕ → Ω → ℝ)
    (ITest : Ω → Fin m → ℝ) (JTest : Ω → ℝ) (βStarCommon : Fin m → ℝ) (βStarRare : ℝ)
    (M : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ α ≥ 0, ∃ k ≤ M,
    r = commonBlockRareRisk P A α q I J ε ITest JTest βStarCommon βStarRare k}

lemma commonBlockOracleRisk_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m : ℕ}
    (A : FeatureScaling) (q : ℝ) (I : ℕ → Ω → Fin m → ℝ) (J ε : ℕ → Ω → ℝ)
    (ITest : Ω → Fin m → ℝ) (JTest : Ω → ℝ) (βStarCommon : Fin m → ℝ) (βStarRare : ℝ)
    (M : ℕ) :
    commonBlockOracleRisk P A q I J ε ITest JTest βStarCommon βStarRare M =
      sInf {r : ℝ | ∃ α ≥ 0, ∃ k ≤ M,
        r = commonBlockRareRisk P A α q I J ε ITest JTest βStarCommon βStarRare k} := by rfl

/-- Mean-square-stable oracle rare-subgroup risk over `α ∈ [0, α_stab(m, A, q))` and `k ≤ M`
(`main.tex:1707-1718`). -/
noncomputable def commonBlockStableOracleRisk {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {m : ℕ} (A : FeatureScaling) (q : ℝ) (I : ℕ → Ω → Fin m → ℝ) (J ε : ℕ → Ω → ℝ)
    (ITest : Ω → Fin m → ℝ) (JTest : Ω → ℝ) (βStarCommon : Fin m → ℝ) (βStarRare : ℝ)
    (M : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ α ∈ Set.Ico (0 : ℝ) (commonBlockStabRate m A q), ∃ k ≤ M,
    r = commonBlockRareRisk P A α q I J ε ITest JTest βStarCommon βStarRare k}

lemma commonBlockStableOracleRisk_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m : ℕ}
    (A : FeatureScaling) (q : ℝ) (I : ℕ → Ω → Fin m → ℝ) (J ε : ℕ → Ω → ℝ)
    (ITest : Ω → Fin m → ℝ) (JTest : Ω → ℝ) (βStarCommon : Fin m → ℝ) (βStarRare : ℝ)
    (M : ℕ) :
    commonBlockStableOracleRisk P A q I J ε ITest JTest βStarCommon βStarRare M =
      sInf {r : ℝ | ∃ α ∈ Set.Ico (0 : ℝ) (commonBlockStabRate m A q), ∃ k ≤ M,
        r = commonBlockRareRisk P A α q I J ε ITest JTest βStarCommon βStarRare k} := by rfl

lemma commonBlockOracleRisk_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m : ℕ}
    (A : FeatureScaling) (q : ℝ) (I : ℕ → Ω → Fin m → ℝ) (J ε : ℕ → Ω → ℝ)
    (ITest : Ω → Fin m → ℝ) (JTest : Ω → ℝ) (βStarCommon : Fin m → ℝ) (βStarRare : ℝ)
    {M k : ℕ} {α : ℝ} (hα : 0 ≤ α) (hk : k ≤ M) :
    commonBlockOracleRisk P A q I J ε ITest JTest βStarCommon βStarRare M ≤
      commonBlockRareRisk P A α q I J ε ITest JTest βStarCommon βStarRare k :=
  csInf_le ⟨0, by rintro _ ⟨α', -, k', -, rfl⟩; exact commonBlockRareRisk_nonneg ..⟩
    ⟨α, hα, k, hk, rfl⟩

lemma le_commonBlockOracleRisk {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m : ℕ}
    (A : FeatureScaling) (q : ℝ) (I : ℕ → Ω → Fin m → ℝ) (J ε : ℕ → Ω → ℝ)
    (ITest : Ω → Fin m → ℝ) (JTest : Ω → ℝ) (βStarCommon : Fin m → ℝ) (βStarRare : ℝ)
    (M : ℕ) {c : ℝ}
    (hc : ∀ α ≥ 0, ∀ k ≤ M,
      c ≤ commonBlockRareRisk P A α q I J ε ITest JTest βStarCommon βStarRare k) :
    c ≤ commonBlockOracleRisk P A q I J ε ITest JTest βStarCommon βStarRare M :=
  le_csInf ⟨_, 0, le_rfl, 0, Nat.zero_le M, rfl⟩
    (by rintro _ ⟨α, hα, k, hk, rfl⟩; exact hc α hα k hk)

lemma commonBlockStableOracleRisk_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m : ℕ}
    (A : FeatureScaling) (q : ℝ) (I : ℕ → Ω → Fin m → ℝ) (J ε : ℕ → Ω → ℝ)
    (ITest : Ω → Fin m → ℝ) (JTest : Ω → ℝ) (βStarCommon : Fin m → ℝ) (βStarRare : ℝ)
    {M k : ℕ} {α : ℝ}
    (hα : α ∈ Set.Ico (0 : ℝ) (commonBlockStabRate m A q)) (hk : k ≤ M) :
    commonBlockStableOracleRisk P A q I J ε ITest JTest βStarCommon βStarRare M ≤
      commonBlockRareRisk P A α q I J ε ITest JTest βStarCommon βStarRare k :=
  csInf_le ⟨0, by rintro _ ⟨α', -, k', -, rfl⟩; exact commonBlockRareRisk_nonneg ..⟩
    ⟨α, hα, k, hk, rfl⟩

lemma le_commonBlockStableOracleRisk {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {m : ℕ}
    (A : FeatureScaling) (q : ℝ) (I : ℕ → Ω → Fin m → ℝ) (J ε : ℕ → Ω → ℝ)
    (ITest : Ω → Fin m → ℝ) (JTest : Ω → ℝ) (βStarCommon : Fin m → ℝ) (βStarRare : ℝ)
    (M : ℕ) {c : ℝ}
    (hc : ∀ α ∈ Set.Ico (0 : ℝ) (commonBlockStabRate m A q), ∀ k ≤ M,
      c ≤ commonBlockRareRisk P A α q I J ε ITest JTest βStarCommon βStarRare k) :
    c ≤ commonBlockStableOracleRisk P A q I J ε ITest JTest βStarCommon βStarRare M :=
  le_csInf ⟨_, 0, ⟨le_rfl, commonBlockStabRate_pos_uncond m A q⟩, 0, Nat.zero_le M, rfl⟩
    (by rintro _ ⟨α, hα, k, hk, rfl⟩; exact hc α hα k hk)

/-- Standing probabilistic assumptions for `m ≥ 1` independent balanced common features
`I_1, ..., I_m ~ Ber(1, 0, 1/2)`, independent rare feature `J ~ Ber(1, 0, q)` (`0 < q < 1/2`),
centered homoscedastic noise `ε`, fresh observations, and independent `(ITest, JTest)`. -/
structure IsCommonBlockSGD {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (m : ℕ) (I : ℕ → Ω → Fin m → ℝ) (J ε : ℕ → Ω → ℝ)
    (ITest : Ω → Fin m → ℝ) (JTest : Ω → ℝ) (q σSq : ℝ) : Prop where
  /-- At least one common feature `1 ≤ m`. -/
  hm_pos : 1 ≤ m
  /-- Positive rare-feature prevalence `0 < q`. -/
  hq_pos : 0 < q
  /-- Rare-feature prevalence below one half `q < 1/2`. -/
  hq_lt : q < 1 / 2
  /-- Nonnegative observation-noise variance `0 ≤ σSq`. -/
  hσSq_nonneg : 0 ≤ σSq
  /-- Measurability of common training feature blocks. -/
  measurable_I : ∀ k, Measurable (I k)
  /-- Measurability of rare training features. -/
  measurable_J : ∀ k, Measurable (J k)
  /-- Measurability of observation noise. -/
  measurable_ε : ∀ k, Measurable (ε k)
  /-- Measurability of the test common feature block. -/
  measurable_ITest : Measurable ITest
  /-- Measurability of the test rare feature. -/
  measurable_JTest : Measurable JTest
  /-- Each common training feature has law `Ber(1, 0, 1/2)`. -/
  hasLaw_I : ∀ k (j : Fin m), HasLaw (fun ω ↦ I k ω j)
    (bernoulliMeasure (1 : ℝ) (0 : ℝ) ⟨1 / 2, by norm_num, by norm_num⟩) P
  /-- Each rare training feature has law `Ber(1, 0, q)`. -/
  hasLaw_J : ∀ k, HasLaw (J k)
    (bernoulliMeasure (1 : ℝ) (0 : ℝ) ⟨q, hq_pos.le, by linarith⟩) P
  /-- Within each observation `k`, `(I_{k,0}, ..., I_{k,m-1}, J_k)` are mutually independent. -/
  indep_IJ : ∀ k, iIndepFun (Sum.elim (fun j ω ↦ I k ω j) (fun _ : Unit ↦ J k)) P
  /-- Square-integrability of observation noise at each update. -/
  memLp_ε : ∀ k, MemLp (ε k) 2 P
  /-- Conditional mean-zero noise `E[ε_k | x_k] = 0`. -/
  condExp_ε : ∀ k,
    P[ε k | MeasurableSpace.comap (centeredBlockFeature q I J k) inferInstance] =ᵐ[P] 0
  /-- Conditional homoscedastic noise second moment `E[ε_k² | x_k] = σSq`. -/
  condExp_ε_sq : ∀ k,
    P[(fun ω ↦ (ε k ω) ^ 2) |
      MeasurableSpace.comap (centeredBlockFeature q I J k) inferInstance] =ᵐ[P] fun _ ↦ σSq
  /-- Fresh independent observations across updates `k ∈ ℕ`. -/
  indep_obs : iIndepFun (fun k ω ↦ (I k ω, J k ω, ε k ω)) P
  /-- Each test common feature has law `Ber(1, 0, 1/2)`. -/
  hasLaw_ITest : ∀ j : Fin m, HasLaw (fun ω ↦ ITest ω j)
    (bernoulliMeasure (1 : ℝ) (0 : ℝ) ⟨1 / 2, by norm_num, by norm_num⟩) P
  /-- Test rare feature has law `Ber(1, 0, q)`. -/
  hasLaw_JTest : HasLaw JTest
    (bernoulliMeasure (1 : ℝ) (0 : ℝ) ⟨q, hq_pos.le, by linarith⟩) P
  /-- Test features `(ITest_0, ..., ITest_{m-1}, JTest)` are mutually independent. -/
  indep_test : iIndepFun (Sum.elim (fun j ω ↦ ITest ω j) (fun _ : Unit ↦ JTest)) P
  /-- Test feature tuple is independent of the entire training stream. -/
  indep_test_train : IndepFun (fun ω ↦ (ITest ω, JTest ω))
    (fun ω k ↦ (I k ω, J k ω, ε k ω)) P

end CommonBlockDefs

/-! ### 2. Bernoulli Helpers & Concrete Realization via `Measure.infinitePi` -/

section Realization

lemma ae_zero_or_one_of_hasLaw_bern {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {p : unitInterval} (hX : HasLaw X (bernoulliMeasure (1 : ℝ) 0 p) P) :
    ∀ᵐ ω ∂P, X ω = 1 ∨ X ω = 0 := by
  have hs : MeasurableSet ({0, 1} : Set ℝ)ᶜ := ((measurableSet_singleton (1 : ℝ)).insert 0).compl
  have hset : {x : ℝ | ¬(x = 1 ∨ x = 0)} = ({0, 1} : Set ℝ)ᶜ := by ext x; simp [or_comm]
  refine ae_iff.mpr ?_
  calc P {ω | ¬(X ω = 1 ∨ X ω = 0)}
      = bernoulliMeasure (1 : ℝ) 0 p {x | ¬(x = 1 ∨ x = 0)} := hX.measure_eq (hset ▸ hs)
    _ = 0 := by
        rw [hset]; exact bernoulliMeasure_apply_of_notMem_of_notMem p hs (by simp) (by simp)

lemma integral_comp_bern {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {p : unitInterval} (hX : HasLaw X (bernoulliMeasure (1 : ℝ) 0 p) P)
    (f : ℝ → ℝ) (hf : Measurable f) :
    ∫ ω, f (X ω) ∂P = (p : ℝ) * f 1 + (1 - (p : ℝ)) * f 0 := by
  have hcomp := hX.integral_comp hf.aestronglyMeasurable
  dsimp [Function.comp_def] at hcomp; rw [hcomp, integral_bernoulliMeasure]; simp [smul_eq_mul]

lemma measurable_centeredBlockFeature {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {I : ℕ → Ω → Fin m → ℝ} {J : ℕ → Ω → ℝ}
    (hI : ∀ k, Measurable (I k)) (hJ : ∀ k, Measurable (J k)) (q : ℝ) (k : ℕ) :
    Measurable (centeredBlockFeature q I J k) :=
  (measurable_pi_iff.mpr fun j ↦ ((measurable_pi_apply j).comp (hI k)).sub_const _).prodMk
    ((hJ k).sub_const _)

/-- Explicit construction of a probability space and fresh-observation stream satisfying
`IsCommonBlockSGD` for every `m ≥ 1`, `0 < q < 1/2`, and `0 ≤ σSq`. -/
theorem exists_isCommonBlockSGD {m : ℕ} (hm : 1 ≤ m) {q σSq : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1 / 2) (hσ : 0 ≤ σSq) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (I : ℕ → Ω → Fin m → ℝ) (J ε : ℕ → Ω → ℝ) (ITest : Ω → Fin m → ℝ) (JTest : Ω → ℝ),
      IsCommonBlockSGD P m I J ε ITest JTest q σSq := by
  let pHalf : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let pRare : unitInterval := ⟨q, hq0.le, by linarith⟩
  let μI := bernoulliMeasure (1 : ℝ) 0 pHalf
  let μJ := bernoulliMeasure (1 : ℝ) 0 pRare
  let με := bernoulliMeasure (Real.sqrt σSq) (-Real.sqrt σSq) pHalf
  let μCoord : Fin m ⊕ Unit → Measure ℝ := Sum.elim (fun _ ↦ μI) (fun _ ↦ μJ)
  have hProbCoord : ∀ x : Fin m ⊕ Unit, IsProbabilityMeasure (μCoord x) := fun x ↦ by
    cases x <;> dsimp [μCoord] <;> infer_instance
  let μFeat : Measure (Fin m ⊕ Unit → ℝ) := Measure.pi μCoord
  have hProbFeat : IsProbabilityMeasure μFeat := Measure.pi.instIsProbabilityMeasure μCoord
  let μStep := μFeat.prod με
  have hProbStep : IsProbabilityMeasure μStep := by infer_instance
  let Ω := Option ℕ → (Fin m ⊕ Unit → ℝ) × ℝ
  let P : Measure Ω := Measure.infinitePi (fun _ : Option ℕ ↦ μStep)
  have hProbP : IsProbabilityMeasure P := by infer_instance
  let I : ℕ → Ω → Fin m → ℝ := fun k ω j ↦ (ω (some k)).1 (Sum.inl j)
  let J : ℕ → Ω → ℝ := fun k ω ↦ (ω (some k)).1 (Sum.inr ())
  let ε : ℕ → Ω → ℝ := fun k ω ↦ (ω (some k)).2
  let ITest : Ω → Fin m → ℝ := fun ω j ↦ (ω none).1 (Sum.inl j)
  let JTest : Ω → ℝ := fun ω ↦ (ω none).1 (Sum.inr ())
  have hEval : ∀ idx : Option ℕ, HasLaw (fun ω : Ω ↦ ω idx) μStep P := fun idx ↦
    ⟨(measurable_pi_apply idx).aemeasurable, Measure.infinitePi_map_eval _ idx⟩
  have hFeat : ∀ idx : Option ℕ, HasLaw (fun ω : Ω ↦ (ω idx).1) μFeat P := fun idx ↦
    measurePreserving_fst.comp_hasLaw (hEval idx)
  have hEps : ∀ k : ℕ, HasLaw (ε k) με P := fun k ↦
    measurePreserving_snd.comp_hasLaw (hEval (some k))
  have hmI : ∀ k, Measurable (I k) := fun k ↦ measurable_pi_iff.mpr fun j ↦
    (measurable_pi_apply (Sum.inl j)).comp (measurable_fst.comp (measurable_pi_apply (some k)))
  have hmJ : ∀ k, Measurable (J k) := fun k ↦
    (measurable_pi_apply (Sum.inr ())).comp (measurable_fst.comp (measurable_pi_apply (some k)))
  have hmε : ∀ k, Measurable (ε k) := fun k ↦ measurable_snd.comp (measurable_pi_apply (some k))
  have hmITest : Measurable ITest := measurable_pi_iff.mpr fun j ↦
    (measurable_pi_apply (Sum.inl j)).comp (measurable_fst.comp (measurable_pi_apply none))
  have hmJTest : Measurable JTest :=
    (measurable_pi_apply (Sum.inr ())).comp (measurable_fst.comp (measurable_pi_apply none))
  have hCoordLaw : ∀ idx : Option ℕ, ∀ x : Fin m ⊕ Unit,
      HasLaw (fun ω : Ω ↦ (ω idx).1 x) (μCoord x) P := fun idx x ↦
    (measurePreserving_eval μCoord x).comp_hasLaw (hFeat idx)
  have hMeasFeat := measurable_centeredBlockFeature hmI hmJ q
  have hIndepFN : ∀ k : ℕ, IndepFun (centeredBlockFeature q I J k) (ε k) P := fun k ↦ by
    have h1 : IndepFun (fun ω : Ω ↦ (ω (some k)).1) (ε k) P :=
      (indepFun_iff_hasLaw_prodMk_prod (hFeat (some k)) (hEps k)).mpr (hEval (some k))
    let φ : (Fin m ⊕ Unit → ℝ) → (Fin m → ℝ) × ℝ :=
      fun z ↦ (fun j ↦ z (Sum.inl j) - 1 / 2, z (Sum.inr ()) - q)
    have hφ : Measurable φ :=
      (measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply (Sum.inl j)).sub_const _).prodMk
        ((measurable_pi_apply (Sum.inr ())).sub_const _)
    have hcomp : φ ∘ (fun ω : Ω ↦ (ω (some k)).1) = centeredBlockFeature q I J k := by
      ext ω j <;> simp [φ, centeredBlockFeature, centeredCommonFeature, I, J]
    rw [← hcomp]; exact h1.comp hφ measurable_id
  refine ⟨Ω, inferInstance, P, hProbP, I, J, ε, ITest, JTest, ?_⟩
  refine
    { hm_pos := hm, hq_pos := hq0, hq_lt := hq1, hσSq_nonneg := hσ
      measurable_I := hmI, measurable_J := hmJ, measurable_ε := hmε
      measurable_ITest := hmITest, measurable_JTest := hmJTest
      hasLaw_I := fun k j ↦ hCoordLaw (some k) (Sum.inl j)
      hasLaw_J := fun k ↦ hCoordLaw (some k) (Sum.inr ())
      indep_IJ := fun k ↦ by
        let X : Fin m ⊕ Unit → Ω → ℝ := Sum.elim (fun j ω ↦ I k ω j) (fun _ : Unit ↦ J k)
        have hX : ∀ x, HasLaw (X x) (μCoord x) P := fun x ↦ by
          cases x with
          | inl j => exact hCoordLaw (some k) (Sum.inl j)
          | inr u => cases u; exact hCoordLaw (some k) (Sum.inr ())
        rw [iIndepFun_iff_hasLaw_pi_pi hX]
        have heq : (fun ω x ↦ X x ω) = fun ω : Ω ↦ (ω (some k)).1 := by
          ext ω x; cases x <;> rfl
        rw [heq]; exact hFeat (some k)
      memLp_ε := fun k ↦ by
        rw [memLp_two_iff_integrable_sq (hmε k).aestronglyMeasurable]
        exact (hEps k).integrable_comp (integrable_bernoulliMeasure _ _ _ fun x : ℝ ↦ x ^ 2)
      condExp_ε := fun k ↦ by
        have hce := MeasureTheory.condExp_indep_eq (hmε k).comap_le (hMeasFeat k).comap_le
          (Measurable.of_comap_le le_rfl).stronglyMeasurable (hIndepFN k).symm
        have hint : ∫ ω, ε k ω ∂P = 0 := by
          rw [(hEps k).integral_eq, integral_bernoulliMeasure]
          simp only [smul_eq_mul, pHalf]; norm_num
        filter_upwards [hce] with ω hω; rw [hω, hint]; rfl
      condExp_ε_sq := fun k ↦ by
        have hce := MeasureTheory.condExp_indep_eq ((hmε k).pow_const 2).comap_le
          (hMeasFeat k).comap_le (Measurable.of_comap_le le_rfl).stronglyMeasurable
          ((hIndepFN k).comp measurable_id (by fun_prop : Measurable fun x : ℝ ↦ x ^ 2)).symm
        have hint : ∫ ω, ε k ω ^ 2 ∂P = σSq := by
          have hcomp := (hEps k).integral_comp (f := fun x : ℝ ↦ x ^ 2)
            (by fun_prop : Continuous fun x : ℝ ↦ x ^ 2).aestronglyMeasurable
          dsimp [Function.comp_def] at hcomp; rw [hcomp, integral_bernoulliMeasure]
          simp only [smul_eq_mul, pHalf, neg_sq, Real.sq_sqrt hσ]; ring
        filter_upwards [hce] with ω hω; rw [hω, hint]
      indep_obs := ((TauCeti.Probability.iIndepFun_eval_infinitePi
        (fun _ : Option ℕ ↦ μStep)).precomp (Option.some_injective (α := ℕ))).comp
        (fun _ z ↦ (fun j ↦ z.1 (Sum.inl j), z.1 (Sum.inr ()), z.2))
        (fun _ ↦ (measurable_pi_iff.mpr fun j ↦
          (measurable_pi_apply (Sum.inl j)).comp measurable_fst).prodMk
          (((measurable_pi_apply (Sum.inr ())).comp measurable_fst).prodMk measurable_snd))
      hasLaw_ITest := fun j ↦ hCoordLaw none (Sum.inl j)
      hasLaw_JTest := hCoordLaw none (Sum.inr ())
      indep_test := by
        let X : Fin m ⊕ Unit → Ω → ℝ := Sum.elim (fun j ω ↦ ITest ω j) (fun _ : Unit ↦ JTest)
        have hX : ∀ x, HasLaw (X x) (μCoord x) P := fun x ↦ by
          cases x with
          | inl j => exact hCoordLaw none (Sum.inl j)
          | inr u => cases u; exact hCoordLaw none (Sum.inr ())
        rw [iIndepFun_iff_hasLaw_pi_pi hX]
        have heq : (fun ω x ↦ X x ω) = fun ω : Ω ↦ (ω none).1 := by
          ext ω x; cases x <;> rfl
        rw [heq]; exact hFeat none
      indep_test_train := by
        let S : Set (Option ℕ) := {none}
        let T : Set (Option ℕ) := Set.range Option.some
        have hST : Disjoint S T := by
          rw [Set.disjoint_singleton_left]; rintro ⟨k, hk⟩; cases hk
        have hφ : Measurable (fun z : (i : S) → (Fin m ⊕ Unit → ℝ) × ℝ ↦
            (fun j ↦ (z ⟨none, rfl⟩).1 (Sum.inl j), (z ⟨none, rfl⟩).1 (Sum.inr ()))) := by
          have hev : Measurable (fun z : (i : S) → (Fin m ⊕ Unit → ℝ) × ℝ ↦ z ⟨none, rfl⟩) :=
            measurable_pi_apply _
          exact (measurable_pi_iff.mpr fun j ↦
            (measurable_pi_apply (Sum.inl j)).comp (measurable_fst.comp hev)).prodMk
            ((measurable_pi_apply (Sum.inr ())).comp (measurable_fst.comp hev))
        have hψ : Measurable (fun z : (i : T) → (Fin m ⊕ Unit → ℝ) × ℝ ↦ fun k : ℕ ↦
            (fun j ↦ (z ⟨some k, k, rfl⟩).1 (Sum.inl j),
              (z ⟨some k, k, rfl⟩).1 (Sum.inr ()), (z ⟨some k, k, rfl⟩).2)) := by
          rw [measurable_pi_iff]; intro k
          have hev : Measurable (fun z : (i : T) → (Fin m ⊕ Unit → ℝ) × ℝ ↦
              z ⟨some k, k, rfl⟩) := measurable_pi_apply _
          exact (measurable_pi_iff.mpr fun j ↦
            (measurable_pi_apply (Sum.inl j)).comp (measurable_fst.comp hev)).prodMk
            (((measurable_pi_apply (Sum.inr ())).comp (measurable_fst.comp hev)).prodMk
              (measurable_snd.comp hev))
        exact (TauCeti.Probability.indepFun_domRestrict_infinitePi
          (fun _ : Option ℕ ↦ μStep) hST).comp hφ hψ }

end Realization

/-! ### 3. Deterministic Common-Block Recurrence & Dimension Monotonicity -/

section DeterministicCommonBlock

/-- Exact scalar moment recurrence `(G_k, H_k)` (`eq:common-block-moments`) for `m` common
features, initial squared common norm `s = ∑ j, (β*_j)²`, rare squared signal `r = (β*_R)²`. -/
noncomputable def commonBlockMomentPair (m : ℕ) (A : FeatureScaling) (q σSq s r α : ℝ) :
    ℕ → ℝ × ℝ
  | 0 => (s / 4, r)
  | k + 1 =>
      let (Gk, Hk) := commonBlockMomentPair m A q σSq s r α k
      let b := rareVar q
      let u := commonStep q α A
      ((1 - 2 * u + m * u ^ 2) * Gk + m * u ^ 2 * (b * Hk + σSq),
        rareDiagMultiplier b α * Hk + b * α ^ 2 * (Gk + σSq))

@[simp]
lemma commonBlockMomentPair_zero (m : ℕ) (A : FeatureScaling) (q σSq s r α : ℝ) :
    commonBlockMomentPair m A q σSq s r α 0 = (s / 4, r) := by rfl

lemma commonBlockMomentPair_succ (m : ℕ) (A : FeatureScaling) (q σSq s r α : ℝ) (k : ℕ) :
    commonBlockMomentPair m A q σSq s r α (k + 1) =
      ((1 - 2 * commonStep q α A + m * (commonStep q α A) ^ 2) *
          (commonBlockMomentPair m A q σSq s r α k).1 +
          m * (commonStep q α A) ^ 2 *
            (rareVar q * (commonBlockMomentPair m A q σSq s r α k).2 + σSq),
        rareDiagMultiplier (rareVar q) α * (commonBlockMomentPair m A q σSq s r α k).2 +
          rareVar q * α ^ 2 * ((commonBlockMomentPair m A q σSq s r α k).1 + σSq)) := by rfl

/-- Exact deterministic rare-subgroup risk `(G_k + (1 - q)² H_k) / 2` for `m` common features. -/
noncomputable def commonBlockDeterministicRisk (m : ℕ) (A : FeatureScaling)
    (q σSq s r α : ℝ) (k : ℕ) : ℝ :=
  ((commonBlockMomentPair m A q σSq s r α k).1 +
    rareWeight q * (commonBlockMomentPair m A q σSq s r α k).2) / 2

lemma commonBlockDeterministicRisk_def (m : ℕ) (A : FeatureScaling)
    (q σSq s r α : ℝ) (k : ℕ) :
    commonBlockDeterministicRisk m A q σSq s r α k =
      ((commonBlockMomentPair m A q σSq s r α k).1 +
        rareWeight q * (commonBlockMomentPair m A q σSq s r α k).2) / 2 := by rfl

lemma commonBlockMomentPair_one_eq (A : FeatureScaling) (q σSq s r α : ℝ) (k : ℕ) :
    commonBlockMomentPair 1 A q σSq s r α k = rescaledMomentPair A q σSq s r α k := by
  induction k with
  | zero => rw [commonBlockMomentPair_zero, rescaledMomentPair_zero]
  | succ k ih =>
      rw [commonBlockMomentPair_succ, rescaledMomentPair_succ, ih]
      simp only [Prod.ext_iff, Nat.cast_one, one_mul]; exact ⟨by ring, trivial⟩

lemma commonBlockDeterministicRisk_one_eq (A : FeatureScaling) (q σSq s r α : ℝ) (k : ℕ) :
    commonBlockDeterministicRisk 1 A q σSq s r α k = deterministicRareRisk A q σSq s r α k := by
  rw [commonBlockDeterministicRisk_def, deterministicRareRisk_def, commonBlockMomentPair_one_eq]

lemma commonBlockMomentPair_nonneg {m : ℕ} (hm : 1 ≤ m) (A : FeatureScaling) {q σSq s r : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hσ : 0 ≤ σSq) (hs : 0 ≤ s) (hr : 0 ≤ r) (α : ℝ) (k : ℕ) :
    0 ≤ (commonBlockMomentPair m A q σSq s r α k).1 ∧
      0 ≤ (commonBlockMomentPair m A q σSq s r α k).2 := by
  have hb0 : 0 ≤ rareVar q := by rw [rareVar_def]; exact mul_nonneg hq0 (sub_nonneg.mpr hq1)
  have hD : 0 ≤ rareDiagMultiplier (rareVar q) α :=
    rareDiagMultiplier_nonneg hb0 (rareVar_le_quarter q) α
  have hm_sub : 0 ≤ (m : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hm)
  have hc0 : 0 ≤ 1 - 2 * commonStep q α A + m * (commonStep q α A) ^ 2 := by
    rw [show 1 - 2 * commonStep q α A + (m : ℝ) * (commonStep q α A) ^ 2 =
      (1 - commonStep q α A) ^ 2 + ((m : ℝ) - 1) * (commonStep q α A) ^ 2 from by ring]
    positivity
  induction k with
  | zero => simp [commonBlockMomentPair_zero]; constructor <;> linarith
  | succ k ih =>
      rcases ih with ⟨ih1, ih2⟩
      rw [commonBlockMomentPair_succ]; exact ⟨by dsimp; positivity, by dsimp; positivity⟩

lemma commonBlockMomentPair_mono_dim {m₁ m₂ : ℕ} (hm1 : 1 ≤ m₁) (hm : m₁ ≤ m₂)
    (A : FeatureScaling) {q σSq s r : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hσ : 0 ≤ σSq) (hs : 0 ≤ s) (hr : 0 ≤ r) (α : ℝ) (k : ℕ) :
    (commonBlockMomentPair m₁ A q σSq s r α k).1 ≤
        (commonBlockMomentPair m₂ A q σSq s r α k).1 ∧
      (commonBlockMomentPair m₁ A q σSq s r α k).2 ≤
        (commonBlockMomentPair m₂ A q σSq s r α k).2 := by
  have hb0 : 0 ≤ rareVar q := by rw [rareVar_def]; exact mul_nonneg hq0 (sub_nonneg.mpr hq1)
  have hD : 0 ≤ rareDiagMultiplier (rareVar q) α :=
    rareDiagMultiplier_nonneg hb0 (rareVar_le_quarter q) α
  have hm_le : (m₁ : ℝ) ≤ m₂ := by exact_mod_cast hm
  have hm1_sub : 0 ≤ (m₁ : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hm1)
  have hc0 : 0 ≤ 1 - 2 * commonStep q α A + m₁ * (commonStep q α A) ^ 2 := by
    rw [show 1 - 2 * commonStep q α A + (m₁ : ℝ) * (commonStep q α A) ^ 2 =
      (1 - commonStep q α A) ^ 2 + ((m₁ : ℝ) - 1) * (commonStep q α A) ^ 2 from by ring]
    positivity
  induction k with
  | zero => simp [commonBlockMomentPair_zero]
  | succ k ih =>
      have hnn1 := commonBlockMomentPair_nonneg hm1 A hq0 hq1 hσ hs hr α k
      rw [commonBlockMomentPair_succ, commonBlockMomentPair_succ]
      refine ⟨add_le_add ?_ ?_, add_le_add (mul_le_mul_of_nonneg_left ih.2 hD)
        (mul_le_mul_of_nonneg_left (add_le_add ih.1 le_rfl) (mul_nonneg hb0 (sq_nonneg _)))⟩
      · exact mul_le_mul (by nlinarith [sq_nonneg (commonStep q α A)]) ih.1 hnn1.1
          (by nlinarith [sq_nonneg (commonStep q α A)])
      · exact mul_le_mul (mul_le_mul_of_nonneg_right hm_le (sq_nonneg _))
          (add_le_add (mul_le_mul_of_nonneg_left ih.2 hb0) le_rfl)
          (add_nonneg (mul_nonneg hb0 hnn1.2) hσ) (by positivity)

lemma commonBlockDeterministicRisk_mono_dim {m₁ m₂ : ℕ} (hm1 : 1 ≤ m₁) (hm : m₁ ≤ m₂)
    (A : FeatureScaling) {q σSq s r : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hσ : 0 ≤ σSq) (hs : 0 ≤ s) (hr : 0 ≤ r) (α : ℝ) (k : ℕ) :
    commonBlockDeterministicRisk m₁ A q σSq s r α k ≤
      commonBlockDeterministicRisk m₂ A q σSq s r α k := by
  rw [commonBlockDeterministicRisk_def, commonBlockDeterministicRisk_def]
  have hmono := commonBlockMomentPair_mono_dim hm1 hm A hq0 hq1 hσ hs hr α k
  linarith [hmono.1, mul_le_mul_of_nonneg_left hmono.2 (rareWeight_nonneg q)]

end DeterministicCommonBlock

end Papers.arxiv_2610_16845
