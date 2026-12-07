module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Sokolov, Laurent Condat, Peter
   Richtárik, "SILAGE: Memory-Efficient, Full-Gradient-Free Nonconvex Optimization for Nested
   Finite Sums", arXiv:2606.15832 (v2), https://arxiv.org/abs/2606.15832v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2606_15832.Algorithms

/-!
# Trajectory Laws, Natural Filtrations, and Conditional Step Bridges

Single-step `PMF`s, canonical `Measure.infinitePi` trajectory probability measures, natural
filtrations (`Filtration.natural`), independent-step conditional expectation evaluation bridges,
and uniform output laws for `arXiv:2606.15832v2` under standard Lean axioms.

## Main declarations

* Step laws, trajectory measures, and uniform output measures: `card_anchoredSubset`,
  `sum_anchoredSubset`, `alg1StepPMF`, `alg1TrajMeasure`, `alg1OutMeasure`, `alg1OutX`,
  `integral_alg1OutMeasure`, `alg2StepPMF`, `alg2TrajMeasure`, `alg2OutMeasure`, `alg2OutX`,
  `integral_alg2OutMeasure`.
* Natural filtrations and one-step conditional expectation bridges: `alg1Filtration`,
  `alg2Filtration`, `integrable_alg1Iter`, `integrable_alg2Iter`, `integrable_alg1Step`,
  `integrable_alg2Step`, `condExp_alg1Step`, `condExp_alg2Step`.

## Source correspondence

From `arXiv_SILAGE.tex` (`arXiv:2606.15832v2`):
* `\label{algsilage1}`, `\label{theo:silage_pl}`: `alg1StepPMF`,
  `alg1TrajMeasure`, `alg1Filtration`, `alg1OutMeasure`, `alg1OutX`, `integral_alg1OutMeasure`,
  `condExp_alg1Step`.
* `\label{algsilage2a}`, `\label{theo:silage_pl_ngtm}`: `card_anchoredSubset`,
  `sum_anchoredSubset`, `alg2StepPMF`, `alg2TrajMeasure`, `alg2Filtration`, `alg2OutMeasure`,
  `alg2OutX`, `integral_alg2OutMeasure`, `condExp_alg2Step`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_15832

open Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Single-step `PMF`s, trajectory `Measure.infinitePi`, and uniform output laws -/

private lemma sum_uniformFintypeWeight {α : Type*} [Fintype α] (hcard : 0 < Fintype.card α) :
    ∑ _ : α, (Fintype.card α : ℝ≥0∞)⁻¹ = 1 := by
  have h0 : (Fintype.card α : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hcard.ne'
  have htop : (Fintype.card α : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  simp [Finset.sum_const, nsmul_eq_mul, ENNReal.mul_inv_cancel h0 htop]

/-- Cardinality of `AnchoredSubset n b_grp` equals `n * Nat.choose (n - 1) (b_grp - 1)`. -/
theorem card_anchoredSubset {n b_grp : ℕ} :
    Fintype.card (AnchoredSubset n b_grp) = n * Nat.choose (n - 1) (b_grp - 1) := by
  let e : AnchoredSubset n b_grp ≃
      (i : Fin n) × { Ω : Finset (Fin n) // Ω ∈ (Finset.univ.erase i).powersetCard (b_grp - 1) } :=
    { toFun := fun s ↦ ⟨s.1.1, ⟨s.1.2, s.2⟩⟩
      invFun := fun s ↦ ⟨(s.1, s.2.1), s.2.2⟩
      left_inv := fun s ↦ by cases s; rfl
      right_inv := fun s ↦ by rcases s with ⟨i, ⟨Ω, hΩ⟩⟩; rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  calc
    (∑ i : Fin n,
        Fintype.card ↥((Finset.univ.erase i).powersetCard (b_grp - 1))) =
        ∑ _ : Fin n, Nat.choose (n - 1) (b_grp - 1) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fintype.card_coe, Finset.card_powersetCard,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    _ = n * Nat.choose (n - 1) (b_grp - 1) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Sum decomposition over `AnchoredSubset n b_grp` into outer anchor sum and inner subset sum. -/
theorem sum_anchoredSubset {n b_grp : ℕ} {E : Type*} [AddCommMonoid E]
    (Φ : Fin n → Finset (Fin n) → E) :
    ∑ u : AnchoredSubset n b_grp, Φ u.1.1 u.1.2 =
      ∑ i : Fin n, ∑ Ω ∈ (Finset.univ.erase i).powersetCard (b_grp - 1), Φ i Ω := by
  let e : AnchoredSubset n b_grp ≃
      (i : Fin n) × { Ω : Finset (Fin n) // Ω ∈ (Finset.univ.erase i).powersetCard (b_grp - 1) } :=
    { toFun := fun s ↦ ⟨s.1.1, ⟨s.1.2, s.2⟩⟩
      invFun := fun s ↦ ⟨(s.1, s.2.1), s.2.2⟩
      left_inv := fun s ↦ by cases s; rfl
      right_inv := fun s ↦ by rcases s with ⟨i, ⟨Ω, hΩ⟩⟩; rfl }
  have he : ∑ u : AnchoredSubset n b_grp, Φ u.1.1 u.1.2 =
      ∑ s : (i : Fin n) ×
        { Ω : Finset (Fin n) // Ω ∈ (Finset.univ.erase i).powersetCard (b_grp - 1) },
        Φ s.1 s.2.1 :=
    Fintype.sum_equiv e (fun u ↦ Φ u.1.1 u.1.2) (fun s ↦ Φ s.1 s.2.1) (fun _ ↦ rfl)
  rw [he, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact Finset.sum_coe_sort ((Finset.univ.erase i).powersetCard (b_grp - 1)) (Φ i)

private lemma sum_alg1StepWeight {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ s : Alg1StepDraw n m,
      (if s.1 = true then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) *
        ((n : ℝ≥0∞)⁻¹ * ((m : ℝ≥0∞) ^ n)⁻¹) = 1 := by
  have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hntop : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
  have hm0 : (m : ℝ≥0∞) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr hm.ne')
  have hmtop : (m : ℝ≥0∞) ^ n ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top m)
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Fintype.sum_bool, ↓reduceIte,
    Bool.false_eq_true]
  have hcancel : ∀ q : ℝ≥0∞,
      (n : ℝ≥0∞) * ((m : ℝ≥0∞) ^ n * (q * ((n : ℝ≥0∞)⁻¹ * ((m : ℝ≥0∞) ^ n)⁻¹))) = q := by
    intro q
    calc (n : ℝ≥0∞) * ((m : ℝ≥0∞) ^ n * (q * ((n : ℝ≥0∞)⁻¹ * ((m : ℝ≥0∞) ^ n)⁻¹)))
        = q * ((n : ℝ≥0∞) * (n : ℝ≥0∞)⁻¹) * (((m : ℝ≥0∞) ^ n) * ((m : ℝ≥0∞) ^ n)⁻¹) := by ring
      _ = q := by
        rw [ENNReal.mul_inv_cancel hn0 hntop, ENNReal.mul_inv_cancel hm0 hmtop, mul_one, mul_one]
  rw [hcancel, hcancel, ← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1), add_sub_cancel,
    ENNReal.ofReal_one]

/-- Single-step probability mass function for SILAGE (`m ≥ n` regime) with coin parameter
`p ∈ [0, 1]`, uniform anchor `i_anc ∈ Fin n`, and i.i.d. uniform sample indices `j_i ∈ Fin m`. -/
def alg1StepPMF {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    PMF (Alg1StepDraw n m) :=
  PMF.ofFintype
    (fun s ↦ (if s.1 = true then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) *
      ((n : ℝ≥0∞)⁻¹ * ((m : ℝ≥0∞) ^ n)⁻¹))
    (sum_alg1StepWeight hn hm hp0 hp1)

@[simp]
theorem alg1StepPMF_apply {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : Alg1StepDraw n m) :
    alg1StepPMF hn hm hp0 hp1 s =
      (if s.1 = true then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) *
        ((n : ℝ≥0∞)⁻¹ * ((m : ℝ≥0∞) ^ n)⁻¹) := by
  rfl

theorem toReal_alg1StepPMF_apply {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : Alg1StepDraw n m) :
    (alg1StepPMF hn hm hp0 hp1 s).toReal =
      (if s.1 = true then p else 1 - p) * ((n : ℝ)⁻¹ * ((m : ℝ) ^ n)⁻¹) := by
  rw [alg1StepPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  cases s.1
  · simp [ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]
  · simp [ENNReal.toReal_ofReal hp0]

/-- Canonical infinite-product trajectory probability measure on `ℕ → Alg1StepDraw n m`. -/
def alg1TrajMeasure {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Measure (ℕ → Alg1StepDraw n m) :=
  Measure.infinitePi (fun _ : ℕ ↦ (alg1StepPMF hn hm hp0 hp1).toMeasure)

theorem alg1TrajMeasure_def {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    alg1TrajMeasure hn hm hp0 hp1 =
      Measure.infinitePi (fun _ : ℕ ↦ (alg1StepPMF hn hm hp0 hp1).toMeasure) := by
  rfl

/-- The infinite-product trajectory law `alg1TrajMeasure` is a probability measure. -/
instance instIsProbabilityMeasureAlg1Traj {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (alg1TrajMeasure hn hm hp0 hp1) := by
  rw [alg1TrajMeasure_def]
  infer_instance

/-- Single-step probability mass function for SILAGE (`n > m` regime) with group batch size
`1 ≤ b_grp ≤ n`: uniform anchor `i_anc ∈ Fin n`, uniform subset `Ω` of size `b_grp - 1` in
`[n] \ {i_anc}`, and i.i.d. uniform sample indices `j_i ∈ Fin m`. -/
def alg2StepPMF {n m b_grp : ℕ} (hn : 0 < n) (hm : 0 < m) (hb1 : 1 ≤ b_grp) (hbn : b_grp ≤ n) :
    PMF (Alg2StepDraw n m b_grp) :=
  PMF.ofFintype (fun _ ↦ (Fintype.card (Alg2StepDraw n m b_grp) : ℝ≥0∞)⁻¹) <| by
    apply sum_uniformFintypeWeight
    rw [Fintype.card_prod, card_anchoredSubset, Fintype.card_fun]
    simp_rw [Fintype.card_fin]
    exact mul_pos (mul_pos hn (Nat.choose_pos (by omega))) (pow_pos hm n)

@[simp]
theorem alg2StepPMF_apply {n m b_grp : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hb1 : 1 ≤ b_grp) (hbn : b_grp ≤ n) (s : Alg2StepDraw n m b_grp) :
    alg2StepPMF hn hm hb1 hbn s =
      ((n * Nat.choose (n - 1) (b_grp - 1) * m ^ n : ℕ) : ℝ≥0∞)⁻¹ := by
  change (Fintype.card (Alg2StepDraw n m b_grp) : ℝ≥0∞)⁻¹ = _
  rw [Fintype.card_prod, card_anchoredSubset, Fintype.card_fun]
  simp_rw [Fintype.card_fin]

theorem toReal_alg2StepPMF_apply {n m b_grp : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hb1 : 1 ≤ b_grp) (hbn : b_grp ≤ n) (s : Alg2StepDraw n m b_grp) :
    (alg2StepPMF hn hm hb1 hbn s).toReal =
      ((n : ℝ) * (Nat.choose (n - 1) (b_grp - 1) : ℝ))⁻¹ * ((m : ℝ) ^ n)⁻¹ := by
  rw [alg2StepPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_pow, mul_inv]

/-- Canonical infinite-product trajectory probability measure on `ℕ → Alg2StepDraw n m b_grp`. -/
def alg2TrajMeasure {n m b_grp : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hb1 : 1 ≤ b_grp) (hbn : b_grp ≤ n) :
    Measure (ℕ → Alg2StepDraw n m b_grp) :=
  Measure.infinitePi (fun _ : ℕ ↦ (alg2StepPMF hn hm hb1 hbn).toMeasure)

theorem alg2TrajMeasure_def {n m b_grp : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hb1 : 1 ≤ b_grp) (hbn : b_grp ≤ n) :
    alg2TrajMeasure hn hm hb1 hbn =
      Measure.infinitePi (fun _ : ℕ ↦ (alg2StepPMF hn hm hb1 hbn).toMeasure) := by
  rfl

/-- The infinite-product trajectory law `alg2TrajMeasure` is a probability measure. -/
instance instIsProbabilityMeasureAlg2Traj {n m b_grp : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hb1 : 1 ≤ b_grp) (hbn : b_grp ≤ n) :
    IsProbabilityMeasure (alg2TrajMeasure hn hm hb1 hbn) := by
  rw [alg2TrajMeasure_def]
  infer_instance

/-- Uniform probability mass function on `Fin K` for `0 < K`. -/
def uniformFinPMF (K : ℕ) (hK : 0 < K) : PMF (Fin K) :=
  PMF.ofFintype
    (fun _ ↦ (K : ℝ≥0∞)⁻¹)
    (by
      simpa [Fintype.card_fin] using
        sum_uniformFintypeWeight (α := Fin K) (by simpa [Fintype.card_fin] using hK))

@[simp]
theorem uniformFinPMF_apply {K : ℕ} (hK : 0 < K) (t : Fin K) :
    uniformFinPMF K hK t = (K : ℝ≥0∞)⁻¹ := by
  rfl

/-- Joint probability law for SILAGE (`m ≥ n` regime) together with an independent uniform output
index in `Fin (T + 1)`. -/
def alg1OutMeasure {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (T : ℕ) :
    Measure ((ℕ → Alg1StepDraw n m) × Fin (T + 1)) :=
  (alg1TrajMeasure hn hm hp0 hp1).prod (uniformFinPMF (T + 1) (Nat.succ_pos T)).toMeasure

/-- The joint trajectory-and-output law `alg1OutMeasure` is a probability measure. -/
instance instIsProbabilityMeasureAlg1Out {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (T : ℕ) :
    IsProbabilityMeasure (alg1OutMeasure hn hm hp0 hp1 T) := by
  dsimp [alg1OutMeasure]
  infer_instance

/-- Uniformly sampled output iterate `x̃^T` from `{x^0, ..., x^T}` in the `m ≥ n` regime. -/
def alg1OutX {d n m : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (T : ℕ) (ω : (ℕ → Alg1StepDraw n m) × Fin (T + 1)) : EuclideanSpace ℝ (Fin d) :=
  alg1IterX fij γ x₀ g₀ ω.1 ω.2.1

@[simp]
theorem alg1OutX_apply {d n m : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (T : ℕ) (ω : (ℕ → Alg1StepDraw n m) × Fin (T + 1)) :
    alg1OutX fij γ x₀ g₀ T ω = alg1IterX fij γ x₀ g₀ ω.1 ω.2.1 := by
  rfl

/-- Joint probability law for SILAGE (`n > m` regime) together with an independent uniform output
index in `Fin (T + 1)`. -/
def alg2OutMeasure {n m b_grp : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hb1 : 1 ≤ b_grp) (hbn : b_grp ≤ n) (T : ℕ) :
    Measure ((ℕ → Alg2StepDraw n m b_grp) × Fin (T + 1)) :=
  (alg2TrajMeasure hn hm hb1 hbn).prod (uniformFinPMF (T + 1) (Nat.succ_pos T)).toMeasure

/-- The joint trajectory-and-output law `alg2OutMeasure` is a probability measure. -/
instance instIsProbabilityMeasureAlg2Out {n m b_grp : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hb1 : 1 ≤ b_grp) (hbn : b_grp ≤ n) (T : ℕ) :
    IsProbabilityMeasure (alg2OutMeasure hn hm hb1 hbn T) := by
  dsimp [alg2OutMeasure]
  infer_instance

/-- Uniformly sampled output iterate `x̃^T` from `{x^0, ..., x^T}` in the `n > m` regime. -/
def alg2OutX {d n m b_grp : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (T : ℕ) (ω : (ℕ → Alg2StepDraw n m b_grp) × Fin (T + 1)) : EuclideanSpace ℝ (Fin d) :=
  alg2IterX fij γ x₀ g₀ ω.1 ω.2.1

@[simp]
theorem alg2OutX_apply {d n m b_grp : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (T : ℕ) (ω : (ℕ → Alg2StepDraw n m b_grp) × Fin (T + 1)) :
    alg2OutX fij γ x₀ g₀ T ω = alg2IterX fij γ x₀ g₀ ω.1 ω.2.1 := by
  rfl

/-! ### Finite-prefix factorization, natural filtrations, and `condExp` step bridges -/

private lemma eq_sum_indicator_singleton {W A E : Type*} [Fintype A]
    [AddCommMonoid E] (g : A → E) (π : W → A) (w : W) :
    g (π w) = ∑ a : A, (π ⁻¹' {a}).indicator (fun _ ↦ g a) w := by
  classical
  rw [Finset.sum_eq_single (π w)]
  · simp [Set.indicator_of_mem]
  · intro a _ hne
    exact Set.indicator_of_notMem (fun (h : π w = a) ↦ hne h.symm) _
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma integrable_of_finite_factor {W A E : Type*} [MeasurableSpace W]
    [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup E] {μ : Measure W} [IsFiniteMeasure μ]
    (g : A → E) {π : W → A} (hπ : Measurable π) :
    Integrable (fun w ↦ g (π w)) μ := by
  classical
  cases nonempty_fintype A
  have heq : (fun w ↦ g (π w)) = fun w ↦ ∑ a : A, (π ⁻¹' {a}).indicator (fun _ ↦ g a) w :=
    funext (eq_sum_indicator_singleton g π)
  rw [heq]
  exact integrable_finsetSum Finset.univ fun a _ ↦
    (integrable_const (μ := μ) (g a)).indicator (hπ (measurableSet_singleton a))

private lemma stronglyMeasurable_of_finite_factor {W A E : Type*} {mW : MeasurableSpace W}
    [Finite A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [TopologicalSpace E] [AddCommMonoid E] [ContinuousAdd E]
    (g : A → E) {π : W → A} (hπ : Measurable[mW] π) :
    StronglyMeasurable[mW] (fun w ↦ g (π w)) := by
  classical
  cases nonempty_fintype A
  have heq : (fun w ↦ g (π w)) = ∑ a : A, (π ⁻¹' {a}).indicator (fun _ ↦ g a) := by
    ext w
    rw [Finset.sum_apply]
    exact eq_sum_indicator_singleton g π w
  rw [heq]
  exact Finset.stronglyMeasurable_sum _ fun a _ ↦
    (@stronglyMeasurable_const W E mW _ (g a)).indicator (hπ (measurableSet_singleton a))

private def extendFinPrefix {S : Type*} (s₀ : S) {K : ℕ}
    (h : Finset.range K → S) (k : ℕ) : S :=
  if hk : k ∈ Finset.range K then h ⟨k, hk⟩ else s₀

private lemma extendFinPrefix_restrict_eq {S : Type*} (s₀ : S) {K : ℕ}
    (ξ : ℕ → S) {k : ℕ} (hk : k < K) :
    extendFinPrefix s₀ ((Finset.range K).restrict ξ) k = ξ k := by
  have hmem : k ∈ Finset.range K := Finset.mem_range.mpr hk
  simp [extendFinPrefix, hmem]

/-- Expectation of any scalar observable `φ(x̃^T)` under `alg1OutMeasure` equals the uniform
average of `∫ ξ, φ(x^t(ξ))` over `t ∈ Finset.range (T + 1)`. -/
theorem integral_alg1OutMeasure {d n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (T : ℕ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ ω, φ (alg1OutX fij γ x₀ g₀ T ω) ∂(alg1OutMeasure hn hm hp0 hp1 T) =
      ((T : ℝ) + 1)⁻¹ * ∑ t ∈ Finset.range (T + 1),
        ∫ ξ, φ (alg1IterX fij γ x₀ g₀ ξ t) ∂(alg1TrajMeasure hn hm hp0 hp1) := by
  let s₀ : Alg1StepDraw n m := (false, ⟨0, hn⟩, fun _ ↦ ⟨0, hm⟩)
  let g : (Finset.range (T + 1) → Alg1StepDraw n m) × Fin (T + 1) → ℝ :=
    fun a ↦ φ (alg1IterX fij γ x₀ g₀ (extendFinPrefix s₀ a.1) a.2.1)
  let π : (ℕ → Alg1StepDraw n m) × Fin (T + 1) →
      (Finset.range (T + 1) → Alg1StepDraw n m) × Fin (T + 1) :=
    fun ω ↦ ((Finset.range (T + 1)).restrict ω.1, ω.2)
  have hπ : Measurable π :=
    ((Finset.range (T + 1)).measurable_restrict.comp measurable_fst).prodMk measurable_snd
  have heq : ∀ ω : (ℕ → Alg1StepDraw n m) × Fin (T + 1),
      φ (alg1OutX fij γ x₀ g₀ T ω) = g (π ω) := by
    intro ω
    dsimp only [g, π]
    rw [alg1OutX_apply, alg1IterX_eq_fst, alg1IterX_eq_fst,
      alg1Run_depend_prefix fij γ x₀ g₀ ω.2.1
        (fun k hk ↦ (extendFinPrefix_restrict_eq s₀ ω.1 (hk.trans ω.2.2)).symm)]
  have hint : Integrable (fun ω ↦ φ (alg1OutX fij γ x₀ g₀ T ω))
      (alg1OutMeasure hn hm hp0 hp1 T) := by
    simp_rw [heq]
    exact integrable_of_finite_factor g hπ
  dsimp only [alg1OutMeasure] at hint ⊢
  rw [MeasureTheory.integral_prod_symm _ hint, PMF.integral_eq_sum]
  simp_rw [uniformFinPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_add,
    Nat.cast_one, smul_eq_mul, ← Finset.mul_sum, alg1OutX_apply]
  congr 1
  exact Fin.sum_univ_eq_sum_range
    (fun t ↦ ∫ ξ, φ (alg1IterX fij γ x₀ g₀ ξ t) ∂(alg1TrajMeasure hn hm hp0 hp1)) (T + 1)

private def defaultAlg2StepDraw {n m b_grp : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hb1 : 1 ≤ b_grp) (hbn : b_grp ≤ n) : Alg2StepDraw n m b_grp := by
  have hex : ∃ S : Finset (Fin n), S ∈ (Finset.univ.erase ⟨0, hn⟩).powersetCard (b_grp - 1) := by
    refine Finset.Nonempty.exists_mem (Finset.powersetCard_nonempty.mpr ?_)
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  exact (⟨(⟨0, hn⟩, hex.choose), hex.choose_spec⟩, fun _ ↦ ⟨0, hm⟩)

/-- Expectation of any scalar observable `φ(x̃^T)` under `alg2OutMeasure` equals the uniform
average of `∫ ξ, φ(x^t(ξ))` over `t ∈ Finset.range (T + 1)`. -/
theorem integral_alg2OutMeasure {d n m b_grp : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hb1 : 1 ≤ b_grp) (hbn : b_grp ≤ n)
    (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    (T : ℕ) (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ ω, φ (alg2OutX fij γ x₀ g₀ T ω) ∂(alg2OutMeasure hn hm hb1 hbn T) =
      ((T : ℝ) + 1)⁻¹ * ∑ t ∈ Finset.range (T + 1),
        ∫ ξ, φ (alg2IterX fij γ x₀ g₀ ξ t) ∂(alg2TrajMeasure hn hm hb1 hbn) := by
  let s₀ := defaultAlg2StepDraw hn hm hb1 hbn
  let g : (Finset.range (T + 1) → Alg2StepDraw n m b_grp) × Fin (T + 1) → ℝ :=
    fun a ↦ φ (alg2IterX fij γ x₀ g₀ (extendFinPrefix s₀ a.1) a.2.1)
  let π : (ℕ → Alg2StepDraw n m b_grp) × Fin (T + 1) →
      (Finset.range (T + 1) → Alg2StepDraw n m b_grp) × Fin (T + 1) :=
    fun ω ↦ ((Finset.range (T + 1)).restrict ω.1, ω.2)
  have hπ : Measurable π :=
    ((Finset.range (T + 1)).measurable_restrict.comp measurable_fst).prodMk measurable_snd
  have heq : ∀ ω : (ℕ → Alg2StepDraw n m b_grp) × Fin (T + 1),
      φ (alg2OutX fij γ x₀ g₀ T ω) = g (π ω) := by
    intro ω
    dsimp only [g, π]
    rw [alg2OutX_apply, alg2IterX_eq_fst, alg2IterX_eq_fst,
      alg2Run_depend_prefix fij γ x₀ g₀ ω.2.1
        (fun k hk ↦ (extendFinPrefix_restrict_eq s₀ ω.1 (hk.trans ω.2.2)).symm)]
  have hint : Integrable (fun ω ↦ φ (alg2OutX fij γ x₀ g₀ T ω))
      (alg2OutMeasure hn hm hb1 hbn T) := by
    simp_rw [heq]
    exact integrable_of_finite_factor g hπ
  dsimp only [alg2OutMeasure] at hint ⊢
  rw [MeasureTheory.integral_prod_symm _ hint, PMF.integral_eq_sum]
  simp_rw [uniformFinPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_add,
    Nat.cast_one, smul_eq_mul, ← Finset.mul_sum, alg2OutX_apply]
  congr 1
  exact Fin.sum_univ_eq_sum_range
    (fun t ↦ ∫ ξ, φ (alg2IterX fij γ x₀ g₀ ξ t) ∂(alg2TrajMeasure hn hm hb1 hbn)) (T + 1)

private lemma stronglyMeasurable_alg1Run {d n m : ℕ}
    (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    StronglyMeasurable (fun ξ : ℕ → Alg1StepDraw n m ↦ alg1Run fij γ x₀ g₀ ξ t) := by
  by_cases hne : Nonempty (Alg1StepDraw n m)
  · let s₀ : Alg1StepDraw n m := Classical.choice hne
    have heq : (fun ξ : ℕ → Alg1StepDraw n m ↦ alg1Run fij γ x₀ g₀ ξ t) =
        fun ξ ↦ alg1Run fij γ x₀ g₀ (extendFinPrefix s₀ ((Finset.range t).restrict ξ)) t :=
      funext fun ξ ↦ alg1Run_depend_prefix fij γ x₀ g₀ t
        (fun k hk ↦ (extendFinPrefix_restrict_eq s₀ ξ hk).symm)
    rw [heq]
    exact stronglyMeasurable_of_finite_factor
      (fun h ↦ alg1Run fij γ x₀ g₀ (extendFinPrefix s₀ h) t)
      (Finset.range t).measurable_restrict
  · have hemp : IsEmpty (ℕ → Alg1StepDraw n m) := ⟨fun ξ ↦ hne ⟨ξ 0⟩⟩
    have hconst : (fun ξ : ℕ → Alg1StepDraw n m ↦ alg1Run fij γ x₀ g₀ ξ t) = fun _ ↦ (x₀, g₀) :=
      funext fun ξ ↦ hemp.elim ξ
    rw [hconst]
    exact stronglyMeasurable_const

private lemma stronglyMeasurable_alg2Run {d n m b_grp : ℕ}
    (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    StronglyMeasurable (fun ξ : ℕ → Alg2StepDraw n m b_grp ↦ alg2Run fij γ x₀ g₀ ξ t) := by
  by_cases hne : Nonempty (Alg2StepDraw n m b_grp)
  · let s₀ : Alg2StepDraw n m b_grp := Classical.choice hne
    have heq : (fun ξ : ℕ → Alg2StepDraw n m b_grp ↦ alg2Run fij γ x₀ g₀ ξ t) =
        fun ξ ↦ alg2Run fij γ x₀ g₀ (extendFinPrefix s₀ ((Finset.range t).restrict ξ)) t :=
      funext fun ξ ↦ alg2Run_depend_prefix fij γ x₀ g₀ t
        (fun k hk ↦ (extendFinPrefix_restrict_eq s₀ ξ hk).symm)
    rw [heq]
    exact stronglyMeasurable_of_finite_factor
      (fun h ↦ alg2Run fij γ x₀ g₀ (extendFinPrefix s₀ h) t)
      (Finset.range t).measurable_restrict
  · have hemp : IsEmpty (ℕ → Alg2StepDraw n m b_grp) := ⟨fun ξ ↦ hne ⟨ξ 0⟩⟩
    have hconst : (fun ξ : ℕ → Alg2StepDraw n m b_grp ↦ alg2Run fij γ x₀ g₀ ξ t) =
        fun _ ↦ (x₀, g₀) :=
      funext fun ξ ↦ hemp.elim ξ
    rw [hconst]
    exact stronglyMeasurable_const

/-- Canonical natural filtration `ℱ^t = σ(x^0, g^0, ..., x^t, g^t)` generated by `alg1Run`. -/
def alg1Filtration {d n m : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → Alg1StepDraw n m)) :=
  Filtration.natural (fun t ξ ↦ alg1Run fij γ x₀ g₀ ξ t)
    (stronglyMeasurable_alg1Run fij γ x₀ g₀)

/-- Canonical natural filtration `ℱ^t = σ(x^0, g^0, ..., x^t, g^t)` generated by `alg2Run`. -/
def alg2Filtration {d n m b_grp : ℕ} (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d)) :
    Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → Alg2StepDraw n m b_grp)) :=
  Filtration.natural (fun t ξ ↦ alg2Run fij γ x₀ g₀ ξ t)
    (stronglyMeasurable_alg2Run fij γ x₀ g₀)

/-- Every functional of `(x^t, g^t)` along `alg1Run` is integrable under `alg1TrajMeasure`. -/
theorem integrable_alg1Iter {d n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    {E : Type*} [NormedAddCommGroup E]
    (ψ : EuclideanSpace ℝ (Fin d) → (Fin n → EuclideanSpace ℝ (Fin d)) → E) (t : ℕ) :
    Integrable (fun ξ ↦ ψ (alg1IterX fij γ x₀ g₀ ξ t) (alg1IterTable fij γ x₀ g₀ ξ t))
      (alg1TrajMeasure hn hm hp0 hp1) := by
  let s₀ : Alg1StepDraw n m := (false, ⟨0, hn⟩, fun _ ↦ ⟨0, hm⟩)
  let g : (Finset.range t → Alg1StepDraw n m) → E :=
    fun h ↦
      ψ (alg1Run fij γ x₀ g₀ (extendFinPrefix s₀ h) t).1
        (alg1Run fij γ x₀ g₀ (extendFinPrefix s₀ h) t).2
  have heq : (fun ξ ↦ ψ (alg1IterX fij γ x₀ g₀ ξ t) (alg1IterTable fij γ x₀ g₀ ξ t)) =
      fun ξ ↦ g ((Finset.range t).restrict ξ) :=
    funext fun ξ ↦ by
      dsimp only [g]
      rw [alg1IterX_eq_fst, alg1IterTable_eq_snd, alg1Run_depend_prefix fij γ x₀ g₀ t
        (fun k hk ↦ (extendFinPrefix_restrict_eq s₀ ξ hk).symm)]
  rw [heq]
  exact integrable_of_finite_factor g (Finset.range t).measurable_restrict

/-- Every functional of `(x^t, g^t)` along `alg2Run` is integrable under `alg2TrajMeasure`. -/
theorem integrable_alg2Iter {d n m b_grp : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hb1 : 1 ≤ b_grp) (hbn : b_grp ≤ n)
    (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    {E : Type*} [NormedAddCommGroup E]
    (ψ : EuclideanSpace ℝ (Fin d) → (Fin n → EuclideanSpace ℝ (Fin d)) → E) (t : ℕ) :
    Integrable (fun ξ ↦ ψ (alg2IterX fij γ x₀ g₀ ξ t) (alg2IterTable fij γ x₀ g₀ ξ t))
      (alg2TrajMeasure hn hm hb1 hbn) := by
  let s₀ := defaultAlg2StepDraw hn hm hb1 hbn
  let g : (Finset.range t → Alg2StepDraw n m b_grp) → E :=
    fun h ↦
      ψ (alg2Run fij γ x₀ g₀ (extendFinPrefix s₀ h) t).1
        (alg2Run fij γ x₀ g₀ (extendFinPrefix s₀ h) t).2
  have heq : (fun ξ ↦ ψ (alg2IterX fij γ x₀ g₀ ξ t) (alg2IterTable fij γ x₀ g₀ ξ t)) =
      fun ξ ↦ g ((Finset.range t).restrict ξ) :=
    funext fun ξ ↦ by
      dsimp only [g]
      rw [alg2IterX_eq_fst, alg2IterTable_eq_snd, alg2Run_depend_prefix fij γ x₀ g₀ t
        (fun k hk ↦ (extendFinPrefix_restrict_eq s₀ ξ hk).symm)]
  rw [heq]
  exact integrable_of_finite_factor g (Finset.range t).measurable_restrict

/-- Every one-step functional of `(x^t, g^t, ξ t)` along `alg1Run` is integrable under
`alg1TrajMeasure`. -/
theorem integrable_alg1Step {d n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    {E : Type*} [NormedAddCommGroup E]
    (Φ : EuclideanSpace ℝ (Fin d) → (Fin n → EuclideanSpace ℝ (Fin d)) →
      Alg1StepDraw n m → E) (t : ℕ) :
    Integrable (fun ξ ↦ Φ (alg1IterX fij γ x₀ g₀ ξ t) (alg1IterTable fij γ x₀ g₀ ξ t) (ξ t))
      (alg1TrajMeasure hn hm hp0 hp1) := by
  let s₀ : Alg1StepDraw n m := (false, ⟨0, hn⟩, fun _ ↦ ⟨0, hm⟩)
  let g : (Finset.range (t + 1) → Alg1StepDraw n m) → E :=
    fun h ↦
      Φ (alg1Run fij γ x₀ g₀ (extendFinPrefix s₀ h) t).1
        (alg1Run fij γ x₀ g₀ (extendFinPrefix s₀ h) t).2
        (extendFinPrefix s₀ h t)
  have heq : (fun ξ ↦ Φ (alg1IterX fij γ x₀ g₀ ξ t) (alg1IterTable fij γ x₀ g₀ ξ t) (ξ t)) =
      fun ξ ↦ g ((Finset.range (t + 1)).restrict ξ) :=
    funext fun ξ ↦ by
      dsimp only [g]
      rw [alg1IterX_eq_fst, alg1IterTable_eq_snd,
        alg1Run_depend_prefix fij γ x₀ g₀ t
          (fun k hk ↦ (extendFinPrefix_restrict_eq s₀ ξ (Nat.lt_succ_of_lt hk)).symm),
        extendFinPrefix_restrict_eq s₀ ξ (Nat.lt_succ_self t)]
  rw [heq]
  exact integrable_of_finite_factor g (Finset.range (t + 1)).measurable_restrict

/-- Every one-step functional of `(x^t, g^t, ξ t)` along `alg2Run` is integrable under
`alg2TrajMeasure`. -/
theorem integrable_alg2Step {d n m b_grp : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hb1 : 1 ≤ b_grp) (hbn : b_grp ≤ n)
    (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    {E : Type*} [NormedAddCommGroup E]
    (Φ : EuclideanSpace ℝ (Fin d) → (Fin n → EuclideanSpace ℝ (Fin d)) →
      Alg2StepDraw n m b_grp → E) (t : ℕ) :
    Integrable (fun ξ ↦ Φ (alg2IterX fij γ x₀ g₀ ξ t) (alg2IterTable fij γ x₀ g₀ ξ t) (ξ t))
      (alg2TrajMeasure hn hm hb1 hbn) := by
  let s₀ := defaultAlg2StepDraw hn hm hb1 hbn
  let g : (Finset.range (t + 1) → Alg2StepDraw n m b_grp) → E :=
    fun h ↦
      Φ (alg2Run fij γ x₀ g₀ (extendFinPrefix s₀ h) t).1
        (alg2Run fij γ x₀ g₀ (extendFinPrefix s₀ h) t).2
        (extendFinPrefix s₀ h t)
  have heq : (fun ξ ↦ Φ (alg2IterX fij γ x₀ g₀ ξ t) (alg2IterTable fij γ x₀ g₀ ξ t) (ξ t)) =
      fun ξ ↦ g ((Finset.range (t + 1)).restrict ξ) :=
    funext fun ξ ↦ by
      dsimp only [g]
      rw [alg2IterX_eq_fst, alg2IterTable_eq_snd,
        alg2Run_depend_prefix fij γ x₀ g₀ t
          (fun k hk ↦ (extendFinPrefix_restrict_eq s₀ ξ (Nat.lt_succ_of_lt hk)).symm),
        extendFinPrefix_restrict_eq s₀ ξ (Nat.lt_succ_self t)]
  rw [heq]
  exact integrable_of_finite_factor g (Finset.range (t + 1)).measurable_restrict

private lemma indep_piFinset_range_coord {S : Type*} [MeasurableSpace S] (pStep : PMF S) (t : ℕ) :
    Indep (Filtration.piFinset (X := fun _ : ℕ ↦ S) (Finset.range t))
      (MeasurableSpace.comap (fun ξ : ℕ → S ↦ ξ t) inferInstance)
      (Measure.infinitePi (fun _ : ℕ ↦ pStep.toMeasure)) := by
  have hi : iIndepFun (fun (k : ℕ) (ξ : ℕ → S) ↦ ξ k)
      (Measure.infinitePi (fun _ : ℕ ↦ pStep.toMeasure)) :=
    iIndepFun_infinitePi (X := fun (_ : ℕ) (s : S) ↦ s) (fun _ ↦ measurable_id)
  have hdisj : Disjoint (Finset.range t) ({t} : Finset ℕ) := by simp
  have hind := hi.indepFun_finset (Finset.range t) {t} hdisj (fun k ↦ measurable_pi_apply k)
  have heq_right : MeasurableSpace.comap (fun ξ : ℕ → S ↦ ξ t) inferInstance =
      MeasurableSpace.comap (fun (ξ : ℕ → S) (i : ({t} : Finset ℕ)) ↦ ξ i) inferInstance := by
    refine le_antisymm ?_ ?_
    · have h1 : (fun ξ : ℕ → S ↦ ξ t) =
          (fun f : ({t} : Finset ℕ) → S ↦ f ⟨t, Finset.mem_singleton_self t⟩) ∘
            (fun (ξ : ℕ → S) (i : ({t} : Finset ℕ)) ↦ ξ i) := rfl
      rw [h1, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply _).comap_le
    · have h2 : (fun (ξ : ℕ → S) (i : ({t} : Finset ℕ)) ↦ ξ i) =
          (fun (s : S) (_ : ({t} : Finset ℕ)) ↦ s) ∘ (fun ξ : ℕ → S ↦ ξ t) := by
        ext ξ i
        rw [Finset.mem_singleton.mp i.2]
        rfl
      rw [h2, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (Measurable.of_eval fun _ ↦ measurable_id).comap_le
  change Indep (MeasurableSpace.comap (Finset.range t).restrict inferInstance) _ _
  rw [heq_right]
  exact hind

private lemma condExp_of_finitePrefix_indep {S α E : Type*}
    [Fintype S] [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [TopologicalSpace α] [T1Space α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (pStep : PMF S) (t : ℕ)
    (ℱ : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → S)))
    (h𝒢_le : ℱ t ≤ Filtration.piFinset (X := fun _ : ℕ ↦ S) (Finset.range t))
    {U : (ℕ → S) → α} (hU_meas : Measurable[ℱ t] U)
    {u : (Finset.range t → S) → α} (hU_fac : ∀ ξ, U ξ = u ((Finset.range t).restrict ξ))
    (ψ : α → S → E) :
    (Measure.infinitePi (fun _ : ℕ ↦ pStep.toMeasure))[fun ξ ↦ ψ (U ξ) (ξ t) | ℱ t]
      =ᵐ[Measure.infinitePi (fun _ : ℕ ↦ pStep.toMeasure)]
      fun ξ ↦ ∑ s : S, (pStep s).toReal • ψ (U ξ) s := by
  classical
  set P := Measure.infinitePi (fun _ : ℕ ↦ pStep.toMeasure)
  have h𝒢_pi : ℱ t ≤ (MeasurableSpace.pi : MeasurableSpace (ℕ → S)) := ℱ.le t
  let A : Finset α := Finset.univ.image u
  have hmemA : ∀ ξ : ℕ → S, U ξ ∈ A := fun ξ ↦ by
    rw [hU_fac ξ]
    exact Finset.mem_image_of_mem u (Finset.mem_univ _)
  have hdecomp : (fun ξ : ℕ → S ↦ ψ (U ξ) (ξ t)) =
      ∑ a ∈ A, (U ⁻¹' {a}).indicator (fun ξ ↦ ψ a (ξ t)) := by
    ext ξ
    rw [Finset.sum_apply, Finset.sum_eq_single (U ξ)]
    · simp [Set.indicator_of_mem]
    · intro a _ hne
      exact Set.indicator_of_notMem (fun (h : U ξ = a) ↦ hne h.symm) _
    · intro h; exact (h (hmemA ξ)).elim
  have hm_t_le : MeasurableSpace.comap (fun ξ : ℕ → S ↦ ξ t) inferInstance ≤
      (MeasurableSpace.pi : MeasurableSpace (ℕ → S)) :=
    (measurable_pi_apply t).comap_le
  have hindep : Indep (MeasurableSpace.comap (fun ξ : ℕ → S ↦ ξ t) inferInstance) (ℱ t) P :=
    (indep_of_indep_of_le_left (indep_piFinset_range_coord pStep t) h𝒢_le).symm
  have hint_step : ∀ a : α, Integrable (fun ξ : ℕ → S ↦ ψ a (ξ t)) P :=
    fun a ↦ integrable_of_finite_factor (ψ a) (measurable_pi_apply t)
  have hsm_step : ∀ a : α,
      StronglyMeasurable[MeasurableSpace.comap (fun ξ : ℕ → S ↦ ξ t) inferInstance]
        (fun ξ : ℕ → S ↦ ψ a (ξ t)) :=
    fun a ↦ stronglyMeasurable_of_finite_factor (ψ a) (comap_measurable _)
  have heval_step : ∀ a : α, ∫ ξ, ψ a (ξ t) ∂P = ∑ s : S, (pStep s).toReal • ψ a s := by
    intro a
    have hmap : P.map (fun ξ : ℕ → S ↦ ξ t) = pStep.toMeasure :=
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ pStep.toMeasure) t
    have hsm_a : StronglyMeasurable (ψ a) :=
      stronglyMeasurable_of_finite_factor (ψ a) measurable_id
    rw [← integral_map (measurable_pi_apply t).aemeasurable hsm_a.aestronglyMeasurable,
      hmap, PMF.integral_eq_sum]
  have hterm : ∀ a ∈ A,
      P[(U ⁻¹' {a}).indicator (fun ξ ↦ ψ a (ξ t)) | ℱ t] =ᵐ[P]
        (U ⁻¹' {a}).indicator (fun _ ↦ ∑ s : S, (pStep s).toReal • ψ a s) := by
    intro a _
    have hs : MeasurableSet[ℱ t] (U ⁻¹' {a}) := hU_meas (isClosed_singleton.measurableSet)
    have h1 := condExp_indicator (m := ℱ t) (hint_step a) hs
    have h2 : P[fun ξ ↦ ψ a (ξ t) | ℱ t] =ᵐ[P] fun _ ↦ ∑ s : S, (pStep s).toReal • ψ a s := by
      rw [← heval_step a]
      exact condExp_indep_eq hm_t_le h𝒢_pi (hsm_step a) hindep
    filter_upwards [h1, h2] with ξ hξ1 hξ2
    rw [hξ1]
    by_cases hmem : ξ ∈ U ⁻¹' {a}
    · simp [Set.indicator_of_mem hmem, hξ2]
    · simp [Set.indicator_of_notMem hmem]
  have hint_ind : ∀ a ∈ A, Integrable ((U ⁻¹' {a}).indicator (fun ξ ↦ ψ a (ξ t))) P := by
    intro a _
    have hs : MeasurableSet (U ⁻¹' {a}) := h𝒢_pi _ (hU_meas isClosed_singleton.measurableSet)
    exact (hint_step a).indicator hs
  have hsum_ae : P[∑ a ∈ A, (U ⁻¹' {a}).indicator (fun ξ ↦ ψ a (ξ t)) | ℱ t] =ᵐ[P]
      ∑ a ∈ A, P[(U ⁻¹' {a}).indicator (fun ξ ↦ ψ a (ξ t)) | ℱ t] :=
    condExp_finsetSum hint_ind (ℱ t)
  have hsum_rhs : (∑ a ∈ A, P[(U ⁻¹' {a}).indicator (fun ξ ↦ ψ a (ξ t)) | ℱ t]) =ᵐ[P]
      ∑ a ∈ A, (U ⁻¹' {a}).indicator (fun _ : ℕ → S ↦ ∑ s : S, (pStep s).toReal • ψ a s) := by
    have hall : ∀ᵐ ξ ∂P, ∀ a ∈ A,
        P[(U ⁻¹' {a}).indicator (fun ξ' ↦ ψ a (ξ' t)) | ℱ t] ξ =
          (U ⁻¹' {a}).indicator (fun _ ↦ ∑ s : S, (pStep s).toReal • ψ a s) ξ :=
      (ae_ball_iff A.countable_toSet).mpr hterm
    filter_upwards [hall] with ξ hξ
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl hξ
  rw [hdecomp]
  filter_upwards [hsum_ae.trans hsum_rhs] with ξ hξ
  rw [hξ, Finset.sum_apply, Finset.sum_eq_single (U ξ)]
  · simp [Set.indicator_of_mem]
  · intro a _ hne
    exact Set.indicator_of_notMem (fun (h : U ξ = a) ↦ hne h.symm) _
  · intro h; exact (h (hmemA ξ)).elim

/-- Conditional expectation of any one-step functional `Φ(x^t, g^t, ξ^t)` given `alg1Filtration t`
equals its expectation over the fresh step draw `s ~ alg1StepPMF`. -/
theorem condExp_alg1Step {d n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (Φ : EuclideanSpace ℝ (Fin d) → (Fin n → EuclideanSpace ℝ (Fin d)) →
      Alg1StepDraw n m → E) (t : ℕ) :
    (alg1TrajMeasure hn hm hp0 hp1)[fun ξ ↦
        Φ (alg1IterX fij γ x₀ g₀ ξ t) (alg1IterTable fij γ x₀ g₀ ξ t) (ξ t) |
        alg1Filtration fij γ x₀ g₀ t]
      =ᵐ[alg1TrajMeasure hn hm hp0 hp1]
      fun ξ ↦ ∑ s : Alg1StepDraw n m,
        (alg1StepPMF hn hm hp0 hp1 s).toReal •
          Φ (alg1IterX fij γ x₀ g₀ ξ t) (alg1IterTable fij γ x₀ g₀ ξ t) s := by
  let s₀ : Alg1StepDraw n m := (false, ⟨0, hn⟩, fun _ ↦ ⟨0, hm⟩)
  have hle : alg1Filtration fij γ x₀ g₀ t ≤
      Filtration.piFinset (X := fun _ : ℕ ↦ Alg1StepDraw n m) (Finset.range t) := by
    dsimp only [alg1Filtration, Filtration.natural]
    refine iSup₂_le fun j hj ↦ ?_
    have hfac : (fun ξ : ℕ → Alg1StepDraw n m ↦ alg1Run fij γ x₀ g₀ ξ j) =
        (fun h : Finset.range t → Alg1StepDraw n m ↦
          alg1Run fij γ x₀ g₀ (extendFinPrefix s₀ h) j) ∘ (Finset.range t).restrict :=
      funext fun ξ ↦ alg1Run_depend_prefix fij γ x₀ g₀ j
        (fun k hk ↦ (extendFinPrefix_restrict_eq s₀ ξ (hk.trans_le hj)).symm)
    rw [hfac, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_of_countable _).comap_le
  rw [alg1TrajMeasure_def]
  have hU_meas : Measurable[alg1Filtration fij γ x₀ g₀ t]
      (fun ξ : ℕ → Alg1StepDraw n m ↦ alg1Run fij γ x₀ g₀ ξ t) :=
    (comap_measurable (fun ξ : ℕ → Alg1StepDraw n m ↦ alg1Run fij γ x₀ g₀ ξ t)).mono
      (le_iSup₂_of_le t le_rfl le_rfl) le_rfl
  simpa only [alg1IterX_eq_fst, alg1IterTable_eq_snd] using
    condExp_of_finitePrefix_indep (alg1StepPMF hn hm hp0 hp1) t
      (alg1Filtration fij γ x₀ g₀) hle hU_meas
      (u := fun h ↦ alg1Run fij γ x₀ g₀ (extendFinPrefix s₀ h) t)
      (fun ξ ↦ alg1Run_depend_prefix fij γ x₀ g₀ t
        (fun k hk ↦ (extendFinPrefix_restrict_eq s₀ ξ hk).symm))
      (fun st s ↦ Φ st.1 st.2 s)

/-- Conditional expectation of any one-step functional `Φ(x^t, g^t, ξ^t)` given `alg2Filtration t`
equals its expectation over the fresh step draw `s ~ alg2StepPMF`. -/
theorem condExp_alg2Step {d n m b_grp : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hb1 : 1 ≤ b_grp) (hbn : b_grp ≤ n)
    (fij : Fin n → Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (g₀ : Fin n → EuclideanSpace ℝ (Fin d))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (Φ : EuclideanSpace ℝ (Fin d) → (Fin n → EuclideanSpace ℝ (Fin d)) →
      Alg2StepDraw n m b_grp → E) (t : ℕ) :
    (alg2TrajMeasure hn hm hb1 hbn)[fun ξ ↦
        Φ (alg2IterX fij γ x₀ g₀ ξ t) (alg2IterTable fij γ x₀ g₀ ξ t) (ξ t) |
        alg2Filtration fij γ x₀ g₀ t]
      =ᵐ[alg2TrajMeasure hn hm hb1 hbn]
      fun ξ ↦ ∑ s : Alg2StepDraw n m b_grp,
        (alg2StepPMF hn hm hb1 hbn s).toReal •
          Φ (alg2IterX fij γ x₀ g₀ ξ t) (alg2IterTable fij γ x₀ g₀ ξ t) s := by
  let s₀ := defaultAlg2StepDraw hn hm hb1 hbn
  have hle : alg2Filtration (b_grp := b_grp) fij γ x₀ g₀ t ≤
      Filtration.piFinset (X := fun _ : ℕ ↦ Alg2StepDraw n m b_grp) (Finset.range t) := by
    dsimp only [alg2Filtration, Filtration.natural]
    refine iSup₂_le fun j hj ↦ ?_
    have hfac : (fun ξ : ℕ → Alg2StepDraw n m b_grp ↦ alg2Run fij γ x₀ g₀ ξ j) =
        (fun h : Finset.range t → Alg2StepDraw n m b_grp ↦
          alg2Run fij γ x₀ g₀ (extendFinPrefix s₀ h) j) ∘ (Finset.range t).restrict :=
      funext fun ξ ↦ alg2Run_depend_prefix fij γ x₀ g₀ j
        (fun k hk ↦ (extendFinPrefix_restrict_eq s₀ ξ (hk.trans_le hj)).symm)
    rw [hfac, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_of_countable _).comap_le
  rw [alg2TrajMeasure_def]
  have hU_meas : Measurable[alg2Filtration (b_grp := b_grp) fij γ x₀ g₀ t]
      (fun ξ : ℕ → Alg2StepDraw n m b_grp ↦ alg2Run fij γ x₀ g₀ ξ t) :=
    (comap_measurable (fun ξ : ℕ → Alg2StepDraw n m b_grp ↦ alg2Run fij γ x₀ g₀ ξ t)).mono
      (le_iSup₂_of_le t le_rfl le_rfl) le_rfl
  simpa only [alg2IterX_eq_fst, alg2IterTable_eq_snd] using
    condExp_of_finitePrefix_indep (alg2StepPMF hn hm hb1 hbn) t
      (alg2Filtration (b_grp := b_grp) fij γ x₀ g₀) hle hU_meas
      (u := fun h ↦ alg2Run fij γ x₀ g₀ (extendFinPrefix s₀ h) t)
      (fun ξ ↦ alg2Run_depend_prefix fij γ x₀ g₀ t
        (fun k hk ↦ (extendFinPrefix_restrict_eq s₀ ξ hk).symm))
      (fun st s ↦ Φ st.1 st.2 s)

end Papers.arxiv_2606_15832
