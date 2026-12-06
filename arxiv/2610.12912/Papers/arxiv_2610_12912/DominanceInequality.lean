module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Amit, Lucas Chen, Christopher
   Housholder, Joshua Im, Joshua Khan, Steven J. Miller, Mateo Palomares, Devayani Pradhan,
   "Product and Quotient Set Dominance in Finite Groups", arXiv:2610.12912v1,
   https://arxiv.org/abs/2610.12912v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_12912.Defs

import PaperLib.Probability.Concentration.Cantelli
import Mathlib.Probability.Distributions.Uniform

/-!
# Dominance Inequality via Cantelli's Concentration Inequality

Formalization of Section 2 of Amit et al., *Product and Quotient Set Dominance in Finite Groups*
(`arXiv:2610.12912v1`): on the canonical uniform probability space over all subsets `A : Finset G`
(`MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset (Finset G))`), the random variable
`d(A) = (prodQuotDiff A)` has mean `rawMoment G 1`, second moment `rawMoment G 2`, and tail
probabilities matching `mptqCount G`, `mqtpCount G`, and `balancedCount G`. Applying
`ProbabilityTheory.cantelli_paley_zygmund_gt` yields both division-free and ratio forms of the
dominance inequality in both `Group` and `AddGroup` versions, together with denominator positivity
and concrete non-vacuity witnesses on `DihedralGroup 3`, `ZMod 7`, and `Multiplicative (ZMod 7)`.

## Main declarations

- `isProductDominant_of_dom_ineq_mul`, `isQuotientDominant_of_dom_ineq_mul`:
  division-free integer dominance criteria from `(2 ^ |G| - B) * M_2 < 2 * M_1 ^ 2`.
- `dom_ineq_den_pos`: strict positivity of the denominator `(2 ^ |G| - B) * M_2` whenever
  the ratio dominance inequality holds.
- `isProductDominant_of_dom_ineq`, `isQuotientDominant_of_dom_ineq`, `dom_ineq`:
  exact ratio dominance inequality `1 / 2 < M_1 ^ 2 / ((2 ^ |G| - B) * M_2)`.
- `isSumDominant_of_dom_ineq_mul`, `isDiffDominant_of_dom_ineq_mul`,
  `dom_ineq_den_pos`, `isSumDominant_of_dom_ineq`,
  `isDiffDominant_of_dom_ineq`, `dom_ineq`: additive counterparts.
- `dihedral_three_dom_ineq_witness`, `AddGroup.zmod_seven_dom_ineq_witness`,
  `multiplicative_zmod_seven_dom_ineq_witness`: exact joint-satisfiability witnesses.

## Source correspondence

`main.tex` (`arXiv:2610.12912v1`),
Section 2:
- `\label{eq:mptq_prob_cond}`: `isProductDominant_iff_measureReal`.
- `\label{eq:probv1}`: `Group.measureReal_lt_gt_of_cantelli`.
- `\label{thm:dom_ineq}` and `\label{eq:dom_ineq}`: `dom_ineq`,
  `isProductDominant_of_dom_ineq`, `isQuotientDominant_of_dom_ineq`.

## Formalization Notes

None.
-/

@[expose] public section


namespace Papers.arxiv_2610_12912
open scoped Finset


section ProbabilityModel

open MeasureTheory ProbabilityTheory
open scoped ENNReal

private noncomputable def uniformSubsetMeasure (G : Type*) [Fintype G]
    [MeasurableSpace (Finset G)] : Measure (Finset G) :=
  Measure.uniformOfFinset (Finset.univ : Finset (Finset G))

private lemma isProbabilityMeasure_uniformSubsetMeasure (G : Type*) [Fintype G]
    [MeasurableSpace (Finset G)] [MeasurableSingletonClass (Finset G)] :
    IsProbabilityMeasure (uniformSubsetMeasure G) := by
  refine ⟨?_⟩
  rw [uniformSubsetMeasure, Measure.uniformOfFinset_apply]
  have hne : (#(Finset.univ : Finset (Finset G)) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.Nonempty.card_ne_zero ⟨∅, Finset.mem_univ _⟩)
  have htop : (#(Finset.univ : Finset (Finset G)) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  simpa using ENNReal.div_self hne htop

private lemma uniformSubsetMeasure_apply_singleton {G : Type*} [Fintype G]
    [MeasurableSpace (Finset G)] [MeasurableSingletonClass (Finset G)] (A : Finset G) :
    uniformSubsetMeasure G {A} = ((2 ^ Fintype.card G : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [uniformSubsetMeasure, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ A),
    Finset.card_univ, Fintype.card_finset]

private lemma card_filter_univ_eq {α : Type*} [Fintype α]
    (p q : α → Prop) {_ : DecidablePred p} {_ : DecidablePred q} (hpq : ∀ a, p a ↔ q a) :
    #{a : α | p a} = #{a : α | q a} := by
  refine Finset.card_bij (fun a _ ↦ a) (fun a ha ↦ ?_) (fun _ _ _ _ h ↦ h) (fun a ha ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact (hpq a).mp ha
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact ⟨a, (hpq a).mpr ha, rfl⟩

private lemma uniformSubsetMeasure_real_setOf {G : Type*} [Fintype G]
    [MeasurableSpace (Finset G)] [MeasurableSingletonClass (Finset G)]
    (p : Finset G → Prop) [DecidablePred p] :
    (uniformSubsetMeasure G).real {A : Finset G | p A} =
      (#{A : Finset G | p A} : ℝ) / (2 : ℝ) ^ Fintype.card G := by
  rw [measureReal_def, uniformSubsetMeasure, Measure.uniformOfFinset_apply, Finset.card_univ,
    Fintype.card_finset, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    Nat.cast_pow, Nat.cast_ofNat]
  congr 2
  exact card_filter_univ_eq _ p fun _ ↦ Iff.rfl

private lemma integral_uniformSubsetMeasure {G : Type*} [Fintype G]
    [MeasurableSpace (Finset G)] [MeasurableSingletonClass (Finset G)]
    (f : Finset G → ℝ) :
    ∫ A, f A ∂uniformSubsetMeasure G = (∑ A : Finset G, f A) / (2 : ℝ) ^ Fintype.card G := by
  have _ := isProbabilityMeasure_uniformSubsetMeasure G
  rw [integral_fintype Integrable.of_finite]
  have hsing : ∀ A : Finset G,
      (uniformSubsetMeasure G).real {A} = ((2 : ℝ) ^ Fintype.card G)⁻¹ := fun A ↦ by
    rw [measureReal_def, uniformSubsetMeasure_apply_singleton, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, Nat.cast_pow, Nat.cast_ofNat]
  simp_rw [smul_eq_mul, hsing, ← Finset.mul_sum, div_eq_inv_mul]

private lemma measureReal_lt_gt_of_cantelli {G : Type*} [Fintype G]
    [MeasurableSpace (Finset G)] [MeasurableSingletonClass (Finset G)]
    (Y : Finset G → ℝ) (hYm : 0 < (uniformSubsetMeasure G)[Y])
    (hpart : (uniformSubsetMeasure G).real {A | Y A < 0} +
      (uniformSubsetMeasure G).real {A | Y A = 0} +
      (uniformSubsetMeasure G).real {A | 0 < Y A} = 1)
    (hgap : variance Y (uniformSubsetMeasure G) /
        (variance Y (uniformSubsetMeasure G) + (uniformSubsetMeasure G)[Y] ^ 2) -
        (uniformSubsetMeasure G).real {A | Y A = 0} <
      1 - variance Y (uniformSubsetMeasure G) /
        (variance Y (uniformSubsetMeasure G) + (uniformSubsetMeasure G)[Y] ^ 2)) :
    (uniformSubsetMeasure G).real {A | Y A < 0} <
      (uniformSubsetMeasure G).real {A | 0 < Y A} := by
  have _ := isProbabilityMeasure_uniformSubsetMeasure G
  have hcant := cantelli_paley_zygmund_gt (μ := uniformSubsetMeasure G) (X := Y)
    MemLp.of_discrete hYm (θ := 0) (by norm_num)
  have hden : 0 < variance Y (uniformSubsetMeasure G) + (uniformSubsetMeasure G)[Y] ^ 2 :=
    add_pos_of_nonneg_of_pos (variance_nonneg Y _) (sq_pos_of_pos hYm)
  have hpos_ge : 1 - variance Y (uniformSubsetMeasure G) /
      (variance Y (uniformSubsetMeasure G) + (uniformSubsetMeasure G)[Y] ^ 2) ≤
      (uniformSubsetMeasure G).real {A | 0 < Y A} := by
    have h1 : 1 - variance Y (uniformSubsetMeasure G) /
        (variance Y (uniformSubsetMeasure G) + (uniformSubsetMeasure G)[Y] ^ 2) =
        (1 - 0) ^ 2 * (uniformSubsetMeasure G)[Y] ^ 2 /
          (variance Y (uniformSubsetMeasure G) +
            (1 - 0) ^ 2 * (uniformSubsetMeasure G)[Y] ^ 2) := by
      field_simp [hden.ne']
      ring
    simpa only [zero_mul] using h1.le.trans hcant
  linarith

private lemma cantelli_gap_iff_mul {v μ₁ β : ℝ} (hv : 0 ≤ v) (hμ : 0 < μ₁) :
    v / (v + μ₁ ^ 2) - β < 1 - v / (v + μ₁ ^ 2) ↔ (1 - β) * (v + μ₁ ^ 2) < 2 * μ₁ ^ 2 := by
  have hden : 0 < v + μ₁ ^ 2 := add_pos_of_nonneg_of_pos hv (sq_pos_of_pos hμ)
  have h1 : v / (v + μ₁ ^ 2) - β < 1 - v / (v + μ₁ ^ 2) ↔
      (1 - β) < 2 * (μ₁ ^ 2 / (v + μ₁ ^ 2)) := by
    have hsplit : v / (v + μ₁ ^ 2) = 1 - μ₁ ^ 2 / (v + μ₁ ^ 2) := by
      field_simp [hden.ne']
      ring
    rw [hsplit]
    constructor <;> intro h <;> linarith
  rw [h1, ← mul_div_assoc, lt_div_iff₀ hden]

@[to_additive sumDiffDiffReal]
private noncomputable def prodQuotDiffReal {G : Type*} [Group G] (A : Finset G) : ℝ :=
  ((prodQuotDiff A) : ℝ)

@[to_additive integral_sumDiffDiffReal]
private lemma integral_prodQuotDiffReal {G : Type*} [Group G] [Fintype G]
    [MeasurableSpace (Finset G)] [MeasurableSingletonClass (Finset G)] :
    (uniformSubsetMeasure G)[prodQuotDiffReal] = rawMoment G 1 := by
  rw [integral_uniformSubsetMeasure, rawMoment_def, momentSum_def]
  simp [prodQuotDiffReal]

@[to_additive integral_sq_sumDiffDiffReal]
private lemma integral_sq_prodQuotDiffReal {G : Type*} [Group G] [Fintype G]
    [MeasurableSpace (Finset G)] [MeasurableSingletonClass (Finset G)] :
    ∫ A, prodQuotDiffReal A ^ 2 ∂uniformSubsetMeasure G = rawMoment G 2 := by
  rw [integral_uniformSubsetMeasure, rawMoment_def, momentSum_def]
  simp [prodQuotDiffReal]

@[to_additive variance_add_sq_integral_sumDiffDiffReal]
private lemma variance_add_sq_integral_prodQuotDiffReal {G : Type*} [Group G] [Fintype G]
    [MeasurableSpace (Finset G)] [MeasurableSingletonClass (Finset G)] :
    variance prodQuotDiffReal (uniformSubsetMeasure G) +
      (uniformSubsetMeasure G)[prodQuotDiffReal] ^ 2 = rawMoment G 2 := by
  have _ := isProbabilityMeasure_uniformSubsetMeasure G
  have hvar :=
    variance_eq_sub (μ := uniformSubsetMeasure G) (X := prodQuotDiffReal) MemLp.of_discrete
  have hsq : (uniformSubsetMeasure G)[prodQuotDiffReal ^ 2] = rawMoment G 2 := by
    simpa [Pi.pow_apply] using integral_sq_prodQuotDiffReal (G := G)
  linarith

@[to_additive measureReal_pos_sumDiffDiffReal]
private lemma measureReal_pos_prodQuotDiffReal {G : Type*} [Group G] [Fintype G]
    [MeasurableSpace (Finset G)] [MeasurableSingletonClass (Finset G)] :
    (uniformSubsetMeasure G).real {A | 0 < prodQuotDiffReal A} =
      (mptqCount G : ℝ) / (2 : ℝ) ^ Fintype.card G := by
  classical
  rw [uniformSubsetMeasure_real_setOf, mptqCount_def]
  congr 2
  exact card_filter_univ_eq _ _ fun A ↦ by
    simp only [prodQuotDiffReal, Int.cast_pos, zero_lt_prodQuotDiff_iff]

@[to_additive measureReal_zero_sumDiffDiffReal]
private lemma measureReal_zero_prodQuotDiffReal {G : Type*} [Group G] [Fintype G]
    [MeasurableSpace (Finset G)] [MeasurableSingletonClass (Finset G)] :
    (uniformSubsetMeasure G).real {A | prodQuotDiffReal A = 0} =
      (balancedCount G : ℝ) / (2 : ℝ) ^ Fintype.card G := by
  classical
  rw [uniformSubsetMeasure_real_setOf, balancedCount_def]
  congr 2
  exact card_filter_univ_eq _ _ fun A ↦ by
    simp only [prodQuotDiffReal, Int.cast_eq_zero, prodQuotDiff_eq_zero_iff]

@[to_additive measureReal_neg_sumDiffDiffReal]
private lemma measureReal_neg_prodQuotDiffReal {G : Type*} [Group G] [Fintype G]
    [MeasurableSpace (Finset G)] [MeasurableSingletonClass (Finset G)] :
    (uniformSubsetMeasure G).real {A | prodQuotDiffReal A < 0} =
      (mqtpCount G : ℝ) / (2 : ℝ) ^ Fintype.card G := by
  classical
  rw [uniformSubsetMeasure_real_setOf, mqtpCount_def]
  congr 2
  exact card_filter_univ_eq _ _ fun A ↦ by
    simp only [prodQuotDiffReal, Int.cast_lt_zero, prodQuotDiff_lt_zero_iff]

@[to_additive isSumDominant_iff_measureReal]
private lemma isProductDominant_iff_measureReal {G : Type*} [Group G] [Fintype G]
    [MeasurableSpace (Finset G)] [MeasurableSingletonClass (Finset G)] :
    IsProductDominant G ↔
      (uniformSubsetMeasure G).real {A | prodQuotDiffReal A < 0} <
        (uniformSubsetMeasure G).real {A | 0 < prodQuotDiffReal A} := by
  rw [isProductDominant_iff, measureReal_neg_prodQuotDiffReal, measureReal_pos_prodQuotDiffReal]
  have hpow : (0 : ℝ) < (2 : ℝ) ^ Fintype.card G := by positivity
  rw [div_lt_div_iff_of_pos_right hpow, Nat.cast_lt]

@[to_additive isDiffDominant_iff_measureReal]
private lemma isQuotientDominant_iff_measureReal {G : Type*} [Group G] [Fintype G]
    [MeasurableSpace (Finset G)] [MeasurableSingletonClass (Finset G)] :
    IsQuotientDominant G ↔
      (uniformSubsetMeasure G).real {A | 0 < prodQuotDiffReal A} <
        (uniformSubsetMeasure G).real {A | prodQuotDiffReal A < 0} := by
  rw [isQuotientDominant_iff, measureReal_pos_prodQuotDiffReal, measureReal_neg_prodQuotDiffReal]
  have hpow : (0 : ℝ) < (2 : ℝ) ^ Fintype.card G := by positivity
  rw [div_lt_div_iff_of_pos_right hpow, Nat.cast_lt]

@[to_additive partition_measureReal_sumDiffDiffReal]
private lemma partition_measureReal_prodQuotDiffReal (G : Type*) [Group G] [Fintype G]
    [MeasurableSpace (Finset G)] [MeasurableSingletonClass (Finset G)] :
    (uniformSubsetMeasure G).real {A | prodQuotDiffReal A < 0} +
      (uniformSubsetMeasure G).real {A | prodQuotDiffReal A = 0} +
      (uniformSubsetMeasure G).real {A | 0 < prodQuotDiffReal A} = 1 := by
  rw [measureReal_neg_prodQuotDiffReal, measureReal_zero_prodQuotDiffReal,
    measureReal_pos_prodQuotDiffReal]
  have hpow : (2 : ℝ) ^ Fintype.card G ≠ 0 := pow_ne_zero _ two_ne_zero
  have hsum : (mqtpCount G : ℝ) + (balancedCount G : ℝ) + (mptqCount G : ℝ) =
      (2 : ℝ) ^ Fintype.card G := by
    have hnat := mptqCount_add_mqtpCount_add_balancedCount G
    have hcast : ((mptqCount G + mqtpCount G + balancedCount G : ℕ) : ℝ) =
        ((2 ^ Fintype.card G : ℕ) : ℝ) := congrArg Nat.cast hnat
    push_cast at hcast
    linarith
  field_simp [hpow]
  linarith

@[to_additive add_gap_real_of_dom_ineq_mul]
private lemma gap_real_of_dom_ineq_mul {G : Type*} [Group G] [Fintype G]
    (hineq : ((2 ^ Fintype.card G - balancedCount G : ℤ) * momentSum G 2) <
      2 * (momentSum G 1) ^ 2) :
    (1 - (balancedCount G : ℝ) / (2 : ℝ) ^ Fintype.card G) * rawMoment G 2 <
      2 * (rawMoment G 1) ^ 2 := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card G := by positivity
  have hcast : (((2 ^ Fintype.card G - balancedCount G : ℤ) * momentSum G 2 : ℤ) : ℝ) <
      ((2 * (momentSum G 1) ^ 2 : ℤ) : ℝ) := Int.cast_lt.mpr hineq
  push_cast at hcast
  rw [rawMoment_def, rawMoment_def]
  have hmul : (1 - (balancedCount G : ℝ) / (2 : ℝ) ^ Fintype.card G) *
      ((momentSum G 2 : ℝ) / (2 : ℝ) ^ Fintype.card G) =
      (((2 : ℝ) ^ Fintype.card G - (balancedCount G : ℝ)) * (momentSum G 2 : ℝ)) /
        ((2 : ℝ) ^ Fintype.card G) ^ 2 := by
    field_simp [hpow_pos.ne']
  have hrhs : 2 * ((momentSum G 1 : ℝ) / (2 : ℝ) ^ Fintype.card G) ^ 2 =
      (2 * (momentSum G 1 : ℝ) ^ 2) / ((2 : ℝ) ^ Fintype.card G) ^ 2 := by
    ring
  rw [hmul, hrhs]
  exact div_lt_div_of_pos_right hcast (sq_pos_of_pos hpow_pos)

end ProbabilityModel

section DominanceInequality

open MeasureTheory ProbabilityTheory

/-- Division-free integer form of the dominance inequality (product-dominant case): if
`M_1(G) > 0` and `(2^{|G|} - B(G)) * M_2(G) < 2 * M_1(G)^2`, then `G` is product-dominant. -/
@[to_additive isSumDominant_of_dom_ineq_mul
  /-- Division-free integer form of the dominance inequality (sum-dominant case): if `M_1(G) > 0`
  and `(2^{|G|} - B(G)) * M_2(G) < 2 * M_1(G)^2`, then `G` is sum-dominant. -/]
theorem isProductDominant_of_dom_ineq_mul {G : Type*} [Group G] [Fintype G]
    (hm1 : 0 < momentSum G 1)
    (hineq : ((2 ^ Fintype.card G - balancedCount G : ℤ) * momentSum G 2) <
      2 * (momentSum G 1) ^ 2) :
    IsProductDominant G := by
  let mFinset : MeasurableSpace (Finset G) := ⊤
  let instSing : MeasurableSingletonClass (Finset G) := ⟨fun _ ↦ trivial⟩
  rw [isProductDominant_iff_measureReal]
  have hmean : 0 < (uniformSubsetMeasure G)[prodQuotDiffReal] := by
    rw [integral_prodQuotDiffReal, rawMoment_def]
    exact div_pos (Int.cast_pos.mpr hm1) (by positivity)
  have hgap_real := gap_real_of_dom_ineq_mul hineq
  rw [← integral_prodQuotDiffReal (G := G),
    ← variance_add_sq_integral_prodQuotDiffReal (G := G),
    ← measureReal_zero_prodQuotDiffReal (G := G)] at hgap_real
  have hgap := (cantelli_gap_iff_mul (variance_nonneg _ _) hmean).mpr hgap_real
  exact measureReal_lt_gt_of_cantelli prodQuotDiffReal hmean
    (partition_measureReal_prodQuotDiffReal G) hgap

/-- Division-free integer form of the dominance inequality (quotient-dominant case): if
`M_1(G) < 0` and `(2^{|G|} - B(G)) * M_2(G) < 2 * M_1(G)^2`, then `G` is quotient-dominant. -/
@[to_additive isDiffDominant_of_dom_ineq_mul
  /-- Division-free integer form of the dominance inequality (difference-dominant case): if
  `M_1(G) < 0` and `(2^{|G|} - B(G)) * M_2(G) < 2 * M_1(G)^2`, then `G` is difference-dominant.
  -/]
theorem isQuotientDominant_of_dom_ineq_mul {G : Type*} [Group G] [Fintype G]
    (hm1 : momentSum G 1 < 0)
    (hineq : ((2 ^ Fintype.card G - balancedCount G : ℤ) * momentSum G 2) <
      2 * (momentSum G 1) ^ 2) :
    IsQuotientDominant G := by
  let mFinset : MeasurableSpace (Finset G) := ⊤
  let instSing : MeasurableSingletonClass (Finset G) := ⟨fun _ ↦ trivial⟩
  let Y : Finset G → ℝ := fun A ↦ -prodQuotDiffReal A
  have hY_mean : (uniformSubsetMeasure G)[Y] = -rawMoment G 1 := by
    simp only [Y, integral_neg, integral_prodQuotDiffReal]
  have hY_pos : 0 < (uniformSubsetMeasure G)[Y] := by
    rw [hY_mean, rawMoment_def, neg_pos]
    exact div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hm1) (by positivity)
  have hY_var : variance Y (uniformSubsetMeasure G) =
      variance prodQuotDiffReal (uniformSubsetMeasure G) := variance_fun_neg
  have hY_m2 : variance Y (uniformSubsetMeasure G) + (uniformSubsetMeasure G)[Y] ^ 2 =
      rawMoment G 2 := by
    rw [hY_var, hY_mean, neg_sq, ← integral_prodQuotDiffReal (G := G),
      variance_add_sq_integral_prodQuotDiffReal]
  have hY_lt : {A : Finset G | Y A < 0} = {A : Finset G | 0 < prodQuotDiffReal A} := by
    ext A; simp [Y]
  have hY_gt : {A : Finset G | 0 < Y A} = {A : Finset G | prodQuotDiffReal A < 0} := by
    ext A; simp [Y]
  have hY_eq : {A : Finset G | Y A = 0} = {A : Finset G | prodQuotDiffReal A = 0} := by
    ext A; simp [Y]
  have hpart : (uniformSubsetMeasure G).real {A | Y A < 0} +
      (uniformSubsetMeasure G).real {A | Y A = 0} +
      (uniformSubsetMeasure G).real {A | 0 < Y A} = 1 := by
    rw [hY_lt, hY_eq, hY_gt]
    linarith [partition_measureReal_prodQuotDiffReal G]
  have hgap_real := gap_real_of_dom_ineq_mul hineq
  rw [show rawMoment G 1 ^ 2 = (uniformSubsetMeasure G)[Y] ^ 2 by rw [hY_mean, neg_sq],
    ← hY_m2, ← measureReal_zero_prodQuotDiffReal (G := G), ← hY_eq] at hgap_real
  have hgap := (cantelli_gap_iff_mul (variance_nonneg _ _) hY_pos).mpr hgap_real
  rw [isQuotientDominant_iff_measureReal, ← hY_lt, ← hY_gt]
  exact measureReal_lt_gt_of_cantelli Y hY_pos hpart hgap

/-- Non-vacuity guard for the ratio dominance inequality: if
`1 / 2 < M_1(G)^2 / ((2^{|G|} - B(G)) * M_2(G))`, then the denominator `(2^{|G|} - B(G)) * M_2(G)`
is strictly positive. -/
@[to_additive add_dom_ineq_den_pos
  /-- Non-vacuity guard for the additive ratio dominance inequality: if
  `1 / 2 < M_1(G)^2 / ((2^{|G|} - B(G)) * M_2(G))`, then the denominator
  `(2^{|G|} - B(G)) * M_2(G)` is strictly positive. -/]
theorem dom_ineq_den_pos {G : Type*} [Group G] [Fintype G]
    (hineq : (1 : ℝ) / 2 < (momentSum G 1 : ℝ) ^ 2 /
      (((2 ^ Fintype.card G - balancedCount G : ℕ) : ℝ) * (momentSum G 2 : ℝ))) :
    0 < ((2 ^ Fintype.card G - balancedCount G : ℕ) : ℝ) * (momentSum G 2 : ℝ) := by
  have hm2_nonneg : (0 : ℤ) ≤ momentSum G 2 := by
    rw [momentSum_def]
    exact Finset.sum_nonneg fun A _ ↦ sq_nonneg _
  have hm2_real : (0 : ℝ) ≤ (momentSum G 2 : ℝ) := by exact_mod_cast hm2_nonneg
  have hden_nonneg :
      0 ≤ ((2 ^ Fintype.card G - balancedCount G : ℕ) : ℝ) * (momentSum G 2 : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) hm2_real
  have hden_ne :
      ((2 ^ Fintype.card G - balancedCount G : ℕ) : ℝ) * (momentSum G 2 : ℝ) ≠ 0 := by
    intro hzero
    rw [hzero, div_zero] at hineq
    norm_num at hineq
  exact lt_of_le_of_ne hden_nonneg (Ne.symm hden_ne)

@[to_additive add_dom_ineq_mul_of_ratio]
private lemma dom_ineq_mul_of_ratio {G : Type*} [Group G] [Fintype G]
    (hineq : (1 : ℝ) / 2 < (momentSum G 1 : ℝ) ^ 2 /
      (((2 ^ Fintype.card G - balancedCount G : ℕ) : ℝ) * (momentSum G 2 : ℝ))) :
    ((2 ^ Fintype.card G - balancedCount G : ℤ) * momentSum G 2) <
      2 * (momentSum G 1) ^ 2 := by
  have hden := dom_ineq_den_pos hineq
  have hmul_real : ((2 ^ Fintype.card G - balancedCount G : ℕ) : ℝ) * (momentSum G 2 : ℝ) <
      2 * (momentSum G 1 : ℝ) ^ 2 := by
    have hlt := (lt_div_iff₀ hden).mp hineq
    linarith
  have hle : balancedCount G ≤ 2 ^ Fintype.card G := by
    have hpart := mptqCount_add_mqtpCount_add_balancedCount G
    omega
  have hsub_cast : ((2 ^ Fintype.card G - balancedCount G : ℕ) : ℝ) =
      (2 : ℝ) ^ Fintype.card G - (balancedCount G : ℝ) := by
    rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_ofNat]
  rw [← Int.cast_lt (R := ℝ)]
  push_cast
  rw [← hsub_cast]
  exact hmul_real

/-- Dominance inequality (product-dominant case): if
`1 / 2 < M_1(G)^2 / ((2^{|G|} - B(G)) * M_2(G))` and `M_1(G) > 0`, then `G` is
product-dominant. -/
@[to_additive isSumDominant_of_dom_ineq
  /-- Dominance inequality (sum-dominant case): if
  `1 / 2 < M_1(G)^2 / ((2^{|G|} - B(G)) * M_2(G))` and `M_1(G) > 0`, then `G` is
  sum-dominant. -/]
theorem isProductDominant_of_dom_ineq {G : Type*} [Group G] [Fintype G]
    (hineq : (1 : ℝ) / 2 < (momentSum G 1 : ℝ) ^ 2 /
      (((2 ^ Fintype.card G - balancedCount G : ℕ) : ℝ) * (momentSum G 2 : ℝ)))
    (hm1 : 0 < momentSum G 1) : IsProductDominant G :=
  isProductDominant_of_dom_ineq_mul hm1 (dom_ineq_mul_of_ratio hineq)

/-- Dominance inequality (quotient-dominant case): if
`1 / 2 < M_1(G)^2 / ((2^{|G|} - B(G)) * M_2(G))` and `M_1(G) < 0`, then `G` is
quotient-dominant. -/
@[to_additive isDiffDominant_of_dom_ineq
  /-- Dominance inequality (difference-dominant case): if
  `1 / 2 < M_1(G)^2 / ((2^{|G|} - B(G)) * M_2(G))` and `M_1(G) < 0`, then `G` is
  difference-dominant. -/]
theorem isQuotientDominant_of_dom_ineq {G : Type*} [Group G] [Fintype G]
    (hineq : (1 : ℝ) / 2 < (momentSum G 1 : ℝ) ^ 2 /
      (((2 ^ Fintype.card G - balancedCount G : ℕ) : ℝ) * (momentSum G 2 : ℝ)))
    (hm1 : momentSum G 1 < 0) : IsQuotientDominant G :=
  isQuotientDominant_of_dom_ineq_mul hm1 (dom_ineq_mul_of_ratio hineq)

/-- **Dominance inequality**: if `1 / 2 < M_1(G)^2 / ((2^{|G|} - B(G)) * M_2(G))`, then
`M_1(G) > 0` implies `G` is product-dominant and `M_1(G) < 0` implies `G` is quotient-dominant. -/
@[to_additive add_dom_ineq
  /-- **Additive dominance inequality**: if `1 / 2 < M_1(G)^2 / ((2^{|G|} - B(G)) * M_2(G))`,
  then `M_1(G) > 0` implies `G` is sum-dominant and `M_1(G) < 0` implies `G` is
  difference-dominant. -/]
theorem dom_ineq {G : Type*} [Group G] [Fintype G]
    (hineq : (1 : ℝ) / 2 < (momentSum G 1 : ℝ) ^ 2 /
      (((2 ^ Fintype.card G - balancedCount G : ℕ) : ℝ) * (momentSum G 2 : ℝ))) :
    (0 < momentSum G 1 → IsProductDominant G) ∧
      (momentSum G 1 < 0 → IsQuotientDominant G) :=
  ⟨fun hm1 ↦ isProductDominant_of_dom_ineq hineq hm1,
    fun hm1 ↦ isQuotientDominant_of_dom_ineq hineq hm1⟩

end DominanceInequality


section Witnesses

open scoped Pointwise

private lemma card_filter_eq_of_complement_sum {α : Type*} [Fintype α]
    (p : α → Prop) [DecidablePred p] (c k : ℕ) (hcard : Fintype.card α = c)
    (hnb : (∑ a : α, if p a then (0 : ℤ) else 1) = (k : ℤ)) :
    #{a : α | p a} = c - k := by
  have hsum : (∑ a : α, if p a then (1 : ℤ) else 0) +
      (∑ a : α, if p a then (0 : ℤ) else 1) = (c : ℤ) := by
    rw [← Finset.sum_add_distrib]
    calc ∑ a : α, ((if p a then (1 : ℤ) else 0) + if p a then (0 : ℤ) else 1) =
          ∑ _a : α, (1 : ℤ) := Finset.sum_congr rfl fun a _ ↦ by by_cases hp : p a <;> simp [hp]
      _ = (c : ℤ) := by simp [hcard]
  have hpos : (#{a : α | p a} : ℤ) = ∑ a : α, if p a then (1 : ℤ) else 0 := by
    rw [Finset.card_filter]; push_cast; rfl
  omega

private lemma dihedral_three_sum_powers (f : Finset (DihedralGroup 3) → ℤ)
    (hf0 : ∀ A : Finset (DihedralGroup 3), IsBalancedProdQuot A → f A = 0) :
    ∑ A : Finset (DihedralGroup 3), f A =
      (∑ A ∈ (Finset.univ : Finset (DihedralGroup 3)).powersetCard 2, f A) +
        (∑ A ∈ (Finset.univ : Finset (DihedralGroup 3)).powersetCard 3, f A) := by
  let s2 := (Finset.univ : Finset (DihedralGroup 3)).powersetCard 2
  let s3 := (Finset.univ : Finset (DihedralGroup 3)).powersetCard 3
  have hdisj : Disjoint s2 s3 := Finset.disjoint_left.mpr fun A h2 h3 ↦ by
    have c2 := (Finset.mem_powersetCard.mp h2).2
    have c3 := (Finset.mem_powersetCard.mp h3).2
    omega
  rw [← Finset.sum_union hdisj]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun A _ hA ↦ ?_
  apply hf0
  have hne2 : A.card ≠ 2 := fun h ↦
    hA (Finset.mem_union_left s3 (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, h⟩))
  have hne3 : A.card ≠ 3 := fun h ↦
    hA (Finset.mem_union_right s2 (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, h⟩))
  rcases le_or_gt A.card 1 with hle | hgt
  · exact isBalancedProdQuot_of_card_le_one hle
  · refine isBalancedProdQuot_of_two_mul_card_gt ?_
    rw [DihedralGroup.card]
    omega

/-- Concrete non-abelian joint-satisfiability witness on `DihedralGroup 3` (`|G| = 6`):
`M_1 = 24 > 0`, `M_2 = 36`, `B = 46`, and `M_1^2 / ((2^6 - B) * M_2) = 8 / 9 > 1 / 2`, so
`dom_ineq` yields `IsProductDominant (DihedralGroup 3)`. -/
theorem dihedral_three_dom_ineq_witness :
    momentSum (DihedralGroup 3) 1 = 24 ∧
      momentSum (DihedralGroup 3) 2 = 36 ∧
      balancedCount (DihedralGroup 3) = 46 ∧
      0 < momentSum (DihedralGroup 3) 1 ∧
      (1 : ℝ) / 2 < (momentSum (DihedralGroup 3) 1 : ℝ) ^ 2 /
        (((2 ^ Fintype.card (DihedralGroup 3) - balancedCount (DihedralGroup 3) : ℕ) : ℝ) *
          (momentSum (DihedralGroup 3) 2 : ℝ)) ∧
      IsProductDominant (DihedralGroup 3) := by
  have hm1_2 : ∑ A ∈ (Finset.univ : Finset (DihedralGroup 3)).powersetCard 2,
      (((A * A).card : ℤ) - ((A / A).card : ℤ)) = 12 := by decide
  have hm1_3 : ∑ A ∈ (Finset.univ : Finset (DihedralGroup 3)).powersetCard 3,
      (((A * A).card : ℤ) - ((A / A).card : ℤ)) = 12 := by decide
  have hm2_2 : ∑ A ∈ (Finset.univ : Finset (DihedralGroup 3)).powersetCard 2,
      (((A * A).card : ℤ) - ((A / A).card : ℤ)) ^ 2 = 24 := by decide
  have hm2_3 : ∑ A ∈ (Finset.univ : Finset (DihedralGroup 3)).powersetCard 3,
      (((A * A).card : ℤ) - ((A / A).card : ℤ)) ^ 2 = 12 := by decide
  have hnb_2 : ∑ A ∈ (Finset.univ : Finset (DihedralGroup 3)).powersetCard 2,
      (if (A * A).card = (A / A).card then (0 : ℤ) else 1) = 6 := by decide
  have hnb_3 : ∑ A ∈ (Finset.univ : Finset (DihedralGroup 3)).powersetCard 3,
      (if (A * A).card = (A / A).card then (0 : ℤ) else 1) = 12 := by decide
  have hm1 : momentSum (DihedralGroup 3) 1 = 24 := by
    rw [momentSum_def]
    simp_rw [pow_one]
    rw [dihedral_three_sum_powers _ fun A hA ↦ (prodQuotDiff_eq_zero_iff A).mpr hA]
    simp_rw [prodQuotDiff_def, prodSet_def, quotSet_def]
    rw [hm1_2, hm1_3]
    norm_num
  have hm2 : momentSum (DihedralGroup 3) 2 = 36 := by
    rw [momentSum_def, dihedral_three_sum_powers _ fun A hA ↦ by
      rw [(prodQuotDiff_eq_zero_iff A).mpr hA]; simp]
    simp_rw [prodQuotDiff_def, prodSet_def, quotSet_def]
    rw [hm2_2, hm2_3]
    norm_num
  have hbal : balancedCount (DihedralGroup 3) = 46 := by
    classical
    rw [balancedCount_def]
    refine card_filter_eq_of_complement_sum _ 64 18
      (by rw [Fintype.card_finset, DihedralGroup.card]; decide) ?_
    rw [dihedral_three_sum_powers _ fun A hA ↦ ite_eq_left_iff.mpr (absurd hA)]
    simp_rw [isBalancedProdQuot_iff, prodSet_def, quotSet_def]
    rw [hnb_2, hnb_3]
    norm_num
  have hineq : (1 : ℝ) / 2 < (momentSum (DihedralGroup 3) 1 : ℝ) ^ 2 /
      (((2 ^ Fintype.card (DihedralGroup 3) - balancedCount (DihedralGroup 3) : ℕ) : ℝ) *
        (momentSum (DihedralGroup 3) 2 : ℝ)) := by
    rw [hm1, hm2, hbal, DihedralGroup.card]
    norm_num
  have hm1_pos : 0 < momentSum (DihedralGroup 3) 1 := by omega
  exact ⟨hm1, hm2, hbal, hm1_pos, hineq, (dom_ineq hineq).1 hm1_pos⟩

private lemma zmod_seven_sum_powersetCard_three (f : Finset (ZMod 7) → ℤ)
    (hf0 : ∀ A : Finset (ZMod 7), IsBalancedSumDiff A → f A = 0) :
    ∑ A : Finset (ZMod 7), f A =
      ∑ A ∈ (Finset.univ : Finset (ZMod 7)).powersetCard 3, f A := by
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun A _ hA ↦ ?_
  apply hf0
  have hne3 : A.card ≠ 3 := fun h ↦
    hA (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ A, h⟩)
  rcases le_or_gt A.card 2 with hle | hgt
  · exact isBalancedSumDiff_of_card_le_two hle
  · refine isBalancedSumDiff_of_two_mul_card_gt ?_
    rw [ZMod.card]
    omega

/-- Concrete additive joint-satisfiability witness on `ZMod 7` (`|G| = 7`):
`M_1 = -14 < 0`, `M_2 = 14`, `B = 114`, and `M_1^2 / ((2^7 - B) * M_2) = 1 > 1 / 2`, so
`add_dom_ineq` yields `IsDiffDominant (ZMod 7)`. -/
theorem zmod_seven_dom_ineq_witness :
    addMomentSum (ZMod 7) 1 = -14 ∧
      addMomentSum (ZMod 7) 2 = 14 ∧
      balancedSumDiffCount (ZMod 7) = 114 ∧
      addMomentSum (ZMod 7) 1 < 0 ∧
      (1 : ℝ) / 2 < (addMomentSum (ZMod 7) 1 : ℝ) ^ 2 /
        (((2 ^ Fintype.card (ZMod 7) - balancedSumDiffCount (ZMod 7) : ℕ) : ℝ) *
          (addMomentSum (ZMod 7) 2 : ℝ)) ∧
      IsDiffDominant (ZMod 7) := by
  have hm1_3 : ∑ A ∈ (Finset.univ : Finset (ZMod 7)).powersetCard 3,
      (((A + A).card : ℤ) - ((A - A).card : ℤ)) = -14 := by decide
  have hm2_3 : ∑ A ∈ (Finset.univ : Finset (ZMod 7)).powersetCard 3,
      (((A + A).card : ℤ) - ((A - A).card : ℤ)) ^ 2 = 14 := by decide
  have hnb_3 : ∑ A ∈ (Finset.univ : Finset (ZMod 7)).powersetCard 3,
      (if (A + A).card = (A - A).card then (0 : ℤ) else 1) = 14 := by decide
  have hm1 : addMomentSum (ZMod 7) 1 = -14 := by
    rw [addMomentSum_def]
    simp_rw [pow_one]
    rw [zmod_seven_sum_powersetCard_three _ fun A hA ↦
      (sumDiffDiff_eq_zero_iff A).mpr hA]
    simp_rw [sumDiffDiff_def, sumSet_def, diffSet_def]
    exact hm1_3
  have hm2 : addMomentSum (ZMod 7) 2 = 14 := by
    rw [addMomentSum_def, zmod_seven_sum_powersetCard_three _ fun A hA ↦ by
      rw [(sumDiffDiff_eq_zero_iff A).mpr hA]; simp]
    simp_rw [sumDiffDiff_def, sumSet_def, diffSet_def]
    exact hm2_3
  have hbal : balancedSumDiffCount (ZMod 7) = 114 := by
    classical
    rw [balancedSumDiffCount_def]
    refine card_filter_eq_of_complement_sum _ 128 14
      (by rw [Fintype.card_finset, ZMod.card]; norm_num) ?_
    rw [zmod_seven_sum_powersetCard_three _ fun A hA ↦ ite_eq_left_iff.mpr (absurd hA)]
    simp_rw [isBalancedSumDiff_iff, sumSet_def, diffSet_def]
    exact hnb_3
  have hineq : (1 : ℝ) / 2 < (addMomentSum (ZMod 7) 1 : ℝ) ^ 2 /
      (((2 ^ Fintype.card (ZMod 7) - balancedSumDiffCount (ZMod 7) : ℕ) : ℝ) *
        (addMomentSum (ZMod 7) 2 : ℝ)) := by
    rw [hm1, hm2, hbal, ZMod.card]
    norm_num
  have hm1_neg : addMomentSum (ZMod 7) 1 < 0 := by omega
  exact ⟨hm1, hm2, hbal, hm1_neg, hineq, (add_dom_ineq hineq).2 hm1_neg⟩

private def mulFinsetEquivDom (A : Type*) : Finset A ≃ Finset (Multiplicative A) where
  toFun S := S.map Multiplicative.ofAdd.toEmbedding
  invFun B := B.map Multiplicative.toAdd.toEmbedding
  left_inv S := by ext a; simp
  right_inv B := by ext a; simp

private lemma prodSet_map_ofAdd_dom {A : Type*} [AddGroup A] (S : Finset A) :
    (prodSet (S.map Multiplicative.ofAdd.toEmbedding)) =
      (sumSet S).map Multiplicative.ofAdd.toEmbedding := by
  ext x; rcases x with a
  simp only [mem_prodSet_iff, Finset.mem_map, Equiv.coe_toEmbedding, mem_sumSet_iff]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, h⟩ ↦ ⟨x + y, ⟨x, hx, y, hy, rfl⟩, h⟩,
    fun ⟨_, ⟨x, hx, y, hy, rfl⟩, h⟩ ↦ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, h⟩⟩

private lemma quotSet_map_ofAdd_dom {A : Type*} [AddGroup A] (S : Finset A) :
    (quotSet (S.map Multiplicative.ofAdd.toEmbedding)) =
      (diffSet S).map Multiplicative.ofAdd.toEmbedding := by
  ext x; rcases x with a
  simp only [mem_quotSet_iff, Finset.mem_map, Equiv.coe_toEmbedding, mem_diffSet_iff]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, h⟩ ↦
      ⟨x - y, ⟨x, hx, y, hy, rfl⟩, by simpa [sub_eq_add_neg] using h⟩,
    fun ⟨_, ⟨x, hx, y, hy, rfl⟩, h⟩ ↦
      ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, by simpa [sub_eq_add_neg] using h⟩⟩

private lemma prodQuotDiff_map_ofAdd_dom {A : Type*} [AddGroup A] (S : Finset A) :
    (prodQuotDiff (S.map Multiplicative.ofAdd.toEmbedding)) = (sumDiffDiff S) := by
  rw [prodQuotDiff_def, sumDiffDiff_def, prodSet_map_ofAdd_dom,
    quotSet_map_ofAdd_dom, Finset.card_map, Finset.card_map]

private lemma momentSum_multiplicative_eq (A : Type*) [AddGroup A] [Fintype A] (r : ℕ) :
    momentSum (Multiplicative A) r = addMomentSum A r := by
  rw [momentSum_def, addMomentSum_def]
  exact (Fintype.sum_equiv (mulFinsetEquivDom A) _ _ fun S ↦ by
    change (sumDiffDiff S) ^ r = (prodQuotDiff (S.map Multiplicative.ofAdd.toEmbedding)) ^ r
    rw [prodQuotDiff_map_ofAdd_dom]).symm

private lemma balancedCount_multiplicative_eq (A : Type*) [AddGroup A] [Fintype A] :
    balancedCount (Multiplicative A) = balancedSumDiffCount A := by
  classical
  rw [balancedCount_def, balancedSumDiffCount_def]
  refine (Finset.card_bij (fun S _ ↦ S.map Multiplicative.ofAdd.toEmbedding)
    (fun S hS ↦ ?_) (fun _ _ _ _ h ↦ (mulFinsetEquivDom A).injective h) (fun B hB ↦ ?_)).symm
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← sumDiffDiff_eq_zero_iff,
      ← prodQuotDiff_eq_zero_iff] at hS ⊢
    rwa [prodQuotDiff_map_ofAdd_dom]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← prodQuotDiff_eq_zero_iff]
      at hB
    refine ⟨B.map Multiplicative.toAdd.toEmbedding, ?_, (mulFinsetEquivDom A).apply_symm_apply B⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← sumDiffDiff_eq_zero_iff]
    have hB_eq : (B.map Multiplicative.toAdd.toEmbedding).map Multiplicative.ofAdd.toEmbedding =
        B := (mulFinsetEquivDom A).apply_symm_apply B
    rw [← prodQuotDiff_map_ofAdd_dom, hB_eq]
    exact hB

/-- Concrete multiplicative abelian joint-satisfiability witness on `Multiplicative (ZMod 7)`:
`M_1 = -14 < 0`, `M_2 = 14`, `B = 114`, and `M_1^2 / ((2^7 - B) * M_2) = 1 > 1 / 2`, so
`dom_ineq` yields `IsQuotientDominant (Multiplicative (ZMod 7))`. -/
theorem multiplicative_zmod_seven_dom_ineq_witness :
    momentSum (Multiplicative (ZMod 7)) 1 = -14 ∧
      momentSum (Multiplicative (ZMod 7)) 2 = 14 ∧
      balancedCount (Multiplicative (ZMod 7)) = 114 ∧
      momentSum (Multiplicative (ZMod 7)) 1 < 0 ∧
      (1 : ℝ) / 2 < (momentSum (Multiplicative (ZMod 7)) 1 : ℝ) ^ 2 /
        (((2 ^ Fintype.card (Multiplicative (ZMod 7)) -
          balancedCount (Multiplicative (ZMod 7)) : ℕ) : ℝ) *
          (momentSum (Multiplicative (ZMod 7)) 2 : ℝ)) ∧
      IsQuotientDominant (Multiplicative (ZMod 7)) := by
  have hz := zmod_seven_dom_ineq_witness
  have hm1 : momentSum (Multiplicative (ZMod 7)) 1 = -14 := by
    rw [momentSum_multiplicative_eq]; exact hz.1
  have hm2 : momentSum (Multiplicative (ZMod 7)) 2 = 14 := by
    rw [momentSum_multiplicative_eq]; exact hz.2.1
  have hbal : balancedCount (Multiplicative (ZMod 7)) = 114 := by
    rw [balancedCount_multiplicative_eq]; exact hz.2.2.1
  have hm1_neg : momentSum (Multiplicative (ZMod 7)) 1 < 0 := by omega
  have hineq : (1 : ℝ) / 2 < (momentSum (Multiplicative (ZMod 7)) 1 : ℝ) ^ 2 /
      (((2 ^ Fintype.card (Multiplicative (ZMod 7)) -
        balancedCount (Multiplicative (ZMod 7)) : ℕ) : ℝ) *
        (momentSum (Multiplicative (ZMod 7)) 2 : ℝ)) := by
    rw [hm1, hm2, hbal, Fintype.card_multiplicative, ZMod.card]
    norm_num
  exact ⟨hm1, hm2, hbal, hm1_neg, hineq, (dom_ineq hineq).2 hm1_neg⟩

end Witnesses

end Papers.arxiv_2610_12912
