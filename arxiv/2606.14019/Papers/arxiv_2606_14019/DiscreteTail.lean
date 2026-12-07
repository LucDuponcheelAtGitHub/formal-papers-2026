module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Vila, Eduardo Nakano, Cecilia
   Castro, "Tail representations for absolute, signed-power, inverse, and logarithmic moments",
   arXiv:2606.14019 (v2), https://arxiv.org/abs/2606.14019. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.PNat.Equiv
public import Papers.arxiv_2606_14019.SignedPower
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.Probability.Cdf

/-!
# Lattice Tail Sums and Summation by Parts on the Integers

This module formalizes Sections 3.2 and 3.3 (Theorem 3.2, `\label{thm:integer}`, and Corollary 3.3,
`\label{cor:lattice-criterion}`) of Roberto Vila, Eduardo Nakano, and Cecilia Castro, *Tail
representations for absolute, signed-power, inverse, and logarithmic moments*
(`arXiv:2606.14019v2`).

## Main definitions and results

* `deltaPow`, `deltaPow_nonneg`, `deltaPow_pos`, `deltaPow_one`: lattice forward differences
  $\Delta_p(k) = (k + 1)^p - k^p$.
* `posMomentENNReal_eq_tsum_cdf_of_int`, `negMomentENNReal_eq_tsum_cdf_of_int`,
  `negMomentENNReal_eq_tsum_pnat_cdf_of_int`, `absMomentENNReal_eq_tsum_cdf_of_int`,
  `summable_deltaPow_mul_one_sub_cdf_of_int`, `summable_deltaPow_mul_cdf_neg_of_int`,
  `posMoment_eq_tsum_cdf_of_int`, `negMoment_eq_tsum_cdf_of_int`,
  `absMoment_eq_tsum_cdf_of_int`, `signedMoment_eq_tsum_cdf_of_int`,
  `integral_eq_tsum_cdf_of_int`, `integral_eq_tsum_tail_of_int`: discrete tail-sum
  representations for integer-valued random variables (Theorem 3.2).
* `tendsto_deltaPow_div_rpow`, `integrable_rpow_iff_summable_tail_of_nat`,
  `integrable_rpow_iff_summable_one_sub_cdf_of_nat`: asymptotic equivalence
  $\Delta_p(k) \sim p k^{p-1}$ and the tail summability criterion on the nonnegative integers
  (Corollary 3.3).

All proofs are complete under standard Lean axioms.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2606_14019

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem mul_lintegral_rpow_Ioc {b c p : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c) (hp : 0 < p) :
    ENNReal.ofReal p * (∫⁻ t in Ioc b c, ENNReal.ofReal (t ^ (p - 1))) =
      ENNReal.ofReal (c ^ p - b ^ p) := by
  have hc : 0 ≤ c := hb.trans hbc
  have hp1 : -1 < p - 1 := by linarith
  have hIoc (a : ℝ) (ha : 0 ≤ a) :
      ENNReal.ofReal p * (∫⁻ t in Ioc (0 : ℝ) a, ENNReal.ofReal (t ^ (p - 1))) =
        ENNReal.ofReal (a ^ p) := by
    rw [← setLIntegral_congr Ioo_ae_eq_Ioc, TauCeti.lintegral_ofReal_rpow_Ioo hp1 ha,
      sub_add_cancel, ← ENNReal.ofReal_mul hp.le, mul_div_cancel₀ _ hp.ne']
  have hunion :
      (∫⁻ t in Ioc (0 : ℝ) b, ENNReal.ofReal (t ^ (p - 1))) +
        (∫⁻ t in Ioc b c, ENNReal.ofReal (t ^ (p - 1))) =
      ∫⁻ t in Ioc (0 : ℝ) c, ENNReal.ofReal (t ^ (p - 1)) := by
    rw [← lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
      Ioc_union_Ioc_eq_Ioc hb hbc]
  have hmul :
      ENNReal.ofReal p * (∫⁻ t in Ioc (0 : ℝ) b, ENNReal.ofReal (t ^ (p - 1))) +
        ENNReal.ofReal p * (∫⁻ t in Ioc b c, ENNReal.ofReal (t ^ (p - 1))) =
      ENNReal.ofReal p * (∫⁻ t in Ioc (0 : ℝ) c, ENNReal.ofReal (t ^ (p - 1))) := by
    rw [← mul_add, hunion]
  rw [hIoc b hb, hIoc c hc] at hmul
  have hle : b ^ p ≤ c ^ p := Real.rpow_le_rpow hb hbc hp.le
  have hsub : ENNReal.ofReal (b ^ p) + ENNReal.ofReal (c ^ p - b ^ p) = ENNReal.ofReal (c ^ p) := by
    rw [← ENNReal.ofReal_add (Real.rpow_nonneg hb p) (sub_nonneg.mpr hle), add_sub_cancel]
  exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp (hmul.trans hsub.symm)

private theorem mul_lintegral_rpow_tail_Ioc {P : Measure Ω} {Y : Ω → ℝ} {b c p : ℝ}
    (hb : 0 ≤ b) (hbc : b ≤ c) (hp : 0 < p)
    (hconst : ∀ t ∈ Ioo b c, P {ω | t < Y ω} = P {ω | b < Y ω}) :
    ENNReal.ofReal p *
        (∫⁻ t in Ioc b c, ENNReal.ofReal (t ^ (p - 1)) * P {ω | t < Y ω}) =
      ENNReal.ofReal (c ^ p - b ^ p) * P {ω | b < Y ω} := by
  have hcongr :
      (∫⁻ t in Ioc b c, ENNReal.ofReal (t ^ (p - 1)) * P {ω | t < Y ω}) =
        (∫⁻ t in Ioc b c, ENNReal.ofReal (t ^ (p - 1))) * P {ω | b < Y ω} := by
    rw [← setLIntegral_congr Ioo_ae_eq_Ioc, ← setLIntegral_congr Ioo_ae_eq_Ioc,
      ← lintegral_mul_const _ (by fun_prop)]
    exact setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by rw [hconst t ht]
  rw [hcongr, ← mul_assoc, mul_lintegral_rpow_Ioc hb hbc hp]

/-! ### Section 3.2: Integer-valued variables (Theorem 3.2, `thm:integer`) -/

/-- The lattice forward difference $\Delta_p(k) = (k + 1)^p - k^p$ for $p > 0$ and
$k \in \mathbb{N}$. -/
def deltaPow (p : ℝ) (k : ℕ) : ℝ := ((k : ℝ) + 1) ^ p - (k : ℝ) ^ p

theorem deltaPow_def (p : ℝ) (k : ℕ) :
    deltaPow p k = ((k : ℝ) + 1) ^ p - (k : ℝ) ^ p := by rfl

theorem deltaPow_nonneg {p : ℝ} (hp : 0 ≤ p) (k : ℕ) : 0 ≤ deltaPow p k :=
  sub_nonneg.mpr (Real.rpow_le_rpow (Nat.cast_nonneg k) (by linarith) hp)

theorem deltaPow_pos {p : ℝ} (hp : 0 < p) (k : ℕ) : 0 < deltaPow p k :=
  sub_pos.mpr (Real.rpow_lt_rpow (Nat.cast_nonneg k) (by linarith) hp)

@[simp]
theorem deltaPow_one (k : ℕ) : deltaPow 1 k = 1 := by
  rw [deltaPow_def, Real.rpow_one, Real.rpow_one, add_sub_cancel_left]

private theorem Ioi_zero_eq_iUnion_Ioc_nat :
    Ioi (0 : ℝ) = ⋃ k : ℕ, Ioc (k : ℝ) ((k : ℝ) + 1) := by
  ext t
  simp only [mem_Ioi, mem_iUnion, mem_Ioc]
  constructor
  · intro ht
    rcases eq_or_ne ⌈t⌉₊ 0 with h0 | hne
    · exact absurd (Nat.ceil_eq_zero.mp h0) (not_le.mpr ht)
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
      refine ⟨k, lt_of_not_ge fun h1 ↦ ?_, ?_⟩
      · have h2 : ⌈t⌉₊ ≤ k := Nat.ceil_le.mpr h1
        omega
      · have h3 : t ≤ (⌈t⌉₊ : ℝ) := Nat.le_ceil t
        rw [hk] at h3
        push_cast at h3
        exact h3
  · rintro ⟨k, hkt, _⟩
    exact lt_of_le_of_lt (Nat.cast_nonneg k) hkt

private theorem pairwise_disjoint_Ioc_nat :
    Pairwise (Disjoint on fun k : ℕ ↦ Ioc (k : ℝ) ((k : ℝ) + 1)) := by
  intro i j hij
  rcases lt_trichotomy i j with hlt | rfl | hlt
  · exact Ioc_disjoint_Ioc_of_le (by exact_mod_cast Nat.succ_le_of_lt hlt)
  · exact absurd rfl hij
  · exact (Ioc_disjoint_Ioc_of_le (by exact_mod_cast Nat.succ_le_of_lt hlt)).symm

private theorem measure_posPart_gt_const_of_int {P : Measure Ω}
    {X : Ω → ℝ} (hInt : ∀ᵐ ω ∂P, ∃ n : ℤ, X ω = n) (k : ℕ) :
    ∀ t ∈ Ioo (k : ℝ) ((k : ℝ) + 1),
      P {ω | t < (X ω)⁺} = P {ω | (k : ℝ) < (X ω)⁺} := by
  intro t ht
  refine measure_congr ?_
  filter_upwards [hInt] with ω ⟨n, hn⟩
  simp only [posPart_def, lt_sup_iff, hn]
  have hk0 : ¬ t < (0 : ℝ) := not_lt.mpr ((Nat.cast_nonneg k).trans ht.1.le)
  have hk0' : ¬ (k : ℝ) < (0 : ℝ) := not_lt.mpr (Nat.cast_nonneg k)
  simp only [hk0, hk0', or_false]
  refine ⟨fun h ↦ ht.1.trans h, fun h ↦ ?_⟩
  have hnk : (k : ℤ) < n := by exact_mod_cast h
  have hn1' : ((k : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hnk
  exact lt_of_lt_of_le ht.2 hn1'

private theorem measure_negPart_gt_const_of_int {P : Measure Ω}
    {X : Ω → ℝ} (hInt : ∀ᵐ ω ∂P, ∃ n : ℤ, X ω = n) (k : ℕ) :
    ∀ t ∈ Ioo (k : ℝ) ((k : ℝ) + 1),
      P {ω | t < (X ω)⁻} = P {ω | (k : ℝ) < (X ω)⁻} := by
  intro t ht
  refine measure_congr ?_
  filter_upwards [hInt] with ω ⟨n, hn⟩
  simp only [negPart_def, lt_sup_iff, hn]
  have hk0 : ¬ t < (0 : ℝ) := not_lt.mpr ((Nat.cast_nonneg k).trans ht.1.le)
  have hk0' : ¬ (k : ℝ) < (0 : ℝ) := not_lt.mpr (Nat.cast_nonneg k)
  simp only [hk0, hk0', or_false]
  refine ⟨fun h ↦ ht.1.trans h, fun h ↦ ?_⟩
  have hnk : (k : ℤ) < -n := by exact_mod_cast h
  have hn1' : ((k : ℝ) + 1) ≤ -(n : ℝ) := by exact_mod_cast hnk
  exact lt_of_lt_of_le ht.2 hn1'

/-- **Theorem 3.2 (`eq:integer-positive`, extended-valued form).**
If $X$ is integer-valued a.s. and $p > 0$, then
$$M_p^+(X) = \sum_{k=0}^\infty \Delta_p(k)\{1 - F_X(k)\} \in [0, \infty].$$ -/
theorem posMomentENNReal_eq_tsum_cdf_of_int {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) (hInt : ∀ᵐ ω ∂P, ∃ n : ℤ, X ω = n)
    {p : ℝ} (hp : 0 < p) :
    posMomentENNReal P X p =
      ∑' k : ℕ, ENNReal.ofReal (deltaPow p k * (1 - cdf (P.map X) k)) := by
  rw [posMomentENNReal_def,
    lintegral_rpow_eq_tail_integral (ae_of_all P fun ω ↦ posPart_nonneg (X ω))
      (aemeasurable_posPart hX) hp,
    Ioi_zero_eq_iUnion_Ioc_nat,
    lintegral_iUnion (fun _ ↦ measurableSet_Ioc) pairwise_disjoint_Ioc_nat,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [mul_lintegral_rpow_tail_Ioc (Nat.cast_nonneg k) (by linarith) hp
      (measure_posPart_gt_const_of_int hInt k),
    ← deltaPow_def, measure_posPart_gt hX (Nat.cast_nonneg k),
    ← ENNReal.ofReal_mul (deltaPow_nonneg hp.le k)]

private theorem measure_negPart_gt_eq_cdf_neg_succ {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) (hInt : ∀ᵐ ω ∂P, ∃ n : ℤ, X ω = n) (k : ℕ) :
    P {ω | (k : ℝ) < (X ω)⁻} = ENNReal.ofReal (cdf (P.map X) (-((k + 1 : ℕ) : ℝ))) := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  have hset : ({ω | (k : ℝ) < (X ω)⁻} : Set Ω) =ᵐ[P]
      {ω | X ω ≤ -((k + 1 : ℕ) : ℝ)} := by
    filter_upwards [hInt] with ω ⟨n, hn⟩
    simp only [negPart_def, lt_sup_iff, hn]
    have hk0 : ¬ (k : ℝ) < (0 : ℝ) := not_lt.mpr (Nat.cast_nonneg k)
    simp only [hk0, or_false]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hnk : (k : ℤ) < -n := by exact_mod_cast h
      have hn1 : n ≤ -((k + 1 : ℕ) : ℤ) := by omega
      exact_mod_cast hn1
    · have hn1 : n ≤ -((k + 1 : ℕ) : ℤ) := by exact_mod_cast h
      have hnk : (k : ℤ) < -n := by omega
      exact_mod_cast hnk
  rw [measure_congr hset]
  have hm : P {ω | X ω ≤ -((k + 1 : ℕ) : ℝ)} =
      ENNReal.ofReal (P.real {ω | X ω ≤ -((k + 1 : ℕ) : ℝ)}) := by
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
  have hcdf : cdf (P.map X) (-((k + 1 : ℕ) : ℝ)) =
      P.real {ω | X ω ≤ -((k + 1 : ℕ) : ℝ)} :=
    Measure.cdf_map P X hX (-((k + 1 : ℕ) : ℝ))
  rw [hm, hcdf]

/-- **Theorem 3.2 (`eq:integer-negative`, 0-indexed extended-valued form).**
If $X$ is integer-valued a.s. and $p > 0$, then
$$M_p^-(X) = \sum_{k=0}^\infty \Delta_p(k) F_X(-k - 1) \in [0, \infty].$$ -/
theorem negMomentENNReal_eq_tsum_cdf_of_int {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) (hInt : ∀ᵐ ω ∂P, ∃ n : ℤ, X ω = n)
    {p : ℝ} (hp : 0 < p) :
    negMomentENNReal P X p =
      ∑' k : ℕ, ENNReal.ofReal (deltaPow p k * cdf (P.map X) (-((k + 1 : ℕ) : ℝ))) := by
  rw [negMomentENNReal_def,
    lintegral_rpow_eq_tail_integral (ae_of_all P fun ω ↦ negPart_nonneg (X ω))
      (aemeasurable_negPart hX) hp,
    Ioi_zero_eq_iUnion_Ioc_nat,
    lintegral_iUnion (fun _ ↦ measurableSet_Ioc) pairwise_disjoint_Ioc_nat,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [mul_lintegral_rpow_tail_Ioc (Nat.cast_nonneg k) (by linarith) hp
      (measure_negPart_gt_const_of_int hInt k),
    ← deltaPow_def, measure_negPart_gt_eq_cdf_neg_succ hX hInt k,
    ← ENNReal.ofReal_mul (deltaPow_nonneg hp.le k)]

/-- **Theorem 3.2 (`eq:integer-negative`, 1-indexed `ℕ+` extended-valued form).**
If $X$ is integer-valued a.s. and $p > 0$, then
$$M_p^-(X) = \sum_{k=1}^\infty \Delta_p(k - 1) F_X(-k) \in [0, \infty].$$ -/
theorem negMomentENNReal_eq_tsum_pnat_cdf_of_int {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) (hInt : ∀ᵐ ω ∂P, ∃ n : ℤ, X ω = n)
    {p : ℝ} (hp : 0 < p) :
    negMomentENNReal P X p =
      ∑' k : ℕ+, ENNReal.ofReal (deltaPow p ((k : ℕ) - 1) * cdf (P.map X) (-(k : ℝ))) := by
  rw [negMomentENNReal_eq_tsum_cdf_of_int hX hInt hp,
    ← Equiv.tsum_eq Equiv.pnatEquivNat.symm (f := fun k : ℕ+ ↦
      ENNReal.ofReal (deltaPow p ((k : ℕ) - 1) * cdf (P.map X) (-(k : ℝ))))]
  simp [Equiv.pnatEquivNat]

/-- **Theorem 3.2 (extended-valued absolute moment `A_p(X) = M_p^+(X) + M_p^-(X)`).** -/
theorem absMomentENNReal_eq_tsum_cdf_of_int {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) (hInt : ∀ᵐ ω ∂P, ∃ n : ℤ, X ω = n)
    {p : ℝ} (hp : 0 < p) :
    absMomentENNReal P X p =
      (∑' k : ℕ, ENNReal.ofReal (deltaPow p k * (1 - cdf (P.map X) k))) +
        ∑' k : ℕ+, ENNReal.ofReal (deltaPow p ((k : ℕ) - 1) * cdf (P.map X) (-(k : ℝ))) := by
  rw [absMomentENNReal_eq_add hX hp, posMomentENNReal_eq_tsum_cdf_of_int hX hInt hp,
    negMomentENNReal_eq_tsum_pnat_cdf_of_int hX hInt hp]

/-- Summability of the upper discrete tail series when `(X_+)^p` is integrable. -/
theorem summable_deltaPow_mul_one_sub_cdf_of_int {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) (hInt : ∀ᵐ ω ∂P, ∃ n : ℤ, X ω = n)
    {p : ℝ} (hp : 0 < p) (hpos : Integrable (fun ω ↦ (X ω)⁺ ^ p) P) :
    Summable (fun k : ℕ ↦ deltaPow p k * (1 - cdf (P.map X) k)) := by
  have hnn : 0 ≤ᵐ[P] fun ω ↦ (X ω)⁺ ^ p :=
    ae_of_all P fun ω ↦ Real.rpow_nonneg (posPart_nonneg _) p
  have hlt : posMomentENNReal P X p < ⊤ := by
    rw [posMomentENNReal_def]
    exact (hasFiniteIntegral_iff_ofReal hnn).mp hpos.hasFiniteIntegral
  rw [posMomentENNReal_eq_tsum_cdf_of_int hX hInt hp] at hlt
  exact (ENNReal.summable_toReal hlt.ne).congr fun k ↦
    ENNReal.toReal_ofReal (mul_nonneg (deltaPow_nonneg hp.le k) (sub_nonneg.mpr (cdf_le_one _ _)))

/-- Summability of the lower discrete tail series when `(X_-)^p` is integrable. -/
theorem summable_deltaPow_mul_cdf_neg_of_int {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) (hInt : ∀ᵐ ω ∂P, ∃ n : ℤ, X ω = n)
    {p : ℝ} (hp : 0 < p) (hneg : Integrable (fun ω ↦ (X ω)⁻ ^ p) P) :
    Summable (fun k : ℕ+ ↦ deltaPow p ((k : ℕ) - 1) * cdf (P.map X) (-(k : ℝ))) := by
  have hnn : 0 ≤ᵐ[P] fun ω ↦ (X ω)⁻ ^ p :=
    ae_of_all P fun ω ↦ Real.rpow_nonneg (negPart_nonneg _) p
  have hlt : negMomentENNReal P X p < ⊤ := by
    rw [negMomentENNReal_def]
    exact (hasFiniteIntegral_iff_ofReal hnn).mp hneg.hasFiniteIntegral
  rw [negMomentENNReal_eq_tsum_pnat_cdf_of_int hX hInt hp] at hlt
  exact (ENNReal.summable_toReal hlt.ne).congr fun k ↦
    ENNReal.toReal_ofReal (mul_nonneg (deltaPow_nonneg hp.le _) (cdf_nonneg _ _))

/-- **Theorem 3.2 (`eq:integer-positive`, Bochner `ℝ` form).** -/
theorem posMoment_eq_tsum_cdf_of_int {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) (hInt : ∀ᵐ ω ∂P, ∃ n : ℤ, X ω = n)
    {p : ℝ} (hp : 0 < p) (hpos : Integrable (fun ω ↦ (X ω)⁺ ^ p) P) :
    posMoment P X p = ∑' k : ℕ, deltaPow p k * (1 - cdf (P.map X) k) := by
  have hnn : 0 ≤ᵐ[P] fun ω ↦ (X ω)⁺ ^ p :=
    ae_of_all P fun ω ↦ Real.rpow_nonneg (posPart_nonneg _) p
  have hsum := summable_deltaPow_mul_one_sub_cdf_of_int hX hInt hp hpos
  have hterm_nn (k : ℕ) : 0 ≤ deltaPow p k * (1 - cdf (P.map X) k) :=
    mul_nonneg (deltaPow_nonneg hp.le k) (sub_nonneg.mpr (cdf_le_one _ _))
  rw [posMoment_def, integral_eq_lintegral_of_nonneg_ae hnn hpos.aestronglyMeasurable,
    ← posMomentENNReal_def, posMomentENNReal_eq_tsum_cdf_of_int hX hInt hp,
    ← ENNReal.ofReal_tsum_of_nonneg hterm_nn hsum, ENNReal.toReal_ofReal (tsum_nonneg hterm_nn)]

/-- **Theorem 3.2 (`eq:integer-negative`, Bochner `ℝ` form).** -/
theorem negMoment_eq_tsum_cdf_of_int {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) (hInt : ∀ᵐ ω ∂P, ∃ n : ℤ, X ω = n)
    {p : ℝ} (hp : 0 < p) (hneg : Integrable (fun ω ↦ (X ω)⁻ ^ p) P) :
    negMoment P X p =
      ∑' k : ℕ+, deltaPow p ((k : ℕ) - 1) * cdf (P.map X) (-(k : ℝ)) := by
  have hnn : 0 ≤ᵐ[P] fun ω ↦ (X ω)⁻ ^ p :=
    ae_of_all P fun ω ↦ Real.rpow_nonneg (negPart_nonneg _) p
  have hsum := summable_deltaPow_mul_cdf_neg_of_int hX hInt hp hneg
  have hterm_nn (k : ℕ+) : 0 ≤ deltaPow p ((k : ℕ) - 1) * cdf (P.map X) (-(k : ℝ)) :=
    mul_nonneg (deltaPow_nonneg hp.le _) (cdf_nonneg _ _)
  rw [negMoment_def, integral_eq_lintegral_of_nonneg_ae hnn hneg.aestronglyMeasurable,
    ← negMomentENNReal_def, negMomentENNReal_eq_tsum_pnat_cdf_of_int hX hInt hp,
    ← ENNReal.ofReal_tsum_of_nonneg hterm_nn hsum, ENNReal.toReal_ofReal (tsum_nonneg hterm_nn)]

/-- **Theorem 3.2 (Bochner absolute moment `A_p(X) = M_p^+(X) + M_p^-(X)`).** -/
theorem absMoment_eq_tsum_cdf_of_int {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) (hInt : ∀ᵐ ω ∂P, ∃ n : ℤ, X ω = n)
    {p : ℝ} (hp : 0 < p) (hAbs : Integrable (fun ω ↦ |X ω| ^ p) P) :
    absMoment P X p =
      (∑' k : ℕ, deltaPow p k * (1 - cdf (P.map X) k)) +
        ∑' k : ℕ+, deltaPow p ((k : ℕ) - 1) * cdf (P.map X) (-(k : ℝ)) := by
  rw [absMoment_eq_add hX hp hAbs,
    posMoment_eq_tsum_cdf_of_int hX hInt hp (integrable_posPart_rpow hX hp hAbs),
    negMoment_eq_tsum_cdf_of_int hX hInt hp (integrable_negPart_rpow hX hp hAbs)]

/-- **Theorem 3.2 (Bochner signed-power moment `S_p(X) = M_p^+(X) - M_p^-(X)`).** -/
theorem signedMoment_eq_tsum_cdf_of_int {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) (hInt : ∀ᵐ ω ∂P, ∃ n : ℤ, X ω = n)
    {p : ℝ} (hp : 0 < p) (hAbs : Integrable (fun ω ↦ |X ω| ^ p) P) :
    signedMoment P X p =
      (∑' k : ℕ, deltaPow p k * (1 - cdf (P.map X) k)) -
        ∑' k : ℕ+, deltaPow p ((k : ℕ) - 1) * cdf (P.map X) (-(k : ℝ)) := by
  rw [signedMoment_eq_sub hX hp hAbs,
    posMoment_eq_tsum_cdf_of_int hX hInt hp (integrable_posPart_rpow hX hp hAbs),
    negMoment_eq_tsum_cdf_of_int hX hInt hp (integrable_negPart_rpow hX hp hAbs)]

/-- **Theorem 3.2 (`eq:integer-mean`, CDF form).**
If $X$ is integer-valued a.s. and $\mathbb{E}[|X|] < \infty$, then
$$\mathbb{E}[X] = \sum_{k=0}^\infty \{1 - F_X(k)\} - \sum_{k=1}^\infty F_X(-k).$$ -/
theorem integral_eq_tsum_cdf_of_int {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hInt : ∀ᵐ ω ∂P, ∃ n : ℤ, X ω = n) (hL1 : Integrable X P) :
    ∫ ω, X ω ∂P =
      (∑' k : ℕ, (1 - cdf (P.map X) k)) - ∑' k : ℕ+, cdf (P.map X) (-(k : ℝ)) := by
  have hAbs : Integrable (fun ω ↦ |X ω| ^ (1 : ℝ)) P := by
    simpa only [Real.rpow_one] using hL1.abs
  have h := signedMoment_eq_tsum_cdf_of_int hL1.aemeasurable hInt zero_lt_one hAbs
  simpa only [signedMoment_def, signedPower_one, deltaPow_one, one_mul] using h

/-- **Theorem 3.2 (`eq:integer-mean`, tail-probability form).**
If $X$ is integer-valued a.s. and $\mathbb{E}[|X|] < \infty$, then
$$\mathbb{E}[X] = \sum_{k=0}^\infty \mathbb{P}(X > k) -
  \sum_{k=1}^\infty \mathbb{P}(X \le -k).$$ -/
theorem integral_eq_tsum_tail_of_int {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hInt : ∀ᵐ ω ∂P, ∃ n : ℤ, X ω = n) (hL1 : Integrable X P) :
    ∫ ω, X ω ∂P =
      (∑' k : ℕ, P.real {ω | (k : ℝ) < X ω}) -
        ∑' k : ℕ+, P.real {ω | X ω ≤ -(k : ℝ)} := by
  rw [integral_eq_tsum_cdf_of_int hInt hL1]
  have hX := hL1.aemeasurable
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  have h1 (k : ℕ) : 1 - cdf (P.map X) k = P.real {ω | (k : ℝ) < X ω} := by
    rw [← Measure.measureReal_Ioi_eq_one_sub_cdf,
      map_measureReal_apply_of_aemeasurable hX measurableSet_Ioi]
    rfl
  have h2 (k : ℕ+) : cdf (P.map X) (-(k : ℝ)) = P.real {ω | X ω ≤ -(k : ℝ)} := by
    rw [Measure.cdf_map P X hX (-(k : ℝ))]
    rfl
  simp_rw [h1, h2]

/-! ### Section 3.3: Tail criterion on the nonnegative integers (Corollary 3.3) -/

/-- For every $p > 0$, $\Delta_p(k) \sim p k^{p-1}$ as $k \to \infty$. -/
theorem tendsto_deltaPow_div_rpow {p : ℝ} (hp : 0 < p) :
    Tendsto (fun k : ℕ ↦ deltaPow p k / (p * (k : ℝ) ^ (p - 1))) atTop (𝓝 1) := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ p) (p * (1 : ℝ) ^ (p - 1)) (1 + (0 : ℝ)) := by
    rw [add_zero]
    exact Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
  have hderiv : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ p) p 0 := by
    have hc := h1.comp 0 ((hasDerivAt_id 0).const_add (1 : ℝ))
    simp only [Real.one_rpow, mul_one] at hc
    exact hc
  have hslope : Tendsto (fun x : ℝ ↦ ((1 + x) ^ p - 1) / x) (𝓝[≠] 0) (𝓝 p) := by
    have hs := hasDerivAt_iff_tendsto_slope.mp hderiv
    refine hs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x _
    simp [slope_def_field]
  have hinv : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with k hk
    exact inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  have hlim : Tendsto (fun k : ℕ ↦ ((1 + (k : ℝ)⁻¹) ^ p - 1) / (k : ℝ)⁻¹ / p) atTop (𝓝 1) := by
    simpa [div_self hp.ne'] using (hslope.comp hinv).div_const p
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hpow_ne : (k : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos hk_pos p).ne'
  rw [deltaPow_def, show (k : ℝ) + 1 = (k : ℝ) * (1 + (k : ℝ)⁻¹) by
      field_simp [hk_pos.ne'],
    Real.mul_rpow hk_pos.le (by positivity),
    show p - 1 = p + (-1 : ℝ) by ring, Real.rpow_add hk_pos, Real.rpow_neg_one]
  field_simp [hk_pos.ne', hp.ne', hpow_ne]

/-- **Corollary 3.3 (`cor:lattice-criterion`, `ℕ+` tail-probability form).**
Let $Y$ be a nonnegative integer-valued random variable and let $p > 0$. Then
$$\mathbb{E}[Y^p] < \infty \quad\Longleftrightarrow\quad
  \sum_{k=1}^\infty k^{p-1}\mathbb{P}(Y > k) < \infty.$$ -/
theorem integrable_rpow_iff_summable_tail_of_nat {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : AEMeasurable Y P) (hNat : ∀ᵐ ω ∂P, ∃ n : ℕ, Y ω = n)
    {p : ℝ} (hp : 0 < p) :
    Integrable (fun ω ↦ Y ω ^ p) P ↔
      Summable (fun k : ℕ+ ↦ (k : ℝ) ^ (p - 1) * P.real {ω | (k : ℝ) < Y ω}) := by
  have hInt : ∀ᵐ ω ∂P, ∃ n : ℤ, Y ω = n := hNat.mono fun _ ⟨n, hn⟩ ↦ ⟨n, by simpa using hn⟩
  have hY_nn : 0 ≤ᵐ[P] Y := hNat.mono fun _ ⟨n, hn⟩ ↦ hn ▸ Nat.cast_nonneg n
  have hpos_eq : (fun ω ↦ (Y ω)⁺ ^ p) =ᵐ[P] fun ω ↦ Y ω ^ p :=
    hY_nn.mono fun ω hω ↦ by dsimp only; rw [posPart_of_nonneg hω]
  have htail_eq (k : ℕ) : 1 - cdf (P.map Y) k = P.real {ω | (k : ℝ) < Y ω} := by
    have : IsProbabilityMeasure (P.map Y) :=
      (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
    rw [← Measure.measureReal_Ioi_eq_one_sub_cdf,
      map_measureReal_apply_of_aemeasurable hY measurableSet_Ioi]
    rfl
  have hint_iff : Integrable (fun ω ↦ Y ω ^ p) P ↔
      Summable (fun k : ℕ ↦ deltaPow p k * P.real {ω | (k : ℝ) < Y ω}) := by
    constructor
    · intro h
      have hpos : Integrable (fun ω ↦ (Y ω)⁺ ^ p) P := h.congr hpos_eq.symm
      simpa [htail_eq] using summable_deltaPow_mul_one_sub_cdf_of_int hY hInt hp hpos
    · intro hs
      have hfin : posMomentENNReal P Y p < ⊤ := by
        rw [posMomentENNReal_eq_tsum_cdf_of_int hY hInt hp]
        simp_rw [htail_eq]
        exact hs.tsum_ofReal_lt_top
      have hpos : Integrable (fun ω ↦ (Y ω)⁺ ^ p) P := by
        refine ⟨((aemeasurable_posPart hY).pow_const p).aestronglyMeasurable, ?_⟩
        have hnn : 0 ≤ᵐ[P] fun ω ↦ (Y ω)⁺ ^ p :=
          ae_of_all P fun _ ↦ Real.rpow_nonneg (posPart_nonneg _) p
        rw [hasFiniteIntegral_iff_ofReal hnn]
        rwa [← posMomentENNReal_def]
      exact hpos.congr hpos_eq
  rw [hint_iff, ← summable_nat_add_iff 1]
  have hev : ∀ᶠ k : ℕ in atTop,
      deltaPow p k / (p * (k : ℝ) ^ (p - 1)) ∈ Ioo (1 / 2 : ℝ) 2 :=
    (tendsto_deltaPow_div_rpow hp) (Ioo_mem_nhds (by norm_num) (by norm_num))
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  let M : ℕ := max N 1
  have hratio (k : ℕ) (hk : M ≤ k) :
      (p / 2) * (k : ℝ) ^ (p - 1) ≤ deltaPow p k ∧
        deltaPow p k ≤ (2 * p) * (k : ℝ) ^ (p - 1) := by
    have hk1 : 1 ≤ k := le_trans (le_max_right N 1) hk
    have hkN : N ≤ k := le_trans (le_max_left N 1) hk
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
    have hden_pos : 0 < p * (k : ℝ) ^ (p - 1) := mul_pos hp (Real.rpow_pos_of_pos hk_pos _)
    have hmem := hN k hkN
    exact ⟨by linarith [(lt_div_iff₀ hden_pos).mp hmem.1],
      by linarith [(div_lt_iff₀ hden_pos).mp hmem.2]⟩
  have hpnat_iff :
      Summable (fun k : ℕ+ ↦ (k : ℝ) ^ (p - 1) * P.real {ω | (k : ℝ) < Y ω}) ↔
        Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (p - 1) *
          P.real {ω | ((k + 1 : ℕ) : ℝ) < Y ω}) := by
    rw [← Equiv.summable_iff Equiv.pnatEquivNat.symm]
    simp [Function.comp_def, Equiv.pnatEquivNat]
  rw [hpnat_iff, ← summable_nat_add_iff M, ← summable_nat_add_iff (f := fun k : ℕ ↦
    ((k + 1 : ℕ) : ℝ) ^ (p - 1) * P.real {ω | ((k + 1 : ℕ) : ℝ) < Y ω}) M]
  constructor
  · intro hs
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      measureReal_nonneg) (fun k ↦ ?_) (hs.mul_left (2 / p))
    have hlow := (hratio (k + M + 1) (by omega)).1
    have hle : ((k + M + 1 : ℕ) : ℝ) ^ (p - 1) ≤ (2 / p) * deltaPow p (k + M + 1) := by
      have := mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ (2 / p))
      have hsimp : (2 / p) * ((p / 2) * ((k + M + 1 : ℕ) : ℝ) ^ (p - 1)) =
          ((k + M + 1 : ℕ) : ℝ) ^ (p - 1) := by field_simp [hp.ne']
      linarith
    calc ((k + M + 1 : ℕ) : ℝ) ^ (p - 1) * P.real {ω | ((k + M + 1 : ℕ) : ℝ) < Y ω}
        ≤ (2 / p) * deltaPow p (k + M + 1) * P.real {ω | ((k + M + 1 : ℕ) : ℝ) < Y ω} :=
            mul_le_mul_of_nonneg_right hle measureReal_nonneg
      _ = (2 / p) * (deltaPow p (k + M + 1) * P.real {ω | ((k + M + 1 : ℕ) : ℝ) < Y ω}) := by
            ring
  · intro hs
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (deltaPow_nonneg hp.le _)
      measureReal_nonneg) (fun k ↦ ?_) (hs.mul_left (2 * p))
    have hup := (hratio (k + M + 1) (by omega)).2
    calc deltaPow p (k + M + 1) * P.real {ω | ((k + M + 1 : ℕ) : ℝ) < Y ω}
        ≤ (2 * p) * ((k + M + 1 : ℕ) : ℝ) ^ (p - 1) *
            P.real {ω | ((k + M + 1 : ℕ) : ℝ) < Y ω} :=
          mul_le_mul_of_nonneg_right hup measureReal_nonneg
      _ = (2 * p) * (((k + M + 1 : ℕ) : ℝ) ^ (p - 1) *
            P.real {ω | ((k + M + 1 : ℕ) : ℝ) < Y ω}) := by ring

/-- **Corollary 3.3 (`cor:lattice-criterion`, CDF form).** -/
theorem integrable_rpow_iff_summable_one_sub_cdf_of_nat {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hY : AEMeasurable Y P) (hNat : ∀ᵐ ω ∂P, ∃ n : ℕ, Y ω = n)
    {p : ℝ} (hp : 0 < p) :
    Integrable (fun ω ↦ Y ω ^ p) P ↔
      Summable (fun k : ℕ+ ↦ (k : ℝ) ^ (p - 1) * (1 - cdf (P.map Y) k)) := by
  have : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  have htail (k : ℕ+) : 1 - cdf (P.map Y) k = P.real {ω | (k : ℝ) < Y ω} := by
    rw [← Measure.measureReal_Ioi_eq_one_sub_cdf,
      map_measureReal_apply_of_aemeasurable hY measurableSet_Ioi]
    rfl
  simp_rw [htail]
  exact integrable_rpow_iff_summable_tail_of_nat hY hNat hp

end Papers.arxiv_2606_14019

end
