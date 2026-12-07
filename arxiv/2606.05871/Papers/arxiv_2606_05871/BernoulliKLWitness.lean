module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ratan Bahadur Thapa, Ali Darijani, Jürgen
   Beyerer, Steffen Staab, "Compositional Boundaries for Density Fusion", arXiv:2606.05871 (v2),
   https://arxiv.org/abs/2606.05871, DOI: https://doi.org/10.1007/978-3-032-43514-9_9. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_05871.Defs
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Topology.Order.IntermediateValue

/-!
# Finite Bernoulli KL-Balancing Non-Associativity Witness

Formalization of the Bernoulli KL-divergence balancing equations and the four-step numerical
non-associativity counterexample for repeated local Kullback-Leibler segment balancing.

## Main declarations

- `bernoulliMeasure`: Bernoulli probability measure $p_x$ on `Bool` with $\mathbb{P}(\mathrm{true})
  = x$ and $\mathbb{P}(\mathrm{false}) = 1 - x$.
- `isProbabilityMeasure_bernoulliMeasure`: proof that `bernoulliMeasure x` is a probability measure
  for $x \in [0, 1]$.
- `toReal_klDiv_bernoulli`, `klDiv_bernoulli_ne_top`: exact closed form
  $\mathrm{KL}(p_x \Vert p_z) = x \log(x/z) + (1-x)\log((1-x)/(1-z))$ and finiteness for
  $x, z \in (0, 1)$.
- `klBalanceFun`, `hasDerivAt_klBalanceFun`: scalar KL-balancing difference
  $w_a \mathrm{KL}(p_x \Vert p_z) - w_b \mathrm{KL}(p_y \Vert p_z)$ and its derivative
  $((w_a - w_b)z - w_a x + w_b y) / (z(1 - z))$.
- `existsUnique_klBalanceFun_eq_zero`: existence and uniqueness of the segment-balancing root
  $z \in (x, y)$ for any $w_a, w_b > 0$ and $0 < x < y < 1$.
- `ex_kl_nonassociative`: formal verification of the four balancing roots $z_{12} \approx
  0.332731$, $z_{23} \approx 0.761290$, $z_L \approx 0.581166$, and $z_R \approx 0.478333$,
  showing $0.1028 < z_L - z_R$ and $z_L \ne z_R$.

## Source correspondence

- `main.tex`, Section 4 (`sec:fdiv`), Example `\ref{ex:kl-nonassociative}` (lines 590--609).
- `main.tex`, Appendix, Subsection `Verification of the KL witness` (lines 1096--1131).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_05871

open MeasureTheory Set
open scoped ENNReal

section BernoulliMeasures

/-- Bernoulli measure $p_x$ on `Bool` assigning mass $1 - x$ to `false` and mass $x$ to `true`. -/
noncomputable def bernoulliMeasure (x : ℝ) : Measure Bool :=
  ENNReal.ofReal (1 - x) • Measure.dirac false + ENNReal.ofReal x • Measure.dirac true

/-- Definitional expansion of `bernoulliMeasure`. -/
theorem bernoulliMeasure_def (x : ℝ) :
    bernoulliMeasure x =
      ENNReal.ofReal (1 - x) • Measure.dirac false + ENNReal.ofReal x • Measure.dirac true := by
  simp [bernoulliMeasure]

/-- Mass assigned by `bernoulliMeasure x` to `{false}`. -/
@[simp]
theorem bernoulliMeasure_singleton_false (x : ℝ) :
    bernoulliMeasure x {false} = ENNReal.ofReal (1 - x) := by
  simp [bernoulliMeasure]

/-- Mass assigned by `bernoulliMeasure x` to `{true}`. -/
@[simp]
theorem bernoulliMeasure_singleton_true (x : ℝ) :
    bernoulliMeasure x {true} = ENNReal.ofReal x := by
  simp [bernoulliMeasure]

/-- For $x \in [0, 1]$, `bernoulliMeasure x` is a probability measure. -/
theorem isProbabilityMeasure_bernoulliMeasure {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (bernoulliMeasure x) where
  measure_univ := by
    rw [bernoulliMeasure_def]
    simp [← ENNReal.ofReal_add (sub_nonneg.mpr hx.2) hx.1]

/-- Representation of `bernoulliMeasure x` as a density with respect to `Measure.count` on
`Bool`. -/
private theorem bernoulliMeasure_eq_withDensity_count (x : ℝ) :
    bernoulliMeasure x =
      Measure.count.withDensity (fun b : Bool ↦ ENNReal.ofReal (cond b x (1 - x))) := by
  ext s _
  rw [withDensity_apply _ (MeasurableSet.of_discrete)]
  have hsum : ∀ f : Bool → ℝ≥0∞, ∑' b : Bool, f b = f false + f true := by
    intro f
    rw [tsum_fintype, Fintype.sum_bool, add_comm]
  rw [bernoulliMeasure_def, ← lintegral_indicator (MeasurableSet.of_discrete), lintegral_count]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (MeasurableSet.of_discrete), hsum]
  by_cases hfalse : false ∈ s <;> by_cases htrue : true ∈ s <;> simp [hfalse, htrue]

/-- For $x, z \in (0, 1)$, `bernoulliMeasure x` is absolutely continuous with respect to
`bernoulliMeasure z`. -/
theorem bernoulliMeasure_absolutelyContinuous {x z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    bernoulliMeasure x ≪ bernoulliMeasure z := by
  rw [bernoulliMeasure_eq_withDensity_count x, bernoulliMeasure_eq_withDensity_count z]
  refine (withDensity_absolutelyContinuous _ _).trans (withDensity_absolutelyContinuous' ?_ ?_)
  · exact Measurable.aemeasurable (Measurable.of_discrete)
  · refine Filter.Eventually.of_forall fun b ↦ ?_
    cases b
    · simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le, Bool.cond_false, sub_pos]
      exact hz.2
    · simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le, Bool.cond_true]
      exact hz.1

/-- Pointwise Radon-Nikodym derivative of `bernoulliMeasure x` with respect to
`bernoulliMeasure z` for $x, z \in (0, 1)$. -/
private theorem rnDeriv_bernoulliMeasure {x z : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hz : z ∈ Ioo (0 : ℝ) 1) (b : Bool) :
    (bernoulliMeasure x).rnDeriv (bernoulliMeasure z) b =
      ENNReal.ofReal (cond b (x / z) ((1 - x) / (1 - z))) := by
  have h1 : (bernoulliMeasure x).rnDeriv (bernoulliMeasure z) =ᵐ[Measure.count]
      fun a : Bool ↦ ENNReal.ofReal (cond a x (1 - x)) *
        (ENNReal.ofReal (cond a z (1 - z)))⁻¹ := by
    rw [bernoulliMeasure_eq_withDensity_count x, bernoulliMeasure_eq_withDensity_count z]
    have hmeas_z : AEMeasurable (fun a : Bool ↦ ENNReal.ofReal (cond a z (1 - z)))
        Measure.count := Measurable.aemeasurable Measurable.of_discrete
    have hne_top_x : ∀ᵐ a ∂Measure.count, ENNReal.ofReal (cond a x (1 - x)) ≠ ∞ :=
      Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_ne_top
    have hne_zero_z : ∀ᵐ a ∂Measure.count, ENNReal.ofReal (cond a z (1 - z)) ≠ 0 := by
      refine Filter.Eventually.of_forall fun a ↦ ?_
      cases a
      · simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le, Bool.cond_false, sub_pos]
        exact hz.2
      · simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le, Bool.cond_true]
        exact hz.1
    have hne_top_z : ∀ᵐ a ∂Measure.count, ENNReal.ofReal (cond a z (1 - z)) ≠ ∞ :=
      Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_ne_top
    have hac : Measure.count ≪ Measure.count.withDensity
        (fun a : Bool ↦ ENNReal.ofReal (cond a z (1 - z))) :=
      withDensity_absolutelyContinuous' hmeas_z hne_zero_z
    have hleft := hac.ae_eq (Measure.rnDeriv_withDensity_left
      (μ := Measure.count) (ν := Measure.count.withDensity
        (fun a : Bool ↦ ENNReal.ofReal (cond a z (1 - z))))
      (Measurable.aemeasurable Measurable.of_discrete) hne_top_x)
    have hright := Measure.rnDeriv_withDensity_right
      Measure.count Measure.count hmeas_z hne_zero_z hne_top_z
    have hself := Measure.rnDeriv_self (μ := (Measure.count : Measure Bool))
    filter_upwards [hleft, hright, hself] with a ha1 ha2 ha3
    rw [ha1, ha2, ha3, mul_one]
  have hb : (bernoulliMeasure x).rnDeriv (bernoulliMeasure z) b =
      ENNReal.ofReal (cond b x (1 - x)) * (ENNReal.ofReal (cond b z (1 - z)))⁻¹ := by
    have hnull : Measure.count {a | ¬(bernoulliMeasure x).rnDeriv (bernoulliMeasure z) a =
        ENNReal.ofReal (cond a x (1 - x)) * (ENNReal.ofReal (cond a z (1 - z)))⁻¹} = 0 := h1
    by_contra hne
    have hmem : b ∈ {a | ¬(bernoulliMeasure x).rnDeriv (bernoulliMeasure z) a =
        ENNReal.ofReal (cond a x (1 - x)) * (ENNReal.ofReal (cond a z (1 - z)))⁻¹} := hne
    have hpos : (0 : ℝ≥0∞) < Measure.count {b} := by simp
    exact absurd (measure_mono_null (singleton_subset_iff.mpr hmem) hnull) hpos.ne'
  rw [hb]
  cases b
  · simp only [Bool.cond_false]
    rw [← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hz.2),
      ← ENNReal.ofReal_mul (sub_nonneg.mpr hx.2.le), div_eq_mul_inv]
  · simp only [Bool.cond_true]
    rw [← ENNReal.ofReal_inv_of_pos hz.1,
      ← ENNReal.ofReal_mul hx.1.le, div_eq_mul_inv]

/-- Finiteness of $\mathrm{KL}(p_x \Vert p_z)$ for Bernoulli parameters $x, z \in (0, 1)$. -/
theorem klDiv_bernoulli_ne_top {x z : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hz : z ∈ Ioo (0 : ℝ) 1) :
    InformationTheory.klDiv (bernoulliMeasure x) (bernoulliMeasure z) ≠ ⊤ := by
  have hpx : IsProbabilityMeasure (bernoulliMeasure x) :=
    isProbabilityMeasure_bernoulliMeasure (Ioo_subset_Icc_self hx)
  exact InformationTheory.klDiv_ne_top (bernoulliMeasure_absolutelyContinuous hz)
    Integrable.of_finite

/-- Exact closed form for $\mathrm{KL}(p_x \Vert p_z)$ when $x, z \in (0, 1)$:
$\mathrm{KL}(p_x \Vert p_z) = x \log(x/z) + (1 - x) \log((1 - x)/(1 - z))$. -/
theorem toReal_klDiv_bernoulli {x z : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hz : z ∈ Ioo (0 : ℝ) 1) :
    (InformationTheory.klDiv (bernoulliMeasure x) (bernoulliMeasure z)).toReal =
      x * Real.log (x / z) + (1 - x) * Real.log ((1 - x) / (1 - z)) := by
  have hpx : IsProbabilityMeasure (bernoulliMeasure x) :=
    isProbabilityMeasure_bernoulliMeasure (Ioo_subset_Icc_self hx)
  have hpz : IsProbabilityMeasure (bernoulliMeasure z) :=
    isProbabilityMeasure_bernoulliMeasure (Ioo_subset_Icc_self hz)
  have hz1 : 1 - z ≠ 0 := sub_ne_zero.mpr hz.2.ne'
  have hz0 : z ≠ 0 := hz.1.ne'
  rw [InformationTheory.toReal_klDiv_eq_integral_klFun
    (bernoulliMeasure_absolutelyContinuous hz),
    integral_fintype Integrable.of_finite, Fintype.sum_bool, add_comm]
  simp only [Measure.real, InformationTheory.klFun, smul_eq_mul,
    bernoulliMeasure_singleton_false, bernoulliMeasure_singleton_true,
    rnDeriv_bernoulliMeasure hx hz, Bool.cond_false, Bool.cond_true]
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hz.2.le),
    ENNReal.toReal_ofReal hz.1.le,
    ENNReal.toReal_ofReal (div_nonneg (sub_nonneg.mpr hx.2.le) (sub_nonneg.mpr hz.2.le)),
    ENNReal.toReal_ofReal (div_nonneg hx.1.le hz.1.le)]
  field_simp
  ring

end BernoulliMeasures

section BalanceFunction

/-- Scalar KL-balancing difference
$F(z) = w_a \mathrm{KL}(p_x \Vert p_z) - w_b \mathrm{KL}(p_y \Vert p_z)$ for Bernoulli densities
$p_x, p_y, p_z$. -/
noncomputable def klBalanceFun (wa wb x y z : ℝ) : ℝ :=
  wa * (x * Real.log (x / z) + (1 - x) * Real.log ((1 - x) / (1 - z))) -
    wb * (y * Real.log (y / z) + (1 - y) * Real.log ((1 - y) / (1 - z)))

/-- Definitional expansion of `klBalanceFun`. -/
theorem klBalanceFun_def (wa wb x y z : ℝ) :
    klBalanceFun wa wb x y z =
      wa * (x * Real.log (x / z) + (1 - x) * Real.log ((1 - x) / (1 - z))) -
        wb * (y * Real.log (y / z) + (1 - y) * Real.log ((1 - y) / (1 - z))) := by
  simp [klBalanceFun]

/-- Connection between `klBalanceFun` and `InformationTheory.klDiv` for $x, y, z \in (0, 1)$. -/
theorem klBalanceFun_eq_klDiv_sub {wa wb x y z : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) (hz : z ∈ Ioo (0 : ℝ) 1) :
    klBalanceFun wa wb x y z =
      wa * (InformationTheory.klDiv (bernoulliMeasure x) (bernoulliMeasure z)).toReal -
        wb * (InformationTheory.klDiv (bernoulliMeasure y) (bernoulliMeasure z)).toReal := by
  rw [klBalanceFun_def, toReal_klDiv_bernoulli hx hz, toReal_klDiv_bernoulli hy hz]

/-- Derivative of $z \mapsto \mathrm{KL}(p_x \Vert p_z)$ with respect to $z \in (0, 1)$. -/
private theorem hasDerivAt_bernoulliKL_right {x z : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hz : z ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ x * Real.log (x / t) + (1 - x) * Real.log ((1 - x) / (1 - t)))
      ((z - x) / (z * (1 - z))) z := by
  have hz0 : z ≠ 0 := hz.1.ne'
  have h1z0 : 1 - z ≠ 0 := sub_ne_zero.mpr hz.2.ne'
  have hx0 : x ≠ 0 := hx.1.ne'
  have h1x0 : 1 - x ≠ 0 := sub_ne_zero.mpr hx.2.ne'
  have hd1 : HasDerivAt (fun t ↦ x / t) (-x / z ^ 2) z := by
    have h := ((hasDerivAt_id z).inv hz0).const_mul x
    refine h.congr_deriv ?_
    simp only [id_eq]
    field_simp
  have hd_log1 : HasDerivAt (fun t ↦ Real.log (x / t)) (-1 / z) z := by
    refine (hd1.log (div_ne_zero hx0 hz0)).congr_deriv ?_
    field_simp
  have hd_sub : HasDerivAt (fun t ↦ 1 - t) (-1) z := by
    have h := (hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id z)
    refine h.congr_deriv ?_
    ring
  have hd2 : HasDerivAt (fun t ↦ (1 - x) / (1 - t)) ((1 - x) / (1 - z) ^ 2) z := by
    have h := (hd_sub.inv h1z0).const_mul (1 - x)
    refine h.congr_deriv ?_
    field_simp
  have hd_log2 : HasDerivAt (fun t ↦ Real.log ((1 - x) / (1 - t))) (1 / (1 - z)) z := by
    refine (hd2.log (div_ne_zero h1x0 h1z0)).congr_deriv ?_
    field_simp
  have hsum := (hd_log1.const_mul x).add (hd_log2.const_mul (1 - x))
  refine hsum.congr_deriv ?_
  field_simp
  ring

/-- Derivative of `klBalanceFun wa wb x y` with respect to $z \in (0, 1)$:
$F'(z) = \frac{(w_a - w_b)z - w_a x + w_b y}{z(1 - z)}$. -/
theorem hasDerivAt_klBalanceFun (wa wb : ℝ) {x y z : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : y ∈ Ioo (0 : ℝ) 1) (hz : z ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (klBalanceFun wa wb x y) (((wa - wb) * z - wa * x + wb * y) / (z * (1 - z))) z := by
  have h := ((hasDerivAt_bernoulliKL_right hx hz).const_mul wa).sub
    ((hasDerivAt_bernoulliKL_right hy hz).const_mul wb)
  refine h.congr_deriv ?_
  field_simp
  ring

/-- Strict positivity of $F'(z)$ on $[x, y]$ when $w_a, w_b > 0$ and $0 < x < y < 1$. -/
theorem deriv_klBalanceFun_pos {wa wb x y z : ℝ} (hwa : 0 < wa) (hwb : 0 < wb)
    (hx : 0 < x) (hxy : x < y) (hy : y < 1) (hz : z ∈ Icc x y) :
    0 < ((wa - wb) * z - wa * x + wb * y) / (z * (1 - z)) := by
  have hz0 : 0 < z := lt_of_lt_of_le hx hz.1
  have hz1 : z < 1 := lt_of_le_of_lt hz.2 hy
  have hnum : 0 < (wa - wb) * z - wa * x + wb * y := by
    have heq : (wa - wb) * z - wa * x + wb * y = wa * (z - x) + wb * (y - z) := by ring
    rw [heq]
    rcases eq_or_lt_of_le hz.1 with rfl | hxz
    · rw [sub_self, mul_zero, zero_add]
      exact mul_pos hwb (sub_pos.mpr hxy)
    · exact add_pos_of_pos_of_nonneg (mul_pos hwa (sub_pos.mpr hxz))
        (mul_nonneg hwb.le (sub_nonneg.mpr hz.2))
  exact div_pos hnum (mul_pos hz0 (sub_pos.mpr hz1))

/-- `klBalanceFun wa wb x y` is strictly increasing on $[x, y]$ when $w_a, w_b > 0$ and
$0 < x < y < 1$. -/
theorem strictMonoOn_klBalanceFun {wa wb x y : ℝ} (hwa : 0 < wa) (hwb : 0 < wb)
    (hx : 0 < x) (hxy : x < y) (hy : y < 1) :
    StrictMonoOn (klBalanceFun wa wb x y) (Icc x y) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc x y) ?_ ?_
  · intro z hz
    have hz_ioo : z ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hx hz.1, lt_of_le_of_lt hz.2 hy⟩
    exact (hasDerivAt_klBalanceFun wa wb ⟨hx, lt_trans hxy hy⟩
      ⟨lt_trans hx hxy, hy⟩ hz_ioo).continuousAt.continuousWithinAt
  · intro z hz
    rw [interior_Icc] at hz
    have hz_ioo : z ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans hx hz.1, lt_trans hz.2 hy⟩
    rw [(hasDerivAt_klBalanceFun wa wb ⟨hx, lt_trans hxy hy⟩
      ⟨lt_trans hx hxy, hy⟩ hz_ioo).deriv]
    exact deriv_klBalanceFun_pos hwa hwb hx hxy hy (Ioo_subset_Icc_self hz)

/-- Strict positivity of Bernoulli KL divergence for distinct parameters in $(0, 1)$. -/
private theorem bernoulliKL_pos {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1)
    (hxy : x ≠ y) :
    0 < x * Real.log (x / y) + (1 - x) * Real.log ((1 - x) / (1 - y)) := by
  have hpx : IsProbabilityMeasure (bernoulliMeasure x) :=
    isProbabilityMeasure_bernoulliMeasure (Ioo_subset_Icc_self hx)
  have hpy : IsProbabilityMeasure (bernoulliMeasure y) :=
    isProbabilityMeasure_bernoulliMeasure (Ioo_subset_Icc_self hy)
  rw [← toReal_klDiv_bernoulli hx hy]
  refine ENNReal.toReal_pos ?_ (klDiv_bernoulli_ne_top hx hy)
  intro hzero
  have hmeas_eq := (InformationTheory.klDiv_eq_zero_iff).mp hzero
  have htrue := congrArg (fun m : Measure Bool ↦ m {true}) hmeas_eq
  simp only [bernoulliMeasure_singleton_true] at htrue
  exact hxy ((ENNReal.ofReal_eq_ofReal_iff hx.1.le hy.1.le).mp htrue)

/-- Existence and uniqueness of the KL-balancing root $z \in (x, y)$ for any $w_a, w_b > 0$ and
$0 < x < y < 1$. -/
theorem existsUnique_klBalanceFun_eq_zero {wa wb x y : ℝ} (hwa : 0 < wa) (hwb : 0 < wb)
    (hx : 0 < x) (hxy : x < y) (hy : y < 1) :
    ∃! z ∈ Ioo x y, klBalanceFun wa wb x y z = 0 := by
  have hx_ioo : x ∈ Ioo (0 : ℝ) 1 := ⟨hx, lt_trans hxy hy⟩
  have hy_ioo : y ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans hx hxy, hy⟩
  have hfx : klBalanceFun wa wb x y x < 0 := by
    simp only [klBalanceFun_def, div_self hx.ne', div_self (sub_ne_zero.mpr hx_ioo.2.ne'),
      Real.log_one, mul_zero, add_zero, zero_sub]
    exact neg_lt_zero.mpr (mul_pos hwb (bernoulliKL_pos hy_ioo hx_ioo hxy.ne'))
  have hfy : 0 < klBalanceFun wa wb x y y := by
    simp only [klBalanceFun_def, div_self hy_ioo.1.ne', div_self (sub_ne_zero.mpr hy.ne'),
      Real.log_one, mul_zero, add_zero, sub_zero]
    exact mul_pos hwa (bernoulliKL_pos hx_ioo hy_ioo hxy.ne)
  have hcont : ContinuousOn (klBalanceFun wa wb x y) (Icc x y) := by
    intro z hz
    have hz_ioo : z ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hx hz.1, lt_of_le_of_lt hz.2 hy⟩
    exact (hasDerivAt_klBalanceFun wa wb hx_ioo hy_ioo hz_ioo).continuousAt.continuousWithinAt
  have hmem : (0 : ℝ) ∈ Ioo (klBalanceFun wa wb x y x) (klBalanceFun wa wb x y y) := ⟨hfx, hfy⟩
  rcases intermediate_value_Ioo hxy.le hcont hmem with ⟨z, hz_mem, hz_eq⟩
  refine ⟨z, ⟨hz_mem, hz_eq⟩, ?_⟩
  rintro z' ⟨hz'_mem, hz'_eq⟩
  exact (strictMonoOn_klBalanceFun hwa hwb hx hxy hy).injOn
    (Ioo_subset_Icc_self hz'_mem) (Ioo_subset_Icc_self hz_mem) (hz'_eq.trans hz_eq.symm)

end BalanceFunction

section NumericalBounds

/-- Rational upper bound on `Real.log r` via truncated exponential Taylor series of order `10`. -/
private theorem log_le_of_taylor10 {r b : ℝ} (hr : 0 < r) (hb : 0 ≤ b)
    (hsum : r ≤ ∑ i ∈ Finset.range 10, b ^ i / (i.factorial : ℝ)) :
    Real.log r ≤ b :=
  (Real.log_le_iff_le_exp hr).mpr (hsum.trans (Real.sum_le_exp_of_nonneg hb 10))

/-- Rational lower bound on `Real.log r` for $r > 0$ using `Real.exp_bound'` on $a / 3 \in
[0, 1]$ of order `10`. -/
private theorem le_log_of_taylor10_cube {r a : ℝ} (hr : 0 < r) (ha0 : 0 ≤ a) (ha1 : a ≤ 3)
    (hsum : ((∑ m ∈ Finset.range 10, (a / 3) ^ m / (m.factorial : ℝ)) +
      (a / 3) ^ 10 * 11 / ((10 : ℕ).factorial * 10 : ℝ)) ^ 3 ≤ r) :
    a ≤ Real.log r := by
  have hu0 : 0 ≤ a / 3 := by linarith
  have hu1 : a / 3 ≤ 1 := by linarith
  refine (Real.le_log_iff_exp_le hr).mpr ?_
  have hexp_u : Real.exp (a / 3) ≤ (∑ m ∈ Finset.range 10, (a / 3) ^ m / (m.factorial : ℝ)) +
      (a / 3) ^ 10 * 11 / ((10 : ℕ).factorial * 10 : ℝ) := by
    have hbound := Real.exp_bound' hu0 hu1 (n := 10) (by decide)
    norm_num at hbound ⊢
    exact hbound
  have hexp_a : Real.exp a = (Real.exp (a / 3)) ^ 3 := by
    have hnat : Real.exp ((3 : ℕ) * (a / 3)) = (Real.exp (a / 3)) ^ 3 :=
      Real.exp_nat_mul (a / 3) 3
    have ha3 : ((3 : ℕ) : ℝ) * (a / 3) = a := by norm_num; ring
    rwa [ha3] at hnat
  rw [hexp_a]
  exact (pow_le_pow_left₀ (Real.exp_nonneg (a / 3)) hexp_u 3).trans hsum

/-- Root-bracketing lemma: if `klBalanceFun wa wb x y` is strictly negative at `lo` and strictly
positive at `hi` with $x \le \mathrm{lo} < \mathrm{hi} \le y$, then the unique root in $(x, y)$
lies strictly inside $(\mathrm{lo}, \mathrm{hi})$. -/
private theorem root_mem_Ioo_of_sign_change {wa wb x y lo hi z : ℝ}
    (hwa : 0 < wa) (hwb : 0 < wb) (hx : 0 < x) (hy : y < 1)
    (hxlo : x ≤ lo) (hlohi : lo < hi) (hhiy : hi ≤ y)
    (hz_mem : z ∈ Ioo x y) (hz_eq : klBalanceFun wa wb x y z = 0)
    (hflo : klBalanceFun wa wb x y lo < 0) (hfhi : 0 < klBalanceFun wa wb x y hi) :
    z ∈ Ioo lo hi := by
  have hxy : x < y := lt_of_le_of_lt hxlo (lt_of_lt_of_le hlohi hhiy)
  have hmono := strictMonoOn_klBalanceFun hwa hwb hx hxy hy
  have hlo_icc : lo ∈ Icc x y := ⟨hxlo, le_trans hlohi.le hhiy⟩
  have hhi_icc : hi ∈ Icc x y := ⟨le_trans hxlo hlohi.le, hhiy⟩
  have hz_icc : z ∈ Icc x y := Ioo_subset_Icc_self hz_mem
  refine ⟨?_, ?_⟩
  · by_contra hle
    push Not at hle
    have := hmono.monotoneOn hz_icc hlo_icc hle
    linarith
  · by_contra hle
    push Not at hle
    have := hmono.monotoneOn hhi_icc hz_icc hle
    linarith

/-- Derivative of $x \mapsto \mathrm{KL}(p_x \Vert p_z)$ for $x, z \in (0, 1)$. -/
private theorem hasDerivAt_bernoulliKL_left {x z : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hz : z ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ t * Real.log (t / z) + (1 - t) * Real.log ((1 - t) / (1 - z)))
      (Real.log (x / z) - Real.log ((1 - x) / (1 - z))) x := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have h1x0 : 1 - x ≠ 0 := sub_ne_zero.mpr hx.2.ne'
  have hz0 : z ≠ 0 := hz.1.ne'
  have h1z0 : 1 - z ≠ 0 := sub_ne_zero.mpr hz.2.ne'
  have hd1 : HasDerivAt (fun t ↦ t / z) (1 / z) x := (hasDerivAt_id x).div_const z
  have hd_log1 : HasDerivAt (fun t ↦ Real.log (t / z)) (1 / x) x := by
    refine (hd1.log (div_ne_zero hx0 hz0)).congr_deriv ?_
    field_simp
  have hd2 : HasDerivAt (fun t ↦ (1 - t) / (1 - z)) (-1 / (1 - z)) x := by
    have h : HasDerivAt (fun t ↦ (1 - t) / (1 - z)) ((0 - 1) / (1 - z)) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).div_const (1 - z)
    refine h.congr_deriv ?_
    ring
  have hd_log2 : HasDerivAt (fun t ↦ Real.log ((1 - t) / (1 - z))) (-1 / (1 - x)) x := by
    refine (hd2.log (div_ne_zero h1x0 h1z0)).congr_deriv ?_
    field_simp
  have htot : HasDerivAt
      (fun t ↦ t * Real.log (t / z) + (1 - t) * Real.log ((1 - t) / (1 - z)))
      (1 * Real.log (x / z) + x * (1 / x) +
        ((0 - 1) * Real.log ((1 - x) / (1 - z)) + (1 - x) * (-1 / (1 - x)))) x :=
    ((hasDerivAt_id x).mul hd_log1).add
      (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).mul hd_log2)
  refine htot.congr_deriv ?_
  field_simp
  ring

/-- Antitonicity of `klBalanceFun` in the left endpoint $x$ for $0 < x_1 \le x_2 < z < 1$. -/
private theorem klBalanceFun_anti_left {wa wb x₁ x₂ y z : ℝ} (hwa : 0 < wa)
    (hx₁ : 0 < x₁) (hx₁₂ : x₁ ≤ x₂) (hx₂z : x₂ < z) (hz1 : z < 1) :
    klBalanceFun wa wb x₂ y z ≤ klBalanceFun wa wb x₁ y z := by
  have hz_ioo : z ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hx₁ (lt_of_le_of_lt hx₁₂ hx₂z).le, hz1⟩
  have hanti : AntitoneOn (fun x ↦ x * Real.log (x / z) + (1 - x) * Real.log ((1 - x) / (1 - z)))
      (Icc x₁ x₂) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc x₁ x₂) ?_ ?_ ?_
    · intro x hx
      have hx_ioo : x ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_lt_of_le hx₁ hx.1, lt_trans (lt_of_le_of_lt hx.2 hx₂z) hz1⟩
      exact (hasDerivAt_bernoulliKL_left hx_ioo hz_ioo).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx_ioo : x ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_trans hx₁ hx.1, lt_trans (lt_trans hx.2 hx₂z) hz1⟩
      exact (hasDerivAt_bernoulliKL_left hx_ioo hz_ioo).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx_ioo : x ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_trans hx₁ hx.1, lt_trans (lt_trans hx.2 hx₂z) hz1⟩
      rw [(hasDerivAt_bernoulliKL_left hx_ioo hz_ioo).deriv, sub_nonpos]
      refine Real.log_le_log (div_pos hx_ioo.1 hz_ioo.1) ?_
      rw [div_le_div_iff₀ hz_ioo.1 (sub_pos.mpr hz1)]
      nlinarith [hx.2, hx₂z]
  have hle := hanti (left_mem_Icc.mpr hx₁₂) (right_mem_Icc.mpr hx₁₂) hx₁₂
  rw [klBalanceFun_def, klBalanceFun_def]
  nlinarith

/-- Antitonicity of `klBalanceFun` in the right endpoint $y$ for $0 < z < y_1 \le y_2 < 1$. -/
private theorem klBalanceFun_anti_right {wa wb x y₁ y₂ z : ℝ} (hwb : 0 < wb)
    (hz0 : 0 < z) (hzy₁ : z < y₁) (hy₁₂ : y₁ ≤ y₂) (hy₂ : y₂ < 1) :
    klBalanceFun wa wb x y₂ z ≤ klBalanceFun wa wb x y₁ z := by
  have hz_ioo : z ∈ Ioo (0 : ℝ) 1 := ⟨hz0, lt_trans hzy₁ (lt_of_le_of_lt hy₁₂ hy₂)⟩
  have hanti : AntitoneOn
      (fun y ↦ -(y * Real.log (y / z) + (1 - y) * Real.log ((1 - y) / (1 - z))))
      (Icc y₁ y₂) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc y₁ y₂) ?_ ?_ ?_
    · intro y hy
      have hy_ioo : y ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_trans hz0 (lt_of_lt_of_le hzy₁ hy.1), lt_of_le_of_lt hy.2 hy₂⟩
      exact (hasDerivAt_bernoulliKL_left hy_ioo hz_ioo).neg.continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      have hy_ioo : y ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_trans hz0 (lt_trans hzy₁ hy.1), lt_trans hy.2 hy₂⟩
      exact
        (hasDerivAt_bernoulliKL_left hy_ioo hz_ioo).neg.differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      have hy_ioo : y ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_trans hz0 (lt_trans hzy₁ hy.1), lt_trans hy.2 hy₂⟩
      change deriv (-fun t ↦ t * Real.log (t / z) + (1 - t) * Real.log ((1 - t) / (1 - z))) y ≤ 0
      rw [(hasDerivAt_bernoulliKL_left hy_ioo hz_ioo).neg.deriv, neg_nonpos, sub_nonneg]
      refine Real.log_le_log (div_pos (sub_pos.mpr hy_ioo.2) (sub_pos.mpr hz_ioo.2)) ?_
      rw [div_le_div_iff₀ (sub_pos.mpr hz_ioo.2) hz0]
      nlinarith [hy.1, hzy₁]
  have hle := hanti (left_mem_Icc.mpr hy₁₂) (right_mem_Icc.mpr hy₁₂) hy₁₂
  rw [klBalanceFun_def, klBalanceFun_def]
  nlinarith

/-- Rewrites `klBalanceFun wa wb x y z` in terms of ratios strictly greater than `1` when
$0 < x < z < y < 1$. -/
private theorem klBalanceFun_eq_pos_logs {wa wb x y z : ℝ} (hx0 : 0 < x) (hxz : x < z)
    (hzy : z < y) (hy1 : y < 1) :
    klBalanceFun wa wb x y z =
      wa * (1 - x) * Real.log ((1 - x) / (1 - z)) +
        wb * (1 - y) * Real.log ((1 - z) / (1 - y)) -
        wa * x * Real.log (z / x) - wb * y * Real.log (y / z) := by
  have hz0 : 0 < z := lt_trans hx0 hxz
  have hz1 : z < 1 := lt_trans hzy hy1
  have h1z : 0 < 1 - z := sub_pos.mpr hz1
  have h1y : 0 < 1 - y := sub_pos.mpr hy1
  have hlog1 : Real.log (x / z) = -Real.log (z / x) := by
    rw [← Real.log_inv, inv_div]
  have hlog2 : Real.log ((1 - y) / (1 - z)) = -Real.log ((1 - z) / (1 - y)) := by
    rw [← Real.log_inv, inv_div]
  rw [klBalanceFun_def, hlog1, hlog2]
  ring

private theorem f12_lo_neg :
    klBalanceFun 1 1 (1 / 10) (6 / 10) (332729 / 1000000) < 0 := by
  rw [klBalanceFun_eq_pos_logs (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  have hl1 : (12021581 / 10000000 : ℝ) ≤ Real.log ((332729 / 1000000) / (1 / 10)) := by
    simpa [Finset.sum_range_succ, Nat.factorial] using
      (le_log_of_taylor10_cube (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hl2 : Real.log ((1 - 1 / 10) / (1 - 332729 / 1000000)) ≤ 1495993 / 5000000 := by
    simpa [Finset.sum_range_succ, Nat.factorial] using
      (log_le_of_taylor10 (by norm_num) (by norm_num) (by norm_num))
  have hl3 : (5896013 / 10000000 : ℝ) ≤ Real.log ((6 / 10) / (332729 / 1000000)) := by
    simpa [Finset.sum_range_succ, Nat.factorial] using
      (le_log_of_taylor10_cube (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hl4 : Real.log ((1 - 332729 / 1000000) / (1 - 6 / 10)) ≤ 25587 / 50000 := by
    simpa [Finset.sum_range_succ, Nat.factorial] using
      (log_le_of_taylor10 (by norm_num) (by norm_num) (by norm_num))
  linarith

private theorem f12_hi_pos :
    0 < klBalanceFun 1 1 (1 / 10) (6 / 10) (332733 / 1000000) := by
  rw [klBalanceFun_eq_pos_logs (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  have hl1 : Real.log ((332733 / 1000000) / (1 / 10)) ≤ 1202171 / 1000000 := by
    simpa [Finset.sum_range_succ, Nat.factorial] using
      (log_le_of_taylor10 (by norm_num) (by norm_num) (by norm_num))
  have hl2 : (29920449 / 100000000 : ℝ) ≤ Real.log ((1 - 1 / 10) / (1 - 332733 / 1000000)) := by
    simpa [Finset.sum_range_succ, Nat.factorial] using
      (le_log_of_taylor10_cube (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hl3 : Real.log ((6 / 10) / (332733 / 1000000)) ≤ 5895953 / 10000000 := by
    simpa [Finset.sum_range_succ, Nat.factorial] using
      (log_le_of_taylor10 (by norm_num) (by norm_num) (by norm_num))
  have hl4 : (51172571 / 100000000 : ℝ) ≤ Real.log ((1 - 332733 / 1000000) / (1 - 6 / 10)) := by
    simpa [Finset.sum_range_succ, Nat.factorial] using
      (le_log_of_taylor10_cube (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  linarith

private theorem f23_lo_neg :
    klBalanceFun 1 1 (6 / 10) (9 / 10) (761288 / 1000000) < 0 := by
  rw [klBalanceFun_eq_pos_logs (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  have hl1 : (119041 / 500000 : ℝ) ≤ Real.log ((761288 / 1000000) / (6 / 10)) := by
    simpa [Finset.sum_range_succ, Nat.factorial] using
      (le_log_of_taylor10_cube (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hl2 : Real.log ((1 - 6 / 10) / (1 - 761288 / 1000000)) ≤ 1290517 / 2500000 := by
    simpa [Finset.sum_range_succ, Nat.factorial] using
      (log_le_of_taylor10 (by norm_num) (by norm_num) (by norm_num))
  have hl3 : (167383 / 1000000 : ℝ) ≤ Real.log ((9 / 10) / (761288 / 1000000)) := by
    simpa [Finset.sum_range_succ, Nat.factorial] using
      (le_log_of_taylor10_cube (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hl4 : Real.log ((1 - 761288 / 1000000) / (1 - 9 / 10)) ≤ 8700877 / 10000000 := by
    simpa [Finset.sum_range_succ, Nat.factorial] using
      (log_le_of_taylor10 (by norm_num) (by norm_num) (by norm_num))
  linarith

private theorem f23_hi_pos :
    0 < klBalanceFun 1 1 (6 / 10) (9 / 10) (761292 / 1000000) := by
  rw [klBalanceFun_eq_pos_logs (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  have hl1 : Real.log ((761292 / 1000000) / (6 / 10)) ≤ 1190437 / 5000000 := by
    simpa [Finset.sum_range_succ, Nat.factorial] using
      (log_le_of_taylor10 (by norm_num) (by norm_num) (by norm_num))
  have hl2 : (2581117 / 5000000 : ℝ) ≤ Real.log ((1 - 6 / 10) / (1 - 761292 / 1000000)) := by
    simpa [Finset.sum_range_succ, Nat.factorial] using
      (le_log_of_taylor10_cube (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hl3 : Real.log ((9 / 10) / (761292 / 1000000)) ≤ 836889 / 5000000 := by
    simpa [Finset.sum_range_succ, Nat.factorial] using
      (log_le_of_taylor10 (by norm_num) (by norm_num) (by norm_num))
  have hl4 : (2175177 / 2500000 : ℝ) ≤ Real.log ((1 - 761292 / 1000000) / (1 - 9 / 10)) := by
    simpa [Finset.sum_range_succ, Nat.factorial] using
      (le_log_of_taylor10_cube (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  linarith

private theorem fL_lo_neg :
    klBalanceFun 2 1 (332729 / 1000000) (9 / 10) (581157 / 1000000) < 0 := by
  rw [klBalanceFun_eq_pos_logs (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  have hl1 : (223077 / 400000 : ℝ) ≤
      Real.log ((581157 / 1000000) / (332729 / 1000000)) := by
    simpa [Finset.sum_range_succ, Nat.factorial] using
      (le_log_of_taylor10_cube (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hl2 : Real.log ((1 - 332729 / 1000000) / (1 - 581157 / 1000000)) ≤
      2328501 / 5000000 := by
    simpa [Finset.sum_range_succ, Nat.factorial] using
      (log_le_of_taylor10 (by norm_num) (by norm_num) (by norm_num))
  have hl3 : (2186869 / 5000000 : ℝ) ≤ Real.log ((9 / 10) / (581157 / 1000000)) := by
    simpa [Finset.sum_range_succ, Nat.factorial] using
      (le_log_of_taylor10_cube (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hl4 : Real.log ((1 - 581157 / 1000000) / (1 - 9 / 10)) ≤ 35809 / 25000 := by
    simpa [Finset.sum_range_succ, Nat.factorial] using
      (log_le_of_taylor10 (by norm_num) (by norm_num) (by norm_num))
  linarith

private theorem fL_hi_pos :
    0 < klBalanceFun 2 1 (332733 / 1000000) (9 / 10) (581175 / 1000000) := by
  rw [klBalanceFun_eq_pos_logs (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  have hl1 : Real.log ((581175 / 1000000) / (332733 / 1000000)) ≤ 1394279 / 2500000 := by
    simpa [Finset.sum_range_succ, Nat.factorial] using
      (log_le_of_taylor10 (by norm_num) (by norm_num) (by norm_num))
  have hl2 : (465737 / 1000000 : ℝ) ≤
      Real.log ((1 - 332733 / 1000000) / (1 - 581175 / 1000000)) := by
    simpa [Finset.sum_range_succ, Nat.factorial] using
      (le_log_of_taylor10_cube (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hl3 : Real.log ((9 / 10) / (581175 / 1000000)) ≤ 4373429 / 10000000 := by
    simpa [Finset.sum_range_succ, Nat.factorial] using
      (log_le_of_taylor10 (by norm_num) (by norm_num) (by norm_num))
  have hl4 : (14322829 / 10000000 : ℝ) ≤ Real.log ((1 - 581175 / 1000000) / (1 - 9 / 10)) := by
    simpa [Finset.sum_range_succ, Nat.factorial] using
      (le_log_of_taylor10_cube (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  linarith

private theorem fR_lo_neg :
    klBalanceFun 1 2 (1 / 10) (761288 / 1000000) (478324 / 1000000) < 0 := by
  rw [klBalanceFun_eq_pos_logs (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  have hl1 : (15651181 / 10000000 : ℝ) ≤ Real.log ((478324 / 1000000) / (1 / 10)) := by
    simpa [Finset.sum_range_succ, Nat.factorial] using
      (le_log_of_taylor10_cube (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hl2 : Real.log ((1 - 1 / 10) / (1 - 478324 / 1000000)) ≤ 5453481 / 10000000 := by
    simpa [Finset.sum_range_succ, Nat.factorial] using
      (log_le_of_taylor10 (by norm_num) (by norm_num) (by norm_num))
  have hl3 : (2323617 / 5000000 : ℝ) ≤
      Real.log ((761288 / 1000000) / (478324 / 1000000)) := by
    simpa [Finset.sum_range_succ, Nat.factorial] using
      (le_log_of_taylor10_cube (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hl4 : Real.log ((1 - 478324 / 1000000) / (1 - 761288 / 1000000)) ≤
      7818 / 10000 := by
    simpa [Finset.sum_range_succ, Nat.factorial] using
      (log_le_of_taylor10 (by norm_num) (by norm_num) (by norm_num))
  linarith

private theorem fR_hi_pos :
    0 < klBalanceFun 1 2 (1 / 10) (761292 / 1000000) (478342 / 1000000) := by
  rw [klBalanceFun_eq_pos_logs (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  have hl1 : Real.log ((478342 / 1000000) / (1 / 10)) ≤ 313033 / 200000 := by
    simpa [Finset.sum_range_succ, Nat.factorial] using
      (log_le_of_taylor10 (by norm_num) (by norm_num) (by norm_num))
  have hl2 : (218153 / 400000 : ℝ) ≤ Real.log ((1 - 1 / 10) / (1 - 478342 / 1000000)) := by
    simpa [Finset.sum_range_succ, Nat.factorial] using
      (le_log_of_taylor10_cube (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hl3 : Real.log ((761292 / 1000000) / (478342 / 1000000)) ≤ 4647 / 10000 := by
    simpa [Finset.sum_range_succ, Nat.factorial] using
      (log_le_of_taylor10 (by norm_num) (by norm_num) (by norm_num))
  have hl4 : (7817711 / 10000000 : ℝ) ≤
      Real.log ((1 - 478342 / 1000000) / (1 - 761292 / 1000000)) := by
    simpa [Finset.sum_range_succ, Nat.factorial] using
      (le_log_of_taylor10_cube (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  linarith

/-- Example `ex:kl-nonassociative`: repeated local Bernoulli KL balancing on $(1, p_{0.1})$,
$(1, p_{0.6})$, and $(1, p_{0.9})$ yields distinct final Bernoulli parameters $z_L \approx
0.581166$ and $z_R \approx 0.478333$ with $0.1028 < z_L - z_R$ and $z_L \ne z_R$. -/
theorem ex_kl_nonassociative :
    ∃ z₁₂ ∈ Ioo (1 / 10 : ℝ) (6 / 10),
    ∃ z₂₃ ∈ Ioo (6 / 10 : ℝ) (9 / 10),
    ∃ z_L ∈ Ioo z₁₂ (9 / 10 : ℝ),
    ∃ z_R ∈ Ioo (1 / 10 : ℝ) z₂₃,
      klBalanceFun 1 1 (1 / 10) (6 / 10) z₁₂ = 0 ∧
      klBalanceFun 1 1 (6 / 10) (9 / 10) z₂₃ = 0 ∧
      klBalanceFun 2 1 z₁₂ (9 / 10) z_L = 0 ∧
      klBalanceFun 1 2 (1 / 10) z₂₃ z_R = 0 ∧
      |z₁₂ - 332731 / 1000000| < 1 / 100000 ∧
      |z₂₃ - 761290 / 1000000| < 1 / 100000 ∧
      |z_L - 581166 / 1000000| < 1 / 100000 ∧
      |z_R - 478333 / 1000000| < 1 / 100000 ∧
      (1028 / 10000 : ℝ) < z_L - z_R ∧
      z_L ≠ z_R := by
  obtain ⟨z₁₂, ⟨hz₁₂_mem, hz₁₂_eq⟩, _⟩ :=
    existsUnique_klBalanceFun_eq_zero (wa := 1) (wb := 1) (x := 1 / 10) (y := 6 / 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨z₂₃, ⟨hz₂₃_mem, hz₂₃_eq⟩, _⟩ :=
    existsUnique_klBalanceFun_eq_zero (wa := 1) (wb := 1) (x := 6 / 10) (y := 9 / 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hz₁₂_box : z₁₂ ∈ Ioo (332729 / 1000000 : ℝ) (332733 / 1000000) :=
    root_mem_Ioo_of_sign_change (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hz₁₂_mem hz₁₂_eq f12_lo_neg f12_hi_pos
  have hz₂₃_box : z₂₃ ∈ Ioo (761288 / 1000000 : ℝ) (761292 / 1000000) :=
    root_mem_Ioo_of_sign_change (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hz₂₃_mem hz₂₃_eq f23_lo_neg f23_hi_pos
  obtain ⟨z_L, ⟨hzL_mem, hzL_eq⟩, _⟩ :=
    existsUnique_klBalanceFun_eq_zero (wa := 2) (wb := 1) (x := z₁₂) (y := 9 / 10)
      (by norm_num) (by norm_num) (by linarith [hz₁₂_mem.1]) (by linarith [hz₁₂_box.2])
      (by norm_num)
  obtain ⟨z_R, ⟨hzR_mem, hzR_eq⟩, _⟩ :=
    existsUnique_klBalanceFun_eq_zero (wa := 1) (wb := 2) (x := 1 / 10) (y := z₂₃)
      (by norm_num) (by norm_num) (by norm_num) (by linarith [hz₂₃_box.1])
      (by linarith [hz₂₃_mem.2])
  have hfL_lo : klBalanceFun 2 1 z₁₂ (9 / 10) (581157 / 1000000) < 0 :=
    lt_of_le_of_lt
      (klBalanceFun_anti_left (by norm_num) (by norm_num) hz₁₂_box.1.le
        (by linarith [hz₁₂_box.2]) (by norm_num))
      fL_lo_neg
  have hfL_hi : 0 < klBalanceFun 2 1 z₁₂ (9 / 10) (581175 / 1000000) :=
    lt_of_lt_of_le fL_hi_pos
      (klBalanceFun_anti_left (by norm_num) (by linarith [hz₁₂_mem.1]) hz₁₂_box.2.le
        (by norm_num) (by norm_num))
  have hzL_box : z_L ∈ Ioo (581157 / 1000000 : ℝ) (581175 / 1000000) :=
    root_mem_Ioo_of_sign_change (by norm_num) (by norm_num) (by linarith [hz₁₂_mem.1])
      (by norm_num) (by linarith [hz₁₂_box.2]) (by norm_num) (by norm_num)
      hzL_mem hzL_eq hfL_lo hfL_hi
  have hfR_lo : klBalanceFun 1 2 (1 / 10) z₂₃ (478324 / 1000000) < 0 :=
    lt_of_le_of_lt
      (klBalanceFun_anti_right (by norm_num) (by norm_num) (by norm_num) hz₂₃_box.1.le
        (by linarith [hz₂₃_mem.2]))
      fR_lo_neg
  have hfR_hi : 0 < klBalanceFun 1 2 (1 / 10) z₂₃ (478342 / 1000000) :=
    lt_of_lt_of_le fR_hi_pos
      (klBalanceFun_anti_right (by norm_num) (by norm_num) (by linarith [hz₂₃_box.1])
        hz₂₃_box.2.le (by norm_num))
  have hzR_box : z_R ∈ Ioo (478324 / 1000000 : ℝ) (478342 / 1000000) :=
    root_mem_Ioo_of_sign_change (by norm_num) (by norm_num) (by norm_num)
      (by linarith [hz₂₃_mem.2]) (by norm_num) (by norm_num) (by linarith [hz₂₃_box.1])
      hzR_mem hzR_eq hfR_lo hfR_hi
  refine ⟨z₁₂, hz₁₂_mem, z₂₃, hz₂₃_mem, z_L, hzL_mem, z_R, hzR_mem,
    hz₁₂_eq, hz₂₃_eq, hzL_eq, hzR_eq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [abs_lt]; constructor <;> linarith [hz₁₂_box.1, hz₁₂_box.2]
  · rw [abs_lt]; constructor <;> linarith [hz₂₃_box.1, hz₂₃_box.2]
  · rw [abs_lt]; constructor <;> linarith [hzL_box.1, hzL_box.2]
  · rw [abs_lt]; constructor <;> linarith [hzR_box.1, hzR_box.2]
  · linarith [hzL_box.1, hzR_box.2]
  · linarith [hzL_box.1, hzR_box.2]

end NumericalBounds

end Papers.arxiv_2606_05871
