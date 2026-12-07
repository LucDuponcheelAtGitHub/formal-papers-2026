module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, "On the dependence of
   the zero-free region of a partition function on the external field", arXiv:2608.03687 (v2),
   https://arxiv.org/abs/2608.03687v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Complexity.RealRAM.TimeComplexity
public import Papers.arxiv_2608_03687.Defs
public import Papers.arxiv_2608_03687.RealRAMMoments
public import Papers.arxiv_2608_03687.TaylorApproximation

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Papers.arxiv_2608_03687.RealRAMAlgorithms
import Papers.arxiv_2608_03687.ZeroFree

/-!
# Partition Function Approximation and Moment Reduction (Sections 1.5 and 2.2)

Formalization of Sections `(1.5)` and `(2.2)` (`(1.5.1)–(1.5.5)`, `(2.2.1)`) of
`fields.tex`: the scaled partition function
$g(z) = \mathbb{E}[\exp(z \sum_i \phi_i)]$, its majorant $M = 3\exp((1 + 2\delta) r \sum_i L_i)$,
zero-freeness on the closed disc $\overline{\mathbb{D}}_{1 + 2\delta}$ under slack, Taylor/Leibniz
relative-error approximation from $O_\delta(\ln \ln M - \ln \varepsilon)$ moments, and formal
`PaperLib.Computability.RealRAM` polynomial-time solver / $O(2^{rk})$ single-moment evaluation /
quasi-polynomial total work bounds.

## Main declarations

* `Papers.arxiv_2608_03687.partitionScaleFun`,
  `Papers.arxiv_2608_03687.partitionMajorant`,
  `Papers.arxiv_2608_03687.partitionScaleMoment`,
  `Papers.arxiv_2608_03687.tupleSupport`: scaled partition function `(2.2)`, majorant `(1.5.4)`,
  `l`-fold moment sequence `(2.2.1)`, and combined coordinate support of a `k`-tuple of potentials.
* `Papers.arxiv_2608_03687.differentiable_partitionScaleFun`,
  `Papers.arxiv_2608_03687.norm_partitionScaleFun_le`,
  `Papers.arxiv_2608_03687.partitionScaleFun_ne_zero_of_subgaussian`,
  `Papers.arxiv_2608_03687.partitionScaleFun_ne_zero_of_sparse`: entirety, `(1.5.4)` majorant
  bound, and zero-freeness on `closedBall 0 (1 + 2 * δ)` under `(1.5.2)–(1.5.3)`.
* `Papers.arxiv_2608_03687.iteratedDeriv_partitionScaleFun_zero_eq_sum_prod`: `(2.2.1)`.
* `Papers.arxiv_2608_03687.approxWithinRelError_partitionScaleFun`,
  `Papers.arxiv_2608_03687.approxWithinRelError_partitionScaleFun_of_subgaussian`,
  `Papers.arxiv_2608_03687.approxWithinRelError_partitionScaleFun_of_sparse`: deterministic
  relative-error approximation in both regimes.
* `Papers.arxiv_2608_03687.integral_prod_eq_sum_tupleSupport`,
  `Papers.arxiv_2608_03687.card_tupleSupport_bool_le`,
  `Papers.arxiv_2608_03687.sum_pow_Icc_le`,
  `Papers.arxiv_2608_03687.partitionScaleApprox_computableInPolyTime`,
  `Papers.arxiv_2608_03687.momentEval_realRAM_time`,
  `Papers.arxiv_2608_03687.quasiPolynomial_work_bound_of_subgaussian`,
  `Papers.arxiv_2608_03687.quasiPolynomial_work_bound_of_sparse`: local-support evaluation of
  moments (`O(2^{rk} * (k + 1))` Real-RAM steps), polynomial-time reconstruction from moments
  (`ComputableInPolyTime`), and quasi-polynomial total work bounds (`fields.tex:176-180, 278-279`).

## Source correspondence

* `fields.tex`, Sections `(1.5)` and `(2.2)`
  (`(1.5.1)–(1.5.5)`, `(2.2.1)`), `arXiv:2608.03687v2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_03687

open MeasureTheory ProbabilityTheory
open scoped BigOperators unitInterval

section ScaledPartition

/-- Scaled partition function `g(z) = E[exp(z * ∑_i φ_i)]` (`fields.tex:268`). -/
noncomputable def partitionScaleFun {ι : Type*} {m : ℕ}
    (φ : Fin m → (ι → Bool) → ℂ) (p : unitInterval) (z : ℂ) : ℂ :=
  ∫ x, Complex.exp (z * ∑ i : Fin m, φ i x) ∂bernoulliHomMeasure ι p

theorem partitionScaleFun_def {ι : Type*} {m : ℕ}
    (φ : Fin m → (ι → Bool) → ℂ) (p : unitInterval) (z : ℂ) :
    partitionScaleFun φ p z =
      ∫ x, Complex.exp (z * ∑ i : Fin m, φ i x) ∂bernoulliHomMeasure ι p := by
  rfl

@[simp, grind =]
theorem partitionScaleFun_zero {ι : Type*} {m : ℕ}
    (φ : Fin m → (ι → Bool) → ℂ) (p : unitInterval) : partitionScaleFun φ p 0 = 1 := by
  simp [partitionScaleFun_def]

theorem partitionScaleFun_one {ι : Type*} {m : ℕ}
    (φ : Fin m → (ι → Bool) → ℂ) (p : unitInterval) :
    partitionScaleFun φ p 1 =
      ∫ x, Complex.exp (∑ i : Fin m, φ i x) ∂bernoulliHomMeasure ι p := by
  simp [partitionScaleFun_def]

theorem partitionScaleFun_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (φ : Fin m → (ι → Bool) → ℂ) (p : unitInterval) (z : ℂ) :
    partitionScaleFun φ p z =
      ∑ x : ι → Bool, ((bernoulliHomMeasure ι p).real {x} : ℂ) *
        Complex.exp ((∑ i : Fin m, φ i x) * z) := by
  rw [partitionScaleFun_def, integral_countable Integrable.of_finite, tsum_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Complex.real_smul, mul_comm z _]

/-- `partitionScaleFun φ p` is an entire holomorphic function on `ℂ`. -/
theorem differentiable_partitionScaleFun {ι : Type*} [Finite ι] {m : ℕ}
    (φ : Fin m → (ι → Bool) → ℂ) (p : unitInterval) :
    Differentiable ℂ (partitionScaleFun φ p) := by
  classical
  have := Fintype.ofFinite ι
  rw [show partitionScaleFun φ p = fun z ↦ ∑ x : ι → Bool,
      ((bernoulliHomMeasure ι p).real {x} : ℂ) * Complex.exp ((∑ i : Fin m, φ i x) * z) from
    funext (partitionScaleFun_eq_sum φ p)]
  exact Differentiable.fun_sum fun x _ ↦
    (Differentiable.cexp (differentiable_id.const_mul _)).const_mul _

theorem differentiableOn_partitionScaleFun {ι : Type*} [Finite ι] {m : ℕ}
    (φ : Fin m → (ι → Bool) → ℂ) (p : unitInterval) (s : Set ℂ) :
    DifferentiableOn ℂ (partitionScaleFun φ p) s :=
  (differentiable_partitionScaleFun φ p).differentiableOn

theorem contDiff_partitionScaleFun {ι : Type*} [Finite ι] {m : ℕ}
    (φ : Fin m → (ι → Bool) → ℂ) (p : unitInterval) (n : WithTop ℕ∞) :
    ContDiff ℂ n (partitionScaleFun φ p) :=
  (differentiable_partitionScaleFun φ p).contDiff

/-- Majorant `M = 3 * exp ((1 + 2 * δ) * r * ∑_i L_i)` (`fields.tex:175`). -/
noncomputable def partitionMajorant {m : ℕ} (δ : ℝ) (r : ℕ) (L : Fin m → ℝ) : ℝ :=
  3 * Real.exp ((1 + 2 * δ) * (r : ℝ) * ∑ i : Fin m, L i)

theorem partitionMajorant_def {m : ℕ} (δ : ℝ) (r : ℕ) (L : Fin m → ℝ) :
    partitionMajorant δ r L = 3 * Real.exp ((1 + 2 * δ) * (r : ℝ) * ∑ i : Fin m, L i) := by
  rfl

theorem three_le_partitionMajorant {m : ℕ} {δ : ℝ} {r : ℕ} {L : Fin m → ℝ}
    (hδ : 0 ≤ 1 + 2 * δ) (hL : ∀ i, 0 ≤ L i) : 3 ≤ partitionMajorant δ r L := by
  rw [partitionMajorant_def]
  have hexp : 1 ≤ Real.exp ((1 + 2 * δ) * (r : ℝ) * ∑ i : Fin m, L i) :=
    Real.one_le_exp (mul_nonneg (mul_nonneg hδ (Nat.cast_nonneg r))
      (Finset.sum_nonneg fun i _ ↦ hL i))
  linarith

theorem one_le_partitionMajorant {m : ℕ} {δ : ℝ} {r : ℕ} {L : Fin m → ℝ}
    (hδ : 0 ≤ 1 + 2 * δ) (hL : ∀ i, 0 ≤ L i) : 1 ≤ partitionMajorant δ r L :=
  le_trans (by norm_num) (three_le_partitionMajorant hδ hL)

theorem log_log_partitionMajorant_nonneg {m : ℕ} {δ : ℝ} {r : ℕ} {L : Fin m → ℝ}
    (hδ : 0 ≤ 1 + 2 * δ) (hL : ∀ i, 0 ≤ L i) :
    0 ≤ Real.log (Real.log (partitionMajorant δ r L)) := by
  have hlog3 : 1 < Real.log 3 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr Real.exp_one_lt_three
  exact (Real.log_pos (lt_of_lt_of_le hlog3
    (Real.log_le_log (by norm_num) (three_le_partitionMajorant hδ hL)))).le

/-- Using `(1.5.1)` (`φ (fun _ ↦ false) = 0`) and `|J| ≤ r`, `‖φ x‖ ≤ L * r`. -/
theorem norm_le_mul_card_of_dependsOnlyOn {ι : Type*} [Fintype ι]
    {φ : (ι → Bool) → ℂ} {L : ℝ} {J : Finset ι} (hφ0 : φ (fun _ ↦ false) = 0)
    (hlip : IsHammingLipschitz L φ) (hdep : DependsOnlyOn φ (J : Set ι)) {r : ℕ}
    (hr : J.card ≤ r) (x : ι → Bool) : ‖φ x‖ ≤ L * (r : ℝ) := by
  classical
  let x' : ι → Bool := fun j ↦ if j ∈ J then x j else false
  have hxeq : φ x = φ x' := hdep.eq_of_eqOn fun j hj ↦ by
    dsimp only [x']
    simp [Finset.mem_coe.mp hj]
  have hdist : hammingDist x' (fun _ ↦ false) ≤ r := by
    refine le_trans ?_ hr
    rw [hammingDist]
    refine Finset.card_le_card fun j hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, x'] at hj
    by_contra hjJ
    simp [hjJ] at hj
  calc ‖φ x‖ = ‖φ x' - φ (fun _ ↦ false)‖ := by rw [hxeq, hφ0, sub_zero]
    _ ≤ L * (hammingDist x' (fun _ ↦ false) : ℝ) := hlip.norm_sub_le x' _
    _ ≤ L * (r : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hdist) hlip.nonneg

/-- **Bound `(1.5.4)` (`fields.tex:272`)**: for `z ∈ closedBall 0 (1 + 2 * δ)`,
`‖g(z)‖ ≤ partitionMajorant δ r L`. -/
theorem norm_partitionScaleFun_le {ι : Type*} [Fintype ι] {m r : ℕ}
    {δ : ℝ} (hδ : 0 ≤ 1 + 2 * δ) {φ : Fin m → (ι → Bool) → ℂ} {L : Fin m → ℝ}
    {J : Fin m → Finset ι} (hφ0 : ∀ i, φ i (fun _ ↦ false) = 0)
    (hφ_lip : ∀ i, IsHammingLipschitz (L i) (φ i))
    (hφ_dep : ∀ i, DependsOnlyOn (φ i) (J i : Set ι)) (hJ_card : ∀ i, (J i).card ≤ r)
    (p : unitInterval) {z : ℂ} (hz : z ∈ Metric.closedBall 0 (1 + 2 * δ)) :
    ‖partitionScaleFun φ p z‖ ≤ partitionMajorant δ r L := by
  have hz_norm : ‖z‖ ≤ 1 + 2 * δ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hbound : ∀ x : ι → Bool, ‖Complex.exp (z * ∑ i : Fin m, φ i x)‖ ≤
      Real.exp ((1 + 2 * δ) * (r : ℝ) * ∑ i : Fin m, L i) := by
    intro x
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
    have hsum_norm : ‖∑ i : Fin m, φ i x‖ ≤ (r : ℝ) * ∑ i : Fin m, L i := by
      calc ‖∑ i : Fin m, φ i x‖ ≤ ∑ i : Fin m, ‖φ i x‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin m, L i * (r : ℝ) := Finset.sum_le_sum fun i _ ↦
            norm_le_mul_card_of_dependsOnlyOn (hφ0 i) (hφ_lip i) (hφ_dep i) (hJ_card i) x
        _ = (r : ℝ) * ∑ i : Fin m, L i := by rw [← Finset.sum_mul, mul_comm]
    calc ‖z * ∑ i : Fin m, φ i x‖ = ‖z‖ * ‖∑ i : Fin m, φ i x‖ := norm_mul z _
      _ ≤ (1 + 2 * δ) * ((r : ℝ) * ∑ i : Fin m, L i) :=
          mul_le_mul hz_norm hsum_norm (norm_nonneg _) hδ
      _ = (1 + 2 * δ) * (r : ℝ) * ∑ i : Fin m, L i := by ring
  have hint_le : ‖partitionScaleFun φ p z‖ ≤
      Real.exp ((1 + 2 * δ) * (r : ℝ) * ∑ i : Fin m, L i) := by
    rw [partitionScaleFun_def]
    calc ‖∫ x, Complex.exp (z * ∑ i : Fin m, φ i x) ∂bernoulliHomMeasure ι p‖
        ≤ ∫ x, ‖Complex.exp (z * ∑ i : Fin m, φ i x)‖ ∂bernoulliHomMeasure ι p :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ : ι → Bool, Real.exp ((1 + 2 * δ) * (r : ℝ) * ∑ i : Fin m, L i)
            ∂bernoulliHomMeasure ι p :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) Integrable.of_finite
            (ae_of_all _ hbound)
      _ = Real.exp ((1 + 2 * δ) * (r : ℝ) * ∑ i : Fin m, L i) := by simp
  refine hint_le.trans ?_
  rw [partitionMajorant_def]
  have hexp_pos : 0 < Real.exp ((1 + 2 * δ) * (r : ℝ) * ∑ i : Fin m, L i) := Real.exp_pos _
  linarith

/-- Sub-Gaussian zero-freeness of `partitionScaleFun` on `closedBall 0 (1 + 2 * δ)` under
slack `(1.5.2)`. -/
theorem partitionScaleFun_ne_zero_of_subgaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m r : ℕ} {p q δ : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hsum : p + q = 1)
    {φ : Fin m → (ι → Bool) → ℂ} {L : Fin m → ℝ} {J : Fin m → Finset ι}
    (hpr : 12 ≤ (r : ℝ) * p) (hφ_lip : ∀ i : Fin m, IsHammingLipschitz (L i) (φ i))
    (hφ_dep : ∀ i : Fin m, DependsOnlyOn (φ i) (J i : Set ι))
    (hJ_card : ∀ i : Fin m, (J i).card ≤ r)
    (hinf : ∀ j : ι,
      (1 + 2 * δ) * ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ j ∈ J i), L i ≤
        1 / (10 * Real.sqrt ((r : ℝ) * p)))
    {z : ℂ} (hz : z ∈ Metric.closedBall 0 (1 + 2 * δ)) :
    partitionScaleFun φ (probParam hp hpq hsum) z ≠ 0 := by
  have hz_norm : ‖z‖ ≤ 1 + 2 * δ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  rw [partitionScaleFun_def]
  simp_rw [Finset.mul_sum]
  refine theorem_1_2 hp hpq hsum hpr (L := fun i ↦ ‖z‖ * L i) (J := J)
    (fun i ↦ (hφ_lip i).const_mul_complex z) (fun i ↦ (hφ_dep i).smul z) hJ_card fun j ↦ ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_right hz_norm
    (Finset.sum_nonneg fun i _ ↦ (hφ_lip i).nonneg)).trans (hinf j)

/-- Sparse-field zero-freeness of `partitionScaleFun` on `closedBall 0 (1 + 2 * δ)` under
slack `(1.5.3)`. -/
theorem partitionScaleFun_ne_zero_of_sparse {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m r : ℕ} {p q L δ : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hsum : p + q = 1)
    (hLpos : 0 < L) (hr : 1 ≤ r)
    {φ : Fin m → (ι → Bool) → ℂ} {L_fn : Fin m → ℝ} {J : Fin m → Finset ι}
    (hφ_lip : ∀ i : Fin m, IsHammingLipschitz (L_fn i) (φ i))
    (hφ_dep : ∀ i : Fin m, DependsOnlyOn (φ i) (J i : Set ι))
    (hJ_card : ∀ i : Fin m, (J i).card ≤ r)
    (hinf : ∀ j : ι,
      (1 + 2 * δ) * ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ j ∈ J i), L_fn i ≤
        (1 / 5 : ℝ) * L)
    (hp_eq : p = Real.exp (-6 * L) / (r : ℝ))
    {z : ℂ} (hz : z ∈ Metric.closedBall 0 (1 + 2 * δ)) :
    partitionScaleFun φ (probParam hp hpq hsum) z ≠ 0 := by
  have hz_norm : ‖z‖ ≤ 1 + 2 * δ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  rw [partitionScaleFun_def]
  simp_rw [Finset.mul_sum]
  refine theorem_1_3 hp hpq hsum hLpos hr (L_fn := fun i ↦ ‖z‖ * L_fn i) (J := J)
    (fun i ↦ (hφ_lip i).const_mul_complex z) (fun i ↦ (hφ_dep i).smul z) hJ_card
    (fun j ↦ ?_) hp_eq
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_right hz_norm
    (Finset.sum_nonneg fun i _ ↦ (hφ_lip i).nonneg)).trans (hinf j)

end ScaledPartition

section MomentTaylorApproximation

private lemma iteratedDeriv_const_mul_cexp_const_mul (l : ℕ) (c a z : ℂ) :
    iteratedDeriv l (fun w ↦ c * Complex.exp (a * w)) z = c * a ^ l * Complex.exp (a * z) := by
  induction l generalizing c with
  | zero => simp
  | succ l ih =>
    have hderiv : deriv (fun w ↦ c * Complex.exp (a * w)) =
        fun w ↦ (c * a) * Complex.exp (a * w) := by
      ext w
      have h1 : HasDerivAt (fun u : ℂ ↦ a * u) a w := by simpa using (hasDerivAt_id w).const_mul a
      have h2 : HasDerivAt (fun y : ℂ ↦ c * Complex.exp (a * y))
          (c * (Complex.exp (a * w) * a)) w := by
        simpa only [Function.comp_def] using
          ((Complex.hasDerivAt_exp (a * w)).comp w h1).const_mul c
      rw [h2.deriv]
      ring
    rw [iteratedDeriv_succ', hderiv, ih (c * a)]
    ring

private lemma iteratedDeriv_finset_sum {κ : Type*} (s : Finset κ) (f : κ → ℂ → ℂ)
    (hf : ∀ x ∈ s, Differentiable ℂ (f x)) (l : ℕ) (z : ℂ) :
    iteratedDeriv l (fun w ↦ ∑ x ∈ s, f x w) z = ∑ x ∈ s, iteratedDeriv l (f x) z := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hsplit : (fun w ↦ ∑ x ∈ insert a s, f x w) = f a + fun w ↦ ∑ x ∈ s, f x w :=
      funext fun _ ↦ Finset.sum_insert ha
    have hfa : ContDiffAt ℂ l (f a) z := (hf a (Finset.mem_insert_self a s)).contDiff.contDiffAt
    have hfs : ContDiffAt ℂ l (fun w ↦ ∑ x ∈ s, f x w) z :=
      (Differentiable.fun_sum fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)).contDiff.contDiffAt
    rw [hsplit, iteratedDeriv_add hfa hfs, Finset.sum_insert ha,
      ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)]

/-- Moment sequence `∑_{f : Fin l → Fin m} E[∏_t φ_{f t}]` (`fields.tex:277`). -/
noncomputable def partitionScaleMoment {ι : Type*} {m : ℕ}
    (φ : Fin m → (ι → Bool) → ℂ) (p : unitInterval) (l : ℕ) : ℂ :=
  ∑ f : Fin l → Fin m, ∫ x, (∏ t : Fin l, φ (f t) x) ∂bernoulliHomMeasure ι p

theorem partitionScaleMoment_def {ι : Type*} {m : ℕ}
    (φ : Fin m → (ι → Bool) → ℂ) (p : unitInterval) (l : ℕ) :
    partitionScaleMoment φ p l =
      ∑ f : Fin l → Fin m, ∫ x, (∏ t : Fin l, φ (f t) x) ∂bernoulliHomMeasure ι p := by
  rfl

/-- First identity in `(2.2.1)` (`fields.tex:277`): `g^{(l)}(0) = E[(∑_i φ_i)^l]`. -/
theorem iteratedDeriv_partitionScaleFun_zero {ι : Type*} [Finite ι] {m : ℕ}
    (φ : Fin m → (ι → Bool) → ℂ) (p : unitInterval) (l : ℕ) :
    iteratedDeriv l (partitionScaleFun φ p) 0 =
      ∫ x, (∑ i : Fin m, φ i x) ^ l ∂bernoulliHomMeasure ι p := by
  classical
  have := Fintype.ofFinite ι
  have hfun : partitionScaleFun φ p = fun z ↦ ∑ x : ι → Bool,
      ((bernoulliHomMeasure ι p).real {x} : ℂ) * Complex.exp ((∑ i : Fin m, φ i x) * z) :=
    funext (partitionScaleFun_eq_sum φ p)
  rw [hfun, iteratedDeriv_finset_sum Finset.univ
    (fun x z ↦ ((bernoulliHomMeasure ι p).real {x} : ℂ) * Complex.exp ((∑ i : Fin m, φ i x) * z))
    (fun x _ ↦ (Differentiable.cexp (differentiable_id.const_mul _)).const_mul _)]
  simp_rw [iteratedDeriv_const_mul_cexp_const_mul, mul_zero, Complex.exp_zero, mul_one]
  rw [integral_countable Integrable.of_finite, tsum_fintype]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Complex.real_smul]

/-- Expansion of `E[(∑_i φ_i)^l]` into `m^l` expectations of `l`-fold products. -/
theorem integral_pow_sum_eq_sum_prod {ι : Type*} [Finite ι] {m : ℕ}
    (φ : Fin m → (ι → Bool) → ℂ) (p : unitInterval) (l : ℕ) :
    ∫ x, (∑ i : Fin m, φ i x) ^ l ∂bernoulliHomMeasure ι p = partitionScaleMoment φ p l := by
  have := Fintype.ofFinite ι
  rw [show (fun x : ι → Bool ↦ (∑ i : Fin m, φ i x) ^ l) =
      fun x : ι → Bool ↦ ∑ f : Fin l → Fin m, ∏ t : Fin l, φ (f t) x from
    funext fun x ↦ Fintype.sum_pow (fun i ↦ φ i x) l,
    integral_finsetSum _ fun _ _ ↦ Integrable.of_finite, partitionScaleMoment_def]

/-- **Identity `(2.2.1)` (`fields.tex:277`)**: exact derivative/moment expansion
`g^{(l)}(0) = ∑_{i_1, ..., i_l} E[φ_{i_1} ⋯ φ_{i_l}]`. -/
theorem iteratedDeriv_partitionScaleFun_zero_eq_sum_prod {ι : Type*} [Finite ι] {m : ℕ}
    (φ : Fin m → (ι → Bool) → ℂ) (p : unitInterval) (l : ℕ) :
    iteratedDeriv l (partitionScaleFun φ p) 0 = partitionScaleMoment φ p l :=
  (iteratedDeriv_partitionScaleFun_zero φ p l).trans (integral_pow_sum_eq_sum_prod φ p l)

theorem approxWithinRelError_mono {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) {z₁ z₂ : ℂ}
    (h : ApproxWithinRelError ε₁ z₁ z₂) : ApproxWithinRelError ε₂ z₁ z₂ := by
  rw [approxWithinRelError_iff] at h ⊢
  rcases h with ⟨w₁, w₂, hw₁, hw₂, hdiff⟩
  exact ⟨w₁, w₂, hw₁, hw₂, hdiff.trans hε⟩

/-- **Partition-function approximation via Lemma 2.1 (`fields.tex:273-279`)**:
given zero-freeness of `partitionScaleFun φ p` on `closedBall 0 (1 + 2 * δ)`, there exists
`k = O_δ(log log M - log ε)` such that `exp(logDerivTaylorPoly (partitionScaleMoment φ p) k 1)`
approximates `E[exp(∑_i φ_i)]` within relative error `ε`, using at most `k^2` recurrence
steps. -/
theorem approxWithinRelError_partitionScaleFun {ι : Type*} [Fintype ι]
    {m r : ℕ} {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    {φ : Fin m → (ι → Bool) → ℂ} {L : Fin m → ℝ} {J : Fin m → Finset ι}
    (hφ0 : ∀ i, φ i (fun _ ↦ false) = 0)
    (hφ_lip : ∀ i, IsHammingLipschitz (L i) (φ i))
    (hφ_dep : ∀ i, DependsOnlyOn (φ i) (J i : Set ι))
    (hJ_card : ∀ i, (J i).card ≤ r) (p : unitInterval)
    (hgnz : ∀ z ∈ Metric.closedBall (0 : ℂ) (1 + 2 * δ), partitionScaleFun φ p z ≠ 0) :
    let M : ℝ := partitionMajorant δ r L
    ∃ k : ℕ, 1 ≤ k ∧
      (k : ℝ) ≤ (Real.log (max 1 (2 / δ ^ 2)) / Real.log (1 + δ) + 2) +
        (1 / Real.log (1 + δ)) * (Real.log (Real.log M) - Real.log ε) ∧
      ApproxWithinRelError ε (partitionScaleFun φ p 1)
        (Complex.exp (logDerivTaylorPoly (partitionScaleMoment φ p) k 1)) ∧
      ∑ l ∈ Finset.Icc 1 k, logDerivStepOps l ≤ k ^ 2 := by
  intro M
  have hδnn : 0 ≤ 1 + 2 * δ := by positivity
  have hL : ∀ i, 0 ≤ L i := fun i ↦ (hφ_lip i).nonneg
  have hM1 : 1 ≤ M := one_le_partitionMajorant hδnn hL
  have hlogM_gt1 : 1 < Real.log M :=
    lt_of_lt_of_le ((Real.lt_log_iff_exp_lt (by norm_num)).mpr Real.exp_one_lt_three)
      (Real.log_le_log (by norm_num) (three_le_partitionMajorant hδnn hL))
  have hlogM_pos : 0 < Real.log M := lt_trans zero_lt_one hlogM_gt1
  obtain ⟨k, hk1, hk_err, hk_deg⟩ := exists_taylorDegree_le hδ hM1 hε
  obtain ⟨h, hh_cont, -, hh0, hexp, -, -, -⟩ :=
    exists_logBranch_closedBall_taylor_bound hδ hM1
      (differentiableOn_partitionScaleFun φ p (Metric.closedBall 0 (1 + 2 * δ)))
      (partitionScaleFun_zero φ p) hgnz
      (fun z hz ↦ norm_partitionScaleFun_le hδnn hφ0 hφ_lip hφ_dep hJ_card p hz)
  have hsub : Metric.ball (0 : ℂ) (1 + 2 * δ) ⊆ Metric.closedBall (0 : ℂ) (1 + 2 * δ) :=
    Metric.ball_subset_closedBall
  have happrox := approxWithinRelError_mono hk_err <|
    approxWithinRelError_exp_logDerivTaylorPoly hδ hM1
      (differentiableOn_partitionScaleFun φ p (Metric.ball 0 (1 + 2 * δ)))
      (partitionScaleFun_zero φ p)
      (fun z hz ↦ norm_partitionScaleFun_le hδnn hφ0 hφ_lip hφ_dep hJ_card p (hsub hz))
      (hh_cont.mono hsub) hh0 (fun z hz ↦ hexp z (hsub hz)) hk1
      (gDeriv := partitionScaleMoment φ p)
      (fun l _ _ ↦ (iteratedDeriv_partitionScaleFun_zero_eq_sum_prod φ p l).symm)
  have hk_bound : (k : ℝ) ≤ (Real.log (max 1 (2 / δ ^ 2)) / Real.log (1 + δ) + 2) +
      (1 / Real.log (1 + δ)) * (Real.log (Real.log M) - Real.log ε) := by
    have hlog1d : 0 < Real.log (1 + δ) := Real.log_pos (by linarith)
    have hA_le : max 1 (2 * Real.log M / (δ ^ 2 * ε)) ≤
        max 1 (2 / δ ^ 2) * (Real.log M / ε) := by
      refine max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _)
        ((one_le_div hε).mpr (hε1.trans hlogM_gt1.le))) ?_
      rw [show 2 * Real.log M / (δ ^ 2 * ε) = (2 / δ ^ 2) * (Real.log M / ε) by ring]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have hlog_le : Real.log (max 1 (2 * Real.log M / (δ ^ 2 * ε))) ≤
        Real.log (max 1 (2 / δ ^ 2)) + (Real.log (Real.log M) - Real.log ε) := by
      calc Real.log (max 1 (2 * Real.log M / (δ ^ 2 * ε)))
          ≤ Real.log (max 1 (2 / δ ^ 2) * (Real.log M / ε)) := Real.log_le_log (by positivity) hA_le
        _ = Real.log (max 1 (2 / δ ^ 2)) + (Real.log (Real.log M) - Real.log ε) := by
            rw [Real.log_mul (by positivity) (div_pos hlogM_pos hε).ne',
              Real.log_div hlogM_pos.ne' hε.ne']
    have hdiv_le : Real.log (max 1 (2 * Real.log M / (δ ^ 2 * ε))) / Real.log (1 + δ) ≤
        Real.log (max 1 (2 / δ ^ 2)) / Real.log (1 + δ) +
          (1 / Real.log (1 + δ)) * (Real.log (Real.log M) - Real.log ε) := by
      rw [one_div, inv_mul_eq_div, ← add_div]
      exact div_le_div_of_nonneg_right hlog_le hlog1d.le
    linarith
  exact ⟨k, hk1, hk_bound, happrox, sum_logDerivStepOps_le k⟩

/-- Relative-error approximation in the sub-Gaussian regime `(1.5.2)` (`fields.tex:169, 274`). -/
theorem approxWithinRelError_partitionScaleFun_of_subgaussian {ι : Type*} [Fintype ι]
    [DecidableEq ι] {m r : ℕ} {p q δ ε : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hsum : p + q = 1)
    (hδ : 0 < δ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    {φ : Fin m → (ι → Bool) → ℂ} {L : Fin m → ℝ} {J : Fin m → Finset ι}
    (hpr : 12 ≤ (r : ℝ) * p) (hφ0 : ∀ i, φ i (fun _ ↦ false) = 0)
    (hφ_lip : ∀ i, IsHammingLipschitz (L i) (φ i))
    (hφ_dep : ∀ i, DependsOnlyOn (φ i) (J i : Set ι)) (hJ_card : ∀ i, (J i).card ≤ r)
    (hinf : ∀ j : ι,
      (1 + 2 * δ) * ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ j ∈ J i), L i ≤
        1 / (10 * Real.sqrt ((r : ℝ) * p))) :
    let pI : unitInterval := probParam hp hpq hsum
    let M : ℝ := partitionMajorant δ r L
    ∃ k : ℕ, 1 ≤ k ∧
      (k : ℝ) ≤ (Real.log (max 1 (2 / δ ^ 2)) / Real.log (1 + δ) + 2) +
        (1 / Real.log (1 + δ)) * (Real.log (Real.log M) - Real.log ε) ∧
      ApproxWithinRelError ε (partitionScaleFun φ pI 1)
        (Complex.exp (logDerivTaylorPoly (partitionScaleMoment φ pI) k 1)) ∧
      ∑ l ∈ Finset.Icc 1 k, logDerivStepOps l ≤ k ^ 2 :=
  approxWithinRelError_partitionScaleFun hδ hε hε1 hφ0 hφ_lip hφ_dep hJ_card _ fun _ hz ↦
    partitionScaleFun_ne_zero_of_subgaussian hp hpq hsum hpr hφ_lip hφ_dep hJ_card hinf hz

/-- Relative-error approximation in the sparse-field regime `(1.5.3)` (`fields.tex:171, 274`). -/
theorem approxWithinRelError_partitionScaleFun_of_sparse {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m r : ℕ} {p q L δ ε : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hsum : p + q = 1)
    (hLpos : 0 < L) (hr : 1 ≤ r) (hδ : 0 < δ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    {φ : Fin m → (ι → Bool) → ℂ} {L_fn : Fin m → ℝ} {J : Fin m → Finset ι}
    (hφ0 : ∀ i, φ i (fun _ ↦ false) = 0)
    (hφ_lip : ∀ i, IsHammingLipschitz (L_fn i) (φ i))
    (hφ_dep : ∀ i, DependsOnlyOn (φ i) (J i : Set ι)) (hJ_card : ∀ i, (J i).card ≤ r)
    (hinf : ∀ j : ι,
      (1 + 2 * δ) * ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ j ∈ J i), L_fn i ≤
        (1 / 5 : ℝ) * L)
    (hp_eq : p = Real.exp (-6 * L) / (r : ℝ)) :
    let pI : unitInterval := probParam hp hpq hsum
    let M : ℝ := partitionMajorant δ r L_fn
    ∃ k : ℕ, 1 ≤ k ∧
      (k : ℝ) ≤ (Real.log (max 1 (2 / δ ^ 2)) / Real.log (1 + δ) + 2) +
        (1 / Real.log (1 + δ)) * (Real.log (Real.log M) - Real.log ε) ∧
      ApproxWithinRelError ε (partitionScaleFun φ pI 1)
        (Complex.exp (logDerivTaylorPoly (partitionScaleMoment φ pI) k 1)) ∧
      ∑ l ∈ Finset.Icc 1 k, logDerivStepOps l ≤ k ^ 2 :=
  approxWithinRelError_partitionScaleFun hδ hε hε1 hφ0 hφ_lip hφ_dep hJ_card _ fun _ hz ↦
    partitionScaleFun_ne_zero_of_sparse hp hpq hsum hLpos hr hφ_lip hφ_dep hJ_card hinf hp_eq hz

end MomentTaylorApproximation

section MomentComplexity

/-- Combined coordinate support `⋃_t J(f t)` of a product `∏_t φ_{f t}` (`fields.tex:180`). -/
def tupleSupport {ι : Type*} [DecidableEq ι] {m l : ℕ}
    (J : Fin m → Finset ι) (f : Fin l → Fin m) : Finset ι :=
  Finset.univ.biUnion (fun t ↦ J (f t))

theorem tupleSupport_def {ι : Type*} [DecidableEq ι] {m l : ℕ}
    (J : Fin m → Finset ι) (f : Fin l → Fin m) :
    tupleSupport J f = Finset.univ.biUnion (fun t ↦ J (f t)) := by
  rfl

theorem tupleSupport_card_le {ι : Type*} [DecidableEq ι] {m l r : ℕ}
    {J : Fin m → Finset ι} (hJ : ∀ i, (J i).card ≤ r) (f : Fin l → Fin m) :
    (tupleSupport J f).card ≤ l * r := by
  rw [tupleSupport_def]
  simpa only [Finset.card_univ, Fintype.card_fin] using
    Finset.card_biUnion_le_card_mul (Finset.univ : Finset (Fin l)) (fun t ↦ J (f t)) r
      fun t _ ↦ hJ (f t)

theorem dependsOnlyOn_prod_tupleSupport {ι : Type*} [DecidableEq ι] {m l : ℕ}
    {φ : Fin m → (ι → Bool) → ℂ} {J : Fin m → Finset ι}
    (hdep : ∀ i, DependsOnlyOn (φ i) (J i : Set ι)) (f : Fin l → Fin m) :
    DependsOnlyOn (fun x ↦ ∏ t : Fin l, φ (f t) x) (tupleSupport J f : Set ι) := by
  rw [dependsOnlyOn_iff]
  intro x y hxy
  refine Finset.prod_congr rfl fun t _ ↦ (hdep (f t)).eq_of_eqOn fun j hj ↦ hxy j ?_
  rw [Finset.mem_coe, tupleSupport_def, Finset.mem_biUnion]
  exact ⟨t, Finset.mem_univ t, hj⟩

/-- Expectation of any `F : (ι → Bool) → E` depending only on `K : Finset ι` reduces to an
expectation over `↥K → Bool` (reusing `CubeLogInduction`'s conditional-extension choice). -/
theorem integral_bernoulliHomMeasure_of_dependsOnlyOn_finset {ι : Type*} [Finite ι]
    [DecidableEq ι] (K : Finset ι) (p : unitInterval) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : (ι → Bool) → E} (hF : DependsOnlyOn F (K : Set ι)) :
    ∫ x : ι → Bool, F x ∂bernoulliHomMeasure ι p =
      ∫ y : ↥K → Bool, F (fun j ↦ if hj : j ∈ K then y ⟨j, hj⟩ else false)
        ∂bernoulliHomMeasure ↥K p := by
  let ψ : (↥K → Bool) → E := fun y ↦ F (fun j ↦ if hj : j ∈ K then y ⟨j, hj⟩ else false)
  calc ∫ x : ι → Bool, F x ∂bernoulliHomMeasure ι p
      = ∫ x : ι → Bool, ψ (fun j : ↥K ↦ x j.1) ∂bernoulliHomMeasure ι p :=
        integral_congr_ae (ae_of_all _ fun x ↦ hF.eq_of_eqOn fun j hj ↦ by
          dsimp only [ψ]
          simp [Finset.mem_coe.mp hj])
    _ = ∫ y : ↥K → Bool, ψ y ∂bernoulliHomMeasure ↥K p :=
        integral_bernoulliHomMeasure_pad ⟨Subtype.val, Subtype.val_injective⟩ p ψ

/-- Explicit coordinate-support sum formula for each moment `E[∏_t φ_{f t}]` (`fields.tex:180`):
the expectation reduces to a sum over `2 ^ |(tupleSupport J f)|` configurations. -/
theorem integral_prod_eq_sum_tupleSupport {ι : Type*} [Finite ι] [DecidableEq ι] {m l : ℕ}
    {φ : Fin m → (ι → Bool) → ℂ} {J : Fin m → Finset ι}
    (hdep : ∀ i, DependsOnlyOn (φ i) (J i : Set ι)) (p : unitInterval) (f : Fin l → Fin m) :
    ∫ x : ι → Bool, (∏ t : Fin l, φ (f t) x) ∂bernoulliHomMeasure ι p =
      ∑ y : ↥(tupleSupport J f) → Bool,
        ((bernoulliHomMeasure ↥(tupleSupport J f) p).real {y} : ℂ) *
          ∏ t : Fin l, φ (f t)
            (fun j ↦ if hj : j ∈ tupleSupport J f then y ⟨j, hj⟩ else false) := by
  rw [integral_bernoulliHomMeasure_of_dependsOnlyOn_finset (tupleSupport J f) p
      (dependsOnlyOn_prod_tupleSupport hdep f),
    integral_countable Integrable.of_finite, tsum_fintype]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Complex.real_smul]

theorem card_tupleSupport_bool_le {ι : Type*} [DecidableEq ι] {m l r k : ℕ}
    {J : Fin m → Finset ι} (hJ : ∀ i, (J i).card ≤ r) (f : Fin l → Fin m) (hlk : l ≤ k) :
    Fintype.card (↥(tupleSupport J f) → Bool) ≤ 2 ^ (r * k) := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  exact Nat.pow_le_pow_right (by norm_num)
    ((tupleSupport_card_le hJ f).trans (by rw [mul_comm]; exact Nat.mul_le_mul_left r hlk))

/-- Total number of `l`-fold moments for `1 ≤ l ≤ k` is at most `m ^ (k + 1)` when `m ≥ 2`
(`fields.tex:180, 278`). -/
theorem sum_pow_Icc_le {m k : ℕ} (hm : 2 ≤ m) :
    ∑ l ∈ Finset.Icc 1 k, m ^ l ≤ m ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext l
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    calc m ^ (k + 1) + ∑ l ∈ Finset.Icc 1 k, m ^ l ≤ 2 * m ^ (k + 1) := by linarith
      _ ≤ m * m ^ (k + 1) := Nat.mul_le_mul_right _ hm
      _ = m ^ (k + 1 + 1) := (pow_succ' m (k + 1)).symm

/-- Unconditional moment-count bound without assuming `2 ≤ m`. -/
theorem sum_pow_Icc_le_max (m k : ℕ) :
    ∑ l ∈ Finset.Icc 1 k, m ^ l ≤ (max 2 m) ^ (k + 1) := by
  calc ∑ l ∈ Finset.Icc 1 k, m ^ l
      ≤ ∑ l ∈ Finset.Icc 1 k, (max 2 m) ^ l :=
        Finset.sum_le_sum fun l _ ↦ Nat.pow_le_pow_left (le_max_right 2 m) l
    _ ≤ (max 2 m) ^ (k + 1) := sum_pow_Icc_le (le_max_left 2 m)

open PaperLib.Computability.RealRAM

/-- **Polynomial-time Real-RAM computability from expectation blocks (`fields.tex:176`)**:
given a `k`-block list `blocks : List (List ℂ)` encoding the expectations `E[φ_{i_1} ⋯ φ_{i_l}]`,
`momentSumAndSolveProg` computes `logDerivTaylorPoly gDeriv k 1` in `RealRAM.ComputableInPolyTime`
with respect to `momentBlocksSize blocks = N + k`. -/
theorem partitionScaleApprox_computableInPolyTime :
    ComputableInPolyTime encodeMomentBlocks momentSolveOutputSpec momentBlocksSize
      (fun blocks z ↦
        let gDeriv : ℕ → ℂ := fun l ↦
          if hl : 1 ≤ l ∧ l ≤ blocks.length then
            (blocks[l - 1]'(by omega)).sum
          else 0
        z = logDerivTaylorPoly gDeriv blocks.length 1) := by
  rw [computableInPolyTime_iff]
  obtain ⟨e, he⟩ := computableInPolyTime_iff.mp momentSumAndSolve_computableInPolyTime
  refine ⟨e, he.mono_rel fun blocks z hz ↦ ?_⟩
  dsimp only at hz ⊢
  rw [hz, sum_normLogDerivSeq_eq_logDerivTaylorPoly]

/-- **Single-moment Real-RAM `O(2^{rk} * (k + 1))` evaluation (`fields.tex:180`)**:
given an enumeration `enum : Fin nCfg ≃ (↥(tupleSupport J f) → Bool)` of the local Boolean cube
(with `nCfg ≤ 2 ^ (r * k)` for `l ≤ k`) and memory `(r0, i0)` storing `(nCfg, l)` and the local
weights `prob c` and factor values `vals c t`, `momentEvalProg` halts within
`20 * 2 ^ (r * k) * (k + 1) + 15` Real-RAM steps with exact expectation
`∫ x, (∏ t : Fin l, φ (f t) x) ∂bernoulliHomMeasure ι p` stored in `(rmem 4, rmem 5)`. -/
theorem momentEval_realRAM_time {ι : Type*} [Finite ι] [DecidableEq ι] {m l k r : ℕ}
    {φ : Fin m → (ι → Bool) → ℂ} {J : Fin m → Finset ι}
    (hdep : ∀ i, DependsOnlyOn (φ i) (J i : Set ι)) (hJ : ∀ i, (J i).card ≤ r)
    (p : unitInterval) (f : Fin l → Fin m) (hlk : l ≤ k)
    (enum : Fin (Fintype.card (↥(tupleSupport J f) → Bool)) ≃ (↥(tupleSupport J f) → Bool))
    (r0 : ℕ → ℝ) (i0 : ℕ → ℤ)
    (hn : i0 0 = Fintype.card (↥(tupleSupport J f) → Bool)) (hl : i0 1 = l)
    (hp : ∀ c : Fin (Fintype.card (↥(tupleSupport J f) → Bool)),
      r0 (20 + 2 * (l + 1) * c.1) = (bernoulliHomMeasure ↥(tupleSupport J f) p).real {enum c})
    (hv : ∀ (c : Fin (Fintype.card (↥(tupleSupport J f) → Bool))) (t : Fin l),
      r0 (20 + 2 * (l + 1) * c.1 + 2 * (t.1 + 1)) =
        (φ (f t) (fun j ↦ if hj : j ∈ tupleSupport J f then enum c ⟨j, hj⟩ else false)).re ∧
      r0 (20 + 2 * (l + 1) * c.1 + 2 * (t.1 + 1) + 1) =
        (φ (f t) (fun j ↦ if hj : j ∈ tupleSupport J f then enum c ⟨j, hj⟩ else false)).im) :
    let nCfg := Fintype.card (↥(tupleSupport J f) → Bool)
    let sf := run momentEvalProg (20 * nCfg * (l + 1) + 15) (State.init r0 i0)
    nCfg ≤ 2 ^ (r * k) ∧
    sf.halted = true ∧
    sf.steps ≤ 20 * 2 ^ (r * k) * (k + 1) + 15 ∧
    sf.rmem 4 = (∫ x, (∏ t : Fin l, φ (f t) x) ∂bernoulliHomMeasure ι p).re ∧
    sf.rmem 5 = (∫ x, (∏ t : Fin l, φ (f t) x) ∂bernoulliHomMeasure ι p).im := by
  let nCfg := Fintype.card (↥(tupleSupport J f) → Bool)
  let prob : Fin nCfg → ℝ := fun c ↦
    (bernoulliHomMeasure ↥(tupleSupport J f) p).real {enum c}
  let vals : Fin nCfg → Fin l → ℂ := fun c t ↦
    φ (f t) (fun j ↦ if hj : j ∈ tupleSupport J f then enum c ⟨j, hj⟩ else false)
  have hncfg : nCfg ≤ 2 ^ (r * k) := card_tupleSupport_bool_le hJ f hlk
  obtain ⟨hhalted, hsteps, hr4, hr5⟩ :=
    momentEvalProg_correct r0 i0 nCfg l prob vals hn hl hp hv
  have hint_eq : (∑ c : Fin nCfg, (prob c : ℂ) * ∏ t : Fin l, vals c t) =
      ∫ x, (∏ t : Fin l, φ (f t) x) ∂bernoulliHomMeasure ι p := by
    rw [integral_prod_eq_sum_tupleSupport hdep p f]
    exact (Equiv.sum_comp enum fun y ↦
      ((bernoulliHomMeasure ↥(tupleSupport J f) p).real {y} : ℂ) *
        ∏ t : Fin l, φ (f t) (fun j ↦ if hj : j ∈ tupleSupport J f then y ⟨j, hj⟩ else false))
  have hbound : 20 * nCfg * (l + 1) + 15 ≤ 20 * 2 ^ (r * k) * (k + 1) + 15 := by
    have hmul : 20 * nCfg * (l + 1) ≤ 20 * 2 ^ (r * k) * (k + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 20 hncfg) (Nat.succ_le_succ hlk)
    omega
  refine ⟨hncfg, hhalted, hsteps.trans hbound, ?_, ?_⟩
  · rw [hr4, hint_eq]
  · rw [hr5, hint_eq]

private lemma moment_blocks_realize_and_solve {ι : Type*} [Finite ι] {m k : ℕ}
    (φ : Fin m → (ι → Bool) → ℂ) (p : unitInterval) :
    ∃ blocks : List (List ℂ),
      blocks.length = k ∧
      (∀ (l : ℕ) (_hl1 : 1 ≤ l) (_hlk : l ≤ k) (hblk : l - 1 < blocks.length),
        (blocks[l - 1]'hblk).length = m ^ l ∧
        (blocks[l - 1]'hblk).sum = partitionScaleMoment φ p l ∧
        ∃ enumF : Fin (m ^ l) ≃ (Fin l → Fin m),
          ∀ (idx : Fin (m ^ l)) (hidx : idx.1 < (blocks[l - 1]'hblk).length),
            (blocks[l - 1]'hblk)[idx.1]'hidx =
              ∫ x, (∏ t : Fin l, φ (enumF idx t) x) ∂bernoulliHomMeasure ι p) ∧
      momentBlocksSize blocks ≤ (max 2 m) ^ (k + 1) + k ∧
      let sf := run momentSumAndSolveProg (80 * momentBlocksSize blocks ^ 2 + 80)
        (State.init (encodeMomentBlocks blocks).1 (encodeMomentBlocks blocks).2)
      sf.halted = true ∧
      sf.steps ≤ 80 * ((max 2 m) ^ (k + 1) + k) ^ 2 + 80 ∧
      sf.rmem 4 + sf.rmem 5 * Complex.I =
        logDerivTaylorPoly (partitionScaleMoment φ p) k 1 := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let eqv (l : ℕ) : Fin (m ^ l) ≃ (Fin l → Fin m) :=
    (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin l → Fin m) = m ^ l)).symm
  let mkBlock : ℕ → List ℂ := fun l ↦
    List.ofFn fun idx : Fin (m ^ l) ↦
      ∫ x, (∏ t : Fin l, φ (eqv l idx t) x) ∂bernoulliHomMeasure ι p
  let blocks : List (List ℂ) := List.ofFn fun i : Fin k ↦ mkBlock (i.1 + 1)
  have hlen_blocks : blocks.length = k := by simp [blocks]
  have hspec : ∀ (l : ℕ) (_hl1 : 1 ≤ l) (hlk : l ≤ k) (hblk : l - 1 < blocks.length),
      (blocks[l - 1]'hblk).length = m ^ l ∧
      (blocks[l - 1]'hblk).sum = partitionScaleMoment φ p l ∧
      ∃ enumF : Fin (m ^ l) ≃ (Fin l → Fin m),
        ∀ (idx : Fin (m ^ l)) (hidx : idx.1 < (blocks[l - 1]'hblk).length),
          (blocks[l - 1]'hblk)[idx.1]'hidx =
            ∫ x, (∏ t : Fin l, φ (enumF idx t) x) ∂bernoulliHomMeasure ι p := by
    intro l hl1 hlk hblk
    have hidx : blocks[l - 1]'hblk = mkBlock l := by
      simp [blocks, show l - 1 + 1 = l by omega]
    refine ⟨by simp [hidx, mkBlock], ?_, ⟨eqv l, fun idx hidx_lt ↦ ?_⟩⟩
    · rw [hidx, List.sum_ofFn]
      exact (Equiv.sum_comp (eqv l) fun f ↦
        ∫ x, (∏ t : Fin l, φ (f t) x) ∂bernoulliHomMeasure ι p)
    · simp [hidx, mkBlock]
  have hsum_len : (blocks.map List.length).sum = ∑ l ∈ Finset.Icc 1 k, m ^ l := by
    have h1 : blocks.map List.length = List.ofFn fun i : Fin k ↦ m ^ (i.1 + 1) := by
      simp [blocks, mkBlock, List.map_ofFn, Function.comp_def]
    rw [h1, List.sum_ofFn]
    have hIcc : Finset.Icc 1 k = Finset.image (fun i : Fin k ↦ i.1 + 1) Finset.univ := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro ⟨hx1, hxk⟩
        exact ⟨⟨x - 1, by omega⟩, show (x - 1) + 1 = x by omega⟩
      · rintro ⟨⟨j, hj⟩, rfl⟩
        exact ⟨by omega, by omega⟩
    rw [hIcc, Finset.sum_image (fun a _ b _ hab ↦ Fin.ext (by omega))]
  have hsz_le : momentBlocksSize blocks ≤ (max 2 m) ^ (k + 1) + k := by
    rw [momentBlocksSize_def, hsum_len, hlen_blocks]
    exact Nat.add_le_add_right (sum_pow_Icc_le_max m k) k
  let gDerivB : ℕ → ℂ := fun l ↦
    if hl : 1 ≤ l ∧ l ≤ blocks.length then
      (blocks[l - 1]'(by omega)).sum
    else 0
  obtain ⟨hhalted, hsteps, hr4, hr5⟩ := momentSumAndSolveProg_run_encodeMomentBlocks blocks
  have hr4' : (run momentSumAndSolveProg (80 * momentBlocksSize blocks ^ 2 + 80)
      (State.init (encodeMomentBlocks blocks).1 (encodeMomentBlocks blocks).2)).rmem 4 =
      (logDerivTaylorPoly gDerivB blocks.length 1).re := by
    rw [hr4, sum_normLogDerivSeq_eq_logDerivTaylorPoly]
  have hr5' : (run momentSumAndSolveProg (80 * momentBlocksSize blocks ^ 2 + 80)
      (State.init (encodeMomentBlocks blocks).1 (encodeMomentBlocks blocks).2)).rmem 5 =
      (logDerivTaylorPoly gDerivB blocks.length 1).im := by
    rw [hr5, sum_normLogDerivSeq_eq_logDerivTaylorPoly]
  have hpoly_eq : logDerivTaylorPoly gDerivB blocks.length 1 =
      logDerivTaylorPoly (partitionScaleMoment φ p) k 1 := by
    rw [logDerivTaylorPoly_def, logDerivTaylorPoly_def, hlen_blocks]
    have hseq : ∀ l, l ≤ k → logDerivSeq gDerivB l = logDerivSeq (partitionScaleMoment φ p) l := by
      intro l hlk
      induction l using Nat.strong_induction_on with
      | ind l ih =>
        rcases l with _ | m
        · simp
        · rw [logDerivSeq_succ, logDerivSeq_succ]
          have hcond1 : 1 ≤ m + 1 ∧ m + 1 ≤ k := ⟨Nat.succ_pos m, hlk⟩
          have hg1 : gDerivB (m + 1) = partitionScaleMoment φ p (m + 1) := by
            simp only [gDerivB, hlen_blocks, dite_eq_left hcond1]
            exact (hspec (m + 1) (Nat.succ_pos m) hlk (by omega)).2.1
          rw [hg1]
          congr 1
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          obtain ⟨hi1, him⟩ := Finset.mem_Ico.mp hi
          have hik : i ≤ k := (Nat.le_of_lt him).trans hlk
          have hgi : gDerivB i = partitionScaleMoment φ p i := by
            simp only [gDerivB, hlen_blocks, dite_eq_left (⟨hi1, hik⟩ : 1 ≤ i ∧ i ≤ k)]
            exact (hspec i hi1 hik (by omega)).2.1
          rw [hgi, ih (m + 1 - i) (by omega) (by omega)]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    rw [hseq l (Finset.mem_Icc.mp hl).2]
  have hsteps_le : (run momentSumAndSolveProg (80 * momentBlocksSize blocks ^ 2 + 80)
      (State.init (encodeMomentBlocks blocks).1 (encodeMomentBlocks blocks).2)).steps ≤
      80 * ((max 2 m) ^ (k + 1) + k) ^ 2 + 80 := by
    refine hsteps.trans ?_
    exact Nat.add_le_add_right
      (Nat.mul_le_mul_left 80 (Nat.pow_le_pow_left hsz_le 2)) 80
  have hcmplx : (run momentSumAndSolveProg (80 * momentBlocksSize blocks ^ 2 + 80)
        (State.init (encodeMomentBlocks blocks).1 (encodeMomentBlocks blocks).2)).rmem 4 +
      (run momentSumAndSolveProg (80 * momentBlocksSize blocks ^ 2 + 80)
        (State.init (encodeMomentBlocks blocks).1 (encodeMomentBlocks blocks).2)).rmem 5 *
        Complex.I =
      logDerivTaylorPoly (partitionScaleMoment φ p) k 1 := by
    rw [hr4', hr5', hpoly_eq, Complex.re_add_im]
  exact ⟨blocks, hlen_blocks, hspec, hsz_le, hhalted, hsteps_le, hcmplx⟩

/-- **Formal quasi-polynomial total work bound in the sub-Gaussian regime (`fields.tex:176-180,
278-279`)**: under Theorem `(1.2)` with `2 * δ` slack, there exist `k = O_δ(ln ln M - ln ε)` and a
block table of `N ≤ (max 2 m)^{k+1}` exact moment expectations summing to `partitionScaleMoment`
(each expectation evaluated by `momentEvalProg` in `≤ 20 * 2^{rk} * (k + 1) + 15` Real-RAM steps)
such that `momentSumAndSolveProg` halts in `≤ 80 * ((max 2 m)^{k+1} + k)^2 + 80` Real-RAM steps
with `ApproxWithinRelError ε`. -/
theorem quasiPolynomial_work_bound_of_subgaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m r : ℕ} {p q δ ε : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hsum : p + q = 1)
    (hδ : 0 < δ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    {φ : Fin m → (ι → Bool) → ℂ} {L : Fin m → ℝ} {J : Fin m → Finset ι}
    (hpr : 12 ≤ (r : ℝ) * p) (hφ0 : ∀ i, φ i (fun _ ↦ false) = 0)
    (hφ_lip : ∀ i, IsHammingLipschitz (L i) (φ i))
    (hφ_dep : ∀ i, DependsOnlyOn (φ i) (J i : Set ι)) (hJ_card : ∀ i, (J i).card ≤ r)
    (hinf : ∀ j : ι,
      (1 + 2 * δ) * ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ j ∈ J i), L i ≤
        1 / (10 * Real.sqrt ((r : ℝ) * p))) :
    let pI : unitInterval := probParam hp hpq hsum
    let M : ℝ := partitionMajorant δ r L
    ∃ (k : ℕ) (blocks : List (List ℂ)),
      1 ≤ k ∧
      (k : ℝ) ≤ (Real.log (max 1 (2 / δ ^ 2)) / Real.log (1 + δ) + 2) +
        (1 / Real.log (1 + δ)) * (Real.log (Real.log M) - Real.log ε) ∧
      blocks.length = k ∧
      momentBlocksSize blocks ≤ (max 2 m) ^ (k + 1) + k ∧
      (∀ (l : ℕ) (_hl1 : 1 ≤ l) (_hlk : l ≤ k) (hblk : l - 1 < blocks.length),
        (blocks[l - 1]'hblk).length = m ^ l ∧
        (blocks[l - 1]'hblk).sum = partitionScaleMoment φ pI l ∧
        ∃ enumF : Fin (m ^ l) ≃ (Fin l → Fin m),
          ∀ (idx : Fin (m ^ l)) (hidx : idx.1 < (blocks[l - 1]'hblk).length),
            (blocks[l - 1]'hblk)[idx.1]'hidx =
              ∫ x, (∏ t : Fin l, φ (enumF idx t) x) ∂bernoulliHomMeasure ι pI) ∧
      (∀ (l : ℕ) (_hl1 : 1 ≤ l) (_hlk : l ≤ k) (f : Fin l → Fin m),
        let nCfg := Fintype.card (↥(tupleSupport J f) → Bool)
        nCfg ≤ 2 ^ (r * k) ∧
        ∀ (enum : Fin nCfg ≃ (↥(tupleSupport J f) → Bool)) (r0 : ℕ → ℝ) (i0 : ℕ → ℤ),
          i0 0 = nCfg → i0 1 = l →
          (∀ c : Fin nCfg,
            r0 (20 + 2 * (l + 1) * c.1) =
              (bernoulliHomMeasure ↥(tupleSupport J f) pI).real {enum c}) →
          (∀ (c : Fin nCfg) (t : Fin l),
            r0 (20 + 2 * (l + 1) * c.1 + 2 * (t.1 + 1)) =
              (φ (f t) fun j ↦
                if hj : j ∈ tupleSupport J f then enum c ⟨j, hj⟩ else false).re ∧
            r0 (20 + 2 * (l + 1) * c.1 + 2 * (t.1 + 1) + 1) =
              (φ (f t) fun j ↦
                if hj : j ∈ tupleSupport J f then enum c ⟨j, hj⟩ else false).im) →
          let sf_f := run momentEvalProg (20 * nCfg * (l + 1) + 15) (State.init r0 i0)
          sf_f.halted = true ∧
          sf_f.steps ≤ 20 * 2 ^ (r * k) * (k + 1) + 15 ∧
          sf_f.rmem 4 + sf_f.rmem 5 * Complex.I =
            ∫ x, (∏ t : Fin l, φ (f t) x) ∂bernoulliHomMeasure ι pI) ∧
      let sf := run momentSumAndSolveProg (80 * momentBlocksSize blocks ^ 2 + 80)
        (State.init (encodeMomentBlocks blocks).1 (encodeMomentBlocks blocks).2)
      sf.halted = true ∧
      sf.steps ≤ 80 * ((max 2 m) ^ (k + 1) + k) ^ 2 + 80 ∧
      ApproxWithinRelError ε (partitionScaleFun φ pI 1)
        (Complex.exp (sf.rmem 4 + sf.rmem 5 * Complex.I)) := by
  intro pI M
  obtain ⟨k, hk1, hk_bound, happrox, -⟩ :=
    approxWithinRelError_partitionScaleFun_of_subgaussian hp hpq hsum hδ hε hε1
      hpr hφ0 hφ_lip hφ_dep hJ_card hinf
  obtain ⟨blocks, hlen, hspec, hsz, hhalted, hsteps, hcmplx⟩ :=
    moment_blocks_realize_and_solve φ pI (k := k)
  refine ⟨k, blocks, hk1, hk_bound, hlen, hsz, hspec, fun l _ hlk f ↦ ?_, hhalted, hsteps, ?_⟩
  · intro nCfg
    refine ⟨card_tupleSupport_bool_le hJ_card f hlk, fun enum r0 i0 hn hl hprob hvals ↦ ?_⟩
    obtain ⟨_, hhalted_f, hsteps_f, hr4_f, hr5_f⟩ :=
      momentEval_realRAM_time hφ_dep hJ_card pI f hlk enum r0 i0 hn hl hprob hvals
    refine ⟨hhalted_f, hsteps_f, ?_⟩
    rw [hr4_f, hr5_f, Complex.re_add_im]
  · rw [hcmplx]; exact happrox

/-- **Formal quasi-polynomial total work bound in the sparse-field regime (`fields.tex:176-180,
278-279`)**: under Theorem `(1.3)` with `2 * δ` slack, there exist `k = O_δ(ln ln M - ln ε)` and a
block table of `N ≤ (max 2 m)^{k+1}` exact moment expectations summing to `partitionScaleMoment`
(each expectation evaluated by `momentEvalProg` in `≤ 20 * 2^{rk} * (k + 1) + 15` Real-RAM steps)
such that `momentSumAndSolveProg` halts in `≤ 80 * ((max 2 m)^{k+1} + k)^2 + 80` Real-RAM steps
with `ApproxWithinRelError ε`. -/
theorem quasiPolynomial_work_bound_of_sparse {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m r : ℕ} {p q L δ ε : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hsum : p + q = 1)
    (hLpos : 0 < L) (hr : 1 ≤ r) (hδ : 0 < δ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    {φ : Fin m → (ι → Bool) → ℂ} {L_fn : Fin m → ℝ} {J : Fin m → Finset ι}
    (hφ0 : ∀ i, φ i (fun _ ↦ false) = 0)
    (hφ_lip : ∀ i, IsHammingLipschitz (L_fn i) (φ i))
    (hφ_dep : ∀ i, DependsOnlyOn (φ i) (J i : Set ι)) (hJ_card : ∀ i, (J i).card ≤ r)
    (hinf : ∀ j : ι,
      (1 + 2 * δ) * ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ j ∈ J i), L_fn i ≤
        (1 / 5 : ℝ) * L)
    (hp_eq : p = Real.exp (-6 * L) / (r : ℝ)) :
    let pI : unitInterval := probParam hp hpq hsum
    let M : ℝ := partitionMajorant δ r L_fn
    ∃ (k : ℕ) (blocks : List (List ℂ)),
      1 ≤ k ∧
      (k : ℝ) ≤ (Real.log (max 1 (2 / δ ^ 2)) / Real.log (1 + δ) + 2) +
        (1 / Real.log (1 + δ)) * (Real.log (Real.log M) - Real.log ε) ∧
      blocks.length = k ∧
      momentBlocksSize blocks ≤ (max 2 m) ^ (k + 1) + k ∧
      (∀ (l : ℕ) (_hl1 : 1 ≤ l) (_hlk : l ≤ k) (hblk : l - 1 < blocks.length),
        (blocks[l - 1]'hblk).length = m ^ l ∧
        (blocks[l - 1]'hblk).sum = partitionScaleMoment φ pI l ∧
        ∃ enumF : Fin (m ^ l) ≃ (Fin l → Fin m),
          ∀ (idx : Fin (m ^ l)) (hidx : idx.1 < (blocks[l - 1]'hblk).length),
            (blocks[l - 1]'hblk)[idx.1]'hidx =
              ∫ x, (∏ t : Fin l, φ (enumF idx t) x) ∂bernoulliHomMeasure ι pI) ∧
      (∀ (l : ℕ) (_hl1 : 1 ≤ l) (_hlk : l ≤ k) (f : Fin l → Fin m),
        let nCfg := Fintype.card (↥(tupleSupport J f) → Bool)
        nCfg ≤ 2 ^ (r * k) ∧
        ∀ (enum : Fin nCfg ≃ (↥(tupleSupport J f) → Bool)) (r0 : ℕ → ℝ) (i0 : ℕ → ℤ),
          i0 0 = nCfg → i0 1 = l →
          (∀ c : Fin nCfg,
            r0 (20 + 2 * (l + 1) * c.1) =
              (bernoulliHomMeasure ↥(tupleSupport J f) pI).real {enum c}) →
          (∀ (c : Fin nCfg) (t : Fin l),
            r0 (20 + 2 * (l + 1) * c.1 + 2 * (t.1 + 1)) =
              (φ (f t) fun j ↦
                if hj : j ∈ tupleSupport J f then enum c ⟨j, hj⟩ else false).re ∧
            r0 (20 + 2 * (l + 1) * c.1 + 2 * (t.1 + 1) + 1) =
              (φ (f t) fun j ↦
                if hj : j ∈ tupleSupport J f then enum c ⟨j, hj⟩ else false).im) →
          let sf_f := run momentEvalProg (20 * nCfg * (l + 1) + 15) (State.init r0 i0)
          sf_f.halted = true ∧
          sf_f.steps ≤ 20 * 2 ^ (r * k) * (k + 1) + 15 ∧
          sf_f.rmem 4 + sf_f.rmem 5 * Complex.I =
            ∫ x, (∏ t : Fin l, φ (f t) x) ∂bernoulliHomMeasure ι pI) ∧
      let sf := run momentSumAndSolveProg (80 * momentBlocksSize blocks ^ 2 + 80)
        (State.init (encodeMomentBlocks blocks).1 (encodeMomentBlocks blocks).2)
      sf.halted = true ∧
      sf.steps ≤ 80 * ((max 2 m) ^ (k + 1) + k) ^ 2 + 80 ∧
      ApproxWithinRelError ε (partitionScaleFun φ pI 1)
        (Complex.exp (sf.rmem 4 + sf.rmem 5 * Complex.I)) := by
  intro pI M
  obtain ⟨k, hk1, hk_bound, happrox, -⟩ :=
    approxWithinRelError_partitionScaleFun_of_sparse hp hpq hsum hLpos hr hδ hε hε1
      hφ0 hφ_lip hφ_dep hJ_card hinf hp_eq
  obtain ⟨blocks, hlen, hspec, hsz, hhalted, hsteps, hcmplx⟩ :=
    moment_blocks_realize_and_solve φ pI (k := k)
  refine ⟨k, blocks, hk1, hk_bound, hlen, hsz, hspec, fun l _ hlk f ↦ ?_, hhalted, hsteps, ?_⟩
  · intro nCfg
    refine ⟨card_tupleSupport_bool_le hJ_card f hlk, fun enum r0 i0 hn hl hprob hvals ↦ ?_⟩
    obtain ⟨_, hhalted_f, hsteps_f, hr4_f, hr5_f⟩ :=
      momentEval_realRAM_time hφ_dep hJ_card pI f hlk enum r0 i0 hn hl hprob hvals
    refine ⟨hhalted_f, hsteps_f, ?_⟩
    rw [hr4_f, hr5_f, Complex.re_add_im]
  · rw [hcmplx]; exact happrox

end MomentComplexity

end Papers.arxiv_2608_03687
