module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artatrana Suna, Prasanta Kumar Ray,
   "Threshold Phenomena and Bounds in Normalized Remainders of Degenerate Exponential
   Functions", arXiv:2607.01268 (v1), https://arxiv.org/abs/2607.01268v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.AbsolutelyMonotone
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2607_01268.IntegralRep

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# Absolute Monotonicity Classification of Normalized Degenerate Exponential Remainders

Formalization of Section 6 of Artatrana Suna and Prasanta Kumar Ray,
*"Threshold Phenomena and Bounds in Normalized Remainders of Degenerate Exponential Functions"*
(`arXiv:2607.01268v1`), under standard Lean axioms:

1. **Absolute monotonicity on $[0, \infty)$**: `IsAbsolutelyMonotone`, its definitional
   characterization `isAbsolutelyMonotone_def`, and equivalence
   `absolutelyMonotoneOn_Ici_zero_iff_isAbsolutelyMonotone` with Mathlib's
   `AbsolutelyMonotoneOn g (Set.Ici 0)` for functions $C^\infty$ on $(-1/\lambda, \infty)$.
2. **Descending Pochhammer sign lemmas**: nonnegativity at natural numbers
   (`descPochhammer_eval_natCast_nonneg`) and existence of a strictly negative value at some order
   $k \in \mathbb{N}$ whenever $\alpha \notin \mathbb{N}$ (`exists_descPochhammer_eval_neg`).
3. **Absolute monotonicity classification**: $T_{n,\lambda}[e_\lambda]$ is absolutely monotone on
   $[0, \infty)$ if and only if $\alpha = \frac{1}{\lambda} - n - 1 \in \mathbb{N}$
   (`isAbsolutelyMonotone_degNormRemainder_iff`, `absolutelyMonotoneOn_degNormRemainder_iff`).
4. **Countability, infinitude, and Lebesgue measure zero**: the admissible parameter set
   `absMonotoneParamSet n` equals $\{\frac{1}{n + 1 + m} \mid m \in \mathbb{N}\}$
   (`absMonotoneParamSet_eq_range`), is countably infinite (`countable_absMonotoneParamSet`,
   `infinite_absMonotoneParamSet`), and has Lebesgue measure zero (`volume_absMonotoneParamSet`),
   so $T_{n,\lambda}[e_\lambda]$ fails absolute monotonicity for Lebesgue-almost every $\lambda > 0$
   (`ae_not_absolutelyMonotoneOn_degNormRemainder`, `ae_not_isAbsolutelyMonotone_degNormRemainder`).

## Main declarations

* `IsAbsolutelyMonotone`, `isAbsolutelyMonotone_def`,
  `absolutelyMonotoneOn_Ici_zero_iff_isAbsolutelyMonotone`.
* `descPochhammer_eval_natCast_nonneg`, `exists_descPochhammer_eval_neg`.
* `isAbsolutelyMonotone_degNormRemainder_iff`, `absolutelyMonotoneOn_degNormRemainder_iff`.
* `absMonotoneParamSet`, `absMonotoneParamSet_def`, `absMonotoneParamSet_eq_range`,
  `countable_absMonotoneParamSet`, `infinite_absMonotoneParamSet`, `volume_absMonotoneParamSet`,
  `ae_not_absolutelyMonotoneOn_degNormRemainder`, `ae_not_isAbsolutelyMonotone_degNormRemainder`.
* `isAbsolutelyMonotone_degNormRemainder_zero_one`,
  `not_isAbsolutelyMonotone_degNormRemainder_zero_two`.

## Source correspondence

* `normalized_remainder_of_degenerate_exponential.tex`
  (`arXiv:2607.01268v1`, Section 6):
  - Section 6, `\label{def:abs-monotone}`: `IsAbsolutelyMonotone`, `isAbsolutelyMonotone_def`,
    `absolutelyMonotoneOn_Ici_zero_iff_isAbsolutelyMonotone`.
  - Section 6, `\label{thm:abs-monotonicity}`: `descPochhammer_eval_natCast_nonneg`,
    `exists_descPochhammer_eval_neg`, `isAbsolutelyMonotone_degNormRemainder_iff`,
    `absolutelyMonotoneOn_degNormRemainder_iff`.
  - Section 6, `\label{cor:ae-failure}`: `absMonotoneParamSet`, `absMonotoneParamSet_def`,
    `absMonotoneParamSet_eq_range`, `countable_absMonotoneParamSet`,
    `infinite_absMonotoneParamSet`, `volume_absMonotoneParamSet`,
    `ae_not_absolutelyMonotoneOn_degNormRemainder`, `ae_not_isAbsolutelyMonotone_degNormRemainder`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_01268

open Filter MeasureTheory Set Topology
open scoped ContDiff Nat Topology

/-! ### Absolute Monotonicity and Descending Pochhammer Sign Lemmas -/

/-- A function $g : \mathbb{R} \to \mathbb{R}$ is *absolutely monotone* on $[0, \infty)$ if
$g^{(k)}(u) \ge 0$ for every $k \in \mathbb{N}$ and every $u \ge 0$. -/
def IsAbsolutelyMonotone (g : ℝ → ℝ) : Prop :=
  ∀ k : ℕ, ∀ u : ℝ, 0 ≤ u → 0 ≤ iteratedDeriv k g u

/-- Definitional characterization of `IsAbsolutelyMonotone`. -/
theorem isAbsolutelyMonotone_def (g : ℝ → ℝ) :
    IsAbsolutelyMonotone g ↔ ∀ k : ℕ, ∀ u : ℝ, 0 ≤ u → 0 ≤ iteratedDeriv k g u :=
  Iff.rfl

/-- For any function $g : \mathbb{R} \to \mathbb{R}$ that is $C^\infty$ on $(-1/\lambda, \infty)$
with $\lambda > 0$, Mathlib's `AbsolutelyMonotoneOn g (Set.Ici 0)` is equivalent to
`IsAbsolutelyMonotone g`. -/
theorem absolutelyMonotoneOn_Ici_zero_iff_isAbsolutelyMonotone {g : ℝ → ℝ} {lam : ℝ}
    (hlam : 0 < lam) (hg : ContDiffOn ℝ ∞ g (Set.Ioi (-1 / lam))) :
    AbsolutelyMonotoneOn g (Set.Ici 0) ↔ IsAbsolutelyMonotone g := by
  have hsub : Set.Ici (0 : ℝ) ⊆ Set.Ioi (-1 / lam) := by
    intro u hu
    rw [Set.mem_Ici] at hu
    rw [Set.mem_Ioi]
    have hneg : -1 / lam < 0 := div_neg_of_neg_of_pos (by norm_num) hlam
    linarith
  have hderiv : ∀ k : ℕ, ∀ u ∈ Set.Ici (0 : ℝ),
      iteratedDerivWithin k g (Set.Ici 0) u = iteratedDeriv k g u := by
    intro k u hu
    have hu_ioi : u ∈ Set.Ioi (-1 / lam) := hsub hu
    have hcd : ContDiffAt ℝ k g u :=
      ((hg u hu_ioi).contDiffAt (isOpen_Ioi.mem_nhds hu_ioi)).of_le (by simp)
    exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0) hcd hu
  rw [AbsolutelyMonotoneOn.iff_iteratedDerivWithin_nonneg (uniqueDiffOn_Ici 0),
    isAbsolutelyMonotone_def]
  constructor
  · rintro ⟨_, hnonneg⟩ k u hu
    rw [← hderiv k u hu]
    exact hnonneg k u hu
  · intro hnonneg
    refine ⟨hg.mono hsub, fun k u hu ↦ ?_⟩
    rw [hderiv k u hu]
    exact hnonneg k u hu

/-- Nonnegativity of the descending Pochhammer evaluation $(m)_k \ge 0$ for all
$m, k \in \mathbb{N}$. -/
theorem descPochhammer_eval_natCast_nonneg (m k : ℕ) :
    0 ≤ (descPochhammer ℝ k).eval (m : ℝ) := by
  rw [descPochhammer_eval_eq_descFactorial]
  exact Nat.cast_nonneg _

/-- Whenever $\alpha \in \mathbb{R} \setminus \mathbb{N}$, there exists $k \in \mathbb{N}$ such that
the descending Pochhammer evaluation $(\alpha)_k$ is strictly negative. -/
theorem exists_descPochhammer_eval_neg {α : ℝ} (hα : ¬ ∃ m : ℕ, α = m) :
    ∃ k : ℕ, (descPochhammer ℝ k).eval α < 0 := by
  rcases lt_or_ge α 0 with hneg | hnonneg
  · refine ⟨1, ?_⟩
    simpa using hneg
  · set m : ℕ := ⌊α⌋₊
    have hm_le : (m : ℝ) ≤ α := Nat.floor_le hnonneg
    have hm_ne : α ≠ (m : ℝ) := fun h ↦ hα ⟨m, h⟩
    have hm_lt : (m : ℝ) < α := lt_of_le_of_ne hm_le hm_ne.symm
    have hlt_succ : α < (m : ℝ) + 1 := Nat.lt_floor_add_one α
    refine ⟨m + 2, ?_⟩
    rw [descPochhammer_succ_eval]
    have hpos : 0 < (descPochhammer ℝ (m + 1)).eval α := by
      refine descPochhammer_pos ?_
      push_cast
      linarith
    have hsub_neg : α - ((m + 1 : ℕ) : ℝ) < 0 := by
      push_cast
      linarith
    exact mul_neg_of_pos_of_neg hpos hsub_neg

/-! ### Classification of Absolute Monotonicity for $T_{n,\lambda}[e_\lambda]$ -/

/-- Necessary and sufficient condition for absolute monotonicity: for $\lambda > 0$ and
$n \in \mathbb{N}$, $T_{n,\lambda}[e_\lambda]$ is absolutely monotone on $[0, \infty)$ if and only
if $\frac{1}{\lambda} - n - 1 \in \mathbb{N}$. -/
theorem isAbsolutelyMonotone_degNormRemainder_iff (n : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    IsAbsolutelyMonotone (degNormRemainder n lam) ↔ ∃ m : ℕ, 1 / lam - n - 1 = m := by
  rw [isAbsolutelyMonotone_def]
  have hneg_inv : -1 / lam < 0 := div_neg_of_neg_of_pos (by norm_num) hlam
  constructor
  · intro hmono
    by_contra hnot
    obtain ⟨k, hk_neg⟩ := exists_descPochhammer_eval_neg hnot
    have h0 := hmono k 0 le_rfl
    rw [iteratedDeriv_degNormRemainder n k hlam hneg_inv] at h0
    have hint_pos :
        0 < ∫ v in (0 : ℝ)..1,
          v ^ k * (1 - v) ^ n * (1 + lam * 0 * v) ^ (1 / lam - n - 1 - k) :=
      integral_pow_mul_one_sub_pow_mul_rpow_pos hlam hneg_inv k n (1 / lam - n - 1 - k)
    have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hlamk_pos : 0 < lam ^ k := pow_pos hlam k
    have hprod_neg :
        (n + 1 : ℝ) * (descPochhammer ℝ k).eval (1 / lam - n - 1) * lam ^ k *
          ∫ v in (0 : ℝ)..1,
            v ^ k * (1 - v) ^ n * (1 + lam * 0 * v) ^ (1 / lam - n - 1 - k) < 0 :=
      mul_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hn_pos hk_neg) hlamk_pos)
        hint_pos
    linarith
  · rintro ⟨m, hm⟩ k u hu0
    have hu : -1 / lam < u := lt_of_lt_of_le hneg_inv hu0
    rw [iteratedDeriv_degNormRemainder n k hlam hu, hm]
    have hpoch : 0 ≤ (descPochhammer ℝ k).eval (m : ℝ) :=
      descPochhammer_eval_natCast_nonneg m k
    have hint_pos :
        0 < ∫ v in (0 : ℝ)..1,
          v ^ k * (1 - v) ^ n * (1 + lam * u * v) ^ ((m : ℝ) - k) :=
      integral_pow_mul_one_sub_pow_mul_rpow_pos hlam hu k n ((m : ℝ) - k)
    positivity

/-- Mathlib `AbsolutelyMonotoneOn` form of the absolute monotonicity classification for
$T_{n,\lambda}[e_\lambda]$ on $[0, \infty)$ when $\lambda > 0$. -/
theorem absolutelyMonotoneOn_degNormRemainder_iff (n : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    AbsolutelyMonotoneOn (degNormRemainder n lam) (Set.Ici 0) ↔
      ∃ m : ℕ, 1 / lam - n - 1 = m := by
  rw [absolutelyMonotoneOn_Ici_zero_iff_isAbsolutelyMonotone hlam
    (contDiffOn_degNormRemainder n hlam), isAbsolutelyMonotone_degNormRemainder_iff n hlam]

/-! ### Countability and Measure-Zero Failure Set -/

/-- The set of degeneracy parameters $\lambda > 0$ for which $T_{n,\lambda}[e_\lambda]$ is
absolutely monotone on $[0, \infty)$. -/
def absMonotoneParamSet (n : ℕ) : Set ℝ :=
  {lam : ℝ | 0 < lam ∧ AbsolutelyMonotoneOn (degNormRemainder n lam) (Set.Ici 0)}

/-- Definitional characterization of `absMonotoneParamSet`. -/
theorem absMonotoneParamSet_def (n : ℕ) :
    absMonotoneParamSet n =
      {lam : ℝ | 0 < lam ∧ AbsolutelyMonotoneOn (degNormRemainder n lam) (Set.Ici 0)} :=
  rfl

/-- Exact range representation
$\{\lambda > 0 \mid T_{n,\lambda}[e_\lambda]\text{ is absolutely monotone on }[0, \infty)\}
= \left\{\frac{1}{n + 1 + m} \;\middle|\; m \in \mathbb{N}\right\}$. -/
theorem absMonotoneParamSet_eq_range (n : ℕ) :
    absMonotoneParamSet n = Set.range (fun m : ℕ ↦ ((n + 1 + m : ℕ) : ℝ)⁻¹) := by
  ext lam
  rw [absMonotoneParamSet_def, Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨hlam, hmono⟩
    obtain ⟨m, hm⟩ := (absolutelyMonotoneOn_degNormRemainder_iff n hlam).mp hmono
    refine ⟨m, ?_⟩
    have hinv : lam⁻¹ = ((n + 1 + m : ℕ) : ℝ) := by
      rw [← one_div]
      push_cast
      linarith
    rw [← hinv, inv_inv]
  · rintro ⟨m, rfl⟩
    have hpos : (0 : ℝ) < ((n + 1 + m : ℕ) : ℝ) := by positivity
    have hlam : 0 < ((n + 1 + m : ℕ) : ℝ)⁻¹ := inv_pos.mpr hpos
    refine ⟨hlam, (absolutelyMonotoneOn_degNormRemainder_iff n hlam).mpr ⟨m, ?_⟩⟩
    rw [one_div, inv_inv]
    push_cast
    ring

/-- The set of parameters $\lambda > 0$ for which $T_{n,\lambda}[e_\lambda]$ is absolutely
monotone on $[0, \infty)$ is countable. -/
theorem countable_absMonotoneParamSet (n : ℕ) :
    (absMonotoneParamSet n).Countable := by
  rw [absMonotoneParamSet_eq_range]
  exact Set.countable_range _

/-- The set of parameters $\lambda > 0$ for which $T_{n,\lambda}[e_\lambda]$ is absolutely
monotone on $[0, \infty)$ is infinite. -/
theorem infinite_absMonotoneParamSet (n : ℕ) :
    (absMonotoneParamSet n).Infinite := by
  rw [absMonotoneParamSet_eq_range]
  refine Set.infinite_range_of_injective (StrictAnti.injective fun m₁ m₂ hm ↦ ?_)
  have hm_cast : ((n + 1 + m₁ : ℕ) : ℝ) < ((n + 1 + m₂ : ℕ) : ℝ) := by
    exact_mod_cast (by omega : n + 1 + m₁ < n + 1 + m₂)
  exact inv_strictAnti₀ (by positivity) hm_cast

/-- The set of parameters $\lambda > 0$ for which $T_{n,\lambda}[e_\lambda]$ is absolutely
monotone on $[0, \infty)$ has Lebesgue measure zero. -/
theorem volume_absMonotoneParamSet (n : ℕ) :
    MeasureTheory.volume (absMonotoneParamSet n) = 0 :=
  (countable_absMonotoneParamSet n).measure_zero MeasureTheory.volume

/-- For Lebesgue-almost every $\lambda \in (0, \infty)$, $T_{n,\lambda}[e_\lambda]$ fails
`AbsolutelyMonotoneOn` on $[0, \infty)$. -/
theorem ae_not_absolutelyMonotoneOn_degNormRemainder (n : ℕ) :
    ∀ᵐ lam ∂(MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))),
      ¬ AbsolutelyMonotoneOn (degNormRemainder n lam) (Set.Ici 0) := by
  rw [ae_restrict_iff' measurableSet_Ioi, ae_iff]
  have hset :
      {lam : ℝ |
        ¬ (lam ∈ Set.Ioi (0 : ℝ) →
          ¬ AbsolutelyMonotoneOn (degNormRemainder n lam) (Set.Ici 0))} =
        absMonotoneParamSet n := by
    ext lam
    simp [absMonotoneParamSet_def]
  rw [hset]
  exact volume_absMonotoneParamSet n

/-- For Lebesgue-almost every $\lambda \in (0, \infty)$, $T_{n,\lambda}[e_\lambda]$ fails
`IsAbsolutelyMonotone`. -/
theorem ae_not_isAbsolutelyMonotone_degNormRemainder (n : ℕ) :
    ∀ᵐ lam ∂(MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))),
      ¬ IsAbsolutelyMonotone (degNormRemainder n lam) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    ae_not_absolutelyMonotoneOn_degNormRemainder n] with lam hlam hnot
  exact (absolutelyMonotoneOn_Ici_zero_iff_isAbsolutelyMonotone hlam
    (contDiffOn_degNormRemainder n hlam)).not.mp hnot

/-! ### Non-Vacuity and Sharpness Witnesses -/

/-- Non-vacuity witness: at $n = 0$ and $\lambda = 1$ (so $\frac{1}{\lambda} - n - 1 = 0$),
$T_{0, 1}[e_1]$ is absolutely monotone on $[0, \infty)$. -/
theorem isAbsolutelyMonotone_degNormRemainder_zero_one :
    IsAbsolutelyMonotone (degNormRemainder 0 1) :=
  (isAbsolutelyMonotone_degNormRemainder_iff 0 zero_lt_one).mpr ⟨0, by norm_num⟩

/-- Sharpness witness: at $n = 0$ and $\lambda = 2$ (so $\frac{1}{\lambda} - n - 1 = -\frac{1}{2}
\notin \mathbb{N}$), $T_{0, 2}[e_2]$ is not absolutely monotone on $[0, \infty)$. -/
theorem not_isAbsolutelyMonotone_degNormRemainder_zero_two :
    ¬ IsAbsolutelyMonotone (degNormRemainder 0 2) := by
  intro h
  obtain ⟨m, hm⟩ :=
    (isAbsolutelyMonotone_degNormRemainder_iff 0 (by norm_num : (0 : ℝ) < 2)).mp h
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  simp only [Nat.cast_zero, sub_zero] at hm
  linarith

end Papers.arxiv_2607_01268
