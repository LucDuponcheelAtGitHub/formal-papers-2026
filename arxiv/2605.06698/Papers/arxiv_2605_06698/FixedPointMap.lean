module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alois Schiessl, "A fixed point iteration
   method for the arctangent with any odd order of convergence based on sine and cosine",
   arXiv:2605.06698 (v2), https://arxiv.org/abs/2605.06698v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Fixed-Point Operator for the Arctangent and Its First Derivative

Formalization of Sections 1, 2.1, and 2.2.1 of Alois Schiessl,
*"A fixed point iteration method for the arctangent with any odd order of convergence based on
sine and cosine"* (`arXiv:2605.06698v2`).

For a parameter $t \in \mathbb{R}$ and truncation order $P \in \mathbb{N}$, define the auxiliary
trigonometric quotient
$$f_t(x) = \frac{\sin(x) - t\cos(x)}{\cos(x) + t\sin(x)}$$
and the fixed-point iteration operator
$$T_{t,P}(x) = x - \sum_{k=1}^{P} \frac{(-1)^{k-1}}{2k-1}\, f_t(x)^{2k-1}.$$

## Main declarations

- `Papers.arxiv_2605_06698.innerRatio`: the auxiliary function $f_t(x)$.
- `Papers.arxiv_2605_06698.fixedPointMap`: the fixed-point operator $T_{t,P}(x)$.
- `Papers.arxiv_2605_06698.fixedPointSeq`: the Picard iteration sequence $x_{n+1} = T_{t,P}(x_n)$.
- `Papers.arxiv_2605_06698.innerRatio_eq_tan_sub_arctan`,
  `Papers.arxiv_2605_06698.arctan_innerRatio_eq_sub`: $f_t(x) = \tan(x - \arctan t)$ and
  $\arctan(f_t(x)) = x - \arctan t$ on $(\arctan t - \pi/2, \arctan t + \pi/2)$.
- `Papers.arxiv_2605_06698.innerRatio_neg_neg`, `Papers.arxiv_2605_06698.fixedPointMap_neg_neg`:
  odd symmetry $T_{-t,P}(-x) = -T_{t,P}(x)$.
- `Papers.arxiv_2605_06698.fixedPointMap_arctan`: fixed-point identity $T_{t,P}(\arctan t) =
  \arctan t$.
- `Papers.arxiv_2605_06698.deriv_innerRatio`: $f_t'(x) = 1 + f_t(x)^2$.
- `Papers.arxiv_2605_06698.deriv_fixedPointMap`: telescoping identity $T_{t,P}'(x) =
  (-1)^P f_t(x)^{2P}$.
- `Papers.arxiv_2605_06698.deriv_fixedPointMap_arctan`: vanishing first derivative
  $T_{t,P}'(\arctan t) = 0$ for $1 \le P$.

## Source correspondence

- Section 1 (`fixedpoint_arctan.tex`, lines 60–96 / 953–989): motivation $\arctan(f_t(x)) =
  x - \arctan t$, symmetry $\arctan(-t) = -\arctan t$, definitions of $T$,
  $x_{n+1} = T(x_n)$, and Theorem (a).
- Section 2 & 2.1 (`fixedpoint_arctan.tex`, lines 130–163 / 1021–1051): definition of $f(x)$ and
  proof that $f(\arctan t) = 0$ and $T(\arctan t) = \arctan t$.
- Section 2.2.1 (`fixedpoint_arctan.tex`, lines 166–286 / 1054–1171): proof that $f'(x) = 1 +
  f(x)^2$, telescoping sum cancellation $T'(x) = (-1)^P f(x)^{2P}$, and $T'(\arctan t) = 0$.

## Formalization Notes

None in this module (see `HigherDerivatives.lean` and `README.md#formalization-notes` for the
$k = 0$ index bound in
Theorem (b)).
-/

public section

namespace Papers.arxiv_2605_06698

open Finset Real

/-- Auxiliary trigonometric quotient
$$f_t(x) = \frac{\sin(x) - t\cos(x)}{\cos(x) + t\sin(x)}$$
used to express the fixed-point iteration operator for $\arctan(t)$. -/
noncomputable def innerRatio (t x : ℝ) : ℝ :=
  (Real.sin x - t * Real.cos x) / (Real.cos x + t * Real.sin x)

/-- Fixed-point iteration operator of order $2P + 1$ for $\arctan(t)$:
$$T_{t,P}(x) = x - \sum_{k=1}^{P} \frac{(-1)^{k-1}}{2k-1} f_t(x)^{2k-1}.$$ -/
noncomputable def fixedPointMap (t : ℝ) (P : ℕ) (x : ℝ) : ℝ :=
  x - ∑ k ∈ Finset.Icc 1 P, ((-1 : ℝ) ^ (k - 1) / (2 * k - 1 : ℝ)) * innerRatio t x ^ (2 * k - 1)

/-- Iteration sequence $x_0, x_1, x_2, \dots$ defined recursively by $x_{n+1} = T_{t,P}(x_n)$. -/
noncomputable def fixedPointSeq (t : ℝ) (P : ℕ) (x₀ : ℝ) (n : ℕ) : ℝ :=
  (fixedPointMap t P)^[n] x₀

lemma innerRatio_def (t x : ℝ) :
    innerRatio t x = (Real.sin x - t * Real.cos x) / (Real.cos x + t * Real.sin x) :=
  (rfl)

lemma fixedPointMap_def (t : ℝ) (P : ℕ) (x : ℝ) :
    fixedPointMap t P x =
      x - ∑ k ∈ Finset.Icc 1 P,
        ((-1 : ℝ) ^ (k - 1) / (2 * k - 1 : ℝ)) * innerRatio t x ^ (2 * k - 1) :=
  (rfl)

lemma fixedPointSeq_def (t : ℝ) (P : ℕ) (x₀ : ℝ) :
    fixedPointSeq t P x₀ = fun n ↦ (fixedPointMap t P)^[n] x₀ :=
  (rfl)

lemma fixedPointSeq_apply (t : ℝ) (P : ℕ) (x₀ : ℝ) (n : ℕ) :
    fixedPointSeq t P x₀ n = (fixedPointMap t P)^[n] x₀ :=
  (rfl)

@[simp, grind =]
lemma fixedPointSeq_zero (t : ℝ) (P : ℕ) (x₀ : ℝ) :
    fixedPointSeq t P x₀ 0 = x₀ :=
  (rfl)

@[simp, grind =]
lemma fixedPointSeq_succ (t : ℝ) (P : ℕ) (x₀ : ℝ) (n : ℕ) :
    fixedPointSeq t P x₀ (n + 1) = fixedPointMap t P (fixedPointSeq t P x₀ n) :=
  Function.iterate_succ_apply' (fixedPointMap t P) n x₀

/-- Odd symmetry of the auxiliary quotient: $f_{-t}(-x) = -f_t(x)$ for all $t, x \in \mathbb{R}$,
reflecting $\arctan(-t) = -\arctan(t)$. -/
lemma innerRatio_neg_neg (t x : ℝ) : innerRatio (-t) (-x) = -innerRatio t x := by
  rw [innerRatio_def, innerRatio_def, Real.sin_neg, Real.cos_neg]
  ring

/-- Odd symmetry of the fixed-point operator: $T_{-t,P}(-x) = -T_{t,P}(x)$ for all
$t, x \in \mathbb{R}$ and $P \in \mathbb{N}$. -/
lemma fixedPointMap_neg_neg (t : ℝ) (P : ℕ) (x : ℝ) :
    fixedPointMap (-t) P (-x) = -fixedPointMap t P x := by
  rw [fixedPointMap_def, fixedPointMap_def, innerRatio_neg_neg]
  have hsum :
      ∑ k ∈ Finset.Icc 1 P,
          ((-1 : ℝ) ^ (k - 1) / (2 * k - 1 : ℝ)) * (-innerRatio t x) ^ (2 * k - 1) =
        -(∑ k ∈ Finset.Icc 1 P,
          ((-1 : ℝ) ^ (k - 1) / (2 * k - 1 : ℝ)) * innerRatio t x ^ (2 * k - 1)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
    have hodd : Odd (2 * k - 1) := ⟨k - 1, by omega⟩
    rw [hodd.neg_pow]
    ring
  rw [hsum]
  ring

/-- Trigonometric addition identity for the numerator:
$\sin(x) - t\cos(x) = \sqrt{1 + t^2}\,\sin(x - \arctan t)$. -/
lemma numer_eq_sqrt_mul_sin_sub_arctan (t x : ℝ) :
    Real.sin x - t * Real.cos x = Real.sqrt (1 + t ^ 2) * Real.sin (x - Real.arctan t) := by
  rw [Real.sin_sub, Real.sin_arctan, Real.cos_arctan]
  have hne : Real.sqrt (1 + t ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  field_simp [hne]

/-- Trigonometric addition identity for the denominator:
$\cos(x) + t\sin(x) = \sqrt{1 + t^2}\,\cos(x - \arctan t)$. -/
lemma denom_eq_sqrt_mul_cos_sub_arctan (t x : ℝ) :
    Real.cos x + t * Real.sin x = Real.sqrt (1 + t ^ 2) * Real.cos (x - Real.arctan t) := by
  rw [Real.cos_sub, Real.sin_arctan, Real.cos_arctan]
  have hne : Real.sqrt (1 + t ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  field_simp [hne]

/-- The denominator $\cos(x) + t\sin(x)$ is strictly positive whenever
$x \in (\arctan t - \pi/2, \arctan t + \pi/2)$. -/
lemma denom_pos_of_mem_Ioo (t x : ℝ)
    (hx : x ∈ Set.Ioo (Real.arctan t - Real.pi / 2) (Real.arctan t + Real.pi / 2)) :
    0 < Real.cos x + t * Real.sin x := by
  rw [denom_eq_sqrt_mul_cos_sub_arctan]
  refine mul_pos (Real.sqrt_pos.2 (by positivity)) (Real.cos_pos_of_mem_Ioo ?_)
  constructor <;> linarith [hx.1, hx.2]

/-- For $t > 0$, the interval $[0, \pi/2]$ lies strictly inside
$(\arctan t - \pi/2, \arctan t + \pi/2)$. -/
lemma Icc_subset_Ioo_arctan {t : ℝ} (ht : 0 < t) :
    Set.Icc (0 : ℝ) (Real.pi / 2) ⊆
      Set.Ioo (Real.arctan t - Real.pi / 2) (Real.arctan t + Real.pi / 2) := by
  intro x hx
  have h1 : 0 < Real.arctan t := Real.arctan_pos.2 ht
  have h2 : Real.arctan t < Real.pi / 2 := Real.arctan_lt_pi_div_two t
  constructor <;> linarith [hx.1, hx.2]

/-- For $t > 0$ and all $x \in [0, \pi/2]$, the denominator $\cos(x) + t\sin(x)$ is strictly
positive, so $f_t$ is well-defined without singularities on $[0, \pi/2]$. -/
lemma denom_pos_of_mem_Icc {t x : ℝ} (ht : 0 < t) (hx : x ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) :
    0 < Real.cos x + t * Real.sin x :=
  denom_pos_of_mem_Ioo t x (Icc_subset_Ioo_arctan ht hx)

/-- For all $t, x \in \mathbb{R}$, the quotient $f_t(x)$ equals $\tan(x - \arctan t)$ (with
strictly positive denominator on $(\arctan t - \pi/2, \arctan t + \pi/2)$). -/
lemma innerRatio_eq_tan_sub_arctan (t x : ℝ) :
    innerRatio t x = Real.tan (x - Real.arctan t) := by
  rw [innerRatio_def, numer_eq_sqrt_mul_sin_sub_arctan, denom_eq_sqrt_mul_cos_sub_arctan,
    Real.tan_eq_sin_div_cos]
  have hne : Real.sqrt (1 + t ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  field_simp [hne]

/-- On $(\arctan t - \pi/2, \arctan t + \pi/2)$, inverting $f_t(x) = \tan(x - \arctan t)$ recovers
$\arctan(f_t(x)) = x - \arctan t$, motivating the truncated series defining $T_{t,P}(x)$. -/
lemma arctan_innerRatio_eq_sub {t x : ℝ}
    (hx : x ∈ Set.Ioo (Real.arctan t - Real.pi / 2) (Real.arctan t + Real.pi / 2)) :
    Real.arctan (innerRatio t x) = x - Real.arctan t := by
  rw [innerRatio_eq_tan_sub_arctan]
  exact Real.arctan_tan (by linarith [hx.1]) (by linarith [hx.2])

/-- Evaluation of $f_t$ at the fixed point $\arctan(t)$ via $\sin(\arctan t) = t/\sqrt{1+t^2}$
and $\cos(\arctan t) = 1/\sqrt{1+t^2}$: $f_t(\arctan t) = 0$. -/
@[simp, grind =]
theorem innerRatio_arctan (t : ℝ) : innerRatio t (Real.arctan t) = 0 := by
  rw [innerRatio_def, Real.sin_arctan, Real.cos_arctan]
  have hden_eq :
      1 / Real.sqrt (1 + t ^ 2) + t * (t / Real.sqrt (1 + t ^ 2)) =
        (1 + t ^ 2) / Real.sqrt (1 + t ^ 2) := by
    ring
  have hden : 1 / Real.sqrt (1 + t ^ 2) + t * (t / Real.sqrt (1 + t ^ 2)) ≠ 0 := by
    rw [hden_eq]
    exact ne_of_gt (by positivity)
  have hnum : t / Real.sqrt (1 + t ^ 2) - t * (1 / Real.sqrt (1 + t ^ 2)) = 0 := by ring
  rw [hnum, zero_div]

/-- **Theorem (a)**: For every $t > 0$ (indeed for all $t \in \mathbb{R}$) and $P \in \mathbb{N}$,
$\arctan(t)$ is a fixed point of $T_{t,P}$, i.e., $T_{t,P}(\arctan t) = \arctan t$. -/
@[simp, grind =]
theorem fixedPointMap_arctan (t : ℝ) (P : ℕ) :
    fixedPointMap t P (Real.arctan t) = Real.arctan t := by
  rw [fixedPointMap_def, innerRatio_arctan]
  have hsum :
      ∑ k ∈ Finset.Icc 1 P,
        ((-1 : ℝ) ^ (k - 1) / (2 * k - 1 : ℝ)) * (0 : ℝ) ^ (2 * k - 1) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
    have hexp : 2 * k - 1 ≠ 0 := by omega
    simp [zero_pow hexp]
  rw [hsum, sub_zero]

/-- Derivative of $f_t$ at any point $x$ where $\cos(x) + t\sin(x) \ne 0$:
$$f_t'(x) = 1 + f_t(x)^2.$$ -/
theorem hasDerivAt_innerRatio {t x : ℝ} (hden : Real.cos x + t * Real.sin x ≠ 0) :
    HasDerivAt (innerRatio t) (1 + innerRatio t x ^ 2) x := by
  have hnum : HasDerivAt (fun y ↦ Real.sin y - t * Real.cos y)
      (Real.cos x - t * (-Real.sin x)) x :=
    (Real.hasDerivAt_sin x).sub ((Real.hasDerivAt_cos x).const_mul t)
  have hden' : HasDerivAt (fun y ↦ Real.cos y + t * Real.sin y)
      (-Real.sin x + t * Real.cos x) x :=
    (Real.hasDerivAt_cos x).add ((Real.hasDerivAt_sin x).const_mul t)
  have hquot : HasDerivAt (innerRatio t)
      (((Real.cos x - t * (-Real.sin x)) * (Real.cos x + t * Real.sin x) -
        (Real.sin x - t * Real.cos x) * (-Real.sin x + t * Real.cos x)) /
        (Real.cos x + t * Real.sin x) ^ 2) x :=
    hnum.div hden' hden
  refine hquot.congr_deriv ?_
  rw [innerRatio_def]
  field_simp [hden]
  have hsc : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
  nlinarith [sq_nonneg t]

/-- Pointwise derivative value `deriv (innerRatio t) x = 1 + innerRatio t x ^ 2`
whenever $\cos(x) + t\sin(x) \ne 0$. -/
theorem deriv_innerRatio {t x : ℝ} (hden : Real.cos x + t * Real.sin x ≠ 0) :
    deriv (innerRatio t) x = 1 + innerRatio t x ^ 2 :=
  (hasDerivAt_innerRatio hden).deriv

/-- Algebraic telescoping identity from Section 2.2.1:
$$1 + \sum_{k=1}^{P} (-1)^k u^{2k-2}(1 + u^2) = (-1)^P u^{2P}$$
for every $u \in \mathbb{R}$ and $P \ge 1$. -/
lemma telescoping_deriv_sum (u : ℝ) {P : ℕ} (hP : 1 ≤ P) :
    1 + ∑ k ∈ Finset.Icc 1 P, (-1 : ℝ) ^ k * u ^ (2 * k - 2) * (1 + u ^ 2) =
      (-1 : ℝ) ^ P * u ^ (2 * P) := by
  have hsplit_prod :
      ∑ k ∈ Finset.Icc 1 P, (-1 : ℝ) ^ k * u ^ (2 * k - 2) * (1 + u ^ 2) =
        (∑ k ∈ Finset.Icc 1 P, (-1 : ℝ) ^ k * u ^ (2 * k - 2)) +
          (∑ k ∈ Finset.Icc 1 P, (-1 : ℝ) ^ k * u ^ (2 * k)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
    have hexp : 2 * k - 2 + 2 = 2 * k := by omega
    calc
      (-1 : ℝ) ^ k * u ^ (2 * k - 2) * (1 + u ^ 2)
        = (-1 : ℝ) ^ k * u ^ (2 * k - 2) + (-1 : ℝ) ^ k * (u ^ (2 * k - 2) * u ^ 2) := by ring
      _ = (-1 : ℝ) ^ k * u ^ (2 * k - 2) + (-1 : ℝ) ^ k * u ^ (2 * k - 2 + 2) := by
        rw [← pow_add]
      _ = (-1 : ℝ) ^ k * u ^ (2 * k - 2) + (-1 : ℝ) ^ k * u ^ (2 * k) := by rw [hexp]
  -- Split s₁ = 1 + ∑_{k=1}^P (-1)^k u^{2k-2} at k = 1 and shift index
  have hs1 :
      1 + ∑ k ∈ Finset.Icc 1 P, (-1 : ℝ) ^ k * u ^ (2 * k - 2) =
        -(∑ k ∈ Finset.Icc 1 (P - 1), (-1 : ℝ) ^ k * u ^ (2 * k)) := by
    have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 P := Finset.mem_Icc.2 ⟨le_rfl, hP⟩
    have herase : (Finset.Icc 1 P).erase 1 = Finset.Icc 2 P := by
      ext k
      simp only [Finset.mem_erase, Finset.mem_Icc]
      omega
    rw [← Finset.add_sum_erase _ _ h1_mem, herase]
    have hfirst : (-1 : ℝ) ^ 1 * u ^ (2 * 1 - 2) = -1 := by norm_num
    rw [hfirst, ← add_assoc, add_neg_cancel, zero_add]
    have hshift :
        ∑ k ∈ Finset.Icc 2 P, (-1 : ℝ) ^ k * u ^ (2 * k - 2) =
          ∑ k ∈ Finset.Icc 1 (P - 1), (-1 : ℝ) ^ (k + 1) * u ^ (2 * k) := by
      refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_Icc] at hk ⊢
        omega
      · intro k₁ hk₁ k₂ hk₂ h
        simp only [Finset.mem_Icc] at hk₁ hk₂
        omega
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        refine ⟨j + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        have hk2 : 2 ≤ k := (Finset.mem_Icc.1 hk).1
        have hk_eq : k - 1 + 1 = k := by omega
        have hexp_eq : 2 * (k - 1) = 2 * k - 2 := by omega
        rw [hk_eq, hexp_eq]
    rw [hshift, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pow_succ]
    ring
  -- Split s₂ = ∑_{k=1}^P (-1)^k u^{2k} at k = P
  have hs2 :
      ∑ k ∈ Finset.Icc 1 P, (-1 : ℝ) ^ k * u ^ (2 * k) =
        (∑ k ∈ Finset.Icc 1 (P - 1), (-1 : ℝ) ^ k * u ^ (2 * k)) +
          (-1 : ℝ) ^ P * u ^ (2 * P) := by
    have hP_mem : P ∈ Finset.Icc 1 P := Finset.mem_Icc.2 ⟨hP, le_rfl⟩
    have herase : (Finset.Icc 1 P).erase P = Finset.Icc 1 (P - 1) := by
      ext k
      simp only [Finset.mem_erase, Finset.mem_Icc]
      omega
    rw [← Finset.add_sum_erase _ _ hP_mem, herase, add_comm]
  rw [hsplit_prod, ← add_assoc, hs1, hs2]
  ring

/-- Derivative of the fixed-point map $T_{t,P}$ at any point $x$ where $\cos(x) + t\sin(x) \ne 0$:
$$T_{t,P}'(x) = (-1)^P f_t(x)^{2P}.$$ -/
theorem hasDerivAt_fixedPointMap {t x : ℝ} (hden : Real.cos x + t * Real.sin x ≠ 0)
    {P : ℕ} (hP : 1 ≤ P) :
    HasDerivAt (fixedPointMap t P) ((-1 : ℝ) ^ P * innerRatio t x ^ (2 * P)) x := by
  have hf : HasDerivAt (innerRatio t) (1 + innerRatio t x ^ 2) x :=
    hasDerivAt_innerRatio hden
  have hterm : ∀ k ∈ Finset.Icc 1 P,
      HasDerivAt
        (fun y ↦ ((-1 : ℝ) ^ (k - 1) / (2 * k - 1 : ℝ)) * innerRatio t y ^ (2 * k - 1))
        ((-1 : ℝ) ^ (k - 1) * innerRatio t x ^ (2 * k - 2) * (1 + innerRatio t x ^ 2)) x := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
    have hpow : HasDerivAt (fun y ↦ innerRatio t y ^ (2 * k - 1))
        (((2 * k - 1 : ℕ) : ℝ) * innerRatio t x ^ (2 * k - 1 - 1) *
          (1 + innerRatio t x ^ 2)) x := by
      simpa [Pi.pow_def] using hf.pow (2 * k - 1)
    have hmul := hpow.const_mul ((-1 : ℝ) ^ (k - 1) / (2 * k - 1 : ℝ))
    refine hmul.congr_deriv ?_
    have hne : (2 * (k : ℝ) - 1) ≠ 0 := by
      have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.2 hk1
      linarith
    have hcast : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    have hexp : 2 * k - 1 - 1 = 2 * k - 2 := by omega
    rw [hcast, hexp]
    field_simp [hne]
  have hsum : HasDerivAt
      (fun y ↦ ∑ k ∈ Finset.Icc 1 P,
        ((-1 : ℝ) ^ (k - 1) / (2 * k - 1 : ℝ)) * innerRatio t y ^ (2 * k - 1))
      (∑ k ∈ Finset.Icc 1 P,
        (-1 : ℝ) ^ (k - 1) * innerRatio t x ^ (2 * k - 2) * (1 + innerRatio t x ^ 2)) x :=
    HasDerivAt.fun_sum hterm
  have hfull : HasDerivAt (fixedPointMap t P)
      (1 - ∑ k ∈ Finset.Icc 1 P,
        (-1 : ℝ) ^ (k - 1) * innerRatio t x ^ (2 * k - 2) * (1 + innerRatio t x ^ 2)) x := by
    change HasDerivAt (fun y ↦ y - ∑ k ∈ Finset.Icc 1 P,
      ((-1 : ℝ) ^ (k - 1) / (2 * k - 1 : ℝ)) * innerRatio t y ^ (2 * k - 1)) _ x
    exact (hasDerivAt_id x).fun_sub hsum
  refine hfull.congr_deriv ?_
  have hneg :
      1 - ∑ k ∈ Finset.Icc 1 P,
        (-1 : ℝ) ^ (k - 1) * innerRatio t x ^ (2 * k - 2) * (1 + innerRatio t x ^ 2) =
      1 + ∑ k ∈ Finset.Icc 1 P,
        (-1 : ℝ) ^ k * innerRatio t x ^ (2 * k - 2) * (1 + innerRatio t x ^ 2) := by
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
    have hpow : (-1 : ℝ) ^ k = -((-1 : ℝ) ^ (k - 1)) := by
      calc
        (-1 : ℝ) ^ k = (-1 : ℝ) ^ (k - 1 + 1) := by congr 1; omega
        _ = (-1 : ℝ) ^ (k - 1) * (-1) := pow_succ (-1 : ℝ) (k - 1)
        _ = -((-1 : ℝ) ^ (k - 1)) := by ring
    rw [hpow]
    ring
  rw [hneg, telescoping_deriv_sum (innerRatio t x) hP]

/-- Pointwise derivative `deriv (fixedPointMap t P) x = (-1)^P * innerRatio t x ^ (2 * P)`
whenever $\cos(x) + t\sin(x) \ne 0$ and $1 \le P$. -/
theorem deriv_fixedPointMap {t x : ℝ} (hden : Real.cos x + t * Real.sin x ≠ 0)
    {P : ℕ} (hP : 1 ≤ P) :
    deriv (fixedPointMap t P) x = (-1 : ℝ) ^ P * innerRatio t x ^ (2 * P) :=
  (hasDerivAt_fixedPointMap hden hP).deriv

/-- First derivative at the fixed point $\arctan(t)$:
$$T_{t,P}'(\arctan t) = 0$$
for all $t \in \mathbb{R}$ and $1 \le P$. -/
@[simp, grind =]
theorem deriv_fixedPointMap_arctan (t : ℝ) {P : ℕ} (hP : 1 ≤ P) :
    deriv (fixedPointMap t P) (Real.arctan t) = 0 := by
  have hden : Real.cos (Real.arctan t) + t * Real.sin (Real.arctan t) ≠ 0 := by
    have hpos := denom_pos_of_mem_Ioo t (Real.arctan t)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    exact hpos.ne'
  rw [deriv_fixedPointMap hden hP, innerRatio_arctan, zero_pow (by omega), mul_zero]

end Papers.arxiv_2605_06698
