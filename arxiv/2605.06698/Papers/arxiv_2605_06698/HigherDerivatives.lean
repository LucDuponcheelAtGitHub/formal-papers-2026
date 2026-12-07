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

public import Papers.arxiv_2605_06698.FixedPointMap
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Higher Derivatives of the Fixed-Point Operator at $\arctan(t)$

Formalization of Section 1 Theorem (b) and Section 2.2.2 of Alois Schiessl,
*"A fixed point iteration method for the arctangent with any odd order of convergence based on
sine and cosine"* (`arXiv:2605.06698v2`).

Using $T_{t,P}'(x) = (-1)^P f_t(x)^{2P}$ for $P \ge 1$ (`deriv_fixedPointMap`) and the local
factorization $f_t(x) = (x - \arctan t)\,g_t(x)$ via the divided difference
$g_t = \mathrm{dslope}(f_t, \arctan t)$ (which satisfies $g_t(\arctan t) = f_t'(\arctan t) = 1$
and is real-analytic at $\arctan t$), Leibniz's rule yields:
- $T_{t,P}^{(k)}(\arctan t) = 0$ for all $1 \le k \le 2P$,
- $T_{t,P}^{(2P+1)}(\arctan t) = (-1)^P (2P)!$.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2605_06698.analyticAt_innerRatio`: real analyticity of $f_t$ wherever
  $\cos x + t \sin x \ne 0$.
- `Papers.arxiv_2605_06698.contDiffOn_innerRatio_Ioo`,
  `Papers.arxiv_2605_06698.contDiffOn_innerRatio_Icc`: $C^\infty$ regularity of $f_t$ on
  $(\arctan t - \pi/2, \arctan t + \pi/2)$ and on $[0, \pi/2]$ for $t > 0$.
- `Papers.arxiv_2605_06698.analyticAt_fixedPointMap`,
  `Papers.arxiv_2605_06698.contDiffOn_fixedPointMap_Ioo`,
  `Papers.arxiv_2605_06698.contDiffOn_fixedPointMap_Icc`: real analyticity and $C^\infty$
  regularity of $T_{t,P}$.
- `Papers.arxiv_2605_06698.contDiffAt_iteratedDeriv_fixedPointMap`: $C^\infty$ regularity of
  every iterated derivative $T_{t,P}^{(m)}$.
- `Papers.arxiv_2605_06698.iteratedDeriv_succ_fixedPointMap_of_mem_Ioo`: reduction
  $T_{t,P}^{(k+1)}(x) = (-1)^P (f_t^{2P})^{(k)}(x)$ for $P \ge 1$.
- `Papers.arxiv_2605_06698.iteratedDeriv_pow_innerRatio_lt`,
  `Papers.arxiv_2605_06698.iteratedDeriv_pow_innerRatio_eq`: Leibniz-rule evaluation of
  $(f_t^{2P})^{(m)}(\arctan t)$ for $m < 2P$ and $m = 2P$.
- `Papers.arxiv_2605_06698.iteratedDeriv_fixedPointMap_arctan_zero`: Theorem (b), vanishing of
  $T_{t,P}^{(k)}(\arctan t)$ for $1 \le k \le 2P$.
- `Papers.arxiv_2605_06698.iteratedDeriv_fixedPointMap_arctan_succ`: Theorem (b), nonvanishing
  $(2P + 1)$-st derivative $T_{t,P}^{(2P+1)}(\arctan t) = (-1)^P (2P)!$.
- `Papers.arxiv_2605_06698.iteratedDeriv_zero_fixedPointMap_arctan_ne_zero`,
  `Papers.arxiv_2605_06698.iteratedDeriv_zero_fixedPointMap_one_arctan`: counterexamples at
  $k = 0$ for $t > 0$ (and $t = 1, P = 1$).

## Source correspondence

- Section 1, Theorem (b) (`fixedpoint_arctan.tex`, lines 97–110 / 990–1003): formula for
  $T^{(k)}(\arctan t)$.
- Section 2.2.2 (`fixedpoint_arctan.tex`, lines 287–422 / 1172–1307): reduction via $T'(x) =
  (-1)^P f(x)^{2P}$, Taylor/divided-difference factorization of $f(x)$ around $\arctan t$,
  and Leibniz-rule computation of $(f^{2P})^{(2P)}(\arctan t)$.

## Formalization Notes

In Section 1, Theorem (b) (`fixedpoint_arctan.tex`, lines 102 and 995), the vanishing range is
printed as $0 \le k \le 2P$, whereas Section 2.2.2 (`fixedpoint_arctan.tex`, lines 292 and 1177)
correctly states $1 \le k \le 2P$. For $k = 0$ and any $t \in \mathbb{R}^+$, Theorem (a) gives
$T^{(0)}(\arctan t) = T(\arctan t) = \arctan t > 0$
(`iteratedDeriv_zero_fixedPointMap_arctan_ne_zero`, with concrete instance
$T^{(0)}(\arctan 1) = \pi / 4 \ne 0$ in `iteratedDeriv_zero_fixedPointMap_one_arctan`).

## Formalization notes

- Following standard German mathematical convention, the parameter $P \in \mathbb{N}$ in Theorem
  (b) (`fixedpoint_arctan.tex`, lines 87 and 979) denotes a positive integer $P \ge 1$, made
  explicit via `(hP : 1 ≤ P)`.
- Section 2.2.2 (`fixedpoint_arctan.tex`, lines 311–369 / 1195–1254) differentiates the Lagrange
  Taylor remainder factor $(1 + \frac{f''(\xi)}{2}(x - \arctan t))^{2P}$ without proving
  regularity of $\xi = \xi(x)$; here the same $(x - \arctan t)^{2P}$ factorization and
  Leibniz-rule argument are made rigorous via the real-analytic divided difference
  `dslope (innerRatio t) (Real.arctan t)`.
-/

public section

namespace Papers.arxiv_2605_06698

open Finset Real

/-! ### Analyticity and $C^\infty$ smoothness of $f_t$ and $T_{t,P}$ -/

/-- The auxiliary quotient $f_t(x) = (\sin x - t\cos x)/(\cos x + t\sin x)$ is real-analytic
at every point $x$ where $\cos x + t\sin x \ne 0$. -/
theorem analyticAt_innerRatio {t x : ℝ} (hden : Real.cos x + t * Real.sin x ≠ 0) :
    AnalyticAt ℝ (innerRatio t) x := by
  have hfn : innerRatio t =
      fun y ↦ (Real.sin y - t * Real.cos y) / (Real.cos y + t * Real.sin y) :=
    funext (innerRatio_def t)
  rw [hfn]
  have hnum : AnalyticAt ℝ (fun y ↦ Real.sin y - t * Real.cos y) x :=
    Real.analyticAt_sin.sub (analyticAt_const.mul Real.analyticAt_cos)
  have hden' : AnalyticAt ℝ (fun y ↦ Real.cos y + t * Real.sin y) x :=
    Real.analyticAt_cos.add (analyticAt_const.mul Real.analyticAt_sin)
  exact hnum.div hden' hden

/-- Pointwise $C^n$ smoothness of $f_t$ at every point $x$ where $\cos x + t\sin x \ne 0$. -/
theorem contDiffAt_innerRatio {t x : ℝ} (hden : Real.cos x + t * Real.sin x ≠ 0)
    {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (innerRatio t) x :=
  (analyticAt_innerRatio hden).contDiffAt

/-- $C^n$ smoothness of $f_t$ on the open interval $(\arctan t - \pi/2, \arctan t + \pi/2)$. -/
theorem contDiffOn_innerRatio_Ioo (t : ℝ) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (innerRatio t)
      (Set.Ioo (Real.arctan t - Real.pi / 2) (Real.arctan t + Real.pi / 2)) :=
  fun x hx ↦ (contDiffAt_innerRatio (denom_pos_of_mem_Ioo t x hx).ne').contDiffWithinAt

/-- $C^n$ smoothness of $f_t$ on $[0, \pi/2]$ for every $t > 0$. -/
theorem contDiffOn_innerRatio_Icc {t : ℝ} (ht : 0 < t) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (innerRatio t) (Set.Icc (0 : ℝ) (Real.pi / 2)) :=
  (contDiffOn_innerRatio_Ioo t).mono (Icc_subset_Ioo_arctan ht)

/-- The fixed-point map $T_{t,P}$ is real-analytic at every point $x$ where
$\cos x + t\sin x \ne 0$. -/
theorem analyticAt_fixedPointMap {t x : ℝ} (hden : Real.cos x + t * Real.sin x ≠ 0) (P : ℕ) :
    AnalyticAt ℝ (fixedPointMap t P) x := by
  have hfn : fixedPointMap t P =
      fun y ↦ y - ∑ k ∈ Finset.Icc 1 P,
        ((-1 : ℝ) ^ (k - 1) / (2 * k - 1 : ℝ)) * innerRatio t y ^ (2 * k - 1) :=
    funext (fixedPointMap_def t P)
  rw [hfn]
  have hf : AnalyticAt ℝ (innerRatio t) x := analyticAt_innerRatio hden
  have hsum :
      AnalyticAt ℝ
        (∑ k ∈ Finset.Icc 1 P,
          fun y ↦ ((-1 : ℝ) ^ (k - 1) / (2 * k - 1 : ℝ)) * innerRatio t y ^ (2 * k - 1)) x :=
    Finset.analyticAt_sum (Finset.Icc 1 P) fun k _ ↦
      analyticAt_const.mul (hf.pow (2 * k - 1))
  convert analyticAt_id.sub hsum using 1
  ext y
  simp [Finset.sum_apply]

/-- Pointwise $C^n$ smoothness of the fixed-point map $T_{t,P}$ at every point $x$ where
$\cos x + t\sin x \ne 0$. -/
theorem contDiffAt_fixedPointMap {t x : ℝ} (hden : Real.cos x + t * Real.sin x ≠ 0) (P : ℕ)
    {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (fixedPointMap t P) x :=
  (analyticAt_fixedPointMap hden P).contDiffAt

/-- $C^n$ smoothness of $T_{t,P}$ on $(\arctan t - \pi/2, \arctan t + \pi/2)$. -/
theorem contDiffOn_fixedPointMap_Ioo (t : ℝ) (P : ℕ) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (fixedPointMap t P)
      (Set.Ioo (Real.arctan t - Real.pi / 2) (Real.arctan t + Real.pi / 2)) :=
  fun x hx ↦ (contDiffAt_fixedPointMap (denom_pos_of_mem_Ioo t x hx).ne' P).contDiffWithinAt

/-- $C^n$ smoothness of $T_{t,P}$ on $[0, \pi/2]$ for every $t > 0$. -/
theorem contDiffOn_fixedPointMap_Icc {t : ℝ} (ht : 0 < t) (P : ℕ) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (fixedPointMap t P) (Set.Icc (0 : ℝ) (Real.pi / 2)) :=
  (contDiffOn_fixedPointMap_Ioo t P).mono (Icc_subset_Ioo_arctan ht)

/-- Every iterated derivative $T_{t,P}^{(m)}$ is real-analytic at any point $x$ where
$\cos x + t\sin x \ne 0$. -/
theorem analyticAt_iteratedDeriv_fixedPointMap {t x : ℝ}
    (hden : Real.cos x + t * Real.sin x ≠ 0) (P m : ℕ) :
    AnalyticAt ℝ (iteratedDeriv m (fixedPointMap t P)) x := by
  induction m with
  | zero =>
    rw [iteratedDeriv_zero]
    exact analyticAt_fixedPointMap hden P
  | succ m ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv

/-- Pointwise $C^n$ smoothness of every iterated derivative $T_{t,P}^{(m)}$ at any point $x$
where $\cos x + t\sin x \ne 0$. -/
theorem contDiffAt_iteratedDeriv_fixedPointMap {t x : ℝ}
    (hden : Real.cos x + t * Real.sin x ≠ 0) (P m : ℕ) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (iteratedDeriv m (fixedPointMap t P)) x :=
  (analyticAt_iteratedDeriv_fixedPointMap hden P m).contDiffAt

/-! ### Reduction of higher derivatives of $T_{t,P}$ to $f_t^{2P}$ -/

/-- For $x \in (\arctan t - \pi/2, \arctan t + \pi/2)$ and $P \ge 1$, the $(k+1)$-st derivative
of $T_{t,P}$ reduces to the $k$-th derivative of $(-1)^P f_t^{2P}$:
$$T_{t,P}^{(k+1)}(x) = (-1)^P \bigl(f_t^{2P}\bigr)^{(k)}(x).$$ -/
theorem iteratedDeriv_succ_fixedPointMap_of_mem_Ioo {t x : ℝ}
    (hx : x ∈ Set.Ioo (Real.arctan t - Real.pi / 2) (Real.arctan t + Real.pi / 2))
    {P : ℕ} (hP : 1 ≤ P) (k : ℕ) :
    iteratedDeriv (k + 1) (fixedPointMap t P) x =
      (-1 : ℝ) ^ P * iteratedDeriv k (fun y ↦ innerRatio t y ^ (2 * P)) x := by
  have hev :
      deriv (fixedPointMap t P) =ᶠ[nhds x]
        fun y ↦ (-1 : ℝ) ^ P * innerRatio t y ^ (2 * P) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact deriv_fixedPointMap (denom_pos_of_mem_Ioo t y hy).ne' hP
  rw [iteratedDeriv_succ', hev.iteratedDeriv_eq, iteratedDeriv_const_mul_field]

/-- Reduction at the fixed point $\arctan(t)$ for $P \ge 1$:
$$T_{t,P}^{(k+1)}(\arctan t) = (-1)^P \bigl(f_t^{2P}\bigr)^{(k)}(\arctan t).$$ -/
theorem iteratedDeriv_succ_fixedPointMap_arctan (t : ℝ) {P : ℕ} (hP : 1 ≤ P) (k : ℕ) :
    iteratedDeriv (k + 1) (fixedPointMap t P) (Real.arctan t) =
      (-1 : ℝ) ^ P * iteratedDeriv k (fun y ↦ innerRatio t y ^ (2 * P)) (Real.arctan t) :=
  iteratedDeriv_succ_fixedPointMap_of_mem_Ioo
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hP k

/-! ### Factorization via divided difference and Leibniz's rule -/

private lemma denom_arctan_ne_zero (t : ℝ) :
    Real.cos (Real.arctan t) + t * Real.sin (Real.arctan t) ≠ 0 :=
  (denom_pos_of_mem_Ioo t (Real.arctan t)
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).ne'

/-- Factorization of $f_t(x)$ around the simple root $\arctan(t)$ using the divided difference
$g_t = \mathrm{dslope}(f_t, \arctan t)$:
$$f_t(x) = (x - \arctan t)\, g_t(x).$$ -/
lemma innerRatio_eq_sub_mul_dslope (t x : ℝ) :
    innerRatio t x = (x - Real.arctan t) * dslope (innerRatio t) (Real.arctan t) x := by
  simpa [smul_eq_mul] using (sub_smul_dslope_of_zero (innerRatio_arctan t) x).symm

/-- First derivative of $f_t$ at $\arctan(t)$:
$f_t'(\arctan t) = 1 + f_t(\arctan t)^2 = 1$. -/
@[simp, grind =]
lemma deriv_innerRatio_arctan (t : ℝ) :
    deriv (innerRatio t) (Real.arctan t) = 1 := by
  rw [deriv_innerRatio (denom_arctan_ne_zero t), innerRatio_arctan]
  ring

/-- Value of the divided difference $g_t = \mathrm{dslope}(f_t, \arctan t)$ at $\arctan(t)$:
$g_t(\arctan t) = f_t'(\arctan t) = 1$. -/
lemma dslope_innerRatio_arctan (t : ℝ) :
    dslope (innerRatio t) (Real.arctan t) (Real.arctan t) = 1 := by
  rw [dslope_same, deriv_innerRatio_arctan]

/-- The divided difference $g_t = \mathrm{dslope}(f_t, \arctan t)$ is real-analytic at
$\arctan(t)$. -/
lemma analyticAt_dslope_innerRatio_arctan (t : ℝ) :
    AnalyticAt ℝ (dslope (innerRatio t) (Real.arctan t)) (Real.arctan t) :=
  (analyticAt_innerRatio (denom_arctan_ne_zero t)).dslope (Real.arctan t)

/-- The divided difference $g_t = \mathrm{dslope}(f_t, \arctan t)$ is $C^n$ at $\arctan(t)$
for every $n$. -/
lemma contDiffAt_dslope_innerRatio_arctan (t : ℝ) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (dslope (innerRatio t) (Real.arctan t)) (Real.arctan t) :=
  (analyticAt_dslope_innerRatio_arctan t).contDiffAt

/-- Power factorization corresponding to Section 2.2.2:
$$f_t(x)^{2P} = (x - \arctan t)^{2P}\, g_t(x)^{2P}.$$ -/
lemma innerRatio_pow_eq_sub_pow_mul_dslope_pow (t : ℝ) (P : ℕ) (x : ℝ) :
    innerRatio t x ^ (2 * P) =
      (x - Real.arctan t) ^ (2 * P) * dslope (innerRatio t) (Real.arctan t) x ^ (2 * P) := by
  rw [innerRatio_eq_sub_mul_dslope t x, mul_pow]

/-- Iterated derivative of $y \mapsto (y - a)^N$:
$$\frac{d^k}{dx^k}(x - a)^N = N^{\underline{k}} (x - a)^{N - k}.$$ -/
private lemma iteratedDeriv_sub_pow (a : ℝ) (N k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun y ↦ (y - a) ^ N) x =
      (N.descFactorial k : ℝ) * (x - a) ^ (N - k) := by
  have hcomp :
      iteratedDeriv k (fun y ↦ (y - a) ^ N) x =
        iteratedDeriv k (fun y : ℝ ↦ y ^ N) (x - a) :=
    congrFun (iteratedDeriv_comp_sub_const (n := k) (f := fun y : ℝ ↦ y ^ N) a) x
  rw [hcomp, iteratedDeriv_pow]

private lemma iteratedDeriv_sub_pow_self_of_lt (a : ℝ) {N k : ℕ} (hk : k < N) :
    iteratedDeriv k (fun y ↦ (y - a) ^ N) a = 0 := by
  rw [iteratedDeriv_sub_pow, sub_self, zero_pow (by omega), mul_zero]

private lemma iteratedDeriv_sub_pow_self_eq (a : ℝ) (N : ℕ) :
    iteratedDeriv N (fun y ↦ (y - a) ^ N) a = (N.factorial : ℝ) := by
  rw [iteratedDeriv_sub_pow, Nat.descFactorial_self, sub_self, Nat.sub_self, pow_zero, mul_one]

/-- By Leibniz's rule, all derivatives of order $m < N$ of $(y - a)^N v(y)$ vanish at $y = a$. -/
private lemma iteratedDeriv_sub_pow_mul_self_of_lt {v : ℝ → ℝ} {a : ℝ} {N m : ℕ}
    (hm : m < N) (hv : ContDiffAt ℝ m v a) :
    iteratedDeriv m (fun y ↦ (y - a) ^ N * v y) a = 0 := by
  have hu : ContDiffAt ℝ m (fun y ↦ (y - a) ^ N) a :=
    (contDiffAt_id.sub contDiffAt_const).pow N
  have hmul : (fun y ↦ (y - a) ^ N * v y) = (fun y ↦ (y - a) ^ N) * v := rfl
  rw [hmul, iteratedDeriv_mul hu hv]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have him : i ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [iteratedDeriv_sub_pow_self_of_lt a (lt_of_le_of_lt him hm), mul_zero, zero_mul]

/-- By Leibniz's rule, the $N$-th derivative of $(y - a)^N v(y)$ at $y = a$ equals $N!\,v(a)$. -/
private lemma iteratedDeriv_sub_pow_mul_self_eq {v : ℝ → ℝ} {a : ℝ} (N : ℕ)
    (hv : ContDiffAt ℝ N v a) :
    iteratedDeriv N (fun y ↦ (y - a) ^ N * v y) a = (N.factorial : ℝ) * v a := by
  have hu : ContDiffAt ℝ N (fun y ↦ (y - a) ^ N) a :=
    (contDiffAt_id.sub contDiffAt_const).pow N
  have hmul : (fun y ↦ (y - a) ^ N * v y) = (fun y ↦ (y - a) ^ N) * v := rfl
  rw [hmul, iteratedDeriv_mul hu hv]
  rw [Finset.sum_eq_single N]
  · rw [Nat.choose_self, Nat.cast_one, one_mul, iteratedDeriv_sub_pow_self_eq, Nat.sub_self,
      iteratedDeriv_zero]
  · intro i hi hne
    have him : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hilt : i < N := lt_of_le_of_ne him hne
    rw [iteratedDeriv_sub_pow_self_of_lt a hilt, mul_zero, zero_mul]
  · intro hN
    exact False.elim (hN (Finset.mem_range.2 (Nat.lt_succ_self N)))

/-- For every $m < 2P$, the $m$-th derivative of $f_t(x)^{2P}$ at $\arctan(t)$ vanishes:
$$\left.\bigl(f_t(x)^{2P}\bigr)^{(m)}\right|_{x=\arctan t} = 0.$$ -/
theorem iteratedDeriv_pow_innerRatio_lt (t : ℝ) (P : ℕ) {m : ℕ} (hm : m < 2 * P) :
    iteratedDeriv m (fun y ↦ innerRatio t y ^ (2 * P)) (Real.arctan t) = 0 := by
  have hfn :
      (fun y ↦ innerRatio t y ^ (2 * P)) =
        fun y ↦ (y - Real.arctan t) ^ (2 * P) *
          dslope (innerRatio t) (Real.arctan t) y ^ (2 * P) :=
    funext (innerRatio_pow_eq_sub_pow_mul_dslope_pow t P)
  rw [hfn]
  have hv :
      ContDiffAt ℝ m (fun y ↦ dslope (innerRatio t) (Real.arctan t) y ^ (2 * P))
        (Real.arctan t) :=
    (contDiffAt_dslope_innerRatio_arctan t).pow (2 * P)
  exact iteratedDeriv_sub_pow_mul_self_of_lt hm hv

/-- The $(2P)$-th derivative of $f_t(x)^{2P}$ at $\arctan(t)$ equals $(2P)!$:
$$\left.\bigl(f_t(x)^{2P}\bigr)^{(2P)}\right|_{x=\arctan t} = (2P)!.$$ -/
theorem iteratedDeriv_pow_innerRatio_eq (t : ℝ) (P : ℕ) :
    iteratedDeriv (2 * P) (fun y ↦ innerRatio t y ^ (2 * P)) (Real.arctan t) =
      ((2 * P).factorial : ℝ) := by
  have hfn :
      (fun y ↦ innerRatio t y ^ (2 * P)) =
        fun y ↦ (y - Real.arctan t) ^ (2 * P) *
          dslope (innerRatio t) (Real.arctan t) y ^ (2 * P) :=
    funext (innerRatio_pow_eq_sub_pow_mul_dslope_pow t P)
  rw [hfn]
  have hv :
      ContDiffAt ℝ (2 * P) (fun y ↦ dslope (innerRatio t) (Real.arctan t) y ^ (2 * P))
        (Real.arctan t) :=
    (contDiffAt_dslope_innerRatio_arctan t).pow (2 * P)
  rw [iteratedDeriv_sub_pow_mul_self_eq (2 * P) hv, dslope_innerRatio_arctan, one_pow, mul_one]

/-! ### Main Theorem (b) and $k = 0$ counterexamples -/

/-- **Theorem (b), vanishing derivatives**: For every $t \in \mathbb{R}$, $P \ge 1$, and
$1 \le k \le 2P$,
$$T_{t,P}^{(k)}(\arctan t) = 0.$$ -/
theorem iteratedDeriv_fixedPointMap_arctan_zero (t : ℝ) {P k : ℕ}
    (hP : 1 ≤ P) (hk1 : 1 ≤ k) (hk2 : k ≤ 2 * P) :
    iteratedDeriv k (fixedPointMap t P) (Real.arctan t) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [iteratedDeriv_succ_fixedPointMap_arctan t hP m,
    iteratedDeriv_pow_innerRatio_lt t P (by omega), mul_zero]

/-- **Theorem (b), leading nonvanishing derivative**: For every $t \in \mathbb{R}$ and $P \ge 1$,
$$T_{t,P}^{(2P+1)}(\arctan t) = (-1)^P (2P)!.$$ -/
theorem iteratedDeriv_fixedPointMap_arctan_succ (t : ℝ) {P : ℕ} (hP : 1 ≤ P) :
    iteratedDeriv (2 * P + 1) (fixedPointMap t P) (Real.arctan t) =
      (-1 : ℝ) ^ P * ((2 * P).factorial : ℝ) := by
  rw [iteratedDeriv_succ_fixedPointMap_arctan t hP (2 * P),
    iteratedDeriv_pow_innerRatio_eq t P]

/-- Counterexample to the $0 \le k \le 2P$ bound printed in Section 1 Theorem (b): for every
$t > 0$ and $P \in \mathbb{N}$, the $0$-th derivative is
$$T_{t,P}^{(0)}(\arctan t) = T_{t,P}(\arctan t) = \arctan(t) \ne 0.$$ -/
theorem iteratedDeriv_zero_fixedPointMap_arctan_ne_zero {t : ℝ} (ht : 0 < t) (P : ℕ) :
    iteratedDeriv 0 (fixedPointMap t P) (Real.arctan t) ≠ 0 := by
  rw [iteratedDeriv_zero, fixedPointMap_arctan]
  exact (Real.arctan_pos.2 ht).ne'

/-- Explicit numerical counterexample at $t = 1, P = 1$:
$T_{1,1}^{(0)}(\arctan 1) = \pi / 4 \ne 0$. -/
theorem iteratedDeriv_zero_fixedPointMap_one_arctan :
    iteratedDeriv 0 (fixedPointMap 1 1) (Real.arctan 1) = Real.pi / 4 ∧
      iteratedDeriv 0 (fixedPointMap 1 1) (Real.arctan 1) ≠ 0 := by
  have hval : iteratedDeriv 0 (fixedPointMap 1 1) (Real.arctan 1) = Real.pi / 4 := by
    rw [iteratedDeriv_zero, fixedPointMap_arctan, Real.arctan_one]
  exact ⟨hval, by rw [hval]; positivity⟩

end Papers.arxiv_2605_06698
