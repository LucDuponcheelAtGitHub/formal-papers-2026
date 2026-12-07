module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy S. Trudgian, Sebastian
   Zuniga-Alterman, "Low Lying Zeros of Dedekind Zeta Functions", arXiv:2610.16010,
   https://arxiv.org/abs/2610.16010. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_16010.IntervalCertificates
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Soundness Proofs for Primitive, Exponential, and Logarithmic Interval Evaluators

This module proves real-analysis enclosure soundness theorems under standard Lean axioms for the
primitive `ScaledInterval` operations, Horner polynomial evaluators, certified `exp(-x)`
evaluators, and certified `log(1 + u)` / `log(1 + u) - u` evaluators defined in
`Papers.arxiv_2610_16010.IntervalCertificates`:

1. Primitive `ScaledInterval` helper soundness (`mem_siOfFrac`, `mem_siPoint`, `mem_siDivNat`,
   `mem_siScaleInt`, `mem_siPow2Pow`) and Horner polynomial evaluation/differentiation
   (`evalPoly`, `polyDeriv`, `mem_siPolyHorner`, `forall₂_siPolyDeriv`, `hasDerivAt_evalPoly`).
2. Certified enclosures of $\exp(-x)$ (`mem_expNegSI`, `mem_expNegPointSI`,
   `mem_expNegIntervalSI_of_nonneg`, `mem_expNegIntervalSI`).
3. Certified enclosures of $\log(1 + u)$ and $\log(1 + u) - u$ (`mem_log1pAtanhSI`,
   `mem_log1pSubSI`, `log_two_mem_SI`).

## Main declarations

* `Papers.arxiv_2610_16010.mem_siOfFrac`, `Papers.arxiv_2610_16010.mem_siPoint`,
  `Papers.arxiv_2610_16010.mem_siDivNat`, `Papers.arxiv_2610_16010.mem_siScaleInt`,
  `Papers.arxiv_2610_16010.mem_siPow2Pow`.
* `Papers.arxiv_2610_16010.evalPoly`, `Papers.arxiv_2610_16010.polyDeriv`,
  `Papers.arxiv_2610_16010.mem_siPolyHorner`, `Papers.arxiv_2610_16010.forall₂_siPolyDeriv`,
  `Papers.arxiv_2610_16010.hasDerivAt_evalPoly`.
* `Papers.arxiv_2610_16010.mem_expNegSI`, `Papers.arxiv_2610_16010.mem_expNegPointSI`,
  `Papers.arxiv_2610_16010.mem_expNegIntervalSI_of_nonneg`,
  `Papers.arxiv_2610_16010.mem_expNegIntervalSI`.
* `Papers.arxiv_2610_16010.mem_log1pAtanhSI`, `Papers.arxiv_2610_16010.mem_log1pSubSI`,
  `Papers.arxiv_2610_16010.log_two_mem_SI`.

## Source correspondence

Source: `arXiv:2610.16010v2` (`Trudgian_Zuniga-Alterman_v5.tex`), Section 6
and Section 7: soundness of the elementary interval-arithmetic primitives
underlying the numerical verifications.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_16010

/-! ### 1. Primitive `ScaledInterval` helper soundness -/

private lemma siOfFrac_eq (S : ℕ) (p : ℤ) (q : ℕ) :
    siOfFrac S p q = ⟨ScaledInterval.floorDiv (p * S) q, ScaledInterval.ceilDiv (p * S) q⟩ := rfl

private lemma siScaleInt_eq (k : ℤ) (I : ScaledInterval) :
    siScaleInt k I = if 0 ≤ k then ⟨k * I.lo, k * I.hi⟩ else ⟨k * I.hi, k * I.lo⟩ := rfl

private lemma siPow2Pow_zero (S : ℕ) (I : ScaledInterval) : siPow2Pow S I 0 = I := rfl

private lemma siPow2Pow_succ (S : ℕ) (I : ScaledInterval) (p : ℕ) :
    siPow2Pow S I (p + 1) = siPow2Pow S (I.sq S) p := rfl

/-- Soundness of outward-rounded fraction enclosure `siOfFrac S p q`. -/
theorem mem_siOfFrac {S : ℕ} (hS : 0 < S) {p : ℤ} {q : ℕ} (hq : 0 < q) :
    (siOfFrac S p q).mem S ((p : ℝ) / (q : ℝ)) := by
  have hS' : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hlo := ScaledInterval.floorDiv_le_div (a := p * S) hq
  have hhi := ScaledInterval.div_le_ceilDiv (a := p * S) hq
  rw [ScaledInterval.mem_def, siOfFrac_eq, div_le_iff₀ hS', le_div_iff₀ hS']
  simp only [Int.cast_mul, Int.cast_natCast] at hlo hhi
  exact ⟨by linarith [div_mul_eq_mul_div (p : ℝ) (q : ℝ) (S : ℝ)],
    by linarith [div_mul_eq_mul_div (p : ℝ) (q : ℝ) (S : ℝ)]⟩

/-- Soundness of exact scaled point enclosure `siPoint k`. -/
theorem mem_siPoint {S : ℕ} (k : ℤ) : (siPoint k).mem S ((k : ℝ) / (S : ℝ)) :=
  ⟨le_rfl, le_rfl⟩

/-- Soundness of outward-rounded division of a scaled interval by a positive natural number. -/
theorem mem_siDivNat {S : ℕ} (hS : 0 < S) {I : ScaledInterval} {x : ℝ}
    (hx : I.mem S x) {n : ℕ} (hn : 0 < n) :
    (siDivNat I n).mem S (x / n) := by
  have hS' : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlo := div_le_div_of_nonneg_right (ScaledInterval.floorDiv_le_div (a := I.lo) hn) hS'.le
  have hhi := div_le_div_of_nonneg_right (ScaledInterval.div_le_ceilDiv (a := I.hi) hn) hS'.le
  rw [div_right_comm] at hlo hhi
  exact ⟨le_trans hlo (div_le_div_of_nonneg_right hx.1 hn'.le),
    le_trans (div_le_div_of_nonneg_right hx.2 hn'.le) hhi⟩

/-- Soundness of exact integer scaling of a scaled interval. -/
theorem mem_siScaleInt {S : ℕ} {I : ScaledInterval} {x : ℝ} (hx : I.mem S x) (k : ℤ) :
    (siScaleInt k I).mem S ((k : ℝ) * x) := by
  rw [ScaledInterval.mem_def, siScaleInt_eq]
  split_ifs with hk
  · have hkR : (0 : ℝ) ≤ k := by exact_mod_cast hk
    refine ⟨?_, ?_⟩ <;> simp only [Int.cast_mul, mul_div_assoc]
    · exact mul_le_mul_of_nonneg_left hx.1 hkR
    · exact mul_le_mul_of_nonneg_left hx.2 hkR
  · have hkR : (k : ℝ) ≤ 0 := by exact_mod_cast (show k ≤ 0 by omega)
    refine ⟨?_, ?_⟩ <;> simp only [Int.cast_mul, mul_div_assoc]
    · exact mul_le_mul_of_nonpos_left hx.2 hkR
    · exact mul_le_mul_of_nonpos_left hx.1 hkR

/-- Soundness of repeated squaring `siPow2Pow S I p`. -/
theorem mem_siPow2Pow {S : ℕ} (hS : 0 < S) {I : ScaledInterval} {x : ℝ}
    (hx : I.mem S x) (p : ℕ) : (siPow2Pow S I p).mem S (x ^ (2 ^ p)) := by
  induction p generalizing I x with
  | zero => simpa [siPow2Pow_zero] using hx
  | succ p ih =>
    have hpow : x ^ (2 ^ (p + 1)) = (x ^ 2) ^ (2 ^ p) := by
      rw [← pow_mul, pow_succ']
    rw [siPow2Pow_succ, hpow]
    exact ih (ScaledInterval.mem_sq hS hx)

/-- Horner evaluation of a real polynomial given constant-term-first coefficients. -/
def evalPoly (x : ℝ) : List ℝ → ℝ
  | [] => 0
  | c :: rest => c + x * evalPoly x rest

/-- Unfolding lemma for `evalPoly` on the empty coefficient list. -/
@[simp]
theorem evalPoly_nil (x : ℝ) : evalPoly x [] = 0 := by rfl

/-- Unfolding lemma for `evalPoly` on a cons coefficient list. -/
@[simp]
theorem evalPoly_cons (x c : ℝ) (rest : List ℝ) :
    evalPoly x (c :: rest) = c + x * evalPoly x rest := by rfl

/-- Auxiliary shift for formal differentiation of a real polynomial list. -/
def polyDerivAux (k : ℕ) : List ℝ → List ℝ
  | [] => []
  | c :: rest => (k : ℝ) * c :: polyDerivAux (k + 1) rest

/-- Unfolding lemma for `polyDerivAux` on the empty list. -/
@[simp]
theorem polyDerivAux_nil (k : ℕ) : polyDerivAux k [] = [] := by rfl

/-- Unfolding lemma for `polyDerivAux` on a cons list. -/
@[simp]
theorem polyDerivAux_cons (k : ℕ) (c : ℝ) (rest : List ℝ) :
    polyDerivAux k (c :: rest) = (k : ℝ) * c :: polyDerivAux (k + 1) rest := by rfl

/-- Formal derivative of a real polynomial list (constant term first). -/
def polyDeriv : List ℝ → List ℝ
  | [] => []
  | _ :: rest => polyDerivAux 1 rest

/-- Unfolding lemma for `polyDeriv` on the empty list. -/
@[simp]
theorem polyDeriv_nil : polyDeriv [] = [] := by rfl

/-- Unfolding lemma for `polyDeriv` on a cons list. -/
@[simp]
theorem polyDeriv_cons (c : ℝ) (rest : List ℝ) :
    polyDeriv (c :: rest) = polyDerivAux 1 rest := by rfl

private lemma evalPoly_polyDerivAux_succ (k : ℕ) (x : ℝ) (vs : List ℝ) :
    evalPoly x (polyDerivAux (k + 1) vs) = evalPoly x vs + evalPoly x (polyDerivAux k vs) := by
  induction vs generalizing k with
  | nil => simp
  | cons c rest ih =>
    simp only [polyDerivAux_cons, evalPoly_cons, Nat.cast_add, Nat.cast_one]
    rw [ih (k + 1)]
    ring

/-- The formal derivative `polyDeriv` computes the exact real derivative of `evalPoly`. -/
theorem hasDerivAt_evalPoly (vs : List ℝ) (x : ℝ) :
    HasDerivAt (fun t ↦ evalPoly t vs) (evalPoly x (polyDeriv vs)) x := by
  induction vs with
  | nil => simpa using hasDerivAt_const x (0 : ℝ)
  | cons c rest ih =>
    have h1 : HasDerivAt (fun t ↦ c + t * evalPoly t rest)
        (evalPoly x rest + x * evalPoly x (polyDeriv rest)) x := by
      simpa [one_mul] using ((hasDerivAt_id' x).mul ih).const_add c
    refine h1.congr_deriv ?_
    cases rest with
    | nil => simp
    | cons c₁ rest' =>
      simp only [polyDeriv_cons, polyDerivAux_cons, evalPoly_cons, Nat.cast_one, one_mul]
      rw [evalPoly_polyDerivAux_succ 1 x rest']
      ring

private lemma siPolyHorner_nil (S : ℕ) (X : ScaledInterval) :
    siPolyHorner S X [] = ScaledInterval.ofInt S 0 := rfl

private lemma siPolyHorner_singleton (S : ℕ) (X c : ScaledInterval) :
    siPolyHorner S X [c] = c := rfl

private lemma siPolyHorner_cons_cons (S : ℕ) (X c c' : ScaledInterval)
    (rest : List ScaledInterval) :
    siPolyHorner S X (c :: c' :: rest) = c.add (X.mul S (siPolyHorner S X (c' :: rest))) := rfl

/-- Soundness of Horner polynomial evaluation `siPolyHorner` on `ScaledInterval` lists. -/
theorem mem_siPolyHorner {S : ℕ} (hS : 0 < S) {X : ScaledInterval} {x : ℝ}
    (hx : X.mem S x) {cs : List ScaledInterval} {vs : List ℝ}
    (hcv : List.Forall₂ (ScaledInterval.mem S) cs vs) :
    (siPolyHorner S X cs).mem S (evalPoly x vs) := by
  induction hcv with
  | nil => simpa [siPolyHorner_nil] using ScaledInterval.mem_ofInt hS 0
  | @cons c v cs' vs' hc hrest ih =>
    cases hrest with
    | nil => simpa [siPolyHorner_singleton] using hc
    | cons hc' hrest' =>
      simpa [siPolyHorner_cons_cons] using
        ScaledInterval.mem_add hc (ScaledInterval.mem_mul hS hx ih)

private lemma forall₂_siPolyDerivAux {S : ℕ} {cs : List ScaledInterval} {vs : List ℝ}
    (hcv : List.Forall₂ (ScaledInterval.mem S) cs vs) (k : ℕ) :
    List.Forall₂ (ScaledInterval.mem S) (siPolyDerivAux k cs) (polyDerivAux k vs) := by
  induction hcv generalizing k with
  | nil => exact List.Forall₂.nil
  | cons hc _ ih =>
    refine List.Forall₂.cons ?_ (ih (k + 1))
    simpa [Int.cast_natCast] using mem_siScaleInt hc (k : ℤ)

/-- Soundness of formal polynomial differentiation `siPolyDeriv` on `ScaledInterval` lists. -/
theorem forall₂_siPolyDeriv {S : ℕ} {cs : List ScaledInterval} {vs : List ℝ}
    (hcv : List.Forall₂ (ScaledInterval.mem S) cs vs) :
    List.Forall₂ (ScaledInterval.mem S) (siPolyDeriv cs) (polyDeriv vs) := by
  cases hcv with
  | nil => exact List.Forall₂.nil
  | cons _ hrest => exact forall₂_siPolyDerivAux hrest 1

/-! ### 2. Certified `exp(-x)` soundness -/

/-- Alternating Taylor remainder inequality for $\exp(-r)$ ($r \ge 0$):
$(-1)^n \bigl(\exp(-r) - \sum_{k=0}^{n-1} (-r)^k / k!\bigr) \ge 0$. -/
theorem expNeg_taylor_alt_nonneg :
    ∀ (n : ℕ) (r : ℝ), 0 ≤ r →
      0 ≤ (-1 : ℝ) ^ n * (Real.exp (-r) - ∑ k ∈ Finset.range n, (-r) ^ k / (k.factorial : ℝ))
  | 0, r, _ => by simp [(Real.exp_pos (-r)).le]
  | n + 1, r, hr => by
    let F : ℝ → ℝ := fun t ↦
      (-1 : ℝ) ^ (n + 1) *
        (Real.exp (-t) - ∑ k ∈ Finset.range (n + 1), (-t) ^ k / (k.factorial : ℝ))
    let F' : ℝ → ℝ := fun t ↦
      (-1 : ℝ) ^ n * (Real.exp (-t) - ∑ k ∈ Finset.range n, (-t) ^ k / (k.factorial : ℝ))
    have hderiv : ∀ t : ℝ, HasDerivAt F (F' t) t := fun t ↦ by
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_neg t).exp
      have hterm : ∀ k ∈ Finset.range (n + 1),
          HasDerivAt (fun s : ℝ ↦ (-s) ^ k / (k.factorial : ℝ))
            (if k = 0 then 0 else -((-t) ^ (k - 1) / ((k - 1).factorial : ℝ))) t := fun k _ ↦ by
        cases k with
        | zero => simpa using hasDerivAt_const t (1 : ℝ)
        | succ m =>
          have hpow : HasDerivAt (fun s : ℝ ↦ (-s) ^ (m + 1))
              ((m + 1 : ℕ) * (-t) ^ m * (-1)) t :=
            (hasDerivAt_pow (m + 1) (-t)).comp t (hasDerivAt_neg t)
          refine (hpow.div_const ((m + 1).factorial : ℝ)).congr_deriv ?_
          have hm : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
          have hfac : (((m + 1).factorial : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
            rw [Nat.factorial_succ, Nat.cast_mul]
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hfac]
          field_simp [hm, (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]
      have hsum := HasDerivAt.fun_sum hterm
      have hsum_eq :
          ∑ k ∈ Finset.range (n + 1),
            (if k = 0 then (0 : ℝ) else -((-t) ^ (k - 1) / ((k - 1).factorial : ℝ))) =
          -∑ k ∈ Finset.range n, (-t) ^ k / (k.factorial : ℝ) := by
        rw [Finset.sum_range_succ']
        simp [Finset.sum_neg_distrib]
      rw [hsum_eq] at hsum
      refine ((hexp.sub hsum).const_mul ((-1 : ℝ) ^ (n + 1))).congr_deriv ?_
      dsimp only [F']
      rw [pow_succ]
      ring
    have hmono : MonotoneOn F (Set.Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hderiv t).hasDerivWithinAt)
        (fun t ht ↦ expNeg_taylor_alt_nonneg n t (interior_subset ht))
    have hF0 : F 0 = 0 := by
      dsimp only [F]
      rw [Finset.sum_range_succ']
      simp [zero_pow (Nat.succ_ne_zero _)]
    have hle := hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) hr hr
    rwa [hF0] at hle

private lemma expNegHorner_zero (S : ℕ) (R : ScaledInterval) (j : ℕ) :
    expNegHorner S R 0 j = ScaledInterval.ofInt S 1 := rfl

private lemma expNegHorner_succ (S : ℕ) (R : ScaledInterval) (d j : ℕ) :
    expNegHorner S R (d + 1) j =
      (ScaledInterval.ofInt S 1).sub (siDivNat (R.mul S (expNegHorner S R d (j + 1))) j) := rfl

private lemma expNegIntervalSI_eq (S : ℕ) (X : ScaledInterval) :
    expNegIntervalSI S X = ⟨(expNegSI S (siPoint X.hi)).lo, (expNegSI S (siPoint X.lo)).hi⟩ := rfl

private lemma mem_expNegHorner {S : ℕ} (hS : 0 < S) {R : ScaledInterval} {r : ℝ}
    (hr : R.mem S r) :
    ∀ (d j : ℕ), 1 ≤ j →
      (expNegHorner S R d j).mem S
        (∑ k ∈ Finset.range (d + 1),
          (((j - 1).factorial : ℝ) / ((j - 1 + k).factorial : ℝ)) * (-r) ^ k)
  | 0, j, _ => by
    have hfac : ((j - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    simpa [expNegHorner_zero, div_self hfac] using ScaledInterval.mem_ofInt hS 1
  | d + 1, j, hj => by
    have hjpos : 0 < j := by omega
    have hjR : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hjpos.ne'
    have hih := mem_expNegHorner hS hr d (j + 1) (by omega)
    have hval :
        1 - r * (∑ k ∈ Finset.range (d + 1),
            ((j.factorial : ℝ) / ((j + k).factorial : ℝ)) * (-r) ^ k) / (j : ℝ) =
          ∑ k ∈ Finset.range (d + 2),
            (((j - 1).factorial : ℝ) / ((j - 1 + k).factorial : ℝ)) * (-r) ^ k := by
      conv_rhs => rw [Finset.sum_range_succ']
      rw [Finset.mul_sum, Finset.sum_div]
      have hfac0 : ((j - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      simp only [add_zero, pow_zero, mul_one, div_self hfac0, sub_eq_add_neg,
        ← Finset.sum_neg_distrib]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hjeq : j = (j - 1) + 1 := by omega
      have hfacj : (j.factorial : ℝ) = (j : ℝ) * ((j - 1).factorial : ℝ) := by
        conv_lhs => rw [hjeq, Nat.factorial_succ, Nat.cast_mul, ← hjeq]
      have hidx : j - 1 + (k + 1) = j + k := by omega
      rw [hidx, hfacj, pow_succ']
      field_simp [hjR]
    have h1 : (ScaledInterval.ofInt S 1).mem S 1 := by simpa using ScaledInterval.mem_ofInt hS 1
    have hmem := ScaledInterval.mem_sub h1
      (mem_siDivNat hS (ScaledInterval.mem_mul hS hr hih) hjpos)
    simpa [expNegHorner_succ, hval] using hmem

private lemma sq_hi_ge {S : ℕ} (hS : 0 < S) (I : ScaledInterval) :
    ((I.hi : ℝ) / S) ^ 2 ≤ ((I.sq S).hi : ℝ) / S := by
  have hS' : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hmax : (I.hi * I.hi : ℤ) ≤ Max.max (I.lo * I.lo) (I.hi * I.hi) := le_max_right _ _
  have hceil := ScaledInterval.div_le_ceilDiv (a := Max.max (I.lo * I.lo) (I.hi * I.hi)) hS
  have hdiv := div_le_div_of_nonneg_right hceil hS'.le
  have hsq : ((I.hi : ℝ) / S) ^ 2 = ((I.hi * I.hi : ℤ) : ℝ) / S / S := by
    push_cast; field_simp
  rw [hsq]
  exact le_trans (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right (Int.cast_le.mpr hmax) hS'.le) hS'.le) hdiv

private lemma siPow2Pow_hi_ge {S : ℕ} (hS : 0 < S) :
    ∀ (p : ℕ) (I : ScaledInterval),
      0 ≤ (I.hi : ℝ) / S → ((I.hi : ℝ) / S) ^ (2 ^ p) ≤ ((siPow2Pow S I p).hi : ℝ) / S
  | 0, I, _ => by simp [siPow2Pow_zero]
  | p + 1, I, _ => by
    have hsq := sq_hi_ge hS I
    have h1 := pow_le_pow_left₀ (sq_nonneg ((I.hi : ℝ) / S)) hsq (2 ^ p)
    have h2 := siPow2Pow_hi_ge hS p (I.sq S) (le_trans (sq_nonneg _) hsq)
    rw [siPow2Pow_succ, pow_succ', pow_mul]
    exact le_trans h1 h2

/-- Soundness of `expNegSI S X` for any scaled interval enclosing a nonnegative real `x ≥ 0`. -/
theorem mem_expNegSI {S : ℕ} (hS : 0 < S) {X : ScaledInterval} {x : ℝ}
    (hx : X.mem S x) (hx0 : 0 ≤ x) :
    (expNegSI S X).mem S (Real.exp (-x)) := by
  have hS' : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  set r : ℝ := x / 64
  have hr0 : 0 ≤ r := by positivity
  have hR : (siDivNat X 64).mem S r := mem_siDivNat hS hx (by decide)
  have hloIv := mem_expNegHorner hS hR 13 1 le_rfl
  have hhiIv := mem_expNegHorner hS hR 12 1 le_rfl
  simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, zero_add, one_div,
    inv_mul_eq_div] at hloIv hhiIv
  have hloBound : ∑ k ∈ Finset.range 14, (-r) ^ k / (k.factorial : ℝ) ≤ Real.exp (-r) := by
    have h := expNeg_taylor_alt_nonneg 14 r hr0
    norm_num at h; linarith
  have hhiBound : Real.exp (-r) ≤ ∑ k ∈ Finset.range 13, (-r) ^ k / (k.factorial : ℝ) := by
    have h := expNeg_taylor_alt_nonneg 13 r hr0
    norm_num at h; linarith
  have hbase : (ScaledInterval.mk (Max.max 0 (expNegHorner S (siDivNat X 64) 13 1).lo)
      (expNegHorner S (siDivNat X 64) 12 1).hi).mem S (Real.exp (-r)) := by
    rw [ScaledInterval.mem_mk]
    refine ⟨?_, le_trans hhiBound hhiIv.2⟩
    rw [Int.cast_max, Int.cast_zero, ← max_div_div_right hS'.le, zero_div]
    exact max_le (Real.exp_pos (-r)).le (le_trans hloIv.1 hloBound)
  have hpow := mem_siPow2Pow hS hbase 6
  have hexp : Real.exp (-r) ^ (2 ^ 6) = Real.exp (-x) := by
    rw [← Real.exp_nat_mul]
    congr 1; dsimp only [r]; norm_num; ring
  rw [hexp] at hpow
  exact hpow

/-- Soundness of `expNegPointSI S p q` for `0 ≤ p` and `0 < q`. -/
theorem mem_expNegPointSI {S : ℕ} (hS : 0 < S) {p : ℤ} {q : ℕ} (hp : 0 ≤ p) (hq : 0 < q) :
    (expNegPointSI S p q).mem S (Real.exp (-((p : ℝ) / (q : ℝ)))) :=
  mem_expNegSI hS (mem_siOfFrac hS hq) (div_nonneg (by exact_mod_cast hp) (Nat.cast_nonneg q))

/-- Soundness of `expNegIntervalSI S X` for any nonnegative real `x ≥ 0` enclosed by `X`
(without requiring `0 ≤ X.lo`). -/
theorem mem_expNegIntervalSI_of_nonneg {S : ℕ} (hS : 0 < S) {X : ScaledInterval} {x : ℝ}
    (hx : X.mem S x) (hx0 : 0 ≤ x) :
    (expNegIntervalSI S X).mem S (Real.exp (-x)) := by
  have hS' : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  rw [ScaledInterval.mem_def, expNegIntervalSI_eq]
  constructor
  · have hhi0 : 0 ≤ (X.hi : ℝ) / S := le_trans hx0 hx.2
    have hhi := mem_expNegSI hS (mem_siPoint (S := S) X.hi) hhi0
    exact le_trans hhi.1 (Real.exp_le_exp.mpr (neg_le_neg hx.2))
  · rcases le_or_gt 0 X.lo with hX0 | hXneg
    · have hlo0 : 0 ≤ (X.lo : ℝ) / S := div_nonneg (by exact_mod_cast hX0) hS'.le
      have hlo := mem_expNegSI hS (mem_siPoint (S := S) X.lo) hlo0
      exact le_trans (Real.exp_le_exp.mpr (neg_le_neg hx.1)) hlo.2
    · set r : ℝ := ((X.lo : ℝ) / S) / 64
      have hrneg : r < 0 := div_neg_of_neg_of_pos
        (div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hXneg) hS') (by norm_num)
      have hR : (siDivNat (siPoint X.lo) 64).mem S r :=
        mem_siDivNat hS (mem_siPoint (S := S) X.lo) (by decide)
      have hhiIv := mem_expNegHorner hS hR 12 1 le_rfl
      simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, zero_add, one_div,
        inv_mul_eq_div] at hhiIv
      have hsum_ge_one : (1 : ℝ) ≤ ∑ k ∈ Finset.range 13, (-r) ^ k / (k.factorial : ℝ) := by
        rw [Finset.sum_range_succ']
        have hnn : 0 ≤ ∑ k ∈ Finset.range 12, (-r) ^ (k + 1) / ((k + 1).factorial : ℝ) :=
          Finset.sum_nonneg fun k _ ↦ div_nonneg (pow_nonneg (by linarith) _) (by positivity)
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
        linarith
      have hhi_ge_one :
          (1 : ℝ) ≤ ((expNegHorner S (siDivNat (siPoint X.lo) 64) 12 1).hi : ℝ) / S :=
        le_trans hsum_ge_one hhiIv.2
      have hpow := siPow2Pow_hi_ge hS 6
        ⟨Max.max 0 (expNegHorner S (siDivNat (siPoint X.lo) 64) 13 1).lo,
          (expNegHorner S (siDivNat (siPoint X.lo) 64) 12 1).hi⟩ (by linarith)
      have h1pow : (1 : ℝ) ≤
          (((expNegHorner S (siDivNat (siPoint X.lo) 64) 12 1).hi : ℝ) / S) ^ (2 ^ 6) := by
        simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hhi_ge_one (2 ^ 6)
      exact le_trans (Real.exp_le_one_iff.mpr (by linarith)) (le_trans h1pow hpow)

/-- Soundness of `expNegIntervalSI S X` when `0 ≤ X.lo`. -/
theorem mem_expNegIntervalSI {S : ℕ} (hS : 0 < S) {X : ScaledInterval} {x : ℝ}
    (hx : X.mem S x) (hX0 : 0 ≤ X.lo) :
    (expNegIntervalSI S X).mem S (Real.exp (-x)) :=
  mem_expNegIntervalSI_of_nonneg hS hx
    (le_trans (div_nonneg (by exact_mod_cast hX0) (Nat.cast_nonneg S)) hx.1)

/-! ### 3. Certified `log(1 + u)` and `log(1 + u) - u` soundness -/

private lemma atanhSeriesSI_zero (S : ℕ) (V2 : ScaledInterval) (shift : ℕ) :
    atanhSeriesSI S V2 0 shift = ScaledInterval.ofInt S 0 := rfl

private lemma atanhSeriesSI_succ (S : ℕ) (V2 : ScaledInterval) (m shift : ℕ) :
    atanhSeriesSI S V2 (m + 1) shift =
      (siDivNat (ScaledInterval.ofInt S 1) (2 * shift + 1)).add
        (V2.mul S (atanhSeriesSI S V2 m (shift + 1))) := rfl

private lemma mem_atanhSeriesSI {S : ℕ} (hS : 0 < S) {V2 : ScaledInterval} {w : ℝ}
    (hw : V2.mem S w) :
    ∀ (m shift : ℕ),
      (atanhSeriesSI S V2 m shift).mem S
        (∑ k ∈ Finset.range m, w ^ k / ((2 * (k + shift) + 1 : ℕ) : ℝ))
  | 0, _ => by simpa [atanhSeriesSI_zero] using ScaledInterval.mem_ofInt hS 0
  | m + 1, shift => by
    have hih := mem_atanhSeriesSI hS hw m (shift + 1)
    have hterm : (siDivNat (ScaledInterval.ofInt S 1) (2 * shift + 1)).mem S
        (1 / ((2 * shift + 1 : ℕ) : ℝ)) := by
      simpa using mem_siDivNat hS (ScaledInterval.mem_ofInt hS 1) (by omega : 0 < 2 * shift + 1)
    have hsum :
        1 / ((2 * shift + 1 : ℕ) : ℝ) +
          w * (∑ k ∈ Finset.range m, w ^ k / ((2 * (k + (shift + 1)) + 1 : ℕ) : ℝ)) =
        ∑ k ∈ Finset.range (m + 1), w ^ k / ((2 * (k + shift) + 1 : ℕ) : ℝ) := by
      rw [Finset.sum_range_succ', Finset.mul_sum]
      simp only [zero_add, pow_zero]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show k + 1 + shift = k + (shift + 1) by omega, pow_succ', mul_div_assoc]
    rw [atanhSeriesSI_succ, ← hsum]
    exact ScaledInterval.mem_add hterm (ScaledInterval.mem_mul hS hw hih)

private lemma abs_log_div_sub_atanh_le {v : ℝ} (hv : |v| < 1) (m : ℕ) :
    |Real.log (1 + v) - Real.log (1 - v) -
        2 * ∑ k ∈ Finset.range m, v ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)| ≤
      (2 * |v| ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ)) / (1 - v ^ 2) := by
  let g : ℝ → ℝ := fun t ↦
    Real.log (1 + t) - Real.log (1 - t) -
      2 * ∑ k ∈ Finset.range m, t ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)
  have hnonneg : ∀ w : ℝ, 0 ≤ w → w < 1 →
      0 ≤ g w ∧ g w ≤ (2 * w ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ)) / (1 - w ^ 2) := by
    intro w hw0 hw1
    have h1w2 : 0 < 1 - w ^ 2 := by nlinarith
    let h : ℝ → ℝ := fun t ↦
      (2 * t ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ)) / (1 - w ^ 2)
    have hdg : ∀ t ∈ Set.Icc 0 w, HasDerivAt g (2 * t ^ (2 * m) / (1 - t ^ 2)) t := by
      intro t ht
      have ht1 : 1 + t ≠ 0 := by linarith [ht.1]
      have ht2 : 1 - t ≠ 0 := by linarith [ht.2]
      have ht12 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
      have hlog1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
        simpa [one_div] using ((hasDerivAt_id' t).const_add 1).log ht1
      have hlog2 : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) (-1 / (1 - t)) t := by
        have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
          simpa using (hasDerivAt_id' t).const_sub 1
        simpa [neg_div] using hsub.log ht2
      have hterm : ∀ k ∈ Finset.range m,
          HasDerivAt (fun s : ℝ ↦ s ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)) (t ^ (2 * k)) t := by
        intro k _
        have hk : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        refine ((hasDerivAt_pow (2 * k + 1) t).div_const ((2 * k + 1 : ℕ) : ℝ)).congr_deriv ?_
        simp only [Nat.add_sub_cancel]; field_simp [hk]
      have hsum := (HasDerivAt.fun_sum hterm).const_mul 2
      refine ((hlog1.sub hlog2).sub hsum).congr_deriv ?_
      have hgeom : (∑ k ∈ Finset.range m, t ^ (2 * k)) * (1 - t ^ 2) = 1 - t ^ (2 * m) := by
        have hpow : ∀ k : ℕ, t ^ (2 * k) = (t ^ 2) ^ k := fun k ↦ by rw [pow_mul]
        simp_rw [hpow]
        have h := mul_geom_sum (t ^ 2) m
        linarith
      have hsum_val : ∑ k ∈ Finset.range m, t ^ (2 * k) = (1 - t ^ (2 * m)) / (1 - t ^ 2) := by
        rw [eq_div_iff ht12]; exact hgeom
      rw [hsum_val]
      field_simp [ht1, ht2, ht12]
      ring
    have hdh : ∀ t : ℝ, HasDerivAt h (2 * t ^ (2 * m) / (1 - w ^ 2)) t := fun t ↦ by
      have hm : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      refine ((((hasDerivAt_pow (2 * m + 1) t).const_mul 2).div_const
        ((2 * m + 1 : ℕ) : ℝ)).div_const (1 - w ^ 2)).congr_deriv ?_
      simp only [Nat.add_sub_cancel]; field_simp [hm, h1w2.ne']
    have hmono_g : MonotoneOn g (Set.Icc 0 w) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 w)
        (fun t ht ↦ (hdg t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hdg t (interior_subset ht)).hasDerivWithinAt)
        (fun t ht ↦ by
          have ht' : t ∈ Set.Icc 0 w := interior_subset ht
          have ht0 : 0 ≤ t := ht'.1
          exact div_nonneg (by positivity) (by nlinarith [ht'.1, ht'.2]))
    have hmono_hg : MonotoneOn (fun t ↦ h t - g t) (Set.Icc 0 w) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 w)
        (fun t ht ↦ ((hdh t).sub (hdg t ht)).continuousAt.continuousWithinAt)
        (fun t ht ↦ ((hdh t).sub (hdg t (interior_subset ht))).hasDerivWithinAt)
        (fun t ht ↦ by
          have ht' : t ∈ Set.Icc 0 w := interior_subset ht
          have ht0 : 0 ≤ t := ht'.1
          have hle : 1 - w ^ 2 ≤ 1 - t ^ 2 := by nlinarith [ht'.1, ht'.2]
          exact sub_nonneg.mpr (div_le_div_of_nonneg_left (by positivity) h1w2 hle))
    have hg0 : g 0 = 0 := by
      dsimp only [g]
      have h0 : ∀ k ∈ Finset.range m, (0 : ℝ) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) = 0 :=
        fun k _ ↦ by rw [zero_pow (by omega), zero_div]
      rw [Finset.sum_eq_zero h0]; simp
    have hh0 : h 0 = 0 := by dsimp only [h]; rw [zero_pow (by omega)]; simp
    have h1 := hmono_g ⟨le_rfl, hw0⟩ ⟨hw0, le_rfl⟩ hw0
    have h2 := hmono_hg ⟨le_rfl, hw0⟩ ⟨hw0, le_rfl⟩ hw0
    dsimp only at h2
    rw [hg0] at h1
    rw [hh0, hg0, sub_zero] at h2
    exact ⟨h1, by linarith⟩
  change |g v| ≤ _
  rcases le_total 0 v with hv0 | hv0
  · have hv1 : v < 1 := by rwa [abs_of_nonneg hv0] at hv
    obtain ⟨h1, h2⟩ := hnonneg v hv0 hv1
    rw [abs_of_nonneg h1, abs_of_nonneg hv0]
    exact h2
  · have hnv0 : 0 ≤ -v := neg_nonneg.mpr hv0
    have hnv1 : -v < 1 := by rwa [abs_of_nonpos hv0] at hv
    obtain ⟨h1, h2⟩ := hnonneg (-v) hnv0 hnv1
    have hodd : g (-v) = -g v := by
      dsimp only [g]
      have hpow : ∀ k : ℕ, (-v) ^ (2 * k + 1) = -(v ^ (2 * k + 1)) := fun k ↦ by
        rw [neg_pow, show (-1 : ℝ) ^ (2 * k + 1) = -1 by simp [pow_add, pow_mul]]
        ring
      rw [show 1 + -v = 1 - v by ring, show 1 - -v = 1 + v by ring]
      simp only [hpow, neg_div, Finset.sum_neg_distrib]
      ring
    rw [abs_of_nonpos (by linarith : g v ≤ 0), abs_of_nonpos hv0]
    simpa [hodd, neg_sq] using h2

private lemma log1p_atanh_setup {u : ℝ} (hgt : -1 < u) :
    let v : ℝ := u / (2 + u)
    |v| < 1 ∧ 0 < 1 - v ^ 2 ∧ Real.log (1 + u) = Real.log (1 + v) - Real.log (1 - v) ∧
      2 * v - u = -(u * v) := by
  intro v
  have h2u : 0 < 2 + u := by linarith
  have h1u : 0 < 1 + u := by linarith
  have h1pv : 1 + v = 2 * (1 + u) / (2 + u) := by dsimp only [v]; field_simp [h2u.ne']; ring
  have h1mv : 1 - v = 2 / (2 + u) := by dsimp only [v]; field_simp [h2u.ne']; ring
  have h1pv_pos : 0 < 1 + v := by rw [h1pv]; positivity
  have h1mv_pos : 0 < 1 - v := by rw [h1mv]; positivity
  have hv_lt : |v| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have h1mv2 : 0 < 1 - v ^ 2 := by nlinarith [h1pv_pos, h1mv_pos]
  have hdiv : (1 + v) / (1 - v) = 1 + u := by
    rw [h1pv, h1mv]; field_simp [h2u.ne']
  have hlog : Real.log (1 + u) = Real.log (1 + v) - Real.log (1 - v) := by
    rw [← hdiv, Real.log_div h1pv_pos.ne' h1mv_pos.ne']
  have hdiff : 2 * v - u = -(u * v) := by
    dsimp only [v]; field_simp [h2u.ne']; ring
  exact ⟨hv_lt, h1mv2, hlog, hdiff⟩

private lemma log1pAtanhSI_eq (S m : ℕ) (U : ScaledInterval) :
    log1pAtanhSI S m U =
      (U.div? S ((ScaledInterval.ofInt S 2).add U)).bind fun V ↦
        let V2 := V.sq S
        let denom := (ScaledInterval.ofInt S 1).sub V2
        if denom.lo ≤ 0 then none
        else
          let main := siScaleInt 2 (V.mul S (atanhSeriesSI S V2 m 0))
          let errNum := siDivNat (siScaleInt 2 (V.abs.pow S (2 * m + 1))) (2 * m + 1)
          (errNum.div? S denom).bind fun err ↦ some ⟨main.lo - err.hi, main.hi + err.hi⟩ := rfl

private lemma log1pSubSI_eq (S m : ℕ) (U : ScaledInterval) :
    log1pSubSI S m U =
      (U.div? S ((ScaledInterval.ofInt S 2).add U)).bind fun V ↦
        let V2 := V.sq S
        let denom := (ScaledInterval.ofInt S 1).sub V2
        if denom.lo ≤ 0 then none
        else
          let series := siScaleInt 2 ((V.mul S V2).mul S (atanhSeriesSI S V2 m 1))
          let main := (U.mul S V).neg.add series
          let errNum := siDivNat (siScaleInt 2 (V.abs.pow S (2 * m + 3))) (2 * m + 3)
          (errNum.div? S denom).bind fun err ↦ some ⟨main.lo - err.hi, main.hi + err.hi⟩ := rfl

/-- Soundness of `log1pAtanhSI S m U` for any scaled interval enclosing `u > -1`. -/
theorem mem_log1pAtanhSI {S m : ℕ} (hS : 0 < S) {U I : ScaledInterval} {u : ℝ}
    (hu : U.mem S u) (hgt : -1 < u) (hI : log1pAtanhSI S m U = some I) :
    I.mem S (Real.log (1 + u)) := by
  rw [log1pAtanhSI_eq] at hI
  cases hV : U.div? S ((ScaledInterval.ofInt S 2).add U) with
  | none => simp [hV] at hI
  | some V =>
    simp only [hV, Option.bind_some] at hI
    split_ifs at hI with hden
    set V2 := V.sq S
    set denom := (ScaledInterval.ofInt S 1).sub V2
    set main := siScaleInt 2 (V.mul S (atanhSeriesSI S V2 m 0))
    set errNum := siDivNat (siScaleInt 2 (V.abs.pow S (2 * m + 1))) (2 * m + 1)
    cases herr : errNum.div? S denom with
    | none => simp [herr] at hI
    | some err =>
      simp only [herr, Option.bind_some, Option.some.injEq] at hI
      subst hI
      set v : ℝ := u / (2 + u)
      obtain ⟨hv_lt, _, hlog, _⟩ := log1p_atanh_setup hgt
      have h2 : (ScaledInterval.ofInt S 2).mem S 2 := by simpa using ScaledInterval.mem_ofInt hS 2
      have h1 : (ScaledInterval.ofInt S 1).mem S 1 := by simpa using ScaledInterval.mem_ofInt hS 1
      have hVmem : V.mem S v := ScaledInterval.mem_div? hS hV hu (ScaledInterval.mem_add h2 hu)
      have hV2mem : V2.mem S (v ^ 2) := ScaledInterval.mem_sq hS hVmem
      have hdenom : denom.mem S (1 - v ^ 2) := ScaledInterval.mem_sub h1 hV2mem
      have hser := mem_atanhSeriesSI hS hV2mem m 0
      have hmainVal :
          (2 : ℝ) * (v * ∑ k ∈ Finset.range m, (v ^ 2) ^ k / ((2 * (k + 0) + 1 : ℕ) : ℝ)) =
            2 * ∑ k ∈ Finset.range m, v ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) := by
        rw [Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [add_zero, ← pow_mul, ← mul_div_assoc, ← pow_succ']
      have hmain : main.mem S
          (2 * ∑ k ∈ Finset.range m, v ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)) := by
        rw [← hmainVal]
        simpa using mem_siScaleInt (ScaledInterval.mem_mul hS hVmem hser) 2
      have herrNum : errNum.mem S (2 * |v| ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ)) := by
        have hsc : (siScaleInt 2 (V.abs.pow S (2 * m + 1))).mem S (2 * |v| ^ (2 * m + 1)) := by
          simpa using mem_siScaleInt
            (ScaledInterval.mem_pow hS (ScaledInterval.mem_abs hVmem) (2 * m + 1)) 2
        exact mem_siDivNat hS hsc (n := 2 * m + 1) (by omega)
      have herrMem : err.mem S ((2 * |v| ^ (2 * m + 1) / ((2 * m + 1 : ℕ) : ℝ)) / (1 - v ^ 2)) :=
        ScaledInterval.mem_div? hS herr herrNum hdenom
      have hrem := abs_log_div_sub_atanh_le hv_lt m
      rw [← hlog, abs_le] at hrem
      rw [ScaledInterval.mem_mk]
      simp only [Int.cast_sub, Int.cast_add, sub_div, add_div]
      exact ⟨by linarith [hmain.1, herrMem.2, hrem.1], by linarith [hmain.2, herrMem.2, hrem.2]⟩

/-- Soundness of `log1pSubSI S m U` for any scaled interval enclosing `u > -1`. -/
theorem mem_log1pSubSI {S m : ℕ} (hS : 0 < S) {U I : ScaledInterval} {u : ℝ}
    (hu : U.mem S u) (hgt : -1 < u) (hI : log1pSubSI S m U = some I) :
    I.mem S (Real.log (1 + u) - u) := by
  rw [log1pSubSI_eq] at hI
  cases hV : U.div? S ((ScaledInterval.ofInt S 2).add U) with
  | none => simp [hV] at hI
  | some V =>
    simp only [hV, Option.bind_some] at hI
    split_ifs at hI with hden
    set V2 := V.sq S
    set denom := (ScaledInterval.ofInt S 1).sub V2
    set series := siScaleInt 2 ((V.mul S V2).mul S (atanhSeriesSI S V2 m 1))
    set main := (U.mul S V).neg.add series
    set errNum := siDivNat (siScaleInt 2 (V.abs.pow S (2 * m + 3))) (2 * m + 3)
    cases herr : errNum.div? S denom with
    | none => simp [herr] at hI
    | some err =>
      simp only [herr, Option.bind_some, Option.some.injEq] at hI
      subst hI
      set v : ℝ := u / (2 + u)
      obtain ⟨hv_lt, _, hlog, hdiff⟩ := log1p_atanh_setup hgt
      have h2 : (ScaledInterval.ofInt S 2).mem S 2 := by simpa using ScaledInterval.mem_ofInt hS 2
      have h1 : (ScaledInterval.ofInt S 1).mem S 1 := by simpa using ScaledInterval.mem_ofInt hS 1
      have hVmem : V.mem S v := ScaledInterval.mem_div? hS hV hu (ScaledInterval.mem_add h2 hu)
      have hV2mem : V2.mem S (v ^ 2) := ScaledInterval.mem_sq hS hVmem
      have hdenom : denom.mem S (1 - v ^ 2) := ScaledInterval.mem_sub h1 hV2mem
      have hser := mem_atanhSeriesSI hS hV2mem m 1
      have hseriesMem : series.mem S
          (2 * (v * v ^ 2 *
            ∑ k ∈ Finset.range m, (v ^ 2) ^ k / ((2 * (k + 1) + 1 : ℕ) : ℝ))) := by
        simpa using mem_siScaleInt
          (ScaledInterval.mem_mul hS (ScaledInterval.mem_mul hS hVmem hV2mem) hser) 2
      have hmainVal :
          -(u * v) + 2 * (v * v ^ 2 *
            ∑ k ∈ Finset.range m, (v ^ 2) ^ k / ((2 * (k + 1) + 1 : ℕ) : ℝ)) =
          2 * (∑ k ∈ Finset.range (m + 1), v ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)) - u := by
        rw [Finset.sum_range_succ', Finset.mul_sum]
        simp only [mul_zero, zero_add, pow_one, Nat.cast_one, div_one]
        have hsum_eq :
            ∑ k ∈ Finset.range m, v * v ^ 2 * ((v ^ 2) ^ k / ((2 * (k + 1) + 1 : ℕ) : ℝ)) =
            ∑ k ∈ Finset.range m, v ^ (2 * (k + 1) + 1) / ((2 * (k + 1) + 1 : ℕ) : ℝ) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← pow_mul, ← mul_div_assoc]
          congr 1; ring
        rw [hsum_eq]; linarith
      have hmain : main.mem S
          (2 * (∑ k ∈ Finset.range (m + 1), v ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)) - u) := by
        rw [← hmainVal]
        exact ScaledInterval.mem_add (ScaledInterval.mem_neg (ScaledInterval.mem_mul hS hu hVmem))
          hseriesMem
      have herrNum : errNum.mem S (2 * |v| ^ (2 * m + 3) / ((2 * m + 3 : ℕ) : ℝ)) := by
        have hsc : (siScaleInt 2 (V.abs.pow S (2 * m + 3))).mem S (2 * |v| ^ (2 * m + 3)) := by
          simpa using mem_siScaleInt
            (ScaledInterval.mem_pow hS (ScaledInterval.mem_abs hVmem) (2 * m + 3)) 2
        exact mem_siDivNat hS hsc (n := 2 * m + 3) (by omega)
      have herrMem : err.mem S ((2 * |v| ^ (2 * m + 3) / ((2 * m + 3 : ℕ) : ℝ)) / (1 - v ^ 2)) :=
        ScaledInterval.mem_div? hS herr herrNum hdenom
      have hrem := abs_log_div_sub_atanh_le hv_lt (m + 1)
      rw [← hlog, show 2 * (m + 1) + 1 = 2 * m + 3 by omega, abs_le] at hrem
      have hrew :
          Real.log (1 + u) - u -
            (2 * (∑ k ∈ Finset.range (m + 1), v ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ)) - u) =
          Real.log (1 + u) -
            2 * ∑ k ∈ Finset.range (m + 1), v ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) := by ring
      rw [ScaledInterval.mem_mk]
      simp only [Int.cast_sub, Int.cast_add, sub_div, add_div]
      exact ⟨by linarith [hmain.1, herrMem.2, hrem.1, hrew],
        by linarith [hmain.2, herrMem.2, hrem.2, hrew]⟩

/-- Certified scaled-interval enclosure of $\log 2 = \log(1 + 1)$. -/
theorem log_two_mem_SI {S m : ℕ} (hS : 0 < S) {I : ScaledInterval}
    (hI : log1pAtanhSI S m (ScaledInterval.ofInt S 1) = some I) :
    I.mem S (Real.log 2) := by
  have h1 : (ScaledInterval.ofInt S 1).mem S 1 := by simpa using ScaledInterval.mem_ofInt hS 1
  simpa [show (1 : ℝ) + 1 = 2 by norm_num] using
    mem_log1pAtanhSI hS h1 (by norm_num : (-1 : ℝ) < 1) hI

end Papers.arxiv_2610_16010

end
