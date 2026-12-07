module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Inês Aniceto, Paolo Arnaudo, Alex
   Ratcliffe, Michał Spaliński, "Analytic approaches to perturbations of strongly coupled
   Yang-Mills plasma", arXiv:2606.12529 (v2), https://arxiv.org/abs/2606.12529. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_12529.Defs
public import TauCeti.Analysis.Complex.Conformal.Schwarzian
public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Analysis.CylinderFunction.Hankel
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# Exact WKB, Voros Matrices, and Uniform WKB for AdS5 QNMs

Formalization of Section 4 and Appendix D.1–D.2 of `arXiv:2606.12529v2` under standard Lean
axioms: Riccati–Schrödinger equivalence (`riccati_iff_schrodinger`), formal WKB recursion and
parity (`wkbMinus_eq_neg_one_pow_mul_wkbPlus`, `riccati_even_eq_neg_deriv_odd_div`), turning
points and double-pole residues of `scalarV0`, `2 × 2` Stokes/Voros matrices and spiral limit
(`spiral_limit`, `plusConnMat_eq`, `minusConnMat_eq`), uniform WKB Schwarzian transformation
(`uniform_wkb_ode_via_schwarzian`), scaled Bessel `μ = 2` ODEs, Hankel match (`K = I`), and
EQCs `exp(∓α) + exp β + 1 = 0`.

## Source correspondence
- `article.tex` (`arXiv:2606.12529v2`): `\label{riccati}`,
  `\label{quantcondWKBscalar}`.

## Formalization notes
- `\label{minusgraphconnenctionformula}` omits `+` before `i e^β` in `(0, 1)`; `minusConnMat_eq`
  restores `+ I * exp β`.
- Section D.2 writes `H_1^{(2)}` for `H_2^{(1)}`/`H_2^{(2)}` and `-i` on `φ_0^-`;
  `besselPhiPlus`/`besselPhiMinus` use `H_2^{(1)}` and `+I * √π ξ^{1/2} H_2^{(2)}` (`K = I`).
- Section D.2 boundary-condition displays swap plus/minus labels and flip `e^β` signs before
  recovering `e^{-α} + e^β + 1 = 0` and `e^α + e^β + 1 = 0`.
-/

namespace Papers.arxiv_2606_12529

open Complex Filter Topology Matrix
open scoped Real

public section

/-! ### Section 4.1: Riccati ODE and formal WKB recursion -/

/-- Pointwise Riccati equation `S(z)^2 + S'(z) - V(z) = 0`. -/
def IsRiccatiSolution (V S : ℂ → ℂ) (z : ℂ) : Prop := S z ^ 2 + deriv S z - V z = 0
theorem isRiccatiSolution_def :
    IsRiccatiSolution = fun V S z ↦ S z ^ 2 + deriv S z - V z = 0 := by rfl
@[simp] theorem isRiccatiSolution_iff (V S : ℂ → ℂ) (z : ℂ) :
    IsRiccatiSolution V S z ↔ S z ^ 2 + deriv S z - V z = 0 := by rfl

/-- Liouville–Green equivalence: for `ψ = exp F` with `F' = S` near `z` and `S` differentiable
at `z`, `ψ''(z) - V(z) ψ(z) = 0` iff `S` solves Riccati `S^2 + S' - V = 0` at `z`. -/
theorem riccati_iff_schrodinger {F S V ψ : ℂ → ℂ} {z : ℂ}
    (hψ : ∀ᶠ w in 𝓝 z, ψ w = exp (F w)) (hF : ∀ᶠ w in 𝓝 z, HasDerivAt F (S w) w)
    (hS : DifferentiableAt ℂ S z) :
    deriv (deriv ψ) z - V z * ψ z = 0 ↔ IsRiccatiSolution V S z := by
  have hd_ev : deriv ψ =ᶠ[𝓝 z] fun w ↦ S w * exp (F w) := by
    filter_upwards [eventually_eventually_nhds.mpr hψ, hF] with w hwψ hwF
    have hc : HasDerivAt (fun x ↦ exp (F x)) (exp (F w) * S w) w := (hasDerivAt_exp _).comp w hwF
    rw [Filter.EventuallyEq.deriv_eq hwψ, hc.deriv, mul_comm]
  have hd2 : HasDerivAt (fun w ↦ S w * exp (F w))
      (deriv S z * exp (F z) + S z * (exp (F z) * S z)) z :=
    hS.hasDerivAt.mul ((hasDerivAt_exp (F z)).comp z hF.self_of_nhds)
  rw [hd_ev.deriv_eq, hd2.deriv, hψ.self_of_nhds, isRiccatiSolution_iff,
    show deriv S z * exp (F z) + S z * (exp (F z) * S z) - V z * exp (F z) =
      (S z ^ 2 + deriv S z - V z) * exp (F z) by ring,
    mul_eq_zero, or_iff_left (exp_ne_zero (F z))]

private noncomputable def wkbRiccatiStep (V₂ Sneg1 : ℂ → ℂ) (k : ℕ) (S : ℕ → ℂ → ℂ)
    (z : ℂ) : ℂ := match k with
  | 0 => Sneg1 z
  | 1 => -(deriv Sneg1 z) / (2 * Sneg1 z)
  | 2 => -(deriv (S 1) z + S 1 z ^ 2 - V₂ z) / (2 * Sneg1 z)
  | j + 3 => -(deriv (S (j + 2)) z +
      ∑ r ∈ Finset.range (j + 2), S (j + 2 - r) z * S (r + 1) z) / (2 * Sneg1 z)

/-- Perturbative WKB sequence `S_n` indexed by `k = n + 1` (`0 ↦ S_{-1}`, `1 ↦ S_0`, ...). -/
noncomputable def wkbRiccatiSeq (V₂ Sneg1 : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => Sneg1
  | k + 1 => wkbRiccatiStep V₂ Sneg1 (k + 1)
      (fun m ↦ if m < k + 1 then wkbRiccatiSeq V₂ Sneg1 m else 0)

@[simp] theorem wkbRiccatiSeq_zero (V₂ Sneg1 : ℂ → ℂ) (z : ℂ) :
    wkbRiccatiSeq V₂ Sneg1 0 z = Sneg1 z := by rw [wkbRiccatiSeq]
@[simp] theorem wkbRiccatiSeq_one (V₂ Sneg1 : ℂ → ℂ) (z : ℂ) :
    wkbRiccatiSeq V₂ Sneg1 1 z = -(deriv Sneg1 z) / (2 * Sneg1 z) := by
  rw [wkbRiccatiSeq, wkbRiccatiStep]
theorem wkbRiccatiSeq_two (V₂ Sneg1 : ℂ → ℂ) (z : ℂ) : wkbRiccatiSeq V₂ Sneg1 2 z =
    -(deriv (wkbRiccatiSeq V₂ Sneg1 1) z + wkbRiccatiSeq V₂ Sneg1 1 z ^ 2 - V₂ z) /
      (2 * Sneg1 z) := by rw [wkbRiccatiSeq, wkbRiccatiStep]; simp
theorem wkbRiccatiSeq_add_three (V₂ Sneg1 : ℂ → ℂ) (j : ℕ) (z : ℂ) :
    wkbRiccatiSeq V₂ Sneg1 (j + 3) z =
      -(deriv (wkbRiccatiSeq V₂ Sneg1 (j + 2)) z + ∑ r ∈ Finset.range (j + 2),
          wkbRiccatiSeq V₂ Sneg1 (j + 2 - r) z * wkbRiccatiSeq V₂ Sneg1 (r + 1) z) /
        (2 * Sneg1 z) := by
  rw [wkbRiccatiSeq, wkbRiccatiStep]
  have hsum : ∑ r ∈ Finset.range (j + 2),
      (if j + 2 - r < j + 3 then wkbRiccatiSeq V₂ Sneg1 (j + 2 - r) else 0) z *
        (if r + 1 < j + 3 then wkbRiccatiSeq V₂ Sneg1 (r + 1) else 0) z =
      ∑ r ∈ Finset.range (j + 2),
        wkbRiccatiSeq V₂ Sneg1 (j + 2 - r) z * wkbRiccatiSeq V₂ Sneg1 (r + 1) z :=
    Finset.sum_congr rfl fun r hr ↦ by
      rw [Finset.mem_range] at hr
      simp [show r + 1 < j + 3 by omega, show j + 2 - r < j + 3 by omega]
  simp only [Nat.lt_succ_self (j + 2), ↓reduceIte, hsum]

/-- Positive WKB branch `S^+_n` (`k = n + 1`) starting from `+Sneg1`. -/
noncomputable def wkbPlus (V₂ Sneg1 : ℂ → ℂ) (k : ℕ) (z : ℂ) : ℂ :=
  wkbRiccatiSeq V₂ Sneg1 k z
theorem wkbPlus_def : wkbPlus = fun V₂ Sneg1 k z ↦ wkbRiccatiSeq V₂ Sneg1 k z := by rfl
@[simp] theorem wkbPlus_apply (V₂ Sneg1 : ℂ → ℂ) (k : ℕ) (z : ℂ) :
    wkbPlus V₂ Sneg1 k z = wkbRiccatiSeq V₂ Sneg1 k z := by rfl

/-- Negative WKB branch `S^-_n` (`k = n + 1`) starting from `-Sneg1`. -/
noncomputable def wkbMinus (V₂ Sneg1 : ℂ → ℂ) (k : ℕ) (z : ℂ) : ℂ :=
  wkbRiccatiSeq V₂ (-Sneg1) k z
theorem wkbMinus_def : wkbMinus = fun V₂ Sneg1 k z ↦ wkbRiccatiSeq V₂ (-Sneg1) k z := by rfl
@[simp] theorem wkbMinus_apply (V₂ Sneg1 : ℂ → ℂ) (k : ℕ) (z : ℂ) :
    wkbMinus V₂ Sneg1 k z = wkbRiccatiSeq V₂ (-Sneg1) k z := by rfl

/-- Odd combination `S_odd = (S^+ - S^-) / 2` at WKB index `k = n + 1`. -/
noncomputable def wkbOdd (V₂ Sneg1 : ℂ → ℂ) (k : ℕ) (z : ℂ) : ℂ :=
  (wkbPlus V₂ Sneg1 k z - wkbMinus V₂ Sneg1 k z) / 2
theorem wkbOdd_def :
    wkbOdd = fun V₂ Sneg1 k z ↦ (wkbPlus V₂ Sneg1 k z - wkbMinus V₂ Sneg1 k z) / 2 := by rfl
@[simp] theorem wkbOdd_apply (V₂ Sneg1 : ℂ → ℂ) (k : ℕ) (z : ℂ) :
    wkbOdd V₂ Sneg1 k z = (wkbPlus V₂ Sneg1 k z - wkbMinus V₂ Sneg1 k z) / 2 := by rfl

/-- Even combination `S_even = (S^+ + S^-) / 2` at WKB index `k = n + 1`. -/
noncomputable def wkbEven (V₂ Sneg1 : ℂ → ℂ) (k : ℕ) (z : ℂ) : ℂ :=
  (wkbPlus V₂ Sneg1 k z + wkbMinus V₂ Sneg1 k z) / 2
theorem wkbEven_def :
    wkbEven = fun V₂ Sneg1 k z ↦ (wkbPlus V₂ Sneg1 k z + wkbMinus V₂ Sneg1 k z) / 2 := by rfl
@[simp] theorem wkbEven_apply (V₂ Sneg1 : ℂ → ℂ) (k : ℕ) (z : ℂ) :
    wkbEven V₂ Sneg1 k z = (wkbPlus V₂ Sneg1 k z + wkbMinus V₂ Sneg1 k z) / 2 := by rfl

/-- Exact WKB parity: `S^-_{k-1}(z) = (-1)^{k+1} S^+_{k-1}(z)`, i.e., `S^-_n = (-1)^n S^+_n`. -/
theorem wkbMinus_eq_neg_one_pow_mul_wkbPlus (V₂ Sneg1 : ℂ → ℂ) (k : ℕ) (z : ℂ) :
    wkbMinus V₂ Sneg1 k z = (-1 : ℂ) ^ (k + 1) * wkbPlus V₂ Sneg1 k z := by
  induction k using Nat.strong_induction_on generalizing z with
  | ind k ih =>
    rcases k with _ | _ | _ | j
    · simp
    · rw [wkbMinus_apply, wkbPlus_apply, wkbRiccatiSeq_one, wkbRiccatiSeq_one, Pi.neg_apply,
        deriv.neg]; norm_num; ring
    · have h1 : wkbRiccatiSeq V₂ (-Sneg1) 1 = wkbRiccatiSeq V₂ Sneg1 1 :=
        funext fun w ↦ by simpa using ih 1 (by decide) w
      rw [wkbMinus_apply, wkbPlus_apply, wkbRiccatiSeq_two, wkbRiccatiSeq_two, Pi.neg_apply, h1]
      norm_num; ring
    · have hf : ∀ m < j + 3, wkbRiccatiSeq V₂ (-Sneg1) m =
          fun w ↦ (-1 : ℂ) ^ (m + 1) * wkbRiccatiSeq V₂ Sneg1 m w :=
        fun m hm ↦ funext fun w ↦ by simpa using ih m hm w
      have hderiv : deriv (wkbRiccatiSeq V₂ (-Sneg1) (j + 2)) z =
          (-1 : ℂ) ^ (j + 3) * deriv (wkbRiccatiSeq V₂ Sneg1 (j + 2)) z := by
        rw [hf (j + 2) (Nat.lt_succ_self _), deriv_const_mul_field']
      have hsum : ∑ r ∈ Finset.range (j + 2),
            wkbRiccatiSeq V₂ (-Sneg1) (j + 2 - r) z * wkbRiccatiSeq V₂ (-Sneg1) (r + 1) z =
          (-1 : ℂ) ^ (j + 3) * ∑ r ∈ Finset.range (j + 2),
            wkbRiccatiSeq V₂ Sneg1 (j + 2 - r) z * wkbRiccatiSeq V₂ Sneg1 (r + 1) z := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Finset.mem_range] at hr; rw [hf (j + 2 - r) (by omega), hf (r + 1) (by omega)]
        have hexp : (-1 : ℂ) ^ (j + 2 - r + 1) * (-1 : ℂ) ^ (r + 1 + 1) = (-1 : ℂ) ^ (j + 3) := by
          rw [← pow_add, show j + 2 - r + 1 + (r + 1 + 1) = j + 3 + 2 by omega, pow_add]; norm_num
        dsimp only; linear_combination
          wkbRiccatiSeq V₂ Sneg1 (j + 2 - r) z * wkbRiccatiSeq V₂ Sneg1 (r + 1) z * hexp
      rw [wkbMinus_apply, wkbPlus_apply, wkbRiccatiSeq_add_three, wkbRiccatiSeq_add_three,
        Pi.neg_apply, hderiv, hsum, ← mul_add, pow_succ]; ring

/-- At odd WKB orders (`n = 2m - 1`, `k = 2m`), `S_odd` equals `S^+`. -/
theorem wkbOdd_even_idx (V₂ Sneg1 : ℂ → ℂ) (m : ℕ) (z : ℂ) :
    wkbOdd V₂ Sneg1 (2 * m) z = wkbPlus V₂ Sneg1 (2 * m) z := by
  rw [wkbOdd_apply, wkbMinus_eq_neg_one_pow_mul_wkbPlus, pow_succ, pow_mul]; norm_num

/-- At even WKB orders (`n = 2m`, `k = 2m + 1`), `S_odd` vanishes identically. -/
theorem wkbOdd_odd_idx (V₂ Sneg1 : ℂ → ℂ) (m : ℕ) (z : ℂ) : wkbOdd V₂ Sneg1 (2 * m + 1) z = 0 := by
  rw [wkbOdd_apply, wkbMinus_eq_neg_one_pow_mul_wkbPlus,
    show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul]; norm_num

/-- At odd WKB orders (`n = 2m - 1`, `k = 2m`), `S_even` vanishes identically. -/
theorem wkbEven_even_idx (V₂ Sneg1 : ℂ → ℂ) (m : ℕ) (z : ℂ) : wkbEven V₂ Sneg1 (2 * m) z = 0 := by
  rw [wkbEven_apply, wkbMinus_eq_neg_one_pow_mul_wkbPlus, pow_succ, pow_mul]; norm_num

/-- At even WKB orders (`n = 2m`, `k = 2m + 1`), `S_even` equals `S^+`. -/
theorem wkbEven_odd_idx (V₂ Sneg1 : ℂ → ℂ) (m : ℕ) (z : ℂ) :
    wkbEven V₂ Sneg1 (2 * m + 1) z = wkbPlus V₂ Sneg1 (2 * m + 1) z := by
  rw [wkbEven_apply, wkbMinus_eq_neg_one_pow_mul_wkbPlus,
    show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul]; norm_num

/-- Pointwise Riccati parity identity `S_even = -S_odd' / (2 S_odd)`. -/
theorem riccati_even_eq_neg_deriv_odd_div {V Splus Sminus : ℂ → ℂ} {z : ℂ}
    (hplus_d : DifferentiableAt ℂ Splus z) (hminus_d : DifferentiableAt ℂ Sminus z)
    (hplus : IsRiccatiSolution V Splus z) (hminus : IsRiccatiSolution V Sminus z)
    (hodd : (Splus z - Sminus z) / 2 ≠ 0) : (Splus z + Sminus z) / 2 =
      -(deriv (fun w ↦ (Splus w - Sminus w) / 2) z) / (2 * ((Splus z - Sminus z) / 2)) := by
  rw [isRiccatiSolution_iff] at hplus hminus
  have hd : deriv (fun w ↦ (Splus w - Sminus w) / 2) z = (deriv Splus z - deriv Sminus z) / 2 :=
    ((hplus_d.hasDerivAt.sub hminus_d.hasDerivAt).div_const 2).deriv
  have hpm : Splus z - Sminus z ≠ 0 := fun h ↦ hodd (by rw [h, zero_div])
  rw [hd]; field_simp [hodd, hpm]; linear_combination hplus - hminus

/-- Logarithmic-derivative form `S_even = -(1 / 2) * logDeriv S_odd`. -/
theorem riccati_even_eq_neg_half_logDeriv_odd {V Splus Sminus : ℂ → ℂ} {z : ℂ}
    (hplus_d : DifferentiableAt ℂ Splus z) (hminus_d : DifferentiableAt ℂ Sminus z)
    (hplus : IsRiccatiSolution V Splus z) (hminus : IsRiccatiSolution V Sminus z)
    (hodd : (Splus z - Sminus z) / 2 ≠ 0) : (Splus z + Sminus z) / 2 =
      -(1 / 2 : ℂ) * logDeriv (fun w ↦ (Splus w - Sminus w) / 2) z := by
  rw [riccati_even_eq_neg_deriv_odd_div hplus_d hminus_d hplus hminus hodd, logDeriv_apply]
  field_simp [hodd]

/-! ### Section 4.2–4.3 & Appendix D.1: Turning points, residues, Voros matrices & spiral -/

private lemma one_sub_sq_ne_zero {z : ℂ} (hz1 : z ≠ 1) (hz1' : z ≠ -1) : 1 - z ^ 2 ≠ 0 :=
  fun h ↦ (mul_eq_zero.mp (by linear_combination h : (1 - z) * (1 + z) = 0)).elim
    (fun h1 ↦ hz1 (sub_eq_zero.mp h1).symm) (fun h2 ↦ hz1' (eq_neg_of_add_eq_zero_right h2))

/-- Away from `0, ±1`, zeros of `scalarV0 s z` are the turning points `1 - s^2 - z^2 = 0`. -/
theorem scalarV0_eq_zero_iff {s z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hz1' : z ≠ -1) :
    scalarV0 s z = 0 ↔ 1 - s ^ 2 - z ^ 2 = 0 := by
  rw [scalarV0_apply, div_eq_zero_iff, or_iff_left
    (mul_ne_zero (mul_ne_zero (by norm_num) hz0) (pow_ne_zero 2 (one_sub_sq_ne_zero hz1 hz1')))]

/-- At a turning point `a ≠ 0, ±1`, `V_0'(a) = -1 / (2 (1 - a^2)^2)` (simple turning point). -/
theorem deriv_scalarV0_at_turning {s a : ℂ} (ha0 : a ≠ 0) (ha1 : a ≠ 1) (ha1' : a ≠ -1)
    (hturn : 1 - s ^ 2 - a ^ 2 = 0) : deriv (scalarV0 s) a = -1 / (2 * (1 - a ^ 2) ^ 2) := by
  have h1a := one_sub_sq_ne_zero ha1 ha1'
  have hden : 4 * a * (1 - a ^ 2) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) ha0) (pow_ne_zero 2 h1a)
  have hnum : HasDerivAt (fun z : ℂ ↦ 1 - s ^ 2 - z ^ 2) (-2 * a) a :=
    ((hasDerivAt_const a (1 - s ^ 2)).sub (hasDerivAt_pow 2 a)).congr_deriv (by norm_num)
  have hd1 : HasDerivAt (fun z : ℂ ↦ 1 - z ^ 2) (-2 * a) a :=
    ((hasDerivAt_const a (1 : ℂ)).sub (hasDerivAt_pow 2 a)).congr_deriv (by norm_num)
  have hd2 : HasDerivAt (fun z : ℂ ↦ (1 - z ^ 2) ^ 2) (2 * (1 - a ^ 2) * (-2 * a)) a :=
    (hd1.pow 2).congr_deriv (by norm_num)
  have h4 : HasDerivAt (fun z : ℂ ↦ 4 * z) 4 a := by
    simpa using (hasDerivAt_id' a).const_mul (4 : ℂ)
  have hden_d : HasDerivAt (fun z : ℂ ↦ 4 * z * (1 - z ^ 2) ^ 2)
      (4 * (1 - a ^ 2) ^ 2 + 4 * a * (2 * (1 - a ^ 2) * (-2 * a))) a := h4.mul hd2
  have hq := (hnum.div hden_d hden).congr_of_eventuallyEq (Eventually.of_forall (scalarV0_apply s))
  rw [hq.deriv, hturn]; field_simp [ha0, h1a]; ring

/-- Exact real and imaginary parts of `1 - s^2` under `s = 1 + ε (s_r + i s_i)`. -/
theorem one_sub_sq_re_im_eq (ε s_r s_i : ℝ) :
    let s : ℂ := 1 + (ε : ℂ) * ((s_r : ℂ) + I * (s_i : ℂ))
    (1 - s ^ 2).re = -2 * ε * s_r + ε ^ 2 * (s_i ^ 2 - s_r ^ 2) ∧
      (1 - s ^ 2).im = -2 * ε * s_i - 2 * ε ^ 2 * s_r * s_i := by
  intro s
  have hre : s.re = 1 + ε * s_r := by simp [s]
  have him : s.im = ε * s_i := by simp [s]
  rw [sub_re, one_re, sq, mul_re, ← sq, ← sq, sub_im, one_im, zero_sub, sq, mul_im, hre, him]
  exact ⟨by ring, by ring⟩

/-- Sector signs for `s = 1 + ε (s_r + i s_i)`: `Re(1 - s^2) < 0`, `Im(1 - s^2) > 0`, and
`arg(1 - s^2) ∈ (π/2, π)` when `0 < ε`, `0 < s_r`, `s_i < 0`, `ε (s_i^2 - s_r^2) < 2 s_r`. -/
theorem one_sub_sq_sector_signs (ε s_r s_i : ℝ) (hε : 0 < ε) (hsr : 0 < s_r) (hsi : s_i < 0)
    (hsmall : ε * (s_i ^ 2 - s_r ^ 2) < 2 * s_r) :
    let s : ℂ := 1 + (ε : ℂ) * ((s_r : ℂ) + I * (s_i : ℂ))
    (1 - s ^ 2).re < 0 ∧ 0 < (1 - s ^ 2).im ∧
      Real.pi / 2 < (1 - s ^ 2).arg ∧ (1 - s ^ 2).arg < Real.pi := by
  intro s
  obtain ⟨hre_eq, him_eq⟩ := one_sub_sq_re_im_eq ε s_r s_i
  have hre : (1 - s ^ 2).re < 0 := by
    rw [hre_eq, show -2 * ε * s_r + ε ^ 2 * (s_i ^ 2 - s_r ^ 2) =
      ε * (ε * (s_i ^ 2 - s_r ^ 2) - 2 * s_r) by ring]
    exact mul_neg_of_pos_of_neg hε (sub_neg.mpr hsmall)
  have him : 0 < (1 - s ^ 2).im := by
    rw [him_eq, show -2 * ε * s_i - 2 * ε ^ 2 * s_r * s_i =
      2 * ε * (-s_i) * (1 + ε * s_r) by ring]
    have : 0 < -s_i := neg_pos.mpr hsi; positivity
  have hne : 1 - s ^ 2 ≠ 0 := fun h ↦ by simp [h] at him
  have hsin : 0 < Real.sin (1 - s ^ 2).arg := by
    rw [Complex.sin_arg]; exact div_pos him (norm_pos_iff.mpr hne)
  have hcos : Real.cos (1 - s ^ 2).arg < 0 := by
    rw [Complex.cos_arg hne]; exact div_neg_of_neg_of_pos hre (norm_pos_iff.mpr hne)
  have hlt_pi : (1 - s ^ 2).arg < Real.pi := by
    by_contra hge
    rw [le_antisymm (Complex.arg_le_pi _) (not_lt.mp hge), Real.sin_pi] at hsin
    exact lt_irrefl 0 hsin
  have hgt_pi2 : Real.pi / 2 < (1 - s ^ 2).arg := by
    have hpos : 0 < (1 - s ^ 2).arg := by
      by_contra hle
      linarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.mp hle) (Complex.neg_pi_lt_arg _).le]
    by_contra hle
    linarith [Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], not_lt.mp hle⟩]
  exact ⟨hre, him, hgt_pi2, hlt_pi⟩

/-- Filter version for `ε → 0^+`: eventually `Re(1 - s^2) < 0` and `Im(1 - s^2) > 0`. -/
theorem one_sub_sq_eventually_sector_signs {s_r s_i : ℝ} (hsr : 0 < s_r) (hsi : s_i < 0) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let s : ℂ := 1 + (ε : ℂ) * ((s_r : ℂ) + I * (s_i : ℂ))
      (1 - s ^ 2).re < 0 ∧ 0 < (1 - s ^ 2).im := by
  have hlim : Tendsto (fun ε : ℝ ↦ ε * (s_i ^ 2 - s_r ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((by fun_prop : Continuous fun ε : ℝ ↦ ε * (s_i ^ 2 - s_r ^ 2)).tendsto
      0).mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin,
    hlim.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < 2 * s_r))] with ε (hε : 0 < ε) hsmall
  exact ⟨(one_sub_sq_sector_signs ε s_r s_i hε hsr hsi hsmall).1,
    (one_sub_sq_sector_signs ε s_r s_i hε hsr hsi hsmall).2.1⟩

/-- Double-pole leading coefficient at `z = 1`: `(z - 1)^2 V_0(z) → -s^2 / 16 = (i s / 4)^2`. -/
theorem tendsto_sub_one_sq_mul_scalarV0 (s : ℂ) :
    Tendsto (fun z : ℂ ↦ (z - 1) ^ 2 * scalarV0 s z) (𝓝[≠] 1) (𝓝 (-s ^ 2 / 16)) := by
  have hlim : Tendsto (fun z : ℂ ↦ (1 - s ^ 2 - z ^ 2) / (4 * z * (z + 1) ^ 2))
      (𝓝[≠] 1) (𝓝 (-s ^ 2 / 16)) := by
    rw [show -s ^ 2 / 16 = (1 - s ^ 2 - (1 : ℂ) ^ 2) / (4 * 1 * (1 + 1) ^ 2) by ring]
    exact (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)).continuousWithinAt.tendsto
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ne.mem_nhds one_ne_zero),
    nhdsWithin_le_nhds (isOpen_ne.mem_nhds (by norm_num : (1 : ℂ) ≠ -1))] with z hz1 hz0 hzm1
  have hzp1 : z + 1 ≠ 0 := fun h ↦ hzm1 (eq_neg_of_add_eq_zero_left h)
  rw [scalarV0_apply, show 1 - z ^ 2 = -(z - 1) * (z + 1) by ring]
  field_simp [hz0, sub_ne_zero.mpr hz1, hzp1]

/-- Double-pole leading coefficient at `z = -1`: `(z + 1)^2 V_0(z) → s^2 / 16 = (s / 4)^2`. -/
theorem tendsto_add_one_sq_mul_scalarV0 (s : ℂ) :
    Tendsto (fun z : ℂ ↦ (z + 1) ^ 2 * scalarV0 s z) (𝓝[≠] (-1)) (𝓝 (s ^ 2 / 16)) := by
  have hlim : Tendsto (fun z : ℂ ↦ (1 - s ^ 2 - z ^ 2) / (4 * z * (z - 1) ^ 2))
      (𝓝[≠] (-1)) (𝓝 (s ^ 2 / 16)) := by
    rw [show s ^ 2 / 16 = (1 - s ^ 2 - (-1 : ℂ) ^ 2) / (4 * (-1) * (-1 - 1) ^ 2) by ring]
    exact (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)).continuousWithinAt.tendsto
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (isOpen_ne.mem_nhds (by norm_num : (-1 : ℂ) ≠ 0)),
    nhdsWithin_le_nhds (isOpen_ne.mem_nhds (by norm_num : (-1 : ℂ) ≠ 1))] with z hzm1 hz0 hz1
  have hzp1 : z + 1 ≠ 0 := fun h ↦ hzm1 (eq_neg_of_add_eq_zero_left h)
  rw [scalarV0_apply, show 1 - z ^ 2 = -(z - 1) * (z + 1) by ring]
  field_simp [hz0, hzp1, sub_ne_zero.mpr hz1]

/-- Residue signs at `z = 1` (`i q s / 4`) and `z = -1` (`q s / 4`) under `q > 0`, `Re s > 0`,
`Im s < 0`. -/
theorem double_pole_residue_signs {q : ℝ} {s : ℂ} (hq : 0 < q) (hre : 0 < s.re) (him : s.im < 0) :
    (I * (q : ℂ) * s / 4).re = -(q / 4) * s.im ∧ ((q : ℂ) * s / 4).re = (q / 4) * s.re ∧
      0 < (I * (q : ℂ) * s / 4).re ∧ 0 < ((q : ℂ) * s / 4).re := by
  have h1 : (I * (q : ℂ) * s / 4).re = -(q / 4) * s.im := by
    rw [show I * (q : ℂ) * s / 4 = (((q / 4 : ℝ) : ℂ) * I) * s by push_cast; ring]; simp [mul_comm]
  have h2 : ((q : ℂ) * s / 4).re = (q / 4) * s.re := by
    rw [show (q : ℂ) * s / 4 = ((q / 4 : ℝ) : ℂ) * s by push_cast; ring]; simp
  exact ⟨h1, h2, h1 ▸ by nlinarith, h2 ▸ by nlinarith⟩

/-- Upper-triangular Stokes matrix `[[1, c], [0, 1]]` for crossing a positive Stokes line. -/
noncomputable def stokesPosMat (c : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, c], ![0, 1]]
theorem stokesPosMat_def : stokesPosMat = fun c ↦ Matrix.of ![![1, c], ![0, 1]] := by rfl
@[simp] theorem stokesPosMat_apply (c : ℂ) (i j : Fin 2) :
    stokesPosMat c i j = ![![1, c], ![0, 1]] i j := by rfl

/-- Lower-triangular Stokes matrix `[[1, 0], [c, 1]]` for crossing a negative Stokes line. -/
noncomputable def stokesNegMat (c : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![c, 1]]
theorem stokesNegMat_def : stokesNegMat = fun c ↦ Matrix.of ![![1, 0], ![c, 1]] := by rfl
@[simp] theorem stokesNegMat_apply (c : ℂ) (i j : Fin 2) :
    stokesNegMat c i j = ![![1, 0], ![c, 1]] i j := by rfl

/-- Diagonal Voros normalization-change matrix `diag(exp(P / 2), exp(-P / 2))`. -/
noncomputable def normMat (P : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![exp (P / 2), 0], ![0, exp (-P / 2)]]
theorem normMat_def :
    normMat = fun P ↦ Matrix.of ![![exp (P / 2), 0], ![0, exp (-P / 2)]] := by rfl
@[simp] theorem normMat_apply (P : ℂ) (i j : Fin 2) :
    normMat P i j = ![![exp (P / 2), 0], ![0, exp (-P / 2)]] i j := by rfl

@[simp] theorem stokesPosMat_zero : stokesPosMat 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp] theorem stokesNegMat_zero : stokesNegMat 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp] theorem normMat_zero : normMat 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
@[simp] theorem stokesPosMat_mul (a b : ℂ) :
    stokesPosMat a * stokesPosMat b = stokesPosMat (a + b) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]
@[simp] theorem stokesNegMat_mul (a b : ℂ) :
    stokesNegMat a * stokesNegMat b = stokesNegMat (a + b) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]
@[simp] theorem normMat_mul (P Q : ℂ) : normMat P * normMat Q = normMat (P + Q) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, ← exp_add, add_div, neg_add_rev, add_comm]

/-- Conjugation of `stokesPosMat c` by `normMat P` scales the off-diagonal entry by `exp P`. -/
theorem normMat_conj_stokesPosMat (P c : ℂ) :
    normMat P * stokesPosMat c * normMat (-P) = stokesPosMat (c * exp P) := by
  have h01 : exp (P / 2) * c * exp (P / 2) = c * exp P := by
    rw [mul_comm (exp (P / 2)), mul_assoc, ← exp_add, add_halves]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, neg_div, ← exp_add, h01]

/-- Conjugation of `stokesNegMat c` by `normMat P` scales the off-diagonal entry by `exp (-P)`. -/
theorem normMat_conj_stokesNegMat (P c : ℂ) :
    normMat P * stokesNegMat c * normMat (-P) = stokesNegMat (c * exp (-P)) := by
  have h10 : exp (-(P / 2)) * c * exp (-(P / 2)) = c * exp (-P) := by
    rw [mul_comm (exp (-(P / 2))), mul_assoc, ← exp_add, show -(P / 2) + -(P / 2) = -P by ring]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, neg_div, ← exp_add, h10]

/-- Plus-graph first jump `D_1 → D_2`: `stokesNegMat (-i exp β)`. -/
theorem plus_first_jump (β : ℂ) :
    normMat (-β) * stokesNegMat (-I) * normMat β = stokesNegMat (-I * exp β) := by
  simpa using normMat_conj_stokesNegMat (-β) (-I)

/-- Minus-graph first jump `C_1 → C_2`: `stokesPosMat (i exp β)`. -/
theorem minus_first_jump (β : ℂ) :
    normMat β * stokesPosMat I * normMat (-β) = stokesPosMat (I * exp β) := by
  simpa using normMat_conj_stokesPosMat β I

/-- Common second jump `D_2 → D_3` / `C_2 → C_3`: `stokesNegMat (-i exp (-α - π q s))`. -/
theorem second_jump (α q s : ℂ) :
    normMat (α + Real.pi * q * s) * stokesNegMat (-I) * normMat (-(α + Real.pi * q * s)) =
      stokesNegMat (-I * exp (-α - Real.pi * q * s)) := by
  rw [normMat_conj_stokesNegMat, show -(α + Real.pi * q * s) = -α - Real.pi * q * s by ring]

/-- Single `m`-th crossing in the infinite spiral around `z = 1` (`m : ℕ`). -/
noncomputable def spiralStep (α q s : ℂ) (m : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  stokesPosMat (I * exp (α - (m : ℂ) * Real.pi * q * s))
theorem spiralStep_def : spiralStep = fun α q s (m : ℕ) ↦
    stokesPosMat (I * exp (α - (m : ℂ) * Real.pi * q * s)) := by rfl
@[simp] theorem spiralStep_apply (α q s : ℂ) (m : ℕ) (i j : Fin 2) : spiralStep α q s m i j =
    stokesPosMat (I * exp (α - (m : ℂ) * Real.pi * q * s)) i j := by rfl

theorem spiralStep_eq_conj (α q s : ℂ) (m : ℕ) :
    normMat (α - (m : ℂ) * Real.pi * q * s) * stokesPosMat I *
        normMat (-(α - (m : ℂ) * Real.pi * q * s)) = spiralStep α q s m := by
  rw [normMat_conj_stokesPosMat]; rfl

/-- Exact `n`-step finite spiral product as a geometric partial sum. -/
theorem spiral_partial_prod (α q s : ℂ) (n : ℕ) : ((List.range n).map (spiralStep α q s)).prod =
    stokesPosMat (I * exp α * ∑ m ∈ Finset.range n, (exp (-Real.pi * q * s)) ^ m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton, ih, spiralStep_def, stokesPosMat_mul, Finset.sum_range_succ, mul_add]
    congr 2; rw [← exp_nat_mul, mul_assoc I, ← exp_add]; congr 2; ring

/-- Decay condition `‖exp(-π q s)‖ < 1` when `(q * s).re > 0`. -/
theorem norm_exp_neg_pi_mul_lt_one {q s : ℂ} (hqs : 0 < (q * s).re) :
    ‖exp (-Real.pi * q * s)‖ < 1 := by
  rw [Complex.norm_exp, show (-Real.pi * q * s).re = -Real.pi * (q * s).re by
    rw [mul_assoc, show -((Real.pi : ℂ)) * (q * s) = ((-Real.pi : ℝ) : ℂ) * (q * s) by
      push_cast; ring]; simp, Real.exp_lt_one_iff]
  nlinarith [Real.pi_pos]

/-- Entrywise convergence of the infinite spiral product as `n → ∞` when `Re(q s) > 0`. -/
theorem spiral_limit {α q s : ℂ} (hqs : 0 < (q * s).re) (i j : Fin 2) :
    Tendsto (fun n ↦ (((List.range n).map (spiralStep α q s)).prod) i j) atTop
      (𝓝 (stokesPosMat (I * exp α * (1 - exp (-Real.pi * q * s))⁻¹) i j)) := by
  have hlim := (hasSum_geometric_of_norm_lt_one
    (norm_exp_neg_pi_mul_lt_one hqs)).tendsto_sum_nat.const_mul (I * exp α)
  simp only [neg_mul] at hlim
  simp_rw [spiral_partial_prod]; fin_cases i <;> fin_cases j <;> simp [hlim]

/-- Full `2 × 2` connection matrix for the plus Stokes graph (`D_1 → D_∞`). -/
noncomputable def plusConnMat (α β q s : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  stokesNegMat (-I * exp β) * stokesNegMat (-I * exp (-α - Real.pi * q * s)) *
    stokesPosMat (I * exp α * (1 - exp (-Real.pi * q * s))⁻¹)
theorem plusConnMat_def : plusConnMat = fun α β q s ↦
    stokesNegMat (-I * exp β) * stokesNegMat (-I * exp (-α - Real.pi * q * s)) *
      stokesPosMat (I * exp α * (1 - exp (-Real.pi * q * s))⁻¹) := by rfl
@[simp] theorem plusConnMat_apply (α β q s : ℂ) (i j : Fin 2) : plusConnMat α β q s i j =
    (stokesNegMat (-I * exp β) * stokesNegMat (-I * exp (-α - Real.pi * q * s)) *
      stokesPosMat (I * exp α * (1 - exp (-Real.pi * q * s))⁻¹)) i j := by rfl

/-- Explicit `2 × 2` entries of `plusConnMat`. -/
theorem plusConnMat_eq (α β q s : ℂ) : plusConnMat α β q s =
    Matrix.of ![![1, I * exp α * (1 - exp (-Real.pi * q * s))⁻¹],
      ![-I * (exp β + exp (-α - Real.pi * q * s)),
        (1 - exp (-Real.pi * q * s))⁻¹ * (exp (α + β) + exp (-Real.pi * q * s)) + 1]] := by
  have h1 : exp β * exp α = exp (α + β) := by rw [exp_add, mul_comm]
  have h2 : exp (-α - Real.pi * q * s) * exp α = exp (-(Real.pi * q * s)) := by
    rw [← exp_add]; congr 1; ring
  have hI : -I * I = (1 : ℂ) := by linear_combination -I_sq
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, plusConnMat_apply, neg_mul,
      stokesNegMat_mul, Matrix.mul_apply, stokesNegMat_apply, Nat.succ_eq_add_one, Nat.reduceAdd,
      Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero, stokesPosMat_apply,
      Fin.sum_univ_two, mul_one, one_mul, Matrix.cons_val_one, mul_zero, add_zero,
      Matrix.of_apply]
  · ring
  · set e := exp (-(Real.pi * q * s))
    linear_combination (1 - e)⁻¹ * (exp β + exp (-α - Real.pi * q * s)) * exp α * hI +
      (1 - e)⁻¹ * (h1 + h2)

/-- Full `2 × 2` connection matrix for the minus Stokes graph (`C_1 → C_∞`). -/
noncomputable def minusConnMat (α β q s : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  stokesPosMat (I * exp β) * stokesNegMat (-I * exp (-α - Real.pi * q * s)) *
    stokesPosMat (I * exp α * (1 - exp (-Real.pi * q * s))⁻¹)
theorem minusConnMat_def : minusConnMat = fun α β q s ↦
    stokesPosMat (I * exp β) * stokesNegMat (-I * exp (-α - Real.pi * q * s)) *
      stokesPosMat (I * exp α * (1 - exp (-Real.pi * q * s))⁻¹) := by rfl
@[simp] theorem minusConnMat_apply (α β q s : ℂ) (i j : Fin 2) : minusConnMat α β q s i j =
    (stokesPosMat (I * exp β) * stokesNegMat (-I * exp (-α - Real.pi * q * s)) *
      stokesPosMat (I * exp α * (1 - exp (-Real.pi * q * s))⁻¹)) i j := by rfl

/-- Explicit `2 × 2` entries of `minusConnMat` (restoring `+` before `I * exp β` in `(0, 1)`). -/
theorem minusConnMat_eq (α β q s : ℂ) : minusConnMat α β q s =
    Matrix.of ![![1 + exp (β - α - Real.pi * q * s),
        I * (1 - exp (-Real.pi * q * s))⁻¹ * (exp α + exp (β - Real.pi * q * s)) + I * exp β],
      ![-I * exp (-α - Real.pi * q * s),
        exp (-Real.pi * q * s) * (1 - exp (-Real.pi * q * s))⁻¹ + 1]] := by
  have hI : -I * I = (1 : ℂ) := by linear_combination -I_sq
  have h1 : exp β * exp (-α - Real.pi * q * s) = exp (β - α - Real.pi * q * s) := by
    rw [← exp_add]; congr 1; ring
  have h2 : exp (β - α - Real.pi * q * s) * exp α = exp (β - Real.pi * q * s) := by
    rw [← exp_add]; congr 1; ring
  have h3 : exp (-α - Real.pi * q * s) * exp α = exp (-(Real.pi * q * s)) := by
    rw [← exp_add]; congr 1; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, minusConnMat_apply, neg_mul,
      Matrix.mul_apply, stokesPosMat_apply, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val',
      Matrix.cons_val_fin_one, Matrix.cons_val_zero, stokesNegMat_apply, Fin.sum_univ_two, one_mul,
      Matrix.cons_val_one, mul_neg, mul_one, zero_add, mul_zero, add_zero, Matrix.of_apply,
      add_right_inj]
  · linear_combination exp β * exp (-α - Real.pi * q * s) * hI + h1
  · set e := exp (-(Real.pi * q * s))
    linear_combination exp β * exp (-α - Real.pi * q * s) * (I * exp α * (1 - e)⁻¹) * hI +
      I * exp α * (1 - e)⁻¹ * h1 + I * (1 - e)⁻¹ * h2
  · set e := exp (-(Real.pi * q * s))
    linear_combination exp (-α - Real.pi * q * s) * exp α * (1 - e)⁻¹ * hI + (1 - e)⁻¹ * h3

/-! ### Appendix D.2: Uniform WKB Schwarzian, Bessel `μ = 2`, Hankel match & EQCs -/

/-- Uniform WKB change of variable `ψ(w) = φ(ξ(w)) / g(w)` where `g^2 = ξ'` locally near `z`:
`ψ''(z) - V(z) ψ(z) = ((ξ'(z))^2 / g(z)) (φ''(ξ(z)) - W(ξ(z)) φ(ξ(z)))` whenever
`V(z) = (ξ'(z))^2 W(ξ(z)) - (1 / 2) {ξ, z}`. -/
theorem uniform_wkb_ode_via_schwarzian {ξ φ g W V : ℂ → ℂ} {z : ℂ}
    (hξ : AnalyticAt ℂ ξ z) (hφ : AnalyticAt ℂ φ (ξ z))
    (hg_cont : ContinuousAt g z) (hg_sq : ∀ᶠ w in 𝓝 z, g w ^ 2 = deriv ξ w) (hgz : g z ≠ 0)
    (hV : V z = deriv ξ z ^ 2 * W (ξ z) - (1 / 2 : ℂ) * TauCeti.schwarzian ξ z) :
    let ψ : ℂ → ℂ := fun w ↦ φ (ξ w) / g w
    deriv (deriv ψ) z - V z * ψ z =
      (deriv ξ z ^ 2 / g z) * (deriv (deriv φ) (ξ z) - W (ξ z) * φ (ξ z)) := by
  intro ψ
  have hξ_d : deriv ξ z = g z ^ 2 := (hg_sq.self_of_nhds).symm
  have hξ_ne : deriv ξ z ≠ 0 := hξ_d ▸ pow_ne_zero 2 hgz
  let s : ℂ → ℂ := fun w ↦ g z * (deriv ξ w / deriv ξ z) ^ (1 / 2 : ℂ)
  have hs_ev : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ s w ∧ s w ^ 2 = deriv ξ w := by
    have hopen : ∀ᶠ w in 𝓝 z, deriv ξ w / deriv ξ z ∈ slitPlane :=
      (hξ.deriv.continuousAt.div_const (deriv ξ z)).preimage_mem_nhds
        (isOpen_slitPlane.mem_nhds (by simp [div_self hξ_ne]))
    filter_upwards [hξ.deriv.eventually_analyticAt, hopen] with w hwξ hw_slit
    refine ⟨((hwξ.differentiableAt.hasDerivAt.div_const (deriv ξ z)).cpow_const
      (mem_slitPlane_iff.mp hw_slit)).const_mul (g z) |>.differentiableAt, ?_⟩
    dsimp only [s]
    rw [mul_pow, sq ((_ : ℂ) ^ (1 / 2 : ℂ)), ← cpow_add _ _ (slitPlane_ne_zero hw_slit),
      add_halves, cpow_one, ← hξ_d]
    field_simp [hξ_ne]
  have hs_z : s z = g z := by simp [s, div_self hξ_ne]
  have hgs : g =ᶠ[𝓝 z] s := by
    have hbg := hg_cont.tendsto (Metric.ball_mem_nhds (g z) (half_pos (norm_pos_iff.mpr hgz)))
    have hbs := hs_ev.self_of_nhds.1.continuousAt.tendsto
      (hs_z.symm ▸ Metric.ball_mem_nhds (g z) (half_pos (norm_pos_iff.mpr hgz)))
    filter_upwards [hg_sq, hs_ev, hbg, hbs] with w hwg hws hdg hds
    rcases mul_eq_zero.mp (by linear_combination hwg.trans hws.2.symm :
        (g w - s w) * (g w + s w) = 0) with h1 | h2
    · exact sub_eq_zero.mp h1
    · exfalso
      have htri : ‖2 * g z‖ ≤ ‖(g w - g z) + (s w - g z)‖ + ‖g w + s w‖ := by
        rw [show 2 * g z = (g w + s w) - ((g w - g z) + (s w - g z)) by ring]
        exact (norm_sub_le _ _).trans (by rw [add_comm])
      rw [h2, norm_zero, add_zero, norm_mul, Complex.norm_ofNat] at htri
      rw [Set.mem_preimage, Metric.mem_ball, dist_eq_norm] at hdg hds; rw [hs_z] at hds
      linarith [norm_add_le (g w - g z) (s w - g z), norm_pos_iff.mpr hgz]
  let h : ℂ → ℂ := fun w ↦ (g w)⁻¹
  have hh_ne : ∀ᶠ w in 𝓝 z, g w ≠ 0 := hg_cont.eventually_ne hgz
  have hh_diff : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ h w := by
    filter_upwards [hs_ev.eventually_nhds, eventually_eventually_nhds.mpr hgs, hh_ne]
      with w hsw hgw hne
    exact (hsw.self_of_nhds.1.congr_of_eventuallyEq hgw).inv hne
  have hh_sq : ∀ᶠ w in 𝓝 z, h w ^ 2 * deriv ξ w = 1 := by
    filter_upwards [hg_sq, hh_ne] with w hgw hne; simp only [h, inv_pow, ← hgw]; field_simp [hne]
  have hξ2_eq : iteratedDeriv 2 ξ = deriv (deriv ξ) := by
    funext w; rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hh_d1_ev : ∀ᶠ w in 𝓝 z, 2 * deriv h w * deriv ξ w + h w * iteratedDeriv 2 ξ w = 0 := by
    have hdc : ∀ᶠ w in 𝓝 z, HasDerivAt (fun u ↦ h u ^ 2 * deriv ξ u) 0 w := by
      filter_upwards [eventually_eventually_nhds.mpr hh_sq] with w hw
      exact (hasDerivAt_const w (1 : ℂ)).congr_of_eventuallyEq hw
    filter_upwards [hh_diff, hξ.deriv.eventually_analyticAt, hh_ne, hdc] with w hdh hwξ hne hc
    have hwξ2 : HasDerivAt (deriv ξ) (iteratedDeriv 2 ξ w) w := by
      rw [hξ2_eq]; exact hwξ.differentiableAt.hasDerivAt
    have hprod : HasDerivAt (fun u ↦ h u ^ 2 * deriv ξ u)
        (2 * h w * deriv h w * deriv ξ w + h w ^ 2 * iteratedDeriv 2 ξ w) w :=
      ((hdh.hasDerivAt.pow 2).mul hwξ2).congr_deriv (by norm_num)
    exact (mul_eq_zero.mp (by linear_combination hprod.unique hc :
      h w * (2 * deriv h w * deriv ξ w + h w * iteratedDeriv 2 ξ w) = 0)).resolve_left
      (inv_ne_zero hne)
  have hh_d1_eq : deriv h =ᶠ[𝓝 z] fun w ↦ -h w * iteratedDeriv 2 ξ w / (2 * deriv ξ w) := by
    filter_upwards [hh_d1_ev, hξ.deriv.continuousAt.eventually_ne hξ_ne] with w hw hne
    field_simp [hne]; linear_combination hw
  have hξ2z : HasDerivAt (deriv ξ) (iteratedDeriv 2 ξ z) z := by
    rw [hξ2_eq]; exact hξ.deriv.differentiableAt.hasDerivAt
  have hh_d2 : deriv (deriv h) z = -(1 / 2 : ℂ) * TauCeti.schwarzian ξ z * h z := by
    have h2 : HasDerivAt (iteratedDeriv 2 ξ) (iteratedDeriv 3 ξ z) z := by
      rw [show iteratedDeriv 3 ξ z = deriv (iteratedDeriv 2 ξ) z by rw [iteratedDeriv_succ], hξ2_eq]
      exact hξ.deriv.deriv.differentiableAt.hasDerivAt
    have hdr : HasDerivAt (fun w ↦ -h w * iteratedDeriv 2 ξ w / (2 * deriv ξ w))
        (((-deriv h z * iteratedDeriv 2 ξ z + -h z * iteratedDeriv 3 ξ z) * (2 * deriv ξ z) -
          -h z * iteratedDeriv 2 ξ z * (2 * iteratedDeriv 2 ξ z)) / (2 * deriv ξ z) ^ 2) z :=
      (hh_diff.self_of_nhds.hasDerivAt.neg.mul h2).div (hξ2z.const_mul 2)
        (mul_ne_zero two_ne_zero hξ_ne)
    rw [hh_d1_eq.deriv_eq, hdr.deriv, hh_d1_eq.self_of_nhds, TauCeti.schwarzian_eq_div_sub_sq]
    field_simp [hξ_ne]; ring
  have hcomp : ∀ᶠ w in 𝓝 z, HasDerivAt (fun u ↦ φ (ξ u)) (deriv φ (ξ w) * deriv ξ w) w := by
    filter_upwards [hξ.eventually_analyticAt,
      hξ.continuousAt.preimage_mem_nhds hφ.eventually_analyticAt] with w hwξ hwφ
    exact hwφ.differentiableAt.hasDerivAt.comp w hwξ.differentiableAt.hasDerivAt
  have hψ_d1 : deriv ψ =ᶠ[𝓝 z]
      fun w ↦ deriv φ (ξ w) * (deriv ξ w * h w) + φ (ξ w) * deriv h w := by
    filter_upwards [hcomp, hh_diff] with w hcw hhw
    have h1 : HasDerivAt ψ (deriv φ (ξ w) * (deriv ξ w * h w) + φ (ξ w) * deriv h w) w :=
      ((hcw.mul hhw.hasDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun u ↦ (div_eq_mul_inv (φ (ξ u)) (g u)).symm)).congr_deriv
        (by ring)
    exact h1.deriv
  have hd_A : HasDerivAt (fun w ↦ deriv φ (ξ w) * (deriv ξ w * h w))
      (deriv (deriv φ) (ξ z) * deriv ξ z * (deriv ξ z * h z) +
        deriv φ (ξ z) * (iteratedDeriv 2 ξ z * h z + deriv ξ z * deriv h z)) z :=
    (hφ.deriv.differentiableAt.hasDerivAt.comp z hξ.differentiableAt.hasDerivAt).mul
      (hξ2z.mul hh_diff.self_of_nhds.hasDerivAt)
  have hd_dh : DifferentiableAt ℂ (deriv h) z := by
    rw [hh_d1_eq.differentiableAt_iff, hξ2_eq]
    exact (hh_diff.self_of_nhds.neg.mul hξ.deriv.deriv.differentiableAt).div
      (hξ.deriv.differentiableAt.const_mul 2) (mul_ne_zero two_ne_zero hξ_ne)
  have hd_sum : HasDerivAt (fun w ↦ deriv φ (ξ w) * (deriv ξ w * h w) + φ (ξ w) * deriv h w)
      ((deriv (deriv φ) (ξ z) * deriv ξ z * (deriv ξ z * h z) +
        deriv φ (ξ z) * (iteratedDeriv 2 ξ z * h z + deriv ξ z * deriv h z)) +
        (deriv φ (ξ z) * deriv ξ z * deriv h z + φ (ξ z) * deriv (deriv h) z)) z :=
    hd_A.add (hcomp.self_of_nhds.mul hd_dh.hasDerivAt)
  rw [hψ_d1.deriv_eq, hd_sum.deriv, hh_d2, hV,
    show ψ z = φ (ξ z) * h z by simp [ψ, div_eq_mul_inv, h],
    show deriv ξ z ^ 2 / g z = deriv ξ z ^ 2 * h z by rw [div_eq_mul_inv]]
  linear_combination deriv φ (ξ z) * hh_d1_ev.self_of_nhds

/-- Reference Bessel potential `W(ξ) = -(q^2 / (4 ξ) - (μ^2 - 1) / (4 ξ^2))`. -/
noncomputable def besselRefPotential (q μ ξ : ℂ) : ℂ :=
  -(q ^ 2 / (4 * ξ) - (μ ^ 2 - 1) / (4 * ξ ^ 2))
theorem besselRefPotential_def :
    besselRefPotential = fun q μ ξ ↦ -(q ^ 2 / (4 * ξ) - (μ ^ 2 - 1) / (4 * ξ ^ 2)) := by rfl
@[simp] theorem besselRefPotential_apply (q μ ξ : ℂ) :
    besselRefPotential q μ ξ = -(q ^ 2 / (4 * ξ) - (μ ^ 2 - 1) / (4 * ξ ^ 2)) := by rfl

private lemma scaled_bessel_ode_of_ode {F : ℂ → ℂ} {μ q ξ : ℂ} (hξ : ξ ∈ slitPlane)
    (hF : AnalyticAt ℂ F (q * ξ ^ (1 / 2 : ℂ)))
    (hODE : (q * ξ ^ (1 / 2 : ℂ)) ^ 2 * deriv (deriv F) (q * ξ ^ (1 / 2 : ℂ)) +
      (q * ξ ^ (1 / 2 : ℂ)) * deriv F (q * ξ ^ (1 / 2 : ℂ)) +
      ((q * ξ ^ (1 / 2 : ℂ)) ^ 2 - μ ^ 2) * F (q * ξ ^ (1 / 2 : ℂ)) = 0) :
    let u : ℂ → ℂ := fun w ↦ w ^ (1 / 2 : ℂ) * F (q * w ^ (1 / 2 : ℂ))
    deriv (deriv u) ξ - besselRefPotential q μ ξ * u ξ = 0 := by
  intro u
  let r : ℂ → ℂ := fun w ↦ w ^ (1 / 2 : ℂ)
  have hξ0 : ξ ≠ 0 := slitPlane_ne_zero hξ
  have hr_ev : ∀ᶠ w in 𝓝 ξ, HasDerivAt r ((2 * r w)⁻¹) w ∧ r w ^ 2 = w ∧ r w ≠ 0 := by
    filter_upwards [isOpen_slitPlane.mem_nhds hξ] with w hw
    have hw0 : w ≠ 0 := slitPlane_ne_zero hw
    have hr2 : r w ^ 2 = w := by dsimp only [r]; rw [sq, ← cpow_add _ _ hw0, add_halves, cpow_one]
    have hr0 : r w ≠ 0 := fun h ↦ hw0 (by rw [← hr2, h]; norm_num)
    refine ⟨((hasDerivAt_id' w).cpow_const (c := (1 / 2 : ℂ))
      (mem_slitPlane_iff.mp hw)).congr_deriv (mul_left_cancel₀ (mul_ne_zero two_ne_zero hr0) ?_),
      hr2, hr0⟩
    rw [mul_inv_cancel₀ (mul_ne_zero two_ne_zero hr0)]
    dsimp only [r]
    rw [show 2 * w ^ (1 / 2 : ℂ) * ((1 / 2 : ℂ) * w ^ ((1 / 2 : ℂ) - 1) * 1) =
      w ^ (1 / 2 : ℂ) * w ^ ((1 / 2 : ℂ) - 1) by ring,
      ← cpow_add _ _ hw0, show (1 / 2 : ℂ) + ((1 / 2 : ℂ) - 1) = 0 by ring, cpow_zero]
  have hu_d1 : deriv u =ᶠ[𝓝 ξ]
      fun w ↦ (2 * r w)⁻¹ * F (q * r w) + (q / 2) * deriv F (q * r w) := by
    have hqr : ContinuousAt (fun w ↦ q * r w) ξ :=
      continuousAt_const.mul hr_ev.self_of_nhds.1.continuousAt
    filter_upwards [hr_ev, hqr.preimage_mem_nhds hF.eventually_analyticAt] with
      w ⟨hdr, _, hr0⟩ hwF
    have hdu : HasDerivAt u
        ((2 * r w)⁻¹ * F (q * r w) + r w * (deriv F (q * r w) * (q * (2 * r w)⁻¹))) w :=
      hdr.mul (hwF.differentiableAt.hasDerivAt.comp w (hdr.const_mul q))
    rw [hdu.deriv]
    field_simp [hr0]
  obtain ⟨hdr, hr2, hr0⟩ := hr_ev.self_of_nhds
  have hd_inv : HasDerivAt (fun w ↦ (2 * r w)⁻¹) (-(4 * ξ * r ξ)⁻¹) ξ := by
    refine ((hdr.const_mul 2).inv (mul_ne_zero two_ne_zero hr0)).congr_deriv ?_
    field_simp [hξ0, hr0]; rw [hr2]; norm_num
  have hd_u2 : HasDerivAt (fun w ↦ (2 * r w)⁻¹ * F (q * r w) + (q / 2) * deriv F (q * r w))
      ((-(4 * ξ * r ξ)⁻¹ * F (q * r ξ) + (2 * r ξ)⁻¹ * (deriv F (q * r ξ) * (q * (2 * r ξ)⁻¹))) +
        (q / 2) * (deriv (deriv F) (q * r ξ) * (q * (2 * r ξ)⁻¹))) ξ :=
    (hd_inv.mul (hF.differentiableAt.hasDerivAt.comp ξ (hdr.const_mul q))).add
      ((hF.deriv.differentiableAt.hasDerivAt.comp ξ (hdr.const_mul q)).const_mul (q / 2))
  have hODE' : (q * r ξ) ^ 2 * deriv (deriv F) (q * r ξ) +
      (q * r ξ) * deriv F (q * r ξ) + ((q * r ξ) ^ 2 - μ ^ 2) * F (q * r ξ) = 0 := hODE
  rw [hu_d1.deriv_eq, hd_u2.deriv, besselRefPotential_apply]
  change _ - -(q ^ 2 / (4 * ξ) - (μ ^ 2 - 1) / (4 * ξ ^ 2)) * (r ξ * F (q * r ξ)) = 0
  set arg := q * r ξ
  have hODE'' : q ^ 2 * ξ * deriv (deriv F) arg + q * r ξ * deriv F arg +
      (q ^ 2 * ξ - μ ^ 2) * F arg = 0 := by
    linear_combination hODE' - (q ^ 2 * deriv (deriv F) arg + q ^ 2 * F arg) * hr2
  field_simp [hξ0, hr0]; rw [show r ξ ^ 3 = ξ * r ξ by rw [pow_succ, hr2], hr2]
  linear_combination 4 * ξ * r ξ * hODE'' - 4 * ξ * q * deriv F arg * hr2

/-- Scaled Bessel ODE of order `μ = 2` on `Complex.slitPlane`:
`u(ξ) = ξ^{1/2} J_2(q ξ^{1/2})` solves `u''(ξ) + (q^2 / (4 ξ) - 3 / (4 ξ^2)) u(ξ) = 0`. -/
theorem bessel_scaled_ode_mu_two (q : ℂ) {ξ : ℂ} (hξ : ξ ∈ slitPlane) :
    let u : ℂ → ℂ := fun w ↦ w ^ (1 / 2 : ℂ) * besselJ 2 (q * w ^ (1 / 2 : ℂ))
    deriv (deriv u) ξ - besselRefPotential q 2 ξ * u ξ = 0 := by
  simpa using scaled_bessel_ode_of_ode hξ (analyticOnNhd_besselJ_int 2 _ (Set.mem_univ _))
    (sq_mul_deriv_deriv_besselJ_int_add 2 (q * ξ ^ (1 / 2 : ℂ)))

/-- Scaled Bessel ODE for `HankelH1` of order `μ = 2` on `slitPlane`. -/
theorem bessel_scaled_ode_hankelH1_mu_two {q ξ : ℂ} (hξ : ξ ∈ slitPlane)
    (hqξ : q * ξ ^ (1 / 2 : ℂ) ∈ slitPlane) :
    let u : ℂ → ℂ := fun w ↦ w ^ (1 / 2 : ℂ) * hankelH1 2 (q * w ^ (1 / 2 : ℂ))
    deriv (deriv u) ξ - besselRefPotential q 2 ξ * u ξ = 0 :=
  scaled_bessel_ode_of_ode hξ (analyticOnNhd_hankelH1 2 _ hqξ)
    (sq_mul_deriv_deriv_hankelH1_add 2 hqξ)

/-- Scaled Bessel ODE for `HankelH2` of order `μ = 2` on `slitPlane`. -/
theorem bessel_scaled_ode_hankelH2_mu_two {q ξ : ℂ} (hξ : ξ ∈ slitPlane)
    (hqξ : q * ξ ^ (1 / 2 : ℂ) ∈ slitPlane) :
    let u : ℂ → ℂ := fun w ↦ w ^ (1 / 2 : ℂ) * hankelH2 2 (q * w ^ (1 / 2 : ℂ))
    deriv (deriv u) ξ - besselRefPotential q 2 ξ * u ξ = 0 :=
  scaled_bessel_ode_of_ode hξ (analyticOnNhd_hankelH2 2 _ hqξ)
    (sq_mul_deriv_deriv_hankelH2_add 2 hqξ)

/-- Normalized uniform-WKB Hankel basis solution `φ_0^+(ξ) = -√π ξ^{1/2} H_2^{(1)}(q ξ^{1/2})`. -/
noncomputable def besselPhiPlus (q ξ : ℂ) : ℂ :=
  -(Real.sqrt Real.pi : ℂ) * ξ ^ (1 / 2 : ℂ) * hankelH1 2 (q * ξ ^ (1 / 2 : ℂ))
theorem besselPhiPlus_def : besselPhiPlus = fun q ξ ↦
    -(Real.sqrt Real.pi : ℂ) * ξ ^ (1 / 2 : ℂ) * hankelH1 2 (q * ξ ^ (1 / 2 : ℂ)) := by rfl
@[simp] theorem besselPhiPlus_apply (q ξ : ℂ) : besselPhiPlus q ξ =
    -(Real.sqrt Real.pi : ℂ) * ξ ^ (1 / 2 : ℂ) * hankelH1 2 (q * ξ ^ (1 / 2 : ℂ)) := by rfl

/-- Normalized uniform-WKB Hankel basis solution `φ_0^-(ξ) = i √π ξ^{1/2} H_2^{(2)}(q ξ^{1/2})`
(with index `2` and `+i` sign so `φ_0^+ + i φ_0^- = -2 √π ξ^{1/2} J_2`). -/
noncomputable def besselPhiMinus (q ξ : ℂ) : ℂ :=
  I * (Real.sqrt Real.pi : ℂ) * ξ ^ (1 / 2 : ℂ) * hankelH2 2 (q * ξ ^ (1 / 2 : ℂ))
theorem besselPhiMinus_def : besselPhiMinus = fun q ξ ↦
    I * (Real.sqrt Real.pi : ℂ) * ξ ^ (1 / 2 : ℂ) * hankelH2 2 (q * ξ ^ (1 / 2 : ℂ)) := by rfl
@[simp] theorem besselPhiMinus_apply (q ξ : ℂ) : besselPhiMinus q ξ =
    I * (Real.sqrt Real.pi : ℂ) * ξ ^ (1 / 2 : ℂ) * hankelH2 2 (q * ξ ^ (1 / 2 : ℂ)) := by rfl

private lemma cpow_half_ne_zero {ξ : ℂ} (hξ : ξ ≠ 0) : ξ ^ (1 / 2 : ℂ) ≠ 0 := fun h ↦ hξ <| by
  have h2 : ξ ^ (1 / 2 : ℂ) * ξ ^ (1 / 2 : ℂ) = ξ := by
    rw [← cpow_add _ _ hξ, add_halves, cpow_one]
  rw [h, zero_mul] at h2; exact h2.symm

/-- Hankel connection identity `-(1 / (2 √π)) (φ_0^+ + i φ_0^-) = ξ^{1/2} J_2(q ξ^{1/2})`,
establishing `K = i`. -/
theorem bessel_hankel_mu_two_eq {q ξ : ℂ} (hq : q ≠ 0) (hξ : ξ ≠ 0) :
    -(1 / (2 * (Real.sqrt Real.pi : ℂ))) * (besselPhiPlus q ξ + I * besselPhiMinus q ξ) =
      ξ ^ (1 / 2 : ℂ) * besselJ 2 (q * ξ ^ (1 / 2 : ℂ)) := by
  have hsqrt : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [besselPhiPlus_apply, besselPhiMinus_apply,
    ← hankelH1_add_hankelH2_div_two 2 (mul_ne_zero hq (cpow_half_ne_zero hξ))]
  have hcomb : -(Real.sqrt Real.pi : ℂ) * ξ ^ (1 / 2 : ℂ) * hankelH1 2 (q * ξ ^ (1 / 2 : ℂ)) +
      I * (I * (Real.sqrt Real.pi : ℂ) * ξ ^ (1 / 2 : ℂ) * hankelH2 2 (q * ξ ^ (1 / 2 : ℂ))) =
      -(2 * (Real.sqrt Real.pi : ℂ)) * (ξ ^ (1 / 2 : ℂ) *
        ((hankelH1 2 (q * ξ ^ (1 / 2 : ℂ)) + hankelH2 2 (q * ξ ^ (1 / 2 : ℂ))) / 2)) := by
    linear_combination
      (Real.sqrt Real.pi : ℂ) * ξ ^ (1 / 2 : ℂ) * hankelH2 2 (q * ξ ^ (1 / 2 : ℂ)) * I_sq
  rw [hcomb]; field_simp [hsqrt]

/-- Uniqueness of `K = I`: any `K` matching `φ_0^+ + K φ_0^- = -2 √π ξ^{1/2} J_2` equals `I`. -/
theorem bessel_hankel_mu_two_unique_K {q ξ K : ℂ} (hq : q ≠ 0) (hξ : ξ ≠ 0)
    (hH2 : hankelH2 2 (q * ξ ^ (1 / 2 : ℂ)) ≠ 0)
    (hmatch : besselPhiPlus q ξ + K * besselPhiMinus q ξ =
      -2 * (Real.sqrt Real.pi : ℂ) * (ξ ^ (1 / 2 : ℂ) * besselJ 2 (q * ξ ^ (1 / 2 : ℂ)))) :
    K = I := by
  have hsqrt : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hΦm : besselPhiMinus q ξ ≠ 0 := by
    rw [besselPhiMinus_apply]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero I_ne_zero hsqrt) (cpow_half_ne_zero hξ)) hH2
  have hI : besselPhiPlus q ξ + I * besselPhiMinus q ξ =
      -2 * (Real.sqrt Real.pi : ℂ) * (ξ ^ (1 / 2 : ℂ) * besselJ 2 (q * ξ ^ (1 / 2 : ℂ))) := by
    rw [← bessel_hankel_mu_two_eq hq hξ]; field_simp [hsqrt]
  exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hmatch - hI :
    (K - I) * besselPhiMinus q ξ = 0)).resolve_right hΦm)

/-- Row-vector contraction `(![1, K] ᵥ* M) 1 = M 0 1 + K * M 1 1` extracting `ψ_∞^-`. -/
private theorem vecMul_stokes_boundary_apply (K : ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (![1, K] ᵥ* M) 1 = M 0 1 + K * M 1 1 := by
  simp [Matrix.vecMul, Matrix.vecHead, Matrix.vecTail]

/-- Plus-graph EQC (`K = I`): `M₀₁ + i M₁₁ = 0 ↔ exp(-α) + exp(β) + 1 = 0`. -/
theorem eqc_plus_equiv {α β q s : ℂ} (he : 1 - exp (-Real.pi * q * s) ≠ 0) :
    plusConnMat α β q s 0 1 + I * plusConnMat α β q s 1 1 = 0 ↔ exp (-α) + exp β + 1 = 0 := by
  rw [plusConnMat_eq]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  set e := exp (-Real.pi * q * s)
  have hid : I * exp α * (1 - e)⁻¹ + I * ((1 - e)⁻¹ * (exp (α + β) + e) + 1) =
      I * (1 - e)⁻¹ * exp α * (exp (-α) + exp β + 1) := by
    rw [exp_add, exp_neg]; field_simp [he, exp_ne_zero α]; ring
  rw [hid]; simp only [mul_eq_zero, inv_ne_zero he, exp_ne_zero α, I_ne_zero, false_or, or_false]

/-- Minus-graph EQC (`K = I`): `M₀₁ + i M₁₁ = 0 ↔ exp(α) + exp(β) + 1 = 0`. -/
theorem eqc_minus_equiv {α β q s : ℂ} (he : 1 - exp (-Real.pi * q * s) ≠ 0) :
    minusConnMat α β q s 0 1 + I * minusConnMat α β q s 1 1 = 0 ↔ exp α + exp β + 1 = 0 := by
  rw [minusConnMat_eq]; simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  set e := exp (-Real.pi * q * s)
  have hexp_b : exp (β - Real.pi * q * s) = exp β * e := by
    dsimp [e]; rw [sub_eq_add_neg, exp_add, show -(Real.pi * q * s) = -Real.pi * q * s by ring]
  have hid : (I * (1 - e)⁻¹ * (exp α + exp (β - Real.pi * q * s)) + I * exp β) +
      I * (e * (1 - e)⁻¹ + 1) = I * (1 - e)⁻¹ * (exp α + exp β + 1) := by
    rw [hexp_b]; field_simp [he]; ring
  rw [hid]; simp only [mul_eq_zero, inv_ne_zero he, I_ne_zero, false_or, or_false]

private lemma exp_add_exp_add_one_iff {u β : ℂ} (hβ : 1 + exp β ≠ 0) :
    exp u + exp β + 1 = 0 ↔
      ∃ n : ℤ, u = Complex.log (1 + exp β) + Real.pi * I + n * (2 * Real.pi * I) := by
  have h0 : exp u + exp β + 1 = 0 ↔ exp u = exp (Complex.log (1 + exp β) + Real.pi * I) := by
    rw [exp_add, exp_log hβ, exp_pi_mul_I]
    exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
  exact h0.trans exp_eq_exp_iff_exists_int

/-- Logarithmic plus-graph EQC:
`exp(-α) + exp(β) + 1 = 0 ↔ ∃ N : ℤ, α = 2 π i (N + 1/2) - log(1 + exp β)`. -/
theorem eqc_plus_log_iff {α β : ℂ} (hβ : 1 + exp β ≠ 0) :
    exp (-α) + exp β + 1 = 0 ↔
      ∃ N : ℤ, α = 2 * Real.pi * I * ((N : ℂ) + 1 / 2) - Complex.log (1 + exp β) := by
  rw [exp_add_exp_add_one_iff hβ]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨-n - 1, by push_cast; linear_combination -hn⟩,
    fun ⟨N, hN⟩ ↦ ⟨-N - 1, by push_cast; linear_combination -hN⟩⟩

/-- Logarithmic minus-graph EQC:
`exp(α) + exp(β) + 1 = 0 ↔ ∃ N : ℤ, α = 2 π i (N + 1/2) + log(1 + exp β)`. -/
theorem eqc_minus_log_iff {α β : ℂ} (hβ : 1 + exp β ≠ 0) :
    exp α + exp β + 1 = 0 ↔
      ∃ N : ℤ, α = 2 * Real.pi * I * ((N : ℂ) + 1 / 2) + Complex.log (1 + exp β) := by
  rw [exp_add_exp_add_one_iff hβ]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨n, by linear_combination hn⟩, fun ⟨N, hN⟩ ↦ ⟨N, by linear_combination hN⟩⟩

end

end Papers.arxiv_2606_12529
