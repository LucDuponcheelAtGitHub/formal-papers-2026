module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mustafa Bakr, Robin Wopalenski, "Exact
   Multimode Quantization of Superconducting Circuits via Boundary Admittance and Continued
   Fractions", arXiv:2601.04407 (v3), https://arxiv.org/abs/2601.04407. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Cauer Continued Fraction Expansion of Lossless Foster Admittances

Cauer Type I and Type II continued fraction expansions of lossless positive-real rational
driving-point admittances in Foster form: positive-realness, imaginary-axis losslessness,
existence via negative-root interlacing, and uniqueness via high-frequency asymptotics.

## Main declarations
* `fosterLosslessAdmittance`, `fosterNumPoly`, `fosterDenomPoly`
* `cauerTypeIList`, `cauerTypeI`, `cauerTypeII`, `cauerTypeI_positiveReal_lossless`,
  `cauerTypeII_positiveReal_lossless`
* `HasInterlacingNegRoots`, `hasInterlacingNegRoots_foster`
* `exists_cauerTypeI_of_foster`, `exists_cauerTypeII_of_foster`
* `cauerTypeIList_unique`, `cauerTypeI_unique`, `cauerTypeII_unique`
* `cauer_expansion_typeI_exists_unique`, `cauer_expansion_typeII_exists_unique`

## Source correspondence
Formalizes `arXiv:2601.04407v3`: `eq:foster_general`, `eq:foster_form`, `eq:cauer_type1`,
`eq:cauer_type2`, `thm:cauer_expansion`, and `sec:cauer_synthesis_detailed`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2601_04407

open Filter Polynomial Topology

noncomputable section

/-! ### Section 1: Foster Reactance Admittance and Rational Form -/

/-- Foster lossless driving-point admittance with shunt capacitance `C_inf`, branch capacitances
`cap`, and bare resonant frequencies `ω`. -/
def fosterLosslessAdmittance {N : ℕ} (C_inf : ℝ) (cap ω : Fin N → ℝ) (s : ℂ) : ℂ :=
  s * C_inf + ∑ k : Fin N, s * (cap k : ℂ) * ((ω k : ℂ) ^ 2) / (s ^ 2 + (ω k : ℂ) ^ 2)

theorem fosterLosslessAdmittance_def {N : ℕ} (C_inf : ℝ) (cap ω : Fin N → ℝ) :
    fosterLosslessAdmittance C_inf cap ω = fun s ↦ s * C_inf +
      ∑ k : Fin N, s * (cap k : ℂ) * ((ω k : ℂ) ^ 2) / (s ^ 2 + (ω k : ℂ) ^ 2) := rfl

@[simp] theorem fosterLosslessAdmittance_apply {N : ℕ} (C_inf : ℝ) (cap ω : Fin N → ℝ) (s : ℂ) :
    fosterLosslessAdmittance C_inf cap ω s = s * C_inf +
      ∑ k : Fin N, s * (cap k : ℂ) * ((ω k : ℂ) ^ 2) / (s ^ 2 + (ω k : ℂ) ^ 2) := rfl

/-- Denominator polynomial `∏ k, (X + C (ω k ^ 2))` of a Foster admittance in `x = s ^ 2`. -/
def fosterDenomPoly {N : ℕ} (ω : Fin N → ℝ) : ℝ[X] := ∏ k : Fin N, (X + C (ω k ^ 2))
theorem fosterDenomPoly_def {N : ℕ} (ω : Fin N → ℝ) :
    fosterDenomPoly ω = ∏ k : Fin N, (X + C (ω k ^ 2)) := rfl

/-- Numerator polynomial `∑ k, C (cap k * ω k ^ 2) * ∏ j ≠ k, (X + C (ω j ^ 2))` in `s ^ 2`. -/
def fosterNumPoly {N : ℕ} (cap ω : Fin N → ℝ) : ℝ[X] :=
  ∑ k : Fin N, C (cap k * ω k ^ 2) * ∏ j ∈ Finset.univ.erase k, (X + C (ω j ^ 2))
theorem fosterNumPoly_def {N : ℕ} (cap ω : Fin N → ℝ) : fosterNumPoly cap ω =
    ∑ k : Fin N, C (cap k * ω k ^ 2) * ∏ j ∈ Finset.univ.erase k, (X + C (ω j ^ 2)) := rfl

private lemma sq_sub_ofReal_ne_zero {s : ℂ} (hs : s.re ≠ 0) {r : ℝ} (hr : r < 0) :
    s ^ 2 - (r : ℂ) ≠ 0 := fun h ↦ by
  have hsq : s ^ 2 = (r : ℂ) := sub_eq_zero.mp h
  have him : (s ^ 2).im = 0 := by rw [hsq]; simp
  have hre : (s ^ 2).re = r := by rw [hsq]; simp
  simp only [sq, Complex.mul_im, Complex.mul_re] at him hre
  have hsim : s.im = 0 := (mul_eq_zero.mp (show 2 * s.re * s.im = 0 by linarith)).resolve_left
    (mul_ne_zero two_ne_zero hs)
  rw [hsim] at hre; nlinarith

private lemma sq_add_ofReal_sq_ne_zero {s : ℂ} (hs : s.re ≠ 0) (ω : ℝ) :
    s ^ 2 + (ω : ℂ) ^ 2 ≠ 0 := by
  by_cases hω : ω = 0
  · subst hω; simpa using pow_ne_zero 2 (show s ≠ 0 from fun h ↦ hs (by simp [h]))
  · simpa [sub_neg_eq_add] using sq_sub_ofReal_ne_zero hs (neg_lt_zero.mpr (sq_pos_of_ne_zero hω))

/-- Rational polynomial representation of `fosterLosslessAdmittance` away from Foster poles. -/
theorem fosterLosslessAdmittance_eq_rational {N : ℕ} (C_inf : ℝ) (cap ω : Fin N → ℝ) {s : ℂ}
    (hs : ∀ k : Fin N, s ^ 2 + (ω k : ℂ) ^ 2 ≠ 0) :
    fosterLosslessAdmittance C_inf cap ω s = s * C_inf +
      s * (aeval (s ^ 2) (fosterNumPoly cap ω) / aeval (s ^ 2) (fosterDenomPoly ω)) := by
  simp only [fosterLosslessAdmittance_apply, fosterNumPoly_def, fosterDenomPoly_def]; congr 1
  simp only [map_sum, map_prod, map_mul, map_add, aeval_X, aeval_C, Complex.coe_algebraMap,
    Complex.ofReal_pow, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsplit := (Finset.mul_prod_erase Finset.univ
    (fun j : Fin N ↦ s ^ 2 + (ω j : ℂ) ^ 2) (Finset.mem_univ k)).symm
  have herase_ne : ∏ j ∈ Finset.univ.erase k, (s ^ 2 + (ω j : ℂ) ^ 2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ hs j
  have hk := hs k; rw [hsplit]; field_simp

/-! ### Section 2: Cauer Type I and Type II Continued Fractions -/

/-- Recursive Cauer Type I continued fraction admittance on a list of `(L_k, C_k)` rungs. -/
def cauerTypeIList : List (ℝ × ℝ) → ℂ → ℂ
  | [], _ => 0
  | (L, cap) :: rest, s => (s * L + (s * cap + cauerTypeIList rest s)⁻¹)⁻¹
@[simp] theorem cauerTypeIList_nil (s : ℂ) : cauerTypeIList [] s = 0 := rfl
@[simp] theorem cauerTypeIList_cons (L cap : ℝ) (rest : List (ℝ × ℝ)) (s : ℂ) :
    cauerTypeIList ((L, cap) :: rest) s = (s * L + (s * cap + cauerTypeIList rest s)⁻¹)⁻¹ := rfl

/-- Cauer Type I continued fraction admittance for `N` ladder rungs `(L k, cap k)`. -/
def cauerTypeI {N : ℕ} (L cap : Fin N → ℝ) (s : ℂ) : ℂ :=
  cauerTypeIList (List.ofFn fun k ↦ (L k, cap k)) s
theorem cauerTypeI_def {N : ℕ} (L cap : Fin N → ℝ) (s : ℂ) :
    cauerTypeI L cap s = cauerTypeIList (List.ofFn fun k ↦ (L k, cap k)) s := rfl
@[simp] theorem cauerTypeI_zero (L cap : Fin 0 → ℝ) (s : ℂ) : cauerTypeI L cap s = 0 := by
  simp [cauerTypeI_def]
/-- Recursive expansion of an `(N + 1)`-rung Cauer Type I ladder. -/
theorem cauerTypeI_succ {N : ℕ} (L cap : Fin (N + 1) → ℝ) (s : ℂ) : cauerTypeI L cap s =
    (s * L 0 + (s * cap 0 + cauerTypeI (L ∘ Fin.succ) (cap ∘ Fin.succ) s)⁻¹)⁻¹ := by
  simp [cauerTypeI_def, List.ofFn_succ, Function.comp_def]

/-- Cauer Type II continued fraction admittance with leading shunt capacitance `C0`. -/
def cauerTypeII {N : ℕ} (C0 : ℝ) (L cap : Fin N → ℝ) (s : ℂ) : ℂ := s * C0 + cauerTypeI L cap s
theorem cauerTypeII_def {N : ℕ} (C0 : ℝ) (L cap : Fin N → ℝ) :
    cauerTypeII C0 L cap = fun s ↦ s * C0 + cauerTypeI L cap s := rfl
@[simp] theorem cauerTypeII_apply {N : ℕ} (C0 : ℝ) (L cap : Fin N → ℝ) (s : ℂ) :
    cauerTypeII C0 L cap s = s * C0 + cauerTypeI L cap s := rfl

/-! ### Section 3: Positive-Realness and Losslessness of Cauer Ladders -/

private lemma complex_inv_re_pos {z : ℂ} (hz : 0 < z.re) : 0 < z⁻¹.re := by
  rw [Complex.inv_re]; exact div_pos hz (Complex.normSq_pos.mpr fun h ↦ by simp [h] at hz)

private lemma cauer_step_re_pos {s w : ℂ} {L cap : ℝ} (hs : 0 < s.re) (hL : 0 < L)
    (hcap : 0 < cap) (hw : 0 ≤ w.re) :
    0 < (s * cap + w).re ∧ 0 < (s * L + (s * cap + w)⁻¹).re := by
  have hC' : 0 < (s * (cap : ℂ)).re := by simpa [Complex.mul_re] using mul_pos hs hcap
  have hL' : 0 < (s * (L : ℂ)).re := by simpa [Complex.mul_re] using mul_pos hs hL
  have h1 : 0 < (s * cap + w).re := by rw [Complex.add_re]; linarith
  exact ⟨h1, by rw [Complex.add_re]; linarith [complex_inv_re_pos h1]⟩

/-- Strict positivity of the real part of a nonempty positive Cauer Type I ladder in the RHP. -/
theorem cauerTypeIList_re_pos : ∀ {rungs : List (ℝ × ℝ)},
    (∀ p ∈ rungs, 0 < p.1 ∧ 0 < p.2) → rungs ≠ [] → ∀ {s : ℂ}, 0 < s.re →
    0 < (cauerTypeIList rungs s).re
  | [], _, hne, _, _ => absurd rfl hne
  | (L, cap) :: rest, hr, _, s, hs => by
    have hp := hr (L, cap) (by simp)
    have hrest : 0 ≤ (cauerTypeIList rest s).re := match rest with
      | [] => by simp
      | _ :: _ => le_of_lt (cauerTypeIList_re_pos (fun p h ↦ hr p (by simp [h]))
          (List.cons_ne_nil _ _) hs)
    exact complex_inv_re_pos (cauer_step_re_pos hs hp.1 hp.2 hrest).2

/-- Nonnegativity of the real part of `cauerTypeIList` in the open right half-plane. -/
theorem cauerTypeIList_re_nonneg {rungs : List (ℝ × ℝ)} (hr : ∀ p ∈ rungs, 0 < p.1 ∧ 0 < p.2)
    {s : ℂ} (hs : 0 < s.re) : 0 ≤ (cauerTypeIList rungs s).re := match rungs with
  | [] => by simp
  | _ :: _ => le_of_lt (cauerTypeIList_re_pos hr (List.cons_ne_nil _ _) hs)

/-- Nonvanishing of a nonempty positive Cauer Type I ladder in the open right half-plane. -/
theorem cauerTypeIList_ne_zero {rungs : List (ℝ × ℝ)} (hr : ∀ p ∈ rungs, 0 < p.1 ∧ 0 < p.2)
    (hne : rungs ≠ []) {s : ℂ} (hs : 0 < s.re) : cauerTypeIList rungs s ≠ 0 := fun h0 ↦ by
  have hpos := cauerTypeIList_re_pos hr hne hs; simp [h0] at hpos

/-- Reality (Schwarz reflection) symmetry of `cauerTypeIList`. -/
theorem cauerTypeIList_star (rungs : List (ℝ × ℝ)) (s : ℂ) :
    cauerTypeIList rungs (star s) = star (cauerTypeIList rungs s) := by
  induction rungs with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨L, cap⟩; rw [cauerTypeIList_cons, cauerTypeIList_cons, ih]; simp [mul_comm]

/-- Analyticity of a positive Cauer Type I ladder on the open right half-plane. -/
theorem differentiableOn_cauerTypeIList {rungs : List (ℝ × ℝ)}
    (hr : ∀ p ∈ rungs, 0 < p.1 ∧ 0 < p.2) :
    DifferentiableOn ℂ (cauerTypeIList rungs) {s : ℂ | 0 < s.re} := by
  induction rungs with
  | nil => exact differentiableOn_const 0
  | cons p rest ih =>
    rcases p with ⟨L, cap⟩; have hp := hr (L, cap) (by simp)
    have hrest : ∀ q ∈ rest, 0 < q.1 ∧ 0 < q.2 := fun q hq ↦ hr q (by simp [hq])
    have h1 : DifferentiableOn ℂ (fun s ↦ s * (cap : ℂ) + cauerTypeIList rest s)
        {s : ℂ | 0 < s.re} :=
      (differentiableOn_id.mul (differentiableOn_const (cap : ℂ))).add (ih hrest)
    have h2 : DifferentiableOn ℂ
        (fun s ↦ s * (L : ℂ) + (s * (cap : ℂ) + cauerTypeIList rest s)⁻¹) {s : ℂ | 0 < s.re} :=
      (differentiableOn_id.mul (differentiableOn_const (L : ℂ))).add (h1.inv fun s hs h0 ↦ by
        have hre := (cauer_step_re_pos hs hp.1 hp.2 (cauerTypeIList_re_nonneg hrest hs)).1
        rw [h0] at hre; simp at hre)
    exact h2.inv fun s hs h0 ↦ by
      have hre := (cauer_step_re_pos hs hp.1 hp.2 (cauerTypeIList_re_nonneg hrest hs)).2
      rw [h0] at hre; simp at hre

/-- Losslessness of `cauerTypeIList` on the imaginary axis: real part vanishes at `s = I * ω`. -/
theorem cauerTypeIList_imaginary_re (rungs : List (ℝ × ℝ)) (ω : ℝ) :
    (cauerTypeIList rungs (Complex.I * ω)).re = 0 := by
  induction rungs with
  | nil => simp
  | cons p rest ih =>
    rcases p with ⟨L, cap⟩
    have hmul : ∀ r : ℝ, (Complex.I * (ω : ℂ) * (r : ℂ)).re = 0 := fun r ↦ by
      simp [Complex.mul_re]
    have hwinv : ((Complex.I * (ω : ℂ) * (cap : ℂ) +
        cauerTypeIList rest (Complex.I * ω))⁻¹).re = 0 := by
      rw [Complex.inv_re]; simp [hmul cap, ih]
    rw [cauerTypeIList_cons, Complex.inv_re]; simp [hmul L, hwinv]

private lemma pos_ofFn_rungs {N : ℕ} {L cap : Fin N → ℝ} (h : ∀ k, 0 < L k ∧ 0 < cap k) :
    ∀ p ∈ List.ofFn (fun k ↦ (L k, cap k)), 0 < p.1 ∧ 0 < p.2 := fun p hp ↦ by
  rw [List.mem_ofFn] at hp; rcases hp with ⟨k, rfl⟩; exact h k

/-- Positive-realness and imaginary-axis losslessness of a positive Cauer Type I ladder. -/
theorem cauerTypeI_positiveReal_lossless {N : ℕ} (hN : 1 ≤ N) {L cap : Fin N → ℝ}
    (hLC : ∀ k, 0 < L k ∧ 0 < cap k) :
    DifferentiableOn ℂ (cauerTypeI L cap) {s : ℂ | 0 < s.re} ∧
    (∀ s : ℂ, cauerTypeI L cap (star s) = star (cauerTypeI L cap s)) ∧
    (∀ s : ℂ, 0 < s.re → 0 < (cauerTypeI L cap s).re) ∧
    (∀ ω : ℝ, (cauerTypeI L cap (Complex.I * ω)).re = 0) :=
  ⟨differentiableOn_cauerTypeIList (pos_ofFn_rungs hLC), fun s ↦ cauerTypeIList_star _ s,
    fun _ hs ↦ cauerTypeIList_re_pos (pos_ofFn_rungs hLC)
      (fun h ↦ by have := congrArg List.length h; simp at this; omega) hs,
    fun ω ↦ cauerTypeIList_imaginary_re _ ω⟩

/-- Positive-realness and imaginary-axis losslessness of a positive Cauer Type II ladder. -/
theorem cauerTypeII_positiveReal_lossless {N : ℕ} {C0 : ℝ} (hC0 : 0 < C0) {L cap : Fin N → ℝ}
    (hLC : ∀ k, 0 < L k ∧ 0 < cap k) :
    DifferentiableOn ℂ (cauerTypeII C0 L cap) {s : ℂ | 0 < s.re} ∧
    (∀ s : ℂ, cauerTypeII C0 L cap (star s) = star (cauerTypeII C0 L cap s)) ∧
    (∀ s : ℂ, 0 < s.re → 0 < (cauerTypeII C0 L cap s).re) ∧
    (∀ ω : ℝ, (cauerTypeII C0 L cap (Complex.I * ω)).re = 0) :=
  ⟨(differentiableOn_id.mul (differentiableOn_const (C0 : ℂ))).add
      (differentiableOn_cauerTypeIList (pos_ofFn_rungs hLC)),
    fun s ↦ by
      simp only [cauerTypeII_apply, cauerTypeI_def, cauerTypeIList_star]; simp [mul_comm],
    fun s hs ↦ by
      rw [cauerTypeII_apply, Complex.add_re, cauerTypeI_def]
      linarith [show 0 < (s * (C0 : ℂ)).re by simpa [Complex.mul_re] using mul_pos hs hC0,
        cauerTypeIList_re_nonneg (pos_ofFn_rungs hLC) hs],
    fun ω ↦ by
      simp [cauerTypeII_apply, Complex.mul_re, cauerTypeI_def, cauerTypeIList_imaginary_re]⟩

/-! ### Section 4: Negative-Root Interlacing Engine and Existence -/

/-- Strict negative-root interlacing predicate on real polynomials `(P, Q)` of degrees
`(N - 1, N)`: `Q` has `N` simple negative roots at which `P` alternates strictly in sign. -/
def HasInterlacingNegRoots (N : ℕ) (P Q : ℝ[X]) : Prop :=
  1 ≤ N ∧ P.natDegree + 1 = N ∧ Q.natDegree = N ∧ 0 < P.leadingCoeff ∧ 0 < Q.leadingCoeff ∧
    ∃ q : Fin N → ℝ, StrictMono q ∧ (∀ k, q k < 0) ∧
      Q = C Q.leadingCoeff * ∏ k : Fin N, (X - C (q k)) ∧
      ∀ k : Fin N, 0 < (-1 : ℝ) ^ (N - 1 - k.1) * P.eval (q k)

theorem hasInterlacingNegRoots_def (N : ℕ) (P Q : ℝ[X]) :
    HasInterlacingNegRoots N P Q ↔
      1 ≤ N ∧ P.natDegree + 1 = N ∧ Q.natDegree = N ∧ 0 < P.leadingCoeff ∧ 0 < Q.leadingCoeff ∧
        ∃ q : Fin N → ℝ, StrictMono q ∧ (∀ k, q k < 0) ∧
          Q = C Q.leadingCoeff * ∏ k : Fin N, (X - C (q k)) ∧
          ∀ k : Fin N, 0 < (-1 : ℝ) ^ (N - 1 - k.1) * P.eval (q k) := Iff.rfl

private lemma mul_neg_one_pow_prod_pos {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    0 < (-1 : ℝ) ^ (s.filter fun i ↦ f i < 0).card * ∏ i ∈ s, f i := by
  classical
  rw [← Finset.prod_filter_mul_prod_filter_not s (fun i ↦ f i < 0) f, ← mul_assoc,
    ← Finset.prod_neg]
  exact mul_pos (Finset.prod_pos fun i hi ↦ by simp only [Finset.mem_filter] at hi; linarith)
    (Finset.prod_pos fun i hi ↦ by
      simp only [Finset.mem_filter, not_lt] at hi; exact lt_of_le_of_ne hi.2 (hf i hi.1).symm)

private lemma sign_eval_factored_interlacing {M : ℕ} {f : ℝ[X]} {c : ℝ} {y : Fin M → ℝ}
    (hc : 0 < c) (hfac : f = C c * ∏ k : Fin M, (X - C (y k))) (hy : StrictMono y)
    {x : ℝ} {j : Fin M} (hlo : y j < x) (hhi : ∀ k : Fin M, j < k → x < y k) :
    0 < (-1 : ℝ) ^ (M - 1 - j.1) * f.eval x := by
  rw [hfac]; simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  have hne : ∀ k ∈ (Finset.univ : Finset (Fin M)), x - y k ≠ 0 := fun k _ hk ↦ by
    have := sub_eq_zero.mp hk
    rcases le_or_gt k j with hle | hgt
    · linarith [hy.monotone hle]
    · linarith [hhi k hgt]
  have hfilt : (Finset.univ.filter fun k : Fin M ↦ x - y k < 0) = Finset.Ioi j := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi, sub_lt_zero]
    exact ⟨fun hlt ↦ by by_contra hle; rw [not_lt] at hle; linarith [hy.monotone hle], hhi k⟩
  have hprod := mul_neg_one_pow_prod_pos Finset.univ (fun k : Fin M ↦ x - y k) hne
  rw [hfilt, Fin.card_Ioi] at hprod
  rw [show (-1 : ℝ) ^ (M - 1 - j.1) * (c * ∏ k, (x - y k)) =
      c * ((-1 : ℝ) ^ (M - 1 - j.1) * ∏ k, (x - y k)) by ring]
  exact mul_pos hc hprod

private lemma eq_C_leadingCoeff_mul_prod_of_roots {m : ℕ} {f : ℝ[X]} (hf0 : f ≠ 0)
    (hdeg : f.natDegree ≤ m) {r : Fin m → ℝ} (hr_inj : Function.Injective r)
    (hr_root : ∀ j, f.eval (r j) = 0) :
    f.natDegree = m ∧ f = C f.leadingCoeff * ∏ j : Fin m, (X - C (r j)) := by
  let g : ℝ[X] := ∏ j : Fin m, (X - C (r j))
  have hg_monic : g.Monic := monic_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (r j)
  have hg_deg : g.natDegree = m := by
    have h := natDegree_prod_of_monic (Finset.univ : Finset (Fin m))
      (fun j ↦ X - C (r j)) (fun j _ ↦ monic_X_sub_C (r j))
    simp [g, h]
  have hcop : Pairwise fun i j : Fin m ↦ IsCoprime (X - C (r i)) (X - C (r j)) :=
    fun _ _ hij ↦ isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr fun h ↦ hij (hr_inj h)))
  rcases Fintype.prod_dvd_of_coprime hcop (fun j ↦ dvd_iff_isRoot.mpr (hr_root j)) with ⟨h, rfl⟩
  have hdeg' : (g * h).natDegree ≤ m := hdeg
  have hmul : (g * h).natDegree = m + h.natDegree := by
    rw [natDegree_mul hg_monic.ne_zero (right_ne_zero_of_mul hf0), hg_deg]
  have hh_deg : h.natDegree = 0 := by omega
  refine ⟨show (g * h).natDegree = m by omega, ?_⟩
  rw [leadingCoeff_mul, hg_monic.leadingCoeff, one_mul, mul_comm, leadingCoeff, hh_deg,
    ← eq_C_of_natDegree_eq_zero hh_deg]

private lemma interlacing_roots_of_alternating_signs {d : ℕ} {f : ℝ[X]}
    (hdeg : f.natDegree ≤ d) {r : Fin (d + 1) → ℝ} (hr : StrictMono r)
    (hsign : ∀ k : Fin (d + 1), 0 < (-1 : ℝ) ^ (d - k.1) * f.eval (r k)) :
    f.natDegree = d ∧ 0 < f.leadingCoeff ∧
      ∃ p : Fin d → ℝ, StrictMono p ∧ (∀ j : Fin d, r j.castSucc < p j ∧ p j < r j.succ) ∧
        f = C f.leadingCoeff * ∏ j : Fin d, (X - C (p j)) := by
  have hlast : 0 < f.eval (r (Fin.last d)) := by simpa [Fin.val_last] using hsign (Fin.last d)
  have hf0 : f ≠ 0 := fun h0 ↦ by simp [h0] at hlast
  have hex : ∀ j : Fin d, ∃ x ∈ Set.Ioo (r j.castSucc) (r j.succ), f.eval x = 0 := fun j ↦ by
    have h1 := hsign j.castSucc; have h2 := hsign j.succ
    have hexp : d - j.1 = (d - (j.1 + 1)) + 1 := by omega
    simp only [Fin.val_castSucc, hexp, pow_succ] at h1; simp only [Fin.val_succ] at h2
    have hsq : ((-1 : ℝ) ^ (d - (j.1 + 1))) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hmul : f.eval (r j.castSucc) * f.eval (r j.succ) < 0 := by
      nlinarith [show ((-1 : ℝ) ^ (d - (j.1 + 1)) * f.eval (r j.castSucc)) *
        ((-1 : ℝ) ^ (d - (j.1 + 1)) * f.eval (r j.succ)) =
        ((-1 : ℝ) ^ (d - (j.1 + 1))) ^ 2 * (f.eval (r j.castSucc) * f.eval (r j.succ)) by ring]
    have hab : r j.castSucc < r j.succ := hr Fin.castSucc_lt_succ
    rcases (lt_or_gt_of_ne (left_ne_zero_of_mul hmul.ne)).elim
      (fun ha ↦ intermediate_value_Icc hab.le f.continuousOn ⟨ha.le, by nlinarith⟩)
      (fun ha ↦ intermediate_value_Icc' hab.le f.continuousOn ⟨by nlinarith, ha.le⟩)
      with ⟨x, hx, hfx⟩
    dsimp only at hfx
    refine ⟨x, ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩, hfx⟩
    · rintro rfl; rw [hfx, zero_mul] at hmul; exact lt_irrefl _ hmul
    · rintro rfl; rw [hfx, mul_zero] at hmul; exact lt_irrefl _ hmul
  choose p hp_mem hp_root using hex
  have hp_mono : StrictMono p := fun i j hij ↦
    lt_trans (lt_of_lt_of_le (hp_mem i).2 (hr.monotone (show i.succ ≤ j.castSucc from hij)))
      (hp_mem j).1
  obtain ⟨hdeg_eq, hfac⟩ := eq_C_leadingCoeff_mul_prod_of_roots hf0 hdeg hp_mono.injective hp_root
  have hlc_pos : 0 < f.leadingCoeff := by
    have heval : f.eval (r (Fin.last d)) = f.leadingCoeff * ∏ j : Fin d, (r (Fin.last d) - p j) :=
      by conv_lhs => rw [hfac]; simp [eval_mul, eval_prod]
    have hprod : 0 < ∏ j : Fin d, (r (Fin.last d) - p j) :=
      Finset.prod_pos fun j _ ↦ by linarith [(hp_mem j).2, hr.monotone (Fin.le_last j.succ)]
    nlinarith
  exact ⟨hdeg_eq, hlc_pos, p, hp_mono, hp_mem, hfac⟩

private lemma aeval_sq_ne_zero_of_neg_roots {m : ℕ} {c : ℝ} (hc : 0 < c) {r : Fin m → ℝ}
    (hr : ∀ k, r k < 0) {s : ℂ} (hs : s.re ≠ 0) :
    aeval (s ^ 2) (C c * ∏ k : Fin m, (X - C (r k))) ≠ 0 := by
  simp only [map_mul, map_prod, map_sub, aeval_C, aeval_X]
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne')
    (Finset.prod_ne_zero_iff.mpr fun k _ ↦ sq_sub_ofReal_ne_zero hs (hr k))

private lemma natDegree_sub_leading_le {n : ℕ} {A B : ℝ[X]} (hA : A.natDegree = n)
    (hB : B.natDegree ≤ n) (hcoeff : A.coeff n = B.coeff n) : (A - B).natDegree ≤ n - 1 := by
  rw [natDegree_le_iff_coeff_eq_zero]; intro k hk; rw [coeff_sub]
  rcases eq_or_lt_of_le (show n ≤ k by omega) with rfl | hgt
  · rw [hcoeff, sub_self]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega),
      coeff_eq_zero_of_natDegree_lt (by omega), sub_self]

private lemma eval_factored_root {m : ℕ} {f : ℝ[X]} {c : ℝ} {r : Fin m → ℝ}
    (hfac : f = C c * ∏ k : Fin m, (X - C (r k))) (j : Fin m) : f.eval (r j) = 0 := by
  rw [hfac, eval_mul, eval_prod, Finset.prod_eq_zero (Finset.mem_univ j) (by simp), mul_zero]

private lemma cauer_extract_step {m : ℕ} {P Q : ℝ[X]} (hPQ : HasInterlacingNegRoots (m + 2) P Q) :
    ∃ (L₁ C₁ : ℝ) (P₁ R : ℝ[X]), 0 < L₁ ∧ 0 < C₁ ∧ R = Q - C L₁ * X * P ∧
      P₁ = P - C C₁ * R ∧ HasInterlacingNegRoots (m + 1) P₁ R ∧
      (∀ s : ℂ, s.re ≠ 0 → aeval (s ^ 2) P ≠ 0) ∧
      (∀ s : ℂ, s.re ≠ 0 → aeval (s ^ 2) R ≠ 0) := by
  rcases hPQ with ⟨_, hPdeg_add, hQdeg, hPlc, hQlc, q, hq_mono, hq_neg, hQfac, hPsign⟩
  have hPdeg : P.natDegree = m + 1 := by omega
  obtain ⟨_, _, p, hp_mono, hp_between, hPfac⟩ := interlacing_roots_of_alternating_signs
    (le_of_eq hPdeg) hq_mono (by simpa [Nat.add_sub_cancel] using hPsign)
  have hp_neg : ∀ j : Fin (m + 1), p j < 0 := fun j ↦ lt_trans (hp_between j).2 (hq_neg _)
  let L₁ : ℝ := Q.leadingCoeff / P.leadingCoeff; let R : ℝ[X] := Q - C L₁ * X * P
  have hRdeg_le : R.natDegree ≤ m + 1 := by
    have hcoeff : Q.coeff (m + 2) = (C L₁ * X * P).coeff (m + 2) := by
      rw [mul_assoc, coeff_C_mul, coeff_X_mul, ← hQdeg, coeff_natDegree, ← hPdeg, coeff_natDegree]
      dsimp [L₁]; field_simp [hPlc.ne']
    simpa [R] using natDegree_sub_leading_le hQdeg (le_trans natDegree_mul_le (by
      have : (C L₁ * X).natDegree ≤ 1 := le_trans natDegree_mul_le (by simp); omega)) hcoeff
  let pts : Fin (m + 2) → ℝ := Fin.snoc p 0
  have hpts_mono : StrictMono pts := fun i j ↦
    Fin.lastCases (fun hij ↦ absurd hij (not_lt.mpr (Fin.le_last j))) (fun i' ↦
      Fin.lastCases (fun _ ↦ by
        simp only [pts, Fin.snoc_castSucc, Fin.snoc_last]; exact hp_neg i')
      (fun j' hij ↦ by
        simp only [pts, Fin.snoc_castSucc]; exact hp_mono (Fin.castSucc_lt_castSucc_iff.mp hij))
      j) i
  have hRsign : ∀ k : Fin (m + 2), 0 < (-1 : ℝ) ^ (m + 1 - k.1) * R.eval (pts k) :=
    Fin.lastCases (by
      simp only [pts, Fin.snoc_last, Fin.val_last, Nat.sub_self, pow_zero, one_mul]
      rw [show R.eval 0 = Q.eval 0 by simp [R], hQfac]
      simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X, zero_sub]
      exact mul_pos hQlc (Finset.prod_pos fun k _ ↦ neg_pos.mpr (hq_neg k)))
    (fun j ↦ by
      simp only [pts, Fin.snoc_castSucc, Fin.val_castSucc]
      rw [show R.eval (p j) = Q.eval (p j) by simp [R, eval_factored_root hPfac j]]
      simpa using sign_eval_factored_interlacing hQlc hQfac hq_mono (hp_between j).1 fun k hk ↦
        lt_of_lt_of_le (hp_between j).2 (hq_mono.monotone (show j.succ ≤ k from hk)))
  obtain ⟨hRdeg, hRlc, r, hr_mono, hr_between, hRfac⟩ :=
    interlacing_roots_of_alternating_signs hRdeg_le hpts_mono hRsign
  have hr_neg : ∀ j : Fin (m + 1), r j < 0 := fun j ↦ by
    have hle := hpts_mono.monotone (Fin.le_last j.succ)
    have hlast : pts (Fin.last (m + 1)) = 0 := by simp only [pts, Fin.snoc_last]
    linarith [(hr_between j).2]
  let C₁ : ℝ := P.leadingCoeff / R.leadingCoeff; let P₁ : ℝ[X] := P - C C₁ * R
  have hP₁_deg_le : P₁.natDegree ≤ m := by
    have hcoeff : P.coeff (m + 1) = (C C₁ * R).coeff (m + 1) := by
      rw [coeff_C_mul]; conv_lhs => rw [← hPdeg, coeff_natDegree]
      conv_rhs => rw [← hRdeg, coeff_natDegree]; dsimp [C₁]; field_simp [hRlc.ne']
    simpa [P₁] using natDegree_sub_leading_le hPdeg
      (le_trans natDegree_mul_le (by simp [hRdeg])) hcoeff
  have hP₁_sign : ∀ j : Fin (m + 1), 0 < (-1 : ℝ) ^ (m - j.1) * P₁.eval (r j) := fun j ↦ by
    rw [show P₁.eval (r j) = P.eval (r j) by simp [P₁, eval_factored_root hRfac j]]
    simpa using sign_eval_factored_interlacing hPlc hPfac hp_mono
      (by simpa [pts] using (hr_between j).1) fun k hk ↦ lt_of_lt_of_le (hr_between j).2
        (by simpa [pts] using hpts_mono.monotone (show j.succ ≤ k.castSucc from hk))
  obtain ⟨hP₁_deg, hP₁_lc, _, _, _, _⟩ :=
    interlacing_roots_of_alternating_signs hP₁_deg_le hr_mono hP₁_sign
  refine ⟨L₁, C₁, P₁, R, div_pos hQlc hPlc, div_pos hPlc hRlc, rfl, rfl,
    ⟨by omega, by omega, hRdeg, hP₁_lc, hRlc, r, hr_mono, hr_neg, hRfac,
      by simpa [Nat.add_sub_cancel] using hP₁_sign⟩,
    fun s hs ↦ hPfac ▸ aeval_sq_ne_zero_of_neg_roots hPlc hp_neg hs,
    fun s hs ↦ hRfac ▸ aeval_sq_ne_zero_of_neg_roots hRlc hr_neg hs⟩

/-- Every pair `(P, Q)` satisfying `HasInterlacingNegRoots N P Q` admits a positive Cauer Type I
continued fraction realization of length `N`, valid on `{s : ℂ | s.re ≠ 0}`. -/
theorem exists_cauerTypeIList_of_hasInterlacingNegRoots :
    ∀ {N : ℕ} {P Q : ℝ[X]}, HasInterlacingNegRoots N P Q →
      ∃ rungs : List (ℝ × ℝ), rungs.length = N ∧ (∀ p ∈ rungs, 0 < p.1 ∧ 0 < p.2) ∧
        ∀ s : ℂ, s.re ≠ 0 → s * (aeval (s ^ 2) P / aeval (s ^ 2) Q) = cauerTypeIList rungs s
  | 0, _, _, hPQ => absurd hPQ.1 (by omega)
  | 1, P, Q, hPQ => by
    rcases hPQ with ⟨_, hPdeg_add, _, hPlc, hQlc, q, _, hq_neg, hQfac, _⟩
    have hPdeg : P.natDegree = 0 := by omega
    have hPeq : P = C P.leadingCoeff := by
      rw [leadingCoeff, hPdeg]; exact eq_C_of_natDegree_eq_zero hPdeg
    have hq0 : q 0 < 0 := hq_neg 0
    let L₁ : ℝ := Q.leadingCoeff / P.leadingCoeff
    let C₁ : ℝ := P.leadingCoeff / (-Q.leadingCoeff * q 0)
    have hL₁ : 0 < L₁ := div_pos hQlc hPlc; have hC₁ : 0 < C₁ := div_pos hPlc (by nlinarith)
    refine ⟨[(L₁, C₁)], rfl, by simp [hL₁, hC₁], fun s hs ↦ ?_⟩
    have hs0 : s ≠ 0 := fun h ↦ hs (by simp [h])
    have hsq : s ^ 2 - (q 0 : ℂ) ≠ 0 := sq_sub_ofReal_ne_zero hs hq0
    have hPne : (P.leadingCoeff : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hPlc.ne'
    have hQne : (Q.leadingCoeff : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hQlc.ne'
    have hqne : (q 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne
    rw [show aeval (s ^ 2) Q = (Q.leadingCoeff : ℂ) * (s ^ 2 - (q 0 : ℂ)) by rw [hQfac]; simp,
      show aeval (s ^ 2) P = (P.leadingCoeff : ℂ) by rw [hPeq]; simp]
    simp only [cauerTypeIList_cons, cauerTypeIList_nil, add_zero]; dsimp only [L₁, C₁]; push_cast
    field_simp [hs0, hPne, hQne, hqne, hsq]; rw [← sub_eq_add_neg, div_self hsq]
  | m + 2, P, Q, hPQ => by
    obtain ⟨L₁, C₁, P₁, R, hL₁, hC₁, hReq, hP₁eq, hP₁R, hPne, hRne⟩ := cauer_extract_step hPQ
    obtain ⟨rest, hlen, hpos, hrest⟩ := exists_cauerTypeIList_of_hasInterlacingNegRoots hP₁R
    refine ⟨(L₁, C₁) :: rest, by simp [hlen], fun p hp ↦
      (List.mem_cons.mp hp).elim (fun h ↦ h ▸ ⟨hL₁, hC₁⟩) (hpos p), fun s hs ↦ ?_⟩
    simp only [cauerTypeIList_cons, ← hrest s hs]
    have hs0 : s ≠ 0 := fun h ↦ hs (by simp [h])
    have hQrel : aeval (s ^ 2) R = aeval (s ^ 2) Q - (L₁ : ℂ) * s ^ 2 * aeval (s ^ 2) P := by
      rw [hReq]; simp [map_sub, map_mul, aeval_C, aeval_X]
    have hPrel : aeval (s ^ 2) P₁ = aeval (s ^ 2) P - (C₁ : ℂ) * aeval (s ^ 2) R := by
      rw [hP₁eq]; simp [map_sub, map_mul, aeval_C]
    have hP0 := hPne s hs; have hR0 := hRne s hs
    have hinner : s * (C₁ : ℂ) + s * (aeval (s ^ 2) P₁ / aeval (s ^ 2) R) =
        s * aeval (s ^ 2) P / aeval (s ^ 2) R := by rw [hPrel]; field_simp [hR0]; ring
    have houter : s * (L₁ : ℂ) + aeval (s ^ 2) R / (s * aeval (s ^ 2) P) =
        aeval (s ^ 2) Q / (s * aeval (s ^ 2) P) := by rw [hQrel]; field_simp [hs0, hP0]; ring
    rw [hinner, inv_div, houter, inv_div, mul_div_assoc]

/-- Foster numerator and denominator polynomials satisfy `HasInterlacingNegRoots`. -/
theorem hasInterlacingNegRoots_foster {N : ℕ} (hN : 1 ≤ N) {cap ω : Fin N → ℝ}
    (hcap : ∀ k, 0 < cap k) (hω : ∀ k, 0 < ω k) (hω_mono : StrictMono ω) :
    HasInterlacingNegRoots N (fosterNumPoly cap ω) (fosterDenomPoly ω) := by
  have hmon : ∀ a : ℝ, (X + C a).Monic := fun a ↦ by
    have h := monic_X_sub_C (-a); rwa [map_neg, sub_neg_eq_add] at h
  have hQ_lc : (fosterDenomPoly ω).leadingCoeff = 1 :=
    (monic_prod_of_monic _ _ fun k _ ↦ hmon (ω k ^ 2)).leadingCoeff
  have hQ_deg : (fosterDenomPoly ω).natDegree = N := by
    rw [fosterDenomPoly_def, natDegree_prod_of_monic _ _ (fun k _ ↦ hmon (ω k ^ 2))]
    simp only [natDegree_X_add_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
  let q : Fin N → ℝ := fun k ↦ -(ω (Fin.rev k) ^ 2)
  have hq_mono : StrictMono q := fun i j hij ↦ by
    have := hω_mono (Fin.rev_lt_rev.mpr hij); have := hω (Fin.rev j); dsimp [q]; nlinarith
  have hq_neg : ∀ k, q k < 0 := fun k ↦ neg_lt_zero.mpr (sq_pos_of_pos (hω (Fin.rev k)))
  have hQ_fac : fosterDenomPoly ω =
      C (fosterDenomPoly ω).leadingCoeff * ∏ k : Fin N, (X - C (q k)) := by
    rw [hQ_lc, map_one, one_mul, fosterDenomPoly_def]
    refine (Equiv.prod_comp Fin.revPerm fun k ↦ X + C (ω k ^ 2)).symm.trans ?_
    exact Finset.prod_congr rfl fun k _ ↦ by simp [q, Fin.revPerm_apply, sub_neg_eq_add]
  have hP_deg_le : (fosterNumPoly cap ω).natDegree ≤ N - 1 := by
    rw [fosterNumPoly_def]
    refine natDegree_sum_le_of_forall_le _ _ fun k _ ↦ le_trans natDegree_mul_le ?_
    rw [natDegree_C, zero_add, natDegree_prod_of_monic _ _ (fun j _ ↦ hmon (ω j ^ 2))]
    simp only [natDegree_X_add_C, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, le_refl]
  have hP_sign :
      ∀ j : Fin N, 0 < (-1 : ℝ) ^ (N - 1 - j.1) * (fosterNumPoly cap ω).eval (q j) := by
    intro j; let r : Fin N := Fin.rev j
    have hr_val : r.1 = N - 1 - j.1 := by have := Fin.val_rev j; omega
    have heval : (fosterNumPoly cap ω).eval (q j) =
        (cap r * ω r ^ 2) * ∏ m ∈ Finset.univ.erase r, (ω m ^ 2 - ω r ^ 2) := by
      rw [fosterNumPoly_def, ← coe_evalRingHom, map_sum, Finset.sum_eq_single r]
      · simp only [coe_evalRingHom, eval_mul, eval_C, eval_prod, eval_add, eval_X, q]
        congr 1; exact Finset.prod_congr rfl fun m _ ↦ by dsimp [r]; ring
      · intro k _ hkr
        simp only [coe_evalRingHom, eval_mul, eval_C, eval_prod, eval_add, eval_X]
        rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkr.symm, Finset.mem_univ r⟩)
          (by simp [q, r]), mul_zero]
      · exact fun h ↦ absurd (Finset.mem_univ r) h
    rw [heval, ← hr_val]
    have hne : ∀ m ∈ Finset.univ.erase r, ω m ^ 2 - ω r ^ 2 ≠ 0 := fun m hm h0 ↦ by
      rcases lt_or_gt_of_ne (Finset.mem_erase.mp hm).1 with hlt | hgt <;>
        nlinarith [hω_mono (by assumption), hω m, hω r]
    have hfilt : ((Finset.univ.erase r).filter fun m : Fin N ↦ ω m ^ 2 - ω r ^ 2 < 0) =
        Finset.Iio r := by
      ext m; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_Iio, sub_lt_zero]
      exact ⟨fun ⟨hmr, hlt⟩ ↦ (lt_or_gt_of_ne hmr).resolve_right
        fun hgt ↦ by nlinarith [hω_mono hgt, hω m, hω r],
        fun hlt ↦ ⟨hlt.ne, by nlinarith [hω_mono hlt, hω m, hω r]⟩⟩
    have hprod := mul_neg_one_pow_prod_pos (Finset.univ.erase r) (fun m ↦ ω m ^ 2 - ω r ^ 2) hne
    rw [hfilt, Fin.card_Iio] at hprod
    rw [show (-1 : ℝ) ^ r.1 * ((cap r * ω r ^ 2) *
        ∏ m ∈ Finset.univ.erase r, (ω m ^ 2 - ω r ^ 2)) =
        (cap r * ω r ^ 2) * ((-1 : ℝ) ^ r.1 *
        ∏ m ∈ Finset.univ.erase r, (ω m ^ 2 - ω r ^ 2)) by ring]
    exact mul_pos (mul_pos (hcap r) (sq_pos_of_pos (hω r))) hprod
  cases N with
  | zero => omega
  | succ d =>
    obtain ⟨hP_deg, hP_lc, _, _, _, _⟩ := interlacing_roots_of_alternating_signs
      (by simpa using hP_deg_le) hq_mono (by simpa [Nat.add_sub_cancel] using hP_sign)
    exact ⟨hN, by omega, hQ_deg, hP_lc, by rw [hQ_lc]; norm_num, q, hq_mono, hq_neg, hQ_fac,
      hP_sign⟩

/-- Existence of a positive `N`-rung Cauer Type I continued fraction realization for any lossless
Foster admittance with `C_inf = 0` and `N ≥ 1` distinct positive resonant frequencies. -/
theorem exists_cauerTypeI_of_foster {N : ℕ} (hN : 1 ≤ N) {cap ω : Fin N → ℝ}
    (hcap : ∀ k, 0 < cap k) (hω : ∀ k, 0 < ω k) (hω_mono : StrictMono ω) :
    ∃ (L C' : Fin N → ℝ), (∀ k, 0 < L k ∧ 0 < C' k) ∧
      ∀ s : ℂ, s.re ≠ 0 → fosterLosslessAdmittance 0 cap ω s = cauerTypeI L C' s := by
  obtain ⟨rungs, hlen, hpos, heq⟩ := exists_cauerTypeIList_of_hasInterlacingNegRoots
    (hasInterlacingNegRoots_foster hN hcap hω hω_mono)
  let L : Fin N → ℝ := fun k ↦ (rungs[k.1]'(by omega)).1
  let C' : Fin N → ℝ := fun k ↦ (rungs[k.1]'(by omega)).2
  have hofFn : List.ofFn (fun k : Fin N ↦ (L k, C' k)) = rungs :=
    List.ext_getElem (by simp [hlen]) fun i hi _ ↦ by simp [L, C']
  refine ⟨L, C', fun k ↦ hpos _ (List.getElem_mem (by omega)), fun s hs ↦ ?_⟩
  rw [fosterLosslessAdmittance_eq_rational 0 cap ω (fun k ↦ sq_add_ofReal_sq_ne_zero hs (ω k)),
    Complex.ofReal_zero, mul_zero, zero_add, heq s hs, cauerTypeI_def, hofFn]

/-- Existence of a positive `N`-rung Cauer Type II continued fraction realization for any lossless
Foster admittance with `C_inf > 0` and `N ≥ 1` distinct positive resonant frequencies. -/
theorem exists_cauerTypeII_of_foster {N : ℕ} (hN : 1 ≤ N) {C_inf : ℝ} (hC_inf : 0 < C_inf)
    {cap ω : Fin N → ℝ} (hcap : ∀ k, 0 < cap k) (hω : ∀ k, 0 < ω k) (hω_mono : StrictMono ω) :
    ∃ (C0 : ℝ) (L C' : Fin N → ℝ), 0 < C0 ∧ (∀ k, 0 < L k ∧ 0 < C' k) ∧
      ∀ s : ℂ, s.re ≠ 0 → fosterLosslessAdmittance C_inf cap ω s = cauerTypeII C0 L C' s := by
  obtain ⟨L, C', hpos, heq⟩ := exists_cauerTypeI_of_foster hN hcap hω hω_mono
  refine ⟨C_inf, L, C', hC_inf, hpos, fun s hs ↦ ?_⟩
  have h := heq s hs
  simp only [fosterLosslessAdmittance_apply, Complex.ofReal_zero, mul_zero, zero_add] at h
  simp only [fosterLosslessAdmittance_apply, cauerTypeII_apply, h]

/-! ### Section 5: High-Frequency Asymptotics and Uniqueness -/

private def cauerReal : List (ℝ × ℝ) → ℝ → ℝ
  | [], _ => 0
  | (L, cap) :: rest, σ => (σ * L + (σ * cap + cauerReal rest σ)⁻¹)⁻¹

private lemma cauerTypeIList_ofReal (rungs : List (ℝ × ℝ)) (σ : ℝ) :
    cauerTypeIList rungs (σ : ℂ) = (cauerReal rungs σ : ℂ) := by
  induction rungs with
  | nil => simp [cauerReal]
  | cons p rest ih => rcases p with ⟨L, cap⟩; simp [cauerTypeIList_cons, cauerReal, ih]

private lemma cauerReal_nonneg {rungs : List (ℝ × ℝ)}
    (hr : ∀ p ∈ rungs, 0 < p.1 ∧ 0 < p.2) {σ : ℝ} (hσ : 0 < σ) : 0 ≤ cauerReal rungs σ := by
  have hre := cauerTypeIList_re_nonneg hr (s := (σ : ℂ)) (by simpa using hσ)
  rwa [cauerTypeIList_ofReal, Complex.ofReal_re] at hre

private lemma tendsto_inv_sq_mul {c : ℝ} (hc : 0 < c) :
    Tendsto (fun σ : ℝ ↦ (σ ^ 2 * c)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (n := 2) (by norm_num)).atTop_mul_const hc)

private lemma tendsto_mul_cauerReal_atTop {L cap : ℝ} {rest : List (ℝ × ℝ)}
    (hL : 0 < L) (hcap : 0 < cap) (hrest : ∀ p ∈ rest, 0 < p.1 ∧ 0 < p.2) :
    Tendsto (fun σ : ℝ ↦ σ * cauerReal ((L, cap) :: rest) σ) atTop (𝓝 L⁻¹) := by
  have hrem : Tendsto (fun σ : ℝ ↦ (σ * (σ * cap + cauerReal rest σ))⁻¹) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_inv_sq_mul hcap)
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
          exact le_of_lt (inv_pos.mpr (mul_pos hσ
            (by linarith [mul_pos hσ hcap, cauerReal_nonneg hrest hσ]))))
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
          exact inv_anti₀ (mul_pos (sq_pos_of_pos hσ) hcap)
            (by nlinarith [cauerReal_nonneg hrest hσ]))
  refine ((show Tendsto (fun σ : ℝ ↦ L + (σ * (σ * cap + cauerReal rest σ))⁻¹) atTop (𝓝 L) by
    simpa using (tendsto_const_nhds (x := L)).add hrem).inv₀ hL.ne').congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
  have hw : 0 < σ * cap + cauerReal rest σ := by
    linarith [mul_pos hσ hcap, cauerReal_nonneg hrest hσ]
  have hne : σ * L + (σ * cap + cauerReal rest σ)⁻¹ ≠ 0 := by
    linarith [mul_pos hσ hL, inv_pos.mpr hw]
  simp only [cauerReal]; field_simp [hσ.ne', hw.ne', hne]

private lemma tendsto_cauerReal_div_atTop {rungs : List (ℝ × ℝ)}
    (hr : ∀ p ∈ rungs, 0 < p.1 ∧ 0 < p.2) :
    Tendsto (fun σ : ℝ ↦ cauerReal rungs σ / σ) atTop (𝓝 0) := by
  cases rungs with
  | nil => simp [cauerReal]
  | cons p rest =>
    rcases p with ⟨L, cap⟩; have hp := hr (L, cap) (by simp)
    have hrest : ∀ q ∈ rest, 0 < q.1 ∧ 0 < q.2 := fun q hq ↦ hr q (by simp [hq])
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_inv_sq_mul hp.1)
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
          exact div_nonneg (cauerReal_nonneg hr hσ) hσ.le)
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
          have hw : 0 < σ * cap + cauerReal rest σ := by
            linarith [mul_pos hσ hp.2, cauerReal_nonneg hrest hσ]
          have hinv : cauerReal ((L, cap) :: rest) σ ≤ (σ * L)⁻¹ :=
            inv_anti₀ (mul_pos hσ hp.1) (by linarith [inv_pos.mpr hw])
          calc cauerReal ((L, cap) :: rest) σ / σ ≤ (σ * L)⁻¹ / σ :=
                div_le_div_of_nonneg_right hinv hσ.le
            _ = (σ ^ 2 * L)⁻¹ := by field_simp [hσ.ne', hp.1.ne'])

private lemma eq_of_linear_add_cauerReal_eq {c₁ c₂ : ℝ} {r₁ r₂ : List (ℝ × ℝ)}
    (hr₁ : ∀ p ∈ r₁, 0 < p.1 ∧ 0 < p.2) (hr₂ : ∀ p ∈ r₂, 0 < p.1 ∧ 0 < p.2)
    (heq : ∀ σ : ℝ, 0 < σ → σ * c₁ + cauerReal r₁ σ = σ * c₂ + cauerReal r₂ σ) : c₁ = c₂ := by
  refine tendsto_nhds_unique (show Tendsto (fun σ : ℝ ↦ c₁ + cauerReal r₁ σ / σ) atTop (𝓝 c₁) by
    simpa using (tendsto_const_nhds (x := c₁)).add (tendsto_cauerReal_div_atTop hr₁)) ?_
  refine (show Tendsto (fun σ : ℝ ↦ c₂ + cauerReal r₂ σ / σ) atTop (𝓝 c₂) by
    simpa using (tendsto_const_nhds (x := c₂)).add (tendsto_cauerReal_div_atTop hr₂)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
  have hdiv := congrArg (· / σ) (heq σ hσ)
  simp only [add_div, mul_div_cancel_left₀ _ hσ.ne'] at hdiv; exact hdiv.symm

/-- Leading inductance extraction limit along the positive real axis: `σ * Y(σ) → L⁻¹`. -/
theorem tendsto_mul_cauerTypeIList_atTop {L cap : ℝ} {rest : List (ℝ × ℝ)}
    (hL : 0 < L) (hcap : 0 < cap) (hrest : ∀ p ∈ rest, 0 < p.1 ∧ 0 < p.2) :
    Tendsto (fun σ : ℝ ↦ ((σ : ℂ) * cauerTypeIList ((L, cap) :: rest) σ).re) atTop (𝓝 L⁻¹) :=
  (tendsto_mul_cauerReal_atTop hL hcap hrest).congr fun σ ↦ by
    rw [cauerTypeIList_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- High-frequency decay of `Y(σ) / σ` along the positive real axis for a positive ladder. -/
theorem tendsto_cauerTypeIList_div_atTop {rungs : List (ℝ × ℝ)}
    (hr : ∀ p ∈ rungs, 0 < p.1 ∧ 0 < p.2) :
    Tendsto (fun σ : ℝ ↦ (cauerTypeIList rungs σ).re / σ) atTop (𝓝 0) :=
  (tendsto_cauerReal_div_atTop hr).congr fun σ ↦ by rw [cauerTypeIList_ofReal, Complex.ofReal_re]

private lemma cauerReal_unique :
    ∀ {r₁ r₂ : List (ℝ × ℝ)},
      (∀ p ∈ r₁, 0 < p.1 ∧ 0 < p.2) → (∀ p ∈ r₂, 0 < p.1 ∧ 0 < p.2) →
      (∀ σ : ℝ, 0 < σ → cauerReal r₁ σ = cauerReal r₂ σ) → r₁ = r₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, hr₂, heq => by
    have hre := cauerTypeIList_re_pos hr₂ (List.cons_ne_nil _ _) (s := ((1 : ℝ) : ℂ)) (by simp)
    rw [cauerTypeIList_ofReal, Complex.ofReal_re] at hre
    linarith [show (0 : ℝ) = cauerReal _ 1 from heq 1 one_pos]
  | _ :: _, [], hr₁, _, heq => by
    have hre := cauerTypeIList_re_pos hr₁ (List.cons_ne_nil _ _) (s := ((1 : ℝ) : ℂ)) (by simp)
    rw [cauerTypeIList_ofReal, Complex.ofReal_re] at hre
    linarith [show cauerReal _ 1 = 0 from heq 1 one_pos]
  | (L₁, C₁) :: rest₁, (L₂, C₂) :: rest₂, hr₁, hr₂, heq => by
    have hp₁ := hr₁ (L₁, C₁) (by simp); have hp₂ := hr₂ (L₂, C₂) (by simp)
    have hrest₁ : ∀ q ∈ rest₁, 0 < q.1 ∧ 0 < q.2 := fun q hq ↦ hr₁ q (by simp [hq])
    have hrest₂ : ∀ q ∈ rest₂, 0 < q.1 ∧ 0 < q.2 := fun q hq ↦ hr₂ q (by simp [hq])
    have hL : L₁ = L₂ := inv_injective (tendsto_nhds_unique
      (tendsto_mul_cauerReal_atTop hp₁.1 hp₁.2 hrest₁)
      ((tendsto_mul_cauerReal_atTop hp₂.1 hp₂.2 hrest₂).congr' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ; rw [heq σ hσ])))
    subst hL
    have hinner : ∀ σ : ℝ, 0 < σ →
        σ * C₁ + cauerReal rest₁ σ = σ * C₂ + cauerReal rest₂ σ := fun σ hσ ↦ by
      have h1 := heq σ hσ; dsimp only [cauerReal] at h1
      exact inv_injective (by linarith [inv_injective h1])
    have hC : C₁ = C₂ := eq_of_linear_add_cauerReal_eq hrest₁ hrest₂ hinner
    subst hC; rw [cauerReal_unique hrest₁ hrest₂ fun σ hσ ↦ by linarith [hinner σ hσ]]

/-- Uniqueness of positive Cauer Type I continued fraction lists agreeing on `(0, ∞)`. -/
theorem cauerTypeIList_unique {r₁ r₂ : List (ℝ × ℝ)}
    (hr₁ : ∀ p ∈ r₁, 0 < p.1 ∧ 0 < p.2) (hr₂ : ∀ p ∈ r₂, 0 < p.1 ∧ 0 < p.2)
    (heq : ∀ σ : ℝ, 0 < σ → cauerTypeIList r₁ σ = cauerTypeIList r₂ σ) : r₁ = r₂ :=
  cauerReal_unique hr₁ hr₂ fun σ hσ ↦
    Complex.ofReal_injective (by simpa [cauerTypeIList_ofReal] using heq σ hσ)

/-- Uniqueness of positive `Fin N`-indexed Cauer Type I ladder parameters agreeing on `(0, ∞)`. -/
theorem cauerTypeI_unique {N : ℕ} {L₁ C₁ L₂ C₂ : Fin N → ℝ}
    (h₁ : ∀ k, 0 < L₁ k ∧ 0 < C₁ k) (h₂ : ∀ k, 0 < L₂ k ∧ 0 < C₂ k)
    (heq : ∀ σ : ℝ, 0 < σ → cauerTypeI L₁ C₁ σ = cauerTypeI L₂ C₂ σ) : L₁ = L₂ ∧ C₁ = C₂ := by
  have hlist := cauerTypeIList_unique (pos_ofFn_rungs h₁) (pos_ofFn_rungs h₂) heq
  have hpair : ∀ k : Fin N, (L₁ k, C₁ k) = (L₂ k, C₂ k) := fun k ↦ by
    simpa [List.getElem?_ofFn] using congrArg (fun l : List (ℝ × ℝ) ↦ l[k.1]?) hlist
  exact ⟨funext fun k ↦ congrArg Prod.fst (hpair k), funext fun k ↦ congrArg Prod.snd (hpair k)⟩

/-- Uniqueness of Cauer Type II parameters `(C0, L, cap)` with positive `L, cap` on `(0, ∞)`. -/
theorem cauerTypeII_unique {N : ℕ} {C0₁ C0₂ : ℝ} {L₁ C₁ L₂ C₂ : Fin N → ℝ}
    (h₁ : ∀ k, 0 < L₁ k ∧ 0 < C₁ k) (h₂ : ∀ k, 0 < L₂ k ∧ 0 < C₂ k)
    (heq : ∀ σ : ℝ, 0 < σ → cauerTypeII C0₁ L₁ C₁ σ = cauerTypeII C0₂ L₂ C₂ σ) :
    C0₁ = C0₂ ∧ L₁ = L₂ ∧ C₁ = C₂ := by
  have hC0 : C0₁ = C0₂ := eq_of_linear_add_cauerReal_eq (pos_ofFn_rungs h₁) (pos_ofFn_rungs h₂)
    fun σ hσ ↦ by
      have h := heq σ hσ
      simp only [cauerTypeII_apply, cauerTypeI_def, cauerTypeIList_ofReal] at h
      exact_mod_cast h
  subst hC0; exact ⟨rfl, cauerTypeI_unique h₁ h₂ fun σ hσ ↦ add_left_cancel (heq σ hσ)⟩

/-- Existence and uniqueness of the Cauer Type I continued fraction expansion of a lossless Foster
driving-point admittance without a shunt capacitor (`C_inf = 0`). -/
theorem cauer_expansion_typeI_exists_unique {N : ℕ} (hN : 1 ≤ N) {cap ω : Fin N → ℝ}
    (hcap : ∀ k, 0 < cap k) (hω : ∀ k, 0 < ω k) (hω_mono : StrictMono ω) :
    ∃! p : (Fin N → ℝ) × (Fin N → ℝ), (∀ k, 0 < p.1 k ∧ 0 < p.2 k) ∧
      ∀ s : ℂ, 0 < s.re → fosterLosslessAdmittance 0 cap ω s = cauerTypeI p.1 p.2 s := by
  obtain ⟨L, C', hpos, heq⟩ := exists_cauerTypeI_of_foster hN hcap hω hω_mono
  refine ⟨(L, C'), ⟨hpos, fun s hs ↦ heq s hs.ne'⟩, fun ⟨L₂, C₂⟩ ⟨hpos₂, heq₂⟩ ↦ ?_⟩
  obtain ⟨hL, hC'⟩ := cauerTypeI_unique hpos₂ hpos fun σ hσ ↦ by
    have hσre : 0 < (σ : ℂ).re := by simpa using hσ
    rw [← heq₂ σ hσre, heq σ hσre.ne']
  exact Prod.ext hL hC'

/-- Existence and uniqueness of the Cauer Type II continued fraction expansion of a lossless
Foster driving-point admittance with positive shunt capacitance `C_inf > 0`. -/
theorem cauer_expansion_typeII_exists_unique {N : ℕ} (hN : 1 ≤ N) {C_inf : ℝ}
    (hC_inf : 0 < C_inf) {cap ω : Fin N → ℝ} (hcap : ∀ k, 0 < cap k) (hω : ∀ k, 0 < ω k)
    (hω_mono : StrictMono ω) :
    ∃! p : ℝ × (Fin N → ℝ) × (Fin N → ℝ), 0 < p.1 ∧ (∀ k, 0 < p.2.1 k ∧ 0 < p.2.2 k) ∧
      ∀ s : ℂ, 0 < s.re →
        fosterLosslessAdmittance C_inf cap ω s = cauerTypeII p.1 p.2.1 p.2.2 s := by
  obtain ⟨C0, L, C', hC0, hpos, heq⟩ := exists_cauerTypeII_of_foster hN hC_inf hcap hω hω_mono
  refine ⟨(C0, L, C'), ⟨hC0, hpos, fun s hs ↦ heq s hs.ne'⟩, ?_⟩
  rintro ⟨C0₂, L₂, C₂⟩ ⟨_, hpos₂, heq₂⟩
  obtain ⟨hC0eq, hLeq, hCeq⟩ := cauerTypeII_unique hpos₂ hpos fun σ hσ ↦ by
    have hσre : 0 < (σ : ℂ).re := by simpa using hσ
    rw [← heq₂ σ hσre, heq σ hσre.ne']
  exact Prod.ext hC0eq (Prod.ext hLeq hCeq)

/-! ### Section 6: Concrete Single-Mode and Two-Mode Realizations -/

/-- Exact closed-form single-mode (`N = 1`) Cauer Type I realization of a series LC branch. -/
theorem cauer_expansion_typeI_one_mode {C₁ ω₁ : ℝ} (hC₁ : 0 < C₁) (hω₁ : 0 < ω₁) {s : ℂ}
    (hs : 0 < s.re) :
    fosterLosslessAdmittance 0 (fun _ : Fin 1 ↦ C₁) (fun _ : Fin 1 ↦ ω₁) s =
      cauerTypeI (fun _ : Fin 1 ↦ (C₁ * ω₁ ^ 2)⁻¹) (fun _ : Fin 1 ↦ C₁) s := by
  have hs0 : s ≠ 0 := fun h ↦ hs.ne' (by simp [h])
  have hden : s ^ 2 + (ω₁ : ℂ) ^ 2 ≠ 0 := sq_add_ofReal_sq_ne_zero hs.ne' ω₁
  have hC1c : (C₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC₁.ne'
  have hω1c : (ω₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω₁.ne'
  simp only [fosterLosslessAdmittance_apply, cauerTypeI_def, List.ofFn_succ, List.ofFn_zero,
    cauerTypeIList_cons, cauerTypeIList_nil, Fin.sum_univ_one, Complex.ofReal_zero, mul_zero,
    zero_add, add_zero]
  push_cast; field_simp [hs0, hden, hC1c, hω1c]

/-- Non-vacuity witness on a two-mode Foster network (`ω = (1, 2)`, `cap = (1, 1)`, `C_inf = 1`),
confirming joint inhabitation of `HasInterlacingNegRoots` and the Type II Cauer expansion. -/
theorem cauer_expansion_two_mode_witness :
    HasInterlacingNegRoots 2 (fosterNumPoly ![1, 1] ![1, 2]) (fosterDenomPoly ![1, 2]) ∧
    ∃! p : ℝ × (Fin 2 → ℝ) × (Fin 2 → ℝ), 0 < p.1 ∧ (∀ k, 0 < p.2.1 k ∧ 0 < p.2.2 k) ∧
      ∀ s : ℂ, 0 < s.re →
        fosterLosslessAdmittance 1 ![1, 1] ![1, 2] s = cauerTypeII p.1 p.2.1 p.2.2 s := by
  have hC : ∀ k : Fin 2, 0 < (![(1 : ℝ), 1] : Fin 2 → ℝ) k := fun k ↦ by fin_cases k <;> norm_num
  have hω : ∀ k : Fin 2, 0 < (![(1 : ℝ), 2] : Fin 2 → ℝ) k := fun k ↦ by fin_cases k <;> norm_num
  have hω_mono : StrictMono (![(1 : ℝ), 2] : Fin 2 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  exact ⟨hasInterlacingNegRoots_foster (by norm_num) hC hω hω_mono,
    cauer_expansion_typeII_exists_unique (by norm_num) one_pos hC hω hω_mono⟩

end

end Papers.arxiv_2601_04407

end
