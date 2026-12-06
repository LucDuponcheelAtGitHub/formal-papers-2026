module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy S. Trudgian, Sebastian Zuniga
   Alterman, "Low Lying Zeros of Dedekind Zeta Functions", arXiv:2610.16010,
   https://arxiv.org/abs/2610.16010. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_16010.IntervalSoundnessBasic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Soundness Proofs for $\Delta_{\mathbb{C}}$, $\Delta_{\mathbb{R}}$, $W_\theta$, and $S_N$ Checkers

This module proves real-analysis soundness theorems under standard Lean axioms for the certified
interval evaluators and adaptive checkers of $\Delta_{\mathbb{C}}$, $\Delta_{\mathbb{R}}$,
$W_\theta$, and $S_N(t)$ defined in `Papers.«arxiv-2610.16010».IntervalCertificates`:

1. Certified positivity of $\Delta_{\mathbb{C}}$ and $\Delta_{\mathbb{R}}$
   (`mem_deltaCUnshiftedTermSI`, `mem_deltaCFiniteSumSI`, `deltaC_pos_of_cert`,
   `deltaR_pos_of_cert`).
2. Certified positivity of $W_\theta(x)$ (`mem_wThetaPointSI`, `wTheta_pos_of_cert`).
3. Pointwise and second-derivative enclosures for the partial prime sum $S_N(t)$
   (`mem_partialPrimeSumPointSI`, `hasDerivAt_partialPrimeSum`,
   `hasDerivAt_partialPrimeSumDeriv1`, `mem_partialPrimeSumDeriv2SI`), the 1D second-order
   secant lower bound (`secant_lower_bound_of_deriv2_le`), and adaptive bisection soundness
   (`partialPrimeSum_nonneg_of_adaptive_cert`).

## Main declarations

* `Papers.«arxiv-2610.16010».mem_deltaCUnshiftedTermSI`,
  `Papers.«arxiv-2610.16010».mem_deltaCFiniteSumSI`,
  `Papers.«arxiv-2610.16010».deltaC_pos_of_cert`,
  `Papers.«arxiv-2610.16010».deltaR_pos_of_cert`.
* `Papers.«arxiv-2610.16010».mem_wThetaPointSI`,
  `Papers.«arxiv-2610.16010».wTheta_pos_of_cert`.
* `Papers.«arxiv-2610.16010».wThetaDeriv1`, `Papers.«arxiv-2610.16010».wThetaDeriv2`,
  `Papers.«arxiv-2610.16010».partialPrimeSumDeriv1`,
  `Papers.«arxiv-2610.16010».partialPrimeSumDeriv2`,
  `Papers.«arxiv-2610.16010».hasDerivAt_partialPrimeSum`,
  `Papers.«arxiv-2610.16010».hasDerivAt_partialPrimeSumDeriv1`,
  `Papers.«arxiv-2610.16010».mem_partialPrimeSumPointSI`,
  `Papers.«arxiv-2610.16010».mem_partialPrimeSumDeriv2SI`,
  `Papers.«arxiv-2610.16010».secant_lower_bound_of_deriv2_le`,
  `Papers.«arxiv-2610.16010».partialPrimeSum_nonneg_of_adaptive_cert`.

## Source correspondence

Source: `arXiv:2610.16010v2` (`Trudgian_Zuniga-Alterman_v2.tex`), Section 6 (`\label{outputs}`)
and Section 7 (`\label{numerics}`): soundness of the interval-arithmetic checkers for
$\Delta_{\mathbb{C}}$, $\Delta_{\mathbb{R}}$, $W_\theta$, and $S_{Kv}$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2610_16010

/-! ### 1. Soundness of $\Delta_{\mathbb{C}}$ and $\Delta_{\mathbb{R}}$ certificates -/

private lemma deltaCUnshiftedTermSI_eq (S m : ℕ) (a₀I dI d2I a₂I : ScaledInterval) (n : ℕ) :
    deltaCUnshiftedTermSI S m a₀I dI d2I a₂I n =
      let nI := ScaledInterval.ofInt S (n : ℤ)
      (dI.div? S (a₀I.add nI)).bind fun uI ↦
        (log1pSubSI S m uI).bind fun logSub ↦
          let a2nSq := (a₂I.add nI).sq S
          (d2I.div? S (siScaleInt 2 a2nSq)).bind fun quad ↦
            some (logSub.neg.sub quad) := rfl

/-- Soundness of `deltaCUnshiftedTermSI` enclosing the $n$-th unshifted summand
`deltaCUnshiftedTerm a₀ a₁ a₂ n`. -/
theorem mem_deltaCUnshiftedTermSI {S m n : ℕ} {a₀I dI d2I a₂I I : ScaledInterval}
    {a₀ a₁ a₂ : ℝ} (hS : 0 < S)
    (ha₀I : a₀I.mem S a₀) (hdI : dI.mem S (a₁ - a₀)) (hd2I : d2I.mem S ((a₁ - a₀) ^ 2))
    (ha₂I : a₂I.mem S a₂) (ha₀ : 0 < a₀) (ha₁ : 0 < a₁)
    (hres : deltaCUnshiftedTermSI S m a₀I dI d2I a₂I n = some I) :
    I.mem S (deltaCUnshiftedTerm a₀ a₁ a₂ n) := by
  rw [deltaCUnshiftedTermSI_eq] at hres
  set nI := ScaledInterval.ofInt S (n : ℤ)
  cases huI : dI.div? S (a₀I.add nI) with
  | none => simp [huI] at hres
  | some uI =>
    simp only [huI, Option.bind_some] at hres
    cases hlogSub : log1pSubSI S m uI with
    | none => simp [hlogSub] at hres
    | some logSub =>
      simp only [hlogSub, Option.bind_some] at hres
      cases hquad : d2I.div? S (siScaleInt 2 ((a₂I.add nI).sq S)) with
      | none => simp [hquad] at hres
      | some quad =>
        simp only [hquad, Option.bind_some, Option.some.injEq] at hres
        subst hres
        have hnI : nI.mem S (n : ℝ) := by simpa [nI] using ScaledInterval.mem_ofInt hS (n : ℤ)
        have ha₀n : 0 < a₀ + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
        have ha₁n : 0 < a₁ + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
        set u : ℝ := (a₁ - a₀) / (a₀ + (n : ℝ))
        have hu1 : 1 + u = (a₁ + (n : ℝ)) / (a₀ + (n : ℝ)) := by
          dsimp only [u]; field_simp [ha₀n.ne']; ring
        have hu_gt : -1 < u := by
          have hpos : 0 < 1 + u := by rw [hu1]; positivity
          linarith
        have huMem : uI.mem S u :=
          ScaledInterval.mem_div? hS huI hdI (ScaledInterval.mem_add ha₀I hnI)
        have hlogMem : logSub.mem S (Real.log (1 + u) - u) :=
          mem_log1pSubSI hS huMem hu_gt hlogSub
        have hden : (siScaleInt 2 ((a₂I.add nI).sq S)).mem S (2 * (a₂ + (n : ℝ)) ^ 2) := by
          simpa using mem_siScaleInt (ScaledInterval.mem_sq hS (ScaledInterval.mem_add ha₂I hnI)) 2
        have hquadMem : quad.mem S ((a₁ - a₀) ^ 2 / (2 * (a₂ + (n : ℝ)) ^ 2)) :=
          ScaledInterval.mem_div? hS hquad hd2I hden
        have hval :
            -(Real.log (1 + u) - u) - (a₁ - a₀) ^ 2 / (2 * (a₂ + (n : ℝ)) ^ 2) =
              deltaCUnshiftedTerm a₀ a₁ a₂ n := by
          rw [deltaCUnshiftedTerm_def, hu1]; dsimp only [u]; ring
        rw [← hval]
        exact ScaledInterval.mem_sub (ScaledInterval.mem_neg hlogMem) hquadMem

private noncomputable def deltaCShiftedTerm (σ : ℝ × ℝ × ℝ) (h η : ℝ) (n : ℕ) : ℝ :=
  deltaCUnshiftedTerm σ.1 σ.2.1 σ.2.2 n -
    η * deltaCUnshiftedTerm (σ.1 + h) (σ.2.1 + h) (σ.2.2 + h) n

private lemma mem_deltaCSumAux {S m : ℕ} (hS : 0 < S)
    {σ₀I dI d2I σ₂I σ₀hI σ₂hI ηI : ScaledInterval} {etaZero : Bool}
    {σ : ℝ × ℝ × ℝ} {h η : ℝ}
    (hσ₀I : σ₀I.mem S σ.1) (hdI : dI.mem S (σ.2.1 - σ.1))
    (hd2I : d2I.mem S ((σ.2.1 - σ.1) ^ 2)) (hσ₂I : σ₂I.mem S σ.2.2)
    (hσ₀hI : σ₀hI.mem S (σ.1 + h)) (hσ₂hI : σ₂hI.mem S (σ.2.2 + h))
    (hηI : ηI.mem S η) (hetaZero : etaZero = true → η = 0)
    (h0 : 0 < σ.1) (h1 : 0 < σ.2.1) (hh : 0 ≤ h) :
    ∀ (N : ℕ) (acc res : ScaledInterval) (v : ℝ),
      acc.mem S v →
      deltaCSumAux S m σ₀I dI d2I σ₂I σ₀hI σ₂hI ηI etaZero N acc = some res →
      res.mem S (v + ∑ n ∈ Finset.range N, deltaCShiftedTerm σ h η n)
  | 0, acc, res, v, hacc, hres => by
    unfold deltaCSumAux at hres
    rw [Option.some.injEq] at hres
    subst hres; simpa using hacc
  | n + 1, acc, res, v, hacc, hres => by
    unfold deltaCSumAux at hres
    cases ht1 : deltaCUnshiftedTermSI S m σ₀I dI d2I σ₂I n with
    | none => simp [ht1] at hres
    | some t1 =>
      simp only [ht1, bind, Option.bind] at hres
      have ht1Mem := mem_deltaCUnshiftedTermSI hS hσ₀I hdI hd2I hσ₂I h0 h1 ht1
      split_ifs at hres with hez
      · have hstep : (acc.add t1).mem S (v + deltaCShiftedTerm σ h η n) := by
          simpa [deltaCShiftedTerm, hetaZero hez] using ScaledInterval.mem_add hacc ht1Mem
        have hih := mem_deltaCSumAux hS hσ₀I hdI hd2I hσ₂I hσ₀hI hσ₂hI hηI hetaZero h0 h1 hh
          n (acc.add t1) res _ hstep hres
        rwa [Finset.sum_range_succ, ← add_assoc, add_right_comm v]
      · cases ht2 : deltaCUnshiftedTermSI S m σ₀hI dI d2I σ₂hI n with
        | none => simp [ht2] at hres
        | some t2 =>
          simp only [ht2] at hres
          have hdShift : dI.mem S ((σ.2.1 + h) - (σ.1 + h)) := by
            simpa [add_sub_add_right_eq_sub] using hdI
          have hd2Shift : d2I.mem S (((σ.2.1 + h) - (σ.1 + h)) ^ 2) := by
            simpa [add_sub_add_right_eq_sub] using hd2I
          have ht2Mem := mem_deltaCUnshiftedTermSI hS hσ₀hI hdShift hd2Shift hσ₂hI
            (by linarith) (by linarith) ht2
          have htermMem : (t1.sub (ηI.mul S t2)).mem S (deltaCShiftedTerm σ h η n) :=
            ScaledInterval.mem_sub ht1Mem (ScaledInterval.mem_mul hS hηI ht2Mem)
          have hih := mem_deltaCSumAux hS hσ₀I hdI hd2I hσ₂I hσ₀hI hσ₂hI hηI hetaZero h0 h1 hh
            n (acc.add (t1.sub (ηI.mul S t2))) res _ (ScaledInterval.mem_add hacc htermMem) hres
          rwa [Finset.sum_range_succ, ← add_assoc, add_right_comm v]

private lemma eq_zero_of_decide_bounds {S : ℕ} {I : ScaledInterval} {x : ℝ} (hx : I.mem S x)
    (hdec : decide (I.lo = 0 ∧ I.hi = 0) = true) : x = 0 := by
  obtain ⟨hlo, hhi⟩ := of_decide_eq_true hdec
  have h1 := hx.1; have h2 := hx.2
  rw [hlo, Int.cast_zero, zero_div] at h1; rw [hhi, Int.cast_zero, zero_div] at h2
  linarith

private lemma deltaCFiniteSumSI_eq (S m : ℕ) (σ₀I σ₁I σ₂I hI ηI : ScaledInterval) (N : ℕ) :
    deltaCFiniteSumSI S m σ₀I σ₁I σ₂I hI ηI N =
      let dI := σ₁I.sub σ₀I; let d2I := dI.sq S; let d3I := d2I.mul S dI
      let σ₀hI := σ₀I.add hI; let σ₂hI := σ₂I.add hI
      let etaZero := decide (ηI.lo = 0 ∧ ηI.hi = 0)
      (deltaCSumAux S m σ₀I dI d2I σ₂I σ₀hI σ₂hI ηI etaZero N (ScaledInterval.ofInt S 0)).bind
        fun sumIv ↦
        let aI := σ₀I.add (ScaledInterval.ofInt S ((N : ℤ) - 1))
        let a2I := aI.sq S; let a3I := a2I.mul S aI
        let omEta := (ScaledInterval.ofInt S 1).sub ηI
        ((omEta.mul S d3I).div? S (siScaleInt 6 a2I)).bind fun tail1 ↦
          (((ηI.mul S d3I).mul S hI).div? S (siScaleInt 3 a3I)).bind fun tail2 ↦
            some ((sumIv.sub tail1).sub tail2) := rfl

/-- Soundness of `deltaCFiniteSumSI` enclosing the truncated lower bound on
$\Delta_{\mathbb{C}}(\boldsymbol{\sigma}; h, \eta)$ from `deltaC_tail_lower_bound`. -/
theorem mem_deltaCFiniteSumSI {S m N : ℕ} {σ₀I σ₁I σ₂I hI ηI I : ScaledInterval}
    {σ : ℝ × ℝ × ℝ} {h η : ℝ} (hS : 0 < S)
    (hσ₀I : σ₀I.mem S σ.1) (hσ₁I : σ₁I.mem S σ.2.1) (hσ₂I : σ₂I.mem S σ.2.2)
    (hhI : hI.mem S h) (hηI : ηI.mem S η)
    (h0 : 0 < σ.1) (h1 : 0 < σ.2.1) (hh : 0 ≤ h)
    (hres : deltaCFiniteSumSI S m σ₀I σ₁I σ₂I hI ηI N = some I) :
    I.mem S
      (∑ n ∈ Finset.range N,
          (deltaCUnshiftedTerm σ.1 σ.2.1 σ.2.2 n -
            η * deltaCUnshiftedTerm (σ.1 + h) (σ.2.1 + h) (σ.2.2 + h) n) -
        (1 - η) * (σ.2.1 - σ.1) ^ 3 / (6 * (σ.1 + N - 1) ^ 2) -
        η * (σ.2.1 - σ.1) ^ 3 * h / (3 * (σ.1 + N - 1) ^ 3)) := by
  rw [deltaCFiniteSumSI_eq] at hres
  dsimp only at hres
  set dI := σ₁I.sub σ₀I; set d2I := dI.sq S; set d3I := d2I.mul S dI
  set σ₀hI := σ₀I.add hI; set σ₂hI := σ₂I.add hI
  set etaZero := decide (ηI.lo = 0 ∧ ηI.hi = 0)
  cases hsum : deltaCSumAux S m σ₀I dI d2I σ₂I σ₀hI σ₂hI ηI etaZero N
      (ScaledInterval.ofInt S 0) with
  | none => simp [hsum] at hres
  | some sumIv =>
    simp only [hsum, Option.bind_some] at hres
    set aI := σ₀I.add (ScaledInterval.ofInt S ((N : ℤ) - 1))
    set a2I := aI.sq S; set a3I := a2I.mul S aI
    set omEta := (ScaledInterval.ofInt S 1).sub ηI
    cases htail1 : (omEta.mul S d3I).div? S (siScaleInt 6 a2I) with
    | none => simp [htail1] at hres
    | some tail1 =>
      simp only [htail1, Option.bind_some] at hres
      cases htail2 : ((ηI.mul S d3I).mul S hI).div? S (siScaleInt 3 a3I) with
      | none => simp [htail2] at hres
      | some tail2 =>
        simp only [htail2, Option.bind_some, Option.some.injEq] at hres
        subst hres
        have hdI : dI.mem S (σ.2.1 - σ.1) := ScaledInterval.mem_sub hσ₁I hσ₀I
        have hd2I : d2I.mem S ((σ.2.1 - σ.1) ^ 2) := ScaledInterval.mem_sq hS hdI
        have hd3I : d3I.mem S ((σ.2.1 - σ.1) ^ 3) := by
          simpa [pow_succ] using ScaledInterval.mem_mul hS hd2I hdI
        have hzero : (ScaledInterval.ofInt S 0).mem S 0 := by
          simpa using ScaledInterval.mem_ofInt hS 0
        have hsumMem := mem_deltaCSumAux hS hσ₀I hdI hd2I hσ₂I
          (ScaledInterval.mem_add hσ₀I hhI) (ScaledInterval.mem_add hσ₂I hhI)
          hηI (eq_zero_of_decide_bounds hηI) h0 h1 hh N _ sumIv 0 hzero hsum
        rw [zero_add] at hsumMem
        have hNm1 : (ScaledInterval.ofInt S ((N : ℤ) - 1)).mem S ((N : ℝ) - 1) := by
          simpa using ScaledInterval.mem_ofInt hS ((N : ℤ) - 1)
        have haI : aI.mem S (σ.1 + N - 1) := by
          simpa [add_sub_assoc] using ScaledInterval.mem_add hσ₀I hNm1
        have ha2I : a2I.mem S ((σ.1 + N - 1) ^ 2) := ScaledInterval.mem_sq hS haI
        have ha3I : a3I.mem S ((σ.1 + N - 1) ^ 3) := by
          simpa [pow_succ] using ScaledInterval.mem_mul hS ha2I haI
        have h1I : (ScaledInterval.ofInt S 1).mem S 1 := by
          simpa using ScaledInterval.mem_ofInt hS 1
        have homEta : omEta.mem S (1 - η) := ScaledInterval.mem_sub h1I hηI
        have htail1Mem : tail1.mem S ((1 - η) * (σ.2.1 - σ.1) ^ 3 / (6 * (σ.1 + N - 1) ^ 2)) :=
          ScaledInterval.mem_div? hS htail1 (ScaledInterval.mem_mul hS homEta hd3I)
            (by simpa using mem_siScaleInt ha2I 6)
        have htail2Mem : tail2.mem S (η * (σ.2.1 - σ.1) ^ 3 * h / (3 * (σ.1 + N - 1) ^ 3)) :=
          ScaledInterval.mem_div? hS htail2
            (ScaledInterval.mem_mul hS (ScaledInterval.mem_mul hS hηI hd3I) hhI)
            (by simpa using mem_siScaleInt ha3I 3)
        exact ScaledInterval.mem_sub (ScaledInterval.mem_sub hsumMem htail1Mem) htail2Mem

private lemma checkDeltaCPos_eq (S m : ℕ) (σ₀I σ₁I σ₂I hI ηI : ScaledInterval) (N : ℕ) :
    checkDeltaCPos S m σ₀I σ₁I σ₂I hI ηI N =
      match deltaCFiniteSumSI S m σ₀I σ₁I σ₂I hI ηI N with
      | some I => I.isPos
      | none => false := rfl

/-- Soundness of `checkDeltaCPos`: a passing certificate establishes
$\Delta_{\mathbb{C}}(\boldsymbol{\sigma}; h, \eta) > 0$. -/
theorem deltaC_pos_of_cert {S m N : ℕ} {σ₀I σ₁I σ₂I hI ηI : ScaledInterval}
    {σ : ℝ × ℝ × ℝ} {h η : ℝ} (hS : 0 < S)
    (hσ₀I : σ₀I.mem S σ.1) (hσ₁I : σ₁I.mem S σ.2.1) (hσ₂I : σ₂I.mem S σ.2.2)
    (hhI : hI.mem S h) (hηI : ηI.mem S η)
    (h0 : 0 < σ.1) (h01 : σ.1 < σ.2.1) (h02 : σ.1 ≤ σ.2.2)
    (hh : 0 ≤ h) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hN : 1 ≤ N)
    (hcert : checkDeltaCPos S m σ₀I σ₁I σ₂I hI ηI N = true) :
    0 < deltaC σ h η := by
  rw [checkDeltaCPos_eq] at hcert
  cases hres : deltaCFiniteSumSI S m σ₀I σ₁I σ₂I hI ηI N with
  | none => simp [hres] at hcert
  | some I =>
    simp only [hres] at hcert
    have hmem := mem_deltaCFiniteSumSI hS hσ₀I hσ₁I hσ₂I hhI hηI h0 (lt_trans h0 h01) hh hres
    exact lt_of_lt_of_le (ScaledInterval.pos_of_isPos hS hcert hmem)
      (deltaC_tail_lower_bound h0 h01 h02 hh hη0 hη1 hN)

/-- Soundness of `checkDeltaRPos`: a passing certificate establishes
$\Delta_{\mathbb{R}}(\boldsymbol{\sigma}; h, \eta) > 0$. -/
theorem deltaR_pos_of_cert {S m N : ℕ} {σ₀I σ₁I σ₂I hI ηI : ScaledInterval}
    {σ : ℝ × ℝ × ℝ} {h η : ℝ} (hS : 0 < S)
    (hσ₀I : σ₀I.mem S σ.1) (hσ₁I : σ₁I.mem S σ.2.1) (hσ₂I : σ₂I.mem S σ.2.2)
    (hhI : hI.mem S h) (hηI : ηI.mem S η)
    (h0 : 0 < σ.1) (h01 : σ.1 < σ.2.1) (h02 : σ.1 ≤ σ.2.2)
    (hh : 0 ≤ h) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hN : 1 ≤ N)
    (hcert : checkDeltaRPos S m σ₀I σ₁I σ₂I hI ηI N = true) :
    0 < deltaR σ h η := by
  rw [deltaR_eq_deltaC_half]
  exact deltaC_pos_of_cert hS
    (mem_siDivNat hS hσ₀I (by decide : 0 < 2))
    (mem_siDivNat hS hσ₁I (by decide : 0 < 2))
    (mem_siDivNat hS hσ₂I (by decide : 0 < 2))
    (mem_siDivNat hS hhI (by decide : 0 < 2))
    hηI (by linarith) (by linarith) (by linarith) (by linarith) hη0 hη1 hN hcert

/-! ### 2. Soundness of $W_\theta$ certificates -/

/-- Soundness of `wThetaPointSI` enclosing $W_\theta(x)$ for $\theta \ge 0$ and $x \ge 0$. -/
theorem mem_wThetaPointSI {S : ℕ} {θI xI : ScaledInterval} {θ x : ℝ} (hS : 0 < S)
    (hθI : θI.mem S θ) (hxI : xI.mem S x) (hθ : 0 ≤ θ) (hx : 0 ≤ x) :
    (wThetaPointSI S θI xI).mem S (wTheta θ x) := by
  have h1 : (ScaledInterval.ofInt S 1).mem S 1 := by simpa using ScaledInterval.mem_ofInt hS 1
  have he1 : (expNegSI S xI).mem S (Real.exp (-x)) := mem_expNegSI hS hxI hx
  have he2 : (expNegSI S (θI.mul S xI)).mem S (Real.exp (-(θ * x))) :=
    mem_expNegSI hS (ScaledInterval.mem_mul hS hθI hxI) (mul_nonneg hθ hx)
  have hhalfX2 : (siDivNat (xI.sq S) 2).mem S (x ^ 2 / 2) := by
    simpa using mem_siDivNat hS (ScaledInterval.mem_sq hS hxI) (by decide : 0 < 2)
  have hmem := ScaledInterval.mem_sub
    (ScaledInterval.mem_add (ScaledInterval.mem_sub hxI h1) he1)
    (ScaledInterval.mem_mul hS hhalfX2 he2)
  have hval : x - 1 + Real.exp (-x) - x ^ 2 / 2 * Real.exp (-(θ * x)) = wTheta θ x := by
    rw [wTheta_def, neg_mul]; ring
  rwa [hval] at hmem

/-- Soundness of `checkWThetaPos`: a passing certificate establishes $W_\theta(x) > 0$. -/
theorem wTheta_pos_of_cert {S : ℕ} {θI xI : ScaledInterval} {θ x : ℝ} (hS : 0 < S)
    (hθI : θI.mem S θ) (hxI : xI.mem S x) (hθ : 0 ≤ θ) (hx : 0 ≤ x)
    (hcert : checkWThetaPos S θI xI = true) :
    0 < wTheta θ x :=
  ScaledInterval.pos_of_isPos hS hcert (mem_wThetaPointSI hS hθI hxI hθ hx)

/-! ### 3. Soundness of partial prime sum $S_N(t)$ and adaptive secant bisection -/

/-- First derivative $W_\theta'(x)$ of $W_\theta(x)$ with respect to $x$. -/
noncomputable def wThetaDeriv1 (θ x : ℝ) : ℝ :=
  1 - Real.exp (-x) - x * (1 - θ * x / 2) * Real.exp (-θ * x)

/-- Unfolding equation for `wThetaDeriv1`. -/
theorem wThetaDeriv1_def (θ x : ℝ) :
    wThetaDeriv1 θ x = 1 - Real.exp (-x) - x * (1 - θ * x / 2) * Real.exp (-θ * x) := by rfl

/-- Second derivative $W_\theta''(x)$ of $W_\theta(x)$ with respect to $x$. -/
noncomputable def wThetaDeriv2 (θ x : ℝ) : ℝ :=
  Real.exp (-x) - (1 - 2 * (θ * x) + (θ * x) ^ 2 / 2) * Real.exp (-θ * x)

/-- Unfolding equation for `wThetaDeriv2`. -/
theorem wThetaDeriv2_def (θ x : ℝ) :
    wThetaDeriv2 θ x =
      Real.exp (-x) - (1 - 2 * (θ * x) + (θ * x) ^ 2 / 2) * Real.exp (-θ * x) := by rfl

private noncomputable def ppsTerm (σ : ℝ × ℝ × ℝ) (h η : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  let k : ℝ := (m : ℝ) + 1
  Real.exp (-σ.1 * k * t) * (1 - η * Real.exp (-h * k * t)) / k *
    wTheta (thetaParam σ) ((σ.2.1 - σ.1) * k * t)

private noncomputable def ppsTermDeriv1 (σ : ℝ × ℝ × ℝ) (h η : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  let k : ℝ := (m : ℝ) + 1
  let d : ℝ := σ.2.1 - σ.1
  let ea0 : ℝ := Real.exp (-σ.1 * k * t)
  let eh : ℝ := Real.exp (-h * k * t)
  let pm : ℝ := ea0 * (1 - η * eh) / k
  let pm1 : ℝ := -(σ.1 * (ea0 * (1 - η * eh))) + η * h * (ea0 * eh)
  let x : ℝ := d * k * t
  pm1 * wTheta (thetaParam σ) x + pm * (d * k * wThetaDeriv1 (thetaParam σ) x)

private noncomputable def ppsTermDeriv2 (σ : ℝ × ℝ × ℝ) (h η : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  let k : ℝ := (m : ℝ) + 1
  let d : ℝ := σ.2.1 - σ.1
  let ea0 : ℝ := Real.exp (-σ.1 * k * t)
  let eh : ℝ := Real.exp (-h * k * t)
  let pm : ℝ := ea0 * (1 - η * eh) / k
  let pm1 : ℝ := -(σ.1 * (ea0 * (1 - η * eh))) + η * h * (ea0 * eh)
  let pm2 : ℝ :=
    k * (σ.1 ^ 2 * (ea0 * (1 - η * eh)) - η * h * ((2 * σ.1 + h) * (ea0 * eh)))
  let x : ℝ := d * k * t
  pm2 * wTheta (thetaParam σ) x +
    2 * (pm1 * (d * k * wThetaDeriv1 (thetaParam σ) x)) +
    pm * ((d * k) ^ 2 * wThetaDeriv2 (thetaParam σ) x)

/-- Exact first derivative of `partialPrimeSum σ h η N` with respect to $t$. -/
noncomputable def partialPrimeSumDeriv1 (σ : ℝ × ℝ × ℝ) (h η : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  ∑ m ∈ Finset.range N, ppsTermDeriv1 σ h η m t

/-- Unfolding equation for `partialPrimeSumDeriv1`. -/
theorem partialPrimeSumDeriv1_def (σ : ℝ × ℝ × ℝ) (h η : ℝ) (N : ℕ) (t : ℝ) :
    partialPrimeSumDeriv1 σ h η N t =
      ∑ m ∈ Finset.range N,
        let k : ℝ := (m : ℝ) + 1
        let d : ℝ := σ.2.1 - σ.1
        let ea0 : ℝ := Real.exp (-σ.1 * k * t)
        let eh : ℝ := Real.exp (-h * k * t)
        let pm : ℝ := ea0 * (1 - η * eh) / k
        let pm1 : ℝ := -(σ.1 * (ea0 * (1 - η * eh))) + η * h * (ea0 * eh)
        let x : ℝ := d * k * t
        pm1 * wTheta (thetaParam σ) x + pm * (d * k * wThetaDeriv1 (thetaParam σ) x) := by rfl

/-- Exact second derivative of `partialPrimeSum σ h η N` with respect to $t$. -/
noncomputable def partialPrimeSumDeriv2 (σ : ℝ × ℝ × ℝ) (h η : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  ∑ m ∈ Finset.range N, ppsTermDeriv2 σ h η m t

/-- Unfolding equation for `partialPrimeSumDeriv2`. -/
theorem partialPrimeSumDeriv2_def (σ : ℝ × ℝ × ℝ) (h η : ℝ) (N : ℕ) (t : ℝ) :
    partialPrimeSumDeriv2 σ h η N t =
      ∑ m ∈ Finset.range N,
        let k : ℝ := (m : ℝ) + 1
        let d : ℝ := σ.2.1 - σ.1
        let ea0 : ℝ := Real.exp (-σ.1 * k * t)
        let eh : ℝ := Real.exp (-h * k * t)
        let pm : ℝ := ea0 * (1 - η * eh) / k
        let pm1 : ℝ := -(σ.1 * (ea0 * (1 - η * eh))) + η * h * (ea0 * eh)
        let pm2 : ℝ :=
          k * (σ.1 ^ 2 * (ea0 * (1 - η * eh)) - η * h * ((2 * σ.1 + h) * (ea0 * eh)))
        let x : ℝ := d * k * t
        pm2 * wTheta (thetaParam σ) x +
          2 * (pm1 * (d * k * wThetaDeriv1 (thetaParam σ) x)) +
          pm * ((d * k) ^ 2 * wThetaDeriv2 (thetaParam σ) x) := by rfl

private lemma wTheta_mul_eq (σ : ℝ × ℝ × ℝ) (k t : ℝ) :
    wTheta (thetaParam σ) ((σ.2.1 - σ.1) * k * t) =
      (σ.2.1 - σ.1) * k * t - 1 + Real.exp (-((σ.2.1 - σ.1) * k * t)) -
        ((σ.2.1 - σ.1) * k * t) ^ 2 / 2 * Real.exp (-((σ.2.2 - σ.1) * k * t)) := by
  rw [wTheta_def, thetaParam_def]
  by_cases hd : σ.2.1 - σ.1 = 0
  · simp [hd]
  · have hmul : -((σ.2.2 - σ.1) / (σ.2.1 - σ.1)) * ((σ.2.1 - σ.1) * k * t) =
        -((σ.2.2 - σ.1) * k * t) := by
      field_simp [hd]
    rw [hmul]; ring

private lemma exp_step_mul (a t : ℝ) (j : ℕ) :
    Real.exp (-a * (j : ℝ) * t) * Real.exp (-(a * t)) = Real.exp (-a * ((j + 1 : ℕ) : ℝ) * t) := by
  rw [← Real.exp_add]; congr 1; push_cast; ring

private lemma sum_shift_step (f : ℕ → ℝ) (v : ℝ) (rem j : ℕ) :
    v + f j + ∑ m ∈ Finset.range rem, f (m + (j + 1)) =
      v + ∑ m ∈ Finset.range (rem + 1), f (m + j) := by
  rw [Finset.sum_range_succ', add_assoc, zero_add, add_comm (∑ _ ∈ _, _)]
  congr 1; congr 1
  exact Finset.sum_congr rfl fun m _ ↦ congrArg f (by omega)

private lemma mem_partialPrimeSumPointAux {S : ℕ} (hS : 0 < S)
    {dI tI ηI ea0B ehB edB ethdB : ScaledInterval} {hZero : Bool}
    {σ : ℝ × ℝ × ℝ} {h η t : ℝ}
    (hdI : dI.mem S (σ.2.1 - σ.1)) (htI : tI.mem S t) (hηI : ηI.mem S η)
    (hea0B : ea0B.mem S (Real.exp (-(σ.1 * t))))
    (hehB : ehB.mem S (Real.exp (-(h * t))))
    (hedB : edB.mem S (Real.exp (-((σ.2.1 - σ.1) * t))))
    (hethdB : ethdB.mem S (Real.exp (-((σ.2.2 - σ.1) * t))))
    (hhZero : hZero = true → h = 0) :
    ∀ (rem j : ℕ) (ea0 eh ed ethd acc : ScaledInterval) (v : ℝ),
      ea0.mem S (Real.exp (-σ.1 * (j : ℝ) * t)) →
      eh.mem S (Real.exp (-h * (j : ℝ) * t)) →
      ed.mem S (Real.exp (-(σ.2.1 - σ.1) * (j : ℝ) * t)) →
      ethd.mem S (Real.exp (-(σ.2.2 - σ.1) * (j : ℝ) * t)) →
      acc.mem S v →
      (partialPrimeSumPointAux S dI tI ηI ea0B ehB edB ethdB hZero rem (j + 1)
        ea0 eh ed ethd acc).mem S
        (v + ∑ m ∈ Finset.range rem, ppsTerm σ h η (m + j) t)
  | 0, _, _, _, _, _, acc, v, _, _, _, _, hacc => by
    simpa [partialPrimeSumPointAux] using hacc
  | rem + 1, j, ea0, eh, ed, ethd, acc, v, hea0, heh, hed, hethd, hacc => by
    unfold partialPrimeSumPointAux
    have h1 : (ScaledInterval.ofInt S 1).mem S 1 := by simpa using ScaledInterval.mem_ofInt hS 1
    have hea0' : (ea0.mul S ea0B).mem S (Real.exp (-σ.1 * ((j + 1 : ℕ) : ℝ) * t)) := by
      rw [← exp_step_mul]; exact ScaledInterval.mem_mul hS hea0 hea0B
    have heh' : (if hZero then ScaledInterval.ofInt S 1 else eh.mul S ehB).mem S
        (Real.exp (-h * ((j + 1 : ℕ) : ℝ) * t)) := by
      split_ifs with hz
      · simpa [hhZero hz] using h1
      · rw [← exp_step_mul]; exact ScaledInterval.mem_mul hS heh hehB
    have hed' : (ed.mul S edB).mem S (Real.exp (-(σ.2.1 - σ.1) * ((j + 1 : ℕ) : ℝ) * t)) := by
      rw [← exp_step_mul]; exact ScaledInterval.mem_mul hS hed hedB
    have hethd' :
        (ethd.mul S ethdB).mem S (Real.exp (-(σ.2.2 - σ.1) * ((j + 1 : ℕ) : ℝ) * t)) := by
      rw [← exp_step_mul]; exact ScaledInterval.mem_mul hS hethd hethdB
    have hpm : (siDivNat ((ea0.mul S ea0B).mul S
        ((ScaledInterval.ofInt S 1).sub (ηI.mul S
          (if hZero then ScaledInterval.ofInt S 1 else eh.mul S ehB)))) (j + 1)).mem S
        (Real.exp (-σ.1 * ((j : ℝ) + 1) * t) *
          (1 - η * Real.exp (-h * ((j : ℝ) + 1) * t)) / ((j : ℝ) + 1)) := by
      simpa [Nat.cast_add, Nat.cast_one] using mem_siDivNat hS
        (ScaledInterval.mem_mul hS hea0' (ScaledInterval.mem_sub h1
          (ScaledInterval.mem_mul hS hηI heh'))) (Nat.succ_pos j)
    have hxSI : ((siScaleInt ((j + 1 : ℕ) : ℤ) dI).mul S tI).mem S
        ((σ.2.1 - σ.1) * ((j : ℝ) + 1) * t) := by
      have hmul := ScaledInterval.mem_mul hS (mem_siScaleInt hdI ((j + 1 : ℕ) : ℤ)) htI
      convert hmul using 1; push_cast; ring
    have hhalfX2 : (siDivNat (((siScaleInt ((j + 1 : ℕ) : ℤ) dI).mul S tI).sq S) 2).mem S
        (((σ.2.1 - σ.1) * ((j : ℝ) + 1) * t) ^ 2 / 2) := by
      simpa using mem_siDivNat hS (ScaledInterval.mem_sq hS hxSI) (by decide : 0 < 2)
    have hed'' : (ed.mul S edB).mem S (Real.exp (-((σ.2.1 - σ.1) * ((j : ℝ) + 1) * t))) := by
      convert hed' using 2; push_cast; ring
    have hethd'' :
        (ethd.mul S ethdB).mem S (Real.exp (-((σ.2.2 - σ.1) * ((j : ℝ) + 1) * t))) := by
      convert hethd' using 2; push_cast; ring
    have hw0 : ((((siScaleInt ((j + 1 : ℕ) : ℤ) dI).mul S tI).sub (ScaledInterval.ofInt S 1)).add
        (ed.mul S edB)).sub
        ((siDivNat (((siScaleInt ((j + 1 : ℕ) : ℤ) dI).mul S tI).sq S) 2).mul S
          (ethd.mul S ethdB)) |>.mem S
        (wTheta (thetaParam σ) ((σ.2.1 - σ.1) * ((j : ℝ) + 1) * t)) := by
      rw [wTheta_mul_eq]
      exact ScaledInterval.mem_sub (ScaledInterval.mem_add (ScaledInterval.mem_sub hxSI h1) hed'')
        (ScaledInterval.mem_mul hS hhalfX2 hethd'')
    have hterm := ScaledInterval.mem_mul hS hpm hw0
    have hih := mem_partialPrimeSumPointAux hS hdI htI hηI hea0B hehB hedB hethdB hhZero
      rem (j + 1) _ _ _ _ _ _ hea0' heh' hed' hethd' (ScaledInterval.mem_add hacc hterm)
    rw [← sum_shift_step (fun m ↦ ppsTerm σ h η m t) v rem j]
    exact hih

/-- Soundness of `partialPrimeSumPointSI` enclosing `partialPrimeSum σ h η N t` for
$t \ge 0$ enclosed by `tI`. -/
theorem mem_partialPrimeSumPointSI {S N : ℕ} {σ₀I σ₁I σ₂I hI ηI tI : ScaledInterval}
    {σ : ℝ × ℝ × ℝ} {h η t : ℝ} (hS : 0 < S)
    (hσ₀I : σ₀I.mem S σ.1) (hσ₁I : σ₁I.mem S σ.2.1) (hσ₂I : σ₂I.mem S σ.2.2)
    (hhI : hI.mem S h) (hηI : ηI.mem S η) (htI : tI.mem S t)
    (h0 : 0 ≤ σ.1) (h01 : σ.1 ≤ σ.2.1) (h02 : σ.1 ≤ σ.2.2) (hh : 0 ≤ h) (ht : 0 ≤ t) :
    (partialPrimeSumPointSI S σ₀I σ₁I σ₂I hI ηI N tI).mem S (partialPrimeSum σ h η N t) := by
  have h1 : (ScaledInterval.ofInt S 1).mem S 1 := by simpa using ScaledInterval.mem_ofInt hS 1
  have hzero : (ScaledInterval.ofInt S 0).mem S 0 := by simpa using ScaledInterval.mem_ofInt hS 0
  have hdI : (σ₁I.sub σ₀I).mem S (σ.2.1 - σ.1) := ScaledInterval.mem_sub hσ₁I hσ₀I
  have htdI : (σ₂I.sub σ₀I).mem S (σ.2.2 - σ.1) := ScaledInterval.mem_sub hσ₂I hσ₀I
  have hhZero := eq_zero_of_decide_bounds hhI
  have hea0B := mem_expNegIntervalSI_of_nonneg hS (ScaledInterval.mem_mul hS hσ₀I htI)
    (mul_nonneg h0 ht)
  have hehB : (if decide (hI.lo = 0 ∧ hI.hi = 0) then ScaledInterval.ofInt S 1
      else expNegIntervalSI S (hI.mul S tI)).mem S (Real.exp (-(h * t))) := by
    split_ifs with hz
    · simpa [hhZero hz] using h1
    · exact mem_expNegIntervalSI_of_nonneg hS (ScaledInterval.mem_mul hS hhI htI) (mul_nonneg hh ht)
  have hedB := mem_expNegIntervalSI_of_nonneg hS (ScaledInterval.mem_mul hS hdI htI)
    (mul_nonneg (sub_nonneg.mpr h01) ht)
  have hethdB := mem_expNegIntervalSI_of_nonneg hS (ScaledInterval.mem_mul hS htdI htI)
    (mul_nonneg (sub_nonneg.mpr h02) ht)
  have hmain := mem_partialPrimeSumPointAux hS hdI htI hηI hea0B hehB hedB hethdB hhZero
    N 0 _ _ _ _ _ 0 (by simpa using h1) (by simpa using h1) (by simpa using h1)
    (by simpa using h1) hzero
  simp only [zero_add, Nat.add_zero] at hmain
  rw [partialPrimeSum_def]
  exact hmain

private lemma hasDerivAt_wTheta (θ x : ℝ) : HasDerivAt (wTheta θ) (wThetaDeriv1 θ x) x := by
  have hlin : HasDerivAt (fun s : ℝ ↦ s - 1) 1 x := (hasDerivAt_id' x).sub_const 1
  have he1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_neg x).exp
  have hpoly : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) x x := by
    refine ((hasDerivAt_pow 2 x).const_mul (1 / 2 : ℝ)).congr_deriv ?_; ring
  have he2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-θ * s)) (Real.exp (-θ * x) * (-θ)) x := by
    simpa [mul_comm] using ((hasDerivAt_id' x).const_mul (-θ)).exp
  refine (((hlin.add he1).sub (hpoly.mul he2)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ wTheta_def θ s)).congr_deriv ?_
  rw [wThetaDeriv1_def]; ring

private lemma hasDerivAt_wThetaDeriv1 (θ x : ℝ) :
    HasDerivAt (wThetaDeriv1 θ) (wThetaDeriv2 θ x) x := by
  have he1 : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-s)) (Real.exp (-x)) x := by
    simpa using ((hasDerivAt_neg x).exp).const_sub 1
  have hinner : HasDerivAt (fun s : ℝ ↦ 1 - θ * s / 2) (-(θ / 2)) x := by
    have h1 : HasDerivAt (fun s : ℝ ↦ θ * s / 2) (θ / 2) x := by
      simpa using ((hasDerivAt_id' x).const_mul θ).div_const 2
    exact h1.const_sub 1
  have hpoly : HasDerivAt (fun s : ℝ ↦ s * (1 - θ * s / 2)) (1 - θ * x) x := by
    refine ((hasDerivAt_id' x).mul hinner).congr_deriv ?_; ring
  have he2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-θ * s)) (Real.exp (-θ * x) * (-θ)) x := by
    simpa [mul_comm] using ((hasDerivAt_id' x).const_mul (-θ)).exp
  refine ((he1.sub (hpoly.mul he2)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ wThetaDeriv1_def θ s)).congr_deriv ?_
  rw [wThetaDeriv2_def]; ring

private lemma hasDerivAt_pm {s0 h η k : ℝ} (hk : k ≠ 0) (t : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦ Real.exp (-s0 * k * u) * (1 - η * Real.exp (-h * k * u)) / k)
      (-(s0 * (Real.exp (-s0 * k * t) * (1 - η * Real.exp (-h * k * t)))) +
        η * h * (Real.exp (-s0 * k * t) * Real.exp (-h * k * t))) t := by
  have hea0 : HasDerivAt (fun u : ℝ ↦ Real.exp (-s0 * k * u))
      (Real.exp (-s0 * k * t) * (-s0 * k)) t := by
    simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (-s0 * k)).exp
  have heh : HasDerivAt (fun u : ℝ ↦ 1 - η * Real.exp (-h * k * u))
      (-(η * (Real.exp (-h * k * t) * (-h * k)))) t := by
    have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-h * k * u))
        (Real.exp (-h * k * t) * (-h * k)) t := by
      simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (-h * k)).exp
    exact (h1.const_mul η).const_sub 1
  refine ((hea0.mul heh).div_const k).congr_deriv ?_
  field_simp [hk]

private lemma hasDerivAt_pm1 (s0 h η k t : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦
        -(s0 * (Real.exp (-s0 * k * u) * (1 - η * Real.exp (-h * k * u)))) +
          η * h * (Real.exp (-s0 * k * u) * Real.exp (-h * k * u)))
      (k * (s0 ^ 2 * (Real.exp (-s0 * k * t) * (1 - η * Real.exp (-h * k * t))) -
        η * h * ((2 * s0 + h) * (Real.exp (-s0 * k * t) * Real.exp (-h * k * t))))) t := by
  have hea0 : HasDerivAt (fun u : ℝ ↦ Real.exp (-s0 * k * u))
      (Real.exp (-s0 * k * t) * (-s0 * k)) t := by
    simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (-s0 * k)).exp
  have heh0 : HasDerivAt (fun u : ℝ ↦ Real.exp (-h * k * u))
      (Real.exp (-h * k * t) * (-h * k)) t := by
    simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (-h * k)).exp
  have h1 := ((hea0.mul ((heh0.const_mul η).const_sub 1)).const_mul s0).neg
  have h2 := (hea0.mul heh0).const_mul (η * h)
  refine (h1.add h2).congr_deriv ?_; ring

/-- Exact first derivative of `partialPrimeSum σ h η N` at any $t \in \mathbb{R}$. -/
theorem hasDerivAt_partialPrimeSum (σ : ℝ × ℝ × ℝ) (h η : ℝ) (N : ℕ) (t : ℝ) :
    HasDerivAt (partialPrimeSum σ h η N) (partialPrimeSumDeriv1 σ h η N t) t := by
  have hsum : HasDerivAt (fun u : ℝ ↦ ∑ m ∈ Finset.range N, ppsTerm σ h η m u)
      (∑ m ∈ Finset.range N, ppsTermDeriv1 σ h η m t) t := by
    refine HasDerivAt.fun_sum fun m _ ↦ ?_
    set k : ℝ := (m : ℝ) + 1
    set d : ℝ := σ.2.1 - σ.1
    have hk : k ≠ 0 := by positivity
    have hp := hasDerivAt_pm (s0 := σ.1) (h := h) (η := η) hk t
    have hlin : HasDerivAt (fun u : ℝ ↦ d * k * u) (d * k) t := by
      simpa using (hasDerivAt_id' t).const_mul (d * k)
    have hq := (hasDerivAt_wTheta (thetaParam σ) (d * k * t)).comp t hlin
    refine ((hp.mul hq).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)).congr_deriv
      ?_
    · rfl
    · dsimp only [ppsTermDeriv1, Function.comp_apply]; ring
  exact hsum.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u ↦ partialPrimeSum_def ..)

/-- Exact second derivative of `partialPrimeSum σ h η N` at any $t \in \mathbb{R}$. -/
theorem hasDerivAt_partialPrimeSumDeriv1 (σ : ℝ × ℝ × ℝ) (h η : ℝ) (N : ℕ) (t : ℝ) :
    HasDerivAt (partialPrimeSumDeriv1 σ h η N) (partialPrimeSumDeriv2 σ h η N t) t := by
  have hsum : HasDerivAt (fun u : ℝ ↦ ∑ m ∈ Finset.range N, ppsTermDeriv1 σ h η m u)
      (∑ m ∈ Finset.range N, ppsTermDeriv2 σ h η m t) t := by
    refine HasDerivAt.fun_sum fun m _ ↦ ?_
    set k : ℝ := (m : ℝ) + 1
    set d : ℝ := σ.2.1 - σ.1
    have hk : k ≠ 0 := by positivity
    have hp := hasDerivAt_pm (s0 := σ.1) (h := h) (η := η) hk t
    have hp1 := hasDerivAt_pm1 σ.1 h η k t
    have hlin : HasDerivAt (fun u : ℝ ↦ d * k * u) (d * k) t := by
      simpa using (hasDerivAt_id' t).const_mul (d * k)
    have hq := (hasDerivAt_wTheta (thetaParam σ) (d * k * t)).comp t hlin
    have hq1 := ((hasDerivAt_wThetaDeriv1 (thetaParam σ) (d * k * t)).comp t hlin).const_mul (d * k)
    refine (((hp1.mul hq).add (hp.mul hq1)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ ?_)).congr_deriv ?_
    · rfl
    · dsimp only [ppsTermDeriv2, Function.comp_apply]; ring
  exact hsum

private lemma mem_partialPrimeSumDeriv2Aux {S : ℕ} (hS : 0 < S)
    {dI tI thetaI s0I s02I ηI etahI twoS0hI ea0B ehB edB ethdB : ScaledInterval}
    {hZero : Bool} {σ : ℝ × ℝ × ℝ} {h η t : ℝ}
    (hdI : dI.mem S (σ.2.1 - σ.1)) (htI : tI.mem S t)
    (hthetaI : thetaI.mem S (thetaParam σ)) (hs0I : s0I.mem S σ.1)
    (hs02I : s02I.mem S (σ.1 ^ 2)) (hηI : ηI.mem S η)
    (hetahI : etahI.mem S (η * h)) (htwoS0hI : twoS0hI.mem S (2 * σ.1 + h))
    (hea0B : ea0B.mem S (Real.exp (-(σ.1 * t))))
    (hehB : ehB.mem S (Real.exp (-(h * t))))
    (hedB : edB.mem S (Real.exp (-((σ.2.1 - σ.1) * t))))
    (hethdB : ethdB.mem S (Real.exp (-((σ.2.2 - σ.1) * t))))
    (hhZero : hZero = true → h = 0) (hdne : σ.2.1 - σ.1 ≠ 0) :
    ∀ (rem j : ℕ) (ea0 eh ed ethd acc : ScaledInterval) (v : ℝ),
      ea0.mem S (Real.exp (-σ.1 * (j : ℝ) * t)) →
      eh.mem S (Real.exp (-h * (j : ℝ) * t)) →
      ed.mem S (Real.exp (-(σ.2.1 - σ.1) * (j : ℝ) * t)) →
      ethd.mem S (Real.exp (-(σ.2.2 - σ.1) * (j : ℝ) * t)) →
      acc.mem S v →
      (partialPrimeSumDeriv2Aux S dI tI thetaI s0I s02I ηI etahI twoS0hI
        ea0B ehB edB ethdB hZero rem (j + 1) ea0 eh ed ethd acc).mem S
        (v + ∑ m ∈ Finset.range rem, ppsTermDeriv2 σ h η (m + j) t)
  | 0, _, _, _, _, _, acc, v, _, _, _, _, hacc => by simpa [partialPrimeSumDeriv2Aux] using hacc
  | rem + 1, j, ea0, eh, ed, ethd, acc, v, hea0, heh, hed, hethd, hacc => by
    unfold partialPrimeSumDeriv2Aux; dsimp only
    let kR : ℝ := (j : ℝ) + 1; let d : ℝ := σ.2.1 - σ.1; let x : ℝ := d * kR * t
    let ea0v : ℝ := Real.exp (-σ.1 * kR * t); let ehv : ℝ := Real.exp (-h * kR * t)
    have h1 : (ScaledInterval.ofInt S 1).mem S 1 := by simpa using ScaledInterval.mem_ofInt hS 1
    have hea0'' : (ea0.mul S ea0B).mem S (Real.exp (-σ.1 * ((j + 1 : ℕ) : ℝ) * t)) := by
      rw [← exp_step_mul]; exact ScaledInterval.mem_mul hS hea0 hea0B
    have heh'' : (if hZero then ScaledInterval.ofInt S 1 else eh.mul S ehB).mem S
        (Real.exp (-h * ((j + 1 : ℕ) : ℝ) * t)) := by
      split_ifs with hz
      · simpa [hhZero hz] using h1
      · rw [← exp_step_mul]; exact ScaledInterval.mem_mul hS heh hehB
    have hed'' : (ed.mul S edB).mem S (Real.exp (-(σ.2.1 - σ.1) * ((j + 1 : ℕ) : ℝ) * t)) := by
      rw [← exp_step_mul]; exact ScaledInterval.mem_mul hS hed hedB
    have hethd'' :
        (ethd.mul S ethdB).mem S (Real.exp (-(σ.2.2 - σ.1) * ((j + 1 : ℕ) : ℝ) * t)) := by
      rw [← exp_step_mul]; exact ScaledInterval.mem_mul hS hethd hethdB
    have hea0' : (ea0.mul S ea0B).mem S ea0v := by simpa [ea0v, kR] using hea0''
    have heh' : (if hZero then ScaledInterval.ofInt S 1 else eh.mul S ehB).mem S ehv := by
      simpa [ehv, kR] using heh''
    have hed' : (ed.mul S edB).mem S (Real.exp (-x)) := by
      convert hed'' using 2; dsimp only [x, d, kR]; push_cast; ring
    have hethd' : (ethd.mul S ethdB).mem S (Real.exp (-thetaParam σ * x)) := by
      convert hethd'' using 2
      rw [thetaParam_def]; dsimp only [x, d, kR]; push_cast; field_simp [hdne]
    have honeSubEh := ScaledInterval.mem_sub h1 (ScaledInterval.mem_mul hS hηI heh')
    have hea0h := ScaledInterval.mem_mul hS hea0' heh'
    have hea0OneSub := ScaledInterval.mem_mul hS hea0' honeSubEh
    have hpm : (siDivNat ((ea0.mul S ea0B).mul S
        ((ScaledInterval.ofInt S 1).sub (ηI.mul S
          (if hZero then ScaledInterval.ofInt S 1 else eh.mul S ehB)))) (j + 1)).mem S
        (ea0v * (1 - η * ehv) / kR) := by
      simpa [kR] using mem_siDivNat hS hea0OneSub (Nat.succ_pos j)
    have hpm1 := ScaledInterval.mem_add
      (ScaledInterval.mem_neg (ScaledInterval.mem_mul hS hs0I hea0OneSub))
      (ScaledInterval.mem_mul hS hetahI hea0h)
    have hpm2 : (siScaleInt ((j + 1 : ℕ) : ℤ)
        ((s02I.mul S ((ea0.mul S ea0B).mul S ((ScaledInterval.ofInt S 1).sub
          (ηI.mul S (if hZero then ScaledInterval.ofInt S 1 else eh.mul S ehB))))).sub
          (etahI.mul S (twoS0hI.mul S ((ea0.mul S ea0B).mul S
            (if hZero then ScaledInterval.ofInt S 1 else eh.mul S ehB)))))).mem S
        (kR * (σ.1 ^ 2 * (ea0v * (1 - η * ehv)) - η * h * ((2 * σ.1 + h) * (ea0v * ehv)))) := by
      simpa [kR] using mem_siScaleInt
        (ScaledInterval.mem_sub (ScaledInterval.mem_mul hS hs02I hea0OneSub)
          (ScaledInterval.mem_mul hS hetahI (ScaledInterval.mem_mul hS htwoS0hI hea0h)))
        ((j + 1 : ℕ) : ℤ)
    have hdkI : (siScaleInt ((j + 1 : ℕ) : ℤ) dI).mem S (d * kR) := by
      have hsc := mem_siScaleInt hdI ((j + 1 : ℕ) : ℤ)
      convert hsc using 1; dsimp only [d, kR]; push_cast; ring
    have hxSI : ((siScaleInt ((j + 1 : ℕ) : ℤ) dI).mul S tI).mem S x :=
      ScaledInterval.mem_mul hS hdkI htI
    have hthx := ScaledInterval.mem_mul hS hthetaI hxSI
    let xSI := (siScaleInt ((j + 1 : ℕ) : ℤ) dI).mul S tI
    let thx := thetaI.mul S xSI
    have hw0 : (((xSI.sub (ScaledInterval.ofInt S 1)).add (ed.mul S edB)).sub
        ((siDivNat (xSI.sq S) 2).mul S (ethd.mul S ethdB))).mem S (wTheta (thetaParam σ) x) := by
      have hmem := ScaledInterval.mem_sub
        (ScaledInterval.mem_add (ScaledInterval.mem_sub hxSI h1) hed')
        (ScaledInterval.mem_mul hS
          (by simpa using mem_siDivNat hS (ScaledInterval.mem_sq hS hxSI) (by decide : 0 < 2))
          hethd')
      have heq : x - 1 + Real.exp (-x) - x ^ 2 / 2 * Real.exp (-thetaParam σ * x) =
          wTheta (thetaParam σ) x := by rw [wTheta_def]; ring
      rwa [heq] at hmem
    have hw1 : (((ScaledInterval.ofInt S 1).sub (ed.mul S edB)).sub
        ((xSI.mul S ((ScaledInterval.ofInt S 1).sub (siDivNat thx 2))).mul S
          (ethd.mul S ethdB))).mem S (wThetaDeriv1 (thetaParam σ) x) := by
      have hmem := ScaledInterval.mem_sub (ScaledInterval.mem_sub h1 hed')
        (ScaledInterval.mem_mul hS
          (ScaledInterval.mem_mul hS hxSI
            (ScaledInterval.mem_sub h1
              (by simpa using mem_siDivNat hS hthx (by decide : 0 < 2))))
          hethd')
      rwa [← wThetaDeriv1_def] at hmem
    have hw2 : ((ed.mul S edB).sub
        ((((ScaledInterval.ofInt S 1).sub (siScaleInt 2 thx)).add
          (siDivNat (thx.sq S) 2)).mul S (ethd.mul S ethdB))).mem S
        (wThetaDeriv2 (thetaParam σ) x) := by
      have hmem := ScaledInterval.mem_sub hed'
        (ScaledInterval.mem_mul hS
          (ScaledInterval.mem_add
            (ScaledInterval.mem_sub h1 (by simpa using mem_siScaleInt hthx 2))
            (by simpa using mem_siDivNat hS (ScaledInterval.mem_sq hS hthx) (by decide : 0 < 2)))
          hethd')
      rwa [← wThetaDeriv2_def] at hmem
    have hmid := mem_siScaleInt
      (ScaledInterval.mem_mul hS hpm1 (ScaledInterval.mem_mul hS hdkI hw1)) 2
    simp only [Int.cast_ofNat] at hmid
    have hterm := ScaledInterval.mem_add
      (ScaledInterval.mem_add (ScaledInterval.mem_mul hS hpm2 hw0) hmid)
      (ScaledInterval.mem_mul hS hpm
        (ScaledInterval.mem_mul hS (ScaledInterval.mem_sq hS hdkI) hw2))
    have hih := mem_partialPrimeSumDeriv2Aux hS hdI htI hthetaI hs0I hs02I hηI hetahI htwoS0hI
      hea0B hehB hedB hethdB hhZero hdne rem (j + 1) _ _ _ _ _ _
      hea0'' heh'' hed'' hethd'' (ScaledInterval.mem_add hacc hterm)
    rw [← sum_shift_step (fun m ↦ ppsTermDeriv2 σ h η m t) v rem j]
    exact hih

/-- Soundness of `partialPrimeSumDeriv2SI` enclosing `partialPrimeSumDeriv2 σ h η N t` for every
$t \ge 0$ enclosed by `tI`. -/
theorem mem_partialPrimeSumDeriv2SI {S N : ℕ}
    {σ₀I σ₁I σ₂I hI ηI thetaI tI : ScaledInterval}
    {σ : ℝ × ℝ × ℝ} {h η t : ℝ} (hS : 0 < S)
    (hσ₀I : σ₀I.mem S σ.1) (hσ₁I : σ₁I.mem S σ.2.1) (hσ₂I : σ₂I.mem S σ.2.2)
    (hhI : hI.mem S h) (hηI : ηI.mem S η) (hthetaI : thetaI.mem S (thetaParam σ))
    (htI : tI.mem S t)
    (h0 : 0 ≤ σ.1) (h01 : σ.1 < σ.2.1) (h02 : σ.1 ≤ σ.2.2) (hh : 0 ≤ h) (ht : 0 ≤ t) :
    (partialPrimeSumDeriv2SI S σ₀I σ₁I σ₂I hI ηI thetaI N tI).mem S
      (partialPrimeSumDeriv2 σ h η N t) := by
  have h1 : (ScaledInterval.ofInt S 1).mem S 1 := by simpa using ScaledInterval.mem_ofInt hS 1
  have hzero : (ScaledInterval.ofInt S 0).mem S 0 := by simpa using ScaledInterval.mem_ofInt hS 0
  have hdI : (σ₁I.sub σ₀I).mem S (σ.2.1 - σ.1) := ScaledInterval.mem_sub hσ₁I hσ₀I
  have htdI : (σ₂I.sub σ₀I).mem S (σ.2.2 - σ.1) := ScaledInterval.mem_sub hσ₂I hσ₀I
  have hhZero := eq_zero_of_decide_bounds hhI
  have hs02I : (σ₀I.sq S).mem S (σ.1 ^ 2) := ScaledInterval.mem_sq hS hσ₀I
  have hetahI : (ηI.mul S hI).mem S (η * h) := ScaledInterval.mem_mul hS hηI hhI
  have htwoS0hI : ((siScaleInt 2 σ₀I).add hI).mem S (2 * σ.1 + h) :=
    ScaledInterval.mem_add (by simpa using mem_siScaleInt hσ₀I 2) hhI
  have hea0B := mem_expNegIntervalSI_of_nonneg hS (ScaledInterval.mem_mul hS hσ₀I htI)
    (mul_nonneg h0 ht)
  have hehB : (if decide (hI.lo = 0 ∧ hI.hi = 0) then ScaledInterval.ofInt S 1
      else expNegIntervalSI S (hI.mul S tI)).mem S (Real.exp (-(h * t))) := by
    split_ifs with hz
    · simpa [hhZero hz] using h1
    · exact mem_expNegIntervalSI_of_nonneg hS (ScaledInterval.mem_mul hS hhI htI) (mul_nonneg hh ht)
  have hedB := mem_expNegIntervalSI_of_nonneg hS (ScaledInterval.mem_mul hS hdI htI)
    (mul_nonneg (sub_nonneg.mpr h01.le) ht)
  have hethdB := mem_expNegIntervalSI_of_nonneg hS (ScaledInterval.mem_mul hS htdI htI)
    (mul_nonneg (sub_nonneg.mpr h02) ht)
  have hmain := mem_partialPrimeSumDeriv2Aux hS hdI htI hthetaI hσ₀I hs02I hηI hetahI htwoS0hI
    hea0B hehB hedB hethdB hhZero (sub_ne_zero.mpr h01.ne') N 0 _ _ _ _ _ 0
    (by simpa using h1) (by simpa using h1) (by simpa using h1) (by simpa using h1) hzero
  simp only [zero_add, Nat.add_zero] at hmain
  exact hmain

/-- Standard 1D second-order secant lower bound: if $f$ has first derivative $f'$ and second
derivative $f'' \le M$ ($M \ge 0$) on $[a, b]$, then
$\min(f(a), f(b)) - M (b - a)^2 / 8 \le f(t)$ for all $t \in [a, b]$. -/
theorem secant_lower_bound_of_deriv2_le {f f' f'' : ℝ → ℝ} {a b M : ℝ}
    (hab : a ≤ b) (hM : 0 ≤ M)
    (hf' : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hf'' : ∀ t ∈ Set.Icc a b, HasDerivAt f' (f'' t) t)
    (hbound : ∀ t ∈ Set.Icc a b, f'' t ≤ M) :
    ∀ t ∈ Set.Icc a b, min (f a) (f b) - M * (b - a) ^ 2 / 8 ≤ f t := by
  intro t ht
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hta : t = a := le_antisymm ht.2 ht.1
    subst hta; simp
  have hba : 0 < b - a := sub_pos.mpr hlt
  let L : ℝ → ℝ := fun u ↦ (b - u) / (b - a) * f a + (u - a) / (b - a) * f b
  let g : ℝ → ℝ := fun u ↦ f u - L u - (M / 2) * (u - a) * (u - b)
  let g' : ℝ → ℝ := fun u ↦ f' u - (f b - f a) / (b - a) - (M / 2) * (2 * u - a - b)
  have hdg : ∀ u ∈ Set.Icc a b, HasDerivAt g (g' u) u := fun u hu ↦ by
    have hL : HasDerivAt L ((f b - f a) / (b - a)) u := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (b - s) / (b - a) * f a) (-(1 / (b - a)) * f a) u := by
        simpa [neg_div] using (((hasDerivAt_id' u).const_sub b).div_const (b - a)).mul_const (f a)
      have h2 : HasDerivAt (fun s : ℝ ↦ (s - a) / (b - a) * f b) ((1 / (b - a)) * f b) u := by
        simpa using (((hasDerivAt_id' u).sub_const a).div_const (b - a)).mul_const (f b)
      refine (h1.add h2).congr_deriv ?_; field_simp [hba.ne']; ring
    have hq : HasDerivAt (fun s : ℝ ↦ (M / 2) * (s - a) * (s - b))
        ((M / 2) * (2 * u - a - b)) u := by
      have h1 := ((hasDerivAt_id' u).sub_const a).const_mul (M / 2)
      have h2 := (hasDerivAt_id' u).sub_const b
      refine (h1.mul h2).congr_deriv ?_; ring
    exact ((hf' u hu).sub hL).sub hq
  have hdg' : ∀ u ∈ Set.Icc a b, HasDerivAt g' (f'' u - M) u := fun u hu ↦ by
    have hq' : HasDerivAt (fun s : ℝ ↦ (M / 2) * (2 * s - a - b)) M u := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s - a - b) 2 u := by
        simpa using (((hasDerivAt_id' u).const_mul 2).sub_const a).sub_const b
      refine (h1.const_mul (M / 2)).congr_deriv ?_; ring
    exact ((hf'' u hu).sub_const ((f b - f a) / (b - a))).sub hq'
  have hanti : AntitoneOn g' (Set.Icc a b) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      (fun u hu ↦ (hdg' u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hdg' u (interior_subset hu)).hasDerivWithinAt)
      (fun u hu ↦ sub_nonpos.mpr (hbound u (interior_subset hu)))
  have hga : g a = 0 := by dsimp only [g, L]; field_simp [hba.ne']; ring
  have hgb : g b = 0 := by dsimp only [g, L]; field_simp [hba.ne']; ring
  have hgt : 0 ≤ g t := by
    by_contra hneg
    push Not at hneg
    have hta : a < t := lt_of_le_of_ne ht.1 fun h ↦ by subst h; linarith
    have htb : t < b := lt_of_le_of_ne ht.2 fun h ↦ by subst h; linarith
    obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope g g' hta
      (fun u hu ↦ (hdg u ⟨hu.1, le_trans hu.2 ht.2⟩).continuousAt.continuousWithinAt)
      (fun u hu ↦ hdg u ⟨hu.1.le, le_trans hu.2.le ht.2⟩)
    obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope g g' htb
      (fun u hu ↦ (hdg u ⟨le_trans ht.1 hu.1, hu.2⟩).continuousAt.continuousWithinAt)
      (fun u hu ↦ hdg u ⟨le_trans ht.1 hu.1.le, hu.2.le⟩)
    have h1 : g' c₁ < 0 := by
      rw [hslope₁, hga, sub_zero]; exact div_neg_of_neg_of_pos hneg (sub_pos.mpr hta)
    have h2 : 0 < g' c₂ := by
      rw [hslope₂, hgb, zero_sub]; exact div_pos (neg_pos.mpr hneg) (sub_pos.mpr htb)
    have hle : g' c₂ ≤ g' c₁ :=
      hanti ⟨hc₁.1.le, le_trans hc₁.2.le ht.2⟩ ⟨le_trans ht.1 hc₂.1.le, hc₂.2.le⟩
        (le_trans hc₁.2.le hc₂.1.le)
    linarith
  have hLge : min (f a) (f b) ≤ L t := by
    have h1 : 0 ≤ (b - t) / (b - a) := div_nonneg (sub_nonneg.mpr ht.2) hba.le
    have h2 : 0 ≤ (t - a) / (b - a) := div_nonneg (sub_nonneg.mpr ht.1) hba.le
    have hsum : (b - t) / (b - a) + (t - a) / (b - a) = 1 := by field_simp [hba.ne']; ring
    have hle := add_le_add (mul_le_mul_of_nonneg_left (min_le_left (f a) (f b)) h1)
      (mul_le_mul_of_nonneg_left (min_le_right (f a) (f b)) h2)
    rw [← add_mul, hsum, one_mul] at hle
    exact hle
  have hquad : (t - a) * (b - t) ≤ (b - a) ^ 2 / 4 := by
    nlinarith [sq_nonneg (2 * t - a - b)]
  have herr : (M / 2) * ((t - a) * (b - t)) ≤ M * (b - a) ^ 2 / 8 := by
    nlinarith [mul_le_mul_of_nonneg_left hquad (by linarith : 0 ≤ M / 2)]
  dsimp only [g] at hgt
  nlinarith

private lemma partialPrimeSum_nonneg_of_sub {S N : ℕ}
    {σ₀I σ₁I σ₂I hI ηI thetaI va vb : ScaledInterval}
    {σ : ℝ × ℝ × ℝ} {h η : ℝ} {a b : ℤ} (hS : 0 < S)
    (hσ₀I : σ₀I.mem S σ.1) (hσ₁I : σ₁I.mem S σ.2.1) (hσ₂I : σ₂I.mem S σ.2.2)
    (hhI : hI.mem S h) (hηI : ηI.mem S η) (hthetaI : thetaI.mem S (thetaParam σ))
    (h0 : 0 ≤ σ.1) (h01 : σ.1 < σ.2.1) (h02 : σ.1 ≤ σ.2.2) (hh : 0 ≤ h)
    (ha0 : 0 ≤ a) (hab : a ≤ b)
    (hva : va.mem S (partialPrimeSum σ h η N ((a : ℝ) / S)))
    (hvb : vb.mem S (partialPrimeSum σ h η N ((b : ℝ) / S)))
    (hsub : checkPartialPrimeSumSub S σ₀I σ₁I σ₂I hI ηI thetaI N a b va vb = true) :
    ∀ t ∈ Set.Icc ((a : ℝ) / S) ((b : ℝ) / S), 0 ≤ partialPrimeSum σ h η N t := by
  have hS' : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have haR : 0 ≤ (a : ℝ) / S := div_nonneg (by exact_mod_cast ha0) hS'.le
  have habR : (a : ℝ) / S ≤ (b : ℝ) / S :=
    div_le_div_of_nonneg_right (by exact_mod_cast hab) hS'.le
  set d2 := partialPrimeSumDeriv2SI S σ₀I σ₁I σ₂I hI ηI thetaI N ⟨a, b⟩
  set M : ℝ := (d2.posPart.hi : ℝ) / S
  have hd2_mem : ∀ t ∈ Set.Icc ((a : ℝ) / S) ((b : ℝ) / S),
      d2.mem S (partialPrimeSumDeriv2 σ h η N t) := fun t ht ↦
    mem_partialPrimeSumDeriv2SI hS hσ₀I hσ₁I hσ₂I hhI hηI hthetaI
      ⟨ht.1, ht.2⟩ h0 h01 h02 hh (le_trans haR ht.1)
  have hd2_a := hd2_mem ((a : ℝ) / S) ⟨le_rfl, habR⟩
  have hlo_le_hi : d2.lo ≤ d2.hi :=
    Int.cast_le.mp ((div_le_div_iff_of_pos_right hS').mp (le_trans hd2_a.1 hd2_a.2))
  have hmPos_mem : d2.posPart.mem S M :=
    ⟨div_le_div_of_nonneg_right (Int.cast_le.mpr (max_le_max_right 0 hlo_le_hi)) hS'.le, le_rfl⟩
  have hM0 : 0 ≤ M :=
    div_nonneg (by exact_mod_cast le_max_right d2.hi 0) hS'.le
  have hMbound : ∀ t ∈ Set.Icc ((a : ℝ) / S) ((b : ℝ) / S),
      partialPrimeSumDeriv2 σ h η N t ≤ M := fun t ht ↦
    le_trans (hd2_mem t ht).2
      (div_le_div_of_nonneg_right (by exact_mod_cast le_max_left d2.hi 0) hS'.le)
  have hwI : (siPoint (b - a)).mem S ((b : ℝ) / S - (a : ℝ) / S) := by
    have h := mem_siPoint (S := S) (b - a)
    rwa [Int.cast_sub, sub_div] at h
  have herr : (siDivNat (d2.posPart.mul S ((siPoint (b - a)).sq S)) 8).mem S
      (M * ((b : ℝ) / S - (a : ℝ) / S) ^ 2 / 8) := by
    simpa using mem_siDivNat hS (ScaledInterval.mem_mul hS hmPos_mem (ScaledInterval.mem_sq hS hwI))
      (by decide : 0 < 8)
  have hlb_mem := ScaledInterval.mem_sub (ScaledInterval.mem_min hva hvb) herr
  have hlb_nn : 0 ≤ min (partialPrimeSum σ h η N ((a : ℝ) / S))
      (partialPrimeSum σ h η N ((b : ℝ) / S)) - M * ((b : ℝ) / S - (a : ℝ) / S) ^ 2 / 8 :=
    ScaledInterval.nonneg_of_isNonneg hS hsub hlb_mem
  intro t ht
  exact le_trans hlb_nn (secant_lower_bound_of_deriv2_le habR hM0
    (fun u _ ↦ hasDerivAt_partialPrimeSum σ h η N u)
    (fun u _ ↦ hasDerivAt_partialPrimeSumDeriv1 σ h η N u) hMbound t ht)

private lemma partialPrimeSum_nonneg_of_adaptiveAux {S N : ℕ}
    {σ₀I σ₁I σ₂I hI ηI thetaI : ScaledInterval}
    {σ : ℝ × ℝ × ℝ} {h η : ℝ} (hS : 0 < S)
    (hσ₀I : σ₀I.mem S σ.1) (hσ₁I : σ₁I.mem S σ.2.1) (hσ₂I : σ₂I.mem S σ.2.2)
    (hhI : hI.mem S h) (hηI : ηI.mem S η) (hthetaI : thetaI.mem S (thetaParam σ))
    (h0 : 0 ≤ σ.1) (h01 : σ.1 < σ.2.1) (h02 : σ.1 ≤ σ.2.2) (hh : 0 ≤ h) :
    ∀ (fuel : ℕ) (a b : ℤ) (va vb : ScaledInterval),
      0 ≤ a → a ≤ b →
      va.mem S (partialPrimeSum σ h η N ((a : ℝ) / S)) →
      vb.mem S (partialPrimeSum σ h η N ((b : ℝ) / S)) →
      checkPartialPrimeSumAdaptiveAux S σ₀I σ₁I σ₂I hI ηI thetaI N fuel a b va vb = true →
      ∀ t ∈ Set.Icc ((a : ℝ) / S) ((b : ℝ) / S), 0 ≤ partialPrimeSum σ h η N t
  | 0, a, b, va, vb, ha0, hab, hva, hvb, hcert =>
    partialPrimeSum_nonneg_of_sub hS hσ₀I hσ₁I hσ₂I hhI hηI hthetaI h0 h01 h02 hh
      ha0 hab hva hvb hcert
  | fuel + 1, a, b, va, vb, ha0, hab, hva, hvb, hcert => by
    unfold checkPartialPrimeSumAdaptiveAux at hcert
    split_ifs at hcert with hsub
    · exact partialPrimeSum_nonneg_of_sub hS hσ₀I hσ₁I hσ₂I hhI hηI hthetaI h0 h01 h02 hh
        ha0 hab hva hvb hsub
    · rw [Bool.and_eq_true] at hcert
      set mid : ℤ := (a + b) / 2
      have hmid0 : 0 ≤ mid := by omega
      have hvm := mem_partialPrimeSumPointSI (N := N) hS hσ₀I hσ₁I hσ₂I hhI hηI
        (mem_siPoint (S := S) mid) h0 h01.le h02 hh
        (div_nonneg (by exact_mod_cast hmid0) (Nat.cast_nonneg S))
      intro t ht
      rcases le_total t ((mid : ℝ) / S) with htm | hmt
      · exact partialPrimeSum_nonneg_of_adaptiveAux hS hσ₀I hσ₁I hσ₂I hhI hηI hthetaI
          h0 h01 h02 hh fuel a mid va _ ha0 (by omega) hva hvm hcert.1 t ⟨ht.1, htm⟩
      · exact partialPrimeSum_nonneg_of_adaptiveAux hS hσ₀I hσ₁I hσ₂I hhI hηI hthetaI
          h0 h01 h02 hh fuel mid b _ vb hmid0 (by omega) hvm hvb hcert.2 t ⟨hmt, ht.2⟩

private lemma checkPartialPrimeSumAdaptive_eq (S : ℕ) (σ₀I σ₁I σ₂I hI ηI : ScaledInterval)
    (N fuel : ℕ) (a b : ℤ) :
    checkPartialPrimeSumAdaptive S σ₀I σ₁I σ₂I hI ηI N fuel a b =
      match (σ₂I.sub σ₀I).div? S (σ₁I.sub σ₀I) with
      | none => false
      | some thetaI =>
        let va := partialPrimeSumPointSI S σ₀I σ₁I σ₂I hI ηI N (siPoint a)
        let vb := partialPrimeSumPointSI S σ₀I σ₁I σ₂I hI ηI N (siPoint b)
        checkPartialPrimeSumAdaptiveAux S σ₀I σ₁I σ₂I hI ηI thetaI N fuel a b va vb := rfl

/-- Soundness of `checkPartialPrimeSumAdaptive`: a passing certificate establishes
$S_N(t) \ge 0$ for all $t \in [a / S, b / S]$. -/
theorem partialPrimeSum_nonneg_of_adaptive_cert {S N fuel : ℕ}
    {σ₀I σ₁I σ₂I hI ηI : ScaledInterval}
    {σ : ℝ × ℝ × ℝ} {h η : ℝ} {a b : ℤ} (hS : 0 < S)
    (hσ₀I : σ₀I.mem S σ.1) (hσ₁I : σ₁I.mem S σ.2.1) (hσ₂I : σ₂I.mem S σ.2.2)
    (hhI : hI.mem S h) (hηI : ηI.mem S η)
    (h0 : 0 ≤ σ.1) (h01 : σ.1 < σ.2.1) (h02 : σ.1 ≤ σ.2.2) (hh : 0 ≤ h)
    (ha0 : 0 ≤ a) (hab : a ≤ b)
    (hcert : checkPartialPrimeSumAdaptive S σ₀I σ₁I σ₂I hI ηI N fuel a b = true) :
    ∀ t ∈ Set.Icc ((a : ℝ) / S) ((b : ℝ) / S), 0 ≤ partialPrimeSum σ h η N t := by
  rw [checkPartialPrimeSumAdaptive_eq] at hcert
  cases hth : (σ₂I.sub σ₀I).div? S (σ₁I.sub σ₀I) with
  | none => simp [hth] at hcert
  | some thetaI =>
    simp only [hth] at hcert
    have hthetaI : thetaI.mem S (thetaParam σ) := by
      rw [thetaParam_def]
      exact ScaledInterval.mem_div? hS hth (ScaledInterval.mem_sub hσ₂I hσ₀I)
        (ScaledInterval.mem_sub hσ₁I hσ₀I)
    have haR : 0 ≤ (a : ℝ) / S := div_nonneg (by exact_mod_cast ha0) (Nat.cast_nonneg S)
    have hbR : 0 ≤ (b : ℝ) / S :=
      div_nonneg (by exact_mod_cast (le_trans ha0 hab)) (Nat.cast_nonneg S)
    have hva := mem_partialPrimeSumPointSI (N := N) hS hσ₀I hσ₁I hσ₂I hhI hηI
      (mem_siPoint (S := S) a) h0 h01.le h02 hh haR
    have hvb := mem_partialPrimeSumPointSI (N := N) hS hσ₀I hσ₁I hσ₂I hhI hηI
      (mem_siPoint (S := S) b) h0 h01.le h02 hh hbR
    exact partialPrimeSum_nonneg_of_adaptiveAux hS hσ₀I hσ₁I hσ₂I hhI hηI hthetaI
      h0 h01 h02 hh fuel a b _ _ ha0 hab hva hvb hcert

/-! ### 4. Soundness of Taylor-based adaptive secant bisection for $S_N(t)$ -/

private lemma expNeg_rem2_bounds {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ Real.exp (-r) - (1 - r) ∧ Real.exp (-r) - (1 - r) ≤ r ^ 2 / 2 := by
  have h2 := expNeg_taylor_alt_nonneg 2 r hr
  have h3 := expNeg_taylor_alt_nonneg 3 r hr
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h2 h3
  norm_num at h2 h3
  exact ⟨by linarith, by linarith⟩

private lemma expNeg_rem3_bounds {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ (1 - r + r ^ 2 / 2) - Real.exp (-r) ∧
      (1 - r + r ^ 2 / 2) - Real.exp (-r) ≤ r ^ 3 / 6 := by
  have h3 := expNeg_taylor_alt_nonneg 3 r hr
  have h4 := expNeg_taylor_alt_nonneg 4 r hr
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h3 h4
  norm_num at h3 h4
  exact ⟨by linarith, by linarith⟩

private lemma expNeg_rem4_bounds {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ Real.exp (-r) - (1 - r + r ^ 2 / 2 - r ^ 3 / 6) ∧
      Real.exp (-r) - (1 - r + r ^ 2 / 2 - r ^ 3 / 6) ≤ r ^ 4 / 24 := by
  have h4 := expNeg_taylor_alt_nonneg 4 r hr
  have h5 := expNeg_taylor_alt_nonneg 5 r hr
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h4 h5
  norm_num at h4 h5
  exact ⟨by linarith, by linarith⟩

private lemma mem_zero_hi {S : ℕ} {I : ScaledInterval} {a b : ℝ}
    (hI : I.mem S b) (ha0 : 0 ≤ a) (hab : a ≤ b) :
    (⟨0, I.hi⟩ : ScaledInterval).mem S a :=
  ⟨by simp [ha0], le_trans hab hI.2⟩

private lemma mem_partialPrimeSumDeriv2TaylorAux {S : ℕ} (hS : 0 < S)
    {dI tI thetaI th3m1 c1 c2 c3 s0I s02I ηI etahI twoS0hI ea0B ehB : ScaledInterval}
    {hZero : Bool} {σ : ℝ × ℝ × ℝ} {h η t : ℝ}
    (hdI : dI.mem S (σ.2.1 - σ.1)) (htI : tI.mem S t)
    (hthetaI : thetaI.mem S (thetaParam σ))
    (hth3m1 : th3m1.mem S (3 * thetaParam σ - 1))
    (hc1 : c1.mem S (1 / 6 - thetaParam σ ^ 2))
    (hc2 : c2.mem S (1 / 2 - 3 * thetaParam σ ^ 2))
    (hc3 : c3.mem S (3 * thetaParam σ ^ 3 / 2 - 1 / 6))
    (hs0I : s0I.mem S σ.1) (hs02I : s02I.mem S (σ.1 ^ 2)) (hηI : ηI.mem S η)
    (hetahI : etahI.mem S (η * h)) (htwoS0hI : twoS0hI.mem S (2 * σ.1 + h))
    (hea0B : ea0B.mem S (Real.exp (-(σ.1 * t))))
    (hehB : ehB.mem S (Real.exp (-(h * t))))
    (hhZero : hZero = true → h = 0)
    (hdpos : 0 ≤ σ.2.1 - σ.1) (hth0 : 0 ≤ thetaParam σ) (ht0 : 0 ≤ t) :
    ∀ (rem j : ℕ) (ea0 eh acc : ScaledInterval) (v : ℝ),
      ea0.mem S (Real.exp (-σ.1 * (j : ℝ) * t)) →
      eh.mem S (Real.exp (-h * (j : ℝ) * t)) →
      acc.mem S v →
      (partialPrimeSumDeriv2TaylorAux S dI tI thetaI th3m1 c1 c2 c3 s0I s02I ηI etahI twoS0hI
        ea0B ehB hZero rem (j + 1) ea0 eh acc).mem S
        (v + ∑ m ∈ Finset.range rem, ppsTermDeriv2 σ h η (m + j) t)
  | 0, _, _, _, acc, v, _, _, hacc => by simpa [partialPrimeSumDeriv2TaylorAux] using hacc
  | rem + 1, j, ea0, eh, acc, v, hea0, heh, hacc => by
    unfold partialPrimeSumDeriv2TaylorAux; dsimp only
    let kR : ℝ := (j : ℝ) + 1; let d : ℝ := σ.2.1 - σ.1; let x : ℝ := d * kR * t
    let θ : ℝ := thetaParam σ; let uv : ℝ := θ * x
    let ea0v : ℝ := Real.exp (-σ.1 * kR * t); let ehv : ℝ := Real.exp (-h * kR * t)
    have hx0 : 0 ≤ x := by
      dsimp only [x, d, kR]; exact mul_nonneg (mul_nonneg hdpos (by positivity)) ht0
    have huv0 : 0 ≤ uv := mul_nonneg hth0 hx0
    have h1 : (ScaledInterval.ofInt S 1).mem S 1 := by simpa using ScaledInterval.mem_ofInt hS 1
    have hea0'' : (ea0.mul S ea0B).mem S (Real.exp (-σ.1 * ((j + 1 : ℕ) : ℝ) * t)) := by
      rw [← exp_step_mul]; exact ScaledInterval.mem_mul hS hea0 hea0B
    have heh'' : (if hZero then ScaledInterval.ofInt S 1 else eh.mul S ehB).mem S
        (Real.exp (-h * ((j + 1 : ℕ) : ℝ) * t)) := by
      split_ifs with hz
      · simpa [hhZero hz] using h1
      · rw [← exp_step_mul]; exact ScaledInterval.mem_mul hS heh hehB
    have hea0' : (ea0.mul S ea0B).mem S ea0v := by simpa [ea0v, kR] using hea0''
    have heh' : (if hZero then ScaledInterval.ofInt S 1 else eh.mul S ehB).mem S ehv := by
      simpa [ehv, kR] using heh''
    have honeSubEh := ScaledInterval.mem_sub h1 (ScaledInterval.mem_mul hS hηI heh')
    have hea0h := ScaledInterval.mem_mul hS hea0' heh'
    have hea0OneSub := ScaledInterval.mem_mul hS hea0' honeSubEh
    have hpm : (siDivNat ((ea0.mul S ea0B).mul S
        ((ScaledInterval.ofInt S 1).sub (ηI.mul S
          (if hZero then ScaledInterval.ofInt S 1 else eh.mul S ehB)))) (j + 1)).mem S
        (ea0v * (1 - η * ehv) / kR) := by
      simpa [kR] using mem_siDivNat hS hea0OneSub (Nat.succ_pos j)
    have hpm1 := ScaledInterval.mem_add
      (ScaledInterval.mem_neg (ScaledInterval.mem_mul hS hs0I hea0OneSub))
      (ScaledInterval.mem_mul hS hetahI hea0h)
    have hpm2 : (siScaleInt ((j + 1 : ℕ) : ℤ)
        ((s02I.mul S ((ea0.mul S ea0B).mul S ((ScaledInterval.ofInt S 1).sub
          (ηI.mul S (if hZero then ScaledInterval.ofInt S 1 else eh.mul S ehB))))).sub
          (etahI.mul S (twoS0hI.mul S ((ea0.mul S ea0B).mul S
            (if hZero then ScaledInterval.ofInt S 1 else eh.mul S ehB)))))).mem S
        (kR * (σ.1 ^ 2 * (ea0v * (1 - η * ehv)) - η * h * ((2 * σ.1 + h) * (ea0v * ehv)))) := by
      simpa [kR] using mem_siScaleInt
        (ScaledInterval.mem_sub (ScaledInterval.mem_mul hS hs02I hea0OneSub)
          (ScaledInterval.mem_mul hS hetahI (ScaledInterval.mem_mul hS htwoS0hI hea0h)))
        ((j + 1 : ℕ) : ℤ)
    have hdkI : (siScaleInt ((j + 1 : ℕ) : ℤ) dI).mem S (d * kR) := by
      have hsc := mem_siScaleInt hdI ((j + 1 : ℕ) : ℤ)
      convert hsc using 1; dsimp only [d, kR]; push_cast; ring
    let xSI := (siScaleInt ((j + 1 : ℕ) : ℤ) dI).mul S tI
    have hxSI : xSI.mem S x := ScaledInterval.mem_mul hS hdkI htI
    have hx2 : (xSI.sq S).mem S (x ^ 2) := ScaledInterval.mem_sq hS hxSI
    have hx3 : ((xSI.sq S).mul S xSI).mem S (x ^ 3) := by
      simpa [pow_succ] using ScaledInterval.mem_mul hS hx2 hxSI
    have hx4 : ((xSI.sq S).sq S).mem S (x ^ 4) := by
      have h := ScaledInterval.mem_sq hS hx2
      convert h using 1; ring
    let uI := thetaI.mul S xSI
    have huI : uI.mem S uv := ScaledInterval.mem_mul hS hthetaI hxSI
    have hu2 : (uI.sq S).mem S (uv ^ 2) := ScaledInterval.mem_sq hS huI
    have hu3 : ((uI.sq S).mul S uI).mem S (uv ^ 3) := by
      simpa [pow_succ] using ScaledInterval.mem_mul hS hu2 huI
    have hu4 : ((uI.sq S).sq S).mem S (uv ^ 4) := by
      have h := ScaledInterval.mem_sq hS hu2
      convert h using 1; ring
    set r4v : ℝ := Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6)
    set r2uv : ℝ := Real.exp (-uv) - (1 - uv)
    set r3uv : ℝ := (1 - uv + uv ^ 2 / 2) - Real.exp (-uv)
    have hr4b := expNeg_rem4_bounds hx0
    have hr2b := expNeg_rem2_bounds huv0
    have hr3b := expNeg_rem3_bounds huv0
    have hr4 : (⟨0, (siDivNat ((xSI.sq S).sq S) 24).hi⟩ : ScaledInterval).mem S r4v :=
      mem_zero_hi (by simpa using mem_siDivNat hS hx4 (by decide : 0 < 24)) hr4b.1 hr4b.2
    have hr2u : (⟨0, (siDivNat (uI.sq S) 2).hi⟩ : ScaledInterval).mem S r2uv :=
      mem_zero_hi (by simpa using mem_siDivNat hS hu2 (by decide : 0 < 2)) hr2b.1 hr2b.2
    have hr3u : (⟨0, (siDivNat ((uI.sq S).mul S uI) 6).hi⟩ : ScaledInterval).mem S r3uv :=
      mem_zero_hi (by simpa using mem_siDivNat hS hu3 (by decide : 0 < 6)) hr3b.1 hr3b.2
    have hw0 : ((((siDivNat (((xSI.sq S).mul S xSI).mul S th3m1) 6).add
        ⟨0, (siDivNat ((xSI.sq S).sq S) 24).hi⟩).sub
        ((siDivNat (xSI.sq S) 2).mul S ⟨0, (siDivNat (uI.sq S) 2).hi⟩))).mem S
        (wTheta θ x) := by
      have hmem := ScaledInterval.mem_sub
        (ScaledInterval.mem_add
          (by
            simpa using mem_siDivNat hS (ScaledInterval.mem_mul hS hx3 hth3m1)
              (by decide : 0 < 6))
          hr4)
        (ScaledInterval.mem_mul hS
          (by simpa using mem_siDivNat hS hx2 (by decide : 0 < 2)) hr2u)
      have heq : x ^ 3 * (3 * θ - 1) / 6 + r4v - x ^ 2 / 2 * r2uv = wTheta θ x := by
        rw [wTheta_def]; dsimp only [r4v, r2uv, uv]; rw [neg_mul]; ring
      rwa [heq] at hmem
    have hw1 : (((((siDivNat ((xSI.sq S).mul S th3m1) 2).add
        (((xSI.sq S).mul S xSI).mul S c1)).add
        (siDivNat (xSI.mul S ((uI.sq S).mul S uI)) 4)).sub
        ⟨0, (siDivNat ((xSI.sq S).sq S) 24).hi⟩).add
        ((xSI.mul S ((ScaledInterval.ofInt S 1).sub (siDivNat uI 2))).mul S
          ⟨0, (siDivNat ((uI.sq S).mul S uI) 6).hi⟩)).mem S (wThetaDeriv1 θ x) := by
      have hmem := ScaledInterval.mem_add
        (ScaledInterval.mem_sub
          (ScaledInterval.mem_add
            (ScaledInterval.mem_add
              (by
                simpa using mem_siDivNat hS (ScaledInterval.mem_mul hS hx2 hth3m1)
                  (by decide : 0 < 2))
              (ScaledInterval.mem_mul hS hx3 hc1))
            (by
              simpa using mem_siDivNat hS (ScaledInterval.mem_mul hS hxSI hu3)
                (by decide : 0 < 4)))
          hr4)
        (ScaledInterval.mem_mul hS
          (ScaledInterval.mem_mul hS hxSI
            (ScaledInterval.mem_sub h1 (by simpa using mem_siDivNat hS huI (by decide : 0 < 2))))
          hr3u)
      have heq :
          x ^ 2 * (3 * θ - 1) / 2 + x ^ 3 * (1 / 6 - θ ^ 2) + x * uv ^ 3 / 4 - r4v +
            x * (1 - uv / 2) * r3uv = wThetaDeriv1 θ x := by
        rw [wThetaDeriv1_def]; dsimp only [r4v, r3uv, uv]; rw [neg_mul]; ring
      rwa [heq] at hmem
    have hw2 : ((((((xSI.mul S th3m1).add ((xSI.sq S).mul S c2)).add
        (((xSI.sq S).mul S xSI).mul S c3)).sub
        (siDivNat ((uI.sq S).sq S) 4)).add
        ⟨0, (siDivNat ((xSI.sq S).sq S) 24).hi⟩).add
        ((((ScaledInterval.ofInt S 1).sub (siScaleInt 2 uI)).add
          (siDivNat (uI.sq S) 2)).mul S
          ⟨0, (siDivNat ((uI.sq S).mul S uI) 6).hi⟩)).mem S (wThetaDeriv2 θ x) := by
      have hmem := ScaledInterval.mem_add
        (ScaledInterval.mem_add
          (ScaledInterval.mem_sub
            (ScaledInterval.mem_add
              (ScaledInterval.mem_add (ScaledInterval.mem_mul hS hxSI hth3m1)
                (ScaledInterval.mem_mul hS hx2 hc2))
              (ScaledInterval.mem_mul hS hx3 hc3))
            (by simpa using mem_siDivNat hS hu4 (by decide : 0 < 4)))
          hr4)
        (ScaledInterval.mem_mul hS
          (ScaledInterval.mem_add
            (ScaledInterval.mem_sub h1 (by simpa using mem_siScaleInt huI 2))
            (by simpa using mem_siDivNat hS hu2 (by decide : 0 < 2)))
          hr3u)
      have heq :
          x * (3 * θ - 1) + x ^ 2 * (1 / 2 - 3 * θ ^ 2) + x ^ 3 * (3 * θ ^ 3 / 2 - 1 / 6) -
            uv ^ 4 / 4 + r4v + (1 - 2 * uv + uv ^ 2 / 2) * r3uv = wThetaDeriv2 θ x := by
        rw [wThetaDeriv2_def]; dsimp only [r4v, r3uv, uv]; rw [neg_mul]; ring
      rwa [heq] at hmem
    have hmid := mem_siScaleInt
      (ScaledInterval.mem_mul hS hpm1 (ScaledInterval.mem_mul hS hdkI hw1)) 2
    simp only [Int.cast_ofNat] at hmid
    have hterm := ScaledInterval.mem_add
      (ScaledInterval.mem_add (ScaledInterval.mem_mul hS hpm2 hw0) hmid)
      (ScaledInterval.mem_mul hS hpm
        (ScaledInterval.mem_mul hS (ScaledInterval.mem_sq hS hdkI) hw2))
    have hih := mem_partialPrimeSumDeriv2TaylorAux hS hdI htI hthetaI hth3m1 hc1 hc2 hc3
      hs0I hs02I hηI hetahI htwoS0hI hea0B hehB hhZero hdpos hth0 ht0 rem (j + 1) _ _ _ _
      hea0'' heh'' (ScaledInterval.mem_add hacc hterm)
    rw [← sum_shift_step (fun m ↦ ppsTermDeriv2 σ h η m t) v rem j]
    exact hih

/-- Soundness of `partialPrimeSumDeriv2TaylorSI` enclosing `partialPrimeSumDeriv2 σ h η N t`
for every $t \ge 0$ enclosed by `tI`. -/
theorem mem_partialPrimeSumDeriv2TaylorSI {S N : ℕ}
    {σ₀I σ₁I hI ηI thetaI tI : ScaledInterval}
    {σ : ℝ × ℝ × ℝ} {h η t : ℝ} (hS : 0 < S)
    (hσ₀I : σ₀I.mem S σ.1) (hσ₁I : σ₁I.mem S σ.2.1)
    (hhI : hI.mem S h) (hηI : ηI.mem S η) (hthetaI : thetaI.mem S (thetaParam σ))
    (htI : tI.mem S t)
    (h0 : 0 ≤ σ.1) (h01 : σ.1 < σ.2.1) (h02 : σ.1 ≤ σ.2.2) (hh : 0 ≤ h) (ht : 0 ≤ t) :
    (partialPrimeSumDeriv2TaylorSI S σ₀I σ₁I hI ηI thetaI N tI).mem S
      (partialPrimeSumDeriv2 σ h η N t) := by
  have h1 : (ScaledInterval.ofInt S 1).mem S 1 := by simpa using ScaledInterval.mem_ofInt hS 1
  have hzero : (ScaledInterval.ofInt S 0).mem S 0 := by simpa using ScaledInterval.mem_ofInt hS 0
  have hdI : (σ₁I.sub σ₀I).mem S (σ.2.1 - σ.1) := ScaledInterval.mem_sub hσ₁I hσ₀I
  have hhZero := eq_zero_of_decide_bounds hhI
  have hs02I : (σ₀I.sq S).mem S (σ.1 ^ 2) := ScaledInterval.mem_sq hS hσ₀I
  have hetahI : (ηI.mul S hI).mem S (η * h) := ScaledInterval.mem_mul hS hηI hhI
  have htwoS0hI : ((siScaleInt 2 σ₀I).add hI).mem S (2 * σ.1 + h) :=
    ScaledInterval.mem_add (by simpa using mem_siScaleInt hσ₀I 2) hhI
  have hea0B := mem_expNegIntervalSI_of_nonneg hS (ScaledInterval.mem_mul hS hσ₀I htI)
    (mul_nonneg h0 ht)
  have hehB : (if decide (hI.lo = 0 ∧ hI.hi = 0) then ScaledInterval.ofInt S 1
      else expNegIntervalSI S (hI.mul S tI)).mem S (Real.exp (-(h * t))) := by
    split_ifs with hz
    · simpa [hhZero hz] using h1
    · exact mem_expNegIntervalSI_of_nonneg hS (ScaledInterval.mem_mul hS hhI htI) (mul_nonneg hh ht)
  have hth3m1 : ((siScaleInt 3 thetaI).sub (ScaledInterval.ofInt S 1)).mem S
      (3 * thetaParam σ - 1) :=
    ScaledInterval.mem_sub (by simpa using mem_siScaleInt hthetaI 3) h1
  have hth2 : (thetaI.sq S).mem S (thetaParam σ ^ 2) := ScaledInterval.mem_sq hS hthetaI
  have hth3 : ((thetaI.sq S).mul S thetaI).mem S (thetaParam σ ^ 3) := by
    simpa [pow_succ] using ScaledInterval.mem_mul hS hth2 hthetaI
  have hc1 : ((siDivNat (ScaledInterval.ofInt S 1) 6).sub (thetaI.sq S)).mem S
      (1 / 6 - thetaParam σ ^ 2) :=
    ScaledInterval.mem_sub (by simpa using mem_siDivNat hS h1 (by decide : 0 < 6)) hth2
  have hc2 : ((siDivNat (ScaledInterval.ofInt S 1) 2).sub (siScaleInt 3 (thetaI.sq S))).mem S
      (1 / 2 - 3 * thetaParam σ ^ 2) :=
    ScaledInterval.mem_sub (by simpa using mem_siDivNat hS h1 (by decide : 0 < 2))
      (by simpa using mem_siScaleInt hth2 3)
  have hc3 : ((siDivNat (siScaleInt 3 ((thetaI.sq S).mul S thetaI)) 2).sub
      (siDivNat (ScaledInterval.ofInt S 1) 6)).mem S (3 * thetaParam σ ^ 3 / 2 - 1 / 6) :=
    ScaledInterval.mem_sub
      (by simpa using mem_siDivNat hS (by simpa using mem_siScaleInt hth3 3) (by decide : 0 < 2))
      (by simpa using mem_siDivNat hS h1 (by decide : 0 < 6))
  have hth0 : 0 ≤ thetaParam σ := by
    rw [thetaParam_def]; exact div_nonneg (sub_nonneg.mpr h02) (sub_nonneg.mpr h01.le)
  have hmain := mem_partialPrimeSumDeriv2TaylorAux hS hdI htI hthetaI hth3m1 hc1 hc2 hc3
    hσ₀I hs02I hηI hetahI htwoS0hI hea0B hehB hhZero (sub_nonneg.mpr h01.le) hth0 ht N 0 _ _ _ 0
    (by simpa using h1) (by simpa using h1) hzero
  simp only [zero_add, Nat.add_zero] at hmain
  exact hmain

private lemma partialPrimeSum_nonneg_of_taylor_sub {S N : ℕ}
    {σ₀I σ₁I hI ηI thetaI va vb : ScaledInterval}
    {σ : ℝ × ℝ × ℝ} {h η : ℝ} {a b : ℤ} (hS : 0 < S)
    (hσ₀I : σ₀I.mem S σ.1) (hσ₁I : σ₁I.mem S σ.2.1)
    (hhI : hI.mem S h) (hηI : ηI.mem S η) (hthetaI : thetaI.mem S (thetaParam σ))
    (h0 : 0 ≤ σ.1) (h01 : σ.1 < σ.2.1) (h02 : σ.1 ≤ σ.2.2) (hh : 0 ≤ h)
    (ha0 : 0 ≤ a) (hab : a ≤ b)
    (hva : va.mem S (partialPrimeSum σ h η N ((a : ℝ) / S)))
    (hvb : vb.mem S (partialPrimeSum σ h η N ((b : ℝ) / S)))
    (hsub : checkPartialPrimeSumTaylorSub S σ₀I σ₁I hI ηI thetaI N a b va vb = true) :
    ∀ t ∈ Set.Icc ((a : ℝ) / S) ((b : ℝ) / S), 0 ≤ partialPrimeSum σ h η N t := by
  have hS' : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have haR : 0 ≤ (a : ℝ) / S := div_nonneg (by exact_mod_cast ha0) hS'.le
  have habR : (a : ℝ) / S ≤ (b : ℝ) / S :=
    div_le_div_of_nonneg_right (by exact_mod_cast hab) hS'.le
  set d2 := partialPrimeSumDeriv2TaylorSI S σ₀I σ₁I hI ηI thetaI N ⟨a, b⟩
  set M : ℝ := (d2.posPart.hi : ℝ) / S
  have hd2_mem : ∀ t ∈ Set.Icc ((a : ℝ) / S) ((b : ℝ) / S),
      d2.mem S (partialPrimeSumDeriv2 σ h η N t) := fun t ht ↦
    mem_partialPrimeSumDeriv2TaylorSI hS hσ₀I hσ₁I hhI hηI hthetaI
      ⟨ht.1, ht.2⟩ h0 h01 h02 hh (le_trans haR ht.1)
  have hd2_a := hd2_mem ((a : ℝ) / S) ⟨le_rfl, habR⟩
  have hlo_le_hi : d2.lo ≤ d2.hi :=
    Int.cast_le.mp ((div_le_div_iff_of_pos_right hS').mp (le_trans hd2_a.1 hd2_a.2))
  have hmPos_mem : d2.posPart.mem S M :=
    ⟨div_le_div_of_nonneg_right (Int.cast_le.mpr (max_le_max_right 0 hlo_le_hi)) hS'.le, le_rfl⟩
  have hM0 : 0 ≤ M :=
    div_nonneg (by exact_mod_cast le_max_right d2.hi 0) hS'.le
  have hMbound : ∀ t ∈ Set.Icc ((a : ℝ) / S) ((b : ℝ) / S),
      partialPrimeSumDeriv2 σ h η N t ≤ M := fun t ht ↦
    le_trans (hd2_mem t ht).2
      (div_le_div_of_nonneg_right (by exact_mod_cast le_max_left d2.hi 0) hS'.le)
  have hwI : (siPoint (b - a)).mem S ((b : ℝ) / S - (a : ℝ) / S) := by
    have h := mem_siPoint (S := S) (b - a)
    rwa [Int.cast_sub, sub_div] at h
  have herr : (siDivNat (d2.posPart.mul S ((siPoint (b - a)).sq S)) 8).mem S
      (M * ((b : ℝ) / S - (a : ℝ) / S) ^ 2 / 8) := by
    simpa using mem_siDivNat hS (ScaledInterval.mem_mul hS hmPos_mem (ScaledInterval.mem_sq hS hwI))
      (by decide : 0 < 8)
  have hlb_mem := ScaledInterval.mem_sub (ScaledInterval.mem_min hva hvb) herr
  have hlb_nn : 0 ≤ min (partialPrimeSum σ h η N ((a : ℝ) / S))
      (partialPrimeSum σ h η N ((b : ℝ) / S)) - M * ((b : ℝ) / S - (a : ℝ) / S) ^ 2 / 8 :=
    ScaledInterval.nonneg_of_isNonneg hS hsub hlb_mem
  intro t ht
  exact le_trans hlb_nn (secant_lower_bound_of_deriv2_le habR hM0
    (fun u _ ↦ hasDerivAt_partialPrimeSum σ h η N u)
    (fun u _ ↦ hasDerivAt_partialPrimeSumDeriv1 σ h η N u) hMbound t ht)

private lemma partialPrimeSum_nonneg_of_adaptiveTaylorAux {S N : ℕ}
    {σ₀I σ₁I σ₂I hI ηI thetaI : ScaledInterval}
    {σ : ℝ × ℝ × ℝ} {h η : ℝ} (hS : 0 < S)
    (hσ₀I : σ₀I.mem S σ.1) (hσ₁I : σ₁I.mem S σ.2.1) (hσ₂I : σ₂I.mem S σ.2.2)
    (hhI : hI.mem S h) (hηI : ηI.mem S η) (hthetaI : thetaI.mem S (thetaParam σ))
    (h0 : 0 ≤ σ.1) (h01 : σ.1 < σ.2.1) (h02 : σ.1 ≤ σ.2.2) (hh : 0 ≤ h) :
    ∀ (fuel : ℕ) (a b : ℤ) (va vb : ScaledInterval),
      0 ≤ a → a ≤ b →
      va.mem S (partialPrimeSum σ h η N ((a : ℝ) / S)) →
      vb.mem S (partialPrimeSum σ h η N ((b : ℝ) / S)) →
      checkPartialPrimeSumAdaptiveTaylorAux S σ₀I σ₁I σ₂I hI ηI thetaI N fuel a b va vb = true →
      ∀ t ∈ Set.Icc ((a : ℝ) / S) ((b : ℝ) / S), 0 ≤ partialPrimeSum σ h η N t
  | 0, a, b, va, vb, ha0, hab, hva, hvb, hcert =>
    partialPrimeSum_nonneg_of_taylor_sub hS hσ₀I hσ₁I hhI hηI hthetaI h0 h01 h02 hh
      ha0 hab hva hvb hcert
  | fuel + 1, a, b, va, vb, ha0, hab, hva, hvb, hcert => by
    unfold checkPartialPrimeSumAdaptiveTaylorAux at hcert
    split_ifs at hcert with hsub
    · exact partialPrimeSum_nonneg_of_taylor_sub hS hσ₀I hσ₁I hhI hηI hthetaI h0 h01 h02 hh
        ha0 hab hva hvb hsub
    · rw [Bool.and_eq_true] at hcert
      set mid : ℤ := (a + b) / 2
      have hmid0 : 0 ≤ mid := by omega
      have hvm := mem_partialPrimeSumPointSI (N := N) hS hσ₀I hσ₁I hσ₂I hhI hηI
        (mem_siPoint (S := S) mid) h0 h01.le h02 hh
        (div_nonneg (by exact_mod_cast hmid0) (Nat.cast_nonneg S))
      intro t ht
      rcases le_total t ((mid : ℝ) / S) with htm | hmt
      · exact partialPrimeSum_nonneg_of_adaptiveTaylorAux hS hσ₀I hσ₁I hσ₂I hhI hηI hthetaI
          h0 h01 h02 hh fuel a mid va _ ha0 (by omega) hva hvm hcert.1 t ⟨ht.1, htm⟩
      · exact partialPrimeSum_nonneg_of_adaptiveTaylorAux hS hσ₀I hσ₁I hσ₂I hhI hηI hthetaI
          h0 h01 h02 hh fuel mid b _ vb hmid0 (by omega) hvm hvb hcert.2 t ⟨hmt, ht.2⟩

private lemma checkPartialPrimeSumAdaptiveTaylor_eq (S : ℕ) (σ₀I σ₁I σ₂I hI ηI : ScaledInterval)
    (N fuel : ℕ) (a b : ℤ) :
    checkPartialPrimeSumAdaptiveTaylor S σ₀I σ₁I σ₂I hI ηI N fuel a b =
      match (σ₂I.sub σ₀I).div? S (σ₁I.sub σ₀I) with
      | none => false
      | some thetaI =>
        let va := partialPrimeSumPointSI S σ₀I σ₁I σ₂I hI ηI N (siPoint a)
        let vb := partialPrimeSumPointSI S σ₀I σ₁I σ₂I hI ηI N (siPoint b)
        checkPartialPrimeSumAdaptiveTaylorAux S σ₀I σ₁I σ₂I hI ηI thetaI N fuel a b va vb := rfl

/-- Soundness of `checkPartialPrimeSumAdaptiveTaylor`: a passing certificate establishes
$S_N(t) \ge 0$ for all $t \in [a / S, b / S]$. -/
theorem partialPrimeSum_nonneg_of_adaptive_taylor_cert {S N fuel : ℕ}
    {σ₀I σ₁I σ₂I hI ηI : ScaledInterval}
    {σ : ℝ × ℝ × ℝ} {h η : ℝ} {a b : ℤ} (hS : 0 < S)
    (hσ₀I : σ₀I.mem S σ.1) (hσ₁I : σ₁I.mem S σ.2.1) (hσ₂I : σ₂I.mem S σ.2.2)
    (hhI : hI.mem S h) (hηI : ηI.mem S η)
    (h0 : 0 ≤ σ.1) (h01 : σ.1 < σ.2.1) (h02 : σ.1 ≤ σ.2.2) (hh : 0 ≤ h)
    (ha0 : 0 ≤ a) (hab : a ≤ b)
    (hcert : checkPartialPrimeSumAdaptiveTaylor S σ₀I σ₁I σ₂I hI ηI N fuel a b = true) :
    ∀ t ∈ Set.Icc ((a : ℝ) / S) ((b : ℝ) / S), 0 ≤ partialPrimeSum σ h η N t := by
  rw [checkPartialPrimeSumAdaptiveTaylor_eq] at hcert
  cases hth : (σ₂I.sub σ₀I).div? S (σ₁I.sub σ₀I) with
  | none => simp [hth] at hcert
  | some thetaI =>
    simp only [hth] at hcert
    have hthetaI : thetaI.mem S (thetaParam σ) := by
      rw [thetaParam_def]
      exact ScaledInterval.mem_div? hS hth (ScaledInterval.mem_sub hσ₂I hσ₀I)
        (ScaledInterval.mem_sub hσ₁I hσ₀I)
    have haR : 0 ≤ (a : ℝ) / S := div_nonneg (by exact_mod_cast ha0) (Nat.cast_nonneg S)
    have hbR : 0 ≤ (b : ℝ) / S :=
      div_nonneg (by exact_mod_cast (le_trans ha0 hab)) (Nat.cast_nonneg S)
    have hva := mem_partialPrimeSumPointSI (N := N) hS hσ₀I hσ₁I hσ₂I hhI hηI
      (mem_siPoint (S := S) a) h0 h01.le h02 hh haR
    have hvb := mem_partialPrimeSumPointSI (N := N) hS hσ₀I hσ₁I hσ₂I hhI hηI
      (mem_siPoint (S := S) b) h0 h01.le h02 hh hbR
    exact partialPrimeSum_nonneg_of_adaptiveTaylorAux hS hσ₀I hσ₁I hσ₂I hhI hηI hthetaI
      h0 h01 h02 hh fuel a b _ _ ha0 hab hva hvb hcert

end Papers.arxiv_2610_16010

end
