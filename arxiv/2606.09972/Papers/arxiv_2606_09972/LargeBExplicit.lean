module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Sobko, "Maximal Transcendentality of
   the Double-Scaled PCM", arXiv:2606.09972 (v2), https://arxiv.org/abs/2606.09972v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2606_09972.WhRecursion

/-!
# Explicit Large-$\bar{b}$ Coefficients $c_1, \dots, c_{12}$ and Observations 1–3

Formalization of the explicit large-$\bar{b}$ energy expansion coefficients $c_1, \dots, c_{12}$
via a kernel-verified computable polynomial evaluator for `symBetaV`, the nine-order energy
expansion display, and the three observations from Section 3 of Evgeny Sobko,
*Maximal Transcendentality of the Double-Scaled PCM* (`arXiv:2606.09972v2`,
`MTDSPCM.tex:316-354`), under standard Lean axioms.

## Formalization Notes
None in `MTDSPCM.tex:316-354` (using the repaired Wiener–Hopf matrix inverse `whMatrixInv`).
-/

public section

namespace Papers.arxiv_2606_09972

open Matrix Polynomial
open scoped PowerSeries

/-! ### 1. Definitions of $c_n$, $\partial_{\zeta(2k+3)}$, and Observation 3 Vectors -/

/-- Energy-expansion coefficient $c_n \in \mathbb{Q}[\zeta(3), \zeta(5), \ldots]$ with $c_0 = 1$
and $c_{j+1} = 2 \beta^V_{-\frac{1}{2}, 1-j}$. -/
noncomputable def symC (n : ℕ) : ZetaPoly :=
  if n = 0 then 1 else energyCoeff symBetaV (n - 1)
theorem symC_def : symC = fun n ↦ if n = 0 then 1 else energyCoeff symBetaV (n - 1) := by rfl
theorem symC_apply (n : ℕ) :
    symC n = if n = 0 then 1 else energyCoeff symBetaV (n - 1) := by rfl
@[simp] theorem symC_zero : symC 0 = 1 := by simp [symC_apply]
@[simp] theorem symC_succ (j : ℕ) : symC (j + 1) = 2 * symBetaV 1 j := by
  simp [symC_apply, energyCoeff_apply]

theorem isWeightedHomogeneous_symC (n : ℕ) :
    MvPolynomial.IsWeightedHomogeneous zetaWeight (symC n) n := by
  cases n with
  | zero => simpa using MvPolynomial.isWeightedHomogeneous_one ℚ zetaWeight
  | succ j =>
    rw [symC_succ, show (2 : ZetaPoly) = MvPolynomial.C (2 : ℚ) from
      (map_ofNat MvPolynomial.C 2).symm]
    simpa [Nat.add_comm] using (isWeightedHomogeneous_symBetaV 1 j).C_mul 2

theorem isPureOddZeta_symC (n : ℕ) : IsPureOddZeta (symC n) := by
  cases n with
  | zero => rw [symC_zero, isPureOddZeta_def, isPiFree_def, isLogTwoFree_def]; simp
  | succ j =>
    rw [symC_succ, show (2 : ZetaPoly) = MvPolynomial.C (2 : ℚ) from
      (map_ofNat MvPolynomial.C 2).symm, isPureOddZeta_def]
    exact ⟨(isPiFree_C 2).mul ((isPureOddZeta_def _).mp (isPureOddZeta_symBetaV 1 j)).1,
      (isLogTwoFree_C 2).mul ((isPureOddZeta_def _).mp (isPureOddZeta_symBetaV 1 j)).2⟩

/-- Real numerical value of the large-$\bar{b}$ energy-expansion coefficient $c_n$. -/
noncomputable def realC (n : ℕ) : ℝ := zetaEval (symC n)
theorem realC_def : realC = fun n ↦ zetaEval (symC n) := by rfl
theorem realC_apply (n : ℕ) : realC n = zetaEval (symC n) := by rfl
@[simp] theorem realC_zero : realC 0 = 1 := by simp [realC_apply]
@[simp] theorem realC_succ (j : ℕ) : realC (j + 1) = 2 * whBetaV 1 j := by
  rw [realC_apply, symC_succ, map_mul, map_ofNat, whBetaV_apply]
theorem realC_mem_oddZetaSubring (n : ℕ) : realC n ∈ oddZetaSubring :=
  (isPureOddZeta_symC n).zetaEval_mem_oddZetaSubring

/-- Formal partial derivative $\partial_{\zeta(2k+3)}$ on `ZetaPoly`. -/
noncomputable def dOddZeta (k : ℕ) : Derivation ℚ ZetaPoly ZetaPoly :=
  MvPolynomial.pderiv (.oddZeta k)
theorem dOddZeta_def (k : ℕ) : dOddZeta k = MvPolynomial.pderiv (.oddZeta k) := by rfl
theorem dOddZeta_apply (k : ℕ) (p : ZetaPoly) :
    dOddZeta k p = MvPolynomial.pderiv (.oddZeta k) p := by rfl
theorem dOddZeta_C (k : ℕ) (q : ℚ) : dOddZeta k (MvPolynomial.C q) = 0 := by
  rw [dOddZeta_apply, MvPolynomial.pderiv_C]
@[simp] theorem dOddZeta_symOddZeta_self (k : ℕ) : dOddZeta k (symOddZeta k) = 1 := by
  rw [dOddZeta_apply, symOddZeta_def, MvPolynomial.pderiv_X_self]
@[simp] theorem dOddZeta_symOddZeta_of_ne {k m : ℕ} (h : m ≠ k) :
    dOddZeta k (symOddZeta m) = 0 := by
  rw [dOddZeta_apply, symOddZeta_def, MvPolynomial.pderiv_X_of_ne]
  intro heq; exact h (ZetaVar.oddZeta.inj heq)
@[simp] theorem dOddZeta_symLogTwo (k : ℕ) : dOddZeta k symLogTwo = 0 := by
  rw [dOddZeta_apply, symLogTwo_def, MvPolynomial.pderiv_X_of_ne (by simp)]
@[simp] theorem dOddZeta_symPiSq (k : ℕ) : dOddZeta k symPiSq = 0 := by
  rw [dOddZeta_apply, symPiSq_def, MvPolynomial.pderiv_X_of_ne (by simp)]

/-- Coefficient vector $a$ of $\partial_{\zeta(3)} c_{12}$ in $\{\zeta(3)^3, \zeta(9)\}$. -/
noncomputable def obsThreeVecA : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1754703 / 131072, 19187634375 / 134217728]
theorem obsThreeVecA_def :
    obsThreeVecA = WithLp.toLp 2 ![1754703 / 131072, 19187634375 / 134217728] := by rfl
@[simp] theorem obsThreeVecA_zero : obsThreeVecA 0 = 1754703 / 131072 := by
  rw [obsThreeVecA_def]; simp
@[simp] theorem obsThreeVecA_one : obsThreeVecA 1 = 19187634375 / 134217728 := by
  rw [obsThreeVecA_def]; simp

/-- Coefficient vector $b$ of $c_9$ in $\{\zeta(3)^3, \zeta(9)\}$. -/
noncomputable def obsThreeVecB : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![5103 / 16384, 14056875 / 4194304]
theorem obsThreeVecB_def :
    obsThreeVecB = WithLp.toLp 2 ![5103 / 16384, 14056875 / 4194304] := by rfl
@[simp] theorem obsThreeVecB_zero : obsThreeVecB 0 = 5103 / 16384 := by
  rw [obsThreeVecB_def]; simp
@[simp] theorem obsThreeVecB_one : obsThreeVecB 1 = 14056875 / 4194304 := by
  rw [obsThreeVecB_def]; simp

/-! ### 2. Kernel-Reducible Rationals, Sparse Polynomials, and Memoized `symBetaV` Evaluator -/

private structure QRat where
  num : ℤ
  den : ℕ
  den_pos : 0 < den
  deriving DecidableEq, Repr

private def mkQ (n : ℤ) (d : ℕ) (hd : 0 < d) : QRat :=
  if n = 0 then ⟨0, 1, Nat.one_pos⟩
  else
    let g := n.natAbs.gcd d
    ⟨n / (g : ℤ), d / g, Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_right _ _))
      (Nat.gcd_pos_of_pos_right _ hd)⟩

private def q (n : ℤ) (d : ℕ) (hd : 0 < d := by decide) : QRat := ⟨n, d, hd⟩
private def ofNatQ (n : ℕ) : QRat := ⟨(n : ℤ), 1, Nat.one_pos⟩
private def addQ (a b : QRat) : QRat :=
  mkQ (a.num * (b.den : ℤ) + b.num * (a.den : ℤ)) (a.den * b.den)
    (Nat.mul_pos a.den_pos b.den_pos)
private def subQ (a b : QRat) : QRat :=
  mkQ (a.num * (b.den : ℤ) - b.num * (a.den : ℤ)) (a.den * b.den)
    (Nat.mul_pos a.den_pos b.den_pos)
private def mulQ (a b : QRat) : QRat :=
  mkQ (a.num * b.num) (a.den * b.den) (Nat.mul_pos a.den_pos b.den_pos)
private def invQ (a : QRat) : QRat :=
  if h : a.num = 0 then q 0 1
  else if 0 < a.num then ⟨(a.den : ℤ), a.num.natAbs, Int.natAbs_pos.mpr h⟩
  else ⟨-(a.den : ℤ), a.num.natAbs, Int.natAbs_pos.mpr h⟩
private def divQ (a b : QRat) : QRat := mulQ a (invQ b)
private def powQ (a : QRat) : ℕ → QRat | 0 => q 1 1 | n + 1 => mulQ (powQ a n) a
private def zpowQ (a : QRat) : ℤ → QRat
  | Int.ofNat n => powQ a n | Int.negSucc n => invQ (powQ a (n + 1))

private noncomputable def qToRat (a : QRat) : ℚ := (a.num : ℚ) / (a.den : ℚ)

private lemma qToRat_mkQ (n : ℤ) (d : ℕ) (hd : 0 < d) :
    qToRat (mkQ n d hd) = (n : ℚ) / (d : ℚ) := by
  by_cases hn : n = 0
  · subst hn; simp [mkQ, qToRat]
  · simp only [mkQ, hn, ↓reduceIte, qToRat]
    set g := n.natAbs.gcd d
    have hgn : ((n / (g : ℤ) : ℤ) : ℚ) * (g : ℚ) = (n : ℚ) := by
      exact_mod_cast Int.ediv_mul_cancel (Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _))
    have hgd : ((d / g : ℕ) : ℚ) * (g : ℚ) = (d : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
    have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hdg0 : ((d / g : ℕ) : ℚ) ≠ 0 := fun h ↦ hdq (by rw [h, zero_mul] at hgd; exact hgd.symm)
    rw [div_eq_div_iff hdg0 hdq, ← hgd, mul_left_comm, hgn, mul_comm]

private lemma qToRat_q (n : ℤ) (d : ℕ) (hd : 0 < d) :
    qToRat (q n d hd) = (n : ℚ) / (d : ℚ) := rfl
private lemma qToRat_ofNatQ (n : ℕ) : qToRat (ofNatQ n) = (n : ℚ) := by simp [ofNatQ, qToRat]
private lemma qToRat_addQ (a b : QRat) : qToRat (addQ a b) = qToRat a + qToRat b := by
  rw [addQ, qToRat_mkQ, qToRat, qToRat]; push_cast
  field_simp [Nat.cast_ne_zero.mpr a.den_pos.ne', Nat.cast_ne_zero.mpr b.den_pos.ne']
private lemma qToRat_subQ (a b : QRat) : qToRat (subQ a b) = qToRat a - qToRat b := by
  rw [subQ, qToRat_mkQ, qToRat, qToRat]; push_cast
  field_simp [Nat.cast_ne_zero.mpr a.den_pos.ne', Nat.cast_ne_zero.mpr b.den_pos.ne']
private lemma qToRat_mulQ (a b : QRat) : qToRat (mulQ a b) = qToRat a * qToRat b := by
  rw [mulQ, qToRat_mkQ, qToRat, qToRat]; push_cast; ring
private lemma qToRat_invQ (a : QRat) : qToRat (invQ a) = (qToRat a)⁻¹ := by
  rw [invQ]; split_ifs with h0 hpos
  · simp [q, qToRat, h0]
  · have hn : ((a.num.natAbs : ℕ) : ℚ) = (a.num : ℚ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg (le_of_lt hpos)]
    simp only [qToRat, Int.cast_natCast, hn, inv_div]
  · have hn : ((a.num.natAbs : ℕ) : ℚ) = -(a.num : ℚ) := by
      rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos (not_lt.mp hpos), Int.cast_neg]
    simp only [qToRat, Int.cast_neg, Int.cast_natCast, hn, neg_div_neg_eq, inv_div]
private lemma qToRat_divQ (a b : QRat) : qToRat (divQ a b) = qToRat a / qToRat b := by
  rw [divQ, qToRat_mulQ, qToRat_invQ, div_eq_mul_inv]
private lemma qToRat_powQ (a : QRat) (n : ℕ) : qToRat (powQ a n) = qToRat a ^ n := by
  induction n with | zero => simp [powQ, qToRat_q] | succ n ih => rw [powQ, qToRat_mulQ, ih,
      pow_succ]
private lemma qToRat_zpowQ (a : QRat) (k : ℤ) : qToRat (zpowQ a k) = qToRat a ^ k := by
  cases k with | ofNat n => simp [zpowQ, qToRat_powQ] | negSucc n => simp [zpowQ, qToRat_invQ,
      qToRat_powQ, zpow_negSucc]
private lemma qToRat_eq_zero_iff (a : QRat) : qToRat a = 0 ↔ a.num = 0 := by
  rw [qToRat, div_eq_zero_iff, Int.cast_eq_zero, Nat.cast_eq_zero, or_iff_left a.den_pos.ne']
private lemma qToRat_pos_iff (a : QRat) : 0 < qToRat a ↔ 0 < a.num := by
  rw [qToRat, div_pos_iff_of_pos_right (Nat.cast_pos.mpr a.den_pos), Int.cast_pos]

private structure Monom5 where
  (e0 e1 e2 e3 e4 : ℕ)
  deriving DecidableEq, Repr

private def mOne5 : Monom5 := ⟨0, 0, 0, 0, 0⟩
private def mulMonom5 (a b : Monom5) : Monom5 :=
  ⟨a.e0 + b.e0, a.e1 + b.e1, a.e2 + b.e2, a.e3 + b.e3, a.e4 + b.e4⟩
private def varMonom5 : ℕ → Monom5
  | 0 => ⟨1, 0, 0, 0, 0⟩ | 1 => ⟨0, 1, 0, 0, 0⟩ | 2 => ⟨0, 0, 1, 0, 0⟩
  | 3 => ⟨0, 0, 0, 1, 0⟩ | _ => ⟨0, 0, 0, 0, 1⟩
private def weight5 (m : Monom5) : ℕ :=
  3 * m.e0 + 5 * m.e1 + 7 * m.e2 + 9 * m.e3 + 11 * m.e4

private def cmpMonom5 (a b : Monom5) : Ordering :=
  match compare a.e0 b.e0 with
  | .eq => match compare a.e1 b.e1 with
    | .eq => match compare a.e2 b.e2 with
      | .eq => match compare a.e3 b.e3 with | .eq => compare a.e4 b.e4 | o => o
      | o => o
    | o => o
  | o => o

private lemma eq_of_cmpMonom5_eq {a b : Monom5} (h : cmpMonom5 a b = .eq) : a = b := by
  rcases a with ⟨a0, a1, a2, a3, a4⟩; rcases b with ⟨b0, b1, b2, b3, b4⟩
  simp only [cmpMonom5] at h
  cases h0 : compare a0 b0 <;> rw [h0] at h <;> try cases h
  cases h1 : compare a1 b1 <;> rw [h1] at h <;> try cases h
  cases h2 : compare a2 b2 <;> rw [h2] at h <;> try cases h
  cases h3 : compare a3 b3 <;> rw [h3] at h <;> try cases h
  simp [Nat.compare_eq_eq.mp h0, Nat.compare_eq_eq.mp h1, Nat.compare_eq_eq.mp h2,
    Nat.compare_eq_eq.mp h3, Nat.compare_eq_eq.mp h]

private noncomputable def monom5ToZP (m : Monom5) : ZetaPoly :=
  symOddZeta 0 ^ m.e0 * symOddZeta 1 ^ m.e1 * symOddZeta 2 ^ m.e2 *
    symOddZeta 3 ^ m.e3 * symOddZeta 4 ^ m.e4
private lemma monom5ToZP_mOne5 : monom5ToZP mOne5 = 1 := by simp [monom5ToZP, mOne5]
private lemma monom5ToZP_mulMonom5 (a b : Monom5) :
    monom5ToZP (mulMonom5 a b) = monom5ToZP a * monom5ToZP b := by
  simp only [monom5ToZP, mulMonom5, pow_add]; ring
private lemma monom5ToZP_varMonom5 {k : ℕ} (hk : k ≤ 4) :
    monom5ToZP (varMonom5 k) = symOddZeta k := by
  interval_cases k <;> simp [varMonom5, monom5ToZP]

private abbrev Poly5 : Type := List (Monom5 × QRat)
private def pOne5 : Poly5 := [(mOne5, q 1 1)]
private noncomputable def poly5ToZP : Poly5 → ZetaPoly
  | [] => 0
  | (m, c) :: rest => monom5ToZP m * MvPolynomial.C (qToRat c) + poly5ToZP rest
private lemma poly5ToZP_nil : poly5ToZP [] = 0 := rfl
private lemma poly5ToZP_pOne5 : poly5ToZP pOne5 = 1 := by
  simp [poly5ToZP, pOne5, monom5ToZP_mOne5, qToRat_q]

private def insertTerm5 (m : Monom5) (c : QRat) : Poly5 → Poly5
  | [] => if c.num = 0 then [] else [(m, c)]
  | (m', c') :: rest =>
    match cmpMonom5 m m' with
    | .lt => if c.num = 0 then (m', c') :: rest else (m, c) :: (m', c') :: rest
    | .eq => let s := addQ c c'; if s.num = 0 then rest else (m', s) :: rest
    | .gt => (m', c') :: insertTerm5 m c rest

private lemma poly5ToZP_insertTerm5 (m : Monom5) (c : QRat) (p : Poly5) :
    poly5ToZP (insertTerm5 m c p) =
      monom5ToZP m * MvPolynomial.C (qToRat c) + poly5ToZP p := by
  induction p with
  | nil =>
    by_cases hc : c.num = 0
    · simp [insertTerm5, hc, (qToRat_eq_zero_iff c).mpr hc, poly5ToZP]
    · simp [insertTerm5, hc, poly5ToZP]
  | cons hd rest ih =>
    rcases hd with ⟨m', c'⟩; simp only [insertTerm5]
    cases hcmp : cmpMonom5 m m'
    · by_cases hc : c.num = 0
      · simp [hc, (qToRat_eq_zero_iff c).mpr hc, poly5ToZP]
      · simp [hc, poly5ToZP]
    · obtain rfl := eq_of_cmpMonom5_eq hcmp; dsimp only
      by_cases hs : (addQ c c').num = 0
      · have hzero : qToRat c + qToRat c' = 0 := by
          rw [← qToRat_addQ, (qToRat_eq_zero_iff _).mpr hs]
        simp only [hs, ↓reduceIte, poly5ToZP]
        rw [← add_assoc, ← mul_add, ← map_add, hzero, map_zero, mul_zero, zero_add]
      · simp only [hs, ↓reduceIte, poly5ToZP, qToRat_addQ, map_add]; ring
    · simp only [poly5ToZP, ih]; ring

private def add5 : Poly5 → Poly5 → Poly5
  | [], q => q | (m, c) :: rest, q => add5 rest (insertTerm5 m c q)

private lemma poly5ToZP_add5 (p q : Poly5) :
    poly5ToZP (add5 p q) = poly5ToZP p + poly5ToZP q := by
  induction p generalizing q with
  | nil => simp [add5, poly5ToZP]
  | cons hd rest ih => rcases hd with ⟨m, c⟩; simp only [add5, poly5ToZP, ih,
      poly5ToZP_insertTerm5]; ring

private def smul5 (c : QRat) (p : Poly5) : Poly5 :=
  if c.num = 0 then []
  else match p with | [] => [] | _ => p.map (fun t ↦ (t.1, mulQ c t.2))

private lemma poly5ToZP_smul5 (c : QRat) (p : Poly5) :
    poly5ToZP (smul5 c p) = MvPolynomial.C (qToRat c) * poly5ToZP p := by
  have hmap (l : Poly5) : poly5ToZP (l.map (fun t ↦ (t.1, mulQ c t.2))) =
      MvPolynomial.C (qToRat c) * poly5ToZP l := by
    induction l with
    | nil => simp [poly5ToZP]
    | cons hd rest ih =>
      rcases hd with ⟨m, d⟩; simp only [List.map_cons, poly5ToZP, ih, qToRat_mulQ, map_mul]; ring
  by_cases hc : c.num = 0
  · simp [smul5, hc, (qToRat_eq_zero_iff c).mpr hc, poly5ToZP]
  · cases p with
    | nil => simp [smul5, hc, poly5ToZP]
    | cons hd rest => simp only [smul5, hc, ↓reduceIte]; exact hmap (hd :: rest)

private def mulTerm5 (m : Monom5) (c : QRat) (q : Poly5) : Poly5 :=
  if c.num = 0 then [] else q.map (fun t ↦ (mulMonom5 m t.1, mulQ c t.2))

private def mul5 : Poly5 → Poly5 → Poly5
  | [], _ => [] | (m, c) :: rest, q => add5 (mulTerm5 m c q) (mul5 rest q)

private lemma poly5ToZP_mul5 (p q : Poly5) :
    poly5ToZP (mul5 p q) = poly5ToZP p * poly5ToZP q := by
  have hterm (m : Monom5) (c : QRat) :
      poly5ToZP (mulTerm5 m c q) = (monom5ToZP m * MvPolynomial.C (qToRat c)) * poly5ToZP q := by
    have hmap : poly5ToZP (q.map (fun t ↦ (mulMonom5 m t.1, mulQ c t.2))) =
        (monom5ToZP m * MvPolynomial.C (qToRat c)) * poly5ToZP q := by
      induction q with
      | nil => simp [poly5ToZP]
      | cons hd rest ih =>
        rcases hd with ⟨m', c'⟩
        simp only [List.map_cons, poly5ToZP, ih, monom5ToZP_mulMonom5, qToRat_mulQ, map_mul]; ring
    by_cases hc : c.num = 0
    · simp [mulTerm5, hc, (qToRat_eq_zero_iff c).mpr hc, poly5ToZP]
    · simp [mulTerm5, hc, hmap]
  induction p with
  | nil => simp [mul5, poly5ToZP]
  | cons hd rest ih =>
    rcases hd with ⟨m, c⟩; simp only [mul5, poly5ToZP_add5, hterm, ih, poly5ToZP]; ring

private lemma poly5ToZP_foldl_range (k : ℕ) (f : ℕ → Poly5) :
    poly5ToZP ((List.range k).foldl (fun a j ↦ add5 a (f j)) []) =
      ∑ j ∈ Finset.range k, poly5ToZP (f j) := by
  have hfold (l : List ℕ) (g : ℕ → Poly5) (acc : Poly5) :
      poly5ToZP (l.foldl (fun a x ↦ add5 a (g x)) acc) =
        poly5ToZP acc + (l.map (fun x ↦ poly5ToZP (g x))).sum := by
    induction l generalizing acc with
    | nil => simp
    | cons hd tl ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih,
        poly5ToZP_add5]; ring
  have hsum : ∀ n, ((List.range n).map (fun j ↦ poly5ToZP (f j))).sum =
      ∑ j ∈ Finset.range n, poly5ToZP (f j) := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton, Finset.sum_range_succ, ih]
  rw [hfold (List.range k) f [], poly5ToZP_nil, zero_add, hsum]

private def compPoch (a : QRat) : ℕ → QRat
  | 0 => q 1 1 | n + 1 => mulQ (compPoch a n) (addQ a (ofNatQ n))
private lemma compPoch_eq (a : QRat) (n : ℕ) :
    qToRat (compPoch a n) = (ascPochhammer ℚ n).eval (qToRat a) := by
  induction n with | zero => simp [compPoch, qToRat_q] | succ n ih => simp [compPoch,
      ascPochhammer_succ_eval, qToRat_mulQ, qToRat_addQ, qToRat_ofNatQ, ih]

private def compGammaHalfShiftRatio : ℤ → QRat
  | Int.ofNat m => compPoch (q 1 2) m
  | Int.negSucc m => invQ (compPoch (subQ (q 1 2) (ofNatQ (m + 1))) (m + 1))
private lemma compGammaHalfShiftRatio_eq (k : ℤ) :
    qToRat (compGammaHalfShiftRatio k) = gammaHalfShiftRatio k := by
  cases k with
  | ofNat m => simp [compGammaHalfShiftRatio, gammaHalfShiftRatio_natCast, compPoch_eq, qToRat_q]
  | negSucc m => simp [compGammaHalfShiftRatio, gammaHalfShiftRatio_negSucc, qToRat_invQ,
      compPoch_eq, qToRat_subQ, qToRat_q, qToRat_ofNatQ]

private def compWhGammaRatio (p N s : ℕ) : QRat :=
  divQ (compGammaHalfShiftRatio ((p : ℤ) + 1)) (compGammaHalfShiftRatio ((s : ℤ) - (N : ℤ)))
private lemma compWhGammaRatio_eq (p N s : ℕ) :
    qToRat (compWhGammaRatio p N s) = whGammaRatio p N s := by
  simp [compWhGammaRatio, whGammaRatio_apply, qToRat_divQ, compGammaHalfShiftRatio_eq]

private def compGenBinom (α : QRat) (k : ℕ) : QRat :=
  divQ (compPoch (addQ (subQ α (ofNatQ k)) (q 1 1)) k) (ofNatQ k.factorial)
private lemma compGenBinom_eq (α : QRat) (k : ℕ) :
    qToRat (compGenBinom α k) = genBinom (qToRat α) k := by
  simp [compGenBinom, genBinom_def, qToRat_divQ, compPoch_eq, qToRat_addQ, qToRat_subQ,
    qToRat_ofNatQ, qToRat_q]

private def compWhMatrixInv (N j s : ℕ) : QRat :=
  if j < s then q 0 1
  else if s = j then mulQ (powQ (q (-1) 1) (N - j)) (powQ (ofNatQ 2) (N + 1 - j))
  else
    divQ (mulQ (mulQ (powQ (ofNatQ 2) (N + 1 - j)) (subQ (addQ (ofNatQ N) (q 1 2)) (ofNatQ s)))
        (compGenBinom (subQ (subQ (ofNatQ N) (ofNatQ j)) (q 1 2)) (j - s - 1)))
      (mulQ (mulQ (ofNatQ (j - s)) (powQ (ofNatQ 2) (j - s))) (powQ (q (-1) 1) (N - j)))

private lemma compWhMatrixInv_eq (N : ℕ) (j s : Fin (N + 1)) :
    qToRat (compWhMatrixInv N j.1 s.1) = whMatrixInv N j s := by
  rw [compWhMatrixInv, whMatrixInv_def]; split_ifs
  · simp [qToRat_q]
  · simp [qToRat_mulQ, qToRat_powQ, qToRat_q, qToRat_ofNatQ]
  · simp [qToRat_divQ, qToRat_mulQ, qToRat_subQ, qToRat_addQ, qToRat_powQ, qToRat_q,
      qToRat_ofNatQ, compGenBinom_eq]

private def compVLogSeq (m : ℕ) : Poly5 :=
  if m % 2 = 1 ∧ 3 ≤ m then
    let c := mulQ (ofNatQ (m - 1).factorial) (subQ (q 1 1) (zpowQ (ofNatQ 2) (1 - (m : ℤ))))
    [(varMonom5 ((m - 3) / 2), c)]
  else []

private lemma poly5ToZP_compVLogSeq {m : ℕ} (hm : m ≤ 12) :
    poly5ToZP (compVLogSeq m) = symVLogSeq m := by
  simp only [compVLogSeq, symVLogSeq_apply, Nat.odd_iff]; split_ifs with h
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [symRLogSeq_succ, symEta_of_two_le (by omega), symZeta_def]
    have hne : ¬ Even (k + 1) := Nat.not_even_iff_odd.mpr (Nat.odd_iff.mpr h.1)
    have hk4 : (k + 1 - 3) / 2 ≤ 4 := by omega
    simp only [poly5ToZP, monom5ToZP_varMonom5 hk4, add_zero, show ¬ k + 1 ≤ 1 by omega, hne,
      ↓reduceIte, MvPolynomial.algebraMap_eq, Nat.add_sub_cancel, qToRat_mulQ, qToRat_subQ,
      qToRat_q, qToRat_zpowQ, qToRat_ofNatQ, Nat.cast_ofNat, Nat.cast_one, Int.cast_one, map_mul,
      div_one]
    ring
  · rfl

private def compBellStep (x : ℕ → Poly5) (prev : List Poly5) (n : ℕ) : Poly5 :=
  (List.range (n + 1)).foldl
    (fun acc j ↦ add5 acc (smul5 (ofNatQ (n.choose j)) (mul5 (x (j + 1)) (prev[n - j]?.getD []))))
    []
private def compBellTable (x : ℕ → Poly5) : ℕ → List Poly5
  | 0 => [pOne5] | n + 1 => let prev := compBellTable x n; prev ++ [compBellStep x prev n]
private lemma compBellTable_length (x : ℕ → Poly5) (n : ℕ) :
    (compBellTable x n).length = n + 1 := by
  induction n with | zero => rfl | succ n ih => simp [compBellTable, ih]

private lemma poly5ToZP_compBellTable {x : ℕ → Poly5} {y : ℕ → ZetaPoly} (N : ℕ)
    (hx : ∀ m, 1 ≤ m → m ≤ N → poly5ToZP (x m) = y m) :
    ∀ k ≤ N, poly5ToZP ((compBellTable x N)[k]?.getD []) = Combinatorics.completeBellPoly k y := by
  induction N with
  | zero => intro k hk; obtain rfl := Nat.le_zero.mp hk; simp [compBellTable, poly5ToZP_pOne5]
  | succ N ih =>
    intro k hk; have hprev := ih (fun m hm1 hmN ↦ hx m hm1 (by omega))
    have hlen : (compBellTable x N).length = N + 1 := compBellTable_length x N
    rw [compBellTable]
    rcases lt_or_eq_of_le hk with hkN | rfl
    · rw [List.getElem?_append_left (by rw [hlen]; omega)]; exact hprev k (by omega)
    · rw [List.getElem?_append_right (by rw [hlen]), hlen, Nat.sub_self, List.getElem?_cons_zero,
        Option.getD_some, compBellStep, poly5ToZP_foldl_range,
        Combinatorics.completeBellPoly_succ_eq_sum_choose]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [poly5ToZP_smul5, poly5ToZP_mul5, qToRat_ofNatQ, hx (j + 1) (by omega) (by omega),
        hprev (N - j) (by omega)]
      simp [mul_assoc]

private def scaleBellTable : ℕ → List Poly5 → List Poly5
  | _, [] => [] | k, p :: rest => smul5 (invQ (ofNatQ k.factorial)) p :: scaleBellTable (k + 1) rest
private lemma getElem?_scaleBellTable (l : List Poly5) (k i : ℕ) :
    (scaleBellTable k l)[i]? =
      (l[i]?).map (fun p ↦ smul5 (invQ (ofNatQ (k + i).factorial)) p) := by
  induction l generalizing k i with
  | nil => simp [scaleBellTable]
  | cons hd tl ih =>
    cases i with
    | zero => simp [scaleBellTable]
    | succ i => simp only [scaleBellTable, List.getElem?_cons_succ, ih (k + 1) i,
        show k + 1 + i = k + (i + 1) by omega]

private def compVCoeffTable (N : ℕ) : List Poly5 :=
  scaleBellTable 0 (compBellTable compVLogSeq N)
private def compVInvCoeffTable (N : ℕ) : List Poly5 :=
  scaleBellTable 0 (compBellTable (fun m ↦ smul5 (q (-1) 1) (compVLogSeq m)) N)

private lemma poly5ToZP_scaleBell12 {x : ℕ → Poly5} {y : ℕ → ZetaPoly}
    (hx : ∀ m, 1 ≤ m → m ≤ 12 → poly5ToZP (x m) = y m) {n : ℕ} (hn : n ≤ 12) :
    poly5ToZP ((scaleBellTable 0 (compBellTable x 12))[n]?.getD []) =
      (PowerSeries.completeBellSeries y).coeff n := by
  have hlen : n < (compBellTable x 12).length := by rw [compBellTable_length]; omega
  have hp : (compBellTable x 12)[n]? = some (compBellTable x 12)[n] := List.getElem?_eq_getElem hlen
  have hp_eq := poly5ToZP_compBellTable 12 hx n hn
  rw [hp, Option.getD_some] at hp_eq
  rw [getElem?_scaleBellTable, hp, zero_add, Option.map_some, Option.getD_some, poly5ToZP_smul5,
    qToRat_invQ, qToRat_ofNatQ, hp_eq, PowerSeries.coeff_completeBellSeries,
    MvPolynomial.algebraMap_eq]

private lemma poly5ToZP_compVCoeffTable {n : ℕ} (hn : n ≤ 12) :
    poly5ToZP ((compVCoeffTable 12)[n]?.getD []) = symVCoeff n := by
  rw [compVCoeffTable, symVCoeff_apply, symVSeries_def]
  exact poly5ToZP_scaleBell12 (fun m _ hm ↦ poly5ToZP_compVLogSeq hm) hn

private lemma poly5ToZP_compVInvCoeffTable {n : ℕ} (hn : n ≤ 12) :
    poly5ToZP ((compVInvCoeffTable 12)[n]?.getD []) = symVInvCoeff n := by
  have hx : ∀ m, 1 ≤ m → m ≤ 12 →
      poly5ToZP (smul5 (q (-1) 1) (compVLogSeq m)) = (-symVLogSeq) m := fun m _ hm ↦ by
    rw [poly5ToZP_smul5, qToRat_q, poly5ToZP_compVLogSeq hm, Pi.neg_apply, Int.cast_neg,
      Int.cast_one, Nat.cast_one, div_one, map_neg, map_one, neg_one_mul]
  rw [compVInvCoeffTable, symVInvCoeff_apply, symVInvSeries_eq_completeBellSeries]
  exact poly5ToZP_scaleBell12 hx hn

private def getBeta5 (rows : List (List Poly5)) (l j : ℕ) : Poly5 :=
  match rows[l + j]? with | some row => row[j]?.getD [] | none => []

private def compRHS5 (vTab vInvTab : List Poly5) (rows : List (List Poly5)) (N s : ℕ) : Poly5 :=
  (List.range (s + 1)).foldl (fun acc1 (h : ℕ) ↦
    add5 acc1 ((List.range (s - h + 1)).foldl (fun acc2 (d : ℕ) ↦
      let p : ℕ := h + d
      let inner := (List.range (s - p + 1)).foldl (fun acc3 (l : ℕ) ↦
        let c := divQ (compPoch (subQ (ofNatQ l) (q 1 2)) (p + l))
          (mulQ (ofNatQ (p + l).factorial) (powQ (ofNatQ 2) (p + 2 * l)))
        add5 acc3 (smul5 c (getBeta5 rows l (s - p - l)))) []
      let factor := mulQ (powQ (q (-1) 1) (p + 1)) (compWhGammaRatio p N s)
      add5 acc2 (smul5 factor (mul5 (mul5 (vInvTab[p - h]?.getD [])
        (vTab[h + N - s + 1]?.getD [])) inner))) [])) []

private def compBetaVStep (vTab vInvTab : List Poly5) (rows : List (List Poly5)) (N : ℕ) :
    List Poly5 :=
  let rhsList := (List.range (N + 1)).map (fun s ↦ compRHS5 vTab vInvTab rows N s)
  ((List.range (N + 1)).map (fun j ↦ (List.range (N + 1)).foldl
    (fun acc s ↦ add5 acc (smul5 (compWhMatrixInv N j s) (rhsList[s]?.getD []))) [])) ++ [[]]

private def compBetaVTableAux (vTab vInvTab : List Poly5) : ℕ → List (List Poly5)
  | 0 => [[pOne5]]
  | N + 1 => let rows := compBetaVTableAux vTab vInvTab N
      rows ++ [compBetaVStep vTab vInvTab rows N]

private def compBetaVTable (Nmax : ℕ) : List (List Poly5) :=
  compBetaVTableAux (compVCoeffTable Nmax) (compVInvCoeffTable Nmax) Nmax
private lemma compBetaVTableAux_length (vTab vInvTab : List Poly5) (n : ℕ) :
    (compBetaVTableAux vTab vInvTab n).length = n + 1 := by
  induction n with | zero => rfl | succ n ih => simp [compBetaVTableAux, ih]

private lemma poly5ToZP_compRHS5 {rows : List (List Poly5)} {N s : ℕ} (hN : N ≤ 11) (hs : s ≤ N)
    (hrows : ∀ a b, a + b ≤ N → poly5ToZP (getBeta5 rows a b) = symBetaV a b) :
    poly5ToZP (compRHS5 (compVCoeffTable 12) (compVInvCoeffTable 12) rows N s) =
      whRHSWith symVCoeff symVInvCoeff symBetaV N s := by
  rw [compRHS5, whRHSWith_apply, poly5ToZP_foldl_range]
  refine Finset.sum_congr rfl fun h hh ↦ ?_
  have hhs : h ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
  rw [poly5ToZP_foldl_range]
  refine Finset.sum_bij (fun d _ ↦ h + d)
    (fun d hd ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hd; omega⟩)
    (fun _ _ _ _ hab ↦ by omega)
    (fun p hp ↦ ⟨p - h, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hp; omega),
      by have := Finset.mem_Icc.mp hp; omega⟩)
    fun d hd ↦ ?_
  have hps : h + d ≤ s := by have := Finset.mem_range.mp hd; omega
  rw [poly5ToZP_smul5, poly5ToZP_mul5, poly5ToZP_mul5, poly5ToZP_foldl_range,
    poly5ToZP_compVInvCoeffTable (by omega), poly5ToZP_compVCoeffTable (by omega),
    qToRat_mulQ, qToRat_powQ, qToRat_q, compWhGammaRatio_eq, Int.cast_neg, Int.cast_one,
    Nat.cast_one, div_one, map_mul, map_pow, map_neg, map_one, ← MvPolynomial.algebraMap_eq]
  have hinner : ∑ l ∈ Finset.range (s - (h + d) + 1),
      poly5ToZP (smul5 (divQ (compPoch (subQ (ofNatQ l) (q 1 2)) (h + d + l))
          (mulQ (ofNatQ (h + d + l).factorial) (powQ (ofNatQ 2) (h + d + 2 * l))))
          (getBeta5 rows l (s - (h + d) - l))) =
      ∑ l ∈ Finset.range (s - (h + d) + 1),
        algebraMap ℚ ZetaPoly ((ascPochhammer ℚ (h + d + l)).eval ((l : ℚ) - 1 / 2) /
          (((h + d + l).factorial : ℚ) * (2 : ℚ) ^ (h + d + 2 * l))) *
          symBetaV l (s - (h + d) - l) := by
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hls : l ≤ s - (h + d) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [poly5ToZP_smul5, qToRat_divQ, compPoch_eq, qToRat_subQ, qToRat_ofNatQ, qToRat_q,
      qToRat_mulQ, qToRat_ofNatQ, qToRat_powQ, qToRat_ofNatQ, ← MvPolynomial.algebraMap_eq,
      hrows l (s - (h + d) - l) (by omega)]
    norm_num
  rw [hinner]; ring

private lemma poly5ToZP_compBetaVTableAux {N : ℕ} (hN : N ≤ 12) :
    ∀ k ≤ N, ∀ j ≤ k,
      poly5ToZP (getBeta5 (compBetaVTableAux (compVCoeffTable 12)
        (compVInvCoeffTable 12) N) (k - j) j) = symBetaV (k - j) j := by
  induction N with
  | zero =>
    intro k hk j hj; obtain rfl := Nat.le_zero.mp hk; obtain rfl := Nat.le_zero.mp hj
    simp [getBeta5, compBetaVTableAux, poly5ToZP_pOne5]
  | succ N ih =>
    have ihN := ih (by omega)
    intro k hk j hj
    set rows := compBetaVTableAux (compVCoeffTable 12) (compVInvCoeffTable 12) N
    have hlen : rows.length = N + 1 := compBetaVTableAux_length _ _ N
    rcases lt_or_eq_of_le hk with hkN | rfl
    · simp only [getBeta5, compBetaVTableAux, show k - j + j = k by omega]
      rw [List.getElem?_append_left (by rw [hlen]; omega)]
      simpa [getBeta5, show k - j + j = k by omega] using ihN k (by omega) j hj
    · simp only [getBeta5, compBetaVTableAux, show N + 1 - j + j = N + 1 by omega]
      rw [List.getElem?_append_right (by rw [hlen]), hlen, Nat.sub_self, List.getElem?_cons_zero]
      dsimp only [compBetaVStep, Option.getD_some]
      set rhsList := (List.range (N + 1)).map (fun s ↦ compRHS5 (compVCoeffTable 12)
        (compVInvCoeffTable 12) rows N s)
      set nonzero := (List.range (N + 1)).map (fun j ↦ (List.range (N + 1)).foldl
        (fun acc s ↦ add5 acc (smul5 (compWhMatrixInv N j s) (rhsList[s]?.getD []))) [])
      have hnz_len : nonzero.length = N + 1 := by simp [nonzero]
      rcases lt_or_eq_of_le hj with hjN | rfl
      · rw [List.getElem?_append_left (by rw [hnz_len]; exact hjN)]
        simp only [nonzero, List.getElem?_map, List.getElem?_range hjN, Option.map_some,
          Option.getD_some, poly5ToZP_foldl_range]
        have hrows : ∀ a b, a + b ≤ N → poly5ToZP (getBeta5 rows a b) = symBetaV a b :=
          fun a b hab ↦ by simpa [Nat.add_sub_cancel] using ihN (a + b) hab b (by omega)
        have hsum : ∑ s ∈ Finset.range (N + 1),
            poly5ToZP (smul5 (compWhMatrixInv N j s) (rhsList[s]?.getD [])) =
            ∑ s : Fin (N + 1), algebraMap ℚ ZetaPoly (whMatrixInv N ⟨j, hjN⟩ s) *
              whRHSWith symVCoeff symVInvCoeff symBetaV N s.1 := by
          rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [show rhsList[s.1]? = some (compRHS5 (compVCoeffTable 12) (compVInvCoeffTable 12)
              rows N s.1) by simp [rhsList, s.2], Option.getD_some, poly5ToZP_smul5,
            ← MvPolynomial.algebraMap_eq, compWhMatrixInv_eq N ⟨j, hjN⟩ s,
            poly5ToZP_compRHS5 (by omega) (by omega) hrows]
        rw [hsum, symBetaV_apply,
          whBetaWith_eq_sum_of_add_eq (N := N) _ _ (by omega : 1 ≤ N + 1 - j) (by omega),
          ← symBetaV_def]
      · rw [List.getElem?_append_right (by rw [hnz_len]), hnz_len, Nat.sub_self]
        simp [poly5ToZP_nil]

private def compBetaVTable12 : List (List Poly5) := compBetaVTable 12
private def compBetaV (l j : ℕ) : Poly5 := getBeta5 compBetaVTable12 l j
private lemma poly5ToZP_compBetaV {l j : ℕ} (hlj : l + j ≤ 12) :
    poly5ToZP (compBetaV l j) = symBetaV l j := by
  have h := poly5ToZP_compBetaVTableAux (N := 12) le_rfl (l + j) hlj j (by omega)
  simpa [compBetaV, compBetaVTable12, compBetaVTable, Nat.add_sub_cancel] using h

private def extractBetaTargets (t : List (List Poly5)) : List Poly5 :=
  let g (l j : ℕ) : Poly5 := getBeta5 t l j
  [g 1 0, g 1 1, g 1 2, g 1 3, g 1 4, g 1 5, g 1 6, g 1 7, g 1 8, g 1 9, g 1 10, g 1 11, g 3 0]
private def expectedBetaTargets : List Poly5 :=
  [ [], [], [(⟨1, 0, 0, 0, 0⟩, q 3 32)], [],
    [(⟨0, 1, 0, 0, 0⟩, q 135 2048)], [(⟨2, 0, 0, 0, 0⟩, q 81 2048)],
    [(⟨0, 0, 1, 0, 0⟩, q 14175 65536)], [(⟨1, 1, 0, 0, 0⟩, q 27135 65536)],
    [(⟨0, 0, 0, 1, 0⟩, q 14056875 8388608), (⟨3, 0, 0, 0, 0⟩, q 5103 32768)],
    [(⟨0, 2, 0, 0, 0⟩, q 17465625 8388608), (⟨1, 0, 1, 0, 0⟩, q 8717625 2097152)],
    [(⟨0, 0, 0, 0, 1⟩, q 6394952025 268435456), (⟨2, 1, 0, 0, 0⟩, q 3208815 524288)],
    [(⟨0, 1, 1, 0, 0⟩, q 9152868375 134217728),
     (⟨1, 0, 0, 1, 0⟩, q 19187634375 268435456), (⟨4, 0, 0, 0, 0⟩, q 1754703 1048576)],
    [(⟨1, 0, 0, 0, 0⟩, q (-3) 4)] ]
private theorem extractBetaTargets_eq :
    extractBetaTargets compBetaVTable12 = expectedBetaTargets := by decide +kernel
private lemma compBetaV_eq_of_idx {l j i : ℕ} {target : Poly5}
    (h1 : (extractBetaTargets compBetaVTable12)[i]? = some (compBetaV l j))
    (h2 : expectedBetaTargets[i]? = some target) : compBetaV l j = target := by
  have h := congrArg (·[i]?) extractBetaTargets_eq; rw [h1, h2] at h; exact Option.some.inj h
private lemma symC_eq_of_compBetaV {j i : ℕ} (hj : j ≤ 11) {target : Poly5}
    (h1 : (extractBetaTargets compBetaVTable12)[i]? = some (compBetaV 1 j))
    (h2 : expectedBetaTargets[i]? = some target) :
    symC (j + 1) = MvPolynomial.C (2 : ℚ) * poly5ToZP target := by
  rw [symC_succ, ← poly5ToZP_compBetaV (by omega), compBetaV_eq_of_idx h1 h2,
    show (2 : ZetaPoly) = MvPolynomial.C (2 : ℚ) from (map_ofNat MvPolynomial.C 2).symm]
private lemma mul_C_rat (a b : ℚ) (x : ZetaPoly) :
    MvPolynomial.C a * (x * MvPolynomial.C b) = MvPolynomial.C (a * b) * x := by
  rw [mul_comm x, ← mul_assoc, ← map_mul]

/-! ### 3. Explicit Coefficients $c_1, \dots, c_{12}$ and Nine-Order Energy Display -/

theorem symC_one : symC 1 = 0 := by
  rw [symC_eq_of_compBetaV (j := 0) (i := 0) (by omega) rfl rfl, poly5ToZP_nil, mul_zero]
theorem symC_two : symC 2 = 0 := by
  rw [symC_eq_of_compBetaV (j := 1) (i := 1) (by omega) rfl rfl, poly5ToZP_nil, mul_zero]
theorem symC_three : symC 3 = MvPolynomial.C (3 / 16 : ℚ) * symOddZeta 0 := by
  rw [symC_eq_of_compBetaV (j := 2) (i := 2) (by omega) rfl rfl]
  simp only [poly5ToZP, monom5ToZP, qToRat_q, pow_zero, pow_one, mul_one, add_zero, mul_C_rat]
  norm_num
theorem symC_four : symC 4 = 0 := by
  rw [symC_eq_of_compBetaV (j := 3) (i := 3) (by omega) rfl rfl, poly5ToZP_nil, mul_zero]
theorem symC_five : symC 5 = MvPolynomial.C (135 / 1024 : ℚ) * symOddZeta 1 := by
  rw [symC_eq_of_compBetaV (j := 4) (i := 4) (by omega) rfl rfl]
  simp only [poly5ToZP, monom5ToZP, qToRat_q, pow_zero, pow_one, mul_one, one_mul, add_zero,
    mul_C_rat]; norm_num
theorem symC_six : symC 6 = MvPolynomial.C (81 / 1024 : ℚ) * symOddZeta 0 ^ 2 := by
  rw [symC_eq_of_compBetaV (j := 5) (i := 5) (by omega) rfl rfl]
  simp only [poly5ToZP, monom5ToZP, qToRat_q, pow_zero, mul_one, add_zero, mul_C_rat]; norm_num
theorem symC_seven : symC 7 = MvPolynomial.C (14175 / 32768 : ℚ) * symOddZeta 2 := by
  rw [symC_eq_of_compBetaV (j := 6) (i := 6) (by omega) rfl rfl]
  simp only [poly5ToZP, monom5ToZP, qToRat_q, pow_zero, pow_one, mul_one, one_mul, add_zero,
    mul_C_rat]; norm_num
theorem symC_eight :
    symC 8 = MvPolynomial.C (27135 / 32768 : ℚ) * symOddZeta 0 * symOddZeta 1 := by
  rw [symC_eq_of_compBetaV (j := 7) (i := 7) (by omega) rfl rfl]
  simp only [poly5ToZP, monom5ToZP, qToRat_q, pow_zero, pow_one, mul_one, add_zero, mul_C_rat]
  norm_num; ring
theorem symC_nine :
    symC 9 = MvPolynomial.C (5103 / 16384 : ℚ) * symOddZeta 0 ^ 3 +
      MvPolynomial.C (14056875 / 4194304 : ℚ) * symOddZeta 3 := by
  rw [symC_eq_of_compBetaV (j := 8) (i := 8) (by omega) rfl rfl]
  simp only [poly5ToZP, monom5ToZP, qToRat_q, pow_zero, pow_one, mul_one, one_mul, add_zero,
    mul_add, mul_C_rat]; norm_num; ring
theorem symC_ten :
    symC 10 = MvPolynomial.C (17465625 / 4194304 : ℚ) * symOddZeta 1 ^ 2 +
      MvPolynomial.C (8717625 / 1048576 : ℚ) * symOddZeta 0 * symOddZeta 2 := by
  rw [symC_eq_of_compBetaV (j := 9) (i := 9) (by omega) rfl rfl]
  simp only [poly5ToZP, monom5ToZP, qToRat_q, pow_zero, pow_one, mul_one, one_mul, add_zero,
    mul_add, mul_C_rat]; norm_num; ring
theorem symC_eleven :
    symC 11 = MvPolynomial.C (3208815 / 262144 : ℚ) * symOddZeta 0 ^ 2 * symOddZeta 1 +
      MvPolynomial.C (6394952025 / 134217728 : ℚ) * symOddZeta 4 := by
  rw [symC_eq_of_compBetaV (j := 10) (i := 10) (by omega) rfl rfl]
  simp only [poly5ToZP, monom5ToZP, qToRat_q, pow_zero, pow_one, mul_one, one_mul, add_zero,
    mul_add, mul_C_rat]; norm_num; ring
theorem symC_twelve :
    symC 12 = MvPolynomial.C (1754703 / 524288 : ℚ) * symOddZeta 0 ^ 4 +
      MvPolynomial.C (9152868375 / 67108864 : ℚ) * symOddZeta 1 * symOddZeta 2 +
      MvPolynomial.C (19187634375 / 134217728 : ℚ) * symOddZeta 0 * symOddZeta 3 := by
  rw [symC_eq_of_compBetaV (j := 11) (i := 11) (by omega) rfl rfl]
  simp only [poly5ToZP, monom5ToZP, qToRat_q, pow_zero, pow_one, mul_one, one_mul, add_zero,
    mul_add, mul_C_rat]; norm_num; ring

/-- Nine-order large-$\bar{b}$ vacuum energy expansion (`MTDSPCM.tex:319-323`). -/
theorem energyExpansionV_nine (bBar : ℝ) :
    1 + 2 * ∑ j ∈ Finset.range 9, whBetaV 1 j * bBar ^ (-(j : ℤ) - 1) =
      1 + (3 * (riemannZeta (3 : ℕ)).re / 16) * bBar ^ (-3 : ℤ) +
        (135 * (riemannZeta (5 : ℕ)).re / 1024) * bBar ^ (-5 : ℤ) +
        (81 * (riemannZeta (3 : ℕ)).re ^ 2 / 1024) * bBar ^ (-6 : ℤ) +
        (14175 * (riemannZeta (7 : ℕ)).re / 32768) * bBar ^ (-7 : ℤ) +
        (27135 * (riemannZeta (5 : ℕ)).re * (riemannZeta (3 : ℕ)).re / 32768) *
          bBar ^ (-8 : ℤ) +
        (189 * (6912 * (riemannZeta (3 : ℕ)).re ^ 3 +
          74375 * (riemannZeta (9 : ℕ)).re) / 4194304) * bBar ^ (-9 : ℤ) := by
  have h2b (j : ℕ) : 2 * whBetaV 1 j = zetaEval (symC (j + 1)) := (realC_succ j).symm
  rw [Finset.mul_sum]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  simp only [← mul_assoc, h2b, Nat.zero_add, Nat.reduceAdd, symC_one, symC_two, symC_three,
    symC_four, symC_five, symC_six, symC_seven, symC_eight, symC_nine, map_zero, map_add,
    map_mul, map_pow, zetaEval_C, zetaEval_symOddZeta]
  norm_num; ring

/-! ### 4. Observations 1, 2, and 3 (`MTDSPCM.tex:338-353`) -/

private noncomputable def monom5ToFinsupp (m : Monom5) : ZetaVar →₀ ℕ :=
  Finsupp.single (.oddZeta 0) m.e0 + Finsupp.single (.oddZeta 1) m.e1 +
    Finsupp.single (.oddZeta 2) m.e2 + Finsupp.single (.oddZeta 3) m.e3 +
    Finsupp.single (.oddZeta 4) m.e4

private lemma monom5ToFinsupp_inj : Function.Injective monom5ToFinsupp := by
  intro a b h
  have h0 := congrArg (· (.oddZeta 0)) h; have h1 := congrArg (· (.oddZeta 1)) h
  have h2 := congrArg (· (.oddZeta 2)) h; have h3 := congrArg (· (.oddZeta 3)) h
  have h4 := congrArg (· (.oddZeta 4)) h
  simp only [monom5ToFinsupp, Finsupp.add_apply, Finsupp.single_apply, ZetaVar.oddZeta.injEq]
    at h0 h1 h2 h3 h4
  cases a; cases b; simp_all

private lemma monom5ToZP_mul_C (m : Monom5) (c : ℚ) :
    monom5ToZP m * MvPolynomial.C c = MvPolynomial.monomial (monom5ToFinsupp m) c := by
  simp only [monom5ToZP, monom5ToFinsupp, symOddZeta_def, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one]
  rw [mul_comm, MvPolynomial.C_mul_monomial, mul_one]

private lemma oddZetaExpWeight_le_twelve_facts {e : ℕ →₀ ℕ} {w : ℕ}
    (he : oddZetaExpWeight e = w) (hw : w ≤ 12) :
    (∀ k, 5 ≤ k → e k = 0) ∧
      oddZetaExpWeight e = 3 * e 0 + 5 * e 1 + 7 * e 2 + 9 * e 3 + 11 * e 4 ∧
      e.mapDomain ZetaVar.oddZeta = monom5ToFinsupp ⟨e 0, e 1, e 2, e 3, e 4⟩ := by
  have hk0 : ∀ k, 5 ≤ k → e k = 0 := fun k hk ↦ by
    by_contra hne
    have hle : (2 * k + 3) * e k ≤ w := he ▸ oddZetaExpWeight_eq_sum e ▸ Finset.single_le_sum
      (f := fun j ↦ (2 * j + 3) * e j) (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hne)
    have h2k : 2 * k + 3 ≤ w := le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hne)) hle
    omega
  have hsub : e.support ⊆ Finset.range 5 := fun k hk ↦ Finset.mem_range.mpr (by
    by_contra h5; exact Finsupp.mem_support_iff.mp hk (hk0 k (by omega)))
  have hsum : oddZetaExpWeight e = 3 * e 0 + 5 * e 1 + 7 * e 2 + 9 * e 3 + 11 * e 4 := by
    rw [oddZetaExpWeight_eq_sum, Finset.sum_subset hsub (fun k _ hnot ↦ by
      simp [Finsupp.notMem_support_iff.mp hnot])]
    simp [Finset.sum_range_succ]
  have hmap : e.mapDomain ZetaVar.oddZeta = monom5ToFinsupp ⟨e 0, e 1, e 2, e 3, e 4⟩ := by
    ext v; cases v with
    | logTwo | piSq =>
      rw [Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨k, hk⟩; cases hk)]
      simp [monom5ToFinsupp]
    | oddZeta k =>
      rw [Finsupp.mapDomain_apply_of_injective (fun _ _ h ↦ ZetaVar.oddZeta.inj h)]
      rcases lt_or_ge k 5 with hk5 | hk5
      · interval_cases k <;> simp [monom5ToFinsupp]
      · rw [hk0 k hk5]; simp [monom5ToFinsupp, show k ≠ 0 by omega, show k ≠ 1 by omega,
          show k ≠ 2 by omega, show k ≠ 3 by omega, show k ≠ 4 by omega]
  exact ⟨hk0, hsum, hmap⟩

private def monom5List12 : List Monom5 :=
  (List.range 5).flatMap fun a ↦ (List.range 3).flatMap fun b ↦
  (List.range 2).flatMap fun c ↦ (List.range 2).flatMap fun d ↦
  (List.range 2).map fun e ↦ ⟨a, b, c, d, e⟩
private lemma nodup_monom5List12 : monom5List12.Nodup := by decide
private lemma mem_monom5List12 {a b c d e : ℕ} (ha : a < 5) (hb : b < 3) (hc : c < 2)
    (hd : d < 2) (he : e < 2) : (⟨a, b, c, d, e⟩ : Monom5) ∈ monom5List12 := by
  simp only [monom5List12, List.mem_flatMap, List.mem_map, List.mem_range]
  exact ⟨a, ha, b, hb, c, hc, d, hd, e, he, rfl⟩

private noncomputable def monom5ToExp (m : Monom5) : ℕ →₀ ℕ :=
  Finsupp.single 0 m.e0 + Finsupp.single 1 m.e1 + Finsupp.single 2 m.e2 +
    Finsupp.single 3 m.e3 + Finsupp.single 4 m.e4
private lemma oddZetaExpWeight_monom5ToExp (m : Monom5) :
    oddZetaExpWeight (monom5ToExp m) = weight5 m := by
  simp only [monom5ToExp, oddZetaExpWeight_def, map_add, Finsupp.weight_single, smul_eq_mul,
    weight5]; ring

private lemma oddZetaMonomialDim_eq_filter_length {w : ℕ} (hw : w ≤ 12) :
    oddZetaMonomialDim w = (monom5List12.filter (fun m ↦ weight5 m == w)).length := by
  rw [oddZetaMonomialDim_eq_natCard]
  let L := monom5List12.filter (fun m ↦ weight5 m == w)
  have hequiv : {e : ℕ →₀ ℕ // oddZetaExpWeight e = w} ≃ {m : Monom5 // m ∈ L} :=
    { toFun := fun e ↦ ⟨⟨e.1 0, e.1 1, e.1 2, e.1 3, e.1 4⟩, by
        obtain ⟨_, hsum, _⟩ := oddZetaExpWeight_le_twelve_facts e.2 hw
        have hw' : 3 * e.1 0 + 5 * e.1 1 + 7 * e.1 2 + 9 * e.1 3 + 11 * e.1 4 = w := by
          rw [← hsum, e.2]
        exact List.mem_filter.mpr
          ⟨mem_monom5List12 (by omega) (by omega) (by omega) (by omega) (by omega),
            beq_iff_eq.mpr (by simpa [weight5] using hw')⟩⟩
      invFun := fun m ↦ ⟨monom5ToExp m.1, by
        rw [oddZetaExpWeight_monom5ToExp, beq_iff_eq.mp (List.mem_filter.mp m.2).2]⟩
      left_inv := fun e ↦ by
        ext k; obtain ⟨hk0, _, _⟩ := oddZetaExpWeight_le_twelve_facts e.2 hw
        rcases lt_or_ge k 5 with hk5 | hk5
        · interval_cases k <;> simp [monom5ToExp]
        · rw [hk0 k hk5]; simp [monom5ToExp, Finsupp.single_apply]; omega
      right_inv := fun m ↦ by ext; simp [monom5ToExp] }
  rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card,
    Fintype.card_of_subtype L.toFinset (fun m ↦ List.mem_toFinset),
    List.toFinset_card_of_nodup (nodup_monom5List12.filter _)]

private lemma dim_check {w k : ℕ} (hw : w ≤ 12)
    (h : (monom5List12.filter (fun m ↦ weight5 m == w)).length = k) :
    oddZetaMonomialDim w = k := by
  rw [oddZetaMonomialDim_eq_filter_length hw, h]
theorem oddZetaMonomialDim_one : oddZetaMonomialDim 1 = 0 := dim_check (by omega) rfl
theorem oddZetaMonomialDim_two : oddZetaMonomialDim 2 = 0 := dim_check (by omega) rfl
theorem oddZetaMonomialDim_four : oddZetaMonomialDim 4 = 0 := dim_check (by omega) rfl
theorem oddZetaMonomialDim_five : oddZetaMonomialDim 5 = 1 := dim_check (by omega) rfl
theorem oddZetaMonomialDim_seven : oddZetaMonomialDim 7 = 1 := dim_check (by omega) rfl
theorem oddZetaMonomialDim_eight : oddZetaMonomialDim 8 = 1 := dim_check (by omega) rfl
theorem oddZetaMonomialDim_ten : oddZetaMonomialDim 10 = 2 := dim_check (by omega) rfl
theorem oddZetaMonomialDim_eleven : oddZetaMonomialDim 11 = 2 := dim_check (by omega) rfl

private lemma coeff_poly5ToZP_eq_zero_of_notMem {p : Poly5} {m : Monom5}
    (hm : m ∉ p.map Prod.fst) : (poly5ToZP p).coeff (monom5ToFinsupp m) = 0 := by
  induction p with
  | nil => simp [poly5ToZP]
  | cons hd rest ih =>
    rcases hd with ⟨m', c'⟩; simp only [List.map_cons, List.mem_cons, not_or] at hm
    rw [poly5ToZP, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, monom5ToZP_mul_C,
      MvPolynomial.coeff_monomial,
      ite_eq_right_iff.mpr (fun h ↦ False.elim (hm.1 (monom5ToFinsupp_inj h.symm))), zero_add]
    exact ih hm.2
private lemma coeff_poly5ToZP_mem {p : Poly5} (hnodup : (p.map Prod.fst).Nodup)
    {m : Monom5} {c : QRat} (hm : (m, c) ∈ p) :
    (poly5ToZP p).coeff (monom5ToFinsupp m) = qToRat c := by
  induction p with
  | nil => simp at hm
  | cons hd rest ih =>
    rcases hd with ⟨m', c'⟩; simp only [List.map_cons, List.nodup_cons] at hnodup
    rw [poly5ToZP, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, monom5ToZP_mul_C,
      MvPolynomial.coeff_monomial]
    rcases List.mem_cons.mp hm with h_eq | h_mem
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h_eq
      rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), coeff_poly5ToZP_eq_zero_of_notMem hnodup.1,
        add_zero]
    · have hne : m' ≠ m := fun h ↦ by
        subst h; exact hnodup.1 (List.mem_map.mpr ⟨(m', c), h_mem, rfl⟩)
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hne (monom5ToFinsupp_inj h))), zero_add]
      exact ih hnodup.2 h_mem
private lemma mem_of_coeff_poly5ToZP_ne_zero {p : Poly5} {d : ZetaVar →₀ ℕ}
    (hd : (poly5ToZP p).coeff d ≠ 0) : ∃ m c, (m, c) ∈ p ∧ d = monom5ToFinsupp m := by
  induction p with
  | nil => simp [poly5ToZP] at hd
  | cons hd0 rest ih =>
    rcases hd0 with ⟨m, c⟩
    rw [poly5ToZP, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, monom5ToZP_mul_C,
      MvPolynomial.coeff_monomial] at hd
    by_cases hdm : monom5ToFinsupp m = d
    · exact ⟨m, c, List.mem_cons_self, hdm.symm⟩
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hdm h)), zero_add] at hd
      obtain ⟨m', c', hm', hdeq⟩ := ih hd
      exact ⟨m', c', List.mem_cons_of_mem _ hm', hdeq⟩

private def expectedPolyC (w : ℕ) : Poly5 :=
  if w = 0 then pOne5 else smul5 (ofNatQ 2) (expectedBetaTargets[w - 1]?.getD [])
private lemma poly5ToZP_expectedPolyC {w : ℕ} (hw : w ≤ 12) :
    poly5ToZP (expectedPolyC w) = symC w := by
  cases w with
  | zero => simp [expectedPolyC, poly5ToZP_pOne5]
  | succ j =>
    have hj : j < 12 := by omega
    have h1 : (extractBetaTargets compBetaVTable12)[j]? = some (compBetaV 1 j) := by
      interval_cases j <;> rfl
    have h2 : expectedBetaTargets[j]? = some (expectedBetaTargets[j]?.getD []) := by
      interval_cases j <;> rfl
    rw [expectedPolyC, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero j)),
      Nat.succ_sub_one, poly5ToZP_smul5, qToRat_ofNatQ, ← compBetaV_eq_of_idx h1 h2,
      poly5ToZP_compBetaV (by omega), symC_succ,
      show MvPolynomial.C ((2 : ℕ) : ℚ) = (2 : ZetaPoly) by
        rw [Nat.cast_ofNat, map_ofNat]]
private lemma check_expectedPolyC_pos_nodup :
    ((List.range 13).all fun w ↦
      let p := expectedPolyC w
      decide ((p.all fun t ↦ 0 < t.2.num) ∧ (p.map Prod.fst).Nodup)) = true := by decide
private lemma check_fullSpan_le_twelve :
    ((List.range 13).all fun w ↦
      let p := expectedPolyC w
      (monom5List12.filter (fun m ↦ weight5 m == w)).all fun m ↦
        p.any (fun t ↦ t.1 == m)) = true := by decide

private lemma expectedPolyC_pos_nodup {w : ℕ} (hw : w ≤ 12) :
    (∀ t ∈ expectedPolyC w, (0 : ℚ) < qToRat t.2) ∧
      ((expectedPolyC w).map Prod.fst).Nodup := by
  have hchk := List.all_eq_true.mp check_expectedPolyC_pos_nodup w (List.mem_range.mpr (by omega))
  obtain ⟨hall, hnodup⟩ := of_decide_eq_true hchk
  exact ⟨fun t ht ↦ (qToRat_pos_iff t.2).mpr
    (of_decide_eq_true (List.all_eq_true.mp hall t ht)), hnodup⟩

/-- Observation 1 (`MTDSPCM.tex:338-343`): every odd-zeta monomial of weight `w ≤ 12` appears with
strictly positive (hence nonzero) coefficient in `symC w`. -/
theorem obsOne_fullSpan_le_twelve {w : ℕ} (hw : w ≤ 12) {e : ℕ →₀ ℕ}
    (he : oddZetaExpWeight e = w) :
    0 < (symC w).coeff (e.mapDomain ZetaVar.oddZeta) ∧
      (symC w).coeff (e.mapDomain ZetaVar.oddZeta) ≠ 0 := by
  obtain ⟨_, hsum, hmap⟩ := oddZetaExpWeight_le_twelve_facts he hw
  have hw' : 3 * e 0 + 5 * e 1 + 7 * e 2 + 9 * e 3 + 11 * e 4 = w := by rw [← hsum, he]
  let m : Monom5 := ⟨e 0, e 1, e 2, e 3, e 4⟩
  have hm_mem : m ∈ monom5List12.filter (fun m ↦ weight5 m == w) :=
    List.mem_filter.mpr ⟨mem_monom5List12 (by omega) (by omega) (by omega) (by omega) (by omega),
      beq_iff_eq.mpr (by simpa [weight5] using hw')⟩
  have hchk := List.all_eq_true.mp check_fullSpan_le_twelve w (List.mem_range.mpr (by omega))
  obtain ⟨⟨m', c⟩, ht, htm⟩ := List.any_eq_true.mp (List.all_eq_true.mp hchk m hm_mem)
  obtain rfl : m' = m := beq_iff_eq.mp htm
  obtain ⟨hpos, hnodup⟩ := expectedPolyC_pos_nodup hw
  have hcoeff_pos : 0 < (symC w).coeff (e.mapDomain ZetaVar.oddZeta) := by
    rw [hmap, ← poly5ToZP_expectedPolyC hw, coeff_poly5ToZP_mem hnodup ht]
    exact hpos (m, c) ht
  exact ⟨hcoeff_pos, hcoeff_pos.ne'⟩

/-- Observation 2 (`MTDSPCM.tex:346`): all nonzero monomial coefficients in $c_w$ for
$0 \le w \le 12$ are strictly positive. -/
theorem obsTwo_monomial_coeff_pos {w : ℕ} (hw : w ≤ 12) {d : ZetaVar →₀ ℕ}
    (hd : d ∈ (symC w).support) : 0 < (symC w).coeff d := by
  obtain ⟨hpos, hnodup⟩ := expectedPolyC_pos_nodup hw
  rw [← poly5ToZP_expectedPolyC hw, MvPolynomial.mem_support_iff] at hd
  obtain ⟨m, c, hm, rfl⟩ := mem_of_coeff_poly5ToZP_ne_zero hd
  rw [← poly5ToZP_expectedPolyC hw, coeff_poly5ToZP_mem hnodup hm]
  exact hpos (m, c) hm

/-- Lower bound `1 ≤ (riemannZeta (n : ℕ)).re` for every integer `n ≥ 2`. -/
theorem one_le_riemannZeta_nat_re {n : ℕ} (hn : 2 ≤ n) :
    (1 : ℝ) ≤ (riemannZeta (n : ℕ)).re := by
  have hs : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ n) := by
    simpa [Function.comp_def, one_div, Nat.cast_add, Nat.cast_one] using
      ((Real.summable_nat_pow_inv (p := n)).mpr (by omega)).comp_injective (add_left_injective 1)
  have hof : Complex.ofReal (∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ n) = riemannZeta (n : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow
      (by simp only [Complex.natCast_re, Nat.one_lt_cast]; omega), Complex.ofReal_tsum]
    exact tsum_congr fun k ↦ by rw [Complex.cpow_natCast]; push_cast; rfl
  have hts : (∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ n) = (riemannZeta (n : ℕ)).re := by
    simpa using congrArg Complex.re hof
  rw [← hts]
  simpa using hs.le_tsum 0 fun _ _ ↦ by positivity

/-- Positivity `0 < (riemannZeta (n : ℕ)).re` for every integer `n ≥ 2`. -/
theorem riemannZeta_nat_re_pos {n : ℕ} (hn : 2 ≤ n) : 0 < (riemannZeta (n : ℕ)).re :=
  lt_of_lt_of_le zero_lt_one (one_le_riemannZeta_nat_re hn)

private lemma realZetaVal_pos (v : ZetaVar) : 0 < realZetaVal v := by
  cases v with
  | logTwo => rw [realZetaVal_logTwo]; exact Real.log_pos (by norm_num)
  | piSq => rw [realZetaVal_piSq]; exact pow_pos Real.pi_pos 2
  | oddZeta k => rw [realZetaVal_oddZeta]; exact riemannZeta_nat_re_pos (by omega)

/-- Observation 2 (real values): `0 ≤ realC w` for all `0 ≤ w ≤ 12`. -/
theorem obsTwo_realC_nonneg {w : ℕ} (hw : w ≤ 12) : 0 ≤ realC w := by
  rw [realC_apply, zetaEval_apply, MvPolynomial.eval₂_eq]
  refine Finset.sum_nonneg fun d hd ↦ mul_nonneg
    (Rat.cast_pos.mpr (obsTwo_monomial_coeff_pos hw hd)).le
    (Finset.prod_nonneg fun v _ ↦ pow_nonneg (realZetaVal_pos v).le _)

private lemma check_expectedPolyC_nonempty : (([0, 3, 5, 6, 7, 8, 9, 10, 11, 12] :
    List ℕ).all fun w ↦ !(expectedPolyC w).isEmpty) = true := by decide

/-- Observation 2 (strict real positivity): `0 < realC w` for
`w ∈ {0, 3, 5, 6, 7, 8, 9, 10, 11, 12}`. -/
theorem obsTwo_realC_pos {w : ℕ}
    (hw : w ∈ ({0, 3, 5, 6, 7, 8, 9, 10, 11, 12} : Finset ℕ)) : 0 < realC w := by
  have hw12 : w ≤ 12 := by fin_cases hw <;> omega
  have hne_bool := List.all_eq_true.mp check_expectedPolyC_nonempty w (by fin_cases hw <;> decide)
  obtain ⟨⟨m, c⟩, hm_mem⟩ : ∃ t, t ∈ expectedPolyC w :=
    List.exists_mem_of_ne_nil _ (fun h ↦ by simp [h] at hne_bool)
  obtain ⟨hpos, hnodup⟩ := expectedPolyC_pos_nodup hw12
  have hd_mem : monom5ToFinsupp m ∈ (symC w).support := by
    rw [MvPolynomial.mem_support_iff, ← poly5ToZP_expectedPolyC hw12,
      coeff_poly5ToZP_mem hnodup hm_mem]
    exact (hpos (m, c) hm_mem).ne'
  rw [realC_apply, zetaEval_apply, MvPolynomial.eval₂_eq]
  refine Finset.sum_pos' (fun d hd ↦ ?_) ⟨monom5ToFinsupp m, hd_mem, ?_⟩
  · exact mul_nonneg (Rat.cast_pos.mpr (obsTwo_monomial_coeff_pos hw12 hd)).le
      (Finset.prod_nonneg fun v _ ↦ pow_nonneg (realZetaVal_pos v).le _)
  · exact mul_pos (Rat.cast_pos.mpr (obsTwo_monomial_coeff_pos hw12 hd_mem))
      (Finset.prod_pos fun v _ ↦ pow_pos (realZetaVal_pos v) _)

/-- Observation 2 counterexample for general $\beta^V_{\frac{1}{2}-l, l-j}$ (`MTDSPCM.tex:346`):
$\beta^V_{-5/2, 3} = -\frac{3}{4} \zeta(3)$. -/
theorem symBetaV_three_zero : symBetaV 3 0 = MvPolynomial.C (-3 / 4 : ℚ) * symOddZeta 0 := by
  rw [← poly5ToZP_compBetaV (l := 3) (j := 0) (by omega),
    compBetaV_eq_of_idx (i := 12) rfl rfl]
  simp only [poly5ToZP, monom5ToZP, qToRat_q, pow_zero, pow_one, mul_one, add_zero]
  norm_num; ring
theorem symBetaV_three_zero_coeff_neg :
    (symBetaV 3 0).coeff (Finsupp.single (.oddZeta 0) 1) < 0 := by
  rw [symBetaV_three_zero]; simp [symOddZeta_def, MvPolynomial.C_mul_X_eq_monomial]; norm_num
theorem whBetaV_three_zero : whBetaV 3 0 = -(3 / 4 : ℝ) * (riemannZeta (3 : ℕ)).re := by
  rw [whBetaV_apply, symBetaV_three_zero, map_mul, zetaEval_C, zetaEval_symOddZeta]; norm_num
theorem whBetaV_three_zero_neg : whBetaV 3 0 < 0 := by
  rw [whBetaV_three_zero]
  exact mul_neg_of_neg_of_pos (by norm_num) (riemannZeta_nat_re_pos (by omega))

private lemma dOddZeta_C_mul (k : ℕ) (q : ℚ) (p : ZetaPoly) :
    dOddZeta k (MvPolynomial.C q * p) = MvPolynomial.C q * dOddZeta k p := by
  rw [Derivation.leibniz, dOddZeta_C, smul_zero, add_zero, smul_eq_mul]

/-- Observation 3 (`MTDSPCM.tex:351`): exact derivative $\partial_{\zeta(3)} c_{12}$. -/
theorem dOddZeta_zero_symC_twelve :
    dOddZeta 0 (symC 12) =
      MvPolynomial.C (1754703 / 131072 : ℚ) * symOddZeta 0 ^ 3 +
        MvPolynomial.C (19187634375 / 134217728 : ℚ) * symOddZeta 3 := by
  rw [symC_twelve, map_add, map_add, mul_assoc, mul_assoc, dOddZeta_C_mul, dOddZeta_C_mul,
    dOddZeta_C_mul, Derivation.leibniz_pow, Derivation.leibniz, Derivation.leibniz]
  simp only [dOddZeta_symOddZeta_self, dOddZeta_symOddZeta_of_ne (show (1 : ℕ) ≠ 0 by decide),
    dOddZeta_symOddZeta_of_ne (show (2 : ℕ) ≠ 0 by decide),
    dOddZeta_symOddZeta_of_ne (show (3 : ℕ) ≠ 0 by decide),
    smul_eq_mul, nsmul_eq_mul, mul_one, Nat.cast_ofNat, mul_zero, add_zero, zero_add]
  rw [show (4 : ZetaPoly) = MvPolynomial.C (4 : ℚ) from (map_ofNat MvPolynomial.C 4).symm,
    ← mul_assoc, ← map_mul]
  norm_num

/-- Observation 3 (`MTDSPCM.tex:352`): $c_9$ in the basis $\{\zeta(3)^3, \zeta(9)\}$. -/
theorem symC_nine_basis :
    symC 9 = MvPolynomial.C (5103 / 16384 : ℚ) * symOddZeta 0 ^ 3 +
      MvPolynomial.C (14056875 / 4194304 : ℚ) * symOddZeta 3 :=
  symC_nine

private lemma coeff_basis_three_nine (a b : ℚ) :
    (MvPolynomial.C a * symOddZeta 0 ^ 3 + MvPolynomial.C b * symOddZeta 3).coeff
        (Finsupp.single (.oddZeta 0) 3) = a ∧
      (MvPolynomial.C a * symOddZeta 0 ^ 3 + MvPolynomial.C b * symOddZeta 3).coeff
        (Finsupp.single (.oddZeta 3) 1) = b := by
  have h1 : MvPolynomial.C a * symOddZeta 0 ^ 3 =
      MvPolynomial.monomial (Finsupp.single (.oddZeta 0) 3) a := by
    rw [symOddZeta_def, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
  have h2 : MvPolynomial.C b * symOddZeta 3 =
      MvPolynomial.monomial (Finsupp.single (.oddZeta 3) 1) b := by
    rw [symOddZeta_def, MvPolynomial.C_mul_X_eq_monomial]
  have hne : Finsupp.single (ZetaVar.oddZeta 0) 3 ≠ Finsupp.single (ZetaVar.oddZeta 3) 1 := by
    intro h; have h0 := congrArg (· (.oddZeta 0)) h; simp at h0
  rw [h1, h2]
  constructor
  · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_monomial,
      MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      ite_eq_right_iff.mpr (fun h ↦ (hne h.symm).elim), add_zero]
  · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_monomial,
      MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr (fun h ↦ (hne h).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), zero_add]

/-- Bridge linking `obsThreeVecA` entries to the $\{\zeta(3)^3, \zeta(9)\}$ coefficients of
$\partial_{\zeta(3)} c_{12}$. -/
theorem obsThreeVecA_eq_coeff :
    obsThreeVecA 0 =
        (((dOddZeta 0 (symC 12)).coeff (Finsupp.single (.oddZeta 0) 3) : ℚ) : ℝ) ∧
      obsThreeVecA 1 =
        (((dOddZeta 0 (symC 12)).coeff (Finsupp.single (.oddZeta 3) 1) : ℚ) : ℝ) := by
  obtain ⟨h0, h1⟩ := coeff_basis_three_nine (1754703 / 131072) (19187634375 / 134217728)
  rw [← dOddZeta_zero_symC_twelve] at h0 h1
  rw [h0, h1, obsThreeVecA_zero, obsThreeVecA_one]
  constructor <;> norm_num

/-- Vector bridge equating `obsThreeVecA` with the $\{\zeta(3)^3, \zeta(9)\}$ coefficient vector
of $\partial_{\zeta(3)} c_{12}$. -/
theorem obsThreeVecA_eq_toLp_coeff :
    obsThreeVecA = WithLp.toLp 2 ![
      (((dOddZeta 0 (symC 12)).coeff (Finsupp.single (.oddZeta 0) 3) : ℚ) : ℝ),
      (((dOddZeta 0 (symC 12)).coeff (Finsupp.single (.oddZeta 3) 1) : ℚ) : ℝ)] := by
  ext i; fin_cases i
  · simpa using obsThreeVecA_eq_coeff.1
  · simpa using obsThreeVecA_eq_coeff.2

/-- Bridge linking `obsThreeVecB` entries to the $\{\zeta(3)^3, \zeta(9)\}$ coefficients of
$c_9$. -/
theorem obsThreeVecB_eq_coeff :
    obsThreeVecB 0 = (((symC 9).coeff (Finsupp.single (.oddZeta 0) 3) : ℚ) : ℝ) ∧
      obsThreeVecB 1 = (((symC 9).coeff (Finsupp.single (.oddZeta 3) 1) : ℚ) : ℝ) := by
  obtain ⟨h0, h1⟩ := coeff_basis_three_nine (5103 / 16384) (14056875 / 4194304)
  rw [← symC_nine_basis] at h0 h1
  rw [h0, h1, obsThreeVecB_zero, obsThreeVecB_one]
  constructor <;> norm_num

/-- Vector bridge equating `obsThreeVecB` with the $\{\zeta(3)^3, \zeta(9)\}$ coefficient vector
of $c_9$. -/
theorem obsThreeVecB_eq_toLp_coeff :
    obsThreeVecB = WithLp.toLp 2 ![
      (((symC 9).coeff (Finsupp.single (.oddZeta 0) 3) : ℚ) : ℝ),
      (((symC 9).coeff (Finsupp.single (.oddZeta 3) 1) : ℚ) : ℝ)] := by
  ext i; fin_cases i
  · simpa using obsThreeVecB_eq_coeff.1
  · simpa using obsThreeVecB_eq_coeff.2

/-- Squared sine of the angle between two vectors in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def sinSqAngle (a b : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 - (inner ℝ a b) ^ 2 / (‖a‖ ^ 2 * ‖b‖ ^ 2)

theorem sinSqAngle_def (a b : EuclideanSpace ℝ (Fin 2)) :
    sinSqAngle a b = 1 - (inner ℝ a b) ^ 2 / (‖a‖ ^ 2 * ‖b‖ ^ 2) := by rfl
@[simp] theorem sinSqAngle_apply (a b : EuclideanSpace ℝ (Fin 2)) :
    sinSqAngle a b = 1 - (inner ℝ a b) ^ 2 / (‖a‖ ^ 2 * ‖b‖ ^ 2) := by rfl

/-- Lagrange's identity in `EuclideanSpace ℝ (Fin 2)`:
$\sin^2 \theta_{a, b} = \frac{(a_0 b_1 - a_1 b_0)^2}{\|a\|^2 \|b\|^2}$. -/
theorem sinSqAngle_eq_det_sq_div {a b : EuclideanSpace ℝ (Fin 2)} (ha : a ≠ 0) (hb : b ≠ 0) :
    sinSqAngle a b = (a 0 * b 1 - a 1 * b 0) ^ 2 / (‖a‖ ^ 2 * ‖b‖ ^ 2) := by
  have hden : ‖a‖ ^ 2 * ‖b‖ ^ 2 ≠ 0 := mul_ne_zero
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr ha)) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hb))
  have hin : inner ℝ a b = a 0 * b 0 + a 1 * b 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
  have hna : ‖a‖ ^ 2 = a 0 ^ 2 + a 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [sq_abs]
  have hnb : ‖b‖ ^ 2 = b 0 ^ 2 + b 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [sq_abs]
  rw [sinSqAngle_apply, one_sub_div hden, hin, hna, hnb]; congr 1; ring

theorem obsThreeVecA_ne_zero : obsThreeVecA ≠ 0 := by
  intro h; have h0 := congrArg (· (0 : Fin 2)) h; simp at h0
theorem obsThreeVecB_ne_zero : obsThreeVecB ≠ 0 := by
  intro h; have h0 := congrArg (· (0 : Fin 2)) h; simp at h0

theorem sinSqAngle_obsThreeVec :
    sinSqAngle obsThreeVecA obsThreeVecB =
      (obsThreeVecA 0 * obsThreeVecB 1 - obsThreeVecA 1 * obsThreeVecB 0) ^ 2 /
        (‖obsThreeVecA‖ ^ 2 * ‖obsThreeVecB‖ ^ 2) :=
  sinSqAngle_eq_det_sq_div obsThreeVecA_ne_zero obsThreeVecB_ne_zero

theorem sinSqAngle_obsThreeVec_eq :
    sinSqAngle obsThreeVecA obsThreeVecB =
      (156482086118400000000 / 315830053783104689598500161 : ℝ) := by
  rw [sinSqAngle_obsThreeVec, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [obsThreeVecA_zero, obsThreeVecA_one, obsThreeVecB_zero, obsThreeVecB_one,
    Real.norm_eq_abs, sq_abs]; norm_num

/-- Observation 3 (`MTDSPCM.tex:353`): $\sin \theta_{a, b} = 7.0 \times 10^{-4}$ to within
$5 \times 10^{-6}$ (and in particular $< 0.0011$). -/
theorem obsThree_sin_theta_approx :
    |Real.sqrt (sinSqAngle obsThreeVecA obsThreeVecB) - (7 / 10000 : ℝ)| <
      (5 / 1000000 : ℝ) := by
  set s : ℝ := Real.sqrt (sinSqAngle obsThreeVecA obsThreeVecB)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsq : s ^ 2 = (156482086118400000000 / 315830053783104689598500161 : ℝ) := by
    rw [Real.sq_sqrt (by rw [sinSqAngle_obsThreeVec_eq]; norm_num), sinSqAngle_obsThreeVec_eq]
  have hs_lo : (695 / 1000000 : ℝ) < s := by
    nlinarith [show (695 / 1000000 : ℝ) ^ 2 < s ^ 2 by rw [hsq]; norm_num]
  have hs_hi : s < (705 / 1000000 : ℝ) := by
    nlinarith [show s ^ 2 < (705 / 1000000 : ℝ) ^ 2 by rw [hsq]; norm_num]
  rw [abs_lt]; constructor <;> linarith

theorem obsThree_sin_theta_lt :
    Real.sqrt (sinSqAngle obsThreeVecA obsThreeVecB) < (11 / 10000 : ℝ) := by
  have := (abs_lt.mp obsThree_sin_theta_approx).2; linarith

/-- Observation 3 (`MTDSPCM.tex:351-353`) expressed directly on the $\{\zeta(3)^3, \zeta(9)\}$
coefficient vectors of $\partial_{\zeta(3)} c_{12}$ and $c_9$. -/
theorem obsThree_coeff_sin_theta_approx :
    |Real.sqrt (sinSqAngle
      (WithLp.toLp 2 ![
        (((dOddZeta 0 (symC 12)).coeff (Finsupp.single (.oddZeta 0) 3) : ℚ) : ℝ),
        (((dOddZeta 0 (symC 12)).coeff (Finsupp.single (.oddZeta 3) 1) : ℚ) : ℝ)])
      (WithLp.toLp 2 ![
        (((symC 9).coeff (Finsupp.single (.oddZeta 0) 3) : ℚ) : ℝ),
        (((symC 9).coeff (Finsupp.single (.oddZeta 3) 1) : ℚ) : ℝ)])) -
      (7 / 10000 : ℝ)| < (5 / 1000000 : ℝ) := by
  rw [← obsThreeVecA_eq_toLp_coeff, ← obsThreeVecB_eq_toLp_coeff]
  exact obsThree_sin_theta_approx

theorem obsThree_coeff_sin_theta_lt :
    Real.sqrt (sinSqAngle
      (WithLp.toLp 2 ![
        (((dOddZeta 0 (symC 12)).coeff (Finsupp.single (.oddZeta 0) 3) : ℚ) : ℝ),
        (((dOddZeta 0 (symC 12)).coeff (Finsupp.single (.oddZeta 3) 1) : ℚ) : ℝ)])
      (WithLp.toLp 2 ![
        (((symC 9).coeff (Finsupp.single (.oddZeta 0) 3) : ℚ) : ℝ),
        (((symC 9).coeff (Finsupp.single (.oddZeta 3) 1) : ℚ) : ℝ)])) <
      (11 / 10000 : ℝ) := by
  rw [← obsThreeVecA_eq_toLp_coeff, ← obsThreeVecB_eq_toLp_coeff]
  exact obsThree_sin_theta_lt

/-! ### 5. Direct Sanity Checks on `symBeta 1 0..1` -/

private lemma symRInvCoeff_zero : symRInvCoeff 0 = 1 := by
  rw [symRInvCoeff_apply, symRInvSeries_eq_completeBellSeries,
    PowerSeries.coeff_completeBellSeries]; simp
private lemma symRCoeff_one : symRCoeff 1 = symLogTwo := by
  rw [symRCoeff_apply, symRSeries_def, PowerSeries.coeff_completeBellSeries,
    Combinatorics.completeBellPoly_one]; simp
private lemma symRInvCoeff_one : symRInvCoeff 1 = -symLogTwo := by
  rw [symRInvCoeff_apply, symRInvSeries_eq_completeBellSeries,
    PowerSeries.coeff_completeBellSeries, Combinatorics.completeBellPoly_one]; simp
private lemma symEta_two : symEta 2 = MvPolynomial.C (1 / 12 : ℚ) * symPiSq := by
  rw [symEta_of_two_le (by omega), show (2 : ℕ) = 2 * 1 by rfl, symZeta_two_mul,
    symEvenZeta_of_ne_zero (by omega), MvPolynomial.algebraMap_eq, ← mul_assoc, ← map_mul,
    pow_one, bernoulli_two]; norm_num
private lemma symRCoeff_two :
    symRCoeff 2 = MvPolynomial.C (1 / 24 : ℚ) * symPiSq +
      MvPolynomial.C (1 / 2 : ℚ) * symLogTwo ^ 2 := by
  rw [symRCoeff_apply, symRSeries_def, PowerSeries.coeff_completeBellSeries,
    Combinatorics.completeBellPoly_two, symRLogSeq_succ, symRLogSeq_succ, symEta_two, symEta_one,
    MvPolynomial.algebraMap_eq]
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
    map_one, one_mul, mul_add]
  rw [← mul_assoc (MvPolynomial.C ((2 : ℚ)⁻¹)), ← map_mul]; norm_num

private lemma whGammaRatio_eval {p N s : ℕ} {r : QRat} (h : compWhGammaRatio p N s = r) :
    whGammaRatio p N s = qToRat r := by rw [← compWhGammaRatio_eq, h]
private lemma whMatrixInv_eval {N j s : ℕ} (hj : j < N + 1) (hs : s < N + 1) {r : QRat}
    (h : compWhMatrixInv N j s = r) : whMatrixInv N ⟨j, hj⟩ ⟨s, hs⟩ = qToRat r := by
  rw [← compWhMatrixInv_eq N ⟨j, hj⟩ ⟨s, hs⟩, h]
private lemma C_eq_smul_one (q : ℚ) : (MvPolynomial.C q : ZetaPoly) = q • (1 : ZetaPoly) := by
  rw [← MvPolynomial.algebraMap_eq, Algebra.algebraMap_eq_smul_one]

theorem symBeta_one_zero_direct : symBeta 1 0 = -symLogTwo := by
  rw [symBeta_apply, whBetaWith_eq_sum_of_add_eq (l := 1) (j := 0) (N := 0) _ _ (by omega) rfl,
    Fin.sum_univ_one]
  simp only [show (0 : Fin 1) = ⟨0, by decide⟩ from rfl,
    whMatrixInv_eval (N := 0) (j := 0) (s := 0) (by decide) (by decide) (r := q 2 1) (by decide),
    whRHSWith_apply, Finset.range_one, Finset.sum_singleton, Finset.Icc_self, Nat.sub_self,
    zero_add, whBetaWith_zero_zero,
    whGammaRatio_eval (p := 0) (N := 0) (s := 0) (r := q 1 2) (by decide),
    symRInvCoeff_zero, symRCoeff_one, ascPochhammer_zero, eval_one, Nat.factorial_zero,
    Nat.cast_zero, Nat.cast_one, zero_sub, pow_one, mul_one, one_mul, div_one, qToRat_q]
  simp only [Algebra.algebraMap_eq_smul_one, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm,
    smul_smul, one_mul, mul_one]
  module
theorem whBeta_one_zero : whBeta 1 0 = -Real.log 2 := by
  rw [whBeta_apply, symBeta_one_zero_direct, map_neg, zetaEval_symLogTwo]

theorem symBeta_one_one_direct : symBeta 1 1 = MvPolynomial.C (1 / 2 : ℚ) * symLogTwo ^ 2 := by
  have hrhs0 : whRHSWith symRCoeff symRInvCoeff symBeta 1 0 =
      (1 / 96 : ℚ) • symPiSq + (1 / 8 : ℚ) • symLogTwo ^ 2 := by
    rw [whRHSWith_apply, Finset.range_one, Finset.sum_singleton, Finset.Icc_self,
      Finset.sum_singleton, Nat.sub_self, zero_add, Finset.range_one, Finset.sum_singleton,
      Nat.sub_self, symBeta_zero_zero,
      whGammaRatio_eval (p := 0) (N := 1) (s := 0) (r := q (-1) 4) (by decide),
      symRInvCoeff_zero, symRCoeff_two]
    simp only [Nat.cast_zero, zero_sub, zero_add, ascPochhammer_zero, eval_one,
      Nat.factorial_zero, Nat.cast_one, pow_one, mul_one, one_mul, qToRat_q,
      C_eq_smul_one, Algebra.algebraMap_eq_smul_one, mul_add, neg_mul,
      smul_mul_assoc, mul_smul_comm, smul_smul]
    module
  have hrhs1 : whRHSWith symRCoeff symRInvCoeff symBeta 1 1 =
      (-1 / 128 : ℚ) • symPiSq + (5 / 32 : ℚ) • symLogTwo ^ 2 := by
    rw [whRHSWith_apply, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
      show Finset.Icc 0 1 = {0, 1} by decide, show Finset.Icc 1 1 = {1} by decide,
      Finset.sum_pair (by decide), Finset.sum_singleton]
    simp only [Nat.sub_zero, Nat.sub_self, zero_add, Nat.reduceAdd, Nat.reduceSub,
      Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, symBeta_zero_zero,
      symBeta_zero_succ 0, symBeta_one_zero_direct,
      whGammaRatio_eval (p := 0) (N := 1) (s := 1) (r := q 1 2) (by decide),
      whGammaRatio_eval (p := 1) (N := 1) (s := 1) (r := q 3 4) (by decide),
      symRInvCoeff_zero, symRInvCoeff_one, symRCoeff_one, symRCoeff_two, ascPochhammer_zero,
      ascPochhammer_one, eval_one, eval_X, Nat.factorial_zero, Nat.factorial_one,
      Nat.cast_zero, Nat.cast_one, zero_sub, qToRat_q]
    norm_num
    simp only [C_eq_smul_one, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, mul_one,
      one_mul, ← sq]
    module
  rw [symBeta_apply, whBetaWith_eq_sum_of_add_eq (l := 1) (j := 1) (N := 1) _ _ (by omega) rfl,
    Fin.sum_univ_two]
  simp only [show (0 : Fin 2) = ⟨0, by decide⟩ from rfl,
    show (1 : Fin 2) = ⟨1, by decide⟩ from rfl, ← symBeta_def,
    whMatrixInv_eval (N := 1) (j := 1) (s := 0) (by decide) (by decide) (r := q 3 2) (by decide),
    whMatrixInv_eval (N := 1) (j := 1) (s := 1) (by decide) (by decide) (r := q 2 1) (by decide),
    hrhs0, hrhs1, qToRat_q, C_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_add,
    smul_smul, smul_mul_assoc, one_mul]
  module
theorem whBeta_one_one : whBeta 1 1 = 1 / 2 * Real.log 2 ^ 2 := by
  rw [whBeta_apply, symBeta_one_one_direct, map_mul, map_pow, zetaEval_C, zetaEval_symLogTwo]
  norm_num

end Papers.arxiv_2606_09972
