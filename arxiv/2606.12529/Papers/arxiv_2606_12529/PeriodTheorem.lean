module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Inês Aniceto, Paolo Arnaudo, Alex
   Ratcliffe, Michał Spaliński, "Analytic approaches to perturbations of strongly coupled
   Yang-Mills plasma", arXiv:2606.12529 (v1), https://arxiv.org/abs/2606.12529. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_12529.Defs
public import Papers.arxiv_2606_12529.ExactWKB
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-!
# Inductive WKB Period Theorem: Polynomial Invariants and Higher-Order Structure

Formalization of Appendix D.3 (`\label{firstS+jterms}`, lines 2412–2465) and the `A^{3/2}`
exponent accounting for Section 4.4
(`\label{largeqexpansionofalpha}`, line 898) of `arXiv:2606.12529v1` under standard Lean axioms,
covering Parts 1–2 below (Parts 3–4—contour period integrals `P(k, m)` and `P(k, m, n, A^2)` via
Beta/Gamma and `₂F₁` evaluations, and PNP period symmetry `β(q) = α(i q)`—live in
`Papers/arxiv_2606_12529/ContourPeriods.lean`):

1. **Inductive polynomial invariants (`wkbPoly`)**: for every `i ≥ 1`, `(wkbPoly i).natDegree =
   2 * i + 1`, `(wkbPoly i).leadingCoeff = Polynomial.C (wkbLeadCoeff i)` with `(-1)^i *
   wkbLeadCoeff i > 0`, and every monomial `x^r (A^2)^b` with nonzero coefficient satisfies
   `i + 1 ≤ r + b ≤ 2 * i + 1`. At odd WKB orders `i = 2m - 1`, setting `z = A u` yields
   exponents `A^{3/2 + 2 k' - 3m}` with `k' = r + b - 2m ∈ [0, 2m - 1]`.
2. **Exact match with `wkbRiccatiSeq` / `wkbPlus` and pole-freeness at `z = ±1`**: on the open
   slit domain `wkbBranchDomain s`, `wkbPlus scalarV2 (wkbSneg1Branch s) (i + 1) z` equals
   `evalBivarPoly (wkbPoly i) (1 - s^2) (z^2) / (z^{1 + i/2} (z^2 - (1 - s^2))^{1 + 3i/2})`
   for all `i ≥ 1`, with no `(z^2 - 1)` denominator factors.

## Source correspondence

- `article.tex` (`arXiv:2606.12529v1`): `\label{firstS+jterms}`, and
  `\label{largeqexpansionofalpha}` (line 898).
  Contour period evaluations and PNP
  symmetry are formalized in
  `Papers/arxiv_2606_12529/ContourPeriods.lean`.

## Formalization notes

- `\label{firstS+jterms}` (line 2416) writes `√((s^2 - 1 + z^2) / (4 z (z^2 - 1)^2))` whose
  square is `-scalarV0 s z` rather than `+scalarV0 s z` (`wkbSneg1Branch_sq`).
- `\label{firstS+jterms}` (line 2418) has the opposite sign on the numerator of `S^+_1` relative to
  `wkbPoly 1` (`wkbPlus_two_eq`), whereas `S^+_2` (lines 2419–2420) matches `wkbPoly 2` verbatim.
- Appendix D.3 (line 2461) omits the overall factor `A^{3/2} = (1 - s^2)^{3/4}` in `α_m` that is
  present in `\label{largeqexpansionofalpha}` (line 898; verified in
  `wkbPoly_odd_order_A_exponent_cpow`).
-/

namespace Papers.arxiv_2606_12529

open Complex Polynomial Filter Topology
open scoped Real

public section

/-! ### Part 1: Inductive degree, leading coefficient, and total-degree bounds for `wkbPoly` -/

/-- Exact rational leading coefficient of `wkbPoly i` as a polynomial in `x = z^2`. -/
noncomputable def wkbLeadCoeff : ℕ → ℚ
  | 0 => 0
  | 1 => -1 / 16
  | i + 2 => -(((i + 2 : ℕ) : ℚ) / 2) * wkbLeadCoeff (i + 1) -
      ∑ j ∈ Finset.Ico 1 (i + 1),
        (if j < i + 2 then wkbLeadCoeff j else 0) *
          (if i + 1 - j < i + 2 then wkbLeadCoeff (i + 1 - j) else 0)

@[simp]
theorem wkbLeadCoeff_zero : wkbLeadCoeff 0 = 0 := by rw [wkbLeadCoeff]

@[simp]
theorem wkbLeadCoeff_one : wkbLeadCoeff 1 = -1 / 16 := by rw [wkbLeadCoeff]

theorem wkbLeadCoeff_succ_succ (i : ℕ) :
    wkbLeadCoeff (i + 2) = -(((i + 2 : ℕ) : ℚ) / 2) * wkbLeadCoeff (i + 1) -
      ∑ j ∈ Finset.Ico 1 (i + 1), wkbLeadCoeff j * wkbLeadCoeff (i + 1 - j) := by
  rw [wkbLeadCoeff]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_Ico] at hj
  simp [show j < i + 2 by omega, show i + 1 - j < i + 2 by omega]

/-- Alternating sign positivity: `(-1)^i * wkbLeadCoeff i > 0` for all `i ≥ 1`. -/
theorem neg_one_pow_mul_wkbLeadCoeff_pos (i : ℕ) (hi : 1 ≤ i) :
    0 < (-1 : ℚ) ^ i * wkbLeadCoeff i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases i with _ | _ | i
    · omega
    · norm_num
    · have ih1 := ih (i + 1) (Nat.lt_succ_self _) (by omega)
      have hterm1 :
          0 < (-1 : ℚ) ^ (i + 2) * (-(((i + 2 : ℕ) : ℚ) / 2) * wkbLeadCoeff (i + 1)) := by
        have hpow : (-1 : ℚ) ^ (i + 2) * -wkbLeadCoeff (i + 1) =
            (-1 : ℚ) ^ (i + 1) * wkbLeadCoeff (i + 1) := by rw [pow_succ]; ring
        have heq : (-1 : ℚ) ^ (i + 2) * (-(((i + 2 : ℕ) : ℚ) / 2) * wkbLeadCoeff (i + 1)) =
            (((i + 2 : ℕ) : ℚ) / 2) * ((-1 : ℚ) ^ (i + 1) * wkbLeadCoeff (i + 1)) := by
          linear_combination (((i + 2 : ℕ) : ℚ) / 2) * hpow
        rw [heq]
        exact mul_pos (by positivity) ih1
      have hsum : 0 ≤ -((-1 : ℚ) ^ (i + 2) *
          ∑ j ∈ Finset.Ico 1 (i + 1), wkbLeadCoeff j * wkbLeadCoeff (i + 1 - j)) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_nonneg fun j hj ↦ ?_
        rw [Finset.mem_Ico] at hj
        have h1 := ih j (by omega) hj.1
        have h2 := ih (i + 1 - j) (by omega) (by omega)
        have hexp : -((-1 : ℚ) ^ (i + 2)) = (-1 : ℚ) ^ j * (-1 : ℚ) ^ (i + 1 - j) := by
          rw [← pow_add, show j + (i + 1 - j) = i + 1 by omega, pow_succ]; ring
        have heq : -((-1 : ℚ) ^ (i + 2) * (wkbLeadCoeff j * wkbLeadCoeff (i + 1 - j))) =
            ((-1 : ℚ) ^ j * wkbLeadCoeff j) *
              ((-1 : ℚ) ^ (i + 1 - j) * wkbLeadCoeff (i + 1 - j)) := by
          linear_combination wkbLeadCoeff j * wkbLeadCoeff (i + 1 - j) * hexp
        rw [heq]
        exact le_of_lt (mul_pos h1 h2)
      rw [wkbLeadCoeff_succ_succ, mul_sub]
      linarith

theorem wkbLeadCoeff_ne_zero (i : ℕ) (hi : 1 ≤ i) : wkbLeadCoeff i ≠ 0 := by
  intro h
  have hpos := neg_one_pow_mul_wkbLeadCoeff_pos i hi
  rw [h, mul_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Total-degree interval `[lo, hi]` for all nonzero monomials `x^r (A^2)^b` of `P`. -/
def HasTotalDegBounds (lo hi : ℕ) (P : Polynomial (Polynomial ℚ)) : Prop :=
  ∀ r b : ℕ, (P.coeff r).coeff b ≠ 0 → lo ≤ r + b ∧ r + b ≤ hi

theorem hasTotalDegBounds_def :
    HasTotalDegBounds = fun lo hi P ↦
      ∀ r b : ℕ, (P.coeff r).coeff b ≠ 0 → lo ≤ r + b ∧ r + b ≤ hi := by rfl

@[simp]
theorem hasTotalDegBounds_iff (lo hi : ℕ) (P : Polynomial (Polynomial ℚ)) :
    HasTotalDegBounds lo hi P ↔
      ∀ r b : ℕ, (P.coeff r).coeff b ≠ 0 → lo ≤ r + b ∧ r + b ≤ hi := by rfl

private lemma hasTotalDegBounds_mono {lo lo' hi hi' : ℕ} {P : Polynomial (Polynomial ℚ)}
    (hP : HasTotalDegBounds lo hi P) (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    HasTotalDegBounds lo' hi' P := fun r b h ↦ by
  obtain ⟨h1, h2⟩ := hP r b h; exact ⟨le_trans hlo h1, le_trans h2 hhi⟩

private lemma hasTotalDegBounds_add {lo hi : ℕ} {P Q : Polynomial (Polynomial ℚ)}
    (hP : HasTotalDegBounds lo hi P) (hQ : HasTotalDegBounds lo hi Q) :
    HasTotalDegBounds lo hi (P + Q) := fun r b h ↦ by
  rw [Polynomial.coeff_add, Polynomial.coeff_add] at h
  by_cases h1 : (P.coeff r).coeff b = 0
  · rw [h1, zero_add] at h; exact hQ r b h
  · exact hP r b h1

private lemma hasTotalDegBounds_neg {lo hi : ℕ} {P : Polynomial (Polynomial ℚ)}
    (hP : HasTotalDegBounds lo hi P) : HasTotalDegBounds lo hi (-P) := fun r b h ↦ by
  rw [Polynomial.coeff_neg, Polynomial.coeff_neg, neg_ne_zero] at h; exact hP r b h

private lemma hasTotalDegBounds_sub {lo hi : ℕ} {P Q : Polynomial (Polynomial ℚ)}
    (hP : HasTotalDegBounds lo hi P) (hQ : HasTotalDegBounds lo hi Q) :
    HasTotalDegBounds lo hi (P - Q) := by
  rw [sub_eq_add_neg]; exact hasTotalDegBounds_add hP (hasTotalDegBounds_neg hQ)

private lemma hasTotalDegBounds_sum {ι : Type*} (s : Finset ι) (lo hi : ℕ)
    (f : ι → Polynomial (Polynomial ℚ)) (hf : ∀ j ∈ s, HasTotalDegBounds lo hi (f j)) :
    HasTotalDegBounds lo hi (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction with
  | empty => intro r b h; simp at h
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hasTotalDegBounds_add (hf a (Finset.mem_insert_self a s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma hasTotalDegBounds_C_C (q : ℚ) :
    HasTotalDegBounds 0 0 (Polynomial.C (Polynomial.C q)) := fun r b h ↦ by
  rw [Polynomial.coeff_C] at h
  split_ifs at h with hr
  · subst hr; rw [Polynomial.coeff_C] at h
    split_ifs at h with hb; · subst hb; omega
    · exact absurd rfl h
  · exact absurd rfl h

private lemma hasTotalDegBounds_one :
    HasTotalDegBounds 0 0 (1 : Polynomial (Polynomial ℚ)) := by
  simpa using hasTotalDegBounds_C_C 1

private lemma hasTotalDegBounds_X :
    HasTotalDegBounds 1 1 (Polynomial.X : Polynomial (Polynomial ℚ)) := fun r b h ↦ by
  rw [Polynomial.coeff_X] at h
  split_ifs at h with hr
  · subst hr; rw [Polynomial.coeff_one] at h
    split_ifs at h with hb; · subst hb; omega
    · exact absurd rfl h
  · exact absurd rfl h

private lemma hasTotalDegBounds_C_polyA2 :
    HasTotalDegBounds 1 1 (Polynomial.C polyA2) := fun r b h ↦ by
  rw [Polynomial.coeff_C] at h
  split_ifs at h with hr
  · subst hr; rw [polyA2_def, Polynomial.coeff_X] at h
    split_ifs at h with hb; · subst hb; omega
    · exact absurd rfl h
  · exact absurd rfl h

private lemma hasTotalDegBounds_mul {lo₁ hi₁ lo₂ hi₂ : ℕ} {P Q : Polynomial (Polynomial ℚ)}
    (hP : HasTotalDegBounds lo₁ hi₁ P) (hQ : HasTotalDegBounds lo₂ hi₂ Q) :
    HasTotalDegBounds (lo₁ + lo₂) (hi₁ + hi₂) (P * Q) := fun r b h ↦ by
  rw [Polynomial.coeff_mul, ← Polynomial.lcoeff_apply, map_sum] at h
  simp only [Polynomial.lcoeff_apply] at h
  obtain ⟨⟨r₁, r₂⟩, hr, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Finset.mem_antidiagonal] at hr
  rw [Polynomial.coeff_mul] at hterm
  obtain ⟨⟨b₁, b₂⟩, hb, hprod⟩ := Finset.exists_ne_zero_of_sum_ne_zero hterm
  rw [Finset.mem_antidiagonal] at hb
  obtain ⟨hP1, hP2⟩ := hP r₁ b₁ (left_ne_zero_of_mul hprod)
  obtain ⟨hQ1, hQ2⟩ := hQ r₂ b₂ (right_ne_zero_of_mul hprod)
  omega

private lemma hasTotalDegBounds_X_mul_derivative {lo hi : ℕ} {P : Polynomial (Polynomial ℚ)}
    (hP : HasTotalDegBounds lo hi P) :
    HasTotalDegBounds lo hi (Polynomial.X * Polynomial.derivative P) := fun r b h ↦ by
  rcases r with _ | r
  · simp at h
  · rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative,
      ← Polynomial.C_eq_natCast, ← Polynomial.C_1, ← Polynomial.C_add, Polynomial.coeff_mul_C] at h
    exact hP (r + 1) b (left_ne_zero_of_mul h)

private lemma coeff_wkbPolyBase_three :
    wkbPolyBase.coeff 3 = Polynomial.C (wkbLeadCoeff 1) := by
  rw [wkbPolyBase_def, wkbLeadCoeff_one, Polynomial.coeff_C_mul]
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
  norm_num

private lemma coeff_wkbPolyBase_gt_three {n : ℕ} (hn : 3 < n) : wkbPolyBase.coeff n = 0 := by
  rw [wkbPolyBase_def, Polynomial.coeff_C_mul]
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
    show n ≠ 3 by omega, show n ≠ 2 by omega, show n ≠ 1 by omega, show n ≠ 0 by omega,
    ↓reduceIte, add_zero, mul_zero]

private lemma hasTotalDegBounds_wkbPolyBase : HasTotalDegBounds 2 3 wkbPolyBase := by
  rw [wkbPolyBase_def]
  have hx2 : HasTotalDegBounds 2 2 (Polynomial.X ^ 2 : Polynomial (Polynomial ℚ)) := by
    simpa [sq] using hasTotalDegBounds_mul hasTotalDegBounds_X hasTotalDegBounds_X
  have hx3 : HasTotalDegBounds 3 3 (Polynomial.X ^ 3 : Polynomial (Polynomial ℚ)) := by
    simpa [pow_succ] using hasTotalDegBounds_mul hx2 hasTotalDegBounds_X
  have ha2 : HasTotalDegBounds 2 2 (Polynomial.C polyA2 ^ 2) := by
    simpa [sq] using hasTotalDegBounds_mul hasTotalDegBounds_C_polyA2 hasTotalDegBounds_C_polyA2
  have h2 : HasTotalDegBounds 2 3
      (Polynomial.C (Polynomial.C 7 + Polynomial.C 10 * polyA2) * Polynomial.X ^ 2) := by
    rw [Polynomial.C_add, Polynomial.C_mul]
    have hc : HasTotalDegBounds 0 1
        (Polynomial.C (Polynomial.C 7) + Polynomial.C (Polynomial.C 10) * Polynomial.C polyA2) :=
      hasTotalDegBounds_add
        (hasTotalDegBounds_mono (hasTotalDegBounds_C_C 7) (by omega) (by omega))
        (hasTotalDegBounds_mono
          (hasTotalDegBounds_mul (hasTotalDegBounds_C_C 10) hasTotalDegBounds_C_polyA2)
          (by omega) (by omega))
    exact hasTotalDegBounds_mono (hasTotalDegBounds_mul hc hx2) (by omega) (by omega)
  have h1 : HasTotalDegBounds 2 3
      (Polynomial.C (Polynomial.C 9 * polyA2 ^ 2 - Polynomial.C 42 * polyA2) * Polynomial.X) := by
    rw [Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_mul, Polynomial.C_pow]
    have hc : HasTotalDegBounds 1 2
        (Polynomial.C (Polynomial.C 9) * Polynomial.C polyA2 ^ 2 -
          Polynomial.C (Polynomial.C 42) * Polynomial.C polyA2) :=
      hasTotalDegBounds_sub
        (hasTotalDegBounds_mono (hasTotalDegBounds_mul (hasTotalDegBounds_C_C 9) ha2)
          (by omega) (by omega))
        (hasTotalDegBounds_mono
          (hasTotalDegBounds_mul (hasTotalDegBounds_C_C 42) hasTotalDegBounds_C_polyA2)
          (by omega) (by omega))
    exact hasTotalDegBounds_mono (hasTotalDegBounds_mul hc hasTotalDegBounds_X)
      (by omega) (by omega)
  have h0 : HasTotalDegBounds 2 3 (Polynomial.C (Polynomial.C 15 * polyA2 ^ 2)) := by
    rw [Polynomial.C_mul, Polynomial.C_pow]
    exact hasTotalDegBounds_mono (hasTotalDegBounds_mul (hasTotalDegBounds_C_C 15) ha2)
      (by omega) (by omega)
  have hsum : HasTotalDegBounds 2 3
      (Polynomial.X ^ 3 +
        Polynomial.C (Polynomial.C 7 + Polynomial.C 10 * polyA2) * Polynomial.X ^ 2 +
        Polynomial.C (Polynomial.C 9 * polyA2 ^ 2 - Polynomial.C 42 * polyA2) * Polynomial.X +
        Polynomial.C (Polynomial.C 15 * polyA2 ^ 2)) :=
    hasTotalDegBounds_add
      (hasTotalDegBounds_add (hasTotalDegBounds_add
        (hasTotalDegBounds_mono hx3 (by omega) (by omega)) h2) h1) h0
  exact hasTotalDegBounds_mono (hasTotalDegBounds_mul (hasTotalDegBounds_C_C (-1 / 16)) hsum)
    (by omega) (by omega)

private lemma wkbPolyStep_natDegree_coeff {i : ℕ} (hi : 1 ≤ i)
    (hdeg : ∀ j, 1 ≤ j → j ≤ i → (wkbPoly j).natDegree = 2 * j + 1)
    (hlead : ∀ j, 1 ≤ j → j ≤ i → (wkbPoly j).leadingCoeff = Polynomial.C (wkbLeadCoeff j)) :
    (wkbPolyStep i wkbPoly).natDegree = 2 * i + 3 ∧
      (wkbPolyStep i wkbPoly).leadingCoeff =
        Polynomial.C (-(((i + 1 : ℕ) : ℚ) / 2) * wkbLeadCoeff i -
          ∑ j ∈ Finset.Ico 1 i, wkbLeadCoeff j * wkbLeadCoeff (i - j)) := by
  set d := 2 * i + 1
  have hdi : (wkbPoly i).natDegree = d := hdeg i hi le_rfl
  have hli : (wkbPoly i).coeff d = Polynomial.C (wkbLeadCoeff i) := by
    simpa [Polynomial.leadingCoeff, hdi] using hlead i hi le_rfl
  let T₁ := Polynomial.C (Polynomial.C 2) * Polynomial.X * (Polynomial.X - Polynomial.C polyA2) *
    Polynomial.derivative (wkbPoly i)
  let T₂ := (Polynomial.C (Polynomial.C (3 + 7 * (i : ℚ) / 2)) * Polynomial.X -
    Polynomial.C (Polynomial.C (1 + (i : ℚ) / 2)) * Polynomial.C polyA2) * wkbPoly i
  let T₃ := ∑ j ∈ Finset.Ico 1 i, wkbPoly j * wkbPoly (i - j)
  let T₄ := Polynomial.C (Polynomial.C (1 / 2 : ℚ)) *
    (Polynomial.C (Polynomial.C 3) * Polynomial.X ^ 2 +
      (1 - Polynomial.C (Polynomial.C 5) * Polynomial.C polyA2) * Polynomial.X +
      Polynomial.C polyA2) * wkbPoly i
  let B := T₁ - T₂ + T₃
  have hT₁_deg : T₁.natDegree ≤ d + 1 := by
    have hdp := (Polynomial.natDegree_derivative_le (wkbPoly i)).trans (by rw [hdi])
    have hx : (Polynomial.C (Polynomial.C 2) * Polynomial.X *
        (Polynomial.X - Polynomial.C polyA2)).natDegree ≤ 2 := by
      have h1 : (Polynomial.C (Polynomial.C (2 : ℚ)) * Polynomial.X).natDegree ≤ 1 :=
        Polynomial.natDegree_mul_le.trans (by simp)
      have h2 : (Polynomial.X - Polynomial.C polyA2).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans (by simp)
      exact Polynomial.natDegree_mul_le.trans (by omega)
    exact Polynomial.natDegree_mul_le.trans (by omega)
  have hT₂_deg : T₂.natDegree ≤ d + 1 := by
    have hlin : (Polynomial.C (Polynomial.C (3 + 7 * (i : ℚ) / 2)) * Polynomial.X -
        Polynomial.C (Polynomial.C (1 + (i : ℚ) / 2)) * Polynomial.C polyA2).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le
        (Polynomial.natDegree_mul_le.trans (by simp)) ?_)
      rw [← Polynomial.C_mul, Polynomial.natDegree_C]; omega
    exact Polynomial.natDegree_mul_le.trans (by rw [hdi]; omega)
  have hT₃_deg : T₃.natDegree ≤ d + 1 := by
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j hj ↦ ?_)
    rw [Finset.mem_Ico] at hj
    have h1 := hdeg j hj.1 (by omega)
    have h2 := hdeg (i - j) (by omega) (by omega)
    exact Polynomial.natDegree_mul_le.trans (by rw [h1, h2]; dsimp [d]; omega)
  have hB_deg : B.natDegree ≤ d + 1 :=
    (Polynomial.natDegree_add_le _ _).trans
      (max_le ((Polynomial.natDegree_sub_le _ _).trans (max_le hT₁_deg hT₂_deg)) hT₃_deg)
  have hT₁_coeff : T₁.coeff (d + 1) = Polynomial.C (2 * (d : ℚ) * wkbLeadCoeff i) := by
    have hrew : T₁ = Polynomial.C (Polynomial.C 2) *
        (Polynomial.X ^ 2 * Polynomial.derivative (wkbPoly i) -
          Polynomial.C polyA2 * (Polynomial.X * Polynomial.derivative (wkbPoly i))) := by
      dsimp [T₁]; ring
    rw [hrew, Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, Polynomial.coeff_derivative,
      show 2 * i + 1 = d by rfl, hli, Polynomial.coeff_derivative,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdi]; omega : (wkbPoly i).natDegree < d + 1),
      zero_mul, mul_zero, sub_zero, ← Polynomial.C_eq_natCast, ← Polynomial.C_1, ← Polynomial.C_add,
      ← Polynomial.C_mul, ← Polynomial.C_mul]
    congr 1; push_cast [d]; ring
  have hT₂_coeff : T₂.coeff (d + 1) = Polynomial.C ((3 + 7 * (i : ℚ) / 2) * wkbLeadCoeff i) := by
    have hrew : T₂ = Polynomial.C (Polynomial.C (3 + 7 * (i : ℚ) / 2)) *
        (Polynomial.X * wkbPoly i) -
        Polynomial.C (Polynomial.C (1 + (i : ℚ) / 2) * polyA2) * wkbPoly i := by
      dsimp [T₂]; rw [sub_mul, Polynomial.C_mul]; ring
    rw [hrew, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, hli,
      Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdi]; omega),
      mul_zero, sub_zero, ← Polynomial.C_mul]
  have hT₃_coeff : T₃.coeff (d + 1) =
      Polynomial.C (∑ j ∈ Finset.Ico 1 i, wkbLeadCoeff j * wkbLeadCoeff (i - j)) := by
    dsimp [T₃]
    rw [← Polynomial.lcoeff_apply, map_sum, map_sum]
    simp only [Polynomial.lcoeff_apply]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Ico] at hj
    have hj0 : wkbPoly j ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp (by
      rw [hlead j hj.1 (by omega), ne_eq, Polynomial.C_eq_zero]
      exact wkbLeadCoeff_ne_zero j hj.1)
    have hij0 : wkbPoly (i - j) ≠ 0 := Polynomial.leadingCoeff_ne_zero.mp (by
      rw [hlead (i - j) (by omega) (by omega), ne_eq, Polynomial.C_eq_zero]
      exact wkbLeadCoeff_ne_zero (i - j) (by omega))
    have hsum : d + 1 = (wkbPoly j * wkbPoly (i - j)).natDegree := by
      rw [Polynomial.natDegree_mul hj0 hij0, hdeg j hj.1 (by omega),
        hdeg (i - j) (by omega) (by omega)]
      dsimp [d]; omega
    rw [hsum, ← Polynomial.leadingCoeff, Polynomial.leadingCoeff_mul,
      hlead j hj.1 (by omega), hlead (i - j) (by omega) (by omega), Polynomial.C_mul]
  have hB_coeff : B.coeff (d + 1) =
      Polynomial.C ((2 * (d : ℚ) - (3 + 7 * (i : ℚ) / 2)) * wkbLeadCoeff i +
        ∑ j ∈ Finset.Ico 1 i, wkbLeadCoeff j * wkbLeadCoeff (i - j)) := by
    change (T₁ - T₂ + T₃).coeff (d + 1) = _
    rw [Polynomial.coeff_add, Polynomial.coeff_sub, hT₁_coeff, hT₂_coeff, hT₃_coeff,
      ← Polynomial.C_sub, ← Polynomial.C_add]
    congr 1; ring
  have hT₄_deg : T₄.natDegree ≤ d + 2 := by
    have hq : (Polynomial.C (Polynomial.C (1 / 2 : ℚ)) *
        (Polynomial.C (Polynomial.C 3) * Polynomial.X ^ 2 +
          (1 - Polynomial.C (Polynomial.C 5) * Polynomial.C polyA2) * Polynomial.X +
          Polynomial.C polyA2)).natDegree ≤ 2 := by
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.natDegree_C, zero_add]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
      refine (Polynomial.natDegree_add_le _ _).trans (max_le
        (Polynomial.natDegree_mul_le.trans (by simp)) ?_)
      rw [← Polynomial.C_1, ← Polynomial.C_mul, ← Polynomial.C_sub]
      exact Polynomial.natDegree_mul_le.trans
        (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X]; omega)
    exact Polynomial.natDegree_mul_le.trans (by rw [hdi]; omega)
  have hT₄_coeff : T₄.coeff (d + 2) = Polynomial.C ((3 / 2 : ℚ) * wkbLeadCoeff i) := by
    have hrew : T₄ = Polynomial.C (Polynomial.C (1 / 2 : ℚ)) *
        (Polynomial.C (Polynomial.C 3) * (Polynomial.X ^ 2 * wkbPoly i) +
          Polynomial.C (1 - Polynomial.C 5 * polyA2) * (Polynomial.X * wkbPoly i) +
          Polynomial.C polyA2 * wkbPoly i) := by
      dsimp [T₄]; rw [← Polynomial.C_1, ← Polynomial.C_mul, ← Polynomial.C_sub]; ring
    rw [hrew, Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_add,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul, hli,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdi]; omega),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdi]; omega),
      mul_zero, mul_zero, add_zero, add_zero, ← Polynomial.C_mul, ← Polynomial.C_mul]
    congr 1; ring
  have hStep_eq : wkbPolyStep i wkbPoly = -(Polynomial.X - 1) * B - T₄ := by rw [wkbPolyStep_def]
  have hStep_deg_le : (wkbPolyStep i wkbPoly).natDegree ≤ d + 2 := by
    rw [hStep_eq]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ hT₄_deg)
    have hx1 : (-(Polynomial.X - 1 : Polynomial (Polynomial ℚ))).natDegree ≤ 1 := by
      rw [neg_sub]; exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
    exact Polynomial.natDegree_mul_le.trans (by omega)
  have hStep_coeff : (wkbPolyStep i wkbPoly).coeff (d + 2) =
      Polynomial.C (-(((i + 1 : ℕ) : ℚ) / 2) * wkbLeadCoeff i -
        ∑ j ∈ Finset.Ico 1 i, wkbLeadCoeff j * wkbLeadCoeff (i - j)) := by
    rw [hStep_eq, Polynomial.coeff_sub, hT₄_coeff,
      show -(Polynomial.X - 1 : Polynomial (Polynomial ℚ)) * B = B - Polynomial.X * B by ring,
      Polynomial.coeff_sub, Polynomial.coeff_X_mul,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : B.natDegree < d + 2),
      zero_sub, hB_coeff, ← Polynomial.C_neg, ← Polynomial.C_sub]
    congr 1; push_cast [d]; ring
  have hne : (wkbPolyStep i wkbPoly).coeff (d + 2) ≠ 0 := by
    rw [hStep_coeff, ne_eq, Polynomial.C_eq_zero]
    rcases i with _ | i'
    · omega
    · rw [show i' + 1 + 1 = i' + 2 by rfl, ← wkbLeadCoeff_succ_succ i']
      exact wkbLeadCoeff_ne_zero (i' + 2) (by omega)
  have hnat : (wkbPolyStep i wkbPoly).natDegree = 2 * i + 3 := by
    have := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hStep_deg_le hne; omega
  exact ⟨hnat, by rw [Polynomial.leadingCoeff, hnat, show 2 * i + 3 = d + 2 by omega, hStep_coeff]⟩

private lemma wkbPolyStep_totalDegBounds {i : ℕ} (hi : 1 ≤ i)
    (hb : ∀ j, 1 ≤ j → j ≤ i → HasTotalDegBounds (j + 1) (2 * j + 1) (wkbPoly j)) :
    HasTotalDegBounds (i + 2) (2 * i + 3) (wkbPolyStep i wkbPoly) := by
  rw [wkbPolyStep_def]
  have hPi := hb i hi le_rfl
  have hT1 : HasTotalDegBounds (i + 2) (2 * i + 2)
      (Polynomial.C (Polynomial.C 2) * Polynomial.X * (Polynomial.X - Polynomial.C polyA2)
        * Polynomial.derivative (wkbPoly i)) := by
    rw [show Polynomial.C (Polynomial.C 2) * Polynomial.X * (Polynomial.X - Polynomial.C polyA2) *
        Polynomial.derivative (wkbPoly i) =
      (Polynomial.C (Polynomial.C 2) * (Polynomial.X - Polynomial.C polyA2)) *
        (Polynomial.X * Polynomial.derivative (wkbPoly i)) by ring]
    have hfac : HasTotalDegBounds 1 1
        (Polynomial.C (Polynomial.C 2) * (Polynomial.X - Polynomial.C polyA2)) :=
      hasTotalDegBounds_mul (hasTotalDegBounds_C_C 2)
        (hasTotalDegBounds_sub hasTotalDegBounds_X hasTotalDegBounds_C_polyA2)
    exact hasTotalDegBounds_mono
      (hasTotalDegBounds_mul hfac (hasTotalDegBounds_X_mul_derivative hPi))
      (by omega) (by omega)
  have hT2 : HasTotalDegBounds (i + 2) (2 * i + 2)
      ((Polynomial.C (Polynomial.C (3 + 7 * (i : ℚ) / 2)) * Polynomial.X
          - Polynomial.C (Polynomial.C (1 + (i : ℚ) / 2)) * Polynomial.C polyA2) * wkbPoly i) := by
    have hfac : HasTotalDegBounds 1 1
        (Polynomial.C (Polynomial.C (3 + 7 * (i : ℚ) / 2)) * Polynomial.X
          - Polynomial.C (Polynomial.C (1 + (i : ℚ) / 2)) * Polynomial.C polyA2) :=
      hasTotalDegBounds_sub
        (hasTotalDegBounds_mul (hasTotalDegBounds_C_C _) hasTotalDegBounds_X)
        (hasTotalDegBounds_mul (hasTotalDegBounds_C_C _) hasTotalDegBounds_C_polyA2)
    exact hasTotalDegBounds_mono (hasTotalDegBounds_mul hfac hPi) (by omega) (by omega)
  have hT3 : HasTotalDegBounds (i + 2) (2 * i + 2)
      (∑ j ∈ Finset.Ico 1 i, wkbPoly j * wkbPoly (i - j)) :=
    hasTotalDegBounds_sum _ _ _ _ fun j hj ↦ by
      rw [Finset.mem_Ico] at hj
      exact hasTotalDegBounds_mono
        (hasTotalDegBounds_mul (hb j hj.1 (by omega)) (hb (i - j) (by omega) (by omega)))
        (by omega) (by omega)
  have hx1 : HasTotalDegBounds 0 1 (-(Polynomial.X - 1 : Polynomial (Polynomial ℚ))) :=
    hasTotalDegBounds_neg (hasTotalDegBounds_sub
      (hasTotalDegBounds_mono hasTotalDegBounds_X (by omega) (by omega))
      (hasTotalDegBounds_mono hasTotalDegBounds_one (by omega) (by omega)))
  have hfront : HasTotalDegBounds (i + 2) (2 * i + 3)
      (-(Polynomial.X - 1) *
        (Polynomial.C (Polynomial.C 2) * Polynomial.X * (Polynomial.X - Polynomial.C polyA2)
            * Polynomial.derivative (wkbPoly i)
          - (Polynomial.C (Polynomial.C (3 + 7 * (i : ℚ) / 2)) * Polynomial.X
              - Polynomial.C (Polynomial.C (1 + (i : ℚ) / 2)) * Polynomial.C polyA2) * wkbPoly i
          + ∑ j ∈ Finset.Ico 1 i, wkbPoly j * wkbPoly (i - j))) :=
    hasTotalDegBounds_mono
      (hasTotalDegBounds_mul hx1 (hasTotalDegBounds_add (hasTotalDegBounds_sub hT1 hT2) hT3))
      (by omega) (by omega)
  have hx2 : HasTotalDegBounds 2 2 (Polynomial.X ^ 2 : Polynomial (Polynomial ℚ)) := by
    simpa [sq] using hasTotalDegBounds_mul hasTotalDegBounds_X hasTotalDegBounds_X
  have hq : HasTotalDegBounds 1 2
      (Polynomial.C (Polynomial.C (1 / 2 : ℚ)) *
        (Polynomial.C (Polynomial.C 3) * Polynomial.X ^ 2
          + (1 - Polynomial.C (Polynomial.C 5) * Polynomial.C polyA2) * Polynomial.X
          + Polynomial.C polyA2)) := by
    have hc1 : HasTotalDegBounds 1 2 (Polynomial.C (Polynomial.C 3) * Polynomial.X ^ 2) :=
      hasTotalDegBounds_mono (hasTotalDegBounds_mul (hasTotalDegBounds_C_C 3) hx2)
        (by omega) (by omega)
    have hc2lin : HasTotalDegBounds 0 1 (1 - Polynomial.C (Polynomial.C 5) * Polynomial.C polyA2) :=
      hasTotalDegBounds_sub
        (hasTotalDegBounds_mono hasTotalDegBounds_one (by omega) (by omega))
        (hasTotalDegBounds_mono
          (hasTotalDegBounds_mul (hasTotalDegBounds_C_C 5) hasTotalDegBounds_C_polyA2)
          (by omega) (by omega))
    have hc2 : HasTotalDegBounds 1 2
        ((1 - Polynomial.C (Polynomial.C 5) * Polynomial.C polyA2) * Polynomial.X) :=
      hasTotalDegBounds_mul hc2lin hasTotalDegBounds_X
    have hc3 : HasTotalDegBounds 1 2 (Polynomial.C polyA2) :=
      hasTotalDegBounds_mono hasTotalDegBounds_C_polyA2 (by omega) (by omega)
    exact hasTotalDegBounds_mul (hasTotalDegBounds_C_C (1 / 2))
      (hasTotalDegBounds_add (hasTotalDegBounds_add hc1 hc2) hc3)
  have hback : HasTotalDegBounds (i + 2) (2 * i + 3)
      (Polynomial.C (Polynomial.C (1 / 2 : ℚ)) *
        (Polynomial.C (Polynomial.C 3) * Polynomial.X ^ 2
          + (1 - Polynomial.C (Polynomial.C 5) * Polynomial.C polyA2) * Polynomial.X
          + Polynomial.C polyA2) * wkbPoly i) :=
    hasTotalDegBounds_mono (hasTotalDegBounds_mul hq hPi) (by omega) (by omega)
  exact hasTotalDegBounds_sub hfront hback

/-- Complete inductive invariant theorem for `wkbPoly i` (`i ≥ 1`): exact degree `2i + 1`,
leading coefficient `wkbLeadCoeff i`, and total-degree bounds `i + 1 ≤ r + b ≤ 2i + 1`. -/
theorem wkbPoly_invariants (i : ℕ) (hi : 1 ≤ i) :
    (wkbPoly i).natDegree = 2 * i + 1 ∧
      (wkbPoly i).leadingCoeff = Polynomial.C (wkbLeadCoeff i) ∧
      HasTotalDegBounds (i + 1) (2 * i + 1) (wkbPoly i) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rcases i with _ | _ | i
    · omega
    · have hdeg : wkbPolyBase.natDegree = 3 :=
        Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
          (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hlt ↦
            coeff_wkbPolyBase_gt_three hlt)
          (by rw [coeff_wkbPolyBase_three, ne_eq, Polynomial.C_eq_zero]; norm_num)
      have hlead : wkbPolyBase.leadingCoeff = Polynomial.C (wkbLeadCoeff 1) := by
        rw [Polynomial.leadingCoeff, hdeg, coeff_wkbPolyBase_three]
      rw [wkbPoly_one]
      exact ⟨hdeg, hlead, hasTotalDegBounds_wkbPolyBase⟩
    · rw [wkbPoly_succ_succ]
      obtain ⟨hdeg, hlead⟩ := wkbPolyStep_natDegree_coeff (i := i + 1) (by omega)
        (fun j hj1 hj2 ↦ (ih j (by omega) hj1).1)
        (fun j hj1 hj2 ↦ (ih j (by omega) hj1).2.1)
      have hbd := wkbPolyStep_totalDegBounds (i := i + 1) (by omega)
        (fun j hj1 hj2 ↦ (ih j (by omega) hj1).2.2)
      rw [← wkbLeadCoeff_succ_succ i] at hlead
      exact ⟨by omega, hlead, hasTotalDegBounds_mono hbd (by omega) (by omega)⟩

theorem wkbPoly_natDegree (i : ℕ) (hi : 1 ≤ i) : (wkbPoly i).natDegree = 2 * i + 1 :=
  (wkbPoly_invariants i hi).1

theorem wkbPoly_leadingCoeff (i : ℕ) (hi : 1 ≤ i) :
    (wkbPoly i).leadingCoeff = Polynomial.C (wkbLeadCoeff i) :=
  (wkbPoly_invariants i hi).2.1

theorem wkbPoly_totalDegBounds (i : ℕ) (hi : 1 ≤ i) :
    HasTotalDegBounds (i + 1) (2 * i + 1) (wkbPoly i) :=
  (wkbPoly_invariants i hi).2.2

/-- At odd WKB order `i = 2m - 1` (`m ≥ 1`), every nonzero monomial `x^r (A^2)^b` of
`wkbPoly (2m - 1)` satisfies `2m ≤ r + b ≤ 4m - 1`, so `k' := r + b - 2m ∈ [0, 2m - 1]`. -/
theorem wkbPoly_odd_order_totalDegBounds {m r b : ℕ} (hm : 1 ≤ m)
    (hcoeff : ((wkbPoly (2 * m - 1)).coeff r).coeff b ≠ 0) :
    2 * m ≤ r + b ∧ r + b ≤ 4 * m - 1 ∧ r + b - 2 * m ≤ 2 * m - 1 := by
  obtain ⟨h1, h2⟩ := wkbPoly_totalDegBounds (2 * m - 1) (by omega) r b hcoeff
  exact ⟨by omega, by omega, by omega⟩

/-- Exponent accounting under `z = A u` at `i = 2m - 1`: a monomial `z^{2r} (A^2)^b dz` divided by
`z^{1 + i/2} (z^2 - A^2)^{1 + 3i/2}` carries `A^{3/2 + 2 k' - 3m}` with `k' = r + b - 2m`,
rigorously confirming the `A^{3/2}` factor present in `\label{largeqexpansionofalpha}` (line 898)
and omitted in Appendix D.3 (line 2461). -/
theorem wkbPoly_odd_order_A_exponent_rat {m r b : ℕ} (hm : 1 ≤ m)
    (hlo : 2 * m ≤ r + b) :
    (2 * (r : ℚ) + 2 * (b : ℚ) + 1) - (1 + ((2 * m - 1 : ℕ) : ℚ) / 2) -
        (2 + 3 * ((2 * m - 1 : ℕ) : ℚ)) =
      3 / 2 + 2 * ((r + b - 2 * m : ℕ) : ℚ) - 3 * (m : ℚ) := by
  have hm1 : 1 ≤ 2 * m := by omega
  have hk : ((r + b - 2 * m : ℕ) : ℚ) = (r : ℚ) + (b : ℚ) - 2 * (m : ℚ) := by
    rw [Nat.cast_sub hlo, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  rw [Nat.cast_sub hm1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, hk]; ring

theorem wkbPoly_odd_order_A_exponent_cpow {A : ℂ} (hA : A ≠ 0) {m r b : ℕ} (hm : 1 ≤ m)
    (hlo : 2 * m ≤ r + b) :
    A ^ ((2 * (r : ℂ) + 2 * (b : ℂ) + 1) - (1 + ((2 * m - 1 : ℕ) : ℂ) / 2) -
        (2 + 3 * ((2 * m - 1 : ℕ) : ℂ))) =
      A ^ (3 / 2 : ℂ) * A ^ (2 * ((r + b - 2 * m : ℕ) : ℂ) - 3 * (m : ℂ)) := by
  have hm1 : 1 ≤ 2 * m := by omega
  have hk : ((r + b - 2 * m : ℕ) : ℂ) = (r : ℂ) + (b : ℂ) - 2 * (m : ℂ) := by
    rw [Nat.cast_sub hlo, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  rw [← cpow_add _ _ hA, Nat.cast_sub hm1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, hk]
  congr 1; ring

/-! ### Part 2: Slit branch domain & exact match of `wkbPoly i` with `wkbPlus` -/

/-- Open slit domain on which `z`, `z^2 - (1 - s^2)` avoid `(-∞, 0]` and `z^2 ≠ 1`. -/
def wkbBranchDomain (s : ℂ) : Set ℂ :=
  {z : ℂ | z ∈ slitPlane ∧ z ^ 2 - (1 - s ^ 2) ∈ slitPlane ∧ z ^ 2 ≠ 1}

theorem wkbBranchDomain_def :
    wkbBranchDomain = fun s ↦
      {z : ℂ | z ∈ slitPlane ∧ z ^ 2 - (1 - s ^ 2) ∈ slitPlane ∧ z ^ 2 ≠ 1} := by rfl

@[simp]
theorem mem_wkbBranchDomain_iff (s z : ℂ) :
    z ∈ wkbBranchDomain s ↔
      z ∈ slitPlane ∧ z ^ 2 - (1 - s ^ 2) ∈ slitPlane ∧ z ^ 2 ≠ 1 := by rfl

theorem isOpen_wkbBranchDomain (s : ℂ) : IsOpen (wkbBranchDomain s) := by
  rw [wkbBranchDomain_def]
  have hc1 : Continuous fun z : ℂ ↦ z ^ 2 - (1 - s ^ 2) := by fun_prop
  have hc2 : Continuous fun z : ℂ ↦ z ^ 2 := by fun_prop
  exact isOpen_slitPlane.inter
    ((isOpen_slitPlane.preimage hc1).inter (isOpen_ne.preimage hc2))

theorem nonempty_wkbBranchDomain (s : ℂ) : (wkbBranchDomain s).Nonempty := by
  let R : ℝ := max 2 (‖1 - s ^ 2‖ + 2)
  have hR2 : 2 ≤ R := le_max_left _ _
  have hRs : ‖1 - s ^ 2‖ + 2 ≤ R := le_max_right _ _
  refine ⟨(R : ℂ), ?_, ?_, ?_⟩
  · rw [mem_slitPlane_iff]; left; simp only [ofReal_re]; linarith
  · rw [mem_slitPlane_iff]; left
    have hre : (1 - s ^ 2).re ≤ ‖1 - s ^ 2‖ := Complex.re_le_norm _
    have hRsq : ‖1 - s ^ 2‖ < R ^ 2 := by nlinarith
    rw [sub_re, ← ofReal_pow, ofReal_re]; linarith
  · intro h
    have hnorm : ‖(R : ℂ) ^ 2‖ = 1 := by rw [h, norm_one]
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at hnorm
    nlinarith

/-- Consistent `(z^2 - 1)` square-root branch for Appendix D.3 (`\label{firstS+jterms}`, line 2416):
`S^+_{-1}(z) = (z^2 - (1 - s^2))^{1/2} / (2 z^{1/2} (z^2 - 1))`. -/
noncomputable def wkbSneg1Branch (s z : ℂ) : ℂ :=
  ((z ^ 2 - (1 - s ^ 2)) ^ (1 / 2 : ℂ)) / (2 * z ^ (1 / 2 : ℂ) * (z ^ 2 - 1))

theorem wkbSneg1Branch_def :
    wkbSneg1Branch = fun s z ↦
      ((z ^ 2 - (1 - s ^ 2)) ^ (1 / 2 : ℂ)) / (2 * z ^ (1 / 2 : ℂ) * (z ^ 2 - 1)) := by rfl

@[simp]
theorem wkbSneg1Branch_apply (s z : ℂ) :
    wkbSneg1Branch s z =
      ((z ^ 2 - (1 - s ^ 2)) ^ (1 / 2 : ℂ)) / (2 * z ^ (1 / 2 : ℂ) * (z ^ 2 - 1)) := by rfl

private lemma cpow_ne_zero' {w : ℂ} (hw : w ≠ 0) (c : ℂ) : w ^ c ≠ 0 :=
  cpow_ne_zero_iff.mpr (.inl hw)

private lemma cpow_half_sq {w : ℂ} (hw : w ≠ 0) : (w ^ (1 / 2 : ℂ)) ^ 2 = w := by
  rw [sq, ← cpow_add _ _ hw, add_halves, cpow_one]

private lemma wkbBranchDomain_props {s z : ℂ} (hz : z ∈ wkbBranchDomain s) :
    z ∈ slitPlane ∧ z ^ 2 - (1 - s ^ 2) ∈ slitPlane ∧ z ^ 2 ≠ 1 ∧
      z ≠ 0 ∧ z ^ 2 - (1 - s ^ 2) ≠ 0 ∧ z ^ 2 - 1 ≠ 0 ∧
      z ^ (1 / 2 : ℂ) ≠ 0 ∧ (z ^ 2 - (1 - s ^ 2)) ^ (1 / 2 : ℂ) ≠ 0 := by
  obtain ⟨hzs, hDs, hz1⟩ := hz
  have hz0 := slitPlane_ne_zero hzs
  have hD0 := slitPlane_ne_zero hDs
  exact ⟨hzs, hDs, hz1, hz0, hD0, sub_ne_zero.mpr hz1,
    cpow_ne_zero' hz0 (1 / 2), cpow_ne_zero' hD0 (1 / 2)⟩

/-- On `wkbBranchDomain s`, `(wkbSneg1Branch s z)^2 = -scalarV0 s z` (line 2416 uses
`s^2 - 1 + z^2 = -(1 - s^2 - z^2)`). -/
theorem wkbSneg1Branch_sq {s z : ℂ} (hz : z ∈ wkbBranchDomain s) :
    wkbSneg1Branch s z ^ 2 = -scalarV0 s z := by
  obtain ⟨_, _, _, hz0, hD0, _, _, _⟩ := wkbBranchDomain_props hz
  rw [wkbSneg1Branch_apply, div_pow, cpow_half_sq hD0, mul_pow, mul_pow,
    cpow_half_sq hz0, scalarV0_apply]
  have h1z : (z ^ 2 - 1) ^ 2 = (1 - z ^ 2) ^ 2 := by ring
  rw [h1z]; ring

/-- Multiplying `wkbSneg1Branch s z` by `I` yields a branch solving `(I * wkbSneg1Branch s z)^2 =
scalarV0 s z`. -/
theorem i_mul_wkbSneg1Branch_sq {s z : ℂ} (hz : z ∈ wkbBranchDomain s) :
    (I * wkbSneg1Branch s z) ^ 2 = scalarV0 s z := by
  rw [mul_pow, I_sq, wkbSneg1Branch_sq hz]; ring

private lemma hasDerivAt_cpow_const_slit {f : ℂ → ℂ} {f' w c : ℂ}
    (hf : HasDerivAt f f' w) (hfw : f w ∈ slitPlane) :
    HasDerivAt (fun z ↦ f z ^ c) (c * f w ^ (c - 1) * f') w := by
  simpa [mul_assoc] using hf.cpow_const (mem_slitPlane_iff.mp hfw)

private lemma hasDerivAt_wkbSneg1Branch {s z : ℂ} (hz : z ∈ wkbBranchDomain s) :
    HasDerivAt (wkbSneg1Branch s)
      ((z / (z ^ 2 - (1 - s ^ 2)) - 1 / (2 * z) - 2 * z / (z ^ 2 - 1)) *
        wkbSneg1Branch s z) z := by
  obtain ⟨hzs, hDs, _, hz0, hD0, hD1, hzr, hDr⟩ := wkbBranchDomain_props hz
  have hden0 : 2 * z ^ (1 / 2 : ℂ) * (z ^ 2 - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hzr) hD1
  have hD : HasDerivAt (fun w : ℂ ↦ w ^ 2 - (1 - s ^ 2)) (2 * z) z :=
    ((hasDerivAt_pow 2 z).sub (hasDerivAt_const z _)).congr_deriv (by norm_num)
  have hnum := hasDerivAt_cpow_const_slit (c := (1 / 2 : ℂ)) hD hDs
  have hrt := hasDerivAt_cpow_const_slit (c := (1 / 2 : ℂ)) (hasDerivAt_id' z) hzs
  have hzsq : HasDerivAt (fun w : ℂ ↦ w ^ 2 - 1) (2 * z) z :=
    ((hasDerivAt_pow 2 z).sub (hasDerivAt_const z 1)).congr_deriv (by norm_num)
  have hdiv := (hnum.div ((hrt.const_mul 2).mul hzsq) hden0).congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ (wkbSneg1Branch_apply s w).symm)
  refine hdiv.congr_deriv ?_
  have hDrel : (z ^ 2 - (1 - s ^ 2)) ^ ((1 / 2 : ℂ) - 1) =
      (z ^ 2 - (1 - s ^ 2)) ^ (1 / 2 : ℂ) / (z ^ 2 - (1 - s ^ 2)) := by
    rw [show (1 / 2 : ℂ) - 1 = 1 / 2 + (-1) by ring, cpow_add _ _ hD0, cpow_neg_one,
      ← div_eq_mul_inv]
  have hzrel : z ^ ((1 / 2 : ℂ) - 1) = z ^ (1 / 2 : ℂ) / z := by
    rw [show (1 / 2 : ℂ) - 1 = 1 / 2 + (-1) by ring, cpow_add _ _ hz0, cpow_neg_one,
      ← div_eq_mul_inv]
  rw [hDrel, hzrel, wkbSneg1Branch_apply]
  dsimp only [Pi.mul_apply]
  field_simp [hz0, hD0, hD1, hzr, hDr]; ring

/-- Explicit closed form of `S^+_0(z)` on `wkbBranchDomain s`, matching line 2417 verbatim. -/
theorem wkbPlus_one_eq_paper {s z : ℂ} (hz : z ∈ wkbBranchDomain s) :
    wkbPlus scalarV2 (wkbSneg1Branch s) 1 z =
      (s ^ 2 * (5 * z ^ 2 - 1) + 3 * z ^ 4 - 4 * z ^ 2 + 1) /
        (4 * z * (z ^ 2 - 1) * (s ^ 2 + z ^ 2 - 1)) := by
  have hdz := hasDerivAt_wkbSneg1Branch hz
  obtain ⟨_, _, _, hz0, hD0, hD1, hzr, hDr⟩ := wkbBranchDomain_props hz
  have hD0' : s ^ 2 + z ^ 2 - 1 ≠ 0 := fun h ↦ hD0 (by linear_combination h)
  have hS0 : wkbSneg1Branch s z ≠ 0 := by
    rw [wkbSneg1Branch_apply]
    exact div_ne_zero hDr (mul_ne_zero (mul_ne_zero two_ne_zero hzr) hD1)
  rw [wkbPlus_apply, wkbRiccatiSeq_one, hdz.deriv,
    show z ^ 2 - (1 - s ^ 2) = s ^ 2 + z ^ 2 - 1 by ring]
  field_simp [hS0, hz0, hD0', hD1]; ring

private lemma wkbPlus_one_eq_A2 {s z : ℂ} (hz : z ∈ wkbBranchDomain s) :
    wkbPlus scalarV2 (wkbSneg1Branch s) 1 z =
      (3 * z ^ 4 + (1 - 5 * (1 - s ^ 2)) * z ^ 2 + (1 - s ^ 2)) /
        (4 * z * (z ^ 2 - 1) * (z ^ 2 - (1 - s ^ 2))) := by
  rw [wkbPlus_one_eq_paper hz]; congr 1 <;> ring

private lemma evalBivarPoly_wkbPoly_one (A2 x : ℂ) :
    evalBivarPoly (wkbPoly 1) A2 x =
      (-1 / 16 : ℂ) * (x ^ 3 + (7 + 10 * A2) * x ^ 2 + (9 * A2 ^ 2 - 42 * A2) * x +
        15 * A2 ^ 2) := by
  rw [wkbPoly_one, wkbPolyBase_def]; simp

/-- Explicit closed form of `S^+_1(z)` on `wkbBranchDomain s`: equals `wkbPoly 1` over
`z^{3/2} (z^2 - (1 - s^2))^{5/2}`, exposing the minus sign error in line 2418. -/
theorem wkbPlus_two_eq {s z : ℂ} (hz : z ∈ wkbBranchDomain s) :
    wkbPlus scalarV2 (wkbSneg1Branch s) 2 z =
      evalBivarPoly (wkbPoly 1) (1 - s ^ 2) (z ^ 2) /
        (z ^ (3 / 2 : ℂ) * (z ^ 2 - (1 - s ^ 2)) ^ (5 / 2 : ℂ)) := by
  obtain ⟨_, _, _, hz0, hD0, hD1, hzr, hDr⟩ := wkbBranchDomain_props hz
  set A2 : ℂ := 1 - s ^ 2
  set D : ℂ := z ^ 2 - A2
  let rhs0 : ℂ → ℂ := fun w ↦
    (3 * w ^ 4 + (1 - 5 * A2) * w ^ 2 + A2) / (4 * w * (w ^ 2 - 1) * (w ^ 2 - A2))
  have hev : wkbRiccatiSeq scalarV2 (wkbSneg1Branch s) 1 =ᶠ[𝓝 z] rhs0 := by
    filter_upwards [(isOpen_wkbBranchDomain s).mem_nhds hz] with w hw
    rw [← wkbPlus_apply]; exact wkbPlus_one_eq_A2 hw
  have hd_num : HasDerivAt (fun w : ℂ ↦ 3 * w ^ 4 + (1 - 5 * A2) * w ^ 2 + A2)
      (12 * z ^ 3 + 2 * (1 - 5 * A2) * z) z :=
    ((((hasDerivAt_pow 4 z).const_mul 3).add
      ((hasDerivAt_pow 2 z).const_mul (1 - 5 * A2))).add
        (hasDerivAt_const z A2)).congr_deriv (by push_cast; ring)
  have hd_den : HasDerivAt (fun w : ℂ ↦ 4 * w * (w ^ 2 - 1) * (w ^ 2 - A2))
      ((4 * (z ^ 2 - 1) + 4 * z * (2 * z)) * D + 4 * z * (z ^ 2 - 1) * (2 * z)) z :=
    ((((hasDerivAt_id' z).const_mul 4).mul
      ((hasDerivAt_pow 2 z).sub (hasDerivAt_const z 1))).mul
      ((hasDerivAt_pow 2 z).sub (hasDerivAt_const z A2))).congr_deriv
        (by dsimp only [Pi.mul_apply, Pi.sub_apply, D]; push_cast; ring)
  have hden0 : 4 * z * (z ^ 2 - 1) * D ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hz0) hD1) hD0
  have hd_rhs0 : HasDerivAt rhs0
      (((12 * z ^ 3 + 2 * (1 - 5 * A2) * z) * (4 * z * (z ^ 2 - 1) * D) -
        (3 * z ^ 4 + (1 - 5 * A2) * z ^ 2 + A2) *
          ((4 * (z ^ 2 - 1) + 4 * z * (2 * z)) * D + 4 * z * (z ^ 2 - 1) * (2 * z))) /
        (4 * z * (z ^ 2 - 1) * D) ^ 2) z := hd_num.div hd_den hden0
  have hz32 : z ^ (3 / 2 : ℂ) = z * z ^ (1 / 2 : ℂ) := by
    rw [show (3 / 2 : ℂ) = 1 + 1 / 2 by norm_num, cpow_add _ _ hz0, cpow_one]
  have hD52 : D ^ (5 / 2 : ℂ) = D ^ 2 * D ^ (1 / 2 : ℂ) := by
    rw [show (5 / 2 : ℂ) = 2 + 1 / 2 by norm_num, cpow_add _ _ hD0, cpow_two]
  rw [wkbPlus_apply, wkbRiccatiSeq_two, hev.deriv_eq, hd_rhs0.deriv,
    show wkbRiccatiSeq scalarV2 (wkbSneg1Branch s) 1 z = rhs0 z from hev.self_of_nhds,
    scalarV2_apply, wkbSneg1Branch_apply, hz32, hD52, evalBivarPoly_wkbPoly_one]
  have h1z : (1 - z ^ 2) ^ 2 = (z ^ 2 - 1) ^ 2 := by ring
  dsimp only [rhs0, D, A2] at *
  rw [h1z]
  field_simp [hz0, hD0, hD1, hzr, hDr]
  rw [cpow_half_sq hz0]; ring

theorem wkbPlus_two_eq_neg_paper {s z : ℂ} (hz : z ∈ wkbBranchDomain s) :
    wkbPlus scalarV2 (wkbSneg1Branch s) 2 z =
      -((17 - 10 * s ^ 2) * z ^ 4 + 15 * (s ^ 2 - 1) ^ 2 +
          3 * (3 * s ^ 4 + 8 * s ^ 2 - 11) * z ^ 2 + z ^ 6) /
        (16 * z ^ (3 / 2 : ℂ) * (s ^ 2 + z ^ 2 - 1) ^ (5 / 2 : ℂ)) := by
  rw [wkbPlus_two_eq hz, evalBivarPoly_wkbPoly_one,
    show z ^ 2 - (1 - s ^ 2) = s ^ 2 + z ^ 2 - 1 by ring]
  ring

private lemma wkbPlus_succ_alg {z A2 D N Pval P'val Sval Z1 D1 Zr Dr Z2 D2 : ℂ}
    (hz0 : z ≠ 0) (hD0 : D ≠ 0) (hD1 : z ^ 2 - 1 ≠ 0) (hzr : Zr ≠ 0) (hDr : Dr ≠ 0)
    (hZ1 : Z1 ≠ 0) (hD1' : D1 ≠ 0)
    (hD : D = z ^ 2 - A2) (hZ : Z2 * Zr = z * Z1) (hD' : D2 = D * D1 * Dr) :
    -((2 * z ^ 2 * D * P'val - ((3 + 7 * N / 2) * z ^ 2 - (1 + N / 2) * A2) * Pval) /
          (z * D * Z1 * D1) +
        (2 * ((3 * z ^ 4 + (1 - 5 * A2) * z ^ 2 + A2) / (4 * z * (z ^ 2 - 1) * D)) *
            (Pval / (Z1 * D1)) +
          Sval / (z * D * Z1 * D1))) /
        (2 * (Dr / (2 * Zr * (z ^ 2 - 1)))) =
      (-(z ^ 2 - 1) *
            (2 * z ^ 2 * (z ^ 2 - A2) * P'val -
              ((3 + 7 * N / 2) * z ^ 2 - (1 + N / 2) * A2) * Pval + Sval) -
          (1 / 2 : ℂ) * (3 * (z ^ 2) ^ 2 + (1 - 5 * A2) * z ^ 2 + A2) * Pval) /
        (Z2 * D2) := by
  have hZ' : Z2 = z * Z1 / Zr := eq_div_of_mul_eq hzr hZ
  subst hD
  rw [hZ', hD']
  field_simp [hz0, hD0, hD1, hzr, hDr, hZ1, hD1']
  ring

private lemma wkbPlus_succ_eq_step {s z : ℂ} (hz : z ∈ wkbBranchDomain s) (i : ℕ) (hi : 1 ≤ i)
    (ih : ∀ j, 1 ≤ j → j ≤ i → ∀ w ∈ wkbBranchDomain s,
      wkbPlus scalarV2 (wkbSneg1Branch s) (j + 1) w =
        evalBivarPoly (wkbPoly j) (1 - s ^ 2) (w ^ 2) /
          (w ^ (1 + (j : ℂ) / 2) * (w ^ 2 - (1 - s ^ 2)) ^ (1 + 3 * (j : ℂ) / 2))) :
    wkbPlus scalarV2 (wkbSneg1Branch s) (i + 2) z =
      evalBivarPoly (wkbPoly (i + 1)) (1 - s ^ 2) (z ^ 2) /
        (z ^ (1 + ((i + 1 : ℕ) : ℂ) / 2) *
          (z ^ 2 - (1 - s ^ 2)) ^ (1 + 3 * ((i + 1 : ℕ) : ℂ) / 2)) := by
  obtain ⟨hzs, hDs, _, hz0, hD0, hD1, hzr, hDr⟩ := wkbBranchDomain_props hz
  set A2 : ℂ := 1 - s ^ 2
  set D : ℂ := z ^ 2 - A2
  let P := wkbPoly i
  let rhs : ℂ → ℂ := fun w ↦
    evalBivarPoly P A2 (w ^ 2) * w ^ (-(1 + (i : ℂ) / 2)) * (w ^ 2 - A2) ^ (-(1 + 3 * (i : ℂ) / 2))
  have hev : wkbRiccatiSeq scalarV2 (wkbSneg1Branch s) (i + 1) =ᶠ[𝓝 z] rhs := by
    filter_upwards [(isOpen_wkbBranchDomain s).mem_nhds hz] with w hw
    rw [← wkbPlus_apply, ih i hi le_rfl w hw]
    dsimp [rhs, P]
    rw [cpow_neg, cpow_neg]
    field_simp [cpow_ne_zero' (slitPlane_ne_zero hw.1) _,
      cpow_ne_zero' (slitPlane_ne_zero hw.2.1) _]
  have hP_d : HasDerivAt (fun w ↦ evalBivarPoly P A2 (w ^ 2))
      (evalBivarPoly (Polynomial.derivative P) A2 (z ^ 2) * (2 * z)) z :=
    (hasDerivAt_evalBivarPoly P A2 (z ^ 2)).comp z
      ((hasDerivAt_pow 2 z).congr_deriv (by norm_num))
  have hw_d := hasDerivAt_cpow_const_slit (c := -(1 + (i : ℂ) / 2)) (hasDerivAt_id' z) hzs
  have hD_base : HasDerivAt (fun w : ℂ ↦ w ^ 2 - A2) (2 * z) z :=
    ((hasDerivAt_pow 2 z).sub (hasDerivAt_const z A2)).congr_deriv (by norm_num)
  have hD_d := hasDerivAt_cpow_const_slit (c := -(1 + 3 * (i : ℂ) / 2)) hD_base hDs
  have hd_rhs : HasDerivAt rhs _ z := (hP_d.mul hw_d).mul hD_d
  have hderiv_Si :
      deriv (wkbRiccatiSeq scalarV2 (wkbSneg1Branch s) (i + 1)) z =
        (2 * z ^ 2 * D * evalBivarPoly (Polynomial.derivative P) A2 (z ^ 2) -
          ((3 + 7 * (i : ℂ) / 2) * z ^ 2 - (1 + (i : ℂ) / 2) * A2) *
            evalBivarPoly P A2 (z ^ 2)) /
          (z * D * z ^ (1 + (i : ℂ) / 2) * D ^ (1 + 3 * (i : ℂ) / 2)) := by
    rw [hev.deriv_eq, hd_rhs.deriv]
    dsimp only [Pi.mul_apply]
    have hz_neg : z ^ (-(1 + (i : ℂ) / 2)) = (z ^ (1 + (i : ℂ) / 2))⁻¹ := cpow_neg _ _
    have hD_neg : D ^ (-(1 + 3 * (i : ℂ) / 2)) = (D ^ (1 + 3 * (i : ℂ) / 2))⁻¹ := cpow_neg _ _
    have hz_sub : z ^ (-(1 + (i : ℂ) / 2) - 1) = z⁻¹ * (z ^ (1 + (i : ℂ) / 2))⁻¹ := by
      rw [sub_eq_add_neg, add_comm, cpow_add _ _ hz0, cpow_neg_one, cpow_neg]
    have hD_sub : D ^ (-(1 + 3 * (i : ℂ) / 2) - 1) = D⁻¹ * (D ^ (1 + 3 * (i : ℂ) / 2))⁻¹ := by
      rw [sub_eq_add_neg, add_comm, cpow_add _ _ hD0, cpow_neg_one, cpow_neg]
    rw [hz_neg, hD_neg, hz_sub, hD_sub]
    field_simp [hz0, hD0, cpow_ne_zero' hz0 _, cpow_ne_zero' hD0 _]
    dsimp only [D]; ring
  rcases i with _ | i'
  · omega
  · rw [wkbPlus_apply, show i' + 1 + 2 = i' + 3 by omega, wkbRiccatiSeq_add_three]
    have hrange :
        ∑ r ∈ Finset.range (i' + 2),
            wkbRiccatiSeq scalarV2 (wkbSneg1Branch s) (i' + 2 - r) z *
              wkbRiccatiSeq scalarV2 (wkbSneg1Branch s) (r + 1) z =
          2 * wkbRiccatiSeq scalarV2 (wkbSneg1Branch s) 1 z *
              wkbRiccatiSeq scalarV2 (wkbSneg1Branch s) (i' + 2) z +
            ∑ j ∈ Finset.Ico 1 (i' + 1),
              wkbRiccatiSeq scalarV2 (wkbSneg1Branch s) (j + 1) z *
                wkbRiccatiSeq scalarV2 (wkbSneg1Branch s) (i' + 1 - j + 1) z := by
      have h0 : (0 : ℕ) ∈ Finset.range (i' + 2) := Finset.mem_range.mpr (by omega)
      have hi1 : i' + 1 ∈ (Finset.range (i' + 2)).erase 0 :=
        Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
      rw [← Finset.add_sum_erase _ _ h0, Nat.sub_zero, zero_add,
        ← Finset.add_sum_erase _ _ hi1, show i' + 2 - (i' + 1) = 1 by omega]
      have hmid :
          ∑ r ∈ ((Finset.range (i' + 2)).erase 0).erase (i' + 1),
              wkbRiccatiSeq scalarV2 (wkbSneg1Branch s) (i' + 2 - r) z *
                wkbRiccatiSeq scalarV2 (wkbSneg1Branch s) (r + 1) z =
            ∑ j ∈ Finset.Ico 1 (i' + 1),
              wkbRiccatiSeq scalarV2 (wkbSneg1Branch s) (j + 1) z *
                wkbRiccatiSeq scalarV2 (wkbSneg1Branch s) (i' + 1 - j + 1) z :=
        Finset.sum_congr
          (by ext j; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ico]; omega)
          fun j hj ↦ by
            rw [Finset.mem_Ico] at hj
            rw [show i' + 2 - j = i' + 1 - j + 1 by omega, mul_comm]
      rw [hmid]; ring
    have hmid_eq :
        ∑ j ∈ Finset.Ico 1 (i' + 1),
            wkbRiccatiSeq scalarV2 (wkbSneg1Branch s) (j + 1) z *
              wkbRiccatiSeq scalarV2 (wkbSneg1Branch s) (i' + 1 - j + 1) z =
          (∑ j ∈ Finset.Ico 1 (i' + 1),
              evalBivarPoly (wkbPoly j * wkbPoly (i' + 1 - j)) A2 (z ^ 2)) /
            (z * D * z ^ (1 + ((i' + 1 : ℕ) : ℂ) / 2) *
              D ^ (1 + 3 * ((i' + 1 : ℕ) : ℂ) / 2)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      have hj1 := ih j hj.1 (by omega) z hz
      have hj2 := ih (i' + 1 - j) (by omega) (by omega) z hz
      simp only [wkbPlus_apply] at hj1 hj2
      rw [hj1, hj2, evalBivarPoly_mul]
      have hzexp : z ^ (1 + (j : ℂ) / 2) * z ^ (1 + ((i' + 1 - j : ℕ) : ℂ) / 2) =
          z * z ^ (1 + ((i' + 1 : ℕ) : ℂ) / 2) := by
        rw [← cpow_add _ _ hz0, show z * z ^ (1 + ((i' + 1 : ℕ) : ℂ) / 2) =
            z ^ (1 : ℂ) * z ^ (1 + ((i' + 1 : ℕ) : ℂ) / 2) by rw [cpow_one],
          ← cpow_add _ _ hz0]
        congr 1; rw [Nat.cast_sub (by omega : j ≤ i' + 1)]; ring
      have hDexp : D ^ (1 + 3 * (j : ℂ) / 2) * D ^ (1 + 3 * ((i' + 1 - j : ℕ) : ℂ) / 2) =
          D * D ^ (1 + 3 * ((i' + 1 : ℕ) : ℂ) / 2) := by
        rw [← cpow_add _ _ hD0, show D * D ^ (1 + 3 * ((i' + 1 : ℕ) : ℂ) / 2) =
            D ^ (1 : ℂ) * D ^ (1 + 3 * ((i' + 1 : ℕ) : ℂ) / 2) by rw [cpow_one],
          ← cpow_add _ _ hD0]
        congr 1; rw [Nat.cast_sub (by omega : j ≤ i' + 1)]; ring
      rw [div_mul_div_comm, mul_mul_mul_comm (z ^ (1 + (j : ℂ) / 2)), hzexp, hDexp]
      dsimp only [D]; ring
    have hS0 := wkbPlus_one_eq_A2 hz
    have hSi := ih (i' + 1) (by omega) le_rfl z hz
    simp only [wkbPlus_apply] at hS0 hSi
    rw [hrange, hderiv_Si, hmid_eq, hS0, hSi, wkbSneg1Branch_apply, wkbPoly_succ_succ,
      wkbPolyStep_def]
    simp only [evalBivarPoly_sub, evalBivarPoly_add, evalBivarPoly_mul, evalBivarPoly_neg,
      evalBivarPoly_pow, evalBivarPoly_sum, evalBivarPoly_one, evalBivarPoly_X,
      evalBivarPoly_C, eval₂_polyA2]
    have hznext : z ^ (1 + ((i' + 1 + 1 : ℕ) : ℂ) / 2) * z ^ (1 / 2 : ℂ) =
        z * z ^ (1 + ((i' + 1 : ℕ) : ℂ) / 2) := by
      rw [← cpow_add _ _ hz0, show z * z ^ (1 + ((i' + 1 : ℕ) : ℂ) / 2) =
          z ^ (1 : ℂ) * z ^ (1 + ((i' + 1 : ℕ) : ℂ) / 2) by rw [cpow_one],
        ← cpow_add _ _ hz0]
      congr 1; push_cast; ring
    have hDnext : D ^ (1 + 3 * ((i' + 1 + 1 : ℕ) : ℂ) / 2) =
        D * D ^ (1 + 3 * ((i' + 1 : ℕ) : ℂ) / 2) * D ^ (1 / 2 : ℂ) := by
      rw [show D * D ^ (1 + 3 * ((i' + 1 : ℕ) : ℂ) / 2) =
          D ^ (1 : ℂ) * D ^ (1 + 3 * ((i' + 1 : ℕ) : ℂ) / 2) by rw [cpow_one],
        ← cpow_add _ _ hD0, ← cpow_add _ _ hD0]
      congr 1; push_cast; ring
    have hrat2 : Polynomial.eval₂ (algebraMap ℚ ℂ) A2 (Polynomial.C (2 : ℚ)) = 2 := by simp
    have hrat37 : Polynomial.eval₂ (algebraMap ℚ ℂ) A2
        (Polynomial.C (3 + 7 * ((i' + 1 : ℕ) : ℚ) / 2)) =
        3 + 7 * ((i' + 1 : ℕ) : ℂ) / 2 := by push_cast; simp
    have hrat1 : Polynomial.eval₂ (algebraMap ℚ ℂ) A2
        (Polynomial.C (1 + ((i' + 1 : ℕ) : ℚ) / 2)) =
        1 + ((i' + 1 : ℕ) : ℂ) / 2 := by push_cast; simp
    have hrat12 : Polynomial.eval₂ (algebraMap ℚ ℂ) A2 (Polynomial.C (1 / 2 : ℚ)) = 1 / 2 := by
      simp
    have hrat3 : Polynomial.eval₂ (algebraMap ℚ ℂ) A2 (Polynomial.C (3 : ℚ)) = 3 := by simp
    have hrat5 : Polynomial.eval₂ (algebraMap ℚ ℂ) A2 (Polynomial.C (5 : ℚ)) = 5 := by simp
    rw [hrat2, hrat37, hrat1, hrat12, hrat3, hrat5]
    exact wkbPlus_succ_alg hz0 hD0 hD1 hzr hDr (cpow_ne_zero' hz0 _) (cpow_ne_zero' hD0 _)
      rfl hznext hDnext

/-- Inductive period theorem (numerator/denominator form): for every `i ≥ 1` and every
`z ∈ wkbBranchDomain s`, `S^+_i(z) = P_{2i+1}(z^2) / (z^{1 + i/2} (z^2 - (1 - s^2))^{1 + 3i/2})`,
with NO `(z^2 - 1)` poles. -/
theorem wkbPlus_eq_evalBivarPoly (s : ℂ) (i : ℕ) (hi : 1 ≤ i) :
    ∀ z ∈ wkbBranchDomain s,
      wkbPlus scalarV2 (wkbSneg1Branch s) (i + 1) z =
        evalBivarPoly (wkbPoly i) (1 - s ^ 2) (z ^ 2) /
          (z ^ (1 + (i : ℂ) / 2) * (z ^ 2 - (1 - s ^ 2)) ^ (1 + 3 * (i : ℂ) / 2)) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro z hz
    rcases i with _ | _ | i
    · omega
    · rw [show (1 + ((1 : ℕ) : ℂ) / 2) = 3 / 2 by norm_num,
        show (1 + 3 * ((1 : ℕ) : ℂ) / 2) = 5 / 2 by norm_num]
      exact wkbPlus_two_eq hz
    · exact wkbPlus_succ_eq_step hz (i + 1) (by omega)
        (fun j hj1 hj2 w hw ↦ ih j (by omega) hj1 w hw)

/-- Closed form of `S^+_2(z)` on `wkbBranchDomain s`, matching lines 2419–2420 verbatim. -/
theorem wkbPlus_three_eq_paper {s z : ℂ} (hz : z ∈ wkbBranchDomain s) :
    wkbPlus scalarV2 (wkbSneg1Branch s) 3 z =
      (3 * s ^ 6 * (9 * z ^ 4 + 2 * z ^ 2 + 5) +
          s ^ 4 * (-77 * z ^ 6 + 45 * z ^ 4 + 45 * z ^ 2 - 45) +
          s ^ 2 * (17 * z ^ 8 + 28 * z ^ 6 + 18 * z ^ 4 - 108 * z ^ 2 + 45) +
          (z ^ 2 - 1) ^ 2 * (z ^ 6 - 21 * z ^ 4 + 27 * z ^ 2 - 15)) /
        (16 * z ^ 2 * (s ^ 2 + z ^ 2 - 1) ^ 4) := by
  have hz2 : z ^ (1 + ((2 : ℕ) : ℂ) / 2) = z ^ 2 := by
    rw [show (1 + ((2 : ℕ) : ℂ) / 2) = ((2 : ℕ) : ℂ) by norm_num, cpow_natCast]
  have hD4 : (z ^ 2 - (1 - s ^ 2)) ^ (1 + 3 * ((2 : ℕ) : ℂ) / 2) = (s ^ 2 + z ^ 2 - 1) ^ 4 := by
    rw [show (1 + 3 * ((2 : ℕ) : ℂ) / 2) = ((4 : ℕ) : ℂ) by norm_num, cpow_natCast]
    congr 1; ring
  have hP2 : evalBivarPoly (wkbPoly 2) (1 - s ^ 2) (z ^ 2) =
      (3 * s ^ 6 * (9 * z ^ 4 + 2 * z ^ 2 + 5) +
          s ^ 4 * (-77 * z ^ 6 + 45 * z ^ 4 + 45 * z ^ 2 - 45) +
          s ^ 2 * (17 * z ^ 8 + 28 * z ^ 6 + 18 * z ^ 4 - 108 * z ^ 2 + 45) +
          (z ^ 2 - 1) ^ 2 * (z ^ 6 - 21 * z ^ 4 + 27 * z ^ 2 - 15)) / 16 := by
    rw [wkbPoly_succ_succ 0, wkbPolyStep_def, wkbPoly_one, Finset.Ico_self, Finset.sum_empty,
      add_zero]
    have hc : ∀ q : ℚ, Polynomial.eval₂ (algebraMap ℚ ℂ) (1 - s ^ 2) (Polynomial.C q) = q :=
      fun q ↦ by simp
    have h2 : evalBivarPoly (2 : Polynomial (Polynomial ℚ)) (1 - s ^ 2) (z ^ 2) = 2 := by
      simp only [evalBivarPoly_def, map_ofNat]
    have h3 : evalBivarPoly (3 : Polynomial (Polynomial ℚ)) (1 - s ^ 2) (z ^ 2) = 3 := by
      simp only [evalBivarPoly_def, map_ofNat]
    have hder_poly : Polynomial.derivative wkbPolyBase =
        Polynomial.C (Polynomial.C (-1 / 16 : ℚ)) *
          (3 * Polynomial.X ^ 2 +
            Polynomial.C (Polynomial.C 7 + Polynomial.C 10 * polyA2) * (2 * Polynomial.X) +
            Polynomial.C (Polynomial.C 9 * polyA2 ^ 2 - Polynomial.C 42 * polyA2)) := by
      rw [wkbPolyBase_def]
      simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
        Polynomial.derivative_add, Polynomial.derivative_X_pow, Polynomial.derivative_X,
        mul_one, add_zero, Nat.cast_ofNat, Polynomial.C_ofNat]
      ring
    have hder : evalBivarPoly (Polynomial.derivative wkbPolyBase) (1 - s ^ 2) (z ^ 2) =
        (-1 / 16 : ℂ) * (3 * (z ^ 2) ^ 2 + 2 * (7 + 10 * (1 - s ^ 2)) * (z ^ 2) +
          (9 * (1 - s ^ 2) ^ 2 - 42 * (1 - s ^ 2))) := by
      rw [hder_poly]
      simp only [evalBivarPoly_mul, evalBivarPoly_add, evalBivarPoly_pow, evalBivarPoly_X,
        evalBivarPoly_C, eval₂_polyA2, map_sub, map_add, map_mul, map_pow, hc, h2, h3]
      norm_num; ring
    simp only [evalBivarPoly_sub, evalBivarPoly_mul, evalBivarPoly_neg, evalBivarPoly_add,
      evalBivarPoly_pow, evalBivarPoly_one, evalBivarPoly_X, evalBivarPoly_C, eval₂_polyA2, hc]
    rw [hder, ← wkbPoly_one, evalBivarPoly_wkbPoly_one]
    push_cast; ring
  rw [wkbPlus_eq_evalBivarPoly s 2 (by omega) z hz, hz2, hD4, hP2, div_div]
  congr 1; ring

/-- Homogeneity of `wkbRiccatiSeq` under scaling `Sneg1 ↦ c * Sneg1` (`c ≠ 0`). -/
theorem wkbRiccatiSeq_const_mul (V₂ Sneg1 : ℂ → ℂ) {c : ℂ} (hc : c ≠ 0) (k : ℕ) (z : ℂ) :
    wkbRiccatiSeq V₂ (fun w ↦ c * Sneg1 w) k z =
      c ^ (1 - (k : ℤ)) * wkbRiccatiSeq V₂ Sneg1 k z := by
  induction k using Nat.strong_induction_on generalizing z with
  | ind k ih =>
    rcases k with _ | _ | _ | j
    · simp
    · rw [wkbRiccatiSeq_one, wkbRiccatiSeq_one, deriv_const_mul_field',
        show (1 - ((1 : ℕ) : ℤ)) = 0 by decide, zpow_zero, one_mul]
      field_simp [hc]
    · have h1 : wkbRiccatiSeq V₂ (fun w ↦ c * Sneg1 w) 1 = wkbRiccatiSeq V₂ Sneg1 1 :=
        funext fun w ↦ by simpa using ih 1 (by decide) w
      rw [wkbRiccatiSeq_two, wkbRiccatiSeq_two, h1,
        show (1 - ((2 : ℕ) : ℤ)) = -1 by decide, zpow_neg_one]
      field_simp [hc]
    · have hf : ∀ m < j + 3, wkbRiccatiSeq V₂ (fun w ↦ c * Sneg1 w) m =
          fun w ↦ c ^ (1 - (m : ℤ)) * wkbRiccatiSeq V₂ Sneg1 m w :=
        fun m hm ↦ funext fun w ↦ ih m hm w
      have hd : deriv (wkbRiccatiSeq V₂ (fun w ↦ c * Sneg1 w) (j + 2)) z =
          c ^ (1 - ((j + 2 : ℕ) : ℤ)) * deriv (wkbRiccatiSeq V₂ Sneg1 (j + 2)) z := by
        rw [hf (j + 2) (Nat.lt_succ_self _), deriv_const_mul_field']
      have hsum :
          ∑ r ∈ Finset.range (j + 2),
              wkbRiccatiSeq V₂ (fun w ↦ c * Sneg1 w) (j + 2 - r) z *
                wkbRiccatiSeq V₂ (fun w ↦ c * Sneg1 w) (r + 1) z =
            c ^ (1 - ((j + 2 : ℕ) : ℤ)) *
              ∑ r ∈ Finset.range (j + 2),
                wkbRiccatiSeq V₂ Sneg1 (j + 2 - r) z * wkbRiccatiSeq V₂ Sneg1 (r + 1) z := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Finset.mem_range] at hr
        rw [hf (j + 2 - r) (by omega), hf (r + 1) (by omega)]
        have hexp :
            c ^ (1 - ((j + 2 - r : ℕ) : ℤ)) * c ^ (1 - ((r + 1 : ℕ) : ℤ)) =
              c ^ (1 - ((j + 2 : ℕ) : ℤ)) := by
          rw [← zpow_add₀ hc]; congr 1; omega
        dsimp only
        linear_combination
          wkbRiccatiSeq V₂ Sneg1 (j + 2 - r) z * wkbRiccatiSeq V₂ Sneg1 (r + 1) z * hexp
      rw [wkbRiccatiSeq_add_three, wkbRiccatiSeq_add_three, hd, hsum, ← mul_add]
      have hzpow : c ^ (1 - ((j + 3 : ℕ) : ℤ)) = c⁻¹ * c ^ (1 - ((j + 2 : ℕ) : ℤ)) := by
        rw [← zpow_neg_one, ← zpow_add₀ hc]; congr 1; omega
      rw [hzpow]; field_simp [hc]

/-- Relating the `+V_0` branch `I * wkbSneg1Branch s` to `wkbPoly i` via `(-I)^i`. -/
theorem wkbPlus_i_mul_branch_eq {s z : ℂ} (i : ℕ) (hi : 1 ≤ i) (hz : z ∈ wkbBranchDomain s) :
    wkbPlus scalarV2 (fun w ↦ I * wkbSneg1Branch s w) (i + 1) z =
      (-I) ^ i * evalBivarPoly (wkbPoly i) (1 - s ^ 2) (z ^ 2) /
        (z ^ (1 + (i : ℂ) / 2) * (z ^ 2 - (1 - s ^ 2)) ^ (1 + 3 * (i : ℂ) / 2)) := by
  rw [wkbPlus_apply, wkbRiccatiSeq_const_mul _ _ I_ne_zero,
    show (1 - ((i + 1 : ℕ) : ℤ)) = -(i : ℤ) by omega, zpow_neg, ← inv_zpow, inv_I, zpow_natCast,
    ← wkbPlus_apply, wkbPlus_eq_evalBivarPoly s i hi z hz]
  ring

end

end Papers.arxiv_2606_12529
