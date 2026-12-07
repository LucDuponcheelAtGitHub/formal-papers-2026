module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hana Safari, Farzad Shaveisi, Reza
   Nikandish, "Inclusion graph of annihilators in a commutative ring", arXiv:2606.15498 (v1),
   https://arxiv.org/abs/2606.15498. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2606_15498.Defs
public import Papers.arxiv_2606_15498.TwoAnnihilatorIdeals

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Set.Card
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Example 4.1 on $\mathbb{Z}_2[X, Y] / (X Y, X^2)$

This module formalizes the concluding concrete example of Section 4 of `arXiv:2606.15498v1`
(*Inclusion graph of annihilators in a commutative ring* by Hana Safari, Farzad Shaveisi, and
Reza Nikandish) under standard Lean axioms.

For $R = \mathbb{Z}_2[X, Y] / (X Y, X^2)$, we prove:
* `zeroDivisors_ex47Ring_eq_span` and `nilradical_ex47Ring_eq_pair`: $Z(R) = (x, y)R$ and
  $\mathrm{Nil}(R) = \{0, x\}$;
* `enatCard_annihilatorIdealSet_ex47Ring`: $|\Sigma| = 2$;
* `isPrime_setAnn_zeroDivisors_ex47Ring`: $\mathrm{ann}_R(Z(R))$ is a prime ideal;
* `inclusionAnnGraph_ex47Ring_eq_top` and `complAnnihilatorGraphEx47RingIso`: $\Gamma'(R) =
  \top$ and $\overline{AG(R)} \simeq_g \overline{K}_{|\mathrm{ann}_R(Z(R))^*|} \oplus_g
  K_{|Z(R) \setminus \mathrm{ann}_R(Z(R))|}$;
* `setAnn_zeroDivisors_ex47Ring_eq_nilradical`, `infinite_zeroDivisors_ex47Ring`, and
  `not_isReduced_ex47Ring`: $\mathrm{ann}_R(Z(R)) = \mathrm{Nil}(R)$, $|Z(R)| = \infty$, and
  $R$ is non-reduced;
* `annihilatorIdealSet_ex47Ring_eq_pointAssociatedPrimes`: $\Sigma = \mathrm{Ass}(R)$;
* `not_nonempty_compl_annihilatorGraph_ex47Ring_iso_join`: disproof that $\overline{AG(R)}$ is
  isomorphic to the graph join `⊥.join ⊤` (notation clarification).

## Main declarations

* `Papers.arxiv_2606_15498.ex47Ideal`, `Papers.arxiv_2606_15498.ex47Ring`,
  `Papers.arxiv_2606_15498.ex47X`, `Papers.arxiv_2606_15498.ex47Y`,
  `Papers.arxiv_2606_15498.ex47X_def`, `Papers.arxiv_2606_15498.ex47Y_def`,
  `Papers.arxiv_2606_15498.zeroDivisors_ex47Ring_eq_span`,
  `Papers.arxiv_2606_15498.nilradical_ex47Ring_eq_pair`,
  `Papers.arxiv_2606_15498.enatCard_annihilatorIdealSet_ex47Ring`,
  `Papers.arxiv_2606_15498.isPrime_setAnn_zeroDivisors_ex47Ring`,
  `Papers.arxiv_2606_15498.inclusionAnnGraph_ex47Ring_eq_top`,
  `Papers.arxiv_2606_15498.complAnnihilatorGraphEx47RingIso`,
  `Papers.arxiv_2606_15498.setAnn_zeroDivisors_ex47Ring_eq_nilradical`,
  `Papers.arxiv_2606_15498.infinite_zeroDivisors_ex47Ring`,
  `Papers.arxiv_2606_15498.not_isReduced_ex47Ring`,
  `Papers.arxiv_2606_15498.annihilatorIdealSet_ex47Ring_eq_pointAssociatedPrimes`,
  `Papers.arxiv_2606_15498.not_nonempty_compl_annihilatorGraph_ex47Ring_iso_join`.

## Source correspondence

* `InclusionGraph-Annihilators.tex` (`arXiv:2606.15498v1`):
  Section 4, Example 4.1 (lines 516–528).

## Formalization Notes

* On line 523, `+` in $\overline{K}_{|\mathrm{ann}_R(Z(R))^*|} +
  K_{|Z(R) \setminus \mathrm{ann}_R(Z(R))|}$ denotes the disjoint union `⊕g` (matching
  Theorem 4.5, line 494), not the graph join (`SimpleGraph.join`); see
  `not_nonempty_compl_annihilatorGraph_ex47Ring_iso_join`.
-/

public section

namespace Papers.arxiv_2606_15498

section Example47

open MvPolynomial

/-- The defining ideal $(X Y, X^2)$ of $\mathbb{Z}_2[X, Y] / (X Y, X^2)$ in Section 4,
Example 4.1.

Source correspondence: `InclusionGraph-Annihilators.tex`
(`arXiv:2606.15498v1`), line 519. -/
@[expose] noncomputable def ex47Ideal : Ideal (MvPolynomial (Fin 2) (ZMod 2)) :=
  Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 0 ^ 2}

/-- The ring $R = \mathbb{Z}_2[X, Y] / (X Y, X^2)$ of Section 4, Example 4.1.

Source correspondence: `InclusionGraph-Annihilators.tex`
(`arXiv:2606.15498v1`), line 519. -/
abbrev ex47Ring : Type := MvPolynomial (Fin 2) (ZMod 2) ⧸ ex47Ideal

/-- The image $x = X + (X Y, X^2)$ in `ex47Ring`.

Source correspondence: `InclusionGraph-Annihilators.tex`
(`arXiv:2606.15498v1`), line 519. -/
noncomputable def ex47X : ex47Ring := Ideal.Quotient.mk ex47Ideal (MvPolynomial.X 0)

/-- Definitional unfolding of `ex47X`. -/
theorem ex47X_def : ex47X = Ideal.Quotient.mk ex47Ideal (MvPolynomial.X 0) := by rfl

/-- The image $y = Y + (X Y, X^2)$ in `ex47Ring`.

Source correspondence: `InclusionGraph-Annihilators.tex`
(`arXiv:2606.15498v1`), line 519. -/
noncomputable def ex47Y : ex47Ring := Ideal.Quotient.mk ex47Ideal (MvPolynomial.X 1)

/-- Definitional unfolding of `ex47Y`. -/
theorem ex47Y_def : ex47Y = Ideal.Quotient.mk ex47Ideal (MvPolynomial.X 1) := by rfl

private noncomputable def ex47Eval :
    MvPolynomial (Fin 2) (ZMod 2) →+* Polynomial (ZMod 2) :=
  MvPolynomial.eval₂Hom Polynomial.C ![0, Polynomial.X]

private lemma ex47Eval_C (c : ZMod 2) : ex47Eval (MvPolynomial.C c) = Polynomial.C c := by
  simp [ex47Eval]

private lemma ex47Eval_X0 : ex47Eval (MvPolynomial.X 0) = 0 := by
  simp [ex47Eval]

private lemma ex47Eval_X1 : ex47Eval (MvPolynomial.X 1) = Polynomial.X := by
  simp [ex47Eval]

private noncomputable def ex47LinCoeff :
    MvPolynomial (Fin 2) (ZMod 2) →+ ZMod 2 where
  toFun p := p.coeff (Finsupp.single 0 1)
  map_zero' := by simp
  map_add' p q := by simp

private lemma ex47LinCoeff_apply (p : MvPolynomial (Fin 2) (ZMod 2)) :
    ex47LinCoeff p = p.coeff (Finsupp.single 0 1) := rfl

private lemma ex47LinCoeff_C (c : ZMod 2) : ex47LinCoeff (MvPolynomial.C c) = 0 := by
  change (MvPolynomial.C c).coeff (Finsupp.single 0 1) = 0
  rw [MvPolynomial.coeff_C]
  split_ifs with h
  · exfalso
    have h0 := Finsupp.ext_iff.mp h 0
    simp at h0
  · rfl

private lemma ex47LinCoeff_X0 : ex47LinCoeff (MvPolynomial.X 0) = 1 := by
  change (MvPolynomial.X (R := ZMod 2) 0).coeff (Finsupp.single 0 1) = 1
  rw [MvPolynomial.coeff_X, ite_eq_left rfl]

private lemma ex47LinCoeff_X1 : ex47LinCoeff (MvPolynomial.X 1) = 0 := by
  change (MvPolynomial.X (R := ZMod 2) 1).coeff (Finsupp.single 0 1) = 0
  rw [MvPolynomial.coeff_X]
  split_ifs with h
  · exfalso
    have h0 := Finsupp.ext_iff.mp h 0
    simp at h0
  · rfl

private lemma ex47LinCoeff_C_mul_X0 (c : ZMod 2) :
    ex47LinCoeff (MvPolynomial.C c * MvPolynomial.X 0) = c := by
  change (MvPolynomial.C c * (MvPolynomial.X 0 : MvPolynomial (Fin 2) (ZMod 2))).coeff
    (Finsupp.single 0 1) = c
  rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_same, mul_one]

private lemma ex47_poly_split (f : Polynomial (ZMod 2)) :
    f = Polynomial.C (f.coeff 0) + Polynomial.X * (f /ₘ Polynomial.X) := by
  have h := Polynomial.modByMonic_add_div f Polynomial.X
  rw [Polynomial.modByMonic_X, ← Polynomial.coeff_zero_eq_eval_zero] at h
  exact h.symm

private lemma ex47_exists_normal_form (p : MvPolynomial (Fin 2) (ZMod 2)) :
    ∃ (f : Polynomial (ZMod 2)) (c : ZMod 2),
      p - (Polynomial.aeval (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2)) f +
        MvPolynomial.C c * MvPolynomial.X 0) ∈ ex47Ideal := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨Polynomial.C a, 0, ?_⟩
    simp
  | add p q ihp ihq =>
    obtain ⟨fp, cp, hp⟩ := ihp
    obtain ⟨fq, cq, hq⟩ := ihq
    refine ⟨fp + fq, cp + cq, ?_⟩
    have heq : p + q - (Polynomial.aeval (MvPolynomial.X (1 : Fin 2) :
          MvPolynomial (Fin 2) (ZMod 2)) (fp + fq) +
        MvPolynomial.C (cp + cq) * MvPolynomial.X 0) =
        (p - (Polynomial.aeval (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2)) fp +
          MvPolynomial.C cp * MvPolynomial.X 0)) +
        (q - (Polynomial.aeval (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2)) fq +
          MvPolynomial.C cq * MvPolynomial.X 0)) := by
      rw [map_add, map_add]; ring
    rw [heq]
    exact ex47Ideal.add_mem hp hq
  | mul_X p i ihp =>
    obtain ⟨f, c, hp⟩ := ihp
    have hX0_sq : MvPolynomial.X (R := ZMod 2) 0 * MvPolynomial.X 0 ∈ ex47Ideal :=
      Ideal.subset_span (Set.mem_insert_of_mem _ (by simp [sq]))
    have hX0_X1 : MvPolynomial.X (R := ZMod 2) 0 * MvPolynomial.X 1 ∈ ex47Ideal :=
      Ideal.subset_span (Set.mem_insert _ _)
    have hmul : MvPolynomial.X (R := ZMod 2) i *
        (p - (Polynomial.aeval (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2)) f +
          MvPolynomial.C c * MvPolynomial.X 0)) ∈ ex47Ideal := by
      rw [mul_comm]; exact ex47Ideal.mul_mem_right _ hp
    fin_cases i
    · have hm0 : MvPolynomial.X (R := ZMod 2) 0 *
          (p - (Polynomial.aeval (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2)) f +
            MvPolynomial.C c * MvPolynomial.X 0)) ∈ ex47Ideal := hmul
      have hf0 : ∃ (a₀ : ZMod 2) (g : Polynomial (ZMod 2)),
          f = Polynomial.C a₀ + Polynomial.X * g :=
        ⟨f.coeff 0, f /ₘ Polynomial.X, ex47_poly_split f⟩
      obtain ⟨a₀, g, rfl⟩ := hf0
      refine ⟨0, a₀, ?_⟩
      have hX1_eq : Polynomial.aeval (MvPolynomial.X (1 : Fin 2) :
            MvPolynomial (Fin 2) (ZMod 2))
          (Polynomial.C a₀ + Polynomial.X * g : Polynomial (ZMod 2)) =
          MvPolynomial.C a₀ + MvPolynomial.X 1 *
            Polynomial.aeval (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2)) g := by
        simp [Polynomial.aeval_C, Polynomial.aeval_X]
      have hdiff : p * MvPolynomial.X 0 -
          (Polynomial.aeval (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2))
            (0 : Polynomial (ZMod 2)) + MvPolynomial.C a₀ * MvPolynomial.X 0) =
          MvPolynomial.X 0 * (p - (Polynomial.aeval (MvPolynomial.X (1 : Fin 2) :
            MvPolynomial (Fin 2) (ZMod 2)) (Polynomial.C a₀ + Polynomial.X * g) +
            MvPolynomial.C c * MvPolynomial.X 0)) +
          (MvPolynomial.X 0 * MvPolynomial.X 1) *
            Polynomial.aeval (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2)) g +
          MvPolynomial.C c * (MvPolynomial.X 0 * MvPolynomial.X 0) := by
        rw [hX1_eq, map_zero, zero_add]; ring
      change p * MvPolynomial.X 0 - (Polynomial.aeval (MvPolynomial.X (1 : Fin 2) :
          MvPolynomial (Fin 2) (ZMod 2)) 0 + MvPolynomial.C a₀ * MvPolynomial.X 0) ∈ ex47Ideal
      rw [hdiff]
      exact ex47Ideal.add_mem (ex47Ideal.add_mem hm0 (ex47Ideal.mul_mem_right _ hX0_X1))
        (ex47Ideal.mul_mem_left _ hX0_sq)
    · have hm1 : MvPolynomial.X (R := ZMod 2) 1 *
          (p - (Polynomial.aeval (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2)) f +
            MvPolynomial.C c * MvPolynomial.X 0)) ∈ ex47Ideal := hmul
      refine ⟨Polynomial.X * f, 0, ?_⟩
      have hX1_eq : Polynomial.aeval (MvPolynomial.X (1 : Fin 2) :
            MvPolynomial (Fin 2) (ZMod 2)) (Polynomial.X * f) =
          MvPolynomial.X 1 * Polynomial.aeval (MvPolynomial.X (1 : Fin 2) :
            MvPolynomial (Fin 2) (ZMod 2)) f := by
        simp [Polynomial.aeval_X]
      have hdiff : p * MvPolynomial.X 1 -
          (Polynomial.aeval (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2))
            (Polynomial.X * f) + MvPolynomial.C 0 * MvPolynomial.X 0) =
          MvPolynomial.X 1 * (p - (Polynomial.aeval (MvPolynomial.X (1 : Fin 2) :
            MvPolynomial (Fin 2) (ZMod 2)) f + MvPolynomial.C c * MvPolynomial.X 0)) +
          MvPolynomial.C c * (MvPolynomial.X 0 * MvPolynomial.X 1) := by
        rw [hX1_eq, map_zero, zero_mul, add_zero]; ring
      change p * MvPolynomial.X 1 - (Polynomial.aeval (MvPolynomial.X (1 : Fin 2) :
          MvPolynomial (Fin 2) (ZMod 2)) (Polynomial.X * f) +
          MvPolynomial.C 0 * MvPolynomial.X 0) ∈ ex47Ideal
      rw [hdiff]
      exact ex47Ideal.add_mem hm1 (ex47Ideal.mul_mem_left _ hX0_X1)

private lemma ex47Eval_aeval_X1 (f : Polynomial (ZMod 2)) :
    ex47Eval (Polynomial.aeval (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2)) f) =
      f := by
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq => simp only [map_add, ihp, ihq]
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq, map_mul, map_pow,
      ex47Eval_C, ex47Eval_X1, Polynomial.C_mul_X_pow_eq_monomial]

private lemma ex47LinCoeff_aeval_X1 (f : Polynomial (ZMod 2)) :
    ex47LinCoeff (Polynomial.aeval (MvPolynomial.X (1 : Fin 2) :
      MvPolynomial (Fin 2) (ZMod 2)) f) = 0 := by
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq => rw [map_add, map_add, ihp, ihq, add_zero]
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
    rw [MvPolynomial.C_mul']
    change (a • (MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod 2)) ^ n).coeff
      (Finsupp.single 0 1) = 0
    rw [MvPolynomial.coeff_smul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial]
    split_ifs with h
    · exfalso
      have h0 := congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) h
      simp at h0
    · simp

private lemma ex47Eval_coeff_zero (p : MvPolynomial (Fin 2) (ZMod 2)) :
    (ex47Eval p).coeff 0 = p.coeff 0 := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [ex47Eval_C, Polynomial.coeff_C_zero, MvPolynomial.coeff_C, ite_eq_left rfl]
  | add p q ihp ihq =>
    rw [map_add, Polynomial.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ihp, ihq]
  | mul_X p i ihp =>
    fin_cases i
    · change (ex47Eval (p * MvPolynomial.X 0)).coeff 0 = (p * MvPolynomial.X 0).coeff 0
      rw [map_mul, ex47Eval_X0, mul_zero, Polynomial.coeff_zero]
      symm
      simp [MvPolynomial.coeff_mul_X']
    · change (ex47Eval (p * MvPolynomial.X 1)).coeff 0 = (p * MvPolynomial.X 1).coeff 0
      rw [map_mul, ex47Eval_X1, Polynomial.coeff_mul_X_zero]
      symm
      simp [MvPolynomial.coeff_mul_X']

private lemma ex47_eval_and_linCoeff_eq_zero_of_mem {p : MvPolynomial (Fin 2) (ZMod 2)}
    (hp : p ∈ ex47Ideal) : ex47Eval p = 0 ∧ ex47LinCoeff p = 0 := by
  refine Submodule.span_induction (p := fun q _ ↦ ex47Eval q = 0 ∧ ex47LinCoeff q = 0)
    ?_ ?_ ?_ ?_ hp
  · rintro f (rfl | hf)
    · constructor
      · simp [ex47Eval_X0, ex47Eval_X1]
      · rw [ex47LinCoeff_apply, mul_comm, MvPolynomial.coeff_mul_X']
        simp
    · rw [Set.mem_singleton_iff.mp hf]
      constructor
      · simp [ex47Eval_X0]
      · rw [ex47LinCoeff_apply, sq, MvPolynomial.coeff_X_mul']
        simp
  · exact ⟨map_zero _, map_zero _⟩
  · rintro f g _ _ ⟨hf1, hf2⟩ ⟨hg1, hg2⟩
    exact ⟨by rw [map_add, hf1, hg1, add_zero], by rw [map_add, hf2, hg2, add_zero]⟩
  · rintro c f _ ⟨hf1, hf2⟩
    change ex47Eval (c * f) = 0 ∧ ex47LinCoeff (c * f) = 0
    refine ⟨by rw [map_mul, hf1, mul_zero], ?_⟩
    change (c * f).coeff (Finsupp.single 0 1) = 0
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rcases x with ⟨a, b⟩
    dsimp only
    have hmem := Finset.mem_antidiagonal.mp hx
    have h0 : a 0 + b 0 = 1 := by
      simpa using congrArg (fun d : Fin 2 →₀ ℕ ↦ d 0) hmem
    have h1 : a 1 + b 1 = 0 := by
      simpa using congrArg (fun d : Fin 2 →₀ ℕ ↦ d 1) hmem
    have ha1 : a 1 = 0 := by omega
    have hb1 : b 1 = 0 := by omega
    have hord : b 0 = 0 ∨ b 0 = 1 := by omega
    rcases hord with hb0 | hb0
    · have hb_zero : b = 0 := by
        ext i; fin_cases i <;> [exact hb0; exact hb1]
      have hf0 : f.coeff 0 = 0 := by
        rw [← ex47Eval_coeff_zero f, hf1, Polynomial.coeff_zero]
      rw [hb_zero, hf0, mul_zero]
    · have hb_eq : b = Finsupp.single 0 1 := by
        ext i; fin_cases i <;> simp [hb0, hb1]
      rw [hb_eq, show f.coeff (Finsupp.single 0 1) = ex47LinCoeff f from rfl, hf2, mul_zero]

private lemma ex47_mem_ideal_iff {p : MvPolynomial (Fin 2) (ZMod 2)} :
    p ∈ ex47Ideal ↔ ex47Eval p = 0 ∧ ex47LinCoeff p = 0 := by
  refine ⟨ex47_eval_and_linCoeff_eq_zero_of_mem, fun ⟨heval, hlin⟩ ↦ ?_⟩
  obtain ⟨f, c, hdiff⟩ := ex47_exists_normal_form p
  obtain ⟨hdiff_eval, hdiff_lin⟩ := ex47_eval_and_linCoeff_eq_zero_of_mem hdiff
  have hf : f = 0 := by
    rw [map_sub, heval, zero_sub, map_add, ex47Eval_aeval_X1, map_mul, ex47Eval_X0, mul_zero,
      add_zero, neg_eq_zero] at hdiff_eval
    exact hdiff_eval
  have hc : c = 0 := by
    rw [hf, map_zero, zero_add] at hdiff_lin
    have hneg : ex47LinCoeff p - ex47LinCoeff (MvPolynomial.C c * MvPolynomial.X 0) = 0 :=
      by simpa only [map_sub] using hdiff_lin
    rw [hlin, zero_sub, neg_eq_zero, ex47LinCoeff_C_mul_X0] at hneg
    exact hneg
  rw [hf, hc, map_zero, map_zero, zero_mul, add_zero, sub_zero] at hdiff
  exact hdiff

private noncomputable def ex47LiftEval : ex47Ring →+* Polynomial (ZMod 2) :=
  Ideal.Quotient.lift ex47Ideal ex47Eval fun _ hp ↦ (ex47_mem_ideal_iff.mp hp).1

private lemma ex47LiftEval_mk (p : MvPolynomial (Fin 2) (ZMod 2)) :
    ex47LiftEval (Ideal.Quotient.mk ex47Ideal p) = ex47Eval p := rfl

private noncomputable def ex47LiftLin : ex47Ring →+ ZMod 2 :=
  QuotientAddGroup.lift ex47Ideal.toAddSubgroup ex47LinCoeff fun _ hp ↦
    (ex47_mem_ideal_iff.mp hp).2

private lemma ex47LiftLin_mk (p : MvPolynomial (Fin 2) (ZMod 2)) :
    ex47LiftLin (Ideal.Quotient.mk ex47Ideal p) = ex47LinCoeff p := rfl

private lemma ex47Ring_eq_iff {u v : ex47Ring} :
    u = v ↔ ex47LiftEval u = ex47LiftEval v ∧ ex47LiftLin u = ex47LiftLin v := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := ex47Ideal) u
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective (I := ex47Ideal) v
  rw [Ideal.Quotient.eq, ex47_mem_ideal_iff, map_sub, map_sub, sub_eq_zero, sub_eq_zero,
    ex47LiftEval_mk, ex47LiftEval_mk, ex47LiftLin_mk, ex47LiftLin_mk]

private lemma ex47_eq_mk_normal_form (u : ex47Ring) :
    ∃ (f : Polynomial (ZMod 2)) (c : ZMod 2),
      u = Ideal.Quotient.mk ex47Ideal
          (Polynomial.aeval (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2)) f +
            MvPolynomial.C c * MvPolynomial.X 0) ∧
      ex47LiftEval u = f ∧ ex47LiftLin u = c := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective (I := ex47Ideal) u
  obtain ⟨f, c, hdiff⟩ := ex47_exists_normal_form p
  have heq : Ideal.Quotient.mk ex47Ideal p =
      Ideal.Quotient.mk ex47Ideal
        (Polynomial.aeval (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2)) f +
          MvPolynomial.C c * MvPolynomial.X 0) :=
    Ideal.Quotient.eq.mpr hdiff
  refine ⟨f, c, heq, ?_, ?_⟩
  · rw [heq, ex47LiftEval_mk, map_add, ex47Eval_aeval_X1, map_mul, ex47Eval_X0, mul_zero,
      add_zero]
  · rw [heq, ex47LiftLin_mk, map_add, ex47LinCoeff_aeval_X1, zero_add, ex47LinCoeff_C_mul_X0]

private lemma ex47_mul_x_zero (u : ex47Ring) :
    u * ex47X = if (ex47LiftEval u).coeff 0 = 0 then 0 else ex47X := by
  rw [ex47Ring_eq_iff]
  obtain ⟨f, c, rfl, hev, _⟩ := ex47_eq_mk_normal_form u
  have hX_eval : ex47LiftEval ex47X = 0 := by simp [ex47X, ex47LiftEval_mk, ex47Eval_X0]
  have hX_lin : ex47LiftLin ex47X = 1 := by simp [ex47X, ex47LiftLin_mk, ex47LinCoeff_X0]
  have h01 : ex47LiftLin (Ideal.Quotient.mk ex47Ideal
      (Polynomial.aeval (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2)) f +
        MvPolynomial.C c * MvPolynomial.X 0) * ex47X) =
      if f.coeff 0 = 0 then 0 else 1 := by
    have hp : (Polynomial.aeval (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2)) f +
        MvPolynomial.C c * MvPolynomial.X 0) * MvPolynomial.X 0 -
        MvPolynomial.C (f.coeff 0) * MvPolynomial.X 0 ∈ ex47Ideal := by
      have hf0 : ∃ (g : Polynomial (ZMod 2)),
          f = Polynomial.C (f.coeff 0) + Polynomial.X * g :=
        ⟨f /ₘ Polynomial.X, ex47_poly_split f⟩
      obtain ⟨g, hfg⟩ := hf0
      have hX1_eq : Polynomial.aeval
          (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2)) f =
          MvPolynomial.C (f.coeff 0) + MvPolynomial.X 1 *
            Polynomial.aeval (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2)) g := by
        conv_lhs => rw [hfg]
        simp [Polynomial.aeval_C, Polynomial.aeval_X]
      have hdiff : (Polynomial.aeval
            (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2)) f +
            MvPolynomial.C c * MvPolynomial.X 0) * MvPolynomial.X 0 -
          MvPolynomial.C (f.coeff 0) * MvPolynomial.X 0 =
          (MvPolynomial.X 0 * MvPolynomial.X 1) *
            Polynomial.aeval (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2)) g +
          MvPolynomial.C c * (MvPolynomial.X 0 * MvPolynomial.X 0) := by
        rw [hX1_eq]; ring
      rw [hdiff]
      exact ex47Ideal.add_mem
        (ex47Ideal.mul_mem_right _ (Ideal.subset_span (Set.mem_insert _ _)))
        (ex47Ideal.mul_mem_left _ (Ideal.subset_span (Set.mem_insert_of_mem _ (by simp [sq]))))
    have heq' : Ideal.Quotient.mk ex47Ideal
        (Polynomial.aeval (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2)) f +
          MvPolynomial.C c * MvPolynomial.X 0) * ex47X =
        Ideal.Quotient.mk ex47Ideal (MvPolynomial.C (f.coeff 0) * MvPolynomial.X 0) := by
      rw [ex47X, ← map_mul, Ideal.Quotient.eq]; exact hp
    rw [heq', ex47LiftLin_mk, ex47LinCoeff_C_mul_X0]
    have hz2 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    rcases hz2 (f.coeff 0) with h0 | h1
    · rw [h0]; decide
    · rw [h1]; decide
  rw [hev]
  split_ifs with h0
  · refine ⟨by rw [map_mul, hX_eval, mul_zero, map_zero], by rw [h01, ite_eq_left h0, map_zero]⟩
  · refine ⟨by rw [map_mul, hX_eval, mul_zero], by rw [h01, ite_eq_right h0, hX_lin]⟩

private lemma ex47_mem_zeroDivisors_iff {u : ex47Ring} :
    u ∈ Ring.zeroDivisors ex47Ring ↔ (ex47LiftEval u).coeff 0 = 0 := by
  constructor
  · rintro ⟨v, hv0, huv⟩
    by_contra hcoeff0
    have hcoeff_one : (ex47LiftEval u).coeff 0 = 1 :=
      ((by decide : ∀ t : ZMod 2, t ≠ 0 → t = 1) _ hcoeff0)
    have hconst : (ex47LiftEval u).coeff 0 * (ex47LiftEval v).coeff 0 = 0 := by
      have := congrArg (fun q : Polynomial (ZMod 2) ↦ q.coeff 0)
        (by rw [← map_mul, huv, map_zero] : ex47LiftEval u * ex47LiftEval v = 0)
      simpa using this
    rw [hcoeff_one, one_mul] at hconst
    obtain ⟨f, c, hu_eq, hev_u, _⟩ := ex47_eq_mk_normal_form u
    obtain ⟨g, d, hv_eq, hev_v, hlin_v⟩ := ex47_eq_mk_normal_form v
    have hf_mul_g : f * g = 0 := by
      have := congrArg ex47LiftEval huv
      rw [map_mul, map_zero, hev_u, hev_v] at this
      exact this
    have hf_ne : f ≠ 0 := fun hf0 ↦ hcoeff0 (by rw [hev_u, hf0, Polynomial.coeff_zero])
    have hg0 : g = 0 := (mul_eq_zero.mp hf_mul_g).resolve_left hf_ne
    have huv_eq' : u * v = Ideal.Quotient.mk ex47Ideal
        (MvPolynomial.C (d * f.coeff 0) * MvPolynomial.X 0) := by
      have hg_sub : v = Ideal.Quotient.mk ex47Ideal (MvPolynomial.C d * MvPolynomial.X 0) := by
        rw [hv_eq, hg0, map_zero, zero_add]
      rw [hg_sub, hu_eq, ← map_mul, Ideal.Quotient.eq]
      obtain ⟨q, hfq⟩ := show ∃ q, f = Polynomial.C (f.coeff 0) + Polynomial.X * q from
        ⟨f /ₘ Polynomial.X, ex47_poly_split f⟩
      have hX1_eq : Polynomial.aeval
          (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2)) f =
          MvPolynomial.C (f.coeff 0) + MvPolynomial.X 1 *
            Polynomial.aeval (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2)) q := by
        conv_lhs => rw [hfq]
        simp [Polynomial.aeval_C, Polynomial.aeval_X]
      have hdiff : (Polynomial.aeval
            (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2)) f +
            MvPolynomial.C c * MvPolynomial.X 0) * (MvPolynomial.C d * MvPolynomial.X 0) -
          MvPolynomial.C (d * f.coeff 0) * MvPolynomial.X 0 =
          MvPolynomial.C d * ((MvPolynomial.X 0 * MvPolynomial.X 1) *
            Polynomial.aeval (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2)) q +
          MvPolynomial.C c * (MvPolynomial.X 0 * MvPolynomial.X 0)) := by
        rw [hX1_eq, map_mul]; ring
      rw [hdiff]
      exact ex47Ideal.mul_mem_left _ (ex47Ideal.add_mem
        (ex47Ideal.mul_mem_right _ (Ideal.subset_span (Set.mem_insert _ _)))
        (ex47Ideal.mul_mem_left _ (Ideal.subset_span (Set.mem_insert_of_mem _ (by simp [sq])))))
    rw [huv, ex47Ring_eq_iff] at huv_eq'
    have hd_zero : d = 0 := by
      have hlin0 := huv_eq'.2
      rw [map_zero, ex47LiftLin_mk, ex47LinCoeff_C_mul_X0, ← hev_u, hcoeff_one, mul_one] at hlin0
      exact hlin0.symm
    apply hv0
    rw [ex47Ring_eq_iff, hev_v, hg0, hlin_v, hd_zero, map_zero, map_zero]
    exact ⟨rfl, rfl⟩
  · intro h0
    refine ⟨ex47X, fun hX0 ↦ ?_, by rw [ex47_mul_x_zero, ite_eq_left h0]⟩
    have h1 : ex47LiftLin ex47X = 1 := by simp [ex47X, ex47LiftLin_mk, ex47LinCoeff_X0]
    rw [hX0, map_zero] at h1
    exact zero_ne_one h1

private lemma ex47_elemAnn_x :
    (elemAnn ex47Ring ex47X : Set ex47Ring) = Ring.zeroDivisors ex47Ring := by
  ext u
  rw [SetLike.mem_coe, mem_elemAnn_iff, ex47_mem_zeroDivisors_iff, ex47_mul_x_zero]
  split_ifs with h0
  · simp [h0]
  · refine ⟨fun hX0 ↦ ?_, fun h ↦ absurd h h0⟩
    have h1 : ex47LiftLin ex47X = 1 := by simp [ex47X, ex47LiftLin_mk, ex47LinCoeff_X0]
    rw [hX0, map_zero] at h1
    exact absurd h1 zero_ne_one

private lemma ex47_x_mul_y : ex47X * ex47Y = 0 := by
  rw [mul_comm, ex47_mul_x_zero, ite_eq_left (by simp [ex47Y, ex47LiftEval_mk, ex47Eval_X1])]

private lemma ex47_elemAnn_y_eq_span_x :
    (elemAnn ex47Ring ex47Y : Set ex47Ring) = {0, ex47X} := by
  ext u
  rw [SetLike.mem_coe, mem_elemAnn_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hy_ev : ex47LiftEval ex47Y = Polynomial.X := by
    simp [ex47Y, ex47LiftEval_mk, ex47Eval_X1]
  have hX_ev : ex47LiftEval ex47X = 0 := by simp [ex47X, ex47LiftEval_mk, ex47Eval_X0]
  have hX_lin : ex47LiftLin ex47X = 1 := by simp [ex47X, ex47LiftLin_mk, ex47LinCoeff_X0]
  constructor
  · intro huv
    obtain ⟨f, c, rfl, hev, hlin⟩ := ex47_eq_mk_normal_form u
    have hev0 : f * Polynomial.X = 0 := by
      have := congrArg ex47LiftEval huv
      rwa [map_mul, hev, hy_ev, map_zero] at this
    have hf0 : f = 0 := (mul_eq_zero.mp hev0).resolve_right Polynomial.X_ne_zero
    have hz2 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    rcases hz2 c with rfl | rfl
    · left
      rw [ex47Ring_eq_iff, hev, hlin, hf0, map_zero, map_zero]; exact ⟨rfl, rfl⟩
    · right
      rw [ex47Ring_eq_iff, hev, hlin, hf0, hX_ev, hX_lin]; exact ⟨rfl, rfl⟩
  · rintro (rfl | rfl)
    · exact zero_mul ex47Y
    · exact ex47_x_mul_y

private lemma ex47_elemAnn_eq_of_mem_nzzd {u : ex47Ring}
    (hu : u ∈ Ring.nonZeroZeroDivisors ex47Ring) :
    elemAnn ex47Ring u = elemAnn ex47Ring ex47X ∨
      elemAnn ex47Ring u = elemAnn ex47Ring ex47Y := by
  have hu_ev0 : (ex47LiftEval u).coeff 0 = 0 := ex47_mem_zeroDivisors_iff.mp hu.2
  by_cases hev0 : ex47LiftEval u = 0
  · left
    obtain ⟨f, c, rfl, hev, hlin⟩ := ex47_eq_mk_normal_form u
    have hf0 : f = 0 := hev.symm.trans hev0
    have hc0 : c ≠ 0 := fun hc ↦ hu.1 (by
      rw [ex47Ring_eq_iff, hev0, hlin, hc, map_zero, map_zero]; exact ⟨rfl, rfl⟩)
    have hc1 : c = 1 := (by decide : ∀ t : ZMod 2, t ≠ 0 → t = 1) c hc0
    have hu_eq : Ideal.Quotient.mk ex47Ideal
        (Polynomial.aeval (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2)) f +
          MvPolynomial.C c * MvPolynomial.X 0) = ex47X := by
      rw [ex47Ring_eq_iff, hev0, hlin, hc1,
        show ex47LiftEval ex47X = 0 by simp [ex47X, ex47LiftEval_mk, ex47Eval_X0],
        show ex47LiftLin ex47X = 1 by simp [ex47X, ex47LiftLin_mk, ex47LinCoeff_X0]]
      exact ⟨rfl, rfl⟩
    rw [hu_eq]
  · right
    refine SetLike.coe_injective ?_
    rw [ex47_elemAnn_y_eq_span_x]
    ext v
    rw [SetLike.mem_coe, mem_elemAnn_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hvu
      have hv_ev : ex47LiftEval v * ex47LiftEval u = 0 := by
        rw [← map_mul, hvu, map_zero]
      have hv0 : ex47LiftEval v = 0 := (mul_eq_zero.mp hv_ev).resolve_right hev0
      obtain ⟨g, d, rfl, hgev, hglin⟩ := ex47_eq_mk_normal_form v
      have hg0 : g = 0 := hgev.symm.trans hv0
      have hz2 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
      rcases hz2 d with rfl | rfl
      · left; rw [ex47Ring_eq_iff, hv0, hglin, map_zero, map_zero]; exact ⟨rfl, rfl⟩
      · right; rw [ex47Ring_eq_iff, hv0, hglin,
          show ex47LiftEval ex47X = 0 by simp [ex47X, ex47LiftEval_mk, ex47Eval_X0],
          show ex47LiftLin ex47X = 1 by simp [ex47X, ex47LiftLin_mk, ex47LinCoeff_X0]]
        exact ⟨rfl, rfl⟩
    · rintro (rfl | rfl)
      · exact zero_mul _
      · rw [mul_comm, ex47_mul_x_zero, ite_eq_left hu_ev0]

private lemma ex47_x_mem_nzzd : ex47X ∈ Ring.nonZeroZeroDivisors ex47Ring :=
  ⟨fun h0 ↦ by
      have h1 : ex47LiftLin ex47X = 1 := by simp [ex47X, ex47LiftLin_mk, ex47LinCoeff_X0]
      rw [h0, map_zero] at h1
      exact zero_ne_one h1,
    ex47_mem_zeroDivisors_iff.mpr (by simp [ex47X, ex47LiftEval_mk, ex47Eval_X0])⟩

private lemma ex47_y_mem_nzzd : ex47Y ∈ Ring.nonZeroZeroDivisors ex47Ring :=
  ⟨fun h0 ↦ by
      have hX : ex47LiftEval ex47Y = Polynomial.X := by
        simp [ex47Y, ex47LiftEval_mk, ex47Eval_X1]
      rw [h0, map_zero] at hX
      exact Polynomial.X_ne_zero hX.symm,
    ex47_mem_zeroDivisors_iff.mpr (by simp [ex47Y, ex47LiftEval_mk, ex47Eval_X1])⟩

private lemma ex47_ann_x_ne_ann_y :
    elemAnn ex47Ring ex47X ≠ elemAnn ex47Ring ex47Y := fun h ↦ by
  have hy_in : ex47Y ∈ (elemAnn ex47Ring ex47X : Set ex47Ring) := by
    rw [ex47_elemAnn_x]; exact ex47_y_mem_nzzd.2
  rw [h, ex47_elemAnn_y_eq_span_x] at hy_in
  rcases hy_in with hy0 | hyx
  · exact ex47_y_mem_nzzd.1 hy0
  · have h1 := congrArg ex47LiftEval hyx
    have hY : ex47LiftEval ex47Y = Polynomial.X := by
      simp [ex47Y, ex47LiftEval_mk, ex47Eval_X1]
    have hX : ex47LiftEval ex47X = 0 := by simp [ex47X, ex47LiftEval_mk, ex47Eval_X0]
    rw [hY, hX] at h1
    exact Polynomial.X_ne_zero h1

/-- For $R = \mathbb{Z}_2[X, Y] / (X Y, X^2)$, $Z(R) = (x, y)R$.

Source correspondence: `InclusionGraph-Annihilators.tex`
(`arXiv:2606.15498v1`), Section 4 concluding example (line 519). -/
theorem zeroDivisors_ex47Ring_eq_span :
    Ring.zeroDivisors ex47Ring = (Ideal.span {ex47X, ex47Y} : Set ex47Ring) := by
  rw [← ex47_elemAnn_x, SetLike.coe_set_eq]
  refine le_antisymm ?_ ?_
  · intro u hu
    have hu0 : (ex47LiftEval u).coeff 0 = 0 :=
      ex47_mem_zeroDivisors_iff.mp (ex47_elemAnn_x ▸ hu)
    obtain ⟨f, c, rfl, hev, _⟩ := ex47_eq_mk_normal_form u
    rw [hev] at hu0
    have hf_split : f = Polynomial.X * (f /ₘ Polynomial.X) := by
      have h := ex47_poly_split f
      rwa [hu0, map_zero, zero_add] at h
    have hX1 : Polynomial.aeval
        (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2)) f =
        MvPolynomial.X 1 * Polynomial.aeval
          (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2))
          (f /ₘ Polynomial.X) := by
      conv_lhs => rw [hf_split]
      simp [Polynomial.aeval_X]
    have hdecomp : Ideal.Quotient.mk ex47Ideal
        (Polynomial.aeval (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2)) f +
          MvPolynomial.C c * MvPolynomial.X 0) =
        Ideal.Quotient.mk ex47Ideal (Polynomial.aeval
          (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) (ZMod 2))
          (f /ₘ Polynomial.X)) * ex47Y +
          Ideal.Quotient.mk ex47Ideal (MvPolynomial.C c) * ex47X := by
      rw [ex47X_def, ex47Y_def, ← map_mul, ← map_mul, ← map_add, hX1, mul_comm (MvPolynomial.X 1)]
    rw [hdecomp]
    exact Ideal.add_mem _
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ rfl)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _)))
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨SetLike.mem_coe.mp (ex47_elemAnn_x.symm ▸ ex47_x_mem_nzzd.2),
      SetLike.mem_coe.mp (ex47_elemAnn_x.symm ▸ ex47_y_mem_nzzd.2)⟩

private lemma ex47_setAnn_zeroDivisors_eq_elemAnn_y :
    setAnn ex47Ring (Ring.zeroDivisors ex47Ring) = elemAnn ex47Ring ex47Y := by
  ext r
  rw [mem_setAnn_iff, mem_elemAnn_iff]
  refine ⟨fun hr ↦ hr ex47Y ex47_y_mem_nzzd.2, fun hry z hz ↦ ?_⟩
  have hz_ann_x : z ∈ (elemAnn ex47Ring ex47X : Set ex47Ring) := by
    rw [ex47_elemAnn_x]; exact hz
  have hr01 : r ∈ ({0, ex47X} : Set ex47Ring) := by
    rw [← ex47_elemAnn_y_eq_span_x]
    exact mem_elemAnn_iff.mpr hry
  rw [mul_comm r z]
  rcases hr01 with rfl | rfl
  · exact mul_zero z
  · exact mem_elemAnn_iff.mp hz_ann_x

/-- For $R = \mathbb{Z}_2[X, Y] / (X Y, X^2)$, $|\Sigma| = 2$.

Source correspondence: `InclusionGraph-Annihilators.tex`
(`arXiv:2606.15498v1`), Section 4 concluding example (lines 516–528). -/
theorem enatCard_annihilatorIdealSet_ex47Ring :
    ENat.card (annihilatorIdealSet ex47Ring) = 2 := by
  have hset : annihilatorIdealSet ex47Ring =
      {elemAnn ex47Ring ex47X, elemAnn ex47Ring ex47Y} := by
    ext I
    rw [mem_annihilatorIdealSet_iff]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ex47_elemAnn_eq_of_mem_nzzd hu
    · rintro (rfl | rfl)
      · exact ⟨ex47X, ex47_x_mem_nzzd, rfl⟩
      · exact ⟨ex47Y, ex47_y_mem_nzzd, rfl⟩
  rw [hset, ENat.card_coe_set_eq, Set.encard_pair ex47_ann_x_ne_ann_y]

/-- For $R = \mathbb{Z}_2[X, Y] / (X Y, X^2)$, $\mathrm{ann}_R(Z(R))$ is a prime ideal.

Source correspondence: `InclusionGraph-Annihilators.tex`
(`arXiv:2606.15498v1`), Section 4 concluding example part `(1)` (line 521). -/
theorem isPrime_setAnn_zeroDivisors_ex47Ring :
    (setAnn ex47Ring (Ring.zeroDivisors ex47Ring)).IsPrime := by
  rw [ex47_setAnn_zeroDivisors_eq_elemAnn_y]
  refine ⟨elemAnn_ne_top_iff.mpr ex47_y_mem_nzzd.1, fun {a b} hab ↦ ?_⟩
  have hab01 : a * b ∈ ({0, ex47X} : Set ex47Ring) := by
    rw [← ex47_elemAnn_y_eq_span_x]
    exact hab
  have hab_ev : ex47LiftEval a * ex47LiftEval b = 0 := by
    rw [← map_mul]
    rcases hab01 with h0 | hX
    · rw [h0, map_zero]
    · rw [hX]; simp [ex47X, ex47LiftEval_mk, ex47Eval_X0]
  rcases mul_eq_zero.mp hab_ev with ha0 | hb0
  · left
    have hcoeff : (ex47LiftEval a).coeff 0 = 0 := by rw [ha0, Polynomial.coeff_zero]
    obtain ⟨f, c, ha_eq, hev, _⟩ := ex47_eq_mk_normal_form a
    have hf0 : f = 0 := hev.symm.trans ha0
    have hz2 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    rcases hz2 c with rfl | rfl
    · have ha_zero : a = 0 := by
        rw [ha_eq, hf0, map_zero, map_zero, zero_mul, add_zero, map_zero]
      rw [ha_zero]; exact Submodule.zero_mem _
    · have ha_x : a = ex47X := by
        rw [ha_eq, hf0, map_zero, zero_add, map_one, one_mul]; rfl
      rw [ha_x]
      exact mem_elemAnn_iff.mpr ex47_x_mul_y
  · right
    obtain ⟨f, c, hb_eq, hev, _⟩ := ex47_eq_mk_normal_form b
    have hf0 : f = 0 := hev.symm.trans hb0
    have hz2 : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide
    rcases hz2 c with rfl | rfl
    · have hb_zero : b = 0 := by
        rw [hb_eq, hf0, map_zero, map_zero, zero_mul, add_zero, map_zero]
      rw [hb_zero]; exact Submodule.zero_mem _
    · have hb_x : b = ex47X := by
        rw [hb_eq, hf0, map_zero, zero_add, map_one, one_mul]; rfl
      rw [hb_x]
      exact mem_elemAnn_iff.mpr ex47_x_mul_y

/-- For $R = \mathbb{Z}_2[X, Y] / (X Y, X^2)$, $\Gamma'(R)$ is a complete graph.

Source correspondence: `InclusionGraph-Annihilators.tex`
(`arXiv:2606.15498v1`), Section 4 concluding example part `(2)` (line 523). -/
theorem inclusionAnnGraph_ex47Ring_eq_top :
    inclusionAnnGraph ex47Ring = ⊤ := by
  have h12 := (tfae_unconditional_of_enatCard_annihilatorIdealSet_eq_two
      enatCard_annihilatorIdealSet_ex47Ring).out 1 2
  exact (h12.mp isPrime_setAnn_zeroDivisors_ex47Ring).1

/-- For $R = \mathbb{Z}_2[X, Y] / (X Y, X^2)$,
$\overline{AG(R)} \simeq_g \overline{K}_{|\mathrm{ann}_R(Z(R))^*|} \oplus_g
K_{|Z(R) \setminus \mathrm{ann}_R(Z(R))|}$.

Source correspondence: `InclusionGraph-Annihilators.tex`
(`arXiv:2606.15498v1`), Section 4 concluding example part `(2)` (line 523). -/
noncomputable def complAnnihilatorGraphEx47RingIso :
    (annihilatorGraph ex47Ring)ᶜ ≃g
      (⊥ : SimpleGraph
        {z : Ring.nonZeroZeroDivisors ex47Ring |
          z.1 ∈ setAnn ex47Ring (Ring.zeroDivisors ex47Ring)}) ⊕g
      (⊤ : SimpleGraph
        {z : Ring.nonZeroZeroDivisors ex47Ring |
          z.1 ∉ setAnn ex47Ring (Ring.zeroDivisors ex47Ring)}) := by
  have h12 := (tfae_unconditional_of_enatCard_annihilatorIdealSet_eq_two
      enatCard_annihilatorIdealSet_ex47Ring).out 1 2
  exact Classical.choice (h12.mp isPrime_setAnn_zeroDivisors_ex47Ring).2

/-- For $R = \mathbb{Z}_2[X, Y] / (X Y, X^2)$, $\mathrm{ann}_R(Z(R)) = \mathrm{Nil}(R)$
and $R$ is non-reduced.

Source correspondence: `InclusionGraph-Annihilators.tex`
(`arXiv:2606.15498v1`), Section 4 concluding example parts `(3)` and `(4)` (lines 525–527). -/
theorem not_isReduced_and_setAnn_zeroDivisors_ex47Ring_eq_nilradical :
    ¬ IsReduced ex47Ring ∧
      setAnn ex47Ring (Ring.zeroDivisors ex47Ring) = nilradical ex47Ring ∧
      Infinite (Ring.zeroDivisors ex47Ring) := by
  have h13 := (tfae_of_enatCard_annihilatorIdealSet_eq_two
      enatCard_annihilatorIdealSet_ex47Ring).out 1 3
  exact h13.mp isPrime_setAnn_zeroDivisors_ex47Ring

/-- For $R = \mathbb{Z}_2[X, Y] / (X Y, X^2)$, $R$ is non-reduced.

Source correspondence: `InclusionGraph-Annihilators.tex`
(`arXiv:2606.15498v1`), Section 4 concluding example part `(4)` (line 527). -/
theorem not_isReduced_ex47Ring : ¬ IsReduced ex47Ring :=
  not_isReduced_and_setAnn_zeroDivisors_ex47Ring_eq_nilradical.1

/-- For $R = \mathbb{Z}_2[X, Y] / (X Y, X^2)$, $\mathrm{ann}_R(Z(R)) = \mathrm{Nil}(R)$.

Source correspondence: `InclusionGraph-Annihilators.tex`
(`arXiv:2606.15498v1`), Section 4 concluding example part `(3)` (line 525). -/
theorem setAnn_zeroDivisors_ex47Ring_eq_nilradical :
    setAnn ex47Ring (Ring.zeroDivisors ex47Ring) = nilradical ex47Ring :=
  not_isReduced_and_setAnn_zeroDivisors_ex47Ring_eq_nilradical.2.1

/-- For $R = \mathbb{Z}_2[X, Y] / (X Y, X^2)$, $\mathrm{Nil}(R) = \{0, x\}$.

Source correspondence: `InclusionGraph-Annihilators.tex`
(`arXiv:2606.15498v1`), Section 4 concluding example (line 519). -/
theorem nilradical_ex47Ring_eq_pair :
    (nilradical ex47Ring : Set ex47Ring) = {0, ex47X} := by
  rw [← setAnn_zeroDivisors_ex47Ring_eq_nilradical, ex47_setAnn_zeroDivisors_eq_elemAnn_y,
    ex47_elemAnn_y_eq_span_x]

/-- For $R = \mathbb{Z}_2[X, Y] / (X Y, X^2)$, $|Z(R)| = \infty$.

Source correspondence: `InclusionGraph-Annihilators.tex`
(`arXiv:2606.15498v1`), Section 4 concluding example part `(3)` (line 525). -/
theorem infinite_zeroDivisors_ex47Ring : Infinite (Ring.zeroDivisors ex47Ring) :=
  not_isReduced_and_setAnn_zeroDivisors_ex47Ring_eq_nilradical.2.2

/-- For $R = \mathbb{Z}_2[X, Y] / (X Y, X^2)$, $\Sigma = \mathrm{Ass}(R)$.

Source correspondence: `InclusionGraph-Annihilators.tex`
(`arXiv:2606.15498v1`), Section 4 concluding example part `(4)` (line 527). -/
theorem annihilatorIdealSet_ex47Ring_eq_pointAssociatedPrimes :
    annihilatorIdealSet ex47Ring = pointAssociatedPrimes ex47Ring := by
  have h14 := (tfae_of_enatCard_annihilatorIdealSet_eq_two
      enatCard_annihilatorIdealSet_ex47Ring).out 1 4
  exact (h14.mp isPrime_setAnn_zeroDivisors_ex47Ring).2

/-- **Notation clarification**: on $R = \mathbb{Z}_2[X, Y] / (X Y, X^2)$, $\overline{AG(R)}$ is
not isomorphic to the graph join `⊥.join ⊤` of the two partition parts (the `+` notation in the
paper denotes disjoint union `⊕g`, not graph join).

Source correspondence: `InclusionGraph-Annihilators.tex`
(`arXiv:2606.15498v1`), Section 4 concluding example part `(2)` (line 523). -/
theorem not_nonempty_compl_annihilatorGraph_ex47Ring_iso_join :
    ¬ Nonempty ((annihilatorGraph ex47Ring)ᶜ ≃g
      (⊥ : SimpleGraph
        {z : Ring.nonZeroZeroDivisors ex47Ring |
          z.1 ∈ setAnn ex47Ring (Ring.zeroDivisors ex47Ring)}).join
      (⊤ : SimpleGraph
        {z : Ring.nonZeroZeroDivisors ex47Ring |
          z.1 ∉ setAnn ex47Ring (Ring.zeroDivisors ex47Ring)})) := by
  rintro ⟨eJoin⟩
  let iso :
      ((⊥ : SimpleGraph
        {z : Ring.nonZeroZeroDivisors ex47Ring |
          z.1 ∈ setAnn ex47Ring (Ring.zeroDivisors ex47Ring)}) ⊕g
      (⊤ : SimpleGraph
        {z : Ring.nonZeroZeroDivisors ex47Ring |
          z.1 ∉ setAnn ex47Ring (Ring.zeroDivisors ex47Ring)})) ≃g
      ((⊥ : SimpleGraph
        {z : Ring.nonZeroZeroDivisors ex47Ring |
          z.1 ∈ setAnn ex47Ring (Ring.zeroDivisors ex47Ring)}).join
      (⊤ : SimpleGraph
        {z : Ring.nonZeroZeroDivisors ex47Ring |
          z.1 ∉ setAnn ex47Ring (Ring.zeroDivisors ex47Ring)})) :=
    complAnnihilatorGraphEx47RingIso.symm.trans eJoin
  have hx_mem : ex47X ∈ setAnn ex47Ring (Ring.zeroDivisors ex47Ring) := by
    rw [setAnn_zeroDivisors_ex47Ring_eq_nilradical, mem_nilradical]
    refine ⟨2, ?_⟩
    rw [sq, ex47_mul_x_zero, ite_eq_left (by simp [ex47X, ex47LiftEval_mk, ex47Eval_X0])]
  have hy_not : ex47Y ∉ setAnn ex47Ring (Ring.zeroDivisors ex47Ring) := by
    intro hy
    have hy_sq : ex47Y * ex47Y = 0 := mem_setAnn_iff.mp hy ex47Y ex47_y_mem_nzzd.2
    have hX2 : (Polynomial.X : Polynomial (ZMod 2)) ^ 2 = 0 := by
      have hY : ex47LiftEval ex47Y = Polynomial.X := by
        simp [ex47Y, ex47LiftEval_mk, ex47Eval_X1]
      rw [sq, ← hY, ← map_mul, hy_sq, map_zero]
    have hdeg := congrArg Polynomial.natDegree hX2
    simp at hdeg
  let A := {z : Ring.nonZeroZeroDivisors ex47Ring |
      z.1 ∈ setAnn ex47Ring (Ring.zeroDivisors ex47Ring)}
  let B := {z : Ring.nonZeroZeroDivisors ex47Ring |
      z.1 ∉ setAnn ex47Ring (Ring.zeroDivisors ex47Ring)}
  let vx : A := ⟨⟨ex47X, ex47_x_mem_nzzd⟩, hx_mem⟩
  let vy : B := ⟨⟨ex47Y, ex47_y_mem_nzzd⟩, hy_not⟩
  have hiso_no_adj : ∀ w, ¬ ((⊥ : SimpleGraph A) ⊕g (⊤ : SimpleGraph B)).Adj (Sum.inl vx) w := by
    rintro (a | b) h
    · exact (SimpleGraph.sum_adj_inl.mp h)
    · exact SimpleGraph.not_adj_sum_inl_inr _ _ h
  cases hw : iso (Sum.inl vx) with
  | inl a =>
    have hadj_join : ((⊥ : SimpleGraph A).join (⊤ : SimpleGraph B)).Adj
        (iso (Sum.inl vx)) (Sum.inr vy) := by
      rw [hw]
      exact SimpleGraph.join_adj_inl_inr a vy
    have hback := (iso.symm.map_rel_iff).mpr hadj_join
    rw [iso.symm_apply_apply] at hback
    exact hiso_no_adj (iso.symm (Sum.inr vy)) hback
  | inr b =>
    have hadj_join : ((⊥ : SimpleGraph A).join (⊤ : SimpleGraph B)).Adj
        (iso (Sum.inl vx)) (Sum.inl vx) := by
      rw [hw]
      exact SimpleGraph.join_adj_inr_inl b vx
    have hback := (iso.symm.map_rel_iff).mpr hadj_join
    rw [iso.symm_apply_apply] at hback
    exact hiso_no_adj (iso.symm (Sum.inl vx)) hback

end Example47

end Papers.arxiv_2606_15498
