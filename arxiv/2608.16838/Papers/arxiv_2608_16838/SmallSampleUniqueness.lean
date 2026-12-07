module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdellah Aznag, Robin Bowers, Rachel
   Cummings, Jason Hartline, Matthew vonAllmen, Bo Waggoner, "Sample Complexity of Peer
   Prediction", arXiv:2608.16838 (v1), https://arxiv.org/abs/2608.16838. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16838.Defs
public import Papers.arxiv_2608_16838.Estimators
public import Papers.arxiv_2608_16838.TallyMatrices
public import Papers.arxiv_2608_16838.PolynomialCharacterization
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small-Sample Impossibility ($k \le 3$) and DMI Uniqueness ($k \in \{4, 5\}$)

Section 3.2 and Appendix A.2 of Aznag, Bowers, Cummings, Hartline, vonAllmen, and Waggoner,
"Sample Complexity of Peer Prediction" (`arXiv:2608.16838v1`).

## Main declarations

* `trivial_of_le_three_samples_of_nonneg_independent`, `trivial_of_le_three_samples`: no nontrivial
  mutual information on any $n \times m$ action space admits an unbiased estimator with $k \le 3$
  samples.
* `diagUniformTwo`, `antiDiagUniformTwo`, `dmiNormalized_eq_one_iff`,
  `dmi_unique_of_four_or_five_samples`, `dmi_unique_unitNormalized_of_four_or_five_samples`:
  uniqueness of Determinant Mutual Information on $2 \times 2$ for $4$ or $5$ samples.

## Source correspondence

* `arxiv-main.tex`: Section 3.2.
* `app-fixed-sample-proofs.tex`: Appendix A.2 (uniqueness of DMI for small samples).

All proofs rely solely on standard Lean axioms.
-/

noncomputable section

namespace Papers.arxiv_2608_16838

open scoped BigOperators Matrix
open MvPolynomial ProbabilityTheory

public section

/-! ### Theorem 3: Three or Fewer Samples Imply Trivial Mutual Information -/

section ThreeOrFewerSamples

private lemma isHomogeneous_pderiv {σ : Type*} {d : ℕ} {P : MvPolynomial σ ℝ}
    (hP : P.IsHomogeneous (d + 1)) (i : σ) :
    (MvPolynomial.pderiv i P).IsHomogeneous d := by
  intro m hm
  rw [MvPolynomial.coeff_pderiv] at hm
  have hne : P.coeff (m + Finsupp.single i 1) ≠ 0 := by
    intro h0; simp [h0] at hm
  have hdeg : Finsupp.weight 1 (m + Finsupp.single i 1) = d + 1 := hP hne
  have hadd : Finsupp.weight 1 (m + Finsupp.single i 1) = Finsupp.weight 1 m + 1 := by
    have h1 : Finsupp.weight (1 : σ → ℕ) (Finsupp.single i 1) = 1 := by
      simp [Finsupp.weight_apply]
    rw [map_add, h1]
  omega

private lemma euler_homogeneous {σ : Type*} [Fintype σ] {k : ℕ} {P : MvPolynomial σ ℝ}
    (hP : P.IsHomogeneous k) :
    ∑ i : σ, MvPolynomial.X i * MvPolynomial.pderiv i P = (k : ℝ) • P := by
  conv_lhs => rw [MvPolynomial.as_sum P]
  simp_rw [map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [MvPolynomial.as_sum P, Finset.smul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdeg : d.degree = k := by
    rw [Finsupp.degree_eq_weight_one]
    exact hP (MvPolynomial.mem_support_iff.mp hd)
  simp_rw [MvPolynomial.X_mul_pderiv_monomial]
  rw [← Finset.sum_smul]
  have hsum : ∑ i : σ, d i = k := by
    rw [← hdeg, Finsupp.degree_eq_weight_one, Finsupp.weight_apply,
      Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp
  rw [hsum, ← Nat.cast_smul_eq_nsmul ℝ]

private lemma line_polynomial_coeff_one {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℝ)
    (x dir : σ → ℝ) :
    (MvPolynomial.aeval
      (fun p ↦ Polynomial.C (x p) + Polynomial.C (dir p) * Polynomial.X) P).coeff 1 =
      ∑ p : σ, dir p * MvPolynomial.eval x (MvPolynomial.pderiv p P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp
  | add p q hp hq =>
    simp only [map_add, Polynomial.coeff_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p q hp =>
    have hX :
        MvPolynomial.aeval (fun r ↦ Polynomial.C (x r) + Polynomial.C (dir r) * Polynomial.X)
          (MvPolynomial.X q : MvPolynomial σ ℝ) =
            Polynomial.C (x q) + Polynomial.C (dir q) * Polynomial.X := by
      simp
    rw [map_mul, hX, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C, ← mul_assoc,
      Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, line_polynomial_coeff_zero p x dir, hp]
    simp only [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply, map_add, map_mul,
      MvPolynomial.eval_X]
    have hsum :
        (∑ r : σ, dir r * (MvPolynomial.eval x (MvPolynomial.pderiv r p) * x q +
          MvPolynomial.eval x p * MvPolynomial.eval x (if q = r then 1 else 0))) =
        (∑ r : σ, dir r * MvPolynomial.eval x (MvPolynomial.pderiv r p)) * x q +
          MvPolynomial.eval x p * dir q := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
      congr 1
      have hterm :
          ∀ r : σ,
            dir r * MvPolynomial.eval x p * MvPolynomial.eval x (if q = r then 1 else 0) =
              if r = q then MvPolynomial.eval x p * dir q else 0 := by
        intro r
        by_cases hrq : r = q
        · subst hrq; simp [mul_comm]
        · have hqr : q ≠ r := fun h ↦ hrq h.symm
          simp [hrq, hqr]
      simp_rw [hterm]
      simp
    rw [hsum]

private lemma segreHom_pderiv_eq_zero_of_homogeneous_nonneg {n m k : ℕ} [NeZero n] [NeZero m]
    {P : MvPolynomial (Fin n × Fin m) ℝ}
    (hHom : P.IsHomogeneous (k + 1))
    (hNonneg : ∀ F : PMF (Fin n × Fin m), 0 ≤ evalJointPoly P F)
    (hInd : ∀ F : PMF (Fin n × Fin m), IsIndependentPlay F → evalJointPoly P F = 0)
    (p : Fin n × Fin m) :
    MvPolynomial.segreHom ℝ (Fin n) (Fin m) (MvPolynomial.pderiv p P) = 0 := by
  classical
  have hpdHom : (MvPolynomial.pderiv p P).IsHomogeneous k := isHomogeneous_pderiv hHom p
  refine segreHom_eq_zero_of_eval_pos_rankOne fun v w hv hw ↦ ?_
  have hsv : 0 < ∑ i : Fin n, v i :=
    Finset.sum_pos (fun i _ ↦ hv i) Finset.univ_nonempty
  have hsw : 0 < ∑ j : Fin m, w j :=
    Finset.sum_pos (fun j _ ↦ hw j) Finset.univ_nonempty
  set c := (∑ i : Fin n, v i) * (∑ j : Fin m, w j)
  have hc : 0 < c := mul_pos hsv hsw
  rcases mkPosRankOnePMF v w hv hw with ⟨F0, hF0Ind, hF0⟩
  have hF0_pos : ∀ r : Fin n × Fin m, 0 < jointMatrix F0 r.1 r.2 := by
    intro r
    rw [hF0]
    exact mul_pos (inv_pos.mpr hc) (mul_pos (hv r.1) (hw r.2))
  have hF0_zero : evalJointPoly P F0 = 0 := hInd F0 hF0Ind
  have heq_pderiv : ∀ q : Fin n × Fin m,
      evalJointPoly (MvPolynomial.pderiv p P) F0 =
        evalJointPoly (MvPolynomial.pderiv q P) F0 := by
    intro q
    let dir : Fin n × Fin m → ℝ := fun r ↦ (if r = p then 1 else 0) - (if r = q then 1 else 0)
    let ψ : Polynomial ℝ :=
      MvPolynomial.aeval
        (fun r ↦ Polynomial.C (jointMatrix F0 r.1 r.2) + Polynomial.C (dir r) * Polynomial.X) P
    have hψ0 : ψ.eval 0 = 0 := by
      rw [← eval_line_eq_polynomial_eval]
      simpa [evalJointPoly_def] using hF0_zero
    let δ := min (jointMatrix F0 p.1 p.2) (jointMatrix F0 q.1 q.2)
    have hδ : 0 < δ := lt_min (hF0_pos p) (hF0_pos q)
    have hmin : IsLocalMin (fun t : ℝ ↦ ψ.eval t) 0 := by
      refine Filter.eventually_of_mem (Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ) fun t ht ↦ ?_
      dsimp only
      rw [hψ0]
      let Mt : Matrix (Fin n) (Fin m) ℝ := fun i j ↦ jointMatrix F0 i j + t * dir (i, j)
      have hMt : IsJointMatrix Mt := by
        rw [isJointMatrix_iff]
        refine ⟨fun i j ↦ ?_, ?_⟩
        · dsimp only [Mt]
          by_cases hp' : (i, j) = p <;> by_cases hq' : (i, j) = q
          · have hdir : dir (i, j) = 0 := by dsimp [dir]; split_ifs; norm_num
            rw [hdir, mul_zero, add_zero]
            exact jointMatrix_nonneg F0 i j
          · have hdir : dir (i, j) = 1 := by dsimp [dir]; split_ifs; norm_num
            have hle : δ ≤ jointMatrix F0 i j := by
              have h := min_le_left (jointMatrix F0 p.1 p.2) (jointMatrix F0 q.1 q.2)
              have hFeq : jointMatrix F0 i j = jointMatrix F0 p.1 p.2 := by
                have hp1 := congrArg Prod.fst hp'
                have hp2 := congrArg Prod.snd hp'
                dsimp at hp1 hp2
                rw [hp1, hp2]
              linarith
            rw [hdir, mul_one]
            linarith [ht.1]
          · have hdir : dir (i, j) = -1 := by dsimp [dir]; split_ifs; norm_num
            have hle : δ ≤ jointMatrix F0 i j := by
              have h := min_le_right (jointMatrix F0 p.1 p.2) (jointMatrix F0 q.1 q.2)
              have hFeq : jointMatrix F0 i j = jointMatrix F0 q.1 q.2 := by
                have hq1 := congrArg Prod.fst hq'
                have hq2 := congrArg Prod.snd hq'
                dsimp at hq1 hq2
                rw [hq1, hq2]
              linarith
            rw [hdir, mul_neg, mul_one]
            linarith [ht.2]
          · have hdir : dir (i, j) = 0 := by dsimp [dir]; split_ifs; norm_num
            rw [hdir, mul_zero, add_zero]
            exact jointMatrix_nonneg F0 i j
        · dsimp only [Mt]
          rw [← Fintype.sum_prod_type' (f := fun i j ↦ jointMatrix F0 i j + t * dir (i, j)),
            Finset.sum_add_distrib, ← Finset.mul_sum]
          have hsumF0 : ∑ r : Fin n × Fin m, jointMatrix F0 r.1 r.2 = 1 := by
            rw [Fintype.sum_prod_type]
            exact sum_jointMatrix F0
          have hsumdir : ∑ r : Fin n × Fin m, dir r = 0 := by
            simp [dir, Finset.sum_sub_distrib]
          rw [hsumF0, hsumdir, mul_zero, add_zero]
      have hnon := hNonneg (ofJointMatrix Mt hMt)
      rw [evalJointPoly_def, jointMatrix_ofJointMatrix] at hnon
      rwa [eval_line_eq_polynomial_eval] at hnon
    have hderiv0 : (Polynomial.derivative ψ).eval 0 = 0 :=
      hmin.hasDerivAt_eq_zero (ψ.hasDerivAt 0)
    have hc1 : ψ.coeff 1 = 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative] at hderiv0
      simpa using hderiv0
    rw [line_polynomial_coeff_one] at hc1
    simp_rw [← evalJointPoly_def] at hc1
    have hsub :
        (∑ r : Fin n × Fin m, dir r * evalJointPoly (MvPolynomial.pderiv r P) F0) =
          evalJointPoly (MvPolynomial.pderiv p P) F0 -
            evalJointPoly (MvPolynomial.pderiv q P) F0 := by
      simp only [dir, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    linarith [hsub, hc1]
  have heuler := congrArg (fun Q ↦ evalJointPoly Q F0) (euler_homogeneous hHom)
  rw [evalJointPoly_sum, evalJointPoly_smul, hF0_zero, mul_zero] at heuler
  have hconst :
      (∑ r : Fin n × Fin m, evalJointPoly (MvPolynomial.X r * MvPolynomial.pderiv r P) F0) =
        evalJointPoly (MvPolynomial.pderiv p P) F0 := by
    simp only [evalJointPoly_mul, evalJointPoly_X]
    have hrew :
        (∑ r : Fin n × Fin m,
          jointMatrix F0 r.1 r.2 * evalJointPoly (MvPolynomial.pderiv r P) F0) =
        (∑ r : Fin n × Fin m, jointMatrix F0 r.1 r.2) *
          evalJointPoly (MvPolynomial.pderiv p P) F0 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [heq_pderiv r]
    rw [hrew, Fintype.sum_prod_type, sum_jointMatrix, one_mul]
  have hF0_pd : evalJointPoly (MvPolynomial.pderiv p P) F0 = 0 := by
    rw [← hconst, heuler]
  have hscale :
      (fun r : Fin n × Fin m ↦ v r.1 * w r.2) =
        fun r : Fin n × Fin m ↦ c * jointMatrix F0 r.1 r.2 := by
    ext ⟨i, j⟩
    rw [hF0 i j, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  rw [hscale, eval_smul_of_isHomogeneous hpdHom]
  rw [evalJointPoly_def] at hF0_pd
  rw [hF0_pd, mul_zero]

private lemma coeff_segreHom {n m : ℕ} (Q : MvPolynomial (Fin n × Fin m) ℝ)
    (μ : Fin n ⊕ Fin m →₀ ℕ) :
    (MvPolynomial.segreHom ℝ (Fin n) (Fin m) Q).coeff μ =
      ∑ β ∈ Q.support,
        if Finsupp.linearCombination ℕ MvPolynomial.segreExponent β = μ then Q.coeff β else 0 := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum Q, map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [MvPolynomial.segreHom_monomial, MvPolynomial.coeff_monomial]

private lemma fiber_segreExponent_deg2_same_row_or_col {n m : ℕ}
    {p₁ p₂ : Fin n × Fin m} (hrc : p₁.1 = p₂.1 ∨ p₁.2 = p₂.2)
    {γ : Fin n × Fin m →₀ ℕ}
    (hL : Finsupp.linearCombination ℕ MvPolynomial.segreExponent γ =
      Finsupp.linearCombination ℕ MvPolynomial.segreExponent
        (Finsupp.single p₁ 1 + Finsupp.single p₂ 1)) :
    γ = Finsupp.single p₁ 1 + Finsupp.single p₂ 1 := by
  classical
  set β := Finsupp.single p₁ 1 + Finsupp.single p₂ 1
  rw [MvPolynomial.linearCombination_segreExponent_eq_iff_sum] at hL
  rcases hL with ⟨hrow, hcol⟩
  rcases hrc with hr | hc
  · have hzero : ∀ i : Fin n, i ≠ p₁.1 → ∀ j : Fin m, γ (i, j) = 0 := by
      intro i hi j
      have hβ0 : ∑ j' : Fin m, β (i, j') = 0 := by
        refine Finset.sum_eq_zero fun j' _ ↦ ?_
        have h1 : p₁ ≠ (i, j') := fun h ↦ hi (Prod.ext_iff.mp h).1.symm
        have h2 : p₂ ≠ (i, j') := fun h ↦ hi (hr.trans (Prod.ext_iff.mp h).1).symm
        simp [β, h1, h2]
      have hγ0 : ∑ j' : Fin m, γ (i, j') = 0 := (hrow i).trans hβ0
      exact (Finset.sum_eq_zero_iff.mp hγ0) j (Finset.mem_univ j)
    ext ⟨i, j⟩
    by_cases hi : i = p₁.1
    · subst hi
      have hsumγ : ∑ i' : Fin n, γ (i', j) = γ (p₁.1, j) := by
        rw [Finset.sum_eq_single p₁.1]
        · intro i' _ hi'; exact hzero i' hi' j
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hsumβ : ∑ i' : Fin n, β (i', j) = β (p₁.1, j) := by
        rw [Finset.sum_eq_single p₁.1]
        · intro i' _ hi'
          have h1 : p₁ ≠ (i', j) := fun h ↦ hi' (Prod.ext_iff.mp h).1.symm
          have h2 : p₂ ≠ (i', j) := fun h ↦ hi' (hr.trans (Prod.ext_iff.mp h).1).symm
          simp [β, h1, h2]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [← hsumγ, ← hsumβ, hcol j]
    · rw [hzero i hi j]
      have h1 : p₁ ≠ (i, j) := fun h ↦ hi (Prod.ext_iff.mp h).1.symm
      have h2 : p₂ ≠ (i, j) := fun h ↦ hi (hr.trans (Prod.ext_iff.mp h).1).symm
      simp [β, h1, h2]
  · have hzero : ∀ j : Fin m, j ≠ p₁.2 → ∀ i : Fin n, γ (i, j) = 0 := by
      intro j hj i
      have hβ0 : ∑ i' : Fin n, β (i', j) = 0 := by
        refine Finset.sum_eq_zero fun i' _ ↦ ?_
        have h1 : p₁ ≠ (i', j) := fun h ↦ hj (Prod.ext_iff.mp h).2.symm
        have h2 : p₂ ≠ (i', j) := fun h ↦ hj (hc.trans (Prod.ext_iff.mp h).2).symm
        simp [β, h1, h2]
      have hγ0 : ∑ i' : Fin n, γ (i', j) = 0 := (hcol j).trans hβ0
      exact (Finset.sum_eq_zero_iff.mp hγ0) i (Finset.mem_univ i)
    ext ⟨i, j⟩
    by_cases hj : j = p₁.2
    · subst hj
      have hsumγ : ∑ j' : Fin m, γ (i, j') = γ (i, p₁.2) := by
        rw [Finset.sum_eq_single p₁.2]
        · intro j' _ hj'; exact hzero j' hj' i
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hsumβ : ∑ j' : Fin m, β (i, j') = β (i, p₁.2) := by
        rw [Finset.sum_eq_single p₁.2]
        · intro j' _ hj'
          have h1 : p₁ ≠ (i, j') := fun h ↦ hj' (Prod.ext_iff.mp h).2.symm
          have h2 : p₂ ≠ (i, j') := fun h ↦ hj' (hc.trans (Prod.ext_iff.mp h).2).symm
          simp [β, h1, h2]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [← hsumγ, ← hsumβ, hrow i]
    · rw [hzero j hj i]
      have h1 : p₁ ≠ (i, j) := fun h ↦ hj (Prod.ext_iff.mp h).2.symm
      have h2 : p₂ ≠ (i, j) := fun h ↦ hj (hc.trans (Prod.ext_iff.mp h).2).symm
      simp [β, h1, h2]

private lemma fiber_segreExponent_deg2_distinct {n m : ℕ}
    {p₁ p₂ : Fin n × Fin m} (hr : p₁.1 ≠ p₂.1) (hc : p₁.2 ≠ p₂.2)
    {γ : Fin n × Fin m →₀ ℕ}
    (hL : Finsupp.linearCombination ℕ MvPolynomial.segreExponent γ =
      Finsupp.linearCombination ℕ MvPolynomial.segreExponent
        (Finsupp.single p₁ 1 + Finsupp.single p₂ 1)) :
    γ = Finsupp.single p₁ 1 + Finsupp.single p₂ 1 ∨
      γ = Finsupp.single (p₁.1, p₂.2) 1 + Finsupp.single (p₂.1, p₁.2) 1 := by
  classical
  set β := Finsupp.single p₁ 1 + Finsupp.single p₂ 1
  rw [MvPolynomial.linearCombination_segreExponent_eq_iff_sum] at hL
  rcases hL with ⟨hrow, hcol⟩
  have hrow0 : ∀ i : Fin n, i ≠ p₁.1 → i ≠ p₂.1 → ∀ j : Fin m, γ (i, j) = 0 := by
    intro i hi1 hi2 j
    have hβ0 : ∑ j' : Fin m, β (i, j') = 0 := by
      refine Finset.sum_eq_zero fun j' _ ↦ ?_
      have h1 : p₁ ≠ (i, j') := fun h ↦ hi1 (Prod.ext_iff.mp h).1.symm
      have h2 : p₂ ≠ (i, j') := fun h ↦ hi2 (Prod.ext_iff.mp h).1.symm
      simp [β, h1, h2]
    exact (Finset.sum_eq_zero_iff.mp ((hrow i).trans hβ0)) j (Finset.mem_univ j)
  have hcol0 : ∀ j : Fin m, j ≠ p₁.2 → j ≠ p₂.2 → ∀ i : Fin n, γ (i, j) = 0 := by
    intro j hj1 hj2 i
    have hβ0 : ∑ i' : Fin n, β (i', j) = 0 := by
      refine Finset.sum_eq_zero fun i' _ ↦ ?_
      have h1 : p₁ ≠ (i', j) := fun h ↦ hj1 (Prod.ext_iff.mp h).2.symm
      have h2 : p₂ ≠ (i', j) := fun h ↦ hj2 (Prod.ext_iff.mp h).2.symm
      simp [β, h1, h2]
    exact (Finset.sum_eq_zero_iff.mp ((hcol j).trans hβ0)) i (Finset.mem_univ i)
  have hsum_row1 : γ (p₁.1, p₁.2) + γ (p₁.1, p₂.2) = 1 := by
    have hs1 : ∑ j : Fin m, γ (p₁.1, j) = γ (p₁.1, p₁.2) + γ (p₁.1, p₂.2) := by
      rw [← Finset.sum_subset (s₁ := {p₁.2, p₂.2}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hc]
      · intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        exact hcol0 j hj.1 hj.2 p₁.1
    have hs2 : ∑ j : Fin m, β (p₁.1, j) = 1 := by
      rw [Finset.sum_eq_single p₁.2]
      · have hne : p₂ ≠ (p₁.1, p₁.2) := fun h ↦ hr (Prod.ext_iff.mp h).1.symm
        simp [β, hne]
      · intro j _ hj
        have h1 : p₁ ≠ (p₁.1, j) := fun h ↦ hj (Prod.ext_iff.mp h).2.symm
        have h2 : p₂ ≠ (p₁.1, j) := fun h ↦ hr (Prod.ext_iff.mp h).1.symm
        simp [β, h1, h2]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    linarith [hrow p₁.1, hs1, hs2]
  have hsum_row2 : γ (p₂.1, p₁.2) + γ (p₂.1, p₂.2) = 1 := by
    have hs1 : ∑ j : Fin m, γ (p₂.1, j) = γ (p₂.1, p₁.2) + γ (p₂.1, p₂.2) := by
      rw [← Finset.sum_subset (s₁ := {p₁.2, p₂.2}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hc]
      · intro j _ hj
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
        exact hcol0 j hj.1 hj.2 p₂.1
    have hs2 : ∑ j : Fin m, β (p₂.1, j) = 1 := by
      rw [Finset.sum_eq_single p₂.2]
      · have hne : p₁ ≠ (p₂.1, p₂.2) := fun h ↦ hr (Prod.ext_iff.mp h).1
        simp [β, hne]
      · intro j _ hj
        have h1 : p₁ ≠ (p₂.1, j) := fun h ↦ hr (Prod.ext_iff.mp h).1
        have h2 : p₂ ≠ (p₂.1, j) := fun h ↦ hj (Prod.ext_iff.mp h).2.symm
        simp [β, h1, h2]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    linarith [hrow p₂.1, hs1, hs2]
  have hsum_col1 : γ (p₁.1, p₁.2) + γ (p₂.1, p₁.2) = 1 := by
    have hs1 : ∑ i : Fin n, γ (i, p₁.2) = γ (p₁.1, p₁.2) + γ (p₂.1, p₁.2) := by
      rw [← Finset.sum_subset (s₁ := {p₁.1, p₂.1}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hr]
      · intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        exact hrow0 i hi.1 hi.2 p₁.2
    have hs2 : ∑ i : Fin n, β (i, p₁.2) = 1 := by
      rw [Finset.sum_eq_single p₁.1]
      · have hne : p₂ ≠ (p₁.1, p₁.2) := fun h ↦ hr (Prod.ext_iff.mp h).1.symm
        simp [β, hne]
      · intro i _ hi
        have h1 : p₁ ≠ (i, p₁.2) := fun h ↦ hi (Prod.ext_iff.mp h).1.symm
        have h2 : p₂ ≠ (i, p₁.2) := fun h ↦ hc (Prod.ext_iff.mp h).2.symm
        simp [β, h1, h2]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    linarith [hcol p₁.2, hs1, hs2]
  by_cases h11 : γ (p₁.1, p₁.2) = 1
  · left
    ext ⟨i, j⟩
    by_cases hi1 : i = p₁.1
    · subst hi1
      by_cases hj1 : j = p₁.2
      · subst hj1
        have hne : p₂ ≠ (p₁.1, p₁.2) := fun h ↦ hr (Prod.ext_iff.mp h).1.symm
        simp [β, hne, h11]
      · by_cases hj2 : j = p₂.2
        · subst hj2
          have h1 : p₁ ≠ (p₁.1, p₂.2) := fun h ↦ hc (Prod.ext_iff.mp h).2
          have h2 : p₂ ≠ (p₁.1, p₂.2) := fun h ↦ hr (Prod.ext_iff.mp h).1.symm
          simp only [β, Finsupp.add_apply, Finsupp.single_apply, h1, h2, ↓reduceIte, add_zero]
          omega
        · rw [hcol0 j hj1 hj2 p₁.1]
          have h1 : p₁ ≠ (p₁.1, j) := fun h ↦ hj1 (Prod.ext_iff.mp h).2.symm
          have h2 : p₂ ≠ (p₁.1, j) := fun h ↦ hj2 (Prod.ext_iff.mp h).2.symm
          simp [β, h1, h2]
    · by_cases hi2 : i = p₂.1
      · subst hi2
        by_cases hj1 : j = p₁.2
        · subst hj1
          have h1 : p₁ ≠ (p₂.1, p₁.2) := fun h ↦ hr (Prod.ext_iff.mp h).1
          have h2 : p₂ ≠ (p₂.1, p₁.2) := fun h ↦ hc (Prod.ext_iff.mp h).2.symm
          simp only [β, Finsupp.add_apply, Finsupp.single_apply, h1, h2, ↓reduceIte, add_zero]
          omega
        · by_cases hj2 : j = p₂.2
          · subst hj2
            have h1 : p₁ ≠ (p₂.1, p₂.2) := fun h ↦ hr (Prod.ext_iff.mp h).1
            simp only [β, Finsupp.add_apply, Finsupp.single_apply, h1, ↓reduceIte, zero_add]
            omega
          · rw [hcol0 j hj1 hj2 p₂.1]
            have h1 : p₁ ≠ (p₂.1, j) := fun h ↦ hj1 (Prod.ext_iff.mp h).2.symm
            have h2 : p₂ ≠ (p₂.1, j) := fun h ↦ hj2 (Prod.ext_iff.mp h).2.symm
            simp [β, h1, h2]
      · rw [hrow0 i hi1 hi2 j]
        have h1 : p₁ ≠ (i, j) := fun h ↦ hi1 (Prod.ext_iff.mp h).1.symm
        have h2 : p₂ ≠ (i, j) := fun h ↦ hi2 (Prod.ext_iff.mp h).1.symm
        simp [β, h1, h2]
  · have h11_0 : γ (p₁.1, p₁.2) = 0 := by omega
    right
    ext ⟨i, j⟩
    by_cases hi1 : i = p₁.1
    · subst hi1
      by_cases hj1 : j = p₁.2
      · subst hj1
        have h1 : (p₁.1, p₂.2) ≠ (p₁.1, p₁.2) := fun h ↦ hc (Prod.ext_iff.mp h).2.symm
        have h2 : (p₂.1, p₁.2) ≠ (p₁.1, p₁.2) := fun h ↦ hr (Prod.ext_iff.mp h).1.symm
        simp [h1, h2, h11_0]
      · by_cases hj2 : j = p₂.2
        · subst hj2
          have h2 : (p₂.1, p₁.2) ≠ (p₁.1, p₂.2) := fun h ↦ hr (Prod.ext_iff.mp h).1.symm
          simp only [Finsupp.add_apply, Finsupp.single_apply, h2, ↓reduceIte, add_zero]
          omega
        · rw [hcol0 j hj1 hj2 p₁.1]
          have h1 : (p₁.1, p₂.2) ≠ (p₁.1, j) := fun h ↦ hj2 (Prod.ext_iff.mp h).2.symm
          have h2 : (p₂.1, p₁.2) ≠ (p₁.1, j) := fun h ↦ hj1 (Prod.ext_iff.mp h).2.symm
          simp [h1, h2]
    · by_cases hi2 : i = p₂.1
      · subst hi2
        by_cases hj1 : j = p₁.2
        · subst hj1
          have h1 : (p₁.1, p₂.2) ≠ (p₂.1, p₁.2) := fun h ↦ hr (Prod.ext_iff.mp h).1
          simp only [Finsupp.add_apply, Finsupp.single_apply, h1, ↓reduceIte, zero_add]
          omega
        · by_cases hj2 : j = p₂.2
          · subst hj2
            have h1 : (p₁.1, p₂.2) ≠ (p₂.1, p₂.2) := fun h ↦ hr (Prod.ext_iff.mp h).1
            have h2 : (p₂.1, p₁.2) ≠ (p₂.1, p₂.2) := fun h ↦ hc (Prod.ext_iff.mp h).2
            simp only [Finsupp.add_apply, Finsupp.single_apply, h1, h2, ↓reduceIte, add_zero]
            omega
          · rw [hcol0 j hj1 hj2 p₂.1]
            have h1 : (p₁.1, p₂.2) ≠ (p₂.1, j) := fun h ↦ hj2 (Prod.ext_iff.mp h).2.symm
            have h2 : (p₂.1, p₁.2) ≠ (p₂.1, j) := fun h ↦ hj1 (Prod.ext_iff.mp h).2.symm
            simp [h1, h2]
      · rw [hrow0 i hi1 hi2 j]
        have h1 : (p₁.1, p₂.2) ≠ (i, j) := fun h ↦ hi1 (Prod.ext_iff.mp h).1.symm
        have h2 : (p₂.1, p₁.2) ≠ (i, j) := fun h ↦ hi2 (Prod.ext_iff.mp h).1.symm
        simp [h1, h2]

private lemma degree_three_eq_sum_three_singles {n m : ℕ} {α : Fin n × Fin m →₀ ℕ}
    (hdeg : α.degree = 3) :
    ∃ p₁ p₂ p₃ : Fin n × Fin m,
      α = Finsupp.single p₁ 1 + Finsupp.single p₂ 1 + Finsupp.single p₃ 1 := by
  classical
  let q : TallyMatrix 3 n m := {
    toFun := fun i j ↦ α (i, j)
    sum_eq := by
      rw [← Fintype.sum_prod_type' (f := fun i j ↦ α (i, j)), ← hdeg,
        Finsupp.degree_eq_weight_one, Finsupp.weight_apply,
        Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      simp
  }
  rcases exists_seq_seqToTally q with ⟨seq, hseq⟩
  refine ⟨seq 0, seq 1, seq 2, ?_⟩
  ext ⟨i, j⟩
  have h1 := congrArg (fun t : TallyMatrix 3 n m ↦ t.toFun i j) hseq
  simp only [seqToTally_toFun, q] at h1
  rw [← h1, Finset.card_filter, Fin.sum_univ_three]
  simp only [Finsupp.add_apply, Finsupp.single_apply]

private lemma support_deg3_pairwise_distinct_rows_cols {n m : ℕ}
    {P : MvPolynomial (Fin n × Fin m) ℝ}
    (hHom : P.IsHomogeneous 3)
    (hpd : ∀ p : Fin n × Fin m,
      MvPolynomial.segreHom ℝ (Fin n) (Fin m) (MvPolynomial.pderiv p P) = 0)
    {α : Fin n × Fin m →₀ ℕ} (hα : α ∈ P.support) :
    ∃ p₁ p₂ p₃ : Fin n × Fin m,
      α = Finsupp.single p₁ 1 + Finsupp.single p₂ 1 + Finsupp.single p₃ 1 ∧
      p₁.1 ≠ p₂.1 ∧ p₁.1 ≠ p₃.1 ∧ p₂.1 ≠ p₃.1 ∧
      p₁.2 ≠ p₂.2 ∧ p₁.2 ≠ p₃.2 ∧ p₂.2 ≠ p₃.2 := by
  classical
  have hdeg : α.degree = 3 := by
    rw [Finsupp.degree_eq_weight_one]
    exact hHom (MvPolynomial.mem_support_iff.mp hα)
  rcases degree_three_eq_sum_three_singles hdeg with ⟨p₁, p₂, p₃, hαeq⟩
  have hnot_same :
      ∀ (a b c : Fin n × Fin m),
        α = Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1 →
        a.1 ≠ b.1 ∧ a.2 ≠ b.2 := by
    intro a b c habc
    by_contra h
    have hrc : a.1 = b.1 ∨ a.2 = b.2 := by tauto
    set β := Finsupp.single a 1 + Finsupp.single b 1
    set μ := Finsupp.linearCombination ℕ MvPolynomial.segreExponent β
    have h0 : (MvPolynomial.segreHom ℝ (Fin n) (Fin m) (MvPolynomial.pderiv c P)).coeff μ = 0 := by
      rw [hpd c]; simp
    rw [coeff_segreHom] at h0
    have hβ_mem : β ∈ (MvPolynomial.pderiv c P).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv, ← habc]
      have hne : P.coeff α ≠ 0 := MvPolynomial.mem_support_iff.mp hα
      have hpos : ((β c : ℝ) + 1) ≠ 0 := by positivity
      exact mul_ne_zero hne hpos
    have hsum :
        (∑ γ ∈ (MvPolynomial.pderiv c P).support,
          if Finsupp.linearCombination ℕ MvPolynomial.segreExponent γ = μ then
            (MvPolynomial.pderiv c P).coeff γ
          else 0) = (MvPolynomial.pderiv c P).coeff β := by
      rw [Finset.sum_eq_single β]
      · simp [μ]
      · intro γ _ hne
        split_ifs with hL
        · exact absurd (fiber_segreExponent_deg2_same_row_or_col hrc hL) hne
        · rfl
      · intro hnot; exact absurd hβ_mem hnot
    rw [hsum] at h0
    exact (MvPolynomial.mem_support_iff.mp hβ_mem) h0
  have h12 := hnot_same p₁ p₂ p₃ hαeq
  have h13 := hnot_same p₁ p₃ p₂ (by rw [hαeq]; abel)
  have h23 := hnot_same p₂ p₃ p₁ (by rw [hαeq]; abel)
  exact ⟨p₁, p₂, p₃, hαeq, h12.1, h13.1, h23.1, h12.2, h13.2, h23.2⟩

private lemma eval_on_three_point_pmf {n m : ℕ}
    {P : MvPolynomial (Fin n × Fin m) ℝ}
    (hHom : P.IsHomogeneous 3)
    (hpd : ∀ p : Fin n × Fin m,
      MvPolynomial.segreHom ℝ (Fin n) (Fin m) (MvPolynomial.pderiv p P) = 0)
    {q₁ q₂ q₃ : Fin n × Fin m} (h12 : q₁ ≠ q₂) (h13 : q₁ ≠ q₃) (h23 : q₂ ≠ q₃) :
    ∃ F : PMF (Fin n × Fin m),
      evalJointPoly P F =
        P.coeff (Finsupp.single q₁ 1 + Finsupp.single q₂ 1 + Finsupp.single q₃ 1) *
          (1 / 3 : ℝ) ^ 3 := by
  classical
  let S : Finset (Fin n × Fin m) := {q₁, q₂, q₃}
  have hScard : S.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h23]
    · simp [h12, h13]
  let M : Matrix (Fin n) (Fin m) ℝ := fun i j ↦ if (i, j) ∈ S then 1 / 3 else 0
  have hM : IsJointMatrix M := by
    rw [isJointMatrix_iff]
    refine ⟨fun i j ↦ by dsimp only [M]; split_ifs <;> positivity, ?_⟩
    rw [← Fintype.sum_prod_type' (f := fun i j ↦ M i j)]
    simp only [M, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hfilt : (Finset.univ.filter fun p : Fin n × Fin m ↦ p ∈ S) = S := by
      ext p; simp
    rw [hfilt, hScard]
    norm_num
  refine ⟨ofJointMatrix M hM, ?_⟩
  rw [evalJointPoly_def, jointMatrix_ofJointMatrix, MvPolynomial.eval_eq']
  set target := Finsupp.single q₁ 1 + Finsupp.single q₂ 1 + Finsupp.single q₃ 1
  have htarget_eval :
      (∏ p ∈ target.support, (M p.1 p.2) ^ target p) = (1 / 3 : ℝ) ^ 3 := by
    have htsupp : target.support = S := by
      ext p
      simp only [target, S, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro h
        by_contra hnot
        simp only [not_or] at hnot
        simp [Ne.symm hnot.1, Ne.symm hnot.2.1, Ne.symm hnot.2.2] at h
      · rintro (rfl | rfl | rfl) <;> simp
    rw [htsupp]
    have hval : ∀ p ∈ S, (M p.1 p.2) ^ target p = (1 / 3 : ℝ) := by
      intro p hp
      have ht1 : target p = 1 := by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl <;>
          simp [target, h12, h13, h23, h12.symm, h13.symm, h23.symm]
      simp [M, hp, ht1]
    rw [Finset.prod_congr rfl hval, Finset.prod_const, hScard]
  have hterm :
      ∀ γ ∈ P.support,
        P.coeff γ * (∏ p : Fin n × Fin m, (M p.1 p.2) ^ γ p) =
          if γ = target then P.coeff target * (1 / 3 : ℝ) ^ 3 else 0 := by
    intro γ hγ
    have hprod_supp :
        (∏ p : Fin n × Fin m, (M p.1 p.2) ^ γ p) =
          ∏ p ∈ γ.support, (M p.1 p.2) ^ γ p := by
      rw [← Finset.prod_subset (Finset.subset_univ γ.support)]
      intro p _ hp
      rw [Finsupp.notMem_support_iff.mp hp, pow_zero]
    rw [hprod_supp]
    by_cases hγt : γ = target
    · subst hγt
      simp [htarget_eval]
    · simp only [hγt, ↓reduceIte]
      rcases support_deg3_pairwise_distinct_rows_cols hHom hpd hγ with
        ⟨r₁, r₂, r₃, hγeq, hr12, hr13, hr23, _, _, _⟩
      have hne12 : r₁ ≠ r₂ := fun h ↦ hr12 (Prod.ext_iff.mp h).1
      have hne13 : r₁ ≠ r₃ := fun h ↦ hr13 (Prod.ext_iff.mp h).1
      have hne23 : r₂ ≠ r₃ := fun h ↦ hr23 (Prod.ext_iff.mp h).1
      have hγsupp : γ.support = {r₁, r₂, r₃} := by
        ext p
        simp only [hγeq, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro h
          by_contra hnot
          simp only [not_or] at hnot
          simp [Ne.symm hnot.1, Ne.symm hnot.2.1, Ne.symm hnot.2.2] at h
        · rintro (rfl | rfl | rfl) <;> simp
      have hγcard : γ.support.card = 3 := by
        rw [hγsupp, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_singleton]
        · simp [hne23]
        · simp [hne12, hne13]
      have hnot_sub : ¬ γ.support ⊆ S := by
        intro hsub
        have heq_supp : γ.support = S := Finset.eq_of_subset_of_card_le hsub (by omega)
        apply hγt
        ext p
        by_cases hp : p ∈ S
        · have hpγ : p ∈ γ.support := heq_supp.symm ▸ hp
          rw [hγsupp] at hpγ
          have hγp : γ p = 1 := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hpγ
            rcases hpγ with rfl | rfl | rfl <;>
              simp [hγeq, hne12, hne13, hne23, hne12.symm, hne13.symm, hne23.symm]
          have htp : target p = 1 := by
            simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl | rfl <;>
              simp [target, h12, h13, h23, h12.symm, h13.symm, h23.symm]
          rw [hγp, htp]
        · have hpγ : p ∉ γ.support := by rwa [heq_supp]
          have hγ0 : γ p = 0 := Finsupp.notMem_support_iff.mp hpγ
          have ht0 : target p = 0 := by
            simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
            simp [target, Ne.symm hp.1, Ne.symm hp.2.1, Ne.symm hp.2.2]
          rw [hγ0, ht0]
      rw [Finset.not_subset] at hnot_sub
      rcases hnot_sub with ⟨p₀, hp₀γ, hp₀S⟩
      have hprod0 : (∏ p ∈ γ.support, (M p.1 p.2) ^ γ p) = 0 := by
        refine Finset.prod_eq_zero hp₀γ ?_
        have hpos : γ p₀ ≠ 0 := Finsupp.mem_support_iff.mp hp₀γ
        simp [M, hp₀S, zero_pow hpos]
      rw [hprod0, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · have h0 : P.coeff target = 0 := MvPolynomial.notMem_support_iff.mp hmem
    simp [h0]

/-- General `(n, m)` impossibility theorem for `k ≤ 3` samples under nonnegativity and vanishing
on independent play (stronger hypothesis form of `Theorem 14`). -/
theorem trivial_of_le_three_samples_of_nonneg_independent {n m k : ℕ} (hk : k ≤ 3)
    (G : PMF (Fin n × Fin m) → ℝ)
    (hNonneg : ∀ F : PMF (Fin n × Fin m), 0 ≤ G F)
    (hInd : ∀ F : PMF (Fin n × Fin m), IsIndependentPlay F → G F = 0)
    (hEst : ∃ g : (Fin k → Fin n × Fin m) → ℝ, IsUnbiasedEstimator g G) :
    ∀ F : PMF (Fin n × Fin m), G F = 0 := by
  classical
  by_cases hnm : n = 0 ∨ m = 0
  · intro F
    exfalso
    have hsum := sum_jointMatrix F
    rcases hnm with rfl | rfl <;> simp at hsum
  · push Not at hnm
    have : NeZero n := ⟨hnm.1⟩
    have : NeZero m := ⟨hnm.2⟩
    rcases (exists_unbiasedEstimator_iff_exists_mvPolynomial G).mp hEst with ⟨P₀, hdeg, hGP₀⟩
    let P := homogenizeTo 3 P₀
    have hHom : P.IsHomogeneous 3 := homogenizeTo_isHomogeneous (hdeg.trans hk)
    have hGP : ∀ F : PMF (Fin n × Fin m), G F = evalJointPoly P F := fun F ↦ by
      rw [hGP₀ F, evalJointPoly_homogenizeTo]
    have hPNonneg : ∀ F, 0 ≤ evalJointPoly P F := fun F ↦ by rw [← hGP F]; exact hNonneg F
    have hPInd : ∀ F, IsIndependentPlay F → evalJointPoly P F = 0 :=
      fun F hF ↦ by rw [← hGP F]; exact hInd F hF
    have hpd : ∀ p : Fin n × Fin m,
        MvPolynomial.segreHom ℝ (Fin n) (Fin m) (MvPolynomial.pderiv p P) = 0 :=
      fun p ↦ segreHom_pderiv_eq_zero_of_homogeneous_nonneg hHom hPNonneg hPInd p
    have hP0 : P = 0 := by
      by_contra hne
      have hsupp : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hne
      rcases hsupp with ⟨α, hα⟩
      rcases support_deg3_pairwise_distinct_rows_cols hHom hpd hα with
        ⟨p₁, p₂, p₃, hαeq, hr12, hr13, hr23, hc12, hc13, hc23⟩
      set β := Finsupp.single p₁ 1 + Finsupp.single p₂ 1
      set β' := Finsupp.single (p₁.1, p₂.2) 1 + Finsupp.single (p₂.1, p₁.2) 1
      set α' := β' + Finsupp.single p₃ 1
      have hβne : β ≠ β' := by
        intro heq
        have h1 := congrArg (fun f : Fin n × Fin m →₀ ℕ ↦ f p₁) heq
        have h12 : p₂ ≠ p₁ := fun h ↦ hr12 (Prod.ext_iff.mp h).1.symm
        have h13' : (p₁.1, p₂.2) ≠ p₁ := fun h ↦ hc12 (Prod.ext_iff.mp h).2.symm
        have h14' : (p₂.1, p₁.2) ≠ p₁ := fun h ↦ hr12 (Prod.ext_iff.mp h).1.symm
        simp [β, β', h12, h13', h14'] at h1
      set μ := Finsupp.linearCombination ℕ MvPolynomial.segreExponent β
      have hμ' : Finsupp.linearCombination ℕ MvPolynomial.segreExponent β' = μ := by
        rw [MvPolynomial.linearCombination_segreExponent_eq_iff_sum]
        constructor
        · intro i
          simp only [β, β', Finsupp.add_apply, Finsupp.single_apply, Finset.sum_add_distrib]
          have hs : ∀ (a : Fin n) (b : Fin m),
              (∑ j : Fin m, if (a, b) = (i, j) then (1 : ℕ) else 0) = if a = i then 1 else 0 := by
            intro a b
            by_cases hai : a = i
            · subst hai
              rw [Finset.sum_eq_single b]
              · simp
              · intro j _ hj; simp [Ne.symm hj]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · simp [hai]
          rw [hs p₁.1 p₁.2, hs p₂.1 p₂.2, hs p₁.1 p₂.2, hs p₂.1 p₁.2]
        · intro j
          simp only [β, β', Finsupp.add_apply, Finsupp.single_apply, Finset.sum_add_distrib]
          have hs : ∀ (a : Fin n) (b : Fin m),
              (∑ i : Fin n, if (a, b) = (i, j) then (1 : ℕ) else 0) = if b = j then 1 else 0 := by
            intro a b
            by_cases hbj : b = j
            · subst hbj
              rw [Finset.sum_eq_single a]
              · simp
              · intro i _ hi; simp [Ne.symm hi]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · simp [hbj]
          rw [hs p₁.1 p₁.2, hs p₂.1 p₂.2, hs p₁.1 p₂.2, hs p₂.1 p₁.2, add_comm]
      have h0 :
          (MvPolynomial.segreHom ℝ (Fin n) (Fin m) (MvPolynomial.pderiv p₃ P)).coeff μ = 0 := by
        rw [hpd p₃]; simp
      rw [coeff_segreHom] at h0
      have hsum2 :
          (∑ γ ∈ (MvPolynomial.pderiv p₃ P).support,
            if Finsupp.linearCombination ℕ MvPolynomial.segreExponent γ = μ then
              (MvPolynomial.pderiv p₃ P).coeff γ
            else 0) =
          (MvPolynomial.pderiv p₃ P).coeff β + (MvPolynomial.pderiv p₃ P).coeff β' := by
        let S₂ : Finset (Fin n × Fin m →₀ ℕ) := {β, β'}
        have hsub :
            (∑ γ ∈ (MvPolynomial.pderiv p₃ P).support,
              if Finsupp.linearCombination ℕ MvPolynomial.segreExponent γ = μ then
                (MvPolynomial.pderiv p₃ P).coeff γ
              else 0) =
            ∑ γ ∈ (MvPolynomial.pderiv p₃ P).support ∪ S₂,
              if Finsupp.linearCombination ℕ MvPolynomial.segreExponent γ = μ then
                (MvPolynomial.pderiv p₃ P).coeff γ
              else 0 := by
          refine Finset.sum_subset Finset.subset_union_left fun γ _ hnot ↦ ?_
          rw [MvPolynomial.notMem_support_iff.mp hnot]
          simp
        rw [hsub, ← Finset.sum_subset Finset.subset_union_right]
        · rw [Finset.sum_pair hβne]
          simp [μ, hμ']
        · intro γ _ hnot
          simp only [S₂, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          split_ifs with hL
          · rcases fiber_segreExponent_deg2_distinct hr12 hc12 hL with rfl | rfl
            · exact absurd rfl hnot.1
            · exact absurd rfl hnot.2
          · rfl
      rw [hsum2, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv] at h0
      have hβp3 : β p₃ = 0 := by
        have h1 : p₁ ≠ p₃ := fun h ↦ hr13 (Prod.ext_iff.mp h).1
        have h2 : p₂ ≠ p₃ := fun h ↦ hr23 (Prod.ext_iff.mp h).1
        simp [β, h1, h2]
      have hβ'p3 : β' p₃ = 0 := by
        have h1 : (p₁.1, p₂.2) ≠ p₃ := fun h ↦ hr13 (Prod.ext_iff.mp h).1
        have h2 : (p₂.1, p₁.2) ≠ p₃ := fun h ↦ hr23 (Prod.ext_iff.mp h).1
        simp [β', h1, h2]
      rw [hβp3, hβ'p3, ← hαeq] at h0
      have hrel : P.coeff α + P.coeff α' = 0 := by
        simpa [α'] using h0
      have hp12 : p₁ ≠ p₂ := fun h ↦ hr12 (Prod.ext_iff.mp h).1
      have hp13 : p₁ ≠ p₃ := fun h ↦ hr13 (Prod.ext_iff.mp h).1
      have hp23 : p₂ ≠ p₃ := fun h ↦ hr23 (Prod.ext_iff.mp h).1
      rcases eval_on_three_point_pmf hHom hpd hp12 hp13 hp23 with ⟨Fα, hFα⟩
      have hα_ge : 0 ≤ P.coeff α := by
        have hnon := hPNonneg Fα
        rw [hFα, ← hαeq] at hnon
        exact nonneg_of_mul_nonneg_left hnon (by positivity)
      have hq12 : (p₁.1, p₂.2) ≠ (p₂.1, p₁.2) := fun h ↦ hr12 (Prod.ext_iff.mp h).1
      have hq13 : (p₁.1, p₂.2) ≠ p₃ := fun h ↦ hr13 (Prod.ext_iff.mp h).1
      have hq23 : (p₂.1, p₁.2) ≠ p₃ := fun h ↦ hr23 (Prod.ext_iff.mp h).1
      rcases eval_on_three_point_pmf hHom hpd hq12 hq13 hq23 with ⟨Fα', hFα'⟩
      have hα'_ge : 0 ≤ P.coeff α' := by
        have hnon := hPNonneg Fα'
        rw [hFα'] at hnon
        exact nonneg_of_mul_nonneg_left hnon (by positivity)
      have hα0 : P.coeff α = 0 := by linarith
      exact (MvPolynomial.mem_support_iff.mp hα) hα0
    intro F
    rw [hGP F, hP0, evalJointPoly_zero]

/-- Three or fewer samples imply trivial mutual information on any $n \times m$ action space. -/
theorem trivial_of_le_three_samples {n m k : ℕ} (hk : k ≤ 3)
    (G : PMF (Fin n × Fin m) → ℝ) (hMI : IsMutualInformation G)
    (hEst : ∃ g : (Fin k → Fin n × Fin m) → ℝ, IsUnbiasedEstimator g G) :
    ∀ F : PMF (Fin n × Fin m), G F = 0 :=
  trivial_of_le_three_samples_of_nonneg_independent hk G hMI.nonneg
    ((isMutualInformation_iff G).mp hMI).2.2 hEst

end ThreeOrFewerSamples

/-! ### Theorem 4: Uniqueness of DMI for Four or Five Samples on `2 × 2` -/

section DMIUniqueness

/-- The $2 \times 2$ uniform diagonal joint distribution $\mathrm{diag}(1/2, 1/2)$. -/
def diagUniformTwo : PMF (Fin 2 × Fin 2) :=
  ofJointMatrix !![1 / 2, 0; 0, 1 / 2] (by
    rw [isJointMatrix_iff]
    refine ⟨fun i j ↦ ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num
    · simp [Fin.sum_univ_two]; norm_num)

/-- The $2 \times 2$ uniform anti-diagonal joint distribution. -/
def antiDiagUniformTwo : PMF (Fin 2 × Fin 2) :=
  ofJointMatrix !![0, 1 / 2; 1 / 2, 0] (by
    rw [isJointMatrix_iff]
    refine ⟨fun i j ↦ ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num
    · simp [Fin.sum_univ_two]; norm_num)

@[simp]
lemma jointMatrix_diagUniformTwo :
    jointMatrix diagUniformTwo = !![(1 / 2 : ℝ), 0; 0, 1 / 2] :=
  jointMatrix_ofJointMatrix _ _

@[simp]
lemma jointMatrix_antiDiagUniformTwo :
    jointMatrix antiDiagUniformTwo = !![(0 : ℝ), 1 / 2; 1 / 2, 0] :=
  jointMatrix_ofJointMatrix _ _

lemma isDiagonalDist_diagUniformTwo : IsDiagonalDist diagUniformTwo := by
  rw [isDiagonalDist_iff_jointMatrix, jointMatrix_diagUniformTwo]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

@[simp]
lemma dmiNormalized_diagUniformTwo : dmiNormalized diagUniformTwo = 1 := by
  rw [dmiNormalized_def, dmi_def, jointMatrix_diagUniformTwo, Matrix.det_fin_two]
  norm_num

@[simp]
lemma dmiNormalized_antiDiagUniformTwo : dmiNormalized antiDiagUniformTwo = 1 := by
  rw [dmiNormalized_def, dmi_def, jointMatrix_antiDiagUniformTwo, Matrix.det_fin_two]
  norm_num

/-- Characterization of the maximizers of unit-normalized binary DMI
(`arxiv-main.tex:396-405`): `dmiNormalized F = 1` holds if and only if `F` is either the uniform
diagonal distribution or the uniform anti-diagonal distribution. -/
theorem dmiNormalized_eq_one_iff (F : PMF (Fin 2 × Fin 2)) :
    dmiNormalized F = 1 ↔ F = diagUniformTwo ∨ F = antiDiagUniformTwo := by
  constructor
  · intro h
    rw [dmiNormalized_def, dmi_def, Matrix.det_fin_two] at h
    set a := jointMatrix F 0 0
    set b := jointMatrix F 0 1
    set c := jointMatrix F 1 0
    set d := jointMatrix F 1 1
    have ha : 0 ≤ a := jointMatrix_nonneg F 0 0
    have hb : 0 ≤ b := jointMatrix_nonneg F 0 1
    have hc : 0 ≤ c := jointMatrix_nonneg F 1 0
    have hd : 0 ≤ d := jointMatrix_nonneg F 1 1
    have hsum : a + b + c + d = 1 := by
      simpa [Fin.sum_univ_two, a, b, c, d, add_assoc] using sum_jointMatrix F
    have hsq : (4 * (a * d - b * c)) ^ 2 = 1 := by linarith
    rcases sq_eq_one_iff.mp hsq with hpos | hneg
    · left
      have hid : (a - d) ^ 2 + 4 * (b * c) + 2 * (a + d) * (b + c) + (b + c) ^ 2 = 0 := by
        nlinarith
      have hbc0 : b + c = 0 := by
        have h1 : 0 ≤ (a - d) ^ 2 := sq_nonneg _
        have h2 : 0 ≤ 4 * (b * c) := by positivity
        have h3 : 0 ≤ 2 * (a + d) * (b + c) := by positivity
        nlinarith [sq_nonneg (b + c)]
      have had0 : a - d = 0 := by
        have h2 : 0 ≤ 4 * (b * c) := by positivity
        have h3 : 0 ≤ 2 * (a + d) * (b + c) := by positivity
        have h4 : 0 ≤ (b + c) ^ 2 := sq_nonneg _
        nlinarith [sq_nonneg (a - d)]
      have hb0 : b = 0 := by linarith
      have hc0 : c = 0 := by linarith
      have ha_eq : a = 1 / 2 := by linarith
      have hd_eq : d = 1 / 2 := by linarith
      apply jointMatrix_injective
      ext i j
      rw [jointMatrix_diagUniformTwo]
      fin_cases i <;> fin_cases j <;> simp [a, b, c, d] at ha_eq hb0 hc0 hd_eq ⊢ <;> linarith
    · right
      have hid : (b - c) ^ 2 + 4 * (a * d) + 2 * (a + d) * (b + c) + (a + d) ^ 2 = 0 := by
        nlinarith
      have had0 : a + d = 0 := by
        have h1 : 0 ≤ (b - c) ^ 2 := sq_nonneg _
        have h2 : 0 ≤ 4 * (a * d) := by positivity
        have h3 : 0 ≤ 2 * (a + d) * (b + c) := by positivity
        nlinarith [sq_nonneg (a + d)]
      have hbc0 : b - c = 0 := by
        have h2 : 0 ≤ 4 * (a * d) := by positivity
        have h3 : 0 ≤ 2 * (a + d) * (b + c) := by positivity
        have h4 : 0 ≤ (a + d) ^ 2 := sq_nonneg _
        nlinarith [sq_nonneg (b - c)]
      have ha0 : a = 0 := by linarith
      have hd0 : d = 0 := by linarith
      have hb_eq : b = 1 / 2 := by linarith
      have hc_eq : c = 1 / 2 := by linarith
      apply jointMatrix_injective
      ext i j
      rw [jointMatrix_antiDiagUniformTwo]
      fin_cases i <;> fin_cases j <;> simp [a, b, c, d] at ha0 hb_eq hc_eq hd0 ⊢ <;> linarith
  · rintro (rfl | rfl)
    · exact dmiNormalized_diagUniformTwo
    · exact dmiNormalized_antiDiagUniformTwo

private lemma isHomogeneous_one_eq_linear {σ : Type*} [Fintype σ] {Q : MvPolynomial σ ℝ}
    (hQ : Q.IsHomogeneous 1) :
    Q = ∑ p : σ, MvPolynomial.C (Q.coeff (Finsupp.single p 1)) * MvPolynomial.X p := by
  classical
  ext d
  rw [MvPolynomial.coeff_sum]
  by_cases hdeg : d.degree = 1
  · have hex : ∃ p₀ : σ, d = Finsupp.single p₀ 1 := by
      have hsupp : d.support.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at h
        subst h
        simp at hdeg
      rcases hsupp with ⟨p₀, hp₀⟩
      refine ⟨p₀, ?_⟩
      have hpos : 1 ≤ d p₀ := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp₀)
      have hsum : ∑ p : σ, d p = 1 := by
        rw [← hdeg, Finsupp.degree_eq_weight_one, Finsupp.weight_apply,
          Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
        simp
      have hle : d p₀ ≤ ∑ p : σ, d p :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p₀)
      have hdp0 : d p₀ = 1 := by omega
      ext p
      by_cases hp : p = p₀
      · subst hp; simp [hdp0]
      · have hother : d p + d p₀ ≤ ∑ q : σ, d q := by
          have hpair : ∑ q ∈ ({p, p₀} : Finset σ), d q ≤ ∑ q : σ, d q :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
          rwa [Finset.sum_pair hp] at hpair
        have h0 : d p = 0 := by omega
        simp [Ne.symm hp, h0]
    rcases hex with ⟨p₀, rfl⟩
    rw [Finset.sum_eq_single p₀]
    · simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
    · intro p _ hp
      have hne : Finsupp.single p 1 ≠ Finsupp.single p₀ 1 := by
        intro heq
        exact hp (Finsupp.single_left_injective (by norm_num : (1 : ℕ) ≠ 0) heq)
      simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [hQ.coeff_eq_zero hdeg]
    symm
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hne : Finsupp.single p 1 ≠ d := by
      intro h
      apply hdeg
      rw [← h, Finsupp.degree_single]
    simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, hne]

/-- Uniqueness of Determinant Mutual Information on $2 \times 2$ for $4$ or $5$ samples: any
mutual information on `Fin 2 × Fin 2` with a `4`- or `5`-sample
unbiased estimator is a nonnegative scalar multiple of `dmiNormalized`. -/
theorem dmi_unique_of_four_or_five_samples {k : ℕ} (hk : k = 4 ∨ k = 5)
    (G : PMF (Fin 2 × Fin 2) → ℝ) (hMI : IsMutualInformation G)
    (hEst : ∃ g : (Fin k → Fin 2 × Fin 2) → ℝ, IsUnbiasedEstimator g G) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ F : PMF (Fin 2 × Fin 2), G F = c * dmiNormalized F := by
  rcases (exists_unbiasedEstimator_iff_exists_homogeneous_mvPolynomial G).mp hEst with
    ⟨P, hHom, hGP⟩
  have hPNonneg : ∀ F, 0 ≤ evalJointPoly P F := fun F ↦ by rw [← hGP F]; exact hMI.nonneg F
  have hPInd : ∀ F, IsIndependentPlay F → evalJointPoly P F = 0 := fun F hF ↦ by
    rw [← hGP F]; exact ((isMutualInformation_iff G).mp hMI).2.2 F hF
  rcases (divisible_by_det2Poly_sq_of_homogeneous hHom hPNonneg hPInd).2 with
    ⟨Q, hPQ, hQHom, _⟩
  rcases hk with rfl | rfl
  · have hQ0 : Q.IsHomogeneous 0 := hQHom (by decide)
    have hQC : Q = MvPolynomial.C (Q.coeff 0) := by
      rw [← MvPolynomial.homogeneousComponent_zero Q, MvPolynomial.homogeneousComponent_eq_self hQ0]
    refine ⟨Q.coeff 0 / 16, ?_, fun F ↦ ?_⟩
    · have hnon := hMI.nonneg diagUniformTwo
      rw [hGP diagUniformTwo, hPQ, hQC, evalJointPoly_mul, evalJointPoly_C, evalJointPoly_pow,
        evalJointPoly_det2Poly, jointMatrix_diagUniformTwo, Matrix.det_fin_two] at hnon
      norm_num at hnon
      linarith
    · rw [hGP F, hPQ]
      conv_lhs => rw [hQC]
      rw [evalJointPoly_mul, evalJointPoly_C, evalJointPoly_pow, evalJointPoly_det2Poly,
        dmiNormalized_def, dmi_def]
      ring
  · have hQ1 : Q.IsHomogeneous 1 := hQHom (by decide)
    have hQlin := isHomogeneous_one_eq_linear hQ1
    set a := Q.coeff (Finsupp.single (0, 0) 1)
    set b := Q.coeff (Finsupp.single (0, 1) 1)
    set c := Q.coeff (Finsupp.single (1, 0) 1)
    set d := Q.coeff (Finsupp.single (1, 1) 1)
    have hevalQ : ∀ F : PMF (Fin 2 × Fin 2),
        evalJointPoly Q F =
          a * jointMatrix F 0 0 + b * jointMatrix F 0 1 +
            c * jointMatrix F 1 0 + d * jointMatrix F 1 1 := by
      intro F
      conv_lhs => rw [hQlin]
      rw [evalJointPoly_sum]
      simp only [evalJointPoly_mul, evalJointPoly_C, evalJointPoly_X, Fintype.sum_prod_type,
        Fin.sum_univ_two, a, b, c, d]
      ring
    have hGF : ∀ F : PMF (Fin 2 × Fin 2),
        G F = (a * jointMatrix F 0 0 + b * jointMatrix F 0 1 +
          c * jointMatrix F 1 0 + d * jointMatrix F 1 1) * (jointMatrix F).det ^ 2 := by
      intro F
      rw [hGP F, hPQ, evalJointPoly_mul, evalJointPoly_pow, evalJointPoly_det2Poly, hevalQ F]
    let M₁ : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 4, 0; 0, 1 / 4]
    have hM₁ : IsJointMatrix M₁ := by
      rw [isJointMatrix_iff]
      refine ⟨fun i j ↦ ?_, ?_⟩
      · fin_cases i <;> fin_cases j <;> norm_num [M₁]
      · simp [Fin.sum_univ_two, M₁]; norm_num
    let F₁ : PMF (Fin 2 × Fin 2) := ofJointMatrix M₁ hM₁
    let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    let hS : IsColStochasticRect (σ.permMatrix ℝ) :=
      isColStochasticRect_iff_mem_colStochastic.mpr Matrix.permMatrix_mem_colStochastic
    let hT : IsRowStochasticRect (σ.permMatrix ℝ) :=
      isRowStochasticRect_iff_mem_rowStochastic.mpr Matrix.permMatrix_mem_rowStochastic
    have hMI' := (isMutualInformation_iff G).mp hMI
    have hMI1 : IsRowMutualInformation G := (isRowMutualInformation_iff G).mpr ⟨hMI'.1, hMI'.2.2⟩
    have hMI2 : IsColMutualInformation G := (isColMutualInformation_iff G).mpr hMI'.2
    have hrowEq : G (rowGarble (σ.permMatrix ℝ) hS F₁) = G F₁ :=
      hMI1.row_perm σ F₁
    have hcolEq : G (colGarble F₁ (σ.permMatrix ℝ) hT) = G F₁ :=
      hMI2.col_perm σ F₁
    have hbothEq : G (rowGarble (σ.permMatrix ℝ) hS (colGarble F₁ (σ.permMatrix ℝ) hT)) = G F₁ := by
      rw [hMI1.row_perm σ, hcolEq]
    have hmatF₁ : jointMatrix F₁ = M₁ := jointMatrix_ofJointMatrix M₁ hM₁
    have hmatRow : jointMatrix (rowGarble (σ.permMatrix ℝ) hS F₁) = !![0, 1 / 4; 3 / 4, 0] := by
      rw [jointMatrix_rowGarble, hmatF₁]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [M₁, σ, Matrix.mul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix, Equiv.toPEquiv]
    have hmatCol : jointMatrix (colGarble F₁ (σ.permMatrix ℝ) hT) = !![0, 3 / 4; 1 / 4, 0] := by
      rw [jointMatrix_colGarble, hmatF₁]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [M₁, σ, Matrix.mul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix, Equiv.toPEquiv]
    have hmatBoth :
        jointMatrix (rowGarble (σ.permMatrix ℝ) hS (colGarble F₁ (σ.permMatrix ℝ) hT)) =
          !![1 / 4, 0; 0, 3 / 4] := by
      rw [jointMatrix_rowGarble, hmatCol]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [σ, Matrix.mul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix, Equiv.toPEquiv]
    rw [hGF, hGF, hmatRow, hmatF₁, Matrix.det_fin_two, Matrix.det_fin_two] at hrowEq
    rw [hGF, hGF, hmatCol, hmatF₁, Matrix.det_fin_two, Matrix.det_fin_two] at hcolEq
    rw [hGF, hGF, hmatBoth, hmatF₁, Matrix.det_fin_two, Matrix.det_fin_two] at hbothEq
    simp only [M₁, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hrowEq hcolEq hbothEq
    have hab : b = a := by linarith
    have hac : c = a := by linarith
    have had : d = a := by linarith
    refine ⟨a / 16, ?_, fun F ↦ ?_⟩
    · have hnon := hMI1.nonneg diagUniformTwo
      rw [hGF diagUniformTwo, hab, hac, had, jointMatrix_diagUniformTwo, Matrix.det_fin_two] at hnon
      norm_num at hnon
      linarith
    · rw [hGF F, hab, hac, had, dmiNormalized_def, dmi_def]
      have hsum :
          jointMatrix F 0 0 + jointMatrix F 0 1 + jointMatrix F 1 0 + jointMatrix F 1 1 = 1 := by
        simpa [Fin.sum_univ_two, add_assoc] using sum_jointMatrix F
      have hlin :
          a * jointMatrix F 0 0 + a * jointMatrix F 0 1 +
            a * jointMatrix F 1 0 + a * jointMatrix F 1 1 = a := by
        linear_combination a * hsum
      rw [hlin]
      ring

/-- Corollary of `Theorem 15`: the unique unit-normalized mutual information on
`Fin 2 × Fin 2` with a `4`- or `5`-sample unbiased estimator is `dmiNormalized`. -/
theorem dmi_unique_unitNormalized_of_four_or_five_samples {k : ℕ} (hk : k = 4 ∨ k = 5)
    (G : PMF (Fin 2 × Fin 2) → ℝ) (hMI : IsMutualInformation G) (hUnit : IsUnitNormalized G)
    (hEst : ∃ g : (Fin k → Fin 2 × Fin 2) → ℝ, IsUnbiasedEstimator g G) :
    ∀ F : PMF (Fin 2 × Fin 2), G F = dmiNormalized F := by
  rcases dmi_unique_of_four_or_five_samples hk G hMI hEst with ⟨c, hc, hG⟩
  rw [isUnitNormalized_iff] at hUnit
  rcases hUnit with ⟨hle, D, _, hD⟩
  have hc_le : c ≤ 1 := by
    have h1 := hle diagUniformTwo
    rw [hG diagUniformTwo, dmiNormalized_diagUniformTwo, mul_one] at h1
    exact h1
  have hc_ge : 1 ≤ c := by
    have h1 := dmiNormalized_le_one D
    rw [hG D] at hD
    nlinarith
  have hc1 : c = 1 := le_antisymm hc_le hc_ge
  intro F
  rw [hG F, hc1, one_mul]

end DMIUniqueness

end

end Papers.arxiv_2608_16838
