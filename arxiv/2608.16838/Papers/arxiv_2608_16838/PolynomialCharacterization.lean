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
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.DeterminantalIdeal
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Nullstellensatz
public import PaperLib.RingTheory.SegreSubalgebra.Presentation
public import TauCeti.RingTheory.MvPolynomial.ZariskiClosure

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial Characterization of Fixed-Sample Mutual Informations

Section 3.1 and Appendix A.1 of Aznag, Bowers, Cummings, Hartline, vonAllmen, and Waggoner,
"Sample Complexity of Peer Prediction" (`arXiv:2608.16838v1`).

## Main declarations

* `evalJointPoly`, `sumAllX`, `homogenizeTo`: evaluation of multivariate polynomials on joint
  distribution matrices and simplex homogenization.
* `exists_unbiasedEstimator_iff_exists_homogeneous_mvPolynomial`,
  `exists_unbiasedEstimator_iff_exists_mvPolynomial`: fixed-sample unbiased estimators correspond
  to multivariate polynomials of degree at most `k`.
* `hilbert_nullstellensatz`: strong Hilbert Nullstellensatz.
* `minorPoly`, `zero_on_independent_mem_determinantalIdeal_of_homogeneous`,
  `independent_play_zero_iff_exists_mem_determinantalIdeal`,
  `independent_play_zero_characterization`: polynomials vanishing on independent play are linear
  combinations of $2 \times 2$ minors.
* `det2Poly`, `mem_determinantalIdeal_fin_two_iff_det2Poly_dvd`,
  `divisible_by_det2Poly_sq_of_homogeneous`, `divisible_by_det2Poly_sq`: nonnegative $2 \times 2$
  polynomials vanishing on independent play are divisible by $\det(F)^2$ (Lemma 2,
  `lma:mutual-informations-are-divisible-by-determinant-squared-of-joint-distribution-matrix`).

## Source correspondence

* `arxiv-main.tex`: Section 3.1.
* `app-fixed-sample-proofs.tex`: Appendix A.1.

All proofs rely solely on standard Lean axioms.
-/

noncomputable section

namespace Papers.arxiv_2608_16838

open scoped BigOperators Matrix
open MvPolynomial ProbabilityTheory

public section

/-! ### Polynomial Evaluation and Homogenization on the Joint Simplex -/

section EvalJointPoly

variable {n m : ℕ}

/-- Evaluate a multivariate polynomial in the `n × m` matrix entries at a joint distribution `F`.
-/
def evalJointPoly (P : MvPolynomial (Fin n × Fin m) ℝ) (F : PMF (Fin n × Fin m)) : ℝ :=
  MvPolynomial.eval (fun p : Fin n × Fin m ↦ jointMatrix F p.1 p.2) P

lemma evalJointPoly_def (P : MvPolynomial (Fin n × Fin m) ℝ) (F : PMF (Fin n × Fin m)) :
    evalJointPoly P F = MvPolynomial.eval (fun p : Fin n × Fin m ↦ jointMatrix F p.1 p.2) P :=
  (rfl)

@[simp]
lemma evalJointPoly_X (p : Fin n × Fin m) (F : PMF (Fin n × Fin m)) :
    evalJointPoly (MvPolynomial.X p) F = jointMatrix F p.1 p.2 := by
  simp [evalJointPoly_def]

@[simp]
lemma evalJointPoly_C (c : ℝ) (F : PMF (Fin n × Fin m)) :
    evalJointPoly (MvPolynomial.C c) F = c := by
  simp [evalJointPoly_def]

@[simp]
lemma evalJointPoly_zero (F : PMF (Fin n × Fin m)) :
    evalJointPoly (0 : MvPolynomial (Fin n × Fin m) ℝ) F = 0 := by
  simp [evalJointPoly_def]

@[simp]
lemma evalJointPoly_one (F : PMF (Fin n × Fin m)) :
    evalJointPoly (1 : MvPolynomial (Fin n × Fin m) ℝ) F = 1 := by
  simp [evalJointPoly_def]

@[simp]
lemma evalJointPoly_add (P Q : MvPolynomial (Fin n × Fin m) ℝ) (F : PMF (Fin n × Fin m)) :
    evalJointPoly (P + Q) F = evalJointPoly P F + evalJointPoly Q F := by
  simp [evalJointPoly_def]

@[simp]
lemma evalJointPoly_sub (P Q : MvPolynomial (Fin n × Fin m) ℝ) (F : PMF (Fin n × Fin m)) :
    evalJointPoly (P - Q) F = evalJointPoly P F - evalJointPoly Q F := by
  simp [evalJointPoly_def]

@[simp]
lemma evalJointPoly_mul (P Q : MvPolynomial (Fin n × Fin m) ℝ) (F : PMF (Fin n × Fin m)) :
    evalJointPoly (P * Q) F = evalJointPoly P F * evalJointPoly Q F := by
  simp [evalJointPoly_def]

@[simp]
lemma evalJointPoly_pow (P : MvPolynomial (Fin n × Fin m) ℝ) (r : ℕ) (F : PMF (Fin n × Fin m)) :
    evalJointPoly (P ^ r) F = (evalJointPoly P F) ^ r := by
  simp [evalJointPoly_def]

@[simp]
lemma evalJointPoly_neg (P : MvPolynomial (Fin n × Fin m) ℝ) (F : PMF (Fin n × Fin m)) :
    evalJointPoly (-P) F = -evalJointPoly P F := by
  simp [evalJointPoly_def]

@[simp]
lemma evalJointPoly_smul (c : ℝ) (P : MvPolynomial (Fin n × Fin m) ℝ) (F : PMF (Fin n × Fin m)) :
    evalJointPoly (c • P) F = c * evalJointPoly P F := by
  simp [evalJointPoly_def, MvPolynomial.smul_eq_C_mul]

lemma evalJointPoly_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin n × Fin m) ℝ)
    (F : PMF (Fin n × Fin m)) :
    evalJointPoly (∑ i ∈ s, f i) F = ∑ i ∈ s, evalJointPoly (f i) F := by
  simp [evalJointPoly_def]

lemma evalJointPoly_prod {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin n × Fin m) ℝ)
    (F : PMF (Fin n × Fin m)) :
    evalJointPoly (∏ i ∈ s, f i) F = ∏ i ∈ s, evalJointPoly (f i) F := by
  simp [evalJointPoly_def]

/-- The linear polynomial summing all `n × m` variables, which evaluates to `1` on every joint
distribution. -/
def sumAllX (n m : ℕ) : MvPolynomial (Fin n × Fin m) ℝ :=
  ∑ p : Fin n × Fin m, MvPolynomial.X p

lemma sumAllX_def (n m : ℕ) :
    sumAllX n m = ∑ p : Fin n × Fin m, MvPolynomial.X p :=
  (rfl)

lemma sumAllX_isHomogeneous (n m : ℕ) : (sumAllX n m).IsHomogeneous 1 :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun p _ ↦ MvPolynomial.isHomogeneous_X ℝ p

@[simp]
lemma evalJointPoly_sumAllX (F : PMF (Fin n × Fin m)) :
    evalJointPoly (sumAllX n m) F = 1 := by
  rw [sumAllX_def, evalJointPoly_sum]
  simp only [evalJointPoly_X]
  rw [Fintype.sum_prod_type]
  exact sum_jointMatrix F

/-- Homogenize a polynomial `P` to degree `k` on the joint probability simplex by multiplying each
monomial of degree `d` by `(sumAllX n m) ^ (k - d)`. -/
def homogenizeTo (k : ℕ) (P : MvPolynomial (Fin n × Fin m) ℝ) :
    MvPolynomial (Fin n × Fin m) ℝ :=
  ∑ d ∈ P.support, MvPolynomial.monomial d (P.coeff d) * (sumAllX n m) ^ (k - d.degree)

lemma homogenizeTo_def (k : ℕ) (P : MvPolynomial (Fin n × Fin m) ℝ) :
    homogenizeTo k P =
      ∑ d ∈ P.support, MvPolynomial.monomial d (P.coeff d) * (sumAllX n m) ^ (k - d.degree) :=
  (rfl)

lemma homogenizeTo_isHomogeneous {k : ℕ} {P : MvPolynomial (Fin n × Fin m) ℝ}
    (hdeg : P.totalDegree ≤ k) :
    (homogenizeTo k P).IsHomogeneous k := by
  rw [homogenizeTo_def]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd ↦ ?_
  have hdle : d.degree ≤ k :=
    (MvPolynomial.le_totalDegree hd).trans hdeg
  have h1 : (MvPolynomial.monomial d (P.coeff d)).IsHomogeneous d.degree :=
    MvPolynomial.isHomogeneous_monomial (P.coeff d) rfl
  have h2 : ((sumAllX n m) ^ (k - d.degree)).IsHomogeneous (k - d.degree) := by
    simpa [one_mul] using (sumAllX_isHomogeneous n m).pow (k - d.degree)
  have hmul := h1.mul h2
  rwa [Nat.add_sub_of_le hdle] at hmul

@[simp]
lemma evalJointPoly_homogenizeTo (k : ℕ) (P : MvPolynomial (Fin n × Fin m) ℝ)
    (F : PMF (Fin n × Fin m)) :
    evalJointPoly (homogenizeTo k P) F = evalJointPoly P F := by
  rw [homogenizeTo_def, evalJointPoly_sum]
  simp only [evalJointPoly_mul, evalJointPoly_pow, evalJointPoly_sumAllX, one_pow, mul_one]
  rw [← evalJointPoly_sum, ← MvPolynomial.as_sum P]

end EvalJointPoly

/-! ### Lemma 1: Fixed-Sample Unbiased Estimators Are Polynomials -/

section EstimatorPolynomials

private lemma sampleExpectation_sum_finset {k n m : ℕ} {ι : Type*} (s : Finset ι)
    (F : PMF (Fin n × Fin m)) (g : ι → (Fin k → Fin n × Fin m) → ℝ) :
    sampleExpectation k F (fun seq ↦ ∑ i ∈ s, g i seq) =
      ∑ i ∈ s, sampleExpectation k F (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [sampleExpectation_const]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [sampleExpectation_add, ih]

private lemma prod_jointMatrix_eq_eval_monomial {k n m : ℕ} (F : PMF (Fin n × Fin m))
    (seq : Fin k → Fin n × Fin m) (d : Fin n × Fin m →₀ ℕ)
    (hd : ∀ p : Fin n × Fin m,
      (Finset.univ.filter fun r : Fin k ↦ seq r = p).card = d p) :
    (∏ r : Fin k, jointMatrix F (seq r).1 (seq r).2) =
      evalJointPoly (MvPolynomial.monomial d (1 : ℝ)) F := by
  rw [evalJointPoly_def, MvPolynomial.eval_monomial, one_mul,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
  have hfib :
      (∏ r : Fin k, jointMatrix F (seq r).1 (seq r).2) =
        ∏ p : Fin n × Fin m,
          ∏ r ∈ Finset.univ.filter (fun r : Fin k ↦ seq r = p),
            jointMatrix F (seq r).1 (seq r).2 := by
    symm
    exact Finset.prod_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
  rw [hfib]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  have hconst :
      (∏ r ∈ Finset.univ.filter (fun r : Fin k ↦ seq r = p),
          jointMatrix F (seq r).1 (seq r).2) =
        ∏ _r ∈ Finset.univ.filter (fun r : Fin k ↦ seq r = p),
          jointMatrix F p.1 p.2 := by
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    rw [(Finset.mem_filter.mp hr).2]
  rw [hconst, Finset.prod_const, hd p]

/-- Fixed-sample unbiased estimators correspond to homogeneous multivariate polynomials of degree
`k` (homogeneous form of `Theorem 11`). -/
theorem exists_unbiasedEstimator_iff_exists_homogeneous_mvPolynomial {k n m : ℕ}
    (G : PMF (Fin n × Fin m) → ℝ) :
    (∃ g : (Fin k → Fin n × Fin m) → ℝ, IsUnbiasedEstimator g G) ↔
      ∃ P : MvPolynomial (Fin n × Fin m) ℝ,
        P.IsHomogeneous k ∧ ∀ F : PMF (Fin n × Fin m), G F = evalJointPoly P F := by
  classical
  constructor
  · rintro ⟨g, hg⟩
    let P : MvPolynomial (Fin n × Fin m) ℝ :=
      ∑ seq : Fin k → Fin n × Fin m,
        MvPolynomial.C (g seq) * ∏ r : Fin k, MvPolynomial.X (seq r)
    refine ⟨P, ?_, ?_⟩
    · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun seq _ ↦ ?_
      have hprod :
          (∏ r : Fin k, MvPolynomial.X (R := ℝ) (seq r)).IsHomogeneous k := by
        simpa using MvPolynomial.IsHomogeneous.prod Finset.univ
          (fun r : Fin k ↦ MvPolynomial.X (R := ℝ) (seq r))
          (fun _ ↦ 1) (fun r _ ↦ MvPolynomial.isHomogeneous_X ℝ (seq r))
      exact hprod.C_mul (g seq)
    · intro F
      rw [(isUnbiasedEstimator_iff g G).mp hg F, sampleExpectation_def]
      dsimp only [P]
      rw [evalJointPoly_sum]
      refine Finset.sum_congr rfl fun seq _ ↦ ?_
      rw [evalJointPoly_mul, evalJointPoly_C, evalJointPoly_prod, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      simp
  · rintro ⟨P, hHom, hG⟩
    have hseq_exists :
        ∀ d : Fin n × Fin m →₀ ℕ, d ∈ P.support →
          ∃ seq : Fin k → Fin n × Fin m,
            ∀ p : Fin n × Fin m,
              (Finset.univ.filter fun r : Fin k ↦ seq r = p).card = d p := by
      intro d hd
      have hdeg : d.degree = k := by
        rw [Finsupp.degree_eq_weight_one]
        exact hHom (MvPolynomial.mem_support_iff.mp hd)
      let q : TallyMatrix k n m := {
        toFun := fun i j ↦ d (i, j)
        sum_eq := by
          rw [← Fintype.sum_prod_type' (f := fun i j ↦ d (i, j))]
          rw [← hdeg, Finsupp.degree_eq_weight_one, Finsupp.weight_apply,
            Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
          simp
      }
      rcases exists_seq_seqToTally q with ⟨seq, hseq⟩
      refine ⟨seq, fun p ↦ ?_⟩
      have hp := congrArg (fun t : TallyMatrix k n m ↦ t.toFun p.1 p.2) hseq
      simpa [seqToTally_toFun, q] using hp
    let gTerm : (d : Fin n × Fin m →₀ ℕ) → (Fin k → Fin n × Fin m) → ℝ := fun d seq ↦
      if hd : d ∈ P.support then
        if seq = (hseq_exists d hd).choose then P.coeff d else 0
      else 0
    refine ⟨fun seq ↦ ∑ d ∈ P.support, gTerm d seq, ?_⟩
    rw [isUnbiasedEstimator_iff]
    intro F
    rw [hG F, sampleExpectation_sum_finset]
    conv_lhs => rw [MvPolynomial.as_sum P, evalJointPoly_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [sampleExpectation_def]
    let seq₀ := (hseq_exists d hd).choose
    have hseq₀ := (hseq_exists d hd).choose_spec
    have hsum :
        (∑ seq : Fin k → Fin n × Fin m,
          (∏ r : Fin k, jointMatrix F (seq r).1 (seq r).2) * gTerm d seq) =
        (∏ r : Fin k, jointMatrix F (seq₀ r).1 (seq₀ r).2) * P.coeff d := by
      have hg0 : gTerm d seq₀ = P.coeff d := by
        dsimp only [gTerm]
        split_ifs with h1
        · rfl
        · exact absurd rfl h1
      have hgne : ∀ seq : Fin k → Fin n × Fin m, seq ≠ seq₀ → gTerm d seq = 0 := by
        intro seq hne
        dsimp only [gTerm]
        split_ifs
        rfl
      rw [Finset.sum_eq_single seq₀]
      · rw [hg0]
      · intro seq _ hne
        rw [hgne seq hne, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ seq₀) hmem
    rw [hsum, prod_jointMatrix_eq_eval_monomial F seq₀ d hseq₀]
    rw [evalJointPoly_def, evalJointPoly_def, MvPolynomial.eval_monomial,
      MvPolynomial.eval_monomial, one_mul, mul_comm]

/-- Fixed-sample unbiased estimators correspond to multivariate polynomials of total degree at most
`k`. -/
theorem exists_unbiasedEstimator_iff_exists_mvPolynomial {k n m : ℕ}
    (G : PMF (Fin n × Fin m) → ℝ) :
    (∃ g : (Fin k → Fin n × Fin m) → ℝ, IsUnbiasedEstimator g G) ↔
      ∃ P : MvPolynomial (Fin n × Fin m) ℝ,
        P.totalDegree ≤ k ∧ ∀ F : PMF (Fin n × Fin m), G F = evalJointPoly P F := by
  rw [exists_unbiasedEstimator_iff_exists_homogeneous_mvPolynomial]
  constructor
  · rintro ⟨P, hHom, hG⟩
    exact ⟨P, hHom.totalDegree_le, hG⟩
  · rintro ⟨P, hdeg, hG⟩
    refine ⟨homogenizeTo k P, homogenizeTo_isHomogeneous hdeg, fun F ↦ ?_⟩
    rw [evalJointPoly_homogenizeTo, hG F]

end EstimatorPolynomials

/-! ### Strong Hilbert Nullstellensatz and Zero-on-Independent-Play Characterization -/

section NullstellensatzAndIndependent

/-- Strong Hilbert Nullstellensatz: over an algebraically closed
field `K`, the vanishing ideal of the zero locus of an ideal `J ⊆ K[x₁, ..., x_N]` equals the
radical of `J`. -/
theorem hilbert_nullstellensatz {K : Type*} [Field K] [IsAlgClosed K] {N : ℕ}
    (J : Ideal (MvPolynomial (Fin N) K)) :
    MvPolynomial.vanishingIdeal K (MvPolynomial.zeroLocus K J) = J.radical :=
  MvPolynomial.vanishingIdeal_zeroLocus_eq_radical J

/-- The `2 × 2` minor polynomial `X (a, b) * X (c, d) - X (a, d) * X (c, b)`. -/
def minorPoly {n m : ℕ} (a c : Fin n) (b d : Fin m) : MvPolynomial (Fin n × Fin m) ℝ :=
  MvPolynomial.X (a, b) * MvPolynomial.X (c, d) - MvPolynomial.X (a, d) * MvPolynomial.X (c, b)

lemma minorPoly_def {n m : ℕ} (a c : Fin n) (b d : Fin m) :
    minorPoly a c b d =
      MvPolynomial.X (a, b) * MvPolynomial.X (c, d) -
        MvPolynomial.X (a, d) * MvPolynomial.X (c, b) :=
  (rfl)

@[simp]
lemma evalJointPoly_minorPoly {n m : ℕ} (a c : Fin n) (b d : Fin m) (F : PMF (Fin n × Fin m)) :
    evalJointPoly (minorPoly a c b d) F =
      jointMatrix F a b * jointMatrix F c d - jointMatrix F a d * jointMatrix F c b := by
  simp [minorPoly_def]

lemma minorPoly_isHomogeneous {n m : ℕ} (a c : Fin n) (b d : Fin m) :
    (minorPoly a c b d).IsHomogeneous 2 := by
  rw [minorPoly_def]
  exact ((MvPolynomial.isHomogeneous_X ℝ (a, b)).mul (MvPolynomial.isHomogeneous_X ℝ (c, d))).sub
    ((MvPolynomial.isHomogeneous_X ℝ (a, d)).mul (MvPolynomial.isHomogeneous_X ℝ (c, b)))

lemma minorPoly_mem_determinantalIdeal {n m : ℕ} (a c : Fin n) (b d : Fin m) :
    minorPoly a c b d ∈ MvPolynomial.determinantalIdeal ℝ (Fin n) (Fin m) (Fin 2) :=
  MvPolynomial.minor_binomial_mem_determinantalIdeal_fin_two a c b d

lemma evalJointPoly_minorPoly_eq_zero_of_isIndependentPlay {n m : ℕ} (a c : Fin n) (b d : Fin m)
    {F : PMF (Fin n × Fin m)} (hF : IsIndependentPlay F) :
    evalJointPoly (minorPoly a c b d) F = 0 := by
  rcases (isIndependentPlay_iff_jointMatrix F).mp hF with ⟨v, w, h⟩
  rw [evalJointPoly_minorPoly, h]
  simp only [Matrix.vecMulVec_apply]
  ring

lemma eval_smul_of_isHomogeneous {σ : Type*} {k : ℕ} {P : MvPolynomial σ ℝ}
    (hP : P.IsHomogeneous k) (c : ℝ) (x : σ → ℝ) :
    MvPolynomial.eval (fun p ↦ c * x p) P = c ^ k * MvPolynomial.eval x P := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdeg : d.degree = k := by
    rw [Finsupp.degree_eq_weight_one]
    exact hP (MvPolynomial.mem_support_iff.mp hd)
  have hprod :
      (∏ i ∈ d.support, (c * x i) ^ d i) = c ^ k * ∏ i ∈ d.support, x i ^ d i := by
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have hsum : ∑ i ∈ d.support, d i = k := by
      rw [← hdeg, Finsupp.degree_eq_weight_one, Finsupp.weight_apply]
      simp [Finsupp.sum]
    rw [hsum]
  rw [hprod]
  ring

private lemma eval_segreHom {σ τ : Type*} (v : σ → ℝ) (w : τ → ℝ) (P : MvPolynomial (σ × τ) ℝ) :
    MvPolynomial.eval (Sum.elim v w) (MvPolynomial.segreHom ℝ σ τ P) =
      MvPolynomial.eval (fun p : σ × τ ↦ v p.1 * w p.2) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp
  | add p q hp hq =>
    simp [hp, hq]
  | mul_X p q hp =>
    simp [hp, MvPolynomial.segreHom_X, MvPolynomial.segreGen_def]

lemma segreHom_eq_zero_of_eval_pos_rankOne {n m : ℕ} {P : MvPolynomial (Fin n × Fin m) ℝ}
    (hpos : ∀ (v : Fin n → ℝ) (w : Fin m → ℝ),
      (∀ i, 0 < v i) → (∀ j, 0 < w j) →
      MvPolynomial.eval (fun p : Fin n × Fin m ↦ v p.1 * w p.2) P = 0) :
    MvPolynomial.segreHom ℝ (Fin n) (Fin m) P = 0 := by
  have hbot :
      MvPolynomial.vanishingIdeal ℝ
        (Set.univ.pi (fun _ : Fin n ⊕ Fin m ↦ Set.Ioi (0 : ℝ))) = ⊥ :=
    MvPolynomial.vanishingIdeal_pi_eq_bot (k := ℝ) (K := ℝ) (fun _ ↦ Set.Ioi_infinite 0)
  have hmem :
      MvPolynomial.segreHom ℝ (Fin n) (Fin m) P ∈
        MvPolynomial.vanishingIdeal ℝ
          (Set.univ.pi (fun _ : Fin n ⊕ Fin m ↦ Set.Ioi (0 : ℝ))) := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro x hx
    have hx' : x = Sum.elim (fun i ↦ x (Sum.inl i)) (fun j ↦ x (Sum.inr j)) := by
      ext u
      cases u <;> rfl
    have hae : MvPolynomial.aeval x (MvPolynomial.segreHom ℝ (Fin n) (Fin m) P) =
        MvPolynomial.eval x (MvPolynomial.segreHom ℝ (Fin n) (Fin m) P) := by
      rw [MvPolynomial.aeval_def, Algebra.algebraMap_self]
      rfl
    rw [hae, hx', eval_segreHom]
    exact hpos (fun i ↦ x (Sum.inl i)) (fun j ↦ x (Sum.inr j))
      (fun i ↦ hx (Sum.inl i) (Set.mem_univ _))
      (fun j ↦ hx (Sum.inr j) (Set.mem_univ _))
  rw [hbot, Ideal.mem_bot] at hmem
  exact hmem

lemma mkPosRankOnePMF {n m : ℕ} [NeZero n] [NeZero m]
    (v : Fin n → ℝ) (w : Fin m → ℝ) (hv : ∀ i, 0 < v i) (hw : ∀ j, 0 < w j) :
    ∃ F : PMF (Fin n × Fin m),
      IsIndependentPlay F ∧
      ∀ i j, jointMatrix F i j = ((∑ i', v i') * (∑ j', w j'))⁻¹ * (v i * w j) := by
  have hsv : 0 < ∑ i : Fin n, v i :=
    Finset.sum_pos (fun i _ ↦ hv i) Finset.univ_nonempty
  have hsw : 0 < ∑ j : Fin m, w j :=
    Finset.sum_pos (fun j _ ↦ hw j) Finset.univ_nonempty
  let sv := ∑ i : Fin n, v i
  let sw := ∑ j : Fin m, w j
  let v' : Fin n → ℝ := fun i ↦ sv⁻¹ * v i
  let w' : Fin m → ℝ := fun j ↦ sw⁻¹ * w j
  have hv' : IsProbDist v' := by
    rw [isProbDist_iff]
    refine ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr hsv.le) (hv i).le, ?_⟩
    simp only [v', ← Finset.mul_sum]
    exact inv_mul_cancel₀ hsv.ne'
  have hw' : IsProbDist w' := by
    rw [isProbDist_iff]
    refine ⟨fun j ↦ mul_nonneg (inv_nonneg.mpr hsw.le) (hw j).le, ?_⟩
    simp only [w', ← Finset.mul_sum]
    exact inv_mul_cancel₀ hsw.ne'
  let M : Matrix (Fin n) (Fin m) ℝ := fun i j ↦ (sv * sw)⁻¹ * (v i * w j)
  have hM : IsJointMatrix M := by
    rw [isJointMatrix_iff]
    refine ⟨fun i j ↦ mul_nonneg (inv_nonneg.mpr (mul_pos hsv hsw).le)
      (mul_nonneg (hv i).le (hw j).le), ?_⟩
    dsimp only [M]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    change (sv * sw)⁻¹ * (sv * sw) = 1
    exact inv_mul_cancel₀ (mul_pos hsv hsw).ne'
  refine ⟨ofJointMatrix M hM, ?_, fun i j ↦ ?_⟩
  swap
  · rw [jointMatrix_ofJointMatrix]
  rw [isIndependentPlay_iff_jointMatrix]
  refine ⟨hv'.toPMF, hw'.toPMF, ?_⟩
  ext i j
  rw [jointMatrix_ofJointMatrix, Matrix.vecMulVec_apply,
    IsProbDist.toReal_toPMF_apply, IsProbDist.toReal_toPMF_apply]
  dsimp only [M, v', w']
  rw [mul_inv]
  ring

/-- A homogeneous polynomial vanishing on all independent-play distributions lies in the
determinantal ideal generated by `2 × 2` minors (homogeneous form of `Theorem 12`). -/
theorem zero_on_independent_mem_determinantalIdeal_of_homogeneous {k n m : ℕ}
    [NeZero n] [NeZero m] {P : MvPolynomial (Fin n × Fin m) ℝ}
    (hHom : P.IsHomogeneous k)
    (hZero : ∀ F : PMF (Fin n × Fin m), IsIndependentPlay F → evalJointPoly P F = 0) :
    P ∈ MvPolynomial.determinantalIdeal ℝ (Fin n) (Fin m) (Fin 2) := by
  rw [← MvPolynomial.ker_segreHom_eq_determinantalIdeal, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe]
  refine segreHom_eq_zero_of_eval_pos_rankOne fun v w hv hw ↦ ?_
  rcases mkPosRankOnePMF v w hv hw with ⟨F, hInd, hF⟩
  have hsv : 0 < ∑ i : Fin n, v i :=
    Finset.sum_pos (fun i _ ↦ hv i) Finset.univ_nonempty
  have hsw : 0 < ∑ j : Fin m, w j :=
    Finset.sum_pos (fun j _ ↦ hw j) Finset.univ_nonempty
  set c := (∑ i : Fin n, v i) * (∑ j : Fin m, w j)
  have hc : c ≠ 0 := (mul_pos hsv hsw).ne'
  have hscale :
      (fun p : Fin n × Fin m ↦ v p.1 * w p.2) =
        fun p : Fin n × Fin m ↦ c * jointMatrix F p.1 p.2 := by
    ext ⟨i, j⟩
    rw [hF i j, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  rw [hscale, eval_smul_of_isHomogeneous hHom]
  have h0 : MvPolynomial.eval (fun p : Fin n × Fin m ↦ jointMatrix F p.1 p.2) P = 0 :=
    hZero F hInd
  rw [h0, mul_zero]

/-- Characterization of polynomials vanishing on independent play via the determinantal ideal
(`Theorem 12`, ideal form). -/
theorem independent_play_zero_iff_exists_mem_determinantalIdeal {n m : ℕ}
    [NeZero n] [NeZero m] (P : MvPolynomial (Fin n × Fin m) ℝ) :
    (∀ F : PMF (Fin n × Fin m), IsIndependentPlay F → evalJointPoly P F = 0) ↔
      ∃ Q : MvPolynomial (Fin n × Fin m) ℝ,
        (∀ F : PMF (Fin n × Fin m), evalJointPoly P F = evalJointPoly Q F) ∧
          Q ∈ MvPolynomial.determinantalIdeal ℝ (Fin n) (Fin m) (Fin 2) := by
  constructor
  · intro hZero
    refine ⟨homogenizeTo P.totalDegree P, fun F ↦ (evalJointPoly_homogenizeTo _ _ F).symm, ?_⟩
    refine zero_on_independent_mem_determinantalIdeal_of_homogeneous
      (homogenizeTo_isHomogeneous le_rfl) fun F hInd ↦ ?_
    rw [evalJointPoly_homogenizeTo]
    exact hZero F hInd
  · rintro ⟨Q, hEq, hQ⟩ F hInd
    rw [hEq F]
    rcases (isIndependentPlay_iff_jointMatrix F).mp hInd with ⟨v, w, hF⟩
    have hker : MvPolynomial.segreHom ℝ (Fin n) (Fin m) Q = 0 := by
      have hmem := MvPolynomial.determinantalIdeal_fin_two_le_ker_segreHom ℝ (Fin n) (Fin m) hQ
      simpa [RingHom.mem_ker] using hmem
    have hev :
        evalJointPoly Q F =
          MvPolynomial.eval
            (Sum.elim (fun i ↦ (v i).toReal) (fun j ↦ (w j).toReal))
            (MvPolynomial.segreHom ℝ (Fin n) (Fin m) Q) := by
      rw [eval_segreHom, evalJointPoly_def]
      exact congrArg (fun f ↦ MvPolynomial.eval f Q)
        (funext fun ⟨i, j⟩ ↦ show jointMatrix F i j = (v i).toReal * (w j).toReal by
          rw [hF, Matrix.vecMulVec_apply])
    rw [hev, hker, map_zero]

private lemma mvPolynomialMinor_fin_two_eq_minorPoly {n m : ℕ}
    (row : Fin 2 → Fin n) (col : Fin 2 → Fin m) :
    Matrix.mvPolynomialMinor ℝ row col = minorPoly (row 0) (row 1) (col 0) (col 1) := by
  rw [Matrix.mvPolynomialMinor_eq_det_submatrix, Matrix.det_fin_two]
  simp [minorPoly_def, Matrix.submatrix_apply, Matrix.mvPolynomialX]

private lemma mem_determinantalIdeal_fin_two_iff_exists_sum_minorPoly {n m : ℕ}
    (Q : MvPolynomial (Fin n × Fin m) ℝ) :
    Q ∈ MvPolynomial.determinantalIdeal ℝ (Fin n) (Fin m) (Fin 2) ↔
      ∃ p : Fin n → Fin m → Fin n → Fin m → MvPolynomial (Fin n × Fin m) ℝ,
        Q = ∑ a : Fin n, ∑ b : Fin m, ∑ c : Fin n, ∑ d : Fin m,
          if a ≠ c ∧ b ≠ d then p a b c d * minorPoly a c b d else 0 := by
  classical
  constructor
  · intro hQ
    rw [MvPolynomial.determinantalIdeal_eq_span_determinantalMinors] at hQ
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hQ
    · intro x hx
      rw [MvPolynomial.mem_determinantalMinors] at hx
      rcases hx with ⟨row, col, rfl⟩
      rw [mvPolynomialMinor_fin_two_eq_minorPoly]
      by_cases hrc : row 0 ≠ row 1 ∧ col 0 ≠ col 1
      · refine ⟨fun a b c d ↦ if a = row 0 ∧ b = col 0 ∧ c = row 1 ∧ d = col 1 then 1 else 0, ?_⟩
        symm
        rw [Finset.sum_eq_single (row 0)]
        · rw [Finset.sum_eq_single (col 0)]
          · rw [Finset.sum_eq_single (row 1)]
            · rw [Finset.sum_eq_single (col 1)]
              · simp [hrc]
              · intro d _ hd; split_ifs <;> simp_all
              · intro hmem; exact absurd (Finset.mem_univ _) hmem
            · intro c _ hc
              refine Finset.sum_eq_zero fun d _ ↦ ?_
              split_ifs <;> simp_all
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          · intro b _ hb
            refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun d _ ↦ ?_
            split_ifs <;> simp_all
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        · intro a _ ha
          refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun c _ ↦
            Finset.sum_eq_zero fun d _ ↦ ?_
          split_ifs <;> simp_all
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · refine ⟨fun _ _ _ _ ↦ 0, ?_⟩
        simp only [zero_mul, ite_self, Finset.sum_const_zero]
        by_cases hr : row 0 = row 1
        · simp [minorPoly_def, hr, mul_comm]
        · have hc : col 0 = col 1 := by tauto
          simp [minorPoly_def, hc]
    · exact ⟨fun _ _ _ _ ↦ 0, by simp⟩
    · rintro x y _ _ ⟨px, rfl⟩ ⟨py, rfl⟩
      refine ⟨fun a b c d ↦ px a b c d + py a b c d, ?_⟩
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
      split_ifs <;> ring
    · rintro r x _ ⟨px, rfl⟩
      refine ⟨fun a b c d ↦ r * px a b c d, ?_⟩
      simp only [smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
      split_ifs <;> ring
  · rintro ⟨p, rfl⟩
    refine Ideal.sum_mem _ fun a _ ↦ Ideal.sum_mem _ fun b _ ↦
      Ideal.sum_mem _ fun c _ ↦ Ideal.sum_mem _ fun d _ ↦ ?_
    split_ifs
    · exact Ideal.mul_mem_left _ _ (minorPoly_mem_determinantalIdeal a c b d)
    · exact Ideal.zero_mem _

/-- Characterization of polynomials vanishing on independent play: a polynomial in the entries
of `F` vanishes on all
independent-play distributions if and only if on the joint simplex it equals a polynomial linear
combination of the $2 \times 2$ minors `F a b * F c d - F a d * F c b` (`a ≠ c`, `b ≠ d`). -/
theorem independent_play_zero_characterization {n m : ℕ} [NeZero n] [NeZero m]
    (P : MvPolynomial (Fin n × Fin m) ℝ) :
    (∀ F : PMF (Fin n × Fin m), IsIndependentPlay F → evalJointPoly P F = 0) ↔
      ∃ p : Fin n → Fin m → Fin n → Fin m → MvPolynomial (Fin n × Fin m) ℝ,
        ∀ F : PMF (Fin n × Fin m),
          evalJointPoly P F =
            ∑ a : Fin n, ∑ b : Fin m, ∑ c : Fin n, ∑ d : Fin m,
              if a ≠ c ∧ b ≠ d then
                evalJointPoly (p a b c d) F *
                  (jointMatrix F a b * jointMatrix F c d -
                    jointMatrix F a d * jointMatrix F c b)
              else 0 := by
  classical
  rw [independent_play_zero_iff_exists_mem_determinantalIdeal]
  constructor
  · rintro ⟨Q, hEq, hQ⟩
    rcases (mem_determinantalIdeal_fin_two_iff_exists_sum_minorPoly Q).mp hQ with ⟨p, rfl⟩
    refine ⟨p, fun F ↦ ?_⟩
    rw [hEq F]
    simp only [evalJointPoly_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    split_ifs <;> simp
  · rintro ⟨p, hp⟩
    let Q : MvPolynomial (Fin n × Fin m) ℝ :=
      ∑ a : Fin n, ∑ b : Fin m, ∑ c : Fin n, ∑ d : Fin m,
        if a ≠ c ∧ b ≠ d then p a b c d * minorPoly a c b d else 0
    refine ⟨Q, fun F ↦ ?_,
      (mem_determinantalIdeal_fin_two_iff_exists_sum_minorPoly Q).mpr ⟨p, rfl⟩⟩
    rw [hp F]
    dsimp only [Q]
    simp only [evalJointPoly_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    split_ifs <;> simp

end NullstellensatzAndIndependent

/-! ### Lemma 2: Divisibility by Determinant Squared on `2 × 2` -/

section DivisibleByDetSq

/-- The $2 \times 2$ determinant polynomial `X (0, 0) * X (1, 1) - X (0, 1) * X (1, 0)`. -/
def det2Poly : MvPolynomial (Fin 2 × Fin 2) ℝ :=
  minorPoly 0 1 0 1

lemma det2Poly_def :
    det2Poly =
      MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) -
        MvPolynomial.X (0, 1) * MvPolynomial.X (1, 0) :=
  (rfl)

@[simp]
lemma evalJointPoly_det2Poly (F : PMF (Fin 2 × Fin 2)) :
    evalJointPoly det2Poly F = (jointMatrix F).det := by
  rw [det2Poly_def, Matrix.det_fin_two]
  simp

lemma det2Poly_isHomogeneous : det2Poly.IsHomogeneous 2 :=
  minorPoly_isHomogeneous 0 1 0 1

lemma det2Poly_ne_zero : det2Poly ≠ 0 :=
  MvPolynomial.minor_binomial_ne_zero (by decide : (0 : Fin 2) ≠ 1) (by decide : (0 : Fin 2) ≠ 1)

/-- For `2 × 2` matrices, the determinantal ideal of `2 × 2` minors is principal and generated by
`det2Poly`. -/
theorem mem_determinantalIdeal_fin_two_iff_det2Poly_dvd (P : MvPolynomial (Fin 2 × Fin 2) ℝ) :
    P ∈ MvPolynomial.determinantalIdeal ℝ (Fin 2) (Fin 2) (Fin 2) ↔ det2Poly ∣ P := by
  have hspan :
      MvPolynomial.determinantalIdeal ℝ (Fin 2) (Fin 2) (Fin 2) = Ideal.span {det2Poly} := by
    apply le_antisymm
    · rw [MvPolynomial.determinantalIdeal_le_iff]
      intro row col
      rw [mvPolynomialMinor_fin_two_eq_minorPoly, Ideal.mem_span_singleton]
      generalize row 0 = r0
      generalize row 1 = r1
      generalize col 0 = c0
      generalize col 1 = c1
      fin_cases r0 <;> fin_cases r1 <;> fin_cases c0 <;> fin_cases c1
      all_goals
        simp only [Fin.mk_zero, Fin.mk_one, minorPoly_def, det2Poly_def]
        first
        | (refine ⟨0, ?_⟩; ring1)
        | (refine ⟨1, ?_⟩; ring1)
        | (refine ⟨-1, ?_⟩; ring1)
    · rw [Ideal.span_singleton_le_iff_mem]
      exact minorPoly_mem_determinantalIdeal 0 1 0 1
  rw [hspan, Ideal.mem_span_singleton]

private lemma homogeneousComponent_mul_of_isHomogeneous {σ : Type*} {d : ℕ}
    {R D : MvPolynomial σ ℝ} (hD : D.IsHomogeneous d) (i : ℕ) :
    MvPolynomial.homogeneousComponent (i + d) (R * D) =
      MvPolynomial.homogeneousComponent i R * D := by
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent R, Finset.sum_mul, map_sum]
  have hterm :
      ∀ j ∈ Finset.range (R.totalDegree + 1),
        MvPolynomial.homogeneousComponent (i + d) (MvPolynomial.homogeneousComponent j R * D) =
          if j = i then MvPolynomial.homogeneousComponent i R * D else 0 := by
    intro j _
    have hmul :
        (MvPolynomial.homogeneousComponent j R * D) ∈
          MvPolynomial.homogeneousSubmodule σ ℝ (j + d) :=
      (MvPolynomial.mem_homogeneousSubmodule (j + d) _).mpr
        ((MvPolynomial.homogeneousComponent_isHomogeneous j R).mul hD)
    rw [MvPolynomial.homogeneousComponent_of_mem hmul]
    by_cases hji : j = i
    · subst hji; simp
    · split_ifs with h
      · omega
      · rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hi : i ∈ Finset.range (R.totalDegree + 1)
  · simp [hi]
  · simp only [hi, ↓reduceIte]
    have hlt : R.totalDegree < i := by
      simp only [Finset.mem_range, not_lt] at hi
      omega
    rw [MvPolynomial.homogeneousComponent_eq_zero i R hlt, zero_mul]

private lemma isHomogeneous_of_mul_isHomogeneous {σ : Type*} {k d : ℕ}
    {P R D : MvPolynomial σ ℝ} (hP : P.IsHomogeneous k) (hD : D.IsHomogeneous d)
    (hD0 : D ≠ 0) (heq : P = R * D) :
    (k < d → R = 0) ∧ (d ≤ k → R.IsHomogeneous (k - d)) := by
  have hcomp_zero : ∀ i : ℕ, i + d ≠ k → MvPolynomial.homogeneousComponent i R = 0 := by
    intro i hi
    have h1 := homogeneousComponent_mul_of_isHomogeneous hD i (R := R)
    rw [← heq] at h1
    have hPmem : P ∈ MvPolynomial.homogeneousSubmodule σ ℝ k :=
      (MvPolynomial.mem_homogeneousSubmodule k P).mpr hP
    rw [MvPolynomial.homogeneousComponent_of_mem hPmem] at h1
    simp only [hi, ↓reduceIte] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_right hD0
  constructor
  · intro hk
    rw [← MvPolynomial.sum_homogeneousComponent R]
    refine Finset.sum_eq_zero fun i _ ↦ hcomp_zero i (by omega)
  · intro hk
    have hReq : R = MvPolynomial.homogeneousComponent (k - d) R := by
      conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent R]
      by_cases hmem : k - d ∈ Finset.range (R.totalDegree + 1)
      · rw [Finset.sum_eq_single (k - d)]
        · intro i _ hi
          exact hcomp_zero i (by omega)
        · intro h; exact absurd hmem h
      · have hlt : R.totalDegree < k - d := by
          simp only [Finset.mem_range, not_lt] at hmem
          omega
        rw [MvPolynomial.homogeneousComponent_eq_zero (k - d) R hlt]
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hilt : i < R.totalDegree + 1 := Finset.mem_range.mp hi
        exact hcomp_zero i (by omega)
    rw [hReq]
    exact MvPolynomial.homogeneousComponent_isHomogeneous (k - d) R

lemma eval_line_eq_polynomial_eval {σ : Type*} (P : MvPolynomial σ ℝ)
    (x dir : σ → ℝ) (t : ℝ) :
    MvPolynomial.eval (fun p ↦ x p + t * dir p) P =
      (MvPolynomial.aeval
        (fun p ↦ Polynomial.C (x p) + Polynomial.C (dir p) * Polynomial.X) P).eval t := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp
  | add p q hp hq =>
    simp [hp, hq]
  | mul_X p q hp =>
    rw [MvPolynomial.eval_mul, MvPolynomial.eval_X, map_mul, Polynomial.eval_mul, hp,
      MvPolynomial.aeval_X, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    ring

lemma line_polynomial_coeff_zero {σ : Type*} (P : MvPolynomial σ ℝ)
    (x dir : σ → ℝ) :
    (MvPolynomial.aeval
      (fun p ↦ Polynomial.C (x p) + Polynomial.C (dir p) * Polynomial.X) P).coeff 0 =
      MvPolynomial.eval x P := by
  rw [Polynomial.coeff_zero_eq_eval_zero, ← eval_line_eq_polynomial_eval]
  simp

/-- Homogeneous factorization by $\det(F)^2$ on $2 \times 2$ (Appendix A.1,
`lma:mutual-informations-are-divisible-by-determinant-squared-of-joint-distribution-matrix`):
any homogeneous polynomial `P` of degree `k` that is nonnegative on all $2 \times 2$ joint
distributions and vanishes on independent play is divisible by `det2Poly ^ 2`, with quotient
homogeneous of degree `k - 4` (and `P = 0` when `k < 4`). -/
theorem divisible_by_det2Poly_sq_of_homogeneous {k : ℕ} {P : MvPolynomial (Fin 2 × Fin 2) ℝ}
    (hHom : P.IsHomogeneous k)
    (hNonneg : ∀ F : PMF (Fin 2 × Fin 2), 0 ≤ evalJointPoly P F)
    (hInd : ∀ F : PMF (Fin 2 × Fin 2), IsIndependentPlay F → evalJointPoly P F = 0) :
    det2Poly ^ 2 ∣ P ∧
      ∃ Q : MvPolynomial (Fin 2 × Fin 2) ℝ,
        P = Q * det2Poly ^ 2 ∧ (4 ≤ k → Q.IsHomogeneous (k - 4)) ∧ (k < 4 → P = 0) := by
  have hdvd1 : det2Poly ∣ P :=
    (mem_determinantalIdeal_fin_two_iff_det2Poly_dvd P).mp
      (zero_on_independent_mem_determinantalIdeal_of_homogeneous hHom hInd)
  rcases hdvd1 with ⟨R, hPR⟩
  have hPR' : P = R * det2Poly := by rw [hPR, mul_comm]
  have hRdiv := isHomogeneous_of_mul_isHomogeneous hHom det2Poly_isHomogeneous det2Poly_ne_zero hPR'
  by_cases hk2 : k < 2
  · have hR0 : R = 0 := hRdiv.1 hk2
    have hP0 : P = 0 := by rw [hPR', hR0, zero_mul]
    refine ⟨by rw [hP0]; exact dvd_zero _, 0, ?_, ?_, fun _ ↦ hP0⟩
    · simp [hP0]
    · intro hk4; omega
  · push Not at hk2
    have hRHom : R.IsHomogeneous (k - 2) := hRdiv.2 hk2
    have hRsegre : MvPolynomial.segreHom ℝ (Fin 2) (Fin 2) R = 0 := by
      refine segreHom_eq_zero_of_eval_pos_rankOne fun v w hv hw ↦ ?_
      have hsv : 0 < ∑ i : Fin 2, v i :=
        Finset.sum_pos (fun i _ ↦ hv i) Finset.univ_nonempty
      have hsw : 0 < ∑ j : Fin 2, w j :=
        Finset.sum_pos (fun j _ ↦ hw j) Finset.univ_nonempty
      set sv := ∑ i : Fin 2, v i
      set sw := ∑ j : Fin 2, w j
      set c := sv * sw
      have hc : 0 < c := mul_pos hsv hsw
      let M0 : Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦ c⁻¹ * (v i * w j)
      have hM0_pos : ∀ i j, 0 < M0 i j := fun i j ↦
        mul_pos (inv_pos.mpr hc) (mul_pos (hv i) (hw j))
      have hM0_sum : M0 0 0 + M0 0 1 + M0 1 0 + M0 1 1 = 1 := by
        have hsum : ∑ i : Fin 2, ∑ j : Fin 2, M0 i j = 1 := by
          dsimp only [M0]
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          change c⁻¹ * c = 1
          exact inv_mul_cancel₀ hc.ne'
        simpa [Fin.sum_univ_two, add_assoc] using hsum
      have hM0_det : M0 0 0 * M0 1 1 - M0 0 1 * M0 1 0 = 0 := by
        dsimp only [M0]; ring
      let δ : ℝ := min (min (M0 0 0) (M0 0 1)) (min (M0 1 0) (M0 1 1))
      have hδ : 0 < δ :=
        lt_min (lt_min (hM0_pos 0 0) (hM0_pos 0 1)) (lt_min (hM0_pos 1 0) (hM0_pos 1 1))
      let dir : Fin 2 × Fin 2 → ℝ := fun p ↦ if p.1 = p.2 then 1 else -1
      let ψ : Polynomial ℝ :=
        MvPolynomial.aeval
          (fun p : Fin 2 × Fin 2 ↦
            Polynomial.C (M0 p.1 p.2) + Polynomial.C (dir p) * Polynomial.X) R
      have hψ_sign : ∀ t : ℝ, -δ < t → t < δ → 0 ≤ t * ψ.eval t := by
        intro t ht1 ht2
        let Mt : Matrix (Fin 2) (Fin 2) ℝ := fun i j ↦ M0 i j + t * dir (i, j)
        have hMt : IsJointMatrix Mt := by
          rw [isJointMatrix_iff]
          refine ⟨fun i j ↦ ?_, ?_⟩
          · have hδ_le : ∀ i j, δ ≤ M0 i j := fun i j ↦ by
              fin_cases i <;> fin_cases j
              · exact (min_le_left _ _).trans (min_le_left _ _)
              · exact (min_le_left _ _).trans (min_le_right _ _)
              · exact (min_le_right _ _).trans (min_le_left _ _)
              · exact (min_le_right _ _).trans (min_le_right _ _)
            fin_cases i <;> fin_cases j <;> dsimp only [Mt, dir] <;> norm_num <;>
              linarith [ht1, ht2, hδ_le 0 0, hδ_le 0 1, hδ_le 1 0, hδ_le 1 1]
          · simp only [Fin.sum_univ_two, Mt, dir]
            norm_num
            linarith [hM0_sum]
        have hdet : Mt.det = t := by
          rw [Matrix.det_fin_two]
          simp only [Mt, dir]
          norm_num
          have hcalc :
              (M0 0 0 + t) * (M0 1 1 + t) - (M0 0 1 + -t) * (M0 1 0 + -t) =
                (M0 0 0 * M0 1 1 - M0 0 1 * M0 1 0) +
                  t * (M0 0 0 + M0 0 1 + M0 1 0 + M0 1 1) := by ring
          rw [hcalc, hM0_det, hM0_sum]
          ring
        have hnon : 0 ≤ evalJointPoly P (ofJointMatrix Mt hMt) := hNonneg _
        rw [hPR', evalJointPoly_mul, evalJointPoly_det2Poly, jointMatrix_ofJointMatrix,
          hdet] at hnon
        have hevR : evalJointPoly R (ofJointMatrix Mt hMt) = ψ.eval t := by
          rw [evalJointPoly_def, jointMatrix_ofJointMatrix]
          exact eval_line_eq_polynomial_eval R (fun p ↦ M0 p.1 p.2) dir t
        rw [hevR, mul_comm] at hnon
        exact hnon
      have hcont : Continuous (fun t : ℝ ↦ ψ.eval t) := by
        simp_rw [Polynomial.eval_eq_sum_range]
        fun_prop
      have hψ0_ge : 0 ≤ ψ.eval 0 := by
        let seq : ℕ → ℝ := fun r ↦ δ / ((r : ℝ) + 2)
        have htend :
            Filter.Tendsto (fun r : ℕ ↦ ψ.eval (seq r)) Filter.atTop (nhds (ψ.eval 0)) := by
          have hs0 : Filter.Tendsto seq Filter.atTop (nhds 0) := by
            have h1 := (tendsto_const_div_atTop_nhds_zero_nat δ).comp
              (Filter.tendsto_add_atTop_nat 2)
            simpa [seq, Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using h1
          exact (hcont.tendsto 0).comp hs0
        refine ge_of_tendsto htend (Filter.Eventually.of_forall fun r ↦ ?_)
        have hrpos : 0 < (r : ℝ) + 2 := by positivity
        have hseq_pos : 0 < seq r := div_pos hδ hrpos
        have hseq_lt : seq r < δ := by
          rw [div_lt_iff₀ hrpos]
          nlinarith
        have hmul := hψ_sign (seq r) (by linarith) hseq_lt
        exact nonneg_of_mul_nonneg_right hmul hseq_pos
      have hψ0_le : ψ.eval 0 ≤ 0 := by
        let seq : ℕ → ℝ := fun r ↦ -(δ / ((r : ℝ) + 2))
        have htend :
            Filter.Tendsto (fun r : ℕ ↦ ψ.eval (seq r)) Filter.atTop (nhds (ψ.eval 0)) := by
          have hs0 : Filter.Tendsto seq Filter.atTop (nhds 0) := by
            have h1 := (tendsto_const_div_atTop_nhds_zero_nat δ).comp
              (Filter.tendsto_add_atTop_nat 2)
            simpa [seq, Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using h1.neg
          exact (hcont.tendsto 0).comp hs0
        refine le_of_tendsto htend (Filter.Eventually.of_forall fun r ↦ ?_)
        have hrpos : 0 < (r : ℝ) + 2 := by positivity
        have hseq_neg : seq r < 0 := neg_lt_zero.mpr (div_pos hδ hrpos)
        have hseq_gt : -δ < seq r := by
          dsimp only [seq]
          rw [neg_lt_neg_iff, div_lt_iff₀ hrpos]
          nlinarith
        have hmul := hψ_sign (seq r) hseq_gt (by linarith)
        by_contra! hpos'
        have : seq r * ψ.eval (seq r) < 0 := mul_neg_of_neg_of_pos hseq_neg hpos'
        linarith
      have hψ0 : ψ.eval 0 = 0 := le_antisymm hψ0_le hψ0_ge
      have hRM0 : MvPolynomial.eval (fun p : Fin 2 × Fin 2 ↦ M0 p.1 p.2) R = 0 := by
        rw [← line_polynomial_coeff_zero R (fun p ↦ M0 p.1 p.2) dir,
          Polynomial.coeff_zero_eq_eval_zero]
        exact hψ0
      have hscale :
          (fun p : Fin 2 × Fin 2 ↦ v p.1 * w p.2) = fun p : Fin 2 × Fin 2 ↦ c * M0 p.1 p.2 := by
        ext ⟨i, j⟩
        dsimp only [M0]
        rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
      rw [hscale, eval_smul_of_isHomogeneous hRHom, hRM0, mul_zero]
    have hdvd2 : det2Poly ∣ R := by
      rw [← mem_determinantalIdeal_fin_two_iff_det2Poly_dvd,
        ← MvPolynomial.ker_segreHom_eq_determinantalIdeal, RingHom.mem_ker,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      exact hRsegre
    rcases hdvd2 with ⟨Q, hRQ⟩
    have hRQ' : R = Q * det2Poly := by rw [hRQ, mul_comm]
    have hPQ : P = Q * det2Poly ^ 2 := by rw [hPR', hRQ', sq, mul_assoc]
    have hQdiv :=
      isHomogeneous_of_mul_isHomogeneous hRHom det2Poly_isHomogeneous det2Poly_ne_zero hRQ'
    refine ⟨⟨Q, by rw [hPQ, mul_comm]⟩, Q, hPQ, ?_, ?_⟩
    · intro hk4
      have hsub : k - 2 - 2 = k - 4 := by omega
      simpa [hsub] using hQdiv.2 (by omega)
    · intro hk4
      have hQ0 : Q = 0 := hQdiv.1 (by omega)
      rw [hPQ, hQ0, zero_mul]

/-- Non-homogeneous factorization by $\det(F)^2$ on $2 \times 2$ (Appendix A.1,
`lma:mutual-informations-are-divisible-by-determinant-squared-of-joint-distribution-matrix`):
any polynomial in the entries of `F` that is nonnegative on all $2 \times 2$ joint distributions
and vanishes on independent play factors on the joint simplex as `Q(F) * det(F)^2`. -/
theorem divisible_by_det2Poly_sq {P : MvPolynomial (Fin 2 × Fin 2) ℝ}
    (hNonneg : ∀ F : PMF (Fin 2 × Fin 2), 0 ≤ evalJointPoly P F)
    (hInd : ∀ F : PMF (Fin 2 × Fin 2), IsIndependentPlay F → evalJointPoly P F = 0) :
    ∃ Q : MvPolynomial (Fin 2 × Fin 2) ℝ,
      ∀ F : PMF (Fin 2 × Fin 2),
        evalJointPoly P F = evalJointPoly Q F * (jointMatrix F).det ^ 2 := by
  let P' := homogenizeTo P.totalDegree P
  have hP'Nonneg : ∀ F : PMF (Fin 2 × Fin 2), 0 ≤ evalJointPoly P' F := fun F ↦ by
    rw [evalJointPoly_homogenizeTo]; exact hNonneg F
  have hP'Ind : ∀ F : PMF (Fin 2 × Fin 2), IsIndependentPlay F → evalJointPoly P' F = 0 :=
    fun F hF ↦ by rw [evalJointPoly_homogenizeTo]; exact hInd F hF
  rcases (divisible_by_det2Poly_sq_of_homogeneous (homogenizeTo_isHomogeneous le_rfl)
    hP'Nonneg hP'Ind).2 with ⟨Q, hP'Q, _, _⟩
  refine ⟨Q, fun F ↦ ?_⟩
  rw [← evalJointPoly_homogenizeTo P.totalDegree P F, hP'Q, evalJointPoly_mul,
    evalJointPoly_pow, evalJointPoly_det2Poly]

end DivisibleByDetSq

end

end Papers.arxiv_2608_16838
