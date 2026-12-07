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

public import Papers.arxiv_2608_16838.Estimators
public import TauCeti.Probability.Distributions.Multinomial.Basic

import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tally Matrices, Multinomial Law, and Sample-Order-Invariant Factorization

Section 2.3 tally-matrix representation of sample-order-invariant estimators and multinomial
expectation bridge for
Aznag, Bowers, Cummings, Hartline, vonAllmen, and Waggoner, "Sample Complexity of Peer Prediction"
(`arXiv:2608.16838v1`).

## Main declarations

* `TallyMatrix`, `tallyMatrixEquivPiAntidiag`, `TallyMatrix.entry_le`: `n × m` nonnegative
  integer tally matrices summing to `k`.
* `seqToTally`, `seqToTally_comp_perm`, `exists_seq_seqToTally`, `exists_perm_of_seqToTally_eq`,
  `isSampleOrderInvariant_iff_exists_tally`: surjectivity and permutation fibers of `seqToTally`,
  showing sample-order-invariant estimators factor uniquely through `TallyMatrix k n m`.
* `multinomialProb`, `multinomialProb_eq_multinomialMeasure_real_singleton`,
  `sum_multinomialProb_eq_one`, `tallyExpectation`,
  `tallyExpectation_eq_integral_multinomialMeasure`, `card_seqToTally_fiber`,
  `sampleExpectation_comp_seqToTally`, `sampleExpectation_eq_tallyExpectation`: multinomial
  probability mass function bridged to
  `TauCeti.Probability.multinomialMeasure`, and exact equality of
  `sampleExpectation k F (h ∘ seqToTally)` with `tallyExpectation F h`.

## Source correspondence

* `arxiv-main.tex`: Section 2.3 (`Definition 8`,
  sample-order-invariant tally-matrix expectation).

## Formalization Notes

In `Definition 9` (`arxiv-main.tex:308`), the inner product limit in
$\prod_{i=1}^n \prod_{j=1}^n (q_{i,j}!)$ uses $n$ instead of $m$; we formalize the intended
$n \times m$ product over `Fin n × Fin m`.
-/

noncomputable section

namespace Papers.arxiv_2608_16838

open scoped BigOperators Matrix NNReal
open MeasureTheory ProbabilityTheory

public section

/-! ### Tally Matrices and Sequence Factorization -/

section TallyMatrices

/-- A tally matrix (`Definition 8`, `C(k, n × m)`) is an `n × m` matrix of
nonnegative integers summing to `k`. -/
@[ext]
structure TallyMatrix (k n m : ℕ) where
  /-- Entry count matrix of the tally. -/
  toFun : Matrix (Fin n) (Fin m) ℕ
  /-- Total sample count equality. -/
  sum_eq : ∑ i : Fin n, ∑ j : Fin m, toFun i j = k

lemma TallyMatrix.entry_le {k n m : ℕ} (q : TallyMatrix k n m) (i : Fin n) (j : Fin m) :
    q.toFun i j ≤ k := by
  have h1 : q.toFun i j ≤ ∑ j' : Fin m, q.toFun i j' :=
    Finset.single_le_sum (f := fun j' ↦ q.toFun i j') (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  have h2 : (∑ j' : Fin m, q.toFun i j') ≤ ∑ i' : Fin n, ∑ j' : Fin m, q.toFun i' j' :=
    Finset.single_le_sum (f := fun i' ↦ ∑ j' : Fin m, q.toFun i' j')
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hsum := q.sum_eq
  omega

/-- Equivalence between `TallyMatrix k n m` and `Finset.piAntidiag Finset.univ k`. -/
def tallyMatrixEquivPiAntidiag (k n m : ℕ) :
    TallyMatrix k n m ≃ Finset.piAntidiag (Finset.univ : Finset (Fin n × Fin m)) k where
  toFun q := ⟨fun p ↦ q.toFun p.1 p.2,
    Finset.mem_piAntidiag.mpr ⟨by rw [Fintype.sum_prod_type]; exact q.sum_eq,
      fun _ _ ↦ Finset.mem_univ _⟩⟩
  invFun f := ⟨fun i j ↦ f.1 (i, j), by
    rw [← Fintype.sum_prod_type' (f := fun i j ↦ f.1 (i, j))]
    exact (Finset.mem_piAntidiag.mp f.2).1⟩
  left_inv _ := TallyMatrix.ext rfl
  right_inv _ := Subtype.ext rfl

instance (k n m : ℕ) : DecidableEq (TallyMatrix k n m) :=
  fun q₁ q₂ ↦ decidable_of_iff (q₁.toFun = q₂.toFun)
    ⟨fun h ↦ TallyMatrix.ext h, fun h ↦ congrArg TallyMatrix.toFun h⟩

instance (k n m : ℕ) : Fintype (TallyMatrix k n m) :=
  Fintype.ofEquiv _ (tallyMatrixEquivPiAntidiag k n m).symm

/-- Map a `k`-sample sequence `Fin k → Fin n × Fin m` to its tally matrix in `TallyMatrix k n m`.
-/
def seqToTally {k n m : ℕ} (seq : Fin k → Fin n × Fin m) : TallyMatrix k n m where
  toFun := seqTally seq
  sum_eq := by
    rw [← Fintype.sum_prod_type' (f := fun i j ↦ seqTally seq i j)]
    simp_rw [seqTally_apply]
    have hsum :
        (∑ p : Fin n × Fin m, (Finset.univ.filter (fun r : Fin k ↦ seq r = p)).card) =
          (Finset.univ : Finset (Fin k)).card := by
      symm
      exact Finset.card_eq_sum_card_fiberwise (fun r _ ↦ Finset.mem_univ (seq r))
    simpa using hsum

@[simp, grind =]
lemma seqToTally_toFun {k n m : ℕ} (seq : Fin k → Fin n × Fin m) (i : Fin n) (j : Fin m) :
    (seqToTally seq).toFun i j =
      (Finset.univ.filter fun r : Fin k ↦ seq r = (i, j)).card :=
  seqTally_apply seq i j

lemma seqToTally_comp_perm {k n m : ℕ} (seq : Fin k → Fin n × Fin m) (σ : Equiv.Perm (Fin k)) :
    seqToTally (seq ∘ σ) = seqToTally seq := by
  ext i j
  simp only [seqToTally_toFun, Function.comp_apply]
  refine Finset.card_equiv σ (fun r ↦ ?_)
  simp

private lemma exists_seq_count_eq {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ (k : ℕ) (f : ι → ℕ), ∑ a : ι, f a = k →
      ∃ seq : Fin k → ι, ∀ a : ι, (Finset.univ.filter fun r : Fin k ↦ seq r = a).card = f a
  | 0, f, hsum => by
    refine ⟨Fin.elim0, fun a ↦ ?_⟩
    have ha : f a = 0 := by
      have hle : f a ≤ ∑ a' : ι, f a' :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
      omega
    simp [ha]
  | k + 1, f, hsum => by
    have hpos : ∃ a₀ : ι, 0 < f a₀ := by
      by_contra hnone
      push Not at hnone
      have hz : ∑ a : ι, f a = 0 := Finset.sum_eq_zero fun a _ ↦ Nat.eq_zero_of_le_zero (hnone a)
      omega
    rcases hpos with ⟨a₀, ha₀⟩
    let f' : ι → ℕ := Function.update f a₀ (f a₀ - 1)
    have hsum' : ∑ a : ι, f' a = k := by
      have hupd : ∑ a : ι, f' a = (∑ a : ι, f a) - 1 := by
        rw [← Finset.add_sum_erase Finset.univ f' (Finset.mem_univ a₀),
          ← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a₀)]
        have hrest :
            ∑ a ∈ Finset.univ.erase a₀, f' a = ∑ a ∈ Finset.univ.erase a₀, f a := by
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          simp [f', Finset.ne_of_mem_erase ha]
        rw [hrest]
        simp only [f', Function.update_self]
        omega
      omega
    rcases exists_seq_count_eq k f' hsum' with ⟨seq', hseq'⟩
    refine ⟨Fin.snoc (α := fun _ ↦ ι) seq' a₀, fun a ↦ ?_⟩
    have hfilt :
        (Finset.univ.filter fun r : Fin (k + 1) ↦
          Fin.snoc (α := fun _ ↦ ι) seq' a₀ r = a).card =
          (Finset.univ.filter fun r : Fin k ↦ seq' r = a).card + if a = a₀ then 1 else 0 := by
      rw [Finset.card_filter, Fin.sum_univ_castSucc, Finset.card_filter]
      congr 1
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Fin.snoc_castSucc]
      · simp [Fin.snoc_last, eq_comm]
    rw [hfilt, hseq' a]
    by_cases ha : a = a₀
    · subst ha
      simp only [f', Function.update_self, ↓reduceIte]
      omega
    · simp [f', ha]

/-- Every tally matrix arises from at least one sample sequence. -/
theorem exists_seq_seqToTally {k n m : ℕ} (q : TallyMatrix k n m) :
    ∃ seq : Fin k → Fin n × Fin m, seqToTally seq = q := by
  have hsum : ∑ p : Fin n × Fin m, q.toFun p.1 p.2 = k := by
    rw [Fintype.sum_prod_type]
    exact q.sum_eq
  rcases exists_seq_count_eq k (fun p : Fin n × Fin m ↦ q.toFun p.1 p.2) hsum with ⟨seq, hseq⟩
  refine ⟨seq, ?_⟩
  ext i j
  simp only [seqToTally_toFun]
  exact hseq (i, j)

/-- Two sample sequences have the same tally matrix iff they differ by a sample permutation. -/
theorem exists_perm_of_seqToTally_eq {k n m : ℕ} {seq₁ seq₂ : Fin k → Fin n × Fin m}
    (h : seqToTally seq₁ = seqToTally seq₂) :
    ∃ σ : Equiv.Perm (Fin k), seq₁ ∘ σ = seq₂ := by
  have hcard : ∀ p : Fin n × Fin m,
      Fintype.card {r : Fin k // seq₁ r = p} = Fintype.card {r : Fin k // seq₂ r = p} := by
    intro p
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have h' := congrArg (fun q : TallyMatrix k n m ↦ q.toFun p.1 p.2) h
    simpa [seqToTally_toFun] using h'
  let eqv₁ : Fin k ≃ Σ p : Fin n × Fin m, {r : Fin k // seq₁ r = p} :=
    { toFun := fun r ↦ ⟨seq₁ r, ⟨r, rfl⟩⟩
      invFun := fun x ↦ x.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨p, ⟨r, hr⟩⟩ ↦ by subst hr; rfl }
  let eqv₂ : Fin k ≃ Σ p : Fin n × Fin m, {r : Fin k // seq₂ r = p} :=
    { toFun := fun r ↦ ⟨seq₂ r, ⟨r, rfl⟩⟩
      invFun := fun x ↦ x.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨p, ⟨r, hr⟩⟩ ↦ by subst hr; rfl }
  let mid : (Σ p : Fin n × Fin m, {r : Fin k // seq₂ r = p}) ≃
      (Σ p : Fin n × Fin m, {r : Fin k // seq₁ r = p}) :=
    Equiv.sigmaCongrRight fun p ↦ Fintype.equivOfCardEq (hcard p).symm
  let σ : Equiv.Perm (Fin k) := (eqv₂.trans mid).trans eqv₁.symm
  refine ⟨σ, ?_⟩
  funext r
  dsimp only [Function.comp_apply, σ, Equiv.trans_apply, eqv₂, eqv₁, mid]
  exact ((Fintype.equivOfCardEq (hcard (seq₂ r)).symm) ⟨r, rfl⟩).2

/-- A `k`-sample estimator is sample-order-invariant iff it factors through `seqToTally`. -/
theorem isSampleOrderInvariant_iff_exists_tally {k n m : ℕ}
    (g : (Fin k → Fin n × Fin m) → ℝ) :
    IsSampleOrderInvariant g ↔ ∃ h : TallyMatrix k n m → ℝ, g = h ∘ seqToTally := by
  constructor
  · intro hg
    rw [isSampleOrderInvariant_iff] at hg
    classical
    refine ⟨fun q ↦ if hq : ∃ seq, seqToTally seq = q then g hq.choose else 0, ?_⟩
    funext seq
    dsimp only [Function.comp_apply]
    split_ifs with hq
    · rcases exists_perm_of_seqToTally_eq hq.choose_spec with ⟨σ, hσ⟩
      exact ((hg hq.choose σ).symm.trans (congrArg g hσ)).symm
    · exact absurd ⟨seq, rfl⟩ hq
  · rintro ⟨h, rfl⟩
    rw [isSampleOrderInvariant_iff]
    intro seq σ
    simp [seqToTally_comp_perm]

/-! ### Multinomial Distribution and Tally Expectations -/

/-- Multinomial probability of observing tally matrix `q` from `k` i.i.d. draws of `F`. -/
def multinomialProb {k n m : ℕ} (F : PMF (Fin n × Fin m)) (q : TallyMatrix k n m) : ℝ :=
  ((k.factorial : ℝ) / (∏ i : Fin n, ∏ j : Fin m, ((q.toFun i j).factorial : ℝ))) *
    (∏ i : Fin n, ∏ j : Fin m, (jointMatrix F i j) ^ (q.toFun i j))

lemma multinomialProb_def {k n m : ℕ} (F : PMF (Fin n × Fin m)) (q : TallyMatrix k n m) :
    multinomialProb F q =
      ((k.factorial : ℝ) / (∏ i : Fin n, ∏ j : Fin m, ((q.toFun i j).factorial : ℝ))) *
        (∏ i : Fin n, ∏ j : Fin m, (jointMatrix F i j) ^ (q.toFun i j)) := (rfl)

lemma multinomialProb_nonneg {k n m : ℕ} (F : PMF (Fin n × Fin m)) (q : TallyMatrix k n m) :
    0 ≤ multinomialProb F q := by
  rw [multinomialProb_def]
  refine mul_nonneg (div_nonneg (Nat.cast_nonneg _) ?_) ?_
  · exact Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun j _ ↦ Nat.cast_nonneg _
  · exact Finset.prod_nonneg fun i _ ↦ Finset.prod_nonneg fun j _ ↦
      pow_nonneg (jointMatrix_nonneg F i j) _

/-- Bridge between `multinomialProb F q` and `TauCeti.Probability.multinomialMeasure`. -/
theorem multinomialProb_eq_multinomialMeasure_real_singleton {k n m : ℕ}
    (F : PMF (Fin n × Fin m)) (q : TallyMatrix k n m) :
    multinomialProb F q =
      (TauCeti.Probability.multinomialMeasure k (toJointStdSimplex F)).real
        {fun p : Fin n × Fin m ↦ q.toFun p.1 p.2} := by
  rw [TauCeti.Probability.multinomialMeasure_real_singleton]
  have hsum : (∑ p : Fin n × Fin m, q.toFun p.1 p.2) = k := by
    rw [Fintype.sum_prod_type]
    exact q.sum_eq
  simp only [hsum, ↓reduceIte, multinomialProb_def]
  congr 1
  · congr 1
    rw [Fintype.prod_prod_type' (f := fun i j ↦ ((q.toFun i j).factorial : ℝ))]
  · rw [← Fintype.prod_prod_type' (f := fun i j ↦ (jointMatrix F i j) ^ (q.toFun i j))]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    simp [toJointStdSimplex_weights, jointMatrix_apply]

lemma sum_multinomialProb_eq_one {k n m : ℕ} (F : PMF (Fin n × Fin m)) :
    ∑ q : TallyMatrix k n m, multinomialProb F q = 1 := by
  have hsum := TauCeti.Probability.sum_multinomialWeightReal_eq_one k (toJointStdSimplex F)
  rw [← hsum]
  refine Finset.sum_bij (fun (q : TallyMatrix k n m) _ ↦ fun p : Fin n × Fin m ↦ q.toFun p.1 p.2)
    (fun q _ ↦ (@Finset.mem_piAntidiag _ _ (Classical.decEq _) _ _ _ Finset.univ k _).mpr
      ⟨by rw [Fintype.sum_prod_type]; exact q.sum_eq, fun _ _ ↦ Finset.mem_univ _⟩)
    (fun q₁ _ q₂ _ h ↦ by ext i j; exact congr_fun h (i, j))
    (fun f hf ↦ ⟨⟨fun i j ↦ f (i, j), by
        rw [← Fintype.sum_prod_type' (f := fun i j ↦ f (i, j))]
        exact ((@Finset.mem_piAntidiag _ _ (Classical.decEq _) _ _ _ Finset.univ k _).mp hf).1⟩,
      Finset.mem_univ _, by funext p; rfl⟩)
    fun q _ ↦ ?_
  rw [TauCeti.Probability.multinomialWeightReal_def, multinomialProb_def]
  have hspec : Nat.multinomial Finset.univ (fun p : Fin n × Fin m ↦ q.toFun p.1 p.2) *
      (∏ p : Fin n × Fin m, (q.toFun p.1 p.2).factorial) = k.factorial := by
    have hs := Nat.multinomial_spec Finset.univ (fun p : Fin n × Fin m ↦ q.toFun p.1 p.2)
    have hq : ∑ p : Fin n × Fin m, q.toFun p.1 p.2 = k := by
      rw [Fintype.sum_prod_type]
      exact q.sum_eq
    simpa [hq, mul_comm] using hs
  have hden : (∏ i : Fin n, ∏ j : Fin m, ((q.toFun i j).factorial : ℝ)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
    exact_mod_cast Nat.factorial_ne_zero _
  have hcoef :
      (k.factorial : ℝ) / (∏ i : Fin n, ∏ j : Fin m, ((q.toFun i j).factorial : ℝ)) =
        (Nat.multinomial Finset.univ (fun p : Fin n × Fin m ↦ q.toFun p.1 p.2) : ℝ) := by
    rw [div_eq_iff hden]
    have hspecR : (Nat.multinomial Finset.univ (fun p : Fin n × Fin m ↦ q.toFun p.1 p.2) : ℝ) *
        (∏ p : Fin n × Fin m, ((q.toFun p.1 p.2).factorial : ℝ)) = (k.factorial : ℝ) := by
      exact_mod_cast hspec
    rw [← Fintype.prod_prod_type' (f := fun i j ↦ ((q.toFun i j).factorial : ℝ))]
    exact hspecR.symm
  rw [hcoef]
  congr 1
  rw [← Fintype.prod_prod_type' (f := fun i j ↦ (jointMatrix F i j) ^ (q.toFun i j))]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  simp [toJointStdSimplex_weights, jointMatrix_apply]

/-- Expectation of a tally-matrix function `h` under `multinomialProb F`. -/
def tallyExpectation {k n m : ℕ} (F : PMF (Fin n × Fin m)) (h : TallyMatrix k n m → ℝ) : ℝ :=
  ∑ q : TallyMatrix k n m, multinomialProb F q * h q

lemma tallyExpectation_def {k n m : ℕ} (F : PMF (Fin n × Fin m)) (h : TallyMatrix k n m → ℝ) :
    tallyExpectation F h = ∑ q : TallyMatrix k n m, multinomialProb F q * h q := (rfl)

lemma tallyExpectation_add {k n m : ℕ} (F : PMF (Fin n × Fin m))
    (h₁ h₂ : TallyMatrix k n m → ℝ) :
    tallyExpectation F (fun q ↦ h₁ q + h₂ q) =
      tallyExpectation F h₁ + tallyExpectation F h₂ := by
  simp only [tallyExpectation_def, mul_add, Finset.sum_add_distrib]

lemma tallyExpectation_sub {k n m : ℕ} (F : PMF (Fin n × Fin m))
    (h₁ h₂ : TallyMatrix k n m → ℝ) :
    tallyExpectation F (fun q ↦ h₁ q - h₂ q) =
      tallyExpectation F h₁ - tallyExpectation F h₂ := by
  simp only [tallyExpectation_def, mul_sub, Finset.sum_sub_distrib]

lemma tallyExpectation_smul {k n m : ℕ} (F : PMF (Fin n × Fin m)) (c : ℝ)
    (h : TallyMatrix k n m → ℝ) :
    tallyExpectation F (fun q ↦ c * h q) = c * tallyExpectation F h := by
  simp only [tallyExpectation_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  ring

lemma tallyExpectation_const {k n m : ℕ} (F : PMF (Fin n × Fin m)) (c : ℝ) :
    tallyExpectation (k := k) F (fun _ ↦ c) = c := by
  rw [tallyExpectation_def]
  simp_rw [← Finset.sum_mul]
  rw [sum_multinomialProb_eq_one, one_mul]

lemma tallyExpectation_mono {k n m : ℕ} (F : PMF (Fin n × Fin m))
    {h₁ h₂ : TallyMatrix k n m → ℝ} (hle : ∀ q, h₁ q ≤ h₂ q) :
    tallyExpectation F h₁ ≤ tallyExpectation F h₂ :=
  Finset.sum_le_sum fun q _ ↦ mul_le_mul_of_nonneg_left (hle q) (multinomialProb_nonneg F q)

/-- `tallyExpectation` equals the integral against `TauCeti.Probability.multinomialMeasure`. -/
theorem tallyExpectation_eq_integral_multinomialMeasure {k n m : ℕ} (F : PMF (Fin n × Fin m))
    (h : TallyMatrix k n m → ℝ) :
    tallyExpectation F h =
      ∫ f : (Fin n × Fin m) → ℕ,
        (if hf : ∑ p, f p = k then
          h ⟨fun i j ↦ f (i, j), by
            rw [← Fintype.sum_prod_type' (f := fun i j ↦ f (i, j))]; exact hf⟩
        else 0) ∂TauCeti.Probability.multinomialMeasure k (toJointStdSimplex F) := by
  rw [TauCeti.Probability.integral_multinomialMeasure, tallyExpectation_def]
  refine Finset.sum_bij (fun (q : TallyMatrix k n m) _ ↦ fun p : Fin n × Fin m ↦ q.toFun p.1 p.2)
    (fun q _ ↦ (@Finset.mem_piAntidiag _ _ (Classical.decEq _) _ _ _ Finset.univ k _).mpr
      ⟨by rw [Fintype.sum_prod_type]; exact q.sum_eq, fun _ _ ↦ Finset.mem_univ _⟩)
    (fun q₁ _ q₂ _ h ↦ by ext i j; exact congr_fun h (i, j))
    (fun f hf ↦ ⟨⟨fun i j ↦ f (i, j), by
        rw [← Fintype.sum_prod_type' (f := fun i j ↦ f (i, j))]
        exact ((@Finset.mem_piAntidiag _ _ (Classical.decEq _) _ _ _ Finset.univ k _).mp hf).1⟩,
      Finset.mem_univ _, by funext p; rfl⟩)
    fun q _ ↦ ?_
  have hq : ∑ p : Fin n × Fin m, q.toFun p.1 p.2 = k := by
    rw [Fintype.sum_prod_type]
    exact q.sum_eq
  rw [dite_eq_left_of_eq_true (eq_true hq), smul_eq_mul]
  have hwt : multinomialProb F q =
      TauCeti.Probability.multinomialWeightReal (toJointStdSimplex F).weights
        (fun p : Fin n × Fin m ↦ q.toFun p.1 p.2) := by
    have hm := multinomialProb_eq_multinomialMeasure_real_singleton F q
    simp only [Measure.real_def, TauCeti.Probability.multinomialMeasure_singleton,
      hq, ↓reduceIte, TauCeti.Probability.multinomialWeight_toReal] at hm
    exact hm
  rw [hwt]

private lemma card_fiber_count_mul_prod_factorial {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ (k : ℕ) (f : ι → ℕ), ∑ a : ι, f a = k →
      (Finset.univ.filter (fun seq : Fin k → ι ↦
          ∀ a : ι, (Finset.univ.filter fun r : Fin k ↦ seq r = a).card = f a)).card *
        (∏ a : ι, (f a).factorial) = k.factorial
  | 0, f, hsum => by
    have hf : ∀ a : ι, f a = 0 := fun a ↦ by
      have hle : f a ≤ ∑ a' : ι, f a' :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ a)
      omega
    have hfilt :
        (Finset.univ.filter (fun seq : Fin 0 → ι ↦
            ∀ a : ι, (Finset.univ.filter fun r : Fin 0 ↦ seq r = a).card = f a)).card = 1 := by
      have heq : (Finset.univ.filter (fun seq : Fin 0 → ι ↦
          ∀ a : ι, (Finset.univ.filter fun r : Fin 0 ↦ seq r = a).card = f a)) =
            Finset.univ := by
        ext seq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        intro a
        simp [hf a]
      rw [heq, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_zero]
    rw [hfilt, one_mul, Nat.factorial_zero]
    exact Finset.prod_eq_one fun a _ ↦ by simp [hf a]
  | k + 1, f, hsum => by
    let fiber := Finset.univ.filter (fun seq : Fin (k + 1) → ι ↦
      ∀ a : ι, (Finset.univ.filter fun r : Fin (k + 1) ↦ seq r = a).card = f a)
    have hpart :
        fiber.card = ∑ a₀ : ι, (fiber.filter fun seq ↦ seq (Fin.last k) = a₀).card := by
      rw [Finset.card_eq_sum_card_fiberwise (fun seq _ ↦ Finset.mem_univ (seq (Fin.last k)))]
    have hterm : ∀ a₀ : ι,
        (fiber.filter fun seq ↦ seq (Fin.last k) = a₀).card * (∏ a : ι, (f a).factorial) =
          f a₀ * k.factorial := by
      intro a₀
      by_cases ha₀ : f a₀ = 0
      · have hempty : fiber.filter (fun seq ↦ seq (Fin.last k) = a₀) = ∅ := by
          ext seq
          simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, fiber,
            Finset.mem_univ, true_and]
          intro hcnt heq
          have hc : 1 ≤ (Finset.univ.filter fun r : Fin (k + 1) ↦ seq r = a₀).card :=
            Finset.card_pos.mpr ⟨Fin.last k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩⟩
          rw [hcnt a₀, ha₀] at hc
          omega
        rw [hempty, Finset.card_empty, zero_mul, ha₀, zero_mul]
      · let f' : ι → ℕ := Function.update f a₀ (f a₀ - 1)
        let fiber' := Finset.univ.filter (fun seq' : Fin k → ι ↦
          ∀ a : ι, (Finset.univ.filter fun r : Fin k ↦ seq' r = a).card = f' a)
        have hsum' : ∑ a : ι, f' a = k := by
          rw [← Finset.add_sum_erase Finset.univ f' (Finset.mem_univ a₀),
            ← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a₀)] at *
          have hrest :
              ∑ a ∈ Finset.univ.erase a₀, f' a = ∑ a ∈ Finset.univ.erase a₀, f a :=
            Finset.sum_congr rfl fun a ha ↦ by simp [f', Finset.ne_of_mem_erase ha]
          simp only [f', Function.update_self] at *
          omega
        have hcnt_rel : ∀ (seq' : Fin k → ι) (a : ι),
            (Finset.univ.filter fun r : Fin (k + 1) ↦
              Fin.snoc (α := fun _ ↦ ι) seq' a₀ r = a).card =
              (Finset.univ.filter fun r : Fin k ↦ seq' r = a).card +
                if a = a₀ then 1 else 0 := by
          intro seq' a
          rw [Finset.card_filter, Fin.sum_univ_castSucc, Finset.card_filter]
          congr 1
          · refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Fin.snoc_castSucc]
          · simp [Fin.snoc_last, eq_comm]
        have hbij : (fiber.filter fun seq ↦ seq (Fin.last k) = a₀).card = fiber'.card := by
          refine Finset.card_bij (fun seq _ ↦ Fin.init seq) (fun seq hseq ↦ ?_)
            (fun s₁ h₁ s₂ h₂ hinit ↦ ?_) (fun seq' hseq' ↦ ?_)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, fiber, fiber'] at hseq ⊢
            rcases hseq with ⟨hcnt, hlast⟩
            intro a
            have hsnoc : Fin.snoc (α := fun _ ↦ ι) (Fin.init seq) a₀ = seq := by
              rw [← hlast]
              exact Fin.snoc_init_self seq
            have ha' := hcnt a
            rw [← hsnoc, hcnt_rel] at ha'
            by_cases ha : a = a₀
            · subst ha
              simp only [f', Function.update_self, ↓reduceIte] at ha' ⊢
              omega
            · simp only [f', ha, ↓reduceIte, Function.update_of_ne ha, add_zero] at ha' ⊢
              exact ha'
          · simp only [Finset.mem_filter, fiber] at h₁ h₂
            rw [← Fin.snoc_init_self s₁, ← Fin.snoc_init_self s₂, h₁.2, h₂.2, hinit]
          · refine ⟨Fin.snoc (α := fun _ ↦ ι) seq' a₀, ?_, Fin.init_snoc _ _⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, fiber, fiber'] at hseq' ⊢
            refine ⟨fun a ↦ ?_, Fin.snoc_last _ _⟩
            rw [hcnt_rel, hseq' a]
            by_cases ha : a = a₀
            · subst ha
              simp only [f', Function.update_self, ↓reduceIte]
              omega
            · simp [f', ha]
        have hIH := card_fiber_count_mul_prod_factorial k f' hsum'
        have hprod :
            ∏ a : ι, (f a).factorial = f a₀ * ∏ a : ι, (f' a).factorial := by
          rw [← Finset.mul_prod_erase Finset.univ (fun a ↦ (f a).factorial) (Finset.mem_univ a₀),
            ← Finset.mul_prod_erase Finset.univ (fun a ↦ (f' a).factorial) (Finset.mem_univ a₀)]
          have hrest :
              ∏ a ∈ Finset.univ.erase a₀, (f a).factorial =
                ∏ a ∈ Finset.univ.erase a₀, (f' a).factorial :=
            Finset.prod_congr rfl fun a ha ↦ by simp [f', Finset.ne_of_mem_erase ha]
          rw [hrest]
          simp only [f', Function.update_self]
          have hfac : (f a₀).factorial = f a₀ * (f a₀ - 1).factorial := by
            obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero ha₀
            rw [hc, Nat.factorial_succ]
            simp
          rw [hfac, mul_assoc]
        rw [hbij, hprod]
        calc
          fiber'.card * (f a₀ * ∏ a : ι, (f' a).factorial)
            = f a₀ * (fiber'.card * ∏ a : ι, (f' a).factorial) := by ring
          _ = f a₀ * k.factorial := by rw [hIH]
    rw [hpart, Finset.sum_mul]
    simp_rw [hterm]
    rw [← Finset.sum_mul, hsum, Nat.factorial_succ]

/-- Number of length-`k` sequences realizing tally matrix `q` equals the multinomial coefficient.
-/
theorem card_seqToTally_fiber {k n m : ℕ} (q : TallyMatrix k n m) :
    ((Finset.univ.filter fun seq : Fin k → Fin n × Fin m ↦ seqToTally seq = q).card : ℝ) =
      (k.factorial : ℝ) / (∏ i : Fin n, ∏ j : Fin m, ((q.toFun i j).factorial : ℝ)) := by
  let f : Fin n × Fin m → ℕ := fun p ↦ q.toFun p.1 p.2
  have hsum : ∑ p : Fin n × Fin m, f p = k := by
    rw [Fintype.sum_prod_type]
    exact q.sum_eq
  have hnat := card_fiber_count_mul_prod_factorial k f hsum
  have hfilt :
      (Finset.univ.filter fun seq : Fin k → Fin n × Fin m ↦ seqToTally seq = q) =
        Finset.univ.filter (fun seq : Fin k → Fin n × Fin m ↦
          ∀ p : Fin n × Fin m, (Finset.univ.filter fun r : Fin k ↦ seq r = p).card = f p) := by
    ext seq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, TallyMatrix.ext_iff, f]
    constructor
    · intro h ⟨i, j⟩
      have hij := congrArg (fun M : Matrix (Fin n) (Fin m) ℕ ↦ M i j) h
      simpa [seqToTally_toFun] using hij
    · intro h
      ext i j
      simp only [seqToTally_toFun]
      exact h (i, j)
  rw [hfilt]
  have hden : (∏ i : Fin n, ∏ j : Fin m, ((q.toFun i j).factorial : ℝ)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
    exact_mod_cast Nat.factorial_ne_zero _
  rw [eq_div_iff hden]
  have hreal :
      ((Finset.univ.filter (fun seq : Fin k → Fin n × Fin m ↦
          ∀ p : Fin n × Fin m,
            (Finset.univ.filter fun r : Fin k ↦ seq r = p).card = f p)).card : ℝ) *
        (∏ p : Fin n × Fin m, ((f p).factorial : ℝ)) = (k.factorial : ℝ) := by
    exact_mod_cast hnat
  rw [← Fintype.prod_prod_type' (f := fun i j ↦ ((q.toFun i j).factorial : ℝ))]
  exact hreal

/-- Expectation of `h ∘ seqToTally` over i.i.d. sequences equals `tallyExpectation F h`. -/
theorem sampleExpectation_comp_seqToTally {k n m : ℕ} (F : PMF (Fin n × Fin m))
    (h : TallyMatrix k n m → ℝ) :
    sampleExpectation k F (h ∘ seqToTally) = tallyExpectation F h := by
  rw [sampleExpectation_def, tallyExpectation_def]
  have hseq_prod : ∀ seq : Fin k → Fin n × Fin m,
      (∏ r : Fin k, jointMatrix F (seq r).1 (seq r).2) =
        ∏ i : Fin n, ∏ j : Fin m, (jointMatrix F i j) ^ ((seqToTally seq).toFun i j) := by
    intro seq
    rw [← Fintype.prod_prod_type'
      (f := fun i j ↦ (jointMatrix F i j) ^ ((seqToTally seq).toFun i j))]
    have hfib := Finset.prod_fiberwise (Finset.univ : Finset (Fin k)) seq
      (fun r ↦ jointMatrix F (seq r).1 (seq r).2)
    rw [← hfib]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    have hconst :
        (∏ r ∈ Finset.univ.filter (fun r : Fin k ↦ seq r = p),
            jointMatrix F (seq r).1 (seq r).2) =
          ∏ _r ∈ Finset.univ.filter (fun r : Fin k ↦ seq r = p), jointMatrix F p.1 p.2 := by
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      rw [(Finset.mem_filter.mp hr).2]
    rw [hconst, Finset.prod_const, seqToTally_toFun]
  have hsplit :
      (∑ seq : Fin k → Fin n × Fin m,
          (∏ r : Fin k, jointMatrix F (seq r).1 (seq r).2) * h (seqToTally seq)) =
        ∑ q : TallyMatrix k n m,
          ∑ _seq ∈ Finset.univ.filter (fun seq : Fin k → Fin n × Fin m ↦ seqToTally seq = q),
            (∏ i : Fin n, ∏ j : Fin m, (jointMatrix F i j) ^ (q.toFun i j)) * h q := by
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin k → Fin n × Fin m)) seqToTally]
    refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun seq hseq ↦ ?_
    have hq := (Finset.mem_filter.mp hseq).2
    rw [hseq_prod seq, hq]
  dsimp only [Function.comp_apply]
  rw [hsplit]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.sum_const, nsmul_eq_mul, card_seqToTally_fiber q, multinomialProb_def]
  ring

/-- Any sample-order-invariant estimator has its expectation given by `tallyExpectation`. -/
theorem sampleExpectation_eq_tallyExpectation {k n m : ℕ} (F : PMF (Fin n × Fin m))
    {g : (Fin k → Fin n × Fin m) → ℝ} (hg : IsSampleOrderInvariant g) :
    ∃ h : TallyMatrix k n m → ℝ,
      g = h ∘ seqToTally ∧ sampleExpectation k F g = tallyExpectation F h := by
  rcases (isSampleOrderInvariant_iff_exists_tally g).mp hg with ⟨h, rfl⟩
  exact ⟨h, rfl, sampleExpectation_comp_seqToTally F h⟩

/-- Tally-matrix unbiasedness predicate for sample-order-invariant estimators. -/
def IsTallyUnbiasedEstimator {k n m : ℕ} (h : TallyMatrix k n m → ℝ)
    (G : PMF (Fin n × Fin m) → ℝ) : Prop :=
  ∀ F : PMF (Fin n × Fin m), G F = tallyExpectation F h

lemma isTallyUnbiasedEstimator_iff {k n m : ℕ} (h : TallyMatrix k n m → ℝ)
    (G : PMF (Fin n × Fin m) → ℝ) :
    IsTallyUnbiasedEstimator h G ↔ IsUnbiasedEstimator (h ∘ seqToTally) G := by
  simp only [IsTallyUnbiasedEstimator, isUnbiasedEstimator_iff, sampleExpectation_comp_seqToTally]

end TallyMatrices

end

end Papers.arxiv_2608_16838
