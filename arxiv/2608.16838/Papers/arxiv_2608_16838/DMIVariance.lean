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
public import Papers.arxiv_2608_16838.SmallSampleUniqueness
public import Papers.arxiv_2608_16838.ConvexMinimal
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Sample Variance and Convergence Rates of the Binary DMI Estimator

Appendix D of Aznag, Bowers,
Cummings, Hartline, vonAllmen, and Waggoner, "Sample Complexity of Peer Prediction"
(`arXiv:2608.16838v1`).

## Main declarations

* `descPoly`, `descPoly_natCast`: falling-factorial polynomial over `ℝ` and coincidence with
  `Nat.descFactorial` on natural numbers.
* `sampleExpectation_descPoly_tally`: four-cell falling-factorial multinomial moment identity.
* `dmiVarianceFormulaDesc`, `dmiVarianceFormulaFact`, `sampleVariance_convexMinimalDMI_eq_desc`,
  `sampleVariance_convexMinimalDMI_eq_fact`: exact finite-sample variance formulas for
  `convexMinimalDMI k` in falling-factorial (`4 ≤ k`) and factorial-ratio (`8 ≤ k`) form.
* `sampleVariance_convexMinimalDMI_mul_le`, `sampleVariance_convexMinimalDMI_isBigO`: general
  $O(1/k)$ variance convergence rate.
* `uniformTwo`, `sampleVariance_convexMinimalDMI_special_mul_sq_le`,
  `sampleVariance_convexMinimalDMI_special_isBigO`: $O(1/k^2)$ variance convergence rate for
  `diagUniformTwo`, `antiDiagUniformTwo`, and `uniformTwo`.

## Source correspondence

* `app-convergence-rate.tex`: Appendix D.

All proofs rely solely on standard Lean axioms.
-/

noncomputable section

namespace Papers.arxiv_2608_16838

open scoped BigOperators Matrix
open Asymptotics Filter ProbabilityTheory

public section

/-! ### Falling-Factorial Polynomials and Multinomial Moments -/

section FallingFactorialMoments

/-- Falling-factorial polynomial $x^{\underline{r}} = x(x - 1)\cdots(x - r + 1)$ over `ℝ`. -/
def descPoly (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | r + 1 => descPoly x r * (x - r)

@[simp, grind =]
lemma descPoly_zero (x : ℝ) : descPoly x 0 = 1 := (rfl)

@[simp, grind =]
lemma descPoly_succ (x : ℝ) (r : ℕ) : descPoly x (r + 1) = descPoly x r * (x - r) := (rfl)

/-- On natural numbers cast to `ℝ`, `descPoly` agrees with `Nat.descFactorial`. -/
theorem descPoly_natCast (n r : ℕ) : descPoly (n : ℝ) r = (n.descFactorial r : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [descPoly_succ, ih, Nat.descFactorial_succ, Nat.cast_mul]
    rcases lt_trichotomy r n with hrn | rfl | hnr
    · rw [Nat.cast_sub (le_of_lt hrn)]
      ring
    · simp
    · have h0 : n.descFactorial r = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hnr
      rw [h0]
      simp

private lemma sampleExpectation_finset_sum {k n m : ℕ} {ι : Type*} (s : Finset ι)
    (F : PMF (Fin n × Fin m)) (f : ι → (Fin k → Fin n × Fin m) → ℝ) :
    sampleExpectation k F (fun seq ↦ ∑ i ∈ s, f i seq) =
      ∑ i ∈ s, sampleExpectation k F (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using sampleExpectation_const k F 0
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [sampleExpectation_add, ih]

private lemma sampleExpectation_list_sum {k : ℕ} (F : PMF (Fin 2 × Fin 2))
    (l : List ((Fin k → Fin 2 × Fin 2) → ℝ)) :
    sampleExpectation k F (fun seq ↦ (l.map fun g ↦ g seq).sum) =
      (l.map fun g ↦ sampleExpectation k F g).sum := by
  induction l with
  | nil => simpa using sampleExpectation_const k F 0
  | cons g gs ih => simp only [List.map_cons, List.sum_cons, sampleExpectation_add, ih]

private lemma sampleExpectation_embedding_indicator_fin {k n m M : ℕ} (F : PMF (Fin n × Fin m))
    (e : Fin M ↪ Fin k) (v : Fin M → Fin n × Fin m) :
    sampleExpectation k F
        (fun seq ↦ if ∀ t : Fin M, seq (e t) = v t then (1 : ℝ) else 0) =
      ∏ t : Fin M, jointMatrix F (v t).1 (v t).2 := by
  classical
  let w : Fin k → (Fin n × Fin m) → ℝ := fun r p ↦
    if h : ∃ t : Fin M, e t = r then
      if p = v h.choose then jointMatrix F p.1 p.2 else 0
    else jointMatrix F p.1 p.2
  have hseq : ∀ seq : Fin k → Fin n × Fin m,
      (∏ r : Fin k, jointMatrix F (seq r).1 (seq r).2) *
        (if ∀ t : Fin M, seq (e t) = v t then (1 : ℝ) else 0) =
      ∏ r : Fin k, w r (seq r) := by
    intro seq
    by_cases hall : ∀ t : Fin M, seq (e t) = v t
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hall hn), mul_one]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      dsimp only [w]
      split_ifs with hr hEq
      · rfl
      · exfalso
        have h' : seq r = seq (e hr.choose) := congrArg seq hr.choose_spec.symm
        exact hEq (h'.trans (hall hr.choose))
      · rfl
    · rw [ite_eq_right_iff.mpr (fun hy ↦ absurd hy hall), mul_zero]
      push Not at hall
      rcases hall with ⟨t, ht⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ (e t)) ?_
      dsimp only [w]
      have hex : ∃ t' : Fin M, e t' = e t := ⟨t, rfl⟩
      simp only [hex, ↓reduceDIte]
      have hch : hex.choose = t := e.injective hex.choose_spec
      rw [hch]
      exact ite_eq_right_iff.mpr (fun hEq ↦ absurd hEq ht)
  rw [sampleExpectation_def]
  simp_rw [hseq]
  rw [← Fintype.prod_sum w]
  have hsum_r : ∀ r : Fin k, (∑ p : Fin n × Fin m, w r p) =
      if h : ∃ t : Fin M, e t = r then jointMatrix F (v h.choose).1 (v h.choose).2 else 1 := by
    intro r
    dsimp only [w]
    split_ifs with hr
    · simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · rw [Fintype.sum_prod_type]
      exact sum_jointMatrix F
  simp_rw [hsum_r]
  have hsplit := Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (Fin k)))
    (p := fun r ↦ ∃ t : Fin M, e t = r)
    (f := fun r ↦ if h : ∃ t : Fin M, e t = r then
      jointMatrix F (v h.choose).1 (v h.choose).2 else 1)
  rw [← hsplit]
  have hnot : (∏ r ∈ Finset.univ.filter (fun r ↦ ¬ ∃ t : Fin M, e t = r),
      if h : ∃ t : Fin M, e t = r then jointMatrix F (v h.choose).1 (v h.choose).2 else 1) = 1 := by
    refine Finset.prod_eq_one fun r hr ↦ ?_
    have hnr : ¬ ∃ t : Fin M, e t = r := (Finset.mem_filter.mp hr).2
    simp only [hnr, ↓reduceDIte]
  rw [hnot, mul_one]
  have hfilt : Finset.univ.filter (fun r : Fin k ↦ ∃ t : Fin M, e t = r) =
      Finset.univ.image e := by
    ext r
    simp
  rw [hfilt, Finset.prod_image (fun _ _ _ _ h ↦ e.injective h)]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  have hex : ∃ t' : Fin M, e t' = e t := ⟨t, rfl⟩
  simp only [hex, ↓reduceDIte]
  have hch : hex.choose = t := e.injective hex.choose_spec
  rw [hch]

private lemma sampleExpectation_card_embedding_fin {k n m M : ℕ} (F : PMF (Fin n × Fin m))
    (v : Fin M → Fin n × Fin m) :
    sampleExpectation k F (fun seq ↦
        ((Finset.univ.filter fun e : Fin M ↪ Fin k ↦ ∀ t : Fin M, seq (e t) = v t).card : ℝ)) =
      (k.descFactorial M : ℝ) * ∏ t : Fin M, jointMatrix F (v t).1 (v t).2 := by
  classical
  have hcard : ∀ seq : Fin k → Fin n × Fin m,
      ((Finset.univ.filter fun e : Fin M ↪ Fin k ↦ ∀ t : Fin M, seq (e t) = v t).card : ℝ) =
      ∑ e : Fin M ↪ Fin k, if ∀ t : Fin M, seq (e t) = v t then (1 : ℝ) else 0 := by
    intro seq
    rw [Finset.sum_boole]
  simp_rw [hcard]
  rw [sampleExpectation_finset_sum]
  simp_rw [sampleExpectation_embedding_indicator_fin]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_embedding_eq,
    Fintype.card_fin, Fintype.card_fin]

private lemma card_embedding_eq_prod_descPoly {α : Type*} [Fintype α] [DecidableEq α]
    (k : ℕ) : ∀ (M : ℕ) (seq : Fin k → α) (v : Fin M → α),
    ((Finset.univ.filter fun e : Fin M ↪ Fin k ↦ ∀ t : Fin M, seq (e t) = v t).card : ℝ) =
      ∏ a : α, descPoly
        ((Finset.univ.filter fun r : Fin k ↦ seq r = a).card : ℝ)
        (Finset.univ.filter fun t : Fin M ↦ v t = a).card
  | 0, seq, v => by
    have hfilt : (Finset.univ.filter fun e : Fin 0 ↪ Fin k ↦ ∀ t : Fin 0, seq (e t) = v t) =
        Finset.univ := by
      ext e
      simp
    rw [hfilt, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin,
      Nat.descFactorial_zero, Nat.cast_one]
    symm
    refine Finset.prod_eq_one fun a _ ↦ ?_
    have hempty : (Finset.univ.filter fun t : Fin 0 ↦ v t = a) = ∅ := by
      ext t
      exact Fin.elim0 t
    rw [hempty, Finset.card_empty, descPoly_zero]
  | M + 1, seq, v => by
    let v' : Fin M → α := fun t ↦ v t.castSucc
    let p₀ : α := v (Fin.last M)
    let E_succ : Finset (Fin (M + 1) ↪ Fin k) :=
      Finset.univ.filter fun e ↦ ∀ t, seq (e t) = v t
    let E_prev : Finset (Fin M ↪ Fin k) :=
      Finset.univ.filter fun e' ↦ ∀ t, seq (e' t) = v' t
    let S_p : Finset (Fin k) := Finset.univ.filter fun r ↦ seq r = p₀
    let T_p : Finset (Fin M) := Finset.univ.filter fun t ↦ v' t = p₀
    let F_fib : (Fin M ↪ Fin k) → Finset (Fin k) := fun e' ↦ S_p \ Finset.univ.image e'
    have hinter : ∀ e' ∈ E_prev, (S_p ∩ Finset.univ.image e').card = T_p.card := by
      intro e' he'
      have he'_spec := (Finset.mem_filter.mp he').2
      refine (Finset.card_bij (fun t _ ↦ e' t) ?_ ?_ ?_).symm
      · intro t ht
        rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_image]
        exact ⟨⟨Finset.mem_univ _, (he'_spec t).trans (Finset.mem_filter.mp ht).2⟩,
          ⟨t, Finset.mem_univ t, rfl⟩⟩
      · intro t₁ _ t₂ _ h
        exact e'.injective h
      · intro r hr
        rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_image] at hr
        rcases hr with ⟨⟨_, hrs⟩, ⟨t, _, rfl⟩⟩
        exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (he'_spec t).symm.trans hrs⟩, rfl⟩
    have hfib_card : ∀ e' ∈ E_prev, (F_fib e').card = S_p.card - T_p.card := by
      intro e' he'
      have hadd := Finset.card_sdiff_add_card_inter S_p (Finset.univ.image e')
      rw [hinter e' he'] at hadd
      dsimp only [F_fib]
      omega
    have hsigma_card : (E_prev.sigma F_fib).card = E_prev.card * (S_p.card - T_p.card) := by
      rw [Finset.card_sigma, Finset.sum_congr rfl hfib_card, Finset.sum_const, smul_eq_mul]
    have hbij : E_succ.card = (E_prev.sigma F_fib).card := by
      refine Finset.card_bij
        (fun e _ ↦ ⟨⟨fun t ↦ e t.castSucc, e.injective.comp (Fin.castSucc_injective M)⟩,
          e (Fin.last M)⟩) ?_ ?_ ?_
      · intro e he
        have he_spec := (Finset.mem_filter.mp he).2
        rw [Finset.mem_sigma, Finset.mem_filter]
        refine ⟨⟨Finset.mem_univ _, fun t ↦ he_spec t.castSucc⟩, ?_⟩
        rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_image]
        refine ⟨⟨Finset.mem_univ _, he_spec (Fin.last M)⟩, ?_⟩
        rintro ⟨t, _, ht⟩
        exact (Fin.castSucc_lt_last t).ne (e.injective ht)
      · intro e₁ _ e₂ _ heq
        have hfst : (⟨fun t ↦ e₁ t.castSucc, e₁.injective.comp (Fin.castSucc_injective M)⟩ :
            Fin M ↪ Fin k) =
            ⟨fun t ↦ e₂ t.castSucc, e₂.injective.comp (Fin.castSucc_injective M)⟩ :=
          congrArg Sigma.fst heq
        have hsnd : e₁ (Fin.last M) = e₂ (Fin.last M) := congrArg Sigma.snd heq
        refine DFunLike.ext _ _ fun t ↦ ?_
        cases t using Fin.lastCases with
        | cast u => exact DFunLike.congr_fun hfst u
        | last => exact hsnd
      · rintro ⟨e', r⟩ hp
        rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_filter,
          Finset.mem_image] at hp
        rcases hp with ⟨⟨_, he'⟩, ⟨⟨_, hrS⟩, hrImg⟩⟩
        let f : Fin (M + 1) → Fin k := Fin.snoc (α := fun _ ↦ Fin k) e' r
        have hfinj : Function.Injective f := by
          intro t₁ t₂ ht
          cases t₁ using Fin.lastCases with
          | cast u₁ =>
            cases t₂ using Fin.lastCases with
            | cast u₂ =>
              simp only [f, Fin.snoc_castSucc] at ht
              exact congrArg Fin.castSucc (e'.injective ht)
            | last =>
              simp only [f, Fin.snoc_castSucc, Fin.snoc_last] at ht
              exact absurd ⟨u₁, Finset.mem_univ u₁, ht⟩ hrImg
          | last =>
            cases t₂ using Fin.lastCases with
            | cast u₂ =>
              simp only [f, Fin.snoc_castSucc, Fin.snoc_last] at ht
              exact absurd ⟨u₂, Finset.mem_univ u₂, ht.symm⟩ hrImg
            | last => rfl
        have hfmem : (⟨f, hfinj⟩ : Fin (M + 1) ↪ Fin k) ∈ E_succ := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, fun t ↦ ?_⟩
          cases t using Fin.lastCases with
          | cast u =>
            simp only [DFunLike.coe, f, Fin.snoc_castSucc]
            exact he' u
          | last =>
            simp only [DFunLike.coe, f, Fin.snoc_last]
            exact hrS
        refine ⟨⟨f, hfinj⟩, hfmem, ?_⟩
        refine Sigma.ext (DFunLike.ext _ _ fun u ↦ ?_) ?_
        · simp [f]
        · simp [f]
    have hreal_step : (E_succ.card : ℝ) =
        (E_prev.card : ℝ) * ((S_p.card : ℝ) - (T_p.card : ℝ)) := by
      rw [hbij, hsigma_card, Nat.cast_mul]
      by_cases hle : T_p.card ≤ S_p.card
      · rw [Nat.cast_sub hle]
      · have hlt : S_p.card < T_p.card := Nat.lt_of_not_ge hle
        have hE0 : E_prev.card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro e' he'
          have hle' : T_p.card ≤ S_p.card := by
            rw [← hinter e' he']
            exact Finset.card_le_card Finset.inter_subset_left
          omega
        simp [hE0]
    have ih := card_embedding_eq_prod_descPoly k M seq v'
    change (E_succ.card : ℝ) = _
    change (E_prev.card : ℝ) = _ at ih
    rw [hreal_step, ih]
    have hcount_succ : ∀ a : α,
        (Finset.univ.filter fun t : Fin (M + 1) ↦ v t = a).card =
          (Finset.univ.filter fun t : Fin M ↦ v' t = a).card +
            if a = p₀ then 1 else 0 := by
      intro a
      rw [Finset.card_filter, Fin.sum_univ_castSucc]
      congr 1
      · rw [← Finset.card_filter]
      · simp [p₀, eq_comm]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p₀),
      ← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ p₀)]
    have hrest :
        (∏ a ∈ Finset.univ.erase p₀,
          descPoly ((Finset.univ.filter fun r : Fin k ↦ seq r = a).card : ℝ)
            (Finset.univ.filter fun t : Fin M ↦ v' t = a).card) =
        ∏ a ∈ Finset.univ.erase p₀,
          descPoly ((Finset.univ.filter fun r : Fin k ↦ seq r = a).card : ℝ)
            (Finset.univ.filter fun t : Fin (M + 1) ↦ v t = a).card := by
      refine Finset.prod_congr rfl fun a ha ↦ ?_
      have hne : a ≠ p₀ := Finset.ne_of_mem_erase ha
      rw [hcount_succ a, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), add_zero]
    rw [hrest, hcount_succ p₀, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), descPoly_succ]
    change (descPoly (S_p.card : ℝ) T_p.card *
        ∏ a ∈ Finset.univ.erase p₀,
          descPoly ((Finset.univ.filter fun r : Fin k ↦ seq r = a).card : ℝ)
            (Finset.univ.filter fun t : Fin (M + 1) ↦ v t = a).card) *
        ((S_p.card : ℝ) - (T_p.card : ℝ)) =
      (∏ a ∈ Finset.univ.erase p₀,
          descPoly ((Finset.univ.filter fun r : Fin k ↦ seq r = a).card : ℝ)
            (Finset.univ.filter fun t : Fin (M + 1) ↦ v t = a).card) *
        (descPoly (S_p.card : ℝ) T_p.card * ((S_p.card : ℝ) - (T_p.card : ℝ)))
    ring

private lemma card_filter_ico_fin (n lo hi : ℕ) (hhi : hi ≤ n) :
    (Finset.univ.filter fun t : Fin n ↦ lo ≤ t.val ∧ t.val < hi).card = hi - lo := by
  rw [← Nat.card_Ico lo hi]
  refine Finset.card_bij (fun t _ ↦ t.val) ?_ ?_ ?_
  · intro t ht
    exact Finset.mem_Ico.mpr (Finset.mem_filter.mp ht).2
  · intro t₁ _ t₂ _ h
    exact Fin.ext h
  · intro x hx
    rw [Finset.mem_Ico] at hx
    refine ⟨⟨x, Nat.lt_of_lt_of_le hx.2 hhi⟩, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩

/-- Four-cell falling-factorial multinomial moment theorem: the expectation of the product of
falling-factorial polynomials of the four tally counts equals the falling factorial of `k` times
the product of cell probabilities. -/
theorem sampleExpectation_descPoly_tally (F : PMF (Fin 2 × Fin 2)) (k a b c d : ℕ) :
    sampleExpectation k F (fun seq ↦
      descPoly ((seqToTally seq).toFun 0 0) a *
      descPoly ((seqToTally seq).toFun 0 1) b *
      descPoly ((seqToTally seq).toFun 1 0) c *
      descPoly ((seqToTally seq).toFun 1 1) d) =
    (k.descFactorial (a + b + c + d) : ℝ) *
      (jointMatrix F 0 0) ^ a * (jointMatrix F 0 1) ^ b *
      (jointMatrix F 1 0) ^ c * (jointMatrix F 1 1) ^ d := by
  let M : ℕ := a + b + c + d
  let v : Fin M → Fin 2 × Fin 2 := fun t ↦
    if t.val < a then (0, 0)
    else if t.val < a + b then (0, 1)
    else if t.val < a + b + c then (1, 0)
    else (1, 1)
  have hc00 : (Finset.univ.filter fun t : Fin M ↦ v t = (0, 0)).card = a := by
    have hfilt : (Finset.univ.filter fun t : Fin M ↦ v t = (0, 0)) =
        Finset.univ.filter fun t : Fin M ↦ 0 ≤ t.val ∧ t.val < a := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le, v]
      split_ifs <;> simp_all
    rw [hfilt, card_filter_ico_fin M 0 a (by omega), Nat.sub_zero]
  have hc01 : (Finset.univ.filter fun t : Fin M ↦ v t = (0, 1)).card = b := by
    have hfilt : (Finset.univ.filter fun t : Fin M ↦ v t = (0, 1)) =
        Finset.univ.filter fun t : Fin M ↦ a ≤ t.val ∧ t.val < a + b := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, v]
      split_ifs <;> simp_all
    rw [hfilt, card_filter_ico_fin M a (a + b) (by omega), Nat.add_sub_cancel_left]
  have hc10 : (Finset.univ.filter fun t : Fin M ↦ v t = (1, 0)).card = c := by
    have hfilt : (Finset.univ.filter fun t : Fin M ↦ v t = (1, 0)) =
        Finset.univ.filter fun t : Fin M ↦ a + b ≤ t.val ∧ t.val < a + b + c := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, v]
      by_cases h1 : t.val < a
      · simp [h1]; omega
      · by_cases h2 : t.val < a + b
        · simp [h1, h2]
        · by_cases h3 : t.val < a + b + c
          · simp [h1, h2, h3]; omega
          · simp [h1, h2, h3]
    rw [hfilt, card_filter_ico_fin M (a + b) (a + b + c) (by omega), Nat.add_sub_cancel_left]
  have hc11 : (Finset.univ.filter fun t : Fin M ↦ v t = (1, 1)).card = d := by
    have hfilt : (Finset.univ.filter fun t : Fin M ↦ v t = (1, 1)) =
        Finset.univ.filter fun t : Fin M ↦ a + b + c ≤ t.val ∧ t.val < M := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, v]
      split_ifs <;> simp_all <;> omega
    rw [hfilt, card_filter_ico_fin M (a + b + c) M le_rfl]
    omega
  have hlhs : (fun seq : Fin k → Fin 2 × Fin 2 ↦
      descPoly ((seqToTally seq).toFun 0 0) a *
      descPoly ((seqToTally seq).toFun 0 1) b *
      descPoly ((seqToTally seq).toFun 1 0) c *
      descPoly ((seqToTally seq).toFun 1 1) d) =
      fun seq : Fin k → Fin 2 × Fin 2 ↦
        ((Finset.univ.filter fun e : Fin M ↪ Fin k ↦ ∀ t : Fin M, seq (e t) = v t).card : ℝ) := by
    ext seq
    rw [card_embedding_eq_prod_descPoly k M seq v, Fintype.prod_prod_type]
    simp only [Fin.prod_univ_two, seqToTally_toFun, hc00, hc01, hc10, hc11]
    ring
  have hrhs : (∏ t : Fin M, jointMatrix F (v t).1 (v t).2) =
      (jointMatrix F 0 0) ^ a * (jointMatrix F 0 1) ^ b *
      (jointMatrix F 1 0) ^ c * (jointMatrix F 1 1) ^ d := by
    have hfib : (∏ t : Fin M, jointMatrix F (v t).1 (v t).2) =
        ∏ p : Fin 2 × Fin 2,
          (jointMatrix F p.1 p.2) ^ (Finset.univ.filter fun t : Fin M ↦ v t = p).card := by
      rw [← Finset.prod_fiberwise Finset.univ v (fun t ↦ jointMatrix F (v t).1 (v t).2)]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      have hcon : (∏ t ∈ Finset.univ.filter (fun t : Fin M ↦ v t = p),
          jointMatrix F (v t).1 (v t).2) =
          ∏ _t ∈ Finset.univ.filter (fun t : Fin M ↦ v t = p), jointMatrix F p.1 p.2 := by
        refine Finset.prod_congr rfl fun t ht ↦ ?_
        rw [(Finset.mem_filter.mp ht).2]
      rw [hcon, Finset.prod_const]
    rw [hfib, Fintype.prod_prod_type]
    simp only [Fin.prod_univ_two, hc00, hc01, hc10, hc11]
    ring
  rw [hlhs, sampleExpectation_card_embedding_fin F v, hrhs]
  ring

end FallingFactorialMoments

/-! ### Exact Finite-Sample Variance of the Convex-Minimal Binary DMI Estimator -/

section VarianceFormula

/-- Exact finite-sample variance of `convexMinimalDMI k` in terms of falling factorials
`k.descFactorial m` for `m ∈ {4, 5, 6, 7, 8}`. -/
def dmiVarianceFormulaDesc (k : ℕ) (F : PMF (Fin 2 × Fin 2)) : ℝ :=
  let f00 : ℝ := jointMatrix F 0 0
  let f01 : ℝ := jointMatrix F 0 1
  let f10 : ℝ := jointMatrix F 1 0
  let f11 : ℝ := jointMatrix F 1 1
  (16 * ((k - 4).factorial : ℝ) / (k.factorial : ℝ)) ^ 2 *
    ((4 * (f00 * f11) ^ 2 + 4 * f00 * f11 * f10 * f01 + 4 * (f10 * f01) ^ 2) *
        (k.descFactorial 4 : ℝ) +
      (8 * (f00 + f11) * (f00 * f11) ^ 2 + 8 * (f10 + f01) * (f10 * f01) ^ 2 +
          4 * f00 * f11 * f10 * f01) *
        (k.descFactorial 5 : ℝ) +
      (12 * (f00 * f11 - f10 * f01) ^ 2 * (f00 * f11 + f10 * f01) +
          2 * ((f00 + f11) * (f00 * f11) + (f10 + f01) * (f10 * f01)) ^ 2) *
        (k.descFactorial 6 : ℝ) +
      (4 * (f00 * f11 - f10 * f01) ^ 2 *
          ((f00 + f11) * (f00 * f11) + (f10 + f01) * (f10 * f01))) *
        (k.descFactorial 7 : ℝ) +
      (f00 * f11 - f10 * f01) ^ 4 * (k.descFactorial 8 : ℝ)) -
    16 ^ 2 * (f00 * f11 - f10 * f01) ^ 4

lemma dmiVarianceFormulaDesc_def (k : ℕ) (F : PMF (Fin 2 × Fin 2)) :
    dmiVarianceFormulaDesc k F =
      (16 * ((k - 4).factorial : ℝ) / (k.factorial : ℝ)) ^ 2 *
        ((4 * (jointMatrix F 0 0 * jointMatrix F 1 1) ^ 2 +
            4 * jointMatrix F 0 0 * jointMatrix F 1 1 * jointMatrix F 1 0 * jointMatrix F 0 1 +
            4 * (jointMatrix F 1 0 * jointMatrix F 0 1) ^ 2) *
            (k.descFactorial 4 : ℝ) +
          (8 * (jointMatrix F 0 0 + jointMatrix F 1 1) *
              (jointMatrix F 0 0 * jointMatrix F 1 1) ^ 2 +
            8 * (jointMatrix F 1 0 + jointMatrix F 0 1) *
              (jointMatrix F 1 0 * jointMatrix F 0 1) ^ 2 +
            4 * jointMatrix F 0 0 * jointMatrix F 1 1 * jointMatrix F 1 0 * jointMatrix F 0 1) *
            (k.descFactorial 5 : ℝ) +
          (12 * (jointMatrix F 0 0 * jointMatrix F 1 1 -
            jointMatrix F 1 0 * jointMatrix F 0 1) ^ 2 *
              (jointMatrix F 0 0 * jointMatrix F 1 1 + jointMatrix F 1 0 * jointMatrix F 0 1) +
            2 * ((jointMatrix F 0 0 + jointMatrix F 1 1) *
                (jointMatrix F 0 0 * jointMatrix F 1 1) +
              (jointMatrix F 1 0 + jointMatrix F 0 1) *
                (jointMatrix F 1 0 * jointMatrix F 0 1)) ^ 2) *
            (k.descFactorial 6 : ℝ) +
          (4 * (jointMatrix F 0 0 * jointMatrix F 1 1 - jointMatrix F 1 0 * jointMatrix F 0 1) ^ 2 *
              ((jointMatrix F 0 0 + jointMatrix F 1 1) *
                (jointMatrix F 0 0 * jointMatrix F 1 1) +
              (jointMatrix F 1 0 + jointMatrix F 0 1) *
                (jointMatrix F 1 0 * jointMatrix F 0 1))) *
            (k.descFactorial 7 : ℝ) +
          (jointMatrix F 0 0 * jointMatrix F 1 1 - jointMatrix F 1 0 * jointMatrix F 0 1) ^ 4 *
            (k.descFactorial 8 : ℝ)) -
        16 ^ 2 *
          (jointMatrix F 0 0 * jointMatrix F 1 1 - jointMatrix F 1 0 * jointMatrix F 0 1) ^ 4 :=
  (rfl)

/-- Exact finite-sample variance of `convexMinimalDMI k` using literal factorial ratios
`(k.factorial : ℝ) / ((k - m).factorial : ℝ)` for `m ∈ {4, 5, 6, 7, 8}`. -/
def dmiVarianceFormulaFact (k : ℕ) (F : PMF (Fin 2 × Fin 2)) : ℝ :=
  let f00 : ℝ := jointMatrix F 0 0
  let f01 : ℝ := jointMatrix F 0 1
  let f10 : ℝ := jointMatrix F 1 0
  let f11 : ℝ := jointMatrix F 1 1
  (16 * ((k - 4).factorial : ℝ) / (k.factorial : ℝ)) ^ 2 *
    ((4 * (f00 * f11) ^ 2 + 4 * f00 * f11 * f10 * f01 + 4 * (f10 * f01) ^ 2) *
        ((k.factorial : ℝ) / ((k - 4).factorial : ℝ)) +
      (8 * (f00 + f11) * (f00 * f11) ^ 2 + 8 * (f10 + f01) * (f10 * f01) ^ 2 +
          4 * f00 * f11 * f10 * f01) *
        ((k.factorial : ℝ) / ((k - 5).factorial : ℝ)) +
      (12 * (f00 * f11 - f10 * f01) ^ 2 * (f00 * f11 + f10 * f01) +
          2 * ((f00 + f11) * (f00 * f11) + (f10 + f01) * (f10 * f01)) ^ 2) *
        ((k.factorial : ℝ) / ((k - 6).factorial : ℝ)) +
      (4 * (f00 * f11 - f10 * f01) ^ 2 *
          ((f00 + f11) * (f00 * f11) + (f10 + f01) * (f10 * f01))) *
        ((k.factorial : ℝ) / ((k - 7).factorial : ℝ)) +
      (f00 * f11 - f10 * f01) ^ 4 * ((k.factorial : ℝ) / ((k - 8).factorial : ℝ))) -
    16 ^ 2 * (f00 * f11 - f10 * f01) ^ 4

lemma dmiVarianceFormulaFact_def (k : ℕ) (F : PMF (Fin 2 × Fin 2)) :
    dmiVarianceFormulaFact k F =
      (16 * ((k - 4).factorial : ℝ) / (k.factorial : ℝ)) ^ 2 *
        ((4 * (jointMatrix F 0 0 * jointMatrix F 1 1) ^ 2 +
            4 * jointMatrix F 0 0 * jointMatrix F 1 1 * jointMatrix F 1 0 * jointMatrix F 0 1 +
            4 * (jointMatrix F 1 0 * jointMatrix F 0 1) ^ 2) *
            ((k.factorial : ℝ) / ((k - 4).factorial : ℝ)) +
          (8 * (jointMatrix F 0 0 + jointMatrix F 1 1) *
              (jointMatrix F 0 0 * jointMatrix F 1 1) ^ 2 +
            8 * (jointMatrix F 1 0 + jointMatrix F 0 1) *
              (jointMatrix F 1 0 * jointMatrix F 0 1) ^ 2 +
            4 * jointMatrix F 0 0 * jointMatrix F 1 1 * jointMatrix F 1 0 * jointMatrix F 0 1) *
            ((k.factorial : ℝ) / ((k - 5).factorial : ℝ)) +
          (12 * (jointMatrix F 0 0 * jointMatrix F 1 1 -
            jointMatrix F 1 0 * jointMatrix F 0 1) ^ 2 *
              (jointMatrix F 0 0 * jointMatrix F 1 1 + jointMatrix F 1 0 * jointMatrix F 0 1) +
            2 * ((jointMatrix F 0 0 + jointMatrix F 1 1) *
                (jointMatrix F 0 0 * jointMatrix F 1 1) +
              (jointMatrix F 1 0 + jointMatrix F 0 1) *
                (jointMatrix F 1 0 * jointMatrix F 0 1)) ^ 2) *
            ((k.factorial : ℝ) / ((k - 6).factorial : ℝ)) +
          (4 * (jointMatrix F 0 0 * jointMatrix F 1 1 - jointMatrix F 1 0 * jointMatrix F 0 1) ^ 2 *
              ((jointMatrix F 0 0 + jointMatrix F 1 1) *
                (jointMatrix F 0 0 * jointMatrix F 1 1) +
              (jointMatrix F 1 0 + jointMatrix F 0 1) *
                (jointMatrix F 1 0 * jointMatrix F 0 1))) *
            ((k.factorial : ℝ) / ((k - 7).factorial : ℝ)) +
          (jointMatrix F 0 0 * jointMatrix F 1 1 - jointMatrix F 1 0 * jointMatrix F 0 1) ^ 4 *
            ((k.factorial : ℝ) / ((k - 8).factorial : ℝ))) -
        16 ^ 2 *
          (jointMatrix F 0 0 * jointMatrix F 1 1 - jointMatrix F 1 0 * jointMatrix F 0 1) ^ 4 :=
  (rfl)

private lemma sum_jointMatrix_fin_two (F : PMF (Fin 2 × Fin 2)) :
    jointMatrix F 0 0 + jointMatrix F 0 1 + jointMatrix F 1 0 + jointMatrix F 1 1 = 1 := by
  simpa [Fin.sum_univ_two, add_assoc] using sum_jointMatrix F

private def coreSqDescTerms : List (ℝ × ℕ × ℕ × ℕ × ℕ) :=
  [(1, 4, 0, 0, 4), (4, 4, 0, 0, 3), (2, 4, 0, 0, 2), (-4, 3, 1, 1, 3), (-8, 3, 1, 1, 2),
   (4, 3, 0, 0, 4), (16, 3, 0, 0, 3), (8, 3, 0, 0, 2), (6, 2, 2, 2, 2), (4, 2, 2, 2, 1),
   (4, 2, 2, 1, 2), (4, 2, 2, 1, 1), (4, 2, 1, 2, 2), (4, 2, 1, 2, 1), (-8, 2, 1, 1, 3),
   (-12, 2, 1, 1, 2), (4, 2, 1, 1, 1), (2, 2, 0, 0, 4), (8, 2, 0, 0, 3), (4, 2, 0, 0, 2),
   (-4, 1, 3, 3, 1), (-8, 1, 3, 2, 1), (-8, 1, 2, 3, 1), (4, 1, 2, 2, 2), (-12, 1, 2, 2, 1),
   (4, 1, 2, 1, 2), (4, 1, 2, 1, 1), (4, 1, 1, 2, 2), (4, 1, 1, 2, 1), (4, 1, 1, 1, 2),
   (4, 1, 1, 1, 1), (1, 0, 4, 4, 0), (4, 0, 4, 3, 0), (2, 0, 4, 2, 0), (4, 0, 3, 4, 0),
   (16, 0, 3, 3, 0), (8, 0, 3, 2, 0), (2, 0, 2, 4, 0), (8, 0, 2, 3, 0), (4, 0, 2, 2, 0)]

private lemma core_sq_eq_sum_descPoly (q00 q01 q10 q11 : ℝ) :
    (q00 * q11 * ((q00 - 1) * (q11 - 1) - q10 * q01) +
        q10 * q01 * ((q10 - 1) * (q01 - 1) - q00 * q11)) ^ 2 =
      (coreSqDescTerms.map fun t ↦
        t.1 * (descPoly q00 t.2.1 * descPoly q01 t.2.2.1 *
          descPoly q10 t.2.2.2.1 * descPoly q11 t.2.2.2.2)).sum := by
  dsimp [coreSqDescTerms, List.map, List.sum]
  norm_num [descPoly]
  ring

private lemma core_sq_expectation_poly (f00 f01 f10 f11 : ℝ) (df : ℕ → ℝ) :
    (coreSqDescTerms.map fun t ↦
        t.1 * (df (t.2.1 + t.2.2.1 + t.2.2.2.1 + t.2.2.2.2) *
          f00 ^ t.2.1 * f01 ^ t.2.2.1 * f10 ^ t.2.2.2.1 * f11 ^ t.2.2.2.2)).sum =
      (4 * (f00 * f11) ^ 2 + 4 * f00 * f11 * f10 * f01 + 4 * (f10 * f01) ^ 2) * df 4 +
        (8 * (f00 + f11) * (f00 * f11) ^ 2 + 8 * (f10 + f01) * (f10 * f01) ^ 2 +
            4 * (f00 + f11 + f10 + f01) * f00 * f11 * f10 * f01) * df 5 +
        (12 * (f00 * f11 - f10 * f01) ^ 2 * (f00 * f11 + f10 * f01) +
            2 * ((f00 + f11) * (f00 * f11) + (f10 + f01) * (f10 * f01)) ^ 2) * df 6 +
        (4 * (f00 * f11 - f10 * f01) ^ 2 *
            ((f00 + f11) * (f00 * f11) + (f10 + f01) * (f10 * f01))) * df 7 +
        (f00 * f11 - f10 * f01) ^ 4 * df 8 := by
  dsimp [coreSqDescTerms, List.map, List.sum]
  norm_num
  ring

/-- Theorem 54 (falling factorial form): for all `4 ≤ k` and every binary joint distribution `F`,
the variance of `convexMinimalDMI k` equals `dmiVarianceFormulaDesc k F`. -/
theorem sampleVariance_convexMinimalDMI_eq_desc {k : ℕ} (hk : 4 ≤ k) (F : PMF (Fin 2 × Fin 2)) :
    sampleVariance F (convexMinimalDMI k) = dmiVarianceFormulaDesc k F := by
  rw [sampleVariance_eq_sub_sq]
  have hunb : sampleExpectation k F (convexMinimalDMI k) = dmiNormalized F :=
    ((isUnbiasedEstimator_iff _ _).mp (isUnbiasedEstimator_convexMinimalDMI hk) F).symm
  rw [hunb, dmiNormalized_def, dmi_def, Matrix.det_fin_two]
  let c : ℝ := 16 * ((k - 4).factorial : ℝ) / (k.factorial : ℝ)
  have hsq : (fun seq : Fin k → Fin 2 × Fin 2 ↦ (convexMinimalDMI k seq) ^ 2) =
      fun seq : Fin k → Fin 2 × Fin 2 ↦
        c ^ 2 * (coreSqDescTerms.map fun t ↦
          t.1 * (descPoly ((seqToTally seq).toFun 0 0) t.2.1 *
            descPoly ((seqToTally seq).toFun 0 1) t.2.2.1 *
            descPoly ((seqToTally seq).toFun 1 0) t.2.2.2.1 *
            descPoly ((seqToTally seq).toFun 1 1) t.2.2.2.2)).sum := by
    ext seq
    rw [convexMinimalDMI_apply, convexMinimalDMI_tally_def]
    have hcore := core_sq_eq_sum_descPoly
      ((seqToTally seq).toFun 0 0 : ℝ) ((seqToTally seq).toFun 0 1 : ℝ)
      ((seqToTally seq).toFun 1 0 : ℝ) ((seqToTally seq).toFun 1 1 : ℝ)
    calc
      (c * ((seqToTally seq).toFun 0 0 * (seqToTally seq).toFun 1 1 *
          (((seqToTally seq).toFun 0 0 - 1) * ((seqToTally seq).toFun 1 1 - 1) -
            (seqToTally seq).toFun 1 0 * (seqToTally seq).toFun 0 1) +
        (seqToTally seq).toFun 1 0 * (seqToTally seq).toFun 0 1 *
          (((seqToTally seq).toFun 1 0 - 1) * ((seqToTally seq).toFun 0 1 - 1) -
            (seqToTally seq).toFun 0 0 * (seqToTally seq).toFun 1 1))) ^ 2
        = c ^ 2 * ((seqToTally seq).toFun 0 0 * (seqToTally seq).toFun 1 1 *
            (((seqToTally seq).toFun 0 0 - 1) * ((seqToTally seq).toFun 1 1 - 1) -
              (seqToTally seq).toFun 1 0 * (seqToTally seq).toFun 0 1) +
          (seqToTally seq).toFun 1 0 * (seqToTally seq).toFun 0 1 *
            (((seqToTally seq).toFun 1 0 - 1) * ((seqToTally seq).toFun 0 1 - 1) -
              (seqToTally seq).toFun 0 0 * (seqToTally seq).toFun 1 1)) ^ 2 := by ring
      _ = _ := by rw [hcore]
  rw [hsq, sampleExpectation_smul]
  have hexp_sum : sampleExpectation k F (fun seq : Fin k → Fin 2 × Fin 2 ↦
      (coreSqDescTerms.map fun t ↦
        t.1 * (descPoly ((seqToTally seq).toFun 0 0) t.2.1 *
          descPoly ((seqToTally seq).toFun 0 1) t.2.2.1 *
          descPoly ((seqToTally seq).toFun 1 0) t.2.2.2.1 *
          descPoly ((seqToTally seq).toFun 1 1) t.2.2.2.2)).sum) =
      (coreSqDescTerms.map fun t ↦
        t.1 * ((k.descFactorial (t.2.1 + t.2.2.1 + t.2.2.2.1 + t.2.2.2.2) : ℝ) *
          (jointMatrix F 0 0) ^ t.2.1 * (jointMatrix F 0 1) ^ t.2.2.1 *
          (jointMatrix F 1 0) ^ t.2.2.2.1 * (jointMatrix F 1 1) ^ t.2.2.2.2)).sum := by
    have hmap : ∀ seq : Fin k → Fin 2 × Fin 2,
        (coreSqDescTerms.map fun t ↦
          t.1 * (descPoly ((seqToTally seq).toFun 0 0) t.2.1 *
            descPoly ((seqToTally seq).toFun 0 1) t.2.2.1 *
            descPoly ((seqToTally seq).toFun 1 0) t.2.2.2.1 *
            descPoly ((seqToTally seq).toFun 1 1) t.2.2.2.2)).sum =
        ((coreSqDescTerms.map fun t ↦ fun s : Fin k → Fin 2 × Fin 2 ↦
          t.1 * (descPoly ((seqToTally s).toFun 0 0) t.2.1 *
            descPoly ((seqToTally s).toFun 0 1) t.2.2.1 *
            descPoly ((seqToTally s).toFun 1 0) t.2.2.2.1 *
            descPoly ((seqToTally s).toFun 1 1) t.2.2.2.2)).map fun g ↦ g seq).sum := by
      intro seq
      rw [List.map_map]
      rfl
    simp_rw [hmap, sampleExpectation_list_sum, List.map_map]
    congr 1
    refine List.map_congr_left fun t _ ↦ ?_
    dsimp only [Function.comp_apply]
    rw [sampleExpectation_smul, sampleExpectation_descPoly_tally]
  rw [hexp_sum, core_sq_expectation_poly (jointMatrix F 0 0) (jointMatrix F 0 1)
    (jointMatrix F 1 0) (jointMatrix F 1 1) (fun m ↦ (k.descFactorial m : ℝ))]
  have hsum1 : jointMatrix F 0 0 + jointMatrix F 1 1 + jointMatrix F 1 0 + jointMatrix F 0 1 =
    1 := by
    linarith [sum_jointMatrix_fin_two F]
  rw [dmiVarianceFormulaDesc_def]
  have h5 : jointMatrix F 0 0 + jointMatrix F 1 1 + jointMatrix F 1 0 + jointMatrix F 0 1 = 1 :=
    hsum1
  dsimp only [c]
  rw [h5]
  ring

private lemma cast_descFactorial_eq_div {k m : ℕ} (hm : m ≤ k) :
    (k.descFactorial m : ℝ) = (k.factorial : ℝ) / ((k - m).factorial : ℝ) := by
  have hmul : ((k - m).factorial : ℝ) * (k.descFactorial m : ℝ) = (k.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_mul_descFactorial hm
  have hne : ((k - m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  exact (eq_div_iff_mul_eq hne).mpr (by linarith)

/-- Theorem 54 (factorial ratio form): for all `8 ≤ k` and every binary joint distribution `F`,
the variance of `convexMinimalDMI k` equals `dmiVarianceFormulaFact k F`. -/
theorem sampleVariance_convexMinimalDMI_eq_fact {k : ℕ} (hk : 8 ≤ k) (F : PMF (Fin 2 × Fin 2)) :
    sampleVariance F (convexMinimalDMI k) = dmiVarianceFormulaFact k F := by
  rw [sampleVariance_convexMinimalDMI_eq_desc (by omega) F, dmiVarianceFormulaDesc_def,
    dmiVarianceFormulaFact_def,
    cast_descFactorial_eq_div (by omega : 4 ≤ k),
    cast_descFactorial_eq_div (by omega : 5 ≤ k),
    cast_descFactorial_eq_div (by omega : 6 ≤ k),
    cast_descFactorial_eq_div (by omega : 7 ≤ k),
    cast_descFactorial_eq_div (by omega : 8 ≤ k)]

end VarianceFormula

/-! ### Asymptotic Convergence Rates: General $O(1/k)$ and Special-Case $O(1/k^2)$ -/

section ConvergenceRates

private def dmiVarianceNum (x : ℝ) (F : PMF (Fin 2 × Fin 2)) : ℝ :=
  let f00 : ℝ := jointMatrix F 0 0
  let f01 : ℝ := jointMatrix F 0 1
  let f10 : ℝ := jointMatrix F 1 0
  let f11 : ℝ := jointMatrix F 1 1
  let c4 : ℝ := 4 * (f00 * f11) ^ 2 + 4 * f00 * f11 * f10 * f01 + 4 * (f10 * f01) ^ 2
  let c5 : ℝ := 8 * (f00 + f11) * (f00 * f11) ^ 2 + 8 * (f10 + f01) * (f10 * f01) ^ 2 +
    4 * f00 * f11 * f10 * f01
  let c6 : ℝ := 12 * (f00 * f11 - f10 * f01) ^ 2 * (f00 * f11 + f10 * f01) +
    2 * ((f00 + f11) * (f00 * f11) + (f10 + f01) * (f10 * f01)) ^ 2
  let c7 : ℝ := 4 * (f00 * f11 - f10 * f01) ^ 2 *
    ((f00 + f11) * (f00 * f11) + (f10 + f01) * (f10 * f01))
  let c8 : ℝ := (f00 * f11 - f10 * f01) ^ 4
  c4 + c5 * (x - 4) + c6 * (x - 4) * (x - 5) + c7 * (x - 4) * (x - 5) * (x - 6) +
    c8 * ((x - 4) * (x - 5) * (x - 6) * (x - 7) - x * (x - 1) * (x - 2) * (x - 3))

private lemma sampleVariance_eq_num_div {k : ℕ} (hk : 4 ≤ k) (F : PMF (Fin 2 × Fin 2)) :
    sampleVariance F (convexMinimalDMI k) =
      256 * dmiVarianceNum k F / ((k : ℝ) * (k - 1) * (k - 2) * (k - 3)) := by
  rw [sampleVariance_convexMinimalDMI_eq_desc hk F, dmiVarianceFormulaDesc_def]
  rw [← descPoly_natCast k 4, ← descPoly_natCast k 5, ← descPoly_natCast k 6,
    ← descPoly_natCast k 7, ← descPoly_natCast k 8]
  have hfac : ((k - 4).factorial : ℝ) * (k.descFactorial 4 : ℝ) = (k.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_mul_descFactorial hk
  rw [← descPoly_natCast k 4] at hfac
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hd0 : (k : ℝ) ≠ 0 := by linarith
  have hd1 : (k : ℝ) - 1 ≠ 0 := by linarith
  have hd2 : (k : ℝ) - 2 ≠ 0 := by linarith
  have hd3 : (k : ℝ) - 3 ≠ 0 := by linarith
  have hpre : (16 * ((k - 4).factorial : ℝ) / (k.factorial : ℝ)) =
      16 / ((k : ℝ) * (k - 1) * (k - 2) * (k - 3)) := by
    have hpoly4 : descPoly (k : ℝ) 4 = (k : ℝ) * (k - 1) * (k - 2) * (k - 3) := by
      simp only [descPoly]
      ring
    rw [hpoly4] at hfac
    field_simp [hkf, hd0, hd1, hd2, hd3]
    linarith
  rw [hpre]
  simp only [descPoly, dmiVarianceNum]
  field_simp [hd0, hd1, hd2, hd3]
  ring

private lemma denom_lower_bound {x : ℝ} (hx : 4 ≤ x) :
    3 * x ^ 4 ≤ 32 * (x * (x - 1) * (x - 2) * (x - 3)) := by
  have h0 : 0 ≤ x := by linarith
  have h1 : 3 * x ≤ 4 * (x - 1) := by linarith
  have h2 : x ≤ 2 * (x - 2) := by linarith
  have h3 : x ≤ 4 * (x - 3) := by linarith
  have h01 : 3 * x ^ 2 ≤ 4 * (x * (x - 1)) := by
    nlinarith
  have h23 : x ^ 2 ≤ 8 * ((x - 2) * (x - 3)) := by
    nlinarith
  have hpos1 : 0 ≤ 3 * x ^ 2 := by positivity
  have hpos2 : 0 ≤ 8 * ((x - 2) * (x - 3)) := by nlinarith
  nlinarith

private lemma sampleVariance_mul_le_of_num_le {F : PMF (Fin 2 × Fin 2)} {A : ℝ} (hA : 0 ≤ A)
    (hnum : ∀ x : ℝ, 4 ≤ x → dmiVarianceNum x F ≤ A * x ^ 3) :
    ∀ k : ℕ, 4 ≤ k → sampleVariance F (convexMinimalDMI k) * (k : ℝ) ≤ 8192 / 3 * A := by
  intro k hk
  rw [sampleVariance_eq_num_div hk F]
  set x : ℝ := (k : ℝ)
  have hx : 4 ≤ x := Nat.ofNat_le_cast.mpr hk
  have hxpos : 0 < x := by linarith
  have hden_ge : 3 / 32 * x ^ 4 ≤ x * (x - 1) * (x - 2) * (x - 3) := by
    linarith [denom_lower_bound hx]
  have hden_pos : 0 < 3 / 32 * x ^ 4 := by positivity
  have hnum_le : dmiVarianceNum x F ≤ A * x ^ 3 := hnum x hx
  have hmul : 256 * dmiVarianceNum x F * x ≤ 256 * A * x ^ 4 := by
    have h1 : 256 * dmiVarianceNum x F ≤ 256 * (A * x ^ 3) := by linarith
    have h2 : 256 * dmiVarianceNum x F * x ≤ 256 * (A * x ^ 3) * x :=
      mul_le_mul_of_nonneg_right h1 hxpos.le
    linarith [show 256 * (A * x ^ 3) * x = 256 * A * x ^ 4 by ring]
  have hdiv : (256 * dmiVarianceNum x F * x) / (x * (x - 1) * (x - 2) * (x - 3)) ≤
      (256 * A * x ^ 4) / (3 / 32 * x ^ 4) := by
    calc
      (256 * dmiVarianceNum x F * x) / (x * (x - 1) * (x - 2) * (x - 3))
        ≤ (256 * A * x ^ 4) / (x * (x - 1) * (x - 2) * (x - 3)) :=
          div_le_div_of_nonneg_right hmul (hden_pos.trans_le hden_ge).le
      _ ≤ (256 * A * x ^ 4) / (3 / 32 * x ^ 4) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge
  have hsimp_lhs : 256 * dmiVarianceNum x F / (x * (x - 1) * (x - 2) * (x - 3)) * x =
      (256 * dmiVarianceNum x F * x) / (x * (x - 1) * (x - 2) * (x - 3)) := by
    ring
  have hsimp_rhs : (256 * A * x ^ 4) / (3 / 32 * x ^ 4) = 8192 / 3 * A := by
    have hx4 : x ^ 4 ≠ 0 := pow_ne_zero 4 hxpos.ne'
    field_simp [hx4]
    ring
  rw [hsimp_lhs, ← hsimp_rhs]
  exact hdiv

private lemma sampleVariance_mul_sq_le_of_num_le {F : PMF (Fin 2 × Fin 2)} {A : ℝ} (hA : 0 ≤ A)
    (hnum : ∀ x : ℝ, 4 ≤ x → dmiVarianceNum x F ≤ A * x ^ 2) :
    ∀ k : ℕ, 4 ≤ k → sampleVariance F (convexMinimalDMI k) * (k : ℝ) ^ 2 ≤ 8192 / 3 * A := by
  intro k hk
  rw [sampleVariance_eq_num_div hk F]
  set x : ℝ := (k : ℝ)
  have hx : 4 ≤ x := Nat.ofNat_le_cast.mpr hk
  have hxpos : 0 < x := by linarith
  have hden_ge : 3 / 32 * x ^ 4 ≤ x * (x - 1) * (x - 2) * (x - 3) := by
    linarith [denom_lower_bound hx]
  have hden_pos : 0 < 3 / 32 * x ^ 4 := by positivity
  have hnum_le : dmiVarianceNum x F ≤ A * x ^ 2 := hnum x hx
  have hmul : 256 * dmiVarianceNum x F * x ^ 2 ≤ 256 * A * x ^ 4 := by
    have h1 : 256 * dmiVarianceNum x F ≤ 256 * (A * x ^ 2) := by linarith
    have h2 : 256 * dmiVarianceNum x F * x ^ 2 ≤ 256 * (A * x ^ 2) * x ^ 2 :=
      mul_le_mul_of_nonneg_right h1 (sq_nonneg x)
    linarith [show 256 * (A * x ^ 2) * x ^ 2 = 256 * A * x ^ 4 by ring]
  have hdiv : (256 * dmiVarianceNum x F * x ^ 2) / (x * (x - 1) * (x - 2) * (x - 3)) ≤
      (256 * A * x ^ 4) / (3 / 32 * x ^ 4) := by
    calc
      (256 * dmiVarianceNum x F * x ^ 2) / (x * (x - 1) * (x - 2) * (x - 3))
        ≤ (256 * A * x ^ 4) / (x * (x - 1) * (x - 2) * (x - 3)) :=
          div_le_div_of_nonneg_right hmul (hden_pos.trans_le hden_ge).le
      _ ≤ (256 * A * x ^ 4) / (3 / 32 * x ^ 4) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge
  have hsimp_lhs : 256 * dmiVarianceNum x F / (x * (x - 1) * (x - 2) * (x - 3)) * x ^ 2 =
      (256 * dmiVarianceNum x F * x ^ 2) / (x * (x - 1) * (x - 2) * (x - 3)) := by
    ring
  have hsimp_rhs : (256 * A * x ^ 4) / (3 / 32 * x ^ 4) = 8192 / 3 * A := by
    have hx4 : x ^ 4 ≠ 0 := pow_ne_zero 4 hxpos.ne'
    field_simp [hx4]
    ring
  rw [hsimp_lhs, ← hsimp_rhs]
  exact hdiv

/-- General $O(1/k)$ variance bound:
for every binary joint distribution `F`, `sampleVariance F (convexMinimalDMI k) * k` is uniformly
bounded for all `4 ≤ k`. -/
theorem sampleVariance_convexMinimalDMI_mul_le (F : PMF (Fin 2 × Fin 2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 4 ≤ k →
      sampleVariance F (convexMinimalDMI k) * (k : ℝ) ≤ C := by
  let f00 : ℝ := jointMatrix F 0 0
  let f01 : ℝ := jointMatrix F 0 1
  let f10 : ℝ := jointMatrix F 1 0
  let f11 : ℝ := jointMatrix F 1 1
  have hf00 : 0 ≤ f00 := jointMatrix_nonneg F 0 0
  have hf01 : 0 ≤ f01 := jointMatrix_nonneg F 0 1
  have hf10 : 0 ≤ f10 := jointMatrix_nonneg F 1 0
  have hf11 : 0 ≤ f11 := jointMatrix_nonneg F 1 1
  let c4 : ℝ := 4 * (f00 * f11) ^ 2 + 4 * f00 * f11 * f10 * f01 + 4 * (f10 * f01) ^ 2
  let c5 : ℝ := 8 * (f00 + f11) * (f00 * f11) ^ 2 + 8 * (f10 + f01) * (f10 * f01) ^ 2 +
    4 * f00 * f11 * f10 * f01
  let c6 : ℝ := 12 * (f00 * f11 - f10 * f01) ^ 2 * (f00 * f11 + f10 * f01) +
    2 * ((f00 + f11) * (f00 * f11) + (f10 + f01) * (f10 * f01)) ^ 2
  let c7 : ℝ := 4 * (f00 * f11 - f10 * f01) ^ 2 *
    ((f00 + f11) * (f00 * f11) + (f10 + f01) * (f10 * f01))
  let c8 : ℝ := (f00 * f11 - f10 * f01) ^ 4
  have hc4 : 0 ≤ c4 := by positivity
  have hc5 : 0 ≤ c5 := by positivity
  have hc6 : 0 ≤ c6 := by positivity
  have hc7 : 0 ≤ c7 := by positivity
  have hc8 : 0 ≤ c8 := by positivity
  let A : ℝ := c4 + c5 + c6 + c7 + 100 * c8
  have hA : 0 ≤ A := by positivity
  refine ⟨8192 / 3 * A, by positivity, sampleVariance_mul_le_of_num_le hA fun x hx ↦ ?_⟩
  have ht : 0 ≤ x - 4 := by linarith
  have hp4 : 1 ≤ x ^ 3 := by
    have h : x ^ 3 - 1 = (x - 4) ^ 3 + 12 * (x - 4) ^ 2 + 48 * (x - 4) + 63 := by ring
    linarith [show 0 ≤ (x - 4) ^ 3 + 12 * (x - 4) ^ 2 + 48 * (x - 4) + 63 by positivity]
  have hp5 : x - 4 ≤ x ^ 3 := by
    have h : x ^ 3 - (x - 4) = (x - 4) ^ 3 + 12 * (x - 4) ^ 2 + 47 * (x - 4) + 64 := by ring
    linarith [show 0 ≤ (x - 4) ^ 3 + 12 * (x - 4) ^ 2 + 47 * (x - 4) + 64 by positivity]
  have hp6 : (x - 4) * (x - 5) ≤ x ^ 3 := by
    have h : x ^ 3 - (x - 4) * (x - 5) =
        (x - 4) ^ 3 + 11 * (x - 4) ^ 2 + 49 * (x - 4) + 64 := by ring
    linarith [show 0 ≤ (x - 4) ^ 3 + 11 * (x - 4) ^ 2 + 49 * (x - 4) + 64 by positivity]
  have hp7 : (x - 4) * (x - 5) * (x - 6) ≤ x ^ 3 := by
    have h : x ^ 3 - (x - 4) * (x - 5) * (x - 6) =
        15 * (x - 4) ^ 2 + 46 * (x - 4) + 64 := by ring
    linarith [show 0 ≤ 15 * (x - 4) ^ 2 + 46 * (x - 4) + 64 by positivity]
  have hp8 : (x - 4) * (x - 5) * (x - 6) * (x - 7) - x * (x - 1) * (x - 2) * (x - 3) ≤
      100 * x ^ 3 := by
    have h : 100 * x ^ 3 -
        ((x - 4) * (x - 5) * (x - 6) * (x - 7) - x * (x - 1) * (x - 2) * (x - 3)) =
        116 * (x - 4) ^ 3 + 1224 * (x - 4) ^ 2 + 4856 * (x - 4) + 6424 := by ring
    linarith [show 0 ≤ 116 * (x - 4) ^ 3 + 1224 * (x - 4) ^ 2 + 4856 * (x - 4) + 6424 by
      positivity]
  have h4 : c4 ≤ c4 * x ^ 3 := by nlinarith
  have h5 : c5 * (x - 4) ≤ c5 * x ^ 3 := mul_le_mul_of_nonneg_left hp5 hc5
  have h6 : c6 * (x - 4) * (x - 5) ≤ c6 * x ^ 3 := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hp6 hc6
  have h7 : c7 * (x - 4) * (x - 5) * (x - 6) ≤ c7 * x ^ 3 := by
    have h7eq : c7 * (x - 4) * (x - 5) * (x - 6) = c7 * ((x - 4) * (x - 5) * (x - 6)) := by ring
    rw [h7eq]
    exact mul_le_mul_of_nonneg_left hp7 hc7
  have h8 : c8 * ((x - 4) * (x - 5) * (x - 6) * (x - 7) - x * (x - 1) * (x - 2) * (x - 3)) ≤
      100 * c8 * x ^ 3 := by
    have h := mul_le_mul_of_nonneg_left hp8 hc8
    linarith
  change c4 + c5 * (x - 4) + c6 * (x - 4) * (x - 5) + c7 * (x - 4) * (x - 5) * (x - 6) +
      c8 * ((x - 4) * (x - 5) * (x - 6) * (x - 7) - x * (x - 1) * (x - 2) * (x - 3)) ≤
    (c4 + c5 + c6 + c7 + 100 * c8) * x ^ 3
  linarith

/-- General $O(1/k)$ asymptotic variance rate. -/
theorem sampleVariance_convexMinimalDMI_isBigO (F : PMF (Fin 2 × Fin 2)) :
    (fun k : ℕ ↦ sampleVariance F (convexMinimalDMI k) * (k : ℝ)) =O[Filter.atTop]
      (fun _ ↦ (1 : ℝ)) := by
  rcases sampleVariance_convexMinimalDMI_mul_le F with ⟨C, _, hC⟩
  refine Asymptotics.IsBigO.of_bound C ?_
  rw [Filter.eventually_atTop]
  refine ⟨4, fun k hk ↦ ?_⟩
  have hnonneg : 0 ≤ sampleVariance F (convexMinimalDMI k) * (k : ℝ) :=
    mul_nonneg (sampleVariance_nonneg F (convexMinimalDMI k)) (Nat.cast_nonneg k)
  rw [Real.norm_of_nonneg hnonneg, norm_one, mul_one]
  exact hC k hk

/-- The $2 \times 2$ uniform joint distribution with all four entries equal to `1 / 4`. -/
def uniformTwo : PMF (Fin 2 × Fin 2) :=
  ofJointMatrix !![1 / 4, 1 / 4; 1 / 4, 1 / 4] (by
    rw [isJointMatrix_iff]
    refine ⟨fun i j ↦ ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num
    · simp [Fin.sum_univ_two]; norm_num)

lemma uniformTwo_def :
    uniformTwo = ofJointMatrix !![1 / 4, 1 / 4; 1 / 4, 1 / 4] (by
      rw [isJointMatrix_iff]
      refine ⟨fun i j ↦ ?_, ?_⟩
      · fin_cases i <;> fin_cases j <;> norm_num
      · simp [Fin.sum_univ_two]; norm_num) :=
  (rfl)

@[simp]
lemma jointMatrix_uniformTwo :
    jointMatrix uniformTwo = !![(1 / 4 : ℝ), 1 / 4; 1 / 4, 1 / 4] :=
  jointMatrix_ofJointMatrix _ _

private lemma dmiVarianceNum_diagUniformTwo (x : ℝ) :
    dmiVarianceNum x diagUniformTwo = (x ^ 2 - 5 * x + 9) / 32 := by
  dsimp only [dmiVarianceNum]
  rw [jointMatrix_diagUniformTwo]
  norm_num
  ring

private lemma dmiVarianceNum_antiDiagUniformTwo (x : ℝ) :
    dmiVarianceNum x antiDiagUniformTwo = (x ^ 2 - 5 * x + 9) / 32 := by
  dsimp only [dmiVarianceNum]
  rw [jointMatrix_antiDiagUniformTwo]
  norm_num
  ring

private lemma dmiVarianceNum_uniformTwo (x : ℝ) :
    dmiVarianceNum x uniformTwo = (x ^ 2 - 3 * x + 2) / 128 := by
  dsimp only [dmiVarianceNum]
  rw [jointMatrix_uniformTwo]
  norm_num
  ring

/-- Special-case $O(1/k^2)$ variance bound: for `F` in
`{diagUniformTwo, antiDiagUniformTwo, uniformTwo}`,
`sampleVariance F (convexMinimalDMI k) * k ^ 2` is uniformly bounded for all `4 ≤ k`. -/
theorem sampleVariance_convexMinimalDMI_special_mul_sq_le :
    ∀ F ∈ ({diagUniformTwo, antiDiagUniformTwo, uniformTwo} : Set (PMF (Fin 2 × Fin 2))),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 4 ≤ k →
        sampleVariance F (convexMinimalDMI k) * (k : ℝ) ^ 2 ≤ C := by
  intro F hF
  rcases hF with rfl | rfl | rfl
  · refine ⟨256 / 3, by norm_num, fun k hk ↦ ?_⟩
    have h := sampleVariance_mul_sq_le_of_num_le (F := diagUniformTwo) (A := 1 / 32)
      (by norm_num) (fun x hx ↦ by rw [dmiVarianceNum_diagUniformTwo]; linarith) k hk
    linarith
  · refine ⟨256 / 3, by norm_num, fun k hk ↦ ?_⟩
    have h := sampleVariance_mul_sq_le_of_num_le (F := antiDiagUniformTwo) (A := 1 / 32)
      (by norm_num) (fun x hx ↦ by rw [dmiVarianceNum_antiDiagUniformTwo]; linarith) k hk
    linarith
  · refine ⟨64 / 3, by norm_num, fun k hk ↦ ?_⟩
    have h := sampleVariance_mul_sq_le_of_num_le (F := uniformTwo) (A := 1 / 128)
      (by norm_num) (fun x hx ↦ by rw [dmiVarianceNum_uniformTwo]; linarith) k hk
    linarith

/-- Special-case $O(1/k^2)$ asymptotic variance rate. -/
theorem sampleVariance_convexMinimalDMI_special_isBigO :
    ∀ F ∈ ({diagUniformTwo, antiDiagUniformTwo, uniformTwo} : Set (PMF (Fin 2 × Fin 2))),
      (fun k : ℕ ↦ sampleVariance F (convexMinimalDMI k) * (k : ℝ) ^ 2) =O[Filter.atTop]
        (fun _ ↦ (1 : ℝ)) := by
  intro F hF
  rcases sampleVariance_convexMinimalDMI_special_mul_sq_le F hF with ⟨C, _, hC⟩
  refine Asymptotics.IsBigO.of_bound C ?_
  rw [Filter.eventually_atTop]
  refine ⟨4, fun k hk ↦ ?_⟩
  have hnonneg : 0 ≤ sampleVariance F (convexMinimalDMI k) * (k : ℝ) ^ 2 :=
    mul_nonneg (sampleVariance_nonneg F (convexMinimalDMI k)) (sq_nonneg (k : ℝ))
  rw [Real.norm_of_nonneg hnonneg, norm_one, mul_one]
  exact hC k hk

end ConvergenceRates

end

end Papers.arxiv_2608_16838
