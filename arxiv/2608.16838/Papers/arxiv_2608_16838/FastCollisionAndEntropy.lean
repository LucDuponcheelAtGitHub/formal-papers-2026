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
public import Papers.arxiv_2608_16838.ExAnteFramework
public import Papers.arxiv_2608_16838.ScoringRuleMI
public import Papers.arxiv_2608_16838.CollisionEstimators
public import PaperLib.Probability.MonteCarlo.DiscreteRejection.GeometricCost
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Fast Quadratic Collision Estimator and Log-Score Shannon Mutual Information

Section 4.3 (`Definition 40`,
sequential manipulation example `arxiv-main.tex:834-836`), Appendix E.2, and Appendix F of
Aznag, Bowers, Cummings, Hartline, vonAllmen, and Waggoner, "Sample Complexity of Peer
Prediction" (`arXiv:2608.16838v1`).

All proofs rely solely on standard Lean axioms.
-/

noncomputable section

namespace Papers.arxiv_2608_16838

open scoped BigOperators ENNReal Matrix NNReal
open MeasureTheory ProbabilityTheory

public section

/-! ### Fast Quadratic Collision Estimator and Sequential Manipulation -/

section FastCollisionEstimator

variable {n m : ℕ}

/-- Stopping time of the fast quadratic collision estimator:
stops at `t = 2` if `(I_1, J_1) ≠ (I_2, J_2)`, and otherwise draws until the first `t = K + 2 ≥ 3`
with `I_t = I_1`. -/
def fastCollisionStoppingTime (ω : ℕ → Fin n × Fin m) : ℕ∞ := by
  classical
  exact if ω 0 ≠ ω 1 then (2 : ℕ∞)
    else if h : ∃ k : ℕ, (ω (k + 2)).1 = (ω 0).1 then ((Nat.find h + 3 : ℕ) : ℕ∞)
    else ⊤

lemma fastCollisionStoppingTime_causal (n m : ℕ) :
    IsCausalStoppingENat (fastCollisionStoppingTime (n := n) (m := m)) := by
  classical
  rw [isCausalStoppingENat_iff]
  have hdir : ∀ (t : ℕ) (ω ω' : ℕ → Fin n × Fin m),
      (∀ i : Fin t, ω i.1 = ω' i.1) →
      fastCollisionStoppingTime ω = (t : ℕ∞) → fastCollisionStoppingTime ω' = (t : ℕ∞) := by
    intro t ω ω' hpre ht
    dsimp only [fastCollisionStoppingTime] at ht ⊢
    by_cases h01 : ω 0 ≠ ω 1
    · rw [ite_eq_left h01] at ht
      have hteq : 2 = t := Nat.cast_injective ht
      subst hteq
      have h0 : ω' 0 = ω 0 := (hpre ⟨0, by omega⟩).symm
      have h1 : ω' 1 = ω 1 := (hpre ⟨1, by omega⟩).symm
      have h01' : ω' 0 ≠ ω' 1 := by rwa [h0, h1]
      rw [ite_eq_left h01']
      rfl
    · rw [ite_eq_right h01] at ht
      by_cases hex : ∃ k : ℕ, (ω (k + 2)).1 = (ω 0).1
      · rw [dite_eq_left hex] at ht
        have hteq : Nat.find hex + 3 = t := Nat.cast_injective ht
        set k := Nat.find hex
        have h0 : ω' 0 = ω 0 := (hpre ⟨0, by omega⟩).symm
        have h1 : ω' 1 = ω 1 := (hpre ⟨1, by omega⟩).symm
        have h01' : ¬ (ω' 0 ≠ ω' 1) := by rwa [h0, h1]
        have hk2 : ω' (k + 2) = ω (k + 2) := (hpre ⟨k + 2, by omega⟩).symm
        have hex' : ∃ r : ℕ, (ω' (r + 2)).1 = (ω' 0).1 :=
          ⟨k, by rw [hk2, h0]; exact Nat.find_spec hex⟩
        have hmin' : ∀ r < k, ¬ (ω' (r + 2)).1 = (ω' 0).1 := by
          intro r hr
          have hr2 : ω' (r + 2) = ω (r + 2) := (hpre ⟨r + 2, by omega⟩).symm
          rw [hr2, h0]
          exact Nat.find_min hex hr
        have hfind' : Nat.find hex' = k :=
          (Nat.find_eq_iff hex').mpr ⟨by rw [hk2, h0]; exact Nat.find_spec hex, hmin'⟩
        rw [ite_eq_right h01',
          dite_eq_left hex', hfind', hteq]
      · rw [dite_eq_right hex] at ht
        exact absurd ht (ENat.top_ne_natCast t)
  exact fun t ω ω' hpre ↦
    ⟨hdir t ω ω' hpre, hdir t ω' ω (fun i ↦ (hpre i).symm)⟩

/-- Fast quadratic collision estimator: stops at `t = 2`
with payoff `-1{J_1 = J_2}` if `(I_1, J_1) ≠ (I_2, J_2)`, and otherwise draws until the next
match `I_{K+2} = I_1` (`t = K + 2 ≥ 3`) with payoff `(t - 2) - 1 = K - 1`. -/
def fastCollisionEstimator (n m : ℕ) : AEExAnteEstimator n m where
  stoppingTime := fastCollisionStoppingTime
  causal := fastCollisionStoppingTime_causal n m
  payoff t seq :=
    if ht : 2 ≤ t then
      if seq ⟨0, by omega⟩ = seq ⟨1, by omega⟩ then ((t - 2 : ℕ) : ℝ) - 1
      else -(if (seq ⟨0, by omega⟩).2 = (seq ⟨1, by omega⟩).2 then (1 : ℝ) else 0)
    else 0

private def fastCollisionPrefixEquiv (k : ℕ) {α : Type*} :
    (Fin (k + 3) → α) ≃ α × α × (Fin k → α) × α where
  toFun seq :=
    (seq ⟨0, by omega⟩, seq ⟨1, by omega⟩, fun r ↦ seq ⟨r.1 + 2, by omega⟩, seq ⟨k + 2, by omega⟩)
  invFun p t :=
    if h0 : t.1 = 0 then p.1
    else if h1 : t.1 = 1 then p.2.1
    else if hk : t.1 = k + 2 then p.2.2.2
    else p.2.2.1 ⟨t.1 - 2, by omega⟩
  left_inv seq := by
    ext t
    dsimp only
    split_ifs with h0 h1 hk
    · congr 1; exact Fin.ext h0.symm
    · congr 1; exact Fin.ext h1.symm
    · congr 1; exact Fin.ext hk.symm
    · congr 1; exact Fin.ext (by dsimp; omega)
  right_inv p := by
    rcases p with ⟨x₀, x₁, mid, last⟩
    refine Prod.ext (by dsimp only; simp) (Prod.ext (by dsimp only; simp) (Prod.ext ?_ ?_))
    · funext r
      dsimp only
      have h0 : r.1 + 2 ≠ 0 := by omega
      have h1 : r.1 + 2 ≠ 1 := by omega
      have hk : r.1 + 2 ≠ k + 2 := by omega
      rw [dite_eq_right h0, dite_eq_right h1, dite_eq_right hk]
      rfl
    · dsimp only
      have h0 : k + 2 ≠ 0 := by omega
      have h1 : k + 2 ≠ 1 := by omega
      rw [dite_eq_right h0, dite_eq_right h1, dite_eq_left rfl]

private lemma prod_fin_add_three {α : Type*} [CommMonoid α] (k : ℕ) (f : Fin (k + 3) → α) :
    (∏ r : Fin (k + 3), f r) =
      f ⟨0, by omega⟩ * f ⟨1, by omega⟩ * (∏ r : Fin k, f ⟨r.1 + 2, by omega⟩) *
        f ⟨k + 2, by omega⟩ := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_castSucc]
  simp only [← mul_assoc]
  rfl

private def IsFastCollisionPrefix (k : ℕ) (seq : Fin (k + 3) → Fin n × Fin m) : Prop :=
  seq ⟨0, by omega⟩ = seq ⟨1, by omega⟩ ∧
    (∀ r : Fin k, (seq ⟨r.1 + 2, by omega⟩).1 ≠ (seq ⟨0, by omega⟩).1) ∧
    (seq ⟨k + 2, by omega⟩).1 = (seq ⟨0, by omega⟩).1

private lemma fastCollisionStoppingTime_eq_zero_empty :
    {ω : ℕ → Fin n × Fin m | fastCollisionStoppingTime ω = ((0 : ℕ) : ℕ∞)} = ∅ := by
  classical
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, fastCollisionStoppingTime]
  split_ifs with h01 h
  · intro heq
    have h20 : ((2 : ℕ) : ℕ∞) = ((0 : ℕ) : ℕ∞) := heq
    have := Nat.cast_injective (R := ℕ∞) h20
    omega
  · intro heq
    have := Nat.cast_injective (R := ℕ∞) heq
    omega
  · exact ENat.top_ne_natCast 0

private lemma fastCollisionStoppingTime_eq_one_empty :
    {ω : ℕ → Fin n × Fin m | fastCollisionStoppingTime ω = ((1 : ℕ) : ℕ∞)} = ∅ := by
  classical
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, fastCollisionStoppingTime]
  split_ifs with h01 h
  · intro heq
    have h21 : ((2 : ℕ) : ℕ∞) = ((1 : ℕ) : ℕ∞) := heq
    have := Nat.cast_injective (R := ℕ∞) h21
    omega
  · intro heq
    have := Nat.cast_injective (R := ℕ∞) heq
    omega
  · exact ENat.top_ne_natCast 1

private lemma fastCollisionStoppingTime_eq_two_iff (ω : ℕ → Fin n × Fin m) :
    fastCollisionStoppingTime ω = ((2 : ℕ) : ℕ∞) ↔ ω 0 ≠ ω 1 := by
  classical
  dsimp only [fastCollisionStoppingTime]
  split_ifs with h01 hex
  · simp [h01]
  · refine ⟨fun h ↦ ?_, fun h ↦ absurd h h01⟩
    have := Nat.cast_injective (R := ℕ∞) h
    omega
  · exact ⟨fun h ↦ absurd h (ENat.top_ne_natCast 2), fun h ↦ absurd h h01⟩

private lemma fastCollisionStoppingTime_eq_add_three_iff (k : ℕ) (ω : ℕ → Fin n × Fin m) :
    fastCollisionStoppingTime ω = ((k + 3 : ℕ) : ℕ∞) ↔
      IsFastCollisionPrefix k (fun i : Fin (k + 3) ↦ ω i.1) := by
  classical
  dsimp only [fastCollisionStoppingTime, IsFastCollisionPrefix]
  constructor
  · intro h
    by_cases h01 : ω 0 ≠ ω 1
    · rw [ite_eq_left h01] at h
      have h2k : ((2 : ℕ) : ℕ∞) = ((k + 3 : ℕ) : ℕ∞) := h
      have := Nat.cast_injective (R := ℕ∞) h2k
      omega
    · rw [ite_eq_right h01] at h
      by_cases hex : ∃ r : ℕ, (ω (r + 2)).1 = (ω 0).1
      · rw [dite_eq_left hex] at h
        have hfind : Nat.find hex = k := by
          have := Nat.cast_injective (R := ℕ∞) h
          omega
        refine ⟨not_ne_iff.mp h01, fun r ↦ ?_, ?_⟩
        · simpa [hfind] using Nat.find_min hex (m := r.1) (by omega)
        · simpa [hfind] using Nat.find_spec hex
      · rw [dite_eq_right hex] at h
        exact absurd h (ENat.top_ne_natCast (k + 3))
  · rintro ⟨h01, hmin, hlast⟩
    have hex : ∃ r : ℕ, (ω (r + 2)).1 = (ω 0).1 := ⟨k, hlast⟩
    have hfind : Nat.find hex = k :=
      (Nat.find_eq_iff hex).mpr ⟨hlast, fun r hr ↦ hmin ⟨r, hr⟩⟩
    rw [ite_eq_right (not_not.mpr h01),
      dite_eq_left hex, hfind]

private lemma fastCollision_prob_two (F : PMF (Fin n × Fin m)) :
    (iidStreamMeasure F).real {ω | fastCollisionStoppingTime ω = ((2 : ℕ) : ℕ∞)} =
      1 - ∑ i : Fin n, ∑ j : Fin m, jointMatrix F i j ^ 2 := by
  classical
  let S : Finset (Fin 2 → Fin n × Fin m) :=
    Finset.univ.filter fun seq : Fin 2 → Fin n × Fin m ↦ seq 0 ≠ seq 1
  have hS : {ω : ℕ → Fin n × Fin m | fastCollisionStoppingTime ω = ((2 : ℕ) : ℕ∞)} =
      {ω : ℕ → Fin n × Fin m | (fun i : Fin 2 ↦ ω i.1) ∈ S} := by
    ext ω
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact fastCollisionStoppingTime_eq_two_iff ω
  rw [measureReal_stoppingTime_prefix F fastCollisionStoppingTime 2 S hS]
  have hsum :
      (∑ seq ∈ S, ∏ r : Fin 2, jointMatrix F (seq r).1 (seq r).2) =
        (∑ seq : Fin 2 → Fin n × Fin m, ∏ r : Fin 2, jointMatrix F (seq r).1 (seq r).2) -
          ∑ seq : Fin 2 → Fin n × Fin m,
            if seq 0 = seq 1 then ∏ r : Fin 2, jointMatrix F (seq r).1 (seq r).2 else 0 := by
    dsimp only [S]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun seq : Fin 2 → Fin n × Fin m ↦ seq 0 ≠ seq 1)]
    have hnot : (Finset.univ.filter fun seq : Fin 2 → Fin n × Fin m ↦ ¬ seq 0 ≠ seq 1) =
        Finset.univ.filter (fun seq : Fin 2 → Fin n × Fin m ↦ seq 0 = seq 1) := by
      ext seq; simp
    rw [hnot]
    simp_rw [Finset.sum_filter]
    ring
  have htot : (∑ seq : Fin 2 → Fin n × Fin m, ∏ r : Fin 2, jointMatrix F (seq r).1 (seq r).2) =
      1 := by
    have h1 := sampleExpectation_const 2 F 1
    simpa only [sampleExpectation_def, mul_one] using h1
  let e₂ : (Fin 2 → Fin n × Fin m) ≃ (Fin n × Fin m) × (Fin n × Fin m) :=
    { toFun := fun seq ↦ (seq 0, seq 1)
      invFun := fun p i ↦ if i = 0 then p.1 else p.2
      left_inv := fun seq ↦ by
        funext i
        fin_cases i <;> rfl
      right_inv := fun ⟨p₀, p₁⟩ ↦ rfl }
  have hdiag :
      (∑ seq : Fin 2 → Fin n × Fin m,
        if seq 0 = seq 1 then ∏ r : Fin 2, jointMatrix F (seq r).1 (seq r).2 else 0) =
        ∑ i : Fin n, ∑ j : Fin m, jointMatrix F i j ^ 2 := by
    have hsum_eq :
        (∑ seq : Fin 2 → Fin n × Fin m,
          if seq 0 = seq 1 then ∏ r : Fin 2, jointMatrix F (seq r).1 (seq r).2 else 0) =
          ∑ p : (Fin n × Fin m) × (Fin n × Fin m),
            if p.1 = p.2 then jointMatrix F p.1.1 p.1.2 * jointMatrix F p.2.1 p.2.2 else 0 := by
      refine Fintype.sum_equiv e₂ _ _ fun seq ↦ ?_
      simp only [e₂, Equiv.coe_fn_mk, Fin.prod_univ_two]
    rw [hsum_eq, Fintype.sum_prod_type]
    have hinner : ∀ p₀ : Fin n × Fin m,
        (∑ p₁ : Fin n × Fin m,
          if p₀ = p₁ then jointMatrix F p₀.1 p₀.2 * jointMatrix F p₁.1 p₁.2 else 0) =
          jointMatrix F p₀.1 p₀.2 ^ 2 := by
      intro p₀
      rw [Finset.sum_eq_single p₀]
      · simp [sq]
      · intro p₁ _ hp₁
        simp [hp₁.symm]
      · intro hmem
        exact absurd (Finset.mem_univ p₀) hmem
    simp_rw [hinner]
    rw [Fintype.sum_prod_type]
  rw [hsum, htot, hdiag]

private lemma sum_not_row_eq (F : PMF (Fin n × Fin m)) (i : Fin n) :
    (∑ p : Fin n × Fin m, if p.1 ≠ i then jointMatrix F p.1 p.2 else 0) =
      1 - (rowMarginal F i).toReal := by
  have htot : (∑ p : Fin n × Fin m, jointMatrix F p.1 p.2) = 1 := by
    rw [Fintype.sum_prod_type]; exact sum_jointMatrix F
  have hsplit : (∑ p : Fin n × Fin m, jointMatrix F p.1 p.2) =
      (∑ p : Fin n × Fin m, if p.1 = i then jointMatrix F p.1 p.2 else 0) +
        (∑ p : Fin n × Fin m, if p.1 ≠ i then jointMatrix F p.1 p.2 else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ by by_cases hp : p.1 = i <;> simp [hp]
  have heq : (∑ p : Fin n × Fin m, if p.1 = i then jointMatrix F p.1 p.2 else 0) =
      (rowMarginal F i).toReal := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
    · simp [rowMarginal_toReal]
    · intro i' _ hi'; exact Finset.sum_eq_zero fun j' _ ↦ ite_eq_right hi'
    · intro hmem; exact absurd (Finset.mem_univ i) hmem
  linarith

private lemma fastCollision_prob_add_three (k : ℕ) (F : PMF (Fin n × Fin m)) :
    (iidStreamMeasure F).real {ω | fastCollisionStoppingTime ω = ((k + 3 : ℕ) : ℕ∞)} =
      ∑ i : Fin n, (∑ j : Fin m, jointMatrix F i j ^ 2) *
        ((1 - (rowMarginal F i).toReal) ^ k * (rowMarginal F i).toReal) := by
  classical
  let S : Finset (Fin (k + 3) → Fin n × Fin m) :=
    Finset.univ.filter (IsFastCollisionPrefix k)
  have hS : {ω : ℕ → Fin n × Fin m | fastCollisionStoppingTime ω = ((k + 3 : ℕ) : ℕ∞)} =
      {ω : ℕ → Fin n × Fin m | (fun i : Fin (k + 3) ↦ ω i.1) ∈ S} := by
    ext ω
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact fastCollisionStoppingTime_eq_add_three_iff k ω
  rw [measureReal_stoppingTime_prefix F fastCollisionStoppingTime (k + 3) S hS]
  have hsum :
      (∑ seq ∈ S, ∏ r : Fin (k + 3), jointMatrix F (seq r).1 (seq r).2) =
        ∑ seq : Fin (k + 3) → Fin n × Fin m,
          if IsFastCollisionPrefix k seq then
            ∏ r : Fin (k + 3), jointMatrix F (seq r).1 (seq r).2
          else 0 := by
    simp only [S, Finset.sum_filter]
  have heq :
      (∑ seq : Fin (k + 3) → Fin n × Fin m,
          if IsFastCollisionPrefix k seq then
            ∏ r : Fin (k + 3), jointMatrix F (seq r).1 (seq r).2
          else 0) =
        ∑ p : (Fin n × Fin m) × (Fin n × Fin m) × (Fin k → Fin n × Fin m) × (Fin n × Fin m),
          if p.1 = p.2.1 ∧ (∀ r : Fin k, (p.2.2.1 r).1 ≠ p.1.1) ∧ p.2.2.2.1 = p.1.1 then
            jointMatrix F p.1.1 p.1.2 * jointMatrix F p.2.1.1 p.2.1.2 *
              (∏ r : Fin k, jointMatrix F (p.2.2.1 r).1 (p.2.2.1 r).2) *
              jointMatrix F p.2.2.2.1 p.2.2.2.2
          else 0 := by
    refine Fintype.sum_equiv (fastCollisionPrefixEquiv k) _ _ fun seq ↦ ?_
    have hp : fastCollisionPrefixEquiv k seq =
        (seq ⟨0, by omega⟩, seq ⟨1, by omega⟩,
          fun r ↦ seq ⟨r.1 + 2, by omega⟩, seq ⟨k + 2, by omega⟩) := rfl
    simp only [hp, prod_fin_add_three, IsFastCollisionPrefix]
  rw [hsum, heq, Fintype.sum_prod_type]
  have houter : ∀ p₀ : Fin n × Fin m,
      (∑ q : (Fin n × Fin m) × (Fin k → Fin n × Fin m) × (Fin n × Fin m),
        if p₀ = q.1 ∧ (∀ r : Fin k, (q.2.1 r).1 ≠ p₀.1) ∧ q.2.2.1 = p₀.1 then
          jointMatrix F p₀.1 p₀.2 * jointMatrix F q.1.1 q.1.2 *
            (∏ r : Fin k, jointMatrix F (q.2.1 r).1 (q.2.1 r).2) *
            jointMatrix F q.2.2.1 q.2.2.2
        else 0) =
      jointMatrix F p₀.1 p₀.2 ^ 2 *
        ((1 - (rowMarginal F p₀.1).toReal) ^ k * (rowMarginal F p₀.1).toReal) := by
    intro p₀
    rw [Fintype.sum_prod_type, Finset.sum_eq_single p₀]
    · rw [Fintype.sum_prod_type]
      dsimp only
      have hfactor : ∀ (mid : Fin k → Fin n × Fin m) (last : Fin n × Fin m),
          (if p₀ = p₀ ∧ (∀ r : Fin k, (mid r).1 ≠ p₀.1) ∧ last.1 = p₀.1 then
            jointMatrix F p₀.1 p₀.2 * jointMatrix F p₀.1 p₀.2 *
              (∏ r : Fin k, jointMatrix F (mid r).1 (mid r).2) *
              jointMatrix F last.1 last.2
          else 0) =
          (jointMatrix F p₀.1 p₀.2 ^ 2 *
            ∏ r : Fin k, if (mid r).1 ≠ p₀.1 then jointMatrix F (mid r).1 (mid r).2 else 0) *
            (if last.1 = p₀.1 then jointMatrix F last.1 last.2 else 0) := by
        intro mid last
        by_cases hmid : ∀ r : Fin k, (mid r).1 ≠ p₀.1
        · have hprod :
              (∏ r : Fin k, if (mid r).1 ≠ p₀.1 then jointMatrix F (mid r).1 (mid r).2 else 0) =
                ∏ r : Fin k, jointMatrix F (mid r).1 (mid r).2 :=
            Finset.prod_congr rfl fun r _ ↦ ite_eq_left (hmid r)
          rw [hprod]
          by_cases hlast : last.1 = p₀.1
          · rw [ite_eq_left ⟨rfl, hmid, hlast⟩, ite_eq_left hlast]
            ring
          · rw [ite_eq_right (fun h ↦ hlast h.2.2), ite_eq_right hlast, mul_zero]
        · push Not at hmid
          rcases hmid with ⟨r₀, hr₀⟩
          have hprod0 :
              (∏ r : Fin k, if (mid r).1 ≠ p₀.1 then jointMatrix F (mid r).1 (mid r).2 else 0) =
                0 :=
            Finset.prod_eq_zero (Finset.mem_univ r₀) (ite_eq_right (not_not.mpr hr₀))
          have hnotall : ¬ (∀ r : Fin k, (mid r).1 ≠ p₀.1) := fun h ↦ h r₀ hr₀
          rw [ite_eq_right (fun h ↦ hnotall h.2.1), hprod0, mul_zero, zero_mul]
      rw [Finset.sum_congr rfl fun mid _ ↦ Finset.sum_congr rfl fun last _ ↦ hfactor mid last]
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      have hmid_sum :
          (∑ mid : Fin k → Fin n × Fin m,
            ∏ r : Fin k, if (mid r).1 ≠ p₀.1 then jointMatrix F (mid r).1 (mid r).2 else 0) =
            (1 - (rowMarginal F p₀.1).toReal) ^ k := by
        have hps := Fintype.prod_sum (fun (_ : Fin k) (x : Fin n × Fin m) ↦
          if x.1 ≠ p₀.1 then jointMatrix F x.1 x.2 else 0)
        rw [← hps, Finset.prod_congr rfl (fun _ _ ↦ sum_not_row_eq F p₀.1),
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hlast_sum :
          (∑ last : Fin n × Fin m, if last.1 = p₀.1 then jointMatrix F last.1 last.2 else 0) =
            (rowMarginal F p₀.1).toReal := by
        rw [Fintype.sum_prod_type, Finset.sum_eq_single p₀.1]
        · simp only [↓reduceIte, rowMarginal_toReal]
        · intro i' _ hi'
          refine Finset.sum_eq_zero fun j₁ _ ↦ ite_eq_right hi'
        · intro hmem
          exact absurd (Finset.mem_univ p₀.1) hmem
      rw [hmid_sum, hlast_sum, mul_assoc]
    · intro p₁ _ hp₁
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      rw [ite_eq_right (fun h ↦ hp₁ h.1.symm)]
    · intro hmem
      exact absurd (Finset.mem_univ p₀) hmem
  simp_rw [houter, Fintype.sum_prod_type, ← Finset.sum_mul]

private lemma jointMatrix_eq_zero_of_rowMarginal_eq_zero {F : PMF (Fin n × Fin m)} {i : Fin n}
    (hi : rowMarginal F i = 0) (j : Fin m) : jointMatrix F i j = 0 := by
  have hle : jointMatrix F i j ≤ (rowMarginal F i).toReal := by
    rw [rowMarginal_toReal]
    exact Finset.single_le_sum (f := fun j' ↦ jointMatrix F i j')
      (fun _ _ ↦ jointMatrix_nonneg F i _) (Finset.mem_univ j)
  rw [hi, ENNReal.toReal_zero] at hle
  exact le_antisymm hle (jointMatrix_nonneg F i j)

private lemma fastCollision_prob_summable (F : PMF (Fin n × Fin m)) :
    Summable fun t : ℕ ↦
      (iidStreamMeasure F).real {ω | fastCollisionStoppingTime ω = (t : ℕ∞)} := by
  classical
  rw [← summable_nat_add_iff 3]
  simp_rw [fastCollision_prob_add_three]
  refine summable_sum fun i _ ↦ ?_
  by_cases hi : rowMarginal F i = 0
  · simp [hi, summable_zero]
  · refine ((geom_summable (rowMarginal F i) (pos_iff_ne_zero.mpr hi)
      ((rowMarginal F).coe_le_one i)).mul_left
      (∑ j : Fin m, jointMatrix F i j ^ 2)).congr fun k ↦ ?_
    rw [collision_geom_term_eq F i hi k]

private lemma fastCollision_stop_summable (F : PMF (Fin n × Fin m)) :
    Summable fun t : ℕ ↦
      (t : ℝ) * (iidStreamMeasure F).real {ω | fastCollisionStoppingTime ω = (t : ℕ∞)} := by
  classical
  rw [← summable_nat_add_iff 3]
  have hpt : (fun k : ℕ ↦
      ((k + 3 : ℕ) : ℝ) *
        (iidStreamMeasure F).real {ω | fastCollisionStoppingTime ω = ((k + 3 : ℕ) : ℕ∞)}) =
      fun k : ℕ ↦ ∑ i : Fin n, (∑ j : Fin m, jointMatrix F i j ^ 2) *
        (if h : rowMarginal F i = 0 then 0 else
          (PMF.geometricPMF (rowMarginal F i) (pos_iff_ne_zero.mpr h)
            ((rowMarginal F).coe_le_one i) k).toReal * (((k : ℝ) + 1) + 2)) := by
    ext k
    rw [fastCollision_prob_add_three, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : rowMarginal F i = 0
    · simp [hi]
    · simp only [hi, ↓reduceDIte]
      rw [← collision_geom_term_eq F i hi k]
      push_cast
      ring
  rw [hpt]
  refine summable_sum fun i _ ↦ ?_
  by_cases hi : rowMarginal F i = 0
  · simp [hi, summable_zero]
  · simp only [hi, ↓reduceDIte]
    have hp0 : 0 < rowMarginal F i := pos_iff_ne_zero.mpr hi
    have hp1 : rowMarginal F i ≤ 1 := (rowMarginal F).coe_le_one i
    exact (((geom_add_one_summable (rowMarginal F i) hp0 hp1).add
      ((geom_summable (rowMarginal F i) hp0 hp1).mul_left 2)).congr fun k ↦ by ring).mul_left
      (∑ j : Fin m, jointMatrix F i j ^ 2)

/-- Almost-sure finiteness of the fast quadratic collision estimator's stopping time. -/
theorem fastCollisionEstimator_ae_finite (F : PMF (Fin n × Fin m)) :
    ∀ᵐ ω ∂iidStreamMeasure F, (fastCollisionEstimator n m).stoppingTime ω ≠ ⊤ := by
  classical
  refine ae_ne_top_of_tsum_real_eq_one F fastCollisionStoppingTime
    (fastCollisionStoppingTime_causal n m) ?_
  rw [tsum_nat_shift_three (fastCollision_prob_summable F)]
  have h0 :
      (iidStreamMeasure F).real {ω | fastCollisionStoppingTime ω = ((0 : ℕ) : ℕ∞)} = 0 := by
    rw [fastCollisionStoppingTime_eq_zero_empty]; simp
  have h1 :
      (iidStreamMeasure F).real {ω | fastCollisionStoppingTime ω = ((1 : ℕ) : ℕ∞)} = 0 := by
    rw [fastCollisionStoppingTime_eq_one_empty]; simp
  rw [h0, h1, zero_add, zero_add, fastCollision_prob_two]
  simp_rw [fastCollision_prob_add_three]
  have hsumm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Summable fun k : ℕ ↦ (∑ j : Fin m, jointMatrix F i j ^ 2) *
        ((1 - (rowMarginal F i).toReal) ^ k * (rowMarginal F i).toReal) := by
    intro i _
    by_cases hi : rowMarginal F i = 0
    · simp [hi, summable_zero]
    · refine ((geom_summable (rowMarginal F i) (pos_iff_ne_zero.mpr hi)
        ((rowMarginal F).coe_le_one i)).mul_left
        (∑ j : Fin m, jointMatrix F i j ^ 2)).congr fun k ↦ ?_
      rw [collision_geom_term_eq F i hi k]
  rw [Summable.tsum_finsetSum hsumm]
  have hterm : ∀ i : Fin n,
      (∑' k : ℕ, (∑ j : Fin m, jointMatrix F i j ^ 2) *
        ((1 - (rowMarginal F i).toReal) ^ k * (rowMarginal F i).toReal)) =
        ∑ j : Fin m, jointMatrix F i j ^ 2 := by
    intro i
    by_cases hi : rowMarginal F i = 0
    · have hj0 := jointMatrix_eq_zero_of_rowMarginal_eq_zero hi
      simp only [hj0, sq, mul_zero, zero_mul, Finset.sum_const_zero, tsum_zero]
    · rw [tsum_mul_left]
      have hg : (∑' k : ℕ, (1 - (rowMarginal F i).toReal) ^ k * (rowMarginal F i).toReal) = 1 := by
        simpa only [collision_geom_term_eq F i hi] using
          geom_tsum (rowMarginal F i) (pos_iff_ne_zero.mpr hi) ((rowMarginal F).coe_le_one i)
      rw [hg, mul_one]
  simp_rw [hterm]
  ring

private lemma fastCollision_eval_norm_summable (F : PMF (Fin n × Fin m)) :
    Summable fun t : ℕ ↦
      ∫ ω in {ω | (fastCollisionEstimator n m).stoppingTime ω = (t : ℕ∞)},
        ‖(fastCollisionEstimator n m).eval ω‖ ∂iidStreamMeasure F := by
  classical
  rw [← summable_nat_add_iff 3]
  have hpt : (fun k : ℕ ↦
      ∫ ω in {ω | fastCollisionStoppingTime ω = ((k + 3 : ℕ) : ℕ∞)},
        ‖(fastCollisionEstimator n m).eval ω‖ ∂iidStreamMeasure F) =
      fun k : ℕ ↦ ∑ i : Fin n, (∑ j : Fin m, jointMatrix F i j ^ 2) *
        (if h : rowMarginal F i = 0 then 0 else
          (PMF.geometricPMF (rowMarginal F i) (pos_iff_ne_zero.mpr h)
            ((rowMarginal F).coe_le_one i) k).toReal * (k : ℝ)) := by
    ext k
    have hcongr :
        (∫ ω in {ω | fastCollisionStoppingTime ω = ((k + 3 : ℕ) : ℕ∞)},
            ‖(fastCollisionEstimator n m).eval ω‖ ∂iidStreamMeasure F) =
          ∫ _ in {ω | fastCollisionStoppingTime ω = ((k + 3 : ℕ) : ℕ∞)},
            (k : ℝ) ∂iidStreamMeasure F := by
      refine setIntegral_congr_fun
        ((fastCollisionStoppingTime_causal n m).measurableSet_eq (k + 3)) fun ω hω ↦ ?_
      have hω' : fastCollisionStoppingTime ω = ((k + 3 : ℕ) : ℕ∞) := hω
      have hpref := (fastCollisionStoppingTime_eq_add_three_iff k ω).mp hω'
      rw [(fastCollisionEstimator n m).eval_apply_of_eq_coe hω']
      dsimp only [fastCollisionEstimator]
      rw [dite_eq_left (by omega : 2 ≤ k + 3),
        ite_eq_left hpref.1]
      have hval : (((k + 3 - 2 : ℕ) : ℝ) - 1) = (k : ℝ) := by
        have hksub : k + 3 - 2 = k + 1 := by omega
        rw [hksub]
        push_cast
        ring
      rw [hval, Real.norm_of_nonneg (Nat.cast_nonneg k)]
    rw [hcongr, setIntegral_const, smul_eq_mul, mul_comm, fastCollision_prob_add_three,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : rowMarginal F i = 0
    · simp [hi]
    · simp only [hi, ↓reduceDIte]
      rw [← collision_geom_term_eq F i hi k]
      ring
  have hstop_eq : (fastCollisionEstimator n m).stoppingTime = fastCollisionStoppingTime := rfl
  simp_rw [hstop_eq]
  rw [hpt]
  refine summable_sum fun i _ ↦ ?_
  by_cases hi : rowMarginal F i = 0
  · simp [hi, summable_zero]
  · simp only [hi, ↓reduceDIte]
    exact (geom_nat_summable (rowMarginal F i) (pos_iff_ne_zero.mpr hi)
      ((rowMarginal F).coe_le_one i)).mul_left (∑ j : Fin m, jointMatrix F i j ^ 2)

/-- Exact expected sample complexity of the fast quadratic collision estimator: `2 + ∑ i, F(i) *
∑ j, p_i(j)^2`. -/
theorem aeExAnteExpectedSamples_fastCollisionEstimator_eq (F : PMF (Fin n × Fin m)) :
    aeExAnteExpectedSamples (fastCollisionEstimator n m) F =
      2 + ∑ i : Fin n, (rowMarginal F i).toReal * ∑ j : Fin m, rowPosteriorVec F i j ^ 2 := by
  classical
  rcases aeExAnte_integrable_and_integral_of_prefix (fastCollisionEstimator n m) F
    (fastCollisionEstimator_ae_finite F) (fastCollision_stop_summable F)
    (fastCollision_eval_norm_summable F) with ⟨_, _, _, hsamp⟩
  change aeExAnteExpectedSamples (fastCollisionEstimator n m) F =
    ∑' t : ℕ, (t : ℝ) * (iidStreamMeasure F).real {ω | fastCollisionStoppingTime ω = (t : ℕ∞)}
    at hsamp
  rw [hsamp, tsum_nat_shift_three (fastCollision_stop_summable F)]
  have h0 :
      (iidStreamMeasure F).real {ω | fastCollisionStoppingTime ω = ((0 : ℕ) : ℕ∞)} = 0 := by
    rw [fastCollisionStoppingTime_eq_zero_empty]; simp
  have h1 :
      (iidStreamMeasure F).real {ω | fastCollisionStoppingTime ω = ((1 : ℕ) : ℕ∞)} = 0 := by
    rw [fastCollisionStoppingTime_eq_one_empty]; simp
  rw [h0, h1, fastCollision_prob_two]
  simp only [CharP.cast_eq_zero, Nat.cast_one, mul_zero, zero_add]
  have hpt : (fun k : ℕ ↦
      ((k + 3 : ℕ) : ℝ) *
        (iidStreamMeasure F).real {ω | fastCollisionStoppingTime ω = ((k + 3 : ℕ) : ℕ∞)}) =
      fun k : ℕ ↦ ∑ i : Fin n, (∑ j : Fin m, jointMatrix F i j ^ 2) *
        (((k : ℝ) + 3) * ((1 - (rowMarginal F i).toReal) ^ k * (rowMarginal F i).toReal)) := by
    ext k
    rw [fastCollision_prob_add_three, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    ring
  rw [hpt]
  have hsumm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Summable fun k : ℕ ↦ (∑ j : Fin m, jointMatrix F i j ^ 2) *
        (((k : ℝ) + 3) * ((1 - (rowMarginal F i).toReal) ^ k * (rowMarginal F i).toReal)) := by
    intro i _
    by_cases hi : rowMarginal F i = 0
    · simp [hi, summable_zero]
    · have hp0 : 0 < rowMarginal F i := pos_iff_ne_zero.mpr hi
      have hp1 : rowMarginal F i ≤ 1 := (rowMarginal F).coe_le_one i
      refine (((geom_add_one_summable (rowMarginal F i) hp0 hp1).add
        ((geom_summable (rowMarginal F i) hp0 hp1).mul_left 2)).mul_left
        (∑ j : Fin m, jointMatrix F i j ^ 2)).congr fun k ↦ ?_
      rw [← collision_geom_term_eq F i hi k]
      ring
  rw [Summable.tsum_finsetSum hsumm]
  have hterm : ∀ i : Fin n,
      (∑' k : ℕ, (∑ j : Fin m, jointMatrix F i j ^ 2) *
        (((k : ℝ) + 3) * ((1 - (rowMarginal F i).toReal) ^ k * (rowMarginal F i).toReal))) =
        2 * (∑ j : Fin m, jointMatrix F i j ^ 2) +
          (rowMarginal F i).toReal * ∑ j : Fin m, rowPosteriorVec F i j ^ 2 := by
    intro i
    by_cases hi : rowMarginal F i = 0
    · have hj0 := jointMatrix_eq_zero_of_rowMarginal_eq_zero hi
      simp only [hj0, hi, ENNReal.toReal_zero, sq, mul_zero, zero_mul, add_zero,
        Finset.sum_const_zero, tsum_zero]
    · rw [tsum_mul_left]
      have hp0 : 0 < rowMarginal F i := pos_iff_ne_zero.mpr hi
      have hp1 : rowMarginal F i ≤ 1 := (rowMarginal F).coe_le_one i
      have hadd := (geom_add_one_summable (rowMarginal F i) hp0 hp1).tsum_add
        ((geom_summable (rowMarginal F i) hp0 hp1).mul_left 2)
      have hpt2 : (fun k : ℕ ↦
          (PMF.geometricPMF (rowMarginal F i) hp0 hp1 k).toReal * ((k : ℝ) + 1) +
            2 * (PMF.geometricPMF (rowMarginal F i) hp0 hp1 k).toReal) =
          fun k : ℕ ↦ ((k : ℝ) + 3) *
            ((1 - (rowMarginal F i).toReal) ^ k * (rowMarginal F i).toReal) := by
        ext k
        rw [collision_geom_term_eq F i hi k]
        ring
      rw [hpt2, PMF.tsum_add_one_mul_geometricPMF, tsum_mul_left, geom_tsum] at hadd
      rw [hadd]
      have hpos : (rowMarginal F i).toReal ≠ 0 :=
        (ENNReal.toReal_pos hi ((rowMarginal F).apply_ne_top i)).ne'
      have hpost_sq : (∑ j : Fin m, jointMatrix F i j ^ 2) =
          (rowMarginal F i).toReal ^ 2 * ∑ j : Fin m, rowPosteriorVec F i j ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← rowMarginal_mul_rowPosteriorVec F i j]
        ring
      rw [hpost_sq]
      field_simp [hpos]
      ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Expected sample complexity of the fast quadratic collision estimator is at most `3`. -/
theorem aeExAnteExpectedSamples_fastCollisionEstimator_le (F : PMF (Fin n × Fin m)) :
    aeExAnteExpectedSamples (fastCollisionEstimator n m) F ≤ 3 := by
  rw [aeExAnteExpectedSamples_fastCollisionEstimator_eq]
  have hpost_le : ∀ i : Fin n, ∑ j : Fin m, rowPosteriorVec F i j ^ 2 ≤ 1 := by
    intro i
    have hp := isProbDist_rowPosteriorVec F i
    calc
      (∑ j : Fin m, rowPosteriorVec F i j ^ 2) ≤ ∑ j : Fin m, rowPosteriorVec F i j :=
        Finset.sum_le_sum fun j _ ↦ by nlinarith [hp.nonneg j, hp.le_one j]
      _ = 1 := hp.sum_eq_one
  have hsum_le :
      (∑ i : Fin n, (rowMarginal F i).toReal * ∑ j : Fin m, rowPosteriorVec F i j ^ 2) ≤
        ∑ i : Fin n, (rowMarginal F i).toReal :=
    Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (hpost_le i)
  have hmarg : (∑ i : Fin n, (rowMarginal F i).toReal) = 1 := by
    simp_rw [rowMarginal_toReal]
    exact sum_jointMatrix F
  linarith

/-- Unbiasedness of the fast quadratic collision estimator for `valueOfInfo quadraticScore`. -/
theorem aeExAnteExpectation_fastCollisionEstimator (F : PMF (Fin n × Fin m)) :
    aeExAnteExpectation (fastCollisionEstimator n m) F = valueOfInfo quadraticScore F := by
  classical
  rcases aeExAnte_integrable_and_integral_of_prefix (fastCollisionEstimator n m) F
    (fastCollisionEstimator_ae_finite F) (fastCollision_stop_summable F)
    (fastCollision_eval_norm_summable F) with ⟨_, _, hexp, _⟩
  have hstop_eq : (fastCollisionEstimator n m).stoppingTime = fastCollisionStoppingTime := rfl
  simp_rw [hstop_eq] at hexp
  rw [hexp]
  have hsumm : Summable fun t : ℕ ↦
      ∫ ω in {ω | fastCollisionStoppingTime ω = (t : ℕ∞)},
        (fastCollisionEstimator n m).payoff t (fun i : Fin t ↦ ω i.1) ∂iidStreamMeasure F := by
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
      (fastCollision_eval_norm_summable F)
    have hnorm_le :
        ‖∫ ω in {ω | fastCollisionStoppingTime ω = (t : ℕ∞)},
            (fastCollisionEstimator n m).payoff t (fun i : Fin t ↦ ω i.1) ∂iidStreamMeasure F‖ ≤
          ∫ ω in {ω | fastCollisionStoppingTime ω = (t : ℕ∞)},
            ‖(fastCollisionEstimator n m).payoff t (fun i : Fin t ↦ ω i.1)‖ ∂iidStreamMeasure F :=
      norm_integral_le_integral_norm _
    have hcongr :
        (∫ ω in {ω | fastCollisionStoppingTime ω = (t : ℕ∞)},
            ‖(fastCollisionEstimator n m).payoff t (fun i : Fin t ↦ ω i.1)‖ ∂iidStreamMeasure F) =
          ∫ ω in {ω | fastCollisionStoppingTime ω = (t : ℕ∞)},
            ‖(fastCollisionEstimator n m).eval ω‖ ∂iidStreamMeasure F :=
      setIntegral_congr_fun ((fastCollisionStoppingTime_causal n m).measurableSet_eq t)
        fun ω hω ↦ by rw [(fastCollisionEstimator n m).eval_apply_of_eq_coe hω]
    exact hnorm_le.trans_eq hcongr
  rw [tsum_nat_shift_three hsumm]
  have h0 :
      (∫ ω in {ω | fastCollisionStoppingTime ω = ((0 : ℕ) : ℕ∞)},
        (fastCollisionEstimator n m).payoff 0 (fun i : Fin 0 ↦ ω i.1) ∂iidStreamMeasure F) = 0 := by
    rw [fastCollisionStoppingTime_eq_zero_empty]; simp
  have h1 :
      (∫ ω in {ω | fastCollisionStoppingTime ω = ((1 : ℕ) : ℕ∞)},
        (fastCollisionEstimator n m).payoff 1 (fun i : Fin 1 ↦ ω i.1) ∂iidStreamMeasure F) = 0 := by
    rw [fastCollisionStoppingTime_eq_one_empty]; simp
  rw [h0, h1, zero_add, zero_add]
  have h2 :
      (∫ ω in {ω | fastCollisionStoppingTime ω = ((2 : ℕ) : ℕ∞)},
        (fastCollisionEstimator n m).payoff 2 (fun i : Fin 2 ↦ ω i.1) ∂iidStreamMeasure F) =
        (∑ i : Fin n, ∑ j : Fin m, jointMatrix F i j ^ 2) -
          ∑ j : Fin m, colPriorVec F j ^ 2 := by
    let S : Finset (Fin 2 → Fin n × Fin m) :=
      Finset.univ.filter fun seq : Fin 2 → Fin n × Fin m ↦ seq 0 ≠ seq 1
    have hS : {ω : ℕ → Fin n × Fin m | fastCollisionStoppingTime ω = ((2 : ℕ) : ℕ∞)} =
        {ω : ℕ → Fin n × Fin m | (fun i : Fin 2 ↦ ω i.1) ∈ S} := by
      ext ω
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      exact fastCollisionStoppingTime_eq_two_iff ω
    rw [setIntegral_stoppingTime_prefix F fastCollisionStoppingTime 2 S hS]
    let e₂ : (Fin 2 → Fin n × Fin m) ≃ (Fin n × Fin m) × (Fin n × Fin m) :=
      { toFun := fun seq ↦ (seq 0, seq 1)
        invFun := fun p i ↦ if i = 0 then p.1 else p.2
        left_inv := fun seq ↦ by
          funext i
          fin_cases i <;> rfl
        right_inv := fun ⟨p₀, p₁⟩ ↦ rfl }
    have hsum :
        (∑ seq ∈ S, (∏ r : Fin 2, jointMatrix F (seq r).1 (seq r).2) *
          (fastCollisionEstimator n m).payoff 2 seq) =
          ∑ p : (Fin n × Fin m) × (Fin n × Fin m),
            (jointMatrix F p.1.1 p.1.2 * jointMatrix F p.2.1 p.2.2) *
              ((if p.1 = p.2 then (1 : ℝ) else 0) - (if p.1.2 = p.2.2 then (1 : ℝ) else 0)) := by
      have hsum_eq :
          (∑ seq : Fin 2 → Fin n × Fin m,
            (∏ r : Fin 2, jointMatrix F (seq r).1 (seq r).2) *
              ((if seq 0 = seq 1 then (1 : ℝ) else 0) -
                (if (seq 0).2 = (seq 1).2 then (1 : ℝ) else 0))) =
            ∑ p : (Fin n × Fin m) × (Fin n × Fin m),
              (jointMatrix F p.1.1 p.1.2 * jointMatrix F p.2.1 p.2.2) *
                ((if p.1 = p.2 then (1 : ℝ) else 0) -
                  (if p.1.2 = p.2.2 then (1 : ℝ) else 0)) := by
        refine Fintype.sum_equiv e₂ _ _ fun seq ↦ ?_
        simp [e₂, Fin.prod_univ_two]
      rw [← hsum_eq]
      simp only [S, Finset.sum_filter]
      refine Finset.sum_congr rfl fun seq _ ↦ ?_
      dsimp only [fastCollisionEstimator]
      rw [dite_eq_left (by omega : 2 ≤ 2)]
      by_cases h01 : seq 0 = seq 1
      · simp [h01]
      · simp [h01]
    rw [hsum]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    congr 1
    · rw [Fintype.sum_prod_type]
      have hinner : ∀ p₀ : Fin n × Fin m,
          (∑ p₁ : Fin n × Fin m,
            (jointMatrix F p₀.1 p₀.2 * jointMatrix F p₁.1 p₁.2) *
              if p₀ = p₁ then (1 : ℝ) else 0) =
            jointMatrix F p₀.1 p₀.2 ^ 2 := by
        intro p₀
        rw [Finset.sum_eq_single p₀]
        · simp [sq]
        · intro p₁ _ hp₁
          simp [hp₁.symm]
        · intro hmem
          exact absurd (Finset.mem_univ p₀) hmem
      simp_rw [hinner, Fintype.sum_prod_type]
    · rw [Fintype.sum_prod_type]
      have hinner : ∀ p₀ : Fin n × Fin m,
          (∑ p₁ : Fin n × Fin m,
            (jointMatrix F p₀.1 p₀.2 * jointMatrix F p₁.1 p₁.2) *
              if p₀.2 = p₁.2 then (1 : ℝ) else 0) =
            jointMatrix F p₀.1 p₀.2 * colPriorVec F p₀.2 := by
        intro p₀
        rw [Fintype.sum_prod_type]
        have hrow : ∀ i₁ : Fin n,
            (∑ j₁ : Fin m,
              (jointMatrix F p₀.1 p₀.2 * jointMatrix F i₁ j₁) *
                if p₀.2 = j₁ then (1 : ℝ) else 0) =
              jointMatrix F p₀.1 p₀.2 * jointMatrix F i₁ p₀.2 := by
          intro i₁
          rw [Finset.sum_eq_single p₀.2]
          · simp
          · intro j₁ _ hj₁
            simp [hj₁.symm]
          · intro hmem
            exact absurd (Finset.mem_univ p₀.2) hmem
        simp_rw [hrow, ← Finset.mul_sum, ← colMarginal_toReal, colPriorVec_apply]
      simp_rw [hinner, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_mul, ← colMarginal_toReal, colPriorVec_apply, sq]
  have hstep : ∀ k : ℕ,
      (∫ ω in {ω | fastCollisionStoppingTime ω = ((k + 3 : ℕ) : ℕ∞)},
        (fastCollisionEstimator n m).payoff (k + 3) (fun i : Fin (k + 3) ↦ ω i.1)
          ∂iidStreamMeasure F) =
        ∑ i : Fin n, (∑ j : Fin m, jointMatrix F i j ^ 2) *
          ((k : ℝ) * ((1 - (rowMarginal F i).toReal) ^ k * (rowMarginal F i).toReal)) := by
    intro k
    have hcongr :
        (∫ ω in {ω | fastCollisionStoppingTime ω = ((k + 3 : ℕ) : ℕ∞)},
          (fastCollisionEstimator n m).payoff (k + 3) (fun i : Fin (k + 3) ↦ ω i.1)
            ∂iidStreamMeasure F) =
          ∫ _ in {ω | fastCollisionStoppingTime ω = ((k + 3 : ℕ) : ℕ∞)},
            (k : ℝ) ∂iidStreamMeasure F := by
      refine setIntegral_congr_fun
        ((fastCollisionStoppingTime_causal n m).measurableSet_eq (k + 3)) fun ω hω ↦ ?_
      have hω' : fastCollisionStoppingTime ω = ((k + 3 : ℕ) : ℕ∞) := hω
      have hpref := (fastCollisionStoppingTime_eq_add_three_iff k ω).mp hω'
      dsimp only [fastCollisionEstimator]
      rw [dite_eq_left (by omega : 2 ≤ k + 3),
        ite_eq_left hpref.1]
      have hksub : k + 3 - 2 = k + 1 := by omega
      rw [hksub]
      push_cast
      ring
    rw [hcongr, setIntegral_const, smul_eq_mul, mul_comm, fastCollision_prob_add_three,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  simp_rw [hstep]
  have hsumm_i : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Summable fun k : ℕ ↦ (∑ j : Fin m, jointMatrix F i j ^ 2) *
        ((k : ℝ) * ((1 - (rowMarginal F i).toReal) ^ k * (rowMarginal F i).toReal)) := by
    intro i _
    by_cases hi : rowMarginal F i = 0
    · simp [hi, summable_zero]
    · refine ((geom_nat_summable (rowMarginal F i) (pos_iff_ne_zero.mpr hi)
        ((rowMarginal F).coe_le_one i)).mul_left
        (∑ j : Fin m, jointMatrix F i j ^ 2)).congr fun k ↦ ?_
      rw [collision_geom_term_eq F i hi k]
      ring
  rw [h2, Summable.tsum_finsetSum hsumm_i]
  have hterm : ∀ i : Fin n,
      (∑' k : ℕ, (∑ j : Fin m, jointMatrix F i j ^ 2) *
        ((k : ℝ) * ((1 - (rowMarginal F i).toReal) ^ k * (rowMarginal F i).toReal))) =
        (rowMarginal F i).toReal * (∑ j : Fin m, rowPosteriorVec F i j ^ 2) -
          ∑ j : Fin m, jointMatrix F i j ^ 2 := by
    intro i
    by_cases hi : rowMarginal F i = 0
    · have hj0 := jointMatrix_eq_zero_of_rowMarginal_eq_zero hi
      simp only [hj0, hi, ENNReal.toReal_zero, sq, mul_zero, zero_mul, sub_zero,
        Finset.sum_const_zero, tsum_zero]
    · rw [tsum_mul_left]
      have hp0 : 0 < rowMarginal F i := pos_iff_ne_zero.mpr hi
      have hp1 : rowMarginal F i ≤ 1 := (rowMarginal F).coe_le_one i
      have hg :
          (∑' k : ℕ, (k : ℝ) * ((1 - (rowMarginal F i).toReal) ^ k * (rowMarginal F i).toReal)) =
            (rowMarginal F i).toReal⁻¹ - 1 := by
        simpa only [collision_geom_term_eq F i hi, mul_comm] using geom_nat_tsum _ hp0 hp1
      rw [hg]
      have hpos : (rowMarginal F i).toReal ≠ 0 :=
        (ENNReal.toReal_pos hi ((rowMarginal F).apply_ne_top i)).ne'
      have hpost_sq : (∑ j : Fin m, jointMatrix F i j ^ 2) =
          (rowMarginal F i).toReal ^ 2 * ∑ j : Fin m, rowPosteriorVec F i j ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← rowMarginal_mul_rowPosteriorVec F i j]
        ring
      rw [hpost_sq]
      field_simp [hpos]
  simp_rw [hterm, Finset.sum_sub_distrib, valueOfInfo_quadraticScore]
  ring

/-- The fast quadratic collision estimator is an ex-ante `3`-sample unbiased estimator of
`valueOfInfo quadraticScore`. -/
theorem isAEExAnteBoundedUnbiased_fastCollisionEstimator (n m : ℕ) :
    IsAEExAnteBoundedUnbiased (fastCollisionEstimator n m) 3
      (valueOfInfo quadraticScore) := by
  rw [isAEExAnteBoundedUnbiased_iff]
  intro F
  rcases aeExAnte_integrable_and_integral_of_prefix (fastCollisionEstimator n m) F
    (fastCollisionEstimator_ae_finite F) (fastCollision_stop_summable F)
    (fastCollision_eval_norm_summable F) with ⟨heval, hstop, _, _⟩
  exact ⟨fastCollisionEstimator_ae_finite F, heval, hstop,
    aeExAnteExpectation_fastCollisionEstimator F,
    aeExAnteExpectedSamples_fastCollisionEstimator_le F⟩

/-- Sequential manipulation example for the fast quadratic collision estimator
(`arxiv-main.tex:834-836`): when `2 ≤ n` and `1 ≤ K`, if the first two samples agree (`ω 0 = ω 1`)
and the row player deliberately reports `I_r ≠ I_0` for `r = 2, ..., K` before matching
`I_{K+1} = I_0`, the estimator stops at `K + 2` samples and pays `K - 1`. -/
theorem fastCollision_sequential_manipulation {n m K : ℕ} (_hn : 2 ≤ n) (hK : 1 ≤ K)
    (ω : ℕ → Fin n × Fin m) (h01 : ω 0 = ω 1)
    (hne : ∀ r < K - 1, (ω (r + 2)).1 ≠ (ω 0).1)
    (heq : (ω (K + 1)).1 = (ω 0).1) :
    (fastCollisionEstimator n m).stoppingTime ω = ((K + 2 : ℕ) : ℕ∞) ∧
      (fastCollisionEstimator n m).eval ω = (K : ℝ) - 1 := by
  have hk_add : K + 1 = (K - 1) + 2 := by omega
  have hk_add3 : K + 2 = (K - 1) + 3 := by omega
  have hstop : (fastCollisionEstimator n m).stoppingTime ω = ((K + 2 : ℕ) : ℕ∞) := by
    dsimp only [fastCollisionEstimator]
    rw [hk_add3, fastCollisionStoppingTime_eq_add_three_iff (K - 1) ω]
    refine ⟨h01, fun r ↦ hne r.1 r.2, ?_⟩
    simpa only [← hk_add] using heq
  refine ⟨hstop, ?_⟩
  rw [(fastCollisionEstimator n m).eval_apply_of_eq_coe hstop]
  dsimp only [fastCollisionEstimator]
  rw [dite_eq_left (by omega : 2 ≤ K + 2),
    ite_eq_left h01]
  have hksub : K + 2 - 2 = K := by omega
  simp only [hksub]

/-- Non-vacuity witness for `fastCollision_sequential_manipulation`: for any `2 ≤ n`, `1 ≤ m`,
and `1 ≤ K`, there exists a sample stream `ω` attaining stopping time `K + 2` and payoff `K - 1`. -/
theorem exists_fastCollision_sequential_manipulation {n m K : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hK : 1 ≤ K) :
    ∃ ω : ℕ → Fin n × Fin m,
      (fastCollisionEstimator n m).stoppingTime ω = ((K + 2 : ℕ) : ℕ∞) ∧
        (fastCollisionEstimator n m).eval ω = (K : ℝ) - 1 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let j₀ : Fin m := ⟨0, by omega⟩
  let ω : ℕ → Fin n × Fin m := fun t ↦
    if t = 0 ∨ t = 1 ∨ t = K + 1 then (i₀, j₀) else (i₁, j₀)
  have h01 : ω 0 = ω 1 := by simp [ω]
  have hne : ∀ r < K - 1, (ω (r + 2)).1 ≠ (ω 0).1 := by
    intro r hr
    have h0 : ω 0 = (i₀, j₀) := by simp [ω]
    have hr_ne : ¬ (r + 2 = 0 ∨ r + 2 = 1 ∨ r + 2 = K + 1) := by omega
    have hr_eq : ω (r + 2) = (i₁, j₀) := ite_eq_right hr_ne
    rw [h0, hr_eq]
    intro heq
    have := congrArg Fin.val heq
    simp [i₀, i₁] at this
  have heq : (ω (K + 1)).1 = (ω 0).1 := by simp [ω]
  exact ⟨ω, fastCollision_sequential_manipulation hn hK ω h01 hne heq⟩

end FastCollisionEstimator

/-! ### Appendix F: Log Score Mutual Information and Entropy -/

section LogScoreAndEntropy

variable {n m : ℕ}

/-- The logarithmic scoring rule (`app-entropy.tex:4`): `logScore p o = Real.log (p o)`. -/
def logScore {m : ℕ} (p : Fin m → ℝ) (o : Fin m) : ℝ :=
  Real.log (p o)

lemma logScore_def {m : ℕ} (p : Fin m → ℝ) (o : Fin m) :
    logScore p o = Real.log (p o) :=
  (rfl)

/-- Shannon entropy of the column player's marginal distribution (`app-entropy.tex:5`):
`H(J) = -∑ j, p(j) ln p(j)`. -/
def shannonColEntropy (F : PMF (Fin n × Fin m)) : ℝ :=
  -∑ j : Fin m, colPriorVec F j * Real.log (colPriorVec F j)

lemma shannonColEntropy_def (F : PMF (Fin n × Fin m)) :
    shannonColEntropy F = -∑ j : Fin m, colPriorVec F j * Real.log (colPriorVec F j) :=
  (rfl)

/-- Joint Shannon entropy (`app-entropy.tex:5`): `H(J, I) = -∑_{i, j} F_{i, j} ln F_{i, j}`. -/
def shannonJointEntropy (F : PMF (Fin n × Fin m)) : ℝ :=
  -∑ i : Fin n, ∑ j : Fin m, jointMatrix F i j * Real.log (jointMatrix F i j)

lemma shannonJointEntropy_def (F : PMF (Fin n × Fin m)) :
    shannonJointEntropy F =
      -∑ i : Fin n, ∑ j : Fin m, jointMatrix F i j * Real.log (jointMatrix F i j) :=
  (rfl)

/-- Conditional Shannon entropy (`app-entropy.tex:6`):
`H(J | I) = -∑_{i, j} F_{i, j} (ln F_{i, j} - ln p(i))`. -/
def shannonCondEntropy (F : PMF (Fin n × Fin m)) : ℝ :=
  -∑ i : Fin n, ∑ j : Fin m,
    jointMatrix F i j * (Real.log (jointMatrix F i j) - Real.log (rowMarginal F i).toReal)

lemma shannonCondEntropy_def (F : PMF (Fin n × Fin m)) :
    shannonCondEntropy F =
      -∑ i : Fin n, ∑ j : Fin m,
        jointMatrix F i j * (Real.log (jointMatrix F i j) - Real.log (rowMarginal F i).toReal) :=
  (rfl)

/-- Classical Shannon mutual information:
`classicalMutualInfo F = shannonColEntropy F - shannonCondEntropy F`. -/
def classicalMutualInfo (F : PMF (Fin n × Fin m)) : ℝ :=
  shannonColEntropy F - shannonCondEntropy F

lemma classicalMutualInfo_def (F : PMF (Fin n × Fin m)) :
    classicalMutualInfo F = shannonColEntropy F - shannonCondEntropy F :=
  (rfl)

/-- `shannonColEntropy F` agrees with `InformationTheory.pmfShannonEntropyReal (colMarginal F)`. -/
theorem shannonColEntropy_eq_pmfShannonEntropyReal (F : PMF (Fin n × Fin m)) :
    shannonColEntropy F = InformationTheory.pmfShannonEntropyReal (colMarginal F) := by
  rw [shannonColEntropy_def, InformationTheory.pmfShannonEntropyReal_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [colPriorVec_apply, Real.negMulLog]
  ring

/-- `shannonJointEntropy F` agrees with `InformationTheory.pmfShannonEntropyReal F`. -/
theorem shannonJointEntropy_eq_pmfShannonEntropyReal (F : PMF (Fin n × Fin m)) :
    shannonJointEntropy F = InformationTheory.pmfShannonEntropyReal F := by
  rw [shannonJointEntropy_def, InformationTheory.pmfShannonEntropyReal_def,
    Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [jointMatrix_apply, Real.negMulLog]
  ring

private lemma jointMatrix_eq_zero_of_colPriorVec_eq_zero {F : PMF (Fin n × Fin m)} {j : Fin m}
    (hj : colPriorVec F j = 0) (i : Fin n) : jointMatrix F i j = 0 := by
  have hle : jointMatrix F i j ≤ colPriorVec F j := by
    rw [colPriorVec_apply, colMarginal_toReal]
    exact Finset.single_le_sum (f := fun i' ↦ jointMatrix F i' j)
      (fun _ _ ↦ jointMatrix_nonneg F _ j) (Finset.mem_univ i)
  rw [hj] at hle
  exact le_antisymm hle (jointMatrix_nonneg F i j)

private lemma rowMarginal_rowGarble_pos {k' n m : ℕ} {S : Matrix (Fin k') (Fin n) ℝ}
    (hS : IsColStochasticRect S) (F : PMF (Fin n × Fin m)) {i' : Fin k'} {i : Fin n}
    (hw : (rowMarginal F i).toReal * S i' i ≠ 0) :
    0 < (rowMarginal (rowGarble S hS F) i').toReal := by
  have hSnonneg := ((isColStochasticRect_iff S).mp hS).1
  have hle : (rowMarginal F i).toReal * S i' i ≤ (rowMarginal (rowGarble S hS F) i').toReal := by
    rw [rowMarginal_toReal (rowGarble S hS F) i']
    have hentry : ∀ i'' j'',
        jointMatrix (rowGarble S hS F) i'' j'' = ∑ k : Fin n, S i'' k * jointMatrix F k j'' :=
      fun i'' j'' ↦ by rw [jointMatrix_rowGarble, Matrix.mul_apply]
    rw [Finset.sum_congr rfl fun j _ ↦ hentry i' j, Finset.sum_comm]
    have hcol_i :
        (∑ i'' : Fin n, ∑ j'' : Fin m, S i' i'' * jointMatrix F i'' j'') =
          ∑ i'' : Fin n, (rowMarginal F i'').toReal * S i' i'' := by
      refine Finset.sum_congr rfl fun i'' _ ↦ ?_
      rw [← Finset.mul_sum, ← rowMarginal_toReal, mul_comm]
    rw [hcol_i]
    exact Finset.single_le_sum
      (fun i'' _ ↦ mul_nonneg ENNReal.toReal_nonneg (hSnonneg i' i''))
      (Finset.mem_univ i)
  exact lt_of_lt_of_le
    (lt_of_le_of_ne (mul_nonneg ENNReal.toReal_nonneg (hSnonneg i' i)) (Ne.symm hw)) hle

private lemma jointMatrix_mul_log_sub_row_eq (F : PMF (Fin n × Fin m)) (i : Fin n) (j : Fin m) :
    jointMatrix F i j * (Real.log (jointMatrix F i j) - Real.log (rowMarginal F i).toReal) =
      jointMatrix F i j * Real.log (rowPosteriorVec F i j) := by
  by_cases hij : jointMatrix F i j = 0
  · simp only [hij, zero_mul]
  · have hpos_ij : 0 < jointMatrix F i j :=
      lt_of_le_of_ne (jointMatrix_nonneg F i j) (Ne.symm hij)
    have hle : jointMatrix F i j ≤ (rowMarginal F i).toReal := by
      rw [rowMarginal_toReal]
      exact Finset.single_le_sum (f :=
        fun j' ↦ jointMatrix F i j') (fun _ _ ↦ jointMatrix_nonneg F i _) (Finset.mem_univ j)
    have hpos_i : 0 < (rowMarginal F i).toReal := lt_of_lt_of_le hpos_ij hle
    have hi_ne : rowMarginal F i ≠ 0 := fun h0 ↦ by simp [h0] at hpos_i
    rw [rowPosteriorVec_apply, condCol_toReal_of_ne_zero hi_ne,
      Real.log_div hij hpos_i.ne']

/-- Value of information with respect to `logScore` equals classical Shannon mutual information. -/
theorem valueOfInfo_logScore_eq_classicalMutualInfo (F : PMF (Fin n × Fin m)) :
    valueOfInfo logScore F = classicalMutualInfo F := by
  rw [valueOfInfo_def, classicalMutualInfo_def, shannonColEntropy_def, shannonCondEntropy_def]
  have hcond :
      (∑ i : Fin n, ∑ j : Fin m, jointMatrix F i j * logScore (rowPosteriorVec F i) j) =
        -(-∑ i : Fin n, ∑ j : Fin m,
          jointMatrix F i j * (Real.log (jointMatrix F i j) -
            Real.log (rowMarginal F i).toReal)) := by
    rw [neg_neg]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [logScore_def, jointMatrix_mul_log_sub_row_eq]
  have hcol :
      (∑ i : Fin n, ∑ j : Fin m, jointMatrix F i j * logScore (colPriorVec F) j) =
        ∑ j : Fin m, colPriorVec F j * Real.log (colPriorVec F j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [← Finset.sum_mul, ← colMarginal_toReal, colPriorVec_apply, logScore_def]
  rw [hcond, hcol]
  ring

private lemma classicalMutualInfo_eq_sum_log_div (F : PMF (Fin n × Fin m)) :
    classicalMutualInfo F =
      ∑ i : Fin n, ∑ j : Fin m,
        jointMatrix F i j *
          Real.log (jointMatrix F i j / ((rowMarginal F i).toReal * colPriorVec F j)) := by
  rw [classicalMutualInfo_def, shannonColEntropy_def, shannonCondEntropy_def]
  have hcol :
      (∑ j : Fin m, colPriorVec F j * Real.log (colPriorVec F j)) =
        ∑ i : Fin n, ∑ j : Fin m, jointMatrix F i j * Real.log (colPriorVec F j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul, ← colMarginal_toReal, colPriorVec_apply]
  rw [hcol, sub_neg_eq_add, neg_add_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : jointMatrix F i j = 0
  · simp only [hij, zero_mul, sub_zero]
  · have hpos_ij : 0 < jointMatrix F i j :=
      lt_of_le_of_ne (jointMatrix_nonneg F i j) (Ne.symm hij)
    have hle_i : jointMatrix F i j ≤ (rowMarginal F i).toReal := by
      rw [rowMarginal_toReal]
      exact Finset.single_le_sum (f :=
        fun j' ↦ jointMatrix F i j') (fun _ _ ↦ jointMatrix_nonneg F i _) (Finset.mem_univ j)
    have hle_j : jointMatrix F i j ≤ colPriorVec F j := by
      rw [colPriorVec_apply, colMarginal_toReal]
      exact Finset.single_le_sum (f :=
        fun i' ↦ jointMatrix F i' j) (fun _ _ ↦ jointMatrix_nonneg F _ j) (Finset.mem_univ i)
    have hpos_i : 0 < (rowMarginal F i).toReal := lt_of_lt_of_le hpos_ij hle_i
    have hpos_j : 0 < colPriorVec F j := lt_of_lt_of_le hpos_ij hle_j
    rw [Real.log_div hij (mul_ne_zero hpos_i.ne' hpos_j.ne'), Real.log_mul hpos_i.ne' hpos_j.ne']
    ring

private lemma classicalMutualInfo_nonneg (F : PMF (Fin n × Fin m)) :
    0 ≤ classicalMutualInfo F := by
  let p : Fin n × Fin m → ℝ := fun x ↦ jointMatrix F x.1 x.2
  let q : Fin n × Fin m → ℝ := fun x ↦ (rowMarginal F x.1).toReal * colPriorVec F x.2
  have heq : classicalMutualInfo F = InformationTheory.discreteKLDiv p q := by
    rw [classicalMutualInfo_eq_sum_log_div, InformationTheory.discreteKLDiv_eq_sum,
      Fintype.sum_prod_type]
  rw [heq]
  refine InformationTheory.discreteKLDiv_nonneg
    (fun x ↦ jointMatrix_nonneg F x.1 x.2)
    (fun x ↦ mul_nonneg ENNReal.toReal_nonneg ((isProbDist_colPriorVec F).nonneg x.2))
    ?_ ?_ ?_
  · rw [Fintype.sum_prod_type]
    exact sum_jointMatrix F
  · rw [Fintype.sum_prod_type]
    simp_rw [q, ← Finset.mul_sum]
    have hcol : (∑ j : Fin m, colPriorVec F j) = 1 := (isProbDist_colPriorVec F).sum_eq_one
    simp_rw [hcol, mul_one, rowMarginal_toReal]
    exact sum_jointMatrix F
  · rintro ⟨i, j⟩ hq0
    dsimp only [p, q] at hq0 ⊢
    rcases mul_eq_zero.mp hq0 with hi0 | hj0
    · have hi' : rowMarginal F i = 0 :=
        (ENNReal.toReal_eq_zero_iff (rowMarginal F i)).mp hi0 |>.resolve_right
          ((rowMarginal F).apply_ne_top i)
      exact jointMatrix_eq_zero_of_rowMarginal_eq_zero hi' j
    · exact jointMatrix_eq_zero_of_colPriorVec_eq_zero hj0 i

/-- Bridge between `classicalMutualInfo F` and `InformationTheory.mutualInfo F.toMeasure` from
`PaperLib.InformationTheory.KullbackLeibler.MutualInformation`. -/
theorem classicalMutualInfo_eq_mutualInfo_toReal (F : PMF (Fin n × Fin m)) :
    classicalMutualInfo F = (InformationTheory.mutualInfo F.toMeasure).toReal := by
  let P : Matrix (Fin n) (Fin m) ℝ := jointMatrix F
  let K : Matrix (Fin n) (Fin m) ℝ :=
    fun i j ↦ (rowMarginal F i).toReal * colPriorVec F j
  have hfst : F.toMeasure.fst = (rowMarginal F).toMeasure := by
    rw [Measure.fst, rowMarginal_def, PMF.toMeasure_map Prod.fst F measurable_fst]
  have hsnd : F.toMeasure.snd = (colMarginal F).toMeasure := by
    rw [Measure.snd, colMarginal_def, PMF.toMeasure_map Prod.snd F measurable_snd]
  have hπ : ∀ i j, F.toMeasure.real {(i, j)} = P i j := by
    intro i j
    dsimp only [P]
    rw [Measure.real, PMF.toMeasure_apply_singleton F (i, j) (measurableSet_singleton (i, j)),
      jointMatrix_apply]
  have hR : ∀ i j, (F.toMeasure.fst.prod F.toMeasure.snd).real {(i, j)} = K i j := by
    intro i j
    dsimp only [K]
    rw [hfst, hsnd, Measure.real, ← Set.singleton_prod_singleton, Measure.prod_prod,
      PMF.toMeasure_apply_singleton (rowMarginal F) i (measurableSet_singleton i),
      PMF.toMeasure_apply_singleton (colMarginal F) j (measurableSet_singleton j),
      ENNReal.toReal_mul, colPriorVec_apply]
  have hPK : ∀ i j, K i j = 0 → P i j = 0 := by
    intro i j hK0
    dsimp only [P, K] at hK0 ⊢
    rcases mul_eq_zero.mp hK0 with hi0 | hj0
    · have hi' : rowMarginal F i = 0 :=
        (ENNReal.toReal_eq_zero_iff (rowMarginal F i)).mp hi0 |>.resolve_right
          ((rowMarginal F).apply_ne_top i)
      exact jointMatrix_eq_zero_of_rowMarginal_eq_zero hi' j
    · exact jointMatrix_eq_zero_of_colPriorVec_eq_zero hj0 i
  have hkl := Measure.klDiv_eq_ofReal_relEntropy_add_mass_correction_of_real_singleton
    F.toMeasure (F.toMeasure.fst.prod F.toMeasure.snd) P K hπ hR hPK
  rw [InformationTheory.mutualInfo_def, hkl, probReal_univ, probReal_univ, add_sub_cancel_right]
  have hrel : Matrix.relEntropy P K = classicalMutualInfo F := by
    rw [Matrix.relEntropy_def, classicalMutualInfo_eq_sum_log_div]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [P, K]
    by_cases hij : jointMatrix F i j = 0
    · simp only [hij, zero_mul, sub_zero]
    · have hpos_ij : 0 < jointMatrix F i j :=
        lt_of_le_of_ne (jointMatrix_nonneg F i j) (Ne.symm hij)
      have hle_i : jointMatrix F i j ≤ (rowMarginal F i).toReal := by
        rw [rowMarginal_toReal]
        exact Finset.single_le_sum (f :=
          fun j' ↦ jointMatrix F i j') (fun _ _ ↦ jointMatrix_nonneg F i _) (Finset.mem_univ j)
      have hle_j : jointMatrix F i j ≤ colPriorVec F j := by
        rw [colPriorVec_apply, colMarginal_toReal]
        exact Finset.single_le_sum (f :=
          fun i' ↦ jointMatrix F i' j) (fun _ _ ↦ jointMatrix_nonneg F _ j) (Finset.mem_univ i)
      have hpos_i : 0 < (rowMarginal F i).toReal := lt_of_lt_of_le hpos_ij hle_i
      have hpos_j : 0 < colPriorVec F j := lt_of_lt_of_le hpos_ij hle_j
      rw [Real.log_div hij (mul_ne_zero hpos_i.ne' hpos_j.ne')]
      ring
  rw [hrel, ENNReal.toReal_ofReal (classicalMutualInfo_nonneg F)]

/-- Symmetry of classical Shannon mutual information under distribution transpose
(`app-entropy.tex:46`). -/
theorem classicalMutualInfo_transposePMF (F : PMF (Fin n × Fin m)) :
    classicalMutualInfo (transposePMF F) = classicalMutualInfo F := by
  have hpmf : transposePMF F = F.map Prod.swap := by
    classical
    ext ⟨j, i⟩
    rw [transposePMF_apply, PMF.map_apply, tsum_eq_single (i, j)]
    · simp
    · rintro ⟨a, b⟩ hab
      split_ifs with h
      · exact absurd (Prod.ext (Prod.mk.inj h).2.symm (Prod.mk.inj h).1.symm) hab
      · rfl
  have hmap : (transposePMF F).toMeasure = F.toMeasure.map Prod.swap := by
    rw [hpmf, PMF.toMeasure_map Prod.swap F measurable_swap]
  rw [classicalMutualInfo_eq_mutualInfo_toReal, classicalMutualInfo_eq_mutualInfo_toReal,
    hmap, InformationTheory.mutualInfo_swap]

/-- Row data processing inequality for `valueOfInfo logScore` under rectangular column-stochastic
row garblings (`app-entropy.tex:46`). -/
theorem valueOfInfo_logScore_rowGarble_le {k' n m : ℕ} (S : Matrix (Fin k') (Fin n) ℝ)
    (hS : IsColStochasticRect S) (F : PMF (Fin n × Fin m)) :
    valueOfInfo logScore (rowGarble S hS F) ≤ valueOfInfo logScore F := by
  rw [valueOfInfo_logScore_eq_classicalMutualInfo, valueOfInfo_logScore_eq_classicalMutualInfo]
  let F' := rowGarble S hS F
  rcases (isColStochasticRect_iff S).mp hS with ⟨hSnonneg, hSsum⟩
  have hcol_eq : shannonColEntropy F' = shannonColEntropy F := by
    simp only [shannonColEntropy_def, F', garbling_prior]
  have hdiff :
      classicalMutualInfo F - classicalMutualInfo F' =
        ∑ i' : Fin k', ∑ i : Fin n,
          ((rowMarginal F i).toReal * S i' i) *
            InformationTheory.discreteKLDiv (rowPosteriorVec F i) (rowPosteriorVec F' i') := by
    rw [classicalMutualInfo_def, classicalMutualInfo_def, hcol_eq]
    have hsub :
        (shannonColEntropy F - shannonCondEntropy F) -
          (shannonColEntropy F - shannonCondEntropy F') =
          shannonCondEntropy F' - shannonCondEntropy F := by ring
    rw [hsub, shannonCondEntropy_def, shannonCondEntropy_def]
    have hcond_F :
        (-∑ i : Fin n, ∑ j : Fin m,
          jointMatrix F i j * (Real.log (jointMatrix F i j) - Real.log (rowMarginal F i).toReal)) =
          -∑ i' : Fin k', ∑ i : Fin n,
            ((rowMarginal F i).toReal * S i' i) *
              ∑ j : Fin m, rowPosteriorVec F i j * Real.log (rowPosteriorVec F i j) := by
      have hpos_sum :
          (∑ i' : Fin k', ∑ i : Fin n,
            ((rowMarginal F i).toReal * S i' i) *
              ∑ j : Fin m, rowPosteriorVec F i j * Real.log (rowPosteriorVec F i j)) =
            ∑ i : Fin n, ∑ j : Fin m,
              jointMatrix F i j *
                (Real.log (jointMatrix F i j) - Real.log (rowMarginal F i).toReal) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi' :
            (∑ i' : Fin k', ((rowMarginal F i).toReal * S i' i) *
              ∑ j : Fin m, rowPosteriorVec F i j * Real.log (rowPosteriorVec F i j)) =
              (rowMarginal F i).toReal *
                ∑ j : Fin m, rowPosteriorVec F i j * Real.log (rowPosteriorVec F i j) := by
          rw [← Finset.sum_mul, ← Finset.mul_sum, hSsum i, mul_one]
        rw [hi', Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [jointMatrix_mul_log_sub_row_eq, ← mul_assoc, rowMarginal_mul_rowPosteriorVec]
      rw [hpos_sum]
    have hcond_F' :
        (-∑ i' : Fin k', ∑ j : Fin m,
          jointMatrix F' i' j *
            (Real.log (jointMatrix F' i' j) - Real.log (rowMarginal F' i').toReal)) =
          -∑ i' : Fin k', ∑ i : Fin n,
            ((rowMarginal F i).toReal * S i' i) *
              ∑ j : Fin m, rowPosteriorVec F i j * Real.log (rowPosteriorVec F' i' j) := by
      congr 1
      refine Finset.sum_congr rfl fun i' _ ↦ ?_
      have hterm :
          (∑ j : Fin m, jointMatrix F' i' j *
            (Real.log (jointMatrix F' i' j) - Real.log (rowMarginal F' i').toReal)) =
            ∑ j : Fin m, (∑ i : Fin n, (rowMarginal F i).toReal * S i' i * rowPosteriorVec F i j) *
              Real.log (rowPosteriorVec F' i' j) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [jointMatrix_mul_log_sub_row_eq]
        congr 1
        dsimp only [F']
        rw [jointMatrix_rowGarble, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← rowMarginal_mul_rowPosteriorVec F i j]
        ring
      rw [hterm]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hcond_F', hcond_F]
    have hneg : ∀ a b : ℝ, -a - -b = b - a := fun _ _ ↦ by ring
    rw [hneg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_sub, InformationTheory.discreteKLDiv_eq_sum, ← Finset.sum_sub_distrib]
    by_cases hw : (rowMarginal F i).toReal * S i' i = 0
    · simp only [hw, zero_mul]
    · congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hp : rowPosteriorVec F i j = 0
      · simp only [hp, zero_mul, sub_zero]
      · by_cases hq : rowPosteriorVec F' i' j = 0
        · have hi'_pos : 0 < (rowMarginal F' i').toReal := rowMarginal_rowGarble_pos hS F hw
          have hpost := garbling_posterior hS hi'_pos.ne' j
          change rowPosteriorVec F' i' j = _ at hpost
          rw [hq] at hpost
          have hsum0 :
              ∑ k : Fin n,
                ((rowMarginal F k).toReal * S i' k / (rowMarginal F' i').toReal) *
                  rowPosteriorVec F k j = 0 := hpost.symm
          have hterm_nn : ∀ k ∈ (Finset.univ : Finset (Fin n)),
              0 ≤ ((rowMarginal F k).toReal * S i' k / (rowMarginal F' i').toReal) *
                rowPosteriorVec F k j := fun k _ ↦
            mul_nonneg (div_nonneg (mul_nonneg ENNReal.toReal_nonneg (hSnonneg i' k)) hi'_pos.le)
              ((isProbDist_rowPosteriorVec F k).nonneg j)
          have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum0 i (Finset.mem_univ i)
          rcases mul_eq_zero.mp hterm0 with hdiv | hp0
          · exfalso
            exact hw ((div_eq_zero_iff.mp hdiv).resolve_right hi'_pos.ne')
          · exact absurd hp0 hp
        · rw [Real.log_div hp hq]
          ring
  have hnn : 0 ≤ classicalMutualInfo F - classicalMutualInfo F' := by
    rw [hdiff]
    refine Finset.sum_nonneg fun i' _ ↦ Finset.sum_nonneg fun i _ ↦ ?_
    by_cases hw : (rowMarginal F i).toReal * S i' i = 0
    · simp only [hw, zero_mul, le_rfl]
    · refine mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (hSnonneg i' i)) ?_
      refine InformationTheory.discreteKLDiv_nonneg
        (isProbDist_rowPosteriorVec F i).nonneg
        (isProbDist_rowPosteriorVec F' i').nonneg
        (isProbDist_rowPosteriorVec F i).sum_eq_one
        (isProbDist_rowPosteriorVec F' i').sum_eq_one ?_
      intro j hq
      by_contra hp
      have hi'_pos : 0 < (rowMarginal F' i').toReal := rowMarginal_rowGarble_pos hS F hw
      have hpost := garbling_posterior hS hi'_pos.ne' j
      change rowPosteriorVec F' i' j = _ at hpost
      rw [hq] at hpost
      have hsum0 :
          ∑ k : Fin n,
            ((rowMarginal F k).toReal * S i' k / (rowMarginal F' i').toReal) *
              rowPosteriorVec F k j = 0 := hpost.symm
      have hterm_nn : ∀ k ∈ (Finset.univ : Finset (Fin n)),
          0 ≤ ((rowMarginal F k).toReal * S i' k / (rowMarginal F' i').toReal) *
            rowPosteriorVec F k j := fun k _ ↦
        mul_nonneg (div_nonneg (mul_nonneg ENNReal.toReal_nonneg (hSnonneg i' k)) hi'_pos.le)
          ((isProbDist_rowPosteriorVec F k).nonneg j)
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum0 i (Finset.mem_univ i)
      rcases mul_eq_zero.mp hterm0 with hdiv | hp0
      · exact hw ((div_eq_zero_iff.mp hdiv).resolve_right hi'_pos.ne')
      · exact hp hp0
  exact sub_nonneg.mp hnn

/-- Classical Shannon mutual information satisfies both row and column data processing
inequalities and vanishes on independent play (`app-entropy.tex:46`). -/
theorem isMutualInformation_classicalMutualInfo (n m : ℕ) :
    IsMutualInformation (classicalMutualInfo (n := n) (m := m)) := by
  have hrow : IsRowMutualInformation (classicalMutualInfo (n := n) (m := m)) := by
    rw [isRowMutualInformation_iff]
    refine ⟨fun F S hS ↦ ?_, fun F hF ↦ ?_⟩
    · rw [← valueOfInfo_logScore_eq_classicalMutualInfo,
        ← valueOfInfo_logScore_eq_classicalMutualInfo]
      exact valueOfInfo_logScore_rowGarble_le S hS F
    · rw [← valueOfInfo_logScore_eq_classicalMutualInfo]
      exact valueOfInfo_eq_zero_of_isIndependentPlay logScore hF
  have hcol : IsColMutualInformation (classicalMutualInfo (n := n) (m := m)) := by
    rw [← isRowMutualInformation_transpose_iff]
    have htr :
        (fun F : PMF (Fin m × Fin n) ↦ classicalMutualInfo (transposePMF F)) =
          classicalMutualInfo (n := m) (m := n) := by
      ext F
      exact classicalMutualInfo_transposePMF F
    rw [htr, isRowMutualInformation_iff]
    refine ⟨fun F S hS ↦ ?_, fun F hF ↦ ?_⟩
    · rw [← valueOfInfo_logScore_eq_classicalMutualInfo,
        ← valueOfInfo_logScore_eq_classicalMutualInfo]
      exact valueOfInfo_logScore_rowGarble_le S hS F
    · rw [← valueOfInfo_logScore_eq_classicalMutualInfo]
      exact valueOfInfo_eq_zero_of_isIndependentPlay logScore hF
  rw [isMutualInformation_iff]
  rw [isRowMutualInformation_iff] at hrow
  rw [isColMutualInformation_iff] at hcol
  exact ⟨hrow.1, hcol.1, hrow.2⟩

end LogScoreAndEntropy

end

end Papers.arxiv_2608_16838
