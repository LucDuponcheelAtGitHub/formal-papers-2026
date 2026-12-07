module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erwin Glazenburg, Frank Staals, "On
   strictly output sensitive color frequency reporting", arXiv:2603.11898,
   https://arxiv.org/abs/2603.11898, DOI: https://doi.org/10.46298/dmtcs.17715. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_11898.ChazelleShells
public import Mathlib.MeasureTheory.Measure.Prod

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chazelle's Uncolored Arithmetic Lower Bound (`lem:chazellesLemma`)

Proves Chazelle's (1990) Theorem 2.1 (`lem:chazellesLemma`, `main.tex:630-639`) unconditionally
under standard Lean axioms from the multi-scale shell concentration and overlap estimates in
`ChazelleShells`.

## Main results

* `chazelle_core_bad_sets_bound`, `lemma_chazellesLemma_universal`, `lemma_chazellesLemma`.
-/

public section

namespace Papers.arxiv_2603_11898

open MeasureTheory
open scoped ENNReal

/-! ### Core bad-set decomposition and Chazelle's uncolored lower bound (`lem:chazellesLemma`) -/

private theorem one_sub_pow_le_inv_mul {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (n : ℕ) (hn : 1 ≤ n) :
    (1 - x) ^ n ≤ 1 / ((n : ℝ) * x) := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h2 : (1 - x) ^ n ≤ Real.exp (-((n : ℝ) * x)) := by
    calc (1 - x) ^ n ≤ (Real.exp (-x)) ^ n := pow_le_pow_left₀ (by linarith) h1 n
      _ = Real.exp ((n : ℝ) * (-x)) := (Real.exp_nat_mul (-x) n).symm
      _ = Real.exp (-((n : ℝ) * x)) := by ring_nf
  have h3 : (n : ℝ) * x ≤ Real.exp ((n : ℝ) * x) := by
    linarith [Real.add_one_le_exp ((n : ℝ) * x)]
  have hnx_pos : 0 < (n : ℝ) * x := by
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have h4 : Real.exp (-((n : ℝ) * x)) ≤ 1 / ((n : ℝ) * x) := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ hnx_pos h3
  linarith

private theorem hit_prob_ge_one_fifth {v : ℝ} {n : ℕ} (hv_lo : 1 / (4 * (n : ℝ)) ≤ v)
    (hv_hi : v ≤ 1) (hn : 1 ≤ n) :
    (1 / 5 : ℝ) ≤ 1 - (1 - v) ^ n := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnv : (1 / 4 : ℝ) ≤ (n : ℝ) * v := by
    have := mul_le_mul_of_nonneg_left hv_lo (le_of_lt hn_pos)
    have hEq : (n : ℝ) * (1 / (4 * (n : ℝ))) = 1 / 4 := by field_simp
    linarith
  have h1 : 1 - v ≤ Real.exp (-v) := by linarith [Real.add_one_le_exp (-v)]
  have h2 : (1 - v) ^ n ≤ Real.exp (-((n : ℝ) * v)) := by
    calc (1 - v) ^ n ≤ (Real.exp (-v)) ^ n := pow_le_pow_left₀ (by linarith) h1 n
      _ = Real.exp ((n : ℝ) * (-v)) := (Real.exp_nat_mul (-v) n).symm
      _ = Real.exp (-((n : ℝ) * v)) := by ring_nf
  have h3 : Real.exp (-((n : ℝ) * v)) ≤ Real.exp (-(1 / 4 : ℝ)) :=
    Real.exp_le_exp.mpr (by linarith)
  have h4 : Real.exp (-(1 / 4 : ℝ)) ≤ 4 / 5 := by
    rw [Real.exp_neg]
    have h54 : (5 / 4 : ℝ) ≤ Real.exp (1 / 4 : ℝ) := by
      linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 5 / 4) h54
    linarith
  linarith

/-- Joint measurability of `(P, q) ↦ (hitCount B V₀ P q : ℝ)`. -/
private lemma measurable_hitCount_joint {k M n : ℕ} (B V₀ : ℝ) :
    Measurable (fun pq : (Fin n → (Fin (k + 2) → ℝ)) × (Fin (k + 2) → ℝ) ↦
      (hitCount (M := M) B V₀ pq.1 pq.2 : ℝ)) := by
  classical
  have heq : (fun pq : (Fin n → (Fin (k + 2) → ℝ)) × (Fin (k + 2) → ℝ) ↦
      (hitCount (M := M) B V₀ pq.1 pq.2 : ℝ)) =
      fun pq ↦ ∑ j : Fin (k + 1) → Fin M,
        {pq' : (Fin n → (Fin (k + 2) → ℝ)) × (Fin (k + 2) → ℝ) |
          ∃ i : Fin n, pq'.1 i ∈ chazelleShell B V₀ pq'.2 j}.indicator
            (fun _ ↦ (1 : ℝ)) pq := by
    ext ⟨P, q⟩
    rw [hitCount_eq_card]
    simp [Set.indicator, Finset.sum_boole]
  rw [heq]
  refine Finset.measurable_sum _ fun j _ ↦ measurable_const.indicator ?_
  have hunion : {pq' : (Fin n → (Fin (k + 2) → ℝ)) × (Fin (k + 2) → ℝ) |
      ∃ i : Fin n, pq'.1 i ∈ chazelleShell B V₀ pq'.2 j} =
      ⋃ i : Fin n, ⋂ r' : Fin (k + 2),
        {pq' | Fin.lastCases
          (pq'.2 (Fin.last (k + 1)) - V₀ * B ^ shellExpSum j < pq'.1 i (Fin.last (k + 1)) ∧
            pq'.1 i (Fin.last (k + 1)) ≤ pq'.2 (Fin.last (k + 1)))
          (fun r₀ ↦ pq'.2 r₀.castSucc - B⁻¹ ^ shellExp j r₀ < pq'.1 i r₀.castSucc ∧
            pq'.1 i r₀.castSucc ≤ pq'.2 r₀.castSucc - B⁻¹ ^ (shellExp j r₀ + 1))
          r'} := by
    ext ⟨P, q⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, chazelleShell_eq_pi,
      Set.mem_univ_pi]
    apply exists_congr; intro i; apply forall_congr'; intro r'
    refine Fin.lastCases ?_ ?_ r' <;> simp [Set.mem_Ioc]
  rw [hunion]
  refine MeasurableSet.iUnion fun i ↦ MeasurableSet.iInter fun r' ↦ ?_
  refine Fin.lastCases ?_ ?_ r'
  · simp only [Fin.lastCases_last]
    exact (measurableSet_lt
      (((measurable_pi_apply _).comp measurable_snd).sub measurable_const)
      ((measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_fst))).inter
      (measurableSet_le
        ((measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_fst))
        ((measurable_pi_apply _).comp measurable_snd))
  · intro r₀
    simp only [Fin.lastCases_castSucc]
    exact (measurableSet_lt
      (((measurable_pi_apply _).comp measurable_snd).sub measurable_const)
      ((measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_fst))).inter
      (measurableSet_le
        ((measurable_pi_apply _).comp ((measurable_pi_apply i).comp measurable_fst))
        (((measurable_pi_apply _).comp measurable_snd).sub measurable_const))

/-- Measurability of `q ↦ (overlapCount B V₀ P Γ q : ℝ≥0∞)`. -/
private lemma measurable_overlapCount_ennreal {k M n : ℕ} {S : Type*} [AddCommSemigroup S]
    (B V₀ : ℝ) (P : Fin n → (Fin (k + 2) → ℝ)) (Γ : StorageScheme P S) :
    Measurable (fun q : Fin (k + 2) → ℝ ↦ (overlapCount (M := M) B V₀ P Γ q : ℝ≥0∞)) := by
  classical
  have heq : (fun q : Fin (k + 2) → ℝ ↦ (overlapCount (M := M) B V₀ P Γ q : ℝ≥0∞)) =
      fun q ↦ ∑ G ∈ Γ.generators,
        (((Finset.univ.filter fun j : Fin (k + 1) → Fin M ↦
          G ⊆ domSet P q ∧ ∃ i ∈ G, P i ∈ chazelleShell B V₀ q j).card - 1 : ℕ) : ℝ≥0∞) := by
    ext q
    rw [overlapCount_eq_sum, Nat.cast_sum]
  rw [heq]
  refine Finset.measurable_sum _ fun G _ ↦ ?_
  have hcard_meas : Measurable (fun q : Fin (k + 2) → ℝ ↦
      (Finset.univ.filter fun j : Fin (k + 1) → Fin M ↦
        G ⊆ domSet P q ∧ ∃ i ∈ G, P i ∈ chazelleShell B V₀ q j).card) := by
    have hsum_eq : (fun q : Fin (k + 2) → ℝ ↦
        (Finset.univ.filter fun j : Fin (k + 1) → Fin M ↦
          G ⊆ domSet P q ∧ ∃ i ∈ G, P i ∈ chazelleShell B V₀ q j).card) =
        fun q ↦ ∑ j : Fin (k + 1) → Fin M,
          {q' : Fin (k + 2) → ℝ |
            G ⊆ domSet P q' ∧ ∃ i ∈ G, P i ∈ chazelleShell B V₀ q' j}.indicator
              (fun _ ↦ (1 : ℕ)) q := by
      ext q; simp [Set.indicator, Finset.sum_boole]
    rw [hsum_eq]
    refine Finset.measurable_sum _ fun j _ ↦ measurable_const.indicator ?_
    have hGsub_m : MeasurableSet {q' : Fin (k + 2) → ℝ | G ⊆ domSet P q'} := by
      have h1 : {q' : Fin (k + 2) → ℝ | G ⊆ domSet P q'} =
          ⋂ i ∈ G, ⋂ r' : Fin (k + 2), {q' | P i r' ≤ q' r'} := by
        ext q'; simp [Finset.subset_iff, mem_domSet]
      rw [h1]
      exact MeasurableSet.biInter G.countable_toSet fun i _ ↦
        MeasurableSet.iInter fun r' ↦
          measurableSet_le measurable_const (measurable_pi_apply r')
    have hhit_m : MeasurableSet {q' : Fin (k + 2) → ℝ |
        ∃ i ∈ G, P i ∈ chazelleShell B V₀ q' j} := by
      have h1 : {q' : Fin (k + 2) → ℝ | ∃ i ∈ G, P i ∈ chazelleShell B V₀ q' j} =
          ⋃ i ∈ G, ⋂ r' : Fin (k + 2),
            {q' | Fin.lastCases
              (q' (Fin.last (k + 1)) - V₀ * B ^ shellExpSum j < P i (Fin.last (k + 1)) ∧
                P i (Fin.last (k + 1)) ≤ q' (Fin.last (k + 1)))
              (fun r₀ ↦ q' r₀.castSucc - B⁻¹ ^ shellExp j r₀ < P i r₀.castSucc ∧
                P i r₀.castSucc ≤ q' r₀.castSucc - B⁻¹ ^ (shellExp j r₀ + 1))
              r'} := by
        ext q'; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, chazelleShell_eq_pi,
          Set.mem_univ_pi]
        apply exists_congr; intro i; rw [exists_prop]; apply and_congr_right; intro _
        apply forall_congr'; intro r'; refine Fin.lastCases ?_ ?_ r' <;> simp [Set.mem_Ioc]
      rw [h1]
      refine MeasurableSet.biUnion G.countable_toSet fun i _ ↦
        MeasurableSet.iInter fun r' ↦ ?_
      refine Fin.lastCases ?_ ?_ r'
      · simp only [Fin.lastCases_last]
        exact (measurableSet_lt
          ((measurable_pi_apply _).sub measurable_const) measurable_const).inter
          (measurableSet_le measurable_const (measurable_pi_apply _))
      · intro r₀
        simp only [Fin.lastCases_castSucc]
        exact (measurableSet_lt
          ((measurable_pi_apply _).sub measurable_const) measurable_const).inter
          (measurableSet_le measurable_const
            ((measurable_pi_apply _).sub measurable_const))
    exact hGsub_m.inter hhit_m
  exact (measurable_from_top (f := fun c : ℕ ↦ ((c - 1 : ℕ) : ℝ≥0∞))).comp hcard_meas

/-- Cancellation of a positive finite `ENNReal` left factor in an inequality. -/
private lemma ennreal_le_of_mul_le_mul_left {a b c : ℝ≥0∞}
    (ha0 : a ≠ 0) (hatop : a ≠ ⊤) (h : a * b ≤ a * c) : b ≤ c := by
  have hmul := mul_le_mul_of_nonneg_left h (zero_le : 0 ≤ a⁻¹)
  rw [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel ha0 hatop, one_mul, one_mul] at hmul
  exact hmul

/-- Standalone multi-scale shell bad-set lemma with flat hypotheses (avoiding nested `let`
unfolding inside `chazelle_core_bad_sets_bound`). -/
private lemma chazelle_shell_bad_sets {k M n m : ℕ} {δ η B V₀ : ℝ}
    (hδ0 : 0 < δ) (hM_pos : 1 ≤ M) (hn_pos : 1 ≤ n)
    (hB_ge16 : 16 ≤ B) (hV₀_pos : 0 < V₀) (hV₀_le_half : V₀ ≤ 1 / 2)
    (hBinv_le_η : B⁻¹ ≤ η) (hVη : V₀ * B ^ ((k + 1) * M) ≤ η)
    (hphit_ge : (1 / 5 : ℝ) ≤ 1 - (1 - V₀ * (1 - B⁻¹) ^ (k + 1)) ^ n)
    (hM_ge_bound : 40 / δ ≤ (M : ℝ))
    (hov_rhs : (m : ℝ) * V₀ * (M : ℝ) ^ (k + 1) *
      (4 * ((k + 1 : ℕ) : ℝ) * (5 : ℝ) ^ k / Real.sqrt B) ≤
      δ * ((1 / 20) * (M : ℝ) ^ (k + 1))) :
    ∃ hitBad : Set ((Fin n → (Fin (k + 2) → ℝ)) × (Fin (k + 2) → ℝ)),
      MeasurableSet hitBad ∧
      (randPointsMeasure (k + 2) n).prod (unitCubeMeasure (k + 2)) hitBad ≤ ENNReal.ofReal δ ∧
      ∀ {S : Type*} [AddCommSemigroup S], IsFaithfulSemigroup S →
        ∀ (P : Fin n → (Fin (k + 2) → ℝ)) (Γ : StorageScheme P S),
          Γ.generators.card ≤ m →
          ∃ ovBad : Set (Fin (k + 2) → ℝ),
            MeasurableSet ovBad ∧
            unitCubeMeasure (k + 2) ovBad ≤ ENNReal.ofReal δ ∧
            ∀ q : Fin (k + 2) → ℝ,
              (∀ ax, η ≤ q ax ∧ q ax ≤ 1) →
              (P, q) ∉ hitBad → q ∉ ovBad →
              (1 / 20) * (M : ℝ) ^ (k + 1) ≤ (queryCost P Γ q : ℝ) := by
  have hB_gt1 : 1 < B := by linarith
  let p_hit : ℝ := 1 - (1 - V₀ * (1 - B⁻¹) ^ (k + 1)) ^ n
  let hitBad : Set ((Fin n → (Fin (k + 2) → ℝ)) × (Fin (k + 2) → ℝ)) :=
    {pq | (∀ ax, η ≤ pq.2 ax ∧ pq.2 ax ≤ 1) ∧
      (hitCount (M := M) B V₀ pq.1 pq.2 : ℝ) < (1 / 2) * (M : ℝ) ^ (k + 1) * p_hit}
  have hhitBad_m : MeasurableSet hitBad := by
    have h1 : MeasurableSet {pq : (Fin n → (Fin (k + 2) → ℝ)) × (Fin (k + 2) → ℝ) |
        ∀ ax, η ≤ pq.2 ax ∧ pq.2 ax ≤ 1} := by
      have heq : {pq : (Fin n → (Fin (k + 2) → ℝ)) × (Fin (k + 2) → ℝ) |
          ∀ ax, η ≤ pq.2 ax ∧ pq.2 ax ≤ 1} =
          ⋂ ax : Fin (k + 2), {pq | η ≤ pq.2 ax} ∩ {pq | pq.2 ax ≤ 1} := by
        ext pq; simp
      rw [heq]
      exact MeasurableSet.iInter fun ax ↦
        (measurableSet_le measurable_const
          ((measurable_pi_apply ax).comp measurable_snd)).inter
          (measurableSet_le ((measurable_pi_apply ax).comp measurable_snd) measurable_const)
    exact h1.inter (measurableSet_lt (measurable_hitCount_joint (M := M) B V₀) measurable_const)
  have hhitBad_meas : (randPointsMeasure (k + 2) n).prod (unitCubeMeasure (k + 2)) hitBad ≤
      ENNReal.ofReal δ := by
    rw [Measure.prod_apply_symm hhitBad_m]
    calc ∫⁻ q, randPointsMeasure (k + 2) n ((fun P ↦ (P, q)) ⁻¹' hitBad)
          ∂(unitCubeMeasure (k + 2))
        ≤ ∫⁻ _q, ENNReal.ofReal δ ∂(unitCubeMeasure (k + 2)) := by
          apply lintegral_mono; intro q; dsimp only
          by_cases hq : ∀ ax, η ≤ q ax ∧ q ax ≤ 1
          · have hpre : (fun P ↦ (P, q)) ⁻¹' hitBad =
                {P | (hitCount (M := M) B V₀ P q : ℝ) <
                  (1 / 2) * (M : ℝ) ^ (k + 1) * p_hit} := by
              ext P; simp [hitBad, hq]
            rw [hpre]
            refine le_trans (measure_hitCount_low_le hM_pos hn_pos hB_gt1 hV₀_pos
              hV₀_le_half hBinv_le_η hVη (fun ax ↦ (hq ax).1) (fun ax ↦ (hq ax).2)) ?_
            apply ENNReal.ofReal_le_ofReal
            have hM_le_pow : (M : ℝ) ≤ (M : ℝ) ^ (k + 1) := by
              have h1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
              simpa using pow_le_pow_right₀ h1 (Nat.succ_pos k)
            have hph : (1 / 5 : ℝ) ≤ p_hit := hphit_ge
            have h40_nn : 0 ≤ 40 / δ := by positivity
            have hMpow_ge : 40 / δ ≤ (M : ℝ) ^ (k + 1) := le_trans hM_ge_bound hM_le_pow
            have hprod_ge : 8 / δ ≤ (M : ℝ) ^ (k + 1) * p_hit := by
              have hmul := mul_le_mul hMpow_ge hph (by norm_num) (le_trans h40_nn hMpow_ge)
              have h40 : 40 / δ * (1 / 5) = 8 / δ := by ring
              linarith only [hmul, h40]
            have hM_posR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
            have hphit_pos : 0 < p_hit := lt_of_lt_of_le (by norm_num) hphit_ge
            rw [div_le_iff₀ (by positivity)]
            have := mul_le_mul_of_nonneg_left hprod_ge (le_of_lt hδ0)
            have hEq : δ * (8 / δ) = 8 := by field_simp
            linarith
          · have hemp : (fun P ↦ (P, q)) ⁻¹' hitBad = ∅ := by
              ext P; simp only [Set.mem_preimage, hitBad, Set.mem_ofPred_eq,
                Set.mem_empty_iff_false, iff_false]; intro h; exact hq h.1
            rw [hemp, measure_empty]; exact zero_le
      _ = ENNReal.ofReal δ := by simp
  refine ⟨hitBad, hhitBad_m, hhitBad_meas, ?_⟩
  intro S _ hfaith P Γ hm
  let ovThr : ℝ := (1 / 20) * (M : ℝ) ^ (k + 1)
  have hM_posR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hovThr_pos : 0 < ovThr := by dsimp only [ovThr]; positivity
  let ovBad : Set (Fin (k + 2) → ℝ) :=
    {q | ENNReal.ofReal ovThr ≤ (overlapCount (M := M) B V₀ P Γ q : ℝ≥0∞)}
  have hov_meas_fn : Measurable (fun q : Fin (k + 2) → ℝ ↦
      (overlapCount (M := M) B V₀ P Γ q : ℝ≥0∞)) :=
    measurable_overlapCount_ennreal (M := M) B V₀ P Γ
  have hovBad_m : MeasurableSet ovBad := measurableSet_le measurable_const hov_meas_fn
  have hovBad_meas : unitCubeMeasure (k + 2) ovBad ≤ ENNReal.ofReal δ := by
    have hmark :=
      mul_meas_ge_le_lintegral (μ := unitCubeMeasure (k + 2)) hov_meas_fn (ENNReal.ofReal ovThr)
    have hlint := lintegral_overlapCount_le (M := M) hB_ge16 hV₀_pos P Γ hm
    have hprod_le : ENNReal.ofReal ovThr * unitCubeMeasure (k + 2) ovBad ≤
        ENNReal.ofReal ovThr * ENNReal.ofReal δ := by
      rw [← ENNReal.ofReal_mul (le_of_lt hovThr_pos), mul_comm ovThr δ]
      exact le_trans hmark (le_trans hlint (ENNReal.ofReal_le_ofReal hov_rhs))
    have hne0 : ENNReal.ofReal ovThr ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith
    exact ennreal_le_of_mul_le_mul_left hne0 ENNReal.ofReal_ne_top hprod_le
  refine ⟨ovBad, hovBad_m, hovBad_meas, ?_⟩
  intro q hq hnotHit hnotOv
  have hhit_ge : (1 / 2) * (M : ℝ) ^ (k + 1) * p_hit ≤ (hitCount (M := M) B V₀ P q : ℝ) := by
    by_contra hlt; push Not at hlt; exact hnotHit ⟨hq, hlt⟩
  have hov_lt : (overlapCount (M := M) B V₀ P Γ q : ℝ) < ovThr := by
    by_contra hge; push Not at hge
    apply hnotOv
    change ENNReal.ofReal ovThr ≤ (overlapCount (M := M) B V₀ P Γ q : ℝ≥0∞)
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hge
  have hdet : (hitCount (M := M) B V₀ P q : ℝ) ≤
      (queryCost P Γ q : ℝ) + (overlapCount (M := M) B V₀ P Γ q : ℝ) := by
    exact_mod_cast
      hitCount_le_queryCost_add_overlapCount (M := M) hfaith (le_of_lt hB_gt1) P Γ q
  have h1 : (1 / 10) * (M : ℝ) ^ (k + 1) ≤ (1 / 2) * (M : ℝ) ^ (k + 1) * p_hit := by
    have : (0 : ℝ) ≤ (M : ℝ) ^ (k + 1) := by positivity
    nlinarith
  dsimp only [ovThr] at hov_lt
  linarith

/-- Algebraic helper bounding the expected overlap term by `δ * ((1 / 20) * M^{k + 1})`. -/
private lemma chazelle_hov_rhs_le {k M n m : ℕ} {δ C_B B V₀ : ℝ}
    (hδ0 : 0 < δ) (hn_pos : 0 < (n : ℝ)) (h2mn_pos : 0 < 2 * (m : ℝ) / (n : ℝ))
    (hCB_pos : 0 < C_B) (hV0 : V₀ = 1 / (2 * (n : ℝ)))
    (hsqB : Real.sqrt B = C_B * (2 * (m : ℝ) / (n : ℝ)))
    (hCB_geK : 128 * ((k + 1 : ℕ) : ℝ) * (5 : ℝ) ^ k / δ ≤ C_B) :
    (m : ℝ) * V₀ * (M : ℝ) ^ (k + 1) *
      (4 * ((k + 1 : ℕ) : ℝ) * (5 : ℝ) ^ k / Real.sqrt B) ≤
      δ * ((1 / 20) * (M : ℝ) ^ (k + 1)) := by
  rw [hV0, hsqB]
  have hmV : (m : ℝ) * (1 / (2 * (n : ℝ))) = (1 / 4) * (2 * (m : ℝ) / (n : ℝ)) := by
    field_simp; ring
  rw [hmV]
  have h1 : 4 * ((k + 1 : ℕ) : ℝ) * (5 : ℝ) ^ k ≤ (δ / 32) * C_B := by
    have hmul := mul_le_mul_of_nonneg_left hCB_geK (by positivity : 0 ≤ δ / 32)
    have hEq : (δ / 32) * (128 * ((k + 1 : ℕ) : ℝ) * (5 : ℝ) ^ k / δ) =
        4 * ((k + 1 : ℕ) : ℝ) * (5 : ℝ) ^ k := by field_simp; ring
    linarith
  have hdiv : 4 * ((k + 1 : ℕ) : ℝ) * (5 : ℝ) ^ k / (C_B * (2 * (m : ℝ) / (n : ℝ))) ≤
      (δ / 32) / (2 * (m : ℝ) / (n : ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) h2mn_pos]
    have := mul_le_mul_of_nonneg_right h1 (le_of_lt h2mn_pos)
    linarith
  have hmul := mul_le_mul_of_nonneg_left hdiv
    (by positivity : 0 ≤ (1 / 4) * (2 * (m : ℝ) / (n : ℝ)) * (M : ℝ) ^ (k + 1))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have := (div_pos_iff_of_pos_right hn_pos).mp h2mn_pos; linarith
  have hEq : (1 / 4) * (2 * (m : ℝ) / (n : ℝ)) * (M : ℝ) ^ (k + 1) *
      ((δ / 32) / (2 * (m : ℝ) / (n : ℝ))) = (δ / 128) * (M : ℝ) ^ (k + 1) := by
    field_simp; ring
  have h20 : (δ / 128) * (M : ℝ) ^ (k + 1) ≤ δ * ((1 / 20) * (M : ℝ) ^ (k + 1)) := by
    have : (0 : ℝ) ≤ δ * (M : ℝ) ^ (k + 1) := by positivity
    linarith
  linarith

/-- Algebraic helper lower-bounding `M = L / (k + 1)` by `(log n / log (2m/n)) / (8(k+1)C_log)`. -/
private lemma chazelle_M_ge_ratio {k n m L M : ℕ} {η C_log B : ℝ}
    (hM_ge2 : 2 ≤ M) (hM_eq : M = L / (k + 1))
    (hL_eq : L = ⌊Real.log (2 * η * (n : ℝ)) / Real.log B⌋₊ - (k + 1))
    (hClog_pos : 0 < C_log) (hlogB_pos : 0 < Real.log B)
    (hlog2mn_pos : 0 < Real.log (2 * (m : ℝ) / (n : ℝ)))
    (hlogB_le : Real.log B ≤ C_log * Real.log (2 * (m : ℝ) / (n : ℝ)))
    (hlog2ηn_ge : (1 / 2) * Real.log (n : ℝ) ≤ Real.log (2 * η * (n : ℝ))) :
    (1 / (8 * ((k + 1 : ℕ) : ℝ) * C_log)) *
      (Real.log (n : ℝ) / Real.log (2 * (m : ℝ) / (n : ℝ))) ≤ (M : ℝ) := by
  have hL_ge : 2 * (k + 1) ≤ L := by
    have h1 : (k + 1) * 2 ≤ (k + 1) * M := Nat.mul_le_mul_left _ hM_ge2
    have h2 : (k + 1) * M ≤ L := by rw [hM_eq]; exact Nat.mul_div_le L (k + 1)
    have h3 : 2 * (k + 1) = (k + 1) * 2 := by ring
    omega
  have hM_L : (L : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) * (M : ℝ) := by
    have h1 : L < (k + 1) * (M + 1) := by
      rw [hM_eq]; exact Nat.lt_mul_div_succ L (Nat.succ_pos k)
    have h2 : M + 1 ≤ 2 * M := by omega
    have h3 : L ≤ 2 * (k + 1) * M := by
      have := Nat.mul_le_mul_left (k + 1) h2
      have : (k + 1) * (2 * M) = 2 * (k + 1) * M := by ring
      omega
    exact_mod_cast h3
  have hfl_L : Real.log (2 * η * (n : ℝ)) / Real.log B ≤ 2 * (L : ℝ) := by
    have h1 := Nat.lt_floor_add_one (Real.log (2 * η * (n : ℝ)) / Real.log B)
    have h2 : ⌊Real.log (2 * η * (n : ℝ)) / Real.log B⌋₊ + 1 ≤ 2 * L := by omega
    have h3 : (⌊Real.log (2 * η * (n : ℝ)) / Real.log B⌋₊ : ℝ) + 1 ≤ 2 * (L : ℝ) := by
      exact_mod_cast h2
    linarith
  have hratio_le_4M : Real.log (n : ℝ) / Real.log (2 * (m : ℝ) / (n : ℝ)) ≤
      8 * ((k + 1 : ℕ) : ℝ) * C_log * (M : ℝ) := by
    have h1 : Real.log (n : ℝ) ≤ 4 * Real.log B * (L : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hfl_L (le_of_lt hlogB_pos)
      rw [div_mul_cancel₀ _ (ne_of_gt hlogB_pos)] at hmul
      linarith
    have h2 : 4 * Real.log B * (L : ℝ) ≤
        8 * ((k + 1 : ℕ) : ℝ) * C_log * (M : ℝ) * Real.log (2 * (m : ℝ) / (n : ℝ)) := by
      have h3 : Real.log B * (L : ℝ) ≤
          (C_log * Real.log (2 * (m : ℝ) / (n : ℝ))) *
            (2 * ((k + 1 : ℕ) : ℝ) * (M : ℝ)) :=
        mul_le_mul hlogB_le hM_L (Nat.cast_nonneg L) (by positivity)
      linarith
    rw [div_le_iff₀ hlog2mn_pos]; linarith
  have hden_pos : 0 < 8 * ((k + 1 : ℕ) : ℝ) * C_log := by positivity
  rw [mul_comm, ← div_eq_mul_one_div, div_le_iff₀ hden_pos]
  linarith

/-- Bad-set bound when the target lower bound is `≤ 1`: `domSet P q` is nonempty with probability
`≥ 1 - δ` for all `q ∈ [η, 1]^d` once `n ≥ 1 / (δ * η^d)`. -/
private lemma chazelle_empty_dom_bad_set {d n : ℕ} {δ η : ℝ}
    (hδ0 : 0 < δ) (hη_pos : 0 < η) (hη_le : η ≤ 1) (hn_pos : 1 ≤ n)
    (hn_ge : 1 / (δ * η ^ d) ≤ (n : ℝ)) :
    ∃ hitBad : Set ((Fin n → (Fin d → ℝ)) × (Fin d → ℝ)),
      MeasurableSet hitBad ∧
      (randPointsMeasure d n).prod (unitCubeMeasure d) hitBad ≤ ENNReal.ofReal δ ∧
      ∀ {S : Type*} [AddCommSemigroup S], IsFaithfulSemigroup S →
        ∀ (P : Fin n → (Fin d → ℝ)) (Γ : StorageScheme P S),
          ∀ q : Fin d → ℝ,
            (∀ ax, η ≤ q ax ∧ q ax ≤ 1) → (P, q) ∉ hitBad →
            (1 : ℝ) ≤ (queryCost P Γ q : ℝ) := by
  let hitBad : Set ((Fin n → (Fin d → ℝ)) × (Fin d → ℝ)) :=
    {pq | (∀ ax, η ≤ pq.2 ax ∧ pq.2 ax ≤ 1) ∧ domSet pq.1 pq.2 = ∅}
  have hhitBad_m : MeasurableSet hitBad := by
    have h1 : MeasurableSet {pq : (Fin n → (Fin d → ℝ)) × (Fin d → ℝ) |
        ∀ ax, η ≤ pq.2 ax ∧ pq.2 ax ≤ 1} := by
      have heq : {pq : (Fin n → (Fin d → ℝ)) × (Fin d → ℝ) |
          ∀ ax, η ≤ pq.2 ax ∧ pq.2 ax ≤ 1} =
          ⋂ ax : Fin d, {pq | η ≤ pq.2 ax} ∩ {pq | pq.2 ax ≤ 1} := by ext pq; simp
      rw [heq]
      exact MeasurableSet.iInter fun ax ↦
        (measurableSet_le measurable_const
          ((measurable_pi_apply ax).comp measurable_snd)).inter
          (measurableSet_le ((measurable_pi_apply ax).comp measurable_snd) measurable_const)
    have h2 : MeasurableSet {pq : (Fin n → (Fin d → ℝ)) × (Fin d → ℝ) |
        domSet pq.1 pq.2 = ∅} := by
      have heq : {pq : (Fin n → (Fin d → ℝ)) × (Fin d → ℝ) | domSet pq.1 pq.2 = ∅} =
          ⋂ i : Fin n, ⋃ ax : Fin d, {pq | pq.2 ax < pq.1 i ax} := by
        ext ⟨P, q⟩
        simp only [Set.mem_ofPred_eq, Finset.eq_empty_iff_forall_notMem, mem_domSet,
          Set.mem_iInter, Set.mem_iUnion, not_forall, not_le]
      rw [heq]
      exact MeasurableSet.iInter fun i ↦ MeasurableSet.iUnion fun ax ↦
        measurableSet_lt ((measurable_pi_apply ax).comp measurable_snd)
          ((measurable_pi_apply ax).comp ((measurable_pi_apply i).comp measurable_fst))
    exact h1.inter h2
  have hhitBad_meas :
      (randPointsMeasure d n).prod (unitCubeMeasure d) hitBad ≤ ENNReal.ofReal δ := by
    rw [Measure.prod_apply_symm hhitBad_m]
    calc ∫⁻ q, randPointsMeasure d n ((fun P ↦ (P, q)) ⁻¹' hitBad) ∂(unitCubeMeasure d)
        ≤ ∫⁻ _q, ENNReal.ofReal δ ∂(unitCubeMeasure d) := by
          apply lintegral_mono; intro q; dsimp only
          by_cases hq : ∀ ax, η ≤ q ax ∧ q ax ≤ 1
          · have hsub : (fun P ↦ (P, q)) ⁻¹' hitBad ⊆
                Set.pi Set.univ (fun _ : Fin n ↦ (Set.Icc (0 : Fin d → ℝ) (fun _ ↦ η))ᶜ) := by
              intro P hP i _ hi
              have hemp : domSet P q = ∅ := hP.2
              have hi_dom : i ∈ domSet P q := Finset.mem_filter.mpr
                ⟨Finset.mem_univ i, fun ax ↦ le_trans (hi.2 ax) (hq ax).1⟩
              rw [hemp] at hi_dom; exact absurd hi_dom (Finset.notMem_empty i)
            have hIcc_meas :
                unitCubeMeasure d (Set.Icc (0 : Fin d → ℝ) (fun _ ↦ η)) =
                  ENNReal.ofReal (η ^ d) := by
              have hsub1 : Set.Icc (0 : Fin d → ℝ) (fun _ ↦ η) ⊆
                  Set.Icc (0 : Fin d → ℝ) (fun _ ↦ (1 : ℝ)) := fun x hx ↦
                ⟨hx.1, fun ax ↦ le_trans (hx.2 ax) hη_le⟩
              rw [unitCubeMeasure_eq_restrict, Measure.restrict_apply measurableSet_Icc,
                Set.inter_eq_left.mpr hsub1, Real.volume_Icc_pi]
              simp only [Pi.zero_apply, sub_zero, Finset.prod_const, Finset.card_univ,
                Fintype.card_fin]
              rw [← ENNReal.ofReal_pow (le_of_lt hη_pos)]
            have hηpow_pos : 0 < η ^ d := pow_pos hη_pos _
            have hηpow_le1 : η ^ d ≤ 1 := pow_le_one₀ (le_of_lt hη_pos) hη_le
            calc randPointsMeasure d n ((fun P ↦ (P, q)) ⁻¹' hitBad)
                ≤ randPointsMeasure d n
                    (Set.pi Set.univ (fun _ : Fin n ↦
                      (Set.Icc (0 : Fin d → ℝ) (fun _ ↦ η))ᶜ)) := measure_mono hsub
              _ = ENNReal.ofReal ((1 - η ^ d) ^ n) := by
                  rw [randPointsMeasure_eq_pi, Measure.pi_pi,
                    prob_compl_eq_one_sub measurableSet_Icc, hIcc_meas]
                  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
                  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (le_of_lt hηpow_pos),
                    ← ENNReal.ofReal_pow (by linarith)]
              _ ≤ ENNReal.ofReal δ := by
                  apply ENNReal.ofReal_le_ofReal
                  have h1 := one_sub_pow_le_inv_mul hηpow_pos hηpow_le1 n hn_pos
                  have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
                  have h2 : 1 / ((n : ℝ) * η ^ d) ≤ δ := by
                    rw [div_le_iff₀ (by positivity)]
                    have := mul_le_mul_of_nonneg_right hn_ge (by positivity : 0 ≤ δ * η ^ d)
                    have hEq : 1 / (δ * η ^ d) * (δ * η ^ d) = 1 := by field_simp
                    linarith
                  linarith
          · have hemp : (fun P ↦ (P, q)) ⁻¹' hitBad = ∅ := by
              ext P; simp only [Set.mem_preimage, hitBad, Set.mem_ofPred_eq,
                Set.mem_empty_iff_false, iff_false]; intro h; exact hq h.1
            rw [hemp, measure_empty]; exact zero_le
      _ = ENNReal.ofReal δ := by simp
  refine ⟨hitBad, hhitBad_m, hhitBad_meas, ?_⟩
  intro S _ hfaith P Γ q hq hnotHit
  have hne : (domSet P q).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp; exact hnotHit ⟨hq, hemp⟩
  obtain ⟨F, _, hFcard, _, hFpos⟩ := queryCost_spec_of_faithful hfaith P Γ q hne
  exact_mod_cast (show 1 ≤ queryCost P Γ q by omega)

/-- **Core Chazelle Bad-Set Decomposition**: For any dimension `d ≥ 1` and `δ ∈ (0, 1)`, there exist
`n₀ : ℕ` and `r > 0` (depending only on `d` and `δ`) such that for all `n ≥ n₀` and `m ≥ n`, there
exists a measurable set `hitBad ⊆ ([0, 1]^d)^n × [0, 1]^d` (independent of any storage scheme) with
- `(randPointsMeasure d n).prod (unitCubeMeasure d) hitBad ≤ ENNReal.ofReal δ`,
- for every `P` and every faithful storage scheme `Γ` of size `≤ m`, there is a measurable set
  `ovBad ⊆ [0, 1]^d` with `unitCubeMeasure d ovBad ≤ ENNReal.ofReal δ`, and
- for every `(P, q)` with `q ∈ [δ / (2 * d), 1]^d`, `(P, q) ∉ hitBad`, and `q ∉ ovBad`,
  `(queryCost P Γ q : ℝ) ≥ r * (Real.log n / Real.log (2 * m / n)) ^ (d - 1)`. -/
public theorem chazelle_core_bad_sets_bound (d : ℕ) (hd : 1 ≤ d) (δ : ℝ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ (n₀ : ℕ) (r : ℝ), 2 ≤ n₀ ∧ 0 < r ∧
      ∀ (n m : ℕ), n₀ ≤ n → n ≤ m →
        ∃ (hitBad : Set ((Fin n → (Fin d → ℝ)) × (Fin d → ℝ))),
          MeasurableSet hitBad ∧
          (randPointsMeasure d n).prod (unitCubeMeasure d) hitBad ≤ ENNReal.ofReal δ ∧
          ∀ {S : Type*} [AddCommSemigroup S], IsFaithfulSemigroup S →
            ∀ (P : Fin n → (Fin d → ℝ)) (Γ : StorageScheme P S),
              Γ.generators.card ≤ m →
              ∃ (ovBad : Set (Fin d → ℝ)),
                MeasurableSet ovBad ∧
                unitCubeMeasure d ovBad ≤ ENNReal.ofReal δ ∧
                ∀ q : Fin d → ℝ,
                  (∀ ax, δ / (2 * (d : ℝ)) ≤ q ax ∧ q ax ≤ 1) →
                  (P, q) ∉ hitBad → q ∉ ovBad →
                  r * (Real.log (n : ℝ) / Real.log (2 * (m : ℝ) / (n : ℝ))) ^ (d - 1) ≤
                    (queryCost P Γ q : ℝ) := by
  let η : ℝ := δ / (2 * (d : ℝ))
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hη_le_half : η ≤ 1 / 2 := by
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
    dsimp only [η]
    rw [div_le_iff₀ (by positivity)]; nlinarith
  cases d with
  | zero => omega
  | succ d' =>
    cases d' with
    | zero =>
      -- Dimension `d = 1`: `(log n / log (2m/n))^0 = 1`, need only `domSet P q` nonempty.
      let n₀ : ℕ := max 2 (⌈1 / (δ * η)⌉₊ + 1)
      refine ⟨n₀, 1, le_max_left _ _, one_pos, ?_⟩
      intro n m hn _
      have hn_ge : 1 / (δ * η ^ 1) ≤ (n : ℝ) := by
        rw [pow_one]
        have hle : (⌈1 / (δ * η)⌉₊ : ℝ) ≤ (n : ℝ) := by
          exact_mod_cast (show ⌈1 / (δ * η)⌉₊ ≤ n by omega)
        exact le_trans (Nat.le_ceil _) hle
      obtain ⟨hitBad, hhitBad_m, hhitBad_meas, hcost⟩ :=
        chazelle_empty_dom_bad_set hδ0 hη_pos (by linarith) (by omega) hn_ge
      refine ⟨hitBad, hhitBad_m, hhitBad_meas, fun hfaith P Γ _ ↦
        ⟨∅, MeasurableSet.empty, by simp, fun q hq hnotHit _ ↦ ?_⟩⟩
      simp only [Nat.add_sub_cancel, pow_zero, mul_one]
      exact hcost hfaith P Γ q hq hnotHit
    | succ k =>
      -- Dimension `d = k + 2 ≥ 2`.
      set K_ov : ℝ := 128 * ((k + 1 : ℕ) : ℝ) * (5 : ℝ) ^ k / δ
      have hK_ov_pos : 0 < K_ov := by dsimp only [K_ov]; positivity
      -- Scaling constants depending only on `k` and `δ`:
      let C_B : ℝ := max (max (K_ov + 1) (1 / η + 2 * ((k + 2 : ℕ) : ℝ) + 1)) 4
      have hCB_ge4 : 4 ≤ C_B := le_max_right _ _
      have hCB_geK : K_ov + 1 ≤ C_B := le_trans (le_max_left _ _) (le_max_left _ _)
      have hCB_geη : 1 / η + 2 * ((k + 2 : ℕ) : ℝ) + 1 ≤ C_B :=
        le_trans (le_max_right _ _) (le_max_left _ _)
      let C_log : ℝ := 2 * (Real.log C_B / Real.log 2 + 1)
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlogCB_pos : 0 < Real.log C_B := Real.log_pos (by linarith)
      have hClog_pos : 0 < C_log := by dsimp only [C_log]; positivity
      let M_min : ℕ := max 2 (⌈40 / δ⌉₊ + 1)
      have hMmin_ge2 : 2 ≤ M_min := le_max_left _ _
      let r1 : ℝ := 1 / (2 * C_log * (((k + 1) * (M_min + 1) + 1 : ℕ) : ℝ)) ^ (k + 1)
      let r2 : ℝ := (1 / 20) * (1 / (8 * ((k + 1 : ℕ) : ℝ) * C_log)) ^ (k + 1)
      let r : ℝ := min r1 r2
      have hr1_pos : 0 < r1 := by dsimp only [r1]; positivity
      have hr2_pos : 0 < r2 := by dsimp only [r2]; positivity
      have hr_pos : 0 < r := lt_min hr1_pos hr2_pos
      let n₀ : ℕ := max 2 (max (⌈1 / (4 * η ^ 2)⌉₊ + 1) (⌈1 / (δ * η ^ (k + 2))⌉₊ + 1))
      refine ⟨n₀, r, le_max_left _ _, hr_pos, ?_⟩
      intro n m hn hnm
      have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have h2mn_ge2 : (2 : ℝ) ≤ 2 * (m : ℝ) / (n : ℝ) := by
        rw [le_div_iff₀ hn_pos]
        have hmR : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hnm
        linarith
      have hlog2mn_ge : Real.log 2 ≤ Real.log (2 * (m : ℝ) / (n : ℝ)) :=
        Real.log_le_log (by norm_num) h2mn_ge2
      have hlog2mn_pos : 0 < Real.log (2 * (m : ℝ) / (n : ℝ)) := lt_of_lt_of_le hlog2_pos hlog2mn_ge
      -- Choose `B = (C_B * (2 * m / n))^2`, `V₀ = 1 / (2 * n)`, `L`, `M = L / (k + 1)`.
      set baseB : ℝ := C_B * (2 * (m : ℝ) / (n : ℝ))
      have hbaseB_ge4 : 4 ≤ baseB := by
        dsimp only [baseB]; nlinarith
      set B : ℝ := baseB ^ 2
      have hB_ge16 : 16 ≤ B := by dsimp only [B]; nlinarith
      have hB_gt1 : 1 < B := by linarith
      have hsqB : Real.sqrt B = baseB := Real.sqrt_sq (by linarith)
      have hB_ge_invη : 1 / η ≤ B := by
        have h1 : 1 / η ≤ baseB := by dsimp only [baseB]; nlinarith
        dsimp only [B]; nlinarith
      have hBinv_le_η : B⁻¹ ≤ η := by
        rw [inv_le_comm₀ (by linarith) hη_pos, ← one_div]; exact hB_ge_invη
      have hB_ge_2d : 2 * ((k + 1 : ℕ) : ℝ) ≤ B := by
        have h1 : 2 * ((k + 1 : ℕ) : ℝ) ≤ C_B := by
          have : (0 : ℝ) < 1 / η := by positivity
          have hc : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
          linarith
        have h2 : 2 * ((k + 1 : ℕ) : ℝ) ≤ baseB := by dsimp only [baseB]; nlinarith
        dsimp only [B]; nlinarith
      have hlogB_le : Real.log B ≤ C_log * Real.log (2 * (m : ℝ) / (n : ℝ)) := by
        have h1 : Real.log B = 2 * Real.log baseB := by
          dsimp only [B]; rw [Real.log_pow]; push_cast; ring
        have h2 : Real.log baseB = Real.log C_B + Real.log (2 * (m : ℝ) / (n : ℝ)) := by
          dsimp only [baseB]
          exact Real.log_mul (by linarith) (by linarith)
        have h3 : Real.log C_B ≤
            (Real.log C_B / Real.log 2) * Real.log (2 * (m : ℝ) / (n : ℝ)) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
          exact mul_le_mul_of_nonneg_left hlog2mn_ge (le_of_lt hlogCB_pos)
        dsimp only [C_log]; linarith
      have hlogB_pos : 0 < Real.log B := Real.log_pos hB_gt1
      -- Check `2 * η * n ≥ √n`, hence `Real.log (2 * η * n) ≥ (1 / 2) * Real.log n`.
      have h2ηn_ge_sq : Real.sqrt (n : ℝ) ≤ 2 * η * (n : ℝ) := by
        have hn_ge : 1 / (4 * η ^ 2) ≤ (n : ℝ) := by
          have hle : (⌈1 / (4 * η ^ 2)⌉₊ : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast (show ⌈1 / (4 * η ^ 2)⌉₊ ≤ n by omega)
          exact le_trans (Nat.le_ceil _) hle
        have hsq_le : (n : ℝ) ≤ (2 * η * (n : ℝ)) ^ 2 := by
          have h1 : 1 ≤ 4 * η ^ 2 * (n : ℝ) := by
            have := mul_le_mul_of_nonneg_right hn_ge (by positivity : 0 ≤ 4 * η ^ 2)
            have hEq : 1 / (4 * η ^ 2) * (4 * η ^ 2) = 1 := by field_simp
            linarith
          have := mul_le_mul_of_nonneg_right h1 (le_of_lt hn_pos)
          linarith
        calc Real.sqrt (n : ℝ) ≤ Real.sqrt ((2 * η * (n : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq_le
          _ = 2 * η * (n : ℝ) := Real.sqrt_sq (by positivity)
      have hlog2ηn_ge : (1 / 2) * Real.log (n : ℝ) ≤ Real.log (2 * η * (n : ℝ)) := by
        have h1 : Real.log (Real.sqrt (n : ℝ)) ≤ Real.log (2 * η * (n : ℝ)) :=
          Real.log_le_log (Real.sqrt_pos.mpr hn_pos) h2ηn_ge_sq
        rw [Real.log_sqrt (le_of_lt hn_pos)] at h1
        linarith
      set L : ℕ := ⌊Real.log (2 * η * (n : ℝ)) / Real.log B⌋₊ - (k + 1)
      set M : ℕ := L / (k + 1)
      by_cases hM_small : M < M_min
      · -- Case 1: `M < M_min`, so `r * (log n / log (2m/n))^{k+1} ≤ 1`.
        have hratio_le : Real.log (n : ℝ) / Real.log (2 * (m : ℝ) / (n : ℝ)) ≤
            2 * C_log * (((k + 1) * (M_min + 1) + 1 : ℕ) : ℝ) := by
          have hL_lt : L < (k + 1) * M_min := by
            have hdiv : L / (k + 1) < M_min := hM_small
            rw [mul_comm]
            exact (Nat.div_lt_iff_lt_mul (Nat.succ_pos k)).mp hdiv
          have hfl_lt : ⌊Real.log (2 * η * (n : ℝ)) / Real.log B⌋₊ < (k + 1) * (M_min + 1) := by
            have hmul : (k + 1) * (M_min + 1) = (k + 1) * M_min + (k + 1) := by ring
            dsimp only [L] at hL_lt; omega
          have hq_lt : Real.log (2 * η * (n : ℝ)) / Real.log B <
              (((k + 1) * (M_min + 1) + 1 : ℕ) : ℝ) := by
            have h1 := Nat.lt_floor_add_one (Real.log (2 * η * (n : ℝ)) / Real.log B)
            have h2 : (⌊Real.log (2 * η * (n : ℝ)) / Real.log B⌋₊ : ℝ) + 1 ≤
                (((k + 1) * (M_min + 1) : ℕ) : ℝ) := by exact_mod_cast hfl_lt
            have h3 : (((k + 1) * (M_min + 1) : ℕ) : ℝ) <
                (((k + 1) * (M_min + 1) + 1 : ℕ) : ℝ) := by push_cast; linarith
            linarith
          have hlog_le : Real.log (n : ℝ) ≤
              2 * Real.log B * (((k + 1) * (M_min + 1) + 1 : ℕ) : ℝ) := by
            have hmul := mul_le_mul_of_nonneg_right (le_of_lt hq_lt) (le_of_lt hlogB_pos)
            rw [div_mul_cancel₀ _ (ne_of_gt hlogB_pos)] at hmul
            linarith
          rw [div_le_iff₀ hlog2mn_pos]
          have hmul2 := mul_le_mul_of_nonneg_right hlogB_le
            (by positivity : 0 ≤ 2 * (((k + 1) * (M_min + 1) + 1 : ℕ) : ℝ))
          linarith
        have hr_le_one :
            r * (Real.log (n : ℝ) / Real.log (2 * (m : ℝ) / (n : ℝ))) ^ (k + 1) ≤ 1 := by
          have hratio_nn : 0 ≤ Real.log (n : ℝ) / Real.log (2 * (m : ℝ) / (n : ℝ)) :=
            div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))
              (le_of_lt hlog2mn_pos)
          have hpow := pow_le_pow_left₀ hratio_nn hratio_le (k + 1)
          have hr_le_r1 : r ≤ r1 := min_le_left _ _
          calc r * (Real.log (n : ℝ) / Real.log (2 * (m : ℝ) / (n : ℝ))) ^ (k + 1)
              ≤ r1 * (2 * C_log * (((k + 1) * (M_min + 1) + 1 : ℕ) : ℝ)) ^ (k + 1) :=
                mul_le_mul hr_le_r1 hpow (pow_nonneg hratio_nn _) (le_of_lt hr1_pos)
            _ = 1 := by dsimp only [r1]; field_simp
        have hn_ge : 1 / (δ * η ^ (k + 2)) ≤ (n : ℝ) := by
          have hle : (⌈1 / (δ * η ^ (k + 2))⌉₊ : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast (show ⌈1 / (δ * η ^ (k + 2))⌉₊ ≤ n by omega)
          exact le_trans (Nat.le_ceil _) hle
        obtain ⟨hitBad, hhitBad_m, hhitBad_meas, hcost⟩ :=
          chazelle_empty_dom_bad_set hδ0 hη_pos (by linarith) (by omega) hn_ge
        refine ⟨hitBad, hhitBad_m, hhitBad_meas, fun hfaith P Γ _ ↦
          ⟨∅, MeasurableSet.empty, by simp, fun q hq hnotHit _ ↦ ?_⟩⟩
        have h1 : (1 : ℝ) ≤ (queryCost P Γ q : ℝ) := hcost hfaith P Γ q hq hnotHit
        simp only [Nat.add_sub_cancel] at hr_le_one ⊢
        linarith
      · -- Case 2: `M_min ≤ M`, so we use the multi-scale shell argument!
        push Not at hM_small
        have hM_ge2 : 2 ≤ M := le_trans hMmin_ge2 hM_small
        have hM_pos : 1 ≤ M := by omega
        set V₀ : ℝ := 1 / (2 * (n : ℝ))
        have hV₀_pos : 0 < V₀ := by dsimp only [V₀]; positivity
        have hV₀_le_half : V₀ ≤ 1 / 2 := by
          dsimp only [V₀]
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega)
          linarith
        -- Check `V₀ * B ^ ((k + 1) * M) ≤ η`
        have hVη : V₀ * B ^ ((k + 1) * M) ≤ η := by
          have hmul_le : (k + 1) * M ≤ L := Nat.mul_div_le L (k + 1)
          have hL_le : L + (k + 1) ≤ ⌊Real.log (2 * η * (n : ℝ)) / Real.log B⌋₊ := by
            have hL_pos : 1 ≤ L := by
              have : (k + 1) * 2 ≤ (k + 1) * M := Nat.mul_le_mul_left _ hM_ge2
              omega
            dsimp only [L] at hL_pos ⊢; omega
          have hexp_le : (((k + 1) * M : ℕ) : ℝ) ≤ Real.log (2 * η * (n : ℝ)) / Real.log B := by
            have h1 : (((k + 1) * M : ℕ) : ℝ) ≤
                (⌊Real.log (2 * η * (n : ℝ)) / Real.log B⌋₊ : ℝ) := by
              have hnat : (k + 1) * M ≤ ⌊Real.log (2 * η * (n : ℝ)) / Real.log B⌋₊ := by omega
              exact_mod_cast hnat
            have hq_nn : 0 ≤ Real.log (2 * η * (n : ℝ)) / Real.log B := by
              apply div_nonneg _ (le_of_lt hlogB_pos)
              have : (0 : ℝ) ≤ Real.log (n : ℝ) :=
                Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
              linarith
            exact le_trans h1 (Nat.floor_le hq_nn)
          have hBpow : B ^ ((k + 1) * M) ≤ 2 * η * (n : ℝ) := by
            rw [← Real.exp_log (pow_pos (by linarith : 0 < B) _), Real.log_pow]
            have hmul := mul_le_mul_of_nonneg_right hexp_le (le_of_lt hlogB_pos)
            rw [div_mul_cancel₀ _ (ne_of_gt hlogB_pos)] at hmul
            have hexp := Real.exp_le_exp.mpr hmul
            rw [Real.exp_log (by positivity)] at hexp
            exact hexp
          calc V₀ * B ^ ((k + 1) * M) ≤ V₀ * (2 * η * (n : ℝ)) :=
                mul_le_mul_of_nonneg_left hBpow (le_of_lt hV₀_pos)
            _ = η := by dsimp only [V₀]; field_simp
        -- Check `v ≥ 1 / (4 * n)` hence `p_hit ≥ 1 / 5`.
        have hv_lo : 1 / (4 * (n : ℝ)) ≤ V₀ * (1 - B⁻¹) ^ (k + 1) := by
          have hbern : (1 / 2 : ℝ) ≤ (1 - B⁻¹) ^ (k + 1) := by
            have h1 : 1 + ((k + 1 : ℕ) : ℝ) * (-B⁻¹) ≤ (1 + (-B⁻¹)) ^ (k + 1) :=
              one_add_mul_le_pow
                (by have : B⁻¹ ≤ 1 := le_of_lt (inv_lt_one_of_one_lt₀ hB_gt1); linarith) (k + 1)
            have h2 : ((k + 1 : ℕ) : ℝ) * B⁻¹ ≤ 1 / 2 := by
              rw [mul_inv_le_iff₀ (by linarith)]; linarith
            rw [sub_eq_add_neg]; linarith
          have := mul_le_mul_of_nonneg_left hbern (le_of_lt hV₀_pos)
          have hEq : V₀ * (1 / 2) = 1 / (4 * (n : ℝ)) := by dsimp only [V₀]; ring
          linarith
        have hv_hi : V₀ * (1 - B⁻¹) ^ (k + 1) ≤ 1 := by
          have hB0 : 0 ≤ B := le_trans (by norm_num) (le_of_lt hB_gt1)
          have hBinv0 : 0 ≤ B⁻¹ := inv_nonneg.mpr hB0
          have hBinv1 : B⁻¹ ≤ 1 := le_of_lt (inv_lt_one_of_one_lt₀ hB_gt1)
          have h1 : (1 - B⁻¹) ^ (k + 1) ≤ 1 :=
            pow_le_one₀ (sub_nonneg.mpr hBinv1) (sub_le_self 1 hBinv0)
          have h2 : V₀ * (1 - B⁻¹) ^ (k + 1) ≤ V₀ * 1 :=
            mul_le_mul_of_nonneg_left h1 (le_of_lt hV₀_pos)
          rw [mul_one] at h2
          exact le_trans h2 (le_trans hV₀_le_half (by norm_num))
        have hphit_ge : (1 / 5 : ℝ) ≤ 1 - (1 - V₀ * (1 - B⁻¹) ^ (k + 1)) ^ n :=
          hit_prob_ge_one_fifth hv_lo hv_hi (by omega)
        have hM_ge_bound : 40 / δ ≤ (M : ℝ) := by
          have h1 : (⌈40 / δ⌉₊ : ℝ) ≤ (M : ℝ) := by
            exact_mod_cast (show ⌈40 / δ⌉₊ ≤ M by omega)
          exact le_trans (Nat.le_ceil _) h1
        have h2mn_pos : 0 < 2 * (m : ℝ) / (n : ℝ) := lt_of_lt_of_le (by norm_num) h2mn_ge2
        have hCB_pos : 0 < C_B := lt_of_lt_of_le (by norm_num) hCB_ge4
        have hCB_geK' : 128 * ((k + 1 : ℕ) : ℝ) * (5 : ℝ) ^ k / δ ≤ C_B :=
          le_trans (le_add_of_nonneg_right zero_le_one) hCB_geK
        have hov_rhs : (m : ℝ) * V₀ * (M : ℝ) ^ (k + 1) *
            (4 * ((k + 1 : ℕ) : ℝ) * (5 : ℝ) ^ k / Real.sqrt B) ≤
            δ * ((1 / 20) * (M : ℝ) ^ (k + 1)) :=
          @chazelle_hov_rhs_le k M n m δ C_B B V₀ hδ0 hn_pos h2mn_pos hCB_pos rfl hsqB hCB_geK'
        obtain ⟨hitBad, hhitBad_m, hhitBad_meas, hper_shell⟩ :=
          @chazelle_shell_bad_sets k M n m δ η B V₀ hδ0 hM_pos (by omega) hB_ge16 hV₀_pos
            hV₀_le_half hBinv_le_η hVη hphit_ge hM_ge_bound hov_rhs
        refine ⟨hitBad, hhitBad_m, hhitBad_meas, ?_⟩
        intro S _ hfaith P Γ hm
        obtain ⟨ovBad, hovBad_m, hovBad_meas, hcost_M⟩ := hper_shell hfaith P Γ hm
        refine ⟨ovBad, hovBad_m, hovBad_meas, ?_⟩
        intro q hq hnotHit hnotOv
        have hcost_ge_M : (1 / 20) * (M : ℝ) ^ (k + 1) ≤ (queryCost P Γ q : ℝ) :=
          hcost_M q hq hnotHit hnotOv
        -- Lower bound `M ≥ (1 / (8 * (k + 1) * C_log)) * (log n / log (2m/n))`.
        have hM_ge_ratio :
            (1 / (8 * ((k + 1 : ℕ) : ℝ) * C_log)) *
              (Real.log (n : ℝ) / Real.log (2 * (m : ℝ) / (n : ℝ))) ≤ (M : ℝ) :=
          @chazelle_M_ge_ratio k n m L M η C_log B hM_ge2 rfl rfl hClog_pos hlogB_pos
            hlog2mn_pos hlogB_le hlog2ηn_ge
        have hratio_nn : 0 ≤ Real.log (n : ℝ) / Real.log (2 * (m : ℝ) / (n : ℝ)) :=
          div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))
            (le_of_lt hlog2mn_pos)
        have hpow_M := pow_le_pow_left₀ (mul_nonneg (by positivity) hratio_nn) hM_ge_ratio (k + 1)
        rw [mul_pow] at hpow_M
        have hr_le_r2 : r ≤ r2 := min_le_right _ _
        simp only [Nat.add_sub_cancel]
        calc r * (Real.log (n : ℝ) / Real.log (2 * (m : ℝ) / (n : ℝ))) ^ (k + 1)
            ≤ r2 * (Real.log (n : ℝ) / Real.log (2 * (m : ℝ) / (n : ℝ))) ^ (k + 1) :=
              mul_le_mul_of_nonneg_right hr_le_r2 (pow_nonneg hratio_nn _)
          _ = (1 / 20) * ((1 / (8 * ((k + 1 : ℕ) : ℝ) * C_log)) ^ (k + 1) *
                (Real.log (n : ℝ) / Real.log (2 * (m : ℝ) / (n : ℝ))) ^ (k + 1)) := by
              dsimp only [r2]; ring
          _ ≤ (1 / 20) * (M : ℝ) ^ (k + 1) :=
              mul_le_mul_of_nonneg_left hpow_M (by norm_num)
          _ ≤ (queryCost P Γ q : ℝ) := hcost_ge_M

/-- **Lemma `lem:chazellesLemma` (universal-over-`Γ` form)** (`main.tex:630-639`, Chazelle 1990
Theorem 2.1): For any `d ≥ 1` and `ε ∈ (0, 1)`, there exist `n₀ : ℕ` and `r > 0` such that for all
`n ≥ n₀` and `m ≥ n`, with probability at least `1 - ε / 2` over a random `n`-point set `P` in
`[0, 1]^d`, *every* faithful storage scheme `Γ` for `P` of size `≤ m` incurs query cost
`t(P, Γ, Q) ≥ r * (log n / log (2m / n))^{d - 1}` with probability at least `1 - ε / 2` over a
random dominance query `Q ∈ [0, 1]^d`. -/
private lemma lemma_chazellesLemma_universal_lt (d : ℕ) (hd : 1 ≤ d) (ε : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (n₀ : ℕ) (r : ℝ), 2 ≤ n₀ ∧ 0 < r ∧
      ∀ (n m : ℕ), n₀ ≤ n → n ≤ m →
        ∃ GoodP : Set (Fin n → (Fin d → ℝ)),
          MeasurableSet GoodP ∧
          ENNReal.ofReal (1 - ε / 2) ≤ randPointsMeasure d n GoodP ∧
          ∀ {S : Type*} [AddCommSemigroup S], IsFaithfulSemigroup S →
            ∀ P ∈ GoodP, ∀ (Γ : StorageScheme P S), Γ.generators.card ≤ m →
              ENNReal.ofReal (1 - ε / 2) ≤ unitCubeMeasure d
                {q | r * (Real.log (n : ℝ) / Real.log (2 * (m : ℝ) / (n : ℝ))) ^ (d - 1) ≤
                  (queryCost P Γ q : ℝ)} := by
  let δ : ℝ := ε ^ 2 / 16
  have hδ0 : 0 < δ := by dsimp only [δ]; positivity
  have hδ1 : δ < 1 := by dsimp only [δ]; nlinarith
  have hδ_le_ε8 : δ ≤ ε / 8 := by dsimp only [δ]; nlinarith
  obtain ⟨n₀, r, hn₀, hr, hcore⟩ := chazelle_core_bad_sets_bound d hd δ hδ0 hδ1
  refine ⟨n₀, r, hn₀, hr, ?_⟩
  intro n m hn hnm
  obtain ⟨hitBad, hhitBad_m, hhitBad_meas, hper⟩ := hcore n m hn hnm
  let fHit : (Fin n → (Fin d → ℝ)) → ℝ≥0∞ :=
    fun P ↦ unitCubeMeasure d (Prod.mk P ⁻¹' hitBad)
  have hfHit_m : Measurable fHit := by
    have heq : fHit = fun P ↦ ∫⁻ q, hitBad.indicator (fun _ ↦ (1 : ℝ≥0∞)) (P, q)
        ∂(unitCubeMeasure d) := by
      ext P
      have hsec : MeasurableSet (Prod.mk P ⁻¹' hitBad) :=
        hhitBad_m.preimage (measurable_const.prodMk measurable_id)
      dsimp only [fHit]
      rw [← lintegral_indicator_one hsec]
      rfl
    rw [heq]
    exact Measurable.lintegral_prod_right (measurable_const.indicator hhitBad_m)
  let BadP : Set (Fin n → (Fin d → ℝ)) := {P | ENNReal.ofReal (ε / 8) ≤ fHit P}
  have hBadP_m : MeasurableSet BadP := measurableSet_le measurable_const hfHit_m
  have hBadP_meas : randPointsMeasure d n BadP ≤ ENNReal.ofReal (ε / 2) := by
    have hmark :=
      mul_meas_ge_le_lintegral (μ := randPointsMeasure d n) hfHit_m (ENNReal.ofReal (ε / 8))
    have hlint : ∫⁻ P, fHit P ∂(randPointsMeasure d n) =
        (randPointsMeasure d n).prod (unitCubeMeasure d) hitBad :=
      (Measure.prod_apply hhitBad_m).symm
    have h1 : ENNReal.ofReal (ε / 8) * randPointsMeasure d n BadP ≤
        ENNReal.ofReal (ε / 8) * ENNReal.ofReal (ε / 2) := by
      rw [← ENNReal.ofReal_mul (by linarith)]
      have hEq : ε / 8 * (ε / 2) = δ := by dsimp only [δ]; ring
      rw [hEq]
      rw [← hlint] at hhitBad_meas
      exact le_trans hmark hhitBad_meas
    have hne0 : ENNReal.ofReal (ε / 8) ≠ 0 := by rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith
    exact ennreal_le_of_mul_le_mul_left hne0 ENNReal.ofReal_ne_top h1
  refine ⟨BadPᶜ, hBadP_m.compl, ?_, ?_⟩
  · rw [prob_compl_eq_one_sub hBadP_m]
    calc ENNReal.ofReal (1 - ε / 2)
        = (1 : ℝ≥0∞) - ENNReal.ofReal (ε / 2) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith)]
      _ ≤ 1 - randPointsMeasure d n BadP := tsub_le_tsub_left hBadP_meas 1
  · intro S _ hfaith P hPgood Γ hm
    obtain ⟨ovBad, hovBad_m, hovBad_meas, hgood_q⟩ := hper hfaith P Γ hm
    let coreQ : Set (Fin d → ℝ) := Set.Icc (fun _ ↦ δ / (2 * (d : ℝ))) (fun _ ↦ (1 : ℝ))
    let badQ : Set (Fin d → ℝ) := coreQᶜ ∪ (Prod.mk P ⁻¹' hitBad) ∪ ovBad
    have hcore_m : MeasurableSet coreQ := measurableSet_Icc
    have hsec_m : MeasurableSet (Prod.mk P ⁻¹' hitBad) :=
      hhitBad_m.preimage (measurable_const.prodMk measurable_id)
    have hbadQ_m : MeasurableSet badQ := (hcore_m.compl.union hsec_m).union hovBad_m
    have hsub : badQᶜ ⊆
        {q | r * (Real.log (n : ℝ) / Real.log (2 * (m : ℝ) / (n : ℝ))) ^ (d - 1) ≤
          (queryCost P Γ q : ℝ)} := by
      intro q hq
      simp only [Set.mem_compl_iff, badQ, Set.mem_union, not_or] at hq
      have hcore_q : ∀ ax, δ / (2 * (d : ℝ)) ≤ q ax ∧ q ax ≤ 1 := by
        have hmem : q ∈ coreQ := not_not.mp hq.1.1
        exact fun ax ↦ ⟨hmem.1 ax, hmem.2 ax⟩
      exact hgood_q q hcore_q hq.1.2 hq.2
    have hcore_compl_le : unitCubeMeasure d coreQᶜ ≤ ENNReal.ofReal (δ / 2) := by
      rw [prob_compl_eq_one_sub hcore_m]
      have hη0 : 0 ≤ δ / (2 * (d : ℝ)) := by positivity
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      have hη1 : δ / (2 * (d : ℝ)) ≤ 1 := by
        rw [div_le_iff₀ (by positivity)]
        have : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
        nlinarith
      have hge := unitCubeMeasure_core_ge (d := d) hη0 hη1
      have hEq : (d : ℝ) * (δ / (2 * (d : ℝ))) = δ / 2 := by field_simp
      rw [hEq] at hge
      have h1 : (1 : ℝ≥0∞) - unitCubeMeasure d coreQ ≤ 1 - ENNReal.ofReal (1 - δ / 2) :=
        tsub_le_tsub_left hge 1
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith)] at h1
      simpa using h1
    have hsec_le : unitCubeMeasure d (Prod.mk P ⁻¹' hitBad) ≤ ENNReal.ofReal (ε / 8) := by
      have hnot : ¬ ENNReal.ofReal (ε / 8) ≤ fHit P := hPgood
      exact le_of_lt (lt_of_not_ge hnot)
    have hbadQ_le : unitCubeMeasure d badQ ≤ ENNReal.ofReal (ε / 2) := by
      calc unitCubeMeasure d badQ
          ≤ unitCubeMeasure d (coreQᶜ ∪ Prod.mk P ⁻¹' hitBad) + unitCubeMeasure d ovBad :=
            measure_union_le _ _
        _ ≤ unitCubeMeasure d coreQᶜ + unitCubeMeasure d (Prod.mk P ⁻¹' hitBad) +
              unitCubeMeasure d ovBad :=
            add_le_add (measure_union_le _ _) le_rfl
        _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (ε / 8) + ENNReal.ofReal δ :=
            add_le_add (add_le_add hcore_compl_le hsec_le) hovBad_meas
        _ = ENNReal.ofReal (δ / 2 + ε / 8 + δ) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (le_of_lt hδ0)]
        _ ≤ ENNReal.ofReal (ε / 2) := ENNReal.ofReal_le_ofReal (by linarith)
    calc ENNReal.ofReal (1 - ε / 2)
        = (1 : ℝ≥0∞) - ENNReal.ofReal (ε / 2) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith)]
      _ ≤ 1 - unitCubeMeasure d badQ := tsub_le_tsub_left hbadQ_le 1
      _ = unitCubeMeasure d badQᶜ := (prob_compl_eq_one_sub hbadQ_m).symm
      _ ≤ unitCubeMeasure d
            {q | r * (Real.log (n : ℝ) / Real.log (2 * (m : ℝ) / (n : ℝ))) ^ (d - 1) ≤
              (queryCost P Γ q : ℝ)} := measure_mono hsub

/-- **Lemma `lem:chazellesLemma` (universal-over-`Γ` form)** (`main.tex:630-639`, Chazelle 1990
Theorem 2.1): For any `d ≥ 1` and `ε > 0`, there exist `n₀ : ℕ` and `r > 0` such that for all
`n ≥ n₀` and `m ≥ n`, with probability at least `1 - ε / 2` over a random `n`-point set `P` in
`[0, 1]^d`, *every* faithful storage scheme `Γ` for `P` of size `≤ m` incurs query cost
`t(P, Γ, Q) ≥ r * (log n / log (2m / n))^{d - 1}` with probability at least `1 - ε / 2` over a
random dominance query `Q ∈ [0, 1]^d`. -/
public theorem lemma_chazellesLemma_universal (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε0 : 0 < ε) :
    ∃ (n₀ : ℕ) (r : ℝ), 2 ≤ n₀ ∧ 0 < r ∧
      ∀ (n m : ℕ), n₀ ≤ n → n ≤ m →
        ∃ GoodP : Set (Fin n → (Fin d → ℝ)),
          MeasurableSet GoodP ∧
          ENNReal.ofReal (1 - ε / 2) ≤ randPointsMeasure d n GoodP ∧
          ∀ {S : Type*} [AddCommSemigroup S], IsFaithfulSemigroup S →
            ∀ P ∈ GoodP, ∀ (Γ : StorageScheme P S), Γ.generators.card ≤ m →
              ENNReal.ofReal (1 - ε / 2) ≤ unitCubeMeasure d
                {q | r * (Real.log (n : ℝ) / Real.log (2 * (m : ℝ) / (n : ℝ))) ^ (d - 1) ≤
                  (queryCost P Γ q : ℝ)} := by
  let ε' : ℝ := min ε (1 / 2)
  have hε'0 : 0 < ε' := lt_min hε0 (by norm_num)
  have hε'1 : ε' < 1 := lt_of_le_of_lt (min_le_right ε (1 / 2)) (by norm_num)
  obtain ⟨n₀, r, hn₀, hr, huniv⟩ := lemma_chazellesLemma_universal_lt d hd ε' hε'0 hε'1
  have hle : ENNReal.ofReal (1 - ε / 2) ≤ ENNReal.ofReal (1 - ε' / 2) :=
    ENNReal.ofReal_le_ofReal (by linarith [min_le_left ε (1 / 2)])
  refine ⟨n₀, r, hn₀, hr, fun n m hn hnm ↦ ?_⟩
  obtain ⟨GoodP, hGm, hGmeas, hper⟩ := huniv n m hn hnm
  exact ⟨GoodP, hGm, le_trans hle hGmeas, fun hfaith P hP Γ hm ↦
    le_trans hle (hper hfaith P hP Γ hm)⟩

/-- **Lemma `lem:chazellesLemma` (joint `(P, Q)` form)** (`main.tex:630-639`, Chazelle 1990
Theorem 2.1): For any `d ≥ 1`, `ε > 0`, faithful semigroup `S`, and any family of storage schemes
`Γ P` of size `≤ m` for `n ≥ n₀` random points `P` in `[0, 1]^d` and a random dominance query `Q`
in `[0, 1]^d`, the event `t(P, Γ P, Q) ≥ r * (log n / log (2m / n))^{d - 1}` holds with joint
probability at least `1 - ε` (without any measurability assumption on `Γ`). -/
public theorem lemma_chazellesLemma (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε0 : 0 < ε) :
    ∃ (n₀ : ℕ) (r : ℝ), 2 ≤ n₀ ∧ 0 < r ∧
      ∀ (n m : ℕ), n₀ ≤ n → n ≤ m →
        ∀ {S : Type*} [AddCommSemigroup S], IsFaithfulSemigroup S →
          ∀ (Γ : (P : Fin n → (Fin d → ℝ)) → StorageScheme P S),
            (∀ P, (Γ P).generators.card ≤ m) →
            let E := {pq : (Fin n → (Fin d → ℝ)) × (Fin d → ℝ) |
              r * (Real.log (n : ℝ) / Real.log (2 * (m : ℝ) / (n : ℝ))) ^ (d - 1) ≤
                (queryCost pq.1 (Γ pq.1) pq.2 : ℝ)}
            ENNReal.ofReal (1 - ε) ≤
              (randPointsMeasure d n).prod (unitCubeMeasure d) E := by
  let ε' : ℝ := min ε (1 / 2)
  have hε'0 : 0 < ε' := lt_min hε0 (by norm_num)
  have hε'1 : ε' ≤ 1 / 2 := min_le_right ε (1 / 2)
  obtain ⟨n₀, r, hn₀, hr, huniv⟩ := lemma_chazellesLemma_universal d hd ε' hε'0
  refine ⟨n₀, r, hn₀, hr, ?_⟩
  intro n m hn hnm S _ hfaith Γ hm E
  obtain ⟨GoodP, hGoodP_m, hGoodP_meas, hper⟩ := huniv n m hn hnm
  let μP := randPointsMeasure d n
  let A := toMeasurable (μP.prod (unitCubeMeasure d)) E
  have hA_m : MeasurableSet A := measurableSet_toMeasurable _ E
  have hEA : E ⊆ A := subset_toMeasurable _ E
  have hμA : μP.prod (unitCubeMeasure d) A = μP.prod (unitCubeMeasure d) E := measure_toMeasurable E
  rw [← hμA, Measure.prod_apply hA_m]
  calc ENNReal.ofReal (1 - ε)
      ≤ ENNReal.ofReal (1 - ε') :=
        ENNReal.ofReal_le_ofReal (by linarith [min_le_left ε (1 / 2)])
    _ ≤ ENNReal.ofReal ((1 - ε' / 2) * (1 - ε' / 2)) := by
        apply ENNReal.ofReal_le_ofReal; nlinarith
    _ = ENNReal.ofReal (1 - ε' / 2) * ENNReal.ofReal (1 - ε' / 2) :=
        ENNReal.ofReal_mul (by linarith)
    _ ≤ μP GoodP * ENNReal.ofReal (1 - ε' / 2) :=
        mul_le_mul_of_nonneg_right hGoodP_meas zero_le
    _ = ∫⁻ P, GoodP.indicator (fun _ ↦ ENNReal.ofReal (1 - ε' / 2)) P ∂μP := by
        rw [lintegral_indicator_const hGoodP_m, mul_comm]
    _ ≤ ∫⁻ P, unitCubeMeasure d (Prod.mk P ⁻¹' E) ∂μP := by
        apply lintegral_mono
        intro P
        by_cases hP : P ∈ GoodP
        · rw [Set.indicator_of_mem hP]
          exact hper hfaith P hP (Γ P) (hm P)
        · rw [Set.indicator_of_notMem hP]
          exact zero_le
    _ ≤ ∫⁻ P, unitCubeMeasure d (Prod.mk P ⁻¹' A) ∂μP :=
        lintegral_mono fun P ↦ measure_mono (Set.preimage_mono hEA)

end Papers.arxiv_2603_11898
