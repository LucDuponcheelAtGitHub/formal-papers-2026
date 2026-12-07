module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Lewis-Pye, "Reaching Univalency with
   Subquadratic Communication", arXiv:2602.05356, https://arxiv.org/abs/2602.05356. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_05356.ProbabilisticRPK
import CslibFrontier.Probability.Chernoff
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5: Derandomization via the Probabilistic Method (`arXiv:2602.05356`)

This module formalizes the probabilistic-method derandomization of Section 5
(`main.tex:458-498`):

* `exists_good_step_sampling`: for every `ε > 0`, there exists a constant sample size `k ≥ 1`
  (depending only on `ε`) such that for every `n ≥ 1` and response-set size `1 ≤ m ≤ n`, there
  exists a fixed step sampling map `smp : Fin n → Fin k → Fin m` under which fewer than
  `n ε / 24` processors have bad sampling at tolerance `ε / 4` across all `4 ^ m ≤ 4 ^ n` step
  configurations.
* `exists_good_sampling_choice`: combines the six steps to produce a fixed `SamplingChoice n k`
  for every `n > 2` that is universally non-bad (fewer than `n ε / 4` bad correct processors)
  across all inputs, fault sets, adversaries, and committee outputs.

The concentration arguments directly reuse `Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_card_mul`
and `Cslib.Probability.PMF.pi_sum_ge_le_exp` from `CslibFrontier`.
-/

public section

namespace Papers.arxiv_2602_05356

open Finset

/-- Step configuration encoding for `Fin m`: `0` = Byzantine (`u ∈ F`), `1` = correct `some false`,
`2` = correct `some true`, `3` = correct `none`. -/
private def configOf {m : ℕ} (F : Finset (Fin m)) (resp : Fin m → Option Bool) (u : Fin m) :
    Fin 4 :=
  if u ∈ F then 0
  else match resp u with
    | some false => 1
    | some true => 2
    | none => 3

private theorem configOf_eq_zero_iff {m : ℕ} (F : Finset (Fin m)) (resp : Fin m → Option Bool)
    (u : Fin m) : configOf F resp u = 0 ↔ u ∈ F := by
  by_cases hu : u ∈ F
  · simp [configOf, hu]
  · cases h : resp u with
    | none => simp [configOf, hu, h]
    | some b => cases b <;> simp [configOf, hu, h]

private theorem configOf_eq_one_iff {m : ℕ} (F : Finset (Fin m)) (resp : Fin m → Option Bool)
    (u : Fin m) : configOf F resp u = 1 ↔ u ∉ F ∧ resp u = some false := by
  by_cases hu : u ∈ F
  · simp [configOf, hu]
  · cases h : resp u with
    | none => simp [configOf, hu, h]
    | some b => cases b <;> simp [configOf, hu, h]

private theorem configOf_eq_two_iff {m : ℕ} (F : Finset (Fin m)) (resp : Fin m → Option Bool)
    (u : Fin m) : configOf F resp u = 2 ↔ u ∉ F ∧ resp u = some true := by
  by_cases hu : u ∈ F
  · simp [configOf, hu]
  · cases h : resp u with
    | none => simp [configOf, hu, h]
    | some b => cases b <;> simp [configOf, hu, h]

/-- Whether sample `ω : Fin k → Fin m` deviates by `≥ δ` on one of the three tracked classes
(`0` = Byzantine, `1` = `some false`, `2` = `some true`) of configuration `z : Fin m → Fin 4`. -/
private def IsBadConfig {m k : ℕ} (z : Fin m → Fin 4) (ω : Fin k → Fin m) (δ : ℝ) : Prop :=
  (δ ≤ |((univ.filter (fun u : Fin m => z u = 0)).card : ℝ) / (m : ℝ) -
        ((univ.filter (fun j : Fin k => z (ω j) = 0)).card : ℝ) / (k : ℝ)|) ∨
  (δ ≤ |((univ.filter (fun u : Fin m => z u = 1)).card : ℝ) / (m : ℝ) -
        ((univ.filter (fun j : Fin k => z (ω j) = 1)).card : ℝ) / (k : ℝ)|) ∨
  (δ ≤ |((univ.filter (fun u : Fin m => z u = 2)).card : ℝ) / (m : ℝ) -
        ((univ.filter (fun j : Fin k => z (ω j) = 2)).card : ℝ) / (k : ℝ)|)

private theorem isBadStepFor_iff_isBadConfig {n m k : ℕ} (F : Finset (Fin m))
    (resp : Fin m → Option Bool) (smp : Fin n → Fin k → Fin m) (p : Fin n) (δ : ℝ) :
    IsBadStepFor F resp smp p δ ↔ IsBadConfig (configOf F resp) (smp p) δ := by
  have h0_pop : (univ.filter (fun u : Fin m => configOf F resp u = 0)).card = F.card := by
    congr 1; ext u; simp [configOf_eq_zero_iff]
  have h0_smp : (univ.filter (fun j : Fin k => configOf F resp (smp p j) = 0)).card =
      (univ.filter (fun j : Fin k => smp p j ∈ F)).card := by
    congr 1; ext j; simp [configOf_eq_zero_iff]
  have h1_pop : (univ.filter (fun u : Fin m => configOf F resp u = 1)).card =
      (univ.filter (fun u : Fin m => u ∉ F ∧ resp u = some false)).card := by
    congr 1; ext u; simp [configOf_eq_one_iff]
  have h1_smp : (univ.filter (fun j : Fin k => configOf F resp (smp p j) = 1)).card =
      (univ.filter (fun j : Fin k => smp p j ∉ F ∧ resp (smp p j) = some false)).card := by
    congr 1; ext j; simp [configOf_eq_one_iff]
  have h2_pop : (univ.filter (fun u : Fin m => configOf F resp u = 2)).card =
      (univ.filter (fun u : Fin m => u ∉ F ∧ resp u = some true)).card := by
    congr 1; ext u; simp [configOf_eq_two_iff]
  have h2_smp : (univ.filter (fun j : Fin k => configOf F resp (smp p j) = 2)).card =
      (univ.filter (fun j : Fin k => smp p j ∉ F ∧ resp (smp p j) = some true)).card := by
    congr 1; ext j; simp [configOf_eq_two_iff]
  simp only [isBadStepFor_iff, IsBadConfig, Bool.exists_bool, popFracVal_eq_div, smpFracVal_eq_div,
    popFracByz_eq_div, smpFracByz_eq_div, h0_pop, h0_smp, h1_pop, h1_smp, h2_pop, h2_smp]
  tauto

/-- Single-class Hoeffding bound for `k` uniform independent samples from `Fin m`. -/
private theorem prob_single_class_dev_le {m k : ℕ} [Nonempty (Fin m)] (hk : 0 < k)
    (z : Fin m → Fin 4) (c : Fin 4) {δ : ℝ} (hδ : 0 ≤ δ) :
    let q : PMF (Fin k → Fin m) :=
      Cslib.Probability.PMF.pi (fun _ : Fin k => Cslib.Probability.PMF.uniformOfFintype (Fin m))
    (q.toOuterMeasure {ω : Fin k → Fin m |
      δ ≤ |((univ.filter (fun u : Fin m => z u = c)).card : ℝ) / (m : ℝ) -
           ((univ.filter (fun j : Fin k => z (ω j) = c)).card : ℝ) / (k : ℝ)|}).toReal ≤
      2 * Real.exp (-2 * (k : ℝ) * δ ^ 2) := by
  let uFinM : PMF (Fin m) := Cslib.Probability.PMF.uniformOfFintype (Fin m)
  let q : PMF (Fin k → Fin m) := Cslib.Probability.PMF.pi (fun _ : Fin k => uFinM)
  let score : Fin k → Fin m → ℝ := fun _ u => if z u = c then 1 else 0
  have hscore : ∀ j u, u ∈ uFinM.support → score j u ∈ Set.Icc (0 : ℝ) 1 := by
    intro _ u _
    dsimp only [score]
    split_ifs <;> norm_num
  have hmean :
      ∑ j : Fin k, ∑ u : Fin m, (uFinM u).toReal * score j u =
        (k : ℝ) * (((univ.filter (fun u : Fin m => z u = c)).card : ℝ) / (m : ℝ)) := by
    have hinner : ∑ u : Fin m, (uFinM u).toReal * (if z u = c then (1 : ℝ) else 0) =
        ((univ.filter (fun u : Fin m => z u = c)).card : ℝ) / (m : ℝ) := by
      have hu : ∀ u : Fin m, (uFinM u).toReal = (m : ℝ)⁻¹ := fun u => by
        simp [uFinM, Cslib.Probability.PMF.uniformOfFintype_apply]
      simp_rw [hu, ← Finset.mul_sum]
      rw [Finset.sum_boole, div_eq_inv_mul]
    simp only [score, hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum_ω : ∀ ω : Fin k → Fin m,
      ∑ j : Fin k, score j (ω j) =
        ((univ.filter (fun j : Fin k => z (ω j) = c)).card : ℝ) := fun ω => by
    simp [score, Finset.sum_boole]
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hevent :
      {ω : Fin k → Fin m |
        δ ≤ |((univ.filter (fun u : Fin m => z u = c)).card : ℝ) / (m : ℝ) -
             ((univ.filter (fun j : Fin k => z (ω j) = c)).card : ℝ) / (k : ℝ)|} =
      {ω : Fin k → Fin m |
        (Fintype.card (Fin k) : ℝ) * δ ≤
          |(∑ j : Fin k, score j (ω j)) -
            ∑ j : Fin k, ∑ u : Fin m, (uFinM u).toReal * score j u|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Fintype.card_fin, hsum_ω, hmean]
    have hmul :
        ((univ.filter (fun j : Fin k => z (ω j) = c)).card : ℝ) -
          (k : ℝ) * (((univ.filter (fun u : Fin m => z u = c)).card : ℝ) / (m : ℝ)) =
        (k : ℝ) * (((univ.filter (fun j : Fin k => z (ω j) = c)).card : ℝ) / (k : ℝ) -
          ((univ.filter (fun u : Fin m => z u = c)).card : ℝ) / (m : ℝ)) := by
      field_simp
    rw [hmul, abs_mul, abs_of_pos hkR, abs_sub_comm]
    exact (mul_le_mul_iff_right₀ hkR).symm
  have hhoeff := Cslib.Probability.PMF.pi_sum_abs_sub_mean_ge_card_mul
    (fun _ : Fin k => uFinM) score hscore hδ
  rw [Fintype.card_fin] at hhoeff
  simpa only [q, hevent, Fintype.card_fin] using hhoeff

/-- Union bound over the 3 tracked classes (`0, 1, 2`): a single processor's uniform `k`-sample
fails `IsBadConfig z · δ` with probability at most `6 * exp (-2 k δ²)`. -/
private theorem prob_isBadConfig_le {m k : ℕ} [Nonempty (Fin m)] (hk : 0 < k)
    (z : Fin m → Fin 4) {δ : ℝ} (hδ : 0 ≤ δ) :
    let q : PMF (Fin k → Fin m) :=
      Cslib.Probability.PMF.pi (fun _ : Fin k => Cslib.Probability.PMF.uniformOfFintype (Fin m))
    (q.toOuterMeasure {ω : Fin k → Fin m | IsBadConfig z ω δ}).toReal ≤
      6 * Real.exp (-2 * (k : ℝ) * δ ^ 2) := by
  let q : PMF (Fin k → Fin m) :=
    Cslib.Probability.PMF.pi (fun _ : Fin k => Cslib.Probability.PMF.uniformOfFintype (Fin m))
  let E (c : Fin 4) : Set (Fin k → Fin m) :=
    {ω | δ ≤ |((univ.filter (fun u : Fin m => z u = c)).card : ℝ) / (m : ℝ) -
              ((univ.filter (fun j : Fin k => z (ω j) = c)).card : ℝ) / (k : ℝ)|}
  have hset : {ω : Fin k → Fin m | IsBadConfig z ω δ} = E 0 ∪ (E 1 ∪ E 2) := by
    ext ω; rfl
  have hle1 : q.toOuterMeasure (E 0 ∪ (E 1 ∪ E 2)) ≤
      q.toOuterMeasure (E 0) + q.toOuterMeasure (E 1 ∪ E 2) :=
    MeasureTheory.measure_union_le _ _
  have hle2 : q.toOuterMeasure (E 1 ∪ E 2) ≤
      q.toOuterMeasure (E 1) + q.toOuterMeasure (E 2) :=
    MeasureTheory.measure_union_le _ _
  have hr1 : (q.toOuterMeasure (E 0 ∪ (E 1 ∪ E 2))).toReal ≤
      (q.toOuterMeasure (E 0)).toReal + (q.toOuterMeasure (E 1 ∪ E 2)).toReal :=
    ENNReal.toReal_le_add hle1
      (Cslib.Probability.PMF.toOuterMeasure_ne_top q _)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top q _)
  have hr2 : (q.toOuterMeasure (E 1 ∪ E 2)).toReal ≤
      (q.toOuterMeasure (E 1)).toReal + (q.toOuterMeasure (E 2)).toReal :=
    ENNReal.toReal_le_add hle2
      (Cslib.Probability.PMF.toOuterMeasure_ne_top q _)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top q _)
  have h0 := prob_single_class_dev_le hk z 0 hδ
  have h1 := prob_single_class_dev_le hk z 1 hδ
  have h2 := prob_single_class_dev_le hk z 2 hδ
  rw [hset]
  linarith

/-- Real-valued finite union bound for a PMF outer measure. -/
private theorem toOuterMeasure_biUnion_toReal_le {α β : Type*} (P : PMF α)
    (S : Finset β) (E : β → Set α) :
    (P.toOuterMeasure (⋃ b ∈ S, E b)).toReal ≤ ∑ b ∈ S, (P.toOuterMeasure (E b)).toReal := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert b s hbs ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hbs]
    have h1 := MeasureTheory.measure_union_le (μ := P.toOuterMeasure) (E b) (⋃ x ∈ s, E x)
    have h2 := ENNReal.toReal_le_add h1
      (Cslib.Probability.PMF.toOuterMeasure_ne_top P _)
      (Cslib.Probability.PMF.toOuterMeasure_ne_top P _)
    linarith

/-- **Single-step derandomization (`main.tex:475-496`)**: for any `ε > 0`, there exists a
sample size `k ≥ 1` (depending only on `ε`) such that for every `n ≥ 1` and every response-set size
`1 ≤ m ≤ n`, there exists a fixed sampling map `smp : Fin n → Fin k → Fin m` under which fewer than
`n * ε / 24` processors are bad at tolerance `ε / 4` for **every** fault set `F` and response
assignment `resp`. -/
theorem exists_good_step_sampling {ε : ℝ} (hε0 : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧
      ∀ {n m : ℕ}, 0 < n → 0 < m → m ≤ n →
        ∃ smp : Fin n → Fin k → Fin m,
          ∀ (F : Finset (Fin m)) (resp : Fin m → Option Bool) (Bad : Finset (Fin n)),
            (∀ p ∈ Bad, IsBadStepFor F resp smp p (ε / 4)) →
            (Bad.card : ℝ) < (n : ℝ) * ε / 24 := by
  classical
  let qThr : ℝ := ε / 24
  have hqThr : 0 < qThr := by positivity
  let t : ℝ := (Real.log 4 + 1) / qThr
  have hlog4_pos : 0 < Real.log (4 : ℝ) := Real.log_pos (by norm_num)
  have ht_pos : 0 < t := by positivity
  have hexp_t_sub : 0 < Real.exp t - 1 := by linarith [Real.one_lt_exp_iff.mpr ht_pos]
  let δ : ℝ := ε / 4
  have hδ : 0 < δ := by positivity
  obtain ⟨k0, hk0⟩ := exists_nat_gt (6 * (Real.exp t - 1) / δ ^ 2)
  let k : ℕ := max 1 k0
  have hk_pos : 0 < k := lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 k0)
  have hk_bound : 6 * Real.exp (-2 * (k : ℝ) * δ ^ 2) * (Real.exp t - 1) ≤ 1 / 2 := by
    have hk_ge : 6 * (Real.exp t - 1) / δ ^ 2 < (k : ℝ) :=
      lt_of_lt_of_le hk0 (by exact_mod_cast le_max_right 1 k0)
    have hmul_gt : 12 * (Real.exp t - 1) < 2 * (k : ℝ) * δ ^ 2 := by
      have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ
      have h1 : 6 * (Real.exp t - 1) < (k : ℝ) * δ ^ 2 := (div_lt_iff₀ hδ2).mp hk_ge
      linarith
    have hexp_pos : 0 < Real.exp (2 * (k : ℝ) * δ ^ 2) := Real.exp_pos _
    have hadd_le : 1 + 2 * (k : ℝ) * δ ^ 2 ≤ Real.exp (2 * (k : ℝ) * δ ^ 2) := by
      linarith [Real.add_one_le_exp (2 * (k : ℝ) * δ ^ 2)]
    have hinv : Real.exp (-2 * (k : ℝ) * δ ^ 2) = (Real.exp (2 * (k : ℝ) * δ ^ 2))⁻¹ := by
      rw [show (-2 : ℝ) * (k : ℝ) * δ ^ 2 = -(2 * (k : ℝ) * δ ^ 2) by ring, Real.exp_neg]
    rw [hinv, show 6 * (Real.exp (2 * (k : ℝ) * δ ^ 2))⁻¹ * (Real.exp t - 1) =
      (6 * (Real.exp t - 1)) / Real.exp (2 * (k : ℝ) * δ ^ 2) by ring,
      div_le_iff₀ hexp_pos]
    linarith
  refine ⟨k, hk_pos, ?_⟩
  intro n m hn hm hmn
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let q : PMF (Fin k → Fin m) :=
    Cslib.Probability.PMF.pi (fun _ : Fin k => Cslib.Probability.PMF.uniformOfFintype (Fin m))
  let P : PMF (Fin n → Fin k → Fin m) := Cslib.Probability.PMF.pi (fun _ : Fin n => q)
  let BadEvent (z : Fin m → Fin 4) : Set (Fin n → Fin k → Fin m) :=
    {smp | (n : ℝ) * qThr ≤ ∑ p : Fin n, if IsBadConfig z (smp p) δ then (1 : ℝ) else 0}
  have hcfg_lt : ∀ z : Fin m → Fin 4,
      (P.toOuterMeasure (BadEvent z)).toReal < ((4 : ℝ) ^ n)⁻¹ := by
    intro z
    let ind : Fin n → (Fin k → Fin m) → ℝ := fun _ ω => if IsBadConfig z ω δ then 1 else 0
    have hind : ∀ p ω, ω ∈ q.support → ind p ω ∈ Set.Icc (0 : ℝ) 1 := by
      intro _ ω _
      dsimp only [ind]
      split_ifs <;> norm_num
    have hchern := Cslib.Probability.PMF.pi_sum_ge_le_exp
      (fun _ : Fin n => q) ind hind ht_pos.le ((n : ℝ) * qThr)
    have hmean_p : ∀ p : Fin n,
        ∑ ω : Fin k → Fin m, (q ω).toReal * ind p ω ≤ 6 * Real.exp (-2 * (k : ℝ) * δ ^ 2) := by
      intro p
      have heq := Cslib.Probability.PMF.toOuterMeasure_toReal_eq_sum_ite q
        {ω : Fin k → Fin m | IsBadConfig z ω δ}
      have hsum_eq : ∑ ω : Fin k → Fin m, (q ω).toReal * ind p ω =
          (q.toOuterMeasure {ω : Fin k → Fin m | IsBadConfig z ω δ}).toReal := by
        rw [heq]
        refine Finset.sum_congr rfl fun ω _ => ?_
        simp [ind]
      rw [hsum_eq]
      exact prob_isBadConfig_le hk_pos z hδ.le
    have hmean_sum :
        ∑ p : Fin n, ∑ ω : Fin k → Fin m, (q ω).toReal * ind p ω ≤
          (n : ℝ) * (6 * Real.exp (-2 * (k : ℝ) * δ ^ 2)) := by
      calc ∑ p : Fin n, ∑ ω : Fin k → Fin m, (q ω).toReal * ind p ω
          ≤ ∑ _p : Fin n, (6 * Real.exp (-2 * (k : ℝ) * δ ^ 2)) :=
            Finset.sum_le_sum fun p _ => hmean_p p
        _ = (n : ℝ) * (6 * Real.exp (-2 * (k : ℝ) * δ ^ 2)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    have hexp_lt :
        -t * ((n : ℝ) * qThr) +
          (∑ p : Fin n, ∑ ω : Fin k → Fin m, (q ω).toReal * ind p ω) * (Real.exp t - 1) <
        -((n : ℝ) * Real.log (4 : ℝ)) := by
      have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have h1 : -t * ((n : ℝ) * qThr) = -(n : ℝ) * (Real.log (4 : ℝ) + 1) := by
        dsimp only [t]
        field_simp
      have h2 :
          (∑ p : Fin n, ∑ ω : Fin k → Fin m, (q ω).toReal * ind p ω) * (Real.exp t - 1) ≤
          (n : ℝ) * (1 / 2) := by
        calc (∑ p : Fin n, ∑ ω : Fin k → Fin m, (q ω).toReal * ind p ω) * (Real.exp t - 1)
            ≤ (n : ℝ) * (6 * Real.exp (-2 * (k : ℝ) * δ ^ 2)) * (Real.exp t - 1) :=
              mul_le_mul_of_nonneg_right hmean_sum hexp_t_sub.le
          _ = (n : ℝ) * (6 * Real.exp (-2 * (k : ℝ) * δ ^ 2) * (Real.exp t - 1)) := by ring
          _ ≤ (n : ℝ) * (1 / 2) := mul_le_mul_of_nonneg_left hk_bound hnR.le
      nlinarith
    have h4pow : Real.exp (-((n : ℝ) * Real.log (4 : ℝ))) = ((4 : ℝ) ^ n)⁻¹ := by
      rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity)]
    calc (P.toOuterMeasure (BadEvent z)).toReal
        ≤ Real.exp (-t * ((n : ℝ) * qThr) +
            (∑ p : Fin n, ∑ ω : Fin k → Fin m, (q ω).toReal * ind p ω) * (Real.exp t - 1)) :=
          hchern
      _ < Real.exp (-((n : ℝ) * Real.log (4 : ℝ))) := Real.exp_lt_exp.mpr hexp_lt
      _ = ((4 : ℝ) ^ n)⁻¹ := h4pow
  let U : Set (Fin n → Fin k → Fin m) := ⋃ z ∈ (univ : Finset (Fin m → Fin 4)), BadEvent z
  have hU_lt_one : (P.toOuterMeasure U).toReal < 1 := by
    have hne : (univ : Finset (Fin m → Fin 4)).Nonempty := ⟨fun _ => 0, mem_univ _⟩
    have h4m_le : ((4 : ℝ) ^ m) ≤ (4 : ℝ) ^ n :=
      pow_le_pow_right₀ (by norm_num) hmn
    have h4n_pos : (0 : ℝ) < (4 : ℝ) ^ n := by positivity
    calc (P.toOuterMeasure U).toReal
        ≤ ∑ z ∈ (univ : Finset (Fin m → Fin 4)), (P.toOuterMeasure (BadEvent z)).toReal :=
          toOuterMeasure_biUnion_toReal_le P univ BadEvent
      _ < ∑ _z ∈ (univ : Finset (Fin m → Fin 4)), ((4 : ℝ) ^ n)⁻¹ :=
          Finset.sum_lt_sum_of_nonempty hne fun z _ => hcfg_lt z
      _ = ((4 : ℝ) ^ m) * ((4 : ℝ) ^ n)⁻¹ := by
          simp [Finset.sum_const, nsmul_eq_mul, Fintype.card_fin]
      _ ≤ ((4 : ℝ) ^ n) * ((4 : ℝ) ^ n)⁻¹ :=
          mul_le_mul_of_nonneg_right h4m_le (inv_nonneg.mpr h4n_pos.le)
      _ = 1 := mul_inv_cancel₀ h4n_pos.ne'
  have hcompl_pos : 0 < (P.toOuterMeasure Uᶜ).toReal := by
    linarith [Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl P U]
  obtain ⟨smp, hsmp, _⟩ := (Cslib.Probability.PMF.toOuterMeasure_toReal_pos_iff P Uᶜ).mp hcompl_pos
  refine ⟨smp, fun F resp Bad hBad => ?_⟩
  have hnot_bad : ¬ ((n : ℝ) * qThr ≤
      ∑ p : Fin n, if IsBadConfig (configOf F resp) (smp p) δ then (1 : ℝ) else 0) := by
    intro hge
    apply hsmp
    simp only [U, Set.mem_iUnion, mem_univ, exists_prop, true_and]
    exact ⟨configOf F resp, hge⟩
  push Not at hnot_bad
  have hcard_le : (Bad.card : ℝ) ≤
      ∑ p : Fin n, if IsBadConfig (configOf F resp) (smp p) δ then (1 : ℝ) else 0 := by
    calc (Bad.card : ℝ)
        = ∑ _p ∈ Bad, (1 : ℝ) := by simp
      _ ≤ ∑ p ∈ Bad, if IsBadConfig (configOf F resp) (smp p) δ then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun p hp => ?_
          rw [ite_eq_left ((isBadStepFor_iff_isBadConfig F resp smp p δ).mp (hBad p hp))]
      _ ≤ ∑ p : Fin n, if IsBadConfig (configOf F resp) (smp p) δ then (1 : ℝ) else 0 := by
          refine Finset.sum_le_univ_sum_of_nonneg fun p => ?_
          split_ifs <;> norm_num
  have hqeq : (n : ℝ) * qThr = (n : ℝ) * ε / 24 := by dsimp only [qThr]; ring
  linarith

/-- **Full 6-step derandomization (`main.tex:494-498`)**: for every `ε > 0`, there exists a
sample size `k ≥ 1` (depending only on `ε`) such that for every `n > 2`, there is a fixed
`SamplingChoice n k` that is universally non-bad (fewer than `n ε / 4` bad correct processors at
tolerance `ε / 4`) across all inputs, fault sets, adversaries, and committee outputs. -/
theorem exists_good_sampling_choice {ε : ℝ} (hε0 : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧
      ∀ {n : ℕ}, 2 < n →
        ∃ smp : SamplingChoice n k,
          ∀ (F : Finset (Fin n)) (x : Fin n → Bool) (adv : RPKAdversary n)
            (outC1 : Fin (n / 2) → Bool) (outC2 : Fin (n - n / 2) → Bool)
            (Bad : Finset (Fin n)),
            (∀ p ∈ Bad, p ∉ F ∧
              IsBadFor F x (runRPK (2 / 3 - ε / 4) F x smp adv outC1 outC2) smp
                outC1 outC2 p (ε / 4)) →
            (Bad.card : ℝ) < (n : ℝ) * ε / 4 := by
  classical
  obtain ⟨k, hk_pos, hstep⟩ := exists_good_step_sampling hε0
  refine ⟨k, hk_pos, ?_⟩
  intro n hn
  obtain ⟨sAll, hsAll⟩ := hstep (n := n) (m := n) (by omega) (by omega) le_rfl
  obtain ⟨sC1, hsC1⟩ := hstep (n := n) (m := n / 2) (by omega) (by omega) (Nat.div_le_self n 2)
  obtain ⟨sC2, hsC2⟩ := hstep (n := n) (m := n - n / 2) (by omega) (by omega) (Nat.sub_le n (n / 2))
  let smp : SamplingChoice n k := ⟨sAll, sAll, sC1, sAll, sAll, sC2⟩
  refine ⟨smp, fun F x adv outC1 outC2 Bad hBad => ?_⟩
  set tr := runRPK (2 / 3 - ε / 4) F x smp adv outC1 outC2
  let B1 := Bad.filter (fun p => IsBadStepFor F (fun q => some (x q)) sAll p (ε / 4))
  let B2 := Bad.filter (fun p => IsBadStepFor F tr.resp1 sAll p (ε / 4))
  let B3 := Bad.filter (fun p =>
    IsBadStepFor (faultyC1 F) (fun u => some (outC1 u)) sC1 p (ε / 4))
  let B4 := Bad.filter (fun p => IsBadStepFor F (fun q => some (tr.val3 q)) sAll p (ε / 4))
  let B5 := Bad.filter (fun p => IsBadStepFor F tr.resp4 sAll p (ε / 4))
  let B6 := Bad.filter (fun p =>
    IsBadStepFor (faultyC2 F) (fun u => some (outC2 u)) sC2 p (ε / 4))
  have hsub : Bad ⊆ B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5 ∪ B6 := by
    intro p hp
    simp only [mem_union, B1, B2, B3, B4, B5, B6, mem_filter]
    rcases (hBad p hp).2 with h1 | h2 | h3 | h4 | h5 | h6
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hp, h1⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hp, h2⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hp, h3⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨hp, h4⟩))
    · exact Or.inl (Or.inr ⟨hp, h5⟩)
    · exact Or.inr ⟨hp, h6⟩
  have hcard : Bad.card ≤ B1.card + B2.card + B3.card + B4.card + B5.card + B6.card := by
    calc Bad.card
        ≤ (B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5 ∪ B6).card := card_le_card hsub
      _ ≤ (B1 ∪ B2 ∪ B3 ∪ B4 ∪ B5).card + B6.card := card_union_le _ _
      _ ≤ (B1 ∪ B2 ∪ B3 ∪ B4).card + B5.card + B6.card := by
          linarith [card_union_le (B1 ∪ B2 ∪ B3 ∪ B4) B5]
      _ ≤ (B1 ∪ B2 ∪ B3).card + B4.card + B5.card + B6.card := by
          linarith [card_union_le (B1 ∪ B2 ∪ B3) B4]
      _ ≤ (B1 ∪ B2).card + B3.card + B4.card + B5.card + B6.card := by
          linarith [card_union_le (B1 ∪ B2) B3]
      _ ≤ B1.card + B2.card + B3.card + B4.card + B5.card + B6.card := by
          linarith [card_union_le B1 B2]
  have h1 := hsAll F (fun q => some (x q)) B1 (fun p hp => (mem_filter.mp hp).2)
  have h2 := hsAll F tr.resp1 B2 (fun p hp => (mem_filter.mp hp).2)
  have h3 := hsC1 (faultyC1 F) (fun u => some (outC1 u)) B3 (fun p hp => (mem_filter.mp hp).2)
  have h4 := hsAll F (fun q => some (tr.val3 q)) B4 (fun p hp => (mem_filter.mp hp).2)
  have h5 := hsAll F tr.resp4 B5 (fun p hp => (mem_filter.mp hp).2)
  have h6 := hsC2 (faultyC2 F) (fun u => some (outC2 u)) B6 (fun p hp => (mem_filter.mp hp).2)
  have hcardR : (Bad.card : ℝ) ≤ (B1.card : ℝ) + (B2.card : ℝ) + (B3.card : ℝ) +
      (B4.card : ℝ) + (B5.card : ℝ) + (B6.card : ℝ) := by
    exact_mod_cast hcard
  linarith

end Papers.arxiv_2602_05356
