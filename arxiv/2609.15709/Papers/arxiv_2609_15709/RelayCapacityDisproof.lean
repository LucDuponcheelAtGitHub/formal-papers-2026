module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Ponniah, "The Capacity of the
   Relay Channel", arXiv:2609.15709 (v2), https://arxiv.org/abs/2609.15709. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_15709.MarginalTypicality
public import Papers.arxiv_2609_15709.SwitchChannelUpperBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Case-2 Refutation of Theorem 4 and Section 5 Compression-Orbit Counterexamples

Combines the lower bound `7 ≤ relayCapacity (coherentSwitchChannel 64)` and the single-letter
rate upper bounds from `Papers/arxiv_2609_15709/SwitchChannelUpperBounds.lean` to prove the
Case-2 formal disproof of Theorem 4 (`\label{theoremone}`, `mainresult.tex:133-136`) of
`arXiv:2609.15709v2`, together with a standing-hypothesis non-vacuity witness, the literal
eqs. (107)/(109) variant, and counterexamples to the Section 5 steps in
`themainargumenttake2.tex:199,210,228-251`.

## Main declarations

- `Papers.arxiv_2609_15709.exists_deterministic_relayChannel_capacity_gt_max`,
  `Papers.arxiv_2609_15709.not_relayChannelCapacity_eq_max`,
  `Papers.arxiv_2609_15709.exists_deterministic_relayChannel_capacity_gt_max_literal`,
  `Papers.arxiv_2609_15709.coherentSwitchChannel_nonvacuous`.
- `Papers.arxiv_2609_15709.eq210JointPMF`,
  `Papers.arxiv_2609_15709.eq210JointPMF_def`,
  `Papers.arxiv_2609_15709.eq210JointPMF_apply`,
  `Papers.arxiv_2609_15709.eq210JointPMF_condMutualInfo_eq_zero`,
  `Papers.arxiv_2609_15709.exists_eq210_drops_sourceRelayDependence`,
  `Papers.arxiv_2609_15709.exists_detCompressionMap_markovOrbit_concentration_failure`.

## Source correspondence

Refutes Theorem 4 (`\label{theoremone}`, `mainresult.tex:133-136`) and the Section 5 outer-bound
steps (`themainargumenttake2.tex:199,210,228-251`) of `arXiv:2609.15709v2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_15709

open scoped BigOperators ENNReal NNReal
open Finset InformationTheory Real Set

private lemma log_two_pos_disproof : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-! ### Case-2 refutation of Theorem 4 and non-vacuity witness -/

section TheoremFourRefutation

private lemma rate_bound_sixtyFour : (5 / 2 : ℝ) / Real.log 2 + 1 < 6 := by
  have hlog2 : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h5 : (5 / 2 : ℝ) / Real.log 2 < 5 := by
    rw [div_lt_iff₀ log_two_pos_disproof]
    linarith
  linarith

private lemma logb_two_sixtyFour : Real.logb 2 64 = 6 := by
  rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
    mul_one]
  norm_num

/-- **Case-2 concrete separation for Theorem 4**: on `coherentSwitchChannel 64` (a finite
deterministic discrete memoryless relay channel), `relayCapacity` is at least `7`, whereas
`max (decodeForwardRate W) (max (uncoordinatedCFRate W) (coordinatedCFRate W)) ≤ 6`. -/
theorem exists_deterministic_relayChannel_capacity_gt_max :
    ∃ (X_s X_r Y_r Y_d : Type) (_ : Fintype X_s) (_ : Fintype X_r) (_ : Fintype Y_r)
      (_ : Fintype Y_d) (_ : Nonempty X_s) (_ : Nonempty X_r) (_ : Nonempty Y_r)
      (_ : Nonempty Y_d) (W : DiscreteRelayChannel X_s X_r Y_r Y_d),
      max (decodeForwardRate W) (max (uncoordinatedCFRate W) (coordinatedCFRate W)) + 1 ≤
        relayCapacity W := by
  refine ⟨Fin 64 × Fin 64 × Bool, Fin 64, Fin 64, Option (Fin 64) × Bool,
    inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    coherentSwitchChannel 64, ?_⟩
  have hcap : (7 : ℝ) ≤ relayCapacity (coherentSwitchChannel 64) := by
    have h := log_two_coh_add_one_le_relayCapacity (k := 64) (by norm_num)
    rw [show ((64 : ℕ) : ℝ) = 64 by norm_num, logb_two_sixtyFour] at h
    linarith
  have hdf : decodeForwardRate (coherentSwitchChannel 64) ≤ 6 := by
    have h := decodeForwardRate_coh_le (k := 64)
    rwa [show ((64 : ℕ) : ℝ) = 64 by norm_num, logb_two_sixtyFour] at h
  have hccf : coordinatedCFRate (coherentSwitchChannel 64) ≤ 2 :=
    coordinatedCFRate_coh_le (k := 64)
  have hucf : uncoordinatedCFRate (coherentSwitchChannel 64) ≤ 6 :=
    (uncoordinatedCFRate_coh_le (k := 64)).trans rate_bound_sixtyFour.le
  have hmax : max (decodeForwardRate (coherentSwitchChannel 64))
      (max (uncoordinatedCFRate (coherentSwitchChannel 64))
        (coordinatedCFRate (coherentSwitchChannel 64))) ≤ 6 :=
    max_le hdf (max_le hucf (by linarith))
  linarith

/-- **Case-2 refutation of Theorem 4 (`mainresult.tex:133-136`)**:
it is false that every discrete memoryless relay channel over finite nonempty alphabets satisfies
`relayCapacity W = max {decodeForwardRate W, uncoordinatedCFRate W, coordinatedCFRate W}`. -/
theorem not_relayChannelCapacity_eq_max :
    ¬ ∀ (X_s X_r Y_r Y_d : Type) [Fintype X_s] [Fintype X_r] [Fintype Y_r] [Fintype Y_d]
      [Nonempty X_s] [Nonempty X_r] [Nonempty Y_r] [Nonempty Y_d]
      (W : DiscreteRelayChannel X_s X_r Y_r Y_d),
      relayCapacity W =
        max (decodeForwardRate W) (max (uncoordinatedCFRate W) (coordinatedCFRate W)) := by
  intro hall
  obtain ⟨X_s, X_r, Y_r, Y_d, _, _, _, _, _, _, _, _, W, hsep⟩ :=
    exists_deterministic_relayChannel_capacity_gt_max
  have heq := hall X_s X_r Y_r Y_d W
  linarith

/-- Literal eqs. (107)/(109) variant: even if `IndFeasible` is replaced by `IsCorScheme`
(eq. 109) and `CorFeasible` by `IsIndScheme` (eq. 107), `coherentSwitchChannel 64` still achieves
`7 ≤ relayCapacity` while all three single-letter rates remain `≤ 6`. -/
theorem exists_deterministic_relayChannel_capacity_gt_max_literal :
    let W := coherentSwitchChannel 64
    let rDF := decodeForwardRate W
    let rUCFLit := sSup {r : ℝ | ∃ P : CFScheme (Fin 64 × Fin 64 × Bool) (Fin 64) (Fin 64) (Fin 64),
      IsCorScheme W P ∧
      pmfCondEntropy (forJointPMF W P) (fun z ↦ z.2.2.2.1) (fun z ↦ z.2.1) ≤
        pmfCondEntropy (cfJointPMF W P) (fun z ↦ z.2.2.2.1) (fun z ↦ z.2.1) ∧
      pmfCondMutualInfo (cfJointPMF W P) (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2.1) (fun z ↦ z.2.1) <
        pmfPairMutualInfo (cfJointPMF W P) (fun z ↦ z.2.1) (fun z ↦ z.2.2.2.2) ∧
      r = pmfCondMutualInfo (cfJointPMF W P) (fun z ↦ z.1) (fun z ↦ (z.2.2.1, z.2.2.2.2))
        (fun z ↦ z.2.1)}
    let rCCFLit := sSup {r : ℝ | ∃ P : CFScheme (Fin 64 × Fin 64 × Bool) (Fin 64) (Fin 64) (Fin 64),
      IsIndScheme P ∧
      pmfCondMutualInfo (forJointPMF W P) (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2.1) (fun z ↦ z.2.1) <
        pmfPairMutualInfo (forJointPMF W P) (fun z ↦ (z.2.2.1, z.2.1)) (fun z ↦ z.2.2.2.2) ∧
      r = pmfCondMutualInfo (forJointPMF W P) (fun z ↦ z.1) (fun z ↦ (z.2.2.1, z.2.2.2.2))
        (fun z ↦ z.2.1)}
    max rDF (max rUCFLit rCCFLit) + 1 ≤ relayCapacity W := by
  intro W rDF rUCFLit rCCFLit
  have hcap : (7 : ℝ) ≤ relayCapacity W := by
    have h := log_two_coh_add_one_le_relayCapacity (k := 64) (by norm_num)
    rw [show ((64 : ℕ) : ℝ) = 64 by norm_num, logb_two_sixtyFour] at h
    exact (by linarith : (7 : ℝ) ≤ relayCapacity (coherentSwitchChannel 64))
  have hdf : rDF ≤ 6 := by
    have h := decodeForwardRate_coh_le (k := 64)
    rwa [show ((64 : ℕ) : ℝ) = 64 by norm_num, logb_two_sixtyFour] at h
  have hccf : rCCFLit ≤ 2 := by
    dsimp only [rCCFLit]
    set S_c := {r : ℝ | ∃ P : CFScheme (Fin 64 × Fin 64 × Bool) (Fin 64) (Fin 64) (Fin 64),
      IsIndScheme P ∧
      pmfCondMutualInfo (forJointPMF W P) (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2.1) (fun z ↦ z.2.1) <
        pmfPairMutualInfo (forJointPMF W P) (fun z ↦ (z.2.2.1, z.2.1)) (fun z ↦ z.2.2.2.2) ∧
      r = pmfCondMutualInfo (forJointPMF W P) (fun z ↦ z.1) (fun z ↦ (z.2.2.1, z.2.2.2.2))
        (fun z ↦ z.2.1)}
    rcases S_c.eq_empty_or_nonempty with he | hne
    · rw [he, Real.sSup_empty]; norm_num
    · refine csSup_le hne ?_
      rintro r ⟨P, _, _, rfl⟩
      exact pmfCondMutualInfo_coh_for_le_two P
  have hucf : rUCFLit ≤ 2 := by
    dsimp only [rUCFLit]
    set S_u := {r : ℝ | ∃ P : CFScheme (Fin 64 × Fin 64 × Bool) (Fin 64) (Fin 64) (Fin 64),
      IsCorScheme W P ∧
      pmfCondEntropy (forJointPMF W P) (fun z ↦ z.2.2.2.1) (fun z ↦ z.2.1) ≤
        pmfCondEntropy (cfJointPMF W P) (fun z ↦ z.2.2.2.1) (fun z ↦ z.2.1) ∧
      pmfCondMutualInfo (cfJointPMF W P) (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2.1) (fun z ↦ z.2.1) <
        pmfPairMutualInfo (cfJointPMF W P) (fun z ↦ z.2.1) (fun z ↦ z.2.2.2.2) ∧
      r = pmfCondMutualInfo (cfJointPMF W P) (fun z ↦ z.1) (fun z ↦ (z.2.2.1, z.2.2.2.2))
        (fun z ↦ z.2.1)}
    rcases S_u.eq_empty_or_nonempty with he | hne
    · rw [he, Real.sSup_empty]; norm_num
    · refine csSup_le hne ?_
      rintro r ⟨P, hcor, _, _, rfl⟩
      rw [cfJointPMF_eq_forJointPMF_of_isCorScheme W P hcor]
      exact pmfCondMutualInfo_coh_for_le_two P
  linarith [max_le hdf (max_le (hucf.trans (by norm_num)) (hccf.trans (by norm_num)))]

private lemma pmfCondMutualInfo_pos_of_witness {Ω A B C : Type*}
    [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (p : PMF Ω) (U : Ω → A) (V : Ω → B) (Z : Ω → C) (a : A) (b : B) (c : C)
    (hne : (∑ ω : Ω, if U ω = a ∧ V ω = b ∧ Z ω = c then (p ω).toReal else 0) *
        (∑ ω : Ω, if Z ω = c then (p ω).toReal else 0) ≠
      (∑ ω : Ω, if U ω = a ∧ Z ω = c then (p ω).toReal else 0) *
        (∑ ω : Ω, if V ω = b ∧ Z ω = c then (p ω).toReal else 0)) :
    0 < pmfCondMutualInfo p U V Z := by
  refine lt_of_le_of_ne (pmfCondMutualInfo_nonneg p U V Z) ?_
  intro h0
  rw [eq_comm, pmfCondMutualInfo_def, condMutualInfoRVBits_eq_zero_iff] at h0
  have habc := congrArg ENNReal.toReal (h0 a b c)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, toReal_pmf_map_apply, toReal_pmf_map_apply,
    toReal_pmf_map_apply, toReal_pmf_map_apply] at habc
  exact hne (by simpa only [Prod.mk.injEq] using habc)

private lemma pmfCondMutualInfo_const_left {Ω A B C : Type*}
    [Finite Ω] [Fintype A] [Fintype B] [Fintype C]
    (p : PMF Ω) (a : A) (V : Ω → B) (Z : Ω → C) :
    pmfCondMutualInfo p (fun _ : Ω ↦ a) V Z = 0 := by
  classical
  let _ := Fintype.ofFinite Ω
  refine pmfCondMutualInfo_eq_zero_of_indep p _ V Z fun a' b c ↦ ?_
  by_cases ha : a = a'
  · subst ha; simp [mul_comm]
  · simp [ha]

private lemma uniformFintype_bool_prod :
    PMF.uniformFintype (Bool × Bool) =
      (PMF.uniformFintype Bool).bind fun v ↦ (PMF.uniformFintype Bool).map fun r ↦ (v, r) := by
  ext ⟨v, r⟩
  rw [PMF.bind_apply, tsum_fintype]
  simp only [PMF.map_apply, tsum_fintype, Fintype.sum_bool, PMF.uniformFintype_apply,
    Fintype.card_prod, Fintype.card_bool]
  rw [show ((2 * 2 : ℕ) : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ by
    rw [show ((2 * 2 : ℕ) : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]]
  cases v <;> cases r <;> simp

private lemma pmf_bind_map_prod_apply {A B : Type*} (p : PMF A) (q : PMF B) (a : A) (b : B) :
    (p.bind fun x ↦ q.map fun y ↦ (x, y)) (a, b) = p a * q b := by
  classical
  rw [PMF.bind_apply, tsum_eq_single a]
  · conv_lhs =>
      arg 2
      rw [PMF.map_apply, tsum_eq_single b (fun b' hb' ↦ by simp [hb'.symm])]
    simp
  · intro a' ha'
    have hz : (q.map fun y ↦ (a', y)) (a, b) = 0 := by
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr]
      intro y
      simp only [ite_eq_right_iff, Prod.mk.injEq]
      rintro ⟨rfl, _⟩
      exact False.elim (ha' rfl)
    rw [hz, mul_zero]

private lemma bayesPosterior_pure_zero {B : Type*} (K : Fin 64 → PMF B) (b : B)
    (hK : (K 0 b).toReal ≠ 0) :
    bayesPosterior (PMF.pure (0 : Fin 64)) K b = PMF.pure 0 := by
  have hden : (∑ u : Fin 64, (PMF.pure (0 : Fin 64) u).toReal * (K u b).toReal) =
      (K 0 b).toReal := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro u _ hu; simp [hu]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hden_ne : (∑ u : Fin 64, (PMF.pure (0 : Fin 64) u).toReal * (K u b).toReal) ≠ 0 := by
    rw [hden]; exact hK
  ext yh
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [toReal_bayesPosterior_apply _ _ _ hden_ne yh, hden]
  by_cases hyh : yh = 0
  · subst hyh; simp [div_self hK]
  · simp [hyh]

private def nonvacPS : PMF (Fin 64 × Fin 64 × Bool) :=
  (PMF.uniformFintype Bool).map fun v ↦ (0, 0, v)

private def nonvacPR : PMF (Fin 64) :=
  (PMF.uniformFintype Bool).map fun r ↦ if r then 1 else 0

private def nonvacPu : CFScheme (Fin 64 × Fin 64 × Bool) (Fin 64) (Fin 64) (Fin 64) where
  inputPMF := nonvacPS.bind fun xs ↦ nonvacPR.map fun xr ↦ (xs, xr)
  revComp := fun _ _ ↦ PMF.pure 0
  compPrior := fun _ ↦ PMF.pure 0

private def nonvacPhiCF :
    Bool × Bool → (Fin 64 × Fin 64 × Bool) × Fin 64 × Fin 64 × Fin 64 × (Option (Fin 64) × Bool)
  | ⟨v, r⟩ => ((0, 0, v), if r then 1 else 0, 0, 0, (if r then none else some 0, v))

private lemma nonvacPu_inputPMF_eq :
    nonvacPu.inputPMF = (PMF.uniformFintype (Bool × Bool)).map
      (fun p : Bool × Bool ↦ ((0, 0, p.1), if p.2 then 1 else 0)) := by
  dsimp only [nonvacPu, nonvacPS, nonvacPR]
  rw [PMF.bind_map, uniformFintype_bool_prod, PMF.map_bind]
  simp_rw [PMF.map_comp]
  rfl

private lemma sum_single_le {A : Type*} [Fintype A] (f : A → ℝ) (hf : ∀ a, 0 ≤ f a) (a : A) :
    f a ≤ ∑ x : A, f x :=
  Finset.single_le_sum (fun x _ ↦ hf x) (Finset.mem_univ a)

private lemma nonvacPu_forJointPMF :
    forJointPMF (coherentSwitchChannel 64) nonvacPu =
      (PMF.uniformFintype (Bool × Bool)).map nonvacPhiCF := by
  rw [forJointPMF_def, nonvacPu_inputPMF_eq, PMF.bind_map]
  refine (congr_arg (PMF.bind (PMF.uniformFintype (Bool × Bool)))
      (funext fun ⟨v, r⟩ ↦ ?_)).trans
    (PMF.bind_pure_comp nonvacPhiCF (PMF.uniformFintype (Bool × Bool)))
  dsimp only [Function.comp_def]
  rw [coherentSwitchChannel_apply, PMF.pure_bind]
  have hin_val : ∀ xs xr, nonvacPu.inputPMF (xs, xr) = nonvacPS xs * nonvacPR xr :=
    fun xs xr ↦ pmf_bind_map_prod_apply nonvacPS nonvacPR xs xr
  have hxr_ne : (∑ xs : Fin 64 × Fin 64 × Bool,
      (nonvacPu.inputPMF (xs, if r then 1 else 0)).toReal) ≠ 0 := by
    simp_rw [hin_val, ENNReal.toReal_mul, ← Finset.sum_mul, nonvacPS.sum_toReal_eq_one, one_mul]
    have hpR_pos : 0 < (nonvacPR (if r then 1 else 0)).toReal := by
      simp only [nonvacPR, PMF.map_apply, tsum_fintype, Fintype.sum_bool, PMF.uniformFintype_apply,
        Fintype.card_bool]
      cases r <;> simp
    exact hpR_pos.ne'
  have hmarg_pos :
      0 < (relayMarginalRelayChannel (coherentSwitchChannel 64) nonvacPu
        (if r then 1 else 0) 0).toReal := by
    rw [relayMarginalRelayChannel_apply (coherentSwitchChannel 64) nonvacPu
      (if r then 1 else 0) hxr_ne 0]
    refine div_pos ?_
      (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) hxr_ne.symm)
    have hterm_pos : 0 < (nonvacPu.inputPMF ((0, 0, true), if r then 1 else 0)).toReal *
        (coherentSwitchChannel 64 (0, 0, true) (if r then 1 else 0)
          (0, (if r then none else some (0 : Fin 64), true))).toReal := by
      rw [hin_val, ENNReal.toReal_mul]
      have hpS_pos : 0 < (nonvacPS (0, 0, true)).toReal := by
        simp only [nonvacPS, PMF.map_apply, tsum_fintype, Fintype.sum_bool,
          PMF.uniformFintype_apply, Fintype.card_bool]
        simp [ENNReal.toReal_inv]
      have hpR_pos : 0 < (nonvacPR (if r then 1 else 0)).toReal := by
        simp only [nonvacPR, PMF.map_apply, tsum_fintype, Fintype.sum_bool,
          PMF.uniformFintype_apply, Fintype.card_bool]
        cases r <;> simp
      have hW_pos : 0 < (coherentSwitchChannel 64 (0, 0, true) (if r then 1 else 0)
          (0, (if r then none else some (0 : Fin 64), true))).toReal := by
        cases r <;> simp
      positivity
    let g : (Fin 64 × Fin 64 × Bool) → (Option (Fin 64) × Bool) → ℝ := fun xs yd ↦
      (nonvacPu.inputPMF (xs, if r then 1 else 0)).toReal *
        (coherentSwitchChannel 64 xs (if r then 1 else 0) (0, yd)).toReal
    have hg0 : ∀ xs yd, 0 ≤ g xs yd :=
      fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    have hle1 : g (0, 0, true) (if r then none else some 0, true) ≤
        ∑ yd : Option (Fin 64) × Bool, g (0, 0, true) yd :=
      sum_single_le (g (0, 0, true)) (hg0 _) _
    have hle2 : (∑ yd : Option (Fin 64) × Bool, g (0, 0, true) yd) ≤
        ∑ xs : Fin 64 × Fin 64 × Bool, ∑ yd : Option (Fin 64) × Bool, g xs yd :=
      sum_single_le (fun xs ↦ ∑ yd : Option (Fin 64) × Bool, g xs yd)
        (fun xs ↦ Finset.sum_nonneg fun yd _ ↦ hg0 xs yd) (0, 0, true)
    exact (hterm_pos.trans_le hle1).trans_le hle2
  have hpost0 : bayesPosterior (nonvacPu.compPrior (if r then 1 else 0))
      (fun _ ↦ relayMarginalRelayChannel (coherentSwitchChannel 64) nonvacPu
        (if r then 1 else 0)) 0 = PMF.pure 0 :=
    bayesPosterior_pure_zero _ 0 hmarg_pos.ne'
  rw [hpost0, PMF.pure_map]
  cases r <;> simp [nonvacPhiCF]

/-- Standing-hypothesis non-vacuity witness for the Theorem 4 counterexample: on
`coherentSwitchChannel 64`, all four alphabets have cardinality at least `2`, both `IndFeasible` and
`CorFeasible` are inhabited with strictly positive single-letter rates, `decodeForwardRate` is
strictly positive, and `7 ≤ relayCapacity`. -/
theorem coherentSwitchChannel_nonvacuous :
    let W := coherentSwitchChannel 64
    2 ≤ Fintype.card (Fin 64 × Fin 64 × Bool) ∧
    2 ≤ Fintype.card (Fin 64) ∧
    2 ≤ Fintype.card (Option (Fin 64) × Bool) ∧
    0 < decodeForwardRate W ∧
    ((∃ P_u : CFScheme (Fin 64 × Fin 64 × Bool) (Fin 64) (Fin 64) (Fin 64),
        IndFeasible W P_u) ∧ 0 < uncoordinatedCFRate W) ∧
    ((∃ P_c : CFScheme (Fin 64 × Fin 64 × Bool) (Fin 64) (Fin 64) (Fin 64),
        CorFeasible W P_c) ∧ 0 < coordinatedCFRate W) ∧
    7 ≤ relayCapacity W := by
  classical
  intro W
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · -- `0 < decodeForwardRate W`
    let p_df : PMF ((Fin 64 × Fin 64 × Bool) × Fin 64) :=
      (PMF.uniformFintype Bool).map fun b ↦ ((0, if b then 1 else 0, b), 0)
    let φ_df : Bool → (Fin 64 × Fin 64 × Bool) × Fin 64 × Fin 64 × (Option (Fin 64) × Bool) :=
      fun b ↦ ((0, if b then 1 else 0, b), 0, (if b then 1 else 0), (some 0, b))
    have hJ_df : relayJointPMF W p_df = (PMF.uniformFintype Bool).map φ_df := by
      rw [relayJointPMF_def]
      dsimp only [p_df, W]
      rw [PMF.bind_map]
      simp only [Function.comp_def, coherentSwitchChannel_apply, PMF.pure_map]
      exact PMF.bind_pure_comp φ_df (PMF.uniformFintype Bool)
    have hmi1 : 0 < pmfCondMutualInfo (relayJointPMF W p_df) (fun z ↦ z.1) (fun z ↦ z.2.2.1)
        (fun z ↦ z.2.1) := by
      rw [hJ_df, pmfCondMutualInfo_map]
      refine pmfCondMutualInfo_pos_of_witness (PMF.uniformFintype Bool) _ _ _ (0, 1, true) 1 0 ?_
      have hne10 : (0 : Fin 64) ≠ 1 := by decide
      simp [φ_df, PMF.uniformFintype_apply, hne10]
    have hmi2 : 0 < pmfPairMutualInfo (relayJointPMF W p_df) (fun z ↦ (z.1, z.2.1))
        (fun z ↦ z.2.2.2) := by
      rw [pmfPairMutualInfo_def, hJ_df, pmfCondMutualInfo_map]
      refine pmfCondMutualInfo_pos_of_witness (PMF.uniformFintype Bool) _ _ _ ((0, 1, true), 0)
        (some 0, true) () ?_
      simp [φ_df, PMF.uniformFintype_apply]
    have hbdd : BddAbove {r : ℝ | ∃ p : PMF ((Fin 64 × Fin 64 × Bool) × Fin 64),
        r = min (pmfCondMutualInfo (relayJointPMF W p) (fun z ↦ z.1) (fun z ↦ z.2.2.1)
          (fun z ↦ z.2.1))
          (pmfPairMutualInfo (relayJointPMF W p) (fun z ↦ (z.1, z.2.1))
            (fun z ↦ z.2.2.2))} := by
      refine ⟨Real.logb 2 (Fintype.card (Fin 64 × Fin 64 × Bool)), ?_⟩
      rintro r ⟨p, rfl⟩
      refine (min_le_left _ _).trans ?_
      rw [pmfCondMutualInfo_eq_sub]
      linarith [pmfCondEntropy_le_logb_card (relayJointPMF W p) (fun z ↦ z.1) (fun z ↦ z.2.1),
        pmfCondEntropy_nonneg (relayJointPMF W p) (fun z ↦ z.1)
          (fun z ↦ (z.2.2.1, z.2.1))]
    rw [decodeForwardRate_def]
    exact (lt_min hmi1 hmi2).trans_le (le_csSup hbdd ⟨p_df, rfl⟩)
  · -- `IndFeasible` inhabited & `0 < uncoordinatedCFRate W`
    have hcf_u : cfJointPMF W nonvacPu = (PMF.uniformFintype (Bool × Bool)).map nonvacPhiCF := by
      rw [cfJointPMF_def]
      dsimp only [W]
      rw [nonvacPu_inputPMF_eq, PMF.bind_map]
      refine (congr_arg (PMF.bind (PMF.uniformFintype (Bool × Bool)))
          (funext fun ⟨v, r⟩ ↦ ?_)).trans
        (PMF.bind_pure_comp nonvacPhiCF (PMF.uniformFintype (Bool × Bool)))
      dsimp only [Function.comp_def]
      rw [coherentSwitchChannel_apply, PMF.pure_bind]
      have hpost0 : bayesPosterior (nonvacPu.compPrior (if r then 1 else 0))
          (fun yh ↦ nonvacPu.revComp yh (if r then 1 else 0)) 0 = PMF.pure 0 :=
        bayesPosterior_pure_zero _ 0 (by simp [nonvacPu])
      rw [hpost0, PMF.pure_map]
      cases r <;> simp [nonvacPhiCF]
    have hfor_u : forJointPMF W nonvacPu =
        (PMF.uniformFintype (Bool × Bool)).map nonvacPhiCF := nonvacPu_forJointPMF
    have hind_u : IsIndScheme nonvacPu := by
      rw [isIndScheme_def]
      have h1 : nonvacPu.inputPMF.map Prod.fst = nonvacPS := by
        dsimp only [nonvacPu]
        rw [PMF.map_bind]
        simp_rw [PMF.map_comp]
        have hconst : ∀ xs : Fin 64 × Fin 64 × Bool,
            PMF.map (Prod.fst ∘ fun xr ↦ (xs, xr)) nonvacPR = PMF.pure xs := fun xs ↦ by
          change PMF.map (Function.const _ xs) nonvacPR = PMF.pure xs
          exact PMF.map_const nonvacPR xs
        simp_rw [hconst]
        exact PMF.bind_pure nonvacPS
      have h2 : nonvacPu.inputPMF.map Prod.snd = nonvacPR := by
        dsimp only [nonvacPu]
        rw [PMF.map_bind]
        simp_rw [PMF.map_comp]
        have hconst : ∀ xs : Fin 64 × Fin 64 × Bool,
            PMF.map (Prod.snd ∘ fun xr ↦ (xs, xr)) nonvacPR = nonvacPR := fun xs ↦ by
          change PMF.map id nonvacPR = nonvacPR; exact PMF.map_id nonvacPR
        simp_rw [hconst]
        exact PMF.bind_const nonvacPS nonvacPR
      rw [h1, h2]
      rfl
    have hmi_lt : pmfCondMutualInfo (cfJointPMF W nonvacPu) (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2.1)
          (fun z ↦ z.2.1) <
        pmfPairMutualInfo (cfJointPMF W nonvacPu) (fun z ↦ z.2.1) (fun z ↦ z.2.2.2.2) := by
      have hlhs0 : pmfCondMutualInfo (cfJointPMF W nonvacPu) (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2.1)
          (fun z ↦ z.2.1) = 0 := by
        rw [hcf_u, pmfCondMutualInfo_map]
        exact pmfCondMutualInfo_const_left _ (0 : Fin 64) _ _
      rw [hlhs0, pmfPairMutualInfo_def, hcf_u, pmfCondMutualInfo_map]
      refine pmfCondMutualInfo_pos_of_witness (PMF.uniformFintype (Bool × Bool)) _ _ _
        1 (none, true) () ?_
      have hne01 : (0 : Fin 64) ≠ 1 := by decide
      simp [Fintype.sum_prod_type, nonvacPhiCF, PMF.uniformFintype_apply, hne01]
      norm_num
    have hfeas_u : IndFeasible W nonvacPu := ⟨hind_u, by rw [hfor_u, hcf_u], hmi_lt⟩
    have hobj_u : 0 < pmfCondMutualInfo (cfJointPMF W nonvacPu) (fun z ↦ z.1)
        (fun z ↦ (z.2.2.1, z.2.2.2.2)) (fun z ↦ z.2.1) := by
      rw [hcf_u, pmfCondMutualInfo_map]
      refine pmfCondMutualInfo_pos_of_witness (PMF.uniformFintype (Bool × Bool)) _ _ _
        (0, 0, true) (0, (some 0, true)) 0 ?_
      have hne10 : (1 : Fin 64) ≠ 0 := by decide
      simp [Fintype.sum_prod_type, nonvacPhiCF, PMF.uniformFintype_apply, hne10]
    have hbdd_u : BddAbove {r : ℝ | ∃ P : CFScheme (Fin 64 × Fin 64 × Bool) (Fin 64) (Fin 64)
        (Fin 64), IndFeasible W P ∧
        r = pmfCondMutualInfo (cfJointPMF W P) (fun z ↦ z.1) (fun z ↦ (z.2.2.1, z.2.2.2.2))
          (fun z ↦ z.2.1)} := by
      refine ⟨Real.logb 2 (Fintype.card (Fin 64 × Fin 64 × Bool)), ?_⟩
      rintro r ⟨P, _, rfl⟩
      rw [pmfCondMutualInfo_eq_sub]
      linarith [pmfCondEntropy_le_logb_card (cfJointPMF W P) (fun z ↦ z.1) (fun z ↦ z.2.1),
        pmfCondEntropy_nonneg (cfJointPMF W P) (fun z ↦ z.1)
          (fun z ↦ ((z.2.2.1, z.2.2.2.2), z.2.1))]
    refine ⟨⟨nonvacPu, hfeas_u⟩, ?_⟩
    rw [uncoordinatedCFRate_def]
    exact hobj_u.trans_le (le_csSup hbdd_u ⟨nonvacPu, hfeas_u, rfl⟩)
  · -- `CorFeasible` inhabited & `0 < coordinatedCFRate W`
    let P_c : CFScheme (Fin 64 × Fin 64 × Bool) (Fin 64) (Fin 64) (Fin 64) :=
      { inputPMF := nonvacPu.inputPMF
        revComp := fun _ xr ↦ relayMarginalRelayChannel W nonvacPu xr
        compPrior := fun _ ↦ PMF.pure 0 }
    have hfor_c : forJointPMF W P_c = (PMF.uniformFintype (Bool × Bool)).map nonvacPhiCF := by
      have heq_for : forJointPMF W P_c = forJointPMF W nonvacPu := rfl
      rw [heq_for]
      exact nonvacPu_forJointPMF
    have hcor_c : IsCorScheme W P_c := fun _ _ _ ↦ rfl
    have hmi_lt : pmfCondMutualInfo (forJointPMF W P_c) (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2.1)
          (fun z ↦ z.2.1) <
        pmfPairMutualInfo (forJointPMF W P_c) (fun z ↦ (z.2.2.1, z.2.1)) (fun z ↦ z.2.2.2.2) := by
      rw [forJointPMF_condMutualInfo_yhat_yr_eq_zero, pmfPairMutualInfo_def, hfor_c,
        pmfCondMutualInfo_map]
      refine pmfCondMutualInfo_pos_of_witness (PMF.uniformFintype (Bool × Bool)) _ _ _
        (0, 1) (none, true) () ?_
      have hne01 : (0 : Fin 64) ≠ 1 := by decide
      simp [Fintype.sum_prod_type, nonvacPhiCF, PMF.uniformFintype_apply, hne01]
      norm_num
    have hfeas_c : CorFeasible W P_c := ⟨hcor_c, hmi_lt⟩
    have hobj_c : 0 < pmfCondMutualInfo (forJointPMF W P_c) (fun z ↦ z.1)
        (fun z ↦ (z.2.2.1, z.2.2.2.2)) (fun z ↦ z.2.1) := by
      rw [hfor_c, pmfCondMutualInfo_map]
      refine pmfCondMutualInfo_pos_of_witness (PMF.uniformFintype (Bool × Bool)) _ _ _
        (0, 0, true) (0, (some 0, true)) 0 ?_
      have hne10 : (1 : Fin 64) ≠ 0 := by decide
      simp [Fintype.sum_prod_type, nonvacPhiCF, PMF.uniformFintype_apply, hne10]
    have hbdd_c : BddAbove {r : ℝ | ∃ P : CFScheme (Fin 64 × Fin 64 × Bool) (Fin 64) (Fin 64)
        (Fin 64), CorFeasible W P ∧
        r = pmfCondMutualInfo (forJointPMF W P) (fun z ↦ z.1) (fun z ↦ (z.2.2.1, z.2.2.2.2))
          (fun z ↦ z.2.1)} := by
      refine ⟨Real.logb 2 (Fintype.card (Fin 64 × Fin 64 × Bool)), ?_⟩
      rintro r ⟨P, _, rfl⟩
      rw [pmfCondMutualInfo_eq_sub]
      linarith [pmfCondEntropy_le_logb_card (forJointPMF W P) (fun z ↦ z.1) (fun z ↦ z.2.1),
        pmfCondEntropy_nonneg (forJointPMF W P) (fun z ↦ z.1)
          (fun z ↦ ((z.2.2.1, z.2.2.2.2), z.2.1))]
    refine ⟨⟨P_c, hfeas_c⟩, ?_⟩
    rw [coordinatedCFRate_def]
    exact hobj_c.trans_le (le_csSup hbdd_c ⟨P_c, hfeas_c, rfl⟩)
  · have h := log_two_coh_add_one_le_relayCapacity (k := 64) (by norm_num)
    rw [show ((64 : ℕ) : ℝ) = 64 by norm_num, logb_two_sixtyFour] at h
    linarith

end TheoremFourRefutation

/-! ### Section 5 outer-bound step refutations (`themainargumenttake2.tex:199,210,228-251`) -/

section SectionFiveRefutations

/-- Joint distribution of `themainargumenttake2.tex` eq. (210):
`p(x_s, x_r, \hat{y}_r, y_r) = p(y_r | \hat{y}_r, x_r) p(\hat{y}_r | x_r) p(x_s, x_r)`. -/
@[expose] def eq210JointPMF {X_s X_r Y_r Y_hat : Type*} (P : CFScheme X_s X_r Y_r Y_hat) :
    PMF (X_s × X_r × Y_hat × Y_r) :=
  P.inputPMF.bind fun ⟨xs, xr⟩ ↦
    (P.compPrior xr).bind fun yhat ↦
      (P.revComp yhat xr).map fun yr ↦ (xs, xr, yhat, yr)

/-- Definitional unfolding of `eq210JointPMF`. -/
lemma eq210JointPMF_def {X_s X_r Y_r Y_hat : Type*} (P : CFScheme X_s X_r Y_r Y_hat) :
    eq210JointPMF P = P.inputPMF.bind fun ⟨xs, xr⟩ ↦
      (P.compPrior xr).bind fun yhat ↦
        (P.revComp yhat xr).map fun yr ↦ (xs, xr, yhat, yr) := rfl

/-- Pointwise evaluation of `eq210JointPMF`. -/
@[simp, grind =]
theorem eq210JointPMF_apply {X_s X_r Y_r Y_hat : Type*} (P : CFScheme X_s X_r Y_r Y_hat)
    (xs : X_s) (xr : X_r) (yhat : Y_hat) (yr : Y_r) :
    eq210JointPMF P (xs, xr, yhat, yr) =
      P.inputPMF (xs, xr) * P.compPrior xr yhat * P.revComp yhat xr yr := by
  classical
  rw [eq210JointPMF_def, PMF.bind_apply, tsum_eq_single (xs, xr)]
  · rw [PMF.bind_apply, tsum_eq_single yhat]
    · rw [PMF.map_apply, tsum_eq_single yr]
      · simp [mul_assoc]
      · intro yr' hyr'; simp [hyr'.symm]
    · intro yh' hyh'
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
      intro yr'
      simp only [ite_eq_right_iff, Prod.mk.injEq]
      rintro ⟨_, _, rfl, _⟩
      exact False.elim (hyh' rfl)
  · rintro ⟨xs', xr'⟩ hx'
    rw [PMF.bind_apply, tsum_eq_zero_iff.mpr, mul_zero]
    intro yh'
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
    intro yr'
    simp only [ite_eq_right_iff, Prod.mk.injEq]
    rintro ⟨rfl, rfl, _, _⟩
    exact False.elim (hx' rfl)

/-- Under the eq. (210) distribution `eq210JointPMF P`, the Markov chain
`X_s — X_r — (Y_r, \hat{Y}_r)` holds automatically, forcing `I(X_s ; Y_r, \hat{Y}_r | X_r) = 0`. -/
theorem eq210JointPMF_condMutualInfo_eq_zero {X_s X_r Y_r Y_hat : Type*}
    [Fintype X_s] [Fintype X_r] [Fintype Y_r] [Fintype Y_hat]
    (P : CFScheme X_s X_r Y_r Y_hat) :
    pmfCondMutualInfo (eq210JointPMF P) (fun z ↦ z.1) (fun z ↦ (z.2.2.2, z.2.2.1))
      (fun z ↦ z.2.1) = 0 := by
  classical
  refine pmfCondMutualInfo_eq_zero_of_indep _ _ _ _ fun xs ⟨yr, yh⟩ xr ↦ ?_
  let A : ℝ := (P.inputPMF (xs, xr)).toReal
  let B : ℝ := (P.compPrior xr yh).toReal * (P.revComp yh xr yr).toReal
  let S : ℝ := ∑ xs' : X_s, (P.inputPMF (xs', xr)).toReal
  have h1 : (∑ z : X_s × X_r × Y_hat × Y_r,
      if z.1 = xs ∧ (z.2.2.2, z.2.2.1) = (yr, yh) ∧ z.2.1 = xr
      then (eq210JointPMF P z).toReal else 0) = A * B := by
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single xs (fun xs' _ hxs' ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hxs']) (by simp)]
    rw [Finset.sum_eq_single xr (fun xr' _ hxr' ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ by simp [hxr']) (by simp)]
    rw [Finset.sum_eq_single yh (fun yh' _ hyh' ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hyh'])
      (by simp)]
    rw [Finset.sum_eq_single yr (fun yr' _ hyr' ↦ by simp [hyr']) (by simp)]
    simp [eq210JointPMF_apply, ENNReal.toReal_mul, A, B, mul_assoc]
  have h2 : (∑ z : X_s × X_r × Y_hat × Y_r,
      if z.2.1 = xr then (eq210JointPMF P z).toReal else 0) = S := by
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    rw [Finset.sum_eq_single xr (fun xr' _ hxr' ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hxr']) (by simp)]
    simp only [↓reduceIte, eq210JointPMF_apply, ENNReal.toReal_mul, S]
    refine Finset.sum_congr rfl fun xs' _ ↦ ?_
    have hyr : ∀ yh' : Y_hat, (∑ yr' : Y_r, (P.inputPMF (xs', xr)).toReal *
        (P.compPrior xr yh').toReal * (P.revComp yh' xr yr').toReal) =
        (P.inputPMF (xs', xr)).toReal * (P.compPrior xr yh').toReal := fun yh' ↦ by
      rw [← Finset.mul_sum, (P.revComp yh' xr).sum_toReal_eq_one, mul_one]
    simp_rw [hyr, ← Finset.mul_sum, (P.compPrior xr).sum_toReal_eq_one, mul_one]
  have h3 : (∑ z : X_s × X_r × Y_hat × Y_r,
      if z.1 = xs ∧ z.2.1 = xr then (eq210JointPMF P z).toReal else 0) = A := by
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single xs (fun xs' _ hxs' ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hxs']) (by simp)]
    rw [Finset.sum_eq_single xr (fun xr' _ hxr' ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ by simp [hxr']) (by simp)]
    simp only [and_self, ↓reduceIte, eq210JointPMF_apply, ENNReal.toReal_mul, A]
    have hyr : ∀ yh' : Y_hat, (∑ yr' : Y_r, (P.inputPMF (xs, xr)).toReal *
        (P.compPrior xr yh').toReal * (P.revComp yh' xr yr').toReal) =
        (P.inputPMF (xs, xr)).toReal * (P.compPrior xr yh').toReal := fun yh' ↦ by
      rw [← Finset.mul_sum, (P.revComp yh' xr).sum_toReal_eq_one, mul_one]
    simp_rw [hyr, ← Finset.mul_sum, (P.compPrior xr).sum_toReal_eq_one, mul_one]
  have h4 : (∑ z : X_s × X_r × Y_hat × Y_r,
      if (z.2.2.2, z.2.2.1) = (yr, yh) ∧ z.2.1 = xr
      then (eq210JointPMF P z).toReal else 0) = S * B := by
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    rw [Finset.sum_eq_single xr (fun xr' _ hxr' ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hxr']) (by simp)]
    refine (Finset.sum_congr rfl fun xs' _ ↦ ?_).trans (Finset.sum_mul ..).symm
    rw [Finset.sum_eq_single yh (fun yh' _ hyh' ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hyh'])
      (by simp)]
    rw [Finset.sum_eq_single yr (fun yr' _ hyr' ↦ by simp [hyr']) (by simp)]
    simp [eq210JointPMF_apply, ENNReal.toReal_mul, B, mul_assoc]
  rw [h1, h2, h3, h4]
  ring

/-- **Section 5 eq. (210) counterexample (`themainargumenttake2.tex:210`)**: on the noiseless
relay channel `W xs _ := PMF.pure (xs, xs)` with uniform inputs, the true channel joint law gives
`0 < I(X_s ; Y_r | X_r)`, whereas `eq210JointPMF P` forces `I(X_s ; Y_r, \hat{Y}_r | X_r) = 0`
for every choice of reverse compression channel `rev` and prior `prior`. -/
theorem exists_eq210_drops_sourceRelayDependence :
    ∃ (W : DiscreteRelayChannel Bool Bool Bool Bool) (p_in : PMF (Bool × Bool)),
      0 < pmfCondMutualInfo (relayJointPMF W p_in) (fun z ↦ z.1) (fun z ↦ z.2.2.1)
          (fun z ↦ z.2.1) ∧
        ∀ (rev : Bool → Bool → PMF Bool) (prior : Bool → PMF Bool),
          let P : CFScheme Bool Bool Bool Bool := ⟨p_in, rev, prior⟩
          pmfCondMutualInfo (eq210JointPMF P) (fun z ↦ z.1) (fun z ↦ (z.2.2.2, z.2.2.1))
            (fun z ↦ z.2.1) = 0 := by
  let W : DiscreteRelayChannel Bool Bool Bool Bool := fun xs _ ↦ PMF.pure (xs, xs)
  let p_in : PMF (Bool × Bool) := PMF.uniformFintype (Bool × Bool)
  refine ⟨W, p_in, ?_, fun rev prior ↦ eq210JointPMF_condMutualInfo_eq_zero ⟨p_in, rev, prior⟩⟩
  let φ : Bool × Bool → Bool × Bool × Bool × Bool := fun ⟨xs, xr⟩ ↦ (xs, xr, xs, xs)
  have hJ : relayJointPMF W p_in = p_in.map φ := by
    rw [relayJointPMF_def]
    dsimp only [W]
    simp_rw [PMF.pure_map]
    exact PMF.bind_pure_comp φ p_in
  rw [hJ, pmfCondMutualInfo_map]
  refine pmfCondMutualInfo_pos_of_witness p_in _ _ _ true true true ?_
  simp [Fintype.sum_prod_type, φ, p_in, PMF.uniformFintype_apply]

/-- **Section 5 deterministic-map / Markov-orbit failure (`themainargumenttake2.tex:199,228-251`)**:
on the binary symmetric-output channel (`typeOutputEntropy = 1`), for every even blocklength
`n = 2 * m` (`1 ≤ m`), the alternating sequence `y₀` lies in `sharpMarginalTypicalSet` (and
every `marginalTypicalSet _ hn ε _`), yet the deterministic compression map `fHat := fun _ ↦ y₀`
lands inside `sharpMarginalTypicalSet` while having image cardinality `1 < 4 ≤ 2 ^ (n * H)` and
assigning pushforward mass `1` on `{y₀}` rather than `2 ^ (-(n * H)) ≤ 1 / 4`. -/
theorem exists_detCompressionMap_markovOrbit_concentration_failure :
    let W : DiscreteChannel Unit Bool := fun _ ↦ PMF.uniformFintype Bool
    ∀ (m : ℕ) (hm : 1 ≤ m),
      let n : ℕ := 2 * m
      have hn : 0 < n := Nat.mul_pos (by decide) hm
      let x : Fin n → Unit := fun _ ↦ ()
      ∃ (y₀ : Fin n → Bool) (fHat : (Fin n → Bool) → (Fin n → Bool)),
        (∀ {ε : ℝ}, 0 < ε → y₀ ∈ marginalTypicalSet W hn ε x) ∧
        y₀ ∈ sharpMarginalTypicalSet W hn x ∧
        typeOutputEntropy W hn x = 1 ∧
        (∀ y : Fin n → Bool, fHat y ∈ sharpMarginalTypicalSet W hn x) ∧
        (Finset.univ.image fHat).card = 1 ∧
        (4 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * typeOutputEntropy W hn x) ∧
        ((marginalSeqPMF W hn x).map fHat y₀).toReal = 1 ∧
        (2 : ℝ) ^ (-((n : ℝ) * typeOutputEntropy W hn x)) ≤ 1 / 4 := by
  intro W m hm n hn x
  let y₀ : Fin n → Bool := fun i ↦ decide (Even i.1)
  let fHat : (Fin n → Bool) → (Fin n → Bool) := fun _ ↦ y₀
  have hcnt_true : symbolCount true y₀ = m := by
    rw [symbolCount_def, ← Finset.card_fin m]
    refine Finset.card_bij (t := (Finset.univ : Finset (Fin m)))
      (fun (i : Fin n) _ ↦ ⟨i.1 / 2, by dsimp [n] at *; omega⟩) ?_ ?_ ?_
    · intro i _; exact Finset.mem_univ _
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, y₀, decide_eq_true_eq] at hi₁ hi₂
      rcases hi₁ with ⟨k₁, hk₁⟩
      rcases hi₂ with ⟨k₂, hk₂⟩
      have hdiv : i₁.1 / 2 = i₂.1 / 2 := congrArg Fin.val heq
      exact Fin.ext (by omega)
    · intro j _
      refine ⟨⟨2 * j.1, by dsimp [n] at *; omega⟩, ?_, Fin.ext (by simp)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, y₀, decide_eq_true_eq]
      exact ⟨j.1, by omega⟩
  have hcnt_false : symbolCount false y₀ = m := by
    have hsum := sum_symbolCount_eq y₀
    rw [Fintype.sum_bool, hcnt_true] at hsum
    dsimp [n] at hsum
    omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hout_eq : ∀ b : Bool, (typeInducedOutputPMF W hn x b).toReal = 1 / 2 := fun b ↦ by
    have hcnt : symbolCount () x = n := by rw [symbolCount_def]; simp [x]
    rw [toReal_typeInducedOutputPMF_apply, Fintype.sum_unique, hcnt, div_self hn_pos.ne', one_mul]
    simp [W, PMF.uniformFintype_apply]
  have hmem : ∀ {ε : ℝ}, 0 < ε → y₀ ∈ marginalTypicalSet W hn ε x := fun {ε} hε ↦ by
    rw [mem_marginalTypicalSet_iff]
    intro b
    have hfreq : (symbolCount b y₀ : ℝ) / (n : ℝ) = 1 / 2 := by
      have hn_cast : (n : ℝ) = 2 * (m : ℝ) := by dsimp [n]; push_cast; rfl
      cases b
      · rw [hcnt_false, hn_cast]; field_simp
      · rw [hcnt_true, hn_cast]; field_simp
    rwa [hfreq, hout_eq b, sub_self, abs_zero]
  have hmem_sharp : y₀ ∈ sharpMarginalTypicalSet W hn x := hmem (sharpEps_pos n)
  have hH1 : typeOutputEntropy W hn x = 1 := by
    rw [typeOutputEntropy_def, pmfShannonEntropyReal_def, Fintype.sum_bool, hout_eq true,
      hout_eq false]
    dsimp only [Real.negMulLog_def]
    rw [one_div, Real.log_inv]
    ring_nf
    exact mul_inv_cancel₀ log_two_pos_disproof.ne'
  have himg_card : (Finset.univ.image fHat).card = 1 := by
    have himg : (Finset.univ : Finset (Fin n → Bool)).image fHat = {y₀} := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton, fHat]
      exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨y₀, h.symm⟩⟩
    rw [himg, Finset.card_singleton]
  have hpush1 : ((marginalSeqPMF W hn x).map fHat y₀).toReal = 1 := by
    have hmap : (marginalSeqPMF W hn x).map fHat = PMF.pure y₀ := by
      change (marginalSeqPMF W hn x).map (Function.const (Fin n → Bool) y₀) = PMF.pure y₀
      exact PMF.map_const _ _
    simp [hmap]
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by dsimp [n]; omega)
  have hpow_ge : (4 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * typeOutputEntropy W hn x) := by
    rw [hH1, mul_one, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hn2
  have hpow_le : (2 : ℝ) ^ (-((n : ℝ) * typeOutputEntropy W hn x)) ≤ 1 / 4 := by
    rw [hH1, mul_one, show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℝ) by norm_num]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  exact ⟨y₀, fHat, @hmem, hmem_sharp, hH1, fun _ ↦ hmem_sharp, himg_card, hpow_ge, hpush1, hpow_le⟩

end SectionFiveRefutations

end Papers.arxiv_2609_15709

end
