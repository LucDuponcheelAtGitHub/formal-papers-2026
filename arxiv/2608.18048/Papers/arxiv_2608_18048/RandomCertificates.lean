module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pravesh K. Kothari, Andrew D. Lin, "An
   Approximate Cauchy-Schwarz Inequality and Improved Bounds for Sherali-Adams Refutation of
   Semirandom CSPs", arXiv:2608.18048v1, https://arxiv.org/abs/2608.18048. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2608_18048.RandomSpecNorm
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Random Kikuchi Minimum Row $\ell_1$ Norm (Proposition A.2) and Lemma 3.7

This module proves Proposition A.2 and Lemma 3.7 of `arXiv:2608.18048v1` under standard Lean axioms.

## Main declarations

- `random_kikuchi_minRowL1Norm_whp`.
- `exists_random_spectral_certificate_whp`.
-/

public section
noncomputable section

namespace Papers.arxiv_2608_18048

open Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal NNReal Matrix.Norms.L2Operator

/-! ### 4. Proposition A.2: Minimum Row $\ell_1$ Norm of Random Kikuchi Matrix -/

private lemma rademacherMeasure_singleton_le_half (x : ℝ) :
    (TauCeti.Probability.rademacherMeasure {x}).toReal ≤ 1 / 2 := by
  rw [TauCeti.Probability.rademacherMeasure_eq]
  simp only [add_apply, smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
    Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply]
  by_cases h1 : (-1 : ℝ) = x <;> by_cases h2 : (1 : ℝ) = x
  · linarith
  · subst h1; simp [h2]
  · subst h2; simp [h1]
  · simp [h1, h2]

/-- Conditional sign-cancellation bound on `Measure.pi rademacherMeasure`: given a fixed clause
set `H₀` and a row `u = (S₁, S₂)` with a clean set `I'` of good slices (each slice `j ∈ I'`
contributing a unique private clause `U_j = joinOddTuple u.1 (T₁ j) j` appearing in entry
`(T₁ j, T₂ j)` and in no other `(T₁ m, T₂ m)` for `m ∈ I' \ {j}`), the row $\ell_1$ norm is
at least `|I'| / 2 - (|I'| / 2 - n^{2δ} / 7)` w.h.p. -/
private lemma random_row_signs_lower_tail {n k : ℕ} (hk : Odd k)
    (H₀ : Finset (Fin k → Fin n)) (u : PairIdx n k) (I' : Finset (Fin n))
    (T₁ T₂ : Fin n → Fin ((k - 1) / 2) → Fin n)
    (hT_ne : ∀ j ∈ I', ¬ (u.1 = u.2 ∧ T₁ j = T₂ j))
    (hT_mem : ∀ j ∈ I', joinOddTuple u.1 (T₁ j) j ∈ H₀ ∧ joinOddTuple u.2 (T₂ j) j ∈ H₀)
    (hU_ne : ∀ j ∈ I', joinOddTuple u.1 (T₁ j) j ≠ joinOddTuple u.2 (T₂ j) j)
    (hT_disj_self : ∀ j ∈ I', T₁ j ≠ u.1 ∧ T₁ j ≠ u.2 ∧ T₂ j ≠ u.1 ∧ T₂ j ≠ u.2)
    (hT_disj_other : ∀ i ∈ I', ∀ j ∈ I', i ≠ j →
      T₁ i ≠ T₁ j ∧ T₁ i ≠ T₂ j ∧ T₂ i ≠ T₁ j ∧ T₂ i ≠ T₂ j)
    (t : ℝ) :
    (Measure.pi fun _ : Fin k → Fin n ↦ rademacherMeasure).real
      {s | rowL1Norm (kikuchiMatrix H₀ (fun U ↦ if U ∈ H₀ then s U else 0)) u ≤ t} ≤
      Real.exp (t / 4 - (7 / 64 : ℝ) * (I'.card : ℝ)) := by
  classical
  let μ_sgn : Measure ((Fin k → Fin n) → ℝ) := Measure.pi fun _ ↦ rademacherMeasure
  -- Private clauses `U_priv j := joinOddTuple u.1 (T₁ j) j` for `j ∈ I'`:
  let U_priv : Fin n → (Fin k → Fin n) := fun j ↦ joinOddTuple u.1 (T₁ j) j
  let privSet : Finset (Fin k → Fin n) := I'.image U_priv
  have hpriv_inj : Set.InjOn U_priv (I' : Set (Fin n)) := fun i _ j _ heq ↦ by
    have q := congrArg (joinOddTupleEquiv hk).symm heq
    simp only [U_priv, ← joinOddTupleEquiv_apply hk, Equiv.symm_apply_apply, Prod.mk.injEq] at q
    exact q.2.2
  -- Split `Fin k → Fin n` into `p_priv` and `¬ p_priv` via `MeasurableEquiv.piEquivPiSubtypeProd`:
  let p_priv : (Fin k → Fin n) → Prop := fun U ↦ U ∈ privSet
  let e_split : ((Fin k → Fin n) → ℝ) ≃ᵐ
      ({U // p_priv U} → ℝ) × ({U // ¬ p_priv U} → ℝ) :=
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ ℝ) p_priv
  let μ_in : Measure ({U // p_priv U} → ℝ) := Measure.pi fun _ ↦ rademacherMeasure
  let μ_out : Measure ({U // ¬ p_priv U} → ℝ) := Measure.pi fun _ ↦ rademacherMeasure
  have hmp : MeasurePreserving e_split μ_sgn (μ_in.prod μ_out) := by
    convert measurePreserving_piEquivPiSubtypeProd
      (fun _ : Fin k → Fin n ↦ rademacherMeasure) p_priv
  let merge : ({U // p_priv U} → ℝ) → ({U // ¬ p_priv U} → ℝ) → (Fin k → Fin n) → ℝ :=
    fun s_in s_out U ↦ if h : p_priv U then s_in ⟨U, h⟩ else s_out ⟨U, h⟩
  have hmerge_eq : ∀ s, merge (e_split s).1 (e_split s).2 = s := fun s ↦ funext fun U ↦ by
    dsimp only [merge, e_split, MeasurableEquiv.piEquivPiSubtypeProd]; split_ifs <;> rfl
  have hpriv_not_partner : ∀ j ∈ I', ¬ p_priv (joinOddTuple u.2 (T₂ j) j) := by
    intro j hj hmem
    obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hmem
    have q := congrArg (joinOddTupleEquiv hk).symm heq
    simp only [U_priv, ← joinOddTupleEquiv_apply hk, Equiv.symm_apply_apply, Prod.mk.injEq] at q
    have hij : i = j := q.2.2
    subst hij
    exact hU_ne i hi heq
  have hpriv_only_at_j : ∀ j ∈ I', ∀ i : Fin n,
      (p_priv (joinOddTuple u.1 (T₁ j) i) → i = j ∧ joinOddTuple u.1 (T₁ j) i = U_priv j) ∧
      (p_priv (joinOddTuple u.2 (T₂ j) i) → False) ∧
      (p_priv (joinOddTuple (T₁ j) u.1 i) → False) ∧
      (p_priv (joinOddTuple (T₂ j) u.2 i) → False) := by
    intro j hj i
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hm; obtain ⟨m, hmI, heq⟩ := Finset.mem_image.mp hm
      have q := congrArg (joinOddTupleEquiv hk).symm heq
      simp only [U_priv, ← joinOddTupleEquiv_apply hk, Equiv.symm_apply_apply, Prod.mk.injEq] at q
      by_cases hmj : m = j
      · subst hmj; exact ⟨q.2.2.symm, heq.symm⟩
      · exact ((hT_disj_other m hmI j hj hmj).1 q.2.1).elim
    · intro hm; obtain ⟨m, hmI, heq⟩ := Finset.mem_image.mp hm
      have q := congrArg (joinOddTupleEquiv hk).symm heq
      simp only [U_priv, ← joinOddTupleEquiv_apply hk, Equiv.symm_apply_apply, Prod.mk.injEq] at q
      by_cases hmj : m = j
      · subst hmj
        have hmi : m = i := q.2.2
        subst hmi; exact hU_ne m hmI heq
      · exact (hT_disj_other m hmI j hj hmj).2.1 q.2.1
    · intro hm; obtain ⟨m, hmI, heq⟩ := Finset.mem_image.mp hm
      have q := congrArg (joinOddTupleEquiv hk).symm heq
      simp only [U_priv, ← joinOddTupleEquiv_apply hk, Equiv.symm_apply_apply, Prod.mk.injEq] at q
      exact (hT_disj_self j hj).1 q.1.symm
    · intro hm; obtain ⟨m, hmI, heq⟩ := Finset.mem_image.mp hm
      have q := congrArg (joinOddTupleEquiv hk).symm heq
      simp only [U_priv, ← joinOddTupleEquiv_apply hk, Equiv.symm_apply_apply, Prod.mk.injEq] at q
      exact (hT_disj_self j hj).2.2.1 q.1.symm
  -- For a.e. `s_out`, every `s_out U ∈ {±1}` and `μ_in`-measure of bad `s_in` is `≤ exp(...)`:
  have hbad_meas : MeasurableSet
      {s : (Fin k → Fin n) →
        ℝ | rowL1Norm (kikuchiMatrix H₀ (fun U ↦ if U ∈ H₀ then s U else 0)) u ≤ t} := by
    have hmeas : Measurable (fun s : (Fin k → Fin n) → ℝ ↦
        rowL1Norm (kikuchiMatrix H₀ (fun U ↦ if U ∈ H₀ then s U else 0)) u) := by
      rw [show (fun s : (Fin k → Fin n) → ℝ ↦
            rowL1Norm (kikuchiMatrix H₀ (fun U ↦ if U ∈ H₀ then s U else 0)) u) =
          fun s ↦ ∑ v : PairIdx n k, |kikuchiMatrix H₀ (fun U ↦ if U ∈ H₀ then s U else 0) u v| from
        funext fun _ ↦ rowL1Norm_def _ u]
      refine Finset.measurable_fun_sum _ fun v _ ↦ continuous_abs.measurable.comp ?_
      simp_rw [kikuchiMatrix_apply]; split_ifs
      · exact measurable_const
      · refine Finset.measurable_fun_sum _ fun i _ ↦ Measurable.add ?_ ?_ <;> exact (by
          have hm : ∀ U, Measurable (fun s : (Fin k → Fin n) → ℝ ↦
              zeroExtendSigns H₀ (fun V ↦ if V ∈ H₀ then s V else 0) U) := fun U ↦ by
            by_cases hU : U ∈ H₀ <;> [simpa [zeroExtendSigns_def, hU] using measurable_pi_apply U;
              simp [hU]]
          exact (hm _).mul (hm _))
    exact measurableSet_le hmeas measurable_const
  -- Use `Measure.prod_apply_symm` on `e_split`:
  have hpre_meas : MeasurableSet (e_split.symm ⁻¹'
      {s | rowL1Norm (kikuchiMatrix H₀ (fun U ↦ if U ∈ H₀ then s U else 0)) u ≤ t}) :=
    hbad_meas.preimage e_split.symm.measurable
  rw [measureReal_def, ← hmp.symm.measure_preimage hbad_meas.nullMeasurableSet,
    Measure.prod_apply_symm hpre_meas]
  have hslice_ae : ∀ᵐ s_out ∂μ_out,
      μ_in ((fun s_in ↦ (s_in, s_out)) ⁻¹' (e_split.symm ⁻¹'
        {s | rowL1Norm (kikuchiMatrix H₀ (fun U ↦ if U ∈ H₀ then s U else 0)) u ≤ t})) ≤
      ENNReal.ofReal (Real.exp (t / 4 - (7 / 64 : ℝ) * (I'.card : ℝ))) := by
    have hlaw_out : ∀ U : {U // ¬ p_priv U},
        HasLaw (fun s_out : {U // ¬ p_priv U} → ℝ ↦ s_out U) rademacherMeasure μ_out :=
      fun U ↦ (measurePreserving_eval (fun _ ↦ rademacherMeasure) U).hasLaw
    filter_upwards [(Filter.eventually_all_finset (Finset.univ : Finset {U // ¬ p_priv U})).mpr
      fun U _ ↦ hasLaw_rademacher_ae_eq_one_or_neg_one (hlaw_out U)] with s_out hs_out
    have hlaw_in : ∀ U : {U // p_priv U},
        HasLaw (fun s_in : {U // p_priv U} → ℝ ↦ s_in U) rademacherMeasure μ_in :=
      fun U ↦ (measurePreserving_eval (fun _ ↦ rademacherMeasure) U).hasLaw
    have hind_in : iIndepFun (fun (U : {U // p_priv U}) (s_in : {U // p_priv U} →
      ℝ) ↦ s_in U) μ_in :=
      iIndepFun_pi (μ := fun _ ↦ rademacherMeasure) (X :=
        fun _ x ↦ x) (fun _ ↦ measurable_id.aemeasurable)
    let X : ↥I' → ({U // p_priv U} → ℝ) → ℝ := fun j s_in ↦
      if kikuchiMatrix H₀ (fun U ↦ if U ∈ H₀ then merge s_in s_out U else 0) u (T₁ j.1, T₂ j.1) ≠ 0
      then 1 else 0
    have hdecomp : ∀ j : ↥I', ∃ (c_j r_j : ℝ), (c_j = 1 ∨ c_j = -1) ∧
        ∀ s_in, kikuchiMatrix H₀ (fun U ↦ if U ∈ H₀ then merge s_in s_out U else 0) u (T₁ j.1,
          T₂ j.1) =
          c_j * s_in ⟨U_priv j.1, Finset.mem_image_of_mem _ j.2⟩ + r_j := fun j ↦ by
      let b_m : ({U // p_priv U} → ℝ) → (Fin k → Fin n) → ℝ :=
        fun s_in U ↦ if U ∈ H₀ then merge s_in s_out U else 0
      have hc_pm : s_out ⟨joinOddTuple u.2 (T₂ j.1) j.1, hpriv_not_partner j.1 j.2⟩ = 1 ∨
          s_out ⟨joinOddTuple u.2 (T₂ j.1) j.1, hpriv_not_partner j.1 j.2⟩ = -1 :=
        hs_out _ (Finset.mem_univ _)
      let s0 : {U // p_priv U} → ℝ := fun _ ↦ 0
      let r_j : ℝ := kikuchiMatrix H₀ (b_m s0) u (T₁ j.1, T₂ j.1)
      refine ⟨s_out ⟨joinOddTuple u.2 (T₂ j.1) j.1, hpriv_not_partner j.1 j.2⟩, r_j, hc_pm,
        fun s_in ↦ ?_⟩
      dsimp only [r_j]
      change kikuchiMatrix H₀ (b_m s_in) u (T₁ j.1, T₂ j.1) = _
      rw [kikuchiMatrix_apply, kikuchiMatrix_apply]
      simp only [hT_ne j.1 j.2, ↓reduceIte]
      have hterm_diff : ∀ i : Fin n,
          (zeroExtendSigns H₀ (b_m s_in) (joinOddTuple u.1 (T₁ j.1) i) *
              zeroExtendSigns H₀ (b_m s_in) (joinOddTuple u.2 (T₂ j.1) i) +
           zeroExtendSigns H₀ (b_m s_in) (joinOddTuple (T₁ j.1) u.1 i) *
              zeroExtendSigns H₀ (b_m s_in) (joinOddTuple (T₂ j.1) u.2 i)) =
          (zeroExtendSigns H₀ (b_m s0) (joinOddTuple u.1 (T₁ j.1) i) *
              zeroExtendSigns H₀ (b_m s0) (joinOddTuple u.2 (T₂ j.1) i) +
           zeroExtendSigns H₀ (b_m s0) (joinOddTuple (T₁ j.1) u.1 i) *
              zeroExtendSigns H₀ (b_m s0) (joinOddTuple (T₂ j.1) u.2 i)) +
          if i = j.1 then s_out ⟨joinOddTuple u.2 (T₂ j.1) j.1, hpriv_not_partner j.1 j.2⟩ *
            s_in ⟨U_priv j.1, Finset.mem_image_of_mem _ j.2⟩ else 0 := fun i ↦ by
        have hpo := hpriv_only_at_j j.1 j.2 i
        have h_out : ∀ U, ¬ p_priv U →
          zeroExtendSigns H₀ (b_m s_in) U = zeroExtendSigns H₀ (b_m s0) U :=
          fun U hU ↦ by simp [zeroExtendSigns_def, b_m, merge, hU]
        rw [h_out _ hpo.2.1, h_out _ hpo.2.2.1, h_out _ hpo.2.2.2]
        by_cases hij : i = j.1
        · subst hij
          have hm1 : joinOddTuple u.1 (T₁ j.1) j.1 ∈ H₀ := (hT_mem j.1 j.2).1
          have hm2 : joinOddTuple u.2 (T₂ j.1) j.1 ∈ H₀ := (hT_mem j.1 j.2).2
          have hp1 : p_priv (joinOddTuple u.1 (T₁ j.1) j.1) := Finset.mem_image_of_mem _ j.2
          have h01 : zeroExtendSigns H₀ (b_m s0) (joinOddTuple u.1 (T₁ j.1) j.1) = 0 := by
            simp [b_m, merge, hm1, hp1, s0]
          have hs1 : zeroExtendSigns H₀ (b_m s_in) (joinOddTuple u.1 (T₁ j.1) j.1) =
              s_in ⟨U_priv j.1, hp1⟩ := by
            simp [b_m, merge, hm1, hp1, U_priv]
          have hs2 : zeroExtendSigns H₀ (b_m s0) (joinOddTuple u.2 (T₂ j.1) j.1) =
              s_out ⟨joinOddTuple u.2 (T₂ j.1) j.1, hpriv_not_partner j.1 j.2⟩ := by
            simp [b_m, merge, hm2, hpriv_not_partner j.1 j.2]
          rw [h01, hs1, hs2]; simp; ring
        · have hnp : ¬ p_priv (joinOddTuple u.1 (T₁ j.1) i) := fun hm ↦ hij (hpo.1 hm).1
          rw [h_out _ hnp]; simp [hij]
      simp_rw [hterm_diff]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]; ring
    have hX_meas : ∀ j : ↥I', Measurable (X j) := fun j ↦ by
      obtain ⟨c_j, r_j, _, hfj⟩ := hdecomp j
      have heq : X j =
        fun s_in ↦ if c_j * s_in ⟨U_priv j.1, Finset.mem_image_of_mem _ j.2⟩ + r_j ≠
          0 then 1 else 0 :=
        funext fun s_in ↦ by dsimp only [X]; rw [hfj s_in]
      rw [heq]
      exact Measurable.ite (measurableSet_eq_fun
        ((measurable_const.mul (measurable_pi_apply _)).add measurable_const)
        measurable_const).compl measurable_const measurable_const
    have hX_ind : iIndepFun X μ_in := by
      let idx : ↥I' → {U // p_priv U} := fun j ↦ ⟨U_priv j.1, Finset.mem_image_of_mem _ j.2⟩
      have hidx_inj : Function.Injective idx := fun j₁ j₂ h ↦
        Subtype.ext (hpriv_inj j₁.2 j₂.2 (congrArg Subtype.val h))
      have hfun : ∀ j : ↥I', ∃ g : ℝ → ℝ, Measurable g ∧ ∀ s_in, X j s_in = g (s_in (idx j)) :=
        fun j ↦ by
        obtain ⟨c_j, r_j, _, hfj⟩ := hdecomp j
        refine ⟨fun z ↦ if c_j * z + r_j ≠ 0 then 1 else 0,
          Measurable.ite (measurableSet_eq_fun
            ((measurable_const.mul measurable_id).add measurable_const)
            measurable_const).compl measurable_const measurable_const,
              fun s_in ↦ by dsimp only [X]; rw [hfj s_in]⟩
      choose g hg_m hg_eq using hfun
      have h1 := (hind_in.precomp hidx_inj).comp g hg_m
      exact h1.congr fun j ↦ Filter.Eventually.of_forall fun s_in ↦ (hg_eq j s_in).symm
    have hX_mean : (1 / 2 : ℝ) * (I'.card : ℝ) ≤ ∑ j : ↥I', ∫ s_in, X j s_in ∂μ_in := by
      have hper : ∀ j : ↥I', (1 / 2 : ℝ) ≤ ∫ s_in, X j s_in ∂μ_in := fun j ↦ by
        obtain ⟨c_j, r_j, hc_pm, hfj⟩ := hdecomp j
        have hzero : μ_in.real {s_in : {U // p_priv U} → ℝ |
            c_j * s_in ⟨U_priv j.1, Finset.mem_image_of_mem _ j.2⟩ + r_j = 0} ≤ 1 / 2 := by
          have hset : {s_in : {U // p_priv U} → ℝ |
              c_j * s_in ⟨U_priv j.1, Finset.mem_image_of_mem _ j.2⟩ + r_j = 0} =
              {s_in : {U // p_priv U} → ℝ |
                s_in ⟨U_priv j.1, Finset.mem_image_of_mem _ j.2⟩ = -c_j * r_j} := by
            ext s_in; simp only [Set.mem_ofPred_eq]
            rcases hc_pm with rfl | rfl <;> constructor <;> intro h <;> linarith
          rw [hset]
          have hlaw := hlaw_in ⟨U_priv j.1, Finset.mem_image_of_mem _ j.2⟩
          rw [measureReal_def,
            show {s_in : {U // p_priv U} → ℝ | s_in ⟨U_priv j.1, _⟩ = -c_j * r_j} =
              (fun s_in : {U // p_priv U} → ℝ ↦ s_in ⟨U_priv j.1, _⟩) ⁻¹' {-c_j * r_j}
              from rfl,
            ← Measure.map_apply_of_aemeasurable hlaw.aemeasurable (measurableSet_singleton _),
            hlaw.map_eq]
          exact rademacherMeasure_singleton_le_half (-c_j * r_j)
        let S_nz : Set ({U // p_priv U} → ℝ) := {s_in | X j s_in = 1}
        have hS_m : MeasurableSet S_nz := hX_meas j (measurableSet_singleton 1)
        have hprob : μ_in.real S_nz + μ_in.real S_nzᶜ = 1 := by
          have h1 : μ_in S_nz + μ_in S_nzᶜ = 1 := by
            rw [← measure_union disjoint_compl_right hS_m.compl, Set.union_compl_self, measure_univ]
          have := congrArg ENNReal.toReal h1
          rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
            ENNReal.toReal_one] at this
        have hcompl : S_nzᶜ = {s_in : {U // p_priv U} → ℝ |
            c_j * s_in ⟨U_priv j.1, Finset.mem_image_of_mem _ j.2⟩ + r_j = 0} := by
          ext s_in; simp only [S_nz, X, hfj s_in, Set.mem_compl_iff, Set.mem_ofPred_eq]
          by_cases h : c_j * s_in ⟨U_priv j.1, Finset.mem_image_of_mem _ j.2⟩ + r_j = 0 <;>
            simp [h]
        have hX_ind_eq : X j = Set.indicator S_nz (1 : ({U // p_priv U} → ℝ) → ℝ) :=
          funext fun s_in ↦ by
            simp only [S_nz, X, hfj s_in, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
            by_cases h : c_j * s_in ⟨U_priv j.1, Finset.mem_image_of_mem _ j.2⟩ + r_j = 0 <;>
              simp [h]
        rw [hX_ind_eq, integral_indicator_one hS_m]
        linarith [hprob, hcompl ▸ hzero]
      calc (1 / 2 : ℝ) * (I'.card : ℝ) = ∑ _j : ↥I', (1 / 2 : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ j : ↥I', ∫ s_in, X j s_in ∂μ_in := Finset.sum_le_sum fun j _ ↦ hper j
    have hch := chernoff_lower_quarter_indep hX_ind hX_meas (μ := (1 / 2 : ℝ) * (I'.card : ℝ)) (t :=
      t)
      (fun j s_in ↦ by dsimp only [X]; split_ifs <;> norm_num) hX_mean
    have hae_in : μ_in.real {s_in | ¬ ∀ U : {U // p_priv U}, s_in U = 1 ∨ s_in U = -1} = 0 := by
      have h0 : μ_in {s_in | ¬ ∀ U : {U // p_priv U}, s_in U = 1 ∨ s_in U = -1} = 0 :=
        ae_iff.mp (((Filter.eventually_all_finset Finset.univ).mpr fun U _ ↦
          hasLaw_rademacher_ae_eq_one_or_neg_one (hlaw_in U)).mono
            fun _ h U ↦ h U (Finset.mem_univ U))
      rw [measureReal_def, h0, ENNReal.toReal_zero]
    have hsub_in :
        ((fun s_in ↦ (s_in, s_out)) ⁻¹' (e_split.symm ⁻¹'
          {s | rowL1Norm (kikuchiMatrix H₀ (fun U ↦ if U ∈ H₀ then s U else 0)) u ≤ t})) ⊆
        {s_in | ¬ ∀ U : {U // p_priv U}, s_in U = 1 ∨ s_in U = -1} ∪
        {s_in | ∑ j : ↥I', X j s_in ≤ t} := by
      intro s_in hs_in
      by_cases hpm : ∀ U : {U // p_priv U}, s_in U = 1 ∨ s_in U = -1
      · right; dsimp only [Set.mem_ofPred_eq]
        have he_eq : e_split.symm (s_in, s_out) = merge s_in s_out := by
          have := hmerge_eq (e_split.symm (s_in, s_out))
          simpa using this.symm
        have hrow_le : rowL1Norm
            (kikuchiMatrix H₀ (fun U ↦ if U ∈ H₀ then merge s_in s_out U else 0)) u ≤ t := by
          simpa [Set.mem_preimage, he_eq] using hs_in
        have hmerge_pm : ∀ U ∈ H₀, (if U ∈ H₀ then merge s_in s_out U else 0) = 1 ∨
            (if U ∈ H₀ then merge s_in s_out U else 0) = -1 := fun U hU ↦ by
          simp only [hU, ↓reduceIte, merge]; split_ifs with hp
          · exact hpm ⟨U, hp⟩
          · exact hs_out ⟨U, hp⟩ (Finset.mem_univ _)
        have hpair_inj : Set.InjOn (fun j : Fin n ↦ (T₁ j, T₂ j)) (I' : Set (Fin n)) :=
          fun i hi j hj heq ↦ by
            by_contra hne
            exact (hT_disj_other i hi j hj hne).1 (congrArg Prod.fst heq)
        have hsum_le : (∑ j : ↥I', X j s_in) ≤
            rowL1Norm (kikuchiMatrix H₀ (fun U ↦ if U ∈ H₀ then merge s_in s_out U else 0)) u := by
          rw [rowL1Norm_def]
          have h1 : (∑ j : ↥I', X j s_in) =
              ∑ v ∈ I'.image (fun j ↦ (T₁ j, T₂ j)),
                if kikuchiMatrix H₀ (fun U ↦ if U ∈ H₀ then merge s_in s_out U else 0) u v ≠
                  0 then (1 : ℝ) else 0 := by
            rw [Finset.sum_image hpair_inj, Finset.univ_eq_attach, ← Finset.sum_attach I']
          rw [h1]
          calc (∑ v ∈ I'.image (fun j ↦ (T₁ j, T₂ j)),
                if kikuchiMatrix H₀ (fun U ↦ if U ∈ H₀ then merge s_in s_out U else 0) u v ≠
                  0 then (1 : ℝ) else 0)
              ≤ ∑ v ∈ I'.image (fun j ↦ (T₁ j, T₂ j)),
                  |kikuchiMatrix H₀ (fun U ↦ if U ∈ H₀ then merge s_in s_out U else 0) u v| := by
                refine Finset.sum_le_sum fun v _ ↦ ?_
                split_ifs with hnz
                · obtain ⟨z, hz⟩ := exists_int_kikuchiMatrix_apply hmerge_pm u v
                  have hz0 : z ≠ 0 := fun h0 ↦ hnz (by rw [hz, h0, Int.cast_zero])
                  rw [hz, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs hz0
                · exact abs_nonneg _
            _ ≤ ∑ v : PairIdx n k,
              |kikuchiMatrix H₀ (fun U ↦ if U ∈ H₀ then merge s_in s_out U else 0) u v| :=
                Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _
        linarith
      · exact Or.inl hpm
    have hreal_le : μ_in.real ((fun s_in ↦ (s_in, s_out)) ⁻¹' (e_split.symm ⁻¹'
        {s | rowL1Norm (kikuchiMatrix H₀ (fun U ↦ if U ∈ H₀ then s U else 0)) u ≤ t})) ≤
        Real.exp (t / 4 - (7 / 64 : ℝ) * (I'.card : ℝ)) := by
      refine ((measureReal_mono hsub_in).trans ((measureReal_union_le _ _).trans ?_))
      rw [hae_in, zero_add]
      exact hch.trans (Real.exp_le_exp.mpr (by ring_nf; linarith))
    rw [measureReal_def] at hreal_le
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.trans_le
      (ENNReal.ofReal_le_ofReal hreal_le)
  have hlint_le :
      (∫⁻ s_out, μ_in ((fun s_in ↦ (s_in, s_out)) ⁻¹' (e_split.symm ⁻¹'
        {s | rowL1Norm (kikuchiMatrix H₀ (fun U ↦ if U ∈ H₀ then s U else 0)) u ≤ t})) ∂μ_out) ≤
      ENNReal.ofReal (Real.exp (t / 4 - (7 / 64 : ℝ) * (I'.card : ℝ))) := by
    calc _ ≤ ∫⁻ _s_out, ENNReal.ofReal (Real.exp (t / 4 - (7 / 64 : ℝ) * (I'.card : ℝ))) ∂μ_out :=
          lintegral_mono_ae hslice_ae
      _ = ENNReal.ofReal (Real.exp (t / 4 - (7 / 64 : ℝ) * (I'.card : ℝ))) := by simp
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le).trans_eq
    (ENNReal.toReal_ofReal (Real.exp_pos _).le)

private abbrev rowIsGood {n k : ℕ} (u : PairIdx n k) (H₀ : Finset (Fin k → Fin n))
    (i : Fin n) : Prop :=
  if u.1 = u.2 then (Finset.univ.filter fun T ↦ joinOddTuple u.1 T i ∈ H₀).card = 2
  else (Finset.univ.filter fun T ↦ joinOddTuple u.1 T i ∈ H₀).card = 1 ∧
       (Finset.univ.filter fun T ↦ joinOddTuple u.2 T i ∈ H₀).card = 1

private abbrev rowGoodSet {n k : ℕ} (u : PairIdx n k) (H₀ : Finset (Fin k → Fin n)) :
    Finset (Fin n) :=
  Finset.univ.filter (rowIsGood u H₀)

private abbrev rowSliceT {n k : ℕ} (u : PairIdx n k) (H₀ : Finset (Fin k → Fin n))
    (i : Fin n) : Finset (Fin ((k - 1) / 2) → Fin n) :=
  Finset.univ.filter fun T ↦ joinOddTuple u.1 T i ∈ H₀ ∨ joinOddTuple u.2 T i ∈ H₀

private abbrev rowCleanSet {n k : ℕ} (u : PairIdx n k) (H₀ : Finset (Fin k → Fin n)) :
    Finset (Fin n) :=
  (rowGoodSet u H₀).filter fun j ↦
    u.1 ∉ rowSliceT u H₀ j ∧ u.2 ∉ rowSliceT u H₀ j ∧
    ∀ i ∈ rowGoodSet u H₀, i < j → Disjoint (rowSliceT u H₀ i) (rowSliceT u H₀ j)

private lemma random_row_slice_bad_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n k : ℕ} [NeZero k] (hk : Odd k) (hk3 : 3 ≤ k) (hn2 : 2 ≤ n)
    {δ : ℝ} (hδ0 : 0 < δ) {inc : (Fin k → Fin n) → Ω → Bool}
    (hinc_p : ∀ U, P.real {ω | inc U ω = true} = (n : ℝ) ^ (-(k : ℝ) / 2 + δ))
    (hinc_m : ∀ U, Measurable (inc U)) (u : PairIdx n k) (j : Fin n)
    (prev : Fin j.1 → (PairIdx n k → Bool)) :
    let Slice := PairIdx n k → Bool
    let μ_sl : Fin n → Measure Slice :=
      fun i ↦ Measure.pi fun v : PairIdx n k ↦ P.map (inc (joinOddTuple v.1 v.2 i))
    let slToH : Fin n → Slice → Finset (Fin k → Fin n) := fun i x ↦
      Finset.univ.filter fun U ↦
        let q := (joinOddTupleEquiv hk).symm U; q.2.2 = i ∧ x (q.1, q.2.1) = true
    let isGoodSl : Fin n → Slice → Prop := fun i x ↦ rowIsGood u (slToH i x) i
    let sliceTSl : Fin n → Slice → Finset (Fin ((k - 1) / 2) → Fin n) :=
      fun i x ↦ rowSliceT u (slToH i x) i
    (μ_sl j).real {x : Slice | isGoodSl j x ∧
      ((Finset.univ.filter fun i : Fin j.1 ↦ isGoodSl ⟨i.1,
        lt_trans i.2 j.2⟩ (prev i)).card : ℝ) ≤ 3 * (n : ℝ) ^ (2 * δ) ∧
      (u.1 ∈ sliceTSl j x ∨ u.2 ∈ sliceTSl j x ∨
        ∃ i : Fin j.1, isGoodSl ⟨i.1, lt_trans i.2 j.2⟩ (prev i) ∧
          ¬ Disjoint (sliceTSl ⟨i.1, lt_trans i.2 j.2⟩ (prev i)) (sliceTSl j x))} ≤
      16 * (n : ℝ) ^ (4 * δ - 2) := by
  classical
  intro Slice μ_sl slToH isGoodSl sliceTSl
  let p : ℝ := (n : ℝ) ^ (-(k : ℝ) / 2 + δ)
  let N : ℕ := n ^ ((k - 1) / 2)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hNp : (N : ℝ) * p = (n : ℝ) ^ (δ - 1 / 2) := by
    have hk_sub : (((k - 1) / 2 : ℕ) : ℝ) = ((k : ℝ) - 1) / 2 := by
      obtain ⟨m, rfl⟩ := hk
      have : (2 * m + 1 - 1) / 2 = m := by omega
      rw [this]; push_cast; ring
    rw [show (N : ℝ) = (n : ℝ) ^ (((k - 1) / 2 : ℕ) : ℝ) by dsimp only [N]; norm_cast,
      hk_sub, show p = (n : ℝ) ^ (-(k : ℝ) / 2 + δ) from rfl, ← Real.rpow_add hn_pos]
    congr 1; ring
  have hN2p2 : (N : ℝ) ^ 2 * p ^ 2 = (n : ℝ) ^ (2 * δ - 1) := by
    rw [← mul_pow, hNp, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]
    congr 1; push_cast; ring
  have : ∀ (v : PairIdx n k), IsProbabilityMeasure (P.map (inc (joinOddTuple v.1 v.2 j))) :=
    fun v ↦ (HasLaw.isProbabilityMeasure_iff ⟨(hinc_m _).aemeasurable, rfl⟩).mp inferInstance
  have : IsProbabilityMeasure (μ_sl j) := inferInstance
  let F : Finset (Fin ((k - 1) / 2) → Fin n) :=
    {u.1, u.2} ∪ (Finset.univ.filter fun i : Fin j.1 ↦ isGoodSl ⟨i.1,
      lt_trans i.2 j.2⟩ (prev i)).biUnion
      (fun i ↦ sliceTSl ⟨i.1, lt_trans i.2 j.2⟩ (prev i))
  by_cases hprev_le : ((Finset.univ.filter fun i : Fin j.1 ↦
      isGoodSl ⟨i.1, lt_trans i.2 j.2⟩ (prev i)).card : ℝ) ≤ 3 * (n : ℝ) ^ (2 * δ)
  · have hF_card : (F.card : ℝ) ≤ 6 * (n : ℝ) ^ (2 * δ) + 2 := by
      have hbi : ∀ i : Fin j.1, isGoodSl ⟨i.1, lt_trans i.2 j.2⟩ (prev i) →
          (sliceTSl ⟨i.1, lt_trans i.2 j.2⟩ (prev i)).card ≤ 2 := fun i hi ↦ by
        dsimp only [isGoodSl, rowIsGood, sliceTSl, rowSliceT] at hi ⊢
        by_cases hu : u.1 = u.2
        · simp only [hu, ↓reduceIte] at hi
          have heq : (Finset.univ.filter fun T ↦ joinOddTuple u.1 T ⟨i.1,
            lt_trans i.2 j.2⟩ ∈ slToH ⟨i.1, lt_trans i.2 j.2⟩ (prev i) ∨
              joinOddTuple u.2 T ⟨i.1, lt_trans i.2 j.2⟩ ∈
                slToH ⟨i.1, lt_trans i.2 j.2⟩ (prev i)) =
              (Finset.univ.filter fun T ↦ joinOddTuple u.1 T ⟨i.1,
                lt_trans i.2 j.2⟩ ∈ slToH ⟨i.1, lt_trans i.2 j.2⟩ (prev i)) := by
            ext T; simp [hu]
          rw [heq, hu]; omega
        · simp only [hu, ↓reduceIte] at hi
          have hsub : (Finset.univ.filter fun T ↦ joinOddTuple u.1 T ⟨i.1,
            lt_trans i.2 j.2⟩ ∈ slToH ⟨i.1, lt_trans i.2 j.2⟩ (prev i) ∨
              joinOddTuple u.2 T ⟨i.1, lt_trans i.2 j.2⟩ ∈
                slToH ⟨i.1, lt_trans i.2 j.2⟩ (prev i)) ⊆
              (Finset.univ.filter fun T ↦ joinOddTuple u.1 T ⟨i.1,
                lt_trans i.2 j.2⟩ ∈ slToH ⟨i.1, lt_trans i.2 j.2⟩ (prev i)) ∪
              (Finset.univ.filter fun T ↦ joinOddTuple u.2 T ⟨i.1,
                lt_trans i.2 j.2⟩ ∈ slToH ⟨i.1, lt_trans i.2 j.2⟩ (prev i)) := by
            intro T hT; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
              true_and] at hT ⊢; exact hT
          exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
      have hnat : F.card ≤ 2 + 2 * (Finset.univ.filter fun i : Fin j.1 ↦
          isGoodSl ⟨i.1, lt_trans i.2 j.2⟩ (prev i)).card := by
        refine (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_le_two ?_)
        calc ((Finset.univ.filter _).biUnion _).card
            ≤ ∑ i ∈ Finset.univ.filter _, (sliceTSl ⟨i.1, lt_trans i.2 j.2⟩ (prev i)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _i ∈ Finset.univ.filter _, 2 :=
            Finset.sum_le_sum fun i hi ↦ hbi i (Finset.mem_filter.mp hi).2
          _ = 2 * (Finset.univ.filter _).card := by
            simp [Finset.sum_const, mul_comm]
      have hcast : (F.card : ℝ) ≤ 2 + 2 * ((Finset.univ.filter fun i : Fin j.1 ↦
          isGoodSl ⟨i.1, lt_trans i.2 j.2⟩ (prev i)).card : ℝ) := by exact_mod_cast hnat
      linarith
    have hsub_F : {x : Slice | isGoodSl j x ∧
        ((Finset.univ.filter fun i : Fin j.1 ↦ isGoodSl ⟨i.1,
          lt_trans i.2 j.2⟩ (prev i)).card : ℝ) ≤ 3 * (n : ℝ) ^ (2 * δ) ∧
        (u.1 ∈ sliceTSl j x ∨ u.2 ∈ sliceTSl j x ∨
          ∃ i : Fin j.1, isGoodSl ⟨i.1, lt_trans i.2 j.2⟩ (prev i) ∧
            ¬ Disjoint (sliceTSl ⟨i.1, lt_trans i.2 j.2⟩ (prev i)) (sliceTSl j x))} ⊆
        ⋃ T₀ ∈ F, ⋃ T₁ ∈ (Finset.univ : Finset (Fin ((k - 1) / 2) → Fin n)),
          ({x : Slice | x (u.1, T₀) = true ∧ x (u.2, T₁) = true ∧ ¬ (u.1 = u.2 ∧ T₀ = T₁)} ∪
           {x : Slice | x (u.2, T₀) = true ∧ x (u.1, T₁) = true ∧ ¬ (u.1 = u.2 ∧
             T₁ = T₀)}) := by
      intro x ⟨hgx, _, hor⟩
      have hhit : ∃ T₀ ∈ F, T₀ ∈ sliceTSl j x := by
        rcases hor with h1 | h2 | ⟨i, hi, hnd⟩
        · exact ⟨u.1, Finset.mem_union_left _ (Finset.mem_insert_self _ _), h1⟩
        · exact ⟨u.2,
          Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)), h2⟩
        · obtain ⟨T₀, hT0i, hT0j⟩ := Finset.not_disjoint_iff.mp hnd
          exact ⟨T₀, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, hT0i⟩), hT0j⟩
      obtain ⟨T₀, hT0F, hT0s⟩ := hhit
      have hT0_mem : joinOddTuple u.1 T₀ j ∈ slToH j x ∨ joinOddTuple u.2 T₀ j ∈ slToH j x :=
        (Finset.mem_filter.mp hT0s).2
      have hx_iff : ∀ S T, joinOddTuple S T j ∈ slToH j x ↔ x (S, T) = true := fun S T ↦ by
        simp only [slToH, Finset.mem_filter, Finset.mem_univ, true_and,
          ← joinOddTupleEquiv_apply hk, Equiv.symm_apply_apply]
      dsimp only [isGoodSl, rowIsGood] at hgx
      by_cases hu : u.1 = u.2
      · simp only [hu, ↓reduceIte] at hgx
        obtain ⟨A, B, hAB, hset⟩ := Finset.card_eq_two.mp hgx
        have hA : x (u.1, A) = true := (hx_iff u.1 A).mp <| by
          have hm : A ∈ Finset.univ.filter (fun T ↦ joinOddTuple u.2 T j ∈ slToH j x) :=
            hset ▸ Finset.mem_insert_self _ _
          exact hu ▸ (Finset.mem_filter.mp hm).2
        have hB : x (u.1, B) = true := (hx_iff u.1 B).mp <| by
          have hm : B ∈ Finset.univ.filter (fun T ↦ joinOddTuple u.2 T j ∈ slToH j x) :=
            hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          exact hu ▸ (Finset.mem_filter.mp hm).2
        have hT0_in : T₀ ∈ ({A, B} : Finset _) := by
          rw [← hset]; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hT0_mem with h | h <;> [exact hu ▸ h; exact h]
        rcases Finset.mem_insert.mp hT0_in with rfl | hB'
        · refine Set.mem_biUnion hT0F (Set.mem_biUnion (Finset.mem_univ B) (Or.inl ⟨hA,
          hu ▸ hB, fun h ↦ hAB h.2⟩))
        · rw [Finset.mem_singleton.mp hB'] at hT0F
          refine Set.mem_biUnion hT0F (Set.mem_biUnion (Finset.mem_univ A) (Or.inl ⟨hB,
            hu ▸ hA, fun h ↦ hAB h.2.symm⟩))
      · simp only [hu, ↓reduceIte] at hgx
        obtain ⟨A, hAset⟩ := Finset.card_eq_one.mp hgx.1
        obtain ⟨B, hBset⟩ := Finset.card_eq_one.mp hgx.2
        have hA : x (u.1, A) = true := (hx_iff u.1 A).mp <| by
          have hm : A ∈ Finset.univ.filter (fun T ↦ joinOddTuple u.1 T j ∈ slToH j x) :=
            hAset ▸ Finset.mem_singleton_self _
          exact (Finset.mem_filter.mp hm).2
        have hB : x (u.2, B) = true := (hx_iff u.2 B).mp <| by
          have hm : B ∈ Finset.univ.filter (fun T ↦ joinOddTuple u.2 T j ∈ slToH j x) :=
            hBset ▸ Finset.mem_singleton_self _
          exact (Finset.mem_filter.mp hm).2
        rcases hT0_mem with h1 | h2
        · have hT0A : T₀ = A :=
            Finset.mem_singleton.mp (hAset ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
          subst hT0A
          exact Set.mem_biUnion hT0F (Set.mem_biUnion (Finset.mem_univ B) (Or.inl ⟨hA, hB,
            fun h ↦ hu h.1⟩))
        · have hT0B : T₀ = B :=
            Finset.mem_singleton.mp (hBset ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
          subst hT0B
          exact Set.mem_biUnion hT0F (Set.mem_biUnion (Finset.mem_univ A) (Or.inr ⟨hB, hA,
            fun h ↦ hu h.1⟩))
    have hpair_p : ∀ v₁ v₂ : PairIdx n k, v₁ ≠ v₂ →
        (μ_sl j).real {x : Slice | x v₁ = true ∧ x v₂ = true} = p ^ 2 := fun v₁ v₂ hne ↦ by
      let S : PairIdx n k → Set Bool := fun v ↦ if v = v₁ ∨ v = v₂ then {true} else Set.univ
      have hset : {x : Slice | x v₁ = true ∧ x v₂ = true} = Set.univ.pi S := by
        ext x
        constructor
        · rintro ⟨h1, h2⟩ v _
          dsimp only [S]; split_ifs with h
          · rcases h with rfl | rfl
            · exact h1
            · exact h2
          · trivial
        · intro hx
          have hv1 := hx v₁ (Set.mem_univ v₁)
          have hv2 := hx v₂ (Set.mem_univ v₂)
          dsimp only [S] at hv1 hv2
          exact ⟨by simpa using hv1, by simpa using hv2⟩
      rw [hset, measureReal_def,
        show μ_sl j = Measure.pi fun v ↦ P.map (inc (joinOddTuple v.1 v.2 j)) from rfl,
        Measure.pi_pi, ENNReal.toReal_prod]
      have hfac : ∀ v : PairIdx n k, ((P.map (inc (joinOddTuple v.1 v.2 j))) (S v)).toReal =
          if v = v₁ ∨ v = v₂ then p else 1 := fun v ↦ by
        dsimp only [S]; split_ifs
        · rw [Measure.map_apply (hinc_m _) (measurableSet_singleton true), ← measureReal_def]
          exact hinc_p _
        · rw [measure_univ, ENNReal.toReal_one]
      simp_rw [hfac]
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
      have hcard2 : (Finset.univ.filter fun v : PairIdx n k ↦ v = v₁ ∨ v = v₂).card = 2 := by
        rw [show (Finset.univ.filter fun v : PairIdx n k ↦ v = v₁ ∨ v = v₂) = {v₁, v₂} by
          ext v; simp, Finset.card_pair hne]
      rw [hcard2]
    have hper_T : ∀ T₀ T₁,
        (μ_sl j).real ({x : Slice | x (u.1, T₀) = true ∧ x (u.2, T₁) = true ∧ ¬ (u.1 = u.2 ∧
          T₀ = T₁)} ∪
          {x : Slice | x (u.2, T₀) = true ∧ x (u.1, T₁) = true ∧ ¬ (u.1 = u.2 ∧
            T₁ = T₀)}) ≤ 2 * p ^ 2 := fun T₀ T₁ ↦ by
      refine (measureReal_union_le _ _).trans ?_
      have h1 : (μ_sl j).real {x : Slice | x (u.1, T₀) = true ∧ x (u.2, T₁) = true ∧
        ¬ (u.1 = u.2 ∧ T₀ = T₁)} ≤ p ^ 2 := by
        by_cases h : u.1 = u.2 ∧ T₀ = T₁
        · simp only [h, and_self, not_true_eq_false, and_false, Set.ofPred_false,
            measureReal_empty]
          positivity
        · have hne : (u.1, T₀) ≠ (u.2, T₁) := fun heq ↦ h (Prod.mk.inj heq)
          exact (measureReal_mono (show {x : Slice | x (u.1, T₀) = true ∧ x (u.2, T₁) = true ∧
              ¬ (u.1 = u.2 ∧ T₀ = T₁)} ⊆ {x : Slice | x (u.1, T₀) = true ∧ x (u.2, T₁) = true}
              from fun x hx ↦ ⟨hx.1, hx.2.1⟩)).trans (le_of_eq (hpair_p _ _ hne))
      have h2 : (μ_sl j).real {x : Slice | x (u.2, T₀) = true ∧ x (u.1, T₁) = true ∧
        ¬ (u.1 = u.2 ∧ T₁ = T₀)} ≤ p ^ 2 := by
        by_cases h : u.1 = u.2 ∧ T₁ = T₀
        · simp only [h, and_self, not_true_eq_false, and_false, Set.ofPred_false,
            measureReal_empty]
          positivity
        · have hne : (u.2, T₀) ≠ (u.1, T₁) :=
            fun heq ↦ h ⟨(congrArg Prod.fst heq).symm, (congrArg Prod.snd heq).symm⟩
          exact (measureReal_mono (show {x : Slice | x (u.2, T₀) = true ∧ x (u.1, T₁) = true ∧
              ¬ (u.1 = u.2 ∧ T₁ = T₀)} ⊆ {x : Slice | x (u.2, T₀) = true ∧ x (u.1, T₁) = true}
              from fun x hx ↦ ⟨hx.1, hx.2.1⟩)).trans (le_of_eq (hpair_p _ _ hne))
      linarith
    calc (μ_sl j).real _
        ≤ ∑ T₀ ∈ F, (μ_sl j).real (⋃ T₁ ∈ (Finset.univ : Finset (Fin ((k - 1) / 2) → Fin n)),
            ({x : Slice | x (u.1, T₀) = true ∧ x (u.2, T₁) = true ∧ ¬ (u.1 = u.2 ∧ T₀ = T₁)} ∪
             {x : Slice | x (u.2, T₀) = true ∧ x (u.1, T₁) = true ∧ ¬ (u.1 = u.2 ∧
               T₁ = T₀)})) :=
          (measureReal_mono hsub_F (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
      _ ≤ ∑ T₀ ∈ F, ∑ T₁ : Fin ((k - 1) / 2) → Fin n, (2 * p ^ 2) :=
          Finset.sum_le_sum fun T₀ _ ↦ (measureReal_biUnion_finset_le _ _).trans
            (Finset.sum_le_sum fun T₁ _ ↦ hper_T T₀ T₁)
      _ = (F.card : ℝ) * (2 * (N : ℝ) * p ^ 2) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul]
          dsimp only [N]; push_cast; ring
      _ ≤ (6 * (n : ℝ) ^ (2 * δ) + 2) * (2 * (N : ℝ) * p ^ 2) :=
          mul_le_mul_of_nonneg_right hF_card (by positivity)
      _ ≤ (8 * (n : ℝ) ^ (2 * δ)) * (2 * (n : ℝ) ^ (2 * δ - 2)) := by
          have hnd_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (2 * δ) := Real.one_le_rpow hn1 (by positivity)
          have hNp2 : (N : ℝ) * p ^ 2 ≤ (n : ℝ) ^ (2 * δ - 2) := by
            have hN_ge_n : (n : ℝ) ≤ (N : ℝ) := by
              have : n ≤ N := by
                simpa [N, pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ n) (show 1 ≤
                  (k - 1) / 2 by omega)
              exact_mod_cast this
            have h1 : (n : ℝ) * ((N : ℝ) * p ^ 2) ≤ (N : ℝ) ^ 2 * p ^ 2 := by
              rw [← mul_assoc, sq (N : ℝ)]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hN_ge_n (Nat.cast_nonneg N)) (sq_nonneg p)
            rw [hN2p2] at h1
            have h2 := (le_div_iff₀' hn_pos).mpr h1
            calc (N : ℝ) * p ^ 2 ≤ (n : ℝ) ^ (2 * δ - 1) / (n : ℝ) := h2
              _ = (n : ℝ) ^ (2 * δ - 2) := by
                  rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hn_pos]; congr 1; ring
          exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      _ = 16 * (n : ℝ) ^ (4 * δ - 2) := by
          rw [show (8 * (n : ℝ) ^ (2 * δ)) * (2 * (n : ℝ) ^ (2 * δ - 2)) =
              16 * ((n : ℝ) ^ (2 * δ) * (n : ℝ) ^ (2 * δ - 2)) by ring, ← Real.rpow_add hn_pos]
          congr 2; ring
  · have hempty : {x : Slice | isGoodSl j x ∧
        ((Finset.univ.filter fun i : Fin j.1 ↦ isGoodSl ⟨i.1,
          lt_trans i.2 j.2⟩ (prev i)).card : ℝ) ≤ 3 * (n : ℝ) ^ (2 * δ) ∧
        (u.1 ∈ sliceTSl j x ∨ u.2 ∈ sliceTSl j x ∨
          ∃ i : Fin j.1, isGoodSl ⟨i.1, lt_trans i.2 j.2⟩ (prev i) ∧
            ¬ Disjoint (sliceTSl ⟨i.1, lt_trans i.2 j.2⟩ (prev i)) (sliceTSl j x))} = ∅ := by
      ext x; simp [hprev_le]
    rw [hempty, measureReal_empty]; positivity

private lemma random_row_coll_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n k : ℕ} [NeZero k] (hk : Odd k) (hk3 : 3 ≤ k) (hn2 : 2 ≤ n)
    {δ : ℝ} (hδ0 : 0 < δ) (h50 : 50 ≤ (n : ℝ) ^ ((1 / 2 : ℝ) - δ))
    {H : Ω → Finset (Fin k → Fin n)} {b : Ω → (Fin k → Fin n) → ℝ}
    (hR : IsRandomKXOR P ((n : ℝ) ^ (-(k : ℝ) / 2 + δ)) H b) (u : PairIdx n k) :
    P.real {ω | ((rowGoodSet u (H ω)).card : ℝ) ≤ 3 * (n : ℝ) ^ (2 * δ) ∧
      (1 / 30 : ℝ) * (n : ℝ) ^ (2 * δ) ≤
        ((rowGoodSet u (H ω)).card : ℝ) - ((rowCleanSet u (H ω)).card : ℝ)} ≤
    Real.exp (-(n : ℝ) ^ (2 * δ) / 1344) := by
  classical
  let p : ℝ := (n : ℝ) ^ (-(k : ℝ) / 2 + δ)
  let N : ℕ := n ^ ((k - 1) / 2)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hNp : (N : ℝ) * p = (n : ℝ) ^ (δ - 1 / 2) := by
    have hk_sub : (((k - 1) / 2 : ℕ) : ℝ) = ((k : ℝ) - 1) / 2 := by
      obtain ⟨m, rfl⟩ := hk
      have : (2 * m + 1 - 1) / 2 = m := by omega
      rw [this]; push_cast; ring
    rw [show (N : ℝ) = (n : ℝ) ^ (((k - 1) / 2 : ℕ) : ℝ) by dsimp only [N]; norm_cast,
      hk_sub, show p = (n : ℝ) ^ (-(k : ℝ) / 2 + δ) from rfl, ← Real.rpow_add hn_pos]
    congr 1; ring
  have hN2p2 : (N : ℝ) ^ 2 * p ^ 2 = (n : ℝ) ^ (2 * δ - 1) := by
    rw [← mul_pow, hNp, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]
    congr 1; push_cast; ring
  obtain ⟨inc, _, μ_inc, _, hprobP, hind_inc, hH_eq, _, hμ_pi, hinc_p, hinc_m, _, _⟩ :=
    isRandomKXOR_law_decomposition hR
  let Slice := PairIdx n k → Bool
  let toSlices : ((Fin k → Fin n) → Bool) → (Fin n → Slice) :=
    fun c i v ↦ c (joinOddTuple v.1 v.2 i)
  let fromSlices : (Fin n → Slice) → ((Fin k → Fin n) → Bool) :=
    fun f U ↦ let q := (joinOddTupleEquiv hk).symm U; f q.2.2 (q.1, q.2.1)
  let e_sl : ((Fin k → Fin n) → Bool) ≃ᵐ (Fin n → Slice) :=
    { toFun := toSlices
      invFun := fromSlices
      left_inv := fun c ↦ funext fun U ↦ by
        dsimp only [toSlices, fromSlices]
        have h := (joinOddTupleEquiv hk).apply_symm_apply U
        rw [joinOddTupleEquiv_apply] at h; exact congrArg c h
      right_inv := fun f ↦ funext fun i ↦ funext fun v ↦ by
        dsimp only [toSlices, fromSlices]
        simp only [← joinOddTupleEquiv_apply hk, Equiv.symm_apply_apply]
      measurable_toFun := measurable_of_finite _
      measurable_invFun := measurable_of_finite _ }
  let μ_sl : Fin n → Measure Slice :=
    fun i ↦ Measure.pi fun v : PairIdx n k ↦ P.map (inc (joinOddTuple v.1 v.2 i))
  have : ∀ i (v : PairIdx n k), IsProbabilityMeasure (P.map (inc (joinOddTuple v.1 v.2 i))) :=
    fun i v ↦ (HasLaw.isProbabilityMeasure_iff ⟨(hinc_m _).aemeasurable, rfl⟩).mp inferInstance
  have : ∀ i, IsProbabilityMeasure (μ_sl i) := fun _ ↦ inferInstance
  have hmp_sl : MeasurePreserving (fun ω ↦ toSlices (fun U ↦ inc U ω)) P (Measure.pi μ_sl) := by
    have hlaw_inc : P.map (fun ω U ↦ inc U ω) = μ_inc := by
      rw [hμ_pi]
      exact (iIndepFun_iff_map_fun_eq_pi_map fun U ↦ (hinc_m U).aemeasurable).mp hind_inc
    have hpi_eq : μ_inc.map e_sl = Measure.pi μ_sl := by
      symm
      refine Measure.pi_eq fun S _ ↦ ?_
      rw [Measure.map_apply e_sl.measurable MeasurableSet.of_discrete, hμ_pi]
      have h1 : ∀ f : Fin n → Slice, (Measure.pi μ_sl) {f} = μ_inc {fromSlices f} := fun f ↦ by
        rw [Measure.pi_singleton, hμ_pi, Measure.pi_singleton]
        dsimp only [μ_sl, Slice]; simp_rw [Measure.pi_singleton]
        rw [← Fintype.prod_prod_type']
        let e_idx : (Fin n × PairIdx n k) ≃ (Fin k → Fin n) :=
          (Equiv.mk (fun p : Fin n × PairIdx n k ↦ (p.2.1, p.2.2, p.1))
            (fun q ↦ (q.2.2, (q.1, q.2.1)))
            (fun ⟨_, _, _⟩ ↦ rfl) (fun ⟨_, _, _⟩ ↦ rfl)).trans (joinOddTupleEquiv hk)
        rw [← e_idx.prod_comp]
        exact Finset.prod_congr rfl fun ⟨i, v⟩ _ ↦ by
          simp only [e_idx, fromSlices, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
          rw [joinOddTupleEquiv_apply]
      have h2 : (Measure.pi fun U ↦ P.map (inc U)) (e_sl ⁻¹' Set.univ.pi S) =
          ∑ f ∈ Finset.univ.filter (fun f : Fin n →
            Slice ↦ f ∈ Set.univ.pi S), μ_inc {fromSlices f} := by
        rw [← hμ_pi]
        have hun : e_sl ⁻¹' Set.univ.pi S =
            ⋃ f ∈ Finset.univ.filter (fun f : Fin n →
              Slice ↦ f ∈ Set.univ.pi S), {fromSlices f} := by
          ext c; simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter,
            Finset.mem_univ, true_and, Set.mem_singleton_iff]
          constructor
          · intro hc; exact ⟨e_sl c, hc, (e_sl.left_inv c).symm⟩
          · rintro ⟨f, hf, rfl⟩
            change e_sl (e_sl.symm f) ∈ Set.univ.pi S
            rwa [e_sl.apply_symm_apply]
        rw [hun, measure_biUnion_finset (fun f₁ _ f₂ _ h ↦ by
          rw [Function.onFun, Set.disjoint_singleton]
          intro heq; exact h (e_sl.symm.injective heq))
            (fun _ _ ↦ MeasurableSet.of_discrete)]
      have h3 : (Measure.pi μ_sl) (Set.univ.pi S) =
          ∑ f ∈ Finset.univ.filter (fun f : Fin n →
            Slice ↦ f ∈ Set.univ.pi S), (Measure.pi μ_sl) {f} := by
        have hun : Set.univ.pi S =
            ⋃ f ∈ Finset.univ.filter (fun f : Fin n → Slice ↦ f ∈ Set.univ.pi S), {f} := by
          ext f; simp
        conv_lhs => rw [hun]
        rw [measure_biUnion_finset (fun f₁ _ f₂ _ h ↦ by
          rw [Function.onFun, Set.disjoint_singleton]; exact h)
          (fun _ _ ↦ MeasurableSet.of_discrete)]
      rw [← Measure.pi_pi, h2, h3, Finset.sum_congr rfl fun f _ ↦ (h1 f).symm]
    have hcomp : P.map (fun ω ↦ toSlices (fun U ↦ inc U ω)) = Measure.pi μ_sl := by
      rw [show (fun ω ↦ toSlices (fun U ↦ inc U ω)) = e_sl ∘ (fun ω U ↦ inc U ω) from rfl,
        ← Measure.map_map e_sl.measurable (Measurable.of_eval hinc_m), hlaw_inc, hpi_eq]
    exact ⟨Measurable.of_eval fun i ↦ Measurable.of_eval fun v ↦ hinc_m _, hcomp⟩
  let slToH : Fin n → Slice → Finset (Fin k → Fin n) := fun i x ↦
    Finset.univ.filter fun U ↦
      let q := (joinOddTupleEquiv hk).symm U; q.2.2 = i ∧ x (q.1, q.2.1) = true
  let isGoodSl : Fin n → Slice → Prop := fun i x ↦ rowIsGood u (slToH i x) i
  let sliceTSl : Fin n → Slice → Finset (Fin ((k - 1) / 2) → Fin n) :=
    fun i x ↦ rowSliceT u (slToH i x) i
  let E_bad : ∀ j : Fin n, (Fin j.1 → Slice) → Slice → Prop := fun j prev x ↦
    isGoodSl j x ∧
    ((Finset.univ.filter fun i : Fin j.1 ↦ isGoodSl ⟨i.1,
      lt_trans i.2 j.2⟩ (prev i)).card : ℝ) ≤
      3 * (n : ℝ) ^ (2 * δ) ∧
    (u.1 ∈ sliceTSl j x ∨ u.2 ∈ sliceTSl j x ∨
      ∃ i : Fin j.1, isGoodSl ⟨i.1, lt_trans i.2 j.2⟩ (prev i) ∧
        ¬ Disjoint (sliceTSl ⟨i.1, lt_trans i.2 j.2⟩ (prev i)) (sliceTSl j x))
  have hq_bad : ∀ (j : Fin n) (prev : Fin j.1 → Slice),
      (μ_sl j).real {x | E_bad j prev x} ≤ 16 * (n : ℝ) ^ (4 * δ - 2) :=
    fun j prev ↦ random_row_slice_bad_prob hk hk3 hn2 hδ0 hinc_p hinc_m u j prev
  have hAC := adapted_chernoff_pi E_bad hq_bad ((1 / 30 : ℝ) * (n : ℝ) ^ (2 * δ))
  have hsub_sl :
      {ω | ((rowGoodSet u (H ω)).card : ℝ) ≤ 3 * (n : ℝ) ^ (2 * δ) ∧
        (1 / 30 : ℝ) * (n : ℝ) ^ (2 * δ) ≤
          ((rowGoodSet u (H ω)).card : ℝ) - ((rowCleanSet u (H ω)).card : ℝ)} ⊆
      (fun ω ↦ toSlices (fun U ↦ inc U ω)) ⁻¹' {f : Fin n → Slice |
        (1 / 30 : ℝ) * (n : ℝ) ^ (2 * δ) ≤ ∑ j : Fin n,
          if E_bad j (fun i : Fin j.1 ↦ f ⟨i.1,
            lt_trans i.2 j.2⟩) (f j) then (1 : ℝ) else 0} := by
    intro ω ⟨hgle, hdiff⟩
    have hsl_eq : ∀ j : Fin n, slToH j (toSlices (fun U ↦ inc U ω) j) =
        (H ω).filter fun U ↦ lastCoord U = j := fun j ↦ by
      ext U
      have hu_eq := (joinOddTupleEquiv hk).apply_symm_apply U
      rw [joinOddTupleEquiv_apply] at hu_eq
      have hlc : lastCoord U = ((joinOddTupleEquiv hk).symm U).2.2 := by
        conv_lhs => rw [← hu_eq]
        exact lastCoord_joinOddTuple hk _ _ _
      simp only [slToH, toSlices, Finset.mem_filter, Finset.mem_univ, true_and, hH_eq ω, hlc]
      constructor
      · rintro ⟨h1, h2⟩; refine ⟨?_, h1⟩; rw [← h1] at h2; rwa [← hu_eq]
      · rintro ⟨h1, h2⟩; refine ⟨h2, ?_⟩; rw [← h2]; rwa [hu_eq]
    have hgood_sl : ∀ j, isGoodSl j (toSlices (fun U ↦ inc U ω) j) ↔ rowIsGood u (H ω) j :=
      fun j ↦ by
      dsimp only [isGoodSl, rowIsGood]
      have hft : ∀ S,
        (Finset.univ.filter fun T ↦
          joinOddTuple S T j ∈ slToH j (toSlices (fun U ↦ inc U ω) j)) =
          Finset.univ.filter fun T ↦ joinOddTuple S T j ∈ H ω := fun S ↦ by
        ext T; simp [hsl_eq j, lastCoord_joinOddTuple hk]
      simp [hft]
    have hT_sl : ∀ j, sliceTSl j (toSlices (fun U ↦ inc U ω) j) = rowSliceT u (H ω) j := fun j ↦ by
      ext T; simp [sliceTSl, rowSliceT, hsl_eq j, lastCoord_joinOddTuple hk]
    have hcard_diff : ((rowGoodSet u (H ω)).card : ℝ) - ((rowCleanSet u (H ω)).card : ℝ) ≤
        ∑ j : Fin n, if E_bad j (fun i : Fin j.1 ↦ toSlices (fun U ↦ inc U ω) ⟨i.1,
          lt_trans i.2 j.2⟩)
          (toSlices (fun U ↦ inc U ω) j) then (1 : ℝ) else 0 := by
      have hsub_d : rowGoodSet u (H ω) \ rowCleanSet u (H ω) ⊆ Finset.univ.filter fun j : Fin n ↦
          E_bad j (fun i : Fin j.1 ↦ toSlices (fun U ↦ inc U ω) ⟨i.1, lt_trans i.2 j.2⟩)
            (toSlices (fun U ↦ inc U ω) j) := by
        intro j hj
        obtain ⟨hgj, hnc⟩ := Finset.mem_sdiff.mp hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hgood_sl j).mpr (Finset.mem_filter.mp hgj).2, ?_, ?_⟩
        · have hsub_i : (Finset.univ.filter fun i : Fin j.1 ↦ isGoodSl ⟨i.1, lt_trans i.2 j.2⟩
              (toSlices (fun U ↦ inc U ω) ⟨i.1, lt_trans i.2 j.2⟩)).card ≤
                (rowGoodSet u (H ω)).card := by
            refine Finset.card_le_card_of_injOn (fun i : Fin j.1 ↦ (⟨i.1,
              lt_trans i.2 j.2⟩ : Fin n))
              (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (hgood_sl _).mp (Finset.mem_filter.mp hi).2⟩)
              (fun i₁ _ i₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
          exact (Nat.cast_le.mpr hsub_i).trans hgle
        · have hnc' : ¬ (u.1 ∉ rowSliceT u (H ω) j ∧ u.2 ∉ rowSliceT u (H ω) j ∧
              ∀ i ∈ rowGoodSet u (H ω), i < j →
                Disjoint (rowSliceT u (H ω) i) (rowSliceT u (H ω) j)) :=
            fun h ↦ hnc (Finset.mem_filter.mpr ⟨hgj, h⟩)
          simp only [not_and, not_forall] at hnc'
          simp_rw [hT_sl, hgood_sl]
          by_cases h1 : u.1 ∈ rowSliceT u (H ω) j
          · exact Or.inl h1
          · by_cases h2 : u.2 ∈ rowSliceT u (H ω) j
            · exact Or.inr (Or.inl h2)
            · obtain ⟨i, hi, hilt, hnd⟩ := hnc' h1 h2
              exact Or.inr (Or.inr ⟨⟨i.1, hilt⟩, (Finset.mem_filter.mp hi).2, hnd⟩)
      have hnat_d : (rowGoodSet u (H ω)).card - (rowCleanSet u (H ω)).card ≤
          (Finset.univ.filter fun j : Fin n ↦
            E_bad j (fun i : Fin j.1 ↦ toSlices (fun U ↦ inc U ω) ⟨i.1, lt_trans i.2 j.2⟩)
              (toSlices (fun U ↦ inc U ω) j)).card := by
        have hsd := Finset.card_sdiff (s := rowCleanSet u (H ω)) (t := rowGoodSet u (H ω))
        rw [Finset.inter_eq_left.mpr (Finset.filter_subset _ _)] at hsd
        exact hsd ▸ Finset.card_le_card hsub_d
      have hcast_d : ((rowGoodSet u (H ω)).card : ℝ) - ((rowCleanSet u (H ω)).card : ℝ) ≤
          ((Finset.univ.filter fun j : Fin n ↦
            E_bad j (fun i : Fin j.1 ↦ toSlices (fun U ↦ inc U ω) ⟨i.1, lt_trans i.2 j.2⟩)
              (toSlices (fun U ↦ inc U ω) j)).card : ℝ) := by
        rw [← Nat.cast_sub (Finset.card_le_card (Finset.filter_subset _ _))]
        exact_mod_cast hnat_d
      simpa using hcast_d
    exact hdiff.trans hcard_diff
  have hpull : P.real ((fun ω ↦ toSlices (fun U ↦ inc U ω)) ⁻¹' {f : Fin n → Slice |
        (1 / 30 : ℝ) * (n : ℝ) ^ (2 * δ) ≤ ∑ j : Fin n,
          if E_bad j (fun i : Fin j.1 ↦ f ⟨i.1, lt_trans i.2 j.2⟩) (f j) then (1 : ℝ) else 0}) =
      (Measure.pi μ_sl).real {f : Fin n → Slice |
        (1 / 30 : ℝ) * (n : ℝ) ^ (2 * δ) ≤ ∑ j : Fin n,
          if E_bad j (fun i : Fin j.1 ↦ f ⟨i.1,
            lt_trans i.2 j.2⟩) (f j) then (1 : ℝ) else 0} := by
    rw [measureReal_def, hmp_sl.measure_preimage MeasurableSet.of_discrete.nullMeasurableSet,
      ← measureReal_def]
  refine ((measureReal_mono hsub_sl).trans (hpull.le.trans hAC)).trans (Real.exp_le_exp.mpr ?_)
  have h2nq : 2 * (n : ℝ) * (16 * (n : ℝ) ^ (4 * δ - 2)) ≤
    (1 / 60 : ℝ) * (n : ℝ) ^ (2 * δ) := by
    have h1 : (2500 : ℝ) ≤ (n : ℝ) ^ (1 - 2 * δ) := by
      have := pow_le_pow_left₀ (by norm_num) h50 2
      rw [← Real.rpow_natCast ((n : ℝ) ^ ((1 / 2 : ℝ) - δ)) 2, ← Real.rpow_mul hn_pos.le] at this
      have hrew : ((1 / 2 : ℝ) - δ) * (2 : ℕ) = 1 - 2 * δ := by push_cast; ring
      rw [hrew] at this; norm_num at this; exact this
    have hmul_eq : 2 * (n : ℝ) * (16 * (n : ℝ) ^ (4 * δ - 2)) =
        32 * ((n : ℝ) ^ (2 * δ) * (n : ℝ) ^ (2 * δ - 1)) := by
      rw [show (2 : ℝ) * (n : ℝ) * (16 * (n : ℝ) ^ (4 * δ - 2)) =
          32 * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (4 * δ - 2)) by rw [Real.rpow_one]; ring,
        ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
      congr 2; ring
    rw [hmul_eq]
    have hinv : (n : ℝ) ^ (2 * δ - 1) ≤ (1 / 2500 : ℝ) := by
      rw [show 2 * δ - 1 = -(1 - 2 * δ) by ring, Real.rpow_neg hn_pos.le]
      calc ((n : ℝ) ^ (1 - 2 * δ))⁻¹ ≤ (2500 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1
        _ = 1 / 2500 := by norm_num
    have h3 := mul_le_mul_of_nonneg_left hinv (Real.rpow_nonneg hn_pos.le (2 * δ))
    nlinarith [Real.rpow_nonneg hn_pos.le (2 * δ)]
  linarith [Real.rpow_nonneg hn_pos.le (2 * δ)]

private lemma random_row_bin_card {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n k : ℕ} (hk : Odd k) {p : ℝ}
    {H : Ω → Finset (Fin k → Fin n)} {inc : (Fin k → Fin n) → Ω → Bool}
    (hind_inc : iIndepFun inc P) (hH_eq : ∀ ω, H ω = Finset.univ.filter fun U ↦ inc U ω = true)
    (hinc_p : ∀ U, P.real {ω | inc U ω = true} = p) (hinc_m : ∀ U, Measurable (inc U))
    (S : Fin ((k - 1) / 2) → Fin n) (i : Fin n) (r : ℕ) :
    P.real {ω | (Finset.univ.filter fun T ↦ joinOddTuple S T i ∈ H ω).card = r} =
      (((n ^ ((k - 1) / 2)).choose r : ℕ) : ℝ) * p ^ r * (1 - p) ^ (n ^ ((k - 1) / 2) - r) := by
  let N : ℕ := n ^ ((k - 1) / 2)
  let sets : Finset (Finset (Fin ((k - 1) / 2) → Fin n)) := Finset.powersetCard r Finset.univ
  have hun : {ω | (Finset.univ.filter fun T ↦ joinOddTuple S T i ∈ H ω).card = r} =
      ⋃ s ∈ sets, {ω | Finset.univ.filter (fun T ↦ joinOddTuple S T i ∈ H ω) = s} := by
    ext ω; simp [sets, Finset.mem_powersetCard]
  have hdisj : ∀ s₁ ∈ sets, ∀ s₂ ∈ sets, s₁ ≠ s₂ →
      Disjoint {ω | Finset.univ.filter (fun T ↦ joinOddTuple S T i ∈ H ω) = s₁}
               {ω | Finset.univ.filter (fun T ↦ joinOddTuple S T i ∈ H ω) = s₂} :=
    fun s₁ _ s₂ _ h ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ h (h1.symm.trans h2)
  have hm_s : ∀ s ∈ sets,
      MeasurableSet {ω | Finset.univ.filter (fun T ↦ joinOddTuple S T i ∈ H ω) = s} :=
    fun s _ ↦ by
      have heq : {ω | Finset.univ.filter (fun T ↦ joinOddTuple S T i ∈ H ω) = s} =
          ⋂ T, {ω | inc (joinOddTuple S T i) ω = decide (T ∈ s)} := by
        ext ω; simp only [Set.mem_ofPred_eq, Finset.ext_iff, Finset.mem_filter, Finset.mem_univ,
          true_and, hH_eq ω, Set.mem_iInter]
        refine forall_congr' fun T ↦ ?_
        cases inc (joinOddTuple S T i) ω <;> by_cases hT : T ∈ s <;> simp [hT]
      rw [heq]; exact MeasurableSet.iInter fun T ↦ hinc_m _ (measurableSet_singleton _)
  rw [hun, measureReal_biUnion_finset hdisj hm_s]
  have hterm : ∀ s ∈ sets,
      P.real {ω | Finset.univ.filter (fun T ↦ joinOddTuple S T i ∈ H ω) = s} =
        p ^ r * (1 - p) ^ (N - r) := fun s hs ↦ by
    have hsc : s.card = r := (Finset.mem_powersetCard.mp hs).2
    have heq : {ω | Finset.univ.filter (fun T ↦ joinOddTuple S T i ∈ H ω) = s} =
        ⋂ T, (fun ω ↦ inc (joinOddTuple S T i) ω) ⁻¹' {decide (T ∈ s)} := by
      ext ω; simp only [Set.mem_ofPred_eq, Finset.ext_iff, Finset.mem_filter, Finset.mem_univ,
        true_and, hH_eq ω, Set.mem_iInter, Set.mem_preimage]
      refine forall_congr' fun T ↦ ?_
      cases inc (joinOddTuple S T i) ω <;> by_cases hT : T ∈ s <;> simp [hT]
    have hinj : Function.Injective (fun T : Fin ((k - 1) / 2) → Fin n ↦ joinOddTuple S T i) :=
      fun T₁ T₂ h ↦ by
        have q := congrArg (joinOddTupleEquiv hk).symm h
        simp only [← joinOddTupleEquiv_apply hk, Equiv.symm_apply_apply, Prod.mk.injEq] at q
        exact q.2.1
    have hpi := (iIndepFun_iff_map_fun_eq_pi_map fun T ↦ (hinc_m _).aemeasurable).mp
      (hind_inc.precomp hinj)
    have hset_pi : (⋂ T : Fin ((k - 1) / 2) → Fin n,
          (fun ω ↦ inc (joinOddTuple S T i) ω) ⁻¹' {decide (T ∈ s)}) =
        (fun ω T ↦ inc (joinOddTuple S T i) ω) ⁻¹' {fun T ↦ decide (T ∈ s)} := by
      ext ω; simp [funext_iff]
    rw [heq, measureReal_def, hset_pi,
      ← Measure.map_apply (Measurable.of_eval fun T ↦ hinc_m _) (measurableSet_singleton _),
      hpi, Measure.pi_singleton, ENNReal.toReal_prod]
    simp_rw [Measure.map_apply (hinc_m _) (measurableSet_singleton _), ← measureReal_def]
    have hprob_t : ∀ T : Fin ((k - 1) / 2) → Fin n,
        P.real ((fun ω ↦ inc (joinOddTuple S T i) ω) ⁻¹' {decide (T ∈ s)}) =
          if T ∈ s then p else 1 - p := fun T ↦ by
      by_cases hTs : T ∈ s
      · simp only [hTs, decide_true, ↓reduceIte]; exact hinc_p _
      · simp only [hTs, decide_false, ↓reduceIte]
        have h1 : P.real ((fun ω ↦ inc (joinOddTuple S T i) ω) ⁻¹' {true}) +
            P.real ((fun ω ↦ inc (joinOddTuple S T i) ω) ⁻¹' {false}) = 1 := by
          have hu : (fun ω ↦ inc (joinOddTuple S T i) ω) ⁻¹' {true} ∪
              (fun ω ↦ inc (joinOddTuple S T i) ω) ⁻¹' {false} = Set.univ := by
            ext ω; simp only [Set.mem_union, Set.mem_preimage, Set.mem_singleton_iff,
              Set.mem_univ, iff_true]; cases inc (joinOddTuple S T i) ω <;> simp
          rw [← measureReal_union (Set.disjoint_left.mpr fun ω h1 h2 ↦ by simp_all)
            (hinc_m _ (measurableSet_singleton false)), hu, probReal_univ]
        have hinc_pt : P.real ((fun ω ↦ inc (joinOddTuple S T i) ω) ⁻¹' {true}) = p :=
          hinc_p (joinOddTuple S T i)
        linarith
    simp_rw [hprob_t, Finset.prod_ite, Finset.prod_const]
    have hf1 : (Finset.univ.filter fun T ↦ T ∈ s).card = r := by
      simpa [Finset.filter_mem_eq_inter] using hsc
    have hf2 : (Finset.univ.filter fun T ↦ T ∉ s).card = N - r := by
      have heq_sdiff : (Finset.univ.filter fun T ↦ T ∉ s) = Finset.univ \ s := by
        ext T; simp
      rw [heq_sdiff, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hsc]
    rw [hf1, hf2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
  dsimp only [N]; ring

/-- **Proposition A.2**: for an odd-$k$ ($k \ge 3$) random $k$-XOR
instance with $p = n^{-k/2 + \delta}$ ($0 < \delta < 1/2$) and $50 \le n^{1/2 - \delta}$,
$\min_{(S_1, S_2)} \|A(\psi)_{(S_1, S_2)}\|_1 \ge n^{2\delta} / 7$ with failure probability
at most $4 n^{k-1} \exp(-n^{2\delta} / 1344)$. -/
theorem random_kikuchi_minRowL1Norm_whp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n k : ℕ} [NeZero k] (hk : Odd k) (hk3 : 3 ≤ k) (hn2 : 2 ≤ n)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (h50 : 50 ≤ (n : ℝ) ^ ((1 / 2 : ℝ) - δ))
    {H : Ω → Finset (Fin k → Fin n)} {b : Ω → (Fin k → Fin n) → ℝ}
    (hR : IsRandomKXOR P ((n : ℝ) ^ (-(k : ℝ) / 2 + δ)) H b) :
    P.real {ω | minRowL1Norm (kikuchiMatrix (H ω) (b ω)) < (n : ℝ) ^ (2 * δ) / 7} ≤
      4 * (n : ℝ) ^ (k - 1) * Real.exp (-(n : ℝ) ^ (2 * δ) / 1344) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  let p : ℝ := (n : ℝ) ^ (-(k : ℝ) / 2 + δ)
  let N : ℕ := n ^ ((k - 1) / 2)
  have hNp : (N : ℝ) * p = (n : ℝ) ^ (δ - 1 / 2) := by
    have hk_sub : (((k - 1) / 2 : ℕ) : ℝ) = ((k : ℝ) - 1) / 2 := by
      obtain ⟨m, rfl⟩ := hk; have : (2 * m + 1 - 1) / 2 = m := by omega
      rw [this]; push_cast; ring
    dsimp only [N, p]
    rw [Nat.cast_pow, ← Real.rpow_natCast (n : ℝ) ((k - 1) / 2), hk_sub, ← Real.rpow_add hn_pos]
    congr 1; ring
  have hNp_le : (N : ℝ) * p ≤ 1 / 50 := by
    rw [hNp, show δ - 1 / 2 = -((1 / 2 : ℝ) - δ) by ring, Real.rpow_neg hn_pos.le]
    calc ((n : ℝ) ^ ((1 / 2 : ℝ) - δ))⁻¹ ≤ (50 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h50
      _ = 1 / 50 := by norm_num
  have hN_ge50 : (50 : ℝ) ≤ (N : ℝ) := by
    have h1 : (n : ℝ) ^ ((1 / 2 : ℝ) - δ) ≤ (n : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have h2 : (n : ℝ) ≤ (N : ℝ) := by
      have : n ≤ N := by
        simpa [N, pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ n) (show 1 ≤
          (k - 1) / 2 by omega)
      exact_mod_cast this
    rw [Real.rpow_one] at h1; linarith
  have hN2p2 : (N : ℝ) ^ 2 * p ^ 2 = (n : ℝ) ^ (2 * δ - 1) := by
    rw [← mul_pow, hNp, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le]
    congr 1; push_cast; ring
  have h1p_pow : ∀ m : ℕ, m ≤ N → (49 / 50 : ℝ) ≤ (1 - p) ^ m := fun m hm ↦ by
    have hp0 : 0 ≤ p := by positivity
    have hp1 : p ≤ 1 := by
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
      nlinarith
    have hbern : 1 - (m : ℝ) * p ≤ (1 - p) ^ m := by
      simpa [sub_eq_add_neg, mul_neg] using
        one_add_mul_le_pow (show (-2 : ℝ) ≤ -p by linarith) m
    have hmp : (m : ℝ) * p ≤ (N : ℝ) * p := mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hp0
    linarith
  -- Per-row bound: `P.real {ω | rowL1Norm A u ≤ n^{2δ} / 7} ≤ 4 * exp(-n^{2δ} / 1344)`!
  obtain ⟨inc, _, μ_inc, _, hprobP, hind_inc, hH_eq, _, hμ_pi, hinc_p, hinc_m, _, _⟩ :=
    isRandomKXOR_law_decomposition hR
  have hper_row : ∀ u : PairIdx n k,
      P.real {ω | rowL1Norm (kikuchiMatrix (H ω) (b ω)) u ≤ (n : ℝ) ^ (2 * δ) / 7} ≤
        4 * Real.exp (-(n : ℝ) ^ (2 * δ) / 1344) := by
    intro u
    let isGood := rowIsGood u
    let goodSet := rowGoodSet u
    let sliceT := rowSliceT u
    let cleanSet := rowCleanSet u
    let GoodRowH : Finset (Fin k → Fin n) → Prop := fun H₀ ↦
      (1 / 3 : ℝ) * (n : ℝ) ^ (2 * δ) ≤ ((cleanSet H₀).card : ℝ)
    -- Step 1: Conditional sign bound on `GoodRowH`:
    have hcond : ∀ H₀, GoodRowH H₀ →
        (Measure.pi fun _ : Fin k → Fin n ↦ rademacherMeasure).real
          {s | rowL1Norm (kikuchiMatrix H₀ (fun U ↦ if U ∈ H₀ then s U else 0)) u ≤
            (n : ℝ) ^ (2 * δ) / 7} ≤
          Real.exp (-(n : ℝ) ^ (2 * δ) / 1344) := by
      intro H₀ hgood
      -- Pick `T₁ j, T₂ j` for each `j ∈ cleanSet H₀`:
      have hpick : ∀ j : Fin n, j ∈ cleanSet H₀ →
          ∃ T₁ T₂ : Fin ((k - 1) / 2) → Fin n,
            ¬ (u.1 = u.2 ∧ T₁ = T₂) ∧
            joinOddTuple u.1 T₁ j ∈ H₀ ∧ joinOddTuple u.2 T₂ j ∈ H₀ ∧
            joinOddTuple u.1 T₁ j ≠ joinOddTuple u.2 T₂ j ∧
            T₁ ∈ sliceT H₀ j ∧ T₂ ∈ sliceT H₀ j := by
        intro j hj
        have hgj : isGood H₀ j := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
        dsimp only [isGood, rowIsGood] at hgj
        by_cases hu : u.1 = u.2
        · simp only [hu, ↓reduceIte] at hgj
          obtain ⟨T₁, T₂, hne, hset⟩ := Finset.card_eq_two.mp hgj
          have h1 : joinOddTuple u.1 T₁ j ∈ H₀ := by
            have hm : T₁ ∈ Finset.univ.filter (fun T ↦ joinOddTuple u.2 T j ∈ H₀) :=
              hset ▸ Finset.mem_insert_self _ _
            exact hu ▸ (Finset.mem_filter.mp hm).2
          have h2 : joinOddTuple u.1 T₂ j ∈ H₀ := by
            have hm : T₂ ∈ Finset.univ.filter (fun T ↦ joinOddTuple u.2 T j ∈ H₀) :=
              hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            exact hu ▸ (Finset.mem_filter.mp hm).2
          refine ⟨T₁, T₂, fun h ↦ hne h.2, h1, hu ▸ h2, fun heq ↦ hne ?_,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h2⟩⟩
          have q := congrArg (joinOddTupleEquiv hk).symm heq
          simp only [← joinOddTupleEquiv_apply hk, Equiv.symm_apply_apply, Prod.mk.injEq] at q
          exact q.2.1
        · simp only [hu, ↓reduceIte] at hgj
          obtain ⟨T₁, h1s⟩ := Finset.card_eq_one.mp hgj.1
          obtain ⟨T₂, h2s⟩ := Finset.card_eq_one.mp hgj.2
          have h1 : joinOddTuple u.1 T₁ j ∈ H₀ := by
            have hm : T₁ ∈ Finset.univ.filter (fun T ↦ joinOddTuple u.1 T j ∈ H₀) :=
              h1s ▸ Finset.mem_singleton_self _
            exact (Finset.mem_filter.mp hm).2
          have h2 : joinOddTuple u.2 T₂ j ∈ H₀ := by
            have hm : T₂ ∈ Finset.univ.filter (fun T ↦ joinOddTuple u.2 T j ∈ H₀) :=
              h2s ▸ Finset.mem_singleton_self _
            exact (Finset.mem_filter.mp hm).2
          refine ⟨T₁, T₂, fun h ↦ hu h.1, h1, h2, fun heq ↦ hu ?_,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h2⟩⟩
          have q := congrArg (joinOddTupleEquiv hk).symm heq
          simp only [← joinOddTupleEquiv_apply hk, Equiv.symm_apply_apply, Prod.mk.injEq] at q
          exact q.1
      let T₁ : Fin n → Fin ((k - 1) / 2) → Fin n :=
        fun j ↦ if h : j ∈ cleanSet H₀ then (hpick j h).choose else u.1
      let T₂ : Fin n → Fin ((k - 1) / 2) → Fin n :=
        fun j ↦ if h : j ∈ cleanSet H₀ then (hpick j h).choose_spec.choose else u.1
      have hspec : ∀ j (h : j ∈ cleanSet H₀), ¬ (u.1 = u.2 ∧ T₁ j = T₂ j) ∧
          joinOddTuple u.1 (T₁ j) j ∈ H₀ ∧ joinOddTuple u.2 (T₂ j) j ∈ H₀ ∧
          joinOddTuple u.1 (T₁ j) j ≠ joinOddTuple u.2 (T₂ j) j ∧
          T₁ j ∈ sliceT H₀ j ∧ T₂ j ∈ sliceT H₀ j := fun j h ↦ by
        simp only [T₁, T₂, h, ↓reduceDIte]; exact (hpick j h).choose_spec.choose_spec
      have htail := random_row_signs_lower_tail hk H₀ u (cleanSet H₀) T₁ T₂
        (fun j hj ↦ (hspec j hj).1)
        (fun j hj ↦ ⟨(hspec j hj).2.1, (hspec j hj).2.2.1⟩)
        (fun j hj ↦ (hspec j hj).2.2.2.1)
        (fun j hj ↦ by
          have hcl := (Finset.mem_filter.mp hj).2
          have hm1 := (hspec j hj).2.2.2.2.1; have hm2 := (hspec j hj).2.2.2.2.2
          exact ⟨fun h ↦ hcl.1 (h ▸ hm1), fun h ↦ hcl.2.1 (h ▸ hm1),
            fun h ↦ hcl.1 (h ▸ hm2), fun h ↦ hcl.2.1 (h ▸ hm2)⟩)
        (fun i hi j hj hne ↦ by
          have hdi : Disjoint (sliceT H₀ i) (sliceT H₀ j) := by
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact (Finset.mem_filter.mp hj).2.2.2 i (Finset.mem_filter.mp hi).1 hlt
            · exact ((Finset.mem_filter.mp hi).2.2.2 j (Finset.mem_filter.mp hj).1 hgt).symm
          have hi1 := (hspec i hi).2.2.2.2.1; have hi2 := (hspec i hi).2.2.2.2.2
          have hj1 := (hspec j hj).2.2.2.2.1; have hj2 := (hspec j hj).2.2.2.2.2
          exact ⟨fun h ↦ Finset.disjoint_left.mp hdi hi1 (h ▸ hj1),
            fun h ↦ Finset.disjoint_left.mp hdi hi1 (h ▸ hj2),
            fun h ↦ Finset.disjoint_left.mp hdi hi2 (h ▸ hj1),
            fun h ↦ Finset.disjoint_left.mp hdi hi2 (h ▸ hj2)⟩)
        ((n : ℝ) ^ (2 * δ) / 7)
      refine htail.trans (Real.exp_le_exp.mpr ?_)
      linarith [hgood]
    -- Step 2: Bound `P.real {ω | ¬ GoodRowH (H ω)} ≤ 3 * exp(-n^{2δ} / 1344)`:
    -- First compute `P.real {ω | isGood (H ω) i}` for every `i : Fin n`:
    let sliceBlock : Fin n → Finset (Fin k → Fin n) :=
      fun i ↦ Finset.univ.filter fun U ↦ lastCoord U = i
    have hdisj_blk : ∀ i₁ i₂ : Fin n, i₁ ≠ i₂ → Disjoint (sliceBlock i₁) (sliceBlock i₂) :=
      fun i₁ i₂ h ↦ Finset.disjoint_left.mpr fun U h1 h2 ↦
        h (((Finset.mem_filter.mp h1).2).symm.trans (Finset.mem_filter.mp h2).2)
    -- Exact probability of a single-tuple `Bin(N, p)` having cardinality `r` (`r = 1` or `r = 2`):
    have hbin1 : ∀ (S : Fin ((k - 1) / 2) → Fin n) (i : Fin n),
        P.real {ω | (Finset.univ.filter fun T ↦ joinOddTuple S T i ∈ H ω).card = 1} =
          (N : ℝ) * p * (1 - p) ^ (N - 1) := fun S i ↦ by
      simpa [N, Nat.choose_one_right, pow_one] using
        random_row_bin_card hk hind_inc hH_eq hinc_p hinc_m S i 1
    have hbin2 : ∀ (S : Fin ((k - 1) / 2) → Fin n) (i : Fin n),
        P.real {ω | (Finset.univ.filter fun T ↦ joinOddTuple S T i ∈ H ω).card = 2} =
          ((N.choose 2 : ℕ) : ℝ) * p ^ 2 * (1 - p) ^ (N - 2) := fun S i ↦
      random_row_bin_card hk hind_inc hH_eq hinc_p hinc_m S i 2
    have hq_bounds : ∀ i : Fin n,
        (9 / 20 : ℝ) * (n : ℝ) ^ (2 * δ - 1) ≤ P.real {ω | isGood (H ω) i} ∧
        P.real {ω | isGood (H ω) i} ≤ (n : ℝ) ^ (2 * δ - 1) := fun i ↦ by
      dsimp only [isGood, rowIsGood]
      by_cases hu : u.1 = u.2
      · simp only [hu, ↓reduceIte]
        rw [hbin2 u.2 i]
        have hch2 : ((N.choose 2 : ℕ) : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
          rw [Nat.choose_two_right]
          have h2 : 2 ∣ N * (N - 1) := even_iff_two_dvd.mp (Nat.even_mul_pred_self N)
          rw [Nat.cast_div h2 (by norm_num), Nat.cast_mul, Nat.cast_sub (by
            have : 1 ≤ N := Nat.one_le_pow _ _ (by omega); exact this), Nat.cast_one]
          norm_num
        rw [hch2]
        have hN1_nn : (0 : ℝ) ≤ (N : ℝ) - 1 := by linarith
        have h1p_nn : (0 : ℝ) ≤ 1 - p := by
          have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
          nlinarith
        constructor
        · have hN1 : (49 / 50 : ℝ) * (N : ℝ) ≤ (N : ℝ) - 1 := by linarith
          have hp1 : (49 / 50 : ℝ) ≤ (1 - p) ^ (N - 2) := h1p_pow (N - 2) (Nat.sub_le N 2)
          have hlb : (49 / 50 : ℝ) * (49 / 50 : ℝ) * ((N : ℝ) ^ 2 * p ^ 2 / 2) ≤
              (N : ℝ) * ((N : ℝ) - 1) / 2 * p ^ 2 * (1 - p) ^ (N - 2) := by
            have h1 : (49 / 50 : ℝ) * ((N : ℝ) ^ 2 / 2) ≤ (N : ℝ) * ((N : ℝ) - 1) / 2 := by
              nlinarith
            have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg p)
            have h3 := mul_le_mul h2 hp1 (by norm_num) (by positivity)
            linarith
          rw [hN2p2] at hlb; linarith [show (0 : ℝ) ≤ (n : ℝ) ^ (2 * δ - 1) by positivity]
        · have h1p_le1 : (1 - p) ^ (N - 2) ≤ 1 :=
            pow_le_one₀ h1p_nn (by linarith [show (0 : ℝ) ≤ p by positivity])
          have hub : (N : ℝ) * ((N : ℝ) - 1) / 2 * p ^ 2 * (1 - p) ^ (N - 2) ≤
            (N : ℝ) ^ 2 * p ^ 2 := by
            have h1 : (N : ℝ) * ((N : ℝ) - 1) / 2 ≤ (N : ℝ) ^ 2 := by nlinarith
            calc (N : ℝ) * ((N : ℝ) - 1) / 2 * p ^ 2 * (1 - p) ^ (N - 2)
                ≤ (N : ℝ) * ((N : ℝ) - 1) / 2 * p ^ 2 * 1 :=
                  mul_le_mul_of_nonneg_left h1p_le1 (by positivity)
              _ ≤ (N : ℝ) ^ 2 * p ^ 2 := by
                  rw [mul_one]; exact mul_le_mul_of_nonneg_right h1 (sq_nonneg p)
          rwa [hN2p2] at hub
      · simp only [hu, ↓reduceIte]
        have hind_12 : IndepFun
            (fun ω ↦ (Finset.univ.filter fun T ↦ joinOddTuple u.1 T i ∈ H ω).card)
            (fun ω ↦ (Finset.univ.filter fun T ↦ joinOddTuple u.2 T i ∈ H ω).card) P := by
          let B₁ : Finset (Fin k → Fin n) := Finset.univ.image fun T ↦ joinOddTuple u.1 T i
          let B₂ : Finset (Fin k → Fin n) := Finset.univ.image fun T ↦ joinOddTuple u.2 T i
          have hdisj12 : Disjoint B₁ B₂ := Finset.disjoint_left.mpr fun U h1 h2 ↦ by
            obtain ⟨T₁, _, rfl⟩ := Finset.mem_image.mp h1
            obtain ⟨T₂, _, heq⟩ := Finset.mem_image.mp h2
            have q := congrArg (joinOddTupleEquiv hk).symm heq
            simp only [← joinOddTupleEquiv_apply hk, Equiv.symm_apply_apply, Prod.mk.injEq] at q
            exact hu q.1.symm
          let idx2 : Bool → Finset (Fin k → Fin n) := fun b ↦ if b then B₂ else B₁
          have hblk := iIndepFun_slice_comp hind_inc hinc_m idx2
            (fun b₁ b₂ h ↦ by cases b₁ <;> cases b₂ <;> simp_all [idx2, hdisj12.symm])
            (fun b f ↦ (Finset.univ.filter fun T : Fin ((k - 1) / 2) → Fin n ↦
              f ⟨joinOddTuple (if b then u.2 else u.1) T i, by
                cases b <;> [exact Finset.mem_image_of_mem _ (Finset.mem_univ _);
                  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)]⟩ = true).card)
            (fun _ ↦ measurable_of_finite _)
          simpa [hH_eq] using hblk.indepFun (show false ≠ true by simp)
        have hm1 : MeasurableSet {ω | (Finset.univ.filter fun T ↦ joinOddTuple u.1 T i ∈ H ω).card =
          1} := by
          have : {ω | (Finset.univ.filter fun T ↦ joinOddTuple u.1 T i ∈ H ω).card = 1} =
              (fun ω ↦ (Finset.univ.filter fun T ↦ joinOddTuple u.1 T i ∈ H ω).card) ⁻¹' {1} := rfl
          rw [this]
          exact ((Finset.measurable_sum _ fun T _ ↦
            Measurable.ite (hinc_m _ (measurableSet_singleton true))
              measurable_const measurable_const)
            |> fun hm ↦ by
              have hcard_eq :
                  (fun ω ↦ (Finset.univ.filter fun T ↦ joinOddTuple u.1 T i ∈ H ω).card) =
                  fun ω ↦ ∑ T : Fin ((k - 1) / 2) →
                    Fin n, if inc (joinOddTuple u.1 T i) ω = true then 1 else 0 :=
                funext fun ω ↦ by simp [hH_eq ω]
              rw [hcard_eq]; exact hm (measurableSet_singleton 1))
        have hm2 : MeasurableSet {ω | (Finset.univ.filter fun T ↦ joinOddTuple u.2 T i ∈ H ω).card =
          1} := by
          have hcard_eq : (fun ω ↦ (Finset.univ.filter fun T ↦ joinOddTuple u.2 T i ∈ H ω).card) =
              fun ω ↦ ∑ T : Fin ((k - 1) / 2) →
                Fin n, if inc (joinOddTuple u.2 T i) ω = true then 1 else 0 :=
            funext fun ω ↦ by simp [hH_eq ω]
          exact (hcard_eq ▸ Finset.measurable_sum _ fun T _ ↦
            Measurable.ite (hinc_m _ (measurableSet_singleton true))
              measurable_const measurable_const)
            (measurableSet_singleton 1)
        have hprod_p : P.real {ω | (Finset.univ.filter fun T ↦ joinOddTuple u.1 T i ∈ H ω).card =
          1 ∧
            (Finset.univ.filter fun T ↦ joinOddTuple u.2 T i ∈ H ω).card = 1} =
            ((N : ℝ) * p * (1 - p) ^ (N - 1)) ^ 2 := by
          have hmul : P.real (((fun ω ↦ (Finset.univ.filter fun T ↦
                joinOddTuple u.1 T i ∈ H ω).card) ⁻¹' {1}) ∩
              ((fun ω ↦ (Finset.univ.filter fun T ↦
                joinOddTuple u.2 T i ∈ H ω).card) ⁻¹' {1})) =
              P.real ((fun ω ↦ (Finset.univ.filter fun T ↦
                joinOddTuple u.1 T i ∈ H ω).card) ⁻¹' {1}) *
              P.real ((fun ω ↦ (Finset.univ.filter fun T ↦
                joinOddTuple u.2 T i ∈ H ω).card) ⁻¹' {1}) := by
            simp only [measureReal_def, hind_12.measure_inter_preimage_eq_mul {1} {1}
              (measurableSet_singleton 1) (measurableSet_singleton 1), ENNReal.toReal_mul]
          rw [show {ω | (Finset.univ.filter fun T ↦ joinOddTuple u.1 T i ∈ H ω).card = 1 ∧
              (Finset.univ.filter fun T ↦ joinOddTuple u.2 T i ∈ H ω).card = 1} =
              ((fun ω ↦ (Finset.univ.filter fun T ↦ joinOddTuple u.1 T i ∈ H ω).card) ⁻¹' {1}) ∩
              ((fun ω ↦ (Finset.univ.filter fun T ↦ joinOddTuple u.2 T i ∈ H ω).card) ⁻¹' {1})
              by rfl, hmul]
          change P.real {ω | (Finset.univ.filter fun T ↦ joinOddTuple u.1 T i ∈ H ω).card = 1} *
              P.real {ω | (Finset.univ.filter fun T ↦ joinOddTuple u.2 T i ∈ H ω).card = 1} = _
          rw [hbin1 u.1 i, hbin1 u.2 i, sq]
        rw [hprod_p]
        have h1p_nn : (0 : ℝ) ≤ 1 - p := by
          have hN1 : (1 : ℝ) ≤ (N : ℝ) := by linarith
          nlinarith
        constructor
        · have hp1 : (49 / 50 : ℝ) ≤ (1 - p) ^ (N - 1) := h1p_pow (N - 1) (Nat.sub_le N 1)
          have hlb : (49 / 50 : ℝ) ^ 2 * ((N : ℝ) ^ 2 * p ^ 2) ≤
            ((N : ℝ) * p * (1 - p) ^ (N - 1)) ^ 2 := by
            have := pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_left hp1 (by positivity : (0 : ℝ) ≤ (N : ℝ) * p)) 2
            linarith
          rw [hN2p2] at hlb; linarith [show (0 : ℝ) ≤ (n : ℝ) ^ (2 * δ - 1) by positivity]
        · have h1p_le1 : (1 - p) ^ (N - 1) ≤ 1 :=
            pow_le_one₀ h1p_nn (by linarith [show (0 : ℝ) ≤ p by positivity])
          have hub : ((N : ℝ) * p * (1 - p) ^ (N - 1)) ^ 2 ≤ (N : ℝ) ^ 2 * p ^ 2 := by
            have := pow_le_pow_left₀ (by positivity)
              (mul_le_of_le_one_right (by positivity : (0 : ℝ) ≤ (N : ℝ) * p) h1p_le1) 2
            linarith
          rwa [hN2p2] at hub
    -- Independence of `i ↦ isGood (H ω) i` across `i : Fin n`:
    let Yg : Fin n → Ω → ℝ := fun i ω ↦ if isGood (H ω) i then 1 else 0
    have hYg_ind : iIndepFun Yg P := by
      have hlc : ∀ (S T : Fin ((k - 1) / 2) →
        Fin n) (i : Fin n), joinOddTuple S T i ∈ sliceBlock i :=
        fun S T i ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, lastCoord_joinOddTuple hk S T i⟩
      have h1 := iIndepFun_slice_comp hind_inc hinc_m sliceBlock hdisj_blk
        (fun i f ↦ if (if u.1 =
          u.2 then (Finset.univ.filter fun T ↦ f ⟨joinOddTuple u.1 T i, hlc _ _ i⟩ = true).card = 2
          else (Finset.univ.filter fun T ↦ f ⟨joinOddTuple u.1 T i, hlc _ _ i⟩ = true).card = 1 ∧
               (Finset.univ.filter fun T ↦ f ⟨joinOddTuple u.2 T i, hlc _ _ i⟩ = true).card =
                 1) then (1 : ℝ) else 0)
        (fun _ ↦ measurable_of_finite _)
      exact h1.congr fun i ↦ Filter.Eventually.of_forall fun ω ↦ by
        simp [Yg, isGood, rowIsGood, hH_eq ω]
    have hYg_m : ∀ i, Measurable (Yg i) := fun i ↦ by
      have hlc : ∀ (S T : Fin ((k - 1) / 2) → Fin n), joinOddTuple S T i ∈ sliceBlock i :=
        fun S T ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, lastCoord_joinOddTuple hk S T i⟩
      let g : (↥(sliceBlock i) → Bool) → ℝ := fun f ↦
        if (if u.1 = u.2 then (Finset.univ.filter fun T ↦ f ⟨joinOddTuple u.1 T i, hlc _ _⟩ =
          true).card = 2
          else (Finset.univ.filter fun T ↦ f ⟨joinOddTuple u.1 T i, hlc _ _⟩ = true).card = 1 ∧
               (Finset.univ.filter fun T ↦ f ⟨joinOddTuple u.2 T i, hlc _ _⟩ = true).card =
                 1) then 1 else 0
      rw [show Yg i =
        fun ω ↦ g (fun U ↦ inc U.1 ω) from funext fun ω ↦ by
          simp [Yg, g, isGood, rowIsGood, hH_eq ω]]
      exact (measurable_of_finite g).comp (Measurable.of_eval fun U ↦ hinc_m U.1)
    have hYg_int : ∀ i, ∫ ω, Yg i ω ∂P = P.real {ω | isGood (H ω) i} := fun i ↦ by
      have hSm : MeasurableSet {ω | isGood (H ω) i} := by
        have : {ω | isGood (H ω) i} = (Yg i) ⁻¹' {1} := by ext ω; simp [Yg]
        rw [this]; exact hYg_m i (measurableSet_singleton 1)
      rw [show Yg i = Set.indicator {ω | isGood (H ω) i} (1 : Ω → ℝ) from by
            ext ω; simp [Yg, Set.indicator],
        integral_indicator_one hSm]
    have hgood_lo : P.real {ω | ((goodSet (H ω)).card : ℝ) ≤ (11 / 30 : ℝ) * (n : ℝ) ^ (2 * δ)} ≤
        Real.exp (-(n : ℝ) ^ (2 * δ) / 1344) := by
      have hmean : (9 / 20 : ℝ) * (n : ℝ) ^ (2 * δ) ≤ ∑ i : Fin n, ∫ ω, Yg i ω ∂P := by
        simp_rw [hYg_int]
        calc (9 / 20 : ℝ) * (n : ℝ) ^ (2 * δ) =
          (n : ℝ) * ((9 / 20 : ℝ) * (n : ℝ) ^ (2 * δ - 1)) := by
              rw [show (n : ℝ) * ((9 / 20 : ℝ) * (n : ℝ) ^ (2 * δ - 1)) =
                (9 / 20 : ℝ) * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (2 * δ -
                  1)) by rw [Real.rpow_one]; ring,
                ← Real.rpow_add hn_pos]; congr 2; ring
          _ = ∑ _i : Fin n, (9 / 20 : ℝ) * (n : ℝ) ^ (2 * δ - 1) := by
            simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ i : Fin n, P.real {ω | isGood (H ω) i} :=
            Finset.sum_le_sum fun i _ ↦ (hq_bounds i).1
      have hch := chernoff_lower_quarter_indep hYg_ind hYg_m (μ := (9 / 20 : ℝ) * (n : ℝ) ^ (2 * δ))
        (t := (11 / 30 : ℝ) * (n : ℝ) ^ (2 * δ))
        (fun i ω ↦ by dsimp only [Yg]; split_ifs <;> norm_num) hmean
      have hset : {ω | ((goodSet (H ω)).card : ℝ) ≤ (11 / 30 : ℝ) * (n : ℝ) ^ (2 * δ)} =
          {ω | ∑ i : Fin n, Yg i ω ≤ (11 / 30 : ℝ) * (n : ℝ) ^ (2 * δ)} := by
        ext ω; simp [goodSet, rowGoodSet, isGood, Yg]
      rw [hset]
      refine hch.trans (Real.exp_le_exp.mpr ?_)
      have hnn : 0 ≤ (n : ℝ) ^ (2 * δ) := by positivity
      linarith
    have hgood_hi : P.real {ω | 3 * (n : ℝ) ^ (2 * δ) ≤ ((goodSet (H ω)).card : ℝ)} ≤
        Real.exp (-(n : ℝ) ^ (2 * δ) / 1344) := by
      have hmean : (∑ i : Fin n, ∫ ω, Yg i ω ∂P) ≤ (n : ℝ) ^ (2 * δ) := by
        simp_rw [hYg_int]
        calc (∑ i : Fin n, P.real {ω | isGood (H ω) i}) ≤ ∑ _i : Fin n, (n : ℝ) ^ (2 * δ - 1) :=
              Finset.sum_le_sum fun i _ ↦ (hq_bounds i).2
          _ = (n : ℝ) * (n : ℝ) ^ (2 * δ - 1) := by simp [Finset.sum_const, nsmul_eq_mul]
          _ = (n : ℝ) ^ (2 * δ) := by
            conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
            rw [← Real.rpow_add hn_pos]; congr 1; ring
      have hch := chernoff_upper_bounded_indep hYg_ind hYg_m (M := 1) (μ := (n : ℝ) ^ (2 * δ))
        (t := 3 * (n : ℝ) ^ (2 * δ)) (by norm_num)
        (fun i ω ↦ by dsimp only [Yg]; split_ifs <;> norm_num) hmean
      have hset : {ω | 3 * (n : ℝ) ^ (2 * δ) ≤ ((goodSet (H ω)).card : ℝ)} =
          {ω | 3 * (n : ℝ) ^ (2 * δ) ≤ ∑ i : Fin n, Yg i ω} := by
        ext ω; simp [goodSet, rowGoodSet, isGood, Yg]
      rw [hset]
      refine hch.trans (Real.exp_le_exp.mpr ?_)
      have hnn : 0 ≤ (n : ℝ) ^ (2 * δ) := by positivity
      linarith
    have hcoll_tail :
        P.real {ω | ((goodSet (H ω)).card : ℝ) ≤ 3 * (n : ℝ) ^ (2 * δ) ∧
          (1 / 30 : ℝ) * (n : ℝ) ^ (2 * δ) ≤
            ((goodSet (H ω)).card : ℝ) - ((cleanSet (H ω)).card : ℝ)} ≤
        Real.exp (-(n : ℝ) ^ (2 * δ) / 1344) :=
      random_row_coll_tail hk hk3 hn2 hδ0 h50 hR u
    have hBadH_row : P.real {ω | ¬ GoodRowH (H ω)} ≤ 3 * Real.exp (-(n : ℝ) ^ (2 * δ) / 1344) := by
      have hsub : {ω | ¬ GoodRowH (H ω)} ⊆
          {ω | ((goodSet (H ω)).card : ℝ) ≤ (11 / 30 : ℝ) * (n : ℝ) ^ (2 * δ)} ∪
          ({ω | 3 * (n : ℝ) ^ (2 * δ) ≤ ((goodSet (H ω)).card : ℝ)} ∪
           {ω | ((goodSet (H ω)).card : ℝ) ≤ 3 * (n : ℝ) ^ (2 * δ) ∧
             (1 / 30 : ℝ) * (n : ℝ) ^ (2 * δ) ≤
               ((goodSet (H ω)).card : ℝ) - ((cleanSet (H ω)).card : ℝ)}) := by
        intro ω hω
        dsimp only [GoodRowH, Set.mem_ofPred_eq] at hω; push Not at hω
        by_cases h1 : ((goodSet (H ω)).card : ℝ) ≤ (11 / 30 : ℝ) * (n : ℝ) ^ (2 * δ)
        · exact Or.inl h1
        · right
          by_cases h2 : 3 * (n : ℝ) ^ (2 * δ) ≤ ((goodSet (H ω)).card : ℝ)
          · exact Or.inl h2
          · exact Or.inr ⟨le_of_not_ge h2, by linarith⟩
      exact ((measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
        (add_le_add le_rfl (measureReal_union_le _ _)))).trans (by
          linarith [hgood_lo, hgood_hi, hcoll_tail])
    have hBad_m : ∀ H₀, MeasurableSet {s : (Fin k → Fin n) →
      ℝ | rowL1Norm (kikuchiMatrix H₀ s) u ≤ (n : ℝ) ^ (2 * δ) / 7} := by
      intro H₀
      have hmeas : Measurable (fun s : (Fin k → Fin n) → ℝ ↦ rowL1Norm (kikuchiMatrix H₀ s) u) := by
        rw [show (fun s ↦ rowL1Norm (kikuchiMatrix H₀ s) u) =
          fun s ↦ ∑ v : PairIdx n k, |kikuchiMatrix H₀ s u v| from
          funext fun _ ↦ rowL1Norm_def _ u]
        refine Finset.measurable_fun_sum _ fun v _ ↦ continuous_abs.measurable.comp ?_
        simp_rw [kikuchiMatrix_apply]; split_ifs
        · exact measurable_const
        · refine Finset.measurable_fun_sum _ fun i _ ↦ Measurable.add ?_ ?_ <;> exact (by
            have hm : ∀ U, Measurable (fun s : (Fin k → Fin n) → ℝ ↦ zeroExtendSigns H₀ s U) :=
              fun U ↦ by
              by_cases hU : U ∈ H₀ <;> [simpa [zeroExtendSigns_def, hU] using measurable_pi_apply U;
                simp [hU]]
            exact (hm _).mul (hm _))
      exact measurableSet_le hmeas measurable_const
    exact (isRandomKXOR_cond_bound hR GoodRowH _ hBad_m (Real.exp_pos _).le hcond).trans
      (by linarith [hBadH_row])
  -- Union bound over all `n^{k-1}` rows `u : PairIdx n k`:
  have hsub_all : {ω | minRowL1Norm (kikuchiMatrix (H ω) (b ω)) < (n : ℝ) ^ (2 * δ) / 7} ⊆
      ⋃ u : PairIdx n k, {ω | rowL1Norm (kikuchiMatrix (H ω) (b ω)) u ≤ (n : ℝ) ^ (2 * δ) / 7} := by
    intro ω hω
    obtain ⟨u₀, hu₀⟩ : ∃ u₀ : PairIdx n k, rowL1Norm (kikuchiMatrix (H ω) (b ω)) u₀ =
        minRowL1Norm (kikuchiMatrix (H ω) (b ω)) := by
      have hne : (Finset.univ : Finset (PairIdx n k)).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨(fun _ ↦ ⟨0, by omega⟩, fun _ ↦ ⟨0, by omega⟩)⟩
      obtain ⟨u₀, _, hu₀⟩ :=
        Finset.exists_min_image Finset.univ (rowL1Norm (kikuchiMatrix (H ω) (b ω))) hne
      refine ⟨u₀, le_antisymm ?_ ?_⟩
      · rw [minRowL1Norm_def]
        simp only [hne, ↓reduceDIte]
        exact Finset.le_inf' _ _ fun v _ ↦ hu₀ v (Finset.mem_univ v)
      · exact minRowL1Norm_le _ u₀
    exact Set.mem_iUnion.mpr ⟨u₀, by dsimp only [Set.mem_ofPred_eq] at hω ⊢; linarith⟩
  calc P.real {ω | minRowL1Norm (kikuchiMatrix (H ω) (b ω)) < (n : ℝ) ^ (2 * δ) / 7}
      ≤ ∑ u : PairIdx n k, P.real {ω | rowL1Norm (kikuchiMatrix (H ω) (b ω)) u ≤
        (n : ℝ) ^ (2 * δ) / 7} :=
        (measureReal_mono hsub_all).trans (measureReal_iUnion_fintype_le _)
    _ ≤ ∑ _u : PairIdx n k, 4 * Real.exp (-(n : ℝ) ^ (2 * δ) / 1344) :=
      Finset.sum_le_sum fun u _ ↦ hper_row u
    _ = 4 * (n : ℝ) ^ (k - 1) * Real.exp (-(n : ℝ) ^ (2 * δ) / 1344) := by
        simp [Finset.sum_const, Fintype.card_congr (pairIdxEquivTuple hk), nsmul_eq_mul]; ring

/-! ### 5. Lemma 3.7: Existence of Random $(\delta / 2)$-Spectral Certificates -/

/-- **Lemma 3.7**: for an odd-$k$ ($k \ge 3$) random
$k$-XOR instance with $p = n^{-k/2 + \delta}$ ($0 < \delta < 1/2$), $50 \le n^{1/2 - \delta}$,
and $2688 k^2 \log^3 n \le n^{\delta / 2}$, $A(\psi)$ is a $(\delta / 2)$-spectral certificate
with high probability. -/
theorem exists_random_spectral_certificate_whp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n k : ℕ} [NeZero k] (hk : Odd k) (hk3 : 3 ≤ k) (hn2 : 2 ≤ n)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 2) (h50 : 50 ≤ (n : ℝ) ^ ((1 / 2 : ℝ) - δ))
    {H : Ω → Finset (Fin k → Fin n)} {b : Ω → (Fin k → Fin n) → ℝ}
    (hR : IsRandomKXOR P ((n : ℝ) ^ (-(k : ℝ) / 2 + δ)) H b)
    (hlog : 2688 * (k : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) ^ (δ / 2)) :
    P.real {ω | ¬ IsDeltaSpectralCertificate (H ω) (b ω) (δ / 2)} ≤
      2 * (n : ℝ) ^ (-(10 : ℝ) * (k : ℝ)) +
      2 * (n : ℝ) ^ (k -
        1) * Real.exp (-(n : ℝ) ^ (2 * δ) / (128 * (k : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 2)) +
      1 / (n : ℝ) +
      4 * (n : ℝ) ^ (k - 1) * Real.exp (-(n : ℝ) ^ (2 * δ) / 1344) := by
  obtain ⟨_, _, _, _, hprobP, _, _, _, _, _, _, _, _⟩ := isRandomKXOR_law_decomposition hR
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hlog2 : (2 / 3 : ℝ) ≤ Real.log 2 := by
    have h1 : Real.exp (2 / 3) ≤ 2 := by
      have h3 : Real.exp (2 / 3) ^ 3 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      have hlt : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
      have h2 : Real.exp 2 < 8 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
      nlinarith [Real.exp_pos (2 / 3), sq_nonneg (Real.exp (2 / 3) - 2)]
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hlog_ge : (2 / 3 : ℝ) ≤ Real.log (n : ℝ) :=
    hlog2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn2))
  have hlog_64 : 64 * (k : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) ^ (δ / 2) := by
    have hnn : 0 ≤ (k : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 3 := by positivity
    linarith
  have hnorm_tail := random_kikuchi_spectral_norm_whp hk hk3 hn2 hδ0 hδ1 hR hlog_64
  have hdeg_tail := random_kikuchi_minRowL1Norm_whp hk hk3 hn2 hδ0 hδ1 h50 hR
  have hsub : {ω | ¬ IsDeltaSpectralCertificate (H ω) (b ω) (δ / 2)} ⊆
      {ω | 384 * (k : ℝ) * (n : ℝ) ^ δ * Real.log (n : ℝ) ≤ ‖kikuchiMatrix (H ω) (b ω)‖} ∪
      {ω | minRowL1Norm (kikuchiMatrix (H ω) (b ω)) < (n : ℝ) ^ (2 * δ) / 7} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_le, not_lt] at hnot
    obtain ⟨hnorm, hdeg⟩ := hnot
    apply hω
    rw [isDeltaSpectralCertificate_def]
    have h2688 : 2688 * (k : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) ^ (δ / 2) := by
      have hsq : (4 / 9 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by
        have := pow_le_pow_left₀ (by norm_num) hlog_ge 2; linarith
      have hk1 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
      have h1 : 2688 * (k : ℝ) * Real.log (n : ℝ) ≤
        2688 * (k : ℝ) ^ 2 * (Real.log (n : ℝ)) ^ 3 := by
        have hkl : (1 : ℝ) ≤ (k : ℝ) * (Real.log (n : ℝ)) ^ 2 := by nlinarith
        have hmul := mul_le_mul_of_nonneg_left hkl
          (show (0 : ℝ) ≤ 2688 * (k : ℝ) * Real.log (n : ℝ) by positivity)
        linarith
      linarith
    have hmul : 384 * (k : ℝ) * (n : ℝ) ^ δ * Real.log (n : ℝ) ≤
      (n : ℝ) ^ (-(δ / 2)) * ((n : ℝ) ^ (2 * δ) / 7) := by
      have hpow : (n : ℝ) ^ (-(δ / 2)) * (n : ℝ) ^ (2 * δ) = (n : ℝ) ^ (δ / 2) * (n : ℝ) ^ δ := by
        rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 1; ring
      rw [mul_div_assoc', hpow, le_div_iff₀ (by norm_num : (0 : ℝ) < 7)]
      have := mul_le_mul_of_nonneg_right h2688 (Real.rpow_nonneg hn_pos.le δ)
      linarith
    have hfin : (n : ℝ) ^ (-(δ / 2)) * ((n : ℝ) ^ (2 * δ) / 7) ≤
        (n : ℝ) ^ (-(δ / 2)) * minRowL1Norm (kikuchiMatrix (H ω) (b ω)) :=
      mul_le_mul_of_nonneg_left hdeg (by positivity)
    linarith
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
    (add_le_add hnorm_tail hdeg_tail)

end Papers.arxiv_2608_18048

