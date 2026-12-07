module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianfeng Xu, "Rate-Distortion Theory for
   Deductive Sources under Closure Fidelity", arXiv:2604.15698 (v4),
   https://arxiv.org/abs/2604.15698. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import Papers.arxiv_2604_15698.OperationalCodingDefs

import PaperLib.InformationTheory.ChannelCapacity.CodingTheorem
import PaperLib.InformationTheory.ChannelCapacity.Converse
import PaperLib.InformationTheory.Entropy.Conditional
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2604_15698.CoreDecomposition
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Operational Multi-Letter Deductive Source–Channel Separation

Multi-letter `(m, n)` joint source–channel separation (both the operational converse and the direct
coding theorem) underlying Section VII.A and Appendix A.6 of Jianfeng Xu,
*Rate-Distortion Theory for Deductive Sources under Closure Fidelity* (`arXiv:2604.15698v4`),
building on the definitions in `Papers.arxiv_2604_15698.OperationalCodingDefs`:

- **Converse**: `rateDistortion_le_div_mul_infoCapacity_of_jscCode`,
  `rateDistortion_le_mul_infoCapacity_of_isDistortionAchievable`,
  `rateDistortionEReal_le_mul_infoCapacity_of_isDistortionAchievable`,
- **Direct coding theorem**: `isDistortionAchievable_of_rateDistortionEReal_lt`.

## Main declarations

- `Papers.arxiv_2604_15698.rateDistortion_le_div_mul_infoCapacity_of_jscCode`,
  `Papers.arxiv_2604_15698.rateDistortion_le_mul_infoCapacity_of_isDistortionAchievable`,
  `Papers.arxiv_2604_15698.rateDistortionEReal_le_mul_infoCapacity_of_isDistortionAchievable`,
  `Papers.arxiv_2604_15698.isDistortionAchievable_of_rateDistortionEReal_lt`.

## Source correspondence

- Section VII.A (`main.tex:1723-1855`) and Appendix A.6 (`main.tex:2929-2974`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Finset InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2604_15698

/-! ### Multi-letter `(m, n)` joint source–channel separation theorem -/

section SourceChannelSeparation

private lemma sum_toReal_mul_comp {α β : Type*} [Fintype α] [Fintype β] (q : PMF α) (f : α → β)
    (φ : β → ℝ) :
    (∑ a : α, (q a).toReal * φ (f a)) = ∑ b : β, (q.map f b).toReal * φ b := by
  classical
  have hmap : ∀ b : β, (q.map f b).toReal = ∑ a with f a = b, (q a).toReal := fun b ↦ by
    have heq : q.map f b = ∑ a with f a = b, q a := by
      rw [PMF.map_apply, tsum_fintype, Finset.sum_filter]
      exact Finset.sum_congr rfl fun a _ ↦ by
        by_cases hfa : f a = b <;> [simp [hfa]; simp [hfa, Ne.symm hfa]]
    rw [heq, ENNReal.toReal_sum fun a _ ↦ q.apply_ne_top a]
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (fun a _ ↦ Finset.mem_univ (f a))]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [hmap b, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]

private lemma condEntropyRVReal_pi_le_sum {Ω S : Type*} [MeasurableSpace Ω] [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {Y : Type*} [Fintype Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ} {X : ∀ _ : Fin m, Ω → S} {Z : Ω → Y} (hX : ∀ i, AEMeasurable (X i) P)
    (hZ : AEMeasurable Z P) :
    condEntropyRVReal (fun ω (i : Fin m) ↦ X i ω) Z P ≤
      ∑ i : Fin m, condEntropyRVReal (X i) Z P := by
  induction m with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    have hdet : (fun ω (i : Fin 0) ↦ X i ω) = (fun (_ : Y) ↦ (Fin.elim0 : Fin 0 → S)) ∘ Z := by
      funext ω i; exact Fin.elim0 i
    rw [hdet, condEntropyRVReal_comp_self Measurable.of_discrete hZ]
  | succ k ih =>
    let e : (Fin (k + 1) → S) ≃ᵐ S × (Fin k → S) :=
      ⟨(Fin.snocEquiv (fun _ ↦ S)).symm, Measurable.of_discrete, Measurable.of_discrete⟩
    have hcomp : condEntropyRVReal (fun ω (i : Fin (k + 1)) ↦ X i ω) Z P =
        condEntropyRVReal (fun ω ↦ (X (Fin.last k) ω, fun j : Fin k ↦ X j.castSucc ω)) Z P := by
      have heq : (fun ω ↦ (X (Fin.last k) ω, fun j : Fin k ↦ X j.castSucc ω)) =
          e ∘ (fun ω (i : Fin (k + 1)) ↦ X i ω) := by
        funext ω; ext1 <;> [rfl; (funext j; rfl)]
      rw [heq]
      exact (condEntropyRVReal_comp_equiv_left e (AEMeasurable.of_eval hX) hZ).symm
    have hchain := condEntropyRVReal_prod_left (hX (Fin.last k))
      (AEMeasurable.of_eval fun j : Fin k ↦ hX j.castSucc) hZ
    have hdrop := condEntropyRVReal_prod_right_le (hX (Fin.last k))
      (AEMeasurable.of_eval fun j : Fin k ↦ hX j.castSucc) hZ
    have hih := ih (fun j ↦ hX j.castSucc)
    rw [hcomp, hchain, Fin.sum_univ_castSucc]
    linarith

private noncomputable def coordinateMarginalChannel {S : Type*} (m : ℕ) (P_O : PMF S)
    (V : DiscreteChannel (Fin m → S) (Fin m → S)) (i : Fin m) : DiscreteChannel S S :=
  fun s ↦
    ((PMF.pi (fun _ : {j : Fin m // j ≠ i} ↦ P_O)).map
      (fun rest ↦ (Equiv.piSplitAt i (fun _ ↦ S)).symm (s, rest))).bind
      (fun x ↦ (V x).map (fun y ↦ y i))

private lemma map_eval_channelJointPMF_pi {S : Type*} (m : ℕ) (P_O : PMF S)
    (V : DiscreteChannel (Fin m → S) (Fin m → S)) (i : Fin m) :
    (channelJointPMF (PMF.pi fun _ : Fin m ↦ P_O) V).map (fun z ↦ (z.1 i, z.2 i)) =
      channelJointPMF P_O (coordinateMarginalChannel m P_O V i) := by
  classical
  let eqv := (Equiv.piSplitAt i (fun _ : Fin m ↦ S)).symm
  ext ⟨s, s_hat⟩
  rw [PMF.map_apply, channelJointPMF_apply, _root_.tsum_prod']
  have hx_term : ∀ x : Fin m → S,
      (∑' y : Fin m → S, if (s, s_hat) = (x i, y i) then
        channelJointPMF (PMF.pi fun _ : Fin m ↦ P_O) V (x, y) else 0) =
      PMF.pi (fun _ : Fin m ↦ P_O) x *
        (if s = x i then ((V x).map (fun y ↦ y i)) s_hat else 0) := fun x ↦ by
    simp_rw [channelJointPMF_apply, PMF.map_apply]
    by_cases hsx : s = x i
    · have hite : ∀ y : Fin m → S, (if (s, s_hat) = (x i, y i) then
          PMF.pi (fun _ : Fin m ↦ P_O) x * V x y else 0) =
          PMF.pi (fun _ : Fin m ↦ P_O) x * (if s_hat = y i then V x y else 0) := fun y ↦ by
        simp [hsx]
      simp_rw [hite, ENNReal.tsum_mul_left]; simp [hsx]
    · have hzero : ∀ y : Fin m → S, (s, s_hat) ≠ (x i, y i) := fun y h ↦
        hsx (Prod.ext_iff.mp h).1
      simp [hsx, hzero]
  trans ∑' x : Fin m → S, PMF.pi (fun _ : Fin m ↦ P_O) x *
      (if s = x i then ((V x).map (fun y ↦ y i)) s_hat else 0)
  · refine tsum_congr fun x ↦ ?_
    convert hx_term x
  rw [← eqv.tsum_eq, _root_.tsum_prod']
  have hpi : ∀ (a : S) (rest : {j : Fin m // j ≠ i} → S),
      PMF.pi (fun _ : Fin m ↦ P_O) (eqv (a, rest)) =
        P_O a * PMF.pi (fun _ : {j : Fin m // j ≠ i} ↦ P_O) rest :=
    fun a rest ↦ pi_piSplitAt_symm P_O i a rest
  have hinner : ∀ a : S, (∑' rest : {j : Fin m // j ≠ i} → S,
      PMF.pi (fun _ : Fin m ↦ P_O) (eqv (a, rest)) *
        if s = eqv (a, rest) i then ((V (eqv (a, rest))).map (fun y ↦ y i)) s_hat else 0) =
      if s = a then P_O a * ∑' rest : {j : Fin m // j ≠ i} → S,
        PMF.pi (fun _ : {j : Fin m // j ≠ i} ↦ P_O) rest *
          ((V (eqv (a, rest))).map (fun y ↦ y i)) s_hat else 0 := fun a ↦ by
    have hi : ∀ rest, eqv (a, rest) i = a := fun _ ↦ by simp [eqv]
    trans ∑' rest : {j : Fin m // j ≠ i} → S,
        P_O a * PMF.pi (fun _ : {j : Fin m // j ≠ i} ↦ P_O) rest *
          if s = a then ((V (eqv (a, rest))).map (fun y ↦ y i)) s_hat else 0
    · refine tsum_congr fun rest ↦ ?_; rw [hi, hpi]
    by_cases hsa : s = a
    · simp only [hsa, ↓reduceIte, mul_assoc, ENNReal.tsum_mul_left]
    · simp [hsa]
  trans ∑' a : S, if s = a then P_O a * ∑' rest : {j : Fin m // j ≠ i} → S,
      PMF.pi (fun _ : {j : Fin m // j ≠ i} ↦ P_O) rest *
        ((V (eqv (a, rest))).map (fun y ↦ y i)) s_hat else 0
  · exact tsum_congr fun a ↦ hinner a
  rw [tsum_eq_single s (fun a ha ↦ by simp [Ne.symm ha])]
  simp only [↓reduceIte]; congr 1
  dsimp [coordinateMarginalChannel]
  rw [← (Equiv.piSplitAt i (fun _ : Fin m ↦ S)).symm.tsum_eq]
  rw [_root_.tsum_prod']
  have hsingle : ∀ a : S, (∑' rest : {j : Fin m // j ≠ i} → S,
      ((PMF.pi (fun _ : {j : Fin m // j ≠ i} ↦ P_O)).map
        (fun rest' ↦ eqv (s, rest'))) (eqv (a, rest)) *
        ((V (eqv (a, rest))).map (fun y ↦ y i)) s_hat) =
      if a = s then ∑' rest : {j : Fin m // j ≠ i} → S,
        PMF.pi (fun _ : {j : Fin m // j ≠ i} ↦ P_O) rest *
          ((V (eqv (s, rest))).map (fun y ↦ y i)) s_hat else 0 := fun a ↦ by
    by_cases has : a = s
    · subst has; simp only [↓reduceIte]
      refine tsum_congr fun rest ↦ ?_
      rw [PMF.map_apply, tsum_eq_single rest]
      · simp
      · intro rest' hne; simp [hne.symm]
    · simp only [has, ↓reduceIte]
      refine tsum_eq_zero_iff.mpr fun rest ↦ ?_
      have hmap0 : ((PMF.pi (fun _ : {j : Fin m // j ≠ i} ↦ P_O)).map
          (fun rest' ↦ eqv (s, rest'))) (eqv (a, rest)) = 0 := by
        rw [PMF.map_apply]; exact tsum_eq_zero_iff.mpr fun rest' ↦ by
          have hne : eqv (a, rest) ≠ eqv (s, rest') :=
            fun h ↦ has (Prod.ext_iff.mp (eqv.injective h)).1
          simp [hne]
      simp [hmap0]
  symm
  trans ∑' a : S, if a = s then ∑' rest : {j : Fin m // j ≠ i} → S,
      PMF.pi (fun _ : {j : Fin m // j ≠ i} ↦ P_O) rest *
        ((V (eqv (s, rest))).map (fun y ↦ y i)) s_hat else 0
  · exact tsum_congr fun a ↦ hsingle a
  rw [tsum_eq_single s (fun a ha ↦ by simp [ha])]
  simp

private lemma sum_coordinateMarginalChannel_mutualInfo_le_aux {S : Type*} [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    (m : ℕ) (P_O : PMF S) (V : DiscreteChannel (Fin m → S) (Fin m → S)) :
    ∑ i : Fin m, channelMutualInfo P_O (coordinateMarginalChannel m P_O V i) ≤
      channelMutualInfo (PMF.pi fun _ : Fin m ↦ P_O) V := by
  set Uₘ : PMF (Fin m → S) := PMF.pi fun _ : Fin m ↦ P_O
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let q := channelJointPMF Uₘ V; let P : Measure ((Fin m → S) × (Fin m → S)) := q.toMeasure
  have hX : AEMeasurable (Prod.fst : (Fin m → S) × (Fin m → S) → Fin m → S) P :=
    measurable_fst.aemeasurable
  have hY : AEMeasurable (Prod.snd : (Fin m → S) × (Fin m → S) → Fin m → S) P :=
    measurable_snd.aemeasurable
  have hXi : ∀ i : Fin m, AEMeasurable (fun ω : (Fin m → S) × (Fin m → S) ↦ ω.1 i) P :=
    fun i ↦ ((measurable_pi_apply i).comp measurable_fst).aemeasurable
  have hYi : ∀ i : Fin m, AEMeasurable (fun ω : (Fin m → S) × (Fin m → S) ↦ ω.2 i) P :=
    fun i ↦ ((measurable_pi_apply i).comp measurable_snd).aemeasurable
  have hmi_big : (mutualInfoRV Prod.fst Prod.snd P).toReal =
      Real.log 2 * channelMutualInfo Uₘ V := by
    have hid : P.map (fun ω : (Fin m → S) × (Fin m → S) ↦ (ω.1, ω.2)) = P := Measure.map_id
    rw [mutualInfoRV_def, hid]
    have hbr := toReal_mutualInfo_channelJointPMF Uₘ V
    dsimp [P, q]; linarith [(div_eq_iff hlog2.ne').mp hbr]
  have hmi_i : ∀ i : Fin m,
      (mutualInfoRV (fun ω ↦ ω.1 i) (fun ω ↦ ω.2 i) P).toReal =
        Real.log 2 * channelMutualInfo P_O (coordinateMarginalChannel m P_O V i) := fun i ↦ by
    let φ : (Fin m → S) × (Fin m → S) → S × S := fun ω ↦ (ω.1 i, ω.2 i)
    have hφ : Measurable φ :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
    have hmap_i : P.map φ =
        (channelJointPMF P_O (coordinateMarginalChannel m P_O V i)).toMeasure := by
      dsimp [P, q]
      rw [PMF.toMeasure_map φ q hφ, map_eval_channelJointPMF_pi]
    rw [mutualInfoRV_def, show P.map (fun ω ↦ (ω.1 i, ω.2 i)) = P.map φ from rfl, hmap_i]
    have hbr := toReal_mutualInfo_channelJointPMF P_O (coordinateMarginalChannel m P_O V i)
    linarith [(div_eq_iff hlog2.ne').mp hbr]
  have hent_big : shannonEntropyRVReal Prod.fst P =
      ∑ i : Fin m, shannonEntropyRVReal (fun ω ↦ ω.1 i) P := by
    have hmapX : P.map Prod.fst = Uₘ.toMeasure := by
      dsimp [P, q]; rw [PMF.toMeasure_map _ _ measurable_fst, map_fst_channelJointPMF]
    have hmapXi : ∀ i : Fin m, P.map (fun ω ↦ ω.1 i) = P_O.toMeasure := fun i ↦ by
      have hcomp : (fun ω : (Fin m → S) × (Fin m → S) ↦ ω.1 i) = (fun x ↦ x i) ∘ Prod.fst := rfl
      rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable hX,
        hmapX, PMF.toMeasure_map _ _ (measurable_pi_apply i)]
      have hmarg : Uₘ.map (fun x ↦ x i) = P_O := by
        classical
        ext s; rw [PMF.map_apply]
        let eqv := (Equiv.piSplitAt i (fun _ : Fin m ↦ S)).symm
        rw [← eqv.tsum_eq, _root_.tsum_prod']
        have hrow : ∀ (a : S) (rest : {j : Fin m // j ≠ i} → S),
            (if s = eqv (a, rest) i then Uₘ (eqv (a, rest)) else 0) =
              (if s = a then P_O a else 0) * PMF.pi (fun _ : {j : Fin m // j ≠ i} ↦ P_O) rest :=
          fun a rest ↦ by
            have hi : eqv (a, rest) i = a := by simp [eqv]
            have hpi : Uₘ (eqv (a, rest)) =
                P_O a * PMF.pi (fun _ : {j : Fin m // j ≠ i} ↦ P_O) rest :=
              pi_piSplitAt_symm P_O i a rest
            rw [hi, hpi]
            by_cases hsa : s = a <;> simp [hsa]
        simp_rw [hrow, ENNReal.tsum_mul_left]
        rw [tsum_eq_single s (fun a ha ↦ by simp [ha.symm]), PMF.tsum_coe, mul_one]
        simp
      rw [hmarg]
    rw [shannonEntropyRVReal_def, hmapX, shannonEntropyReal_toMeasure,
      show pmfShannonEntropyReal Uₘ = Real.log 2 * pmfEntropyBase 2 Uₘ by
        rw [pmfShannonEntropyReal_def, pmfEntropyBase_def, Nat.cast_ofNat,
          mul_div_cancel₀ _ hlog2.ne'],
      show pmfEntropyBase 2 Uₘ = ∑ _i : Fin m, pmfEntropyBase 2 P_O by
        rw [pmfEntropyBase_pi_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul],
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [shannonEntropyRVReal_def, hmapXi i, shannonEntropyReal_toMeasure, pmfShannonEntropyReal_def,
      pmfEntropyBase_def, Nat.cast_ofNat, mul_div_cancel₀ _ hlog2.ne']
  have hcond_le : condEntropyRVReal Prod.fst Prod.snd P ≤
      ∑ i : Fin m, condEntropyRVReal (fun ω ↦ ω.1 i) (fun ω ↦ ω.2 i) P := by
    have h1 : condEntropyRVReal Prod.fst Prod.snd P ≤
        ∑ i : Fin m, condEntropyRVReal (fun ω ↦ ω.1 i) Prod.snd P :=
      condEntropyRVReal_pi_le_sum hXi hY
    have h2 : ∀ i : Fin m, condEntropyRVReal (fun ω ↦ ω.1 i) Prod.snd P ≤
        condEntropyRVReal (fun ω ↦ ω.1 i) (fun ω ↦ ω.2 i) P := fun i ↦ by
      have hcmp := condEntropyRVReal_le_comp_right (hXi i) hY (measurable_pi_apply i)
      exact hcmp
    exact h1.trans (Finset.sum_le_sum fun i _ ↦ h2 i)
  have hsum_eq :
      ∑ i : Fin m, Real.log 2 * channelMutualInfo P_O (coordinateMarginalChannel m P_O V i) ≤
      Real.log 2 * channelMutualInfo Uₘ V := by
    have hcond_big := toReal_mutualInfoRV_eq_sub_condEntropyRVReal hX hY
    have hcond_i : ∀ i, (mutualInfoRV (fun ω ↦ ω.1 i) (fun ω ↦ ω.2 i) P).toReal =
        shannonEntropyRVReal (fun ω ↦ ω.1 i) P -
          condEntropyRVReal (fun ω ↦ ω.1 i) (fun ω ↦ ω.2 i) P := fun i ↦
      toReal_mutualInfoRV_eq_sub_condEntropyRVReal (hXi i) (hYi i)
    simp_rw [← hmi_i, hcond_i, Finset.sum_sub_distrib, ← hent_big]
    linarith
  rw [← Finset.mul_sum] at hsum_eq
  exact le_of_mul_le_mul_left hsum_eq hlog2

private lemma sum_coordinateMarginalChannel_mutualInfo_le {S : Type*} [Fintype S]
    (m : ℕ) (P_O : PMF S) (V : DiscreteChannel (Fin m → S) (Fin m → S)) :
    ∑ i : Fin m, channelMutualInfo P_O (coordinateMarginalChannel m P_O V i) ≤
      channelMutualInfo (PMF.pi fun _ : Fin m ↦ P_O) V := by
  let _ : MeasurableSpace S := ⊤
  have _ : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  exact sum_coordinateMarginalChannel_mutualInfo_le_aux m P_O V

/-- **Multi-letter `(m, n)` joint source–channel converse**: any `(m, n)` joint source–channel
code (`1 ≤ m`) whose decoder outputs lie in `S_hat` satisfies
`rateDistortion S_hat d P_O (jscBlockExpectedDistortion d P_O W C) ≤ (n / m) * infoCapacity W`. -/
theorem rateDistortion_le_div_mul_infoCapacity_of_jscCode {X Y S : Type*} [Fintype X] [Fintype Y]
    [Fintype S] {m n : ℕ} (hm : 1 ≤ m) {S_hat : Finset S} {d : S → S → ℝ} {P_O : PMF S}
    (W : DiscreteChannel X Y) (C : JointSourceChannelCode X Y S m n)
    (hdec : ∀ y i, C.decoder y i ∈ S_hat) :
    (feasibleTestChannels S_hat d P_O (jscBlockExpectedDistortion d P_O W C)).Nonempty ∧
      rateDistortion S_hat d P_O (jscBlockExpectedDistortion d P_O W C) ≤
        ((n : ℝ) / (m : ℝ)) * infoCapacity W := by
  let Uₘ : PMF (Fin m → S) := PMF.pi fun _ : Fin m ↦ P_O
  let Vₘ : DiscreteChannel (Fin m → S) (Fin m → S) := jscInducedChannel W C
  let W_c : Fin m → DiscreteChannel S S := coordinateMarginalChannel m P_O Vₘ
  have hW_c_supp : ∀ i s, (W_c i s).support ⊆ (S_hat : Set S) := fun i s s_hat hsh ↦ by
    rcases (PMF.mem_support_bind_iff _ _ s_hat).mp hsh with ⟨x, _, hx⟩
    rcases (PMF.mem_support_map_iff _ (Vₘ x) s_hat).mp hx with ⟨z, hz, rfl⟩
    dsimp only [Vₘ] at hz; rw [jscInducedChannel_def] at hz
    rcases (PMF.mem_support_map_iff _ (dmcExtend n W (C.encoder x)) z).mp hz with ⟨y, _, rfl⟩
    exact hdec y i
  have hD_coord : ∀ i : Fin m, expectedDistortion d P_O (W_c i) =
      ∑ w : (Fin m → S) × (Fin m → S),
        (channelJointPMF Uₘ Vₘ w).toReal * d (w.1 i) (w.2 i) := fun i ↦ by
    have h1 : expectedDistortion d P_O (W_c i) =
        ∑ z : S × S, (channelJointPMF P_O (W_c i) z).toReal * d z.1 z.2 := by
      rw [expectedDistortion_def, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s_hat _ ↦ by
        rw [channelJointPMF_apply, ENNReal.toReal_mul]; ring
    rw [h1, ← map_eval_channelJointPMF_pi m P_O Vₘ i,
      ← sum_toReal_mul_comp (channelJointPMF Uₘ Vₘ) (fun z ↦ (z.1 i, z.2 i)) (fun z ↦ d z.1 z.2)]
  have hD_avg : (∑ i : Fin m, (1 / (m : ℝ)) * expectedDistortion d P_O (W_c i)) =
      jscBlockExpectedDistortion d P_O W C := by
    simp_rw [hD_coord, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    calc (1 / (m : ℝ)) * ∑ w : (Fin m → S) × (Fin m → S),
          ∑ i : Fin m, (channelJointPMF Uₘ Vₘ w).toReal * d (w.1 i) (w.2 i)
        = ∑ w : (Fin m → S) × (Fin m → S), (channelJointPMF Uₘ Vₘ w).toReal *
            blockDistortion d m w.1 w.2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [← Finset.mul_sum, blockDistortion_def]; ring
      _ = jscBlockExpectedDistortion d P_O W C := by
          rw [Fintype.sum_prod_type, jscBlockExpectedDistortion_def]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          simp_rw [channelJointPMF_apply, ENNReal.toReal_mul, mul_assoc, ← Finset.mul_sum]
          congr 1; dsimp only [Vₘ]; rw [jscInducedChannel_def]
          exact (sum_toReal_mul_comp (dmcExtend n W (C.encoder x)) C.decoder
            (fun y ↦ blockDistortion d m x y)).symm
  have hmi_data : channelMutualInfo Uₘ Vₘ ≤ (n : ℝ) * infoCapacity W := by
    calc channelMutualInfo Uₘ Vₘ
        ≤ channelMutualInfo Uₘ (dmcExtend n W ∘ C.encoder) := by
          dsimp only [Vₘ]; rw [jscInducedChannel_def]
          exact channelMutualInfo_map_le Uₘ (dmcExtend n W ∘ C.encoder) C.decoder
      _ = channelMutualInfo (Uₘ.map C.encoder) (dmcExtend n W) :=
          channelMutualInfo_comp_left Uₘ (dmcExtend n W) C.encoder
      _ ≤ (n : ℝ) * infoCapacity W :=
          channelMutualInfo_dmcExtend_le_mul_infoCapacity n W (Uₘ.map C.encoder)
  have hmi_single : ∑ i : Fin m, channelMutualInfo P_O (W_c i) ≤ channelMutualInfo Uₘ Vₘ :=
    sum_coordinateMarginalChannel_mutualInfo_le m P_O Vₘ
  have hconv := convexOn_rateDistortion S_hat d P_O
  have hfeas_i : ∀ i ∈ (Finset.univ : Finset (Fin m)), expectedDistortion d P_O (W_c i) ∈
      {D : ℝ | (feasibleTestChannels S_hat d P_O D).Nonempty} := fun i _ ↦
    ⟨W_c i, mem_feasibleTestChannels_iff.mpr ⟨fun s _ ↦ hW_c_supp i s, le_rfl⟩⟩
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hw_nn : ∀ i ∈ (Finset.univ : Finset (Fin m)), (0 : ℝ) ≤ 1 / (m : ℝ) := fun _ _ ↦ by
    positivity
  have hw_sum : ∑ _i ∈ (Finset.univ : Finset (Fin m)), (1 / (m : ℝ)) = 1 := by
    simp [hm_pos.ne']
  have havg_mem : jscBlockExpectedDistortion d P_O W C ∈
      {D : ℝ | (feasibleTestChannels S_hat d P_O D).Nonempty} := by
    rw [← hD_avg]
    simpa [smul_eq_mul] using hconv.1.sum_mem hw_nn hw_sum hfeas_i
  have hjensen := hconv.map_sum_le hw_nn hw_sum hfeas_i
  simp only [smul_eq_mul, hD_avg] at hjensen
  refine ⟨havg_mem, hjensen.trans ?_⟩
  calc ∑ i : Fin m, (1 / (m : ℝ)) * rateDistortion S_hat d P_O (expectedDistortion d P_O (W_c i))
      ≤ ∑ i : Fin m, (1 / (m : ℝ)) * channelMutualInfo P_O (W_c i) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (rateDistortion_le_of_mem (mem_feasibleTestChannels_iff.mpr
            ⟨fun s _ ↦ hW_c_supp i s, le_rfl⟩)) (by positivity)
    _ = (∑ i : Fin m, channelMutualInfo P_O (W_c i)) / (m : ℝ) := by
        rw [← Finset.mul_sum, one_div, div_eq_inv_mul]
    _ ≤ ((n : ℝ) * infoCapacity W) / (m : ℝ) :=
        div_le_div_of_nonneg_right (hmi_single.trans hmi_data) hm_pos.le
    _ = ((n : ℝ) / (m : ℝ)) * infoCapacity W := by ring

/-- **Operational source–channel separation converse**: if distortion `D` is operationally
achievable at channel-use ratio `κ` over `W`, then `feasibleTestChannels S_hat d P_O D` is
nonempty and `rateDistortion S_hat d P_O D ≤ κ * infoCapacity W`. -/
theorem rateDistortion_le_mul_infoCapacity_of_isDistortionAchievable {X Y S : Type*} [Fintype X]
    [Nonempty X] [Fintype Y] [Fintype S] {W : DiscreteChannel X Y} {S_hat : Finset S}
    {d : S → S → ℝ} {P_O : PMF S} {κ D : ℝ}
    (hach : IsDistortionAchievable W S_hat d P_O κ D) :
    (feasibleTestChannels S_hat d P_O D).Nonempty ∧
      rateDistortion S_hat d P_O D ≤ κ * infoCapacity W := by
  rw [isDistortionAchievable_def] at hach
  let D_seq : ℕ → ℝ := fun k ↦ D + 1 / ((k : ℝ) + 1)
  have hD_tend : Tendsto D_seq atTop (𝓝 D) := by
    have h0 : Tendsto (fun k : ℕ ↦ D + 1 / ((k : ℝ) + 1)) atTop (𝓝 (D + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [D_seq] using h0
  have hstep : ∀ k : ℕ, (feasibleTestChannels S_hat d P_O (D_seq k)).Nonempty ∧
      rateDistortion S_hat d P_O (D_seq k) ≤ κ * infoCapacity W := fun k ↦ by
    have hε : 0 < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨m, n, _, hm, hn_le, C, hdec, hdist⟩ := hach (1 / ((k : ℝ) + 1)) hε 1
    obtain ⟨hne_c, hle_c⟩ := rateDistortion_le_div_mul_infoCapacity_of_jscCode hm W C hdec
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
    have hne_k : (feasibleTestChannels S_hat d P_O (D_seq k)).Nonempty := by
      obtain ⟨W₀, hW₀⟩ := hne_c
      rw [mem_feasibleTestChannels_iff] at hW₀
      exact ⟨W₀, mem_feasibleTestChannels_iff.mpr ⟨hW₀.1, hW₀.2.trans hdist⟩⟩
    refine ⟨hne_k, (rateDistortion_antitone_on hdist hne_c).trans (hle_c.trans ?_)⟩
    have hnm : (n : ℝ) / (m : ℝ) ≤ κ := (div_le_iff₀ hm_pos).mpr hn_le
    exact mul_le_mul_of_nonneg_right hnm (infoCapacity_nonneg W)
  exact rateDistortion_le_of_tendsto hD_tend (fun k ↦ (hstep k).1) (fun k ↦ (hstep k).2)

/-- Extended-real **operational source–channel separation converse**:
`IsDistortionAchievable W S_hat d P_O κ D →`
`rateDistortionEReal S_hat d P_O D ≤ (κ * infoCapacity W : EReal)`. -/
theorem rateDistortionEReal_le_mul_infoCapacity_of_isDistortionAchievable {X Y S : Type*}
    [Fintype X] [Nonempty X] [Fintype Y] [Fintype S] {W : DiscreteChannel X Y}
    {S_hat : Finset S} {d : S → S → ℝ} {P_O : PMF S} {κ D : ℝ}
    (hach : IsDistortionAchievable W S_hat d P_O κ D) :
    rateDistortionEReal S_hat d P_O D ≤ ((κ * infoCapacity W : ℝ) : EReal) := by
  obtain ⟨hne, hle⟩ := rateDistortion_le_mul_infoCapacity_of_isDistortionAchievable hach
  rw [rateDistortionEReal_eq_coe_of_nonempty hne, EReal.coe_le_coe_iff]
  exact hle

/-- **Operational source–channel separation direct theorem**: for any nonnegative single-letter
distortion `d : S → S → ℝ` on a finite alphabet `S`, discrete memoryless channel `W` with nonempty
finite input alphabet `X`, and channel-use ratio `κ : ℝ`, whenever
`rateDistortionEReal S_hat d P_O D < (κ * infoCapacity W : EReal)`, distortion level `D` is
operationally achievable (`IsDistortionAchievable W S_hat d P_O κ D`). -/
theorem isDistortionAchievable_of_rateDistortionEReal_lt {X Y S : Type*} [Fintype X] [Nonempty X]
    [Fintype Y] [Fintype S] {W : DiscreteChannel X Y} {S_hat : Finset S}
    {d : S → S → ℝ} (hd : ∀ s s_hat, 0 ≤ d s s_hat) {P_O : PMF S} {κ D : ℝ}
    (hlt : rateDistortionEReal S_hat d P_O D < ((κ * infoCapacity W : ℝ) : EReal)) :
    IsDistortionAchievable W S_hat d P_O κ D := by
  have hcap_pos : 0 < κ * infoCapacity W := by
    have h0lt : (0 : EReal) < ((κ * infoCapacity W : ℝ) : EReal) :=
      (rateDistortionEReal_nonneg S_hat d P_O D).trans_lt hlt
    exact EReal.coe_lt_coe_iff.mp h0lt
  have hW_pos : 0 < infoCapacity W :=
    lt_of_le_of_ne (infoCapacity_nonneg W) fun h0 ↦ by simp [← h0] at hcap_pos
  have hκ_pos : 0 < κ := pos_of_mul_pos_left hcap_pos hW_pos.le
  have hne := feasibleTestChannels_nonempty_of_rateDistortionEReal_lt hlt
  obtain ⟨W_src, hW_src, hW_eq⟩ := exists_feasibleTestChannel_eq_rateDistortion hne
  have hI_lt : channelMutualInfo P_O W_src < κ * infoCapacity W := by
    rw [hW_eq]; rw [rateDistortionEReal_eq_coe_of_nonempty hne] at hlt
    exact EReal.coe_lt_coe_iff.mp hlt
  set I : ℝ := channelMutualInfo P_O W_src
  set gap : ℝ := (κ * infoCapacity W - I) / 4
  have hgap_pos : 0 < gap := by dsimp [gap, I]; linarith
  set R_src : ℝ := I + 2 * gap
  have hI_lt_Rsrc : I < R_src := by dsimp [R_src]; linarith
  set R_ch : ℝ := (I + 3 * gap) / κ
  have hRch_nn : 0 ≤ R_ch := by
    have hInn : 0 ≤ I := channelMutualInfo_nonneg P_O W_src
    dsimp [R_ch]; positivity
  have hRch_lt : R_ch < infoCapacity W := by
    dsimp [R_ch]; rw [div_lt_iff₀ hκ_pos]; dsimp [gap, I]; linarith
  obtain ⟨_, M_ch, C_ch, hM_ch, herr_ch⟩ := isAchievableMaxRate_of_lt_infoCapacity hRch_nn hRch_lt
  obtain ⟨s₀, _⟩ := P_O.support_nonempty
  have : Nonempty S := ⟨s₀⟩
  set d_max : ℝ := maxDistortion d
  have hd_max_nn : 0 ≤ d_max := maxDistortion_nonneg d
  rw [isDistortionAchievable_def]
  intro ε hε M₀
  have hhalf : 0 < ε / 2 := half_pos hε
  have hev_src := exists_sourceCode_eventually_of_feasible hd R_src hW_src hI_lt_Rsrc hhalf
  set R_code : ℝ := (I + R_src) / 2
  have hR_code_eq : R_code = I + gap := by dsimp [R_code, R_src]; ring
  let M_src : ℕ → ℕ := fun m ↦ max 1 ⌈(2 : ℝ) ^ ((m : ℝ) * R_code)⌉₊
  let n_seq : ℕ → ℕ := fun m ↦ Nat.floor (κ * (m : ℝ))
  have hn_tend : Tendsto n_seq atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨Nat.ceil (((b : ℝ) + 1) / κ), fun m hm ↦ ?_⟩
    have hm_le : ((b : ℝ) + 1) / κ ≤ m := (Nat.le_ceil _).trans (Nat.cast_le.mpr hm)
    have hlt_floor : (b : ℝ) < n_seq m := by
      have hb1 : (b : ℝ) + 1 ≤ κ * m := (div_le_iff₀' hκ_pos).mp hm_le
      linarith [Nat.sub_one_lt_floor (κ * (m : ℝ))]
    exact Nat.le_of_lt (by exact_mod_cast hlt_floor)
  have herr_m : Tendsto (fun m ↦ maxBlockError W (C_ch (n_seq m)) * d_max) atTop (𝓝 0) := by
    simpa using (herr_ch.comp hn_tend).mul_const d_max
  have hev_err := herr_m.eventually (Iic_mem_nhds hhalf)
  have hev_n1 : ∀ᶠ m in atTop, 1 ≤ n_seq m := hn_tend.eventually_ge_atTop 1
  have hev_gap : ∀ᶠ m : ℕ in atTop, (R_ch + 1) / (2 * gap) ≤ (m : ℝ) :=
    (tendsto_natCast_atTop_atTop : Tendsto (Nat.cast : ℕ → ℝ) atTop atTop).eventually_ge_atTop _
  obtain ⟨m, hm_ge, hm_M0, hn1, hgap_m, ⟨C_src, hC_src_dec, hC_src_dist⟩, herr_small⟩ :=
    ((eventually_ge_atTop 1).and ((eventually_ge_atTop M₀).and (hev_n1.and
      (hev_gap.and (hev_src.and hev_err))))).exists
  have hM_le : M_src m ≤ M_ch (n_seq m) := by
    have hMch_pos : 0 < M_ch (n_seq m) := (hM_ch (n_seq m) hn1).1
    have hlog_ch : (2 : ℝ) ^ ((n_seq m : ℝ) * R_ch) ≤ (M_ch (n_seq m) : ℝ) := by
      have hrate := (hM_ch (n_seq m) hn1).2
      have hn_pos : (0 : ℝ) < n_seq m := by exact_mod_cast hn1
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hmul : (n_seq m : ℝ) * R_ch ≤ Real.logb 2 (M_ch (n_seq m)) := by
        simpa [mul_comm] using (le_div_iff₀ hn_pos).mp hrate
      rw [Real.logb, le_div_iff₀ hlog2] at hmul
      have hexp := Real.exp_le_exp.mpr hmul
      rw [Real.exp_log (by exact_mod_cast hMch_pos)] at hexp
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact le_of_eq_of_le (by ring_nf) hexp
    have hnf : κ * (m : ℝ) - 1 < (n_seq m : ℝ) := Nat.sub_one_lt_floor _
    have hexp_ge : (m : ℝ) * R_code + 1 ≤ (n_seq m : ℝ) * R_ch := by
      have h1 : (κ * (m : ℝ) - 1) * R_ch ≤ (n_seq m : ℝ) * R_ch :=
        mul_le_mul_of_nonneg_right hnf.le hRch_nn
      have h2 : (m : ℝ) * R_code + 1 ≤ (κ * (m : ℝ) - 1) * R_ch := by
        have hgap_mul : R_ch + 1 ≤ (m : ℝ) * (2 * gap) := (div_le_iff₀ (by positivity)).mp hgap_m
        have hκ_ne : κ ≠ 0 := hκ_pos.ne'
        have hκRch : κ * R_ch = I + 3 * gap := by dsimp [R_ch]; field_simp
        rw [sub_mul, one_mul, show κ * (m : ℝ) * R_ch = (m : ℝ) * (κ * R_ch) by ring, hκRch,
          hR_code_eq]
        linarith
      exact h2.trans h1
    have hpow_ge : 2 * (2 : ℝ) ^ ((m : ℝ) * R_code) ≤ (2 : ℝ) ^ ((n_seq m : ℝ) * R_ch) := by
      calc 2 * (2 : ℝ) ^ ((m : ℝ) * R_code)
          = (2 : ℝ) ^ ((m : ℝ) * R_code + 1) := by
            rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one, mul_comm]
        _ ≤ (2 : ℝ) ^ ((n_seq m : ℝ) * R_ch) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_ge
    have hMsrc_le : (M_src m : ℝ) ≤ 2 * (2 : ℝ) ^ ((m : ℝ) * R_code) := by
      have hRcode_nn : 0 ≤ R_code := by
        rw [hR_code_eq]; exact add_nonneg (channelMutualInfo_nonneg _ _) hgap_pos.le
      have hpow1 : 1 ≤ (2 : ℝ) ^ ((m : ℝ) * R_code) :=
        Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg m) hRcode_nn)
      have hceil : (⌈(2 : ℝ) ^ ((m : ℝ) * R_code)⌉₊ : ℝ) < (2 : ℝ) ^ ((m : ℝ) * R_code) + 1 :=
        Nat.ceil_lt_add_one (by linarith)
      dsimp [M_src]; rw [Nat.cast_max, Nat.cast_one]
      exact max_le (by linarith) (by linarith)
    exact_mod_cast hMsrc_le.trans (hpow_ge.trans hlog_ch)
  have hMsrc_pos : 0 < M_src m := le_max_left 1 _
  let C_joint : JointSourceChannelCode X Y S m (n_seq m) :=
    { encoder := fun x ↦ (C_ch (n_seq m)).encoder (Fin.castLE hM_le (C_src.encoder x))
      decoder := fun y ↦
        let k := (C_ch (n_seq m)).decoder y
        if h : k.val < M_src m then C_src.decoder ⟨k.val, h⟩ else C_src.decoder ⟨0, hMsrc_pos⟩ }
  refine ⟨m, n_seq m, hm_M0, hm_ge, Nat.floor_le (mul_nonneg hκ_pos.le (Nat.cast_nonneg m)),
    C_joint, fun y i ↦ ?_, ?_⟩
  · dsimp [C_joint]; split_ifs <;> exact hC_src_dec _ i
  · have hrow : ∀ x : Fin m → S,
        (∑ y : Fin (n_seq m) → Y,
          (dmcExtend (n_seq m) W (C_joint.encoder x) y).toReal *
            blockDistortion d m x (C_joint.decoder y)) ≤
          blockDistortion d m x (C_src.decoder (C_src.encoder x)) +
            maxBlockError W (C_ch (n_seq m)) * d_max := fun x ↦ by
      set k := Fin.castLE hM_le (C_src.encoder x)
      have hpt : ∀ y : Fin (n_seq m) → Y,
          (dmcExtend (n_seq m) W (C_joint.encoder x) y).toReal *
            blockDistortion d m x (C_joint.decoder y) ≤
            (dmcExtend (n_seq m) W ((C_ch (n_seq m)).encoder k) y).toReal *
              blockDistortion d m x (C_src.decoder (C_src.encoder x)) +
            (if (C_ch (n_seq m)).decoder y ≠ k then
              (dmcExtend (n_seq m) W ((C_ch (n_seq m)).encoder k) y).toReal * d_max
            else 0) := fun y ↦ by
        have henc : C_joint.encoder x = (C_ch (n_seq m)).encoder k := rfl
        by_cases hok : (C_ch (n_seq m)).decoder y = k
        · have hdec_eq : C_joint.decoder y = C_src.decoder (C_src.encoder x) := by
            dsimp [C_joint]; rw [hok]; simp [k]
          rw [henc, hdec_eq]; simp [hok]
        · have hbd_nn : 0 ≤ blockDistortion d m x (C_src.decoder (C_src.encoder x)) :=
            blockDistortion_nonneg hd m x _
          have hbd_le : blockDistortion d m x (C_joint.decoder y) ≤ d_max :=
            blockDistortion_le_maxDistortion d hm_ge x _
          have h1 : (dmcExtend (n_seq m) W ((C_ch (n_seq m)).encoder k) y).toReal *
              blockDistortion d m x (C_joint.decoder y) ≤
              (dmcExtend (n_seq m) W ((C_ch (n_seq m)).encoder k) y).toReal * d_max :=
            mul_le_mul_of_nonneg_left hbd_le ENNReal.toReal_nonneg
          have h2 : 0 ≤ (dmcExtend (n_seq m) W ((C_ch (n_seq m)).encoder k) y).toReal *
              blockDistortion d m x (C_src.decoder (C_src.encoder x)) :=
            mul_nonneg ENNReal.toReal_nonneg hbd_nn
          have hite : (if (C_ch (n_seq m)).decoder y ≠ k then
              (dmcExtend (n_seq m) W ((C_ch (n_seq m)).encoder k) y).toReal * d_max else 0) =
              (dmcExtend (n_seq m) W ((C_ch (n_seq m)).encoder k) y).toReal * d_max := by
            simp [hok]
          rw [henc, hite]
          linarith
      calc ∑ y, (dmcExtend (n_seq m) W (C_joint.encoder x) y).toReal *
            blockDistortion d m x (C_joint.decoder y)
          ≤ ∑ y, ((dmcExtend (n_seq m) W ((C_ch (n_seq m)).encoder k) y).toReal *
              blockDistortion d m x (C_src.decoder (C_src.encoder x)) +
              (if (C_ch (n_seq m)).decoder y ≠ k then
                (dmcExtend (n_seq m) W ((C_ch (n_seq m)).encoder k) y).toReal * d_max else 0)) :=
            Finset.sum_le_sum fun y _ ↦ hpt y
        _ = blockDistortion d m x (C_src.decoder (C_src.encoder x)) +
            codeWordError W (C_ch (n_seq m)) k * d_max := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul,
              (dmcExtend (n_seq m) W ((C_ch (n_seq m)).encoder k)).sum_toReal_eq_one, one_mul,
              codeWordError_def, Finset.sum_mul]
            congr 1; exact Finset.sum_congr rfl fun y _ ↦ by split_ifs <;> simp
        _ ≤ blockDistortion d m x (C_src.decoder (C_src.encoder x)) +
            maxBlockError W (C_ch (n_seq m)) * d_max :=
            add_le_add_right (mul_le_mul_of_nonneg_right
              (codeWordError_le_maxBlockError W (C_ch (n_seq m)) k) hd_max_nn) _
    rw [jscBlockExpectedDistortion_def]
    calc ∑ x : Fin m → S, (PMF.pi (fun _ : Fin m ↦ P_O) x).toReal *
          ∑ y : Fin (n_seq m) → Y,
            (dmcExtend (n_seq m) W (C_joint.encoder x) y).toReal *
              blockDistortion d m x (C_joint.decoder y)
        ≤ ∑ x : Fin m → S, (PMF.pi (fun _ : Fin m ↦ P_O) x).toReal *
            (blockDistortion d m x (C_src.decoder (C_src.encoder x)) +
              maxBlockError W (C_ch (n_seq m)) * d_max) :=
          Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hrow x) ENNReal.toReal_nonneg
      _ = sourceCodeExpectedDistortion d P_O C_src +
          maxBlockError W (C_ch (n_seq m)) * d_max := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
            (PMF.pi (fun _ : Fin m ↦ P_O)).sum_toReal_eq_one, one_mul,
            ← sourceCodeExpectedDistortion_def]
      _ ≤ (D + ε / 2) + ε / 2 := add_le_add hC_src_dist herr_small
      _ = D + ε := by ring

end SourceChannelSeparation

end Papers.arxiv_2604_15698

end
