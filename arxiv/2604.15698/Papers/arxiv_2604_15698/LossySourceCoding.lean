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
public import PaperLib.InformationTheory.RateDistortion.Operational
public import Mathlib.Topology.Order.Real
public import Papers.arxiv_2604_15698.DeductiveSource

import PaperLib.InformationTheory.ChannelCapacity.CodingTheorem
import PaperLib.InformationTheory.RateDistortion.Achievability
import PaperLib.InformationTheory.RateDistortion.Geometry
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Operational Lossy Source Coding and Rate–Distortion Compactness

Compactness, attainment, and right-continuity / lower semicontinuity of the single-letter
rate–distortion function `rateDistortion`, together with the finite-alphabet lossy source coding
achievability theorem underlying Section VII.A and Appendix A.6 of Jianfeng Xu,
*Rate-Distortion Theory for Deductive Sources under Closure Fidelity* (`arXiv:2604.15698v4`):

- **Compactness and lower semicontinuity of `rateDistortion`** (`RateDistortionCompactness`):
  `exists_feasibleTestChannel_eq_rateDistortion`, `rateDistortion_le_of_tendsto`,
  `rateDistortionEReal_le_of_tendsto`.
- **Finite-alphabet lossy source coding theorem** (`LossySourceCoding`):
  `blockDistortion`, `sourceCodeExpectedDistortion`, `maxDistortion`,
  `pi_piSplitAt_symm`, `exists_sourceCode_eventually_of_feasible`.

## Main declarations

- `Papers.arxiv_2604_15698.exists_feasibleTestChannel_eq_rateDistortion`,
  `Papers.arxiv_2604_15698.rateDistortion_le_of_tendsto`,
  `Papers.arxiv_2604_15698.rateDistortionEReal_le_of_tendsto`,
  `Papers.arxiv_2604_15698.blockDistortion`,
  `Papers.arxiv_2604_15698.sourceCodeExpectedDistortion`,
  `Papers.arxiv_2604_15698.maxDistortion`,
  `Papers.arxiv_2604_15698.exists_sourceCode_eventually_of_feasible`.

## Source correspondence

- Section VII.A (`main.tex:1723-1855`) and Appendix A.6 (`main.tex:2929-2974`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Finset InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2604_15698

/-! ### Compactness, attainment, and lower semicontinuity of `rateDistortion` -/

section RateDistortionCompactness

variable {S : Type*}

private lemma log_two_pos_lsc : 0 < Real.log 2 :=
  Real.log_pos (by norm_num)

private def liftSubChannel {S_hat : Finset S} (W : DiscreteChannel S ↥S_hat) :
    DiscreteChannel S S :=
  fun s ↦ (W s).map Subtype.val

private lemma liftSubChannel_support {S_hat : Finset S} (W : DiscreteChannel S ↥S_hat)
    (s : S) : (liftSubChannel W s).support ⊆ (S_hat : Set S) := by
  rintro y hy; rcases (PMF.mem_support_map_iff Subtype.val (W s) y).mp hy with ⟨u, _, rfl⟩
  exact u.2

private lemma map_val_apply_mem {S_hat : Finset S} (p : PMF ↥S_hat) {y : S} (hy : y ∈ S_hat) :
    p.map Subtype.val y = p ⟨y, hy⟩ := by
  rw [PMF.map_apply]
  refine (tsum_eq_single ⟨y, hy⟩ fun u hu ↦ ?_).trans (by simp)
  simp [show y ≠ u.1 from fun h ↦ hu (Subtype.ext h.symm)]

private lemma map_val_apply_not_mem {S_hat : Finset S} (p : PMF ↥S_hat) {y : S}
    (hy : y ∉ S_hat) : p.map Subtype.val y = 0 := by
  rw [PMF.map_apply]
  exact tsum_eq_zero_iff.mpr fun u ↦ by simp [show y ≠ u.1 from fun h ↦ hy (h ▸ u.2)]

private def restrictToSubChannel {S_hat : Finset S} [Fintype ↥S_hat] (P_O : PMF S)
    (W : DiscreteChannel S S) (y₀ : ↥S_hat)
    (hsupp : ∀ s, P_O s ≠ 0 → (W s).support ⊆ (S_hat : Set S)) :
    DiscreteChannel S ↥S_hat := fun s ↦ by
  classical
  exact if hs : P_O s = 0 then PMF.pure y₀
    else PMF.ofFintype (fun y : ↥S_hat ↦ W s y.1) (by
      have hsum : ∑ y : ↥S_hat, W s y.1 = ∑ y ∈ S_hat, W s y := by
        convert Finset.sum_coe_sort S_hat (fun y ↦ W s y)
      have hts : ∑' y : S, W s y = ∑ y ∈ S_hat, W s y :=
        tsum_eq_sum fun y hy ↦ ((W s).apply_eq_zero_iff y).mpr fun hm ↦ hy (hsupp s hs hm)
      rw [hsum, ← hts, (W s).tsum_coe])

private lemma liftSubChannel_restrictToSubChannel_of_ne_zero {S_hat : Finset S} [Fintype ↥S_hat]
    (P_O : PMF S) (W : DiscreteChannel S S) (y₀ : ↥S_hat)
    (hsupp : ∀ s, P_O s ≠ 0 → (W s).support ⊆ (S_hat : Set S))
    {s : S} (hs : P_O s ≠ 0) :
    liftSubChannel (restrictToSubChannel P_O W y₀ hsupp) s = W s := by
  ext z; rw [liftSubChannel]
  by_cases hz : z ∈ S_hat
  · rw [map_val_apply_mem _ hz]; unfold restrictToSubChannel
    split_ifs with h0
    · exact False.elim (hs h0)
    · rw [PMF.ofFintype_apply]
  · rw [map_val_apply_not_mem _ hz]
    exact (((W s).apply_eq_zero_iff z).mpr fun hmem ↦ hz (hsupp s hs hmem)).symm

section WithFintype

variable [Fintype S]

private lemma expectedDistortion_liftSubChannel {S_hat : Finset S} [Fintype ↥S_hat]
    (d : S → S → ℝ) (P_O : PMF S) (W : DiscreteChannel S ↥S_hat) :
    expectedDistortion d P_O (liftSubChannel W) =
      InformationTheory.expectedDistortion P_O W (fun s (y : ↥S_hat) ↦ d s y.1) := by
  rw [expectedDistortion_def, InformationTheory.expectedDistortion_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]; congr 1
  have hsub : ∑ y : S, (liftSubChannel W s y).toReal * d s y =
      ∑ y ∈ S_hat, (liftSubChannel W s y).toReal * d s y := by
    symm; refine Finset.sum_subset (Finset.subset_univ S_hat) fun y _ hy ↦ ?_
    rw [liftSubChannel, map_val_apply_not_mem _ hy, ENNReal.toReal_zero, zero_mul]
  rw [hsub, show ∑ y ∈ S_hat, (liftSubChannel W s y).toReal * d s y =
      ∑ u : ↥S_hat, (liftSubChannel W s u.1).toReal * d s u.1 by
    convert (Finset.sum_coe_sort S_hat (fun y ↦ (liftSubChannel W s y).toReal * d s y)).symm]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [liftSubChannel, map_val_apply_mem _ u.2]

private lemma channelMutualInfo_liftSubChannel {S_hat : Finset S} [Fintype ↥S_hat]
    (P_O : PMF S) (W : DiscreteChannel S ↥S_hat) :
    channelMutualInfo P_O (liftSubChannel W) = channelMutualInfo P_O W := by
  have hout : channelOutputPMF P_O (liftSubChannel W) =
      (channelOutputPMF P_O W).map Subtype.val := by
    simp only [channelOutputPMF_def, PMF.map_bind]; rfl
  rw [channelMutualInfo_def, channelMutualInfo_def, hout,
    pmfShannonEntropyReal_map_of_injective _ Subtype.val_injective]
  simp_rw [liftSubChannel, pmfShannonEntropyReal_map_of_injective _ Subtype.val_injective]

private lemma expectedDistortion_restrictToSubChannel {S_hat : Finset S} [Fintype ↥S_hat]
    (d : S → S → ℝ) (P_O : PMF S) (W : DiscreteChannel S S) (y₀ : ↥S_hat)
    (hsupp : ∀ s, P_O s ≠ 0 → (W s).support ⊆ (S_hat : Set S)) :
    InformationTheory.expectedDistortion P_O (restrictToSubChannel P_O W y₀ hsupp)
        (fun s (y : ↥S_hat) ↦ d s y.1) =
      expectedDistortion d P_O W := by
  rw [← expectedDistortion_liftSubChannel, expectedDistortion_def, expectedDistortion_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hs : P_O s = 0
  · simp [hs]
  · rw [liftSubChannel_restrictToSubChannel_of_ne_zero P_O W y₀ hsupp hs]

private lemma channelMutualInfo_restrictToSubChannel {S_hat : Finset S} [Fintype ↥S_hat]
    (P_O : PMF S) (W : DiscreteChannel S S) (y₀ : ↥S_hat)
    (hsupp : ∀ s, P_O s ≠ 0 → (W s).support ⊆ (S_hat : Set S)) :
    channelMutualInfo P_O (restrictToSubChannel P_O W y₀ hsupp) = channelMutualInfo P_O W := by
  have hrow : ∀ s, P_O s ≠ 0 →
      liftSubChannel (restrictToSubChannel P_O W y₀ hsupp) s = W s :=
    fun s hs ↦ liftSubChannel_restrictToSubChannel_of_ne_zero P_O W y₀ hsupp hs
  have hout : channelOutputPMF P_O (liftSubChannel (restrictToSubChannel P_O W y₀ hsupp)) =
      channelOutputPMF P_O W := by
    ext y; simp only [channelOutputPMF_apply_fintype]
    refine Finset.sum_congr rfl fun s _ ↦
      if hs : P_O s = 0 then by simp [hs] else by rw [hrow s hs]
  rw [← channelMutualInfo_liftSubChannel P_O (restrictToSubChannel P_O W y₀ hsupp),
    channelMutualInfo_def, channelMutualInfo_def, hout]
  congr 2; refine Finset.sum_congr rfl fun s _ ↦
    if hs : P_O s = 0 then by simp [hs] else by rw [hrow s hs]

private lemma exists_subchannel_of_feasible {S_hat : Finset S} {d : S → S → ℝ} {P_O : PMF S}
    {D : ℝ} (hne : (feasibleTestChannels S_hat d P_O D).Nonempty) : Nonempty ↥S_hat := by
  obtain ⟨W, hW⟩ := hne; rw [mem_feasibleTestChannels_iff] at hW
  obtain ⟨s₀, hs₀⟩ := P_O.support_nonempty
  obtain ⟨y₀, hy₀⟩ := (W s₀).support_nonempty; exact ⟨⟨y₀, hW.1 s₀ hs₀ hy₀⟩⟩

private lemma exists_feasibleTestChannel_eq_rateDistortion_aux {S_hat : Finset S} [Fintype ↥S_hat]
    {d : S → S → ℝ} {P_O : PMF S} {D : ℝ}
    (hne : (feasibleTestChannels S_hat d P_O D).Nonempty) :
    let d_sub : S → ↥S_hat → ℝ := fun s y ↦ d s y.1
    (rdFeasibleChannels P_O d_sub D).Nonempty ∧
      rateDistortion S_hat d P_O D =
        InformationTheory.rateDistortion P_O d_sub D / Real.log 2 ∧
      ∃ W ∈ feasibleTestChannels S_hat d P_O D,
        channelMutualInfo P_O W = rateDistortion S_hat d P_O D := by
  intro d_sub
  obtain ⟨W₁, hW₁⟩ := hne
  have hW₁_m := mem_feasibleTestChannels_iff.mp hW₁
  obtain ⟨y₀⟩ := exists_subchannel_of_feasible ⟨W₁, hW₁⟩
  have hfeas_sub : (rdFeasibleChannels P_O d_sub D).Nonempty := by
    refine ⟨restrictToSubChannel P_O W₁ y₀ hW₁_m.1, ?_⟩
    rw [mem_rdFeasibleChannels_iff, expectedDistortion_restrictToSubChannel]
    exact hW₁_m.2
  obtain ⟨W₀_sub, hW₀_sub, hW₀_nat⟩ :=
    exists_mem_rdFeasibleChannels_channelMutualInfoNat_eq_rateDistortion P_O d_sub hfeas_sub
  let W₀ := liftSubChannel W₀_sub
  have hW₀_feas : W₀ ∈ feasibleTestChannels S_hat d P_O D := by
    rw [mem_feasibleTestChannels_iff]
    refine ⟨fun s _ ↦ liftSubChannel_support W₀_sub s, ?_⟩
    rw [expectedDistortion_liftSubChannel]
    exact hW₀_sub
  have hW₀_mi : channelMutualInfo P_O W₀ =
      InformationTheory.rateDistortion P_O d_sub D / Real.log 2 := by
    rw [channelMutualInfo_liftSubChannel, ← hW₀_nat,
      channelMutualInfoNat_eq_log_two_mul_channelMutualInfo,
      mul_div_cancel_left₀ _ log_two_pos_lsc.ne']
  have hle_all : ∀ W ∈ feasibleTestChannels S_hat d P_O D,
      InformationTheory.rateDistortion P_O d_sub D / Real.log 2 ≤ channelMutualInfo P_O W := by
    intro W hW
    have hW_m := mem_feasibleTestChannels_iff.mp hW
    rw [div_le_iff₀ log_two_pos_lsc, mul_comm,
      ← channelMutualInfo_restrictToSubChannel P_O W y₀ hW_m.1,
      ← channelMutualInfoNat_eq_log_two_mul_channelMutualInfo]
    exact rateDistortion_le_of_mem_rdFeasibleChannels (by
      rw [mem_rdFeasibleChannels_iff, expectedDistortion_restrictToSubChannel]
      exact hW_m.2)
  have hR_eq : rateDistortion S_hat d P_O D =
      InformationTheory.rateDistortion P_O d_sub D / Real.log 2 := by
    refine le_antisymm ?_ (by
      rw [rateDistortion_def]
      exact le_csInf ⟨_, W₁, hW₁, rfl⟩ fun _ ⟨W, hW, h⟩ ↦ h ▸ hle_all W hW)
    exact (rateDistortion_le_of_mem hW₀_feas).trans_eq hW₀_mi
  exact ⟨hfeas_sub, hR_eq, W₀, hW₀_feas, hW₀_mi.trans hR_eq.symm⟩

/-- **Attainment of the rate–distortion infimum**: whenever `feasibleTestChannels S_hat d P_O D`
is nonempty, there exists a feasible test channel achieving `rateDistortion S_hat d P_O D`. -/
theorem exists_feasibleTestChannel_eq_rateDistortion {S_hat : Finset S} {d : S → S → ℝ}
    {P_O : PMF S} {D : ℝ} (hne : (feasibleTestChannels S_hat d P_O D).Nonempty) :
    ∃ W ∈ feasibleTestChannels S_hat d P_O D,
      channelMutualInfo P_O W = rateDistortion S_hat d P_O D := by
  classical
  exact (exists_feasibleTestChannel_eq_rateDistortion_aux hne).2.2

/-- **Lower semicontinuity / right-continuity of `rateDistortion`**: if `D_seq k → D` and for each
`k` there is a feasible test channel at `D_seq k` with `rateDistortion ≤ r`, then
`feasibleTestChannels S_hat d P_O D` is nonempty and `rateDistortion S_hat d P_O D ≤ r`. -/
theorem rateDistortion_le_of_tendsto {S_hat : Finset S} {d : S → S → ℝ} {P_O : PMF S}
    {D r : ℝ} {D_seq : ℕ → ℝ} (hD : Tendsto D_seq atTop (𝓝 D))
    (hfeas : ∀ k, (feasibleTestChannels S_hat d P_O (D_seq k)).Nonempty)
    (hle : ∀ k, rateDistortion S_hat d P_O (D_seq k) ≤ r) :
    (feasibleTestChannels S_hat d P_O D).Nonempty ∧ rateDistortion S_hat d P_O D ≤ r := by
  classical
  have : Nonempty ↥S_hat := exists_subchannel_of_feasible (hfeas 0)
  let d_sub : S → ↥S_hat → ℝ := fun s y ↦ d s y.1
  have hsub_feas : ∀ k, (rdFeasibleChannels P_O d_sub (D_seq k)).Nonempty := fun k ↦
    (exists_feasibleTestChannel_eq_rateDistortion_aux (hfeas k)).1
  have hmin_le : minExpectedDistortion P_O d_sub ≤ D :=
    ge_of_tendsto hD (Eventually.of_forall fun k ↦
      (rdFeasibleChannels_nonempty_iff P_O d_sub (D_seq k)).mp (hsub_feas k))
  have hsub_D : (rdFeasibleChannels P_O d_sub D).Nonempty :=
    (rdFeasibleChannels_nonempty_iff P_O d_sub D).mpr hmin_le
  have hne_D : (feasibleTestChannels S_hat d P_O D).Nonempty := by
    obtain ⟨W_sub, hW_sub⟩ := hsub_D
    refine ⟨liftSubChannel W_sub, mem_feasibleTestChannels_iff.mpr
      ⟨fun s _ ↦ liftSubChannel_support W_sub s, ?_⟩⟩
    rwa [expectedDistortion_liftSubChannel]
  refine ⟨hne_D, ?_⟩
  let D' : ℕ → ℝ := fun k ↦ max D (D_seq k)
  have hD'_within : Tendsto D' atTop (𝓝[Ici D] D) := by
    have hD'_tend : Tendsto D' atTop (𝓝 D) := by
      simpa [max_self] using (tendsto_const_nhds (x := D)).max hD
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hD'_tend
      (Eventually.of_forall fun k ↦ le_max_left D (D_seq k))
  have hR_tend :
      Tendsto (fun k ↦ InformationTheory.rateDistortion P_O d_sub (D' k)) atTop
        (𝓝 (InformationTheory.rateDistortion P_O d_sub D)) :=
    (continuousWithinAt_Ici_rateDistortion P_O d_sub hsub_D).tendsto.comp hD'_within
  have hR_le : ∀ k, InformationTheory.rateDistortion P_O d_sub (D' k) ≤ Real.log 2 * r :=
    fun k ↦ by
      have h_eq := (exists_feasibleTestChannel_eq_rateDistortion_aux (hfeas k)).2.1
      refine (rateDistortion_anti P_O d_sub (hsub_feas k) (le_max_right D (D_seq k))).trans ?_
      rw [(div_eq_iff log_two_pos_lsc.ne').mp h_eq.symm, mul_comm]
      exact mul_le_mul_of_nonneg_left (hle k) log_two_pos_lsc.le
  rw [(exists_feasibleTestChannel_eq_rateDistortion_aux hne_D).2.1, div_le_iff₀ log_two_pos_lsc,
    mul_comm]
  exact le_of_tendsto hR_tend (Eventually.of_forall hR_le)

/-- Extended-real lower semicontinuity / right-continuity of `rateDistortionEReal`. -/
theorem rateDistortionEReal_le_of_tendsto {S_hat : Finset S} {d : S → S → ℝ} {P_O : PMF S}
    {D r : ℝ} {D_seq : ℕ → ℝ} (hD : Tendsto D_seq atTop (𝓝 D))
    (hfeas : ∀ k, (feasibleTestChannels S_hat d P_O (D_seq k)).Nonempty)
    (hle : ∀ k, rateDistortion S_hat d P_O (D_seq k) ≤ r) :
    rateDistortionEReal S_hat d P_O D ≤ (r : EReal) := by
  obtain ⟨hne, hle'⟩ := rateDistortion_le_of_tendsto hD hfeas hle
  rw [rateDistortionEReal_eq_coe_of_nonempty hne, EReal.coe_le_coe_iff]
  exact hle'

end WithFintype

end RateDistortionCompactness

/-! ### Finite-alphabet lossy source coding theorem -/

section LossySourceCoding

/-- Average per-letter distortion `(∑ i : Fin m, d (x i) (y i)) / m` of two length-`m` blocks,
reusing `InformationTheory.separableBlockDistortion`. -/
abbrev blockDistortion {S : Type*} (d : S → S → ℝ) (m : ℕ) (x y : Fin m → S) : ℝ :=
  InformationTheory.separableBlockDistortion m d x y

theorem blockDistortion_def {S : Type*} (d : S → S → ℝ) (m : ℕ) (x y : Fin m → S) :
    blockDistortion d m x y = (∑ i : Fin m, d (x i) (y i)) / (m : ℝ) := by
  unfold blockDistortion; rw [InformationTheory.separableBlockDistortion_def]

theorem blockDistortion_nonneg {S : Type*} {d : S → S → ℝ} (hd : ∀ s s_hat, 0 ≤ d s s_hat)
    (m : ℕ) (x y : Fin m → S) : 0 ≤ blockDistortion d m x y :=
  InformationTheory.separableBlockDistortion_nonneg m hd x y

/-- Expected per-letter block distortion of a `LossySourceCode S S m M` under the i.i.d. product
source `P_O^⊗m`, reusing `InformationTheory.directAvgDistortion`. -/
abbrev sourceCodeExpectedDistortion {S : Type*} [Fintype S] (d : S → S → ℝ) (P_O : PMF S)
    {m M : ℕ} (C : LossySourceCode S S m M) : ℝ :=
  InformationTheory.directAvgDistortion P_O (blockDistortion d m) C

theorem sourceCodeExpectedDistortion_def {S : Type*} [Fintype S] (d : S → S → ℝ) (P_O : PMF S)
    {m M : ℕ} (C : LossySourceCode S S m M) :
    sourceCodeExpectedDistortion d P_O C =
      ∑ x : Fin m → S, (PMF.pi (fun _ : Fin m ↦ P_O) x).toReal *
        blockDistortion d m x (C.decoder (C.encoder x)) := by
  simp only [directAvgDistortion_def, iidProdLaw_def, LossySourceCode.reconstruct_def]

/-- Nonnegative global upper bound `max 0 (sup d)` on a single-letter distortion measure `d` over
a nonempty finite alphabet `S`. -/
def maxDistortion {S : Type*} [Fintype S] [Nonempty S] (d : S → S → ℝ) : ℝ :=
  max 0 (Finset.univ.sup' Finset.univ_nonempty (fun p : S × S ↦ d p.1 p.2))

theorem maxDistortion_def {S : Type*} [Fintype S] [Nonempty S] (d : S → S → ℝ) :
    maxDistortion d =
      max 0 (Finset.univ.sup' Finset.univ_nonempty (fun p : S × S ↦ d p.1 p.2)) := by
  unfold maxDistortion; rfl

theorem maxDistortion_nonneg {S : Type*} [Fintype S] [Nonempty S] (d : S → S → ℝ) :
    0 ≤ maxDistortion d := by rw [maxDistortion_def]; exact le_max_left _ _

theorem le_maxDistortion {S : Type*} [Fintype S] [Nonempty S] (d : S → S → ℝ) (s s_hat : S) :
    d s s_hat ≤ maxDistortion d := by
  rw [maxDistortion_def]
  exact (Finset.le_sup' (fun p : S × S ↦ d p.1 p.2) (Finset.mem_univ (s, s_hat))).trans
    (le_max_right _ _)

theorem blockDistortion_le_maxDistortion {S : Type*} [Fintype S] [Nonempty S]
    (d : S → S → ℝ) {m : ℕ} (hm : 1 ≤ m) (x y : Fin m → S) :
    blockDistortion d m x y ≤ maxDistortion d :=
  InformationTheory.separableBlockDistortion_le_const hm (le_maxDistortion d) x y

/-- Factorization of an i.i.d. product PMF along `Equiv.piSplitAt i`. -/
theorem pi_piSplitAt_symm {ι α : Type*} [Fintype ι] [DecidableEq ι] (μ : PMF α) (i : ι) (a : α)
    (rest : {k // k ≠ i} → α) :
    PMF.pi (fun _ : ι ↦ μ) ((Equiv.piSplitAt i (fun _ ↦ α)).symm (a, rest)) =
      μ a * PMF.pi (fun _ : {k // k ≠ i} ↦ μ) rest := by
  let eqv := (Equiv.piSplitAt i (fun _ ↦ α)).symm
  rw [PMF.pi_apply, PMF.pi_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hi : eqv (a, rest) i = a := by simp [eqv]
  rw [hi]; congr 1; rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
  let esub : ↥(Finset.univ.erase i) ≃ {k : ι // k ≠ i} :=
    { toFun := fun k ↦ ⟨k.1, (Finset.mem_erase.mp k.2).1⟩
      invFun := fun k ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← esub.symm.prod_comp]; refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hk : eqv (a, rest) k.1 = rest k := by simp [eqv, k.2]
  change μ (eqv (a, rest) k.1) = μ (rest k); rw [hk]

/-- **Asymptotic finite-alphabet lossy source coding theorem**: for any feasible test channel
`W ∈ feasibleTestChannels S_hat d P_O D₀` with `channelMutualInfo P_O W < R_src` and `0 < ε`,
taking `M m := max 1 ⌈(2 : ℝ) ^ ((m : ℝ) * ((channelMutualInfo P_O W + R_src) / 2))⌉₊`, for all
sufficiently large `m` there exists a deterministic `(m, M m)` lossy source code whose decoder
outputs lie in `S_hat` and whose expected per-letter distortion is at most `D₀ + ε`. -/
theorem exists_sourceCode_eventually_of_feasible {S : Type*} [Fintype S] {S_hat : Finset S}
    {d : S → S → ℝ} (hd : ∀ s s_hat, 0 ≤ d s s_hat) {P_O : PMF S} {D₀ : ℝ} (R_src : ℝ)
    {ε : ℝ} {W : DiscreteChannel S S} (hW : W ∈ feasibleTestChannels S_hat d P_O D₀)
    (hR : channelMutualInfo P_O W < R_src) (hε : 0 < ε) :
    let R_code : ℝ := (channelMutualInfo P_O W + R_src) / 2
    let M : ℕ → ℕ := fun m ↦ max 1 ⌈(2 : ℝ) ^ ((m : ℝ) * R_code)⌉₊
    ∀ᶠ m in atTop, ∃ C : LossySourceCode S S m (M m),
      (∀ k i, C.decoder k i ∈ S_hat) ∧ sourceCodeExpectedDistortion d P_O C ≤ D₀ + ε := by
  intro R_code M
  classical
  have hW_m := mem_feasibleTestChannels_iff.mp hW
  obtain ⟨s₀, hs₀⟩ := P_O.support_nonempty
  have : Nonempty S := ⟨s₀⟩
  obtain ⟨y₀_val, hy₀⟩ := (W s₀).support_nonempty
  let y₀ : ↥S_hat := ⟨y₀_val, hW_m.1 s₀ hs₀ hy₀⟩
  let d_sub : S → ↥S_hat → ℝ := fun s y ↦ d s y.1
  let W_sub : DiscreteChannel S ↥S_hat := restrictToSubChannel P_O W y₀ hW_m.1
  have hW_sub_dist : InformationTheory.expectedDistortion P_O W_sub d_sub ≤ D₀ := by
    rw [expectedDistortion_restrictToSubChannel]
    exact hW_m.2
  have hW_sub_mi : channelMutualInfoNat P_O W_sub =
      Real.log 2 * channelMutualInfo P_O W := by
    rw [channelMutualInfoNat_eq_log_two_mul_channelMutualInfo,
      channelMutualInfo_restrictToSubChannel]
  set I : ℝ := channelMutualInfo P_O W
  set δ : ℝ := (R_src - I) / 4
  have hδ : 0 < δ := by dsimp [δ, I]; linarith
  have hR_code_eq : R_code = I + 2 * δ := by dsimp [R_code, δ, I]; ring
  set γ : ℝ := ε / 2
  have hγ : 0 < γ := half_pos hε
  set η : ℝ := Real.log 2 * δ
  have hη : 0 < η := mul_pos log_two_pos_lsc hδ
  set Δ : ℝ := maxDistortion d
  have hΔ_nn : 0 ≤ Δ := maxDistortion_nonneg d
  have hD₀_nn : 0 ≤ D₀ := (expectedDistortion_nonneg hd P_O W).trans hW_m.2
  set Vd : ℝ := ∑ w : S × ↥S_hat, (channelJointPMF P_O W_sub w).toReal *
    (d_sub w.1 w.2 - InformationTheory.expectedDistortion P_O W_sub d_sub) ^ 2
  set Vi : ℝ := (Real.log 2) ^ 2 * channelInfoVariance P_O W_sub
  let f₁ : ℕ → ℝ := fun m ↦ Vd / ((m : ℝ) * γ ^ 2)
  let f₂ : ℕ → ℝ := fun m ↦ Vi / ((m : ℝ) * η ^ 2)
  let f₃ : ℕ → ℝ := fun m ↦ Real.exp (-Real.exp ((m : ℝ) * η))
  have ht_inv : ∀ c r : ℝ, Tendsto (fun m : ℕ ↦ c / ((m : ℝ) * r ^ 2)) atTop (𝓝 0) :=
    fun c r ↦ ((tendsto_const_nhds (x := c / r ^ 2)).div_atTop
      tendsto_natCast_atTop_atTop).congr fun m ↦ by rw [div_div, mul_comm (r ^ 2)]
  have ht₃ : Tendsto f₃ atTop (𝓝 0) := by
    have hmη : Tendsto (fun m : ℕ ↦ (m : ℝ) * η) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hη
    exact Real.tendsto_exp_atBot.comp
      (Filter.tendsto_neg_atTop_atBot.comp (Real.tendsto_exp_atTop.comp hmη))
  have htot : Tendsto (fun m ↦ Δ * (f₁ m + f₂ m + f₃ m)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := Δ)).mul
      (((ht_inv Vd γ).add (ht_inv Vi η)).add ht₃)
  filter_upwards [eventually_ge_atTop 1, htot.eventually (Iic_mem_nhds hγ)] with m hm hsmall
  obtain ⟨C_sub, hC_sub⟩ := exists_lossySourceCode_directExcessProb_le hm (le_max_left 1 _) P_O
    W_sub d_sub hW_sub_dist hγ hη
  let C : LossySourceCode S S m (M m) :=
    { encoder := C_sub.encoder, decoder := fun k i ↦ (C_sub.decoder k i).1 }
  refine ⟨C, fun k i ↦ (C_sub.decoder k i).2, ?_⟩
  have hrec : ∀ x : Fin m → S,
      blockDistortion d m x (C.reconstruct x) =
        separableBlockDistortion m d_sub x (C_sub.reconstruct x) := fun x ↦ by
    simp [blockDistortion, separableBlockDistortion_def, LossySourceCode.reconstruct_def, C, d_sub]
  have havg_eq : sourceCodeExpectedDistortion d P_O C =
      indirectAvgDistortion (diagPMF P_O) (separableBlockDistortion m d_sub) C_sub := by
    change directAvgDistortion P_O (blockDistortion d m) C = _
    rw [← directAvgDistortion_eq_indirectAvgDistortion_diagPMF, directAvgDistortion_def,
      directAvgDistortion_def]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [hrec x]
  have hbd_Δ : ∀ x : Fin m → S, ∀ y : Fin m → ↥S_hat,
      separableBlockDistortion m d_sub x y ≤ Δ := fun x y ↦
    separableBlockDistortion_le_const hm (fun s u ↦ le_maxDistortion d s u.1) x y
  have havg_le : sourceCodeExpectedDistortion d P_O C ≤
      (D₀ + γ) + max 0 (Δ - (D₀ + γ)) *
        directExcessProb P_O (separableBlockDistortion m d_sub) (D₀ + γ) C_sub := by
    rw [havg_eq, directExcessProb_eq_indirectExcessProb_diagPMF]
    exact indirectAvgDistortion_le_add_mul_indirectExcessProb (diagPMF P_O) hbd_Δ (D₀ + γ) C_sub
  have hexp_bound :
      Real.exp (-(M m : ℝ) * Real.exp (-(m : ℝ) * (channelMutualInfoNat P_O W_sub + η))) ≤
        f₃ m := by
    refine Real.exp_le_exp.mpr ?_; rw [neg_mul]; refine neg_le_neg ?_
    have hMm : (2 : ℝ) ^ ((m : ℝ) * R_code) ≤ (M m : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
    have hpow_exp : (2 : ℝ) ^ ((m : ℝ) * R_code) =
        Real.exp ((m : ℝ) * (Real.log 2 * (I + 2 * δ))) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), hR_code_eq]; ring_nf
    calc Real.exp ((m : ℝ) * η)
        = Real.exp ((m : ℝ) * (Real.log 2 * (I + 2 * δ))) *
            Real.exp (-(m : ℝ) * (channelMutualInfoNat P_O W_sub + η)) := by
          rw [← Real.exp_add, hW_sub_mi]; congr 1; dsimp [η]; ring
      _ ≤ (M m : ℝ) * Real.exp (-(m : ℝ) * (channelMutualInfoNat P_O W_sub + η)) := by
          rw [← hpow_exp]; exact mul_le_mul_of_nonneg_right hMm (Real.exp_pos _).le
  calc sourceCodeExpectedDistortion d P_O C
      ≤ (D₀ + γ) + Δ * directExcessProb P_O (separableBlockDistortion m d_sub) (D₀ + γ) C_sub :=
        havg_le.trans (add_le_add_right (mul_le_mul_of_nonneg_right
          (max_le hΔ_nn (by linarith)) (directExcessProb_nonneg _ _ _ _)) _)
    _ ≤ (D₀ + γ) + Δ * (f₁ m + f₂ m + f₃ m) :=
        add_le_add_right (mul_le_mul_of_nonneg_left
          (hC_sub.trans (add_le_add (add_le_add le_rfl le_rfl) hexp_bound)) hΔ_nn) _
    _ ≤ (D₀ + γ) + γ := add_le_add_right hsmall _
    _ = D₀ + ε := by dsimp [γ]; ring

end LossySourceCoding

end Papers.arxiv_2604_15698

end
