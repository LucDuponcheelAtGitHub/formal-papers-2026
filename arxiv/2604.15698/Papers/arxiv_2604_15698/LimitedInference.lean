module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianfeng Xu, "Rate-Distortion Theory for
   Deductive Sources under Closure Fidelity", arXiv:2604.15698 (v1),
   https://arxiv.org/abs/2604.15698. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_15698.LimitedInferenceZeroRate

import PaperLib.InformationTheory.ChannelCapacity.Converse
import PaperLib.InformationTheory.Entropy.Conditional
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Limited Inference: Positive-Distortion Rate–Depth–Distortion Decomposition

Formalization of Section VI.C (positive-distortion rate–depth–distortion decomposition),
Appendix A.5, and Example 11.3 (Appendix C) of Jianfeng Xu, *Rate-Distortion Theory for Deductive
Sources under Closure Fidelity* (`arXiv:2604.15698v1`), re-exporting `FiniteStepDefs` and
`LimitedInferenceZeroRate`:

- **Positive-distortion rate–depth–distortion decomposition** (Section VI.C, Appendix A.5):
  `deltaCoreRateDistortion`, `deltaCoreRateDistortionEReal`,
  `expectedDistortion_deltaClosureDistortion_eq`,
  `rateDepthDistortion_eq_mul_deltaCoreRateDistortion`,
  `rateDepthDistortionEReal_eq_mul_deltaCoreRateDistortionEReal`,
  `sourceMass_mul_pmfEntropyBase_condPMF_mono`, `deltaSourceMass_mul_entropy_antitone`,
  `deltaSourceMass_mul_entropy_succ_le`.
- **Concrete two-step shortcut rate–depth example** (Appendix C, Example 11.3):
  `ExSixStmt`, `exRateDepthSO`, `exRateDepthStep`, `exRateDepthClosure`, `exRateDepthFSC`,
  `exRateDepth_deltaAtomCore`, `exRateDepth_isDeltaCoreDisjoint`, `exRateDepth_rate_zero`,
  `exRateDepth_rate_one`, `exRateDepth_rate_two`.

## Main declarations

- `deltaCoreRateDistortion`, `deltaCoreRateDistortionEReal`,
  `expectedDistortion_deltaClosureDistortion_eq`,
  `rateDepthDistortion_eq_mul_deltaCoreRateDistortion`,
  `rateDepthDistortionEReal_eq_mul_deltaCoreRateDistortionEReal`,
  `sourceMass_mul_pmfEntropyBase_condPMF_mono`, `deltaSourceMass_mul_entropy_antitone`,
  `deltaSourceMass_mul_entropy_succ_le`, `exRateDepthFSC`, `exRateDepth_deltaAtomCore`,
  `exRateDepth_isDeltaCoreDisjoint`, `exRateDepth_rate_zero`, `exRateDepth_rate_one`,
  `exRateDepth_rate_two` (all in `Papers.arxiv_2604_15698`).

## Source correspondence

- Section VI.C (`main.tex:1476-1684`), Definition 6.6 (Eq. (6.4), `main.tex:1592-1606`),
  Theorem 6.2 (Eq. (6.5), `main.tex:1608-1655`), Appendix A.5 (`main.tex:2843-2928`), and
  Example 11.3 (Appendix C, `main.tex:3519-3577`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset InformationTheory MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2604_15698

/-! ### Section VI.C (Part 2): Positive-distortion rate–depth–distortion laws -/

section PositiveDistortionRateDepthLaws

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The `Δ`-core sub-source rate–distortion function
`R^{(A_Δ)}(D'; d_{\Cn}^Δ, π_Δ)`, defined as the rate–distortion function of the conditioned
`Δ`-core sub-source `deltaCondPMF P_O F Δ S_O` on reconstruction alphabet `S_hat` under
`deltaClosureDistortion F Δ S_O`. -/
def deltaCoreRateDistortion (F : FiniteStepClosure S) (Δ : ℕ) (S_O S_hat : Finset S)
    (P_O : PMF S) (D' : ℝ) : ℝ :=
  rateDistortion S_hat (deltaClosureDistortion F Δ S_O) (deltaCondPMF P_O F Δ S_O) D'

theorem deltaCoreRateDistortion_def (F : FiniteStepClosure S) (Δ : ℕ) (S_O S_hat : Finset S)
    (P_O : PMF S) (D' : ℝ) :
    deltaCoreRateDistortion F Δ S_O S_hat P_O D' =
      rateDistortion S_hat (deltaClosureDistortion F Δ S_O) (deltaCondPMF P_O F Δ S_O) D' := by
  cases F; unfold deltaCoreRateDistortion; rfl

/-- Extended-real `Δ`-core sub-source rate–distortion function
`R^{(A_Δ)}(D'; d_{\Cn}^Δ, π_Δ) ∈ EReal`. -/
def deltaCoreRateDistortionEReal (F : FiniteStepClosure S) (Δ : ℕ) (S_O S_hat : Finset S)
    (P_O : PMF S) (D' : ℝ) : EReal :=
  rateDistortionEReal S_hat (deltaClosureDistortion F Δ S_O) (deltaCondPMF P_O F Δ S_O) D'

theorem deltaCoreRateDistortionEReal_def (F : FiniteStepClosure S) (Δ : ℕ) (S_O S_hat : Finset S)
    (P_O : PMF S) (D' : ℝ) :
    deltaCoreRateDistortionEReal F Δ S_O S_hat P_O D' =
      rateDistortionEReal S_hat (deltaClosureDistortion F Δ S_O)
        (deltaCondPMF P_O F Δ S_O) D' := by
  cases F; unfold deltaCoreRateDistortionEReal; rfl

/-- Expected `Δ`-step closure distortion decomposes as `P_Δ` times the expected distortion under
the conditioned `Δ`-core distribution `π_Δ`. -/
theorem expectedDistortion_deltaClosureDistortion_eq {F : FiniteStepClosure S}
    {S_O : Finset S} {P_O : PMF S} {Δ : ℕ}
    (hsupp : P_O.support ⊆ (S_O : Set S))
    (hPΔ : 0 < deltaSourceMass P_O F Δ S_O) (W : DiscreteChannel S S) :
    expectedDistortion (deltaClosureDistortion F Δ S_O) P_O W =
      deltaSourceMass P_O F Δ S_O *
        expectedDistortion (deltaClosureDistortion F Δ S_O) (deltaCondPMF P_O F Δ S_O) W := by
  set A_Δ := deltaAtomCore F Δ S_O
  have hPΔ' : 0 < sourceMass P_O A_Δ := by rwa [← deltaSourceMass_def]
  rw [expectedDistortion_def, expectedDistortion_def, deltaSourceMass_def, deltaCondPMF_def,
    ← sum_toReal_mul_eq_sourceMass_mul_sum_condPMF hPΔ',
    ← Finset.sum_add_sum_compl A_Δ]
  suffices hzero : (∑ s ∈ A_Δᶜ, (P_O s).toReal *
      ∑ s_hat : S, (W s s_hat).toReal * deltaClosureDistortion F Δ S_O s s_hat) = 0 by
    rw [hzero, add_zero]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  by_cases hs0 : P_O s = 0
  · simp [hs0]
  · have hs_SO : s ∈ S_O := hsupp ((P_O.mem_support_iff s).mpr hs0)
    have hs_red : s ∈ deltaRedundantPart F Δ S_O := by
      rw [deltaRedundantPart_def]
      exact mem_sdiff.mpr ⟨hs_SO, Finset.mem_compl.mp hs⟩
    have hinner : (∑ s_hat : S, (W s s_hat).toReal *
        deltaClosureDistortion F Δ S_O s s_hat) = 0 :=
      Finset.sum_eq_zero fun s_hat _ ↦ by
        rw [deltaClosureDistortion_eq_zero_of_mem_deltaRedundantPart hs_red s_hat, mul_zero]
    rw [hinner, mul_zero]

private lemma feasibleTestChannels_delta_iff_nonempty {F : FiniteStepClosure S}
    {S_O S_hat : Finset S} {P_O : PMF S} (hsupp : P_O.support ⊆ (S_O : Set S)) {Δ : ℕ}
    {D : ℝ} (hPΔ : 0 < deltaSourceMass P_O F Δ S_O) :
    (feasibleTestChannels S_hat (deltaClosureDistortion F Δ S_O) P_O D).Nonempty ↔
      (feasibleTestChannels S_hat (deltaClosureDistortion F Δ S_O) (deltaCondPMF P_O F Δ S_O)
        (D / deltaSourceMass P_O F Δ S_O)).Nonempty := by
  set A_Δ := deltaAtomCore F Δ S_O
  set P_Δ := deltaSourceMass P_O F Δ S_O
  set π_Δ := deltaCondPMF P_O F Δ S_O
  have hPΔ' : 0 < sourceMass P_O A_Δ := by rwa [← deltaSourceMass_def]
  have hπ_def : π_Δ = condPMF P_O A_Δ := deltaCondPMF_def P_O F Δ S_O
  refine ⟨fun ⟨W, hW⟩ ↦ ?_, fun ⟨W_A, hWA⟩ ↦ ?_⟩
  · rw [mem_feasibleTestChannels_iff] at hW
    refine ⟨W, mem_feasibleTestChannels_iff.mpr ⟨fun s hsπ ↦ ?_, ?_⟩⟩
    · have hsπ' : condPMF P_O A_Δ s ≠ 0 := by rwa [← hπ_def]
      have hs : s ∈ A_Δ ∧ P_O s ≠ 0 :=
        (mem_support_condPMF_iff hPΔ' s).mp (((condPMF P_O A_Δ).mem_support_iff s).mpr hsπ')
      exact hW.1 s hs.2
    · rw [le_div_iff₀' hPΔ, ← expectedDistortion_deltaClosureDistortion_eq hsupp hPΔ W]
      exact hW.2
  · rw [mem_feasibleTestChannels_iff] at hWA
    refine ⟨homogenizeChannel A_Δ P_O W_A, mem_feasibleTestChannels_iff.mpr ⟨fun s hs0 ↦ ?_, ?_⟩⟩
    · by_cases hsA : s ∈ A_Δ
      · rw [homogenizeChannel_apply_of_mem P_O W_A hsA]
        have hsπ : π_Δ s ≠ 0 := by
          rw [hπ_def]
          exact ((condPMF P_O A_Δ).mem_support_iff s).mp
            ((mem_support_condPMF_iff hPΔ' s).mpr ⟨hsA, hs0⟩)
        exact hWA.1 s hsπ
      · rw [homogenizeChannel_apply_of_notMem P_O W_A hsA]
        exact (support_channelOutputPMF_subset_iff S_hat (condPMF P_O A_Δ) W_A).mpr
          fun s hs ↦ hWA.1 s (hπ_def.symm ▸ hs)
    · rw [expectedDistortion_deltaClosureDistortion_eq hsupp hPΔ (homogenizeChannel A_Δ P_O W_A)]
      have hcore_eq : expectedDistortion (deltaClosureDistortion F Δ S_O) π_Δ
          (homogenizeChannel A_Δ P_O W_A) =
          expectedDistortion (deltaClosureDistortion F Δ S_O) π_Δ W_A := by
        rw [expectedDistortion_def, expectedDistortion_def]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        by_cases hsπ : π_Δ s = 0
        · simp [hsπ]
        · have hsπ' : condPMF P_O A_Δ s ≠ 0 := by rwa [← hπ_def]
          have hsA : s ∈ A_Δ :=
            ((mem_support_condPMF_iff hPΔ' s).mp
              (((condPMF P_O A_Δ).mem_support_iff s).mpr hsπ')).1
          rw [homogenizeChannel_apply_of_mem P_O W_A hsA]
      rw [hcore_eq]
      exact (mul_le_mul_of_nonneg_left hWA.2 hPΔ.le).trans_eq (mul_div_cancel₀ D hPΔ.ne')

/-- **Full rate–depth–distortion decomposition**: for every inference depth `Δ : ℕ` and distortion
level `D : ℝ`,
`R_{\mathrm{sem}}(D, Δ; d_{\Cn}^Δ, P_O) = P_Δ * R^{(A_Δ)}(D / P_Δ; d_{\Cn}^Δ, π_Δ)`. -/
theorem rateDepthDistortion_eq_mul_deltaCoreRateDistortion {F : FiniteStepClosure S}
    {S_O S_hat : Finset S} {P_O : PMF S}
    (hsupp : P_O.support ⊆ (S_O : Set S)) (Δ : ℕ) (D : ℝ) :
    rateDepthDistortion F S_O S_hat P_O Δ D =
      deltaSourceMass P_O F Δ S_O *
        deltaCoreRateDistortion F Δ S_O S_hat P_O (D / deltaSourceMass P_O F Δ S_O) := by
  set A_Δ := deltaAtomCore F Δ S_O
  set P_Δ := deltaSourceMass P_O F Δ S_O
  set π_Δ := deltaCondPMF P_O F Δ S_O
  rcases eq_or_lt_of_le (sourceMass_nonneg P_O A_Δ) with h0 | hPΔ'
  · rw [← deltaSourceMass_def] at h0
    change 0 = P_Δ at h0
    rw [← h0, zero_mul]
    exact rateDepthDistortion_of_deltaSourceMass_eq_zero hsupp h0.symm D
  · have hPΔ : 0 < P_Δ := by
      change 0 < deltaSourceMass P_O F Δ S_O; rwa [deltaSourceMass_def]
    have hπ_def : π_Δ = condPMF P_O A_Δ := deltaCondPMF_def P_O F Δ S_O
    have hrestrict : ∀ {W : DiscreteChannel S S},
        W ∈ feasibleTestChannels S_hat (deltaClosureDistortion F Δ S_O) P_O D →
          W ∈ feasibleTestChannels S_hat (deltaClosureDistortion F Δ S_O) π_Δ (D / P_Δ) := by
      intro W hW
      rw [mem_feasibleTestChannels_iff] at hW ⊢
      refine ⟨fun s hsπ ↦ ?_, ?_⟩
      · have hsπ' : condPMF P_O A_Δ s ≠ 0 := by rwa [← hπ_def]
        have hs : s ∈ A_Δ ∧ P_O s ≠ 0 :=
          (mem_support_condPMF_iff hPΔ' s).mp (((condPMF P_O A_Δ).mem_support_iff s).mpr hsπ')
        exact hW.1 s hs.2
      · rw [le_div_iff₀' hPΔ, ← expectedDistortion_deltaClosureDistortion_eq hsupp hPΔ W]
        exact hW.2
    have hextend : ∀ {W_A : DiscreteChannel S S},
        W_A ∈ feasibleTestChannels S_hat (deltaClosureDistortion F Δ S_O) π_Δ (D / P_Δ) →
          homogenizeChannel A_Δ P_O W_A ∈
            feasibleTestChannels S_hat (deltaClosureDistortion F Δ S_O) P_O D := by
      intro W_A hWA
      rw [mem_feasibleTestChannels_iff] at hWA ⊢
      refine ⟨fun s hs0 ↦ ?_, ?_⟩
      · by_cases hsA : s ∈ A_Δ
        · rw [homogenizeChannel_apply_of_mem P_O W_A hsA]
          have hsπ : π_Δ s ≠ 0 := by
            rw [hπ_def]
            exact ((condPMF P_O A_Δ).mem_support_iff s).mp
              ((mem_support_condPMF_iff hPΔ' s).mpr ⟨hsA, hs0⟩)
          exact hWA.1 s hsπ
        · rw [homogenizeChannel_apply_of_notMem P_O W_A hsA]
          exact (support_channelOutputPMF_subset_iff S_hat (condPMF P_O A_Δ) W_A).mpr
            fun s hs ↦ hWA.1 s (hπ_def.symm ▸ hs)
      · rw [expectedDistortion_deltaClosureDistortion_eq hsupp hPΔ
          (homogenizeChannel A_Δ P_O W_A)]
        have hcore_eq : expectedDistortion (deltaClosureDistortion F Δ S_O) π_Δ
            (homogenizeChannel A_Δ P_O W_A) =
            expectedDistortion (deltaClosureDistortion F Δ S_O) π_Δ W_A := by
          rw [expectedDistortion_def, expectedDistortion_def]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          by_cases hsπ : π_Δ s = 0
          · simp [hsπ]
          · have hsπ' : condPMF P_O A_Δ s ≠ 0 := by rwa [← hπ_def]
            have hsA : s ∈ A_Δ :=
              ((mem_support_condPMF_iff hPΔ' s).mp
                (((condPMF P_O A_Δ).mem_support_iff s).mpr hsπ')).1
            rw [homogenizeChannel_apply_of_mem P_O W_A hsA]
        rw [hcore_eq]
        exact (mul_le_mul_of_nonneg_left hWA.2 hPΔ.le).trans_eq (mul_div_cancel₀ D hPΔ.ne')
    rcases Set.eq_empty_or_nonempty
      (feasibleTestChannels S_hat (deltaClosureDistortion F Δ S_O) π_Δ (D / P_Δ)) with he | hneA
    · have heO : feasibleTestChannels S_hat (deltaClosureDistortion F Δ S_O) P_O D = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun W hW ↦
          Set.eq_empty_iff_forall_notMem.mp he W (hrestrict hW)
      rw [rateDepthDistortion_def, deltaCoreRateDistortion_def, rateDistortion_def,
        rateDistortion_def, he, heO, Set.image_empty, Set.image_empty, Real.sInf_empty, mul_zero]
    · rcases hneA with ⟨W_A₀, hWA₀⟩
      have hneA' :
          (feasibleTestChannels S_hat (deltaClosureDistortion F Δ S_O) π_Δ (D / P_Δ)).Nonempty :=
        ⟨W_A₀, hWA₀⟩
      have hneO : (feasibleTestChannels S_hat (deltaClosureDistortion F Δ S_O) P_O D).Nonempty :=
        ⟨homogenizeChannel A_Δ P_O W_A₀, hextend hWA₀⟩
      rw [rateDepthDistortion_def, deltaCoreRateDistortion_def]
      refine le_antisymm ?_ ?_
      · rw [← div_le_iff₀' hPΔ]
        conv_rhs => rw [rateDistortion_def]
        refine le_csInf (hneA'.image _) ?_
        rintro _ ⟨W_A, hWA, rfl⟩
        exact (div_le_iff₀' hPΔ).mpr
          ((rateDistortion_le_of_mem (hextend hWA)).trans_eq
            (by rw [show P_Δ = sourceMass P_O A_Δ from deltaSourceMass_def P_O F Δ S_O,
                  deltaCondPMF_def]
                exact channelMutualInfo_homogenizeChannel A_Δ P_O W_A))
      · conv_rhs => rw [rateDistortion_def]
        refine le_csInf (hneO.image _) ?_
        rintro _ ⟨W, hW, rfl⟩
        have hmul := mul_le_mul_of_nonneg_left (rateDistortion_le_of_mem (hrestrict hW)) hPΔ.le
        exact hmul.trans
          (by rw [show P_Δ = sourceMass P_O A_Δ from deltaSourceMass_def P_O F Δ S_O, hπ_def]
              exact mul_channelMutualInfo_condPMF_le P_O A_Δ W)

/-- Extended-real (`EReal`) full rate–depth–distortion decomposition handling infeasible (`⊤`)
thresholds faithfully. -/
theorem rateDepthDistortionEReal_eq_mul_deltaCoreRateDistortionEReal {F : FiniteStepClosure S}
    {S_O S_hat : Finset S} {P_O : PMF S} (hsupp : P_O.support ⊆ (S_O : Set S))
    (hne : S_hat.Nonempty) (Δ : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    rateDepthDistortionEReal F S_O S_hat P_O Δ D =
      if deltaSourceMass P_O F Δ S_O = 0 then 0
      else (deltaSourceMass P_O F Δ S_O : EReal) *
        deltaCoreRateDistortionEReal F Δ S_O S_hat P_O (D / deltaSourceMass P_O F Δ S_O) := by
  set P_Δ := deltaSourceMass P_O F Δ S_O
  rcases eq_or_lt_of_le (sourceMass_nonneg P_O (deltaAtomCore F Δ S_O)) with h0 | hPΔ'
  · rw [← deltaSourceMass_def] at h0
    change 0 = P_Δ at h0
    simp only [h0.symm, ↓reduceIte]
    obtain ⟨s_star, hs_star⟩ := hne
    let W₀ : DiscreteChannel S S := fun _ ↦ PMF.pure s_star
    have hfeas : W₀ ∈ feasibleTestChannels S_hat (deltaClosureDistortion F Δ S_O) P_O D :=
      mem_feasibleTestChannels_iff.mpr
        ⟨fun _ _ ↦ by simp [W₀, hs_star],
          (expectedDistortion_deltaClosureDistortion_eq_zero_of_deltaSourceMass_eq_zero
            hsupp h0.symm W₀).trans_le hD⟩
    have hI0 : channelMutualInfo P_O W₀ = 0 := by
      have hout : channelOutputPMF P_O W₀ = PMF.pure s_star := PMF.bind_const P_O (PMF.pure s_star)
      simp [channelMutualInfo_def, hout, W₀]
    rw [rateDepthDistortionEReal_def]
    exact le_antisymm
      ((rateDistortionEReal_le_of_mem hfeas).trans_eq (by rw [hI0, EReal.coe_zero]))
      (rateDistortionEReal_nonneg S_hat _ P_O D)
  · have hPΔ : 0 < P_Δ := by
      change 0 < deltaSourceMass P_O F Δ S_O; rwa [deltaSourceMass_def]
    simp only [hPΔ.ne', ↓reduceIte]
    rcases Set.eq_empty_or_nonempty
      (feasibleTestChannels S_hat (deltaClosureDistortion F Δ S_O) (deltaCondPMF P_O F Δ S_O)
        (D / P_Δ)) with heA | hneA
    · have heO : feasibleTestChannels S_hat (deltaClosureDistortion F Δ S_O) P_O D = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun W hW ↦ by
          have h := (feasibleTestChannels_delta_iff_nonempty hsupp hPΔ).mp ⟨W, hW⟩
          rw [heA] at h; exact h.ne_empty rfl
      rw [rateDepthDistortionEReal_def, deltaCoreRateDistortionEReal_def,
        rateDistortionEReal_eq_top_of_empty heO, rateDistortionEReal_eq_top_of_empty heA,
        EReal.coe_mul_top_of_pos hPΔ]
    · have hneO : (feasibleTestChannels S_hat (deltaClosureDistortion F Δ S_O) P_O D).Nonempty :=
        (feasibleTestChannels_delta_iff_nonempty hsupp hPΔ).mpr hneA
      rw [rateDepthDistortionEReal_def, deltaCoreRateDistortionEReal_def,
        rateDistortionEReal_eq_coe_of_nonempty hneO, rateDistortionEReal_eq_coe_of_nonempty hneA,
        ← EReal.coe_mul]
      have hreal := rateDepthDistortion_eq_mul_deltaCoreRateDistortion
        (F := F) (S_hat := S_hat) hsupp Δ D
      rw [rateDepthDistortion_def, deltaCoreRateDistortion_def] at hreal
      exact congrArg ((↑) : ℝ → EReal) hreal

omit [DecidableEq S] in
/-- For any nested finite subsets `B₁ ⊆ B₂`, the weighted conditional entropy
`sourceMass P_O B * pmfEntropyBase 2 (condPMF P_O B)` is monotone in `B`. -/
theorem sourceMass_mul_pmfEntropyBase_condPMF_mono {P_O : PMF S} {B₁ B₂ : Finset S}
    (hsub : B₁ ⊆ B₂) :
    sourceMass P_O B₁ * pmfEntropyBase 2 (condPMF P_O B₁) ≤
      sourceMass P_O B₂ * pmfEntropyBase 2 (condPMF P_O B₂) := by
  classical
  rcases eq_or_lt_of_le (sourceMass_nonneg P_O B₁) with h0 | hB₁_pos
  · rw [← h0, zero_mul]
    have hnn : 0 ≤ pmfEntropyBase 2 (condPMF P_O B₂) := by
      rw [pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def]
      exact div_nonneg (pmfShannonEntropyReal_nonneg _) (Real.log_nonneg (by norm_num))
    exact mul_nonneg (sourceMass_nonneg P_O B₂) hnn
  · have hsub_mass : sourceMass P_O B₁ ≤ sourceMass P_O B₂ := by
      rw [sourceMass_def, sourceMass_def]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ ENNReal.toReal_nonneg
    have hB₂_pos : 0 < sourceMass P_O B₂ := hB₁_pos.trans_le hsub_mass
    have hmass_cond : sourceMass (condPMF P_O B₂) B₁ =
        sourceMass P_O B₁ / sourceMass P_O B₂ := by
      rw [sourceMass_def, sourceMass_def, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [toReal_condPMF_apply hB₂_pos s, div_eq_mul_inv]
      simp [hsub hs]
    have hmass_cond_pos : 0 < sourceMass (condPMF P_O B₂) B₁ := by
      rw [hmass_cond]; exact div_pos hB₁_pos hB₂_pos
    have hcond_cond : condPMF (condPMF P_O B₂) B₁ = condPMF P_O B₁ := by
      ext s
      apply (ENNReal.toReal_eq_toReal_iff' ((condPMF _ _).apply_ne_top s)
        ((condPMF _ _).apply_ne_top s)).mp
      rw [toReal_condPMF_apply hmass_cond_pos s, toReal_condPMF_apply hB₁_pos s]
      by_cases hs : s ∈ B₁
      · have hs₂ : s ∈ B₂ := hsub hs
        simp only [hs, ↓reduceIte, toReal_condPMF_apply hB₂_pos s, hs₂, hmass_cond]
        have hne₂ : sourceMass P_O B₂ ≠ 0 := hB₂_pos.ne'
        have hne₁ : sourceMass P_O B₁ ≠ 0 := hB₁_pos.ne'
        field_simp
      · simp [hs]
    have hI_pure : ∀ μ : PMF S,
        channelMutualInfo μ (PMF.pure : DiscreteChannel S S) = pmfEntropyBase 2 μ := fun μ ↦ by
      rw [channelMutualInfo_def, show channelOutputPMF μ PMF.pure = μ from PMF.bind_pure μ,
        Finset.sum_eq_zero fun s _ ↦ by simp, sub_zero, pmfEntropyBase_def, Nat.cast_ofNat,
        ← pmfShannonEntropyReal_def]
    have hle := mul_channelMutualInfo_condPMF_le (condPMF P_O B₂) B₁
      (PMF.pure : DiscreteChannel S S)
    rw [hI_pure, hI_pure, hcond_cond, hmass_cond, div_mul_eq_mul_div,
      div_le_iff₀ hB₂_pos, mul_comm (pmfEntropyBase 2 _)] at hle
    exact hle

/-- The closed-form zero-distortion rate expression `P_Δ H(π_Δ)` is monotonically non-increasing
in the inference depth budget `Δ`. -/
theorem deltaSourceMass_mul_entropy_antitone (F : FiniteStepClosure S) (S_O : Finset S)
    (P_O : PMF S) :
    Antitone (fun Δ ↦ deltaSourceMass P_O F Δ S_O *
      pmfEntropyBase 2 (deltaCondPMF P_O F Δ S_O)) := fun _ _ hΔ ↦ by
  dsimp only
  rw [deltaSourceMass_def, deltaSourceMass_def, deltaCondPMF_def, deltaCondPMF_def]
  exact sourceMass_mul_pmfEntropyBase_condPMF_mono (deltaAtomCore_antitone F S_O hΔ)

theorem deltaSourceMass_mul_entropy_succ_le (F : FiniteStepClosure S) (S_O : Finset S)
    (P_O : PMF S) (Δ : ℕ) :
    deltaSourceMass P_O F (Δ + 1) S_O *
      pmfEntropyBase 2 (deltaCondPMF P_O F (Δ + 1) S_O) ≤
    deltaSourceMass P_O F Δ S_O *
      pmfEntropyBase 2 (deltaCondPMF P_O F Δ S_O) :=
  deltaSourceMass_mul_entropy_antitone F S_O P_O (Nat.le_succ Δ)

end PositiveDistortionRateDepthLaws

/-! ### Appendix C.4: Concrete two-step shortcut rate–depth example -/

section ConcreteExamples

/-- Six-statement ambient universe `{a, b, d, e, c, f} = Fin 6`
(`a = 0, b = 1, d = 2, e = 3, c = 4, f = 5`) for the two-step shortcut example. -/
abbrev ExSixStmt : Type := Fin 6

/-- Stored knowledge base `S_O = {a, b, d, e} = {0, 1, 2, 3}` in the two-step shortcut example. -/
@[expose] def exRateDepthSO : Finset ExSixStmt := {0, 1, 2, 3}

/-- One-step immediate-consequence operator for the rules `c ← a`, `d ← c`, `f ← b`, `e ← f`
(`4 ← 0`, `2 ← 4`, `5 ← 1`, `3 ← 5`). -/
@[expose] def exRateDepthStep (Γ : Finset ExSixStmt) : Finset ExSixStmt :=
  Γ ∪ (if (0 : ExSixStmt) ∈ Γ then {4} else ∅) ∪
    (if (4 : ExSixStmt) ∈ Γ then {2} else ∅) ∪
    (if (1 : ExSixStmt) ∈ Γ then {5} else ∅) ∪
    (if (5 : ExSixStmt) ∈ Γ then {3} else ∅)

theorem le_exRateDepthStep (Γ : Finset ExSixStmt) : Γ ⊆ exRateDepthStep Γ := by
  dsimp only [exRateDepthStep]
  exact subset_union_left.trans
    (subset_union_left.trans (subset_union_left.trans subset_union_left))

theorem exRateDepthStep_monotone : Monotone exRateDepthStep := by
  intro Γ₁ Γ₂ hsub
  have h0 : (if (0 : ExSixStmt) ∈ Γ₁ then ({4} : Finset ExSixStmt) else ∅) ⊆
      if (0 : ExSixStmt) ∈ Γ₂ then {4} else ∅ := by
    split_ifs with h₁ h₂ h₂
    · exact Subset.rfl
    · exact False.elim (h₂ (hsub h₁))
    · exact empty_subset _
    · exact Subset.rfl
  have h4 : (if (4 : ExSixStmt) ∈ Γ₁ then ({2} : Finset ExSixStmt) else ∅) ⊆
      if (4 : ExSixStmt) ∈ Γ₂ then {2} else ∅ := by
    split_ifs with h₁ h₂ h₂
    · exact Subset.rfl
    · exact False.elim (h₂ (hsub h₁))
    · exact empty_subset _
    · exact Subset.rfl
  have h1 : (if (1 : ExSixStmt) ∈ Γ₁ then ({5} : Finset ExSixStmt) else ∅) ⊆
      if (1 : ExSixStmt) ∈ Γ₂ then {5} else ∅ := by
    split_ifs with h₁ h₂ h₂
    · exact Subset.rfl
    · exact False.elim (h₂ (hsub h₁))
    · exact empty_subset _
    · exact Subset.rfl
  have h5 : (if (5 : ExSixStmt) ∈ Γ₁ then ({3} : Finset ExSixStmt) else ∅) ⊆
      if (5 : ExSixStmt) ∈ Γ₂ then {3} else ∅ := by
    split_ifs with h₁ h₂ h₂
    · exact Subset.rfl
    · exact False.elim (h₂ (hsub h₁))
    · exact empty_subset _
    · exact Subset.rfl
  exact union_subset_union
    (union_subset_union (union_subset_union (union_subset_union hsub h0) h4) h1) h5

theorem exRateDepthStep_idem_two (Γ : Finset ExSixStmt) :
    exRateDepthStep (exRateDepthStep (exRateDepthStep Γ)) =
      exRateDepthStep (exRateDepthStep Γ) := by
  revert Γ; decide

/-- Deductive closure operator for the two-step shortcut example, obtained by two applications
of `exRateDepthStep`. -/
@[expose] def exRateDepthClosure : ClosureOperator (Finset ExSixStmt) where
  toFun Γ := exRateDepthStep (exRateDepthStep Γ)
  monotone' _ _ hsub := exRateDepthStep_monotone (exRateDepthStep_monotone hsub)
  le_closure' Γ := (le_exRateDepthStep Γ).trans (le_exRateDepthStep _)
  idempotent' Γ := by
    rw [exRateDepthStep_idem_two (exRateDepthStep Γ), exRateDepthStep_idem_two Γ]

/-- Finite-step deductive closure structure for the two-step shortcut example. -/
@[expose] def exRateDepthFSC : FiniteStepClosure ExSixStmt where
  Cn := exRateDepthClosure
  step := exRateDepthStep
  le_step := le_exRateDepthStep
  step_monotone := exRateDepthStep_monotone
  step_le_closure Γ := le_exRateDepthStep (exRateDepthStep Γ)
  exists_iterate_eq_closure _ := ⟨2, rfl⟩

/-- In the two-step shortcut example, `A_0 = A_1 = S_O = {0, 1, 2, 3}` while
`A_2 = \Atom(S_O) = \Ess(S_O) = {0, 1}`. -/
theorem exRateDepth_deltaAtomCore :
    deltaAtomCore exRateDepthFSC 0 exRateDepthSO = exRateDepthSO ∧
      deltaAtomCore exRateDepthFSC 1 exRateDepthSO = exRateDepthSO ∧
      deltaAtomCore exRateDepthFSC 2 exRateDepthSO = {0, 1} ∧
      atomCore exRateDepthClosure exRateDepthSO [0, 1, 2, 3] = {0, 1} ∧
      essentialSet exRateDepthClosure exRateDepthSO = {0, 1} := by
  decide

/-- `IsDeltaCoreDisjoint` holds at depths `Δ = 0, 1, 2` in the two-step shortcut example. -/
theorem exRateDepth_isDeltaCoreDisjoint :
    IsDeltaCoreDisjoint exRateDepthFSC 0 exRateDepthSO exRateDepthSO ∧
      IsDeltaCoreDisjoint exRateDepthFSC 1 exRateDepthSO exRateDepthSO ∧
      IsDeltaCoreDisjoint exRateDepthFSC 2 exRateDepthSO exRateDepthSO := by
  refine ⟨isDeltaCoreDisjoint_zero exRateDepthFSC exRateDepthSO exRateDepthSO, ?_, ?_⟩
  · rw [isDeltaCoreDisjoint_iff]
    suffices ∀ a₁ ∈ deltaAtomCore exRateDepthFSC 1 exRateDepthSO,
        ∀ a₂ ∈ deltaAtomCore exRateDepthFSC 1 exRateDepthSO, a₁ ≠ a₂ →
          ∀ s ∈ exRateDepthSO,
            ¬(exRateDepthSO ⊆ stepClosure exRateDepthFSC 1 (insert s (exRateDepthSO.erase a₁)) ∧
              exRateDepthSO ⊆ stepClosure exRateDepthFSC 1 (insert s (exRateDepthSO.erase a₂))) by
      intro a₁ ha₁ a₂ ha₂ hne
      rw [Finset.disjoint_left]
      intro s hs₁ hs₂
      rw [mem_deltaZeroDistortionSet_iff, deltaClosureDistortion_eq_zero_iff] at hs₁ hs₂
      exact this a₁ ha₁ a₂ ha₂ hne s hs₁.1 ⟨hs₁.2, hs₂.2⟩
    decide
  · rw [isDeltaCoreDisjoint_iff]
    suffices ∀ a₁ ∈ deltaAtomCore exRateDepthFSC 2 exRateDepthSO,
        ∀ a₂ ∈ deltaAtomCore exRateDepthFSC 2 exRateDepthSO, a₁ ≠ a₂ →
          ∀ s ∈ exRateDepthSO,
            ¬(exRateDepthSO ⊆ stepClosure exRateDepthFSC 2 (insert s (exRateDepthSO.erase a₁)) ∧
              exRateDepthSO ⊆ stepClosure exRateDepthFSC 2 (insert s (exRateDepthSO.erase a₂))) by
      intro a₁ ha₁ a₂ ha₂ hne
      rw [Finset.disjoint_left]
      intro s hs₁ hs₂
      rw [mem_deltaZeroDistortionSet_iff, deltaClosureDistortion_eq_zero_iff] at hs₁ hs₂
      exact this a₁ ha₁ a₂ ha₂ hne s hs₁.1 ⟨hs₁.2, hs₂.2⟩
    decide

/-- At depth `Δ = 0`, the uniform zero-distortion rate in the two-step shortcut example is `2`
bits. -/
theorem exRateDepth_rate_zero :
    let hSO : exRateDepthSO.Nonempty := ⟨0, by decide⟩
    rateDepthDistortion exRateDepthFSC exRateDepthSO exRateDepthSO
      (uniformOnFinset exRateDepthSO hSO) 0 0 = 2 := by
  intro hSO
  have hA0 : deltaAtomCore exRateDepthFSC 0 exRateDepthSO = exRateDepthSO :=
    exRateDepth_deltaAtomCore.1
  have hA0_ne : (deltaAtomCore exRateDepthFSC 0 exRateDepthSO).Nonempty := hA0 ▸ hSO
  have hA0_sub : deltaAtomCore exRateDepthFSC 0 exRateDepthSO ⊆ exRateDepthSO :=
    deltaAtomCore_subset exRateDepthFSC 0 exRateDepthSO
  rw [rateDepthDistortion_zero_uniform hA0_ne hA0_sub exRateDepth_isDeltaCoreDisjoint.1, hA0]
  have hcard : exRateDepthSO.card = 4 := by decide
  have hlog4 : Real.logb 2 4 = 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.logb, Real.log_pow, Nat.cast_ofNat,
      mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne']
  rw [hcard, Nat.cast_ofNat, div_self (by norm_num), one_mul, hlog4]

/-- At depth `Δ = 1`, neither `d` nor `e` is 1-step derivable from the remaining stored facts, so
the uniform zero-distortion rate remains `2` bits. -/
theorem exRateDepth_rate_one :
    let hSO : exRateDepthSO.Nonempty := ⟨0, by decide⟩
    rateDepthDistortion exRateDepthFSC exRateDepthSO exRateDepthSO
      (uniformOnFinset exRateDepthSO hSO) 1 0 = 2 := by
  intro hSO
  have hA1 : deltaAtomCore exRateDepthFSC 1 exRateDepthSO = exRateDepthSO :=
    exRateDepth_deltaAtomCore.2.1
  have hA1_ne : (deltaAtomCore exRateDepthFSC 1 exRateDepthSO).Nonempty := hA1 ▸ hSO
  have hA1_sub : deltaAtomCore exRateDepthFSC 1 exRateDepthSO ⊆ exRateDepthSO :=
    deltaAtomCore_subset exRateDepthFSC 1 exRateDepthSO
  rw [rateDepthDistortion_zero_uniform hA1_ne hA1_sub exRateDepth_isDeltaCoreDisjoint.2.1, hA1]
  have hcard : exRateDepthSO.card = 4 := by decide
  have hlog4 : Real.logb 2 4 = 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.logb, Real.log_pow, Nat.cast_ofNat,
      mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne']
  rw [hcard, Nat.cast_ofNat, div_self (by norm_num), one_mul, hlog4]

/-- At depth `Δ = 2`, both `d` and `e` become 2-step derivable from `{a, b}`, reducing the uniform
zero-distortion rate from `2` bits to `1 / 2` bit. -/
theorem exRateDepth_rate_two :
    let hSO : exRateDepthSO.Nonempty := ⟨0, by decide⟩
    rateDepthDistortion exRateDepthFSC exRateDepthSO exRateDepthSO
      (uniformOnFinset exRateDepthSO hSO) 2 0 = 1 / 2 := by
  intro hSO
  have hA2 : deltaAtomCore exRateDepthFSC 2 exRateDepthSO = {0, 1} :=
    exRateDepth_deltaAtomCore.2.2.1
  have hA2_ne : (deltaAtomCore exRateDepthFSC 2 exRateDepthSO).Nonempty :=
    hA2 ▸ ⟨0, by decide⟩
  have hA2_sub : deltaAtomCore exRateDepthFSC 2 exRateDepthSO ⊆ exRateDepthSO :=
    deltaAtomCore_subset exRateDepthFSC 2 exRateDepthSO
  rw [rateDepthDistortion_zero_uniform hA2_ne hA2_sub exRateDepth_isDeltaCoreDisjoint.2.2, hA2]
  have hcardA : ({0, 1} : Finset ExSixStmt).card = 2 := by decide
  have hcardS : exRateDepthSO.card = 4 := by decide
  have hlog2 : Real.logb 2 2 = 1 := by
    rw [Real.logb, div_self (Real.log_pos (by norm_num)).ne']
  rw [hcardA, hcardS, Nat.cast_ofNat, Nat.cast_ofNat, hlog2]
  norm_num

end ConcreteExamples

end Papers.arxiv_2604_15698

end
