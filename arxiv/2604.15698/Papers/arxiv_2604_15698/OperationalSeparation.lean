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

public import Papers.arxiv_2604_15698.DeductiveBlockCodeDefs

import PaperLib.InformationTheory.ChannelCapacity.Converse

/-!
# Deductive Source–Channel Separation and Zero-Distortion Thresholds

Formalization of Remark 7.1, Theorem 7.1, and Eqs. (7.3)–(7.6) of
Jianfeng Xu, *Rate-Distortion Theory for Deductive Sources under Closure Fidelity*
(`arXiv:2604.15698v4`):

- **Degenerate core cases**: `semanticRateDistortion_zero_of_atomCore_eq_empty`.
- **Finite-blocklength and coordinate separation converses**: `blockInducedChannel`,
  `channelMutualInfo_blockInducedChannel_le`, `rateDistortion_le_mul_infoCapacity_of_blockCode`,
  `semanticRateDistortion_le_mul_infoCapacity_of_blockCode`,
  `rateDepthDistortion_le_mul_infoCapacity_of_blockCode`,
  `rateDistortion_le_div_mul_infoCapacity_of_coordinateChannels`,
  `semanticRateDistortion_le_div_mul_infoCapacity_of_coordinateChannels`,
  `rateDepthDistortion_le_div_mul_infoCapacity_of_coordinateChannels`.
- **Operational source–channel separation (Theorem 7.1 parts (i)–(iii))**:
  `semantic_sourceChannel_direct`, `semantic_sourceChannel_converse`,
  `delta_sourceChannel_direct`, `delta_sourceChannel_converse`.
- **Zero-distortion and confusable-hypergraph thresholds (Eqs. (7.3)–(7.6))**:
  `isDistortionAchievable_zero_of_mul_entropy_lt`,
  `mul_entropy_le_of_isDistortionAchievable_zero`,
  `isDistortionAchievable_delta_zero_of_mul_entropy_lt`,
  `mul_entropy_le_of_isDistortionAchievable_delta_zero`,
  `isDistortionAchievable_zero_of_mul_hypergraphEntropy_lt`,
  `mul_hypergraphEntropy_le_of_isDistortionAchievable_zero`,
  `sep_zero_closure_lt_iff`, `sep_zero_closure_le_iff`, `sep_zero_depth_lt_iff`,
  `sep_zero_depth_le_iff`, `sep_zero_hypergraph_lt_iff`, `sep_zero_hypergraph_le_iff`.

## Main declarations

- `Papers.arxiv_2604_15698.semanticRateDistortion_zero_of_atomCore_eq_empty`,
  `Papers.arxiv_2604_15698.blockInducedChannel`,
  `Papers.arxiv_2604_15698.semantic_sourceChannel_direct`,
  `Papers.arxiv_2604_15698.semantic_sourceChannel_converse`,
  `Papers.arxiv_2604_15698.delta_sourceChannel_direct`,
  `Papers.arxiv_2604_15698.delta_sourceChannel_converse`,
  `Papers.arxiv_2604_15698.isDistortionAchievable_zero_of_mul_entropy_lt`,
  `Papers.arxiv_2604_15698.mul_entropy_le_of_isDistortionAchievable_zero`,
  `Papers.arxiv_2604_15698.isDistortionAchievable_zero_of_mul_hypergraphEntropy_lt`.

## Source correspondence

- Remark 7.1 (`main.tex:1705-1718`), Theorem 7.1 (Eqs. (7.3)–(7.6), `main.tex:1775-1855`),
  and Appendix A.6 (`main.tex:2929-2974`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Finset InformationTheory MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2604_15698

/-! ### Degenerate core cases -/

section DegenerateCoreCases

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- When `atomCore Cn S_O order = ∅` and `(S_hat ∩ Cn S_O).Nonempty`, a constant reconstruction in
`S_hat ∩ Cn S_O` achieves zero closure distortion and zero rate: `semanticRateDistortion Cn S_O
S_hat P_O 0 = 0`. -/
theorem semanticRateDistortion_zero_of_atomCore_eq_empty {Cn : ClosureOperator (Finset S)}
    {S_O S_hat : Finset S} {order : List S} {P_O : PMF S}
    (hsupp : P_O.support ⊆ (S_O : Set S)) (hempty : atomCore Cn S_O order = ∅)
    (hinter : (S_hat ∩ Cn S_O).Nonempty) : semanticRateDistortion Cn S_O S_hat P_O 0 = 0 :=
  semanticRateDistortion_zero_of_sourceMass_eq_zero (order := order) hsupp
    (by rw [hempty, sourceMass_def, sum_empty]) hinter

end DegenerateCoreCases

/-! ### Deductive source–channel separation -/

section SourceChannelSeparation

variable {X Y S : Type*}

/-- End-to-end single-letter test channel `S → PMF S` induced by a block code `C` across `dmcExtend
n W`. -/
def blockInducedChannel {n : ℕ} (W : DiscreteChannel X Y) (C : DeductiveBlockCode X Y S n) :
    DiscreteChannel S S :=
  fun s ↦ (dmcExtend n W (C.encoder s)).map C.decoder

theorem blockInducedChannel_def {n : ℕ} (W : DiscreteChannel X Y)
    (C : DeductiveBlockCode X Y S n) :
    blockInducedChannel W C = fun s ↦ (dmcExtend n W (C.encoder s)).map C.decoder := by
  cases C; unfold blockInducedChannel; rfl

@[simp, grind =]
theorem blockInducedChannel_apply {n : ℕ} (W : DiscreteChannel X Y)
    (C : DeductiveBlockCode X Y S n) (s : S) :
    blockInducedChannel W C s = (dmcExtend n W (C.encoder s)).map C.decoder := by
  cases C; unfold blockInducedChannel; rfl

/-- **Finite-blocklength data-processing converse**: the mutual information between the source
`P_O` and the decoder output of any length-`n` block code `C` over `dmcExtend n W` is at most `n *
infoCapacity W`. -/
theorem channelMutualInfo_blockInducedChannel_le [Fintype X] [Fintype Y] [Fintype S] {n : ℕ}
    (P_O : PMF S) (W : DiscreteChannel X Y) (C : DeductiveBlockCode X Y S n) :
    channelMutualInfo P_O (blockInducedChannel W C) ≤ (n : ℝ) * infoCapacity W := by
  rw [blockInducedChannel_def]
  calc channelMutualInfo P_O (fun s ↦ (dmcExtend n W (C.encoder s)).map C.decoder)
      ≤ channelMutualInfo P_O (dmcExtend n W ∘ C.encoder) :=
        channelMutualInfo_map_le P_O (dmcExtend n W ∘ C.encoder) C.decoder
    _ = channelMutualInfo (P_O.map C.encoder) (dmcExtend n W) :=
        channelMutualInfo_comp_left P_O (dmcExtend n W) C.encoder
    _ ≤ (n : ℝ) * infoCapacity W :=
        channelMutualInfo_dmcExtend_le_mul_infoCapacity n W (P_O.map C.encoder)

/-- Single-source-symbol block-code separation converse for an arbitrary distortion measure `d`. -/
theorem rateDistortion_le_mul_infoCapacity_of_blockCode [Fintype X] [Fintype Y] [Fintype S]
    {n : ℕ} {S_hat : Finset S} {d : S → S → ℝ} {P_O : PMF S} {D : ℝ}
    (W : DiscreteChannel X Y) (C : DeductiveBlockCode X Y S n) (hdec : ∀ y, C.decoder y ∈ S_hat)
    (hdist : expectedDistortion d P_O (blockInducedChannel W C) ≤ D) :
    rateDistortion S_hat d P_O D ≤ (n : ℝ) * infoCapacity W := by
  have hfeas : blockInducedChannel W C ∈ feasibleTestChannels S_hat d P_O D := by
    rw [mem_feasibleTestChannels_iff]
    refine ⟨fun s _ s_hat hsh ↦ ?_, hdist⟩
    rw [blockInducedChannel_apply] at hsh
    rcases (PMF.mem_support_map_iff _ _ s_hat).mp hsh with ⟨y, _, rfl⟩
    exact hdec y
  exact (rateDistortion_le_of_mem hfeas).trans (channelMutualInfo_blockInducedChannel_le P_O W C)

/-- Finite-blocklength separation converse for `semanticRateDistortion` under closure distortion. -/
theorem semanticRateDistortion_le_mul_infoCapacity_of_blockCode [Fintype X] [Fintype Y]
    [Fintype S] [DecidableEq S] {n : ℕ} {Cn : ClosureOperator (Finset S)}
    {S_O S_hat : Finset S} {P_O : PMF S} {D : ℝ}
    (W : DiscreteChannel X Y) (C : DeductiveBlockCode X Y S n) (hdec : ∀ y, C.decoder y ∈ S_hat)
    (hdist : expectedDistortion (closureDistortion Cn S_O) P_O (blockInducedChannel W C) ≤ D) :
    semanticRateDistortion Cn S_O S_hat P_O D ≤ (n : ℝ) * infoCapacity W := by
  rw [semanticRateDistortion_def]
  exact rateDistortion_le_mul_infoCapacity_of_blockCode W C hdec hdist

/-- Finite-blocklength separation converse for `rateDepthDistortion` under `Δ`-step closure
distortion. -/
theorem rateDepthDistortion_le_mul_infoCapacity_of_blockCode [Fintype X] [Fintype Y]
    [Fintype S] [DecidableEq S] {n : ℕ} {F : FiniteStepClosure S}
    {S_O S_hat : Finset S} {P_O : PMF S} {Δ : ℕ} (D : ℝ)
    (W : DiscreteChannel X Y) (C : DeductiveBlockCode X Y S n)
    (hdec : ∀ y, C.decoder y ∈ S_hat)
    (hdist : expectedDistortion (deltaClosureDistortion F Δ S_O) P_O
      (blockInducedChannel W C) ≤ D) :
    rateDepthDistortion F S_O S_hat P_O Δ D ≤ (n : ℝ) * infoCapacity W := by
  rw [rateDepthDistortion_def]
  exact rateDistortion_le_mul_infoCapacity_of_blockCode W C hdec hdist

/-- Multi-letter `(m, n)` source–channel separation converse from feasible coordinate test channels:
if `m > 0` source coordinates satisfy `∑ i, I(P_O; W_coord i) ≤ n * infoCapacity W`, then
`rateDistortion S_hat d P_O D ≤ (n / m) * infoCapacity W`. -/
theorem rateDistortion_le_div_mul_infoCapacity_of_coordinateChannels [Fintype X] [Fintype Y]
    [Fintype S] {m n : ℕ} (hm : 0 < m) {S_hat : Finset S} {d : S → S → ℝ} {P_O : PMF S} {D : ℝ}
    (W : DiscreteChannel X Y) (W_coord : Fin m → DiscreteChannel S S)
    (hfeas : ∀ i : Fin m, W_coord i ∈ feasibleTestChannels S_hat d P_O D)
    (hcap : ∑ i : Fin m, channelMutualInfo P_O (W_coord i) ≤ (n : ℝ) * infoCapacity W) :
    rateDistortion S_hat d P_O D ≤ ((n : ℝ) / (m : ℝ)) * infoCapacity W := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm; rw [div_mul_eq_mul_div, le_div_iff₀' hm_pos]
  calc (m : ℝ) * rateDistortion S_hat d P_O D
      = ∑ _i : Fin m, rateDistortion S_hat d P_O D := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ∑ i : Fin m, channelMutualInfo P_O (W_coord i) :=
        Finset.sum_le_sum fun i _ ↦ rateDistortion_le_of_mem (hfeas i)
    _ ≤ (n : ℝ) * infoCapacity W := hcap

/-- Multi-letter `(m, n)` coordinate separation converse for `semanticRateDistortion`. -/
theorem semanticRateDistortion_le_div_mul_infoCapacity_of_coordinateChannels [Fintype X]
    [Fintype Y] [Fintype S] [DecidableEq S] {m n : ℕ} (hm : 0 < m)
    {Cn : ClosureOperator (Finset S)} {S_O S_hat : Finset S} {P_O : PMF S} {D : ℝ}
    (W : DiscreteChannel X Y) (W_coord : Fin m → DiscreteChannel S S)
    (hfeas : ∀ i : Fin m, W_coord i ∈ feasibleTestChannels S_hat (closureDistortion Cn S_O) P_O D)
    (hcap : ∑ i : Fin m, channelMutualInfo P_O (W_coord i) ≤ (n : ℝ) * infoCapacity W) :
    semanticRateDistortion Cn S_O S_hat P_O D ≤ ((n : ℝ) / (m : ℝ)) * infoCapacity W := by
  rw [semanticRateDistortion_def]
  exact rateDistortion_le_div_mul_infoCapacity_of_coordinateChannels hm W W_coord hfeas hcap

/-- Multi-letter `(m, n)` coordinate separation converse for `rateDepthDistortion`. -/
theorem rateDepthDistortion_le_div_mul_infoCapacity_of_coordinateChannels [Fintype X]
    [Fintype Y] [Fintype S] [DecidableEq S] {m n : ℕ} (hm : 0 < m)
    {F : FiniteStepClosure S} {S_O S_hat : Finset S} {P_O : PMF S} {Δ : ℕ} {D : ℝ}
    (W : DiscreteChannel X Y) (W_coord : Fin m → DiscreteChannel S S)
    (hfeas : ∀ i : Fin m,
      W_coord i ∈ feasibleTestChannels S_hat (deltaClosureDistortion F Δ S_O) P_O D)
    (hcap : ∑ i : Fin m, channelMutualInfo P_O (W_coord i) ≤ (n : ℝ) * infoCapacity W) :
    rateDepthDistortion F S_O S_hat P_O Δ D ≤ ((n : ℝ) / (m : ℝ)) * infoCapacity W := by
  rw [rateDepthDistortion_def]
  exact rateDistortion_le_div_mul_infoCapacity_of_coordinateChannels hm W W_coord hfeas hcap

section FeasibilityAndOperationalSeparation

variable [Fintype S] [DecidableEq S]

/-- Nonemptiness of the zero-distortion feasible test-channel set under `HasSourceCoreCoverage`. -/
theorem feasibleTestChannels_closureDistortion_zero_nonempty_of_hasSourceCoreCoverage
    {Cn : ClosureOperator (Finset S)} {S_O S_hat : Finset S} {order : List S} {P_O : PMF S}
    (hsupp : P_O.support ⊆ (S_O : Set S))
    (hcov : HasSourceCoreCoverage Cn S_O S_hat order P_O) :
    (feasibleTestChannels S_hat (closureDistortion Cn S_O) P_O 0).Nonempty := by
  rw [hasSourceCoreCoverage_iff] at hcov
  rcases eq_or_lt_of_le (sourceMass_nonneg P_O (atomCore Cn S_O order)) with h0 | hPA
  · have hinter : (S_hat ∩ Cn S_O).Nonempty := by
      rcases hcov with ⟨_, h⟩ | ⟨hpos, _⟩
      · exact h
      · exact False.elim (hpos.ne h0)
    obtain ⟨s_star, hs_star⟩ := hinter
    have hs_hat : s_star ∈ S_hat := (Finset.mem_inter.mp hs_star).1
    have hs_Cn : s_star ∈ Cn S_O := (Finset.mem_inter.mp hs_star).2
    refine ⟨fun _ ↦ PMF.pure s_star, mem_feasibleTestChannels_iff.mpr
      ⟨fun _ _ ↦ by simp [hs_hat], ?_⟩⟩
    have h0' :
        expectedDistortion (closureDistortion Cn S_O) P_O (fun _ ↦ PMF.pure s_star) = 0 := by
      rw [expectedDistortion_eq_zero_iff (closureDistortion_nonneg Cn S_O)]
      intro s hs y hy
      have hy_eq : y = s_star := by simpa using hy
      subst hy_eq
      have hs_SO : s ∈ S_O := hsupp ((P_O.mem_support_iff s).mpr hs)
      have hs_notA : s ∉ atomCore Cn S_O order := fun ha ↦
        hs ((sourceMass_eq_zero_iff P_O _).mp h0.symm s ha)
      exact closureDistortion_eq_zero_of_mem_redundantPart
        (Finset.mem_sdiff.mpr ⟨hs_SO, hs_notA⟩) hs_Cn
    linarith
  · have hc : HasCoreCoverage Cn S_O S_hat order := by
      rcases hcov with ⟨h0, _⟩ | ⟨_, h⟩
      · exact False.elim (hPA.ne' h0)
      · exact h
    obtain ⟨W_A, hW_A⟩ := coreZeroDistortionChannels_nonempty P_O hc
    exact ⟨_, homogenizeChannel_mem_feasibleTestChannels_zero_of_mem_coreZeroDistortionChannels
      hsupp hPA hW_A⟩

/-- Nonemptiness of the zero-distortion feasible test-channel set when `atomCore` is nonempty and
contained in `S_hat`. -/
theorem feasibleTestChannels_closureDistortion_zero_nonempty_of_subset
    {Cn : ClosureOperator (Finset S)} {S_O S_hat : Finset S} {order : List S} {P_O : PMF S}
    (hsupp : P_O.support ⊆ (S_O : Set S)) (hA_ne : (atomCore Cn S_O order).Nonempty)
    (hA_sub : atomCore Cn S_O order ⊆ S_hat) :
    (feasibleTestChannels S_hat (closureDistortion Cn S_O) P_O 0).Nonempty :=
  feasibleTestChannels_closureDistortion_zero_nonempty_of_hasSourceCoreCoverage hsupp
    ((hasCoreCoverage_of_subset hA_sub).hasSourceCoreCoverage hA_ne P_O)

/-- Nonemptiness of the zero-distortion feasible test-channel set for `deltaClosureDistortion` when
`S_hat` is nonempty and `deltaAtomCore F Δ S_O ⊆ S_hat`. -/
theorem feasibleTestChannels_deltaClosureDistortion_zero_nonempty
    {F : FiniteStepClosure S} {S_O S_hat : Finset S} {P_O : PMF S} {Δ : ℕ}
    (hsupp : P_O.support ⊆ (S_O : Set S)) (hhat_ne : S_hat.Nonempty)
    (hA_sub : deltaAtomCore F Δ S_O ⊆ S_hat) :
    (feasibleTestChannels S_hat (deltaClosureDistortion F Δ S_O) P_O 0).Nonempty := by
  have hPΔ_nn : 0 ≤ deltaSourceMass P_O F Δ S_O := by
    rw [deltaSourceMass_def]; exact sourceMass_nonneg P_O _
  rcases eq_or_lt_of_le hPΔ_nn with h0 | hPΔ
  · obtain ⟨s_star, hs_star⟩ := hhat_ne
    refine ⟨fun _ ↦ PMF.pure s_star, mem_feasibleTestChannels_iff.mpr
      ⟨fun _ _ ↦ by simp [hs_star], ?_⟩⟩
    have h0' := expectedDistortion_deltaClosureDistortion_eq_zero_of_deltaSourceMass_eq_zero
      hsupp h0.symm (fun _ ↦ PMF.pure s_star)
    linarith
  · exact ⟨_, homogenizeChannel_pure_mem_feasibleTestChannels_delta_zero hsupp hPΔ hA_sub⟩

variable [Fintype X] [Nonempty X] [Fintype Y]

/-- **Theorem 7.1(i)**: operational source–channel separation
direct coding theorem for `closureDistortion`. Whenever
`semanticRateDistortionEReal Cn S_O S_hat P_O D < κ * infoCapacity W`, distortion level `D` is
operationally achievable by `(m, n)` joint source–channel block codes. -/
theorem semantic_sourceChannel_direct {Cn : ClosureOperator (Finset S)}
    {S_O S_hat : Finset S} {P_O : PMF S} (W : DiscreteChannel X Y) {κ D : ℝ}
    (hlt : semanticRateDistortionEReal Cn S_O S_hat P_O D < ((κ * infoCapacity W : ℝ) : EReal)) :
    IsDistortionAchievable W S_hat (closureDistortion Cn S_O) P_O κ D := by
  rw [semanticRateDistortionEReal_def] at hlt
  exact isDistortionAchievable_of_rateDistortionEReal_lt (closureDistortion_nonneg Cn S_O) hlt

/-- Real-valued form of **Theorem 7.1(i)** assuming nonemptiness of `feasibleTestChannels`. -/
theorem semantic_sourceChannel_direct_of_feasible {Cn : ClosureOperator (Finset S)}
    {S_O S_hat : Finset S} {P_O : PMF S} (W : DiscreteChannel X Y) {κ D : ℝ}
    (hne : (feasibleTestChannels S_hat (closureDistortion Cn S_O) P_O D).Nonempty)
    (hlt : semanticRateDistortion Cn S_O S_hat P_O D < κ * infoCapacity W) :
    IsDistortionAchievable W S_hat (closureDistortion Cn S_O) P_O κ D := by
  refine semantic_sourceChannel_direct W ?_
  rw [semanticRateDistortionEReal_def, rateDistortionEReal_eq_coe_of_nonempty hne,
    EReal.coe_lt_coe_iff]
  rw [semanticRateDistortion_def] at hlt
  exact hlt

/-- **Theorem 7.1(ii)**: operational source–channel separation
converse for `closureDistortion`. Every operationally achievable distortion level `D` satisfies
`semanticRateDistortion Cn S_O S_hat P_O D ≤ κ * infoCapacity W` and has nonempty feasible test
channels. -/
theorem semantic_sourceChannel_converse {Cn : ClosureOperator (Finset S)}
    {S_O S_hat : Finset S} {P_O : PMF S} (W : DiscreteChannel X Y) {κ D : ℝ}
    (hach : IsDistortionAchievable W S_hat (closureDistortion Cn S_O) P_O κ D) :
    (feasibleTestChannels S_hat (closureDistortion Cn S_O) P_O D).Nonempty ∧
      semanticRateDistortion Cn S_O S_hat P_O D ≤ κ * infoCapacity W := by
  rw [semanticRateDistortion_def]
  exact rateDistortion_le_mul_infoCapacity_of_isDistortionAchievable hach

/-- Extended-real operational separation converse for `semanticRateDistortionEReal`. -/
theorem semantic_sourceChannel_converse_ereal {Cn : ClosureOperator (Finset S)}
    {S_O S_hat : Finset S} {P_O : PMF S} (W : DiscreteChannel X Y) {κ D : ℝ}
    (hach : IsDistortionAchievable W S_hat (closureDistortion Cn S_O) P_O κ D) :
    semanticRateDistortionEReal Cn S_O S_hat P_O D ≤ ((κ * infoCapacity W : ℝ) : EReal) := by
  rw [semanticRateDistortionEReal_def]
  exact rateDistortionEReal_le_mul_infoCapacity_of_isDistortionAchievable hach

/-- **Theorem 7.1(iii) — direct part**: operational
source–channel separation direct coding theorem for bounded-inference distortion `d_{\Cn}^Δ`. -/
theorem delta_sourceChannel_direct {F : FiniteStepClosure S} {S_O S_hat : Finset S}
    {P_O : PMF S} (Δ : ℕ) (W : DiscreteChannel X Y) {κ D : ℝ}
    (hlt : rateDepthDistortionEReal F S_O S_hat P_O Δ D < ((κ * infoCapacity W : ℝ) : EReal)) :
    IsDistortionAchievable W S_hat (deltaClosureDistortion F Δ S_O) P_O κ D := by
  rw [rateDepthDistortionEReal_def] at hlt
  exact isDistortionAchievable_of_rateDistortionEReal_lt
    (deltaClosureDistortion_nonneg F Δ S_O) hlt

/-- Real-valued form of **Theorem 7.1(iii)** direct part assuming feasible test channels exist. -/
theorem delta_sourceChannel_direct_of_feasible {F : FiniteStepClosure S} {S_O S_hat : Finset S}
    {P_O : PMF S} (Δ : ℕ) (W : DiscreteChannel X Y) {κ D : ℝ}
    (hne : (feasibleTestChannels S_hat (deltaClosureDistortion F Δ S_O) P_O D).Nonempty)
    (hlt : rateDepthDistortion F S_O S_hat P_O Δ D < κ * infoCapacity W) :
    IsDistortionAchievable W S_hat (deltaClosureDistortion F Δ S_O) P_O κ D := by
  refine delta_sourceChannel_direct Δ W ?_
  rw [rateDepthDistortionEReal_def, rateDistortionEReal_eq_coe_of_nonempty hne,
    EReal.coe_lt_coe_iff]
  rw [rateDepthDistortion_def] at hlt
  exact hlt

/-- **Theorem 7.1(iii) — converse part**: operational
source–channel separation converse for bounded-inference distortion `d_{\Cn}^Δ`. -/
theorem delta_sourceChannel_converse {F : FiniteStepClosure S} {S_O S_hat : Finset S}
    {P_O : PMF S} (Δ : ℕ) (W : DiscreteChannel X Y) {κ D : ℝ}
    (hach : IsDistortionAchievable W S_hat (deltaClosureDistortion F Δ S_O) P_O κ D) :
    (feasibleTestChannels S_hat (deltaClosureDistortion F Δ S_O) P_O D).Nonempty ∧
      rateDepthDistortion F S_O S_hat P_O Δ D ≤ κ * infoCapacity W := by
  rw [rateDepthDistortion_def]
  exact rateDistortion_le_mul_infoCapacity_of_isDistortionAchievable hach

/-- Extended-real operational separation converse for `rateDepthDistortionEReal`. -/
theorem delta_sourceChannel_converse_ereal {F : FiniteStepClosure S} {S_O S_hat : Finset S}
    {P_O : PMF S} (Δ : ℕ) (W : DiscreteChannel X Y) {κ D : ℝ}
    (hach : IsDistortionAchievable W S_hat (deltaClosureDistortion F Δ S_O) P_O κ D) :
    rateDepthDistortionEReal F S_O S_hat P_O Δ D ≤ ((κ * infoCapacity W : ℝ) : EReal) := by
  rw [rateDepthDistortionEReal_def]
  exact rateDistortionEReal_le_mul_infoCapacity_of_isDistortionAchievable hach

/-- **Eq. (7.3)** (`main.tex:1817`): operational zero-distortion separation
sufficiency in the disjoint-core regime: `P_A H(π_A) < κ C(W)` implies zero closure distortion is
operationally achievable. -/
theorem isDistortionAchievable_zero_of_mul_entropy_lt {Cn : ClosureOperator (Finset S)}
    {S_O S_hat : Finset S} {order : List S} {P_O : PMF S}
    (hsupp : P_O.support ⊆ (S_O : Set S)) (hA_ne : (atomCore Cn S_O order).Nonempty)
    (hA_sub : atomCore Cn S_O order ⊆ S_hat) (W : DiscreteChannel X Y) {κ : ℝ}
    (hlt : sourceMass P_O (atomCore Cn S_O order) *
      pmfEntropyBase 2 (condPMF P_O (atomCore Cn S_O order)) < κ * infoCapacity W) :
    IsDistortionAchievable W S_hat (closureDistortion Cn S_O) P_O κ 0 := by
  refine semantic_sourceChannel_direct_of_feasible W
    (feasibleTestChannels_closureDistortion_zero_nonempty_of_subset hsupp hA_ne hA_sub) ?_
  exact (semanticRateDistortion_zero_le hsupp hA_ne hA_sub).trans_lt hlt

/-- **Eq. (7.4)** (`main.tex:1822`): operational zero-distortion separation
converse in the disjoint-core regime: if zero closure distortion is operationally achievable, then
`P_A H(π_A) ≤ κ C(W)`. -/
theorem mul_entropy_le_of_isDistortionAchievable_zero {Cn : ClosureOperator (Finset S)}
    {S_O S_hat : Finset S} {order : List S} {P_O : PMF S}
    (hsupp : P_O.support ⊆ (S_O : Set S)) (hA_ne : (atomCore Cn S_O order).Nonempty)
    (hA_sub : atomCore Cn S_O order ⊆ S_hat) (hdisj : IsCoreDisjoint Cn S_O S_hat order)
    (W : DiscreteChannel X Y) {κ : ℝ}
    (hach : IsDistortionAchievable W S_hat (closureDistortion Cn S_O) P_O κ 0) :
    sourceMass P_O (atomCore Cn S_O order) *
      pmfEntropyBase 2 (condPMF P_O (atomCore Cn S_O order)) ≤ κ * infoCapacity W := by
  rw [← semanticRateDistortion_zero_eq hsupp hA_ne hA_sub hdisj]
  exact (semantic_sourceChannel_converse W hach).2

/-- **Eq. (7.5)** (`main.tex:1824`): operational zero `Δ`-distortion separation
sufficiency: `P_Δ H(π_Δ) < κ C(W)` implies zero `Δ`-step closure distortion is operationally
achievable whenever `S_hat` is nonempty and `deltaAtomCore F Δ S_O ⊆ S_hat`. -/
theorem isDistortionAchievable_delta_zero_of_mul_entropy_lt {F : FiniteStepClosure S}
    {S_O S_hat : Finset S} {P_O : PMF S} {Δ : ℕ}
    (hsupp : P_O.support ⊆ (S_O : Set S)) (hhat_ne : S_hat.Nonempty)
    (hA_sub : deltaAtomCore F Δ S_O ⊆ S_hat) (W : DiscreteChannel X Y) {κ : ℝ}
    (hlt : deltaSourceMass P_O F Δ S_O *
      pmfEntropyBase 2 (deltaCondPMF P_O F Δ S_O) < κ * infoCapacity W) :
    IsDistortionAchievable W S_hat (deltaClosureDistortion F Δ S_O) P_O κ 0 := by
  refine delta_sourceChannel_direct_of_feasible Δ W
    (feasibleTestChannels_deltaClosureDistortion_zero_nonempty hsupp hhat_ne hA_sub) ?_
  exact (rateDepthDistortion_zero_le hsupp hA_sub).trans_lt hlt

/-- **Eq. (7.6)** (`main.tex:1829`): operational zero `Δ`-distortion separation
converse: under `IsDeltaCoreDisjoint`, if zero `Δ`-step closure distortion is operationally
achievable, then `P_Δ H(π_Δ) ≤ κ C(W)`. -/
theorem mul_entropy_le_of_isDistortionAchievable_delta_zero {F : FiniteStepClosure S}
    {S_O S_hat : Finset S} {P_O : PMF S} {Δ : ℕ}
    (hsupp : P_O.support ⊆ (S_O : Set S)) (hA_sub : deltaAtomCore F Δ S_O ⊆ S_hat)
    (hdisj : IsDeltaCoreDisjoint F Δ S_O S_hat) (W : DiscreteChannel X Y) {κ : ℝ}
    (hach : IsDistortionAchievable W S_hat (deltaClosureDistortion F Δ S_O) P_O κ 0) :
    deltaSourceMass P_O F Δ S_O *
      pmfEntropyBase 2 (deltaCondPMF P_O F Δ S_O) ≤ κ * infoCapacity W := by
  rw [← rateDepthDistortion_zero_eq hsupp hA_sub hdisj]
  exact (delta_sourceChannel_converse Δ W hach).2

/-- Confusable-core operational zero-distortion separation sufficiency: under
`HasSourceCoreCoverage`, `P_A H_{\Gamma_0}(π_A) <
κ C(W)` implies zero closure distortion is operationally achievable. -/
theorem isDistortionAchievable_zero_of_mul_hypergraphEntropy_lt
    {Cn : ClosureOperator (Finset S)} {S_O S_hat : Finset S} {order : List S} {P_O : PMF S}
    (hsupp : P_O.support ⊆ (S_O : Set S))
    (hcov : HasSourceCoreCoverage Cn S_O S_hat order P_O)
    (W : DiscreteChannel X Y) {κ : ℝ}
    (hlt : sourceMass P_O (atomCore Cn S_O order) *
      hypergraphEntropy Cn S_O S_hat order P_O < κ * infoCapacity W) :
    IsDistortionAchievable W S_hat (closureDistortion Cn S_O) P_O κ 0 := by
  refine semantic_sourceChannel_direct_of_feasible W
    (feasibleTestChannels_closureDistortion_zero_nonempty_of_hasSourceCoreCoverage hsupp hcov) ?_
  rwa [semanticRateDistortion_zero_eq_hypergraphEntropy hsupp hcov]

/-- Confusable-core operational zero-distortion separation converse: under
`HasSourceCoreCoverage`, if zero closure distortion is
operationally achievable, then `P_A H_{\Gamma_0}(π_A) ≤ κ C(W)`. -/
theorem mul_hypergraphEntropy_le_of_isDistortionAchievable_zero
    {Cn : ClosureOperator (Finset S)} {S_O S_hat : Finset S} {order : List S} {P_O : PMF S}
    (hsupp : P_O.support ⊆ (S_O : Set S))
    (hcov : HasSourceCoreCoverage Cn S_O S_hat order P_O)
    (W : DiscreteChannel X Y) {κ : ℝ}
    (hach : IsDistortionAchievable W S_hat (closureDistortion Cn S_O) P_O κ 0) :
    sourceMass P_O (atomCore Cn S_O order) *
      hypergraphEntropy Cn S_O S_hat order P_O ≤ κ * infoCapacity W := by
  rw [← semanticRateDistortion_zero_eq_hypergraphEntropy hsupp hcov]
  exact (semantic_sourceChannel_converse W hach).2

end FeasibilityAndOperationalSeparation

/-- Unconstrained zero-distortion separation sufficiency threshold in the disjoint-core regime:
`R_{\mathrm{sem}}(0; d_{\Cn}, P_O) < κ C(W) ↔ P_A H(π_A) < κ C(W)`. -/
theorem sep_zero_closure_lt_iff [Fintype X] [Fintype Y] [Fintype S] [DecidableEq S]
    {Cn : ClosureOperator (Finset S)} {S_O S_hat : Finset S} {order : List S} {P_O : PMF S}
    (hsupp : P_O.support ⊆ (S_O : Set S)) (hA_ne : (atomCore Cn S_O order).Nonempty)
    (hA_sub : atomCore Cn S_O order ⊆ S_hat) (hdisj : IsCoreDisjoint Cn S_O S_hat order)
    (W : DiscreteChannel X Y) (κ : ℝ) :
    semanticRateDistortion Cn S_O S_hat P_O 0 < κ * infoCapacity W ↔
      sourceMass P_O (atomCore Cn S_O order) *
        pmfEntropyBase 2 (condPMF P_O (atomCore Cn S_O order)) < κ * infoCapacity W := by
  rw [semanticRateDistortion_zero_eq hsupp hA_ne hA_sub hdisj]

/-- Unconstrained zero-distortion separation necessity threshold in the disjoint-core regime:
`R_{\mathrm{sem}}(0; d_{\Cn}, P_O) ≤ κ C(W) ↔ P_A H(π_A) ≤ κ C(W)`. -/
theorem sep_zero_closure_le_iff [Fintype X] [Fintype Y] [Fintype S] [DecidableEq S]
    {Cn : ClosureOperator (Finset S)} {S_O S_hat : Finset S} {order : List S} {P_O : PMF S}
    (hsupp : P_O.support ⊆ (S_O : Set S)) (hA_ne : (atomCore Cn S_O order).Nonempty)
    (hA_sub : atomCore Cn S_O order ⊆ S_hat) (hdisj : IsCoreDisjoint Cn S_O S_hat order)
    (W : DiscreteChannel X Y) (κ : ℝ) :
    semanticRateDistortion Cn S_O S_hat P_O 0 ≤ κ * infoCapacity W ↔
      sourceMass P_O (atomCore Cn S_O order) *
        pmfEntropyBase 2 (condPMF P_O (atomCore Cn S_O order)) ≤ κ * infoCapacity W := by
  rw [semanticRateDistortion_zero_eq hsupp hA_ne hA_sub hdisj]

/-- Depth-limited zero-distortion separation sufficiency threshold: `R_{\mathrm{sem}}(0, Δ;
d_{\Cn}^Δ, P_O) < κ C(W) ↔ P_Δ H(π_Δ) < κ C(W)`. -/
theorem sep_zero_depth_lt_iff [Fintype X] [Fintype Y] [Fintype S] [DecidableEq S]
    {F : FiniteStepClosure S} {S_O S_hat : Finset S} {P_O : PMF S} {Δ : ℕ}
    (hsupp : P_O.support ⊆ (S_O : Set S)) (hA_sub : deltaAtomCore F Δ S_O ⊆ S_hat)
    (hdisj : IsDeltaCoreDisjoint F Δ S_O S_hat) (W : DiscreteChannel X Y) (κ : ℝ) :
    rateDepthDistortion F S_O S_hat P_O Δ 0 < κ * infoCapacity W ↔ deltaSourceMass P_O F Δ S_O *
        pmfEntropyBase 2 (deltaCondPMF P_O F Δ S_O) < κ * infoCapacity W := by
  rw [rateDepthDistortion_zero_eq hsupp hA_sub hdisj]

/-- Depth-limited zero-distortion separation necessity threshold: `R_{\mathrm{sem}}(0, Δ;
d_{\Cn}^Δ, P_O) ≤ κ C(W) ↔ P_Δ H(π_Δ) ≤ κ C(W)`. -/
theorem sep_zero_depth_le_iff [Fintype X] [Fintype Y] [Fintype S] [DecidableEq S]
    {F : FiniteStepClosure S} {S_O S_hat : Finset S} {P_O : PMF S} {Δ : ℕ}
    (hsupp : P_O.support ⊆ (S_O : Set S)) (hA_sub : deltaAtomCore F Δ S_O ⊆ S_hat)
    (hdisj : IsDeltaCoreDisjoint F Δ S_O S_hat) (W : DiscreteChannel X Y) (κ : ℝ) :
    rateDepthDistortion F S_O S_hat P_O Δ 0 ≤ κ * infoCapacity W ↔ deltaSourceMass P_O F Δ S_O *
        pmfEntropyBase 2 (deltaCondPMF P_O F Δ S_O) ≤ κ * infoCapacity W := by
  rw [rateDepthDistortion_zero_eq hsupp hA_sub hdisj]

/-- Confusable-core zero-distortion separation sufficiency threshold under `HasSourceCoreCoverage`:
`R_{\mathrm{sem}}(0; d_{\Cn}, P_O) < κ C(W) ↔ P_A H_{\Gamma_0}(π_A) < κ C(W)`. -/
theorem sep_zero_hypergraph_lt_iff [Fintype X] [Fintype Y] [Fintype S] [DecidableEq S]
    {Cn : ClosureOperator (Finset S)} {S_O S_hat : Finset S} {order : List S} {P_O : PMF S}
    (hsupp : P_O.support ⊆ (S_O : Set S))
    (hcov : HasSourceCoreCoverage Cn S_O S_hat order P_O) (W : DiscreteChannel X Y) (κ : ℝ) :
    semanticRateDistortion Cn S_O S_hat P_O 0 < κ * infoCapacity W ↔
      sourceMass P_O (atomCore Cn S_O order) *
        hypergraphEntropy Cn S_O S_hat order P_O < κ * infoCapacity W := by
  rw [semanticRateDistortion_zero_eq_hypergraphEntropy hsupp hcov]

/-- Confusable-core zero-distortion separation necessity threshold under `HasSourceCoreCoverage`:
`R_{\mathrm{sem}}(0; d_{\Cn}, P_O) ≤ κ C(W) ↔ P_A H_{\Gamma_0}(π_A) ≤ κ C(W)`. -/
theorem sep_zero_hypergraph_le_iff [Fintype X] [Fintype Y] [Fintype S] [DecidableEq S]
    {Cn : ClosureOperator (Finset S)} {S_O S_hat : Finset S} {order : List S} {P_O : PMF S}
    (hsupp : P_O.support ⊆ (S_O : Set S))
    (hcov : HasSourceCoreCoverage Cn S_O S_hat order P_O) (W : DiscreteChannel X Y) (κ : ℝ) :
    semanticRateDistortion Cn S_O S_hat P_O 0 ≤ κ * infoCapacity W ↔
      sourceMass P_O (atomCore Cn S_O order) *
        hypergraphEntropy Cn S_O S_hat order P_O ≤ κ * infoCapacity W := by
  rw [semanticRateDistortion_zero_eq_hypergraphEntropy hsupp hcov]

end SourceChannelSeparation

end Papers.arxiv_2604_15698

end
