module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adeel Mahmood, "Joint Source-Channel Coding
   of Gaussian Sources over Block Erasure Channels: Nonasymptotic Bounds and Channel-Uniform
   Normal Approximations", arXiv:2609.38725 (v2), https://arxiv.org/abs/2609.38725v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_38725.Codes
public import Papers.arxiv_2609_38725.SeparateComponents

import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2609_38725.SphericalCap
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
import TauCeti.Probability.Distributions.NoncentralChiSquared.Cdf

/-!
# Symmetrized Separate Source–Channel Coding over Block Erasure Channels

Permutation-symmetrized concatenation of deterministic `(M, k)` spherical source codes and
`(n, M)` BLEC channel codes, exact ensemble-average excess-distortion identities, comparison with
the product bound, finite-interface-size optimization, and operational code existence for
`arXiv:2609.38725v2` under standard Lean axioms:

1. **Symmetrized separate source–channel coding (Proposition 7)**: permutation-averaged channel
   transition formulas (`symmetrizedChannel_diag_prob`, `symmetrizedChannel_offDiag_prob`,
   `symmetrizedChannel_prob_eq`), exact fixed-codebook excess-distortion identity
   (`symmetrizedSSCCCode_excessDistortionProb_eq`), `M = 1` zero-reproduction bound, and exact
   ensemble-average excess-distortion probability `ssccAchievabilityBound`.
2. **Product bound comparison, interface-size optimization, and operational existence**: algebraic
   product-gap identity (`sscc_product_bound_sub_ssccAchievabilityBound`), tightness over the
   product bound (`ssccAchievabilityBound_le_product_bound`), limit
   `ssccAchievabilityBound → 1 - singleBallCoverProb` as `M → ∞`, strict dominance of `M = 1` over
   the `M → ∞` limit (`singleBallCoverProb_lt_cdf_chiSquared`), attainment of the minimum
   `ssccOptAchievabilityBound` at finite `M₀ ≥ 1`, and operational existence theorems.

## Main declarations

- `Papers.arxiv_2609_38725.ssccCoveringCount`,
  `Papers.arxiv_2609_38725.channelIndexTransProb`,
  `Papers.arxiv_2609_38725.symmetrizedChannel_prob_eq`,
  `Papers.arxiv_2609_38725.ssccSymmetrizedCoverScore`,
  `Papers.arxiv_2609_38725.symmetrizedSSCCCode_excessDistortionProb_eq`,
  `Papers.arxiv_2609_38725.symmetrizedSSCCCode_zero_excessDistortionProb_eq`,
  `Papers.arxiv_2609_38725.integral_symmetrizedSSCCCode_excessDistortionProb_eq`
- `Papers.arxiv_2609_38725.sscc_product_bound_sub_ssccAchievabilityBound`,
  `Papers.arxiv_2609_38725.ssccAchievabilityBound_le_product_bound`,
  `Papers.arxiv_2609_38725.singleBallCoverProb_lt_cdf_chiSquared`,
  `Papers.arxiv_2609_38725.ssccOptAchievabilityBound`,
  `Papers.arxiv_2609_38725.exists_min_ssccAchievabilityBound`,
  `Papers.arxiv_2609_38725.exists_symmetrizedSSCCCode_of_ssccOptAchievabilityBound`,
  `Papers.arxiv_2609_38725.exists_symmetrizedSSCCCode_of_product_bound`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.38725v2`):
- Section V-C, Proposition 7,
  Section VI, and
- Appendix G, symmetrized SSCC proof.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_38725

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

/-- Discrete measurable space on `Equiv.Perm (Fin M)`. -/
local instance instMeasurableSpacePerm (M : ℕ) : MeasurableSpace (Equiv.Perm (Fin M)) := ⊤

local instance instDiscreteMeasurableSpacePerm (M : ℕ) :
    DiscreteMeasurableSpace (Equiv.Perm (Fin M)) := ⟨fun _ ↦ trivial⟩

private abbrev Euc (k : ℕ) : Type := EuclideanSpace ℝ (Fin k)

private lemma exists_le_integral_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Integrable f P) :
    ∃ ω : Ω, f ω ≤ ∫ ω', f ω' ∂P := by
  by_contra h; push Not at h; set c := ∫ ω', f ω' ∂P
  have h0 : ∫ ω, (f ω - c) ∂P = 0 := by
    rw [integral_sub hf (integrable_const c), integral_const, probReal_univ, one_smul, sub_self]
  have hae := (integral_eq_zero_iff_of_nonneg (fun ω ↦ sub_nonneg.mpr (h ω).le)
    (hf.sub (integrable_const c))).mp h0
  have : (ae P).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero P)
  obtain ⟨ω, hω⟩ := hae.exists; have : f ω - c = 0 := hω; linarith [h ω]

private lemma distortionBall_symm {k : ℕ} {d : ℝ} {s z : Euc k} :
    s ∈ distortionBall d z ↔ z ∈ distortionBall d s := by
  simp [mem_distortionBall, norm_sub_rev]

private lemma measurableSet_distortionBall_local {k : ℕ} (d : ℝ) (s : Euc k) :
    MeasurableSet (distortionBall d s) :=
  (isClosed_le ((continuous_const.sub continuous_id).norm.pow 2) continuous_const).measurableSet

private lemma sub_one_pos_of_two_le {M : ℕ} (hM : 2 ≤ M) : (0 : ℝ) < (M : ℝ) - 1 := by
  linarith [show (2 : ℝ) ≤ (M : ℝ) by exact_mod_cast hM]

/-! ### 1. Symmetrized separate source–channel coding -/

/-- Number of codewords in `Cs` covering `s` within per-symbol squared distortion `d`. -/
def ssccCoveringCount {M k : ℕ} (Cs : DeterministicSourceCode M k) (d : ℝ)
    (s : EuclideanSpace ℝ (Fin k)) : ℕ := by
  classical exact (Finset.univ.filter fun i : Fin M ↦ Cs.dec i ∈ distortionBall d s).card

private lemma ssccCoveringCount_eq_sum_indicator {M k : ℕ} (Cs : DeterministicSourceCode M k)
    (d : ℝ) (s : Euc k) : (ssccCoveringCount Cs d s : ℝ) =
      ∑ i : Fin M, (distortionBall d (Cs.dec i)).indicator (fun _ : Euc k ↦ (1 : ℝ)) s := by
  classical
  unfold ssccCoveringCount; rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  simp only [Nat.cast_one, Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with h
  · exact (Set.indicator_of_mem (distortionBall_symm.mpr h) (fun _ : Euc k ↦ (1 : ℝ))).symm
  · exact (Set.indicator_of_notMem (mt distortionBall_symm.mp h) (fun _ : Euc k ↦ (1 : ℝ))).symm

/-- Mean covering count identity across codewords on the sphere `‖Cs.dec i‖^2 = k * (σ^2 - d)`. -/
theorem integral_ssccCoveringCount_eq {M k : ℕ} (hk : 1 ≤ k) {σ d : ℝ} (hσ : 0 < σ)
    (hd : d ∈ Ioo 0 (σ ^ 2)) (Cs : DeterministicSourceCode M k)
    (hCs : ∀ i : Fin M, ‖Cs.dec i‖ ^ 2 = (k : ℝ) * (σ ^ 2 - d)) :
    (∫ s, (ssccCoveringCount Cs d s : ℝ) ∂gaussianSourceMeasure k σ) =
      (M : ℝ) * singleBallCoverProb k σ d := by
  simp_rw [ssccCoveringCount_eq_sum_indicator]
  rw [integral_finsetSum Finset.univ fun i _ ↦
      (integrable_const (1 : ℝ)).indicator (measurableSet_distortionBall_local d (Cs.dec i)),
    Finset.sum_congr rfl fun i _ ↦ by
      rw [integral_indicator_const (1 : ℝ) (measurableSet_distortionBall_local d (Cs.dec i)),
        smul_eq_mul, mul_one,
        gaussianSourceMeasure_real_distortionBall_eq_singleBallCoverProb hk hσ hd (hCs i)]]
  simp

/-- Channel index transition probability `W(v | u)` of a deterministic channel code `Cc`. -/
def channelIndexTransProb {m n M : ℕ} (Cc : DeterministicChannelCode m n M) (p : Fin n → ℝ)
    (u v : Fin M) : ℝ :=
  (blecBlockChannel m n p (Cc.encoder u)).toMeasure.real {y | Cc.decoder y = v}

lemma channelIndexTransProb_def {m n M : ℕ} (Cc : DeterministicChannelCode m n M) (p : Fin n → ℝ)
    (u v : Fin M) : channelIndexTransProb Cc p u v =
      (blecBlockChannel m n p (Cc.encoder u)).toMeasure.real {y | Cc.decoder y = v} := by
  rw [channelIndexTransProb]

private lemma sum_channelIndexTransProb_eq_one {m n M : ℕ} (Cc : DeterministicChannelCode m n M)
    (p : Fin n → ℝ) (u : Fin M) : (∑ v : Fin M, channelIndexTransProb Cc p u v) = 1 := by
  let μ := (blecBlockChannel m n p (Cc.encoder u)).toMeasure
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin M)))
      (fun v : Fin M ↦ {y : Fin n → ErasureSymbol m | Cc.decoder y = v}) := fun _ _ _ _ hne ↦
    Set.disjoint_iff.mpr fun _ hy ↦ hne (hy.1.symm.trans hy.2)
  simp_rw [channelIndexTransProb_def, measureReal_def]
  rw [← ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _,
    ← measure_biUnion_finset hdisj fun _ _ ↦ DiscreteMeasurableSpace.forall_measurableSet _,
    show (⋃ v ∈ (Finset.univ : Finset (Fin M)), {y | Cc.decoder y = v}) = Set.univ by
      ext y; simp,
    measure_univ, ENNReal.toReal_one]

/-- Diagonal permutation-symmetrization identity for any deterministic channel code `Cc`. -/
theorem symmetrizedChannel_diag_prob {m n M : ℕ} (hM : 1 ≤ M)
    (Cc : DeterministicChannelCode m n M) (p : Fin n → ℝ) (i : Fin M) :
    ((M.factorial : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin M), channelIndexTransProb Cc p (π i) (π i)) =
      blecChannelSuccessProb Cc p := by
  let S (j : Fin M) : ℝ := ∑ π : Equiv.Perm (Fin M), channelIndexTransProb Cc p (π j) (π j)
  have hS_const (j : Fin M) : S j = S i :=
    Fintype.sum_equiv (Equiv.mulRight (Equiv.swap i j)) _ _ fun π ↦ by simp [Equiv.Perm.mul_apply]
  have hM_S : (M : ℝ) * S i = (M.factorial : ℝ) * ∑ u : Fin M, channelIndexTransProb Cc p u u := by
    rw [show (M : ℝ) * S i = ∑ j : Fin M, S j by
      rw [Finset.sum_congr rfl fun j _ ↦ hS_const j, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]]
    dsimp [S]; rw [Finset.sum_comm]
    simp_rw [fun π : Equiv.Perm (Fin M) ↦ Fintype.sum_equiv π
      (fun j ↦ channelIndexTransProb Cc p (π j) (π j))
      (fun u ↦ channelIndexTransProb Cc p u u) (fun _ ↦ rfl)]
    simp [Fintype.card_perm]
  have hM_ne : (M : ℝ) ≠ 0 := by positivity
  have hfac_ne : (M.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)
  rw [blecChannelSuccessProb_def]; simp_rw [← channelIndexTransProb_def]
  change (M.factorial : ℝ)⁻¹ * S i = (1 / (M : ℝ)) * ∑ u : Fin M, channelIndexTransProb Cc p u u
  field_simp [hM_ne, hfac_ne]; linarith

/-- Off-diagonal permutation-symmetrization identity for `M ≥ 2` and `ℓ ≠ i`. -/
theorem symmetrizedChannel_offDiag_prob {m n M : ℕ} (hM : 2 ≤ M)
    (Cc : DeterministicChannelCode m n M) (p : Fin n → ℝ) {i ℓ : Fin M} (hne : ℓ ≠ i) :
    ((M.factorial : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin M), channelIndexTransProb Cc p (π i) (π ℓ)) =
      (1 - blecChannelSuccessProb Cc p) / ((M : ℝ) - 1) := by
  let g (j : Fin M) : ℝ :=
    (M.factorial : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin M), channelIndexTransProb Cc p (π i) (π j)
  have hg_const : ∀ j ∈ Finset.univ.erase i, g j = g ℓ := fun j hj ↦ by
    dsimp [g]; congr 1; refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap ℓ j)) _ _ fun π ↦ ?_
    simp [Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne hne.symm (Finset.ne_of_mem_erase hj).symm]
  have hsum_g : (∑ j : Fin M, g j) = 1 := by
    dsimp [g]; rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [fun π : Equiv.Perm (Fin M) ↦ (Fintype.sum_equiv π _
      (fun v ↦ channelIndexTransProb Cc p (π i) v) (fun _ ↦ rfl)).trans
      (sum_channelIndexTransProb_eq_one Cc p (π i))]
    simp [Fintype.card_perm, Nat.factorial_ne_zero M]
  rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ i),
    Finset.sum_congr rfl hg_const, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one,
    show g i = blecChannelSuccessProb Cc p from symmetrizedChannel_diag_prob (by omega) Cc p i]
    at hsum_g
  change g ℓ = (1 - blecChannelSuccessProb Cc p) / ((M : ℝ) - 1)
  rw [eq_div_iff (sub_one_pos_of_two_le hM).ne']; linarith

/-- Unified permutation-averaged channel transition formula for `M ≥ 2`. -/
theorem symmetrizedChannel_prob_eq {m n M : ℕ} (hM : 2 ≤ M)
    (Cc : DeterministicChannelCode m n M) (p : Fin n → ℝ) (i ℓ : Fin M) :
    ((M.factorial : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin M), channelIndexTransProb Cc p (π i) (π ℓ)) =
      (1 - blecChannelSuccessProb Cc p) / ((M : ℝ) - 1) +
        (((M : ℝ) * blecChannelSuccessProb Cc p - 1) / ((M : ℝ) - 1)) *
          (if ℓ = i then 1 else 0) := by
  by_cases h : ℓ = i
  · subst h; rw [symmetrizedChannel_diag_prob (by omega) Cc p ℓ]
    simp only [↓reduceIte, mul_one]; field_simp [(sub_one_pos_of_two_le hM).ne']; ring
  · rw [symmetrizedChannel_offDiag_prob hM Cc p h]; simp only [h, ↓reduceIte, mul_zero, add_zero]

/-- Permutation- and channel-averaged covering score of `(Cs, Cc)` at source vector `s`. -/
def ssccSymmetrizedCoverScore {m n k M : ℕ} (Cs : DeterministicSourceCode M k)
    (Cc : DeterministicChannelCode m n M) (p : Fin n → ℝ) (d : ℝ)
    (s : EuclideanSpace ℝ (Fin k)) : ℝ :=
  (M.factorial : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin M), ∑ ℓ : Fin M,
    channelIndexTransProb Cc p (π (Cs.enc s)) (π ℓ) *
      (distortionBall d (Cs.dec ℓ)).indicator (fun _ ↦ (1 : ℝ)) s

lemma ssccSymmetrizedCoverScore_def {m n k M : ℕ} (Cs : DeterministicSourceCode M k)
    (Cc : DeterministicChannelCode m n M) (p : Fin n → ℝ) (d : ℝ)
    (s : EuclideanSpace ℝ (Fin k)) : ssccSymmetrizedCoverScore Cs Cc p d s =
      (M.factorial : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin M), ∑ ℓ : Fin M,
        channelIndexTransProb Cc p (π (Cs.enc s)) (π ℓ) *
          (distortionBall d (Cs.dec ℓ)).indicator (fun _ ↦ (1 : ℝ)) s := by
  rw [ssccSymmetrizedCoverScore]

private lemma measurable_ssccSymmetrizedCoverScore {m n k M : ℕ}
    (Cs : DeterministicSourceCode M k) (Cc : DeterministicChannelCode m n M)
    (p : Fin n → ℝ) (d : ℝ) : Measurable (ssccSymmetrizedCoverScore Cs Cc p d) := by
  rw [funext (ssccSymmetrizedCoverScore_def Cs Cc p d)]
  exact measurable_const.mul (Finset.measurable_sum _ fun π _ ↦
    Finset.measurable_sum _ fun ℓ _ ↦
      ((Measurable.of_discrete (f := fun i ↦ channelIndexTransProb Cc p (π i) (π ℓ))).comp
        Cs.measurable_enc).mul
        (measurable_const.indicator (measurableSet_distortionBall_local d (Cs.dec ℓ))))

private lemma blecBlockKernel_symmetrized_cover {m n k M : ℕ}
    (Cs : DeterministicSourceCode M k) (Cc : DeterministicChannelCode m n M)
    (p : Fin n → ℝ) (d : ℝ) (s : Euc k) (π : Equiv.Perm (Fin M)) :
    blecBlockKernel m n p (Cc.encoder (π (Cs.enc s)))
        {y | ‖s - Cs.dec (π.symm (Cc.decoder y))‖ ^ 2 ≤ (k : ℝ) * d} =
      ENNReal.ofReal (∑ ℓ : Fin M, channelIndexTransProb Cc p (π (Cs.enc s)) (π ℓ) *
        (distortionBall d (Cs.dec ℓ)).indicator (fun _ ↦ (1 : ℝ)) s) := by
  classical
  rw [blecBlockKernel_def, discreteChannelToKernel_apply]
  let μ := (blecBlockChannel m n p (Cc.encoder (π (Cs.enc s)))).toMeasure
  have hdisj : Set.PairwiseDisjoint
      (↑(Finset.univ.filter (fun ℓ : Fin M ↦ Cs.dec ℓ ∈ distortionBall d s)))
      (fun ℓ : Fin M ↦ {y : Fin n → ErasureSymbol m | Cc.decoder y = π ℓ}) :=
    fun _ _ _ _ hne ↦ Set.disjoint_iff.mpr fun _ hy ↦ hne (π.injective (hy.1.symm.trans hy.2))
  change μ {y | ‖s - Cs.dec (π.symm (Cc.decoder y))‖ ^ 2 ≤ (k : ℝ) * d} = _
  rw [show {y : Fin n → ErasureSymbol m |
        ‖s - Cs.dec (π.symm (Cc.decoder y))‖ ^ 2 ≤ (k : ℝ) * d} =
      ⋃ ℓ ∈ Finset.univ.filter (fun ℓ : Fin M ↦ Cs.dec ℓ ∈ distortionBall d s),
        {y | Cc.decoder y = π ℓ} by
    ext y; simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_distortionBall]
    exact ⟨fun h ↦ ⟨π.symm (Cc.decoder y), h, (π.apply_symm_apply _).symm⟩,
      fun ⟨ℓ, hℓ, hy⟩ ↦ by rwa [hy, π.symm_apply_apply]⟩,
    measure_biUnion_finset hdisj fun _ _ ↦ DiscreteMeasurableSpace.forall_measurableSet _,
    ← ENNReal.ofReal_toReal (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top μ _),
    ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _]
  congr 1; rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  split_ifs with hℓ
  · rw [Set.indicator_of_mem (distortionBall_symm.mpr hℓ), mul_one, channelIndexTransProb_def,
      measureReal_def]
  · rw [Set.indicator_of_notMem (mt distortionBall_symm.mp hℓ), mul_zero]

private lemma detCode_excessDistortionProb_eq.{u} {m n k : ℕ} {Seed : Type u}
    [MeasurableSpace Seed] (seedLaw : Measure Seed) [IsProbabilityMeasure seedLaw]
    (encF : Seed × Euc k → (Fin n → BlockSymbol m)) (henc : Measurable encF)
    (decF : Seed × (Fin n → ErasureSymbol m) → Euc k) (hdec : Measurable decF)
    (p : Fin n → ℝ) (σ d : ℝ) :
    ({ Seed := Seed
       seedLaw := seedLaw
       encKernel := Kernel.deterministic encF henc
       decKernel := Kernel.deterministic decF hdec } : RandomizedJSCCCode.{u} m n k
    ).excessDistortionProb p σ d = 1 - (∫⁻ s, ∫⁻ ω,
      blecBlockKernel m n p (encF (ω, s)) {y | ‖s - decF (ω, y)‖ ^ 2 ≤ (k : ℝ) * d}
      ∂seedLaw ∂gaussianSourceMeasure k σ).toReal := by
  let C : RandomizedJSCCCode.{u} m n k :=
    { Seed := Seed
      seedLaw := seedLaw
      encKernel := Kernel.deterministic encF henc
      decKernel := Kernel.deterministic decF hdec }
  have hS : MeasurableSet
      {w : ((((Seed × Euc k) × (Fin n → BlockSymbol m)) ×
        (Fin n → ErasureSymbol m)) × Euc k) | ‖w.1.1.1.2 - w.2‖ ^ 2 ≤ (k : ℝ) * d} :=
    measurableSet_le (((continuous_norm.pow 2).measurable).comp
      ((measurable_snd.comp (measurable_fst.comp (measurable_fst.comp measurable_fst))).sub
        measurable_snd)) measurable_const
  have hE1 : MeasurableSet
      {u : ((Seed × Euc k) × (Fin n → BlockSymbol m)) × (Fin n → ErasureSymbol m) |
        ‖u.1.1.2 - decF (u.1.1.1, u.2)‖ ^ 2 ≤ (k : ℝ) * d} :=
    measurableSet_le (((continuous_norm.pow 2).measurable).comp
      ((measurable_snd.comp (measurable_fst.comp measurable_fst)).sub
        (hdec.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
          measurable_snd)))) measurable_const
  have hE2 : MeasurableSet
      {qy : (Seed × Euc k) × (Fin n → ErasureSymbol m) |
        ‖qy.1.2 - decF (qy.1.1, qy.2)‖ ^ 2 ≤ (k : ℝ) * d} :=
    measurableSet_le (((continuous_norm.pow 2).measurable).comp
      ((measurable_snd.comp measurable_fst).sub
        (hdec.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))))
      measurable_const
  have hmeas : Measurable fun qs : Seed × Euc k ↦
      blecBlockKernel m n p (encF qs) {y | ‖qs.2 - decF (qs.1, y)‖ ^ 2 ≤ (k : ℝ) * d} :=
    Kernel.measurable_kernel_prodMk_left (κ := (blecBlockKernel m n p).comap encF henc) hE2
  change (C.jointLaw p σ).real _ = _
  let _ : IsProbabilityMeasure (C.jointLaw p σ) :=
    instIsProbabilityMeasureRandomizedJointLaw C p σ
  rw [show {w : ((((Seed × Euc k) × (Fin n → BlockSymbol m)) ×
        (Fin n → ErasureSymbol m)) × Euc k) | (k : ℝ) * d < ‖w.1.1.1.2 - w.2‖ ^ 2} =
      {w | ‖w.1.1.1.2 - w.2‖ ^ 2 ≤ (k : ℝ) * d}ᶜ by ext w; simp [not_le],
    probReal_compl_eq_one_sub hS, measureReal_def]
  congr 2
  rw [← MeasureTheory.lintegral_lintegral_swap hmeas.aemeasurable]
  change ((((seedLaw.prod (gaussianSourceMeasure k σ)).compProd C.encKernel).compProd
    ((blecBlockKernel m n p).comap Prod.snd measurable_snd)).compProd
      (C.decKernel.comap (fun w ↦ (w.1.1.1, w.2)) (by fun_prop)))
    {w | ‖w.1.1.1.2 - w.2‖ ^ 2 ≤ (k : ℝ) * d} = _
  rw [Measure.compProd_apply hS]
  simp_rw [C, Kernel.comap_apply, Kernel.deterministic_apply]
  have hpre1 : ∀ u : ((Seed × Euc k) × (Fin n → BlockSymbol m)) × (Fin n → ErasureSymbol m),
      Measure.dirac (decF (u.1.1.1, u.2))
        (Prod.mk u ⁻¹' {w | ‖w.1.1.1.2 - w.2‖ ^ 2 ≤ (k : ℝ) * d}) =
        ({u' : ((Seed × Euc k) × (Fin n → BlockSymbol m)) × (Fin n → ErasureSymbol m) |
          ‖u'.1.1.2 - decF (u'.1.1.1, u'.2)‖ ^ 2 ≤ (k : ℝ) * d}).indicator 1 u := fun u ↦ by
    rw [Measure.dirac_apply' _ (hS.preimage measurable_prodMk_left)]
    rfl
  simp_rw [hpre1]
  rw [lintegral_indicator_one hE1, Measure.compProd_apply hE1]
  simp_rw [Kernel.comap_apply]
  have hm_ax : Measurable fun ax : (Seed × Euc k) × (Fin n → BlockSymbol m) ↦
      blecBlockKernel m n p ax.2
        (Prod.mk ax ⁻¹' {u | ‖u.1.1.2 - decF (u.1.1.1, u.2)‖ ^ 2 ≤ (k : ℝ) * d}) :=
    Kernel.measurable_kernel_prodMk_left
      (κ := (blecBlockKernel m n p).comap Prod.snd measurable_snd) hE1
  rw [Measure.lintegral_compProd hm_ax]
  simp_rw [Kernel.deterministic_apply]
  have hdirac : ∀ qs : Seed × Euc k,
      (∫⁻ x, blecBlockKernel m n p x
          (Prod.mk (qs, x) ⁻¹' {u | ‖u.1.1.2 - decF (u.1.1.1, u.2)‖ ^ 2 ≤ (k : ℝ) * d})
        ∂Measure.dirac (encF qs)) =
        blecBlockKernel m n p (encF qs)
          {y | ‖qs.2 - decF (qs.1, y)‖ ^ 2 ≤ (k : ℝ) * d} := fun qs ↦ by
    rw [lintegral_dirac' _ Measurable.of_discrete]
    rfl
  simp_rw [hdirac]
  exact MeasureTheory.lintegral_prod _ hmeas.aemeasurable

private lemma symmetrizedSSCCCode_excessDistortionProb_unroll.{u} {m n k M : ℕ}
    (Cs : DeterministicSourceCode M k) (Cc : DeterministicChannelCode m n M)
    (p : Fin n → ℝ) (σ d : ℝ) :
    (symmetrizedSSCCCode.{u} Cs Cc).excessDistortionProb p σ d =
      1 - ∫ s, ssccSymmetrizedCoverScore Cs Cc p d s ∂gaussianSourceMeasure k σ := by
  let _ : MeasurableSpace (ULift.{u} (Equiv.Perm (Fin M))) := ⊤
  let _ : DiscreteMeasurableSpace (ULift.{u} (Equiv.Perm (Fin M))) := ⟨fun _ ↦ trivial⟩
  let Pπ : Measure (ULift.{u} (Equiv.Perm (Fin M))) :=
    (PMF.uniformFintype (ULift.{u} (Equiv.Perm (Fin M)))).toMeasure
  let encF : ULift.{u} (Equiv.Perm (Fin M)) × Euc k → (Fin n → BlockSymbol m) :=
    fun q ↦ Cc.encoder (q.1.down (Cs.enc q.2))
  let decF : ULift.{u} (Equiv.Perm (Fin M)) × (Fin n → ErasureSymbol m) → Euc k :=
    fun q ↦ Cs.dec (q.1.down.symm (Cc.decoder q.2))
  have hencF : Measurable encF := Measurable.of_discrete.comp
    ((Measurable.of_discrete
      (f := fun r : ULift.{u} (Equiv.Perm (Fin M)) × Fin M ↦ r.1.down r.2)).comp
      (measurable_fst.prodMk (Cs.measurable_enc.comp measurable_snd)))
  have hdecF : Measurable decF := Measurable.of_discrete
  rw [show symmetrizedSSCCCode.{u} Cs Cc =
      { Seed := ULift.{u} (Equiv.Perm (Fin M))
        seedLaw := Pπ
        encKernel := Kernel.deterministic encF hencF
        decKernel := Kernel.deterministic decF hdecF } from rfl,
    detCode_excessDistortionProb_eq.{u} Pπ encF hencF decF hdecF p σ d]; congr 1
  change (∫⁻ s, ∫⁻ π : ULift.{u} (Equiv.Perm (Fin M)), blecBlockKernel m n p (encF (π, s))
    {y | ‖s - decF (π, y)‖ ^ 2 ≤ (k : ℝ) * d} ∂Pπ ∂gaussianSourceMeasure k σ).toReal = _
  have hfib (s : Euc k) : (∫⁻ π : ULift.{u} (Equiv.Perm (Fin M)),
      blecBlockKernel m n p (encF (π, s)) {y | ‖s - decF (π, y)‖ ^ 2 ≤ (k : ℝ) * d} ∂Pπ) =
      ENNReal.ofReal (ssccSymmetrizedCoverScore Cs Cc p d s) := by
    rw [MeasureTheory.lintegral_fintype]
    dsimp only [encF, decF]
    simp_rw [show ∀ π : ULift.{u} (Equiv.Perm (Fin M)),
        Pπ {π} = ENNReal.ofReal ((M.factorial : ℝ)⁻¹) from
      fun _ ↦ by
        rw [PMF.toMeasure_apply_singleton _ _ (DiscreteMeasurableSpace.forall_measurableSet _),
          PMF.uniformFintype_apply, Fintype.card_ulift, Fintype.card_perm, Fintype.card_fin,
          ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos M)),
          ENNReal.ofReal_natCast],
      blecBlockKernel_symmetrized_cover Cs Cc p d s,
      mul_comm _ (ENNReal.ofReal (M.factorial : ℝ)⁻¹),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _))]
    rw [← ENNReal.ofReal_sum_of_nonneg fun π _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg
          (by rw [channelIndexTransProb_def]; exact measureReal_nonneg)
          (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) s)),
      Fintype.sum_equiv Equiv.ulift
        (fun π : ULift.{u} (Equiv.Perm (Fin M)) ↦
          (M.factorial : ℝ)⁻¹ * ∑ ℓ : Fin M,
            channelIndexTransProb Cc p (π.down (Cs.enc s)) (π.down ℓ) *
              (distortionBall d (Cs.dec ℓ)).indicator (fun _ ↦ (1 : ℝ)) s)
        (fun π : Equiv.Perm (Fin M) ↦
          (M.factorial : ℝ)⁻¹ * ∑ ℓ : Fin M,
            channelIndexTransProb Cc p (π (Cs.enc s)) (π ℓ) *
              (distortionBall d (Cs.dec ℓ)).indicator (fun _ ↦ (1 : ℝ)) s)
        (fun _ ↦ rfl),
      ← Finset.mul_sum, ← ssccSymmetrizedCoverScore_def]
  simp_rw [hfib]
  rw [← integral_toReal (measurable_ssccSymmetrizedCoverScore Cs Cc p d).ennreal_ofReal.aemeasurable
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ENNReal.toReal_ofReal ?_)
  rw [ssccSymmetrizedCoverScore_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg
      (by rw [channelIndexTransProb_def]; exact measureReal_nonneg)
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) s))

private lemma symmetrized_sum_swap {m n k M : ℕ} (hM : 2 ≤ M)
    (Cs : DeterministicSourceCode M k) (Cc : DeterministicChannelCode m n M)
    (p : Fin n → ℝ) (d : ℝ) (s : Euc k) :
    ssccSymmetrizedCoverScore Cs Cc p d s =
      ((1 - blecChannelSuccessProb Cc p) / ((M : ℝ) - 1)) * (ssccCoveringCount Cs d s : ℝ) +
        (((M : ℝ) * blecChannelSuccessProb Cc p - 1) / ((M : ℝ) - 1)) *
          ({s' | Cs.dec (Cs.enc s') ∈ distortionBall d s'}.indicator (fun _ ↦ (1 : ℝ)) s) := by
  classical
  rw [ssccSymmetrizedCoverScore_def, show ((M.factorial : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin M),
        ∑ ℓ : Fin M, channelIndexTransProb Cc p (π (Cs.enc s)) (π ℓ) *
          (distortionBall d (Cs.dec ℓ)).indicator (fun _ ↦ (1 : ℝ)) s) =
      ∑ ℓ : Fin M, ((M.factorial : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin M),
          channelIndexTransProb Cc p (π (Cs.enc s)) (π ℓ)) *
        (distortionBall d (Cs.dec ℓ)).indicator (fun _ ↦ (1 : ℝ)) s by
    rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  simp_rw [symmetrizedChannel_prob_eq hM Cc p (Cs.enc s), add_mul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← ssccCoveringCount_eq_sum_indicator]; congr 1
  rw [Fintype.sum_eq_single (Cs.enc s)]
  · simp only [↓reduceIte, mul_one]; congr 1; rw [Set.indicator_apply, Set.indicator_apply]
    by_cases h : Cs.dec (Cs.enc s) ∈ distortionBall d s
    · simp only [distortionBall_symm.mpr h,
        show s ∈ {s' | Cs.dec (Cs.enc s') ∈ distortionBall d s'} from h, ↓reduceIte]
    · simp only [show s ∉ distortionBall d (Cs.dec (Cs.enc s)) from mt distortionBall_symm.mp h,
        show s ∉ {s' | Cs.dec (Cs.enc s') ∈ distortionBall d s'} from h, ↓reduceIte]
  · intro ℓ hℓ; simp [hℓ]

/-- Conditional distortion-success identity given `S^k = s` for `ssccSourceCode d ωs`. -/
theorem symmetrizedSSCCCode_conditional_success_eq {m n k M : ℕ} (hM : 2 ≤ M) [NeZero M]
    (d : ℝ) (ωs : SSCCSourceCodebook M k) (Cc : DeterministicChannelCode m n M)
    (p : Fin n → ℝ) (s : EuclideanSpace ℝ (Fin k)) :
    ssccSymmetrizedCoverScore (ssccSourceCode d ωs) Cc p d s =
      if ssccCoveringCount (ssccSourceCode d ωs) d s = 0 then 0
      else blecChannelSuccessProb Cc p + ((1 - blecChannelSuccessProb Cc p) / ((M : ℝ) - 1)) *
        ((ssccCoveringCount (ssccSourceCode d ωs) d s : ℝ) - 1) := by
  rw [symmetrized_sum_swap hM (ssccSourceCode d ωs) Cc p d s]
  by_cases hc0 : ssccCoveringCount (ssccSourceCode d ωs) d s = 0
  · rw [Set.indicator_of_notMem fun hmem ↦ by
      classical
      have : 0 < ssccCoveringCount (ssccSourceCode d ωs) d s :=
        Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩⟩
      omega]; simp [hc0]
  · have hex : ∃ ℓ : Fin M, ωs ℓ ∈ distortionBall d s := by
      classical
      obtain ⟨ℓ, hℓ⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hc0)
      exact ⟨ℓ, by simpa [ssccSourceCode_dec] using (Finset.mem_filter.mp hℓ).2⟩
    have henc_mem : s ∈ {s' | (ssccSourceCode d ωs).dec ((ssccSourceCode d ωs).enc s') ∈
        distortionBall d s'} := by
      simpa using ((ssccSourceEnc_eq_iff_of_exists d ωs s hex).mp rfl).1
    rw [Set.indicator_of_mem henc_mem]; simp only [hc0, ↓reduceIte, mul_one]
    field_simp [(sub_one_pos_of_two_le hM).ne']; ring

/-- Exact fixed-codebook excess-distortion identity for `symmetrizedSSCCCode Cs Cc`. -/
theorem symmetrizedSSCCCode_excessDistortionProb_eq.{u} {m n k M : ℕ} (hk : 1 ≤ k) (hM : 2 ≤ M)
    {σ d : ℝ} (hσ : 0 < σ) (hd : d ∈ Ioo 0 (σ ^ 2)) (Cs : DeterministicSourceCode M k)
    (hCs : ∀ i : Fin M, ‖Cs.dec i‖ ^ 2 = (k : ℝ) * (σ ^ 2 - d))
    (Cc : DeterministicChannelCode m n M) (p : Fin n → ℝ) :
    (symmetrizedSSCCCode.{u} Cs Cc).excessDistortionProb p σ d =
      (((M : ℝ) * blecChannelSuccessProb Cc p - 1) / ((M : ℝ) - 1)) *
          Cs.excessDistortionProb σ d +
        (1 - ((M : ℝ) * blecChannelSuccessProb Cc p - 1) / ((M : ℝ) - 1)) *
          (1 - singleBallCoverProb k σ d) := by
  let PS := gaussianSourceMeasure k σ
  rw [symmetrizedSSCCCode_excessDistortionProb_unroll.{u}]
  simp_rw [symmetrized_sum_swap hM Cs Cc p d]
  have hcov_meas : Measurable fun s ↦ (ssccCoveringCount Cs d s : ℝ) := by
    rw [funext (ssccCoveringCount_eq_sum_indicator Cs d)]
    exact Finset.measurable_sum _ fun i _ ↦
      measurable_const.indicator (measurableSet_distortionBall_local d (Cs.dec i))
  have hcov_int : Integrable (fun s ↦ (ssccCoveringCount Cs d s : ℝ)) PS :=
    Integrable.of_bound hcov_meas.aestronglyMeasurable (M : ℝ) (Filter.Eventually.of_forall fun _ ↦
      by classical
         rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
         exact_mod_cast (Finset.card_filter_le _ _).trans
           (by simp : (Finset.univ : Finset (Fin M)).card ≤ M))
  have hok_meas : MeasurableSet {s : Euc k | Cs.dec (Cs.enc s) ∈ distortionBall d s} :=
    measurableSet_le (((continuous_norm.pow 2).measurable).comp
      (measurable_id.sub (Measurable.of_discrete.comp Cs.measurable_enc))) measurable_const
  rw [integral_add (hcov_int.const_mul _) (((integrable_const (1 : ℝ)).indicator hok_meas
      ).const_mul _), integral_const_mul, integral_const_mul,
    integral_ssccCoveringCount_eq hk hσ hd Cs hCs, integral_indicator_const (1 : ℝ) hok_meas,
    smul_eq_mul, mul_one, show PS.real {s | Cs.dec (Cs.enc s) ∈ distortionBall d s} =
      1 - Cs.excessDistortionProb σ d by
    change PS.real _ = 1 - PS.real _
    rw [show {s : Euc k | (k : ℝ) * d < ‖s - Cs.dec (Cs.enc s)‖ ^ 2} =
      {s | Cs.dec (Cs.enc s) ∈ distortionBall d s}ᶜ by ext s; simp [not_le],
      probReal_compl_eq_one_sub hok_meas]; ring]
  field_simp [(sub_one_pos_of_two_le hM).ne']; ring

/-- Deterministic `(1, k)` constant-zero source code used at interface size `M = 1`. -/
def ssccZeroSourceCode (k : ℕ) : DeterministicSourceCode 1 k :=
  ⟨fun _ ↦ 0, measurable_const, fun _ ↦ 0⟩

@[simp] theorem ssccZeroSourceCode_enc (k : ℕ) (s : EuclideanSpace ℝ (Fin k)) :
    (ssccZeroSourceCode k).enc s = 0 := by rw [ssccZeroSourceCode]

@[simp] theorem ssccZeroSourceCode_dec (k : ℕ) (u : Fin 1) : (ssccZeroSourceCode k).dec u = 0 := by
  rw [ssccZeroSourceCode]

/-- At `M = 1`, `symmetrizedSSCCCode (ssccZeroSourceCode k) Cc` achieves exact excess-distortion
probability `ssccAchievabilityBound m n k 1 p σ d`. -/
theorem symmetrizedSSCCCode_zero_excessDistortionProb_eq.{u} {m n k : ℕ}
    {σ d : ℝ} (hσ : 0 < σ) (hd : 0 ≤ d) (Cc : DeterministicChannelCode m n 1) (p : Fin n → ℝ) :
    (symmetrizedSSCCCode.{u} (ssccZeroSourceCode k) Cc).excessDistortionProb p σ d =
      ssccAchievabilityBound m n k 1 p σ d := by
  rw [symmetrizedSSCCCode_excessDistortionProb_unroll.{u}, ssccAchievabilityBound_def]
  simp only [↓reduceIte]; congr 1
  have hpoint (s : Euc k) : ssccSymmetrizedCoverScore (ssccZeroSourceCode k) Cc p d s =
      (Metric.closedBall (0 : Euc k) (√((k : ℝ) * d))).indicator (fun _ ↦ (1 : ℝ)) s := by
    rw [ssccSymmetrizedCoverScore_def]
    have hball : s ∈ distortionBall d 0 ↔ s ∈ Metric.closedBall 0 (√((k : ℝ) * d)) := by
      rw [distortionBall_symm, mem_distortionBall, sub_zero, Metric.mem_closedBall, dist_zero_right,
        ← sq_le_sq₀ (norm_nonneg s) (Real.sqrt_nonneg _),
        Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg k) hd)]
    have hsum1 (π : Equiv.Perm (Fin 1)) :
        (∑ ℓ : Fin 1, channelIndexTransProb Cc p (π 0) (π ℓ)) = 1 := by
      rw [Fintype.sum_equiv π _ (fun v ↦ channelIndexTransProb Cc p (π 0) v) (fun _ ↦ rfl),
        sum_channelIndexTransProb_eq_one]
    by_cases hs : s ∈ distortionBall d 0
    · simp only [ssccZeroSourceCode_enc, ssccZeroSourceCode_dec, Set.indicator_of_mem hs,
        Set.indicator_of_mem (hball.mp hs), mul_one, hsum1, Finset.sum_const, Finset.card_univ,
        Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]; norm_num
    · simp only [ssccZeroSourceCode_enc, ssccZeroSourceCode_dec, Set.indicator_of_notMem hs,
        Set.indicator_of_notMem (mt hball.mpr hs), mul_zero, Finset.sum_const_zero]
  simp_rw [hpoint]
  rw [integral_indicator_const (1 : ℝ) Metric.isClosed_closedBall.measurableSet,
    smul_eq_mul, mul_one, gaussianSourceMeasure_real_closedBall_zero hσ (Real.sqrt_nonneg _),
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg k) hd), mul_div_assoc]

/-- Unified source-code realization of the symmetrized SSCC ensemble for all `M ≥ 1`. -/
def ssccEnsembleSourceCode {M k : ℕ} [NeZero M] (d : ℝ) (ωs : SSCCSourceCodebook M k) :
    DeterministicSourceCode M k where
  enc := if M = 1 then fun _ ↦ 0 else ssccSourceEnc d ωs
  measurable_enc := by
    split_ifs; exacts [measurable_const, measurable_ssccSourceEnc_right d ωs]
  dec := if M = 1 then fun _ ↦ 0 else ωs

lemma ssccEnsembleSourceCode_of_ne_one {M k : ℕ} [NeZero M] (hM : M ≠ 1) (d : ℝ)
    (ωs : SSCCSourceCodebook M k) : ssccEnsembleSourceCode d ωs = ssccSourceCode d ωs := by
  rw [ssccEnsembleSourceCode, ssccSourceCode_def]; simp [hM]

private lemma measurable_ssccEnsembleSourceCode_enc {M k : ℕ} [NeZero M] (d : ℝ) :
    Measurable fun q : SSCCSourceCodebook M k × Euc k ↦ (ssccEnsembleSourceCode d q.1).enc q.2 := by
  by_cases hM1 : M = 1
  · subst hM1
    have hfun : (fun q : SSCCSourceCodebook 1 k × Euc k ↦
        (ssccEnsembleSourceCode d q.1).enc q.2) = fun _ ↦ 0 := by
      funext _; simp [ssccEnsembleSourceCode]
    rw [hfun]
    exact measurable_const
  · rw [show (fun q : SSCCSourceCodebook M k × Euc k ↦ (ssccEnsembleSourceCode d q.1).enc q.2) =
      fun q ↦ ssccSourceEnc d q.1 q.2 by funext _; simp [ssccEnsembleSourceCode, hM1]]
    exact measurable_ssccSourceEnc d

private lemma measurable_symmetrizedSSCCCode_excessDistortionProb.{u} {m n k M : ℕ} [NeZero M]
    (p : Fin n → ℝ) (σ d : ℝ) :
    Measurable fun ω : SSCCSourceCodebook M k × SSCCChannelCodebook m n M ↦
      (symmetrizedSSCCCode.{u} (ssccEnsembleSourceCode d ω.1) (ssccChannelCode ω.2)
        ).excessDistortionProb p σ d := by
  simp_rw [symmetrizedSSCCCode_excessDistortionProb_unroll.{u}, ssccSymmetrizedCoverScore_def]
  refine measurable_const.sub (Measurable.stronglyMeasurable ?_).integral_prod_right.measurable
  refine measurable_const.mul (Finset.measurable_sum _ fun π _ ↦
    Finset.measurable_sum _ fun ℓ _ ↦ ?_)
  let Q := (SSCCSourceCodebook M k × SSCCChannelCodebook m n M) × Euc k
  have hproj : Measurable fun q : Q ↦ (q.1.1, q.2) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have henc_q : Measurable fun q : Q ↦ (ssccEnsembleSourceCode d q.1.1).enc q.2 :=
    fun _ hU ↦ hproj ((measurable_ssccEnsembleSourceCode_enc d) hU)
  have hpair : Measurable fun q : Q ↦ (q.1.2, (ssccEnsembleSourceCode d q.1.1).enc q.2) :=
    (measurable_snd.comp measurable_fst).prodMk henc_q
  have htrans_q : Measurable fun q : Q ↦ channelIndexTransProb (ssccChannelCode q.1.2) p
      (π ((ssccEnsembleSourceCode d q.1.1).enc q.2)) (π ℓ) :=
    fun _ hU ↦ hpair ((Measurable.of_discrete (f := fun ci : SSCCChannelCodebook m n M × Fin M ↦
      channelIndexTransProb (ssccChannelCode ci.1) p (π ci.2) (π ℓ))) hU)
  have hdec_q : Measurable fun q : Q ↦ (ssccEnsembleSourceCode d q.1.1).dec ℓ := by
    by_cases hM1 : M = 1
    · subst hM1; rw [show (fun q : (SSCCSourceCodebook 1 k × SSCCChannelCodebook m n 1) × Euc k ↦
        (ssccEnsembleSourceCode d q.1.1).dec ℓ) = fun _ ↦ 0 by
        funext _; simp [ssccEnsembleSourceCode]]; exact measurable_const
    · rw [show (fun q : Q ↦ (ssccEnsembleSourceCode d q.1.1).dec ℓ) = fun q ↦ q.1.1 ℓ by
        funext _; simp [ssccEnsembleSourceCode, hM1]]
      exact (measurable_pi_apply ℓ).comp (measurable_fst.comp measurable_fst)
  let B : Set Q := {q | (ssccEnsembleSourceCode d q.1.1).dec ℓ ∈ distortionBall d q.2}
  refine htrans_q.mul ?_
  rw [show (fun q : Q ↦ (distortionBall d ((ssccEnsembleSourceCode d q.1.1).dec ℓ)).indicator
        (fun _ ↦ (1 : ℝ)) q.2) = B.indicator (fun _ ↦ (1 : ℝ)) from funext fun q ↦ by
    by_cases h : q ∈ B
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (distortionBall_symm.mpr h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt distortionBall_symm.mp h)]]
  exact measurable_const.indicator (measurableSet_le
    (((continuous_norm.pow 2).measurable).comp (measurable_snd.sub hdec_q)) measurable_const)

/-- Ensemble-average excess-distortion probability of `symmetrizedSSCCCode` for all `M ≥ 1`. -/
theorem integral_symmetrizedSSCCCode_excessDistortionProb_eq.{u} {m n k M : ℕ}
    (hk : 1 ≤ k) [NeZero k] (hM : 1 ≤ M) [NeZero M] {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Icc 0 1)
    {σ d : ℝ} (hσ : 0 < σ) (hd : d ∈ Ioo 0 (σ ^ 2)) :
    (∫ ω, (symmetrizedSSCCCode.{u} (ssccEnsembleSourceCode d ω.1) (ssccChannelCode ω.2)
          ).excessDistortionProb p σ d
      ∂(ssccSourceCodebookLaw M k σ d).prod (ssccChannelCodebookLaw m n M)) =
      ssccAchievabilityBound m n k M p σ d := by
  obtain rfl | hM2 : M = 1 ∨ 2 ≤ M := by omega
  · simp_rw [show ∀ ω : SSCCSourceCodebook 1 k × SSCCChannelCodebook m n 1,
        (symmetrizedSSCCCode.{u} (ssccEnsembleSourceCode d ω.1) (ssccChannelCode ω.2)
          ).excessDistortionProb p σ d = ssccAchievabilityBound m n k 1 p σ d from fun ω ↦ by
      rw [show ssccEnsembleSourceCode d ω.1 = ssccZeroSourceCode k by
        unfold ssccEnsembleSourceCode ssccZeroSourceCode; simp]
      exact symmetrizedSSCCCode_zero_excessDistortionProb_eq.{u} hσ hd.1.le (ssccChannelCode ω.2) p]
    rw [integral_const, probReal_univ, one_smul]
  · let Ps := ssccSourceCodebookLaw M k σ d; let Pc := ssccChannelCodebookLaw m n M
    have hM1 : M ≠ 1 := by omega
    have hae_sphere : ∀ᵐ ω : SSCCSourceCodebook M k × SSCCChannelCodebook m n M ∂Ps.prod Pc,
        ∀ i : Fin M, ‖ω.1 i‖ ^ 2 = (k : ℝ) * (σ ^ 2 - d) :=
      (measurePreserving_fst (μ := Ps) (ν := Pc)).quasiMeasurePreserving.ae
        (ae_norm_sq_ssccSourceCodebookLaw hd.2.le)
    let ηc (ωc : SSCCChannelCodebook m n M) : ℝ :=
      ((M : ℝ) * blecChannelSuccessProb (ssccChannelCode ωc) p - 1) / ((M : ℝ) - 1)
    have hae_eq : (fun ω : SSCCSourceCodebook M k × SSCCChannelCodebook m n M ↦
          (symmetrizedSSCCCode.{u} (ssccEnsembleSourceCode d ω.1) (ssccChannelCode ω.2)
            ).excessDistortionProb p σ d) =ᵐ[Ps.prod Pc]
        fun ω ↦ (ssccSourceCode d ω.1).excessDistortionProb σ d * ηc ω.2 +
          (1 : ℝ) * ((1 - ηc ω.2) * (1 - singleBallCoverProb k σ d)) := by
      filter_upwards [hae_sphere] with ω hω
      rw [ssccEnsembleSourceCode_of_ne_one hM1,
        symmetrizedSSCCCode_excessDistortionProb_eq.{u} hk hM2 hσ hd (ssccSourceCode d ω.1)
          (by simpa [ssccSourceCode_dec] using hω) (ssccChannelCode ω.2) p]; ring
    rw [integral_congr_ae hae_eq,
      integral_add ((integrable_ssccSourceCode_excessDistortionProb σ d).mul_prod
        (Integrable.of_finite : Integrable ηc Pc))
        ((integrable_const (1 : ℝ) (μ := Ps)).mul_prod (Integrable.of_finite :
          Integrable (fun ωc ↦ (1 - ηc ωc) * (1 - singleBallCoverProb k σ d)) Pc)),
      integral_prod_mul (f := fun ωs ↦ (ssccSourceCode d ωs).excessDistortionProb σ d) (g := ηc),
      integral_prod_mul (f := fun _ ↦ (1 : ℝ))
        (g := fun ωc ↦ (1 - ηc ωc) * (1 - singleBallCoverProb k σ d)),
      integral_ssccSourceCode_excessDistortionProb_eq hM hk hσ hd,
      integral_const, probReal_univ, one_smul, one_mul]
    have hint_ηc : (∫ ωc, ηc ωc ∂Pc) = ssccEta m n M p := by
      dsimp [ηc]; simp_rw [div_eq_mul_inv]
      rw [integral_mul_const, integral_sub Integrable.of_finite (integrable_const 1),
        integral_const_mul, integral_ssccChannelCode_successProb_eq hM hp,
        integral_const, probReal_univ, one_smul, ssccEta_def, div_eq_mul_inv]
    rw [integral_mul_const, integral_sub (integrable_const 1) Integrable.of_finite,
      integral_const, probReal_univ, one_smul, hint_ηc, ssccAchievabilityBound_def]
    simp only [hM1, ↓reduceIte]; ring

/-! ### 2. Product bound comparison, interface-size optimization, and operational existence -/

private lemma sphericalCap_pow_bdd (M k : ℕ) (σ d : ℝ) :
    ∃ C, ∀ υ > 0, |(1 - sphericalCapProb k σ d υ) ^ M| ≤ C := ⟨1, fun υ _ ↦ by
  have hρ := sphericalCapProb_mem_Icc k σ d υ
  rw [abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hρ.2) M)]
  exact pow_le_one₀ (sub_nonneg.mpr hρ.2) (sub_le_self 1 hρ.1)⟩

/-- Range bound `ssccSourceBound M k σ d ∈ [0, 1]` for `k ≥ 1`. -/
theorem ssccSourceBound_mem_Icc (M : ℕ) {k : ℕ} (hk : 1 ≤ k) (σ d : ℝ) :
    ssccSourceBound M k σ d ∈ Icc (0 : ℝ) 1 := by
  have : NeZero k := ⟨by omega⟩
  have hh : Measurable fun υ ↦ (1 - sphericalCapProb k σ d υ) ^ M :=
    (measurable_const.sub (measurable_sphericalCapProb hk σ d)).pow_const M
  rw [ssccSourceBound_def,
    ← integral_comp_normalizedSourceEnergy hk one_pos hh (sphericalCap_pow_bdd M k σ d)]
  exact ⟨integral_nonneg fun υ ↦ pow_nonneg
      (sub_nonneg.mpr (sphericalCapProb_mem_Icc k σ d _).2) M,
    (integral_mono (integrable_comp_normalizedSourceEnergy hk one_pos hh
        (sphericalCap_pow_bdd M k σ d)) (integrable_const 1) fun _ ↦
      pow_le_one₀ (sub_nonneg.mpr (sphericalCapProb_mem_Icc k σ d _).2)
        (sub_le_self 1 (sphericalCapProb_mem_Icc k σ d _).1)).trans_eq (by simp)⟩

private lemma one_sub_one_sub_pow_le_mul {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) (M : ℕ) :
    1 - (1 - ρ) ^ M ≤ (M : ℝ) * ρ := by
  induction M with
  | zero => simp
  | succ M ih =>
    push_cast; nlinarith [hρ.1, hρ.2, pow_succ (1 - ρ) M,
      pow_le_one₀ (sub_nonneg.mpr hρ.2) (sub_le_self 1 hρ.1) (n := M)]

/-- Exact algebraic gap identity between the product bound and `ssccAchievabilityBound`. -/
theorem sscc_product_bound_sub_ssccAchievabilityBound {m n k M : ℕ} (hM : 2 ≤ M)
    (p : Fin n → ℝ) (σ d : ℝ) :
    1 - (1 - ssccSourceBound M k σ d) * ssccChannelSuccess m n M p -
        ssccAchievabilityBound m n k M p σ d =
      ((1 - ssccChannelSuccess m n M p) / ((M : ℝ) - 1)) *
        ((M : ℝ) * singleBallCoverProb k σ d - (1 - ssccSourceBound M k σ d)) := by
  rw [ssccAchievabilityBound_def]; simp only [show M ≠ 1 by omega, ↓reduceIte, ssccEta_def]
  field_simp [(sub_one_pos_of_two_le hM).ne']; ring

/-- Tightness of `ssccAchievabilityBound` over the naive product bound for `M ≥ 2`. -/
theorem ssccAchievabilityBound_le_product_bound {m n k M : ℕ} (hk : 1 ≤ k) (hM : 2 ≤ M)
    {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Icc 0 1) (σ d : ℝ) :
    ssccAchievabilityBound m n k M p σ d ≤
      1 - (1 - ssccSourceBound M k σ d) * ssccChannelSuccess m n M p := by
  have : NeZero k := ⟨by omega⟩
  have hgap := sscc_product_bound_sub_ssccAchievabilityBound (m := m) (k := k) hM p σ d
  have hH_le : ssccChannelSuccess m n M p ≤ 1 := (ssccChannelSuccess_mem_Icc (by omega) hp).2
  have hmM : Measurable fun υ ↦ (1 - sphericalCapProb k σ d υ) ^ M :=
    (measurable_const.sub (measurable_sphericalCapProb hk σ d)).pow_const M
  have hbM := sphericalCap_pow_bdd M k σ d
  have hb1 : ∃ C, ∀ υ > 0, |sphericalCapProb k σ d υ| ≤ C := ⟨1, fun υ _ ↦
    (abs_of_nonneg (sphericalCapProb_nonneg k σ d υ)).trans_le (sphericalCapProb_le_one k σ d υ)⟩
  have hunion_le : 1 - ssccSourceBound M k σ d ≤ (M : ℝ) * singleBallCoverProb k σ d := by
    have h1_sub : 1 - ssccSourceBound M k σ d = ∫ s,
        (1 - (1 - sphericalCapProb k σ d (normalizedSourceEnergy 1 s)) ^ M)
          ∂gaussianSourceMeasure k 1 := by
      rw [integral_sub (integrable_const 1)
          (integrable_comp_normalizedSourceEnergy hk one_pos hmM hbM),
        integral_const, probReal_univ, one_smul,
        integral_comp_normalizedSourceEnergy hk one_pos hmM hbM, ssccSourceBound_def]
    rw [h1_sub, singleBallCoverProb_def,
      ← integral_comp_normalizedSourceEnergy hk one_pos (measurable_sphericalCapProb hk σ d) hb1,
      ← integral_const_mul]
    exact integral_mono ((integrable_const 1).sub
        (integrable_comp_normalizedSourceEnergy hk one_pos hmM hbM))
      ((integrable_comp_normalizedSourceEnergy hk one_pos
        (measurable_sphericalCapProb hk σ d) hb1).const_mul (M : ℝ))
      fun _ ↦ one_sub_one_sub_pow_le_mul (sphericalCapProb_mem_Icc k σ d _) M
  linarith [mul_nonneg (div_nonneg (sub_nonneg.mpr hH_le) (sub_one_pos_of_two_le hM).le)
    (sub_nonneg.mpr hunion_le)]

/-- Uniform cardinality bound `M * ssccChannelSuccess m n M p ≤ 2 ^ (m * n)`. -/
theorem mul_ssccChannelSuccess_le_pow {m n : ℕ} (M : ℕ) {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Icc 0 1) :
    (M : ℝ) * ssccChannelSuccess m n M p ≤ (2 : ℝ) ^ (m * n) := by
  rcases eq_or_ne M 0 with rfl | hM0; · simp
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  rw [ssccChannelSuccess_def, Finset.mul_sum]
  refine (Finset.sum_le_sum fun j hj ↦ (?_ : _ ≤ erasureCountPMF p j * (2 : ℝ) ^ (m * n))).trans_eq
    (by rw [← Finset.sum_mul, sum_erasureCountPMF, one_mul])
  set q : ℝ := (2 : ℝ) ^ (m * j); have hq_pos : 0 < q := by positivity
  have h1q : 0 ≤ (1 - q⁻¹) ^ M := pow_nonneg
    (sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))) M
  have hq_le : q ≤ (2 : ℝ) ^ (m * n) := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    (Nat.mul_le_mul_left m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
  rw [← mul_assoc, mul_comm (M : ℝ), mul_assoc, show (M : ℝ) *
      ((1 - (1 - q⁻¹) ^ M) / ((M : ℝ) * q⁻¹)) = (1 - (1 - q⁻¹) ^ M) * q by
    field_simp [hM_pos.ne', hq_pos.ne']]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right (by linarith : 1 - (1 - q⁻¹) ^ M ≤ 1) hq_pos.le).trans
      (by simpa [one_mul] using hq_le)) (erasureCountPMF_nonneg hp j)

/-- As `M → ∞`, the affine channel weight `ssccEta m n M p` converges to `0`. -/
theorem tendsto_ssccEta_atTop {m n : ℕ} {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Icc 0 1) :
    Tendsto (fun M : ℕ ↦ ssccEta m n M p) atTop (𝓝 0) := by
  have hden : Tendsto (fun M : ℕ ↦ (M : ℝ) - 1) atTop atTop := by
    simpa [sub_eq_add_neg] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (-1 : ℝ)))
  have hlim : Tendsto (fun M : ℕ ↦ (2 : ℝ) ^ (m * n) / ((M : ℝ) - 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (by filter_upwards [eventually_ge_atTop 2] with M hM
        exact (ssccEta_mem_Icc (m := m) hM hp).1) ?_
  filter_upwards [eventually_ge_atTop 2] with M hM; rw [ssccEta_def]
  exact div_le_div_of_nonneg_right
    (by linarith [mul_ssccChannelSuccess_le_pow (m := m) M hp]) (sub_one_pos_of_two_le hM).le

/-- As `M → ∞`, `ssccAchievabilityBound` converges to `1 - singleBallCoverProb k σ d`. -/
theorem tendsto_ssccAchievabilityBound_atTop {m n k : ℕ} (hk : 1 ≤ k)
    {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Icc 0 1) (σ d : ℝ) :
    Tendsto (fun M : ℕ ↦ ssccAchievabilityBound m n k M p σ d) atTop
      (𝓝 (1 - singleBallCoverProb k σ d)) := by
  have hη := tendsto_ssccEta_atTop (m := m) hp
  have hterm1 : Tendsto (fun M : ℕ ↦ ssccEta m n M p * ssccSourceBound M k σ d) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hη
      (by filter_upwards [eventually_ge_atTop 2] with M hM
          exact mul_nonneg (ssccEta_mem_Icc (m := m) hM hp).1 (ssccSourceBound_mem_Icc M hk σ d).1)
      (by filter_upwards [eventually_ge_atTop 2] with M hM
          nlinarith [(ssccEta_mem_Icc (m := m) hM hp).1, (ssccSourceBound_mem_Icc M hk σ d).2])
  have hterm2 : Tendsto (fun M : ℕ ↦ (1 - ssccEta m n M p) * (1 - singleBallCoverProb k σ d))
      atTop (𝓝 (1 - singleBallCoverProb k σ d)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hη).mul_const
      (1 - singleBallCoverProb k σ d)
  refine (by simpa using hterm1.add hterm2 : Tendsto (fun M : ℕ ↦ ssccEta m n M p *
    ssccSourceBound M k σ d + (1 - ssccEta m n M p) * (1 - singleBallCoverProb k σ d))
    atTop (𝓝 (1 - singleBallCoverProb k σ d))).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with M hM
  rw [ssccAchievabilityBound_def]; simp only [show M ≠ 1 by omega, ↓reduceIte]

/-- Strict centered-vs-spherical ball inequality for `singleBallCoverProb`. -/
theorem singleBallCoverProb_lt_cdf_chiSquared {k : ℕ} (hk : 1 ≤ k)
    {σ d : ℝ} (hσ : 0 < σ) (hd : d ∈ Ioo 0 (σ ^ 2)) :
    singleBallCoverProb k σ d <
      cdf (TauCeti.Probability.chiSquaredMeasure k) ((k : ℝ) * (d / σ ^ 2)) := by
  rw [singleBallCoverProb_eq_cdf_noncentralChiSquared hk hσ hd]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have h1δ_pos : 0 < 1 - d / σ ^ 2 := sub_pos.mpr ((div_lt_one hσ2).mpr hd.2)
  set x : ℝ := (k : ℝ) * (d / σ ^ 2); have hx_pos : 0 < x := mul_pos hk_pos (div_pos hd.1 hσ2)
  set l : ℝ≥0 := ((k : ℝ) * (1 - d / σ ^ 2)).toNNReal
  have hl_pos : 0 < (l : ℝ) := by
    rw [Real.coe_toNNReal _ (mul_nonneg hk_pos.le h1δ_pos.le)]; exact mul_pos hk_pos h1δ_pos
  let w (n : ℕ) : ℝ := Real.exp (-(l : ℝ) / 2) * ((l : ℝ) / 2) ^ n / (n.factorial : ℝ)
  have hw_pos (n : ℕ) : 0 < w n :=
    div_pos (mul_pos (Real.exp_pos _) (pow_pos (by linarith) n))
      (Nat.cast_pos.mpr (Nat.factorial_pos n))
  have hw_sum : HasSum w 1 := by
    convert (NormedSpace.expSeries_div_hasSum_exp ((l : ℝ) / 2)).mul_left
      (Real.exp (-(l : ℝ) / 2)) using 1
    · funext n; simp [w, mul_div_assoc]
    · rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add]; ring_nf; exact Real.exp_zero.symm
  have hgam_step {s : ℝ} (hs : 0 < s) :
      TauCeti.regularizedGamma (s + 1) (x / 2) < TauCeti.regularizedGamma s (x / 2) := by
    linarith [TauCeti.regularizedGamma_add_one hs (by positivity : 0 ≤ x / 2),
      div_pos (mul_pos (Real.rpow_pos_of_pos (by positivity : 0 < x / 2) s)
        (Real.exp_pos (-(x / 2)))) (Real.Gamma_pos_of_pos (by linarith : 0 < s + 1))]
  have hcdf_n (n : ℕ) : cdf (TauCeti.Probability.chiSquaredMeasure ((k : ℝ) + 2 * (n : ℝ))) x =
      TauCeti.regularizedGamma ((k : ℝ) / 2 + (n : ℝ)) (x / 2) := by
    rw [TauCeti.Probability.cdf_chiSquaredMeasure_eq (by positivity),
      show ((k : ℝ) + 2 * (n : ℝ)) / 2 = (k : ℝ) / 2 + (n : ℝ) by ring]
  have hgam_le (n : ℕ) : TauCeti.regularizedGamma ((k : ℝ) / 2 + (n : ℝ)) (x / 2) ≤
      TauCeti.regularizedGamma ((k : ℝ) / 2) (x / 2) := by
    induction n with
    | zero => simp
    | succ n ih => push_cast; rw [← add_assoc]; exact (hgam_step (by positivity)).le.trans ih
  have hcdf0 := TauCeti.Probability.cdf_chiSquaredMeasure_eq hk_pos x
  have hdiff : HasSum
      (fun n : ℕ ↦ w n * cdf (TauCeti.Probability.chiSquaredMeasure k) x -
        w n * cdf (TauCeti.Probability.chiSquaredMeasure ((k : ℝ) + 2 * (n : ℝ))) x)
      (cdf (TauCeti.Probability.chiSquaredMeasure k) x -
        cdf (TauCeti.Probability.noncentralChiSquaredMeasure k l) x) :=
    (by simpa using hw_sum.mul_right (cdf (TauCeti.Probability.chiSquaredMeasure k) x) :
      HasSum _ (cdf (TauCeti.Probability.chiSquaredMeasure k) x)).sub
      (TauCeti.Probability.hasSum_cdf_noncentralChiSquaredMeasure hk_pos.le l x)
  have hsum_pos : 0 < cdf (TauCeti.Probability.chiSquaredMeasure k) x -
      cdf (TauCeti.Probability.noncentralChiSquaredMeasure k l) x := by
    rw [← hdiff.tsum_eq]
    refine hdiff.summable.tsum_pos
      (fun n ↦ sub_nonneg.mpr (mul_le_mul_of_nonneg_left ?_ (hw_pos n).le)) 1
      (sub_pos.mpr (mul_lt_mul_of_pos_left ?_ (hw_pos 1)))
    · rw [hcdf_n n, hcdf0]; exact hgam_le n
    · rw [hcdf_n 1, hcdf0]; push_cast; exact hgam_step (by positivity)
  linarith

/-- Strict comparison between the `M = 1` bound and the `M → ∞` asymptotic limit. -/
theorem ssccAchievabilityBound_one_lt_limit (m n : ℕ) {k : ℕ} (hk : 1 ≤ k) (p : Fin n → ℝ)
    {σ d : ℝ} (hσ : 0 < σ) (hd : d ∈ Ioo 0 (σ ^ 2)) :
    ssccAchievabilityBound m n k 1 p σ d < 1 - singleBallCoverProb k σ d := by
  rw [ssccAchievabilityBound_def]; simp only [↓reduceIte]
  linarith [singleBallCoverProb_lt_cdf_chiSquared hk hσ hd]

/-- Range bound `ssccAchievabilityBound m n k M p σ d ∈ [0, 1]`. -/
theorem ssccAchievabilityBound_mem_Icc {m n k M : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M)
    {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Icc 0 1) {σ d : ℝ} (hσ : 0 < σ) (hd : d ∈ Ioo 0 (σ ^ 2)) :
    ssccAchievabilityBound m n k M p σ d ∈ Icc (0 : ℝ) 1 := by
  obtain rfl | hM2 : M = 1 ∨ 2 ≤ M := by omega
  · rw [ssccAchievabilityBound_def]; simp only [↓reduceIte]
    have := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure (Nat.cast_nonneg k)
    exact ⟨sub_nonneg.mpr (cdf_le_one _ _), sub_le_self 1 (cdf_nonneg _ _)⟩
  · rw [ssccAchievabilityBound_def]; simp only [show M ≠ 1 by omega, ↓reduceIte]
    have hη := ssccEta_mem_Icc (m := m) hM2 hp; have hA := ssccSourceBound_mem_Icc M hk σ d
    have hb := singleBallCoverProb_mem_Ioo hk hσ hd
    exact ⟨add_nonneg (mul_nonneg hη.1 hA.1) (mul_nonneg (by linarith [hη.2]) (by linarith [hb.2])),
      by nlinarith [hη.1, hη.2, hA.2, hb.1]⟩

/-- Optimal non-asymptotic symmetrized SSCC error bound $\inf_{M \ge 1} A_{\mathrm{sep}}(M)$. -/
def ssccOptAchievabilityBound (m n k : ℕ) (p : Fin n → ℝ) (σ d : ℝ) : ℝ :=
  ⨅ M : {M : ℕ // 1 ≤ M}, ssccAchievabilityBound m n k M.1 p σ d

lemma ssccOptAchievabilityBound_def (m n k : ℕ) (p : Fin n → ℝ) (σ d : ℝ) :
    ssccOptAchievabilityBound m n k p σ d =
      ⨅ M : {M : ℕ // 1 ≤ M}, ssccAchievabilityBound m n k M.1 p σ d := by
  rw [ssccOptAchievabilityBound]

/-- Attainment of `ssccOptAchievabilityBound` at a finite interface size `M₀ ≥ 1`. -/
theorem exists_min_ssccAchievabilityBound {m n k : ℕ} (hk : 1 ≤ k)
    {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Icc 0 1) {σ d : ℝ} (hσ : 0 < σ) (hd : d ∈ Ioo 0 (σ ^ 2)) :
    ∃ M₀ : ℕ, 1 ≤ M₀ ∧
      ssccAchievabilityBound m n k M₀ p σ d = ssccOptAchievabilityBound m n k p σ d ∧
      ∀ M : ℕ, 1 ≤ M →
        ssccAchievabilityBound m n k M₀ p σ d ≤ ssccAchievabilityBound m n k M p σ d := by
  let f (M : ℕ) : ℝ := ssccAchievabilityBound m n k M p σ d
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((tendsto_ssccAchievabilityBound_atTop (m := m) hk hp σ d).eventually
      (Ioi_mem_nhds (ssccAchievabilityBound_one_lt_limit m n hk p hσ hd)))
  let N := max 1 N₀; have h1N : 1 ≤ N := le_max_left 1 N₀
  obtain ⟨M₀, hM₀_mem, hM₀_min⟩ :=
    Finset.exists_min_image (Finset.Icc 1 N) f (Finset.nonempty_Icc.mpr h1N)
  have h1M₀ : 1 ≤ M₀ := (Finset.mem_Icc.mp hM₀_mem).1
  have hmin_all (M : ℕ) (hM : 1 ≤ M) : f M₀ ≤ f M := by
    rcases le_or_gt M N with hMN | hNM
    · exact hM₀_min M (Finset.mem_Icc.mpr ⟨hM, hMN⟩)
    · exact (hM₀_min 1 (Finset.mem_Icc.mpr ⟨le_rfl, h1N⟩)).trans
        (hN₀ M ((le_max_right 1 N₀).trans hNM.le)).le
  have hbdd : BddBelow
      (range fun M : {M : ℕ // 1 ≤ M} ↦ ssccAchievabilityBound m n k M.1 p σ d) :=
    ⟨f M₀, by rintro _ ⟨M, rfl⟩; exact hmin_all M.1 M.2⟩
  refine ⟨M₀, h1M₀, ?_, hmin_all⟩; rw [ssccOptAchievabilityBound_def]
  exact le_antisymm (le_ciInf fun ⟨M, hM⟩ ↦ hmin_all M hM) (ciInf_le hbdd ⟨M₀, h1M₀⟩)

/-- Threshold characterization of `ssccOptAchievabilityBound`. -/
theorem ssccOptAchievabilityBound_le_iff {m n k : ℕ} (hk : 1 ≤ k)
    {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Icc 0 1) {σ d ε : ℝ} (hσ : 0 < σ) (hd : d ∈ Ioo 0 (σ ^ 2)) :
    ssccOptAchievabilityBound m n k p σ d ≤ ε ↔
      ∃ M : ℕ, 1 ≤ M ∧ ssccAchievabilityBound m n k M p σ d ≤ ε := by
  obtain ⟨M₀, h1M₀, hopt, hmin⟩ := exists_min_ssccAchievabilityBound (m := m) hk hp hσ hd
  rw [← hopt]; exact ⟨fun h ↦ ⟨M₀, h1M₀, h⟩, fun ⟨M, hM, hε⟩ ↦ (hmin M hM).trans hε⟩

/-- Fixed-`M` operational symmetrized SSCC achievability theorem. -/
theorem exists_symmetrizedSSCCCode_of_ssccAchievabilityBound.{u} {m n k M : ℕ}
    (hk : 1 ≤ k) (hM : 1 ≤ M) {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Icc 0 1)
    {σ d ε : ℝ} (hσ : 0 < σ) (hd : d ∈ Ioo 0 (σ ^ 2))
    (hε : ssccAchievabilityBound m n k M p σ d ≤ ε) :
    ∃ (Cs : DeterministicSourceCode M k) (Cc : DeterministicChannelCode m n M),
      (symmetrizedSSCCCode.{u} Cs Cc).IsAdmissible p σ d ε := by
  have : NeZero k := ⟨by omega⟩; have : NeZero M := ⟨by omega⟩
  obtain ⟨ω, hω⟩ := exists_le_integral_prob (P := (ssccSourceCodebookLaw M k σ d).prod
    (ssccChannelCodebookLaw m n M)) (Integrable.of_bound
      (measurable_symmetrizedSSCCCode_excessDistortionProb.{u} p σ d).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by
        change |((symmetrizedSSCCCode.{u} (ssccEnsembleSourceCode d ω.1)
          (ssccChannelCode ω.2)).jointLaw p σ).real _| ≤ 1
        rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one))
  rw [integral_symmetrizedSSCCCode_excessDistortionProb_eq.{u} hk hM hp hσ hd] at hω
  exact ⟨ssccEnsembleSourceCode d ω.1, ssccChannelCode ω.2, hω.trans hε⟩

/-- Fixed-`M` operational `ExistsJSCCCode` corollary. -/
theorem exists_jscc_code_of_ssccAchievabilityBound.{u} {m n k M : ℕ} (hk : 1 ≤ k) (hM : 1 ≤ M)
    {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Icc 0 1) {σ d ε : ℝ} (hσ : 0 < σ) (hd : d ∈ Ioo 0 (σ ^ 2))
    (hε : ssccAchievabilityBound m n k M p σ d ≤ ε) : ExistsJSCCCode.{u} m n k p σ d ε :=
  let ⟨Cs, Cc, hC⟩ :=
    exists_symmetrizedSSCCCode_of_ssccAchievabilityBound.{u} hk hM hp hσ hd hε
  ⟨symmetrizedSSCCCode.{u} Cs Cc, hC⟩

/-- Optimized-`M` operational symmetrized SSCC achievability theorem. -/
theorem exists_symmetrizedSSCCCode_of_ssccOptAchievabilityBound.{u} {m n k : ℕ} (hk : 1 ≤ k)
    {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Icc 0 1) {σ d ε : ℝ} (hσ : 0 < σ) (hd : d ∈ Ioo 0 (σ ^ 2))
    (hε : ssccOptAchievabilityBound m n k p σ d ≤ ε) :
    ∃ M : ℕ, 1 ≤ M ∧ ∃ (Cs : DeterministicSourceCode M k) (Cc : DeterministicChannelCode m n M),
      (symmetrizedSSCCCode.{u} Cs Cc).IsAdmissible p σ d ε :=
  let ⟨M, hM, hMε⟩ := (ssccOptAchievabilityBound_le_iff hk hp hσ hd).mp hε
  ⟨M, hM, exists_symmetrizedSSCCCode_of_ssccAchievabilityBound.{u} hk hM hp hσ hd hMε⟩

/-- Operational `ExistsJSCCCode` consequence of `ssccOptAchievabilityBound m n k p σ d ≤ ε`. -/
theorem exists_jscc_code_of_ssccOptAchievabilityBound.{u} {m n k : ℕ} (hk : 1 ≤ k)
    {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Icc 0 1) {σ d ε : ℝ} (hσ : 0 < σ) (hd : d ∈ Ioo 0 (σ ^ 2))
    (hε : ssccOptAchievabilityBound m n k p σ d ≤ ε) : ExistsJSCCCode.{u} m n k p σ d ε :=
  let ⟨_, _, Cs, Cc, hC⟩ :=
    exists_symmetrizedSSCCCode_of_ssccOptAchievabilityBound.{u} hk hp hσ hd hε
  ⟨symmetrizedSSCCCode.{u} Cs Cc, hC⟩

/-- Product-bound operational symmetrized SSCC achievability corollary. -/
theorem exists_symmetrizedSSCCCode_of_product_bound.{u} {m n k M : ℕ} (hk : 1 ≤ k) (hM : 2 ≤ M)
    {p : Fin n → ℝ} (hp : ∀ i, p i ∈ Icc 0 1) {σ d ε : ℝ} (hσ : 0 < σ) (hd : d ∈ Ioo 0 (σ ^ 2))
    (hε : 1 - (1 - ssccSourceBound M k σ d) * ssccChannelSuccess m n M p ≤ ε) :
    ∃ (Cs : DeterministicSourceCode M k) (Cc : DeterministicChannelCode m n M),
      (symmetrizedSSCCCode.{u} Cs Cc).IsAdmissible p σ d ε :=
  exists_symmetrizedSSCCCode_of_ssccAchievabilityBound.{u} hk (by omega) hp hσ hd
    ((ssccAchievabilityBound_le_product_bound hk hM hp σ d).trans hε)

end Papers.arxiv_2609_38725
