module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Talitha Nauta, Richard Pates, "Computing
   Scaled Relative Graphs of Discrete-time LTI Systems from Data", arXiv:2603.05239 (v2),
   https://arxiv.org/abs/2603.05239, DOI: https://doi.org/10.1109/LCSYS.2026.3700680. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_05239.StateSpaceOps

import PaperLib.Optimization.Conic.SProcedure
import Papers.arxiv_2603_05239.AvailableStorageKYP

/-!
# Exact State-Space LMI Characterization of Linear SRGs

Establishes the exact state-space LMI characterizations for the maximum and minimum gains of
`truncL2Op sys τ` (as `τ → ∞`) and `l2Op sys`, together with the resulting LMI characterizations
of their Scaled Relative Graphs and a concrete minimal two-state benchmark witness.

## Main declarations

- `iSup_maxGain_truncL2Op_eq`, `iInf_minGain_truncL2Op_eq`: finite-horizon truncated gain LMI
  formulas with `P ⪰ 0`.
- `maxGain_l2Op_eq`, `minGain_l2Op_eq`: infinite-horizon $\ell_2$ gain LMI formulas with
  symmetric `P`.
- `setLimit_linearSRG_truncL2Op_eq_lmi`, `closure_linearSRG_l2Op_eq_lmi`: complete LMI formulas
  for `lim_{τ → ∞} SRG(T^τ)` and `cl SRG(T)`.
- `exists_stateSpaceSRG_fin_two_witness`: nontrivial minimal `Fin 2` non-vacuity and sharpness
  witness.

## Source correspondence

Corresponds to Section II (`sections/results.tex:1-170`, Theorem 1 at `sections/results.tex:59-82`,
Eqs. (14) and (18) at `sections/results.tex:61-79`, and Remark 1 at `sections/results.tex:83-85`)
of Talitha Nauta and Richard Pates, *Computing Scaled Relative Graphs of Discrete-time LTI Systems
from Data*, `arXiv:2603.05239v2`.

## Formalization Notes

None.
-/

public section

open Filter Matrix Metric Set Submodule Topology
open scoped BigOperators ENNReal InnerProductSpace MatrixOrder NNReal Real

namespace Papers.arxiv_2603_05239

/-! ### Section 1: Exact State-Space Gain LMIs -/

section GainLMICharacterization

variable {n m : ℕ}

private lemma truncL2Op_maxGain_le_of_LMI (sys : StateSpaceSystem n m)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef) {γ : ℝ≥0}
    (hLMI : (-maxGainLMI sys P γ).PosSemidef) :
    (⨆ τ : ℕ, maxGain (truncL2Op sys (τ + 1))) ≤ (γ : ℝ≥0∞) := by
  have hQuad : ∀ (x : Fin n → ℝ) (u : Fin m → ℝ),
      (sys.A *ᵥ x + sys.B *ᵥ u) ⬝ᵥ (P *ᵥ (sys.A *ᵥ x + sys.B *ᵥ u)) - x ⬝ᵥ (P *ᵥ x) +
        (sys.C *ᵥ x + sys.D *ᵥ u) ⬝ᵥ (sys.C *ᵥ x + sys.D *ᵥ u) -
          (γ : ℝ) ^ 2 * (u ⬝ᵥ u) ≤ 0 := fun x u ↦ by
    rw [← quadForm_maxGainLMI_eq]
    have hle : maxGainLMI sys P γ ≤ 0 := by rw [Matrix.le_iff, zero_sub]; exact hLMI
    exact Matrix.dotProduct_mulVec_nonpos_of_le_zero hle (Sum.elim x u)
  refine iSup_le fun τ ↦ maxGain_le_iff.mpr fun u hu ↦ ?_
  have hpos : 0 < ‖(u : L2Seqℂ m)‖ := norm_pos_iff.mpr hu
  have hu_sq : ‖(u : L2Seqℂ m)‖ ^ 2 =
      ∑ k ∈ Finset.range (τ + 1), ∑ i : Fin m, ‖l2SeqToVec (u : L2Seqℂ m) k i‖ ^ 2 := by
    let u' : TruncatedL2Seqℂ m (τ + 1) := ⟨u.1, truncL2Op_domain sys (τ + 1) ▸ u.2⟩
    have h := norm_sq_truncatedL2Seq_eq (τ + 1) u'
    rw [← Submodule.norm_coe u'] at h
    exact h
  rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff γ.coe_nonneg, div_le_iff₀ hpos,
    ← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, norm_sq_truncL2Op_apply, hu_sq]
  have hdiss := sum_supply_le_of_dissipative sys 1 (-((γ : ℝ) ^ 2)) (fun x v ↦ by
    have h := hQuad x v; linarith) (l2SeqToVec (u : L2Seqℂ m)) (τ + 1)
  have hst_nn : 0 ≤ storageℂ P (stateSeqℂ sys (l2SeqToVec (u : L2Seqℂ m)) (τ + 1)) :=
    storageℂ_nonneg hP _
  simp only [one_mul, neg_mul, ← sub_eq_add_neg, Finset.sum_sub_distrib, ← Finset.mul_sum] at hdiss
  linarith

private lemma pi_norm_sq_le_sum_sq {m : ℕ} (v : Fin m → ℂ) :
    ‖v‖ ^ 2 ≤ ∑ i : Fin m, ‖v i‖ ^ 2 := by
  have hle : ‖v‖ ≤ Real.sqrt (∑ i : Fin m, ‖v i‖ ^ 2) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    have hsq : ‖v i‖ ^ 2 ≤ ∑ j : Fin m, ‖v j‖ ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖v j‖) (Finset.mem_univ i)
    exact (Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)).mpr hsq
  calc ‖v‖ ^ 2 ≤ (Real.sqrt (∑ i : Fin m, ‖v i‖ ^ 2)) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hle
    _ = ∑ i : Fin m, ‖v i‖ ^ 2 := Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)

private lemma l2Op_dissipative_of_LMI (sys : StateSpaceSystem n m)
    (hObs : Matrix.IsObservable sys.A sys.C)
    {P : Matrix (Fin n) (Fin n) ℝ} (q r : ℝ)
    (hDiss : ∀ (x : Fin n → ℝ) (u : Fin m → ℝ),
      (sys.A *ᵥ x + sys.B *ᵥ u) ⬝ᵥ (P *ᵥ (sys.A *ᵥ x + sys.B *ᵥ u)) - x ⬝ᵥ (P *ᵥ x) +
        q * ((sys.C *ᵥ x + sys.D *ᵥ u) ⬝ᵥ (sys.C *ᵥ x + sys.D *ᵥ u)) + r * (u ⬝ᵥ u) ≤ 0)
    (u : (l2Op sys).domain) :
    q * ‖l2Op sys u‖ ^ 2 + r * ‖(u : L2Seqℂ m)‖ ^ 2 ≤ 0 := by
  let uVec := l2SeqToVec (u : L2Seqℂ m)
  have hu_norm : Summable (fun k ↦ ‖uVec k‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ pi_norm_sq_le_sum_sq (uVec k))
      (summable_l2Seq_norm_sq (u : L2Seqℂ m))
  have hy_norm : Summable (fun k ↦ ‖outputSeqℂ sys uVec k‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun k ↦ pi_norm_sq_le_sum_sq (outputSeqℂ sys uVec k)) u.2
  have hdecay := tendsto_stateSeqℂ_zero_of_l2 hObs hu_norm hy_norm
  have hV_lim : Tendsto (fun K ↦ storageℂ P (stateSeqℂ sys uVec K)) atTop (𝓝 0) := by
    have h := (continuous_storageℂ P).tendsto 0 |>.comp hdecay
    simpa only [Function.comp_def, storageℂ_zero] using h
  have hu_sum := summable_l2Seq_norm_sq (u : L2Seqℂ m)
  have hy_sum : Summable (fun k : ℕ ↦ ∑ i : Fin m, ‖outputSeqℂ sys uVec k i‖ ^ 2) := u.2
  have hsup_sum : Summable (fun k : ℕ ↦
      q * (∑ i : Fin m, ‖outputSeqℂ sys uVec k i‖ ^ 2) + r * (∑ i : Fin m, ‖uVec k i‖ ^ 2)) :=
    (hy_sum.mul_left q).add (hu_sum.mul_left r)
  have hsum_lim : Tendsto (fun K ↦ ∑ k ∈ Finset.range K,
      (q * (∑ i : Fin m, ‖outputSeqℂ sys uVec k i‖ ^ 2) + r * (∑ i : Fin m, ‖uVec k i‖ ^ 2)))
      atTop (𝓝 (q * ‖l2Op sys u‖ ^ 2 + r * ‖(u : L2Seqℂ m)‖ ^ 2)) := by
    rw [norm_sq_l2Op_apply, norm_sq_l2Seq_eq, ← tsum_mul_left, ← tsum_mul_left,
      ← (hy_sum.mul_left q).tsum_add (hu_sum.mul_left r)]
    exact hsup_sum.hasSum.tendsto_sum_nat
  have htot := hV_lim.add hsum_lim
  rw [zero_add] at htot
  exact le_of_tendsto htot
    (Eventually.of_forall fun K ↦ sum_supply_le_of_dissipative sys q r hDiss uVec K)

/-- State-space LMI characterization of the truncated maximum gain limit:
`⨆ τ, maxGain (truncL2Op sys (τ + 1))` equals `inf {γ ≥ 0 | ∃ P ⪰ 0, maxGainLMI sys P γ ⪯ 0}`. -/
theorem iSup_maxGain_truncL2Op_eq (sys : StateSpaceSystem n m)
    (hmin : sys.IsMinimal) :
    (⨆ τ : ℕ, maxGain (truncL2Op sys (τ + 1))) =
      ⨅ (γ : ℝ≥0)
        (_ : ∃ P : Matrix (Fin n) (Fin n) ℝ, P.PosSemidef ∧ (-maxGainLMI sys P γ).PosSemidef),
        (γ : ℝ≥0∞) := by
  have hiff : ∀ γ : ℝ≥0,
      (∃ P : Matrix (Fin n) (Fin n) ℝ, P.PosSemidef ∧ (-maxGainLMI sys P γ).PosSemidef) ↔
        (⨆ τ : ℕ, maxGain (truncL2Op sys (τ + 1))) ≤ (γ : ℝ≥0∞) := fun γ ↦
    ⟨fun ⟨P, hP, hLMI⟩ ↦ truncL2Op_maxGain_le_of_LMI sys hP hLMI, fun hle ↦
      exists_posSemidef_maxGainLMI_of_truncGain sys ((StateSpaceSystem.isMinimal_iff sys).mp hmin).1
        γ ((maxGain_truncL2Op_iSup_le_iff sys γ).mp hle)⟩
  refine le_antisymm ?_ ?_
  · exact le_iInf₂ fun γ hγ ↦ (hiff γ).mp hγ
  · cases hval : (⨆ τ : ℕ, maxGain (truncL2Op sys (τ + 1))) with
    | top => exact le_top
    | coe r => exact iInf₂_le r ((hiff r).mpr (by rw [hval]))

private lemma neg_minGainLMI_zero_posSemidef {n : ℕ} (sys : StateSpaceSystem n 0) (ζ : ℝ) :
    (-minGainLMI sys (0 : Matrix (Fin n) (Fin n) ℝ) ζ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨(minGainLMI_isSymm Matrix.isSymm_zero ζ).neg, fun v ↦ ?_⟩
  rw [← Sum.elim_comp_inl_inr v]
  simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg, quadForm_minGainLMI_eq,
    Matrix.zero_mulVec, dotProduct_zero, sub_self, zero_sub]
  rw [show v ∘ Sum.inr = 0 from Subsingleton.elim _ _, dotProduct_zero, mul_zero, add_zero, neg_neg]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _

/-- State-space LMI characterization of the truncated minimum gain limit:
`⨅ τ, minGain (truncL2Op sys (τ + 1))` equals `sup {ζ ≥ 0 | ∃ P ⪰ 0, minGainLMI sys P ζ ⪯ 0}`. -/
theorem iInf_minGain_truncL2Op_eq (sys : StateSpaceSystem n m)
    (hmin : sys.IsMinimal) :
    (⨅ τ : ℕ, minGain (truncL2Op sys (τ + 1))) =
      ⨆ (ζ : ℝ≥0)
        (_ : ∃ P : Matrix (Fin n) (Fin n) ℝ, P.PosSemidef ∧ (-minGainLMI sys P ζ).PosSemidef),
        (ζ : ℝ≥0∞) := by
  by_cases hm : 0 < m
  · have hQuad_le : ∀ (P : Matrix (Fin n) (Fin n) ℝ) (ζ : ℝ≥0),
        P.PosSemidef → (-minGainLMI sys P ζ).PosSemidef →
        (ζ : ℝ≥0∞) ≤ ⨅ τ : ℕ, minGain (truncL2Op sys (τ + 1)) := by
      intro P ζ hP hLMI
      have hDiss : ∀ (x : Fin n → ℝ) (u : Fin m → ℝ),
          (sys.A *ᵥ x + sys.B *ᵥ u) ⬝ᵥ (P *ᵥ (sys.A *ᵥ x + sys.B *ᵥ u)) - x ⬝ᵥ (P *ᵥ x) -
            (sys.C *ᵥ x + sys.D *ᵥ u) ⬝ᵥ (sys.C *ᵥ x + sys.D *ᵥ u) +
              (ζ : ℝ) ^ 2 * (u ⬝ᵥ u) ≤ 0 := fun x u ↦ by
        rw [← quadForm_minGainLMI_eq]
        have hle : minGainLMI sys P ζ ≤ 0 := by rw [Matrix.le_iff, zero_sub]; exact hLMI
        exact Matrix.dotProduct_mulVec_nonpos_of_le_zero hle (Sum.elim x u)
      refine le_iInf fun τ ↦ le_minGain_iff.mpr fun u hu ↦ ?_
      have hpos : 0 < ‖(u : L2Seqℂ m)‖ := norm_pos_iff.mpr hu
      have hu_sq : ‖(u : L2Seqℂ m)‖ ^ 2 =
          ∑ k ∈ Finset.range (τ + 1), ∑ i : Fin m, ‖l2SeqToVec (u : L2Seqℂ m) k i‖ ^ 2 := by
        let u' : TruncatedL2Seqℂ m (τ + 1) := ⟨u.1, truncL2Op_domain sys (τ + 1) ▸ u.2⟩
        have h := norm_sq_truncatedL2Seq_eq (τ + 1) u'
        rw [← Submodule.norm_coe u'] at h
        exact h
      rw [← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_le_ofReal_iff (div_nonneg (norm_nonneg _) (norm_nonneg _)),
        le_div_iff₀ hpos, ← sq_le_sq₀ (by positivity) (norm_nonneg _), mul_pow,
        norm_sq_truncL2Op_apply, hu_sq]
      have hdiss := sum_supply_le_of_dissipative sys (-1) ((ζ : ℝ) ^ 2) (fun x v ↦ by
        have h := hDiss x v; linarith) (l2SeqToVec (u : L2Seqℂ m)) (τ + 1)
      have hst_nn : 0 ≤ storageℂ P (stateSeqℂ sys (l2SeqToVec (u : L2Seqℂ m)) (τ + 1)) :=
        storageℂ_nonneg hP _
      simp only [neg_mul, one_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib,
        ← Finset.mul_sum] at hdiss
      linarith
    have hne_bot : (truncL2Op sys 1).domain ≠ ⊥ := by
      rw [truncL2Op_domain]; exact truncatedL2Seqℂ_succ_ne_bot hm 0
    obtain ⟨u₀, hu₀⟩ := exists_unit_mem_of_ne_bot hne_bot
    have hu₀_ne : (u₀ : L2Seqℂ m) ≠ 0 := by rw [← norm_ne_zero_iff, hu₀]; exact one_ne_zero
    have hmin_lt_top : (⨅ τ : ℕ, minGain (truncL2Op sys (τ + 1))) < ⊤ :=
      lt_of_le_of_lt ((iInf_le _ 0).trans (minGain_le hu₀_ne)) ENNReal.ofReal_lt_top
    obtain ⟨r, hr_eq⟩ : ∃ r : ℝ≥0, (⨅ τ : ℕ, minGain (truncL2Op sys (τ + 1))) = (r : ℝ≥0∞) := by
      cases h : (⨅ τ : ℕ, minGain (truncL2Op sys (τ + 1))) with
      | top => exact (hmin_lt_top.ne h).elim
      | coe r => exact ⟨r, rfl⟩
    refine le_antisymm ?_ (iSup₂_le fun ζ ⟨P, hP, hLMI⟩ ↦ hQuad_le P ζ hP hLMI)
    rw [hr_eq]
    refine le_iSup₂ (f := fun (ζ : ℝ≥0)
        (_ : ∃ P : Matrix (Fin n) (Fin n) ℝ, P.PosSemidef ∧ (-minGainLMI sys P ζ).PosSemidef) ↦
          (ζ : ℝ≥0∞)) r ?_
    · by_cases hr0 : r = 0
      · subst hr0
        refine ⟨0, Matrix.PosSemidef.zero, ?_⟩
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        have hsymm : (-minGainLMI sys (0 : Matrix (Fin n) (Fin n) ℝ) 0).IsSymm :=
          (minGainLMI_isSymm Matrix.isSymm_zero 0).neg
        refine ⟨hsymm, fun v ↦ ?_⟩
        rw [← Sum.elim_comp_inl_inr v]
        simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg, quadForm_minGainLMI_eq,
          Matrix.zero_mulVec, dotProduct_zero, sub_self, zero_sub, NNReal.coe_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, add_zero, neg_neg]
        exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
      · have hr_pos : (0 : ℝ) < r := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr0)
        have hD : IsUnit sys.D := by
          rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
          intro hdet
          obtain ⟨v, hv_ne, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
          let g : ℕ → Fin m → ℂ := fun k ↦ if k < 1 then realVecToℂ v else 0
          have hg_sum : Summable (fun k : ℕ ↦ ∑ i : Fin m, ‖g k i‖ ^ 2) :=
            summable_trunc_vec (τ := 1) (fun _ ↦ realVecToℂ v)
          have hg_mem : l2SeqOfVec g hg_sum ∈ TruncatedL2Seqℂ m 1 := by
            rw [mem_truncatedL2Seqℂ_iff]; intro k hk; ext i; simp [g, show k ≠ 0 by omega]
          let uℂ : (truncL2Op sys 1).domain := ⟨l2SeqOfVec g hg_sum, hg_mem⟩
          have hu_norm : ‖(uℂ : L2Seqℂ m)‖ ^ 2 = v ⬝ᵥ v := by
            rw [← truncIncl_apply m 1 uℂ, norm_truncIncl_apply m 1 uℂ,
              norm_sq_truncatedL2Seq_eq 1 uℂ, Finset.sum_range_one]
            have hvec : l2SeqToVec (uℂ : L2Seqℂ m) 0 = realVecToℂ v := by
              ext i; simp [uℂ, g, l2SeqToVec_apply]
            rw [hvec, sum_norm_sq_realVecToℂ]
          have hy_norm : ‖truncL2Op sys 1 uℂ‖ ^ 2 = (sys.D *ᵥ v) ⬝ᵥ (sys.D *ᵥ v) := by
            rw [norm_sq_truncL2Op_apply, Finset.sum_range_one]
            have hout : outputSeqℂ sys (l2SeqToVec (uℂ : L2Seqℂ m)) 0 =
                realVecToℂ (sys.D *ᵥ v) := by
              rw [outputSeqℂ_apply, stateSeqℂ_zero, Matrix.mulVec_zero, zero_add]
              ext i; simp [uℂ, g, l2SeqToVec_apply, Matrix.mulVec, dotProduct]
            rw [hout, sum_norm_sq_realVecToℂ]
          have hu_ne : (uℂ : L2Seqℂ m) ≠ 0 := fun h0 ↦ by
            have hn := congrArg (fun z : L2Seqℂ m ↦ ‖z‖ ^ 2) h0
            rw [norm_zero, zero_pow two_ne_zero] at hn
            rw [hn] at hu_norm
            exact hv_ne (dotProduct_self_eq_zero.mp hu_norm.symm)
          have hmin_le : ENNReal.ofReal (r : ℝ) ≤
              ENNReal.ofReal (‖truncL2Op sys 1 uℂ‖ / ‖(uℂ : L2Seqℂ m)‖) := by
            rw [ENNReal.ofReal_coe_nnreal, ← hr_eq]
            exact (iInf_le _ 0).trans (minGain_le hu_ne)
          have h1 := (ENNReal.ofReal_le_ofReal_iff (div_nonneg (norm_nonneg _) (norm_nonneg _))).mp
            hmin_le
          have h2 := (le_div_iff₀ (norm_pos_iff.mpr hu_ne)).mp h1
          have h3 : ((r : ℝ) * ‖(uℂ : L2Seqℂ m)‖) ^ 2 ≤ ‖truncL2Op sys 1 uℂ‖ ^ 2 :=
            (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr h2
          rw [mul_pow, hy_norm, hu_norm, hv, dotProduct_zero] at h3
          have hvv_nn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
          have hvv : 0 < v ⬝ᵥ v :=
            lt_of_le_of_ne hvv_nn (fun h ↦ hv_ne (dotProduct_self_eq_zero.mp h.symm))
          nlinarith [sq_pos_of_pos hr_pos]
        have hinv_sup : (⨆ τ : ℕ, maxGain (truncL2Op sys.invSystem (τ + 1))) ≤ (r⁻¹ : ℝ≥0∞) := by
          refine iSup_le fun τ ↦ ?_
          have hmin_τ : (r : ℝ≥0∞) ≤ minGain (truncL2Op sys (τ + 1)) := by
            rw [← hr_eq]; exact iInf_le _ τ
          rw [minGain_truncL2Op_eq_maxGain_invSystem hD (τ + 1),
            ENNReal.le_inv_iff_le_inv] at hmin_τ
          exact hmin_τ
        have hr_inv_coe : ((r⁻¹ : ℝ≥0) : ℝ≥0∞) = (r : ℝ≥0∞)⁻¹ := ENNReal.coe_inv hr0
        rw [← hr_inv_coe] at hinv_sup
        obtain ⟨Ptilde, hPtilde, hLMI_inv⟩ :=
          exists_posSemidef_maxGainLMI_of_truncGain sys.invSystem
            ((StateSpaceSystem.isMinimal_iff sys.invSystem).mp (isMinimal_invSystem hD hmin)).1
            (r⁻¹ : ℝ≥0) ((maxGain_truncL2Op_iSup_le_iff sys.invSystem r⁻¹).mp hinv_sup)
        rw [NNReal.coe_inv] at hLMI_inv
        exact (minGainLMI_iff_maxGainLMI_invSystem hD hr_pos).mpr ⟨Ptilde, hPtilde, hLMI_inv⟩
  · obtain rfl : m = 0 := by omega
    have hL : (⨅ τ : ℕ, minGain (truncL2Op sys (τ + 1))) = ⊤ :=
      iInf_eq_top.mpr fun _ ↦ eq_top_iff.mpr <| le_minGain_iff.mpr fun u hu ↦
        (hu (by ext k i; exact Fin.elim0 i)).elim
    have hR : (⨆ (ζ : ℝ≥0)
        (_ : ∃ P : Matrix (Fin n) (Fin n) ℝ, P.PosSemidef ∧ (-minGainLMI sys P ζ).PosSemidef),
        (ζ : ℝ≥0∞)) = ⊤ :=
      iSup_eq_top.mpr fun b hb ↦ by
        cases b with
        | top => exact (lt_irrefl _ hb).elim
        | coe r =>
          refine ⟨r + 1, (ENNReal.coe_lt_coe.mpr (lt_add_one r)).trans_le ?_⟩
          exact le_iSup (fun _ ↦ ((r + 1 : ℝ≥0) : ℝ≥0∞))
            ⟨0, Matrix.PosSemidef.zero, neg_minGainLMI_zero_posSemidef sys (r + 1)⟩
    rw [hL, hR]

/-- State-space LMI characterization of `maxGain (l2Op sys)`:
`maxGain T` equals `inf {γ ≥ 0 | ∃ P = Pᵀ, maxGainLMI sys P γ ⪯ 0}`. -/
theorem maxGain_l2Op_eq (sys : StateSpaceSystem n m)
    (hmin : sys.IsMinimal) :
    maxGain (l2Op sys) =
      ⨅ (γ : ℝ≥0)
        (_ : ∃ P : Matrix (Fin n) (Fin n) ℝ, P.IsSymm ∧ (-maxGainLMI sys P γ).PosSemidef),
        (γ : ℝ≥0∞) := by
  have hiff : ∀ γ : ℝ≥0,
      (∃ P : Matrix (Fin n) (Fin n) ℝ, P.IsSymm ∧ (-maxGainLMI sys P γ).PosSemidef) ↔
        maxGain (l2Op sys) ≤ (γ : ℝ≥0∞) := by
    intro γ
    constructor
    · rintro ⟨P, _, hLMI⟩
      rw [maxGain_le_iff]
      intro u hu
      have hpos : 0 < ‖(u : L2Seqℂ m)‖ := norm_pos_iff.mpr hu
      rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff γ.coe_nonneg, div_le_iff₀ hpos,
        ← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow]
      have hdiss := l2Op_dissipative_of_LMI sys ((StateSpaceSystem.isMinimal_iff sys).mp hmin).2
        (P := P) 1 (-((γ : ℝ) ^ 2)) (fun x v ↦ by
          have hle : maxGainLMI sys P γ ≤ 0 := by rw [Matrix.le_iff, zero_sub]; exact hLMI
          have hq := Matrix.dotProduct_mulVec_nonpos_of_le_zero hle (Sum.elim x v)
          rw [quadForm_maxGainLMI_eq] at hq
          linarith) u
      linarith
    · intro hle
      exact exists_symm_maxGainLMI_of_l2Gain sys ((StateSpaceSystem.isMinimal_iff sys).mp hmin).1 γ
        ((maxGain_l2Op_le_iff sys γ).mp hle)
  refine le_antisymm ?_ ?_
  · exact le_iInf₂ fun γ hγ ↦ (hiff γ).mp hγ
  · cases hval : maxGain (l2Op sys) with
    | top => exact le_top
    | coe r => exact iInf₂_le r ((hiff r).mpr (by rw [hval]))

/-- State-space LMI characterization of `minGain (l2Op sys)`:
`minGain T` equals `sup {ζ ≥ 0 | ∃ P = Pᵀ, minGainLMI sys P ζ ⪯ 0}`. -/
theorem minGain_l2Op_eq (sys : StateSpaceSystem n m)
    (hmin : sys.IsMinimal) :
    minGain (l2Op sys) =
      ⨆ (ζ : ℝ≥0)
        (_ : ∃ P : Matrix (Fin n) (Fin n) ℝ, P.IsSymm ∧ (-minGainLMI sys P ζ).PosSemidef),
        (ζ : ℝ≥0∞) := by
  by_cases hm : 0 < m
  · have hiff : ∀ ζ : ℝ≥0,
        (∃ P : Matrix (Fin n) (Fin n) ℝ, P.IsSymm ∧ (-minGainLMI sys P ζ).PosSemidef) ↔
          (ζ : ℝ≥0∞) ≤ minGain (l2Op sys) := by
      intro ζ
      constructor
      · rintro ⟨P, _, hLMI⟩
        rw [le_minGain_iff]
        intro u hu
        have hpos : 0 < ‖(u : L2Seqℂ m)‖ := norm_pos_iff.mpr hu
        rw [← ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_le_ofReal_iff (div_nonneg (norm_nonneg _) (norm_nonneg _)),
          le_div_iff₀ hpos, ← sq_le_sq₀ (by positivity) (norm_nonneg _), mul_pow]
        have hdiss := l2Op_dissipative_of_LMI sys ((StateSpaceSystem.isMinimal_iff sys).mp hmin).2
          (P := P) (-1) ((ζ : ℝ) ^ 2) (fun x v ↦ by
            have hle : minGainLMI sys P ζ ≤ 0 := by rw [Matrix.le_iff, zero_sub]; exact hLMI
            have hq := Matrix.dotProduct_mulVec_nonpos_of_le_zero hle (Sum.elim x v)
            rw [quadForm_minGainLMI_eq] at hq
            linarith) u
        linarith
      · intro hle
        exact exists_symm_minGainLMI_of_l2Gain sys
          ((StateSpaceSystem.isMinimal_iff sys).mp hmin).1 ζ ((le_minGain_l2Op_iff sys ζ).mp hle)
    have hne_bot : (l2Op sys).domain ≠ ⊥ := by
      intro hbot
      have hfd : FiniteDimensional ℂ (l2Op sys).domain := by
        rw [hbot]; infer_instance
      exact not_finiteDimensional_l2Op_domain sys hm hfd
    obtain ⟨u₀, hu₀⟩ := exists_unit_mem_of_ne_bot hne_bot
    have hu₀_ne : (u₀ : L2Seqℂ m) ≠ 0 := by rw [← norm_ne_zero_iff, hu₀]; exact one_ne_zero
    have hmin_lt_top : minGain (l2Op sys) < ⊤ :=
      lt_of_le_of_lt (minGain_le hu₀_ne) ENNReal.ofReal_lt_top
    obtain ⟨r, hr_eq⟩ : ∃ r : ℝ≥0, minGain (l2Op sys) = (r : ℝ≥0∞) := by
      cases h : minGain (l2Op sys) with
      | top => exact (hmin_lt_top.ne h).elim
      | coe r => exact ⟨r, rfl⟩
    refine le_antisymm ?_ (iSup₂_le fun ζ hζ ↦ (hiff ζ).mp hζ)
    rw [hr_eq]
    exact le_iSup₂ (f := fun (ζ : ℝ≥0)
        (_ : ∃ P : Matrix (Fin n) (Fin n) ℝ, P.IsSymm ∧ (-minGainLMI sys P ζ).PosSemidef) ↦
          (ζ : ℝ≥0∞)) r ((hiff r).mpr (by rw [hr_eq]))
  · obtain rfl : m = 0 := by omega
    have hL : minGain (l2Op sys) = ⊤ :=
      eq_top_iff.mpr <| le_minGain_iff.mpr fun u hu ↦ (hu (by ext k i; exact Fin.elim0 i)).elim
    have hR : (⨆ (ζ : ℝ≥0)
        (_ : ∃ P : Matrix (Fin n) (Fin n) ℝ, P.IsSymm ∧ (-minGainLMI sys P ζ).PosSemidef),
        (ζ : ℝ≥0∞)) = ⊤ :=
      iSup_eq_top.mpr fun b hb ↦ by
        cases b with
        | top => exact (lt_irrefl _ hb).elim
        | coe r =>
          refine ⟨r + 1, (ENNReal.coe_lt_coe.mpr (lt_add_one r)).trans_le ?_⟩
          exact le_iSup (fun _ ↦ ((r + 1 : ℝ≥0) : ℝ≥0∞))
            ⟨0, Matrix.isSymm_zero, neg_minGainLMI_zero_posSemidef sys (r + 1)⟩
    rw [hL, hR]

/-- Complete state-space LMI characterization of `lim_{τ → ∞} SRG(T^τ)` via output-shifted
realizations `sys.shiftOutput α`. -/
theorem setLimit_linearSRG_truncL2Op_eq_lmi (sys : StateSpaceSystem n m)
    (hmin : sys.IsMinimal) :
    setLimit (fun τ ↦ linearSRG (truncL2Op sys (τ + 1))) =
      ⋂ α : ℝ, srgAnnulus α
        (⨆ (ζ : ℝ≥0) (_ : ∃ P : Matrix (Fin n) (Fin n) ℝ,
          P.PosSemidef ∧ (-minGainLMI (sys.shiftOutput α) P ζ).PosSemidef), (ζ : ℝ≥0∞))
        (⨅ (γ : ℝ≥0) (_ : ∃ P : Matrix (Fin n) (Fin n) ℝ,
          P.PosSemidef ∧ (-maxGainLMI (sys.shiftOutput α) P γ).PosSemidef), (γ : ℝ≥0∞)) := by
  rw [setLimit_linearSRG_truncL2Op sys]
  refine iInter_congr fun α ↦ ?_
  have hmin_eq :
      (⨅ τ : ℕ, minGain (truncL2Op sys (τ + 1) -
        (α : ℂ) • (LinearMap.id : L2Seqℂ m →ₗ[ℂ] L2Seqℂ m).toPMap ⊤)) =
      ⨆ (ζ : ℝ≥0) (_ : ∃ P : Matrix (Fin n) (Fin n) ℝ,
        P.PosSemidef ∧ (-minGainLMI (sys.shiftOutput α) P ζ).PosSemidef), (ζ : ℝ≥0∞) := by
    simp_rw [← truncL2Op_shiftOutput sys _ α]
    exact iInf_minGain_truncL2Op_eq (sys.shiftOutput α) (isMinimal_shiftOutput hmin α)
  have hmax_eq :
      (⨆ τ : ℕ, maxGain (truncL2Op sys (τ + 1) -
        (α : ℂ) • (LinearMap.id : L2Seqℂ m →ₗ[ℂ] L2Seqℂ m).toPMap ⊤)) =
      ⨅ (γ : ℝ≥0) (_ : ∃ P : Matrix (Fin n) (Fin n) ℝ,
        P.PosSemidef ∧ (-maxGainLMI (sys.shiftOutput α) P γ).PosSemidef), (γ : ℝ≥0∞) := by
    simp_rw [← truncL2Op_shiftOutput sys _ α]
    exact iSup_maxGain_truncL2Op_eq (sys.shiftOutput α) (isMinimal_shiftOutput hmin α)
  rw [hmin_eq, hmax_eq]

/-- Complete state-space LMI characterization of `cl SRG(T)` via output-shifted realizations
`sys.shiftOutput α`. -/
theorem closure_linearSRG_l2Op_eq_lmi (sys : StateSpaceSystem n m)
    (hmin : sys.IsMinimal) :
    closure (linearSRG (l2Op sys)) =
      ⋂ α : ℝ, srgAnnulus α
        (⨆ (ζ : ℝ≥0) (_ : ∃ P : Matrix (Fin n) (Fin n) ℝ,
          P.IsSymm ∧ (-minGainLMI (sys.shiftOutput α) P ζ).PosSemidef), (ζ : ℝ≥0∞))
        (⨅ (γ : ℝ≥0) (_ : ∃ P : Matrix (Fin n) (Fin n) ℝ,
          P.IsSymm ∧ (-maxGainLMI (sys.shiftOutput α) P γ).PosSemidef), (γ : ℝ≥0∞)) := by
  rw [closure_linearSRG_l2Op sys]
  refine iInter_congr fun α ↦ ?_
  rw [← l2Op_shiftOutput sys α,
    minGain_l2Op_eq (sys.shiftOutput α) (isMinimal_shiftOutput hmin α),
    maxGain_l2Op_eq (sys.shiftOutput α) (isMinimal_shiftOutput hmin α)]

end GainLMICharacterization

/-! ### Section 2: Concrete `Fin 2` Non-Vacuity and Sharpness Witness -/

section BenchmarkWitness

/-- Concrete minimal two-state shift system `sys : StateSpaceSystem 2 1` (`y_k = u_{k-2}`, pure
2-step unit delay) realizing `maxGain = 1`, `minGain = 1` on `T`, and `minGain = 0` on `T^τ`,
certifying joint non-vacuity and sharpness of the state-space LMI gain theorems. -/
theorem exists_stateSpaceSRG_fin_two_witness :
    ∃ sys : StateSpaceSystem 2 1,
      sys.IsMinimal ∧
      (⨆ τ : ℕ, maxGain (truncL2Op sys (τ + 1))) = 1 ∧
      (⨅ τ : ℕ, minGain (truncL2Op sys (τ + 1))) = 0 ∧
      maxGain (l2Op sys) = 1 ∧
      minGain (l2Op sys) = 1 := by
  let sys : StateSpaceSystem 2 1 :=
    { A := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
      B := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
      C := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
      D := 0 }
  have hCtrl : Matrix.IsControllable sys.A sys.B := by
    rw [Matrix.isControllable_iff_reachableSubmoduleUpTo_card, Submodule.eq_top_iff']
    intro z
    rw [Fintype.card_fin, Matrix.mem_reachableSubmoduleUpTo_iff_exists_control]
    refine ⟨fun k _ ↦ if k = 0 then z 0 else z 1, ?_⟩
    rw [Matrix.controlTrajectory_eq_pow_add_sum, Matrix.mulVec_zero, zero_add,
      Finset.sum_range_succ, Finset.sum_range_one]
    ext i; fin_cases i <;> simp [sys, Matrix.mulVec, Matrix.mul_apply, dotProduct]
  have hObs : Matrix.IsObservable sys.A sys.C := by
    rw [Matrix.isObservable_iff_unobservableSubmoduleUpTo_card, Submodule.eq_bot_iff]
    intro x hx
    rw [Fintype.card_fin, Matrix.mem_unobservableSubmoduleUpTo_iff] at hx
    have h0 := congrFun (hx 0 (by decide)) 0
    have h1 := congrFun (hx 1 (by decide)) 0
    ext i; fin_cases i
    · simpa [sys, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
    · simpa [sys, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h1
  have hmin : sys.IsMinimal := (StateSpaceSystem.isMinimal_iff sys).mpr ⟨hCtrl, hObs⟩
  have htraj : ∀ (u : ℕ → Fin 1 → ℝ) (k : ℕ),
      stateSeq sys 0 u k 0 = (if 2 ≤ k then u (k - 2) 0 else 0) ∧
      stateSeq sys 0 u k 1 = (if 1 ≤ k then u (k - 1) 0 else 0) := by
    intro u k
    induction k with
    | zero => simp [stateSeq_zero]
    | succ k ih =>
      rw [stateSeq_succ]
      have h0 : (sys.A *ᵥ stateSeq sys 0 u k + sys.B *ᵥ u k) 0 = stateSeq sys 0 u k 1 := by
        simp [sys, Matrix.mulVec, dotProduct]
      have h1 : (sys.A *ᵥ stateSeq sys 0 u k + sys.B *ᵥ u k) 1 = u k 0 := by
        simp [sys, Matrix.mulVec, dotProduct]
      rw [h0, h1, ih.2]
      refine ⟨?_, by simp⟩
      by_cases hk : 1 ≤ k
      · simp [show 2 ≤ k + 1 by omega, hk, show k + 1 - 2 = k - 1 by omega]
      · have hk0 : k = 0 := by omega
        subst hk0; simp
  have hout : ∀ (u : ℕ → Fin 1 → ℝ) (k : ℕ),
      outputSeq sys 0 u k 0 = (if 2 ≤ k then u (k - 2) 0 else 0) := fun u k ↦ by
    have hc : (sys.C *ᵥ stateSeq sys 0 u k + sys.D *ᵥ u k) 0 = stateSeq sys 0 u k 0 := by
      simp [sys, Matrix.mulVec, dotProduct]
    rw [outputSeq_apply, hc, (htraj u k).1]
  have htrajℂ : ∀ (u : ℕ → Fin 1 → ℂ) (k : ℕ),
      stateSeqℂ sys u k 0 = (if 2 ≤ k then u (k - 2) 0 else 0) ∧
      stateSeqℂ sys u k 1 = (if 1 ≤ k then u (k - 1) 0 else 0) := by
    intro u k
    induction k with
    | zero => simp [stateSeqℂ_zero]
    | succ k ih =>
      rw [stateSeqℂ_succ]
      have h0 : (sys.A.map Complex.ofRealHom *ᵥ stateSeqℂ sys u k +
          sys.B.map Complex.ofRealHom *ᵥ u k) 0 = stateSeqℂ sys u k 1 := by
        simp [sys, Matrix.mulVec, dotProduct]
      have h1 : (sys.A.map Complex.ofRealHom *ᵥ stateSeqℂ sys u k +
          sys.B.map Complex.ofRealHom *ᵥ u k) 1 = u k 0 := by
        simp [sys, Matrix.mulVec, dotProduct]
      rw [h0, h1, ih.2]
      refine ⟨?_, by simp⟩
      by_cases hk : 1 ≤ k
      · simp [show 2 ≤ k + 1 by omega, hk, show k + 1 - 2 = k - 1 by omega]
      · have hk0 : k = 0 := by omega
        subst hk0; simp
  have houtℂ : ∀ (u : ℕ → Fin 1 → ℂ) (k : ℕ),
      outputSeqℂ sys u k 0 = (if 2 ≤ k then u (k - 2) 0 else 0) := fun u k ↦ by
    have hc : (sys.C.map Complex.ofRealHom *ᵥ stateSeqℂ sys u k +
        sys.D.map Complex.ofRealHom *ᵥ u k) 0 = stateSeqℂ sys u k 0 := by
      simp [sys, Matrix.mulVec, dotProduct]
    rw [outputSeqℂ_apply, hc, (htrajℂ u k).1]
  have htrunc_le : (⨆ τ : ℕ, maxGain (truncL2Op sys (τ + 1))) ≤ 1 := by
    rw [show (1 : ℝ≥0∞) = ((1 : ℝ≥0) : ℝ≥0∞) from rfl, maxGain_truncL2Op_iSup_le_iff]
    intro N u
    simp only [NNReal.coe_one, one_pow, one_mul]
    have hshift : ∑ k ∈ Finset.range N, (outputSeq sys 0 u k ⬝ᵥ outputSeq sys 0 u k) =
        ∑ k ∈ Finset.range N, (if 2 ≤ k then u (k - 2) 0 ^ 2 else 0) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [dotProduct, Fin.sum_univ_one, hout u k]
      split_ifs <;> ring
    have hsum_le : ∀ M : ℕ,
        (∑ k ∈ Finset.range M, (if 2 ≤ k then u (k - 2) 0 ^ 2 else 0)) =
          ∑ j ∈ Finset.range (M - 2), (u j ⬝ᵥ u j) := fun M ↦ by
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, ih]
        by_cases hM : 2 ≤ M
        · have hsub : M + 1 - 2 = (M - 2) + 1 := by omega
          rw [hsub, Finset.sum_range_succ]
          simp [hM, dotProduct, sq]
        · have h0 : M - 2 = 0 := by omega
          have h1 : M + 1 - 2 = 0 := by omega
          rw [h0, h1]
          simp [hM]
    rw [hshift, hsum_le N]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.sub_le N 2))
      fun k _ _ ↦ Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u k i)
  have htrunc_ge : (1 : ℝ≥0∞) ≤ ⨆ τ : ℕ, maxGain (truncL2Op sys (τ + 1)) := by
    refine le_trans ?_ (le_iSup (fun τ ↦ maxGain (truncL2Op sys (τ + 1))) 2)
    let g : ℕ → Fin 1 → ℂ := fun k ↦ if k < 1 then (fun _ ↦ 1) else 0
    have hg_sum : Summable (fun k : ℕ ↦ ∑ i : Fin 1, ‖g k i‖ ^ 2) :=
      summable_trunc_vec (τ := 1) (fun _ _ ↦ (1 : ℂ))
    have hg_mem : l2SeqOfVec g hg_sum ∈ TruncatedL2Seqℂ 1 3 := by
      rw [mem_truncatedL2Seqℂ_iff]; intro k hk; ext i; simp [g, show k ≠ 0 by omega]
    let uℂ : (truncL2Op sys 3).domain := ⟨l2SeqOfVec g hg_sum, hg_mem⟩
    have hu_norm : ‖(uℂ : L2Seqℂ 1)‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
        ← truncIncl_apply 1 3 uℂ, norm_truncIncl_apply 1 3 uℂ, norm_sq_truncatedL2Seq_eq 3 uℂ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp [uℂ, g, l2SeqToVec_apply]
    have hy_norm : ‖truncL2Op sys 3 uℂ‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, norm_sq_truncL2Op_apply,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Fin.sum_univ_one, houtℂ]
      simp [uℂ, g, l2SeqToVec_apply]
    have hu_ne : (uℂ : L2Seqℂ 1) ≠ 0 := by rw [← norm_ne_zero_iff, hu_norm]; exact one_ne_zero
    simpa [hu_norm, hy_norm] using le_maxGain hu_ne
  have htrunc_min : (⨅ τ : ℕ, minGain (truncL2Op sys (τ + 1))) = 0 := by
    refine le_antisymm ?_ bot_le
    refine (iInf_le _ 0).trans ?_
    let g : ℕ → Fin 1 → ℂ := fun k ↦ if k < 1 then (fun _ ↦ 1) else 0
    have hg_sum : Summable (fun k : ℕ ↦ ∑ i : Fin 1, ‖g k i‖ ^ 2) :=
      summable_trunc_vec (τ := 1) (fun _ _ ↦ (1 : ℂ))
    have hg_mem : l2SeqOfVec g hg_sum ∈ TruncatedL2Seqℂ 1 1 := by
      rw [mem_truncatedL2Seqℂ_iff]; intro k hk; ext i; simp [g, show k ≠ 0 by omega]
    let uℂ : (truncL2Op sys 1).domain := ⟨l2SeqOfVec g hg_sum, hg_mem⟩
    have hu_norm : ‖(uℂ : L2Seqℂ 1)‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
        ← truncIncl_apply 1 1 uℂ, norm_truncIncl_apply 1 1 uℂ, norm_sq_truncatedL2Seq_eq 1 uℂ,
        Finset.sum_range_one]
      simp [uℂ, g, l2SeqToVec_apply]
    have hy_norm : ‖truncL2Op sys 1 uℂ‖ = 0 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) le_rfl, zero_pow two_ne_zero, norm_sq_truncL2Op_apply,
        Finset.sum_range_one]
      simp only [Fin.sum_univ_one, houtℂ]
      simp
    have hu_ne : (uℂ : L2Seqℂ 1) ≠ 0 := by rw [← norm_ne_zero_iff, hu_norm]; exact one_ne_zero
    simpa [hu_norm, hy_norm] using minGain_le hu_ne
  have hl2_isom : ∀ u : (l2Op sys).domain, ‖l2Op sys u‖ = ‖(u : L2Seqℂ 1)‖ := by
    intro u
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_l2Op_apply, norm_sq_l2Seq_eq]
    have hu_sum := summable_l2Seq_norm_sq (u : L2Seqℂ 1)
    have hshift : (fun k : ℕ ↦ ∑ i : Fin 1, ‖outputSeqℂ sys (l2SeqToVec (u : L2Seqℂ 1)) k i‖ ^ 2) =
        fun k : ℕ ↦ if 2 ≤ k then ‖(u : L2Seqℂ 1) (k - 2) 0‖ ^ 2 else 0 := by
      ext k
      simp only [Fin.sum_univ_one, houtℂ, l2SeqToVec_apply]
      split_ifs <;> simp
    rw [hshift, Summable.tsum_eq_zero_add]
    · simp only [zero_add, show ¬ (2 ≤ 0) by decide, ↓reduceIte]
      rw [Summable.tsum_eq_zero_add]
      · simp [l2SeqToVec_apply]
      · rw [← summable_nat_add_iff 1]
        simpa [l2SeqToVec_apply] using hu_sum
    · rw [← summable_nat_add_iff 2]
      simpa [l2SeqToVec_apply] using hu_sum
  have hl2_ne_bot : (l2Op sys).domain ≠ ⊥ := by
    intro hbot
    have hfd : FiniteDimensional ℂ (l2Op sys).domain := by rw [hbot]; infer_instance
    exact not_finiteDimensional_l2Op_domain sys (by decide) hfd
  have hl2_max : maxGain (l2Op sys) = 1 := by
    refine le_antisymm ?_ ?_
    · rw [maxGain_le_iff]
      intro u hu
      rw [hl2_isom u, div_self (norm_ne_zero_iff.mpr hu), ENNReal.ofReal_one]
    · obtain ⟨u₀, hu₀⟩ := exists_unit_mem_of_ne_bot hl2_ne_bot
      have hu₀_ne : (u₀ : L2Seqℂ 1) ≠ 0 := by rw [← norm_ne_zero_iff, hu₀]; exact one_ne_zero
      have h1 := le_maxGain hu₀_ne
      rwa [hl2_isom u₀, hu₀, div_one, ENNReal.ofReal_one] at h1
  have hl2_min : minGain (l2Op sys) = 1 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨u₀, hu₀⟩ := exists_unit_mem_of_ne_bot hl2_ne_bot
      have hu₀_ne : (u₀ : L2Seqℂ 1) ≠ 0 := by rw [← norm_ne_zero_iff, hu₀]; exact one_ne_zero
      have h1 := minGain_le hu₀_ne
      rwa [hl2_isom u₀, hu₀, div_one, ENNReal.ofReal_one] at h1
    · rw [le_minGain_iff]
      intro u hu
      rw [hl2_isom u, div_self (norm_ne_zero_iff.mpr hu), ENNReal.ofReal_one]
  exact ⟨sys, hmin, le_antisymm htrunc_le htrunc_ge, htrunc_min, hl2_max, hl2_min⟩

end BenchmarkWitness

end Papers.arxiv_2603_05239
