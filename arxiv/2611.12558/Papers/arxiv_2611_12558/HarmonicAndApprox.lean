module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Moeller, "Gelfand and sampling
   numbers of weighted Wiener spaces", arXiv:2611.12558 (v1), https://arxiv.org/abs/2611.12558.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2611_12558.HarmonicAnalysis
public import Papers.arxiv_2611_12558.TrigApproxTail

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Analysis.Fourier.Kronecker

/-!
# Hyperbolic-Cross and Cubic `L_∞` Trigonometric Approximation (`thm:E_M_hyp`, `prop:E_M/L_q`)

This file re-exports `HarmonicAnalysis` and `TrigApproxTail`, and formalizes Theorem `thm:E_M_hyp`
(`eBestTrigApprox_wiener_hypCross_asymp`) and Proposition `prop:E_M/L_q`
(`eBestTrigCubeApproxLinfty_wiener_asymp`) from arXiv:2611.12558v1.
-/

public section

noncomputable section

open MeasureTheory Filter Finset
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2611_12558

private theorem omegaWeight_mem_hypLayer {d j : ℕ} {k : Fin d → ℤ} (hk : k ∈ hypLayer d j) :
    (2 : ℝ) ^ j / (2 : ℝ) ^ d ≤ omegaWeight k ∧ omegaWeight k ≤ (2 : ℝ) ^ j := by
  rw [hypLayer_def, Finset.mem_biUnion] at hk; obtain ⟨m, hm, hkm⟩ := hk
  simp only [Finset.mem_filter] at hm; rw [UnitAddTorus.mem_dyadicIntBox] at hkm
  have hcoord : ∀ i : Fin d, (2 : ℝ) ^ (m i).natAbs / 2 ≤ |(k i : ℝ)| + 1 ∧
      |(k i : ℝ)| + 1 ≤ (2 : ℝ) ^ (m i).natAbs := fun i ↦ by
    rcases mem_dyadicIntSegment_iff.mp (hkm i) with ⟨hm0, hk0⟩ | ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
    · rw [hm0, hk0]; norm_num
    · have ha : (2 : ℝ) ^ ((m i).natAbs - 1) ≤ (k i : ℝ) := by exact_mod_cast h1
      have hb : (k i : ℝ) + 1 ≤ (2 : ℝ) ^ (m i).natAbs := by
        exact_mod_cast (by omega : k i + 1 ≤ 2 ^ (m i).natAbs)
      have hpos : 1 ≤ (m i).natAbs := by omega
      have hpow : (2 : ℝ) ^ (m i).natAbs / 2 = (2 : ℝ) ^ ((m i).natAbs - 1) := by
        conv_lhs => congr; rw [show (m i).natAbs = ((m i).natAbs - 1) + 1 by omega, pow_succ]
        ring
      rw [abs_of_nonneg (le_trans (by positivity) ha), hpow]
      exact ⟨by linarith, hb⟩
    · have ha : (2 : ℝ) ^ ((m i).natAbs - 1) ≤ -(k i : ℝ) := by exact_mod_cast h1
      have hb : -(k i : ℝ) + 1 ≤ (2 : ℝ) ^ (m i).natAbs := by
        exact_mod_cast (by omega : -k i + 1 ≤ 2 ^ (m i).natAbs)
      have hpos : 1 ≤ (m i).natAbs := by omega
      have hpow : (2 : ℝ) ^ (m i).natAbs / 2 = (2 : ℝ) ^ ((m i).natAbs - 1) := by
        conv_lhs => congr; rw [show (m i).natAbs = ((m i).natAbs - 1) + 1 by omega, pow_succ]
        ring
      rw [abs_of_neg (by
        linarith [show (0 : ℝ) < (2 : ℝ) ^ ((m i).natAbs - 1) by positivity]), hpow]
      exact ⟨by linarith, hb⟩
  rw [omegaWeight_def]
  have hsum_nat : ∑ i : Fin d, (m i).natAbs = j := by rw [← hm.2, UnitAddTorus.dyadicIndexNorm_def]
  constructor
  · have hp : ∏ i : Fin d, ((2 : ℝ) ^ (m i).natAbs / 2) ≤ ∏ i : Fin d, (|(k i : ℝ)| + 1) := by
      gcongr with i _; exact (hcoord i).1
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin,
      Finset.prod_pow_eq_pow_sum, hsum_nat] at hp
    simpa [Real.rpow_natCast] using hp
  · have hp : ∏ i : Fin d, (|(k i : ℝ)| + 1) ≤ ∏ i : Fin d, (2 : ℝ) ^ (m i).natAbs := by
      gcongr with i _; exact (hcoord i).2
    rw [Finset.prod_pow_eq_pow_sum, hsum_nat] at hp
    simpa [Real.rpow_natCast] using hp

private theorem mem_hypLayer_of_notMem_hypCross {d M : ℕ} {k : Fin d → ℤ}
    (hk : k ∉ hypCross d M) : ∃ j : ℕ, M + 1 ≤ j ∧ k ∈ hypLayer d j := by
  obtain ⟨m, hm, _⟩ := existsUnique_dyadicIntBox d k
  set j := UnitAddTorus.dyadicIndexNorm m
  have hkm : k ∈ hypLayer d j := by
    rw [hypLayer_def, Finset.mem_biUnion]
    refine ⟨m, Finset.mem_filter.mpr ⟨PaperLib.UnitAddTorus.mem_cubeFinset.mpr fun i ↦ ?_, rfl⟩, hm⟩
    have hle_j : (m i).natAbs ≤ j := by
      have h1 := Finset.single_le_sum (f := fun l : Fin d ↦ (m l).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      rwa [← UnitAddTorus.dyadicIndexNorm_def] at h1
    exact ⟨by omega, by omega⟩
  have hj : M + 1 ≤ j := by
    by_contra! hlt
    rw [hypCross_def] at hk
    exact hk (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hlt, hkm⟩)
  exact ⟨j, hj, hkm⟩

private theorem hypLayer_disjoint_hypCross {d M j : ℕ} (hj : M + 1 ≤ j) :
    Disjoint (hypLayer d j) (hypCross d M) := by
  rw [Finset.disjoint_left]; intro k hkj hkM
  rw [hypCross_def, Finset.mem_biUnion] at hkM; obtain ⟨j', hj', hkj'⟩ := hkM
  rw [Finset.mem_range] at hj'
  rw [hypLayer_def, Finset.mem_biUnion] at hkj hkj'
  obtain ⟨m, hm, hkm⟩ := hkj; obtain ⟨m', hm', hkm'⟩ := hkj'
  have hmm' : m = m' := by_contra fun hne ↦ Finset.disjoint_left.mp
    (pairwiseDisjoint_dyadicIntBox d (Set.mem_univ m) (Set.mem_univ m') hne) hkm hkm'
  subst hmm'
  have hm1 := (Finset.mem_filter.mp hm).2
  have hm2 := (Finset.mem_filter.mp hm').2
  omega

private theorem summable_geom_mul_rpow {ρ K : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (_hK : 0 ≤ K) :
    Summable (fun n : ℕ ↦ ρ ^ n * ((n + 1 : ℕ) : ℝ) ^ K) := by
  have hnorm : ‖ρ‖ < 1 := by simpa [Real.norm_of_nonneg hρ0.le] using hρ1
  have hsg := ((summable_pow_mul_geometric_of_norm_lt_one ⌈K⌉₊ hnorm).comp_injective
    Nat.succ_injective).mul_right ρ⁻¹
  refine hsg.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n + 1)
  have hpow_le : ((n + 1 : ℕ) : ℝ) ^ K ≤ ((n + 1 : ℕ) : ℝ) ^ ⌈K⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil K)
  calc ρ ^ n * ((n + 1 : ℕ) : ℝ) ^ K ≤ ρ ^ n * ((n + 1 : ℕ) : ℝ) ^ ⌈K⌉₊ :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
    _ = ((n + 1 : ℕ) : ℝ) ^ ⌈K⌉₊ * ρ ^ (n + 1) * ρ⁻¹ := by
        rw [pow_succ]; field_simp [hρ0.ne']

/-- **Theorem `thm:E_M_hyp`**: hyperbolic-cross trigonometric approximation error
`E_{hyp^M}(A^{r+s}_θ)_{A^s_η}` for `d ≥ 1`, `s ≥ 0`, and `r > (1/η - 1/θ)_+`. -/
theorem eBestTrigApprox_wiener_hypCross_asymp {d : ℕ} (hd : 1 ≤ d) {r s : ℝ} {θ η : ℝ≥0∞}
    (hθ : 0 < θ) (hη : 0 < η) (_hs : 0 ≤ s)
    (hr : max 0 (PaperLib.NormedSpace.invExponent η - PaperLib.NormedSpace.invExponent θ) < r) :
    let hEmb : HasWeightedEmbedding θ η ((r + s) - s) := by
      rw [hasWeightedEmbedding_iff, add_sub_cancel_right]
      by_cases hle : θ ≤ η
      · exact Or.inl ⟨hle, le_trans (le_max_left _ _) hr.le⟩
      · exact Or.inr ⟨lt_of_not_ge hle, lt_of_le_of_lt (le_max_right _ _) hr⟩
    AsympEq
      (fun M ↦ (eBestTrigApprox (embedSpace d hθ hη hEmb) (trigToWiener d s hη)
        (hypCross d M : Set (Fin d → ℤ))).toReal)
      (fun M ↦ if θ ≤ η then (2 : ℝ) ^ (-(M : ℝ) * r)
        else (2 : ℝ) ^ (-(M : ℝ) * (r - PaperLib.NormedSpace.invExponent η +
          PaperLib.NormedSpace.invExponent θ)) *
          (M : ℝ) ^ ((PaperLib.NormedSpace.invExponent η - PaperLib.NormedSpace.invExponent θ) *
            ((d - 1 : ℕ) : ℝ))) := by
  intro hEmb
  have hEmb0 : HasWeightedEmbedding θ η (r - 0) := by
    convert hEmb using 1; ring
  simp_rw [eBestTrigApprox_wiener_shift_eq hθ hη hEmb hEmb0, eLpNorm_wiener_tail_eq hθ hη hEmb0]
  have hr_pos : 0 < r := lt_of_le_of_lt (le_max_left _ _) hr
  by_cases hθη : θ ≤ η
  · simp only [hθη, ↓reduceIte]
    rw [asympEq_iff]
    refine ⟨(asympLe_iff _ _).mpr ⟨(2 : ℝ) ^ (d * r), by positivity, 1, fun M _ ↦ ?_⟩,
      (asympLe_iff _ _).mpr ⟨(2 : ℝ) ^ r, by positivity, 1, fun M _ ↦ ?_⟩⟩
    · refine ENNReal.toReal_le_of_le_ofReal (by positivity) (iSup_le fun f ↦ ?_)
      simp_rw [Real.rpow_zero, one_mul]
      refine eLpNorm_tail_le_of_le hθ hη hθη (hypCross d M) f.1 f.2 (by positivity) fun k hk ↦ ?_
      obtain ⟨j, hj, hkj⟩ := mem_hypLayer_of_notMem_hypCross hk
      have hwk : (2 : ℝ) ^ (M : ℝ) / (2 : ℝ) ^ d ≤ omegaWeight k := by
        have h2 : (2 : ℝ) ^ (M : ℝ) ≤ (2 : ℝ) ^ j := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le one_le_two (by exact_mod_cast (by omega : M ≤ j))
        exact le_trans (div_le_div_of_nonneg_right h2 (by positivity))
          (omegaWeight_mem_hypLayer hkj).1
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) hwk (by linarith)).trans_eq ?_
      rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast 2 d,
        ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two, ← Real.rpow_sub two_pos,
        ← Real.rpow_add two_pos]
      congr 1; ring
    · have hS_pos : 0 < (hypLayer d (M + 1)).card := by
        rw [card_hypLayer, layerCard_def]; exact mul_pos (by positivity) (Nat.choose_pos (by omega))
      obtain ⟨k0, hk0⟩ := Finset.card_pos.mp hS_pos
      have hk0_not : k0 ∉ hypCross d M :=
        Finset.disjoint_left.mp (hypLayer_disjoint_hypCross (le_refl (M + 1))) hk0
      have hpow_ge : (2 : ℝ) ^ (-r) * (2 : ℝ) ^ (-(M : ℝ) * r) ≤ omegaWeight k0 ^ (-r) := by
        refine le_trans ?_ (Real.rpow_le_rpow_of_nonpos (omegaWeight_pos k0)
          (omegaWeight_mem_hypLayer hk0).2 (by linarith))
        rw [← Real.rpow_natCast 2 (M + 1), ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
        exact le_of_eq (congrArg ((2 : ℝ) ^ ·) (by push_cast; ring))
      have hsup_ge : ENNReal.ofReal (omegaWeight k0 ^ (-r)) ≤
          ⨆ f : {f : WeightedWienerSpace d r θ // ‖f‖ ≤ 1},
            eLpNorm (fun k : Fin d → ℤ ↦ if k ∈ hypCross d M then 0 else
              omegaWeight k ^ (0 : ℝ) * ‖UnitAddTorus.mFourierCoeff f.1.toLpOne k‖)
              η Measure.count := by
        refine le_iSup_of_le
          ⟨foolingFn d r hθ {k0}, norm_foolingFn_le r hθ (Finset.singleton_nonempty k0)⟩ ?_
        have hle_pt : ∀ k : Fin d → ℤ,
            ‖if k = k0 then omegaWeight k0 ^ (-r) else 0‖ ≤
              ‖if k ∈ hypCross d M then 0 else omegaWeight k ^ (0 : ℝ) *
                ‖UnitAddTorus.mFourierCoeff (foolingFn d r hθ {k0}).toLpOne k‖‖ := fun k ↦ by
          by_cases hk : k = k0
          · subst hk
            simp [hk0_not, foolingFn_coeff,
              Real.norm_of_nonneg (Real.rpow_nonneg (omegaWeight_nonneg k) _)]
          · simp [hk]
        refine le_trans ?_ (eLpNorm_mono (measurable_of_countable _).aestronglyMeasurable hle_pt)
        rcases eq_or_ne η ⊤ with rfl | hηtop
        · rw [eLpNorm_exponent_top, eLpNormEssSup_count]
          · exact le_iSup_of_le k0 (by
              simp [Real.eNorm_eq_ofReal_abs,
                abs_of_nonneg (Real.rpow_nonneg (omegaWeight_nonneg k0) _)])
          · exact (measurable_of_countable _).aestronglyMeasurable
        · have hηt : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hηtop
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hη.ne' hηtop
            (measurable_of_countable _).aestronglyMeasurable, lintegral_count,
            tsum_eq_single k0 fun k hk ↦ by simp [hk, ENNReal.zero_rpow_of_pos hηt]]
          simp only [↓reduceIte, Real.eNorm_eq_ofReal_abs,
            abs_of_nonneg (Real.rpow_nonneg (omegaWeight_nonneg k0) _)]
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hηt.ne', ENNReal.rpow_one]
      have hne_top : (⨆ f : {f : WeightedWienerSpace d r θ // ‖f‖ ≤ 1},
          eLpNorm (fun k : Fin d → ℤ ↦ if k ∈ hypCross d M then 0 else
            omegaWeight k ^ (0 : ℝ) * ‖UnitAddTorus.mFourierCoeff f.1.toLpOne k‖)
            η Measure.count) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iSup_le fun f ↦ by
        simp_rw [Real.rpow_zero, one_mul]
        exact eLpNorm_tail_le_of_le hθ hη hθη (hypCross d M) f.1 f.2 zero_le_one fun k _ ↦
          Real.rpow_le_rpow_of_nonpos zero_lt_one (one_le_omegaWeight k) (by linarith) |>.trans_eq
            (Real.one_rpow _))
      have hto : omegaWeight k0 ^ (-r) ≤ _ :=
        (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
          (by rwa [ENNReal.ofReal_toReal hne_top])
      calc (2 : ℝ) ^ (-(M : ℝ) * r) =
          (2 : ℝ) ^ r * ((2 : ℝ) ^ (-r) * (2 : ℝ) ^ (-(M : ℝ) * r)) := by
            rw [← mul_assoc, ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hpow_ge.trans hto) (by positivity)
  · simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h hθη)]
    have hηθ : η < θ := lt_of_not_ge hθη
    have hηtop : η ≠ ⊤ := hηθ.ne_top
    have hηt : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hηtop
    set α : ℝ := 1 / η.toReal - PaperLib.NormedSpace.invExponent θ
    have hα : 0 < α := by
      rw [sub_pos]; rcases eq_or_ne θ ⊤ with rfl | hθtop
      · rw [PaperLib.NormedSpace.invExponent_top]; positivity
      · rw [PaperLib.NormedSpace.invExponent_of_ne_top hθtop]
        exact one_div_lt_one_div_of_lt hηt (ENNReal.toReal_strict_mono hθtop hηθ)
    have hrα : α < r := by
      have hr2 := lt_of_le_of_lt (le_max_right _ _) hr
      rwa [PaperLib.NormedSpace.invExponent_of_ne_top hηtop] at hr2
    obtain ⟨c₁, c₂, hc₁, hc₂, hC⟩ := layerCard_asymp d hd
    set ρ : ℝ := (2 : ℝ) ^ (-(η.toReal * (r - α)))
    have hρ_pos : 0 < ρ := by positivity
    have hρ_lt : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
      (neg_neg_iff_pos.mpr (mul_pos hηt (sub_pos.mpr hrα)))
    set K : ℝ := η.toReal * α * ((d - 1 : ℕ) : ℝ)
    have hsum_geom : Summable (fun n : ℕ ↦ ρ ^ n * ((n + 1 : ℕ) : ℝ) ^ K) :=
      summable_geom_mul_rpow hρ_pos hρ_lt (by positivity)
    set S_geom : ℝ := ∑' n : ℕ, ρ ^ n * ((n + 1 : ℕ) : ℝ) ^ K
    have hS_geom : 0 < S_geom := lt_of_lt_of_le (by simp)
      (hsum_geom.le_tsum 0 (fun _ _ ↦ by positivity))
    set C_layer : ℝ := c₂ ^ (η.toReal * α) * (2 : ℝ) ^ (d * r * η.toReal)
    set C_up : ℝ := (C_layer * (2 : ℝ) ^ K * ρ * S_geom) ^ (1 / η.toReal)
    have hF_bound : ∀ M : ℕ, 1 ≤ M → ∀ f : WeightedWienerSpace d r θ, ‖f‖ ≤ 1 →
        ∀ F : Finset (Fin d → ℤ),
        eLpNorm (fun k : Fin d → ℤ ↦ if k ∈ F then
          (if k ∈ hypCross d M then 0 else ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖) else 0)
          η Measure.count ≤ ENNReal.ofReal (C_up *
            (2 : ℝ) ^ (-(M : ℝ) * (r - PaperLib.NormedSpace.invExponent η +
              PaperLib.NormedSpace.invExponent θ)) *
            (M : ℝ) ^ ((PaperLib.NormedSpace.invExponent η - PaperLib.NormedSpace.invExponent θ) *
              ((d - 1 : ℕ) : ℝ))) := by
      intro M hM f hf F
      let F' := F.filter (· ∉ hypCross d M)
      have heq_f : (fun k : Fin d → ℤ ↦ if k ∈ F then
          (if k ∈ hypCross d M then 0 else ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖) else 0) =
          fun k ↦ if k ∈ F' then ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖ else 0 :=
        funext fun k ↦ by
        by_cases hkF : k ∈ F <;> by_cases hkQ : k ∈ hypCross d M <;> simp [F', hkF, hkQ]
      rw [heq_f]
      let J := F'.sup (fun k ↦ UnitAddTorus.dyadicIndexNorm
        (Classical.choose (existsUnique_dyadicIntBox d k).exists))
      have hcov : F' ⊆ (Finset.Icc (M + 1) (max (M + 1) J)).biUnion (hypLayer d) := by
        intro k hk
        obtain ⟨j, hj1, hkj⟩ := mem_hypLayer_of_notMem_hypCross (Finset.mem_filter.mp hk).2
        have hj2 : j ≤ J := by
          rw [hypLayer_def, Finset.mem_biUnion] at hkj; obtain ⟨m, hm, hkm⟩ := hkj
          rw [← (Finset.mem_filter.mp hm).2, (existsUnique_dyadicIntBox d k).unique hkm
            (Classical.choose_spec (existsUnique_dyadicIntBox d k).exists)]
          exact Finset.le_sup (f := fun k ↦ UnitAddTorus.dyadicIndexNorm
            (Classical.choose (existsUnique_dyadicIntBox d k).exists)) hk
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, le_max_of_le_right hj2⟩, hkj⟩
      have hlayer_η (j : ℕ) (hj : 1 ≤ j) :
          ∑ k ∈ hypLayer d j, ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖ ^ η.toReal ≤
            C_layer * ρ ^ j * (j : ℝ) ^ K := by
        have hhold := eLpNorm_tail_holder_finset hθ hη hηθ hr_pos f hf (hypLayer d j)
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hη.ne' hηtop
          (measurable_of_countable _).aestronglyMeasurable, lintegral_count,
          tsum_eq_sum (s := hypLayer d j) fun k hk ↦ by
            simp [hk, ENNReal.zero_rpow_of_pos hηt]] at hhold
        have hfin : ∑ k ∈ hypLayer d j, ‖if k ∈ hypLayer d j then
            ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖ else 0‖ₑ ^ η.toReal =
            ENNReal.ofReal
              (∑ k ∈ hypLayer d j, ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖ ^ η.toReal) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
          exact Finset.sum_congr rfl fun k hk ↦ by
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), Real.eNorm_eq_ofReal_abs,
              abs_of_nonneg (norm_nonneg _), ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hηt.le]
        rw [hfin, ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
          (by positivity)] at hhold
        have hsum_nn : 0 ≤ ∑ k ∈ hypLayer d j, omegaWeight k ^ (-r / α) :=
          Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (omegaWeight_nonneg _) _
        have hreal := (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hsum_nn _)).mp hhold
        have hrpow := Real.rpow_le_rpow
          (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _)
          hreal hηt.le
        rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity), one_div_mul_cancel hηt.ne',
          Real.rpow_one, ← Real.rpow_mul hsum_nn] at hrpow
        have hsum_w : ∑ k ∈ hypLayer d j, omegaWeight k ^ (-r / α) ≤
            (c₂ * ((2 : ℝ) ^ j * (j : ℝ) ^ (d - 1))) *
              ((2 : ℝ) ^ (d * r / α) * (2 : ℝ) ^ (-(j : ℝ) * r / α)) := by
          have hterm_w : ∀ k ∈ hypLayer d j,
              omegaWeight k ^ (-r / α) ≤ (2 : ℝ) ^ (d * r / α) * (2 : ℝ) ^ (-(j : ℝ) * r / α) :=
            fun k hk ↦ by
            have hneg : -r / α ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hα.le
            have h1 := Real.rpow_le_rpow_of_nonpos (by positivity)
              (omegaWeight_mem_hypLayer hk).1 hneg
            refine h1.trans_eq ?_
            rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast 2 j,
              ← Real.rpow_natCast 2 d, ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two,
              ← Real.rpow_sub two_pos, ← Real.rpow_add two_pos]
            congr 1; ring
          calc ∑ k ∈ hypLayer d j, omegaWeight k ^ (-r / α)
              ≤ ∑ _k ∈ hypLayer d j, ((2 : ℝ) ^ (d * r / α) * (2 : ℝ) ^ (-(j : ℝ) * r / α)) :=
                Finset.sum_le_sum hterm_w
            _ = ((hypLayer d j).card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ _ := mul_le_mul_of_nonneg_right
                (by rw [card_hypLayer]; exact (hC j hj).2) (by positivity)
        have hα_mul : (1 / η.toReal - PaperLib.NormedSpace.invExponent θ) * η.toReal =
          η.toReal * α := by
          simp only [α]; ring
        rw [hα_mul] at hrpow
        refine hrpow.trans ((Real.rpow_le_rpow hsum_nn hsum_w
          (mul_nonneg hηt.le hα.le)).trans_eq ?_)
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow hc₂.le (by positivity), Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast 2 j, ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two,
          ← Real.rpow_mul zero_le_two,
          ← Real.rpow_natCast (j : ℝ) (d - 1), ← Real.rpow_mul (Nat.cast_nonneg j)]
        have hρj : ρ ^ j = (2 : ℝ) ^ (-(η.toReal * (r - α)) * (j : ℝ)) := by
          simp only [ρ]; rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
        have h2eq : (2 : ℝ) ^ ((j : ℝ) * (η.toReal * α)) *
            (2 : ℝ) ^ (-(j : ℝ) * r / α * (η.toReal * α)) =
            (2 : ℝ) ^ (-(η.toReal * (r - α)) * (j : ℝ)) := by
          rw [← Real.rpow_add two_pos]; congr 1; field_simp [hα.ne']; ring
        have hdeq : (2 : ℝ) ^ (d * r / α * (η.toReal * α)) = (2 : ℝ) ^ (d * r * η.toReal) := by
          congr 1; field_simp [hα.ne']
        have hKeq : ((d - 1 : ℕ) : ℝ) * (η.toReal * α) = K := by simp only [K]; ring
        rw [hdeq, hKeq, hρj]; simp only [C_layer]
        calc c₂ ^ (η.toReal * α) * ((2 : ℝ) ^ ((j : ℝ) * (η.toReal * α)) * (j : ℝ) ^ K) *
              ((2 : ℝ) ^ ((d : ℝ) * r * η.toReal) * (2 : ℝ) ^ (-(j : ℝ) * r / α * (η.toReal * α)))
            = (c₂ ^ (η.toReal * α) * (2 : ℝ) ^ ((d : ℝ) * r * η.toReal)) *
                ((2 : ℝ) ^ ((j : ℝ) * (η.toReal * α)) *
                  (2 : ℝ) ^ (-(j : ℝ) * r / α * (η.toReal * α))) * (j : ℝ) ^ K := by ring
          _ = _ := by rw [h2eq]
      have hbi : ∀ s : Finset ℕ,
          ∑ k ∈ s.biUnion (hypLayer d), ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖ ^ η.toReal ≤
            ∑ j ∈ s, ∑ k ∈ hypLayer d j, ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖ ^ η.toReal := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert ha, ← Finset.sdiff_union_self_eq_union,
            Finset.sum_union disjoint_sdiff_self_left]
          exact add_le_add
            (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ ↦ by positivity))
            ih
      have hsum_F' : ∑ k ∈ F', ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖ ^ η.toReal ≤
          C_layer * (2 : ℝ) ^ K * ρ * S_geom * ρ ^ M * (M : ℝ) ^ K := by
        have hIcc : Finset.Icc (M + 1) (max (M + 1) J) =
            Finset.Ico (M + 1) (max (M + 1) J + 1) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
        calc ∑ k ∈ F', ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖ ^ η.toReal
            ≤ ∑ k ∈ (Finset.Icc (M + 1) (max (M + 1) J)).biUnion (hypLayer d),
                ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖ ^ η.toReal :=
              Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ ↦ by positivity)
          _ ≤ ∑ j ∈ Finset.Icc (M + 1) (max (M + 1) J),
                ∑ k ∈ hypLayer d j, ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖ ^ η.toReal :=
              hbi _
          _ ≤ ∑ j ∈ Finset.Icc (M + 1) (max (M + 1) J), C_layer * ρ ^ j * (j : ℝ) ^ K :=
              Finset.sum_le_sum fun j hj ↦ hlayer_η j (by rw [Finset.mem_Icc] at hj; omega)
          _ = ∑ n ∈ Finset.range (max (M + 1) J - M),
                C_layer * ρ ^ (M + 1 + n) * ((M + 1 + n : ℕ) : ℝ) ^ K := by
              rw [hIcc, Finset.sum_Ico_eq_sum_range,
                show max (M + 1) J + 1 - (M + 1) = max (M + 1) J - M by omega]
          _ ≤ ∑ n ∈ Finset.range (max (M + 1) J - M),
                (C_layer * (2 : ℝ) ^ K * ρ * ρ ^ M * (M : ℝ) ^ K) *
                  (ρ ^ n * ((n + 1 : ℕ) : ℝ) ^ K) := by
              refine Finset.sum_le_sum fun n _ ↦ ?_
              have hMn : ((M + 1 + n : ℕ) : ℝ) ≤ 2 * (M : ℝ) * ((n + 1 : ℕ) : ℝ) := by
                have : (1 : ℝ) ≤ M := by exact_mod_cast hM
                push_cast; nlinarith
              have hpow := Real.rpow_le_rpow (by positivity) hMn (by positivity : 0 ≤ K)
              rw [Real.mul_rpow (by positivity) (by positivity),
                Real.mul_rpow (by positivity) (Nat.cast_nonneg M)] at hpow
              calc C_layer * ρ ^ (M + 1 + n) * ((M + 1 + n : ℕ) : ℝ) ^ K
                  ≤ C_layer * (ρ ^ M * ρ * ρ ^ n) *
                      ((2 : ℝ) ^ K * (M : ℝ) ^ K * ((n + 1 : ℕ) : ℝ) ^ K) := by
                    rw [show M + 1 + n = M + 1 + n from rfl, pow_add, pow_add, pow_one]
                    exact mul_le_mul_of_nonneg_left hpow (by positivity)
                _ = _ := by ring
          _ = (C_layer * (2 : ℝ) ^ K * ρ * ρ ^ M * (M : ℝ) ^ K) *
                ∑ n ∈ Finset.range (max (M + 1) J - M), ρ ^ n * ((n + 1 : ℕ) : ℝ) ^ K := by
              rw [← Finset.mul_sum]
          _ ≤ _ := by
              have hts := hsum_geom.sum_le_tsum
                (Finset.range (max (M + 1) J - M)) (fun _ _ ↦ by positivity)
              calc (C_layer * (2 : ℝ) ^ K * ρ * ρ ^ M * (M : ℝ) ^ K) *
                    ∑ n ∈ Finset.range (max (M + 1) J - M), ρ ^ n * ((n + 1 : ℕ) : ℝ) ^ K
                  ≤ (C_layer * (2 : ℝ) ^ K * ρ * ρ ^ M * (M : ℝ) ^ K) * S_geom :=
                    mul_le_mul_of_nonneg_left hts (by positivity)
                _ = _ := by ring
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hη.ne' hηtop
        (measurable_of_countable _).aestronglyMeasurable, lintegral_count,
        tsum_eq_sum (s := F') fun k hk ↦ by simp [hk, ENNReal.zero_rpow_of_pos hηt]]
      have hfin : ∑ k ∈ F', ‖if k ∈ F' then ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖ else 0‖ₑ ^
          η.toReal =
            ENNReal.ofReal (∑ k ∈ F', ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖ ^ η.toReal) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
        exact Finset.sum_congr rfl fun k hk ↦ by
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk h), Real.eNorm_eq_ofReal_abs,
            abs_of_nonneg (norm_nonneg _), ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hηt.le]
      rw [hfin, ENNReal.ofReal_rpow_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)
        (by positivity)]
      refine ENNReal.ofReal_le_ofReal
        ((Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
        hsum_F' (by positivity)).trans_eq ?_)
      have hsplit : (C_layer * (2 : ℝ) ^ K * ρ * S_geom * ρ ^ M * (M : ℝ) ^ K) ^ (1 / η.toReal) =
          (C_layer * (2 : ℝ) ^ K * ρ * S_geom) ^ (1 / η.toReal) *
            ((ρ ^ M) ^ (1 / η.toReal) * ((M : ℝ) ^ K) ^ (1 / η.toReal)) := by
        calc (C_layer * (2 : ℝ) ^ K * ρ * S_geom * ρ ^ M * (M : ℝ) ^ K) ^ (1 / η.toReal)
            = ((C_layer * (2 : ℝ) ^ K * ρ * S_geom) * (ρ ^ M * (M : ℝ) ^ K)) ^ (1 / η.toReal) := by
                ring_nf
          _ = (C_layer * (2 : ℝ) ^ K * ρ * S_geom) ^ (1 / η.toReal) *
                (ρ ^ M * (M : ℝ) ^ K) ^ (1 / η.toReal) :=
              Real.mul_rpow (by positivity) (by positivity)
          _ = _ := by congr 1; exact Real.mul_rpow (by positivity) (by positivity)
      rw [hsplit, ← Real.rpow_natCast ρ M, ← Real.rpow_mul hρ_pos.le,
        ← Real.rpow_mul (Nat.cast_nonneg M)]
      have hρ_eq : ρ ^ ((M : ℝ) * (1 / η.toReal)) =
          (2 : ℝ) ^ (-(M : ℝ) * (r - PaperLib.NormedSpace.invExponent η +
            PaperLib.NormedSpace.invExponent θ)) := by
        simp only [ρ]; rw [← Real.rpow_mul zero_le_two]; congr 1
        simp only [α, PaperLib.NormedSpace.invExponent_of_ne_top hηtop]; field_simp [hηt.ne']; ring
      have hK_eq : K * (1 / η.toReal) =
          (PaperLib.NormedSpace.invExponent η - PaperLib.NormedSpace.invExponent θ) * ((d -
            1 : ℕ) : ℝ) := by
        simp only [K, α, PaperLib.NormedSpace.invExponent_of_ne_top hηtop]; field_simp [hηt.ne']
      have hCup : (C_layer * (2 : ℝ) ^ K * ρ * S_geom) ^ (1 / η.toReal) = C_up := rfl
      rw [hCup, hρ_eq, hK_eq, ← mul_assoc]
    rw [asympEq_iff]
    refine ⟨(asympLe_iff _ _).mpr ⟨C_up, by positivity, 1, fun M hM ↦ ?_⟩,
      (asympLe_iff _ _).mpr ⟨(2 : ℝ) ^ r / c₁ ^ α, by positivity, 1, fun M hM ↦ ?_⟩⟩
    · refine ENNReal.toReal_le_of_le_ofReal (by positivity) (iSup_le fun f ↦ ?_)
      simp_rw [Real.rpow_zero, one_mul]
      rw [eLpNorm_count_eq_iSup_finset _ (fun _ ↦ by split_ifs <;> positivity) hη]
      refine iSup_le fun F ↦ (le_of_eq (congrArg (fun u ↦ eLpNorm u η Measure.count)
        (funext fun k ↦ ?_))).trans ((hF_bound M hM f.1 f.2 F).trans_eq (congrArg ENNReal.ofReal
        (by ring)))
      by_cases hk : k ∈ F <;> simp only [hk, ↓reduceIte]
    · let S : Finset (Fin d → ℤ) := hypLayer d (M + 1)
      have hS_card : S.card = layerCard d (M + 1) := card_hypLayer d (M + 1)
      have hS_ne : S.Nonempty := Finset.card_pos.mp (by
        rw [hS_card, layerCard_def]; exact mul_pos (by positivity) (Nat.choose_pos (by omega)))
      have hS_card_ge : c₁ * ((2 : ℝ) ^ M * (M : ℝ) ^ (d - 1)) ≤ (S.card : ℝ) := by
        rw [hS_card]
        have h1 := (hC (M + 1) (by omega)).1
        have h2 : (2 : ℝ) ^ M * (M : ℝ) ^ (d - 1) ≤
            (2 : ℝ) ^ (M + 1) * ((M + 1 : ℕ) : ℝ) ^ (d - 1) :=
          mul_le_mul (by norm_cast; exact Nat.pow_le_pow_right (by omega) (by omega))
            (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _)
            (by positivity) (by positivity)
        linarith [mul_le_mul_of_nonneg_left h2 hc₁.le]
      have hge := eLpNorm_foolingFn_ge hr_pos.le hθ hη hηtop hS_ne
        (hypLayer_disjoint_hypCross (le_refl (M + 1))) (by positivity : 0 < (2 : ℝ) ^ (M + 1 : ℕ))
        (fun k hk ↦ (omegaWeight_mem_hypLayer hk).2)
      have hne_top : (⨆ f : {f : WeightedWienerSpace d r θ // ‖f‖ ≤ 1},
          eLpNorm (fun k : Fin d → ℤ ↦ if k ∈ hypCross d M then 0 else
            omegaWeight k ^ (0 : ℝ) * ‖UnitAddTorus.mFourierCoeff f.1.toLpOne k‖)
            η Measure.count) ≠ ⊤ :=
        ne_top_of_le_ne_top
          (ENNReal.ofReal_ne_top (r :=
            C_up * (2 : ℝ) ^ (-(M : ℝ) * (r - PaperLib.NormedSpace.invExponent η +
            PaperLib.NormedSpace.invExponent θ)) * (M : ℝ) ^ ((PaperLib.NormedSpace.invExponent η -
            PaperLib.NormedSpace.invExponent θ) * ((d - 1 : ℕ) : ℝ))))
          (iSup_le fun f ↦ by
            simp_rw [Real.rpow_zero, one_mul]
            rw [eLpNorm_count_eq_iSup_finset _ (fun _ ↦ by split_ifs <;> positivity) hη]
            refine iSup_le fun F ↦ (le_of_eq (congrArg (fun u ↦ eLpNorm u η Measure.count)
              (funext fun k ↦ ?_))).trans (hF_bound M hM f.1 f.2 F)
            by_cases hk : k ∈ F <;> simp only [hk, ↓reduceIte])
      have hto : ((2 : ℝ) ^ (M + 1 : ℕ)) ^ (-r) * (S.card : ℝ) ^ α ≤
          (⨆ f : {f : WeightedWienerSpace d r θ // ‖f‖ ≤ 1},
            eLpNorm (fun k : Fin d → ℤ ↦ if k ∈ hypCross d M then 0 else
              omegaWeight k ^ (0 : ℝ) * ‖UnitAddTorus.mFourierCoeff f.1.toLpOne k‖)
              η Measure.count).toReal := by
        rw [← ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hne_top]
        exact (le_iSup_of_le ⟨foolingFn d r hθ S, norm_foolingFn_le r hθ hS_ne⟩ hge)
      have hpow_low : (2 : ℝ) ^ (-r) * c₁ ^ α *
          ((2 : ℝ) ^ (-(M : ℝ) * (r - PaperLib.NormedSpace.invExponent η +
            PaperLib.NormedSpace.invExponent θ)) *
          (M : ℝ) ^ ((PaperLib.NormedSpace.invExponent η -
            PaperLib.NormedSpace.invExponent θ) * ((d - 1 : ℕ) : ℝ))) ≤
          ((2 : ℝ) ^ (M + 1 : ℕ)) ^ (-r) * (S.card : ℝ) ^ α := by
        have hA : (2 : ℝ) ^ (-r) * (2 : ℝ) ^ (-(M : ℝ) * r) = ((2 : ℝ) ^ (M + 1 : ℕ)) ^ (-r) := by
          rw [← Real.rpow_natCast 2 (M + 1), ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
          congr 1; push_cast; ring
        have hB : c₁ ^ α * ((2 : ℝ) ^ ((M : ℝ) * α) * (M : ℝ) ^ (α * ((d - 1 : ℕ) : ℝ))) ≤
            (S.card : ℝ) ^ α := by
          have h1 := Real.rpow_le_rpow (by positivity) hS_card_ge hα.le
          refine le_trans ?_ h1
          rw [Real.mul_rpow hc₁.le (by positivity), Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_natCast 2 M, ← Real.rpow_mul zero_le_two,
            ← Real.rpow_natCast (M : ℝ) (d - 1), ← Real.rpow_mul (Nat.cast_nonneg M),
            show ((d - 1 : ℕ) : ℝ) * α = α * ((d - 1 : ℕ) : ℝ) by ring]
        have hC_eq : (2 : ℝ) ^ (-(M : ℝ) *
            (r - PaperLib.NormedSpace.invExponent η + PaperLib.NormedSpace.invExponent θ)) *
            (M : ℝ) ^ ((PaperLib.NormedSpace.invExponent η - PaperLib.NormedSpace.invExponent θ) *
              ((d - 1 : ℕ) : ℝ)) =
            (2 : ℝ) ^ (-(M : ℝ) * r) * ((2 : ℝ) ^ ((M : ℝ) * α) *
              (M : ℝ) ^ (α * ((d - 1 : ℕ) : ℝ))) := by
          have hα_eq : α =
            PaperLib.NormedSpace.invExponent η - PaperLib.NormedSpace.invExponent θ := by
            simp only [α, PaperLib.NormedSpace.invExponent_of_ne_top hηtop]
          rw [← mul_assoc, ← Real.rpow_add two_pos, hα_eq]; congr 2; ring
        rw [hC_eq]
        calc (2 : ℝ) ^ (-r) * c₁ ^ α * _ = ((2 : ℝ) ^ (-r) * (2 : ℝ) ^ (-(M : ℝ) * r)) *
              (c₁ ^ α * ((2 : ℝ) ^ ((M : ℝ) * α) * (M : ℝ) ^ (α * ((d - 1 : ℕ) : ℝ)))) := by ring
          _ ≤ _ := mul_le_mul hA.le hB (by positivity) (by positivity)
      calc _ = ((2 : ℝ) ^ r / c₁ ^ α) * ((2 : ℝ) ^ (-r) * c₁ ^ α * _) := by
            rw [← mul_assoc]
            have hpow_eq : ((2 : ℝ) ^ r / c₁ ^ α) * ((2 : ℝ) ^ (-r) * c₁ ^ α) = 1 := by
              field_simp [(Real.rpow_pos_of_pos hc₁ α).ne']
              rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
            rw [← mul_assoc, hpow_eq, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hpow_low.trans hto) (by positivity)

/-! ### 4. Proposition `prop:E_M/L_q`: Cubic `L_∞` Approximation via Shifted de la Vallée Poussin -/

private noncomputable def fejer1D (N : ℕ) (t : UnitAddCircle) : ℂ :=
  (((N : ℝ)⁻¹ * ‖∑ j ∈ Finset.range N, (_root_.fourier (T := (1 : ℝ)) (j : ℤ) t : ℂ)‖ ^ 2 : ℝ) : ℂ)

private theorem fejer1D_nonneg (N : ℕ) (t : UnitAddCircle) : 0 ≤ (fejer1D N t).re := by
  simp only [fejer1D, Complex.ofReal_re]; positivity

private theorem norm_fejer1D (N : ℕ) (t : UnitAddCircle) : ‖fejer1D N t‖ = (fejer1D N t).re := by
  simp only [fejer1D, Complex.norm_real, Complex.ofReal_re,
    Real.norm_of_nonneg (by positivity : 0 ≤ (N : ℝ)⁻¹ *
      ‖∑ j ∈ Finset.range N, (_root_.fourier (T := (1 : ℝ)) (j : ℤ) t : ℂ)‖ ^ 2)]

private theorem fejer1D_eq_double_sum (N : ℕ) (t : UnitAddCircle) :
    fejer1D N t = (N : ℂ)⁻¹ * ∑ j ∈ Finset.range N, ∑ j' ∈ Finset.range N,
      (_root_.fourier (T := (1 : ℝ)) ((j : ℤ) - j') t : ℂ) := by
  simp only [fejer1D, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_natCast, Complex.ofReal_pow]
  congr 1
  rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
    map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
  rw [mul_comm, ← _root_.fourier_neg, ← _root_.fourier_add, sub_eq_add_neg]

private theorem integral_fourier_unitAddCircle (n : ℤ) :
    ∫ t : UnitAddCircle, (_root_.fourier (T := (1 : ℝ)) n t : ℂ) = if n = 0 then 1 else 0 := by
  have hp := (MeasureTheory.volume_preserving_funUnique (Fin 1) UnitAddCircle).integral_comp'
    (g := fun t : UnitAddCircle ↦ (_root_.fourier (T := (1 : ℝ)) n t : ℂ))
  have hm : (fun x : Fin 1 → UnitAddCircle ↦
      (_root_.fourier (T := (1 : ℝ)) n (MeasurableEquiv.funUnique (Fin 1) UnitAddCircle x) : ℂ)) =
      UnitAddTorus.mFourier (fun _ : Fin 1 ↦ n) := funext fun x ↦ by
    simp [UnitAddTorus.mFourier]
  have h1 : ∫ x : UnitAddTorus (Fin 1), UnitAddTorus.mFourier (fun _ : Fin 1 ↦ n) x =
      ∫ t : UnitAddCircle, (_root_.fourier (T := (1 : ℝ)) n t : ℂ) := by
    rw [← hp, ← hm]; rfl
  rw [← h1, TauCeti.UnitAddTorus.integral_mFourier (d := Fin 1) (fun _ ↦ n)]
  by_cases hn : n = 0
  · subst hn
    have h0 : (fun _ : Fin 1 ↦ (0 : ℤ)) = 0 := by ext; rfl
    simp [h0]
  · have hne : (fun _ : Fin 1 ↦ n) ≠ 0 := fun h ↦ hn (congrFun h 0)
    simp [hn, hne]

private theorem continuous_fejer1D (N : ℕ) : Continuous (fejer1D N) := by
  change Continuous (fun t : UnitAddCircle ↦
    (((N : ℝ)⁻¹ * ‖∑ j ∈ Finset.range N,
      (_root_.fourier (T := (1 : ℝ)) (j : ℤ) t : ℂ)‖ ^ 2 : ℝ) : ℂ))
  have hf (j : ℕ) :
      Continuous (fun t : UnitAddCircle ↦ (_root_.fourier (T := (1 : ℝ)) (j : ℤ) t : ℂ)) :=
    ContinuousMap.continuous (_root_.fourier (T := (1 : ℝ)) (j : ℤ))
  exact Complex.continuous_ofReal.comp
    (continuous_const.mul ((continuous_finsetSum _ fun j _ ↦ hf j).norm.pow 2))

private theorem star_fejer1D (N : ℕ) (t : UnitAddCircle) : star (fejer1D N t) = fejer1D N t := by
  simp only [fejer1D, Complex.star_def, Complex.conj_ofReal]

private theorem integral_fourier_mul_fejer1D (N : ℕ) (m : ℤ) :
    ∫ t : UnitAddCircle, (_root_.fourier (T := (1 : ℝ)) m t : ℂ) * fejer1D N t =
      (N : ℂ)⁻¹ * ∑ j ∈ Finset.range N, ∑ j' ∈ Finset.range N,
        (if m + (j : ℤ) - j' = 0 then (1 : ℂ) else 0) := by
  have hfun : (fun t : UnitAddCircle ↦ (_root_.fourier (T := (1 : ℝ)) m t : ℂ) * fejer1D N t) =
      fun t ↦ (N : ℂ)⁻¹ * ∑ j ∈ Finset.range N, ∑ j' ∈ Finset.range N,
        (_root_.fourier (T := (1 : ℝ)) (m + ((j : ℤ) - j')) t : ℂ) := funext fun t ↦ by
    rw [fejer1D_eq_double_sum, mul_left_comm, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j' _ ↦ ?_
    rw [← _root_.fourier_add]
  rw [hfun, integral_const_mul]
  congr 1
  have hint (k : ℤ) :
      Integrable (fun t : UnitAddCircle ↦ (_root_.fourier (T := (1 : ℝ)) k t : ℂ)) :=
    (ContinuousMap.continuous (_root_.fourier (T := (1 : ℝ)) k)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_j (j : ℕ) : Integrable (fun t : UnitAddCircle ↦
      ∑ j' ∈ Finset.range N, (_root_.fourier (T := (1 : ℝ)) (m + ((j : ℤ) - j')) t : ℂ)) := by
    induction Finset.range N using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hfun_ins : (fun t : UnitAddCircle ↦
          ∑ j' ∈ insert a s, (_root_.fourier (T := (1 : ℝ)) (m + ((j : ℤ) - j')) t : ℂ)) =
          (fun t ↦ (_root_.fourier (T := (1 : ℝ)) (m + ((j : ℤ) - a)) t : ℂ)) +
            (fun t ↦ ∑ j' ∈ s, (_root_.fourier (T := (1 : ℝ)) (m + ((j : ℤ) - j')) t : ℂ)) :=
        funext fun t ↦ by simp [Finset.sum_insert ha]
      rw [hfun_ins]
      exact (hint (m + ((j : ℤ) - a))).add ih
  rw [integral_finsetSum _ fun j _ ↦ hint_j j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum _ fun j' _ ↦ hint _]
  refine Finset.sum_congr rfl fun j' _ ↦ ?_
  rw [integral_fourier_unitAddCircle (m + ((j : ℤ) - j')), add_sub_assoc]

private theorem integral_fejer1D {N : ℕ} (hN : 0 < N) :
    ∫ t : UnitAddCircle, fejer1D N t = 1 := by
  have h := integral_fourier_mul_fejer1D N 0
  simp only [_root_.fourier_zero, one_mul, zero_add] at h
  rw [h]
  have hsum : ∑ j ∈ Finset.range N, ∑ j' ∈ Finset.range N,
      (if (j : ℤ) - j' = 0 then (1 : ℂ) else 0) = N := by
    have hinner (j : ℕ) (hj : j ∈ Finset.range N) :
        ∑ j' ∈ Finset.range N, (if (j : ℤ) - j' = 0 then (1 : ℂ) else 0) = 1 := by
      have hcongr : ∑ j' ∈ Finset.range N, (if (j : ℤ) - j' = 0 then (1 : ℂ) else 0) =
          ∑ j' ∈ Finset.range N, (if j' = j then (1 : ℂ) else 0) :=
        Finset.sum_congr rfl fun j' _ ↦ by
          by_cases hjj : (j : ℤ) - j' = 0
          · have : j' = j := by omega
            simp [this]
          · have : j' ≠ j := by omega
            simp [this, hjj]
      rw [hcongr, Finset.sum_ite_eq', ite_eq_left_iff.mpr fun hc ↦ absurd hj hc]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [hsum, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')]

private theorem integral_norm_fejer1D {N : ℕ} (hN : 0 < N) :
    ∫ t : UnitAddCircle, ‖fejer1D N t‖ = 1 := by
  simp_rw [norm_fejer1D]
  have hint : Integrable (fejer1D N) :=
    (continuous_fejer1D N).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hre : ∫ t : UnitAddCircle, (fejer1D N t).re = (∫ t : UnitAddCircle, fejer1D N t).re := by
    simpa [RCLike.re_to_complex] using integral_re hint
  exact hre.trans (by rw [integral_fejer1D hN, Complex.one_re])

private theorem double_sum_shift_eq {N : ℕ} {m : ℤ} (hm : m.natAbs ≤ N) :
    ∑ j ∈ Finset.range N, ∑ j' ∈ Finset.range N, (if m + (j : ℤ) - j' = 0 then (1 : ℂ) else 0) =
      ((N - m.natAbs : ℕ) : ℂ) := by
  rw [Finset.sum_comm]
  have hinner (j' : ℕ) : ∑ j ∈ Finset.range N, (if m + (j : ℤ) - j' = 0 then (1 : ℂ) else 0) =
      if m ≤ (j' : ℤ) ∧ (j' : ℤ) < (N : ℤ) + m then 1 else 0 := by
    by_cases hcond : m ≤ (j' : ℤ) ∧ (j' : ℤ) < (N : ℤ) + m
    · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hcond hc]
      obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = (j' : ℤ) - m := ⟨((j' : ℤ) - m).toNat, by omega⟩
      have hkN : k ∈ Finset.range N := Finset.mem_range.mpr (by omega)
      have hcongr : ∑ j ∈ Finset.range N, (if m + (j : ℤ) - j' = 0 then (1 : ℂ) else 0) =
          ∑ j ∈ Finset.range N, (if j = k then (1 : ℂ) else 0) :=
        Finset.sum_congr rfl fun j _ ↦ by
          by_cases hj : m + (j : ℤ) - j' = 0
          · have hjk : j = k := by omega
            subst hjk; simp [hj]
          · have hjk : j ≠ k := by omega
            simp [hj, hjk]
      rw [hcongr, Finset.sum_ite_eq', ite_eq_left_iff.mpr fun hc ↦ absurd hkN hc]
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hcond]
      exact Finset.sum_eq_zero fun j hj ↦ by
        rw [Finset.mem_range] at hj
        exact ite_eq_right_iff.mpr fun h ↦ by omega
  rw [Finset.sum_congr rfl fun j' _ ↦ hinner j']
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  rcases le_or_gt 0 m with hm0 | hm0
  · have hfilt : (Finset.range N).filter (fun j' : ℕ ↦ m ≤ (j' : ℤ) ∧ (j' : ℤ) < (N : ℤ) + m) =
        Finset.Ico m.natAbs N := by
      ext j'; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hfilt, Nat.card_Ico]
  · have hfilt : (Finset.range N).filter (fun j' : ℕ ↦ m ≤ (j' : ℤ) ∧ (j' : ℤ) < (N : ℤ) + m) =
        Finset.range (N - m.natAbs) := by
      ext j'; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt, Finset.card_range]

private noncomputable def shiftedVP1D (M : ℕ) (t : UnitAddCircle) : ℂ :=
  (_root_.fourier (T := (1 : ℝ)) (3 * M + 1 : ℤ) t : ℂ) * (2 * fejer1D (2 * M) t - fejer1D M t)

private theorem continuous_shiftedVP1D (M : ℕ) : Continuous (shiftedVP1D M) := by
  change Continuous (fun t : UnitAddCircle ↦
    (_root_.fourier (T := (1 : ℝ)) (3 * M + 1 : ℤ) t : ℂ) * (2 * fejer1D (2 * M) t - fejer1D M t))
  exact (ContinuousMap.continuous (_root_.fourier (T := (1 : ℝ)) (3 * M + 1 : ℤ))).mul
    ((continuous_const.mul (continuous_fejer1D (2 * M))).sub (continuous_fejer1D M))

private theorem integral_norm_shiftedVP1D_le {M : ℕ} (hM : 1 ≤ M) :
    ∫ t : UnitAddCircle, ‖shiftedVP1D M t‖ ≤ 3 := by
  have hint1 : Integrable (fun t : UnitAddCircle ↦ 2 * ‖fejer1D (2 * M) t‖) :=
    ((continuous_const.mul (continuous_fejer1D (2 * M)).norm)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun t : UnitAddCircle ↦ ‖fejer1D M t‖) :=
    (continuous_fejer1D M).norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hintL : Integrable (fun t : UnitAddCircle ↦ ‖shiftedVP1D M t‖) :=
    (continuous_shiftedVP1D M).norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc ∫ t : UnitAddCircle, ‖shiftedVP1D M t‖
      ≤ ∫ t : UnitAddCircle, (2 * ‖fejer1D (2 * M) t‖ + ‖fejer1D M t‖) := by
        refine integral_mono hintL (hint1.add hint2) fun t ↦ ?_
        dsimp only [shiftedVP1D]
        rw [norm_mul, _root_.fourier_apply, Circle.norm_coe, one_mul]
        exact (norm_sub_le _ _).trans (add_le_add (by rw [norm_mul]; norm_num) le_rfl)
    _ = 2 * (∫ t : UnitAddCircle, ‖fejer1D (2 * M) t‖) + ∫ t : UnitAddCircle, ‖fejer1D M t‖ := by
        rw [integral_add hint1 hint2, integral_const_mul]
    _ = 3 := by
        rw [integral_norm_fejer1D (by omega), integral_norm_fejer1D hM]; norm_num

private theorem star_fourier_coe (n : ℤ) (t : UnitAddCircle) :
    star (_root_.fourier (T := (1 : ℝ)) n t : ℂ) = (_root_.fourier (T := (1 : ℝ)) (-n) t : ℂ) := by
  rw [Complex.star_def, ← _root_.fourier_neg]

private theorem integral_fourier_mul_star_shiftedVP1D_of_le {M : ℕ} (_hM : 1 ≤ M) {n : ℤ}
    (hn : n ≤ M) :
    ∫ t : UnitAddCircle, (_root_.fourier (T := (1 : ℝ)) n t : ℂ) * star (shiftedVP1D M t) = 0 := by
  have hfun : (fun t : UnitAddCircle ↦
      (_root_.fourier (T := (1 : ℝ)) n t : ℂ) * star (shiftedVP1D M t)) =
      fun t ↦ 2 * ((_root_.fourier (T := (1 : ℝ))
          (n - (3 * M + 1 : ℤ)) t : ℂ) * fejer1D (2 * M) t) -
        (_root_.fourier (T := (1 : ℝ)) (n - (3 * M + 1 : ℤ)) t : ℂ) * fejer1D M t :=
    funext fun t ↦ by
    dsimp only [shiftedVP1D]
    rw [star_mul, star_sub, star_mul, show star (2 : ℂ) = 2 by norm_num,
      star_fejer1D, star_fejer1D, star_fourier_coe]
    have hmul : (_root_.fourier (T := (1 : ℝ)) n t : ℂ) *
        (_root_.fourier (T := (1 : ℝ)) (-(3 * M + 1 : ℤ)) t : ℂ) =
        (_root_.fourier (T := (1 : ℝ)) (n - (3 * M + 1 : ℤ)) t : ℂ) := by
      rw [← _root_.fourier_add, sub_eq_add_neg]
    calc (_root_.fourier (T := (1 : ℝ)) n t : ℂ) *
          ((fejer1D (2 * M) t * 2 - fejer1D M t) *
            (_root_.fourier (T := (1 : ℝ)) (-(3 * M + 1 : ℤ)) t : ℂ))
        = 2 * (((_root_.fourier (T := (1 : ℝ)) n t : ℂ) *
            (_root_.fourier (T := (1 : ℝ)) (-(3 * M + 1 : ℤ)) t : ℂ)) * fejer1D (2 * M) t) -
          ((_root_.fourier (T := (1 : ℝ)) n t : ℂ) *
            (_root_.fourier (T := (1 : ℝ)) (-(3 * M + 1 : ℤ)) t : ℂ)) * fejer1D M t := by ring
      _ = _ := by rw [hmul]
  have hintA : Integrable (fun t : UnitAddCircle ↦
      2 * ((_root_.fourier (T := (1 : ℝ)) (n - (3 * M + 1 : ℤ)) t : ℂ) * fejer1D (2 * M) t)) :=
    (continuous_const.mul ((ContinuousMap.continuous
      (_root_.fourier (T := (1 : ℝ)) (n - (3 * M + 1 : ℤ)))).mul
      (continuous_fejer1D (2 * M)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hintB : Integrable (fun t : UnitAddCircle ↦
      (_root_.fourier (T := (1 : ℝ)) (n - (3 * M + 1 : ℤ)) t : ℂ) * fejer1D M t) :=
    ((ContinuousMap.continuous (_root_.fourier (T := (1 : ℝ)) (n - (3 * M + 1 : ℤ)))).mul
      (continuous_fejer1D M)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hfun, integral_sub hintA hintB, integral_const_mul, integral_fourier_mul_fejer1D,
    integral_fourier_mul_fejer1D]
  have hz1 : ∑ j ∈ Finset.range (2 * M), ∑ j' ∈ Finset.range (2 * M),
      (if (n - (3 * M + 1 : ℤ)) + (j : ℤ) - j' = 0 then (1 : ℂ) else 0) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun j' hj' ↦ by
      rw [Finset.mem_range] at hj hj'; exact ite_eq_right_iff.mpr fun h ↦ by omega
  have hz2 : ∑ j ∈ Finset.range M, ∑ j' ∈ Finset.range M,
      (if (n - (3 * M + 1 : ℤ)) + (j : ℤ) - j' = 0 then (1 : ℂ) else 0) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun j' hj' ↦ by
      rw [Finset.mem_range] at hj hj'; exact ite_eq_right_iff.mpr fun h ↦ by omega
  rw [hz1, hz2]; simp

private theorem integral_fourier_mul_star_shiftedVP1D_eq_one {M : ℕ} (hM : 1 ≤ M) {l : ℤ}
    (hl1 : (2 * M + 1 : ℤ) ≤ l) (hl2 : l ≤ 4 * M + 1) :
    ∫ t : UnitAddCircle, (_root_.fourier (T := (1 : ℝ)) l t : ℂ) * star (shiftedVP1D M t) = 1 := by
  have hfun : (fun t : UnitAddCircle ↦
      (_root_.fourier (T := (1 : ℝ)) l t : ℂ) * star (shiftedVP1D M t)) =
      fun t ↦ 2 * ((_root_.fourier (T := (1 : ℝ))
          (l - (3 * M + 1 : ℤ)) t : ℂ) * fejer1D (2 * M) t) -
        (_root_.fourier (T := (1 : ℝ)) (l - (3 * M + 1 : ℤ)) t : ℂ) * fejer1D M t :=
    funext fun t ↦ by
    dsimp only [shiftedVP1D]
    rw [star_mul, star_sub, star_mul, show star (2 : ℂ) = 2 by norm_num,
      star_fejer1D, star_fejer1D, star_fourier_coe]
    have hmul : (_root_.fourier (T := (1 : ℝ)) l t : ℂ) *
        (_root_.fourier (T := (1 : ℝ)) (-(3 * M + 1 : ℤ)) t : ℂ) =
        (_root_.fourier (T := (1 : ℝ)) (l - (3 * M + 1 : ℤ)) t : ℂ) := by
      rw [← _root_.fourier_add, sub_eq_add_neg]
    calc (_root_.fourier (T := (1 : ℝ)) l t : ℂ) *
          ((fejer1D (2 * M) t * 2 - fejer1D M t) *
            (_root_.fourier (T := (1 : ℝ)) (-(3 * M + 1 : ℤ)) t : ℂ))
        = 2 * (((_root_.fourier (T := (1 : ℝ)) l t : ℂ) *
            (_root_.fourier (T := (1 : ℝ)) (-(3 * M + 1 : ℤ)) t : ℂ)) * fejer1D (2 * M) t) -
          ((_root_.fourier (T := (1 : ℝ)) l t : ℂ) *
            (_root_.fourier (T := (1 : ℝ)) (-(3 * M + 1 : ℤ)) t : ℂ)) * fejer1D M t := by ring
      _ = _ := by rw [hmul]
  have hintA : Integrable (fun t : UnitAddCircle ↦
      2 * ((_root_.fourier (T := (1 : ℝ)) (l - (3 * M + 1 : ℤ)) t : ℂ) * fejer1D (2 * M) t)) :=
    (continuous_const.mul ((ContinuousMap.continuous
      (_root_.fourier (T := (1 : ℝ)) (l - (3 * M + 1 : ℤ)))).mul
      (continuous_fejer1D (2 * M)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hintB : Integrable (fun t : UnitAddCircle ↦
      (_root_.fourier (T := (1 : ℝ)) (l - (3 * M + 1 : ℤ)) t : ℂ) * fejer1D M t) :=
    ((ContinuousMap.continuous (_root_.fourier (T := (1 : ℝ)) (l - (3 * M + 1 : ℤ)))).mul
      (continuous_fejer1D M)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hfun, integral_sub hintA hintB, integral_const_mul, integral_fourier_mul_fejer1D,
    integral_fourier_mul_fejer1D]
  have hm_le : (l - (3 * M + 1 : ℤ)).natAbs ≤ M := by omega
  rw [double_sum_shift_eq (hm_le.trans (by omega)), double_sum_shift_eq hm_le,
    Nat.cast_sub (hm_le.trans (by omega)), Nat.cast_sub hm_le]
  have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast; field_simp [hM0]; ring

/-- **Proposition `prop:E_M/L_q`**: cubic `L_∞` trigonometric approximation error
`E_{[-M, M]^d}(A^r_θ)_{L_∞}` for `d ≥ 1`, `0 < θ ≤ ∞`, and `r > (1 - 1/θ)_+`. -/
theorem eBestTrigCubeApproxLinfty_wiener_asymp {d : ℕ} (hd : 1 ≤ d) {r : ℝ} {θ : ℝ≥0∞}
    (hθ : 0 < θ) (hr : max 0 (1 - PaperLib.NormedSpace.invExponent θ) < r) :
    let hEmb : HasWeightedEmbedding θ 1 r :=
      hasWeightedEmbedding_one_of_posPart_lt (by simpa [posPart_def, max_comm] using hr)
    AsympEq
      (fun M ↦ (PaperLib.UnitAddTorus.eBestTrigCubeApproxLinfty (toCont d r hθ hEmb) M).toReal)
      (fun M ↦ if θ ≤ 1 then (M : ℝ) ^ (-r)
        else (M : ℝ) ^ (-(r - 1 + PaperLib.NormedSpace.invExponent θ))) := by
  intro hEmb
  have hEmb_em : HasWeightedEmbedding θ 1 ((r + 0) - 0) := by simpa using hEmb
  have hEmb0 : HasWeightedEmbedding θ 1 (r - 0) := by simpa using hEmb
  have hEmb_zero : HasWeightedEmbedding 1 1 0 := by
    rw [hasWeightedEmbedding_iff]; exact Or.inl ⟨le_rfl, le_rfl⟩
  have hr_pos : 0 < r := lt_of_le_of_lt (le_max_left _ _) hr
  have hinv1 : PaperLib.NormedSpace.invExponent (1 : ℝ≥0∞) = 1 := by
    rw [PaperLib.NormedSpace.invExponent_of_ne_top ENNReal.one_ne_top, ENNReal.toReal_one,
      one_div_one]
  have hupper : ∀ M : ℕ, PaperLib.UnitAddTorus.eBestTrigCubeApproxLinfty (toCont d r hθ hEmb) M ≤
      eBestTrigApprox (embedSpace d hθ zero_lt_one hEmb0) (trigToWiener d 0 zero_lt_one)
        (PaperLib.UnitAddTorus.cubeFinset d M : Set (Fin d → ℤ)) := fun M ↦ by
    rw [PaperLib.UnitAddTorus.eBestTrigCubeApproxLinfty_def, eBestTrigApprox_def]
    refine iSup_le fun f ↦ le_iSup_of_le f (le_iInf fun c₀ ↦ ?_)
    let c : (Fin d → ℤ) → ℂ := fun k ↦ c₀.1 k
    refine iInf_le_of_le c ?_
    have hsum_eq : (∑ k ∈ PaperLib.UnitAddTorus.cubeFinset d M, c k • UnitAddTorus.mFourier k) =
        trigToCont d c₀.1 := by
      ext x
      simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul, Pi.smul_apply,
        smul_eq_mul, trigToCont_apply, c]
      refine (Finset.sum_subset_zero_on_sdiff (fun k hk ↦ c₀.2 hk) (fun k hk ↦ ?_)
        fun _ _ ↦ rfl).symm
      rw [Finset.mem_sdiff] at hk
      simp [Finsupp.notMem_support_iff.mp hk.2]
    have hdiff_eq : toCont d r hθ hEmb f.1 -
        ∑ k ∈ PaperLib.UnitAddTorus.cubeFinset d M, c k • UnitAddTorus.mFourier k =
        toCont d 0 zero_lt_one hEmb_zero
          (embedSpace d hθ zero_lt_one hEmb0 f.1 - trigToWiener d 0 zero_lt_one c₀.1) := by
      rw [hsum_eq, map_sub]
      congr 1
      · apply ContinuousMap.coe_injective; ext x
        rw [toCont_apply_eq_tsum d r hθ hEmb f.1 x,
          toCont_apply_eq_tsum d 0 zero_lt_one hEmb_zero _ x]
        refine tsum_congr fun k ↦ ?_
        rw [embedSpace_apply (s := 0)]
      · apply ContinuousMap.coe_injective; ext x
        have hcoeff (k : Fin d → ℤ) :
            UnitAddTorus.mFourierCoeff (trigToWiener d 0 zero_lt_one c₀.1).toLpOne k = c₀.1 k := by
          rw [trigToWiener_toLpOne,
            WeightedWienerSpace.mFourierCoeff_ae_eq (ContinuousMap.coeFn_toLp _ _),
            mFourierCoeff_trigToCont]
        rw [toCont_apply_eq_tsum d 0 zero_lt_one hEmb_zero _ x, trigToCont_apply]
        simp_rw [hcoeff]
        rw [tsum_eq_sum (s := c₀.1.support) fun k hk ↦ by
          simp [Finsupp.notMem_support_iff.mp hk]]
    have hen (z : C(UnitAddTorus (Fin d), ℂ)) : ‖z‖ₑ = ENNReal.ofReal ‖z‖ := by
      rw [eNorm_eq_nnNorm, ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)]; rfl
    rw [hdiff_eq, hen]
    refine ENNReal.ofReal_le_ofReal ?_
    set g := embedSpace d hθ zero_lt_one hEmb0 f.1 - trigToWiener d 0 zero_lt_one c₀.1
    have hg := summable_mFourierCoeff_of_mem zero_lt_one hEmb_zero g
    refine ContinuousMap.norm_le _ ENNReal.toReal_nonneg |>.2 fun z ↦ ?_
    rw [toCont_apply_eq_tsum d 0 zero_lt_one hEmb_zero g z]
    have hsum_z : Summable (fun k : Fin d → ℤ ↦
        ‖UnitAddTorus.mFourierCoeff g.toLpOne k * UnitAddTorus.mFourier k z‖) :=
      hg.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ by
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _)
          ((ContinuousMap.norm_coe_le_norm (UnitAddTorus.mFourier k) z).trans_eq
            UnitAddTorus.mFourier_norm)
    calc ‖∑' k : Fin d → ℤ, UnitAddTorus.mFourierCoeff g.toLpOne k * UnitAddTorus.mFourier k z‖
        ≤ ∑' k : Fin d → ℤ, ‖UnitAddTorus.mFourierCoeff g.toLpOne k * UnitAddTorus.mFourier k z‖ :=
          norm_tsum_le_tsum_norm hsum_z
      _ ≤ ∑' k : Fin d → ℤ, ‖UnitAddTorus.mFourierCoeff g.toLpOne k‖ :=
          hsum_z.tsum_le_tsum (fun k ↦ by
            rw [norm_mul]
            exact mul_le_of_le_one_right (norm_nonneg _)
              ((ContinuousMap.norm_coe_le_norm (UnitAddTorus.mFourier k) z).trans_eq
                UnitAddTorus.mFourier_norm)) hg
      _ = ‖g‖ := by
          rw [← WeightedWienerSpace.norm_coeffMap zero_lt_one g, lp.norm_eq_tsum_rpow (by simp)]
          simp [Real.rpow_zero]
  have hup_asymp := ((asympEq_iff _ _).mp (eBestTrigApprox_wiener_cube_asymp hd (r := r) (s := 0)
    hθ zero_lt_one le_rfl (by simpa only [hinv1] using hr))).1
  have hup_toReal : AsympLe
      (fun M ↦ (PaperLib.UnitAddTorus.eBestTrigCubeApproxLinfty (toCont d r hθ hEmb) M).toReal)
      (fun M ↦ if θ ≤ 1 then (M : ℝ) ^ (-r)
        else (M : ℝ) ^ (-(r - 1 + PaperLib.NormedSpace.invExponent θ))) := by
    obtain ⟨C, hC, N₀, hN₀⟩ := (asympLe_iff _ _).mp hup_asymp
    refine (asympLe_iff _ _).mpr ⟨C, hC, max N₀ 1, fun M hM ↦ ?_⟩
    have hM' : N₀ ≤ M := le_trans (le_max_left _ _) hM
    have hshift : eBestTrigApprox (embedSpace d hθ zero_lt_one hEmb_em)
          (trigToWiener d 0 zero_lt_one) (PaperLib.UnitAddTorus.cubeFinset d M : Set (Fin d → ℤ)) =
        eBestTrigApprox (embedSpace d hθ zero_lt_one hEmb0)
          (trigToWiener d 0 zero_lt_one) (PaperLib.UnitAddTorus.cubeFinset d M : Set (Fin d → ℤ)) :=
      eBestTrigApprox_wiener_shift_eq hθ zero_lt_one hEmb_em hEmb0
        (PaperLib.UnitAddTorus.cubeFinset d M)
    have hfin_cube :
        eBestTrigApprox (embedSpace d hθ zero_lt_one hEmb0) (trigToWiener d 0 zero_lt_one)
        (PaperLib.UnitAddTorus.cubeFinset d M : Set (Fin d → ℤ)) ≠ ⊤ := by
      obtain ⟨C_e, hCe, hbe⟩ :=
        exists_embedSpace_bound d (r := r) (s := 0) hθ zero_lt_one hEmb0
      rw [eBestTrigApprox_def]
      exact ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C_e)) (iSup_le fun f ↦
        iInf_le_of_le ⟨0, by simp⟩ (by
          simpa using ENNReal.ofReal_le_ofReal
            ((hbe f.1).trans (mul_le_of_le_one_right hCe.le f.2))))
    have hto := ENNReal.toReal_mono hfin_cube (hupper M)
    refine hto.trans ?_
    have hN := hN₀ M hM'
    rw [hshift] at hN
    simpa only [hinv1] using hN
  rw [asympEq_iff]
  refine ⟨hup_toReal, ?_⟩
  by_cases hθ1 : θ ≤ 1
  · simp only [hθ1, ↓reduceIte]
    refine (asympLe_iff _ _).mpr ⟨(3 : ℝ) ^ r, by positivity, 1, fun M hM ↦ ?_⟩
    let k0 : Fin d → ℤ := fun i ↦ if i.1 = 0 then (M + 1 : ℤ) else 0
    have hk0_not : k0 ∉ PaperLib.UnitAddTorus.cubeFinset d M := fun h ↦ by
      have := (PaperLib.UnitAddTorus.mem_cubeFinset.mp h) ⟨0, hd⟩; simp [k0] at this
    have hwk0 : omegaWeight k0 = (M : ℝ) + 2 := by
      rw [omegaWeight_def, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨0, hd⟩ : Fin d)),
        Finset.prod_eq_one (fun j hj ↦ by
          have hj0 : j.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
          simp [k0, hj0]), mul_one]
      simp [k0, abs_of_nonneg (by positivity : (0 : ℝ) ≤ M + 1)]; ring
    let f0 : WeightedWienerSpace d r θ :=
      ((omegaWeight k0 ^ (-r) : ℝ) : ℂ) • trigToWiener d r hθ (Finsupp.single k0 1)
    have hf0_norm : ‖f0‖ ≤ 1 := by
      rw [WeightedWienerSpace.norm_def, wienerWeightedENorm_def]
      have hfun : (fun k : Fin d → ℤ ↦
          omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff f0.toLpOne k‖) =
          fun k ↦ if k = k0 then 1 else 0 := funext fun k ↦ by
        dsimp only [f0]
        rw [WeightedWienerSpace.toLpOne_smul,
          WeightedWienerSpace.mFourierCoeff_ae_eq (Lp.coeFn_smul _ _),
          UnitAddTorus.mFourierCoeff_smul, trigToWiener_toLpOne,
          WeightedWienerSpace.mFourierCoeff_ae_eq (ContinuousMap.coeFn_toLp _ _),
          mFourierCoeff_trigToCont, Finsupp.single_apply]
        by_cases hk : k = k0
        · subst hk
          simp only [↓reduceIte, smul_eq_mul, mul_one, Complex.norm_real]
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (omegaWeight_nonneg _) _),
            Real.rpow_neg (omegaWeight_nonneg _),
            mul_inv_cancel₀ (Real.rpow_pos_of_pos (omegaWeight_pos _) _).ne']
        · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc.symm hk]
          simp only [smul_eq_mul, mul_zero, norm_zero, right_eq_ite_iff, zero_ne_one, imp_false]
          exact hk
      clear * - hθ hfun
      rcases eq_or_ne θ ⊤ with rfl | hθtop
      · rw [eLpNorm_exponent_top, eLpNormEssSup_count]
        · have hfun' (a : Fin d → ℤ) :
              omegaWeight a ^ r * ‖UnitAddTorus.mFourierCoeff f0.toLpOne a‖ =
                if a = k0 then 1 else 0 := congrFun hfun a
          simp only [hfun']
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one
            (iSup_le fun k ↦ by split_ifs <;> simp)
        · exact (measurable_of_countable _).aestronglyMeasurable
      · have hθt : 0 < θ.toReal := ENNReal.toReal_pos hθ.ne' hθtop
        rw [eLpNorm_count_eq_iSup_finset _ (fun _ ↦
          mul_nonneg (Real.rpow_nonneg (omegaWeight_nonneg _) _)
          (norm_nonneg _)) hθ]
        refine ENNReal.toReal_le_of_le_ofReal zero_le_one (iSup_le fun F ↦ ?_)
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hθ.ne' hθtop
          (Measurable.aestronglyMeasurable (measurable_of_countable _)), lintegral_count]
        have hts : ∑' k : Fin d → ℤ,
            ‖if k ∈ F then omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff f0.toLpOne k‖ else 0‖ₑ ^
              θ.toReal ≤ 1 := by
          rw [tsum_eq_sum (s := {k0}) fun k hk ↦ by
            simp only [Finset.mem_singleton] at hk
            have hk' : omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff f0.toLpOne k‖ = 0 := by
              have := congrFun hfun k; simp only [hk, ↓reduceIte] at this; exact this
            split_ifs <;> simp [hk', ENNReal.zero_rpow_of_pos hθt]]
          rw [Finset.sum_singleton]
          by_cases hkF : k0 ∈ F
          · have h1 : omegaWeight k0 ^ r * ‖UnitAddTorus.mFourierCoeff f0.toLpOne k0‖ = 1 := by
              have := congrFun hfun k0; simp only [↓reduceIte] at this; exact this
            simp [hkF, h1]
          · simp [hkF, ENNReal.zero_rpow_of_pos hθt]
        rw [ENNReal.ofReal_one]
        convert (ENNReal.rpow_le_rpow hts (one_div_nonneg.mpr hθt.le)).trans_eq (ENNReal.one_rpow _)
    have hlow_pt (c : (Fin d → ℤ) → ℂ) :
        omegaWeight k0 ^ (-r) ≤ ‖toCont d r hθ hEmb f0 -
          ∑ k ∈ PaperLib.UnitAddTorus.cubeFinset d M, c k • UnitAddTorus.mFourier k‖ := by
      set g := toCont d r hθ hEmb f0 -
        ∑ k ∈ PaperLib.UnitAddTorus.cubeFinset d M, c k • UnitAddTorus.mFourier k
      have hg_coeff : UnitAddTorus.mFourierCoeff (g : UnitAddTorus (Fin d) → ℂ) k0 =
          ((omegaWeight k0 ^ (-r) : ℝ) : ℂ) := by
        have hsub : UnitAddTorus.mFourierCoeff (g : UnitAddTorus (Fin d) → ℂ) k0 =
            UnitAddTorus.mFourierCoeff ((toCont d r hθ hEmb f0 : UnitAddTorus (Fin d) → ℂ)) k0 -
              UnitAddTorus.mFourierCoeff
                ((∑ k ∈ PaperLib.UnitAddTorus.cubeFinset d M, c k • UnitAddTorus.mFourier k :
                  UnitAddTorus (Fin d) → ℂ)) k0 := by
          simp_rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
          have hint1 : Integrable (fun z : UnitAddTorus (Fin d) ↦
              UnitAddTorus.mFourier (-k0) z •
                (toCont d r hθ hEmb f0 : UnitAddTorus (Fin d) → ℂ) z) :=
            ((UnitAddTorus.mFourier (-k0)).continuous.smul
              (toCont d r hθ hEmb f0).continuous).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          have hcont2 : Continuous (fun z : UnitAddTorus (Fin d) ↦
              UnitAddTorus.mFourier (-k0) z *
                ∑ k ∈ PaperLib.UnitAddTorus.cubeFinset d M, c k * UnitAddTorus.mFourier k z) :=
            (UnitAddTorus.mFourier (-k0)).continuous.mul
              (continuous_finsetSum (PaperLib.UnitAddTorus.cubeFinset d M) fun k _ ↦
                continuous_const.mul (UnitAddTorus.mFourier k).continuous)
          have hint2 : Integrable (fun z : UnitAddTorus (Fin d) ↦
              UnitAddTorus.mFourier (-k0) z •
                (∑ k ∈ PaperLib.UnitAddTorus.cubeFinset d M, c k • UnitAddTorus.mFourier k :
                  UnitAddTorus (Fin d) → ℂ) z) := by
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            exact hcont2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          rw [← integral_sub hint1 hint2]
          congr 1; ext z; simp [g, mul_sub]
        have h1 :
            UnitAddTorus.mFourierCoeff ((toCont d r hθ hEmb f0 : UnitAddTorus (Fin d) → ℂ)) k0 =
            ((omegaWeight k0 ^ (-r) : ℝ) : ℂ) := by
          have hlp : ContinuousMap.toLp (1 : ℝ≥0∞) (volume : Measure (UnitAddTorus (Fin d))) ℂ
              (toCont d r hθ hEmb f0) = f0.toLpOne := toLp_one_toCont d r hθ hEmb f0
          have hae : (toCont d r hθ hEmb f0 : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume]
              (f0.toLpOne : UnitAddTorus (Fin d) → ℂ) :=
            (ContinuousMap.coeFn_toLp (p := 1) (μ := volume) (𝕜 := ℂ)
              (toCont d r hθ hEmb f0)).symm.trans (by rw [hlp])
          rw [WeightedWienerSpace.mFourierCoeff_ae_eq hae]
          dsimp only [f0]
          rw [WeightedWienerSpace.toLpOne_smul,
            WeightedWienerSpace.mFourierCoeff_ae_eq (Lp.coeFn_smul _ _),
            UnitAddTorus.mFourierCoeff_smul, trigToWiener_toLpOne,
            WeightedWienerSpace.mFourierCoeff_ae_eq (ContinuousMap.coeFn_toLp _ _),
            mFourierCoeff_trigToCont, Finsupp.single_eq_same, smul_eq_mul, mul_one]
        have h2 : UnitAddTorus.mFourierCoeff
            ((∑ k ∈ PaperLib.UnitAddTorus.cubeFinset d M, c k • UnitAddTorus.mFourier k :
              UnitAddTorus (Fin d) → ℂ)) k0 = 0 := by
          have hsupp : (∑ k ∈ PaperLib.UnitAddTorus.cubeFinset d M, c k • UnitAddTorus.mFourier k) =
              trigToCont d (∑ k ∈ PaperLib.UnitAddTorus.cubeFinset d M,
                Finsupp.single k (c k)) := by
            rw [map_sum]; refine Finset.sum_congr rfl fun k _ ↦ by
              ext y; by_cases hc : c k = 0 <;> simp [hc, trigToCont_apply]
          have hsupp_coe :
              (∑ k ∈ PaperLib.UnitAddTorus.cubeFinset d M,
                c k • (UnitAddTorus.mFourier k : UnitAddTorus (Fin d) → ℂ)) =
              ⇑(trigToCont d (∑ k ∈ PaperLib.UnitAddTorus.cubeFinset d M,
                Finsupp.single k (c k))) := by
            rw [← hsupp]; ext x; simp [ContinuousMap.coe_sum, Finset.sum_apply]
          rw [hsupp_coe, mFourierCoeff_trigToCont]
          have hsum_f : ∀ S : Finset (Fin d → ℤ),
              (∑ k ∈ S, Finsupp.single k (c k)) k0 = ∑ k ∈ S, (Finsupp.single k (c k)) k0 := by
            intro S; induction S using Finset.induction_on with
            | empty => simp
            | @insert a S ha ih =>
              rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.sum_insert ha]
          rw [hsum_f]
          exact Finset.sum_eq_zero fun k hk ↦ by
            rw [Finsupp.single_apply]
            exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ hk) hk0_not
        rw [hsub, h1, h2, sub_zero]
      have hnorm_le : ‖UnitAddTorus.mFourierCoeff (g : UnitAddTorus (Fin d) → ℂ) k0‖ ≤ ‖g‖ := by
        rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
        calc ‖∫ z : UnitAddTorus (Fin d), UnitAddTorus.mFourier (-k0) z • g z‖
            ≤ ∫ z : UnitAddTorus (Fin d), ‖UnitAddTorus.mFourier (-k0) z • g z‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _z : UnitAddTorus (Fin d), ‖g‖ := integral_mono
              (((UnitAddTorus.mFourier (-k0)).continuous.smul
                g.continuous).norm.integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))
              (integrable_const _) fun z ↦ by
                rw [norm_smul]
                exact (mul_le_of_le_one_left (norm_nonneg _) (norm_mFourier_eval (-k0) z)).trans
                  (ContinuousMap.norm_coe_le_norm g z)
          _ = ‖g‖ := by rw [integral_const]; simp
      calc omegaWeight k0 ^ (-r)
          = ‖((omegaWeight k0 ^ (-r) : ℝ) : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (omegaWeight_nonneg _) _)]
        _ = ‖UnitAddTorus.mFourierCoeff (g : UnitAddTorus (Fin d) → ℂ) k0‖ := by rw [hg_coeff]
        _ ≤ ‖g‖ := hnorm_le
    have hen_cm (z : C(UnitAddTorus (Fin d), ℂ)) : ‖z‖ₑ = ENNReal.ofReal ‖z‖ := by
      rw [eNorm_eq_nnNorm, ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)]; rfl
    have he_ge : ENNReal.ofReal (omegaWeight k0 ^ (-r)) ≤
        PaperLib.UnitAddTorus.eBestTrigCubeApproxLinfty (toCont d r hθ hEmb) M := by
      rw [PaperLib.UnitAddTorus.eBestTrigCubeApproxLinfty_def]
      exact le_iSup_of_le ⟨f0, hf0_norm⟩ (le_iInf fun c ↦ by
        rw [hen_cm]; exact ENNReal.ofReal_le_ofReal (hlow_pt c))
    have hne_top : PaperLib.UnitAddTorus.eBestTrigCubeApproxLinfty (toCont d r hθ hEmb) M ≠ ⊤ := by
      obtain ⟨B, hB_pos, hB⟩ := exists_toCont_bound d r hθ hEmb
      rw [PaperLib.UnitAddTorus.eBestTrigCubeApproxLinfty_def]
      exact ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := B)) (iSup_le fun f ↦
        iInf_le_of_le 0 (by
          rw [hen_cm]
          have h0 : (∑ k ∈ PaperLib.UnitAddTorus.cubeFinset d M,
              (0 : (Fin d → ℤ) → ℂ) k • UnitAddTorus.mFourier k) = 0 :=
            Finset.sum_eq_zero fun _ _ ↦ by simp [zero_smul]
          rw [h0, sub_zero]
          exact ENNReal.ofReal_le_ofReal ((hB f.1).trans (mul_le_of_le_one_right hB_pos.le f.2))))
    have hto := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
      (he_ge.trans_eq (ENNReal.ofReal_toReal hne_top).symm)
    have hM3 : omegaWeight k0 ≤ 3 * (M : ℝ) := by
      have : (1 : ℝ) ≤ M := by exact_mod_cast hM
      rw [hwk0]; linarith
    have hpow3 : (3 * (M : ℝ)) ^ (-r) ≤ omegaWeight k0 ^ (-r) :=
      Real.rpow_le_rpow_of_nonpos (omegaWeight_pos _) hM3 (by linarith)
    calc (M : ℝ) ^ (-r) = (3 : ℝ) ^ r * ((3 : ℝ) ^ (-r) * (M : ℝ) ^ (-r)) := by
          rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3), add_neg_cancel,
            Real.rpow_zero, one_mul]
      _ = (3 : ℝ) ^ r * (3 * (M : ℝ)) ^ (-r) := by
          rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg M)]
      _ ≤ (3 : ℝ) ^ r *
            (PaperLib.UnitAddTorus.eBestTrigCubeApproxLinfty (toCont d r hθ hEmb) M).toReal :=
          mul_le_mul_of_nonneg_left (hpow3.trans hto) (by positivity)
  · simp only [hθ1, ↓reduceIte]
    have h1θ : 1 < θ := lt_of_not_ge hθ1
    obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    set C_low := (3 : ℝ)⁻¹ * (6 : ℝ) ^ (-r)
    have hC_low : 0 < C_low := by positivity
    refine (asympLe_iff _ _).mpr ⟨C_low⁻¹, by positivity, 1, fun M hM ↦ ?_⟩
    let L_set : Finset ℤ := Finset.Icc (2 * M + 1 : ℤ) (4 * M + 1 : ℤ)
    have hL_card : L_set.card = 2 * M + 1 := by simp [L_set, Int.card_Icc]; omega
    let e0 (l : ℤ) : Fin (d' + 1) → ℤ := fun i ↦ if i = 0 then l else 0
    have he0_inj : Function.Injective e0 := fun a b hab ↦ by simpa [e0] using congrFun hab 0
    let c₀ : (Fin (d' + 1) → ℤ) →₀ ℂ := ∑ l ∈ L_set, Finsupp.single (e0 l) 1
    let g₀ : WeightedWienerSpace (d' + 1) r θ := trigToWiener (d' + 1) r hθ c₀
    have hc₀_coeff (k : Fin (d' + 1) → ℤ) :
        UnitAddTorus.mFourierCoeff g₀.toLpOne k = c₀ k := by
      dsimp only [g₀]
      rw [trigToWiener_toLpOne,
        WeightedWienerSpace.mFourierCoeff_ae_eq (ContinuousMap.coeFn_toLp _ _),
        mFourierCoeff_trigToCont]
    let B_norm : ℝ := ((L_set.card : ℝ) ^ (PaperLib.NormedSpace.invExponent θ)) * (6 * (M : ℝ)) ^ r
    have hB_pos : 0 < B_norm := by
      have : 0 < L_set.card := by rw [hL_card]; omega
      positivity
    let f0 : WeightedWienerSpace (d' + 1) r θ := ((B_norm⁻¹ : ℝ) : ℂ) • g₀
    have hf0_norm : ‖f0‖ ≤ 1 := by
      have hg0_le : ‖g₀‖ ≤ B_norm := by
        have hc₀_val (k : Fin (d' + 1) → ℤ) :
            c₀ k = if ∃ l ∈ L_set, e0 l = k then 1 else 0 := by
          dsimp only [c₀]
          have hsum_f : ∀ S : Finset ℤ,
              (∑ l ∈ S, Finsupp.single (e0 l) (1 : ℂ)) k =
                ∑ l ∈ S, (Finsupp.single (e0 l) (1 : ℂ)) k := by
            intro S; induction S using Finset.induction_on with
            | empty => simp
            | @insert a S ha ih =>
              rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.sum_insert ha]
          rw [hsum_f]
          simp only [Finsupp.single_apply]
          by_cases hk : ∃ l ∈ L_set, e0 l = k
          · obtain ⟨l, hl, rfl⟩ := hk
            rw [ite_eq_left_iff.mpr fun hc ↦ absurd ⟨l, hl, rfl⟩ hc, Finset.sum_eq_single l
              (fun l' _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd (he0_inj h) hne)
              (fun h ↦ absurd hl h), ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc]
          · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hk]
            exact Finset.sum_eq_zero fun l hl ↦
              ite_eq_right_iff.mpr fun h ↦ False.elim (hk ⟨l, hl, h⟩)
        have hwk_le (l : ℤ) (hl : l ∈ L_set) : omegaWeight (e0 l) ≤ 6 * (M : ℝ) := by
          rw [Finset.mem_Icc] at hl
          rw [omegaWeight_def, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : Fin (d' + 1))),
            Finset.prod_eq_one (fun j hj ↦ by
              have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
              simp [e0, hj0]), mul_one]
          have hl0 : (0 : ℝ) ≤ l := by exact_mod_cast (by omega : 0 ≤ l)
          have hl4 : (l : ℝ) ≤ 4 * M + 1 := by exact_mod_cast hl.2
          have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
          simp [e0, abs_of_nonneg hl0]; linarith
        rcases eq_or_ne θ ⊤ with rfl | hθtop
        · have hB_eq : B_norm = (6 * (M : ℝ)) ^ r := by
            dsimp only [B_norm]
            rw [PaperLib.NormedSpace.invExponent_top, Real.rpow_zero, one_mul]
          rw [hB_eq, WeightedWienerSpace.norm_def, wienerWeightedENorm_top]
          refine ENNReal.toReal_le_of_le_ofReal (by positivity)
            (iSup_le fun k ↦ ENNReal.ofReal_le_ofReal ?_)
          rw [hc₀_coeff k, hc₀_val k]
          split_ifs with hk
          · obtain ⟨l, hl, rfl⟩ := hk
            rw [norm_one, mul_one]
            exact Real.rpow_le_rpow (omegaWeight_nonneg _) (hwk_le l hl) (by linarith)
          · simp only [norm_zero, mul_zero]; positivity
        · have hθt : 0 < θ.toReal := ENNReal.toReal_pos hθ.ne' hθtop
          have hB_eq : B_norm = (L_set.card : ℝ) ^ (1 / θ.toReal) * (6 * (M : ℝ)) ^ r := by
            dsimp only [B_norm]
            rw [PaperLib.NormedSpace.invExponent_of_ne_top hθtop]
          rw [hB_eq, WeightedWienerSpace.norm_def, wienerWeightedENorm_of_pos_ne_top r hθ.ne' hθtop]
          refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
          have hS_supp : ∀ k : Fin (d' + 1) → ℤ, k ∉ L_set.image e0 →
              omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff g₀.toLpOne k‖ = 0 := fun k hk ↦ by
            rw [hc₀_coeff k, hc₀_val k,
              ite_eq_right_iff.mpr fun h ↦ False.elim (hk (Finset.mem_image.mpr h))]
            simp
          have hterm_nn (k : Fin (d' + 1) → ℤ) :
              0 ≤ (omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff g₀.toLpOne k‖) ^ θ.toReal :=
            Real.rpow_nonneg
              (mul_nonneg (Real.rpow_nonneg (omegaWeight_nonneg _) _) (norm_nonneg _)) _
          have hts : ∑' k : Fin (d' + 1) → ℤ, ENNReal.ofReal
              ((omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff g₀.toLpOne k‖) ^ θ.toReal) =
              ENNReal.ofReal (∑ k ∈ L_set.image e0,
                (omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff g₀.toLpOne k‖) ^ θ.toReal) := by
            rw [tsum_eq_sum (s := L_set.image e0)
                fun k hk ↦ by simp [hS_supp k hk, Real.zero_rpow hθt.ne'],
              ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hterm_nn k]
          rw [hts, ENNReal.ofReal_rpow_of_nonneg
            (Finset.sum_nonneg fun k _ ↦ hterm_nn k) (one_div_nonneg.mpr hθt.le)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hsum_le : ∑ k ∈ L_set.image e0,
              (omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff g₀.toLpOne k‖) ^ θ.toReal ≤
              (L_set.card : ℝ) * ((6 * (M : ℝ)) ^ r) ^ θ.toReal := by
            calc ∑ k ∈ L_set.image e0,
                  (omegaWeight k ^ r * ‖UnitAddTorus.mFourierCoeff g₀.toLpOne k‖) ^ θ.toReal
                = ∑ l ∈ L_set, (omegaWeight (e0 l) ^ r) ^ θ.toReal := by
                  rw [Finset.sum_image (fun a _ b _ h ↦ he0_inj h)]
                  refine Finset.sum_congr rfl fun l hl ↦ ?_
                  rw [hc₀_coeff, hc₀_val,
                    ite_eq_left_iff.mpr fun hc ↦ absurd ⟨l, hl, rfl⟩ hc, norm_one, mul_one]
              _ ≤ ∑ _l ∈ L_set, ((6 * (M : ℝ)) ^ r) ^ θ.toReal := Finset.sum_le_sum fun l hl ↦
                  Real.rpow_le_rpow (Real.rpow_nonneg (omegaWeight_nonneg _) _)
                    (Real.rpow_le_rpow (omegaWeight_nonneg _) (hwk_le l hl) (by linarith)) hθt.le
              _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
          refine (Real.rpow_le_rpow (Finset.sum_nonneg fun k _ ↦ hterm_nn k) hsum_le
            (one_div_nonneg.mpr hθt.le)).trans_eq ?_
          have h6M_nn : 0 ≤ ((6 * (M : ℝ)) ^ r) ^ θ.toReal :=
            Real.rpow_nonneg (Real.rpow_nonneg (by positivity) _) _
          rw [Real.mul_rpow (Nat.cast_nonneg _) h6M_nn,
            ← Real.rpow_mul (Real.rpow_nonneg (by positivity) _), mul_one_div_cancel hθt.ne',
            Real.rpow_one]
      rw [(WeightedWienerSpace.isQuasiNorm hθ).norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hB_pos.le), inv_mul_le_iff₀ hB_pos, mul_one]
      exact hg0_le
    let K : UnitAddTorus (Fin (d' + 1)) → ℂ := fun x ↦ shiftedVP1D M (x 0)
    have hK_cont : Continuous K := (continuous_shiftedVP1D M).comp (continuous_apply 0)
    have hK_int_norm : ∫ x : UnitAddTorus (Fin (d' + 1)), ‖K x‖ ≤ 3 := by
      have hp : ∫ p : UnitAddCircle × (Fin d' → UnitAddCircle),
          ‖K ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d' + 1) ↦ UnitAddCircle) 0).symm p)‖ =
          ∫ x : UnitAddTorus (Fin (d' + 1)), ‖K x‖ :=
        (volume_preserving_piFinSuccAbove
          (fun _ : Fin (d' + 1) ↦ UnitAddCircle) 0).symm.integral_comp'
          (g := fun x : Fin (d' + 1) → UnitAddCircle ↦ ‖K x‖)
      have heq : (fun p : UnitAddCircle × (Fin d' → UnitAddCircle) ↦
          ‖K ((MeasurableEquiv.piFinSuccAbove
            (fun _ : Fin (d' + 1) ↦ UnitAddCircle) 0).symm p)‖) =
          fun p ↦ ‖shiftedVP1D M p.1‖ * (1 : ℝ) := funext fun p ↦ by
        simp [K, MeasurableEquiv.piFinSuccAbove_symm_apply]
      rw [← hp, heq, show (volume : Measure (UnitAddCircle × (Fin d' → UnitAddCircle))) =
          volume.prod volume from rfl,
        integral_prod_mul (f := fun t : UnitAddCircle ↦ ‖shiftedVP1D M t‖)
          (g := fun _ : Fin d' → UnitAddCircle ↦ (1 : ℝ))]
      simp only [integral_const, smul_eq_mul, mul_one]
      exact (integral_norm_shiftedVP1D_le hM).trans' (by simp)
    have hK_mFourier (k : Fin (d' + 1) → ℤ) :
        ∫ x : UnitAddTorus (Fin (d' + 1)), UnitAddTorus.mFourier k x * star (K x) =
          (∫ t : UnitAddCircle,
            (_root_.fourier (T := (1 : ℝ)) (k 0) t : ℂ) * star (shiftedVP1D M t)) *
            (if (fun j : Fin d' ↦ k j.succ) = 0 then (1 : ℂ) else 0) := by
      have hp : ∫ p : UnitAddCircle × (Fin d' → UnitAddCircle),
          UnitAddTorus.mFourier k
            ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d' + 1) ↦ UnitAddCircle) 0).symm p) *
            star (K ((MeasurableEquiv.piFinSuccAbove
              (fun _ : Fin (d' + 1) ↦ UnitAddCircle) 0).symm p)) =
          ∫ x : UnitAddTorus (Fin (d' + 1)), UnitAddTorus.mFourier k x * star (K x) :=
        (volume_preserving_piFinSuccAbove
          (fun _ : Fin (d' + 1) ↦ UnitAddCircle) 0).symm.integral_comp'
          (g := fun x : Fin (d' + 1) → UnitAddCircle ↦ UnitAddTorus.mFourier k x * star (K x))
      have heq : (fun p : UnitAddCircle × (Fin d' → UnitAddCircle) ↦
          UnitAddTorus.mFourier k
            ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d' + 1) ↦ UnitAddCircle) 0).symm p) *
            star (K ((MeasurableEquiv.piFinSuccAbove
              (fun _ : Fin (d' + 1) ↦ UnitAddCircle) 0).symm p))) =
          fun p ↦ ((_root_.fourier (T := (1 : ℝ)) (k 0) p.1 : ℂ) * star (shiftedVP1D M p.1)) *
            UnitAddTorus.mFourier (fun j : Fin d' ↦ k j.succ) p.2 := funext fun p ↦ by
        simp only [K, MeasurableEquiv.piFinSuccAbove_symm_apply, UnitAddTorus.mFourier,
          Fin.prod_univ_succ, ContinuousMap.coe_mk]
        change ((_root_.fourier (T := (1 : ℝ)) (k 0)
            (@Fin.insertNth d' (fun _ ↦ UnitAddCircle) 0 p.1 p.2 0) : ℂ) *
            ∏ j : Fin d', (_root_.fourier (T := (1 : ℝ)) (k j.succ)
              (@Fin.insertNth d' (fun _ ↦ UnitAddCircle) 0 p.1 p.2 j.succ) : ℂ)) *
            star (shiftedVP1D M (@Fin.insertNth d' (fun _ ↦ UnitAddCircle) 0 p.1 p.2 0)) = _
        have h0 : @Fin.insertNth d' (fun _ ↦ UnitAddCircle) 0 p.1 p.2 0 = p.1 :=
          congrFun (@Fin.insertNth_zero d' (fun _ ↦ UnitAddCircle) p.1 p.2) 0
        have hsucc (j : Fin d') :
            @Fin.insertNth d' (fun _ ↦ UnitAddCircle) 0 p.1 p.2 j.succ = p.2 j :=
          Fin.insertNth_apply_succAbove (α := fun _ ↦ UnitAddCircle) 0 p.1 p.2 j
        simp only [h0, hsucc]
        ring
      rw [← hp, heq, show (volume : Measure (UnitAddCircle × (Fin d' → UnitAddCircle))) =
          volume.prod volume from rfl,
        integral_prod_mul
          (f := fun t : UnitAddCircle ↦
            (_root_.fourier (T := (1 : ℝ)) (k 0) t : ℂ) * star (shiftedVP1D M t))
          (g := fun y : Fin d' → UnitAddCircle ↦
            UnitAddTorus.mFourier (fun j : Fin d' ↦ k j.succ) y)]
      congr 1
      have h1 : ∫ y : Fin d' → UnitAddCircle, UnitAddTorus.mFourier (fun j : Fin d' ↦ k j.succ) y =
          ∫ y : UnitAddTorus (Fin d'), UnitAddTorus.mFourier (fun j : Fin d' ↦ k j.succ) y := rfl
      rw [h1, TauCeti.UnitAddTorus.integral_mFourier]
    have hlow_pt (c : (Fin (d' + 1) → ℤ) → ℂ) :
        ((L_set.card : ℝ) / 3) * B_norm⁻¹ ≤ ‖toCont (d' + 1) r hθ hEmb f0 -
          ∑ k ∈ PaperLib.UnitAddTorus.cubeFinset (d' + 1) M, c k • UnitAddTorus.mFourier k‖ := by
      set h := toCont (d' + 1) r hθ hEmb f0 -
        ∑ k ∈ PaperLib.UnitAddTorus.cubeFinset (d' + 1) M, c k • UnitAddTorus.mFourier k
      have h_int_eq : ∫ x : UnitAddTorus (Fin (d' + 1)), h x * star (K x) =
          (B_norm⁻¹ : ℂ) * (L_set.card : ℂ) := by
        have hsub : (fun x : UnitAddTorus (Fin (d' + 1)) ↦ h x * star (K x)) =
            (fun x ↦ (B_norm⁻¹ : ℂ) * ∑ l ∈ L_set, UnitAddTorus.mFourier (e0 l) x * star (K x)) -
              (fun x ↦ ∑ k ∈ PaperLib.UnitAddTorus.cubeFinset (d' + 1) M,
                c k * (UnitAddTorus.mFourier k x * star (K x))) := by
          ext x
          have hg0_cont : toCont (d' + 1) r hθ hEmb g₀ = trigToCont (d' + 1) c₀ := by
            apply ContinuousMap.coe_injective; ext y
            have hcoeff (k : Fin (d' + 1) → ℤ) :
                UnitAddTorus.mFourierCoeff (g₀.toLpOne : UnitAddTorus (Fin (d' + 1)) → ℂ) k =
                  c₀ k :=
              hc₀_coeff k
            rw [toCont_apply_eq_tsum (d' + 1) r hθ hEmb g₀ y, trigToCont_apply,
              tsum_congr fun k ↦ by rw [hcoeff k]]
            exact tsum_eq_sum (s := c₀.support) fun k hk ↦ by
              simp [Finsupp.notMem_support_iff.mp hk]
          have htrig_c0 : trigToCont (d' + 1) c₀ = ∑ l ∈ L_set, UnitAddTorus.mFourier (e0 l) := by
            have hc0_eq : c₀ = ∑ l ∈ L_set, Finsupp.single (e0 l) 1 := rfl
            rw [hc0_eq, map_sum]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            ext y; simp [trigToCont_apply]
          have hf0_cont : toCont (d' + 1) r hθ hEmb f0 =
              ((B_norm⁻¹ : ℝ) : ℂ) • ∑ l ∈ L_set, UnitAddTorus.mFourier (e0 l) := by
            dsimp only [f0]; rw [map_smul, hg0_cont, htrig_c0]
          dsimp only [h]
          simp only [ContinuousMap.coe_sub, Pi.sub_apply, hf0_cont, ContinuousMap.coe_smul,
            Pi.smul_apply, smul_eq_mul, ContinuousMap.coe_sum, Finset.sum_apply, sub_mul,
            mul_assoc, Finset.mul_sum, Finset.sum_mul, Complex.ofReal_inv]
        have hint_L (l : ℤ) : Integrable (fun x : UnitAddTorus (Fin (d' + 1)) ↦
            UnitAddTorus.mFourier (e0 l) x * star (K x)) :=
          ((UnitAddTorus.mFourier (e0 l)).continuous.mul
            hK_cont.star).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hint_c (k : Fin (d' + 1) → ℤ) : Integrable (fun x : UnitAddTorus (Fin (d' + 1)) ↦
            c k * (UnitAddTorus.mFourier k x * star (K x))) :=
          (continuous_const.mul ((UnitAddTorus.mFourier k).continuous.mul
            hK_cont.star)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hint_sum1 : Integrable (fun x : UnitAddTorus (Fin (d' + 1)) ↦
            (B_norm⁻¹ : ℂ) * ∑ l ∈ L_set, UnitAddTorus.mFourier (e0 l) x * star (K x)) :=
          (continuous_const.mul (continuous_finsetSum _ fun l _ ↦
            (UnitAddTorus.mFourier (e0 l)).continuous.mul
            hK_cont.star)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        have hint_sum2 : Integrable (fun x : UnitAddTorus (Fin (d' + 1)) ↦
            ∑ k ∈ PaperLib.UnitAddTorus.cubeFinset (d' + 1) M,
              c k * (UnitAddTorus.mFourier k x * star (K x))) :=
          (continuous_finsetSum _ fun k _ ↦ continuous_const.mul
            ((UnitAddTorus.mFourier k).continuous.mul hK_cont.star)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        rw [hsub]
        change ∫ x : UnitAddTorus (Fin (d' + 1)),
            ((B_norm⁻¹ : ℂ) * ∑ l ∈ L_set, UnitAddTorus.mFourier (e0 l) x * star (K x)) -
              (∑ k ∈ PaperLib.UnitAddTorus.cubeFinset (d' + 1) M,
                c k * (UnitAddTorus.mFourier k x * star (K x))) =
            (B_norm⁻¹ : ℂ) * (L_set.card : ℂ)
        rw [integral_sub hint_sum1 hint_sum2,
          integral_const_mul, integral_finsetSum _ fun l _ ↦ hint_L l,
          integral_finsetSum _ fun k _ ↦ hint_c k]
        have hsum1 : ∑ l ∈ L_set, ∫ x : UnitAddTorus (Fin (d' + 1)),
            UnitAddTorus.mFourier (e0 l) x * star (K x) = (L_set.card : ℂ) := by
          calc ∑ l ∈ L_set, ∫ x : UnitAddTorus (Fin (d' + 1)),
                UnitAddTorus.mFourier (e0 l) x * star (K x)
              = ∑ _l ∈ L_set, (1 : ℂ) := Finset.sum_congr rfl fun l hl ↦ by
                rw [Finset.mem_Icc] at hl
                rw [hK_mFourier, show e0 l 0 = l by simp [e0],
                  integral_fourier_mul_star_shiftedVP1D_eq_one hM hl.1 hl.2,
                  ite_eq_left_iff.mpr fun hc ↦
                    absurd (funext fun j ↦ by simp [e0, Fin.succ_ne_zero]) hc,
                  mul_one]
            _ = (L_set.card : ℂ) := by simp
        have hsum2 : ∑ k ∈ PaperLib.UnitAddTorus.cubeFinset (d' + 1) M,
            ∫ x : UnitAddTorus (Fin (d' + 1)),
              c k * (UnitAddTorus.mFourier k x * star (K x)) = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          rw [integral_const_mul, hK_mFourier,
            integral_fourier_mul_star_shiftedVP1D_of_le hM
              (PaperLib.UnitAddTorus.mem_cubeFinset.mp hk 0).2,
            zero_mul, mul_zero]
        rw [hsum1, hsum2, sub_zero]
      have hnorm_bound : ‖∫ x : UnitAddTorus (Fin (d' + 1)), h x * star (K x)‖ ≤ 3 * ‖h‖ := by
        calc ‖∫ x : UnitAddTorus (Fin (d' + 1)), h x * star (K x)‖
            ≤ ∫ x : UnitAddTorus (Fin (d' + 1)), ‖h x * star (K x)‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ x : UnitAddTorus (Fin (d' + 1)), ‖h‖ * ‖K x‖ := by
              refine integral_mono
                ((h.continuous.mul hK_cont.star).norm.integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _))
                ((continuous_const.mul hK_cont.norm).integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _))
                fun x ↦ ?_
              rw [norm_mul, norm_star]
              exact mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm h x) (norm_nonneg _)
          _ = ‖h‖ * ∫ x : UnitAddTorus (Fin (d' + 1)), ‖K x‖ := integral_const_mul _ _
          _ ≤ ‖h‖ * 3 := mul_le_mul_of_nonneg_left hK_int_norm (norm_nonneg _)
          _ = 3 * ‖h‖ := mul_comm _ _
      have hnorm_lhs : ‖((B_norm⁻¹ : ℝ) : ℂ) * (L_set.card : ℂ)‖ = (L_set.card : ℝ) * B_norm⁻¹ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hB_pos.le),
          Complex.norm_natCast, mul_comm]
      have h3 : (L_set.card : ℝ) * B_norm⁻¹ ≤ 3 * ‖h‖ := by
        calc (L_set.card : ℝ) * B_norm⁻¹
            = ‖∫ x : UnitAddTorus (Fin (d' + 1)), h x * star (K x)‖ := by
              rw [h_int_eq, ← Complex.ofReal_inv]; exact hnorm_lhs.symm
          _ ≤ 3 * ‖h‖ := hnorm_bound
      linarith
    have hen_cm (z : C(UnitAddTorus (Fin (d' + 1)), ℂ)) : ‖z‖ₑ = ENNReal.ofReal ‖z‖ := by
      rw [eNorm_eq_nnNorm, ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)]; rfl
    have he_ge : ENNReal.ofReal (((L_set.card : ℝ) / 3) * B_norm⁻¹) ≤
        PaperLib.UnitAddTorus.eBestTrigCubeApproxLinfty (toCont (d' + 1) r hθ hEmb) M := by
      rw [PaperLib.UnitAddTorus.eBestTrigCubeApproxLinfty_def]
      exact le_iSup_of_le ⟨f0, hf0_norm⟩ (le_iInf fun c ↦ by
        rw [hen_cm]; exact ENNReal.ofReal_le_ofReal (hlow_pt c))
    have hne_top : PaperLib.UnitAddTorus.eBestTrigCubeApproxLinfty (toCont (d' + 1) r hθ hEmb) M ≠
      ⊤ := by
      obtain ⟨B, hB_pos, hB⟩ := exists_toCont_bound (d' + 1) r hθ hEmb
      rw [PaperLib.UnitAddTorus.eBestTrigCubeApproxLinfty_def]
      exact ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := B)) (iSup_le fun f ↦
        iInf_le_of_le 0 (by
          rw [hen_cm]
          have h0 : (∑ k ∈ PaperLib.UnitAddTorus.cubeFinset (d' + 1) M,
              (0 : (Fin (d' + 1) → ℤ) → ℂ) k • UnitAddTorus.mFourier k) = 0 :=
            Finset.sum_eq_zero fun _ _ ↦ by simp [zero_smul]
          rw [h0, sub_zero]
          exact ENNReal.ofReal_le_ofReal ((hB f.1).trans (mul_le_of_le_one_right hB_pos.le f.2))))
    have hto : ((L_set.card : ℝ) / 3) * B_norm⁻¹ ≤
        (PaperLib.UnitAddTorus.eBestTrigCubeApproxLinfty (toCont (d' + 1) r hθ hEmb) M).toReal :=
      (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
        (he_ge.trans_eq (ENNReal.ofReal_toReal hne_top).symm)
    have h1_inv : 0 ≤ 1 - PaperLib.NormedSpace.invExponent θ := by
      have : PaperLib.NormedSpace.invExponent θ ≤ 1 := by
        rcases eq_or_ne θ ⊤ with rfl | hθtop
        · rw [PaperLib.NormedSpace.invExponent_top]; norm_num
        · rw [PaperLib.NormedSpace.invExponent_of_ne_top hθtop,
          div_le_one (ENNReal.toReal_pos hθ.ne' hθtop)]
          exact (ENNReal.toReal_le_toReal ENNReal.one_ne_top hθtop).mpr h1θ.le
      linarith
    have hM_le_L : (M : ℝ) ≤ L_set.card := by
      rw [hL_card]; push_cast; linarith [show (0 : ℝ) ≤ M from Nat.cast_nonneg M]
    have hpow_L : (M : ℝ) ^ (1 - PaperLib.NormedSpace.invExponent θ) ≤
        (L_set.card : ℝ) ^ (1 - PaperLib.NormedSpace.invExponent θ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg M) hM_le_L h1_inv
    have hlow_eq : C_low * (M : ℝ) ^ (-(r - 1 + PaperLib.NormedSpace.invExponent θ)) ≤
        ((L_set.card : ℝ) / 3) * B_norm⁻¹ := by
      have hL_pos : (0 : ℝ) < L_set.card := by rw [hL_card]; positivity
      have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
      calc C_low * (M : ℝ) ^ (-(r - 1 + PaperLib.NormedSpace.invExponent θ))
          = (3 : ℝ)⁻¹ * (6 : ℝ) ^ (-r) *
              ((M : ℝ) ^ (-r) * (M : ℝ) ^ (1 - PaperLib.NormedSpace.invExponent θ)) := by
            dsimp only [C_low]
            rw [← Real.rpow_add hM_pos,
              show -r + (1 - PaperLib.NormedSpace.invExponent θ) =
                -(r - 1 + PaperLib.NormedSpace.invExponent θ) by ring,
              mul_assoc]
        _ = (3 : ℝ)⁻¹ * ((6 : ℝ) ^ (-r) * (M : ℝ) ^ (-r)) *
              (M : ℝ) ^ (1 - PaperLib.NormedSpace.invExponent θ) := by ring
        _ = (3 : ℝ)⁻¹ * (6 * (M : ℝ)) ^ (-r) * (M : ℝ) ^ (1 -
          PaperLib.NormedSpace.invExponent θ) := by
            rw [Real.mul_rpow (by norm_num) hM_pos.le]
        _ ≤ (3 : ℝ)⁻¹ * (6 * (M : ℝ)) ^ (-r) *
              (L_set.card : ℝ) ^ (1 - PaperLib.NormedSpace.invExponent θ) :=
            mul_le_mul_of_nonneg_left hpow_L (by positivity)
        _ = ((L_set.card : ℝ) / 3) * B_norm⁻¹ := by
            dsimp only [B_norm]
            rw [mul_inv, Real.rpow_sub hL_pos, Real.rpow_one, div_eq_mul_inv,
              Real.rpow_neg (by positivity)]
            ring
    calc (M : ℝ) ^ (-(r - 1 + PaperLib.NormedSpace.invExponent θ))
        = C_low⁻¹ * (C_low * (M : ℝ) ^ (-(r - 1 + PaperLib.NormedSpace.invExponent θ))) := by
          rw [← mul_assoc, inv_mul_cancel₀ hC_low.ne', one_mul]
      _ ≤ C_low⁻¹ * (PaperLib.UnitAddTorus.eBestTrigCubeApproxLinfty (toCont (d' +
        1) r hθ hEmb) M).toReal :=
          mul_le_mul_of_nonneg_left (hlow_eq.trans hto) (by positivity)

end Papers.arxiv_2611_12558
