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

public import Papers.arxiv_2611_12558.Defs
public import Papers.arxiv_2611_12558.Embeddings
public import Papers.arxiv_2611_12558.HarmonicAnalysis
public import Papers.arxiv_2611_12558.TrigApproxTail
public import Papers.arxiv_2611_12558.HarmonicAndApprox
public import Papers.arxiv_2611_12558.GelfandBlocks
public import Papers.arxiv_2611_12558.WienerGelfand
public import Papers.arxiv_2611_12558.WienerGelfandSubtwoAux

import Mathlib.Data.Nat.Log

/-!
# Sparse Fourier Sampling Bound and Best $m$-Term Approximation in Wiener Spaces

This file formalizes the first two ingredients of Section 7 (`sec:samp_Lq`) of arXiv:2611.12558v1:
- `samplingWidthLp_le_msu` (`prop:samp_A1`): Moeller--Stasyuk--Ullrich (2026, Thm. 3.7) sparse
  Fourier sampling upper bound (`PaperLib.UnitAddTorus.msu_samplingWidthLp_le`, with explicit
  `C₀ ≥ 1` and `d ≥ 1, m ≥ 3, M ≥ 3` guards documented in `README.md`).
- `eBestMTermWienerTo`, `eBestMTermWiener_toCont_eq`: general `σ_m(A^r_θ)_{A_η}` width matching
  `PaperLib.UnitAddTorus.eBestMTermWiener` at `η = 1`.
- `bestMTerm_wiener_asymp` (`prop:bestm_ca`): sharp asymptotics
  `σ_m(A^r_θ)_{A_η} ≍ m^{1/η - 1/θ - r} (log m)^{(d - 1) r}` for all `0 < θ, η ≤ ∞` and
  `r > (1/η - 1/θ)_+`, proved under standard Lean axioms via `eBestTrigApprox_wiener_hypCross_asymp`
  (when `η ≤ θ`) and a finite-set Stechkin thresholding lemma (when `θ < η`).
-/

noncomputable section

open MeasureTheory Filter Finset
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2611_12558

public section

/-! ### 1. Moeller--Stasyuk--Ullrich Sparse Sampling Inequality (`prop:samp_A1`) -/

/-- **Proposition `prop:samp_A1`** (Moeller--Stasyuk--Ullrich 2026, Theorem 3.7): for every
`d ≥ 1` and quasi-norm modulus `K : ℝ`, there exist constants `C₀ ≥ 1` and `C > 0` depending only
on `(d, K)` such that for every `K`-quasi-normed space `X` continuously mapped into `C(𝕋^d, ℂ)`
with bounded unit ball, `2 ≤ q ≤ ∞`, and `m, M ≥ 3`, with
`n = C₀ * ⌈m * d * (log m)^2 * log M⌉`,
`ϱ_n(X)_{L_q} ≤ C * m^(1/2 - 1/q) * (m^(-1/2) * σ_m(X)_A + E_{[-M, M]^d}(X)_{L_∞})`. -/
theorem samplingWidthLp_le_msu :
    ∀ {d : ℕ} {K : ℝ}, 1 ≤ d →
      ∃ C₀ : ℕ, 1 ≤ C₀ ∧ ∃ C : ℝ, 0 < C ∧
        ∀ {X : Type*} [AddCommGroup X] [Module ℂ X] [Norm X],
          NormedSpace.IsQuasiNorm ℂ X K →
          ∀ (toCont : X →ₗ[ℂ] C(UnitAddTorus (Fin d), ℂ)),
          (∃ B : ℝ, ∀ f : X, ‖f‖ ≤ 1 → ‖toCont f‖ ≤ B) →
          ∀ {q : ℝ≥0∞} [Fact (1 ≤ q)], 2 ≤ q →
            ∀ {m M : ℕ}, 3 ≤ m → 3 ≤ M →
              let n : ℕ := C₀ * Nat.ceil ((m : ℝ) * d * (Real.log m) ^ 2 * Real.log M)
              let p : ℝ := PaperLib.NormedSpace.invExponent q
              PaperLib.UnitAddTorus.eBestMTermWiener toCont m ≠ ⊤ →
              PaperLib.UnitAddTorus.eBestTrigCubeApproxLinfty toCont M ≠ ⊤ →
              PaperLib.UnitAddTorus.samplingWidthLp toCont q n ≤
                C * (m : ℝ) ^ (1 / 2 - p) *
                  ((m : ℝ) ^ (-1 / 2 : ℝ) *
                      (PaperLib.UnitAddTorus.eBestMTermWiener toCont m).toReal +
                    (PaperLib.UnitAddTorus.eBestTrigCubeApproxLinfty toCont M).toReal) :=
  PaperLib.UnitAddTorus.msu_samplingWidthLp_le

/-! ### 2. General Best $m$-Term Width in Wiener Spaces and Stechkin's Lemma -/

/-- Extended-valued best `m`-term trigonometric approximation width `σ_m(A^r_θ)_{A_η}` for
`0 < θ, η ≤ ∞` and `HasWeightedEmbedding θ η r`. -/
def eBestMTermWienerTo (d : ℕ) (r : ℝ) {θ η : ℝ≥0∞} (hθ : 0 < θ) (hη : 0 < η)
    (hEmb : HasWeightedEmbedding θ η (r - 0)) (m : ℕ) : ℝ≥0∞ :=
  ⨆ f : {f : WeightedWienerSpace d r θ // ‖f‖ ≤ 1},
    ⨅ c : {c : (Fin d → ℤ) →₀ ℂ // c.support.card ≤ m},
      ENNReal.ofReal ‖embedSpace d hθ hη hEmb f.1 - trigToWiener d 0 hη c.1‖

theorem eBestMTermWienerTo_def (d : ℕ) (r : ℝ) {θ η : ℝ≥0∞} (hθ : 0 < θ) (hη : 0 < η)
    (hEmb : HasWeightedEmbedding θ η (r - 0)) (m : ℕ) :
    eBestMTermWienerTo d r hθ hη hEmb m =
      ⨆ f : {f : WeightedWienerSpace d r θ // ‖f‖ ≤ 1},
        ⨅ c : {c : (Fin d → ℤ) →₀ ℂ // c.support.card ≤ m},
          ENNReal.ofReal ‖embedSpace d hθ hη hEmb f.1 - trigToWiener d 0 hη c.1‖ := (rfl)

theorem mFourierCoeff_sub_trigToWiener {d : ℕ} {r : ℝ} {θ : ℝ≥0∞} (hθ : 0 < θ)
    (f : WeightedWienerSpace d r θ) (c : (Fin d → ℤ) →₀ ℂ) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff ((f - trigToWiener d r hθ c).toLpOne : UnitAddTorus (Fin d) → ℂ) k =
      UnitAddTorus.mFourierCoeff f.toLpOne k - c k := by
  have h1 : ((f - trigToWiener d r hθ c).toLpOne : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume]
      (f.toLpOne : UnitAddTorus (Fin d) → ℂ) -
        ((trigToWiener d r hθ c).toLpOne : UnitAddTorus (Fin d) → ℂ) := by
    rw [WeightedWienerSpace.toLpOne_sub]
    exact Lp.coeFn_sub _ _
  rw [WeightedWienerSpace.mFourierCoeff_ae_eq h1,
    mFourierCoeff_sub_eq ((Lp.memLp _).integrable le_rfl) ((Lp.memLp _).integrable le_rfl) k,
    trigToWiener_toLpOne,
    WeightedWienerSpace.mFourierCoeff_ae_eq (ContinuousMap.coeFn_toLp _ _),
    mFourierCoeff_trigToCont]

private theorem mFourierCoeff_finset_mFourier (d : ℕ) (c : (Fin d → ℤ) →₀ ℂ) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff
      (fun x : UnitAddTorus (Fin d) ↦ ∑ j ∈ c.support, c j * UnitAddTorus.mFourier j x) k =
      c k := by
  have heq : (fun x : UnitAddTorus (Fin d) ↦ ∑ j ∈ c.support, c j * UnitAddTorus.mFourier j x) =
      (trigToCont d c : UnitAddTorus (Fin d) → ℂ) := by
    ext x; simp [trigToCont_apply]
  rw [heq, mFourierCoeff_trigToCont]

/-- At `η = 1`, `PaperLib.UnitAddTorus.eBestMTermWiener (toCont d r hθ hEmb) m` agrees with
`eBestMTermWienerTo d r hθ zero_lt_one hEmb0 m`. -/
theorem eBestMTermWiener_toCont_eq {d : ℕ} {r : ℝ} {θ : ℝ≥0∞} (hθ : 0 < θ)
    (hEmb : HasWeightedEmbedding θ 1 r) (hEmb0 : HasWeightedEmbedding θ 1 (r - 0)) (m : ℕ) :
    PaperLib.UnitAddTorus.eBestMTermWiener (toCont d r hθ hEmb) m =
      eBestMTermWienerTo d r hθ zero_lt_one hEmb0 m := by
  rw [PaperLib.UnitAddTorus.eBestMTermWiener_def, eBestMTermWienerTo_def]
  refine iSup_congr fun f ↦ iInf_congr fun c ↦ ?_
  have hc_coeff (k : Fin d → ℤ) :
      UnitAddTorus.mFourierCoeff (fun x ↦ toCont d r hθ hEmb f.1 x -
        ∑ j ∈ c.1.support, c.1 j * UnitAddTorus.mFourier j x) k =
      UnitAddTorus.mFourierCoeff f.1.toLpOne k - c.1 k := by
    have h1 : Integrable (toCont d r hθ hEmb f.1 : UnitAddTorus (Fin d) → ℂ) volume :=
      (toCont d r hθ hEmb f.1).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    have h2 : Integrable (fun x : UnitAddTorus (Fin d) ↦
        ∑ j ∈ c.1.support, c.1 j * UnitAddTorus.mFourier j x) volume :=
      (by continuity : Continuous (fun x : UnitAddTorus (Fin d) ↦
        ∑ j ∈ c.1.support, c.1 j * UnitAddTorus.mFourier j x)).integrable_of_hasCompactSupport
          (.of_compactSpace _)
    have hsub : (fun x : UnitAddTorus (Fin d) ↦ toCont d r hθ hEmb f.1 x -
        ∑ j ∈ c.1.support, c.1 j * UnitAddTorus.mFourier j x) =
        (toCont d r hθ hEmb f.1 : UnitAddTorus (Fin d) → ℂ) -
          (fun x ↦ ∑ j ∈ c.1.support, c.1 j * UnitAddTorus.mFourier j x) := rfl
    rw [hsub, mFourierCoeff_sub_eq h1 h2 k, mFourierCoeff_finset_mFourier]
    congr 1
    rw [← WeightedWienerSpace.mFourierCoeff_ae_eq
      (ContinuousMap.coeFn_toLp (p := 1) (μ := volume) (𝕜 := ℂ) (toCont d r hθ hEmb f.1)) k,
      toLp_one_toCont]
  rw [PaperLib.UnitAddTorus.wienerENorm_def]
  have hnorm_eq :
      ENNReal.ofReal ‖embedSpace d hθ zero_lt_one hEmb0 f.1 - trigToWiener d 0 zero_lt_one c.1‖ =
      ∑' k : Fin d → ℤ, ‖UnitAddTorus.mFourierCoeff f.1.toLpOne k - c.1 k‖ₑ := by
    have hcoeff (k : Fin d → ℤ) :
        UnitAddTorus.mFourierCoeff ((embedSpace d hθ zero_lt_one hEmb0 f.1 -
          trigToWiener d 0 zero_lt_one c.1).toLpOne : UnitAddTorus (Fin d) → ℂ) k =
        UnitAddTorus.mFourierCoeff f.1.toLpOne k - c.1 k := by
      rw [mFourierCoeff_sub_trigToWiener zero_lt_one, embedSpace_apply]
    have hnorm_real :
        ‖embedSpace d hθ zero_lt_one hEmb0 f.1 - trigToWiener d 0 zero_lt_one c.1‖ =
        ∑' k : Fin d → ℤ, ‖UnitAddTorus.mFourierCoeff f.1.toLpOne k - c.1 k‖ := by
      rw [← WeightedWienerSpace.norm_coeffMap zero_lt_one, lp.norm_eq_tsum_rpow (by simp)]
      simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one]
      exact tsum_congr fun k ↦ by
        rw [WeightedWienerSpace.coeffMap_apply, Real.rpow_zero, Complex.ofReal_one, one_mul, hcoeff]
    have hsum : Summable (fun k : Fin d → ℤ ↦
        ‖UnitAddTorus.mFourierCoeff f.1.toLpOne k - c.1 k‖) := by
      have hf := summable_mFourierCoeff_of_mem hθ hEmb f.1
      have hc : Summable (fun k : Fin d → ℤ ↦ ‖c.1 k‖) :=
        summable_of_ne_finset_zero (s := c.1.support) fun k hk ↦ by
          simp [Finsupp.notMem_support_iff.mp hk]
      exact (hf.add hc).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ norm_sub_le _ _
    rw [hnorm_real, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsum]
    exact tsum_congr fun k ↦ by rw [← ofReal_norm]
  rw [hnorm_eq]
  exact tsum_congr fun k ↦ by rw [hc_coeff k]

theorem stechkin_finset {α : Type*} [DecidableEq α] (S : Finset α) (x : α → ℂ)
    {θ η : ℝ≥0∞} (hθ : 0 < θ) (hθη : θ < η) {m : ℕ} (hm : 1 ≤ m) :
    ∃ T ⊆ S, T.card ≤ m ∧
      (∀ (_hηtop : η = ⊤), ∀ j ∈ S \ T,
        ‖x j‖ ≤ (m : ℝ) ^ (-1 / θ.toReal) *
          (∑ i ∈ S, ‖x i‖ ^ θ.toReal) ^ (1 / θ.toReal)) ∧
      (∀ (_hηtop : η ≠ ⊤),
        (∑ j ∈ S \ T, ‖x j‖ ^ η.toReal) ^ (1 / η.toReal) ≤
          (m : ℝ) ^ (1 / η.toReal - 1 / θ.toReal) *
            (∑ i ∈ S, ‖x i‖ ^ θ.toReal) ^ (1 / θ.toReal)) := by
  have hθtop : θ ≠ ⊤ := (lt_of_lt_of_le hθη le_top).ne
  have hθt : 0 < θ.toReal := ENNReal.toReal_pos hθ.ne' hθtop
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  by_cases hSm : S.card ≤ m
  · refine ⟨S, Subset.rfl, hSm, fun _ j hj ↦ ?_, fun hηtop ↦ ?_⟩
    · simp only [sdiff_self, Finset.bot_eq_empty, Finset.notMem_empty] at hj
    · have hηt : 0 < η.toReal := ENNReal.toReal_pos (lt_trans hθ hθη).ne' hηtop
      rw [sdiff_self, Finset.bot_eq_empty, Finset.sum_empty,
        Real.zero_rpow (one_div_ne_zero hηt.ne')]
      positivity
  · have hmS : m ≤ S.card := le_of_not_ge hSm
    have hne : (S.powersetCard m).Nonempty := Finset.powersetCard_nonempty.mpr hmS
    obtain ⟨T, hT_mem, hT_max⟩ := Finset.exists_max_image (S.powersetCard m)
      (fun U ↦ ∑ i ∈ U, ‖x i‖ ^ θ.toReal) hne
    rw [Finset.mem_powersetCard] at hT_mem
    obtain ⟨hTS, hTcard⟩ := hT_mem
    have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
    have hpt : ∀ j ∈ S \ T, ‖x j‖ ≤ (m : ℝ) ^ (-1 / θ.toReal) *
        (∑ i ∈ S, ‖x i‖ ^ θ.toReal) ^ (1 / θ.toReal) := by
      intro j hj
      rw [Finset.mem_sdiff] at hj
      have hjS : j ∈ S := hj.1
      have hjT : j ∉ T := hj.2
      have hij : ∀ i ∈ T, ‖x j‖ ≤ ‖x i‖ := by
        intro i hiT
        let T' := insert j (T.erase i)
        have hT'S : T' ⊆ S := insert_subset_iff.mpr ⟨hjS, (erase_subset _ _).trans hTS⟩
        have hj_not_erase : j ∉ T.erase i := fun h ↦ hjT (mem_of_mem_erase h)
        have hT'card : T'.card = m := by
          rw [card_insert_of_notMem hj_not_erase, card_erase_of_mem hiT]; omega
        have hT'mem : T' ∈ S.powersetCard m := mem_powersetCard.mpr ⟨hT'S, hT'card⟩
        have hmax := hT_max T' hT'mem
        rw [sum_insert hj_not_erase] at hmax
        have hT_split : ∑ u ∈ T, ‖x u‖ ^ θ.toReal =
            ‖x i‖ ^ θ.toReal + ∑ u ∈ T.erase i, ‖x u‖ ^ θ.toReal :=
          (Finset.add_sum_erase T (fun u ↦ ‖x u‖ ^ θ.toReal) hiT).symm
        rw [hT_split] at hmax
        have hrpow_le : ‖x j‖ ^ θ.toReal ≤ ‖x i‖ ^ θ.toReal := by linarith
        exact (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hθt).mp hrpow_le
      have hm_le : (m : ℝ) * ‖x j‖ ^ θ.toReal ≤ ∑ i ∈ S, ‖x i‖ ^ θ.toReal := by
        calc (m : ℝ) * ‖x j‖ ^ θ.toReal
            = ∑ _i ∈ T, ‖x j‖ ^ θ.toReal := by rw [sum_const, hTcard, nsmul_eq_mul]
          _ ≤ ∑ i ∈ T, ‖x i‖ ^ θ.toReal :=
              sum_le_sum fun i hi ↦ Real.rpow_le_rpow (norm_nonneg _) (hij i hi) hθt.le
          _ ≤ ∑ i ∈ S, ‖x i‖ ^ θ.toReal :=
              sum_le_sum_of_subset_of_nonneg hTS fun _ _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
      have hdiv : ‖x j‖ ^ θ.toReal ≤ (m : ℝ)⁻¹ * ∑ i ∈ S, ‖x i‖ ^ θ.toReal := by
        rw [inv_mul_eq_div, le_div_iff₀ hm_pos, mul_comm]; exact hm_le
      have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hdiv
        (by positivity : 0 ≤ 1 / θ.toReal)
      rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hθt.ne', Real.rpow_one,
        Real.mul_rpow (inv_nonneg.mpr hm_pos.le)
          (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.rpow_neg_one, ← Real.rpow_mul hm_pos.le] at hrpow
      simpa [neg_one_mul, one_div, neg_div] using hrpow
    refine ⟨T, hTS, hTcard.le, fun _ ↦ hpt, fun hηtop ↦ ?_⟩
    have hηt : 0 < η.toReal := ENNReal.toReal_pos (lt_trans hθ hθη).ne' hηtop
    have hθ_lt_η : θ.toReal < η.toReal := ENNReal.toReal_strict_mono hηtop hθη
    set S_θ : ℝ := ∑ i ∈ S, ‖x i‖ ^ θ.toReal
    have hS_θ_nn : 0 ≤ S_θ := sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    have hterm_le (j : α) (hj : j ∈ S \ T) :
        ‖x j‖ ^ η.toReal ≤
          ((m : ℝ) ^ (-1 / θ.toReal) * S_θ ^ (1 / θ.toReal)) ^ (η.toReal - θ.toReal) *
            ‖x j‖ ^ θ.toReal := by
      have hsplit : ‖x j‖ ^ η.toReal = ‖x j‖ ^ (η.toReal - θ.toReal) * ‖x j‖ ^ θ.toReal := by
        by_cases hx0 : ‖x j‖ = 0
        · simp [hx0, hηt.ne', hθt.ne']
        · rw [← Real.rpow_add (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0))]
          congr 1; ring
      rw [hsplit]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
      exact Real.rpow_le_rpow (norm_nonneg _) (hpt j hj) (sub_nonneg.mpr hθ_lt_η.le)
    have hsum_le : ∑ j ∈ S \ T, ‖x j‖ ^ η.toReal ≤
        ((m : ℝ) ^ (-1 / θ.toReal) * S_θ ^ (1 / θ.toReal)) ^ (η.toReal - θ.toReal) * S_θ := by
      calc ∑ j ∈ S \ T, ‖x j‖ ^ η.toReal
          ≤ ∑ j ∈ S \ T,
              ((m : ℝ) ^ (-1 / θ.toReal) * S_θ ^ (1 / θ.toReal)) ^ (η.toReal - θ.toReal) *
                ‖x j‖ ^ θ.toReal := sum_le_sum hterm_le
        _ = ((m : ℝ) ^ (-1 / θ.toReal) * S_θ ^ (1 / θ.toReal)) ^ (η.toReal - θ.toReal) *
              ∑ j ∈ S \ T, ‖x j‖ ^ θ.toReal := (mul_sum _ _ _).symm
        _ ≤ ((m : ℝ) ^ (-1 / θ.toReal) * S_θ ^ (1 / θ.toReal)) ^ (η.toReal - θ.toReal) * S_θ :=
            mul_le_mul_of_nonneg_left
              (sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ ↦
                Real.rpow_nonneg (norm_nonneg _) _)
              (Real.rpow_nonneg (by positivity) _)
    have hrpow := Real.rpow_le_rpow (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      hsum_le (by positivity : 0 ≤ 1 / η.toReal)
    refine hrpow.trans_eq ?_
    rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _) hS_θ_nn,
      ← Real.rpow_mul (by positivity),
      Real.mul_rpow (Real.rpow_nonneg hm_pos.le _) (Real.rpow_nonneg hS_θ_nn _),
      ← Real.rpow_mul hm_pos.le, ← Real.rpow_mul hS_θ_nn]
    have hm_exp : -1 / θ.toReal * ((η.toReal - θ.toReal) * (1 / η.toReal)) =
        1 / η.toReal - 1 / θ.toReal := by
      field_simp [hθt.ne', hηt.ne']; ring
    rw [hm_exp, mul_assoc, ← Real.rpow_add' hS_θ_nn (by positivity)]
    congr 2
    field_simp [hθt.ne', hηt.ne']; ring

private theorem pow_clog_pred_lt {m : ℕ} (hm : 2 ≤ m) :
    2 ^ (Nat.clog 2 m - 1) < m := by
  have h1 : 1 ≤ Nat.clog 2 m := by
    by_contra h0
    have hcz : Nat.clog 2 m = 0 := by omega
    have : m ≤ 2 ^ 0 := hcz ▸ Nat.le_pow_clog one_lt_two m
    omega
  by_contra hge
  have hm_le : m ≤ 2 ^ (Nat.clog 2 m - 1) := le_of_not_gt hge
  have hcl := (Nat.clog_le_iff_le_pow one_lt_two).mpr hm_le
  omega

private theorem logb2_nat_clog_asymp :
    AsympEq (fun m : ℕ ↦ (Nat.clog 2 m : ℝ)) (fun m : ℕ ↦ Real.log m) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [asympEq_iff]
  refine ⟨(asympLe_iff _ _).mpr ⟨2 / Real.log 2, by positivity, 4, fun m hm ↦ ?_⟩,
    (asympLe_iff _ _).mpr ⟨Real.log 2, hlog2, 4, fun m hm ↦ ?_⟩⟩
  · have hm2 : 2 ≤ m := by omega
    have hlt : 2 ^ (Nat.clog 2 m - 1) < m := pow_clog_pred_lt hm2
    have h1 : ((Nat.clog 2 m - 1 : ℕ) : ℝ) * Real.log 2 < Real.log m := by
      have hpow_pos : (0 : ℝ) < (2 ^ (Nat.clog 2 m - 1) : ℕ) := by positivity
      calc ((Nat.clog 2 m - 1 : ℕ) : ℝ) * Real.log 2
          = Real.log ((2 ^ (Nat.clog 2 m - 1) : ℕ) : ℝ) := by
            rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
        _ < Real.log m := Real.log_lt_log hpow_pos (by exact_mod_cast hlt)
    have h2_le_clog : 2 ≤ Nat.clog 2 m := by
      by_contra hlt'
      have h1_le : Nat.clog 2 m ≤ 1 := by omega
      have hpow : m ≤ 2 ^ 1 := (Nat.le_pow_clog one_lt_two m).trans
        (Nat.pow_le_pow_right (by norm_num) h1_le)
      omega
    have h1' : (Nat.clog 2 m : ℝ) ≤ 2 * ((Nat.clog 2 m - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : Nat.clog 2 m ≤ 2 * (Nat.clog 2 m - 1))
    calc (Nat.clog 2 m : ℝ)
        ≤ 2 * ((Nat.clog 2 m - 1 : ℕ) : ℝ) := h1'
      _ ≤ 2 * (Real.log m / Real.log 2) := by
          have : ((Nat.clog 2 m - 1 : ℕ) : ℝ) < Real.log m / Real.log 2 :=
            (lt_div_iff₀ hlog2).mpr h1
          linarith
      _ = 2 / Real.log 2 * Real.log m := by ring
  · have hle : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog one_lt_two m
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hlog_le : Real.log m ≤ Real.log ((2 ^ Nat.clog 2 m : ℕ) : ℝ) :=
      Real.log_le_log hm_pos (by exact_mod_cast hle)
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog_le
    linarith

/-- Unique hyperbolic layer index `‖m‖₁` such that `k ∈ I_m ⊂ hypLayer d ‖m‖₁`. -/
noncomputable def hyperIndex (d : ℕ) (k : Fin d → ℤ) : ℕ :=
  UnitAddTorus.dyadicIndexNorm (Classical.choose (existsUnique_dyadicIntBox d k).exists)

theorem mem_hypLayer_hyperIndex (d : ℕ) (k : Fin d → ℤ) :
    k ∈ hypLayer d (hyperIndex d k) := by
  exact mem_hypLayer.mpr ⟨_, rfl, Classical.choose_spec (existsUnique_dyadicIntBox d k).exists⟩

theorem mem_hypLayer_of_notMem_hypCross' {d M : ℕ} {k : Fin d → ℤ}
    (hk : k ∉ hypCross d M) : ∃ j : ℕ, M + 1 ≤ j ∧ k ∈ hypLayer d j := by
  have hkex := mem_hypLayer_hyperIndex d k
  refine ⟨hyperIndex d k, ?_, hkex⟩
  by_contra hle
  exact hk (mem_hypCross.mpr ⟨hyperIndex d k, by omega, hkex⟩)

theorem hypLayer_disjoint_of_ne {d i j : ℕ} (hij : i ≠ j) :
    _root_.Disjoint (hypLayer d i) (hypLayer d j) := by
  rw [Finset.disjoint_left]
  intro k hki hkj
  obtain ⟨m₁, hm₁, hk₁⟩ := mem_hypLayer.mp hki
  obtain ⟨m₂, hm₂, hk₂⟩ := mem_hypLayer.mp hkj
  have hm_eq : m₁ = m₂ := (existsUnique_dyadicIntBox d k).unique hk₁ hk₂
  exact hij (by rw [← hm₁, hm_eq, hm₂])

theorem quasiOpENorm_embedSpace_lt_top (d : ℕ) {r : ℝ} {θ η : ℝ≥0∞}
    (hθ : 0 < θ) (hη : 0 < η) (hEmb : HasWeightedEmbedding θ η (r - 0)) :
    PaperLib.NormedSpace.quasiOpENorm (embedSpace d hθ hη hEmb) < ⊤ := by
  rw [← quasiGelfandNumber_zero_eq, quasiGelfandNumber_embedSpace_eq d hθ hη le_rfl hEmb,
    quasiGelfandNumber_zero_eq]
  exact quasiOpENorm_diagOp_lt_top d (r - 0) hθ hη hEmb

theorem bestMTerm_wiener_lower {d : ℕ} (hd : 1 ≤ d) {r : ℝ} {θ η : ℝ≥0∞}
    (hθ : 0 < θ) (hη : 0 < η) (hr_pos : 0 < r) (hEmb0 : HasWeightedEmbedding θ η (r - 0)) :
    AsympLe
      (fun m ↦ (m : ℝ) ^ (PaperLib.NormedSpace.invExponent η - PaperLib.NormedSpace.invExponent θ -
        r) *
        (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r))
      (fun m ↦ (eBestMTermWienerTo d r hθ hη hEmb0 m).toReal) := by
  obtain ⟨c_lc, C_lc, hc_lc, hC_lc, hlc⟩ := layerCard_asymp d hd
  obtain ⟨n₀, hn₀⟩ := invLayerIndex_bounds d hd
  obtain ⟨Ca, hCa, na, hna⟩ := (asympLe_iff _ _).mp
    ((asympEq_iff _ _).mp (rpow_invLayerIndex_asymp d hd (-1))).2
  obtain ⟨Cd, hCd, nd, hnd⟩ := (asympLe_iff _ _).mp
    ((asympEq_iff _ _).mp (invLayerIndex_rpow_asymp d hd ((d - 1 : ℕ) : ℝ))).2
  obtain ⟨Ca_u, hCa_u, na_u, hna_u⟩ := (asympLe_iff _ _).mp
    ((asympEq_iff _ _).mp (rpow_invLayerIndex_asymp d hd (-1))).1
  obtain ⟨Cd_u, hCd_u, nd_u, hnd_u⟩ := (asympLe_iff _ _).mp
    ((asympEq_iff _ _).mp (invLayerIndex_rpow_asymp d hd ((d - 1 : ℕ) : ℝ))).1
  obtain ⟨C_rL, hCrL, nrL, hnrL⟩ := (asympLe_iff _ _).mp
    ((asympEq_iff _ _).mp (rpow_invLayerIndex_asymp d hd r)).2
  obtain ⟨C_clog, hCclog, nclog, hnclog⟩ := (asympLe_iff _ _).mp
    ((asympEq_iff _ _).mp logb2_nat_clog_asymp).1
  have hc_low_pos : 0 < c_lc / (Ca * Cd) := by positivity
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (Real.logb 2 (2 / (c_lc / (Ca * Cd))) + 1)
  have h2k0 : 2 ≤ (c_lc / (Ca * Cd)) * (2 : ℝ) ^ (k₀ : ℕ) := by
    have h1 : Real.logb 2 (2 / (c_lc / (Ca * Cd))) < (k₀ : ℝ) := by linarith
    have h2_pos : 0 < 2 / (c_lc / (Ca * Cd)) := by positivity
    have h2 : 2 / (c_lc / (Ca * Cd)) < (2 : ℝ) ^ (k₀ : ℝ) := by
      rw [← Real.rpow_logb two_pos (by norm_num) h2_pos]
      exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two h1
    rw [Real.rpow_natCast] at h2
    exact ((div_lt_iff₀ hc_low_pos).mp h2).le.trans_eq (mul_comm _ _)
  let n_fn : ℕ → ℕ := fun m ↦ Nat.clog 2 m + k₀
  let L_fn : ℕ → ℕ := fun m ↦ invLayerIndex d (n_fn m)
  let N_star : ℕ := max (max (max n₀ na) (max nd na_u)) (max (max nd_u nrL) 4)
  let m₀ : ℕ := max (2 ^ N_star) (max nclog 4)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn_log : ∀ m : ℕ, m₀ ≤ m →
      Real.log m ≤ (n_fn m : ℝ) * Real.log 2 ∧
        (n_fn m : ℝ) ≤ (2 / Real.log 2 + (k₀ : ℝ) / Real.log 2) * Real.log m := by
    intro m hm
    have hm_cl : nclog ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
    have hm4 : 4 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hlog_ge : Real.log 2 ≤ Real.log m :=
      Real.log_le_log zero_lt_two (by exact_mod_cast (by omega : 2 ≤ m))
    have h1 : Real.log m ≤ (Nat.clog 2 m : ℝ) * Real.log 2 := by
      have hle : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog one_lt_two m
      have := Real.log_le_log hm_pos (by exact_mod_cast hle : (m : ℝ) ≤ (2 ^ Nat.clog 2 m : ℕ))
      rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at this
    have h2 : Real.log m ≤ (n_fn m : ℝ) * Real.log 2 := by
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ hlog2_pos.le)
      exact_mod_cast Nat.le_add_right (Nat.clog 2 m) k₀
    have h3 : (n_fn m : ℝ) ≤ (2 / Real.log 2 + (k₀ : ℝ) / Real.log 2) * Real.log m := by
      have h2_le_clog : 2 ≤ Nat.clog 2 m := by
        by_contra hlt
        have h1_le : Nat.clog 2 m ≤ 1 := by omega
        have hpow : m ≤ 2 ^ 1 := (Nat.le_pow_clog one_lt_two m).trans
          (Nat.pow_le_pow_right (by norm_num) h1_le)
        omega
      have hlt_m : 2 ^ (Nat.clog 2 m - 1) < m := pow_clog_pred_lt (by omega : 2 ≤ m)
      have hpow_pos : (0 : ℝ) < (2 ^ (Nat.clog 2 m - 1) : ℕ) := by positivity
      have hlog_lt : ((Nat.clog 2 m - 1 : ℕ) : ℝ) * Real.log 2 < Real.log m := by
        calc ((Nat.clog 2 m - 1 : ℕ) : ℝ) * Real.log 2
            = Real.log ((2 ^ (Nat.clog 2 m - 1) : ℕ) : ℝ) := by
              rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
          _ < Real.log m := Real.log_lt_log hpow_pos (by exact_mod_cast hlt_m)
      have hcl_bd : (Nat.clog 2 m : ℝ) ≤ 2 / Real.log 2 * Real.log m := by
        have h1' : (Nat.clog 2 m : ℝ) ≤ 2 * ((Nat.clog 2 m - 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : Nat.clog 2 m ≤ 2 * (Nat.clog 2 m - 1))
        calc (Nat.clog 2 m : ℝ) ≤ 2 * ((Nat.clog 2 m - 1 : ℕ) : ℝ) := h1'
          _ ≤ 2 * (Real.log m / Real.log 2) := by
              have : ((Nat.clog 2 m - 1 : ℕ) : ℝ) < Real.log m / Real.log 2 :=
                (lt_div_iff₀ hlog2_pos).mpr hlog_lt
              linarith
          _ = 2 / Real.log 2 * Real.log m := by ring
      have hk0_le : (k₀ : ℝ) ≤ (k₀ : ℝ) / Real.log 2 * Real.log m := by
        calc (k₀ : ℝ) = (k₀ : ℝ) / Real.log 2 * Real.log 2 := by field_simp [hlog2_pos.ne']
          _ ≤ (k₀ : ℝ) / Real.log 2 * Real.log m :=
              mul_le_mul_of_nonneg_left hlog_ge (by positivity)
      calc (n_fn m : ℝ) = (Nat.clog 2 m : ℝ) + (k₀ : ℝ) := by push_cast [n_fn]; ring
        _ ≤ 2 / Real.log 2 * Real.log m + (k₀ : ℝ) / Real.log 2 * Real.log m :=
            add_le_add hcl_bd hk0_le
        _ = (2 / Real.log 2 + (k₀ : ℝ) / Real.log 2) * Real.log m := by ring
    exact ⟨h2, h3⟩
  have hm_n_ge : ∀ m : ℕ, m₀ ≤ m → N_star ≤ n_fn m := by
    intro m hm
    have hm_pow : 2 ^ N_star ≤ m := le_trans (le_max_left _ _) hm
    have hN_le_clog : N_star ≤ Nat.clog 2 m := by
      by_contra hlt
      have hle : Nat.clog 2 m ≤ N_star - 1 := by omega
      have hpow : m ≤ 2 ^ (N_star - 1) :=
        (Nat.le_pow_clog one_lt_two m).trans (Nat.pow_le_pow_right (by norm_num) hle)
      have hN1 : 2 ^ (N_star - 1) < 2 ^ N_star := by
        have hN_pos : 1 ≤ N_star := le_trans (le_max_right _ _) (le_rfl) |>.trans' (by omega)
        exact Nat.pow_lt_pow_right one_lt_two (by omega)
      omega
    exact hN_le_clog.trans (Nat.le_add_right _ _)
  let δ : ℝ := PaperLib.NormedSpace.invExponent η - PaperLib.NormedSpace.invExponent θ
  let C_hi_N : ℝ := C_lc * (Ca_u * Cd_u) * (2 : ℝ) ^ ((k₀ + 1 : ℕ) : ℝ)
  let C_n_log : ℝ := 2 / Real.log 2 + (k₀ : ℝ) / Real.log 2
  let c_fin : ℝ := (2 : ℝ) ^ (-PaperLib.NormedSpace.invExponent η - r * (d : ℝ)) *
    min (2 ^ δ) (C_hi_N ^ δ) * (C_rL⁻¹ * (Real.log 2) ^ (-((d - 1 : ℕ) : ℝ) * r)) *
      min 1 ((C_n_log * Real.log 2) ^ (-((d - 1 : ℕ) : ℝ) * r))
  have hfin_lt : ∀ m : ℕ, eBestMTermWienerTo d r hθ hη hEmb0 m < ⊤ := fun m ↦ by
    rw [eBestMTermWienerTo_def]
    refine lt_of_le_of_lt (iSup_mono fun f ↦ iInf_le_of_le ⟨0, by simp⟩ ?_)
      ((PaperLib.NormedSpace.quasiOpENorm_def (embedSpace d hθ hη hEmb0)).symm ▸
        quasiOpENorm_embedSpace_lt_top d hθ hη hEmb0)
    rw [map_zero, sub_zero]
  let c_lo_N : ℝ := c_lc / (Ca * Cd) * (2 : ℝ) ^ (k₀ : ℕ)
  have hc_lo_N_ge : 2 ≤ c_lo_N := h2k0
  have h_pos_const : ∃ c_tot : ℝ, 0 < c_tot ∧ ∀ m : ℕ, m₀ ≤ m →
      (m : ℝ) ^ (δ - r) * (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r) ≤
        c_tot * (eBestMTermWienerTo d r hθ hη hEmb0 m).toReal := by
    let c_N_eff : ℝ := min ((2 : ℝ) ^ δ) (C_hi_N ^ δ)
    let c_real : ℝ := (2 : ℝ) ^ (-PaperLib.NormedSpace.invExponent η - r * (d : ℝ)) * c_N_eff *
      C_rL⁻¹ * (2 : ℝ) ^ (-((k₀ + 1 : ℕ) : ℝ) * r) * (Real.log 2) ^ (-((d - 1 : ℕ) : ℝ) * r)
    have hc_real_pos : 0 < c_real := by positivity
    refine ⟨c_real⁻¹, by positivity, fun m hm ↦ ?_⟩
    have hm4 : 4 ≤ m := by dsimp [m₀] at hm; omega
    have hm2 : 2 ≤ m := by omega
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hlog_pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    have hn_N : N_star ≤ n_fn m := hm_n_ge m hm
    have hn₀_le : n₀ ≤ n_fn m := by dsimp [N_star] at hn_N; omega
    have hna_le : na ≤ n_fn m := by dsimp [N_star] at hn_N; omega
    have hnd_le : nd ≤ n_fn m := by dsimp [N_star] at hn_N; omega
    have hnau_le : na_u ≤ n_fn m := by dsimp [N_star] at hn_N; omega
    have hndu_le : nd_u ≤ n_fn m := by dsimp [N_star] at hn_N; omega
    have hnrL_le : nrL ≤ n_fn m := by dsimp [N_star] at hn_N; omega
    set n := n_fn m
    set L := invLayerIndex d n
    have hL1 : 1 ≤ L := (hn₀ n hn₀_le).1
    have hL_pos : (0 : ℝ) < L := by exact_mod_cast hL1
    have hLn_le : (L : ℝ) ≤ n := (hn₀ n hn₀_le).2.2.2.2.1
    have hn_pos : (0 : ℝ) < n := by linarith
    have hm_2n : (m : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 m + 1) ∧
        (2 : ℝ) ^ (Nat.log 2 m + 1) ≤ (2 : ℝ) * m := by
      have h1 : m ≤ 2 ^ (Nat.log 2 m + 1) := (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m).le
      have h2' : 2 ^ (Nat.log 2 m + 1) ≤ 2 * m := by
        rw [pow_succ']; exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2'⟩
    have h2n_lo : (2 : ℝ) ^ (k₀ : ℕ) * m ≤ (2 : ℝ) ^ (n : ℝ) := by
      rw [Real.rpow_natCast]
      have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 m) := by
        exact_mod_cast Nat.le_pow_clog one_lt_two m
      calc (2 : ℝ) ^ (k₀ : ℕ) * (m : ℝ)
          ≤ (2 : ℝ) ^ (k₀ : ℕ) * (2 : ℝ) ^ (Nat.clog 2 m) := by gcongr
        _ = (2 : ℝ) ^ n := by dsimp [n, n_fn]; rw [add_comm, pow_add]
    have h2n_hi : (2 : ℝ) ^ (n : ℝ) ≤ (2 : ℝ) ^ ((k₀ + 1 : ℕ) : ℝ) * m := by
      rw [Real.rpow_natCast, Real.rpow_natCast]
      have hclog_le : Nat.clog 2 m ≤ Nat.log 2 m + 1 :=
        (Nat.clog_le_iff_le_pow one_lt_two).mpr
          (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m).le
      calc (2 : ℝ) ^ n = (2 : ℝ) ^ (k₀ : ℕ) * (2 : ℝ) ^ (Nat.clog 2 m) := by
            dsimp [n, n_fn]; rw [add_comm, pow_add]
        _ ≤ (2 : ℝ) ^ (k₀ : ℕ) * (2 : ℝ) ^ (Nat.log 2 m + 1) := by
            gcongr; norm_num
        _ ≤ (2 : ℝ) ^ (k₀ : ℕ) * (2 * (m : ℝ)) := by gcongr; exact hm_2n.2
        _ = (2 : ℝ) ^ (k₀ + 1 : ℕ) * (m : ℝ) := by rw [pow_succ]; ring
    have h2L_lo : (2 : ℝ) ^ (n : ℝ) * (n : ℝ) ^ (-((d - 1 : ℕ) : ℝ)) ≤
        Ca * (2 : ℝ) ^ (L : ℝ) := by
      simpa [L, n, Real.rpow_natCast, Real.rpow_neg hn_pos.le] using hna n hna_le
    have hnd_inv : (n : ℝ) ^ ((d - 1 : ℕ) : ℝ) ≤ Cd * (L : ℝ) ^ ((d - 1 : ℕ) : ℝ) := by
      simpa [L, n] using hnd n hnd_le
    have h2L_hi : (2 : ℝ) ^ (L : ℝ) ≤
        Ca_u * ((2 : ℝ) ^ (n : ℝ) * (n : ℝ) ^ (-((d - 1 : ℕ) : ℝ))) := by
      simpa [L, n, Real.rpow_natCast, Real.rpow_neg hn_pos.le] using hna_u n hnau_le
    have hLd_hi : (L : ℝ) ^ ((d - 1 : ℕ) : ℝ) ≤
        Cd_u * (n : ℝ) ^ ((d - 1 : ℕ) : ℝ) := by
      simpa [L, n] using hnd_u n hndu_le
    set N : ℕ := layerCard d L
    have hN_lo : 2 * m ≤ N := by
      have hN_ge : c_lc * (2 : ℝ) ^ L * (L : ℝ) ^ ((d - 1 : ℕ) : ℝ) ≤ N := by
        simpa [N, Real.rpow_natCast, mul_assoc] using (hlc L hL1).1
      have h2LL_lo : (2 : ℝ) ^ (n : ℝ) ≤
          (Ca * Cd) * ((2 : ℝ) ^ L * (L : ℝ) ^ ((d - 1 : ℕ) : ℝ)) := by
        have hmul := mul_le_mul h2L_lo
          (show (n : ℝ) ^ ((d - 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ ((d - 1 : ℕ) : ℝ) from le_rfl)
          (by positivity) (by positivity)
        have h1 : (2 : ℝ) ^ (n : ℝ) ≤ Ca * (2 : ℝ) ^ (L : ℝ) * (n : ℝ) ^ ((d - 1 : ℕ) : ℝ) := by
          calc (2 : ℝ) ^ (n : ℝ)
              = ((2 : ℝ) ^ (n : ℝ) * (n : ℝ) ^ (-((d - 1 : ℕ) : ℝ))) *
                  (n : ℝ) ^ ((d - 1 : ℕ) : ℝ) := by
                rw [mul_assoc, ← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero, mul_one]
            _ ≤ (Ca * (2 : ℝ) ^ (L : ℝ)) * (n : ℝ) ^ ((d - 1 : ℕ) : ℝ) := hmul
            _ = Ca * (2 : ℝ) ^ (L : ℝ) * (n : ℝ) ^ ((d - 1 : ℕ) : ℝ) := by ring
        calc (2 : ℝ) ^ (n : ℝ)
            ≤ Ca * (2 : ℝ) ^ (L : ℝ) * (n : ℝ) ^ ((d - 1 : ℕ) : ℝ) := h1
          _ ≤ Ca * (2 : ℝ) ^ (L : ℝ) * (Cd * (L : ℝ) ^ ((d - 1 : ℕ) : ℝ)) := by gcongr
          _ = (Ca * Cd) * ((2 : ℝ) ^ (L : ℝ) * (L : ℝ) ^ ((d - 1 : ℕ) : ℝ)) := by ring
          _ = (Ca * Cd) * ((2 : ℝ) ^ L * (L : ℝ) ^ ((d - 1 : ℕ) : ℝ)) := by rw [Real.rpow_natCast]
      have hreal : (2 * m : ℝ) ≤ (N : ℝ) := by
        calc (2 * m : ℝ) ≤ c_lo_N * (m : ℝ) := mul_le_mul_of_nonneg_right hc_lo_N_ge hm_pos.le
          _ = (c_lc / (Ca * Cd)) * ((2 : ℝ) ^ (k₀ : ℕ) * m) := by dsimp [c_lo_N]; ring
          _ ≤ (c_lc / (Ca * Cd)) * (2 : ℝ) ^ (n : ℝ) := by gcongr
          _ ≤ (c_lc / (Ca * Cd)) * ((Ca * Cd) * ((2 : ℝ) ^ L * (L : ℝ) ^ ((d - 1 : ℕ) : ℝ))) := by
              gcongr
          _ = c_lc * (2 : ℝ) ^ L * (L : ℝ) ^ ((d - 1 : ℕ) : ℝ) := by
              field_simp [(mul_pos hCa hCd).ne']
          _ ≤ N := hN_ge
      exact_mod_cast hreal
    have hN_hi : (N : ℝ) ≤ C_hi_N * m := by
      have hN_le : (N : ℝ) ≤ C_lc * (2 : ℝ) ^ L * (L : ℝ) ^ ((d - 1 : ℕ) : ℝ) := by
        simpa [N, Real.rpow_natCast, mul_assoc] using (hlc L hL1).2
      have h2LL_hi : (2 : ℝ) ^ L * (L : ℝ) ^ ((d - 1 : ℕ) : ℝ) ≤
          (Ca_u * Cd_u) * (2 : ℝ) ^ (n : ℝ) := by
        rw [← Real.rpow_natCast (2 : ℝ) L]
        calc (2 : ℝ) ^ (L : ℝ) * (L : ℝ) ^ ((d - 1 : ℕ) : ℝ)
            ≤ (Ca_u * ((2 : ℝ) ^ (n : ℝ) * (n : ℝ) ^ (-((d - 1 : ℕ) : ℝ)))) *
                (Cd_u * (n : ℝ) ^ ((d - 1 : ℕ) : ℝ)) :=
              mul_le_mul h2L_hi hLd_hi (by positivity) (by positivity)
          _ = (Ca_u * Cd_u) * (2 : ℝ) ^ (n : ℝ) *
                ((n : ℝ) ^ (-((d - 1 : ℕ) : ℝ)) * (n : ℝ) ^ ((d - 1 : ℕ) : ℝ)) := by ring
          _ = (Ca_u * Cd_u) * (2 : ℝ) ^ (n : ℝ) := by
              rw [← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero, mul_one]
      calc (N : ℝ) ≤ C_lc * ((Ca_u * Cd_u) * (2 : ℝ) ^ (n : ℝ)) := by
            calc (N : ℝ) ≤ C_lc * ((2 : ℝ) ^ L * (L : ℝ) ^ ((d - 1 : ℕ) : ℝ)) := by linarith
              _ ≤ C_lc * ((Ca_u * Cd_u) * (2 : ℝ) ^ (n : ℝ)) :=
                  mul_le_mul_of_nonneg_left h2LL_hi hC_lc.le
        _ ≤ C_lc * ((Ca_u * Cd_u) * ((2 : ℝ) ^ ((k₀ + 1 : ℕ) : ℝ) * m)) := by gcongr
        _ = C_hi_N * m := by dsimp [C_hi_N]; ring
    have hN_pos : 0 < N := by omega
    have hN_r_pos : (0 : ℝ) < N := by exact_mod_cast hN_pos
    let c₀ : ℝ := (2 : ℝ) ^ (-r * (d : ℝ)) * (2 : ℝ) ^ (-r * (L : ℝ)) *
      (N : ℝ) ^ (-PaperLib.NormedSpace.invExponent θ)
    have hc₀_pos : 0 < c₀ := by positivity
    let c₀_fs : (Fin d → ℤ) →₀ ℂ :=
      Finsupp.onFinset (hypLayer d L) (fun k ↦ if k ∈ hypLayer d L then (c₀ : ℂ) else 0)
        fun k hk ↦ by by_contra h; simp [h] at hk
    have hc₀_fs_apply (k : Fin d → ℤ) : c₀_fs k = if k ∈ hypLayer d L then (c₀ : ℂ) else 0 := rfl
    let f₀ : WeightedWienerSpace d r θ := trigToWiener d r hθ c₀_fs
    have hf₀_coeff (k : Fin d → ℤ) :
        UnitAddTorus.mFourierCoeff f₀.toLpOne k = if k ∈ hypLayer d L then (c₀ : ℂ) else 0 := by
      dsimp [f₀]
      rw [trigToWiener_toLpOne,
        WeightedWienerSpace.mFourierCoeff_ae_eq (ContinuousMap.coeFn_toLp _ _),
        mFourierCoeff_trigToCont, hc₀_fs_apply]
    have hf₀_norm : ‖f₀‖ ≤ 1 := by
      rw [← WeightedWienerSpace.norm_coeffMap hθ]
      by_cases hθtop : θ = ⊤
      · subst hθtop
        rw [lp.norm_eq_ciSup]
        refine ciSup_le fun k ↦ ?_
        rw [WeightedWienerSpace.coeffMap_apply, hf₀_coeff]
        split_ifs with hk
        · have hwk : omegaWeight k ≤ (2 : ℝ) ^ (L + d) :=
            (omegaWeight_mem_hypLayer_bounds hk).2.trans (by
              rw [← Real.rpow_natCast]
              exact Real.rpow_le_rpow_of_exponent_le one_le_two
                (by exact_mod_cast Nat.le_add_right L d))
          have hr_w : omegaWeight k ^ r ≤ ((2 : ℝ) ^ (L + d)) ^ r :=
            Real.rpow_le_rpow (omegaWeight_pos k).le hwk hr_pos.le
          have hr2 : ((2 : ℝ) ^ (L + d)) ^ r =
              (2 : ℝ) ^ (r * (L : ℝ)) * (2 : ℝ) ^ (r * (d : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, Nat.cast_add, add_mul,
              Real.rpow_add two_pos, mul_comm (L : ℝ) r, mul_comm (d : ℝ) r]
          have hc₀_top : c₀ = (2 : ℝ) ^ (-r * (d : ℝ)) * (2 : ℝ) ^ (-r * (L : ℝ)) := by
            simp [c₀, PaperLib.NormedSpace.invExponent_top]
          simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc₀_pos.le,
            Real.norm_of_nonneg (Real.rpow_nonneg (omegaWeight_pos k).le _)]
          calc omegaWeight k ^ r * c₀
              ≤ ((2 : ℝ) ^ (r * (L : ℝ)) * (2 : ℝ) ^ (r * (d : ℝ))) *
                  ((2 : ℝ) ^ (-r * (d : ℝ)) * (2 : ℝ) ^ (-r * (L : ℝ))) := by
                rw [← hc₀_top]
                gcongr
                exact hr_w.trans_eq hr2
            _ = 1 := by
                rw [mul_assoc, ← mul_assoc ((2 : ℝ) ^ (r * (d : ℝ))),
                  ← Real.rpow_add two_pos,
                  show r * (d : ℝ) + -r * (d : ℝ) = 0 by ring, Real.rpow_zero, one_mul,
                  ← Real.rpow_add two_pos,
                  show r * (L : ℝ) + -r * (L : ℝ) = 0 by ring, Real.rpow_zero]
        · simp
      · have hθt : 0 < θ.toReal := ENNReal.toReal_pos hθ.ne' hθtop
        rw [lp.norm_eq_tsum_rpow hθt]
        refine Real.rpow_le_one (tsum_nonneg fun _ ↦ by positivity) ?_ (by positivity)
        have hts : ∑' k : Fin d → ℤ, ‖WeightedWienerSpace.coeffMap d r hθ f₀ k‖ ^ θ.toReal =
            ∑ k ∈ hypLayer d L, (omegaWeight k ^ r * c₀) ^ θ.toReal := by
          rw [tsum_eq_sum (s := hypLayer d L)]
          · refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [WeightedWienerSpace.coeffMap_apply, hf₀_coeff]
            simp only [hk, ↓reduceIte, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hc₀_pos.le,
              Real.norm_of_nonneg (Real.rpow_nonneg (omegaWeight_pos k).le _)]
          · intro k hk
            rw [WeightedWienerSpace.coeffMap_apply, hf₀_coeff]
            simp [hk, hθt.ne']
        rw [hts]
        have hterm : ∀ k ∈ hypLayer d L, (omegaWeight k ^ r * c₀) ^ θ.toReal ≤ (N : ℝ)⁻¹ := by
          intro k hk
          have hwk : omegaWeight k ≤ (2 : ℝ) ^ (L + d) :=
            (omegaWeight_mem_hypLayer_bounds hk).2.trans (by
              rw [← Real.rpow_natCast]
              exact Real.rpow_le_rpow_of_exponent_le one_le_two
                (by exact_mod_cast Nat.le_add_right L d))
          have hr_w : omegaWeight k ^ r ≤ ((2 : ℝ) ^ (L + d)) ^ r :=
            Real.rpow_le_rpow (omegaWeight_pos k).le hwk hr_pos.le
          have hr2 : ((2 : ℝ) ^ (L + d)) ^ r =
              (2 : ℝ) ^ (r * (L : ℝ)) * (2 : ℝ) ^ (r * (d : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, Nat.cast_add, add_mul,
              Real.rpow_add two_pos, mul_comm (L : ℝ) r, mul_comm (d : ℝ) r]
          have hprod_le : omegaWeight k ^ r * c₀ ≤
            (N : ℝ) ^ (-PaperLib.NormedSpace.invExponent θ) := by
            calc omegaWeight k ^ r * c₀
                ≤ ((2 : ℝ) ^ (r * (L : ℝ)) * (2 : ℝ) ^ (r * (d : ℝ))) * c₀ := by
                  gcongr; exact hr_w.trans_eq hr2
              _ = (N : ℝ) ^ (-PaperLib.NormedSpace.invExponent θ) := by
                  dsimp [c₀]
                  rw [show ((2 : ℝ) ^ (r * (L : ℝ)) * (2 : ℝ) ^ (r * (d : ℝ))) *
                      ((2 : ℝ) ^ (-r * (d : ℝ)) * (2 : ℝ) ^ (-r * (L : ℝ)) *
                        (N : ℝ) ^ (-PaperLib.NormedSpace.invExponent θ)) =
                      ((2 : ℝ) ^ (r * (L : ℝ)) * (2 : ℝ) ^ (-r * (L : ℝ))) *
                        ((2 : ℝ) ^ (r * (d : ℝ)) * (2 : ℝ) ^ (-r * (d : ℝ))) *
                          (N : ℝ) ^ (-PaperLib.NormedSpace.invExponent θ) by ring,
                    ← Real.rpow_add two_pos,
                    show r * (L : ℝ) + -r * (L : ℝ) = 0 by ring, Real.rpow_zero,
                    ← Real.rpow_add two_pos,
                    show r * (d : ℝ) + -r * (d : ℝ) = 0 by ring, Real.rpow_zero]
                  ring
          calc (omegaWeight k ^ r * c₀) ^ θ.toReal
              ≤ ((N : ℝ) ^ (-PaperLib.NormedSpace.invExponent θ)) ^ θ.toReal :=
                Real.rpow_le_rpow
                  (mul_nonneg (Real.rpow_nonneg (omegaWeight_pos k).le _) hc₀_pos.le)
                  hprod_le hθt.le
            _ = (N : ℝ)⁻¹ := by
                rw [PaperLib.NormedSpace.invExponent_of_ne_top hθtop, ← Real.rpow_mul hN_r_pos.le,
                  show -(1 / θ.toReal) * θ.toReal = -1 by field_simp [hθt.ne'],
                  Real.rpow_neg_one]
        calc ∑ k ∈ hypLayer d L, (omegaWeight k ^ r * c₀) ^ θ.toReal
            ≤ ∑ _k ∈ hypLayer d L, (N : ℝ)⁻¹ := Finset.sum_le_sum hterm
          _ = (N : ℝ) * (N : ℝ)⁻¹ := by
              rw [Finset.sum_const, card_hypLayer, nsmul_eq_mul]
          _ = 1 := mul_inv_cancel₀ hN_r_pos.ne'
    have hf₀_dist : ∀ c : {c : (Fin d → ℤ) →₀ ℂ // c.support.card ≤ m},
        (2 : ℝ) ^ (-PaperLib.NormedSpace.invExponent η - r * (d : ℝ)) *
          (N : ℝ) ^ δ * (2 : ℝ) ^ (-r * (L : ℝ)) ≤
          ‖embedSpace d hθ hη hEmb0 f₀ - trigToWiener d 0 hη c.1‖ := by
      intro c
      set S : Finset (Fin d → ℤ) := hypLayer d L \ c.1.support
      have hS_card : N - m ≤ S.card := by
        have hsd : (hypLayer d L \ c.1.support).card +
            (hypLayer d L ∩ c.1.support).card = (hypLayer d L).card :=
          Finset.card_sdiff_add_card_inter (hypLayer d L) c.1.support
        have h1 : (hypLayer d L ∩ c.1.support).card ≤ c.1.support.card :=
          Finset.card_le_card Finset.inter_subset_right
        have h2 : (hypLayer d L).card = N := card_hypLayer d L
        have h3 : c.1.support.card ≤ m := c.2
        have h4 : N ≤ S.card + m := by
          change N ≤ (hypLayer d L \ c.1.support).card + m
          linarith
        exact Nat.sub_le_of_le_add h4
      have hS_half : (N : ℝ) / 2 ≤ (S.card : ℝ) := by
        have : N ≤ 2 * S.card := by omega
        have : (N : ℝ) ≤ 2 * (S.card : ℝ) := by exact_mod_cast this
        linarith
      have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
      let y : WeightedWienerSpace d 0 η := embedSpace d hθ hη hEmb0 f₀ - trigToWiener d 0 hη c.1
      have hcoeff_S : ∀ k ∈ S, UnitAddTorus.mFourierCoeff y.toLpOne k = (c₀ : ℂ) := by
        intro k hk
        rw [Finset.mem_sdiff] at hk
        have hy_sub : UnitAddTorus.mFourierCoeff y.toLpOne k =
            UnitAddTorus.mFourierCoeff (embedSpace d hθ hη hEmb0 f₀).toLpOne k - c.1 k :=
          mFourierCoeff_sub_trigToWiener hη (embedSpace d hθ hη hEmb0 f₀) c.1 k
        rw [hy_sub, embedSpace_apply, hf₀_coeff, Finsupp.notMem_support_iff.mp hk.2, sub_zero]
        simp [hk.1]
      have hy_ge : (S.card : ℝ) ^ PaperLib.NormedSpace.invExponent η * c₀ ≤ ‖y‖ := by
        rw [← WeightedWienerSpace.norm_coeffMap hη]
        by_cases hηtop : η = ⊤
        · subst hηtop
          rw [PaperLib.NormedSpace.invExponent_top, Real.rpow_zero, one_mul]
          obtain ⟨k, hk⟩ := hS_ne
          have hle := lp.norm_apply_le_norm (by simp) (WeightedWienerSpace.coeffMap d 0 hη y) k
          simp only [WeightedWienerSpace.coeffMap_apply, Real.rpow_zero, hcoeff_S k hk,
            norm_mul, Complex.norm_real, norm_one, one_mul,
            Real.norm_of_nonneg hc₀_pos.le] at hle
          exact hle
        · have hηt : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hηtop
          rw [PaperLib.NormedSpace.invExponent_of_ne_top hηtop, lp.norm_eq_tsum_rpow hηt]
          have hsum_le : ∑ k ∈ S, c₀ ^ η.toReal ≤
              ∑' k : Fin d → ℤ, ‖WeightedWienerSpace.coeffMap d 0 hη y k‖ ^ η.toReal := by
            have hle_sum : ∑ k ∈ S, c₀ ^ η.toReal =
                ∑ k ∈ S, ‖WeightedWienerSpace.coeffMap d 0 hη y k‖ ^ η.toReal := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              simp [WeightedWienerSpace.coeffMap_apply, hcoeff_S k hk,
                Complex.norm_real, Real.norm_of_nonneg hc₀_pos.le]
            rw [hle_sum]
            exact Summable.sum_le_tsum S (fun _ _ ↦ by positivity)
              ((lp.memℓp (WeightedWienerSpace.coeffMap d 0 hη y)).summable hηt)
          have hrp := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
            hsum_le (by positivity : 0 ≤ 1 / η.toReal)
          refine le_trans ?_ hrp
          rw [Finset.sum_const, nsmul_eq_mul,
            Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hc₀_pos.le _),
            ← Real.rpow_mul hc₀_pos.le, mul_one_div_cancel hηt.ne', Real.rpow_one, one_div]
      calc (2 : ℝ) ^ (-PaperLib.NormedSpace.invExponent η - r * (d : ℝ)) *
            (N : ℝ) ^ δ * (2 : ℝ) ^ (-r * (L : ℝ))
          = ((N : ℝ) / 2) ^ PaperLib.NormedSpace.invExponent η * c₀ := by
            dsimp [c₀, δ]
            rw [div_eq_mul_inv, Real.mul_rpow hN_r_pos.le (by positivity),
              Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two,
              Real.rpow_sub hN_r_pos, Real.rpow_neg hN_r_pos.le,
              show -PaperLib.NormedSpace.invExponent η - r * (d : ℝ) =
                -PaperLib.NormedSpace.invExponent η + -r * (d : ℝ) by ring,
              Real.rpow_add two_pos]
            ring
        _ ≤ (S.card : ℝ) ^ PaperLib.NormedSpace.invExponent η * c₀ := by
            have hinv_nn : 0 ≤ PaperLib.NormedSpace.invExponent η := by
              by_cases hηtop : η = ⊤
              · simp [hηtop]
              · rw [PaperLib.NormedSpace.invExponent_of_ne_top hηtop]; positivity
            gcongr
        _ ≤ ‖y‖ := hy_ge
    have heBest_ge : (2 : ℝ) ^ (-PaperLib.NormedSpace.invExponent η - r * (d : ℝ)) *
          (N : ℝ) ^ δ * (2 : ℝ) ^ (-r * (L : ℝ)) ≤
          (eBestMTermWienerTo d r hθ hη hEmb0 m).toReal := by
      have h_en : ENNReal.ofReal ((2 : ℝ) ^ (-PaperLib.NormedSpace.invExponent η - r * (d : ℝ)) *
            (N : ℝ) ^ δ * (2 : ℝ) ^ (-r * (L : ℝ))) ≤
          eBestMTermWienerTo d r hθ hη hEmb0 m := by
        rw [eBestMTermWienerTo_def]
        refine le_iSup_of_le ⟨f₀, hf₀_norm⟩ (le_iInf fun c ↦ ?_)
        exact ENNReal.ofReal_le_ofReal (hf₀_dist c)
      exact (ENNReal.toReal_mono (hfin_lt m).ne h_en).trans_eq'
        (ENNReal.toReal_ofReal (by positivity))
    have hN_delta : c_N_eff * (m : ℝ) ^ δ ≤ (N : ℝ) ^ δ := by
      rcases le_or_gt 0 δ with hδ | hδ
      · calc c_N_eff * (m : ℝ) ^ δ ≤ (2 : ℝ) ^ δ * (m : ℝ) ^ δ :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hm_pos.le _)
          _ = (2 * (m : ℝ)) ^ δ := (Real.mul_rpow zero_le_two hm_pos.le).symm
          _ ≤ (N : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hN_lo) hδ
      · calc c_N_eff * (m : ℝ) ^ δ ≤ C_hi_N ^ δ * (m : ℝ) ^ δ :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hm_pos.le _)
          _ = (C_hi_N * (m : ℝ)) ^ δ := (Real.mul_rpow (by positivity) hm_pos.le).symm
          _ ≤ (N : ℝ) ^ δ := Real.rpow_le_rpow_of_nonpos hN_r_pos hN_hi hδ.le
    have h2rL_ge : C_rL⁻¹ * (2 : ℝ) ^ (-((k₀ + 1 : ℕ) : ℝ) * r) * (m : ℝ) ^ (-r) *
          (n : ℝ) ^ (((d - 1 : ℕ) : ℝ) * r) ≤ (2 : ℝ) ^ (-r * (L : ℝ)) := by
      have hrL := hnrL n hnrL_le
      have h2n_r : (2 : ℝ) ^ (-r * (n : ℝ)) * (n : ℝ) ^ (((d - 1 : ℕ) : ℝ) * r) ≤
          C_rL * (2 : ℝ) ^ (-r * (L : ℝ)) := by
        simpa [L, n] using hrL
      have h2m_r : (2 : ℝ) ^ (-((k₀ + 1 : ℕ) : ℝ) * r) * (m : ℝ) ^ (-r) ≤
          (2 : ℝ) ^ (-r * (n : ℝ)) := by
        have h1 : (2 : ℝ) ^ (n : ℝ) ≤ (2 : ℝ) ^ ((k₀ + 1 : ℕ) : ℝ) * m := h2n_hi
        have hrp := Real.rpow_le_rpow_of_nonpos (by positivity) h1 (neg_nonpos.mpr hr_pos.le)
        rw [Real.mul_rpow (by positivity) hm_pos.le, ← Real.rpow_mul zero_le_two,
          ← Real.rpow_mul zero_le_two] at hrp
        calc (2 : ℝ) ^ (-((k₀ + 1 : ℕ) : ℝ) * r) * (m : ℝ) ^ (-r)
            = ((2 : ℝ) ^ (((k₀ + 1 : ℕ) : ℝ) * (-r)) * (m : ℝ) ^ (-r)) := by
              congr 2; ring
          _ ≤ (2 : ℝ) ^ ((n : ℝ) * (-r)) := hrp
          _ = (2 : ℝ) ^ (-r * (n : ℝ)) := by congr 1; ring
      calc C_rL⁻¹ * (2 : ℝ) ^ (-((k₀ + 1 : ℕ) : ℝ) * r) * (m : ℝ) ^ (-r) *
            (n : ℝ) ^ (((d - 1 : ℕ) : ℝ) * r)
          = C_rL⁻¹ * (((2 : ℝ) ^ (-((k₀ + 1 : ℕ) : ℝ) * r) * (m : ℝ) ^ (-r)) *
              (n : ℝ) ^ (((d - 1 : ℕ) : ℝ) * r)) := by ring
        _ ≤ C_rL⁻¹ * ((2 : ℝ) ^ (-r * (n : ℝ)) * (n : ℝ) ^ (((d - 1 : ℕ) : ℝ) * r)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2m_r (by positivity))
              (by positivity)
        _ ≤ C_rL⁻¹ * (C_rL * (2 : ℝ) ^ (-r * (L : ℝ))) := by gcongr
        _ = (2 : ℝ) ^ (-r * (L : ℝ)) := by field_simp [hCrL.ne']
    have hlog_ge : (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r) ≤
        (Real.log 2) ^ (((d - 1 : ℕ) : ℝ) * r) * (n : ℝ) ^ (((d - 1 : ℕ) : ℝ) * r) := by
      have h1 := Real.rpow_le_rpow hlog_pos.le (hn_log m hm).1
        (by positivity : 0 ≤ ((d - 1 : ℕ) : ℝ) * r)
      rw [Real.mul_rpow hn_pos.le hlog2_pos.le] at h1
      simpa [mul_comm] using h1
    have hm_exp : (m : ℝ) ^ (δ - r) = (m : ℝ) ^ δ * (m : ℝ) ^ (-r) := by
      rw [sub_eq_add_neg, Real.rpow_add hm_pos]
    have hc_bound : c_real * ((m : ℝ) ^ (δ - r) * (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r)) ≤
        (eBestMTermWienerTo d r hθ hη hEmb0 m).toReal := by
      calc c_real * ((m : ℝ) ^ (δ - r) * (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r))
          = (2 : ℝ) ^ (-PaperLib.NormedSpace.invExponent η - r * (d : ℝ)) *
              (c_N_eff * (m : ℝ) ^ δ) *
              (C_rL⁻¹ * (2 : ℝ) ^ (-((k₀ + 1 : ℕ) : ℝ) * r) * (m : ℝ) ^ (-r) *
                ((Real.log 2) ^ (-((d - 1 : ℕ) : ℝ) * r) *
                  (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r))) := by
            rw [hm_exp]; dsimp [c_real]; ring
        _ ≤ (2 : ℝ) ^ (-PaperLib.NormedSpace.invExponent η - r * (d : ℝ)) *
              (N : ℝ) ^ δ *
              (C_rL⁻¹ * (2 : ℝ) ^ (-((k₀ + 1 : ℕ) : ℝ) * r) * (m : ℝ) ^ (-r) *
                (n : ℝ) ^ (((d - 1 : ℕ) : ℝ) * r)) := by
            gcongr
            calc (Real.log 2) ^ (-((d - 1 : ℕ) : ℝ) * r) *
                    (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r)
                ≤ (Real.log 2) ^ (-((d - 1 : ℕ) : ℝ) * r) *
                    ((Real.log 2) ^ (((d - 1 : ℕ) : ℝ) * r) *
                      (n : ℝ) ^ (((d - 1 : ℕ) : ℝ) * r)) := by gcongr
              _ = ((Real.log 2) ^ (-((d - 1 : ℕ) : ℝ) * r) *
                    (Real.log 2) ^ (((d - 1 : ℕ) : ℝ) * r)) *
                      (n : ℝ) ^ (((d - 1 : ℕ) : ℝ) * r) := by ring
              _ = (n : ℝ) ^ (((d - 1 : ℕ) : ℝ) * r) := by
                    rw [← Real.rpow_add hlog2_pos,
                      show -((d - 1 : ℕ) : ℝ) * r + ((d - 1 : ℕ) : ℝ) * r = 0 by ring,
                      Real.rpow_zero, one_mul]
        _ ≤ (2 : ℝ) ^ (-PaperLib.NormedSpace.invExponent η - r * (d : ℝ)) *
              (N : ℝ) ^ δ * (2 : ℝ) ^ (-r * (L : ℝ)) := by gcongr
        _ ≤ (eBestMTermWienerTo d r hθ hη hEmb0 m).toReal := heBest_ge
    calc (m : ℝ) ^ (δ - r) * (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r)
        = c_real⁻¹ * (c_real * ((m : ℝ) ^ (δ - r) * (Real.log m) ^ (((d - 1 : ℕ) : ℝ) * r))) := by
          rw [← mul_assoc, inv_mul_cancel₀ hc_real_pos.ne', one_mul]
      _ ≤ c_real⁻¹ * (eBestMTermWienerTo d r hθ hη hEmb0 m).toReal :=
          mul_le_mul_of_nonneg_left hc_bound (by positivity)
  obtain ⟨c_tot, hc_tot, hc_bd⟩ := h_pos_const
  exact (asympLe_iff _ _).mpr ⟨c_tot, hc_tot, m₀, hc_bd⟩

end

end Papers.arxiv_2611_12558
