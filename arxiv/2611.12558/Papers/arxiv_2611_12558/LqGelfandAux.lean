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

public import Papers.arxiv_2611_12558.WienerGelfandSubtwo
public import PaperLib.Analysis.FunctionalSpaces.MixedBesov.HyperbolicGelfand
public import Papers.arxiv_2611_12558.Prerequisites.Analysis.FunctionalSpaces.MixedBesov.HyperbolicBlockLq

import Papers.arxiv_2611_12558.Defs
import Papers.arxiv_2611_12558.Embeddings
import Papers.arxiv_2611_12558.HarmonicAnalysis
import Papers.arxiv_2611_12558.TrigApproxTail
import Papers.arxiv_2611_12558.HarmonicAndApprox
import Papers.arxiv_2611_12558.GelfandProps
import Papers.arxiv_2611_12558.GelfandBlocks
import Papers.arxiv_2611_12558.WienerGelfand
import Papers.arxiv_2611_12558.WienerGelfandSubtwoAux
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Auxiliary Estimates for Gelfand Numbers in $L_q(\mathbb{T}^d)$

This file provides codimension-intersection bounds, Parseval and dyadic-block $L_2$ aggregation
helpers, the Hausdorff--Young tail bound for hyperbolic-cross partial sums, the Temlyakov-based
$L_q$ bound for hyperbolic-layer decompositions, and the continuous embedding
`mixedSobolevToWiener` from `UnitAddTorus.MixedSobolevSpace d s` into `WeightedWienerSpace d s 2`.
-/

noncomputable section

open MeasureTheory Filter Finset
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2611_12558

public section

/-! ### 1. Codimension of Finite Intersections and Subspace Extraction -/

theorem rank_quotient_inf_le {E : Type*} [AddCommGroup E] [Module ℂ E]
    (A B : Submodule ℂ E) :
    Module.rank ℂ (E ⧸ (A ⊓ B)) ≤ Module.rank ℂ (E ⧸ A) + Module.rank ℂ (E ⧸ B) := by
  let φ : E →ₗ[ℂ] (E ⧸ A) × (E ⧸ B) := A.mkQ.prod B.mkQ
  have hker : LinearMap.ker φ = A ⊓ B := by
    ext x
    simp [φ, Submodule.mem_inf]
  rw [← hker, φ.quotKerEquivRange.rank_eq]
  exact (Submodule.rank_le (LinearMap.range φ)).trans (by rw [rank_prod'])

theorem rank_quotient_iInf_le {ι E : Type*} [AddCommGroup E] [Module ℂ E]
    (S : Finset ι) (M : ι → Submodule ℂ E) :
    Module.rank ℂ (E ⧸ (⨅ i ∈ S, M i)) ≤ ∑ i ∈ S, Module.rank ℂ (E ⧸ M i) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.iInf_insert, Finset.sum_insert ha]
    exact (rank_quotient_inf_le (M a) (⨅ i ∈ s, M i)).trans (add_le_add le_rfl ih)

theorem rank_quotient_comap_le.{u} {E F : Type u} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] (f : E →ₗ[ℂ] F) (N : Submodule ℂ F) :
    Module.rank ℂ (E ⧸ N.comap f) ≤ Module.rank ℂ (F ⧸ N) := by
  let φ : E →ₗ[ℂ] F ⧸ N := N.mkQ.comp f
  have hker : LinearMap.ker φ = N.comap f := by
    ext x; simp [φ, LinearMap.mem_ker, Submodule.Quotient.mk_eq_zero]
  rw [← hker, φ.quotKerEquivRange.rank_eq]
  exact Submodule.rank_le (LinearMap.range φ)

theorem exists_subspace_of_quasiGelfandNumber_lt {E F : Type*}
    [AddCommGroup E] [Module ℂ E] [Norm E] [AddCommGroup F] [Module ℂ F] [Norm F]
    (T : E →ₗ[ℂ] F) (m : ℕ) (B : ℝ) (hB : 0 < B)
    (hT : PaperLib.NormedSpace.quasiGelfandNumber T m ≤ ENNReal.ofReal B) :
    ∃ M : Submodule ℂ E, Module.rank ℂ (E ⧸ M) ≤ m ∧
      ∀ x ∈ M, ‖x‖ ≤ 1 → ‖T x‖ ≤ 2 * B := by
  have hlt : PaperLib.NormedSpace.quasiGelfandNumber T m < ENNReal.ofReal (2 * B) :=
    hT.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith))
  rw [PaperLib.NormedSpace.quasiGelfandNumber_def] at hlt
  obtain ⟨M, hM⟩ := iInf_lt_iff.mp hlt
  refine ⟨M.1, M.2, fun x hxM hx1 ↦ ?_⟩
  have hx_en : ENNReal.ofReal ‖T x‖ ≤ PaperLib.NormedSpace.quasiSubmoduleENorm T M.1 := by
    rw [PaperLib.NormedSpace.quasiSubmoduleENorm_def]
    exact le_iSup (fun y : {y : E // y ∈ M.1 ∧ ‖y‖ ≤ 1} ↦ ENNReal.ofReal ‖T y.1‖)
      ⟨x, hxM, hx1⟩
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hx_en.trans hM.le)

/-- Linear projection restricting a weighted Wiener function to its Fourier coefficients on `S`. -/
def hypLayerProj {d : ℕ} (S : Finset (Fin d → ℤ)) (r : ℝ) (θ : ℝ≥0∞) :
    WeightedWienerSpace d r θ →ₗ[ℂ] (S → ℂ) where
  toFun f k := UnitAddTorus.mFourierCoeff f.toLpOne k.1
  map_add' f g := by
    ext k
    rw [Pi.add_apply, WeightedWienerSpace.toLpOne_add,
      WeightedWienerSpace.mFourierCoeff_ae_eq (Lp.coeFn_add f.toLpOne g.toLpOne),
      UnitAddTorus.mFourierCoeff_add ((Lp.memLp f.toLpOne).integrable le_rfl)
        ((Lp.memLp g.toLpOne).integrable le_rfl)]
  map_smul' c f := by
    ext k
    rw [RingHom.id_apply, Pi.smul_apply, WeightedWienerSpace.toLpOne_smul,
      WeightedWienerSpace.mFourierCoeff_ae_eq (Lp.coeFn_smul c f.toLpOne),
      UnitAddTorus.mFourierCoeff_smul]

theorem rank_quotient_ker_hypLayerProj_le {d : ℕ} (S : Finset (Fin d → ℤ))
    (r : ℝ) (θ : ℝ≥0∞) :
    Module.rank ℂ (WeightedWienerSpace d r θ ⧸ LinearMap.ker (hypLayerProj S r θ)) ≤ S.card := by
  rw [(hypLayerProj S r θ).quotKerEquivRange.rank_eq]
  exact (Submodule.rank_le (LinearMap.range (hypLayerProj S r θ))).trans
    (by rw [rank_fun', Fintype.card_coe])

theorem mem_ker_hypLayerProj_iff {d : ℕ} {S : Finset (Fin d → ℤ)} {r : ℝ} {θ : ℝ≥0∞}
    {f : WeightedWienerSpace d r θ} :
    f ∈ LinearMap.ker (hypLayerProj S r θ) ↔
      ∀ k ∈ S, UnitAddTorus.mFourierCoeff f.toLpOne k = 0 := by
  rw [LinearMap.mem_ker, funext_iff]
  exact ⟨fun h k hk ↦ h ⟨k, hk⟩, fun h k ↦ h k.1 k.2⟩

theorem rank_quotient_ker_lpProj_le {d : ℕ} (S : Finset (Fin d → ℤ))
    {r : ℝ} {θ : ℝ≥0∞} (_hθ : 0 < θ) :
    Module.rank ℂ (WeightedWienerSpace d r θ ⧸
      LinearMap.ker ((lpProj S θ).comp (WeightedWienerSpace.coeffMap d r _hθ))) ≤ S.card := by
  let φ := (lpProj S θ).comp (WeightedWienerSpace.coeffMap d r _hθ)
  let e : lp (fun _ : Fin S.card ↦ ℂ) θ →ₗ[ℂ] (Fin S.card → ℂ) :=
    { toFun := fun x i ↦ x i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [φ.quotKerEquivRange.rank_eq]
  refine (Submodule.rank_le (LinearMap.range φ)).trans ?_
  have he : Function.Injective e := fun x y h ↦ by ext i; exact congr_fun h i
  exact (e.rank_le_of_injective he).trans (by rw [rank_fun', Fintype.card_fin])

/-! ### 2. Parseval, Dyadic-Block Aggregation, and Hyperbolic-Cross Tail -/

theorem eLpNorm_two_trigSum_eq {d : ℕ} (B : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℂ) :
    (eLpNorm (fun x : UnitAddTorus (Fin d) ↦ ∑ k ∈ B, c k * UnitAddTorus.mFourier k x)
      2 volume).toReal = Real.sqrt (∑ k ∈ B, ‖c k‖ ^ 2) := by
  let g : C(UnitAddTorus (Fin d), ℂ) := trigToCont d (truncFinsupp B c)
  have hg_fun : (fun x : UnitAddTorus (Fin d) ↦ ∑ k ∈ B, c k * UnitAddTorus.mFourier k x) =
      (g : UnitAddTorus (Fin d) → ℂ) := by
    ext x
    simp only [g, trigToCont_apply]
    have hsub : (truncFinsupp B c).support ⊆ B := fun k hk ↦ by
      rw [Finsupp.mem_support_iff, truncFinsupp_apply] at hk
      by_contra hnot
      simp [hnot] at hk
    refine (Finset.sum_subset_zero_on_sdiff hsub (fun k hk ↦ ?_) (fun k hk ↦ ?_)).symm
    · have hc0 : truncFinsupp B c k = 0 := Finsupp.notMem_support_iff.mp (Finset.mem_sdiff.mp hk).2
      rw [truncFinsupp_apply, ite_eq_left_iff.mpr fun hnot ↦
        absurd (Finset.mem_sdiff.mp hk).1 hnot] at hc0
      simp [hc0]
    · have hkB : k ∈ B := hsub hk
      simp [truncFinsupp_apply, hkB]
  rw [hg_fun]
  have hvol : (volume : Measure (UnitAddTorus (Fin d))) = Measure.pi fun _ : Fin d ↦
      AddCircle.haarAddCircle :=
    TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle
  let gLp : Lp ℂ 2 (Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle) :=
    ContinuousMap.toLp 2 (Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle) ℂ g
  have hnorm_eq : (eLpNorm (g : UnitAddTorus (Fin d) → ℂ) 2 volume).toReal = ‖gLp‖ := by
    rw [Lp.norm_def, hvol]
    exact congrArg ENNReal.toReal
      (eLpNorm_congr_ae (ContinuousMap.coeFn_toLp _ g).symm)
  rw [hnorm_eq, ← (UnitAddTorus.mFourierBasis (d := Fin d)).repr.norm_map gLp]
  have hrepr : ∀ k : Fin d → ℤ,
      ((UnitAddTorus.mFourierBasis (d := Fin d)).repr gLp : (Fin d → ℤ) → ℂ) k =
        if k ∈ B then c k else 0 := fun k ↦ by
    rw [UnitAddTorus.mFourierBasis_repr]
    have hcoe : (gLp : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume] g := by
      rw [hvol]; exact ContinuousMap.coeFn_toLp _ g
    rw [WeightedWienerSpace.mFourierCoeff_ae_eq hcoe k]
    exact (mFourierCoeff_trigToCont (truncFinsupp B c) k).trans (truncFinsupp_apply B c k)
  have hsq : ‖(UnitAddTorus.mFourierBasis (d := Fin d)).repr gLp‖ ^ (2 : ℝ) =
      ∑ k ∈ B, ‖c k‖ ^ 2 := by
    have hts := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      ((UnitAddTorus.mFourierBasis (d := Fin d)).repr gLp)
    simp only [ENNReal.toReal_ofNat] at hts
    rw [hts]
    simp_rw [Real.rpow_two, hrepr]
    rw [tsum_eq_sum (s := B) fun k hk ↦ by simp [hk]]
    refine Finset.sum_congr rfl fun k hk ↦ by simp [hk]
  have hsq2 : ‖(UnitAddTorus.mFourierBasis (d := Fin d)).repr gLp‖ ^ 2 =
      ∑ k ∈ B, ‖c k‖ ^ 2 := by
    simpa [Real.rpow_two] using hsq
  rw [← hsq2, Real.sqrt_sq (norm_nonneg _)]

/-- Continuous trigonometric partial sum on the hyperbolic cross `hypCross d K`. -/
def trigSumHypCross {d : ℕ} {r : ℝ} {θ : ℝ≥0∞} (_hθ : 0 < θ)
    (_hEmb : HasWeightedEmbedding θ 1 r) (K : ℕ) (f : WeightedWienerSpace d r θ) :
    C(UnitAddTorus (Fin d), ℂ) :=
  trigToCont d (truncFinsupp (hypCross d K) (fun k ↦ UnitAddTorus.mFourierCoeff f.toLpOne k))

theorem trigSumHypCross_apply {d : ℕ} {r : ℝ} {θ : ℝ≥0∞} (hθ : 0 < θ)
    (hEmb : HasWeightedEmbedding θ 1 r) (K : ℕ) (f : WeightedWienerSpace d r θ)
    (x : UnitAddTorus (Fin d)) :
    trigSumHypCross hθ hEmb K f x =
      ∑ k ∈ hypCross d K, UnitAddTorus.mFourierCoeff f.toLpOne k * UnitAddTorus.mFourier k x := by
  dsimp only [trigSumHypCross]
  rw [trigToCont_apply]
  let c0 := truncFinsupp (hypCross d K) (fun k ↦ UnitAddTorus.mFourierCoeff f.toLpOne k)
  have hsub : c0.support ⊆ hypCross d K := fun k hk ↦ by
    rw [Finsupp.mem_support_iff] at hk
    by_contra hnot
    apply hk
    dsimp only [c0]
    rw [truncFinsupp_apply, ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hnot]
  refine Finset.sum_subset_zero_on_sdiff hsub (fun k hk ↦ ?_) (fun k hk ↦ ?_)
  · have hnot : k ∉ c0.support := (Finset.mem_sdiff.mp hk).2
    rw [Finsupp.notMem_support_iff] at hnot
    dsimp only [c0] at hnot
    rw [truncFinsupp_apply, ite_eq_left_iff.mpr fun hnot' ↦
      absurd (Finset.mem_sdiff.mp hk).1 hnot'] at hnot
    simp [hnot]
  · simp [truncFinsupp_apply, hsub hk]

theorem mFourierCoeff_trigSumHypCross {d : ℕ} {r : ℝ} {θ : ℝ≥0∞} (hθ : 0 < θ)
    (hEmb : HasWeightedEmbedding θ 1 r) (K : ℕ) (f : WeightedWienerSpace d r θ)
    (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (trigSumHypCross hθ hEmb K f : UnitAddTorus (Fin d) → ℂ) k =
      if k ∈ hypCross d K then UnitAddTorus.mFourierCoeff f.toLpOne k else 0 := by
  dsimp only [trigSumHypCross]
  exact (mFourierCoeff_trigToCont _ k).trans (truncFinsupp_apply _ _ k)

theorem dyadicIntBox_subset_hypLayer {d : ℕ} (m : Fin d → ℤ) :
    UnitAddTorus.dyadicIntBox m ⊆ hypLayer d (UnitAddTorus.dyadicIndexNorm m) := by
  intro k hk
  rw [hypLayer_def, Finset.mem_biUnion]
  refine ⟨m, Finset.mem_filter.mpr ⟨PaperLib.UnitAddTorus.mem_cubeFinset.mpr fun i ↦ ?_, rfl⟩, hk⟩
  rw [UnitAddTorus.dyadicIndexNorm_def]
  have hi : (m i).natAbs ≤ ∑ j : Fin d, (m j).natAbs :=
    Finset.single_le_sum (f := fun j : Fin d ↦ (m j).natAbs)
      (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

theorem dyadicBlockSum_trigSumHypCross_eq {d : ℕ} {r : ℝ} {θ : ℝ≥0∞} (hθ : 0 < θ)
    (hEmb : HasWeightedEmbedding θ 1 r) (K : ℕ) (f : WeightedWienerSpace d r θ)
    (m : Fin d → ℤ) :
    UnitAddTorus.dyadicBlockSum (trigSumHypCross hθ hEmb K f : UnitAddTorus (Fin d) → ℂ) m =
      if UnitAddTorus.dyadicIndexNorm m ≤ K then
        fun x ↦ ∑ k ∈ UnitAddTorus.dyadicIntBox m,
          UnitAddTorus.mFourierCoeff f.toLpOne k * UnitAddTorus.mFourier k x
      else 0 := by
  ext x
  simp only [UnitAddTorus.dyadicBlockSum_def, mFourierCoeff_trigSumHypCross]
  split_ifs with hK
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_cross : k ∈ hypCross d K := by
      rw [hypCross_def, Finset.mem_biUnion]
      exact ⟨UnitAddTorus.dyadicIndexNorm m, Finset.mem_range.mpr (by omega),
        dyadicIntBox_subset_hypLayer m hk⟩
    simp [hk_cross]
  · simp only [Pi.zero_apply]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hnot : k ∉ hypCross d K := by
      intro hmem
      rw [hypCross_def, Finset.mem_biUnion] at hmem
      obtain ⟨l, hl, hkl⟩ := hmem
      have hl_le : l < K + 1 := Finset.mem_range.mp hl
      have hl_eq : l = UnitAddTorus.dyadicIndexNorm m := by
        by_contra hne
        have hdisj : Disjoint (hypLayer d l) (hypLayer d (UnitAddTorus.dyadicIndexNorm m)) :=
          pairwiseDisjoint_hypLayer d (by simp) (by simp) hne
        exact Finset.disjoint_left.mp hdisj hkl (dyadicIntBox_subset_hypLayer m hk)
      omega
    simp [hnot]

private theorem sum_rpow_le_rpow_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) {p : ℝ} (hp : 1 ≤ p) :
    ∑ i ∈ s, f i ^ p ≤ (∑ i ∈ s, f i) ^ p := by
  have hS_nn : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hf
  rcases eq_or_lt_of_le hS_nn with h0 | hpos
  · have hfi : ∀ i ∈ s, f i = 0 := fun i hi ↦
      le_antisymm ((Finset.single_le_sum hf hi).trans h0.symm.le) (hf i hi)
    rw [Finset.sum_eq_zero fun i hi ↦ by rw [hfi i hi, Real.zero_rpow (by linarith)],
      ← h0, Real.zero_rpow (by linarith)]
  · have hle : ∑ i ∈ s, (f i / ∑ j ∈ s, f j) ^ p ≤ ∑ i ∈ s, f i / ∑ j ∈ s, f j := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have h01 : 0 ≤ f i / ∑ j ∈ s, f j := div_nonneg (hf i hi) hpos.le
      have h1 : f i / ∑ j ∈ s, f j ≤ 1 :=
        (div_le_one hpos).mpr (Finset.single_le_sum hf hi)
      exact Real.rpow_le_self_of_le_one h01 h1 hp
    have hsum1 : ∑ i ∈ s, f i / ∑ j ∈ s, f j = 1 := by
      rw [← Finset.sum_div, div_self hpos.ne']
    rw [hsum1] at hle
    have hmul : ∑ i ∈ s, (f i / ∑ j ∈ s, f j) ^ p * (∑ j ∈ s, f j) ^ p ≤
        1 * (∑ j ∈ s, f j) ^ p := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hpos.le _)
    rw [one_mul] at hmul
    refine (Finset.sum_congr rfl fun i hi ↦ ?_).symm.trans_le hmul
    rw [← Real.mul_rpow (div_nonneg (hf i hi) hpos.le) hpos.le, div_mul_cancel₀ _ hpos.ne']

theorem sum_dyadicBlockSum_l2_rpow_le {d l : ℕ} {q : ℝ} (hq2 : 2 ≤ q)
    (c : (Fin d → ℤ) → ℂ) :
    ∑ m ∈ (PaperLib.UnitAddTorus.cubeFinset d l).filter (fun m ↦ UnitAddTorus.dyadicIndexNorm m =
      l),
      (eLpNorm (fun x : UnitAddTorus (Fin d) ↦
        ∑ k ∈ UnitAddTorus.dyadicIntBox m, c k * UnitAddTorus.mFourier k x) 2 volume).toReal ^ q ≤
      (∑ k ∈ hypLayer d l, ‖c k‖ ^ 2) ^ (q / 2) := by
  set M_l := (PaperLib.UnitAddTorus.cubeFinset d l).filter (fun m ↦ UnitAddTorus.dyadicIndexNorm m =
    l)
  have hterm (m : Fin d → ℤ) :
      (eLpNorm (fun x : UnitAddTorus (Fin d) ↦
        ∑ k ∈ UnitAddTorus.dyadicIntBox m, c k * UnitAddTorus.mFourier k x) 2 volume).toReal ^ q =
      (∑ k ∈ UnitAddTorus.dyadicIntBox m, ‖c k‖ ^ 2) ^ (q / 2) := by
    rw [eLpNorm_two_trigSum_eq]
    have hnn : 0 ≤ ∑ k ∈ UnitAddTorus.dyadicIntBox m, ‖c k‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hnn]
    congr 1; ring
  simp_rw [hterm]
  have hsum_pow := sum_rpow_le_rpow_sum M_l
    (fun m ↦ ∑ k ∈ UnitAddTorus.dyadicIntBox m, ‖c k‖ ^ 2)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (by linarith : 1 ≤ q / 2)
  refine hsum_pow.trans_eq ?_
  congr 1
  rw [← Finset.sum_biUnion, ← hypLayer_def]
  intro m₁ _ m₂ _ hne
  exact pairwiseDisjoint_dyadicIntBox d (by simp) (by simp) hne

theorem blockDiagOp_two_norm_sq_eq {d j : ℕ} {r : ℝ} {θ : ℝ≥0∞} (hθ : 0 < θ)
    (f : WeightedWienerSpace d r θ) :
    ‖blockDiagOp d r (hypLayer d j) hθ (by norm_num : (0 : ℝ≥0∞) < 2)
      (WeightedWienerSpace.coeffMap d r hθ f)‖ ^ 2 =
      ∑ k ∈ hypLayer d j, ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖ ^ 2 := by
  let x := blockDiagOp d r (hypLayer d j) hθ (by norm_num : (0 : ℝ≥0∞) < 2)
    (WeightedWienerSpace.coeffMap d r hθ f)
  have hpow : ‖x‖ ^ (2 : ℝ) = ∑ k ∈ hypLayer d j, ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖ ^ 2 := by
    have hts := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) x
    simp only [ENNReal.toReal_ofNat] at hts
    rw [hts]
    have hcoeff (k : Fin d → ℤ) :
        ‖x k‖ ^ 2 =
          if k ∈ hypLayer d j then ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖ ^ 2 else 0 := by
      dsimp [x]
      rw [blockDiagOp_apply]
      split_ifs with hk
      · rw [WeightedWienerSpace.coeffMap_apply]
        simp only [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (omegaWeight_nonneg k) _)]
        rw [← mul_assoc, ← Real.rpow_add (omegaWeight_pos k), neg_add_cancel, Real.rpow_zero,
          one_mul]
      · simp
    simp_rw [Real.rpow_two, hcoeff]
    rw [tsum_eq_sum (s := hypLayer d j) fun k hk ↦ by simp [hk]]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
  simpa [Real.rpow_two] using hpow

theorem memLp_wienerZero (d : ℕ) {q q' : ℝ≥0∞} (hq1 : 1 ≤ q) (hq2 : q ≤ 2)
    [q.HolderConjugate q'] (f : WeightedWienerSpace d 0 q) :
    MemLp (f.toLpOne : UnitAddTorus (Fin d) → ℂ) q' volume := by
  rw [memLp_iff]; exact (eLpNorm_lp_le_wiener_zero d hq1 hq2 f).trans_lt ENNReal.ofReal_lt_top

theorem norm_toLp_wienerZero_le (d : ℕ) {q q' : ℝ≥0∞} (hq1 : 1 ≤ q) (hq2 : q ≤ 2)
    [q.HolderConjugate q'] (f : WeightedWienerSpace d 0 q) :
    ‖(memLp_wienerZero d (q' := q') hq1 hq2 f).toLp (f.toLpOne : _)‖ ≤ ‖f‖ := by
  rw [Lp.norm_def, eLpNorm_congr_ae (memLp_wienerZero d (q' := q') hq1 hq2 f).coeFn_toLp]
  exact ENNReal.toReal_le_of_le_ofReal ENNReal.toReal_nonneg
    (eLpNorm_lp_le_wiener_zero d (q' := q') hq1 hq2 f)

theorem toLp_sub_trigSumHypCross_le {d : ℕ} {r : ℝ} {θ q q' : ℝ≥0∞}
    (hθ : 0 < θ) (hq'1 : 1 ≤ q') (hq'2 : q' ≤ 2) [hc : q'.HolderConjugate q] [Fact (1 ≤ q)]
    (hEmb : HasWeightedEmbedding θ 1 r) (hEmb_q' : HasWeightedEmbedding θ q' (r - 0))
    (K : ℕ) (f : WeightedWienerSpace d r θ) :
    ‖toLp d r hθ hEmb (q := q) f -
        ContinuousMap.toLp q (volume : Measure (UnitAddTorus (Fin d))) ℂ
          (trigSumHypCross hθ hEmb K f)‖ ≤
      (eBestTrigApprox (embedSpace d hθ (lt_of_lt_of_le zero_lt_one hq'1) hEmb_q')
        (trigToWiener d 0 (lt_of_lt_of_le zero_lt_one hq'1))
        (hypCross d K : Set (Fin d → ℤ))).toReal * ‖f‖ := by
  have hq'0 : 0 < q' := lt_of_lt_of_le zero_lt_one hq'1
  have h2q : 2 ≤ q := by
    have hinv := hc.inv_add_inv_eq_one
    have h1 : (2 : ℝ≥0∞)⁻¹ ≤ q'⁻¹ := ENNReal.inv_le_inv.mpr hq'2
    have h2 : q⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ := by
      by_contra hlt
      have hlt' : (1 : ℝ≥0∞) < q'⁻¹ + q⁻¹ := by
        rw [← ENNReal.inv_two_add_inv_two]
        exact ENNReal.add_lt_add_of_le_of_lt (by simp) h1 (lt_of_not_ge hlt)
      rw [hinv] at hlt'
      exact lt_irrefl _ hlt'
    exact ENNReal.inv_le_inv.mp h2
  have hq1 : 1 ≤ q := le_trans one_le_two h2q
  let c0 : (Fin d → ℤ) →₀ ℂ :=
    truncFinsupp (hypCross d K) (fun k ↦ UnitAddTorus.mFourierCoeff f.toLpOne k)
  let g : WeightedWienerSpace d 0 q' :=
    embedSpace d hθ hq'0 hEmb_q' f - trigToWiener d 0 hq'0 c0
  let gLp : Lp ℂ q (volume : Measure (UnitAddTorus (Fin d))) :=
    (memLp_wienerZero d (q' := q) hq'1 hq'2 g).toLp (g.toLpOne : _)
  have hdiff_eq : toLp d r hθ hEmb (q := q) f -
      ContinuousMap.toLp q (volume : Measure (UnitAddTorus (Fin d))) ℂ
        (trigSumHypCross hθ hEmb K f) = gLp := by
    let lhs := toLp d r hθ hEmb (q := q) f -
      ContinuousMap.toLp q (volume : Measure (UnitAddTorus (Fin d))) ℂ
        (trigSumHypCross hθ hEmb K f)
    let lhs1 : Lp ℂ 1 (volume : Measure (UnitAddTorus (Fin d))) :=
      ((Lp.memLp lhs).mono_exponent hq1).toLp (lhs : _ → ℂ)
    let rhs1 : Lp ℂ 1 (volume : Measure (UnitAddTorus (Fin d))) :=
      ((Lp.memLp gLp).mono_exponent hq1).toLp (gLp : _ → ℂ)
    have h1_ae : (lhs : _ → ℂ) =ᵐ[volume] (lhs1 : _ → ℂ) :=
      (((Lp.memLp lhs).mono_exponent hq1).coeFn_toLp).symm
    have h2_ae : (gLp : _ → ℂ) =ᵐ[volume] (rhs1 : _ → ℂ) :=
      (((Lp.memLp gLp).mono_exponent hq1).coeFn_toLp).symm
    have hlhs_ae : (lhs : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume]
        fun x ↦ toCont d r hθ hEmb f x - trigSumHypCross hθ hEmb K f x := by
      filter_upwards [Lp.coeFn_sub (toLp d r hθ hEmb (q := q) f)
        (ContinuousMap.toLp q volume ℂ (trigSumHypCross hθ hEmb K f)),
        ContinuousMap.coeFn_toLp (p := q) (μ := volume) (𝕜 := ℂ) (toCont d r hθ hEmb f),
        ContinuousMap.coeFn_toLp (p := q) (μ := volume) (𝕜 := ℂ)
          (trigSumHypCross hθ hEmb K f)] with x hx1 hx2 hx3
      rw [hx1, Pi.sub_apply, toLp_apply, hx2, hx3]
    have hgLp_ae : (gLp : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume] (g.toLpOne : _ → ℂ) :=
      (memLp_wienerZero d (q' := q) hq'1 hq'2 g).coeFn_toLp
    have hcoeff_eq : ∀ k : Fin d → ℤ,
        UnitAddTorus.mFourierCoeff (lhs1 - rhs1 : Lp ℂ 1 volume) k = 0 :=
      fun k ↦ by
        have hsub : ((lhs1 - rhs1 : Lp ℂ 1 volume) : UnitAddTorus (Fin d) → ℂ) =ᵐ[volume]
            (((toCont d r hθ hEmb f : UnitAddTorus (Fin d) → ℂ) -
              (trigSumHypCross hθ hEmb K f : UnitAddTorus (Fin d) → ℂ)) -
              (g.toLpOne : UnitAddTorus (Fin d) → ℂ)) := by
          filter_upwards [Lp.coeFn_sub lhs1 rhs1, h1_ae, h2_ae, hlhs_ae, hgLp_ae]
            with x hx hx1 hx2 hx3 hx4
          rw [hx, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, ← hx1, ← hx2, hx3, hx4]
        rw [WeightedWienerSpace.mFourierCoeff_ae_eq hsub k,
          mFourierCoeff_sub_eq
            (((toCont d r hθ hEmb f).continuous.sub
              (trigSumHypCross hθ hEmb K f).continuous).integrable_of_hasCompactSupport
              (.of_compactSpace _))
            ((Lp.memLp g.toLpOne).integrable le_rfl) k,
          mFourierCoeff_sub_eq
            ((toCont d r hθ hEmb f).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
            ((trigSumHypCross hθ hEmb K f).continuous.integrable_of_hasCompactSupport
              (.of_compactSpace _)) k]
        have hf_cont : UnitAddTorus.mFourierCoeff (toCont d r hθ hEmb f : _ → ℂ) k =
            UnitAddTorus.mFourierCoeff f.toLpOne k := by
          rw [← WeightedWienerSpace.mFourierCoeff_ae_eq
            (ContinuousMap.coeFn_toLp (p := 1) (μ := volume) (𝕜 := ℂ) (toCont d r hθ hEmb f)) k,
            toLp_one_toCont]
        have hg_coeff : UnitAddTorus.mFourierCoeff (g.toLpOne : _ → ℂ) k =
            UnitAddTorus.mFourierCoeff f.toLpOne k - c0 k := by
          dsimp only [g]
          rw [sub_eq_add_neg, WeightedWienerSpace.toLpOne_add,
            ← neg_one_smul ℂ (trigToWiener d 0 hq'0 c0),
            WeightedWienerSpace.toLpOne_smul, neg_one_smul, ← sub_eq_add_neg,
            WeightedWienerSpace.mFourierCoeff_ae_eq (Lp.coeFn_sub _ _),
            mFourierCoeff_sub_eq ((Lp.memLp _).integrable le_rfl) ((Lp.memLp _).integrable le_rfl),
            embedSpace_apply, trigToWiener_toLpOne,
            WeightedWienerSpace.mFourierCoeff_ae_eq (ContinuousMap.coeFn_toLp _ _),
            mFourierCoeff_trigToCont]
        rw [hf_cont, mFourierCoeff_trigSumHypCross, hg_coeff]
        dsimp only [c0]; rw [truncFinsupp_apply]
        split_ifs <;> simp
    have h12 : lhs1 = rhs1 :=
      sub_eq_zero.mp ((mFourierCoeff_eq_zero_iff (lhs1 - rhs1)).mp hcoeff_eq)
    apply Lp.ext
    filter_upwards [h1_ae, h2_ae] with x hx1 hx2
    rw [hx1, h12, ← hx2]
  rw [hdiff_eq]
  refine (norm_toLp_wienerZero_le d (q' := q) hq'1 hq'2 g).trans ?_
  by_cases hf0 : f = 0
  · subst hf0
    have hc0 : c0 = 0 := by
      ext k
      simp only [c0, truncFinsupp_apply, Finsupp.coe_zero, Pi.zero_apply,
        WeightedWienerSpace.toLpOne_zero]
      have hm0 : UnitAddTorus.mFourierCoeff (0 : UnitAddTorus (Fin d) → ℂ) k = 0 := by
        rw [← zero_smul ℂ (0 : UnitAddTorus (Fin d) → ℂ), UnitAddTorus.mFourierCoeff_smul,
          zero_smul]
      rw [WeightedWienerSpace.mFourierCoeff_ae_eq (Lp.coeFn_zero ℂ 1 volume) k, hm0, ite_self]
    have hg0 : g = 0 := by simp [g, hc0]
    rw [hg0, (WeightedWienerSpace.isQuasiNorm (d := d) (r := 0) hq'0).norm_zero,
      (WeightedWienerSpace.isQuasiNorm (d := d) (r := r) hθ).norm_zero, mul_zero]
  have hqn := WeightedWienerSpace.isQuasiNorm (d := d) (r := r) hθ
  have hf_pos : 0 < ‖f‖ := (hqn.norm_pos_iff f).mpr hf0
  set α : ℂ := ((‖f‖⁻¹ : ℝ) : ℂ)
  have hα_norm : ‖α‖ = ‖f‖⁻¹ := by
    simp only [α, Complex.norm_real]
    exact Real.norm_of_nonneg (inv_nonneg.mpr hf_pos.le)
  have hf1_norm : ‖α • f‖ ≤ 1 := by
    rw [hqn.norm_smul, hα_norm, inv_mul_cancel₀ hf_pos.ne']
  have hg_scale : ‖g‖ = ‖f‖ * ‖embedSpace d hθ hq'0 hEmb_q' (α • f) -
      trigToWiener d 0 hq'0 (α • c0)‖ := by
    have hsm : g = (‖f‖ : ℂ) • (embedSpace d hθ hq'0 hEmb_q' (α • f) -
        trigToWiener d 0 hq'0 (α • c0)) := by
      have hff : (‖f‖ : ℂ) • (α • f) = f := by
        rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hf_pos.ne', Complex.ofReal_one,
          one_smul]
      have hcc : (‖f‖ : ℂ) • (α • c0) = c0 := by
        rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hf_pos.ne', Complex.ofReal_one,
          one_smul]
      rw [smul_sub, ← map_smul, ← map_smul, hff, hcc]
    rw [hsm, (WeightedWienerSpace.isQuasiNorm (d := d) (r := 0) hq'0).norm_smul,
      Complex.norm_real, Real.norm_of_nonneg hf_pos.le]
  rw [hg_scale, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ hf_pos.le
  have htail_eq := eLpNorm_wiener_tail_eq hθ hq'0 hEmb_q' (hypCross d K)
  have hfin : eBestTrigApprox (embedSpace d hθ hq'0 hEmb_q') (trigToWiener d 0 hq'0)
      (hypCross d K : Set (Fin d → ℤ)) ≠ ⊤ := by
    obtain ⟨C_e, hCe, hbe⟩ := exists_embedSpace_bound d hθ hq'0 hEmb_q'
    rw [eBestTrigApprox_def]
    exact ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := C_e)) (iSup_le fun x ↦
      iInf_le_of_le ⟨0, by simp⟩ (by
        simpa using ENNReal.ofReal_le_ofReal ((hbe x.1).trans (mul_le_of_le_one_right hCe.le x.2))))
  refine (ENNReal.ofReal_le_iff_le_toReal hfin).mp ?_
  rw [htail_eq]
  refine le_trans ?_ (le_iSup (fun y : {y : WeightedWienerSpace d r θ // ‖y‖ ≤ 1} ↦
    eLpNorm (fun k : Fin d → ℤ ↦ if k ∈ hypCross d K then 0 else
      omegaWeight k ^ (0 : ℝ) * ‖UnitAddTorus.mFourierCoeff y.1.toLpOne k‖) q' Measure.count)
    ⟨α • f, hf1_norm⟩)
  rw [WeightedWienerSpace.ofReal_norm_eq]
  have hsub_lp :
      (embedSpace d hθ hq'0 hEmb_q' (α • f) - trigToWiener d 0 hq'0 (α • c0)).toLpOne =
      (embedSpace d hθ hq'0 hEmb_q' (α • f)).toLpOne -
        (trigToWiener d 0 hq'0 (α • c0)).toLpOne := by
    rw [sub_eq_add_neg, WeightedWienerSpace.toLpOne_add,
      ← neg_one_smul ℂ (trigToWiener d 0 hq'0 (α • c0)),
      WeightedWienerSpace.toLpOne_smul, neg_one_smul, ← sub_eq_add_neg]
  rw [WeightedWienerSpace.wienerWeightedENorm_congr_ae (by rw [hsub_lp]),
    wienerWeightedENorm_def]
  refine le_of_eq (congrArg (fun u ↦ eLpNorm u q' Measure.count) (funext fun k ↦ ?_))
  have hc_eq : UnitAddTorus.mFourierCoeff
      (((embedSpace d hθ hq'0 hEmb_q' (α • f)).toLpOne -
        (trigToWiener d 0 hq'0 (α • c0)).toLpOne : Lp ℂ 1 volume) : _ → ℂ) k =
      if k ∈ hypCross d K then 0 else UnitAddTorus.mFourierCoeff (α • f).toLpOne k := by
    rw [WeightedWienerSpace.mFourierCoeff_ae_eq (Lp.coeFn_sub _ _),
      mFourierCoeff_sub_eq ((Lp.memLp _).integrable le_rfl) ((Lp.memLp _).integrable le_rfl),
      embedSpace_apply, trigToWiener_toLpOne,
      WeightedWienerSpace.mFourierCoeff_ae_eq (ContinuousMap.coeFn_toLp _ _),
      mFourierCoeff_trigToCont, Finsupp.smul_apply, smul_eq_mul]
    dsimp only [c0]; rw [truncFinsupp_apply]
    have hsm_coeff : UnitAddTorus.mFourierCoeff (α • f).toLpOne k =
        α * UnitAddTorus.mFourierCoeff f.toLpOne k := by
      rw [WeightedWienerSpace.toLpOne_smul,
        WeightedWienerSpace.mFourierCoeff_ae_eq (Lp.coeFn_smul _ _),
        UnitAddTorus.mFourierCoeff_smul, smul_eq_mul]
    rw [hsm_coeff]
    split_ifs <;> simp
  change omegaWeight k ^ (0 : ℝ) * ‖UnitAddTorus.mFourierCoeff
    (((embedSpace d hθ hq'0 hEmb_q' (α • f)).toLpOne -
      (trigToWiener d 0 hq'0 (α • c0)).toLpOne : Lp ℂ 1 volume) : _ → ℂ) k‖ = _
  rw [hc_eq]; split_ifs <;> simp

theorem temlyakov_trigSumHypCross_le {d : ℕ} {r : ℝ} {θ q : ℝ≥0∞}
    (hθ : 0 < θ) (hq2 : 2 < q) (hqtop : q ≠ ⊤) (hEmb : HasWeightedEmbedding θ 1 r) :
    ∃ C_tem : ℝ, 0 < C_tem ∧ ∀ (L K : ℕ) (f : WeightedWienerSpace d r θ),
      (∀ j ∈ Finset.range (L + 1), ∀ k ∈ hypLayer d j,
        UnitAddTorus.mFourierCoeff f.toLpOne k = 0) →
      (eLpNorm (trigSumHypCross hθ hEmb K f : UnitAddTorus (Fin d) → ℂ) q volume).toReal ≤
        C_tem * (∑ j ∈ Finset.Icc (L + 1) K,
          ((2 : ℝ) ^ ((j : ℝ) * (1 / 2 - 1 / q.toReal)) *
            ‖blockDiagOp d r (hypLayer d j) hθ (by norm_num : (0 : ℝ≥0∞) < 2)
              (WeightedWienerSpace.coeffMap d r hθ f)‖) ^ q.toReal) ^ (1 / q.toReal) := by
  have h2_lt_qR : 2 < q.toReal := by
    simpa using ENNReal.toReal_strict_mono hqtop hq2
  have hqR_pos : 0 < q.toReal := lt_trans two_pos h2_lt_qR
  obtain ⟨C_tem, hC_tem, hTem⟩ := UnitAddTorus.temlyakov_trigPoly_eLpNorm_le d one_lt_two h2_lt_qR
  refine ⟨C_tem, hC_tem, fun L K f hzero ↦ ?_⟩
  let S : Finset (Fin d → ℤ) :=
    (PaperLib.UnitAddTorus.cubeFinset d K).filter fun m ↦
      L + 1 ≤ UnitAddTorus.dyadicIndexNorm m ∧ UnitAddTorus.dyadicIndexNorm m ≤ K
  have hmem2 : MemLp (trigSumHypCross hθ hEmb K f : UnitAddTorus (Fin d) → ℂ)
      (ENNReal.ofReal 2) volume :=
    (trigSumHypCross hθ hEmb K f).continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hsupp : ∀ m : Fin d → ℤ, m ∉ S →
      UnitAddTorus.dyadicBlockSum
        (trigSumHypCross hθ hEmb K f : UnitAddTorus (Fin d) → ℂ) m = 0 := by
    intro m hm
    rw [dyadicBlockSum_trigSumHypCross_eq]
    split_ifs with hK
    · have hm_lt : UnitAddTorus.dyadicIndexNorm m < L + 1 := by
        by_contra hge
        apply hm
        refine Finset.mem_filter.mpr ⟨PaperLib.UnitAddTorus.mem_cubeFinset.mpr fun i ↦ ?_,
          by omega, hK⟩
        rw [UnitAddTorus.dyadicIndexNorm_def] at hK
        have hi : (m i).natAbs ≤ ∑ j : Fin d, (m j).natAbs :=
          Finset.single_le_sum (f := fun j : Fin d ↦ (m j).natAbs)
            (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        omega
      ext x
      simp only [Pi.zero_apply]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_layer : k ∈ hypLayer d (UnitAddTorus.dyadicIndexNorm m) :=
        dyadicIntBox_subset_hypLayer m hk
      rw [hzero (UnitAddTorus.dyadicIndexNorm m) (Finset.mem_range.mpr hm_lt) k hk_layer,
        zero_mul]
    · rfl
  have hTem_f := hTem S (trigSumHypCross hθ hEmb K f) hmem2 hsupp
  rw [ENNReal.ofReal_toReal hqtop] at hTem_f
  have h2_ofReal : (ENNReal.ofReal 2) = (2 : ℝ≥0∞) := by norm_num
  rw [h2_ofReal] at hTem_f
  refine hTem_f.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) (Real.rpow_nonneg zero_le_two _)) ?_
    (by positivity)) hC_tem.le)
  have hmaps : ∀ m ∈ S, UnitAddTorus.dyadicIndexNorm m ∈ Finset.Icc (L + 1) K := fun m hm ↦ by
    have := (Finset.mem_filter.mp hm).2
    exact Finset.mem_Icc.mpr this
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hj_le : j ≤ K := (Finset.mem_Icc.mp hj).2
  let Fj := S.filter fun m ↦ UnitAddTorus.dyadicIndexNorm m = j
  let Mj := (PaperLib.UnitAddTorus.cubeFinset d j).filter fun m ↦ UnitAddTorus.dyadicIndexNorm m = j
  have hFj_sub : Fj ⊆ Mj := fun m hm ↦ by
    have hnorm := (Finset.mem_filter.mp hm).2
    refine Finset.mem_filter.mpr ⟨PaperLib.UnitAddTorus.mem_cubeFinset.mpr fun i ↦ ?_, hnorm⟩
    rw [UnitAddTorus.dyadicIndexNorm_def] at hnorm
    have hi : (m i).natAbs ≤ ∑ u : Fin d, (m u).natAbs :=
      Finset.single_le_sum (f := fun u : Fin d ↦ (m u).natAbs)
        (fun u _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hterm_eq (m : Fin d → ℤ) (hm : m ∈ Fj) :
      (eLpNorm (UnitAddTorus.dyadicBlockSum
        (trigSumHypCross hθ hEmb K f : UnitAddTorus (Fin d) → ℂ) m) 2 volume).toReal ^ q.toReal *
          (2 : ℝ) ^ ((UnitAddTorus.dyadicIndexNorm m : ℝ) * (q.toReal / 2 - 1)) =
        (eLpNorm (fun x : UnitAddTorus (Fin d) ↦
          ∑ k ∈ UnitAddTorus.dyadicIntBox m,
            UnitAddTorus.mFourierCoeff f.toLpOne k * UnitAddTorus.mFourier k x) 2 volume).toReal ^
          q.toReal * (2 : ℝ) ^ ((j : ℝ) * (q.toReal / 2 - 1)) := by
    have hnorm : UnitAddTorus.dyadicIndexNorm m = j := (Finset.mem_filter.mp hm).2
    rw [dyadicBlockSum_trigSumHypCross_eq,
      ite_eq_left_iff.mpr (fun hnot ↦ absurd (by omega) hnot), hnorm]
  calc ∑ m ∈ Fj, (eLpNorm (UnitAddTorus.dyadicBlockSum
          (trigSumHypCross hθ hEmb K f : UnitAddTorus (Fin d) → ℂ) m) 2 volume).toReal ^
            q.toReal * (2 : ℝ) ^ ((UnitAddTorus.dyadicIndexNorm m : ℝ) * (q.toReal / 2 - 1))
      = (∑ m ∈ Fj, (eLpNorm (fun x : UnitAddTorus (Fin d) ↦
          ∑ k ∈ UnitAddTorus.dyadicIntBox m,
            UnitAddTorus.mFourierCoeff f.toLpOne k * UnitAddTorus.mFourier k x) 2 volume).toReal ^
            q.toReal) * (2 : ℝ) ^ ((j : ℝ) * (q.toReal / 2 - 1)) := by
          rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_mul]
    _ ≤ (∑ m ∈ Mj, (eLpNorm (fun x : UnitAddTorus (Fin d) ↦
          ∑ k ∈ UnitAddTorus.dyadicIntBox m,
            UnitAddTorus.mFourierCoeff f.toLpOne k * UnitAddTorus.mFourier k x) 2 volume).toReal ^
            q.toReal) * (2 : ℝ) ^ ((j : ℝ) * (q.toReal / 2 - 1)) := by
          refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg hFj_sub
            fun _ _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg _) (Real.rpow_nonneg zero_le_two _)
    _ ≤ ((∑ k ∈ hypLayer d j, ‖UnitAddTorus.mFourierCoeff f.toLpOne k‖ ^ 2) ^ (q.toReal / 2)) *
          (2 : ℝ) ^ ((j : ℝ) * (q.toReal / 2 - 1)) :=
          mul_le_mul_of_nonneg_right (sum_dyadicBlockSum_l2_rpow_le h2_lt_qR.le _)
            (Real.rpow_nonneg zero_le_two _)
    _ = ((2 : ℝ) ^ ((j : ℝ) * (1 / 2 - 1 / q.toReal)) *
          ‖blockDiagOp d r (hypLayer d j) hθ (by norm_num : (0 : ℝ≥0∞) < 2)
            (WeightedWienerSpace.coeffMap d r hθ f)‖) ^ q.toReal := by
          rw [Real.mul_rpow (Real.rpow_nonneg zero_le_two _) (norm_nonneg _),
            ← Real.rpow_mul zero_le_two, mul_comm,
            show (j : ℝ) * (1 / 2 - 1 / q.toReal) * q.toReal =
              (j : ℝ) * (q.toReal / 2 - 1) by field_simp [hqR_pos.ne']]
          congr 1
          rw [← blockDiagOp_two_norm_sq_eq hθ f]
          have hnn : 0 ≤ ‖blockDiagOp d r (hypLayer d j) hθ (by norm_num : (0 : ℝ≥0∞) < 2)
              (WeightedWienerSpace.coeffMap d r hθ f)‖ := norm_nonneg _
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn]
          congr 1; norm_cast; ring

/-! ### 3. Mixed Sobolev Space to Weighted Wiener Space Embedding -/

private theorem omegaWeight_rpow_two_mul_le_mixedSobolevWeight {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (k : Fin d → ℤ) :
    omegaWeight k ^ (2 * s) ≤ (2 : ℝ) ^ ((d : ℝ) * s) * UnitAddTorus.mixedSobolevWeight s k := by
  rw [omegaWeight_def, UnitAddTorus.mixedSobolevWeight_def]
  have hterm (i : Fin d) :
      (|(k i : ℝ)| + 1) ^ (2 * s) ≤ 2 ^ s * (1 + (k i : ℝ) ^ 2) ^ s := by
    have hsq : (|(k i : ℝ)| + 1) ^ 2 ≤ 2 * (1 + (k i : ℝ) ^ 2) := by
      have habs : |(k i : ℝ)| ^ 2 = (k i : ℝ) ^ 2 := sq_abs _
      nlinarith [sq_nonneg (|(k i : ℝ)| - 1), habs]
    calc (|(k i : ℝ)| + 1) ^ (2 * s)
        = ((|(k i : ℝ)| + 1) ^ 2) ^ s := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity), Nat.cast_ofNat]
      _ ≤ (2 * (1 + (k i : ℝ) ^ 2)) ^ s := Real.rpow_le_rpow (by positivity) hsq hs
      _ = 2 ^ s * (1 + (k i : ℝ) ^ 2) ^ s := Real.mul_rpow zero_le_two (by positivity)
  have hprod : (∏ i : Fin d, (|(k i : ℝ)| + 1) ^ (2 * s)) ≤
      ∏ i : Fin d, (2 ^ s * (1 + (k i : ℝ) ^ 2) ^ s) :=
    Finset.prod_le_prod₀ (fun i _ ↦ Real.rpow_nonneg (by positivity) _) fun i _ ↦ hterm i
  rw [Real.finsetProd_rpow _ _ (fun i _ ↦ by positivity)] at hprod
  refine hprod.trans_eq ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.rpow_natCast (2 ^ s) d, ← Real.rpow_mul zero_le_two, mul_comm s (d : ℝ)]

/-- Canonical linear embedding from `MixedSobolevSpace d s` into `WeightedWienerSpace d s 2`. -/
def mixedSobolevToWiener (d : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    UnitAddTorus.MixedSobolevSpace d s →ₗ[ℂ] WeightedWienerSpace d s 2 where
  toFun f :=
    ⟨ContinuousMap.toLp 1 (volume : Measure (UnitAddTorus (Fin d))) ℂ f.toFun, by
      rw [wienerWeightedENorm_def,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
          (measurable_of_countable _).aestronglyMeasurable, ENNReal.toReal_ofNat, lintegral_count]
      have hterm_le (k : Fin d → ℤ) :
          ‖omegaWeight k ^ s * ‖UnitAddTorus.mFourierCoeff
            (ContinuousMap.toLp 1 (volume : Measure (UnitAddTorus (Fin d))) ℂ f.toFun :
              UnitAddTorus (Fin d) → ℂ) k‖‖ₑ ^ (2 : ℝ) ≤
            ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) * s)) *
              ENNReal.ofReal (UnitAddTorus.mixedSobolevWeight s k *
                ‖UnitAddTorus.mFourierCoeff f.toFun k‖ ^ 2) := by
        have hcoeff : UnitAddTorus.mFourierCoeff
            (ContinuousMap.toLp 1 (volume : Measure (UnitAddTorus (Fin d))) ℂ f.toFun :
              UnitAddTorus (Fin d) → ℂ) k = UnitAddTorus.mFourierCoeff f.toFun k :=
          WeightedWienerSpace.mFourierCoeff_ae_eq (ContinuousMap.coeFn_toLp _ _) k
        have hnn : 0 ≤ omegaWeight k ^ s * ‖UnitAddTorus.mFourierCoeff f.toFun k‖ :=
          mul_nonneg (Real.rpow_nonneg (omegaWeight_nonneg k) _) (norm_nonneg _)
        rw [hcoeff, Real.eNorm_eq_ofReal hnn, ENNReal.ofReal_rpow_of_nonneg hnn (by norm_num),
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.rpow_two, mul_pow, ← Real.rpow_natCast (omegaWeight k ^ s) 2,
          ← Real.rpow_mul (omegaWeight_nonneg k), Nat.cast_ofNat, mul_comm s 2]
        calc omegaWeight k ^ (2 * s) * ‖UnitAddTorus.mFourierCoeff f.toFun k‖ ^ 2
            ≤ ((2 : ℝ) ^ ((d : ℝ) * s) * UnitAddTorus.mixedSobolevWeight s k) *
                ‖UnitAddTorus.mFourierCoeff f.toFun k‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (omegaWeight_rpow_two_mul_le_mixedSobolevWeight hs k)
                (sq_nonneg _)
          _ = _ := by ring
      have hsum_le :
          (∑' k : Fin d → ℤ,
            ‖omegaWeight k ^ s * ‖UnitAddTorus.mFourierCoeff
              (ContinuousMap.toLp 1 (volume : Measure (UnitAddTorus (Fin d))) ℂ f.toFun :
                UnitAddTorus (Fin d) → ℂ) k‖‖ₑ ^ (2 : ℝ)) ≤
            ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) * s)) *
              (UnitAddTorus.mixedSobolevComplexENorm s f.toFun) ^ (2 : ℝ) := by
        rw [UnitAddTorus.mixedSobolevComplexENorm_sq, ← ENNReal.tsum_mul_left]
        exact tsum_le_tsum hterm_le
      have hfin : (∑' k : Fin d → ℤ,
          ‖omegaWeight k ^ s * ‖UnitAddTorus.mFourierCoeff
            (ContinuousMap.toLp 1 (volume : Measure (UnitAddTorus (Fin d))) ℂ f.toFun :
              UnitAddTorus (Fin d) → ℂ) k‖‖ₑ ^ (2 : ℝ)) < ⊤ :=
        hsum_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.rpow_lt_top_of_nonneg (by norm_num) f.finite))
      exact (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin.ne).ne⟩
  map_add' f g := by
    apply WeightedWienerSpace.ext
    rw [WeightedWienerSpace.toLpOne_add]
    exact (ContinuousMap.toLp 1 (volume : Measure (UnitAddTorus (Fin d))) ℂ).map_add f.toFun g.toFun
  map_smul' c f := by
    apply WeightedWienerSpace.ext
    rw [RingHom.id_apply, WeightedWienerSpace.toLpOne_smul]
    exact (ContinuousMap.toLp 1 (volume : Measure (UnitAddTorus (Fin d))) ℂ).map_smul c f.toFun

theorem mixedSobolevToWiener_toLpOne {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (f : UnitAddTorus.MixedSobolevSpace d s) :
    (mixedSobolevToWiener d hs f).toLpOne =
      ContinuousMap.toLp 1 (volume : Measure (UnitAddTorus (Fin d))) ℂ f.toFun := by
  unfold mixedSobolevToWiener; rfl

theorem norm_mixedSobolevToWiener_le {d : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (f : UnitAddTorus.MixedSobolevSpace d s) :
    ‖mixedSobolevToWiener d hs f‖ ≤ (2 : ℝ) ^ ((d : ℝ) * s / 2) * ‖f‖ := by
  have h1 : ENNReal.ofReal ‖mixedSobolevToWiener d hs f‖ ≤
      ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) * s / 2)) *
        UnitAddTorus.mixedSobolevComplexENorm s f.toFun := by
    rw [WeightedWienerSpace.ofReal_norm_eq, wienerWeightedENorm_def,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        (measurable_of_countable _).aestronglyMeasurable, ENNReal.toReal_ofNat, lintegral_count]
    have hsum_le :
        (∑' k : Fin d → ℤ,
          ‖omegaWeight k ^ s * ‖UnitAddTorus.mFourierCoeff
            (mixedSobolevToWiener d hs f).toLpOne k‖‖ₑ ^ (2 : ℝ)) ≤
          ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) * s)) *
            (UnitAddTorus.mixedSobolevComplexENorm s f.toFun) ^ (2 : ℝ) := by
      rw [UnitAddTorus.mixedSobolevComplexENorm_sq, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun k ↦ ?_
      have hcoeff : UnitAddTorus.mFourierCoeff (mixedSobolevToWiener d hs f).toLpOne k =
          UnitAddTorus.mFourierCoeff f.toFun k :=
        WeightedWienerSpace.mFourierCoeff_ae_eq (ContinuousMap.coeFn_toLp _ _) k
      have hnn : 0 ≤ omegaWeight k ^ s * ‖UnitAddTorus.mFourierCoeff f.toFun k‖ :=
        mul_nonneg (Real.rpow_nonneg (omegaWeight_nonneg k) _) (norm_nonneg _)
      rw [hcoeff, Real.eNorm_eq_ofReal hnn, ENNReal.ofReal_rpow_of_nonneg hnn (by norm_num),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.rpow_two, mul_pow, ← Real.rpow_natCast (omegaWeight k ^ s) 2,
        ← Real.rpow_mul (omegaWeight_nonneg k), Nat.cast_ofNat, mul_comm s 2]
      calc omegaWeight k ^ (2 * s) * ‖UnitAddTorus.mFourierCoeff f.toFun k‖ ^ 2
          ≤ ((2 : ℝ) ^ ((d : ℝ) * s) * UnitAddTorus.mixedSobolevWeight s k) *
              ‖UnitAddTorus.mFourierCoeff f.toFun k‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (omegaWeight_rpow_two_mul_le_mixedSobolevWeight hs k)
              (sq_nonneg _)
        _ = _ := by ring
    refine (ENNReal.rpow_le_rpow hsum_le (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← Real.rpow_mul zero_le_two, ← ENNReal.rpow_mul,
      mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
    congr 3; ring
  rw [← UnitAddTorus.MixedSobolevSpace.ofReal_norm_eq f, ← ENNReal.ofReal_mul (by positivity)] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1

theorem quasiOpENorm_mixedSobolevToWiener_lt_top (d : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    PaperLib.NormedSpace.quasiOpENorm (mixedSobolevToWiener d hs) < ⊤ :=
  (PaperLib.NormedSpace.quasiOpENorm_le_of_forall (r := (2 : ℝ) ^ ((d : ℝ) * s / 2)) fun f hf ↦
    (norm_mixedSobolevToWiener_le hs f).trans
      (mul_le_of_le_one_right (by positivity) hf)).trans_lt ENNReal.ofReal_lt_top

end

end Papers.arxiv_2611_12558
