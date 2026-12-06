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

public import Papers.arxiv_2611_12558.Embeddings

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Gelfand Numbers, Gelfand Widths, and Finite Sequence Space Bounds

This file formalizes the comparison between Gelfand numbers and Gelfand widths
(`quasiGelfandNumber_le_eGelfandWidth`, `eGelfandWidth_le_two_mul_gelfandNumber`), the
$s$-number properties (S1)--(S4) and layer-splitting subadditivity for
`PaperLib.NormedSpace.quasiGelfandNumber`, the reduction `quasiGelfandNumber_embedSpace_eq` of
weighted
Wiener embeddings to diagonal operators, hyperbolic layer block bounds, the finite sequence space
Gelfand-number lemma `quasiGelfandNumber_lpFiniteId_rev` together with Foucart--Pajor--Rauhut--
Ullrich and Vybíral bridges, and the sampling-to-Gelfand lower bound
`eGelfandWidth_le_eSamplingWidthLp` from arXiv:2611.12558v1.
-/

public section

noncomputable section

open MeasureTheory Filter Finset
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2611_12558

/-! ### 1. Gelfand Widths vs. Gelfand Numbers -/

/-- For any symmetric quasi-normed domain `X` and normed codomain `Y`, the Gelfand number
`quasiGelfandNumber ι m` is bounded above by the Gelfand width `eGelfandWidth ι m`. -/
theorem quasiGelfandNumber_le_eGelfandWidth {X Y : Type*}
    [AddCommGroup X] [Module ℂ X] [Norm X] [SeminormedAddCommGroup Y] [NormedSpace ℂ Y]
    (ι : X →ₗ[ℂ] Y) (hsym : ∀ x : X, ‖-x‖ = ‖x‖) (m : ℕ) :
    PaperLib.NormedSpace.quasiGelfandNumber ι m ≤ eGelfandWidth ι m := by
  rw [eGelfandWidth_def]; refine le_iInf₂ fun L R ↦ ?_
  let φ : X →ₗ[ℂ] (Fin m → ℂ) := LinearMap.pi fun j ↦ (L j).1
  have hrank : Module.rank ℂ (X ⧸ LinearMap.ker φ) ≤ m := by
    have hle := φ.quotKerEquivRange.lift_rank_eq.le.trans
      (Cardinal.lift_le.mpr (Submodule.rank_le (LinearMap.range φ)))
    rw [rank_fun'] at hle
    simpa only [Cardinal.lift_natCast, Cardinal.lift_le_nat_iff, Fintype.card_fin] using hle
  refine (PaperLib.NormedSpace.quasiGelfandNumber_le ι hrank).trans ?_
  rw [PaperLib.NormedSpace.quasiSubmoduleENorm_def]; refine iSup_le fun x ↦ ?_
  set S := ⨆ y : {y : X // ‖y‖ ≤ 1}, ENNReal.ofReal ‖ι y.1 - R (fun j ↦ (L j).1 y.1)‖
  have hxM : φ x.1 = 0 := x.2.1
  have h1 : ENNReal.ofReal ‖ι x.1 - R 0‖ ≤ S := by
    simpa only [show (fun j ↦ (L j).1 x.1) = 0 from hxM] using le_iSup
      (fun y : {y : X // ‖y‖ ≤ 1} ↦ ENNReal.ofReal ‖ι y.1 - R (fun j ↦ (L j).1 y.1)‖)
      ⟨x.1, x.2.2⟩
  have h2 : ENNReal.ofReal ‖ι (-x.1) - R 0‖ ≤ S := by
    simpa only [show (fun j ↦ (L j).1 (-x.1)) = 0 from funext fun j ↦ by
      have hj : (L j).1 x.1 = 0 := congrFun hxM j; simp [hj]] using le_iSup
      (fun y : {y : X // ‖y‖ ≤ 1} ↦ ENNReal.ofReal ‖ι y.1 - R (fun j ↦ (L j).1 y.1)‖)
      ⟨-x.1, by rw [hsym]; exact x.2.2⟩
  have hnorm2 : 2 * ‖ι x.1‖ ≤ ‖ι x.1 - R 0‖ + ‖ι (-x.1) - R 0‖ := calc
    2 * ‖ι x.1‖ = ‖(2 : ℂ) • ι x.1‖ := by rw [norm_smul]; norm_num
    _ = ‖(ι x.1 - R 0) - (ι (-x.1) - R 0)‖ := by rw [map_neg, two_smul]; congr 1; abel
    _ ≤ ‖ι x.1 - R 0‖ + ‖ι (-x.1) - R 0‖ := norm_sub_le _ _
  have he2 : (2 : ℝ≥0∞) * ENNReal.ofReal ‖ι x.1‖ ≤ 2 * S := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    exact (ENNReal.ofReal_le_ofReal hnorm2).trans ((ENNReal.ofReal_add (norm_nonneg _)
      (norm_nonneg _)).le.trans ((add_le_add h1 h2).trans_eq (by rw [← two_mul]; norm_num)))
  calc ENNReal.ofReal ‖ι x.1‖
      = (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) * ENNReal.ofReal ‖ι x.1‖) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    _ ≤ (2 : ℝ≥0∞)⁻¹ * (2 * S) := mul_le_mul_right he2 _
    _ = S := by rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

/-- For normed spaces `X, Y` and a continuous linear map `ι : X →L[ℂ] Y`,
`eGelfandWidth ι m ≤ 2 * ENNReal.ofReal (ι.gelfandNumber m)`. -/
theorem eGelfandWidth_le_two_mul_gelfandNumber {X Y : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℂ X] [SeminormedAddCommGroup Y] [NormedSpace ℂ Y]
    (ι : X →L[ℂ] Y) (m : ℕ) :
    eGelfandWidth (ι : X →ₗ[ℂ] Y) m ≤ 2 * ENNReal.ofReal (ι.gelfandNumber m) := by
  have hmem (M : Submodule ℂ X) (hM : Module.rank ℂ (X ⧸ M) ≤ m) :
      eGelfandWidth (ι : X →ₗ[ℂ] Y) m ≤ 2 * ENNReal.ofReal ‖ι ∘L M.subtypeL‖ := by
    let M' := M.topologicalClosure
    have : IsClosed (M' : Set X) := M.isClosed_topologicalClosure
    have hrank' : Module.rank ℂ (X ⧸ M') ≤ m :=
      ((Submodule.factor (Submodule.le_topologicalClosure M)).quotKerEquivOfSurjective
        (Submodule.factor_surjective _)).rank_eq.symm.le.trans ((rank_quotient_le _).trans hM)
    have hnorm' : ‖ι ∘L M'.subtypeL‖ ≤ ‖ι ∘L M.subtypeL‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (ι ∘L M.subtypeL)) fun x ↦ ?_
      obtain ⟨u, huM, hu_tend⟩ := mem_closure_iff_seq_limit.mp x.2
      exact le_of_tendsto_of_tendsto' ((ι.continuous.norm.tendsto x.1).comp hu_tend)
        (tendsto_const_nhds.mul ((continuous_norm.tendsto x.1).comp hu_tend)) fun n ↦
          (ι ∘L M.subtypeL).le_opNorm ⟨u n, huM n⟩
    have hfin : Module.Finite ℂ (X ⧸ M') :=
      Module.rank_lt_aleph0_iff.mp (hrank'.trans_lt Cardinal.natCast_lt_aleph0)
    set k := Module.finrank ℂ (X ⧸ M')
    have hk : k ≤ m := by
      rw [← Nat.cast_le (α := Cardinal), Module.finrank_eq_rank]; simpa using hrank'
    let b := Module.finBasis ℂ (X ⧸ M')
    let mkQL := M'.mkQ.mkContinuous 1 fun x ↦ by simpa using Submodule.Quotient.norm_mk_le M' x
    let L : Fin m → {φ : X →ₗ[ℂ] ℂ // PaperLib.NormedSpace.quasiOpENorm φ < ⊤} := fun i ↦
      if hi : (i : ℕ) < k then
        ⟨(((b.coord ⟨i, hi⟩).toContinuousLinearMap.comp mkQL : X →L[ℂ] ℂ) : X →ₗ[ℂ] ℂ), by
          rw [PaperLib.NormedSpace.quasiOpENorm_clm_eq]; exact ENNReal.ofReal_lt_top⟩
      else ⟨0, by simp [PaperLib.NormedSpace.quasiOpENorm_zero]⟩
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    set ε := (δ : ℝ) / (‖ι ∘L M.subtypeL‖ + 1)
    have hε : 0 < ε := div_pos hδ (by positivity)
    have hlift (q : X ⧸ M') : ∃ x : X, M'.mkQ x = q ∧ ‖x‖ ≤ (1 + ε) * ‖q‖ := by
      by_cases hq : q = 0
      · subst hq; exact ⟨0, map_zero _, by simp⟩
      · obtain ⟨x, hx_mk, hx_norm⟩ :=
          Submodule.Quotient.norm_mk_lt q (mul_pos hε (norm_pos_iff.mpr hq))
        exact ⟨x, hx_mk, hx_norm.le.trans_eq (by ring)⟩
    choose lift hlift_mk hlift_norm using hlift
    let R (c : Fin m → ℂ) := ι (lift (∑ j : Fin k, c ⟨j.1, lt_of_lt_of_le j.2 hk⟩ • b j))
    have hwidth : eGelfandWidth (ι : X →ₗ[ℂ] Y) m ≤
        ENNReal.ofReal (‖ι ∘L M.subtypeL‖ * (2 + ε)) := by
      rw [eGelfandWidth_def]
      refine iInf₂_le_of_le L R (iSup_le fun x ↦ ENNReal.ofReal_le_ofReal ?_)
      have hsum : (∑ j : Fin k, (L ⟨j.1, lt_of_lt_of_le j.2 hk⟩).1 x.1 • b j) = M'.mkQ x.1 := by
        simp_rw [show ∀ j : Fin k, (L ⟨j.1, lt_of_lt_of_le j.2 hk⟩).1 x.1 =
          b.coord j (M'.mkQ x.1) from fun j ↦ by simp [L, j.2, mkQL]]
        exact b.sum_repr (M'.mkQ x.1)
      set y := lift (M'.mkQ x.1)
      have hsub_mem : x.1 - y ∈ M' := by
        rw [← Submodule.Quotient.mk_eq_zero, ← M'.mkQ_apply, map_sub, hlift_mk, sub_self]
      have hy_norm : ‖y‖ ≤ 1 + ε := (hlift_norm _).trans (by
        have hq : ‖M'.mkQ x.1‖ ≤ 1 := (Submodule.Quotient.norm_mk_le M' x.1).trans x.2; nlinarith)
      rw [show (ι : X →ₗ[ℂ] Y) x.1 - R (fun j ↦ (L j).1 x.1) = ι (x.1 - y) by
        simp only [R, hsum, y, ContinuousLinearMap.coe_coe, map_sub]]
      exact ((ι ∘L M'.subtypeL).le_opNorm ⟨x.1 - y, hsub_mem⟩).trans (mul_le_mul hnorm'
        ((norm_sub_le x.1 y).trans (by linarith [x.2, hy_norm]))
        (norm_nonneg _) (norm_nonneg (ι ∘L M.subtypeL)))
    have h1 : ‖ι ∘L M.subtypeL‖ * ε ≤ (δ : ℝ) := by
      dsimp only [ε]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg (ι ∘L M.subtypeL), NNReal.coe_nonneg δ]
    refine hwidth.trans ((ENNReal.ofReal_le_ofReal (show ‖ι ∘L M.subtypeL‖ * (2 + ε) ≤
        2 * ‖ι ∘L M.subtypeL‖ + (δ : ℝ) by nlinarith [h1])).trans_eq ?_)
    rw [ENNReal.ofReal_add (by positivity) (NNReal.coe_nonneg δ),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal]
  rw [ContinuousLinearMap.gelfandNumber_def]
  have : Nonempty {M : Submodule ℂ X // Module.rank ℂ (X ⧸ M) ≤ m} := ⟨⟨⊤, by simp⟩⟩
  rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_iInf, ENNReal.mul_iInf (by norm_num)]
  exact le_iInf fun M ↦ by rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm]; exact hmem M.1 M.2

/-! ### 2. `s`-Number Properties and Layer-Splitting Subadditivity -/

/-- `(S1)`: The zeroth Gelfand number equals the quasi-operator norm `quasiOpENorm T`. -/
theorem quasiGelfandNumber_zero_eq {E F : Type*}
    [AddCommGroup E] [Module ℂ E] [Norm E] [AddCommGroup F] [Module ℂ F] [Norm F]
    (T : E →ₗ[ℂ] F) : PaperLib.NormedSpace.quasiGelfandNumber T 0 =
      PaperLib.NormedSpace.quasiOpENorm T := by
  refine le_antisymm ?_ (PaperLib.NormedSpace.le_quasiGelfandNumber_iff.mpr fun M hM ↦ ?_)
  · refine (PaperLib.NormedSpace.quasiGelfandNumber_le T (M := ⊤) (by simp)).trans ?_
    rw [PaperLib.NormedSpace.quasiSubmoduleENorm_def, PaperLib.NormedSpace.quasiOpENorm_def]
    exact iSup_le fun x ↦
      le_iSup (fun y : {y : E // ‖y‖ ≤ 1} ↦ ENNReal.ofReal ‖T y.1‖) ⟨x.1, x.2.2⟩
  · have : Subsingleton (E ⧸ M) := rank_zero_iff.mp (le_antisymm (by simpa using hM) bot_le)
    have htop : M = ⊤ := Submodule.eq_top_iff'.mpr fun x ↦
      (Submodule.Quotient.mk_eq_zero M).mp (Subsingleton.elim _ _)
    subst htop; rw [PaperLib.NormedSpace.quasiOpENorm_def,
      PaperLib.NormedSpace.quasiSubmoduleENorm_def]
    exact iSup_le fun x ↦ le_iSup
      (fun y : {y : E // y ∈ (⊤ : Submodule ℂ E) ∧ ‖y‖ ≤ 1} ↦ ENNReal.ofReal ‖T y.1‖)
      ⟨x.1, trivial, x.2⟩

/-- `(S2)`: Mixed-index submultiplicativity of `quasiGelfandNumber` for quasi-normed codomains
when both Gelfand numbers are finite (in particular whenever `quasiOpENorm < ⊤`). -/
theorem quasiGelfandNumber_comp_add_le {E F G : Type*}
    [AddCommGroup E] [Module ℂ E] [Norm E] [AddCommGroup F] [Module ℂ F] [Norm F]
    [AddCommGroup G] [Module ℂ G] [Norm G] {K_F K_G : ℝ}
    (hF : NormedSpace.IsQuasiNorm ℂ F K_F) (hG : NormedSpace.IsQuasiNorm ℂ G K_G)
    (R : F →ₗ[ℂ] G) (S : E →ₗ[ℂ] F) (m₁ m₂ : ℕ)
    (hR : PaperLib.NormedSpace.quasiGelfandNumber R m₁ < ⊤)
    (hS : PaperLib.NormedSpace.quasiGelfandNumber S m₂ < ⊤) :
    PaperLib.NormedSpace.quasiGelfandNumber (R.comp S) (m₁ + m₂) ≤
      PaperLib.NormedSpace.quasiGelfandNumber R m₁ *
        PaperLib.NormedSpace.quasiGelfandNumber S m₂ := by
  have hpair (N : {M : Submodule ℂ F // Module.rank ℂ (F ⧸ M) ≤ m₁})
      (M : {M : Submodule ℂ E // Module.rank ℂ (E ⧸ M) ≤ m₂}) :
      PaperLib.NormedSpace.quasiGelfandNumber (R.comp S) (m₁ + m₂) ≤
        PaperLib.NormedSpace.quasiSubmoduleENorm R N.1 *
          PaperLib.NormedSpace.quasiSubmoduleENorm S M.1 := by
    set K : Submodule ℂ M.1 := N.1.comap (S.comp M.1.subtype)
    set L : Submodule ℂ E := K.map M.1.subtype
    have hLM : L ≤ M.1 := Submodule.map_subtype_le M.1 K
    have hK_codim : Module.rank ℂ (M.1 ⧸ K) ≤ m₁ := by
      let φ := N.1.mkQ.comp (S.comp M.1.subtype)
      have hle := φ.quotKerEquivRange.lift_rank_eq.le.trans
        (Cardinal.lift_le.mpr ((Submodule.rank_le _).trans N.2))
      rwa [show LinearMap.ker φ = K by ext x; simp [φ, K],
        Cardinal.lift_natCast, Cardinal.lift_le_nat_iff] at hle
    have hL_codim : Module.rank ℂ (E ⧸ L) ≤ ↑(m₁ + m₂) := by
      let ψ := Submodule.factor hLM
      let ι := K.liftQ (L.mkQ.comp M.1.subtype) fun x hx ↦ by
        simpa [L, LinearMap.mem_ker, Submodule.Quotient.mk_eq_zero] using hx
      have hkerψ : LinearMap.ker ψ ≤ LinearMap.range ι := fun q hq ↦ by
        obtain ⟨x, rfl⟩ := L.mkQ_surjective q
        exact ⟨Submodule.Quotient.mk
          ⟨x, by simpa [ψ, Submodule.Quotient.mk_eq_zero] using hq⟩, rfl⟩
      have h1 := Submodule.rank_quotient_add_rank (LinearMap.ker ψ)
      rw [(ψ.quotKerEquivOfSurjective (Submodule.factor_surjective hLM)).rank_eq] at h1
      have hker_le : Module.rank ℂ (LinearMap.ker ψ) ≤ m₁ :=
        (Submodule.rank_mono hkerψ).trans <| by
          simpa only [Cardinal.lift_natCast, Cardinal.lift_le_nat_iff] using
            (lift_rank_range_le ι).trans (Cardinal.lift_le.mpr hK_codim)
      rw [← h1, Nat.cast_add, add_comm]; exact add_le_add hker_le M.2
    refine (PaperLib.NormedSpace.quasiGelfandNumber_le (R.comp S) hL_codim).trans ?_
    rw [PaperLib.NormedSpace.quasiSubmoduleENorm_def]; refine iSup_le fun x ↦ ?_
    obtain ⟨y, hyK, hyx⟩ := Submodule.mem_map.mp x.2.1
    have hSxN : S x.1 ∈ N.1 := by rw [← hyx]; exact hyK
    by_cases hSx0 : S x.1 = 0; · simp [hSx0, hG.norm_zero]
    have hSx_pos : 0 < ‖S x.1‖ := (hF.norm_pos_iff _).mpr hSx0
    set c : ℂ := ((‖S x.1‖⁻¹ : ℝ) : ℂ)
    have hc_norm : ‖c‖ = ‖S x.1‖⁻¹ := by
      simp only [c, Complex.norm_real]
      rw [Real.norm_of_nonneg (inv_nonneg.mpr hSx_pos.le)]
    have hR_le : ENNReal.ofReal ‖R (c • S x.1)‖ ≤
      PaperLib.NormedSpace.quasiSubmoduleENorm R N.1 := by
      rw [PaperLib.NormedSpace.quasiSubmoduleENorm_def]
      exact le_iSup (fun y : {y : F // y ∈ N.1 ∧ ‖y‖ ≤ 1} ↦ ENNReal.ofReal ‖R y.1‖)
        ⟨c • S x.1, N.1.smul_mem c hSxN, by
          rw [hF.norm_smul, hc_norm, inv_mul_cancel₀ hSx_pos.ne']⟩
    have hS_le : ENNReal.ofReal ‖S x.1‖ ≤ PaperLib.NormedSpace.quasiSubmoduleENorm S M.1 := by
      rw [PaperLib.NormedSpace.quasiSubmoduleENorm_def]
      exact le_iSup (fun y : {y : E // y ∈ M.1 ∧ ‖y‖ ≤ 1} ↦ ENNReal.ofReal ‖S y.1‖)
        ⟨x.1, hLM x.2.1, x.2.2⟩
    have hRS_eq : ‖R (S x.1)‖ = ‖R (c • S x.1)‖ * ‖S x.1‖ := by
      rw [map_smul, hG.norm_smul, hc_norm]; field_simp [hSx_pos.ne']
    rw [LinearMap.comp_apply, hRS_eq, ENNReal.ofReal_mul (hG.norm_nonneg _)]
    exact mul_le_mul' hR_le hS_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  set cR := (PaperLib.NormedSpace.quasiGelfandNumber R m₁).toNNReal
  set cS := (PaperLib.NormedSpace.quasiGelfandNumber S m₂).toNNReal
  have hcR : (cR : ℝ≥0∞) = PaperLib.NormedSpace.quasiGelfandNumber R m₁ :=
    ENNReal.coe_toNNReal hR.ne
  have hcS : (cS : ℝ≥0∞) = PaperLib.NormedSpace.quasiGelfandNumber S m₂ :=
    ENNReal.coe_toNNReal hS.ne
  set δ := min (ε / (2 * (cR + cS + 1))) 1
  have hδ_pos : 0 < δ := lt_min (div_pos hε (by positivity)) one_pos
  have hltR : PaperLib.NormedSpace.quasiGelfandNumber R m₁ < cR + δ := by
    rw [← hcR]; exact_mod_cast lt_add_of_pos_right cR hδ_pos
  have hltS : PaperLib.NormedSpace.quasiGelfandNumber S m₂ < cS + δ := by
    rw [← hcS]; exact_mod_cast lt_add_of_pos_right cS hδ_pos
  rw [PaperLib.NormedSpace.quasiGelfandNumber_def R] at hltR
  rw [PaperLib.NormedSpace.quasiGelfandNumber_def S] at hltS
  obtain ⟨N, hN⟩ := iInf_lt_iff.mp hltR; obtain ⟨M, hM⟩ := iInf_lt_iff.mp hltS
  refine (hpair N M).trans ((mul_le_mul' hN.le hM.le).trans ?_); rw [← hcR, ← hcS]; norm_cast
  have hδ2 : δ * (cR + cS + 1) ≤ ε / 2 := (mul_le_mul_of_nonneg_right (min_le_left _ _)
    (by positivity)).trans_eq (by
      rw [div_eq_mul_inv, mul_inv, mul_assoc, mul_assoc,
        inv_mul_cancel₀ (by positivity : (cR + cS + 1 : ℝ≥0) ≠ 0), mul_one, ← div_eq_mul_inv])
  calc (cR + δ) * (cS + δ) = cR * cS + δ * (cR + cS + δ) := by ring
    _ ≤ cR * cS + δ * (cR + cS + 1) := by gcongr; exact min_le_right _ _
    _ ≤ cR * cS + ε / 2 := by gcongr
    _ ≤ cR * cS + ε := by gcongr; exact half_le_self (by positivity)

/-- Left operator-norm composition bound for `quasiGelfandNumber`. -/
theorem quasiGelfandNumber_comp_le_left {E F G : Type*}
    [AddCommGroup E] [Module ℂ E] [Norm E] [AddCommGroup F] [Module ℂ F] [Norm F]
    [AddCommGroup G] [Module ℂ G] [Norm G] {K_F K_G : ℝ}
    (hF : NormedSpace.IsQuasiNorm ℂ F K_F) (hG : NormedSpace.IsQuasiNorm ℂ G K_G)
    (R : F →ₗ[ℂ] G) (S : E →ₗ[ℂ] F) (m : ℕ)
    (hR : PaperLib.NormedSpace.quasiOpENorm R < ⊤)
      (hS : PaperLib.NormedSpace.quasiGelfandNumber S m < ⊤) :
    PaperLib.NormedSpace.quasiGelfandNumber (R.comp S) m ≤
      PaperLib.NormedSpace.quasiOpENorm R * PaperLib.NormedSpace.quasiGelfandNumber S m := by
  have hR0 : PaperLib.NormedSpace.quasiGelfandNumber R 0 < ⊤ := by rwa [quasiGelfandNumber_zero_eq]
  simpa [zero_add, quasiGelfandNumber_zero_eq] using
    quasiGelfandNumber_comp_add_le hF hG R S 0 m hR0 hS

/-- Right operator-norm composition bound for `quasiGelfandNumber`. -/
theorem quasiGelfandNumber_comp_le_right {E F G : Type*}
    [AddCommGroup E] [Module ℂ E] [Norm E] [AddCommGroup F] [Module ℂ F] [Norm F]
    [AddCommGroup G] [Module ℂ G] [Norm G] {K_F K_G : ℝ}
    (hF : NormedSpace.IsQuasiNorm ℂ F K_F) (hG : NormedSpace.IsQuasiNorm ℂ G K_G)
    (R : F →ₗ[ℂ] G) (S : E →ₗ[ℂ] F) (m : ℕ)
    (hR : PaperLib.NormedSpace.quasiGelfandNumber R m < ⊤)
      (hS : PaperLib.NormedSpace.quasiOpENorm S < ⊤) :
    PaperLib.NormedSpace.quasiGelfandNumber (R.comp S) m ≤
      PaperLib.NormedSpace.quasiGelfandNumber R m * PaperLib.NormedSpace.quasiOpENorm S := by
  have hS0 : PaperLib.NormedSpace.quasiGelfandNumber S 0 < ⊤ := by rwa [quasiGelfandNumber_zero_eq]
  simpa [add_zero, quasiGelfandNumber_zero_eq] using
    quasiGelfandNumber_comp_add_le hF hG R S m 0 hR hS0

private theorem iInf_rpow_add_le {ι : Type*} {p : ℝ} (hp0 : 0 < p)
    (f : ι → ℝ≥0∞) (a b : ℝ≥0∞) (h : ∀ i, a ≤ f i ^ p + b) : a ≤ (⨅ i, f i) ^ p + b := by
  rw [← tsub_le_iff_right, ← ENNReal.rpow_le_rpow_iff (z := 1 / p) (by positivity),
    ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
  refine le_iInf fun i ↦ ?_
  rw [← ENNReal.rpow_le_rpow_iff hp0, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
    ENNReal.rpow_one]
  exact tsub_le_iff_right.mpr (h i)

/-- `(S3)`: `p`-subadditivity of `quasiGelfandNumber` for `p`-normed codomains (`0 < p`). -/
theorem quasiGelfandNumber_add_rpow_le {E F : Type*}
    [AddCommGroup E] [Module ℂ E] [Norm E] [AddCommGroup F] [Module ℂ F] [Norm F]
    {p : ℝ} (hp0 : 0 < p) (hFnn : ∀ x : F, 0 ≤ ‖x‖)
    (hFp : ∀ x y : F, ‖x + y‖ ^ p ≤ ‖x‖ ^ p + ‖y‖ ^ p) (S T : E →ₗ[ℂ] F) (m₁ m₂ : ℕ) :
    PaperLib.NormedSpace.quasiGelfandNumber (S + T) (m₁ + m₂) ^ p ≤
      PaperLib.NormedSpace.quasiGelfandNumber S m₁ ^ p +
        PaperLib.NormedSpace.quasiGelfandNumber T m₂ ^ p := by
  have hpair (M₁ : {M : Submodule ℂ E // Module.rank ℂ (E ⧸ M) ≤ m₁})
      (M₂ : {M : Submodule ℂ E // Module.rank ℂ (E ⧸ M) ≤ m₂}) :
      PaperLib.NormedSpace.quasiGelfandNumber (S + T) (m₁ + m₂) ^ p ≤
        PaperLib.NormedSpace.quasiSubmoduleENorm S M₁.1 ^ p +
          PaperLib.NormedSpace.quasiSubmoduleENorm T M₂.1 ^ p := by
    let f := M₁.1.mkQ.prod M₂.1.mkQ
    have hrank : Module.rank ℂ (E ⧸ (M₁.1 ⊓ M₂.1)) ≤ ↑(m₁ + m₂) := by
      rw [← (by ext x; simp [f] : LinearMap.ker f = M₁.1 ⊓ M₂.1), f.quotKerEquivRange.rank_eq]
      refine (Submodule.rank_le _).trans ?_
      rw [rank_prod, Cardinal.lift_id, Cardinal.lift_id, Nat.cast_add]; exact add_le_add M₁.2 M₂.2
    have hle : PaperLib.NormedSpace.quasiSubmoduleENorm (S + T) (M₁.1 ⊓ M₂.1) ≤
        (PaperLib.NormedSpace.quasiSubmoduleENorm S M₁.1 ^ p +
          PaperLib.NormedSpace.quasiSubmoduleENorm T M₂.1 ^ p) ^ (1 / p) := by
      rw [PaperLib.NormedSpace.quasiSubmoduleENorm_def]; refine iSup_le fun x ↦ ?_
      rw [← ENNReal.rpow_le_rpow_iff hp0, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
        ENNReal.rpow_one]
      have hS_le : ENNReal.ofReal ‖S x.1‖ ≤ PaperLib.NormedSpace.quasiSubmoduleENorm S M₁.1 := by
        rw [PaperLib.NormedSpace.quasiSubmoduleENorm_def]
        exact le_iSup (fun y : {y : E // y ∈ M₁.1 ∧ ‖y‖ ≤ 1} ↦ ENNReal.ofReal ‖S y.1‖)
          ⟨x.1, x.2.1.1, x.2.2⟩
      have hT_le : ENNReal.ofReal ‖T x.1‖ ≤ PaperLib.NormedSpace.quasiSubmoduleENorm T M₂.1 := by
        rw [PaperLib.NormedSpace.quasiSubmoduleENorm_def]
        exact le_iSup (fun y : {y : E // y ∈ M₂.1 ∧ ‖y‖ ≤ 1} ↦ ENNReal.ofReal ‖T y.1‖)
          ⟨x.1, x.2.1.2, x.2.2⟩
      calc ENNReal.ofReal ‖(S + T) x.1‖ ^ p
          = ENNReal.ofReal (‖S x.1 + T x.1‖ ^ p) := by
            rw [LinearMap.add_apply, ENNReal.ofReal_rpow_of_nonneg (hFnn _) hp0.le]
        _ ≤ ENNReal.ofReal (‖S x.1‖ ^ p + ‖T x.1‖ ^ p) := ENNReal.ofReal_le_ofReal (hFp _ _)
        _ = ENNReal.ofReal ‖S x.1‖ ^ p + ENNReal.ofReal ‖T x.1‖ ^ p := by
            rw [ENNReal.ofReal_add (Real.rpow_nonneg (hFnn _) _) (Real.rpow_nonneg (hFnn _) _),
              ENNReal.ofReal_rpow_of_nonneg (hFnn _) hp0.le,
              ENNReal.ofReal_rpow_of_nonneg (hFnn _) hp0.le]
        _ ≤ PaperLib.NormedSpace.quasiSubmoduleENorm S M₁.1 ^ p +
              PaperLib.NormedSpace.quasiSubmoduleENorm T M₂.1 ^ p :=
            add_le_add (ENNReal.rpow_le_rpow hS_le hp0.le) (ENNReal.rpow_le_rpow hT_le hp0.le)
    calc PaperLib.NormedSpace.quasiGelfandNumber (S + T) (m₁ + m₂) ^ p
        ≤ PaperLib.NormedSpace.quasiSubmoduleENorm (S + T) (M₁.1 ⊓ M₂.1) ^ p :=
          ENNReal.rpow_le_rpow (PaperLib.NormedSpace.quasiGelfandNumber_le _ hrank) hp0.le
      _ ≤ ((PaperLib.NormedSpace.quasiSubmoduleENorm S M₁.1 ^ p +
            PaperLib.NormedSpace.quasiSubmoduleENorm T M₂.1 ^ p) ^ (1 / p)) ^ p :=
          ENNReal.rpow_le_rpow hle hp0.le
      _ = PaperLib.NormedSpace.quasiSubmoduleENorm S M₁.1 ^ p +
            PaperLib.NormedSpace.quasiSubmoduleENorm T M₂.1 ^ p := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  rw [PaperLib.NormedSpace.quasiGelfandNumber_def S, PaperLib.NormedSpace.quasiGelfandNumber_def T]
  refine iInf_rpow_add_le hp0 _ _ _ fun M₁ ↦ ?_
  rw [add_comm (PaperLib.NormedSpace.quasiSubmoduleENorm S M₁.1 ^ p)]
  refine iInf_rpow_add_le hp0 _ _ _ fun M₂ ↦ ?_
  rw [add_comm (PaperLib.NormedSpace.quasiSubmoduleENorm T M₂.1 ^ p)]; exact hpair M₁ M₂

/-- `(S4a)`: Operators of rank at most `m` have vanishing `m`-th Gelfand number. -/
theorem quasiGelfandNumber_eq_zero_of_rank_range_le {E F : Type*}
    [AddCommGroup E] [Module ℂ E] [Norm E] [AddCommGroup F] [Module ℂ F] [Norm F]
    (T : E →ₗ[ℂ] F) {m : ℕ} (h0 : ‖(0 : F)‖ = 0)
    (hT : Module.rank ℂ (LinearMap.range T) ≤ m) :
    PaperLib.NormedSpace.quasiGelfandNumber T m = 0 := by
  have hker : Module.rank ℂ (E ⧸ LinearMap.ker T) ≤ m := by
    have hle := T.quotKerEquivRange.lift_rank_eq.le.trans (Cardinal.lift_le.mpr hT)
    simpa only [Cardinal.lift_natCast, Cardinal.lift_le_nat_iff] using hle
  refine le_antisymm ((PaperLib.NormedSpace.quasiGelfandNumber_le T hker).trans ?_) bot_le
  refine (PaperLib.NormedSpace.quasiSubmoduleENorm_le_of_forall (r := 0) fun x hx _ ↦ ?_).trans_eq
    ENNReal.ofReal_zero
  have hx0 : T x = 0 := hx; simp [hx0, h0]

/-- `(S4b)`: Identity normalization on `ℓ_2^{m+1}`. -/
theorem quasiGelfandNumber_id_lpFin_two (m : ℕ) :
    PaperLib.NormedSpace.quasiGelfandNumber
      (LinearMap.id : lp (fun _ : Fin (m + 1) ↦ ℂ) 2 →ₗ[ℂ]
        lp (fun _ : Fin (m + 1) ↦ ℂ) 2) m = 1 := by
  rw [show (LinearMap.id : lp (fun _ : Fin (m + 1) ↦ ℂ) 2 →ₗ[ℂ]
      lp (fun _ : Fin (m + 1) ↦ ℂ) 2) = PaperLib.NormedSpace.lpFiniteId ℂ (m + 1) 2 2 by
    ext x i; simp [PaperLib.NormedSpace.lpFiniteId_apply]]
  exact PaperLib.NormedSpace.quasiGelfandNumber_id_lpFin_two_two ℂ (Nat.lt_succ_self m)

/-- Proposition (`prop:all_s_num`): Gelfand numbers form an `s`-function for every
`p ∈ (0, 1]`. -/
theorem quasiGelfandNumber_isSFunction {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    IsSFunction p (fun T m ↦ PaperLib.NormedSpace.quasiGelfandNumber T m) := by
  rw [isSFunction_def]
  refine ⟨⟨hp0, hp1⟩, ?_, ?_, ?_, ?_, quasiGelfandNumber_id_lpFin_two⟩
  · exact fun {E F} _ _ _ _ _ _ {K_E K_F} _ _ T ↦
      ⟨quasiGelfandNumber_zero_eq T, PaperLib.NormedSpace.antitone_quasiGelfandNumber T⟩
  · exact fun {E F G} _ _ _ _ _ _ _ _ _ {K_E K_F K_G} _ hF hG R S m₁ m₂ hR hS ↦
      quasiGelfandNumber_comp_add_le hF hG R S m₁ m₂
        ((PaperLib.NormedSpace.antitone_quasiGelfandNumber R (Nat.zero_le m₁)).trans_lt
          ((quasiGelfandNumber_zero_eq R).symm ▸ hR))
        ((PaperLib.NormedSpace.antitone_quasiGelfandNumber S (Nat.zero_le m₂)).trans_lt
          ((quasiGelfandNumber_zero_eq S).symm ▸ hS))
  · exact fun {E F} _ _ _ _ _ _ {K_E K_F} _ hF S T m₁ m₂ hpF ↦
      quasiGelfandNumber_add_rpow_le hp0 hF.norm_nonneg hpF S T m₁ m₂
  · exact fun {E F} _ _ _ _ _ _ {K_E K_F} _ hF T m hrank ↦
      quasiGelfandNumber_eq_zero_of_rank_range_le T hF.norm_zero hrank

/-- `p`-norm triangle exponent `min 1 q.toReal` for `ℓ_q` (`0 < q ≤ ∞`). -/
def lpSubaddExp (q : ℝ≥0∞) : ℝ := if 1 ≤ q then 1 else q.toReal

theorem lpSubaddExp_pos {q : ℝ≥0∞} (hq : 0 < q) : 0 < lpSubaddExp q := by
  by_cases hq1 : 1 ≤ q
  · simp [lpSubaddExp, hq1]
  · simp only [lpSubaddExp, hq1, ↓reduceIte]
    exact ENNReal.toReal_pos hq.ne' ((lt_of_not_ge hq1).trans ENNReal.one_lt_top).ne

theorem lpSubaddExp_le_one {q : ℝ≥0∞} : lpSubaddExp q ≤ 1 := by
  by_cases hq1 : 1 ≤ q
  · simp [lpSubaddExp, hq1]
  · simp only [lpSubaddExp, hq1, ↓reduceIte]
    have hlt : q < 1 := lt_of_not_ge hq1
    exact ((ENNReal.toReal_lt_toReal (hlt.trans ENNReal.one_lt_top).ne
      ENNReal.one_ne_top).mpr hlt |>.trans_eq ENNReal.toReal_one).le

private theorem rpow_add_le_unit {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : (a + b) ^ t ≤ a ^ t + b ^ t := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos; · simp
  rcases eq_or_lt_of_le ha with rfl | ha_pos; · simp [Real.zero_rpow ht_pos.ne']
  rcases eq_or_lt_of_le hb with rfl | hb_pos; · simp [Real.zero_rpow ht_pos.ne']
  have hab : 0 < a + b := add_pos ha_pos hb_pos
  have hsum : 1 ≤ (a / (a + b)) ^ t + (b / (a + b)) ^ t := calc
    (1 : ℝ) = a / (a + b) + b / (a + b) := by rw [← add_div, div_self hab.ne']
    _ ≤ (a / (a + b)) ^ t + (b / (a + b)) ^ t := add_le_add
      (Real.self_le_rpow_of_le_one (div_nonneg ha hab.le)
        ((div_le_one hab).mpr (by linarith)) ht1)
      (Real.self_le_rpow_of_le_one (div_nonneg hb hab.le)
        ((div_le_one hab).mpr (by linarith)) ht1)
  rw [Real.div_rpow ha hab.le, Real.div_rpow hb hab.le, ← add_div,
    le_div_iff₀ (Real.rpow_pos_of_pos hab t), one_mul] at hsum; exact hsum

/-- Exact `p`-triangle inequality `‖x + y‖^p ≤ ‖x‖^p + ‖y‖^p` on `lp (fun _ : α ↦ ℂ) q`
with `p = lpSubaddExp q` (`0 < q ≤ ∞`). -/
theorem lp_norm_add_rpow_le (α : Type*) {q : ℝ≥0∞} (hq : 0 < q)
    (x y : lp (fun _ : α ↦ ℂ) q) :
    ‖x + y‖ ^ lpSubaddExp q ≤ ‖x‖ ^ lpSubaddExp q + ‖y‖ ^ lpSubaddExp q := by
  by_cases hq1 : 1 ≤ q
  · have : Fact (1 ≤ q) := ⟨hq1⟩
    simp only [lpSubaddExp, hq1, ↓reduceIte, Real.rpow_one]; exact norm_add_le x y
  · have hlt : q < 1 := lt_of_not_ge hq1
    have hpt : 0 < q.toReal := ENNReal.toReal_pos hq.ne' (hlt.trans ENNReal.one_lt_top).ne
    have hpt1 : q.toReal ≤ 1 := ((ENNReal.toReal_lt_toReal (hlt.trans ENNReal.one_lt_top).ne
      ENNReal.one_ne_top).mpr hlt |>.trans_eq ENNReal.toReal_one).le
    simp only [lpSubaddExp, hq1, ↓reduceIte]
    have hx := (lp.memℓp x).summable hpt; have hy := (lp.memℓp y).summable hpt
    have hxy := (lp.memℓp (x + y)).summable hpt
    have hpt_le (i : α) : ‖(x + y) i‖ ^ q.toReal ≤ ‖x i‖ ^ q.toReal + ‖y i‖ ^ q.toReal :=
      (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le (x i) (y i)) hpt.le).trans
        (rpow_add_le_unit (norm_nonneg _) (norm_nonneg _) hpt.le hpt1)
    rw [lp.norm_rpow_eq_tsum hpt (x + y), lp.norm_rpow_eq_tsum hpt x,
      lp.norm_rpow_eq_tsum hpt y, ← hx.tsum_add hy]
    exact hxy.tsum_le_tsum hpt_le (hx.add hy)

/-- Exact `p`-triangle inequality `‖f + g‖^p ≤ ‖f‖^p + ‖g‖^p` on `WeightedWienerSpace d r θ`
with `p = lpSubaddExp θ` (`0 < θ ≤ ∞`). -/
theorem weightedWienerSpace_norm_add_rpow_le {d : ℕ} {r : ℝ} {θ : ℝ≥0∞} (hθ : 0 < θ)
    (f g : WeightedWienerSpace d r θ) :
    ‖f + g‖ ^ lpSubaddExp θ ≤ ‖f‖ ^ lpSubaddExp θ + ‖g‖ ^ lpSubaddExp θ := by
  rw [← WeightedWienerSpace.norm_coeffMap hθ (f + g), ← WeightedWienerSpace.norm_coeffMap hθ f,
    ← WeightedWienerSpace.norm_coeffMap hθ g, map_add]
  exact lp_norm_add_rpow_le _ hθ _ _

/-- Finite-sum subadditivity of `quasiGelfandNumber ^ p` for layer decompositions. -/
theorem quasiGelfandNumber_sum_le {ι E F : Type*}
    [AddCommGroup E] [Module ℂ E] [Norm E] [AddCommGroup F] [Module ℂ F] [Norm F]
    {p : ℝ} (hp0 : 0 < p) (hF0 : ‖(0 : F)‖ = 0) (hFnn : ∀ x : F, 0 ≤ ‖x‖)
    (hFp : ∀ x y : F, ‖x + y‖ ^ p ≤ ‖x‖ ^ p + ‖y‖ ^ p)
    (S : Finset ι) (T : ι → (E →ₗ[ℂ] F)) (m : ι → ℕ) :
    PaperLib.NormedSpace.quasiGelfandNumber (∑ i ∈ S, T i) (∑ i ∈ S, m i) ^ p ≤
      ∑ i ∈ S, PaperLib.NormedSpace.quasiGelfandNumber (T i) (m i) ^ p := by
  classical
  induction S using Finset.induction with
  | empty => simp [PaperLib.NormedSpace.quasiGelfandNumber_zero_map hF0 0,
    ENNReal.zero_rpow_of_pos hp0]
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    exact (quasiGelfandNumber_add_rpow_le hp0 hFnn hFp (T a) (∑ i ∈ S, T i) (m a)
      (∑ i ∈ S, m i)).trans (add_le_add le_rfl ih)

/-- Finite-sum plus tail operator-norm subadditivity of `quasiGelfandNumber ^ p`. -/
theorem quasiGelfandNumber_sum_add_tail_le {ι E F : Type*}
    [AddCommGroup E] [Module ℂ E] [Norm E] [AddCommGroup F] [Module ℂ F] [Norm F]
    {p : ℝ} (hp0 : 0 < p) (hF0 : ‖(0 : F)‖ = 0) (hFnn : ∀ x : F, 0 ≤ ‖x‖)
    (hFp : ∀ x y : F, ‖x + y‖ ^ p ≤ ‖x‖ ^ p + ‖y‖ ^ p)
    (S : Finset ι) (T : ι → (E →ₗ[ℂ] F)) (R : E →ₗ[ℂ] F) (m : ι → ℕ) :
    PaperLib.NormedSpace.quasiGelfandNumber ((∑ i ∈ S, T i) + R) (∑ i ∈ S, m i) ^ p ≤
      (∑ i ∈ S, PaperLib.NormedSpace.quasiGelfandNumber (T i) (m i) ^ p) +
        PaperLib.NormedSpace.quasiOpENorm R ^ p := by
  have h1 := quasiGelfandNumber_add_rpow_le hp0 hFnn hFp (∑ i ∈ S, T i) R (∑ i ∈ S, m i) 0
  rw [add_zero, quasiGelfandNumber_zero_eq] at h1
  exact h1.trans (add_le_add (quasiGelfandNumber_sum_le hp0 hF0 hFnn hFp S T m) le_rfl)

/-! ### 3. Reduction to Diagonal Operators and Hyperbolic Layer Block Bounds -/

/-- Canonical linear embedding of finitely supported sequences `(α →₀ ℂ)` into `ℓ_θ(α)`. -/
@[expose] def lpOfFinsupp (α : Type*) (θ : ℝ≥0∞) : (α →₀ ℂ) →ₗ[ℂ] lp (fun _ : α ↦ ℂ) θ where
  toFun c := ⟨(c : α → ℂ), (memℓp_zero_iff.mpr (c.support.finite_toSet.subset fun k hk ↦ by
    simpa [Function.mem_support] using hk)).of_exponent_ge (bot_le : 0 ≤ θ)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma lpOfFinsupp_apply (α : Type*) (θ : ℝ≥0∞) (c : α →₀ ℂ) (k : α) :
    lpOfFinsupp α θ c k = c k := rfl

private def finSuppScale (d : ℕ) (t : ℝ) : ((Fin d → ℤ) →₀ ℂ) →ₗ[ℂ] ((Fin d → ℤ) →₀ ℂ) where
  toFun c := ⟨c.support, fun k ↦ ((omegaWeight k ^ t : ℝ) : ℂ) * c k, fun k ↦ by
    simp [(Real.rpow_pos_of_pos (omegaWeight_pos k) t).ne']⟩
  map_add' c₁ c₂ := by ext k; simp [mul_add]
  map_smul' a c := by ext k; simp; ring

private def finSuppToWiener (d : ℕ) (r : ℝ) {θ : ℝ≥0∞} (hθ : 0 < θ) :
    ((Fin d → ℤ) →₀ ℂ) →ₗ[ℂ] WeightedWienerSpace d r θ :=
  (trigToWiener d r hθ).comp (finSuppScale d (-r))

private lemma coeffMap_finSuppToWiener (d : ℕ) (r : ℝ) {θ : ℝ≥0∞} (hθ : 0 < θ)
    (c : (Fin d → ℤ) →₀ ℂ) :
    WeightedWienerSpace.coeffMap d r hθ (finSuppToWiener d r hθ c) =
      lpOfFinsupp (Fin d → ℤ) θ c := by
  ext k
  rw [WeightedWienerSpace.coeffMap_apply, finSuppToWiener, LinearMap.comp_apply,
    trigToWiener_toLpOne, WeightedWienerSpace.mFourierCoeff_ae_eq
      (ContinuousMap.coeFn_toLp (p := 1) (μ := volume) (𝕜 := ℂ) _),
    mFourierCoeff_trigToCont, finSuppScale, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.coe_mk,
    lpOfFinsupp_apply]
  have h1 : ((omegaWeight k ^ r : ℝ) : ℂ) * (((omegaWeight k ^ (-r) : ℝ) : ℂ) * c k) =
      ((omegaWeight k ^ r * omegaWeight k ^ (-r) : ℝ) : ℂ) * c k := by push_cast; ring
  rw [h1, ← Real.rpow_add (omegaWeight_pos k), add_neg_cancel, Real.rpow_zero]
  simp

private lemma norm_finSuppToWiener (d : ℕ) (r : ℝ) {θ : ℝ≥0∞} (hθ : 0 < θ)
    (c : (Fin d → ℤ) →₀ ℂ) :
    ‖finSuppToWiener d r hθ c‖ = ‖lpOfFinsupp (Fin d → ℤ) θ c‖ := by
  rw [← WeightedWienerSpace.norm_coeffMap hθ, coeffMap_finSuppToWiener]

/-- Truncate a sequence `x : α → ℂ` to a finite support `F : Finset α`. -/
@[expose] noncomputable def truncFinsupp {α : Type*} [DecidableEq α]
    (F : Finset α) (x : α → ℂ) : α →₀ ℂ :=
  Finsupp.onFinset F (fun k ↦ if k ∈ F then x k else 0) fun k hk ↦ by
    by_contra h; simp [h] at hk

lemma truncFinsupp_apply {α : Type*} [DecidableEq α]
    (F : Finset α) (x : α → ℂ) (k : α) :
    truncFinsupp F x k = if k ∈ F then x k else 0 := rfl

private lemma lp_norm_trunc_le {α : Type*} [DecidableEq α] {θ : ℝ≥0∞} (hθ : 0 < θ)
    (F : Finset α) (x : lp (fun _ : α ↦ ℂ) θ) :
    ‖lpOfFinsupp α θ (truncFinsupp F ⇑x)‖ ≤ ‖x‖ := by
  have hqn := lp_isQuasiNorm α hθ
  by_cases hα : Nonempty α
  · have hpt (k : α) : ‖lpOfFinsupp α θ (truncFinsupp F ⇑x) k‖ ≤ ‖x k‖ := by
      rw [lpOfFinsupp_apply, truncFinsupp_apply]; split_ifs <;> simp
    by_cases htop : θ = ⊤
    · subst htop; rw [lp.norm_eq_ciSup, lp.norm_eq_ciSup]
      exact ciSup_le fun k ↦
        (hpt k).trans ((lp.norm_apply_le_norm (by simp) x k).trans_eq (lp.norm_eq_ciSup x))
    · have hpt_pos : 0 < θ.toReal := ENNReal.toReal_pos hθ.ne' htop
      refine (Real.rpow_le_rpow_iff (hqn.norm_nonneg _) (hqn.norm_nonneg _) hpt_pos).mp ?_
      rw [lp.norm_rpow_eq_tsum hpt_pos, lp.norm_rpow_eq_tsum hpt_pos]
      exact ((lp.memℓp _).summable hpt_pos).tsum_le_tsum
        (fun k ↦ Real.rpow_le_rpow (norm_nonneg _) (hpt k) hpt_pos.le)
        ((lp.memℓp x).summable hpt_pos)
  · rw [show lpOfFinsupp α θ (truncFinsupp F ⇑x) = 0 from by
      ext k; exact (not_nonempty_iff.mp hα).elim k, hqn.norm_zero]; exact hqn.norm_nonneg _

private lemma tendsto_lp_sub_trunc {α : Type*} [DecidableEq α] {θ : ℝ≥0∞}
    (hθ : 0 < θ) (htop : θ ≠ ⊤) (x : lp (fun _ : α ↦ ℂ) θ) :
    Tendsto (fun F : Finset α ↦ ‖x - lpOfFinsupp α θ (truncFinsupp F ⇑x)‖) atTop (nhds 0) := by
  have hqn := lp_isQuasiNorm α hθ; have hpt : 0 < θ.toReal := ENNReal.toReal_pos hθ.ne' htop
  have hx := (lp.memℓp x).summable hpt
  have hdiff : Tendsto (fun F : Finset α ↦
      (∑' k : α, ‖x k‖ ^ θ.toReal) - ∑ k ∈ F, ‖x k‖ ^ θ.toReal) atTop (nhds 0) := by
    simpa [sub_self] using (tendsto_const_nhds (x := ∑' k : α, ‖x k‖ ^ θ.toReal)).sub hx.hasSum
  have hrpow (F : Finset α) : ‖x - lpOfFinsupp α θ (truncFinsupp F ⇑x)‖ ^ θ.toReal =
      (∑' k : α, ‖x k‖ ^ θ.toReal) - ∑ k ∈ F, ‖x k‖ ^ θ.toReal := by
    rw [lp.norm_rpow_eq_tsum hpt]; have hsplit := hx.sum_add_tsum_subtype_compl (s := F)
    have hsub : (fun k : α ↦ ‖(x - lpOfFinsupp α θ (truncFinsupp F ⇑x)) k‖ ^ θ.toReal) =
        fun k : α ↦ if k ∈ F then (0 : ℝ) else ‖x k‖ ^ θ.toReal := by
      ext k; simp only [lp.coeFn_sub, Pi.sub_apply, lpOfFinsupp_apply, truncFinsupp_apply]
      split_ifs <;> simp [Real.zero_rpow hpt.ne']
    have htsum_eq : (∑' k : α, ‖(x - lpOfFinsupp α θ (truncFinsupp F ⇑x)) k‖ ^ θ.toReal) =
        ∑' k : {k : α // k ∉ F}, ‖x k.1‖ ^ θ.toReal := by
      rw [hsub, ← tsum_subtype_eq_of_support_subset (s := {k : α | k ∉ F}) (fun k hk ↦ by
        simp only [Function.mem_support, Set.mem_ofPred_eq] at hk ⊢; intro hkF; simp [hkF] at hk)]
      exact tsum_congr fun k ↦ by have hkF : (k : α) ∉ F := k.2; simp [hkF]
    rw [htsum_eq]; linarith
  have hnorm_eq : (fun F : Finset α ↦ ‖x - lpOfFinsupp α θ (truncFinsupp F ⇑x)‖) =
      fun F ↦ ((∑' k : α, ‖x k‖ ^ θ.toReal) - ∑ k ∈ F, ‖x k‖ ^ θ.toReal) ^ (1 / θ.toReal) :=
    funext fun F ↦ by
      rw [← hrpow F, ← Real.rpow_mul (hqn.norm_nonneg _), mul_one_div_cancel hpt.ne',
        Real.rpow_one]
  rw [hnorm_eq]
  have ht2 := hdiff.rpow_const (Or.inr (inv_pos.mpr hpt).le)
  rw [Real.zero_rpow (inv_pos.mpr hpt).ne'] at ht2; simpa [one_div] using ht2

private def seqClosure {d : ℕ} {r : ℝ} {θ : ℝ≥0∞} (hθ : 0 < θ)
    (M : Submodule ℂ (WeightedWienerSpace d r θ)) : Submodule ℂ (WeightedWienerSpace d r θ) where
  carrier := {f | ∀ ε : ℝ, 0 < ε → ∃ g ∈ M, ‖f - g‖ < ε}
  zero_mem' _ hε :=
    ⟨0, M.zero_mem, by simpa [(WeightedWienerSpace.isQuasiNorm hθ).norm_zero] using hε⟩
  add_mem' {f₁ f₂} hf₁ hf₂ ε hε := by
    have hqn := WeightedWienerSpace.isQuasiNorm (d := d) (r := r) hθ
    set K := quasiNormModulus θ; have hK : 0 < K := by linarith [hqn.1]
    obtain ⟨g₁, hg₁, h1⟩ := hf₁ _ (div_pos hε (by positivity : 0 < 2 * K))
    obtain ⟨g₂, hg₂, h2⟩ := hf₂ _ (div_pos hε (by positivity : 0 < 2 * K))
    refine ⟨g₁ + g₂, M.add_mem hg₁ hg₂, ?_⟩
    calc ‖(f₁ + f₂) - (g₁ + g₂)‖ = ‖(f₁ - g₁) + (f₂ - g₂)‖ := by rw [add_sub_add_comm]
      _ ≤ K * (‖f₁ - g₁‖ + ‖f₂ - g₂‖) := hqn.add_le _ _
      _ < K * (ε / (2 * K) + ε / (2 * K)) := by gcongr
      _ = ε := by field_simp [hK.ne']; ring
  smul_mem' c {f} hf ε hε := by
    have hqn := WeightedWienerSpace.isQuasiNorm (d := d) (r := r) hθ
    by_cases hc : c = 0
    · subst hc; exact ⟨0, M.zero_mem, by simpa [hqn.norm_zero] using hε⟩
    · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      obtain ⟨g, hg, hfg⟩ := hf (ε / ‖c‖) (div_pos hε hc_pos)
      exact ⟨c • g, M.smul_mem c hg, by
        rw [← smul_sub, hqn.norm_smul]
        exact (mul_lt_mul_of_pos_left hfg hc_pos).trans_eq (mul_div_cancel₀ _ hc_pos.ne')⟩

private lemma le_seqClosure {d : ℕ} {r : ℝ} {θ : ℝ≥0∞} (hθ : 0 < θ)
    (M : Submodule ℂ (WeightedWienerSpace d r θ)) : M ≤ seqClosure hθ M := fun f hf _ hε ↦
  ⟨f, hf, by simpa [sub_self, (WeightedWienerSpace.isQuasiNorm hθ).norm_zero] using hε⟩

private lemma seqClosure_closed {d : ℕ} {r : ℝ} {θ : ℝ≥0∞} (hθ : 0 < θ)
    (M : Submodule ℂ (WeightedWienerSpace d r θ)) {f : WeightedWienerSpace d r θ}
    (hf : ∀ ε : ℝ, 0 < ε → ∃ g ∈ seqClosure hθ M, ‖f - g‖ < ε) : f ∈ seqClosure hθ M := by
  intro ε hε; have hqn := WeightedWienerSpace.isQuasiNorm (d := d) (r := r) hθ
  set K := quasiNormModulus θ; have hK : 0 < K := by linarith [hqn.1]
  obtain ⟨g, hg, hfg⟩ := hf (ε / (2 * K)) (div_pos hε (by positivity))
  obtain ⟨h, hhM, hgh⟩ := hg (ε / (2 * K)) (div_pos hε (by positivity))
  refine ⟨h, hhM, ?_⟩
  calc ‖f - h‖ = ‖(f - g) + (g - h)‖ := by rw [sub_add_sub_cancel]
    _ ≤ K * (‖f - g‖ + ‖g - h‖) := hqn.add_le _ _
    _ < K * (ε / (2 * K) + ε / (2 * K)) := by gcongr
    _ = ε := by field_simp [hK.ne']; ring

private lemma quasiSubmoduleENorm_seqClosure {d : ℕ} {r s : ℝ} {θ η : ℝ≥0∞}
    (hθ : 0 < θ) (hη : 0 < η) (hEmb : HasWeightedEmbedding θ η (r - s))
    (M : Submodule ℂ (WeightedWienerSpace d r θ)) :
    PaperLib.NormedSpace.quasiSubmoduleENorm (embedSpace d hθ hη hEmb) (seqClosure hθ M) =
      PaperLib.NormedSpace.quasiSubmoduleENorm (embedSpace d hθ hη hEmb) M := by
  refine le_antisymm ?_ (by
    rw [PaperLib.NormedSpace.quasiSubmoduleENorm_def, PaperLib.NormedSpace.quasiSubmoduleENorm_def]
    exact iSup_le fun x ↦ le_iSup (fun y : {y : WeightedWienerSpace d r θ //
        y ∈ seqClosure hθ M ∧ ‖y‖ ≤ 1} ↦ ENNReal.ofReal ‖embedSpace d hθ hη hEmb y.1‖)
      ⟨x.1, le_seqClosure hθ M x.2.1, x.2.2⟩)
  rw [PaperLib.NormedSpace.quasiSubmoduleENorm_def]; refine iSup_le fun x ↦ ?_
  by_cases htop : PaperLib.NormedSpace.quasiSubmoduleENorm (embedSpace d hθ hη hEmb) M =
    ⊤; · simp [htop]
  set C_M := (PaperLib.NormedSpace.quasiSubmoduleENorm (embedSpace d hθ hη hEmb) M).toReal
  have hCM_nn : 0 ≤ C_M := ENNReal.toReal_nonneg
  have hCM_eq : ENNReal.ofReal C_M =
      PaperLib.NormedSpace.quasiSubmoduleENorm (embedSpace d hθ hη hEmb) M :=
        ENNReal.ofReal_toReal htop
  rw [← hCM_eq]; refine ENNReal.ofReal_le_ofReal ?_
  obtain ⟨C_emb, hC_emb, hbound_emb⟩ := exists_embedSpace_bound d (r := r) (s := s) hθ hη hEmb
  set p := lpSubaddExp θ; set p' := lpSubaddExp η
  have hp_pos := lpSubaddExp_pos hθ; have hp'_pos := lpSubaddExp_pos hη
  have hqn_θ := WeightedWienerSpace.isQuasiNorm (d := d) (r := r) hθ
  have hqn_η := WeightedWienerSpace.isQuasiNorm (d := d) (r := s) hη
  have hle_pow (δ : ℝ) (hδ : 0 < δ) : ‖embedSpace d hθ hη hEmb x.1‖ ^ p' ≤
      (((1 + δ ^ p) ^ (1 / p)) * C_M) ^ p' + (C_emb * δ) ^ p' := by
    obtain ⟨g, hgM, hxg⟩ := x.2.1 δ hδ
    have hg_pow : ‖g‖ ^ p ≤ 1 + δ ^ p := by
      rw [show ‖g‖ ^ p = ‖x.1 + -(x.1 - g)‖ ^ p by congr 2; abel]
      refine (weightedWienerSpace_norm_add_rpow_le hθ _ _).trans ?_; rw [hqn_θ.norm_neg]
      exact add_le_add (by simpa using Real.rpow_le_rpow (hqn_θ.norm_nonneg _) x.2.2 hp_pos.le)
        (Real.rpow_le_rpow (hqn_θ.norm_nonneg _) hxg.le hp_pos.le)
    set α := (1 + δ ^ p) ^ (1 / p); have hα_pos : 0 < α := Real.rpow_pos_of_pos (by positivity) _
    have hg_le : ‖g‖ ≤ α := by
      rw [← Real.rpow_le_rpow_iff (hqn_θ.norm_nonneg _) hα_pos.le hp_pos,
        ← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
      exact hg_pow
    have hscaled : ‖embedSpace d hθ hη hEmb (((α⁻¹ : ℝ) : ℂ) • g)‖ ≤ C_M := by
      refine (ENNReal.ofReal_le_ofReal_iff hCM_nn).mp ?_
      rw [hCM_eq, PaperLib.NormedSpace.quasiSubmoduleENorm_def]
      exact le_iSup (fun y : {y : WeightedWienerSpace d r θ // y ∈ M ∧ ‖y‖ ≤ 1} ↦
        ENNReal.ofReal ‖embedSpace d hθ hη hEmb y.1‖) ⟨_, M.smul_mem _ hgM, by
          rw [hqn_θ.norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hα_pos.le),
            inv_mul_le_iff₀ hα_pos, mul_one]; exact hg_le⟩
    have hg_emb : ‖embedSpace d hθ hη hEmb g‖ ≤ α * C_M := by
      rwa [map_smul, hqn_η.norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hα_pos.le), inv_mul_le_iff₀ hα_pos] at hscaled
    rw [show embedSpace d hθ hη hEmb x.1 = embedSpace d hθ hη hEmb g +
      embedSpace d hθ hη hEmb (x.1 - g) by rw [← map_add]; congr 1; abel]
    exact (weightedWienerSpace_norm_add_rpow_le hη _ _).trans (add_le_add
      (Real.rpow_le_rpow (hqn_η.norm_nonneg _) hg_emb hp'_pos.le)
      (Real.rpow_le_rpow (hqn_η.norm_nonneg _)
        ((hbound_emb (x.1 - g)).trans (mul_le_mul_of_nonneg_left hxg.le hC_emb.le)) hp'_pos.le))
  have ht0 : Tendsto (fun δ : ℝ ↦ δ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have ht1 : Tendsto (fun δ : ℝ ↦ δ ^ p) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa [Real.zero_rpow hp_pos.ne'] using ht0.rpow_const (Or.inr hp_pos.le)
  have ht2 : Tendsto (fun δ : ℝ ↦ ((1 + δ ^ p) ^ (1 / p)) * C_M)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds C_M) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add ht1).rpow_const
      (Or.inl (by norm_num))).mul_const C_M
  have ht3 : Tendsto (fun δ : ℝ ↦ (C_emb * δ) ^ p') (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa [mul_zero, Real.zero_rpow hp'_pos.ne'] using
      ((tendsto_const_nhds (x := C_emb)).mul ht0).rpow_const (Or.inr hp'_pos.le)
  have htend : Tendsto (fun δ : ℝ ↦ (((1 + δ ^ p) ^ (1 / p)) * C_M) ^ p' + (C_emb * δ) ^ p')
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (C_M ^ p')) := by
    simpa using (ht2.rpow_const (Or.inr hp'_pos.le)).add ht3
  exact (Real.rpow_le_rpow_iff (hqn_η.norm_nonneg _) hCM_nn hp'_pos).mp
    (ge_of_tendsto htend (eventually_nhdsWithin_of_forall hle_pow))

private lemma tendsto_finset_sum_zero {ι : Type*} (S : Finset ι) {α : Type*}
    {f : ι → α → ℝ} {l : Filter α} (hf : ∀ i ∈ S, Tendsto (f i) l (nhds 0)) :
    Tendsto (fun a ↦ ∑ i ∈ S, f i a) l (nhds 0) := by
  classical
  induction S using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | @insert a S ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a S)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma finsupp_finset_sum_apply {ι α : Type*} (S : Finset ι) (f : ι → α →₀ ℂ) (k : α) :
    (∑ i ∈ S, f i) k = ∑ i ∈ S, f i k := map_sum (Finsupp.applyAddHom k) f S

private lemma lp_finset_sum_rpow_le {α ι : Type*} {θ : ℝ≥0∞} (hθ : 0 < θ) (T : Finset ι)
    (u : ι → lp (fun _ : α ↦ ℂ) θ) :
    ‖∑ i ∈ T, u i‖ ^ lpSubaddExp θ ≤ ∑ i ∈ T, ‖u i‖ ^ lpSubaddExp θ := by
  classical
  have hp := lpSubaddExp_pos hθ
  induction T using Finset.induction with
  | empty => simp [(lp_isQuasiNorm α hθ).norm_zero, Real.zero_rpow hp.ne']
  | @insert a T ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (lp_norm_add_rpow_le α hθ _ _).trans (add_le_add le_rfl ih)

private lemma bounded_coords_of_seqClosed {d : ℕ} {r : ℝ} {θ : ℝ≥0∞} (hθ : 0 < θ)
    {M : Submodule ℂ (WeightedWienerSpace d r θ)}
    (hM_cl : ∀ f, (∀ ε : ℝ, 0 < ε → ∃ g ∈ M, ‖f - g‖ < ε) → f ∈ M)
    {k : ℕ} (φ : WeightedWienerSpace d r θ →ₗ[ℂ] (Fin k → ℂ))
    (hsurj : Function.Surjective φ) (hker : LinearMap.ker φ = M) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : WeightedWienerSpace d r θ, ∀ j : Fin k, ‖φ f j‖ ≤ C * ‖f‖ := by
  have hqn := WeightedWienerSpace.isQuasiNorm (d := d) (r := r) hθ
  by_contra hno; push Not at hno
  have hex (n : ℕ) :
      ∃ f : WeightedWienerSpace d r θ, (n + 1 : ℝ) * ‖f‖ < ∑ j : Fin k, ‖φ f j‖ := by
    by_contra hle; push Not at hle; obtain ⟨f, j, hj⟩ := hno (n + 1) (by positivity)
    exact not_le.mpr hj ((Finset.single_le_sum (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_univ j)).trans (hle f))
  choose f hf using hex
  have hsum_pos (n : ℕ) : 0 < ∑ j : Fin k, ‖φ (f n) j‖ :=
    lt_of_le_of_lt (mul_nonneg (by positivity) (hqn.norm_nonneg _)) (hf n)
  let g (n : ℕ) := (((∑ j : Fin k, ‖φ (f n) j‖)⁻¹ : ℝ) : ℂ) • f n
  have hg_sum (n : ℕ) : ∑ j : Fin k, ‖φ (g n) j‖ = 1 := by
    simp only [g, map_smul, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (hsum_pos n).le), ← Finset.mul_sum]
    exact inv_mul_cancel₀ (hsum_pos n).ne'
  have hg_norm (n : ℕ) : ‖g n‖ < 1 / (n + 1 : ℝ) := by
    rw [show ‖g n‖ = (∑ j : Fin k, ‖φ (f n) j‖)⁻¹ * ‖f n‖ from by
      rw [hqn.norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (hsum_pos n).le)],
      one_div, inv_mul_lt_iff₀ (hsum_pos n)]
    have hfn := hf n; rw [mul_comm (n + 1 : ℝ) ‖f n‖, ← lt_div_iff₀ (by positivity)] at hfn
    simpa [div_eq_mul_inv] using hfn
  let S : Set (Fin k → ℂ) := {v | ∑ j : Fin k, ‖v j‖ = 1}
  have hS_compact : IsCompact S := (isCompact_closedBall (0 : Fin k → ℂ) 1).of_isClosed_subset
    (isClosed_eq (by fun_prop) continuous_const) fun v hv ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
      exact fun j ↦
        (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)).trans_eq hv
  obtain ⟨v, hvS, σ, hσ_mono, hv_tend⟩ := hS_compact.isSeqCompact fun n ↦ hg_sum n
  choose rep hrep_eq using fun j : Fin k ↦ hsurj (Pi.single j 1)
  let g_lim := ∑ j : Fin k, v j • rep j
  let r_seq (n : ℕ) := ∑ j : Fin k, (φ (g (σ n)) j - v j) • rep j
  have hh_mem (n : ℕ) : g_lim - (g (σ n) - r_seq n) ∈ M := by
    rw [← hker, LinearMap.mem_ker]
    have h1 : φ g_lim = v := by ext i; simp [g_lim, hrep_eq, Pi.single_apply]
    have h2 : φ (r_seq n) = φ (g (σ n)) - v := by ext i; simp [r_seq, hrep_eq, Pi.single_apply]
    simp [h1, h2]
  set p := lpSubaddExp θ; have hp_pos : 0 < p := lpSubaddExp_pos hθ
  have hr_tend : Tendsto (fun n ↦ ‖r_seq n‖) atTop (nhds 0) := by
    have hr_pow (n : ℕ) :
        ‖r_seq n‖ ^ p ≤ ∑ j : Fin k, ‖φ (g (σ n)) j - v j‖ ^ p * ‖rep j‖ ^ p := by
      rw [← WeightedWienerSpace.norm_coeffMap hθ, map_sum]
      refine (lp_finset_sum_rpow_le hθ Finset.univ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
      rw [map_smul, (lp_isQuasiNorm _ hθ).norm_smul, WeightedWienerSpace.norm_coeffMap hθ,
        Real.mul_rpow (norm_nonneg _) (hqn.norm_nonneg _)]
    have ht_rhs : Tendsto (fun n ↦ ∑ j : Fin k, ‖φ (g (σ n)) j - v j‖ ^ p * ‖rep j‖ ^ p)
        atTop (nhds 0) := tendsto_finset_sum_zero Finset.univ fun j _ ↦ by
      have hj : Tendsto (fun n ↦ ‖φ (g (σ n)) j - v j‖) atTop (nhds 0) := by
        simpa [sub_self] using (((continuous_apply j).tendsto v |>.comp hv_tend).sub
          (tendsto_const_nhds (x := v j))).norm
      simpa [Real.zero_rpow hp_pos.ne'] using (hj.rpow_const (Or.inr hp_pos.le)).mul_const _
    have h1 := (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_rhs
      (fun n ↦ Real.rpow_nonneg (hqn.norm_nonneg _) _) hr_pow).rpow_const
        (Or.inr (one_div_pos.mpr hp_pos).le)
    rw [Real.zero_rpow (one_div_pos.mpr hp_pos).ne'] at h1
    exact h1.congr fun n ↦ by
      rw [← Real.rpow_mul (hqn.norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  have hg_tend : Tendsto (fun n ↦ ‖g (σ n)‖) atTop (nhds 0) := by
    have hσ_le (n : ℕ) : (n : ℝ) + 1 ≤ (σ n : ℝ) + 1 := by
      have hle : (n : ℝ) ≤ σ n := Nat.cast_le.mpr (hσ_mono.id_le n); linarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      (fun _ ↦ hqn.norm_nonneg _) fun n ↦
        (hg_norm (σ n)).le.trans (div_le_div_of_nonneg_left zero_le_one (by positivity) (hσ_le n))
  have hg_lim_mem : g_lim ∈ M := by
    refine hM_cl g_lim fun ε hε ↦ ?_
    set K := quasiNormModulus θ; have hK : 0 < K := by linarith [hqn.1]
    obtain ⟨n₁, hn₁⟩ := Metric.tendsto_atTop.mp hg_tend _ (div_pos hε (by positivity : 0 < 2 * K))
    obtain ⟨n₂, hn₂⟩ := Metric.tendsto_atTop.mp hr_tend _ (div_pos hε (by positivity : 0 < 2 * K))
    set n := max n₁ n₂; refine ⟨g_lim - (g (σ n) - r_seq n), hh_mem n, ?_⟩
    rw [show g_lim - (g_lim - (g (σ n) - r_seq n)) = g (σ n) + -r_seq n by abel]
    have h1 : ‖g (σ n)‖ < ε / (2 * K) := by
      simpa [Real.dist_eq, abs_of_nonneg (hqn.norm_nonneg _)] using hn₁ n (le_max_left _ _)
    have h2 : ‖-r_seq n‖ < ε / (2 * K) := by
      rw [hqn.norm_neg]
      simpa [Real.dist_eq, abs_of_nonneg (hqn.norm_nonneg _)] using hn₂ n (le_max_right _ _)
    calc ‖g (σ n) + -r_seq n‖ ≤ K * (‖g (σ n)‖ + ‖-r_seq n‖) := hqn.add_le _ _
      _ < K * (ε / (2 * K) + ε / (2 * K)) := by gcongr
      _ = ε := by field_simp [hK.ne']; ring
  have hv_zero : v = 0 := by
    rw [← show φ g_lim = v by ext i; simp [g_lim, hrep_eq, Pi.single_apply],
      ← LinearMap.mem_ker, hker]
    exact hg_lim_mem
  have h01 : (0 : ℝ) = 1 := by simp [S, hv_zero] at hvS
  norm_num at h01

private noncomputable def extendFunToLp {d : ℕ} {θ : ℝ≥0∞} (hθ : 0 < θ)
    (ψ : ((Fin d → ℤ) →₀ ℂ) →ₗ[ℂ] ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hψ : ∀ c : (Fin d → ℤ) →₀ ℂ, ‖ψ c‖ ≤ C * ‖lpOfFinsupp (Fin d → ℤ) θ c‖) :
    {φ : lp (fun _ : Fin d → ℤ ↦ ℂ) θ →ₗ[ℂ] ℂ //
      (∀ c, φ (lpOfFinsupp (Fin d → ℤ) θ c) = ψ c) ∧
      ∀ x : lp (fun _ : Fin d → ℤ ↦ ℂ) θ,
        Tendsto (fun F : Finset (Fin d → ℤ) ↦ φ (lpOfFinsupp (Fin d → ℤ) θ (truncFinsupp F ⇑x)))
          atTop (nhds (φ x))} := by
  classical
  have hqn := lp_isQuasiNorm (Fin d → ℤ) hθ
  by_cases htop : θ = ⊤
  · subst htop
    have hsumm : Summable (fun k : Fin d → ℤ ↦ ‖ψ (Finsupp.single k 1)‖) := by
      refine summable_of_sum_le (fun _ ↦ norm_nonneg _) (c := C) fun F ↦ ?_
      let α (k : Fin d → ℤ) : ℂ := if ψ (Finsupp.single k 1) = 0 then 0
        else (‖ψ (Finsupp.single k 1)‖ : ℂ) / ψ (Finsupp.single k 1)
      let c : (Fin d → ℤ) →₀ ℂ := ∑ k ∈ F, α k • Finsupp.single k (1 : ℂ)
      have hc_apply (k : Fin d → ℤ) : c k = if k ∈ F then α k else 0 := by
        rw [finsupp_finset_sum_apply]
        simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
      have hψc : ψ c = ∑ k ∈ F, (‖ψ (Finsupp.single k 1)‖ : ℂ) := by
        simp only [c, map_sum, map_smul, smul_eq_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hz : ψ (Finsupp.single k 1) = 0
        · simp [α, hz]
        · simp [α, hz, div_mul_cancel₀ _ hz]
      have hnorm_c : ‖lpOfFinsupp (Fin d → ℤ) ⊤ c‖ ≤ 1 := by
        rw [lp.norm_eq_ciSup]; refine ciSup_le fun k ↦ ?_; rw [lpOfFinsupp_apply, hc_apply]
        split_ifs
        · by_cases hz : ψ (Finsupp.single k 1) = 0 <;> simp [α, hz, Complex.norm_real]
        · simp
      calc ∑ k ∈ F, ‖ψ (Finsupp.single k 1)‖
          = ‖((∑ k ∈ F, ‖ψ (Finsupp.single k 1)‖ : ℝ) : ℂ)‖ := by
            rw [Complex.norm_real,
              Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
        _ = ‖ψ c‖ := by push_cast; rw [← hψc]
        _ ≤ C := (hψ c).trans ((mul_le_mul_of_nonneg_left hnorm_c hC).trans_eq (mul_one C))
    have hsumm_x (x : lp (fun _ : Fin d → ℤ ↦ ℂ) ⊤) :
        Summable (fun k : Fin d → ℤ ↦ ψ (Finsupp.single k 1) * x k) :=
      Summable.of_norm_bounded (hsumm.mul_left ‖x‖) fun k ↦ by
        rw [norm_mul, mul_comm ‖x‖]
        exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by simp) x k) (norm_nonneg _)
    have htsum_fin (u : (Fin d → ℤ) →₀ ℂ) :
        ∑' k : Fin d → ℤ, ψ (Finsupp.single k 1) * u k = ψ u := by
      have hu : u = ∑ k ∈ u.support, u k • Finsupp.single k 1 :=
        (Finsupp.sum_single u).symm.trans (Finset.sum_congr rfl fun _ _ ↦ by simp)
      calc ∑' k, ψ (Finsupp.single k 1) * u k
          = ∑ k ∈ u.support, ψ (Finsupp.single k 1) * u k :=
            tsum_eq_sum fun k hk ↦ by simp [Finsupp.notMem_support_iff.mp hk]
        _ = ψ (∑ k ∈ u.support, u k • Finsupp.single k 1) := by
            rw [map_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
        _ = ψ u := by rw [← hu]
    refine ⟨{
      toFun := fun x ↦ ∑' k : Fin d → ℤ, ψ (Finsupp.single k 1) * x k
      map_add' := fun x y ↦ by
        simp only [lp.coeFn_add, Pi.add_apply, mul_add]; exact (hsumm_x x).tsum_add (hsumm_x y)
      map_smul' := fun a x ↦ by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [show (fun k ↦ ψ (Finsupp.single k 1) * (a * x k)) =
          fun k ↦ a * (ψ (Finsupp.single k 1) * x k) by ext k; ring, tsum_mul_left]
    }, fun c ↦ by simp [lpOfFinsupp_apply, htsum_fin c], fun x ↦ by
      refine (hsumm_x x).hasSum.congr fun F ↦ ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, lpOfFinsupp_apply]
      rw [tsum_eq_sum (s := F) fun k hk ↦ by simp [truncFinsupp_apply, hk]]
      exact (Finset.sum_congr rfl fun k hk ↦ by simp [truncFinsupp_apply, hk]).symm⟩
  · set K := quasiNormModulus θ; have hK : 0 < K := by linarith [hqn.1]
    have hcauchy (x : lp (fun _ : Fin d → ℤ ↦ ℂ) θ) :
        Cauchy (Filter.map (fun F : Finset (Fin d → ℤ) ↦ ψ (truncFinsupp F ⇑x)) atTop) := by
      rw [Metric.cauchy_iff]; refine ⟨atTop_neBot.map _, fun ε hε ↦ ?_⟩
      obtain ⟨F₀, hF₀⟩ := Metric.tendsto_atTop.mp (tendsto_lp_sub_trunc hθ htop x)
        (ε / (2 * K * (C + 1))) (by positivity)
      refine ⟨(fun F ↦ ψ (truncFinsupp F ⇑x)) '' {F | F₀ ⊆ F},
        Filter.image_mem_map (Filter.mem_atTop F₀), ?_⟩
      rintro _ ⟨F₁, hF₁, rfl⟩ _ ⟨F₂, hF₂, rfl⟩; rw [dist_eq_norm, ← map_sub]
      have hn (F : Finset (Fin d → ℤ)) (hF : F₀ ⊆ F) :
          ‖x - lpOfFinsupp (Fin d → ℤ) θ (truncFinsupp F ⇑x)‖ < ε / (2 * K * (C + 1)) := by
        simpa [Real.dist_eq, abs_of_nonneg (hqn.norm_nonneg _)] using hF₀ F hF
      have hnorm_diff : ‖lpOfFinsupp (Fin d → ℤ) θ (truncFinsupp F₁ ⇑x - truncFinsupp F₂ ⇑x)‖ ≤
          K * (‖x - lpOfFinsupp (Fin d → ℤ) θ (truncFinsupp F₁ ⇑x)‖ +
            ‖x - lpOfFinsupp (Fin d → ℤ) θ (truncFinsupp F₂ ⇑x)‖) := by
        rw [map_sub, show lpOfFinsupp (Fin d → ℤ) θ (truncFinsupp F₁ ⇑x) -
          lpOfFinsupp (Fin d → ℤ) θ (truncFinsupp F₂ ⇑x) =
          (x - lpOfFinsupp (Fin d → ℤ) θ (truncFinsupp F₂ ⇑x)) +
            -(x - lpOfFinsupp (Fin d → ℤ) θ (truncFinsupp F₁ ⇑x)) by abel]
        exact (hqn.add_le _ _).trans (by rw [hqn.norm_neg, add_comm])
      have hle : ‖ψ (truncFinsupp F₁ ⇑x - truncFinsupp F₂ ⇑x)‖ ≤
          C * (K * (ε / (2 * K * (C + 1)) + ε / (2 * K * (C + 1)))) :=
        (hψ _).trans ((mul_le_mul_of_nonneg_left hnorm_diff hC).trans (by
          have h1 := hn F₁ hF₁; have h2 := hn F₂ hF₂; gcongr))
      have hsimp : C * (K * (ε / (2 * K * (C + 1)) + ε / (2 * K * (C + 1)))) =
          (C / (C + 1)) * ε := by
        field_simp [hK.ne', (by positivity : (C + 1 : ℝ) ≠ 0)]; ring
      exact (hle.trans_eq hsimp).trans_lt
        (mul_lt_of_lt_one_left hε (by rw [div_lt_one (by positivity)]; linarith))
    have hlim (x : lp (fun _ : Fin d → ℤ ↦ ℂ) θ) :
        ∃ l : ℂ, Tendsto (fun F : Finset (Fin d → ℤ) ↦ ψ (truncFinsupp F ⇑x)) atTop (nhds l) :=
      CompleteSpace.complete (hcauchy x)
    choose φ_fun hφ_lim using hlim
    have htrunc_ev (c : (Fin d → ℤ) →₀ ℂ) :
        ∀ᶠ F in atTop, ψ (truncFinsupp F ⇑(lpOfFinsupp (Fin d → ℤ) θ c)) = ψ c := by
      filter_upwards [Filter.mem_atTop c.support] with F hF
      congr 1; ext k; rw [truncFinsupp_apply, lpOfFinsupp_apply]
      by_cases hk : k ∈ F
      · simp [hk]
      · simp [hk, Finsupp.notMem_support_iff.mp (fun h ↦ hk (hF h))]
    refine ⟨{
      toFun := φ_fun
      map_add' := fun x y ↦ tendsto_nhds_unique (hφ_lim (x + y))
        (((hφ_lim x).add (hφ_lim y)).congr fun F ↦ by
          rw [← map_add]; congr 1; ext k
          rw [Finsupp.add_apply, truncFinsupp_apply, truncFinsupp_apply, truncFinsupp_apply,
            lp.coeFn_add, Pi.add_apply]; split_ifs <;> simp)
      map_smul' := fun a x ↦ tendsto_nhds_unique (hφ_lim (a • x))
        (((tendsto_const_nhds (x := a)).mul (hφ_lim x)).congr fun F ↦ by
          rw [← smul_eq_mul, ← map_smul]; congr 1; ext k; simp [truncFinsupp_apply])
    }, fun c ↦ tendsto_nhds_unique (hφ_lim _)
      (tendsto_const_nhds.congr' ((htrunc_ev c).mono fun _ h ↦ h.symm)),
    fun x ↦ by
      have hcongr : (fun F ↦ φ_fun (lpOfFinsupp (Fin d → ℤ) θ (truncFinsupp F ⇑x))) =
          fun F ↦ ψ (truncFinsupp F ⇑x) := funext fun F ↦ tendsto_nhds_unique (hφ_lim _)
        (tendsto_const_nhds.congr' ((htrunc_ev _).mono fun _ h ↦ h.symm))
      simpa [hcongr] using hφ_lim x⟩

private lemma coeffMap_embedSpace_eq {d : ℕ} {r s : ℝ} {θ η : ℝ≥0∞}
    (hθ : 0 < θ) (hη : 0 < η) (hEmb : HasWeightedEmbedding θ η (r - s))
    (f : WeightedWienerSpace d r θ) :
    WeightedWienerSpace.coeffMap d s hη (embedSpace d hθ hη hEmb f) =
      diagOp d (r - s) hθ hη hEmb (WeightedWienerSpace.coeffMap d r hθ f) := by
  ext k
  rw [WeightedWienerSpace.coeffMap_apply, embedSpace_apply, diagOp_apply,
    WeightedWienerSpace.coeffMap_apply]
  have h1 : ((omegaWeight k ^ (-(r - s)) : ℝ) : ℂ) * ((omegaWeight k ^ r : ℝ) : ℂ) =
      ((omegaWeight k ^ s : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add (omegaWeight_pos k), show -(r - s) + r = s by ring]
  rw [← mul_assoc, h1]

/-- **Theorem `thm:gel_emb`**: For any admissible embedding `A^r_θ ↪ A^s_η` (`s ≥ 0`), the
Gelfand numbers of the inclusion coincide with those of the diagonal operator `D_{r-s}`. -/
theorem quasiGelfandNumber_embedSpace_eq (d : ℕ) {r s : ℝ} {θ η : ℝ≥0∞}
    (hθ : 0 < θ) (hη : 0 < η) (_hs : 0 ≤ s)
    (hEmb : HasWeightedEmbedding θ η (r - s)) (m : ℕ) :
    PaperLib.NormedSpace.quasiGelfandNumber (embedSpace d hθ hη hEmb) m =
      PaperLib.NormedSpace.quasiGelfandNumber (diagOp d (r - s) hθ hη hEmb) m := by
  have hqn_θ := lp_isQuasiNorm (Fin d → ℤ) hθ; have hqn_η := lp_isQuasiNorm (Fin d → ℤ) hη
  refine le_antisymm ?_ ?_
  · rw [PaperLib.NormedSpace.quasiGelfandNumber_def (diagOp d (r - s) hθ hη hEmb)]
    refine le_iInf fun M' ↦ ?_
    let M := M'.1.comap (WeightedWienerSpace.coeffMap d r hθ)
    have hM : Module.rank ℂ (WeightedWienerSpace d r θ ⧸ M) ≤ m := by
      let φ := M'.1.mkQ.comp (WeightedWienerSpace.coeffMap d r hθ)
      have hle := φ.quotKerEquivRange.lift_rank_eq.le.trans
        (Cardinal.lift_le.mpr ((Submodule.rank_le _).trans M'.2))
      rwa [show LinearMap.ker φ = M by ext f; simp [φ, M, Submodule.Quotient.mk_eq_zero],
        Cardinal.lift_natCast, Cardinal.lift_le_nat_iff] at hle
    refine (PaperLib.NormedSpace.quasiGelfandNumber_le _ hM).trans ?_
    rw [PaperLib.NormedSpace.quasiSubmoduleENorm_def, PaperLib.NormedSpace.quasiSubmoduleENorm_def]
    refine iSup_le fun f ↦ ?_
    rw [show ‖embedSpace d hθ hη hEmb f.1‖ =
      ‖diagOp d (r - s) hθ hη hEmb (WeightedWienerSpace.coeffMap d r hθ f.1)‖ by
        rw [← WeightedWienerSpace.norm_coeffMap hη, coeffMap_embedSpace_eq]]
    exact le_iSup (fun y : {y : lp (fun _ : Fin d → ℤ ↦ ℂ) θ // y ∈ M'.1 ∧ ‖y‖ ≤ 1} ↦
      ENNReal.ofReal ‖diagOp d (r - s) hθ hη hEmb y.1‖)
      ⟨_, f.2.1, by rw [WeightedWienerSpace.norm_coeffMap]; exact f.2.2⟩
  · rw [PaperLib.NormedSpace.quasiGelfandNumber_def (embedSpace d hθ hη hEmb)]
    refine le_iInf fun M ↦ ?_
    by_cases htop : PaperLib.NormedSpace.quasiSubmoduleENorm (embedSpace d hθ hη hEmb) M.1 = ⊤
    · simp [htop]
    let M_cl := seqClosure hθ M.1
    have hrank_cl : Module.rank ℂ (WeightedWienerSpace d r θ ⧸ M_cl) ≤ m :=
      ((Submodule.factor (le_seqClosure hθ M.1)).quotKerEquivOfSurjective
        (Submodule.factor_surjective _)).rank_eq.symm.le.trans ((rank_quotient_le _).trans M.2)
    have hnorm_cl := quasiSubmoduleENorm_seqClosure hθ hη hEmb M.1
    set C_M := (PaperLib.NormedSpace.quasiSubmoduleENorm (embedSpace d hθ hη hEmb) M.1).toReal
    have hCM_nn : 0 ≤ C_M := ENNReal.toReal_nonneg
    have hCM_eq : ENNReal.ofReal C_M =
        PaperLib.NormedSpace.quasiSubmoduleENorm (embedSpace d hθ hη hEmb) M.1 :=
      ENNReal.ofReal_toReal htop
    have hM_cl_bound : ∀ f ∈ M_cl, ‖f‖ ≤ 1 → ‖embedSpace d hθ hη hEmb f‖ ≤ C_M :=
      fun f hf hf1 ↦ (ENNReal.ofReal_le_ofReal_iff hCM_nn).mp (by
        rw [hCM_eq, ← hnorm_cl, PaperLib.NormedSpace.quasiSubmoduleENorm_def]
        exact le_iSup (fun y : {y : WeightedWienerSpace d r θ // y ∈ M_cl ∧ ‖y‖ ≤ 1} ↦
          ENNReal.ofReal ‖embedSpace d hθ hη hEmb y.1‖) ⟨f, hf, hf1⟩)
    have hfin : Module.Finite ℂ (WeightedWienerSpace d r θ ⧸ M_cl) :=
      Module.rank_lt_aleph0_iff.mp (hrank_cl.trans_lt Cardinal.natCast_lt_aleph0)
    set k := Module.finrank ℂ (WeightedWienerSpace d r θ ⧸ M_cl)
    have hk : k ≤ m := by
      rw [← Nat.cast_le (α := Cardinal), Module.finrank_eq_rank]; simpa using hrank_cl
    let b := Module.finBasis ℂ (WeightedWienerSpace d r θ ⧸ M_cl)
    let φ := LinearMap.pi fun j ↦ (b.coord j).comp M_cl.mkQ
    have hφ_surj : Function.Surjective φ := fun v ↦ by
      obtain ⟨f, hf⟩ := M_cl.mkQ_surjective (∑ j : Fin k, v j • b j)
      exact ⟨f, funext fun j ↦ by simp [φ, hf, b.coord_apply, Finsupp.single_apply]⟩
    have hφ_ker : LinearMap.ker φ = M_cl := by
      ext f; simp only [LinearMap.mem_ker, φ, funext_iff, LinearMap.pi_apply,
        LinearMap.comp_apply, Pi.zero_apply]
      exact ⟨fun h ↦ by
        rw [← Submodule.Quotient.mk_eq_zero, ← M_cl.mkQ_apply, ← b.sum_repr (M_cl.mkQ f)]
        simp_rw [← b.coord_apply, h, zero_smul, Finset.sum_const_zero],
        fun hf j ↦ by simp [(Submodule.Quotient.mk_eq_zero M_cl).mpr hf]⟩
    obtain ⟨C, hC_pos, hC_bound⟩ :=
      bounded_coords_of_seqClosed hθ (fun _ hf ↦ seqClosure_closed hθ M.1 hf) φ hφ_surj hφ_ker
    let extFun (j : Fin k) := extendFunToLp hθ
      (((b.coord j).comp M_cl.mkQ).comp (finSuppToWiener d r hθ)) hC_pos.le fun c ↦ by
        simpa [φ, norm_finSuppToWiener d r hθ c] using hC_bound (finSuppToWiener d r hθ c) j
    let Φ := LinearMap.pi fun j ↦ (extFun j).1
    have hM'_codim : Module.rank ℂ (lp (fun _ : Fin d → ℤ ↦ ℂ) θ ⧸ LinearMap.ker Φ) ≤ m := by
      have hle := Φ.quotKerEquivRange.lift_rank_eq.le.trans
        (Cardinal.lift_le.mpr (Submodule.rank_le (LinearMap.range Φ)))
      rw [rank_fun'] at hle
      simp only [Cardinal.lift_natCast, Cardinal.lift_le_nat_iff, Fintype.card_fin] at hle
      exact hle.trans (Nat.cast_le.mpr hk)
    refine (PaperLib.NormedSpace.quasiGelfandNumber_le _ hM'_codim).trans ?_
    rw [PaperLib.NormedSpace.quasiSubmoduleENorm_def, ← hCM_eq]
    refine iSup_le fun x ↦ ENNReal.ofReal_le_ofReal ?_
    let Φ₀ := Φ.comp (lpOfFinsupp (Fin d → ℤ) θ)
    let V₀ := LinearMap.range Φ₀; let b₀ := Module.finBasis ℂ V₀
    choose u hu_eq using fun i : Fin (Module.finrank ℂ V₀) ↦ (b₀ i).2
    have hΦ_trunc : Tendsto (fun F ↦ Φ (lpOfFinsupp (Fin d → ℤ) θ (truncFinsupp F ⇑x.1)))
        atTop (nhds 0) := by
      rw [← show Φ x.1 = 0 from x.2.1]; exact tendsto_pi_nhds.mpr fun j ↦ (extFun j).2.2 x.1
    have hΦ_sub : Tendsto (fun F ↦
        (⟨Φ₀ (truncFinsupp F ⇑x.1), LinearMap.mem_range_self Φ₀ _⟩ : V₀)) atTop (nhds 0) :=
      tendsto_subtype_rng.mpr hΦ_trunc
    let α (F : Finset (Fin d → ℤ)) (i : Fin (Module.finrank ℂ V₀)) : ℂ :=
      b₀.coord i ⟨Φ₀ (truncFinsupp F ⇑x.1), LinearMap.mem_range_self Φ₀ _⟩
    have hα_tend (i : Fin (Module.finrank ℂ V₀)) : Tendsto (fun F ↦ α F i) atTop (nhds 0) := by
      simpa [α, Function.comp_def] using
        ((b₀.coord i).toContinuousLinearMap.continuous.tendsto 0).comp hΦ_sub
    let rem (F : Finset (Fin d → ℤ)) := ∑ i, α F i • u i
    let y (F : Finset (Fin d → ℤ)) := truncFinsupp F ⇑x.1 - rem F
    have hy_mem (F : Finset (Fin d → ℤ)) : finSuppToWiener d r hθ (y F) ∈ M_cl := by
      rw [← hφ_ker, LinearMap.mem_ker]; ext j
      have h1 : φ (finSuppToWiener d r hθ (y F)) j = Φ₀ (y F) j := by
        simpa [Φ₀, Φ, φ] using ((extFun j).2.1 (y F)).symm
      have hΦy : Φ₀ (y F) = 0 := by
        rw [map_sub, map_sum, sub_eq_zero]
        have hterm (i) : Φ₀ (α F i • u i) = ((α F i • b₀ i : V₀) : Fin k → ℂ) := by
          rw [map_smul, hu_eq i]; rfl
        simp_rw [hterm, ← Submodule.coe_sum]
        have hrep := b₀.sum_repr ⟨Φ₀ (truncFinsupp F ⇑x.1), LinearMap.mem_range_self Φ₀ _⟩
        simp_rw [← b₀.coord_apply] at hrep; exact (congrArg Subtype.val hrep).symm
      rw [h1, hΦy]
    obtain ⟨C_diag, _, hbound_diag⟩ := exists_diagOp_bound d (r - s) hθ hη hEmb
    set p := lpSubaddExp θ; set p' := lpSubaddExp η
    have hp_pos := lpSubaddExp_pos hθ; have hp'_pos := lpSubaddExp_pos hη
    have hrem_pow (F : Finset (Fin d → ℤ)) : ‖lpOfFinsupp (Fin d → ℤ) θ (rem F)‖ ^ p ≤
        ∑ i, ‖α F i‖ ^ p * ‖lpOfFinsupp (Fin d → ℤ) θ (u i)‖ ^ p := by
      rw [show lpOfFinsupp (Fin d → ℤ) θ (rem F) = ∑ i, α F i • lpOfFinsupp (Fin d → ℤ) θ (u i)
        by simp [rem, map_sum, map_smul]]
      exact (lp_finset_sum_rpow_le hθ Finset.univ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ by
        rw [hqn_θ.norm_smul, Real.mul_rpow (norm_nonneg _) (hqn_θ.norm_nonneg _)])
    have hsum_tend : Tendsto (fun F ↦ ∑ i, ‖α F i‖ ^ p * ‖lpOfFinsupp (Fin d → ℤ) θ (u i)‖ ^ p)
        atTop (nhds 0) := tendsto_finset_sum_zero Finset.univ fun i _ ↦ by
      simpa [Real.zero_rpow hp_pos.ne'] using
        ((hα_tend i).norm.rpow_const (Or.inr hp_pos.le)).mul_const _
    have hrem_tend : Tendsto (fun F ↦ ‖lpOfFinsupp (Fin d → ℤ) θ (rem F)‖) atTop (nhds 0) := by
      have h1 := (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_tend
        (fun _ ↦ Real.rpow_nonneg (hqn_θ.norm_nonneg _) _) hrem_pow).rpow_const
          (Or.inr (one_div_pos.mpr hp_pos).le)
      rw [Real.zero_rpow (one_div_pos.mpr hp_pos).ne'] at h1
      exact h1.congr fun F ↦ by
        rw [← Real.rpow_mul (hqn_θ.norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    let β (F : Finset (Fin d → ℤ)) : ℝ :=
      (1 + ∑ i, ‖α F i‖ ^ p * ‖lpOfFinsupp (Fin d → ℤ) θ (u i)‖ ^ p) ^ (1 / p)
    have hsum_nn (F : Finset (Fin d → ℤ)) :
        0 ≤ 1 + ∑ i, ‖α F i‖ ^ p * ‖lpOfFinsupp (Fin d → ℤ) θ (u i)‖ ^ p :=
      add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ mul_nonneg
        (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (hqn_θ.norm_nonneg _) _))
    have hβ_pos (F : Finset (Fin d → ℤ)) : 0 < β F :=
      Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
          (Real.rpow_nonneg (hqn_θ.norm_nonneg _) _))) _
    have hy_le_β (F : Finset (Fin d → ℤ)) : ‖finSuppToWiener d r hθ (y F)‖ ≤ β F := by
      rw [norm_finSuppToWiener]
      have hpow : ‖lpOfFinsupp (Fin d → ℤ) θ (y F)‖ ^ p ≤
          1 + ∑ i, ‖α F i‖ ^ p * ‖lpOfFinsupp (Fin d → ℤ) θ (u i)‖ ^ p := by
        rw [show lpOfFinsupp (Fin d → ℤ) θ (y F) = lpOfFinsupp (Fin d → ℤ) θ
          (truncFinsupp F ⇑x.1) + -lpOfFinsupp (Fin d → ℤ) θ (rem F) by
          dsimp [y]; rw [map_sub, sub_eq_add_neg]]
        refine (lp_norm_add_rpow_le _ hθ _ _).trans ?_; rw [hqn_θ.norm_neg]
        exact add_le_add ((Real.rpow_le_rpow (hqn_θ.norm_nonneg _)
          ((lp_norm_trunc_le hθ F x.1).trans x.2.2) hp_pos.le).trans_eq (Real.one_rpow _))
          (hrem_pow F)
      exact (Real.rpow_le_rpow_iff (hqn_θ.norm_nonneg _) (hβ_pos F).le hp_pos).mp (by
        dsimp only [β]
        rwa [← Real.rpow_mul (hsum_nn F), one_div_mul_cancel hp_pos.ne', Real.rpow_one])
    have hβ_tend : Tendsto β atTop (nhds 1) := by
      simpa using
        ((tendsto_const_nhds (x := (1 : ℝ))).add hsum_tend).rpow_const (Or.inl (by norm_num))
    have hdiag_y (F : Finset (Fin d → ℤ)) :
        ‖diagOp d (r - s) hθ hη hEmb (lpOfFinsupp (Fin d → ℤ) θ (y F))‖ ≤ β F * C_M := by
      rw [show diagOp d (r - s) hθ hη hEmb (lpOfFinsupp (Fin d → ℤ) θ (y F)) =
        WeightedWienerSpace.coeffMap d s hη
          (embedSpace d hθ hη hEmb (finSuppToWiener d r hθ (y F))) by
        rw [coeffMap_embedSpace_eq, coeffMap_finSuppToWiener], WeightedWienerSpace.norm_coeffMap]
      have hbound := hM_cl_bound _ (M_cl.smul_mem _ (hy_mem F)) (by
        rw [(WeightedWienerSpace.isQuasiNorm hθ).norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr (hβ_pos F).le), inv_mul_le_iff₀ (hβ_pos F), mul_one]
        exact hy_le_β F)
      rwa [map_smul, (WeightedWienerSpace.isQuasiNorm hη).norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (hβ_pos F).le), inv_mul_le_iff₀ (hβ_pos F)] at hbound
    have hdiag_trunc (F : Finset (Fin d → ℤ)) :
        ‖diagOp d (r - s) hθ hη hEmb (lpOfFinsupp (Fin d → ℤ) θ (truncFinsupp F ⇑x.1))‖ ^ p' ≤
          (β F * C_M) ^ p' + (C_diag * ‖lpOfFinsupp (Fin d → ℤ) θ (rem F)‖) ^ p' := by
      rw [show truncFinsupp F ⇑x.1 = y F + rem F by dsimp [y]; rw [sub_add_cancel],
        map_add, map_add]
      exact (lp_norm_add_rpow_le _ hη _ _).trans (add_le_add
        (Real.rpow_le_rpow (hqn_η.norm_nonneg _) (hdiag_y F) hp'_pos.le)
        (Real.rpow_le_rpow (hqn_η.norm_nonneg _) (hbound_diag _) hp'_pos.le))
    have hdiag_rhs_tend : Tendsto (fun F ↦
        (β F * C_M) ^ p' + (C_diag * ‖lpOfFinsupp (Fin d → ℤ) θ (rem F)‖) ^ p')
        atTop (nhds (C_M ^ p')) := by
      simpa [Real.zero_rpow hp'_pos.ne'] using
        ((hβ_tend.mul_const C_M).rpow_const (Or.inr hp'_pos.le)).add
          (((tendsto_const_nhds.mul hrem_tend).rpow_const (Or.inr hp'_pos.le)))
    by_cases hηtop : η = ⊤
    · subst hηtop; rw [lp.norm_eq_ciSup]; refine ciSup_le fun k₀ ↦ ?_
      refine (Real.rpow_le_rpow_iff (norm_nonneg _) hCM_nn hp'_pos).mp
        (ge_of_tendsto hdiag_rhs_tend ?_)
      filter_upwards [Filter.mem_atTop {k₀}] with F hF
      have hpt_eq : diagOp d (r - s) hθ hη hEmb x.1 k₀ =
          diagOp d (r - s) hθ hη hEmb (lpOfFinsupp (Fin d → ℤ) θ (truncFinsupp F ⇑x.1)) k₀ := by
        simp [diagOp_apply, lpOfFinsupp_apply, truncFinsupp_apply,
          hF (Finset.mem_singleton_self k₀)]
      exact (Real.rpow_le_rpow (norm_nonneg _)
        (by rw [hpt_eq]; exact lp.norm_apply_le_norm (by simp) _ k₀) hp'_pos.le).trans
        (hdiag_trunc F)
    · have hηt : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hηtop
      have hsum_le (F₀ : Finset (Fin d → ℤ)) :
          ∑ k₀ ∈ F₀, ‖diagOp d (r - s) hθ hη hEmb x.1 k₀‖ ^ η.toReal ≤ C_M ^ η.toReal := by
        have hpow_le : (∑ k₀ ∈ F₀, ‖diagOp d (r - s) hθ hη hEmb x.1 k₀‖ ^ η.toReal) ^
            (p' / η.toReal) ≤ C_M ^ p' := by
          refine ge_of_tendsto hdiag_rhs_tend ?_; filter_upwards [Filter.mem_atTop F₀] with F hF
          have hsub_le : ∑ k₀ ∈ F₀, ‖diagOp d (r - s) hθ hη hEmb x.1 k₀‖ ^ η.toReal ≤
              ‖diagOp d (r - s) hθ hη hEmb (lpOfFinsupp (Fin d → ℤ) θ (truncFinsupp F ⇑x.1))‖ ^
                η.toReal := by
            rw [lp.norm_rpow_eq_tsum hηt]
            exact (Finset.sum_congr rfl fun k₀ hk₀ ↦ by
              simp [diagOp_apply, lpOfFinsupp_apply, truncFinsupp_apply, hF hk₀]).le.trans
              (((lp.memℓp _).summable hηt).sum_le_tsum F₀
                fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          calc (∑ k₀ ∈ F₀, ‖diagOp d (r - s) hθ hη hEmb x.1 k₀‖ ^ η.toReal) ^ (p' / η.toReal)
              ≤ (‖diagOp d (r - s) hθ hη hEmb
                  (lpOfFinsupp (Fin d → ℤ) θ (truncFinsupp F ⇑x.1))‖ ^ η.toReal) ^
                  (p' / η.toReal) := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦
                    Real.rpow_nonneg (norm_nonneg _) _) hsub_le (div_nonneg hp'_pos.le hηt.le)
            _ = ‖diagOp d (r - s) hθ hη hEmb
                  (lpOfFinsupp (Fin d → ℤ) θ (truncFinsupp F ⇑x.1))‖ ^ p' := by
                rw [← Real.rpow_mul (hqn_η.norm_nonneg _), mul_div_cancel₀ _ hηt.ne']
            _ ≤ _ := hdiag_trunc F
        exact (Real.rpow_le_rpow_iff (Finset.sum_nonneg fun _ _ ↦
          Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg hCM_nn _)
            (div_pos hp'_pos hηt)).mp (by
              simpa [← Real.rpow_mul hCM_nn, mul_div_cancel₀ _ hηt.ne'] using hpow_le)
      exact (Real.rpow_le_rpow_iff (hqn_η.norm_nonneg _) hCM_nn hηt).mp (by
        rw [lp.norm_rpow_eq_tsum hηt]
        exact ((lp.memℓp _).summable hηt).tsum_le_of_sum_le hsum_le)

end Papers.arxiv_2611_12558
