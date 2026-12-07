module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziang Chen, Paata Ivanisvili, Jose Madrid,
   Haozhu Wang, "Carbery's inequality in the Schatten--von Neumann classes", arXiv:2606.04116v1,
   https://arxiv.org/abs/2606.04116v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_04116.Defs

import PaperLib.Analysis.GammaRadonifying.SchattenAnalyticFamily
import PaperLib.Analysis.GammaRadonifying.SchattenSquareFunction
import PaperLib.Analysis.Matrix.WeylInequalities
import Mathlib.Analysis.Complex.Hadamard
import TauCeti.Analysis.Complex.VerticalStrip.Basic
import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Finite-Rank Positive Carbery Inequality for $p \ge 2$ via Complex Interpolation

Formalization of Subsection 2.2 (`\label{subsec:positive-pgtwo}`, finite-rank positive case) of
Chen, Ivanisvili, Madrid, and Wang, *Carbery's inequality in the Schatten--von Neumann classes*
(`arXiv:2606.04116`), lines 213--318 of `SchatennG.tex`:
- Weyl majorant bound $\|T_i^{1/2} T_j^{1/2}\|_{S_p}^2 = \|T_j^{1/2} T_i T_j^{1/2}\|_{S_{p/2}}
  \le \|T_i T_j\|_{S_{p/2}} \le \alpha_{ij}^2 \|T_i\|_{S_p} \|T_j\|_{S_p}$.
- Analytic block family $F(z)_{ij} = \alpha_{ij}^{\phi(z)} U_{ij} |X_{ij}|^{\psi(z)}$, boundary
  estimates on $\mathrm{Re} z = 0$ ($S_2$) and $\mathrm{Re} z = 1$ ($S_\infty$),
  and Hadamard three-lines interpolation at $\theta = 1 - 2/p$.
-/

public section
noncomputable section

namespace Papers.arxiv_2606_04116

open scoped BigOperators ENNReal NNReal InnerProduct InnerProductSpace Matrix
open InnerProductSpace (rankOne rankOne_apply)
open TauCeti (decreasingRearrangement decreasingRearrangement_nonneg lt_decreasingRearrangement_iff
  le_decreasingRearrangement decreasingRearrangement_le_of_card_le
  decreasingRearrangement_comp_subtypeVal)

private def sNorm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (p : ℝ) (hp : 1 ≤ p) (X : E →L[ℂ] E) : ℝ :=
  ((TauCeti.OperatorIdealFamily.schatten ℂ p hp).gauge X).toReal

private lemma hasFiniteRange_lm_comp {E₁ E₂ E₃ : Type*} [AddCommGroup E₁] [Module ℂ E₁]
    [AddCommGroup E₂] [Module ℂ E₂] [AddCommGroup E₃] [Module ℂ E₃]
    (f : E₂ →ₗ[ℂ] E₃) {g : E₁ →ₗ[ℂ] E₂} (hg : g.HasFiniteRange) : (f.comp g).HasFiniteRange := by
  rw [LinearMap.hasFiniteRange_iff_range, ← Module.Finite.iff_fg] at hg ⊢
  have : FiniteDimensional ℂ (LinearMap.range g) := hg
  have hle : LinearMap.range (f.comp g) ≤ (LinearMap.range g).map f := by
    rintro _ ⟨x, rfl⟩; exact ⟨g x, ⟨x, rfl⟩, rfl⟩
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

private lemma hasFiniteRange_lm_comp_right {E₁ E₂ E₃ : Type*} [AddCommGroup E₁] [Module ℂ E₁]
    [AddCommGroup E₂] [Module ℂ E₂] [AddCommGroup E₃] [Module ℂ E₃]
    {f : E₂ →ₗ[ℂ] E₃} (hf : f.HasFiniteRange) (g : E₁ →ₗ[ℂ] E₂) : (f.comp g).HasFiniteRange := by
  rw [LinearMap.hasFiniteRange_iff_range, ← Module.Finite.iff_fg] at hf ⊢
  have : FiniteDimensional ℂ (LinearMap.range f) := hf
  have hle : LinearMap.range (f.comp g) ≤ LinearMap.range f := by
    rintro _ ⟨x, rfl⟩; exact ⟨g x, rfl⟩
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

/-! ### Section 1: Weyl Majorant Estimate for Finite-Rank Positive Operators -/

section WeylMajorant
open scoped ComplexOrder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- For positive `A : H →L[ℂ] H`, any `B : H →L[ℂ] H`, and `2 ≤ p`,
`‖A^{1/2} B^{1/2}‖_{S_p}^2 = ‖B^{1/2} A B^{1/2}‖_{S_{p/2}}` in `ℝ≥0∞`. -/
theorem gauge_schatten_cfc_sqrt_comp_sq [CompleteSpace H] {A B : H →L[ℂ] H} (hA : A.IsPositive)
    {p : ℝ} (hp : 2 ≤ p) :
    (TauCeti.OperatorIdealFamily.schatten ℂ p (by linarith)).gauge (CFC.sqrt A ∘L CFC.sqrt B) ^ 2 =
      (TauCeti.OperatorIdealFamily.schatten ℂ (p / 2) (by linarith)).gauge
        (CFC.sqrt B ∘L A ∘L CFC.sqrt B) := by
  have hgram :=
    TauCeti.gauge_schatten_adjoint_comp_self (p / 2) (by linarith) (CFC.sqrt A ∘L CFC.sqrt B)
  have hprod : (CFC.sqrt A ∘L CFC.sqrt B)† ∘L (CFC.sqrt A ∘L CFC.sqrt B) =
      CFC.sqrt B ∘L A ∘L CFC.sqrt B := by
    rw [ContinuousLinearMap.adjoint_comp, adjoint_cfc_sqrt, adjoint_cfc_sqrt,
      ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc (CFC.sqrt A),
      cfc_sqrt_comp_self_of_isPositive hA]
  rw [hprod] at hgram; rw [hgram]; simp only [show 2 * (p / 2) = p by ring]

private lemma vanishing_on_orthogonal_of_isPositive [CompleteSpace H] {V : Submodule ℂ H}
    {T : H →L[ℂ] H} (hT : T.IsPositive) (hTV : LinearMap.range (T : H →ₗ[ℂ] H) ≤ V)
    {y : H} (hy : y ∈ Vᗮ) : T y = 0 := by
  refine ext_inner_right ℂ fun x ↦ ?_
  rw [← hT.isSelfAdjoint.adjoint_eq, ContinuousLinearMap.adjoint_inner_left, inner_zero_left]
  exact Submodule.inner_left_of_mem_orthogonal (hTV (LinearMap.mem_range_self (T : H →ₗ[ℂ] H) x)) hy

private lemma cfc_sqrt_vanishing_on_orthogonal [CompleteSpace H] {V : Submodule ℂ H}
    {T : H →L[ℂ] H} (hT : T.IsPositive) (hTV : LinearMap.range (T : H →ₗ[ℂ] H) ≤ V)
    {y : H} (hy : y ∈ Vᗮ) : CFC.sqrt T y = 0 := by
  have h0 : RCLike.ofReal (‖CFC.sqrt T y‖ ^ 2) = (0 : ℂ) := by
    rw [RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K, ← ContinuousLinearMap.adjoint_inner_right,
      adjoint_cfc_sqrt, ← ContinuousLinearMap.comp_apply, cfc_sqrt_comp_self_of_isPositive hT,
      vanishing_on_orthogonal_of_isPositive hT hTV hy, inner_zero_right]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (RCLike.ofReal_eq_zero.mp h0))

private lemma cfc_sqrt_mapsTo_of_finiteDimensional [CompleteSpace H] {V : Submodule ℂ H}
    [FiniteDimensional ℂ V] {T : H →L[ℂ] H} (hT : T.IsPositive)
    (hTV : LinearMap.range (T : H →ₗ[ℂ] H) ≤ V) {v : H} (_hv : v ∈ V) : CFC.sqrt T v ∈ V := by
  rw [← Submodule.orthogonal_orthogonal V]; intro y hy
  rw [← adjoint_cfc_sqrt, ContinuousLinearMap.adjoint_inner_right,
    cfc_sqrt_vanishing_on_orthogonal hT hTV hy, inner_zero_left]

private lemma hasFiniteRange_cfc_sqrt [CompleteSpace H] {A : H →L[ℂ] H}
    (hA_fin : Module.Finite ℂ (LinearMap.range (A : H →ₗ[ℂ] H))) (hA : A.IsPositive) :
    ((CFC.sqrt A : H →L[ℂ] H) : H →ₗ[ℂ] H).HasFiniteRange := by
  rw [LinearMap.hasFiniteRange_iff_range, ← Module.Finite.iff_fg]
  let V : Submodule ℂ H := LinearMap.range (A : H →ₗ[ℂ] H); have : FiniteDimensional ℂ V := hA_fin
  have hle : LinearMap.range ((CFC.sqrt A : H →L[ℂ] H) : H →ₗ[ℂ] H) ≤ V := by
    rintro _ ⟨x, rfl⟩; obtain ⟨v, hv, y, hy, rfl⟩ := V.exists_add_mem_mem_orthogonal x
    change CFC.sqrt A (v + y) ∈ V
    rw [map_add, cfc_sqrt_vanishing_on_orthogonal hA le_rfl hy, add_zero]
    exact cfc_sqrt_mapsTo_of_finiteDimensional hA le_rfl hv
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

private def subspaceMat {V : Submodule ℂ H} {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ V)
    (L : H →L[ℂ] H) : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ ⟪(b i).1, L (b j).1⟫_ℂ

private lemma subspaceMat_comp {V : Submodule ℂ H} {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ V)
    {L₁ L₂ : H →L[ℂ] H} (hL₂ : ∀ v ∈ V, L₂ v ∈ V) :
    subspaceMat b (L₁ ∘L L₂) = subspaceMat b L₁ * subspaceMat b L₂ := by
  ext i j
  simp only [subspaceMat, Matrix.of_apply, Matrix.mul_apply, ContinuousLinearMap.comp_apply]
  have hrepr : L₂ (b j).1 = ∑ k : Fin n, ⟪(b k).1, L₂ (b j).1⟫_ℂ • (b k).1 := by
    have h := congrArg Subtype.val (b.sum_repr ⟨L₂ (b j).1, hL₂ (b j).1 (b j).2⟩)
    simpa [Submodule.coe_sum, OrthonormalBasis.repr_apply_apply] using h.symm
  conv_lhs => rw [hrepr, map_sum, inner_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, inner_smul_right, mul_comm]

private lemma posSemidef_subspaceMat_sandwich [CompleteSpace H] {V : Submodule ℂ H} {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℂ V) {A S : H →L[ℂ] H} (hA : A.IsPositive)
    (hS : IsSelfAdjoint S) : (subspaceMat b (S ∘L A ∘L S)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]; refine ⟨?_, fun x ↦ ?_⟩
  · ext i j; simp only [Matrix.conjTranspose_apply, subspaceMat, Matrix.of_apply,
      ContinuousLinearMap.comp_apply, ← starRingEnd_apply, inner_conj_symm]
    calc ⟪S (A (S (b i).1)), (b j).1⟫_ℂ
        = ⟪A (S (b i).1), ContinuousLinearMap.adjoint S (b j).1⟫_ℂ :=
            (ContinuousLinearMap.adjoint_inner_right S _ _).symm
      _ = ⟪S (b i).1, ContinuousLinearMap.adjoint A (S (b j).1)⟫_ℂ := by
            rw [hS.adjoint_eq, ← ContinuousLinearMap.adjoint_inner_right]
      _ = ⟪(b i).1, ContinuousLinearMap.adjoint S (A (S (b j).1))⟫_ℂ := by
            rw [hA.isSelfAdjoint.adjoint_eq, ← ContinuousLinearMap.adjoint_inner_right]
      _ = ⟪(b i).1, S (A (S (b j).1))⟫_ℂ := by rw [hS.adjoint_eq]
  · set v : H := ∑ j : Fin n, x j • (b j).1
    have hquad : star x ⬝ᵥ (subspaceMat b (S ∘L A ∘L S) *ᵥ x) = ⟪S v, A (S v)⟫_ℂ := by
      simp only [dotProduct, Pi.star_apply, Matrix.mulVec, subspaceMat, Matrix.of_apply,
        ContinuousLinearMap.comp_apply, Finset.mul_sum]
      have hv : S v = ∑ i : Fin n, x i • S (b i).1 := by simp [v, map_sum, map_smul]
      rw [hv, sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [inner_smul_left, map_sum, map_smul, inner_sum, inner_smul_right,
        ← ContinuousLinearMap.adjoint_inner_right, hS.adjoint_eq, ← starRingEnd_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hquad]; refine RCLike.nonneg_iff.mpr ⟨hA.re_inner_nonneg_right (S v), ?_⟩
    have hsym : starRingEnd ℂ ⟪S v, A (S v)⟫_ℂ = ⟪S v, A (S v)⟫_ℂ := by
      rw [inner_conj_symm]; exact hA.isSymmetric (S v) (S v)
    exact RCLike.conj_eq_iff_im.mp hsym

private lemma decreasingRearrangement_comp_equiv {ι κ : Type*} [Finite ι] [Finite κ]
    (e : ι ≃ κ) (r : κ → ℝ) (m : ℕ) :
    decreasingRearrangement (r ∘ e) m = decreasingRearrangement r m := by
  classical
  have h1 : BddAbove (Set.range (r ∘ e)) := (Set.finite_range _).bddAbove
  have h2 : BddAbove (Set.range r) := (Set.finite_range _).bddAbove
  refine le_antisymm (le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_)
    (le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_)
  · rcases lt_or_ge a 0 with ha0 | ha0
    · exact ha0.le.trans (decreasingRearrangement_nonneg m)
    · obtain ⟨s, hs, hsa⟩ := (lt_decreasingRearrangement_iff h1 ha0 m).1 ha
      exact le_decreasingRearrangement h2 (s := s.map e.toEmbedding) (by simp [hs]) fun k hk ↦ by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hk; exact (hsa i hi).le
  · rcases lt_or_ge a 0 with ha0 | ha0
    · exact ha0.le.trans (decreasingRearrangement_nonneg m)
    · obtain ⟨s, hs, hsa⟩ := (lt_decreasingRearrangement_iff h2 ha0 m).1 ha
      exact le_decreasingRearrangement h1 (s := s.map e.symm.toEmbedding) (by simp [hs])
        fun i hi ↦ by obtain ⟨k, hk, rfl⟩ := Finset.mem_map.1 hi; simpa using (hsa k hk).le

private lemma tsum_singularValue_rpow_eq_matrix [CompleteSpace H] {V : Submodule ℂ H}
    {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ V) {L : H →L[ℂ] H}
    (hLV : ∀ v ∈ V, L v ∈ V) (hLV_orth : ∀ y ∈ Vᗮ, L y = 0) {q : ℝ} (hq : 0 < q) :
    ∑' m : ℕ, (L.singularValue m : ℝ≥0∞) ^ q =
      ∑ i : Fin n, ENNReal.ofReal ((subspaceMat b L).toEuclideanLin.singularValues i) ^ q := by
  classical
  let W := (subspaceMat b L).toEuclideanLin
  let U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] V := b.repr.symm
  let finE : Fin n ≃ Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin n))) :=
    finCongr (finrank_euclideanSpace.trans (Fintype.card_fin n)).symm
  let rsb := W.rightSingularBasis.reindex finE.symm; let e : Fin n → H := fun i ↦ (U (rsb i)).1
  have he_ortho : Orthonormal ℂ e :=
    ⟨fun i ↦ by
        dsimp [e, rsb]; rw [Submodule.norm_coe, LinearIsometryEquiv.norm_map,
          OrthonormalBasis.reindex_apply, Equiv.symm_symm]
        exact W.rightSingularBasis.orthonormal.1 (finE i),
      fun i j hij ↦ by
        dsimp [e, rsb]; rw [← Submodule.coe_inner, LinearIsometryEquiv.inner_map_map]
        simp only [OrthonormalBasis.reindex_apply, Equiv.symm_symm]
        exact W.rightSingularBasis.orthonormal.2 (finE.injective.ne hij)⟩
  have hLW (x : EuclideanSpace ℂ (Fin n)) : L (U x).1 = (U (W x)).1 := by
    have hmem : L (U x).1 ∈ V := hLV (U x).1 (U x).2
    have hcoeff : ∀ i : Fin n, b.repr ⟨L (U x).1, hmem⟩ i = (W x).ofLp i := fun i ↦ by
      rw [b.repr_apply_apply]
      have hUx : (U x).1 = ∑ j : Fin n, x.ofLp j • (b j).1 := by
        have h := congrArg Subtype.val (b.sum_repr (U x))
        simpa [U, Submodule.coe_sum, b.repr.apply_symm_apply] using h.symm
      change ⟪(b i).1, L (U x).1⟫_ℂ = ∑ j : Fin n, subspaceMat b L i j * x.ofLp j
      rw [hUx, map_sum, inner_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, inner_smul_right, mul_comm]; rfl
    exact congrArg Subtype.val (b.repr.injective (PiLp.ext fun i ↦ by
      dsimp only [U]; rw [b.repr.apply_symm_apply]; exact hcoeff i) : (⟨L (U x).1, hmem⟩ : V) = _)
  have hrange : Orthonormal ℂ ((↑) : Set.range e → H) :=
    ⟨fun ⟨_, i, rfl⟩ ↦ he_ortho.1 i,
      fun ⟨_, i, rfl⟩ ⟨_, j, rfl⟩ hne ↦ he_ortho.2 fun hij ↦ hne (Subtype.ext (congrArg e hij))⟩
  obtain ⟨B, B_basis, hB_sub, hB_coe⟩ := hrange.exists_hilbertBasis_extension
  let emb : Fin n → B := fun i ↦ ⟨e i, hB_sub ⟨i, rfl⟩⟩
  have hB_emb (i : Fin n) : B_basis (emb i) = e i := by rw [hB_coe]
  have hB_notMem (β : B) (hβ : β ∉ Set.range emb) : L (B_basis β) = 0 := by
    refine hLV_orth (B_basis β) fun v hv ↦ ?_
    have hv_span : (⟨v, hv⟩ : V) ∈ Submodule.span ℂ (Set.range fun i : Fin n ↦ U (rsb i)) :=
      (Set.range_comp U rsb) ▸ (Submodule.eq_top_iff'.mp (rsb.map U).toBasis.span_eq ⟨v, hv⟩)
    have hv_H : v ∈ Submodule.span ℂ (Set.range e) := by
      have hmap := Submodule.mem_map_of_mem (f := V.subtype) hv_span
      rwa [Submodule.map_span, ← Set.range_comp] at hmap
    clear hv_span hv; induction hv_H using Submodule.span_induction with
    | mem x hx =>
        obtain ⟨i, rfl⟩ := hx; rw [← hB_emb i]; exact B_basis.orthonormal.2 fun h ↦ hβ ⟨i, h⟩
    | zero => exact inner_zero_left _
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]
  have hpair : Pairwise fun β₁ β₂ : B ↦ ⟪L (B_basis β₁), L (B_basis β₂)⟫_ℂ = 0 := by
    intro β₁ β₂ hne; by_cases h1 : β₁ ∈ Set.range emb
    · obtain ⟨i, rfl⟩ := h1; by_cases h2 : β₂ ∈ Set.range emb
      · obtain ⟨j, rfl⟩ := h2; rw [hB_emb, hB_emb]; dsimp only [e]
        rw [hLW, hLW, ← Submodule.coe_inner, LinearIsometryEquiv.inner_map_map]
        dsimp only [rsb]; simp only [OrthonormalBasis.reindex_apply, Equiv.symm_symm]
        rw [W.inner_apply_rightSingularBasis (finE i),
          W.rightSingularBasis.orthonormal.2 (finE.injective.ne fun h ↦ hne (congrArg emb h)),
          mul_zero]
      · rw [hB_notMem β₂ h2, inner_zero_right]
    · rw [hB_notMem β₁ h1, inner_zero_left]
  have hbddB : BddAbove (Set.range fun β : B ↦ ‖L (B_basis β)‖) :=
    ⟨‖L‖, by rintro _ ⟨β, rfl⟩; simpa [B_basis.orthonormal.1 β] using L.le_opNorm (B_basis β)⟩
  let e_range : Fin n ≃ Set.range emb := Equiv.ofInjective emb fun i j h ↦
    he_ortho.linearIndependent.injective (congrArg Subtype.val h : (emb i).1 = (emb j).1)
  have hnorm_eq : (fun j : Set.range emb ↦ ‖L (B_basis j.1)‖) =
      (fun i : Fin n ↦ W.singularValues i) ∘ e_range.symm := by
    ext ⟨β, i, rfl⟩; have hsymm : e_range.symm ⟨emb i, ⟨i, rfl⟩⟩ = i := e_range.symm_apply_apply i
    simp only [Function.comp_apply, hsymm, hB_emb, e, hLW, Submodule.norm_coe,
      LinearIsometryEquiv.norm_map, rsb, OrthonormalBasis.reindex_apply, Equiv.symm_symm]
    exact W.norm_apply_rightSingularBasis (finE i)
  have hbddW : BddAbove (Set.range fun i : Fin n ↦ W.singularValues i) :=
    (Set.finite_range _).bddAbove
  have hrearr (m : ℕ) : decreasingRearrangement (fun i : Fin n ↦ W.singularValues i) m =
      if hm : m < n then W.singularValues m else 0 := by
    by_cases hm : m < n
    · simp only [dite_eq_left hm]; refine le_antisymm ?_ ?_
      · exact decreasingRearrangement_le_of_card_le (W.singularValues_nonneg m)
          (s := Finset.univ.filter fun i : Fin n ↦ i.1 < m)
          (by rw [Fin.card_filter_val_lt, min_eq_right hm.le]) fun j hj ↦
            W.singularValues_antitone (not_lt.1 fun hlt ↦
              hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩))
      · exact le_decreasingRearrangement hbddW (s := Finset.univ.filter fun i : Fin n ↦ i.1 < m + 1)
          (by rw [Fin.card_filter_val_lt, min_eq_right hm]) fun j hj ↦
            W.singularValues_antitone (Nat.lt_succ_iff.1 (Finset.mem_filter.1 hj).2)
    · simp only [dite_eq_right hm]
      exact le_antisymm (decreasingRearrangement_le_of_card_le le_rfl (s := Finset.univ)
        (by simpa using Nat.le_of_not_lt hm) fun j hj ↦ (hj (Finset.mem_univ j)).elim)
        (decreasingRearrangement_nonneg m)
  have hsub (m : ℕ) : decreasingRearrangement (fun β : B ↦ ‖L (B_basis β)‖) m =
      decreasingRearrangement (fun j : Set.range emb ↦ ‖L (B_basis j.1)‖) m := by
    rw [← decreasingRearrangement_comp_subtypeVal (S := Set.range emb) _ m]
    intro β hβ
    by_contra hnot
    rw [hB_notMem β hnot, norm_zero] at hβ
    exact lt_irrefl 0 hβ
  simp_rw [← ENNReal.ofReal_coe_nnreal, B_basis.singularValue_eq_decreasingRearrangement hpair,
    hsub, hnorm_eq, decreasingRearrangement_comp_equiv, hrearr]
  rw [tsum_eq_sum (s := Finset.range n) fun m hm ↦ by
      have hmn : ¬ m < n := by simpa using hm
      simp [hmn, ENNReal.zero_rpow_of_pos hq],
    ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [i.2]; rfl

private lemma singularValues_eq_eigenModuli_of_posSemidef {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.PosSemidef) :
    (fun k : Fin n ↦ M.toEuclideanLin.singularValues k) = Matrix.eigenModuli M := by
  ext k; have h1 := Matrix.singularValues_toEuclideanLin_of_posSemidef hM
    (finCongr (Fintype.card_fin n).symm k)
  simp only [finCongr_apply, Fin.val_cast] at h1; rw [h1]
  refine congrFun (Matrix.eigenModuli_eq_of_antitone_of_map_eq M
    (hM.isHermitian.eigenvalues₀ ∘ (finCongr (Fintype.card_fin n)).symm)
    (fun i j hij ↦ hM.isHermitian.eigenvalues₀_antitone hij) ?_).symm k
  have hnn : ∀ i, 0 ≤ hM.isHermitian.eigenvalues₀ i := fun i ↦ by
    have h1 := hM.eigenvalues_nonneg (Fintype.equivOfCardEq (Fintype.card_fin _) i)
    rwa [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply] at h1
  have hmap : Multiset.map (hM.isHermitian.eigenvalues₀ ∘ (finCongr (Fintype.card_fin n)).symm)
      Finset.univ.val = Multiset.map hM.isHermitian.eigenvalues₀ Finset.univ.val := by
    rw [← Multiset.map_map]; exact congrArg (Multiset.map hM.isHermitian.eigenvalues₀)
      (congrArg Finset.val (Finset.map_univ_equiv (finCongr (Fintype.card_fin n)).symm))
  rw [hM.isHermitian.roots_charpoly_eq_eigenvalues₀, Multiset.map_map, hmap]
  exact Multiset.map_congr rfl fun i _ ↦ by simp [Complex.norm_real, Real.norm_of_nonneg (hnn i)]

/-- Weyl's majorant inequality for finite-rank positive operators `A, B : H →L[ℂ] H` and `0 < q`:
`∑_n s_n(B^{1/2} A B^{1/2})^q ≤ ∑_n s_n(A B)^q`. -/
theorem tsum_singularValue_rpow_cfc_sqrt_comp_le [CompleteSpace H] {A B : H →L[ℂ] H}
    (hA_fin : Module.Finite ℂ (LinearMap.range (A : H →ₗ[ℂ] H)))
    (hB_fin : Module.Finite ℂ (LinearMap.range (B : H →ₗ[ℂ] H)))
    (hA : A.IsPositive) (hB : B.IsPositive) {q : ℝ} (hq : 0 < q) :
    ∑' m : ℕ, ((CFC.sqrt B ∘L A ∘L CFC.sqrt B).singularValue m : ℝ≥0∞) ^ q ≤
      ∑' m : ℕ, ((A ∘L B).singularValue m : ℝ≥0∞) ^ q := by
  let V : Submodule ℂ H := LinearMap.range (A : H →ₗ[ℂ] H) ⊔ LinearMap.range (B : H →ₗ[ℂ] H)
  have : FiniteDimensional ℂ V := Submodule.finiteDimensional_sup _ _
  let d := Module.finrank ℂ V; let b' : OrthonormalBasis (Fin d) ℂ V := stdOrthonormalBasis ℂ V
  let finV : Fin d ≃ Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin d))) :=
    finCongr (finrank_euclideanSpace.trans (Fintype.card_fin d)).symm
  have hAV : LinearMap.range (A : H →ₗ[ℂ] H) ≤ V := le_sup_left
  have hBV : LinearMap.range (B : H →ₗ[ℂ] H) ≤ V := le_sup_right
  have hSB_maps : ∀ v ∈ V, CFC.sqrt B v ∈ V :=
    fun v hv ↦ cfc_sqrt_mapsTo_of_finiteDimensional hB hBV hv
  have hA_maps : ∀ v ∈ V, A v ∈ V := fun v _ ↦ hAV (LinearMap.mem_range_self (A : H →ₗ[ℂ] H) v)
  have hB_maps : ∀ v ∈ V, B v ∈ V := fun v _ ↦ hBV (LinearMap.mem_range_self (B : H →ₗ[ℂ] H) v)
  rw [tsum_singularValue_rpow_eq_matrix b'
      (fun v hv ↦ hSB_maps (A (CFC.sqrt B v)) (hA_maps (CFC.sqrt B v) (hSB_maps v hv)))
      (fun y hy ↦ by simp [cfc_sqrt_vanishing_on_orthogonal hB hBV hy]) hq,
    tsum_singularValue_rpow_eq_matrix b' (fun v hv ↦ hA_maps (B v) (hB_maps v hv))
      (fun y hy ↦ by simp [vanishing_on_orthogonal_of_isPositive hB hBV hy]) hq]
  have hmat1 : subspaceMat b' (CFC.sqrt B ∘L A ∘L CFC.sqrt B) =
      subspaceMat b' (CFC.sqrt B) * subspaceMat b' A * subspaceMat b' (CFC.sqrt B) := by
    rw [subspaceMat_comp b' (fun v hv ↦ hA_maps (CFC.sqrt B v) (hSB_maps v hv)),
      subspaceMat_comp b' hSB_maps, Matrix.mul_assoc]
  have hSB_sq : subspaceMat b' (CFC.sqrt B) * subspaceMat b' (CFC.sqrt B) = subspaceMat b' B := by
    rw [← subspaceMat_comp b' hSB_maps, cfc_sqrt_comp_self_of_isPositive hB]
  have hpsd := posSemidef_subspaceMat_sandwich b' hA (cfc_sqrt_isPositive B).isSelfAdjoint
  have hcp : (subspaceMat b' (CFC.sqrt B) * subspaceMat b' A *
      subspaceMat b' (CFC.sqrt B)).charpoly = (subspaceMat b' A * subspaceMat b' B).charpoly := by
    rw [Matrix.mul_assoc, Matrix.charpoly_mul_comm, Matrix.mul_assoc, hSB_sq]
  have heig : Matrix.eigenModuli (subspaceMat b' (CFC.sqrt B ∘L A ∘L CFC.sqrt B)) =
      Matrix.eigenModuli (subspaceMat b' (A ∘L B)) :=
    Matrix.eigenModuli_eq_of_charpoly_eq (by rw [hmat1, subspaceMat_comp b' hB_maps, hcp])
  have hcoe (M : Matrix (Fin d) (Fin d) ℂ) (k : Fin d) :
      M.toEuclideanLin.singularValues ↑k = M.toEuclideanLin.singularValues (finV k) :=
    congrArg M.toEuclideanLin.singularValues (by simp [finV])
  have hsum_ofReal (M : Matrix (Fin d) (Fin d) ℂ) :
      ∑ k : Fin d, ENNReal.ofReal (M.toEuclideanLin.singularValues (finV k)) ^ q =
        ENNReal.ofReal (∑ k : Fin d, (M.toEuclideanLin.singularValues (finV k)) ^ q) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦
      Real.rpow_nonneg (M.toEuclideanLin.singularValues_nonneg _) q]
    exact Finset.sum_congr rfl fun k _ ↦
      ENNReal.ofReal_rpow_of_nonneg (M.toEuclideanLin.singularValues_nonneg _) hq.le
  simp_rw [hcoe]; rw [hsum_ofReal, hsum_ofReal]; refine ENNReal.ofReal_le_ofReal ?_
  have hsv_eig : ∑ k : Fin d,
      ((subspaceMat b' (CFC.sqrt B ∘L A ∘L CFC.sqrt B)).toEuclideanLin.singularValues
        (finV k)) ^ q =
        ∑ k : Fin d, (Matrix.eigenModuli (subspaceMat b' (A ∘L B)) k) ^ q :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [← hcoe, congrFun (singularValues_eq_eigenModuli_of_posSemidef hpsd) k, congrFun heig k]
  rw [hsv_eig]
  refine (Matrix.sum_eigenModuli_rpow_le_sum_singularValues_rpow le_rfl
    (subspaceMat b' (A ∘L B)) hq).trans_eq ?_
  exact Finset.sum_congr rfl fun k _ ↦ by congr 2

/-- For finite-rank positive operators `A, B : H →L[ℂ] H` and `2 ≤ p`,
`‖A^{1/2} B^{1/2}‖_{S_p}^2 ≤ ‖A B‖_{S_{p/2}}`. -/
theorem schatten_cfc_sqrt_comp_sq_le [CompleteSpace H] {A B : H →L[ℂ] H}
    (hA_fin : Module.Finite ℂ (LinearMap.range (A : H →ₗ[ℂ] H)))
    (hB_fin : Module.Finite ℂ (LinearMap.range (B : H →ₗ[ℂ] H)))
    (hA : A.IsPositive) (hB : B.IsPositive) {p : ℝ} (hp : 2 ≤ p) :
    ((TauCeti.OperatorIdealFamily.schatten ℂ p (by linarith)).gauge
        (CFC.sqrt A ∘L CFC.sqrt B)).toReal ^ 2 ≤
      ((TauCeti.OperatorIdealFamily.schatten ℂ (p / 2) (by linarith)).gauge (A ∘L B)).toReal := by
  have hp2 : 1 ≤ p / 2 := by linarith
  have hgauge_le : (TauCeti.OperatorIdealFamily.schatten ℂ p (by linarith)).gauge
      (CFC.sqrt A ∘L CFC.sqrt B) ^ 2 ≤
        (TauCeti.OperatorIdealFamily.schatten ℂ (p / 2) hp2).gauge (A ∘L B) := by
    rw [gauge_schatten_cfc_sqrt_comp_sq hA hp,
      TauCeti.OperatorIdealFamily.gauge_schatten, TauCeti.OperatorIdealFamily.gauge_schatten]
    exact ENNReal.rpow_le_rpow
      (tsum_singularValue_rpow_cfc_sqrt_comp_le hA_fin hB_fin hA hB (by linarith)) (by positivity)
  have hAB_fin : Module.Finite ℂ (LinearMap.range ((A ∘L B : H →L[ℂ] H) : H →ₗ[ℂ] H)) := by
    rw [Module.Finite.iff_fg, ← LinearMap.hasFiniteRange_iff_range]
    exact hasFiniteRange_lm_comp (A : H →ₗ[ℂ] H) (Module.Finite.iff_fg.mp hB_fin)
  have hAB_lt : (TauCeti.OperatorIdealFamily.schatten ℂ (p / 2) hp2).gauge (A ∘L B) < ∞ := by
    have hlt := TauCeti.OperatorGauge.mem_finiteSubmodule.mp
      (TauCeti.mem_schatten_of_finiteRank (p / 2) hp2 hAB_fin)
    rwa [TauCeti.OperatorIdealFamily.operatorGauge_apply] at hlt
  rw [← ENNReal.toReal_pow]; exact ENNReal.toReal_mono hAB_lt.ne hgauge_le

/-- Blockwise `S_p` bound `‖T_i^{1/2} T_j^{1/2}‖_{S_p} ≤ α_{ij} ‖T_i‖_{S_p}^{1/2} ‖T_j‖_{S_p}^{1/2}`
for finite-rank positive families satisfying `IsCarberyOrthogonal`. -/
theorem toReal_gauge_cfc_sqrt_comp_le [CompleteSpace H] {ι : Type*} {p : ℝ} (hp : 2 ≤ p)
    {T : ι → TauCeti.SchattenEnd ℂ H p (by linarith)}
    (hfin : ∀ j, Module.Finite ℂ (LinearMap.range ((T j).toContinuousLinearMap : H →ₗ[ℂ] H)))
    (hpos : ∀ j, (T j).toContinuousLinearMap.IsPositive)
    {α : Matrix ι ι ℝ} (hα : IsCarberyOrthogonal hp T α) (i j : ι) :
    ((TauCeti.OperatorIdealFamily.schatten ℂ p (by linarith)).gauge
        (CFC.sqrt (T i).toContinuousLinearMap ∘L CFC.sqrt (T j).toContinuousLinearMap)).toReal ≤
      α i j * Real.sqrt ‖T i‖ * Real.sqrt ‖T j‖ := by
  have hadj_j : (T j).adjoint.toContinuousLinearMap = (T j).toContinuousLinearMap := by
    rw [TauCeti.SchattenSpace.toContinuousLinearMap_adjoint]
    exact (hpos j).isSelfAdjoint.adjoint_eq
  have hsq : sNorm p (by linarith)
      (CFC.sqrt (T i).toContinuousLinearMap ∘L CFC.sqrt (T j).toContinuousLinearMap) ^ 2 ≤
      (α i j * Real.sqrt ‖T i‖ * Real.sqrt ‖T j‖) ^ 2 := by
    calc _ ≤ sNorm (p / 2) (by linarith)
            ((T i).toContinuousLinearMap ∘L (T j).toContinuousLinearMap) :=
          schatten_cfc_sqrt_comp_sq_le (hfin i) (hfin j) (hpos i) (hpos j) hp
      _ = ‖compSchattenHalf hp (T i) (T j).adjoint‖ := by
          rw [norm_compSchattenHalf_eq_toReal_gauge, hadj_j]; rfl
      _ ≤ α i j ^ 2 * ‖T i‖ * ‖T j‖ := hα.norm_comp_adjoint_le i j
      _ = (α i j * Real.sqrt ‖T i‖ * Real.sqrt ‖T j‖) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (norm_nonneg _), Real.sq_sqrt (norm_nonneg _)]
  have hrhs_nn : 0 ≤ α i j * Real.sqrt ‖T i‖ * Real.sqrt ‖T j‖ :=
    mul_nonneg (mul_nonneg (hα.nonneg i j) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  change sNorm p (by linarith) _ ≤ _
  calc _ = Real.sqrt (sNorm p (by linarith) _ ^ 2) := (Real.sqrt_sq ENNReal.toReal_nonneg).symm
    _ ≤ Real.sqrt ((α i j * Real.sqrt ‖T i‖ * Real.sqrt ‖T j‖) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = α i j * Real.sqrt ‖T i‖ * Real.sqrt ‖T j‖ := Real.sqrt_sq hrhs_nn

end WeylMajorant

/-! ### Section 2: Analytic Block Family and Hadamard Three-Lines Interpolation -/

section AnalyticBlockFamily

private lemma hasFiniteRange_clm_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (c : ℂ) {T : E →L[ℂ] E} (hT : (T : E →ₗ[ℂ] E).HasFiniteRange) :
    ((c • T : E →L[ℂ] E) : E →ₗ[ℂ] E).HasFiniteRange := by
  rw [ContinuousLinearMap.toLinearMap_smul]; exact hT.smul c

private lemma hasFiniteRange_clm_sum {κ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (s : Finset κ) (f : κ → E →L[ℂ] E)
    (hf : ∀ i ∈ s, ((f i : E →L[ℂ] E) : E →ₗ[ℂ] E).HasFiniteRange) :
    (((∑ i ∈ s, f i : E →L[ℂ] E) : E →ₗ[ℂ] E)).HasFiniteRange := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [LinearMap.HasFiniteRange.zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ContinuousLinearMap.toLinearMap_add]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma hasFiniteRange_clm_comp {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁]
    [InnerProductSpace ℂ E₁] [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂]
    [NormedAddCommGroup E₃] [InnerProductSpace ℂ E₃]
    (A : E₂ →L[ℂ] E₃) {B : E₁ →L[ℂ] E₂} (hB : (B : E₁ →ₗ[ℂ] E₂).HasFiniteRange) :
    ((A ∘L B : E₁ →L[ℂ] E₃) : E₁ →ₗ[ℂ] E₃).HasFiniteRange :=
  hasFiniteRange_lm_comp (A : E₂ →ₗ[ℂ] E₃) hB

private lemma isSchatten_of_hasFiniteRange {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (p : ℝ) (hp : 1 ≤ p) {T : E →L[ℂ] E}
    (hT : (T : E →ₗ[ℂ] E).HasFiniteRange) : TauCeti.IsSchatten p hp T :=
  TauCeti.mem_schatten_of_finiteRank p hp
    (Module.Finite.iff_fg.mpr (LinearMap.hasFiniteRange_iff_range.mp hT))

section BlockSvd
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma hasFiniteRange_blockGram_entry {A : H →L[ℂ] H} (B : H →L[ℂ] H)
    (hA_fin : Module.Finite ℂ (LinearMap.range (A : H →ₗ[ℂ] H))) (hA : A.IsPositive) :
    ((CFC.sqrt A ∘L CFC.sqrt B : H →L[ℂ] H) : H →ₗ[ℂ] H).HasFiniteRange :=
  hasFiniteRange_lm_comp_right (hasFiniteRange_cfc_sqrt hA_fin hA)
    ((CFC.sqrt B : H →L[ℂ] H) : H →ₗ[ℂ] H)

private theorem blockSvdEx {A : H →L[ℂ] H} (B : H →L[ℂ] H)
    (hA_fin : Module.Finite ℂ (LinearMap.range (A : H →ₗ[ℂ] H))) (hA : A.IsPositive) :
    ∃ (r : ℕ) (b u : Fin r → H) (s : Fin r → ℝ), Orthonormal ℂ b ∧ Orthonormal ℂ u ∧
      (∀ k, 0 < s k) ∧ CFC.sqrt A ∘L CFC.sqrt B = ∑ k, (s k : ℂ) • rankOne ℂ (u k) (b k) :=
  TauCeti.exists_fin_svd_of_hasFiniteRange (hasFiniteRange_blockGram_entry B hA_fin hA)

private def blockSvdR {A : H →L[ℂ] H} (B : H →L[ℂ] H)
    (hA_fin : Module.Finite ℂ (LinearMap.range (A : H →ₗ[ℂ] H))) (hA : A.IsPositive) : ℕ :=
  (blockSvdEx B hA_fin hA).choose

private def blockSvdRight {A : H →L[ℂ] H} (B : H →L[ℂ] H)
    (hA_fin : Module.Finite ℂ (LinearMap.range (A : H →ₗ[ℂ] H))) (hA : A.IsPositive) :
    Fin (blockSvdR B hA_fin hA) → H := (blockSvdEx B hA_fin hA).choose_spec.choose

private def blockSvdLeft {A : H →L[ℂ] H} (B : H →L[ℂ] H)
    (hA_fin : Module.Finite ℂ (LinearMap.range (A : H →ₗ[ℂ] H))) (hA : A.IsPositive) :
    Fin (blockSvdR B hA_fin hA) → H := (blockSvdEx B hA_fin hA).choose_spec.choose_spec.choose

private def blockSvdVal {A : H →L[ℂ] H} (B : H →L[ℂ] H)
    (hA_fin : Module.Finite ℂ (LinearMap.range (A : H →ₗ[ℂ] H))) (hA : A.IsPositive) :
    Fin (blockSvdR B hA_fin hA) → ℝ :=
  (blockSvdEx B hA_fin hA).choose_spec.choose_spec.choose_spec.choose

private lemma blockSvd_spec {A : H →L[ℂ] H} (B : H →L[ℂ] H)
    (hA_fin : Module.Finite ℂ (LinearMap.range (A : H →ₗ[ℂ] H))) (hA : A.IsPositive) :
    Orthonormal ℂ (blockSvdRight B hA_fin hA) ∧ Orthonormal ℂ (blockSvdLeft B hA_fin hA) ∧
      (∀ k, 0 < blockSvdVal B hA_fin hA k) ∧
      CFC.sqrt A ∘L CFC.sqrt B = ∑ k, (blockSvdVal B hA_fin hA k : ℂ) •
        rankOne ℂ (blockSvdLeft B hA_fin hA k) (blockSvdRight B hA_fin hA k) :=
  (blockSvdEx B hA_fin hA).choose_spec.choose_spec.choose_spec.choose_spec

private def blockSvdFamily {A : H →L[ℂ] H} (B : H →L[ℂ] H)
    (hA_fin : Module.Finite ℂ (LinearMap.range (A : H →ₗ[ℂ] H))) (hA : A.IsPositive)
    (p : ℝ) : ℂ → (H →L[ℂ] H) :=
  TauCeti.svdAnalyticFamily (blockSvdRight B hA_fin hA) (blockSvdLeft B hA_fin hA)
    (blockSvdVal B hA_fin hA) 2 0 p

end BlockSvd

private def interpScalar {p : ℝ} (a : ℝ) (z : ℂ) : ℂ :=
  let θ : ℝ := 1 - 2 / p
  Complex.exp ((Real.log a : ℂ) * (((p.conjExponent / 2 - p / 2 : ℝ) : ℂ) *
    (((θ : ℂ) - z) / (θ : ℂ))))

private lemma differentiable_interpScalar {p : ℝ} (a : ℝ) :
    Differentiable ℂ (interpScalar (p := p) a) := by
  unfold interpScalar
  exact Complex.differentiable_exp.comp ((differentiable_const _).mul
    ((differentiable_const _).mul (((differentiable_const _).sub differentiable_id).div_const _)))

private lemma norm_interpScalar_re_zero {p : ℝ} (hp : 2 < p) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ‖interpScalar (p := p) a (Complex.I * t)‖ = a ^ (p.conjExponent / 2 - p / 2) := by
  have hθ : (1 - 2 / p : ℝ) ≠ 0 := by
    have : 2 / p < 1 := (div_lt_one (by linarith)).mpr hp; linarith
  dsimp only [interpScalar]
  rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.div_ofReal_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  simp only [zero_mul, one_mul, sub_self, sub_zero]
  rw [div_self hθ, mul_one]; exact (Real.rpow_def_of_pos ha _).symm

private lemma norm_interpScalar_re_one {p : ℝ} (hp : 2 < p) {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ‖interpScalar (p := p) a (1 + Complex.I * t)‖ = a ^ p.conjExponent := by
  have hconj : p.HolderConjugate p.conjExponent := Real.HolderConjugate.conjExponent (by linarith)
  have hθ : (1 - 2 / p : ℝ) ≠ 0 := by
    have : 2 / p < 1 := (div_lt_one (by linarith)).mpr hp; linarith
  have hexp : (p.conjExponent / 2 - p / 2) * ((1 - 2 / p - 1) / (1 - 2 / p)) = p.conjExponent := by
    have hinv : 1 / p + 1 / p.conjExponent = 1 := by
      simpa only [one_div] using hconj.inv_add_inv_eq_one
    have hp0 : p ≠ 0 := by linarith
    have hp'0 : p.conjExponent ≠ 0 := hconj.symm.ne_zero
    have hrel : p - p.conjExponent = p.conjExponent * (p - 2) := by
      field_simp [hp0, hp'0] at hinv; linarith
    calc (p.conjExponent / 2 - p / 2) * ((1 - 2 / p - 1) / (1 - 2 / p))
        = (p - p.conjExponent) / (p - 2) := by field_simp [hp0, hθ]; ring
      _ = p.conjExponent := by rw [hrel, mul_div_cancel_right₀ _ (by linarith : p - 2 ≠ 0)]
  dsimp only [interpScalar]
  rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.div_ofReal_re, Complex.sub_re, Complex.ofReal_re, Complex.add_re, Complex.one_re,
    Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  simp only [zero_mul, one_mul, sub_self, add_zero]
  rw [hexp]; exact (Real.rpow_def_of_pos ha _).symm

private lemma exp_affine_norm_le_strip {a b₀ b₁ : ℝ} {z : ℂ}
    (hz : z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1) :
    ‖Complex.exp ((a : ℂ) * ((1 - z) * (b₀ : ℂ) + z * (b₁ : ℂ)))‖ ≤
      Real.exp (max (a * b₀) (a * b₁)) := by
  rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
  have hre : ((a : ℂ) * ((1 - z) * (b₀ : ℂ) + z * (b₁ : ℂ))).re =
      (a * b₀) * (1 - z.re) + (a * b₁) * z.re := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.add_re, Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.one_re]; ring
  rw [hre]
  nlinarith [mul_le_mul_of_nonneg_right (le_max_left (a * b₀) (a * b₁)) (sub_nonneg.2 hz.2),
    mul_le_mul_of_nonneg_right (le_max_right (a * b₀) (a * b₁)) hz.1]

private lemma adjoint_rankOne_comp_operatorTrace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (u b : E) (Y : E →L[ℂ] E) :
    ((rankOne ℂ u b)† ∘L Y).operatorTrace = ⟪u, Y b⟫_ℂ := by
  have hadj : (rankOne ℂ u b)† = rankOne ℂ b u := by
    refine ContinuousLinearMap.ext fun x ↦ ?_; refine ext_inner_left ℂ fun y ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    simp only [rankOne_apply, inner_smul_left, ← inner_conj_symm y,
      ← inner_conj_symm u, Complex.conj_conj, ← map_mul, mul_comm]
  have hcomp : rankOne ℂ b u ∘L Y = rankOne ℂ b (ContinuousLinearMap.adjoint Y u) := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp [rankOne_apply, ContinuousLinearMap.adjoint_inner_left]
  rw [hadj, hcomp, ContinuousLinearMap.operatorTrace_rankOne,
    ContinuousLinearMap.adjoint_inner_left]

section InterpFamily
variable {ι H : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Analytic block operator family `F(z)` on `PiLp 2 (fun _ : ι ↦ H)` for `2 < p`, whose
`(i, j)`-block is `α_{ij}^{φ(z)} U_{ij} |X_{ij}|^{ψ(z)}` when `α_{ij} > 0` and `0` otherwise. -/
def blockInterpFamily {p : ℝ} (_hp : 2 < p) (T : ι → TauCeti.SchattenEnd ℂ H p (by linarith))
    (hfin : ∀ j, Module.Finite ℂ (LinearMap.range ((T j).toContinuousLinearMap : H →ₗ[ℂ] H)))
    (hpos : ∀ j, (T j).toContinuousLinearMap.IsPositive) (α : Matrix ι ι ℝ) (z : ℂ) :
    PiLp 2 (fun _ : ι ↦ H) →L[ℂ] PiLp 2 (fun _ : ι ↦ H) :=
  ∑ i : ι, ∑ j : ι, if 0 < α i j then blockLift i j (interpScalar (p := p) (α i j) z •
    blockSvdFamily (T j).toContinuousLinearMap (hfin i) (hpos i) p z) else 0

/-- The block interpolation family `blockInterpFamily` is entire on `ℂ`. -/
theorem differentiable_blockInterpFamily {p : ℝ} (hp : 2 < p)
    (T : ι → TauCeti.SchattenEnd ℂ H p (by linarith))
    (hfin : ∀ j, Module.Finite ℂ (LinearMap.range ((T j).toContinuousLinearMap : H →ₗ[ℂ] H)))
    (hpos : ∀ j, (T j).toContinuousLinearMap.IsPositive) (α : Matrix ι ι ℝ) :
    Differentiable ℂ (blockInterpFamily hp T hfin hpos α) := by
  refine Differentiable.fun_sum fun i _ ↦ Differentiable.fun_sum fun j _ ↦ ?_
  by_cases hα : 0 < α i j
  · simp only [hα, ↓reduceIte, blockLift_def]
    have hc := differentiable_interpScalar (p := p) (α i j)
    have hf := TauCeti.differentiable_svdAnalyticFamily
      (blockSvdRight (T j).toContinuousLinearMap (hfin i) (hpos i))
      (blockSvdLeft (T j).toContinuousLinearMap (hfin i) (hpos i))
      (blockSvdVal (T j).toContinuousLinearMap (hfin i) (hpos i)) 2 0 p
    have hprod : Differentiable ℂ (fun z ↦ interpScalar (p := p) (α i j) z •
        blockSvdFamily (T j).toContinuousLinearMap (hfin i) (hpos i) p z) :=
      fun z ↦ (hc z).smul (hf z)
    let L₁ := ContinuousLinearMap.compL ℂ H H (PiLp 2 (fun _ : ι ↦ H)) (piLpSingleL ι H i)
    let L₂ := (ContinuousLinearMap.compL ℂ (PiLp 2 (fun _ : ι ↦ H)) H
      (PiLp 2 (fun _ : ι ↦ H))).flip (PiLp.proj (𝕜 := ℂ) 2 (fun _ : ι ↦ H) j)
    exact L₂.differentiable.comp (L₁.differentiable.comp hprod)
  · simp only [hα, ↓reduceIte]; exact differentiable_const 0

/-- At `z = θ = 1 - 2 / p`, `blockInterpFamily` equals
`blockGramOp (fun j ↦ (T j).toContinuousLinearMap)`. -/
theorem blockInterpFamily_at_theta {p : ℝ} (hp : 2 < p)
    (T : ι → TauCeti.SchattenEnd ℂ H p (by linarith))
    (hfin : ∀ j, Module.Finite ℂ (LinearMap.range ((T j).toContinuousLinearMap : H →ₗ[ℂ] H)))
    (hpos : ∀ j, (T j).toContinuousLinearMap.IsPositive)
    {α : Matrix ι ι ℝ} (hα : IsCarberyOrthogonal (by linarith) T α) :
    blockInterpFamily hp T hfin hpos α ((1 - 2 / p : ℝ) : ℂ) =
      blockGramOp (fun j ↦ (T j).toContinuousLinearMap) := by
  rw [eq_sum_blockLift_piLpEntry (blockGramOp (fun j ↦ (T j).toContinuousLinearMap))]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [piLpEntry_blockGramOp]; by_cases hij : 0 < α i j
  · simp only [hij, ↓reduceIte]; congr 1
    have hphi : interpScalar (p := p) (α i j) ((1 - 2 / p : ℝ) : ℂ) = 1 := by
      unfold interpScalar; simp
    have hθ : 1 / p = (1 - (1 - 2 / p)) / 2 + (1 - 2 / p) / 0 := by
      simp only [div_zero, add_zero, sub_sub_cancel]; ring
    have hsv := blockSvd_spec (T j).toContinuousLinearMap (hfin i) (hpos i)
    dsimp only [blockSvdFamily]
    rw [hphi, one_smul, TauCeti.svdAnalyticFamily_at_theta _ _ hsv.2.2.1 (by linarith) hθ,
      ← hsv.2.2.2]
  · simp only [hij, ↓reduceIte]
    have hle := toReal_gauge_cfc_sqrt_comp_le (by linarith) hfin hpos hα i j
    rw [le_antisymm (not_lt.mp hij) (hα.nonneg i j), zero_mul, zero_mul] at hle
    have hlt := TauCeti.OperatorGauge.mem_finiteSubmodule.mp
      (isSchatten_of_hasFiniteRange p (by linarith)
        (hasFiniteRange_blockGram_entry (T j).toContinuousLinearMap (hfin i) (hpos i)))
    rw [TauCeti.OperatorIdealFamily.operatorGauge_apply] at hlt
    have hgauge0 : (TauCeti.OperatorIdealFamily.schatten ℂ p (by linarith)).gauge
        (CFC.sqrt (T i).toContinuousLinearMap ∘L CFC.sqrt (T j).toContinuousLinearMap) = 0 :=
      ((ENNReal.toReal_eq_zero_iff _).mp (le_antisymm hle ENNReal.toReal_nonneg)).resolve_right
        hlt.ne
    have hX0 : CFC.sqrt (T i).toContinuousLinearMap ∘L CFC.sqrt (T j).toContinuousLinearMap = 0 :=
      eNorm_eq_zero.mp (le_antisymm
        (((TauCeti.OperatorIdealFamily.schatten ℂ p (by linarith)).enorm_le_gauge _).trans_eq
          hgauge0) bot_le)
    rw [hX0]; refine ContinuousLinearMap.ext fun w ↦ PiLp.ext fun k ↦ ?_
    simp [blockLift_apply, PiLp.single_apply]

private lemma piLpEntry_blockInterpFamily {p : ℝ} (hp : 2 < p)
    (T : ι → TauCeti.SchattenEnd ℂ H p (by linarith))
    (hfin : ∀ j, Module.Finite ℂ (LinearMap.range ((T j).toContinuousLinearMap : H →ₗ[ℂ] H)))
    (hpos : ∀ j, (T j).toContinuousLinearMap.IsPositive) (α : Matrix ι ι ℝ) (z : ℂ) (i j : ι) :
    (blockInterpFamily hp T hfin hpos α z).piLpEntry i j =
      if 0 < α i j then interpScalar (p := p) (α i j) z •
        blockSvdFamily (T j).toContinuousLinearMap (hfin i) (hpos i) p z else 0 := by
  ext h; simp only [blockInterpFamily, ContinuousLinearMap.piLpEntry_apply, FunLike.coe_sum,
    Finset.sum_apply, WithLp.ofLp_sum]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · by_cases hij : 0 < α i j <;> simp [hij]
    · intro j' _ hj'j; by_cases hij' : 0 < α i j' <;> simp [hij', hj'j]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  · intro i' _ hi'i
    exact Finset.sum_eq_zero fun j' _ ↦ by by_cases hi'j' : 0 < α i' j' <;> simp [hi'j', hi'i.symm]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma hasFiniteRange_blockInterpFamily {p : ℝ} (hp : 2 < p)
    (T : ι → TauCeti.SchattenEnd ℂ H p (by linarith))
    (hfin : ∀ j, Module.Finite ℂ (LinearMap.range ((T j).toContinuousLinearMap : H →ₗ[ℂ] H)))
    (hpos : ∀ j, (T j).toContinuousLinearMap.IsPositive) (α : Matrix ι ι ℝ) (z : ℂ) :
    ((blockInterpFamily hp T hfin hpos α z :
      PiLp 2 (fun _ : ι ↦ H) →L[ℂ] PiLp 2 (fun _ : ι ↦ H)) :
      PiLp 2 (fun _ : ι ↦ H) →ₗ[ℂ] PiLp 2 (fun _ : ι ↦ H)).HasFiniteRange := by
  refine hasFiniteRange_clm_sum Finset.univ _ fun i _ ↦
    hasFiniteRange_clm_sum Finset.univ _ fun j _ ↦ ?_
  by_cases hij : 0 < α i j
  · simp only [hij, ↓reduceIte, blockLift_def, blockSvdFamily, TauCeti.svdAnalyticFamily_def]
    exact hasFiniteRange_lm_comp_right (hasFiniteRange_clm_comp (piLpSingleL ι H i)
      (hasFiniteRange_clm_smul _ (hasFiniteRange_clm_sum Finset.univ _ fun m _ ↦
        hasFiniteRange_clm_smul _ (TauCeti.hasFiniteRange_rankOne _ _))))
      (PiLp.proj (𝕜 := ℂ) 2 (fun _ : ι ↦ H) j : PiLp 2 (fun _ : ι ↦ H) →ₗ[ℂ] H)
  · simp only [hij, ↓reduceIte]; exact LinearMap.HasFiniteRange.zero

open scoped Matrix.Norms.L2Operator in
/-- Left boundary `S_2` bound on `Re z = 0`:
`‖F(i t)‖_{S_2} ≤ √(‖(α_{ij}^{p'})‖_2 * ∑_j ‖T_j‖_{S_p}^p)`. -/
theorem toReal_gauge_schatten_two_blockInterpFamily_re_zero_le {p : ℝ} (hp : 2 < p)
    (T : ι → TauCeti.SchattenEnd ℂ H p (by linarith))
    (hfin : ∀ j, Module.Finite ℂ (LinearMap.range ((T j).toContinuousLinearMap : H →ₗ[ℂ] H)))
    (hpos : ∀ j, (T j).toContinuousLinearMap.IsPositive)
    {α : Matrix ι ι ℝ} (hα : IsCarberyOrthogonal (by linarith) T α) (t : ℝ) :
    ((TauCeti.OperatorIdealFamily.schatten ℂ 2 one_le_two).gauge
        (blockInterpFamily hp T hfin hpos α (Complex.I * t))).toReal ≤
      Real.sqrt (‖alphaPowMatrix α p.conjExponent‖ * ∑ j, ‖T j‖ ^ p) := by
  have hmem : ∀ i j, TauCeti.IsSchatten 2 one_le_two
      ((blockInterpFamily hp T hfin hpos α (Complex.I * t)).piLpEntry i j) := fun i j ↦ by
    rw [piLpEntry_blockInterpFamily]; by_cases hij : 0 < α i j
    · simp only [hij, ↓reduceIte, blockSvdFamily, TauCeti.svdAnalyticFamily_def]
      exact isSchatten_of_hasFiniteRange 2 one_le_two
        (hasFiniteRange_clm_smul _ (hasFiniteRange_clm_sum Finset.univ _ fun k _ ↦
          hasFiniteRange_clm_smul _ (TauCeti.hasFiniteRange_rankOne _ _)))
    · simp [hij]
  have hentry : ∀ i j,
      sNorm 2 one_le_two ((blockInterpFamily hp T hfin hpos α (Complex.I * t)).piLpEntry i j) ^ 2 ≤
        alphaPowMatrix α p.conjExponent i j * (‖T i‖ ^ (p / 2)) * (‖T j‖ ^ (p / 2)) := by
    intro i j; rw [piLpEntry_blockInterpFamily]; split_ifs with hij
    · dsimp only [sNorm, blockSvdFamily]
      have hsv := blockSvd_spec (T j).toContinuousLinearMap (hfin i) (hpos i)
      have hgauge_svd := TauCeti.gauge_schatten_svdAnalyticFamily_re_zero
        (a₁ := 0) (a := p) (z := Complex.I * (t : ℂ)) hsv.1 hsv.2.1 hsv.2.2.1 one_le_two
        (by linarith) (by rw [Complex.mul_re]; simp)
      rw [← hsv.2.2.2] at hgauge_svd
      rw [← TauCeti.OperatorIdealFamily.operatorGauge_apply, TauCeti.OperatorGauge.map_smul,
        TauCeti.OperatorIdealFamily.operatorGauge_apply, hgauge_svd, ENNReal.toReal_mul,
        toReal_eNorm, norm_interpScalar_re_zero hp hij t, ← ENNReal.toReal_rpow]
      have hX_pow : sNorm p (by linarith)
          (CFC.sqrt (T i).toContinuousLinearMap ∘L CFC.sqrt (T j).toContinuousLinearMap) ^ (p / 2) ≤
          α i j ^ (p / 2) * ‖T i‖ ^ (p / 4) * ‖T j‖ ^ (p / 4) := by
        calc _ ≤ (α i j * Real.sqrt ‖T i‖ * Real.sqrt ‖T j‖) ^ (p / 2) :=
              Real.rpow_le_rpow ENNReal.toReal_nonneg
                (toReal_gauge_cfc_sqrt_comp_le (by linarith) hfin hpos hα i j) (by positivity)
          _ = α i j ^ (p / 2) * ‖T i‖ ^ (p / 4) * ‖T j‖ ^ (p / 4) := by
              rw [Real.mul_rpow (mul_nonneg hij.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _),
                Real.mul_rpow hij.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
                ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
                show (1 / 2 : ℝ) * (p / 2) = p / 4 by ring]
      have hprod_le : α i j ^ (p.conjExponent / 2 - p / 2) * sNorm p (by linarith)
          (CFC.sqrt (T i).toContinuousLinearMap ∘L CFC.sqrt (T j).toContinuousLinearMap) ^ (p / 2) ≤
          α i j ^ (p.conjExponent / 2) * ‖T i‖ ^ (p / 4) * ‖T j‖ ^ (p / 4) := by
        calc _ ≤ α i j ^ (p.conjExponent / 2 - p / 2) *
              (α i j ^ (p / 2) * ‖T i‖ ^ (p / 4) * ‖T j‖ ^ (p / 4)) :=
            mul_le_mul_of_nonneg_left hX_pow (Real.rpow_nonneg hij.le _)
          _ = α i j ^ (p.conjExponent / 2) * ‖T i‖ ^ (p / 4) * ‖T j‖ ^ (p / 4) := by
              rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add hij, sub_add_cancel]
      have hpow_eq : (α i j ^ (p.conjExponent / 2)) ^ (2 : ℕ) *
          (‖T i‖ ^ (p / 4)) ^ (2 : ℕ) * (‖T j‖ ^ (p / 4)) ^ (2 : ℕ) =
          alphaPowMatrix α p.conjExponent i j * ‖T i‖ ^ (p / 2) * ‖T j‖ ^ (p / 2) := by
        rw [← Real.rpow_natCast (α i j ^ _), ← Real.rpow_mul hij.le,
          ← Real.rpow_natCast (‖T i‖ ^ _), ← Real.rpow_mul (norm_nonneg _),
          ← Real.rpow_natCast (‖T j‖ ^ _), ← Real.rpow_mul (norm_nonneg _), alphaPowMatrix_apply]
        refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_ <;> (congr 1; ring)
      exact (pow_le_pow_left₀
        (mul_nonneg (Real.rpow_nonneg hij.le _) (Real.rpow_nonneg ENNReal.toReal_nonneg _))
        hprod_le 2).trans_eq (by rw [mul_pow, mul_pow]; exact hpow_eq)
    · dsimp only [sNorm]
      rw [← TauCeti.OperatorIdealFamily.operatorGauge_apply, TauCeti.OperatorGauge.map_zero,
        ENNReal.toReal_zero]; norm_num
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (hα.nonneg i j) _)
        (Real.rpow_nonneg (norm_nonneg _) _)) (Real.rpow_nonneg (norm_nonneg _) _)
  have hsq : sNorm 2 one_le_two (blockInterpFamily hp T hfin hpos α (Complex.I * t)) ^ 2 ≤
      ‖alphaPowMatrix α p.conjExponent‖ * ∑ j, ‖T j‖ ^ p := by
    change ((TauCeti.OperatorIdealFamily.schatten ℂ 2 one_le_two).gauge _).toReal ^ 2 ≤ _
    rw [toReal_gauge_schatten_two_sq_piLp hmem]
    refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j).trans ?_
    refine (sum_mul_le_l2_opNorm_mul_sum_sq (alphaPowMatrix α p.conjExponent)
      (fun j ↦ ‖T j‖ ^ (p / 2))).trans_eq ?_
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring
  change sNorm 2 one_le_two _ ≤ _
  calc _ = Real.sqrt (sNorm 2 one_le_two _ ^ 2) := (Real.sqrt_sq ENNReal.toReal_nonneg).symm
    _ ≤ Real.sqrt (‖alphaPowMatrix α p.conjExponent‖ * ∑ j, ‖T j‖ ^ p) := Real.sqrt_le_sqrt hsq

open scoped Matrix.Norms.L2Operator in
/-- Right boundary operator-norm bound on `Re z = 1`:
`‖F(1 + i t)‖ ≤ ‖(α_{ij}^{p'})‖_2`. -/
theorem norm_blockInterpFamily_re_one_le {p : ℝ} (hp : 2 < p)
    (T : ι → TauCeti.SchattenEnd ℂ H p (by linarith))
    (hfin : ∀ j, Module.Finite ℂ (LinearMap.range ((T j).toContinuousLinearMap : H →ₗ[ℂ] H)))
    (hpos : ∀ j, (T j).toContinuousLinearMap.IsPositive)
    {α : Matrix ι ι ℝ} (hα : IsCarberyOrthogonal (by linarith) T α) (t : ℝ) :
    ‖blockInterpFamily hp T hfin hpos α (1 + Complex.I * t)‖ ≤
      ‖alphaPowMatrix α p.conjExponent‖ := by
  refine opNorm_piLp_le_of_piLpEntry_le _ (alphaPowMatrix α p.conjExponent) fun i j ↦ ?_
  rw [piLpEntry_blockInterpFamily]; by_cases hij : 0 < α i j
  · simp only [hij, ↓reduceIte, norm_smul, norm_interpScalar_re_one hp hij t, alphaPowMatrix_apply]
    have hsv := blockSvd_spec (T j).toContinuousLinearMap (hfin i) (hpos i)
    have hsvd_le :
        ‖blockSvdFamily (T j).toContinuousLinearMap (hfin i) (hpos i) p
          (1 + Complex.I * t)‖ ≤ 1 := by
      rw [blockSvdFamily, TauCeti.svdAnalyticFamily_def]
      refine TauCeti.norm_sum_rankOne_orthonormal_le hsv.1 hsv.2.1 zero_le_one fun k ↦ ?_
      rw [Complex.norm_exp, ← Real.exp_zero]; refine Real.exp_le_exp.mpr ?_
      have hre : ((Real.log (blockSvdVal (T j).toContinuousLinearMap (hfin i) (hpos i) k) : ℂ) *
          (p : ℂ) * ((1 - (1 + Complex.I * (t : ℂ))) / (2 : ℝ) +
          (1 + Complex.I * (t : ℂ)) / (0 : ℝ))).re = 0 := by
        rw [Complex.ofReal_zero, div_zero, add_zero, sub_add_cancel_left,
          Complex.mul_re, Complex.mul_re, Complex.div_ofReal_re]; simp
      rw [hre]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hij.le _) hsvd_le
  · simp only [hij, ↓reduceIte, norm_zero]; exact alphaPowMatrix_nonneg hα.nonneg _ i j

private lemma bound_blockInterpFamily_strip {p : ℝ} (hp : 2 < p)
    (T : ι → TauCeti.SchattenEnd ℂ H p (by linarith))
    (hfin : ∀ j, Module.Finite ℂ (LinearMap.range ((T j).toContinuousLinearMap : H →ₗ[ℂ] H)))
    (hpos : ∀ j, (T j).toContinuousLinearMap.IsPositive) (α : Matrix ι ι ℝ) :
    ∃ MF ≥ 0, ∀ z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1,
      ‖blockInterpFamily hp T hfin hpos α z‖ ≤ MF := by
  let θ : ℝ := 1 - 2 / p
  have hθ_ne : θ ≠ 0 := by
    have : 2 / p < 1 := (div_lt_one (by linarith)).mpr hp; dsimp [θ]; linarith
  have hblk : ∀ (i j : ι), ∃ M ≥ 0, ∀ z ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1,
      ‖if 0 < α i j then blockLift i j (interpScalar (p := p) (α i j) z •
          blockSvdFamily (T j).toContinuousLinearMap (hfin i) (hpos i) p z)
        else (0 : PiLp 2 (fun _ : ι ↦ H) →L[ℂ] PiLp 2 (fun _ : ι ↦ H))‖ ≤ M := by
    intro i j; by_cases hij : 0 < α i j
    · simp only [hij, ↓reduceIte]
      let b₀ := p.conjExponent / 2 - p / 2; let b₁ := (p.conjExponent / 2 - p / 2) * (1 - 1 / θ)
      let s := blockSvdVal (T j).toContinuousLinearMap (hfin i) (hpos i)
      refine ⟨Real.exp (max (Real.log (α i j) * b₀) (Real.log (α i j) * b₁)) *
        ∑ m : Fin (blockSvdR (T j).toContinuousLinearMap (hfin i) (hpos i)),
          Real.exp (max (Real.log (s m) * (p / 2)) 0) *
            ‖rankOne ℂ (blockSvdLeft (T j).toContinuousLinearMap (hfin i) (hpos i) m)
              (blockSvdRight (T j).toContinuousLinearMap (hfin i) (hpos i) m)‖,
        by positivity, fun z hz ↦ ?_⟩
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
      rw [blockLift_apply, PiLp.norm_single]
      refine ((interpScalar (p := p) (α i j) z •
          blockSvdFamily (T j).toContinuousLinearMap (hfin i) (hpos i) p z).le_opNorm (w j)).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) |>.trans
        (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le w j) (by positivity))
      rw [norm_smul]; refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
      · have hrew : (Real.log (α i j) : ℂ) *
            (((p.conjExponent / 2 - p / 2 : ℝ) : ℂ) * (((θ : ℂ) - z) / (θ : ℂ))) =
            (Real.log (α i j) : ℂ) * ((1 - z) * (b₀ : ℂ) + z * (b₁ : ℂ)) := by
          congr 1; push_cast [b₀, b₁]; field_simp [hθ_ne]; ring
        dsimp only [interpScalar]; rw [hrew]; exact exp_affine_norm_le_strip hz
      · rw [blockSvdFamily, TauCeti.svdAnalyticFamily_def]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
        rw [norm_smul]; refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
        have hre : ((Real.log (s m) : ℂ) * (p : ℂ) * ((1 - z) / (2 : ℝ) + z / (0 : ℝ))).re =
            (Real.log (s m) * (p / 2)) * (1 - z.re) := by
          simp only [Complex.ofReal_zero, div_zero, add_zero, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero,
            Complex.div_ofReal_re, Complex.sub_re, Complex.one_re]; ring
        dsimp only [s]; rw [hre]; set a_m := Real.log (s m) * (p / 2)
        rcases le_total 0 a_m with ha | ha
        · exact (mul_le_mul_of_nonneg_left (by linarith [hz.1]) ha).trans
            ((mul_one a_m).le.trans (le_max_left a_m 0))
        · exact (mul_nonpos_of_nonpos_of_nonneg ha (by linarith [hz.2])).trans (le_max_right a_m 0)
    · refine ⟨0, le_rfl, fun z _ ↦ by simp [hij]⟩
  choose Mij hMij_nn hMij using hblk
  refine ⟨∑ i : ι, ∑ j : ι, Mij i j,
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hMij_nn i j, fun z hz ↦ ?_⟩
  exact (norm_sum_le _ _).trans <| Finset.sum_le_sum fun i _ ↦
    (norm_sum_le _ _).trans <| Finset.sum_le_sum fun j _ ↦ hMij i j z hz

open scoped Matrix.Norms.L2Operator in
/-- **Carbery's sharpened triangle inequality for finite-rank positive operators in `S_p(H)`
(`2 ≤ p`)**: `‖∑_j T_j‖_{S_p} ≤ ‖(α_{ij}^{p'})‖_2^{1/p'} * (∑_j ‖T_j‖_{S_p}^p)^{1/p}`. -/
theorem carbery_schatten_of_isPositive_of_hasFiniteRange {p : ℝ} (hp : 2 ≤ p)
    (T : ι → TauCeti.SchattenEnd ℂ H p (by linarith))
    (hfin : ∀ j, Module.Finite ℂ (LinearMap.range ((T j).toContinuousLinearMap : H →ₗ[ℂ] H)))
    (hpos : ∀ j, (T j).toContinuousLinearMap.IsPositive)
    {α : Matrix ι ι ℝ} (hα : IsCarberyOrthogonal hp T α) :
    ‖∑ j, T j‖ ≤ ‖alphaPowMatrix α p.conjExponent‖ ^ (1 / p.conjExponent) *
      (∑ j, ‖T j‖ ^ p) ^ (1 / p) := by
  rcases eq_or_lt_of_le hp with rfl | hp2
  · exact carbery_schatten_two_of_isPositive T hpos hα
  set E := PiLp 2 (fun _ : ι ↦ H); set T₀ : ι → H →L[ℂ] H := fun j ↦ (T j).toContinuousLinearMap
  set X₀ : E →L[ℂ] E := blockGramOp T₀
  have hsum_clm : (∑ j, T j).toContinuousLinearMap = ∑ j, T₀ j := by
    simpa only [TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply] using
      map_sum (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL _) T Finset.univ
  have hnorm_X₀ : ‖∑ j, T j‖ = sNorm p (by linarith) X₀ := by
    rw [TauCeti.SchattenSpace.norm_def, hsum_clm,
      ← toReal_gauge_schatten_blockGramOp_eq hpos (by linarith)]; rfl
  have hX₀_fin : Module.Finite ℂ (LinearMap.range (X₀ : E →ₗ[ℂ] E)) := by
    rw [Module.Finite.iff_fg, ← LinearMap.hasFiniteRange_iff_range, eq_sum_blockLift_piLpEntry X₀]
    refine hasFiniteRange_clm_sum Finset.univ _ fun i _ ↦
      hasFiniteRange_clm_sum Finset.univ _ fun j _ ↦ ?_
    rw [blockLift_def, piLpEntry_blockGramOp]
    exact hasFiniteRange_lm_comp_right (hasFiniteRange_clm_comp (piLpSingleL ι H i)
      (hasFiniteRange_blockGram_entry (T j).toContinuousLinearMap (hfin i) (hpos i)))
      (PiLp.proj (𝕜 := ℂ) 2 (fun _ : ι ↦ H) j : E →ₗ[ℂ] H)
  have hconj : p.HolderConjugate p.conjExponent := Real.HolderConjugate.conjExponent (by linarith)
  have hp'1 : 1 ≤ p.conjExponent := hconj.symm.lt.le
  obtain ⟨A, hA_fin, hA_norm, hA_trace⟩ := TauCeti.exists_finiteRank_norming_schatten hconj hX₀_fin
  obtain ⟨rA, bA, uA, sA, hbA, huA, hsA, hA_svd⟩ :=
    TauCeti.exists_fin_svd_of_hasFiniteRange (Module.Finite.iff_fg.mp hA_fin)
  have hA_gauge_le : (TauCeti.OperatorIdealFamily.schatten ℂ p.conjExponent hp'1).gauge A ≤ 1 := by
    have hlt := TauCeti.OperatorGauge.mem_finiteSubmodule.mp
      (TauCeti.mem_schatten_of_finiteRank p.conjExponent hp'1 hA_fin)
    rw [TauCeti.OperatorIdealFamily.operatorGauge_apply] at hlt
    rw [← ENNReal.ofReal_toReal hlt.ne, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hA_norm
  let cA : Fin rA → ℂ → ℂ := fun k z ↦
    Complex.exp ((Real.log (sA k) : ℂ) * (p.conjExponent : ℂ) * ((1 - z) / 2 + z / 1))
  let Az : ℂ → (E →L[ℂ] E) := TauCeti.svdAnalyticFamily bA uA sA 2 1 p.conjExponent
  let F : ℂ → (E →L[ℂ] E) := blockInterpFamily hp2 T hfin hpos α
  let g : ℂ → ℂ := fun z ↦ ∑ k : Fin rA, cA k z * ⟪uA k, F z (bA k)⟫_ℂ
  have hg_trace (z : ℂ) : g z = ((Az (star z))† ∘L F z).operatorTrace := by
    have hadj_Az : (Az (star z))† = ∑ k : Fin rA, cA k z • (rankOne ℂ (uA k) (bA k))† := by
      dsimp only [Az]; rw [TauCeti.svdAnalyticFamily_def, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smulₛₗ, starRingEnd_apply, Complex.star_def, ← Complex.exp_conj]; congr 2
      simp only [map_mul, map_add, map_div₀, map_sub, map_one, map_ofNat, Complex.ofReal_one,
        Complex.ofReal_ofNat, Complex.conj_ofReal, Complex.conj_conj]
    rw [hadj_Az, show (∑ k : Fin rA, cA k z • (rankOne ℂ (uA k) (bA k))†) ∘L F z =
        ∑ k : Fin rA, cA k z • ((rankOne ℂ (uA k) (bA k))† ∘L F z) by
          refine ContinuousLinearMap.ext fun x ↦ ?_; simp,
      ContinuousLinearMap.operatorTrace_finset_sum]
    · exact Finset.sum_congr rfl fun k _ ↦ by
        rw [ContinuousLinearMap.operatorTrace_smul, adjoint_rankOne_comp_operatorTrace]
    · intro k _
      refine ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass
        (Submodule.smul_mem _ _ ?_) _
      rw [← TauCeti.OperatorIdealFamily.schatten_one]
      exact TauCeti.OperatorIdealFamily.comp_left_mem_finiteSubmodule _
        (isSchatten_of_hasFiniteRange 1 le_rfl
          (hasFiniteRange_blockInterpFamily hp2 T hfin hpos α z))
  let θ : ℝ := 1 - 2 / p
  have hθ_mem : (θ : ℂ) ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1 := by
    rw [TauCeti.Complex.HadamardThreeLines.mem_verticalClosedStrip_iff, Complex.ofReal_re]
    have h2p_pos : 0 < 2 / p := by positivity
    have h2p_lt : 2 / p < 1 := (div_lt_one (by linarith)).mpr hp2
    exact ⟨by dsimp [θ]; linarith, by dsimp [θ]; linarith⟩
  have hg_diff : Differentiable ℂ g := by
    refine Differentiable.fun_sum fun k _ ↦ Differentiable.mul (by dsimp [cA]; fun_prop) ?_
    exact (innerSL ℂ (uA k)).differentiable.comp ((ContinuousLinearMap.apply ℂ E
      (bA k)).differentiable.comp (differentiable_blockInterpFamily hp2 T hfin hpos α))
  have hg_bdd : BddAbove ((norm ∘ g) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    obtain ⟨MF, hMF_nn, hMF⟩ := bound_blockInterpFamily_strip hp2 T hfin hpos α
    refine ⟨∑ k : Fin rA, Real.exp (max (Real.log (sA k) * (p.conjExponent / 2))
      (Real.log (sA k) * p.conjExponent)) * (‖uA k‖ * (MF * ‖bA k‖)), ?_⟩
    rintro _ ⟨z, hz, rfl⟩; refine (norm_sum_le _ _).trans <| Finset.sum_le_sum fun k _ ↦ ?_
    rw [norm_mul]; refine mul_le_mul ?_ ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ((F z).le_opNorm (bA k) |>.trans
        (mul_le_mul_of_nonneg_right (hMF z hz) (norm_nonneg _))) (norm_nonneg _)))
      (norm_nonneg _) (by positivity)
    have hrew : (Real.log (sA k) : ℂ) * (p.conjExponent : ℂ) * ((1 - z) / 2 + z / 1) =
        (Real.log (sA k) : ℂ) *
          ((1 - z) * ((p.conjExponent / 2 : ℝ) : ℂ) + z * (p.conjExponent : ℂ)) := by
      push_cast; ring
    dsimp only [cA]; rw [hrew]; exact exp_affine_norm_le_strip hz
  have hAz_fin (z : ℂ) : ((Az z : E →L[ℂ] E) : E →ₗ[ℂ] E).HasFiniteRange := by
    dsimp only [Az]; rw [TauCeti.svdAnalyticFamily_def]
    exact hasFiniteRange_clm_sum Finset.univ _ fun k _ ↦
      hasFiniteRange_clm_smul _ (TauCeti.hasFiniteRange_rankOne _ _)
  have hleft : ∀ z ∈ Complex.re ⁻¹' {(0 : ℝ)},
      ‖g z‖ ≤ Real.sqrt (‖alphaPowMatrix α p.conjExponent‖ * ∑ j, ‖T j‖ ^ p) := by
    intro z hz
    have hz_eq : z = Complex.I * (z.im : ℂ) := by apply Complex.ext <;> simp [show z.re = 0 from hz]
    have hstar_re : (star z).re = 0 := by simp [show z.re = 0 from hz]
    rw [hg_trace z]
    have hAz2 : sNorm 2 one_le_two (Az (star z)) ≤ 1 := by
      change ((TauCeti.OperatorIdealFamily.schatten ℂ 2 one_le_two).gauge
        (TauCeti.svdAnalyticFamily bA uA sA 2 1 p.conjExponent (star z))).toReal ≤ 1
      rw [TauCeti.gauge_schatten_svdAnalyticFamily_re_zero hbA huA hsA one_le_two hp'1
        hstar_re, ← hA_svd]
      exact ENNReal.toReal_mono ENNReal.one_ne_top
        ((ENNReal.rpow_le_rpow hA_gauge_le (by positivity)).trans_eq (ENNReal.one_rpow _))
    calc ‖((Az (star z))† ∘L F z).operatorTrace‖
        ≤ sNorm 2 one_le_two (Az (star z)) * sNorm 2 one_le_two (F z) :=
          TauCeti.norm_operatorTrace_adjoint_comp_le one_le_two one_le_two (by norm_num)
            (isSchatten_of_hasFiniteRange 2 one_le_two (hAz_fin (star z)))
            (isSchatten_of_hasFiniteRange 2 one_le_two
              (hasFiniteRange_blockInterpFamily hp2 T hfin hpos α z))
      _ ≤ 1 * Real.sqrt (‖alphaPowMatrix α p.conjExponent‖ * ∑ j, ‖T j‖ ^ p) :=
          mul_le_mul hAz2
            (hz_eq ▸ toReal_gauge_schatten_two_blockInterpFamily_re_zero_le hp2 T hfin hpos hα z.im)
            ENNReal.toReal_nonneg zero_le_one
      _ = Real.sqrt (‖alphaPowMatrix α p.conjExponent‖ * ∑ j, ‖T j‖ ^ p) := one_mul _
  have hright : ∀ z ∈ Complex.re ⁻¹' {(1 : ℝ)}, ‖g z‖ ≤ ‖alphaPowMatrix α p.conjExponent‖ := by
    intro z hz
    have hz_eq : z = 1 + Complex.I * (z.im : ℂ) := by
      apply Complex.ext <;> simp [show z.re = 1 from hz]
    have hstar_re : (star z).re = 1 := by simp [show z.re = 1 from hz]
    rw [hg_trace z]
    have hAz1 : sNorm 1 le_rfl (Az (star z)) ≤ 1 := by
      change ((TauCeti.OperatorIdealFamily.schatten ℂ 1 le_rfl).gauge
        (TauCeti.svdAnalyticFamily bA uA sA 2 1 p.conjExponent (star z))).toReal ≤ 1
      rw [TauCeti.gauge_schatten_svdAnalyticFamily_re_one hbA huA hsA le_rfl hp'1 hstar_re,
        ← hA_svd]
      exact ENNReal.toReal_mono ENNReal.one_ne_top
        ((ENNReal.rpow_le_rpow hA_gauge_le (by positivity)).trans_eq (ENNReal.one_rpow _))
    have hadj_mem1 : TauCeti.IsSchatten 1 le_rfl ((Az (star z))†) := by
      change (Az (star z))† ∈
        ((TauCeti.OperatorIdealFamily.schatten ℂ 1 le_rfl).operatorGauge E E).finiteSubmodule
      rw [TauCeti.OperatorGauge.mem_finiteSubmodule,
        TauCeti.OperatorIdealFamily.operatorGauge_apply, TauCeti.gauge_schatten_adjoint,
        ← TauCeti.OperatorIdealFamily.operatorGauge_apply,
        ← TauCeti.OperatorGauge.mem_finiteSubmodule]
      exact isSchatten_of_hasFiniteRange 1 le_rfl (hAz_fin (star z))
    have hcomm : ((Az (star z))† ∘L F z).operatorTrace =
        (((F z)†)† ∘L (Az (star z))†).operatorTrace := by
      rw [← ContinuousLinearMap.operatorTrace_comp_comm
        (by simpa [TauCeti.OperatorIdealFamily.schatten_one,
          TauCeti.OperatorIdealFamily.gauge_traceClass,
          TauCeti.OperatorGauge.mem_finiteSubmodule,
          TauCeti.OperatorIdealFamily.operatorGauge_apply] using hadj_mem1) (F z),
        ContinuousLinearMap.adjoint_adjoint]
    rw [hcomm]
    calc ‖(((F z)†)† ∘L (Az (star z))†).operatorTrace‖
        ≤ ‖(F z)†‖ * sNorm 1 le_rfl ((Az (star z))†) :=
          TauCeti.norm_operatorTrace_adjoint_comp_le_opNorm_mul (A := (F z)†) hadj_mem1
      _ = ‖F z‖ * sNorm 1 le_rfl (Az (star z)) := by
          dsimp only [sNorm]; rw [LinearIsometryEquiv.norm_map, TauCeti.gauge_schatten_adjoint]
      _ ≤ ‖alphaPowMatrix α p.conjExponent‖ * 1 :=
          mul_le_mul (hz_eq ▸ norm_blockInterpFamily_re_one_le hp2 T hfin hpos hα z.im) hAz1
            ENNReal.toReal_nonneg (norm_nonneg _)
      _ = ‖alphaPowMatrix α p.conjExponent‖ := mul_one _
  have hhad := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' g hθ_mem
    hg_diff.diffContOnCl hg_bdd hleft hright
  have hg_theta : g (θ : ℂ) = (sNorm p (by linarith) X₀ : ℂ) := by
    rw [hg_trace (θ : ℂ), Complex.star_def, Complex.conj_ofReal]
    have hAz_theta : Az (θ : ℂ) = A := by
      have hθ_id : 1 / p.conjExponent = (1 - θ) / 2 + θ / 1 := by
        have hinv : 1 / p + 1 / p.conjExponent = 1 := by
          simpa only [one_div] using hconj.inv_add_inv_eq_one
        have h1 : (1 - θ) / 2 + θ / 1 = 1 - 1 / p := by dsimp [θ]; ring
        linarith
      dsimp only [Az]
      rw [TauCeti.svdAnalyticFamily_at_theta bA uA hsA (by positivity) hθ_id, ← hA_svd]
    rw [hAz_theta, show F (θ : ℂ) = X₀ from blockInterpFamily_at_theta hp2 T hfin hpos hα, hA_trace]
    rfl
  dsimp only [sNorm] at hg_theta
  rw [hg_theta, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
    Complex.ofReal_re] at hhad
  rw [hnorm_X₀]; dsimp only [sNorm]; refine hhad.trans_eq ?_
  set K : ℝ := ‖alphaPowMatrix α p.conjExponent‖; set S : ℝ := ∑ j, ‖T j‖ ^ p
  have hK : 0 ≤ K := norm_nonneg _
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  have hsum_exp : 1 / p + θ = 1 / p.conjExponent := by
    have hinv : 1 / p + 1 / p.conjExponent = 1 := by
      simpa only [one_div] using hconj.inv_add_inv_eq_one
    have h1 : 1 / p + θ = 1 - 1 / p := by dsimp [θ]; ring
    linarith
  rw [show 1 - θ = 2 / p by dsimp [θ]; ring, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (mul_nonneg hK hS), show (1 / 2 : ℝ) * (2 / p) = 1 / p by ring,
    Real.mul_rpow hK hS, mul_right_comm,
    ← Real.rpow_add' hK (hsum_exp ▸ one_div_ne_zero hconj.symm.ne_zero), hsum_exp]

end InterpFamily

end AnalyticBlockFamily

end Papers.arxiv_2606_04116
