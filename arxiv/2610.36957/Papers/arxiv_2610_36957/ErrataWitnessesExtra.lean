module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satyajyoti Achar, Md Hasan Ali Biswas,
   Ramesh Manna, "Characterization of Fourier transform of Hilbert space Valued functions",
   arXiv:2610.36957 (v1), https://arxiv.org/abs/2610.36957v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.MultiplicativeCharacter
public import Papers.arxiv_2610_36957.DeltaConvolution

import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Papers.arxiv_2610_36957.ErrataWitnesses
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Additional Counterexamples for Source Discrepancies in `arXiv:2610.36957v1`

This module constructs further counterexamples and sharpness witnesses under standard Lean axioms
on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers for statements and proof steps in
`Fourier_Char.tex` (`arXiv:2610.36957v1`):

1. **Cancellation of shifts in double-delta evaluation (`L756`)**: for any `p ∈ ℝ^n` (`n ≥ 1`),
   representing `(δ_p^k ⧆ \tilde φ) ⊛ f` and `(δ_p^k ⊛ φ) ⧆ δ_p^k` in `S_H` and evaluating `δ_0^k`
   yields `deltaCoord e 0 k φ` (independent of `p`), which differs from
   `deltaCoord e ((2 : ℝ) • p) k` whenever `p ≠ 0`.
2. **Dimension-zero failure of Alesker-type characterizations (`L53-68`, `n = 0`)**: on
   `EuclideanSpace ℝ (Fin 0)`, composing with `Complex.conjNormMulChar` yields bijections on
   `S(ℝ^0)` and `S'(ℝ^0)` intertwining convolution and pointwise multiplication (or exchanging
   them), yet failing the composition-with-`B` conclusions of `th: 1.2` and `th: alesker`.
3. **Empty unit range at `n = 1` in the discrete scalar characterization (`L259-270`)**: on
   `ZMod 1 → ℂ`, the identity map satisfies all hypotheses while `Finset.Ico 1 1` is empty.
4. **Even-order counterexample to `th: main discrete` (`L1455-1479`)**: for every even
   `n = 2 * m ≥ 2`, composing `ZMod.dft` with `evenHalfShift m` satisfies all structural,
   orthogonality, continuity, and delta-to-constant hypotheses of `th: main discrete`, yet fails
   its inner-product conclusion for every unit `η : (ZMod (2 * m))ˣ`.

## Main declarations

* `Papers.arxiv_2610_36957.erratum_L756_shift_witness`
* `Papers.arxiv_2610_36957.erratum_alesker_dim_zero_th12`
* `Papers.arxiv_2610_36957.erratum_alesker_dim_zero`
* `Papers.arxiv_2610_36957.erratum_disc_jaming_n1`
* `Papers.arxiv_2610_36957.erratum_main_discrete_even_counterexample`
* `Papers.arxiv_2610_36957.erratum_cor_main_discrete_even_counterexample`

## Source correspondence

* `Fourier_Char.tex` (arXiv:2610.36957v1):
  `L53-60` (`th: alesker`), `L62-68` (`th: 1.2`), `L259-270`, `L284-315`, `L332-338`, `L756`,
  `L1455-1479`, `L1711-1721`.
-/

public section

open Complex Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff FourierTransform RealInnerProductSpace SchwartzMap

namespace Papers.arxiv_2610_36957

/-! ### 1. Double-Delta Shift Cancellation Witness -/

section ShiftWitness

variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private noncomputable def shiftedInnerCoord (e : HilbertBasis ℕ ℂ H)
    (p : EuclideanSpace ℝ (Fin n)) (k : ℕ) (φ : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  (reflectCLM _ H (φ.compSubConstCLM ℂ (-p))).postcompCLM (𝕜 := ℝ) (bilinInnerRev H (e k))

private theorem shiftedInnerCoord_apply (e : HilbertBasis ℕ ℂ H) (p : EuclideanSpace ℝ (Fin n))
    (k : ℕ) (φ : 𝓢(EuclideanSpace ℝ (Fin n), H)) (z : EuclideanSpace ℝ (Fin n)) :
    shiftedInnerCoord e p k φ z = inner ℂ (φ (p - z)) (e k) := by
  simp only [shiftedInnerCoord, SchwartzMap.postcompCLM_apply, reflectCLM_apply,
    SchwartzMap.compSubConstCLM_apply, bilinInnerRev_apply, sub_neg_eq_add, neg_add_eq_sub]

private theorem integrable_smul_sub (g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (f : 𝓢(EuclideanSpace ℝ (Fin n), H)) (p : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun z ↦ g z • f (p - z)) := by
  have hEq : (fun z ↦ g z • f (p - z)) =
      fun z ↦ scalarVecMul g (reflectCLM _ H (f.compSubConstCLM ℂ (-p))) z := by
    ext z
    simp [scalarVecMul_apply, reflectCLM_apply, SchwartzMap.compSubConstCLM_apply,
      sub_neg_eq_add, neg_add_eq_sub]
  exact hEq ▸ (scalarVecMul _ _).integrable

private theorem distTripleConv_deltaCoord_reflect_eq [CompleteSpace H] (e : HilbertBasis ℕ ℂ H)
    (p : EuclideanSpace ℝ (Fin n)) (k : ℕ) (φ f : 𝓢(EuclideanSpace ℝ (Fin n), H)) :
    distTripleConv (deltaCoord e p k) (reflectCLM _ H φ) f =
      embedSchwartz (scalarVecConv (shiftedInnerCoord e p k φ) f) := by
  ext ψ
  rw [distTripleConv_apply, deltaCoord_apply, reflectCLM_reflectCLM, embedSchwartz_apply,
    scalarVecConv_apply]
  have hlhs :
      inner ℂ (e k) (∫ z, (hilbertConv ψ (reflectCLM _ H f) z) • φ (p - z)) =
        ∫ z, ∫ u, inner ℂ (f (u - z)) (ψ u) * inner ℂ (e k) (φ (p - z)) := by
    have h1 := (innerSL ℂ (e k)).integral_comp_comm
      (integrable_smul_sub (hilbertConv ψ (reflectCLM _ H f)) φ p)
    simp only [innerSL_apply_apply] at h1
    rw [← h1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [inner_smul_right, hilbertConv_apply, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only
    rw [reflectCLM_apply, neg_sub]
  rw [hlhs]
  have hrhs_inner : ∀ u,
      inner ℂ (scalarVecConv (shiftedInnerCoord e p k φ) f u) (ψ u) =
        ∫ z, inner ℂ (f (u - z)) (ψ u) * inner ℂ (e k) (φ (p - z)) := by
    intro u
    rw [scalarVecConv_apply, ← inner_conj_symm _ (ψ u)]
    have hcomm := (innerSL ℂ (ψ u)).integral_comp_comm
      (integrable_smul_sub (shiftedInnerCoord e p k φ) f u)
    simp only [innerSL_apply_apply] at hcomm
    rw [← hcomm, ← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [inner_conj_symm, inner_smul_left, shiftedInnerCoord_apply, inner_conj_symm, mul_comm]
  simp_rw [hrhs_inner]
  let Cf : ℝ := SchwartzMap.seminorm ℝ 0 0 f
  have hdom : Integrable (Function.uncurry fun (z u : EuclideanSpace ℝ (Fin n)) ↦
      ‖shiftedInnerCoord e p k φ z‖ * (Cf * ‖ψ u‖)) :=
    Integrable.mul_prod (shiftedInnerCoord e p k φ).integrable.norm
      (ψ.integrable.norm.const_mul Cf)
  refine integral_integral_swap (hdom.mono' ?_ (Filter.Eventually.of_forall fun ⟨z, u⟩ ↦ ?_))
  · refine AEStronglyMeasurable.mul ?_ ?_
    · exact AEStronglyMeasurable.inner
        (f.continuous.comp (continuous_snd.sub continuous_fst)).aestronglyMeasurable
        (ψ.continuous.comp continuous_snd).aestronglyMeasurable
    · exact (continuous_const.inner
        (φ.continuous.comp (continuous_const.sub continuous_fst))).aestronglyMeasurable
  · dsimp only [Function.uncurry]
    have hnorm_hφ : ‖inner ℂ (e k) (φ (p - z))‖ = ‖shiftedInnerCoord e p k φ z‖ := by
      rw [shiftedInnerCoord_apply, norm_inner_symm]
    rw [norm_mul, hnorm_hφ, mul_comm _ ‖shiftedInnerCoord e p k φ z‖]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℝ f (u - z)) (norm_nonneg _))

/-- In the double-delta evaluation `(δ_0^k ⊛ δ_p^k) ⧆ δ_p^k`, the inner shift `+p` and outer
shift `-p` cancel: for every test function `φ`, the unique Schwartz representative `s` of
`(δ_p^k ⊛ φ) ⧆ δ_p^k` satisfies `deltaCoord e 0 k s = deltaCoord e 0 k φ`, whereas
`deltaCoord e 0 k ≠ deltaCoord e ((2 : ℝ) • p) k` whenever `p ≠ 0`. -/
theorem erratum_L756_shift_witness [CompleteSpace H] (e : HilbertBasis ℕ ℂ H) (k : ℕ)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ≠ 0) :
    (∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), H),
      ∃! s : 𝓢(EuclideanSpace ℝ (Fin n), H),
        (∀ f : 𝓢(EuclideanSpace ℝ (Fin n), H),
          ∃! g : 𝓢(EuclideanSpace ℝ (Fin n), H),
            distTripleConv (deltaCoord e p k) (reflectCLM _ H φ) f = embedSchwartz g ∧
            deltaCoord e p k g = embedSchwartz s f) ∧
        deltaCoord e 0 k s = deltaCoord e 0 k φ) ∧
    deltaCoord e 0 k ≠ deltaCoord e ((2 : ℝ) • p) k := by
  have he_norm : inner ℂ (e k) (e k) = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, e.orthonormal.1 k]; norm_num
  refine ⟨fun φ ↦ ?_, fun hEq ↦ ?_⟩
  · let s : 𝓢(EuclideanSpace ℝ (Fin n), H) := tensorVec (innerProj (e k) φ) (e k)
    have hs_eval : ∀ f : 𝓢(EuclideanSpace ℝ (Fin n), H),
        deltaCoord e p k (scalarVecConv (shiftedInnerCoord e p k φ) f) = embedSchwartz s f := by
      intro f
      rw [deltaCoord_apply, scalarVecConv_apply, embedSchwartz_apply]
      have hcomm := (innerSL ℂ (e k)).integral_comp_comm
        (integrable_smul_sub (shiftedInnerCoord e p k φ) f p)
      simp only [innerSL_apply_apply] at hcomm
      rw [← hcomm, ← MeasureTheory.integral_sub_left_eq_self (μ := volume) _ p]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      simp only [shiftedInnerCoord_apply, sub_sub_cancel, inner_smul_right, s,
        tensorVec_apply, innerProj_apply, inner_smul_left, inner_conj_symm]
    have hs_zero : deltaCoord e 0 k s = deltaCoord e 0 k φ := by
      simp [s, deltaCoord_apply, tensorVec_apply, innerProj_apply, inner_smul_right,
        e.orthonormal.1 k]
    refine ⟨s, ⟨fun f ↦ ⟨scalarVecConv (shiftedInnerCoord e p k φ) f,
      ⟨distTripleConv_deltaCoord_reflect_eq e p k φ f, hs_eval f⟩, fun g' hg' ↦
        embedSchwartz_injective (hg'.1.symm.trans
          (distTripleConv_deltaCoord_reflect_eq e p k φ f))⟩, hs_zero⟩, fun s' ⟨hs', _⟩ ↦ ?_⟩
    apply embedSchwartz_injective
    ext f
    obtain ⟨g, ⟨hg1, hg2⟩, _⟩ := hs' f
    have hg_eq := embedSchwartz_injective
      (hg1.symm.trans (distTripleConv_deltaCoord_reflect_eq e p k φ f))
    rw [← hg2, hg_eq, hs_eval f]
  · have hpi_pos : (0 : ℝ) < (Real.pi : ℂ).re := by simp [Real.pi_pos]
    let φ : 𝓢(EuclideanSpace ℝ (Fin n), H) :=
      tensorVec (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin n)) hpi_pos) (e k)
    have hev := congrArg (fun Λ : SchwartzDual n H ↦ Λ φ) hEq
    simp only [deltaCoord_apply, φ, tensorVec_apply, SchwartzMap.gaussian_apply,
      inner_smul_right, he_norm, mul_one, norm_zero, Complex.ofReal_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_iff, zero_pow, mul_zero, Complex.exp_zero] at hev
    have h2p_sq : ‖(2 : ℝ) • p‖ ^ 2 = 4 * ‖p‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]; norm_num
    rw [← Complex.ofReal_pow, h2p_sq,
      show -(Real.pi : ℂ) * ((4 * ‖p‖ ^ 2 : ℝ) : ℂ) = ((-4 * Real.pi * ‖p‖ ^ 2 : ℝ) : ℂ) by
        push_cast; ring,
      ← Complex.ofReal_exp] at hev
    have hreal : (1 : ℝ) = Real.exp (-4 * Real.pi * ‖p‖ ^ 2) :=
      Complex.ofReal_injective (by simpa using hev)
    have hp_pos : 0 < ‖p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hp)
    linarith [Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos] : -4 * Real.pi * ‖p‖ ^ 2 < 0)]

end ShiftWitness

/-! ### 2. Dimension-Zero Counterexamples to Alesker-Type Characterizations -/

section DimZeroAlesker

private abbrev E0 := EuclideanSpace ℝ (Fin 0)

private noncomputable def constSchwartz0 (c : ℂ) : 𝓢(E0, ℂ) :=
  (HasCompactSupport.of_compactSpace (fun _ : E0 ↦ c)).toSchwartzMap contDiff_const

private theorem constSchwartz0_apply (c : ℂ) (x : E0) : constSchwartz0 c x = c := rfl

private theorem schwartz0_eq_const (f : 𝓢(E0, ℂ)) : f = constSchwartz0 (f 0) := by
  ext x; rw [constSchwartz0_apply, Subsingleton.elim x 0]

private theorem integral_E0 (f : E0 → ℂ) : (∫ x : E0, f x) = f 0 := by
  have hpi : (0 : ℝ) < (Real.pi : ℂ).re := by simp [Real.pi_pos]
  have hone : (∫ _ : E0, (1 : ℂ)) = 1 := by
    have hge : (fun _ : E0 ↦ (1 : ℂ)) = fun x : E0 ↦ Complex.exp (-(Real.pi : ℂ) * ‖x‖ ^ 2) := by
      ext x; rw [Subsingleton.elim x 0]; simp
    rw [hge, GaussianFourier.integral_cexp_neg_mul_sq_norm hpi,
      div_self (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), Complex.one_cpow]
  have hconst : f = fun _ : E0 ↦ f 0 * (1 : ℂ) :=
    funext fun x ↦ by rw [mul_one, Subsingleton.elim x 0]
  rw [hconst, integral_const_mul, hone, mul_one]

private theorem fourier_E0 (f : 𝓢(E0, ℂ)) : 𝓕 f = f := by
  ext ξ; rw [SchwartzMap.fourier_coe, Real.fourier_eq, integral_E0]; simp [Subsingleton.elim ξ 0]

private theorem scalarVecConv_E0 (f g : 𝓢(E0, ℂ)) (x : E0) :
    scalarVecConv f g x = f 0 * g 0 := by
  rw [scalarVecConv_apply, integral_E0, Subsingleton.elim x 0, sub_self, smul_eq_mul]

private theorem dual0_apply (Λ : SchwartzDual 0 ℂ) (φ : 𝓢(E0, ℂ)) :
    Λ φ = φ 0 * Λ (constSchwartz0 1) := by
  have hφ : φ = φ 0 • constSchwartz0 1 := by
    ext x; rw [smul_apply, constSchwartz0_apply, smul_eq_mul, mul_one, Subsingleton.elim x 0]
  conv_lhs => rw [hφ]; rw [Λ.map_smul, smul_eq_mul]

private noncomputable def dimZeroU (f : 𝓢(E0, ℂ)) : 𝓢(E0, ℂ) :=
  constSchwartz0 (Complex.conjNormMulChar (f 0))

private noncomputable def dimZeroU' (Λ : SchwartzDual 0 ℂ) : SchwartzDual 0 ℂ :=
  Complex.conjNormMulChar (Λ (constSchwartz0 1)) • deltaVec 0 (1 : ℂ)

private theorem dimZeroU_bijective : Function.Bijective dimZeroU :=
  let eS : 𝓢(E0, ℂ) ≃ ℂ :=
    ⟨fun f ↦ f 0, constSchwartz0, fun f ↦ (schwartz0_eq_const f).symm, fun _ ↦ rfl⟩
  eS.symm.bijective.comp (Complex.bijective_conjNormMulChar.comp eS.bijective)

private theorem dimZeroU'_bijective : Function.Bijective dimZeroU' :=
  let eD : SchwartzDual 0 ℂ ≃ ℂ :=
    ⟨fun Λ ↦ Λ (constSchwartz0 1), fun c ↦ c • deltaVec 0 (1 : ℂ),
      fun Λ ↦ by ext φ; simp [dual0_apply Λ φ, deltaVec_apply, mul_comm],
      fun _ ↦ by simp [deltaVec_apply, constSchwartz0_apply]⟩
  eD.symm.bijective.comp (Complex.bijective_conjNormMulChar.comp eD.bijective)

private theorem dimZeroU_two : dimZeroU (constSchwartz0 2) 0 = 4 := by
  simp only [dimZeroU, constSchwartz0_apply, Complex.conjNormMulChar_apply_eq]
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), Complex.conj_ofReal]; norm_num

/-- At dimension `n = 0`, there exist bijections `U` on `S(ℝ^0)` and `U'` on `S'(ℝ^0)` extending
`U` (under both the bilinear and sesquilinear pairings) and preserving convolution and pointwise
multiplication, yet `U` is neither `f ↦ f ∘ B` nor `f ↦ conj (f ∘ B)` for any `B`. -/
theorem erratum_alesker_dim_zero_th12 :
    ∃ (U : 𝓢(EuclideanSpace ℝ (Fin 0), ℂ) → 𝓢(EuclideanSpace ℝ (Fin 0), ℂ))
      (U' : SchwartzDual 0 ℂ → SchwartzDual 0 ℂ),
      Function.Bijective U ∧ Function.Bijective U' ∧
      (∀ f, U' ((SchwartzMap.integralCLM ℂ volume).comp (scalarVecMulLeftCLM f)) =
        (SchwartzMap.integralCLM ℂ volume).comp (scalarVecMulLeftCLM (U f))) ∧
      (∀ f, U' (embedSchwartz f) = embedSchwartz (U f)) ∧
      (∀ (Λ : SchwartzDual 0 ℂ) (g : 𝓢(EuclideanSpace ℝ (Fin 0), ℂ)),
        U' (Λ.comp (scalarVecConvRightCLM (reflectCLM _ ℂ g))) =
          (U' Λ).comp (scalarVecConvRightCLM (reflectCLM _ ℂ (U g)))) ∧
      (∀ (Λ : SchwartzDual 0 ℂ) (g : 𝓢(EuclideanSpace ℝ (Fin 0), ℂ)),
        U' (Λ.comp (scalarVecMulLeftCLM g)) =
          (U' Λ).comp (scalarVecMulLeftCLM (U g))) ∧
      ¬ ∃ B : EuclideanSpace ℝ (Fin 0) →L[ℝ] EuclideanSpace ℝ (Fin 0),
        (∀ f x, U f x = f (B x)) ∨ (∀ f x, U f x = starRingEnd ℂ (f (B x))) := by
  have hconj (z : ℂ) :
      Complex.conjNormMulChar (starRingEnd ℂ z) = starRingEnd ℂ (Complex.conjNormMulChar z) := by
    simp [Complex.conjNormMulChar_apply_eq]
  refine ⟨dimZeroU, dimZeroU', dimZeroU_bijective, dimZeroU'_bijective,
    fun f ↦ ?_, fun f ↦ ?_, fun Λ g ↦ ?_, fun Λ g ↦ ?_, ?_⟩
  · ext φ
    simp only [dimZeroU', dimZeroU, ContinuousLinearMap.comp_apply,
      SchwartzMap.integralCLM_apply, scalarVecMulLeftCLM_apply, smul_apply,
      deltaVec_apply, RCLike.inner_apply, map_one, mul_one]
    rw [integral_E0, integral_E0]; simp [scalarVecMul_apply, constSchwartz0_apply, mul_comm]
  · ext φ
    simp only [dimZeroU', dimZeroU, embedSchwartz_apply, smul_apply,
      deltaVec_apply, RCLike.inner_apply, map_one, mul_one]
    rw [integral_E0, integral_E0, constSchwartz0_apply, constSchwartz0_apply, one_mul,
      hconj, smul_eq_mul, mul_comm]
  · ext φ
    simp only [dimZeroU', dimZeroU, ContinuousLinearMap.comp_apply, scalarVecConvRightCLM_apply,
      smul_apply, deltaVec_apply, RCLike.inner_apply, map_one, mul_one, smul_eq_mul]
    rw [dual0_apply Λ, scalarVecConv_E0, scalarVecConv_E0, reflectCLM_apply, reflectCLM_apply,
      neg_zero, constSchwartz0_apply, constSchwartz0_apply, mul_one, Complex.conjNormMulChar_mul]
    ring
  · ext φ
    simp only [dimZeroU', dimZeroU, ContinuousLinearMap.comp_apply,
      scalarVecMulLeftCLM_apply, smul_apply, deltaVec_apply, RCLike.inner_apply, map_one, mul_one,
      scalarVecMul_apply, constSchwartz0_apply, smul_eq_mul]
    rw [dual0_apply Λ, scalarVecMul_apply, constSchwartz0_apply, smul_eq_mul, one_mul,
      Complex.conjNormMulChar_mul]; ring
  · rintro ⟨B, h1 | h2⟩
    · have h := h1 (constSchwartz0 2) 0
      rw [dimZeroU_two, constSchwartz0_apply] at h; norm_num at h
    · have h := h2 (constSchwartz0 2) 0
      rw [dimZeroU_two, constSchwartz0_apply, map_ofNat] at h; norm_num at h

/-- At dimension `n = 0`, there exist bijections `T` on `S(ℝ^0)` and `T'` on `S'(ℝ^0)` extending
`T` and exchanging convolution with pointwise multiplication, yet `T` is neither
`f ↦ 𝓕 (f ∘ B)` nor `f ↦ conj (𝓕 (f ∘ B))` for any `B : ℝ^0 ≃L[ℝ] ℝ^0`. -/
theorem erratum_alesker_dim_zero :
    ∃ (T : 𝓢(EuclideanSpace ℝ (Fin 0), ℂ) → 𝓢(EuclideanSpace ℝ (Fin 0), ℂ))
      (T' : SchwartzDual 0 ℂ → SchwartzDual 0 ℂ),
      Function.Bijective T ∧ Function.Bijective T' ∧
      (∀ f, T' ((SchwartzMap.integralCLM ℂ volume).comp (scalarVecMulLeftCLM f)) =
        (SchwartzMap.integralCLM ℂ volume).comp (scalarVecMulLeftCLM (T f))) ∧
      (∀ f, T' (embedSchwartz f) = embedSchwartz (T f)) ∧
      (∀ (Λ : SchwartzDual 0 ℂ) (g : 𝓢(EuclideanSpace ℝ (Fin 0), ℂ)),
        T' (Λ.comp (scalarVecConvRightCLM (reflectCLM _ ℂ g))) =
          (T' Λ).comp (scalarVecMulLeftCLM (T g))) ∧
      (∀ (Λ : SchwartzDual 0 ℂ) (g : 𝓢(EuclideanSpace ℝ (Fin 0), ℂ)),
        T' (Λ.comp (scalarVecMulLeftCLM g)) =
          (T' Λ).comp (scalarVecConvRightCLM (reflectCLM _ ℂ (T g)))) ∧
      ¬ ∃ B : EuclideanSpace ℝ (Fin 0) ≃L[ℝ] EuclideanSpace ℝ (Fin 0),
        (∀ f x, T f x = 𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ B f) x) ∨
        (∀ f x, T f x =
          starRingEnd ℂ (𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ B f) x)) := by
  obtain ⟨U, U', hU, hU', hemb1, hemb2, hconv, hmul, hno⟩ := erratum_alesker_dim_zero_th12
  have hconv_eq_mul : ∀ g : 𝓢(E0, ℂ),
      scalarVecConvRightCLM (reflectCLM _ ℂ g) = scalarVecMulLeftCLM g := by
    intro g; ext φ x
    rw [scalarVecConvRightCLM_apply, scalarVecMulLeftCLM_apply, scalarVecConv_E0,
      reflectCLM_apply, neg_zero, scalarVecMul_apply, smul_eq_mul, Subsingleton.elim x 0,
      mul_comm]
  refine ⟨U, U', hU, hU', hemb1, hemb2, fun Λ g ↦ by rw [hconv, hconv_eq_mul],
    fun Λ g ↦ by rw [hmul, ← hconv_eq_mul], ?_⟩
  rintro ⟨B, h1 | h2⟩
  · exact hno ⟨B.toContinuousLinearMap, Or.inl fun f x ↦ by rw [h1 f x, fourier_E0]; rfl⟩
  · exact hno ⟨B.toContinuousLinearMap, Or.inr fun f x ↦ by rw [h2 f x, fourier_E0]; rfl⟩

end DimZeroAlesker

/-! ### 3. Discrete Scalar Characterization at `n = 1` -/

/-- For `n = 1`, the identity map on `ZMod 1 → ℂ` satisfies all hypotheses of the discrete scalar
Fourier characterization, while the index range `Finset.Ico 1 1` (`{1, ..., n - 1}`) is empty. -/
theorem erratum_disc_jaming_n1 :
    let T : (ZMod 1 → ℂ) → (ZMod 1 → ℂ) := id
    Function.Bijective T ∧ Continuous (fun c : ℂ ↦ T (discConst c)) ∧
    (∀ a b : ZMod 1 → ℂ, T (a * b) = ((1 : ℕ) : ℂ)⁻¹ • discScalarSelfConv (T a) (T b)) ∧
    (∀ a b : ZMod 1 → ℂ, T (discScalarSelfConv a b) = T a * T b) ∧
    ¬ ∃ η ∈ Finset.Ico 1 1, Nat.Coprime η 1 ∧
      ((∀ (j : ZMod 1) (a : ZMod 1 → ℂ), T a ((η : ZMod 1) * j) = ZMod.dft a j) ∨
       (∀ (j : ZMod 1) (a : ZMod 1 → ℂ),
         T a ((η : ZMod 1) * j) = starRingEnd ℂ (ZMod.dft a j))) := by
  have hconv : ∀ a b : ZMod 1 → ℂ, discScalarSelfConv a b = a * b := fun a b ↦ by
    ext l; rw [discScalarSelfConv_apply, Pi.mul_apply, Fintype.sum_subsingleton _ 0,
      Subsingleton.elim (0 : ZMod 1) l, Subsingleton.elim (l - l) l]
  refine ⟨Function.bijective_id, continuous_pi fun _ ↦ continuous_id, fun a b ↦ by simp [hconv],
    hconv, fun ⟨η, hη, _⟩ ↦ by simp at hη⟩

/-! ### 4. Even-Order Counterexample to the Main Discrete Characterization -/

section EvenMainDiscrete

private theorem dft_discConv {n : ℕ} [NeZero n] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (a b : ZMod n → H) :
    ZMod.dft (discConv a b) = discProd (ZMod.dft a) (ZMod.dft b) := by
  ext k; rw [ZMod.dft_apply, discProd_apply, ZMod.dft_apply, ZMod.dft_apply, inner_sum]
  simp_rw [discConv_apply, smul_eq_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [sum_inner]; refine Fintype.sum_equiv (Equiv.subRight s) _ _ fun j ↦ ?_
  simp only [Equiv.subRight_apply]
  have hconj : starRingEnd ℂ (ZMod.stdAddChar (-((j - s) * (-k)))) =
      ZMod.stdAddChar (-((j - s) * k)) := by
    rw [mul_neg, neg_neg, ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv]
    exact (Circle.coe_inv_eq_conj (ZMod.toCircle ((j - s) * k))).symm
  have hidx : -(j * k) = -((j - s) * k) + -(s * k) := by ring
  rw [inner_smul_left, inner_smul_right, hconj, ← mul_assoc, ← AddChar.map_add_eq_mul, ← hidx]

private theorem dft_discScalarConv {n : ℕ} [NeZero n] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (φ : ZMod n → ℂ) (c : ZMod n → H) :
    ZMod.dft (discScalarConv φ c) = discScalarMul (ZMod.dft φ) (ZMod.dft c) := by
  ext k; rw [ZMod.dft_apply, discScalarMul_apply, ZMod.dft_apply, ZMod.dft_apply, Finset.sum_smul]
  simp_rw [discScalarConv_apply, Finset.smul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ Fintype.sum_equiv (Equiv.subRight s) _ _ fun j ↦ ?_
  simp only [Equiv.subRight_apply]
  have hidx : -(j * k) = -(s * k) + -((j - s) * k) := by ring
  rw [smul_smul, smul_smul, smul_eq_mul, hidx, AddChar.map_add_eq_mul]; congr 1; ring

private theorem dft_tripleProd {n : ℕ} [NeZero n] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (a b c : ZMod n → H) :
    ZMod.dft (discScalarMul (discProd a b) c) =
      (((n : ℂ) ^ 2)⁻¹) • discScalarConv (discConv (ZMod.dft a) (ZMod.dft b)) (ZMod.dft c) := by
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  apply ZMod.dft.injective
  rw [map_smul, dft_discScalarConv, dft_discConv, ZMod.dft_dft, ZMod.dft_dft, ZMod.dft_dft,
    ZMod.dft_dft]
  ext l; simp only [Pi.smul_apply, discScalarMul_apply, discProd_apply, neg_neg, inner_smul_left,
    inner_smul_right, Complex.conj_natCast]
  rw [smul_smul, smul_smul, smul_smul]; congr 1; field_simp [hn_ne]

/-- For every even order `n = 2 * m ≥ 2`, there exists a continuous bijection `U` on
`ZMod (2 * m) → H` preserving orthogonality, mapping `discDelta 0 (e k)` to a constant, and
intertwining `(×)■` and `(*)⊙` with the factor `((2 * m)^2)⁻¹`, yet failing the inner-product
conclusion of the main discrete characterization for every unit `η : (ZMod (2 * m))ˣ`. -/
theorem erratum_main_discrete_even_counterexample (m : ℕ) [NeZero m] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (e : HilbertBasis ℕ ℂ H) :
    let _ : NeZero (2 * m) := ⟨mul_ne_zero two_ne_zero (NeZero.ne m)⟩
    ∃ U : (ZMod (2 * m) → H) → (ZMod (2 * m) → H),
      Function.Bijective U ∧
      (∀ k : ℕ, Continuous (fun c : ℂ ↦ U (discDelta 0 (c • e k)))) ∧
      (∀ k : ℕ, Continuous (fun c : ℂ ↦ U (discConst (c • e k)))) ∧
      (∀ k : ℕ, ∃ v : H, U (discDelta 0 (e k)) = discConst v) ∧
      (∀ a b c : ZMod (2 * m) → H,
        U (discScalarMul (discProd a b) c) =
          (((2 * m : ℕ) : ℂ) ^ 2)⁻¹ • discScalarConv (discConv (U a) (U b)) (U c)) ∧
      (∀ a b c : ZMod (2 * m) → H,
        U (discScalarConv (discConv a b) c) = discScalarMul (discProd (U a) (U b)) (U c)) ∧
      (∀ (a : ZMod (2 * m) → H) (k : ℕ), DiscOrthoTo a (e k) → DiscOrthoTo (U a) (e k)) ∧
      ¬ ∃ η : (ZMod (2 * m))ˣ,
        (∀ a b j, inner ℂ (U b (η.val * j)) (U a (η.val * j)) =
          inner ℂ (ZMod.dft b j) (ZMod.dft a j)) ∨
        (∀ a b j, inner ℂ (U b (η.val * j)) (U a (η.val * j)) =
          inner ℂ (ZMod.dft a j) (ZMod.dft b j)) := by
  have : NeZero (2 * m) := ⟨mul_ne_zero two_ne_zero (NeZero.ne m)⟩
  have hdft_delta0 : ∀ v : H, ZMod.dft (discDelta (0 : ZMod (2 * m)) v) = discConst v := by
    intro v; ext l; rw [ZMod.dft_apply, Finset.sum_eq_single 0]
    · simp [discDelta_apply, discConst_apply]
    · intro x _ hx; simp [discDelta_apply, hx]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  have heven_smul : ∀ (z : ℂ) (f : ZMod (2 * m) → H),
      evenHalfShift m (z • f) = z • evenHalfShift m f := by
    intro z f
    have hmul : ∀ g : ZMod (2 * m) → H,
        discScalarMul (discProd (discConst (z • e 0)) (discConst (e 0))) g = z • g := by
      intro g; ext j
      simp [discScalarMul_apply, discProd_apply, discConst_apply, inner_smul_right,
        e.orthonormal.1 0]
    have h := evenHalfShift_tripleProd (m := m) (discConst (z • e 0)) (discConst (e 0)) f
    rwa [evenHalfShift_discConst, evenHalfShift_discConst, hmul, hmul] at h
  refine ⟨fun a ↦ evenHalfShift m (ZMod.dft a),
    (evenHalfShift_bijective m).comp ZMod.dft.bijective, fun k ↦ ?_, fun k ↦ ?_,
    fun k ↦ ⟨e k, by dsimp only; rw [hdft_delta0, evenHalfShift_discConst]⟩,
    fun a b c ↦ ?_, fun a b c ↦ ?_, fun a k ha ↦ ?_, ?_⟩
  · have hEq : (fun c : ℂ ↦ evenHalfShift m (ZMod.dft (discDelta 0 (c • e k)))) =
        fun c : ℂ ↦ fun _ ↦ c • e k := by
      ext c j; rw [hdft_delta0, evenHalfShift_discConst, discConst_apply]
    dsimp only; rw [hEq]; exact continuous_pi fun _ ↦ continuous_id.smul continuous_const
  · have hEq : (fun c : ℂ ↦ evenHalfShift m (ZMod.dft (discConst (c • e k)))) =
        fun c : ℂ ↦ c • evenHalfShift m (ZMod.dft (discConst (e k))) := by
      ext c j
      have hsmul : discConst (n := 2 * m) (c • e k) = c • discConst (e k) := rfl
      rw [hsmul, map_smul, heven_smul]
    dsimp only; rw [hEq]; exact continuous_pi fun j ↦ continuous_id.smul continuous_const
  · dsimp only
    rw [dft_tripleProd, Nat.cast_mul, Nat.cast_ofNat, heven_smul, evenHalfShift_tripleConv]
  · dsimp only; rw [dft_discScalarConv, dft_discConv, evenHalfShift_tripleProd]
  · refine evenHalfShift_ortho fun l ↦ ?_
    rw [ZMod.dft_apply, inner_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [inner_smul_right, ha j, mul_zero]
  · obtain ⟨_, _, _, _, _, _, hno⟩ := erratum_T4_4_even_counterexample m e
    rintro ⟨η, h1 | h2⟩
    · refine hno ⟨η, Or.inl fun a b j ↦ ?_⟩
      obtain ⟨a', rfl⟩ := ZMod.dft.surjective a; obtain ⟨b', rfl⟩ := ZMod.dft.surjective b
      exact h1 a' b' j
    · refine hno ⟨η, Or.inr fun a b j ↦ ?_⟩
      obtain ⟨a', rfl⟩ := ZMod.dft.surjective a; obtain ⟨b', rfl⟩ := ZMod.dft.surjective b
      exact h2 a' b' j

/-- Even-order counterexample to `cor_main_discrete` (`L1711-1721`) and `th_intro_discrete`
(`L284-315`): for every `n = 2 * m ≥ 2`, `U = evenHalfShift m ∘ ZMod.dft` additionally satisfies
`U (discDelta 0 (e k)) = discConst (e k)` for all `k`, yet fails the vector-level DFT
characterization conclusion for every unit `η : (ZMod (2 * m))ˣ`. -/
theorem erratum_cor_main_discrete_even_counterexample (m : ℕ) [NeZero m] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (e : HilbertBasis ℕ ℂ H) :
    let _ : NeZero (2 * m) := ⟨mul_ne_zero two_ne_zero (NeZero.ne m)⟩
    ∃ U : (ZMod (2 * m) → H) → (ZMod (2 * m) → H),
      Function.Bijective U ∧
      (∀ k : ℕ, Continuous (fun c : ℂ ↦ U (discDelta 0 (c • e k)))) ∧
      (∀ a b c : ZMod (2 * m) → H,
        U (discScalarMul (discProd a b) c) =
          (((2 * m : ℕ) : ℂ) ^ 2)⁻¹ • discScalarConv (discConv (U a) (U b)) (U c)) ∧
      (∀ a b c : ZMod (2 * m) → H,
        U (discScalarConv (discConv a b) c) = discScalarMul (discProd (U a) (U b)) (U c)) ∧
      (∀ (a : ZMod (2 * m) → H) (k : ℕ), DiscOrthoTo a (e k) → DiscOrthoTo (U a) (e k)) ∧
      (∀ k : ℕ, U (discDelta 0 (e k)) = discConst (e k)) ∧
      ¬ ∃ η : (ZMod (2 * m))ˣ,
        (∀ (a : ZMod (2 * m) → H) (j : ZMod (2 * m)), U a (η.val * j) = ZMod.dft a j) ∨
        (∀ (a : ZMod (2 * m) → H) (j : ZMod (2 * m)),
          U a (η.val * j) = ∑' k : ℕ, starRingEnd ℂ (inner ℂ (e k) (ZMod.dft a j)) • e k) := by
  have : NeZero (2 * m) := ⟨mul_ne_zero two_ne_zero (NeZero.ne m)⟩
  have hdft_delta0 : ∀ v : H, ZMod.dft (discDelta (0 : ZMod (2 * m)) v) = discConst v := by
    intro v; ext l; rw [ZMod.dft_apply, Finset.sum_eq_single 0]
    · simp [discDelta_apply, discConst_apply]
    · intro x _ hx; simp [discDelta_apply, hx]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  have heven_smul : ∀ (z : ℂ) (f : ZMod (2 * m) → H),
      evenHalfShift m (z • f) = z • evenHalfShift m f := by
    intro z f
    have hmul : ∀ g : ZMod (2 * m) → H,
        discScalarMul (discProd (discConst (z • e 0)) (discConst (e 0))) g = z • g := by
      intro g; ext j
      simp [discScalarMul_apply, discProd_apply, discConst_apply, inner_smul_right,
        e.orthonormal.1 0]
    have h := evenHalfShift_tripleProd (m := m) (discConst (z • e 0)) (discConst (e 0)) f
    rwa [evenHalfShift_discConst, evenHalfShift_discConst, hmul, hmul] at h
  refine ⟨fun a ↦ evenHalfShift m (ZMod.dft a),
    (evenHalfShift_bijective m).comp ZMod.dft.bijective, fun k ↦ ?_, fun a b c ↦ ?_,
    fun a b c ↦ ?_, fun a k ha ↦ ?_, fun k ↦ ?_, ?_⟩
  · have hEq : (fun c : ℂ ↦ evenHalfShift m (ZMod.dft (discDelta 0 (c • e k)))) =
        fun c : ℂ ↦ fun _ ↦ c • e k := by
      ext c j; rw [hdft_delta0, evenHalfShift_discConst, discConst_apply]
    dsimp only; rw [hEq]; exact continuous_pi fun _ ↦ continuous_id.smul continuous_const
  · dsimp only
    rw [dft_tripleProd, Nat.cast_mul, Nat.cast_ofNat, heven_smul, evenHalfShift_tripleConv]
  · dsimp only; rw [dft_discScalarConv, dft_discConv, evenHalfShift_tripleProd]
  · refine evenHalfShift_ortho fun l ↦ ?_
    rw [ZMod.dft_apply, inner_sum]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [inner_smul_right, ha j, mul_zero]
  · dsimp only; rw [hdft_delta0, evenHalfShift_discConst]
  · have hm_lt : m < 2 * m := by have := NeZero.pos m; omega
    have hm_ne : (m : ZMod (2 * m)) ≠ 0 := by
      intro h
      have hv := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt hm_lt, ZMod.val_zero] at hv
      exact NeZero.ne m hv
    have hneg_m_ne : -(m : ZMod (2 * m)) ≠ 0 := neg_ne_zero.mpr hm_ne
    have he0_ne : e 0 ≠ 0 := fun h0 ↦ by
      have hn := e.orthonormal.1 0; rw [h0, norm_zero] at hn; exact zero_ne_one hn
    let a : ZMod (2 * m) → H := ZMod.dft.symm (discDelta 0 (e 0))
    have ha_dft : ZMod.dft a = discDelta 0 (e 0) := ZMod.dft.apply_symm_apply _
    have hlhs_zero : ∀ η : (ZMod (2 * m))ˣ,
        evenHalfShift m (ZMod.dft a) (η.val * 0) = 0 := fun η ↦ by
      rw [evenHalfShift_apply, mul_zero, zero_sub, ha_dft, discDelta_apply]
      simp [hneg_m_ne]
    rintro ⟨η, h1 | h2⟩
    · have h0 := h1 a 0
      dsimp only at h0
      rw [hlhs_zero η, ha_dft, discDelta_apply] at h0
      simp only [↓reduceIte] at h0
      exact he0_ne h0.symm
    · have h0 := h2 a 0
      dsimp only at h0
      rw [hlhs_zero η, ha_dft, discDelta_apply] at h0
      simp only [↓reduceIte] at h0
      have htsum : (∑' k : ℕ, starRingEnd ℂ (inner ℂ (e k) (e 0)) • e k) = e 0 := by
        rw [tsum_eq_single 0]
        · have hi : inner ℂ (e 0) (e 0) = (1 : ℂ) := by
            rw [inner_self_eq_norm_sq_to_K, e.orthonormal.1 0]; norm_num
          rw [hi, map_one, one_smul]
        · intro k hk; simp [e.orthonormal.2 hk]
      rw [htsum] at h0
      exact he0_ne h0.symm

end EvenMainDiscrete

end Papers.arxiv_2610_36957
