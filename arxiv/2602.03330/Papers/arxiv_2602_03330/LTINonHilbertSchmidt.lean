module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Kennerberg, "An Extremal
   Reconstruction Principle under Covariance Domination", arXiv:2602.03330v2,
   https://arxiv.org/abs/2602.03330. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03330.LTISymbolMinimizer
public import TauCeti.Analysis.Fourier.L2Multiplier
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

/-!
# Full-Line Translation-Invariant Operators Are Never Nonzero Hilbert–Schmidt

Formalizes the full-line non-Hilbert–Schmidt obstruction for translation-invariant operators
(related to Example 3.3 `ex:LTI`, `SIMA__11_.tex`) and the connected end-to-end witness of
`arXiv:2602.03330v2` under standard Lean axioms:

1. **Unitary translation on $L^2(\mathbb{R}; \mathbb{K})$** (`translateLpLinearIsometry`,
   `translateLpLinearIsometry_apply_ae`).
2. **General translation-commutation obstruction**
   (`hilbertSchmidtEnergy_eq_top_of_translation_commute`,
   `not_isHilbertSchmidt_of_translation_commute`): any nonzero bounded linear operator on
   $L^2(\mathbb{R}; \mathbb{K})$ commuting with all translations has infinite Hilbert–Schmidt
   energy and is not Hilbert–Schmidt.
3. **Full-line $L^1$-convolution operators** (`fullLineConvOp`, `fullLineConvOp_ae`,
   `norm_fullLineConvOp_le`, `fullLineConvOp_commute_translate`,
   `hilbertSchmidtEnergy_fullLineConvOp_eq_top`, `not_isHilbertSchmidt_fullLineConvOp`):
   convolution by any a.e.-nonzero $L^1(\mathbb{R})$ kernel is bounded on $L^2(\mathbb{R})$
   but never Hilbert–Schmidt.
4. **Full-line $L^2$ Fourier multipliers** (`memLp_char`, `fourier_translateLpLinearIsometry`,
   `fourierMultiplierCLM_commute_translate`, `hilbertSchmidtEnergy_fourierMultiplierCLM_eq_top_iff`,
   `not_isHilbertSchmidt_fourierMultiplierCLM_iff`): a bounded Fourier multiplier on
   $L^2(\mathbb{R}; \mathbb{C})$ has infinite Hilbert–Schmidt energy (equivalently, fails to be
   Hilbert–Schmidt) if and only if its $L^\infty$ symbol is nonzero.
5. **Connected end-to-end LTI/WSS witness** (`smulWSSProcess`, `exists_lti_system_witness`).
-/

public section
noncomputable section

namespace Papers.arxiv_2602_03330

open ComplexConjugate Filter FourierTransform MeasureTheory Set Topology
open scoped Convolution ENNReal InnerProduct InnerProductSpace SchwartzMap

/-! ### Part 1: Unitary translation on $L^2(\mathbb{R}; \mathbb{K})$ -/

/-- Translation linear isometry equivalence $(U_a f)(t) = f(t + a)$ on
$L^2(\mathbb{R}; \mathbb{K})$. -/
def translateLpLinearIsometry (𝕜 : Type*) [RCLike 𝕜] (a : ℝ) :
    Lp (α := ℝ) 𝕜 2 volume ≃ₗᵢ[𝕜] Lp (α := ℝ) 𝕜 2 volume :=
  MeasureTheory.Lp.compMeasurePreservingₗᵢEquiv 𝕜
    (measurePreserving_add_right volume a)
    (measurePreserving_add_right volume (-a))
    (Eventually.of_forall fun x : ℝ ↦ by simp)

/-- Almost-everywhere evaluation of `translateLpLinearIsometry`:
$(U_a f)(t) = f(t + a)$ for almost every $t \in \mathbb{R}$. -/
theorem translateLpLinearIsometry_apply_ae (𝕜 : Type*) [RCLike 𝕜] (a : ℝ)
    (f : Lp (α := ℝ) 𝕜 2 volume) :
    (translateLpLinearIsometry 𝕜 a f : ℝ → 𝕜) =ᵐ[volume] fun t ↦ f (t + a) :=
  MeasureTheory.Lp.coeFn_compMeasurePreservingₗᵢEquiv 𝕜
    (measurePreserving_add_right volume a)
    (measurePreserving_add_right volume (-a))
    (Eventually.of_forall fun x : ℝ ↦ by simp) f

/-! ### Part 2: Nonzero translation-invariant operators are not Hilbert–Schmidt -/

private lemma norm_sq_Lp_eq_integral {𝕜 : Type*} [RCLike 𝕜] (f : Lp (α := ℝ) 𝕜 2 volume) :
    ‖f‖ ^ 2 = ∫ t : ℝ, ‖f t‖ ^ 2 ∂volume := by
  have h1 : ‖f‖ ^ 2 = RCLike.re ⟪f, f⟫_𝕜 := by
    rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  rw [h1, L2.inner_def]
  have hcomm := (RCLike.reCLM (K := 𝕜)).integral_comp_comm (L2.integrable_inner f f)
  change RCLike.reCLM (∫ t : ℝ, ⟪f t, f t⟫_𝕜 ∂volume) = _
  rw [← hcomm]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only [RCLike.reCLM_apply]
  rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]

private lemma exists_compact_support_apply_ne_zero {𝕜 : Type*} [RCLike 𝕜]
    {T : Lp (α := ℝ) 𝕜 2 volume →L[𝕜] Lp (α := ℝ) 𝕜 2 volume} (hT : T ≠ 0) :
    ∃ (M : ℕ) (g : Lp (α := ℝ) 𝕜 2 volume),
      T g ≠ 0 ∧ ∀ᵐ t ∂volume, t ∉ Icc (-(M : ℝ)) (M : ℝ) → g t = 0 := by
  have hne : ∃ g₀ : Lp (α := ℝ) 𝕜 2 volume, T g₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hT (ContinuousLinearMap.ext hall)
  rcases hne with ⟨g₀, hg₀⟩
  let trunc (M : ℕ) : ℝ → 𝕜 := (Icc (-(M : ℝ)) (M : ℝ)).indicator g₀
  have hmem (M : ℕ) : MemLp (trunc M) 2 volume :=
    (Lp.memLp g₀).indicator measurableSet_Icc.nullMeasurableSet
  let g (M : ℕ) : Lp (α := ℝ) 𝕜 2 volume := (hmem M).toLp (trunc M)
  have hdiff_sq (M : ℕ) :
      ‖g M - g₀‖ ^ 2 = ∫ t : ℝ, ‖trunc M t - g₀ t‖ ^ 2 ∂volume := by
    rw [norm_sq_Lp_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (g M) g₀, (hmem M).coeFn_toLp] with t hsub hto
    rw [hsub, Pi.sub_apply, hto]
  have hbound_int : Integrable (fun t : ℝ ↦ ‖g₀ t‖ ^ 2) volume :=
    (Lp.memLp g₀).norm.integrable_sq
  have htend_sq : Tendsto (fun M : ℕ ↦ ‖g M - g₀‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [hdiff_sq]
    have htend := tendsto_integral_of_dominated_convergence
      (F := fun (M : ℕ) (t : ℝ) ↦ ‖trunc M t - g₀ t‖ ^ 2)
      (f := fun _ : ℝ ↦ (0 : ℝ))
      (bound := fun t : ℝ ↦ ‖g₀ t‖ ^ 2)
      (fun M ↦ ((hmem M).aestronglyMeasurable.sub (Lp.aestronglyMeasurable g₀)).norm.pow 2)
      hbound_int
      (fun M ↦ Eventually.of_forall fun t ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        by_cases ht : t ∈ Icc (-(M : ℝ)) (M : ℝ)
        · simp [trunc, ht]
        · simp [trunc, ht])
      (Eventually.of_forall fun t ↦ by
        refine tendsto_atTop_of_eventually_const (i₀ := ⌈|t|⌉₊) fun M hM ↦ ?_
        have hle : |t| ≤ (M : ℝ) := (Nat.le_ceil |t|).trans (Nat.cast_le.mpr hM)
        have ht : t ∈ Icc (-(M : ℝ)) (M : ℝ) := abs_le.mp hle
        simp [trunc, ht])
    simpa only [integral_zero] using htend
  have htend_norm : Tendsto (fun M : ℕ ↦ ‖g M - g₀‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp htend_sq
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt
  have htend_g : Tendsto g atTop (𝓝 g₀) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr htend_norm
  have htend_Tg : Tendsto (fun M : ℕ ↦ T (g M)) atTop (𝓝 (T g₀)) :=
    (T.continuous.tendsto g₀).comp htend_g
  have hev : ∀ᶠ M : ℕ in atTop, T (g M) ≠ 0 :=
    htend_Tg.eventually (isOpen_ne.mem_nhds hg₀)
  rcases hev.exists with ⟨M, hM⟩
  refine ⟨M, g M, hM, ?_⟩
  filter_upwards [(hmem M).coeFn_toLp] with t ht hnot
  rw [ht]
  exact indicator_of_notMem hnot _

private lemma enorm_sq_sum_inner_le {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {v : ℕ → E} (hv : Orthonormal 𝕜 v) (K : ℕ) (x : E) :
    (∑ k ∈ Finset.range K, ‖⟪v k, x⟫_𝕜‖ₑ ^ 2) ≤ ‖x‖ₑ ^ 2 := by
  have hreal : (∑ k ∈ Finset.range K, ‖⟪v k, x⟫_𝕜‖ ^ 2) ≤ ‖x‖ ^ 2 :=
    hv.sum_inner_products_le (s := Finset.range K) x
  have hof : ENNReal.ofReal (∑ k ∈ Finset.range K, ‖⟪v k, x⟫_𝕜‖ ^ 2) ≤
      ENNReal.ofReal (‖x‖ ^ 2) := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _),
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] at hof
  simpa only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using hof

/-- Any nonzero bounded linear operator on $L^2(\mathbb{R}; \mathbb{K})$ that commutes with all
translations has infinite Hilbert–Schmidt energy with respect to every Hilbert basis. -/
theorem hilbertSchmidtEnergy_eq_top_of_translation_commute {𝕜 ι : Type*} [RCLike 𝕜]
    {T : Lp (α := ℝ) 𝕜 2 volume →L[𝕜] Lp (α := ℝ) 𝕜 2 volume}
    (hcomm : ∀ (a : ℝ) (f : Lp (α := ℝ) 𝕜 2 volume),
      T (translateLpLinearIsometry 𝕜 a f) = translateLpLinearIsometry 𝕜 a (T f))
    (hT : T ≠ 0) (b : HilbertBasis ι 𝕜 (Lp (α := ℝ) 𝕜 2 volume)) :
    T.hilbertSchmidtEnergy b = ⊤ := by
  rcases exists_compact_support_apply_ne_zero hT with ⟨M, g₁, hTg₁, hsupp₁⟩
  have hg₁_ne : g₁ ≠ 0 := fun h0 ↦ hTg₁ (by rw [h0, map_zero])
  have hnorm_pos : 0 < ‖g₁‖ := norm_pos_iff.mpr hg₁_ne
  let c : 𝕜 := ((‖g₁‖⁻¹ : ℝ) : 𝕜)
  let e₀ : Lp (α := ℝ) 𝕜 2 volume := c • g₁
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hnorm_pos),
      inv_mul_cancel₀ hnorm_pos.ne']
  have hTe₀_ne : T e₀ ≠ 0 := by
    rw [map_smul]
    exact smul_ne_zero (RCLike.ofReal_ne_zero.mpr (inv_ne_zero hnorm_pos.ne')) hTg₁
  have he₀_supp : ∀ᵐ t ∂volume, t ∉ Icc (-(M : ℝ)) (M : ℝ) → e₀ t = 0 := by
    filter_upwards [Lp.coeFn_smul c g₁, hsupp₁] with t hsmul h0 hnot
    rw [hsmul, Pi.smul_apply, h0 hnot, smul_zero]
  let L : ℝ := 2 * (M : ℝ) + 1
  have hL_pos : 0 < L := by positivity
  let e (k : ℕ) : Lp (α := ℝ) 𝕜 2 volume := translateLpLinearIsometry 𝕜 ((k : ℝ) * L) e₀
  have he_ortho : Orthonormal 𝕜 e := by
    rw [orthonormal_iff_ite]
    intro k m
    split_ifs with hkm
    · subst hkm
      rw [inner_self_eq_norm_sq_to_K, LinearIsometryEquiv.norm_map, he₀_norm]
      simp
    · rw [L2.inner_def]
      have hzero_ae : (fun t : ℝ ↦ ⟪e k t, e m t⟫_𝕜) =ᵐ[volume] fun _ ↦ 0 := by
        have hk_s := (measurePreserving_add_right volume ((k : ℝ) * L)).quasiMeasurePreserving.ae
          he₀_supp
        have hm_s := (measurePreserving_add_right volume ((m : ℝ) * L)).quasiMeasurePreserving.ae
          he₀_supp
        filter_upwards [translateLpLinearIsometry_apply_ae 𝕜 ((k : ℝ) * L) e₀,
          translateLpLinearIsometry_apply_ae 𝕜 ((m : ℝ) * L) e₀, hk_s, hm_s] with t hkt hmt hks hms
        rw [hkt, hmt]
        by_cases hk_in : t + (k : ℝ) * L ∈ Icc (-(M : ℝ)) (M : ℝ)
        · have hm_not : t + (m : ℝ) * L ∉ Icc (-(M : ℝ)) (M : ℝ) := by
            intro hm_in
            have hdiff_le : |((k : ℝ) - (m : ℝ)) * L| ≤ 2 * (M : ℝ) := by
              have hsub : ((k : ℝ) - (m : ℝ)) * L = (t + (k : ℝ) * L) - (t + (m : ℝ) * L) := by
                ring
              rw [hsub, abs_le]
              constructor <;> linarith [hk_in.1, hk_in.2, hm_in.1, hm_in.2]
            have hge : 1 ≤ |(k : ℝ) - (m : ℝ)| := by
              have hne_int : (k : ℤ) ≠ (m : ℤ) := by exact_mod_cast hkm
              have h1 : (1 : ℤ) ≤ |(k : ℤ) - (m : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr hne_int)
              exact_mod_cast h1
            have hL_le : L ≤ |((k : ℝ) - (m : ℝ)) * L| := by
              rw [abs_mul, abs_of_pos hL_pos]
              nlinarith
            linarith
          rw [hms hm_not, inner_zero_right]
        · rw [hks hk_in, inner_zero_left]
      rw [integral_congr_ae hzero_ae, integral_zero]
  have hbound_K (K : ℕ) : (K : ℝ≥0∞) * ‖T e₀‖ₑ ^ 2 ≤ T.hilbertSchmidtEnergy b := by
    have hstep1 : (K : ℝ≥0∞) * ‖T e₀‖ₑ ^ 2 =
        ∑ k ∈ Finset.range K, ∑' j : ι, ‖⟪b j, T (e k)⟫_𝕜‖ₑ ^ 2 := by
      have hterm (k : ℕ) : ‖T e₀‖ₑ ^ 2 = ∑' j : ι, ‖⟪b j, T (e k)⟫_𝕜‖ₑ ^ 2 := by
        rw [HilbertBasis.tsum_enorm_sq_inner b (T (e k)), hcomm ((k : ℝ) * L) e₀,
          LinearIsometryEquiv.eNorm_map]
      simp_rw [← hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hstep1, ← Summable.tsum_finsetSum (fun _ _ ↦ CompleteLattice.summable)]
    calc
      ∑' j : ι, ∑ k ∈ Finset.range K, ‖⟪b j, T (e k)⟫_𝕜‖ₑ ^ 2
          = ∑' j : ι, ∑ k ∈ Finset.range K,
              ‖⟪e k, (ContinuousLinearMap.adjoint T) (b j)⟫_𝕜‖ₑ ^ 2 := by
            refine tsum_congr fun j ↦ Finset.sum_congr rfl fun k _ ↦ ?_
            rw [← ContinuousLinearMap.adjoint_inner_left T (e k) (b j),
              ← ofReal_norm, ← ofReal_norm, norm_inner_symm]
      _ ≤ ∑' j : ι, ‖(ContinuousLinearMap.adjoint T) (b j)‖ₑ ^ 2 :=
            tsum_le_tsum fun j ↦
              enorm_sq_sum_inner_le he_ortho K ((ContinuousLinearMap.adjoint T) (b j))
      _ = (ContinuousLinearMap.adjoint T).hilbertSchmidtEnergy b :=
            (ContinuousLinearMap.hilbertSchmidtEnergy_def _ b).symm
      _ = T.hilbertSchmidtEnergy b :=
            ContinuousLinearMap.hilbertSchmidtEnergy_adjoint T b b
  by_contra hne_top
  have hc_pos : 0 < ‖T e₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hTe₀_ne)
  obtain ⟨K, hK⟩ := exists_nat_gt ((T.hilbertSchmidtEnergy b).toReal / (‖T e₀‖ ^ 2))
  have hlt : (T.hilbertSchmidtEnergy b).toReal < (K : ℝ) * (‖T e₀‖ ^ 2) :=
    (div_lt_iff₀ hc_pos).mp hK
  have hle_toReal : (K : ℝ) * (‖T e₀‖ ^ 2) ≤ (T.hilbertSchmidtEnergy b).toReal := by
    have hK_le := ENNReal.toReal_mono hne_top (hbound_K K)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow, toReal_eNorm] at hK_le
  linarith

/-- No nonzero bounded linear operator on $L^2(\mathbb{R}; \mathbb{K})$ commuting with all
translations is Hilbert–Schmidt. -/
theorem not_isHilbertSchmidt_of_translation_commute {𝕜 : Type*} [RCLike 𝕜]
    {T : Lp (α := ℝ) 𝕜 2 volume →L[𝕜] Lp (α := ℝ) 𝕜 2 volume}
    (hcomm : ∀ (a : ℝ) (f : Lp (α := ℝ) 𝕜 2 volume),
      T (translateLpLinearIsometry 𝕜 a f) = translateLpLinearIsometry 𝕜 a (T f))
    (hT : T ≠ 0) : ¬ T.IsHilbertSchmidt := by
  obtain ⟨ι, ⟨b⟩⟩ := exists_hilbertBasis 𝕜 (Lp (α := ℝ) 𝕜 2 volume)
  rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top T b, not_not]
  exact hilbertSchmidtEnergy_eq_top_of_translation_commute hcomm hT b

/-! ### Part 3: Full-line $L^1$-convolution operators are never nonzero Hilbert–Schmidt -/

private lemma opENorm_mul_real_le_one : ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ ≤ 1 := by
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_one.mpr <|
    ContinuousLinearMap.opNorm_le_bound₂ (.mul ℝ ℝ) zero_le_one fun _ _ ↦ by simp

private lemma memLp_fullLineConv {κ : ℝ → ℝ} (hκ : Integrable κ volume)
    (u : Lp (α := ℝ) ℝ 2 volume) :
    MemLp (convolution κ u (ContinuousLinearMap.mul ℝ ℝ) volume) 2 volume ∧
    eLpNorm (convolution κ u (ContinuousLinearMap.mul ℝ ℝ) volume) 2 volume ≤
      eLpNorm κ 1 volume * eLpNorm u 2 volume := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  have hle : eLpNorm (convolution κ u L volume) 2 volume ≤
      eLpNorm κ 1 volume * eLpNorm u 2 volume :=
    (eLpNorm_convolution_le L hκ.aestronglyMeasurable (Lp.aestronglyMeasurable u) one_le_two).trans
      <| (by gcongr; exact opENorm_mul_real_le_one :
          ‖L‖ₑ * eLpNorm κ 1 volume * eLpNorm u 2 volume ≤
            1 * eLpNorm κ 1 volume * eLpNorm u 2 volume).trans_eq (by rw [one_mul])
  exact ⟨memLp_iff.mpr (hle.trans_lt (ENNReal.mul_lt_top
    (memLp_iff.mp (memLp_one_iff_integrable.mpr hκ)) (memLp_iff.mp (Lp.memLp u)))), hle⟩

private lemma ae_convolution_exists_of_integrable_memLp_two {κ : ℝ → ℝ} (hκ : Integrable κ volume)
    (u : Lp (α := ℝ) ℝ 2 volume) :
    ∀ᵐ x ∂volume, ConvolutionExistsAt κ u x (ContinuousLinearMap.mul ℝ ℝ) volume := by
  have hκ_aem : AEMeasurable (fun y : ℝ ↦ ‖κ y‖ₑ) volume := hκ.aestronglyMeasurable.eNorm
  have hu_aem : AEMeasurable (fun y : ℝ ↦ ‖u y‖ₑ) volume := (Lp.aestronglyMeasurable u).eNorm
  have hsq_lt :
      ∫⁻ x : ℝ, ((fun y ↦ ‖κ y‖ₑ) ⋆ₗ[volume] (fun y ↦ ‖u y‖ₑ)) x ^ 2 ∂volume < ⊤ := by
    refine (MeasureTheory.lintegral_lconvolution_sq_le hκ_aem hu_aem).trans_lt ?_
    have h1 : ∫⁻ y : ℝ, ‖κ y‖ₑ ∂volume < ⊤ := hκ.2
    have h2 : ∫⁻ x : ℝ, ‖u x‖ₑ ^ 2 ∂volume < ⊤ := by
      have hm := memLp_iff.mp (Lp.memLp u)
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
        (Lp.aestronglyMeasurable u), ENNReal.toReal_ofNat] at hm
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      have htop_rpow : (∫⁻ x : ℝ, ‖u x‖ₑ ^ (2 : ℝ) ∂volume) = ⊤ := by
        convert htop using 1
        exact lintegral_congr fun x ↦ by norm_cast
      rw [htop_rpow, ENNReal.top_rpow_of_pos (by positivity)] at hm
      exact lt_irrefl ⊤ hm
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top h1) h2
  have hae_sq :
      ∀ᵐ x ∂volume, ((fun y ↦ ‖κ y‖ₑ) ⋆ₗ[volume] (fun y ↦ ‖u y‖ₑ)) x ^ 2 < ⊤ :=
    ae_lt_top' (by
      have hmeas : AEMeasurable ((fun y ↦ ‖κ y‖ₑ) ⋆ₗ[volume] (fun y ↦ ‖u y‖ₑ)) volume :=
        MeasureTheory.aemeasurable_lconvolution hκ_aem hu_aem
      exact hmeas.pow_const 2) hsq_lt.ne
  filter_upwards [hae_sq] with x hx
  have hx_lt : ((fun y ↦ ‖κ y‖ₑ) ⋆ₗ[volume] (fun y ↦ ‖u y‖ₑ)) x < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_pow (by norm_num)] at hx
    exact lt_irrefl ⊤ hx
  have hmeas_y : AEStronglyMeasurable (fun y : ℝ ↦ ContinuousLinearMap.mul ℝ ℝ (κ y) (u (x - y)))
      volume := by
    have hu_sub : AEStronglyMeasurable (fun y : ℝ ↦ u (x - y)) volume :=
      (Lp.aestronglyMeasurable u).comp_measurePreserving
        (Measure.measurePreserving_sub_left volume x)
    exact hκ.aestronglyMeasurable.mul hu_sub
  refine ⟨hmeas_y, ?_⟩
  rw [HasFiniteIntegral]
  refine lt_of_le_of_lt (le_of_eq ?_) hx_lt
  rw [MeasureTheory.lconvolution_def]
  refine lintegral_congr fun y ↦ ?_
  simp only [ContinuousLinearMap.mul_apply', eNorm_mul, neg_add_eq_sub]

private lemma toReal_eLpNorm_one_eq_integral_norm {κ : ℝ → ℝ} (hκ : Integrable κ volume) :
    (eLpNorm κ 1 volume).toReal = ∫ τ : ℝ, ‖κ τ‖ := by
  rw [eLpNorm_one_eq_lintegral_eNorm hκ.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hκ,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]

/-- Bounded linear full-line $L^1$-convolution operator $u \mapsto \kappa * u$ on
$L^2(\mathbb{R}; \mathbb{R})$ induced by an integrable kernel $\kappa \in L^1(\mathbb{R})$. -/
def fullLineConvOp (κ : ℝ → ℝ) (hκ : Integrable κ volume) :
    Lp (α := ℝ) ℝ 2 volume →L[ℝ] Lp (α := ℝ) ℝ 2 volume :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_fullLineConv hκ u).1.toLp
        (MeasureTheory.convolution κ u (ContinuousLinearMap.mul ℝ ℝ) volume)
      map_add' := fun u₁ u₂ ↦ by
        let L := ContinuousLinearMap.mul ℝ ℝ
        rw [Lp.ext_iff]
        let f (u : Lp (α := ℝ) ℝ 2 volume) := (memLp_fullLineConv hκ u).1.toLp
          (convolution κ u L volume)
        have hc := convolution_congr L (EventuallyEq.rfl (f := κ)) (Lp.coeFn_add u₁ u₂)
        filter_upwards [(memLp_fullLineConv hκ (u₁ + u₂)).1.coeFn_toLp,
          Lp.coeFn_add (f u₁) (f u₂), (memLp_fullLineConv hκ u₁).1.coeFn_toLp,
          (memLp_fullLineConv hκ u₂).1.coeFn_toLp,
          ae_convolution_exists_of_integrable_memLp_two hκ u₁,
          ae_convolution_exists_of_integrable_memLp_two hκ u₂] with
          x h12 hadd h1 h2 hc1 hc2
        have hadd' : ((f u₁ + f u₂) : Lp (α := ℝ) ℝ 2 volume) x = f u₁ x + f u₂ x := hadd
        rw [h12, hc, hc1.distrib_add hc2, hadd', h1, h2]
      map_smul' := fun c u ↦ by
        let L := ContinuousLinearMap.mul ℝ ℝ
        rw [Lp.ext_iff]
        let f (v : Lp (α := ℝ) ℝ 2 volume) := (memLp_fullLineConv hκ v).1.toLp
          (convolution κ v L volume)
        have hc := convolution_congr L (EventuallyEq.rfl (f := κ)) (Lp.coeFn_smul c u)
        filter_upwards [(memLp_fullLineConv hκ (c • u)).1.coeFn_toLp,
          Lp.coeFn_smul c (f u), (memLp_fullLineConv hκ u).1.coeFn_toLp] with
          x hcu hsmul hu
        have hsmul' : ((c • f u) : Lp (α := ℝ) ℝ 2 volume) x = c • f u x := hsmul
        rw [hcu, hc, convolution_smul, RingHom.id_apply, hsmul', hu, Pi.smul_apply] }
    (∫ τ : ℝ, ‖κ τ‖) fun u ↦ by
      change ‖(memLp_fullLineConv hκ u).1.toLp _‖ ≤ _
      rw [Lp.norm_toLp]
      have hfin := ENNReal.mul_ne_top (memLp_iff.mp (memLp_one_iff_integrable.mpr hκ)).ne
        (memLp_iff.mp (Lp.memLp u)).ne
      exact (ENNReal.toReal_mono hfin (memLp_fullLineConv hκ u).2).trans_eq <| by
        rw [ENNReal.toReal_mul, toReal_eLpNorm_one_eq_integral_norm hκ, Lp.norm_def]

/-- Almost-everywhere evaluation of `fullLineConvOp`. -/
theorem fullLineConvOp_ae (κ : ℝ → ℝ) (hκ : Integrable κ volume) (u : Lp (α := ℝ) ℝ 2 volume) :
    (fullLineConvOp κ hκ u : ℝ → ℝ) =ᵐ[volume]
      MeasureTheory.convolution κ u (ContinuousLinearMap.mul ℝ ℝ) volume :=
  (memLp_fullLineConv hκ u).1.coeFn_toLp

/-- Young operator-norm bound `‖fullLineConvOp κ hκ‖ ≤ ∫ τ, ‖κ τ‖`. -/
theorem norm_fullLineConvOp_le (κ : ℝ → ℝ) (hκ : Integrable κ volume) :
    ‖fullLineConvOp κ hκ‖ ≤ ∫ τ : ℝ, ‖κ τ‖ :=
  LinearMap.mkContinuous_norm_le _ (integral_nonneg fun _ ↦ norm_nonneg _) _

/-- Full-line $L^1$-convolution commutes with every translation on $L^2(\mathbb{R}; \mathbb{R})$. -/
theorem fullLineConvOp_commute_translate (κ : ℝ → ℝ) (hκ : Integrable κ volume) (a : ℝ)
    (u : Lp (α := ℝ) ℝ 2 volume) :
    fullLineConvOp κ hκ (translateLpLinearIsometry ℝ a u) =
      translateLpLinearIsometry ℝ a (fullLineConvOp κ hκ u) := by
  rw [Lp.ext_iff]
  have hc := convolution_congr (ContinuousLinearMap.mul ℝ ℝ) (EventuallyEq.rfl (f := κ))
    (translateLpLinearIsometry_apply_ae ℝ a u)
  have hshift :
      (fun x : ℝ ↦ (fullLineConvOp κ hκ u) (x + a)) =ᵐ[volume]
        fun x : ℝ ↦ MeasureTheory.convolution κ u (ContinuousLinearMap.mul ℝ ℝ) volume (x + a) :=
    (measurePreserving_add_right volume a).quasiMeasurePreserving.ae_eq_comp
      (fullLineConvOp_ae κ hκ u)
  filter_upwards [fullLineConvOp_ae κ hκ (translateLpLinearIsometry ℝ a u),
    translateLpLinearIsometry_apply_ae ℝ a (fullLineConvOp κ hκ u), hshift] with x hL hR hs
  rw [hL, hc, hR, hs]
  simp only [convolution_def, ContinuousLinearMap.mul_apply']
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  ring_nf

private lemma fullLineConvOp_ne_zero {κ : ℝ → ℝ} (hκ : Integrable κ volume)
    (hκ_ne : ¬ (κ =ᵐ[volume] 0)) : fullLineConvOp κ hκ ≠ 0 := by
  intro hzero
  let g : ℝ → ℝ := fun t ↦ Real.exp (-(t ^ 2) / 2)
  have hg_int : Integrable g volume := by
    have h := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
    refine h.congr (Eventually.of_forall fun t ↦ ?_)
    dsimp only [g]; congr 1; ring
  have hg_mem : MemLp g 2 volume := by
    have hcont : Continuous g := by fun_prop
    rw [memLp_two_iff_integrable_sq hcont.aestronglyMeasurable]
    have h := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)
    refine h.congr (Eventually.of_forall fun t ↦ ?_)
    dsimp only [g]
    rw [pow_two (Real.exp _), ← Real.exp_add]
    congr 1; ring
  let gLp : Lp (α := ℝ) ℝ 2 volume := hg_mem.toLp g
  have hconv_zero :
      (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) =ᵐ[volume] 0 := by
    have h1 : fullLineConvOp κ hκ gLp = 0 := by rw [hzero, zero_apply]
    have h2 : (fullLineConvOp κ hκ gLp : ℝ → ℝ) =ᵐ[volume] 0 := by
      rw [h1]; exact Lp.coeFn_zero ℝ 2 volume
    have hc : MeasureTheory.convolution κ gLp (ContinuousLinearMap.mul ℝ ℝ) volume =
        MeasureTheory.convolution κ g (ContinuousLinearMap.mul ℝ ℝ) volume :=
      convolution_congr (ContinuousLinearMap.mul ℝ ℝ) (EventuallyEq.rfl (f := κ))
        hg_mem.coeFn_toLp
    have hmul_eq :
        MeasureTheory.convolution κ g (ContinuousLinearMap.mul ℝ ℝ) volume =
          (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) := by
      ext x; simp [convolution_def]
    have h3 : MeasureTheory.convolution κ gLp (ContinuousLinearMap.mul ℝ ℝ) volume =ᵐ[volume] 0 :=
      (fullLineConvOp_ae κ hκ gLp).symm.trans h2
    rwa [hc, hmul_eq] at h3
  have hfour_κ_zero (ω : ℝ) : scalarFourier κ ω = 0 := by
    have hconv_ft : scalarFourier (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) ω = 0 := by
      rw [scalarFourier_apply]
      have hint_zero :
          (fun t : ℝ ↦ Complex.exp (-(Complex.ofReal ω * Complex.ofReal t) * Complex.I) *
            ((κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) t : ℂ)) =ᵐ[volume] fun _ ↦ 0 := by
        filter_upwards [hconv_zero] with t ht
        rw [ht]; simp
      rw [integral_congr_ae hint_zero, integral_zero]
    rw [scalarFourier_convolution hκ hg_int ω] at hconv_ft
    have hg_ft_ne : scalarFourier g ω ≠ 0 := by
      rw [scalarFourier_eq_smul_bochnerFourier]
      have hg_eq : (fun t : ℝ ↦ (g t : ℂ)) = fun t : ℝ ↦ Real.exp (-(t ^ 2) / 2) • (1 : ℂ) := by
        ext t; simp [g, Complex.real_smul]
      rw [hg_eq, MeasureTheory.bochnerFourier_gaussian_real (1 : ℂ) ω]
      simp only [Complex.real_smul, mul_one]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
        (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
    exact (mul_eq_zero.mp hconv_ft).resolve_right hg_ft_ne
  have hcov_eq (ω : ℝ) :
      MeasureTheory.spectralCovTransform (fun t : ℝ ↦ (κ (-t) : ℂ)) ω =
        MeasureTheory.spectralCovTransform (0 : ℝ → ℂ) ω := by
    rw [MeasureTheory.spectralCovTransform_zero, MeasureTheory.spectralCovTransform_apply]
    let u : ℝ → ℂ := fun t ↦ Complex.exp ((⟪-t, ω⟫_ℝ : ℂ) * Complex.I) * (κ t : ℂ)
    have hsub : (∫ t : ℝ, Complex.exp ((⟪t, ω⟫_ℝ : ℂ) * Complex.I) * (κ (-t) : ℂ)) =
        ∫ t : ℝ, u (-t) := by
      simp [u]
    rw [hsub, integral_neg_eq_self u volume]
    have heq : (∫ t : ℝ, u t) = scalarFourier κ ω := by
      rw [scalarFourier_apply]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      dsimp only [u]
      congr 2
      rw [RCLike.inner_apply, conj_trivial]
      push_cast; ring
    rw [heq, hfour_κ_zero ω]
  have hneg_ae : (fun t : ℝ ↦ (κ (-t) : ℂ)) =ᵐ[volume] (0 : ℝ → ℂ) :=
    MeasureTheory.ae_eq_of_spectralCovTransform_eq
      ((Complex.ofRealCLM.integrable_comp hκ).comp_neg) (integrable_zero _ _ _) hcov_eq
  have hκ_ae : κ =ᵐ[volume] 0 := by
    have hcomp := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp hneg_ae
    filter_upwards [hcomp] with t ht
    simpa [Complex.ofReal_eq_zero] using ht
  exact hκ_ne hκ_ae

/-- Any full-line $L^1$-convolution operator with an a.e.-nonzero kernel has infinite
Hilbert–Schmidt energy with respect to every Hilbert basis of $L^2(\mathbb{R}; \mathbb{R})$. -/
theorem hilbertSchmidtEnergy_fullLineConvOp_eq_top {ι : Type*} {κ : ℝ → ℝ}
    (hκ : Integrable κ volume) (hκ_ne : ¬ (κ =ᵐ[volume] 0))
    (b : HilbertBasis ι ℝ (Lp (α := ℝ) ℝ 2 volume)) :
    (fullLineConvOp κ hκ).hilbertSchmidtEnergy b = ⊤ :=
  hilbertSchmidtEnergy_eq_top_of_translation_commute
    (fullLineConvOp_commute_translate κ hκ) (fullLineConvOp_ne_zero hκ hκ_ne) b

/-- No full-line $L^1$-convolution operator with an a.e.-nonzero kernel is Hilbert–Schmidt. -/
theorem not_isHilbertSchmidt_fullLineConvOp {κ : ℝ → ℝ} (hκ : Integrable κ volume)
    (hκ_ne : ¬ (κ =ᵐ[volume] 0)) : ¬ (fullLineConvOp κ hκ).IsHilbertSchmidt :=
  not_isHilbertSchmidt_of_translation_commute
    (fullLineConvOp_commute_translate κ hκ) (fullLineConvOp_ne_zero hκ hκ_ne)

/-! ### Part 4: Full-line $L^2$ Fourier multipliers are never nonzero Hilbert–Schmidt -/

/-- The unimodular Fourier character $\xi \mapsto e^{2\pi i a \xi}$ lies in
$L^\infty(\mathbb{R}; \mathbb{C})$. -/
theorem memLp_char (a : ℝ) :
    MemLp (fun ξ : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * a * ξ)) ∞ volume := by
  have hcont : Continuous (fun ξ : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * a * ξ)) := by
    fun_prop
  refine memLp_top_of_bound hcont.aestronglyMeasurable 1 (Eventually.of_forall fun ξ ↦ ?_)
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (ξ : ℂ) =
      (((2 * Real.pi * a * ξ : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [hexp, Complex.norm_exp_ofReal_mul_I]

private lemma translateLpLinearIsometry_eq_fourierMultiplierCLM (a : ℝ)
    (f : Lp (α := ℝ) ℂ 2 volume) :
    translateLpLinearIsometry ℂ a f =
      MeasureTheory.Lp.fourierMultiplierCLM (E := ℝ) ℂ
        ((memLp_char a).toLp (fun ξ : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * a * ξ))) f := by
  let charFun : ℝ → ℂ := fun ξ ↦ Complex.exp (2 * Real.pi * Complex.I * a * ξ)
  let charLp : Lp ℂ ∞ (volume : Measure ℝ) := (memLp_char a).toLp charFun
  have hdense : DenseRange (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure ℝ)) :=
    SchwartzMap.denseRange_toLpCLM (hp := ENNReal.ofNat_ne_top)
  have hfun_eq : (translateLpLinearIsometry ℂ a : Lp (α := ℝ) ℂ 2 volume → Lp (α := ℝ) ℂ 2 volume) =
      MeasureTheory.Lp.fourierMultiplierCLM (E := ℝ) ℂ charLp := by
    refine hdense.equalizer (translateLpLinearIsometry ℂ a).continuous
      (MeasureTheory.Lp.fourierMultiplierCLM (E := ℝ) ℂ charLp).continuous ?_
    ext1 φ
    change translateLpLinearIsometry ℂ a (φ.toLp 2) =
      MeasureTheory.Lp.fourierMultiplierCLM (E := ℝ) ℂ charLp (φ.toLp 2)
    let g : ℝ → ℂ := fun x ↦ φ (x + a)
    have hg_int : Integrable g volume := φ.integrable.comp_add_right a
    have hg_mem : MemLp g 2 volume :=
      (φ.memLp 2).comp_measurePreserving (measurePreserving_add_right volume a)
    have htr_eq : translateLpLinearIsometry ℂ a (φ.toLp 2) = hg_mem.toLp g := by
      apply Lp.ext
      have hcomp := (measurePreserving_add_right volume a).quasiMeasurePreserving.ae_eq_comp
        (φ.coeFn_toLp 2)
      filter_upwards [translateLpLinearIsometry_apply_ae ℂ a (φ.toLp 2), hcomp,
        hg_mem.coeFn_toLp] with x hx1 hx2 hx3
      simp only [Function.comp_apply] at hx2
      rw [hx1, hx2, hx3]
    apply (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).injective
    change (𝓕 (translateLpLinearIsometry ℂ a (φ.toLp 2)) : Lp (α := ℝ) ℂ 2 volume) =
      𝓕 (MeasureTheory.Lp.fourierMultiplierCLM (E := ℝ) ℂ charLp (φ.toLp 2))
    rw [htr_eq, MeasureTheory.Lp.fourier_fourierMultiplierCLM]
    apply Lp.ext
    have hft_g : ∀ ξ : ℝ, 𝓕 g ξ = charFun ξ * 𝓕 (φ : ℝ → ℂ) ξ := by
      intro ξ
      rw [Real.fourier_eq', Real.fourier_eq']
      let u : ℝ → ℂ := fun x ↦
        Complex.exp (-2 * Real.pi * Complex.I * (((x - a) * ξ : ℝ) : ℂ)) * φ x
      have h1 : (∫ x : ℝ, Complex.exp ((-2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) * Complex.I) • g x) =
          ∫ x : ℝ, u (x + a) := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only [u, g]
        rw [smul_eq_mul, RCLike.inner_apply, conj_trivial]
        congr 2; push_cast; ring
      rw [h1, integral_add_right_eq_self u a, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only [u, charFun]
      rw [smul_eq_mul, RCLike.inner_apply, conj_trivial, ← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    have hft_φ :
        ((𝓕 (φ.toLp 2 (volume : Measure ℝ)) : Lp (α := ℝ) ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume]
          ((𝓕 φ : 𝓢(ℝ, ℂ)) : ℝ → ℂ) := by
      rw [SchwartzMap.toLp_fourier_eq]
      exact (𝓕 φ).coeFn_toLp 2 volume
    filter_upwards [hg_int.coeFn_fourier_toLp hg_mem,
      MeasureTheory.Lp.coeFn_lpSMul (r := 2) charLp (𝓕 (φ.toLp 2)),
      (memLp_char a).coeFn_toLp, hft_φ] with ξ h1 h2 h3 h4
    rw [h1, h2, Pi.smul_apply', h3, h4, hft_g ξ, smul_eq_mul]
    rfl
  exact congrFun hfun_eq f

/-- Translation on $L^2(\mathbb{R}; \mathbb{C})$ corresponds on the Fourier side to
multiplication by the unimodular character $\xi \mapsto e^{2\pi i a \xi}$. -/
theorem fourier_translateLpLinearIsometry (a : ℝ) (f : Lp (α := ℝ) ℂ 2 volume) :
    (𝓕 (translateLpLinearIsometry ℂ a f) : Lp (α := ℝ) ℂ 2 volume) =
      ((memLp_char a).toLp (fun ξ : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * a * ξ)) •
        (𝓕 f : Lp (α := ℝ) ℂ 2 volume) : Lp (α := ℝ) ℂ 2 volume) := by
  rw [translateLpLinearIsometry_eq_fourierMultiplierCLM a f,
    MeasureTheory.Lp.fourier_fourierMultiplierCLM]

/-- Every $L^2$ Fourier multiplier commutes with translation on $L^2(\mathbb{R}; \mathbb{C})$. -/
theorem fourierMultiplierCLM_commute_translate (m : Lp ℂ ∞ (volume : Measure ℝ)) (a : ℝ)
    (f : Lp (α := ℝ) ℂ 2 volume) :
    MeasureTheory.Lp.fourierMultiplierCLM (E := ℝ) ℂ m (translateLpLinearIsometry ℂ a f) =
      translateLpLinearIsometry ℂ a (MeasureTheory.Lp.fourierMultiplierCLM (E := ℝ) ℂ m f) := by
  let charLp : Lp ℂ ∞ (volume : Measure ℝ) :=
    (memLp_char a).toLp (fun ξ : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * a * ξ))
  have h1 := translateLpLinearIsometry_eq_fourierMultiplierCLM a f
  have h2 := translateLpLinearIsometry_eq_fourierMultiplierCLM a
    (MeasureTheory.Lp.fourierMultiplierCLM (E := ℝ) ℂ m f)
  change MeasureTheory.Lp.fourierMultiplierCLM (E := ℝ) ℂ m (translateLpLinearIsometry ℂ a f) = _
  rw [h1, h2, MeasureTheory.Lp.fourierMultiplierCLM_fourierMultiplierCLM_apply,
    MeasureTheory.Lp.fourierMultiplierCLM_fourierMultiplierCLM_apply]
  have hcomm_sym : (m • charLp : Lp ℂ ∞ (volume : Measure ℝ)) = charLp • m := by
    apply Lp.ext
    filter_upwards [MeasureTheory.Lp.coeFn_lpSMul (r := ∞) m charLp,
      MeasureTheory.Lp.coeFn_lpSMul (r := ∞) charLp m] with ξ hL hR
    rw [hL, hR, Pi.smul_apply', Pi.smul_apply', smul_eq_mul, smul_eq_mul, mul_comm]
  rw [hcomm_sym]

private lemma fourierMultiplierCLM_ne_zero {m : Lp ℂ ∞ (volume : Measure ℝ)} (hm : m ≠ 0) :
    MeasureTheory.Lp.fourierMultiplierCLM (E := ℝ) ℂ m ≠ 0 := by
  intro hzero
  let g : ℝ → ℂ := fun x ↦ Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2)
  have hnorm_g (x : ℝ) : ‖g x‖ = Real.exp (-Real.pi * x ^ 2) := by
    dsimp only [g]
    have harg : -(Real.pi : ℂ) * (x : ℂ) ^ 2 = ((-Real.pi * x ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal]
  have hg_int : Integrable g volume := by
    have hcont : Continuous g := by fun_prop
    refine (integrable_exp_neg_mul_sq Real.pi_pos).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [hnorm_g]
  have hg_mem : MemLp g 2 volume := by
    have hcont : Continuous g := by fun_prop
    rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
    have h := integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 2 * Real.pi)
    refine h.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [hnorm_g, pow_two (Real.exp _), ← Real.exp_add]
    congr 1; ring
  let gLp : Lp (α := ℝ) ℂ 2 volume := hg_mem.toLp g
  have hmult_zero :
      (m • (𝓕 gLp : Lp (α := ℝ) ℂ 2 volume) : Lp (α := ℝ) ℂ 2 volume) = 0 := by
    rw [← MeasureTheory.Lp.fourier_fourierMultiplierCLM, hzero, zero_apply,
      FourierTransform.fourier_zero]
  have hft_g : 𝓕 g = g := by
    have h := fourier_gaussian_pi (b := (1 : ℂ)) (by norm_num)
    simpa [g] using h
  have hm_ae : (m : ℝ → ℂ) =ᵐ[volume] 0 := by
    have h0_ae :
        ((m • (𝓕 gLp : Lp (α := ℝ) ℂ 2 volume) : Lp (α := ℝ) ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume]
          0 := by
      rw [hmult_zero]; exact Lp.coeFn_zero ℂ 2 volume
    filter_upwards [h0_ae, MeasureTheory.Lp.coeFn_lpSMul (r := 2) m (𝓕 gLp),
      hg_int.coeFn_fourier_toLp hg_mem] with ξ h0 hsmul hft
    have hprod : m ξ * g ξ = 0 := by
      have h1 : m ξ • (𝓕 gLp : Lp (α := ℝ) ℂ 2 volume) ξ = 0 := by
        rw [← Pi.smul_apply', ← hsmul]; exact h0
      rw [hft, hft_g, smul_eq_mul] at h1
      exact h1
    exact (mul_eq_zero.mp hprod).resolve_right (Complex.exp_ne_zero _)
  exact hm (Lp.ext (hm_ae.trans (Lp.coeFn_zero ℂ ∞ volume).symm))

/-- A bounded $L^2$ Fourier multiplier on $\mathbb{R}$ has infinite Hilbert–Schmidt energy
if and only if its $L^\infty$ symbol is nonzero. -/
theorem hilbertSchmidtEnergy_fourierMultiplierCLM_eq_top_iff {ι : Type*}
    (m : Lp ℂ ∞ (volume : Measure ℝ)) (b : HilbertBasis ι ℂ (Lp (α := ℝ) ℂ 2 volume)) :
    ((MeasureTheory.Lp.fourierMultiplierCLM (E := ℝ) ℂ m).hilbertSchmidtEnergy b = ⊤) ↔ m ≠ 0 := by
  constructor
  · intro htop hm0
    subst hm0
    rw [MeasureTheory.Lp.fourierMultiplierCLM_zero,
      ContinuousLinearMap.hilbertSchmidtEnergy_zero] at htop
    exact ENNReal.zero_ne_top htop
  · intro hm
    exact hilbertSchmidtEnergy_eq_top_of_translation_commute
      (fourierMultiplierCLM_commute_translate m) (fourierMultiplierCLM_ne_zero hm) b

/-- A bounded $L^2$ Fourier multiplier on $\mathbb{R}$ fails to be Hilbert–Schmidt if and only if
its $L^\infty$ symbol is nonzero. -/
theorem not_isHilbertSchmidt_fourierMultiplierCLM_iff (m : Lp ℂ ∞ (volume : Measure ℝ)) :
    ¬ (MeasureTheory.Lp.fourierMultiplierCLM (E := ℝ) ℂ m).IsHilbertSchmidt ↔ m ≠ 0 := by
  constructor
  · intro hnot hm0
    subst hm0
    rw [MeasureTheory.Lp.fourierMultiplierCLM_zero] at hnot
    exact hnot ContinuousLinearMap.isHilbertSchmidt_zero
  · intro hm
    exact not_isHilbertSchmidt_of_translation_commute
      (fourierMultiplierCLM_commute_translate m) (fourierMultiplierCLM_ne_zero hm)

/-! ### Part 5: Connected end-to-end LTI/WSS witness -/

section EndToEndWitness
open TauCeti (HilbertSchmidtOp)
open scoped ComplexOrder Matrix InnerProductSpace.StrongDual

local instance instProbExpShot : IsProbabilityMeasure expShotMeasure := isProbabilityMeasure_expShot

/-- Scalar multiple $c Z$ of a wide-sense stationary process with covariance kernel $c^2 K$. -/
def smulWSSProcess {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}
    (c : ℝ) (Z : WSSProcess Ω μ d) : WSSProcess Ω μ d where
  proc ω t i := c * Z.proc ω t i
  K τ := (c ^ 2 : ℝ) • Z.K τ
  jointly_measurable i := measurable_const.mul (Z.jointly_measurable i)
  memLp_two t i := (Z.memLp_two t i).const_mul c
  mean_zero t i := by rw [integral_const_mul, Z.mean_zero t i, mul_zero]
  cov_eq s t i j := by
    have hpt : (fun ω ↦ (c * Z.proc ω s i) * (c * Z.proc ω t j)) =
        fun ω ↦ c ^ 2 * (Z.proc ω s i * Z.proc ω t j) := funext fun ω ↦ by ring
    rw [hpt, integral_const_mul, Z.cov_eq s t i j, Matrix.smul_apply, smul_eq_mul]
  integrable_K i j := by
    simpa only [Matrix.smul_apply, smul_eq_mul] using (Z.integrable_K i j).const_mul (c ^ 2)

@[simp] theorem smulWSSProcess_proc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}
    (c : ℝ) (Z : WSSProcess Ω μ d) (ω : Ω) (t : ℝ) (i : Fin d) :
    (smulWSSProcess c Z).proc ω t i = c * Z.proc ω t i := by
  rw [show Z.proc = Z.proc from rfl]
  dsimp only [smulWSSProcess]

@[simp] theorem smulWSSProcess_K {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {d : ℕ}
    (c : ℝ) (Z : WSSProcess Ω μ d) (τ : ℝ) :
    (smulWSSProcess c Z).K τ = (c ^ 2 : ℝ) • Z.K τ := by
  rw [show Z.K = Z.K from rfl]
  dsimp only [smulWSSProcess]

theorem smulWSSProcess_matrixFourierTransform {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} (c : ℝ) (Z : WSSProcess Ω μ d) (ω : ℝ) :
    matrixFourierTransform (smulWSSProcess c Z).K ω =
      ((c ^ 2 : ℝ) : ℂ) • matrixFourierTransform Z.K ω := by
  ext i j
  rw [Matrix.smul_apply, matrixFourierTransform_entry, matrixFourierTransform_entry, smul_eq_mul,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun τ ↦ ?_)
  dsimp only
  rw [smulWSSProcess_K, Matrix.smul_apply, smul_eq_mul]
  push_cast; ring

private lemma restrictWSS_smulWSSProcess {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [SigmaFinite μ] {d : ℕ} (c : ℝ) (Z : WSSProcess Ω μ d) (t₁ t₂ : ℝ) :
    restrictWSS (smulWSSProcess c Z) t₁ t₂ = c • restrictWSS Z t₁ t₂ := by
  rw [Lp.ext_iff]
  have hall : ∀ᵐ ω ∂μ, ∀ i : Fin d,
      ((restrictWSS (smulWSSProcess c Z) t₁ t₂ ω i : ℝ → ℝ) =ᵐ[volume.restrict (Icc t₁ t₂)]
        fun t ↦ c * Z.proc ω t i) ∧
      ((restrictWSS Z t₁ t₂ ω i : ℝ → ℝ) =ᵐ[volume.restrict (Icc t₁ t₂)]
        fun t ↦ Z.proc ω t i) :=
    ae_all_iff.mpr fun i ↦
      (restrictWSS_ae_coord (smulWSSProcess c Z) t₁ t₂ i).and (restrictWSS_ae_coord Z t₁ t₂ i)
  filter_upwards [Lp.coeFn_smul c (restrictWSS Z t₁ t₂), hall] with ω hsmul hω
  rw [hsmul, Pi.smul_apply]
  apply WithLp.ofLp_injective
  ext1 i
  apply Lp.ext
  filter_upwards [(hω i).1, (hω i).2, Lp.coeFn_smul c (restrictWSS Z t₁ t₂ ω i)] with
    t h1 h2 h3
  rw [h1]
  change c * Z.proc ω t i = (c • restrictWSS Z t₁ t₂ ω i) t
  rw [h3, Pi.smul_apply, h2, smul_eq_mul]

private lemma expImpulse_nonneg (t : ℝ) : 0 ≤ expImpulse t := by
  rw [expImpulse_apply]
  by_cases ht : t ∈ Ici (0 : ℝ)
  · rw [indicator_of_mem ht]; exact (Real.exp_pos _).le
  · rw [indicator_of_notMem ht]

private lemma expConv_nonneg (t : ℝ) :
    0 ≤ (expImpulse ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] expImpulse) t := by
  rw [convolution_lsmul]
  exact integral_nonneg fun y ↦ mul_nonneg (expImpulse_nonneg y) (expImpulse_nonneg (t - y))

private lemma expConv_lower_on_half_one {t : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) 1) :
    (1 / 4 : ℝ) * Real.exp (-1) ≤
      (expImpulse ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] expImpulse) t := by
  rw [convolution_lsmul]
  have hint_full :
      Integrable (fun y : ℝ ↦ expImpulse y * expImpulse (t - y)) volume := by
    have hprod := integrable_expImpulse.norm.mul_const (1 : ℝ)
    refine Integrable.mono' hprod ?_ (Eventually.of_forall fun y ↦ ?_)
    · exact (integrable_expImpulse.aestronglyMeasurable).mul
        (integrable_expImpulse.comp_sub_left t).aestronglyMeasurable
    · rw [norm_mul, Real.norm_eq_abs (expImpulse (t - y))]
      have hle : |expImpulse (t - y)| ≤ 1 := by
        rw [abs_of_nonneg (expImpulse_nonneg _), expImpulse_apply]
        by_cases hmem : t - y ∈ Ici (0 : ℝ)
        · rw [indicator_of_mem hmem]; exact Real.exp_le_one_iff.mpr (by linarith [mem_Ici.mp hmem])
        · rw [indicator_of_notMem hmem]; norm_num
      exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
  have hind_int :
      Integrable ((Icc (0 : ℝ) (1 / 4)).indicator fun _ : ℝ ↦ Real.exp (-1)) volume :=
    continuous_const.integrableOn_Icc.integrable_indicator measurableSet_Icc
  have hconst : (1 / 4 : ℝ) * Real.exp (-1) =
      ∫ y : ℝ, (Icc (0 : ℝ) (1 / 4)).indicator (fun _ : ℝ ↦ Real.exp (-1)) y ∂volume := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    ring
  rw [hconst]
  refine integral_mono hind_int hint_full fun y ↦ ?_
  by_cases hy : y ∈ Icc (0 : ℝ) (1 / 4)
  · rw [indicator_of_mem hy]
    have hy0 : y ∈ Ici (0 : ℝ) := hy.1
    have hty0 : t - y ∈ Ici (0 : ℝ) := by change 0 ≤ t - y; linarith [ht.1, hy.2]
    rw [expImpulse_apply, expImpulse_apply, indicator_of_mem hy0, indicator_of_mem hty0]
    simp only [smul_eq_mul]
    rw [← Real.exp_add, show -y + -(t - y) = -t by ring]
    exact Real.exp_le_exp.mpr (by linarith [ht.2])
  · rw [indicator_of_notMem hy]
    exact mul_nonneg (expImpulse_nonneg y) (expImpulse_nonneg (t - y))

private lemma windowFourier_zero_eq {t₁ t₂ : ℝ} (ω : ℝ) :
    windowFourier (0 : WindowSpace t₁ t₂) ω = 0 := by
  rw [windowFourier_apply]
  have hae : (fun t : ℝ ↦ Complex.exp (-(Complex.ofReal ω * Complex.ofReal t) * Complex.I) *
      (zeroExtendWindow (0 : WindowSpace t₁ t₂) t : ℂ)) =ᵐ[volume] fun _ ↦ 0 := by
    have hz : ((0 : WindowSpace t₁ t₂) : ℝ → ℝ) =ᵐ[volume.restrict (Icc t₁ t₂)] 0 :=
      Lp.coeFn_zero ℝ 2 (volume.restrict (Icc t₁ t₂))
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hz] with t ht
    by_cases hmem : t ∈ Icc t₁ t₂
    · rw [zeroExtendWindow_apply, indicator_of_mem hmem, ht hmem]; simp
    · rw [zeroExtendWindow_apply, indicator_of_notMem hmem]; simp
  rw [integral_congr_ae hae, integral_zero]

private lemma continuous_integral_pos_of_nonneg {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_int : Integrable f volume) (hf_nn : ∀ ω : ℝ, 0 ≤ f ω) (hf0 : 0 < f 0) :
    0 < ∫ ω : ℝ, f ω ∂volume := by
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hf_cont.continuousAt (f 0 / 2)
    (by linarith)
  have hbound : ∀ ω ∈ Icc (-(r / 2)) (r / 2), f 0 / 2 ≤ f ω := fun ω hω ↦ by
    have hdist : dist ω 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [hω.1], by linarith [hω.2]⟩
    have hd := Real.dist_eq (f ω) (f 0) ▸ hr hdist
    linarith [(abs_lt.mp hd).1]
  have hset_int : IntegrableOn f (Icc (-(r / 2)) (r / 2)) volume := hf_int.integrableOn
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ f 0 / 2) (Icc (-(r / 2)) (r / 2)) volume :=
    continuous_const.integrableOn_Icc
  have hconst_pos : 0 < ∫ _ in Icc (-(r / 2)) (r / 2), f 0 / 2 ∂volume := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
    nlinarith
  have hset_le : ∫ _ in Icc (-(r / 2)) (r / 2), f 0 / 2 ∂volume ≤
      ∫ ω in Icc (-(r / 2)) (r / 2), f ω ∂volume :=
    setIntegral_mono_on hconst_int hset_int measurableSet_Icc hbound
  exact hconst_pos.trans_le (hset_le.trans (setIntegral_le_integral hf_int
    (Eventually.of_forall hf_nn)))

private lemma integrable_expConv :
    Integrable (expImpulse ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] expImpulse) volume := by
  have hint := integrable_expImpulse.convolution_integrand
    (L := ContinuousLinearMap.lsmul ℝ ℝ) integrable_expImpulse
  have heq : (expImpulse ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] expImpulse) =
      fun x ↦ ∫ y, ContinuousLinearMap.lsmul ℝ ℝ (expImpulse y)
        (expImpulse (x - y)) ∂volume := funext fun _ ↦ rfl
  rw [heq]
  exact hint.integral_prod_left

private lemma costFunctional_expShot_pos :
    let h := expImpulse ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] expImpulse
    let φ := expImpulse
    let Ψ : WindowSpace 0 1 →L[ℝ] WindowSpace 0 1 := ContinuousLinearMap.id ℝ (WindowSpace 0 1)
    let J : WindowSpace 0 1 →L[ℝ] StrongDual ℝ (WindowSpace 0 1) :=
      (InnerProductSpace.toDual ℝ (WindowSpace 0 1)).toLinearIsometry.toContinuousLinearMap
    let sys := ltiRepSystem 0 1 h integrable_expConv φ integrable_expImpulse Ψ J
    0 < costFunctional expShotMeasure sys (restrictWSS expShotWSSProcess 0 1) 0 0 := by
  intro h φ Ψ J sys
  let ν : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hm1 : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 ν := memLp_const 1
  let e₀ : WindowSpace 0 1 := hm1.toLp (fun _ : ℝ ↦ (1 : ℝ))
  have he₀_norm : ‖e₀‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have hae : (∫ t, ⟪e₀ t, e₀ t⟫_ℝ ∂ν) = ∫ _ in Icc (0 : ℝ) 1, (1 : ℝ) :=
      integral_congr_ae (hm1.coeFn_toLp.mono fun t ht ↦ by
        change ⟪e₀ t, e₀ t⟫_ℝ = 1; rw [ht]; simp)
    rw [hae, setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le zero_le_one]
    norm_num
  let v₀ : WindowSpace 0 1 := (windowedConvOp 0 1 h integrable_expConv).adjoint e₀
  let g₀ : WithLp 2 (Fin 2 → WindowSpace 0 1) := coordEmbed (WindowSpace 0 1) 2 0 v₀
  have hcov_pos : 0 < ⟪g₀, MeasureTheory.covOp expShotMeasure
      (restrictWSS expShotWSSProcess 0 1) g₀⟫_ℝ := by
    have hspec := inner_covOp_restrictWSS_eq_spectral expShotWSSProcess 0 1 g₀
    have hg0 : g₀ 0 = v₀ := coordEmbed_apply_self _ _ _ _
    have hg1 : g₀ 1 = 0 := coordEmbed_apply_ne (WindowSpace 0 1) 2 (by decide) v₀
    let f : ℝ → ℝ := fun ω ↦ (1 + ω ^ 2)⁻¹ * ‖windowFourier v₀ ω‖ ^ 2
    have hf_eq (ω : ℝ) :
        RCLike.re (star (vecWindowFourier g₀ ω) ⬝ᵥ
          (matrixFourierTransform expShotWSSProcess.K ω *ᵥ vecWindowFourier g₀ ω)) = f ω := by
      have hv0 : vecWindowFourier g₀ ω 0 = windowFourier v₀ ω := by
        rw [vecWindowFourier_apply, hg0]
      have hv1 : vecWindowFourier g₀ ω 1 = 0 := by
        rw [vecWindowFourier_apply, hg1, windowFourier_zero_eq]
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hv0, hv1,
        expShotWSSProcess_matrixFourierTransform, mul_zero, add_zero, Pi.star_apply,
        RCLike.star_def, map_zero, zero_mul, RCLike.re_eq_complex_re]
      have hmul : (conj (windowFourier v₀ ω) *
          ((((1 + ω ^ 2)⁻¹ : ℝ) : ℂ) * windowFourier v₀ ω)).re =
          (1 + ω ^ 2)⁻¹ * ‖windowFourier v₀ ω‖ ^ 2 := by
        rw [mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
          Complex.ofReal_re]
      exact hmul
    have hf_int : Integrable f volume := by
      have hi := integrable_spectralQuadraticForm expShotWSSProcess.integrable_K g₀
      exact hi.congr (Eventually.of_forall hf_eq)
    have hf_cont : Continuous f := by
      have hwf : windowFourier v₀ = scalarFourier (zeroExtendWindow v₀) := by
        ext ω; rw [windowFourier_apply, scalarFourier_apply]
      have hcw : Continuous (windowFourier v₀) := by
        rw [hwf]; exact continuous_scalarFourier (integrable_zeroExtendWindow v₀)
      have h1w : Continuous (fun ω : ℝ ↦ (1 : ℝ) + ω ^ 2) :=
        continuous_const.add (continuous_pow 2)
      have hc1 : Continuous (fun ω : ℝ ↦ (1 + ω ^ 2)⁻¹) :=
        h1w.inv₀ fun ω ↦ ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg ω))
      exact hc1.mul (hcw.norm.pow 2)
    have hf_nn : ∀ ω : ℝ, 0 ≤ f ω := fun ω ↦ by dsimp only [f]; positivity
    have hwf0_pos : 0 < (windowFourier v₀ 0).re := by
      have hre0 : (windowFourier v₀ 0).re = ∫ t : ℝ, zeroExtendWindow v₀ t ∂volume := by
        rw [windowFourier_apply]
        have heq : (fun t : ℝ ↦ Complex.exp (-(Complex.ofReal 0 * Complex.ofReal t) * Complex.I) *
            (zeroExtendWindow v₀ t : ℂ)) = fun t ↦ (zeroExtendWindow v₀ t : ℂ) := by
          ext t; simp
        rw [heq, integral_complex_ofReal, Complex.ofReal_re]
      have hint_eq : (∫ t : ℝ, zeroExtendWindow v₀ t ∂volume) =
          ⟪windowedConvOp 0 1 h integrable_expConv e₀, e₀⟫_ℝ := by
        rw [zeroExtendWindow_def, integral_indicator measurableSet_Icc]
        have he_ae : (∫ t : ℝ, v₀ t ∂ν) = ⟪e₀, v₀⟫_ℝ := by
          rw [L2.inner_def]
          refine integral_congr_ae (hm1.coeFn_toLp.mono fun t ht ↦ ?_)
          change v₀ t = ⟪e₀ t, v₀ t⟫_ℝ
          rw [ht, RCLike.inner_apply, conj_trivial, mul_one]
        rw [he_ae, ContinuousLinearMap.adjoint_inner_right]
      have hconv_eq : ⟪windowedConvOp 0 1 h integrable_expConv e₀, e₀⟫_ℝ =
          ∫ s in Icc (0 : ℝ) 1,
            (h ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
              ((Icc (0 : ℝ) 1).indicator fun _ : ℝ ↦ 1)) s ∂volume := by
        rw [L2.inner_def]
        have hz_ae : zeroExtendWindow e₀ =ᵐ[volume] (Icc (0 : ℝ) 1).indicator fun _ : ℝ ↦ 1 := by
          filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hm1.coeFn_toLp] with t ht
          by_cases hmem : t ∈ Icc (0 : ℝ) 1
          · rw [zeroExtendWindow_apply, indicator_of_mem hmem, indicator_of_mem hmem, ht hmem]
          · rw [zeroExtendWindow_apply, indicator_of_notMem hmem, indicator_of_notMem hmem]
        have hc := convolution_congr (ContinuousLinearMap.mul ℝ ℝ) (EventuallyEq.rfl (f := h))
          hz_ae
        refine integral_congr_ae
          ((windowedConvOp_ae 0 1 h integrable_expConv e₀).and hm1.coeFn_toLp |>.mono
            fun s ⟨hs1, hs2⟩ ↦ ?_)
        change ⟪(windowedConvOp 0 1 h integrable_expConv e₀) s, e₀ s⟫_ℝ = _
        rw [hs1, hs2, RCLike.inner_apply, conj_trivial, one_mul, hc]
      have hlow (s : ℝ) (hs : s ∈ Icc (3 / 4 : ℝ) 1) :
          (1 / 16 : ℝ) * Real.exp (-1) ≤
            (h ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
              ((Icc (0 : ℝ) 1).indicator fun _ : ℝ ↦ 1)) s := by
        rw [convolution_def]
        have hint_u : Integrable (fun u : ℝ ↦ ContinuousLinearMap.mul ℝ ℝ (h u)
            ((Icc (0 : ℝ) 1).indicator (fun _ : ℝ ↦ (1 : ℝ)) (s - u))) volume := by
          refine Integrable.mono' (integrable_expConv.norm.mul_const 1) ?_
            (Eventually.of_forall fun u ↦ ?_)
          · exact ((integrable_expConv.aestronglyMeasurable).mul
              (((measurable_const.indicator measurableSet_Icc).comp
                (measurable_const.sub measurable_id)).aestronglyMeasurable))
          · simp only [ContinuousLinearMap.mul_apply', norm_mul,
              Real.norm_eq_abs ((Icc (0 : ℝ) 1).indicator (fun _ : ℝ ↦ (1 : ℝ)) (s - u))]
            have hle : |(Icc (0 : ℝ) 1).indicator (fun _ : ℝ ↦ (1 : ℝ)) (s - u)| ≤ 1 := by
              by_cases hmem : s - u ∈ Icc (0 : ℝ) 1 <;> simp [hmem]
            exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
        have hind_int : Integrable ((Icc (1 / 2 : ℝ) (3 / 4)).indicator
            fun _ : ℝ ↦ (1 / 4 : ℝ) * Real.exp (-1)) volume :=
          continuous_const.integrableOn_Icc.integrable_indicator measurableSet_Icc
        have hconst : (1 / 16 : ℝ) * Real.exp (-1) =
            ∫ u : ℝ, (Icc (1 / 2 : ℝ) (3 / 4)).indicator
              (fun _ : ℝ ↦ (1 / 4 : ℝ) * Real.exp (-1)) u ∂volume := by
          rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
            Real.volume_real_Icc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)]
          ring
        rw [hconst]
        refine integral_mono hind_int hint_u fun u ↦ ?_
        by_cases hu : u ∈ Icc (1 / 2 : ℝ) (3 / 4)
        · rw [indicator_of_mem hu]
          have hsu : s - u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1, hu.2], by linarith [hs.2, hu.1]⟩
          have hu1 : u ∈ Icc (1 / 2 : ℝ) 1 := ⟨hu.1, by linarith [hu.2]⟩
          simp only [ContinuousLinearMap.mul_apply', indicator_of_mem hsu, mul_one]
          exact expConv_lower_on_half_one hu1
        · rw [indicator_of_notMem hu]
          simp only [ContinuousLinearMap.mul_apply']
          refine mul_nonneg (expConv_nonneg u) ?_
          by_cases hsu : s - u ∈ Icc (0 : ℝ) 1 <;> simp [hsu]
      have hnonneg_conv (s : ℝ) : 0 ≤ (h ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
          ((Icc (0 : ℝ) 1).indicator fun _ : ℝ ↦ 1)) s := by
        rw [convolution_def]
        refine integral_nonneg fun u ↦ ?_
        simp only [ContinuousLinearMap.mul_apply']
        refine mul_nonneg (expConv_nonneg u) ?_
        by_cases hsu : s - u ∈ Icc (0 : ℝ) 1 <;> simp [hsu]
      have hint_on : IntegrableOn (fun s ↦ (h ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
          ((Icc (0 : ℝ) 1).indicator fun _ : ℝ ↦ 1)) s) (Icc (0 : ℝ) 1) volume := by
        have hm := (Lp.memLp (windowedConvOp 0 1 h integrable_expConv e₀)).integrable one_le_two
        have hz_ae : zeroExtendWindow e₀ =ᵐ[volume] (Icc (0 : ℝ) 1).indicator fun _ : ℝ ↦ 1 := by
          filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hm1.coeFn_toLp] with t ht
          by_cases hmem : t ∈ Icc (0 : ℝ) 1
          · rw [zeroExtendWindow_apply, indicator_of_mem hmem, indicator_of_mem hmem, ht hmem]
          · rw [zeroExtendWindow_apply, indicator_of_notMem hmem, indicator_of_notMem hmem]
        have hc := convolution_congr (ContinuousLinearMap.mul ℝ ℝ) (EventuallyEq.rfl (f := h))
          hz_ae
        refine hm.congr ((windowedConvOp_ae 0 1 h integrable_expConv e₀).mono fun s hs ↦ ?_)
        rw [hs, hc]
      have h34_sub : Icc (3 / 4 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 := fun s hs ↦ ⟨by linarith [hs.1], hs.2⟩
      have hpos_int : (1 / 64 : ℝ) * Real.exp (-1) ≤
          ∫ s in Icc (0 : ℝ) 1, (h ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
            ((Icc (0 : ℝ) 1).indicator fun _ : ℝ ↦ 1)) s ∂volume := by
        have h1 : (1 / 64 : ℝ) * Real.exp (-1) =
            ∫ _ in Icc (3 / 4 : ℝ) 1, (1 / 16 : ℝ) * Real.exp (-1) ∂volume := by
          rw [setIntegral_const, smul_eq_mul,
            Real.volume_real_Icc_of_le (by norm_num : (3 / 4 : ℝ) ≤ 1)]
          ring
        have h2 : ∫ _ in Icc (3 / 4 : ℝ) 1, (1 / 16 : ℝ) * Real.exp (-1) ∂volume ≤
            ∫ s in Icc (3 / 4 : ℝ) 1, (h ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
              ((Icc (0 : ℝ) 1).indicator fun _ : ℝ ↦ 1)) s ∂volume :=
          setIntegral_mono_on continuous_const.integrableOn_Icc (hint_on.mono_set h34_sub)
            measurableSet_Icc hlow
        have h3 := setIntegral_mono_set hint_on (Eventually.of_forall hnonneg_conv)
          (Eventually.of_forall h34_sub)
        exact h1.le.trans (h2.trans h3)
      rw [hre0, hint_eq, hconv_eq]
      exact lt_of_lt_of_le (by positivity) hpos_int
    have hf0 : 0 < f 0 := by
      dsimp only [f]
      have hne : windowFourier v₀ 0 ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.re h0
        simp only [Complex.zero_re] at this
        linarith
      have hpos : 0 < ‖windowFourier v₀ 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
      positivity
    rw [hspec]
    simp_rw [hf_eq]
    exact mul_pos (by positivity) (continuous_integral_pos_of_nonneg hf_cont hf_int hf_nn hf0)
  have hle : ⟪g₀, MeasureTheory.covOp expShotMeasure (restrictWSS expShotWSSProcess 0 1) g₀⟫_ℝ ≤
      costFunctional expShotMeasure sys (restrictWSS expShotWSSProcess 0 1) 0 0 := by
    rw [MeasureTheory.inner_covOp_self, costFunctional_eq_integral]
    have hzero_clm : (0 : HilbertSchmidtOp ℝ (StrongDual ℝ (WindowSpace 0 1))
        (WindowSpace 0 1)).toContinuousLinearMap = 0 := by simp
    have hae_le : (fun ω : ℝ × Bool ↦ ⟪g₀, restrictWSS expShotWSSProcess 0 1 ω⟫_ℝ ^ 2) ≤ᵐ[
        expShotMeasure] fun ω ↦
        ‖targetOut expShotMeasure sys (restrictWSS expShotWSSProcess 0 1) 0 ω -
          (0 : HilbertSchmidtOp ℝ (StrongDual ℝ (WindowSpace 0 1))
            (WindowSpace 0 1)).toContinuousLinearMap
            (auxOut expShotMeasure sys (restrictWSS expShotWSSProcess 0 1) 0 ω)‖ ^ 2 := by
      filter_upwards [targetOut_ae expShotMeasure sys (restrictWSS expShotWSSProcess 0 1) 0] with
        ω hω
      rw [hzero_clm, zero_apply, sub_zero, hω, add_zero, ltiRepSystem_S₁_apply]
      dsimp only [g₀]
      rw [inner_coordEmbed_left, coordProj_apply]
      have hinner_eq : ⟪v₀, restrictWSS expShotWSSProcess 0 1 ω 0⟫_ℝ =
          ⟪e₀, windowedConvOp 0 1 h integrable_expConv
            (restrictWSS expShotWSSProcess 0 1 ω 0)⟫_ℝ := by
        dsimp only [v₀]
        exact ContinuousLinearMap.adjoint_inner_left _ _ _
      rw [hinner_eq]
      have hcs := abs_real_inner_le_norm e₀
        (windowedConvOp 0 1 h integrable_expConv (restrictWSS expShotWSSProcess 0 1 ω 0))
      have hcs_sq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
      rwa [sq_abs, mul_pow, he₀_norm, one_mul] at hcs_sq
    have hint1 : Integrable (fun ω : ℝ × Bool ↦
        ⟪g₀, restrictWSS expShotWSSProcess 0 1 ω⟫_ℝ ^ 2) expShotMeasure :=
      (Lp.memLp ((innerSL ℝ g₀).compLp (restrictWSS expShotWSSProcess 0 1))).integrable_sq.congr
        (Eventually.mono ((innerSL ℝ g₀).coeFn_compLp (restrictWSS expShotWSSProcess 0 1))
          fun ω hω ↦ by dsimp only; rw [hω, innerSL_apply_apply])
    have hint2 : Integrable (fun ω : ℝ × Bool ↦
        ‖targetOut expShotMeasure sys (restrictWSS expShotWSSProcess 0 1) 0 ω -
          (0 : HilbertSchmidtOp ℝ (StrongDual ℝ (WindowSpace 0 1))
            (WindowSpace 0 1)).toContinuousLinearMap
            (auxOut expShotMeasure sys (restrictWSS expShotWSSProcess 0 1) 0 ω)‖ ^ 2)
        expShotMeasure :=
      (Lp.memLp (residualOut expShotMeasure sys (restrictWSS expShotWSSProcess 0 1) 0 0)).norm
        |>.integrable_sq.congr (Eventually.mono
          (residualOut_ae expShotMeasure sys (restrictWSS expShotWSSProcess 0 1) 0 0)
          fun ω hω ↦ by simp only [hω])
    exact integral_mono_ae hint1 hint2 hae_le
  exact hcov_pos.trans_le hle

/-- **Connected end-to-end LTI/WSS witness** (`arXiv:2602.03330v2`, Example 3.3): exhibits a
probability space `(ℝ × Bool, expShotMeasure)`, two distinct wide-sense stationary processes
`Z, Z'` with distinct `[0, 1]` restrictions satisfying spectral domination
$\widehat{K}_Z(\omega) - \widehat{K}_{Z'}(\omega) \succeq 0$, causal $L^1(\mathbb{R})$ filters
`h = expImpulse ⋆ expImpulse` and `φ = expImpulse`, an `ltiRepSystem` on `WindowSpace 0 1`
satisfying the envelope extremal principle on `{restrictWSS Z 0 1, restrictWSS Z' 0 1}` with
strict zero-predictor risk separation, strictly positive auxiliary spectrum $S_{XX}(\omega) > 0$,
the exact frequency-domain normal-equation / Moore–Penrose minimizer with conjugation discrepancy
$\overline{S_{YX}(\omega)} \neq S_{YX}(\omega)$ for $\omega \neq 0$ and zero Plancherel residual
energy, together with non-Hilbert–Schmidt full-line convolution (`fullLineConvOp`) and Fourier
multiplier (`fourierMultiplierCLM`) operators. -/
theorem exists_lti_system_witness :
    let J : WindowSpace 0 1 →L[ℝ] StrongDual ℝ (WindowSpace 0 1) :=
      (InnerProductSpace.toDual ℝ (WindowSpace 0 1)).toLinearIsometry.toContinuousLinearMap
    let Ψ : WindowSpace 0 1 →L[ℝ] WindowSpace 0 1 :=
      ContinuousLinearMap.id ℝ (WindowSpace 0 1)
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Z Z' : WSSProcess Ω μ 2) (h φ k : ℝ → ℝ)
      (hh : Integrable h volume) (hφ : Integrable φ volume)
      (hk₁ : Integrable k volume) (hk₂ : MemLp k 2 volume)
      (m : Lp ℂ ∞ (volume : Measure ℝ)),
      Z' ≠ Z ∧
      restrictWSS Z' 0 1 ≠ restrictWSS Z 0 1 ∧
      (∀ ω : ℝ, (matrixFourierTransform Z.K ω - matrixFourierTransform Z'.K ω).PosSemidef) ∧
      let sys := ltiRepSystem 0 1 h hh φ hφ Ψ J
      let 𝒜 : Set (SourceSpace Ω (WindowSpace 0 1) μ 2) :=
        {restrictWSS Z 0 1, restrictWSS Z' 0 1}
      let S_YY := fun ω ↦ (scalarFourier (ltiKernelYY Z.K h) ω).re
      let S_YX := scalarFourier (ltiKernelYX Z.K h φ)
      let S_XX := fun ω ↦ (scalarFourier (ltiKernelXX Z.K φ) ω).re
      let τ₀ : Lp (α := ℝ) ℂ 2 volume :=
        (memLp_scalarFourier_two hk₁ hk₂).toLp (scalarFourier k)
      restrictWSS Z' 0 1 ∈ stabilitySet μ (restrictWSS Z 0 1) 𝒜 ∧
      0 < costFunctional μ sys (restrictWSS Z' 0 1) 0 0 ∧
      costFunctional μ sys (restrictWSS Z' 0 1) 0 0 <
        costFunctional μ sys (restrictWSS Z 0 1) 0 0 ∧
      (∀ T : HilbertSchmidtOp ℝ (StrongDual ℝ (WindowSpace 0 1)) (WindowSpace 0 1),
        costFunctional μ sys (restrictWSS Z' 0 1) 0 T ≤
          costFunctional μ sys (restrictWSS Z 0 1) 0 T ∧
        sSup ((fun A' ↦ costFunctional μ sys A' 0 T) ''
            stabilitySet μ (restrictWSS Z 0 1) 𝒜) =
          costFunctional μ sys (restrictWSS Z 0 1) 0 T) ∧
      (∀ ω : ℝ, 0 < S_XX ω) ∧
      (∀ ω : ℝ, ω ≠ 0 → conj (S_YX ω) ≠ S_YX ω) ∧
      IsSpectralSymbolMinimizer S_YY S_YX S_XX τ₀ ∧
      (∀ τ : Lp (α := ℝ) ℂ 2 volume, IsSpectralSymbolMinimizer S_YY S_YX S_XX τ → ‖τ₀‖ ≤ ‖τ‖) ∧
      (∀ τ : Lp (α := ℝ) ℂ 2 volume, IsSpectralSymbolMinimizer S_YY S_YX S_XX τ → τ = τ₀) ∧
      ((τ₀ : ℝ → ℂ) =ᵐ[volume] spectralPseudoinverseSymbol S_YX S_XX) ∧
      ((m : ℝ → ℂ) =ᵐ[volume] spectralPseudoinverseSymbol S_YX S_XX) ∧
      spectralCost S_YY S_YX S_XX τ₀ = 0 ∧
      (∫ ω : Ω, (fullLinePredResidual Z h φ k ω) ^ 2 ∂μ) = 0 ∧
      ¬ (fullLineConvOp k hk₁).IsHilbertSchmidt ∧
      ¬ (MeasureTheory.Lp.fourierMultiplierCLM (E := ℝ) ℂ m).IsHilbertSchmidt := by
  intro J Ψ
  let Z : WSSProcess (ℝ × Bool) expShotMeasure 2 := expShotWSSProcess
  let Z' : WSSProcess (ℝ × Bool) expShotMeasure 2 := smulWSSProcess (1 / 2) expShotWSSProcess
  let h : ℝ → ℝ := expImpulse ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] expImpulse
  let φ : ℝ → ℝ := expImpulse
  let k : ℝ → ℝ := expImpulse
  have hh : Integrable h volume := integrable_expConv
  have hφ : Integrable φ volume := integrable_expImpulse
  have hk₁ : Integrable k volume := integrable_expImpulse
  have hk₂ : MemLp k 2 volume := memLp_two_expImpulse
  have hm_mem : MemLp (scalarFourier expImpulse) ∞ volume := by
    refine memLp_top_of_bound (continuous_scalarFourier integrable_expImpulse).aestronglyMeasurable
      1 (Eventually.of_forall fun ω ↦ ?_)
    rw [scalarFourier_expImpulse, norm_inv]
    refine inv_le_one_of_one_le₀ ?_
    have hnorm : ‖1 + Complex.I * (ω : ℂ)‖ = √(1 + ω ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]
      have hre : (1 + Complex.I * (ω : ℂ)).re = 1 := by simp
      have him : (1 + Complex.I * (ω : ℂ)).im = ω := by simp
      rw [hre, him, mul_one, ← sq]
    rw [hnorm]
    exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg ω])
  let m : Lp ℂ ∞ (volume : Measure ℝ) := hm_mem.toLp (scalarFourier expImpulse)
  let sys := ltiRepSystem 0 1 h hh φ hφ Ψ J
  let 𝒜 : Set (SourceSpace (ℝ × Bool) (WindowSpace 0 1) expShotMeasure 2) :=
    {restrictWSS Z 0 1, restrictWSS Z' 0 1}
  let S_YY := fun ω ↦ (scalarFourier (ltiKernelYY Z.K h) ω).re
  let S_YX := scalarFourier (ltiKernelYX Z.K h φ)
  let S_XX := fun ω ↦ (scalarFourier (ltiKernelXX Z.K φ) ω).re
  let τ₀ : Lp (α := ℝ) ℂ 2 volume := (memLp_scalarFourier_two hk₁ hk₂).toLp (scalarFourier k)
  have hZ_ne : Z' ≠ Z := by
    intro hZZ
    have hK := congrArg (fun W ↦ matrixFourierTransform W.K 0 0 0) hZZ
    dsimp only [Z, Z'] at hK
    rw [smulWSSProcess_matrixFourierTransform, Matrix.smul_apply, smul_eq_mul,
      expShotWSSProcess_matrixFourierTransform] at hK
    norm_num at hK
  have hcost_Z_pos : 0 < costFunctional expShotMeasure sys (restrictWSS Z 0 1) 0 0 :=
    costFunctional_expShot_pos
  have hcost_Z'_eq : costFunctional expShotMeasure sys (restrictWSS Z' 0 1) 0 0 =
      (1 / 4 : ℝ) * costFunctional expShotMeasure sys (restrictWSS Z 0 1) 0 0 := by
    have hzero_clm : (0 : HilbertSchmidtOp ℝ (StrongDual ℝ (WindowSpace 0 1))
        (WindowSpace 0 1)).toContinuousLinearMap = 0 := by simp
    have h0_comp (X : Lp (StrongDual ℝ (WindowSpace 0 1)) 2 expShotMeasure) :
        (0 : HilbertSchmidtOp ℝ (StrongDual ℝ (WindowSpace 0 1))
          (WindowSpace 0 1)).toContinuousLinearMap.compLp X = 0 := by
      apply Lp.ext
      filter_upwards [(0 : HilbertSchmidtOp ℝ (StrongDual ℝ (WindowSpace 0 1))
        (WindowSpace 0 1)).toContinuousLinearMap.coeFn_compLp X,
        Lp.coeFn_zero (WindowSpace 0 1) 2 expShotMeasure] with ω h1 h2
      rw [h1, h2, hzero_clm, zero_apply, Pi.zero_apply]
    have hsmul_comp (X : SourceSpace (ℝ × Bool) (WindowSpace 0 1) expShotMeasure 2) :
        sys.S₁.compLp ((1 / 2 : ℝ) • X) = (1 / 2 : ℝ) • sys.S₁.compLp X := by
      apply Lp.ext
      filter_upwards [sys.S₁.coeFn_compLp ((1 / 2 : ℝ) • X),
        Lp.coeFn_smul (1 / 2 : ℝ) X,
        Lp.coeFn_smul (1 / 2 : ℝ) (sys.S₁.compLp X),
        sys.S₁.coeFn_compLp X] with ω h1 h2 h3 h4
      rw [h1, h2, Pi.smul_apply, map_smul, h3, Pi.smul_apply, h4]
    have hres : residualOut expShotMeasure sys (restrictWSS Z' 0 1) 0 0 =
        (1 / 2 : ℝ) • residualOut expShotMeasure sys (restrictWSS Z 0 1) 0 0 := by
      dsimp only [Z']
      rw [residualOut_def, residualOut_def, targetOut_def, targetOut_def,
        restrictWSS_smulWSSProcess, add_zero, add_zero, hsmul_comp,
        h0_comp, h0_comp, sub_zero, sub_zero]
    rw [costFunctional_def, costFunctional_def, hres, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs]
    norm_num
  have hcost_Z'_pos : 0 < costFunctional expShotMeasure sys (restrictWSS Z' 0 1) 0 0 := by
    rw [hcost_Z'_eq]; positivity
  have hcost_lt : costFunctional expShotMeasure sys (restrictWSS Z' 0 1) 0 0 <
      costFunctional expShotMeasure sys (restrictWSS Z 0 1) 0 0 := by
    rw [hcost_Z'_eq]; linarith
  have hrest_ne : restrictWSS Z' 0 1 ≠ restrictWSS Z 0 1 := fun heq ↦ by
    rw [heq] at hcost_lt; exact lt_irrefl _ hcost_lt
  have hpsd : ∀ ω : ℝ, (matrixFourierTransform Z.K ω - matrixFourierTransform Z'.K ω).PosSemidef :=
    fun ω ↦ by
    have hdiff : matrixFourierTransform Z.K ω - matrixFourierTransform Z'.K ω =
        ((3 / 4 : ℝ) : ℂ) • matrixFourierTransform Z.K ω := by
      dsimp only [Z, Z']
      rw [smulWSSProcess_matrixFourierTransform]
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    rw [hdiff]
    exact (Z.posSemidef_matrixFourierTransform ω).smul
      (Complex.zero_le_real.mpr (by norm_num))
  have hZ_mem : restrictWSS Z 0 1 ∈ 𝒜 := Set.mem_insert _ _
  have hZ'_mem : restrictWSS Z' 0 1 ∈ 𝒜 := Set.mem_insert_of_mem _ (Set.mem_singleton _)
  have hstab : restrictWSS Z' 0 1 ∈ stabilitySet expShotMeasure (restrictWSS Z 0 1) 𝒜 :=
    mem_stabilitySet_wss_of_ae_posSemidef Z Z' 0 1 hZ'_mem (Eventually.of_forall hpsd)
  have hext : ∀ T : HilbertSchmidtOp ℝ (StrongDual ℝ (WindowSpace 0 1)) (WindowSpace 0 1),
      costFunctional expShotMeasure sys (restrictWSS Z' 0 1) 0 T ≤
        costFunctional expShotMeasure sys (restrictWSS Z 0 1) 0 T ∧
      sSup ((fun A' ↦ costFunctional expShotMeasure sys A' 0 T) ''
          stabilitySet expShotMeasure (restrictWSS Z 0 1) 𝒜) =
        costFunctional expShotMeasure sys (restrictWSS Z 0 1) 0 T := fun T ↦ by
    have h := lti_wss_envelope_extremal_principle expShotMeasure 0 1 h hh φ hφ Ψ J Z Z' hZ_mem
      hZ'_mem (isAdmissibleBaseline_zero expShotMeasure (closure 𝒜))
      (Eventually.of_forall hpsd) T
    exact ⟨h.2.1, h.2.2⟩
  have hnorm_exp_sq (ω : ℝ) : ‖scalarFourier expImpulse ω‖ ^ 2 = (1 + ω ^ 2)⁻¹ := by
    rw [scalarFourier_expImpulse, norm_inv, inv_pow, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    have hre : (1 + Complex.I * (ω : ℂ)).re = 1 := by simp
    have him : (1 + Complex.I * (ω : ℂ)).im = ω := by simp
    rw [hre, him, mul_one, ← sq]
  have hS_XX_eq (ω : ℝ) : S_XX ω = (1 + ω ^ 2)⁻¹ ^ 2 := by
    dsimp only [S_XX, φ, Z]
    rw [scalarFourier_ltiKernelXX expShotWSSProcess.integrable_K hφ ω,
      expShotWSSProcess_matrixFourierTransform ω 1 1, hnorm_exp_sq ω, ← Complex.ofReal_mul,
      Complex.ofReal_re, ← sq]
  have hS_YX_eq (ω : ℝ) : S_YX ω =
      (1 + Complex.I * (ω : ℂ))⁻¹ * (((1 + ω ^ 2)⁻¹ ^ 2 : ℝ) : ℂ) := by
    dsimp only [S_YX, h, φ, Z]
    rw [scalarFourier_ltiKernelYX expShotWSSProcess.integrable_K hh hφ ω,
      expShotWSSProcess_matrixFourierTransform ω 0 1]
    have hH : scalarFourier (expImpulse ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] expImpulse) ω =
        scalarFourier expImpulse ω * scalarFourier expImpulse ω :=
      scalarFourier_convolution integrable_expImpulse integrable_expImpulse ω
    have hmul : scalarFourier expImpulse ω * conj (scalarFourier expImpulse ω) =
        (((1 + ω ^ 2)⁻¹ : ℝ) : ℂ) := by
      rw [scalarFourier_expImpulse, map_inv₀, ← mul_inv, Complex.mul_conj, Complex.normSq_apply]
      have hre : (1 + Complex.I * (ω : ℂ)).re = 1 := by simp
      have him : (1 + Complex.I * (ω : ℂ)).im = ω := by simp
      rw [hre, him, mul_one, ← sq]; norm_cast
    rw [hH]
    calc (scalarFourier expImpulse ω * scalarFourier expImpulse ω) *
          conj (scalarFourier expImpulse ω) * (((1 + ω ^ 2)⁻¹ : ℝ) : ℂ)
        = scalarFourier expImpulse ω *
            (scalarFourier expImpulse ω * conj (scalarFourier expImpulse ω)) *
            (((1 + ω ^ 2)⁻¹ : ℝ) : ℂ) := by ring
      _ = (1 + Complex.I * (ω : ℂ))⁻¹ * (((1 + ω ^ 2)⁻¹ ^ 2 : ℝ) : ℂ) := by
          rw [hmul, scalarFourier_expImpulse]; push_cast; ring
  have hS_YY_eq (ω : ℝ) : S_YY ω = (1 + ω ^ 2)⁻¹ ^ 3 := by
    dsimp only [S_YY, h, Z]
    rw [scalarFourier_ltiKernelYY expShotWSSProcess.integrable_K hh ω,
      expShotWSSProcess_matrixFourierTransform ω 0 0]
    have hH : scalarFourier (expImpulse ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] expImpulse) ω =
        scalarFourier expImpulse ω * scalarFourier expImpulse ω :=
      scalarFourier_convolution integrable_expImpulse integrable_expImpulse ω
    rw [hH, norm_mul, mul_pow, hnorm_exp_sq ω]
    simp only [Complex.ofReal_mul]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  have hS_XX_pos (ω : ℝ) : 0 < S_XX ω := by rw [hS_XX_eq ω]; positivity
  have hconj_ne (ω : ℝ) (hω : ω ≠ 0) : conj (S_YX ω) ≠ S_YX ω := by
    rw [hS_YX_eq ω]
    intro heq
    have him := congrArg Complex.im heq
    rw [Complex.conj_im] at him
    have him0 : ((1 + Complex.I * (ω : ℂ))⁻¹ * (((1 + ω ^ 2)⁻¹ ^ 2 : ℝ) : ℂ)).im = 0 := by
      linarith
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add] at him0
    have hnz : (1 + ω ^ 2)⁻¹ ^ 2 ≠ (0 : ℝ) := by positivity
    have him1 : ((1 + Complex.I * (ω : ℂ))⁻¹).im = 0 := (mul_eq_zero.mp him0).resolve_right hnz
    have hcalc : ((1 + Complex.I * (ω : ℂ))⁻¹).im = -ω / (1 + ω ^ 2) := by
      rw [Complex.inv_im]
      simp [Complex.normSq_apply]; ring
    rw [hcalc] at him1
    have h1w : 1 + ω ^ 2 ≠ (0 : ℝ) := by positivity
    exact hω (neg_eq_zero.mp ((div_eq_zero_iff.mp him1).resolve_right h1w))
  have hpinv_eq : spectralPseudoinverseSymbol S_YX S_XX = scalarFourier expImpulse := by
    ext ω
    rw [spectralPseudoinverseSymbol_apply, ite_eq_right (hS_XX_pos ω).ne', hS_YX_eq ω,
      hS_XX_eq ω, scalarFourier_expImpulse]
    have hnz : (((1 + ω ^ 2)⁻¹ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    rw [mul_div_cancel_right₀ _ hnz]
  have hmem_pinv : MemLp (spectralPseudoinverseSymbol S_YX S_XX) 2 volume := by
    rw [hpinv_eq]; exact memLp_scalarFourier_two integrable_expImpulse memLp_two_expImpulse
  obtain ⟨τ₀', ⟨hmin', hnorm', hae', huniq'⟩, huniq_min⟩ :=
    filtered_spectralSymbol_minNorm_eq_pseudoinverse Z hh hφ hmem_pinv
  have hτ₀_ae : (τ₀ : ℝ → ℂ) =ᵐ[volume] spectralPseudoinverseSymbol S_YX S_XX :=
    ((memLp_scalarFourier_two hk₁ hk₂).coeFn_toLp).trans hpinv_eq.symm.eventuallyEq
  have hτ₀_eq : τ₀ = τ₀' := Lp.ext (hτ₀_ae.trans hae'.symm)
  have hmin : IsSpectralSymbolMinimizer S_YY S_YX S_XX τ₀ := hτ₀_eq ▸ hmin'
  have hnorm_min : ∀ τ : Lp (α := ℝ) ℂ 2 volume,
      IsSpectralSymbolMinimizer S_YY S_YX S_XX τ → ‖τ₀‖ ≤ ‖τ‖ :=
    hτ₀_eq ▸ hnorm'
  have huniq : ∀ τ : Lp (α := ℝ) ℂ 2 volume,
      IsSpectralSymbolMinimizer S_YY S_YX S_XX τ → τ = τ₀ :=
    hτ₀_eq ▸ huniq'.mpr (Eventually.of_forall fun ω ↦ (hS_XX_pos ω).ne')
  have hm_ae : (m : ℝ → ℂ) =ᵐ[volume] spectralPseudoinverseSymbol S_YX S_XX :=
    hm_mem.coeFn_toLp.trans hpinv_eq.symm.eventuallyEq
  have hcost_zero : spectralCost S_YY S_YX S_XX τ₀ = 0 := by
    rw [spectralCost_def]
    have hae0 : (fun ω : ℝ ↦ S_YY ω - 2 * RCLike.re (conj (S_YX ω) * τ₀ ω) +
        S_XX ω * ‖τ₀ ω‖ ^ 2) =ᵐ[volume] fun _ ↦ 0 := by
      filter_upwards [(memLp_scalarFourier_two hk₁ hk₂).coeFn_toLp] with ω hω
      rw [hω, hS_YY_eq ω, hS_YX_eq ω, hS_XX_eq ω]
      have hconj_mul : conj ((1 + Complex.I * (ω : ℂ))⁻¹ * (((1 + ω ^ 2)⁻¹ ^ 2 : ℝ) : ℂ)) *
          scalarFourier expImpulse ω = (((1 + ω ^ 2)⁻¹ ^ 3 : ℝ) : ℂ) := by
        rw [map_mul, Complex.conj_ofReal, scalarFourier_expImpulse, mul_right_comm]
        have hc : (conj (1 + Complex.I * (ω : ℂ))⁻¹ * (1 + Complex.I * (ω : ℂ))⁻¹) =
            (((1 + ω ^ 2)⁻¹ : ℝ) : ℂ) := by
          rw [map_inv₀, ← mul_inv, mul_comm, Complex.mul_conj, Complex.normSq_apply]
          have hre : (1 + Complex.I * (ω : ℂ)).re = 1 := by simp
          have him : (1 + Complex.I * (ω : ℂ)).im = ω := by simp
          rw [hre, him, mul_one, ← sq]; norm_cast
        rw [hc]
        push_cast; ring
      rw [hconj_mul, RCLike.re_eq_complex_re, Complex.ofReal_re, hnorm_exp_sq ω]
      ring
    rw [integral_congr_ae hae0, integral_zero, mul_zero]
  have hres_zero : (∫ ω : ℝ × Bool, (fullLinePredResidual Z h φ k ω) ^ 2 ∂expShotMeasure) = 0 := by
    rw [integral_fullLinePredResidual_sq_eq_spectralCost Z hh hφ hk₁ hk₂, hcost_zero]
  have hk_ne_ae : ¬ (k =ᵐ[volume] 0) := by
    intro hk0
    have hft0 : scalarFourier k 0 = 0 := by
      rw [scalarFourier_apply]
      have hae : (fun t : ℝ ↦ Complex.exp (-(Complex.ofReal 0 * Complex.ofReal t) * Complex.I) *
          (k t : ℂ)) =ᵐ[volume] fun _ ↦ 0 := hk0.mono fun t ht ↦ by simp [ht]
      rw [integral_congr_ae hae, integral_zero]
    rw [show k = expImpulse from rfl, scalarFourier_expImpulse 0] at hft0
    norm_num at hft0
  have hm_ne : m ≠ 0 := by
    intro hm0
    have hm_zero : (m : ℝ → ℂ) =ᵐ[volume] 0 := by
      rw [hm0]; exact Lp.coeFn_zero ℂ ∞ volume
    have hae : scalarFourier expImpulse =ᵐ[volume] 0 :=
      hm_mem.coeFn_toLp.symm.trans hm_zero
    obtain ⟨ω, hω⟩ := hae.exists
    dsimp only [Pi.zero_apply] at hω
    rw [scalarFourier_expImpulse ω, inv_eq_zero] at hω
    have hre := congrArg Complex.re hω
    simp at hre
  exact ⟨ℝ × Bool, inferInstance, expShotMeasure, isProbabilityMeasure_expShot,
    Z, Z', h, φ, k, hh, hφ, hk₁, hk₂, m,
    hZ_ne, hrest_ne, hpsd, hstab, hcost_Z'_pos, hcost_lt, hext, hS_XX_pos, hconj_ne,
    hmin, hnorm_min, huniq, hτ₀_ae, hm_ae, hcost_zero, hres_zero,
    not_isHilbertSchmidt_fullLineConvOp hk₁ hk_ne_ae,
    (not_isHilbertSchmidt_fourierMultiplierCLM_iff m).mpr hm_ne⟩

end EndToEndWitness

end Papers.arxiv_2602_03330
end
end
