module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Adcock, Simone Brugiapaglia, Xuemeng
   Wang, "Into the danger zone: stable extrapolation in high-dimensional function and operator
   learning", arXiv:2609.36709, https://arxiv.org/abs/2609.36709. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_36709.Defs
public import Mathlib.Analysis.InnerProductSpace.l2Space

import PaperLib.Analysis.OrthogonalPolynomials.JacobiZeros
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.L2.Pi
import TauCeti.Analysis.InnerProductSpace.PolynomialCompleteness
import TauCeti.MeasureTheory.Integral.PiSystem
import TauCeti.Probability.Independence.InfinitePi

/-!
# $L^2(\varrho; \mathcal{Y})$ Completeness, Parseval Identities, and Best-Term Errors

Develops the complete $L^2(\varrho; \mathcal{Y})$ Hilbert-space theory of the multivariate tensor
Legendre system `tensorLegPoly` on `uniformProdMeasure`, together with sequence truncation and best
$s$-term, weighted $(k, \bm{w})$-term, and anchored $s$-term approximation errors:

- Orthonormal basis `univLegHilbertBasis` on `Lp ℝ 2 (uniformMeasure (-1) 1)` via
  `TauCeti.hilbertBasisOfWeightedMeasure`.
- Infinite-dimensional $L^2(\varrho)$ completeness (`ae_eq_zero_of_forall_legCoeff_eq_zero`) for
  both scalar and arbitrary complete inner-product codomains `Y`, proved via finite-cylinder
  product disintegration (`TauCeti.Probability.infinitePi_map_pair_domRestrict`), tensorized
  coordinate completeness (`TauCeti.orthogonal_span_range_L2piMul_eq_bot`), and the $\pi$-$\lambda$
  uniqueness theorem (`TauCeti.ae_eq_zero_of_setIntegral_eq_zero_of_isPiSystem`).
- Bessel inequality, Parseval's identity (`hasSum_norm_sq_legCoeff`,
  `tsum_norm_sq_legCoeff_eq_bochnerNorm_sq`), $L^2$-convergent Legendre expansions
  (`hasSum_partialLegExpansion_Lp`), finite-polynomial $L^2$ orthogonality
  (`integral_norm_sq_sub_sum_eq_add`), and $L^2$–weighted-$\ell^2$ truncation identities.
- Sequence truncation `truncSeq`, best $s$-term error `sigmaS`, weighted best $(k, \bm{w})$-term
  error `weightedBestError`, and anchored best $s$-term error `anchoredBestError`.

## Source correspondence

Corresponds to `arXiv_main_renamed.tex` (`§2.1`, `§2.3`) and
`arXiv_supplement_renamed.tex` (`§A.1`, `§A.2`, `§A.3`).
-/

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2609_36709

public section

/-! ### 1. Univariate and Multivariate $L^2(\varrho)$ Completeness -/

private noncomputable def univLegPolyRat (n : ℕ) : Polynomial ℝ :=
  Polynomial.C (Real.sqrt (2 * (n : ℝ) + 1)) *
    (PaperLib.Polynomial.legendre n).map (algebraMap ℚ ℝ)

private lemma eval_univLegPolyRat (n : ℕ) (x : ℝ) :
    (univLegPolyRat n).eval x = univLegPoly n x := by
  rw [univLegPolyRat, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map,
    ← Polynomial.aeval_def, univLegPoly_def]

private lemma degree_univLegPolyRat (n : ℕ) : (univLegPolyRat n).degree = (n : WithBot ℕ) := by
  have hsqrt : Real.sqrt (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  have hmap : (PaperLib.Polynomial.legendre n).map (algebraMap ℚ ℝ) =
      Polynomial.jacobiPoly ℝ 0 0 n :=
    Polynomial.legendre_map_eq_jacobiPoly ℝ n
  have hne : Polynomial.jacobiPoly ℝ 0 0 n ≠ 0 :=
    Polynomial.jacobiPoly_ne_zero_of_gt_neg_one (by norm_num) 0 n
  have hnat : (Polynomial.jacobiPoly ℝ 0 0 n).natDegree = n :=
    Polynomial.natDegree_jacobiPoly_of_gt_neg_one (by norm_num) (by norm_num) n
  rw [univLegPolyRat, hmap, Polynomial.degree_C_mul hsqrt, Polynomial.degree_eq_natDegree hne, hnat]

private lemma exp_moment_uniformMeasure :
    ∃ a : ℝ, 0 < a ∧
      Integrable (fun x : ℝ ↦ Real.exp (a * |x|))
        ((TauCeti.Probability.uniformMeasure (-1) 1).withDensity
          fun _ ↦ ENNReal.ofReal 1) := by
  refine ⟨1, one_pos, ?_⟩
  rw [show ENNReal.ofReal (1 : ℝ) = 1 by simp]
  rw [show (fun _ : ℝ ↦ (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one]
  exact TauCeti.Probability.integrable_uniformMeasure
    ((Real.continuous_exp.comp
      (continuous_const.mul continuous_abs)).continuousOn.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self)

private lemma memLp_univLegPolyRat (n : ℕ) :
    MemLp (fun x : ℝ ↦ (algebraMap ℝ ℝ) ((univLegPolyRat n).eval x / Real.sqrt 1)) 2
      ((TauCeti.Probability.uniformMeasure (-1) 1).withDensity fun _ ↦ ENNReal.ofReal 1) :=
  TauCeti.memLp_two_bareNormalized (𝕜 := ℝ) exp_moment_uniformMeasure univLegPolyRat
    (fun _ ↦ 1) n

private lemma integral_univLegPolyRat_mul (m n : ℕ) :
    ∫ x : ℝ, (univLegPolyRat m).eval x * (univLegPolyRat n).eval x * 1
        ∂TauCeti.Probability.uniformMeasure (-1) 1 = if m = n then 1 else 0 := by
  simp_rw [mul_one, eval_univLegPolyRat]
  exact integral_univLegPoly_mul_uniformMeasure m n

private noncomputable def univLegHilbertBasisAux :
    HilbertBasis ℕ ℝ
      (Lp ℝ 2 ((TauCeti.Probability.uniformMeasure (-1) 1).withDensity
        fun _ ↦ ENNReal.ofReal 1)) :=
  TauCeti.hilbertBasisOfWeightedMeasure (𝕜 := ℝ)
    (fun n x ↦ (univLegPolyRat n).eval x)
    (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))
    (ae_of_all _ fun _ ↦ zero_le_one)
    aemeasurable_const (fun _ ↦ one_pos)
    integral_univLegPolyRat_mul
    memLp_univLegPolyRat
    (TauCeti.orthogonal_span_range_bareNormalizedLp_eq_bot (𝕜 := ℝ)
      univLegPolyRat (fun _ ↦ 1) (fun _ ↦ 1) degree_univLegPolyRat (fun _ ↦ one_pos)
      exp_moment_uniformMeasure memLp_univLegPolyRat)

/-- Orthonormal Hilbert basis of `L²(uniformMeasure (-1) 1)` given by `univLegPoly`. -/
noncomputable def univLegHilbertBasis :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (TauCeti.Probability.uniformMeasure (-1) 1)) :=
  have hmeas :
      (TauCeti.Probability.uniformMeasure (-1) 1).withDensity (fun _ ↦ ENNReal.ofReal 1) =
        TauCeti.Probability.uniformMeasure (-1) 1 := by
    simp
  hmeas ▸ univLegHilbertBasisAux

end
@[expose] public section

section Completeness

theorem coeFn_univLegHilbertBasis (n : ℕ) :
    ⇑(univLegHilbertBasis n) =ᵐ[TauCeti.Probability.uniformMeasure (-1) 1] univLegPoly n := by
  have hmeas :
      (TauCeti.Probability.uniformMeasure (-1) 1).withDensity (fun _ ↦ ENNReal.ofReal 1) =
        TauCeti.Probability.uniformMeasure (-1) 1 := by
    simp
  let u := TauCeti.Probability.uniformMeasure (-1) 1
  have haux :
      ∀ {ν : Measure ℝ} (hν : ν = u.withDensity (fun _ ↦ ENNReal.ofReal 1)),
        ⇑((hν.symm ▸ univLegHilbertBasisAux : HilbertBasis ℕ ℝ (Lp ℝ 2 ν)) n) =ᵐ[ν]
          univLegPoly n := by
    intro ν hν
    subst hν
    have hcoe : ⇑univLegHilbertBasisAux =
        TauCeti.bareNormalizedLp (𝕜 := ℝ)
          (fun n x ↦ (univLegPolyRat n).eval x) (fun _ ↦ 1) (fun _ ↦ 1)
          memLp_univLegPolyRat :=
      TauCeti.coe_hilbertBasisOfWeightedMeasure _ _ _ _ _ _ _ _ _
    rw [hcoe]
    filter_upwards [TauCeti.coeFn_bareNormalizedLp (𝕜 := ℝ)
      (fun n x ↦ (univLegPolyRat n).eval x) (fun _ ↦ 1) (fun _ ↦ 1)
      memLp_univLegPolyRat n] with x hx
    rw [Real.sqrt_one, div_one, eval_univLegPolyRat] at hx
    exact hx
  dsimp only [univLegHilbertBasis]
  exact haux hmeas.symm

/-- Every tensor Legendre polynomial `tensorLegPoly n` lies in `L²(uniformProdMeasure)`. -/
theorem memLp_tensorLegPoly (n : ℕ →₀ ℕ) : MemLp (tensorLegPoly n) 2 uniformProdMeasure := by
  refine MemLp.of_bound (measurable_tensorLegPoly n).aestronglyMeasurable (idWeight n) ?_
  filter_upwards [ae_mem_unitCube_uniformProdMeasure] with x hx
  simpa only [Real.norm_eq_abs] using abs_tensorLegPoly_le_idWeight hx

private noncomputable def piComplMeasEquiv (s : Finset ℕ) :
    (ℕ → ℝ) ≃ᵐ ((↥s → ℝ) × (↥((s : Set ℕ)ᶜ) → ℝ)) where
  toFun x := (fun i ↦ x i.1, (s : Set ℕ)ᶜ.domRestrict x)
  invFun p i := if hi : i ∈ s then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
  left_inv x := by ext i; dsimp; split_ifs <;> rfl
  right_inv p := by
    ext ⟨i, hi⟩ <;> dsimp
    · simp [hi]
    · simp only [Set.mem_compl_iff, Finset.mem_coe] at hi
      simp [hi]
  measurable_toFun :=
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1).prodMk
      (Set.measurable_restrict (s : Set ℕ)ᶜ)
  measurable_invFun := measurable_pi_iff.mpr fun i ↦ by
    by_cases hi : i ∈ s
    · convert (measurable_pi_apply (a := (⟨i, hi⟩ : ↥s))).comp measurable_fst using 1
      ext p; dsimp [MeasurableEquiv.symm, Equiv.symm]; simp [hi]
    · convert (measurable_pi_apply (a := (⟨i, hi⟩ : ↥((s : Set ℕ)ᶜ)))).comp
          measurable_snd using 1
      ext p; dsimp [MeasurableEquiv.symm, Equiv.symm]; simp [hi]

private lemma uniformProdMeasure_map_piComplMeasEquiv (s : Finset ℕ) :
    uniformProdMeasure.map (piComplMeasEquiv s) =
      (Measure.pi fun _ : ↥s ↦ TauCeti.Probability.uniformMeasure (-1) 1).prod
        (Measure.infinitePi fun _ : ↥((s : Set ℕ)ᶜ) ↦
          TauCeti.Probability.uniformMeasure (-1) 1) := by
  let u := TauCeti.Probability.uniformMeasure (-1) 1
  let eSet : (ℕ → ℝ) → (↥(s : Set ℕ) → ℝ) × (↥((s : Set ℕ)ᶜ) → ℝ) :=
    fun x ↦ ((s : Set ℕ).domRestrict x, (s : Set ℕ)ᶜ.domRestrict x)
  let φ : (↥(s : Set ℕ) → ℝ) → (↥s → ℝ) := fun y i ↦ y ⟨i.1, Finset.mem_coe.mpr i.2⟩
  have heSet_meas : Measurable eSet :=
    (Set.measurable_restrict (s : Set ℕ)).prodMk (Set.measurable_restrict (s : Set ℕ)ᶜ)
  have hφ_meas : Measurable φ :=
    measurable_pi_iff.mpr fun i ↦
      measurable_pi_apply (a := (⟨i.1, Finset.mem_coe.mpr i.2⟩ : ↥(s : Set ℕ)))
  have hcomp : (piComplMeasEquiv s : (ℕ → ℝ) → _) = (Prod.map φ id) ∘ eSet := rfl
  have hpair := TauCeti.Probability.infinitePi_map_pair_domRestrict (S := (s : Set ℕ))
    (T := (s : Set ℕ)ᶜ) (fun _ : ℕ ↦ u) disjoint_compl_right
  have hinj : Function.Injective (fun i : ↥s ↦ (⟨i.1, Finset.mem_coe.mpr i.2⟩ : ↥(s : Set ℕ))) :=
    fun _ _ h ↦ Subtype.ext (congrArg Subtype.val h)
  have hφ_map : (Measure.infinitePi (fun _ : ↥(s : Set ℕ) ↦ u)).map φ =
      Measure.infinitePi (fun _ : ↥s ↦ u) :=
    Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ↥(s : Set ℕ) ↦ u) hinj
  have hφ_mp : MeasurePreserving φ (Measure.infinitePi fun _ : ↥(s : Set ℕ) ↦ u)
      (Measure.pi fun _ : ↥s ↦ u) :=
    ⟨hφ_meas, hφ_map.trans (Measure.infinitePi_eq_pi (μ := fun _ : ↥s ↦ u))⟩
  have hid_mp : MeasurePreserving id (Measure.infinitePi fun _ : ↥((s : Set ℕ)ᶜ) ↦ u)
      (Measure.infinitePi fun _ : ↥((s : Set ℕ)ᶜ) ↦ u) :=
    MeasurePreserving.id _
  rw [uniformProdMeasure_def, hcomp, ← Measure.map_map (hφ_meas.prodMap measurable_id) heSet_meas]
  change Measure.map (Prod.map φ id) (Measure.map eSet (Measure.infinitePi fun _ ↦ u)) = _
  rw [hpair]
  exact (hφ_mp.prod hid_mp).map_eq

private lemma measurePreserving_piComplMeasEquiv_symm (s : Finset ℕ) :
    MeasurePreserving (piComplMeasEquiv s).symm
      ((Measure.pi fun _ : ↥s ↦ TauCeti.Probability.uniformMeasure (-1) 1).prod
        (Measure.infinitePi fun _ : ↥((s : Set ℕ)ᶜ) ↦
          TauCeti.Probability.uniformMeasure (-1) 1))
      uniformProdMeasure := by
  let e := piComplMeasEquiv s
  refine ⟨e.symm.measurable, ?_⟩
  rw [← uniformProdMeasure_map_piComplMeasEquiv s,
    Measure.map_map e.symm.measurable e.measurable]
  have hid : ((e.symm : _ → _) ∘ (e : _ → _)) = id := funext fun x ↦ e.symm_apply_apply x
  rw [hid, Measure.map_id]

private lemma integral_sq_prob_ge_sq_integral {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {f : Ω → ℝ} (hf2 : Integrable (fun z ↦ f z ^ 2) ν)
    (hf1 : Integrable f ν) :
    (∫ z, f z ∂ν) ^ 2 ≤ ∫ z, f z ^ 2 ∂ν := by
  let c : ℝ := ∫ z, f z ∂ν
  have hfun : (fun z ↦ (f z - c) ^ 2) = fun z ↦ (f z ^ 2 - 2 * c * f z) + c ^ 2 := by
    ext z; ring
  have hnn : 0 ≤ ∫ z, (f z - c) ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
  have heq : ∫ z, (f z - c) ^ 2 ∂ν = (∫ z, f z ^ 2 ∂ν) - c ^ 2 := by
    rw [hfun, integral_add (f := fun z ↦ f z ^ 2 - 2 * c * f z) (g := fun _ ↦ c ^ 2)
        (hf2.sub (hf1.const_mul (2 * c))) (integrable_const _),
      integral_sub (f := fun z ↦ f z ^ 2) (g := fun z ↦ 2 * c * f z)
        hf2 (hf1.const_mul (2 * c)),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    change (∫ z, f z ^ 2 ∂ν) - 2 * c * c + c ^ 2 = _
    ring
  linarith

private lemma scalar_ae_eq_zero_on_cylinder_slice {g : (ℕ → ℝ) → ℝ}
    (hg : MemLp g 2 uniformProdMeasure)
    (hzero : ∀ n : ℕ →₀ ℕ, ∫ x, g x * tensorLegPoly n x ∂uniformProdMeasure = 0)
    (s : Finset ℕ) :
    let e := piComplMeasEquiv s
    let μ_s : Measure (↥s → ℝ) :=
      Measure.pi fun _ : ↥s ↦ TauCeti.Probability.uniformMeasure (-1) 1
    let μ_sc : Measure (↥((s : Set ℕ)ᶜ) → ℝ) :=
      Measure.infinitePi fun _ : ↥((s : Set ℕ)ᶜ) ↦ TauCeti.Probability.uniformMeasure (-1) 1
    (fun y : ↥s → ℝ ↦ ∫ z, g (e.symm (y, z)) ∂μ_sc) =ᵐ[μ_s] 0 := by
  classical
  intro e μ_s μ_sc
  have _ : IsProbabilityMeasure μ_s := by dsimp only [μ_s]; infer_instance
  have _ : IsProbabilityMeasure μ_sc := by dsimp only [μ_sc]; infer_instance
  have he_symm_mp : MeasurePreserving e.symm (μ_s.prod μ_sc) uniformProdMeasure :=
    measurePreserving_piComplMeasEquiv_symm s
  let G : (↥s → ℝ) × (↥((s : Set ℕ)ᶜ) → ℝ) → ℝ := fun p ↦ g (e.symm p)
  have hG : MemLp G 2 (μ_s.prod μ_sc) := hg.comp_measurePreserving he_symm_mp
  have hG1 : Integrable G (μ_s.prod μ_sc) := hG.integrable one_le_two
  have hG2 : Integrable (fun p ↦ G p ^ 2) (μ_s.prod μ_sc) := by
    simpa only [Real.norm_eq_abs, sq_abs] using hG.norm.integrable_sq
  let slice : (↥s → ℝ) → ℝ := fun y ↦ ∫ z, G (y, z) ∂μ_sc
  have hslice_meas : AEStronglyMeasurable slice μ_s := hG1.integral_prod_left.aestronglyMeasurable
  have hslice_memLp : MemLp slice 2 μ_s := by
    rw [memLp_two_iff_integrable_sq hslice_meas]
    have hpt : ∀ᵐ y ∂μ_s, ‖slice y ^ 2‖ ≤ ∫ z, G (y, z) ^ 2 ∂μ_sc := by
      filter_upwards [hG1.prod_right_ae, hG2.prod_right_ae] with y hy1 hy2
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact integral_sq_prob_ge_sq_integral hy2 hy1
    exact hG2.integral_prod_left.mono' (hslice_meas.pow 2) hpt
  let sliceLp : Lp ℝ 2 μ_s := hslice_memLp.toLp slice
  have hslice_orth : ∀ k : ↥s → ℕ,
      inner ℝ (TauCeti.L2piMul fun i : ↥s ↦ univLegHilbertBasis (k i)) sliceLp = 0 := by
    intro k
    let n : ℕ →₀ ℕ := Finsupp.onFinset s (fun i ↦ if hi : i ∈ s then k ⟨i, hi⟩ else 0)
      fun i hi ↦ by by_contra his; simp [his] at hi
    have hn_supp : n.support ⊆ s := Finsupp.support_onFinset_subset
    have hn_apply : ∀ (i : ↥s), n i.1 = k i := fun i ↦ by
      simp [n]
    let basisProd := TauCeti.L2piMul fun i : ↥s ↦ univLegHilbertBasis (k i)
    have hbasis_ae : ⇑basisProd =ᵐ[μ_s] fun y ↦ ∏ i : ↥s, univLegPoly (k i) (y i) := by
      have hae_coord : ∀ᵐ y ∂μ_s,
          ∀ i : ↥s, univLegHilbertBasis (k i) (y i) = univLegPoly (k i) (y i) := by
        rw [ae_all_iff]
        intro i
        exact (Measure.quasiMeasurePreserving_eval
          (fun _ : ↥s ↦ TauCeti.Probability.uniformMeasure (-1) 1) i).tendsto_ae.eventually
          (coeFn_univLegHilbertBasis (k i))
      filter_upwards [TauCeti.coeFn_L2piMul (fun i : ↥s ↦ univLegHilbertBasis (k i)),
        hae_coord] with y hy1 hy2
      rw [hy1]
      exact Finset.prod_congr rfl fun i _ ↦ hy2 i
    have hpoly_eq : ∀ y z,
        (∏ i : ↥s, univLegPoly (k i) (y i)) = tensorLegPoly n (e.symm (y, z)) := by
      intro y z
      rw [tensorLegPoly_eq_prod_of_subset n hn_supp, ← Finset.prod_coe_sort s]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hev : e.symm (y, z) i.1 = y i := by simp [e, piComplMeasEquiv]
      rw [hn_apply i, hev]
    have hΨG : MemLp (fun p ↦ tensorLegPoly n (e.symm p)) 2 (μ_s.prod μ_sc) :=
      (memLp_tensorLegPoly n).comp_measurePreserving he_symm_mp
    have hint_prod : Integrable (fun p ↦ tensorLegPoly n (e.symm p) * G p) (μ_s.prod μ_sc) :=
      hΨG.integrable_mul hG
    rw [MeasureTheory.L2.inner_def]
    calc ∫ y, inner ℝ (basisProd y) (sliceLp y) ∂μ_s
      _ = ∫ y, (∏ i : ↥s, univLegPoly (k i) (y i)) * slice y ∂μ_s := by
          refine integral_congr_ae ?_
          filter_upwards [hbasis_ae, hslice_memLp.coeFn_toLp] with y hb hs
          rw [hb, hs, RCLike.inner_apply, conj_trivial, mul_comm]
      _ = ∫ y, ∫ z, (tensorLegPoly n (e.symm (y, z)) * G (y, z)) ∂μ_sc ∂μ_s := by
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          dsimp only [slice]
          simp_rw [← hpoly_eq y, integral_const_mul]
      _ = ∫ p, tensorLegPoly n (e.symm p) * G p ∂(μ_s.prod μ_sc) :=
          (integral_prod _ hint_prod).symm
      _ = ∫ x, tensorLegPoly n x * g x ∂uniformProdMeasure := by
          rw [← he_symm_mp.map_eq, integral_map e.symm.measurable.aemeasurable
            (he_symm_mp.map_eq ▸
              ((memLp_tensorLegPoly n).aestronglyMeasurable.mul hg.aestronglyMeasurable))]
      _ = ∫ x, g x * tensorLegPoly n x ∂uniformProdMeasure := by
          simp_rw [mul_comm (tensorLegPoly n _)]
      _ = 0 := hzero n
  have hbot : sliceLp ∈
      (Submodule.span ℝ (Set.range fun k : ↥s → ℕ ↦
        TauCeti.L2piMul fun i : ↥s ↦ univLegHilbertBasis (k i)))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem _ hmem =>
        obtain ⟨k, rfl⟩ := hmem
        exact hslice_orth k
    | zero => exact inner_zero_left _
    | add _ _ _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
    | smul r _ _ hu => rw [real_inner_smul_left, hu, mul_zero]
  rw [TauCeti.orthogonal_span_range_L2piMul_eq_bot (fun _ ↦ univLegHilbertBasis),
    Submodule.mem_bot] at hbot
  have hzero_lp : (sliceLp : (↥s → ℝ) → ℝ) =ᵐ[μ_s] 0 := by
    rw [hbot]; exact Lp.coeFn_zero ℝ 2 μ_s
  exact (hslice_memLp.coeFn_toLp.symm).trans hzero_lp

private lemma scalar_ae_eq_zero_of_forall_legCoeff_eq_zero {g : (ℕ → ℝ) → ℝ}
    (hg : MemLp g 2 uniformProdMeasure)
    (hzero : ∀ n : ℕ →₀ ℕ, ∫ x, g x * tensorLegPoly n x ∂uniformProdMeasure = 0) :
    g =ᵐ[uniformProdMeasure] 0 := by
  have hg1 : Integrable g uniformProdMeasure := hg.integrable one_le_two
  refine TauCeti.ae_eq_zero_of_setIntegral_eq_zero_of_isPiSystem
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
    (fun _ : Unit ↦ Set.univ) (fun _ ↦ univ_mem_measurableCylinders _) (iUnion_const Set.univ)
    (fun _ ↦ hg1.integrableOn) ?_
  intro c hc
  have hc_meas : MeasurableSet c := MeasurableSet.of_mem_measurableCylinders hc
  obtain ⟨s, B, hB_meas, rfl⟩ := (mem_measurableCylinders c).mp hc
  let e := piComplMeasEquiv s
  let μ_s : Measure (↥s → ℝ) :=
    Measure.pi fun _ : ↥s ↦ TauCeti.Probability.uniformMeasure (-1) 1
  let μ_sc : Measure (↥((s : Set ℕ)ᶜ) → ℝ) :=
    Measure.infinitePi fun _ : ↥((s : Set ℕ)ᶜ) ↦ TauCeti.Probability.uniformMeasure (-1) 1
  have he_symm_mp : MeasurePreserving e.symm (μ_s.prod μ_sc) uniformProdMeasure :=
    measurePreserving_piComplMeasEquiv_symm s
  have hG1 : Integrable (fun p ↦ g (e.symm p)) (μ_s.prod μ_sc) :=
    (hg.comp_measurePreserving he_symm_mp).integrable one_le_two
  have hind_int : Integrable (fun p ↦ (B ×ˢ (Set.univ : Set (↥((s : Set ℕ)ᶜ) → ℝ))).indicator
      (fun q ↦ g (e.symm q)) p) (μ_s.prod μ_sc) :=
    hG1.indicator (hB_meas.prod MeasurableSet.univ)
  have hslice_zero := scalar_ae_eq_zero_on_cylinder_slice hg hzero s
  have hc_pre : ∀ p : (↥s → ℝ) × (↥((s : Set ℕ)ᶜ) → ℝ),
      e.symm p ∈ cylinder s B ↔ p.1 ∈ B := fun p ↦ by
    simp only [mem_cylinder, e, piComplMeasEquiv]
    change (fun i : ↥s ↦ if hi : i.1 ∈ s then p.1 ⟨i.1, hi⟩ else p.2 ⟨i.1, hi⟩) ∈ B ↔ p.1 ∈ B
    have heq : (fun i : ↥s ↦ if hi : i.1 ∈ s then p.1 ⟨i.1, hi⟩ else p.2 ⟨i.1, hi⟩) = p.1 := by
      ext i; simp [i.2]
    rw [heq]
  rw [← integral_indicator hc_meas]
  have hcomp : ∫ x, (cylinder s B).indicator g x ∂uniformProdMeasure =
      ∫ p, (B ×ˢ (Set.univ : Set (↥((s : Set ℕ)ᶜ) → ℝ))).indicator (fun q ↦ g (e.symm q)) p
        ∂(μ_s.prod μ_sc) := by
    rw [← he_symm_mp.map_eq, integral_map e.symm.measurable.aemeasurable
      (he_symm_mp.map_eq ▸ hg1.aestronglyMeasurable.indicator hc_meas)]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    by_cases hp : p.1 ∈ B
    · have h1 : e.symm p ∈ cylinder s B := (hc_pre p).mpr hp
      have h2 : p ∈ B ×ˢ (Set.univ : Set (↥((s : Set ℕ)ᶜ) → ℝ)) := ⟨hp, trivial⟩
      simp [h1, h2]
    · have h1 : e.symm p ∉ cylinder s B := fun h ↦ hp ((hc_pre p).mp h)
      have h2 : p ∉ B ×ˢ (Set.univ : Set (↥((s : Set ℕ)ᶜ) → ℝ)) := fun h ↦ hp h.1
      simp [h1, h2]
  rw [hcomp, integral_prod _ hind_int]
  have hinner : ∫ y, ∫ z, (B ×ˢ (Set.univ : Set (↥((s : Set ℕ)ᶜ) → ℝ))).indicator
      (fun q ↦ g (e.symm q)) (y, z) ∂μ_sc ∂μ_s =
      ∫ y in B, ∫ z, g (e.symm (y, z)) ∂μ_sc ∂μ_s := by
    rw [← integral_indicator hB_meas]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hy : y ∈ B
    · simp only [Set.indicator_of_mem hy]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      simp [hy]
    · simp only [Set.indicator_of_notMem hy]
      have hz0 : (fun z ↦ (B ×ˢ (Set.univ : Set (↥((s : Set ℕ)ᶜ) → ℝ))).indicator
          (fun q ↦ g (e.symm q)) (y, z)) = 0 := by
        ext z; simp [hy]
      simp [hz0]
  rw [hinner, setIntegral_congr_ae hB_meas (hslice_zero.mono fun _ hy _ ↦ hy)]
  simp

/-- Integrability of `tensorLegPoly n x • f x` when `f ∈ L²(uniformProdMeasure)`. -/
theorem integrable_tensorLegPoly_smul {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : (ℕ → ℝ) → Y} (hf : MemLp f 2 uniformProdMeasure) (n : ℕ →₀ ℕ) :
    Integrable (fun x ↦ tensorLegPoly n x • f x) uniformProdMeasure := by
  have hmeas : AEStronglyMeasurable (fun x ↦ tensorLegPoly n x • f x) uniformProdMeasure :=
    (measurable_tensorLegPoly n).aestronglyMeasurable.smul hf.aestronglyMeasurable
  have hf1 : Integrable f uniformProdMeasure := hf.integrable one_le_two
  refine (hf1.norm.const_mul (idWeight n)).mono' hmeas ?_
  filter_upwards [ae_mem_unitCube_uniformProdMeasure] with x hx
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_tensorLegPoly_le_idWeight hx) (norm_nonneg _)

/-- **Completeness of `tensorLegPoly` in `L²(uniformProdMeasure; Y)`** for any complete real
inner-product space `Y` (without requiring separability of `Y`). -/
theorem ae_eq_zero_of_forall_legCoeff_eq_zero {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [CompleteSpace Y] {f : (ℕ → ℝ) → Y}
    (hf : MemLp f 2 uniformProdMeasure) (hzero : ∀ n : ℕ →₀ ℕ, legCoeff f n = 0) :
    f =ᵐ[uniformProdMeasure] 0 := by
  obtain ⟨t, ht_sep, ht_ae⟩ := hf.aestronglyMeasurable.isSeparable_ae_range
  obtain ⟨D, hD_count, hD_sub⟩ := ht_sep
  have hinner_zero : ∀ v : Y, (fun x ↦ inner ℝ v (f x)) =ᵐ[uniformProdMeasure] 0 := by
    intro v
    have hmeas_v : AEStronglyMeasurable (fun x ↦ inner ℝ v (f x)) uniformProdMeasure :=
      (innerSL ℝ v).continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable
    have hfv : MemLp (fun x ↦ inner ℝ v (f x)) 2 uniformProdMeasure := by
      refine (hf.norm.const_mul ‖v‖).mono' hmeas_v (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs]
      exact abs_real_inner_le_norm v (f x)
    refine scalar_ae_eq_zero_of_forall_legCoeff_eq_zero hfv fun n ↦ ?_
    have hint : Integrable (fun x ↦ tensorLegPoly n x • f x) uniformProdMeasure :=
      integrable_tensorLegPoly_smul hf n
    have hcomm := (innerSL ℝ v).integral_comp_comm hint
    have heq : (fun x ↦ inner ℝ v (f x) * tensorLegPoly n x) =
        fun x ↦ (innerSL ℝ v) (tensorLegPoly n x • f x) := by
      ext x
      change inner ℝ v (f x) * tensorLegPoly n x = inner ℝ v (tensorLegPoly n x • f x)
      rw [real_inner_smul_right, mul_comm]
    rw [heq, hcomm]
    change (innerSL ℝ v) (legCoeff f n) = 0
    rw [hzero n, map_zero]
  have hae_D : ∀ᵐ x ∂uniformProdMeasure, ∀ v ∈ D, inner ℝ v (f x) = 0 :=
    (ae_ball_iff hD_count).mpr fun v _ ↦ hinner_zero v
  filter_upwards [ht_ae, hae_D] with x hxt hxD
  have hmem : f x ∈ closure D := hD_sub hxt
  have hcont : Continuous fun w : Y ↦ inner ℝ w (f x) :=
    continuous_inner.comp (continuous_id.prodMk continuous_const)
  have hclosed : IsClosed {w : Y | inner ℝ w (f x) = 0} := isClosed_singleton.preimage hcont
  have hclos : closure D ⊆ {w : Y | inner ℝ w (f x) = 0} := closure_minimal hxD hclosed
  have hself : inner ℝ (f x) (f x) = 0 := hclos hmem
  exact inner_self_eq_zero.mp hself

end Completeness

/-! ### 2. Parseval's Identity and $L^2(\varrho; \mathcal{Y})$ Series Convergence -/

section ParsevalAndConvergence

theorem memLp_partialLegTerm {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (y : Y) (n : ℕ →₀ ℕ) :
    MemLp (fun x ↦ tensorLegPoly n x • y) 2 uniformProdMeasure := by
  refine MemLp.of_bound
    ((continuous_tensorLegPoly n).smul continuous_const).aestronglyMeasurable
    (idWeight n * ‖y‖) ?_
  filter_upwards [ae_mem_unitCube_uniformProdMeasure] with x hx
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_tensorLegPoly_le_idWeight hx) (norm_nonneg _)

theorem memLp_sum_tensorLegPoly {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (S : Finset (ℕ →₀ ℕ)) (c : (ℕ →₀ ℕ) → Y) :
    MemLp (fun x ↦ ∑ n ∈ S, tensorLegPoly n x • c n) 2 uniformProdMeasure := by
  classical
  induction S using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact MemLp.zero
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (memLp_partialLegTerm (c a) a).add ih

theorem memLp_partialLegExpansion {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : (ℕ → ℝ) → Y) (S : Finset (ℕ →₀ ℕ)) :
    MemLp (partialLegExpansion f S) 2 uniformProdMeasure :=
  memLp_sum_tensorLegPoly S (legCoeff f)

theorem integral_norm_sq_sum_tensorLegPoly {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] (S : Finset (ℕ →₀ ℕ)) (c : (ℕ →₀ ℕ) → Y) :
    ∫ x, ‖∑ n ∈ S, tensorLegPoly n x • c n‖ ^ 2 ∂uniformProdMeasure =
      ∑ n ∈ S, ‖c n‖ ^ 2 := by
  classical
  have hfun : (fun x ↦ ‖∑ n ∈ S, tensorLegPoly n x • c n‖ ^ 2) =
      fun x ↦ ∑ m ∈ S, ∑ n ∈ S,
        (tensorLegPoly m x * tensorLegPoly n x) * inner ℝ (c m) (c n) := by
    ext x
    rw [← real_inner_self_eq_norm_sq, inner_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [sum_inner]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm (c n) (c m)]; ring
  rw [hfun, integral_finsetSum S fun m _ ↦ integrable_finsetSum S fun n _ ↦
    (integrable_tensorLegPoly_mul m n).mul_const _]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [integral_finsetSum S fun n _ ↦ (integrable_tensorLegPoly_mul m n).mul_const _,
    Finset.sum_eq_single m]
  · rw [integral_mul_const, integral_tensorLegPoly_mul m m]
    simp
  · intro n _ hne
    rw [integral_mul_const, integral_tensorLegPoly_mul m n]
    simp [hne.symm]
  · intro hmS; exact False.elim (hmS hm)

theorem integral_norm_sq_sub_sum_tensorLegPoly {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [CompleteSpace Y] {f : (ℕ → ℝ) → Y}
    (hf : MemLp f 2 uniformProdMeasure) (S : Finset (ℕ →₀ ℕ)) (d : (ℕ →₀ ℕ) → Y) :
    ∫ x, ‖f x - ∑ n ∈ S, tensorLegPoly n x • d n‖ ^ 2 ∂uniformProdMeasure =
      (∫ x, ‖f x‖ ^ 2 ∂uniformProdMeasure) -
        2 * ∑ n ∈ S, inner ℝ (legCoeff f n) (d n) + ∑ n ∈ S, ‖d n‖ ^ 2 := by
  let P : (ℕ → ℝ) → Y := fun x ↦ ∑ n ∈ S, tensorLegPoly n x • d n
  have hf2 : Integrable (fun x ↦ ‖f x‖ ^ 2) uniformProdMeasure := hf.norm.integrable_sq
  have hP_mem : MemLp P 2 uniformProdMeasure := memLp_sum_tensorLegPoly S d
  have hP2 : Integrable (fun x ↦ ‖P x‖ ^ 2) uniformProdMeasure := hP_mem.norm.integrable_sq
  have hcross : Integrable (fun x ↦ inner ℝ (f x) (P x)) uniformProdMeasure := by
    have hmul : (fun x ↦ inner ℝ (f x) (P x)) =
        fun x ↦ ∑ n ∈ S, tensorLegPoly n x * inner ℝ (f x) (d n) := by
      ext x
      simp only [P, inner_sum, real_inner_smul_right]
    rw [hmul]
    refine integrable_finsetSum S fun n _ ↦ ?_
    have hint := (innerSL ℝ (d n)).integrable_comp (integrable_tensorLegPoly_smul hf n)
    refine hint.congr (ae_of_all _ fun x ↦ ?_)
    change inner ℝ (d n) (tensorLegPoly n x • f x) = tensorLegPoly n x * inner ℝ (f x) (d n)
    rw [real_inner_smul_right, real_inner_comm]
  have hfun : (fun x ↦ ‖f x - P x‖ ^ 2) =
      fun x ↦ (‖f x‖ ^ 2 - 2 * inner ℝ (f x) (P x)) + ‖P x‖ ^ 2 := by
    ext x
    rw [norm_sub_sq_real]
  have hcross_val : ∫ x, inner ℝ (f x) (P x) ∂uniformProdMeasure =
      ∑ n ∈ S, inner ℝ (legCoeff f n) (d n) := by
    have hmul : (fun x ↦ inner ℝ (f x) (P x)) =
        fun x ↦ ∑ n ∈ S, (innerSL ℝ (d n)) (tensorLegPoly n x • f x) := by
      ext x
      simp only [P, inner_sum, real_inner_smul_right]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      change tensorLegPoly n x * inner ℝ (f x) (d n) = inner ℝ (d n) (tensorLegPoly n x • f x)
      rw [real_inner_smul_right, real_inner_comm]
    rw [hmul, integral_finsetSum S fun n _ ↦
      (innerSL ℝ (d n)).integrable_comp (integrable_tensorLegPoly_smul hf n)]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [(innerSL ℝ (d n)).integral_comp_comm (integrable_tensorLegPoly_smul hf n)]
    change inner ℝ (d n) (legCoeff f n) = inner ℝ (legCoeff f n) (d n)
    exact real_inner_comm _ _
  rw [hfun,
    integral_add (f := fun x ↦ ‖f x‖ ^ 2 - 2 * inner ℝ (f x) (P x)) (g := fun x ↦ ‖P x‖ ^ 2)
      (hf2.sub (hcross.const_mul 2)) hP2,
    integral_sub (f := fun x ↦ ‖f x‖ ^ 2) (g := fun x ↦ 2 * inner ℝ (f x) (P x))
      hf2 (hcross.const_mul 2),
    integral_const_mul, hcross_val, integral_norm_sq_sum_tensorLegPoly S d]

/-- **Finite-truncation Pythagorean identity** in `L²(uniformProdMeasure; Y)`. -/
theorem integral_norm_sq_sub_partialLegExpansion {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [CompleteSpace Y] {f : (ℕ → ℝ) → Y}
    (hf : MemLp f 2 uniformProdMeasure) (S : Finset (ℕ →₀ ℕ)) :
    ∫ x, ‖f x - partialLegExpansion f S x‖ ^ 2 ∂uniformProdMeasure =
      (∫ x, ‖f x‖ ^ 2 ∂uniformProdMeasure) - ∑ n ∈ S, ‖legCoeff f n‖ ^ 2 := by
  have h := integral_norm_sq_sub_sum_tensorLegPoly hf S (legCoeff f)
  change ∫ x, ‖f x - partialLegExpansion f S x‖ ^ 2 ∂uniformProdMeasure = _ at h
  simp_rw [real_inner_self_eq_norm_sq] at h
  linarith

/-- Finite-sum Bessel bound. -/
theorem sum_norm_sq_legCoeff_le {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] {f : (ℕ → ℝ) → Y} (hf : MemLp f 2 uniformProdMeasure)
    (S : Finset (ℕ →₀ ℕ)) :
    ∑ n ∈ S, ‖legCoeff f n‖ ^ 2 ≤ ∫ x, ‖f x‖ ^ 2 ∂uniformProdMeasure := by
  have hnn : 0 ≤ ∫ x, ‖f x - partialLegExpansion f S x‖ ^ 2 ∂uniformProdMeasure :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rw [integral_norm_sq_sub_partialLegExpansion hf S] at hnn
  linarith

/-- **Bessel's inequality** for `legCoeff f`. -/
theorem bessel_summable_legCoeff {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] {f : (ℕ → ℝ) → Y} (hf : MemLp f 2 uniformProdMeasure) :
    Summable (fun n : ℕ →₀ ℕ ↦ ‖legCoeff f n‖ ^ 2) :=
  summable_of_sum_le (fun _ ↦ sq_nonneg _) (sum_norm_sq_legCoeff_le hf)

theorem norm_legCoeff_le {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] {f : (ℕ → ℝ) → Y} (hf : MemLp f 2 uniformProdMeasure) (n : ℕ →₀ ℕ) :
    ‖legCoeff f n‖ ≤ Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂uniformProdMeasure) := by
  have h1 := sum_norm_sq_legCoeff_le hf {n}
  rw [Finset.sum_singleton] at h1
  exact Real.le_sqrt_of_sq_le h1

/-- Orthogonal-projection Pythagorean identity for arbitrary finite polynomial approximations. -/
theorem integral_norm_sq_sub_sum_eq_add {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [CompleteSpace Y] {f : (ℕ → ℝ) → Y}
    (hf : MemLp f 2 uniformProdMeasure) (S : Finset (ℕ →₀ ℕ)) (d : (ℕ →₀ ℕ) → Y) :
    ∫ x, ‖f x - ∑ n ∈ S, tensorLegPoly n x • d n‖ ^ 2 ∂uniformProdMeasure =
      (∫ x, ‖f x - partialLegExpansion f S x‖ ^ 2 ∂uniformProdMeasure) +
        ∑ n ∈ S, ‖legCoeff f n - d n‖ ^ 2 := by
  rw [integral_norm_sq_sub_sum_tensorLegPoly hf S d,
    integral_norm_sq_sub_partialLegExpansion hf S]
  have hsq : ∑ n ∈ S, ‖legCoeff f n - d n‖ ^ 2 =
      ∑ n ∈ S, (‖legCoeff f n‖ ^ 2 - 2 * inner ℝ (legCoeff f n) (d n) + ‖d n‖ ^ 2) :=
    Finset.sum_congr rfl fun n _ ↦ norm_sub_sq_real _ _
  rw [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

theorem bochnerNorm_two_eq_sqrt_integral {Y : Type*} [NormedAddCommGroup Y]
    {f : (ℕ → ℝ) → Y} (hf : MemLp f 2 uniformProdMeasure) :
    bochnerNorm uniformProdMeasure 2 f = Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂uniformProdMeasure) := by
  let fLp : Lp Y 2 uniformProdMeasure := hf.toLp f
  have hnorm : ‖fLp‖ = bochnerNorm uniformProdMeasure 2 f := by
    rw [bochnerNorm_def, Lp.norm_def, eLpNorm_congr_ae hf.coeFn_toLp]
  have hsq : ∫ x, ‖f x‖ ^ 2 ∂uniformProdMeasure = ‖fLp‖ ^ 2 := by
    have heq : ∫ x, ‖fLp x‖ ^ 2 ∂uniformProdMeasure = ∫ x, ‖f x‖ ^ 2 ∂uniformProdMeasure :=
      integral_congr_ae (hf.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [← heq]
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
    have h2r : (2 : ℝ) ≠ 0 := by norm_num
    have h2e : (2 : ℝ≥0∞) ≠ 0 := by simp
    have h2nat : ((2 : ℕ) : ℝ) = 2 := by norm_num
    have hsq_e : ‖fLp‖ ^ 2 =
        ENNReal.toReal (∫⁻ x, (‖fLp x‖₊ : ℝ≥0∞) ^ (2 : ℝ) ∂uniformProdMeasure) := by
      rw [Lp.norm_def, ← ENNReal.toReal_pow, ← ENNReal.rpow_natCast,
        eLpNorm_eq_eLpNorm' h2e ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable fLp),
        eLpNorm', ← ENNReal.rpow_mul, one_div, h2, h2nat, inv_mul_cancel₀ h2r, ENNReal.rpow_one]
      norm_cast
    rw [hsq_e, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
      ((Lp.aestronglyMeasurable fLp).norm.pow 2)]
    congr 1
    refine lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ← ENNReal.rpow_natCast]
    norm_cast
  rw [← hnorm, hsq, Real.sqrt_sq (norm_nonneg _)]

theorem bochnerNorm_two_sq_eq_integral {Y : Type*} [NormedAddCommGroup Y]
    {f : (ℕ → ℝ) → Y} (hf : MemLp f 2 uniformProdMeasure) :
    bochnerNorm uniformProdMeasure 2 f ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂uniformProdMeasure := by
  rw [bochnerNorm_two_eq_sqrt_integral hf, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]

theorem bochnerNorm_two_sum_tensorLegPoly {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] (S : Finset (ℕ →₀ ℕ)) (d : (ℕ →₀ ℕ) → Y) :
    bochnerNorm uniformProdMeasure 2 (fun x ↦ ∑ n ∈ S, tensorLegPoly n x • d n) =
      Real.sqrt (∑ n ∈ S, ‖d n‖ ^ 2) := by
  rw [bochnerNorm_two_eq_sqrt_integral (memLp_sum_tensorLegPoly S d),
    integral_norm_sq_sum_tensorLegPoly S d]

/-- **$L^2(\varrho; \mathcal{Y})$ expansion convergence** along finite index sets `S`. -/
theorem hasSum_partialLegExpansion_Lp {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] {f : (ℕ → ℝ) → Y} (hf : MemLp f 2 uniformProdMeasure) :
    HasSum (fun n : ℕ →₀ ℕ ↦ (memLp_partialLegTerm (legCoeff f n) n).toLp _)
      (hf.toLp f) := by
  let term : (ℕ →₀ ℕ) → Lp Y 2 uniformProdMeasure := fun n ↦
    (memLp_partialLegTerm (legCoeff f n) n).toLp _
  let F : Finset (ℕ →₀ ℕ) → Lp Y 2 uniformProdMeasure := fun S ↦ ∑ n ∈ S, term n
  have hF_ae : ∀ S : Finset (ℕ →₀ ℕ), ⇑(F S) =ᵐ[uniformProdMeasure] partialLegExpansion f S := by
    intro S
    induction S using Finset.induction with
    | empty =>
        filter_upwards [Lp.coeFn_zero Y 2 uniformProdMeasure] with x hx
        dsimp only [F]
        rw [partialLegExpansion_def, Finset.sum_empty, hx, Pi.zero_apply, Finset.sum_empty]
    | @insert a s ha ih =>
        have hsum : F (insert a s) = term a + F s := by
          simp [F, Finset.sum_insert ha]
        rw [hsum]
        filter_upwards [Lp.coeFn_add (term a) (F s),
          (memLp_partialLegTerm (legCoeff f a) a).coeFn_toLp, ih] with x hadd hta hfs
        rw [hadd, Pi.add_apply, hta, hfs]
        rw [partialLegExpansion_def, partialLegExpansion_def, Finset.sum_insert ha]
  have hF_norm_diff : ∀ {S₁ S₂ : Finset (ℕ →₀ ℕ)}, S₁ ⊆ S₂ →
      ‖F S₂ - F S₁‖ ^ 2 = ∑ n ∈ S₂ \ S₁, ‖legCoeff f n‖ ^ 2 := by
    intro S₁ S₂ hsub
    have hdiff_ae : ⇑(F S₂ - F S₁) =ᵐ[uniformProdMeasure]
        fun x ↦ ∑ n ∈ S₂ \ S₁, tensorLegPoly n x • legCoeff f n := by
      filter_upwards [Lp.coeFn_sub (F S₂) (F S₁), hF_ae S₂, hF_ae S₁] with x hsub_ae h2 h1
      rw [hsub_ae, Pi.sub_apply, h2, h1, partialLegExpansion_def, partialLegExpansion_def]
      rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
    have hmem : MemLp (fun x ↦ ∑ n ∈ S₂ \ S₁, tensorLegPoly n x • legCoeff f n) 2
        uniformProdMeasure := memLp_sum_tensorLegPoly (S₂ \ S₁) (legCoeff f)
    have hnorm : ‖F S₂ - F S₁‖ =
        bochnerNorm uniformProdMeasure 2
          (fun x ↦ ∑ n ∈ S₂ \ S₁, tensorLegPoly n x • legCoeff f n) := by
      rw [bochnerNorm_def, Lp.norm_def, eLpNorm_congr_ae hdiff_ae]
    rw [hnorm, bochnerNorm_two_sq_eq_integral hmem, integral_norm_sq_sum_tensorLegPoly]
  have hsum_sq : Summable (fun n ↦ ‖legCoeff f n‖ ^ 2) := bessel_summable_legCoeff hf
  have hF_cauchy : Cauchy (Filter.map F Filter.atTop) := by
    rw [Metric.cauchy_iff]
    refine ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
    set L : ℝ := ∑' n : ℕ →₀ ℕ, ‖legCoeff f n‖ ^ 2
    have hδ : 0 < (ε / 2) ^ 2 := by positivity
    have hev : ∀ᶠ S in Filter.atTop, L - (ε / 2) ^ 2 < ∑ n ∈ S, ‖legCoeff f n‖ ^ 2 :=
      hsum_sq.hasSum (Ioi_mem_nhds (sub_lt_self L hδ))
    obtain ⟨S₀, hS₀⟩ := Filter.eventually_atTop.mp hev
    refine ⟨F '' Set.Ici S₀, Filter.image_mem_map (Filter.mem_atTop S₀), ?_⟩
    rintro x ⟨S₁, hS₁, rfl⟩ y ⟨S₂, hS₂, rfl⟩
    have hbound : ∀ S, S₀ ⊆ S → dist (F S) (F S₀) < ε / 2 := fun S hS ↦ by
      have hsub_le : ∑ n ∈ S, ‖legCoeff f n‖ ^ 2 ≤ L :=
        hsum_sq.sum_le_tsum S fun _ _ ↦ sq_nonneg _
      have hsplit : (∑ n ∈ S \ S₀, ‖legCoeff f n‖ ^ 2) + ∑ n ∈ S₀, ‖legCoeff f n‖ ^ 2 =
          ∑ n ∈ S, ‖legCoeff f n‖ ^ 2 := Finset.sum_sdiff hS
      have htail_lt : ∑ n ∈ S \ S₀, ‖legCoeff f n‖ ^ 2 < (ε / 2) ^ 2 := by
        have := hS₀ S₀ le_rfl
        linarith
      rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (F S - F S₀)), hF_norm_diff hS,
        ← Real.sqrt_sq (by positivity : 0 ≤ ε / 2)]
      exact Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) htail_lt
    calc dist (F S₁) (F S₂)
      _ ≤ dist (F S₁) (F S₀) + dist (F S₀) (F S₂) := dist_triangle _ _ _
      _ = dist (F S₁) (F S₀) + dist (F S₂) (F S₀) := by rw [dist_comm (F S₀)]
      _ < ε / 2 + ε / 2 := add_lt_add (hbound S₁ hS₁) (hbound S₂ hS₂)
      _ = ε := add_halves ε
  obtain ⟨G, hG_lim⟩ := CompleteSpace.complete hF_cauchy
  have hG_tend : Filter.Tendsto F Filter.atTop (𝓝 G) := hG_lim
  have hcoeff_cont : ∀ m : ℕ →₀ ℕ,
      Continuous fun h : Lp Y 2 uniformProdMeasure ↦ legCoeff (fun x ↦ h x) m := by
    intro m
    refine Metric.continuous_iff.mpr fun h ε hε ↦ ?_
    have hm_pos : 0 < idWeight m + 1 := by linarith [one_le_idWeight m]
    refine ⟨ε / (idWeight m + 1), div_pos hε hm_pos, fun h' hh' ↦ ?_⟩
    have hint1 : Integrable (fun x ↦ tensorLegPoly m x • h' x) uniformProdMeasure :=
      integrable_tensorLegPoly_smul (Lp.memLp h') m
    have hint2 : Integrable (fun x ↦ tensorLegPoly m x • h x) uniformProdMeasure :=
      integrable_tensorLegPoly_smul (Lp.memLp h) m
    have hint_diff : Integrable (fun x ↦ tensorLegPoly m x • (h' x - h x)) uniformProdMeasure :=
      (hint1.sub hint2).congr (ae_of_all _ fun x ↦ by dsimp only; rw [Pi.sub_apply, ← smul_sub])
    have hnorm_diff_int :
        ‖legCoeff (fun x ↦ h' x) m - legCoeff (fun x ↦ h x) m‖ ≤
          idWeight m * ∫ x, ‖(h' - h) x‖ ∂uniformProdMeasure := by
      rw [legCoeff_def, legCoeff_def, ← integral_sub hint1 hint2]
      have hsub_eq : (fun x ↦ tensorLegPoly m x • h' x - tensorLegPoly m x • h x) =
          fun x ↦ tensorLegPoly m x • (h' x - h x) := by
        ext x; rw [smul_sub]
      rw [hsub_eq]
      calc ‖∫ x, tensorLegPoly m x • (h' x - h x) ∂uniformProdMeasure‖
        _ ≤ ∫ x, ‖tensorLegPoly m x • (h' x - h x)‖ ∂uniformProdMeasure :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ x, idWeight m * ‖(h' - h) x‖ ∂uniformProdMeasure := by
            refine integral_mono_ae ?_ ?_ ?_
            · exact hint_diff.norm
            · exact ((Lp.memLp (h' - h)).integrable one_le_two).norm.const_mul (idWeight m)
            · filter_upwards [ae_mem_unitCube_uniformProdMeasure, Lp.coeFn_sub h' h] with x hx hs
              rw [norm_smul, Real.norm_eq_abs, hs, Pi.sub_apply]
              exact mul_le_mul_of_nonneg_right (abs_tensorLegPoly_le_idWeight hx) (norm_nonneg _)
        _ = idWeight m * ∫ x, ‖(h' - h) x‖ ∂uniformProdMeasure := integral_const_mul _ _
    have hcs : ∫ x, ‖(h' - h) x‖ ∂uniformProdMeasure ≤ ‖h' - h‖ := by
      have hm1 : Integrable (fun x ↦ ‖(h' - h) x‖) uniformProdMeasure :=
        ((Lp.memLp (h' - h)).integrable one_le_two).norm
      have hm2 : Integrable (fun x ↦ (‖(h' - h) x‖) ^ 2) uniformProdMeasure :=
        (Lp.memLp (h' - h)).norm.integrable_sq
      have hsq := integral_sq_prob_ge_sq_integral hm2 hm1
      have hnorm_sq : ∫ x, (‖(h' - h) x‖) ^ 2 ∂uniformProdMeasure = ‖h' - h‖ ^ 2 := by
        rw [← bochnerNorm_two_sq_eq_integral (Lp.memLp (h' - h)), bochnerNorm_def, Lp.norm_def]
      rw [hnorm_sq] at hsq
      have hnn1 : 0 ≤ ∫ x, ‖(h' - h) x‖ ∂uniformProdMeasure := integral_nonneg fun _ ↦ norm_nonneg _
      nlinarith [norm_nonneg (h' - h)]
    have hw_pos : 0 < idWeight m := zero_lt_one.trans_le (one_le_idWeight m)
    rw [dist_eq_norm]
    calc ‖legCoeff (fun x ↦ h' x) m - legCoeff (fun x ↦ h x) m‖
      _ ≤ idWeight m * ∫ x, ‖(h' - h) x‖ ∂uniformProdMeasure := hnorm_diff_int
      _ ≤ idWeight m * ‖h' - h‖ := mul_le_mul_of_nonneg_left hcs hw_pos.le
      _ < idWeight m * (ε / (idWeight m + 1)) := by
          gcongr; rwa [← dist_eq_norm]
      _ < ε := by
          rw [mul_div_assoc']
          exact (div_lt_iff₀ hm_pos).mpr (by nlinarith)
  have hG_eq : G = hf.toLp f := by
    have hdiff_zero : ∀ m : ℕ →₀ ℕ, legCoeff (fun x ↦ (G - hf.toLp f) x) m = 0 := by
      intro m
      have hlim_m : Filter.Tendsto (fun S ↦ legCoeff (fun x ↦ F S x) m)
          Filter.atTop (𝓝 (legCoeff (fun x ↦ G x) m)) :=
        (hcoeff_cont m).continuousAt.tendsto.comp hG_tend
      have hev_eq : ∀ᶠ S in Filter.atTop, legCoeff (fun x ↦ F S x) m = legCoeff f m := by
        refine Filter.eventually_atTop.mpr ⟨{m}, fun S hS ↦ ?_⟩
        have hcon : legCoeff (fun x ↦ F S x) m = legCoeff (partialLegExpansion f S) m := by
          rw [legCoeff_def, legCoeff_def]
          exact integral_congr_ae ((hF_ae S).mono fun x hx ↦ by dsimp only; rw [hx])
        rw [hcon, show partialLegExpansion f S = fun x ↦ ∑ n ∈ S, tensorLegPoly n x • legCoeff f n
            from rfl, legCoeff_sum_tensorLegPoly S (legCoeff f) m]
        simp [hS (Finset.mem_singleton_self m)]
      have hGm : legCoeff (fun x ↦ G x) m = legCoeff f m :=
        tendsto_nhds_unique hlim_m (tendsto_const_nhds.congr' (hev_eq.mono fun _ hx ↦ hx.symm))
      have hf_m : legCoeff (fun x ↦ hf.toLp f x) m = legCoeff f m := by
        rw [legCoeff_def, legCoeff_def]
        exact integral_congr_ae (hf.coeFn_toLp.mono fun x hx ↦ by dsimp only; rw [hx])
      have hsub : legCoeff (fun x ↦ (G - hf.toLp f) x) m =
          legCoeff (fun x ↦ G x) m - legCoeff (fun x ↦ hf.toLp f x) m := by
        have h1 := integrable_tensorLegPoly_smul (Lp.memLp G) m
        have h2 := integrable_tensorLegPoly_smul (Lp.memLp (hf.toLp f)) m
        rw [legCoeff_def, legCoeff_def, legCoeff_def, ← integral_sub h1 h2]
        refine integral_congr_ae ((Lp.coeFn_sub G (hf.toLp f)).mono fun x hx ↦ ?_)
        dsimp only; rw [hx, Pi.sub_apply, smul_sub]
      rw [hsub, hGm, hf_m, sub_self]
    have hae := ae_eq_zero_of_forall_legCoeff_eq_zero (Lp.memLp (G - hf.toLp f)) hdiff_zero
    have heq_sub : G - hf.toLp f = 0 :=
      Lp.ext (hae.trans (Lp.coeFn_zero Y 2 uniformProdMeasure).symm)
    exact sub_eq_zero.mp heq_sub
  rw [HasSum, ← hG_eq]
  exact hG_tend

/-- **Parseval's identity**: $\sum_{\bm{n}} \|c_{\bm{n}}(f)\|^2 = \int \|f\|^2\, d\varrho$. -/
theorem hasSum_norm_sq_legCoeff {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] {f : (ℕ → ℝ) → Y} (hf : MemLp f 2 uniformProdMeasure) :
    HasSum (fun n : ℕ →₀ ℕ ↦ ‖legCoeff f n‖ ^ 2) (∫ x, ‖f x‖ ^ 2 ∂uniformProdMeasure) := by
  let term : (ℕ →₀ ℕ) → Lp Y 2 uniformProdMeasure := fun n ↦
    (memLp_partialLegTerm (legCoeff f n) n).toLp _
  have hL : Filter.Tendsto
      (fun S : Finset (ℕ →₀ ℕ) ↦ ∑ n ∈ S, term n)
      Filter.atTop (𝓝 (hf.toLp f)) := hasSum_partialLegExpansion_Lp hf
  have hnorm_lim : Filter.Tendsto
      (fun S : Finset (ℕ →₀ ℕ) ↦ ‖hf.toLp f - ∑ n ∈ S, term n‖ ^ 2)
      Filter.atTop (𝓝 0) := by
    have hcont : Continuous fun u : Lp Y 2 uniformProdMeasure ↦ ‖hf.toLp f - u‖ ^ 2 := by
      fun_prop
    simpa [Function.comp_def, sub_self] using hcont.continuousAt.tendsto.comp hL
  have hnorm_eq : ∀ S : Finset (ℕ →₀ ℕ),
      ‖hf.toLp f - ∑ n ∈ S, term n‖ ^ 2 =
        (∫ x, ‖f x‖ ^ 2 ∂uniformProdMeasure) - ∑ n ∈ S, ‖legCoeff f n‖ ^ 2 := by
    intro S
    have hsum_ae : ⇑(∑ n ∈ S, term n) =ᵐ[uniformProdMeasure] partialLegExpansion f S := by
      induction S using Finset.induction with
      | empty =>
          filter_upwards [Lp.coeFn_zero Y 2 uniformProdMeasure] with x hx
          rw [Finset.sum_empty, hx, Pi.zero_apply, partialLegExpansion_def, Finset.sum_empty]
      | @insert a s ha ih =>
          rw [Finset.sum_insert ha]
          filter_upwards [Lp.coeFn_add (term a) (∑ n ∈ s, term n),
            (memLp_partialLegTerm (legCoeff f a) a).coeFn_toLp, ih] with x hadd hta hfs
          rw [hadd, Pi.add_apply, hta, hfs, partialLegExpansion_def, partialLegExpansion_def,
            Finset.sum_insert ha]
    have hdiff_ae : ⇑(hf.toLp f - ∑ n ∈ S, term n) =ᵐ[uniformProdMeasure]
        fun x ↦ f x - partialLegExpansion f S x := by
      filter_upwards [Lp.coeFn_sub (hf.toLp f) (∑ n ∈ S, term n),
        hf.coeFn_toLp, hsum_ae] with x hs h1 h2
      rw [hs, Pi.sub_apply, h1, h2]
    have hmem : MemLp (fun x ↦ f x - partialLegExpansion f S x) 2 uniformProdMeasure :=
      hf.sub (memLp_partialLegExpansion f S)
    have hnorm : ‖hf.toLp f - ∑ n ∈ S, term n‖ =
        bochnerNorm uniformProdMeasure 2 (fun x ↦ f x - partialLegExpansion f S x) := by
      rw [bochnerNorm_def, Lp.norm_def, eLpNorm_congr_ae hdiff_ae]
    rw [hnorm, bochnerNorm_two_sq_eq_integral hmem, integral_norm_sq_sub_partialLegExpansion hf S]
  simp_rw [hnorm_eq] at hnorm_lim
  have heq : (fun S : Finset (ℕ →₀ ℕ) ↦ ∑ n ∈ S, ‖legCoeff f n‖ ^ 2) =
      fun S ↦ (∫ x, ‖f x‖ ^ 2 ∂uniformProdMeasure) -
        ((∫ x, ‖f x‖ ^ 2 ∂uniformProdMeasure) - ∑ n ∈ S, ‖legCoeff f n‖ ^ 2) := by
    ext S; ring
  have hlim : Filter.Tendsto (fun S : Finset (ℕ →₀ ℕ) ↦ ∑ n ∈ S, ‖legCoeff f n‖ ^ 2)
      Filter.atTop (𝓝 (∫ x, ‖f x‖ ^ 2 ∂uniformProdMeasure)) := by
    rw [heq]
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := ∫ x, ‖f x‖ ^ 2 ∂uniformProdMeasure)).sub hnorm_lim
  exact hlim

theorem tsum_norm_sq_legCoeff_eq_integral {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [CompleteSpace Y] {f : (ℕ → ℝ) → Y}
    (hf : MemLp f 2 uniformProdMeasure) :
    (∑' n : ℕ →₀ ℕ, ‖legCoeff f n‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 ∂uniformProdMeasure :=
  (hasSum_norm_sq_legCoeff hf).tsum_eq

theorem bochnerNorm_two_sq_eq_tsum_legCoeff {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [CompleteSpace Y] {f : (ℕ → ℝ) → Y}
    (hf : MemLp f 2 uniformProdMeasure) :
    bochnerNorm uniformProdMeasure 2 f ^ 2 = ∑' n : ℕ →₀ ℕ, ‖legCoeff f n‖ ^ 2 := by
  rw [bochnerNorm_two_sq_eq_integral hf, tsum_norm_sq_legCoeff_eq_integral hf]

theorem bochnerNorm_two_sq_sub_partialLegExpansion {Y : Type*} [NormedAddCommGroup Y]
    [InnerProductSpace ℝ Y] [CompleteSpace Y] {f : (ℕ → ℝ) → Y}
    (hf : MemLp f 2 uniformProdMeasure) (S : Finset (ℕ →₀ ℕ)) :
    bochnerNorm uniformProdMeasure 2 (f - partialLegExpansion f S) ^ 2 =
      ∑' n : ℕ →₀ ℕ, if n ∈ S then 0 else ‖legCoeff f n‖ ^ 2 := by
  have hmem : MemLp (f - partialLegExpansion f S) 2 uniformProdMeasure :=
    hf.sub (memLp_partialLegExpansion f S)
  rw [bochnerNorm_two_sq_eq_integral hmem]
  change ∫ x, ‖f x - partialLegExpansion f S x‖ ^ 2 ∂uniformProdMeasure = _
  rw [integral_norm_sq_sub_partialLegExpansion hf S, ← tsum_norm_sq_legCoeff_eq_integral hf]
  have hsum : Summable (fun n : ℕ →₀ ℕ ↦ ‖legCoeff f n‖ ^ 2) := bessel_summable_legCoeff hf
  have hsub : Summable (fun n : ℕ →₀ ℕ ↦ if n ∈ S then ‖legCoeff f n‖ ^ 2 else 0) :=
    hsum.of_nonneg_of_le (fun n ↦ by split_ifs <;> simp) fun n ↦ by split_ifs <;> simp
  have htail : Summable (fun n : ℕ →₀ ℕ ↦ if n ∈ S then 0 else ‖legCoeff f n‖ ^ 2) :=
    hsum.of_nonneg_of_le (fun n ↦ by split_ifs <;> simp) fun n ↦ by split_ifs <;> simp
  have hsplit := hsub.tsum_add htail
  have hfun : (fun n : ℕ →₀ ℕ ↦
      (if n ∈ S then ‖legCoeff f n‖ ^ 2 else 0) + (if n ∈ S then 0 else ‖legCoeff f n‖ ^ 2)) =
      fun n ↦ ‖legCoeff f n‖ ^ 2 := by
    ext n; split_ifs <;> ring
  rw [hfun] at hsplit
  have hfin : (∑' n : ℕ →₀ ℕ, if n ∈ S then ‖legCoeff f n‖ ^ 2 else 0) =
      ∑ n ∈ S, ‖legCoeff f n‖ ^ 2 := by
    rw [tsum_eq_sum (s := S)]
    · exact Finset.sum_congr rfl fun n hn ↦ by simp [hn]
    · intro n hn; simp [hn]
  linarith

end ParsevalAndConvergence

/-! ### 3. Sequence Truncations and Best-Term Errors -/

section BestTermErrors

/-- Sequence truncation $c_S$: keeps $c_{\bm{n}}$ for $\bm{n} \in S$ and sets $0$ outside $S$. -/
def truncSeq {Y : Type*} [Zero Y] (S : Finset (ℕ →₀ ℕ)) (c : (ℕ →₀ ℕ) → Y)
    (n : ℕ →₀ ℕ) : Y :=
  if n ∈ S then c n else 0

theorem truncSeq_def {Y : Type*} [Zero Y] (S : Finset (ℕ →₀ ℕ)) (c : (ℕ →₀ ℕ) → Y)
    (n : ℕ →₀ ℕ) :
    truncSeq S c n = if n ∈ S then c n else 0 := rfl

theorem sub_truncSeq_apply {Y : Type*} [AddGroup Y] (S : Finset (ℕ →₀ ℕ))
    (c : (ℕ →₀ ℕ) → Y) (n : ℕ →₀ ℕ) :
    (c - truncSeq S c) n = if n ∈ S then 0 else c n := by
  simp only [Pi.sub_apply, truncSeq_def]
  split_ifs <;> simp

/-- Standard best $s$-term error $\sigma_s(\bm{c})_{\ell^q_{\bm{w}}}$ (`eq:sigma-s-def`). -/
noncomputable def sigmaS {Y : Type*} [NormedAddCommGroup Y] (q : ℝ) (w : (ℕ →₀ ℕ) → ℝ)
    (c : (ℕ →₀ ℕ) → Y) (s : ℕ) : ℝ :=
  ⨅ S : {S : Finset (ℕ →₀ ℕ) // S.card ≤ s}, weightedLpwNorm q w (c - truncSeq S.1 c)

/-- Weighted best $(k, \bm{w})$-term error $\sigma_{k, \bm{w}}(\bm{c})_{\ell^q_{\bm{w}}}$
(`eq:weighted-k-w-term`). -/
noncomputable def weightedBestError {Y : Type*} [NormedAddCommGroup Y] (q : ℝ)
    (w : (ℕ →₀ ℕ) → ℝ) (c : (ℕ →₀ ℕ) → Y) (k : ℝ) : ℝ :=
  ⨅ S : {S : Finset (ℕ →₀ ℕ) // weightedCard w S ≤ k},
    weightedLpwNorm q w (c - truncSeq S.1 c)

/-- Anchored best $s$-term error $\sigma_{s, \mathsf{A}}(\bm{c})_{\ell^q_{\bm{w}}}$. -/
noncomputable def anchoredBestError {Y : Type*} [NormedAddCommGroup Y] (q : ℝ)
    (w : (ℕ →₀ ℕ) → ℝ) (c : (ℕ →₀ ℕ) → Y) (s : ℕ) : ℝ :=
  ⨅ S : {S : Finset (ℕ →₀ ℕ) // IsAnchoredIndexSet (S : Set (ℕ →₀ ℕ)) ∧ S.card ≤ s},
    weightedLpwNorm q w (c - truncSeq S.1 c)

theorem isAnchoredIndexSet_empty : IsAnchoredIndexSet (∅ : Set (ℕ →₀ ℕ)) :=
  ⟨fun _ hn ↦ False.elim hn, fun _ h _ _ ↦ False.elim h⟩

theorem weightedLpwNorm_nonneg {Y : Type*} [NormedAddCommGroup Y] (q : ℝ)
    (w : (ℕ →₀ ℕ) → ℝ) (c : (ℕ →₀ ℕ) → Y) (hw : ∀ n, 0 ≤ w n) :
    0 ≤ weightedLpwNorm q w c := by
  rw [weightedLpwNorm_def]
  exact Real.rpow_nonneg (tsum_nonneg fun n ↦
    mul_nonneg (Real.rpow_nonneg (hw n) _) (Real.rpow_nonneg (norm_nonneg _) _)) _

theorem sigmaS_nonneg {Y : Type*} [NormedAddCommGroup Y] (q : ℝ) (w : (ℕ →₀ ℕ) → ℝ)
    (c : (ℕ →₀ ℕ) → Y) (s : ℕ) (hw : ∀ n, 0 ≤ w n) :
    0 ≤ sigmaS q w c s :=
  Real.iInf_nonneg fun _ ↦ weightedLpwNorm_nonneg q w _ hw

theorem weightedBestError_nonneg {Y : Type*} [NormedAddCommGroup Y] (q : ℝ) (w : (ℕ →₀ ℕ) → ℝ)
    (c : (ℕ →₀ ℕ) → Y) (k : ℝ) (hw : ∀ n, 0 ≤ w n) :
    0 ≤ weightedBestError q w c k :=
  Real.iInf_nonneg fun _ ↦ weightedLpwNorm_nonneg q w _ hw

theorem anchoredBestError_nonneg {Y : Type*} [NormedAddCommGroup Y] (q : ℝ) (w : (ℕ →₀ ℕ) → ℝ)
    (c : (ℕ →₀ ℕ) → Y) (s : ℕ) (hw : ∀ n, 0 ≤ w n) :
    0 ≤ anchoredBestError q w c s :=
  Real.iInf_nonneg fun _ ↦ weightedLpwNorm_nonneg q w _ hw

private lemma ciInf_subtype_le {α : Type*} (f : α → ℝ) (P : α → Prop)
    (hf : ∀ a, 0 ≤ f a) {a : α} (ha : P a) :
    (⨅ x : {x : α // P x}, f x.1) ≤ f a :=
  ciInf_le ⟨0, Set.forall_mem_range.mpr fun (x : {x : α // P x}) ↦ hf x.1⟩ ⟨a, ha⟩

theorem sigmaS_le_of_mem {Y : Type*} [NormedAddCommGroup Y] (q : ℝ) (w : (ℕ →₀ ℕ) → ℝ)
    (c : (ℕ →₀ ℕ) → Y) {s : ℕ} (hw : ∀ n, 0 ≤ w n) {S : Finset (ℕ →₀ ℕ)} (hS : S.card ≤ s) :
    sigmaS q w c s ≤ weightedLpwNorm q w (c - truncSeq S c) := by
  dsimp only [sigmaS]
  exact ciInf_subtype_le (fun S' ↦ weightedLpwNorm q w (c - truncSeq S' c))
    (fun S' ↦ S'.card ≤ s) (fun _ ↦ weightedLpwNorm_nonneg q w _ hw) hS

theorem weightedBestError_le_of_mem {Y : Type*} [NormedAddCommGroup Y] (q : ℝ) (w : (ℕ →₀ ℕ) → ℝ)
    (c : (ℕ →₀ ℕ) → Y) {k : ℝ} (hw : ∀ n, 0 ≤ w n) {S : Finset (ℕ →₀ ℕ)}
    (hS : weightedCard w S ≤ k) :
    weightedBestError q w c k ≤ weightedLpwNorm q w (c - truncSeq S c) := by
  dsimp only [weightedBestError]
  exact ciInf_subtype_le (fun S' ↦ weightedLpwNorm q w (c - truncSeq S' c))
    (fun S' ↦ weightedCard w S' ≤ k) (fun _ ↦ weightedLpwNorm_nonneg q w _ hw) hS

theorem anchoredBestError_le_of_mem {Y : Type*} [NormedAddCommGroup Y] (q : ℝ) (w : (ℕ →₀ ℕ) → ℝ)
    (c : (ℕ →₀ ℕ) → Y) {s : ℕ} (hw : ∀ n, 0 ≤ w n) {S : Finset (ℕ →₀ ℕ)}
    (hS : IsAnchoredIndexSet (S : Set (ℕ →₀ ℕ))) (hcard : S.card ≤ s) :
    anchoredBestError q w c s ≤ weightedLpwNorm q w (c - truncSeq S c) := by
  dsimp only [anchoredBestError]
  exact ciInf_subtype_le (fun S' ↦ weightedLpwNorm q w (c - truncSeq S' c))
    (fun S' ↦ IsAnchoredIndexSet (S' : Set (ℕ →₀ ℕ)) ∧ S'.card ≤ s)
    (fun _ ↦ weightedLpwNorm_nonneg q w _ hw) ⟨hS, hcard⟩

theorem sigmaS_le_weightedBestError {Y : Type*} [NormedAddCommGroup Y] (q : ℝ)
    (w : (ℕ →₀ ℕ) → ℝ) (c : (ℕ →₀ ℕ) → Y) {s : ℕ} {k : ℝ} (hw : ∀ n, 1 ≤ w n)
    (hsk : k ≤ (s : ℝ)) (hk : 0 ≤ k) :
    sigmaS q w c s ≤ weightedBestError q w c k := by
  have _ : Nonempty {S : Finset (ℕ →₀ ℕ) // weightedCard w S ≤ k} :=
    ⟨⟨∅, by simp [hk]⟩⟩
  refine le_ciInf fun S ↦ ?_
  have hcard : S.1.card ≤ s := by
    have h1 := (card_le_weightedCard hw S.1).trans (S.2.trans hsk)
    exact_mod_cast h1
  exact sigmaS_le_of_mem q w c (fun n ↦ zero_le_one.trans (hw n)) hcard

theorem sigmaS_le_anchoredBestError {Y : Type*} [NormedAddCommGroup Y] (q : ℝ)
    (w : (ℕ →₀ ℕ) → ℝ) (c : (ℕ →₀ ℕ) → Y) (s : ℕ) (hw : ∀ n, 0 ≤ w n) :
    sigmaS q w c s ≤ anchoredBestError q w c s := by
  have _ :
      Nonempty {S : Finset (ℕ →₀ ℕ) // IsAnchoredIndexSet (S : Set (ℕ →₀ ℕ)) ∧ S.card ≤ s} :=
    ⟨⟨∅, by simpa using isAnchoredIndexSet_empty, Nat.zero_le s⟩⟩
  exact le_ciInf fun S ↦ sigmaS_le_of_mem q w c hw S.2.2

/-- Equality between the $L^2(\varrho; \mathcal{Y})$ truncation error and weighted $\ell^2_{\bm{w}}$
truncation norm (for every weight $\bm{w}$). -/
theorem bochnerNorm_two_sub_partialLegExpansion_eq_weightedLpwNorm {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] {f : (ℕ → ℝ) → Y}
    (hf : MemLp f 2 uniformProdMeasure) (w : (ℕ →₀ ℕ) → ℝ) (S : Finset (ℕ →₀ ℕ)) :
    bochnerNorm uniformProdMeasure 2 (f - partialLegExpansion f S) =
      weightedLpwNorm 2 w (legCoeff f - truncSeq S (legCoeff f)) := by
  rw [weightedLpwNorm_def]
  have hpow : ∀ n : ℕ →₀ ℕ,
      w n ^ (2 - (2 : ℝ)) * ‖(legCoeff f - truncSeq S (legCoeff f)) n‖ ^ (2 : ℝ) =
        if n ∈ S then 0 else ‖legCoeff f n‖ ^ 2 := fun n ↦ by
    rw [sub_self, Real.rpow_zero, one_mul, sub_truncSeq_apply]
    split_ifs <;> norm_num
  simp_rw [hpow]
  rw [← bochnerNorm_two_sq_sub_partialLegExpansion hf S, ← Real.sqrt_eq_rpow,
    Real.sqrt_sq (bochnerNorm_nonneg _ _ _)]

end BestTermErrors

end

end Papers.arxiv_2609_36709
