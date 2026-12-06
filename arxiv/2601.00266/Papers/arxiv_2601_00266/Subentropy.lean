module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wai-Keong Mok, Tobias Haug, Wen Wei Ho,
   John Preskill, "Nature is stingy: Universality of Scrooge ensembles in quantum many-body
   systems", arXiv:2601.00266 (v3), https://arxiv.org/abs/2601.00266, DOI:
   https://doi.org/10.1103/tb52-jxmx. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import TauCeti.Probability.Distributions.Dirichlet.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Dirichlet.Aggregation
import TauCeti.Probability.Distributions.Dirichlet.Factorization
import TauCeti.Probability.Distributions.Dirichlet.Moments
import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet

/-!
# Jozsa–Robb–Wootters Subentropy Eigenvalue Formula

Analytic proof that the Haar-sphere integral formula for Jozsa–Robb–Wootters subentropy agrees
with the explicit eigenvalue formula
`-\sum_j \lambda_j \ln \lambda_j \prod_{k \neq j} \lambda_j / (\lambda_j - \lambda_k)`
whenever the density matrix has distinct eigenvalues.
-/

public section
noncomputable section

open MeasureTheory Metric ProbabilityTheory TauCeti.Probability
open scoped Topology

namespace Papers.arxiv_2601_00266

section SphereToDirichlet

private def complexToRealProdEquiv {d : Type*} [Fintype d] :
    EuclideanSpace ℂ d ≃ₗᵢ[ℝ] EuclideanSpace ℝ (d × Bool) where
  toFun x := WithLp.toLp 2 fun p : d × Bool ↦ if p.2 then (x p.1).im else (x p.1).re
  invFun y := WithLp.toLp 2 fun i : d ↦ ⟨y (i, false), y (i, true)⟩
  map_add' x y := by ext ⟨i, b⟩; cases b <;> simp
  map_smul' r x := by ext ⟨i, b⟩; cases b <;> simp
  left_inv x := by ext i; apply Complex.ext <;> simp
  right_inv y := by ext ⟨i, b⟩; cases b <;> simp
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_bool]
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, ↓reduceIte,
      Bool.false_eq_true, Real.norm_eq_abs, sq_abs, Complex.sq_norm, Complex.normSq_apply]; ring

/-- The coordinatewise squared moduli of a uniform complex unit sphere vector follow the uniform
Dirichlet law `Dirichlet(1, ..., 1)`. -/
theorem map_norm_sq_uniformSphereMeasure {d : Type*} [Fintype d] :
    (uniformSphereMeasure (EuclideanSpace ℂ d)).map
        (fun φ : sphere (0 : EuclideanSpace ℂ d) 1 ↦
          WithLp.toLp 2 (fun i : d ↦ ‖φ.val i‖ ^ 2)) =
      dirichletMeasure (fun _ : d ↦ (1 : ℝ)) := by
  classical
  let e : EuclideanSpace ℂ d ≃ₗᵢ[ℝ] EuclideanSpace ℝ (d × Bool) := complexToRealProdEquiv
  have hsq := TauCeti.Probability.map_sq_uniformSphereMeasure (ι := d × Bool)
  have hagg := TauCeti.Probability.map_euclideanFiberSum_dirichletMeasure
    (f := (Prod.fst : d × Bool → d)) Prod.fst_surjective
    (a := fun _ : d × Bool ↦ (1 / 2 : ℝ)) (fun _ ↦ by norm_num)
  have hsum : (fun j : d ↦ ∑ p : d × Bool with p.1 = j, (1 / 2 : ℝ)) = fun _ ↦ 1 := by
    funext j
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool, Finset.sum_add_distrib]
    simp; norm_num
  rw [hsum] at hagg
  have hmap_e : (uniformSphereMeasure (EuclideanSpace ℂ d)).map
      (Subtype.map e fun x hx ↦ by
        rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]
        exact mem_sphere_zero_iff_norm.mp hx) =
      uniformSphereMeasure (EuclideanSpace ℝ (d × Bool)) := e.map_uniformSphereMeasure
  rw [← hagg, ← hsq, ← hmap_e,
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (e.continuous.measurable.subtype_map _)]
  congr 1; funext φ; ext i
  simp only [Function.comp_apply, TauCeti.euclideanFiberSum_apply, Finset.sum_filter,
    Fintype.sum_prod_type, Subtype.map_coe]
  simp_rw [Fintype.sum_bool, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, Bool.false_eq_true, ↓reduceIte, e, complexToRealProdEquiv,
    LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    WithLp.ofLp_toLp, Complex.sq_norm, Complex.normSq_apply]
  ring

end SphereToDirichlet

section SubentropyDirichlet

private lemma hasDerivAt_finset_prod_one_add {d : Type*} {s : Finset d} {a : d → ℝ} :
    HasDerivAt (fun t : ℝ ↦ ∏ k ∈ s, (1 + t * a k)) (∑ k ∈ s, a k) 0 := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hasDerivAt_const (0 : ℝ) (1 : ℝ)
  | insert k s hks ih =>
    simp only [Finset.prod_insert hks, Finset.sum_insert hks]
    have hk : HasDerivAt (fun t : ℝ ↦ 1 + t * a k) (a k) 0 := by
      have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add
        ((hasDerivAt_id (0 : ℝ)).mul_const (a k))
      simpa using h
    have h := hk.fun_mul ih
    simpa [Finset.prod_eq_one] using h

variable {d : Type*} [Fintype d] [DecidableEq d]

private lemma partial_fractions_poly [Nonempty d] {a : d → ℝ}
    (hinj : Function.Injective a) (t : ℝ) :
    ∑ j : d, (∏ k ∈ Finset.univ.erase j, (a j / (a j - a k))) *
        ∏ k ∈ Finset.univ.erase j, (1 + t * a k) = 1 := by
  have hne : ∀ {u : ℝ}, u ≠ 0 →
      ∑ j : d, (∏ k ∈ Finset.univ.erase j, (a j / (a j - a k))) *
          ∏ k ∈ Finset.univ.erase j, (1 + u * a k) = 1 := by
    intro u hu
    let D := Fintype.card d
    have hD : 0 < D := Fintype.card_pos
    have hdeg : (Polynomial.X ^ (D - 1) : Polynomial ℝ).degree <
        (Finset.univ : Finset d).card := by
      rw [Finset.card_univ]
      exact (Polynomial.degree_X_pow_le (D - 1)).trans_lt
        (Nat.cast_lt.mpr (Nat.sub_lt hD Nat.one_pos))
    have hint := Lagrange.eq_interpolate (s := Finset.univ) (v := a) hinj.injOn hdeg
    have heval := congrArg (Polynomial.eval (-u⁻¹)) hint
    simp only [Polynomial.eval_pow, Polynomial.eval_X, Lagrange.interpolate_apply,
      ← Polynomial.coe_evalRingHom, map_sum, map_mul, map_prod,
      Lagrange.basis, Lagrange.basisDivisor] at heval
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C] at heval
    have hmul := congrArg ((-u) ^ (D - 1) * ·) heval
    rw [← mul_pow, neg_mul_neg, mul_inv_cancel₀ hu, one_pow, Finset.mul_sum] at hmul
    symm; refine hmul.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    have hcard : (Finset.univ.erase j).card = D - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ]
    rw [← mul_assoc, ← mul_pow, ← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hne_jk : a j - a k ≠ 0 := sub_ne_zero.mpr (hinj.ne (Finset.ne_of_mem_erase hk).symm)
    field_simp [hu, hne_jk]; ring
  have hcont : Continuous fun u : ℝ ↦
      ∑ j : d, (∏ k ∈ Finset.univ.erase j, (a j / (a j - a k))) *
        ∏ k ∈ Finset.univ.erase j, (1 + u * a k) := by fun_prop
  by_cases ht : t = 0
  · subst ht
    have hlim : Filter.Tendsto (fun u : ℝ ↦
        ∑ j : d, (∏ k ∈ Finset.univ.erase j, (a j / (a j - a k))) *
          ∏ k ∈ Finset.univ.erase j, (1 + u * a k)) (nhdsWithin 0 {0}ᶜ) (nhds 1) :=
      (tendsto_const_nhds (x := (1 : ℝ))).congr'
        (Filter.eventually_of_mem self_mem_nhdsWithin fun u hu ↦ (hne hu).symm)
    exact tendsto_nhds_unique (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hlim
  · exact hne ht

private lemma sum_lagrangeWeights_eq_one [Nonempty d] {a : d → ℝ}
    (hinj : Function.Injective a) :
    ∑ j : d, ∏ k ∈ Finset.univ.erase j, (a j / (a j - a k)) = 1 := by
  simpa using partial_fractions_poly hinj 0

private lemma sum_lagrangeWeights_mul_eq_sum [Nonempty d] {a : d → ℝ}
    (hinj : Function.Injective a) :
    ∑ j : d, (∏ k ∈ Finset.univ.erase j, (a j / (a j - a k))) * a j = ∑ j : d, a j := by
  let c : d → ℝ := fun j ↦ ∏ k ∈ Finset.univ.erase j, (a j / (a j - a k))
  have hderiv : HasDerivAt (fun t : ℝ ↦
      ∑ j : d, c j * ∏ k ∈ Finset.univ.erase j, (1 + t * a k))
      (∑ j : d, c j * ∑ k ∈ Finset.univ.erase j, a k) 0 :=
    HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.const_mul (c j) hasDerivAt_finset_prod_one_add
  have hzero : HasDerivAt (fun t : ℝ ↦
      ∑ j : d, c j * ∏ k ∈ Finset.univ.erase j, (1 + t * a k)) 0 0 := by
    have heq : (fun t : ℝ ↦ ∑ j : d, c j * ∏ k ∈ Finset.univ.erase j, (1 + t * a k)) =
        fun _ ↦ (1 : ℝ) := funext (partial_fractions_poly hinj)
    rw [heq]; exact hasDerivAt_const 0 1
  have hsum_zero := hderiv.unique hzero
  have hsplit : ∑ j : d, c j * ∑ k ∈ Finset.univ.erase j, a k =
      (∑ j : d, c j) * (∑ k : d, a k) - ∑ j : d, c j * a j := by
    simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), mul_sub, Finset.sum_sub_distrib,
      Finset.sum_mul]
  rw [hsplit, sum_lagrangeWeights_eq_one hinj, one_mul, sub_eq_zero] at hsum_zero
  exact hsum_zero.symm

private lemma prod_inv_one_add_mul_eq_sum [Nonempty d] {a : d → ℝ}
    (ha : ∀ j, 0 ≤ a j) (hinj : Function.Injective a) {t : ℝ} (ht : 0 ≤ t) :
    ∏ j : d, (1 + t * a j)⁻¹ =
      ∑ j : d, (∏ k ∈ Finset.univ.erase j, (a j / (a j - a k))) * (1 + t * a j)⁻¹ := by
  have hpos : ∀ j : d, 0 < 1 + t * a j := fun j ↦ by linarith [mul_nonneg ht (ha j)]
  have hpf := partial_fractions_poly hinj t
  have hdiv := congrArg (· / ∏ m : d, (1 + t * a m)) hpf
  rw [one_div, ← Finset.prod_inv_distrib, Finset.sum_div] at hdiv
  rw [← hdiv]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hprod_split : ∏ m : d, (1 + t * a m) =
      (1 + t * a j) * ∏ k ∈ Finset.univ.erase j, (1 + t * a k) :=
    (Finset.mul_prod_erase Finset.univ (fun m ↦ 1 + t * a m) (Finset.mem_univ j)).symm
  rw [hprod_split, mul_div_mul_right _ _ (Finset.prod_ne_zero_iff.mpr fun k _ ↦ (hpos k).ne'),
    div_eq_mul_inv]

private def bregmanExpKernel (t y : ℝ) : ℝ :=
  (Real.exp (-t * y) - Real.exp (-t) + t * (y - 1) * Real.exp (-t)) / t ^ 2

@[fun_prop]
private lemma measurable_bregmanExpKernel {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x ↦ bregmanExpKernel (f x) (g x) := by
  simp only [bregmanExpKernel]; fun_prop

private lemma bregmanExpKernel_nonneg {t y : ℝ} : 0 ≤ bregmanExpKernel t y := by
  refine div_nonneg ?_ (sq_nonneg t)
  have hexp := Real.add_one_le_exp (-t * (y - 1))
  have hmul := mul_le_mul_of_nonneg_left hexp (Real.exp_pos (-t)).le
  rw [← Real.exp_add] at hmul
  have h1 : -t + -t * (y - 1) = -t * y := by ring
  rw [h1] at hmul; linarith

private lemma lintegral_bregmanExpKernel_eq {y : ℝ} (hy : 0 ≤ y) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (bregmanExpKernel t y) =
      ENNReal.ofReal (y * Real.log y - y + 1) := by
  rcases eq_or_lt_of_le hy with rfl | hypos
  · let F₀ : ℝ → ℝ := fun t ↦ if t = 0 then -1 else -(1 - Real.exp (-t)) / t
    have hcont : ContinuousWithinAt F₀ (Set.Ici 0) 0 := by
      have hd : HasDerivAt (fun t : ℝ ↦ -(1 - Real.exp (-t))) (-1) 0 := by
        have h := ((hasDerivAt_neg (0 : ℝ)).exp.const_sub 1).fun_neg
        simpa using h
      have hlim := hd.tendsto_slope_zero
      simp only [neg_zero, Real.exp_zero, sub_self, sub_zero, smul_eq_mul] at hlim
      have hsub : Set.Ioi (0 : ℝ) ⊆ {0}ᶜ := fun t (ht : 0 < t) ↦ ne_of_gt ht
      have hlim' : Filter.Tendsto F₀ (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1)) :=
        (hlim.mono_left (nhdsWithin_mono 0 hsub)).congr'
          (Filter.eventually_of_mem self_mem_nhdsWithin fun t (ht : 0 < t) ↦ by
            simp [F₀, ne_of_gt ht, div_eq_inv_mul])
      have hins : Set.Ici (0 : ℝ) = insert 0 (Set.Ioi 0) := by
        ext x; simp [le_iff_eq_or_lt, eq_comm]
      rw [ContinuousWithinAt, hins, nhdsWithin_insert, show F₀ 0 = -1 by simp [F₀]]
      exact Filter.Tendsto.sup
        (Filter.tendsto_pure_left.mpr fun s hs ↦ by simpa [F₀] using mem_of_mem_nhds hs) hlim'
    have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt F₀ (bregmanExpKernel t 0) t := by
      intro t (ht : 0 < t)
      have hne : t ≠ 0 := ne_of_gt ht
      have hd1 : HasDerivAt (fun u : ℝ ↦ -(1 - Real.exp (-u)) / u) (bregmanExpKernel t 0) t := by
        have hnum : HasDerivAt (fun u : ℝ ↦ -(1 - Real.exp (-u))) (-Real.exp (-t)) t := by
          have h := ((hasDerivAt_neg t).exp.const_sub 1).fun_neg
          simpa using h
        refine (hnum.div (hasDerivAt_id t) hne).congr_deriv ?_
        simp only [id_eq, bregmanExpKernel, mul_zero, Real.exp_zero, zero_sub]
        ring
      exact hd1.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun u hu ↦ by
        simp [F₀, ne_of_gt hu])
    have htop : Filter.Tendsto F₀ Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun t : ℝ ↦ -(1 - Real.exp (-t)) / t) Filter.atTop (nhds 0) := by
        have hsub : Filter.Tendsto (fun t : ℝ ↦ -(1 - Real.exp (-t))) Filter.atTop (nhds (-1)) := by
          have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-t)) Filter.atTop (nhds 0) :=
            Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot
          simpa using (hexp.const_sub 1).neg
        simpa using hsub.div_atTop Filter.tendsto_id
      exact h1.congr' (Filter.eventually_atTop.mpr ⟨1, fun t ht ↦ by
        simp [F₀, show t ≠ 0 by linarith]⟩)
    have hint : IntegrableOn (fun t ↦ bregmanExpKernel t 0) (Set.Ioi 0) :=
      MeasureTheory.integrableOn_Ioi_deriv_of_nonneg hcont hderiv
        (fun t _ ↦ bregmanExpKernel_nonneg) htop
    have heval := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg hcont hderiv
      (fun t _ ↦ bregmanExpKernel_nonneg) htop
    rw [show F₀ 0 = -1 by simp [F₀], sub_neg_eq_add, zero_add] at heval
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ bregmanExpKernel_nonneg), heval]
    simp
  · have hbreg_eq : ∀ {t : ℝ}, 0 < t → bregmanExpKernel t y =
        ∫ s in Set.Ioc (min 1 y) (max 1 y), |y - s| * Real.exp (-t * s) := by
      intro t ht
      have hftc : ∫ s in (1 : ℝ)..y, (y - s) * Real.exp (-t * s) = bregmanExpKernel t y := by
        let G : ℝ → ℝ := fun s ↦ (-(y - s) / t + 1 / t ^ 2) * Real.exp (-t * s)
        have hd : ∀ s ∈ Set.uIcc 1 y,
            HasDerivAt G ((y - s) * Real.exp (-t * s)) s := fun s _ ↦ by
          have hd1 : HasDerivAt (fun u : ℝ ↦ -(y - u) / t + 1 / t ^ 2) (1 / t) s := by
            have h := (((hasDerivAt_id s).const_sub y).fun_neg.div_const t).add_const (1 / t ^ 2)
            simpa using h
          have hd2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-t * u)) (-t * Real.exp (-t * s)) s := by
            simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-t)).exp
          convert hd1.mul hd2 using 1; field_simp [ht.ne']; ring
        have hc : Continuous fun s : ℝ ↦ (y - s) * Real.exp (-t * s) := by fun_prop
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 1 y)]
        simp [G, bregmanExpKernel]; field_simp [ht.ne']; ring
      rw [← hftc]
      rcases le_total 1 y with h1y | hy1
      · rw [min_eq_left h1y, max_eq_right h1y, intervalIntegral.integral_of_le h1y]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        rw [abs_of_nonneg (sub_nonneg.mpr hs.2)]
      · rw [min_eq_right hy1, max_eq_left hy1, intervalIntegral.integral_symm,
          intervalIntegral.integral_of_le hy1, ← MeasureTheory.integral_neg]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        rw [abs_of_nonpos (sub_nonpos.mpr hs.1.le)]; ring
    have hswap : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (bregmanExpKernel t y) =
        ∫⁻ s in Set.Ioc (min 1 y) (max 1 y),
          ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (|y - s| * Real.exp (-t * s)) := by
      have hmeas :
          Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (|y - p.2| * Real.exp (-p.1 * p.2))) := by
        fun_prop
      rw [← MeasureTheory.lintegral_lintegral_swap hmeas.aemeasurable]
      refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      have hc : Continuous (fun s : ℝ ↦ |y - s| * Real.exp (-t * s)) := by fun_prop
      rw [hbreg_eq ht, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        hc.integrableOn_Ioc (Filter.Eventually.of_forall fun _ ↦
          mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)]
    rw [hswap]
    have hinner : ∀ s ∈ Set.Ioc (min 1 y) (max 1 y),
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (|y - s| * Real.exp (-t * s)) =
          ENNReal.ofReal (|y - s| / s) := by
      intro s hs
      have hspos : 0 < s := lt_of_lt_of_le (lt_min one_pos hypos) hs.1.le
      have hint_exp : IntegrableOn (fun t : ℝ ↦ |y - s| * Real.exp (-t * s)) (Set.Ioi 0) :=
        MeasureTheory.IntegrableOn.congr_fun
          ((integrableOn_exp_mul_Ioi (a := -s) (neg_lt_zero.mpr hspos) 0).const_mul |y - s|)
          (fun t _ ↦ by simp [mul_comm t s]) measurableSet_Ioi
      have heval_exp := integral_exp_mul_Ioi (a := -s) (neg_lt_zero.mpr hspos) 0
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_exp
        (Filter.Eventually.of_forall fun _ ↦ mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)]
      congr 1
      simp_rw [show ∀ t : ℝ, |y - s| * Real.exp (-t * s) = |y - s| * Real.exp (-s * t) by
        intro t; ring_nf]
      rw [MeasureTheory.integral_const_mul, heval_exp]; field_simp [hspos.ne']; simp
    rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioc hinner]
    have hcont_div : ContinuousOn (fun s : ℝ ↦ |y - s| / s) (Set.Icc (min 1 y) (max 1 y)) := by
      refine ContinuousOn.div (by fun_prop) continuousOn_id fun s hs ↦ ?_
      exact (lt_of_lt_of_le (lt_min one_pos hypos) hs.1).ne'
    have hnonneg : ∀ᵐ s ∂(volume.restrict (Set.Ioc (min 1 y) (max 1 y))),
        0 ≤ |y - s| / s := by
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_
      exact div_nonneg (abs_nonneg _) (lt_of_lt_of_le (lt_min one_pos hypos) hs.1.le).le
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      (hcont_div.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self) hnonneg]
    congr 1
    rcases le_total 1 y with h1y | hy1
    · rw [min_eq_left h1y, max_eq_right h1y, ← intervalIntegral.integral_of_le h1y]
      have hcongr : ∫ s in (1 : ℝ)..y, |y - s| / s = ∫ s in (1 : ℝ)..y, (y * s⁻¹ - 1) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le h1y] at hs
        rw [abs_of_nonneg (sub_nonneg.mpr hs.2), sub_div, div_self (by linarith [hs.1]),
          div_eq_mul_inv]
      have hinv_int : IntervalIntegrable (fun s : ℝ ↦ y * s⁻¹) volume 1 y :=
        ((continuousOn_inv₀.mono fun s hs ↦ by
          rw [Set.uIcc_of_le h1y] at hs
          exact (lt_of_lt_of_le one_pos hs.1).ne').const_mul y).intervalIntegrable
      rw [hcongr, intervalIntegral.integral_sub hinv_int intervalIntegrable_const,
        intervalIntegral.integral_const_mul,
        integral_inv (fun h ↦ by rw [Set.uIcc_of_le h1y] at h; linarith [h.1]),
        intervalIntegral.integral_const, smul_eq_mul, mul_one, div_one]
      ring
    · rw [min_eq_right hy1, max_eq_left hy1, ← intervalIntegral.integral_of_le hy1]
      have hcongr : ∫ s in y..1, |y - s| / s = ∫ s in y..1, (1 - y * s⁻¹) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [Set.uIcc_of_le hy1] at hs
        rw [abs_of_nonpos (sub_nonpos.mpr hs.1), neg_sub, sub_div,
          div_self (by linarith [hs.1]), div_eq_mul_inv]
      have hinv_int : IntervalIntegrable (fun s : ℝ ↦ y * s⁻¹) volume y 1 :=
        ((continuousOn_inv₀.mono fun s hs ↦ by
          rw [Set.uIcc_of_le hy1] at hs
          exact (lt_of_lt_of_le hypos hs.1).ne').const_mul y).intervalIntegrable
      rw [hcongr, intervalIntegral.integral_sub intervalIntegrable_const hinv_int,
        intervalIntegral.integral_const_mul,
        integral_inv (fun h ↦ by rw [Set.uIcc_of_le hy1] at h; linarith [h.1]),
        intervalIntegral.integral_const, smul_eq_mul, mul_one, one_div, Real.log_inv]
      ring

private lemma integrableOn_Ioi_pow_mul_log_exp_neg (k : ℕ) (hk : 1 ≤ k) :
    IntegrableOn (fun s : ℝ ↦ s ^ k * Real.log s * Real.exp (-s)) (Set.Ioi 0) := by
  have hint_pow (m : ℕ) : IntegrableOn (fun s : ℝ ↦ s ^ m * Real.exp (-s)) (Set.Ioi 0) := by
    have h := integrable_pow_gammaMeasure (a := 1) (r := 1) one_pos one_pos m
    rw [integrable_gammaMeasure_iff_integrableOn_Ioi one_pos one_pos] at h
    simpa [mul_comm] using h
  refine ((hint_pow (k + 1)).add (hint_pow (k - 1))).mono'
    (by fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (pow_pos hs k),
    abs_of_pos (Real.exp_pos (-s))]
  dsimp only [Pi.add_apply]
  rcases le_or_gt 1 s with h1s | hs1
  · have hlog : |Real.log s| ≤ s := by
      rw [abs_of_nonneg (Real.log_nonneg h1s)]; linarith [Real.log_le_sub_one_of_pos hs]
    have hmul := mul_le_mul_of_nonneg_left hlog (pow_nonneg hs.le k)
    have hmul2 := mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-s)).le
    have hpow : s ^ k * s = s ^ (k + 1) := by ring
    rw [mul_assoc (s ^ k) s (Real.exp (-s)), ← mul_assoc (s ^ k) s _, hpow] at hmul2
    linarith [mul_nonneg (pow_nonneg hs.le (k - 1)) (Real.exp_pos (-s)).le]
  · have hlog : |Real.log s| ≤ s⁻¹ := by
      rw [abs_of_nonpos (Real.log_nonpos hs.le hs1.le), ← Real.log_inv]
      linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr hs)]
    have hmul := mul_le_mul_of_nonneg_left hlog (pow_nonneg hs.le k)
    have hmul2 := mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-s)).le
    have hpow : s ^ k * s⁻¹ = s ^ (k - 1) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      simp [pow_succ, hs.ne']
    rw [hpow] at hmul2
    linarith [mul_nonneg (pow_nonneg hs.le (k + 1)) (Real.exp_pos (-s)).le]

private lemma integral_Ioi_pow_mul_log_exp_neg_div_factorial (D : ℕ) (hD : 1 ≤ D) :
    (D.factorial : ℝ)⁻¹ * ∫ s in Set.Ioi (0 : ℝ), s ^ D * Real.log s * Real.exp (-s) =
      (∫ x in Set.Ioi (0 : ℝ), x * Real.log x * Real.exp (-x)) +
        ∑ k ∈ Finset.Icc 2 D, (k : ℝ)⁻¹ := by
  induction D, hD using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    let G : ℝ → ℝ := fun s ↦ -(s ^ k * (s * Real.log s) * Real.exp (-s))
    have hcont : ContinuousWithinAt G (Set.Ici 0) 0 := by
      have hc : Continuous G := by fun_prop
      exact hc.continuousWithinAt
    have hderiv : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt G
        (s ^ (k + 1) * Real.log s * Real.exp (-s) -
          (k + 1 : ℝ) * (s ^ k * Real.log s * Real.exp (-s)) - s ^ k * Real.exp (-s)) s := by
      intro s (hs : 0 < s)
      have hG_eq : G =ᶠ[𝓝 s] fun u : ℝ ↦ -(u ^ (k + 1) * Real.log u * Real.exp (-u)) :=
        Filter.Eventually.of_forall fun u ↦ by simp [G, pow_succ]; ring
      have hd1 : HasDerivAt (fun u : ℝ ↦ u ^ (k + 1)) ((k + 1 : ℝ) * s ^ k) s := by
        simpa using hasDerivAt_pow (k + 1) s
      have hd2 : HasDerivAt Real.log s⁻¹ s := Real.hasDerivAt_log hs.ne'
      have hd3 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-s)) s := by
        simpa using (hasDerivAt_neg s).exp
      have hd_prod := ((hd1.fun_mul hd2).fun_mul hd3).fun_neg
      refine (hd_prod.congr_of_eventuallyEq hG_eq).congr_deriv ?_
      have hpow : s ^ (k + 1) = s ^ k * s := pow_succ s k
      rw [hpow]; field_simp [hs.ne']; ring
    have hint_rhs : IntegrableOn (fun s : ℝ ↦
        s ^ (k + 1) * Real.log s * Real.exp (-s) -
          (k + 1 : ℝ) * (s ^ k * Real.log s * Real.exp (-s)) - s ^ k * Real.exp (-s))
        (Set.Ioi 0) := by
      have hpow_k : IntegrableOn (fun s : ℝ ↦ s ^ k * Real.exp (-s)) (Set.Ioi 0) := by
        have h := integrable_pow_gammaMeasure (a := 1) (r := 1) one_pos one_pos k
        rw [integrable_gammaMeasure_iff_integrableOn_Ioi one_pos one_pos] at h
        simpa [mul_comm] using h
      exact ((integrableOn_Ioi_pow_mul_log_exp_neg (k + 1) (by omega)).sub
        ((integrableOn_Ioi_pow_mul_log_exp_neg k hk).const_mul _)).sub hpow_k
    have htop : Filter.Tendsto G Filter.atTop (nhds 0) := by
      have hlog : ∀ᶠ s in Filter.atTop, ‖G s‖ ≤ s ^ (k + 2) * Real.exp (-s) := by
        filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with s hs
        rw [Real.norm_eq_abs]
        simp only [G, abs_neg, abs_mul]
        rw [abs_of_nonneg (pow_nonneg (by linarith) _),
          abs_of_nonneg (by linarith : 0 ≤ s),
          abs_of_nonneg (Real.log_nonneg hs),
          abs_of_pos (Real.exp_pos _)]
        have hl : Real.log s ≤ s := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < s)]
        have h1 := mul_le_mul_of_nonneg_left hl (pow_nonneg (by linarith : 0 ≤ s) (k + 1))
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-s)).le
        simpa [pow_succ, mul_assoc] using h2
      exact squeeze_zero_norm' hlog (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (k + 2))
    have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint_rhs htop
    rw [show G 0 = 0 by simp [G], sub_zero] at hftc
    have hpow_k : IntegrableOn (fun s : ℝ ↦ s ^ k * Real.exp (-s)) (Set.Ioi 0) := by
      have h := integrable_pow_gammaMeasure (a := 1) (r := 1) one_pos one_pos k
      rw [integrable_gammaMeasure_iff_integrableOn_Ioi one_pos one_pos] at h
      simpa [mul_comm] using h
    have hpow_k_val : ∫ s in Set.Ioi (0 : ℝ), s ^ k * Real.exp (-s) = (k.factorial : ℝ) := by
      have h := integral_pow_gammaMeasure (a := 1) (r := 1) one_pos one_pos k
      rw [integral_gammaMeasure_eq_integral_Ioi one_pos one_pos] at h
      simp only [one_pow, Real.Gamma_one, div_one, mul_one, sub_self, Real.rpow_zero,
        smul_eq_mul] at h
      rw [show (1 : ℝ) + (k : ℝ) = ((k : ℝ) + 1) by ring, Real.Gamma_nat_eq_factorial] at h
      simpa [mul_comm] using h
    have h1_int : IntegrableOn (fun s : ℝ ↦ s ^ (k + 1) * Real.log s * Real.exp (-s) -
        (k + 1 : ℝ) * (s ^ k * Real.log s * Real.exp (-s))) (Set.Ioi 0) :=
      (integrableOn_Ioi_pow_mul_log_exp_neg (k + 1) (by omega)).sub
        ((integrableOn_Ioi_pow_mul_log_exp_neg k hk).const_mul (k + 1 : ℝ))
    have h2_int := integrableOn_Ioi_pow_mul_log_exp_neg (k + 1) (by omega)
    have h3_int : IntegrableOn (fun s : ℝ ↦ (k + 1 : ℝ) * (s ^ k * Real.log s * Real.exp (-s)))
        (Set.Ioi 0) := (integrableOn_Ioi_pow_mul_log_exp_neg k hk).const_mul (k + 1 : ℝ)
    rw [MeasureTheory.integral_sub h1_int hpow_k,
      MeasureTheory.integral_sub h2_int h3_int,
      MeasureTheory.integral_const_mul, hpow_k_val] at hftc
    have hrec : ∫ s in Set.Ioi (0 : ℝ), s ^ (k + 1) * Real.log s * Real.exp (-s) =
        (k + 1 : ℝ) * (∫ s in Set.Ioi (0 : ℝ), s ^ k * Real.log s * Real.exp (-s)) +
          (k.factorial : ℝ) := by linarith
    have h1_canc :
        ((k + 1 : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹) *
            ((k + 1 : ℝ) * ∫ s in Set.Ioi (0 : ℝ), s ^ k * Real.log s * Real.exp (-s)) =
          (k.factorial : ℝ)⁻¹ * ∫ s in Set.Ioi (0 : ℝ), s ^ k * Real.log s * Real.exp (-s) := by
      field_simp [(by positivity : (k : ℝ) + 1 ≠ 0)]
    have h2_canc : ((k + 1 : ℝ)⁻¹ * (k.factorial : ℝ)⁻¹) * (k.factorial : ℝ) = (k + 1 : ℝ)⁻¹ := by
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne']
    rw [hrec, mul_add, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      mul_inv, h1_canc, h2_canc, ih,
      Finset.sum_Icc_succ_top (by omega : 2 ≤ k + 1), add_assoc]
    congr 1; push_cast; ring

/-- Jozsa–Robb–Wootters Dirichlet identity for distinct nonnegative weights summing to `1`. -/
theorem subentropy_dirichlet_eq_eigenvalue_formula [Nonempty d] {a : d → ℝ}
    (ha : ∀ j, 0 ≤ a j) (hsum_a : ∑ j : d, a j = 1) (hinj : Function.Injective a) :
    (Fintype.card d : ℝ) *
        ∫ x : EuclideanSpace ℝ d,
          -((∑ i : d, a i * x i) * Real.log (∑ i : d, a i * x i))
          ∂dirichletMeasure (fun _ : d ↦ (1 : ℝ)) -
        ∑ k ∈ Finset.Icc 2 (Fintype.card d), (k : ℝ)⁻¹ =
      -∑ j : d, a j * Real.log (a j) * ∏ k ∈ Finset.univ.erase j, (a j / (a j - a k)) := by
  let P : Measure (d → ℝ) := Measure.pi fun _ : d ↦ gammaMeasure 1 1
  have : IsProbabilityMeasure (gammaMeasure (1 : ℝ) 1) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure one_pos one_pos
  have : IsProbabilityMeasure (dirichletMeasure fun _ : d ↦ (1 : ℝ)) :=
    isProbabilityMeasure_dirichletMeasure fun _ ↦ one_pos
  have : IsProbabilityMeasure P := inferInstance
  let Y : (d → ℝ) → ℝ := fun g ↦ ∑ j : d, a j * g j
  let c : d → ℝ := fun j ↦ ∏ k ∈ Finset.univ.erase j, (a j / (a j - a k))
  have hY_nonneg : ∀ᵐ g ∂P, 0 ≤ Y g := by
    filter_upwards [ae_pos_pi_gammaMeasure (fun _ : d ↦ (1 : ℝ)) (fun _ ↦ 1)] with g hg
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (ha j) (hg j).le
  have hj_int (j : d) : Integrable (fun g : d → ℝ ↦ a j * g j) P := by
    have hx : Integrable (fun x : ℝ ↦ x) (gammaMeasure 1 1) := by
      simpa using integrable_pow_gammaMeasure (a := 1) (r := 1) one_pos one_pos 1
    have mp := MeasureTheory.measurePreserving_eval (fun _ : d ↦ gammaMeasure (1 : ℝ) 1) j
    exact (mp.integrable_comp_of_integrable hx).const_mul (a j)
  have hY_int : Integrable Y P := integrable_finsetSum Finset.univ fun j _ ↦ hj_int j
  have hY_mean : ∫ g, Y g ∂P = ∑ j : d, a j := by
    rw [integral_finsetSum Finset.univ fun j _ ↦ hj_int j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MeasureTheory.integral_const_mul]
    have hm : ∫ g : d → ℝ, g j ∂P = ∫ x : ℝ, x ∂gammaMeasure 1 1 := by
      have hmap : P.map (fun g : d → ℝ ↦ g j) = gammaMeasure 1 1 :=
        (MeasureTheory.measurePreserving_eval (fun _ : d ↦ gammaMeasure (1 : ℝ) 1) j).map_eq
      have heq : ∫ x : ℝ, x ∂(P.map (fun g : d → ℝ ↦ g j)) = ∫ g : d → ℝ, g j ∂P :=
        MeasureTheory.integral_map (measurable_pi_apply j).aemeasurable (by fun_prop)
      rw [← hmap, heq]
    rw [hm, integral_id_gammaMeasure one_pos one_pos, div_one, mul_one]
  have h_exp_gamma (j : d) {t : ℝ} (ht : 0 < t) :
      Integrable (fun x : ℝ ↦ Real.exp (-t * (a j * x))) (gammaMeasure 1 1) ∧
      ∫ x : ℝ, Real.exp (-t * (a j * x)) ∂gammaMeasure 1 1 = (1 + t * a j)⁻¹ := by
    have hint : Integrable (fun x : ℝ ↦ Real.exp (-t * (a j * x))) (gammaMeasure 1 1) := by
      refine Integrable.of_bound (by fun_prop) 1 ?_
      filter_upwards [ae_pos_gammaMeasure 1 1] with x hx
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      have hnn : 0 ≤ t * (a j * x) := mul_nonneg ht.le (mul_nonneg (ha j) hx.le)
      exact Real.exp_le_one_iff.mpr (by linarith)
    refine ⟨hint, ?_⟩
    rw [integral_gammaMeasure_eq_integral_Ioi one_pos one_pos]
    trans ∫ x in Set.Ioi (0 : ℝ), Real.exp (-(1 + t * a j) * x)
    · refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      simp [← Real.exp_add]; ring_nf
    · rw [integral_exp_mul_Ioi (a := -(1 + t * a j)) (by nlinarith [ha j]) 0]
      have hpos : 0 < 1 + t * a j := by nlinarith [ha j]
      simp only [mul_zero, Real.exp_zero]
      field_simp [hpos.ne']
  have h_breg_j (j : d) :
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (∫ x : ℝ, bregmanExpKernel t (a j * x)
          ∂gammaMeasure 1 1) =
        ENNReal.ofReal (∫ x : ℝ, (a j * x * Real.log (a j * x) - a j * x + 1)
          ∂gammaMeasure 1 1) ∧
      IntegrableOn (fun t : ℝ ↦ ∫ x : ℝ, bregmanExpKernel t (a j * x)
          ∂gammaMeasure 1 1) (Set.Ioi 0) ∧
      Integrable (fun x : ℝ ↦ a j * x * Real.log (a j * x) - a j * x + 1) (gammaMeasure 1 1) := by
    have h1 : Integrable (fun x : ℝ ↦ x) (gammaMeasure 1 1) := by
      simpa using integrable_pow_gammaMeasure (a := 1) (r := 1) one_pos one_pos 1
    have hlog : Integrable (fun x : ℝ ↦ x * Real.log x) (gammaMeasure 1 1) := by
      rw [integrable_gammaMeasure_iff_integrableOn_Ioi one_pos one_pos]
      simpa [mul_comm] using integrableOn_Ioi_pow_mul_log_exp_neg 1 le_rfl
    have hmul : (fun x : ℝ ↦ a j * x * Real.log (a j * x)) =ᵐ[gammaMeasure 1 1]
        fun x ↦ if a j = 0 then 0 else a j * Real.log (a j) * x + a j * (x * Real.log x) := by
      filter_upwards [ae_pos_gammaMeasure 1 1] with x hx
      by_cases haj : a j = 0
      · simp [haj]
      · have haj_pos : 0 < a j := lt_of_le_of_ne (ha j) (Ne.symm haj)
        simp only [haj, ↓reduceIte, Real.log_mul haj_pos.ne' hx.ne']; ring
    have hint_mul : Integrable (fun x : ℝ ↦ a j * x * Real.log (a j * x)) (gammaMeasure 1 1) := by
      refine Integrable.congr ?_ hmul.symm
      by_cases haj : a j = 0
      · simp [haj]
      · simp only [haj, ↓reduceIte]
        exact (h1.const_mul _).add (hlog.const_mul _)
    have hint_x : Integrable (fun x : ℝ ↦ a j * x * Real.log (a j * x) - a j * x + 1)
        (gammaMeasure 1 1) :=
      (hint_mul.sub (h1.const_mul _)).add (integrable_const _)
    have hint_t : ∀ {t : ℝ}, 0 < t → Integrable (fun x : ℝ ↦ bregmanExpKernel t (a j * x))
        (gammaMeasure 1 1) := fun {t} ht ↦ by
      simp only [bregmanExpKernel]
      exact (((h_exp_gamma j ht).1.sub (integrable_const _)).add
        (((h1.const_mul (a j)).sub (integrable_const _)).const_mul t |>.mul_const
          (Real.exp (-t)))).div_const (t ^ 2)
    have h_val_t : ∀ {t : ℝ}, 0 < t → ∫ x : ℝ, bregmanExpKernel t (a j * x) ∂gammaMeasure 1 1 =
        ((1 + t * a j)⁻¹ - Real.exp (-t) + t * (a j - 1) * Real.exp (-t)) / t ^ 2 := by
      intro t ht
      have hev := (h_exp_gamma j ht).2
      simp only [bregmanExpKernel, div_eq_mul_inv, MeasureTheory.integral_mul_const]
      have h_lin : ∫ x : ℝ, (Real.exp (-t * (a j * x)) - Real.exp (-t) +
          t * (a j * x - 1) * Real.exp (-t)) ∂gammaMeasure 1 1 =
          (1 + t * a j)⁻¹ - Real.exp (-t) + t * (a j - 1) * Real.exp (-t) := by
        have hI1 : Integrable (fun x ↦ Real.exp (-t * (a j * x)) - Real.exp (-t))
            (gammaMeasure 1 1) := (h_exp_gamma j ht).1.sub (integrable_const (Real.exp (-t)))
        have hI2 : Integrable (fun x ↦ t * (a j * x - 1) * Real.exp (-t)) (gammaMeasure 1 1) :=
          (((h1.const_mul (a j)).sub (integrable_const (1 : ℝ))).const_mul t).mul_const
            (Real.exp (-t))
        rw [MeasureTheory.integral_add hI1 hI2,
          MeasureTheory.integral_sub (h_exp_gamma j ht).1 (integrable_const _),
          MeasureTheory.integral_const, smul_eq_mul, probReal_univ, one_mul,
          hev, MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul,
          MeasureTheory.integral_sub (h1.const_mul (a j)) (integrable_const _),
          MeasureTheory.integral_const_mul, integral_id_gammaMeasure one_pos one_pos,
          MeasureTheory.integral_const, smul_eq_mul, probReal_univ, one_mul]
        simp
      rw [h_lin]
    have hswap : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (∫ x : ℝ, bregmanExpKernel t (a j * x)
          ∂gammaMeasure 1 1) =
        ENNReal.ofReal (∫ x : ℝ, (a j * x * Real.log (a j * x) - a j * x + 1)
          ∂gammaMeasure 1 1) := by
      have hmeas : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal (bregmanExpKernel p.1 (a j * p.2))) :=
        by fun_prop
      have h1_eq : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (∫ x : ℝ, bregmanExpKernel t (a j * x)
            ∂gammaMeasure 1 1) =
          ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ x : ℝ, ENNReal.ofReal (bregmanExpKernel t (a j * x))
            ∂gammaMeasure 1 1 := by
        refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
        rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hint_t ht)
          (Filter.Eventually.of_forall fun _ ↦ bregmanExpKernel_nonneg)]
      rw [h1_eq, MeasureTheory.lintegral_lintegral_swap hmeas.aemeasurable]
      have h2_eq :
          ∫⁻ x : ℝ, (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (bregmanExpKernel t (a j * x)))
            ∂gammaMeasure 1 1 =
          ∫⁻ x : ℝ, ENNReal.ofReal (a j * x * Real.log (a j * x) - a j * x + 1)
            ∂gammaMeasure 1 1 := by
        refine MeasureTheory.lintegral_congr_ae ?_
        filter_upwards [ae_pos_gammaMeasure 1 1] with x hx
        exact lintegral_bregmanExpKernel_eq (mul_nonneg (ha j) hx.le)
      rw [h2_eq, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_x ?_]
      filter_upwards [ae_pos_gammaMeasure 1 1] with x hx
      change 0 ≤ a j * x * Real.log (a j * x) - a j * x + 1
      linarith [Real.self_sub_one_le_mul_log (mul_nonneg (ha j) hx.le)]
    have hint_t_Ioi : IntegrableOn (fun t : ℝ ↦ ∫ x : ℝ, bregmanExpKernel t (a j * x)
          ∂gammaMeasure 1 1) (Set.Ioi 0) := by
      have hcont : ContinuousOn (fun t : ℝ ↦
          ((1 + t * a j)⁻¹ - Real.exp (-t) + t * (a j - 1) * Real.exp (-t)) / t ^ 2)
          (Set.Ioi 0) := by
        refine ContinuousOn.div ?_ (by fun_prop) fun t (ht : 0 < t) ↦ (sq_pos_of_pos ht).ne'
        refine ((ContinuousOn.inv₀ (by fun_prop) fun t (ht : 0 < t) ↦ ?_).sub (by fun_prop)).add
          (by fun_prop)
        linarith [mul_nonneg ht.le (ha j)]
      have hmeas_F : AEStronglyMeasurable (fun t : ℝ ↦ ∫ x : ℝ, bregmanExpKernel t (a j * x)
          ∂gammaMeasure 1 1) (volume.restrict (Set.Ioi 0)) :=
        hcont.aestronglyMeasurable measurableSet_Ioi |>.congr
          (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ (h_val_t ht).symm)
      refine ⟨hmeas_F, ?_⟩
      rw [MeasureTheory.hasFiniteIntegral_iff_norm]
      have heq : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ‖∫ x : ℝ, bregmanExpKernel t (a j * x)
            ∂gammaMeasure 1 1‖ =
          ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (∫ x : ℝ, bregmanExpKernel t (a j * x)
            ∂gammaMeasure 1 1) := by
        refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        have hnn : 0 ≤ ∫ x : ℝ, bregmanExpKernel t (a j * x) ∂gammaMeasure 1 1 :=
          MeasureTheory.integral_nonneg fun _ ↦ bregmanExpKernel_nonneg
        rw [Real.norm_of_nonneg hnn]
      rw [heq, hswap]
      exact ENNReal.ofReal_lt_top
    exact ⟨hswap, hint_t_Ioi, hint_x⟩
  have hF_t : ∀ {t : ℝ}, 0 < t → Integrable (fun g ↦ bregmanExpKernel t (Y g)) P ∧
      ∫ g, bregmanExpKernel t (Y g) ∂P =
        ∑ j : d, c j * ∫ x : ℝ, bregmanExpKernel t (a j * x) ∂gammaMeasure 1 1 := by
    intro t ht
    have hexp_Y : Integrable (fun g : d → ℝ ↦ Real.exp (-t * Y g)) P := by
      refine Integrable.of_bound ?_ 1 ?_
      · exact (Continuous.aestronglyMeasurable (by fun_prop))
      · filter_upwards [hY_nonneg] with g hg
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (by nlinarith)
    have hint_Y : Integrable (fun g ↦ bregmanExpKernel t (Y g)) P := by
      simp only [bregmanExpKernel]
      exact ((hexp_Y.sub (integrable_const _)).add
        (((hY_int.sub (integrable_const _)).const_mul t).mul_const (Real.exp (-t)))).div_const
        (t ^ 2)
    refine ⟨hint_Y, ?_⟩
    have hexp_prod : ∫ g : d → ℝ, Real.exp (-t * Y g) ∂P =
        ∑ j : d, c j * ∫ x : ℝ, Real.exp (-t * (a j * x)) ∂gammaMeasure 1 1 := by
      have hcongr : (fun g : d → ℝ ↦ Real.exp (-t * Y g)) =
          fun g ↦ ∏ j : d, Real.exp (-t * (a j * g j)) := by
        funext g; simp only [Y, Finset.mul_sum, Real.exp_sum]
      rw [hcongr]
      dsimp only [P]
      rw [MeasureTheory.integral_fintype_prod_eq_prod (fun j x ↦ Real.exp (-t * (a j * x)))]
      simp_rw [fun j ↦ (h_exp_gamma j ht).2]
      exact prod_inv_one_add_mul_eq_sum ha hinj ht.le
    have hlhs : ∫ g, bregmanExpKernel t (Y g) ∂P =
        ((∫ g, Real.exp (-t * Y g) ∂P) - Real.exp (-t) +
          t * ((∑ j : d, a j) - 1) * Real.exp (-t)) / t ^ 2 := by
      simp only [bregmanExpKernel, div_eq_mul_inv, MeasureTheory.integral_mul_const]
      congr 1
      have hI1 : Integrable (fun g ↦ Real.exp (-t * Y g) - Real.exp (-t)) P :=
        hexp_Y.sub (integrable_const (Real.exp (-t)))
      have hI2 : Integrable (fun g ↦ t * (Y g - 1) * Real.exp (-t)) P :=
        ((hY_int.sub (integrable_const (1 : ℝ))).const_mul t).mul_const (Real.exp (-t))
      rw [MeasureTheory.integral_add hI1 hI2,
        MeasureTheory.integral_sub hexp_Y (integrable_const _),
        MeasureTheory.integral_const, smul_eq_mul, probReal_univ, one_mul,
        MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_sub hY_int (integrable_const _), hY_mean,
        MeasureTheory.integral_const, smul_eq_mul, probReal_univ, one_mul]
    have h1 : Integrable (fun x : ℝ ↦ x) (gammaMeasure 1 1) := by
      simpa using integrable_pow_gammaMeasure (a := 1) (r := 1) one_pos one_pos 1
    have hrhs_j (j : d) : ∫ x : ℝ, bregmanExpKernel t (a j * x) ∂gammaMeasure 1 1 =
        ((∫ x : ℝ, Real.exp (-t * (a j * x)) ∂gammaMeasure 1 1) - Real.exp (-t) +
          t * (a j - 1) * Real.exp (-t)) / t ^ 2 := by
      simp only [bregmanExpKernel, div_eq_mul_inv, MeasureTheory.integral_mul_const]
      congr 1
      have hI1 : Integrable (fun x ↦ Real.exp (-t * (a j * x)) - Real.exp (-t))
          (gammaMeasure 1 1) := (h_exp_gamma j ht).1.sub (integrable_const (Real.exp (-t)))
      have hI2 : Integrable (fun x ↦ t * (a j * x - 1) * Real.exp (-t)) (gammaMeasure 1 1) :=
        (((h1.const_mul (a j)).sub (integrable_const (1 : ℝ))).const_mul t).mul_const
          (Real.exp (-t))
      rw [MeasureTheory.integral_add hI1 hI2,
        MeasureTheory.integral_sub (h_exp_gamma j ht).1 (integrable_const _),
        MeasureTheory.integral_const, smul_eq_mul, probReal_univ, one_mul,
        MeasureTheory.integral_mul_const, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_sub (h1.const_mul (a j)) (integrable_const _),
        MeasureTheory.integral_const_mul, integral_id_gammaMeasure one_pos one_pos,
        MeasureTheory.integral_const, smul_eq_mul, probReal_univ, one_mul]
      simp
    rw [hlhs, hexp_prod]
    simp_rw [hrhs_j, mul_div_assoc', ← Finset.sum_div]
    congr 1
    have hsum_c : ∑ j : d, c j = 1 := sum_lagrangeWeights_eq_one hinj
    have hsum_ca : ∑ j : d, c j * a j = ∑ j : d, a j := sum_lagrangeWeights_mul_eq_sum hinj
    simp only [mul_add, mul_sub, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h_e : ∑ x : d, c x * Real.exp (-t) = Real.exp (-t) := by
      rw [← Finset.sum_mul, hsum_c, one_mul]
    have h_ca : ∑ x : d, c x * (t * a x * Real.exp (-t)) =
        t * (∑ x : d, a x) * Real.exp (-t) := by
      have : ∀ x : d, c x * (t * a x * Real.exp (-t)) = (c x * a x) * (t * Real.exp (-t)) := by
        intro x; ring
      simp_rw [this, ← Finset.sum_mul, hsum_ca]; ring
    have h_c1 : ∑ x : d, c x * (t * 1 * Real.exp (-t)) = t * Real.exp (-t) := by
      have : ∀ x : d, c x * (t * 1 * Real.exp (-t)) = c x * (t * Real.exp (-t)) := by
        intro x; ring
      simp_rw [this, ← Finset.sum_mul, hsum_c, one_mul]
    simp only [mul_one] at h_c1 ⊢
    linarith
  have hint_F_Ioi : IntegrableOn (fun t : ℝ ↦ ∫ g, bregmanExpKernel t (Y g) ∂P) (Set.Ioi 0) := by
    have hs : IntegrableOn (fun t : ℝ ↦ ∑ j : d, c j * ∫ x : ℝ, bregmanExpKernel t (a j * x)
        ∂gammaMeasure 1 1) (Set.Ioi 0) :=
      integrable_finsetSum Finset.univ fun j _ ↦ (h_breg_j j).2.1.const_mul (c j)
    exact hs.congr_fun (fun t ht ↦ (hF_t ht).2.symm) measurableSet_Ioi
  have hlhs_swap : ∫⁻ g, ENNReal.ofReal (Y g * Real.log (Y g) - Y g + 1) ∂P =
      ENNReal.ofReal (∫ t in Set.Ioi (0 : ℝ), ∫ g, bregmanExpKernel t (Y g) ∂P) := by
    have hmeas : Measurable (fun p : (d → ℝ) × ℝ ↦ ENNReal.ofReal (bregmanExpKernel p.2 (Y p.1))) :=
      by fun_prop
    have h1 : ∫⁻ g : d → ℝ, ENNReal.ofReal (Y g * Real.log (Y g) - Y g + 1) ∂P =
        ∫⁻ g : d → ℝ,
          (∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (bregmanExpKernel t (Y g))) ∂P := by
      refine MeasureTheory.lintegral_congr_ae ?_
      filter_upwards [hY_nonneg] with g hg
      exact (lintegral_bregmanExpKernel_eq hg).symm
    rw [h1, MeasureTheory.lintegral_lintegral_swap hmeas.aemeasurable]
    have h2 : ∫⁻ t in Set.Ioi (0 : ℝ), ∫⁻ g, ENNReal.ofReal (bregmanExpKernel t (Y g)) ∂P =
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (∫ g, bregmanExpKernel t (Y g) ∂P) := by
      refine MeasureTheory.setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hF_t ht).1
        (Filter.Eventually.of_forall fun _ ↦ bregmanExpKernel_nonneg)]
    rw [h2, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_F_Ioi ?_]
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦
      MeasureTheory.integral_nonneg fun _ ↦ bregmanExpKernel_nonneg
  have hYlog_int : Integrable (fun g ↦ Y g * Real.log (Y g) - Y g + 1) P := by
    have hmeas : AEStronglyMeasurable (fun g ↦ Y g * Real.log (Y g) - Y g + 1) P :=
      Continuous.aestronglyMeasurable (by fun_prop)
    refine ⟨hmeas, ?_⟩
    rw [MeasureTheory.hasFiniteIntegral_iff_norm]
    have heq : ∫⁻ g, ENNReal.ofReal ‖Y g * Real.log (Y g) - Y g + 1‖ ∂P =
        ∫⁻ g, ENNReal.ofReal (Y g * Real.log (Y g) - Y g + 1) ∂P := by
      refine MeasureTheory.lintegral_congr_ae ?_
      filter_upwards [hY_nonneg] with g hg
      rw [Real.norm_of_nonneg (by linarith [Real.self_sub_one_le_mul_log hg])]
    rw [heq, hlhs_swap]
    exact ENNReal.ofReal_lt_top
  have h_breg_eq : ∫ g, (Y g * Real.log (Y g) - Y g + 1) ∂P =
      ∑ j : d, c j * ∫ x : ℝ, (a j * x * Real.log (a j * x) - a j * x + 1) ∂gammaMeasure 1 1 := by
    have hlhs_ofReal : ENNReal.ofReal (∫ g, (Y g * Real.log (Y g) - Y g + 1) ∂P) =
        ∫⁻ g, ENNReal.ofReal (Y g * Real.log (Y g) - Y g + 1) ∂P := by
      refine MeasureTheory.ofReal_integral_eq_lintegral_ofReal hYlog_int ?_
      filter_upwards [hY_nonneg] with g hg
      change 0 ≤ Y g * Real.log (Y g) - Y g + 1
      linarith [Real.self_sub_one_le_mul_log hg]
    have hrhs_eval : ∫ t in Set.Ioi (0 : ℝ), ∫ g, bregmanExpKernel t (Y g) ∂P =
        ∑ j : d, c j * ∫ t in Set.Ioi (0 : ℝ), ∫ x : ℝ, bregmanExpKernel t (a j * x)
          ∂gammaMeasure 1 1 := by
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ (hF_t ht).2,
        integral_finsetSum Finset.univ fun j _ ↦ (h_breg_j j).2.1.const_mul (c j)]
      refine Finset.sum_congr rfl fun j _ ↦ MeasureTheory.integral_const_mul _ _
    have hrhs_j (j : d) : ∫ t in Set.Ioi (0 : ℝ), ∫ x : ℝ, bregmanExpKernel t (a j * x)
        ∂gammaMeasure 1 1 =
        ∫ x : ℝ, (a j * x * Real.log (a j * x) - a j * x + 1) ∂gammaMeasure 1 1 := by
      have h1 := (h_breg_j j).1
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (h_breg_j j).2.1
        (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦
          MeasureTheory.integral_nonneg fun _ ↦ bregmanExpKernel_nonneg)] at h1
      refine (ENNReal.ofReal_eq_ofReal_iff
        (MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
          MeasureTheory.integral_nonneg fun _ ↦ bregmanExpKernel_nonneg)
        (MeasureTheory.integral_nonneg_of_ae ?_)).mp h1
      filter_upwards [ae_pos_gammaMeasure 1 1] with x hx
      change 0 ≤ a j * x * Real.log (a j * x) - a j * x + 1
      linarith [Real.self_sub_one_le_mul_log (mul_nonneg (ha j) hx.le)]
    have h_eq_ofReal : ENNReal.ofReal (∫ g, (Y g * Real.log (Y g) - Y g + 1) ∂P) =
        ENNReal.ofReal (∑ j : d, c j * ∫ x : ℝ, (a j * x * Real.log (a j * x) - a j * x + 1)
          ∂gammaMeasure 1 1) := by
      rw [hlhs_ofReal, hlhs_swap, hrhs_eval]
      simp_rw [hrhs_j]
    have hnn1 : 0 ≤ ∫ g, (Y g * Real.log (Y g) - Y g + 1) ∂P := by
      refine MeasureTheory.integral_nonneg_of_ae ?_
      filter_upwards [hY_nonneg] with g hg
      change 0 ≤ Y g * Real.log (Y g) - Y g + 1
      linarith [Real.self_sub_one_le_mul_log hg]
    have hnn2 : 0 ≤ ∫ t in Set.Ioi (0 : ℝ), ∫ g, bregmanExpKernel t (Y g) ∂P :=
      MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
        MeasureTheory.integral_nonneg fun _ ↦ bregmanExpKernel_nonneg
    rw [hrhs_eval] at hnn2
    simp_rw [hrhs_j] at hnn2
    exact (ENNReal.ofReal_eq_ofReal_iff hnn1 hnn2).mp h_eq_ofReal
  have hYlog_only_int : Integrable (fun g ↦ Y g * Real.log (Y g)) P := by
    have heq : (fun g ↦ Y g * Real.log (Y g)) =
        fun g ↦ (Y g * Real.log (Y g) - Y g + 1) + Y g - 1 := by funext g; ring
    rw [heq]; exact (hYlog_int.add hY_int).sub (integrable_const _)
  have hY_only_eq : ∫ g, Y g * Real.log (Y g) ∂P =
      ∑ j : d, c j * ∫ x : ℝ, (a j * x * Real.log (a j * x)) ∂gammaMeasure 1 1 := by
    have h1 : ∫ g, (Y g * Real.log (Y g) - Y g + 1) ∂P =
        ∫ g, Y g * Real.log (Y g) ∂P - ∑ j : d, a j + 1 := by
      have hI1 : Integrable (fun g ↦ Y g * Real.log (Y g) - Y g) P := hYlog_only_int.sub hY_int
      rw [MeasureTheory.integral_add hI1 (integrable_const _),
        MeasureTheory.integral_sub hYlog_only_int hY_int, hY_mean,
        MeasureTheory.integral_const, smul_eq_mul, probReal_univ, one_mul]
    have h2 (j : d) : ∫ x : ℝ, (a j * x * Real.log (a j * x) - a j * x + 1) ∂gammaMeasure 1 1 =
        ∫ x : ℝ, a j * x * Real.log (a j * x) ∂gammaMeasure 1 1 - a j + 1 := by
      have hx1 : Integrable (fun x : ℝ ↦ x) (gammaMeasure 1 1) := by
        simpa using integrable_pow_gammaMeasure (a := 1) (r := 1) one_pos one_pos 1
      have hmul_int : Integrable (fun x : ℝ ↦ a j * x * Real.log (a j * x)) (gammaMeasure 1 1) := by
        have heq : (fun x : ℝ ↦ a j * x * Real.log (a j * x)) =
            fun x ↦ (a j * x * Real.log (a j * x) - a j * x + 1) + a j * x - 1 := by
          funext x; ring
        rw [heq]; exact ((h_breg_j j).2.2.add (hx1.const_mul _)).sub (integrable_const _)
      have hI1 : Integrable (fun x : ℝ ↦ a j * x * Real.log (a j * x) - a j * x)
          (gammaMeasure 1 1) := hmul_int.sub (hx1.const_mul _)
      rw [MeasureTheory.integral_add hI1 (integrable_const _),
        MeasureTheory.integral_sub hmul_int (hx1.const_mul _),
        MeasureTheory.integral_const_mul, integral_id_gammaMeasure one_pos one_pos, div_one,
        mul_one, MeasureTheory.integral_const, smul_eq_mul, probReal_univ, one_mul]
    simp_rw [h2] at h_breg_eq
    have hsum_c : ∑ j : d, c j = 1 := sum_lagrangeWeights_eq_one hinj
    have hsum_ca : ∑ j : d, c j * a j = ∑ j : d, a j := sum_lagrangeWeights_mul_eq_sum hinj
    have hrhs_split : ∑ j : d, c j * (∫ x : ℝ, a j * x * Real.log (a j * x) ∂gammaMeasure 1 1 -
        a j + 1) = (∑ j : d, c j * ∫ x : ℝ, a j * x * Real.log (a j * x) ∂gammaMeasure 1 1) -
        ∑ j : d, a j + 1 := by
      simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_one]
      rw [hsum_c]
      have hca : ∑ x : d, c x * a x = ∑ x : d, a x := hsum_ca
      linarith
    linarith
  have hrhs_simp : ∑ j : d, c j * ∫ x : ℝ, (a j * x * Real.log (a j * x)) ∂gammaMeasure 1 1 =
      ∑ j : d, c j * (a j * Real.log (a j)) +
        (∑ j : d, a j) * ∫ x : ℝ, x * Real.log x ∂gammaMeasure 1 1 := by
    have hx1 : Integrable (fun x : ℝ ↦ x) (gammaMeasure 1 1) := by
      simpa using integrable_pow_gammaMeasure (a := 1) (r := 1) one_pos one_pos 1
    have hlog : Integrable (fun x : ℝ ↦ x * Real.log x) (gammaMeasure 1 1) := by
      rw [integrable_gammaMeasure_iff_integrableOn_Ioi one_pos one_pos]
      simpa [mul_comm] using integrableOn_Ioi_pow_mul_log_exp_neg 1 le_rfl
    have hj_eval (j : d) : ∫ x : ℝ, a j * x * Real.log (a j * x) ∂gammaMeasure 1 1 =
        a j * Real.log (a j) + a j * ∫ x : ℝ, x * Real.log x ∂gammaMeasure 1 1 := by
      by_cases haj : a j = 0
      · simp [haj]
      · have haj_pos : 0 < a j := lt_of_le_of_ne (ha j) (Ne.symm haj)
        have hcongr : (fun x : ℝ ↦ a j * x * Real.log (a j * x)) =ᵐ[gammaMeasure 1 1]
            fun x ↦ a j * Real.log (a j) * x + a j * (x * Real.log x) := by
          filter_upwards [ae_pos_gammaMeasure 1 1] with x hx
          rw [Real.log_mul haj_pos.ne' hx.ne']; ring
        rw [MeasureTheory.integral_congr_ae hcongr,
          MeasureTheory.integral_add (hx1.const_mul _) (hlog.const_mul _),
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
          integral_id_gammaMeasure one_pos one_pos, div_one, mul_one]
    simp_rw [hj_eval, mul_add, Finset.sum_add_distrib]
    congr 1
    have hca : ∑ j : d, c j * a j = ∑ j : d, a j := sum_lagrangeWeights_mul_eq_sum hinj
    simp_rw [← mul_assoc, ← Finset.sum_mul, hca]
  have hfact := map_dirichletNormalize_sum_pi_gammaMeasure (a := fun _ : d ↦ (1 : ℝ))
    (r := (1 : ℝ)) (fun _ ↦ one_pos) one_pos
  have hsum1 : ∑ _ : d, (1 : ℝ) = (Fintype.card d : ℝ) := by simp
  rw [hsum1] at hfact
  let Z : EuclideanSpace ℝ d → ℝ := fun x ↦ ∑ j : d, a j * x j
  have hZ_cont : Continuous Z := by fun_prop
  have hZ_int : Integrable Z (dirichletMeasure fun _ : d ↦ (1 : ℝ)) :=
    integrable_finsetSum Finset.univ fun j _ ↦
      ((memLp_one_iff_integrable.mp (memLp_eval_dirichletMeasure j 1)).const_mul (a j))
  have hZ_mean : ∫ x, Z x ∂dirichletMeasure (fun _ : d ↦ (1 : ℝ)) =
      (Fintype.card d : ℝ)⁻¹ * ∑ j : d, a j := by
    rw [integral_finsetSum Finset.univ fun j _ ↦
      ((memLp_one_iff_integrable.mp (memLp_eval_dirichletMeasure j 1)).const_mul (a j))]
    simp_rw [MeasureTheory.integral_const_mul,
      integral_eval_dirichletMeasure (a := fun _ : d ↦ (1 : ℝ)) (fun _ ↦ one_pos),
      hsum1, div_eq_mul_inv, one_mul, Finset.mul_sum, mul_comm (Fintype.card d : ℝ)⁻¹]
  have hZlog_int : Integrable (fun x ↦ Z x * Real.log (Z x))
      (dirichletMeasure fun _ : d ↦ (1 : ℝ)) := by
    have hcompact : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ d) 1) :=
      isCompact_closedBall 0 1
    have hcont_norm : Continuous fun x : EuclideanSpace ℝ d ↦ ‖Z x * Real.log (Z x)‖ :=
      (Real.continuous_mul_log.comp hZ_cont).norm
    obtain ⟨C, hC⟩ := hcompact.bddAbove_image hcont_norm.continuousOn
    refine Integrable.of_bound (Real.continuous_mul_log.comp hZ_cont).aestronglyMeasurable C ?_
    filter_upwards [ae_norm_le_one_dirichletMeasure (a := fun _ : d ↦ (1 : ℝ))] with x hx
    exact hC ⟨x, by simpa using hx, rfl⟩
  have hD_pos : (0 : ℝ) < Fintype.card d := Nat.cast_pos.mpr Fintype.card_pos
  have hS_int : Integrable (fun s : ℝ ↦ s) (gammaMeasure (Fintype.card d : ℝ) 1) := by
    simpa using integrable_pow_gammaMeasure hD_pos one_pos 1
  have hSlog_eq : ∀ x ∈ Set.Ioi (0 : ℝ),
      ((1 : ℝ) ^ (Fintype.card d : ℝ) / Real.Gamma (Fintype.card d : ℝ) *
          x ^ ((Fintype.card d : ℝ) - 1) * Real.exp (-(1 * x))) • (x * Real.log x) =
        ((Fintype.card d - 1).factorial : ℝ)⁻¹ *
          (x ^ (Fintype.card d) * Real.log x * Real.exp (-x)) := by
    intro x _
    have hG : Real.Gamma (Fintype.card d : ℝ) = ((Fintype.card d - 1).factorial : ℝ) := by
      have hsub : (Fintype.card d : ℝ) = ((Fintype.card d - 1 : ℕ) : ℝ) + 1 := by
        rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one]; ring
      rw [hsub, Real.Gamma_nat_eq_factorial]
    have hpow : x ^ ((Fintype.card d : ℝ) - 1) * x = x ^ (Fintype.card d) := by
      have hsub : (Fintype.card d : ℝ) - 1 = ((Fintype.card d - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one]
      rw [hsub, Real.rpow_natCast, ← pow_succ, Nat.sub_add_cancel Fintype.card_pos]
    simp only [hG, Real.one_rpow, one_div, one_mul, smul_eq_mul]
    calc ((Fintype.card d - 1).factorial : ℝ)⁻¹ * x ^ ((Fintype.card d : ℝ) - 1) *
          Real.exp (-x) * (x * Real.log x)
        = ((Fintype.card d - 1).factorial : ℝ)⁻¹ *
            ((x ^ ((Fintype.card d : ℝ) - 1) * x) * Real.log x * Real.exp (-x)) := by ring
      _ = ((Fintype.card d - 1).factorial : ℝ)⁻¹ *
            (x ^ (Fintype.card d) * Real.log x * Real.exp (-x)) := by rw [hpow]
  have hSlog_int :
      Integrable (fun s : ℝ ↦ s * Real.log s) (gammaMeasure (Fintype.card d : ℝ) 1) := by
    rw [integrable_gammaMeasure_iff_integrableOn_Ioi hD_pos one_pos]
    exact MeasureTheory.IntegrableOn.congr_fun
      ((integrableOn_Ioi_pow_mul_log_exp_neg (Fintype.card d) Fintype.card_pos).const_mul _)
      (fun x hx ↦ (hSlog_eq x hx).symm) measurableSet_Ioi
  have hSlog_val : ∫ s : ℝ, s * Real.log s ∂gammaMeasure (Fintype.card d : ℝ) 1 =
      (Fintype.card d : ℝ) * (∫ x : ℝ, x * Real.log x ∂gammaMeasure 1 1 +
        ∑ k ∈ Finset.Icc 2 (Fintype.card d), (k : ℝ)⁻¹) := by
    rw [integral_gammaMeasure_eq_integral_Ioi hD_pos one_pos,
      MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hSlog_eq,
      MeasureTheory.integral_const_mul]
    have hrec := integral_Ioi_pow_mul_log_exp_neg_div_factorial (Fintype.card d) Fintype.card_pos
    have hfac : ((Fintype.card d - 1).factorial : ℝ)⁻¹ =
        (Fintype.card d : ℝ) * ((Fintype.card d).factorial : ℝ)⁻¹ := by
      have hf : (Fintype.card d).factorial = Fintype.card d * (Fintype.card d - 1).factorial :=
        (Nat.mul_factorial_pred Fintype.card_pos.ne').symm
      rw [hf, Nat.cast_mul, mul_inv, ← mul_assoc, mul_inv_cancel₀ hD_pos.ne', one_mul]
    have hg1 : ∫ x in Set.Ioi (0 : ℝ), x * Real.log x * Real.exp (-x) =
        ∫ x : ℝ, x * Real.log x ∂gammaMeasure 1 1 := by
      rw [integral_gammaMeasure_eq_integral_Ioi one_pos one_pos]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      simp [mul_comm]
    rw [hfac, mul_assoc, hrec, hg1]
  have hprod_eval : ∫ g, Y g * Real.log (Y g) ∂P =
      (∫ x, Z x ∂dirichletMeasure (fun _ : d ↦ (1 : ℝ))) *
          (∫ s : ℝ, s * Real.log s ∂gammaMeasure (Fintype.card d : ℝ) 1) +
        (∫ x, Z x * Real.log (Z x) ∂dirichletMeasure (fun _ : d ↦ (1 : ℝ))) *
          (∫ s : ℝ, s ∂gammaMeasure (Fintype.card d : ℝ) 1) := by
    let ψ : (EuclideanSpace ℝ d × ℝ) → ℝ :=
      fun p ↦ Z p.1 * (p.2 * Real.log p.2) + (Z p.1 * Real.log (Z p.1)) * p.2
    have hψ_ae : (fun g : d → ℝ ↦ Y g * Real.log (Y g)) =ᵐ[P]
        fun g ↦ ψ (dirichletNormalize g, ∑ j : d, g j) := by
      filter_upwards [ae_pos_pi_gammaMeasure (fun _ : d ↦ (1 : ℝ)) (fun _ ↦ 1)] with g hg
      have hSpos : 0 < ∑ j : d, g j := Finset.sum_pos (fun j _ ↦ hg j) Finset.univ_nonempty
      have hZnn : 0 ≤ Z (dirichletNormalize g) :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (ha j)
          (by rw [dirichletNormalize_apply]; exact div_nonneg (hg j).le hSpos.le)
      have hYZ : Y g = (∑ j : d, g j) * Z (dirichletNormalize g) := by
        simp only [Y, Z, dirichletNormalize_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        field_simp [hSpos.ne']
      rw [hYZ]
      by_cases hZ0 : Z (dirichletNormalize g) = 0
      · simp [ψ, hZ0]
      · have hZpos : 0 < Z (dirichletNormalize g) := lt_of_le_of_ne hZnn (Ne.symm hZ0)
        simp only [ψ, Real.log_mul hSpos.ne' hZpos.ne']; ring
    have hψ_cont : Continuous ψ :=
      ((hZ_cont.comp continuous_fst).mul (Real.continuous_mul_log.comp continuous_snd)).add
        ((Real.continuous_mul_log.comp (hZ_cont.comp continuous_fst)).mul continuous_snd)
    rw [MeasureTheory.integral_congr_ae hψ_ae, ← MeasureTheory.integral_map (by fun_prop)
      (by rw [hfact]; exact hψ_cont.aestronglyMeasurable), hfact]
    have hint1 : Integrable (fun p : EuclideanSpace ℝ d × ℝ ↦ Z p.1 * (p.2 * Real.log p.2))
        ((dirichletMeasure fun _ : d ↦ (1 : ℝ)).prod (gammaMeasure (Fintype.card d : ℝ) 1)) :=
      hZ_int.mul_prod hSlog_int
    have hint2 : Integrable (fun p : EuclideanSpace ℝ d × ℝ ↦ (Z p.1 * Real.log (Z p.1)) * p.2)
        ((dirichletMeasure fun _ : d ↦ (1 : ℝ)).prod (gammaMeasure (Fintype.card d : ℝ) 1)) :=
      hZlog_int.mul_prod hS_int
    change ∫ p : EuclideanSpace ℝ d × ℝ,
        ((fun p ↦ Z p.1 * (p.2 * Real.log p.2)) p +
          (fun p ↦ (Z p.1 * Real.log (Z p.1)) * p.2) p)
        ∂((dirichletMeasure fun _ : d ↦ (1 : ℝ)).prod (gammaMeasure (Fintype.card d : ℝ) 1)) = _
    rw [MeasureTheory.integral_add hint1 hint2,
      MeasureTheory.integral_prod_mul Z (fun s ↦ s * Real.log s),
      MeasureTheory.integral_prod_mul (fun x ↦ Z x * Real.log (Z x)) (fun s : ℝ ↦ s)]
  have hS_val : ∫ s : ℝ, s ∂gammaMeasure (Fintype.card d : ℝ) 1 = (Fintype.card d : ℝ) := by
    simpa [div_one] using integral_id_gammaMeasure hD_pos one_pos
  rw [hZ_mean, hSlog_val, hS_val] at hprod_eval
  have hmul_cancel : ((Fintype.card d : ℝ)⁻¹ * ∑ j : d, a j) *
      ((Fintype.card d : ℝ) * (∫ x : ℝ, x * Real.log x ∂gammaMeasure 1 1 +
        ∑ k ∈ Finset.Icc 2 (Fintype.card d), (k : ℝ)⁻¹)) =
      (∑ j : d, a j) * ∫ x : ℝ, x * Real.log x ∂gammaMeasure 1 1 +
        (∑ j : d, a j) * ∑ k ∈ Finset.Icc 2 (Fintype.card d), (k : ℝ)⁻¹ := by
    have h1 : (Fintype.card d : ℝ)⁻¹ * (Fintype.card d : ℝ) = 1 :=
      inv_mul_cancel₀ hD_pos.ne'
    calc ((Fintype.card d : ℝ)⁻¹ * ∑ j : d, a j) *
          ((Fintype.card d : ℝ) * (∫ x : ℝ, x * Real.log x ∂gammaMeasure 1 1 +
            ∑ k ∈ Finset.Icc 2 (Fintype.card d), (k : ℝ)⁻¹))
        = (∑ j : d, a j) * ((Fintype.card d : ℝ)⁻¹ * (Fintype.card d : ℝ)) *
            (∫ x : ℝ, x * Real.log x ∂gammaMeasure 1 1 +
              ∑ k ∈ Finset.Icc 2 (Fintype.card d), (k : ℝ)⁻¹) := by ring
      _ = (∑ j : d, a j) * ∫ x : ℝ, x * Real.log x ∂gammaMeasure 1 1 +
            (∑ j : d, a j) * ∑ k ∈ Finset.Icc 2 (Fintype.card d), (k : ℝ)⁻¹ := by
            rw [h1, mul_one]; ring
  have hmain : (∑ j : d, a j) * ∫ x : ℝ, x * Real.log x ∂gammaMeasure 1 1 +
      (∑ j : d, a j) * ∑ k ∈ Finset.Icc 2 (Fintype.card d), (k : ℝ)⁻¹ +
      (Fintype.card d : ℝ) * ∫ x, Z x * Real.log (Z x) ∂dirichletMeasure (fun _ : d ↦ (1 : ℝ)) =
      ∑ j : d, c j * (a j * Real.log (a j)) +
        (∑ j : d, a j) * ∫ x : ℝ, x * Real.log x ∂gammaMeasure 1 1 := by
    linarith [hY_only_eq, hrhs_simp, hprod_eval, hmul_cancel]
  have hneg : (Fintype.card d : ℝ) *
      ∫ x : EuclideanSpace ℝ d, -(Z x * Real.log (Z x))
        ∂dirichletMeasure (fun _ : d ↦ (1 : ℝ)) -
      ∑ k ∈ Finset.Icc 2 (Fintype.card d), (k : ℝ)⁻¹ =
      -∑ j : d, a j * Real.log (a j) * c j := by
    rw [MeasureTheory.integral_neg, mul_neg]
    rw [hsum_a, one_mul, one_mul] at hmain
    have hc_comm : ∑ j : d, c j * (a j * Real.log (a j)) =
        ∑ j : d, a j * Real.log (a j) * c j :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  simpa [Z, c] using hneg

end SubentropyDirichlet

end Papers.arxiv_2601_00266
