module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diksha Rani Bansal, "A number field
   extension of Ramanujan's identity and its integral representation via the generalized Riemann
   Xi-function", arXiv:2610.21800, https://arxiv.org/abs/2610.21800v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21800.LambdaResidueSeries
public import Mathlib.NumberTheory.Cyclotomic.Basic

import PaperLib.NumberTheory.LSeries.DirichletBeta.Values
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import TauCeti.NumberTheory.EffectiveBounds.WorkedExamples
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Values
import TauCeti.NumberTheory.NumberField.Quadratic.DedekindZeta

/-!
# Counterexamples for Source Discrepancies in `arXiv:2610.21800v2`

This module provides standard-Lean-axioms counterexamples for the two repairable display/hypothesis
notes in the compiled source `Number_field_extension_of_Ramanujan_id._Bansal.tex`
(`arXiv:2610.21800v2`), documented in `Papers/arxiv_2610_21800/README.md`
(`## Formalization Notes`):

1. **Eq. (3.8) vs. Eq. (3.12)**
   (`Number_field_extension_of_Ramanujan_id._Bansal.tex:489–493, 504–509`): Eq. (3.8) omits the
   factor $H_{\mathbb{F}}$ before $\gamma_{\mathbb{F}}$ relative to Ihara's standard
   Euler–Kronecker constant used in Eq. (3.12); on $K = \mathbb{Q}(i) \cong \mathbb{Q}(\zeta_4)$,
   $H_{\mathbb{Q}(i)} = \pi / 4 < 1$ and $c_0(\mathbb{Q}(i)) > 0$, so
   $c_0(\mathbb{Q}(i)) \neq \gamma_{\mathbb{Q}(i)}$.
2. **Lemma 3.2** (`Number_field_extension_of_Ramanujan_id._Bansal.tex:415–427`): the literal
   hypothesis $0 < \mathrm{Re}(y) < 1$ omits $|y| < 1$; at $K = \mathbb{Q}$ and
   $y = \frac{1}{2} + i$, the residue series $\sum_{k=1}^\infty R_{-k}^{(1)}(y)$ diverges.

## Main declarations

* `Papers.arxiv_2610_21800.dedekindZetaResidueH_cyclotomicField_four`
* `Papers.arxiv_2610_21800.zeta_around_one_omits_residue_factor`
* `Papers.arxiv_2610_21800.lemma32_literal_not_summable`
-/

public section

noncomputable section

open Complex Filter MeasureTheory NumberField NumberField.Hecke NumberField.InfinitePlace
  PaperLib Set TauCeti.Contour Topology
open scoped BigOperators NumberField Real

namespace Papers.arxiv_2610_21800

/-! ### 1. Eq. (3.8) vs. Eq. (3.12) -/

private lemma finrank_cyclotomicField_four :
    Module.finrank ℚ (CyclotomicField 4 ℚ) = 2 := by
  have : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  have h := IsCyclotomicExtension.finrank (CyclotomicField 4 ℚ)
    (Polynomial.cyclotomic.irreducible_rat (by norm_num : 0 < 4))
  rw [h]
  decide

private lemma lFunction_fundamentalDiscr_neg_four (D : ℤ) (hD : Int.IsFundamentalDiscr D)
    [NeZero D.natAbs] (heq : D = -4) (s : ℂ) :
    DirichletCharacter.LFunction
        ((TauCeti.Multiquadratic.fundamentalDiscriminantChar D hD).ringHomComp
          (Int.castRingHom ℂ)) s =
      DirichletBeta.dirichletBeta s := by
  subst heq
  rw [DirichletBeta.dirichletBeta_def]
  congr 1
  apply MulChar.ext
  intro x
  simp only [MulChar.ringHomComp_apply, Int.coe_castRingHom]
  rw [DirichletBeta.dirichletBetaChar_apply]
  obtain ⟨n, hn⟩ := ZMod.intCast_surjective (x.val : ZMod 4)
  change ((TauCeti.Multiquadratic.fundamentalDiscriminantChar (-4) hD (x.val : ZMod 4) : ℤ) : ℂ) =
    (ZMod.χ₄ (x.val : ZMod 4) : ℂ)
  rw [← hn]
  exact_mod_cast TauCeti.Multiquadratic.fundamentalDiscriminantChar_neg_four n

/-- The residue of the Dedekind zeta function of $\mathbb{Q}(\zeta_4) \cong \mathbb{Q}(i)$
at $s = 1$ equals $\pi / 4$. -/
theorem dedekindZetaResidueH_cyclotomicField_four :
    dedekindZetaResidueH (CyclotomicField 4 ℚ) = Real.pi / 4 := by
  have hres := TauCeti.NumberField.dedekindZeta_residue_eq_LFunction_one
    (K := CyclotomicField 4 ℚ) finrank_cyclotomicField_four
  have hD : Int.IsFundamentalDiscr (NumberField.discr (CyclotomicField 4 ℚ)) := by
    rw [NumberField.WorkedExamples.discr_cyclotomicField_four]
    exact TauCeti.Multiquadratic.isPrimeDiscriminant_neg_four.isFundamentalDiscr
  have hL := lFunction_fundamentalDiscr_neg_four
    (NumberField.discr (CyclotomicField 4 ℚ)) hD
    NumberField.WorkedExamples.discr_cyclotomicField_four 1
  rw [hL, DirichletBeta.dirichletBeta_one] at hres
  rw [dedekindZetaResidueH_def]
  exact Complex.ofReal_injective (by simpa using hres)

private lemma log_div_rpow_antitone {σ : ℝ} (hσ : 1 ≤ σ) :
    AntitoneOn (fun x : ℝ ↦ Real.log x / x ^ σ) (Set.Ici 3) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 3) ?_ ?_ ?_
  · refine ContinuousOn.div (Real.continuousOn_log.mono fun x hx ↦ ?_) ?_ (fun x hx ↦ ?_)
    · have h3 : (3 : ℝ) ≤ x := hx
      exact ne_of_gt (by linarith)
    · exact ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (by
        have h3 : (3 : ℝ) ≤ x := hx
        exact ne_of_gt (by linarith))
    · have h3 : (3 : ℝ) ≤ x := hx
      exact (Real.rpow_pos_of_pos (by linarith) σ).ne'
  · intro x hx
    rw [interior_Ici] at hx
    have h3 : (3 : ℝ) < x := hx
    have hx0 : 0 < x := by linarith
    exact ((Real.differentiableAt_log hx0.ne').div
      (Real.hasDerivAt_rpow_const (Or.inl hx0.ne')).differentiableAt
      (Real.rpow_pos_of_pos hx0 σ).ne').differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have h3 : (3 : ℝ) < x := hx
    have hx0 : 0 < x := by linarith
    have hlog_ge : 1 < Real.log x := by
      have he : Real.exp 1 < x := lt_trans (lt_trans Real.exp_one_lt_d9 (by norm_num)) h3
      have := Real.log_lt_log (Real.exp_pos 1) he
      rwa [Real.log_exp] at this
    have hd : HasDerivAt (fun t : ℝ ↦ Real.log t / t ^ σ)
        ((x⁻¹ * x ^ σ - Real.log x * (σ * x ^ (σ - 1))) / (x ^ σ) ^ 2) x :=
      (Real.hasDerivAt_log hx0.ne').div
        (Real.hasDerivAt_rpow_const (Or.inl hx0.ne')) (Real.rpow_pos_of_pos hx0 σ).ne'
    rw [hd.deriv]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    have hpow : x⁻¹ * x ^ σ = x ^ (σ - 1) := by
      rw [← Real.rpow_neg_one x, ← Real.rpow_add hx0]; congr 1; ring
    rw [hpow]
    have hnum : x ^ (σ - 1) - Real.log x * (σ * x ^ (σ - 1)) =
        (1 - σ * Real.log x) * x ^ (σ - 1) := by ring
    rw [hnum]
    have h1 : 1 ≤ σ * Real.log x := by nlinarith
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_pos_of_pos hx0 _).le

private lemma hasDerivAt_const_rpow_neg {a : ℝ} (ha : 0 < a) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ a ^ (-u)) (-(Real.log a / a ^ t)) t := by
  have heq : (fun u : ℝ ↦ a ^ (-u)) = fun u : ℝ ↦ Real.exp (Real.log a * (-u)) := by
    funext u
    rw [Real.rpow_def_of_pos ha]
  rw [heq]
  have hd : HasDerivAt (fun u : ℝ ↦ Real.log a * (-u)) (-Real.log a) t := by
    simpa using (hasDerivAt_neg t).const_mul (Real.log a)
  have hexp := hd.exp
  convert hexp using 1
  rw [← Real.rpow_def_of_pos ha, Real.rpow_neg ha.le]
  ring

private lemma odd_pair_diff_antitone (k : ℕ) {σ : ℝ} (hσ : 1 ≤ σ) :
    ((4 * k + 3 : ℝ) ^ (-σ) - (4 * k + 5 : ℝ) ^ (-σ)) ≤
      ((4 * k + 3 : ℝ) ^ (-(1 : ℝ)) - (4 * k + 5 : ℝ) ^ (-(1 : ℝ))) := by
  set a : ℝ := 4 * k + 3
  set b : ℝ := 4 * k + 5
  have ha3 : (3 : ℝ) ≤ a := by dsimp [a]; linarith
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hanti : AntitoneOn (fun t : ℝ ↦ a ^ (-t) - b ^ (-t)) (Set.Ici 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 1) ?_ ?_ ?_
    · exact ((Real.continuous_const_rpow ha0.ne').comp continuous_neg).continuousOn.sub
        ((Real.continuous_const_rpow hb0.ne').comp continuous_neg).continuousOn
    · intro t _
      exact ((hasDerivAt_const_rpow_neg ha0 t).sub
        (hasDerivAt_const_rpow_neg hb0 t)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht1 : (1 : ℝ) < t := ht
      have hd : HasDerivAt (fun u : ℝ ↦ a ^ (-u) - b ^ (-u))
          (-(Real.log a / a ^ t) - -(Real.log b / b ^ t)) t :=
        (hasDerivAt_const_rpow_neg ha0 t).sub (hasDerivAt_const_rpow_neg hb0 t)
      rw [hd.deriv]
      have hcmp := log_div_rpow_antitone ht1.le ha3 (ha3.trans hab) hab
      linarith
  exact hanti le_rfl hσ hσ

private lemma sum_range_two_mul_add_one_alt (K : ℕ) (σ : ℝ) :
    (∑ n ∈ Finset.range (2 * K + 1), (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ σ) =
      1 - ∑ k ∈ Finset.range K,
        ((4 * (k : ℝ) + 3) ^ (-σ) - (4 * (k : ℝ) + 5) ^ (-σ)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [show 2 * (K + 1) + 1 = (2 * K + 1) + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have hp1 : (-1 : ℝ) ^ (2 * K + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    have hp2 : (-1 : ℝ) ^ (2 * K + 1 + 1) = 1 := by
      rw [show 2 * K + 1 + 1 = 2 * (K + 1) by omega, pow_mul]; norm_num
    rw [hp1, hp2]
    push_cast
    have ha : (2 : ℝ) * (2 * (K : ℝ) + 1) + 1 = 4 * (K : ℝ) + 3 := by ring
    have hb : (2 : ℝ) * (2 * (K : ℝ) + 2) + 1 = 4 * (K : ℝ) + 5 := by ring
    rw [ha, hb,
      Real.rpow_neg (by positivity : (0 : ℝ) ≤ 4 * (K : ℝ) + 3),
      Real.rpow_neg (by positivity : (0 : ℝ) ≤ 4 * (K : ℝ) + 5)]
    ring

private lemma dirichletBeta_one_le_of_one_le {σ : ℝ} (hσ : 1 ≤ σ) :
    (DirichletBeta.dirichletBeta 1).re ≤ (DirichletBeta.dirichletBeta (σ : ℂ)).re := by
  have ht1 : Tendsto (fun K : ℕ ↦ ∑ n ∈ Finset.range (2 * K + 1),
      (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ (1 : ℝ)) atTop
      (𝓝 (DirichletBeta.dirichletBeta 1).re) := by
    have h := (DirichletBeta.tendsto_sum_dirichletBetaTerm_real_of_pos one_pos).comp
      (Filter.tendsto_atTop_mono (fun K : ℕ ↦ by omega : ∀ K, K ≤ 2 * K + 1) tendsto_id)
    simpa [Function.comp_def] using h
  have htσ : Tendsto (fun K : ℕ ↦ ∑ n ∈ Finset.range (2 * K + 1),
      (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ σ) atTop
      (𝓝 (DirichletBeta.dirichletBeta (σ : ℂ)).re) :=
    (DirichletBeta.tendsto_sum_dirichletBetaTerm_real_of_pos (by linarith)).comp
      (Filter.tendsto_atTop_mono (fun K : ℕ ↦ by omega : ∀ K, K ≤ 2 * K + 1) tendsto_id)
  refine le_of_tendsto_of_tendsto' ht1 htσ fun K ↦ ?_
  rw [sum_range_two_mul_add_one_alt K 1, sum_range_two_mul_add_one_alt K σ]
  have hsum : ∑ k ∈ Finset.range K, ((4 * (k : ℝ) + 3) ^ (-σ) - (4 * (k : ℝ) + 5) ^ (-σ)) ≤
      ∑ k ∈ Finset.range K,
        ((4 * (k : ℝ) + 3) ^ (-(1 : ℝ)) - (4 * (k : ℝ) + 5) ^ (-(1 : ℝ))) :=
    Finset.sum_le_sum fun k _ ↦ odd_pair_diff_antitone k hσ
  linarith

private lemma deriv_dirichletBeta_one_re_nonneg :
    0 ≤ (deriv DirichletBeta.dirichletBeta 1).re := by
  have hd_c : HasDerivAt (fun x : ℝ ↦ DirichletBeta.dirichletBeta (x : ℂ))
      (deriv DirichletBeta.dirichletBeta 1) 1 := by
    simpa using (DirichletBeta.differentiableAt_dirichletBeta 1).hasDerivAt.comp_ofReal
  have hslope_c : Tendsto (fun t : ℝ ↦
      t⁻¹ • (DirichletBeta.dirichletBeta ((1 + t : ℝ) : ℂ) - DirichletBeta.dirichletBeta 1))
      (𝓝[>] (0 : ℝ)) (𝓝 (deriv DirichletBeta.dirichletBeta 1)) := by
    simpa using hd_c.tendsto_slope_zero_right
  have hslope_re : Tendsto (fun t : ℝ ↦
      ((DirichletBeta.dirichletBeta ((1 + t : ℝ) : ℂ)).re -
        (DirichletBeta.dirichletBeta 1).re) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (deriv DirichletBeta.dirichletBeta 1).re) := by
    have hre := (Complex.continuous_re.tendsto _).comp hslope_c
    refine hre.congr fun t ↦ ?_
    dsimp only [Function.comp_def]
    rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re, div_eq_inv_mul]
  refine ge_of_tendsto hslope_re ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : (0 : ℝ) < t := ht
  exact div_nonneg (sub_nonneg.mpr (dirichletBeta_one_le_of_one_le (by linarith))) ht0.le

/-- Counterexample to Eq. (3.8) (`Number_field_extension_of_Ramanujan_id._Bansal.tex:490`)
relative to Ihara's Euler–Kronecker constant normalization used in Eq. (3.12) (`...:504–509`):
for $K = \mathbb{Q}(\zeta_4) \cong \mathbb{Q}(i)$, the constant term
$c_0(K) = \frac{d}{ds}\big|_{s=1} ((s - 1)\zeta_K(s))$ is strictly positive while
$H_K = \pi / 4 < 1$, so $c_0(K) \neq \gamma_K = c_0(K) / H_K$. -/
theorem zeta_around_one_omits_residue_factor :
    deriv (NumberField.Hecke.dedekindZetaMulSubOne (CyclotomicField 4 ℚ)) 1 ≠
      eulerKroneckerConst (CyclotomicField 4 ℚ) := by
  set K := CyclotomicField 4 ℚ
  have hD : Int.IsFundamentalDiscr (NumberField.discr K) := by
    rw [NumberField.WorkedExamples.discr_cyclotomicField_four]
    exact TauCeti.Multiquadratic.isPrimeDiscriminant_neg_four.isFundamentalDiscr
  have heq_right : ∀ s : ℂ, 1 < s.re →
      NumberField.Hecke.dedekindZetaMulSubOne K s =
        riemannZeta₁ s * DirichletBeta.dirichletBeta s := by
    intro s hs
    have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs; linarith
    have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
    rw [NumberField.Hecke.dedekindZetaMulSubOne_eq_mul hs0 hs1,
      NumberField.Hecke.dedekindZetaCont_eq_dedekindZeta_of_one_lt_re hs,
      TauCeti.NumberField.dedekindZeta_eq_riemannZeta_mul_LFunction finrank_cyclotomicField_four hs]
    have hL := lFunction_fundamentalDiscr_neg_four
      (NumberField.discr K) hD NumberField.WorkedExamples.discr_cyclotomicField_four s
    rw [hL, riemannZeta_eq_inv_sub_mul hs1]
    have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    field_simp [hsub]
  have hopen : IsOpen {s : ℂ | (0 : ℝ) < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hana_lhs : AnalyticOnNhd ℂ (NumberField.Hecke.dedekindZetaMulSubOne K)
      {s : ℂ | (0 : ℝ) < s.re} := fun s hs ↦
    NumberField.Hecke.analyticOnNhd_dedekindZetaMulSubOne (K := K) s hs
  have hana_rhs : AnalyticOnNhd ℂ (fun s ↦ riemannZeta₁ s * DirichletBeta.dirichletBeta s)
      {s : ℂ | (0 : ℝ) < s.re} := by
    have hdiff_z : DifferentiableOn ℂ riemannZeta₁ {s : ℂ | (0 : ℝ) < s.re} :=
      fun s _ ↦ (differentiable_riemannZeta₁ s).differentiableWithinAt
    exact (hdiff_z.analyticOnNhd hopen).mul
      (DirichletBeta.analyticOnNhd_dirichletBeta.mono (Set.subset_univ _))
  have hconn : IsPreconnected {s : ℂ | (0 : ℝ) < s.re} :=
    (convex_halfSpace_re_gt (0 : ℝ)).isPreconnected
  have hfreq : ∃ᶠ s in 𝓝[≠] (2 : ℂ),
      NumberField.Hecke.dedekindZetaMulSubOne K s =
        riemannZeta₁ s * DirichletBeta.dirichletBeta s := by
    have hmem : {s : ℂ | (1 : ℝ) < s.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    exact Filter.Eventually.frequently (by
      filter_upwards [nhdsWithin_le_nhds hmem] with s hs
      exact heq_right s hs)
  have heq_on : Set.EqOn (NumberField.Hecke.dedekindZetaMulSubOne K)
      (fun s ↦ riemannZeta₁ s * DirichletBeta.dirichletBeta s) {s : ℂ | (0 : ℝ) < s.re} :=
    hana_lhs.eqOn_of_preconnected_of_frequently_eq hana_rhs hconn (by norm_num) hfreq
  have heq_nhd : NumberField.Hecke.dedekindZetaMulSubOne K =ᶠ[𝓝 (1 : ℂ)]
      fun s ↦ riemannZeta₁ s * DirichletBeta.dirichletBeta s := by
    filter_upwards [hopen.mem_nhds (by norm_num : (0 : ℝ) < (1 : ℂ).re)] with s hs
    exact heq_on hs
  have hderiv :
      deriv (NumberField.Hecke.dedekindZetaMulSubOne K) 1 =
        (Real.eulerMascheroniConstant : ℂ) * DirichletBeta.dirichletBeta 1 +
          deriv DirichletBeta.dirichletBeta 1 := by
    rw [heq_nhd.deriv_eq]
    have hd1 : HasDerivAt riemannZeta₁ (Real.eulerMascheroniConstant : ℂ) 1 := by
      rw [← deriv_riemannZeta₁_one]
      exact (differentiable_riemannZeta₁ 1).hasDerivAt
    have hd2 : HasDerivAt DirichletBeta.dirichletBeta (deriv DirichletBeta.dirichletBeta 1) 1 :=
      (DirichletBeta.differentiableAt_dirichletBeta 1).hasDerivAt
    have hm := hd1.mul hd2
    rw [riemannZeta₁_one, one_mul] at hm
    exact hm.deriv
  have hc0_pos : 0 < (deriv (NumberField.Hecke.dedekindZetaMulSubOne K) 1).re := by
    rw [hderiv, Complex.add_re, DirichletBeta.dirichletBeta_one]
    have hmul : (((Real.eulerMascheroniConstant : ℂ) * ((Real.pi : ℂ) / 4)).re) =
        Real.eulerMascheroniConstant * (Real.pi / 4) := by
      rw [show ((Real.pi : ℂ) / 4) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hmul]
    have hγ : 0 < Real.eulerMascheroniConstant := by
      linarith [Real.one_half_lt_eulerMascheroniConstant]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hβ' : 0 ≤ (deriv DirichletBeta.dirichletBeta 1).re := deriv_dirichletBeta_one_re_nonneg
    have hprod : 0 < Real.eulerMascheroniConstant * (Real.pi / 4) := by positivity
    linarith
  have hc0_ne : deriv (NumberField.Hecke.dedekindZetaMulSubOne K) 1 ≠ 0 :=
    fun h ↦ by simp [h] at hc0_pos
  have hH_eq : (dedekindZetaResidueH K : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) := by
    rw [dedekindZetaResidueH_cyclotomicField_four]
  have hH_ne_one : (dedekindZetaResidueH K : ℂ) ≠ 1 := by
    rw [hH_eq]
    intro h1
    have hreal : Real.pi / 4 = 1 := Complex.ofReal_injective (by simpa using h1)
    linarith [Real.pi_lt_four]
  have hH_ne_zero : (dedekindZetaResidueH K : ℂ) ≠ 0 := by
    rw [hH_eq]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  intro heq
  rw [eulerKroneckerConst_def] at heq
  have hmul : deriv (NumberField.Hecke.dedekindZetaMulSubOne K) 1 *
      (dedekindZetaResidueH K : ℂ) = deriv (NumberField.Hecke.dedekindZetaMulSubOne K) 1 := by
    calc deriv (NumberField.Hecke.dedekindZetaMulSubOne K) 1 * (dedekindZetaResidueH K : ℂ)
        = (deriv (NumberField.Hecke.dedekindZetaMulSubOne K) 1 / (dedekindZetaResidueH K : ℂ)) *
            (dedekindZetaResidueH K : ℂ) := by rw [← heq]
      _ = deriv (NumberField.Hecke.dedekindZetaMulSubOne K) 1 := div_mul_cancel₀ _ hH_ne_zero
  exact hH_ne_one (mul_left_cancel₀ hc0_ne (by simpa using hmul))

/-! ### 2. Lemma 3.2 Missing $|y| < 1$ Condition -/

private lemma norm_riemannZeta_ge_one (k : ℕ) :
    (1 : ℝ) ≤ ‖riemannZeta ((k + 2 : ℕ) : ℂ)‖ := by
  have hre : (1 : ℝ) < (((k + 2 : ℕ) : ℂ)).re := by
    simp; linarith
  have hsum := zeta_eq_tsum_one_div_nat_cpow hre
  have hsummable : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) ^ (k + 2))) := by
    simp
  have hreal_eq : riemannZeta ((k + 2 : ℕ) : ℂ) =
      ((∑' n : ℕ, (1 : ℝ) / ((n : ℝ) ^ (k + 2)) : ℝ) : ℂ) := by
    rw [hsum, Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    rw [Complex.cpow_natCast]
    push_cast
    rfl
  rw [hreal_eq, Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg fun _ ↦ by positivity)]
  have h1 : (1 : ℝ) / ((1 : ℕ) : ℝ) ^ (k + 2) ≤ ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) ^ (k + 2)) :=
    hsummable.le_tsum (1 : ℕ) fun _ _ ↦ by positivity
  simpa using h1

/-- Counterexample to the literal hypothesis $0 < \mathrm{Re}(y) < 1$ of Lemma 3.2: for $K =
\mathbb{Q}$ and $y = \frac{1}{2} + i$, one has
$0 < \mathrm{Re}(y) < 1$, yet $|y| = \sqrt{5}/2 > 1$ and the negative-integer residue series
$\sum_{k=1}^\infty R_{-k}^{(1)}(y)$ diverges. -/
theorem lemma32_literal_not_summable :
    let y : ℂ := (1 / 2 : ℂ) + I
    0 < y.re ∧ y.re < 1 ∧
      ¬ Summable (fun k : ℕ ↦ TauCeti.Contour.residue
        (fun s ↦ dedekindZetaCont ℚ (1 - s) /
          Complex.sin ((Real.pi : ℂ) * s) ^ Module.finrank ℚ ℚ * y ^ (-s)) (-(k + 1 : ℂ))) := by
  intro y
  have hy_re : y.re = 1 / 2 := by simp [y]
  have hy0 : y ≠ 0 := fun h ↦ by simp [h] at hy_re
  have hy_norm : (1 : ℝ) ≤ ‖y‖ := by
    have hsq : (1 : ℝ) ≤ ‖y‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [y]
    nlinarith [norm_nonneg y]
  refine ⟨by linarith, by linarith, fun hsum ↦ ?_⟩
  have h0 : Tendsto (fun k : ℕ ↦ ‖TauCeti.Contour.residue
      (fun s ↦ dedekindZetaCont ℚ (1 - s) /
        Complex.sin ((Real.pi : ℂ) * s) ^ Module.finrank ℚ ℚ * y ^ (-s)) (-(k + 1 : ℂ))‖)
      atTop (𝓝 0) := by
    simpa using hsum.tendsto_atTop_zero.norm
  have hge : ∀ k : ℕ, 1 / Real.pi ≤ ‖TauCeti.Contour.residue
      (fun s ↦ dedekindZetaCont ℚ (1 - s) /
        Complex.sin ((Real.pi : ℂ) * s) ^ Module.finrank ℚ ℚ * y ^ (-s)) (-(k + 1 : ℂ))‖ := by
    intro k
    rw [numberFieldLambda_rat_residue_neg_nat hy0 k, norm_div, norm_mul, norm_mul, norm_pow,
      norm_neg, norm_one, one_pow, one_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    have hζ : (1 : ℝ) ≤ ‖riemannZeta ((k : ℂ) + 2)‖ := by
      simpa [Nat.cast_add, Nat.cast_ofNat] using norm_riemannZeta_ge_one k
    have hyp : (1 : ℝ) ≤ ‖y‖ ^ (k + 1) := one_le_pow₀ hy_norm
    have hmul : (1 : ℝ) ≤ ‖riemannZeta ((k : ℂ) + 2)‖ * ‖y‖ ^ (k + 1) := by
      nlinarith
    exact div_le_div_of_nonneg_right hmul Real.pi_pos.le
  have hle0 : 1 / Real.pi ≤ 0 := ge_of_tendsto h0 (Eventually.of_forall hge)
  have hpos : 0 < 1 / Real.pi := by positivity
  linarith

end Papers.arxiv_2610_21800
