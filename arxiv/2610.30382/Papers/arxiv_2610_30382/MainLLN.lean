module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacopo Borga, Victor Dubach, "The longest
   increasing subsequences of Luce permutations and permutons", arXiv:2610.30382,
   https://arxiv.org/abs/2610.30382. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2610_30382.Defs
import PaperLib.Probability.IncreasingSubsequence.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Papers.arxiv_2610_30382.Coupling
import Papers.arxiv_2610_30382.ExponentialAndLuce
import Papers.arxiv_2610_30382.GrowthRate
import Papers.arxiv_2610_30382.GrowthRatePsi
import Papers.arxiv_2610_30382.LuceDensityRegularity
import Papers.arxiv_2610_30382.NorthWestBand
import Papers.arxiv_2610_30382.RestrictedPermutonLLN
import Papers.arxiv_2610_30382.VariationalBridge
import Papers.arxiv_2610_30382.VariationalReformulation

/-!
# Main Law of Large Numbers for Luce Permutations and Permutons (Theorems 3.13 and 1.7)

This module formalizes the main law of large numbers of Borga and Dubach, *The longest increasing
subsequences of Luce permutations and permutons* (`arXiv:2610.30382`):

1. **Scale invariance (`main.tex:1559`)**: dividing a positive weight function $f$ by a positive
   constant $c > 0$ leaves `luceMeasure (canonicalWeights f n)`, `luceExpectedLIS`,
   `lucePermutonMeasure f`, `luceDensity f`, `variationalConst f`, and `variationalConstENN`
   invariant, and rescales `luceCdf`, `luceCdfInv`, and `variationalScoreU` accordingly.
2. **Theorem 3.13 (`th: LLN with variational constant`, `lln_luce_with_variational_constant`)**:
   under $f \in C^1([0, 1))$ positive, non-increasing, $-\log f$ convex, and
   $\mathbb{E}[\mathrm{LIS}(\tau_n)] \asymp \sqrt{n}$, the variational constant $K(f)$ satisfies
   $1 \le K(f) < \infty$, and both $\mathrm{LIS}(\sigma_{n,\mu_f}) / (2\sqrt{n})$ and
   $\mathrm{LIS}(\tau_n) / (2\sqrt{n})$ converge to $K(f)$ in probability and in expectation.
3. **Theorem 1.7 (`th: intro LLN`, `intro_lln_theorem`)**: combines Theorem 3.13 with Lemma 3.14
   (`variationalConst_eq_sSup_scoreU`) to state the limit $2 K(f)$ in terms of the reformulated
   variational constant over right-continuous non-decreasing curves $u : [0, 1) \to [0, \infty)$.
-/

public section

namespace Papers.arxiv_2610_30382

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology BigOperators

/-! ### Section 1: Scale Invariance and Clamping Utilities -/

/-- Rescaling the weight function $f \mapsto f / c$ ($c > 0$) leaves the canonical discrete Luce
distribution $\mathrm{Luce}(\boldsymbol{\theta}^{(n)}(f))$ invariant. -/
theorem luceMeasure_canonicalWeights_div (f : ℝ → ℝ) {c : ℝ} (hc : 0 < c) (n : ℕ) :
    luceMeasure (canonicalWeights (fun t ↦ f t / c) n) = luceMeasure (canonicalWeights f n) := by
  have heq : canonicalWeights (fun t ↦ f t / c) n = fun i ↦ c⁻¹ * canonicalWeights f n i := by
    funext i; simp only [canonicalWeights_apply, div_eq_inv_mul]
  rw [heq, luceMeasure_smul (inv_pos.mpr hc)]

/-- Rescaling $f \mapsto f / c$ ($c > 0$) leaves the expected canonical discrete Luce LIS
invariant. -/
theorem luceExpectedLIS_canonicalWeights_div (f : ℝ → ℝ) {c : ℝ} (hc : 0 < c) (n : ℕ) :
    luceExpectedLIS (canonicalWeights (fun t ↦ f t / c) n) =
      luceExpectedLIS (canonicalWeights f n) := by
  simp only [luceExpectedLIS_def, luceMeasure_canonicalWeights_div f hc n]

/-- Rescaling $f \mapsto f / c$ ($c > 0$) rescales the argument of `luceCdf` by $c$:
$F_{f/c}(x c) = F_f(x)$. -/
theorem luceCdf_div_mul (f : ℝ → ℝ) {c : ℝ} (hc : 0 < c) (x : ℝ) :
    luceCdf (fun t ↦ f t / c) (x * c) = luceCdf f x := by
  rw [luceCdf_def, luceCdf_def]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have h : -(x * c) * (f t / c) = -x * f t := by field_simp [hc.ne']
  rw [h]

/-- Rescaling $f \mapsto f / c$ ($c > 0$) scales the inverse CDF by $c$:
$F_{f/c}^{-1}(y) = c \cdot F_f^{-1}(y)$. -/
theorem luceCdfInv_div (f : ℝ → ℝ) {c : ℝ} (hc : 0 < c) (y : ℝ) :
    luceCdfInv (fun t ↦ f t / c) y = c * luceCdfInv f y := by
  rw [luceCdfInv_def, luceCdfInv_def]
  let S : Set ℝ := {x : ℝ | 0 ≤ x ∧ y ≤ luceCdf f x}
  have hset : {z : ℝ | 0 ≤ z ∧ y ≤ luceCdf (fun t ↦ f t / c) z} = (c * ·) '' S := by
    ext z
    simp only [mem_ofPred_eq, mem_image, S]
    constructor
    · intro ⟨hz0, hzy⟩
      refine ⟨z / c, ⟨div_nonneg hz0 hc.le, ?_⟩, mul_div_cancel₀ z hc.ne'⟩
      rwa [← luceCdf_div_mul f hc (z / c), div_mul_cancel₀ z hc.ne']
    · rintro ⟨x, ⟨hx0, hxy⟩, rfl⟩
      refine ⟨mul_nonneg hc.le hx0, ?_⟩
      rwa [mul_comm c x, luceCdf_div_mul f hc x]
  rw [hset]
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp only [hS, image_empty, Real.sInf_empty]
    simp only [S] at hS
    simp [hS]
  · have hbdd : BddBelow S := ⟨0, fun _ hx ↦ hx.1⟩
    have hbdd' : BddBelow ((c * ·) '' S) :=
      ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact mul_nonneg hc.le hx.1⟩
    apply le_antisymm
    · rw [← div_le_iff₀' hc]
      refine le_csInf hS fun x hx ↦ ?_
      rw [div_le_iff₀' hc]
      exact csInf_le hbdd' ⟨x, hx, rfl⟩
    · refine le_csInf (hS.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact mul_le_mul_of_nonneg_left (csInf_le hbdd hx) hc.le

/-- Rescaling $f \mapsto f / c$ ($c > 0$) leaves the Luce permuton density $\rho_f$ identically
invariant. -/
theorem luceDensity_div (f : ℝ → ℝ) {c : ℝ} (hc : 0 < c) :
    luceDensity (fun t ↦ f t / c) = luceDensity f := by
  funext p
  rw [luceDensity_def, luceDensity_def, luceCdfInv_div f hc p.2]
  have hnum : (f p.1 / c) * Real.exp (-(f p.1 / c) * (c * luceCdfInv f p.2)) =
      c⁻¹ * (f p.1 * Real.exp (-f p.1 * luceCdfInv f p.2)) := by
    have he : -(f p.1 / c) * (c * luceCdfInv f p.2) = -f p.1 * luceCdfInv f p.2 := by
      field_simp [hc.ne']
    rw [he, div_eq_inv_mul, mul_assoc]
  have hden : (∫ t in (0 : ℝ)..1,
        (f t / c) * Real.exp (-(f t / c) * (c * luceCdfInv f p.2))) =
      c⁻¹ * ∫ t in (0 : ℝ)..1, f t * Real.exp (-f t * luceCdfInv f p.2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have he : -(f t / c) * (c * luceCdfInv f p.2) = -f t * luceCdfInv f p.2 := by
      field_simp [hc.ne']
    rw [he, div_eq_inv_mul, mul_assoc]
  rw [hnum, hden, mul_div_mul_left _ _ (inv_ne_zero hc.ne')]

/-- Rescaling $f \mapsto f / c$ ($c > 0$) leaves the Luce permuton measure $\mu_f$ invariant. -/
theorem lucePermutonMeasure_div (f : ℝ → ℝ) {c : ℝ} (hc : 0 < c) :
    lucePermutonMeasure (fun t ↦ f t / c) = lucePermutonMeasure f := by
  rw [lucePermutonMeasure_def, lucePermutonMeasure_def]
  congr 1
  funext p
  have hdiv : p.2 / (f p.1 / c) = (p.2 / f p.1) * c := by
    rw [div_div_eq_mul_div, mul_div_right_comm]
  rw [hdiv, luceCdf_div_mul f hc]

/-- Rescaling $f \mapsto f / c$ ($c > 0$) leaves the real variational constant $K(f)$ invariant. -/
theorem variationalConst_div (f : ℝ → ℝ) {c : ℝ} (hc : 0 < c) :
    variationalConst (fun t ↦ f t / c) = variationalConst f := by
  simp only [variationalConst_def, luceDensity_div f hc]

/-- Rescaling $f \mapsto f / c$ ($c > 0$) leaves `variationalConstENN (luceDensity f) a b`
invariant. -/
theorem variationalConstENN_luceDensity_div (f : ℝ → ℝ) {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    variationalConstENN (luceDensity (fun t ↦ f t / c)) a b =
      variationalConstENN (luceDensity f) a b := by
  rw [luceDensity_div f hc]

private lemma deriv_const_mul_all {c : ℝ} (hc : c ≠ 0) (u : ℝ → ℝ) (t : ℝ) :
    deriv (fun s ↦ c * u s) t = c * deriv u t := by
  by_cases hd : DifferentiableAt ℝ u t
  · exact deriv_const_mul c hd
  · have hnd : ¬ DifferentiableAt ℝ (fun s ↦ c * u s) t := fun h ↦ by
      have heq : (fun s ↦ c⁻¹ * (c * u s)) = u := funext fun s ↦ inv_mul_cancel_left₀ hc (u s)
      exact hd (heq ▸ h.const_mul c⁻¹)
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd, mul_zero]

/-- Rescaling $f \mapsto f / c$ and $u \mapsto c u$ ($c > 0$) leaves the reformulated variational
functional `variationalScoreU` invariant. -/
theorem variationalScoreU_div_mul (f u : ℝ → ℝ) {c : ℝ} (hc : 0 < c) :
    variationalScoreU (fun t ↦ f t / c) (fun t ↦ c * u t) = variationalScoreU f u := by
  rw [variationalScoreU_def, variationalScoreU_def]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [deriv_const_mul_all hc.ne' u t]
  have h1 : (f t / c) * (c * deriv u t) = f t * deriv u t := by field_simp [hc.ne']
  have h2 : -(f t / c) * (c * u t) = -f t * u t := by field_simp [hc.ne']
  rw [h1, h2]

/-! ### Section 2: Private Normalization, Clamping, and Elementary Helpers -/

private noncomputable def normClamp (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  by classical exact if t ∈ Ico (0 : ℝ) 1 then f t / f 0 else 1

private lemma normClamp_of_mem {f : ℝ → ℝ} {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    normClamp f t = f t / f 0 := by
  classical simp [normClamp, ht]

private lemma measurable_normClamp {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ico (0 : ℝ) 1)) :
    Measurable (normClamp f) := by
  classical
  have hg_cont : ContinuousOn (fun t ↦ f t / f 0) (Ico (0 : ℝ) 1) := hf_cont.div_const (f 0)
  refine measurable_of_isOpen fun U hU ↦ ?_
  obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.mp
    (hU.preimage (continuousOn_iff_continuous_domRestrict.mp hg_cont))
  have hpre : normClamp f ⁻¹' U = (V ∩ Ico (0 : ℝ) 1) ∪
      (if (1 : ℝ) ∈ U then (Ico (0 : ℝ) 1)ᶜ else ∅) := by
    ext t; simp only [mem_preimage, mem_union, mem_inter_iff]
    by_cases ht : t ∈ Ico (0 : ℝ) 1
    · rw [normClamp_of_mem ht]
      have hmem : t ∈ V ↔ f t / f 0 ∈ U := by
        simpa using congrArg (fun s : Set (Ico (0 : ℝ) 1) ↦ (⟨t, ht⟩ : Ico (0 : ℝ) 1) ∈ s) hV_eq
      split_ifs <;> simp [ht, hmem]
    · simp only [normClamp, ite_eq_right_iff.mpr fun h ↦ absurd h ht]
      split_ifs with h1 <;> simp [ht, h1]
  rw [hpre]
  refine (hV_open.measurableSet.inter measurableSet_Ico).union ?_
  split_ifs; exacts [measurableSet_Ico.compl, MeasurableSet.empty]

private lemma canonicalWeights_normClamp (f : ℝ → ℝ) (n : ℕ) :
    canonicalWeights (normClamp f) n = canonicalWeights (fun t ↦ f t / f 0) n := by
  funext i
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by
    rintro rfl; exact Fin.elim0 i))
  have hmem : (i : ℝ) / (n : ℝ) ∈ Ico (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hn_pos.le, (div_lt_one hn_pos).mpr (by exact_mod_cast i.isLt)⟩
  simp only [canonicalWeights_apply, normClamp_of_mem hmem]

private lemma luceCdf_normClamp (f : ℝ → ℝ) (x : ℝ) :
    luceCdf (normClamp f) x = luceCdf (fun t ↦ f t / f 0) x := by
  rw [luceCdf_def, luceCdf_def, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_set Ioo_ae_eq_Ioc.symm, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
    rw [normClamp_of_mem (Ioo_subset_Ico_self ht)]

private lemma luceCdfInv_normClamp (f : ℝ → ℝ) (y : ℝ) :
    luceCdfInv (normClamp f) y = luceCdfInv (fun t ↦ f t / f 0) y := by
  simp only [luceCdfInv_def, luceCdf_normClamp]

private lemma luceDensity_normClamp_of_mem (f : ℝ → ℝ) {p : ℝ × ℝ} (hp : p.1 ∈ Ico (0 : ℝ) 1) :
    luceDensity (normClamp f) p = luceDensity (fun t ↦ f t / f 0) p := by
  rw [luceDensity_def, luceDensity_def, normClamp_of_mem hp, luceCdfInv_normClamp,
    intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_set Ioo_ae_eq_Ioc.symm, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
    rw [normClamp_of_mem (Ioo_subset_Ico_self ht)]

private lemma lucePermutonMeasure_normClamp (f : ℝ → ℝ) {hf0 : 0 < f 0} :
    lucePermutonMeasure (normClamp f) = lucePermutonMeasure f := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  rw [← lucePermutonMeasure_div f hf0, lucePermutonMeasure_def, lucePermutonMeasure_def]
  refine Measure.map_congr ?_
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae ae_mem_Ioo_unitUniformMeasure]
    with p hp
  rw [normClamp_of_mem (Ioo_subset_Ico_self hp), luceCdf_normClamp]

private lemma variationalConst_normClamp (f : ℝ → ℝ) (hf0 : 0 < f 0) :
    variationalConst (normClamp f) = variationalConst f := by
  rw [← variationalConst_div f hf0, variationalConst_def, variationalConst_def]
  congr 1; ext v; simp only [mem_ofPred_eq]
  refine exists_congr fun φ ↦ and_congr_right fun _ ↦ eq_iff_eq_cancel_left.mpr ?_
  rw [variationalIntegral_def, variationalIntegral_def,
    intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_set Ioo_ae_eq_Ioc.symm, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
    rw [luceDensity_normClamp_of_mem f (Ioo_subset_Ico_self ht)]

private lemma variationalConstENN_normClamp (f : ℝ → ℝ) (hf0 : 0 < f 0) :
    variationalConstENN (luceDensity (normClamp f)) 1 1 =
      variationalConstENN (luceDensity f) 1 1 := by
  rw [← variationalConstENN_luceDensity_div f hf0, variationalConstENN_def,
    variationalConstENN_def]
  refine iSup_congr fun φ ↦ iSup_congr fun _ ↦ ?_
  exact setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
    rw [luceDensity_normClamp_of_mem f (Ioo_subset_Ico_self ht)]

private lemma convexOn_neg_log_normClamp {f : ℝ → ℝ}
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t)
    (hf_conv : ConvexOn ℝ (Ico (0 : ℝ) 1) (fun t ↦ -Real.log (f t))) :
    ConvexOn ℝ (Ico (0 : ℝ) 1) (fun t ↦ -Real.log (normClamp f t)) := by
  have hf0 : 0 < f 0 := hf_pos 0 (left_mem_Ico.mpr zero_lt_one)
  have hshift : ConvexOn ℝ (Ico (0 : ℝ) 1) (fun t ↦ -Real.log (f t) + Real.log (f 0)) :=
    hf_conv.add (convexOn_const _ (convex_Ico (0 : ℝ) 1))
  refine hshift.congr fun t ht ↦ ?_
  rw [normClamp_of_mem ht, Real.log_div (hf_pos t ht).ne' hf0.ne']
  ring

/-! ### Section 3: Restricted LIS, Set Inclusion, Markov, and Convergence Helpers -/

private lemma inducedPerm_finCast {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    inducedPerm (fun i : Fin n ↦ (σ i : ℝ)) = σ := by
  have hinj : Function.Injective (fun i : Fin n ↦ (σ i : ℝ)) :=
    fun a b hab ↦ σ.injective (Fin.ext (Nat.cast_injective hab))
  rw [inducedPerm_eq_iff hinj]
  intro a b hab
  simpa using (Nat.cast_lt (α := ℝ)).mpr hab

private lemma seqLIS_finCast {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    seqLIS (fun i : Fin n ↦ (σ i : ℝ)) = σ.lis := by
  have hinj : Function.Injective (fun i : Fin n ↦ (σ i : ℝ)) :=
    fun a b hab ↦ σ.injective (Fin.ext (Nat.cast_injective hab))
  rw [seqLIS_eq_lis_inducedPerm hinj, inducedPerm_finCast]

private lemma restrictedLIS_mono {n : ℕ} (σ : Equiv.Perm (Fin n)) {S T : Finset (Fin n)}
    (hST : S ⊆ T) : restrictedLIS σ S ≤ restrictedLIS σ T := by
  rw [restrictedLIS_eq_restrictedTupleLIS, restrictedLIS_eq_restrictedTupleLIS]
  exact restrictedTupleLIS_mono _ hST

private lemma restrictedLIS_union_le {n : ℕ} (σ : Equiv.Perm (Fin n)) (S T : Finset (Fin n)) :
    restrictedLIS σ (S ∪ T) ≤ restrictedLIS σ S + restrictedLIS σ T := by
  rw [restrictedLIS_eq_restrictedTupleLIS, restrictedLIS_eq_restrictedTupleLIS,
    restrictedLIS_eq_restrictedTupleLIS]
  exact restrictedTupleLIS_union_le _ S T

private lemma restrictedLIS_le_lis {n : ℕ} (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    restrictedLIS σ S ≤ σ.lis := by
  rw [restrictedLIS_eq_restrictedTupleLIS, ← seqLIS_finCast σ]
  simpa using sum_restrictedTupleLIS_le_seqLIS (fun i : Fin n ↦ (σ i : ℝ))
    ({0} : Finset ℕ) (fun _ ↦ S) (by simp) (by simp)

private lemma lis_le_restrictedLIS_add {n : ℕ} (σ : Equiv.Perm (Fin n)) {S T : Finset (Fin n)}
    (hcov : ∀ i : Fin n, i ∈ S ∨ i ∈ T) :
    σ.lis ≤ restrictedLIS σ S + restrictedLIS σ T := by
  rw [← seqLIS_finCast σ, restrictedLIS_eq_restrictedTupleLIS, restrictedLIS_eq_restrictedTupleLIS]
  have h := seqLIS_le_sum_restrictedTupleLIS (fun i : Fin n ↦ (σ i : ℝ))
    ({false, true} : Finset Bool) (fun b ↦ if b then T else S) fun i ↦ by
      rcases hcov i with hS | hT
      · exact ⟨false, by simp, by simpa using hS⟩
      · exact ⟨true, by simp, by simpa using hT⟩
  simpa [add_comm] using h

private lemma abs_sub_restrictedLIS_le_of_eq_sdiff {n : ℕ} {τ σ : Equiv.Perm (Fin n)}
    {P I : Finset (Fin n)} (heq : subPerm τ (P \ I) = subPerm σ (P \ I)) :
    |(restrictedLIS τ P : ℝ) - (restrictedLIS σ P : ℝ)| ≤
      (restrictedLIS τ I : ℝ) + (restrictedLIS σ I : ℝ) := by
  classical
  have hsub : P ⊆ (P \ I) ∪ I := fun i hi ↦
    if hI : i ∈ I then Finset.mem_union_right _ hI
    else Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi, hI⟩)
  have hbound : ∀ (a b : Equiv.Perm (Fin n)), subPerm a (P \ I) = subPerm b (P \ I) →
      (restrictedLIS a P : ℝ) ≤ (restrictedLIS b P : ℝ) + (restrictedLIS a I : ℝ) := by
    intro a b hab
    have hnat : restrictedLIS a P ≤ restrictedLIS b P + restrictedLIS a I :=
      ((restrictedLIS_mono a hsub).trans (restrictedLIS_union_le a _ _)).trans <| by
        rw [show restrictedLIS a (P \ I) = restrictedLIS b (P \ I) by
          simp only [restrictedLIS_def, hab]]
        exact Nat.add_le_add_right (restrictedLIS_mono b Finset.sdiff_subset) _
    exact_mod_cast hnat
  have h1 := hbound τ σ heq
  have h2 := hbound σ τ heq.symm
  rw [abs_le]
  exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) (restrictedLIS τ I)],
    by linarith [Nat.cast_nonneg (α := ℝ) (restrictedLIS σ I)]⟩

private lemma mem_prefixSet_iff_le {n : ℕ} {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (i : Fin n) :
    i ∈ prefixSet n ε ↔ ((i : ℕ) + 1 : ℝ) ≤ (1 - ε) * (n : ℝ) := by
  have hnn : 0 ≤ (1 - ε) * (n : ℝ) := mul_nonneg (by linarith [hε.2]) (Nat.cast_nonneg n)
  simp only [prefixSet_def, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [show i.val < ⌊(1 - ε) * (n : ℝ)⌋₊ ↔ i.val + 1 ≤ ⌊(1 - ε) * (n : ℝ)⌋₊ by omega,
    Nat.le_floor_iff hnn, Nat.cast_add, Nat.cast_one]

private lemma swRectSet_subset_prefixSet {n : ℕ} (σ : Equiv.Perm (Fin n))
    {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (β : ℝ) :
    swRectSet σ (1 - ε) β ⊆ prefixSet n ε := fun i hi ↦
  (mem_prefixSet_iff_le hε i).mpr (mem_swRectSet_iff.mp hi).1

private lemma prefixSet_subset_swRect_union_nwBand {n : ℕ} (σ : Equiv.Perm (Fin n))
    {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (β : ℝ) :
    prefixSet n ε ⊆ swRectSet σ (1 - ε) β ∪ nwBandSet σ (1 - ε) β := by
  classical
  intro i hi
  have hx := (mem_prefixSet_iff_le hε i).mp hi
  rcases le_total (((σ i : ℕ) : ℝ) + 1) (β * (n : ℝ)) with hy | hy
  · exact Finset.mem_union_left _ (mem_swRectSet_iff.mpr ⟨hx, hy⟩)
  · refine Finset.mem_union_right _ ?_
    rw [nwBandSet_def]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx, hy⟩

private lemma prefixSet_or_tailSet {n : ℕ} (ε : ℝ) (i : Fin n) :
    i ∈ prefixSet n ε ∨ i ∈ tailSet n ε := by
  rw [prefixSet_def, mem_tailSet_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  omega

private lemma markov_measureReal_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : Ω → ℝ} (hg_int : Integrable g P) (hg_nn : 0 ≤ᵐ[P] g)
    {c : ℝ} (hc : 0 < c) :
    P.real {ω | c ≤ g ω} ≤ (∫ ω, g ω ∂P) / c :=
  (le_div_iff₀ hc).mpr (mul_comm _ c ▸ mul_meas_ge_le_integral_of_nonneg hg_nn hg_int c)

private lemma tendsto_zero_of_nonneg_of_forall_pos {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n)
    (h : ∀ γ : ℝ, 0 < γ → ∀ᶠ n : ℕ in atTop, u n < γ) :
    Tendsto u atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro γ hγ
  filter_upwards [h γ hγ] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu n)]
  exact hn

private lemma tendsto_coupling_error_zero :
    Tendsto (fun n : ℕ ↦
        (n : ℝ) ^ (1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 4 : ℝ) / Real.sqrt (n : ℝ))
      atTop (𝓝 0) := by
  have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 8 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp tendsto_natCast_atTop_atTop
  have hdom : Tendsto (fun n : ℕ ↦ (6 : ℝ) ^ (3 / 4 : ℝ) / (n : ℝ) ^ (1 / 8 : ℝ))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hpow
  refine squeeze_zero' ?_ ?_ hdom
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    positivity
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hlog_le : Real.log (n : ℝ) ≤ 6 * (n : ℝ) ^ (1 / 6 : ℝ) := by
      have hy_pos : 0 < (n : ℝ) ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hn_pos _
      have h1 := Real.log_le_sub_one_of_pos hy_pos
      rw [Real.log_rpow hn_pos] at h1
      linarith
    have hlog_pow : (Real.log (n : ℝ)) ^ (3 / 4 : ℝ) ≤
        (6 : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) := by
      calc (Real.log (n : ℝ)) ^ (3 / 4 : ℝ)
          ≤ (6 * (n : ℝ) ^ (1 / 6 : ℝ)) ^ (3 / 4 : ℝ) :=
            Real.rpow_le_rpow hlog_nn hlog_le (by norm_num)
        _ = (6 : ℝ) ^ (3 / 4 : ℝ) * ((n : ℝ) ^ (1 / 6 : ℝ)) ^ (3 / 4 : ℝ) :=
            Real.mul_rpow (by norm_num) (Real.rpow_nonneg hn_pos.le _)
        _ = (6 : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ) := by
            rw [← Real.rpow_mul hn_pos.le]; norm_num
    have hsqrt_eq : Real.sqrt (n : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
    have hnum_le : (n : ℝ) ^ (1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 4 : ℝ) ≤
        (6 : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (3 / 8 : ℝ) := by
      calc (n : ℝ) ^ (1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 4 : ℝ)
          ≤ (n : ℝ) ^ (1 / 4 : ℝ) * ((6 : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_pow (Real.rpow_nonneg hn_pos.le _)
        _ = (6 : ℝ) ^ (3 / 4 : ℝ) * ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ)) := by ring
        _ = (6 : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (3 / 8 : ℝ) := by
            rw [← Real.rpow_add hn_pos]; norm_num
    have hpow_eq : (n : ℝ) ^ (3 / 8 : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ) =
        ((n : ℝ) ^ (1 / 8 : ℝ))⁻¹ := by
      rw [← Real.rpow_sub hn_pos, ← Real.rpow_neg hn_pos.le]; norm_num
    calc (n : ℝ) ^ (1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 4 : ℝ) / Real.sqrt (n : ℝ)
        ≤ (6 : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (3 / 8 : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ) := by
          rw [hsqrt_eq]; exact div_le_div_of_nonneg_right hnum_le (Real.rpow_nonneg hn_pos.le _)
      _ = (6 : ℝ) ^ (3 / 4 : ℝ) * ((n : ℝ) ^ (3 / 8 : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) :=
          mul_div_assoc _ _ _
      _ = (6 : ℝ) ^ (3 / 4 : ℝ) / (n : ℝ) ^ (1 / 8 : ℝ) := by rw [hpow_eq, ← div_eq_mul_inv]

private lemma tendstoInProbConst_div_two {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → ℝ} {L : ℝ}
    (h : TendstoInProbConst P X (2 * L)) :
    TendstoInProbConst P (fun n ω ↦ X n ω / 2) L := by
  intro δ hδ
  have heq : ∀ n, {ω : Ω n | δ ≤ |X n ω / 2 - L|} = {ω : Ω n | 2 * δ ≤ |X n ω - 2 * L|} := by
    intro n; ext ω; simp only [mem_ofPred_eq]
    have h1 : |X n ω / 2 - L| = |X n ω - 2 * L| / 2 := by
      rw [show X n ω / 2 - L = (X n ω - 2 * L) / 2 by ring, abs_div, abs_two]
    rw [h1, le_div_iff₀ zero_lt_two, mul_comm]
  simp_rw [heq]
  exact h (2 * δ) (by linarith)

private lemma tendstoInProbConst_mul_two {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → ℝ} {L : ℝ}
    (h : TendstoInProbConst P X L) :
    TendstoInProbConst P (fun n ω ↦ 2 * X n ω) (2 * L) := by
  intro δ hδ
  have heq : ∀ n, {ω : Ω n | δ ≤ |2 * X n ω - 2 * L|} = {ω : Ω n | δ / 2 ≤ |X n ω - L|} := by
    intro n; ext ω; simp only [mem_ofPred_eq]
    rw [← mul_sub, abs_mul, abs_two, div_le_iff₀' zero_lt_two]
  simp_rw [heq]
  exact h (δ / 2) (half_pos hδ)

private lemma continuousOn_luceDensity_Ioo_prod {f : ℝ → ℝ}
    (hρ_reg : ∀ γ ∈ Ioo (0 : ℝ) 1,
      ContDiffOn ℝ 1 (luceDensity f) (Icc 0 γ ×ˢ Icc 0 γ) ∧
        ∃ c > 0, ∀ p ∈ Icc 0 γ ×ˢ Icc 0 γ, c ≤ luceDensity f p) :
    ContinuousOn (luceDensity f) (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
  intro p hp
  let γ : ℝ := (max p.1 p.2 + 1) / 2
  have hmax_pos : 0 < max p.1 p.2 := lt_of_lt_of_le hp.1.1 (le_max_left p.1 p.2)
  have hmax_lt : max p.1 p.2 < 1 := max_lt hp.1.2 hp.2.2
  have hγ : γ ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp only [γ]; linarith, by dsimp only [γ]; linarith⟩
  have hp_in : p ∈ Ioo (0 : ℝ) γ ×ˢ Ioo (0 : ℝ) γ :=
    ⟨⟨hp.1.1, by dsimp only [γ]; linarith [le_max_left p.1 p.2]⟩,
     ⟨hp.2.1, by dsimp only [γ]; linarith [le_max_right p.1 p.2]⟩⟩
  have hsub : Ioo (0 : ℝ) γ ×ˢ Ioo (0 : ℝ) γ ⊆ Icc (0 : ℝ) γ ×ˢ Icc (0 : ℝ) γ :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hcont_at : ContinuousAt (luceDensity f) p :=
    ((hρ_reg γ hγ).1.continuousOn.mono hsub).continuousAt
      ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp_in)
  exact hcont_at.continuousWithinAt

/-! ### Section 4: Normalized Core Proof of Theorem 3.13 -/

private lemma coupling_prefix_diff_tendsto_zero {f : ℝ → ℝ}
    (hf_c1 : ContDiffOn ℝ 1 f (Ico (0 : ℝ) 1))
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t)
    (hf_le : ∀ t ∈ Ico (0 : ℝ) 1, f t ≤ 1)
    {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 2)) :
    ∃ (Ω : ℕ → Type) (ms : ∀ n, MeasurableSpace (Ω n))
      (P : ∀ n, @Measure (Ω n) (ms n)) (_ : ∀ n, @IsProbabilityMeasure (Ω n) (ms n) (P n))
      (τ σ : ∀ n, Ω n → Equiv.Perm (Fin n)),
      (∀ n, @Measurable _ _ (ms n) ⊤ (τ n)) ∧
      (∀ n, @Measurable _ _ (ms n) ⊤ (σ n)) ∧
      (∀ n, @Measure.map _ _ (ms n) ⊤ (τ n) (P n) = luceMeasure (canonicalWeights f n)) ∧
      (∀ n, @Measure.map _ _ (ms n) ⊤ (σ n) (P n) =
        @unitSquareSamplePerm n (lucePermutonMeasure f) ⊤) ∧
      Tendsto (fun n : ℕ ↦
        (let _ := ms n
         ∫ ω, |(restrictedLIS (τ n ω) (prefixSet n ε) : ℝ) -
           (restrictedLIS (σ n ω) (prefixSet n ε) : ℝ)| / Real.sqrt (n : ℝ) ∂(P n)))
        atTop (𝓝 0) ∧
      (∀ δ : ℝ, 0 < δ → Tendsto (fun n : ℕ ↦
        (@Measure.real _ (ms n) (P n))
          {ω | δ ≤ |(restrictedLIS (τ n ω) (prefixSet n ε) : ℝ) -
            (restrictedLIS (σ n ω) (prefixSet n ε) : ℝ)| / Real.sqrt (n : ℝ)})
        atTop (𝓝 0)) := by
  obtain ⟨Ω, ms, P, hP, τ, σ, Iun, hτm, hσm, hIm, hmτ, hmσ, _, hmatch, _, ⟨C, hC_pos, hbd⟩⟩ :=
    coupling_discrete_and_continuous hf_c1 hf_pos hf_le ⟨hε.1, hε.2.trans (by norm_num)⟩
  let D : ∀ n, Ω n → ℝ := fun n ω ↦
    |(restrictedLIS (τ n ω) (prefixSet n ε) : ℝ) -
      (restrictedLIS (σ n ω) (prefixSet n ε) : ℝ)| / Real.sqrt (n : ℝ)
  have hD_int : ∀ n, (let _ := ms n; Integrable (D n) (P n)) := fun n ↦ by
    let _ := ms n
    have _ := hP n
    have hm_diff : Measurable (D n) := by
      let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
      have h1 : Measurable (fun ω : Ω n ↦ (restrictedLIS (τ n ω) (prefixSet n ε) : ℝ)) :=
        (measurable_from_top (f := fun π : Equiv.Perm (Fin n) ↦
          (restrictedLIS π (prefixSet n ε) : ℝ))).comp (hτm n)
      have h2 : Measurable (fun ω : Ω n ↦ (restrictedLIS (σ n ω) (prefixSet n ε) : ℝ)) :=
        (measurable_from_top (f := fun π : Equiv.Perm (Fin n) ↦
          (restrictedLIS π (prefixSet n ε) : ℝ))).comp (hσm n)
      exact (continuous_abs.measurable.comp (h1.sub h2)).div_const _
    refine (integrable_const ((n : ℝ) / Real.sqrt (n : ℝ))).mono' hm_diff.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    have hnn : 0 ≤ D n ω := div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
    rw [Real.norm_of_nonneg hnn]
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have hle1 : (restrictedLIS (τ n ω) (prefixSet n ε) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (restrictedLIS_le_lis _ _).trans (Equiv.Perm.lis_le_card _)
    have hle2 : (restrictedLIS (σ n ω) (prefixSet n ε) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (restrictedLIS_le_lis _ _).trans (Equiv.Perm.lis_le_card _)
    rw [abs_le]
    exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) (restrictedLIS (τ n ω) (prefixSet n ε))],
      by linarith [Nat.cast_nonneg (α := ℝ) (restrictedLIS (σ n ω) (prefixSet n ε))]⟩
  have hE_tend : Tendsto (fun n : ℕ ↦ (let _ := ms n; ∫ ω, D n ω ∂(P n))) atTop (𝓝 0) := by
    have hdom : Tendsto (fun n : ℕ ↦ 2 * C * ((n : ℝ) ^ (1 / 4 : ℝ) *
        (Real.log (n : ℝ)) ^ (3 / 4 : ℝ) / Real.sqrt (n : ℝ))) atTop (𝓝 0) := by
      simpa using tendsto_coupling_error_zero.const_mul (2 * C)
    refine squeeze_zero' (Eventually.of_forall fun n ↦ by
      let _ := ms n
      exact integral_nonneg fun ω ↦ div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) ?_ hdom
    filter_upwards [eventually_ge_atTop 2] with n hn2
    let _ := ms n
    have _ := hP n
    have hInt_I : ∀ (q : Ω n → Equiv.Perm (Fin n)), @Measurable _ _ (ms n) ⊤ q →
        Integrable (fun ω ↦ (restrictedLIS (q ω) (Iun n ω) : ℝ)) (P n) := fun q hq ↦ by
      have hm_nat : Measurable (fun ω : Ω n ↦ restrictedLIS (q ω) (Iun n ω)) := by
        refine measurable_to_countable' fun k ↦ ?_
        have hpre : (fun ω : Ω n ↦ restrictedLIS (q ω) (Iun n ω)) ⁻¹' {k} =
            ⋃ π : Equiv.Perm (Fin n), ⋃ S : Finset (Fin n),
              if restrictedLIS π S = k then q ⁻¹' {π} ∩ Iun n ⁻¹' {S} else ∅ := by
          ext ω
          simp only [mem_preimage, mem_singleton_iff, mem_iUnion]
          constructor
          · intro hk
            refine ⟨q ω, Iun n ω, ?_⟩
            simp [hk]
          · rintro ⟨π, S, hmem⟩
            split_ifs at hmem with hk
            · rw [hmem.1, hmem.2, hk]
            · exact False.elim hmem
        rw [hpre]
        refine MeasurableSet.iUnion fun π ↦ MeasurableSet.iUnion fun S ↦ ?_
        split_ifs
        · exact (@hq {π} trivial).inter (@hIm n {S} trivial)
        · exact MeasurableSet.empty
      have hm : Measurable (fun ω : Ω n ↦ (restrictedLIS (q ω) (Iun n ω) : ℝ)) :=
        measurable_from_top.comp hm_nat
      refine (integrable_const (n : ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (restrictedLIS_le_lis _ _).trans (Equiv.Perm.lis_le_card _)
    have hIτ := hInt_I (τ n) (hτm n)
    have hIσ := hInt_I (σ n) (hσm n)
    have hae : ∀ᵐ ω ∂(P n), D n ω ≤
        ((restrictedLIS (τ n ω) (Iun n ω) : ℝ) + (restrictedLIS (σ n ω) (Iun n ω) : ℝ)) /
          Real.sqrt (n : ℝ) := by
      filter_upwards [hmatch n] with ω hω
      exact div_le_div_of_nonneg_right
        (abs_sub_restrictedLIS_le_of_eq_sdiff hω) (Real.sqrt_nonneg _)
    have h1 : ∫ ω, D n ω ∂(P n) ≤
        ((∫ ω, (restrictedLIS (τ n ω) (Iun n ω) : ℝ) ∂(P n)) +
          (∫ ω, (restrictedLIS (σ n ω) (Iun n ω) : ℝ) ∂(P n))) / Real.sqrt (n : ℝ) := by
      calc ∫ ω, D n ω ∂(P n)
          ≤ ∫ ω, ((restrictedLIS (τ n ω) (Iun n ω) : ℝ) +
              (restrictedLIS (σ n ω) (Iun n ω) : ℝ)) / Real.sqrt (n : ℝ) ∂(P n) :=
            integral_mono_ae (hD_int n) ((hIτ.add hIσ).div_const _) hae
        _ = (∫ ω, ((restrictedLIS (τ n ω) (Iun n ω) : ℝ) +
              (restrictedLIS (σ n ω) (Iun n ω) : ℝ)) ∂(P n)) / Real.sqrt (n : ℝ) :=
            integral_div _ _
        _ = ((∫ ω, (restrictedLIS (τ n ω) (Iun n ω) : ℝ) ∂(P n)) +
              (∫ ω, (restrictedLIS (σ n ω) (Iun n ω) : ℝ) ∂(P n))) / Real.sqrt (n : ℝ) := by
            rw [integral_add hIτ hIσ]
    have hmax := hbd n hn2
    have hsum_le : (∫ ω, (restrictedLIS (τ n ω) (Iun n ω) : ℝ) ∂(P n)) +
        (∫ ω, (restrictedLIS (σ n ω) (Iun n ω) : ℝ) ∂(P n)) ≤
        2 * (C * (n : ℝ) ^ (1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 4 : ℝ)) := by
      linarith [le_max_left (∫ ω, (restrictedLIS (τ n ω) (Iun n ω) : ℝ) ∂(P n))
          (∫ ω, (restrictedLIS (σ n ω) (Iun n ω) : ℝ) ∂(P n)),
        le_max_right (∫ ω, (restrictedLIS (τ n ω) (Iun n ω) : ℝ) ∂(P n))
          (∫ ω, (restrictedLIS (σ n ω) (Iun n ω) : ℝ) ∂(P n))]
    refine h1.trans ((div_le_div_of_nonneg_right hsum_le (Real.sqrt_nonneg _)).trans_eq ?_)
    ring
  refine ⟨Ω, ms, P, hP, τ, σ, hτm, hσm, hmτ, hmσ, hE_tend, fun δ hδ ↦ ?_⟩
  refine squeeze_zero (fun n ↦ @measureReal_nonneg _ (ms n) (P n) _) (fun n ↦ ?_)
    (by simpa using hE_tend.div_const δ)
  let _ := ms n
  have _ := hP n
  exact markov_measureReal_le (hD_int n)
    (ae_of_all _ fun ω ↦ div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) hδ

private lemma lis_div_sqrt_le_sw_nw_tail {n : ℕ} (σ : Equiv.Perm (Fin n))
    {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (β : ℝ) :
    (σ.lis : ℝ) / Real.sqrt (n : ℝ) ≤
      (restrictedLIS σ (swRectSet σ (1 - ε) β) : ℝ) / Real.sqrt (n : ℝ) +
      (restrictedLIS σ (nwBandSet σ (1 - ε) β) : ℝ) / Real.sqrt (n : ℝ) +
      (restrictedLIS σ (tailSet n ε) : ℝ) / Real.sqrt (n : ℝ) := by
  have h1 : σ.lis ≤ restrictedLIS σ (prefixSet n ε) + restrictedLIS σ (tailSet n ε) :=
    lis_le_restrictedLIS_add σ (prefixSet_or_tailSet ε)
  have h2 : restrictedLIS σ (prefixSet n ε) ≤
      restrictedLIS σ (swRectSet σ (1 - ε) β) + restrictedLIS σ (nwBandSet σ (1 - ε) β) :=
    (restrictedLIS_mono σ (prefixSet_subset_swRect_union_nwBand σ hε β)).trans
      (restrictedLIS_union_le σ _ _)
  have hdecomp : (σ.lis : ℝ) ≤ (restrictedLIS σ (swRectSet σ (1 - ε) β) : ℝ) +
      (restrictedLIS σ (nwBandSet σ (1 - ε) β) : ℝ) + (restrictedLIS σ (tailSet n ε) : ℝ) := by
    exact_mod_cast (by omega : σ.lis ≤ _)
  exact (div_le_div_of_nonneg_right hdecomp (Real.sqrt_nonneg (n : ℝ))).trans_eq
    (by rw [add_div, add_div])

private lemma isProb_lucePermutonSample {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t) (n : ℕ) :
    @IsProbabilityMeasure (Equiv.Perm (Fin n)) ⊤
      (@unitSquareSamplePerm n (lucePermutonMeasure f) ⊤) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  have _ : IsProbabilityMeasure (lucePermutonMeasure f) :=
    (isPermuton_lucePermutonMeasure hf_meas hf_pos).isProbabilityMeasure
  infer_instance

private lemma isProb_canonicalLuce {f : ℝ → ℝ} (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t) (n : ℕ) :
    @IsProbabilityMeasure (Equiv.Perm (Fin n)) ⊤ (luceMeasure (canonicalWeights f n)) :=
  isProbabilityMeasure_luceMeasure fun i ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by
      rintro rfl; exact Fin.elim0 i))
    rw [canonicalWeights_apply]
    exact hf_pos _ ⟨div_nonneg (Nat.cast_nonneg _) hn_pos.le,
      (div_lt_one hn_pos).mpr (by exact_mod_cast i.isLt)⟩

private lemma isFinite_lucePermutonSample {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t) (n : ℕ) :
    @IsFiniteMeasure (Equiv.Perm (Fin n)) ⊤ (@unitSquareSamplePerm n (lucePermutonMeasure f) ⊤) :=
  by have _ := isProb_lucePermutonSample hf_meas hf_pos n; infer_instance

private lemma isFinite_canonicalLuce {f : ℝ → ℝ} (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t) (n : ℕ) :
    @IsFiniteMeasure (Equiv.Perm (Fin n)) ⊤ (luceMeasure (canonicalWeights f n)) :=
  by have _ := isProb_canonicalLuce hf_pos n; infer_instance

private lemma exists_good_low_ab (K : ℝ → ℝ → ℝ) {Kstar δ : ℝ} (hδ : 0 < δ)
    (hK_tend : Tendsto (fun p : ℝ × ℝ ↦ K p.1 p.2)
      (𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ)) (𝓝 Kstar)) :
    ∃ ε ∈ Ioo (0 : ℝ) (1 / 2), ∃ β ∈ Ioo (1 - ε) 1, 2 * Kstar - δ < 2 * K (1 - ε) β := by
  have hmem : {p : ℝ × ℝ | Kstar - δ / 2 < K p.1 p.2} ∈ 𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ) :=
    (tendsto_order.mp hK_tend).1 (Kstar - δ / 2) (by linarith)
  rw [mem_prod_iff] at hmem
  obtain ⟨U, hU, V, hV, hUV⟩ := hmem
  obtain ⟨α, hαU, hαIoo⟩ := Filter.nonempty_of_mem (Filter.inter_mem hU
    (Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1)))
  obtain ⟨β, hβV, hβIoo⟩ := Filter.nonempty_of_mem (Filter.inter_mem hV (Ioo_mem_nhdsLT hαIoo.2))
  have hK_gt : Kstar - δ / 2 < K α β := hUV (show (α, β) ∈ U ×ˢ V from ⟨hαU, hβV⟩)
  refine ⟨1 - α, ⟨by linarith [hαIoo.2], by linarith [hαIoo.1]⟩, β, ?_, ?_⟩
  · simpa [sub_sub_cancel] using hβIoo
  · simpa [sub_sub_cancel] using (by linarith : 2 * Kstar - δ < 2 * K α β)

private lemma exists_eps_beta_nw {η : ℝ → ℝ → ℝ} {T : ℝ → ℝ} {b1 b2 : ℝ}
    (hη_tend : ∀ α ∈ Ioo (0 : ℝ) 1, Tendsto (fun β ↦ η α β) (𝓝[<] 1) (𝓝 0))
    (hT_tend : Tendsto T (𝓝[>] (0 : ℝ)) (𝓝 0)) (hb1 : 0 < b1) (hb2 : 0 < b2) :
    ∃ ε ∈ Ioo (0 : ℝ) (1 / 2), ε < b1 ∧ T ε < b2 ∧
      ∃ β ∈ Ioo (1 - ε) 1, η (1 - ε) β ≤ ε := by
  obtain ⟨ε, hεm, hT_lt⟩ := Filter.nonempty_of_mem (Filter.inter_mem
    (Ioo_mem_nhdsGT (lt_min (by norm_num : (0 : ℝ) < 1 / 2) hb1))
    ((tendsto_order.mp hT_tend).2 b2 hb2))
  have hε : ε ∈ Ioo (0 : ℝ) (1 / 2) := ⟨hεm.1, hεm.2.trans_le (min_le_left _ _)⟩
  have hα : 1 - ε ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hε.2], by linarith [hε.1]⟩
  obtain ⟨β, hβ, hη⟩ := Filter.nonempty_of_mem (Filter.inter_mem
    (Ioo_mem_nhdsLT hα.2) ((tendsto_order.mp (hη_tend _ hα)).2 ε hε.1))
  exact ⟨ε, hε, hεm.2.trans_le (min_le_right _ _), hT_lt, β, hβ, hη.le⟩

private lemma continuous_expectedLIS_div_sqrt_le {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t)
    (hf_le : ∀ t ∈ Ico (0 : ℝ) 1, f t ≤ 1)
    (hsumm : Summable (fun k : ℕ ↦ Real.sqrt (levelMeasure f k))) {n : ℕ} (hn : 1 ≤ n) :
    (let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
     ∫ σ, (σ.lis : ℝ) / Real.sqrt (n : ℝ)
       ∂(@unitSquareSamplePerm n (lucePermutonMeasure f) ⊤)) ≤
      2 * Real.exp (3 / 2 : ℝ) * ∑' k : ℕ, Real.sqrt (levelMeasure f k) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hpsi_le : psiFn f n ≤ Real.sqrt (n : ℝ) * ∑' k : ℕ, Real.sqrt (levelMeasure f k) := by
    rw [psiFn_def, ← tsum_mul_left]
    have hsumm_min : Summable (fun k : ℕ ↦
        min ((n : ℝ) * levelMeasure f k) (Real.sqrt ((n : ℝ) * levelMeasure f k))) :=
      Summable.of_nonneg_of_le (fun k ↦ le_min
        (mul_nonneg hn_pos.le (levelMeasure_nonneg f k)) (Real.sqrt_nonneg _))
        (fun k ↦ (min_le_right _ _).trans_eq (Real.sqrt_mul hn_pos.le _))
        (hsumm.mul_left (Real.sqrt (n : ℝ)))
    exact hsumm_min.tsum_le_tsum
      (fun k ↦ (min_le_right _ _).trans_eq (Real.sqrt_mul hn_pos.le _))
      (hsumm.mul_left (Real.sqrt (n : ℝ)))
  rw [integral_div, div_le_iff₀ hsq_pos]
  calc (∫ σ, (σ.lis : ℝ) ∂(@unitSquareSamplePerm n (lucePermutonMeasure f) ⊤))
      ≤ 2 * Real.exp (3 / 2 : ℝ) * psiFn f n :=
        continuous_luce_expectedLIS_le_psiFn hf_meas hf_pos hf_le n
    _ ≤ 2 * Real.exp (3 / 2 : ℝ) *
          (Real.sqrt (n : ℝ) * ∑' k : ℕ, Real.sqrt (levelMeasure f k)) :=
        mul_le_mul_of_nonneg_left hpsi_le (by positivity)
    _ = (2 * Real.exp (3 / 2 : ℝ) * ∑' k : ℕ, Real.sqrt (levelMeasure f k)) *
          Real.sqrt (n : ℝ) := by ring

private lemma isBoundedUnder_restrictedLIS_sample {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t)
    (hf_le : ∀ t ∈ Ico (0 : ℝ) 1, f t ≤ 1)
    (hsumm : Summable (fun k : ℕ ↦ Real.sqrt (levelMeasure f k)))
    (S : ∀ n, Equiv.Perm (Fin n) → Finset (Fin n)) :
    IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦
      (let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
       ∫ σ, (restrictedLIS σ (S n σ) : ℝ) / Real.sqrt (n : ℝ)
         ∂(@unitSquareSamplePerm n (lucePermutonMeasure f) ⊤))) := by
  refine isBoundedUnder_of_eventually_le
    (a := 2 * Real.exp (3 / 2 : ℝ) * ∑' k : ℕ, Real.sqrt (levelMeasure f k)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  have _ := isProb_lucePermutonSample hf_meas hf_pos n
  exact (integral_mono Integrable.of_finite Integrable.of_finite fun σ ↦
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (restrictedLIS_le_lis σ _))
      (Real.sqrt_nonneg _)).trans
    (continuous_expectedLIS_div_sqrt_le hf_meas hf_pos hf_le hsumm hn)

private lemma nw_exp_eventually_lt {f : ℝ → ℝ} {η : ℝ → ℝ → ℝ}
    (hf_meas : Measurable f) (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t)
    (hf_le : ∀ t ∈ Ico (0 : ℝ) 1, f t ≤ 1)
    (hsumm : Summable (fun k : ℕ ↦ Real.sqrt (levelMeasure f k)))
    (hη_bd : ∀ α ∈ Ioo (0 : ℝ) 1, ∀ β ∈ Ioo (0 : ℝ) 1,
      limsup (fun n : ℕ ↦ (let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
        ∫ σ, (restrictedLIS σ (nwBandSet σ α β) : ℝ) / Real.sqrt (n : ℝ)
          ∂(@unitSquareSamplePerm n (lucePermutonMeasure f) ⊤))) atTop ≤ η α β)
    {α β b : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1) (hb : η α β < b) :
    ∀ᶠ n : ℕ in atTop,
      (let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
       ∫ σ, (restrictedLIS σ (nwBandSet σ α β) : ℝ) / Real.sqrt (n : ℝ)
         ∂(@unitSquareSamplePerm n (lucePermutonMeasure f) ⊤)) < b :=
  eventually_lt_of_limsup_lt ((hη_bd α hα β hβ).trans_lt hb)
    (isBoundedUnder_restrictedLIS_sample hf_meas hf_pos hf_le hsumm (fun _ σ ↦ nwBandSet σ α β))

private lemma lln_variational_const_finite {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_c1 : ContDiffOn ℝ 1 f (Ico (0 : ℝ) 1))
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t) (hf_anti : AntitoneOn f (Ico (0 : ℝ) 1))
    (hf0 : f 0 = 1) (hsumm : Summable (fun k : ℕ ↦ Real.sqrt (levelMeasure f k))) :
    variationalConstENN (luceDensity f) 1 1 ≠ ⊤ ∧
    variationalConst f = (variationalConstENN (luceDensity f) 1 1).toReal ∧
    Tendsto (fun p : ℝ × ℝ ↦ (variationalConstENN (luceDensity f) p.1 p.2).toReal)
      (𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ)) (𝓝 (variationalConst f)) := by
  have hf_le : ∀ t ∈ Ico (0 : ℝ) 1, f t ≤ 1 := fun t ht ↦
    hf0 ▸ hf_anti (left_mem_Ico.mpr zero_lt_one) ht ht.1
  let μ : Permuton := ⟨lucePermutonMeasure f, isPermuton_lucePermutonMeasure hf_meas hf_pos⟩
  have hρ_reg : ∀ γ ∈ Ioo (0 : ℝ) 1,
      ContDiffOn ℝ 1 (luceDensity f) (Icc 0 γ ×ˢ Icc 0 γ) ∧
        ∃ c > 0, ∀ p ∈ Icc 0 γ ×ˢ Icc 0 γ, c ≤ luceDensity f p := fun _ hγ ↦
    luceDensity_contDiffOn_and_pos hf_c1 hf_pos hf_anti hγ
  obtain ⟨hlln_ab, hK_enn_tend, hK_real_tend⟩ :=
    lln_restricted_permuton_samples μ (luceDensity f)
      (lucePermutonMeasure_eq_withDensity hf_meas hf_pos) hρ_reg
  let Mσ : ℝ := 2 * Real.exp (3 / 2 : ℝ) * ∑' k : ℕ, Real.sqrt (levelMeasure f k)
  have hK_ab_le : ∀ α ∈ Ioo (0 : ℝ) 1, ∀ β ∈ Ioo (0 : ℝ) 1,
      (variationalConstENN (luceDensity f) α β).toReal ≤ Mσ / 2 := fun α hα β hβ ↦ by
    have h_ev : ∀ᶠ n : ℕ in atTop,
        (let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
         ∫ σ, (restrictedLIS σ (swRectSet σ α β) : ℝ) / Real.sqrt (n : ℝ)
           ∂(@unitSquareSamplePerm n (lucePermutonMeasure f) ⊤)) ≤ Mσ := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
      have _ := isProb_lucePermutonSample hf_meas hf_pos n
      exact (integral_mono Integrable.of_finite Integrable.of_finite fun σ ↦
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (restrictedLIS_le_lis σ _))
          (Real.sqrt_nonneg _)).trans
        (continuous_expectedLIS_div_sqrt_le hf_meas hf_pos hf_le hsumm hn)
    linarith [le_of_tendsto (hlln_ab α hα β hβ).2.2 h_ev]
  have hK_ne_top : variationalConstENN (luceDensity f) 1 1 ≠ ⊤ := by
    have h_ev : ∀ᶠ p : ℝ × ℝ in 𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ),
        ENNReal.ofReal (variationalConstENN (luceDensity f) p.1 p.2).toReal ≤
          ENNReal.ofReal (Mσ / 2) :=
      Filter.eventually_of_mem
        (prod_mem_prod (Ioo_mem_nhdsLT zero_lt_one) (Ioo_mem_nhdsLT zero_lt_one))
        fun p hp ↦ ENNReal.ofReal_le_ofReal (hK_ab_le p.1 hp.1 p.2 hp.2)
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_of_tendsto hK_enn_tend h_ev)
  have hKstar_eq : variationalConst f = (variationalConstENN (luceDensity f) 1 1).toReal := by
    rw [variationalConst_def]
    exact variationalConst_eq_toReal_of_continuousOn (continuousOn_luceDensity_Ioo_prod hρ_reg)
      hK_ne_top
  exact ⟨hK_ne_top, hKstar_eq, by simpa only [← hKstar_eq] using hK_real_tend hK_ne_top⟩

private lemma lln_continuous_model {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_c1 : ContDiffOn ℝ 1 f (Ico (0 : ℝ) 1))
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t) (hf_anti : AntitoneOn f (Ico (0 : ℝ) 1))
    (hf0 : f 0 = 1) (hsumm : Summable (fun k : ℕ ↦ Real.sqrt (levelMeasure f k)))
    (hK_ne_top : variationalConstENN (luceDensity f) 1 1 ≠ ⊤)
    (hKstar_eq : variationalConst f = (variationalConstENN (luceDensity f) 1 1).toReal)
    (hK_tend : Tendsto (fun p : ℝ × ℝ ↦ (variationalConstENN (luceDensity f) p.1 p.2).toReal)
      (𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ)) (𝓝 (variationalConst f))) :
    (@TendstoInProbConst (fun n ↦ Equiv.Perm (Fin n)) (fun _ ↦ ⊤)
      (fun n ↦ @unitSquareSamplePerm n (lucePermutonMeasure f) ⊤)
      (fun n σ ↦ (σ.lis : ℝ) / Real.sqrt (n : ℝ)) (2 * variationalConst f)) ∧
    Tendsto (fun n : ℕ ↦
      (let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
       ∫ σ, (σ.lis : ℝ) / Real.sqrt (n : ℝ)
         ∂(@unitSquareSamplePerm n (lucePermutonMeasure f) ⊤)))
      atTop (𝓝 (2 * variationalConst f)) := by
  have hf_le : ∀ t ∈ Ico (0 : ℝ) 1, f t ≤ 1 := fun t ht ↦
    hf0 ▸ hf_anti (left_mem_Ico.mpr zero_lt_one) ht ht.1
  let μ : Permuton := ⟨lucePermutonMeasure f, isPermuton_lucePermutonMeasure hf_meas hf_pos⟩
  let σM : ∀ n, @Measure (Equiv.Perm (Fin n)) ⊤ := fun n ↦
    @unitSquareSamplePerm n (lucePermutonMeasure f) ⊤
  let K : ℝ → ℝ → ℝ := fun α β ↦ (variationalConstENN (luceDensity f) α β).toReal
  let Kstar : ℝ := variationalConst f
  obtain ⟨hlln_ab, _, _⟩ := lln_restricted_permuton_samples μ (luceDensity f)
    (lucePermutonMeasure_eq_withDensity hf_meas hf_pos)
    (fun _ hγ ↦ luceDensity_contDiffOn_and_pos hf_c1 hf_pos hf_anti hγ)
  obtain ⟨η, _, hη_tend, hη_bd⟩ := bound_on_lis_northwest_band hf_c1.continuousOn hf_pos
  have hK_le : ∀ α ∈ Ioo (0 : ℝ) 1, ∀ β ∈ Ioo (0 : ℝ) 1, K α β ≤ Kstar := fun α hα β hβ ↦ by
    dsimp only [K, Kstar]; rw [hKstar_eq]
    exact ENNReal.toReal_mono hK_ne_top (variationalConstENN_le_one_one hα hβ)
  have htail2_zero : Tendsto (fun ε : ℝ ↦ 2 * Real.exp (3 / 2 : ℝ) * tailSqrtSum f (2 * ε))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hmul2 : Tendsto (fun ε : ℝ ↦ 2 * ε) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, eventually_of_mem self_mem_nhdsWithin fun _ hx ↦ mul_pos zero_lt_two hx⟩
      have h0 : Tendsto (fun ε : ℝ ↦ 2 * ε) (𝓝 (0 : ℝ)) (𝓝 (2 * 0)) := tendsto_id.const_mul 2
      simpa using h0.mono_left nhdsWithin_le_nhds
    simpa using ((tail_levelMeasure_sum_tendsto_zero hf_pos hf_anti hf0 hsumm).comp hmul2).const_mul
      (2 * Real.exp (3 / 2 : ℝ))
  have htail_ev : ∀ {ε b : ℝ}, ε ∈ Ioo (0 : ℝ) (1 / 2) →
      2 * Real.exp (3 / 2 : ℝ) * tailSqrtSum f (2 * ε) < b →
      ∀ᶠ n : ℕ in atTop,
        (let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
         ∫ σ, (restrictedLIS σ (tailSet n ε) : ℝ) / Real.sqrt (n : ℝ) ∂(σM n)) < b := by
    intro ε b hε hb
    have hlim := continuous_tail_lis_expectation_limsup_le hf_meas hf_pos hf_anti hf0 hsumm hε
    have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦
        (let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
         ∫ σ, (restrictedLIS σ (tailSet n ε) : ℝ) ∂(σM n)) / Real.sqrt (n : ℝ)) := by
      simpa only [integral_div] using isBoundedUnder_restrictedLIS_sample hf_meas hf_pos hf_le hsumm
        (fun n _ ↦ tailSet n ε)
    filter_upwards [eventually_lt_of_limsup_lt (hlim.trans_lt hb) hbdd] with n hn
    let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
    rwa [integral_div]
  constructor
  · rw [@tendstoInProbConst_iff _ (fun _ ↦ ⊤) σM (isFinite_lucePermutonSample hf_meas hf_pos)]
    constructor
    · intro δ hδ
      refine tendsto_zero_of_nonneg_of_forall_pos (fun _ ↦ @measureReal_nonneg _ ⊤ _ _)
        fun γ hγ ↦ ?_
      obtain ⟨ε, hε, hε_lt, htail_lt, β, hβ_gt, hη_le⟩ := exists_eps_beta_nw hη_tend htail2_zero
        (by positivity : 0 < δ / 4) (by positivity : 0 < (δ / 4) * (γ / 4))
      have hα : 1 - ε ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hε.2], by linarith [hε.1]⟩
      have hβ : β ∈ Ioo (0 : ℝ) 1 := ⟨hα.1.trans hβ_gt.1, hβ_gt.2⟩
      have hsw_ev : ∀ᶠ n : ℕ in atTop, (@Measure.real _ ⊤ (σM n))
          {σ | 2 * K (1 - ε) β + δ / 4 ≤
            (restrictedLIS σ (swRectSet σ (1 - ε) β) : ℝ) / Real.sqrt (n : ℝ)} < γ / 4 :=
        (tendsto_order.mp (((@tendstoInProbConst_iff _ (fun _ ↦ ⊤) σM
          (isFinite_lucePermutonSample hf_meas hf_pos)).mp
            (hlln_ab _ hα _ hβ).2.1).1 (δ / 4) (by positivity))).2 (γ / 4) (by positivity)
      have hnw_p_ev : ∀ᶠ n : ℕ in atTop, (@Measure.real _ ⊤ (σM n))
          {σ | η (1 - ε) β + δ / 4 ≤
            (restrictedLIS σ (nwBandSet σ (1 - ε) β) : ℝ) / Real.sqrt (n : ℝ)} < γ / 4 :=
        (tendsto_order.mp ((hη_bd _ hα _ hβ).1 (δ / 4) (by positivity))).2 (γ / 4) (by positivity)
      filter_upwards [hsw_ev, hnw_p_ev, htail_ev hε htail_lt] with n hsw hnw htl
      let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
      have _ := isProb_lucePermutonSample hf_meas hf_pos n
      have hK_le' := hK_le _ hα _ hβ
      have hsub : {σ : Equiv.Perm (Fin n) | 2 * Kstar + δ ≤ (σ.lis : ℝ) / Real.sqrt (n : ℝ)} ⊆
          ({σ | 2 * K (1 - ε) β + δ / 4 ≤
              (restrictedLIS σ (swRectSet σ (1 - ε) β) : ℝ) / Real.sqrt (n : ℝ)} ∪
            {σ | η (1 - ε) β + δ / 4 ≤
              (restrictedLIS σ (nwBandSet σ (1 - ε) β) : ℝ) / Real.sqrt (n : ℝ)}) ∪
          {σ | δ / 4 ≤ (restrictedLIS σ (tailSet n ε) : ℝ) / Real.sqrt (n : ℝ)} := by
        intro σ hσ; simp only [mem_ofPred_eq, mem_union] at hσ ⊢
        by_contra hnot; push Not at hnot
        linarith [lis_div_sqrt_le_sw_nw_tail σ ⟨hε.1, hε.2.trans (by norm_num)⟩ β]
      have hmk : (σM n).real
          {σ | δ / 4 ≤ (restrictedLIS σ (tailSet n ε) : ℝ) / Real.sqrt (n : ℝ)} ≤
          (∫ σ, (restrictedLIS σ (tailSet n ε) : ℝ) / Real.sqrt (n : ℝ) ∂(σM n)) / (δ / 4) :=
        markov_measureReal_le Integrable.of_finite
          (ae_of_all _ fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) (by positivity)
      have htl_div : (∫ σ, (restrictedLIS σ (tailSet n ε) : ℝ) / Real.sqrt (n : ℝ) ∂(σM n)) /
          (δ / 4) < γ / 4 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
      have h1 := (measureReal_mono (μ := σM n) hsub).trans (measureReal_union_le _ _)
      have h2 := measureReal_union_le (μ := σM n)
        {σ | 2 * K (1 - ε) β + δ / 4 ≤
          (restrictedLIS σ (swRectSet σ (1 - ε) β) : ℝ) / Real.sqrt (n : ℝ)}
        {σ | η (1 - ε) β + δ / 4 ≤
          (restrictedLIS σ (nwBandSet σ (1 - ε) β) : ℝ) / Real.sqrt (n : ℝ)}
      linarith
    · intro δ hδ
      obtain ⟨ε, hε, β, hβ_gt, hK_gt⟩ := exists_good_low_ab K (half_pos hδ) hK_tend
      have hα : 1 - ε ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hε.2], by linarith [hε.1]⟩
      have hβ : β ∈ Ioo (0 : ℝ) 1 := ⟨hα.1.trans hβ_gt.1, hβ_gt.2⟩
      have hsw_lo := ((@tendstoInProbConst_iff _ (fun _ ↦ ⊤) σM
        (isFinite_lucePermutonSample hf_meas hf_pos)).mp
          (hlln_ab _ hα _ hβ).2.1).2 (δ / 2) (half_pos hδ)
      refine squeeze_zero (fun _ ↦ @measureReal_nonneg _ ⊤ _ _) (fun n ↦ ?_) hsw_lo
      let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
      have _ := isProb_lucePermutonSample hf_meas hf_pos n
      refine measureReal_mono fun σ hσ ↦ ?_
      simp only [mem_ofPred_eq] at hσ ⊢
      have hle := div_le_div_of_nonneg_right
        (Nat.cast_le (α := ℝ).mpr (restrictedLIS_le_lis σ (swRectSet σ (1 - ε) β)))
        (Real.sqrt_nonneg (n : ℝ))
      linarith
  · rw [tendsto_order]
    refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · obtain ⟨ε, hε, β, hβ_gt, hK_gt⟩ := exists_good_low_ab K
        (by linarith : 0 < (2 * Kstar - a) / 2) hK_tend
      have hα : 1 - ε ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hε.2], by linarith [hε.1]⟩
      have hβ : β ∈ Ioo (0 : ℝ) 1 := ⟨hα.1.trans hβ_gt.1, hβ_gt.2⟩
      filter_upwards [(tendsto_order.mp (hlln_ab _ hα _ hβ).2.2).1 a (by linarith)] with n hn
      let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
      have _ := isProb_lucePermutonSample hf_meas hf_pos n
      exact hn.trans_le (integral_mono Integrable.of_finite Integrable.of_finite fun σ ↦
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (restrictedLIS_le_lis σ _))
          (Real.sqrt_nonneg _))
    · let δ : ℝ := b - 2 * Kstar
      have hδ : 0 < δ := sub_pos.mpr hb
      obtain ⟨ε, hε, hε_lt, htail_lt, β, hβ_gt, hη_le⟩ := exists_eps_beta_nw hη_tend htail2_zero
        (by positivity : 0 < δ / 4) (by positivity : 0 < δ / 4)
      have hα : 1 - ε ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hε.2], by linarith [hε.1]⟩
      have hβ : β ∈ Ioo (0 : ℝ) 1 := ⟨hα.1.trans hβ_gt.1, hβ_gt.2⟩
      have hsw_ev := (tendsto_order.mp (hlln_ab _ hα _ hβ).2.2).2 (2 * Kstar + δ / 4)
        (by linarith [hK_le _ hα _ hβ])
      filter_upwards [hsw_ev, nw_exp_eventually_lt hf_meas hf_pos hf_le hsumm
        (fun a ha b hb ↦ (hη_bd a ha b hb).2) hα hβ (hη_le.trans_lt hε_lt),
        htail_ev hε htail_lt] with n hsw hnw htl
      let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
      have _ := isProb_lucePermutonSample hf_meas hf_pos n
      have hmono : (∫ σ, (σ.lis : ℝ) / Real.sqrt (n : ℝ) ∂(σM n)) ≤
          (∫ σ, (restrictedLIS σ (swRectSet σ (1 - ε) β) : ℝ) / Real.sqrt (n : ℝ) ∂(σM n)) +
          (∫ σ, (restrictedLIS σ (nwBandSet σ (1 - ε) β) : ℝ) / Real.sqrt (n : ℝ) ∂(σM n)) +
          (∫ σ, (restrictedLIS σ (tailSet n ε) : ℝ) / Real.sqrt (n : ℝ) ∂(σM n)) := by
        rw [← integral_add Integrable.of_finite Integrable.of_finite,
          ← integral_add Integrable.of_finite Integrable.of_finite]
        exact integral_mono Integrable.of_finite Integrable.of_finite fun σ ↦
          lis_div_sqrt_le_sw_nw_tail σ ⟨hε.1, hε.2.trans (by norm_num)⟩ β
      dsimp only [δ] at hsw hnw htl; linarith

private lemma lln_discrete_model {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_c1 : ContDiffOn ℝ 1 f (Ico (0 : ℝ) 1))
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t) (hf_anti : AntitoneOn f (Ico (0 : ℝ) 1))
    (hf0 : f 0 = 1) (hf_conv : ConvexOn ℝ (Ico (0 : ℝ) 1) (fun t ↦ -Real.log (f t)))
    (hf_sqrt : AsympEq (fun n : {n : ℕ // 1 ≤ n} ↦ luceExpectedLIS (canonicalWeights f n.1))
      (fun n ↦ Real.sqrt (n.1 : ℝ)))
    (hsumm : Summable (fun k : ℕ ↦ Real.sqrt (levelMeasure f k)))
    (hK_ne_top : variationalConstENN (luceDensity f) 1 1 ≠ ⊤)
    (hKstar_eq : variationalConst f = (variationalConstENN (luceDensity f) 1 1).toReal)
    (hK_tend : Tendsto (fun p : ℝ × ℝ ↦ (variationalConstENN (luceDensity f) p.1 p.2).toReal)
      (𝓝[<] (1 : ℝ) ×ˢ 𝓝[<] (1 : ℝ)) (𝓝 (variationalConst f))) :
    (@TendstoInProbConst (fun n ↦ Equiv.Perm (Fin n)) (fun _ ↦ ⊤)
      (fun n ↦ luceMeasure (canonicalWeights f n))
      (fun n σ ↦ (σ.lis : ℝ) / Real.sqrt (n : ℝ)) (2 * variationalConst f)) ∧
    Tendsto (fun n : ℕ ↦ luceExpectedLIS (canonicalWeights f n) / Real.sqrt (n : ℝ))
      atTop (𝓝 (2 * variationalConst f)) := by
  have hf_le : ∀ t ∈ Ico (0 : ℝ) 1, f t ≤ 1 := fun t ht ↦
    hf0 ▸ hf_anti (left_mem_Ico.mpr zero_lt_one) ht ht.1
  let μ : Permuton := ⟨lucePermutonMeasure f, isPermuton_lucePermutonMeasure hf_meas hf_pos⟩
  let σM : ∀ n, @Measure (Equiv.Perm (Fin n)) ⊤ := fun n ↦
    @unitSquareSamplePerm n (lucePermutonMeasure f) ⊤
  let τM : ∀ n, @Measure (Equiv.Perm (Fin n)) ⊤ := fun n ↦ luceMeasure (canonicalWeights f n)
  let K : ℝ → ℝ → ℝ := fun α β ↦ (variationalConstENN (luceDensity f) α β).toReal
  let Kstar : ℝ := variationalConst f
  obtain ⟨Cτ, _, hCτ_bd⟩ := (asympEq_def ..).mp hf_sqrt
  obtain ⟨hlln_ab, _, _⟩ := lln_restricted_permuton_samples μ (luceDensity f)
    (lucePermutonMeasure_eq_withDensity hf_meas hf_pos)
    (fun _ hγ ↦ luceDensity_contDiffOn_and_pos hf_c1 hf_pos hf_anti hγ)
  obtain ⟨η, _, hη_tend, hη_bd⟩ := bound_on_lis_northwest_band hf_c1.continuousOn hf_pos
  have hK_le : ∀ α ∈ Ioo (0 : ℝ) 1, ∀ β ∈ Ioo (0 : ℝ) 1, K α β ≤ Kstar := fun α hα β hβ ↦ by
    dsimp only [K, Kstar]; rw [hKstar_eq]
    exact ENNReal.toReal_mono hK_ne_top (variationalConstENN_le_one_one hα hβ)
  have htail4_zero : Tendsto (fun ε : ℝ ↦ 4 * Real.exp (3 / 2 : ℝ) * tailSqrtSum f ε)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (tail_levelMeasure_sum_tendsto_zero hf_pos hf_anti hf0 hsumm).const_mul
      (4 * Real.exp (3 / 2 : ℝ))
  have hdisc_tail_ev : ∀ {ε b : ℝ}, ε ∈ Ioo (0 : ℝ) (1 / 2) →
      4 * Real.exp (3 / 2 : ℝ) * tailSqrtSum f ε < b →
      ∀ᶠ n : ℕ in atTop,
        (let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
         ∫ σ, (restrictedLIS σ (tailSet n ε) : ℝ) / Real.sqrt (n : ℝ) ∂(τM n)) < b := by
    intro ε b hε hb
    have hlim := discrete_tail_lis_expectation_limsup_le hf_pos hf_anti hf0 hf_conv hsumm
      ⟨hε.1, hε.2.trans (by norm_num)⟩
    have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦
        (let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
         ∫ σ, (restrictedLIS σ (tailSet n ε) : ℝ) ∂(τM n)) / Real.sqrt (n : ℝ)) := by
      refine isBoundedUnder_of_eventually_le (a := Cτ) ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
      have _ := isProb_canonicalLuce hf_pos n
      have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
      have h1 : (∫ σ, (restrictedLIS σ (tailSet n ε) : ℝ) ∂(τM n)) ≤
          luceExpectedLIS (canonicalWeights f n) := by
        rw [luceExpectedLIS_def]
        exact integral_mono Integrable.of_finite Integrable.of_finite fun σ ↦
          Nat.cast_le.mpr (restrictedLIS_le_lis σ _)
      exact (div_le_div_of_nonneg_right h1 hsq_pos.le).trans
        ((div_le_iff₀ hsq_pos).mpr (hCτ_bd ⟨n, hn⟩).2)
    filter_upwards [eventually_lt_of_limsup_lt (hlim.trans_lt hb) hbdd] with n hn
    let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
    rwa [integral_div]
  constructor
  · rw [@tendstoInProbConst_iff _ (fun _ ↦ ⊤) τM (isFinite_canonicalLuce hf_pos)]
    constructor
    · intro δ hδ
      refine tendsto_zero_of_nonneg_of_forall_pos (fun _ ↦ @measureReal_nonneg _ ⊤ _ _)
        fun γ hγ ↦ ?_
      obtain ⟨ε, hε, hε_lt, htail_lt, β, hβ_gt, hη_le⟩ := exists_eps_beta_nw hη_tend htail4_zero
        (by positivity : 0 < δ / 5) (by positivity : 0 < (δ / 5) * (γ / 5))
      have hα : 1 - ε ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hε.2], by linarith [hε.1]⟩
      have hβ : β ∈ Ioo (0 : ℝ) 1 := ⟨hα.1.trans hβ_gt.1, hβ_gt.2⟩
      obtain ⟨Ω, ms, P, hP, τ, σ, hτm, hσm, hmτ, hmσ, _, hD_prob⟩ :=
        coupling_prefix_diff_tendsto_zero hf_c1 hf_pos hf_le hε
      have hD_ev := (tendsto_order.mp (hD_prob (δ / 5) (by positivity))).2 (γ / 5) (by positivity)
      have hsw_ev : ∀ᶠ n : ℕ in atTop, (@Measure.real _ ⊤ (σM n))
          {π | 2 * K (1 - ε) β + δ / 5 ≤
            (restrictedLIS π (swRectSet π (1 - ε) β) : ℝ) / Real.sqrt (n : ℝ)} < γ / 5 :=
        (tendsto_order.mp (((@tendstoInProbConst_iff _ (fun _ ↦ ⊤) σM
          (isFinite_lucePermutonSample hf_meas hf_pos)).mp
            (hlln_ab _ hα _ hβ).2.1).1 (δ / 5) (by positivity))).2 (γ / 5) (by positivity)
      have hnw_p_ev : ∀ᶠ n : ℕ in atTop, (@Measure.real _ ⊤ (σM n))
          {π | η (1 - ε) β + δ / 5 ≤
            (restrictedLIS π (nwBandSet π (1 - ε) β) : ℝ) / Real.sqrt (n : ℝ)} < γ / 5 :=
        (tendsto_order.mp ((hη_bd _ hα _ hβ).1 (δ / 5) (by positivity))).2 (γ / 5) (by positivity)
      filter_upwards [hD_ev, hsw_ev, hnw_p_ev, hdisc_tail_ev hε htail_lt] with n hD hsw hnw htl
      let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
      have _ := isProb_canonicalLuce hf_pos n
      have _ := isProb_lucePermutonSample hf_meas hf_pos n
      have hK_le' := hK_le _ hα _ hβ
      have hsub1 : {π : Equiv.Perm (Fin n) | 2 * Kstar + δ ≤ (π.lis : ℝ) / Real.sqrt (n : ℝ)} ⊆
          {π | 2 * Kstar + 4 * δ / 5 ≤
            (restrictedLIS π (prefixSet n ε) : ℝ) / Real.sqrt (n : ℝ)} ∪
          {π | δ / 5 ≤ (restrictedLIS π (tailSet n ε) : ℝ) / Real.sqrt (n : ℝ)} := by
        intro π hπ; simp only [mem_ofPred_eq, mem_union] at hπ ⊢
        by_contra hnot; push Not at hnot
        have hdecomp : (π.lis : ℝ) ≤ (restrictedLIS π (prefixSet n ε) : ℝ) +
            (restrictedLIS π (tailSet n ε) : ℝ) := by
          exact_mod_cast lis_le_restrictedLIS_add π (prefixSet_or_tailSet ε)
        have hdiv := (div_le_div_of_nonneg_right hdecomp (Real.sqrt_nonneg (n : ℝ))).trans_eq
          (add_div _ _ _)
        linarith
      have htail_mk : (τM n).real
          {π | δ / 5 ≤ (restrictedLIS π (tailSet n ε) : ℝ) / Real.sqrt (n : ℝ)} < γ / 5 := by
        have hmk : (τM n).real
            {π | δ / 5 ≤ (restrictedLIS π (tailSet n ε) : ℝ) / Real.sqrt (n : ℝ)} ≤
            (∫ π, (restrictedLIS π (tailSet n ε) : ℝ) / Real.sqrt (n : ℝ) ∂(τM n)) / (δ / 5) :=
          markov_measureReal_le Integrable.of_finite
            (ae_of_all _ fun _ ↦ div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
            (by positivity)
        exact hmk.trans_lt ((div_lt_iff₀ (by positivity)).mpr (by linarith))
      have hpref_le : (τM n).real
          {π | 2 * Kstar + 4 * δ / 5 ≤
            (restrictedLIS π (prefixSet n ε) : ℝ) / Real.sqrt (n : ℝ)} ≤
          (@Measure.real _ (ms n) (P n))
            {ω | δ / 5 ≤ |(restrictedLIS (τ n ω) (prefixSet n ε) : ℝ) -
              (restrictedLIS (σ n ω) (prefixSet n ε) : ℝ)| / Real.sqrt (n : ℝ)} +
          (σM n).real
            {π | 2 * Kstar + 3 * δ / 5 ≤
              (restrictedLIS π (prefixSet n ε) : ℝ) / Real.sqrt (n : ℝ)} := by
        let _ := ms n; have _ := hP n
        dsimp only [τM, σM]
        rw [← hmτ n, ← hmσ n,
          map_measureReal_apply (hτm n) trivial, map_measureReal_apply (hσm n) trivial]
        refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
        intro ω hω; simp only [mem_preimage, mem_ofPred_eq, mem_union] at hω ⊢
        by_contra hnot; push Not at hnot
        have h1 : ((restrictedLIS (τ n ω) (prefixSet n ε) : ℝ) -
            (restrictedLIS (σ n ω) (prefixSet n ε) : ℝ)) / Real.sqrt (n : ℝ) ≤
            |(restrictedLIS (τ n ω) (prefixSet n ε) : ℝ) -
              (restrictedLIS (σ n ω) (prefixSet n ε) : ℝ)| / Real.sqrt (n : ℝ) :=
          div_le_div_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _)
        rw [sub_div] at h1; linarith
      have hσ_pref_sub : {π : Equiv.Perm (Fin n) | 2 * Kstar + 3 * δ / 5 ≤
            (restrictedLIS π (prefixSet n ε) : ℝ) / Real.sqrt (n : ℝ)} ⊆
          {π | 2 * K (1 - ε) β + δ / 5 ≤
            (restrictedLIS π (swRectSet π (1 - ε) β) : ℝ) / Real.sqrt (n : ℝ)} ∪
          {π | η (1 - ε) β + δ / 5 ≤
            (restrictedLIS π (nwBandSet π (1 - ε) β) : ℝ) / Real.sqrt (n : ℝ)} := by
        intro π hπ; simp only [mem_ofPred_eq, mem_union] at hπ ⊢
        by_contra hnot; push Not at hnot
        have hdecomp : (restrictedLIS π (prefixSet n ε) : ℝ) ≤
            (restrictedLIS π (swRectSet π (1 - ε) β) : ℝ) +
              (restrictedLIS π (nwBandSet π (1 - ε) β) : ℝ) := by
          exact_mod_cast (restrictedLIS_mono π (prefixSet_subset_swRect_union_nwBand π
            ⟨hε.1, hε.2.trans (by norm_num)⟩ β)).trans (restrictedLIS_union_le π _ _)
        have hdiv := (div_le_div_of_nonneg_right hdecomp (Real.sqrt_nonneg (n : ℝ))).trans_eq
          (add_div _ _ _)
        linarith
      have h1 := (measureReal_mono (μ := τM n) hsub1).trans (measureReal_union_le _ _)
      have h2 := (measureReal_mono (μ := σM n) hσ_pref_sub).trans (measureReal_union_le _ _)
      linarith
    · intro δ hδ
      obtain ⟨ε, hε, β, hβ_gt, hK_gt⟩ := exists_good_low_ab K (by positivity : 0 < δ / 4) hK_tend
      have hα : 1 - ε ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hε.2], by linarith [hε.1]⟩
      have hβ : β ∈ Ioo (0 : ℝ) 1 := ⟨hα.1.trans hβ_gt.1, hβ_gt.2⟩
      obtain ⟨Ω, ms, P, hP, τ, σ, hτm, hσm, hmτ, hmσ, _, hD_prob⟩ :=
        coupling_prefix_diff_tendsto_zero hf_c1 hf_pos hf_le hε
      have hsw_lo := ((@tendstoInProbConst_iff _ (fun _ ↦ ⊤) σM
        (isFinite_lucePermutonSample hf_meas hf_pos)).mp
          (hlln_ab _ hα _ hβ).2.1).2 (δ / 4) (by positivity)
      have hsum_tend : Tendsto (fun n : ℕ ↦
          (@Measure.real _ (ms n) (P n))
            {ω | δ / 2 ≤ |(restrictedLIS (τ n ω) (prefixSet n ε) : ℝ) -
              (restrictedLIS (σ n ω) (prefixSet n ε) : ℝ)| / Real.sqrt (n : ℝ)} +
          (@Measure.real _ ⊤ (σM n))
            {π | (restrictedLIS π (swRectSet π (1 - ε) β) : ℝ) / Real.sqrt (n : ℝ) ≤
              2 * K (1 - ε) β - δ / 4}) atTop (𝓝 0) := by
        simpa using (hD_prob (δ / 2) (half_pos hδ)).add hsw_lo
      refine squeeze_zero (fun _ ↦ @measureReal_nonneg _ ⊤ _ _) (fun n ↦ ?_) hsum_tend
      let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
      have _ := isProb_canonicalLuce hf_pos n
      have _ := isProb_lucePermutonSample hf_meas hf_pos n
      have hstep1 : (τM n).real {π | (π.lis : ℝ) / Real.sqrt (n : ℝ) ≤ 2 * Kstar - δ} ≤
          (τM n).real {π | (restrictedLIS π (prefixSet n ε) : ℝ) / Real.sqrt (n : ℝ) ≤
            2 * Kstar - δ} :=
        measureReal_mono fun π hπ ↦ by
          simp only [mem_ofPred_eq] at hπ ⊢
          exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (restrictedLIS_le_lis π _))
            (Real.sqrt_nonneg _)).trans hπ
      have hstep2 : (τM n).real {π | (restrictedLIS π (prefixSet n ε) : ℝ) / Real.sqrt (n : ℝ) ≤
            2 * Kstar - δ} ≤
          (@Measure.real _ (ms n) (P n))
            {ω | δ / 2 ≤ |(restrictedLIS (τ n ω) (prefixSet n ε) : ℝ) -
              (restrictedLIS (σ n ω) (prefixSet n ε) : ℝ)| / Real.sqrt (n : ℝ)} +
          (σM n).real {π | (restrictedLIS π (prefixSet n ε) : ℝ) / Real.sqrt (n : ℝ) ≤
            2 * Kstar - δ / 2} := by
        let _ := ms n; have _ := hP n
        dsimp only [τM, σM]
        rw [← hmτ n, ← hmσ n,
          map_measureReal_apply (hτm n) trivial, map_measureReal_apply (hσm n) trivial]
        refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
        intro ω hω; simp only [mem_preimage, mem_ofPred_eq, mem_union] at hω ⊢
        by_contra hnot; push Not at hnot
        have h1 : ((restrictedLIS (σ n ω) (prefixSet n ε) : ℝ) -
            (restrictedLIS (τ n ω) (prefixSet n ε) : ℝ)) / Real.sqrt (n : ℝ) ≤
            |(restrictedLIS (τ n ω) (prefixSet n ε) : ℝ) -
              (restrictedLIS (σ n ω) (prefixSet n ε) : ℝ)| / Real.sqrt (n : ℝ) :=
          div_le_div_of_nonneg_right ((neg_le_abs _).trans' (by linarith)) (Real.sqrt_nonneg _)
        rw [sub_div] at h1; linarith
      have hstep3 : (σM n).real {π | (restrictedLIS π (prefixSet n ε) : ℝ) / Real.sqrt (n : ℝ) ≤
            2 * Kstar - δ / 2} ≤
          (σM n).real {π | (restrictedLIS π (swRectSet π (1 - ε) β) : ℝ) / Real.sqrt (n : ℝ) ≤
            2 * K (1 - ε) β - δ / 4} :=
        measureReal_mono fun π hπ ↦ by
          simp only [mem_ofPred_eq] at hπ ⊢
          have hle := div_le_div_of_nonneg_right
            (Nat.cast_le (α := ℝ).mpr (restrictedLIS_mono π
              (swRectSet_subset_prefixSet π ⟨hε.1, hε.2.trans (by norm_num)⟩ β)))
            (Real.sqrt_nonneg (n : ℝ))
          linarith
      linarith
  · have hdiff_exp : ∀ {ε : ℝ}, ε ∈ Ioo (0 : ℝ) (1 / 2) →
        Tendsto (fun n : ℕ ↦
          |(let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
            ∫ π, (restrictedLIS π (prefixSet n ε) : ℝ) / Real.sqrt (n : ℝ) ∂(τM n)) -
           (let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
            ∫ π, (restrictedLIS π (prefixSet n ε) : ℝ) / Real.sqrt (n : ℝ) ∂(σM n))|)
          atTop (𝓝 0) := fun {ε} hε ↦ by
      obtain ⟨Ω, ms, P, hP, τ, σ, hτm, hσm, hmτ, hmσ, hE_tend, _⟩ :=
        coupling_prefix_diff_tendsto_zero hf_c1 hf_pos hf_le hε
      refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hE_tend
      let _ := ms n; have _ := hP n
      let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
      dsimp only [τM, σM]
      rw [← hmτ n, ← hmσ n,
        integral_map (hτm n).aemeasurable measurable_from_top.aestronglyMeasurable,
        integral_map (hσm n).aemeasurable measurable_from_top.aestronglyMeasurable]
      have hint_q : ∀ (q : Ω n → Equiv.Perm (Fin n)), @Measurable _ _ (ms n) ⊤ q →
          Integrable (fun ω ↦ (restrictedLIS (q ω) (prefixSet n ε) : ℝ) / Real.sqrt (n : ℝ))
            (P n) := fun q hq ↦ by
        have hm : Measurable (fun ω : Ω n ↦
            (restrictedLIS (q ω) (prefixSet n ε) : ℝ) / Real.sqrt (n : ℝ)) :=
          (measurable_from_top (f := fun π : Equiv.Perm (Fin n) ↦
            (restrictedLIS π (prefixSet n ε) : ℝ) / Real.sqrt (n : ℝ))).comp hq
        refine (integrable_const ((n : ℝ) / Real.sqrt (n : ℝ))).mono' hm.aestronglyMeasurable
          (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))]
        exact div_le_div_of_nonneg_right
          (by exact_mod_cast (restrictedLIS_le_lis _ _).trans (Equiv.Perm.lis_le_card _))
          (Real.sqrt_nonneg _)
      rw [← integral_sub (hint_q (τ n) (hτm n)) (hint_q (σ n) (hσm n))]
      calc |∫ ω, ((restrictedLIS (τ n ω) (prefixSet n ε) : ℝ) / Real.sqrt (n : ℝ) -
              (restrictedLIS (σ n ω) (prefixSet n ε) : ℝ) / Real.sqrt (n : ℝ)) ∂(P n)|
          ≤ ∫ ω, |(restrictedLIS (τ n ω) (prefixSet n ε) : ℝ) / Real.sqrt (n : ℝ) -
              (restrictedLIS (σ n ω) (prefixSet n ε) : ℝ) / Real.sqrt (n : ℝ)| ∂(P n) :=
            abs_integral_le_integral_abs
        _ = ∫ ω, |(restrictedLIS (τ n ω) (prefixSet n ε) : ℝ) -
              (restrictedLIS (σ n ω) (prefixSet n ε) : ℝ)| / Real.sqrt (n : ℝ) ∂(P n) := by
            refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
            dsimp only; rw [← sub_div, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [tendsto_order]
    refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · let δ : ℝ := 2 * Kstar - a
      have hδ : 0 < δ := sub_pos.mpr ha
      obtain ⟨ε, hε, β, hβ_gt, hK_gt⟩ := exists_good_low_ab K (by positivity : 0 < δ / 3) hK_tend
      have hα : 1 - ε ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hε.2], by linarith [hε.1]⟩
      have hβ : β ∈ Ioo (0 : ℝ) 1 := ⟨hα.1.trans hβ_gt.1, hβ_gt.2⟩
      have hsw_ev := (tendsto_order.mp (hlln_ab _ hα _ hβ).2.2).1 (2 * Kstar - 2 * δ / 3)
        (by linarith)
      have hdiff_ev := (tendsto_order.mp (hdiff_exp hε)).2 (δ / 3) (by positivity)
      filter_upwards [hsw_ev, hdiff_ev] with n hsw hdiff
      let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
      have _ := isProb_canonicalLuce hf_pos n
      have _ := isProb_lucePermutonSample hf_meas hf_pos n
      have hσ_ge : (∫ π, (restrictedLIS π (swRectSet π (1 - ε) β) : ℝ) / Real.sqrt (n : ℝ)
            ∂(σM n)) ≤
          ∫ π, (restrictedLIS π (prefixSet n ε) : ℝ) / Real.sqrt (n : ℝ) ∂(σM n) :=
        integral_mono Integrable.of_finite Integrable.of_finite fun π ↦
          div_le_div_of_nonneg_right (Nat.cast_le.mpr (restrictedLIS_mono π
            (swRectSet_subset_prefixSet π ⟨hε.1, hε.2.trans (by norm_num)⟩ β)))
            (Real.sqrt_nonneg _)
      have hτ_ge : (∫ π, (restrictedLIS π (prefixSet n ε) : ℝ) / Real.sqrt (n : ℝ) ∂(τM n)) ≤
          luceExpectedLIS (canonicalWeights f n) / Real.sqrt (n : ℝ) := by
        rw [luceExpectedLIS_def, ← integral_div]
        exact integral_mono Integrable.of_finite Integrable.of_finite fun π ↦
          div_le_div_of_nonneg_right (Nat.cast_le.mpr (restrictedLIS_le_lis π _))
            (Real.sqrt_nonneg _)
      have habs := (abs_lt.mp hdiff).1
      dsimp only [δ] at hsw habs; linarith
    · let δ : ℝ := b - 2 * Kstar
      have hδ : 0 < δ := sub_pos.mpr hb
      obtain ⟨ε, hε, hε_lt, htail_lt, β, hβ_gt, hη_le⟩ := exists_eps_beta_nw hη_tend htail4_zero
        (by positivity : 0 < δ / 5) (by positivity : 0 < δ / 5)
      have hα : 1 - ε ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hε.2], by linarith [hε.1]⟩
      have hβ : β ∈ Ioo (0 : ℝ) 1 := ⟨hα.1.trans hβ_gt.1, hβ_gt.2⟩
      have hsw_ev := (tendsto_order.mp (hlln_ab _ hα _ hβ).2.2).2 (2 * Kstar + δ / 5)
        (by linarith [hK_le _ hα _ hβ])
      have hdiff_ev := (tendsto_order.mp (hdiff_exp hε)).2 (δ / 5) (by positivity)
      filter_upwards [hsw_ev, nw_exp_eventually_lt hf_meas hf_pos hf_le hsumm
        (fun a ha b hb ↦ (hη_bd a ha b hb).2) hα hβ (hη_le.trans_lt hε_lt), hdiff_ev,
        hdisc_tail_ev hε htail_lt] with n hsw hnw hdiff htl
      let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
      have _ := isProb_canonicalLuce hf_pos n
      have _ := isProb_lucePermutonSample hf_meas hf_pos n
      have hσ_pref_le : (∫ π, (restrictedLIS π (prefixSet n ε) : ℝ) / Real.sqrt (n : ℝ) ∂(σM n)) ≤
          (∫ π, (restrictedLIS π (swRectSet π (1 - ε) β) : ℝ) / Real.sqrt (n : ℝ) ∂(σM n)) +
          (∫ π, (restrictedLIS π (nwBandSet π (1 - ε) β) : ℝ) / Real.sqrt (n : ℝ) ∂(σM n)) := by
        rw [← integral_add Integrable.of_finite Integrable.of_finite]
        refine integral_mono Integrable.of_finite Integrable.of_finite fun π ↦ ?_
        have hdecomp : (restrictedLIS π (prefixSet n ε) : ℝ) ≤
            (restrictedLIS π (swRectSet π (1 - ε) β) : ℝ) +
              (restrictedLIS π (nwBandSet π (1 - ε) β) : ℝ) := by
          exact_mod_cast (restrictedLIS_mono π (prefixSet_subset_swRect_union_nwBand π
            ⟨hε.1, hε.2.trans (by norm_num)⟩ β)).trans (restrictedLIS_union_le π _ _)
        exact (div_le_div_of_nonneg_right hdecomp (Real.sqrt_nonneg (n : ℝ))).trans_eq
          (add_div _ _ _)
      have hτ_le : luceExpectedLIS (canonicalWeights f n) / Real.sqrt (n : ℝ) ≤
          (∫ π, (restrictedLIS π (prefixSet n ε) : ℝ) / Real.sqrt (n : ℝ) ∂(τM n)) +
          (∫ π, (restrictedLIS π (tailSet n ε) : ℝ) / Real.sqrt (n : ℝ) ∂(τM n)) := by
        rw [luceExpectedLIS_def, ← integral_div,
          ← integral_add Integrable.of_finite Integrable.of_finite]
        refine integral_mono Integrable.of_finite Integrable.of_finite fun π ↦ ?_
        have hdecomp : (π.lis : ℝ) ≤ (restrictedLIS π (prefixSet n ε) : ℝ) +
            (restrictedLIS π (tailSet n ε) : ℝ) := by
          exact_mod_cast lis_le_restrictedLIS_add π (prefixSet_or_tailSet ε)
        exact (div_le_div_of_nonneg_right hdecomp (Real.sqrt_nonneg (n : ℝ))).trans_eq
          (add_div _ _ _)
      have habs := (abs_lt.mp hdiff).2
      dsimp only [δ] at hsw hnw habs htl; linarith


private lemma lln_luce_normalized {f : ℝ → ℝ}
    (hf_meas : Measurable f) (hf_c1 : ContDiffOn ℝ 1 f (Ico (0 : ℝ) 1))
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t) (hf_anti : AntitoneOn f (Ico (0 : ℝ) 1))
    (hf0 : f 0 = 1) (hf_conv : ConvexOn ℝ (Ico (0 : ℝ) 1) (fun t ↦ -Real.log (f t)))
    (hf_sqrt : AsympEq (fun n : {n : ℕ // 1 ≤ n} ↦ luceExpectedLIS (canonicalWeights f n.1))
      (fun n ↦ Real.sqrt (n.1 : ℝ))) :
    variationalConstENN (luceDensity f) 1 1 ≠ ⊤ ∧
    1 ≤ variationalConst f ∧
    (@TendstoInProbConst (fun n ↦ Equiv.Perm (Fin n)) (fun _ ↦ ⊤)
      (fun n ↦ @unitSquareSamplePerm n (lucePermutonMeasure f) ⊤)
      (fun n σ ↦ (σ.lis : ℝ) / (2 * Real.sqrt (n : ℝ))) (variationalConst f)) ∧
    Tendsto (fun n : ℕ ↦
      (let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
       ∫ σ, (σ.lis : ℝ) / (2 * Real.sqrt (n : ℝ))
         ∂(@unitSquareSamplePerm n (lucePermutonMeasure f) ⊤)))
      atTop (𝓝 (variationalConst f)) ∧
    (@TendstoInProbConst (fun n ↦ Equiv.Perm (Fin n)) (fun _ ↦ ⊤)
      (fun n ↦ luceMeasure (canonicalWeights f n))
      (fun n σ ↦ (σ.lis : ℝ) / (2 * Real.sqrt (n : ℝ))) (variationalConst f)) ∧
    Tendsto (fun n : ℕ ↦ luceExpectedLIS (canonicalWeights f n) / (2 * Real.sqrt (n : ℝ)))
      atTop (𝓝 (variationalConst f)) := by
  have hsumm := summable_sqrt_levelMeasure_of_asymp_sqrt hf_pos hf_anti hf0 hf_conv hf_sqrt
  obtain ⟨hK_ne_top, hKstar_eq, hK_tend⟩ :=
    lln_variational_const_finite hf_meas hf_c1 hf_pos hf_anti hf0 hsumm
  obtain ⟨hσ_prob_2K, hσ_exp_2K⟩ :=
    lln_continuous_model hf_meas hf_c1 hf_pos hf_anti hf0 hsumm hK_ne_top hKstar_eq hK_tend
  obtain ⟨hτ_prob_2K, hτ_exp_2K⟩ :=
    lln_discrete_model hf_meas hf_c1 hf_pos hf_anti hf0 hf_conv hf_sqrt hsumm hK_ne_top hKstar_eq
      hK_tend
  have hτ_exp_K : Tendsto (fun n : ℕ ↦
      luceExpectedLIS (canonicalWeights f n) / (2 * Real.sqrt (n : ℝ)))
      atTop (𝓝 (variationalConst f)) := by
    have hfun : (fun n : ℕ ↦ luceExpectedLIS (canonicalWeights f n) / (2 * Real.sqrt (n : ℝ))) =
        fun n : ℕ ↦ (luceExpectedLIS (canonicalWeights f n) / Real.sqrt (n : ℝ)) / 2 := by
      funext n; rw [div_mul_eq_div_div, div_right_comm]
    rw [hfun]
    simpa [mul_div_cancel_left₀ (variationalConst f) two_ne_zero] using hτ_exp_2K.div_const 2
  have hσ_exp_K : Tendsto (fun n : ℕ ↦
      (let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
       ∫ σ, (σ.lis : ℝ) / (2 * Real.sqrt (n : ℝ))
         ∂(@unitSquareSamplePerm n (lucePermutonMeasure f) ⊤)))
      atTop (𝓝 (variationalConst f)) := by
    have hfun : (fun n : ℕ ↦
        (let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
         ∫ σ, (σ.lis : ℝ) / (2 * Real.sqrt (n : ℝ))
           ∂(@unitSquareSamplePerm n (lucePermutonMeasure f) ⊤))) =
        fun n : ℕ ↦
          (let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
           ∫ σ, (σ.lis : ℝ) / Real.sqrt (n : ℝ)
             ∂(@unitSquareSamplePerm n (lucePermutonMeasure f) ⊤)) / 2 := by
      funext n; let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
      rw [← integral_div]
      refine integral_congr_ae (ae_of_all _ fun σ ↦ ?_)
      dsimp only; rw [div_mul_eq_div_div, div_right_comm]
    rw [hfun]
    simpa [mul_div_cancel_left₀ (variationalConst f) two_ne_zero] using hσ_exp_2K.div_const 2
  have h1_le_K : 1 ≤ variationalConst f := by
    refine le_of_tendsto_of_tendsto' Equiv.Perm.vershikKerov_uniformExpectedLis_tendsto hτ_exp_K
      fun n ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hmem : ∀ i : Fin n, (i : ℝ) / (n : ℝ) ∈ Ico (0 : ℝ) 1 := fun i ↦
        ⟨div_nonneg (Nat.cast_nonneg _) hn_pos.le,
          (div_lt_one hn_pos).mpr (by exact_mod_cast i.isLt)⟩
      have hanti : Antitone (canonicalWeights f n) := fun a b hab ↦ by
        rw [canonicalWeights_apply, canonicalWeights_apply]
        exact hf_anti (hmem a) (hmem b) (div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) hn_pos.le)
      have hpos : ∀ i : Fin n, 0 < canonicalWeights f n i := fun i ↦ by
        rw [canonicalWeights_apply]
        exact hf_pos _ (hmem i)
      exact div_le_div_of_nonneg_right (luceExpectedLIS_ge_uniformExpectedLis hanti hpos)
        (by positivity)
  have hσ_prob_K : @TendstoInProbConst (fun n ↦ Equiv.Perm (Fin n)) (fun _ ↦ ⊤)
      (fun n ↦ @unitSquareSamplePerm n (lucePermutonMeasure f) ⊤)
      (fun n σ ↦ (σ.lis : ℝ) / (2 * Real.sqrt (n : ℝ))) (variationalConst f) := by
    convert tendstoInProbConst_div_two hσ_prob_2K using 2
    funext σ; rw [div_mul_eq_div_div, div_right_comm]
  have hτ_prob_K : @TendstoInProbConst (fun n ↦ Equiv.Perm (Fin n)) (fun _ ↦ ⊤)
      (fun n ↦ luceMeasure (canonicalWeights f n))
      (fun n σ ↦ (σ.lis : ℝ) / (2 * Real.sqrt (n : ℝ))) (variationalConst f) := by
    convert tendstoInProbConst_div_two hτ_prob_2K using 2
    funext σ; rw [div_mul_eq_div_div, div_right_comm]
  exact ⟨hK_ne_top, h1_le_K, hσ_prob_K, hσ_exp_K, hτ_prob_K, hτ_exp_K⟩

/-! ### Section 5: Main Theorems (Theorem 3.13 and Theorem 1.7) -/

/-- **Theorem 3.13 (`th: LLN with variational constant`, `main.tex:1522–1785`)**:
Let $f : [0, 1) \to (0, \infty)$ be $C^1$ and non-increasing with $-\log f$ convex, and suppose
$\mathbb{E}[\mathrm{LIS}(\tau_n)] \asymp \sqrt{n}$ where $\tau_n \sim
\mathrm{Luce}(\boldsymbol{\theta}^{(n)}(f))$ and $\sigma_{n,\mu_f} \sim \mathrm{Sample}_n(\mu_f)$.
Then the variational constant $K(f) = \sup_{\phi \nearrow} \int_0^1 \sqrt{\phi'(t)
\rho_f(t, \phi(t))}\, dt$ satisfies $1 \le K(f) < \infty$, and
$$\frac{1}{2\sqrt{n}} \mathrm{LIS}(\sigma_{n,\mu_f}) \to K(f), \qquad
  \frac{1}{2\sqrt{n}} \mathrm{LIS}(\tau_n) \to K(f)$$
both in probability and in expectation as $n \to \infty$. -/
theorem lln_luce_with_variational_constant {f : ℝ → ℝ}
    (hf_c1 : ContDiffOn ℝ 1 f (Ico (0 : ℝ) 1))
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t)
    (hf_anti : AntitoneOn f (Ico (0 : ℝ) 1))
    (hf_conv : ConvexOn ℝ (Ico (0 : ℝ) 1) (fun t ↦ -Real.log (f t)))
    (hf_sqrt : AsympEq (fun n : {n : ℕ // 1 ≤ n} ↦ luceExpectedLIS (canonicalWeights f n.1))
      (fun n ↦ Real.sqrt (n.1 : ℝ))) :
    variationalConstENN (luceDensity f) 1 1 ≠ ⊤ ∧
    1 ≤ variationalConst f ∧
    (@TendstoInProbConst (fun n ↦ Equiv.Perm (Fin n)) (fun _ ↦ ⊤)
      (fun n ↦ @unitSquareSamplePerm n (lucePermutonMeasure f) ⊤)
      (fun n σ ↦ (σ.lis : ℝ) / (2 * Real.sqrt (n : ℝ))) (variationalConst f)) ∧
    Tendsto (fun n : ℕ ↦
      (let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
       ∫ σ, (σ.lis : ℝ) / (2 * Real.sqrt (n : ℝ))
         ∂(@unitSquareSamplePerm n (lucePermutonMeasure f) ⊤)))
      atTop (𝓝 (variationalConst f)) ∧
    (@TendstoInProbConst (fun n ↦ Equiv.Perm (Fin n)) (fun _ ↦ ⊤)
      (fun n ↦ luceMeasure (canonicalWeights f n))
      (fun n σ ↦ (σ.lis : ℝ) / (2 * Real.sqrt (n : ℝ))) (variationalConst f)) ∧
    Tendsto (fun n : ℕ ↦ luceExpectedLIS (canonicalWeights f n) / (2 * Real.sqrt (n : ℝ)))
      atTop (𝓝 (variationalConst f)) := by
  have hf0 : 0 < f 0 := hf_pos 0 (left_mem_Ico.mpr zero_lt_one)
  let g : ℝ → ℝ := normClamp f
  have hg_meas : Measurable g := measurable_normClamp hf_c1.continuousOn
  have hg_c1 : ContDiffOn ℝ 1 g (Ico (0 : ℝ) 1) :=
    (hf_c1.div_const (f 0)).congr fun _ ht ↦ normClamp_of_mem ht
  have hg_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < g t := fun t ht ↦ by
    rw [show g t = f t / f 0 from normClamp_of_mem ht]; exact div_pos (hf_pos t ht) hf0
  have hg_anti : AntitoneOn g (Ico (0 : ℝ) 1) := fun a ha b hb hab ↦ by
    rw [show g a = f a / f 0 from normClamp_of_mem ha,
      show g b = f b / f 0 from normClamp_of_mem hb]
    exact div_le_div_of_nonneg_right (hf_anti ha hb hab) hf0.le
  have hg0 : g 0 = 1 := by
    rw [show g 0 = f 0 / f 0 from normClamp_of_mem (left_mem_Ico.mpr zero_lt_one), div_self hf0.ne']
  have hg_conv : ConvexOn ℝ (Ico (0 : ℝ) 1) (fun t ↦ -Real.log (g t)) :=
    convexOn_neg_log_normClamp hf_pos hf_conv
  have hg_luce : ∀ n, luceMeasure (canonicalWeights g n) = luceMeasure (canonicalWeights f n) :=
    fun n ↦ by
      rw [show canonicalWeights g n = canonicalWeights (fun t ↦ f t / f 0) n from
        canonicalWeights_normClamp f n, luceMeasure_canonicalWeights_div f hf0 n]
  have hg_exp : ∀ n, luceExpectedLIS (canonicalWeights g n) =
      luceExpectedLIS (canonicalWeights f n) := fun n ↦ by
    simp only [luceExpectedLIS_def, hg_luce n]
  have hg_sqrt : AsympEq (fun n : {n : ℕ // 1 ≤ n} ↦ luceExpectedLIS (canonicalWeights g n.1))
      (fun n ↦ Real.sqrt (n.1 : ℝ)) := by
    simpa only [hg_exp] using hf_sqrt
  have hres := lln_luce_normalized hg_meas hg_c1 hg_pos hg_anti hg0 hg_conv hg_sqrt
  rw [variationalConstENN_normClamp f hf0, variationalConst_normClamp f hf0,
    lucePermutonMeasure_normClamp f (hf0 := hf0)] at hres
  simpa only [hg_luce, hg_exp] using hres

/-- **Theorem 1.7 (`th: intro LLN`, `main.tex:370–388`)**:
Under the hypotheses of Theorem 3.13, letting
$$K(f) = \sup_{u : [0, 1) \nearrow [0, \infty)} \int_0^1 \sqrt{f(t) u'(t) e^{-f(t) u(t)}}\, dt$$
over all non-decreasing, right-continuous curves $u : [0, 1) \to [0, \infty)$, this supremum
agrees with `variationalConst f` and both $\mathrm{LIS}(\tau_n) / \sqrt{n}$ and
$\mathrm{LIS}(\sigma_{n,\mu_f}) / \sqrt{n}$ converge to $2 K(f)$ in probability and in
expectation. -/
theorem intro_lln_theorem {f : ℝ → ℝ}
    (hf_c1 : ContDiffOn ℝ 1 f (Ico (0 : ℝ) 1))
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t)
    (hf_anti : AntitoneOn f (Ico (0 : ℝ) 1))
    (hf_conv : ConvexOn ℝ (Ico (0 : ℝ) 1) (fun t ↦ -Real.log (f t)))
    (hf_sqrt : AsympEq (fun n : {n : ℕ // 1 ≤ n} ↦ luceExpectedLIS (canonicalWeights f n.1))
      (fun n ↦ Real.sqrt (n.1 : ℝ))) :
    let K_u : ℝ := sSup {v : ℝ | ∃ u : ℝ → ℝ, IsRightContNonnegCurve u ∧
      v = variationalScoreU f u}
    K_u = variationalConst f ∧
    (@TendstoInProbConst (fun n ↦ Equiv.Perm (Fin n)) (fun _ ↦ ⊤)
      (fun n ↦ luceMeasure (canonicalWeights f n))
      (fun n σ ↦ (σ.lis : ℝ) / Real.sqrt (n : ℝ)) (2 * K_u)) ∧
    Tendsto (fun n : ℕ ↦ luceExpectedLIS (canonicalWeights f n) / Real.sqrt (n : ℝ))
      atTop (𝓝 (2 * K_u)) ∧
    (@TendstoInProbConst (fun n ↦ Equiv.Perm (Fin n)) (fun _ ↦ ⊤)
      (fun n ↦ @unitSquareSamplePerm n (lucePermutonMeasure f) ⊤)
      (fun n σ ↦ (σ.lis : ℝ) / Real.sqrt (n : ℝ)) (2 * K_u)) ∧
    Tendsto (fun n : ℕ ↦
      (let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
       ∫ σ, (σ.lis : ℝ) / Real.sqrt (n : ℝ)
         ∂(@unitSquareSamplePerm n (lucePermutonMeasure f) ⊤)))
      atTop (𝓝 (2 * K_u)) := by
  intro K_u
  obtain ⟨hfin, _, hσ_prob, hσ_exp, hτ_prob, hτ_exp⟩ :=
    lln_luce_with_variational_constant hf_c1 hf_pos hf_anti hf_conv hf_sqrt
  have hKu_eq : K_u = variationalConst f :=
    (variationalConst_eq_sSup_scoreU hf_c1 hf_pos hfin).2.symm
  have hmul_div : ∀ a b : ℝ, 2 * (a / (2 * b)) = a / b := fun a b ↦ by
    rw [div_mul_eq_div_div, div_right_comm, mul_div_cancel₀ _ two_ne_zero]
  refine ⟨hKu_eq, ?_, ?_, ?_, ?_⟩
  · rw [hKu_eq]
    convert tendstoInProbConst_mul_two hτ_prob using 2
    funext σ; exact (hmul_div _ _).symm
  · rw [hKu_eq]
    have h := hτ_exp.const_mul 2
    simpa only [hmul_div] using h
  · rw [hKu_eq]
    convert tendstoInProbConst_mul_two hσ_prob using 2
    funext σ; exact (hmul_div _ _).symm
  · rw [hKu_eq]
    have h := hσ_exp.const_mul 2
    have hfun : (fun n : ℕ ↦ 2 * (let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
        ∫ σ, (σ.lis : ℝ) / (2 * Real.sqrt (n : ℝ))
          ∂(@unitSquareSamplePerm n (lucePermutonMeasure f) ⊤))) =
        fun n : ℕ ↦ (let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
          ∫ σ, (σ.lis : ℝ) / Real.sqrt (n : ℝ)
            ∂(@unitSquareSamplePerm n (lucePermutonMeasure f) ⊤)) := by
      funext n; let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun σ ↦ hmul_div _ _)
    rwa [hfun] at h

end Papers.arxiv_2610_30382
