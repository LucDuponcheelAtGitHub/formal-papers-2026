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

public import Papers.arxiv_2610_30382.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Exponential Representation, Luce Permutons, and Conditional Sampling

This module formalizes the probabilistic and analytic foundations for Luce permutations and
Luce permutons from Borga and Dubach, *The longest increasing subsequences of Luce permutations
and permutons* (`arXiv:2610.30382`):

1. **Lemma 1.3 (`lem: exponential representation`)**: `expMeasure_scale_div`,
   `ae_pos_and_injective_expMeasure_pi`, `map_inducedPerm_expMeasure_pi`, and
   `luceExpectedLIS_eq_integral_seqLIS`.
2. **Lemma 3.8 (`lem: induced Luce`)**: `map_subPerm_luceMeasure`.
3. **Theorem 1.4(b),(c)**: analytic regularity of `luceCdf` and `luceCdfInv`,
   `isPermuton_lucePermutonMeasure`, `lucePermuton`, `lucePermutonMeasure_eq_withDensity`,
   `unitSquareSamplePerm_lucePermuton_real_singleton`, and `lucePermuton_pattern_density`.
4. **Lemma 3.1**: `integral_unitSquareSamplePerm_lucePermuton`, `lucePermuton_expectedLIS_eq`.
5. **Lemma 3.6**: `luceCondYMeasure`, `luceCondYMeasure_eq_map_exp`,
   `fixedXSample_luceDensity_eq_luceMeasure`.
6. **Example 1.5**: `sukhatme_luceCdf`, `sukhatme_luceDensity`.
-/

public section

namespace Papers.arxiv_2610_30382

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology BigOperators

/-! ### Private Product-Measure and Order Utilities -/

private lemma measurePreserving_eval_pair_pi {n : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Fin n → Measure α) [∀ i, IsProbabilityMeasure (μ i)] {i j : Fin n} (hij : i ≠ j) :
    MeasurePreserving (fun X : Fin n → α ↦ (X i, X j))
      (Measure.pi μ) ((μ i).prod (μ j)) where
  measurable := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  map_eq := by
    symm
    refine Measure.prod_eq fun A B hA hB ↦ ?_
    rw [Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) (hA.prod hB)]
    let E : Fin n → Set α := fun k ↦ if k = i then A else if k = j then B else univ
    have hpre : (fun X : Fin n → α ↦ (X i, X j)) ⁻¹' (A ×ˢ B) = univ.pi E := by
      ext X
      simp only [mem_preimage, mem_prod, Set.mem_pi, mem_univ, true_implies, E]
      refine ⟨fun h k ↦ ?_, fun h ↦ ⟨by simpa [E] using h i, by simpa [E, hij.symm] using h j⟩⟩
      split_ifs with hki hkj
      · exact hki ▸ h.1
      · exact hkj ▸ h.2
      · trivial
    rw [hpre, Measure.pi_pi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.prod_eq_one fun k hk ↦ by simp only [Finset.mem_erase] at hk; simp [E, hk.2.1, hk.1]]
    simp [E, hij.symm]

private lemma ae_injective_pi {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, NullSingletonClass (μ i)] :
    ∀ᵐ y ∂(Measure.pi μ), Function.Injective y := by
  refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ?_
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ _ ↦ hij
  · rw [eventually_iff, mem_ae_iff]
    have hmp := measurePreserving_eval_pair_pi μ hij
    have hmeas : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    rw [show {y : Fin n → ℝ | y i = y j → i = j}ᶜ =
        (fun y : Fin n → ℝ ↦ (y i, y j)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} by ext y; simp [hij],
      hmp.measure_preimage hmeas.nullMeasurableSet, Measure.prod_apply hmeas]
    simp_rw [show ∀ x : ℝ, (μ j) (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 from fun x ↦ by
      rw [show Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} by ext y; simp [eq_comm],
        measure_singleton], lintegral_zero]

private lemma ae_mem_Ioo_pi_unitUniformMeasure {n : ℕ} :
    ∀ᵐ u ∂(Measure.pi fun _ : Fin n ↦ unitUniformMeasure), ∀ i, u i ∈ Ioo (0 : ℝ) 1 :=
  ae_all_iff.mpr fun i ↦
    (measurePreserving_eval (fun _ : Fin n ↦ unitUniformMeasure) i).quasiMeasurePreserving.ae
      ae_mem_Ioo_unitUniformMeasure

private lemma pi_map_coord {n : ℕ} {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Fin n → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    (g : Fin n → α → β) (hg : ∀ i, Measurable (g i)) :
    (Measure.pi μ).map (fun x i ↦ g i (x i)) = Measure.pi fun i ↦ (μ i).map (g i) := by
  have _ : ∀ i, IsProbabilityMeasure ((μ i).map (g i)) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff (hg i).aemeasurable).mpr inferInstance
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  have hmeas : Measurable (fun x : Fin n → α ↦ fun i ↦ g i (x i)) :=
    measurable_pi_iff.mpr fun i ↦ (hg i).comp (measurable_pi_apply i)
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs),
    show (fun x : Fin n → α ↦ fun i ↦ g i (x i)) ⁻¹' univ.pi s =
      univ.pi (fun i ↦ g i ⁻¹' s i) by ext x; simp, Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦ (Measure.map_apply (hg i) (hs i)).symm

private lemma pi_map_comp_emb {m n : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Fin n → Measure α) [∀ i, IsProbabilityMeasure (μ i)] (e : Fin m ↪ Fin n) :
    (Measure.pi μ).map (fun x : Fin n → α ↦ fun k : Fin m ↦ x (e k)) =
      Measure.pi fun k : Fin m ↦ μ (e k) := by
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  have hmeas : Measurable (fun x : Fin n → α ↦ fun k : Fin m ↦ x (e k)) :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (e k)
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  classical
  let t : Fin n → Set α := fun i ↦ if h : ∃ k : Fin m, e k = i then s h.choose else univ
  have hpre : (fun x : Fin n → α ↦ fun k : Fin m ↦ x (e k)) ⁻¹' univ.pi s = univ.pi t := by
    ext x
    simp only [mem_preimage, Set.mem_pi, mem_univ, true_implies, t]
    refine ⟨fun hx i ↦ ?_, fun hx k ↦ ?_⟩
    · split_ifs with h
      · have hk := hx h.choose; rwa [h.choose_spec] at hk
      · trivial
    · have hk : ∃ k', e k' = e k := ⟨k, rfl⟩
      have hspec := hx (e k)
      rw [dite_eq_left hk] at hspec
      rwa [e.injective hk.choose_spec] at hspec
  rw [hpre, Measure.pi_pi]
  have hprod : ∏ i : Fin n, μ i (t i) = ∏ i ∈ Finset.univ.image e, μ i (t i) := by
    symm
    refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    have hnot : ¬ ∃ k : Fin m, e k = i := by
      rintro ⟨k, rfl⟩; exact hi (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)
    simp [t, hnot]
  rw [hprod, Finset.prod_image (fun a _ b _ h ↦ e.injective h)]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hk : ∃ k', e k' = e k := ⟨k, rfl⟩
  simp only [t, dite_eq_left hk, e.injective hk.choose_spec]

private lemma pi_smul_eq {n : ℕ} {α : Type*} [MeasurableSpace α]
    (c : Fin n → ℝ≥0∞) (μ : Fin n → Measure α) [∀ i, IsFiniteMeasure (μ i)]
    (hc : ∀ i, c i ≠ ∞) :
    Measure.pi (fun i ↦ c i • μ i) = (∏ i : Fin n, c i) • Measure.pi μ := by
  have _ : ∀ i, IsFiniteMeasure (c i • μ i) := fun i ↦
    ⟨by rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top (hc i).lt_top (measure_lt_top _ _)⟩
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.pi_pi, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [smul_apply, smul_eq_mul]

private lemma pi_restrict_univ_pi {n : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Fin n → Measure α) [∀ i, SigmaFinite (μ i)] (t : Fin n → Set α) :
    (Measure.pi μ).restrict (univ.pi t) = Measure.pi fun i ↦ (μ i).restrict (t i) := by
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.restrict_apply (MeasurableSet.univ_pi hs), ← Set.pi_inter_distrib, Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦ (Measure.restrict_apply (hs i)).symm

private lemma inducedPerm_comp_strictMonoOn {n : ℕ} {y : Fin n → ℝ} (hy : Function.Injective y)
    {s : Set ℝ} (hys : ∀ i, y i ∈ s) {g : ℝ → ℝ} (hg : StrictMonoOn g s) :
    inducedPerm (g ∘ y) = inducedPerm y := by
  have hinj : Function.Injective (g ∘ y) := fun a b hab ↦ hy (hg.injOn (hys a) (hys b) hab)
  rw [inducedPerm_eq_iff hinj]
  have hsm := (inducedPerm_eq_iff hy (inducedPerm y)).mp rfl
  exact fun a b hab ↦ hg (hys _) (hys _) (hsm hab)

private lemma finPointPerm_eq_inducedPerm_sort {n : ℕ} {X : Fin n → ℝ × ℝ}
    (hy : Function.Injective (fun i ↦ (X i).2)) :
    finPointPerm X = inducedPerm (fun r ↦ (X (Tuple.sort (fun i ↦ (X i).1) r)).2) := by
  let α := Tuple.sort (fun i ↦ (X i).1)
  let β := Tuple.sort (fun i ↦ (X i).2)
  have hβ : StrictMono ((fun i ↦ (X i).2) ∘ β) :=
    (Tuple.monotone_sort _).strictMono_of_injective (hy.comp β.injective)
  have hinj : Function.Injective (fun r ↦ (X (α r)).2) := hy.comp α.injective
  symm
  rw [inducedPerm_eq_iff hinj]
  intro a b hab
  have hsimp : ∀ r, (X (α ((finPointPerm X)⁻¹ r))).2 = (X (β r)).2 := fun r ↦ by
    change (X (α ((β⁻¹ * α)⁻¹ r))).2 = (X (β r)).2; simp [mul_inv_rev]
  dsimp only
  rw [hsimp a, hsimp b]
  exact hβ hab

private lemma measurableSet_strictMono_fin {n : ℕ} :
    MeasurableSet {y : Fin n → ℝ | StrictMono y} := by
  rw [show {y : Fin n → ℝ | StrictMono y} =
      ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i < j), {y : Fin n → ℝ | y i < y j} by
    ext y; simp [StrictMono]]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

/-! ### 1. Exponential Representation (Lemma 1.3) -/

/-- Pushing forward `expMeasure 1` by `e ↦ e / θ` (`θ > 0`) yields `expMeasure θ`. -/
theorem expMeasure_scale_div {θ : ℝ} (hθ : 0 < θ) :
    (expMeasure 1).map (fun e ↦ e / θ) = expMeasure θ := by
  rw [show (fun e : ℝ ↦ e / θ) = (θ⁻¹ * ·) from funext fun e ↦ div_eq_inv_mul e θ,
    TauCeti.Probability.expMeasure_map_const_mul (inv_pos.mpr hθ), one_div, inv_inv]

/-- Under a product of independent positive-rate exponential laws, tuples are almost surely
positive and pairwise distinct. -/
theorem ae_pos_and_injective_expMeasure_pi {n : ℕ} {θ : Fin n → ℝ} (hθ : ∀ i, 0 < θ i) :
    ∀ᵐ y ∂(Measure.pi fun i : Fin n ↦ expMeasure (θ i)),
      (∀ i, 0 < y i) ∧ Function.Injective y := by
  have _ : ∀ i, IsProbabilityMeasure (expMeasure (θ i)) := fun i ↦
    isProbabilityMeasure_expMeasure (hθ i)
  have hpos : ∀ᵐ y ∂(Measure.pi fun i : Fin n ↦ expMeasure (θ i)), ∀ i, 0 < y i :=
    ae_all_iff.mpr fun i ↦
      (measurePreserving_eval (fun j : Fin n ↦ expMeasure (θ j)) i).quasiMeasurePreserving.ae
        (TauCeti.Probability.ae_pos_expMeasure (θ i))
  exact hpos.and (ae_injective_pi (fun i ↦ expMeasure (θ i)))

private lemma expMeasure_restrict_Ioi_eq_smul_map_add {r t : ℝ} (ht : 0 ≤ t) :
    (expMeasure r).restrict (Ioi t) =
      ENNReal.ofReal (Real.exp (-(r * t))) • (expMeasure r).map (fun u ↦ t + u) := by
  have hpdf : Measurable (exponentialPDF r) := (measurable_exponentialPDFReal r).ennreal_ofReal
  ext s hs
  rw [Measure.restrict_apply hs, smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_const_add t) hs,
    TauCeti.Probability.expMeasure_eq_withDensity_restrict_Ioi,
    withDensity_apply _ (hs.inter measurableSet_Ioi),
    withDensity_apply _ (hs.preimage (measurable_const_add t)),
    Measure.restrict_restrict (hs.inter measurableSet_Ioi),
    Measure.restrict_restrict (hs.preimage (measurable_const_add t))]
  have hmp : MeasurePreserving (fun u : ℝ ↦ t + u) volume volume :=
    measurePreserving_add_left volume t
  have hpre : (fun u : ℝ ↦ t + u) ⁻¹' ((s ∩ Ioi t) ∩ Ioi 0) = ((t + ·) ⁻¹' s) ∩ Ioi 0 := by
    ext u; simp only [mem_preimage, mem_inter_iff, mem_Ioi]
    exact ⟨fun ⟨⟨h1, h2⟩, _⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, by linarith⟩, by linarith⟩⟩
  have hch : ∫⁻ x in (s ∩ Ioi t) ∩ Ioi 0, exponentialPDF r x =
      ∫⁻ u in ((t + ·) ⁻¹' s) ∩ Ioi 0, exponentialPDF r (t + u) := by
    rw [← lintegral_indicator ((hs.inter measurableSet_Ioi).inter measurableSet_Ioi),
      ← hmp.lintegral_comp (hpdf.indicator ((hs.inter measurableSet_Ioi).inter measurableSet_Ioi)),
      ← lintegral_indicator ((hs.preimage (measurable_const_add t)).inter measurableSet_Ioi)]
    congr 1; funext u
    by_cases hu : u ∈ ((t + ·) ⁻¹' s) ∩ Ioi 0
    · have hu' : t + u ∈ (s ∩ Ioi t) ∩ Ioi 0 := by rwa [← mem_preimage, hpre]
      rw [Set.indicator_of_mem hu', Set.indicator_of_mem hu]
    · have hu' : t + u ∉ (s ∩ Ioi t) ∩ Ioi 0 := fun h ↦ hu (by rwa [← mem_preimage, hpre] at h)
      rw [Set.indicator_of_notMem hu', Set.indicator_of_notMem hu]
  rw [hch, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun ((hs.preimage (measurable_const_add t)).inter measurableSet_Ioi)
    fun u hu ↦ ?_
  rw [exponentialPDF_of_nonneg (add_nonneg ht hu.2.le), exponentialPDF_of_nonneg hu.2.le,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  congr 1
  rw [show -(r * (t + u)) = -(r * t) + -(r * u) by ring, Real.exp_add]; ring

private lemma lintegral_exp_neg_expMeasure {r S : ℝ} (hr : 0 < r) (hS : 0 ≤ S) :
    ∫⁻ t, ENNReal.ofReal (Real.exp (-(S * t))) ∂(expMeasure r) =
      ENNReal.ofReal (r / (r + S)) := by
  have hrS : 0 < r + S := by linarith
  have hpdf : Measurable (exponentialPDF r) := (measurable_exponentialPDFReal r).ennreal_ofReal
  rw [TauCeti.Probability.expMeasure_eq_withDensity_restrict_Ioi,
    lintegral_withDensity_eq_lintegral_mul _ hpdf (by fun_prop)]
  simp only [Pi.mul_apply]
  have heq : ∫⁻ t in Ioi (0 : ℝ), exponentialPDF r t * ENNReal.ofReal (Real.exp (-(S * t))) =
      ENNReal.ofReal (r / (r + S)) * ∫⁻ t in Ioi (0 : ℝ), exponentialPDF (r + S) t := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [exponentialPDF_of_nonneg ht.le, exponentialPDF_of_nonneg ht.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show -((r + S) * t) = -(r * t) + -(S * t) by ring, Real.exp_add]
    field_simp
  have h1 : ∫⁻ t in Ioi (0 : ℝ), exponentialPDF (r + S) t = 1 := by
    have huniv := (isProbabilityMeasure_expMeasure hrS).measure_univ
    rwa [TauCeti.Probability.expMeasure_eq_withDensity_restrict_Ioi,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
  rw [heq, h1, mul_one]

private lemma expMeasure_pi_strictMono :
    ∀ {n : ℕ} {α : Fin n → ℝ}, (∀ i, 0 < α i) →
      (Measure.pi fun i : Fin n ↦ expMeasure (α i)) {y : Fin n → ℝ | StrictMono y} =
        ENNReal.ofReal
          (∏ k : Fin n, α k / ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j), α j)
  | 0, α, _ => by
    have hset : {y : Fin 0 → ℝ | StrictMono y} = univ := by ext y; simp [StrictMono]
    simp [hset]
  | n + 1, α, hα => by
    have _ : ∀ i, IsProbabilityMeasure (expMeasure (α i)) := fun i ↦
      isProbabilityMeasure_expMeasure (hα i)
    let μ₀ : Measure ℝ := expMeasure (α 0)
    let μ' : Measure (Fin n → ℝ) := Measure.pi fun j : Fin n ↦ expMeasure (α j.succ)
    have hmp := measurePreserving_piFinSuccAbove (fun i : Fin (n + 1) ↦ expMeasure (α i)) 0
    let A : Set (ℝ × (Fin n → ℝ)) := {p | (∀ j : Fin n, p.1 < p.2 j) ∧ StrictMono p.2}
    have hA_meas : MeasurableSet A := by
      rw [show A = (⋂ j : Fin n, {p : ℝ × (Fin n → ℝ) | p.1 < p.2 j}) ∩
          Prod.snd ⁻¹' {z : Fin n → ℝ | StrictMono z} by ext p; simp [A]]
      exact (MeasurableSet.iInter fun j ↦ measurableSet_lt measurable_fst
        ((measurable_pi_apply j).comp measurable_snd)).inter
        (measurableSet_strictMono_fin.preimage measurable_snd)
    have hpre : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0) ⁻¹' A =
        {y : Fin (n + 1) → ℝ | StrictMono y} := by
      ext y
      simp only [mem_preimage, mem_ofPred_eq, MeasurableEquiv.piFinSuccAbove_apply, A]
      change ((∀ j : Fin n, y 0 < y j.succ) ∧ StrictMono (fun j : Fin n ↦ y j.succ)) ↔
        StrictMono y
      refine ⟨fun ⟨h0, htail⟩ a b hab ↦ ?_,
        fun hsm ↦ ⟨fun j ↦ hsm (Fin.succ_pos j), fun a b hab ↦ hsm (Fin.succ_lt_succ_iff.mpr hab)⟩⟩
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => exact absurd hab (lt_irrefl _)
        | succ j => exact h0 j
      | succ i =>
        cases b using Fin.cases with
        | zero => exact absurd hab (Fin.not_lt_zero _)
        | succ j => exact htail (Fin.succ_lt_succ_iff.mp hab)
    have hstep1 : (Measure.pi fun i : Fin (n + 1) ↦ expMeasure (α i))
        {y : Fin (n + 1) → ℝ | StrictMono y} =
        ∫⁻ t, μ' {z : Fin n → ℝ | (∀ j : Fin n, t < z j) ∧ StrictMono z} ∂μ₀ := by
      rw [← hpre, hmp.measure_preimage hA_meas.nullMeasurableSet, Measure.prod_apply hA_meas]; rfl
    rw [hstep1]
    let S : ℝ := ∑ j : Fin n, α j.succ
    have hS : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ (hα j.succ).le
    have hae_slice : ∀ᵐ t ∂μ₀,
        μ' {z : Fin n → ℝ | (∀ j : Fin n, t < z j) ∧ StrictMono z} =
          ENNReal.ofReal (Real.exp (-(S * t))) * μ' {u : Fin n → ℝ | StrictMono u} := by
      filter_upwards [TauCeti.Probability.ae_pos_expMeasure (α 0)] with t ht
      rw [show {z : Fin n → ℝ | (∀ j : Fin n, t < z j) ∧ StrictMono z} =
          {z : Fin n → ℝ | StrictMono z} ∩ univ.pi (fun _ : Fin n ↦ Ioi t) by
            ext z; simp [and_comm],
        ← Measure.restrict_apply measurableSet_strictMono_fin, pi_restrict_univ_pi]
      have hcoord : (fun j : Fin n ↦ (expMeasure (α j.succ)).restrict (Ioi t)) =
          fun j : Fin n ↦ ENNReal.ofReal (Real.exp (-(α j.succ * t))) •
            (expMeasure (α j.succ)).map (fun u ↦ t + u) :=
        funext fun j ↦ expMeasure_restrict_Ioi_eq_smul_map_add ht.le
      have _ : ∀ j : Fin n,
          IsProbabilityMeasure ((expMeasure (α j.succ)).map (fun u ↦ t + u)) := fun j ↦
        (Measure.isProbabilityMeasure_map_iff (measurable_const_add t).aemeasurable).mpr
          inferInstance
      have hadd : Measurable (fun u : Fin n → ℝ ↦ fun j ↦ t + u j) :=
        measurable_pi_iff.mpr fun j ↦ (measurable_const_add t).comp (measurable_pi_apply j)
      rw [hcoord, pi_smul_eq _ _ (fun _ ↦ ENNReal.ofReal_ne_top), smul_apply, smul_eq_mul,
        ← pi_map_coord _ _ (fun _ ↦ measurable_const_add t),
        Measure.map_apply hadd measurableSet_strictMono_fin,
        show (fun u : Fin n → ℝ ↦ fun j ↦ t + u j) ⁻¹' {z | StrictMono z} =
          {u | StrictMono u} by ext u; simp [StrictMono]]
      congr 1
      rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ Real.exp_nonneg _), ← Real.exp_sum]
      congr 2; simp only [S, Finset.sum_mul, ← Finset.sum_neg_distrib]
    rw [lintegral_congr_ae hae_slice, lintegral_mul_const _ (by fun_prop),
      lintegral_exp_neg_expMeasure (hα 0) hS, expMeasure_pi_strictMono (fun j ↦ hα j.succ),
      ← ENNReal.ofReal_mul (div_nonneg (hα 0).le (by linarith [hα 0]))]
    congr 1
    rw [Fin.prod_univ_succ]
    congr 1
    · congr 1
      rw [show Finset.univ.filter (fun j : Fin (n + 1) ↦ (0 : Fin (n + 1)) ≤ j) = Finset.univ by
        ext j; simp, Fin.sum_univ_succ]
    · refine Finset.prod_congr rfl fun k _ ↦ ?_
      congr 1
      refine Finset.sum_nbij Fin.succ
        (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          Fin.succ_le_succ_iff.mpr (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ _ _ h ↦ Fin.succ_injective _ h) (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
      have hle : k.succ ≤ j := (Finset.mem_filter.mp hj).2
      have hne : j ≠ 0 := ne_of_gt (lt_of_lt_of_le (Fin.succ_pos k) hle)
      exact ⟨j.pred hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rwa [← Fin.succ_le_succ_iff, Fin.succ_pred j hne]⟩, Fin.succ_pred j hne⟩

/-- **Lemma 1.3 (`lem: exponential representation`)**: the permutation induced by independent
exponential random variables with rates $\theta_1, \dots, \theta_n > 0$ follows
$\mathrm{Luce}(\theta_1, \dots, \theta_n)$. -/
theorem map_inducedPerm_expMeasure_pi {n : ℕ} {θ : Fin n → ℝ} (hθ : ∀ i, 0 < θ i) :
    let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
    (Measure.pi fun i : Fin n ↦ expMeasure (θ i)).map inducedPerm = luceMeasure θ := by
  dsimp only
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  have _ : MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩
  have _ : ∀ i, IsProbabilityMeasure (expMeasure (θ i)) := fun i ↦
    isProbabilityMeasure_expMeasure (hθ i)
  have hsing : ∀ σ : Equiv.Perm (Fin n),
      ((Measure.pi fun i : Fin n ↦ expMeasure (θ i)).map inducedPerm) {σ} =
        luceMeasure θ {σ} := fun σ ↦ by
    rw [Measure.map_apply measurable_inducedPerm (measurableSet_singleton σ), luceMeasure_singleton]
    have hae : (inducedPerm ⁻¹' ({σ} : Set (Equiv.Perm (Fin n)))) =ᵐ[Measure.pi fun i : Fin n ↦
        expMeasure (θ i)] {y : Fin n → ℝ | StrictMono (fun k ↦ y (σ⁻¹ k))} := by
      filter_upwards [ae_pos_and_injective_expMeasure_pi hθ] with y hy
      exact inducedPerm_eq_iff hy.2 σ
    rw [measure_congr hae]
    have hmp := measurePreserving_piCongrLeft (fun i : Fin n ↦ expMeasure (θ i)) σ⁻¹
    have hpre : (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ⁻¹) ⁻¹'
        {y : Fin n → ℝ | StrictMono (fun k ↦ y (σ⁻¹ k))} = {y : Fin n → ℝ | StrictMono y} := by
      ext y; simp only [mem_preimage, mem_ofPred_eq]
      have hfun : (fun k ↦ (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ⁻¹ y) (σ⁻¹ k)) = y :=
        funext fun k ↦ by
          simp only [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply,
            MeasurableEquiv.coe_mk, Equiv.Perm.inv_def, Equiv.symm_symm, Equiv.apply_symm_apply]
          simp
      rw [hfun]
    have hmeas : MeasurableSet {y : Fin n → ℝ | StrictMono (fun k ↦ y (σ⁻¹ k))} :=
      measurableSet_strictMono_fin.preimage
        (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (σ⁻¹ k))
    rw [← hmp.measure_preimage hmeas.nullMeasurableSet, hpre,
      expMeasure_pi_strictMono (fun k ↦ hθ (σ⁻¹ k)), luceWeight_def]
  rw [← ((Measure.pi fun i : Fin n ↦ expMeasure (θ i)).map inducedPerm).sum_smul_dirac,
    ← (luceMeasure θ).sum_smul_dirac]
  simp_rw [hsing]

/-- Expected LIS under $\mathrm{Luce}(\theta)$ equals the expected sequence LIS of independent
exponentials with rates $\theta$. -/
theorem luceExpectedLIS_eq_integral_seqLIS {n : ℕ} {θ : Fin n → ℝ} (hθ : ∀ i, 0 < θ i) :
    luceExpectedLIS θ = ∫ y, (seqLIS y : ℝ) ∂(Measure.pi fun i : Fin n ↦ expMeasure (θ i)) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  have _ : ∀ i, IsProbabilityMeasure (expMeasure (θ i)) := fun i ↦
    isProbabilityMeasure_expMeasure (hθ i)
  rw [luceExpectedLIS_def, ← map_inducedPerm_expMeasure_pi hθ,
    integral_map measurable_inducedPerm.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [ae_pos_and_injective_expMeasure_pi hθ] with y hy
  rw [seqLIS_eq_lis_inducedPerm hy.2]

/-! ### 2. Induced Subpermutations of Luce Distributions (Lemma 3.8) -/

/-- **Lemma 3.8 (`lem: induced Luce`)**: for any index subset $S \subseteq \mathrm{Fin}\, n$, the
subpermutation of $\tau \sim \mathrm{Luce}(\theta)$ induced by $S$ follows
$\mathrm{Luce}(\theta|_{S})$. -/
theorem map_subPerm_luceMeasure {n : ℕ} {θ : Fin n → ℝ} (hθ : ∀ i, 0 < θ i)
    (S : Finset (Fin n)) :
    let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
    let _ : MeasurableSpace (Equiv.Perm (Fin S.card)) := ⊤
    (luceMeasure θ).map (fun σ ↦ subPerm σ S) =
      luceMeasure (fun k ↦ θ (S.orderEmbOfFin rfl k)) := by
  dsimp only
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  let _ : MeasurableSpace (Equiv.Perm (Fin S.card)) := ⊤
  have _ : ∀ i, IsProbabilityMeasure (expMeasure (θ i)) := fun i ↦
    isProbabilityMeasure_expMeasure (hθ i)
  rw [← map_inducedPerm_expMeasure_pi hθ,
    Measure.map_map measurable_from_top measurable_inducedPerm]
  have hae : ((fun σ ↦ subPerm σ S) ∘ inducedPerm) =ᵐ[Measure.pi fun i : Fin n ↦ expMeasure (θ i)]
      fun y ↦ inducedPerm (fun k ↦ y (S.orderEmbOfFin rfl k)) := by
    filter_upwards [ae_pos_and_injective_expMeasure_pi hθ] with y hy
    simpa only [Function.comp_apply, show restrictTuple y S = fun k ↦ y (S.orderEmbOfFin rfl k)
      from funext (restrictTuple_apply y S)] using subPerm_inducedPerm hy.2 S
  rw [Measure.map_congr hae]
  have hrmeas : Measurable (fun y : Fin n → ℝ ↦ fun k ↦ y ((S.orderEmbOfFin rfl).toEmbedding k)) :=
    measurable_pi_iff.mpr fun k ↦ measurable_pi_apply ((S.orderEmbOfFin rfl).toEmbedding k)
  rw [show (fun y : Fin n → ℝ ↦ inducedPerm (fun k ↦ y (S.orderEmbOfFin rfl k))) =
      inducedPerm ∘ fun y : Fin n → ℝ ↦ fun k ↦ y ((S.orderEmbOfFin rfl).toEmbedding k) from rfl,
    ← Measure.map_map measurable_inducedPerm hrmeas,
    pi_map_comp_emb (fun i : Fin n ↦ expMeasure (θ i)) (S.orderEmbOfFin rfl).toEmbedding]
  exact map_inducedPerm_expMeasure_pi (fun k ↦ hθ (S.orderEmbOfFin rfl k))

/-! ### 3. Analytic Properties of `luceCdf`, `luceCdfInv`, and `lucePermutonMeasure` -/

private lemma luceCdf_eq_one_sub_setIntegral_Ioo (f : ℝ → ℝ) (x : ℝ) :
    luceCdf f x = 1 - ∫ t in Ioo (0 : ℝ) 1, Real.exp (-x * f t) := by
  rw [luceCdf_def, intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_set Ioo_ae_eq_Ioc.symm]

private lemma integrableOn_exp_neg_mul_Ioo {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t) {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun t ↦ Real.exp (-x * f t)) (Ioo (0 : ℝ) 1) := by
  refine Integrable.mono' (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioo_lt_top.ne))
    ((measurable_const.mul hf_meas).exp).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos (-x * f t))]
  exact Real.exp_le_one_iff.mpr (by nlinarith [hf_pos t ⟨ht.1.le, ht.2⟩])

private lemma luceCdf_lt_one {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t) {x : ℝ} (hx : 0 ≤ x) :
    luceCdf f x < 1 := by
  rw [luceCdf_eq_one_sub_setIntegral_Ioo, sub_lt_self_iff,
    setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      (integrableOn_exp_neg_mul_Ioo hf_meas hf_pos hx)]
  rw [show Function.support (fun t ↦ Real.exp (-x * f t)) = univ by
      ext t; simp [(Real.exp_pos _).ne'],
    univ_inter, Real.volume_Ioo]
  norm_num

/-- `luceCdf f` is strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_luceCdf {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t) :
    StrictMonoOn (luceCdf f) (Ici 0) := by
  intro x hx y hy hxy
  have hx' : 0 ≤ x := hx
  have hy' : 0 ≤ y := hy
  rw [luceCdf_eq_one_sub_setIntegral_Ioo, luceCdf_eq_one_sub_setIntegral_Ioo]
  have hdiff : 0 < ∫ t in Ioo (0 : ℝ) 1, (Real.exp (-x * f t) - Real.exp (-y * f t)) := by
    have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        fun t ↦ Real.exp (-x * f t) - Real.exp (-y * f t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [hf_pos t ⟨ht.1.le, ht.2⟩]))
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnn
      ((integrableOn_exp_neg_mul_Ioo hf_meas hf_pos hx').sub
        (integrableOn_exp_neg_mul_Ioo hf_meas hf_pos hy'))]
    have hsub : Ioo (0 : ℝ) 1 ⊆
        Function.support (fun t ↦ Real.exp (-x * f t) - Real.exp (-y * f t)) ∩ Ioo 0 1 :=
      fun t ht ↦ ⟨sub_ne_zero.mpr (Real.exp_lt_exp.mpr
        (by nlinarith [hf_pos t ⟨ht.1.le, ht.2⟩])).ne', ht⟩
    calc
      (0 : ℝ≥0∞) < volume (Ioo (0 : ℝ) 1) := by rw [Real.volume_Ioo]; norm_num
      _ ≤ _ := measure_mono hsub
  rw [integral_sub (integrableOn_exp_neg_mul_Ioo hf_meas hf_pos hx')
    (integrableOn_exp_neg_mul_Ioo hf_meas hf_pos hy')] at hdiff
  linarith

/-- `luceCdf f` is continuous on $[0, \infty)$. -/
theorem continuousOn_luceCdf {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t) :
    ContinuousOn (luceCdf f) (Ici 0) := by
  intro x₀ _
  rw [show luceCdf f = fun x ↦ 1 - ∫ t in Ioo (0 : ℝ) 1, Real.exp (-x * f t) from
    funext (luceCdf_eq_one_sub_setIntegral_Ioo f)]
  refine continuousWithinAt_const.sub (continuousWithinAt_of_dominated (bound := fun _ ↦ (1 : ℝ))
    (Eventually.of_forall fun x ↦ ((measurable_const.mul hf_meas).exp).aestronglyMeasurable) ?_
    (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioo_lt_top.ne))
    (Eventually.of_forall fun t ↦ by fun_prop))
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx' : 0 ≤ x := hx
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos (-x * f t))]
  exact Real.exp_le_one_iff.mpr (by nlinarith [hf_pos t ⟨ht.1.le, ht.2⟩])

/-- `luceCdf f x → 1` as `x → ∞`. -/
theorem tendsto_luceCdf_atTop {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t) :
    Tendsto (luceCdf f) atTop (𝓝 1) := by
  rw [show luceCdf f = fun x ↦ 1 - ∫ t in Ioo (0 : ℝ) 1, Real.exp (-x * f t) from
    funext (luceCdf_eq_one_sub_setIntegral_Ioo f)]
  have hzero : Tendsto (fun x : ℝ ↦ ∫ t in Ioo (0 : ℝ) 1, Real.exp (-x * f t)) atTop (𝓝 0) := by
    conv_rhs => rw [show (0 : ℝ) = ∫ _t in Ioo (0 : ℝ) 1, (0 : ℝ) by simp]
    refine tendsto_integral_filter_of_dominated_convergence (l := (atTop : Filter ℝ))
      (fun _ ↦ (1 : ℝ))
      (Eventually.of_forall fun x ↦ ((measurable_const.mul hf_meas).exp).aestronglyMeasurable) ?_
      (integrableOn_const (C := (1 : ℝ)) (μ := volume) (hs := measure_Ioo_lt_top.ne)) ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos (-x * f t))]
      exact Real.exp_le_one_iff.mpr (by nlinarith [hf_pos t ⟨ht.1.le, ht.2⟩])
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hneg : Tendsto (fun x : ℝ ↦ -x * f t) atTop atBot := by
        simpa [neg_mul] using tendsto_id.atTop_mul_const (hf_pos t ⟨ht.1.le, ht.2⟩)
      exact Real.tendsto_exp_atBot.comp hneg
  simpa using tendsto_const_nhds.sub hzero

private lemma mul_exp_neg_mul_le_inv {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    a * Real.exp (-x * a) ≤ x⁻¹ := by
  have h1 : x * a ≤ Real.exp (x * a) := by linarith [Real.add_one_le_exp (x * a)]
  have h2 : x * a * Real.exp (-x * a) ≤ 1 := by
    calc
      x * a * Real.exp (-x * a) ≤ Real.exp (x * a) * Real.exp (-x * a) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  calc
    a * Real.exp (-x * a) = x⁻¹ * (x * a * Real.exp (-x * a)) := by field_simp
    _ ≤ x⁻¹ * 1 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hx.le)
    _ = x⁻¹ := mul_one _

private lemma integral_mul_exp_neg_pos {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t) {x : ℝ} (hx : 0 < x) :
    0 < ∫ t in (0 : ℝ)..1, f t * Real.exp (-x * f t) := by
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  have hint : IntegrableOn (fun t ↦ f t * Real.exp (-x * f t)) (Ioo (0 : ℝ) 1) := by
    refine Integrable.mono' (integrableOn_const (C := x⁻¹) (hs := measure_Ioo_lt_top.ne))
      (hf_meas.mul ((measurable_const.mul hf_meas).exp)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hft := hf_pos t ⟨ht.1.le, ht.2⟩
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos hft (Real.exp_pos _))]
    exact mul_exp_neg_mul_le_inv hft hx
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun t ↦ f t * Real.exp (-x * f t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (mul_pos (hf_pos t ⟨ht.1.le, ht.2⟩) (Real.exp_pos _)).le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hint]
  have hsub : Ioo (0 : ℝ) 1 ⊆ Function.support (fun t ↦ f t * Real.exp (-x * f t)) ∩ Ioo 0 1 :=
    fun t ht ↦ ⟨(mul_pos (hf_pos t ⟨ht.1.le, ht.2⟩) (Real.exp_pos _)).ne', ht⟩
  calc
    (0 : ℝ≥0∞) < volume (Ioo (0 : ℝ) 1) := by rw [Real.volume_Ioo]; norm_num
    _ ≤ _ := measure_mono hsub

/-- For $x > 0$, `luceCdf f` is differentiable at $x$ with derivative
$\int_0^1 f(t) e^{-x f(t)}\, dt > 0$. -/
theorem hasDerivAt_luceCdf {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (luceCdf f) (∫ t in (0 : ℝ)..1, f t * Real.exp (-x * f t)) x := by
  rw [show luceCdf f = fun z ↦ 1 - ∫ t in Ioo (0 : ℝ) 1, Real.exp (-z * f t) from
    funext (luceCdf_eq_one_sub_setIntegral_Ioo f)]
  have hderiv : HasDerivAt (fun z ↦ ∫ t in Ioo (0 : ℝ) 1, Real.exp (-z * f t))
      (∫ t in Ioo (0 : ℝ) 1, -(f t * Real.exp (-x * f t))) x := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun z t ↦ Real.exp (-z * f t)) (F' := fun z t ↦ -(f t * Real.exp (-z * f t)))
      (bound := fun _ ↦ (x / 2)⁻¹) (Metric.ball_mem_nhds x (half_pos hx))
      (Eventually.of_forall fun z ↦ ((measurable_const.mul hf_meas).exp).aestronglyMeasurable)
      (integrableOn_exp_neg_mul_Ioo hf_meas hf_pos hx.le)
      (hf_meas.mul ((measurable_const.mul hf_meas).exp)).neg.aestronglyMeasurable ?_
      (integrableOn_const (C := (x / 2)⁻¹) (hs := measure_Ioo_lt_top.ne)) ?_).2
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht z hz
      have hz_pos : x / 2 < z := by
        rw [Metric.mem_ball, Real.dist_eq] at hz; linarith [(abs_lt.mp hz).1]
      have hft := hf_pos t ⟨ht.1.le, ht.2⟩
      rw [norm_neg, Real.norm_eq_abs, abs_of_pos (mul_pos hft (Real.exp_pos _))]
      exact (mul_exp_neg_mul_le_inv hft (by linarith)).trans (inv_anti₀ (half_pos hx) hz_pos.le)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t _ z _
      have h1 : HasDerivAt (fun u : ℝ ↦ -u * f t) (-f t) z := by
        simpa using ((hasDerivAt_id z).neg).mul_const (f t)
      convert h1.exp using 1; ring
  convert (hasDerivAt_const x (1 : ℝ)).sub hderiv using 1
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioo_ae_eq_Ioc.symm,
    integral_neg, zero_sub, neg_neg]

/-- For every $x \ge 0$, `luceCdfInv f (luceCdf f x) = x`. -/
theorem luceCdfInv_luceCdf {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t) {x : ℝ} (hx : 0 ≤ x) :
    luceCdfInv f (luceCdf f x) = x := by
  rw [luceCdfInv_def, show {z : ℝ | 0 ≤ z ∧ luceCdf f x ≤ luceCdf f z} = Ici x by
    ext z; simp only [mem_ofPred_eq, mem_Ici]
    exact ⟨fun ⟨hz, hle⟩ ↦ ((strictMonoOn_luceCdf hf_meas hf_pos).le_iff_le hx hz).mp hle,
      fun hxz ↦ ⟨hx.trans hxz,
        (strictMonoOn_luceCdf hf_meas hf_pos).monotoneOn hx (hx.trans hxz) hxz⟩⟩, csInf_Ici]

private lemma exists_luceCdf_eq {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t) {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) :
    ∃ x : ℝ, 0 ≤ x ∧ luceCdf f x = y := by
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    ((tendsto_luceCdf_atTop hf_meas hf_pos).eventually (Ioi_mem_nhds hy.2))
  let M := max M₀ 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hMy : y < luceCdf f M := hM₀ M (le_max_left _ _)
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hM0
    ((continuousOn_luceCdf hf_meas hf_pos).mono fun z hz ↦ hz.1)
    ⟨by rw [luceCdf_zero]; exact hy.1, hMy.le⟩
  exact ⟨x, hx.1, hfx⟩

/-- For every $y \in [0, 1)$, `luceCdf f (luceCdfInv f y) = y`. -/
theorem luceCdf_luceCdfInv {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t) {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) :
    luceCdf f (luceCdfInv f y) = y := by
  obtain ⟨x, hx, rfl⟩ := exists_luceCdf_eq hf_meas hf_pos hy
  rw [luceCdfInv_luceCdf hf_meas hf_pos hx]

/-- `luceCdfInv f y ≥ 0` for $y \in [0, 1)$. -/
theorem luceCdfInv_nonneg {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t) {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) :
    0 ≤ luceCdfInv f y := by
  obtain ⟨x, hx, rfl⟩ := exists_luceCdf_eq hf_meas hf_pos hy
  rwa [luceCdfInv_luceCdf hf_meas hf_pos hx]

/-- `luceCdfInv f y > 0` for $y \in (0, 1)$. -/
theorem luceCdfInv_pos {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    0 < luceCdfInv f y := by
  rcases (luceCdfInv_nonneg hf_meas hf_pos ⟨hy.1.le, hy.2⟩).eq_or_lt with h0 | hpos
  · have := luceCdf_luceCdfInv hf_meas hf_pos ⟨hy.1.le, hy.2⟩
    rw [← h0, luceCdf_zero] at this; linarith [hy.1]
  · exact hpos

/-- `luceCdfInv f` is strictly increasing on $[0, 1)$. -/
theorem strictMonoOn_luceCdfInv {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t) :
    StrictMonoOn (luceCdfInv f) (Ico (0 : ℝ) 1) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  by_contra hle; push Not at hle
  have hF := (strictMonoOn_luceCdf hf_meas hf_pos).monotoneOn
    (luceCdfInv_nonneg hf_meas hf_pos hy₂) (luceCdfInv_nonneg hf_meas hf_pos hy₁) hle
  rw [luceCdf_luceCdfInv hf_meas hf_pos hy₁, luceCdf_luceCdfInv hf_meas hf_pos hy₂] at hF
  linarith

private lemma continuousAt_luceCdfInv {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    ContinuousAt (luceCdfInv f) y := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  let x := luceCdfInv f y
  have hx : 0 < x := luceCdfInv_pos hf_meas hf_pos hy
  let a := max (x - ε / 2) 0
  let b := x + ε / 2
  have ha0 : 0 ≤ a := le_max_right _ _
  have hb0 : 0 ≤ b := by dsimp only [b]; linarith
  have hFa : luceCdf f a < y := by
    rw [← luceCdf_luceCdfInv hf_meas hf_pos ⟨hy.1.le, hy.2⟩]
    exact strictMonoOn_luceCdf hf_meas hf_pos ha0 hx.le (max_lt (by linarith) hx)
  have hFb : y < luceCdf f b := by
    rw [← luceCdf_luceCdfInv hf_meas hf_pos ⟨hy.1.le, hy.2⟩]
    exact strictMonoOn_luceCdf hf_meas hf_pos hx.le hb0 (lt_add_of_pos_right x (half_pos hε))
  have hFa0 : 0 ≤ luceCdf f a := by
    rw [← luceCdf_zero f]
    exact (strictMonoOn_luceCdf hf_meas hf_pos).monotoneOn le_rfl ha0 ha0
  refine ⟨min (y - luceCdf f a) (luceCdf f b - y), lt_min (sub_pos.mpr hFa) (sub_pos.mpr hFb),
    fun y' hy' ↦ ?_⟩
  rw [Real.dist_eq] at hy' ⊢
  have h1 := (abs_lt.mp hy').1
  have h2 := (abs_lt.mp hy').2
  have hm1 := min_le_left (y - luceCdf f a) (luceCdf f b - y)
  have hm2 := min_le_right (y - luceCdf f a) (luceCdf f b - y)
  have hy'a : luceCdf f a < y' := by linarith
  have hy'b : y' < luceCdf f b := by linarith
  have hFb1 : luceCdf f b < 1 := luceCdf_lt_one hf_meas hf_pos hb0
  have hy'mem : y' ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hlt1 : a < luceCdfInv f y' := by
    rw [← luceCdfInv_luceCdf hf_meas hf_pos ha0]
    exact strictMonoOn_luceCdfInv hf_meas hf_pos ⟨hFa0, hFa.trans hy.2⟩ hy'mem hy'a
  have hlt2 : luceCdfInv f y' < b := by
    rw [← luceCdfInv_luceCdf hf_meas hf_pos hb0]
    exact strictMonoOn_luceCdfInv hf_meas hf_pos hy'mem ⟨by linarith, hFb1⟩ hy'b
  have ha_ge : x - ε / 2 ≤ a := le_max_left _ _
  rw [abs_lt]; constructor <;> [linarith; (dsimp only [b] at hlt2; linarith)]

/-- For $y \in (0, 1)$, `luceCdfInv f` is differentiable at $y$ with derivative
$\bigl(\int_0^1 f(t) e^{-f(t) F^{-1}(y)}\, dt\bigr)^{-1}$. -/
theorem hasDerivAt_luceCdfInv {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (luceCdfInv f)
      (∫ t in (0 : ℝ)..1, f t * Real.exp (-f t * luceCdfInv f y))⁻¹ y := by
  have hx : 0 < luceCdfInv f y := luceCdfInv_pos hf_meas hf_pos hy
  have hderiv : HasDerivAt (luceCdf f)
      (∫ t in (0 : ℝ)..1, f t * Real.exp (-f t * luceCdfInv f y)) (luceCdfInv f y) := by
    convert hasDerivAt_luceCdf hf_meas hf_pos hx using 1
    exact intervalIntegral.integral_congr fun t _ ↦ by ring_nf
  have hdpos : 0 < ∫ t in (0 : ℝ)..1, f t * Real.exp (-f t * luceCdfInv f y) := by
    convert integral_mul_exp_neg_pos hf_meas hf_pos hx using 1
    exact intervalIntegral.integral_congr fun t _ ↦ by ring_nf
  have hfg : ∀ᶠ y' in 𝓝 y, luceCdf f (luceCdfInv f y') = y' := by
    filter_upwards [isOpen_Ioo.mem_nhds hy] with y' hy'
    exact luceCdf_luceCdfInv hf_meas hf_pos ⟨hy'.1.le, hy'.2⟩
  exact HasDerivAt.of_local_left_inverse (continuousAt_luceCdfInv hf_meas hf_pos hy)
    hderiv hdpos.ne' hfg

private lemma measurable_luceCdf {f : ℝ → ℝ} (hf_meas : Measurable f) :
    Measurable (luceCdf f) := by
  rw [show luceCdf f = fun x ↦ 1 - ∫ t in Ioc (0 : ℝ) 1, Real.exp (-x * f t) from funext fun x ↦ by
    rw [luceCdf_def, intervalIntegral.integral_of_le zero_le_one]]
  have hsm : StronglyMeasurable (fun p : ℝ × ℝ ↦ Real.exp (-p.1 * f p.2)) :=
    (((measurable_fst.neg).mul (hf_meas.comp measurable_snd)).exp).stronglyMeasurable
  exact measurable_const.sub hsm.integral_prod_right'.measurable

private lemma luceCdfInv_eq_zero_of_notMem_Ioo {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t) {y : ℝ} (hy : y ∉ Ioo (0 : ℝ) 1) :
    luceCdfInv f y = 0 := by
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at hy
  rw [luceCdfInv_def]
  rcases hy with hy0 | hy1
  · rw [show {x : ℝ | 0 ≤ x ∧ y ≤ luceCdf f x} = Ici 0 by
      ext x; simp only [mem_ofPred_eq, mem_Ici, and_iff_left_iff_imp]
      intro hx
      exact hy0.trans (by rw [← luceCdf_zero f]; exact
        (strictMonoOn_luceCdf hf_meas hf_pos).monotoneOn le_rfl hx hx), csInf_Ici]
  · rw [show {x : ℝ | 0 ≤ x ∧ y ≤ luceCdf f x} = ∅ by
      ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
      exact fun hx ↦ (luceCdf_lt_one hf_meas hf_pos hx).trans_le hy1, Real.sInf_empty]

private lemma measurable_luceCdfInv {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t) :
    Measurable (luceCdfInv f) := by
  refine measurable_of_isOpen fun U hU ↦ ?_
  rw [show luceCdfInv f ⁻¹' U =
      (Ioo (0 : ℝ) 1 ∩ luceCdfInv f ⁻¹' U) ∪ (luceCdfInv f ⁻¹' U ∩ (Ioo (0 : ℝ) 1)ᶜ) by
    rw [inter_comm (Ioo _ _), ← inter_union_distrib_left, union_compl_self, inter_univ]]
  have hcont : ContinuousOn (luceCdfInv f) (Ioo (0 : ℝ) 1) := fun y hy ↦
    (continuousAt_luceCdfInv hf_meas hf_pos hy).continuousWithinAt
  refine (hcont.isOpen_inter_preimage isOpen_Ioo hU).measurableSet.union ?_
  by_cases h0 : (0 : ℝ) ∈ U
  · rw [show luceCdfInv f ⁻¹' U ∩ (Ioo (0 : ℝ) 1)ᶜ = (Ioo (0 : ℝ) 1)ᶜ by
      ext y; simp only [mem_inter_iff, mem_preimage, mem_compl_iff, and_iff_right_iff_imp]
      intro hy; rwa [luceCdfInv_eq_zero_of_notMem_Ioo hf_meas hf_pos hy]]
    exact measurableSet_Ioo.compl
  · rw [show luceCdfInv f ⁻¹' U ∩ (Ioo (0 : ℝ) 1)ᶜ = ∅ by
      ext y; simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false,
        not_and]
      intro hyU hy; rw [luceCdfInv_eq_zero_of_notMem_Ioo hf_meas hf_pos hy] at hyU; exact h0 hyU]
    exact MeasurableSet.empty

private lemma measurable_luceDensity {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t) :
    Measurable (luceDensity f) := by
  rw [show luceDensity f = fun p ↦ (f p.1 * Real.exp (-f p.1 * luceCdfInv f p.2)) /
      ∫ t in (0 : ℝ)..1, f t * Real.exp (-f t * luceCdfInv f p.2) from funext (luceDensity_def f)]
  have hinv := measurable_luceCdfInv hf_meas hf_pos
  have hnum : Measurable (fun p : ℝ × ℝ ↦ f p.1 * Real.exp (-f p.1 * luceCdfInv f p.2)) :=
    (hf_meas.comp measurable_fst).mul
      (((hf_meas.comp measurable_fst).neg.mul (hinv.comp measurable_snd)).exp)
  have hden : Measurable (fun y : ℝ ↦
      ∫ t in (0 : ℝ)..1, f t * Real.exp (-f t * luceCdfInv f y)) := by
    rw [show (fun y : ℝ ↦ ∫ t in (0 : ℝ)..1, f t * Real.exp (-f t * luceCdfInv f y)) =
        fun y : ℝ ↦ ∫ t in Ioc (0 : ℝ) 1, f t * Real.exp (-f t * luceCdfInv f y) from
      funext fun _ ↦ intervalIntegral.integral_of_le zero_le_one]
    have hsm : StronglyMeasurable (fun p : ℝ × ℝ ↦ f p.2 * Real.exp (-f p.2 * luceCdfInv f p.1)) :=
      ((hf_meas.comp measurable_snd).mul
        (((hf_meas.comp measurable_snd).neg.mul (hinv.comp measurable_fst)).exp)).stronglyMeasurable
    exact hsm.integral_prod_right'.measurable
  exact hnum.div (hden.comp measurable_snd)

private lemma continuousOn_luceDensity_snd {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t) (x : ℝ) :
    ContinuousOn (fun y ↦ luceDensity f (x, y)) (Ioo (0 : ℝ) 1) := by
  rw [show (fun y ↦ luceDensity f (x, y)) = fun y ↦
      (f x * Real.exp (-f x * luceCdfInv f y)) /
        ∫ t in (0 : ℝ)..1, f t * Real.exp (-f t * luceCdfInv f y) from
    funext fun y ↦ luceDensity_def f (x, y)]
  intro y₀ hy₀
  have hcont_inv := continuousAt_luceCdfInv hf_meas hf_pos hy₀
  have hnum : ContinuousAt (fun y ↦ f x * Real.exp (-f x * luceCdfInv f y)) y₀ :=
    continuousAt_const.mul
      (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul hcont_inv))
  have hx₀ := luceCdfInv_pos hf_meas hf_pos hy₀
  have hden_cont : ContinuousAt
      (fun y ↦ ∫ t in (0 : ℝ)..1, f t * Real.exp (-f t * luceCdfInv f y)) y₀ := by
    rw [show (fun y ↦ ∫ t in (0 : ℝ)..1, f t * Real.exp (-f t * luceCdfInv f y)) =
        fun y ↦ ∫ t in Ioo (0 : ℝ) 1, f t * Real.exp (-f t * luceCdfInv f y) from funext fun y ↦ by
      rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]]
    refine continuousAt_of_dominated (bound := fun _ ↦ (luceCdfInv f y₀ / 2)⁻¹)
      (Eventually.of_forall fun _ ↦
        (hf_meas.mul ((hf_meas.neg.mul measurable_const).exp)).aestronglyMeasurable) ?_
      (integrableOn_const (C := (luceCdfInv f y₀ / 2)⁻¹) (hs := measure_Ioo_lt_top.ne))
      (Eventually.of_forall fun t ↦ continuousAt_const.mul
        (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul hcont_inv)))
    filter_upwards [hcont_inv.eventually (Ioi_mem_nhds (half_lt_self hx₀))] with y hy
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hft := hf_pos t ⟨ht.1.le, ht.2⟩
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos hft (Real.exp_pos _)),
      show -f t * luceCdfInv f y = -(luceCdfInv f y) * f t by ring]
    exact (mul_exp_neg_mul_le_inv hft (lt_trans (half_pos hx₀) hy)).trans
      (inv_anti₀ (half_pos hx₀) hy.le)
  have hden_pos : 0 < ∫ t in (0 : ℝ)..1, f t * Real.exp (-f t * luceCdfInv f y₀) := by
    convert integral_mul_exp_neg_pos hf_meas hf_pos hx₀ using 1
    exact intervalIntegral.integral_congr fun t _ ↦ by ring_nf
  exact (hnum.div hden_cont hden_pos.ne').continuousWithinAt

/-- **Theorem 1.4 (permuton property)**: `lucePermutonMeasure f` is a permuton whenever `f` is
measurable and positive on $[0, 1)$. -/
theorem isPermuton_lucePermutonMeasure {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t) :
    IsPermuton (lucePermutonMeasure f) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, luceCdf f (p.2 / f p.1))
  have hφ : Measurable φ := measurable_fst.prodMk
    ((measurable_luceCdf hf_meas).comp (measurable_snd.div (hf_meas.comp measurable_fst)))
  have _ : IsProbabilityMeasure (lucePermutonMeasure f) := by
    rw [lucePermutonMeasure_def]
    exact (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).mpr inferInstance
  rw [isPermuton_iff]
  refine ⟨?_, ?_⟩
  · rw [Measure.fst, lucePermutonMeasure_def, Measure.map_map measurable_fst hφ]
    exact Measure.fst_prod
  · refine Measure.ext_of_Iic _ _ fun y ↦ ?_
    rw [Measure.snd, lucePermutonMeasure_def, Measure.map_map measurable_snd hφ,
      Measure.map_apply (measurable_snd.comp hφ) measurableSet_Iic,
      Measure.prod_apply ((measurable_snd.comp hφ) measurableSet_Iic)]
    rcases lt_or_ge y 0 with hy0 | hy0
    · have h0 : unitUniformMeasure (Iic y) = 0 := by
        rw [unitUniformMeasure_def, Measure.restrict_apply measurableSet_Iic,
          show Iic y ∩ Icc (0 : ℝ) 1 = ∅ by
            ext t; simp only [mem_inter_iff, mem_Iic, mem_Icc, mem_empty_iff_false, iff_false]
            rintro ⟨h1, h2, _⟩; linarith, measure_empty]
      have hslice : ∀ᵐ u ∂unitUniformMeasure,
          (expMeasure 1) (Prod.mk u ⁻¹' ((Prod.snd ∘ φ) ⁻¹' Iic y)) = 0 := by
        filter_upwards [ae_mem_Ioo_unitUniformMeasure] with u hu
        have hfu := hf_pos u ⟨hu.1.le, hu.2⟩
        refine measure_mono_null (t := {e : ℝ | 0 < e}ᶜ) (fun e he ↦ ?_)
          (ae_iff.mp (TauCeti.Probability.ae_pos_expMeasure 1))
        simp only [mem_preimage, mem_Iic, Function.comp_apply, φ] at he
        simp only [mem_compl_iff, mem_ofPred_eq, not_lt]
        by_contra hepos; push Not at hepos
        have hge : 0 ≤ luceCdf f (e / f u) := by
          rw [← luceCdf_zero f]
          exact (strictMonoOn_luceCdf hf_meas hf_pos).monotoneOn le_rfl (div_pos hepos hfu).le
            (div_pos hepos hfu).le
        linarith
      rw [h0, lintegral_congr_ae hslice, lintegral_zero]
    · rcases lt_or_ge y 1 with hy1 | hy1
      · let c := luceCdfInv f y
        have hc : 0 ≤ c := luceCdfInv_nonneg hf_meas hf_pos ⟨hy0, hy1⟩
        have hslice : ∀ᵐ u ∂unitUniformMeasure,
            (expMeasure 1) (Prod.mk u ⁻¹' ((Prod.snd ∘ φ) ⁻¹' Iic y)) =
              ENNReal.ofReal (1 - Real.exp (-c * f u)) := by
          filter_upwards [ae_mem_Ioo_unitUniformMeasure] with u hu
          have hfu := hf_pos u ⟨hu.1.le, hu.2⟩
          have hae_e : (Prod.mk u ⁻¹' ((Prod.snd ∘ φ) ⁻¹' Iic y)) =ᵐ[expMeasure 1]
              Iic (c * f u) := by
            filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with e he
            simp only [mem_preimage, mem_Iic, Function.comp_apply, φ]
            rw [← luceCdf_luceCdfInv hf_meas hf_pos ⟨hy0, hy1⟩,
              (strictMonoOn_luceCdf hf_meas hf_pos).le_iff_le (div_pos he hfu).le hc,
              div_le_iff₀ hfu]
          rw [measure_congr hae_e, ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
            ← cdf_eq_real, cdf_expMeasure_eq zero_lt_one, ite_eq_left (mul_nonneg hc hfu.le),
            one_mul, neg_mul]
        rw [lintegral_congr_ae hslice, unitUniformMeasure_eq_Ioo]
        have hint : IntegrableOn (fun u ↦ 1 - Real.exp (-c * f u)) (Ioo (0 : ℝ) 1) :=
          (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioo_lt_top.ne)).sub
            (integrableOn_exp_neg_mul_Ioo hf_meas hf_pos hc)
        have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun u ↦ 1 - Real.exp (-c * f u) := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hf_pos u ⟨hu.1.le, hu.2⟩]))
        rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
          integral_sub (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioo_lt_top.ne))
            (integrableOn_exp_neg_mul_Ioo hf_meas hf_pos hc),
          setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo, sub_zero,
          ENNReal.ofReal_one, ENNReal.toReal_one, ← luceCdf_eq_one_sub_setIntegral_Ioo,
          luceCdf_luceCdfInv hf_meas hf_pos ⟨hy0, hy1⟩,
          ← ENNReal.ofReal_toReal (measure_ne_top (volume.restrict (Ioo (0 : ℝ) 1)) _),
          ← measureReal_def, ← unitUniformMeasure_eq_Ioo,
          measureReal_Iic_unitUniformMeasure_of_mem_Icc ⟨hy0, hy1.le⟩]
      · have h1 : unitUniformMeasure (Iic y) = 1 := by
          rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
            measureReal_Iic_unitUniformMeasure, min_eq_right hy1, max_eq_right zero_le_one,
            ENNReal.ofReal_one]
        have hslice : ∀ᵐ u ∂unitUniformMeasure,
            (expMeasure 1) (Prod.mk u ⁻¹' ((Prod.snd ∘ φ) ⁻¹' Iic y)) = 1 := by
          filter_upwards [ae_mem_Ioo_unitUniformMeasure] with u hu
          have hfu := hf_pos u ⟨hu.1.le, hu.2⟩
          have hae_e : (Prod.mk u ⁻¹' ((Prod.snd ∘ φ) ⁻¹' Iic y)) =ᵐ[expMeasure 1] univ := by
            filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with e he
            simp only [mem_preimage, mem_Iic, Function.comp_apply, φ, mem_univ]
            exact iff_true_intro ((luceCdf_lt_one hf_meas hf_pos (div_pos he hfu).le).le.trans hy1)
          rw [measure_congr hae_e, measure_univ]
        rw [h1, lintegral_congr_ae hslice, lintegral_one, measure_univ]

/-- Bundled Luce permuton $\mu_f : \mathrm{Permuton}$ for measurable positive $f$ on $[0, 1)$. -/
noncomputable def lucePermuton (f : ℝ → ℝ) (hf_meas : Measurable f)
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t) : Permuton where
  toMeasure := lucePermutonMeasure f
  isPermuton' := isPermuton_lucePermutonMeasure hf_meas hf_pos

@[simp]
lemma lucePermuton_toMeasure (f : ℝ → ℝ) (hf_meas : Measurable f)
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t) :
    (lucePermuton f hf_meas hf_pos).toMeasure = lucePermutonMeasure f := by rfl

/-! ### 4. Conditional Density (Lemma 3.6) and Joint Density (Theorem 1.4(c)) -/

/-- The conditional vertical law $\rho_f(x, y)\, dy$ on $[0, 1]$ from Lemma 3.6. -/
noncomputable def luceCondYMeasure (f : ℝ → ℝ) (x : ℝ) : Measure ℝ :=
  (volume.restrict (Icc (0 : ℝ) 1)).withDensity fun y ↦ ENNReal.ofReal (luceDensity f (x, y))

lemma luceCondYMeasure_def (f : ℝ → ℝ) (x : ℝ) :
    luceCondYMeasure f x =
      (volume.restrict (Icc (0 : ℝ) 1)).withDensity
        fun y ↦ ENNReal.ofReal (luceDensity f (x, y)) := by rfl

/-- For every $x \in [0, 1)$, the density $\rho_f(x, \cdot)$ on $[0, 1]$ is the law of
$F(E)$ where $E \sim \mathrm{Exp}(f(x))$. -/
theorem luceCondYMeasure_eq_map_exp {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    luceCondYMeasure f x = (expMeasure (f x)).map (luceCdf f) := by
  have hfx : 0 < f x := hf_pos x hx
  have _ : IsProbabilityMeasure (expMeasure (f x)) := isProbabilityMeasure_expMeasure hfx
  have hFmeas : Measurable (luceCdf f) := measurable_luceCdf hf_meas
  have _ : IsProbabilityMeasure ((expMeasure (f x)).map (luceCdf f)) :=
    (Measure.isProbabilityMeasure_map_iff hFmeas.aemeasurable).mpr inferInstance
  have hμ₁_compl : luceCondYMeasure f x (Ioo (0 : ℝ) 1)ᶜ = 0 := by
    rw [luceCondYMeasure_def, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    exact withDensity_absolutelyContinuous _ _ (by
      rw [Measure.restrict_apply_eq_zero' measurableSet_Ioo.nullMeasurableSet,
        compl_inter_self, measure_empty])
  have hμ₂_compl : ((expMeasure (f x)).map (luceCdf f)) (Ioo (0 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.map_apply hFmeas measurableSet_Ioo.compl]
    refine measure_mono_null (t := {e : ℝ | 0 < e}ᶜ) (fun e he ↦ ?_)
      (ae_iff.mp (TauCeti.Probability.ae_pos_expMeasure (f x)))
    simp only [mem_preimage, mem_compl_iff, mem_Ioo] at he
    simp only [mem_compl_iff, mem_ofPred_eq, not_lt]
    by_contra hepos; push Not at hepos
    have hgt : 0 < luceCdf f e := by
      rw [← luceCdf_zero f]
      exact strictMonoOn_luceCdf hf_meas hf_pos le_rfl hepos.le hepos
    exact he ⟨hgt, luceCdf_lt_one hf_meas hf_pos hepos.le⟩
  have hIoc : ∀ {a b : ℝ}, 0 < a → a ≤ b → b < 1 →
      luceCondYMeasure f x (Ioc a b) = ((expMeasure (f x)).map (luceCdf f)) (Ioc a b) := by
    intro a b ha hab hb
    have hsub : Ioc a b ⊆ Icc (0 : ℝ) 1 := fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hint : IntervalIntegrable (fun y ↦ luceDensity f (x, y)) volume a b :=
      ((continuousOn_luceDensity_snd hf_meas hf_pos x).mono fun y hy ↦
        ⟨by linarith [hy.1], by linarith [hy.2]⟩).intervalIntegrable_of_Icc hab
    have hftc : ∫ y in a..b, luceDensity f (x, y) =
        Real.exp (-f x * luceCdfInv f a) - Real.exp (-f x * luceCdfInv f b) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun z ↦
          -Real.exp (-f x * luceCdfInv f z)) (fun y hy ↦ by
        rw [uIcc_of_le hab] at hy
        have hyo : y ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
        have h1 := ((hasDerivAt_luceCdfInv hf_meas hf_pos hyo).const_mul (-f x)).exp.neg
        convert h1 using 1; rw [luceDensity_def]; ring) hint]
      ring
    have hnn : 0 ≤ᵐ[volume.restrict (Ioc a b)] fun y ↦ luceDensity f (x, y) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      have hyo : y ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
      rw [luceDensity_def]
      refine div_nonneg (mul_nonneg hfx.le (Real.exp_pos _).le) ?_
      have hpos : 0 < ∫ t in (0 : ℝ)..1, f t * Real.exp (-f t * luceCdfInv f y) := by
        convert integral_mul_exp_neg_pos hf_meas hf_pos (luceCdfInv_pos hf_meas hf_pos hyo) using 1
        exact intervalIntegral.integral_congr fun t _ ↦ by ring_nf
      exact hpos.le
    rw [luceCondYMeasure_def, withDensity_apply _ measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hsub,
      ← ofReal_integral_eq_lintegral_ofReal
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hint) hnn,
      ← intervalIntegral.integral_of_le hab, hftc, Measure.map_apply hFmeas measurableSet_Ioc]
    have ha_pos := luceCdfInv_pos hf_meas hf_pos ⟨ha, hab.trans_lt hb⟩
    have hb_pos := luceCdfInv_pos hf_meas hf_pos ⟨ha.trans_le hab, hb⟩
    have hae_e : (luceCdf f ⁻¹' Ioc a b) =ᵐ[expMeasure (f x)]
        Ioc (luceCdfInv f a) (luceCdfInv f b) := by
      filter_upwards [TauCeti.Probability.ae_pos_expMeasure (f x)] with e he
      simp only [mem_preimage, mem_Ioc]
      conv_lhs =>
        rw [← luceCdf_luceCdfInv hf_meas hf_pos ⟨ha.le, hab.trans_lt hb⟩,
          ← luceCdf_luceCdfInv hf_meas hf_pos ⟨(ha.trans_le hab).le, hb⟩]
      rw [(strictMonoOn_luceCdf hf_meas hf_pos).lt_iff_lt ha_pos.le he.le,
        (strictMonoOn_luceCdf hf_meas hf_pos).le_iff_le he.le hb_pos.le]
    have hle_ab : luceCdfInv f a ≤ luceCdfInv f b :=
      (strictMonoOn_luceCdfInv hf_meas hf_pos).monotoneOn
        ⟨ha.le, hab.trans_lt hb⟩ ⟨(ha.trans_le hab).le, hb⟩ hab
    have hmeas_iic : ∀ t : ℝ, 0 ≤ t →
        expMeasure (f x) (Iic t) = ENNReal.ofReal (1 - Real.exp (-(f x * t))) := fun t ht ↦ by
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def, ← cdf_eq_real,
        cdf_expMeasure_eq hfx, ite_eq_left ht]
    rw [measure_congr hae_e,
      show Ioc (luceCdfInv f a) (luceCdfInv f b) = Iic (luceCdfInv f b) \ Iic (luceCdfInv f a) by
        ext e; simp,
      measure_sdiff (Iic_subset_Iic.mpr hle_ab) measurableSet_Iic.nullMeasurableSet
        (measure_ne_top _ _),
      hmeas_iic _ hb_pos.le, hmeas_iic _ ha_pos.le,
      ← ENNReal.ofReal_sub _ (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))]
    congr 1; simp only [neg_mul]; ring
  have hμ₁_univ : luceCondYMeasure f x univ = 1 := by
    have hsplit : luceCondYMeasure f x univ = luceCondYMeasure f x (Ioo (0 : ℝ) 1) := by
      rw [← union_compl_self (Ioo (0 : ℝ) 1), measure_union disjoint_compl_right
        measurableSet_Ioo.compl, hμ₁_compl, add_zero]
    have hμ₂_Ioo : ((expMeasure (f x)).map (luceCdf f)) (Ioo (0 : ℝ) 1) = 1 := by
      have h := measure_union (s₁ := Ioo (0 : ℝ) 1) (s₂ := (Ioo (0 : ℝ) 1)ᶜ) disjoint_compl_right
        measurableSet_Ioo.compl (μ := (expMeasure (f x)).map (luceCdf f))
      rw [union_compl_self, hμ₂_compl, add_zero, measure_univ] at h; exact h.symm
    let s : ℕ → Set ℝ := fun n ↦ Ioc (1 / ((n : ℝ) + 3)) (1 - 1 / ((n : ℝ) + 3))
    have hs_mono : Monotone s := fun m n hmn ↦ by
      have hinv := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (m : ℝ) + 3)
        (by exact_mod_cast Nat.add_le_add_right hmn 3 : (m : ℝ) + 3 ≤ (n : ℝ) + 3)
      exact Ioc_subset_Ioc hinv (by linarith)
    have hs_union : ⋃ n : ℕ, s n = Ioo (0 : ℝ) 1 := by
      ext y; simp only [mem_iUnion, mem_Ioc, mem_Ioo, s]
      refine ⟨fun ⟨n, h1, h2⟩ ↦ ⟨(by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 3)).trans h1,
          by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 3) by positivity]⟩, fun ⟨hy0, hy1⟩ ↦ ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (max y⁻¹ (1 - y)⁻¹)
      have h1y : 0 < 1 - y := sub_pos.mpr hy1
      refine ⟨n, ?_, ?_⟩
      · rw [div_lt_iff₀ (by positivity)]
        calc
          (1 : ℝ) = y * y⁻¹ := (mul_inv_cancel₀ hy0.ne').symm
          _ < y * ((n : ℝ) + 3) := mul_lt_mul_of_pos_left
            ((le_max_left _ _).trans_lt (lt_trans hn (by linarith))) hy0
      · have hlt : 1 / ((n : ℝ) + 3) < 1 - y := by
          rw [div_lt_iff₀ (by positivity)]
          calc
            (1 : ℝ) = (1 - y) * (1 - y)⁻¹ := (mul_inv_cancel₀ h1y.ne').symm
            _ < (1 - y) * ((n : ℝ) + 3) := mul_lt_mul_of_pos_left
              ((le_max_right _ _).trans_lt (lt_trans hn (by linarith))) h1y
        linarith
    rw [hsplit, ← hμ₂_Ioo, ← hs_union, hs_mono.measure_iUnion, hs_mono.measure_iUnion]
    refine iSup_congr fun n ↦ ?_
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 3) := by positivity
    have hle := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3)
      (by linarith [Nat.cast_nonneg (α := ℝ) n] : (3 : ℝ) ≤ (n : ℝ) + 3)
    exact hIoc hpos (by linarith) (by linarith)
  have _ : IsProbabilityMeasure (luceCondYMeasure f x) := ⟨hμ₁_univ⟩
  refine Measure.ext_of_Iic _ _ fun c ↦ ?_
  rcases le_or_gt c 0 with hc0 | hc0
  · have hsub : Iic c ⊆ (Ioo (0 : ℝ) 1)ᶜ := fun y hy hmem ↦ by
      have hy' : y ≤ c := hy; linarith [hmem.1]
    rw [measure_mono_null hsub hμ₁_compl, measure_mono_null hsub hμ₂_compl]
  · rcases lt_or_ge c 1 with hc1 | hc1
    · have hsplit : ∀ (ν : Measure ℝ), ν (Ioo (0 : ℝ) 1)ᶜ = 0 →
          ν (Iic c) = ν (Iic c ∩ Ioo (0 : ℝ) 1) := fun ν hcompl ↦ by
        have h := measure_inter_add_sdiff (Iic c) (t := Ioo (0 : ℝ) 1) measurableSet_Ioo (μ := ν)
        rw [measure_mono_null (sdiff_subset_compl (Iic c) (Ioo (0 : ℝ) 1)) hcompl,
          add_zero] at h
        exact h.symm
      let t : ℕ → Set ℝ := fun n ↦ Ioc (c / ((n : ℝ) + 2)) c
      have ht_mono : Monotone t := fun m n hmn ↦ Ioc_subset_Ioc
        (div_le_div_of_nonneg_left hc0.le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hmn 2)) le_rfl
      have ht_union : ⋃ n : ℕ, t n = Iic c ∩ Ioo (0 : ℝ) 1 := by
        ext y; simp only [mem_iUnion, mem_Ioc, mem_inter_iff, mem_Iic, mem_Ioo, t]
        refine ⟨fun ⟨n, h1, h2⟩ ↦ ⟨h2, (div_pos hc0 (by positivity)).trans h1, h2.trans_lt hc1⟩,
          fun ⟨hyc, hy0, _⟩ ↦ ?_⟩
        obtain ⟨n, hn⟩ := exists_nat_gt (c / y)
        refine ⟨n, ?_, hyc⟩
        rw [div_lt_iff₀ (by positivity)]
        calc
          c = y * (c / y) := (mul_div_cancel₀ c hy0.ne').symm
          _ < y * ((n : ℝ) + 2) := mul_lt_mul_of_pos_left (lt_trans hn (by linarith)) hy0
      rw [hsplit _ hμ₁_compl, hsplit _ hμ₂_compl, ← ht_union, ht_mono.measure_iUnion,
        ht_mono.measure_iUnion]
      exact iSup_congr fun n ↦ hIoc (div_pos hc0 (by positivity))
        (div_le_self hc0.le (by linarith [Nat.cast_nonneg (α := ℝ) n])) hc1
    · have h1 : ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], ν (Ioo (0 : ℝ) 1)ᶜ = 0 →
          ν (Iic c) = 1 := fun ν _ hcompl ↦ by
        have hsub : (Iic c)ᶜ ⊆ (Ioo (0 : ℝ) 1)ᶜ := fun y hy hmem ↦ hy (hmem.2.le.trans hc1)
        have h := measure_union (s₁ := Iic c) (s₂ := (Iic c)ᶜ) disjoint_compl_right
          measurableSet_Iic.compl (μ := ν)
        rw [union_compl_self, measure_mono_null hsub hcompl, add_zero, measure_univ] at h
        exact h.symm
      rw [h1 _ hμ₁_compl, h1 _ hμ₂_compl]

/-- **Theorem 1.4(c)**: `lucePermutonMeasure f` has density `luceDensity f` with respect to
Lebesgue measure on $[0, 1]^2$. -/
theorem lucePermutonMeasure_eq_withDensity {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t) :
    lucePermutonMeasure f =
      (volume.restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)).withDensity
        fun p ↦ ENNReal.ofReal (luceDensity f p) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, luceCdf f (p.2 / f p.1))
  have hφ : Measurable φ := measurable_fst.prodMk
    ((measurable_luceCdf hf_meas).comp (measurable_snd.div (hf_meas.comp measurable_fst)))
  have hρ_meas : Measurable (fun p ↦ ENNReal.ofReal (luceDensity f p)) :=
    (measurable_luceDensity hf_meas hf_pos).ennreal_ofReal
  ext A hA
  rw [lucePermutonMeasure_def, Measure.map_apply hφ hA, Measure.prod_apply (hφ hA),
    withDensity_apply _ hA, Measure.volume_eq_prod, ← Measure.prod_restrict,
    ← unitUniformMeasure_def, ← lintegral_indicator hA,
    lintegral_prod _ (hρ_meas.indicator hA).aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_mem_Ioo_unitUniformMeasure] with u hu
  have hAu : MeasurableSet (Prod.mk u ⁻¹' A) := hA.preimage (measurable_const.prodMk measurable_id)
  have hdiv_m : Measurable (fun e : ℝ ↦ e / f u) := measurable_id.div_const (f u)
  rw [show Prod.mk u ⁻¹' (φ ⁻¹' A) = (luceCdf f ∘ fun e ↦ e / f u) ⁻¹' (Prod.mk u ⁻¹' A) from rfl,
    ← Measure.map_apply ((measurable_luceCdf hf_meas).comp hdiv_m) hAu,
    ← Measure.map_map (measurable_luceCdf hf_meas) hdiv_m,
    expMeasure_scale_div (hf_pos u ⟨hu.1.le, hu.2⟩),
    ← luceCondYMeasure_eq_map_exp hf_meas hf_pos ⟨hu.1.le, hu.2⟩,
    luceCondYMeasure_def, withDensity_apply _ hAu, ← unitUniformMeasure_def,
    ← lintegral_indicator hAu]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : (u, y) ∈ A <;> simp [hy]

/-- **Lemma 3.6 (`lem: discrete Luce is permuton sample with fixed x-coordinates`)**:
for any $x_0, \dots, x_{n-1} \in [0, 1)$, sampling independent $Y_i$ from the conditional density
$\rho_f(x_i, \cdot)$ induces $\mathrm{Luce}(f(x_0), \dots, f(x_{n-1}))$. -/
theorem fixedXSample_luceDensity_eq_luceMeasure {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t) {n : ℕ} {x : Fin n → ℝ}
    (hx : ∀ i, x i ∈ Ico (0 : ℝ) 1) :
    let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
    (Measure.pi fun i : Fin n ↦ luceCondYMeasure f (x i)).map inducedPerm =
      luceMeasure (fun i ↦ f (x i)) := by
  dsimp only
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  have _ : ∀ i, IsProbabilityMeasure (expMeasure (f (x i))) := fun i ↦
    isProbabilityMeasure_expMeasure (hf_pos (x i) (hx i))
  have hFmeas : Measurable (luceCdf f) := measurable_luceCdf hf_meas
  have hcomp_m : Measurable (fun y : Fin n → ℝ ↦ fun i ↦ luceCdf f (y i)) :=
    measurable_pi_iff.mpr fun i ↦ hFmeas.comp (measurable_pi_apply i)
  rw [show (fun i : Fin n ↦ luceCondYMeasure f (x i)) =
      fun i : Fin n ↦ (expMeasure (f (x i))).map (luceCdf f) from
        funext fun i ↦ luceCondYMeasure_eq_map_exp hf_meas hf_pos (hx i),
    ← pi_map_coord _ _ (fun _ ↦ hFmeas), Measure.map_map measurable_inducedPerm hcomp_m]
  have hae : (inducedPerm ∘ fun y : Fin n → ℝ ↦ fun i ↦ luceCdf f (y i)) =ᵐ[
      Measure.pi fun i : Fin n ↦ expMeasure (f (x i))] inducedPerm := by
    filter_upwards [ae_pos_and_injective_expMeasure_pi (fun i ↦ hf_pos (x i) (hx i))] with y hy
    exact inducedPerm_comp_strictMonoOn hy.2 (fun i ↦ (hy.1 i).le)
      (strictMonoOn_luceCdf hf_meas hf_pos)
  rw [Measure.map_congr hae]
  exact map_inducedPerm_expMeasure_pi (fun i ↦ hf_pos (x i) (hx i))

/-! ### 5. Permuton Sampling as Random-Weight Luce (Theorem 1.4(b) and Lemma 3.1) -/

private lemma measurable_luceWeight_sorted {f : ℝ → ℝ} (hf_meas : Measurable f)
    {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Measurable (fun u : Fin n → ℝ ↦ luceWeight (fun i ↦ f (u (Tuple.sort u i))) σ) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  have hts : Measurable (Tuple.sort : (Fin n → ℝ) → Equiv.Perm (Fin n)) := by
    rw [show (Tuple.sort : (Fin n → ℝ) → Equiv.Perm (Fin n)) =
        (fun τ : Equiv.Perm (Fin n) ↦ τ⁻¹) ∘ inducedPerm from funext fun u ↦ by simp]
    exact measurable_from_top.comp measurable_inducedPerm
  have hsort : ∀ (i : Fin n), Measurable (fun u : Fin n → ℝ ↦ u (Tuple.sort u i)) := fun i ↦ by
    rw [show (fun u : Fin n → ℝ ↦ u (Tuple.sort u i)) = fun u ↦ ∑ τ : Equiv.Perm (Fin n),
        (Tuple.sort ⁻¹' {τ}).indicator (fun u ↦ u (τ i)) u from funext fun u ↦ by
      rw [Finset.sum_eq_single (Tuple.sort u)]
      · simp
      · intro τ _ hne; exact Set.indicator_of_notMem (by simp [hne.symm]) _
      · intro h; exact absurd (Finset.mem_univ _) h]
    exact Finset.measurable_sum _ fun τ _ ↦
      (measurable_pi_apply (τ i)).indicator (hts (measurableSet_singleton τ))
  simp only [luceWeight_def]
  exact Finset.measurable_prod _ fun k _ ↦ (hf_meas.comp (hsort (σ⁻¹ k))).div
    (Finset.measurable_sum _ fun j _ ↦ hf_meas.comp (hsort (σ⁻¹ j)))

private lemma integrable_luceWeight_sorted {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t) {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Integrable (fun u : Fin n → ℝ ↦ luceWeight (fun i ↦ f (u (Tuple.sort u i))) σ)
      (Measure.pi fun _ : Fin n ↦ unitUniformMeasure) := by
  refine Integrable.mono' (integrable_const (1 : ℝ))
    (measurable_luceWeight_sorted hf_meas σ).aestronglyMeasurable ?_
  filter_upwards [ae_mem_Ioo_pi_unitUniformMeasure] with u hu
  have hθ : ∀ i, 0 < f (u (Tuple.sort u i)) := fun i ↦ hf_pos _ ⟨(hu _).1.le, (hu _).2⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (luceWeight_nonneg hθ σ)]
  have hle := Finset.single_le_sum (fun τ _ ↦ luceWeight_nonneg hθ τ) (Finset.mem_univ σ)
  linarith [sum_luceWeight_eq_one hθ]

/-- **Lemma 3.1 (`lem: permuton sample is Luce with random weights`)**: the pattern probability of
$\sigma \in \mathfrak{S}_n$ under an $n$-point sample from the Luce permuton $\mu_f$ equals the
expectation of `luceWeight` evaluated at the sorted uniform weights $f(U_{(i)})$. -/
theorem unitSquareSamplePerm_lucePermuton_real_singleton {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t) (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    @Measure.real (Equiv.Perm (Fin n)) ⊤ (@unitSquareSamplePerm n (lucePermutonMeasure f) ⊤) {σ} =
      ∫ u, luceWeight (fun i ↦ f (u (Tuple.sort u i))) σ
        ∂(Measure.pi fun _ : Fin n ↦ unitUniformMeasure) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  have _ : MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, luceCdf f (p.2 / f p.1))
  have hφ : Measurable φ := measurable_fst.prodMk
    ((measurable_luceCdf hf_meas).comp (measurable_snd.div (hf_meas.comp measurable_fst)))
  let μU : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ unitUniformMeasure
  let μE : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ expMeasure 1
  let Ψ : (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ × ℝ :=
    fun p i ↦ (p.1 i, luceCdf f (p.2 i / f (p.1 i)))
  have hΨ : Measurable Ψ := measurable_pi_iff.mpr fun i ↦
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_luceCdf hf_meas).comp
        (((measurable_pi_apply i).comp measurable_snd).div
          (hf_meas.comp ((measurable_pi_apply i).comp measurable_fst))))
  have hpi_eq : (Measure.pi fun _ : Fin n ↦ lucePermutonMeasure f) = (μU.prod μE).map Ψ := by
    have hmp := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
      (fun _ ↦ unitUniformMeasure) (fun _ ↦ expMeasure 1)).symm
    have hφpi : Measurable (fun x : Fin n → ℝ × ℝ ↦ fun i ↦ φ (x i)) :=
      measurable_pi_iff.mpr fun i ↦ hφ.comp (measurable_pi_apply i)
    rw [lucePermutonMeasure_def, ← pi_map_coord _ _ (fun _ ↦ hφ), ← hmp.map_eq,
      Measure.map_map hφpi hmp.measurable]; rfl
  have hmeas_σ : MeasurableSet ((finPointPerm ∘ Ψ) ⁻¹' ({σ} : Set (Equiv.Perm (Fin n)))) :=
    (measurable_finPointPerm.comp hΨ) (measurableSet_singleton σ)
  have hcalc : (@unitSquareSamplePerm n (lucePermutonMeasure f) ⊤) {σ} =
      ∫⁻ u, ENNReal.ofReal (luceWeight (fun i ↦ f (u (Tuple.sort u i))) σ) ∂μU := by
    rw [unitSquareSamplePerm_def, hpi_eq, Measure.map_map measurable_finPointPerm hΨ,
      Measure.map_apply (measurable_finPointPerm.comp hΨ) (measurableSet_singleton σ),
      Measure.prod_apply hmeas_σ]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_mem_Ioo_pi_unitUniformMeasure.and
      (ae_injective_pi (fun _ ↦ unitUniformMeasure))] with u ⟨huIoo, _⟩
    let τ := Tuple.sort u
    let θ : Fin n → ℝ := fun i ↦ f (u (τ i))
    have hθ : ∀ i, 0 < θ i := fun i ↦ hf_pos _ ⟨(huIoo _).1.le, (huIoo _).2⟩
    have _ : ∀ i, IsProbabilityMeasure (expMeasure (θ i)) := fun i ↦
      isProbabilityMeasure_expMeasure (hθ i)
    let g : (Fin n → ℝ) → (Fin n → ℝ) := fun e i ↦ e (τ i) / θ i
    have hg_meas : Measurable g := by
      dsimp only [g]
      exact measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply (τ i)).div measurable_const
    have hg_map : μE.map g = Measure.pi fun i : Fin n ↦ expMeasure (θ i) := by
      have hdiv : Measurable (fun z : Fin n → ℝ ↦ fun i ↦ z i / θ i) :=
        measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).div measurable_const
      rw [show g = (fun z i ↦ z i / θ i) ∘ (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ)
            τ.symm) from funext fun e ↦ funext fun i ↦ by
          simp [g, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply],
        ← Measure.map_map hdiv (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) τ.symm).measurable,
        (measurePreserving_piCongrLeft (fun _ : Fin n ↦ expMeasure 1) τ.symm).map_eq,
        pi_map_coord _ (fun i z ↦ z / θ i) (fun i ↦ measurable_id.div measurable_const)]
      congr 1; funext i; exact expMeasure_scale_div (hθ i)
    have hae_g : ∀ᵐ e ∂μE, (∀ i, 0 < g e i) ∧ Function.Injective (g e) := by
      have h1 := ae_pos_and_injective_expMeasure_pi hθ
      rw [← hg_map] at h1
      have hset : MeasurableSet {y : Fin n → ℝ | (∀ i, 0 < y i) ∧ Function.Injective y} := by
        have hinj_m : MeasurableSet {y : Fin n → ℝ | Function.Injective y} := by
          rw [show {y : Fin n → ℝ | Function.Injective y} =
              ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≠ j), {y : Fin n → ℝ | y i ≠ y j} by
            ext y; simp [Function.Injective]; grind]
          exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
            MeasurableSet.iInter fun _ ↦
              (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl
        rw [show {y : Fin n → ℝ | (∀ i, 0 < y i) ∧ Function.Injective y} =
            (⋂ i : Fin n, {y : Fin n → ℝ | (0 : ℝ) < y i}) ∩ {y : Fin n → ℝ | Function.Injective y}
            by ext y; simp]
        exact (MeasurableSet.iInter fun i ↦ measurableSet_lt measurable_const
          (measurable_pi_apply i)).inter hinj_m
      exact (ae_map_iff hg_meas.aemeasurable hset).mp h1
    have hae_slice : (Prod.mk u ⁻¹' ((finPointPerm ∘ Ψ) ⁻¹' {σ})) =ᵐ[μE]
        (inducedPerm ∘ g) ⁻¹' {σ} := by
      filter_upwards [hae_g] with e ⟨hgpos, hginj⟩
      simp only [mem_preimage, mem_singleton_iff, Function.comp_apply, Ψ]
      have hy_inj : Function.Injective (fun i ↦ luceCdf f (e i / f (u i))) := fun a b hab ↦
        τ⁻¹.injective (hginj ((strictMonoOn_luceCdf hf_meas hf_pos).injOn
          (hgpos (τ⁻¹ a)).le (hgpos (τ⁻¹ b)).le (by simpa [g, θ] using hab)))
      rw [finPointPerm_eq_inducedPerm_sort (X := Ψ (u, e)) hy_inj,
        show (fun r ↦ (Ψ (u, e) (Tuple.sort (fun i ↦ (Ψ (u, e) i).1) r)).2) =
          luceCdf f ∘ g e from funext fun r ↦ by simp [Ψ, g, θ, τ],
        inducedPerm_comp_strictMonoOn hginj (fun i ↦ (hgpos i).le)
          (strictMonoOn_luceCdf hf_meas hf_pos)]
    rw [measure_congr hae_slice, ← Measure.map_apply (measurable_inducedPerm.comp hg_meas)
      (measurableSet_singleton σ), ← Measure.map_map measurable_inducedPerm hg_meas,
      hg_map, map_inducedPerm_expMeasure_pi hθ, luceMeasure_singleton]
  rw [Measure.real, hcalc]
  have hnn : 0 ≤ᵐ[μU] fun u ↦ luceWeight (fun i ↦ f (u (Tuple.sort u i))) σ := by
    filter_upwards [ae_mem_Ioo_pi_unitUniformMeasure] with u hu
    exact luceWeight_nonneg (fun i ↦ hf_pos _ ⟨(hu _).1.le, (hu _).2⟩) σ
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_luceWeight_sorted hf_meas hf_pos σ) hnn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]

/-- **Theorem 1.4(b) (`eq: Luce pattern densities`)**:
$\mathbb{P}(\sigma_{n,\mu_f} = \sigma) = n! \int_{0 < u_0 < \dots < u_{n-1} < 1}
\mathrm{Luce}(f(u_0), \dots, f(u_{n-1}))(\sigma)\, du$. -/
theorem lucePermuton_pattern_density {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t) (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    @Measure.real (Equiv.Perm (Fin n)) ⊤ (@unitSquareSamplePerm n (lucePermutonMeasure f) ⊤) {σ} =
      (n.factorial : ℝ) *
        ∫ u in {u : Fin n → ℝ | StrictMono u ∧ ∀ i, u i ∈ Ioo (0 : ℝ) 1},
          luceWeight (fun i ↦ f (u i)) σ ∂(Measure.pi fun _ : Fin n ↦ volume) := by
  rw [unitSquareSamplePerm_lucePermuton_real_singleton hf_meas hf_pos n σ]
  let μU : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ unitUniformMeasure
  let S : Equiv.Perm (Fin n) → Set (Fin n → ℝ) := fun τ ↦
    {u | StrictMono (u ∘ τ) ∧ ∀ i, u i ∈ Ioo (0 : ℝ) 1}
  have hS_meas : ∀ τ : Equiv.Perm (Fin n), MeasurableSet (S τ) := fun τ ↦ by
    rw [show S τ = ((fun u : Fin n → ℝ ↦ fun i ↦ u (τ i)) ⁻¹' {y | StrictMono y}) ∩
        ⋂ i : Fin n, (fun u : Fin n → ℝ ↦ u i) ⁻¹' Ioo (0 : ℝ) 1 by
      ext u; simp [S, Function.comp_def]]
    exact (measurableSet_strictMono_fin.preimage
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (τ i))).inter
      (MeasurableSet.iInter fun i ↦ measurableSet_Ioo.preimage (measurable_pi_apply i))
  have hsort_of_mem : ∀ {τ : Equiv.Perm (Fin n)} {u : Fin n → ℝ},
      u ∈ S τ → Tuple.sort u = τ := fun {τ u} hu ↦ by
    have hinj : Function.Injective u := fun a b hab ↦
      τ.symm.injective (hu.1.injective (by simpa using hab))
    have hsm : StrictMono (fun k ↦ u ((τ⁻¹)⁻¹ k)) := fun a b hab ↦ by
      simpa using hu.1 hab
    have := congrArg Inv.inv ((inducedPerm_eq_iff hinj τ⁻¹).mpr hsm)
    simpa using this
  have hdisj : Pairwise fun τ₁ τ₂ ↦ Disjoint (S τ₁) (S τ₂) := fun τ₁ τ₂ hne ↦
    Set.disjoint_left.mpr fun u h1 h2 ↦ hne ((hsort_of_mem h1).symm.trans (hsort_of_mem h2))
  have hunion_ae : (⋃ τ : Equiv.Perm (Fin n), S τ) =ᵐ[μU] univ := by
    filter_upwards [ae_mem_Ioo_pi_unitUniformMeasure.and
      (ae_injective_pi (fun _ ↦ unitUniformMeasure))] with u ⟨huIoo, huInj⟩
    simp only [mem_iUnion, mem_univ]
    exact iff_true_intro ⟨Tuple.sort u,
      (Tuple.monotone_sort u).strictMono_of_injective (huInj.comp (Tuple.sort u).injective), huIoo⟩
  have hsplit : ∫ u, luceWeight (fun i ↦ f (u (Tuple.sort u i))) σ ∂μU =
      ∑ τ : Equiv.Perm (Fin n), ∫ u in S τ, luceWeight (fun i ↦ f (u (Tuple.sort u i))) σ ∂μU := by
    rw [← setIntegral_univ, ← setIntegral_congr_set hunion_ae,
      integral_iUnion_fintype hS_meas hdisj
        (fun _ ↦ (integrable_luceWeight_sorted hf_meas hf_pos σ).integrableOn)]
  rw [hsplit]
  have hpiece : ∀ τ : Equiv.Perm (Fin n),
      ∫ u in S τ, luceWeight (fun i ↦ f (u (Tuple.sort u i))) σ ∂μU =
        ∫ u in S 1, luceWeight (fun i ↦ f (u i)) σ ∂μU := fun τ ↦ by
    rw [setIntegral_congr_fun (hS_meas τ) fun u hu ↦ by rw [hsort_of_mem hu]]
    let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) τ.symm
    have heval : ∀ u, e u = u ∘ τ := fun u ↦ funext fun i ↦ by
      simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
    have hpre : e ⁻¹' S 1 = S τ := by
      ext u; simp only [mem_preimage, mem_ofPred_eq, S, Equiv.Perm.coe_one, Function.comp_id, heval]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun i ↦ by simpa [Function.comp_apply] using h2 (τ⁻¹ i)⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, fun i ↦ h2 (τ i)⟩⟩
    have hset_int := (measurePreserving_piCongrLeft (fun _ : Fin n ↦ unitUniformMeasure)
      τ.symm).setIntegral_preimage_emb e.measurableEmbedding
        (fun u ↦ luceWeight (fun i ↦ f (u i)) σ) (S 1)
    rw [hpre] at hset_int
    rw [← hset_int]
    exact setIntegral_congr_fun (hS_meas τ) fun u _ ↦ by rw [heval]; rfl
  simp_rw [hpiece, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  congr 1
  have hμU_eq : μU = (Measure.pi fun _ : Fin n ↦ volume).restrict
      (univ.pi fun _ : Fin n ↦ Ioo (0 : ℝ) 1) := by
    dsimp only [μU]; rw [pi_restrict_univ_pi]; congr 1; funext _; exact unitUniformMeasure_eq_Ioo
  have hsub1 : S 1 ⊆ univ.pi (fun _ : Fin n ↦ Ioo (0 : ℝ) 1) := fun u hu i _ ↦ hu.2 i
  rw [hμU_eq, Measure.restrict_restrict (hS_meas 1), inter_eq_left.mpr hsub1,
    show S 1 = {u : Fin n → ℝ | StrictMono u ∧ ∀ i, u i ∈ Ioo (0 : ℝ) 1} by ext u; simp [S]]

/-- Expectation of any function $g : \mathfrak{S}_n \to \mathbb{R}$ under a Luce permuton sample
equals the averaged Luce expectation over sorted uniform weights (Lemma 3.1). -/
theorem integral_unitSquareSamplePerm_lucePermuton {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t) (n : ℕ) (g : Equiv.Perm (Fin n) → ℝ) :
    (let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
      ∫ σ, g σ ∂(@unitSquareSamplePerm n (lucePermutonMeasure f) ⊤)) =
      ∫ u, (let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
        ∫ σ, g σ ∂luceMeasure (fun i ↦ f (u (Tuple.sort u i))))
        ∂(Measure.pi fun _ : Fin n ↦ unitUniformMeasure) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  have _ : MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩
  have _ : IsProbabilityMeasure (lucePermutonMeasure f) :=
    (isPermuton_lucePermutonMeasure hf_meas hf_pos).isProbabilityMeasure
  let ν := @unitSquareSamplePerm n (lucePermutonMeasure f) ⊤
  have hLHS : ∫ σ, g σ ∂ν = ∑ σ : Equiv.Perm (Fin n), ν.real {σ} * g σ := by
    have _ : IsFiniteMeasure (Measure.sum fun σ : Equiv.Perm (Fin n) ↦ ν {σ} • Measure.dirac σ) :=
      by rw [ν.sum_smul_dirac]; infer_instance
    conv_lhs => rw [← ν.sum_smul_dirac]
    rw [integral_sum_measure Integrable.of_finite, tsum_fintype]
    exact Finset.sum_congr rfl fun σ _ ↦ by
      rw [integral_smul_measure, integral_dirac, smul_eq_mul, Measure.real]
  rw [hLHS]; dsimp only [ν]
  simp_rw [unitSquareSamplePerm_lucePermuton_real_singleton hf_meas hf_pos n, ← integral_mul_const]
  have hsum_int : ∀ s : Finset (Equiv.Perm (Fin n)),
      Integrable (fun u ↦ ∑ σ ∈ s, luceWeight (fun i ↦ f (u (Tuple.sort u i))) σ * g σ)
        (Measure.pi fun _ : Fin n ↦ unitUniformMeasure) ∧
      (∑ σ ∈ s, ∫ u, luceWeight (fun i ↦ f (u (Tuple.sort u i))) σ * g σ
          ∂(Measure.pi fun _ : Fin n ↦ unitUniformMeasure)) =
        ∫ u, (∑ σ ∈ s, luceWeight (fun i ↦ f (u (Tuple.sort u i))) σ * g σ)
          ∂(Measure.pi fun _ : Fin n ↦ unitUniformMeasure) := by
    classical
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      have ha_int := (integrable_luceWeight_sorted hf_meas hf_pos a).mul_const (g a)
      exact ⟨ha_int.add ih.1, by rw [integral_add ha_int ih.1, ih.2]⟩
  rw [(hsum_int Finset.univ).2]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_Ioo_pi_unitUniformMeasure] with u hu
  exact (integral_luceMeasure (fun i ↦ hf_pos _ ⟨(hu _).1.le, (hu _).2⟩) g).symm

/-- Expected LIS of a Luce permuton sample equals the averaged `luceExpectedLIS` over sorted
uniform weights (Lemma 3.1 specialized to `Equiv.Perm.lis`). -/
theorem lucePermuton_expectedLIS_eq {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t) (n : ℕ) :
    (let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
      ∫ σ, (σ.lis : ℝ) ∂(@unitSquareSamplePerm n (lucePermutonMeasure f) ⊤)) =
      ∫ u, luceExpectedLIS (fun i ↦ f (u (Tuple.sort u i)))
        ∂(Measure.pi fun _ : Fin n ↦ unitUniformMeasure) := by
  simp_rw [luceExpectedLIS_def]
  exact integral_unitSquareSamplePerm_lucePermuton hf_meas hf_pos n (fun σ ↦ (σ.lis : ℝ))

/-! ### 6. Sukhatme Weights Example (Example 1.5) -/

/-- **Example 1.5 (Sukhatme CDF)**: for $f(t) = 1 - t$ and $x > 0$,
$F(x) = \frac{x - 1 + e^{-x}}{x}$. -/
theorem sukhatme_luceCdf {x : ℝ} (hx : 0 < x) :
    luceCdf (fun t ↦ 1 - t) x = (x - 1 + Real.exp (-x)) / x := by
  rw [luceCdf_def]
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ x⁻¹ * Real.exp (-x * (1 - s))) (Real.exp (-x * (1 - t))) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ -x * (1 - s)) x t := by
      convert ((hasDerivAt_id t).const_sub (1 : ℝ)).const_mul (-x) using 1
      · funext s; simp
      · ring
    convert h1.exp.const_mul x⁻¹ using 1; field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one, sub_zero]
  field_simp; ring

/-- **Example 1.5 (`eq: Sukhatme density`)**: for $f(t) = 1 - t$, $x \in [0, 1)$, and
$y \in (0, 1)$, writing $\varphi = F^{-1}(y)$,
$\rho_f(x, y) = \frac{(1 - x) \varphi^2 e^{x \varphi}}{e^\varphi - \varphi - 1}$. -/
theorem sukhatme_luceDensity {x y : ℝ} (_hx : x ∈ Ico (0 : ℝ) 1) (hy : y ∈ Ioo (0 : ℝ) 1) :
    let φ := luceCdfInv (fun t ↦ 1 - t) y
    luceDensity (fun t ↦ 1 - t) (x, y) =
      ((1 - x) * φ ^ 2 * Real.exp (x * φ)) / (Real.exp φ - φ - 1) := by
  intro φ
  have hφ : 0 < φ := luceCdfInv_pos (by fun_prop) (fun t ht ↦ sub_pos.mpr ht.2) hy
  have hden_pos : 0 < Real.exp φ - φ - 1 := by linarith [Real.add_one_lt_exp hφ.ne']
  rw [luceDensity_def]
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ (((1 - s) * φ + 1) * Real.exp (-(1 - s) * φ)) / φ ^ 2)
        ((1 - t) * Real.exp (-(1 - t) * φ)) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ ↦ (1 - s) * φ + 1) (-φ) t := by
      convert (((hasDerivAt_id t).const_sub (1 : ℝ)).mul_const φ).add_const 1 using 1
      · funext s; simp
      · ring
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(1 - s) * φ))
        (φ * Real.exp (-(1 - t) * φ)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ -(1 - s) * φ) φ t := by
        convert (((hasDerivAt_id t).const_sub (1 : ℝ)).neg).mul_const φ using 1
        · funext s; simp
        · ring
      convert h1.exp using 1; ring
    convert (hlin.mul hexp).div_const (φ ^ 2) using 1; field_simp; ring
  have hval : ∫ t in (0 : ℝ)..1, (1 - t) * Real.exp (-(1 - t) * φ) =
      (1 - (φ + 1) * Real.exp (-φ)) / φ ^ 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    simp only [sub_self, zero_mul, zero_add, neg_zero, Real.exp_zero, mul_one, sub_zero, one_mul,
      neg_mul]; ring
  change ((1 - x) * Real.exp (-(1 - x) * φ)) /
      (∫ t in (0 : ℝ)..1, (1 - t) * Real.exp (-(1 - t) * φ)) =
    ((1 - x) * φ ^ 2 * Real.exp (x * φ)) / (Real.exp φ - φ - 1)
  rw [hval]
  have hnum_exp : Real.exp (-(1 - x) * φ) * Real.exp φ = Real.exp (x * φ) := by
    rw [← Real.exp_add]; congr 1; ring
  have hden_exp : (1 - (φ + 1) * Real.exp (-φ)) * Real.exp φ = Real.exp φ - φ - 1 := by
    have he : Real.exp (-φ) * Real.exp φ = 1 := by rw [← Real.exp_add]; simp
    calc
      (1 - (φ + 1) * Real.exp (-φ)) * Real.exp φ
        = Real.exp φ - (φ + 1) * (Real.exp (-φ) * Real.exp φ) := by ring
      _ = Real.exp φ - φ - 1 := by rw [he]; ring
  have hden1_ne : (1 - (φ + 1) * Real.exp (-φ)) ≠ 0 := fun h0 ↦ by
    have : (1 - (φ + 1) * Real.exp (-φ)) * Real.exp φ = 0 := by rw [h0, zero_mul]
    linarith [hden_exp, hden_pos]
  rw [div_div_eq_mul_div, div_eq_div_iff hden1_ne hden_pos.ne']
  apply mul_right_cancel₀ (Real.exp_pos φ).ne'
  calc
    (1 - x) * Real.exp (-(1 - x) * φ) * φ ^ 2 * (Real.exp φ - φ - 1) * Real.exp φ
      = (1 - x) * φ ^ 2 * (Real.exp (-(1 - x) * φ) * Real.exp φ) * (Real.exp φ - φ - 1) := by ring
    _ = (1 - x) * φ ^ 2 * Real.exp (x * φ) * ((1 - (φ + 1) * Real.exp (-φ)) * Real.exp φ) := by
      rw [hnum_exp, hden_exp]
    _ = (1 - x) * φ ^ 2 * Real.exp (x * φ) * (1 - (φ + 1) * Real.exp (-φ)) * Real.exp φ := by ring

end Papers.arxiv_2610_30382
