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

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Papers.arxiv_2610_30382.AppendixLemmas
public import Papers.arxiv_2610_30382.Defs
public import Papers.arxiv_2610_30382.ExponentialAndLuce
public import Papers.arxiv_2610_30382.SuperuniformityAndUpperBound
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Coupling of Discrete and Continuous Luce Models (Proposition 3.7)

This module formalizes Proposition 3.7 (`prop: coupling discrete and continuous`) from Section 3 of
Borga and Dubach, *The longest increasing subsequences of Luce permutations and permutons*
(`arXiv:2610.30382`):

* `prefixSet`: the 0-indexed prefix set $\{i \in \mathrm{Fin}\, n : i < \lfloor (1-\varepsilon) n
  \rfloor\}$.
* `coupling_discrete_and_continuous`: couples $\tau_n \sim \mathrm{Luce}(\boldsymbol{\theta}^{(n)}
  (f))$ and $\sigma_{n,\mu_f} \sim \mathrm{Sample}_n(\mu_f)$ via the almost-maximal exponential
  coupling of Lemma A.2 and the uniform order-statistic DKW bound of Corollary A.4.
-/

public section

namespace Papers.arxiv_2610_30382

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators ProbabilityTheory

/-! ### Measurability, Product-Measure, and Extension Utilities -/

private noncomputable def extIcoC (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  by classical exact if t ∈ Ico (0 : ℝ) 1 then f t else 1

private lemma extIcoC_of_mem {f : ℝ → ℝ} {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    extIcoC f t = f t := by classical simp [extIcoC, ht]

private lemma extIcoC_pos {f : ℝ → ℝ} (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t) (t : ℝ) :
    0 < extIcoC f t := by
  classical dsimp only [extIcoC]; split_ifs with ht; exacts [hf_pos t ht, zero_lt_one]

private lemma measurable_extIcoC {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ico (0 : ℝ) 1)) :
    Measurable (extIcoC f) := by
  classical
  refine measurable_of_isOpen fun U hU ↦ ?_
  obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.mp
    (hU.preimage (continuousOn_iff_continuous_domRestrict.mp hf_cont))
  have hpre : extIcoC f ⁻¹' U = (V ∩ Ico (0 : ℝ) 1) ∪
      (if (1 : ℝ) ∈ U then (Ico (0 : ℝ) 1)ᶜ else ∅) := by
    ext t; simp only [mem_preimage, mem_union, mem_inter_iff]
    by_cases ht : t ∈ Ico (0 : ℝ) 1
    · rw [extIcoC_of_mem ht]
      have hmem : t ∈ V ↔ f t ∈ U := by
        simpa using congrArg (fun s : Set (Ico (0 : ℝ) 1) ↦ (⟨t, ht⟩ : Ico (0 : ℝ) 1) ∈ s) hV_eq
      split_ifs <;> simp [ht, hmem]
    · simp only [extIcoC, ite_eq_right_iff.mpr (fun h ↦ absurd h ht)]
      split_ifs with h1 <;> simp [ht, h1]
  rw [hpre]; refine (hV_open.measurableSet.inter measurableSet_Ico).union ?_
  split_ifs; exacts [measurableSet_Ico.compl, MeasurableSet.empty]

private lemma luceCdf_extIcoC (f : ℝ → ℝ) (x : ℝ) : luceCdf (extIcoC f) x = luceCdf f x := by
  rw [luceCdf_def, luceCdf_def, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_set Ioo_ae_eq_Ioc.symm, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by rw [extIcoC_of_mem ⟨ht.1.le, ht.2⟩]

private lemma lucePermutonMeasure_extIcoC (f : ℝ → ℝ) :
    lucePermutonMeasure (extIcoC f) = lucePermutonMeasure f := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  rw [lucePermutonMeasure_def, lucePermutonMeasure_def]
  refine Measure.map_congr ?_
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae ae_mem_Ioo_unitUniformMeasure]
    with p hp
  rw [extIcoC_of_mem ⟨hp.1.le, hp.2⟩, luceCdf_extIcoC]

private lemma measurable_tupleSortC (n : ℕ) :
    let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
    Measurable (Tuple.sort : (Fin n → ℝ) → Equiv.Perm (Fin n)) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  rw [show (Tuple.sort : (Fin n → ℝ) → Equiv.Perm (Fin n)) =
      (fun τ : Equiv.Perm (Fin n) ↦ τ⁻¹) ∘ inducedPerm from funext fun u ↦ by simp]
  exact measurable_from_top.comp measurable_inducedPerm

private lemma measurable_orderStatC {n : ℕ} (i : Fin n) :
    Measurable (fun u : Fin n → ℝ ↦ u (Tuple.sort u i)) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  have hts : Measurable (Tuple.sort : (Fin n → ℝ) → Equiv.Perm (Fin n)) := measurable_tupleSortC n
  rw [show (fun u : Fin n → ℝ ↦ u (Tuple.sort u i)) = fun u ↦ ∑ τ : Equiv.Perm (Fin n),
      (Tuple.sort ⁻¹' {τ}).indicator (fun u ↦ u (τ i)) u from funext fun u ↦ by
    rw [Finset.sum_eq_single (Tuple.sort u)]
    · simp
    · intro τ _ hne; exact Set.indicator_of_notMem (by simp [hne.symm]) _
    · intro h; exact absurd (Finset.mem_univ _) h]
  exact Finset.measurable_sum _ fun τ _ ↦
    (measurable_pi_apply (τ i)).indicator (hts (by trivial))

private lemma measurable_filter_finsetC {α : Type*} [MeasurableSpace α] {n : ℕ}
    {P : Fin n → α → Prop} [∀ i a, Decidable (P i a)]
    (hP : ∀ i, MeasurableSet {a : α | P i a}) :
    let _ : MeasurableSpace (Finset (Fin n)) := ⊤
    Measurable (fun a : α ↦ Finset.univ.filter fun i : Fin n ↦ P i a) := by
  let _ : MeasurableSpace (Finset (Fin n)) := ⊤
  refine measurable_to_countable' fun S ↦ ?_
  rw [show (fun a : α ↦ Finset.univ.filter fun i : Fin n ↦ P i a) ⁻¹' {S} =
      (⋂ i ∈ S, {a : α | P i a}) ∩ (⋂ i ∈ Finset.univ \ S, {a : α | ¬ P i a}) by
    ext a; simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, Finset.mem_sdiff,
      Finset.mem_univ, true_and, mem_ofPred_eq, Finset.ext_iff, Finset.mem_filter]
    exact ⟨fun h ↦ ⟨fun i hi ↦ (h i).mpr hi, fun i hiS hP' ↦ hiS ((h i).mp hP')⟩,
      fun ⟨h1, h2⟩ i ↦ ⟨fun hP' ↦ by_contra fun hiS ↦ h2 i hiS hP', fun hiS ↦ h1 i hiS⟩⟩]
  exact (Finset.measurableSet_biInter _ fun i _ ↦ hP i).inter
    (Finset.measurableSet_biInter _ fun i _ ↦ (hP i).compl)

private lemma measurable_restrictedTupleLIS_compC {α : Type*} [MeasurableSpace α] {n : ℕ}
    {Y : α → Fin n → ℝ} (hY : Measurable Y) {S : α → Finset (Fin n)}
    (hS : @Measurable _ _ _ ⊤ S) :
    Measurable (fun a : α ↦ restrictedTupleLIS (Y a) (S a)) := by
  let _ : MeasurableSpace (Finset (Fin n)) := ⊤
  refine measurable_to_countable' fun k ↦ ?_
  rw [show (fun a : α ↦ restrictedTupleLIS (Y a) (S a)) ⁻¹' {k} =
      ⋃ T : Finset (Fin n), (S ⁻¹' {T} ∩ {a : α | restrictedTupleLIS (Y a) T = k}) by
    ext a; simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun hk ↦ ⟨S a, rfl, hk⟩, fun ⟨T, hEq, hk⟩ ↦ hEq.symm ▸ hk⟩]
  refine MeasurableSet.iUnion fun T ↦ (hS (by trivial)).inter ?_
  simp_rw [restrictedTupleLIS_def]
  have hproj : Measurable (fun a : α ↦ restrictTuple (Y a) T) := by
    rw [show (fun a : α ↦ restrictTuple (Y a) T) = fun a j ↦ Y a (T.orderEmbOfFin rfl j) from
      funext fun a ↦ funext fun j ↦ restrictTuple_apply (Y a) T j]
    exact measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply _).comp hY
  exact (measurable_seqLIS.comp hproj) (measurableSet_singleton k)

private lemma measurable_withDensity_ofRealC {α : Type*} [MeasurableSpace α]
    {F : α → ℝ → ℝ} (hF : Measurable (Function.uncurry F)) :
    Measurable (fun a : α ↦ volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (F a x)) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  rw [show (fun a : α ↦ (volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (F a x)) s) =
      fun a : α ↦ ∫⁻ x : ℝ, s.indicator (fun y ↦ ENNReal.ofReal (F a y)) x ∂volume from
    funext fun a ↦ by rw [withDensity_apply _ hs, lintegral_indicator hs]]
  have hprod : Measurable (fun p : α × ℝ ↦ s.indicator (fun y ↦ ENNReal.ofReal (F p.1 y)) p.2) := by
    rw [show (fun p : α × ℝ ↦ s.indicator (fun y ↦ ENNReal.ofReal (F p.1 y)) p.2) =
        (Set.univ ×ˢ s).indicator (fun p : α × ℝ ↦ ENNReal.ofReal (F p.1 p.2)) from
      funext fun ⟨a, x⟩ ↦ by by_cases hx : x ∈ s <;> simp [hx]]
    exact hF.ennreal_ofReal.indicator (MeasurableSet.univ.prod hs)
  exact hprod.lintegral_prod_right'

private lemma measurable_prod_measureC {α : Type*} [MeasurableSpace α]
    {μ ν : α → Measure ℝ} [∀ a, IsFiniteMeasure (μ a)] [∀ a, IsFiniteMeasure (ν a)]
    (hμ : Measurable μ) (hν : Measurable ν) : Measurable (fun a : α ↦ (μ a).prod (ν a)) := by
  refine Measurable.measure_of_isPiSystem generateFrom_prod.symm isPiSystem_prod ?_ ?_
  · rintro _ ⟨A, hA, B, hB, rfl⟩; simp_rw [Measure.prod_prod]
    exact ((Measure.measurable_coe hA).comp hμ).mul ((Measure.measurable_coe hB).comp hν)
  · simp_rw [← Set.univ_prod_univ, Measure.prod_prod]
    exact ((Measure.measurable_coe MeasurableSet.univ).comp hμ).mul
      ((Measure.measurable_coe MeasurableSet.univ).comp hν)

private lemma measurable_pi_measureC {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {n : ℕ} {μ : Fin n → α → Measure β} [∀ i a, IsProbabilityMeasure (μ i a)]
    (hμ : ∀ i, Measurable (μ i)) :
    Measurable (fun a : α ↦ Measure.pi fun i : Fin n ↦ μ i a) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_pi.symm isPiSystem_pi ?_
  rintro _ ⟨s, hs, rfl⟩; simp_rw [Measure.pi_pi]
  exact Finset.measurable_prod _ fun i _ ↦ (Measure.measurable_coe (hs i trivial)).comp (hμ i)

private lemma pi_map_coordC {n : ℕ} {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Fin n → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    (g : Fin n → α → β) (hg : ∀ i, Measurable (g i)) :
    (Measure.pi μ).map (fun x i ↦ g i (x i)) = Measure.pi fun i ↦ (μ i).map (g i) := by
  have _ : ∀ i, SigmaFinite ((μ i).map (g i)) := fun i ↦ by
    have _ : IsProbabilityMeasure ((μ i).map (g i)) :=
      (Measure.isProbabilityMeasure_map_iff (hg i).aemeasurable).mpr inferInstance
    infer_instance
  exact Measure.pi_map_pi (μ := μ) fun i ↦ (hg i).aemeasurable

private lemma pi_map_comp_embC {m n : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Fin n → Measure α) [∀ i, IsProbabilityMeasure (μ i)] (e : Fin m ↪ Fin n) :
    (Measure.pi μ).map (fun x : Fin n → α ↦ fun k : Fin m ↦ x (e k)) =
      Measure.pi fun k : Fin m ↦ μ (e k) :=
  (((iIndepFun_pi (μ := μ) (fun _ ↦ aemeasurable_id)).precomp e.injective).hasLaw_pi
    (fun k ↦ (measurePreserving_eval μ (e k)).hasLaw)).map_eq

private lemma cond_pi_univ_piC {n : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Fin n → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    (D : Fin n → Set α) (hpos : Measure.pi μ (univ.pi D) ≠ 0) :
    (Measure.pi μ)[| univ.pi D] = Measure.pi fun i ↦ (μ i)[| D i] := by
  have hne : ∀ i, μ i (D i) ≠ 0 := fun i hi ↦
    hpos (by rw [Measure.pi_pi]; exact Finset.prod_eq_zero (Finset.mem_univ i) hi)
  have _ : ∀ i, IsProbabilityMeasure ((μ i)[| D i]) := fun i ↦ cond_isProbabilityMeasure (hne i)
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [ProbabilityTheory.cond, smul_apply, smul_eq_mul,
    Measure.restrict_apply (MeasurableSet.univ_pi hs), ← Set.pi_inter_distrib, Measure.pi_pi,
    Measure.pi_pi, ENNReal.prod_inv_distrib fun i _ j _ _ ↦ Or.inr (measure_ne_top _ _),
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [ProbabilityTheory.cond, smul_apply, smul_eq_mul, Measure.restrict_apply (hs i)]

private lemma integral_finset_sum_realC {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  have h : ∀ t : Finset ι, (∀ i ∈ t, Integrable (f i) μ) →
      Integrable (fun a ↦ ∑ i ∈ t, f i a) μ ∧
        ∫ a, (∑ i ∈ t, f i a) ∂μ = ∑ i ∈ t, ∫ a, f i a ∂μ := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | @insert b t hb ih =>
      intro ht; have hbi := ht b (Finset.mem_insert_self b t)
      have ⟨hti, hteq⟩ := ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)
      simp_rw [Finset.sum_insert hb]
      exact ⟨hbi.add hti, by rw [integral_add hbi hti, hteq]⟩
  exact (h s hf).2

private lemma sum_mul_sqrt_le_sqrt_sumC {ι : Type*} (s : Finset ι) {w c : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hc : ∀ i ∈ s, 0 ≤ c i) (hsum : ∑ i ∈ s, w i = 1) :
    ∑ i ∈ s, w i * Real.sqrt (c i) ≤ Real.sqrt (∑ i ∈ s, w i * c i) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun i ↦ Real.sqrt (w i)) (fun i ↦ Real.sqrt (w i) * Real.sqrt (c i))
  have hL : (∑ i ∈ s, Real.sqrt (w i) * (Real.sqrt (w i) * Real.sqrt (c i))) =
      ∑ i ∈ s, w i * Real.sqrt (c i) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hw i hi)]
  have hR1 : (∑ i ∈ s, (Real.sqrt (w i)) ^ 2) = 1 :=
    (Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (hw i hi)).trans hsum
  have hR2 : (∑ i ∈ s, (Real.sqrt (w i) * Real.sqrt (c i)) ^ 2) = ∑ i ∈ s, w i * c i :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [mul_pow, Real.sq_sqrt (hw i hi), Real.sq_sqrt (hc i hi)]
  rw [hL, hR1, hR2, one_mul] at hcs
  exact (Real.le_sqrt (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (Real.sqrt_nonneg _))
    (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (hc i hi))).mpr hcs

private lemma restrictedLIS_inducedPerm_eqC {n : ℕ} {y : Fin n → ℝ}
    (hy : Function.Injective y) (S : Finset (Fin n)) :
    restrictedLIS (inducedPerm y) S = restrictedTupleLIS y S := by
  have hinj : Function.Injective (restrictTuple y S) := fun a b hab ↦
    (S.orderEmbOfFin rfl).injective (hy (by simpa only [restrictTuple_apply] using hab))
  rw [restrictedLIS_def, subPerm_inducedPerm hy S, ← seqLIS_eq_lis_inducedPerm hinj,
    restrictedTupleLIS_def]

private lemma integrable_bounded_natC {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {Z : α → ℕ} (hZ : Measurable Z) {M : ℕ} (hZM : ∀ x, Z x ≤ M) :
    Integrable (fun x ↦ (Z x : ℝ)) μ :=
  (integrable_const (M : ℝ)).mono' (measurable_from_top.comp hZ).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]; exact Nat.cast_le.mpr (hZM x))

private lemma measurableSet_injective_finC (n : ℕ) :
    MeasurableSet {y : Fin n → ℝ | Function.Injective y} := by
  rw [show {y : Fin n → ℝ | Function.Injective y} =
      ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≠ j), {y : Fin n → ℝ | y i ≠ y j} by
    ext y; simp [Function.Injective]; grind]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
    (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl

private lemma split_good_integral_leC {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {G : Set α} (hG : MeasurableSet G) {g : α → ℝ}
    (hg : Integrable g μ) {B M : ℝ} (hB : 0 ≤ B)
    (hgood : ∀ a ∈ G, g a ≤ B) (hbad : ∀ a, g a ≤ M) :
    ∫ a, g a ∂μ ≤ B + M * μ.real Gᶜ := by
  have hpt : ∀ a, g a ≤ B + M * Set.indicator Gᶜ (fun _ ↦ (1 : ℝ)) a := fun a ↦ by
    by_cases ha : a ∈ G
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr ha), mul_zero, add_zero]
      exact hgood a ha
    · rw [Set.indicator_of_mem (Set.mem_compl ha), mul_one]; linarith [hbad a]
  calc
    ∫ a, g a ∂μ ≤ ∫ a, (B + M * Set.indicator Gᶜ (fun _ ↦ (1 : ℝ)) a) ∂μ :=
      integral_mono hg
        ((integrable_const B).add (((integrable_const (1 : ℝ)).indicator hG.compl).const_mul M)) hpt
    _ = B + M * μ.real Gᶜ := by
      rw [integral_add (integrable_const B)
          (((integrable_const (1 : ℝ)).indicator hG.compl).const_mul M),
        integral_const, probReal_univ, one_smul, integral_const_mul,
        integral_indicator_const (1 : ℝ) hG.compl, smul_eq_mul, mul_one]

private lemma exists_const_of_ge_threshold {a g : ℕ → ℝ} {N₀ : ℕ} {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hg2 : 0 < g 2) (hg_mono : ∀ n, 2 ≤ n → g 2 ≤ g n)
    (hbig : ∀ n, N₀ ≤ n → a n ≤ C₀ * g n) (hsmall : ∀ n, 2 ≤ n → n < N₀ → a n ≤ (N₀ : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, 2 ≤ n → a n ≤ C * g n := by
  refine ⟨max C₀ ((N₀ : ℝ) / g 2), lt_of_lt_of_le hC₀ (le_max_left _ _), fun n hn2 ↦ ?_⟩
  by_cases hn : N₀ ≤ n
  · exact (hbig n hn).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (hg2.le.trans (hg_mono n hn2)))
  · calc
      a n ≤ (N₀ : ℝ) := hsmall n hn2 (Nat.lt_of_not_ge hn)
      _ = ((N₀ : ℝ) / g 2) * g 2 := (div_mul_cancel₀ _ hg2.ne').symm
      _ ≤ max C₀ ((N₀ : ℝ) / g 2) * g n :=
          mul_le_mul (le_max_right _ _) (hg_mono n hn2) hg2.le (le_trans hC₀.le (le_max_left _ _))

private lemma log_ge_one_of_ge_three {n : ℕ} (hn3 : 3 ≤ n) : (1 : ℝ) ≤ Real.log (n : ℝ) := by
  refine (Real.le_log_iff_exp_le (Nat.cast_pos.mpr (by omega))).mpr ?_
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  linarith [Real.exp_one_lt_d9]

/-! ### Proposition 3.7: Prefix Set and Exponential Coupling Helpers -/

/-- The 0-indexed prefix set $\{i \in \mathrm{Fin}\, n : i < \lfloor (1 - \varepsilon) n \rfloor\}$,
corresponding to $[(1 - \varepsilon) n]$ in Proposition 3.7. -/
noncomputable def prefixSet (n : ℕ) (ε : ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ i.val < ⌊(1 - ε) * (n : ℝ)⌋₊

lemma prefixSet_def (n : ℕ) (ε : ℝ) :
    prefixSet n ε = Finset.univ.filter fun i : Fin n ↦ i.val < ⌊(1 - ε) * (n : ℝ)⌋₊ := by rfl

private lemma expCouplingR_eq (δ η : ℝ) :
    expCouplingR δ η = (1 / η) * ((1 - Real.log (2 * δ)) / (1 - Real.log (2 * δ) + Real.log η)) :=
  expCouplingR_def δ η

private lemma expCouplingMeasure_eq (θ θ' δ : ℝ) :
    expCouplingMeasure θ θ' δ =
      ((volume.withDensity fun x ↦
          ENNReal.ofReal (max 0 ((if 0 ≤ x then θ * Real.exp (-θ * x) else 0) - 2 * δ))).map
        (fun x ↦ (x, x))) +
      ENNReal.ofReal ((expCouplingDelta θ δ)⁻¹) •
        ((volume.withDensity fun x ↦ ENNReal.ofReal
            ((if 0 ≤ x then θ * Real.exp (-θ * x) else 0) -
              max 0 ((if 0 ≤ x then θ * Real.exp (-θ * x) else 0) - 2 * δ))).prod
          (volume.withDensity fun x ↦ ENNReal.ofReal
            ((if 0 ≤ x then θ' * Real.exp (-θ' * x) else 0) -
              max 0 ((if 0 ≤ x then θ * Real.exp (-θ * x) else 0) - 2 * δ)))) :=
  expCouplingMeasure_def θ θ' δ

private lemma expCouplingCondDensity_eq (θ δ x : ℝ) :
    expCouplingCondDensity θ δ x =
      ((if 0 ≤ x then θ * Real.exp (-θ * x) else 0) -
        max 0 ((if 0 ≤ x then θ * Real.exp (-θ * x) else 0) - 2 * δ)) /
      expCouplingDelta θ δ :=
  expCouplingCondDensity_def θ δ x

private lemma expCouplingCondDensitySnd_eq (θ θ' δ x : ℝ) :
    expCouplingCondDensitySnd θ θ' δ x =
      ((if 0 ≤ x then θ' * Real.exp (-θ' * x) else 0) -
        max 0 ((if 0 ≤ x then θ * Real.exp (-θ * x) else 0) - 2 * δ)) /
      expCouplingDelta θ δ :=
  expCouplingCondDensitySnd_def θ θ' δ x

private lemma mem_prefixSet_div_lt {n : ℕ} {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1)
    {i : Fin n} (hi : i ∈ prefixSet n ε) : (i : ℝ) / (n : ℝ) < 1 - ε := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i)
  have hlt : (i.val : ℝ) < (⌊(1 - ε) * (n : ℝ)⌋₊ : ℝ) :=
    Nat.cast_lt.mpr (Finset.mem_filter.mp hi).2
  have hfl : (⌊(1 - ε) * (n : ℝ)⌋₊ : ℝ) ≤ (1 - ε) * (n : ℝ) :=
    Nat.floor_le (mul_nonneg (by linarith [hε.2]) (Nat.cast_nonneg n))
  exact (div_lt_iff₀ (Nat.cast_pos.mpr hn)).mpr (hlt.trans_le hfl)

private lemma exists_lipschitz_and_lower_on_compact {f : ℝ → ℝ}
    (hf_c1 : ContDiffOn ℝ 1 f (Ico (0 : ℝ) 1)) (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t)
    (hf_le : ∀ t ∈ Ico (0 : ℝ) 1, f t ≤ 1) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ∃ (η M : ℝ), η ∈ Ioo (0 : ℝ) (1 / 2) ∧ 1 ≤ M ∧
      (∀ t ∈ Icc (0 : ℝ) (1 - ε / 2), f t ∈ Icc η 1) ∧
      (∀ x ∈ Icc (0 : ℝ) (1 - ε / 2), ∀ y ∈ Icc (0 : ℝ) (1 - ε / 2),
        |f x - f y| ≤ M * |x - y|) := by
  let K : Set ℝ := Icc (0 : ℝ) (1 - ε / 2)
  have hK_sub : K ⊆ Ico (0 : ℝ) 1 := fun t ht ↦ ⟨ht.1, by linarith [ht.2, hε.1]⟩
  have hK_ne : K.Nonempty := ⟨0, le_rfl, by linarith [hε.2]⟩
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn hK_ne (hf_c1.continuousOn.mono hK_sub)
  obtain ⟨t₁, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hK_ne
    (((hf_c1.continuousOn_derivWithin (uniqueDiffOn_Ico 0 1) le_rfl).mono hK_sub).abs)
  refine ⟨min (1 / 4 : ℝ) (f t₀), max 1 |derivWithin f (Ico (0 : ℝ) 1) t₁|,
    ⟨lt_min (by norm_num) (hf_pos t₀ (hK_sub ht₀)), (min_le_left _ _).trans_lt (by norm_num)⟩,
    le_max_left _ _, fun t ht ↦ ⟨(min_le_right _ _).trans (hmin ht), hf_le t (hK_sub ht)⟩,
    fun x hx y hy ↦ ?_⟩
  simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ ((hf_c1.differentiableOn one_ne_zero t (hK_sub ht)).hasDerivWithinAt).mono hK_sub)
    (fun t ht ↦ by rw [Real.norm_eq_abs]; exact (hmax ht).trans (le_max_right _ _))
    (convex_Icc _ _) hy hx

private lemma exists_coupling_threshold {η M ε : ℝ} (hη : η ∈ Ioo (0 : ℝ) (1 / 2))
    (hM : 1 ≤ M) (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ n : ℕ, N₀ ≤ n →
      let δ := M * (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ))
      δ ∈ Ioo (0 : ℝ) (η / 2) ∧ 2 * δ ≤ η ^ 2 ∧
        Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ) ≤ ε / 2 := by
  have hM_pos : 0 < M := zero_lt_one.trans_le hM
  have hlog_div : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).congr fun n ↦ by simp
  have hsqrt0 : Tendsto (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hlog_div
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ))
      atTop (𝓝 0) :=
    hsqrt0.congr' (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact Real.sqrt_div (Real.log_nonneg (Nat.one_le_cast.mpr hn)) _)
  let c : ℝ := min (min (η / 2) (η ^ 2 / 2)) (M * (ε / 2))
  have hc_pos : 0 < c := lt_min (lt_min (by linarith [hη.1]) (by nlinarith [hη.1]))
    (mul_pos hM_pos (by linarith [hε.1]))
  have hM_tend : Tendsto (fun n : ℕ ↦ M * (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ)))
      atTop (𝓝 0) := by simpa using tendsto_const_nhds.mul hsqrt
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hM_tend.eventually (gt_mem_nhds hc_pos))
  refine ⟨max 3 N₁, le_max_left _ _, fun n hn ↦ ?_⟩
  have hn3 : 3 ≤ n := (le_max_left _ _).trans hn
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlt : M * (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) < c :=
    hN₁ n ((le_max_right _ _).trans hn)
  exact ⟨⟨by positivity, hlt.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩,
    by linarith [hlt.trans_le ((min_le_left _ _).trans (min_le_right _ _))],
    le_of_mul_le_mul_left (hlt.trans_le (min_le_right _ _)).le hM_pos⟩

private lemma expCouplingR_bounds {η δ : ℝ} (hη : η ∈ Ioo (0 : ℝ) (1 / 2))
    (hδ : δ ∈ Ioo (0 : ℝ) (η / 2)) (hδ2 : 2 * δ ≤ η ^ 2) :
    1 ≤ expCouplingR δ η ∧ expCouplingR δ η ≤ 2 / η := by
  have hlogη_neg : Real.log η < 0 := Real.log_neg hη.1 (hη.2.trans (by norm_num))
  have hlog2δ_le : Real.log (2 * δ) ≤ 2 * Real.log η :=
    (Real.log_le_log (by linarith [hδ.1]) hδ2).trans (by rw [Real.log_pow]; norm_num)
  have hden_pos : 0 < 1 - Real.log (2 * δ) + Real.log η := by linarith
  rw [expCouplingR_eq]
  constructor
  · have h1 : 1 ≤ 1 / η := (one_le_div hη.1).mpr (hη.2.le.trans (by norm_num))
    have h2 : 1 ≤ (1 - Real.log (2 * δ)) / (1 - Real.log (2 * δ) + Real.log η) :=
      (one_le_div hden_pos).mpr (by linarith)
    nlinarith
  · have h2 : (1 - Real.log (2 * δ)) / (1 - Real.log (2 * δ) + Real.log η) ≤ 2 :=
      (div_le_iff₀ hden_pos).mpr (by linarith)
    exact (mul_le_mul_of_nonneg_left h2 (one_div_nonneg.mpr hη.1.le)).trans_eq (by ring)

private lemma measurable_expMeasure_comp {α : Type*} [MeasurableSpace α]
    {g : α → ℝ} (hg : Measurable g) : Measurable (fun a : α ↦ expMeasure (g a)) := by
  rw [show (fun a : α ↦ expMeasure (g a)) = fun a ↦
      volume.withDensity fun x : ℝ ↦
        ENNReal.ofReal (if 0 ≤ x then g a * Real.exp (-(g a * x)) else 0) from
    funext fun a ↦ by
      rw [TauCeti.Probability.expMeasure_eq_withDensity]
      congr 1; funext x; rw [exponentialPDF_eq]]
  exact measurable_withDensity_ofRealC (Measurable.ite (measurableSet_Ici.preimage measurable_snd)
    ((hg.comp measurable_fst).mul (((hg.comp measurable_fst).mul measurable_snd).neg.exp))
    measurable_const)

private lemma measurable_expCouplingMeasure_snd {α : Type*} [MeasurableSpace α]
    {θ δ : ℝ} (hθ : 0 < θ) {g : α → ℝ} (hg : Measurable g) (hg_pos : ∀ a, 0 < g a) :
    Measurable (fun a : α ↦ expCouplingMeasure θ (g a) δ) := by
  simp_rw [expCouplingMeasure_eq]
  let f₁ : ℝ → ℝ := fun x ↦ if 0 ≤ x then θ * Real.exp (-θ * x) else 0
  let h : ℝ → ℝ := fun x ↦ max 0 (f₁ x - 2 * δ)
  let μ₁ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (f₁ x - h x)
  let μ₂ : α → Measure ℝ := fun a ↦ volume.withDensity fun x ↦
    ENNReal.ofReal ((if 0 ≤ x then g a * Real.exp (-g a * x) else 0) - h x)
  have hh_m : Measurable h := measurable_const.max
    ((Measurable.ite measurableSet_Ici
      (measurable_const.mul (measurable_const.mul measurable_id).exp) measurable_const).sub
      measurable_const)
  have hfin : ∀ (r : ℝ), 0 < r → IsFiniteMeasure (volume.withDensity fun x ↦
      ENNReal.ofReal ((if 0 ≤ x then r * Real.exp (-r * x) else 0) - h x)) := fun r hr ↦ ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    refine (lintegral_mono fun x ↦ ?_).trans_lt
      (by rw [lintegral_exponentialPDF_eq_one hr]; exact ENNReal.one_lt_top)
    rw [exponentialPDF_eq]; dsimp only [h]; split_ifs with hx
    · exact ENNReal.ofReal_le_ofReal (by
        rw [show -(r * x) = -r * x by ring]; linarith [le_max_left (0 : ℝ) (f₁ x - 2 * δ)])
    · simp⟩
  have _ : IsFiniteMeasure μ₁ := hfin θ hθ
  have _ : ∀ a, IsFiniteMeasure (μ₂ a) := fun a ↦ hfin (g a) (hg_pos a)
  have hμ₂_m : Measurable μ₂ := measurable_withDensity_ofRealC
    ((Measurable.ite (measurableSet_Ici.preimage measurable_snd)
      ((hg.comp measurable_fst).mul (((hg.comp measurable_fst).neg.mul measurable_snd).exp))
      measurable_const).sub (hh_m.comp measurable_snd))
  have hprod_m := measurable_prod_measureC (μ := fun _ : α ↦ μ₁) measurable_const hμ₂_m
  refine measurable_const.add (Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_)
  simp_rw [smul_apply, smul_eq_mul]
  exact measurable_const.mul ((Measure.measurable_coe hs).comp hprod_m)

private lemma coupling_unmatched_lis_bound {n : ℕ} {ε η δ : ℝ}
    (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) (hδ : δ ∈ Ioo (0 : ℝ) (η / 2))
    (hR_ge : 1 ≤ expCouplingR δ η) {θ θ' : Fin n → ℝ}
    (hθ : ∀ i ∈ prefixSet n ε, θ i ∈ Icc η 1) (hθ' : ∀ i ∈ prefixSet n ε, θ' i ∈ Icc η 1)
    (hdiff : ∀ i ∈ prefixSet n ε, |θ i - θ' i| ≤ δ)
    (μ : Fin n → Measure (ℝ × ℝ)) [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i ∈ prefixSet n ε, μ i = expCouplingMeasure (θ i) (θ' i) δ) (useSnd : Bool) :
    let P := Measure.pi μ
    let coord : ℝ × ℝ → ℝ := if useSnd then Prod.snd else Prod.fst
    let R0 : ℝ := if useSnd then 2 * expCouplingR δ η else expCouplingR δ η
    let Iun : (Fin n → ℝ × ℝ) → Finset (Fin n) :=
      fun p ↦ by classical exact (prefixSet n ε).filter fun i ↦ (p i).1 ≠ (p i).2
    ∫ p, (restrictedTupleLIS (fun i ↦ coord (p i)) (Iun p) : ℝ) ∂P ≤
      2 * Real.exp 1 * Real.sqrt R0 * Real.sqrt (∫ p, ((Iun p).card : ℝ) ∂P) := by
  classical
  intro P coord R0 Iun
  have hR0_ge : 1 ≤ R0 := by dsimp only [R0]; split_ifs <;> linarith
  have hcoord_m : Measurable coord := by
    dsimp only [coord]; split_ifs; exacts [measurable_snd, measurable_fst]
  obtain ⟨hg_nn, hg_meas, hg_int⟩ := expCouplingMajorant_is_density hη hδ
  let E : Finset (Fin n) → Set (Fin n → ℝ × ℝ) := fun S ↦ {p | Iun p = S}
  have hE_rect : ∀ S ∈ (prefixSet n ε).powerset, E S = univ.pi (fun i : Fin n ↦
      if i ∈ S then {q : ℝ × ℝ | q.1 ≠ q.2}
      else if i ∈ prefixSet n ε then {q : ℝ × ℝ | q.1 = q.2} else univ) := fun S hS ↦ by
    have hS_sub : S ⊆ prefixSet n ε := Finset.mem_powerset.mp hS
    ext p; simp only [E, mem_ofPred_eq, Set.mem_pi, mem_univ, true_implies]
    refine ⟨fun hEq i ↦ ?_, fun hp ↦ ?_⟩
    · split_ifs with hiS hiP
      · rw [← hEq] at hiS; exact (Finset.mem_filter.mp hiS).2
      · exact by_contra fun hne ↦ hiS (hEq ▸ Finset.mem_filter.mpr ⟨hiP, hne⟩)
      · trivial
    · ext i; simp only [Iun, Finset.mem_filter]
      refine ⟨fun ⟨hiP, hne⟩ ↦ by_contra fun hiS ↦ ?_, fun hiS ↦ ?_⟩
      · have hpi := hp i; simp only [hiS, hiP, ↓reduceIte] at hpi; exact hne hpi
      · have hpi := hp i; simp only [hiS, ↓reduceIte] at hpi; exact ⟨hS_sub hiS, hpi⟩
  have hE_meas : ∀ S ∈ (prefixSet n ε).powerset, MeasurableSet (E S) := fun S hS ↦ by
    rw [hE_rect S hS]; refine MeasurableSet.univ_pi fun i ↦ ?_
    split_ifs
    · exact (isOpen_ne_fun continuous_fst continuous_snd).measurableSet
    · exact (isClosed_eq continuous_fst continuous_snd).measurableSet
    · exact MeasurableSet.univ
  have hdisj : ((prefixSet n ε).powerset : Set (Finset (Fin n))).PairwiseDisjoint E :=
    fun _ _ _ _ hST ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hST (h1.symm.trans h2)
  have huniv : (⋃ S ∈ (prefixSet n ε).powerset, E S) = Set.univ := by
    ext p; simp only [mem_iUnion, Finset.mem_powerset, E, mem_ofPred_eq, mem_univ, iff_true]
    exact ⟨Iun p, Finset.filter_subset _ _, rfl⟩
  have hIun_m : @Measurable _ _ _ ⊤ Iun := by
    let _ : MeasurableSpace (Finset (Fin n)) := ⊤
    rw [show Iun = fun p ↦ Finset.univ.filter fun i : Fin n ↦
        i ∈ prefixSet n ε ∧ (p i).1 ≠ (p i).2 from funext fun p ↦ by ext i; simp [Iun]]
    exact measurable_filter_finsetC fun i ↦ (MeasurableSet.const _).inter
      (isOpen_ne_fun (continuous_fst.comp (continuous_apply i))
        (continuous_snd.comp (continuous_apply i))).measurableSet
  have hZ_int : Integrable (fun p ↦ (restrictedTupleLIS (fun i ↦ coord (p i)) (Iun p) : ℝ)) P :=
    integrable_bounded_natC (measurable_restrictedTupleLIS_compC
      (measurable_pi_iff.mpr fun i ↦ hcoord_m.comp (measurable_pi_apply i)) hIun_m) fun p ↦ by
      rw [restrictedTupleLIS_def]
      exact (seqLIS_le_card _).trans (by simpa using Finset.card_le_univ (Iun p))
  have hcard_int : Integrable (fun p ↦ ((Iun p).card : ℝ)) P :=
    integrable_bounded_natC (by
      let _ : MeasurableSpace (Finset (Fin n)) := ⊤
      exact (measurable_from_top (f := Finset.card)).comp hIun_m)
      fun p ↦ by simpa using Finset.card_le_univ (Iun p)
  have hpiece : ∀ S ∈ (prefixSet n ε).powerset,
      ∫ p in E S, (restrictedTupleLIS (fun i ↦ coord (p i)) (Iun p) : ℝ) ∂P ≤
        P.real (E S) * (2 * Real.exp 1 * Real.sqrt R0 * Real.sqrt (S.card : ℝ)) := fun S hS ↦ by
    have hS_sub : S ⊆ prefixSet n ε := Finset.mem_powerset.mp hS
    rw [setIntegral_congr_fun (hE_meas S hS) fun p hp ↦ by rw [show Iun p = S from hp]]
    by_cases hPE : P (E S) = 0
    · rw [Measure.restrict_eq_zero.mpr hPE, integral_zero_measure,
        Measure.real, hPE, ENNReal.toReal_zero, zero_mul]
    · have hPE_pos : 0 < P.real (E S) := ENNReal.toReal_pos hPE (measure_ne_top P _)
      rw [show ∫ p in E S, (restrictedTupleLIS (fun i ↦ coord (p i)) S : ℝ) ∂P =
          P.real (E S) * ∫ p, (restrictedTupleLIS (fun i ↦ coord (p i)) S : ℝ) ∂(P[| E S]) by
        rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
          ← measureReal_def, ← mul_assoc, mul_inv_cancel₀ hPE_pos.ne', one_mul]]
      refine mul_le_mul_of_nonneg_left ?_ hPE_pos.le
      let D : Fin n → Set (ℝ × ℝ) := fun i ↦ if i ∈ S then {q : ℝ × ℝ | q.1 ≠ q.2}
        else if i ∈ prefixSet n ε then {q : ℝ × ℝ | q.1 = q.2} else univ
      have hD_ne : ∀ i, μ i (D i) ≠ 0 := fun i hi ↦ hPE (by
        rw [hE_rect S hS, Measure.pi_pi]; exact Finset.prod_eq_zero (Finset.mem_univ i) hi)
      have _ : ∀ i, IsProbabilityMeasure ((μ i)[| D i]) := fun i ↦
        cond_isProbabilityMeasure (hD_ne i)
      let e : Fin S.card ↪ Fin n := (S.orderEmbOfFin rfl).toEmbedding
      let proj : (Fin n → ℝ × ℝ) → (Fin S.card → ℝ) := fun p k ↦ coord (p (e k))
      have hproj_m : Measurable proj :=
        measurable_pi_iff.mpr fun k ↦ hcoord_m.comp (measurable_pi_apply (e k))
      have h1m : Measurable (fun (p : Fin n → ℝ × ℝ) (k : Fin S.card) ↦ p (e k)) :=
        measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (e k)
      have h2m : Measurable (fun (z : Fin S.card → ℝ × ℝ) (k : Fin S.card) ↦ coord (z k)) :=
        measurable_pi_iff.mpr fun k ↦ hcoord_m.comp (measurable_pi_apply k)
      have hproj_law : (P[| E S]).map proj = Measure.pi fun k : Fin S.card ↦
          ((expCouplingMeasure (θ (e k)) (θ' (e k)) δ)[| {q : ℝ × ℝ | q.1 ≠ q.2}]).map coord := by
        rw [show P[| E S] = Measure.pi fun i ↦ (μ i)[| D i] by
            rw [hE_rect S hS]; exact cond_pi_univ_piC μ D (by rwa [← hE_rect S hS]),
          show proj = (fun z k ↦ coord (z k)) ∘ (fun p k ↦ p (e k)) from rfl,
          ← Measure.map_map h2m h1m, pi_map_comp_embC _ e,
          pi_map_coordC _ (fun _ ↦ coord) (fun _ ↦ hcoord_m)]
        congr 1; funext k
        have hekS : e k ∈ S := Finset.orderEmbOfFin_mem S rfl k
        simp only [D, hekS, ↓reduceIte, hμ (e k) (hS_sub hekS)]
      have hint_eq : ∫ p, (restrictedTupleLIS (fun i ↦ coord (p i)) S : ℝ) ∂(P[| E S]) =
          ∫ y, (seqLIS y : ℝ) ∂((P[| E S]).map proj) := by
        rw [integral_map (f := fun y ↦ (seqLIS y : ℝ)) hproj_m.aemeasurable
          (measurable_from_top.comp measurable_seqLIS).aestronglyMeasurable]
        refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
        dsimp only; rw [restrictedTupleLIS_def]; congr 2; funext k; exact restrictTuple_apply _ S k
      rw [hint_eq, hproj_law]
      let g_raw : Fin S.card → ℝ → ℝ := fun k ↦ if useSnd then
        expCouplingCondDensitySnd (θ (e k)) (θ' (e k)) δ else expCouplingCondDensity (θ (e k)) δ
      let g_i : Fin S.card → ℝ → ℝ := fun k x ↦ max 0 (g_raw k x)
      have hwd : ∀ k : Fin S.card,
          ((expCouplingMeasure (θ (e k)) (θ' (e k)) δ)[| {q : ℝ × ℝ | q.1 ≠ q.2}]).map coord =
            volume.withDensity (fun x ↦ ENNReal.ofReal (g_i k x)) := fun k ↦ by
        have hek : e k ∈ prefixSet n ε := hS_sub (Finset.orderEmbOfFin_mem S rfl k)
        have hraw : ((expCouplingMeasure (θ (e k)) (θ' (e k)) δ)[| {q : ℝ × ℝ | q.1 ≠ q.2}]).map
            coord = volume.withDensity (fun x ↦ ENNReal.ofReal (g_raw k x)) := by
          cases useSnd
          · exact expCouplingMeasure_cond_fst_eq hη hδ (hθ _ hek) (hθ' _ hek) (hdiff _ hek)
          · exact expCouplingMeasure_cond_snd_eq hη hδ (hθ _ hek) (hθ' _ hek) (hdiff _ hek)
        rw [hraw]; congr 1; funext x; dsimp only [g_i]
        rcases le_total 0 (g_raw k x) with h | h
        · rw [max_eq_right h]
        · rw [max_eq_left h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
      have hgi_m : ∀ k : Fin S.card, Measurable (g_i k) := fun k ↦ by
        have h1 : ∀ r : ℝ, Measurable (fun x : ℝ ↦ if 0 ≤ x then r * Real.exp (-r * x) else 0) :=
          fun r ↦ Measurable.ite measurableSet_Ici
            (measurable_const.mul (measurable_const.mul measurable_id).exp) measurable_const
        refine measurable_const.max ?_
        cases useSnd
        · rw [show g_raw k = fun x ↦ ((if 0 ≤ x then θ (e k) * Real.exp (-θ (e k) * x) else 0) -
              max 0 ((if 0 ≤ x then θ (e k) * Real.exp (-θ (e k) * x) else 0) - 2 * δ)) /
              expCouplingDelta (θ (e k)) δ from funext fun x ↦ expCouplingCondDensity_eq ..]
          exact ((h1 _).sub (measurable_const.max ((h1 _).sub measurable_const))).div_const _
        · rw [show g_raw k = fun x ↦ ((if 0 ≤ x then θ' (e k) * Real.exp (-θ' (e k) * x) else 0) -
              max 0 ((if 0 ≤ x then θ (e k) * Real.exp (-θ (e k) * x) else 0) - 2 * δ)) /
              expCouplingDelta (θ (e k)) δ from funext fun x ↦ expCouplingCondDensitySnd_eq ..]
          exact ((h1 _).sub (measurable_const.max ((h1 _).sub measurable_const))).div_const _
      have hgi_int : ∀ k : Fin S.card, ∫ x, g_i k x = 1 := fun k ↦ by
        have hekS : e k ∈ S := Finset.orderEmbOfFin_mem S rfl k
        have hek : e k ∈ prefixSet n ε := hS_sub hekS
        have _ := isProbabilityMeasure_expCouplingMeasure hη hδ (hθ _ hek) (hθ' _ hek) (hdiff _ hek)
        have _ := cond_isProbabilityMeasure (by
          simpa only [D, hekS, ↓reduceIte, hμ _ hek] using hD_ne (e k))
        have hprob_c : IsProbabilityMeasure
            (((expCouplingMeasure (θ (e k)) (θ' (e k)) δ)[| {q : ℝ × ℝ | q.1 ≠ q.2}]).map coord) :=
          (Measure.isProbabilityMeasure_map_iff hcoord_m.aemeasurable).mpr inferInstance
        have hu := hprob_c.measure_univ
        rw [hwd k, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
        rw [integral_eq_lintegral_of_nonneg_ae (f := g_i k) (ae_of_all _ fun _ ↦ le_max_left _ _)
          (hgi_m k).aestronglyMeasurable, hu, ENNReal.toReal_one]
      have hgi_dom : ∀ k x, g_i k x ≤ R0 * expCouplingMajorant δ η x := fun k x ↦ by
        have hek : e k ∈ prefixSet n ε := hS_sub (Finset.orderEmbOfFin_mem S rfl k)
        refine max_le (mul_nonneg (zero_le_one.trans hR0_ge) (hg_nn x)) ?_
        cases useSnd
        · exact expCouplingCondDensity_le hη hδ (hθ _ hek) x
        · exact expCouplingCondDensitySnd_le hη hδ (hθ _ hek) (hθ' _ hek) (hdiff _ hek) x
      simp_rw [hwd]
      exact (lis_expectation_le_of_density_le (m := S.card) hR0_ge hgi_m
        (fun _ _ ↦ le_max_left _ _) hgi_int hg_meas hg_nn hg_int hgi_dom).trans_eq
        (by rw [Real.sqrt_mul (zero_le_one.trans hR0_ge)]; ring)
  have hsum_P : ∑ S ∈ (prefixSet n ε).powerset, P.real (E S) = 1 := by
    have h1 := measure_biUnion_finset (μ := P) hdisj hE_meas
    rw [huniv, measure_univ] at h1
    have h2 : (∑ S ∈ (prefixSet n ε).powerset, P (E S)).toReal = 1 := by rw [← h1]; simp
    rwa [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top P _] at h2
  have hcard_sum : ∑ S ∈ (prefixSet n ε).powerset, P.real (E S) * (S.card : ℝ) =
      ∫ p, ((Iun p).card : ℝ) ∂P := by
    rw [← setIntegral_univ, ← huniv,
      integral_biUnion_finset _ hE_meas hdisj (fun _ _ ↦ hcard_int.integrableOn)]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [setIntegral_congr_fun (hE_meas S hS) (fun p hp ↦ by rw [show Iun p = S from hp]),
      setIntegral_const, smul_eq_mul]
  calc
    ∫ p, (restrictedTupleLIS (fun i ↦ coord (p i)) (Iun p) : ℝ) ∂P
      = ∑ S ∈ (prefixSet n ε).powerset,
          ∫ p in E S, (restrictedTupleLIS (fun i ↦ coord (p i)) (Iun p) : ℝ) ∂P := by
        rw [← setIntegral_univ, ← huniv,
          integral_biUnion_finset _ hE_meas hdisj (fun _ _ ↦ hZ_int.integrableOn)]
    _ ≤ ∑ S ∈ (prefixSet n ε).powerset,
          P.real (E S) * (2 * Real.exp 1 * Real.sqrt R0 * Real.sqrt (S.card : ℝ)) :=
        Finset.sum_le_sum hpiece
    _ = 2 * Real.exp 1 * Real.sqrt R0 *
          ∑ S ∈ (prefixSet n ε).powerset, P.real (E S) * Real.sqrt (S.card : ℝ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ 2 * Real.exp 1 * Real.sqrt R0 *
          Real.sqrt (∑ S ∈ (prefixSet n ε).powerset, P.real (E S) * (S.card : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_mul_sqrt_le_sqrt_sumC _ (fun _ _ ↦ measureReal_nonneg)
          (fun _ _ ↦ Nat.cast_nonneg _) hsum_P) (by positivity)
    _ = 2 * Real.exp 1 * Real.sqrt R0 * Real.sqrt (∫ p, ((Iun p).card : ℝ) ∂P) := by rw [hcard_sum]

private lemma coupling_good_card_bound {n : ℕ} {ε η M : ℝ} (hn3 : 3 ≤ n)
    (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) (hM : 1 ≤ M)
    (hδn : M * (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) ∈ Ioo (0 : ℝ) (η / 2))
    {θ θ' : Fin n → ℝ} (hθ : ∀ i ∈ prefixSet n ε, θ i ∈ Icc η 1)
    (hθ' : ∀ i ∈ prefixSet n ε, θ' i ∈ Icc η 1)
    (hdiff : ∀ i ∈ prefixSet n ε,
      |θ i - θ' i| ≤ M * (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ)))
    (μ : Fin n → Measure (ℝ × ℝ)) [∀ i, IsProbabilityMeasure (μ i)]
    (hμ : ∀ i ∈ prefixSet n ε,
      μ i = expCouplingMeasure (θ i) (θ' i)
        (M * (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ)))) :
    let Iun : (Fin n → ℝ × ℝ) → Finset (Fin n) :=
      fun p ↦ by classical exact (prefixSet n ε).filter fun i ↦ (p i).1 ≠ (p i).2
    ∫ p, ((Iun p).card : ℝ) ∂(Measure.pi μ) ≤
      (3 * M / η) * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) := by
  classical
  intro Iun
  let δ := M * (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hl1 := log_ge_one_of_ge_three hn3
  have hpt : (fun p : Fin n → ℝ × ℝ ↦ ((Iun p).card : ℝ)) = fun p ↦ ∑ i ∈ prefixSet n ε,
      Set.indicator {p' : Fin n → ℝ × ℝ | (p' i).1 ≠ (p' i).2} (fun _ ↦ (1 : ℝ)) p :=
    funext fun p ↦ by
      rw [Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : (p i).1 ≠ (p i).2 <;> simp [h]
  have hne_m : ∀ i : Fin n, MeasurableSet {p' : Fin n → ℝ × ℝ | (p' i).1 ≠ (p' i).2} := fun i ↦
    (isOpen_ne_fun (continuous_fst.comp (continuous_apply i))
      (continuous_snd.comp (continuous_apply i))).measurableSet
  rw [hpt, integral_finset_sum_realC _ fun i _ ↦ (integrable_const (1 : ℝ)).indicator (hne_m i)]
  have hterm : ∀ i ∈ prefixSet n ε,
      ∫ p, Set.indicator {p' : Fin n → ℝ × ℝ | (p' i).1 ≠ (p' i).2} (fun _ ↦ (1 : ℝ)) p
        ∂(Measure.pi μ) ≤ (2 * δ / η) * (1 + Real.log (1 / (2 * δ))) := fun i hi ↦ by
    have hms : MeasurableSet {q : ℝ × ℝ | q.1 ≠ q.2} :=
      (isOpen_ne_fun continuous_fst continuous_snd).measurableSet
    rw [integral_indicator_const (1 : ℝ) (hne_m i), smul_eq_mul, mul_one, Measure.real,
      show {p' : Fin n → ℝ × ℝ | (p' i).1 ≠ (p' i).2} =
        Function.eval i ⁻¹' {q : ℝ × ℝ | q.1 ≠ q.2} from rfl,
      (measurePreserving_eval μ i).measure_preimage hms.nullMeasurableSet, ← measureReal_def,
      hμ i hi]
    exact expCouplingMeasure_ne_le hη hδn (hθ i hi) (hθ' i hi) (hdiff i hi)
  have h2δ_inv : 1 / (2 * δ) ≤ Real.sqrt (n : ℝ) := by
    rw [div_le_iff₀ (by linarith [hδn.1])]
    have heq : Real.sqrt (n : ℝ) * (2 * δ) = 2 * M * Real.sqrt (Real.log (n : ℝ)) := by
      dsimp only [δ]; field_simp [(Real.sqrt_pos.mpr hn_pos).ne']
    nlinarith [Real.one_le_sqrt.mpr hl1]
  have hlog_bd : 1 + Real.log (1 / (2 * δ)) ≤ (3 / 2 : ℝ) * Real.log (n : ℝ) := by
    have := Real.log_le_log (one_div_pos.mpr (by linarith [hδn.1])) h2δ_inv
    rw [Real.log_sqrt hn_pos.le] at this; linarith
  have hpow32 : Real.sqrt (Real.log (n : ℝ)) * Real.log (n : ℝ) =
      (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one (by linarith : Real.log (n : ℝ) ≠ 0)]; norm_num
  have hq_nn : 0 ≤ 2 * δ / η := div_nonneg (by linarith [hδn.1]) hη.1.le
  have hlog_nn : 0 ≤ 1 + Real.log (1 / (2 * δ)) := by
    have hgt1 : 1 < 1 / (2 * δ) :=
      (one_lt_div (by linarith [hδn.1])).mpr (by linarith [hδn.2, hη.2])
    linarith [Real.log_pos hgt1]
  calc
    _ ≤ ∑ _i ∈ prefixSet n ε, ((2 * δ / η) * (1 + Real.log (1 / (2 * δ)))) :=
        Finset.sum_le_sum hterm
    _ = ((prefixSet n ε).card : ℝ) * ((2 * δ / η) * (1 + Real.log (1 / (2 * δ)))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) * ((2 * δ / η) * ((3 / 2 : ℝ) * Real.log (n : ℝ))) :=
        mul_le_mul (by exact_mod_cast (Finset.card_le_univ _).trans (by simp))
          (mul_le_mul_of_nonneg_left hlog_bd hq_nn) (mul_nonneg hq_nn hlog_nn) (Nat.cast_nonneg n)
    _ = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) *
          ((2 * δ / η) * ((3 / 2 : ℝ) * Real.log (n : ℝ))) := by
        rw [Real.mul_self_sqrt hn_pos.le]
    _ = (3 * M / η) * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) := by
        rw [← hpow32]; dsimp only [δ]
        field_simp [(Real.sqrt_pos.mpr hn_pos).ne', hη.1.ne']

private lemma coupling_good_lis_side_bound {n : ℕ} {ε η M : ℝ} (hn3 : 3 ≤ n)
    (hη : η ∈ Ioo (0 : ℝ) (1 / 2)) (hM : 1 ≤ M)
    (G : Set (Fin n → ℝ)) (hG_m : MeasurableSet G)
    (hG_bad : (n : ℝ) * (Measure.pi fun _ : Fin n ↦ unitUniformMeasure).real Gᶜ ≤ 2)
    (K : (Fin n → ℝ) → Measure (Fin n → ℝ × ℝ)) [∀ u, IsProbabilityMeasure (K u)]
    (hK_m : Measurable K)
    (hK_good : ∀ u ∈ G,
      (∀ᵐ p ∂(K u), Function.Injective (fun i ↦ (p i).1) ∧ Function.Injective (fun i ↦ (p i).2)) ∧
      ∃ (θ θ' : Fin n → ℝ) (μ : Fin n → Measure (ℝ × ℝ)) (_ : ∀ i, IsProbabilityMeasure (μ i)),
        K u = Measure.pi μ ∧
        (M * (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) ∈ Ioo (0 : ℝ) (η / 2)) ∧
        (2 * (M * (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ))) ≤ η ^ 2) ∧
        (∀ i ∈ prefixSet n ε, θ i ∈ Icc η 1 ∧ θ' i ∈ Icc η 1 ∧
          |θ i - θ' i| ≤ M * (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) ∧
          μ i = expCouplingMeasure (θ i) (θ' i)
            (M * (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ)))))
    (useSnd : Bool) :
    let P := (Measure.pi fun _ : Fin n ↦ unitUniformMeasure).bind K
    let perm : (Fin n → ℝ × ℝ) → Equiv.Perm (Fin n) :=
      if useSnd then fun p ↦ inducedPerm (fun i ↦ (p i).2)
      else fun p ↦ inducedPerm (fun i ↦ (p i).1)
    let Iun : (Fin n → ℝ × ℝ) → Finset (Fin n) :=
      fun p ↦ by classical exact (prefixSet n ε).filter fun i ↦ (p i).1 ≠ (p i).2
    ∫ p, (restrictedLIS (perm p) (Iun p) : ℝ) ∂P ≤
      (2 * Real.exp 1 * Real.sqrt (4 / η) * Real.sqrt (3 * M / η) + 2) *
        ((n : ℝ) ^ (1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 4 : ℝ)) := by
  classical
  intro P perm Iun
  have _ : IsProbabilityMeasure P :=
    ⟨by rw [Measure.bind_apply MeasurableSet.univ hK_m.aemeasurable]; simp⟩
  have hperm_m : @Measurable _ _ _ ⊤ perm := by
    dsimp only [perm]; split_ifs
    · exact (@measurable_inducedPerm n ⊤).comp
        (measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i))
    · exact (@measurable_inducedPerm n ⊤).comp
        (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i))
  have hIun_m : @Measurable _ _ _ ⊤ Iun := by
    let _ : MeasurableSpace (Finset (Fin n)) := ⊤
    rw [show Iun = fun p ↦ Finset.univ.filter fun i : Fin n ↦
        i ∈ prefixSet n ε ∧ (p i).1 ≠ (p i).2 from funext fun p ↦ by ext i; simp [Iun]]
    exact measurable_filter_finsetC fun i ↦ (MeasurableSet.const _).inter
      (isOpen_ne_fun (continuous_fst.comp (continuous_apply i))
        (continuous_snd.comp (continuous_apply i))).measurableSet
  have hrlis_m : Measurable (fun p : Fin n → ℝ × ℝ ↦ restrictedLIS (perm p) (Iun p)) := by
    let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
    let _ : MeasurableSpace (Finset (Fin n)) := ⊤
    exact (Measurable.of_discrete (f := fun q : Equiv.Perm (Fin n) × Finset (Fin n) ↦
      restrictedLIS q.1 q.2)).comp (hperm_m.prodMk hIun_m)
  have hrlis_le : ∀ p, restrictedLIS (perm p) (Iun p) ≤ n := fun p ↦ by
    rw [restrictedLIS_def]
    exact (Equiv.Perm.lis_le_card _).trans (by simpa using Finset.card_le_univ (Iun p))
  have hint_P : Integrable (fun p ↦ (restrictedLIS (perm p) (Iun p) : ℝ)) P :=
    integrable_bounded_natC hrlis_m hrlis_le
  rw [Measure.integral_bind hK_m.aemeasurable hint_P]
  let B : ℝ := 2 * Real.exp 1 * Real.sqrt (4 / η) * Real.sqrt (3 * M / η) *
    (n : ℝ) ^ (1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 4 : ℝ)
  have hgood_u : ∀ u ∈ G, ∫ p, (restrictedLIS (perm p) (Iun p) : ℝ) ∂(K u) ≤ B := fun u hu ↦ by
    obtain ⟨hinj, θ, θ', μ, hμ_prob, hKu, hδn, hδ2, hcond⟩ := hK_good u hu
    obtain ⟨hR_ge, hR_le⟩ := expCouplingR_bounds hη hδn hδ2
    have hae_eq : (fun p ↦ (restrictedLIS (perm p) (Iun p) : ℝ)) =ᵐ[K u]
        fun p ↦ (restrictedTupleLIS
          (fun i ↦ (if useSnd then Prod.snd else Prod.fst) (p i)) (Iun p) : ℝ) := by
      filter_upwards [hinj] with p ⟨h1, h2⟩
      cases useSnd
      · exact congrArg Nat.cast (restrictedLIS_inducedPerm_eqC h1 _)
      · exact congrArg Nat.cast (restrictedLIS_inducedPerm_eqC h2 _)
    rw [integral_congr_ae hae_eq, hKu]
    have hmain := coupling_unmatched_lis_bound hη hδn hR_ge
      (fun i hi ↦ (hcond i hi).1) (fun i hi ↦ (hcond i hi).2.1)
      (fun i hi ↦ (hcond i hi).2.2.1) μ (fun i hi ↦ (hcond i hi).2.2.2) useSnd
    have hcard := coupling_good_card_bound hn3 hη hM hδn
      (fun i hi ↦ (hcond i hi).1) (fun i hi ↦ (hcond i hi).2.1)
      (fun i hi ↦ (hcond i hi).2.2.1) μ (fun i hi ↦ (hcond i hi).2.2.2)
    let δn : ℝ := M * (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ))
    have hR0_le : (if useSnd then 2 * expCouplingR δn η else expCouplingR δn η) ≤ 4 / η := by
      have h4 : (4 : ℝ) / η = 2 * (2 / η) := by ring
      dsimp only [δn]; rw [h4]; split_ifs <;> linarith [div_pos zero_lt_two hη.1]
    have hl1 := log_ge_one_of_ge_three hn3
    have hsqrt_p : Real.sqrt ((3 * M / η) * Real.sqrt (n : ℝ) *
        (Real.log (n : ℝ)) ^ (3 / 2 : ℝ)) = Real.sqrt (3 * M / η) *
        (n : ℝ) ^ (1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 4 : ℝ) := by
      rw [Real.sqrt_mul (by have := hη.1; positivity),
        Real.sqrt_mul (by have := hη.1; positivity),
        Real.sqrt_eq_rpow (Real.sqrt (n : ℝ)), Real.sqrt_eq_rpow (n : ℝ),
        ← Real.rpow_mul (Nat.cast_nonneg n),
        Real.sqrt_eq_rpow ((Real.log (n : ℝ)) ^ (3 / 2 : ℝ)),
        ← Real.rpow_mul (by linarith : 0 ≤ Real.log (n : ℝ))]
      norm_num
    exact (hmain.trans (mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hR0_le)
      (by positivity)) (Real.sqrt_le_sqrt hcard) (Real.sqrt_nonneg _)
      (by positivity))).trans_eq (by rw [hsqrt_p]; dsimp only [B]; ring)
  have hstep := split_good_integral_leC hG_m (Measure.integrable_integral_bind hK_m hint_P)
    (B := B) (M := (n : ℝ)) (by positivity) hgood_u fun u ↦ by
      have h1 : ∫ p, (restrictedLIS (perm p) (Iun p) : ℝ) ∂(K u) ≤ ∫ _p, (n : ℝ) ∂(K u) :=
        integral_mono (integrable_bounded_natC hrlis_m hrlis_le) (integrable_const _)
          fun p ↦ by exact_mod_cast hrlis_le p
      simpa using h1
  have h3 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
  have h4 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ (3 / 4 : ℝ) :=
    Real.one_le_rpow (log_ge_one_of_ge_three hn3) (by norm_num)
  have h5 : (2 : ℝ) ≤ 2 * ((n : ℝ) ^ (1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 4 : ℝ)) := by
    nlinarith
  dsimp only [B] at hstep; linarith

/-- **Proposition 3.7 (`prop: coupling discrete and continuous`)**:
for a positive $C^1$ function $f : [0, 1) \to (0, 1]$ and any $\varepsilon \in (0, 1)$, there exists
a coupling of $\tau_n \sim \mathrm{Luce}(\boldsymbol{\theta}^{(n)}(f))$ and
$\sigma_n \sim \mathrm{Sample}_n(\mu_f)$ together with a random subset
$\mathcal{I}_{\mathrm{unmatched}} \subseteq [(1 - \varepsilon) n]$ such that:
(i) $\tau_n$ and $\sigma_n$ induce the same subpermutation on
    $[(1 - \varepsilon) n] \setminus \mathcal{I}_{\mathrm{unmatched}}$;
(ii) $\mathbb{E}[\#\mathcal{I}_{\mathrm{unmatched}}] = O(\sqrt{n}(\log n)^{3/2})$;
(iii) $\max\{\mathbb{E}[\mathrm{LIS}(\tau_n|_{\mathcal{I}_{\mathrm{unmatched}}})],
       \mathbb{E}[\mathrm{LIS}(\sigma_n|_{\mathcal{I}_{\mathrm{unmatched}}})]\}
       = O(n^{1/4}(\log n)^{3/4})$. -/
theorem coupling_discrete_and_continuous {f : ℝ → ℝ}
    (hf_c1 : ContDiffOn ℝ 1 f (Ico (0 : ℝ) 1))
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t)
    (hf_le : ∀ t ∈ Ico (0 : ℝ) 1, f t ≤ 1)
    {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    ∃ (Ω : ℕ → Type) (ms : ∀ n, MeasurableSpace (Ω n))
      (P : ∀ n, @Measure (Ω n) (ms n)) (_ : ∀ n, @IsProbabilityMeasure (Ω n) (ms n) (P n))
      (τ σ : ∀ n, Ω n → Equiv.Perm (Fin n))
      (I_unmatched : ∀ n, Ω n → Finset (Fin n)),
      (∀ n, @Measurable _ _ (ms n) ⊤ (τ n)) ∧
      (∀ n, @Measurable _ _ (ms n) ⊤ (σ n)) ∧
      (∀ n, @Measurable _ _ (ms n) ⊤ (I_unmatched n)) ∧
      (∀ n, @Measure.map _ _ (ms n) ⊤ (τ n) (P n) = luceMeasure (canonicalWeights f n)) ∧
      (∀ n, @Measure.map _ _ (ms n) ⊤ (σ n) (P n) =
        @unitSquareSamplePerm n (lucePermutonMeasure f) ⊤) ∧
      (∀ n ω, I_unmatched n ω ⊆ prefixSet n ε) ∧
      (∀ n, ∀ᵐ ω ∂(P n),
        subPerm (τ n ω) (prefixSet n ε \ I_unmatched n ω) =
          subPerm (σ n ω) (prefixSet n ε \ I_unmatched n ω)) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
        (let _ := ms n; ∫ ω, ((I_unmatched n ω).card : ℝ) ∂(P n)) ≤
          C * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ)) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
        max
          (let _ := ms n; ∫ ω, (restrictedLIS (τ n ω) (I_unmatched n ω) : ℝ) ∂(P n))
          (let _ := ms n; ∫ ω, (restrictedLIS (σ n ω) (I_unmatched n ω) : ℝ) ∂(P n)) ≤
          C * (n : ℝ) ^ (1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 4 : ℝ)) := by
  classical
  let f' : ℝ → ℝ := extIcoC f
  have hf'_meas : Measurable f' := measurable_extIcoC hf_c1.continuousOn
  have hf'_pos : ∀ t, 0 < f' t := extIcoC_pos hf_pos
  have hperm_eq : lucePermutonMeasure f' = lucePermutonMeasure f := lucePermutonMeasure_extIcoC f
  obtain ⟨η, M, hη, hM, hf_Icc, hf_lip⟩ :=
    exists_lipschitz_and_lower_on_compact hf_c1 hf_pos hf_le hε
  obtain ⟨N₀, hN₀_ge3, hN₀⟩ := exists_coupling_threshold hη hM hε
  let δ : ℕ → ℝ := fun n ↦ M * (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ))
  let goodU : ∀ n, Set (Fin n → ℝ) := fun n ↦
    {u | N₀ ≤ n ∧ (∀ i : Fin n, u i ∈ Ioo (0 : ℝ) 1) ∧
      ∀ i : Fin n, |u (Tuple.sort u i) - (i : ℝ) / (n : ℝ)| ≤
        Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ)}
  have hgoodU_meas : ∀ n, MeasurableSet (goodU n) := fun n ↦ by
    rw [show goodU n = {u : Fin n → ℝ | N₀ ≤ n} ∩
        ((⋂ i : Fin n, (fun u : Fin n → ℝ ↦ u i) ⁻¹' Ioo (0 : ℝ) 1) ∩
        ⋂ i : Fin n, {u : Fin n → ℝ | |u (Tuple.sort u i) - (i : ℝ) / (n : ℝ)| ≤
          Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ)}) by ext u; simp [goodU]]
    exact (MeasurableSet.const _).inter ((MeasurableSet.iInter fun i ↦
      measurableSet_Ioo.preimage (measurable_pi_apply i)).inter (MeasurableSet.iInter fun i ↦
        measurableSet_le (continuous_abs.measurable.comp
          ((measurable_orderStatC i).sub measurable_const)) measurable_const))
  have hgoodU_cond : ∀ {n : ℕ} {u : Fin n → ℝ}, u ∈ goodU n →
      δ n ∈ Ioo (0 : ℝ) (η / 2) ∧ 2 * δ n ≤ η ^ 2 ∧ ∀ i ∈ prefixSet n ε,
        f' ((i : ℝ) / (n : ℝ)) ∈ Icc η 1 ∧ f' (u (Tuple.sort u i)) ∈ Icc η 1 ∧
        |f' ((i : ℝ) / (n : ℝ)) - f' (u (Tuple.sort u i))| ≤ δ n := by
    intro n u ⟨hn, huIoo, hubd⟩
    obtain ⟨hδn, hδ2, ht_le⟩ := hN₀ n hn
    refine ⟨hδn, hδ2, fun i hi ↦ ?_⟩
    have hx_K : (i : ℝ) / (n : ℝ) ∈ Icc (0 : ℝ) (1 - ε / 2) :=
      ⟨by positivity, by linarith [mem_prefixSet_div_lt hε hi, hε.1]⟩
    have hu_K : u (Tuple.sort u i) ∈ Icc (0 : ℝ) (1 - ε / 2) :=
      ⟨(huIoo _).1.le, by linarith [(abs_le.mp (hubd i)).2, mem_prefixSet_div_lt hε hi]⟩
    dsimp only [f']
    rw [extIcoC_of_mem ⟨hx_K.1, by linarith [hx_K.2, hε.1]⟩,
      extIcoC_of_mem ⟨hu_K.1, by linarith [hu_K.2, hε.1]⟩]
    refine ⟨hf_Icc _ hx_K, hf_Icc _ hu_K, (hf_lip _ hx_K _ hu_K).trans ?_⟩
    rw [abs_sub_comm]; exact mul_le_mul_of_nonneg_left (hubd i) (zero_le_one.trans hM)
  let pairLaw : ∀ n, (Fin n → ℝ) → Fin n → Measure (ℝ × ℝ) := fun n u i ↦
    if u ∈ goodU n ∧ i ∈ prefixSet n ε then
      expCouplingMeasure (f' ((i : ℝ) / (n : ℝ))) (f' (u (Tuple.sort u i))) (δ n)
    else (expMeasure (f' ((i : ℝ) / (n : ℝ)))).prod (expMeasure (f' (u (Tuple.sort u i))))
  have hpair_prob : ∀ n u i, IsProbabilityMeasure (pairLaw n u i) := fun n u i ↦ by
    dsimp only [pairLaw]; split_ifs with h
    · obtain ⟨hδn, _, hcond⟩ := hgoodU_cond h.1; obtain ⟨h1, h2, h3⟩ := hcond i h.2
      exact isProbabilityMeasure_expCouplingMeasure hη hδn h1 h2 h3
    · have _ := isProbabilityMeasure_expMeasure (hf'_pos ((i : ℝ) / (n : ℝ)))
      have _ := isProbabilityMeasure_expMeasure (hf'_pos (u (Tuple.sort u i)))
      infer_instance
  have hpair_fst : ∀ n u i, (pairLaw n u i).map Prod.fst = expMeasure (f' ((i : ℝ) / (n : ℝ))) :=
    fun n u i ↦ by
      dsimp only [pairLaw]; split_ifs with h
      · obtain ⟨hδn, _, hcond⟩ := hgoodU_cond h.1; obtain ⟨h1, h2, h3⟩ := hcond i h.2
        exact expCouplingMeasure_map_fst hη hδn h1 h2 h3
      · have _ := isProbabilityMeasure_expMeasure (hf'_pos (u (Tuple.sort u i)))
        rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hpair_snd : ∀ n u i, (pairLaw n u i).map Prod.snd = expMeasure (f' (u (Tuple.sort u i))) :=
    fun n u i ↦ by
      dsimp only [pairLaw]; split_ifs with h
      · obtain ⟨hδn, _, hcond⟩ := hgoodU_cond h.1; obtain ⟨h1, h2, h3⟩ := hcond i h.2
        exact expCouplingMeasure_map_snd hη hδn h1 h2 h3
      · have _ := isProbabilityMeasure_expMeasure (hf'_pos ((i : ℝ) / (n : ℝ)))
        have _ := isProbabilityMeasure_expMeasure (hf'_pos (u (Tuple.sort u i)))
        rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hpair_meas : ∀ n i, Measurable (fun u : Fin n → ℝ ↦ pairLaw n u i) := fun n i ↦ by
    have _ := isProbabilityMeasure_expMeasure (hf'_pos ((i : ℝ) / (n : ℝ)))
    have _ : ∀ u : Fin n → ℝ, IsProbabilityMeasure (expMeasure (f' (u (Tuple.sort u i)))) :=
      fun u ↦ isProbabilityMeasure_expMeasure (hf'_pos _)
    have hprod : Measurable (fun u : Fin n → ℝ ↦
        (expMeasure (f' ((i : ℝ) / (n : ℝ)))).prod (expMeasure (f' (u (Tuple.sort u i))))) :=
      measurable_prod_measureC measurable_const
        (measurable_expMeasure_comp (hf'_meas.comp (measurable_orderStatC i)))
    by_cases hi : i ∈ prefixSet n ε
    · rw [show (fun u : Fin n → ℝ ↦ pairLaw n u i) = fun u ↦ if u ∈ goodU n then
          expCouplingMeasure (f' ((i : ℝ) / (n : ℝ))) (f' (u (Tuple.sort u i))) (δ n)
        else (expMeasure (f' ((i : ℝ) / (n : ℝ)))).prod (expMeasure (f' (u (Tuple.sort u i))))
        from funext fun u ↦ by simp [pairLaw, hi]]
      exact Measurable.ite (hgoodU_meas n) (measurable_expCouplingMeasure_snd (δ := δ n)
        (hf'_pos _) (hf'_meas.comp (measurable_orderStatC i)) (fun _ ↦ hf'_pos _)) hprod
    · rw [show (fun u : Fin n → ℝ ↦ pairLaw n u i) = fun u ↦
          (expMeasure (f' ((i : ℝ) / (n : ℝ)))).prod (expMeasure (f' (u (Tuple.sort u i))))
        from funext fun u ↦ by simp [pairLaw, hi]]
      exact hprod
  let μU : ∀ n, Measure (Fin n → ℝ) := fun n ↦ Measure.pi fun _ : Fin n ↦ unitUniformMeasure
  let K : ∀ n, (Fin n → ℝ) → Measure (Fin n → ℝ × ℝ) := fun n u ↦ Measure.pi (pairLaw n u)
  have hK_meas : ∀ n, Measurable (K n) := fun n ↦ measurable_pi_measureC fun i ↦ hpair_meas n i
  let P : ∀ n, Measure (Fin n → ℝ × ℝ) := fun n ↦ (μU n).bind (K n)
  have hP_prob : ∀ n, IsProbabilityMeasure (P n) := fun n ↦
    ⟨by rw [Measure.bind_apply MeasurableSet.univ (hK_meas n).aemeasurable]; simp⟩
  let τ : ∀ n, (Fin n → ℝ × ℝ) → Equiv.Perm (Fin n) := fun _ p ↦ inducedPerm (fun i ↦ (p i).1)
  let σ : ∀ n, (Fin n → ℝ × ℝ) → Equiv.Perm (Fin n) := fun _ p ↦ inducedPerm (fun i ↦ (p i).2)
  let Iun : ∀ n, (Fin n → ℝ × ℝ) → Finset (Fin n) := fun n p ↦
    (prefixSet n ε).filter fun i ↦ (p i).1 ≠ (p i).2
  have hfstm : ∀ n, Measurable (fun p : Fin n → ℝ × ℝ ↦ fun i ↦ (p i).1) := fun n ↦
    measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i)
  have hsndm : ∀ n, Measurable (fun p : Fin n → ℝ × ℝ ↦ fun i ↦ (p i).2) := fun n ↦
    measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i)
  have hτ_m : ∀ n, @Measurable _ _ _ ⊤ (τ n) := fun n ↦ (@measurable_inducedPerm n ⊤).comp (hfstm n)
  have hσ_m : ∀ n, @Measurable _ _ _ ⊤ (σ n) := fun n ↦ (@measurable_inducedPerm n ⊤).comp (hsndm n)
  have hIun_m : ∀ n, @Measurable _ _ _ ⊤ (Iun n) := fun n ↦ by
    let _ : MeasurableSpace (Finset (Fin n)) := ⊤
    rw [show Iun n = fun p ↦ Finset.univ.filter fun i : Fin n ↦
        i ∈ prefixSet n ε ∧ (p i).1 ≠ (p i).2 from funext fun p ↦ by ext i; simp [Iun]]
    exact measurable_filter_finsetC fun i ↦ (MeasurableSet.const _).inter
      (isOpen_ne_fun (continuous_fst.comp (continuous_apply i))
        (continuous_snd.comp (continuous_apply i))).measurableSet
  have hK_fst : ∀ n u, (K n u).map (fun p i ↦ (p i).1) =
      Measure.pi fun i : Fin n ↦ expMeasure (f' ((i : ℝ) / (n : ℝ))) := fun n u ↦ by
    rw [pi_map_coordC _ (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)]
    congr 1; funext i; exact hpair_fst n u i
  have hK_snd : ∀ n u, (K n u).map (fun p i ↦ (p i).2) =
      Measure.pi fun i : Fin n ↦ expMeasure (f' (u (Tuple.sort u i))) := fun n u ↦ by
    rw [pi_map_coordC _ (fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd)]
    congr 1; funext i; exact hpair_snd n u i
  have hmarg_τ : ∀ n, @Measure.map _ _ _ ⊤ (τ n) (P n) = luceMeasure (canonicalWeights f n) := by
    intro n; let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
    rw [show τ n = inducedPerm ∘ (fun p : Fin n → ℝ × ℝ ↦ fun i ↦ (p i).1) from rfl,
      ← Measure.map_map measurable_inducedPerm (hfstm n),
      Measure.map_bind (hK_meas n).aemeasurable (hfstm n).aemeasurable]
    simp_rw [hK_fst n]
    rw [Measure.bind_const, measure_univ, one_smul,
      map_inducedPerm_expMeasure_pi (fun i ↦ hf'_pos _)]
    congr 1; funext i; dsimp only [f']
    have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i)
    rw [canonicalWeights_apply]
    exact extIcoC_of_mem ⟨by positivity,
      (div_lt_one (Nat.cast_pos.mpr hn)).mpr (Nat.cast_lt.mpr i.isLt)⟩
  have hmarg_σ : ∀ n, @Measure.map _ _ _ ⊤ (σ n) (P n) =
      @unitSquareSamplePerm n (lucePermutonMeasure f) ⊤ := by
    intro n; let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
    have _ : MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ ↦ trivial⟩
    have hmap_K : ∀ u, (K n u).map (σ n) =
        luceMeasure (fun i ↦ f' (u (Tuple.sort u i))) := fun u ↦ by
      rw [show σ n = inducedPerm ∘ (fun p : Fin n → ℝ × ℝ ↦ fun i ↦ (p i).2) from rfl,
        ← Measure.map_map measurable_inducedPerm (hsndm n), hK_snd n u,
        map_inducedPerm_expMeasure_pi (fun i ↦ hf'_pos _)]
    rw [← hperm_eq]
    have hsing : ∀ π : Equiv.Perm (Fin n), ((P n).map (σ n)).real {π} =
        (@Measure.real (Equiv.Perm (Fin n)) ⊤ (@unitSquareSamplePerm n (lucePermutonMeasure f') ⊤))
          {π} := fun π ↦ by
      rw [Measure.map_bind (hK_meas n).aemeasurable (hσ_m n).aemeasurable,
        Measure.bind_apply_real (K := fun u ↦ (K n u).map (σ n))
          ((Measure.measurable_map (σ n) (hσ_m n)).comp (hK_meas n)).aemeasurable
          (measurableSet_singleton π) (ae_of_all _ fun u ↦ by
            rw [hmap_K u]
            have _ := isProbabilityMeasure_luceMeasure (fun i ↦ hf'_pos (u (Tuple.sort u i)))
            exact measure_ne_top _ _)]
      simp_rw [hmap_K, luceMeasure_real_singleton (fun i ↦ hf'_pos _)]
      exact (unitSquareSamplePerm_lucePermuton_real_singleton hf'_meas
        (fun t _ ↦ hf'_pos t) n π).symm
    have _ : IsProbabilityMeasure ((P n).map (σ n)) :=
      (Measure.isProbabilityMeasure_map_iff (hσ_m n).aemeasurable).mpr inferInstance
    have _ : IsProbabilityMeasure (lucePermutonMeasure f') :=
      (isPermuton_lucePermutonMeasure hf'_meas (fun t _ ↦ hf'_pos t)).isProbabilityMeasure
    rw [← ((P n).map (σ n)).sum_smul_dirac,
      ← (@unitSquareSamplePerm n (lucePermutonMeasure f') ⊤).sum_smul_dirac]
    congr 1; funext π; congr 1
    have htop1 := measure_ne_top ((P n).map (σ n)) {π}
    have htop2 := measure_ne_top (@unitSquareSamplePerm n (lucePermutonMeasure f') ⊤) {π}
    rw [← ENNReal.ofReal_toReal htop1, ← ENNReal.ofReal_toReal htop2,
      ← measureReal_def, ← measureReal_def, hsing π]
  have hae_inj_K : ∀ n u, ∀ᵐ p ∂(K n u),
      Function.Injective (fun i ↦ (p i).1) ∧ Function.Injective (fun i ↦ (p i).2) := fun n u ↦
    ((ae_map_iff (hfstm n).aemeasurable (measurableSet_injective_finC n)).mp
      (hK_fst n u ▸ (ae_pos_and_injective_expMeasure_pi fun i ↦ hf'_pos _).mono fun _ h ↦ h.2)).and
      ((ae_map_iff (hsndm n).aemeasurable (measurableSet_injective_finC n)).mp
      (hK_snd n u ▸ (ae_pos_and_injective_expMeasure_pi fun i ↦ hf'_pos _).mono fun _ h ↦ h.2))
  have hae_match : ∀ n, ∀ᵐ p ∂(P n),
      subPerm (τ n p) (prefixSet n ε \ Iun n p) = subPerm (σ n p) (prefixSet n ε \ Iun n p) := by
    intro n
    have h1 : ∀ᵐ p ∂(P n),
        Function.Injective (fun i ↦ (p i).1) ∧ Function.Injective (fun i ↦ (p i).2) := by
      have hset : MeasurableSet {p : Fin n → ℝ × ℝ |
          Function.Injective (fun i ↦ (p i).1) ∧ Function.Injective (fun i ↦ (p i).2)} :=
        ((measurableSet_injective_finC n).preimage (hfstm n)).inter
          ((measurableSet_injective_finC n).preimage (hsndm n))
      rw [ae_iff]; dsimp only [P]
      rw [show {a : Fin n → ℝ × ℝ | ¬ (Function.Injective (fun i ↦ (a i).1) ∧
          Function.Injective (fun i ↦ (a i).2))} = {p : Fin n → ℝ × ℝ |
          Function.Injective (fun i ↦ (p i).1) ∧ Function.Injective (fun i ↦ (p i).2)}ᶜ from rfl,
        Measure.bind_apply hset.compl (hK_meas n).aemeasurable]
      exact (lintegral_congr fun u ↦ ae_iff.mp (hae_inj_K n u)).trans lintegral_zero
    filter_upwards [h1] with p ⟨hinj1, hinj2⟩
    let S' := prefixSet n ε \ Iun n p
    rw [subPerm_inducedPerm hinj1 S', subPerm_inducedPerm hinj2 S']
    congr 1; funext k; rw [restrictTuple_apply, restrictTuple_apply]
    have hk := Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem S' rfl k)
    exact by_contra fun hne ↦ hk.2 (Finset.mem_filter.mpr ⟨hk.1, hne⟩)
  have hbad_prob : ∀ n : ℕ, N₀ ≤ n → (n : ℝ) * (μU n).real (goodU n)ᶜ ≤ 2 := fun n hn ↦ by
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hn1)
    have hae_Ioo : ∀ᵐ u ∂(μU n), ∀ i : Fin n, u i ∈ Ioo (0 : ℝ) 1 := ae_all_iff.mpr fun i ↦
      (measurePreserving_eval (fun _ : Fin n ↦ unitUniformMeasure) i).quasiMeasurePreserving.ae
        ae_mem_Ioo_unitUniformMeasure
    have hmono : (μU n).real (goodU n)ᶜ ≤ (μU n).real
        {u : Fin n → ℝ | ∃ i : Fin n, Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ) <
          |u (Tuple.sort u i) - (i : ℝ) / (n : ℝ)|} := by
      rw [Measure.real, Measure.real]
      refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
      filter_upwards [hae_Ioo] with u hu hnot
      simp only [mem_compl_iff, goodU, mem_ofPred_eq, not_and, not_forall, not_le] at hnot
      exact hnot hn hu
    have hprob : (μU n).real (goodU n)ᶜ ≤ 2 / (n : ℝ) ^ 2 :=
      hmono.trans ((dkw_uniform_order_statistics_pi hn1 (by positivity)).trans_eq (by
        rw [div_pow, Real.sq_sqrt hlog_nn, Real.sq_sqrt hn_pos.le,
          show -2 * (n : ℝ) * (Real.log (n : ℝ) / (n : ℝ)) = -((2 : ℕ) * Real.log (n : ℝ)) by
            field_simp [hn_pos.ne']; push_cast; ring,
          Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn_pos, div_eq_mul_inv]))
    have hmul : (n : ℝ) * (μU n).real (goodU n)ᶜ ≤ 2 / (n : ℝ) :=
      (mul_le_mul_of_nonneg_left hprob hn_pos.le).trans_eq (by field_simp [hn_pos.ne'])
    exact hmul.trans (div_le_self zero_le_two (by exact_mod_cast hn1))
  have hcard_m : ∀ n, Measurable (fun p : Fin n → ℝ × ℝ ↦ (Iun n p).card) := fun n ↦ by
    let _ : MeasurableSpace (Finset (Fin n)) := ⊤
    exact (measurable_from_top (f := Finset.card)).comp (hIun_m n)
  refine ⟨fun n ↦ Fin n → ℝ × ℝ, fun _ ↦ inferInstance, P, hP_prob, τ, σ, Iun,
    hτ_m, hσ_m, hIun_m, hmarg_τ, hmarg_σ, fun _ _ ↦ Finset.filter_subset _ _, hae_match, ?_, ?_⟩
  · have hres := exists_const_of_ge_threshold (a := fun n ↦ ∫ p, ((Iun n p).card : ℝ) ∂(P n))
      (g := fun n ↦ Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ)) (N₀ := N₀)
      (C₀ := 3 * M / η + 2) (by have := hη.1; positivity)
      (mul_pos (Real.sqrt_pos.mpr zero_lt_two) (Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _))
      (fun n hn2 ↦ mul_le_mul (Real.sqrt_le_sqrt (by exact_mod_cast hn2))
        (Real.rpow_le_rpow (Real.log_pos one_lt_two).le
          (Real.log_le_log zero_lt_two (by exact_mod_cast hn2)) (by norm_num))
        (Real.rpow_nonneg (Real.log_pos one_lt_two).le _) (Real.sqrt_nonneg _))
      (fun n hn ↦ by
        have hint_P := integrable_bounded_natC (μ := P n) (hcard_m n)
          fun p ↦ by simpa using Finset.card_le_univ (Iun n p)
        rw [Measure.integral_bind (hK_meas n).aemeasurable hint_P]
        have hgood_c : ∀ u ∈ goodU n, ∫ p, ((Iun n p).card : ℝ) ∂(K n u) ≤
            (3 * M / η) * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) := fun u hu ↦ by
          obtain ⟨hδn, _, hcond⟩ := hgoodU_cond hu
          exact coupling_good_card_bound (hN₀_ge3.trans hu.1) hη hM hδn
            (fun i hi ↦ (hcond i hi).1) (fun i hi ↦ (hcond i hi).2.1)
            (fun i hi ↦ (hcond i hi).2.2) (pairLaw n u) (fun i hi ↦ by simp [pairLaw, hu, hi, δ])
        have hbad_c : ∀ u, ∫ p, ((Iun n p).card : ℝ) ∂(K n u) ≤ (n : ℝ) := fun u ↦ by
          have h1 : ∫ p, ((Iun n p).card : ℝ) ∂(K n u) ≤ ∫ _p, (n : ℝ) ∂(K n u) :=
            integral_mono (integrable_bounded_natC (hcard_m n) fun p ↦ by
              simpa using Finset.card_le_univ (Iun n p)) (integrable_const _) fun p ↦ by
                exact_mod_cast (Finset.card_le_univ (Iun n p)).trans (by simp)
          simpa using h1
        have hstep := split_good_integral_leC (hgoodU_meas n)
          (Measure.integrable_integral_bind (hK_meas n) hint_P)
          (B := (3 * M / η) * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ (3 / 2 : ℝ)) (M := (n : ℝ))
          (by have := hη.1; positivity) hgood_c hbad_c
        have h3 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) :=
          Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ n))
        have h4 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ (3 / 2 : ℝ) :=
          Real.one_le_rpow (log_ge_one_of_ge_three (hN₀_ge3.trans hn)) (by norm_num)
        nlinarith [hbad_prob n hn])
      (fun n _ hlt ↦ by
        have h1 : ∫ p, ((Iun n p).card : ℝ) ∂(P n) ≤ ∫ _p, (n : ℝ) ∂(P n) :=
          integral_mono (integrable_bounded_natC (hcard_m n) fun p ↦ by
            simpa using Finset.card_le_univ (Iun n p)) (integrable_const _) fun p ↦ by
              exact_mod_cast (Finset.card_le_univ (Iun n p)).trans (by simp)
        have h2 : (n : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hlt.le
        simpa using h1.trans (by simpa using h2))
    obtain ⟨C, hC, hbd⟩ := hres
    exact ⟨C, hC, fun n hn2 ↦ (hbd n hn2).trans_eq (by ring)⟩
  · have hres := exists_const_of_ge_threshold
      (a := fun n ↦ max (∫ p, (restrictedLIS (τ n p) (Iun n p) : ℝ) ∂(P n))
        (∫ p, (restrictedLIS (σ n p) (Iun n p) : ℝ) ∂(P n)))
      (g := fun n ↦ (n : ℝ) ^ (1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ (3 / 4 : ℝ)) (N₀ := N₀)
      (C₀ := 2 * Real.exp 1 * Real.sqrt (4 / η) * Real.sqrt (3 * M / η) + 2)
      (by have := hη.1; positivity)
      (mul_pos (Real.rpow_pos_of_pos zero_lt_two _)
        (Real.rpow_pos_of_pos (Real.log_pos one_lt_two) _))
      (fun n hn2 ↦ mul_le_mul (Real.rpow_le_rpow zero_le_two (by exact_mod_cast hn2) (by norm_num))
        (Real.rpow_le_rpow (Real.log_pos one_lt_two).le
          (Real.log_le_log zero_lt_two (by exact_mod_cast hn2)) (by norm_num))
        (Real.rpow_nonneg (Real.log_pos one_lt_two).le _) (by positivity))
      (fun n hn ↦ by
        have hkg : ∀ u ∈ goodU n, (∀ᵐ p ∂(K n u), Function.Injective (fun i ↦ (p i).1) ∧
            Function.Injective (fun i ↦ (p i).2)) ∧ ∃ (θ θ' : Fin n → ℝ)
            (μ : Fin n → Measure (ℝ × ℝ)) (_ : ∀ i, IsProbabilityMeasure (μ i)),
            K n u = Measure.pi μ ∧
            (M * (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) ∈ Ioo (0 : ℝ) (η / 2)) ∧
            (2 * (M * (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ))) ≤ η ^ 2) ∧
            (∀ i ∈ prefixSet n ε, θ i ∈ Icc η 1 ∧ θ' i ∈ Icc η 1 ∧
              |θ i - θ' i| ≤ M * (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) ∧
              μ i = expCouplingMeasure (θ i) (θ' i)
                (M * (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ)))) := fun u hu ↦ by
          obtain ⟨hδn, hδ2, hcond⟩ := hgoodU_cond hu
          exact ⟨hae_inj_K n u, fun i ↦ f' ((i : ℝ) / n), fun i ↦ f' (u (Tuple.sort u i)),
            pairLaw n u, hpair_prob n u, rfl, hδn, hδ2, fun i hi ↦
              ⟨(hcond i hi).1, (hcond i hi).2.1, (hcond i hi).2.2, by simp [pairLaw, hu, hi, δ]⟩⟩
        exact max_le
          (coupling_good_lis_side_bound (hN₀_ge3.trans hn) hη hM (goodU n) (hgoodU_meas n)
            (hbad_prob n hn) (K n) (hK_meas n) hkg false)
          (coupling_good_lis_side_bound (hN₀_ge3.trans hn) hη hM (goodU n) (hgoodU_meas n)
            (hbad_prob n hn) (K n) (hK_meas n) hkg true))
      (fun n _ hlt ↦ by
        have hbd_perm : ∀ (q : (Fin n → ℝ × ℝ) → Equiv.Perm (Fin n)), @Measurable _ _ _ ⊤ q →
            ∫ p, (restrictedLIS (q p) (Iun n p) : ℝ) ∂(P n) ≤ (N₀ : ℝ) := fun q hq ↦ by
          have hm : Measurable (fun p : Fin n → ℝ × ℝ ↦ restrictedLIS (q p) (Iun n p)) := by
            let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
            let _ : MeasurableSpace (Finset (Fin n)) := ⊤
            exact (Measurable.of_discrete (f := fun r : Equiv.Perm (Fin n) × Finset (Fin n) ↦
              restrictedLIS r.1 r.2)).comp (hq.prodMk (hIun_m n))
          have hle : ∀ p, restrictedLIS (q p) (Iun n p) ≤ n := fun p ↦ by
            rw [restrictedLIS_def]
            exact (Equiv.Perm.lis_le_card _).trans (by simpa using Finset.card_le_univ (Iun n p))
          have h1 : ∫ p, (restrictedLIS (q p) (Iun n p) : ℝ) ∂(P n) ≤ ∫ _p, (n : ℝ) ∂(P n) :=
            integral_mono (integrable_bounded_natC hm hle) (integrable_const _)
              fun p ↦ by exact_mod_cast hle p
          have h2 : (n : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hlt.le
          exact (h1.trans_eq (by simp)).trans h2
        exact max_le (hbd_perm (τ n) (hτ_m n)) (hbd_perm (σ n) (hσ_m n)))
    obtain ⟨C, hC, hbd⟩ := hres
    exact ⟨C, hC, fun n hn2 ↦ (hbd n hn2).trans_eq (by ring)⟩

end Papers.arxiv_2610_30382
