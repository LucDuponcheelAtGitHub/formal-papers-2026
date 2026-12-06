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

public import Papers.arxiv_2610_30382.AppendixLemmas
public import Papers.arxiv_2610_30382.Defs
public import Papers.arxiv_2610_30382.ExponentialAndLuce
public import Papers.arxiv_2610_30382.SuperuniformityAndUpperBound
import all Papers.arxiv_2610_30382.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# North-West Band Bound on the LIS of Luce Permuton Samples (Corollary 3.10)

This module formalizes Corollary 3.10 (`cor: bound on LIS north-west band`) from Section 3 of
Borga and Dubach, *The longest increasing subsequences of Luce permutations and permutons*
(`arXiv:2610.30382`):

* `nwBandSet`: the north-west band index set $\{i \in \mathrm{Fin}\, n : i + 1 \le \alpha n \wedge
  \sigma(i) + 1 \ge \beta n\}$.
* `bound_on_lis_northwest_band`: shows that the normalized LIS of $\sigma_{n,\mu_f}$ restricted to
  `nwBandSet` is bounded in probability and in expectation by a constant $\eta_{\alpha,\beta} \to 0$
  as $\beta \to 1^-$.
-/

public section

namespace Papers.arxiv_2610_30382

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BigOperators ProbabilityTheory

/-! ### Measurability, Product-Measure, and Extension Utilities -/

private noncomputable def extIcoNW (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  by classical exact if t ∈ Ico (0 : ℝ) 1 then f t else 1

private lemma extIcoNW_of_mem {f : ℝ → ℝ} {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    extIcoNW f t = f t := by classical simp [extIcoNW, ht]

private lemma extIcoNW_pos {f : ℝ → ℝ} (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t) (t : ℝ) :
    0 < extIcoNW f t := by
  classical dsimp only [extIcoNW]; split_ifs with ht; exacts [hf_pos t ht, zero_lt_one]

private lemma measurable_extIcoNW {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Ico (0 : ℝ) 1)) :
    Measurable (extIcoNW f) := by
  classical
  refine measurable_of_isOpen fun U hU ↦ ?_
  obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.mp
    (hU.preimage (continuousOn_iff_continuous_domRestrict.mp hf_cont))
  have hpre : extIcoNW f ⁻¹' U = (V ∩ Ico (0 : ℝ) 1) ∪
      (if (1 : ℝ) ∈ U then (Ico (0 : ℝ) 1)ᶜ else ∅) := by
    ext t; simp only [mem_preimage, mem_union, mem_inter_iff]
    by_cases ht : t ∈ Ico (0 : ℝ) 1
    · rw [extIcoNW_of_mem ht]
      have hmem : t ∈ V ↔ f t ∈ U := by
        simpa using congrArg (fun s : Set (Ico (0 : ℝ) 1) ↦ (⟨t, ht⟩ : Ico (0 : ℝ) 1) ∈ s) hV_eq
      split_ifs <;> simp [ht, hmem]
    · simp only [extIcoNW, ite_eq_right_iff.mpr (fun h ↦ absurd h ht)]
      split_ifs with h1 <;> simp [ht, h1]
  rw [hpre]; refine (hV_open.measurableSet.inter measurableSet_Ico).union ?_
  split_ifs; exacts [measurableSet_Ico.compl, MeasurableSet.empty]

private lemma luceCdf_extIcoNW (f : ℝ → ℝ) (x : ℝ) : luceCdf (extIcoNW f) x = luceCdf f x := by
  rw [luceCdf_def, luceCdf_def, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_set Ioo_ae_eq_Ioc.symm, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by rw [extIcoNW_of_mem ⟨ht.1.le, ht.2⟩]

private lemma lucePermutonMeasure_extIcoNW (f : ℝ → ℝ) :
    lucePermutonMeasure (extIcoNW f) = lucePermutonMeasure f := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  rw [lucePermutonMeasure_def, lucePermutonMeasure_def]
  refine Measure.map_congr ?_
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae ae_mem_Ioo_unitUniformMeasure]
    with p hp
  rw [extIcoNW_of_mem ⟨hp.1.le, hp.2⟩, luceCdf_extIcoNW]

private lemma measurable_tupleSortNW (n : ℕ) :
    let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
    Measurable (Tuple.sort : (Fin n → ℝ) → Equiv.Perm (Fin n)) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  rw [show (Tuple.sort : (Fin n → ℝ) → Equiv.Perm (Fin n)) =
      (fun τ : Equiv.Perm (Fin n) ↦ τ⁻¹) ∘ inducedPerm from funext fun u ↦ by simp]
  exact measurable_from_top.comp measurable_inducedPerm

private lemma measurable_eval_sortNW {α : Type*} [MeasurableSpace α] {n : ℕ}
    {U Y : α → Fin n → ℝ} (hU : Measurable U) (hY : Measurable Y) (k : Fin n) :
    Measurable (fun a : α ↦ Y a (Tuple.sort (U a) k)) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  have hts : Measurable (fun a : α ↦ Tuple.sort (U a)) := (measurable_tupleSortNW n).comp hU
  rw [show (fun a : α ↦ Y a (Tuple.sort (U a) k)) = fun a ↦ ∑ τ : Equiv.Perm (Fin n),
      ((fun b ↦ Tuple.sort (U b)) ⁻¹' {τ}).indicator (fun b ↦ Y b (τ k)) a from funext fun a ↦ by
    rw [Finset.sum_eq_single (Tuple.sort (U a))]
    · simp
    · intro τ _ hne; exact Set.indicator_of_notMem (by simp [hne.symm]) _
    · intro h; exact absurd (Finset.mem_univ _) h]
  exact Finset.measurable_sum _ fun τ _ ↦
    ((measurable_pi_apply (τ k)).comp hY).indicator (hts (by trivial))

private lemma measurable_orderStatNW {n : ℕ} (i : Fin n) :
    Measurable (fun u : Fin n → ℝ ↦ u (Tuple.sort u i)) :=
  measurable_eval_sortNW measurable_id measurable_id i

private lemma measurableSet_dkw_devNW (n : ℕ) (d : ℝ) :
    MeasurableSet {v : Fin n → ℝ | ∃ k : Fin n, d < |v (Tuple.sort v k) - (k : ℝ) / (n : ℝ)|} := by
  rw [show {v : Fin n → ℝ | ∃ k : Fin n, d < |v (Tuple.sort v k) - (k : ℝ) / (n : ℝ)|} =
      ⋃ k : Fin n, {v : Fin n → ℝ | d < |v (Tuple.sort v k) - (k : ℝ) / (n : ℝ)|} by ext v; simp]
  exact MeasurableSet.iUnion fun k ↦ measurableSet_lt measurable_const
    (continuous_abs.measurable.comp ((measurable_orderStatNW k).sub measurable_const))

private lemma measurable_filter_finsetNW {α : Type*} [MeasurableSpace α] {n : ℕ}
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

private lemma measurable_restrictedTupleLIS_compNW {α : Type*} [MeasurableSpace α] {n : ℕ}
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

private lemma pi_map_coordNW {n : ℕ} {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Fin n → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
    (g : Fin n → α → β) (hg : ∀ i, Measurable (g i)) :
    (Measure.pi μ).map (fun x i ↦ g i (x i)) = Measure.pi fun i ↦ (μ i).map (g i) := by
  have _ : ∀ i, SigmaFinite ((μ i).map (g i)) := fun i ↦ by
    have _ : IsProbabilityMeasure ((μ i).map (g i)) :=
      (Measure.isProbabilityMeasure_map_iff (hg i).aemeasurable).mpr inferInstance
    infer_instance
  exact Measure.pi_map_pi (μ := μ) fun i ↦ (hg i).aemeasurable

private lemma pi_map_comp_embNW {m n : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Fin n → Measure α) [∀ i, IsProbabilityMeasure (μ i)] (e : Fin m ↪ Fin n) :
    (Measure.pi μ).map (fun x : Fin n → α ↦ fun k : Fin m ↦ x (e k)) =
      Measure.pi fun k : Fin m ↦ μ (e k) :=
  (((iIndepFun_pi (μ := μ) (fun _ ↦ aemeasurable_id)).precomp e.injective).hasLaw_pi
    (fun k ↦ (measurePreserving_eval μ (e k)).hasLaw)).map_eq

private lemma cond_pi_univ_piNW {n : ℕ} {α : Type*} [MeasurableSpace α]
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

private lemma integral_finset_sum_realNW {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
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

private lemma restrictedLIS_inducedPerm_eqNW {n : ℕ} {y : Fin n → ℝ}
    (hy : Function.Injective y) (S : Finset (Fin n)) :
    restrictedLIS (inducedPerm y) S = restrictedTupleLIS y S := by
  have hinj : Function.Injective (restrictTuple y S) := fun a b hab ↦
    (S.orderEmbOfFin rfl).injective (hy (by simpa only [restrictTuple_apply] using hab))
  rw [restrictedLIS_def, subPerm_inducedPerm hy S, ← seqLIS_eq_lis_inducedPerm hinj,
    restrictedTupleLIS_def]

private lemma measurableSet_injective_finNW (n : ℕ) :
    MeasurableSet {y : Fin n → ℝ | Function.Injective y} := by
  rw [show {y : Fin n → ℝ | Function.Injective y} =
      ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i ≠ j), {y : Fin n → ℝ | y i ≠ y j} by
    ext y; simp [Function.Injective]; grind]
  exact MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
    (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl

private lemma ae_injective_pi_unitUniformNW (n : ℕ) :
    ∀ᵐ u ∂(Measure.pi fun _ : Fin n ↦ unitUniformMeasure), Function.Injective u :=
  ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ by
    by_cases hij : i = j
    · exact ae_of_all _ fun _ _ ↦ hij
    · have hmp : MeasurePreserving (fun u : Fin n → ℝ ↦ (u i, u j))
          (Measure.pi fun _ : Fin n ↦ unitUniformMeasure)
          (unitUniformMeasure.prod unitUniformMeasure) :=
        ⟨(measurable_pi_apply i).prodMk (measurable_pi_apply j),
          (((iIndepFun_pi (μ := fun _ : Fin n ↦ unitUniformMeasure)
            (fun _ ↦ aemeasurable_id)).indepFun hij |>
            (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
              (measurable_pi_apply j).aemeasurable).mp).trans (by
            rw [(measurePreserving_eval _ i).map_eq, (measurePreserving_eval _ j).map_eq]))⟩
      have hm : MeasurableSet {q : ℝ × ℝ | q.1 = q.2} :=
        (isClosed_eq continuous_fst continuous_snd).measurableSet
      have hdiag : (unitUniformMeasure.prod unitUniformMeasure) {q : ℝ × ℝ | q.1 = q.2} = 0 := by
        rw [Measure.prod_apply hm]
        exact (lintegral_congr fun x ↦ by
          rw [show Prod.mk x ⁻¹' {q : ℝ × ℝ | q.1 = q.2} = {x} by ext y; simp [eq_comm]]
          exact measure_singleton x).trans lintegral_zero
      rw [ae_iff, show {u : Fin n → ℝ | ¬ (u i = u j → i = j)} =
          (fun u : Fin n → ℝ ↦ (u i, u j)) ⁻¹' {q : ℝ × ℝ | q.1 = q.2} by ext u; simp [hij],
        hmp.measure_preimage hm.nullMeasurableSet, hdiag]

private lemma split_good_integral_leNW {α : Type*} [MeasurableSpace α] {μ : Measure α}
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

private lemma limsupInProbLe_eqNW {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) (X : ∀ n, Ω n → ℝ) (x : ℝ) :
    LimsupInProbLe P X x = ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n : ℕ ↦ (P n).real {ω | x + δ ≤ X n ω}) atTop (𝓝 0) := by rfl

/-! ### Corollary 3.10: North-West Band Set and Conditional Tail Bound -/

/-- The north-west band index set $\{i \in \mathrm{Fin}\, n : i + 1 \le \alpha n \wedge
\sigma(i) + 1 \ge \beta n\}$ corresponding to $\{i \le \alpha n,\ \sigma(i) \ge \beta n\}$ in
1-indexed notation (Corollary 3.10). -/
noncomputable def nwBandSet {n : ℕ} (σ : Equiv.Perm (Fin n)) (α β : ℝ) : Finset (Fin n) :=
  by classical
  exact Finset.univ.filter fun i : Fin n ↦
    ((i : ℕ) + 1 : ℝ) ≤ α * (n : ℝ) ∧ β * (n : ℝ) ≤ ((σ i : ℕ) + 1 : ℝ)

lemma nwBandSet_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (α β : ℝ) :
    nwBandSet σ α β = by classical
      exact Finset.univ.filter fun i : Fin n ↦
        ((i : ℕ) + 1 : ℝ) ≤ α * (n : ℝ) ∧ β * (n : ℝ) ≤ ((σ i : ℕ) + 1 : ℝ) := by rfl

private lemma finPointPerm_eq_inducedPerm_sortNW {n : ℕ} {X : Fin n → ℝ × ℝ}
    (hy : Function.Injective (fun i ↦ (X i).2)) :
    finPointPerm X = inducedPerm (fun r ↦ (X (Tuple.sort (fun i ↦ (X i).1) r)).2) := by
  let α := Tuple.sort (fun i ↦ (X i).1)
  let β := Tuple.sort (fun i ↦ (X i).2)
  have hβ : StrictMono ((fun i ↦ (X i).2) ∘ β) :=
    (Tuple.monotone_sort _).strictMono_of_injective (hy.comp β.injective)
  have hinj : Function.Injective (fun r ↦ (X (α r)).2) := hy.comp α.injective
  symm; rw [inducedPerm_eq_iff hinj]
  intro a b hab
  have hsimp : ∀ r, (X (α ((finPointPerm X)⁻¹ r))).2 = (X (β r)).2 := fun r ↦ by
    change (X (α ((β⁻¹ * α)⁻¹ r))).2 = (X (β r)).2; simp [mul_inv_rev]
  dsimp only; rw [hsimp a, hsimp b]; exact hβ hab

private lemma nwBand_high_exp_tail_bound {n : ℕ} {A a b : ℝ} (hA : 0 < A) (ha : 0 < a)
    (hab : a < b) {θ : Fin n → ℝ} (hθ_pos : ∀ k, 0 < θ k)
    (L : Finset (Fin n)) (hθ_L : ∀ k ∈ L, θ k ∈ Icc a b)
    {M t : ℝ} (hMt : 2 * Real.exp 1 * Real.sqrt (b / a) * Real.sqrt M ≤ t) :
    let ν : Measure (Fin n → ℝ) := Measure.pi fun k : Fin n ↦ expMeasure (θ k)
    let Ih : (Fin n → ℝ) → Finset (Fin n) := fun y ↦ by classical exact L.filter fun k ↦ A ≤ y k
    ν.real {y | ((Ih y).card : ℝ) ≤ M ∧ t ≤ (restrictedTupleLIS y (Ih y) : ℝ)} ≤
      1 / (2 : ℝ) ^ Real.sqrt t := by
  classical
  intro ν Ih
  have _ : ∀ k, IsProbabilityMeasure (expMeasure (θ k)) := fun k ↦
    isProbabilityMeasure_expMeasure (hθ_pos k)
  let H : Finset (Fin n) → Set (Fin n → ℝ) := fun S ↦ {y | Ih y = S}
  have hH_rect : ∀ S ∈ L.powerset,
      H S = univ.pi (fun k : Fin n ↦ if k ∈ S then Ici A else if k ∈ L then Iio A else univ) :=
    fun S hS ↦ by
      have hS_sub : S ⊆ L := Finset.mem_powerset.mp hS
      ext y; simp only [H, mem_ofPred_eq, Set.mem_pi, mem_univ, true_implies]
      refine ⟨fun hEq k ↦ ?_, fun hy ↦ ?_⟩
      · split_ifs with hkS hkL
        · rw [← hEq] at hkS; exact (Finset.mem_filter.mp hkS).2
        · exact by_contra fun hle ↦ hkS (hEq ▸ Finset.mem_filter.mpr ⟨hkL, not_lt.mp hle⟩)
        · trivial
      · ext k; simp only [Ih, Finset.mem_filter]
        refine ⟨fun ⟨hkL, hle⟩ ↦ by_contra fun hkS ↦ ?_, fun hkS ↦ ?_⟩
        · have hyk := hy k; simp only [hkS, hkL, ↓reduceIte, mem_Iio] at hyk; linarith
        · have hyk := hy k; simp only [hkS, ↓reduceIte, mem_Ici] at hyk; exact ⟨hS_sub hkS, hyk⟩
  have hH_meas : ∀ S ∈ L.powerset, MeasurableSet (H S) := fun S hS ↦ by
    rw [hH_rect S hS]; refine MeasurableSet.univ_pi fun k ↦ ?_
    split_ifs; exacts [measurableSet_Ici, measurableSet_Iio, MeasurableSet.univ]
  have hdisj : (L.powerset : Set (Finset (Fin n))).PairwiseDisjoint H :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  have huniv : (⋃ S ∈ L.powerset, H S) = Set.univ := by
    ext y; simp only [mem_iUnion, Finset.mem_powerset, H, mem_ofPred_eq, mem_univ, iff_true]
    exact ⟨Ih y, Finset.filter_subset _ _, rfl⟩
  have hsum_H : ∑ S ∈ L.powerset, ν.real (H S) = 1 := by
    have h1 := measure_biUnion_finset (μ := ν) hdisj hH_meas
    rw [huniv, measure_univ] at h1
    have h2 : (∑ S ∈ L.powerset, ν (H S)).toReal = 1 := by rw [← h1]; simp
    rwa [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top ν _] at h2
  have hproj_m : ∀ S : Finset (Fin n), Measurable (fun y : Fin n → ℝ ↦ restrictTuple y S) :=
    fun S ↦ by
      rw [show (fun y : Fin n → ℝ ↦ restrictTuple y S) = fun y j ↦ y (S.orderEmbOfFin rfl j) from
        funext fun y ↦ funext fun j ↦ restrictTuple_apply y S j]
      exact measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _
  let E : Set (Fin n → ℝ) := {y | ((Ih y).card : ℝ) ≤ M ∧ t ≤ (restrictedTupleLIS y (Ih y) : ℝ)}
  have hE_eq : E = ⋃ S ∈ L.powerset, (E ∩ H S) := by
    ext y; simp only [mem_iUnion, Finset.mem_powerset, mem_inter_iff, H, mem_ofPred_eq]
    exact ⟨fun hy ↦ ⟨Ih y, Finset.filter_subset _ _, hy, rfl⟩, fun ⟨_, _, hy, _⟩ ↦ hy⟩
  calc
    ν.real E = ν.real (⋃ S ∈ L.powerset, (E ∩ H S)) := by rw [← hE_eq]
    _ ≤ ∑ S ∈ L.powerset, ν.real (E ∩ H S) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ S ∈ L.powerset, ν.real (H S) * (1 / (2 : ℝ) ^ Real.sqrt t) := by
      refine Finset.sum_le_sum fun S hS ↦ ?_
      have hS_sub : S ⊆ L := Finset.mem_powerset.mp hS
      by_cases hcard_M : (S.card : ℝ) ≤ M
      · by_cases hcard_t : (S.card : ℝ) < t
        · rw [show E ∩ H S = ∅ by
            ext y; simp only [mem_inter_iff, E, H, mem_ofPred_eq, mem_empty_iff_false, iff_false]
            rintro ⟨⟨_, ht_le⟩, hEq⟩
            have : (restrictedTupleLIS y (Ih y) : ℝ) ≤ (S.card : ℝ) := by
              rw [hEq, restrictedTupleLIS_def]; exact_mod_cast seqLIS_le_card _
            linarith, measureReal_empty]; positivity
        · push Not at hcard_t
          by_cases hne : ν (H S) = 0
          · rw [Measure.real, measure_mono_null Set.inter_subset_right hne, ENNReal.toReal_zero]
            positivity
          · have hpos : 0 < ν.real (H S) := ENNReal.toReal_pos hne (measure_ne_top ν _)
            let Tset : Set (Fin S.card → ℝ) :=
              {z | 2 * Real.exp 1 * Real.sqrt (b / a) * Real.sqrt (S.card : ℝ) ≤ (seqLIS z : ℝ)}
            have hsub : E ∩ H S ⊆ H S ∩ (fun y : Fin n → ℝ ↦ restrictTuple y S) ⁻¹' Tset := by
              rintro y ⟨⟨_, htle⟩, hEq⟩; refine ⟨hEq, ?_⟩
              rw [show Ih y = S from hEq, restrictedTupleLIS_def] at htle
              exact ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcard_M)
                (by positivity)).trans hMt).trans htle
            have hT_m : MeasurableSet Tset :=
              measurableSet_le measurable_const (measurable_from_top.comp measurable_seqLIS)
            have hcond_eq : ν.real (H S ∩ (fun y : Fin n → ℝ ↦ restrictTuple y S) ⁻¹' Tset) =
                ν.real (H S) * ((ν[| H S]).map (fun y ↦ restrictTuple y S)).real Tset := by
              rw [map_measureReal_apply (hproj_m S) hT_m, measureReal_def (μ := ν[| H S]),
                cond_apply (hH_meas S hS), ENNReal.toReal_mul, ENNReal.toReal_inv,
                ← measureReal_def, ← measureReal_def, ← mul_assoc,
                mul_inv_cancel₀ hpos.ne', one_mul]
            have hcond_law : (ν[| H S]).map (fun y ↦ restrictTuple y S) =
                Measure.pi fun j : Fin S.card ↦
                  (expMeasure (θ (S.orderEmbOfFin rfl j)))[| Ici A] := by
              let D : Fin n → Set ℝ := fun k ↦
                if k ∈ S then Ici A else if k ∈ L then Iio A else univ
              have hD_ne : ∀ k, expMeasure (θ k) (D k) ≠ 0 := fun k hk ↦ hne (by
                rw [hH_rect S hS, Measure.pi_pi]
                exact Finset.prod_eq_zero (Finset.mem_univ k) hk)
              have _ : ∀ k, IsProbabilityMeasure ((expMeasure (θ k))[| D k]) := fun k ↦
                cond_isProbabilityMeasure (hD_ne k)
              rw [show ν[| H S] = Measure.pi fun k ↦ (expMeasure (θ k))[| D k] by
                  rw [hH_rect S hS]; exact cond_pi_univ_piNW _ D (by rwa [← hH_rect S hS]),
                show (fun y : Fin n → ℝ ↦ restrictTuple y S) =
                  fun y j ↦ y ((S.orderEmbOfFin rfl).toEmbedding j) from
                    funext fun y ↦ funext fun j ↦ restrictTuple_apply y S j,
                pi_map_comp_embNW _ (S.orderEmbOfFin rfl).toEmbedding]
              congr 1; funext j
              have hj : (S.orderEmbOfFin rfl).toEmbedding j ∈ S := Finset.orderEmbOfFin_mem S rfl j
              simp only [D, hj, ↓reduceIte]; rfl
            refine (measureReal_mono hsub (measure_ne_top ν _)).trans ?_
            rw [hcond_eq, hcond_law]
            exact mul_le_mul_of_nonneg_left ((lis_high_exponentials_tail_le hA ha hab
              (θ := fun j : Fin S.card ↦ θ (S.orderEmbOfFin rfl j))
              (fun j ↦ hθ_L _ (hS_sub (Finset.orderEmbOfFin_mem S rfl j)))).trans
              (one_div_le_one_div_of_le (Real.rpow_pos_of_pos zero_lt_two _)
                (Real.rpow_le_rpow_of_exponent_le one_le_two
                  (Real.sqrt_le_sqrt hcard_t)))) hpos.le
      · rw [show E ∩ H S = ∅ by
          ext y; simp only [mem_inter_iff, E, H, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          rintro ⟨⟨hM_le, _⟩, hEq⟩; rw [show Ih y = S from hEq] at hM_le; exact hcard_M hM_le,
          measureReal_empty]; positivity
    _ = (∑ S ∈ L.powerset, ν.real (H S)) * (1 / (2 : ℝ) ^ Real.sqrt t) := (Finset.sum_mul ..).symm
    _ = 1 / (2 : ℝ) ^ Real.sqrt t := by rw [hsum_H, one_mul]

private lemma tendsto_sqrt_mul_exp_neg {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) * (2 * Real.exp (-c * (n : ℝ)))) atTop (𝓝 0) := by
  have h1 := (tendsto_const_nhds (x := (2 : ℝ))).mul
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2 : ℝ) c hc).comp
      tendsto_natCast_atTop_atTop)
  rw [mul_zero] at h1
  exact h1.congr fun n ↦ by simp only [Function.comp_apply, ← Real.sqrt_eq_rpow]; ring

private lemma tendsto_sqrt_div_two_pow_sqrt {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) * (1 / (2 : ℝ) ^ Real.sqrt (c * Real.sqrt (n : ℝ))))
      atTop (𝓝 0) := by
  let t : ℕ → ℝ := fun n ↦ Real.sqrt (c * Real.sqrt (n : ℝ))
  have ht_tend : Tendsto t atTop atTop := Real.tendsto_sqrt_atTop.comp
    ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc)
  have h1 := (tendsto_const_nhds (x := c⁻¹)).mul
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 : ℝ) (Real.log 2)
      (Real.log_pos one_lt_two)).comp ht_tend)
  rw [mul_zero] at h1
  refine h1.congr fun n ↦ ?_
  have ht2 : (t n) ^ (2 : ℝ) = c * Real.sqrt (n : ℝ) := by
    rw [Real.rpow_two, Real.sq_sqrt (mul_nonneg hc.le (Real.sqrt_nonneg _))]
  have hexp : Real.exp (-(Real.log 2) * t n) = 1 / (2 : ℝ) ^ t n := by
    rw [neg_mul, Real.exp_neg, ← Real.rpow_def_of_pos zero_lt_two, one_div]
  simp only [Function.comp_apply, ht2, hexp, ← mul_assoc, inv_mul_cancel_left₀ hc.ne']; rfl

private lemma nwBand_fixed_alpha_beta {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ico (0 : ℝ) 1)) (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t)
    {α β a b : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (ha_pos : 0 < a) (hab : a < b)
    (hf_ab : ∀ t ∈ Icc (0 : ℝ) ((α + 1) / 2), extIcoNW f t ∈ Icc a b) :
    let η : ℝ := 2 * Real.exp 1 * Real.sqrt ((b / a) * (1 - β ^ 2))
    (@LimsupInProbLe (fun n ↦ Equiv.Perm (Fin n)) (fun _ ↦ ⊤)
      (fun n ↦ @unitSquareSamplePerm n (lucePermutonMeasure f) ⊤)
      (fun n σ ↦ (restrictedLIS σ (nwBandSet σ α β) : ℝ) / Real.sqrt (n : ℝ)) η) ∧
    Filter.limsup (fun n : ℕ ↦
      (let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
        ∫ σ, (restrictedLIS σ (nwBandSet σ α β) : ℝ) / Real.sqrt (n : ℝ)
          ∂(@unitSquareSamplePerm n (lucePermutonMeasure f) ⊤))) atTop ≤ η := by
  classical
  intro η
  let f' : ℝ → ℝ := extIcoNW f
  have hf'_meas : Measurable f' := measurable_extIcoNW hf_cont
  have hf'_pos : ∀ t, 0 < f' t := extIcoNW_pos hf_pos
  have hperm_eq : lucePermutonMeasure f' = lucePermutonMeasure f := lucePermutonMeasure_extIcoNW f
  have hpermuton : IsPermuton (lucePermutonMeasure f') :=
    isPermuton_lucePermutonMeasure hf'_meas (fun t _ ↦ hf'_pos t)
  have _ : IsProbabilityMeasure (lucePermutonMeasure f') := hpermuton.isProbabilityMeasure
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hb_pos : 0 < b := ha_pos.trans hab
  let α' : ℝ := (α + 1) / 2
  let β' : ℝ := β ^ 2
  have hα' : α < α' ∧ α' < 1 := ⟨by dsimp [α']; linarith [hα.2], by dsimp [α']; linarith [hα.2]⟩
  have hβ' : 0 < β' ∧ β' < β := ⟨pow_pos hβ.1 2, by dsimp [β']; nlinarith [hβ.1, hβ.2]⟩
  have hβ'_lt1 : β' < 1 := hβ'.2.trans hβ.2
  let A : ℝ := luceCdfInv f' β'
  have hA_pos : 0 < A := luceCdfInv_pos hf'_meas (fun t _ ↦ hf'_pos t) ⟨hβ'.1, hβ'_lt1⟩
  have hF_A : luceCdf f' A = β' :=
    luceCdf_luceCdfInv hf'_meas (fun t _ ↦ hf'_pos t) ⟨hβ'.1.le, hβ'_lt1⟩
  let δu : ℝ := (α' - α) / 2
  let δv : ℝ := (β - β') / 2
  have hδu_pos : 0 < δu := by dsimp [δu]; linarith [hα'.1]
  have hδv_pos : 0 < δv := by dsimp [δv]; linarith [hβ'.2]
  have hF_meas : Measurable (luceCdf f') := by
    rw [show luceCdf f' = fun x ↦ 1 - ∫ t in Ioc (0 : ℝ) 1, Real.exp (-x * f' t) from
      funext fun x ↦ by rw [luceCdf_def, intervalIntegral.integral_of_le zero_le_one]]
    exact measurable_const.sub
      ((((measurable_fst.neg).mul (hf'_meas.comp measurable_snd)).exp).stronglyMeasurable
        |>.integral_prod_right'.measurable)
  let φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, luceCdf f' (p.2 / f' p.1))
  have hφ_m : Measurable φ := measurable_fst.prodMk
    (hF_meas.comp (measurable_snd.div (hf'_meas.comp measurable_fst)))
  let μU : ∀ n, Measure (Fin n → ℝ) := fun n ↦ Measure.pi fun _ : Fin n ↦ unitUniformMeasure
  let μE : ∀ n, Measure (Fin n → ℝ) := fun n ↦ Measure.pi fun _ : Fin n ↦ expMeasure 1
  let Ψ : ∀ n, (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ × ℝ :=
    fun _ p i ↦ (p.1 i, luceCdf f' (p.2 i / f' (p.1 i)))
  have hΨ_m : ∀ n, Measurable (Ψ n) := fun n ↦ measurable_pi_iff.mpr fun i ↦
    ((measurable_pi_apply i).comp measurable_fst).prodMk
      (hF_meas.comp (((measurable_pi_apply i).comp measurable_snd).div
        (hf'_meas.comp ((measurable_pi_apply i).comp measurable_fst))))
  have hVm : ∀ n, Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ fun i ↦ (Ψ n p i).2) := fun n ↦
    measurable_pi_iff.mpr fun i ↦ measurable_snd.comp ((measurable_pi_apply i).comp (hΨ_m n))
  have hpi_eq : ∀ n, (Measure.pi fun _ : Fin n ↦ lucePermutonMeasure f') =
      ((μU n).prod (μE n)).map (Ψ n) := fun n ↦ by
    have hmp := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
      (fun _ ↦ unitUniformMeasure) (fun _ ↦ expMeasure 1)).symm
    have hφpi : Measurable (fun x : Fin n → ℝ × ℝ ↦ fun i ↦ φ (x i)) :=
      measurable_pi_iff.mpr fun i ↦ hφ_m.comp (measurable_pi_apply i)
    rw [lucePermutonMeasure_def, ← pi_map_coordNW _ _ (fun _ ↦ hφ_m), ← hmp.map_eq,
      Measure.map_map hφpi hmp.measurable]; rfl
  have hsample_eq : ∀ n, @unitSquareSamplePerm n (lucePermutonMeasure f) ⊤ =
      @Measure.map _ _ _ ⊤ (finPointPerm ∘ Ψ n) ((μU n).prod (μE n)) := fun n ↦ by
    let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
    rw [← hperm_eq, unitSquareSamplePerm_def, hpi_eq n,
      Measure.map_map measurable_finPointPerm (hΨ_m n)]
  let Bbox : Set (ℝ × ℝ) := Icc (0 : ℝ) α' ×ˢ Icc β' 1
  have hBbox_m : MeasurableSet Bbox := measurableSet_Icc.prod measurableSet_Icc
  let pBox : ℝ := (lucePermutonMeasure f').real Bbox
  have hpBox_le : pBox ≤ 1 - β' :=
    (measureReal_mono (Set.prod_mono (Icc_subset_Icc_right hα'.2.le) Subset.rfl)
      (measure_ne_top _ _)).trans_eq
      (hpermuton.measureReal_Icc_prod_Icc_snd hβ'.1.le hβ'_lt1.le le_rfl)
  have hV_law : ∀ n, ((μU n).prod (μE n)).map (fun p i ↦ (Ψ n p i).2) = μU n := fun n ↦ by
    have hsnd : Measurable (fun X : Fin n → ℝ × ℝ ↦ fun i ↦ (X i).2) :=
      measurable_pi_iff.mpr fun i ↦ measurable_snd.comp (measurable_pi_apply i)
    rw [show (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ fun i ↦ (Ψ n p i).2) =
        (fun X : Fin n → ℝ × ℝ ↦ fun i ↦ (X i).2) ∘ Ψ n from rfl,
      ← Measure.map_map hsnd (hΨ_m n), ← hpi_eq n,
      pi_map_coordNW _ (fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd)]
    congr 1; funext _; exact hpermuton.snd_eq
  have hae_u : ∀ n, ∀ᵐ u ∂(μU n), ∀ i : Fin n, u i ∈ Ioo (0 : ℝ) 1 := fun n ↦ ae_all_iff.mpr fun i ↦
    (measurePreserving_eval (fun _ : Fin n ↦ unitUniformMeasure) i).quasiMeasurePreserving.ae
      ae_mem_Ioo_unitUniformMeasure
  have hae_e : ∀ n, ∀ᵐ e ∂(μE n), ∀ i : Fin n, 0 < e i := fun n ↦ ae_all_iff.mpr fun i ↦
    (measurePreserving_eval (fun _ : Fin n ↦ expMeasure 1) i).quasiMeasurePreserving.ae
      (TauCeti.Probability.ae_pos_expMeasure 1)
  let EbadUV : ∀ n, Set ((Fin n → ℝ) × (Fin n → ℝ)) := fun n ↦
    {p | (∃ k : Fin n, δu < |p.1 (Tuple.sort p.1 k) - (k : ℝ) / (n : ℝ)|) ∨
      (∃ k : Fin n, δv <
        |(fun i ↦ (Ψ n p i).2) (Tuple.sort (fun i ↦ (Ψ n p i).2) k) - (k : ℝ) / (n : ℝ)|)}
  have hbad_UV : ∀ n : ℕ, 1 ≤ n → ((μU n).prod (μE n)).real (EbadUV n) ≤
      2 * Real.exp (-2 * (n : ℝ) * δu ^ 2) + 2 * Real.exp (-2 * (n : ℝ) * δv ^ 2) := fun n hn ↦ by
    have h1 := map_measureReal_apply measurable_fst (measurableSet_dkw_devNW n δu)
      (μ := (μU n).prod (μE n))
    rw [Measure.map_fst_prod, measure_univ, one_smul] at h1
    have h2 := map_measureReal_apply (hVm n) (measurableSet_dkw_devNW n δv)
      (μ := (μU n).prod (μE n))
    rw [hV_law n] at h2
    exact (measureReal_union_le _ _).trans (add_le_add
      (h1.symm.trans_le (dkw_uniform_order_statistics_pi hn hδu_pos.le))
      (h2.symm.trans_le (dkw_uniform_order_statistics_pi hn hδv_pos.le)))
  let gFn : ∀ n, (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ := fun _ p k ↦
    p.2 (Tuple.sort p.1 k) / f' (p.1 (Tuple.sort p.1 k))
  have hgFn_m : ∀ n, Measurable (gFn n) := fun n ↦ measurable_pi_iff.mpr fun k ↦
    (measurable_eval_sortNW measurable_fst measurable_snd k).div
      (hf'_meas.comp ((measurable_orderStatNW k).comp measurable_fst))
  let IhFn : ∀ n, (Fin n → ℝ) × (Fin n → ℝ) → Finset (Fin n) := fun n p ↦
    Finset.univ.filter fun k : Fin n ↦ p.1 (Tuple.sort p.1 k) ≤ α' ∧ A ≤ gFn n p k
  have hIhFn_m : ∀ n, @Measurable _ _ _ ⊤ (IhFn n) := fun n ↦ measurable_filter_finsetNW fun k ↦
    (measurableSet_le ((measurable_orderStatNW k).comp measurable_fst) measurable_const).inter
      (measurableSet_le measurable_const ((measurable_pi_apply k).comp (hgFn_m n)))
  let ZFn : ∀ n, (Fin n → ℝ) × (Fin n → ℝ) → ℕ := fun n p ↦ restrictedTupleLIS (gFn n p) (IhFn n p)
  have hZFn_m : ∀ n, Measurable (ZFn n) := fun n ↦
    measurable_restrictedTupleLIS_compNW (hgFn_m n) (hIhFn_m n)
  let Nbox : ∀ n, (Fin n → ℝ) × (Fin n → ℝ) → ℕ := fun n p ↦
    ∑ i : Fin n, if Ψ n p i ∈ Bbox then (1 : ℕ) else 0
  have hNbox_m : ∀ n, Measurable (Nbox n) := fun n ↦ Finset.measurable_sum _ fun i _ ↦
    Measurable.ite (hBbox_m.preimage ((measurable_pi_apply i).comp (hΨ_m n)))
      measurable_const measurable_const
  have hgood_dom : ∀ {n : ℕ}, 1 ≤ n → 1 / (n : ℝ) ≤ δv → ∀ {p : (Fin n → ℝ) × (Fin n → ℝ)},
      (∀ i, p.1 i ∈ Ioo (0 : ℝ) 1) → (∀ i, 0 < p.2 i) → Function.Injective (fun i ↦ (Ψ n p i).2) →
      p ∉ EbadUV n →
      restrictedLIS (finPointPerm (Ψ n p)) (nwBandSet (finPointPerm (Ψ n p)) α β) ≤ ZFn n p :=
    fun {n} hn hinv {p} _ hepos hVInj hnot ↦ by
      simp only [EbadUV, mem_ofPred_eq, not_or, not_exists, not_lt] at hnot
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      let sortU := Tuple.sort p.1
      have hsub : nwBandSet (finPointPerm (Ψ n p)) α β ⊆ IhFn n p := fun k hk ↦ by
        rw [nwBandSet_def] at hk; have hk' := Finset.mem_filter.mp hk
        have hku : p.1 (sortU k) ≤ α' := by
          have hk1 : (k : ℝ) / (n : ℝ) ≤ α := (div_le_iff₀ hn_pos).mpr (by linarith [hk'.2.1])
          have h1 := (abs_le.mp (hnot.1 k)).2; dsimp only [δu] at h1; linarith
        have hkV : β' ≤ (Ψ n p (sortU k)).2 := by
          let r := finPointPerm (Ψ n p) k
          have hr_eq : (Ψ n p (Tuple.sort (fun i ↦ (Ψ n p i).2) r)).2 = (Ψ n p (sortU k)).2 := by
            dsimp only [r, finPointPerm_apply]
            rw [show (fun i ↦ (Ψ n p i).1) = p.1 from rfl, Equiv.apply_symm_apply]
          have hr_ge : β - 1 / (n : ℝ) ≤ (r : ℝ) / (n : ℝ) := by
            rw [le_div_iff₀ hn_pos, sub_mul, one_div_mul_cancel hn_pos.ne']; linarith [hk'.2.2]
          have h2 := (abs_le.mp (hnot.2 r)).1
          rw [hr_eq] at h2; dsimp only [δv] at h2 hinv; linarith
        have hkA : A ≤ gFn n p k := by
          rw [← (strictMonoOn_luceCdf hf'_meas (fun t _ ↦ hf'_pos t)).le_iff_le
            hA_pos.le (div_pos (hepos _) (hf'_pos _)).le, hF_A]
          exact hkV
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hku, hkA⟩
      have hg_inj : Function.Injective (gFn n p) := fun x y hxy ↦
        sortU.injective (hVInj (show luceCdf f' (gFn n p x) = luceCdf f' (gFn n p y) by rw [hxy]))
      have hperm_eq' : finPointPerm (Ψ n p) = inducedPerm (gFn n p) := by
        rw [finPointPerm_eq_inducedPerm_sortNW hVInj,
          show (fun r ↦ (Ψ n p (Tuple.sort (fun i ↦ (Ψ n p i).1) r)).2) =
            luceCdf f' ∘ gFn n p from funext fun _ ↦ rfl]
        have hg_nn : ∀ r, gFn n p r ∈ Ici (0 : ℝ) := fun r ↦ (div_pos (hepos _) (hf'_pos _)).le
        have hinjF : Function.Injective (luceCdf f' ∘ gFn n p) := fun x y hxy ↦
          hg_inj ((strictMonoOn_luceCdf hf'_meas (fun t _ ↦ hf'_pos t)).injOn
            (hg_nn x) (hg_nn y) hxy)
        rw [inducedPerm_eq_iff hinjF]
        exact fun x y hxy ↦ strictMonoOn_luceCdf hf'_meas (fun t _ ↦ hf'_pos t) (hg_nn _) (hg_nn _)
          (((inducedPerm_eq_iff hg_inj (inducedPerm (gFn n p))).mp rfl) hxy)
      rw [hperm_eq'] at hsub ⊢
      rw [restrictedLIS_inducedPerm_eqNW hg_inj]; exact restrictedTupleLIS_mono (gFn n p) hsub
  have hae_reg : ∀ n, ∀ᵐ p ∂((μU n).prod (μE n)),
      (∀ i, p.1 i ∈ Ioo (0 : ℝ) 1) ∧ (∀ i, 0 < p.2 i) ∧
      Function.Injective (fun i ↦ (Ψ n p i).2) := fun n ↦ by
    have hV_inj : ∀ᵐ p ∂((μU n).prod (μE n)), Function.Injective (fun i ↦ (Ψ n p i).2) := by
      rw [ae_map_iff (hVm n).aemeasurable (measurableSet_injective_finNW n) |>.symm, hV_law n]
      exact ae_injective_pi_unitUniformNW n
    exact (measurePreserving_fst.quasiMeasurePreserving.ae (hae_u n)).and
      ((measurePreserving_snd.quasiMeasurePreserving.ae (hae_e n)).and hV_inj)
  have hg_law : ∀ (n : ℕ) (u : Fin n → ℝ),
      (μE n).map (fun e k ↦ e (Tuple.sort u k) / f' (u (Tuple.sort u k))) =
        Measure.pi fun k : Fin n ↦ expMeasure (f' (u (Tuple.sort u k))) := fun n u ↦ by
    let τ := Tuple.sort u; let θ := fun k ↦ f' (u (τ k))
    have hdiv : Measurable (fun z : Fin n → ℝ ↦ fun k ↦ z k / θ k) :=
      measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply k).div measurable_const
    rw [show (fun e : Fin n → ℝ ↦ fun k ↦ e (τ k) / θ k) =
        (fun z k ↦ z k / θ k) ∘ (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) τ.symm) from
          funext fun e ↦ funext fun k ↦ by
            simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply],
      ← Measure.map_map hdiv (MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) τ.symm).measurable,
      (measurePreserving_piCongrLeft (fun _ : Fin n ↦ expMeasure 1) τ.symm).map_eq,
      pi_map_coordNW _ (fun k z ↦ z / θ k) (fun _ ↦ measurable_id.div measurable_const)]
    congr 1; funext k; exact expMeasure_scale_div (hf'_pos _)
  have hcard_Bbox : ∀ {n : ℕ} {p : (Fin n → ℝ) × (Fin n → ℝ)},
      (∀ i, p.1 i ∈ Ioo (0 : ℝ) 1) → (∀ i, 0 < p.2 i) → (IhFn n p).card = Nbox n p :=
    fun {n p} huIoo hepos ↦ by
      dsimp only [Nbox]; rw [← Finset.card_filter]
      refine Finset.card_bij (fun k _ ↦ Tuple.sort p.1 k) ?_
        (fun _ _ _ _ h ↦ (Tuple.sort p.1).injective h) ?_
      · intro k hk; have hk' := (Finset.mem_filter.mp hk).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨(huIoo _).1.le, hk'.1⟩, ?_, ?_⟩
        · dsimp only [Ψ]; rw [← hF_A]
          exact (strictMonoOn_luceCdf hf'_meas (fun t _ ↦ hf'_pos t)).monotoneOn
            hA_pos.le (div_pos (hepos _) (hf'_pos _)).le hk'.2
        · dsimp only [Ψ]; rw [luceCdf_def, sub_le_self_iff]
          exact intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ (Real.exp_pos _).le
      · intro i hi; have hi' := (Finset.mem_filter.mp hi).2
        refine ⟨(Tuple.sort p.1).symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩,
          Equiv.apply_symm_apply _ _⟩
        · rw [Equiv.apply_symm_apply]; exact hi'.1.2
        · dsimp only [gFn]; rw [Equiv.apply_symm_apply]
          exact ((strictMonoOn_luceCdf hf'_meas (fun t _ ↦ hf'_pos t)).le_iff_le
            hA_pos.le (div_pos (hepos i) (hf'_pos (p.1 i))).le).mp (hF_A.symm ▸ hi'.2.1)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / δv)
  have hN₁_cond : ∀ n : ℕ, max 1 N₁ ≤ n → 1 ≤ n ∧ 1 / (n : ℝ) ≤ δv := fun n hn ↦
    ⟨(le_max_left _ _).trans hn, by
      have hlt := hN₁.trans_le (Nat.cast_le.mpr ((le_max_right _ _).trans hn))
      rw [div_lt_iff₀ hδv_pos] at hlt
      exact (div_le_iff₀ (Nat.cast_pos.mpr ((le_max_left _ _).trans hn))).mpr (by linarith)⟩
  have hIhu_m : ∀ (n : ℕ) (u : Fin n → ℝ), @Measurable _ _ _ ⊤ (fun y : Fin n → ℝ ↦
      (Finset.univ.filter fun k : Fin n ↦ u (Tuple.sort u k) ≤ α').filter fun k ↦ A ≤ y k) :=
    fun n u ↦ by
      let _ : MeasurableSpace (Finset (Fin n)) := ⊤
      rw [show (fun y : Fin n → ℝ ↦ (Finset.univ.filter fun k : Fin n ↦
            u (Tuple.sort u k) ≤ α').filter fun k ↦ A ≤ y k) =
          fun y ↦ Finset.univ.filter fun k : Fin n ↦ u (Tuple.sort u k) ≤ α' ∧ A ≤ y k from
        funext fun y ↦ by ext k; simp]
      exact measurable_filter_finsetNW fun k ↦
        (MeasurableSet.const _).inter (measurableSet_le measurable_const (measurable_pi_apply k))
  -- Core super-polynomial tail bound: for every δ > 0, P(X_n ≥ η + δ) ≤ g_tail n with √n g_tail → 0
  have htail_core : ∀ δ : ℝ, 0 < δ → ∃ g_tail : ℕ → ℝ,
      Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) * g_tail n) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop,
        (@Measure.real (Equiv.Perm (Fin n)) ⊤ (@unitSquareSamplePerm n (lucePermutonMeasure f) ⊤))
          {σ | η + δ ≤ (restrictedLIS σ (nwBandSet σ α β) : ℝ) / Real.sqrt (n : ℝ)} ≤
          g_tail n := by
    intro δ hδ
    let c_fac : ℝ := 2 * Real.exp 1 * Real.sqrt (b / a)
    obtain ⟨γ, hγ_pos, hγ_ball⟩ := Metric.continuousAt_iff.mp
      (((continuous_const (y := c_fac)).mul Real.continuous_sqrt).continuousAt (x := 1 - β')) δ hδ
    have hγ_bd : c_fac * Real.sqrt (1 - β' + γ / 2) ≤ η + δ := by
      have hb := hγ_ball (by
        rw [Real.dist_eq, show 1 - β' + γ / 2 - (1 - β') = γ / 2 by ring,
          abs_of_pos (half_pos hγ_pos)]; linarith)
      rw [Real.dist_eq] at hb
      have hη_eq : c_fac * Real.sqrt (1 - β') = η := by
        dsimp only [c_fac, η]; rw [Real.sqrt_mul (div_nonneg hb_pos.le ha_pos.le)]; ring
      have hlt : c_fac * Real.sqrt (1 - β' + γ / 2) - c_fac * Real.sqrt (1 - β') < δ := by
        simpa [Pi.mul_apply] using (abs_lt.mp hb).2
      linarith
    let g_tail : ℕ → ℝ := fun n ↦
      (2 * Real.exp (-2 * (n : ℝ) * δu ^ 2) + 2 * Real.exp (-2 * (n : ℝ) * δv ^ 2)) +
        2 * Real.exp (-2 * (γ / 2) ^ 2 * (n : ℝ)) +
        1 / (2 : ℝ) ^ Real.sqrt ((η + δ) * Real.sqrt (n : ℝ))
    refine ⟨g_tail, ?_, ?_⟩
    · have h1 : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) * (2 * Real.exp (-2 * (n : ℝ) * δu ^ 2)))
          atTop (𝓝 0) :=
        (tendsto_sqrt_mul_exp_neg (c := 2 * δu ^ 2) (by positivity)).congr fun n ↦ by
          congr 3; ring
      have h2 : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) * (2 * Real.exp (-2 * (n : ℝ) * δv ^ 2)))
          atTop (𝓝 0) :=
        (tendsto_sqrt_mul_exp_neg (c := 2 * δv ^ 2) (by positivity)).congr fun n ↦ by
          congr 3; ring
      have h3 : Tendsto (fun n : ℕ ↦
          Real.sqrt (n : ℝ) * (2 * Real.exp (-2 * (γ / 2) ^ 2 * (n : ℝ)))) atTop (𝓝 0) :=
        (tendsto_sqrt_mul_exp_neg (c := 2 * (γ / 2) ^ 2) (by positivity)).congr fun n ↦ by
          congr 3; ring
      have h4 := tendsto_sqrt_div_two_pow_sqrt (c := η + δ) (by positivity)
      simpa [g_tail, mul_add] using ((h1.add h2).add h3).add h4
    · filter_upwards [eventually_ge_atTop (max 1 N₁)] with n hn
      obtain ⟨hn1, hinv_dv⟩ := hN₁_cond n hn
      let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
      let P := (μU n).prod (μE n)
      have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)
      rw [hsample_eq n, map_measureReal_apply (measurable_finPointPerm.comp (hΨ_m n)) (by trivial)]
      let EbigN : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
        {p | (1 - β' + γ / 2) * (n : ℝ) < (Nbox n p : ℝ)}
      let Ehigh : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
        {p | (Nbox n p : ℝ) ≤ (1 - β' + γ / 2) * (n : ℝ) ∧
          (η + δ) * Real.sqrt (n : ℝ) ≤ (ZFn n p : ℝ)}
      have hcover : P.real ((finPointPerm ∘ Ψ n) ⁻¹'
          {σ | η + δ ≤ (restrictedLIS σ (nwBandSet σ α β) : ℝ) / Real.sqrt (n : ℝ)}) ≤
          P.real (EbadUV n) + P.real EbigN + P.real Ehigh := by
        have hle : P.real ((finPointPerm ∘ Ψ n) ⁻¹'
            {σ | η + δ ≤ (restrictedLIS σ (nwBandSet σ α β) : ℝ) / Real.sqrt (n : ℝ)}) ≤
            P.real (EbadUV n ∪ EbigN ∪ Ehigh) := by
          rw [Measure.real, Measure.real]
          refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
          filter_upwards [hae_reg n] with p ⟨huIoo, hepos, hVInj⟩ hp
          simp only [mem_preimage, mem_ofPred_eq, Function.comp_apply, le_div_iff₀ hsqrt_pos] at hp
          by_cases h1 : p ∈ EbadUV n
          · exact Or.inl (Or.inl h1)
          · by_cases h2 : p ∈ EbigN
            · exact Or.inl (Or.inr h2)
            · exact Or.inr ⟨not_lt.mp h2,
                hp.trans (Nat.cast_le.mpr (hgood_dom hn1 hinv_dv huIoo hepos hVInj h1))⟩
        exact hle.trans ((measureReal_union_le _ _).trans
          (add_le_add (measureReal_union_le _ _) le_rfl))
      have hEbigN : P.real EbigN ≤ 2 * Real.exp (-2 * (γ / 2) ^ 2 * (n : ℝ)) := by
        let Q := Measure.pi fun _ : Fin n ↦ lucePermutonMeasure f'
        let hfn : (Fin n → ℝ × ℝ) → ℝ := fun X ↦ ∑ i : Fin n, if X i ∈ Bbox then (1 : ℝ) else 0
        have hh_m : Measurable hfn := Finset.measurable_sum _ fun i _ ↦ Measurable.ite
          (hBbox_m.preimage (measurable_pi_apply i)) measurable_const measurable_const
        have hmean : ∫ X, hfn X ∂Q = (n : ℝ) * pBox := by
          rw [integral_finset_sum_realNW _ fun i _ ↦ (integrable_const (1 : ℝ)).mono'
            (Measurable.ite (hBbox_m.preimage (measurable_pi_apply i))
              measurable_const measurable_const).aestronglyMeasurable
            (ae_of_all _ fun X ↦ by split_ifs <;> simp)]
          have hterm : ∀ i : Fin n, ∫ X, (if X i ∈ Bbox then (1 : ℝ) else 0) ∂Q = pBox := fun i ↦ by
            rw [show (fun X : Fin n → ℝ × ℝ ↦ if X i ∈ Bbox then (1 : ℝ) else 0) =
                Set.indicator ((Function.eval i) ⁻¹' Bbox) (fun _ ↦ (1 : ℝ)) from
                  funext fun X ↦ by by_cases h : X i ∈ Bbox <;> simp [h],
              integral_indicator_const (1 : ℝ) (hBbox_m.preimage (measurable_pi_apply i)),
              smul_eq_mul, mul_one, Measure.real,
              (measurePreserving_eval (fun _ : Fin n ↦ lucePermutonMeasure f') i).measure_preimage
                hBbox_m.nullMeasurableSet]; rfl
          simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        have hmcd := mcdiarmid_inequality (P := Q) (α := ℝ × ℝ) hn1 (Z := fun i X ↦ X i)
          (fun i ↦ measurable_pi_apply i)
          (iIndepFun_pi (μ := fun _ : Fin n ↦ lucePermutonMeasure f') (fun _ ↦ aemeasurable_id))
          hh_m zero_lt_one (fun i z w ↦ by
            have hsub : hfn z - hfn (Function.update z i w) =
                (if z i ∈ Bbox then (1 : ℝ) else 0) - (if w ∈ Bbox then (1 : ℝ) else 0) := by
              dsimp only [hfn]; rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
              · simp
              · intro j _ hji; simp [Function.update_of_ne hji]
              · intro hi; exact absurd (Finset.mem_univ i) hi
            rw [hsub]; split_ifs <;> norm_num) (t := (γ / 2) * (n : ℝ)) (by positivity)
        have hpull : P.real EbigN ≤
            Q.real {X : Fin n → ℝ × ℝ | (γ / 2) * (n : ℝ) < |hfn X - ∫ X', hfn X' ∂Q|} := by
          let Sdev : Set (Fin n → ℝ × ℝ) :=
            {X | (γ / 2) * (n : ℝ) < |hfn X - ∫ X', hfn X' ∂Q|}
          have hms : MeasurableSet Sdev := measurableSet_lt measurable_const
            (continuous_abs.measurable.comp (hh_m.sub measurable_const))
          rw [show Q.real Sdev = (P.map (Ψ n)).real Sdev from congrArg (fun ν ↦ ν.real Sdev)
            (hpi_eq n), map_measureReal_apply (hΨ_m n) hms]
          refine measureReal_mono (fun p hp ↦ ?_) (measure_ne_top P _)
          simp only [Sdev, mem_preimage, mem_ofPred_eq, hmean]
          have hp' : (1 - β' + γ / 2) * (n : ℝ) < (Nbox n p : ℝ) := hp
          have hNp : (Nbox n p : ℝ) = hfn (Ψ n p) := by
            dsimp only [Nbox, hfn]; push_cast
            exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
          exact (by nlinarith [hp', hNp, hpBox_le, Nat.cast_nonneg (α := ℝ) n] :
            (γ / 2) * (n : ℝ) < hfn (Ψ n p) - (n : ℝ) * pBox).trans_le (le_abs_self _)
        exact hpull.trans (hmcd.trans_eq (by congr 2; field_simp [(Nat.cast_pos.mpr hn1).ne']))
      have hEhigh : P.real Ehigh ≤ 1 / (2 : ℝ) ^ Real.sqrt ((η + δ) * Real.sqrt (n : ℝ)) := by
        have hEhigh_m : MeasurableSet Ehigh := by
          have h1 : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ (Nbox n p : ℝ)) :=
            measurable_from_top.comp (hNbox_m n)
          have h2 : Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ (ZFn n p : ℝ)) :=
            measurable_from_top.comp (hZFn_m n)
          exact (measurableSet_le h1 measurable_const).inter (measurableSet_le measurable_const h2)
        rw [Measure.real, Measure.prod_apply hEhigh_m]
        have hslice : ∀ᵐ u ∂(μU n), (μE n) (Prod.mk u ⁻¹' Ehigh) ≤
            ENNReal.ofReal (1 / (2 : ℝ) ^ Real.sqrt ((η + δ) * Real.sqrt (n : ℝ))) := by
          filter_upwards [hae_u n] with u huIoo
          have _ : ∀ k : Fin n, IsProbabilityMeasure (expMeasure (f' (u (Tuple.sort u k)))) :=
            fun k ↦ isProbabilityMeasure_expMeasure (hf'_pos _)
          let Lu := Finset.univ.filter fun k : Fin n ↦ u (Tuple.sort u k) ≤ α'
          let g_u : (Fin n → ℝ) → (Fin n → ℝ) :=
            fun e k ↦ e (Tuple.sort u k) / f' (u (Tuple.sort u k))
          have hgu_m : Measurable g_u :=
            measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply _).div measurable_const
          let Ih_u : (Fin n → ℝ) → Finset (Fin n) := fun y ↦ Lu.filter fun k ↦ A ≤ y k
          let Sset : Set (Fin n → ℝ) := {y | ((Ih_u y).card : ℝ) ≤ (1 - β' + γ / 2) * (n : ℝ) ∧
            (η + δ) * Real.sqrt (n : ℝ) ≤ (restrictedTupleLIS y (Ih_u y) : ℝ)}
          have hSset_m : MeasurableSet Sset := by
            let _ : MeasurableSpace (Finset (Fin n)) := ⊤
            have h1 : Measurable (fun y : Fin n → ℝ ↦ ((Ih_u y).card : ℝ)) :=
              (measurable_from_top (f := fun S : Finset (Fin n) ↦ (S.card : ℝ))).comp (hIhu_m n u)
            have h2 : Measurable (fun y : Fin n → ℝ ↦ (restrictedTupleLIS y (Ih_u y) : ℝ)) :=
              measurable_from_top.comp
                (measurable_restrictedTupleLIS_compNW measurable_id (hIhu_m n u))
            exact (measurableSet_le h1 measurable_const).inter
              (measurableSet_le measurable_const h2)
          have hpre_ae : (Prod.mk u ⁻¹' Ehigh) =ᵐ[μE n] g_u ⁻¹' Sset := by
            filter_upwards [hae_e n] with e hepos
            have hIh_eq : IhFn n (u, e) = Ih_u (g_u e) := by ext k; simp [IhFn, Ih_u, Lu, gFn, g_u]
            have hcard_eq : (Ih_u (g_u e)).card = Nbox n (u, e) :=
              hIh_eq ▸ hcard_Bbox (p := (u, e)) huIoo hepos
            simp only [mem_preimage, Ehigh, Sset, mem_ofPred_eq, ZFn, hIh_eq, ← hcard_eq]; rfl
          rw [measure_congr hpre_ae, ← Measure.map_apply hgu_m hSset_m, hg_law n u,
            ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def]
          exact ENNReal.ofReal_le_ofReal (nwBand_high_exp_tail_bound hA_pos ha_pos hab
            (fun k ↦ hf'_pos (u (Tuple.sort u k))) Lu
            (fun k hk ↦ hf_ab _ ⟨(huIoo _).1.le, (Finset.mem_filter.mp hk).2⟩) (by
              rw [Real.sqrt_mul (by positivity)]
              have := mul_le_mul_of_nonneg_right hγ_bd hsqrt_pos.le
              dsimp only [c_fac] at this; linarith))
        have hint_le : ∫⁻ u, (μE n) (Prod.mk u ⁻¹' Ehigh) ∂(μU n) ≤
            ENNReal.ofReal (1 / (2 : ℝ) ^ Real.sqrt ((η + δ) * Real.sqrt (n : ℝ))) :=
          (lintegral_mono_ae hslice).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hint_le).trans_eq
          (ENNReal.toReal_ofReal (by positivity))
      exact hcover.trans (add_le_add (add_le_add (hbad_UV n hn1) hEbigN) hEhigh)
  -- Deduce both (a) LimsupInProbLe and (b) limsup of expectations from htail_core
  constructor
  · rw [@limsupInProbLe_eqNW (fun n ↦ Equiv.Perm (Fin n)) (fun _ ↦ ⊤)]; intro δ hδ
    obtain ⟨g_tail, hsg_tend, hev⟩ := htail_core δ hδ
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsg_tend
    filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
    have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn1)
    exact hn.trans (le_mul_of_one_le_left (measureReal_nonneg.trans hn) h1)
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    obtain ⟨g_tail, hsg_tend, hev⟩ := htail_core δ hδ
    have hcob : IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ ↦
        let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
        ∫ σ, (restrictedLIS σ (nwBandSet σ α β) : ℝ) / Real.sqrt (n : ℝ)
          ∂(@unitSquareSamplePerm n (lucePermutonMeasure f) ⊤)) :=
      isCoboundedUnder_le_of_le atTop (x := (0 : ℝ)) fun n ↦ by
        let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
        exact integral_nonneg fun σ ↦ div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
    have hv_tend : Tendsto (fun n : ℕ ↦ (η + δ) + Real.sqrt (n : ℝ) * g_tail n) atTop (𝓝 (η + δ)) :=
      by simpa using tendsto_const_nhds.add hsg_tend
    have hev_int : ∀ᶠ n : ℕ in atTop,
        (let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
          ∫ σ, (restrictedLIS σ (nwBandSet σ α β) : ℝ) / Real.sqrt (n : ℝ)
            ∂(@unitSquareSamplePerm n (lucePermutonMeasure f) ⊤)) ≤
          (η + δ) + Real.sqrt (n : ℝ) * g_tail n := by
      filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
      let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
      have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)
      have _ : IsProbabilityMeasure (@unitSquareSamplePerm n (lucePermutonMeasure f) ⊤) := by
        rw [← hperm_eq]; infer_instance
      have hbd_σ : ∀ σ : Equiv.Perm (Fin n),
          (restrictedLIS σ (nwBandSet σ α β) : ℝ) / Real.sqrt (n : ℝ) ≤ Real.sqrt (n : ℝ) := by
        intro σ; rw [div_le_iff₀ hsqrt_pos, Real.mul_self_sqrt (Nat.cast_nonneg n)]
        rw [restrictedLIS_def]
        exact_mod_cast (Equiv.Perm.lis_le_card _).trans
          (by simpa using Finset.card_le_univ (nwBandSet σ α β))
      have hint : Integrable (fun σ : Equiv.Perm (Fin n) ↦
          (restrictedLIS σ (nwBandSet σ α β) : ℝ) / Real.sqrt (n : ℝ))
          (@unitSquareSamplePerm n (lucePermutonMeasure f) ⊤) :=
        (integrable_const (Real.sqrt (n : ℝ))).mono' Measurable.of_discrete.aestronglyMeasurable
          (ae_of_all _ fun σ ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hsqrt_pos.le)]
            exact hbd_σ σ)
      let G : Set (Equiv.Perm (Fin n)) :=
        {σ | (restrictedLIS σ (nwBandSet σ α β) : ℝ) / Real.sqrt (n : ℝ) < η + δ}
      have hstep := split_good_integral_leNW (G := G) (by trivial) hint (B := η + δ)
        (M := Real.sqrt (n : ℝ)) (by positivity) (fun σ hσ ↦ le_of_lt hσ) hbd_σ
      have hGc : Gᶜ =
          {σ | η + δ ≤ (restrictedLIS σ (nwBandSet σ α β) : ℝ) / Real.sqrt (n : ℝ)} := by
        ext σ; simp [G]
      rw [hGc] at hstep
      exact hstep.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hn hsqrt_pos.le))
    exact (Filter.limsup_le_limsup hev_int hcob hv_tend.isBoundedUnder_le).trans_eq
      hv_tend.limsup_eq

/-- **Corollary 3.10 (`cor: bound on LIS north-west band`)**:
for a positive continuous function $f : [0, 1) \to (0, \infty)$ and $\sigma_n \sim
\mathrm{Sample}_n(\mu_f)$, there exists a family of finite nonnegative constants
$(\eta_{\alpha,\beta})_{0 < \alpha, \beta < 1}$ with $\lim_{\beta \to 1^-} \eta_{\alpha,\beta}
= 0$ for every $\alpha \in (0, 1)$, such that for all $\alpha, \beta \in (0, 1)$,
$\limsup_{n \to \infty} n^{-1/2} \mathrm{LIS}(\{\sigma_n(i) : i \le \alpha n,\
\sigma_n(i) \ge \beta n\}) \le \eta_{\alpha,\beta}$ both in probability and in expectation. -/
theorem bound_on_lis_northwest_band {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ico (0 : ℝ) 1))
    (hf_pos : ∀ t ∈ Ico (0 : ℝ) 1, 0 < f t) :
    ∃ η : ℝ → ℝ → ℝ,
      (∀ α ∈ Ioo (0 : ℝ) 1, ∀ β ∈ Ioo (0 : ℝ) 1, 0 ≤ η α β) ∧
      (∀ α ∈ Ioo (0 : ℝ) 1, Tendsto (fun β ↦ η α β) (𝓝[<] 1) (𝓝 0)) ∧
      ∀ α ∈ Ioo (0 : ℝ) 1, ∀ β ∈ Ioo (0 : ℝ) 1,
        (@LimsupInProbLe (fun n ↦ Equiv.Perm (Fin n)) (fun _ ↦ ⊤)
          (fun n ↦ @unitSquareSamplePerm n (lucePermutonMeasure f) ⊤)
          (fun n σ ↦ (restrictedLIS σ (nwBandSet σ α β) : ℝ) / Real.sqrt (n : ℝ)) (η α β)) ∧
        Filter.limsup (fun n : ℕ ↦
          (let _ : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
            ∫ σ, (restrictedLIS σ (nwBandSet σ α β) : ℝ) / Real.sqrt (n : ℝ)
              ∂(@unitSquareSamplePerm n (lucePermutonMeasure f) ⊤))) atTop ≤ η α β := by
  let aFn : ℝ → ℝ := fun α ↦ sInf (f '' Icc (0 : ℝ) ((α + 1) / 2))
  let bFn : ℝ → ℝ := fun α ↦ sSup (f '' Icc (0 : ℝ) ((α + 1) / 2)) + 1
  let η : ℝ → ℝ → ℝ := fun α β ↦ 2 * Real.exp 1 * Real.sqrt ((bFn α / aFn α) * (1 - β ^ 2))
  refine ⟨η, fun _ _ _ _ ↦ by positivity, fun α _ ↦ ?_, fun α hα β hβ ↦ ?_⟩
  · have hcont : Continuous fun β : ℝ ↦
        2 * Real.exp 1 * Real.sqrt ((bFn α / aFn α) * (1 - β ^ 2)) := by fun_prop
    simpa [η] using (hcont.continuousAt.tendsto (x := (1 : ℝ))).mono_left nhdsWithin_le_nhds
  · let K : Set ℝ := Icc (0 : ℝ) ((α + 1) / 2)
    have hK_sub : K ⊆ Ico (0 : ℝ) 1 := fun t ht ↦ ⟨ht.1, by linarith [ht.2, hα.2]⟩
    have hK_ne : K.Nonempty := ⟨0, le_rfl, by linarith [hα.1]⟩
    have hcomp_im : IsCompact (f '' K) := isCompact_Icc.image_of_continuousOn (hf_cont.mono hK_sub)
    obtain ⟨_, ⟨x₀, hx₀K, rfl⟩, hmin_eq⟩ := hcomp_im.exists_isMinOn (hK_ne.image f) continuousOn_id
    have ha_eq : aFn α = f x₀ := IsLeast.csInf_eq ⟨⟨x₀, hx₀K, rfl⟩, fun y hy ↦ hmin_eq hy⟩
    have ha_le_sup : aFn α ≤ sSup (f '' K) :=
      (csInf_le hcomp_im.bddBelow ⟨x₀, hx₀K, rfl⟩).trans
        (le_csSup hcomp_im.bddAbove ⟨x₀, hx₀K, rfl⟩)
    exact nwBand_fixed_alpha_beta hf_cont hf_pos hα hβ (ha_eq ▸ hf_pos x₀ (hK_sub hx₀K))
      (by dsimp only [bFn]; linarith) fun t ht ↦ by
        rw [extIcoNW_of_mem (hK_sub ht)]
        exact ⟨csInf_le hcomp_im.bddBelow ⟨t, ht, rfl⟩,
          (le_csSup hcomp_im.bddAbove ⟨t, ht, rfl⟩).trans (by dsimp only [bFn]; linarith)⟩

end Papers.arxiv_2610_30382
