module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. S. Behmanush, M. Küçükaslan, "A
   generalization of the Lebesgue density theorem via modulus density", arXiv:2604.13626v1,
   https://arxiv.org/abs/2604.13626. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_13626.DensityOperators
import Mathlib.Analysis.Real.Cardinality

/-!
# The Modulus Density Topology $\tau_\gamma$

This module formalizes Section 2 (Theorems 7–15, Definitions 5–6, Proposition 5, Example 2,
Corollary 2, the disproof of Theorem 16, and Corollary 3) of H. S. Behmanush and M. Küçükaslan,
*A generalization of the Lebesgue density theorem via modulus density* (`arXiv:2604.13626v1`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2604_13626.IsModulusDensityOpen`, `Papers.arxiv_2604_13626.ModulusDensitySpace`,
  `Papers.arxiv_2604_13626.instTopologicalSpaceModulusDensitySpace`: $\gamma$-density-open sets
  and the modulus density topology $\tau_\gamma$ on `ℝ` (Theorem 7).
* `Papers.arxiv_2604_13626.isModulusDensityOpen_iff_of_asymp_equiv`,
  `Papers.arxiv_2604_13626.instTopologicalSpaceModulusDensitySpace_eq_of_asymp_equiv`:
  invariance of $\tau_\gamma$ under asymptotic equivalence of moduli (Theorem 8).
* `Papers.arxiv_2604_13626.IsModulusDensityNhds`,
  `Papers.arxiv_2604_13626.isModulusDensityOpen_iff_forall_nhds`: $\tau_\gamma$-neighborhoods
  (Definition 5 and Proposition 5).
* `Papers.arxiv_2604_13626.isModulusDensityOpen_imp_isDensityOpen`,
  `Papers.arxiv_2604_13626.isModulusDensityOpen_iff_isDensityOpen_of_conditionA`,
  `Papers.arxiv_2604_13626.homeomorphDensitySpaceOfConditionA`: $\tau_\gamma \subseteq \tau_d$
  and coincidence $\tau_\gamma = \tau_d$ under Condition (A) (Theorems 9–10).
* `Papers.arxiv_2604_13626.dyadicDensityOpenExample`,
  `Papers.arxiv_2604_13626.not_isModulusDensityOpen_logModulus_dyadicDensityOpenExample`,
  `Papers.arxiv_2604_13626.IsPsiDensityOpen`,
  `Papers.arxiv_2604_13626.isPsiDensityOpen_imp_isModulusDensityOpen`: separation from $\tau_d$
  and comparison $\tau_\psi \subseteq \tau_\gamma$ (Example 2 and Theorem 11).
* `Papers.arxiv_2604_13626.isClosed_modulusDensitySpace_of_countable`,
  `Papers.arxiv_2604_13626.not_separableSpace_modulusDensitySpace`,
  `Papers.arxiv_2604_13626.isCompact_modulusDensitySpace_iff_finite`: countable closed sets,
  non-separability, and compactness iff finiteness (Theorem 12).
* `Papers.arxiv_2604_13626.accPt_modulusDensitySpace_of_limsup_sdiff_pos`,
  `Papers.arxiv_2604_13626.accPt_modulusDensitySpace_iff_limsup_sdiff_pos_of_conditionA`,
  `Papers.arxiv_2604_13626.accPt_modulusDensitySpace_iff_limsup_sdiff_pos_of_isClosed`:
  characterization of $\tau_\gamma$-limit points via outer-measure $\limsup$ (Theorem 13).
* `Papers.arxiv_2604_13626.IsMeasurableKernel`,
  `Papers.arxiv_2604_13626.interior_modulusDensitySpace_eq_inter_of_isMeasurableKernel`,
  `Papers.arxiv_2604_13626.IsModulusDensityDiscrete`,
  `Papers.arxiv_2604_13626.isRegularOpen_modulusDensitySpace_iff_of_conditionA`,
  `Papers.arxiv_2604_13626.modulusDensityIdeals_eq_of_conditionA`,
  `Papers.arxiv_2604_13626.closure_modulusDensitySpace_ae_eq_of_conditionA`: interior formula,
  regular open sets, four-ideal coincidence, and closure equivalence (Theorem 14, Definition 6,
  Theorem 15, Corollary 2).
* `Papers.arxiv_2604_13626.regularSpace_modulusDensitySpace_idModulus`,
  `Papers.arxiv_2604_13626.exists_separation_ratDiffZero_zero_idModulus`,
  `Papers.arxiv_2604_13626.not_forall_not_regularSpace_modulusDensitySpace`,
  `Papers.arxiv_2604_13626.not_metrizableSpace_modulusDensitySpace`: Lusin–Menchoff regularity
  refuting Theorem 16, and unconditional non-metrizability (Corollary 3).

## Source correspondence

* `main.tex` (`arXiv:2604.13626v1`, Section 2):
  * Lines 684–693 (Theorem 7): `IsModulusDensityOpen`, `isModulusDensityOpen_empty`,
    `isModulusDensityOpen_univ`, `IsModulusDensityOpen.inter`, `isModulusDensityOpen_sUnion`,
    `ModulusDensitySpace`, `instTopologicalSpaceModulusDensitySpace`.
  * Lines 694–710 (Theorem 8): `isModulusDensityOpen_iff_of_asymp_equiv`,
    `instTopologicalSpaceModulusDensitySpace_eq_of_asymp_equiv`.
  * Lines 713–721 (Definition 5 & Proposition 5): `IsModulusDensityNhds`,
    `isModulusDensityOpen_iff_forall_nhds`.
  * Lines 722–735 (Theorems 9–10):
    `isModulusDensityOpen_imp_isDensityOpen`, `continuous_toModulusDensitySpace_ofDensitySpace`,
    `isModulusDensityOpen_iff_isDensityOpen_of_conditionA`, `homeomorphDensitySpaceOfConditionA`.
  * Lines 743–769 (Example 2 & Theorem 11): `dyadicDensityOpenExample`,
    `isDensityOpen_dyadicDensityOpenExample`,
    `not_isModulusDensityOpen_logModulus_dyadicDensityOpenExample`, `IsPsiDensityOpen`,
    `isPsiDensityOpen_imp_isModulusDensityOpen`.
  * Lines 770–804 (Theorem 12): `isClosed_modulusDensitySpace_of_countable`,
    `not_separableSpace_modulusDensitySpace`, `isCompact_modulusDensitySpace_iff_finite`.
  * Lines 806–937 (Theorem 13): `accPt_modulusDensitySpace_of_limsup_sdiff_pos`,
    `accPt_modulusDensitySpace_iff_limsup_sdiff_pos_of_conditionA`,
    `accPt_modulusDensitySpace_iff_limsup_pos_of_conditionA`,
    `accPt_modulusDensitySpace_iff_limsup_sdiff_pos_of_isClosed`.
  * Lines 939–1114 (Theorem 14, Definition 6, Theorem 15, Corollary 2): `IsMeasurableKernel`,
    `interior_modulusDensitySpace_eq_inter_of_isMeasurableKernel`, `IsModulusDensityDiscrete`,
    `interior_modulusDensitySpace_ae_eq_of_conditionA`,
    `isRegularOpen_modulusDensitySpace_iff_of_conditionA`, `modulusDensityIdeals_eq_of_conditionA`,
    `closure_modulusDensitySpace_ae_eq_of_conditionA`.
  * Lines 1119–1132 (Theorem 16 refutation & Corollary 3):
    `regularSpace_modulusDensitySpace_idModulus`, `exists_separation_ratDiffZero_zero_idModulus`,
    `not_forall_not_regularSpace_modulusDensitySpace`, `not_metrizableSpace_modulusDensitySpace`.
-/

public section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2604_13626

/-! ### Theorem 7: $\gamma$-density-open sets and the modulus density topology $\tau_\gamma$ -/

section ModulusDensityTopology

/-- A subset `U ⊆ ℝ` is **`γ`-density-open** (`U ∈ τ_γ`) if `U` is Lebesgue measurable
(`NullMeasurableSet U volume`) and every point of `U` is a `γ`-density point of `U`. -/
@[expose] def IsModulusDensityOpen (γ : ModulusFunction) (U : Set ℝ) : Prop :=
  NullMeasurableSet U volume ∧ U ⊆ modulusDensityPoints γ U

theorem isModulusDensityOpen_def (γ : ModulusFunction) (U : Set ℝ) :
    IsModulusDensityOpen γ U = (NullMeasurableSet U volume ∧ U ⊆ modulusDensityPoints γ U) := rfl

@[simp, grind =] theorem isModulusDensityOpen_iff {γ : ModulusFunction} {U : Set ℝ} :
    IsModulusDensityOpen γ U ↔ NullMeasurableSet U volume ∧ U ⊆ modulusDensityPoints γ U := Iff.rfl

theorem IsModulusDensityOpen.nullMeasurableSet {γ : ModulusFunction} {U : Set ℝ}
    (hU : IsModulusDensityOpen γ U) : NullMeasurableSet U volume := hU.1

theorem IsModulusDensityOpen.subset_modulusDensityPoints {γ : ModulusFunction} {U : Set ℝ}
    (hU : IsModulusDensityOpen γ U) : U ⊆ modulusDensityPoints γ U := hU.2

theorem isModulusDensityOpen_empty (γ : ModulusFunction) : IsModulusDensityOpen γ ∅ :=
  ⟨MeasurableSet.empty.nullMeasurableSet, empty_subset _⟩

theorem isModulusDensityOpen_univ (γ : ModulusFunction) : IsModulusDensityOpen γ univ :=
  ⟨MeasurableSet.univ.nullMeasurableSet, by simp⟩

theorem IsModulusDensityOpen.inter {γ : ModulusFunction} {U V : Set ℝ}
    (hU : IsModulusDensityOpen γ U) (hV : IsModulusDensityOpen γ V) :
    IsModulusDensityOpen γ (U ∩ V) :=
  ⟨hU.1.inter hV.1, by rw [modulusDensityPoints_inter]; exact inter_subset_inter hU.2 hV.2⟩

/-- Every Euclidean-open subset of `ℝ` is `γ`-density-open for every modulus function `γ`. -/
theorem isModulusDensityOpen_of_isOpen (γ : ModulusFunction) {U : Set ℝ} (hU : IsOpen U) :
    IsModulusDensityOpen γ U := by
  refine ⟨hU.measurableSet.nullMeasurableSet, fun x hxU ↦ ?_⟩
  rw [mem_modulusDensityPoints]
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU x hxU
  have hev : ∀ᶠ α in 𝓝[>] (0 : ℝ),
      γ (volume.real (Ioo (x - α) (x + α) ∩ Uᶜ)) / γ (2 * α) = 0 := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with α ⟨_, hαδ⟩
    have hemp : Ioo (x - α) (x + α) ∩ Uᶜ = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro y ⟨hyI, hyU⟩
      apply hyU (hball ?_)
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith [hyI.2], by linarith [hyI.1]⟩
    simp [hemp]
  exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

/-- **Theorem 7 (Arbitrary union)**: Arbitrary unions of `γ`-density-open sets are
`γ`-density-open. -/
theorem isModulusDensityOpen_sUnion (γ : ModulusFunction) {𝒞 : Set (Set ℝ)}
    (h𝒞 : ∀ U ∈ 𝒞, IsModulusDensityOpen γ U) : IsModulusDensityOpen γ (⋃₀ 𝒞) := by
  refine ⟨?_, fun x hx ↦ ?_⟩
  · classical
    let 𝒟 : Set (Set ℝ) := {W | ∃ c : Set (Set ℝ), c.Countable ∧ c ⊆ 𝒞 ∧ W = ⋃₀ c}
    have h𝒟_empty : ∅ ∈ 𝒟 := ⟨∅, countable_empty, empty_subset _, sUnion_empty.symm⟩
    have h𝒟_meas : ∀ {W}, W ∈ 𝒟 → NullMeasurableSet W volume := by
      rintro W ⟨c, hc_cnt, hc_sub, rfl⟩
      exact NullMeasurableSet.sUnion hc_cnt fun U hU ↦ (h𝒞 U (hc_sub hU)).1
    have h𝒟_sub : ∀ {W}, W ∈ 𝒟 → W ⊆ ⋃₀ 𝒞 := by
      rintro W ⟨c, _, hc_sub, rfl⟩; exact sUnion_mono hc_sub
    have h𝒟_insert : ∀ {W V}, W ∈ 𝒟 → V ∈ 𝒞 → W ∪ V ∈ 𝒟 := by
      rintro W V ⟨c, hc_cnt, hc_sub, rfl⟩ hV
      exact ⟨insert V c, hc_cnt.insert V, insert_subset hV hc_sub,
        by rw [sUnion_insert, union_comm]⟩
    let B : ℕ → Set ℝ := spanningSets volume
    let M : ℕ → ℝ≥0∞ := fun k ↦ ⨆ W ∈ 𝒟, volume (W ∩ B k)
    have hM_lt : ∀ k, M k < ∞ := fun k ↦
      (iSup₂_le fun _ _ ↦ measure_mono inter_subset_right).trans_lt
        (measure_spanningSets_lt_top volume k)
    have hex : ∀ p : ℕ × ℕ, ∃ W ∈ 𝒟, M p.1 ≤ volume (W ∩ B p.1) + ((p.2 + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
      rintro ⟨k, n⟩
      rcases eq_or_ne (M k) 0 with h0 | h0
      · exact ⟨∅, h𝒟_empty, by simp [h0]⟩
      · have hlt := ENNReal.sub_lt_self (hM_lt k).ne h0
          (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top (n + 1)))
        simp only [M, lt_iSup_iff] at hlt
        obtain ⟨W, hW𝒟, hW⟩ := hlt
        exact ⟨W, hW𝒟, tsub_le_iff_right.1 hW.le⟩
    choose Wf hWf_mem hWf_le using hex
    let Wstar : Set ℝ := ⋃ p : ℕ × ℕ, Wf p
    have hWstar_mem : Wstar ∈ 𝒟 := by
      choose cf hcf_cnt hcf_sub hcf_eq using hWf_mem
      exact ⟨⋃ p, cf p, countable_iUnion hcf_cnt, iUnion_subset hcf_sub,
        by rw [sUnion_iUnion]; exact iUnion_congr hcf_eq⟩
    have hWstar_eq : ∀ k, volume (Wstar ∩ B k) = M k := by
      intro k
      refine le_antisymm (le_iSup₂ (f := fun W _ ↦ volume (W ∩ B k)) Wstar hWstar_mem) ?_
      have htend : Tendsto (fun n : ℕ ↦ volume (Wstar ∩ B k) + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹)
          atTop (𝓝 (volume (Wstar ∩ B k))) := by
        simpa using tendsto_const_nhds.add
          (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1))
      exact ge_of_tendsto' htend fun n ↦ (hWf_le (k, n)).trans
        (add_le_add_left (measure_mono (inter_subset_inter_left (B k) (subset_iUnion Wf (k, n)))) _)
    have hV_le_ae : ∀ V ∈ 𝒞, V ≤ᵐ[volume] Wstar := by
      intro V hV; change ∀ᵐ x ∂volume, x ∈ V → x ∈ Wstar
      rw [ae_iff, show {x | ¬(x ∈ V → x ∈ Wstar)} = V \ Wstar by ext; simp [not_imp],
        show V \ Wstar = ⋃ k : ℕ, (V \ Wstar) ∩ B k by
          rw [← inter_iUnion, iUnion_spanningSets, inter_univ]]
      refine measure_iUnion_null fun k ↦ ?_
      have hle_M : volume ((Wstar ∪ V) ∩ B k) ≤ volume (Wstar ∩ B k) := by
        rw [hWstar_eq k]
        exact le_iSup₂ (f := fun W _ ↦ volume (W ∩ B k)) (Wstar ∪ V) (h𝒟_insert hWstar_mem hV)
      have hsplit : (Wstar ∪ V) ∩ B k = ((V \ Wstar) ∩ B k) ∪ (Wstar ∩ B k) := by
        ext y; simp only [mem_inter_iff, mem_union, Set.mem_sdiff]; tauto
      have hdisj : Disjoint ((V \ Wstar) ∩ B k) (Wstar ∩ B k) :=
        disjoint_left.2 fun _ hy₁ hy₂ ↦ hy₁.1.2 hy₂.1
      have hmeas_WB : NullMeasurableSet (Wstar ∩ B k) volume :=
        (h𝒟_meas hWstar_mem).inter (measurableSet_spanningSets volume k).nullMeasurableSet
      rw [hsplit, measure_union₀ hmeas_WB hdisj.aedisjoint, add_comm] at hle_M
      have hfin : volume (Wstar ∩ B k) ≠ ∞ :=
        ((measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top volume k)).ne
      have hzero_le : volume (Wstar ∩ B k) + volume ((V \ Wstar) ∩ B k) ≤
          volume (Wstar ∩ B k) + 0 := by simpa only [add_zero] using hle_M
      exact nonpos_iff_eq_zero.1 ((ENNReal.add_le_add_iff_left hfin).1 hzero_le)
    have hsUnion_sub : ⋃₀ 𝒞 ⊆ TauCeti.essentialInterior volume Wstar := by
      refine sUnion_subset fun V hV ↦ ?_
      have hae_inter : V ∩ Wstar =ᵐ[volume] V := by
        rw [ae_eq_set]
        refine ⟨by rw [sdiff_eq_empty.2 inter_subset_left]; exact measure_empty, ?_⟩
        rw [show V \ (V ∩ Wstar) = {x | ¬(x ∈ V → x ∈ Wstar)} by ext; simp, ← ae_iff]
        exact hV_le_ae V hV
      have hsub1 : V ⊆ modulusDensityPoints γ (V ∩ Wstar) := by
        rw [modulusDensityPoints_congr_ae γ hae_inter]; exact (h𝒞 V hV).2
      exact hsub1.trans ((modulusDensityPoints_mono γ inter_subset_right).trans
        (modulusDensityPoints_subset_lebesgueDensityPoints γ (h𝒟_meas hWstar_mem)))
    have hsdiff_null : volume (⋃₀ 𝒞 \ Wstar) = 0 :=
      measure_mono_null (sdiff_subset_sdiff hsUnion_sub Subset.rfl)
        (ae_eq_set.1 (HasClosedBallLebesgueDensity.essentialInterior_ae_eq (h𝒟_meas hWstar_mem))).1
    exact (h𝒟_meas hWstar_mem).congr
      (ae_eq_set.2 ⟨by rw [sdiff_eq_empty.2 (h𝒟_sub hWstar_mem)]; exact measure_empty, hsdiff_null⟩)
  · obtain ⟨U, hU𝒞, hxU⟩ := mem_sUnion.1 hx
    exact modulusDensityPoints_mono γ (subset_sUnion_of_mem hU𝒞) ((h𝒞 U hU𝒞).2 hxU)

theorem isModulusDensityOpen_iUnion (γ : ModulusFunction) {ι : Sort*} {f : ι → Set ℝ}
    (hf : ∀ i, IsModulusDensityOpen γ (f i)) : IsModulusDensityOpen γ (⋃ i, f i) := by
  rw [← sUnion_range]; exact isModulusDensityOpen_sUnion γ (forall_mem_range.2 hf)

theorem IsModulusDensityOpen.union {γ : ModulusFunction} {U V : Set ℝ}
    (hU : IsModulusDensityOpen γ U) (hV : IsModulusDensityOpen γ V) :
    IsModulusDensityOpen γ (U ∪ V) := by
  rw [union_eq_iUnion]; exact isModulusDensityOpen_iUnion γ (Bool.forall_bool.2 ⟨hV, hU⟩)

/-! ### The `ModulusDensitySpace γ` carrier and its `TopologicalSpace` instance -/

/-- Type synonym for `ℝ` equipped with the **`γ`-modulus density topology** $\tau_\gamma$,
whose open sets are the `γ`-density-open subsets of `ℝ`. -/
@[expose, nolint unusedArguments]
def ModulusDensitySpace (_γ : ModulusFunction) : Type := ℝ

instance instNonemptyModulusDensitySpace (γ : ModulusFunction) : Nonempty (ModulusDensitySpace γ) :=
  inferInstanceAs (Nonempty ℝ)
instance instInhabitedModulusDensitySpace (γ : ModulusFunction) :
    Inhabited (ModulusDensitySpace γ) := inferInstanceAs (Inhabited ℝ)
instance instNontrivialModulusDensitySpace (γ : ModulusFunction) :
    Nontrivial (ModulusDensitySpace γ) := inferInstanceAs (Nontrivial ℝ)
instance instInfiniteModulusDensitySpace (γ : ModulusFunction) : Infinite (ModulusDensitySpace γ) :=
  inferInstanceAs (Infinite ℝ)

/-- Canonical equivalence from `ℝ` into `ModulusDensitySpace γ`. -/
@[expose] def toModulusDensitySpace {γ : ModulusFunction} : ℝ ≃ ModulusDensitySpace γ :=
  Equiv.refl ℝ

/-- Canonical equivalence from `ModulusDensitySpace γ` back to `ℝ`. -/
@[expose] def ofModulusDensitySpace {γ : ModulusFunction} : ModulusDensitySpace γ ≃ ℝ :=
  Equiv.refl ℝ

@[simp] theorem toModulusDensitySpace_symm_eq {γ : ModulusFunction} :
    (toModulusDensitySpace (γ := γ)).symm = ofModulusDensitySpace := rfl

@[simp] theorem ofModulusDensitySpace_symm_eq {γ : ModulusFunction} :
    (ofModulusDensitySpace (γ := γ)).symm = toModulusDensitySpace := rfl

@[simp, grind =] theorem ofModulusDensitySpace_toModulusDensitySpace {γ : ModulusFunction} (x : ℝ) :
    ofModulusDensitySpace (toModulusDensitySpace (γ := γ) x) = x := rfl

@[simp, grind =] theorem toModulusDensitySpace_ofModulusDensitySpace {γ : ModulusFunction}
    (x : ModulusDensitySpace γ) : toModulusDensitySpace (ofModulusDensitySpace x) = x := rfl

theorem toModulusDensitySpace_inj {γ : ModulusFunction} {x y : ℝ} :
    toModulusDensitySpace (γ := γ) x = toModulusDensitySpace y ↔ x = y := Iff.rfl

theorem ofModulusDensitySpace_inj {γ : ModulusFunction} {x y : ModulusDensitySpace γ} :
    ofModulusDensitySpace x = ofModulusDensitySpace y ↔ x = y := Iff.rfl

@[simp] theorem image_toModulusDensitySpace {γ : ModulusFunction} (s : Set ℝ) :
    toModulusDensitySpace (γ := γ) '' s = ofModulusDensitySpace ⁻¹' s :=
  (toModulusDensitySpace (γ := γ)).image_eq_preimage_symm s

@[simp] theorem preimage_toModulusDensitySpace {γ : ModulusFunction}
    (U : Set (ModulusDensitySpace γ)) :
    toModulusDensitySpace (γ := γ) ⁻¹' U = ofModulusDensitySpace '' U :=
  ((ofModulusDensitySpace (γ := γ)).image_eq_preimage_symm U).symm

theorem image_ofModulusDensitySpace_preimage {γ : ModulusFunction} (s : Set ℝ) :
    ofModulusDensitySpace (γ := γ) '' (ofModulusDensitySpace ⁻¹' s) = s :=
  (ofModulusDensitySpace (γ := γ)).image_preimage s

theorem preimage_ofModulusDensitySpace_image {γ : ModulusFunction}
    (U : Set (ModulusDensitySpace γ)) :
    ofModulusDensitySpace ⁻¹' (ofModulusDensitySpace (γ := γ) '' U) = U :=
  (ofModulusDensitySpace (γ := γ)).preimage_image U

/-- **Theorem 7 (Topology)**: The `γ`-modulus density topology $\tau_\gamma$ on
`ModulusDensitySpace γ`. -/
instance instTopologicalSpaceModulusDensitySpace (γ : ModulusFunction) :
    TopologicalSpace (ModulusDensitySpace γ) where
  IsOpen U := IsModulusDensityOpen γ (ofModulusDensitySpace '' U)
  isOpen_univ := by
    rw [(ofModulusDensitySpace (γ := γ)).image_eq_preimage_symm, preimage_univ]
    exact isModulusDensityOpen_univ γ
  isOpen_inter U V hU hV := by
    rw [image_inter (ofModulusDensitySpace (γ := γ)).injective]; exact hU.inter hV
  isOpen_sUnion 𝒞 h𝒞 := by
    rw [image_sUnion]
    exact isModulusDensityOpen_sUnion γ (by rintro _ ⟨U, hU𝒞, rfl⟩; exact h𝒞 U hU𝒞)

@[simp, grind =] theorem isOpen_modulusDensitySpace_iff {γ : ModulusFunction}
    {U : Set (ModulusDensitySpace γ)} :
    IsOpen U ↔ IsModulusDensityOpen γ (ofModulusDensitySpace '' U) := Iff.rfl

theorem isOpen_ofModulusDensitySpace_preimage_iff {γ : ModulusFunction} {U : Set ℝ} :
    IsOpen (ofModulusDensitySpace (γ := γ) ⁻¹' U) ↔ IsModulusDensityOpen γ U := by
  rw [isOpen_modulusDensitySpace_iff, image_ofModulusDensitySpace_preimage]

theorem isClosed_modulusDensitySpace_iff {γ : ModulusFunction} {F : Set (ModulusDensitySpace γ)} :
    IsClosed F ↔ IsModulusDensityOpen γ (ofModulusDensitySpace '' F)ᶜ := by
  rw [← isOpen_compl_iff, isOpen_modulusDensitySpace_iff,
    (ofModulusDensitySpace (γ := γ)).image_compl]

theorem continuous_ofModulusDensitySpace (γ : ModulusFunction) :
    Continuous (ofModulusDensitySpace (γ := γ)) :=
  continuous_def.2 fun _ hU ↦
    isOpen_ofModulusDensitySpace_preimage_iff.2 (isModulusDensityOpen_of_isOpen γ hU)

instance instT2SpaceModulusDensitySpace (γ : ModulusFunction) : T2Space (ModulusDensitySpace γ) :=
  T2Space.of_injective_continuous (ofModulusDensitySpace (γ := γ)).injective
    (continuous_ofModulusDensitySpace γ)

end ModulusDensityTopology

/-! ### Theorem 8, Definition 5, Proposition 5, Theorems 9–10, Example 2, Theorem 11 -/

section ComparisonAndExamples

/-- **Theorem 8**: Asymptotically equivalent modulus functions define the same
`γ`-density-open sets and the same topology on `ℝ`. -/
theorem isModulusDensityOpen_iff_of_asymp_equiv {γ₁ γ₂ : ModulusFunction}
    (h : ∃ a b δ : ℝ, 0 < a ∧ 0 < b ∧ 0 < δ ∧
      ∀ t : ℝ, 0 < t → t < δ → a ≤ γ₁ t / γ₂ t ∧ γ₁ t / γ₂ t ≤ b) (U : Set ℝ) :
    IsModulusDensityOpen γ₁ U ↔ IsModulusDensityOpen γ₂ U := by
  simp only [isModulusDensityOpen_iff, modulusDensityPoints_eq_of_asymp_equiv h U]

theorem instTopologicalSpaceModulusDensitySpace_eq_of_asymp_equiv {γ₁ γ₂ : ModulusFunction}
    (h : ∃ a b δ : ℝ, 0 < a ∧ 0 < b ∧ 0 < δ ∧
      ∀ t : ℝ, 0 < t → t < δ → a ≤ γ₁ t / γ₂ t ∧ γ₁ t / γ₂ t ≤ b) :
    instTopologicalSpaceModulusDensitySpace γ₁ = instTopologicalSpaceModulusDensitySpace γ₂ := by
  ext U; exact isModulusDensityOpen_iff_of_asymp_equiv h (ofModulusDensitySpace '' U)

/-- **Definition 5**: `V ⊆ ℝ` is a **`τ_γ`-neighborhood** of `x` if there exists a
`γ`-density-open set `U` with `x ∈ U ⊆ V`. -/
@[expose] def IsModulusDensityNhds (γ : ModulusFunction) (V : Set ℝ) (x : ℝ) : Prop :=
  ∃ U : Set ℝ, IsModulusDensityOpen γ U ∧ x ∈ U ∧ U ⊆ V

theorem isModulusDensityNhds_def (γ : ModulusFunction) (V : Set ℝ) (x : ℝ) :
    IsModulusDensityNhds γ V x = ∃ U : Set ℝ, IsModulusDensityOpen γ U ∧ x ∈ U ∧ U ⊆ V := rfl

@[simp, grind =] theorem isModulusDensityNhds_iff {γ : ModulusFunction} {V : Set ℝ} {x : ℝ} :
    IsModulusDensityNhds γ V x ↔ ∃ U : Set ℝ, IsModulusDensityOpen γ U ∧ x ∈ U ∧ U ⊆ V :=
  Iff.rfl

theorem isModulusDensityNhds_iff_mem_nhds {γ : ModulusFunction} {V : Set ℝ} {x : ℝ} :
    IsModulusDensityNhds γ V x ↔
      ofModulusDensitySpace (γ := γ) ⁻¹' V ∈ 𝓝 (toModulusDensitySpace (γ := γ) x) := by
  rw [_root_.mem_nhds_iff]
  constructor
  · rintro ⟨U, hU, hxU, hUV⟩
    exact ⟨ofModulusDensitySpace (γ := γ) ⁻¹' U, preimage_mono hUV,
      isOpen_ofModulusDensitySpace_preimage_iff.2 hU, hxU⟩
  · rintro ⟨W, hWV, hWopen, hxW⟩
    refine ⟨ofModulusDensitySpace '' W, isOpen_modulusDensitySpace_iff.1 hWopen,
      mem_image_of_mem _ hxW, ?_⟩
    rintro _ ⟨y, hyW, rfl⟩; exact hWV hyW

/-- **Proposition 5**: `V` is `γ`-density-open iff `V` is a `τ_γ`-neighborhood of each of its
points. -/
theorem isModulusDensityOpen_iff_forall_nhds (γ : ModulusFunction) (V : Set ℝ) :
    IsModulusDensityOpen γ V ↔ ∀ x ∈ V, IsModulusDensityNhds γ V x := by
  refine ⟨fun hV x hxV ↦ ⟨V, hV, hxV, Subset.rfl⟩, fun hnhds ↦ ?_⟩
  choose U hU_open hxU hUV using fun x (hx : x ∈ V) ↦ hnhds x hx
  have heq : V = ⋃ x : V, U x.1 x.2 := by
    ext y; simp only [mem_iUnion, Subtype.exists]
    exact ⟨fun hy ↦ ⟨y, hy, hxU y hy⟩, fun ⟨x, hx, hyU⟩ ↦ hUV x hx hyU⟩
  rw [heq]; exact isModulusDensityOpen_iUnion γ fun x ↦ hU_open x.1 x.2

/-- **Theorem 9**: Every `γ`-density-open set is Lebesgue-density-open
($\tau_\gamma \subseteq \tau_d$). -/
theorem isModulusDensityOpen_imp_isDensityOpen {γ : ModulusFunction} {U : Set ℝ}
    (hU : IsModulusDensityOpen γ U) : IsDensityOpen volume U :=
  ⟨hU.1, hU.2.trans (modulusDensityPoints_subset_lebesgueDensityPoints γ hU.1)⟩

theorem continuous_toModulusDensitySpace_ofDensitySpace (γ : ModulusFunction) :
    Continuous (fun x : DensitySpace (volume : Measure ℝ) ↦
      toModulusDensitySpace (γ := γ) (ofDensitySpace (μ := (volume : Measure ℝ)) x)) := by
  rw [continuous_def]; intro W hW
  rw [isOpen_modulusDensitySpace_iff] at hW; rw [isOpen_densitySpace_iff]
  have heq : ofDensitySpace (μ := (volume : Measure ℝ)) ''
      ((fun x : DensitySpace (volume : Measure ℝ) ↦
        toModulusDensitySpace (γ := γ) (ofDensitySpace (μ := (volume : Measure ℝ)) x)) ⁻¹' W) =
      ofModulusDensitySpace (γ := γ) '' W := by
    ext y; simp only [mem_image, mem_preimage]
    exact ⟨fun ⟨z, hzW, hzy⟩ ↦
        ⟨toModulusDensitySpace (ofDensitySpace (μ := (volume : Measure ℝ)) z), hzW, hzy⟩,
      fun ⟨x, hxW, hxy⟩ ↦
        ⟨toDensitySpace (μ := (volume : Measure ℝ)) (ofModulusDensitySpace x), hxW, hxy⟩⟩
  rw [heq]; exact isModulusDensityOpen_imp_isDensityOpen hW

/-- **Theorem 10**: When `γ` satisfies Condition (A), $\tau_\gamma = \tau_d$. -/
theorem isModulusDensityOpen_iff_isDensityOpen_of_conditionA {γ : ModulusFunction}
    (hγ : SatisfiesConditionA γ) (U : Set ℝ) :
    IsModulusDensityOpen γ U ↔ IsDensityOpen volume U := by
  refine ⟨isModulusDensityOpen_imp_isDensityOpen, fun hU ↦ ⟨hU.1, ?_⟩⟩
  rw [modulusDensityPoints_eq_lebesgueDensityPoints_of_conditionA hγ hU.1]; exact hU.2

/-- Canonical homeomorphism between `ModulusDensitySpace γ` and `DensitySpace volume` when `γ`
satisfies Condition (A) (Theorem 10). -/
noncomputable def homeomorphDensitySpaceOfConditionA {γ : ModulusFunction}
    (hγ : SatisfiesConditionA γ) :
    ModulusDensitySpace γ ≃ₜ DensitySpace (volume : Measure ℝ) where
  toFun x := toDensitySpace (μ := (volume : Measure ℝ)) (ofModulusDensitySpace x)
  invFun z := toModulusDensitySpace (γ := γ) (ofDensitySpace (μ := (volume : Measure ℝ)) z)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_def.2 fun (W : Set (DensitySpace (volume : Measure ℝ))) hW ↦ by
    rw [isOpen_densitySpace_iff] at hW; rw [isOpen_modulusDensitySpace_iff]
    have heq : ofModulusDensitySpace (γ := γ) ''
        ((fun x : ModulusDensitySpace γ ↦
          toDensitySpace (μ := (volume : Measure ℝ)) (ofModulusDensitySpace x)) ⁻¹' W) =
        ofDensitySpace (μ := (volume : Measure ℝ)) '' W := by
      ext y; simp only [mem_image, mem_preimage]
      exact ⟨fun ⟨x, hxW, hxy⟩ ↦
          ⟨toDensitySpace (μ := (volume : Measure ℝ)) (ofModulusDensitySpace x), hxW, hxy⟩,
        fun ⟨z, hzW, hzy⟩ ↦
          ⟨toModulusDensitySpace (ofDensitySpace (μ := (volume : Measure ℝ)) z), hzW, hzy⟩⟩
    rw [heq]
    exact (isModulusDensityOpen_iff_isDensityOpen_of_conditionA hγ
      (ofDensitySpace (μ := (volume : Measure ℝ)) '' W)).2 hW
  continuous_invFun := continuous_toModulusDensitySpace_ofDensitySpace γ

/-- **Example 2**: The essential interior `U = Φ(B)` of the dyadic gap set `B` from Example 1. -/
@[expose] noncomputable def dyadicDensityOpenExample : Set ℝ :=
  TauCeti.essentialInterior (volume : Measure ℝ) dyadicGapSet

private lemma nullMeasurableSet_dyadicGapSet : NullMeasurableSet dyadicGapSet volume := by
  refine (MeasurableSet.iUnion fun n ↦ measurableSet_Ioo.union ?_).compl.nullMeasurableSet
  rw [show Neg.neg '' dyadicGapInterval n = Neg.neg ⁻¹' dyadicGapInterval n from
    (Equiv.neg ℝ).image_eq_preimage_symm (dyadicGapInterval n)]
  exact measurableSet_Ioo.preimage measurable_neg

theorem isDensityOpen_dyadicDensityOpenExample : IsDensityOpen volume dyadicDensityOpenExample :=
  MeasureTheory.isDensityOpen_essentialInterior nullMeasurableSet_dyadicGapSet

theorem not_isModulusDensityOpen_logModulus_dyadicDensityOpenExample :
    ¬ IsModulusDensityOpen logModulus dyadicDensityOpenExample := by
  intro hopen
  have hae : dyadicDensityOpenExample =ᵐ[volume] dyadicGapSet :=
    HasClosedBallLebesgueDensity.essentialInterior_ae_eq nullMeasurableSet_dyadicGapSet
  have h0D : (0 : ℝ) ∈ modulusDensityPoints logModulus dyadicDensityOpenExample :=
    hopen.2 zero_mem_lebesgueDensityPoints_dyadicGapSet
  rw [modulusDensityPoints_congr_ae logModulus hae] at h0D
  exact zero_notMem_modulusDensityPoints_dyadicGapSet h0D

/-- A subset `U ⊆ ℝ` is **`ψ`-density-open** (`U ∈ τ_ψ`) if `U` is Lebesgue measurable and
`U ⊆ Φ_ψ(U)`. -/
@[expose] def IsPsiDensityOpen (ψ : PsiFunction) (U : Set ℝ) : Prop :=
  NullMeasurableSet U volume ∧ U ⊆ psiDensityPoints ψ U

theorem isPsiDensityOpen_def (ψ : PsiFunction) (U : Set ℝ) :
    IsPsiDensityOpen ψ U = (NullMeasurableSet U volume ∧ U ⊆ psiDensityPoints ψ U) := rfl

@[simp, grind =] theorem isPsiDensityOpen_iff {ψ : PsiFunction} {U : Set ℝ} :
    IsPsiDensityOpen ψ U ↔ NullMeasurableSet U volume ∧ U ⊆ psiDensityPoints ψ U := Iff.rfl

/-- **Theorem 11**: Under the hypotheses of Theorem 6, $\tau_\psi \subseteq \tau_\gamma$. -/
theorem isPsiDensityOpen_imp_isModulusDensityOpen (ψ : PsiFunction)
    (hsub : ∀ a b : ℝ, 0 < a → 0 < b → ψ (a + b) ≤ ψ a + ψ b)
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (fun t : ℝ ↦ ψ t / t))
    {U : Set ℝ} (hU : IsPsiDensityOpen ψ U) :
    IsModulusDensityOpen (modulusOfPsi ψ hsub) U :=
  ⟨hU.1, hU.2.trans (psiDensityPoints_subset_modulusDensityPoints ψ hsub hbdd U)⟩

end ComparisonAndExamples

/-! ### Theorem 12: Closedness of countable sets, non-separability, and compactness -/

section CountableSeparableCompact

/-- **Theorem 12 (Part 1)**: Every countable subset of `ModulusDensitySpace γ` is closed. -/
theorem isClosed_modulusDensitySpace_of_countable (γ : ModulusFunction)
    {C : Set (ModulusDensitySpace γ)} (hC : C.Countable) : IsClosed C := by
  rw [isClosed_modulusDensitySpace_iff]
  have hnull : volume (ofModulusDensitySpace '' C) = 0 := (hC.image _).measure_zero volume
  refine ⟨(NullMeasurableSet.of_null hnull).compl, fun x _ ↦ ?_⟩
  rw [mem_modulusDensityPoints, compl_compl]
  have hev : ∀ᶠ α in 𝓝[>] (0 : ℝ),
      γ (volume.real (Ioo (x - α) (x + α) ∩ (ofModulusDensitySpace '' C))) / γ (2 * α) = 0 := by
    filter_upwards [self_mem_nhdsWithin] with α _
    simp [measureReal_def, measure_mono_null inter_subset_right hnull]
  exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

/-- **Theorem 12 (Part 2)**: `ModulusDensitySpace γ` is not separable for any modulus function `γ`.
-/
theorem not_separableSpace_modulusDensitySpace (γ : ModulusFunction) :
    ¬ SeparableSpace (ModulusDensitySpace γ) := by
  intro hsep
  obtain ⟨D, hD_cnt, hD_dense⟩ := hsep.exists_countable_dense
  have hD_univ : D = univ := by
    rw [← (isClosed_modulusDensitySpace_of_countable γ hD_cnt).closure_eq, hD_dense.closure_eq]
  have huniv_cnt : (univ : Set (ModulusDensitySpace γ)).Countable := hD_univ ▸ hD_cnt
  have hℝ_cnt : (univ : Set ℝ).Countable := by
    simpa [image_univ] using huniv_cnt.image (ofModulusDensitySpace (γ := γ))
  exact Cardinal.not_countable_real hℝ_cnt

/-- **Theorem 12 (Part 3)**: A subset of `ModulusDensitySpace γ` is compact iff it is finite. -/
theorem isCompact_modulusDensitySpace_iff_finite (γ : ModulusFunction)
    {K : Set (ModulusDensitySpace γ)} : IsCompact K ↔ K.Finite := by
  refine ⟨fun hK ↦ ?_, fun hfin ↦ hfin.isCompact⟩
  by_contra hinf
  have : Infinite K := infinite_coe_iff.2 hinf
  let g : ℕ ↪ K := Infinite.natEmbedding K
  let C : Set (ModulusDensitySpace γ) := range (Subtype.val ∘ g)
  have hCK : C ⊆ K := by rintro _ ⟨n, rfl⟩; exact (g n).2
  have hC_cnt : C.Countable := countable_range _
  have hC_inf : C.Infinite :=
    infinite_range_of_injective (Subtype.val_injective.comp g.injective)
  have hC_compact : IsCompact C :=
    hK.of_isClosed_subset (isClosed_modulusDensitySpace_of_countable γ hC_cnt) hCK
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC_compact
  have : DiscreteTopology C := by
    rw [discreteTopology_iff_forall_isClosed]; intro S
    have hS_closed : IsClosed ((↑) '' S : Set (ModulusDensitySpace γ)) :=
      isClosed_modulusDensitySpace_of_countable γ (hC_cnt.mono (Subtype.coe_image_subset C S))
    rw [← Subtype.val_injective.preimage_image S]
    exact hS_closed.preimage continuous_subtype_val
  have : Finite C := finite_univ_iff.1 (isCompact_iff_finite.1 isCompact_univ)
  exact hC_inf (toFinite C)

end CountableSeparableCompact

/-! ### Theorem 13: Characterization of $\tau_\gamma$-limit points via outer measure -/

section LimitPoints

private lemma volume_inter_toMeasurable_eq {I S : Set ℝ} (hI : MeasurableSet I)
    (hS : volume S < ∞) : volume (I ∩ toMeasurable volume S) = volume (I ∩ S) := by
  let H := toMeasurable volume S
  have hH_eq : volume H = volume S := measure_toMeasurable S
  have hH_split : volume H = volume (H ∩ I) + volume (H \ I) :=
    (measure_inter_add_sdiff H hI).symm
  have hS_le : volume S ≤ volume (S ∩ I) + volume (S \ I) :=
    (measure_mono (fun y hy ↦ by
      by_cases hyI : y ∈ I
      · exact Or.inl ⟨hy, hyI⟩
      · exact Or.inr ⟨hy, hyI⟩ : S ⊆ (S ∩ I) ∪ (S \ I))).trans (measure_union_le _ _)
  have hdiff_le : volume (S \ I) ≤ volume (H \ I) :=
    measure_mono (sdiff_subset_sdiff_left (subset_toMeasurable volume S))
  have hdiff_fin : volume (H \ I) ≠ ∞ :=
    ((measure_mono sdiff_subset).trans_lt (hH_eq ▸ hS)).ne
  have hle : volume (H ∩ I) ≤ volume (S ∩ I) := by
    have h1 : volume (H ∩ I) + volume (H \ I) ≤ volume (S ∩ I) + volume (H \ I) := by
      calc
        volume (H ∩ I) + volume (H \ I) = volume S := hH_split.symm.trans hH_eq
        _ ≤ volume (S ∩ I) + volume (S \ I) := hS_le
        _ ≤ volume (S ∩ I) + volume (H \ I) := add_le_add_right hdiff_le _
    exact (ENNReal.add_le_add_iff_right hdiff_fin).1 h1
  rw [inter_comm I H, inter_comm I S]
  exact le_antisymm hle (measure_mono (inter_subset_inter_left I (subset_toMeasurable volume S)))

private lemma ratio_limsup_eq_zero_iff_tendsto (γ : ModulusFunction) (E : Set ℝ) (x : ℝ) :
    Filter.limsup (fun α : ℝ ↦ γ ((volume (Ioo (x - α) (x + α) ∩ E)).toReal) / γ (2 * α))
      (𝓝[>] 0) = 0 ↔
    Tendsto (fun α : ℝ ↦ γ ((volume (Ioo (x - α) (x + α) ∩ E)).toReal) / γ (2 * α))
      (𝓝[>] 0) (𝓝 0) := by
  let f : ℝ → ℝ := fun α ↦ γ ((volume (Ioo (x - α) (x + α) ∩ E)).toReal) / γ (2 * α)
  have hf_nonneg : ∀ᶠ α in 𝓝[>] (0 : ℝ), 0 ≤ f α := by
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    exact div_nonneg (γ.nonneg ENNReal.toReal_nonneg) (γ.nonneg (by linarith))
  have hf_le_one : ∀ᶠ α in 𝓝[>] (0 : ℝ), f α ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    exact (div_le_one (γ.pos_of_pos (by linarith))).2
      (γ.mono ENNReal.toReal_nonneg (volume_real_Ioo_inter_le x α hα E))
  have hbdd : IsBoundedUnder (· ≤ ·) (𝓝[>] 0) f := ⟨1, hf_le_one⟩
  have hbdd_ge : IsBoundedUnder (· ≥ ·) (𝓝[>] 0) f := ⟨0, hf_nonneg⟩
  have hcobdd : IsCoboundedUnder (· ≥ ·) (𝓝[>] 0) f :=
    IsCoboundedUnder.of_frequently_le hf_le_one.frequently
  exact ⟨fun hsup0 ↦ tendsto_of_le_liminf_of_limsup_le (le_liminf_of_le hcobdd hf_nonneg)
    hsup0.le hbdd hbdd_ge, fun ht ↦ ht.limsup_eq⟩

private lemma limsup_ratio_nonneg (γ : ModulusFunction) (E : Set ℝ) (x : ℝ) :
    0 ≤ Filter.limsup (fun α : ℝ ↦ γ ((volume (Ioo (x - α) (x + α) ∩ E)).toReal) / γ (2 * α))
      (𝓝[>] 0) := by
  let f : ℝ → ℝ := fun α ↦ γ ((volume (Ioo (x - α) (x + α) ∩ E)).toReal) / γ (2 * α)
  have hf_nonneg : ∀ᶠ α in 𝓝[>] (0 : ℝ), 0 ≤ f α := by
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    exact div_nonneg (γ.nonneg ENNReal.toReal_nonneg) (γ.nonneg (by linarith))
  have hf_le_one : ∀ᶠ α in 𝓝[>] (0 : ℝ), f α ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    exact (div_le_one (γ.pos_of_pos (by linarith))).2
      (γ.mono ENNReal.toReal_nonneg (volume_real_Ioo_inter_le x α hα E))
  have hbdd : IsBoundedUnder (· ≤ ·) (𝓝[>] 0) f := ⟨1, hf_le_one⟩
  have hcobdd : IsCoboundedUnder (· ≥ ·) (𝓝[>] 0) f :=
    IsCoboundedUnder.of_frequently_le hf_le_one.frequently
  exact (le_liminf_of_le hcobdd hf_nonneg).trans (liminf_le_limsup hbdd ⟨0, hf_nonneg⟩)

private lemma volume_Ioo_inter_sdiff_singleton (x α : ℝ) (A : Set ℝ) :
    volume (Ioo (x - α) (x + α) ∩ (A \ {x})) = volume (Ioo (x - α) (x + α) ∩ A) := by
  refine le_antisymm (measure_mono (inter_subset_inter_right _ sdiff_subset)) ?_
  have hsub : Ioo (x - α) (x + α) ∩ A ⊆ (Ioo (x - α) (x + α) ∩ (A \ {x})) ∪ {x} := by
    rintro y ⟨hyI, hyA⟩
    by_cases hyx : y = x
    · exact Or.inr hyx
    · exact Or.inl ⟨hyI, hyA, hyx⟩
  calc
    volume (Ioo (x - α) (x + α) ∩ A)
      ≤ volume ((Ioo (x - α) (x + α) ∩ (A \ {x})) ∪ {x}) := measure_mono hsub
    _ ≤ volume (Ioo (x - α) (x + α) ∩ (A \ {x})) + volume ({x} : Set ℝ) := measure_union_le _ _
    _ = volume (Ioo (x - α) (x + α) ∩ (A \ {x})) := by simp

/-- **Theorem 13 (Sufficiency)**: For every modulus function `γ` and arbitrary subset `A ⊆ ℝ`,
if `limsup_{α → 0⁺} γ(m^*((x - α, x + α) ∩ (A \ {x}))) / γ(2α) > 0`, then `x` is a
`τ_γ`-limit point of `A`. -/
theorem accPt_modulusDensitySpace_of_limsup_sdiff_pos (γ : ModulusFunction) (A : Set ℝ) (x : ℝ)
    (hpos : 0 < Filter.limsup (fun α : ℝ ↦
      γ ((volume (Ioo (x - α) (x + α) ∩ (A \ {x}))).toReal) / γ (2 * α)) (𝓝[>] 0)) :
    AccPt (toModulusDensitySpace (γ := γ) x)
      (Filter.principal (toModulusDensitySpace (γ := γ) '' A)) := by
  rw [accPt_iff_frequently_nhdsNE, frequently_iff]
  intro W hW
  obtain ⟨G, hG_open, hxG, hGW⟩ := mem_nhdsWithin.1 hW
  let U : Set ℝ := ofModulusDensitySpace '' G
  have hU_open : IsModulusDensityOpen γ U := isOpen_modulusDensitySpace_iff.1 hG_open
  by_contra hdisj
  push Not at hdisj
  have hsub_compl : A \ {x} ⊆ Uᶜ := by
    rintro y ⟨hyA, hyx⟩ ⟨z, hzG, hzy⟩
    have hzeq : z = toModulusDensitySpace (γ := γ) y := ofModulusDensitySpace_inj.1 hzy
    have hz_ne : z ≠ toModulusDensitySpace (γ := γ) x :=
      fun h ↦ hyx (toModulusDensitySpace_inj.1 (hzeq ▸ h))
    exact hdisj z (hGW ⟨hzG, mem_compl_singleton_iff.2 hz_ne⟩) ⟨y, hyA, hzy.symm⟩
  have hxD : x ∈ modulusDensityPoints γ U := hU_open.2 (mem_image_of_mem _ hxG)
  rw [mem_modulusDensityPoints] at hxD
  have hlim0 : Tendsto (fun α : ℝ ↦
      γ ((volume (Ioo (x - α) (x + α) ∩ (A \ {x}))).toReal) / γ (2 * α)) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hxD
      (Eventually.of_forall fun α ↦ ?_) ?_
    · by_cases hα : 0 ≤ α
      · exact div_nonneg (γ.nonneg ENNReal.toReal_nonneg) (γ.nonneg (by linarith))
      · rw [Ioo_eq_empty (by linarith : ¬ (x - α < x + α))]
        simp
    · filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
      have hmeas_le : (volume (Ioo (x - α) (x + α) ∩ (A \ {x}))).toReal ≤
          volume.real (Ioo (x - α) (x + α) ∩ Uᶜ) :=
        ENNReal.toReal_mono (volume_Ioo_inter_ne_top x α Uᶜ)
          (measure_mono (inter_subset_inter_right _ hsub_compl))
      exact div_le_div_of_nonneg_right (γ.mono ENNReal.toReal_nonneg hmeas_le)
        (γ.nonneg (by linarith))
  linarith [(ratio_limsup_eq_zero_iff_tendsto γ (A \ {x}) x).2 hlim0]

theorem accPt_modulusDensitySpace_of_limsup_pos (γ : ModulusFunction) (A : Set ℝ) (x : ℝ)
    (hpos : 0 < Filter.limsup (fun α : ℝ ↦
      γ ((volume (Ioo (x - α) (x + α) ∩ A)).toReal) / γ (2 * α)) (𝓝[>] 0)) :
    AccPt (toModulusDensitySpace (γ := γ) x)
      (Filter.principal (toModulusDensitySpace (γ := γ) '' A)) := by
  apply accPt_modulusDensitySpace_of_limsup_sdiff_pos
  simpa only [volume_Ioo_inter_sdiff_singleton] using hpos

/-- **Theorem 13 (Full equivalence for closed sets)**: For every modulus function `γ` and
every Euclidean-closed subset `A ⊆ ℝ`, `x` is a `τ_γ`-limit point of `A` iff
`limsup_{α → 0⁺} γ(|(x - α, x + α) ∩ (A \ {x})|) / γ(2α) > 0`. -/
theorem accPt_modulusDensitySpace_iff_limsup_sdiff_pos_of_isClosed (γ : ModulusFunction)
    {A : Set ℝ} (hA : IsClosed A) (x : ℝ) :
    AccPt (toModulusDensitySpace (γ := γ) x)
      (Filter.principal (toModulusDensitySpace (γ := γ) '' A)) ↔
    0 < Filter.limsup (fun α : ℝ ↦
      γ ((volume (Ioo (x - α) (x + α) ∩ (A \ {x}))).toReal) / γ (2 * α)) (𝓝[>] 0) := by
  refine ⟨fun hacc ↦ ?_, accPt_modulusDensitySpace_of_limsup_sdiff_pos γ A x⟩
  by_contra hnot
  have hsup0 : Filter.limsup (fun α : ℝ ↦
      γ ((volume (Ioo (x - α) (x + α) ∩ (A \ {x}))).toReal) / γ (2 * α)) (𝓝[>] 0) = 0 :=
    le_antisymm (not_lt.1 hnot) (limsup_ratio_nonneg γ (A \ {x}) x)
  have hlim0 := (ratio_limsup_eq_zero_iff_tendsto γ (A \ {x}) x).1 hsup0
  let U : Set ℝ := (A \ {x})ᶜ
  have hU_open : IsModulusDensityOpen γ U := by
    refine ⟨(hA.measurableSet.diff (measurableSet_singleton x)).compl.nullMeasurableSet,
      fun z hzU ↦ ?_⟩
    by_cases hzx : z = x
    · subst hzx
      rw [mem_modulusDensityPoints]
      simpa only [U, compl_compl, measureReal_def] using hlim0
    · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hA.isOpen_compl z (fun hzA ↦ hzU ⟨hzA, hzx⟩)
      rw [mem_modulusDensityPoints]
      have hev : ∀ᶠ α in 𝓝[>] (0 : ℝ),
          γ (volume.real (Ioo (z - α) (z + α) ∩ Uᶜ)) / γ (2 * α) = 0 := by
        filter_upwards [Ioo_mem_nhdsGT hδ] with α ⟨_, hαδ⟩
        have hemp : Ioo (z - α) (z + α) ∩ Uᶜ = ∅ := by
          rw [eq_empty_iff_forall_notMem]
          rintro y ⟨hyI, hyU⟩
          simp only [U, mem_compl_iff, not_not] at hyU
          apply hball _ hyU.1
          rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
          exact ⟨by linarith [hyI.2], by linarith [hyI.1]⟩
        simp [hemp]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  rw [accPt_iff_frequently_nhdsNE, frequently_iff] at hacc
  obtain ⟨y, hyG, hyA⟩ := hacc (mem_nhdsWithin.2
    ⟨ofModulusDensitySpace (γ := γ) ⁻¹' U, isOpen_ofModulusDensitySpace_preimage_iff.2 hU_open,
      by simp [U], Subset.rfl⟩)
  obtain ⟨z, hzA, rfl⟩ := hyA
  exact hyG.1 ⟨hzA, fun h ↦ hyG.2 (congrArg _ h)⟩

/-- **Theorem 13 (Full equivalence under Condition (A))**: When `γ` satisfies Condition (A), for
every arbitrary subset `A ⊆ ℝ`, `x` is a `τ_γ`-limit point of `A` iff
`limsup_{α → 0⁺} γ(m^*((x - α, x + α) ∩ (A \ {x}))) / γ(2α) > 0`. -/
theorem accPt_modulusDensitySpace_iff_limsup_sdiff_pos_of_conditionA {γ : ModulusFunction}
    (hγ : SatisfiesConditionA γ) (A : Set ℝ) (x : ℝ) :
    AccPt (toModulusDensitySpace (γ := γ) x)
      (Filter.principal (toModulusDensitySpace (γ := γ) '' A)) ↔
    0 < Filter.limsup (fun α : ℝ ↦
      γ ((volume (Ioo (x - α) (x + α) ∩ (A \ {x}))).toReal) / γ (2 * α)) (𝓝[>] 0) := by
  refine ⟨fun hacc ↦ ?_, accPt_modulusDensitySpace_of_limsup_sdiff_pos γ A x⟩
  by_contra hnot
  have hsup0 : Filter.limsup (fun α : ℝ ↦
      γ ((volume (Ioo (x - α) (x + α) ∩ (A \ {x}))).toReal) / γ (2 * α)) (𝓝[>] 0) = 0 :=
    le_antisymm (not_lt.1 hnot) (limsup_ratio_nonneg γ (A \ {x}) x)
  have hlim0 := (ratio_limsup_eq_zero_iff_tendsto γ (A \ {x}) x).1 hsup0
  let E : Set ℝ := A \ {x}
  let H₀ : Set ℝ := toMeasurable volume (E ∩ Ioo (x - 1) (x + 1))
  let M : Set ℝ := H₀ ∪ (Ioo (x - 1) (x + 1))ᶜ
  have hM_meas : MeasurableSet M :=
    (measurableSet_toMeasurable _ _).union measurableSet_Ioo.compl
  have hEM : E ⊆ M := fun y hyE ↦
    if hyI : y ∈ Ioo (x - 1) (x + 1) then Or.inl (subset_toMeasurable _ _ ⟨hyE, hyI⟩)
    else Or.inr hyI
  have hxD_Mc : x ∈ modulusDensityPoints γ Mᶜ := by
    rw [mem_modulusDensityPoints]
    refine hlim0.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with α ⟨_, hα1⟩
    have hinter_eq : Ioo (x - α) (x + α) ∩ Mᶜᶜ = Ioo (x - α) (x + α) ∩ H₀ := by
      rw [compl_compl]; ext y; simp only [M, mem_inter_iff, mem_union, mem_compl_iff, mem_Ioo]
      constructor
      · rintro ⟨⟨h1, h2⟩, hH | hN⟩
        · exact ⟨⟨h1, h2⟩, hH⟩
        · exact False.elim (hN ⟨by linarith, by linarith⟩)
      · rintro ⟨hI, hH⟩; exact ⟨hI, Or.inl hH⟩
    have hfin : volume (E ∩ Ioo (x - 1) (x + 1)) < ∞ :=
      (measure_mono inter_subset_right).trans_lt
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
    have hvol_eq : volume (Ioo (x - α) (x + α) ∩ H₀) = volume (Ioo (x - α) (x + α) ∩ E) := by
      rw [volume_inter_toMeasurable_eq measurableSet_Ioo hfin]; congr 1; ext y
      simp only [mem_inter_iff, mem_Ioo]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩,
        fun ⟨⟨h1, h2⟩, hE⟩ ↦ ⟨⟨h1, h2⟩, hE, ⟨by linarith, by linarith⟩⟩⟩
    dsimp only [E] at hvol_eq
    simp only [measureReal_def, hinter_eq, hvol_eq]
  let ΦMc : Set ℝ := TauCeti.essentialInterior volume Mᶜ
  let V : Set ℝ := (ΦMc ∪ {x}) \ E
  have hae_Φ : ΦMc =ᵐ[volume] Mᶜ :=
    HasClosedBallLebesgueDensity.essentialInterior_ae_eq hM_meas.compl.nullMeasurableSet
  have hnull_inter : volume ((ΦMc ∪ {x}) ∩ E) = 0 := by
    have hΦ_M : volume (ΦMc ∩ M) = 0 := by
      rw [show ΦMc ∩ M = ΦMc \ Mᶜ by ext; simp]; exact (ae_eq_set.1 hae_Φ).1
    have hsub : (ΦMc ∪ {x}) ∩ E ⊆ (ΦMc ∩ M) ∪ {x} := by
      rintro y ⟨hyΦ | hyx, hyE⟩
      · exact Or.inl ⟨hyΦ, hEM hyE⟩
      · exact Or.inr hyx
    exact measure_mono_null hsub (measure_union_null hΦ_M (measure_singleton x))
  have hV_ae : V =ᵐ[volume] ΦMc := by
    have h1 : V =ᵐ[volume] ΦMc ∪ {x} := ae_eq_set.2 ⟨by simp [V], by
      rw [show (ΦMc ∪ {x}) \ V = (ΦMc ∪ {x}) ∩ E by ext; simp [V]]; exact hnull_inter⟩
    have h2 : ΦMc ∪ {x} =ᵐ[volume] ΦMc := ae_eq_set.2
      ⟨measure_mono_null (fun y hy ↦ by
        simp only [Set.mem_sdiff, mem_union, mem_singleton_iff] at hy
        exact hy.1.resolve_left hy.2) (measure_singleton x),
       by rw [sdiff_eq_empty.2 subset_union_left]; exact measure_empty⟩
    exact h1.trans h2
  have hΦ_meas : NullMeasurableSet ΦMc volume :=
    HasClosedBallLebesgueDensity.nullMeasurableSet_essentialInterior hM_meas.compl.nullMeasurableSet
  have hDV_eq : modulusDensityPoints γ V = modulusDensityPoints γ Mᶜ := by
    rw [modulusDensityPoints_congr_ae γ hV_ae,
      modulusDensityPoints_eq_lebesgueDensityPoints_of_conditionA hγ hΦ_meas,
      TauCeti.essentialInterior_congr_ae hae_Φ,
      ← modulusDensityPoints_eq_lebesgueDensityPoints_of_conditionA hγ
        hM_meas.compl.nullMeasurableSet]
  have hV_open : IsModulusDensityOpen γ V := by
    refine ⟨hΦ_meas.congr hV_ae.symm, fun z hzV ↦ ?_⟩
    rw [hDV_eq]
    rcases hzV.1 with hzΦ | hzx
    · rw [modulusDensityPoints_eq_lebesgueDensityPoints_of_conditionA hγ
        hM_meas.compl.nullMeasurableSet]
      exact hzΦ
    · rw [mem_singleton_iff.1 hzx]; exact hxD_Mc
  rw [accPt_iff_frequently_nhdsNE, frequently_iff] at hacc
  obtain ⟨y, hyG, hyA⟩ := hacc (mem_nhdsWithin.2
    ⟨ofModulusDensitySpace (γ := γ) ⁻¹' V, isOpen_ofModulusDensitySpace_preimage_iff.2 hV_open,
      by simp [V, E], Subset.rfl⟩)
  obtain ⟨z, hzA, rfl⟩ := hyA
  exact hyG.1.2 ⟨hzA, fun h ↦ hyG.2 (congrArg _ h)⟩

theorem accPt_modulusDensitySpace_iff_limsup_pos_of_conditionA {γ : ModulusFunction}
    (hγ : SatisfiesConditionA γ) (A : Set ℝ) (x : ℝ) :
    AccPt (toModulusDensitySpace (γ := γ) x)
      (Filter.principal (toModulusDensitySpace (γ := γ) '' A)) ↔
    0 < Filter.limsup (fun α : ℝ ↦
      γ ((volume (Ioo (x - α) (x + α) ∩ A)).toReal) / γ (2 * α)) (𝓝[>] 0) := by
  rw [accPt_modulusDensitySpace_iff_limsup_sdiff_pos_of_conditionA hγ]
  simp only [volume_Ioo_inter_sdiff_singleton]

end LimitPoints

/-! ### Theorem 14, Definition 6, Theorem 15, and Corollary 2 -/

section InteriorRegularOpenIdeals

/-- A Lebesgue measurable set `K ⊆ A` is a **measurable kernel** of `A ⊆ ℝ` if `|A \ K| = 0`. -/
@[expose] def IsMeasurableKernel (K A : Set ℝ) : Prop :=
  NullMeasurableSet K volume ∧ K ⊆ A ∧ volume (A \ K) = 0

theorem isMeasurableKernel_def (K A : Set ℝ) :
    IsMeasurableKernel K A = (NullMeasurableSet K volume ∧ K ⊆ A ∧ volume (A \ K) = 0) := rfl

@[simp, grind =] theorem isMeasurableKernel_iff {K A : Set ℝ} :
    IsMeasurableKernel K A ↔ NullMeasurableSet K volume ∧ K ⊆ A ∧ volume (A \ K) = 0 := Iff.rfl

/-- **Theorem 14**: If `D_γ` is a lower-density operator on `ℒ` and `K` is a measurable kernel
of `A ⊆ ℝ`, then `Int_{τ_γ}(A) = A ∩ D_γ(K)`. -/
theorem interior_modulusDensitySpace_eq_inter_of_isMeasurableKernel {γ : ModulusFunction}
    (hD : IsLowerDensityOperator (modulusDensityPoints γ)) {K A : Set ℝ}
    (hK : IsMeasurableKernel K A) :
    ofModulusDensitySpace (γ := γ) ''
        interior (toModulusDensitySpace (γ := γ) '' A) =
      A ∩ modulusDensityPoints γ K := by
  ext x; simp only [mem_image, mem_inter_iff]
  constructor
  · rintro ⟨z, hz_int, rfl⟩
    obtain ⟨W, hWA, hW_open, hzW⟩ := mem_interior.1 hz_int
    let U : Set ℝ := ofModulusDensitySpace '' W
    have hU_open : IsModulusDensityOpen γ U := isOpen_modulusDensitySpace_iff.1 hW_open
    have hxU : ofModulusDensitySpace z ∈ U := mem_image_of_mem _ hzW
    have hUA : U ⊆ A := by
      rintro _ ⟨w, hwW, rfl⟩
      simpa [image_toModulusDensitySpace] using hWA hwW
    have hae_UK : U =ᵐ[volume] U ∩ K := ae_eq_set.2
      ⟨by rw [show U \ (U ∩ K) = U \ K by ext; simp]
          exact measure_mono_null (sdiff_subset_sdiff_left hUA) hK.2.2,
       by rw [sdiff_eq_empty.2 inter_subset_left]; exact measure_empty⟩
    refine ⟨hUA hxU, ?_⟩
    have hxDU : ofModulusDensitySpace z ∈ modulusDensityPoints γ U := hU_open.2 hxU
    rw [modulusDensityPoints_congr_ae γ hae_UK] at hxDU
    exact modulusDensityPoints_mono γ inter_subset_right hxDU
  · rintro ⟨hxA, hxDK⟩
    classical
    let H : Set ℝ := if x ∈ K then K else K ∪ {x}
    have hxH : x ∈ H := by dsimp only [H]; split_ifs with h <;> simp [h]
    have hHA : H ⊆ A := by
      dsimp only [H]; split_ifs
      · exact hK.2.1
      · exact union_subset hK.2.1 (singleton_subset_iff.2 hxA)
    have hae_HK : H =ᵐ[volume] K := by
      dsimp only [H]; split_ifs
      · exact EventuallyEqSet.rfl
      · refine ae_eq_set.2 ⟨measure_mono_null (fun y hy ↦ by
          simp only [Set.mem_sdiff, mem_union, mem_singleton_iff] at hy
          exact hy.1.resolve_left hy.2) (measure_singleton x),
          by rw [show K ∪ {x} = insert x K by ext; simp,
            sdiff_eq_empty.2 (subset_insert x K)]; exact measure_empty⟩
    have hDK_ae : modulusDensityPoints γ K =ᵐ[volume] K := hD.2.2.2.2.2 K hK.1
    have hDK_meas : NullMeasurableSet (modulusDensityPoints γ K) volume := hK.1.congr hDK_ae.symm
    have hDDK : modulusDensityPoints γ (modulusDensityPoints γ K) = modulusDensityPoints γ K :=
      hD.2.2.2.1 (modulusDensityPoints γ K) K hDK_meas hK.1 hDK_ae
    let U : Set ℝ := H ∩ modulusDensityPoints γ K
    have hU_open : IsModulusDensityOpen γ U := by
      refine ⟨(hK.1.congr hae_HK.symm).inter hDK_meas, ?_⟩
      rw [modulusDensityPoints_inter, modulusDensityPoints_congr_ae γ hae_HK, hDDK, inter_self]
      exact inter_subset_right
    refine ⟨toModulusDensitySpace (γ := γ) x, mem_interior.2 ⟨ofModulusDensitySpace (γ := γ) ⁻¹' U,
      fun y hyU ↦ ?_, isOpen_ofModulusDensitySpace_preimage_iff.2 hU_open, ⟨hxH, hxDK⟩⟩, rfl⟩
    rw [image_toModulusDensitySpace, mem_preimage]
    exact (inter_subset_left.trans hHA) hyU

theorem interior_modulusDensitySpace_eq_inter_of_conditionA {γ : ModulusFunction}
    (hγ : SatisfiesConditionA γ) {K A : Set ℝ} (hK : IsMeasurableKernel K A) :
    ofModulusDensitySpace (γ := γ) ''
        interior (toModulusDensitySpace (γ := γ) '' A) =
      A ∩ modulusDensityPoints γ K :=
  interior_modulusDensitySpace_eq_inter_of_isMeasurableKernel
    (isLowerDensityOperator_modulusDensityPoints_of_conditionA hγ) hK

/-- Joint non-vacuity witness for Theorem 14 (`IsLowerDensityOperator` and `IsMeasurableKernel`). -/
theorem exists_isLowerDensityOperator_and_isMeasurableKernel :
    IsLowerDensityOperator (modulusDensityPoints idModulus) ∧
      IsMeasurableKernel (Ioo (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
  refine ⟨isLowerDensityOperator_modulusDensityPoints_of_conditionA satisfiesConditionA_idModulus,
    measurableSet_Ioo.nullMeasurableSet, Ioo_subset_Icc_self, ?_⟩
  refine measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ ?_)
    (measure_union_null (measure_singleton (0 : ℝ)) (measure_singleton (1 : ℝ)))
  rcases eq_or_lt_of_le hx1.1 with rfl | h0
  · exact Or.inl rfl
  · rcases eq_or_lt_of_le hx1.2 with rfl | h1
    · exact Or.inr rfl
    · exact (hx2 ⟨h0, h1⟩).elim

/-- **Definition 6**: A subset `A ⊆ ℝ` is **`τ_γ`-discrete** if for every `x ∈ A` there exists
a `γ`-density-open set `U` with `x ∈ U` and `U ∩ A = {x}`. -/
@[expose] def IsModulusDensityDiscrete (γ : ModulusFunction) (A : Set ℝ) : Prop :=
  ∀ x ∈ A, ∃ U : Set ℝ, IsModulusDensityOpen γ U ∧ x ∈ U ∧ U ∩ A = {x}

theorem isModulusDensityDiscrete_def (γ : ModulusFunction) (A : Set ℝ) :
    IsModulusDensityDiscrete γ A =
      ∀ x ∈ A, ∃ U : Set ℝ, IsModulusDensityOpen γ U ∧ x ∈ U ∧ U ∩ A = {x} := rfl

@[simp, grind =] theorem isModulusDensityDiscrete_iff {γ : ModulusFunction} {A : Set ℝ} :
    IsModulusDensityDiscrete γ A ↔
      ∀ x ∈ A, ∃ U : Set ℝ, IsModulusDensityOpen γ U ∧ x ∈ U ∧ U ∩ A = {x} := Iff.rfl

theorem isModulusDensityDiscrete_iff_discreteTopology (γ : ModulusFunction) (A : Set ℝ) :
    IsModulusDensityDiscrete γ A ↔
      DiscreteTopology (toModulusDensitySpace (γ := γ) '' A) := by
  rw [discreteTopology_iff_isOpen_singleton]
  constructor
  · intro hdisc ⟨z, hzA⟩
    obtain ⟨x, hxA, rfl⟩ := hzA
    obtain ⟨U, hU_open, hxU, hUA⟩ := hdisc x hxA
    refine isOpen_induced_iff.2 ⟨ofModulusDensitySpace (γ := γ) ⁻¹' U,
      isOpen_ofModulusDensitySpace_preimage_iff.2 hU_open, ?_⟩
    ext ⟨w, hwA⟩; simp only [mem_preimage, mem_singleton_iff]
    refine ⟨fun hwU ↦ ?_, fun heq ↦ ?_⟩
    · obtain ⟨y, hyA, rfl⟩ := hwA
      have hyx : y ∈ U ∩ A := ⟨hwU, hyA⟩
      rw [hUA, mem_singleton_iff] at hyx
      exact Subtype.ext (congrArg (toModulusDensitySpace (γ := γ)) hyx)
    · have hwx : w = toModulusDensitySpace (γ := γ) x := congrArg Subtype.val heq
      rw [hwx]; exact hxU
  · intro hsing x hxA
    obtain ⟨W, hW_open, hW_eq⟩ :=
      isOpen_induced_iff.1 (hsing ⟨toModulusDensitySpace (γ := γ) x, mem_image_of_mem _ hxA⟩)
    have hxW : toModulusDensitySpace (γ := γ) x ∈ W := by
      have hmem : (⟨toModulusDensitySpace (γ := γ) x, mem_image_of_mem _ hxA⟩ :
          toModulusDensitySpace (γ := γ) '' A) ∈ ({⟨_, _⟩} : Set _) := rfl
      rwa [← hW_eq, mem_preimage] at hmem
    refine ⟨ofModulusDensitySpace '' W, isOpen_modulusDensitySpace_iff.1 hW_open,
      mem_image_of_mem _ hxW, ?_⟩
    ext y; simp only [mem_inter_iff, mem_image, mem_singleton_iff]
    refine ⟨?_, fun h ↦ h ▸ ⟨⟨toModulusDensitySpace (γ := γ) x, hxW, rfl⟩, hxA⟩⟩
    rintro ⟨⟨z, hzW, rfl⟩, hyA⟩
    have hmem : (⟨z, mem_image_of_mem _ hyA⟩ : toModulusDensitySpace (γ := γ) '' A) ∈
        (↑) ⁻¹' W := hzW
    rw [hW_eq, mem_singleton_iff] at hmem
    exact congrArg ofModulusDensitySpace (congrArg Subtype.val hmem)

/-- **Theorem 15 (Part 1)**: Under Condition (A), `Int_{τ_γ}(A) ~ A` for every Lebesgue
measurable set `A`. -/
theorem interior_modulusDensitySpace_ae_eq_of_conditionA {γ : ModulusFunction}
    (hγ : SatisfiesConditionA γ) {A : Set ℝ} (hA : NullMeasurableSet A volume) :
    ofModulusDensitySpace (γ := γ) ''
        interior (toModulusDensitySpace (γ := γ) '' A) =ᵐ[volume] A := by
  rw [interior_modulusDensitySpace_eq_inter_of_conditionA hγ ⟨hA, Subset.rfl, by simp⟩]
  have hae : modulusDensityPoints γ A =ᵐ[volume] A :=
    (isLowerDensityOperator_modulusDensityPoints_of_conditionA hγ).2.2.2.2.2 A hA
  simpa only [inter_self] using (EventuallyEqSet.refl (ae volume) A).inter hae

/-- **Theorem 15 (Part 2)**: Under Condition (A), a Lebesgue measurable set `A` is
`τ_γ`-regular open (`interior (closure S) = S`) if and only if `A = D_γ(A)`. -/
theorem isRegularOpen_modulusDensitySpace_iff_of_conditionA {γ : ModulusFunction}
    (hγ : SatisfiesConditionA γ) {A : Set ℝ} (hA : NullMeasurableSet A volume) :
    interior (closure (toModulusDensitySpace (γ := γ) '' A)) =
      toModulusDensitySpace (γ := γ) '' A ↔ A = modulusDensityPoints γ A := by
  let S : Set (ModulusDensitySpace γ) := toModulusDensitySpace (γ := γ) '' A
  have hS_compl : Sᶜ = toModulusDensitySpace (γ := γ) '' Aᶜ := by
    dsimp only [S]; rw [image_toModulusDensitySpace, image_toModulusDensitySpace, preimage_compl]
  have hint_compl : ofModulusDensitySpace (γ := γ) '' interior Sᶜ =
      Aᶜ ∩ modulusDensityPoints γ Aᶜ := by
    rw [hS_compl]
    exact interior_modulusDensitySpace_eq_inter_of_conditionA hγ ⟨hA.compl, Subset.rfl, by simp⟩
  have hcl_eq : ofModulusDensitySpace (γ := γ) '' closure S = A ∪ (modulusDensityPoints γ Aᶜ)ᶜ := by
    rw [show closure S = (interior Sᶜ)ᶜ by rw [interior_compl, compl_compl],
      (ofModulusDensitySpace (γ := γ)).image_compl, hint_compl, compl_inter, compl_compl]
  let B : Set ℝ := ofModulusDensitySpace (γ := γ) '' closure S
  have hB_meas : NullMeasurableSet B volume := by
    simpa only [B, compl_compl] using (isClosed_modulusDensitySpace_iff.1 isClosed_closure).1.compl
  have hB_ae : B =ᵐ[volume] A := by
    have hae_cc : (modulusDensityPoints γ Aᶜ)ᶜ =ᵐ[volume] A := by
      simpa using ((isLowerDensityOperator_modulusDensityPoints_of_conditionA hγ).2.2.2.2.2
        Aᶜ hA.compl).compl
    simpa only [B, hcl_eq, union_self] using (EventuallyEqSet.refl (ae volume) A).union hae_cc
  have hDA_sub_B : modulusDensityPoints γ A ⊆ B := by
    intro x hx; change x ∈ ofModulusDensitySpace (γ := γ) '' closure S
    rw [hcl_eq]; right; intro hx_compl
    rw [modulusDensityPoints_eq_lebesgueDensityPoints_of_conditionA hγ hA,
      TauCeti.mem_essentialInterior] at hx
    rw [modulusDensityPoints_eq_lebesgueDensityPoints_of_conditionA hγ hA.compl,
      TauCeti.mem_essentialInterior] at hx_compl
    exact one_ne_zero (hx.unique (by
      simpa only [compl_compl, tsub_self] using hx_compl.compl hA.compl
        (Metric.eventually_measure_closedBall_ne_zero_ne_top volume x)))
  have hint_cl : ofModulusDensitySpace (γ := γ) '' interior (closure S) =
      modulusDensityPoints γ A := by
    have h1 := interior_modulusDensitySpace_eq_inter_of_conditionA hγ ⟨hB_meas, Subset.rfl, by simp⟩
    rw [show toModulusDensitySpace (γ := γ) '' B = closure S by
      rw [image_toModulusDensitySpace, preimage_ofModulusDensitySpace_image]] at h1
    rw [h1, modulusDensityPoints_congr_ae γ hB_ae, inter_eq_right.2 hDA_sub_B]
  change interior (closure S) = S ↔ A = modulusDensityPoints γ A
  refine ⟨fun hreg ↦ ?_, fun hDA ↦ ?_⟩
  · have himg := congrArg (image (ofModulusDensitySpace (γ := γ))) hreg
    dsimp only [S] at himg
    rwa [hint_cl, image_toModulusDensitySpace, image_ofModulusDensitySpace_preimage,
      eq_comm] at himg
  · apply (ofModulusDensitySpace (γ := γ)).injective.image_injective
    dsimp only [S]
    rw [hint_cl, image_toModulusDensitySpace, image_ofModulusDensitySpace_preimage]
    exact hDA.symm

private lemma isNowhereDense_image_iff_of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (S : Set X) :
    IsNowhereDense (e '' S) ↔ IsNowhereDense S := by
  simp only [IsNowhereDense, ← e.image_closure, ← e.image_interior]
  exact ⟨fun h ↦ by
    have := congrArg (Set.image e.symm) h
    simpa [e.symm_image_image] using this, fun h ↦ by rw [h, image_empty]⟩

private lemma isMeagre_image_of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) {S : Set X} (hS : IsMeagre S) :
    IsMeagre (e '' S) := by
  obtain ⟨ℱ, hℱ_nd, hℱ_cnt, hS_sub⟩ := isMeagre_iff_countable_union_isNowhereDense.1 hS
  refine isMeagre_iff_countable_union_isNowhereDense.2 ⟨(Set.image e) '' ℱ, ?_, hℱ_cnt.image _, ?_⟩
  · rintro _ ⟨T, hT, rfl⟩; exact (isNowhereDense_image_iff_of_homeomorph e T).2 (hℱ_nd T hT)
  · rw [← image_sUnion]; exact image_mono hS_sub

private lemma isMeagre_image_iff_of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (S : Set X) :
    IsMeagre (e '' S) ↔ IsMeagre S := by
  refine ⟨fun h ↦ ?_, isMeagre_image_of_homeomorph e⟩
  have h' := isMeagre_image_of_homeomorph e.symm h
  rwa [show e.symm '' (e '' S) = S by ext x; simp] at h'

private lemma homeomorphDensitySpaceOfConditionA_image_image {γ : ModulusFunction}
    (hγ : SatisfiesConditionA γ) (A : Set ℝ) :
    (homeomorphDensitySpaceOfConditionA hγ) '' (toModulusDensitySpace (γ := γ) '' A) =
      toDensitySpace (μ := (volume : Measure ℝ)) '' A := by
  ext z; simp only [mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨y, hyA, rfl⟩, rfl⟩; exact ⟨y, hyA, rfl⟩
  · rintro ⟨y, hyA, rfl⟩
    exact ⟨toModulusDensitySpace (γ := γ) y, ⟨y, hyA, rfl⟩, rfl⟩

/-- **Theorem 15 (Part 3a)**: Under Condition (A), `volume A = 0` iff
`toModulusDensitySpace '' A` is nowhere dense in `ModulusDensitySpace γ`. -/
theorem null_iff_isNowhereDense_modulusDensitySpace_of_conditionA {γ : ModulusFunction}
    (hγ : SatisfiesConditionA γ) (A : Set ℝ) :
    volume A = 0 ↔ IsNowhereDense (toModulusDensitySpace (γ := γ) '' A) := by
  rw [← isNowhereDense_image_iff_of_homeomorph (homeomorphDensitySpaceOfConditionA hγ),
    homeomorphDensitySpaceOfConditionA_image_image,
    MeasureTheory.isNowhereDense_densitySpace_iff_measure_eq_zero,
    image_toDensitySpace, image_ofDensitySpace_preimage]

/-- **Theorem 15 (Part 3b)**: Under Condition (A), `volume A = 0` iff
`toModulusDensitySpace '' A` is meagre (first category) in `ModulusDensitySpace γ`. -/
theorem null_iff_isMeagre_modulusDensitySpace_of_conditionA {γ : ModulusFunction}
    (hγ : SatisfiesConditionA γ) (A : Set ℝ) :
    volume A = 0 ↔ IsMeagre (toModulusDensitySpace (γ := γ) '' A) := by
  rw [← isMeagre_image_iff_of_homeomorph (homeomorphDensitySpaceOfConditionA hγ),
    homeomorphDensitySpaceOfConditionA_image_image,
    MeasureTheory.isMeagre_densitySpace_iff_measure_eq_zero,
    image_toDensitySpace, image_ofDensitySpace_preimage]

/-- **Theorem 15 (Part 3c)**: Under Condition (A), `volume A = 0` iff `A` is closed and
discrete in `ModulusDensitySpace γ`. -/
theorem null_iff_isClosed_and_isModulusDensityDiscrete_of_conditionA {γ : ModulusFunction}
    (hγ : SatisfiesConditionA γ) (A : Set ℝ) :
    volume A = 0 ↔
      (IsClosed (toModulusDensitySpace (γ := γ) '' A) ∧ IsModulusDensityDiscrete γ A) := by
  constructor
  · intro h0
    refine ⟨?_, fun x hxA ↦ ⟨Aᶜ ∪ {x}, ?_, Or.inr rfl, ?_⟩⟩
    · rw [isClosed_modulusDensitySpace_iff, image_toModulusDensitySpace,
        image_ofModulusDensitySpace_preimage,
        isModulusDensityOpen_iff_isDensityOpen_of_conditionA hγ]
      exact MeasureTheory.isDensityOpen_compl_of_measure_eq_zero h0
    · rw [isModulusDensityOpen_iff_isDensityOpen_of_conditionA hγ]
      have hnull : volume (Aᶜ ∪ {x})ᶜ = 0 := measure_mono_null
        (fun y hy ↦ by rw [mem_compl_iff, mem_union, not_or] at hy; exact not_not.1 hy.1) h0
      rw [show Aᶜ ∪ {x} = (Aᶜ ∪ {x})ᶜᶜ by rw [compl_compl]]
      exact MeasureTheory.isDensityOpen_compl_of_measure_eq_zero hnull
    · ext y; simp only [mem_inter_iff, mem_union, mem_compl_iff, mem_singleton_iff]
      exact ⟨fun ⟨h1, hyA⟩ ↦ h1.resolve_left (not_not.2 hyA), fun hyx ↦ ⟨Or.inr hyx, hyx ▸ hxA⟩⟩
  · rintro ⟨hclosed, hdisc⟩
    by_contra hpos
    have hA_meas : NullMeasurableSet A volume := by
      have hc := (isClosed_modulusDensitySpace_iff.1 hclosed).1.compl
      rwa [image_toModulusDensitySpace, image_ofModulusDensitySpace_preimage, compl_compl] at hc
    have hae := (isLowerDensityOperator_modulusDensityPoints_of_conditionA hγ).2.2.2.2.2 A hA_meas
    have hdiff0 : volume (A \ modulusDensityPoints γ A) = 0 := (ae_eq_set.1 hae.symm).1
    have hne : (A ∩ modulusDensityPoints γ A).Nonempty := by
      by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
      refine hpos (measure_mono_null (fun y hyA ↦ ?_) hdiff0)
      by_contra hy_not
      have hyD : y ∈ modulusDensityPoints γ A := by by_contra hnotD; exact hy_not ⟨hyA, hnotD⟩
      have hmem : y ∈ A ∩ modulusDensityPoints γ A := ⟨hyA, hyD⟩
      rw [hemp] at hmem; exact notMem_empty y hmem
    obtain ⟨x, hxA, hxDA⟩ := hne
    obtain ⟨U, hU_open, hxU, hUA⟩ := hdisc x hxA
    have hxDUA : x ∈ modulusDensityPoints γ (U ∩ A) := by
      rw [modulusDensityPoints_inter]; exact ⟨hU_open.2 hxU, hxDA⟩
    have hnull_sing : ({x} : Set ℝ) =ᵐ[volume] ∅ :=
      ae_eq_set.2 ⟨by simp, by rw [sdiff_eq_empty.2 (empty_subset _), measure_empty]⟩
    rw [hUA, modulusDensityPoints_congr_ae γ hnull_sing, modulusDensityPoints_empty] at hxDUA
    exact notMem_empty x hxDUA

/-- **Theorem 15 (Part 3, ideal equality)**: Under Condition (A), the four ideals of null sets,
`τ_γ`-nowhere dense sets, `τ_γ`-meagre sets, and `τ_γ`-closed discrete sets coincide. -/
theorem modulusDensityIdeals_eq_of_conditionA {γ : ModulusFunction}
    (hγ : SatisfiesConditionA γ) :
    ({A : Set ℝ | volume A = 0} =
      {A : Set ℝ | IsNowhereDense (toModulusDensitySpace (γ := γ) '' A)}) ∧
    ({A : Set ℝ | IsNowhereDense (toModulusDensitySpace (γ := γ) '' A)} =
      {A : Set ℝ | IsMeagre (toModulusDensitySpace (γ := γ) '' A)}) ∧
    ({A : Set ℝ | IsMeagre (toModulusDensitySpace (γ := γ) '' A)} =
      {A : Set ℝ | IsClosed (toModulusDensitySpace (γ := γ) '' A) ∧
        IsModulusDensityDiscrete γ A}) :=
  ⟨Set.ext fun A ↦ null_iff_isNowhereDense_modulusDensitySpace_of_conditionA hγ A,
   Set.ext fun A ↦ (null_iff_isNowhereDense_modulusDensitySpace_of_conditionA hγ A).symm.trans
     (null_iff_isMeagre_modulusDensitySpace_of_conditionA hγ A),
   Set.ext fun A ↦ (null_iff_isMeagre_modulusDensitySpace_of_conditionA hγ A).symm.trans
     (null_iff_isClosed_and_isModulusDensityDiscrete_of_conditionA hγ A)⟩

/-- **Corollary 2**: Under Condition (A), `cl_{τ_γ}(A) ~ A` for every Lebesgue measurable
set `A`. -/
theorem closure_modulusDensitySpace_ae_eq_of_conditionA {γ : ModulusFunction}
    (hγ : SatisfiesConditionA γ) {A : Set ℝ} (hA : NullMeasurableSet A volume) :
    ofModulusDensitySpace (γ := γ) ''
        closure (toModulusDensitySpace (γ := γ) '' A) =ᵐ[volume] A := by
  let S : Set (ModulusDensitySpace γ) := toModulusDensitySpace (γ := γ) '' A
  have hS_compl : Sᶜ = toModulusDensitySpace (γ := γ) '' Aᶜ := by
    dsimp only [S]; rw [image_toModulusDensitySpace, image_toModulusDensitySpace, preimage_compl]
  have hint := interior_modulusDensitySpace_ae_eq_of_conditionA hγ hA.compl
  rw [← hS_compl] at hint
  have hcomp := hint.compl
  rwa [← (ofModulusDensitySpace (γ := γ)).image_compl,
    ← show closure S = (interior Sᶜ)ᶜ by rw [interior_compl, compl_compl], compl_compl] at hcomp

end InteriorRegularOpenIdeals

/-! ### Theorem 16 (Disproof) and Corollary 3 (Non-Metrizability) -/

section RegularityAndNonMetrizability

private noncomputable def dyadicShell (x₀ : ℝ) (n : ℕ) : Set ℝ :=
  Icc (x₀ - (1 / 2 : ℝ) ^ n) (x₀ + (1 / 2 : ℝ) ^ n) \
    Ioo (x₀ - (1 / 2 : ℝ) ^ (n + 1)) (x₀ + (1 / 2 : ℝ) ^ (n + 1))

private noncomputable def thickDyadicShell (x₀ : ℝ) (n : ℕ) : Set ℝ :=
  Ioo (x₀ - 2 * (1 / 2 : ℝ) ^ n) (x₀ + 2 * (1 / 2 : ℝ) ^ n) \
    Icc (x₀ - (1 / 2 : ℝ) ^ (n + 2)) (x₀ + (1 / 2 : ℝ) ^ (n + 2))

private lemma isOpen_thickDyadicShell (x₀ : ℝ) (n : ℕ) : IsOpen (thickDyadicShell x₀ n) :=
  isOpen_Ioo.sdiff isClosed_Icc

private lemma dyadicShell_subset_thickDyadicShell (x₀ : ℝ) (n : ℕ) :
    dyadicShell x₀ n ⊆ thickDyadicShell x₀ n := by
  rintro y ⟨hy1, hy2⟩
  have hp : 0 < (1 / 2 : ℝ) ^ n := by positivity
  refine ⟨⟨by linarith [hy1.1], by linarith [hy1.2]⟩, fun hy3 ↦ hy2 ?_⟩
  have hpow : (1 / 2 : ℝ) ^ (n + 2) < (1 / 2 : ℝ) ^ (n + 1) := by
    rw [pow_succ']; linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (n + 1)]
  exact ⟨by linarith [hy3.1], by linarith [hy3.2]⟩

private lemma exists_dyadicShell_of_abs_lt_one {x₀ y : ℝ} (hy0 : 0 < |y - x₀|)
    (hy1 : |y - x₀| < 1) : ∃ n : ℕ, y ∈ dyadicShell x₀ n := by
  have hlim : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim |y - x₀| hy0
  have hN_lt : (1 / 2 : ℝ) ^ (N + 1) < |y - x₀| := by
    have := hN N le_rfl; rwa [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at this
  classical
  let P : ℕ → Prop := fun k ↦ (1 / 2 : ℝ) ^ (k + 1) < |y - x₀|
  let n := Nat.find (⟨N, hN_lt⟩ : ∃ k, P k)
  have hn_low : (1 / 2 : ℝ) ^ (n + 1) < |y - x₀| := Nat.find_spec (⟨N, hN_lt⟩ : ∃ k, P k)
  have hn_high : |y - x₀| ≤ (1 / 2 : ℝ) ^ n := by
    rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
    · rw [hn0, pow_zero]; exact hy1.le
    · have hmin : ¬ ((1 / 2 : ℝ) ^ (n - 1 + 1) < |y - x₀|) :=
        Nat.find_min (⟨N, hN_lt⟩ : ∃ k, P k) (Nat.sub_lt hn_pos zero_lt_one)
      rw [Nat.sub_add_cancel hn_pos] at hmin; exact not_lt.1 hmin
  refine ⟨n, ?_, fun hy_ioo ↦ ?_⟩
  · rw [abs_sub_le_iff] at hn_high; exact ⟨by linarith [hn_high.2], by linarith [hn_high.1]⟩
  · have habs : |y - x₀| < (1 / 2 : ℝ) ^ (n + 1) :=
      abs_sub_lt_iff.2 ⟨by linarith [hy_ioo.2], by linarith [hy_ioo.1]⟩
    linarith

/-- **Lusin–Menchoff regularity of `ModulusDensitySpace idModulus`**: the classical Lebesgue
density topology on `ℝ` is regular (`RegularSpace`), refuting Theorem 16 (`main.tex:1119–1126`).
-/
theorem regularSpace_modulusDensitySpace_idModulus :
    RegularSpace (ModulusDensitySpace idModulus) := by
  rw [regularSpace_iff]; intro F x hF hxF
  let F₀ : Set ℝ := ofModulusDensitySpace '' F
  let x₀ : ℝ := ofModulusDensitySpace x
  have hx₀F₀ : x₀ ∉ F₀ := fun ⟨z, hzF, hzx⟩ ↦ hxF (ofModulusDensitySpace_inj.1 hzx ▸ hzF)
  have hF₀_open : IsDensityOpen volume F₀ᶜ :=
    isModulusDensityOpen_imp_isDensityOpen (isClosed_modulusDensitySpace_iff.1 hF)
  have hF₀_meas : NullMeasurableSet F₀ volume := by simpa only [compl_compl] using hF₀_open.1.compl
  have hx₀_dens : x₀ ∈ TauCeti.essentialInterior volume F₀ᶜ := hF₀_open.2 hx₀F₀
  rw [TauCeti.mem_essentialInterior, ← mem_modulusDensityPoints_idModulus_iff_hasDensityAt_one
    hF₀_open.1, mem_modulusDensityPoints, compl_compl] at hx₀_dens
  have hshell_fin : ∀ n : ℕ, volume (F₀ ∩ dyadicShell x₀ n) ≠ ∞ := by
    intro n
    have hsub : F₀ ∩ dyadicShell x₀ n ⊆ Icc (x₀ - 1) (x₀ + 1) := by
      rintro y ⟨_, hyS⟩
      have hpow : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      exact ⟨by linarith [hyS.1.1], by linarith [hyS.1.2]⟩
    exact ((measure_mono hsub).trans_lt (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
  have hexG : ∀ n : ℕ, ∃ G : Set ℝ, IsOpen G ∧ F₀ ∩ dyadicShell x₀ n ⊆ G ∧
      volume G ≤ volume (F₀ ∩ dyadicShell x₀ n) + ENNReal.ofReal ((1 / 4 : ℝ) ^ (n + 1)) := by
    intro n
    obtain ⟨G, h1, h2, h3⟩ := Set.exists_isOpen_lt_add (F₀ ∩ dyadicShell x₀ n) (hshell_fin n)
      (ENNReal.ofReal_pos.2 (pow_pos (by norm_num : (0 : ℝ) < 1 / 4) (n + 1))).ne'
    exact ⟨G, h2, h1, h3.le⟩
  choose G hG_open hFG hG_vol using hexG
  let W : Set ℝ := ⋃ n : ℕ, G n ∩ thickDyadicShell x₀ n
  have hW_open : IsOpen W := isOpen_iUnion fun n ↦ (hG_open n).inter (isOpen_thickDyadicShell x₀ n)
  let U₀ : Set ℝ := W ∪ {y : ℝ | 1 / 2 < |y - x₀|}
  have hU₀_open : IsOpen U₀ :=
    hW_open.union (isOpen_lt continuous_const (continuous_id.sub continuous_const).abs)
  have hF₀_U₀ : F₀ ⊆ U₀ := by
    intro y hyF₀
    have hy_pos : 0 < |y - x₀| := abs_pos.2 (sub_ne_zero.2 fun h ↦ hx₀F₀ (h ▸ hyF₀))
    by_cases hy_half : 1 / 2 < |y - x₀|
    · exact Or.inr hy_half
    · obtain ⟨n, hyn⟩ := exists_dyadicShell_of_abs_lt_one hy_pos (by linarith)
      exact Or.inl
        (mem_iUnion.2 ⟨n, hFG n ⟨hyF₀, hyn⟩, dyadicShell_subset_thickDyadicShell x₀ n hyn⟩)
  have hx₀_U₀c : x₀ ∈ TauCeti.essentialInterior volume U₀ᶜ := by
    rw [TauCeti.mem_essentialInterior, ← mem_modulusDensityPoints_idModulus_iff_hasDensityAt_one
      hU₀_open.isClosed_compl.measurableSet.nullMeasurableSet,
      mem_modulusDensityPoints, compl_compl]
    have hbound : ∀ᶠ α in 𝓝[>] (0 : ℝ),
        volume.real (Ioo (x₀ - α) (x₀ + α) ∩ U₀) / (2 * α) ≤
          3 * (volume.real (Ioo (x₀ - α) (x₀ + α) ∩ F₀) / (2 * α)) + 4 * α := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with α ⟨hα0, hα_half⟩
      have hinter_W : Ioo (x₀ - α) (x₀ + α) ∩ U₀ = Ioo (x₀ - α) (x₀ + α) ∩ W := by
        ext y; simp only [U₀, mem_inter_iff, mem_union, mem_ofPred_eq, mem_Ioo]
        exact ⟨fun ⟨⟨h1, h2⟩, hW⟩ ↦ ⟨⟨h1, h2⟩, hW.resolve_right fun hF ↦ by
          have habs : |y - x₀| < α := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩; linarith⟩,
          fun ⟨hI, hW⟩ ↦ ⟨hI, Or.inl hW⟩⟩
      have hex_k : ∃ k : ℕ, (1 / 2 : ℝ) ^ (k + 1) ≤ α ∧ α < (1 / 2 : ℝ) ^ k := by
        have hlim : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim α hα0
        have hN_lt : (1 / 2 : ℝ) ^ N ≤ α := by
          have hN' := hN N le_rfl
          rw [Real.dist_eq, sub_zero, abs_of_pos (pow_pos (by norm_num) N)] at hN'; exact hN'.le
        classical
        let m₀ := Nat.find (⟨N, hN_lt⟩ : ∃ m, (1 / 2 : ℝ) ^ m ≤ α)
        have hm₀ : (1 / 2 : ℝ) ^ m₀ ≤ α := Nat.find_spec (⟨N, hN_lt⟩ : ∃ m, (1 / 2 : ℝ) ^ m ≤ α)
        have hm₀_pos : 0 < m₀ := by
          by_contra h0; simp only [not_lt, nonpos_iff_eq_zero] at h0
          rw [h0, pow_zero] at hm₀; linarith
        refine ⟨m₀ - 1, ?_, lt_of_not_ge (Nat.find_min (⟨N, hN_lt⟩ : ∃ m, (1 / 2 : ℝ) ^ m ≤ α)
          (Nat.sub_lt hm₀_pos zero_lt_one))⟩
        rwa [show m₀ - 1 + 1 = m₀ by omega]
      obtain ⟨k, hk_low, hk_high⟩ := hex_k
      have hk_pos : 1 ≤ k := by
        by_contra h0; simp only [not_le, Nat.lt_one_iff] at h0
        subst h0; rw [pow_zero] at hk_high; linarith
      have hG_diff_vol : ∀ n : ℕ,
          volume (G n \ (F₀ ∩ dyadicShell x₀ n)) ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ (n + 1)) := by
        intro n
        have hmeas_S : NullMeasurableSet (F₀ ∩ dyadicShell x₀ n) volume :=
          hF₀_meas.inter (measurableSet_Icc.diff measurableSet_Ioo).nullMeasurableSet
        have hsplit : G n = (G n \ (F₀ ∩ dyadicShell x₀ n)) ∪ (F₀ ∩ dyadicShell x₀ n) := by
          ext y; simp only [Set.mem_sdiff, mem_union]
          exact ⟨fun hyG ↦ by by_cases h : y ∈ F₀ ∩ dyadicShell x₀ n <;> simp [hyG, h],
            fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ hFG n h2)⟩
        have hgv := hG_vol n
        rw [hsplit, measure_union₀ hmeas_S disjoint_sdiff_left.aedisjoint, add_comm] at hgv
        exact (ENNReal.add_le_add_iff_left (hshell_fin n)).1 hgv
      have hcov : Ioo (x₀ - α) (x₀ + α) ∩ W ⊆
          (Ioo (x₀ - α) (x₀ + α) ∩ F₀) ∪ (G (k - 1) \ (F₀ ∩ dyadicShell x₀ (k - 1))) ∪
          (G k \ (F₀ ∩ dyadicShell x₀ k)) ∪
          (⋃ m : ℕ, G (k + 1 + m) \ (F₀ ∩ dyadicShell x₀ (k + 1 + m))) := by
        rintro y ⟨hyI, hyW⟩; obtain ⟨n, hyGn, hyOn⟩ := mem_iUnion.1 hyW
        have hn_ge : k - 1 ≤ n := by
          by_contra hlt
          have hpow : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ (n + 2) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          exact hyOn.2 ⟨by linarith [hyI.1], by linarith [hyI.2]⟩
        rcases eq_or_lt_of_le hn_ge with rfl | hgt1
        · by_cases hyFS : y ∈ F₀ ∩ dyadicShell x₀ (k - 1)
          · exact Or.inl (Or.inl (Or.inl ⟨hyI, hyFS.1⟩))
          · exact Or.inl (Or.inl (Or.inr ⟨hyGn, hyFS⟩))
        · rcases eq_or_lt_of_le (by omega : k ≤ n) with rfl | hgt2
          · by_cases hyFS : y ∈ F₀ ∩ dyadicShell x₀ k
            · exact Or.inl (Or.inl (Or.inl ⟨hyI, hyFS.1⟩))
            · exact Or.inl (Or.inr ⟨hyGn, hyFS⟩)
          · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (by omega : k + 1 ≤ n)
            by_cases hyFS : y ∈ F₀ ∩ dyadicShell x₀ (k + 1 + m)
            · exact Or.inl (Or.inl (Or.inl ⟨hyI, hyFS.1⟩))
            · exact Or.inr (mem_iUnion.2 ⟨m, hyGn, hyFS⟩)
      have hquarter_k : (1 / 4 : ℝ) ^ k ≤ 4 * α ^ 2 := by
        have hq : (1 / 4 : ℝ) ^ k = ((1 / 2 : ℝ) ^ k) ^ 2 := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        have h1 : (1 / 2 : ℝ) ^ k = 2 * (1 / 2 : ℝ) ^ (k + 1) := by ring
        have hsq : ((1 / 2 : ℝ) ^ k) ^ 2 ≤ (2 * α) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        have h4 : (2 * α) ^ 2 = 4 * α ^ 2 := by ring
        linarith
      have htsum_tail : volume (⋃ m : ℕ, G (k + 1 + m) \ (F₀ ∩ dyadicShell x₀ (k + 1 + m))) ≤
          ENNReal.ofReal (3 * α ^ 2) := by
        have hterm : ∀ m : ℕ,
            volume (G (k + 1 + m) \ (F₀ ∩ dyadicShell x₀ (k + 1 + m))) ≤
              ENNReal.ofReal (((1 / 4 : ℝ) ^ (k + 1)) * ((1 / 4 : ℝ) ^ m)) := by
          intro m; refine (hG_diff_vol (k + 1 + m)).trans (ENNReal.ofReal_le_ofReal ?_)
          rw [show k + 1 + m + 1 = (k + 1) + (m + 1) by omega, pow_add]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity)
        refine (measure_iUnion_le _).trans ((tsum_le_tsum (fun m ↦ hterm m)).trans ?_)
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
          ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        have hgeom : (1 / 4 : ℝ) ^ (k + 1) * (1 - 1 / 4)⁻¹ ≤ (1 / 3) * ((1 / 4 : ℝ) ^ k) := by
          rw [pow_succ']; norm_num; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) k]
        nlinarith [sq_nonneg α]
      have htot_vol : volume (Ioo (x₀ - α) (x₀ + α) ∩ W) ≤
          volume (Ioo (x₀ - α) (x₀ + α) ∩ F₀) + ENNReal.ofReal (8 * α ^ 2) := by
        have hb1 : volume (G (k - 1) \ (F₀ ∩ dyadicShell x₀ (k - 1))) ≤
            ENNReal.ofReal (4 * α ^ 2) :=
          (hG_diff_vol (k - 1)).trans (ENNReal.ofReal_le_ofReal
            (by rw [Nat.sub_add_cancel hk_pos]; exact hquarter_k))
        have hb2 : volume (G k \ (F₀ ∩ dyadicShell x₀ k)) ≤ ENNReal.ofReal (α ^ 2) :=
          (hG_diff_vol k).trans (ENNReal.ofReal_le_ofReal (by rw [pow_succ']; linarith))
        calc
          volume (Ioo (x₀ - α) (x₀ + α) ∩ W)
            ≤ volume (((Ioo (x₀ - α) (x₀ + α) ∩ F₀) ∪ (G (k - 1) \ (F₀ ∩ dyadicShell x₀ (k - 1))) ∪
                (G k \ (F₀ ∩ dyadicShell x₀ k))) ∪
                (⋃ m : ℕ, G (k + 1 + m) \ (F₀ ∩ dyadicShell x₀ (k + 1 + m)))) :=
              measure_mono hcov
          _ ≤ volume ((Ioo (x₀ - α) (x₀ + α) ∩ F₀) ∪ (G (k - 1) \ (F₀ ∩ dyadicShell x₀ (k - 1))) ∪
                (G k \ (F₀ ∩ dyadicShell x₀ k))) +
              volume (⋃ m : ℕ, G (k + 1 + m) \ (F₀ ∩ dyadicShell x₀ (k + 1 + m))) :=
              measure_union_le _ _
          _ ≤ volume ((Ioo (x₀ - α) (x₀ + α) ∩ F₀) ∪ (G (k - 1) \ (F₀ ∩ dyadicShell x₀ (k - 1)))) +
              volume (G k \ (F₀ ∩ dyadicShell x₀ k)) + ENNReal.ofReal (3 * α ^ 2) := by
              gcongr; exact measure_union_le _ _
          _ ≤ volume (Ioo (x₀ - α) (x₀ + α) ∩ F₀) +
              volume (G (k - 1) \ (F₀ ∩ dyadicShell x₀ (k - 1))) +
              ENNReal.ofReal (α ^ 2) + ENNReal.ofReal (3 * α ^ 2) := by
              gcongr; exact measure_union_le _ _
          _ ≤ volume (Ioo (x₀ - α) (x₀ + α) ∩ F₀) + ENNReal.ofReal (4 * α ^ 2) +
              ENNReal.ofReal (α ^ 2) + ENNReal.ofReal (3 * α ^ 2) := by gcongr
          _ = volume (Ioo (x₀ - α) (x₀ + α) ∩ F₀) + ENNReal.ofReal (8 * α ^ 2) := by
              rw [add_assoc, add_assoc, ← ENNReal.ofReal_add (sq_nonneg α) (by positivity),
                ← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
      rw [hinter_W]
      have hreal := ENNReal.toReal_mono
        (ENNReal.add_ne_top.2 ⟨volume_Ioo_inter_ne_top x₀ α F₀, ENNReal.ofReal_ne_top⟩) htot_vol
      rw [ENNReal.toReal_add (volume_Ioo_inter_ne_top x₀ α F₀) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by positivity)] at hreal
      have h2α_pos : 0 < 2 * α := by linarith
      calc
        volume.real (Ioo (x₀ - α) (x₀ + α) ∩ W) / (2 * α)
          ≤ (volume.real (Ioo (x₀ - α) (x₀ + α) ∩ F₀) + 8 * α ^ 2) / (2 * α) :=
            div_le_div_of_nonneg_right hreal h2α_pos.le
        _ = volume.real (Ioo (x₀ - α) (x₀ + α) ∩ F₀) / (2 * α) + 4 * α := by
            field_simp [hα0.ne']; ring
        _ ≤ 3 * (volume.real (Ioo (x₀ - α) (x₀ + α) ∩ F₀) / (2 * α)) + 4 * α := by
            linarith [div_nonneg (measureReal_nonneg (μ := volume)
              (s := Ioo (x₀ - α) (x₀ + α) ∩ F₀)) h2α_pos.le]
    have hrhs_lim : Tendsto (fun α : ℝ ↦
        3 * (volume.real (Ioo (x₀ - α) (x₀ + α) ∩ F₀) / (2 * α)) + 4 * α) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun α : ℝ ↦ (4 : ℝ) * α) (𝓝 (0 : ℝ)) (𝓝 ((4 : ℝ) * 0)) :=
        tendsto_const_nhds.mul tendsto_id
      rw [mul_zero] at h0
      simpa using (hx₀_dens.const_mul 3).add (h0.mono_left nhdsWithin_le_nhds)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_lim
      (Eventually.of_forall fun α ↦ by
        by_cases hα : 0 ≤ α
        · simp only [idModulus_apply]; exact div_nonneg measureReal_nonneg (by linarith)
        · simp [Ioo_eq_empty (by linarith : ¬ (x₀ - α < x₀ + α))]) hbound
  let V₀ : Set ℝ := TauCeti.essentialInterior volume U₀ᶜ ∩ F₀ᶜ
  have hV₀_open : IsModulusDensityOpen idModulus V₀ := by
    rw [isModulusDensityOpen_iff_isDensityOpen_of_conditionA satisfiesConditionA_idModulus]
    exact (MeasureTheory.isDensityOpen_essentialInterior
      hU₀_open.isClosed_compl.measurableSet.nullMeasurableSet).inter hF₀_open
  have hdisj_UV : Disjoint U₀ V₀ := disjoint_left.2 fun y hyU hyV ↦ by
    have hy_cl : y ∈ closure U₀ᶜ := TauCeti.essentialInterior_subset_closure hyV.1
    rw [hU₀_open.isClosed_compl.closure_eq] at hy_cl; exact hy_cl hyU
  exact disjoint_of_disjoint_of_mem
    (disjoint_left.2 fun z hzU hzV ↦ disjoint_left.1 hdisj_UV hzU hzV)
    ((isOpen_ofModulusDensitySpace_preimage_iff.2
      (isModulusDensityOpen_of_isOpen idModulus hU₀_open)).mem_nhdsSet.2
      fun z hzF ↦ hF₀_U₀ (mem_image_of_mem _ hzF))
    ((isOpen_ofModulusDensitySpace_preimage_iff.2 hV₀_open).mem_nhds ⟨hx₀_U₀c, hx₀F₀⟩)

theorem regularSpace_modulusDensitySpace_of_conditionA {γ : ModulusFunction}
    (hγ : SatisfiesConditionA γ) : RegularSpace (ModulusDensitySpace γ) := by
  have _ := regularSpace_modulusDensitySpace_idModulus
  exact ((homeomorphDensitySpaceOfConditionA hγ).trans
    (homeomorphDensitySpaceOfConditionA satisfiesConditionA_idModulus).symm).isInducing.regularSpace

/-- **Theorem 16 (Concrete counterexample on `ℚ \ {0}` and `0`)**: For `γ = idModulus`, the
`τ_γ`-closed set `ℚ \ {0}` and `0 ∉ ℚ \ {0}` can be separated by disjoint `τ_γ`-open sets,
refuting the proof and statement of Theorem 16 (`main.tex:1119–1126`). -/
theorem exists_separation_ratDiffZero_zero_idModulus :
    ∃ U V : Set ℝ, IsModulusDensityOpen idModulus U ∧ IsModulusDensityOpen idModulus V ∧
      (Set.range ((↑) : ℚ → ℝ) \ {0}) ⊆ U ∧ (0 : ℝ) ∈ V ∧ Disjoint U V := by
  let Q₀ : Set ℝ := Set.range ((↑) : ℚ → ℝ) \ {0}
  have hQ₀_closed : IsClosed (toModulusDensitySpace (γ := idModulus) '' Q₀) :=
    isClosed_modulusDensitySpace_of_countable idModulus
      (((Set.countable_range ((↑) : ℚ → ℝ)).mono sdiff_subset).image _)
  have h0_notMem : toModulusDensitySpace (γ := idModulus) (0 : ℝ) ∉
      toModulusDensitySpace (γ := idModulus) '' Q₀ := by simp [Q₀]
  obtain ⟨U', ⟨hU'_open, hQ₀_U'⟩, V', ⟨h0_V', hV'_open⟩, hdisj'⟩ :=
    ((hasBasis_nhdsSet _).disjoint_iff (nhds_basis_opens _)).1
      (regularSpace_modulusDensitySpace_idModulus.regular hQ₀_closed h0_notMem)
  refine ⟨ofModulusDensitySpace '' U', ofModulusDensitySpace '' V',
    isOpen_modulusDensitySpace_iff.1 hU'_open, isOpen_modulusDensitySpace_iff.1 hV'_open,
    fun y hyQ₀ ↦ ⟨toModulusDensitySpace (γ := idModulus) y, hQ₀_U' (mem_image_of_mem _ hyQ₀), rfl⟩,
    ⟨toModulusDensitySpace (γ := idModulus) 0, h0_V', rfl⟩, disjoint_left.2 ?_⟩
  rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, hzeq⟩
  exact disjoint_left.1 hdisj' hz₁ (ofModulusDensitySpace_inj.1 hzeq ▸ hz₂)

theorem not_forall_not_regularSpace_modulusDensitySpace :
    ¬ (∀ γ : ModulusFunction, ¬ RegularSpace (ModulusDensitySpace γ)) :=
  fun h ↦ h idModulus regularSpace_modulusDensitySpace_idModulus

/-- **Corollary 3**: For every modulus function `γ`, `ModulusDensitySpace γ` is not
metrizable. -/
theorem not_metrizableSpace_modulusDensitySpace (γ : ModulusFunction) :
    ¬ TopologicalSpace.MetrizableSpace (ModulusDensitySpace γ) := by
  intro hmet
  let _ : UniformSpace (ModulusDensitySpace γ) :=
    TopologicalSpace.pseudoMetrizableSpaceUniformity (ModulusDensitySpace γ)
  let x₀ : ModulusDensitySpace γ := toModulusDensitySpace (γ := γ) 0
  obtain ⟨B, hB⟩ := (𝓝 x₀).exists_antitone_basis
  have hnot_sing : ∀ n : ℕ, (B n \ {x₀}).Nonempty := by
    intro n; rw [nonempty_iff_ne_empty, ne_eq, sdiff_eq_empty]; intro hsub
    obtain ⟨U, hU_sub, hU_open, hx₀U⟩ :=
      _root_.mem_nhds_iff.1 (Filter.mem_of_superset (hB.1.mem_of_mem trivial) hsub)
    rw [Subset.antisymm hU_sub (singleton_subset_iff.2 hx₀U), isOpen_modulusDensitySpace_iff,
      image_singleton] at hU_open
    have h0D : (0 : ℝ) ∈ modulusDensityPoints γ ({0} : Set ℝ) := hU_open.2 rfl
    rw [mem_modulusDensityPoints] at h0D
    have h1 : Tendsto (fun α : ℝ ↦
        γ (volume.real (Ioo ((0 : ℝ) - α) ((0 : ℝ) + α) ∩ ({0} : Set ℝ)ᶜ)) / γ (2 * α))
        (𝓝[>] 0) (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
      have hvol : volume (Ioo ((0 : ℝ) - α) ((0 : ℝ) + α) ∩ ({0} : Set ℝ)ᶜ) =
          ENNReal.ofReal (2 * α) := by
        rw [show Ioo ((0 : ℝ) - α) ((0 : ℝ) + α) ∩ ({0} : Set ℝ)ᶜ = Ioo (-α) α \ {0} by
          ext y; simp [Set.mem_sdiff], measure_sdiff_null (measure_singleton 0), Real.volume_Ioo,
          show α - -α = 2 * α by ring]
      simp only [measureReal_def, hvol, ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * α)]
      exact (div_self (γ.pos_of_pos (by linarith : 0 < 2 * α)).ne').symm
    exact zero_ne_one (tendsto_nhds_unique h0D h1)
  let f : ℕ → ModulusDensitySpace γ := fun n ↦ (hnot_sing n).some
  have hx₀_cl : x₀ ∈ closure (range f) := by
    rw [mem_closure_iff_nhds]; intro V hV
    obtain ⟨n, _, hnV⟩ := hB.1.mem_iff.1 hV
    exact ⟨f n, hnV (hnot_sing n).some_mem.1, mem_range_self n⟩
  rw [(isClosed_modulusDensitySpace_of_countable γ (countable_range f)).closure_eq] at hx₀_cl
  obtain ⟨n, hn⟩ := hx₀_cl; exact (hnot_sing n).some_mem.2 hn

end RegularityAndNonMetrizability

end Papers.arxiv_2604_13626
