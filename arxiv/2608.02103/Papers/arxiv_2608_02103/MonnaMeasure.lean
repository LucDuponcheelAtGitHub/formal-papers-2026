module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Erik Bradley, Paulina Halwas, Ell
   Ari Nitsche, Ángel Morán Ledezma, "$p$-Adic Diffusion and Random Walks on $[0, 1]$",
   arXiv:2608.02103, https://arxiv.org/abs/2608.02103. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2608_02103.MonnaMap
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
public import TauCeti.MeasureTheory.Measure.Mod0MeasureIso

import PaperLib.NumberTheory.Padics.DigitPeriodicity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Haar-to-Lebesgue Measure Isometry via the Monna Map

Formalizes Section 2 (`Haar2Lebesgue`, Remark `isometry`) of Bradley, Halwas, Nitsche, and Morán
Ledezma, *"$p$-Adic Diffusion and Random Walks on $[0, 1]$"* (`arXiv:2608.02103v2`), under standard
Lean axioms:

- Normalized Haar measures `padicIntHaar` on $\mathbb{Z}_p$ and `padicHaar` on $\mathbb{Q}_p$.
- Measure-preserving maps `measurePreserving_monnaInt` and `measurePreserving_monnaMap`, and
  measurable right-inverses `monnaIntInv`, `monnaMapInv`.
- Mod-zero measure isomorphisms `monnaMod0MeasureIso`, `monnaRealMod0MeasureIso` and $L^2$ unitary
  pullbacks `monnaPullbackLIE`, `monnaPullbackRealLIE`.
-/

public section

namespace Papers.arxiv_2608_02103

open scoped unitInterval ENNReal NNReal
open MeasureTheory

noncomputable section

private lemma hp1 (p : ℕ) [Fact p.Prime] : (1 : ℝ) < p := by
  exact_mod_cast (Fact.out : p.Prime).one_lt
private lemma hp0 (p : ℕ) [Fact p.Prime] : (0 : ℝ) < p := zero_lt_one.trans (hp1 p)
private lemma hpQ0 (p : ℕ) [Fact p.Prime] : (p : ℚ_[p]) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
private lemma pQ_cancel (p : ℕ) [Fact p.Prime] {a b : ℤ} (h : a + b = 0) (x : ℚ_[p]) :
    (p : ℚ_[p]) ^ a * ((p : ℚ_[p]) ^ b * x) = x := by
  rw [← mul_assoc, ← zpow_add₀ (hpQ0 p), h, zpow_zero, one_mul]

section Haar2Lebesgue

variable (p : ℕ) [Fact p.Prime]

/-- Borel measurable space on `ℚ_[p]`, scoped inside `Papers.«arxiv-2608.02103»`. -/
scoped instance instMeasurableSpacePadic : MeasurableSpace ℚ_[p] := borel ℚ_[p]
/-- Borel space instance on `ℚ_[p]`, scoped inside `Papers.«arxiv-2608.02103»`. -/
scoped instance instBorelSpacePadic : BorelSpace ℚ_[p] := ⟨rfl⟩
/-- Borel measurable space on `ℤ_[p]`, scoped inside `Papers.«arxiv-2608.02103»`. -/
scoped instance instMeasurableSpacePadicInt : MeasurableSpace ℤ_[p] := Subtype.instMeasurableSpace
/-- Borel space instance on `ℤ_[p]`, scoped inside `Papers.«arxiv-2608.02103»`. -/
scoped instance instBorelSpacePadicInt : BorelSpace ℤ_[p] := Subtype.borelSpace _

/-- The unit ball `ℤ_[p]` as a `TopologicalSpace.PositiveCompacts ℚ_[p]`. -/
def padicIntPositiveCompacts : TopologicalSpace.PositiveCompacts ℚ_[p] where
  carrier := Set.range ((↑) : ℤ_[p] → ℚ_[p])
  isCompact' := by
    rw [show Set.range ((↑) : ℤ_[p] → ℚ_[p]) = Metric.closedBall (0 : ℚ_[p]) 1 from by
      ext x; simp [Metric.mem_closedBall, dist_eq_norm, PadicInt.mem_subring_iff]]
    exact isCompact_closedBall 0 1
  interior_nonempty' := by
    rw [PadicInt.isOpenEmbedding_coe.isOpen_range.interior_eq]
    exact ⟨0, 0, rfl⟩

/-- The unique translation-invariant Borel probability measure on `ℤ_[p]`. -/
def padicIntHaar : Measure ℤ_[p] :=
  Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts ℤ_[p])

instance instIsAddHaarMeasurePadicIntHaar : (padicIntHaar p).IsAddHaarMeasure :=
  Measure.isAddHaarMeasure_addHaarMeasure _

/-- `padicIntHaar p` is a probability measure on `ℤ_[p]`. -/
theorem padicIntHaar_univ : padicIntHaar p Set.univ = 1 := Measure.addHaarMeasure_self

instance instIsProbabilityMeasurePadicIntHaar : IsProbabilityMeasure (padicIntHaar p) :=
  ⟨padicIntHaar_univ p⟩

/-- Normalized additive Haar measure on `ℚ_[p]` giving `ℤ_[p]` mass `1`. -/
def padicHaar : Measure ℚ_[p] := Measure.addHaarMeasure (padicIntPositiveCompacts p)

instance instIsAddHaarMeasurePadicHaar : (padicHaar p).IsAddHaarMeasure :=
  Measure.isAddHaarMeasure_addHaarMeasure _

/-- `padicHaar p` assigns measure `1` to `ℤ_[p] ⊂ ℚ_[p]`. -/
theorem padicHaar_range_padicInt : padicHaar p (Set.range ((↑) : ℤ_[p] → ℚ_[p])) = 1 :=
  Measure.addHaarMeasure_self

private lemma padicHaar_comap_coeHom :
    (padicHaar p).comap (⇑(PadicInt.Coe.ringHom (p := p))) = padicIntHaar p := by
  have : SecondCountableTopology ℚ_[p] := secondCountable_of_proper
  let ι : ℤ_[p] →+ ℚ_[p] := PadicInt.Coe.ringHom.toAddMonoidHom
  have hι : Topology.IsOpenEmbedding ι := PadicInt.isOpenEmbedding_coe
  have : ((padicHaar p).comap ι).IsAddHaarMeasure :=
    Measure.IsAddHaarMeasure.comap (mH := ContinuousAdd.measurableAdd) (padicHaar p) hι
  have : IsProbabilityMeasure ((padicHaar p).comap ι) :=
    ⟨by rw [hι.measurableEmbedding.comap_apply, Set.image_univ]; exact padicHaar_range_padicInt p⟩
  exact Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure ((padicHaar p).comap ι) (padicIntHaar p)

/-- Restriction (comap) of `padicHaar p` along `ℤ_[p] ↪ ℚ_[p]` is `padicIntHaar p`. -/
theorem padicHaar_comap_coe : (padicHaar p).comap ((↑) : ℤ_[p] → ℚ_[p]) = padicIntHaar p := by
  have hcoe : ((↑) : ℤ_[p] → ℚ_[p]) = ⇑(PadicInt.Coe.ringHom (p := p)) := rfl
  exact (padicHaar_comap_coeHom p)

/-- Closed balls `{z : ℤ_[p] | ‖z - a‖ ≤ p^(-k)}` have `padicIntHaar` measure `p^(-k)`. -/
theorem padicIntHaar_closedBall (a : ℤ_[p]) (k : ℕ) :
    padicIntHaar p {z : ℤ_[p] | ‖z - a‖ ≤ (p : ℝ) ^ (-(k : ℤ))} = (p : ℝ≥0∞) ^ (-(k : ℤ)) := by
  let B (c : ℤ_[p]) : Set ℤ_[p] := {z : ℤ_[p] | ‖z - c‖ ≤ (p : ℝ) ^ (-(k : ℤ))}
  have hB_eq (c : ℤ_[p]) : padicIntHaar p (B c) = padicIntHaar p (B 0) := by
    rw [show B c = (-c + ·) ⁻¹' B 0 from by ext z; simp [B, sub_eq_add_neg, add_comm],
      measure_preimage_add]
  have hdisj : Pairwise (Function.onFun Disjoint fun b : Fin (p ^ k) ↦ B (b.1 : ℤ_[p])) :=
    fun b₁ b₂ hne ↦ Set.disjoint_left.mpr fun z h1 h2 ↦ hne <| Fin.ext <|
      ((PadicInt.appr_eq_iff_norm_sub_le z b₁.2).mpr h1).symm.trans
        ((PadicInt.appr_eq_iff_norm_sub_le z b₂.2).mpr h2)
  have huniv : (⋃ b : Fin (p ^ k), B (b.1 : ℤ_[p])) = Set.univ :=
    Set.eq_univ_of_forall fun z ↦ Set.mem_iUnion.mpr
      ⟨⟨z.appr k, z.appr_lt k⟩, (PadicInt.appr_eq_iff_norm_sub_le z (z.appr_lt k)).mp rfl⟩
  have hsum : (∑ b : Fin (p ^ k), padicIntHaar p (B (b.1 : ℤ_[p]))) = 1 := by
    rw [← tsum_fintype (L := .unconditional _),
      ← measure_iUnion hdisj (fun _ ↦ show MeasurableSet (Metric.closedBall _ _) from
        measurableSet_closedBall), huniv, padicIntHaar_univ]
  have hprod : (p : ℝ≥0∞) ^ (k : ℤ) * padicIntHaar p (B 0) = 1 := by
    simpa [hB_eq, Finset.sum_const, Fintype.card_fin, zpow_natCast] using hsum
  have hp0' : (p : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  calc padicIntHaar p (B a) = padicIntHaar p (B 0) := hB_eq a
    _ = (p : ℝ≥0∞) ^ (-(k : ℤ)) * ((p : ℝ≥0∞) ^ (k : ℤ) * padicIntHaar p (B 0)) := by
        rw [← mul_assoc, ← ENNReal.zpow_add hp0' (ENNReal.natCast_ne_top p), neg_add_cancel,
          zpow_zero, one_mul]
    _ = (p : ℝ≥0∞) ^ (-(k : ℤ)) := by rw [hprod, mul_one]

/-- `padicIntHaar` assigns measure `0` to every singleton. -/
instance instNullSingletonClassPadicIntHaar : NullSingletonClass (padicIntHaar p) where
  measure_singleton a := le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by
      rw [ENNReal.inv_lt_one]; exact_mod_cast (Fact.out : p.Prime).one_lt))
    (fun k : ℕ ↦ calc padicIntHaar p {a}
        ≤ padicIntHaar p {z : ℤ_[p] | ‖z - a‖ ≤ (p : ℝ) ^ (-(k : ℤ))} :=
          measure_mono (Set.singleton_subset_iff.mpr (by simp))
      _ = ((p : ℝ≥0∞)⁻¹) ^ k := by
          rw [padicIntHaar_closedBall p a k, ENNReal.zpow_neg, zpow_natCast,
            ENNReal.inv_pow])) bot_le

/-- `padicHaar` assigns measure `0` to every singleton. -/
instance instNullSingletonClassPadicHaar : NullSingletonClass (padicHaar p) where
  measure_singleton x := by
    rw [show ({x} : Set ℚ_[p]) = (-x + ·) ⁻¹' {(0 : ℚ_[p])} from by ext y; simp [add_comm],
      measure_preimage_add]
    let ι : ℤ_[p] → ℚ_[p] := PadicInt.Coe.ringHom
    have hme : MeasurableEmbedding ι :=
      (PadicInt.isOpenEmbedding_coe (p := p)).measurableEmbedding
    have h0 : ({(0 : ℚ_[p])} : Set ℚ_[p]) = ι '' {(0 : ℤ_[p])} := by
      ext y; simp only [Set.mem_singleton_iff, Set.mem_image]
      exact ⟨fun hy ↦ ⟨0, rfl, hy ▸ rfl⟩, fun ⟨_, hz, hy⟩ ↦ by subst hz hy; rfl⟩
    rw [h0, ← hme.comap_apply (padicHaar p) {(0 : ℤ_[p])}, padicHaar_comap_coeHom p,
      measure_singleton]

/-- `monnaInt p` is measurable. -/
theorem measurable_monnaInt : Measurable (monnaInt p) :=
  (lipschitzWith_monnaInt p).continuous.measurable

/-- `monnaMap p` is measurable. -/
theorem measurable_monnaMap : Measurable (monnaMap p) :=
  (lipschitzWith_monnaMap p).continuous.measurable

private lemma countable_monnaInt_preimage_singleton (r : I) : (monnaInt p ⁻¹' {r}).Countable := by
  have : Subsingleton {z : ℤ_[p] | monnaInt p z = r ∧ ∀ a : ℕ, 0 < a → z ≠ (a : ℤ_[p])} :=
    ⟨fun ⟨_, hz₁, hn₁⟩ ⟨_, hz₂, hn₂⟩ ↦ Subtype.ext <| by
      rcases eq_or_natCast_of_monnaInt_eq p (hz₁.trans hz₂.symm) with rfl | ⟨a, ha, h⟩ | ⟨a, ha, h⟩
      exacts [rfl, absurd h (hn₁ a ha), absurd h (hn₂ a ha)]⟩
  refine ((Set.countable_univ.image (Subtype.val :
      {z : ℤ_[p] | monnaInt p z = r ∧ ∀ a : ℕ, 0 < a → z ≠ (a : ℤ_[p])} → ℤ_[p])).union
    (Set.countable_range (Nat.cast : ℕ → ℤ_[p]))).mono fun z (hz : monnaInt p z = r) ↦ ?_
  by_cases hn : ∃ a : ℕ, 0 < a ∧ z = (a : ℤ_[p])
  · exact let ⟨a, _, ha⟩ := hn; Or.inr ⟨a, ha.symm⟩
  · push Not at hn; exact Or.inl ⟨⟨z, hz, hn⟩, trivial, rfl⟩

private lemma padicCosetVal_lt {k : ℕ} (b : Fin (p ^ k)) : padicRevDigits p k b.1 < p ^ k := by
  have hne : (monnaInt p (b.1 : ℤ_[p]) : ℝ) ≠ 1 := fun h1 ↦ by
    have hdk := congrArg (fun z : ℤ_[p] ↦ z.digit k) (eq_neg_one_of_monnaInt_eq_one p h1)
    rw [digit_natCast_eq_zero_of_lt p b.2 le_rfl, PadicInt.neg_one_digit] at hdk
    have := (Fact.out : p.Prime).two_le; omega
  exact_mod_cast (div_lt_one (pow_pos (hp0 p) k)).mp
    ((monnaInt_natCast_eq_div p b.2).symm ▸ lt_of_le_of_ne (monnaInt p _).2.2 hne)

private def padicCosetFin (k : ℕ) (b : Fin (p ^ k)) : Fin (p ^ k) :=
  ⟨padicRevDigits p k b.1, padicCosetVal_lt p b⟩

private lemma padicCosetFin_bijective (k : ℕ) : Function.Bijective (padicCosetFin p k) :=
  Finite.injective_iff_bijective.mp fun b₁ b₂ h ↦ Fin.ext <| natCast_eq_of_monnaInt_eq p b₁.2 b₂.2
    (Subtype.ext <| by
      rw [monnaInt_natCast_eq_div p b₁.2, monnaInt_natCast_eq_div p b₂.2]
      exact congrArg (fun n : ℕ ↦ (n : ℝ) / (p : ℝ) ^ k) (congrArg Fin.val h))

private lemma monnaInt_preimage_Iic_dyadic (j k : ℕ) (hj : j ≤ p ^ k) :
    (padicIntHaar p) (monnaInt p ⁻¹' Set.Iic ⟨(j : ℝ) / (p : ℝ) ^ k,
      ⟨by positivity, (div_le_one (pow_pos (hp0 p) k)).mpr (by exact_mod_cast hj)⟩⟩) =
      ENNReal.ofReal ((j : ℝ) / (p : ℝ) ^ k) := by
  let r : I := ⟨(j : ℝ) / (p : ℝ) ^ k,
    ⟨by positivity, (div_le_one (pow_pos (hp0 p) k)).mpr (by exact_mod_cast hj)⟩⟩
  let f := padicCosetFin p k; have hf := padicCosetFin_bijective p k
  let B (b : Fin (p ^ k)) : Set ℤ_[p] := {z : ℤ_[p] | ‖z - (b.1 : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(k : ℤ))}
  have hB_eval (b : Fin (p ^ k)) {z : ℤ_[p]} (hz : z ∈ B b) :
      ((f b).1 : ℝ) / (p : ℝ) ^ k ≤ (monnaInt p z : ℝ) ∧
        (monnaInt p z : ℝ) ≤ (((f b).1 : ℝ) + 1) / (p : ℝ) ^ k := by
    have himg : monnaInt p z ∈ monnaInt p '' B b := ⟨z, hz, rfl⟩
    rw [monnaInt_image_closedBall, PadicInt.appr_natCast, Nat.mod_eq_of_lt b.2,
      monnaInt_natCast_eq_div p b.2] at himg
    refine ⟨himg.1, himg.2.trans_eq ?_⟩
    change (padicRevDigits p k b.1 : ℝ) / (p : ℝ) ^ k + (p : ℝ) ^ (-(k : ℤ)) =
      (((padicRevDigits p k b.1 : ℝ) + 1) / (p : ℝ) ^ k)
    rw [zpow_neg, zpow_natCast, add_div]; ring
  have hdisj : Pairwise (Function.onFun Disjoint B) := fun b₁ b₂ hne ↦
    Set.disjoint_left.mpr fun z h1 h2 ↦ hne <| Fin.ext <|
      ((PadicInt.appr_eq_iff_norm_sub_le z b₁.2).mpr h1).symm.trans
        ((PadicInt.appr_eq_iff_norm_sub_le z b₂.2).mpr h2)
  have hcard : ({b : Fin (p ^ k) | (f b).1 < j}.toFinset).card = j := by
    have hbij : Finset.image (Fin.val ∘ f) {b : Fin (p ^ k) | (f b).1 < j}.toFinset =
        Finset.range j := by
      ext m; simp only [Finset.mem_image, Set.mem_toFinset, Set.mem_ofPred_eq,
        Function.comp_apply, Finset.mem_range]
      exact ⟨fun ⟨_, hb, h⟩ ↦ h ▸ hb, fun hm ↦
        let ⟨b, hb⟩ := hf.surjective ⟨m, lt_of_lt_of_le hm hj⟩
        ⟨b, by rw [show f b = ⟨m, lt_of_lt_of_le hm hj⟩ from hb]; exact hm, congrArg Fin.val hb⟩⟩
    rw [← Finset.card_image_of_injective _ (Fin.val_injective.comp hf.injective), hbij,
      Finset.card_range]
  have hunion : padicIntHaar p (⋃ b ∈ {b : Fin (p ^ k) | (f b).1 < j}, B b) =
      ENNReal.ofReal ((j : ℝ) / (p : ℝ) ^ k) := by
    rw [show (⋃ b ∈ {b : Fin (p ^ k) | (f b).1 < j}, B b) =
        ⋃ b ∈ {b : Fin (p ^ k) | (f b).1 < j}.toFinset, B b by simp,
      measure_biUnion_finset (fun _ _ _ _ h ↦ hdisj h)
        (fun _ _ ↦ show MeasurableSet (Metric.closedBall _ _) from measurableSet_closedBall)]
    simp only [B, padicIntHaar_closedBall, Finset.sum_const, hcard, nsmul_eq_mul]
    rw [ENNReal.ofReal_div_of_pos (pow_pos (hp0 p) k), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (hp0 p).le, ENNReal.ofReal_natCast, div_eq_mul_inv,
      ENNReal.zpow_neg, zpow_natCast]
  have hIic_sub : monnaInt p ⁻¹' Set.Iic r ⊆
      (⋃ b ∈ {b : Fin (p ^ k) | (f b).1 < j}, B b) ∪ monnaInt p ⁻¹' {r} := fun z hz ↦ by
    by_cases hzr : monnaInt p z = r; · exact Or.inr hzr
    let b0 : Fin (p ^ k) := ⟨z.appr k, z.appr_lt k⟩
    have hb0 : z ∈ B b0 := (PadicInt.appr_eq_iff_norm_sub_le z (z.appr_lt k)).mp rfl
    refine Or.inl (Set.mem_biUnion ?_ hb0)
    exact_mod_cast (div_lt_div_iff_of_pos_right (pow_pos (hp0 p) k)).mp
      (lt_of_le_of_lt (hB_eval b0 hb0).1 (lt_of_le_of_ne hz (Subtype.coe_ne_coe.mpr hzr)))
  exact le_antisymm ((measure_mono hIic_sub).trans ((measure_union_le _ _).trans_eq <| by
      rw [hunion, (countable_monnaInt_preimage_singleton p r).measure_zero _, add_zero]))
    (hunion ▸ measure_mono (Set.iUnion₂_subset fun b (hb : (f b).1 < j) z hz ↦
      (hB_eval b hz).2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hb) (by positivity))))

/-- `monnaInt` is measure-preserving from `(ℤ_[p], padicIntHaar p)` to `(I, volume)`. -/
theorem measurePreserving_monnaInt : MeasurePreserving (monnaInt p) (padicIntHaar p) volume := by
  have : SecondCountableTopology ℤ_[p] := secondCountable_of_proper
  refine ⟨measurable_monnaInt p, ?_⟩
  have : IsFiniteMeasure (Measure.map (monnaInt p) (padicIntHaar p)) :=
    ⟨by rw [Measure.map_apply (measurable_monnaInt p) MeasurableSet.univ, Set.preimage_univ,
      padicIntHaar_univ]; exact ENNReal.one_lt_top⟩
  refine Measure.ext_of_Iic _ volume fun y ↦ ?_
  rw [unitInterval.volume_Iic, Measure.map_apply (measurable_monnaInt p) measurableSet_Iic]
  let lo (k : ℕ) : ℕ := ⌊(y : ℝ) * (p : ℝ) ^ k⌋₊
  have hlo_le (k : ℕ) : lo k ≤ p ^ k := (Nat.cast_le (α := ℝ)).mp <|
    (Nat.floor_le (mul_nonneg y.2.1 (pow_nonneg (hp0 p).le k))).trans
      ((mul_le_mul_of_nonneg_right y.2.2 (pow_nonneg (hp0 p).le k)).trans_eq
        (by rw [one_mul, Nat.cast_pow]))
  have hle_meas (k : ℕ) : ENNReal.ofReal ((lo k : ℝ) / (p : ℝ) ^ k) ≤
      padicIntHaar p (monnaInt p ⁻¹' Set.Iic y) := by
    rw [← monnaInt_preimage_Iic_dyadic p (lo k) k (hlo_le k)]
    exact measure_mono (Set.preimage_mono (Set.Iic_subset_Iic.mpr (Subtype.coe_le_coe.mp <|
      (div_le_iff₀ (pow_pos (hp0 p) k)).mpr (Nat.floor_le (mul_nonneg y.2.1 (by positivity))))))
  have hmeas_le (k : ℕ) : padicIntHaar p (monnaInt p ⁻¹' Set.Iic y) ≤
      ENNReal.ofReal ((min (lo k + 1) (p ^ k) : ℕ) / (p : ℝ) ^ k) := by
    rw [← monnaInt_preimage_Iic_dyadic p (min (lo k + 1) (p ^ k)) k (min_le_right _ _)]
    refine measure_mono (Set.preimage_mono (Set.Iic_subset_Iic.mpr (Subtype.coe_le_coe.mp ?_)))
    change (y : ℝ) ≤ ((min (lo k + 1) (p ^ k) : ℕ) : ℝ) / (p : ℝ) ^ k
    rcases le_total (lo k + 1) (p ^ k) with hm | hm
    · rw [min_eq_left hm, Nat.cast_add, Nat.cast_one]
      exact (le_div_iff₀ (pow_pos (hp0 p) k)).mpr (Nat.lt_floor_add_one _).le
    · rw [min_eq_right hm, Nat.cast_pow, div_self (pow_ne_zero k (hp0 p).ne')]; exact y.2.2
  have ht_lo := tendsto_floor_mul_pow_div p y
  have ht_hi : Filter.Tendsto (fun k : ℕ ↦ ((min (lo k + 1) (p ^ k) : ℕ) : ℝ) / (p : ℝ) ^ k)
      Filter.atTop (nhds (y : ℝ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ht_lo
      (h := fun k : ℕ ↦ (y : ℝ) + ((p : ℝ)⁻¹) ^ k) ?_ (fun k ↦ div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (le_min (Nat.le_succ _) (hlo_le k))) (by positivity)) (fun k ↦ ?_)
    · simpa using (tendsto_const_nhds (x := (y : ℝ))).add (tendsto_pow_atTop_nhds_zero_of_lt_one
        (inv_nonneg.mpr (hp0 p).le) (inv_lt_one_of_one_lt₀ (hp1 p)))
    · have hp := pow_pos (hp0 p) k
      have hm : ((min (lo k + 1) (p ^ k) : ℕ) : ℝ) ≤ (lo k : ℝ) + 1 := by
        exact_mod_cast min_le_left (lo k + 1) (p ^ k)
      calc _ ≤ ((lo k : ℝ) + 1) / (p : ℝ) ^ k := div_le_div_of_nonneg_right hm hp.le
        _ = (lo k : ℝ) / (p : ℝ) ^ k + ((p : ℝ) ^ k)⁻¹ := by rw [add_div, one_div]
        _ ≤ (y : ℝ) + ((p : ℝ)⁻¹) ^ k := by
            rw [inv_pow]; exact add_le_add ((div_le_iff₀ hp).mpr
              (Nat.floor_le (mul_nonneg y.2.1 (by positivity)))) le_rfl
  exact le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht_hi) hmeas_le)
    (le_of_tendsto_of_tendsto'
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht_lo) tendsto_const_nhds hle_meas)

private lemma padicHaar_restrict_coset_eq_map (n : ℚ_[p]) :
    (padicHaar p).restrict ((n + ·) '' Set.range ((↑) : ℤ_[p] → ℚ_[p])) =
      Measure.map (fun z : ℤ_[p] ↦ n + PadicInt.Coe.ringHom z) (padicIntHaar p) := by
  let ι : ℤ_[p] → ℚ_[p] := PadicInt.Coe.ringHom
  let ψ : ℤ_[p] → ℚ_[p] := fun z ↦ n + ι z
  have hψ : Measurable ψ :=
    (continuous_const.add (PadicInt.isOpenEmbedding_coe (p := p)).continuous).measurable
  have hme : MeasurableEmbedding ι :=
    (PadicInt.isOpenEmbedding_coe (p := p)).measurableEmbedding
  ext s hs
  rw [Measure.restrict_apply hs, Measure.map_apply hψ hs, ← padicHaar_comap_coeHom p,
    hme.comap_apply (padicHaar p) (ψ ⁻¹' s)]
  have himg : ι '' (ψ ⁻¹' s) =
      (n + ·) ⁻¹' (s ∩ ((n + ·) '' Set.range ι)) := by
    ext y; simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, Set.mem_range, ψ]
    exact ⟨fun ⟨z, hz, hy⟩ ↦ by subst hy; exact ⟨hz, ι z, ⟨z, rfl⟩, rfl⟩,
      fun ⟨hy, _, ⟨z, rfl⟩, hzy⟩ ↦ ⟨z, by rwa [hzy], add_left_cancel hzy⟩⟩
  rw [show Set.range ((↑) : ℤ_[p] → ℚ_[p]) = Set.range ι from rfl, himg, measure_preimage_add]

/-- `monnaMap` is measure-preserving from `(ℚ_[p], padicHaar p)` to
`(ℝ, volume.restrict (Set.Ici 0))`. -/
theorem measurePreserving_monnaMap :
    MeasurePreserving (monnaMap p) (padicHaar p) (volume.restrict (Set.Ici (0 : ℝ))) := by
  have : SecondCountableTopology ℚ_[p] := secondCountable_of_proper
  refine ⟨measurable_monnaMap p, ?_⟩
  let S : Set ℚ_[p] := Set.range ((↑) : ℤ_[p] → ℚ_[p])
  have hS : MeasurableSet S := PadicInt.isOpenEmbedding_coe.isOpen_range.measurableSet
  let D (k : ℕ) : Set ℚ_[p] := ((p : ℚ_[p]) ^ (-(k : ℤ)) * ·) '' S
  let coset (k : ℕ) (a : Fin (p ^ k)) : Set ℚ_[p] :=
    (((p : ℚ_[p]) ^ (-(k : ℤ)) * (a.1 : ℚ_[p])) + ·) '' S
  have hcoset_disj (k : ℕ) : Pairwise (Function.onFun Disjoint (coset k)) :=
    fun a b hne ↦ Set.disjoint_left.mpr fun x ⟨_, ⟨w₁, rfl⟩, h1⟩ ⟨_, ⟨w₂, rfl⟩, h2⟩ ↦ by
      have hmul := congrArg ((p : ℚ_[p]) ^ (k : ℤ) * ·) (h1.trans h2.symm)
      rw [mul_add, mul_add, pQ_cancel p (add_neg_cancel _), pQ_cancel p (add_neg_cancel _),
        zpow_natCast] at hmul
      let wi₁ : ℤ_[p] := w₁; let wi₂ : ℤ_[p] := w₂
      have hZ : (a.1 : ℤ_[p]) + (p : ℤ_[p]) ^ k * wi₁ = (b.1 : ℤ_[p]) + (p : ℤ_[p]) ^ k * wi₂ :=
        Subtype.ext <| by simpa using hmul
      have hnorm : ‖(a.1 : ℤ_[p]) - (b.1 : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
        rw [show (a.1 : ℤ_[p]) - (b.1 : ℤ_[p]) = (p : ℤ_[p]) ^ k * (wi₂ - wi₁) from by
          linear_combination hZ, PadicInt.norm_def, PadicInt.coe_mul, PadicInt.coe_pow,
          PadicInt.coe_natCast, norm_mul, norm_pow, Padic.norm_p, inv_pow, ← zpow_natCast,
          ← zpow_neg]
        exact mul_le_of_le_one_right (by positivity) (wi₂ - wi₁).2
      have hap := (PadicInt.appr_eq_iff_norm_sub_le (a.1 : ℤ_[p]) b.2).mpr hnorm
      rw [PadicInt.appr_natCast, Nat.mod_eq_of_lt a.2] at hap; exact hne (Fin.ext hap)
  have hcoset_union (k : ℕ) : (⋃ a : Fin (p ^ k), coset k a) = D k := by
    ext x; simp only [Set.mem_iUnion, Set.mem_image, coset, D, S, Set.mem_range]
    refine ⟨fun ⟨a, _, ⟨w, rfl⟩, hxa⟩ ↦ ?_, fun ⟨_, ⟨w, rfl⟩, hxw⟩ ↦ ?_⟩
    · let wi : ℤ_[p] := w
      refine ⟨((a.1 : ℤ_[p]) + (p : ℤ_[p]) ^ k * wi : ℤ_[p]), ⟨_, rfl⟩, ?_⟩
      simp only [PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast]
      rw [mul_add, ← zpow_natCast (p : ℚ_[p]) k, pQ_cancel p (neg_add_cancel _), hxa]
    · let wi : ℤ_[p] := w
      refine ⟨⟨wi.appr k, wi.appr_lt k⟩, _, ⟨(PadicInt.digitShift (p := p))^[k] wi, rfl⟩, ?_⟩
      have hw := congrArg (Subtype.val : ℤ_[p] → ℚ_[p])
        (PadicInt.eq_appr_add_pow_mul_iterate_digitShift wi k)
      simp only [PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast] at hw
      rw [← hxw, show (wi : ℚ_[p]) = _ from hw, mul_add, ← zpow_natCast (p : ℚ_[p]) k,
        pQ_cancel p (neg_add_cancel _)]
  have hD_univ : (⋃ k : ℕ, D k) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Set.mem_image, D, S, Set.mem_range, Set.mem_univ, iff_true]
    let k := (-x.valuation).toNat
    refine ⟨k, _, ⟨⟨(p : ℚ_[p]) ^ k * x, norm_pow_toNat_neg_valuation_mul_le_one p x⟩, rfl⟩, ?_⟩
    exact by change (p : ℚ_[p]) ^ (-(k : ℤ)) * ((p : ℚ_[p]) ^ k * x) = x
             rw [← zpow_natCast (p : ℚ_[p]) k, pQ_cancel p (neg_add_cancel _)]
  have hD_mono : Monotone D := fun k₁ k₂ hk x ⟨_, ⟨w, rfl⟩, hxy⟩ ↦ by
    let wi : ℤ_[p] := w
    refine ⟨((p : ℤ_[p]) ^ (k₂ - k₁) * wi : ℤ_[p]), ⟨_, rfl⟩, ?_⟩
    change (p : ℚ_[p]) ^ (-(k₂ : ℤ)) * (((p : ℤ_[p]) ^ (k₂ - k₁) * wi : ℤ_[p]) : ℚ_[p]) = x
    rw [← hxy, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast, ← mul_assoc,
      ← zpow_natCast (p : ℚ_[p]) (k₂ - k₁), ← zpow_add₀ (hpQ0 p),
      show -(k₂ : ℤ) + ((k₂ - k₁ : ℕ) : ℤ) = -(k₁ : ℤ) by omega]
  have hmap_coset (k : ℕ) (a : Fin (p ^ k)) :
      Measure.map (monnaMap p) ((padicHaar p).restrict (coset k a)) =
        volume.restrict (Set.Ico ((padicCosetFin p k a).1 : ℝ)
          (((padicCosetFin p k a).1 : ℝ) + 1)) := by
    let n := (p : ℚ_[p]) ^ (-(k : ℤ)) * (a.1 : ℚ_[p]); let c := monnaMap p n
    have hc : c = ((padicCosetFin p k a).1 : ℝ) := monnaMap_coset_eq_revDigits p a.2
    have hψ : Measurable (fun z : ℤ_[p] ↦ n + PadicInt.Coe.ringHom z) :=
      (continuous_const.add (PadicInt.isOpenEmbedding_coe (p := p)).continuous).measurable
    rw [show coset k a = (n + ·) '' S from rfl, padicHaar_restrict_coset_eq_map p n,
      Measure.map_map (measurable_monnaMap p) hψ,
      show monnaMap p ∘ (fun z : ℤ_[p] ↦ n + PadicInt.Coe.ringHom z) =
        (c + ·) ∘ ((↑) : I → ℝ) ∘ monnaInt p from funext fun z ↦ by
          dsimp only [Function.comp_apply, n, c]
          rw [PadicInt.Coe.ringHom_apply, monnaMap_coset_add p a.2 z],
      ← Measure.map_map (measurable_const_add c)
        (measurable_subtype_coe.comp (measurable_monnaInt p)),
      ← Measure.map_map measurable_subtype_coe (measurable_monnaInt p),
      (measurePreserving_monnaInt p).map_eq, unitInterval.measurePreserving_coe.map_eq, ← hc]
    have htr : Measure.map (c + ·) (volume.restrict (Set.Icc (0 : ℝ) 1)) =
        volume.restrict (Set.Icc c (c + 1)) := by
      ext u hu
      rw [Measure.map_apply (measurable_const_add c) hu,
        Measure.restrict_apply ((measurable_const_add c) hu), Measure.restrict_apply hu,
        show (c + ·) ⁻¹' u ∩ Set.Icc (0 : ℝ) 1 = (c + ·) ⁻¹' (u ∩ Set.Icc c (c + 1)) from by
          ext t; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc]
          exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩,
            fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩⟩,
        measure_preimage_add]
    exact htr.trans restrict_Ico_eq_restrict_Icc.symm
  have hIco_disj (k : ℕ) : Pairwise (Function.onFun Disjoint fun a : Fin (p ^ k) ↦
      Set.Ico ((padicCosetFin p k a).1 : ℝ) (((padicCosetFin p k a).1 : ℝ) + 1)) :=
    fun a b hne ↦ Set.disjoint_left.mpr fun y ⟨h1a, h2a⟩ ⟨h1b, h2b⟩ ↦ by
      have hne' : (padicCosetFin p k a).1 ≠ (padicCosetFin p k b).1 :=
        fun h ↦ hne ((padicCosetFin_bijective p k).injective (Fin.ext h))
      rcases lt_or_gt_of_ne hne' with h | h
      · have : ((padicCosetFin p k a).1 : ℝ) + 1 ≤ (padicCosetFin p k b).1 := by exact_mod_cast h
        linarith
      · have : ((padicCosetFin p k b).1 : ℝ) + 1 ≤ (padicCosetFin p k a).1 := by exact_mod_cast h
        linarith
  have hIco_union (k : ℕ) : (⋃ a : Fin (p ^ k), Set.Ico ((padicCosetFin p k a).1 : ℝ)
      (((padicCosetFin p k a).1 : ℝ) + 1)) = Set.Ico (0 : ℝ) ((p : ℝ) ^ k) := by
    ext y; simp only [Set.mem_iUnion, Set.mem_Ico]
    refine ⟨fun ⟨a, h1, h2⟩ ↦ ⟨le_trans (Nat.cast_nonneg _) h1,
        lt_of_lt_of_le h2 (by exact_mod_cast (padicCosetFin p k a).2)⟩, fun ⟨hy0, hy⟩ ↦ ?_⟩
    obtain ⟨a, ha⟩ := (padicCosetFin_bijective p k).surjective
      ⟨⌊y⌋₊, (Nat.floor_lt hy0).mpr (by exact_mod_cast hy)⟩
    exact ⟨a, (congrArg Fin.val ha).symm ▸ Nat.floor_le hy0,
      (congrArg Fin.val ha).symm ▸ Nat.lt_floor_add_one y⟩
  have hmap_D (k : ℕ) : Measure.map (monnaMap p) ((padicHaar p).restrict (D k)) =
      volume.restrict (Set.Ico (0 : ℝ) ((p : ℝ) ^ k)) := by
    rw [← hcoset_union k, Measure.restrict_iUnion (hcoset_disj k)
        (fun a ↦ ((Homeomorph.addLeft _).measurableEmbedding.measurableSet_image).mpr hS),
      ← hIco_union k, Measure.restrict_iUnion (hIco_disj k) (fun _ ↦ measurableSet_Ico),
      Measure.map_sum (measurable_monnaMap p).aemeasurable]
    congr 1; funext a; exact hmap_coset k a
  have hIco_univ : (⋃ k : ℕ, Set.Ico (0 : ℝ) ((p : ℝ) ^ k)) = Set.Ici (0 : ℝ) := by
    ext y; simp only [Set.mem_iUnion, Set.mem_Ico, Set.mem_Ici]
    exact ⟨fun ⟨_, h, _⟩ ↦ h, fun hy ↦
      let ⟨k, hk⟩ := pow_unbounded_of_one_lt y (hp1 p); ⟨k, hy, hk⟩⟩
  ext s hs
  have hL : (padicHaar p) (monnaMap p ⁻¹' s) =
      ⨆ k : ℕ, ((padicHaar p).restrict (D k)) (monnaMap p ⁻¹' s) := by
    have hm : Monotone fun k : ℕ ↦ monnaMap p ⁻¹' s ∩ D k :=
      fun _ _ hk ↦ Set.inter_subset_inter_right _ (hD_mono hk)
    calc (padicHaar p) (monnaMap p ⁻¹' s)
        = (padicHaar p) (⋃ k : ℕ, monnaMap p ⁻¹' s ∩ D k) := by
          rw [← Set.inter_iUnion, hD_univ, Set.inter_univ]
      _ = ⨆ k : ℕ, (padicHaar p) (monnaMap p ⁻¹' s ∩ D k) := hm.measure_iUnion
      _ = _ := iSup_congr fun k ↦ (Measure.restrict_apply ((measurable_monnaMap p) hs)).symm
  have hR : (volume.restrict (Set.Ici (0 : ℝ))) s =
      ⨆ k : ℕ, (volume.restrict (Set.Ico (0 : ℝ) ((p : ℝ) ^ k))) s := by
    have hm : Monotone fun k : ℕ ↦ s ∩ Set.Ico (0 : ℝ) ((p : ℝ) ^ k) :=
      fun _ _ hk ↦ Set.inter_subset_inter_right _
        (Set.Ico_subset_Ico_right (pow_le_pow_right₀ (hp1 p).le hk))
    calc (volume.restrict (Set.Ici (0 : ℝ))) s
        = (volume) (⋃ k : ℕ, s ∩ Set.Ico (0 : ℝ) ((p : ℝ) ^ k)) := by
          rw [Measure.restrict_apply hs, ← Set.inter_iUnion, hIco_univ]
      _ = ⨆ k : ℕ, volume (s ∩ Set.Ico (0 : ℝ) ((p : ℝ) ^ k)) := hm.measure_iUnion
      _ = _ := iSup_congr fun k ↦ (Measure.restrict_apply hs).symm
  rw [Measure.map_apply (measurable_monnaMap p) hs, hL, hR]
  exact iSup_congr fun k ↦ by rw [← Measure.map_apply (measurable_monnaMap p) hs, hmap_D k]

/-- Canonical measurable right-inverse of `monnaMap` on `[0, ∞)`. -/
noncomputable def monnaMapInv (y : ℝ) : ℚ_[p] :=
  if hy : 0 ≤ y then
    let M : ℕ := Nat.clog p (⌊y⌋₊ + 1)
    have htI : y / (p : ℝ) ^ M ∈ I := ⟨div_nonneg hy (pow_nonneg (Nat.cast_nonneg p) M),
      (div_le_one (pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) M)).mpr
        ((Nat.lt_floor_add_one y).trans_le
          (by exact_mod_cast Nat.le_pow_clog (Fact.out : p.Prime).one_lt (⌊y⌋₊ + 1))).le⟩
    (p : ℚ_[p]) ^ (-(M : ℤ)) * (monnaIntInv p ⟨y / (p : ℝ) ^ M, htI⟩ : ℚ_[p])
  else 0

/-- On `[0, ∞)`, `monnaMapInv p` is an everywhere right-inverse to `monnaMap p`. -/
theorem monnaMap_monnaMapInv {y : ℝ} (hy : 0 ≤ y) : monnaMap p (monnaMapInv p y) = y := by
  dsimp only [monnaMapInv]; rw [dite_eq_left hy, monnaMap_zpow_mul, neg_neg,
    monnaMap_coe_padicInt, congrArg Subtype.val (monnaInt_monnaIntInv p _), zpow_natCast,
    mul_div_cancel₀ _ (pow_ne_zero _ (hp0 p).ne')]

omit [Fact p.Prime] in
private lemma measurable_monnaDigit (i : ℕ) : Measurable (fun t : ℝ ↦ monnaDigit p t i) := by
  simp_rw [monnaDigit_def]
  exact (measurable_from_nat (f := fun n ↦ n % p)).comp
    (Nat.measurable_floor.comp (measurable_id.mul measurable_const))

/-- `monnaIntInv p` is measurable. -/
theorem measurable_monnaIntInv : Measurable (monnaIntInv p) := by
  have : SecondCountableTopology ℤ_[p] := secondCountable_of_proper
  have hS (N : ℕ) : Measurable (fun y : I ↦
      ∑ i ∈ Finset.range N, (monnaDigit p (y : ℝ) i : ℤ_[p]) * (p : ℤ_[p]) ^ i) :=
    Finset.measurable_sum _ fun i _ ↦
      ((measurable_from_nat.comp ((measurable_monnaDigit p i).comp measurable_subtype_coe)).mul
        measurable_const)
  let g (y : I) : ℤ_[p] := ∑' i : ℕ, (monnaDigit p (y : ℝ) i : ℤ_[p]) * (p : ℤ_[p]) ^ i
  have hg : Measurable g :=
    measurable_of_tendsto_metrizable hS (tendsto_pi_nhds.mpr fun y ↦ by
      have hsum :
          Summable fun i : ℕ ↦ (monnaDigit p (y : ℝ) i : ℤ_[p]) * (p : ℤ_[p]) ^ i := by
        simpa only [mul_comm] using
          PadicInt.summable_pow_mul fun i ↦ (monnaDigit p (y : ℝ) i : ℤ_[p])
      exact hsum.hasSum.tendsto_sum_nat)
  rw [show monnaIntInv p = Set.piecewise {y : I | (y : ℝ) = 1} (fun _ ↦ -1) g from by
    ext y; rw [monnaIntInv_def]; simp [Set.piecewise, g]]
  exact Measurable.piecewise (measurableSet_eq_fun measurable_subtype_coe measurable_const)
    measurable_const hg

/-- `monnaMapInv p` is measurable. -/
theorem measurable_monnaMapInv : Measurable (monnaMapInv p) := by
  let clogF : ℕ → ℕ := fun n ↦ Nat.clog p (n + 1)
  let g (y : ℝ) : ℚ_[p] := (p : ℚ_[p]) ^ (-(clogF ⌊y⌋₊ : ℤ)) *
    (monnaIntInv p (Set.projIcc (0 : ℝ) 1 zero_le_one (y / (p : ℝ) ^ clogF ⌊y⌋₊)) : ℚ_[p])
  have hM : Measurable (fun y : ℝ ↦ clogF ⌊y⌋₊) :=
    (measurable_from_nat (f := clogF)).comp (Nat.measurable_floor.comp measurable_id)
  have hg : Measurable g :=
    ((measurable_from_nat (f := fun m : ℕ ↦ (p : ℚ_[p]) ^ (-(m : ℤ)))).comp hM).mul
      (PadicInt.isOpenEmbedding_coe.continuous.measurable.comp ((measurable_monnaIntInv p).comp
        (continuous_projIcc.measurable.comp
          (measurable_id.div ((measurable_from_nat (f := fun m : ℕ ↦ (p : ℝ) ^ m)).comp hM)))))
  rw [show monnaMapInv p = Set.piecewise (Set.Ici (0 : ℝ)) g (fun _ ↦ 0) from funext fun y ↦ by
    by_cases hy : 0 ≤ y
    · have ht : y / (p : ℝ) ^ clogF ⌊y⌋₊ ∈ I := ⟨div_nonneg hy (pow_nonneg (hp0 p).le _),
        (div_le_one (pow_pos (hp0 p) _)).mpr ((Nat.lt_floor_add_one y).trans_le
          (by exact_mod_cast Nat.le_pow_clog (Fact.out : p.Prime).one_lt (⌊y⌋₊ + 1))).le⟩
      simp only [monnaMapInv, dite_eq_left hy, Set.piecewise, Set.mem_Ici, ite_eq_left hy]
      dsimp only [g, clogF]
      exact congrArg
        (fun u : I ↦ (p : ℚ_[p]) ^ (-(clogF ⌊y⌋₊ : ℤ)) * (monnaIntInv p u : ℚ_[p]))
        (Set.projIcc_of_mem zero_le_one ht).symm
    · simp only [monnaMapInv, dite_eq_right hy, Set.piecewise, Set.mem_Ici, ite_eq_right hy]]
  exact Measurable.piecewise measurableSet_Ici hg measurable_const

private lemma countable_monnaMap_preimage_singleton (r : ℝ) : (monnaMap p ⁻¹' {r}).Countable := by
  have : Subsingleton ((monnaMap p ⁻¹' {r}) \ monnaExceptionalSet p : Set ℚ_[p]) :=
    ⟨fun ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ ↦ Subtype.ext <|
      (monnaMap_bijOn_compl p).injOn ⟨trivial, hx₁.2⟩ ⟨trivial, hx₂.2⟩ (hx₁.1.trans hx₂.1.symm)⟩
  refine ((Set.countable_univ.image (Subtype.val :
      ((monnaMap p ⁻¹' {r}) \ monnaExceptionalSet p : Set ℚ_[p]) → ℚ_[p])).union
    (countable_monnaExceptionalSet p)).mono fun x hx ↦ ?_
  by_cases hxE : x ∈ monnaExceptionalSet p
  · exact Or.inr hxE
  · exact Or.inl ⟨⟨x, hx, hxE⟩, trivial, rfl⟩

/-- `monnaIntInv p` is `padicIntHaar`-almost everywhere left-inverse to `monnaInt p`. -/
theorem monnaIntInv_monnaInt_ae :
    (fun z : ℤ_[p] ↦ monnaIntInv p (monnaInt p z)) =ᵐ[padicIntHaar p] id := by
  have hbad : (monnaInt p ⁻¹' (monnaInt p '' Set.range (Nat.cast : ℕ → ℤ_[p]))).Countable := by
    rw [← Set.biUnion_preimage_singleton]
    exact ((Set.countable_range (Nat.cast : ℕ → ℤ_[p])).image _).biUnion
      fun r _ ↦ countable_monnaInt_preimage_singleton p r
  filter_upwards [hbad.ae_notMem _] with z hz
  rcases eq_or_natCast_of_monnaInt_eq p (monnaInt_monnaIntInv p (monnaInt p z)) with
    h | ⟨a, _, ha⟩ | ⟨a, _, ha⟩
  · exact h
  · exact absurd ⟨(a : ℤ_[p]), ⟨a, rfl⟩, ha ▸ monnaInt_monnaIntInv p (monnaInt p z)⟩ hz
  · exact absurd ⟨(a : ℤ_[p]), ⟨a, rfl⟩, congrArg (monnaInt p) ha.symm⟩ hz

private lemma monnaMapInv_monnaMap_ae :
    (fun x : ℚ_[p] ↦ monnaMapInv p (monnaMap p x)) =ᵐ[padicHaar p] id := by
  have hbad : (monnaExceptionalSet p ∪
      (monnaMap p ⁻¹' (monnaMap p '' monnaExceptionalSet p))).Countable :=
    (countable_monnaExceptionalSet p).union (by
      rw [← Set.biUnion_preimage_singleton]
      exact ((countable_monnaExceptionalSet p).image _).biUnion
        fun r _ ↦ countable_monnaMap_preimage_singleton p r)
  filter_upwards [hbad.ae_notMem _] with x hx
  simp only [Set.mem_union, Set.mem_preimage, not_or] at hx
  have hval := monnaMap_monnaMapInv p (monnaMap_nonneg p x)
  exact (monnaMap_bijOn_compl p).injOn ⟨trivial, fun hE ↦
    hx.2 ⟨monnaMapInv p (monnaMap p x), hE, hval⟩⟩ ⟨trivial, hx.1⟩ hval

/-- `monnaIntInv` is measure-preserving from `(I, volume)` to `(ℤ_[p], padicIntHaar p)`. -/
theorem measurePreserving_monnaIntInv :
    MeasurePreserving (monnaIntInv p) volume (padicIntHaar p) := by
  have : SecondCountableTopology ℤ_[p] := secondCountable_of_proper
  refine ⟨measurable_monnaIntInv p, ?_⟩
  rw [← (measurePreserving_monnaInt p).map_eq,
    Measure.map_map (measurable_monnaIntInv p) (measurable_monnaInt p),
    show monnaIntInv p ∘ monnaInt p = fun z ↦ monnaIntInv p (monnaInt p z) from rfl,
    Measure.map_congr (monnaIntInv_monnaInt_ae p), Measure.map_id]

/-- `monnaMapInv` is measure-preserving from `(ℝ, volume.restrict (Set.Ici 0))` to
`(ℚ_[p], padicHaar p)`. -/
theorem measurePreserving_monnaMapInv :
    MeasurePreserving (monnaMapInv p) (volume.restrict (Set.Ici (0 : ℝ))) (padicHaar p) := by
  have : SecondCountableTopology ℚ_[p] := secondCountable_of_proper
  refine ⟨measurable_monnaMapInv p, ?_⟩
  rw [← (measurePreserving_monnaMap p).map_eq,
    Measure.map_map (measurable_monnaMapInv p) (measurable_monnaMap p),
    show monnaMapInv p ∘ monnaMap p = fun x ↦ monnaMapInv p (monnaMap p x) from rfl,
    Measure.map_congr (monnaMapInv_monnaMap_ae p), Measure.map_id]

/-- Mod-zero measure isomorphism between `(ℤ_[p], padicIntHaar p)` and `(I, volume)` via
`monnaInt` and `monnaIntInv`. -/
def monnaMod0MeasureIso : TauCeti.Mod0MeasureIso ℤ_[p] I (padicIntHaar p) volume where
  toFun := monnaInt p
  invFun := monnaIntInv p
  measurable_toFun := measurable_monnaInt p
  measurable_invFun := measurable_monnaIntInv p
  map_toFun := (measurePreserving_monnaInt p).map_eq
  map_invFun := (measurePreserving_monnaIntInv p).map_eq
  left_inv_ae := monnaIntInv_monnaInt_ae p
  right_inv_ae := Filter.Eventually.of_forall (monnaInt_monnaIntInv p)

/-- Underlying forward map of `monnaMod0MeasureIso` is `monnaInt`. -/
theorem monnaMod0MeasureIso_toFun : (monnaMod0MeasureIso p).toFun = monnaInt p := by rfl

/-- Mod-zero measure isomorphism between `(ℤ_[p], padicIntHaar p)` and
`(ℝ, volume.restrict (Set.Icc 0 1))`. -/
def monnaRealMod0MeasureIso :
    TauCeti.Mod0MeasureIso ℤ_[p] ℝ (padicIntHaar p) (volume.restrict (Set.Icc (0 : ℝ) 1)) where
  toFun := (↑) ∘ monnaInt p
  invFun := monnaIntInv p ∘ Set.projIcc 0 1 zero_le_one
  measurable_toFun := measurable_subtype_coe.comp (measurable_monnaInt p)
  measurable_invFun := (measurable_monnaIntInv p).comp continuous_projIcc.measurable
  map_toFun := by
    rw [← Measure.map_map measurable_subtype_coe (measurable_monnaInt p),
      (measurePreserving_monnaInt p).map_eq, unitInterval.measurePreserving_coe.map_eq]
  map_invFun := by
    have hproj : Measure.map (Set.projIcc (0 : ℝ) 1 zero_le_one) (volume.restrict (Set.Icc 0 1)) =
        (volume : Measure I) := by
      rw [← unitInterval.measurePreserving_coe.map_eq,
        Measure.map_map continuous_projIcc.measurable measurable_subtype_coe,
        show Set.projIcc (0 : ℝ) 1 zero_le_one ∘ ((↑) : I → ℝ) = id from
          funext (Set.projIcc_val zero_le_one), Measure.map_id]
    change Measure.map (monnaIntInv p ∘ Set.projIcc 0 1 zero_le_one) _ = _
    rw [← Measure.map_map (measurable_monnaIntInv p) continuous_projIcc.measurable, hproj,
      (measurePreserving_monnaIntInv p).map_eq]
  left_inv_ae := by
    filter_upwards [monnaIntInv_monnaInt_ae p] with z hz
    simpa [Function.comp_apply] using hz
  right_inv_ae := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    simp [Set.projIcc_of_mem _ hy, monnaInt_monnaIntInv]

/-- Unitary (linear isometric) pullback equivalence `L²([0, 1]) ≃ₗᵢ[ℂ] L²(ℤ_[p])` induced by
`monnaInt` (`Remark isometry`). -/
def monnaPullbackLIE :
    Lp ℂ 2 (volume : Measure I) ≃ₗᵢ[ℂ] Lp ℂ 2 (padicIntHaar p) :=
  MeasureTheory.Lp.compMeasurePreservingₗᵢEquiv ℂ
    (monnaMod0MeasureIso p).measurePreserving
    (monnaMod0MeasureIso p).measurePreserving_invFun
    (monnaMod0MeasureIso p).right_inv_ae

/-- Definitional unfolding of `monnaPullbackLIE`. -/
theorem monnaPullbackLIE_def :
    monnaPullbackLIE p = MeasureTheory.Lp.compMeasurePreservingₗᵢEquiv ℂ
      (monnaMod0MeasureIso p).measurePreserving
      (monnaMod0MeasureIso p).measurePreserving_invFun
      (monnaMod0MeasureIso p).right_inv_ae := by rfl

/-- Pointwise a.e. action of `monnaPullbackLIE`. -/
theorem monnaPullbackLIE_coeFn (u : Lp ℂ 2 (volume : Measure I)) :
    (monnaPullbackLIE p u : ℤ_[p] → ℂ) =ᵐ[padicIntHaar p] (u : I → ℂ) ∘ monnaInt p := by
  rw [monnaPullbackLIE_def]
  exact MeasureTheory.Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ
    (monnaMod0MeasureIso p).measurePreserving
    (monnaMod0MeasureIso p).measurePreserving_invFun
    (monnaMod0MeasureIso p).right_inv_ae u

/-- Pointwise a.e. action of `(monnaPullbackLIE p).symm`. -/
theorem monnaPullbackLIE_symm_coeFn (v : Lp ℂ 2 (padicIntHaar p)) :
    ((monnaPullbackLIE p).symm v : I → ℂ) =ᵐ[volume] (v : ℤ_[p] → ℂ) ∘ monnaIntInv p := by
  rw [monnaPullbackLIE_def]
  exact MeasureTheory.Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm ℂ
    (monnaMod0MeasureIso p).measurePreserving
    (monnaMod0MeasureIso p).measurePreserving_invFun
    (monnaMod0MeasureIso p).right_inv_ae v

/-- Unitary (linear isometric) pullback equivalence `L²(ℝ_+) ≃ₗᵢ[ℂ] L²(ℚ_[p])` induced by
`monnaMap` (`Remark isometry`). -/
def monnaPullbackRealLIE :
    Lp ℂ 2 (volume.restrict (Set.Ici (0 : ℝ))) ≃ₗᵢ[ℂ] Lp ℂ 2 (padicHaar p) :=
  MeasureTheory.Lp.compMeasurePreservingₗᵢEquiv ℂ
    (measurePreserving_monnaMap p)
    (measurePreserving_monnaMapInv p)
    (ae_restrict_of_forall_mem measurableSet_Ici fun _ hy ↦ monnaMap_monnaMapInv p hy)

end Haar2Lebesgue

end

end Papers.arxiv_2608_02103
