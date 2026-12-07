module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeremy Schlitt, "Multiplication Tables for
   Integers with Restricted Prime Factors", arXiv:2603.19212v2, https://arxiv.org/abs/2603.19212.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19212.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2603_19212.PoissonSaddlepoint
import Papers.arxiv_2603_19212.SmirnovStats

/-!
# Strong Barriers for Generalized Smirnov Statistics

Formalizes Lemma 6.2 and the exact coordinate-slicing formula for
the constrained simplex `smirnovRegion k 1 v` in Jeremy Schlitt, *Multiplication tables for
integers with restricted prime factors* (`arXiv:2603.19212v2`).

## Main declarations

- `strongBarrierRegion`, `mem_strongBarrierRegion_iff`, `measurableSet_strongBarrierRegion`
- `volume_smirnovRegion_ne_top`, `volume_ker_translate_eq_zero`, `volume_smirnovRegion_inter_coord`
- `weakBarrierEvent_prob_eq`, `strongBarrierEvent_prob_eq`
- `exists_strongBarrierRegion_volume_asymp`, `exists_strongBarrierEvent_asymp` (Lemma 6.2)

## Source correspondence

`MTP_arxiv_v1.tex` (`arXiv:2603.19212v2`):
- Section 6, Lemma 6.2: `exists_strongBarrierEvent_asymp`,
  `exists_strongBarrierRegion_volume_asymp`
-/

public section

namespace Papers.arxiv_2603_19212

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal

/-! ### Geometric Regions, Measurability, and Probability–Volume Bridge -/

/-- The geometric strong-barrier region `\mathscr{B}(C)` inside the constrained simplex
`smirnovRegion k 1 v`. -/
noncomputable def strongBarrierRegion (k : ℕ) (v C ε : ℝ) : Set (Fin k → ℝ) :=
  {ξ ∈ smirnovRegion k 1 v | ∀ i : Fin k,
    ((i.1 + 1 : ℝ) + ((min (i.1 + 1) (k - (i.1 + 1)) : ℕ) : ℝ) ^ ((1 : ℝ) / 6 - ε) - C) / v
      ≤ ξ i}

/-- Membership characterization of `strongBarrierRegion`. -/
@[simp, grind =]
lemma mem_strongBarrierRegion_iff {k : ℕ} {v C ε : ℝ} {ξ : Fin k → ℝ} :
    ξ ∈ strongBarrierRegion k v C ε ↔
      ξ ∈ smirnovRegion k 1 v ∧ ∀ i : Fin k,
        ((i.1 + 1 : ℝ) +
          ((min (i.1 + 1) (k - (i.1 + 1)) : ℕ) : ℝ) ^ ((1 : ℝ) / 6 - ε) - C) / v ≤ ξ i :=
  Iff.rfl

/-- `strongBarrierRegion k v C ε` is Lebesgue measurable. -/
lemma measurableSet_strongBarrierRegion (k : ℕ) (v C ε : ℝ) :
    MeasurableSet (strongBarrierRegion k v C ε) := by
  have h : strongBarrierRegion k v C ε = smirnovRegion k 1 v ∩
      ⋂ i : Fin k, {ξ : Fin k → ℝ |
        ((i.1 + 1 : ℝ) +
          ((min (i.1 + 1) (k - (i.1 + 1)) : ℕ) : ℝ) ^ ((1 : ℝ) / 6 - ε) - C) / v ≤ ξ i} := by
    ext ξ; simp [mem_strongBarrierRegion_iff]
  rw [h]
  exact (measurableSet_smirnovRegion k 1 v).inter
    (MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (measurable_pi_apply i))

/-- The Smirnov simplex `smirnovRegion k u v` has finite Lebesgue volume (bounded by `[0, 1]^k`). -/
lemma volume_smirnovRegion_ne_top (k : ℕ) (u v : ℝ) :
    volume (smirnovRegion k u v) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (measure_mono (t := Set.univ.pi fun _ : Fin k ↦ Icc (0 : ℝ) 1)
    fun ξ hξ i _ ↦ ⟨(mem_smirnovRegion_iff.mp hξ).1 i, (mem_smirnovRegion_iff.mp hξ).2.1 i⟩)
  rw [volume_pi_pi]
  simp [Real.volume_Icc]

/-- An affine hyperplane `{y | f y = c}` defined by a nonzero linear functional `f` on `Fin k → ℝ`
has Lebesgue measure zero. -/
lemma volume_ker_translate_eq_zero {k : ℕ} (f : (Fin k → ℝ) →ₗ[ℝ] ℝ)
    (v0 : Fin k → ℝ) (hfv : f v0 ≠ 0) (c : ℝ) :
    volume {y : Fin k → ℝ | f y = c} = 0 := by
  have hne : LinearMap.ker f ≠ ⊤ := fun htop ↦
    hfv (LinearMap.mem_ker.mp (htop.symm ▸ Submodule.mem_top : v0 ∈ LinearMap.ker f))
  have hpre : {y : Fin k → ℝ | f y = c} =
      (fun y ↦ y + (-(c / f v0)) • v0) ⁻¹' (LinearMap.ker f : Set (Fin k → ℝ)) := by
    ext y; simp only [mem_ofPred_eq, mem_preimage, SetLike.mem_coe, LinearMap.mem_ker,
      map_add, map_smul, smul_eq_mul, neg_mul, div_mul_cancel₀ _ hfv, add_neg_eq_zero]
  rw [hpre, measure_preimage_add_right]
  exact Measure.addHaar_submodule volume (LinearMap.ker f) hne

private lemma orderStatistic_lowerBarrier_prob_eq {k : ℕ} (b : Fin k → ℝ) :
    (Measure.pi fun _ : Fin k ↦ uniformMeasure 0 1).real
      {x : Fin k → ℝ | ∀ i : Fin k, b i ≤ TauCeti.orderStatistic i x} =
      (k.factorial : ℝ) *
        (volume {ξ : Fin k → ℝ | (∀ i, 0 ≤ ξ i) ∧ (∀ i, ξ i ≤ 1) ∧ Monotone ξ ∧
          ∀ i, b i ≤ ξ i}).toReal := by
  let E : Set (Fin k → ℝ) := {y | ∀ i : Fin k, b i ≤ y i}
  let R : Set (Fin k → ℝ) := {ξ | (∀ i, 0 ≤ ξ i) ∧ (∀ i, ξ i ≤ 1) ∧ Monotone ξ ∧ ∀ i, b i ≤ ξ i}
  let A : Set (Fin k → ℝ) := {y | StrictMono y ∧ ∀ i, y i ∈ Ioo (0 : ℝ) 1}
  have hE : MeasurableSet E := by
    rw [show E = ⋂ i : Fin k, {y : Fin k → ℝ | b i ≤ y i} from by ext y; simp [E]]
    exact MeasurableSet.iInter fun i ↦ measurableSet_le measurable_const (measurable_pi_apply i)
  have hS : Measurable (fun x : Fin k → ℝ ↦ fun i : Fin k ↦ TauCeti.orderStatistic i x) :=
    Measurable.of_eval fun i ↦ TauCeti.measurable_orderStatistic i
  have hsub : E ∩ A ⊆ R := fun y hy ↦
    ⟨fun i ↦ (hy.2.2 i).1.le, fun i ↦ (hy.2.2 i).2.le, hy.2.1.monotone, hy.1⟩
  have hdiff_null : volume (R \ (E ∩ A)) = 0 := by
    refine measure_mono_null (t := (⋃ i : Fin k, {y : Fin k → ℝ | y i = 0}) ∪
      (⋃ i : Fin k, {y : Fin k → ℝ | y i = 1}) ∪
      (⋃ i : Fin k, ⋃ j : Fin k, ⋃ (_ : i ≠ j), {y : Fin k → ℝ | y i - y j = 0})) ?_ ?_
    · intro y hy; by_contra hnot
      simp only [mem_union, mem_iUnion, mem_ofPred_eq, sub_eq_zero, not_or, not_exists] at hnot
      exact hy.2 ⟨hy.1.2.2.2, ⟨fun i j hij ↦ lt_of_le_of_ne (hy.1.2.2.1 hij.le)
        (hnot.2 i j hij.ne), fun i ↦ ⟨lt_of_le_of_ne (hy.1.1 i) (Ne.symm (hnot.1.1 i)),
          lt_of_le_of_ne (hy.1.2.1 i) (hnot.1.2 i)⟩⟩⟩
    · refine measure_union_null (measure_union_null
        (measure_iUnion_null fun i ↦
          volume_ker_translate_eq_zero (LinearMap.proj i) (Pi.single i 1) (by simp) 0)
        (measure_iUnion_null fun i ↦
          volume_ker_translate_eq_zero (LinearMap.proj i) (Pi.single i 1) (by simp) 1))
        (measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦ measure_iUnion_null fun hij ↦
          let f : (Fin k → ℝ) →ₗ[ℝ] ℝ :=
            { toFun := fun y ↦ y i - y j
              map_add' := fun x y ↦ by dsimp; ring
              map_smul' := fun r x ↦ by dsimp; ring }
          volume_ker_translate_eq_zero f (Pi.single i 1)
            (by
              dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk]
              rw [Pi.single_eq_same, Pi.single_eq_of_ne hij.symm]; norm_num) 0)
  have hvol_eq : volume (E ∩ A) = volume R :=
    le_antisymm (measure_mono hsub) (by
      have h1 : R ⊆ (E ∩ A) ∪ (R \ (E ∩ A)) := fun y hy ↦
        if h : y ∈ E ∩ A then Or.inl h else Or.inr ⟨hy, h⟩
      calc volume R ≤ volume (E ∩ A) + volume (R \ (E ∩ A)) :=
            (measure_mono h1).trans (measure_union_le _ _)
        _ = volume (E ∩ A) := by rw [hdiff_null, add_zero])
  rw [measureReal_def]
  change ((Measure.pi fun _ : Fin k ↦ uniformMeasure 0 1)
    ((fun x i ↦ TauCeti.orderStatistic i x) ⁻¹' E)).toReal = _
  rw [← Measure.map_apply hS hE, map_orderStatistics_pi_uniformMeasure,
    withDensity_indicator (TauCeti.measurableSet_strictMono_mem_Ioo k 0 1), withDensity_const,
    _root_.smul_apply, smul_eq_mul, Measure.restrict_apply hE, hvol_eq, ENNReal.toReal_mul,
    ENNReal.toReal_natCast]

/-- The weak barrier event has probability `smirnovProb k 1 v`. -/
theorem weakBarrierEvent_prob_eq (k : ℕ) (v : ℝ) :
    (Measure.pi fun _ : Fin k ↦ uniformMeasure 0 1).real (weakBarrierEvent k v) =
      smirnovProb k 1 v := by
  rw [smirnovProb_def]
  congr 1
  ext x
  simp [mem_weakBarrierEvent_iff]

/-- The strong barrier event has probability `k! * Vol(strongBarrierRegion k v C ε)`. -/
theorem strongBarrierEvent_prob_eq (k : ℕ) (v C ε : ℝ) :
    (Measure.pi fun _ : Fin k ↦ uniformMeasure 0 1).real (strongBarrierEvent k v C ε) =
      (k.factorial : ℝ) * (volume (strongBarrierRegion k v C ε)).toReal := by
  let b : Fin k → ℝ := fun i ↦
    max ((i.1 : ℝ) / v)
      (((i.1 + 1 : ℝ) + ((min (i.1 + 1) (k - (i.1 + 1)) : ℕ) : ℝ) ^ ((1 : ℝ) / 6 - ε) - C) / v)
  have hev : strongBarrierEvent k v C ε =
      {x : Fin k → ℝ | ∀ i : Fin k, b i ≤ TauCeti.orderStatistic i x} := by
    ext x; simp [mem_strongBarrierEvent_iff, b]
  have hreg : strongBarrierRegion k v C ε =
      {ξ : Fin k → ℝ | (∀ i, 0 ≤ ξ i) ∧ (∀ i, ξ i ≤ 1) ∧ Monotone ξ ∧ ∀ i, b i ≤ ξ i} := by
    ext ξ
    simp only [mem_strongBarrierRegion_iff, mem_smirnovRegion_iff, mem_ofPred_eq, b, max_le_iff,
      add_sub_cancel_right, forall_and]
    tauto
  rw [hev, hreg]
  exact orderStatistic_lowerBarrier_prob_eq b

/-! ### Coordinate-Slicing Formula for `smirnovRegion k 1 v` -/

private def splitLeftEquiv {m : ℕ} (idx : Fin (m + 1)) :
    {i : Fin m // i.1 < idx.1} ≃ Fin idx.1 where
  toFun i := ⟨i.1.1, i.2⟩
  invFun j := ⟨⟨j.1, by omega⟩, j.2⟩
  left_inv i := by ext; rfl
  right_inv j := by ext; rfl

private def splitRightEquiv {m : ℕ} (idx : Fin (m + 1)) :
    {i : Fin m // ¬ i.1 < idx.1} ≃ Fin (m - idx.1) where
  toFun i := ⟨i.1.1 - idx.1, by omega⟩
  invFun j := ⟨⟨idx.1 + j.1, by omega⟩, by dsimp; omega⟩
  left_inv i := by ext; dsimp; omega
  right_inv j := by ext; dsimp; omega

private noncomputable def splitCoordMeasurableEquiv {m : ℕ} (idx : Fin (m + 1)) :
    (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin idx.1 → ℝ) × (Fin (m - idx.1) → ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) idx).trans
    ((MeasurableEquiv.refl ℝ).prodCongr
      ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m ↦ ℝ)
        (fun i : Fin m ↦ i.1 < idx.1)).trans
        ((MeasurableEquiv.arrowCongr' (splitLeftEquiv idx) (MeasurableEquiv.refl ℝ)).prodCongr
          (MeasurableEquiv.arrowCongr' (splitRightEquiv idx) (MeasurableEquiv.refl ℝ)))))

private lemma volume_preserving_splitCoord {m : ℕ} (idx : Fin (m + 1)) :
    MeasurePreserving (splitCoordMeasurableEquiv idx) volume volume := by
  have h1 := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) idx
  have h2 := volume_preserving_piEquivPiSubtypeProd (fun _ : Fin m ↦ ℝ)
    (fun i : Fin m ↦ i.1 < idx.1)
  have hL := volume_preserving_arrowCongr' (splitLeftEquiv idx) (MeasurableEquiv.refl ℝ)
    (MeasurePreserving.id volume)
  have hR := volume_preserving_arrowCongr' (splitRightEquiv idx) (MeasurableEquiv.refl ℝ)
    (MeasurePreserving.id volume)
  have hmid : MeasurePreserving
      ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin m ↦ ℝ)
        (fun i : Fin m ↦ i.1 < idx.1)).trans
        ((MeasurableEquiv.arrowCongr' (splitLeftEquiv idx) (MeasurableEquiv.refl ℝ)).prodCongr
          (MeasurableEquiv.arrowCongr' (splitRightEquiv idx) (MeasurableEquiv.refl ℝ))))
      volume volume :=
    (hL.prod hR).comp h2
  exact ((MeasurePreserving.id volume).prod hmid).comp h1

private lemma splitCoord_apply_fst {m : ℕ} (idx : Fin (m + 1)) (ξ : Fin (m + 1) → ℝ) :
    (splitCoordMeasurableEquiv idx ξ).1 = ξ idx := rfl

private lemma splitCoord_apply_left {m : ℕ} (idx : Fin (m + 1)) (ξ : Fin (m + 1) → ℝ)
    (i : Fin idx.1) :
    (splitCoordMeasurableEquiv idx ξ).2.1 i = ξ ⟨i.1, by omega⟩ := by
  change ξ (idx.succAbove ⟨i.1, by omega⟩) = ξ ⟨i.1, by omega⟩
  congr 1
  ext
  have hlt : (⟨i.1, by omega⟩ : Fin m).castSucc < idx := by
    change i.1 < idx.1; exact i.2
  rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
  rfl

private lemma splitCoord_apply_right {m : ℕ} (idx : Fin (m + 1)) (ξ : Fin (m + 1) → ℝ)
    (j : Fin (m - idx.1)) :
    (splitCoordMeasurableEquiv idx ξ).2.2 j = ξ ⟨idx.1 + 1 + j.1, by omega⟩ := by
  change ξ (idx.succAbove ⟨idx.1 + j.1, by omega⟩) = ξ ⟨idx.1 + 1 + j.1, by omega⟩
  congr 1
  ext
  have hle : idx ≤ (⟨idx.1 + j.1, by omega⟩ : Fin m).castSucc := by
    change idx.1 ≤ idx.1 + j.1; omega
  rw [Fin.succAbove_of_le_castSucc _ _ hle]
  simp only [Fin.val_succ]
  omega

/-- Exact Fubini slicing formula for `smirnovRegion (m + 1) 1 v` along coordinate `idx` restricted
to a measurable set `I ⊆ ℝ`. -/
lemma volume_smirnovRegion_inter_coord {m : ℕ} (idx : Fin (m + 1)) {v : ℝ} (hv : 0 < v)
    {I : Set ℝ} (hI : MeasurableSet I) :
    volume (smirnovRegion (m + 1) 1 v ∩ {ξ : Fin (m + 1) → ℝ | ξ idx ∈ I}) =
      ∫⁻ s in I ∩ Ioo ((idx.1 : ℝ) / v) 1,
        ENNReal.ofReal (s ^ idx.1 * (1 - s) ^ (m - idx.1)) *
          volume (smirnovRegion idx.1 1 (v * s)) *
          volume (smirnovRegion (m - idx.1) (v * s - (idx.1 : ℝ)) (v * (1 - s))) := by
  set S : Set (Fin (m + 1) → ℝ) := smirnovRegion (m + 1) 1 v ∩ {ξ | ξ idx ∈ I}
  let e := splitCoordMeasurableEquiv idx
  have hmp : MeasurePreserving e.symm volume volume := (volume_preserving_splitCoord idx).symm
  have hS_meas : MeasurableSet S :=
    (measurableSet_smirnovRegion (m + 1) 1 v).inter (hI.preimage (measurable_pi_apply idx))
  have hpre_eq : volume S = ∫⁻ s : ℝ, volume (Prod.mk s ⁻¹' (e.symm ⁻¹' S)) := by
    rw [← hmp.measure_preimage_emb e.symm.measurableEmbedding, Measure.volume_eq_prod,
      Measure.prod_apply (e.symm.measurable hS_meas)]
  rw [hpre_eq]
  let A : ℝ → Set (Fin idx.1 → ℝ) := fun s ↦
    {α | (∀ i, 0 ≤ α i) ∧ (∀ i, α i ≤ s) ∧ Monotone α ∧ ∀ i : Fin idx.1, (i.1 : ℝ) / v ≤ α i}
  let B : ℝ → Set (Fin (m - idx.1) → ℝ) := fun s ↦
    {β | (∀ j, s ≤ β j) ∧ (∀ j, β j ≤ 1) ∧ Monotone β ∧
      ∀ j : Fin (m - idx.1), ((idx.1 + 1 + j.1 : ℕ) : ℝ) / v ≤ β j}
  have hfiber_mem : ∀ (s : ℝ) (α : Fin idx.1 → ℝ) (β : Fin (m - idx.1) → ℝ),
      (α, β) ∈ Prod.mk s ⁻¹' (e.symm ⁻¹' S) ↔
        (s ∈ I ∧ (idx.1 : ℝ) / v ≤ s ∧ s ≤ 1 ∧ α ∈ A s ∧ β ∈ B s) := by
    intro s α β
    simp only [mem_preimage]
    set ξ := e.symm (s, α, β)
    have hξ_idx : ξ idx = s := by
      have := (splitCoord_apply_fst idx ξ).symm; simpa [ξ, e] using this
    have hξ_L : ∀ i : Fin idx.1, ξ ⟨i.1, by omega⟩ = α i := fun i ↦ by
      have := (splitCoord_apply_left idx ξ i).symm; simpa [ξ, e] using this
    have hξ_R : ∀ j : Fin (m - idx.1), ξ ⟨idx.1 + 1 + j.1, by omega⟩ = β j := fun j ↦ by
      have := (splitCoord_apply_right idx ξ j).symm; simpa [ξ, e] using this
    simp only [S, mem_inter_iff, mem_smirnovRegion_iff, mem_ofPred_eq, add_sub_cancel_right, A, B]
    constructor
    · rintro ⟨⟨h0, h1, hmono, hlb⟩, hsI⟩
      refine ⟨hξ_idx ▸ hsI, hξ_idx ▸ hlb idx, hξ_idx ▸ h1 idx, ?_, ?_⟩
      · refine ⟨fun i ↦ by rw [← hξ_L i]; exact h0 _,
          fun i ↦ by rw [← hξ_L i, ← hξ_idx]; exact hmono (show (⟨i.1, _⟩ : Fin (m + 1)) ≤ idx from
            le_of_lt i.2),
          fun i j hij ↦ by rw [← hξ_L i, ← hξ_L j]; exact hmono hij,
          fun i ↦ by rw [← hξ_L i]; simpa using hlb ⟨i.1, by omega⟩⟩
      · refine ⟨fun j ↦ by
            rw [← hξ_R j, ← hξ_idx]
            exact hmono (show idx ≤ (⟨idx.1 + 1 + j.1, _⟩ : Fin (m + 1)) from by
              change idx.1 ≤ idx.1 + 1 + j.1; omega),
          fun j ↦ by rw [← hξ_R j]; exact h1 _,
          fun i j hij ↦ by
            rw [← hξ_R i, ← hξ_R j]
            exact hmono (show (⟨idx.1 + 1 + i.1, _⟩ : Fin (m + 1)) ≤ ⟨idx.1 + 1 + j.1, _⟩ from by
              change idx.1 + 1 + i.1 ≤ idx.1 + 1 + j.1; exact Nat.add_le_add_left hij _),
          fun j ↦ by rw [← hξ_R j]; simpa using hlb ⟨idx.1 + 1 + j.1, by omega⟩⟩
    · rintro ⟨hsI, hs_lo, hs_hi, ⟨hA0, hAs, hAm, hAlb⟩, ⟨hBs, hB1, hBm, hBlb⟩⟩
      have hs0 : 0 ≤ s := le_trans (div_nonneg (Nat.cast_nonneg _) hv.le) hs_lo
      have hcoord : ∀ p : Fin (m + 1),
          (0 ≤ ξ p) ∧ (ξ p ≤ 1) ∧ ((p.1 : ℝ) / v ≤ ξ p) := fun p ↦ by
        rcases lt_trichotomy p.1 idx.1 with hlt | heq | hgt
        · have hval : ξ p = α ⟨p.1, hlt⟩ := hξ_L ⟨p.1, hlt⟩
          rw [hval]
          exact ⟨hA0 _, (hAs _).trans hs_hi, hAlb ⟨p.1, hlt⟩⟩
        · have hp : p = idx := Fin.ext heq
          rw [hp, hξ_idx]
          exact ⟨hs0, hs_hi, hs_lo⟩
        · have hval : ξ p = β ⟨p.1 - idx.1 - 1, by omega⟩ := by
            have := hξ_R ⟨p.1 - idx.1 - 1, by omega⟩
            have hp : (⟨idx.1 + 1 + (p.1 - idx.1 - 1), by omega⟩ : Fin (m + 1)) = p := by
              ext; dsimp; omega
            rwa [hp] at this
          rw [hval]
          refine ⟨hs0.trans (hBs _), hB1 _, ?_⟩
          have hlbj := hBlb ⟨p.1 - idx.1 - 1, by omega⟩
          have heq_idx : idx.1 + 1 + (p.1 - idx.1 - 1) = p.1 := by omega
          simpa [heq_idx] using hlbj
      refine ⟨⟨fun p ↦ (hcoord p).1, fun p ↦ (hcoord p).2.1, ?_, fun p ↦ (hcoord p).2.2⟩,
        hξ_idx.symm ▸ hsI⟩
      intro p q hpq
      rcases lt_trichotomy p.1 idx.1 with hpL | hpE | hpR
      · rw [hξ_L ⟨p.1, hpL⟩]
        rcases lt_trichotomy q.1 idx.1 with hqL | hqE | hqR
        · rw [hξ_L ⟨q.1, hqL⟩]; exact hAm hpq
        · rw [Fin.ext hqE, hξ_idx]; exact hAs _
        · have hqval : ξ q = β ⟨q.1 - idx.1 - 1, by omega⟩ := by
            have := hξ_R ⟨q.1 - idx.1 - 1, by omega⟩
            have hq : (⟨idx.1 + 1 + (q.1 - idx.1 - 1), by omega⟩ : Fin (m + 1)) = q := by
              ext; dsimp; omega
            rwa [hq] at this
          rw [hqval]; exact (hAs _).trans (hBs _)
      · rw [Fin.ext hpE, hξ_idx]
        rcases lt_trichotomy q.1 idx.1 with hqL | hqE | hqR
        · exfalso; have : p.1 ≤ q.1 := hpq; omega
        · rw [Fin.ext hqE, hξ_idx]
        · have hqval : ξ q = β ⟨q.1 - idx.1 - 1, by omega⟩ := by
            have := hξ_R ⟨q.1 - idx.1 - 1, by omega⟩
            have hq : (⟨idx.1 + 1 + (q.1 - idx.1 - 1), by omega⟩ : Fin (m + 1)) = q := by
              ext; dsimp; omega
            rwa [hq] at this
          rw [hqval]; exact hBs _
      · have hpval : ξ p = β ⟨p.1 - idx.1 - 1, by omega⟩ := by
          have := hξ_R ⟨p.1 - idx.1 - 1, by omega⟩
          have hp : (⟨idx.1 + 1 + (p.1 - idx.1 - 1), by omega⟩ : Fin (m + 1)) = p := by
            ext; dsimp; omega
          rwa [hp] at this
        have hqR : idx.1 < q.1 := lt_of_lt_of_le hpR hpq
        have hqval : ξ q = β ⟨q.1 - idx.1 - 1, by omega⟩ := by
          have := hξ_R ⟨q.1 - idx.1 - 1, by omega⟩
          have hq : (⟨idx.1 + 1 + (q.1 - idx.1 - 1), by omega⟩ : Fin (m + 1)) = q := by
            ext; dsimp; omega
          rwa [hq] at this
        rw [hpval, hqval]
        exact hBm (show (⟨p.1 - idx.1 - 1, _⟩ : Fin (m - idx.1)) ≤ ⟨q.1 - idx.1 - 1, _⟩ from by
          change p.1 - idx.1 - 1 ≤ q.1 - idx.1 - 1; have : p.1 ≤ q.1 := hpq; omega)
  have hae : (fun s : ℝ ↦ volume (Prod.mk s ⁻¹' (e.symm ⁻¹' S))) =ᵐ[volume]
      (I ∩ Ioo ((idx.1 : ℝ) / v) 1).indicator (fun s ↦
        ENNReal.ofReal (s ^ idx.1 * (1 - s) ^ (m - idx.1)) *
          volume (smirnovRegion idx.1 1 (v * s)) *
          volume (smirnovRegion (m - idx.1) (v * s - (idx.1 : ℝ)) (v * (1 - s)))) := by
    have hnull : volume ({((idx.1 : ℝ) / v), (1 : ℝ)} : Set ℝ) = 0 := by
      rw [← union_singleton]; exact measure_union_null (measure_singleton _) (measure_singleton _)
    filter_upwards [compl_mem_ae_iff.mpr hnull] with s hs_not_end
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hs_not_end
    by_cases hs : s ∈ I ∩ Ioo ((idx.1 : ℝ) / v) 1
    · rw [indicator_of_mem hs]
      have hsI : s ∈ I := hs.1
      have hs_lo : (idx.1 : ℝ) / v < s := hs.2.1
      have hs_hi : s < 1 := hs.2.2
      have hs_pos : 0 < s := lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg _) hv.le) hs_lo
      have h1s_pos : 0 < 1 - s := sub_pos.mpr hs_hi
      have hfib : Prod.mk s ⁻¹' (e.symm ⁻¹' S) = A s ×ˢ B s := by
        ext ⟨α, β⟩; rw [hfiber_mem, mem_prod]
        exact ⟨fun h ↦ ⟨h.2.2.2.1, h.2.2.2.2⟩, fun ⟨hA, hB⟩ ↦ ⟨hsI, hs_lo.le, hs_hi.le, hA, hB⟩⟩
      rw [hfib, Measure.volume_eq_prod, Measure.prod_prod]
      have hvolA : volume (A s) =
          ENNReal.ofReal (s ^ idx.1) * volume (smirnovRegion idx.1 1 (v * s)) := by
        have hpreA : A s = (s⁻¹ • ·) ⁻¹' smirnovRegion idx.1 1 (v * s) := by
          ext α
          simp only [A, mem_ofPred_eq, mem_preimage, mem_smirnovRegion_iff, Pi.smul_apply,
            smul_eq_mul, add_sub_cancel_right]
          constructor
          · rintro ⟨h0, hle, hmono, hlb⟩
            refine ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr hs_pos.le) (h0 i),
              fun i ↦ by rw [inv_mul_le_iff₀ hs_pos]; simpa using hle i,
              fun i j hij ↦ mul_le_mul_of_nonneg_left (hmono hij) (inv_nonneg.mpr hs_pos.le),
              fun i ↦ ?_⟩
            rw [div_le_iff₀ (mul_pos hv hs_pos)]
            have h1 := (div_le_iff₀ hv).mp (hlb i)
            calc (i.1 : ℝ) ≤ α i * v := h1
              _ = s⁻¹ * α i * (v * s) := by field_simp [hs_pos.ne']
          · rintro ⟨h0, hle, hmono, hlb⟩
            refine ⟨fun i ↦ nonneg_of_mul_nonneg_right (h0 i) (inv_pos.mpr hs_pos),
              fun i ↦ by have := (inv_mul_le_iff₀ hs_pos).mp (hle i); simpa using this,
              fun i j hij ↦ le_of_mul_le_mul_left (hmono hij) (inv_pos.mpr hs_pos),
              fun i ↦ ?_⟩
            rw [div_le_iff₀ hv]
            have h1 := (div_le_iff₀ (mul_pos hv hs_pos)).mp (hlb i)
            calc (i.1 : ℝ) ≤ s⁻¹ * α i * (v * s) := h1
              _ = α i * v := by field_simp [hs_pos.ne']
        rw [hpreA, Measure.addHaar_preimage_smul volume (inv_ne_zero hs_pos.ne'),
          Module.finrank_fin_fun, inv_pow, inv_inv, abs_of_pos (pow_pos hs_pos _)]
      have hvolB : volume (B s) = ENNReal.ofReal ((1 - s) ^ (m - idx.1)) *
          volume (smirnovRegion (m - idx.1) (v * s - (idx.1 : ℝ)) (v * (1 - s))) := by
        let B' : Set (Fin (m - idx.1) → ℝ) :=
          {β | (∀ j, 0 ≤ β j) ∧ (∀ j, β j ≤ 1 - s) ∧ Monotone β ∧
            ∀ j : Fin (m - idx.1), ((j.1 + 1 : ℝ) - (v * s - (idx.1 : ℝ))) / v ≤ β j}
        have htr : B s = (fun β ↦ β + fun _ ↦ -s) ⁻¹' B' := by
          ext β
          simp only [B, B', mem_ofPred_eq, mem_preimage, Pi.add_apply]
          constructor
          · rintro ⟨hlo, hhi, hmono, hlb⟩
            refine ⟨fun j ↦ by linarith [hlo j], fun j ↦ by linarith [hhi j],
              fun i j hij ↦ by simp only [Pi.add_apply]; linarith [hmono hij], fun j ↦ ?_⟩
            have h1 := (div_le_iff₀ hv).mp (hlb j)
            rw [div_le_iff₀ hv]
            push_cast at h1; linarith
          · rintro ⟨hlo, hhi, hmono, hlb⟩
            refine ⟨fun j ↦ by linarith [hlo j], fun j ↦ by linarith [hhi j],
              fun i j hij ↦ by
                have := hmono hij; simp only [Pi.add_apply] at this; linarith, fun j ↦ ?_⟩
            have h1 := (div_le_iff₀ hv).mp (hlb j)
            rw [div_le_iff₀ hv]
            push_cast; linarith
        have hsc : B' = ((1 - s)⁻¹ • ·) ⁻¹'
            smirnovRegion (m - idx.1) (v * s - (idx.1 : ℝ)) (v * (1 - s)) := by
          ext β
          simp only [B', mem_ofPred_eq, mem_preimage, mem_smirnovRegion_iff, Pi.smul_apply,
            smul_eq_mul]
          constructor
          · rintro ⟨h0, hle, hmono, hlb⟩
            refine ⟨fun j ↦ mul_nonneg (inv_nonneg.mpr h1s_pos.le) (h0 j),
              fun j ↦ by rw [inv_mul_le_iff₀ h1s_pos]; simpa using hle j,
              fun i j hij ↦ mul_le_mul_of_nonneg_left (hmono hij) (inv_nonneg.mpr h1s_pos.le),
              fun j ↦ ?_⟩
            rw [div_le_iff₀ (mul_pos hv h1s_pos)]
            have h1 := (div_le_iff₀ hv).mp (hlb j)
            calc ((j.1 + 1 : ℝ) - (v * s - (idx.1 : ℝ))) ≤ β j * v := h1
              _ = (1 - s)⁻¹ * β j * (v * (1 - s)) := by field_simp [h1s_pos.ne']
          · rintro ⟨h0, hle, hmono, hlb⟩
            refine ⟨fun j ↦ nonneg_of_mul_nonneg_right (h0 j) (inv_pos.mpr h1s_pos),
              fun j ↦ by have := (inv_mul_le_iff₀ h1s_pos).mp (hle j); simpa using this,
              fun i j hij ↦ le_of_mul_le_mul_left (hmono hij) (inv_pos.mpr h1s_pos),
              fun j ↦ ?_⟩
            rw [div_le_iff₀ hv]
            have h1 := (div_le_iff₀ (mul_pos hv h1s_pos)).mp (hlb j)
            calc ((j.1 + 1 : ℝ) - (v * s - (idx.1 : ℝ))) ≤ (1 - s)⁻¹ * β j * (v * (1 - s)) := h1
              _ = β j * v := by field_simp [h1s_pos.ne']
        rw [htr, measure_preimage_add_right, hsc,
          Measure.addHaar_preimage_smul volume (inv_ne_zero h1s_pos.ne'), Module.finrank_fin_fun,
          inv_pow, inv_inv, abs_of_pos (pow_pos h1s_pos _)]
      rw [hvolA, hvolB, ENNReal.ofReal_mul (pow_nonneg hs_pos.le _)]
      ring
    · rw [indicator_of_notMem hs]
      have hempty : Prod.mk s ⁻¹' (e.symm ⁻¹' S) = ∅ := by
        ext ⟨α, β⟩
        rw [hfiber_mem, mem_empty_iff_false, iff_false]
        rintro ⟨hsI, hs_lo, hs_hi, _, _⟩
        exact hs ⟨hsI, ⟨lt_of_le_of_ne hs_lo (Ne.symm hs_not_end.1),
          lt_of_le_of_ne hs_hi hs_not_end.2⟩⟩
      rw [hempty, measure_empty]
  rw [lintegral_congr_ae hae, lintegral_indicator (hI.inter measurableSet_Ioo)]

/-! ### Strong Barrier Lemma (Lemma 6.2) -/

private lemma weighted_amgm_pow {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    s ^ a * (1 - s) ^ b ≤
      (a : ℝ) ^ a * (b : ℝ) ^ b / ((a + b : ℕ) : ℝ) ^ (a + b) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hab_pos : (0 : ℝ) < ((a + b : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < a + b)
  let w1 : ℝ := (a : ℝ) / ((a + b : ℕ) : ℝ)
  let w2 : ℝ := (b : ℝ) / ((a + b : ℕ) : ℝ)
  let p1 : ℝ := s / (a : ℝ)
  let p2 : ℝ := (1 - s) / (b : ℝ)
  have hw : w1 + w2 = 1 := by
    dsimp only [w1, w2]; push_cast; field_simp [hab_pos.ne']
  have hgm : p1 ^ w1 * p2 ^ w2 ≤ w1 * p1 + w2 * p2 :=
    Real.geom_mean_le_arith_mean2_weighted (by positivity) (by positivity)
      (div_nonneg hs0 ha_pos.le) (div_nonneg (sub_nonneg.mpr hs1) hb_pos.le) hw
  have hrhs : w1 * p1 + w2 * p2 = 1 / ((a + b : ℕ) : ℝ) := by
    dsimp only [w1, w2, p1, p2]
    field_simp [ha_pos.ne', hb_pos.ne', hab_pos.ne']
    ring
  rw [hrhs] at hgm
  have hpow := pow_le_pow_left₀ (by positivity) hgm (a + b)
  rw [mul_pow, ← Real.rpow_natCast (p1 ^ w1), ← Real.rpow_natCast (p2 ^ w2),
    ← Real.rpow_mul (div_nonneg hs0 ha_pos.le),
    ← Real.rpow_mul (div_nonneg (sub_nonneg.mpr hs1) hb_pos.le)] at hpow
  have hwa : w1 * ((a + b : ℕ) : ℝ) = (a : ℝ) := by dsimp only [w1]; field_simp [hab_pos.ne']
  have hwb : w2 * ((a + b : ℕ) : ℝ) = (b : ℝ) := by dsimp only [w2]; field_simp [hab_pos.ne']
  rw [hwa, hwb, Real.rpow_natCast, Real.rpow_natCast, div_pow, div_pow, one_div, inv_pow] at hpow
  have hmul := mul_le_mul_of_nonneg_right hpow
    (mul_nonneg (pow_nonneg ha_pos.le a) (pow_nonneg hb_pos.le b))
  have hl : s ^ a / (a : ℝ) ^ a * ((1 - s) ^ b / (b : ℝ) ^ b) * ((a : ℝ) ^ a * (b : ℝ) ^ b) =
      s ^ a * (1 - s) ^ b := by
    field_simp [(pow_pos ha_pos a).ne', (pow_pos hb_pos b).ne']
  rw [hl, inv_mul_eq_div] at hmul
  exact hmul

private lemma stirling_binom_pow_bound {m a : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ m - a) :
    ((m + 1).factorial : ℝ) /
        ((a.factorial : ℝ) * (a : ℝ) * ((m - a).factorial : ℝ) * ((m - a : ℕ) : ℝ)) *
        ((a : ℝ) ^ a * ((m - a : ℕ) : ℝ) ^ (m - a) / (m : ℝ) ^ m) ≤
      (Real.exp (1 / 12) / Real.sqrt (2 * Real.pi)) * (3 * Real.sqrt 3) /
        (((min a (m - a) : ℕ) : ℝ) * Real.sqrt ((min a (m - a) : ℕ) : ℝ)) := by
  set b := m - a
  set r := min a b
  have hab : a + b = m := by omega
  have hm1 : 1 ≤ m := by omega
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
  have hmax_pos : (0 : ℝ) < ((max a b : ℕ) : ℝ) := by exact_mod_cast (show 0 < max a b by omega)
  have hst_m := factorial_le_stirling_mul_exp hm1
  have hst_a := Stirling.le_factorial_stirling a
  have hst_b := Stirling.le_factorial_stirling b
  have hexp12 : Real.exp (1 / (12 * (m : ℝ))) ≤ Real.exp (1 / 12) := by
    apply Real.exp_le_exp.mpr
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [show (1 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm1]
  have hm_fac : ((m + 1).factorial : ℝ) ≤
      ((m + 1 : ℕ) : ℝ) * Real.sqrt (2 * Real.pi * (m : ℝ)) *
        ((m : ℝ) / Real.exp 1) ^ m * Real.exp (1 / 12) := by
    have h1 : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ m
    rw [h1]
    have h2 : (m.factorial : ℝ) ≤ Real.sqrt (2 * Real.pi * (m : ℝ)) *
        ((m : ℝ) / Real.exp 1) ^ m * Real.exp (1 / 12) :=
      hst_m.trans (mul_le_mul_of_nonneg_left hexp12 (by positivity))
    calc ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ)
        ≤ ((m + 1 : ℕ) : ℝ) * (Real.sqrt (2 * Real.pi * (m : ℝ)) *
            ((m : ℝ) / Real.exp 1) ^ m * Real.exp (1 / 12)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  have hden_lb : Real.sqrt (2 * Real.pi * (a : ℝ)) * ((a : ℝ) / Real.exp 1) ^ a * (a : ℝ) *
      (Real.sqrt (2 * Real.pi * (b : ℝ)) * ((b : ℝ) / Real.exp 1) ^ b * (b : ℝ)) ≤
      (a.factorial : ℝ) * (a : ℝ) * (b.factorial : ℝ) * (b : ℝ) := by
    have h1 : Real.sqrt (2 * Real.pi * (a : ℝ)) * ((a : ℝ) / Real.exp 1) ^ a * (a : ℝ) ≤
        (a.factorial : ℝ) * (a : ℝ) := mul_le_mul_of_nonneg_right hst_a ha_pos.le
    have h2 : Real.sqrt (2 * Real.pi * (b : ℝ)) * ((b : ℝ) / Real.exp 1) ^ b * (b : ℝ) ≤
        (b.factorial : ℝ) * (b : ℝ) := mul_le_mul_of_nonneg_right hst_b hb_pos.le
    calc _ ≤ ((a.factorial : ℝ) * (a : ℝ)) * ((b.factorial : ℝ) * (b : ℝ)) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = _ := by ring
  have hstep1 : ((m + 1).factorial : ℝ) /
      ((a.factorial : ℝ) * (a : ℝ) * (b.factorial : ℝ) * (b : ℝ)) *
      ((a : ℝ) ^ a * (b : ℝ) ^ b / (m : ℝ) ^ m) ≤
      (Real.exp (1 / 12) / Real.sqrt (2 * Real.pi)) *
        (((m + 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ) /
          ((a : ℝ) * (b : ℝ) * Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ))) := by
    have hdiv : ((m + 1).factorial : ℝ) /
        ((a.factorial : ℝ) * (a : ℝ) * (b.factorial : ℝ) * (b : ℝ)) ≤
        (((m + 1 : ℕ) : ℝ) * Real.sqrt (2 * Real.pi * (m : ℝ)) *
          ((m : ℝ) / Real.exp 1) ^ m * Real.exp (1 / 12)) /
        (Real.sqrt (2 * Real.pi * (a : ℝ)) * ((a : ℝ) / Real.exp 1) ^ a * (a : ℝ) *
          (Real.sqrt (2 * Real.pi * (b : ℝ)) * ((b : ℝ) / Real.exp 1) ^ b * (b : ℝ))) :=
      div_le_div₀ (by positivity) hm_fac (by positivity) hden_lb
    refine (mul_le_mul_of_nonneg_right hdiv (by positivity)).trans_eq ?_
    have hexp_eq : (Real.exp 1) ^ a * (Real.exp 1) ^ b = (Real.exp 1) ^ m := by
      rw [← pow_add, hab]
    have hsq_m : Real.sqrt (2 * Real.pi * (m : ℝ)) = Real.sqrt (2 * Real.pi) * Real.sqrt (m : ℝ) :=
      Real.sqrt_mul (by positivity) _
    have hsq_a : Real.sqrt (2 * Real.pi * (a : ℝ)) = Real.sqrt (2 * Real.pi) * Real.sqrt (a : ℝ) :=
      Real.sqrt_mul (by positivity) _
    have hsq_b : Real.sqrt (2 * Real.pi * (b : ℝ)) = Real.sqrt (2 * Real.pi) * Real.sqrt (b : ℝ) :=
      Real.sqrt_mul (by positivity) _
    rw [hsq_m, hsq_a, hsq_b, div_pow, div_pow, div_pow]
    have hne1 : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    have hne2 : (Real.exp 1) ^ a ≠ 0 := by positivity
    have hne3 : (Real.exp 1) ^ b ≠ 0 := by positivity
    have hne4 : (Real.exp 1) ^ m ≠ 0 := by positivity
    have hne5 : (a : ℝ) ^ a ≠ 0 := by positivity
    have hne6 : (b : ℝ) ^ b ≠ 0 := by positivity
    have hne7 : (m : ℝ) ^ m ≠ 0 := by positivity
    have hne8 : Real.sqrt (a : ℝ) ≠ 0 := by positivity
    have hne9 : Real.sqrt (b : ℝ) ≠ 0 := by positivity
    field_simp [hne1, hne2, hne3, hne4, hne5, hne6, hne7, hne8, hne9, ha_pos.ne', hb_pos.ne']
    rw [← hexp_eq]
  have hprod_ab : (a : ℝ) * (b : ℝ) = (r : ℝ) * ((max a b : ℕ) : ℝ) := by
    exact_mod_cast (min_mul_max a b).symm
  have hsq_ab : Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ) =
      Real.sqrt (r : ℝ) * Real.sqrt ((max a b : ℕ) : ℝ) := by
    rw [← Real.sqrt_mul ha_pos.le, ← Real.sqrt_mul hr_pos.le, hprod_ab]
  have hmax3 : ((m + 1 : ℕ) : ℝ) ≤ 3 * ((max a b : ℕ) : ℝ) := by
    exact_mod_cast (show m + 1 ≤ 3 * max a b by omega)
  have hstep2 : ((m + 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ) /
      ((a : ℝ) * (b : ℝ) * Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ)) ≤
      (3 * Real.sqrt 3) / ((r : ℝ) * Real.sqrt (r : ℝ)) := by
    rw [show (a : ℝ) * (b : ℝ) * Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ) =
      ((a : ℝ) * (b : ℝ)) * (Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ)) by ring, hprod_ab, hsq_ab]
    have hsq_m3 : Real.sqrt (m : ℝ) ≤ Real.sqrt 3 * Real.sqrt ((max a b : ℕ) : ℝ) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_le_sqrt
        (by linarith [show (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ m])
    have hnum : ((m + 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ) ≤
        (3 * Real.sqrt 3) * (((max a b : ℕ) : ℝ) * Real.sqrt ((max a b : ℕ) : ℝ)) := by
      calc ((m + 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ)
          ≤ (3 * ((max a b : ℕ) : ℝ)) * (Real.sqrt 3 * Real.sqrt ((max a b : ℕ) : ℝ)) :=
            mul_le_mul hmax3 hsq_m3 (Real.sqrt_nonneg _) (by positivity)
        _ = _ := by ring
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc ((m + 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ) * ((r : ℝ) * Real.sqrt (r : ℝ))
        ≤ (3 * Real.sqrt 3) * (((max a b : ℕ) : ℝ) * Real.sqrt ((max a b : ℕ) : ℝ)) *
            ((r : ℝ) * Real.sqrt (r : ℝ)) :=
          mul_le_mul_of_nonneg_right hnum (by positivity)
      _ = (3 * Real.sqrt 3) * (((r : ℝ) * ((max a b : ℕ) : ℝ)) *
            (Real.sqrt (r : ℝ) * Real.sqrt ((max a b : ℕ) : ℝ))) := by ring
  calc _ ≤ (Real.exp (1 / 12) / Real.sqrt (2 * Real.pi)) *
            (((m + 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ) /
              ((a : ℝ) * (b : ℝ) * Real.sqrt (a : ℝ) * Real.sqrt (b : ℝ))) := hstep1
    _ ≤ (Real.exp (1 / 12) / Real.sqrt (2 * Real.pi)) *
          ((3 * Real.sqrt 3) / ((r : ℝ) * Real.sqrt (r : ℝ))) :=
        mul_le_mul_of_nonneg_left hstep2 (by positivity)
    _ = _ := by ring

private lemma inv_mul_sqrt_le_two_sub {n : ℕ} (hn : 2 ≤ n) :
    (1 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) ≤
      2 * (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hsq_n : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsq_n1 : 0 < Real.sqrt ((n - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hn1_pos
  have hsq_le : Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le n 1)
  have hdiff_sq : (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) *
      (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) = 1 := by
    have hsub : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
      have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one]
      linarith
    nlinarith [Real.mul_self_sqrt hn_pos.le, Real.mul_self_sqrt hn1_pos.le]
  have hsub_eq : 1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ) =
      1 / (Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) *
        (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ))) := by
    have hsum_pos : 0 < Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ) := by linarith
    field_simp [hsq_n.ne', hsq_n1.ne', hsum_pos.ne']
    linarith
  rw [hsub_eq, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
    calc Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ)
        ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
          mul_le_mul_of_nonneg_right hsq_le hsq_n.le
      _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  nlinarith

private lemma sum_Icc_sub_telescope (f : ℕ → ℝ) (N k : ℕ) (hN : 1 ≤ N) :
    ∑ m ∈ Finset.Icc N k, (f (m - 1) - f m) = if N ≤ k then f (N - 1) - f k else 0 := by
  induction k with
  | zero =>
    have h0 : ¬ N ≤ 0 := by omega
    simp [Finset.Icc_eq_empty h0, h0]
  | succ k ih =>
    by_cases hNk : N ≤ k + 1
    · by_cases hNk' : N ≤ k
      · rw [Finset.sum_Icc_succ_top hNk, ih]
        simp only [hNk', hNk, ↓reduceIte, Nat.add_sub_cancel]; ring
      · have heq : N = k + 1 := by omega
        subst heq
        simp
    · simp [hNk, Finset.Icc_eq_empty (by omega : ¬ N ≤ k + 1)]

private lemma sum_inv_mul_sqrt_le {N k : ℕ} (hN : 2 ≤ N) :
    ∑ m ∈ Finset.Icc N k, (1 : ℝ) / ((m : ℝ) * Real.sqrt (m : ℝ)) ≤
      2 / Real.sqrt ((N - 1 : ℕ) : ℝ) := by
  calc ∑ m ∈ Finset.Icc N k, (1 : ℝ) / ((m : ℝ) * Real.sqrt (m : ℝ))
      ≤ ∑ m ∈ Finset.Icc N k,
          2 * (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) := by
        refine Finset.sum_le_sum fun m hm ↦ inv_mul_sqrt_le_two_sub ?_
        have := (Finset.mem_Icc.mp hm).1; omega
    _ = 2 * ∑ m ∈ Finset.Icc N k,
          (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ 2 * (1 / Real.sqrt ((N - 1 : ℕ) : ℝ)) := by
        rw [sum_Icc_sub_telescope (fun n ↦ 1 / Real.sqrt (n : ℝ)) N k (by omega)]
        split_ifs
        · exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by norm_num)
        · rw [mul_zero]; positivity
    _ = 2 / Real.sqrt ((N - 1 : ℕ) : ℝ) := by ring

private lemma integral_rpow_tail_bound {p C T : ℝ} (hp : 3 < p) (hC : 10 < C) (hT : 0 ≤ T) :
    ∫ t in (0 : ℝ)..T, (t + 1) ^ 2 * (t + C - 1) ^ (-p) ≤
      ((9 / 10 : ℝ) ^ (3 - p) / (p - 3)) * C ^ (3 - p) := by
  have h1 : ∀ t ∈ Icc (0 : ℝ) T,
      (t + 1) ^ 2 * (t + C - 1) ^ (-p) ≤ (t + C - 1) ^ (2 - p) := fun t ht ↦ by
    have hpos : 0 < t + C - 1 := by linarith [ht.1]
    have hsq : (t + 1) ^ 2 ≤ (t + C - 1) ^ 2 :=
      pow_le_pow_left₀ (by linarith [ht.1]) (by linarith) 2
    calc (t + 1) ^ 2 * (t + C - 1) ^ (-p)
        ≤ (t + C - 1) ^ 2 * (t + C - 1) ^ (-p) :=
          mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hpos.le _)
      _ = (t + C - 1) ^ (2 : ℝ) * (t + C - 1) ^ (-p) := by rw [Real.rpow_two]
      _ = (t + C - 1) ^ (2 - p) := by rw [← Real.rpow_add hpos]; ring_nf
  have hcontL : ContinuousOn (fun t : ℝ ↦ (t + 1) ^ 2 * (t + C - 1) ^ (-p)) (uIcc 0 T) := by
    rw [uIcc_of_le hT]
    refine ContinuousOn.mul (by fun_prop) (ContinuousOn.rpow_const (by fun_prop) fun t ht ↦ ?_)
    left; linarith [ht.1]
  have hcontR : ContinuousOn (fun t : ℝ ↦ (t + C - 1) ^ (2 - p)) (uIcc 0 T) := by
    rw [uIcc_of_le hT]
    refine ContinuousOn.rpow_const (by fun_prop) fun t ht ↦ ?_
    left; linarith [ht.1]
  have hmono : ∫ t in (0 : ℝ)..T, (t + 1) ^ 2 * (t + C - 1) ^ (-p) ≤
      ∫ t in (0 : ℝ)..T, (t + C - 1) ^ (2 - p) :=
    intervalIntegral.integral_mono_on hT hcontL.intervalIntegrable hcontR.intervalIntegrable h1
  let F : ℝ → ℝ := fun t ↦ (t + C - 1) ^ (3 - p) / (3 - p)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt F ((t + C - 1) ^ (2 - p)) t := fun t ht ↦ by
    rw [uIcc_of_le hT] at ht
    have hpos : 0 < t + C - 1 := by linarith [ht.1]
    have hlin : HasDerivAt (fun x : ℝ ↦ x + C - 1) 1 t := by
      simpa using ((hasDerivAt_id t).add_const C).sub_const 1
    have hrp := (Real.hasDerivAt_rpow_const (p := 3 - p) (Or.inl hpos.ne')).comp t hlin
    have h3p : (3 - p : ℝ) ≠ 0 := by linarith
    refine (hrp.div_const (3 - p)).congr_deriv ?_
    have hexp : 3 - p - 1 = 2 - p := by ring
    rw [hexp, mul_one, mul_div_cancel_left₀ _ h3p]
  have hftc : ∫ t in (0 : ℝ)..T, (t + C - 1) ^ (2 - p) = F T - F 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcontR.intervalIntegrable
  have hFT_le : F T ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (by linarith) _) (by linarith)
  have hF0 : -F 0 = (C - 1) ^ (3 - p) / (p - 3) := by
    dsimp only [F]
    rw [zero_add]
    have h3p : (3 - p : ℝ) ≠ 0 := by linarith
    have hp3 : (p - 3 : ℝ) ≠ 0 := by linarith
    field_simp [h3p, hp3]; ring
  have hC1 : (C - 1) ^ (3 - p) ≤ (9 / 10 : ℝ) ^ (3 - p) * C ^ (3 - p) := by
    calc (C - 1) ^ (3 - p)
        ≤ ((9 / 10 : ℝ) * C) ^ (3 - p) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      _ = (9 / 10 : ℝ) ^ (3 - p) * C ^ (3 - p) :=
          Real.mul_rpow (by norm_num) (by linarith)
  calc ∫ t in (0 : ℝ)..T, (t + 1) ^ 2 * (t + C - 1) ^ (-p)
      ≤ F T - F 0 := hmono.trans_eq hftc
    _ ≤ -F 0 := by linarith
    _ = (C - 1) ^ (3 - p) / (p - 3) := hF0
    _ ≤ ((9 / 10 : ℝ) ^ (3 - p) * C ^ (3 - p)) / (p - 3) :=
        div_le_div_of_nonneg_right hC1 (by linarith)
    _ = ((9 / 10 : ℝ) ^ (3 - p) / (p - 3)) * C ^ (3 - p) := by ring

private lemma integrableOn_finset_sum_real {ι : Type*} (s : Finset ι)
    {S : Set ℝ} {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) S volume) :
    IntegrableOn (fun t ↦ ∑ i ∈ s, f i t) S volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun t ↦ ∑ i ∈ insert a s, f i t) = fun t ↦ f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma setIntegral_finset_sum_real {ι : Type*} (s : Finset ι)
    {S : Set ℝ} {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, IntegrableOn (f i) S volume) :
    ∫ t in S, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in S, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrableOn_finset_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma strongBarrier_pointwise_sum_bound {m : ℕ} {μ C t : ℝ}
    (hμ_pos : 0 < μ) (hμ_hi : μ < 1 / 6) (hC : 10 < C) (ht_pos : 0 < t) :
    ∑ idx : Fin (m + 1),
      (if C - 1 < ((min (idx.1 + 1) (m + 1 - (idx.1 + 1)) : ℕ) : ℝ) ^ μ then
        (Ioc (0 : ℝ) (((min (idx.1 + 1) (m + 1 - (idx.1 + 1)) : ℕ) : ℝ) ^ μ - C + 1)).indicator
          (fun x ↦ (x + 1) ^ 2 / (((min idx.1 (m - idx.1) : ℕ) : ℝ) *
            Real.sqrt ((min idx.1 (m - idx.1) : ℕ) : ℝ))) t
      else 0) ≤
      8 * ((t + 1) ^ 2 * (t + C - 1) ^ (-(1 / (2 * μ)))) := by
  set p : ℝ := 1 / (2 * μ)
  let Mval : Fin (m + 1) → ℝ := fun idx ↦
    ((min (idx.1 + 1) (m + 1 - (idx.1 + 1)) : ℕ) : ℝ) ^ μ
  let fTerm : Fin (m + 1) → ℝ → ℝ := fun idx x ↦
    if C - 1 < Mval idx then
      (Ioc (0 : ℝ) (Mval idx - C + 1)).indicator
        (fun y ↦ (y + 1) ^ 2 / (((min idx.1 (m - idx.1) : ℕ) : ℝ) *
          Real.sqrt ((min idx.1 (m - idx.1) : ℕ) : ℝ))) x
    else 0
  change ∑ idx : Fin (m + 1), fTerm idx t ≤ 8 * ((t + 1) ^ 2 * (t + C - 1) ^ (-p))
  let L : ℝ := (t + C - 1) ^ (1 / μ) / 2
  have htC_gt9 : 9 < t + C - 1 := by linarith
  have hL_ge4 : 4 ≤ L := by
    dsimp only [L]
    have h16 : (6 : ℝ) ≤ 1 / μ := by rw [le_div_iff₀ hμ_pos]; linarith
    have hpow : (9 : ℝ) ^ (6 : ℝ) ≤ (t + C - 1) ^ (1 / μ) :=
      calc (9 : ℝ) ^ (6 : ℝ) ≤ (9 : ℝ) ^ (1 / μ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) h16
        _ ≤ (t + C - 1) ^ (1 / μ) :=
            Real.rpow_le_rpow (by norm_num) htC_gt9.le (by positivity)
    have h96 : (8 : ℝ) ≤ (9 : ℝ) ^ (6 : ℝ) := by
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    linarith
  set N : ℕ := ⌊L⌋₊
  have hN_ge4 : 4 ≤ N := Nat.le_floor hL_ge4
  have hactive : ∀ idx : Fin (m + 1), C - 1 < Mval idx → t ≤ Mval idx - C + 1 →
      N ≤ min idx.1 (m - idx.1) ∧ min idx.1 (m - idx.1) ≤ m := by
    intro idx hM htm
    have hmin_le : min (idx.1 + 1) (m + 1 - (idx.1 + 1)) ≤ 2 * min idx.1 (m - idx.1) := by
      have hge2 : 2 ≤ min (idx.1 + 1) (m + 1 - (idx.1 + 1)) := by
        by_contra hlt; push Not at hlt
        have h1 : ((min (idx.1 + 1) (m + 1 - (idx.1 + 1)) : ℕ) : ℝ) ≤ 1 := by
          exact_mod_cast (show min (idx.1 + 1) (m + 1 - (idx.1 + 1)) ≤ 1 by omega)
        have h2 : Mval idx ≤ 1 :=
          (Real.rpow_le_rpow (Nat.cast_nonneg _) h1 hμ_pos.le).trans_eq (Real.one_rpow μ)
        linarith
      omega
    have hM_le : Mval idx ≤ (2 * ((min idx.1 (m - idx.1) : ℕ) : ℝ)) ^ μ := by
      dsimp only [Mval]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hmin_le) hμ_pos.le
    have hpow_le : (t + C - 1) ^ (1 / μ) ≤ 2 * ((min idx.1 (m - idx.1) : ℕ) : ℝ) := by
      have h1 : t + C - 1 ≤ (2 * ((min idx.1 (m - idx.1) : ℕ) : ℝ)) ^ μ := by linarith
      calc (t + C - 1) ^ (1 / μ)
          ≤ ((2 * ((min idx.1 (m - idx.1) : ℕ) : ℝ)) ^ μ) ^ (1 / μ) :=
            Real.rpow_le_rpow (by linarith) h1 (by positivity)
        _ = 2 * ((min idx.1 (m - idx.1) : ℕ) : ℝ) := by
            rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hμ_pos.ne', Real.rpow_one]
    have hL_le : L ≤ ((min idx.1 (m - idx.1) : ℕ) : ℝ) := by dsimp only [L]; linarith
    exact ⟨Nat.floor_le_of_le hL_le, min_le_of_right_le (Nat.sub_le m idx.1)⟩
  let Sact : Finset (Fin (m + 1)) :=
    Finset.univ.filter fun idx ↦ C - 1 < Mval idx ∧ t ≤ Mval idx - C + 1
  have hsum_eq : ∑ idx : Fin (m + 1), fTerm idx t =
      (t + 1) ^ 2 * ∑ idx ∈ Sact,
        (1 : ℝ) / (((min idx.1 (m - idx.1) : ℕ) : ℝ) *
          Real.sqrt ((min idx.1 (m - idx.1) : ℕ) : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ Sact)]
    · refine Finset.sum_congr rfl fun idx hidx ↦ ?_
      have ⟨hM, htm⟩ := (Finset.mem_filter.mp hidx).2
      dsimp only [fTerm]
      simp only [hM, ↓reduceIte]
      rw [indicator_of_mem (show t ∈ Ioc (0 : ℝ) (Mval idx - C + 1) from ⟨ht_pos, htm⟩)]
      ring
    · intro idx _ hnot
      simp only [Sact, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt, not_le]
        at hnot
      dsimp only [fTerm]
      rcases hnot with h1 | h2
      · have hnotlt : ¬ C - 1 < Mval idx := not_lt.mpr h1
        simp only [hnotlt, ↓reduceIte]
      · split_ifs
        · rw [indicator_of_notMem (show t ∉ Ioc (0 : ℝ) (Mval idx - C + 1) from
            fun ht ↦ not_lt.mpr ht.2 h2)]
        · rfl
  have hfiber_sum : ∑ idx ∈ Sact,
      (1 : ℝ) / (((min idx.1 (m - idx.1) : ℕ) : ℝ) *
        Real.sqrt ((min idx.1 (m - idx.1) : ℕ) : ℝ)) ≤
      2 * ∑ r ∈ Finset.Icc N m, (1 : ℝ) / ((r : ℝ) * Real.sqrt (r : ℝ)) := by
    have hmaps : ∀ idx ∈ Sact, min idx.1 (m - idx.1) ∈ Finset.Icc N m := fun idx hidx ↦ by
      have ⟨hM, htm⟩ := (Finset.mem_filter.mp hidx).2
      exact Finset.mem_Icc.mpr (hactive idx hM htm)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ ?_
    have hcard : (Sact.filter fun idx : Fin (m + 1) ↦ min idx.1 (m - idx.1) = r).card ≤ 2 := by
      have hsub_pair : (Sact.filter fun idx : Fin (m + 1) ↦ min idx.1 (m - idx.1) = r).image
          Fin.val ⊆ {r, m - r} := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨idx, hidx, rfl⟩
        have hr : min idx.1 (m - idx.1) = r := (Finset.mem_filter.mp hidx).2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        have := idx.2
        omega
      calc (Sact.filter fun idx : Fin (m + 1) ↦ min idx.1 (m - idx.1) = r).card
          = ((Sact.filter fun idx : Fin (m + 1) ↦ min idx.1 (m - idx.1) = r).image
              Fin.val).card := (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ ≤ ({r, m - r} : Finset ℕ).card := Finset.card_le_card hsub_pair
        _ ≤ 2 := Finset.card_le_two
    calc ∑ idx ∈ Sact.filter (fun idx : Fin (m + 1) ↦ min idx.1 (m - idx.1) = r),
            (1 : ℝ) / (((min idx.1 (m - idx.1) : ℕ) : ℝ) *
              Real.sqrt ((min idx.1 (m - idx.1) : ℕ) : ℝ))
        = ∑ _idx ∈ Sact.filter (fun idx : Fin (m + 1) ↦ min idx.1 (m - idx.1) = r),
            (1 : ℝ) / ((r : ℝ) * Real.sqrt (r : ℝ)) :=
          Finset.sum_congr rfl fun idx hidx ↦ by rw [(Finset.mem_filter.mp hidx).2]
      _ = ((Sact.filter (fun idx : Fin (m + 1) ↦ min idx.1 (m - idx.1) = r)).card : ℝ) *
            ((1 : ℝ) / ((r : ℝ) * Real.sqrt (r : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * ((1 : ℝ) / ((r : ℝ) * Real.sqrt (r : ℝ))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  have htail : 2 * ∑ r ∈ Finset.Icc N m, (1 : ℝ) / ((r : ℝ) * Real.sqrt (r : ℝ)) ≤
      8 * (t + C - 1) ^ (-p) := by
    have h1 := sum_inv_mul_sqrt_le (N := N) (k := m) (by omega)
    have hN1_ge : L / 2 ≤ ((N - 1 : ℕ) : ℝ) := by
      have hlt : L < (N : ℝ) + 1 := Nat.lt_floor_add_one L
      have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub (show 1 ≤ N by omega), Nat.cast_one]
      have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge4
      linarith
    have hsq_L : Real.sqrt L = (t + C - 1) ^ p / Real.sqrt 2 := by
      dsimp only [L, p]
      rw [Real.sqrt_div (Real.rpow_nonneg (by linarith) _), Real.sqrt_eq_rpow,
        ← Real.rpow_mul (by linarith)]
      congr 2; ring
    have hsq_le : Real.sqrt (L / 2) ≤ Real.sqrt ((N - 1 : ℕ) : ℝ) := Real.sqrt_le_sqrt hN1_ge
    have hL2_pos : 0 < Real.sqrt (L / 2) := Real.sqrt_pos.mpr (by linarith)
    have hinv : 1 / Real.sqrt ((N - 1 : ℕ) : ℝ) ≤ 1 / Real.sqrt (L / 2) :=
      one_div_le_one_div_of_le hL2_pos hsq_le
    have hL2_eq : 1 / Real.sqrt (L / 2) = 2 * (t + C - 1) ^ (-p) := by
      rw [Real.sqrt_div (by linarith), hsq_L, div_div, Real.mul_self_sqrt (by norm_num),
        one_div_div, Real.rpow_neg (by linarith), div_eq_mul_inv]
    calc 2 * ∑ r ∈ Finset.Icc N m, (1 : ℝ) / ((r : ℝ) * Real.sqrt (r : ℝ))
        ≤ 2 * (2 / Real.sqrt ((N - 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = 4 * (1 / Real.sqrt ((N - 1 : ℕ) : ℝ)) := by ring
      _ ≤ 4 * (1 / Real.sqrt (L / 2)) := mul_le_mul_of_nonneg_left hinv (by norm_num)
      _ = 8 * (t + C - 1) ^ (-p) := by rw [hL2_eq]; ring
  rw [hsum_eq]
  calc (t + 1) ^ 2 * ∑ idx ∈ Sact,
          (1 : ℝ) / (((min idx.1 (m - idx.1) : ℕ) : ℝ) *
            Real.sqrt ((min idx.1 (m - idx.1) : ℕ) : ℝ))
      ≤ (t + 1) ^ 2 * (2 * ∑ r ∈ Finset.Icc N m, (1 : ℝ) / ((r : ℝ) * Real.sqrt (r : ℝ))) :=
        mul_le_mul_of_nonneg_left hfiber_sum (sq_nonneg _)
    _ ≤ (t + 1) ^ 2 * (8 * (t + C - 1) ^ (-p)) :=
        mul_le_mul_of_nonneg_left htail (sq_nonneg _)
    _ = 8 * ((t + 1) ^ 2 * (t + C - 1) ^ (-p)) := by ring

/-- **Lemma 6.2** (volume form): for fixed `ε ∈ (0, 1 / 12)`, there exists `K = K(ε) > 0` such
that uniformly for `1 ≤ k ≤ v` and `C > 10`,
`|Vol(strongBarrierRegion k v C ε) - Vol(smirnovRegion k 1 v)| ≤ K C^{-ε} Vol(smirnovRegion k 1 v)`.
-/
theorem exists_strongBarrierRegion_volume_asymp {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 12) :
    ∃ K : ℝ, 0 < K ∧ ∀ {k : ℕ} {v C : ℝ}, 1 ≤ k → (k : ℝ) ≤ v → 10 < C →
      |(volume (strongBarrierRegion k v C ε)).toReal - (volume (smirnovRegion k 1 v)).toReal| ≤
        K * C ^ (-ε) * (volume (smirnovRegion k 1 v)).toReal := by
  obtain ⟨C_S, hCS_pos, hCS⟩ := exists_smirnovProb_le
  set μ : ℝ := 1 / 6 - ε
  set p : ℝ := 1 / (2 * μ)
  have hμ_lo : 1 / 12 < μ := by dsimp only [μ]; linarith
  have hμ_hi : μ < 1 / 6 := by dsimp only [μ]; linarith
  have hμ_pos : 0 < μ := by linarith
  have hp_gt3 : 3 < p := by
    dsimp only [p]
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have h3mp_le : 3 - p ≤ -ε := by
    dsimp only [p, μ]
    have hden : 0 < 2 * (1 / 6 - ε) := by linarith
    rw [le_neg, sub_eq_add_neg, neg_add, neg_neg]
    have : 1 / (2 * (1 / 6 - ε)) - 3 = 18 * ε / (1 - 6 * ε) := by
      have h16 : (1 - 6 * ε : ℝ) ≠ 0 := by linarith
      field_simp [hden.ne', h16]; ring
    rw [show -3 + 1 / (2 * (1 / 6 - ε)) = 1 / (2 * (1 / 6 - ε)) - 3 by ring, this,
      le_div_iff₀ (by linarith)]
    nlinarith
  let K_st : ℝ := (Real.exp (1 / 12) / Real.sqrt (2 * Real.pi)) * (3 * Real.sqrt 3)
  let K_slice : ℝ := 8 * C_S ^ 2 * K_st
  let K : ℝ := K_slice * 8 * ((9 / 10 : ℝ) ^ (3 - p) / (p - 3))
  have hK_pos : 0 < K := by
    dsimp only [K, K_slice, K_st]
    have hp3 : 0 < p - 3 := by linarith
    positivity
  refine ⟨K, hK_pos, fun {k} {v C} hk hkv hC ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hv_pos : 0 < v := lt_of_lt_of_le (by exact_mod_cast (Nat.succ_pos m)) hkv
  have hsub : strongBarrierRegion (m + 1) v C ε ⊆ smirnovRegion (m + 1) 1 v :=
    fun _ h ↦ (mem_strongBarrierRegion_iff.mp h).1
  have hvol_le : (volume (strongBarrierRegion (m + 1) v C ε)).toReal ≤
      (volume (smirnovRegion (m + 1) 1 v)).toReal :=
    ENNReal.toReal_mono (volume_smirnovRegion_ne_top _ _ _) (measure_mono hsub)
  rw [abs_of_nonpos (sub_nonpos.mpr hvol_le), neg_sub]
  have hdiff_eq : (volume (smirnovRegion (m + 1) 1 v)).toReal -
      (volume (strongBarrierRegion (m + 1) v C ε)).toReal =
      (volume (smirnovRegion (m + 1) 1 v \ strongBarrierRegion (m + 1) v C ε)).toReal := by
    rw [measure_sdiff hsub (measurableSet_strongBarrierRegion _ _ _ _).nullMeasurableSet
      (ne_top_of_le_ne_top (volume_smirnovRegion_ne_top _ _ _) (measure_mono hsub)),
      ENNReal.toReal_sub_of_le (measure_mono hsub) (volume_smirnovRegion_ne_top _ _ _)]
  rw [hdiff_eq]
  let Mval : Fin (m + 1) → ℝ := fun idx ↦
    ((min (idx.1 + 1) (m + 1 - (idx.1 + 1)) : ℕ) : ℝ) ^ μ
  let badSlice : Fin (m + 1) → Set (Fin (m + 1) → ℝ) := fun idx ↦
    smirnovRegion (m + 1) 1 v ∩ {ξ | ξ idx ∈ Iic (((idx.1 + 1 : ℝ) + Mval idx - C) / v)}
  have hcover : smirnovRegion (m + 1) 1 v \ strongBarrierRegion (m + 1) v C ε ⊆
      ⋃ idx : Fin (m + 1), badSlice idx := by
    intro ξ ⟨hS, hnot⟩
    rw [mem_strongBarrierRegion_iff] at hnot
    push Not at hnot
    obtain ⟨idx, hidx⟩ := hnot hS
    exact mem_iUnion.mpr ⟨idx, hS, hidx.le⟩
  have hsum_le : (volume (smirnovRegion (m + 1) 1 v \ strongBarrierRegion (m + 1) v C ε)).toReal ≤
      ∑ idx : Fin (m + 1), (volume (badSlice idx)).toReal := by
    have h1 : volume (smirnovRegion (m + 1) 1 v \ strongBarrierRegion (m + 1) v C ε) ≤
        ∑ idx : Fin (m + 1), volume (badSlice idx) :=
      (measure_mono hcover).trans (measure_iUnion_fintype_le _ _)
    have hfin : ∀ idx : Fin (m + 1), volume (badSlice idx) ≠ ⊤ := fun idx ↦
      ne_top_of_le_ne_top (volume_smirnovRegion_ne_top _ _ _) (measure_mono inter_subset_left)
    calc (volume (smirnovRegion (m + 1) 1 v \ strongBarrierRegion (m + 1) v C ε)).toReal
        ≤ (∑ idx : Fin (m + 1), volume (badSlice idx)).toReal :=
          ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun idx _ ↦ hfin idx) h1
      _ = ∑ idx : Fin (m + 1), (volume (badSlice idx)).toReal :=
          ENNReal.toReal_sum fun idx _ ↦ hfin idx
  let w : ℝ := v - ((m + 1 : ℕ) : ℝ) + 1
  have hw_ge1 : 1 ≤ w := by dsimp only [w]; linarith
  have hfac_pos : (0 : ℝ) < ((m + 1).factorial : ℝ) := by positivity
  have hvol_lb : w / (v * ((m + 1).factorial : ℝ)) ≤
      (volume (smirnovRegion (m + 1) 1 v)).toReal := by
    have h1 := (smirnovProb_one_asymp (Nat.succ_pos m) hkv).1
    rw [smirnovProb_eq_factorial_mul_volume] at h1
    rw [div_mul_eq_div_div, div_le_iff₀ hfac_pos]
    simpa [w, mul_comm] using h1
  let fTerm : Fin (m + 1) → ℝ → ℝ := fun idx t ↦
    if C - 1 < Mval idx then
      (Ioc (0 : ℝ) (Mval idx - C + 1)).indicator
        (fun x ↦ (x + 1) ^ 2 / (((min idx.1 (m - idx.1) : ℕ) : ℝ) *
          Real.sqrt ((min idx.1 (m - idx.1) : ℕ) : ℝ))) t
    else 0
  have hslice_bound : ∀ idx : Fin (m + 1),
      (volume (badSlice idx)).toReal ≤
        (K_slice * (w / (v * ((m + 1).factorial : ℝ)))) * ∫ t in Ioc (0 : ℝ) v, fTerm idx t := by
    intro idx
    have hslice_eq := volume_smirnovRegion_inter_coord idx hv_pos
      (I := Iic (((idx.1 + 1 : ℝ) + Mval idx - C) / v)) measurableSet_Iic
    by_cases hM : C - 1 < Mval idx
    · have hmin_ge2 : 2 ≤ min (idx.1 + 1) (m + 1 - (idx.1 + 1)) := by
        by_contra hlt
        push Not at hlt
        have hle1 : ((min (idx.1 + 1) (m + 1 - (idx.1 + 1)) : ℕ) : ℝ) ≤ 1 := by
          exact_mod_cast (show min (idx.1 + 1) (m + 1 - (idx.1 + 1)) ≤ 1 by omega)
        have hMle : Mval idx ≤ 1 := by
          dsimp only [Mval]
          exact (Real.rpow_le_rpow (Nat.cast_nonneg _) hle1 hμ_pos.le).trans_eq (Real.one_rpow μ)
        linarith
      have ha1 : 1 ≤ idx.1 := by omega
      have hb1 : 1 ≤ m - idx.1 := by omega
      have hr1 : 1 ≤ min idx.1 (m - idx.1) := by omega
      set a := idx.1
      set b := m - idx.1
      set r := min a b
      set hi := ((a + 1 : ℝ) + Mval idx - C) / v
      set U := min hi 1
      have hlo_lt_U : (a : ℝ) / v < U := by
        refine lt_min ?_ ?_
        · exact div_lt_div_of_pos_right (by linarith) hv_pos
        · rw [div_lt_one hv_pos]
          have : (a : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast idx.2
          linarith
      let A_idx : ℝ := K_slice * (w / ((m + 1).factorial : ℝ)) /
        ((r : ℝ) * Real.sqrt (r : ℝ))
      have hA_nonneg : 0 ≤ A_idx := by
        dsimp only [A_idx, K_slice, K_st]; positivity
      have hint_le : ∀ s ∈ Iic hi ∩ Ioo ((a : ℝ) / v) 1,
          ENNReal.ofReal (s ^ a * (1 - s) ^ b) *
            volume (smirnovRegion a 1 (v * s)) *
            volume (smirnovRegion b (v * s - (a : ℝ)) (v * (1 - s))) ≤
          ENNReal.ofReal (A_idx * (v * s - (a : ℝ) + 1) ^ 2) := by
        intro s ⟨hs_hi, hs_lo, hs_lt1⟩
        have hs_pos : 0 < s := lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg _) hv_pos.le) hs_lo
        have h1s_pos : 0 < 1 - s := sub_pos.mpr hs_lt1
        have ht_pos : 0 < v * s - (a : ℝ) := by
          have := (div_lt_iff₀ hv_pos).mp hs_lo; linarith
        have hvs_pos : 0 < v * s := mul_pos hv_pos hs_pos
        have hv1s_pos : 0 < v * (1 - s) := mul_pos hv_pos h1s_pos
        have hvol_a : volume (smirnovRegion a 1 (v * s)) =
            ENNReal.ofReal (smirnovProb a 1 (v * s) / (a.factorial : ℝ)) := by
          have h1 := smirnovProb_eq_factorial_mul_volume a 1 (v * s)
          have h2 : (volume (smirnovRegion a 1 (v * s))).toReal =
              smirnovProb a 1 (v * s) / (a.factorial : ℝ) := by
            rw [h1, mul_div_cancel_left₀ _ (by positivity)]
          rw [← h2, ENNReal.ofReal_toReal (volume_smirnovRegion_ne_top _ _ _)]
        have hvol_b : volume (smirnovRegion b (v * s - (a : ℝ)) (v * (1 - s))) =
            ENNReal.ofReal (smirnovProb b (v * s - (a : ℝ)) (v * (1 - s)) / (b.factorial : ℝ)) := by
          have h1 := smirnovProb_eq_factorial_mul_volume b (v * s - (a : ℝ)) (v * (1 - s))
          have h2 : (volume (smirnovRegion b (v * s - (a : ℝ)) (v * (1 - s)))).toReal =
              smirnovProb b (v * s - (a : ℝ)) (v * (1 - s)) / (b.factorial : ℝ) := by
            rw [h1, mul_div_cancel_left₀ _ (by positivity)]
          rw [← h2, ENNReal.ofReal_toReal (volume_smirnovRegion_ne_top _ _ _)]
        have hQa_nn : 0 ≤ smirnovProb a 1 (v * s) / (a.factorial : ℝ) :=
          div_nonneg (smirnovProb_nonneg _ _ _) (by positivity)
        have hQb_nn : 0 ≤ smirnovProb b (v * s - (a : ℝ)) (v * (1 - s)) / (b.factorial : ℝ) :=
          div_nonneg (smirnovProb_nonneg _ _ _) (by positivity)
        rw [hvol_a, hvol_b, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (mul_nonneg (by positivity) hQa_nn)]
        apply ENNReal.ofReal_le_ofReal
        have hQa : smirnovProb a 1 (v * s) ≤ 2 * C_S * (v * s - (a : ℝ) + 2) / (a : ℝ) := by
          have h1 := hCS ha1 (u := 1) (v := v * s) zero_lt_one hvs_pos (by linarith)
          calc smirnovProb a 1 (v * s)
              ≤ C_S * (1 + 1) * (1 + v * s - (a : ℝ) + 1) / (a : ℝ) := h1
            _ = 2 * C_S * (v * s - (a : ℝ) + 2) / (a : ℝ) := by ring
        have hwb_eq : (v * s - (a : ℝ)) + v * (1 - s) - (b : ℝ) = w := by
          have hab_r : (a : ℝ) + (b : ℝ) = (m : ℝ) := by exact_mod_cast (show a + b = m by omega)
          dsimp only [w]; push_cast; linarith
        have hQb : smirnovProb b (v * s - (a : ℝ)) (v * (1 - s)) ≤
            2 * C_S * (v * s - (a : ℝ) + 1) * w / (b : ℝ) := by
          have h1 := hCS hb1 (u := v * s - (a : ℝ)) (v := v * (1 - s)) ht_pos hv1s_pos
            (by rw [hwb_eq]; linarith)
          rw [hwb_eq] at h1
          have hw2 : w + 1 ≤ 2 * w := by linarith
          calc smirnovProb b (v * s - (a : ℝ)) (v * (1 - s))
              ≤ C_S * (v * s - (a : ℝ) + 1) * (w + 1) / (b : ℝ) := h1
            _ ≤ C_S * (v * s - (a : ℝ) + 1) * (2 * w) / (b : ℝ) :=
                div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hw2 (by positivity)) (by positivity)
            _ = 2 * C_S * (v * s - (a : ℝ) + 1) * w / (b : ℝ) := by ring
        have hpow_le : s ^ a * (1 - s) ^ b ≤ (a : ℝ) ^ a * (b : ℝ) ^ b / (m : ℝ) ^ m := by
          have h1 := weighted_amgm_pow ha1 hb1 hs_pos.le hs_lt1.le
          have hab : a + b = m := by omega
          simpa [hab] using h1
        have hst := stirling_binom_pow_bound ha1 hb1
        have hprod_t : (v * s - (a : ℝ) + 2) * (v * s - (a : ℝ) + 1) ≤
            2 * (v * s - (a : ℝ) + 1) ^ 2 := by nlinarith
        have hQprod : smirnovProb a 1 (v * s) / (a.factorial : ℝ) *
            (smirnovProb b (v * s - (a : ℝ)) (v * (1 - s)) / (b.factorial : ℝ)) ≤
            (8 * C_S ^ 2 * w * (v * s - (a : ℝ) + 1) ^ 2) /
              ((a.factorial : ℝ) * (a : ℝ) * (b.factorial : ℝ) * (b : ℝ)) := by
          have h1 : smirnovProb a 1 (v * s) / (a.factorial : ℝ) ≤
              (2 * C_S * (v * s - (a : ℝ) + 2)) / ((a.factorial : ℝ) * (a : ℝ)) := by
            calc smirnovProb a 1 (v * s) / (a.factorial : ℝ)
                ≤ (2 * C_S * (v * s - (a : ℝ) + 2) / (a : ℝ)) / (a.factorial : ℝ) :=
                  div_le_div_of_nonneg_right hQa (by positivity)
              _ = _ := by rw [div_div, mul_comm (a : ℝ)]
          have h2 : smirnovProb b (v * s - (a : ℝ)) (v * (1 - s)) / (b.factorial : ℝ) ≤
              (2 * C_S * (v * s - (a : ℝ) + 1) * w) / ((b.factorial : ℝ) * (b : ℝ)) := by
            calc smirnovProb b (v * s - (a : ℝ)) (v * (1 - s)) / (b.factorial : ℝ)
                ≤ (2 * C_S * (v * s - (a : ℝ) + 1) * w / (b : ℝ)) / (b.factorial : ℝ) :=
                  div_le_div_of_nonneg_right hQb (by positivity)
              _ = _ := by rw [div_div, mul_comm (b : ℝ)]
          calc smirnovProb a 1 (v * s) / (a.factorial : ℝ) *
                (smirnovProb b (v * s - (a : ℝ)) (v * (1 - s)) / (b.factorial : ℝ))
              ≤ ((2 * C_S * (v * s - (a : ℝ) + 2)) / ((a.factorial : ℝ) * (a : ℝ))) *
                ((2 * C_S * (v * s - (a : ℝ) + 1) * w) / ((b.factorial : ℝ) * (b : ℝ))) :=
                mul_le_mul h1 h2 hQb_nn (by positivity)
            _ = (4 * C_S ^ 2 * w * ((v * s - (a : ℝ) + 2) * (v * s - (a : ℝ) + 1))) /
                  ((a.factorial : ℝ) * (a : ℝ) * (b.factorial : ℝ) * (b : ℝ)) := by ring
            _ ≤ (4 * C_S ^ 2 * w * (2 * (v * s - (a : ℝ) + 1) ^ 2)) /
                  ((a.factorial : ℝ) * (a : ℝ) * (b.factorial : ℝ) * (b : ℝ)) :=
                div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hprod_t (by positivity)) (by positivity)
            _ = _ := by ring
        calc s ^ a * (1 - s) ^ b * (smirnovProb a 1 (v * s) / (a.factorial : ℝ)) *
              (smirnovProb b (v * s - (a : ℝ)) (v * (1 - s)) / (b.factorial : ℝ))
            = s ^ a * (1 - s) ^ b * ((smirnovProb a 1 (v * s) / (a.factorial : ℝ)) *
              (smirnovProb b (v * s - (a : ℝ)) (v * (1 - s)) / (b.factorial : ℝ))) := by ring
          _ ≤ ((a : ℝ) ^ a * (b : ℝ) ^ b / (m : ℝ) ^ m) *
                ((8 * C_S ^ 2 * w * (v * s - (a : ℝ) + 1) ^ 2) /
                  ((a.factorial : ℝ) * (a : ℝ) * (b.factorial : ℝ) * (b : ℝ))) :=
              mul_le_mul hpow_le hQprod (mul_nonneg hQa_nn hQb_nn) (by positivity)
          _ = (8 * C_S ^ 2 * (w / ((m + 1).factorial : ℝ)) * (v * s - (a : ℝ) + 1) ^ 2) *
                (((m + 1).factorial : ℝ) /
                  ((a.factorial : ℝ) * (a : ℝ) * (b.factorial : ℝ) * (b : ℝ)) *
                  ((a : ℝ) ^ a * (b : ℝ) ^ b / (m : ℝ) ^ m)) := by
              field_simp [hfac_pos.ne']
          _ ≤ (8 * C_S ^ 2 * (w / ((m + 1).factorial : ℝ)) * (v * s - (a : ℝ) + 1) ^ 2) *
                (K_st / ((r : ℝ) * Real.sqrt (r : ℝ))) :=
              mul_le_mul_of_nonneg_left hst (by positivity)
          _ = A_idx * (v * s - (a : ℝ) + 1) ^ 2 := by dsimp only [A_idx, K_slice]; ring
      have hvol_le_int : volume (badSlice idx) ≤
          ENNReal.ofReal (∫ s in ((a : ℝ) / v)..U, A_idx * (v * s - (a : ℝ) + 1) ^ 2) := by
        have hcont : Continuous (fun s : ℝ ↦ A_idx * (v * s - (a : ℝ) + 1) ^ 2) := by fun_prop
        calc volume (badSlice idx)
            = ∫⁻ s in Iic hi ∩ Ioo ((a : ℝ) / v) 1,
                ENNReal.ofReal (s ^ a * (1 - s) ^ b) *
                  volume (smirnovRegion a 1 (v * s)) *
                  volume (smirnovRegion b (v * s - (a : ℝ)) (v * (1 - s))) := hslice_eq
          _ ≤ ∫⁻ s in Iic hi ∩ Ioo ((a : ℝ) / v) 1,
                ENNReal.ofReal (A_idx * (v * s - (a : ℝ) + 1) ^ 2) :=
              setLIntegral_mono' (measurableSet_Iic.inter measurableSet_Ioo) hint_le
          _ ≤ ∫⁻ s in Icc ((a : ℝ) / v) U,
                ENNReal.ofReal (A_idx * (v * s - (a : ℝ) + 1) ^ 2) :=
              lintegral_mono_set fun s ⟨h1, h2, h3⟩ ↦ ⟨h2.le, le_min h1 h3.le⟩
          _ = ENNReal.ofReal (∫ s in Icc ((a : ℝ) / v) U, A_idx * (v * s - (a : ℝ) + 1) ^ 2) := by
              rw [ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc
                (ae_restrict_of_forall_mem measurableSet_Icc fun s _ ↦
                  mul_nonneg hA_nonneg (sq_nonneg _))]
          _ = ENNReal.ofReal (∫ s in ((a : ℝ) / v)..U, A_idx * (v * s - (a : ℝ) + 1) ^ 2) := by
              rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hlo_lt_U.le]
      have hsub_int : ∫ s in ((a : ℝ) / v)..U, A_idx * (v * s - (a : ℝ) + 1) ^ 2 =
          (A_idx / v) * ∫ t in (0 : ℝ)..(v * U - (a : ℝ)), (t + 1) ^ 2 := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_mul_sub (f := fun t : ℝ ↦ (t + 1) ^ 2) hv_pos.ne' (a : ℝ)]
        simp only [smul_eq_mul, mul_div_cancel₀ _ hv_pos.ne', sub_self]
        ring
      have hvU_lo : 0 ≤ v * U - (a : ℝ) := by
        have := (div_lt_iff₀ hv_pos).mp hlo_lt_U; linarith
      have hvU_hi1 : v * U - (a : ℝ) ≤ Mval idx - C + 1 := by
        have h1 : U ≤ hi := min_le_left _ _
        have h2 : v * U ≤ (a + 1 : ℝ) + Mval idx - C := by
          calc v * U ≤ v * hi := mul_le_mul_of_nonneg_left h1 hv_pos.le
            _ = (a + 1 : ℝ) + Mval idx - C := by dsimp only [hi]; field_simp [hv_pos.ne']
        linarith
      have hvU_hi2 : v * U - (a : ℝ) ≤ v := by
        have h1 : U ≤ 1 := min_le_right _ _
        have h2 : v * U ≤ v := by nlinarith
        linarith [Nat.cast_nonneg (α := ℝ) a]
      have htoReal : (volume (badSlice idx)).toReal ≤
          (A_idx / v) * ∫ t in Ioc (0 : ℝ) (v * U - (a : ℝ)), (t + 1) ^ 2 := by
        have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le_int
        rw [hsub_int, intervalIntegral.integral_of_le hvU_lo, ENNReal.toReal_ofReal] at h1
        · exact h1
        · exact mul_nonneg (div_nonneg hA_nonneg hv_pos.le)
            (setIntegral_nonneg measurableSet_Ioc fun t _ ↦ sq_nonneg _)
      have hset_int : ∫ t in Ioc (0 : ℝ) (v * U - (a : ℝ)), (t + 1) ^ 2 ≤
          ∫ t in Ioc (0 : ℝ) v,
            (Ioc (0 : ℝ) (Mval idx - C + 1)).indicator (fun x ↦ (x + 1) ^ 2) t := by
        have hsub_ioc : Ioc (0 : ℝ) (v * U - (a : ℝ)) ⊆ Ioc (0 : ℝ) v :=
          Ioc_subset_Ioc_right hvU_hi2
        have h_int_ind : IntegrableOn
            ((Ioc (0 : ℝ) (Mval idx - C + 1)).indicator (fun x : ℝ ↦ (x + 1) ^ 2))
            (Ioc (0 : ℝ) v) volume :=
          (Continuous.integrableOn_Ioc (by fun_prop)).indicator measurableSet_Ioc
        calc ∫ t in Ioc (0 : ℝ) (v * U - (a : ℝ)), (t + 1) ^ 2
            = ∫ t in Ioc (0 : ℝ) (v * U - (a : ℝ)),
                (Ioc (0 : ℝ) (Mval idx - C + 1)).indicator (fun x ↦ (x + 1) ^ 2) t := by
              refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
              rw [indicator_of_mem
                (show t ∈ Ioc (0 : ℝ) (Mval idx - C + 1) from ⟨ht.1, ht.2.trans hvU_hi1⟩)]
          _ ≤ ∫ t in Ioc (0 : ℝ) v,
                (Ioc (0 : ℝ) (Mval idx - C + 1)).indicator (fun x ↦ (x + 1) ^ 2) t :=
              setIntegral_mono_set h_int_ind
                (ae_of_all _ fun t ↦ indicator_nonneg (fun _ _ ↦ sq_nonneg _) t)
                hsub_ioc.eventuallySubset
      have hrewrite : (A_idx / v) *
          ∫ t in Ioc (0 : ℝ) v,
            (Ioc (0 : ℝ) (Mval idx - C + 1)).indicator (fun x ↦ (x + 1) ^ 2) t =
          (K_slice * (w / (v * ((m + 1).factorial : ℝ)))) * ∫ t in Ioc (0 : ℝ) v, fTerm idx t := by
        have hcoeff : A_idx / v =
            (K_slice * (w / (v * ((m + 1).factorial : ℝ)))) *
              (1 / ((r : ℝ) * Real.sqrt (r : ℝ))) := by
          dsimp only [A_idx]; ring
        rw [hcoeff, mul_assoc, ← integral_const_mul]
        congr 1
        refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
        dsimp only [fTerm]; simp only [hM, ↓reduceIte]
        by_cases ht : t ∈ Ioc (0 : ℝ) (Mval idx - C + 1)
        · rw [indicator_of_mem ht, indicator_of_mem ht]; ring
        · rw [indicator_of_notMem ht, indicator_of_notMem ht, mul_zero]
      calc (volume (badSlice idx)).toReal
          ≤ (A_idx / v) * ∫ t in Ioc (0 : ℝ) (v * U - (a : ℝ)), (t + 1) ^ 2 := htoReal
        _ ≤ (A_idx / v) * ∫ t in Ioc (0 : ℝ) v,
              (Ioc (0 : ℝ) (Mval idx - C + 1)).indicator (fun x ↦ (x + 1) ^ 2) t :=
            mul_le_mul_of_nonneg_left hset_int (div_nonneg hA_nonneg hv_pos.le)
        _ = (K_slice * (w / (v * ((m + 1).factorial : ℝ)))) *
              ∫ t in Ioc (0 : ℝ) v, fTerm idx t := hrewrite
    · have hempty : Iic (((idx.1 + 1 : ℝ) + Mval idx - C) / v) ∩ Ioo ((idx.1 : ℝ) / v) 1 = ∅ := by
        ext s; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_empty_iff_false, iff_false]
        rintro ⟨h1, h2, _⟩
        have h3 := (le_div_iff₀ hv_pos).mp (h2.le.trans h1)
        have h4 : (idx.1 : ℝ) < (idx.1 + 1 : ℝ) + Mval idx - C := by
          have := (div_lt_div_iff_of_pos_right hv_pos).mp (lt_of_lt_of_le h2 h1); exact this
        linarith
      rw [hslice_eq, hempty, setLIntegral_empty, ENNReal.toReal_zero]
      have hzero : ∫ t in Ioc (0 : ℝ) v, fTerm idx t = 0 := by
        simp [fTerm, hM]
      rw [hzero, mul_zero]
  have hterm_int : ∀ idx : Fin (m + 1), IntegrableOn (fTerm idx) (Ioc (0 : ℝ) v) volume := by
    intro idx; dsimp only [fTerm]
    split_ifs
    · exact (Continuous.integrableOn_Ioc (by fun_prop)).indicator measurableSet_Ioc
    · exact integrableOn_zero
  have hpointwise : ∀ t ∈ Ioc (0 : ℝ) v,
      ∑ idx : Fin (m + 1), fTerm idx t ≤ 8 * ((t + 1) ^ 2 * (t + C - 1) ^ (-p)) :=
    fun _ ⟨ht_pos, _⟩ ↦ strongBarrier_pointwise_sum_bound hμ_pos hμ_hi hC ht_pos
  have hrhs_int : IntegrableOn (fun t : ℝ ↦ 8 * ((t + 1) ^ 2 * (t + C - 1) ^ (-p)))
      (Ioc (0 : ℝ) v) volume := by
    have hcont : ContinuousOn (fun t : ℝ ↦ 8 * ((t + 1) ^ 2 * (t + C - 1) ^ (-p)))
        (Icc (0 : ℝ) v) := by
      refine ContinuousOn.mul continuousOn_const (ContinuousOn.mul (by fun_prop)
        (ContinuousOn.rpow_const (by fun_prop) fun t ht ↦ Or.inl (by linarith [ht.1])))
    exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hC1 : (1 : ℝ) ≤ C := by linarith
  have hp3 : 0 < p - 3 := sub_pos.mpr hp_gt3
  have h910_nonneg : 0 ≤ (9 / 10 : ℝ) ^ (3 - p) / (p - 3) :=
    div_nonneg (Real.rpow_nonneg (by norm_num) _) hp3.le
  have hsum_int : ∑ idx : Fin (m + 1), ∫ t in Ioc (0 : ℝ) v, fTerm idx t ≤
      8 * (((9 / 10 : ℝ) ^ (3 - p) / (p - 3)) * C ^ (-ε)) := by
    rw [← setIntegral_finset_sum_real Finset.univ fun idx _ ↦ hterm_int idx]
    calc ∫ t in Ioc (0 : ℝ) v, ∑ idx : Fin (m + 1), fTerm idx t
        ≤ ∫ t in Ioc (0 : ℝ) v, 8 * ((t + 1) ^ 2 * (t + C - 1) ^ (-p)) :=
          setIntegral_mono_on (integrableOn_finset_sum_real _ fun idx _ ↦ hterm_int idx) hrhs_int
            measurableSet_Ioc hpointwise
      _ = 8 * ∫ t in (0 : ℝ)..v, (t + 1) ^ 2 * (t + C - 1) ^ (-p) := by
          rw [integral_const_mul, intervalIntegral.integral_of_le hv_pos.le]
      _ ≤ 8 * (((9 / 10 : ℝ) ^ (3 - p) / (p - 3)) * C ^ (3 - p)) :=
          mul_le_mul_of_nonneg_left (integral_rpow_tail_bound hp_gt3 hC hv_pos.le) (by norm_num)
      _ ≤ 8 * (((9 / 10 : ℝ) ^ (3 - p) / (p - 3)) * C ^ (-ε)) := by
          have hCpow : C ^ (3 - p) ≤ C ^ (-ε) :=
            Real.rpow_le_rpow_of_exponent_le hC1 h3mp_le
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hCpow h910_nonneg) (by norm_num)
  have hKslice_nonneg : 0 ≤ K_slice * (w / (v * ((m + 1).factorial : ℝ))) := by
    have hKst : 0 ≤ K_st := by dsimp only [K_st]; positivity
    have hKsl : 0 ≤ K_slice := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg C_S)) hKst
    exact mul_nonneg hKsl (div_nonneg (by linarith) (mul_nonneg hv_pos.le hfac_pos.le))
  calc (volume (smirnovRegion (m + 1) 1 v \ strongBarrierRegion (m + 1) v C ε)).toReal
      ≤ ∑ idx : Fin (m + 1), (volume (badSlice idx)).toReal := hsum_le
    _ ≤ ∑ idx : Fin (m + 1),
          (K_slice * (w / (v * ((m + 1).factorial : ℝ)))) *
            ∫ t in Ioc (0 : ℝ) v, fTerm idx t := Finset.sum_le_sum fun idx _ ↦ hslice_bound idx
    _ = (K_slice * (w / (v * ((m + 1).factorial : ℝ)))) *
          ∑ idx : Fin (m + 1), ∫ t in Ioc (0 : ℝ) v, fTerm idx t := by rw [Finset.mul_sum]
    _ ≤ (K_slice * (w / (v * ((m + 1).factorial : ℝ)))) *
          (8 * (((9 / 10 : ℝ) ^ (3 - p) / (p - 3)) * C ^ (-ε))) :=
        mul_le_mul_of_nonneg_left hsum_int hKslice_nonneg
    _ = K * C ^ (-ε) * (w / (v * ((m + 1).factorial : ℝ))) := by dsimp only [K]; ring
    _ ≤ K * C ^ (-ε) * (volume (smirnovRegion (m + 1) 1 v)).toReal :=
        mul_le_mul_of_nonneg_left hvol_lb
          (mul_nonneg hK_pos.le (Real.rpow_nonneg (by linarith) _))

/-- **Lemma 6.2**: for fixed `ε ∈ (0, 1 / 12)`, there exists
`K = K(ε) > 0` such that uniformly for `1 ≤ k ≤ v` and `C > 10`,
`|P[strongBarrierEvent k v C ε] - P[weakBarrierEvent k v]| ≤ K C^{-ε} P[weakBarrierEvent k v]`. -/
theorem exists_strongBarrierEvent_asymp {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 12) :
    ∃ K : ℝ, 0 < K ∧ ∀ {k : ℕ} {v C : ℝ}, 1 ≤ k → (k : ℝ) ≤ v → 10 < C →
      let μ := Measure.pi fun _ : Fin k ↦ TauCeti.Probability.uniformMeasure 0 1
      |μ.real (strongBarrierEvent k v C ε) - μ.real (weakBarrierEvent k v)| ≤
        K * C ^ (-ε) * μ.real (weakBarrierEvent k v) := by
  obtain ⟨K, hK_pos, hK⟩ := exists_strongBarrierRegion_volume_asymp hε0 hε1
  refine ⟨K, hK_pos, fun {k} {v C} hk hkv hC ↦ ?_⟩
  dsimp only
  rw [strongBarrierEvent_prob_eq, weakBarrierEvent_prob_eq, smirnovProb_eq_factorial_mul_volume,
    ← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg k.factorial)]
  calc (k.factorial : ℝ) *
        |(volume (strongBarrierRegion k v C ε)).toReal - (volume (smirnovRegion k 1 v)).toReal|
      ≤ (k.factorial : ℝ) * (K * C ^ (-ε) * (volume (smirnovRegion k 1 v)).toReal) :=
        mul_le_mul_of_nonneg_left (hK hk hkv hC) (Nat.cast_nonneg _)
    _ = K * C ^ (-ε) * ((k.factorial : ℝ) * (volume (smirnovRegion k 1 v)).toReal) := by ring

end Papers.arxiv_2603_19212
