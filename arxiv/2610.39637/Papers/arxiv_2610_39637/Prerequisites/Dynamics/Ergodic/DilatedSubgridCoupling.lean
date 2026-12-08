module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, Yong Su, "Solutions to several
   problems on infinite sumset configurations", arXiv:2610.39637 (v1),
   https://arxiv.org/abs/2610.39637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.AbelianFolnerSpectral
public import PaperLib.Dynamics.Ergodic.AbelianKroneckerFactor
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.MetricSpace.Basic

import PaperLib.Dynamics.Ergodic.DilatedKronecker
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Subgrid Empirical Limits and Dilated Kronecker Disintegration Couplings

This module constructs the $\ell$-divisible subgrid empirical probability limit $\tilde{\mu}_0$ on
$Y \times K_\alpha$ and establishes the bounded shift positivity and support concentration of the
dilated Kronecker disintegration couplings $(\nu_{z_1})_{z_1 \in K_\alpha}$ and $\sigma$ on
$Y \times Y$, following Ioannis Kousek, *Asymmetric infinite sumsets in large sets of integers*,
Forum of Mathematics, Sigma **14** (2026), Paper No. e7.

## Main results

- `MeasureTheory.exists_subgrid_folner_kronecker_limit`: weak$^*$ extraction of a Følner subgrid
  sequence $\Phi$ in $\mathbb{Z}$ and Borel probability measure $\tilde{\mu}_0$ on
  $Y \times K_\alpha$ concentrating on $\{(y, s) \mid \pi(y) = \pi(y_0) + \ell s\}$ with second
  marginal $m_\alpha$ and first marginal dominated by $\ell \cdot \mu$.
- `MeasureTheory.exists_shift_dilated_kronecker_coupling_pos`: existence of a bounded positive
  shift $1 \le t \le m + \ell$ with $\sigma(Y \times (t +_v \cdot)^{-1} E_Y) > 0$.
- `MeasureTheory.dilated_kronecker_coupling_support_null`: $\sigma$-almost every pair
  $(y_1, y_2) \in Y \times Y$ belongs to the topological support of $\nu_{\pi(y_1)}$.
-/

@[expose] public section

open Filter Function Set ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Divisible Subgrid Følner Sequences and Subgrid Empirical Limits -/

section SubgridLimit

private lemma finset_sum_measure_apply {ι X : Type*} [MeasurableSpace X] (S : Finset ι)
    (m : ι → Measure X) (A : Set X) :
    (∑ i ∈ S, m i) A = ∑ i ∈ S, m i A := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private lemma tendsto_sum_finset {ι α : Type*} (S : Finset ι) {l : Filter α}
    {f : ι → α → ℝ} {c : ι → ℝ} (hf : ∀ i ∈ S, Tendsto (f i) l (𝓝 (c i))) :
    Tendsto (fun a ↦ ∑ i ∈ S, f i a) l (𝓝 (∑ i ∈ S, c i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a T ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a T)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma measure_eq_of_forall_integral_continuousMap_eq {W : Type*} [TopologicalSpace W]
    [TopologicalSpace.MetrizableSpace W] [MeasurableSpace W] [BorelSpace W]
    {μ ν : Measure W} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : C(W, ℝ), ∫ w, f w ∂μ = ∫ w, f w ∂ν) : μ = ν :=
  ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ h f.toContinuousMap

private noncomputable def subgridFinset (ℓ : ℕ) (F : Finset ℤ) (r : ℤ) : Finset ℤ := by
  classical
  exact if hF : F.Nonempty then
    (Finset.Icc (min 0 (F.min' hF) - |r|) (max 0 (F.max' hF) + |r|)).filter
      (fun g ↦ (ℓ : ℤ) * g + r ∈ F)
  else ∅

private lemma mem_subgridFinset {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (F : Finset ℤ) (r g : ℤ) :
    g ∈ subgridFinset ℓ F r ↔ (ℓ : ℤ) * g + r ∈ F := by
  classical
  by_cases hF : F.Nonempty
  · simp only [subgridFinset, hF, ↓reduceDIte, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun h ↦ h.2, fun hmem ↦ ⟨?_, hmem⟩⟩
    have hmin : F.min' hF ≤ (ℓ : ℤ) * g + r := F.min'_le _ hmem
    have hmax : (ℓ : ℤ) * g + r ≤ F.max' hF := F.le_max' _ hmem
    have hℓ1 : (1 : ℤ) ≤ (ℓ : ℤ) := by exact_mod_cast hℓ
    have hr1 : -|r| ≤ r := neg_abs_le r
    have hr2 : r ≤ |r| := le_abs_self r
    have hmin0 : min 0 (F.min' hF) ≤ 0 := min_le_left 0 _
    have hminF : min 0 (F.min' hF) ≤ F.min' hF := min_le_right 0 _
    have hmax0 : 0 ≤ max 0 (F.max' hF) := le_max_left 0 _
    have hmaxF : F.max' hF ≤ max 0 (F.max' hF) := le_max_right 0 _
    have habs : 0 ≤ |r| := abs_nonneg r
    rcases le_or_gt 0 g with hg | hg
    · refine ⟨by linarith, ?_⟩
      have hmul : g ≤ (ℓ : ℤ) * g := by simpa using mul_le_mul_of_nonneg_right hℓ1 hg
      linarith
    · refine ⟨?_, by linarith⟩
      have hmul : (ℓ : ℤ) * g ≤ g := by
        simpa using mul_le_mul_of_nonpos_right hℓ1 (le_of_lt hg)
      linarith
  · simp only [subgridFinset, hF, ↓reduceDIte, Finset.notMem_empty, false_iff]
    exact fun hmem ↦ hF ⟨_, hmem⟩

private lemma subgrid_sum_eq {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (F : Finset ℤ) (H : ℤ → ℝ) :
    ∑ γ ∈ F, H γ =
      ∑ r ∈ Finset.range ℓ, ∑ g ∈ subgridFinset ℓ F (r : ℤ), H ((ℓ : ℤ) * g + (r : ℤ)) := by
  classical
  have hℓ0 : (0 : ℤ) < (ℓ : ℤ) := Nat.cast_pos.mpr hℓ
  rw [← Finset.sum_sigma (s := Finset.range ℓ) (t := fun r ↦ subgridFinset ℓ F (r : ℤ))
    (f := fun p ↦ H ((ℓ : ℤ) * p.2 + (p.1 : ℤ)))]
  refine (Finset.sum_nbij (fun p : (r : ℕ) × ℤ ↦ (ℓ : ℤ) * p.2 + (p.1 : ℤ)) ?_ ?_ ?_
    (fun _ _ ↦ rfl)).symm
  · intro p hp
    rw [Finset.mem_sigma] at hp
    exact (mem_subgridFinset hℓ F (p.1 : ℤ) p.2).mp hp.2
  · intro p hp q hq heq
    rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp hq
    dsimp only at heq
    have hp1 : (p.1 : ℤ) < (ℓ : ℤ) := Nat.cast_lt.mpr hp.1
    have hq1 : (q.1 : ℤ) < (ℓ : ℤ) := Nat.cast_lt.mpr hq.1
    have hp0 : (0 : ℤ) ≤ (p.1 : ℤ) := Nat.cast_nonneg p.1
    have hq0 : (0 : ℤ) ≤ (q.1 : ℤ) := Nat.cast_nonneg q.1
    have hg_eq : p.2 = q.2 := by
      rcases lt_trichotomy p.2 q.2 with hlt | h_eq | hgt
      · have hle : p.2 + 1 ≤ q.2 := by omega
        have hmul : (ℓ : ℤ) * (p.2 + 1) ≤ (ℓ : ℤ) * q.2 :=
          mul_le_mul_of_nonneg_left hle hℓ0.le
        nlinarith
      · exact h_eq
      · have hle : q.2 + 1 ≤ p.2 := by omega
        have hmul : (ℓ : ℤ) * (q.2 + 1) ≤ (ℓ : ℤ) * p.2 :=
          mul_le_mul_of_nonneg_left hle hℓ0.le
        nlinarith
    have hr_eq : p.1 = q.1 := by
      rw [hg_eq] at heq
      have : (p.1 : ℤ) = (q.1 : ℤ) := by linarith
      exact Nat.cast_injective this
    exact Sigma.ext hr_eq (heq_of_eq hg_eq)
  · intro γ hγ
    let r : ℕ := (γ % (ℓ : ℤ)).toNat
    let g : ℤ := γ / (ℓ : ℤ)
    have hmod_nn : 0 ≤ γ % (ℓ : ℤ) := Int.emod_nonneg γ hℓ0.ne'
    have hmod_lt : γ % (ℓ : ℤ) < (ℓ : ℤ) := Int.emod_lt_of_pos γ hℓ0
    have hr_cast : (r : ℤ) = γ % (ℓ : ℤ) := Int.toNat_of_nonneg hmod_nn
    have hr_lt : r < ℓ := by
      have : (r : ℤ) < (ℓ : ℤ) := by rwa [hr_cast]
      exact Nat.cast_lt.mp this
    have hdiv : (ℓ : ℤ) * g + (r : ℤ) = γ := by
      rw [hr_cast]
      linarith [Int.emod_add_mul_ediv γ (ℓ : ℤ)]
    refine ⟨⟨r, g⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hr_lt, ?_⟩, hdiv⟩
    rw [mem_subgridFinset hℓ, hdiv]
    exact hγ

private lemma card_subgrid_sum_eq {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (F : Finset ℤ) :
    (F.card : ℝ) = ∑ r ∈ Finset.range ℓ, ((subgridFinset ℓ F (r : ℤ)).card : ℝ) := by
  have h := subgrid_sum_eq hℓ F (fun _ ↦ (1 : ℝ))
  simpa using h

private lemma subgrid_sdiff_card_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (F : Finset ℤ) (r : ℤ) :
    (subgridFinset ℓ F 0 \ subgridFinset ℓ F r).card ≤
        F.card - (F ∩ F.image ((-r) + ·)).card ∧
      (subgridFinset ℓ F r \ subgridFinset ℓ F 0).card ≤
        F.card - (F ∩ F.image ((-r) + ·)).card := by
  classical
  have hℓ_ne : (ℓ : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hinj : Function.Injective (fun g : ℤ ↦ (ℓ : ℤ) * g) := mul_right_injective₀ hℓ_ne
  set Fr := F.image ((-r) + ·)
  have hFr_card : Fr.card = F.card := Finset.card_image_of_injective F (add_right_injective (-r))
  have hmem_Fr : ∀ x : ℤ, x ∈ Fr ↔ x + r ∈ F := fun x ↦ by
    rw [Finset.mem_image]
    refine ⟨by rintro ⟨y, hy, rfl⟩; convert hy using 1; ring,
      fun hx ↦ ⟨x + r, hx, by ring⟩⟩
  have hs1 := Finset.card_sdiff_add_card_inter F Fr
  have hs2 := Finset.card_sdiff_add_card_inter Fr F
  rw [hFr_card, Finset.inter_comm Fr F] at hs2
  constructor
  · have hsub : (subgridFinset ℓ F 0 \ subgridFinset ℓ F r).image (fun g ↦ (ℓ : ℤ) * g) ⊆
        F \ Fr := by
      intro x hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨g, hg, rfl⟩
      rw [Finset.mem_sdiff, mem_subgridFinset hℓ, mem_subgridFinset hℓ, add_zero] at hg
      rw [Finset.mem_sdiff, hmem_Fr]
      exact hg
    have hle := (Finset.card_image_of_injective _ hinj).symm.trans_le (Finset.card_le_card hsub)
    omega
  · have hsub : (subgridFinset ℓ F r \ subgridFinset ℓ F 0).image (fun g ↦ (ℓ : ℤ) * g) ⊆
        Fr \ F := by
      intro x hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨g, hg, rfl⟩
      rw [Finset.mem_sdiff, mem_subgridFinset hℓ, mem_subgridFinset hℓ, add_zero] at hg
      rw [Finset.mem_sdiff, hmem_Fr]
      exact hg
    have hle := (Finset.card_image_of_injective _ hinj).symm.trans_le (Finset.card_le_card hsub)
    omega

private lemma tendsto_subgrid_sdiff_div {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {Ψ : ℕ → Finset ℤ}
    (hΨ : AddCommGroup.IsFolnerSeq Ψ) (r : ℤ) :
    Tendsto
      (fun N ↦ (((subgridFinset ℓ (Ψ N) 0 \ subgridFinset ℓ (Ψ N) r).card +
        (subgridFinset ℓ (Ψ N) r \ subgridFinset ℓ (Ψ N) 0).card : ℕ) : ℝ) / ((Ψ N).card : ℝ))
      atTop (𝓝 0) := by
  have hfol := (AddCommGroup.isFolnerSeq_iff_card_inter_image.mp hΨ).2 (-r)
  have hrhs : Tendsto
      (fun N ↦ 2 * (1 - (((Ψ N ∩ (Ψ N).image ((-r) + ·)).card : ℝ) / ((Ψ N).card : ℝ))))
      atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hfol).const_mul 2
  refine squeeze_zero (fun _ ↦ by positivity) (fun N ↦ ?_) hrhs
  have hpos : (0 : ℝ) < ((Ψ N).card : ℝ) := Nat.cast_pos.mpr (hΨ.nonempty N).card_pos
  obtain ⟨h1, h2⟩ := subgrid_sdiff_card_le hℓ (Ψ N) r
  have hinter_le : (Ψ N ∩ (Ψ N).image ((-r) + ·)).card ≤ (Ψ N).card :=
    Finset.card_le_card Finset.inter_subset_left
  have hnum : (((subgridFinset ℓ (Ψ N) 0 \ subgridFinset ℓ (Ψ N) r).card +
      (subgridFinset ℓ (Ψ N) r \ subgridFinset ℓ (Ψ N) 0).card : ℕ) : ℝ) ≤
      2 * (((Ψ N).card : ℝ) - ((Ψ N ∩ (Ψ N).image ((-r) + ·)).card : ℝ)) := by
    have hnat : (subgridFinset ℓ (Ψ N) 0 \ subgridFinset ℓ (Ψ N) r).card +
        (subgridFinset ℓ (Ψ N) r \ subgridFinset ℓ (Ψ N) 0).card ≤
        2 * ((Ψ N).card - (Ψ N ∩ (Ψ N).image ((-r) + ·)).card) := by omega
    calc (((subgridFinset ℓ (Ψ N) 0 \ subgridFinset ℓ (Ψ N) r).card +
          (subgridFinset ℓ (Ψ N) r \ subgridFinset ℓ (Ψ N) 0).card : ℕ) : ℝ)
        ≤ ((2 * ((Ψ N).card - (Ψ N ∩ (Ψ N).image ((-r) + ·)).card) : ℕ) : ℝ) :=
          Nat.cast_le.mpr hnat
      _ = 2 * (((Ψ N).card : ℝ) - ((Ψ N ∩ (Ψ N).image ((-r) + ·)).card : ℝ)) := by
          rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hinter_le]
  calc (((subgridFinset ℓ (Ψ N) 0 \ subgridFinset ℓ (Ψ N) r).card +
        (subgridFinset ℓ (Ψ N) r \ subgridFinset ℓ (Ψ N) 0).card : ℕ) : ℝ) / ((Ψ N).card : ℝ)
      ≤ 2 * (((Ψ N).card : ℝ) - ((Ψ N ∩ (Ψ N).image ((-r) + ·)).card : ℝ)) / ((Ψ N).card : ℝ) :=
        div_le_div_of_nonneg_right hnum hpos.le
    _ = 2 * (1 - (((Ψ N ∩ (Ψ N).image ((-r) + ·)).card : ℝ) / ((Ψ N).card : ℝ))) := by
        field_simp

private lemma tendsto_subgrid_zero_card_div {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {Ψ : ℕ → Finset ℤ}
    (hΨ : AddCommGroup.IsFolnerSeq Ψ) :
    Tendsto (fun N ↦ ((subgridFinset ℓ (Ψ N) 0).card : ℝ) / ((Ψ N).card : ℝ))
      atTop (𝓝 ((ℓ : ℝ)⁻¹)) := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hsum_zero : Tendsto
      (fun N ↦ ∑ r ∈ Finset.range ℓ,
        (((subgridFinset ℓ (Ψ N) 0 \ subgridFinset ℓ (Ψ N) (r : ℤ)).card +
          (subgridFinset ℓ (Ψ N) (r : ℤ) \ subgridFinset ℓ (Ψ N) 0).card : ℕ) : ℝ) /
          ((Ψ N).card : ℝ))
      atTop (𝓝 0) := by
    simpa using tendsto_sum_finset (Finset.range ℓ) fun r _ ↦
      tendsto_subgrid_sdiff_div hℓ hΨ (r : ℤ)
  have hdiff : Tendsto
      (fun N ↦ (ℓ : ℝ) * (((subgridFinset ℓ (Ψ N) 0).card : ℝ) / ((Ψ N).card : ℝ)) - 1)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N ↦ ?_) hsum_zero
    have hpos : (0 : ℝ) < ((Ψ N).card : ℝ) := Nat.cast_pos.mpr (hΨ.nonempty N).card_pos
    rw [Real.norm_eq_abs]
    have hident : (ℓ : ℝ) * (((subgridFinset ℓ (Ψ N) 0).card : ℝ) / ((Ψ N).card : ℝ)) - 1 =
        (∑ r ∈ Finset.range ℓ,
          (((subgridFinset ℓ (Ψ N) 0).card : ℝ) - ((subgridFinset ℓ (Ψ N) (r : ℤ)).card : ℝ))) /
          ((Ψ N).card : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← card_subgrid_sum_eq hℓ (Ψ N)]
      field_simp
    rw [hident, abs_div, abs_of_pos hpos]
    refine (div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hpos.le).trans ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun r _ ↦ div_le_div_of_nonneg_right ?_ hpos.le
    have hs1 := Finset.card_sdiff_add_card_inter
      (subgridFinset ℓ (Ψ N) 0) (subgridFinset ℓ (Ψ N) (r : ℤ))
    have hs2 := Finset.card_sdiff_add_card_inter
      (subgridFinset ℓ (Ψ N) (r : ℤ)) (subgridFinset ℓ (Ψ N) 0)
    rw [Finset.inter_comm (subgridFinset ℓ (Ψ N) (r : ℤ))] at hs2
    have h1 : ((subgridFinset ℓ (Ψ N) 0).card : ℝ) -
        ((subgridFinset ℓ (Ψ N) (r : ℤ)).card : ℝ) ≤
        (((subgridFinset ℓ (Ψ N) 0 \ subgridFinset ℓ (Ψ N) (r : ℤ)).card +
          (subgridFinset ℓ (Ψ N) (r : ℤ) \ subgridFinset ℓ (Ψ N) 0).card : ℕ) : ℝ) := by
      have : (subgridFinset ℓ (Ψ N) 0).card ≤ (subgridFinset ℓ (Ψ N) (r : ℤ)).card +
          ((subgridFinset ℓ (Ψ N) 0 \ subgridFinset ℓ (Ψ N) (r : ℤ)).card +
            (subgridFinset ℓ (Ψ N) (r : ℤ) \ subgridFinset ℓ (Ψ N) 0).card) := by omega
      have hcast : ((subgridFinset ℓ (Ψ N) 0).card : ℝ) ≤
          ((subgridFinset ℓ (Ψ N) (r : ℤ)).card : ℝ) +
            (((subgridFinset ℓ (Ψ N) 0 \ subgridFinset ℓ (Ψ N) (r : ℤ)).card +
              (subgridFinset ℓ (Ψ N) (r : ℤ) \ subgridFinset ℓ (Ψ N) 0).card : ℕ) : ℝ) := by
        exact_mod_cast this
      linarith
    have h2 : ((subgridFinset ℓ (Ψ N) (r : ℤ)).card : ℝ) -
        ((subgridFinset ℓ (Ψ N) 0).card : ℝ) ≤
        (((subgridFinset ℓ (Ψ N) 0 \ subgridFinset ℓ (Ψ N) (r : ℤ)).card +
          (subgridFinset ℓ (Ψ N) (r : ℤ) \ subgridFinset ℓ (Ψ N) 0).card : ℕ) : ℝ) := by
      have : (subgridFinset ℓ (Ψ N) (r : ℤ)).card ≤ (subgridFinset ℓ (Ψ N) 0).card +
          ((subgridFinset ℓ (Ψ N) 0 \ subgridFinset ℓ (Ψ N) (r : ℤ)).card +
            (subgridFinset ℓ (Ψ N) (r : ℤ) \ subgridFinset ℓ (Ψ N) 0).card) := by omega
      have hcast : ((subgridFinset ℓ (Ψ N) (r : ℤ)).card : ℝ) ≤
          ((subgridFinset ℓ (Ψ N) 0).card : ℝ) +
            (((subgridFinset ℓ (Ψ N) 0 \ subgridFinset ℓ (Ψ N) (r : ℤ)).card +
              (subgridFinset ℓ (Ψ N) (r : ℤ) \ subgridFinset ℓ (Ψ N) 0).card : ℕ) : ℝ) := by
        exact_mod_cast this
      linarith
    exact abs_sub_le_iff.mpr ⟨h1, h2⟩
  have hmul := (hdiff.add_const (1 : ℝ)).const_mul ((ℓ : ℝ)⁻¹)
  simpa [mul_inv_cancel₀ hℓ_pos.ne', inv_mul_cancel_left₀ hℓ_pos.ne'] using hmul

private lemma exists_subgrid_isFolnerSeq {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {Ψ : ℕ → Finset ℤ}
    (hΨ : AddCommGroup.IsFolnerSeq Ψ) :
    ∃ (N₀ : ℕ) (Θ : ℕ → Finset ℤ),
      (∀ N, Θ N = subgridFinset ℓ (Ψ (N + N₀)) 0) ∧
        AddCommGroup.IsFolnerSeq Θ ∧
        Tendsto (fun N ↦ ((Θ N).card : ℝ) / ((Ψ (N + N₀)).card : ℝ)) atTop (𝓝 ((ℓ : ℝ)⁻¹)) := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hratio := tendsto_subgrid_zero_card_div hℓ hΨ
  have hev : ∀ᶠ N in atTop, 0 < ((subgridFinset ℓ (Ψ N) 0).card : ℝ) / ((Ψ N).card : ℝ) :=
    hratio.eventually (lt_mem_nhds (inv_pos.mpr hℓ_pos))
  obtain ⟨N₀, hN₀⟩ := hev.exists_forall_of_atTop
  set Θ : ℕ → Finset ℤ := fun N ↦ subgridFinset ℓ (Ψ (N + N₀)) 0
  have hΘ_ne : ∀ N : ℕ, (Θ N).Nonempty := fun N ↦ by
    have hp := hN₀ (N + N₀) (Nat.le_add_left N₀ N)
    have hcard_pos : 0 < (Θ N).card := by
      by_contra! hc0
      have hc : (Θ N).card = 0 := Nat.eq_zero_of_le_zero hc0
      simp [Θ, hc] at hp
    exact Finset.card_pos.mp hcard_pos
  have hΘ_ratio : Tendsto (fun N ↦ ((Θ N).card : ℝ) / ((Ψ (N + N₀)).card : ℝ))
      atTop (𝓝 ((ℓ : ℝ)⁻¹)) := hratio.comp (tendsto_add_atTop_nat N₀)
  refine ⟨N₀, Θ, fun _ ↦ rfl,
    AddCommGroup.isFolnerSeq_iff_card_inter_image.mpr ⟨hΘ_ne, fun h ↦ ?_⟩, hΘ_ratio⟩
  have hℓ_ne : (ℓ : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hinj : Function.Injective (fun g : ℤ ↦ (ℓ : ℤ) * g) := mul_right_injective₀ hℓ_ne
  have hsdiff_zero : Tendsto
      (fun N ↦ (((Θ N \ (Θ N).image (h + ·)).card : ℝ) / ((Θ N).card : ℝ)))
      atTop (𝓝 0) := by
    have hnum_zero : Tendsto
        (fun N ↦ ((Ψ (N + N₀) \ (Ψ (N + N₀)).image (((ℓ : ℤ) * h) + ·)).card : ℝ) /
          ((Ψ (N + N₀)).card : ℝ))
        atTop (𝓝 0) := by
      have hf := ((AddCommGroup.isFolnerSeq_iff_card_inter_image.mp hΨ).2 ((ℓ : ℤ) * h)).comp
        (tendsto_add_atTop_nat N₀)
      have heq : (fun N ↦ ((Ψ (N + N₀) \ (Ψ (N + N₀)).image (((ℓ : ℤ) * h) + ·)).card : ℝ) /
            ((Ψ (N + N₀)).card : ℝ)) =
          fun N ↦ 1 - (((Ψ (N + N₀) ∩ (Ψ (N + N₀)).image (((ℓ : ℤ) * h) + ·)).card : ℝ) /
            ((Ψ (N + N₀)).card : ℝ)) := by
        funext N
        have hs := Finset.card_sdiff_add_card_inter (Ψ (N + N₀))
          ((Ψ (N + N₀)).image (((ℓ : ℤ) * h) + ·))
        have hpos : (0 : ℝ) < ((Ψ (N + N₀)).card : ℝ) :=
          Nat.cast_pos.mpr (hΨ.nonempty (N + N₀)).card_pos
        have hinter_le : ((Ψ (N + N₀)) ∩ (Ψ (N + N₀)).image (((ℓ : ℤ) * h) + ·)).card ≤
            (Ψ (N + N₀)).card := Finset.card_le_card Finset.inter_subset_left
        have hsub : ((Ψ (N + N₀) \ (Ψ (N + N₀)).image (((ℓ : ℤ) * h) + ·)).card : ℝ) =
            ((Ψ (N + N₀)).card : ℝ) -
              (((Ψ (N + N₀)) ∩ (Ψ (N + N₀)).image (((ℓ : ℤ) * h) + ·)).card : ℝ) := by
          have : (Ψ (N + N₀) \ (Ψ (N + N₀)).image (((ℓ : ℤ) * h) + ·)).card =
              (Ψ (N + N₀)).card -
                ((Ψ (N + N₀)) ∩ (Ψ (N + N₀)).image (((ℓ : ℤ) * h) + ·)).card := by omega
          rw [this, Nat.cast_sub hinter_le]
        rw [hsub, sub_div, div_self hpos.ne']
      rw [heq]
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hf
    have hquot := hnum_zero.div hΘ_ratio (inv_ne_zero hℓ_pos.ne')
    rw [zero_div] at hquot
    refine squeeze_zero (fun _ ↦ by positivity) (fun N ↦ ?_) hquot
    have hposΘ : (0 : ℝ) < ((Θ N).card : ℝ) := Nat.cast_pos.mpr (hΘ_ne N).card_pos
    have hposΨ : (0 : ℝ) < ((Ψ (N + N₀)).card : ℝ) :=
      Nat.cast_pos.mpr (hΨ.nonempty (N + N₀)).card_pos
    have hsub : (Θ N \ (Θ N).image (h + ·)).image (fun g ↦ (ℓ : ℤ) * g) ⊆
        Ψ (N + N₀) \ (Ψ (N + N₀)).image (((ℓ : ℤ) * h) + ·) := by
      intro x hx
      rw [Finset.mem_image] at hx
      rcases hx with ⟨g, hg, rfl⟩
      rw [Finset.mem_sdiff] at hg ⊢
      refine ⟨by simpa [Θ, mem_subgridFinset hℓ] using hg.1, fun hmem ↦ hg.2 ?_⟩
      rw [Finset.mem_image] at hmem ⊢
      obtain ⟨γ, hγ, heq⟩ := hmem
      refine ⟨g - h, ?_, by ring⟩
      rw [mem_subgridFinset hℓ, add_zero]
      convert hγ using 1
      linarith
    have hcard_le : ((Θ N \ (Θ N).image (h + ·)).card : ℝ) ≤
        ((Ψ (N + N₀) \ (Ψ (N + N₀)).image (((ℓ : ℤ) * h) + ·)).card : ℝ) := by
      exact_mod_cast (Finset.card_image_of_injective _ hinj).symm.trans_le
        (Finset.card_le_card hsub)
    calc ((Θ N \ (Θ N).image (h + ·)).card : ℝ) / ((Θ N).card : ℝ)
        = (((Θ N \ (Θ N).image (h + ·)).card : ℝ) / ((Ψ (N + N₀)).card : ℝ)) /
            (((Θ N).card : ℝ) / ((Ψ (N + N₀)).card : ℝ)) := by
          field_simp
      _ ≤ (((Ψ (N + N₀) \ (Ψ (N + N₀)).image (((ℓ : ℤ) * h) + ·)).card : ℝ) /
            ((Ψ (N + N₀)).card : ℝ)) /
            (((Θ N).card : ℝ) / ((Ψ (N + N₀)).card : ℝ)) :=
          div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hcard_le hposΨ.le) (by positivity)
  have heq : (fun N ↦ ((Θ N ∩ (Θ N).image (h + ·)).card : ℝ) / ((Θ N).card : ℝ)) =
      fun N ↦ 1 - (((Θ N \ (Θ N).image (h + ·)).card : ℝ) / ((Θ N).card : ℝ)) := by
    funext N
    have hs := Finset.card_sdiff_add_card_inter (Θ N) ((Θ N).image (h + ·))
    have hposΘ : (0 : ℝ) < ((Θ N).card : ℝ) := Nat.cast_pos.mpr (hΘ_ne N).card_pos
    have hsdiff_le : (Θ N \ (Θ N).image (h + ·)).card ≤ (Θ N).card :=
      Finset.card_le_card Finset.sdiff_subset
    have hsub : ((Θ N ∩ (Θ N).image (h + ·)).card : ℝ) =
        ((Θ N).card : ℝ) - ((Θ N \ (Θ N).image (h + ·)).card : ℝ) := by
      have : (Θ N ∩ (Θ N).image (h + ·)).card =
          (Θ N).card - (Θ N \ (Θ N).image (h + ·)).card := by omega
      rw [this, Nat.cast_sub hsdiff_le]
    rw [hsub, sub_div, div_self hposΘ.ne']
  rw [heq]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsdiff_zero

private lemma tendsto_subgrid_folnerSumAvg_decomp {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {Ψ : ℕ → Finset ℤ}
    (hΨ : AddCommGroup.IsFolnerSeq Ψ) (N₀ : ℕ) {H : ℤ → ℝ} {C : ℝ} (_hC : 0 ≤ C)
    (hH : ∀ γ : ℤ, |H γ| ≤ C) :
    Tendsto
      (fun N ↦ folnerSumAvg (Ψ (N + N₀)) H -
        (((subgridFinset ℓ (Ψ (N + N₀)) 0).card : ℝ) / ((Ψ (N + N₀)).card : ℝ)) *
          ∑ r ∈ Finset.range ℓ,
            folnerSumAvg (subgridFinset ℓ (Ψ (N + N₀)) 0) (fun g ↦ H ((ℓ : ℤ) * g + (r : ℤ))))
      atTop (𝓝 0) := by
  have hrhs : Tendsto
      (fun N ↦ ∑ r ∈ Finset.range ℓ,
        ((((subgridFinset ℓ (Ψ (N + N₀)) 0 \ subgridFinset ℓ (Ψ (N + N₀)) (r : ℤ)).card +
          (subgridFinset ℓ (Ψ (N + N₀)) (r : ℤ) \ subgridFinset ℓ (Ψ (N + N₀)) 0).card : ℕ) : ℝ) /
          ((Ψ (N + N₀)).card : ℝ)) * C)
      atTop (𝓝 0) := by
    simpa using tendsto_sum_finset (Finset.range ℓ) fun r _ ↦
      ((tendsto_subgrid_sdiff_div hℓ hΨ (r : ℤ)).comp (tendsto_add_atTop_nat N₀)).mul_const C
  refine squeeze_zero_norm (fun N ↦ ?_) hrhs
  rw [Real.norm_eq_abs]
  set F := Ψ (N + N₀)
  set S₀ := subgridFinset ℓ F 0
  have hF_pos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr (hΨ.nonempty (N + N₀)).card_pos
  have hterm2 : (((S₀.card : ℝ) / (F.card : ℝ)) *
      ∑ r ∈ Finset.range ℓ, folnerSumAvg S₀ (fun g ↦ H ((ℓ : ℤ) * g + (r : ℤ)))) =
      ((F.card : ℝ)⁻¹) * ∑ r ∈ Finset.range ℓ, ∑ g ∈ S₀, H ((ℓ : ℤ) * g + (r : ℤ)) := by
    by_cases hS0 : S₀.card = 0
    · have hemp : S₀ = ∅ := Finset.card_eq_zero.mp hS0
      simp [hemp, folnerSumAvg_def]
    · have hS0_ne : (S₀.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS0
      simp only [folnerSumAvg_def, smul_eq_mul, ← Finset.mul_sum]
      field_simp
  rw [hterm2, folnerSumAvg_def, smul_eq_mul, subgrid_sum_eq hℓ F H, ← mul_sub,
    ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hF_pos)]
  calc ((F.card : ℝ)⁻¹) *
        |∑ r ∈ Finset.range ℓ,
          (∑ g ∈ subgridFinset ℓ F (r : ℤ), H ((ℓ : ℤ) * g + (r : ℤ)) -
            ∑ g ∈ S₀, H ((ℓ : ℤ) * g + (r : ℤ)))|
      ≤ ((F.card : ℝ)⁻¹) *
          ∑ r ∈ Finset.range ℓ,
            |∑ g ∈ subgridFinset ℓ F (r : ℤ), H ((ℓ : ℤ) * g + (r : ℤ)) -
              ∑ g ∈ S₀, H ((ℓ : ℤ) * g + (r : ℤ))| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hF_pos.le)
    _ ≤ ∑ r ∈ Finset.range ℓ,
          ((((S₀ \ subgridFinset ℓ F (r : ℤ)).card +
            (subgridFinset ℓ F (r : ℤ) \ S₀).card : ℕ) : ℝ) / (F.card : ℝ)) * C := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun r _ ↦ ?_
        set Sr := subgridFinset ℓ F (r : ℤ)
        have h1 : ∑ g ∈ Sr, H ((ℓ : ℤ) * g + (r : ℤ)) =
            ∑ g ∈ Sr \ S₀, H ((ℓ : ℤ) * g + (r : ℤ)) +
              ∑ g ∈ Sr ∩ S₀, H ((ℓ : ℤ) * g + (r : ℤ)) := by
          rw [← Finset.sum_union (Finset.disjoint_sdiff_inter Sr S₀), Finset.sdiff_union_inter]
        have h2 : ∑ g ∈ S₀, H ((ℓ : ℤ) * g + (r : ℤ)) =
            ∑ g ∈ S₀ \ Sr, H ((ℓ : ℤ) * g + (r : ℤ)) +
              ∑ g ∈ Sr ∩ S₀, H ((ℓ : ℤ) * g + (r : ℤ)) := by
          rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter S₀ Sr),
            Finset.sdiff_union_inter]
        have hsub_eq : ∑ g ∈ Sr, H ((ℓ : ℤ) * g + (r : ℤ)) -
            ∑ g ∈ S₀, H ((ℓ : ℤ) * g + (r : ℤ)) =
            ∑ g ∈ Sr \ S₀, H ((ℓ : ℤ) * g + (r : ℤ)) -
              ∑ g ∈ S₀ \ Sr, H ((ℓ : ℤ) * g + (r : ℤ)) := by
          rw [h1, h2]; ring
        have ha : |∑ g ∈ Sr \ S₀, H ((ℓ : ℤ) * g + (r : ℤ))| ≤ ((Sr \ S₀).card : ℝ) * C :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            ((Finset.sum_le_sum fun _ _ ↦ hH _).trans (by simp))
        have hb : |∑ g ∈ S₀ \ Sr, H ((ℓ : ℤ) * g + (r : ℤ))| ≤ ((S₀ \ Sr).card : ℝ) * C :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            ((Finset.sum_le_sum fun _ _ ↦ hH _).trans (by simp))
        have habs : |∑ g ∈ Sr, H ((ℓ : ℤ) * g + (r : ℤ)) -
            ∑ g ∈ S₀, H ((ℓ : ℤ) * g + (r : ℤ))| ≤
            ((((S₀ \ Sr).card + (Sr \ S₀).card : ℕ) : ℝ)) * C := by
          rw [hsub_eq, Nat.cast_add]
          linarith [abs_sub (∑ g ∈ Sr \ S₀, H ((ℓ : ℤ) * g + (r : ℤ)))
            (∑ g ∈ S₀ \ Sr, H ((ℓ : ℤ) * g + (r : ℤ)))]
        calc ((F.card : ℝ)⁻¹) *
              |∑ g ∈ Sr, H ((ℓ : ℤ) * g + (r : ℤ)) - ∑ g ∈ S₀, H ((ℓ : ℤ) * g + (r : ℤ))|
            ≤ ((F.card : ℝ)⁻¹) * (((((S₀ \ Sr).card + (Sr \ S₀).card : ℕ) : ℝ)) * C) :=
              mul_le_mul_of_nonneg_left habs (inv_nonneg.mpr hF_pos.le)
          _ = (((((S₀ \ Sr).card + (Sr \ S₀).card : ℕ) : ℝ)) / (F.card : ℝ)) * C := by ring

private noncomputable def empiricalProbOn {W : Type*} [MeasurableSpace W] {F : Finset ℤ}
    (hF : F.Nonempty) (orb : ℤ → W) : ProbabilityMeasure W :=
  ⟨((F.card : ℝ≥0∞))⁻¹ • ∑ γ ∈ F, Measure.dirac (orb γ), ⟨by
    have hne0 : (F.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hF.card_ne_zero
    have hnetop : (F.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top F.card
    simp [ENNReal.inv_mul_cancel hne0 hnetop]⟩⟩

private lemma integral_empiricalProbOn {W : Type*} [TopologicalSpace W] [CompactSpace W]
    [TopologicalSpace.MetrizableSpace W] [MeasurableSpace W] [BorelSpace W]
    {F : Finset ℤ} (hF : F.Nonempty) (orb : ℤ → W) (f : C(W, ℝ)) :
    ∫ w, f w ∂(empiricalProbOn hF orb : Measure W) = folnerSumAvg F (fun γ ↦ f (orb γ)) := by
  classical
  have hint : ∀ (ν : Measure W) [IsFiniteMeasure ν], Integrable f ν := fun ν _ ↦
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hsum : ∀ s : Finset ℤ,
      ∫ w, f w ∂(∑ γ ∈ s, Measure.dirac (orb γ) : Measure W) = ∑ γ ∈ s, f (orb γ) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a t hat ih =>
      have hfin : IsFiniteMeasure (∑ γ ∈ t, Measure.dirac (orb γ) : Measure W) :=
        ⟨by simp [ENNReal.natCast_lt_top]⟩
      rw [Finset.sum_insert hat, Finset.sum_insert hat,
        integral_add_measure (hint _) (hint _), integral_dirac, ih]
  change ∫ w, f w ∂(((F.card : ℝ≥0∞))⁻¹ • ∑ γ ∈ F, Measure.dirac (orb γ)) = _
  rw [integral_smul_measure, hsum F, folnerSumAvg_def, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul]

private lemma abs_folnerSumAvg_shift_sub_le_int (F : Finset ℤ) (hF : F.Nonempty) (γ₀ : ℤ)
    {g : ℤ → ℝ} {C : ℝ} (hg : ∀ γ : ℤ, |g γ| ≤ C) :
    |folnerSumAvg F (fun γ ↦ g (γ₀ + γ)) - folnerSumAvg F g| ≤
      2 * (1 - ((F ∩ F.image (γ₀ + ·)).card : ℝ) / (F.card : ℝ)) * C := by
  classical
  set F' := F.image (γ₀ + ·)
  have hcard : F'.card = F.card := Finset.card_image_of_injective F (add_right_injective γ₀)
  have hsum_shift : ∑ γ ∈ F, g (γ₀ + γ) = ∑ x ∈ F', g x :=
    (Finset.sum_image fun _ _ _ _ h ↦ add_right_injective γ₀ h).symm
  have hdiff : ∑ γ ∈ F, g (γ₀ + γ) - ∑ γ ∈ F, g γ =
      ∑ x ∈ F' \ F, g x - ∑ x ∈ F \ F', g x := by
    have h1 : ∑ x ∈ F', g x = ∑ x ∈ F' \ F, g x + ∑ x ∈ F' ∩ F, g x := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter F' F), Finset.sdiff_union_inter]
    have h2 : ∑ x ∈ F, g x = ∑ x ∈ F \ F', g x + ∑ x ∈ F' ∩ F, g x := by
      rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter F F'),
        Finset.sdiff_union_inter]
    rw [hsum_shift, h1, h2]; ring
  have habs_sum : |∑ γ ∈ F, g (γ₀ + γ) - ∑ γ ∈ F, g γ| ≤
      (((F' \ F).card + (F \ F').card : ℕ) : ℝ) * C := by
    rw [hdiff, Nat.cast_add]
    have ha : |∑ x ∈ F' \ F, g x| ≤ ((F' \ F).card : ℝ) * C :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x _ ↦ hg x).trans (by simp))
    have hb : |∑ x ∈ F \ F', g x| ≤ ((F \ F').card : ℝ) * C :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x _ ↦ hg x).trans (by simp))
    linarith [abs_sub (∑ x ∈ F' \ F, g x) (∑ x ∈ F \ F', g x)]
  have hs1 := Finset.card_sdiff_add_card_inter F' F
  have hs2 := Finset.card_sdiff_add_card_inter F F'
  rw [hcard, Finset.inter_comm] at hs1
  have hcards : (((F' \ F).card + (F \ F').card : ℕ) : ℝ) =
      2 * ((F.card : ℝ) - ((F ∩ F').card : ℝ)) := by
    have hnat : (F' \ F).card + (F \ F').card + 2 * (F ∩ F').card = 2 * F.card := by omega
    have hreal : (((F' \ F).card + (F \ F').card : ℕ) : ℝ) + 2 * ((F ∩ F').card : ℝ) =
        2 * (F.card : ℝ) := by exact_mod_cast hnat
    linarith
  have hpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hF.card_pos
  rw [← folnerSumAvg_sub, folnerSumAvg_def, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hpos),
    Finset.sum_sub_distrib]
  calc ((F.card : ℝ)⁻¹) * |∑ γ ∈ F, g (γ₀ + γ) - ∑ γ ∈ F, g γ|
      ≤ ((F.card : ℝ)⁻¹) * ((((F' \ F).card + (F \ F').card : ℕ) : ℝ) * C) :=
        mul_le_mul_of_nonneg_left habs_sum (inv_nonneg.mpr hpos.le)
    _ = 2 * (1 - ((F ∩ F').card : ℝ) / (F.card : ℝ)) * C := by rw [hcards]; field_simp

private lemma tendsto_folner_step_diff_zero {W : Type*} [TopologicalSpace W] [CompactSpace W]
    {Φ : ℕ → Finset ℤ} (hΦ_fol : AddCommGroup.IsFolnerSeq Φ) {orb : ℤ → W} {step : W → W}
    (_hstep_cont : Continuous step) (horb : ∀ g : ℤ, step (orb g) = orb (1 + g))
    (F : C(W, ℝ)) :
    Tendsto
      (fun k ↦ folnerSumAvg (Φ k) (fun g ↦ F (step (orb g))) -
        folnerSumAvg (Φ k) (fun g ↦ F (orb g)))
      atTop (𝓝 0) := by
  have hfol1 := (AddCommGroup.isFolnerSeq_iff_card_inter_image.mp hΦ_fol).2 1
  have hrhs : Tendsto
      (fun k ↦ 2 * (1 - (((Φ k ∩ (Φ k).image ((1 : ℤ) + ·)).card : ℝ) /
        ((Φ k).card : ℝ))) * ‖F‖)
      atTop (𝓝 0) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub hfol1).const_mul 2).mul_const ‖F‖
  refine squeeze_zero_norm (fun k ↦ ?_) hrhs
  rw [Real.norm_eq_abs]
  simp_rw [horb]
  exact abs_folnerSumAvg_shift_sub_le_int (Φ k) (hΦ_fol.nonempty k) 1 fun g ↦ by
    simpa [Real.norm_eq_abs] using F.norm_coe_le_norm (orb g)

/-- **Subgrid Følner empirical limit on `Y × AbelianKroneckerGroup α`**: given a compact metric
Borel `ℤ`-system `(Y, μ)` with a continuous everywhere-equivariant Kronecker factor map `π`, a
Følner sequence `Ψ` in `ℤ`, a `Ψ`-generic point `y₀ ∈ Y`, and `1 ≤ ℓ`, there exist a Følner
sequence `Φ` in `ℤ` and a Borel probability measure `μTilde` on `Y × AbelianKroneckerGroup α`
along which `g ↦ (((ℓ : ℤ) * g) +ᵥ y₀, abelianKroneckerHom α g)` has empirical limit `μTilde`,
concentrating on `{(y, s) | π y = π y₀ + ℓ • s}` with second marginal `abelianKroneckerHaar α` and
first marginal bounded above by `(ℓ : ℝ≥0∞) • μ`. -/
theorem exists_subgrid_folner_kronecker_limit {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [AddAction ℤ Y] [ContinuousConstVAdd ℤ Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] {α : ℤ →+ CountableTorus}
    {π : Y → AbelianKroneckerGroup α} (hπ_cont : Continuous π)
    (hπ_eqv : ∀ (γ : ℤ) (y : Y), π (γ +ᵥ y) = π y + abelianKroneckerHom α γ)
    {Ψ : ℕ → Finset ℤ} (hΨ_fol : AddCommGroup.IsFolnerSeq Ψ)
    {y₀ : Y} (hy₀_gen : IsFolnerGeneric μ Ψ y₀) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃ (Φ : ℕ → Finset ℤ) (μTilde : Measure (Y × AbelianKroneckerGroup α)),
      AddCommGroup.IsFolnerSeq Φ ∧ IsProbabilityMeasure μTilde ∧
        (∀ F : C(Y × AbelianKroneckerGroup α, ℝ),
          Tendsto (fun k ↦ folnerSumAvg (Φ k)
            (fun g ↦ F (((ℓ : ℤ) * g) +ᵥ y₀, abelianKroneckerHom α g)))
            atTop (𝓝 (∫ q, F q ∂μTilde))) ∧
        (∀ᵐ q ∂μTilde, π q.1 = π y₀ + ℓ • q.2) ∧
        μTilde.map Prod.snd = abelianKroneckerHaar α ∧
        μTilde.map Prod.fst ≤ (ℓ : ℝ≥0∞) • μ := by
  classical
  let Z := AbelianKroneckerGroup α
  let mZ := abelianKroneckerHaar α
  obtain ⟨N₀, Θ, hΘ_eq, hΘ_fol, hΘ_ratio⟩ := exists_subgrid_isFolnerSeq hℓ hΨ_fol
  let orbYZ : ℤ → Y × Z := fun g ↦ (((ℓ : ℤ) * g) +ᵥ y₀, abelianKroneckerHom α g)
  let νSeq : ℕ → ProbabilityMeasure (Y × Z) := fun N ↦ empiricalProbOn (hΘ_fol.nonempty N) orbYZ
  obtain ⟨νStar, φ₁, hφ₁, hν_lim⟩ := CompactSpace.tendsto_subseq νSeq
  let Φ : ℕ → Finset ℤ := Θ ∘ φ₁
  have hΦ_fol : AddCommGroup.IsFolnerSeq Φ := hΘ_fol.comp hφ₁
  let μTilde : Measure (Y × Z) := (νStar : Measure (Y × Z))
  have hμTilde_prob : IsProbabilityMeasure μTilde := νStar.prop
  have hΦ_gen : ∀ F : C(Y × Z, ℝ),
      Tendsto (fun k ↦ folnerSumAvg (Φ k) (fun g ↦ F (orbYZ g)))
        atTop (𝓝 (∫ q, F q ∂μTilde)) := fun F ↦ by
    have hc := ((ProbabilityMeasure.continuous_integral_continuousMap F).tendsto νStar).comp hν_lim
    exact hc.congr fun k ↦ integral_empiricalProbOn (hΘ_fol.nonempty (φ₁ k)) orbYZ F
  let stepYZ : Y × Z → Y × Z := fun q ↦ ((ℓ : ℤ) +ᵥ q.1, q.2 + abelianKroneckerHom α 1)
  have hstep_cont : Continuous stepYZ :=
    ((continuous_const_vadd (ℓ : ℤ)).comp continuous_fst).prodMk
      (continuous_snd.add continuous_const)
  have horb_step : ∀ g : ℤ, stepYZ (orbYZ g) = orbYZ (1 + g) := fun g ↦ by
    refine Prod.ext ?_ ?_
    · change (ℓ : ℤ) +ᵥ (((ℓ : ℤ) * g) +ᵥ y₀) = ((ℓ : ℤ) * (1 + g)) +ᵥ y₀
      rw [← add_vadd]
      congr 1
      ring
    · change abelianKroneckerHom α g + abelianKroneckerHom α 1 = abelianKroneckerHom α (1 + g)
      rw [map_add]
      abel
  have hstep_inv : ∀ F : C(Y × Z, ℝ), ∫ q, F (stepYZ q) ∂μTilde = ∫ q, F q ∂μTilde := fun F ↦ by
    let F_step : C(Y × Z, ℝ) := F.comp ⟨stepYZ, hstep_cont⟩
    have hdiff_zero := tendsto_folner_step_diff_zero hΦ_fol hstep_cont horb_step F
    have hlim_diff := (hΦ_gen F_step).sub (hΦ_gen F)
    exact sub_eq_zero.mp (tendsto_nhds_unique hlim_diff hdiff_zero)
  have hμTilde_snd : μTilde.map Prod.snd = mZ := by
    have : IsProbabilityMeasure (μTilde.map Prod.snd) :=
      ⟨by rw [Measure.map_apply measurable_snd .univ, Set.preimage_univ, measure_univ]⟩
    refine haar_eq_of_integral_add_abelianKroneckerHom α (μTilde.map Prod.snd) fun G ↦ ?_
    let G1 : C(Z, ℝ) := ⟨fun s ↦ G (s + abelianKroneckerHom α 1),
      G.continuous.comp (continuous_id.add continuous_const)⟩
    change ∫ s, G1 s ∂(μTilde.map Prod.snd) = ∫ s, G s ∂(μTilde.map Prod.snd)
    rw [integral_map measurable_snd.aemeasurable G1.continuous.aestronglyMeasurable,
      integral_map measurable_snd.aemeasurable G.continuous.aestronglyMeasurable]
    exact hstep_inv (G.comp ⟨Prod.snd, continuous_snd⟩)
  have hμTilde_graph : ∀ᵐ q ∂μTilde, π q.1 = π y₀ + ℓ • q.2 := by
    let _ : MetricSpace Z := TopologicalSpace.metrizableSpaceMetric Z
    let Ferr : C(Y × Z, ℝ) := ⟨fun q ↦ dist (π q.1) (π y₀ + ℓ • q.2),
      (hπ_cont.comp continuous_fst).dist
        (continuous_const.add ((continuous_nsmul ℓ).comp continuous_snd))⟩
    have hFerr_orb : ∀ g : ℤ, Ferr (orbYZ g) = 0 := fun g ↦ by
      change dist (π (((ℓ : ℤ) * g) +ᵥ y₀)) (π y₀ + ℓ • abelianKroneckerHom α g) = 0
      have hmul_eq : (ℓ : ℤ) * g = ℓ • g := (nsmul_eq_mul ℓ g).symm
      rw [hπ_eqv, hmul_eq, map_nsmul, dist_self]
    have hint0 : ∫ q, Ferr q ∂μTilde = 0 := by
      have h1 := hΦ_gen Ferr
      simp_rw [hFerr_orb, folnerSumAvg_const (hΦ_fol.nonempty _) (0 : ℝ)] at h1
      exact tendsto_nhds_unique h1 tendsto_const_nhds
    have hFerr_int : Integrable Ferr μTilde :=
      Ferr.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace Ferr)
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ dist_nonneg) hFerr_int).mp hint0]
      with q hq
    exact dist_eq_zero.mp hq
  let μ₀ : Measure Y := μTilde.map Prod.fst
  have hμ₀_prob : IsProbabilityMeasure μ₀ :=
    ⟨by rw [Measure.map_apply measurable_fst .univ, Set.preimage_univ, measure_univ]⟩
  have hμ₀_le : μ₀ ≤ (ℓ : ℝ≥0∞) • μ := by
    have hsum_eq : (∑ r ∈ Finset.range ℓ, μ₀.map (fun y : Y ↦ (r : ℤ) +ᵥ y)) =
        (ℓ : ℝ≥0∞) • μ := by
      have : IsFiniteMeasure (∑ r ∈ Finset.range ℓ, μ₀.map (fun y : Y ↦ (r : ℤ) +ᵥ y)) := by
        refine ⟨?_⟩
        rw [finset_sum_measure_apply]
        exact ENNReal.sum_lt_top.mpr fun r _ ↦ measure_lt_top _ _
      have : IsFiniteMeasure ((ℓ : ℝ≥0∞) • μ) := ⟨by simp⟩
      refine measure_eq_of_forall_integral_continuousMap_eq fun f ↦ ?_
      have hint_sum : ∀ s : Finset ℕ,
          ∫ y, f y ∂(∑ r ∈ s, μ₀.map (fun y : Y ↦ (r : ℤ) +ᵥ y) : Measure Y) =
            ∑ r ∈ s, ∫ y, f ((r : ℤ) +ᵥ y) ∂μ₀ := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a t hat ih =>
          have hfin_t : IsFiniteMeasure (∑ r ∈ t, μ₀.map (fun y : Y ↦ (r : ℤ) +ᵥ y)) := by
            refine ⟨?_⟩
            rw [finset_sum_measure_apply]
            exact ENNReal.sum_lt_top.mpr fun r _ ↦ measure_lt_top _ _
          have hfin_a : IsFiniteMeasure (μ₀.map (fun y : Y ↦ (a : ℤ) +ᵥ y)) :=
            Measure.isFiniteMeasure_map _ _
          rw [Finset.sum_insert hat, Finset.sum_insert hat,
            integral_add_measure
              (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f))
              (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)),
            integral_map (continuous_const_vadd (a : ℤ)).measurable.aemeasurable
              f.continuous.aestronglyMeasurable, ih]
      rw [hint_sum (Finset.range ℓ), integral_smul_measure, ENNReal.toReal_natCast, smul_eq_mul]
      have hdec0 := (tendsto_subgrid_folnerSumAvg_decomp hℓ hΨ_fol N₀ (norm_nonneg f)
        (fun γ ↦ by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm (γ +ᵥ y₀))).comp
          hφ₁.tendsto_atTop
      have hdec : Tendsto
          (fun k ↦ folnerSumAvg (Ψ (φ₁ k + N₀)) (fun γ ↦ f (γ +ᵥ y₀)) -
            (((Φ k).card : ℝ) / ((Ψ (φ₁ k + N₀)).card : ℝ)) *
              ∑ r ∈ Finset.range ℓ,
                folnerSumAvg (Φ k) (fun g ↦ f (((ℓ : ℤ) * g + (r : ℤ)) +ᵥ y₀)))
          atTop (𝓝 0) := by
        refine hdec0.congr fun k ↦ ?_
        dsimp only [Function.comp_apply, Φ]
        rw [hΘ_eq (φ₁ k)]
      have hlim_Ψ : Tendsto
          (fun k ↦ folnerSumAvg (Ψ (φ₁ k + N₀)) (fun γ ↦ f (γ +ᵥ y₀)))
          atTop (𝓝 (∫ y, f y ∂μ)) :=
        (hy₀_gen.tendsto f).comp ((tendsto_add_atTop_nat N₀).comp hφ₁.tendsto_atTop)
      have hlim_r : ∀ r ∈ Finset.range ℓ,
          Tendsto
            (fun k ↦ folnerSumAvg (Φ k) (fun g ↦ f (((ℓ : ℤ) * g + (r : ℤ)) +ᵥ y₀)))
            atTop (𝓝 (∫ y, f ((r : ℤ) +ᵥ y) ∂μ₀)) := by
        intro r _
        let fr : C(Y, ℝ) := ⟨fun y ↦ f ((r : ℤ) +ᵥ y),
          f.continuous.comp (continuous_const_vadd (r : ℤ))⟩
        let fr1 : C(Y × Z, ℝ) := fr.comp ⟨Prod.fst, continuous_fst⟩
        have h1 := hΦ_gen fr1
        have hint_fr : ∫ q, fr1 q ∂μTilde = ∫ y, f ((r : ℤ) +ᵥ y) ∂μ₀ :=
          (integral_map measurable_fst.aemeasurable fr.continuous.aestronglyMeasurable).symm
        rw [hint_fr] at h1
        refine h1.congr fun k ↦ folnerSumAvg_congr fun g _ ↦ ?_
        change f ((r : ℤ) +ᵥ (((ℓ : ℤ) * g) +ᵥ y₀)) = f (((ℓ : ℤ) * g + (r : ℤ)) +ᵥ y₀)
        rw [← add_vadd, add_comm (r : ℤ)]
      have hlim_rhs : Tendsto
          (fun k ↦ (((Φ k).card : ℝ) / ((Ψ (φ₁ k + N₀)).card : ℝ)) *
            ∑ r ∈ Finset.range ℓ,
              folnerSumAvg (Φ k) (fun g ↦ f (((ℓ : ℤ) * g + (r : ℤ)) +ᵥ y₀)))
          atTop (𝓝 (((ℓ : ℝ)⁻¹) * ∑ r ∈ Finset.range ℓ, ∫ y, f ((r : ℤ) +ᵥ y) ∂μ₀)) :=
        (hΘ_ratio.comp hφ₁.tendsto_atTop).mul (tendsto_sum_finset (Finset.range ℓ) hlim_r)
      have heq_lim : ∫ y, f y ∂μ =
          ((ℓ : ℝ)⁻¹) * ∑ r ∈ Finset.range ℓ, ∫ y, f ((r : ℤ) +ᵥ y) ∂μ₀ := by
        have hsub := hlim_Ψ.sub hlim_rhs
        linarith [tendsto_nhds_unique hsub hdec]
      have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [heq_lim, ← mul_assoc, mul_inv_cancel₀ hℓ_ne, one_mul]
    intro s
    have h0_mem : 0 ∈ Finset.range ℓ := Finset.mem_range.mpr (by omega)
    have h0_eval : (μ₀.map (fun y : Y ↦ (0 : ℤ) +ᵥ y)) s = μ₀ s := by
      have : (fun y : Y ↦ (0 : ℤ) +ᵥ y) = id := funext fun y ↦ zero_vadd ℤ y
      rw [this, Measure.map_id]
    rw [← hsum_eq, finset_sum_measure_apply, ← h0_eval]
    exact Finset.single_le_sum (s := Finset.range ℓ)
      (f := fun r : ℕ ↦ (μ₀.map (fun y : Y ↦ (r : ℤ) +ᵥ y)) s)
      (fun _ _ ↦ zero_le) h0_mem
  exact ⟨Φ, μTilde, hΦ_fol, hμTilde_prob, hΦ_gen, hμTilde_graph, hμTilde_snd, hμ₀_le⟩

end SubgridLimit

/-! ### 2. Shift Positivity and Support Concentration of Dilated Couplings -/

section Couplings

private lemma prob_measureReal_le_one {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] (s : Set X) : ν.real s ≤ 1 := by
  simpa [measureReal_def] using ENNReal.toReal_mono ENNReal.one_ne_top
    ((measure_mono (Set.subset_univ s)).trans_eq measure_univ)

private lemma mul_le_one_of_unit {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (_hb0 : 0 ≤ b) (hb1 : b ≤ 1) : a * b ≤ 1 := by
  nlinarith

private lemma integral_le_of_measure_le {X : Type*} [MeasurableSpace X] {μ₁ μ₂ : Measure X}
    (hle : μ₁ ≤ μ₂) {f : X → ℝ} (hf_nn : ∀ x : X, 0 ≤ f x) (hf_int : Integrable f μ₂) :
    ∫ x, f x ∂μ₁ ≤ ∫ x, f x ∂μ₂ := by
  have hf_int1 : Integrable f μ₁ := hf_int.mono_measure hle
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hf_nn) hf_int1.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (.of_forall hf_nn) hf_int.aestronglyMeasurable]
  have hlt : ∫⁻ x, ENNReal.ofReal (f x) ∂μ₂ < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (.of_forall hf_nn)).mp hf_int.hasFiniteIntegral
  exact ENNReal.toReal_mono hlt.ne (lintegral_mono' hle le_rfl)

private lemma ae_eq_of_forall_integral_mul_eq_real {Z : Type*} [MeasurableSpace Z] {m : Measure Z}
    [IsFiniteMeasure m] {h1 h2 : Z → ℝ} (hm1 : Measurable h1) (hm2 : Measurable h2)
    {C : ℝ} (hC : 0 ≤ C) (hb1 : ∀ z, |h1 z| ≤ C) (hb2 : ∀ z, |h2 z| ≤ C)
    (h : ∀ G : Z → ℝ, Measurable G → (∃ B : ℝ, ∀ z, |G z| ≤ B) →
      ∫ z, G z * h1 z ∂m = ∫ z, G z * h2 z ∂m) :
    h1 =ᵐ[m] h2 := by
  have hdiff_bdd : ∀ z, |h1 z - h2 z| ≤ 2 * C := fun z ↦ by
    linarith [abs_sub (h1 z) (h2 z), hb1 z, hb2 z]
  have h0 := h (fun z ↦ h1 z - h2 z) (hm1.sub hm2) ⟨2 * C, hdiff_bdd⟩
  have hint1 : Integrable (fun z ↦ (h1 z - h2 z) * h1 z) m :=
    Integrable.of_bound ((hm1.sub hm2).mul hm1).aestronglyMeasurable (2 * C * C)
      (.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hdiff_bdd z) (hb1 z) (abs_nonneg _) (by positivity))
  have hint2 : Integrable (fun z ↦ (h1 z - h2 z) * h2 z) m :=
    Integrable.of_bound ((hm1.sub hm2).mul hm2).aestronglyMeasurable (2 * C * C)
      (.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hdiff_bdd z) (hb2 z) (abs_nonneg _) (by positivity))
  have hsq_zero : ∫ z, (h1 z - h2 z) ^ 2 ∂m = 0 := by
    have heq : (fun z ↦ (h1 z - h2 z) ^ 2) =
        fun z ↦ (h1 z - h2 z) * h1 z - (h1 z - h2 z) * h2 z := by
      funext z; ring
    rw [heq, integral_sub hint1 hint2, h0, sub_self]
  have hint_sq : Integrable (fun z ↦ (h1 z - h2 z) ^ 2) m := by
    have heq : (fun z ↦ (h1 z - h2 z) ^ 2) =
        fun z ↦ (h1 z - h2 z) * h1 z - (h1 z - h2 z) * h2 z := by
      funext z; ring
    rw [heq]
    exact hint1.sub hint2
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint_sq).mp hsq_zero]
    with z hz
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)

/-- **Bounded shift positivity for the diagonal dilated Kronecker coupling**: for a `ℤ`-invariant
metric Borel probability system `(Y, μ)` with a continuous everywhere-equivariant Kronecker factor
map `π`, disintegration kernel `η` of `(π, id)_* μ`, any Markov kernel `ξ`, and any open set
`E_Y ⊆ Y` with `0 < μ E_Y`, there exists `1 ≤ t ≤ m + ℓ` such that the diagonal coupling `σ`
assigns positive measure to `Y ×ˢ ((t : ℤ) +ᵥ ·) ⁻¹' E_Y`. -/
theorem exists_shift_dilated_kronecker_coupling_pos {Y : Type*} [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [AddAction ℤ Y] [ContinuousConstVAdd ℤ Y]
    (μ : Measure Y) [IsProbabilityMeasure μ] [VAddInvariantMeasure ℤ Y μ]
    {α : ℤ →+ CountableTorus} {π : Y → AbelianKroneckerGroup α}
    (hπ_cont : Continuous π)
    (hπ_eqv : ∀ (γ : ℤ) (y : Y), π (γ +ᵥ y) = π y + abelianKroneckerHom α γ)
    (ξ η : Kernel (AbelianKroneckerGroup α) Y) [IsMarkovKernel ξ] [IsMarkovKernel η]
    (hη_dis : abelianKroneckerHaar α ⊗ₘ η = μ.map (fun y ↦ (π y, y)))
    (z₀ : AbelianKroneckerGroup α) {m ℓ : ℕ} (_hm : 1 ≤ m) (hℓ : 1 ≤ ℓ)
    {E_Y : Set Y} (hEY_open : IsOpen E_Y) (hμ_EY : 0 < μ E_Y) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ m + ℓ ∧
      (0 : ℝ≥0∞) < (abelianKroneckerHaar α ⊗ₘ Kernel.prod ξ
        (η.comap (fun s₀ ↦ z₀ + (ℓ + m) • s₀)
          (continuous_const.add (continuous_nsmul (ℓ + m))).measurable)).snd
        (Set.univ ×ˢ (((t : ℤ) +ᵥ ·) ⁻¹' E_Y)) := by
  let Z := AbelianKroneckerGroup α
  let mZ := abelianKroneckerHaar α
  have hη_vadd : ∀ t : ℕ,
      (fun z ↦ (η z).real (((t : ℤ) +ᵥ ·) ⁻¹' E_Y)) =ᵐ[mZ]
        fun z ↦ (η (z + t • abelianKroneckerHom α 1)).real E_Y := fun t ↦ by
    set g_t : Z → ℝ := fun z ↦ (η z).real (((t : ℤ) +ᵥ ·) ⁻¹' E_Y)
    set g_E : Z → ℝ := fun z ↦ (η z).real E_Y
    have hg_t_meas : Measurable g_t :=
      ENNReal.measurable_toReal.comp
        (Kernel.measurable_coe η (hEY_open.measurableSet.preimage (measurable_const_vadd (t : ℤ))))
    have hg_E_meas : Measurable g_E :=
      ENNReal.measurable_toReal.comp (Kernel.measurable_coe η hEY_open.measurableSet)
    have hint_η : ∀ (S : Set Y) (_ : MeasurableSet S) (G : Z → ℝ) (_ : Measurable G)
        (_ : ∃ B : ℝ, ∀ z, |G z| ≤ B),
        ∫ z, G z * (η z).real S ∂mZ = ∫ y, G (π y) * S.indicator (fun _ ↦ (1 : ℝ)) y ∂μ := by
      intro S hSm G hGm ⟨B, hB⟩
      have hm_prod : Measurable (fun p : Z × Y ↦ G p.1 * S.indicator (fun _ ↦ (1 : ℝ)) p.2) :=
        (hGm.comp measurable_fst).mul ((measurable_const.indicator hSm).comp measurable_snd)
      have hint_prod : Integrable (fun p : Z × Y ↦ G p.1 * S.indicator (fun _ ↦ (1 : ℝ)) p.2)
          (mZ ⊗ₘ η) :=
        Integrable.of_bound hm_prod.aestronglyMeasurable (max B 0)
          (.of_forall fun p ↦ by
            by_cases hp : p.2 ∈ S
            · simp only [Set.indicator_of_mem hp, mul_one, Real.norm_eq_abs]
              exact (hB p.1).trans (le_max_left B 0)
            · simp only [Set.indicator_of_notMem hp, mul_zero, norm_zero]
              exact le_max_right B 0)
      have heq_map : ∫ y, G (π y) * S.indicator (fun _ ↦ (1 : ℝ)) y ∂μ =
          ∫ p, G p.1 * S.indicator (fun _ ↦ (1 : ℝ)) p.2 ∂(mZ ⊗ₘ η) := by
        rw [hη_dis]
        exact (integral_map (hπ_cont.measurable.prodMk measurable_id').aemeasurable
          hm_prod.aestronglyMeasurable).symm
      rw [heq_map, Measure.integral_compProd hint_prod]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      dsimp only
      simp only [← Pi.one_def]
      rw [integral_const_mul, integral_indicator_one hSm]
    refine ae_eq_of_forall_integral_mul_eq_real hg_t_meas
      (hg_E_meas.comp (measurable_add_const _)) zero_le_one
      (fun z ↦ by rw [abs_of_nonneg measureReal_nonneg]; exact prob_measureReal_le_one _ _)
      (fun z ↦ by rw [abs_of_nonneg measureReal_nonneg]; exact prob_measureReal_le_one _ _)
      fun G hGm ⟨B, hB⟩ ↦ ?_
    rw [hint_η _ (hEY_open.measurableSet.preimage (measurable_const_vadd (t : ℤ))) G hGm ⟨B, hB⟩]
    have hshift : ∫ y, G (π y) *
          (((t : ℤ) +ᵥ ·) ⁻¹' E_Y).indicator (fun _ ↦ (1 : ℝ)) y ∂μ =
        ∫ y, G (π y - t • abelianKroneckerHom α 1) *
          E_Y.indicator (fun _ ↦ (1 : ℝ)) y ∂μ := by
      rw [← integral_vadd_eq_self (μ := μ)
        (fun y ↦ G (π y - t • abelianKroneckerHom α 1) * E_Y.indicator (fun _ ↦ (1 : ℝ)) y)
        (g := (t : ℤ))]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      have hπ_t : π ((t : ℤ) +ᵥ y) - t • abelianKroneckerHom α 1 = π y := by
        rw [hπ_eqv]
        have ht_eq : (t : ℤ) = t • (1 : ℤ) := by simp
        rw [ht_eq, map_nsmul, add_sub_cancel_right]
      dsimp only
      rw [hπ_t]
      by_cases hy : (t : ℤ) +ᵥ y ∈ E_Y <;> simp [Set.indicator, hy]
    rw [hshift, ← hint_η E_Y hEY_open.measurableSet
      (fun z ↦ G (z - t • abelianKroneckerHom α 1))
      (hGm.comp (measurable_sub_const _)) ⟨B, fun _ ↦ hB _⟩]
    change ∫ z, G (z - t • abelianKroneckerHom α 1) * g_E z ∂mZ = _
    rw [← integral_add_right_abelianKroneckerHaar α
      (fun z ↦ G (z - t • abelianKroneckerHom α 1) * g_E z) (t • abelianKroneckerHom α 1)]
    simp [g_E, mZ]
  have hlm_pos : 1 ≤ ℓ + m := by omega
  set g_E : Z → ℝ := fun z ↦ (η z).real E_Y
  have hg_E_meas : Measurable g_E :=
    ENNReal.measurable_toReal.comp (Kernel.measurable_coe η hEY_open.measurableSet)
  set σ : Measure (Y × Y) :=
    (mZ ⊗ₘ Kernel.prod ξ
      (η.comap (fun s₀ ↦ z₀ + (ℓ + m) • s₀)
        (continuous_const.add (continuous_nsmul (ℓ + m))).measurable)).snd
  have hterm_eq : ∀ t : ℕ,
      σ.real (Set.univ ×ˢ (((t : ℤ) +ᵥ ·) ⁻¹' E_Y)) =
        ∫ s₀, g_E (z₀ + (ℓ + m) • s₀ + t • abelianKroneckerHom α 1) ∂mZ := fun t ↦ by
    have hSt : MeasurableSet (Set.univ ×ˢ (((t : ℤ) +ᵥ ·) ⁻¹' E_Y) : Set (Y × Y)) :=
      MeasurableSet.univ.prod (hEY_open.measurableSet.preimage (measurable_const_vadd (t : ℤ)))
    have hm_ind : Measurable ((Set.univ ×ˢ (((t : ℤ) +ᵥ ·) ⁻¹' E_Y)).indicator
        fun _ : Y × Y ↦ (1 : ℝ)) := measurable_const.indicator hSt
    have hint_c : Integrable
        (fun x : Z × (Y × Y) ↦
          (Set.univ ×ˢ (((t : ℤ) +ᵥ ·) ⁻¹' E_Y)).indicator (fun _ ↦ (1 : ℝ)) x.2)
        (mZ ⊗ₘ Kernel.prod ξ
          (η.comap (fun s₀ ↦ z₀ + (ℓ + m) • s₀)
            (continuous_const.add (continuous_nsmul (ℓ + m))).measurable)) :=
      Integrable.of_bound (hm_ind.comp measurable_snd).aestronglyMeasurable 1
        (.of_forall fun x ↦ by
          by_cases hx : x.2 ∈ Set.univ ×ˢ (((t : ℤ) +ᵥ ·) ⁻¹' E_Y) <;>
            simp [Set.indicator, hx])
    rw [← integral_indicator_one hSt]
    change ∫ p, (Set.univ ×ˢ (((t : ℤ) +ᵥ ·) ⁻¹' E_Y)).indicator (fun _ ↦ (1 : ℝ)) p
      ∂((mZ ⊗ₘ Kernel.prod ξ
        (η.comap (fun s₀ ↦ z₀ + (ℓ + m) • s₀)
          (continuous_const.add (continuous_nsmul (ℓ + m))).measurable)).map Prod.snd) = _
    rw [integral_map measurable_snd.aemeasurable hm_ind.aestronglyMeasurable,
      Measure.integral_compProd hint_c]
    have hae_dil : (fun s₀ ↦ (η (z₀ + (ℓ + m) • s₀)).real (((t : ℤ) +ᵥ ·) ⁻¹' E_Y)) =ᵐ[mZ]
        fun s₀ ↦ g_E (z₀ + (ℓ + m) • s₀ + t • abelianKroneckerHom α 1) := by
      have hle_dil := map_nsmul_abelianKroneckerHaar_le α hlm_pos z₀
      have hnull : mZ.map (fun s₀ ↦ z₀ + (ℓ + m) • s₀)
          {z | (η z).real (((t : ℤ) +ᵥ ·) ⁻¹' E_Y) ≠
            g_E (z + t • abelianKroneckerHom α 1)} = 0 := by
        have hm0 : mZ {z | (η z).real (((t : ℤ) +ᵥ ·) ⁻¹' E_Y) ≠
            g_E (z + t • abelianKroneckerHom α 1)} = 0 := hη_vadd t
        have hle0 := hle_dil {z | (η z).real (((t : ℤ) +ᵥ ·) ⁻¹' E_Y) ≠
            g_E (z + t • abelianKroneckerHom α 1)}
        rw [smul_apply, hm0, smul_zero, nonpos_iff_eq_zero] at hle0
        exact hle0
      have hmeas_neq : MeasurableSet
          {z : Z | (η z).real (((t : ℤ) +ᵥ ·) ⁻¹' E_Y) ≠
            g_E (z + t • abelianKroneckerHom α 1)} :=
        (measurableSet_eq_fun
          (ENNReal.measurable_toReal.comp
            (Kernel.measurable_coe η
              (hEY_open.measurableSet.preimage (measurable_const_vadd (t : ℤ)))))
          (hg_E_meas.comp (measurable_add_const _))).compl
      have hm_aff : Measurable (fun s₀ : Z ↦ z₀ + (ℓ + m) • s₀) :=
        (continuous_const.add (continuous_nsmul (ℓ + m))).measurable
      rwa [Measure.map_apply hm_aff hmeas_neq] at hnull
    refine (integral_congr_ae (.of_forall fun s₀ ↦ ?_)).trans (integral_congr_ae hae_dil)
    dsimp only
    simp only [← Pi.one_def]
    rw [Kernel.prod_apply, Kernel.comap_apply, integral_indicator_one hSt,
      measureReal_def, Measure.prod_prod, measure_univ, one_mul, ← measureReal_def]
  have hsum_pos : (0 : ℝ) < ∑ t ∈ Finset.Icc 1 (ℓ + m),
      σ.real (Set.univ ×ˢ (((t : ℤ) +ᵥ ·) ⁻¹' E_Y)) := by
    simp_rw [hterm_eq]
    have hsum_haar := sum_map_nsmul_add_abelianKroneckerHaar α hlm_pos z₀
    have hint_sum : ∀ S : Finset ℕ,
        ∫ z, g_E z ∂(∑ t ∈ S,
          mZ.map (fun s₀ ↦ z₀ + (ℓ + m) • s₀ + t • abelianKroneckerHom α 1)) =
          ∑ t ∈ S, ∫ s₀, g_E (z₀ + (ℓ + m) • s₀ + t • abelianKroneckerHom α 1) ∂mZ := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert a T hat ih =>
        have hfinT : IsFiniteMeasure
            (∑ t ∈ T, mZ.map (fun s₀ ↦ z₀ + (ℓ + m) • s₀ + t • abelianKroneckerHom α 1)) := by
          refine ⟨?_⟩
          rw [finset_sum_measure_apply]
          exact ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_lt_top _ _
        have hfina : IsFiniteMeasure
            (mZ.map (fun s₀ ↦ z₀ + (ℓ + m) • s₀ + a • abelianKroneckerHom α 1)) :=
          Measure.isFiniteMeasure_map _ _
        have hint_b : ∀ (ν' : Measure Z) [IsFiniteMeasure ν'], Integrable g_E ν' := fun ν' _ ↦
          Integrable.of_bound hg_E_meas.aestronglyMeasurable 1
            (.of_forall fun z ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
              exact prob_measureReal_le_one _ _)
        have hm_map_a : ∫ z, g_E z ∂(mZ.map
              (fun s₀ ↦ z₀ + (ℓ + m) • s₀ + a • abelianKroneckerHom α 1)) =
            ∫ s₀, g_E (z₀ + (ℓ + m) • s₀ + a • abelianKroneckerHom α 1) ∂mZ :=
          integral_map
            ((continuous_const.add (continuous_nsmul (ℓ + m))).add
              continuous_const).measurable.aemeasurable
            hg_E_meas.aestronglyMeasurable
        rw [Finset.sum_insert hat, Finset.sum_insert hat,
          integral_add_measure (hint_b _) (hint_b _), hm_map_a, ih]
    rw [← hint_sum (Finset.Icc 1 (ℓ + m)), hsum_haar, integral_smul_measure,
      ENNReal.toReal_natCast, smul_eq_mul]
    have hint_gE : ∫ z, g_E z ∂mZ = μ.real E_Y := by
      have hm_ind_p : Measurable (fun q : Z × Y ↦ E_Y.indicator (fun _ ↦ (1 : ℝ)) q.2) :=
        (measurable_const.indicator hEY_open.measurableSet).comp measurable_snd
      have hint_p : Integrable (fun q : Z × Y ↦ E_Y.indicator (fun _ ↦ (1 : ℝ)) q.2)
          (mZ ⊗ₘ η) :=
        Integrable.of_bound hm_ind_p.aestronglyMeasurable 1
          (.of_forall fun q ↦ by by_cases hq : q.2 ∈ E_Y <;> simp [Set.indicator, hq])
      have h1 : μ.real E_Y = ∫ q, E_Y.indicator (fun _ ↦ (1 : ℝ)) q.2 ∂(mZ ⊗ₘ η) := by
        rw [hη_dis, ← integral_indicator_one hEY_open.measurableSet]
        exact (integral_map (hπ_cont.measurable.prodMk measurable_id').aemeasurable
          hm_ind_p.aestronglyMeasurable).symm
      rw [h1, Measure.integral_compProd hint_p]
      refine integral_congr_ae (.of_forall fun _ ↦ ?_)
      dsimp only
      simp only [← Pi.one_def]
      exact (integral_indicator_one hEY_open.measurableSet).symm
    rw [hint_gE]
    have hμ_real_pos : 0 < μ.real E_Y := ENNReal.toReal_pos hμ_EY.ne' (measure_ne_top μ E_Y)
    exact mul_pos (Nat.cast_pos.mpr hlm_pos) hμ_real_pos
  obtain ⟨t, ht_mem, ht_pos⟩ : ∃ t ∈ Finset.Icc 1 (ℓ + m),
      (0 : ℝ) < σ.real (Set.univ ×ˢ (((t : ℤ) +ᵥ ·) ⁻¹' E_Y)) := by
    by_contra! hall
    exact hsum_pos.not_ge (Finset.sum_nonpos hall)
  rw [Finset.mem_Icc] at ht_mem
  refine ⟨t, ht_mem.1, by omega, ?_⟩
  by_contra! hc0
  have h0 : σ (Set.univ ×ˢ (((t : ℤ) +ᵥ ·) ⁻¹' E_Y)) = 0 := le_antisymm hc0 zero_le
  simp [measureReal_def, h0] at ht_pos

private lemma conv_support_basis_null {Y : Type*} [MetricSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {α : ℤ →+ CountableTorus}
    {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ) (z₀ : AbelianKroneckerGroup α)
    (π : Y → AbelianKroneckerGroup α) (hπ_cont : Continuous π)
    (ξ η : Kernel (AbelianKroneckerGroup α) Y) [IsMarkovKernel ξ] [IsMarkovKernel η]
    (hξ_fiber : ∀ᵐ s ∂abelianKroneckerHaar α, ∀ᵐ y ∂(ξ s), π y = z₀ + ℓ • s)
    {O₁ O₂ : Set Y} (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂) :
    (abelianKroneckerHaar α ⊗ₘ Kernel.prod ξ
      (η.comap (fun s₀ ↦ z₀ + (ℓ + m) • s₀)
        (continuous_const.add (continuous_nsmul (ℓ + m))).measurable)).snd
      {p : Y × Y | p.1 ∈ O₁ ∧ p.2 ∈ O₂ ∧
        ((abelianKroneckerHaar α ⊗ₘ Kernel.prod ξ
          (η.comap (fun s ↦ π p.1 + m • s)
            (continuous_const.add (continuous_nsmul m)).measurable)).snd)
          (O₁ ×ˢ O₂) = 0} = 0 := by
  let mZ := abelianKroneckerHaar α
  let ν := fun z₁ : AbelianKroneckerGroup α ↦
    (mZ ⊗ₘ Kernel.prod ξ
      (η.comap (fun s ↦ z₁ + m • s)
        (continuous_const.add (continuous_nsmul m)).measurable)).snd
  let σ := (mZ ⊗ₘ Kernel.prod ξ
    (η.comap (fun s₀ ↦ z₀ + (ℓ + m) • s₀)
      (continuous_const.add (continuous_nsmul (ℓ + m))).measurable)).snd
  let f : AbelianKroneckerGroup α → ℝ := fun s ↦ (ξ s).real O₁
  let g : AbelianKroneckerGroup α → ℝ := fun z ↦ (η z).real O₂
  have hf_meas : Measurable f :=
    ENNReal.measurable_toReal.comp (Kernel.measurable_coe ξ hO₁.measurableSet)
  have hg_meas : Measurable g :=
    ENNReal.measurable_toReal.comp (Kernel.measurable_coe η hO₂.measurableSet)
  have hf_01 : ∀ s, 0 ≤ f s ∧ f s ≤ 1 := fun s ↦ ⟨measureReal_nonneg, prob_measureReal_le_one _ _⟩
  have hg_01 : ∀ z, 0 ≤ g z ∧ g z ≤ 1 := fun z ↦ ⟨measureReal_nonneg, prob_measureReal_le_one _ _⟩
  have hf_int : Integrable f mZ := Integrable.of_bound hf_meas.aestronglyMeasurable 1
    (.of_forall fun s ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hf_01 s).1]; exact (hf_01 s).2)
  have hg_int : Integrable g mZ := Integrable.of_bound hg_meas.aestronglyMeasurable 1
    (.of_forall fun z ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hg_01 z).1]; exact (hg_01 z).2)
  let F : AbelianKroneckerGroup α → ℝ := fun z₁ ↦ ∫ s, f s * g (z₁ + m • s) ∂mZ
  have hF_eq : ∀ z₁ : AbelianKroneckerGroup α, (ν z₁).real (O₁ ×ˢ O₂) = F z₁ := fun z₁ ↦ by
    have hm_ind : Measurable ((O₁ ×ˢ O₂).indicator fun _ : Y × Y ↦ (1 : ℝ)) :=
      measurable_const.indicator (hO₁.measurableSet.prod hO₂.measurableSet)
    have hint_comp : Integrable
        (fun x : AbelianKroneckerGroup α × (Y × Y) ↦
          (O₁ ×ˢ O₂).indicator (fun _ ↦ (1 : ℝ)) x.2)
        (mZ ⊗ₘ Kernel.prod ξ
          (η.comap (fun s ↦ z₁ + m • s)
            (continuous_const.add (continuous_nsmul m)).measurable)) :=
      Integrable.of_bound (hm_ind.comp measurable_snd).aestronglyMeasurable 1
        (.of_forall fun x ↦ by
          by_cases hx : x.2 ∈ O₁ ×ˢ O₂ <;> simp [Set.indicator, hx])
    rw [← integral_indicator_one (hO₁.measurableSet.prod hO₂.measurableSet)]
    change ∫ p, (O₁ ×ˢ O₂).indicator (fun _ ↦ (1 : ℝ)) p
      ∂((mZ ⊗ₘ Kernel.prod ξ
        (η.comap (fun s ↦ z₁ + m • s)
          (continuous_const.add (continuous_nsmul m)).measurable)).map Prod.snd) = F z₁
    rw [integral_map measurable_snd.aemeasurable hm_ind.aestronglyMeasurable,
      Measure.integral_compProd hint_comp]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    dsimp only
    rw [Kernel.prod_apply, Kernel.comap_apply]
    have hprod_ind : (O₁ ×ˢ O₂).indicator (fun _ : Y × Y ↦ (1 : ℝ)) =
        fun p ↦ O₁.indicator (1 : Y → ℝ) p.1 * O₂.indicator (1 : Y → ℝ) p.2 := by
      funext p
      by_cases h1 : p.1 ∈ O₁ <;> by_cases h2 : p.2 ∈ O₂ <;>
        simp [Set.indicator, h1, h2, Set.mem_prod]
    rw [hprod_ind, integral_prod_mul, integral_indicator_one hO₁.measurableSet,
      integral_indicator_one hO₂.measurableSet]
  have hF_cont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro z₁
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hl1 := tendsto_integral_abs_add_sub_abelianKroneckerHaar α hg_int
    have hev_w := Metric.tendsto_nhds.mp hl1 (ε / ((m : ℝ) + 1)) (by positivity)
    have hsub_cont : Continuous (fun z₁' : AbelianKroneckerGroup α ↦ z₁' - z₁) :=
      continuous_id.sub continuous_const
    have h0 : (z₁ - z₁ : AbelianKroneckerGroup α) = 0 := sub_self z₁
    have hev_z := hsub_cont.tendsto z₁ |>.eventually (h0.symm ▸ hev_w)
    filter_upwards [hev_z] with z₁' hz₁'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hz₁'
    rw [Real.dist_eq]
    have hint1 : Integrable (fun s ↦ f s * g (z₁' + m • s)) mZ :=
      Integrable.of_bound
        (hf_meas.mul (hg_meas.comp
          (continuous_const.add (continuous_nsmul m)).measurable)).aestronglyMeasurable 1
        (.of_forall fun s ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_01 s).1, abs_of_nonneg (hg_01 _).1]
          exact mul_le_one_of_unit (hf_01 s).1 (hf_01 s).2 (hg_01 _).1 (hg_01 _).2)
    have hint2 : Integrable (fun s ↦ f s * g (z₁ + m • s)) mZ :=
      Integrable.of_bound
        (hf_meas.mul (hg_meas.comp
          (continuous_const.add (continuous_nsmul m)).measurable)).aestronglyMeasurable 1
        (.of_forall fun s ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_01 s).1, abs_of_nonneg (hg_01 _).1]
          exact mul_le_one_of_unit (hf_01 s).1 (hf_01 s).2 (hg_01 _).1 (hg_01 _).2)
    have hmap_le := map_nsmul_abelianKroneckerHaar_le α hm z₁
    let H : AbelianKroneckerGroup α → ℝ := fun z ↦ |g (z + (z₁' - z₁)) - g z|
    have hH_meas : Measurable H :=
      continuous_abs.measurable.comp ((hg_meas.comp (measurable_add_const _)).sub hg_meas)
    have hH_int_smul : Integrable H ((m : ℝ≥0∞) • mZ) :=
      ((hg_int.comp_add_right (z₁' - z₁)).sub hg_int).abs.smul_measure (ENNReal.natCast_ne_top m)
    have hdil_le : ∫ s, H (z₁ + m • s) ∂mZ ≤ (m : ℝ) * ∫ z, H z ∂mZ := by
      have hmap_int : ∫ z, H z ∂(mZ.map (fun s ↦ z₁ + m • s)) = ∫ s, H (z₁ + m • s) ∂mZ :=
        integral_map (continuous_const.add (continuous_nsmul m)).measurable.aemeasurable
          hH_meas.aestronglyMeasurable
      rw [← hmap_int]
      exact (integral_le_of_measure_le hmap_le (fun _ ↦ abs_nonneg _) hH_int_smul).trans_eq
        (by rw [integral_smul_measure, ENNReal.toReal_natCast, smul_eq_mul])
    calc |F z₁' - F z₁|
        = |∫ s, (f s * g (z₁' + m • s) - f s * g (z₁ + m • s)) ∂mZ| := by
          dsimp only [F]; rw [← integral_sub hint1 hint2]
      _ ≤ ∫ s, |f s * g (z₁' + m • s) - f s * g (z₁ + m • s)| ∂mZ := abs_integral_le_integral_abs
      _ ≤ ∫ s, H (z₁ + m • s) ∂mZ := by
          refine integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _)
            ((hH_int_smul.mono_measure hmap_le).comp_measurable
              (continuous_const.add (continuous_nsmul m)).measurable)
            (.of_forall fun s ↦ ?_)
          have heq : f s * g (z₁' + m • s) - f s * g (z₁ + m • s) =
              f s * (g ((z₁ + m • s) + (z₁' - z₁)) - g (z₁ + m • s)) := by
            rw [← mul_sub]
            congr 2
            congr 1
            abel
          dsimp only
          rw [heq, abs_mul, abs_of_nonneg (hf_01 s).1]
          exact mul_le_of_le_one_left (abs_nonneg _) (hf_01 s).2
      _ ≤ (m : ℝ) * ∫ z, H z ∂mZ := hdil_le
      _ < ((m : ℝ) + 1) * (ε / ((m : ℝ) + 1)) := by
          have hH0 : 0 ≤ ∫ z, H z ∂mZ := integral_nonneg fun _ ↦ abs_nonneg _
          nlinarith [hz₁', hH0]
      _ = ε := mul_div_cancel₀ ε (by positivity)
  set C : Set (AbelianKroneckerGroup α) := {s₀ | F (z₀ + ℓ • s₀) = 0}
  have hC_meas : MeasurableSet C :=
    (isClosed_eq (hF_cont.comp (continuous_const.add (continuous_nsmul ℓ)))
      continuous_const).measurableSet
  let h₁ : AbelianKroneckerGroup α → ℝ :=
    fun s₀ ↦ C.indicator (fun _ ↦ (1 : ℝ)) s₀ * f s₀ * g (z₀ + (ℓ + m) • s₀)
  have hh₁_meas : Measurable h₁ :=
    ((measurable_const.indicator hC_meas).mul hf_meas).mul
      (hg_meas.comp (continuous_const.add (continuous_nsmul (ℓ + m))).measurable)
  have hh₁_01 : ∀ s₀, 0 ≤ h₁ s₀ ∧ h₁ s₀ ≤ 1 := fun s₀ ↦ by
    dsimp only [h₁]
    by_cases hs : s₀ ∈ C
    · simp only [Set.indicator_of_mem hs, one_mul]
      exact ⟨mul_nonneg (hf_01 s₀).1 (hg_01 _).1,
        mul_le_one_of_unit (hf_01 s₀).1 (hf_01 s₀).2 (hg_01 _).1 (hg_01 _).2⟩
    · simp [Set.indicator_of_notMem hs]
  let R : AbelianKroneckerGroup α → ℝ :=
    fun u ↦ ∫ s₀, h₁ s₀ * f (s₀ + u) * g (z₀ + (ℓ + m) • s₀ + m • u) ∂mZ
  have hR_nn : ∀ u, 0 ≤ R u := fun u ↦ integral_nonneg fun s₀ ↦
    mul_nonneg (mul_nonneg (hh₁_01 s₀).1 (hf_01 _).1) (hg_01 _).1
  have hR_cont0 : ContinuousAt R 0 := by
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hlm_pos : 1 ≤ ℓ + m := by omega
    have hl1_f := tendsto_integral_abs_add_sub_abelianKroneckerHaar α hf_int
    have hl1_g := (tendsto_integral_abs_add_sub_abelianKroneckerHaar α hg_int).comp
      (show Tendsto (fun u : AbelianKroneckerGroup α ↦ m • u) (𝓝 0) (𝓝 0) by
        simpa using (continuous_nsmul m).tendsto (0 : AbelianKroneckerGroup α))
    have hev1 := Metric.tendsto_nhds.mp hl1_f (ε / 2) (half_pos hε)
    have hev2 := Metric.tendsto_nhds.mp hl1_g (ε / (2 * (((ℓ + m : ℕ) : ℝ) + 1))) (by positivity)
    filter_upwards [hev1, hev2] with u hu1 hu2
    dsimp only [Function.comp_apply] at hu2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] at hu1 hu2
    rw [Real.dist_eq]
    have hint_u : Integrable
        (fun s₀ ↦ h₁ s₀ * f (s₀ + u) * g (z₀ + (ℓ + m) • s₀ + m • u)) mZ :=
      Integrable.of_bound
        ((hh₁_meas.mul (hf_meas.comp (measurable_add_const u))).mul
          (hg_meas.comp ((continuous_const.add (continuous_nsmul (ℓ + m))).add
            continuous_const).measurable)).aestronglyMeasurable 1
        (.of_forall fun s₀ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg
            (mul_nonneg (mul_nonneg (hh₁_01 s₀).1 (hf_01 _).1) (hg_01 _).1)]
          exact mul_le_one_of_unit (mul_nonneg (hh₁_01 s₀).1 (hf_01 _).1)
            (mul_le_one_of_unit (hh₁_01 s₀).1 (hh₁_01 s₀).2 (hf_01 _).1 (hf_01 _).2)
            (hg_01 _).1 (hg_01 _).2)
    have hint_0 : Integrable
        (fun s₀ ↦ h₁ s₀ * f s₀ * g (z₀ + (ℓ + m) • s₀)) mZ :=
      Integrable.of_bound
        ((hh₁_meas.mul hf_meas).mul
          (hg_meas.comp
            (continuous_const.add (continuous_nsmul (ℓ + m))).measurable)).aestronglyMeasurable
        1 (.of_forall fun s₀ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg
            (mul_nonneg (mul_nonneg (hh₁_01 s₀).1 (hf_01 _).1) (hg_01 _).1)]
          exact mul_le_one_of_unit (mul_nonneg (hh₁_01 s₀).1 (hf_01 _).1)
            (mul_le_one_of_unit (hh₁_01 s₀).1 (hh₁_01 s₀).2 (hf_01 _).1 (hf_01 _).2)
            (hg_01 _).1 (hg_01 _).2)
    have hR0_eq : R 0 = ∫ s₀, h₁ s₀ * f s₀ * g (z₀ + (ℓ + m) • s₀) ∂mZ := by
      dsimp only [R]; simp
    have hmap_lm := map_nsmul_abelianKroneckerHaar_le α hlm_pos z₀
    let Hg : AbelianKroneckerGroup α → ℝ := fun z ↦ |g (z + m • u) - g z|
    have hHg_meas : Measurable Hg :=
      continuous_abs.measurable.comp ((hg_meas.comp (measurable_add_const _)).sub hg_meas)
    have hHg_int_smul : Integrable Hg (((ℓ + m : ℕ) : ℝ≥0∞) • mZ) :=
      ((hg_int.comp_add_right (m • u)).sub hg_int).abs.smul_measure
        (ENNReal.natCast_ne_top (ℓ + m))
    have hdil_g : ∫ s₀, Hg (z₀ + (ℓ + m) • s₀) ∂mZ ≤
        ((ℓ + m : ℕ) : ℝ) * ∫ z, Hg z ∂mZ := by
      have hmap_int : ∫ z, Hg z ∂(mZ.map (fun s₀ ↦ z₀ + (ℓ + m) • s₀)) =
          ∫ s₀, Hg (z₀ + (ℓ + m) • s₀) ∂mZ :=
        integral_map (continuous_const.add (continuous_nsmul (ℓ + m))).measurable.aemeasurable
          hHg_meas.aestronglyMeasurable
      rw [← hmap_int]
      exact (integral_le_of_measure_le hmap_lm (fun _ ↦ abs_nonneg _) hHg_int_smul).trans_eq
        (by rw [integral_smul_measure, ENNReal.toReal_natCast, smul_eq_mul])
    have habs_diff : |R u - R 0| ≤
        ∫ s₀, |f (s₀ + u) - f s₀| ∂mZ + ∫ s₀, Hg (z₀ + (ℓ + m) • s₀) ∂mZ := by
      have hint_f_diff : Integrable (fun s₀ ↦ |f (s₀ + u) - f s₀|) mZ :=
        ((hf_int.comp_add_right u).sub hf_int).abs
      have hint_Hg_dil : Integrable (fun s₀ ↦ Hg (z₀ + (ℓ + m) • s₀)) mZ :=
        (hHg_int_smul.mono_measure hmap_lm).comp_measurable
          (continuous_const.add (continuous_nsmul (ℓ + m))).measurable
      rw [hR0_eq]
      dsimp only [R]
      rw [← integral_sub hint_u hint_0, ← integral_add hint_f_diff hint_Hg_dil]
      refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
        (.of_forall fun _ ↦ abs_nonneg _) (hint_f_diff.add hint_Hg_dil)
        (.of_forall fun s₀ ↦ ?_))
      dsimp only
      have hsplit : h₁ s₀ * f (s₀ + u) * g (z₀ + (ℓ + m) • s₀ + m • u) -
          h₁ s₀ * f s₀ * g (z₀ + (ℓ + m) • s₀) =
          (h₁ s₀ * g (z₀ + (ℓ + m) • s₀ + m • u)) * (f (s₀ + u) - f s₀) +
            (h₁ s₀ * f s₀) * (g (z₀ + (ℓ + m) • s₀ + m • u) - g (z₀ + (ℓ + m) • s₀)) := by
        ring
      rw [hsplit]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (mul_nonneg (hh₁_01 s₀).1 (hg_01 _).1)]
        exact mul_le_of_le_one_left (abs_nonneg _)
          (mul_le_one_of_unit (hh₁_01 s₀).1 (hh₁_01 s₀).2 (hg_01 _).1 (hg_01 _).2)
      · rw [abs_mul, abs_of_nonneg (mul_nonneg (hh₁_01 s₀).1 (hf_01 _).1)]
        exact mul_le_of_le_one_left (abs_nonneg _)
          (mul_le_one_of_unit (hh₁_01 s₀).1 (hh₁_01 s₀).2 (hf_01 _).1 (hf_01 _).2)
    have hg_nn : 0 ≤ ∫ z, Hg z ∂mZ := integral_nonneg fun _ ↦ abs_nonneg _
    have hterm2_lt : ∫ s₀, Hg (z₀ + (ℓ + m) • s₀) ∂mZ < ε / 2 := by
      calc ∫ s₀, Hg (z₀ + (ℓ + m) • s₀) ∂mZ
          ≤ ((ℓ + m : ℕ) : ℝ) * ∫ z, Hg z ∂mZ := hdil_g
        _ < (((ℓ + m : ℕ) : ℝ) + 1) * (ε / (2 * (((ℓ + m : ℕ) : ℝ) + 1))) := by
            nlinarith [hu2]
        _ = ε / 2 := by field_simp
    linarith
  have hprod_meas : Measurable
      (fun q : AbelianKroneckerGroup α × AbelianKroneckerGroup α ↦
        h₁ q.2 * f (q.2 + q.1) * g (z₀ + (ℓ + m) • q.2 + m • q.1)) :=
    ((hh₁_meas.comp measurable_snd).mul
      (hf_meas.comp (measurable_snd.add measurable_fst))).mul
      (hg_meas.comp (((continuous_const.add (continuous_nsmul (ℓ + m))).comp
        continuous_snd).add ((continuous_nsmul m).comp continuous_fst)).measurable)
  have hprod_int : Integrable
      (fun q : AbelianKroneckerGroup α × AbelianKroneckerGroup α ↦
        h₁ q.2 * f (q.2 + q.1) * g (z₀ + (ℓ + m) • q.2 + m • q.1)) (mZ.prod mZ) :=
    Integrable.of_bound hprod_meas.aestronglyMeasurable 1
      (.of_forall fun q ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg
          (mul_nonneg (mul_nonneg (hh₁_01 q.2).1 (hf_01 _).1) (hg_01 _).1)]
        exact mul_le_one_of_unit (mul_nonneg (hh₁_01 q.2).1 (hf_01 _).1)
          (mul_le_one_of_unit (hh₁_01 q.2).1 (hh₁_01 q.2).2 (hf_01 _).1 (hf_01 _).2)
          (hg_01 _).1 (hg_01 _).2)
  have hR_int_zero : ∫ u, R u ∂mZ = 0 := by
    dsimp only [R]
    rw [integral_integral_swap hprod_int]
    refine integral_eq_zero_of_ae (.of_forall fun s₀ ↦ ?_)
    change ∫ u, h₁ s₀ * f (s₀ + u) * g (z₀ + (ℓ + m) • s₀ + m • u) ∂mZ = 0
    have heq : (fun u ↦ h₁ s₀ * f (s₀ + u) * g (z₀ + (ℓ + m) • s₀ + m • u)) =
        fun u ↦ h₁ s₀ * (f (u + s₀) * g (z₀ + ℓ • s₀ + m • (u + s₀))) := by
      funext u
      have h1 : s₀ + u = u + s₀ := add_comm s₀ u
      have h2 : z₀ + (ℓ + m) • s₀ + m • u = z₀ + ℓ • s₀ + m • (u + s₀) := by
        rw [add_nsmul, nsmul_add]; abel
      rw [h1, h2, mul_assoc]
    rw [heq, integral_const_mul,
      integral_add_right_abelianKroneckerHaar α
        (fun s ↦ f s * g (z₀ + ℓ • s₀ + m • s)) s₀]
    change h₁ s₀ * F (z₀ + ℓ • s₀) = 0
    by_cases hs : s₀ ∈ C
    · have hF0 : F (z₀ + ℓ • s₀) = 0 := hs
      rw [hF0, mul_zero]
    · simp [h₁, Set.indicator_of_notMem hs]
  have hR_int : Integrable R mZ := hprod_int.integral_prod_left
  have hR_ae0 : R =ᵐ[mZ] 0 :=
    (integral_eq_zero_iff_of_nonneg hR_nn hR_int).mp hR_int_zero
  have hR0 : R 0 = 0 := by
    by_contra hne
    have hpos : 0 < R 0 := lt_of_le_of_ne (hR_nn 0) (Ne.symm hne)
    obtain ⟨U, hU_sub, hUo, h0U⟩ := mem_nhds_iff.mp (hR_cont0.eventually (lt_mem_nhds hpos))
    have hU_pos : 0 < mZ U := hUo.measure_pos mZ ⟨0, h0U⟩
    have hU_zero : mZ U = 0 := measure_mono_null (fun u hu ↦ by
      have : 0 < R u := hU_sub hu
      exact this.ne') hR_ae0
    exact hU_pos.ne' hU_zero
  have hh₁_sq_int : Integrable (fun s₀ ↦ (h₁ s₀) ^ 2) mZ :=
    Integrable.of_bound (hh₁_meas.pow_const 2).aestronglyMeasurable 1
      (.of_forall fun s₀ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [(hh₁_01 s₀).1, (hh₁_01 s₀).2])
  have hh₁_sq_zero : ∫ s₀, (h₁ s₀) ^ 2 ∂mZ = 0 := by
    refine le_antisymm ?_ (integral_nonneg fun _ ↦ sq_nonneg _)
    rw [← hR0]
    dsimp only [R]
    simp only [add_zero, nsmul_zero]
    refine integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
      (Integrable.of_bound
        ((hh₁_meas.mul hf_meas).mul
          (hg_meas.comp
            (continuous_const.add (continuous_nsmul (ℓ + m))).measurable)).aestronglyMeasurable
        1 (.of_forall fun s₀ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg
            (mul_nonneg (mul_nonneg (hh₁_01 s₀).1 (hf_01 _).1) (hg_01 _).1)]
          exact mul_le_one_of_unit (mul_nonneg (hh₁_01 s₀).1 (hf_01 _).1)
            (mul_le_one_of_unit (hh₁_01 s₀).1 (hh₁_01 s₀).2 (hf_01 _).1 (hf_01 _).2)
            (hg_01 _).1 (hg_01 _).2))
      (.of_forall fun s₀ ↦ ?_)
    by_cases hs : s₀ ∈ C
    · simp only [h₁, Set.indicator_of_mem hs, one_mul]
      exact le_of_eq (by ring)
    · simp [h₁, Set.indicator_of_notMem hs]
  have hh₁_ae0 : h₁ =ᵐ[mZ] 0 := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hh₁_sq_int).mp
      hh₁_sq_zero] with s₀ hs₀
    exact sq_eq_zero_iff.mp hs₀
  set S_bad : Set (Y × Y) := {p : Y × Y | p.1 ∈ O₁ ∧ p.2 ∈ O₂ ∧ ν (π p.1) (O₁ ×ˢ O₂) = 0}
  have hS_eq : S_bad = (O₁ ∩ {y : Y | F (π y) = 0}) ×ˢ O₂ := by
    ext ⟨y₁, y₂⟩
    simp only [S_bad, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_inter_iff]
    have hz : ν (π y₁) (O₁ ×ˢ O₂) = 0 ↔ F (π y₁) = 0 := by
      rw [← hF_eq (π y₁), measureReal_eq_zero_iff]
    tauto
  have hS_meas : MeasurableSet S_bad := by
    rw [hS_eq]
    exact (hO₁.measurableSet.inter
      ((isClosed_eq (hF_cont.comp hπ_cont) continuous_const).measurableSet)).prod
      hO₂.measurableSet
  change σ S_bad = 0
  rw [← measureReal_eq_zero_iff]
  have hm_indS : Measurable (S_bad.indicator fun _ : Y × Y ↦ (1 : ℝ)) :=
    measurable_const.indicator hS_meas
  have hint_S : Integrable
      (fun x : AbelianKroneckerGroup α × (Y × Y) ↦ S_bad.indicator (fun _ ↦ (1 : ℝ)) x.2)
      (mZ ⊗ₘ Kernel.prod ξ
        (η.comap (fun s₀ ↦ z₀ + (ℓ + m) • s₀)
          (continuous_const.add (continuous_nsmul (ℓ + m))).measurable)) :=
    Integrable.of_bound (hm_indS.comp measurable_snd).aestronglyMeasurable 1
      (.of_forall fun x ↦ by by_cases hx : x.2 ∈ S_bad <;> simp [Set.indicator, hx])
  rw [← integral_indicator_one hS_meas]
  change ∫ p, S_bad.indicator (fun _ ↦ (1 : ℝ)) p
    ∂((mZ ⊗ₘ Kernel.prod ξ
      (η.comap (fun s₀ ↦ z₀ + (ℓ + m) • s₀)
        (continuous_const.add (continuous_nsmul (ℓ + m))).measurable)).map Prod.snd) = 0
  rw [integral_map measurable_snd.aemeasurable hm_indS.aestronglyMeasurable,
    Measure.integral_compProd hint_S]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hξ_fiber, hh₁_ae0] with s₀ hs₀_fib hs₀_zero
  simp only [Pi.zero_apply, ← Pi.one_def] at hs₀_zero ⊢
  rw [Kernel.prod_apply, Kernel.comap_apply, integral_indicator_one hS_meas, hS_eq,
    measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
  have hξ_eq : ξ s₀ (O₁ ∩ {y : Y | F (π y) = 0}) =
      if s₀ ∈ C then ξ s₀ O₁ else 0 := by
    have hae_set : (O₁ ∩ {y : Y | F (π y) = 0} : Set Y) =ᵐ[ξ s₀]
        if s₀ ∈ C then O₁ else ∅ := by
      refine hs₀_fib.mono fun y hy ↦ ?_
      by_cases hs : s₀ ∈ C
      · have hFy : F (π y) = 0 := by rw [hy]; exact hs
        simp [hs, hFy]
      · have hFy : F (π y) ≠ 0 := by rw [hy]; exact hs
        simp [hs, hFy]
    rw [measure_congr hae_set]
    split_ifs <;> simp
  rw [hξ_eq]
  split_ifs with hs
  · have : h₁ s₀ = 0 := hs₀_zero
    simpa [h₁, Set.indicator_of_mem hs, f, g, measureReal_def] using this
  · simp

/-- **Support concentration of dilated Kronecker couplings**: under the fiber concentration
`π y = z₀ + ℓ • s` for `abelianKroneckerHaar α`-a.e. `s` and `ξ s`-a.e. `y`, `σ`-almost every pair
`p ∈ Y × Y` lies in the topological support of the fiberwise dilated coupling `ν (π p.1)`. -/
theorem dilated_kronecker_coupling_support_null {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {α : ℤ →+ CountableTorus}
    {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ) (z₀ : AbelianKroneckerGroup α)
    (π : Y → AbelianKroneckerGroup α) (hπ_cont : Continuous π)
    (ξ η : Kernel (AbelianKroneckerGroup α) Y) [IsMarkovKernel ξ] [IsMarkovKernel η]
    (hξ_fiber : ∀ᵐ s ∂abelianKroneckerHaar α, ∀ᵐ y ∂(ξ s), π y = z₀ + ℓ • s) :
    (abelianKroneckerHaar α ⊗ₘ Kernel.prod ξ
      (η.comap (fun s₀ ↦ z₀ + (ℓ + m) • s₀)
        (continuous_const.add (continuous_nsmul (ℓ + m))).measurable)).snd
      {p : Y × Y | p ∉ ((abelianKroneckerHaar α ⊗ₘ Kernel.prod ξ
        (η.comap (fun s ↦ π p.1 + m • s)
          (continuous_const.add (continuous_nsmul m)).measurable)).snd).support} = 0 := by
  set B := TopologicalSpace.countableBasis Y
  have hB_cnt : B.Countable := TopologicalSpace.countable_countableBasis Y
  have hB_bas : TopologicalSpace.IsTopologicalBasis B :=
    TopologicalSpace.isBasis_countableBasis Y
  let ν := fun z₁ : AbelianKroneckerGroup α ↦
    (abelianKroneckerHaar α ⊗ₘ Kernel.prod ξ
      (η.comap (fun s ↦ z₁ + m • s)
        (continuous_const.add (continuous_nsmul m)).measurable)).snd
  have hsub : {p : Y × Y | p ∉ (ν (π p.1)).support} ⊆
      ⋃ O₁ ∈ B, ⋃ O₂ ∈ B, {p : Y × Y | p.1 ∈ O₁ ∧ p.2 ∈ O₂ ∧ ν (π p.1) (O₁ ×ˢ O₂) = 0} := by
    intro ⟨y₁, y₂⟩ hp
    simp only [Set.mem_ofPred_eq] at hp
    have hex : ∃ W : Set (Y × Y), IsOpen W ∧ (y₁, y₂) ∈ W ∧ ν (π y₁) W = 0 := by
      by_contra! hall
      exact hp ((Measure.mem_support_iff_forall (y₁, y₂)).mpr fun W hW ↦ by
        obtain ⟨U, hWU, hUo, hyU⟩ := mem_nhds_iff.mp hW
        exact (pos_iff_ne_zero.mpr (hall U hUo hyU)).trans_le (measure_mono hWU))
    obtain ⟨W, hWo, hyW, hW0⟩ := hex
    obtain ⟨U₁, U₂, hU₁o, hU₂o, hyU₁, hyU₂, hprod_sub⟩ := isOpen_prod_iff.mp hWo y₁ y₂ hyW
    obtain ⟨O₁, hO₁B, hyO₁, hO₁_sub⟩ := hB_bas.exists_subset_of_mem_open hyU₁ hU₁o
    obtain ⟨O₂, hO₂B, hyO₂, hO₂_sub⟩ := hB_bas.exists_subset_of_mem_open hyU₂ hU₂o
    refine Set.mem_iUnion₂.mpr ⟨O₁, hO₁B, Set.mem_iUnion₂.mpr ⟨O₂, hO₂B, ?_⟩⟩
    refine ⟨hyO₁, hyO₂, measure_mono_null ((Set.prod_mono hO₁_sub hO₂_sub).trans hprod_sub) hW0⟩
  refine measure_mono_null hsub ?_
  rw [measure_biUnion_null_iff hB_cnt]
  intro O₁ hO₁B
  rw [measure_biUnion_null_iff hB_cnt]
  intro O₂ hO₂B
  exact conv_support_basis_null hm hℓ z₀ π hπ_cont ξ η hξ_fiber
    (hB_bas.isOpen hO₁B) (hB_bas.isOpen hO₂B)

end Couplings

end MeasureTheory
