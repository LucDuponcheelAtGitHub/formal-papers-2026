module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gabriel Lacerda, "Typical expansive measures for
infinite-dimensional maps", arXiv:2610.09482 (v1), https://arxiv.org/abs/2610.09482. Original paper
copyright (c) 2026 Gabriel Lacerda, licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import PaperLib.Dynamics.Topological.MeasureExpansive.Basic
public import Papers.arxiv_2610_09482.Defs

import PaperLib.Dynamics.Ergodic.KolmogorovSinai.MeanDimVariational

/-!
# Metric Mean Dimension and Failure of MMD-Expansiveness for the Hilbert Cube Shift

This module formalizes Subsection 2.2 (*On a generalization of entropy-expansiveness*) of
`arXiv:2610.09482v1` for the two-sided shift $\sigma$ on the Hilbert cube
$\mathbf{Q} = [0, 1]^{\mathbb{Z}}$ (`ℤ → unitInterval`).

Specifically, we prove:
1. Closedness, compactness, and shift invariance of the coordinate subcubes
   $[0, c]^{\mathbb{Z}} \subseteq \mathbf{Q}$ (`Papers.«arxiv-2610.09482».hilbertCubeSubcube`),
   together with the
   inclusion $[0, \varepsilon / 3]^{\mathbb{Z}} \subseteq \Gamma_\varepsilon(\sigma, \xi_*)$ around
   the all-zero fixed point $\xi_*$
   (`Papers.«arxiv-2610.09482».hilbertCubeSubcube_div_three_subset_twoSidedBowenClosedBall_zero`).
2. Exact evaluation of both lower and upper metric mean dimensions on every nontrivial coordinate
   subcube $[0, c]^{\mathbb{Z}}$ ($0 < c \le 1$) and on every dynamical ball
   $\Gamma_\varepsilon(\sigma, \xi_*)$ ($\varepsilon > 0$):
   \[
     \underline{\mathrm{mdim}}_{\mathrm{M}}(\sigma, [0, c]^{\mathbb{Z}}, \rho)
     = \overline{\mathrm{mdim}}_{\mathrm{M}}(\sigma, [0, c]^{\mathbb{Z}}, \rho)
     = \underline{\mathrm{mdim}}_{\mathrm{M}}(\sigma, \Gamma_\varepsilon(\sigma, \xi_*), \rho)
     = \overline{\mathrm{mdim}}_{\mathrm{M}}(\sigma, \Gamma_\varepsilon(\sigma, \xi_*), \rho)
     = 1.
   \]
3. Failure of lower mmd-expansiveness for the Hilbert cube shift
   (`Papers.«arxiv-2610.09482».not_isLowerMmdExpansive_hilbertCubeShift`), together with the
   resulting obstructions
   to upper mmd-expansiveness, Bowen entropy-expansiveness, and topological two-sided expansiveness
   (`Papers.«arxiv-2610.09482».not_isUpperMmdExpansive_hilbertCubeShift`,
   `Papers.«arxiv-2610.09482».not_isEntropyExpansive_hilbertCubeShift`,
   `Papers.«arxiv-2610.09482».not_isTwoSidedExpansive_hilbertCubeShift`).

## Main declarations

- `Papers.«arxiv-2610.09482».hilbertCubeSubcube`,
  `Papers.«arxiv-2610.09482».isClosed_hilbertCubeSubcube`,
  `Papers.«arxiv-2610.09482».isCompact_hilbertCubeSubcube`,
  `Papers.«arxiv-2610.09482».hilbertCubeSubcube_mono`,
  `Papers.«arxiv-2610.09482».hilbertCubeSubcube_one`,
  `Papers.«arxiv-2610.09482».mapsTo_hilbertCubeShift_hilbertCubeSubcube`,
  `Papers.«arxiv-2610.09482».preimage_hilbertCubeShift_hilbertCubeSubcube`,
  `Papers.«arxiv-2610.09482».hilbertCubeSubcube_div_three_subset_twoSidedBowenClosedBall_zero`.
- `Papers.«arxiv-2610.09482».lowerMetricMeanDim_hilbertCubeShift_subcube_eq_one`,
  `Papers.«arxiv-2610.09482».upperMetricMeanDim_hilbertCubeShift_subcube_eq_one`,
  `Papers.«arxiv-2610.09482».lowerMetricMeanDim_hilbertCubeShift_univ_eq_one`,
  `Papers.«arxiv-2610.09482».upperMetricMeanDim_hilbertCubeShift_univ_eq_one`,
  `Papers.«arxiv-2610.09482».lowerMetricMeanDim_twoSidedBowenClosedBall_hilbertCubeZero_ge_one`,
  `Papers.«arxiv-2610.09482».lowerMetricMeanDim_twoSidedBowenClosedBall_hilbertCubeZero_eq_one`,
  `Papers.«arxiv-2610.09482».upperMetricMeanDim_twoSidedBowenClosedBall_hilbertCubeZero_eq_one`.
- `Papers.«arxiv-2610.09482».not_isLowerMmdExpansive_hilbertCubeShift`,
  `Papers.«arxiv-2610.09482».not_isUpperMmdExpansive_hilbertCubeShift`,
  `Papers.«arxiv-2610.09482».not_isEntropyExpansive_hilbertCubeShift`,
  `Papers.«arxiv-2610.09482».not_isTwoSidedExpansive_hilbertCubeShift`.

## Source correspondence

Corresponds to Gabriel Lacerda, *Typical expansive measures for infinite-dimensional maps*,
`arXiv:2610.09482v1`:

- Subsection 2.2 (*On a generalization of entropy-expansiveness*, invariant subcubes
  $[0, \varepsilon / 3]^{\mathbb{Z}} \subseteq \Gamma_\varepsilon(\xi_*)$ and metric mean dimension
  lower bound): `Papers.«arxiv-2610.09482».hilbertCubeSubcube`,
  `Papers.«arxiv-2610.09482».isClosed_hilbertCubeSubcube`,
  `Papers.«arxiv-2610.09482».isCompact_hilbertCubeSubcube`,
  `Papers.«arxiv-2610.09482».mapsTo_hilbertCubeShift_hilbertCubeSubcube`,
  `Papers.«arxiv-2610.09482».preimage_hilbertCubeShift_hilbertCubeSubcube`,
  `Papers.«arxiv-2610.09482».hilbertCubeSubcube_div_three_subset_twoSidedBowenClosedBall_zero`,
  `Papers.«arxiv-2610.09482».lowerMetricMeanDim_hilbertCubeShift_subcube_eq_one`,
  `Papers.«arxiv-2610.09482».upperMetricMeanDim_hilbertCubeShift_subcube_eq_one`,
  `Papers.«arxiv-2610.09482».lowerMetricMeanDim_twoSidedBowenClosedBall_hilbertCubeZero_ge_one`,
  `Papers.«arxiv-2610.09482».lowerMetricMeanDim_twoSidedBowenClosedBall_hilbertCubeZero_eq_one`,
  `Papers.«arxiv-2610.09482».upperMetricMeanDim_twoSidedBowenClosedBall_hilbertCubeZero_eq_one`.
- Subsection 2.2, Proposition 2.2 (non-lower-mmd-expansiveness of $\sigma : \mathbf{Q} \to
  \mathbf{Q}$ and expansivity hierarchy obstructions):
  `Papers.«arxiv-2610.09482».not_isLowerMmdExpansive_hilbertCubeShift`,
  `Papers.«arxiv-2610.09482».not_isUpperMmdExpansive_hilbertCubeShift`,
  `Papers.«arxiv-2610.09482».not_isEntropyExpansive_hilbertCubeShift`,
  `Papers.«arxiv-2610.09482».not_isTwoSidedExpansive_hilbertCubeShift`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_09482

open Dynamics PaperLib.Dynamics Set Filter Topology
open scoped Papers.arxiv_2610_09482 NNReal ENNReal unitInterval

/-! ### Section 1: Invariant coordinate subcubes $[0, c]^{\mathbb{Z}}$ of the Hilbert cube -/

section Subcube

/-- Coordinate subcube $[0, c]^{\mathbb{Z}} \cap [0, 1]^{\mathbb{Z}}$ of the Hilbert cube
`ℤ → unitInterval`, consisting of all bi-infinite sequences $\eta$ with $\eta_i \le c$ for every
$i \in \mathbb{Z}$. -/
def hilbertCubeSubcube (c : ℝ) : Set (ℤ → unitInterval) :=
  {η : ℤ → unitInterval | ∀ i : ℤ, (η i : ℝ) ≤ c}

/-- Definitional unfolding of `Papers.«arxiv-2610.09482».hilbertCubeSubcube`. -/
lemma hilbertCubeSubcube_def (c : ℝ) :
    hilbertCubeSubcube c = {η : ℤ → unitInterval | ∀ i : ℤ, (η i : ℝ) ≤ c} := rfl

@[simp, grind =]
lemma mem_hilbertCubeSubcube_iff {c : ℝ} {η : ℤ → unitInterval} :
    η ∈ hilbertCubeSubcube c ↔ ∀ i : ℤ, (η i : ℝ) ≤ c := Iff.rfl

/-- Monotonicity of `Papers.«arxiv-2610.09482».hilbertCubeSubcube` in the upper bound `c`. -/
theorem hilbertCubeSubcube_mono {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) :
    hilbertCubeSubcube c₁ ⊆ hilbertCubeSubcube c₂ :=
  fun _ hη i ↦ (hη i).trans hc

/-- At `c = 1`, `Papers.«arxiv-2610.09482».hilbertCubeSubcube 1` is the entire Hilbert cube
`Set.univ`. -/
@[simp]
theorem hilbertCubeSubcube_one : hilbertCubeSubcube 1 = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun η i ↦ _root_.unitInterval.le_one (η i)

/-- Every coordinate subcube `Papers.«arxiv-2610.09482».hilbertCubeSubcube c` is closed in the
product topology on
`ℤ → unitInterval`. -/
theorem isClosed_hilbertCubeSubcube (c : ℝ) : IsClosed (hilbertCubeSubcube c) := by
  rw [hilbertCubeSubcube_def, Set.ofPred_forall]
  exact isClosed_iInter fun i ↦
    isClosed_le (continuous_subtype_val.comp (continuous_apply i)) continuous_const

/-- Every coordinate subcube `Papers.«arxiv-2610.09482».hilbertCubeSubcube c` is compact in `ℤ →
unitInterval`. -/
theorem isCompact_hilbertCubeSubcube (c : ℝ) : IsCompact (hilbertCubeSubcube c) :=
  (isClosed_hilbertCubeSubcube c).isCompact

/-- Forward shift invariance of `Papers.«arxiv-2610.09482».hilbertCubeSubcube c` under
`Papers.«arxiv-2610.09482».hilbertCubeShift`.
-/
theorem mapsTo_hilbertCubeShift_hilbertCubeSubcube (c : ℝ) :
    Set.MapsTo (⇑hilbertCubeShift) (hilbertCubeSubcube c) (hilbertCubeSubcube c) :=
  fun _ hη i ↦ hη (i + 1)

/-- Exact two-sided shift invariance of `Papers.«arxiv-2610.09482».hilbertCubeSubcube c`: its
preimage under
`Papers.«arxiv-2610.09482».hilbertCubeShift` equals itself. -/
@[simp]
theorem preimage_hilbertCubeShift_hilbertCubeSubcube (c : ℝ) :
    ⇑hilbertCubeShift ⁻¹' hilbertCubeSubcube c = hilbertCubeSubcube c := by
  ext η
  simp only [Set.mem_preimage, mem_hilbertCubeSubcube_iff, hilbertCubeShift_apply]
  exact ⟨fun h i ↦ by simpa only [sub_add_cancel] using h (i - 1), fun h i ↦ h (i + 1)⟩

end Subcube

/-! ### Section 2: Isometric injection transfer, subcubes, and dynamical balls -/

section MetricMeanDimAndExpansivity

section IsometricTransfer

private lemma metricSepMaxcard_image_of_isometry {Y Z : Type*} [PseudoMetricSpace Y]
    [PseudoMetricSpace Z] {f : Y → Y} {g : Z → Z} {ι : Y → Z}
    (hiso : Isometry ι) (hinj : Function.Injective ι) (hconj : Function.Semiconj ι f g)
    (S : Set Y) (n : ℕ) (r : ℝ) :
    metricSepMaxcard g (ι '' S) n r = metricSepMaxcard f S n r := by
  classical
  apply le_antisymm
  · rw [metricSepMaxcard_def]
    refine iSup₂_le fun s' hs' ↦ ?_
    let ψ : s' → Y := fun z ↦ (hs'.1 z.2).choose
    have hψ_mem : ∀ z : s', ψ z ∈ S := fun z ↦ (hs'.1 z.2).choose_spec.1
    have hψ_eq : ∀ z : s', ι (ψ z) = z.1 := fun z ↦ (hs'.1 z.2).choose_spec.2
    have hψ_inj : Function.Injective ψ := fun z₁ z₂ h ↦
      Subtype.ext (by rw [← hψ_eq z₁, ← hψ_eq z₂, h])
    let s : Finset Y := Finset.univ.image ψ
    have hs_card : s.card = s'.card := by
      rw [Finset.card_image_of_injective _ hψ_inj, Finset.card_univ, Fintype.card_coe]
    have hs_sep : IsMetricSeparated f S n r (s : Set Y) := by
      refine ⟨?_, fun a ha b hb hab ↦ ?_⟩
      · rintro y hy
        obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
        exact hψ_mem z
      · obtain ⟨z₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
        obtain ⟨z₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
        have hz_ne : (z₁ : Z) ≠ (z₂ : Z) := fun h ↦ hab (congrArg ψ (Subtype.ext h))
        obtain ⟨k, hk, hdist⟩ := hs'.2 z₁.2 z₂.2 hz_ne
        refine ⟨k, hk, ?_⟩
        rwa [← hψ_eq z₁, ← hψ_eq z₂, ← hconj.iterate_right k (ψ z₁),
          ← hconj.iterate_right k (ψ z₂), hiso.dist_eq] at hdist
    rw [← hs_card, metricSepMaxcard_def]
    exact le_iSup₂ (f := fun (t : Finset Y) (_ : IsMetricSeparated f S n r t) ↦ (t.card : ℕ∞))
      s hs_sep
  · rw [metricSepMaxcard_def]
    refine iSup₂_le fun s hs ↦ ?_
    let s' : Finset Z := s.image ι
    have hs'_card : s'.card = s.card := Finset.card_image_of_injective _ hinj
    have hs'_sep : IsMetricSeparated g (ι '' S) n r (s' : Set Z) := by
      refine ⟨?_, fun u hu v hv huv ↦ ?_⟩
      · rintro z hz
        obtain ⟨y, hys, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
        exact ⟨y, hs.1 hys, rfl⟩
      · obtain ⟨a, has, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
        obtain ⟨b, hbs, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
        have hab : a ≠ b := fun h ↦ huv (congrArg ι h)
        obtain ⟨k, hk, hdist⟩ := hs.2 has hbs hab
        refine ⟨k, hk, ?_⟩
        rw [← hconj.iterate_right k a, ← hconj.iterate_right k b, hiso.dist_eq]
        exact hdist
    rw [← hs'_card, metricSepMaxcard_def]
    exact le_iSup₂
      (f := fun (t' : Finset Z) (_ : IsMetricSeparated g (ι '' S) n r t') ↦ (t'.card : ℕ∞))
      s' hs'_sep

private lemma scaleEntropySep_image_of_isometry {Y Z : Type*} [PseudoMetricSpace Y]
    [PseudoMetricSpace Z] {f : Y → Y} {g : Z → Z} {ι : Y → Z}
    (hiso : Isometry ι) (hinj : Function.Injective ι) (hconj : Function.Semiconj ι f g)
    (S : Set Y) (r : ℝ) :
    scaleEntropySep g (ι '' S) r = scaleEntropySep f S r := by
  simp_rw [scaleEntropySep_def, metricSepMaxcard_image_of_isometry hiso hinj hconj S _ r]

private lemma lowerMetricMeanDim_image_of_isometry {Y Z : Type*} [PseudoMetricSpace Y]
    [PseudoMetricSpace Z] {f : Y → Y} {g : Z → Z} {ι : Y → Z}
    (hiso : Isometry ι) (hinj : Function.Injective ι) (hconj : Function.Semiconj ι f g)
    (S : Set Y) :
    lowerMetricMeanDim g (ι '' S) = lowerMetricMeanDim f S := by
  simp_rw [lowerMetricMeanDim_eq_liminf_sep, scaleEntropySep_image_of_isometry hiso hinj hconj S]

private lemma upperMetricMeanDim_image_of_isometry {Y Z : Type*} [PseudoMetricSpace Y]
    [PseudoMetricSpace Z] {f : Y → Y} {g : Z → Z} {ι : Y → Z}
    (hiso : Isometry ι) (hinj : Function.Injective ι) (hconj : Function.Semiconj ι f g)
    (S : Set Y) :
    upperMetricMeanDim g (ι '' S) = upperMetricMeanDim f S := by
  simp_rw [upperMetricMeanDim_eq_limsup_sep, scaleEntropySep_image_of_isometry hiso hinj hconj S]

end IsometricTransfer

section HilbertCubeMeanDim

attribute [local instance] hilbertCubeMetricSpace

private lemma hasSum_inv_two_pow_nat_mmd : HasSum (fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ n) 2 := by
  simpa only [one_div, inv_pow] using hasSum_geometric_two

private lemma summable_inv_two_pow_int_mmd :
    Summable (fun i : ℤ ↦ (1 : ℝ) / (2 : ℝ) ^ i.natAbs) := by
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨by simpa only [Int.natAbs_natCast] using hasSum_inv_two_pow_nat_mmd.summable,
    by simpa only [Int.natAbs_neg, Int.natAbs_natCast] using hasSum_inv_two_pow_nat_mmd.summable⟩

private lemma tsum_inv_two_pow_int_mmd : (∑' i : ℤ, (1 : ℝ) / (2 : ℝ) ^ i.natAbs) = 3 := by
  have hnat : Summable (fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ (n : ℤ).natAbs) := by
    simpa only [Int.natAbs_natCast] using hasSum_inv_two_pow_nat_mmd.summable
  have hneg : Summable (fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ (-((n : ℤ) + 1)).natAbs) := by
    have heq : (fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ (-((n : ℤ) + 1)).natAbs) =
        fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ (n + 1) := by
      funext n
      have hna : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
      rw [hna]
    rw [heq]
    exact (summable_nat_add_iff 1).mpr hasSum_inv_two_pow_nat_mmd.summable
  rw [tsum_of_nat_of_neg_add_one (f := fun i : ℤ ↦ (1 : ℝ) / (2 : ℝ) ^ i.natAbs) hnat hneg]
  have h1 : (∑' n : ℕ, (1 : ℝ) / (2 : ℝ) ^ (n : ℤ).natAbs) = 2 := by
    simpa only [Int.natAbs_natCast] using hasSum_inv_two_pow_nat_mmd.tsum_eq
  have h2 : (∑' n : ℕ, (1 : ℝ) / (2 : ℝ) ^ (-((n : ℤ) + 1)).natAbs) = 1 := by
    have hshift : (fun n : ℕ ↦ (1 : ℝ) / (2 : ℝ) ^ (-((n : ℤ) + 1)).natAbs) =
        fun n : ℕ ↦ (1 / 2 : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ n) := by
      funext n
      have hna : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
      rw [hna, pow_succ']; ring
    rw [hshift, tsum_mul_left, hasSum_inv_two_pow_nat_mmd.tsum_eq]; norm_num
  rw [h1, h2]; norm_num

/-- Every coordinate subcube `hilbertCubeSubcube (ε / 3)` ($[0, \varepsilon / 3]^{\mathbb{Z}}$) is
contained in the bi-infinite closed dynamical `ε`-ball
`twoSidedBowenClosedBall hilbertCubeShift ε hilbertCubeZero` around the all-zero fixed point
`hilbertCubeZero`. -/
theorem hilbertCubeSubcube_div_three_subset_twoSidedBowenClosedBall_zero {ε : ℝ} :
    hilbertCubeSubcube (ε / 3) ⊆
      twoSidedBowenClosedBall hilbertCubeShift ε hilbertCubeZero := by
  intro η hη k
  rw [hilbertCubeShift_zpow_hilbertCubeZero, hilbertCube_dist_eq]
  have hterm : ∀ i : ℤ,
      |(hilbertCubeZero i : ℝ) - (((hilbertCubeShift ^ k) η) i : ℝ)| / (2 : ℝ) ^ i.natAbs ≤
        (ε / 3) * ((1 : ℝ) / (2 : ℝ) ^ i.natAbs) := fun i ↦ by
    rw [coe_hilbertCubeZero_apply, hilbertCubeShift_zpow_apply, zero_sub, abs_neg,
      abs_of_nonneg (_root_.unitInterval.nonneg _)]
    calc (η (i + k) : ℝ) / (2 : ℝ) ^ i.natAbs
        ≤ (ε / 3) / (2 : ℝ) ^ i.natAbs :=
          div_le_div_of_nonneg_right (hη (i + k)) (by positivity)
      _ = (ε / 3) * ((1 : ℝ) / (2 : ℝ) ^ i.natAbs) := by ring
  calc (∑' i : ℤ,
        |(hilbertCubeZero i : ℝ) - (((hilbertCubeShift ^ k) η) i : ℝ)| / (2 : ℝ) ^ i.natAbs)
      ≤ ∑' i : ℤ, (ε / 3) * ((1 : ℝ) / (2 : ℝ) ^ i.natAbs) :=
        (hilbertCube_dist_summable hilbertCubeZero ((hilbertCubeShift ^ k) η)).tsum_le_tsum hterm
          (summable_inv_two_pow_int_mmd.mul_left (ε / 3))
    _ = (ε / 3) * ∑' i : ℤ, (1 : ℝ) / (2 : ℝ) ^ i.natAbs := tsum_mul_left
    _ = ε := by rw [tsum_inv_two_pow_int_mmd]; ring

private noncomputable def hilbertCubeScaleSubcubeEquiv {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    (ℤ → unitInterval) ≃ ↥(hilbertCubeSubcube c) where
  toFun x :=
    ⟨fun i ↦ ⟨c * (x i : ℝ), mul_nonneg hc0.le (_root_.unitInterval.nonneg (x i)),
        (mul_le_of_le_one_right hc0.le (_root_.unitInterval.le_one (x i))).trans hc1⟩,
      fun i ↦ mul_le_of_le_one_right hc0.le (_root_.unitInterval.le_one (x i))⟩
  invFun y i :=
    ⟨(y.1 i : ℝ) / c, div_nonneg (_root_.unitInterval.nonneg (y.1 i)) hc0.le,
      (div_le_one hc0).mpr (y.2 i)⟩
  left_inv x := funext fun i ↦ Subtype.ext (mul_div_cancel_left₀ (x i : ℝ) hc0.ne')
  right_inv y := Subtype.ext (funext fun i ↦ Subtype.ext (mul_div_cancel₀ (y.1 i : ℝ) hc0.ne'))

private lemma dist_hilbertCubeScaleSubcubeEquiv {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (x₁ x₂ : ℤ → unitInterval) :
    dist (hilbertCubeScaleSubcubeEquiv hc0 hc1 x₁) (hilbertCubeScaleSubcubeEquiv hc0 hc1 x₂) =
      c * dist x₁ x₂ := by
  rw [Subtype.dist_eq, hilbertCube_dist_eq, hilbertCube_dist_eq, ← tsum_mul_left]
  refine tsum_congr fun i ↦ ?_
  change |c * (x₁ i : ℝ) - c * (x₂ i : ℝ)| / (2 : ℝ) ^ i.natAbs =
    c * (|(x₁ i : ℝ) - (x₂ i : ℝ)| / (2 : ℝ) ^ i.natAbs)
  rw [← mul_sub, abs_mul, abs_of_pos hc0, mul_div_assoc]

private lemma biLipschitzWith_hilbertCubeScaleSubcubeEquiv {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    BiLipschitzWith (Real.toNNReal c⁻¹) (Real.toNNReal c)
      (hilbertCubeScaleSubcubeEquiv hc0 hc1) := by
  refine ⟨AntilipschitzWith.of_le_mul_dist fun x₁ x₂ ↦ ?_,
    LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_⟩
  · rw [Real.coe_toNNReal c⁻¹ (inv_pos.mpr hc0).le,
      dist_hilbertCubeScaleSubcubeEquiv hc0 hc1 x₁ x₂, inv_mul_cancel_left₀ hc0.ne']
  · rw [Real.coe_toNNReal c hc0.le, dist_hilbertCubeScaleSubcubeEquiv hc0 hc1 x₁ x₂]

/-- For every `c ∈ (0, 1]`, the lower metric mean dimension of
`Papers.«arxiv-2610.09482».hilbertCubeShift` on the
invariant subcube `Papers.«arxiv-2610.09482».hilbertCubeSubcube c` ($[0, c]^{\mathbb{Z}}$) equals
`1`. -/
theorem lowerMetricMeanDim_hilbertCubeShift_subcube_eq_one {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    lowerMetricMeanDim (⇑hilbertCubeShift) (hilbertCubeSubcube c) = 1 := by
  let fSub : ↥(hilbertCubeSubcube c) → ↥(hilbertCubeSubcube c) :=
    (mapsTo_hilbertCubeShift_hilbertCubeSubcube c).restrict _ _ _
  have hconj_val : Function.Semiconj (Subtype.val : ↥(hilbertCubeSubcube c) → (ℤ → unitInterval))
      fSub ⇑hilbertCubeShift := fun _ ↦ rfl
  have hiso_eq := lowerMetricMeanDim_image_of_isometry isometry_subtype_coe Subtype.val_injective
    hconj_val Set.univ
  rw [Set.image_univ, Subtype.range_coe] at hiso_eq
  rw [hiso_eq]
  let e := hilbertCubeScaleSubcubeEquiv hc0 hc1
  have hconj_e : Function.Semiconj e ⇑hilbertCubeShift fSub := fun _ ↦ rfl
  have hbi := lowerMetricMeanDim_biLipschitz_eq
    (biLipschitzWith_hilbertCubeScaleSubcubeEquiv hc0 hc1) hconj_e Set.univ
  rw [Set.image_univ, e.surjective.range_eq] at hbi
  rw [hbi, hilbertCubeMetricSpace_def, hilbertCubeShift_def]
  exact lowerMetricMeanDim_twoSidedShift_icc_weighted_eq_one

/-- For every `c ∈ (0, 1]`, the upper metric mean dimension of
`Papers.«arxiv-2610.09482».hilbertCubeShift` on the
invariant subcube `Papers.«arxiv-2610.09482».hilbertCubeSubcube c` ($[0, c]^{\mathbb{Z}}$) equals
`1`. -/
theorem upperMetricMeanDim_hilbertCubeShift_subcube_eq_one {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    upperMetricMeanDim (⇑hilbertCubeShift) (hilbertCubeSubcube c) = 1 := by
  let fSub : ↥(hilbertCubeSubcube c) → ↥(hilbertCubeSubcube c) :=
    (mapsTo_hilbertCubeShift_hilbertCubeSubcube c).restrict _ _ _
  have hconj_val : Function.Semiconj (Subtype.val : ↥(hilbertCubeSubcube c) → (ℤ → unitInterval))
      fSub ⇑hilbertCubeShift := fun _ ↦ rfl
  have hiso_eq := upperMetricMeanDim_image_of_isometry isometry_subtype_coe Subtype.val_injective
    hconj_val Set.univ
  rw [Set.image_univ, Subtype.range_coe] at hiso_eq
  rw [hiso_eq]
  let e := hilbertCubeScaleSubcubeEquiv hc0 hc1
  have hconj_e : Function.Semiconj e ⇑hilbertCubeShift fSub := fun _ ↦ rfl
  have hbi := upperMetricMeanDim_biLipschitz_eq
    (biLipschitzWith_hilbertCubeScaleSubcubeEquiv hc0 hc1) hconj_e Set.univ
  rw [Set.image_univ, e.surjective.range_eq] at hbi
  rw [hbi, hilbertCubeMetricSpace_def, hilbertCubeShift_def]
  exact upperMetricMeanDim_twoSidedShift_icc_weighted_eq_one

/-- The lower metric mean dimension of `Papers.«arxiv-2610.09482».hilbertCubeShift` on the full
Hilbert cube
`Set.univ` equals `1`. -/
theorem lowerMetricMeanDim_hilbertCubeShift_univ_eq_one :
    lowerMetricMeanDim (⇑hilbertCubeShift) Set.univ = 1 := by
  rw [← hilbertCubeSubcube_one]
  exact lowerMetricMeanDim_hilbertCubeShift_subcube_eq_one zero_lt_one le_rfl

/-- The upper metric mean dimension of `Papers.«arxiv-2610.09482».hilbertCubeShift` on the full
Hilbert cube
`Set.univ` equals `1`. -/
theorem upperMetricMeanDim_hilbertCubeShift_univ_eq_one :
    upperMetricMeanDim (⇑hilbertCubeShift) Set.univ = 1 := by
  rw [← hilbertCubeSubcube_one]
  exact upperMetricMeanDim_hilbertCubeShift_subcube_eq_one zero_lt_one le_rfl

/-- For every `ε > 0`, the lower metric mean dimension of
`Papers.«arxiv-2610.09482».hilbertCubeShift` on the
bi-infinite closed dynamical ball `twoSidedBowenClosedBall hilbertCubeShift ε hilbertCubeZero` is
at least `1`. -/
theorem lowerMetricMeanDim_twoSidedBowenClosedBall_hilbertCubeZero_ge_one {ε : ℝ} (hε : 0 < ε) :
    1 ≤ lowerMetricMeanDim (⇑hilbertCubeShift)
      (twoSidedBowenClosedBall hilbertCubeShift ε hilbertCubeZero) := by
  let c : ℝ := min (ε / 3) 1
  have hc0 : 0 < c := lt_min (by positivity) zero_lt_one
  have hc1 : c ≤ 1 := min_le_right (ε / 3) 1
  have hsub : hilbertCubeSubcube c ⊆
      twoSidedBowenClosedBall hilbertCubeShift ε hilbertCubeZero :=
    (hilbertCubeSubcube_mono (min_le_left (ε / 3) 1)).trans
      hilbertCubeSubcube_div_three_subset_twoSidedBowenClosedBall_zero
  rw [← lowerMetricMeanDim_hilbertCubeShift_subcube_eq_one hc0 hc1]
  exact lowerMetricMeanDim_mono_subset hsub

/-- For every `ε > 0`, the lower metric mean dimension of
`Papers.«arxiv-2610.09482».hilbertCubeShift` on
`twoSidedBowenClosedBall hilbertCubeShift ε hilbertCubeZero` equals `1`. -/
theorem lowerMetricMeanDim_twoSidedBowenClosedBall_hilbertCubeZero_eq_one {ε : ℝ} (hε : 0 < ε) :
    lowerMetricMeanDim (⇑hilbertCubeShift)
      (twoSidedBowenClosedBall hilbertCubeShift ε hilbertCubeZero) = 1 :=
  le_antisymm
    ((lowerMetricMeanDim_le_upperMetricMeanDim _ _).trans <|
      (upperMetricMeanDim_mono_subset (Set.subset_univ _)).trans_eq
        upperMetricMeanDim_hilbertCubeShift_univ_eq_one)
    (lowerMetricMeanDim_twoSidedBowenClosedBall_hilbertCubeZero_ge_one hε)

/-- For every `ε > 0`, the upper metric mean dimension of
`Papers.«arxiv-2610.09482».hilbertCubeShift` on
`twoSidedBowenClosedBall hilbertCubeShift ε hilbertCubeZero` equals `1`. -/
theorem upperMetricMeanDim_twoSidedBowenClosedBall_hilbertCubeZero_eq_one {ε : ℝ} (hε : 0 < ε) :
    upperMetricMeanDim (⇑hilbertCubeShift)
      (twoSidedBowenClosedBall hilbertCubeShift ε hilbertCubeZero) = 1 :=
  le_antisymm
    ((upperMetricMeanDim_mono_subset (Set.subset_univ _)).trans_eq
      upperMetricMeanDim_hilbertCubeShift_univ_eq_one)
    ((lowerMetricMeanDim_twoSidedBowenClosedBall_hilbertCubeZero_ge_one hε).trans
      (lowerMetricMeanDim_le_upperMetricMeanDim _ _))

/-- The shift homeomorphism `Papers.«arxiv-2610.09482».hilbertCubeShift` on the Hilbert cube `ℤ →
unitInterval`
(equipped with `Papers.«arxiv-2610.09482».hilbertCubeMetricSpace`) is not lower
metric-mean-dimension expansive
(`¬ Dynamics.IsLowerMmdExpansive hilbertCubeShift`). -/
theorem not_isLowerMmdExpansive_hilbertCubeShift :
    ¬ IsLowerMmdExpansive hilbertCubeShift := by
  rintro ⟨δ, hδ_pos, hall⟩
  have hge := lowerMetricMeanDim_twoSidedBowenClosedBall_hilbertCubeZero_ge_one hδ_pos
  rw [hall hilbertCubeZero] at hge
  exact one_ne_zero (nonpos_iff_eq_zero.mp hge)

/-- The Hilbert cube shift `Papers.«arxiv-2610.09482».hilbertCubeShift` is not upper
metric-mean-dimension
expansive (`¬ Dynamics.IsUpperMmdExpansive hilbertCubeShift`). -/
theorem not_isUpperMmdExpansive_hilbertCubeShift :
    ¬ IsUpperMmdExpansive hilbertCubeShift :=
  fun h ↦ not_isLowerMmdExpansive_hilbertCubeShift h.isLowerMmdExpansive

/-- The Hilbert cube shift `Papers.«arxiv-2610.09482».hilbertCubeShift` is not Bowen
entropy-expansive
(`¬ Dynamics.IsEntropyExpansive hilbertCubeShift`). -/
theorem not_isEntropyExpansive_hilbertCubeShift :
    ¬ IsEntropyExpansive hilbertCubeShift :=
  fun h ↦ not_isUpperMmdExpansive_hilbertCubeShift h.isUpperMmdExpansive

/-- The Hilbert cube shift `Papers.«arxiv-2610.09482».hilbertCubeShift` is not topologically
two-sided expansive
(`¬ Dynamics.IsTwoSidedExpansive hilbertCubeShift`). -/
theorem not_isTwoSidedExpansive_hilbertCubeShift :
    ¬ IsTwoSidedExpansive hilbertCubeShift := by
  rintro ⟨δ, hδ⟩
  obtain ⟨hδ_pos, hball⟩ :=
    isTwoSidedExpansiveWith_iff_twoSidedBowenClosedBall_eq_singleton.mp hδ
  exact not_isEntropyExpansive_hilbertCubeShift
    ⟨δ, isEntropyExpansiveWith_iff.mpr
      ⟨hδ_pos, fun x ↦ by rw [hball x, sepSubsetEntropy_singleton]⟩⟩

end HilbertCubeMeanDim

end MetricMeanDimAndExpansivity

end Papers.arxiv_2610_09482
