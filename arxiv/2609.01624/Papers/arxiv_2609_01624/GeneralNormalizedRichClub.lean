module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason P. Smith, Celia Hacker, Jānis
   Lazovskis, Florian Unger, Keith M. Smith, Daniela Egas Santander, "Higher-order rich clubs
   and configuration models on general directed hypergraphs", arXiv:2609.01624 (v2),
   https://arxiv.org/abs/2609.01624v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2609_01624.ConfigurationModel
public import Papers.arxiv_2609_01624.Density
public import Papers.arxiv_2609_01624.GeneralConfigurationModel
public import Papers.arxiv_2609_01624.GeneralHypergraph
public import Papers.arxiv_2609_01624.GeneralRichClub
public import Papers.arxiv_2609_01624.PermutationStats
public import Papers.arxiv_2609_01624.RichClub
public import Papers.arxiv_2609_01624.SimplicialBridge

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Normalized Hyper-Rich Club Curves, Robustness, and Specializations

Formalizes general configuration-model (`H^{GCM}`) normalized hyper-rich club curves on finite
general directed hypergraphs under standard Lean axioms (tiered/positional curves, normalizer
theory, exact cancellation, sandwich bounds, robustness thresholds, `H^{GCM}`-normalized combined
`I`-curves, HT `k = 2` coincidences, and breadth-`1` regular density) together with the pooled
general `I`-combined configuration model `H^{GICM}`.

At breadth `k = 1`, both the numerator (`genWeightedKEdgeCount H 1`) and denominator
(`genKDensityNormalizer dmode n 1`) of the literal `Finset.Icc 2 k` `k`-density formula vanish
(`0 / 0` indeterminate), motivating `genRegularKDensity H k := genIDensity H {k}`, which matches
`genReducedKDensity H k` on `k`-breadth-regular hypergraphs for `2 ≤ k` and recovers Nakajima's
undirected density `|E| / (2 ^ |V| - |V| - 1)` at `k = 1`.

For combined `I`-curves, `generalized_richclub.tex:150` normalizes via `H^{GCM}` (independent
per-breadth, per-position shuffling, yielding `ρ^{[2, b_max]}(ℓ) = ρ^2(ℓ)` on HT hypergraphs),
whereas Section 4.6 (`to_richclub.tex:476-487`, Definition 4.10) pools vertex occurrences across
positions and breadths in `H^{ICM}`. Section 4 formalizes `H^{GCM}`-normalized
`genNormalizedCombinedRichClub`, and Section 5 formalizes pooled `H^{GICM}`
(`toGenICombinedConfigurationModel`, `genPooledNormalizedCombinedRichClub`), proving pool
coincidence with `iCombinedPool` on `TOHypergraph.toGeneral` and with `H^{GCM}` on undirected
hypergraphs (`I = {1}`), plus a breadth-`2` HT witness preserving `kDegree 2` and `iDegree {2}`
while altering `posDegree 2 1 0`.

## Main declarations

- `genNormalizedTieredRichClub`, `genNormalizedPosTieredRichClub`, `genWeightedKEdgeCount`,
  `genKDensityNormalizer`, `genKDensityNormalizer_pos_iff`, `genWeightedKEdgeCount_one_eq_zero`,
  `genKDensityNormalizer_one_eq_zero`,
  `genNormalizedTieredRichClub_eq_edgeCountApprox_of_no_degenerates`,
  `genNormalizedTieredRichClub_sandwich_of_verts_card_bounds`.
- `GenIsUnderSupported`, `genUnderSupportedControlFraction`, `GenInHyperRichClubRegion`,
  `GenHasKHyperRichClub`, `genNormalizedCombinedRichClub`,
  `genNormalizedCombinedRichClub_ht_bmax_eq`, `genRegularKDensity`,
  `genRegularKDensity_one_undirected`.
- `genICombinedEdges`, `genICombinedPool`, `genICombinedFlatList`, `genSplitNestedSlices`,
  `genICombinedRawRows`, `toGenICombinedConfigurationModel`,
  `isSimple_toGenICombinedConfigurationModel`, `GenICMShuffleSpace`, `genICMExpectation`,
  `genPooledNormalizedCombinedRichClub`, `genICombinedPool_toGeneral`,
  `genICombinedRawRows_undirected_preserves_pool`,
  `exists_ht_genICombined_not_preserving_posDegree`.

## Source correspondence

- `arXiv:2609.01624v2`, Section 5.1–5.2 (`generalized_richclub.tex:80-86, 138-150`) and the
  general hypergraph carry-over of Section 4.6 (`to_richclub.tex:476-487`, Definition 4.10).
-/

public section

namespace Papers.arxiv_2609_01624

open scoped BigOperators

/-! ### 1. Generalized normalized tiered and positional rich club curves -/

/-- Generalized normalized tiered `k`-hyper-rich club curve
`ρ^k(ℓ) = δ^k(H^k_ℓ) / E[δ^k((H^{GCM})^k_ℓ)]` under `r` reroll rounds. -/
noncomputable def genNormalizedTieredRichClub {V : Type*} [DecidableEq V]
    (mode : SubhypergraphMode) (dmode : KDensityMode) (H : GeneralDirectedHypergraph V)
    (r k ℓ : ℕ) : ℝ :=
  genTieredRichClubCurve mode dmode H k ℓ /
    genCMExpectation H r (fun H_cm ↦ genTieredRichClubCurve mode dmode H_cm k ℓ)
/-- Definitional unfolding of `genNormalizedTieredRichClub`. -/
theorem genNormalizedTieredRichClub_def {V : Type*} [DecidableEq V] (mode : SubhypergraphMode)
    (dmode : KDensityMode) (H : GeneralDirectedHypergraph V) (r k ℓ : ℕ) :
    genNormalizedTieredRichClub mode dmode H r k ℓ =
      genTieredRichClubCurve mode dmode H k ℓ /
        genCMExpectation H r (fun H_cm ↦ genTieredRichClubCurve mode dmode H_cm k ℓ) := by rfl
/-- `genNormalizedTieredRichClub` is always non-negative. -/
theorem genNormalizedTieredRichClub_nonneg {V : Type*} [DecidableEq V] (mode : SubhypergraphMode)
    (dmode : KDensityMode) (H : GeneralDirectedHypergraph V) (r k ℓ : ℕ) :
    0 ≤ genNormalizedTieredRichClub mode dmode H r k ℓ := by
  rw [genNormalizedTieredRichClub_def]
  exact div_nonneg (genTieredRichClubCurve_nonneg mode dmode H k ℓ)
    (genCMExpectation_nonneg fun _ ↦ genTieredRichClubCurve_nonneg mode dmode _ k ℓ)

/-- Generalized normalized positional tiered `k`-hyper-rich club curve
`ρ_i^k(ℓ) = δ^k(H^k_{i,ℓ}) / E[δ^k((H^{GCM})^k_{i,ℓ})]` at `1`-based position `i`. -/
noncomputable def genNormalizedPosTieredRichClub {V : Type*} [DecidableEq V]
    (mode : SubhypergraphMode) (dmode : KDensityMode) (H : GeneralDirectedHypergraph V)
    (r k i ℓ : ℕ) : ℝ :=
  genPosTieredRichClubCurve mode dmode H k i ℓ /
    genCMExpectation H r (fun H_cm ↦ genPosTieredRichClubCurve mode dmode H_cm k i ℓ)
/-- Definitional unfolding of `genNormalizedPosTieredRichClub`. -/
theorem genNormalizedPosTieredRichClub_def {V : Type*} [DecidableEq V] (mode : SubhypergraphMode)
    (dmode : KDensityMode) (H : GeneralDirectedHypergraph V) (r k i ℓ : ℕ) :
    genNormalizedPosTieredRichClub mode dmode H r k i ℓ =
      genPosTieredRichClubCurve mode dmode H k i ℓ /
        genCMExpectation H r (fun H_cm ↦ genPosTieredRichClubCurve mode dmode H_cm k i ℓ) := by
  rfl
/-- `genNormalizedPosTieredRichClub` is always non-negative. -/
theorem genNormalizedPosTieredRichClub_nonneg {V : Type*} [DecidableEq V]
    (mode : SubhypergraphMode) (dmode : KDensityMode) (H : GeneralDirectedHypergraph V)
    (r k i ℓ : ℕ) : 0 ≤ genNormalizedPosTieredRichClub mode dmode H r k i ℓ := by
  rw [genNormalizedPosTieredRichClub_def]
  exact div_nonneg (genPosTieredRichClubCurve_nonneg mode dmode H k i ℓ)
    (genCMExpectation_nonneg fun _ ↦ genPosTieredRichClubCurve_nonneg mode dmode _ k i ℓ)

/-! ### 2. Weighted edge counts, normalizers, exact cancellation, and sandwich bounds -/

/-- Generalized weighted subedge count `Φ^k(H) = ∑_{i=2}^k β^i * |E^i(H)|`. -/
noncomputable def genWeightedKEdgeCount {V : Type*} (H : GeneralDirectedHypergraph V)
    (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 2 k, (subedgeCount i : ℝ) * ((H.kEdges i).card : ℝ)
/-- Definitional unfolding of `genWeightedKEdgeCount`. -/
theorem genWeightedKEdgeCount_def {V : Type*} (H : GeneralDirectedHypergraph V) (k : ℕ) :
    genWeightedKEdgeCount H k =
      ∑ i ∈ Finset.Icc 2 k, (subedgeCount i : ℝ) * ((H.kEdges i).card : ℝ) := by rfl
/-- `genWeightedKEdgeCount H k` is always non-negative. -/
theorem genWeightedKEdgeCount_nonneg {V : Type*} (H : GeneralDirectedHypergraph V) (k : ℕ) :
    0 ≤ genWeightedKEdgeCount H k := by
  rw [genWeightedKEdgeCount_def]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
/-- On a `k`-breadth-regular hypergraph (`2 ≤ k`), `genWeightedKEdgeCount` is `β^k * |E^k|`. -/
theorem genWeightedKEdgeCount_eq_of_isKBreadthRegular {V : Type*}
    {H : GeneralDirectedHypergraph V} {k : ℕ} (hreg : H.IsKBreadthRegular k) (hk : 2 ≤ k) :
    genWeightedKEdgeCount H k = (subedgeCount k : ℝ) * ((H.kEdges k).card : ℝ) := by
  rw [genWeightedKEdgeCount_def]
  refine Finset.sum_eq_single k (fun i _ hik ↦ ?_)
    (fun hk_not ↦ False.elim (hk_not (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)))
  have hzero : H.kEdges i = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]; intro e he
    rw [GeneralDirectedHypergraph.mem_kEdges] at he
    exact hik (he.2.symm.trans (hreg e he.1))
  rw [hzero, Multiset.card_zero, Nat.cast_zero, mul_zero]

/-- Normalizing denominator converting `genWeightedKEdgeCount` into `genKDensityByMode`. -/
def genKDensityNormalizer (dmode : KDensityMode) (n k : ℕ) : ℝ :=
  match dmode with
  | .reduced => (subedgeCount k : ℝ) * (maxGenKEdgesCard n k : ℝ)
  | .simple => ∑ i ∈ Finset.Icc 2 k, (subedgeCount i : ℝ) * (maxGenKEdgesCard n i : ℝ)
/-- Definitional unfolding of `genKDensityNormalizer`. -/
theorem genKDensityNormalizer_def (dmode : KDensityMode) (n k : ℕ) :
    genKDensityNormalizer dmode n k = match dmode with
      | .reduced => (subedgeCount k : ℝ) * (maxGenKEdgesCard n k : ℝ)
      | .simple =>
        ∑ i ∈ Finset.Icc 2 k, (subedgeCount i : ℝ) * (maxGenKEdgesCard n i : ℝ) := by rfl
/-- In `.reduced` mode, `genKDensityNormalizer` equals `β^k * P̂^k(n)`. -/
@[simp, grind =]
theorem genKDensityNormalizer_reduced (n k : ℕ) : genKDensityNormalizer .reduced n k =
    (subedgeCount k : ℝ) * (maxGenKEdgesCard n k : ℝ) := by rfl
/-- In `.simple` mode, `genKDensityNormalizer` equals `∑_{i=2}^k β^i * P̂^i(n)`. -/
@[simp, grind =]
theorem genKDensityNormalizer_simple (n k : ℕ) :
    genKDensityNormalizer .simple n k =
      ∑ i ∈ Finset.Icc 2 k, (subedgeCount i : ℝ) * (maxGenKEdgesCard n i : ℝ) := by rfl

/-- `maxGenKEdgesCard n k` is monotone in the vertex count `n`. -/
theorem maxGenKEdgesCard_mono_verts (k : ℕ) : Monotone (fun n ↦ maxGenKEdgesCard n k) := by
  intro n₁ n₂ hn; dsimp only
  rw [maxGenKEdgesCard_def, maxGenKEdgesCard_def]
  have hsub : validPartSizes n₁ k ⊆ validPartSizes n₂ k := fun p hp ↦ by
    rw [mem_validPartSizes] at hp ⊢; exact ⟨hp.1, hp.2.1, hp.2.2.trans hn⟩
  refine le_trans (Finset.sum_le_sum fun p hp ↦ ?_) (Finset.sum_le_sum_of_subset hsub)
  have hle₁ : (∑ x : Fin k, p x) ≤ n₁ := (mem_validPartSizes.mp hp).2.2
  rw [← prod_choose_partSizes_eq_div_factorial hle₁,
    ← prod_choose_partSizes_eq_div_factorial (hle₁.trans hn)]
  exact Finset.prod_le_prod fun x _ ↦ Nat.choose_le_choose (p x) (Nat.sub_le_sub_right hn _)

/-- For `2 ≤ k`, `maxGenKEdgesCard n k` is strictly positive iff `k ≤ n`. -/
theorem maxGenKEdgesCard_pos_iff {n k : ℕ} (hk : 2 ≤ k) :
    0 < maxGenKEdgesCard n k ↔ k ≤ n := by
  refine ⟨fun hpos ↦ ?_, fun hkn ↦ maxGenKEdgesCard_pos hk hkn⟩
  by_contra hnk
  have hempty : validPartSizes n k = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro p hp; rw [mem_validPartSizes] at hp
    have hsum : k ≤ ∑ x : Fin k, p x :=
      calc k = ∑ _x : Fin k, 1 := by simp
        _ ≤ ∑ x : Fin k, p x := Finset.sum_le_sum fun x _ ↦ hp.1 x
    omega
  rw [maxGenKEdgesCard_def, hempty, Finset.sum_empty] at hpos
  exact lt_irrefl 0 hpos

/-- For `2 ≤ k` and `k ≤ n`, `genKDensityNormalizer dmode n k` is strictly positive. -/
theorem genKDensityNormalizer_pos {dmode : KDensityMode} {n k : ℕ} (hk : 2 ≤ k)
    (hkn : k ≤ n) : 0 < genKDensityNormalizer dmode n k := by
  cases dmode with
  | reduced =>
    rw [genKDensityNormalizer_reduced]
    exact mul_pos (Nat.cast_pos.mpr (subedgeCount_pos hk))
      (Nat.cast_pos.mpr (maxGenKEdgesCard_pos hk hkn))
  | simple =>
    rw [genKDensityNormalizer_simple]
    exact Finset.sum_pos (fun i hi ↦ mul_pos
      (Nat.cast_pos.mpr (subedgeCount_pos (Finset.mem_Icc.mp hi).1))
      (Nat.cast_pos.mpr (maxGenKEdgesCard_pos (Finset.mem_Icc.mp hi).1
        ((Finset.mem_Icc.mp hi).2.trans hkn)))) ⟨k, Finset.mem_Icc.mpr ⟨hk, le_rfl⟩⟩

/-- In `.simple` mode, `genKDensityNormalizer .simple n k` is positive when `2 ≤ k`, `2 ≤ n`. -/
theorem genKDensityNormalizer_simple_pos {n k : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) :
    0 < genKDensityNormalizer .simple n k := by
  rw [genKDensityNormalizer_simple]
  have hterm : 0 < (subedgeCount 2 : ℝ) * (maxGenKEdgesCard n 2 : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (subedgeCount_pos le_rfl))
      (Nat.cast_pos.mpr (maxGenKEdgesCard_pos le_rfl hn))
  exact lt_of_lt_of_le hterm (Finset.single_le_sum
    (fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (Finset.mem_Icc.mpr ⟨le_rfl, hk⟩))

/-- Exact positivity characterization of `genKDensityNormalizer dmode n k` across modes. -/
theorem genKDensityNormalizer_pos_iff (dmode : KDensityMode) (n k : ℕ) :
    0 < genKDensityNormalizer dmode n k ↔
      2 ≤ k ∧ match dmode with | .reduced => k ≤ n | .simple => 2 ≤ n := by
  constructor
  · intro hpos
    have hk : 2 ≤ k := by
      by_contra hk2
      cases dmode with
      | reduced =>
        have hsub0 : subedgeCount k = 0 := by
          cases k with
          | zero => exact subedgeCount_zero
          | succ m => rw [show m + 1 = 1 by omega]; exact subedgeCount_one
        rw [genKDensityNormalizer_reduced, hsub0, Nat.cast_zero, zero_mul] at hpos
        exact lt_irrefl 0 hpos
      | simple =>
        rw [genKDensityNormalizer_simple, Finset.Icc_eq_empty (by omega),
          Finset.sum_empty] at hpos
        exact lt_irrefl 0 hpos
    refine ⟨hk, ?_⟩
    cases dmode with
    | reduced =>
      rw [genKDensityNormalizer_reduced] at hpos
      exact (maxGenKEdgesCard_pos_iff hk).mp (Nat.cast_pos.mp
        (pos_of_mul_pos_right hpos (le_of_lt (Nat.cast_pos.mpr (subedgeCount_pos hk)))))
    | simple =>
      by_contra hn2
      have hlt : n < 2 := Nat.lt_of_not_ge hn2
      rw [genKDensityNormalizer_simple, Finset.sum_eq_zero fun i hi ↦ ?_] at hpos
      · exact lt_irrefl 0 hpos
      · have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
        have hmax0 : maxGenKEdgesCard n i = 0 := by
          by_contra hne; have := (maxGenKEdgesCard_pos_iff hi2).mp (Nat.pos_of_ne_zero hne); omega
        rw [hmax0, Nat.cast_zero, mul_zero]
  · rintro ⟨hk, h⟩
    cases dmode with
    | reduced => exact genKDensityNormalizer_pos hk h
    | simple => exact genKDensityNormalizer_simple_pos hk h

/-- `genKDensityNormalizer dmode n k` is monotone in the vertex count `n`. -/
theorem genKDensityNormalizer_mono (dmode : KDensityMode) (k : ℕ) :
    Monotone (fun n ↦ genKDensityNormalizer dmode n k) := by
  intro n₁ n₂ hn; dsimp only
  cases dmode with
  | reduced =>
    rw [genKDensityNormalizer_reduced, genKDensityNormalizer_reduced]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (maxGenKEdgesCard_mono_verts k hn))
      (Nat.cast_nonneg _)
  | simple =>
    rw [genKDensityNormalizer_simple, genKDensityNormalizer_simple]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (maxGenKEdgesCard_mono_verts i hn)) (Nat.cast_nonneg _)

/-- Factorization of `genKDensityByMode` as `genWeightedKEdgeCount / genKDensityNormalizer`. -/
theorem genKDensityByMode_eq_genWeightedKEdgeCount_div {V : Type*} (dmode : KDensityMode)
    (H : GeneralDirectedHypergraph V) (k : ℕ) :
    genKDensityByMode dmode H k =
      genWeightedKEdgeCount H k / genKDensityNormalizer dmode H.verts.card k := by
  cases dmode with
  | reduced =>
    rw [genKDensityByMode_reduced, genReducedKDensity_def, genWeightedKEdgeCount_def,
      genKDensityNormalizer_reduced, maxGenKEdges_def]
  | simple =>
    rw [genKDensityByMode_simple, genSimpleKDensity_def, genWeightedKEdgeCount_def,
      genKDensityNormalizer_simple]
    simp_rw [maxGenKEdges_def]

/-- Generalized tiered weighted subedge-count curve `Φ^k(ℓ)` along `genTieredSubhypergraph`. -/
noncomputable def genTieredWeightedEdgeCurve {V : Type*} (mode : SubhypergraphMode)
    (H : GeneralDirectedHypergraph V) (k ℓ : ℕ) : ℝ :=
  genWeightedKEdgeCount (genTieredSubhypergraph mode H k ℓ) k
/-- Definitional unfolding of `genTieredWeightedEdgeCurve`. -/
theorem genTieredWeightedEdgeCurve_def {V : Type*} (mode : SubhypergraphMode)
    (H : GeneralDirectedHypergraph V) (k ℓ : ℕ) :
    genTieredWeightedEdgeCurve mode H k ℓ =
      genWeightedKEdgeCount (genTieredSubhypergraph mode H k ℓ) k := by rfl
/-- In `.strict` mode with `2 ≤ k`, `genTieredWeightedEdgeCurve` is `β^k * |E^k(H^k_ℓ)|`. -/
theorem genTieredWeightedEdgeCurve_strict_eq {V : Type*} (H : GeneralDirectedHypergraph V)
    {k : ℕ} (hk : 2 ≤ k) (ℓ : ℕ) :
    genTieredWeightedEdgeCurve .strict H k ℓ =
      (subedgeCount k : ℝ) * (((genTieredSubhypergraph .strict H k ℓ).kEdges k).card : ℝ) := by
  rw [genTieredWeightedEdgeCurve_def]
  exact genWeightedKEdgeCount_eq_of_isKBreadthRegular
    (isKBreadthRegular_genTieredSubhypergraph_strict H k ℓ) hk

/-- Generalized positional tiered weighted subedge-count curve. -/
noncomputable def genPosTieredWeightedEdgeCurve {V : Type*} (mode : SubhypergraphMode)
    (H : GeneralDirectedHypergraph V) (k i ℓ : ℕ) : ℝ :=
  genWeightedKEdgeCount (genPosTieredSubhypergraph mode H k i ℓ) k
/-- Definitional unfolding of `genPosTieredWeightedEdgeCurve`. -/
theorem genPosTieredWeightedEdgeCurve_def {V : Type*} (mode : SubhypergraphMode)
    (H : GeneralDirectedHypergraph V) (k i ℓ : ℕ) :
    genPosTieredWeightedEdgeCurve mode H k i ℓ =
      genWeightedKEdgeCount (genPosTieredSubhypergraph mode H k i ℓ) k := by rfl

/-- Expected generalized weighted subedge count `Φ^{GCM,k}(ℓ)` under `r` reroll rounds. -/
noncomputable def genCmWeightedEdgeExpectation {V : Type*} [DecidableEq V]
    (mode : SubhypergraphMode) (H : GeneralDirectedHypergraph V) (r k ℓ : ℕ) : ℝ :=
  genCMExpectation H r (fun H_cm ↦ genTieredWeightedEdgeCurve mode H_cm k ℓ)
/-- Definitional unfolding of `genCmWeightedEdgeExpectation`. -/
theorem genCmWeightedEdgeExpectation_def {V : Type*} [DecidableEq V] (mode : SubhypergraphMode)
    (H : GeneralDirectedHypergraph V) (r k ℓ : ℕ) :
    genCmWeightedEdgeExpectation mode H r k ℓ =
      genCMExpectation H r (fun H_cm ↦ genTieredWeightedEdgeCurve mode H_cm k ℓ) := by rfl
/-- `genCmWeightedEdgeExpectation` is always non-negative. -/
theorem genCmWeightedEdgeExpectation_nonneg {V : Type*} [DecidableEq V]
    (mode : SubhypergraphMode) (H : GeneralDirectedHypergraph V) (r k ℓ : ℕ) :
    0 ≤ genCmWeightedEdgeExpectation mode H r k ℓ := by
  rw [genCmWeightedEdgeExpectation_def]
  exact genCMExpectation_nonneg fun _ ↦ genWeightedKEdgeCount_nonneg _ k

/-- Generalized weighted edge-count ratio `Φ^k(ℓ) / Φ^{GCM,k}(ℓ)`. -/
noncomputable def genEdgeCountRichClubApprox {V : Type*} [DecidableEq V]
    (mode : SubhypergraphMode) (H : GeneralDirectedHypergraph V) (r k ℓ : ℕ) : ℝ :=
  genTieredWeightedEdgeCurve mode H k ℓ / genCmWeightedEdgeExpectation mode H r k ℓ
/-- Definitional unfolding of `genEdgeCountRichClubApprox`. -/
theorem genEdgeCountRichClubApprox_def {V : Type*} [DecidableEq V] (mode : SubhypergraphMode)
    (H : GeneralDirectedHypergraph V) (r k ℓ : ℕ) :
    genEdgeCountRichClubApprox mode H r k ℓ =
      genTieredWeightedEdgeCurve mode H k ℓ / genCmWeightedEdgeExpectation mode H r k ℓ := by rfl
/-- `genEdgeCountRichClubApprox` is always non-negative. -/
theorem genEdgeCountRichClubApprox_nonneg {V : Type*} [DecidableEq V] (mode : SubhypergraphMode)
    (H : GeneralDirectedHypergraph V) (r k ℓ : ℕ) :
    0 ≤ genEdgeCountRichClubApprox mode H r k ℓ := by
  rw [genEdgeCountRichClubApprox_def, genTieredWeightedEdgeCurve_def]
  exact div_nonneg (genWeightedKEdgeCount_nonneg _ k)
    (genCmWeightedEdgeExpectation_nonneg mode H r k ℓ)

/-- Expected generalized positional weighted subedge count under `r` reroll rounds. -/
noncomputable def genPosCmWeightedEdgeExpectation {V : Type*} [DecidableEq V]
    (mode : SubhypergraphMode) (H : GeneralDirectedHypergraph V) (r k i ℓ : ℕ) : ℝ :=
  genCMExpectation H r (fun H_cm ↦ genPosTieredWeightedEdgeCurve mode H_cm k i ℓ)
/-- Definitional unfolding of `genPosCmWeightedEdgeExpectation`. -/
theorem genPosCmWeightedEdgeExpectation_def {V : Type*} [DecidableEq V]
    (mode : SubhypergraphMode) (H : GeneralDirectedHypergraph V) (r k i ℓ : ℕ) :
    genPosCmWeightedEdgeExpectation mode H r k i ℓ =
      genCMExpectation H r (fun H_cm ↦ genPosTieredWeightedEdgeCurve mode H_cm k i ℓ) := by rfl

/-- Generalized positional weighted edge-count ratio approximating
`genNormalizedPosTieredRichClub`. -/
noncomputable def genPosEdgeCountRichClubApprox {V : Type*} [DecidableEq V]
    (mode : SubhypergraphMode) (H : GeneralDirectedHypergraph V) (r k i ℓ : ℕ) : ℝ :=
  genPosTieredWeightedEdgeCurve mode H k i ℓ / genPosCmWeightedEdgeExpectation mode H r k i ℓ
/-- Definitional unfolding of `genPosEdgeCountRichClubApprox`. -/
theorem genPosEdgeCountRichClubApprox_def {V : Type*} [DecidableEq V] (mode : SubhypergraphMode)
    (H : GeneralDirectedHypergraph V) (r k i ℓ : ℕ) :
    genPosEdgeCountRichClubApprox mode H r k i ℓ =
      genPosTieredWeightedEdgeCurve mode H k i ℓ /
        genPosCmWeightedEdgeExpectation mode H r k i ℓ := by rfl

private lemma genCMExpectation_congr {V : Type*} [DecidableEq V]
    (H : GeneralDirectedHypergraph V) (r : ℕ) {f₁ f₂ : GeneralDirectedHypergraph V → ℝ}
    (h : ∀ ω : GenCMShuffleSpace H r, f₁ (genCMSample H r ω) = f₂ (genCMSample H r ω)) :
    genCMExpectation H r f₁ = genCMExpectation H r f₂ := by
  rw [genCMExpectation_eq_sum, genCMExpectation_eq_sum]
  exact congrArg ((Fintype.card (GenCMShuffleSpace H r) : ℝ)⁻¹ * ·)
    (Finset.sum_congr rfl fun ω _ ↦ h ω)

private lemma genCMExpectation_div_const {V : Type*} [DecidableEq V]
    (H : GeneralDirectedHypergraph V) (r : ℕ) (f : GeneralDirectedHypergraph V → ℝ) (c : ℝ) :
    genCMExpectation H r (fun H_cm ↦ f H_cm / c) = genCMExpectation H r f / c := by
  rw [genCMExpectation_eq_sum, genCMExpectation_eq_sum, ← Finset.sum_div, mul_div_assoc]

private lemma genCMExpectation_mul_const {V : Type*} [DecidableEq V]
    (H : GeneralDirectedHypergraph V) (r : ℕ) (c : ℝ) (f : GeneralDirectedHypergraph V → ℝ) :
    genCMExpectation H r (fun H_cm ↦ c * f H_cm) = c * genCMExpectation H r f := by
  rw [genCMExpectation_eq_sum, genCMExpectation_eq_sum, ← Finset.mul_sum, mul_left_comm]

/-- **Exact generalized edge-count cancellation** when the observed normalizer is positive and
every configuration-model draw preserves the filtration vertex count. -/
theorem genNormalizedTieredRichClub_eq_edgeCountApprox {V : Type*} [DecidableEq V]
    (mode : SubhypergraphMode) (dmode : KDensityMode) (H : GeneralDirectedHypergraph V)
    (r k ℓ : ℕ)
    (hposN : 0 < genKDensityNormalizer dmode (genTieredSubhypergraph mode H k ℓ).verts.card k)
    (hconst : ∀ ω : GenCMShuffleSpace H r,
      (genTieredSubhypergraph mode (genCMSample H r ω) k ℓ).verts.card =
        (genTieredSubhypergraph mode H k ℓ).verts.card) :
    genNormalizedTieredRichClub mode dmode H r k ℓ = genEdgeCountRichClubApprox mode H r k ℓ := by
  have hexp :
      genCMExpectation H r (fun H_cm ↦ genTieredRichClubCurve mode dmode H_cm k ℓ) =
        genCmWeightedEdgeExpectation mode H r k ℓ /
          genKDensityNormalizer dmode (genTieredSubhypergraph mode H k ℓ).verts.card k := by
    rw [genCmWeightedEdgeExpectation_def, ← genCMExpectation_div_const]
    exact genCMExpectation_congr H r fun ω ↦ by
      rw [genTieredRichClubCurve_def, genKDensityByMode_eq_genWeightedKEdgeCount_div,
        ← genTieredWeightedEdgeCurve_def, hconst ω]
  rw [genNormalizedTieredRichClub_def, genEdgeCountRichClubApprox_def, hexp,
    genTieredRichClubCurve_def, genKDensityByMode_eq_genWeightedKEdgeCount_div,
    ← genTieredWeightedEdgeCurve_def]
  exact div_div_div_cancel_right₀ (ne_of_gt hposN) _ _

/-- Positional exact edge-count cancellation for `genNormalizedPosTieredRichClub`. -/
theorem genNormalizedPosTieredRichClub_eq_posEdgeCountApprox {V : Type*} [DecidableEq V]
    (mode : SubhypergraphMode) (dmode : KDensityMode) (H : GeneralDirectedHypergraph V)
    (r k i ℓ : ℕ)
    (hposN :
      0 < genKDensityNormalizer dmode (genPosTieredSubhypergraph mode H k i ℓ).verts.card k)
    (hconst : ∀ ω : GenCMShuffleSpace H r,
      (genPosTieredSubhypergraph mode (genCMSample H r ω) k i ℓ).verts.card =
        (genPosTieredSubhypergraph mode H k i ℓ).verts.card) :
    genNormalizedPosTieredRichClub mode dmode H r k i ℓ =
      genPosEdgeCountRichClubApprox mode H r k i ℓ := by
  have hexp :
      genCMExpectation H r (fun H_cm ↦ genPosTieredRichClubCurve mode dmode H_cm k i ℓ) =
        genPosCmWeightedEdgeExpectation mode H r k i ℓ /
          genKDensityNormalizer dmode (genPosTieredSubhypergraph mode H k i ℓ).verts.card k := by
    rw [genPosCmWeightedEdgeExpectation_def, ← genCMExpectation_div_const]
    exact genCMExpectation_congr H r fun ω ↦ by
      rw [genPosTieredRichClubCurve_def, genKDensityByMode_eq_genWeightedKEdgeCount_div,
        ← genPosTieredWeightedEdgeCurve_def, hconst ω]
  rw [genNormalizedPosTieredRichClub_def, genPosEdgeCountRichClubApprox_def, hexp,
    genPosTieredRichClubCurve_def, genKDensityByMode_eq_genWeightedKEdgeCount_div,
    ← genPosTieredWeightedEdgeCurve_def]
  exact div_div_div_cancel_right₀ (ne_of_gt hposN) _ _

private lemma mem_genKTierSubhypergraph_verts_iff_kDegree_pos {V : Type*} [DecidableEq V]
    (H : GeneralDirectedHypergraph V) (k : ℕ) (v : V) :
    v ∈ (H.kTierSubhypergraph k).verts ↔ 1 ≤ H.kDegree k v := by
  rw [GeneralDirectedHypergraph.mem_kTierSubhypergraph_verts,
    GeneralDirectedHypergraph.kDegree_def]
  constructor
  · rintro ⟨e, he, p, hp, hvp⟩
    have hpos : 0 < ((H.kEdges k).filter fun e' ↦ ∃ p ∈ e', v ∈ p).card :=
      Multiset.card_pos_iff_exists_mem.mpr ⟨e, Multiset.mem_filter.mpr ⟨he, p, hp, hvp⟩⟩
    omega
  · intro h
    have hpos : 0 < ((H.kEdges k).filter fun e' ↦ ∃ p ∈ e', v ∈ p).card := by omega
    obtain ⟨e, he⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
    rcases (Multiset.mem_filter.mp he).2 with ⟨p, hp, hvp⟩
    exact ⟨e, (Multiset.mem_filter.mp he).1, p, hp, hvp⟩

/-- Whenever `H`'s breadth-`k` hyperedges are part-disjoint and `NoDegenerateGenTier H r ω k`
holds, `genTieredSubhypergraph mode (genCMSample H r ω) k ℓ` has the same vertices as
`genTieredSubhypergraph mode H k ℓ`. -/
theorem verts_genTieredSubhypergraph_genCMSample_of_no_degenerates {V : Type*} [DecidableEq V]
    (mode : SubhypergraphMode) (H : GeneralDirectedHypergraph V) (r : ℕ) {k : ℕ}
    (hdisj : ∀ e ∈ H.kEdges k, IsPartDisjoint e) {ω : GenCMShuffleSpace H r}
    (hno : NoDegenerateGenTier H r ω k) (ℓ : ℕ) :
    (genTieredSubhypergraph mode (genCMSample H r ω) k ℓ).verts =
      (genTieredSubhypergraph mode H k ℓ).verts := by
  have hkdeg := kDegree_toGeneralConfigurationModel_of_no_degenerates hdisj hno
  have htier :
      ((genCMSample H r ω).kTierSubhypergraph k).verts = (H.kTierSubhypergraph k).verts := by
    ext v; rw [mem_genKTierSubhypergraph_verts_iff_kDegree_pos,
      mem_genKTierSubhypergraph_verts_iff_kDegree_pos, hkdeg v]
  have hfilt : genKDegreeFiltration (genCMSample H r ω) k ℓ = genKDegreeFiltration H k ℓ := by
    rw [genKDegreeFiltration_eq, genKDegreeFiltration_eq, toGeneralConfigurationModel_verts]
    ext v; simp [mem_centralityFiltration, hkdeg v]
  rw [genTieredSubhypergraph_def, genTieredSubhypergraph_def,
    GeneralDirectedHypergraph.induceByMode_verts, GeneralDirectedHypergraph.induceByMode_verts,
    htier, hfilt]

/-- Automatic exact edge-count cancellation when all breadth-`k` edges of `H` are part-disjoint
and no shuffle leaves degenerate rows in tier `k`. -/
theorem genNormalizedTieredRichClub_eq_edgeCountApprox_of_no_degenerates {V : Type*}
    [DecidableEq V] (mode : SubhypergraphMode) (dmode : KDensityMode)
    (H : GeneralDirectedHypergraph V) (r k ℓ : ℕ)
    (hposN : 0 < genKDensityNormalizer dmode (genTieredSubhypergraph mode H k ℓ).verts.card k)
    (hdisj : ∀ e ∈ H.kEdges k, IsPartDisjoint e)
    (hno : ∀ ω : GenCMShuffleSpace H r, NoDegenerateGenTier H r ω k) :
    genNormalizedTieredRichClub mode dmode H r k ℓ = genEdgeCountRichClubApprox mode H r k ℓ :=
  genNormalizedTieredRichClub_eq_edgeCountApprox mode dmode H r k ℓ hposN fun ω ↦
    congrArg Finset.card
      (verts_genTieredSubhypergraph_genCMSample_of_no_degenerates mode H r hdisj (hno ω) ℓ)

/-- **Two-sided sandwich bound for the generalized edge-count approximation** when sample vertex
counts lie in `[n_min, n_max]`. -/
theorem genNormalizedTieredRichClub_sandwich_of_verts_card_bounds {V : Type*} [DecidableEq V]
    (mode : SubhypergraphMode) (dmode : KDensityMode) (H : GeneralDirectedHypergraph V)
    (r k ℓ n_min n_max : ℕ)
    (hposN_0 : 0 < genKDensityNormalizer dmode (genTieredSubhypergraph mode H k ℓ).verts.card k)
    (hposN_min : 0 < genKDensityNormalizer dmode n_min k)
    (hbounds : ∀ ω : GenCMShuffleSpace H r,
      n_min ≤ (genTieredSubhypergraph mode (genCMSample H r ω) k ℓ).verts.card ∧
        (genTieredSubhypergraph mode (genCMSample H r ω) k ℓ).verts.card ≤ n_max)
    (hpos : 0 < genCmWeightedEdgeExpectation mode H r k ℓ) :
    let n₀ := (genTieredSubhypergraph mode H k ℓ).verts.card
    (genKDensityNormalizer dmode n_min k / genKDensityNormalizer dmode n₀ k) *
        genEdgeCountRichClubApprox mode H r k ℓ ≤
      genNormalizedTieredRichClub mode dmode H r k ℓ ∧
    genNormalizedTieredRichClub mode dmode H r k ℓ ≤
      (genKDensityNormalizer dmode n_max k / genKDensityNormalizer dmode n₀ k) *
        genEdgeCountRichClubApprox mode H r k ℓ := by
  intro n₀
  let N := fun n ↦ genKDensityNormalizer dmode n k
  have hNmax_pos : 0 < N n_max := lt_of_lt_of_le hposN_min
    (genKDensityNormalizer_mono dmode k (le_trans (hbounds default).1 (hbounds default).2))
  have hΦ_eq :
      genTieredRichClubCurve mode dmode H k ℓ * N n₀ = genTieredWeightedEdgeCurve mode H k ℓ := by
    rw [genTieredRichClubCurve_def, genKDensityByMode_eq_genWeightedKEdgeCount_div,
      ← genTieredWeightedEdgeCurve_def, div_mul_cancel₀ _ (ne_of_gt hposN_0)]
  have hpt : ∀ ω : GenCMShuffleSpace H r,
      genTieredRichClubCurve mode dmode (genCMSample H r ω) k ℓ =
        genTieredWeightedEdgeCurve mode (genCMSample H r ω) k ℓ /
          N (genTieredSubhypergraph mode (genCMSample H r ω) k ℓ).verts.card := fun ω ↦ by
    rw [genTieredRichClubCurve_def, genKDensityByMode_eq_genWeightedKEdgeCount_div,
      ← genTieredWeightedEdgeCurve_def]
  have hexp_lower :
      genCmWeightedEdgeExpectation mode H r k ℓ / N n_max ≤
        genCMExpectation H r (fun H_cm ↦ genTieredRichClubCurve mode dmode H_cm k ℓ) := by
    rw [genCmWeightedEdgeExpectation_def, ← genCMExpectation_div_const]
    exact genCMExpectation_mono fun ω ↦ by
      rw [hpt ω]
      exact div_le_div_of_nonneg_left (genWeightedKEdgeCount_nonneg _ k)
        (lt_of_lt_of_le hposN_min (genKDensityNormalizer_mono dmode k (hbounds ω).1))
        (genKDensityNormalizer_mono dmode k (hbounds ω).2)
  have hexp_upper :
      genCMExpectation H r (fun H_cm ↦ genTieredRichClubCurve mode dmode H_cm k ℓ) ≤
        genCmWeightedEdgeExpectation mode H r k ℓ / N n_min := by
    rw [genCmWeightedEdgeExpectation_def, ← genCMExpectation_div_const]
    exact genCMExpectation_mono fun ω ↦ by
      rw [hpt ω]
      exact div_le_div_of_nonneg_left (genWeightedKEdgeCount_nonneg _ k) hposN_min
        (genKDensityNormalizer_mono dmode k (hbounds ω).1)
  have halg : ∀ {x : ℝ}, 0 < x →
      (x / N n₀) * genEdgeCountRichClubApprox mode H r k ℓ =
        genTieredRichClubCurve mode dmode H k ℓ /
          (genCmWeightedEdgeExpectation mode H r k ℓ / x) := fun {x} hx ↦ by
    rw [genEdgeCountRichClubApprox_def, ← hΦ_eq]
    have hmul : (x / N n₀) * ((genTieredRichClubCurve mode dmode H k ℓ * N n₀) /
        genCmWeightedEdgeExpectation mode H r k ℓ) = ((x / N n₀) * N n₀) *
        (genTieredRichClubCurve mode dmode H k ℓ /
          genCmWeightedEdgeExpectation mode H r k ℓ) := by ring
    rw [hmul, div_mul_cancel₀ _ (ne_of_gt hposN_0)]
    field_simp [ne_of_gt hx, ne_of_gt hpos]
  refine ⟨?_, ?_⟩
  · rw [halg hposN_min, genNormalizedTieredRichClub_def]
    exact div_le_div_of_nonneg_left (genTieredRichClubCurve_nonneg mode dmode H k ℓ)
      (lt_of_lt_of_le (div_pos hpos hNmax_pos) hexp_lower) hexp_upper
  · rw [halg hNmax_pos, genNormalizedTieredRichClub_def]
    exact div_le_div_of_nonneg_left (genTieredRichClubCurve_nonneg mode dmode H k ℓ)
      (div_pos hpos hNmax_pos) hexp_lower

/-- **Strict-subhypergraph `k`-breadth-regular reduction**: for `.strict` and `2 ≤ k`,
`genEdgeCountRichClubApprox` reduces to `|E^{k,k}_ℓ| / E[|E^{GCM,k,k}_ℓ|]`. -/
theorem genEdgeCountRichClubApprox_strict_eq {V : Type*} [DecidableEq V]
    (H : GeneralDirectedHypergraph V) (r : ℕ) {k : ℕ} (hk : 2 ≤ k) (ℓ : ℕ) :
    genEdgeCountRichClubApprox .strict H r k ℓ =
      (((genTieredSubhypergraph .strict H k ℓ).kEdges k).card : ℝ) /
        genCMExpectation H r
          (fun H_cm ↦ (((genTieredSubhypergraph .strict H_cm k ℓ).kEdges k).card : ℝ)) := by
  have hexp :
      genCmWeightedEdgeExpectation .strict H r k ℓ =
        (subedgeCount k : ℝ) * genCMExpectation H r
          (fun H_cm ↦ (((genTieredSubhypergraph .strict H_cm k ℓ).kEdges k).card : ℝ)) := by
    rw [genCmWeightedEdgeExpectation_def, ← genCMExpectation_mul_const]
    exact genCMExpectation_congr H r fun ω ↦
      genTieredWeightedEdgeCurve_strict_eq (genCMSample H r ω) hk ℓ
  rw [genEdgeCountRichClubApprox_def, genTieredWeightedEdgeCurve_strict_eq H hk ℓ, hexp]
  exact mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (ne_of_gt (subedgeCount_pos hk)))

/-! ### 3. Computational robustness and generalized hyper-rich club regions -/

/-- A general hypergraph `H` is *under-supported* at threshold `η` if `H.verts.card < η`. -/
def GenIsUnderSupported {V : Type*} (η : ℕ) (H : GeneralDirectedHypergraph V) : Prop :=
  H.verts.card < η
/-- Characterization of `GenIsUnderSupported`. -/
@[simp, grind =]
theorem genIsUnderSupported_iff {V : Type*} (η : ℕ) (H : GeneralDirectedHypergraph V) :
    GenIsUnderSupported η H ↔ H.verts.card < η := Iff.rfl

/-- Fraction of `H^{GCM}` controls whose `(k, ℓ)` filtration subhypergraph has `< η` vertices. -/
noncomputable def genUnderSupportedControlFraction {V : Type*} [DecidableEq V] (η : ℕ)
    (mode : SubhypergraphMode) (H : GeneralDirectedHypergraph V) (r k ℓ : ℕ) : ℝ :=
  genCMExpectation H r
    (fun H_cm ↦ if (genTieredSubhypergraph mode H_cm k ℓ).verts.card < η then 1 else 0)
/-- Definitional unfolding of `genUnderSupportedControlFraction`. -/
theorem genUnderSupportedControlFraction_def {V : Type*} [DecidableEq V] (η : ℕ)
    (mode : SubhypergraphMode) (H : GeneralDirectedHypergraph V) (r k ℓ : ℕ) :
    genUnderSupportedControlFraction η mode H r k ℓ = genCMExpectation H r
      (fun H_cm ↦ if (genTieredSubhypergraph mode H_cm k ℓ).verts.card < η then 1 else 0) := by
  rfl
/-- `genUnderSupportedControlFraction` always lies in `[0, 1]`. -/
theorem genUnderSupportedControlFraction_mem_Icc {V : Type*} [DecidableEq V] (η : ℕ)
    (mode : SubhypergraphMode) (H : GeneralDirectedHypergraph V) (r k ℓ : ℕ) :
    0 ≤ genUnderSupportedControlFraction η mode H r k ℓ ∧
      genUnderSupportedControlFraction η mode H r k ℓ ≤ 1 := by
  rw [genUnderSupportedControlFraction_def]
  exact ⟨genCMExpectation_nonneg fun _ ↦ by split_ifs <;> norm_num,
    (genCMExpectation_mono fun _ ↦ by split_ifs <;> norm_num).trans_eq
      (genCMExpectation_const H r 1)⟩

/-- Filtration level `ℓ` is admissible under `(η, θ)` if `H^k_ℓ` has `≥ η` vertices and at
most a fraction `θ` of `H^{GCM}` controls are under-supported. -/
def GenIsAdmissibleFiltrationLevel {V : Type*} [DecidableEq V] (η : ℕ) (θ : ℝ)
    (mode : SubhypergraphMode) (H : GeneralDirectedHypergraph V) (r k ℓ : ℕ) : Prop :=
  ¬ GenIsUnderSupported η (genTieredSubhypergraph mode H k ℓ) ∧
    genUnderSupportedControlFraction η mode H r k ℓ ≤ θ
/-- Characterization of `GenIsAdmissibleFiltrationLevel`. -/
@[simp, grind =]
theorem genIsAdmissibleFiltrationLevel_iff {V : Type*} [DecidableEq V] (η : ℕ) (θ : ℝ)
    (mode : SubhypergraphMode) (H : GeneralDirectedHypergraph V) (r k ℓ : ℕ) :
    GenIsAdmissibleFiltrationLevel η θ mode H r k ℓ ↔
      η ≤ (genTieredSubhypergraph mode H k ℓ).verts.card ∧
        genUnderSupportedControlFraction η mode H r k ℓ ≤ θ := by
  simp [GenIsAdmissibleFiltrationLevel]

/-- Filtration level `ℓ` lies in the generalized `k`-hyper-rich club region for thresholds
`(τ, α, θ, η)` and `p`-value `pVal` if `τ < ρ^k(ℓ)`, `pVal < α`, and control support `≤ θ`. -/
def GenInHyperRichClubRegion {V : Type*} [DecidableEq V] (τ α θ : ℝ) (η : ℕ)
    (mode : SubhypergraphMode) (dmode : KDensityMode) (H : GeneralDirectedHypergraph V)
    (r k ℓ : ℕ) (pVal : ℝ) : Prop :=
  τ < genNormalizedTieredRichClub mode dmode H r k ℓ ∧ pVal < α ∧
    genUnderSupportedControlFraction η mode H r k ℓ ≤ θ
/-- Characterization of `GenInHyperRichClubRegion`. -/
@[simp, grind =]
theorem genInHyperRichClubRegion_iff {V : Type*} [DecidableEq V] (τ α θ : ℝ) (η : ℕ)
    (mode : SubhypergraphMode) (dmode : KDensityMode) (H : GeneralDirectedHypergraph V)
    (r k ℓ : ℕ) (pVal : ℝ) :
    GenInHyperRichClubRegion τ α θ η mode dmode H r k ℓ pVal ↔
      τ < genNormalizedTieredRichClub mode dmode H r k ℓ ∧ pVal < α ∧
        genUnderSupportedControlFraction η mode H r k ℓ ≤ θ := Iff.rfl

/-- Empirical one-sample `p`-value comparing `genTieredRichClubCurve` against `draws`. -/
noncomputable def genTieredControlOneSamplePValue {V : Type*} [DecidableEq V] {n : ℕ}
    (mode : SubhypergraphMode) (dmode : KDensityMode) (H : GeneralDirectedHypergraph V)
    (r k ℓ : ℕ) (draws : Fin n → GenCMShuffleSpace H r) : ℝ :=
  oneSamplePValue (genTieredRichClubCurve mode dmode H k ℓ)
    (fun j ↦ genTieredRichClubCurve mode dmode (genCMSample H r (draws j)) k ℓ)
/-- Definitional unfolding of `genTieredControlOneSamplePValue`. -/
theorem genTieredControlOneSamplePValue_def {V : Type*} [DecidableEq V] {n : ℕ}
    (mode : SubhypergraphMode) (dmode : KDensityMode) (H : GeneralDirectedHypergraph V)
    (r k ℓ : ℕ) (draws : Fin n → GenCMShuffleSpace H r) :
    genTieredControlOneSamplePValue mode dmode H r k ℓ draws =
      oneSamplePValue (genTieredRichClubCurve mode dmode H k ℓ)
        (fun j ↦ genTieredRichClubCurve mode dmode (genCMSample H r (draws j)) k ℓ) := by rfl

/-- Specialization of `GenInHyperRichClubRegion` using `oneSamplePValue` on `draws`. -/
def GenInOneSampleHyperRichClubRegion {V : Type*} [DecidableEq V] {n : ℕ} (τ α θ : ℝ) (η : ℕ)
    (mode : SubhypergraphMode) (dmode : KDensityMode) (H : GeneralDirectedHypergraph V)
    (r k ℓ : ℕ) (draws : Fin n → GenCMShuffleSpace H r) : Prop :=
  GenInHyperRichClubRegion τ α θ η mode dmode H r k ℓ
    (genTieredControlOneSamplePValue mode dmode H r k ℓ draws)
/-- Characterization of `GenInOneSampleHyperRichClubRegion`. -/
@[simp, grind =]
theorem genInOneSampleHyperRichClubRegion_iff {V : Type*} [DecidableEq V] {n : ℕ} (τ α θ : ℝ)
    (η : ℕ) (mode : SubhypergraphMode) (dmode : KDensityMode) (H : GeneralDirectedHypergraph V)
    (r k ℓ : ℕ) (draws : Fin n → GenCMShuffleSpace H r) :
    GenInOneSampleHyperRichClubRegion τ α θ η mode dmode H r k ℓ draws ↔
      τ < genNormalizedTieredRichClub mode dmode H r k ℓ ∧
        oneSamplePValue (genTieredRichClubCurve mode dmode H k ℓ)
          (fun j ↦ genTieredRichClubCurve mode dmode (genCMSample H r (draws j)) k ℓ) < α ∧
        genUnderSupportedControlFraction η mode H r k ℓ ≤ θ := Iff.rfl

/-- `H` exhibits a `k`-hyper-rich club if some `ℓ ≤ genMaxKDegree H k` lies in
`GenInHyperRichClubRegion`. -/
def GenHasKHyperRichClub {V : Type*} [DecidableEq V] (τ α θ : ℝ) (η : ℕ)
    (mode : SubhypergraphMode) (dmode : KDensityMode) (H : GeneralDirectedHypergraph V)
    (r k : ℕ) (pCurve : ℕ → ℝ) : Prop :=
  ∃ ℓ ≤ genMaxKDegree H k, GenInHyperRichClubRegion τ α θ η mode dmode H r k ℓ (pCurve ℓ)
/-- Characterization of `GenHasKHyperRichClub`. -/
@[simp, grind =]
theorem genHasKHyperRichClub_iff {V : Type*} [DecidableEq V] (τ α θ : ℝ) (η : ℕ)
    (mode : SubhypergraphMode) (dmode : KDensityMode) (H : GeneralDirectedHypergraph V)
    (r k : ℕ) (pCurve : ℕ → ℝ) :
    GenHasKHyperRichClub τ α θ η mode dmode H r k pCurve ↔
      ∃ ℓ ≤ genMaxKDegree H k, GenInHyperRichClubRegion τ α θ η mode dmode H r k ℓ (pCurve ℓ) :=
  Iff.rfl

/-! ### 4. Normalized combined `I`-curves (`H^{GCM}`), HT coincidences, and breadth-`1` density -/

/-- Generalized normalized combined `I`-hyper-rich club curve
`ρ^I(ℓ) = δ^I(H^I_ℓ) / E[δ^I((H^{GCM})^I_ℓ)]` under `r` reroll rounds, using the `H^{GCM}`
normalization reading (independent per-breadth, per-position shuffling) rather than the pooled
`H^{GICM}` model formalized below. -/
noncomputable def genNormalizedCombinedRichClub {V : Type*} [DecidableEq V]
    (mode : SubhypergraphMode) (H : GeneralDirectedHypergraph V) (r : ℕ) (I : Finset ℕ)
    (ℓ : ℕ) : ℝ :=
  genCombinedRichClubCurve mode H I ℓ /
    genCMExpectation H r (fun H_cm ↦ genCombinedRichClubCurve mode H_cm I ℓ)
/-- Definitional unfolding of `genNormalizedCombinedRichClub` under the `H^{GCM}` normalization
reading (independent per-breadth, per-position shuffling). -/
theorem genNormalizedCombinedRichClub_def {V : Type*} [DecidableEq V] (mode : SubhypergraphMode)
    (H : GeneralDirectedHypergraph V) (r : ℕ) (I : Finset ℕ) (ℓ : ℕ) :
    genNormalizedCombinedRichClub mode H r I ℓ =
      genCombinedRichClubCurve mode H I ℓ /
        genCMExpectation H r (fun H_cm ↦ genCombinedRichClubCurve mode H_cm I ℓ) := by rfl
/-- `genNormalizedCombinedRichClub` is always non-negative. -/
theorem genNormalizedCombinedRichClub_nonneg {V : Type*} [DecidableEq V]
    (mode : SubhypergraphMode) (H : GeneralDirectedHypergraph V) (r : ℕ) (I : Finset ℕ)
    (ℓ : ℕ) : 0 ≤ genNormalizedCombinedRichClub mode H r I ℓ := by
  rw [genNormalizedCombinedRichClub_def]
  exact div_nonneg (genCombinedRichClubCurve_nonneg mode H I ℓ)
    (genCMExpectation_nonneg fun _ ↦ genCombinedRichClubCurve_nonneg mode _ I ℓ)

/-- Normalizing denominator `∑_{i ∈ I} P̂^i(n)` of `genIDensity`. -/
def genIDensityNormalizer (n : ℕ) (I : Finset ℕ) : ℝ := ∑ i ∈ I, (maxGenKEdgesCard n i : ℝ)
/-- Definitional unfolding of `genIDensityNormalizer`. -/
theorem genIDensityNormalizer_def (n : ℕ) (I : Finset ℕ) :
    genIDensityNormalizer n I = ∑ i ∈ I, (maxGenKEdgesCard n i : ℝ) := by rfl
/-- `genIDensityNormalizer n I` is positive whenever `2 ≤ n` and `∃ i ∈ I, 1 ≤ i ∧ i ≤ n`. -/
theorem genIDensityNormalizer_pos {n : ℕ} {I : Finset ℕ} (hn : 2 ≤ n)
    (hI : ∃ i ∈ I, 1 ≤ i ∧ i ≤ n) : 0 < genIDensityNormalizer n I := by
  rw [genIDensityNormalizer_def]
  rcases hI with ⟨i, hi, hi1, hin⟩
  have hpos_i : 0 < maxGenKEdgesCard n i := by
    by_cases hi2 : 2 ≤ i
    · exact maxGenKEdgesCard_pos hi2 hin
    · obtain rfl : i = 1 := by omega
      rw [maxGenKEdgesCard_one]; exact subedgeCount_pos hn
  exact lt_of_lt_of_le (Nat.cast_pos.mpr hpos_i)
    (Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) hi)

/-- Combined `I`-edge count `∑_{i ∈ I} |E^i(H^I_ℓ)|` along `genCombinedSubhypergraph`. -/
noncomputable def genCombinedEdgeCountCurve {V : Type*} (mode : SubhypergraphMode)
    (H : GeneralDirectedHypergraph V) (I : Finset ℕ) (ℓ : ℕ) : ℝ :=
  ∑ i ∈ I, (((genCombinedSubhypergraph mode H I ℓ).kEdges i).card : ℝ)
/-- Definitional unfolding of `genCombinedEdgeCountCurve`. -/
theorem genCombinedEdgeCountCurve_def {V : Type*} (mode : SubhypergraphMode)
    (H : GeneralDirectedHypergraph V) (I : Finset ℕ) (ℓ : ℕ) :
    genCombinedEdgeCountCurve mode H I ℓ =
      ∑ i ∈ I, (((genCombinedSubhypergraph mode H I ℓ).kEdges i).card : ℝ) := by rfl

/-- Expected generalized combined `I`-edge count under `H^{GCM}`. -/
noncomputable def genGcmCombinedEdgeExpectation {V : Type*} [DecidableEq V]
    (mode : SubhypergraphMode) (H : GeneralDirectedHypergraph V) (r : ℕ) (I : Finset ℕ)
    (ℓ : ℕ) : ℝ :=
  genCMExpectation H r (fun H_cm ↦ genCombinedEdgeCountCurve mode H_cm I ℓ)
/-- Definitional unfolding of `genGcmCombinedEdgeExpectation`. -/
theorem genGcmCombinedEdgeExpectation_def {V : Type*} [DecidableEq V] (mode : SubhypergraphMode)
    (H : GeneralDirectedHypergraph V) (r : ℕ) (I : Finset ℕ) (ℓ : ℕ) :
    genGcmCombinedEdgeExpectation mode H r I ℓ =
      genCMExpectation H r (fun H_cm ↦ genCombinedEdgeCountCurve mode H_cm I ℓ) := by rfl

/-- Generalized combined edge-count ratio approximating `genNormalizedCombinedRichClub`. -/
noncomputable def genCombinedEdgeCountApprox {V : Type*} [DecidableEq V]
    (mode : SubhypergraphMode) (H : GeneralDirectedHypergraph V) (r : ℕ) (I : Finset ℕ)
    (ℓ : ℕ) : ℝ :=
  genCombinedEdgeCountCurve mode H I ℓ / genGcmCombinedEdgeExpectation mode H r I ℓ
/-- Definitional unfolding of `genCombinedEdgeCountApprox`. -/
theorem genCombinedEdgeCountApprox_def {V : Type*} [DecidableEq V] (mode : SubhypergraphMode)
    (H : GeneralDirectedHypergraph V) (r : ℕ) (I : Finset ℕ) (ℓ : ℕ) :
    genCombinedEdgeCountApprox mode H r I ℓ =
      genCombinedEdgeCountCurve mode H I ℓ / genGcmCombinedEdgeExpectation mode H r I ℓ := by rfl

/-- **Exact generalized combined edge-count cancellation** when `genIDensityNormalizer` is
positive and every configuration-model draw preserves the combined filtration vertex count. -/
theorem genNormalizedCombinedRichClub_eq_combinedEdgeCountApprox {V : Type*} [DecidableEq V]
    (mode : SubhypergraphMode) (H : GeneralDirectedHypergraph V) (r : ℕ) (I : Finset ℕ)
    (ℓ : ℕ)
    (hposN : 0 < genIDensityNormalizer (genCombinedSubhypergraph mode H I ℓ).verts.card I)
    (hconst : ∀ ω : GenCMShuffleSpace H r,
      (genCombinedSubhypergraph mode (genCMSample H r ω) I ℓ).verts.card =
        (genCombinedSubhypergraph mode H I ℓ).verts.card) :
    genNormalizedCombinedRichClub mode H r I ℓ =
      genCombinedEdgeCountApprox mode H r I ℓ := by
  have hpoint : ∀ H' : GeneralDirectedHypergraph V,
      genCombinedRichClubCurve mode H' I ℓ =
        genCombinedEdgeCountCurve mode H' I ℓ /
          genIDensityNormalizer (genCombinedSubhypergraph mode H' I ℓ).verts.card I := fun H' ↦ by
    rw [genCombinedRichClubCurve_def, genIDensity_def, genCombinedEdgeCountCurve_def,
      genIDensityNormalizer_def]
    simp_rw [maxGenKEdges_def]
  have hexp :
      genCMExpectation H r (fun H_cm ↦ genCombinedRichClubCurve mode H_cm I ℓ) =
        genGcmCombinedEdgeExpectation mode H r I ℓ /
          genIDensityNormalizer (genCombinedSubhypergraph mode H I ℓ).verts.card I := by
    rw [genGcmCombinedEdgeExpectation_def, ← genCMExpectation_div_const]
    exact genCMExpectation_congr H r fun ω ↦ by rw [hpoint, hconst ω]
  rw [genNormalizedCombinedRichClub_def, genCombinedEdgeCountApprox_def, hexp, hpoint]
  exact div_div_div_cancel_right₀ (ne_of_gt hposN) _ _

/-- Under `.strict` mode for `2 ≤ k`, `genNormalizedCombinedRichClub .strict H r {k} ℓ` (using the
`H^{GCM}` normalization reading with independent per-breadth, per-position shuffling, as opposed to
the pooled `H^{GICM}` model) coincides with `genNormalizedTieredRichClub .strict .reduced H r k ℓ`.
-/
theorem genNormalizedCombinedRichClub_singleton_strict {V : Type*} [DecidableEq V]
    (H : GeneralDirectedHypergraph V) (r : ℕ) {k : ℕ} (hk : 2 ≤ k) (ℓ : ℕ) :
    genNormalizedCombinedRichClub .strict H r {k} ℓ =
      genNormalizedTieredRichClub .strict .reduced H r k ℓ := by
  rw [genNormalizedCombinedRichClub_def, genNormalizedTieredRichClub_def,
    genCombinedRichClubCurve_singleton_strict H hk ℓ]
  exact congrArg (_ / ·) (genCMExpectation_congr H r fun ω ↦
    genCombinedRichClubCurve_singleton_strict (genCMSample H r ω) hk ℓ)

/-- For all `mode` and `dmode`, `genCombinedRichClubCurve mode H {2} ℓ` coincides with
`genTieredRichClubCurve mode dmode H 2 ℓ`. -/
theorem genCombinedRichClubCurve_two_eq {V : Type*} (mode : SubhypergraphMode)
    (dmode : KDensityMode) (H : GeneralDirectedHypergraph V) (ℓ : ℕ) :
    genCombinedRichClubCurve mode H {2} ℓ = genTieredRichClubCurve mode dmode H 2 ℓ := by
  rw [genCombinedRichClubCurve_def, genCombinedSubhypergraph_singleton,
    genTieredRichClubCurve_def, genIDensity_def, Finset.sum_singleton, Finset.sum_singleton]
  have hIcc : Finset.Icc 2 2 = {2} := by decide
  cases dmode with
  | reduced =>
    rw [genKDensityByMode_reduced, genReducedKDensity_def, hIcc, Finset.sum_singleton,
      subedgeCount_two, Nat.cast_one, one_mul, one_mul]
  | simple =>
    rw [genKDensityByMode_simple, genSimpleKDensity_def, hIcc, Finset.sum_singleton,
      Finset.sum_singleton, subedgeCount_two, Nat.cast_one, one_mul, one_mul]

/-- For all `mode` and `dmode`, `genNormalizedCombinedRichClub mode H r {2} ℓ` (under the
`H^{GCM}` independent per-breadth, per-position shuffling reading, contrasting with the pooled
`H^{GICM}` model) coincides with `genNormalizedTieredRichClub mode dmode H r 2 ℓ`. -/
theorem genNormalizedCombinedRichClub_two_eq {V : Type*} [DecidableEq V]
    (mode : SubhypergraphMode) (dmode : KDensityMode) (H : GeneralDirectedHypergraph V)
    (r ℓ : ℕ) :
    genNormalizedCombinedRichClub mode H r {2} ℓ =
      genNormalizedTieredRichClub mode dmode H r 2 ℓ := by
  rw [genNormalizedCombinedRichClub_def, genNormalizedTieredRichClub_def,
    genCombinedRichClubCurve_two_eq mode dmode H ℓ]
  exact congrArg (_ / ·) (genCMExpectation_congr H r fun ω ↦
    genCombinedRichClubCurve_two_eq mode dmode (genCMSample H r ω) ℓ)

/-- Every hyperedge of `H_ht.toGeneral` has breadth `2`, so `H_ht.toGeneral.bmax ≤ 2`. -/
theorem HTHypergraph.bmax_toGeneral_le_two {V : Type*} (H_ht : HTHypergraph V) :
    H_ht.toGeneral.bmax ≤ 2 := by
  rw [GeneralDirectedHypergraph.bmax_def, Multiset.sup_le]
  intro k hk; rcases Multiset.mem_map.mp hk with ⟨e, he, rfl⟩
  rw [H_ht.isKBreadthRegular_two_toGeneral e he]

/-- For any `HTHypergraph V` with at least one hyperedge, `H_ht.toGeneral.bmax = 2`. -/
theorem HTHypergraph.bmax_toGeneral_eq_two {V : Type*} (H_ht : HTHypergraph V)
    (hne : H_ht.edges ≠ 0) : H_ht.toGeneral.bmax = 2 := by
  obtain ⟨ab, hab⟩ := Multiset.exists_mem_of_ne_zero hne
  have hmem : [ab.1, ab.2] ∈ H_ht.toGeneral.edges :=
    HTHypergraph.toGeneral_edges H_ht ▸ Multiset.mem_map_of_mem _ hab
  exact le_antisymm H_ht.bmax_toGeneral_le_two (GeneralDirectedHypergraph.length_le_bmax hmem)

/-- On any non-empty `HTHypergraph V`, the `H^{GCM}`-normalized combined curve over
`Finset.Icc 2 H_ht.toGeneral.bmax` (independent per-breadth, per-position shuffling, as opposed to
the pooled `H^{GICM}` model) coincides with `genNormalizedTieredRichClub mode dmode H_ht.toGeneral
r 2 ℓ`. -/
theorem genNormalizedCombinedRichClub_ht_bmax_eq {V : Type*} [DecidableEq V]
    (mode : SubhypergraphMode) (dmode : KDensityMode) (H_ht : HTHypergraph V)
    (hne : H_ht.edges ≠ 0) (r ℓ : ℕ) :
    genNormalizedCombinedRichClub mode H_ht.toGeneral r (Finset.Icc 2 H_ht.toGeneral.bmax) ℓ =
      genNormalizedTieredRichClub mode dmode H_ht.toGeneral r 2 ℓ := by
  rw [H_ht.bmax_toGeneral_eq_two hne, show Finset.Icc 2 2 = {2} by decide]
  exact genNormalizedCombinedRichClub_two_eq mode dmode H_ht.toGeneral r ℓ

/-- At breadth `k = 1`, the numerator `genWeightedKEdgeCount H 1` of the literal `Finset.Icc 2 k`
`k`-density formula vanishes (its index set `Finset.Icc 2 1` is empty). Together with
`genKDensityNormalizer_one_eq_zero`, the literal `k`-density formula is `0 / 0` indeterminate at
`k = 1`, motivating `genRegularKDensity H 1 := genIDensity H {1}`. -/
theorem genWeightedKEdgeCount_one_eq_zero {V : Type*} (H : GeneralDirectedHypergraph V) :
    genWeightedKEdgeCount H 1 = 0 := by
  rw [genWeightedKEdgeCount_def, show Finset.Icc 2 1 = ∅ by decide, Finset.sum_empty]

/-- At breadth `k = 1`, the denominator `genKDensityNormalizer dmode n 1` of the literal
`Finset.Icc 2 k` `k`-density formula vanishes in both `.reduced` (since `subedgeCount 1 = 0`) and
`.simple` (empty sum over `Finset.Icc 2 1`) modes. Together with
`genWeightedKEdgeCount_one_eq_zero`, this makes the literal formula `0 / 0` indeterminate at
`k = 1` and motivates `genRegularKDensity H 1 := genIDensity H {1}`. -/
theorem genKDensityNormalizer_one_eq_zero (dmode : KDensityMode) (n : ℕ) :
    genKDensityNormalizer dmode n 1 = 0 := by
  cases dmode with
  | reduced => rw [genKDensityNormalizer_reduced, subedgeCount_one, Nat.cast_zero, zero_mul]
  | simple =>
    rw [genKDensityNormalizer_simple, show Finset.Icc 2 1 = ∅ by decide, Finset.sum_empty]

/-- Direct single-breadth `k`-density `genIDensity H {k}` for `k`-breadth-regular graphs. -/
noncomputable def genRegularKDensity {V : Type*} (H : GeneralDirectedHypergraph V)
    (k : ℕ) : ℝ := genIDensity H {k}
/-- Definitional unfolding of `genRegularKDensity`. -/
theorem genRegularKDensity_def {V : Type*} (H : GeneralDirectedHypergraph V) (k : ℕ) :
    genRegularKDensity H k = genIDensity H {k} := by rfl
/-- `genRegularKDensity H k` is always non-negative. -/
theorem genRegularKDensity_nonneg {V : Type*} (H : GeneralDirectedHypergraph V) (k : ℕ) :
    0 ≤ genRegularKDensity H k := by rw [genRegularKDensity_def]; exact genIDensity_nonneg H {k}

/-- For `2 ≤ k` on a `k`-breadth-regular hypergraph, `genRegularKDensity` equals
`genReducedKDensity`. -/
theorem genRegularKDensity_eq_genReducedKDensity_of_isKBreadthRegular {V : Type*}
    {H : GeneralDirectedHypergraph V} {k : ℕ} (hreg : H.IsKBreadthRegular k) (hk : 2 ≤ k) :
    genRegularKDensity H k = genReducedKDensity H k := by
  rw [genRegularKDensity_def, genIDensity_def, Finset.sum_singleton, Finset.sum_singleton,
    genReducedKDensity_eq_of_isKBreadthRegular hreg hk]

/-- On `U : UndirectedHypergraph V`, `genRegularKDensity U.toGeneral 1` recovers Nakajima's
undirected hypergraph density `|E| / (2 ^ |V| - |V| - 1)`. -/
theorem genRegularKDensity_one_undirected {V : Type*} (U : UndirectedHypergraph V) :
    genRegularKDensity U.toGeneral 1 = (U.edges.card : ℝ) / (subedgeCount U.verts.card : ℝ) := by
  rw [genRegularKDensity_def, genIDensity_def, Finset.sum_singleton, Finset.sum_singleton]
  have hk1 : U.toGeneral.kEdges 1 = U.toGeneral.edges := by
    rw [GeneralDirectedHypergraph.kEdges_def, Multiset.filter_eq_self]
    exact U.isKBreadthRegular_one_toGeneral
  rw [hk1, UndirectedHypergraph.toGeneral_edges, Multiset.card_map, ← Finset.card_def,
    maxGenKEdges_def, UndirectedHypergraph.toGeneral_verts, maxGenKEdgesCard_one]

/-- For any non-empty `UndirectedHypergraph V`, `U.toGeneral.bmax = 1`. -/
theorem UndirectedHypergraph.bmax_toGeneral_eq_one {V : Type*} (U : UndirectedHypergraph V)
    (hne : U.edges.Nonempty) : U.toGeneral.bmax = 1 := by
  have hle : U.toGeneral.bmax ≤ 1 := by
    rw [GeneralDirectedHypergraph.bmax_def, Multiset.sup_le]
    intro k hk; rcases Multiset.mem_map.mp hk with ⟨e, he, rfl⟩
    rw [U.isKBreadthRegular_one_toGeneral e he]
  obtain ⟨s, hs⟩ := hne
  have hmem : [s] ∈ U.toGeneral.edges := by
    rw [UndirectedHypergraph.toGeneral_edges]
    exact Multiset.mem_map_of_mem _ (Finset.mem_val.mpr hs)
  exact le_antisymm hle (GeneralDirectedHypergraph.length_le_bmax hmem)

/-! ### 5. Pooled general `I`-combined configuration model `H^{GICM}` -/

section PooledGenICM
variable {V : Type*}

/-- Multiset of hyperedges of `H` whose breadth belongs to `I`. -/
def genICombinedEdges (H : GeneralDirectedHypergraph V) (I : Finset ℕ) :
    Multiset (List (Finset V)) := H.edges.filter fun e ↦ e.length ∈ I
/-- Definitional unfolding of `genICombinedEdges`. -/
theorem genICombinedEdges_def (H : GeneralDirectedHypergraph V) (I : Finset ℕ) :
    genICombinedEdges H I = H.edges.filter fun e ↦ e.length ∈ I := by rfl
/-- Membership characterization for `genICombinedEdges`. -/
@[simp] theorem mem_genICombinedEdges {H : GeneralDirectedHypergraph V} {I : Finset ℕ}
    {e : List (Finset V)} : e ∈ genICombinedEdges H I ↔ e ∈ H.edges ∧ e.length ∈ I := by
  rw [genICombinedEdges_def, Multiset.mem_filter]

/-- Pooled vertex multiset across all parts of every hyperedge in `genICombinedEdges H I`. -/
def genICombinedPool (H : GeneralDirectedHypergraph V) (I : Finset ℕ) : Multiset V :=
  ((genICombinedEdges H I).map fun e ↦ (e.map Finset.val).sum).sum
/-- Definitional unfolding of `genICombinedPool`. -/
theorem genICombinedPool_def (H : GeneralDirectedHypergraph V) (I : Finset ℕ) :
    genICombinedPool H I = ((genICombinedEdges H I).map fun e ↦ (e.map Finset.val).sum).sum := by
  rfl

/-- Permutation sample space for the pooled `I`-combined general configuration model `H^{GICM}`. -/
abbrev GenICMShuffleSpace (H : GeneralDirectedHypergraph V) (I : Finset ℕ) : Type :=
  Equiv.Perm (Fin (genICombinedPool H I).card)

/-- Canonical list ordering of `genICombinedEdges H I`. -/
noncomputable def genICombinedEdgeList (H : GeneralDirectedHypergraph V) (I : Finset ℕ) :
    List (List (Finset V)) := (genICombinedEdges H I).toList
/-- Definitional unfolding of `genICombinedEdgeList`. -/
theorem genICombinedEdgeList_def (H : GeneralDirectedHypergraph V) (I : Finset ℕ) :
    genICombinedEdgeList H I = (genICombinedEdges H I).toList := by rfl
/-- Multiset coercion of `genICombinedEdgeList H I` equals `genICombinedEdges H I`. -/
@[simp] theorem coe_genICombinedEdgeList (H : GeneralDirectedHypergraph V) (I : Finset ℕ) :
    ((genICombinedEdgeList H I : List (List (Finset V))) : Multiset (List (Finset V))) =
      genICombinedEdges H I := by rw [genICombinedEdgeList_def]; exact Multiset.coe_toList _
/-- Length of `genICombinedEdgeList H I` equals `(genICombinedEdges H I).card`. -/
@[simp, grind =] theorem length_genICombinedEdgeList (H : GeneralDirectedHypergraph V)
    (I : Finset ℕ) : (genICombinedEdgeList H I).length = (genICombinedEdges H I).card := by
  rw [genICombinedEdgeList_def]; exact Multiset.length_toList _

/-- Canonical flat vertex list representing `genICombinedPool H I`. -/
noncomputable def genICombinedFlatList (H : GeneralDirectedHypergraph V) (I : Finset ℕ) : List V :=
  (genICombinedEdgeList H I).flatMap fun e ↦ e.flatMap Finset.toList
/-- Definitional unfolding of `genICombinedFlatList`. -/
theorem genICombinedFlatList_def (H : GeneralDirectedHypergraph V) (I : Finset ℕ) :
    genICombinedFlatList H I =
      (genICombinedEdgeList H I).flatMap fun e ↦ e.flatMap Finset.toList := by rfl
/-- As a multiset, `genICombinedFlatList H I` equals `genICombinedPool H I`. -/
@[simp] theorem coe_genICombinedFlatList (H : GeneralDirectedHypergraph V) (I : Finset ℕ) :
    ((genICombinedFlatList H I : List V) : Multiset V) = genICombinedPool H I := by
  have hps : ∀ ps : List (Finset V),
      ((ps.flatMap Finset.toList : List V) : Multiset V) = (ps.map Finset.val).sum := fun ps ↦ by
    induction ps with | nil => simp | cons _ _ ih => simp [← Multiset.coe_add, ih]
  have haux : ∀ es : List (List (Finset V)),
      ((es.flatMap fun e ↦ e.flatMap Finset.toList : List V) : Multiset V) =
        (((es : Multiset (List (Finset V))).map fun e : List (Finset V) ↦
          (e.map Finset.val).sum)).sum := fun es ↦ by
    induction es with | nil => simp | cons _ _ ih => simp [← Multiset.coe_add, hps, ih]
  rw [genICombinedFlatList_def, haux, coe_genICombinedEdgeList, genICombinedPool_def]
/-- Length of `genICombinedFlatList H I` equals `(genICombinedPool H I).card`. -/
@[simp, grind =] theorem length_genICombinedFlatList (H : GeneralDirectedHypergraph V)
    (I : Finset ℕ) : (genICombinedFlatList H I).length = (genICombinedPool H I).card := by
  rw [← Multiset.coe_card, coe_genICombinedFlatList]

/-- Sequentially slices `xs : List V` into nested rows matching `shape : List (List ℕ)`. -/
def genSplitNestedSlices : List (List ℕ) → List V → List (List (List V))
  | [], _ => []
  | s :: ss, xs => genSplitSlices s xs :: genSplitNestedSlices ss (xs.drop s.sum)
/-- `genSplitNestedSlices` on an empty shape list is empty. -/
@[simp, grind =] theorem genSplitNestedSlices_nil (xs : List V) :
    genSplitNestedSlices [] xs = [] := by rfl
/-- Stepwise recursion for `genSplitNestedSlices` on `s :: ss`. -/
@[simp, grind =] theorem genSplitNestedSlices_cons (s : List ℕ) (ss : List (List ℕ)) (xs : List V) :
    genSplitNestedSlices (s :: ss) xs =
      genSplitSlices s xs :: genSplitNestedSlices ss (xs.drop s.sum) := by rfl
/-- Number of rows produced by `genSplitNestedSlices shape xs` equals `shape.length`. -/
@[simp, grind =] theorem length_genSplitNestedSlices (shape : List (List ℕ)) (xs : List V) :
    (genSplitNestedSlices shape xs).length = shape.length := by
  induction shape generalizing xs with | nil => simp | cons _ _ ih => simp [ih]

/-- When `(shape.map List.sum).sum ≤ xs.length`, the part lengths match `shape`. -/
theorem map_map_length_genSplitNestedSlices {shape : List (List ℕ)} {xs : List V}
    (hlen : (shape.map List.sum).sum ≤ xs.length) :
    (genSplitNestedSlices shape xs).map (·.map List.length) = shape := by
  induction shape generalizing xs with
  | nil => simp
  | cons s ss ih =>
    simp only [List.map_cons, List.sum_cons] at hlen
    simp only [genSplitNestedSlices_cons, List.map_cons]
    rw [map_length_genSplitSlices (by omega), ih (by simp; omega)]

/-- Doubly flattening `genSplitNestedSlices shape xs` recovers `xs` when
`xs.length ≤ (shape.map List.sum).sum`. -/
theorem flatten_flatten_genSplitNestedSlices {shape : List (List ℕ)} {xs : List V}
    (hlen : xs.length ≤ (shape.map List.sum).sum) :
    (genSplitNestedSlices shape xs).flatten.flatten = xs := by
  have htake : ∀ (s : List ℕ) (ys : List V), (genSplitSlices s ys).flatten = ys.take s.sum := by
    intro s; induction s with
    | nil => simp
    | cons _ _ ih =>
      intro ys; simp only [genSplitSlices_cons, List.flatten_cons, List.sum_cons, ih, List.take_add]
  induction shape generalizing xs with
  | nil => simp only [List.map_nil, List.sum_nil, Nat.le_zero] at hlen
           simp [List.length_eq_zero_iff.mp hlen]
  | cons _ _ ih =>
    simp only [List.map_cons, List.sum_cons] at hlen
    simp only [genSplitNestedSlices_cons, List.flatten_cons, List.flatten_append, htake]
    rw [ih (by simp; omega), List.take_append_drop]

private lemma sum_shape_genICombinedEdgeList (H : GeneralDirectedHypergraph V) (I : Finset ℕ) :
    (((genICombinedEdgeList H I).map (·.map Finset.card)).map List.sum).sum =
      (genICombinedPool H I).card := by
  have hcard : ∀ e : List (Finset V), (e.map Finset.card).sum = (e.map Finset.val).sum.card :=
    fun e ↦ by induction e with | nil => simp | cons _ _ ih => simp [ih]
  have haux : ∀ es : List (List (Finset V)),
      ((es.map (·.map Finset.card)).map List.sum).sum =
        (((es : Multiset (List (Finset V))).map fun e : List (Finset V) ↦
          (e.map Finset.val).sum).sum).card := fun es ↦ by
    induction es with
    | nil => simp
    | cons _ _ ih =>
      simp only [List.map_cons, List.sum_cons, ← Multiset.cons_coe, Multiset.map_cons,
        Multiset.sum_cons, Multiset.card_add, hcard, ih]
  rw [haux, coe_genICombinedEdgeList, genICombinedPool_def]

/-- Raw candidate rows of `H^{GICM}`, permuting `genICombinedFlatList H I` by `π` and slicing to
match the part-size shapes of `genICombinedEdgeList H I`. -/
noncomputable def genICombinedRawRows (H : GeneralDirectedHypergraph V) (I : Finset ℕ)
    (π : GenICMShuffleSpace H I) : List (List (List V)) :=
  genSplitNestedSlices ((genICombinedEdgeList H I).map (·.map Finset.card))
    (permuteListOfLength (genICombinedFlatList H I) (length_genICombinedFlatList H I) π)
/-- Definitional unfolding of `genICombinedRawRows`. -/
theorem genICombinedRawRows_def (H : GeneralDirectedHypergraph V) (I : Finset ℕ)
    (π : GenICMShuffleSpace H I) :
    genICombinedRawRows H I π = genSplitNestedSlices
      ((genICombinedEdgeList H I).map (·.map Finset.card))
      (permuteListOfLength (genICombinedFlatList H I) (length_genICombinedFlatList H I) π) := by
  rfl
/-- Row count of `genICombinedRawRows H I π` equals `(genICombinedEdges H I).card`. -/
@[simp, grind =] theorem length_genICombinedRawRows (H : GeneralDirectedHypergraph V)
    (I : Finset ℕ) (π : GenICMShuffleSpace H I) :
    (genICombinedRawRows H I π).length = (genICombinedEdges H I).card := by
  simp [genICombinedRawRows_def]
/-- Nested part lengths of `genICombinedRawRows H I π` match `genICombinedEdgeList H I`. -/
theorem map_map_length_genICombinedRawRows (H : GeneralDirectedHypergraph V) (I : Finset ℕ)
    (π : GenICMShuffleSpace H I) :
    (genICombinedRawRows H I π).map (·.map List.length) =
      (genICombinedEdgeList H I).map (·.map Finset.card) := by
  rw [genICombinedRawRows_def]
  exact map_map_length_genSplitNestedSlices
    (by rw [length_permuteListOfLength, sum_shape_genICombinedEdgeList])
/-- Doubly flattening `genICombinedRawRows H I π` preserves `genICombinedPool H I`. -/
theorem coe_flatten_flatten_genICombinedRawRows (H : GeneralDirectedHypergraph V) (I : Finset ℕ)
    (π : GenICMShuffleSpace H I) :
    (((genICombinedRawRows H I π).flatten.flatten : List V) : Multiset V) =
      genICombinedPool H I := by
  rw [genICombinedRawRows_def, flatten_flatten_genSplitNestedSlices
      (by rw [length_permuteListOfLength, sum_shape_genICombinedEdgeList]),
    coe_permuteListOfLength, coe_genICombinedFlatList]

private lemma valid_genICombined_edge [DecidableEq V] {H : GeneralDirectedHypergraph V}
    {I : Finset ℕ} {π : GenICMShuffleSpace H I} {e : List (Finset V)}
    (he : e ∈ nonDegenerateGenRows (genICombinedRawRows H I π)) :
    1 ≤ e.length ∧ (∀ p ∈ e, p.Nonempty) ∧ (∀ p ∈ e, p ⊆ H.verts) ∧ 2 ≤ edgeSize e := by
  rw [nonDegenerateGenRows_def, List.mem_map] at he; rcases he with ⟨idx, hidx, rfl⟩
  rw [List.mem_filter, Bool.not_eq_true', isDegenerateGenRow_eq_false_iff] at hidx
  let rawRows := genICombinedRawRows H I π
  have hidx_orig : idx.1 < (genICombinedEdgeList H I).length := by simpa [rawRows] using idx.2
  set eOrig := (genICombinedEdgeList H I)[idx.1]'hidx_orig
  have horig_mem : eOrig ∈ H.edges := (mem_genICombinedEdges.mp (Multiset.mem_toList.mp (by
    rw [← genICombinedEdgeList_def H I]; exact List.getElem_mem hidx_orig))).1
  have hshape_row : rawRows[idx.1].map List.length = eOrig.map Finset.card := by
    simpa [rawRows, List.getElem?_eq_getElem idx.2, List.getElem?_eq_getElem hidx_orig, eOrig]
      using congrArg (·[idx.1]?) (map_map_length_genICombinedRawRows H I π)
  have hcard_eq : (rawRows[idx.1].map List.toFinset).map Finset.card = eOrig.map Finset.card := by
    rw [← hshape_row, List.map_map]
    exact List.map_congr_left fun p hp ↦ List.toFinset_card_of_nodup (hidx.2.1 p hp)
  have hlen_row : (rawRows[idx.1].map List.toFinset).length = eOrig.length := by
    simpa using congrArg List.length hcard_eq
  have hsize_row : edgeSize (rawRows[idx.1].map List.toFinset) = edgeSize eOrig := by
    rw [edgeSize_def, edgeSize_def, hcard_eq]
  refine ⟨hlen_row ▸ H.one_le_breadth eOrig horig_mem, fun p hp ↦ ?_, fun p hp v hvp ↦ ?_,
    hsize_row ▸ H.two_le_size eOrig horig_mem⟩
  · rcases List.mem_iff_getElem.mp hp with ⟨j, hj, rfl⟩
    have hj_orig : j < eOrig.length := hlen_row ▸ hj
    have hc : ((rawRows[idx.1].map List.toFinset)[j]'hj).card = (eOrig[j]'hj_orig).card := by
      simpa [rawRows, List.getElem?_eq_getElem (by simpa using hj),
        List.getElem?_eq_getElem (by simpa using hj_orig)] using congrArg (·[j]?) hcard_eq
    rw [← Finset.card_pos, hc]
    exact (H.parts_nonempty eOrig horig_mem _ (List.getElem_mem hj_orig)).card_pos
  · rcases List.mem_map.mp hp with ⟨rawPart, hpart, rfl⟩
    have hv : v ∈ genICombinedFlatList H I := Multiset.mem_coe.mp <| by
      rw [coe_genICombinedFlatList, ← coe_flatten_flatten_genICombinedRawRows H I π]
      exact Multiset.mem_coe.mpr (List.mem_flatten.mpr ⟨rawPart, List.mem_flatten.mpr
        ⟨rawRows[idx.1], List.getElem_mem idx.2, hpart⟩, List.mem_toFinset.mp hvp⟩)
    rw [genICombinedFlatList_def, List.mem_flatMap] at hv
    obtain ⟨e₂, he₂, hve₂⟩ := hv; obtain ⟨q, hq, hvq⟩ := List.mem_flatMap.mp hve₂
    exact H.parts_subset_verts e₂ (mem_genICombinedEdges.mp
      (Multiset.mem_toList.mp (genICombinedEdgeList_def H I ▸ he₂))).1 q hq
      (Finset.mem_toList.mp hvq)

/-- Simple pooled `I`-combined general configuration model `H^{GICM}` keeping non-degenerate rows
of `genICombinedRawRows H I π`. -/
noncomputable def toGenICombinedConfigurationModel [DecidableEq V]
    (H : GeneralDirectedHypergraph V) (I : Finset ℕ) (π : GenICMShuffleSpace H I) :
    GeneralDirectedHypergraph V where
  verts := H.verts
  edges := (nonDegenerateGenRows (genICombinedRawRows H I π) : Multiset (List (Finset V)))
  one_le_breadth _ he := (valid_genICombined_edge (Multiset.mem_coe.mp he)).1
  parts_nonempty _ he := (valid_genICombined_edge (Multiset.mem_coe.mp he)).2.1
  parts_subset_verts _ he := (valid_genICombined_edge (Multiset.mem_coe.mp he)).2.2.1
  two_le_size _ he := (valid_genICombined_edge (Multiset.mem_coe.mp he)).2.2.2
/-- Vertex set of `toGenICombinedConfigurationModel H I π` equals `H.verts`. -/
@[simp, grind =] theorem toGenICombinedConfigurationModel_verts [DecidableEq V]
    (H : GeneralDirectedHypergraph V) (I : Finset ℕ) (π : GenICMShuffleSpace H I) :
    (toGenICombinedConfigurationModel H I π).verts = H.verts := by rfl
/-- Hyperedge multiset of `toGenICombinedConfigurationModel H I π`. -/
@[simp] theorem toGenICombinedConfigurationModel_edges [DecidableEq V]
    (H : GeneralDirectedHypergraph V) (I : Finset ℕ) (π : GenICMShuffleSpace H I) :
    (toGenICombinedConfigurationModel H I π).edges =
      (nonDegenerateGenRows (genICombinedRawRows H I π) : Multiset (List (Finset V))) := by rfl
/-- Every sample `toGenICombinedConfigurationModel H I π` is a simple general hypergraph. -/
theorem isSimple_toGenICombinedConfigurationModel [DecidableEq V]
    (H : GeneralDirectedHypergraph V) (I : Finset ℕ) (π : GenICMShuffleSpace H I) :
    (toGenICombinedConfigurationModel H I π).IsSimple := by
  rw [GeneralDirectedHypergraph.isSimple_def, toGenICombinedConfigurationModel_edges]
  exact ⟨Multiset.coe_nodup.mpr (nodup_nonDegenerateGenRows _),
    fun _ he ↦ isPartDisjoint_of_mem_nonDegenerateGenRows (Multiset.mem_coe.mp he)⟩

/-- Uniform finite expectation over `π : GenICMShuffleSpace H I` on `H^{GICM}`. -/
noncomputable def genICMExpectation [DecidableEq V] (H : GeneralDirectedHypergraph V)
    (I : Finset ℕ) (f : GeneralDirectedHypergraph V → ℝ) : ℝ :=
  (Fintype.card (GenICMShuffleSpace H I) : ℝ)⁻¹ *
    ∑ π : GenICMShuffleSpace H I, f (toGenICombinedConfigurationModel H I π)
/-- Definitional unfolding of `genICMExpectation`. -/
theorem genICMExpectation_def [DecidableEq V] (H : GeneralDirectedHypergraph V) (I : Finset ℕ)
    (f : GeneralDirectedHypergraph V → ℝ) :
    genICMExpectation H I f = (Fintype.card (GenICMShuffleSpace H I) : ℝ)⁻¹ *
      ∑ π : GenICMShuffleSpace H I, f (toGenICombinedConfigurationModel H I π) := by rfl
/-- `genICMExpectation H I f` is non-negative whenever `f` is non-negative everywhere. -/
theorem genICMExpectation_nonneg [DecidableEq V] {H : GeneralDirectedHypergraph V} {I : Finset ℕ}
    {f : GeneralDirectedHypergraph V → ℝ} (hf : ∀ H', 0 ≤ f H') :
    0 ≤ genICMExpectation H I f := by
  rw [genICMExpectation_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ hf _)

/-- Pooled normalized combined `I`-hyper-rich club curve
`ρ^I(ℓ) = δ^I(H^I_ℓ) / E[δ^I((H^{GICM})^I_ℓ)]` under `H^{GICM}` (contrasting with
`genNormalizedCombinedRichClub`, which normalizes by `H^{GCM}`). -/
noncomputable def genPooledNormalizedCombinedRichClub [DecidableEq V] (mode : SubhypergraphMode)
    (H : GeneralDirectedHypergraph V) (I : Finset ℕ) (ℓ : ℕ) : ℝ :=
  genCombinedRichClubCurve mode H I ℓ /
    genICMExpectation H I (fun H_icm ↦ genCombinedRichClubCurve mode H_icm I ℓ)
/-- Definitional unfolding of `genPooledNormalizedCombinedRichClub`. -/
theorem genPooledNormalizedCombinedRichClub_def [DecidableEq V] (mode : SubhypergraphMode)
    (H : GeneralDirectedHypergraph V) (I : Finset ℕ) (ℓ : ℕ) :
    genPooledNormalizedCombinedRichClub mode H I ℓ = genCombinedRichClubCurve mode H I ℓ /
      genICMExpectation H I (fun H_icm ↦ genCombinedRichClubCurve mode H_icm I ℓ) := by rfl
/-- `genPooledNormalizedCombinedRichClub` is always non-negative. -/
theorem genPooledNormalizedCombinedRichClub_nonneg [DecidableEq V] (mode : SubhypergraphMode)
    (H : GeneralDirectedHypergraph V) (I : Finset ℕ) (ℓ : ℕ) :
    0 ≤ genPooledNormalizedCombinedRichClub mode H I ℓ := by
  rw [genPooledNormalizedCombinedRichClub_def]
  exact div_nonneg (genCombinedRichClubCurve_nonneg mode H I ℓ)
    (genICMExpectation_nonneg fun _ ↦ genCombinedRichClubCurve_nonneg mode _ I ℓ)

/-- On any `TOHypergraph V` embedded via `TOHypergraph.toGeneral`, `genICombinedPool H.toGeneral I`
coincides with the TO-hypergraph pool `iCombinedPool H I`. -/
theorem genICombinedPool_toGeneral (H : TOHypergraph V) (I : Finset ℕ) :
    genICombinedPool H.toGeneral I = iCombinedPool H I := by
  have hsing : ∀ e : List V, ((e.map fun v ↦ ({v} : Finset V)).map Finset.val).sum =
      (e : Multiset V) := fun e ↦ by
    induction e with
    | nil => simp
    | cons _ _ ih => simp only [List.map_cons, List.sum_cons, Finset.singleton_val, ih]; rfl
  have hsum : ∀ s : Multiset (List V),
      ∑ i ∈ I, ((s.filter fun e ↦ e.length = i).map fun e : List V ↦ (e : Multiset V)).sum =
        ((s.filter fun e ↦ e.length ∈ I).map fun e : List V ↦ (e : Multiset V)).sum := fun s ↦ by
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons e s ih =>
      simp only [Multiset.filter_cons, Multiset.map_add, Multiset.sum_add, Finset.sum_add_distrib,
        ih]; congr 1
      have hterm : ∀ i, (((if e.length = i then ({e} : Multiset (List V)) else 0).map
          fun l : List V ↦ (l : Multiset V)).sum) = if e.length = i then (e : Multiset V) else 0 :=
        fun i ↦ by split_ifs <;> simp
      simp_rw [hterm, Finset.sum_ite_eq]; split_ifs <;> simp
  rw [genICombinedPool_def, genICombinedEdges_def, TOHypergraph.toGeneral_edges,
    Multiset.filter_map, Multiset.map_map,
    (funext hsing : ((fun e : List (Finset V) ↦ (e.map Finset.val).sum) ∘
      fun e : List V ↦ e.map fun v ↦ ({v} : Finset V)) = fun e : List V ↦ (e : Multiset V)),
    Multiset.filter_congr (fun e _ ↦ by simp : ∀ e ∈ H.edges,
      (((fun e : List (Finset V) ↦ e.length ∈ I) ∘ fun e : List V ↦
        e.map fun v ↦ ({v} : Finset V)) e ↔ e.length ∈ I)), ← hsum H.edges]; rfl

/-- On any `UndirectedHypergraph V`, `genICombinedPool U.toGeneral {1}` coincides with the
single-part `H^{GCM}` vertex pool
`genPartPool (genKEdgeRows U.toGeneral 1) 1 (genKEdgeRows_length U.toGeneral 1) 0`. -/
theorem genICombinedRawRows_undirected_preserves_pool (U : UndirectedHypergraph V) :
    genICombinedPool U.toGeneral {1} =
      genPartPool (genKEdgeRows U.toGeneral 1) 1 (genKEdgeRows_length U.toGeneral 1) 0 := by
  have h1 : ∀ (rows : List (List (Finset V))) (hreg : ∀ e ∈ rows, e.length = 1),
      genPartPool rows 1 hreg 0 =
        (((rows : Multiset (List (Finset V))).map fun e ↦ (e.map Finset.val).sum)).sum := by
    intro rows; induction rows with
    | nil => intro _; simp [genPartPool_def]
    | cons e rs ih =>
      intro hreg; match e, hreg e List.mem_cons_self with
      | [p], _ =>
        rw [genPartPool_def, genPartTuple_cons]
        simpa [genPartPool_def] using congrArg (p.val + ·)
          (ih fun r hr ↦ hreg r (List.mem_cons_of_mem [p] hr))
  rw [h1, coe_genKEdgeRows, genICombinedPool_def, genICombinedEdges_def,
    GeneralDirectedHypergraph.kEdges_def]; simp

/-- Concrete witness on a simple `2`-edge breadth-`2` `HTHypergraph (Fin 3)` (`({0}, {1})` and
`({1}, {2})`) with an explicit `π : GenICMShuffleSpace H_ht.toGeneral {2}` whose `H^{GICM}` sample
has no degenerate rows and preserves `kDegree 2` and `iDegree {2}` while altering `posDegree 2 1 0`
(separating pooled `H^{GICM}` from `H^{GCM}` on breadth-`2` HT-hypergraphs). -/
theorem exists_ht_genICombined_not_preserving_posDegree :
    ∃ (H_ht : HTHypergraph (Fin 3)) (π : GenICMShuffleSpace H_ht.toGeneral {2}),
      H_ht.IsSimple ∧
        (∀ idx : Fin (genICombinedRawRows H_ht.toGeneral {2} π).length,
          isDegenerateGenRow (genICombinedRawRows H_ht.toGeneral {2} π) idx = false) ∧
        (∀ v : Fin 3, (toGenICombinedConfigurationModel H_ht.toGeneral {2} π).kDegree 2 v =
          H_ht.toGeneral.kDegree 2 v) ∧
        (∀ v : Fin 3, (toGenICombinedConfigurationModel H_ht.toGeneral {2} π).iDegree {2} v =
          H_ht.toGeneral.iDegree {2} v) ∧
        (toGenICombinedConfigurationModel H_ht.toGeneral {2} π).posDegree 2 1 0 ≠
          H_ht.toGeneral.posDegree 2 1 0 := by
  let H_ht : HTHypergraph (Fin 3) :=
    { verts := Finset.univ
      edges := ([({0}, {1}), ({1}, {2})] : List (Finset (Fin 3) × Finset (Fin 3)))
      head_nonempty := by decide, tail_nonempty := by decide
      head_subset := fun _ _ v _ ↦ Finset.mem_univ v
      tail_subset := fun _ _ v _ ↦ Finset.mem_univ v, disjoint := by decide }
  have hsimple : H_ht.IsSimple := by rw [HTHypergraph.isSimple_def]; decide
  have hedges : genICombinedEdges H_ht.toGeneral {2} =
      ([[{0}, {1}], [{1}, {2}]] : List (List (Finset (Fin 3)))) := by
    rw [genICombinedEdges_def, HTHypergraph.toGeneral_edges]; decide
  have hcard : (genICombinedPool H_ht.toGeneral {2}).card = 4 := by
    rw [genICombinedPool_def, hedges]; decide
  have hperm : (genICombinedEdgeList H_ht.toGeneral {2}).Perm [[{0}, {1}], [{1}, {2}]] :=
    Multiset.coe_eq_coe.mp ((coe_genICombinedEdgeList H_ht.toGeneral {2}).trans hedges)
  have hcases : genICombinedEdgeList H_ht.toGeneral {2} = [[{0}, {1}], [{1}, {2}]] ∨
      genICombinedEdgeList H_ht.toGeneral {2} = [[{1}, {2}], [{0}, {1}]] := by
    match hL : genICombinedEdgeList H_ht.toGeneral {2}, hperm.length_eq with
    | [x, y], _ =>
      rw [hL] at hperm
      rcases (by simpa using hperm.subset List.mem_cons_self :
          x = [{0}, {1}] ∨ x = [{1}, {2}]) with rfl | rfl
      · rw [List.mem_singleton.mp (hperm.cons_inv.subset List.mem_cons_self)]; exact Or.inl rfl
      · rw [List.mem_singleton.mp ((hperm.trans (List.Perm.swap _ _ [])).cons_inv.subset
          List.mem_cons_self)]; exact Or.inr rfl
  have hcast : ∀ {xs ys : List (Fin 3)} {n : ℕ} (hxy : xs = ys) (hn : xs.length = n)
      (hnm : n = 4) (hm : ys.length = 4) (σ : Equiv.Perm (Fin 4)),
      permuteListOfLength xs hn (Equiv.permCongr (finCongr hnm.symm) σ) =
        permuteListOfLength ys hm σ := by
    rintro _ ys _ rfl _ rfl _ σ; simp [permuteListOfLength_def]
  have hdeg : ∀ H_icm : GeneralDirectedHypergraph (Fin 3),
      H_icm.edges = ([[{1}, {0}], [{1}, {2}]] : List (List (Finset (Fin 3)))) →
      (∀ v : Fin 3, H_icm.kDegree 2 v = H_ht.toGeneral.kDegree 2 v) ∧
        (∀ v : Fin 3, H_icm.iDegree {2} v = H_ht.toGeneral.iDegree {2} v) ∧
        H_icm.posDegree 2 1 0 ≠ H_ht.toGeneral.posDegree 2 1 0 := fun H_icm heq ↦ by
    have hk : ∀ v : Fin 3, H_icm.kDegree 2 v = H_ht.toGeneral.kDegree 2 v := fun v ↦ by
      rw [GeneralDirectedHypergraph.kDegree_def, GeneralDirectedHypergraph.kDegree_def,
        GeneralDirectedHypergraph.kEdges_def, GeneralDirectedHypergraph.kEdges_def, heq,
        HTHypergraph.toGeneral_edges]; fin_cases v <;> decide
    refine ⟨hk, fun v ↦ by rw [GeneralDirectedHypergraph.iDegree_def,
      GeneralDirectedHypergraph.iDegree_def, Finset.sum_singleton,
      Finset.sum_singleton]; exact hk v,
      by rw [GeneralDirectedHypergraph.posDegree_def, GeneralDirectedHypergraph.posDegree_def,
        GeneralDirectedHypergraph.kEdges_def, GeneralDirectedHypergraph.kEdges_def, heq,
        HTHypergraph.toGeneral_edges]; decide⟩
  have hno_eq : ∀ {rs target : List (List (List (Fin 3)))}, rs = target →
      (∀ idx : Fin target.length, isDegenerateGenRow target idx = false) →
      ∀ idx : Fin rs.length, isDegenerateGenRow rs idx = false := by
    rintro _ _ rfl h idx; exact h idx
  rcases hcases with hlist | hlist
  · let π : GenICMShuffleSpace H_ht.toGeneral {2} :=
      Equiv.permCongr (finCongr hcard.symm) (Equiv.swap (0 : Fin 4) (1 : Fin 4))
    have hraw : genICombinedRawRows H_ht.toGeneral {2} π = [[[1], [0]], [[1], [2]]] := by
      rw [genICombinedRawRows_def, hlist, hcast (by simp [genICombinedFlatList_def, hlist] :
        genICombinedFlatList H_ht.toGeneral {2} = [0, 1, 1, 2])
        (length_genICombinedFlatList _ _) hcard rfl, permuteListOfLength_def]
      simp only [List.map_cons, List.map_nil, Finset.card_singleton, genSplitNestedSlices_cons,
        genSplitNestedSlices_nil, genSplitSlices_cons, genSplitSlices_nil]; decide
    have hno := hno_eq hraw fun idx ↦ by
      rw [isDegenerateGenRow_eq_false_iff, isPartDisjoint_def]; fin_cases idx <;> decide
    exact ⟨H_ht, π, hsimple, hno, hdeg _ (by
      rw [toGenICombinedConfigurationModel_edges, nonDegenerateGenRows_eq_map_of_forall_false hno,
        hraw]; decide)⟩
  · let π : GenICMShuffleSpace H_ht.toGeneral {2} :=
      Equiv.permCongr (finCongr hcard.symm) (Equiv.swap (2 : Fin 4) (3 : Fin 4))
    have hraw : genICombinedRawRows H_ht.toGeneral {2} π = [[[1], [2]], [[1], [0]]] := by
      rw [genICombinedRawRows_def, hlist, hcast (by simp [genICombinedFlatList_def, hlist] :
        genICombinedFlatList H_ht.toGeneral {2} = [1, 2, 0, 1])
        (length_genICombinedFlatList _ _) hcard rfl, permuteListOfLength_def]
      simp only [List.map_cons, List.map_nil, Finset.card_singleton, genSplitNestedSlices_cons,
        genSplitNestedSlices_nil, genSplitSlices_cons, genSplitSlices_nil]; decide
    have hno := hno_eq hraw fun idx ↦ by
      rw [isDegenerateGenRow_eq_false_iff, isPartDisjoint_def]; fin_cases idx <;> decide
    exact ⟨H_ht, π, hsimple, hno, hdeg _ (by
      rw [toGenICombinedConfigurationModel_edges, nonDegenerateGenRows_eq_map_of_forall_false hno,
        hraw, show ([[[1], [2]], [[1], [0]]] : List (List (List (Fin 3)))).map
          (·.map List.toFinset) = [[{1}, {2}], [{1}, {0}]] by decide]
      exact Multiset.coe_eq_coe.mpr (List.Perm.swap _ _ []))⟩

end PooledGenICM

end Papers.arxiv_2609_01624
