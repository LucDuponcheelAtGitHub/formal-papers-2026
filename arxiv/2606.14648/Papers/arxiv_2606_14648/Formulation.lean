module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Chumpitaz-Flores, My Duong, Juan S.
   Borrero, Kaixun Hua, "Which Directions Matter? Sparse Design for Affine Robust Optimization",
   arXiv:2606.14648 (v1), https://arxiv.org/abs/2606.14648v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Max
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.ContinuousOn

import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Order.Compact

/-!
# Problem Setup, Support Representation, and Performance Gap (`arXiv:2606.14648v1`)

Lean 4 formalization under standard Lean axioms of Section 2, Section 4.1 (support coverage
functional), Appendices D.1–D.2, and Appendix H.4 of Pedro
Chumpitaz-Flores, My Duong, Juan S. Borrero, and Kaixun Hua, *Which Directions Matter? Sparse
Design for Affine Robust Optimization* (`arXiv:2606.14648v1`, <https://arxiv.org/abs/2606.14648v1>).

## Main declarations

- **Atomic sets**: `Papers.arxiv_2606_14648.augAtom`, `Papers.arxiv_2606_14648.augSet`,
  `Papers.arxiv_2606_14648.atomicSet`, `Papers.arxiv_2606_14648.convex_atomicSet`,
  `Papers.arxiv_2606_14648.atomicSet_eq_smul_convexHull`,
  `Papers.arxiv_2606_14648.isCompact_atomicSet`.
- **Support, coverage, and robust objectives**: `Papers.arxiv_2606_14648.dirSupport`,
  `Papers.arxiv_2606_14648.isGreatest_inner_atomicSet`,
  `Papers.arxiv_2606_14648.sSup_inner_atomicSet_eq`,
  `Papers.arxiv_2606_14648.supportCoverage`, `Papers.arxiv_2606_14648.monotone_supportCoverage`,
  `Papers.arxiv_2606_14648.AffineRobustProblem`, `Papers.arxiv_2606_14648.robustObjFun`,
  `Papers.arxiv_2606_14648.robustObj`, `Papers.arxiv_2606_14648.robustObj_eq_sSup_affine`,
  `Papers.arxiv_2606_14648.exists_isMinOn_robustObj`,
  `Papers.arxiv_2606_14648.convexOn_robustObjFun`, `Papers.arxiv_2606_14648.convexOn_robustObj`,
  `Papers.arxiv_2606_14648.exists_min_subsetDesign`.
- **Gap bounds, certified accuracy, and witness**: `Papers.arxiv_2606_14648.alignDeficit`,
  `Papers.arxiv_2606_14648.robustObj_univ_sub_eq`,
  `Papers.arxiv_2606_14648.optGap_le_of_isMinOn`,
  `Papers.arxiv_2606_14648.optVal_eq_of_alignDeficit_eq_zero`,
  `Papers.arxiv_2606_14648.isMinOn_univ_of_isMinOn_of_alignDeficit_eq_zero`,
  `Papers.arxiv_2606_14648.classifierPenalty`, `Papers.arxiv_2606_14648.certifiedAccuracy`,
  `Papers.arxiv_2606_14648.certifiedAccuracy_anti`,
  `Papers.arxiv_2606_14648.pos_margin_add_of_mem_atomicSet`,
  `Papers.arxiv_2606_14648.exists_fin_two_affineRobust_witness`.

## Source correspondence

`arXiv:2606.14648v1`: Section 2.1 (`content/1_Method.tex`, Equations (1)–(2)), Section 2.2
(Assumption 2.1, Equations (3)–(4), Remark 2.2), Section 2.3 (Proposition 2.3, Equations (5)–(6),
Corollary 2.4) and Appendices D.1–D.2 (`content/0_appendix_theo_1.tex`), Section 4.1
(Equation (9)), and Appendix H.4 (`content/0_appendix_exp.tex`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Finset
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2606_14648

/-! ### Augmented Dictionaries and Atomic Uncertainty Sets -/

section AtomicSets

/-- Augmented dictionary atom mapping `none` to the null atom `0` and `some i` to `d i`. -/
@[expose] def augAtom {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p)) :
    Option (Fin N) → EuclideanSpace ℝ (Fin p)
  | none => 0
  | some i => d i
lemma augAtom_def {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p)) (k : Option (Fin N)) :
    augAtom d k = match k with | none => 0 | some i => d i := by rfl
@[simp, grind =] lemma augAtom_none {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p)) :
    augAtom d none = 0 := by rfl
@[simp, grind =] lemma augAtom_some {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p)) (i : Fin N) :
    augAtom d (some i) = d i := by rfl

/-- Augmented index set obtained by adjoining `none` (representing the null atom) to `S`. -/
@[expose] def augSet {N : ℕ} (S : Finset (Fin N)) : Finset (Option (Fin N)) :=
  insert none (S.image some)
lemma augSet_def {N : ℕ} (S : Finset (Fin N)) : augSet S = insert none (S.image some) := by rfl
@[simp] lemma augSet_nonempty {N : ℕ} (S : Finset (Fin N)) : (augSet S).Nonempty :=
  ⟨none, Finset.mem_insert_self none _⟩
@[simp, grind =] lemma mem_augSet_iff {N : ℕ} (S : Finset (Fin N)) (k : Option (Fin N)) :
    k ∈ augSet S ↔ k = none ∨ ∃ i ∈ S, k = some i := by simp [augSet, eq_comm]
@[simp, gcongr] lemma augSet_mono {N : ℕ} {S T : Finset (Fin N)} (hST : S ⊆ T) :
    augSet S ⊆ augSet T := Finset.insert_subset_insert none (Finset.image_subset_image hST)
@[simp] lemma augSet_empty {N : ℕ} : augSet (∅ : Finset (Fin N)) = {none} := by simp [augSet]
@[simp] lemma augSet_univ {N : ℕ} : augSet (Finset.univ : Finset (Fin N)) = Finset.univ := by
  ext k; cases k <;> simp

/-- Atomic uncertainty set `U_S(r)` consisting of conic combinations `∑ i ∈ S, α_i • d_i`
with `α_i ≥ 0` and total weight `∑ i ∈ S, α_i ≤ r`. -/
def atomicSet {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (S : Finset (Fin N)) (r : ℝ) : Set (EuclideanSpace ℝ (Fin p)) :=
  {u | ∃ α : Fin N → ℝ, (∀ i ∈ S, 0 ≤ α i) ∧ (∑ i ∈ S, α i ≤ r) ∧ u = ∑ i ∈ S, α i • d i}
lemma atomicSet_def {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p)) (S : Finset (Fin N)) (r : ℝ) :
    atomicSet d S r = {u | ∃ α : Fin N → ℝ, (∀ i ∈ S, 0 ≤ α i) ∧
      (∑ i ∈ S, α i ≤ r) ∧ u = ∑ i ∈ S, α i • d i} := by rfl
@[simp, grind =] lemma mem_atomicSet_iff {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (S : Finset (Fin N)) (r : ℝ) (u : EuclideanSpace ℝ (Fin p)) : u ∈ atomicSet d S r ↔
      ∃ α : Fin N → ℝ, (∀ i ∈ S, 0 ≤ α i) ∧ (∑ i ∈ S, α i ≤ r) ∧ u = ∑ i ∈ S, α i • d i := by rfl

/-- The origin belongs to `atomicSet d S r` whenever `0 ≤ r`. -/
lemma zero_mem_atomicSet {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p)) (S : Finset (Fin N))
    {r : ℝ} (hr : 0 ≤ r) : (0 : EuclideanSpace ℝ (Fin p)) ∈ atomicSet d S r :=
  ⟨fun _ ↦ 0, fun _ _ ↦ le_rfl, by simpa using hr, by simp⟩

/-- `atomicSet d S r` is empty when `r < 0`. -/
lemma atomicSet_eq_empty_of_lt_zero {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (S : Finset (Fin N)) {r : ℝ} (hr : r < 0) : atomicSet d S r = ∅ := by
  ext u; simp only [mem_atomicSet_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
  intro α hα hsum _; linarith [Finset.sum_nonneg hα]

/-- Monotonicity of `atomicSet` with respect to subset inclusion `S ⊆ T`. -/
lemma atomicSet_mono {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    {S T : Finset (Fin N)} (hST : S ⊆ T) (r : ℝ) : atomicSet d S r ⊆ atomicSet d T r := by
  rintro u ⟨α, hα, hsum, rfl⟩
  refine ⟨fun i ↦ if i ∈ S then α i else 0,
    fun i _ ↦ by by_cases hi : i ∈ S <;> simp [hi, hα], ?_, ?_⟩
  · rw [← Finset.sum_subset hST fun i _ hi ↦ by simp [hi]]
    exact (Finset.sum_congr rfl fun i hi ↦ by simp [hi]).trans_le hsum
  · rw [← Finset.sum_subset hST fun i _ hi ↦ by simp [hi]]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]

/-- `atomicSet d S r` is a convex subset of `EuclideanSpace ℝ (Fin p)`. -/
lemma convex_atomicSet {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (S : Finset (Fin N)) (r : ℝ) : Convex ℝ (atomicSet d S r) := by
  rintro u ⟨α, hα, hsumα, rfl⟩ v ⟨β, hβ, hsumβ, rfl⟩ a b ha hb hab
  refine ⟨fun i ↦ a * α i + b * β i,
    fun i hi ↦ add_nonneg (mul_nonneg ha (hα i hi)) (mul_nonneg hb (hβ i hi)), ?_,
    by simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]⟩
  calc ∑ i ∈ S, (a * α i + b * β i)
    _ = a * (∑ i ∈ S, α i) + b * (∑ i ∈ S, β i) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ a * r + b * r :=
          add_le_add (mul_le_mul_of_nonneg_left hsumα ha) (mul_le_mul_of_nonneg_left hsumβ hb)
    _ = r := by rw [← add_mul, hab, one_mul]

/-- For `0 ≤ r`, `atomicSet d S r` equals the `r`-dilation of the convex hull of the augmented
atoms `{augAtom d k | k ∈ augSet S}`. -/
theorem atomicSet_eq_smul_convexHull {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (S : Finset (Fin N)) {r : ℝ} (hr : 0 ≤ r) : atomicSet d S r =
      (r • ·) '' convexHull ℝ (augAtom d '' (augSet S : Set (Option (Fin N)))) := by
  set A : Set (EuclideanSpace ℝ (Fin p)) := augAtom d '' (augSet S : Set (Option (Fin N)))
  apply le_antisymm
  · rintro u ⟨α, hα, hsum, rfl⟩
    rcases eq_or_lt_of_le hr with rfl | hr_pos
    · have hzero : ∀ i ∈ S, α i = 0 := fun i hi ↦
        le_antisymm (le_trans (Finset.single_le_sum hα hi) hsum) (hα i hi)
      have hsum0 : ∑ i ∈ S, α i • d i = 0 := Finset.sum_eq_zero fun i hi ↦ by simp [hzero i hi]
      exact ⟨0, subset_convexHull ℝ A ⟨none, by simp, rfl⟩, by simp [hsum0]⟩
    · let β : Option (Fin N) → ℝ
        | none => 1 - (∑ i ∈ S, α i) / r
        | some i => if i ∈ S then α i / r else 0
      have hβ_nonneg : ∀ k ∈ augSet S, 0 ≤ β k := fun k _ ↦ by
        cases k with
        | none => simpa [β] using (div_le_one hr_pos).mpr hsum
        | some i => by_cases hi : i ∈ S <;> simp [β, hi, div_nonneg (hα i _) hr]
      have hβ_sum : ∑ k ∈ augSet S, β k = 1 := by
        rw [augSet, Finset.sum_insert (by simp), Finset.sum_image (by intro a _ b _; simp)]
        have himg : ∑ i ∈ S, β (some i) = ∑ i ∈ S, α i / r :=
          Finset.sum_congr rfl fun i hi ↦ by simp [β, hi]
        rw [himg, ← Finset.sum_div]; simp [β]
      refine ⟨∑ k ∈ augSet S, β k • augAtom d k, (convex_convexHull ℝ A).sum_mem
        hβ_nonneg hβ_sum fun k hk ↦ subset_convexHull ℝ A ⟨k, hk, rfl⟩, ?_⟩
      rw [augSet, Finset.sum_insert (by simp), Finset.sum_image (by intro a _ b _; simp)]
      simp only [augAtom_none, smul_zero, zero_add, augAtom_some, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i hi ↦ by simp [β, hi, smul_smul, mul_div_cancel₀ _ hr_pos.ne']
  · have hhull : convexHull ℝ A ⊆ atomicSet d S 1 := by
      refine convexHull_min ?_ (convex_atomicSet d S 1)
      rintro x ⟨k, hk, rfl⟩
      cases k with
      | none => exact zero_mem_atomicSet d S zero_le_one
      | some i =>
          have hi : i ∈ S := by simpa using hk
          exact ⟨fun j ↦ if j = i then 1 else 0, fun j _ ↦ by by_cases hj : j = i <;> simp [hj],
            by simp [Finset.sum_ite_eq', hi], by simp [hi]⟩
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨α, hα, hsum, rfl⟩ := hhull hw
    refine ⟨fun i ↦ r * α i, fun i hi ↦ mul_nonneg hr (hα i hi), ?_,
      by simp only [Finset.smul_sum, smul_smul]⟩
    rw [← Finset.mul_sum]; exact (mul_le_mul_of_nonneg_left hsum hr).trans_eq (mul_one r)

/-- `atomicSet d S r` is compact in `EuclideanSpace ℝ (Fin p)`. -/
lemma isCompact_atomicSet {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (S : Finset (Fin N)) (r : ℝ) : IsCompact (atomicSet d S r) := by
  by_cases hr : 0 ≤ r
  · rw [atomicSet_eq_smul_convexHull d S hr]
    exact (((augSet S).finite_toSet.image (augAtom d)).isCompact_convexHull ℝ).image
      (continuous_const_smul r)
  · rw [atomicSet_eq_empty_of_lt_zero d S (lt_of_not_ge hr)]; exact isCompact_empty

end AtomicSets

/-! ### Directional Support Function -/

section SupportFunction

/-- Directional support value `h_{U_S}(s) / r = max_{i ∈ S₀} ⟪d_i, s⟫` over the augmented
dictionary. -/
def dirSupport {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (S : Finset (Fin N)) (s : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (augSet S).sup' (augSet_nonempty S) fun k ↦ ⟪augAtom d k, s⟫_ℝ
lemma dirSupport_def {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p)) (S : Finset (Fin N))
    (s : EuclideanSpace ℝ (Fin p)) :
    dirSupport d S s = (augSet S).sup' (augSet_nonempty S) fun k ↦ ⟪augAtom d k, s⟫_ℝ := by rfl

lemma inner_augAtom_le_dirSupport {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (S : Finset (Fin N)) (s : EuclideanSpace ℝ (Fin p)) {k : Option (Fin N)}
    (hk : k ∈ augSet S) : ⟪augAtom d k, s⟫_ℝ ≤ dirSupport d S s :=
  Finset.le_sup' (fun j ↦ ⟪augAtom d j, s⟫_ℝ) hk

lemma inner_le_dirSupport {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p)) {S : Finset (Fin N)}
    (s : EuclideanSpace ℝ (Fin p)) {i : Fin N} (hi : i ∈ S) : ⟪d i, s⟫_ℝ ≤ dirSupport d S s :=
  inner_augAtom_le_dirSupport d S s (k := some i) (by simp [hi])

/-- `dirSupport d S s` is always non-negative because the null atom `0` is in `augSet S`. -/
@[simp] lemma dirSupport_nonneg {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (S : Finset (Fin N)) (s : EuclideanSpace ℝ (Fin p)) : 0 ≤ dirSupport d S s := by
  simpa using inner_augAtom_le_dirSupport d S s (k := none) (by simp)

lemma dirSupport_le_iff {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (S : Finset (Fin N)) (s : EuclideanSpace ℝ (Fin p)) (c : ℝ) :
    dirSupport d S s ≤ c ↔ 0 ≤ c ∧ ∀ i ∈ S, ⟪d i, s⟫_ℝ ≤ c := by
  rw [dirSupport, Finset.sup'_le_iff]
  refine ⟨fun h ↦ ⟨by simpa using h none (by simp), fun i hi ↦ h (some i) (by simp [hi])⟩,
    fun ⟨hc, hS⟩ k hk ↦ ?_⟩
  rcases (mem_augSet_iff S k).mp hk with rfl | ⟨i, hi, rfl⟩
  · simpa using hc
  · exact hS i hi

@[simp] lemma dirSupport_empty {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (s : EuclideanSpace ℝ (Fin p)) : dirSupport d ∅ s = 0 :=
  le_antisymm ((dirSupport_le_iff d ∅ s 0).mpr ⟨le_rfl, fun _ h ↦ by simp at h⟩)
    (dirSupport_nonneg d ∅ s)

/-- Monotonicity of `dirSupport` in the index subset `S`. -/
lemma dirSupport_mono {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    {S T : Finset (Fin N)} (hST : S ⊆ T) (s : EuclideanSpace ℝ (Fin p)) :
    dirSupport d S s ≤ dirSupport d T s :=
  Finset.sup'_mono (fun k ↦ ⟪augAtom d k, s⟫_ℝ) (augSet_mono hST) (augSet_nonempty S)

lemma exists_mem_augSet_dirSupport_eq {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (S : Finset (Fin N)) (s : EuclideanSpace ℝ (Fin p)) :
    ∃ k ∈ augSet S, ⟪augAtom d k, s⟫_ℝ = dirSupport d S s := by
  obtain ⟨k, hk, hmax⟩ := Finset.exists_mem_eq_sup' (augSet_nonempty S) fun k ↦ ⟪augAtom d k, s⟫_ℝ
  exact ⟨k, hk, hmax.symm⟩

/-- Continuity of `s ↦ dirSupport d S s` on `EuclideanSpace ℝ (Fin p)`. -/
lemma continuous_dirSupport {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (S : Finset (Fin N)) : Continuous (dirSupport d S) := by
  have h : dirSupport d S = (augSet S).sup' (augSet_nonempty S) fun k ↦
      ⇑(innerSL ℝ (augAtom d k)) := by ext s; simp [dirSupport]
  rw [h]; exact Continuous.finset_sup' (augSet_nonempty S) fun k _ ↦
    (innerSL ℝ (augAtom d k)).continuous

/-- Convexity of `s ↦ dirSupport d S s` on `Set.univ`. -/
lemma convexOn_dirSupport {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (S : Finset (Fin N)) : ConvexOn ℝ Set.univ (dirSupport d S) := by
  refine ⟨convex_univ, fun s₁ _ s₂ _ a b ha hb _ ↦ ?_⟩
  rw [dirSupport_le_iff]
  refine ⟨add_nonneg (mul_nonneg ha (dirSupport_nonneg d S s₁))
    (mul_nonneg hb (dirSupport_nonneg d S s₂)), fun i hi ↦ ?_⟩
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  exact add_le_add (mul_le_mul_of_nonneg_left (inner_le_dirSupport d s₁ hi) ha)
    (mul_le_mul_of_nonneg_left (inner_le_dirSupport d s₂ hi) hb)

/-- Greatest inner product over `atomicSet d S r` for `0 ≤ r`: `r * dirSupport d S s`. -/
theorem isGreatest_inner_atomicSet {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (S : Finset (Fin N)) {r : ℝ} (hr : 0 ≤ r) (s : EuclideanSpace ℝ (Fin p)) :
    IsGreatest ((fun u ↦ ⟪u, s⟫_ℝ) '' atomicSet d S r) (r * dirSupport d S s) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨k, hk, hmax⟩ := exists_mem_augSet_dirSupport_eq d S s
    refine ⟨r • augAtom d k, ?_, by dsimp only; rw [real_inner_smul_left, hmax]⟩
    cases k with
    | none => rw [augAtom_none, smul_zero]; exact zero_mem_atomicSet d S hr
    | some i =>
        have hi : i ∈ S := by simpa using hk
        exact ⟨fun j ↦ if j = i then r else 0, fun j _ ↦ by by_cases hj : j = i <;> simp [hj, hr],
          by simp [Finset.sum_ite_eq', hi], by simp [hi]⟩
  · rintro _ ⟨u, ⟨α, hα, hsum, rfl⟩, rfl⟩
    calc ⟪∑ i ∈ S, α i • d i, s⟫_ℝ
      _ = ∑ i ∈ S, α i * ⟪d i, s⟫_ℝ := by simp only [sum_inner, real_inner_smul_left]
      _ ≤ ∑ i ∈ S, α i * dirSupport d S s := Finset.sum_le_sum fun i hi ↦
            mul_le_mul_of_nonneg_left (inner_le_dirSupport d s hi) (hα i hi)
      _ = (∑ i ∈ S, α i) * dirSupport d S s := (Finset.sum_mul S α _).symm
      _ ≤ r * dirSupport d S s := mul_le_mul_of_nonneg_right hsum (dirSupport_nonneg d S s)

/-- Closed-form support function of `atomicSet d S r`: for `0 ≤ r`,
`sSup {⟪u, s⟫ | u ∈ atomicSet d S r} = r * dirSupport d S s`. -/
theorem sSup_inner_atomicSet_eq {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (S : Finset (Fin N)) {r : ℝ} (hr : 0 ≤ r) (s : EuclideanSpace ℝ (Fin p)) :
    sSup ((fun u ↦ ⟪u, s⟫_ℝ) '' atomicSet d S r) = r * dirSupport d S s :=
  (isGreatest_inner_atomicSet d S hr s).csSup_eq

/-- Support coverage functional `F(S; T) = |T|⁻¹ ∑_{s ∈ T} max_{i ∈ S₀} ⟪d_i, s⟫` over a finite
set `T` of evaluation directions (defaulting to `0` when `T = ∅`). -/
def supportCoverage {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (T : Finset (EuclideanSpace ℝ (Fin p))) (S : Finset (Fin N)) : ℝ :=
  (T.card : ℝ)⁻¹ * ∑ s ∈ T, dirSupport d S s

lemma supportCoverage_def {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (T : Finset (EuclideanSpace ℝ (Fin p))) (S : Finset (Fin N)) :
    supportCoverage d T S = (T.card : ℝ)⁻¹ * ∑ s ∈ T, dirSupport d S s := by rfl

@[simp] lemma supportCoverage_empty {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (T : Finset (EuclideanSpace ℝ (Fin p))) : supportCoverage d T ∅ = 0 := by
  simp [supportCoverage_def]

@[simp] lemma supportCoverage_empty_dirs {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (S : Finset (Fin N)) : supportCoverage d ∅ S = 0 := by
  simp [supportCoverage_def]

@[simp] lemma supportCoverage_nonneg {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (T : Finset (EuclideanSpace ℝ (Fin p))) (S : Finset (Fin N)) :
    0 ≤ supportCoverage d T S :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T.card))
    (Finset.sum_nonneg fun s _ ↦ dirSupport_nonneg d S s)

/-- Monotonicity of `supportCoverage d T` with respect to subset inclusion `A ⊆ B`. -/
theorem monotone_supportCoverage {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (T : Finset (EuclideanSpace ℝ (Fin p))) : Monotone (supportCoverage d T) := fun _ _ hAB ↦
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ dirSupport_mono d hAB s)
    (inv_nonneg.mpr (Nat.cast_nonneg T.card))

end SupportFunction

/-! ### Affine Robust Optimization Problem -/

section AffineRobust

/-- Bundled affine robust optimization problem over a nonempty compact domain
`X ⊆ EuclideanSpace ℝ (Fin n)` with continuous functions `b : X → ℝ`,
`q : X → EuclideanSpace ℝ (Fin p)`, finite dictionary `d : Fin N → EuclideanSpace ℝ (Fin p)`,
and positive radius `r > 0`. -/
@[ext] structure AffineRobustProblem (n p N : ℕ) where
  /-- Feasible decision domain `X`. -/ X : Set (EuclideanSpace ℝ (Fin n))
  /-- Nonemptiness of `X`. -/ nonempty_X : X.Nonempty
  /-- Compactness of `X`. -/ isCompact_X : IsCompact X
  /-- Baseline objective term `b`. -/ b : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Continuity of `b` on `X`. -/ continuousOn_b : ContinuousOn b X
  /-- Sensitivity map `q` into the uncertainty space. -/
  q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)
  /-- Continuity of `q` on `X`. -/ continuousOn_q : ContinuousOn q X
  /-- Finite dictionary of perturbation directions. -/ d : Fin N → EuclideanSpace ℝ (Fin p)
  /-- Uncertainty radius `r`. -/ r : ℝ
  /-- Positivity of `r`. -/ r_pos : 0 < r

lemma AffineRobustProblem.r_nonneg {n p N : ℕ} (prob : AffineRobustProblem n p N) : 0 ≤ prob.r :=
  prob.r_pos.le

/-- Unbundled robust objective `Φ_S(x) = b(x) + r * dirSupport d S (q x)`. -/
@[expose] def robustObjFun {n p N : ℕ} (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (d : Fin N → EuclideanSpace ℝ (Fin p))
    (r : ℝ) (S : Finset (Fin N)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  b x + r * dirSupport d S (q x)
lemma robustObjFun_def {n p N : ℕ} (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (d : Fin N → EuclideanSpace ℝ (Fin p))
    (r : ℝ) (S : Finset (Fin N)) (x : EuclideanSpace ℝ (Fin n)) :
    robustObjFun b q d r S x = b x + r * dirSupport d S (q x) := by rfl

/-- Robust objective `Φ_S(x) = b(x) + r * max_{i ∈ S₀} ⟪d_i, q(x)⟫` for an
`AffineRobustProblem`. -/
@[expose] def robustObj {n p N : ℕ} (prob : AffineRobustProblem n p N) (S : Finset (Fin N))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := robustObjFun prob.b prob.q prob.d prob.r S x
lemma robustObj_def {n p N : ℕ} (prob : AffineRobustProblem n p N) (S : Finset (Fin N))
    (x : EuclideanSpace ℝ (Fin n)) :
    robustObj prob S x = prob.b x + prob.r * dirSupport prob.d S (prob.q x) := by rfl

lemma isGreatest_affine_robustObjFun {n p N : ℕ} (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (d : Fin N → EuclideanSpace ℝ (Fin p))
    {r : ℝ} (hr : 0 ≤ r) (S : Finset (Fin N)) (x : EuclideanSpace ℝ (Fin n)) :
    IsGreatest ((fun u ↦ b x + ⟪u, q x⟫_ℝ) '' atomicSet d S r) (robustObjFun b q d r S x) := by
  obtain ⟨⟨u, hu, hu_eq⟩, hub⟩ := isGreatest_inner_atomicSet d S hr (q x)
  dsimp only at hu_eq
  exact ⟨⟨u, hu, by simp [robustObjFun, hu_eq]⟩, fun _ ⟨v, hv, hv_eq⟩ ↦
    hv_eq ▸ by simpa [robustObjFun] using add_le_add_left (hub ⟨v, hv, rfl⟩) (b x)⟩

/-- Unbundled worst-case affine objective characterization: for `0 ≤ r`,
`sSup {b(x) + ⟪u, q(x)⟫ | u ∈ atomicSet d S r} = robustObjFun b q d r S x`. -/
theorem robustObjFun_eq_sSup_affine {n p N : ℕ} (b : EuclideanSpace ℝ (Fin n) → ℝ)
    (q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)) (d : Fin N → EuclideanSpace ℝ (Fin p))
    {r : ℝ} (hr : 0 ≤ r) (S : Finset (Fin N)) (x : EuclideanSpace ℝ (Fin n)) :
    sSup ((fun u ↦ b x + ⟪u, q x⟫_ℝ) '' atomicSet d S r) = robustObjFun b q d r S x :=
  (isGreatest_affine_robustObjFun b q d hr S x).csSup_eq

/-- Worst-case affine objective characterization:
`sSup {b(x) + ⟪u, q(x)⟫ | u ∈ atomicSet prob.d S prob.r} = robustObj prob S x`. -/
theorem robustObj_eq_sSup_affine {n p N : ℕ} (prob : AffineRobustProblem n p N)
    (S : Finset (Fin N)) (x : EuclideanSpace ℝ (Fin n)) :
    sSup ((fun u ↦ prob.b x + ⟪u, prob.q x⟫_ℝ) '' atomicSet prob.d S prob.r) =
      robustObj prob S x := robustObjFun_eq_sSup_affine prob.b prob.q prob.d prob.r_nonneg S x

/-- Continuity of `robustObjFun b q d r S` on `X` when `b` and `q` are continuous on `X`. -/
lemma continuousOn_robustObjFun {n p N : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {b : EuclideanSpace ℝ (Fin n) → ℝ} (hb : ContinuousOn b X)
    {q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} (hq : ContinuousOn q X)
    (d : Fin N → EuclideanSpace ℝ (Fin p)) (r : ℝ) (S : Finset (Fin N)) :
    ContinuousOn (robustObjFun b q d r S) X :=
  hb.add (continuousOn_const.mul ((continuous_dirSupport d S).comp_continuousOn hq))

/-- Continuity of `robustObj prob S` on `prob.X`. -/
lemma continuousOn_robustObj {n p N : ℕ} (prob : AffineRobustProblem n p N) (S : Finset (Fin N)) :
    ContinuousOn (robustObj prob S) prob.X :=
  continuousOn_robustObjFun prob.continuousOn_b prob.continuousOn_q prob.d prob.r S

/-- Existence of a minimizer of `robustObjFun b q d r S` on a nonempty compact set `X`. -/
theorem exists_isMinOn_robustObjFun {n p N : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hX_ne : X.Nonempty) (hX_comp : IsCompact X)
    {b : EuclideanSpace ℝ (Fin n) → ℝ} (hb : ContinuousOn b X)
    {q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p)} (hq : ContinuousOn q X)
    (d : Fin N → EuclideanSpace ℝ (Fin p)) (r : ℝ) (S : Finset (Fin N)) :
    ∃ x ∈ X, IsMinOn (robustObjFun b q d r S) X x :=
  hX_comp.exists_isMinOn hX_ne (continuousOn_robustObjFun hb hq d r S)

/-- Existence of a minimizer of `robustObj prob S` on `prob.X`. -/
theorem exists_isMinOn_robustObj {n p N : ℕ} (prob : AffineRobustProblem n p N)
    (S : Finset (Fin N)) : ∃ x ∈ prob.X, IsMinOn (robustObj prob S) prob.X x :=
  exists_isMinOn_robustObjFun prob.nonempty_X prob.isCompact_X
    prob.continuousOn_b prob.continuousOn_q prob.d prob.r S

/-- Unbundled convexity theorem: if `X` is convex, `b` is convex on `X`, `q` is an affine map,
and `0 ≤ r`, then `robustObjFun b q d r S` is convex on `X`. -/
theorem convexOn_robustObjFun {n p N : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))} (hX : Convex ℝ X)
    {b : EuclideanSpace ℝ (Fin n) → ℝ} (hb : ConvexOn ℝ X b)
    (q : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin p))
    (d : Fin N → EuclideanSpace ℝ (Fin p)) {r : ℝ} (hr : 0 ≤ r) (S : Finset (Fin N)) :
    ConvexOn ℝ X (robustObjFun b q d r S) := by
  have hcomp : ConvexOn ℝ X fun x ↦ dirSupport d S (q x) := ⟨hX, fun x _ y _ u v hu hv huv ↦ by
    have hq_combo : q (u • x + v • y) = u • q x + v • q y := by
      simpa [AffineMap.lineMap_apply_module, eq_sub_of_add_eq huv] using q.apply_lineMap x y v
    dsimp only; rw [hq_combo]
    exact (convexOn_dirSupport d S).2 (Set.mem_univ _) (Set.mem_univ _) hu hv huv⟩
  exact hb.add (hcomp.smul hr)

/-- Bundled convexity theorem: if `prob.X` is convex, `prob.b` is convex on `prob.X`, and
`prob.q` agrees on `prob.X` with an affine map `qAffine`, then `robustObj prob S` is convex
on `prob.X`. -/
theorem convexOn_robustObj {n p N : ℕ} (prob : AffineRobustProblem n p N)
    (hX : Convex ℝ prob.X) (hb : ConvexOn ℝ prob.X prob.b)
    (qAffine : EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin p))
    (hq : ∀ x ∈ prob.X, prob.q x = qAffine x) (S : Finset (Fin N)) :
    ConvexOn ℝ prob.X (robustObj prob S) :=
  (convexOn_robustObjFun hX hb qAffine prob.d prob.r_nonneg S).congr
    fun x hx ↦ by simp [robustObj, robustObjFun, hq x hx]

/-- Existence of a minimizer family `xStar : Finset (Fin N) → EuclideanSpace ℝ (Fin n)` with
`xStar T ∈ Argmin_{x ∈ prob.X} Φ_T(x)` and an optimal budget-constrained dictionary subset
`S ⊆ [N]` with `|S| ≤ B` minimizing `risk (xStar S)` across `{S' : S'.card ≤ B}`. -/
theorem exists_min_subsetDesign {n p N : ℕ} (prob : AffineRobustProblem n p N)
    (risk : EuclideanSpace ℝ (Fin n) → ℝ) (B : ℕ) :
    ∃ (xStar : Finset (Fin N) → EuclideanSpace ℝ (Fin n)) (S : Finset (Fin N)),
      (∀ T, xStar T ∈ prob.X ∧ IsMinOn (robustObj prob T) prob.X (xStar T)) ∧
      S.card ≤ B ∧
      ∀ S' : Finset (Fin N), S'.card ≤ B → risk (xStar S) ≤ risk (xStar S') := by
  let xStar : Finset (Fin N) → EuclideanSpace ℝ (Fin n) :=
    fun T ↦ Classical.choose (exists_isMinOn_robustObj prob T)
  have hxStar : ∀ T, xStar T ∈ prob.X ∧ IsMinOn (robustObj prob T) prob.X (xStar T) :=
    fun T ↦ Classical.choose_spec (exists_isMinOn_robustObj prob T)
  let fam : Finset (Finset (Fin N)) := Finset.univ.filter fun S : Finset (Fin N) ↦ S.card ≤ B
  have hne : fam.Nonempty := ⟨∅, by simp [fam]⟩
  obtain ⟨S, hS, hmin⟩ := Finset.exists_min_image fam (fun S ↦ risk (xStar S)) hne
  exact ⟨xStar, S, hxStar, (Finset.mem_filter.mp hS).2, fun S' hS' ↦
    hmin S' (Finset.mem_filter.mpr ⟨Finset.mem_univ S', hS'⟩)⟩

end AffineRobust

/-! ### Alignment Deficit, Performance Gap, and Certified Accuracy -/

section PerformanceGap

/-- Directional alignment deficit `Δ_S(s) = max_{i ∈ [N]₀} ⟪d_i, s⟫ - max_{i ∈ S₀} ⟪d_i, s⟫`. -/
def alignDeficit {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (S : Finset (Fin N)) (s : EuclideanSpace ℝ (Fin p)) : ℝ :=
  dirSupport d Finset.univ s - dirSupport d S s
lemma alignDeficit_def {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (S : Finset (Fin N)) (s : EuclideanSpace ℝ (Fin p)) :
    alignDeficit d S s = dirSupport d Finset.univ s - dirSupport d S s := by rfl

/-- Non-negativity of the directional alignment deficit `Δ_S(s) ≥ 0`. -/
@[simp] lemma alignDeficit_nonneg {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (S : Finset (Fin N)) (s : EuclideanSpace ℝ (Fin p)) : 0 ≤ alignDeficit d S s :=
  sub_nonneg.mpr (dirSupport_mono d (Finset.subset_univ S) s)

/-- The directional alignment deficit vanishes on the full dictionary `Finset.univ`. -/
@[simp] lemma alignDeficit_univ {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (s : EuclideanSpace ℝ (Fin p)) : alignDeficit d Finset.univ s = 0 := sub_self _

/-- Pointwise value gap identity:
`robustObj prob Finset.univ x - robustObj prob S x = prob.r * alignDeficit prob.d S (prob.q x)`. -/
theorem robustObj_univ_sub_eq {n p N : ℕ} (prob : AffineRobustProblem n p N) (S : Finset (Fin N))
    (x : EuclideanSpace ℝ (Fin n)) : robustObj prob Finset.univ x - robustObj prob S x =
      prob.r * alignDeficit prob.d S (prob.q x) := by
  simp only [robustObj, robustObjFun, alignDeficit]; ring

lemma robustObj_le_univ {n p N : ℕ} (prob : AffineRobustProblem n p N) (S : Finset (Fin N))
    (x : EuclideanSpace ℝ (Fin n)) : robustObj prob S x ≤ robustObj prob Finset.univ x := by
  rw [← sub_nonneg, robustObj_univ_sub_eq]; exact mul_nonneg prob.r_nonneg (alignDeficit_nonneg ..)

private lemma isLeast_image_of_isMinOn {α : Type*} {X : Set α} {f : α → ℝ} {x : α}
    (hx : x ∈ X) (hmin : IsMinOn f X x) : IsLeast (f '' X) (f x) :=
  ⟨⟨x, hx, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmin hy⟩

lemma optVal_le_optVal_univ {n p N : ℕ} (prob : AffineRobustProblem n p N) (S : Finset (Fin N)) :
    sInf (robustObj prob S '' prob.X) ≤ sInf (robustObj prob Finset.univ '' prob.X) := by
  obtain ⟨xS, hxS_mem, hxS_min⟩ := exists_isMinOn_robustObj prob S
  rw [(isLeast_image_of_isMinOn hxS_mem hxS_min).csInf_eq]
  exact le_csInf (prob.nonempty_X.image _) fun _ ⟨y, hy, hy_eq⟩ ↦
    hy_eq ▸ (hxS_min hy).trans (robustObj_le_univ prob S y)

/-- Optimal value gap bound: if `xS ∈ prob.X` minimizes `robustObj prob S` on `prob.X`, then
`sInf (robustObj prob Finset.univ '' prob.X) - sInf (robustObj prob S '' prob.X) ≤
prob.r * alignDeficit prob.d S (prob.q xS)`. -/
theorem optGap_le_of_isMinOn {n p N : ℕ} (prob : AffineRobustProblem n p N) (S : Finset (Fin N))
    {xS : EuclideanSpace ℝ (Fin n)} (hxS_mem : xS ∈ prob.X)
    (hxS_min : IsMinOn (robustObj prob S) prob.X xS) :
    sInf (robustObj prob Finset.univ '' prob.X) - sInf (robustObj prob S '' prob.X) ≤
      prob.r * alignDeficit prob.d S (prob.q xS) := by
  obtain ⟨xU, hxU_mem, hxU_min⟩ := exists_isMinOn_robustObj prob Finset.univ
  rw [(isLeast_image_of_isMinOn hxS_mem hxS_min).csInf_eq,
    (isLeast_image_of_isMinOn hxU_mem hxU_min).csInf_eq, ← robustObj_univ_sub_eq prob S xS]
  exact sub_le_sub_right (hxU_min hxS_mem) (robustObj prob S xS)

/-- Sufficient condition for equality of optimal values: if a minimizer `xS ∈ prob.X` of
`robustObj prob S` satisfies `alignDeficit prob.d S (prob.q xS) = 0`, then the optimal values of
the full and restricted robust problems coincide. -/
theorem optVal_eq_of_alignDeficit_eq_zero {n p N : ℕ} (prob : AffineRobustProblem n p N)
    (S : Finset (Fin N)) {xS : EuclideanSpace ℝ (Fin n)} (hxS_mem : xS ∈ prob.X)
    (hxS_min : IsMinOn (robustObj prob S) prob.X xS)
    (hdef : alignDeficit prob.d S (prob.q xS) = 0) :
    sInf (robustObj prob Finset.univ '' prob.X) = sInf (robustObj prob S '' prob.X) := by
  have hgap := optGap_le_of_isMinOn prob S hxS_mem hxS_min
  rw [hdef, mul_zero] at hgap
  exact le_antisymm (sub_nonpos.mp hgap) (optVal_le_optVal_univ prob S)

/-- If `xS ∈ prob.X` minimizes `robustObj prob S` on `prob.X` and satisfies
`alignDeficit prob.d S (prob.q xS) = 0`, then `xS` also minimizes `robustObj prob Finset.univ` on
`prob.X` (hence coincides with any unique minimizer of the full model, though distinct minimizers
need not coincide when the full model has multiple minimizers). -/
theorem isMinOn_univ_of_isMinOn_of_alignDeficit_eq_zero {n p N : ℕ}
    (prob : AffineRobustProblem n p N) (S : Finset (Fin N))
    {xS : EuclideanSpace ℝ (Fin n)} (hxS_min : IsMinOn (robustObj prob S) prob.X xS)
    (hdef : alignDeficit prob.d S (prob.q xS) = 0) :
    IsMinOn (robustObj prob Finset.univ) prob.X xS := fun y hy ↦ by
  have heq : robustObj prob Finset.univ xS = robustObj prob S xS := by
    linarith [robustObj_univ_sub_eq prob S xS, show prob.r * alignDeficit prob.d S (prob.q xS) = 0
      by rw [hdef, mul_zero]]
  exact heq.le.trans ((hxS_min hy).trans (robustObj_le_univ prob S y))

/-- Directional classifier penalty `pen_S(w) = max_{i ∈ S} |⟪d_i, w⟫|` (with `0` when `S = ∅`). -/
def classifierPenalty {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (S : Finset (Fin N)) (w : EuclideanSpace ℝ (Fin p)) : ℝ :=
  if hS : S.Nonempty then S.sup' hS fun i ↦ |⟪d i, w⟫_ℝ| else 0
lemma classifierPenalty_def {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (S : Finset (Fin N)) (w : EuclideanSpace ℝ (Fin p)) :
    classifierPenalty d S w =
      if hS : S.Nonempty then S.sup' hS fun i ↦ |⟪d i, w⟫_ℝ| else 0 := by rfl

@[simp] lemma classifierPenalty_empty {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (w : EuclideanSpace ℝ (Fin p)) : classifierPenalty d ∅ w = 0 := by simp [classifierPenalty]

@[simp] lemma classifierPenalty_nonneg {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (S : Finset (Fin N)) (w : EuclideanSpace ℝ (Fin p)) : 0 ≤ classifierPenalty d S w := by
  rw [classifierPenalty]; split_ifs with hS
  · obtain ⟨i, hi⟩ := hS; exact (abs_nonneg _).trans (Finset.le_sup' (fun j ↦ |⟪d j, w⟫_ℝ|) hi)
  · exact le_rfl

lemma abs_inner_le_classifierPenalty {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    {S : Finset (Fin N)} (w : EuclideanSpace ℝ (Fin p)) {i : Fin N} (hi : i ∈ S) :
    |⟪d i, w⟫_ℝ| ≤ classifierPenalty d S w := by
  have hS : S.Nonempty := ⟨i, hi⟩
  simp only [classifierPenalty, hS, ↓reduceDIte]; exact Finset.le_sup' (fun j ↦ |⟪d j, w⟫_ℝ|) hi

lemma classifierPenalty_le_iff {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (S : Finset (Fin N)) (w : EuclideanSpace ℝ (Fin p)) {c : ℝ} (hc : 0 ≤ c) :
    classifierPenalty d S w ≤ c ↔ ∀ i ∈ S, |⟪d i, w⟫_ℝ| ≤ c := by
  rw [classifierPenalty]; split_ifs with hS
  · exact Finset.sup'_le_iff hS fun i ↦ |⟪d i, w⟫_ℝ|
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS, hc]

/-- Monotonicity of `classifierPenalty` with respect to subset inclusion `S ⊆ T`. -/
lemma classifierPenalty_mono {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    {S T : Finset (Fin N)} (hST : S ⊆ T) (w : EuclideanSpace ℝ (Fin p)) :
    classifierPenalty d S w ≤ classifierPenalty d T w :=
  (classifierPenalty_le_iff d S w (classifierPenalty_nonneg d T w)).mpr
    fun _ hi ↦ abs_inner_le_classifierPenalty d w (hST hi)

/-- Any perturbation `u ∈ atomicSet d S ε` satisfies `|⟪u, w⟫| ≤ ε * classifierPenalty d S w`. -/
lemma abs_inner_le_mul_classifierPenalty_of_mem_atomicSet {p N : ℕ}
    (d : Fin N → EuclideanSpace ℝ (Fin p)) (S : Finset (Fin N)) (ε : ℝ)
    (w : EuclideanSpace ℝ (Fin p)) {u : EuclideanSpace ℝ (Fin p)}
    (hu : u ∈ atomicSet d S ε) : |⟪u, w⟫_ℝ| ≤ ε * classifierPenalty d S w := by
  obtain ⟨α, hα, hsum, rfl⟩ := hu
  calc |⟪∑ i ∈ S, α i • d i, w⟫_ℝ|
    _ = |∑ i ∈ S, α i * ⟪d i, w⟫_ℝ| := by simp only [sum_inner, real_inner_smul_left]
    _ ≤ ∑ i ∈ S, |α i * ⟪d i, w⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ S, α i * |⟪d i, w⟫_ℝ| :=
          Finset.sum_congr rfl fun i hi ↦ by rw [abs_mul, abs_of_nonneg (hα i hi)]
    _ ≤ ∑ i ∈ S, α i * classifierPenalty d S w := Finset.sum_le_sum fun i hi ↦
          mul_le_mul_of_nonneg_left (abs_inner_le_classifierPenalty d w hi) (hα i hi)
    _ = (∑ i ∈ S, α i) * classifierPenalty d S w := (Finset.sum_mul S α _).symm
    _ ≤ ε * classifierPenalty d S w :=
          mul_le_mul_of_nonneg_right hsum (classifierPenalty_nonneg d S w)

/-- Certified accuracy `CertAcc_S(ε)` over `m` feature-space test examples `(x_j, y_j)`,
defined as the fraction of examples with `y_j * ⟪w, x_j⟫ > ε * classifierPenalty d S w`. -/
def certifiedAccuracy {p N m : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p)) (S : Finset (Fin N))
    (w : EuclideanSpace ℝ (Fin p)) (ε : ℝ) (x : Fin m → EuclideanSpace ℝ (Fin p))
    (y : Fin m → ℝ) : ℝ := by
  classical exact ((Finset.univ.filter fun j : Fin m ↦
    ε * classifierPenalty d S w < y j * ⟪w, x j⟫_ℝ).card : ℝ) / m

lemma certifiedAccuracy_eq_card_div {p N m : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (S : Finset (Fin N)) (w : EuclideanSpace ℝ (Fin p)) (ε : ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin p)) (y : Fin m → ℝ)
    [DecidablePred fun j : Fin m ↦ ε * classifierPenalty d S w < y j * ⟪w, x j⟫_ℝ] :
    certifiedAccuracy d S w ε x y = ((Finset.univ.filter fun j : Fin m ↦
      ε * classifierPenalty d S w < y j * ⟪w, x j⟫_ℝ).card : ℝ) / m := by
  classical rw [certifiedAccuracy]; congr 3; ext j; simp

@[simp] lemma certifiedAccuracy_nonneg {p N m : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (S : Finset (Fin N)) (w : EuclideanSpace ℝ (Fin p)) (ε : ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin p)) (y : Fin m → ℝ) :
    0 ≤ certifiedAccuracy d S w ε x y := by classical rw [certifiedAccuracy]; positivity

lemma certifiedAccuracy_le_one {p N m : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (S : Finset (Fin N)) (w : EuclideanSpace ℝ (Fin p)) (ε : ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin p)) (y : Fin m → ℝ) :
    certifiedAccuracy d S w ε x y ≤ 1 := by
  classical rw [certifiedAccuracy]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [div_le_one (Nat.cast_pos.mpr hm)]
    exact_mod_cast (Finset.card_filter_le Finset.univ _).trans_eq (Finset.card_fin m)

private lemma certifiedAccuracy_mono_threshold {p N m : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (S₁ S₂ : Finset (Fin N)) (w : EuclideanSpace ℝ (Fin p)) (ε₁ ε₂ : ℝ)
    (x : Fin m → EuclideanSpace ℝ (Fin p)) (y : Fin m → ℝ)
    (hpen : ε₁ * classifierPenalty d S₁ w ≤ ε₂ * classifierPenalty d S₂ w) :
    certifiedAccuracy d S₂ w ε₂ x y ≤ certifiedAccuracy d S₁ w ε₁ x y := by
  classical simp only [certifiedAccuracy]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg m)
  exact_mod_cast Finset.card_le_card fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact lt_of_le_of_lt hpen hj

/-- Antitonicity of `certifiedAccuracy` in the dictionary subset `S` for `0 ≤ ε`: larger
subsets incur a larger penalty and hence a lower or equal certified accuracy. -/
theorem certifiedAccuracy_anti {p N m : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    {S T : Finset (Fin N)} (hST : S ⊆ T) (w : EuclideanSpace ℝ (Fin p)) {ε : ℝ} (hε : 0 ≤ ε)
    (x : Fin m → EuclideanSpace ℝ (Fin p)) (y : Fin m → ℝ) :
    certifiedAccuracy d T w ε x y ≤ certifiedAccuracy d S w ε x y :=
  certifiedAccuracy_mono_threshold d S T w ε ε x y
    (mul_le_mul_of_nonneg_left (classifierPenalty_mono d hST w) hε)

/-- Antitonicity of `certifiedAccuracy` in the perturbation radius `ε`. -/
lemma certifiedAccuracy_anti_radius {p N m : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (S : Finset (Fin N)) (w : EuclideanSpace ℝ (Fin p)) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂)
    (x : Fin m → EuclideanSpace ℝ (Fin p)) (y : Fin m → ℝ) :
    certifiedAccuracy d S w ε₂ x y ≤ certifiedAccuracy d S w ε₁ x y :=
  certifiedAccuracy_mono_threshold d S S w ε₁ ε₂ x y
    (mul_le_mul_of_nonneg_right hε (classifierPenalty_nonneg d S w))

/-- Margin certification theorem: if a labeled example `(x₀, y₀)` with `y₀ ∈ {-1, 1}` exceeds
the certified threshold `ε * classifierPenalty d S w`, then its margin remains strictly positive
under every perturbation `u ∈ atomicSet d S ε`. -/
theorem pos_margin_add_of_mem_atomicSet {p N : ℕ} (d : Fin N → EuclideanSpace ℝ (Fin p))
    (S : Finset (Fin N)) (w : EuclideanSpace ℝ (Fin p)) (ε : ℝ)
    {x₀ : EuclideanSpace ℝ (Fin p)} {y₀ : ℝ} (hy₀ : y₀ = 1 ∨ y₀ = -1)
    (hcert : ε * classifierPenalty d S w < y₀ * ⟪w, x₀⟫_ℝ)
    {u : EuclideanSpace ℝ (Fin p)} (hu : u ∈ atomicSet d S ε) :
    0 < y₀ * ⟪w, x₀ + u⟫_ℝ := by
  have habs_y : |y₀| = 1 := by rcases hy₀ with rfl | rfl <;> norm_num
  have habs_prod : |y₀ * ⟪w, u⟫_ℝ| ≤ ε * classifierPenalty d S w := by
    rw [abs_mul, habs_y, one_mul, real_inner_comm]
    exact abs_inner_le_mul_classifierPenalty_of_mem_atomicSet d S ε w hu
  rw [inner_add_right, mul_add]; linarith [neg_le_of_abs_le habs_prod]

end PerformanceGap

/-! ### Concrete Nontrivial `EuclideanSpace ℝ (Fin 2)` Witness -/

section Witness

/-- Concrete two-dimensional dictionary `{(3, 0), (-3, 0)}` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def witnessDict : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![3, 0], WithLp.toLp 2 ![-3, 0]]

private lemma inner_witness_vec (a b : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪WithLp.toLp 2 ![a, b], x⟫_ℝ = a * x 0 + b * x 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, mul_comm]

private lemma inner_witnessDict (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪witnessDict i, x⟫_ℝ = if i = 0 then 3 * x 0 else -3 * x 0 := by
  fin_cases i
  · simpa [witnessDict] using inner_witness_vec 3 0 x
  · simpa [witnessDict] using inner_witness_vec (-3) 0 x

private lemma mem_unitClosedBall_iff_sq (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ↔ x 0 ^ 2 + x 1 ^ 2 ≤ 1 := by
  rw [mem_closedBall_zero_iff]
  have hsq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  exact ⟨fun hx ↦ hsq ▸ pow_le_one₀ (norm_nonneg x) hx,
    fun hx ↦ (sq_le_sq₀ (norm_nonneg x) zero_le_one).mp (by simpa [hsq] using hx)⟩

/-- Concrete nontrivial affine robust optimization problem on the closed unit disk in
`EuclideanSpace ℝ (Fin 2)` with linear baseline `3 x₀ + 4 x₁`, identity sensitivity `q(x) = x`,
antipodal dictionary `witnessDict`, and unit radius `r = 1`. -/
@[expose] def witnessProb : AffineRobustProblem 2 2 2 where
  X := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  nonempty_X := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  isCompact_X := isCompact_closedBall 0 1
  b := fun x ↦ ⟪WithLp.toLp 2 ![3, 4], x⟫_ℝ
  continuousOn_b := (continuous_const.inner continuous_id).continuousOn
  q := fun x ↦ x
  continuousOn_q := continuousOn_id
  d := witnessDict
  r := 1
  r_pos := zero_lt_one

private lemma dirSupport_witnessDict_singleton (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    dirSupport witnessDict {i} x = max 0 (if i = 0 then 3 * x 0 else -3 * x 0) :=
  le_antisymm ((dirSupport_le_iff _ _ _ _).mpr ⟨le_max_left _ _, fun j hj ↦ by
    rw [Finset.mem_singleton.mp hj, inner_witnessDict]; exact le_max_right _ _⟩)
    (max_le (dirSupport_nonneg _ _ _) (by
      have h := inner_le_dirSupport witnessDict x (Finset.mem_singleton_self i)
      simpa [inner_witnessDict] using h))

private lemma dirSupport_witnessDict_univ (x : EuclideanSpace ℝ (Fin 2)) :
    dirSupport witnessDict Finset.univ x = max (max 0 (3 * x 0)) (-3 * x 0) :=
  le_antisymm ((dirSupport_le_iff _ _ _ _).mpr
    ⟨le_trans (le_max_left _ _) (le_max_left _ _), fun i _ ↦ by
      fin_cases i <;>
        simp [inner_witnessDict, le_trans (le_max_right 0 (3 * x 0)) (le_max_left _ _)]⟩)
    (max_le (max_le (dirSupport_nonneg _ _ _)
      (by simpa [inner_witnessDict] using inner_le_dirSupport witnessDict x (Finset.mem_univ 0)))
      (by simpa [inner_witnessDict] using inner_le_dirSupport witnessDict x (Finset.mem_univ 1)))

private lemma witnessProb_obj_eq (S : Finset (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    robustObj witnessProb S x = 3 * x 0 + 4 * x 1 + dirSupport witnessDict S x := by
  have hb : witnessProb.b x = 3 * x 0 + 4 * x 1 := inner_witness_vec 3 4 x
  change witnessProb.b x + 1 * dirSupport witnessDict S x = _
  rw [hb, one_mul]

private lemma witnessProb_ge_neg_four {S : Finset (Fin 2)} (hS : S = {1} ∨ S = Finset.univ)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ witnessProb.X) : -4 ≤ robustObj witnessProb S y := by
  have hy4 : -4 ≤ 4 * y 1 := by
    nlinarith [sq_nonneg (y 0), (mem_unitClosedBall_iff_sq y).mp hy]
  rcases hS with rfl | rfl
  · rw [witnessProb_obj_eq, dirSupport_witnessDict_singleton]
    split_ifs with h
    · exact absurd h (by decide)
    · linarith [le_max_right 0 (-3 * y 0)]
  · rw [witnessProb_obj_eq, dirSupport_witnessDict_univ]
    linarith [le_max_right (max 0 (3 * y 0)) (-3 * y 0)]

/-- Nontrivial `EuclideanSpace ℝ (Fin 2)` witness verifying convexity, a strictly positive
alignment deficit (`9 / 5`) with strict optimal value gap (`1 < 9 / 5`) on `{0}`, zero alignment
deficit certifying exact optimal value equality (`-4`) on `{1}`, and strict certified-accuracy
monotonicity (`1` vs `1 / 2`). -/
theorem exists_fin_two_affineRobust_witness :
    Convex ℝ witnessProb.X ∧
      ConvexOn ℝ witnessProb.X (robustObj witnessProb {0}) ∧
      (∃ x₀ ∈ witnessProb.X, IsMinOn (robustObj witnessProb {0}) witnessProb.X x₀ ∧
        alignDeficit witnessProb.d {0} (witnessProb.q x₀) = 9 / 5 ∧
        sInf (robustObj witnessProb Finset.univ '' witnessProb.X) -
          sInf (robustObj witnessProb {0} '' witnessProb.X) = 1) ∧
      (∃ x₁ ∈ witnessProb.X, IsMinOn (robustObj witnessProb {1}) witnessProb.X x₁ ∧
        alignDeficit witnessProb.d {1} (witnessProb.q x₁) = 0 ∧
        sInf (robustObj witnessProb Finset.univ '' witnessProb.X) =
          sInf (robustObj witnessProb {1} '' witnessProb.X)) ∧
      (let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
       let xs : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
         ![WithLp.toLp 2 ![1, 2], WithLp.toLp 2 ![1, 0]]
       let ys : Fin 2 → ℝ := ![1, 1]
       classifierPenalty witnessDict ∅ w = 0 ∧
         classifierPenalty witnessDict {0} w = 3 ∧
         certifiedAccuracy witnessDict {0} w (1 / 2) xs ys = 1 / 2 ∧
         certifiedAccuracy witnessDict ∅ w (1 / 2) xs ys = 1) := by
  have hX_conv : Convex ℝ witnessProb.X := convex_closedBall 0 1
  have hb_conv : ConvexOn ℝ witnessProb.X witnessProb.b :=
    (innerSL ℝ !₂[3, 4]).toLinearMap.convexOn hX_conv
  have hobj_conv : ConvexOn ℝ witnessProb.X (robustObj witnessProb {0}) :=
    convexOn_robustObj witnessProb hX_conv hb_conv (AffineMap.id ℝ _) (fun _ _ ↦ rfl) {0}
  let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[-3 / 5, -4 / 5]
  let x₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, -1]
  have hx₀_mem : x₀ ∈ witnessProb.X := (mem_unitClosedBall_iff_sq x₀).mpr (by norm_num [x₀])
  have hx₁_mem : x₁ ∈ witnessProb.X := (mem_unitClosedBall_iff_sq x₁).mpr (by norm_num [x₁])
  have hx₀_val : robustObj witnessProb {0} x₀ = -5 := by
    rw [witnessProb_obj_eq, dirSupport_witnessDict_singleton]; norm_num [x₀]
  have hx₁_one_val : robustObj witnessProb {1} x₁ = -4 := by
    rw [witnessProb_obj_eq, dirSupport_witnessDict_singleton]; norm_num [x₁]
  have hx₁_univ_val : robustObj witnessProb Finset.univ x₁ = -4 := by
    rw [witnessProb_obj_eq, dirSupport_witnessDict_univ]; norm_num [x₁]
  have hx₀_min : IsMinOn (robustObj witnessProb {0}) witnessProb.X x₀ := by
    intro y hy; change robustObj witnessProb {0} x₀ ≤ robustObj witnessProb {0} y
    rw [hx₀_val, witnessProb_obj_eq, dirSupport_witnessDict_singleton]
    have hcs : -5 ≤ 3 * y 0 + 4 * y 1 := by
      nlinarith [sq_nonneg (4 * y 0 - 3 * y 1), (mem_unitClosedBall_iff_sq y).mp hy]
    linarith [le_max_left (0 : ℝ) (if (0 : Fin 2) = 0 then 3 * y 0 else -3 * y 0)]
  have hx₁_min_one : IsMinOn (robustObj witnessProb {1}) witnessProb.X x₁ :=
    fun y hy ↦ hx₁_one_val ▸ witnessProb_ge_neg_four (Or.inl rfl) hy
  have hx₁_min_univ : IsMinOn (robustObj witnessProb Finset.univ) witnessProb.X x₁ :=
    fun y hy ↦ hx₁_univ_val ▸ witnessProb_ge_neg_four (Or.inr rfl) hy
  have hU_least : IsLeast (robustObj witnessProb Finset.univ '' witnessProb.X) (-4) :=
    hx₁_univ_val ▸ isLeast_image_of_isMinOn hx₁_mem hx₁_min_univ
  have hS0_least : IsLeast (robustObj witnessProb {0} '' witnessProb.X) (-5) :=
    hx₀_val ▸ isLeast_image_of_isMinOn hx₀_mem hx₀_min
  have hdef0 : alignDeficit witnessProb.d {0} (witnessProb.q x₀) = 9 / 5 := by
    change alignDeficit witnessDict {0} x₀ = 9 / 5
    rw [alignDeficit_def, dirSupport_witnessDict_univ, dirSupport_witnessDict_singleton]
    norm_num [x₀]
  have hdef1 : alignDeficit witnessProb.d {1} (witnessProb.q x₁) = 0 := by
    change alignDeficit witnessDict {1} x₁ = 0
    rw [alignDeficit_def, dirSupport_witnessDict_univ, dirSupport_witnessDict_singleton]
    norm_num [x₁]
  refine ⟨hX_conv, hobj_conv, ⟨x₀, hx₀_mem, hx₀_min, hdef0, ?_⟩,
    ⟨x₁, hx₁_mem, hx₁_min_one, hdef1,
      optVal_eq_of_alignDeficit_eq_zero witnessProb {1} hx₁_mem hx₁_min_one hdef1⟩, ?_⟩
  · rw [hU_least.csInf_eq, hS0_least.csInf_eq]; norm_num
  · dsimp only
    set w : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    set xs : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[1, 2], !₂[1, 0]]
    set ys : Fin 2 → ℝ := ![1, 1]
    have hpen1 : classifierPenalty witnessDict {0} w = 3 := by
      simp [classifierPenalty, inner_witnessDict, w]
    have hin0 : ys 0 * ⟪w, xs 0⟫_ℝ = 3 := by
      simp only [ys, xs, Matrix.cons_val_zero, w, inner_witness_vec]; norm_num
    have hin1 : ys 1 * ⟪w, xs 1⟫_ℝ = 1 := by
      simp only [ys, xs, Matrix.cons_val_one, Matrix.cons_val_zero, w, inner_witness_vec]; norm_num
    have hflt0 : (Finset.univ.filter fun j : Fin 2 ↦
        (1 / 2 : ℝ) * 3 < ys j * ⟪w, xs j⟫_ℝ) = {0} := by
      ext j; fin_cases j <;> simp [hin0, hin1] <;> norm_num
    have hflt1 : (Finset.univ.filter fun j : Fin 2 ↦
        (1 / 2 : ℝ) * 0 < ys j * ⟪w, xs j⟫_ℝ) = Finset.univ := by
      ext j; fin_cases j <;> simp [hin0, hin1]
    refine ⟨classifierPenalty_empty witnessDict w, hpen1,
      by classical rw [certifiedAccuracy_eq_card_div, hpen1, hflt0]; norm_num,
      by classical rw [certifiedAccuracy_eq_card_div, classifierPenalty_empty, hflt1]; norm_num⟩

end Witness

end Papers.arxiv_2606_14648
