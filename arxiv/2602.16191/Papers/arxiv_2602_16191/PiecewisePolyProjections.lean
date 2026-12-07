module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shashank K. Shukla, Gobinda Rakshit, Akshay
   S. Rane, "Projection-based approximations for eigenvalue problems of Fredholm integral
   operators with Green's kernels", arXiv:2602.16191, https://arxiv.org/abs/2602.16191. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.DividedDifference
public import PaperLib.Analysis.Approximation.LegendreProjection
public import PaperLib.Analysis.Calculus.HermiteGenocchi.Regularity
public import PaperLib.NumericalAnalysis.Approximation.Lagrange
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.MeasureTheory.Function.L2Space

import PaperLib.Analysis.Calculus.HermiteGenocchi.DividedDifference
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Data.Fin.Rev
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# Piecewise Polynomial Orthogonal Projections on `[0, 1]`

Formalizes Section 3.1 (lines 258--328) of
`SKS-GR-ASR_v3.tex` (`arXiv:2602.16191v1`) (interpolatory projections $Q_n$ from Section 3.2
are formalized in `PiecewiseInterpolatoryProjections.lean`):
* Uniform partition $\Delta^{(n)}$ and space $\mathcal{X}_n \le L^\infty[0, 1]$ (`meshStep`,
  `gridPt`, `subInterval`, `piecewisePolySubspace`, `finrank_piecewisePolySubspace`).
* Orthogonal projection $P_n$ ((7)--(10)): `piecewiseLegendreBasis`,
  `orthoProjFun`, `orthoProjLInf`, `orthoProjLInf_idem`, `range_orthoProjLInf`,
  `norm_orthoProjLInf_le`, `integral_sub_orthoProjFun_mul_eval`, `exists_orthoProj_error_const`,
  `exists_orthoProjLInf_error_const`.
* $L^2([0, 1])$ orthogonal projection setting: `piecewisePolySubspaceL2`,
  `piecewiseLegendreL2`, `inner_piecewiseLegendreL2`, `orthoProjL2`, `orthoProjL2_idem`,
  `range_orthoProjL2`, `inner_sub_orthoProjL2_eq_zero`, `norm_orthoProjL2_le_one`,
  `orthoProjL2_ae_eq_orthoProjLInf`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_16191

open MeasureTheory Set Filter TopologicalSpace
open scoped Real Topology ENNReal Polynomial InnerProductSpace

private abbrev LInf01 :=
  MeasureTheory.Lp ℝ ⊤ (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))

private abbrev L2_01 :=
  MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))

section Partition

/-- Uniform mesh step $h = 1 / n$ on $[0, 1]$. -/
@[expose, nolint defsWithUnderscore] def meshStep (n : ℕ) : ℝ := 1 / (n : ℝ)

/-- Uniform partition grid point $t_j = j / n$. -/
@[expose, nolint defsWithUnderscore] def gridPt (n : ℕ) (j : ℕ) : ℝ := (j : ℝ) / (n : ℝ)

/-- Closed subinterval $\Delta_j = [t_j, t_{j+1}]$ (0-indexed for $j \in \mathrm{Fin}\, n$). -/
@[expose, nolint defsWithUnderscore] def subInterval (n : ℕ) (j : Fin n) : Set ℝ :=
  Set.Icc (gridPt n j.1) (gridPt n (j.1 + 1))

/-- Affine map sending $\Delta_j = [t_j, t_{j+1}]$ onto $[0, 1]$. -/
@[expose, nolint defsWithUnderscore] def affineToUnit (n : ℕ) (j : Fin n) (t : ℝ) : ℝ :=
  (t - gridPt n j.1) / meshStep n

/-- Affine map sending $[0, 1]$ onto $\Delta_j = [t_j, t_{j+1}]$. -/
@[expose, nolint defsWithUnderscore] def affineFromUnit (n : ℕ) (j : Fin n) (u : ℝ) : ℝ :=
  gridPt n j.1 + u * meshStep n

/-- Disjoint partition of $[0, 1]$ into $[t_0, t_1]$ for $j = 0$ and $(t_j, t_{j+1}]$ for
$j > 0$. -/
@[expose, nolint defsWithUnderscore]
def subIntervalPart (n : ℕ) (hn : 1 ≤ n) (j : Fin n) : Set ℝ :=
  if j = ⟨0, hn⟩ then Set.Icc (gridPt n j.1) (gridPt n (j.1 + 1))
  else Set.Ioc (gridPt n j.1) (gridPt n (j.1 + 1))

/-- Unfolding lemma for `meshStep`. -/
theorem meshStep_def (n : ℕ) : meshStep n = 1 / (n : ℝ) := rfl

/-- Unfolding lemma for `subInterval`. -/
theorem subInterval_def (n : ℕ) (j : Fin n) :
    subInterval n j = Set.Icc (gridPt n j.1) (gridPt n (j.1 + 1)) := rfl

/-- Unfolding lemma for `affineToUnit`. -/
theorem affineToUnit_def (n : ℕ) (j : Fin n) (t : ℝ) :
    affineToUnit n j t = (t - gridPt n j.1) / meshStep n := rfl

/-- Unfolding lemma for `affineFromUnit`. -/
theorem affineFromUnit_def (n : ℕ) (j : Fin n) (u : ℝ) :
    affineFromUnit n j u = gridPt n j.1 + u * meshStep n := rfl

/-- Unfolding lemma for `subIntervalPart`. -/
theorem subIntervalPart_def (n : ℕ) (hn : 1 ≤ n) (j : Fin n) :
    subIntervalPart n hn j =
      if j = ⟨0, hn⟩ then Set.Icc (gridPt n j.1) (gridPt n (j.1 + 1))
      else Set.Ioc (gridPt n j.1) (gridPt n (j.1 + 1)) := rfl

private abbrev SubLInf (n : ℕ) (j : Fin n) :=
  MeasureTheory.Lp ℝ ⊤ (MeasureTheory.volume.restrict (subInterval n j))

private instance (n : ℕ) (j : Fin n) : CompactSpace (subInterval n j) :=
  isCompact_iff_compactSpace.mp isCompact_Icc

lemma meshStep_pos {n : ℕ} (hn : 1 ≤ n) : 0 < meshStep n := by dsimp [meshStep]; positivity
lemma meshStep_nonneg (n : ℕ) : 0 ≤ meshStep n := by dsimp [meshStep]; positivity
@[simp] lemma gridPt_zero (n : ℕ) : gridPt n 0 = 0 := by simp [gridPt]
lemma gridPt_self {n : ℕ} (hn : 1 ≤ n) : gridPt n n = 1 :=
  div_self (Nat.cast_ne_zero.mpr (by omega))
lemma gridPt_succ (n j : ℕ) : gridPt n (j + 1) = gridPt n j + meshStep n := by
  simp only [gridPt, meshStep, Nat.cast_add, Nat.cast_one, add_div]
lemma gridPt_lt_succ {n : ℕ} (hn : 1 ≤ n) (j : ℕ) : gridPt n j < gridPt n (j + 1) := by
  rw [gridPt_succ]; linarith [meshStep_pos hn]
lemma gridPt_mono (n : ℕ) : Monotone (gridPt n) := fun _ _ hij ↦
  div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (Nat.cast_nonneg n)

lemma gridPt_mem_Icc {n j : ℕ} (hj : j ≤ n) : gridPt n j ∈ Set.Icc (0 : ℝ) 1 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · obtain rfl := Nat.eq_zero_of_le_zero hj; simp
  · exact ⟨by dsimp [gridPt]; positivity,
      gridPt_self (Nat.pos_of_ne_zero hn0) ▸ gridPt_mono n hj⟩

lemma subInterval_subset {n : ℕ} (j : Fin n) : subInterval n j ⊆ Set.Icc (0 : ℝ) 1 :=
  Set.Icc_subset_Icc (gridPt_mem_Icc j.2.le).1 (gridPt_mem_Icc j.2).2

@[simp] lemma affineToUnit_affineFromUnit {n : ℕ} (hn : 1 ≤ n) (j : Fin n) (u : ℝ) :
    affineToUnit n j (affineFromUnit n j u) = u := by
  simp only [affineToUnit, affineFromUnit, add_sub_cancel_left]
  exact mul_div_cancel_right₀ u (meshStep_pos hn).ne'

@[simp] lemma affineFromUnit_affineToUnit {n : ℕ} (hn : 1 ≤ n) (j : Fin n) (t : ℝ) :
    affineFromUnit n j (affineToUnit n j t) = t := by
  simp only [affineToUnit, affineFromUnit]; rw [div_mul_cancel₀ _ (meshStep_pos hn).ne',
    add_sub_cancel]

lemma affineToUnit_mem_Icc_iff {n : ℕ} (hn : 1 ≤ n) (j : Fin n) {t : ℝ} :
    affineToUnit n j t ∈ Set.Icc (0 : ℝ) 1 ↔ t ∈ subInterval n j := by
  have hh := meshStep_pos hn
  simp only [affineToUnit, subInterval, Set.mem_Icc, div_nonneg_iff, div_le_one hh,
    sub_nonneg, sub_le_iff_le_add, gridPt_succ]
  exact ⟨fun ⟨h, h3⟩ ↦ ⟨h.elim And.left fun ⟨_, h2⟩ ↦ by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨Or.inl ⟨h1, hh.le⟩, by linarith⟩⟩

lemma affineFromUnit_mem_subInterval_iff {n : ℕ} (hn : 1 ≤ n) (j : Fin n) {u : ℝ} :
    affineFromUnit n j u ∈ subInterval n j ↔ u ∈ Set.Icc (0 : ℝ) 1 := by
  rw [← affineToUnit_mem_Icc_iff hn j, affineToUnit_affineFromUnit hn j]

lemma affineFromUnit_mem_Icc {n : ℕ} (hn : 1 ≤ n) (j : Fin n) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) : affineFromUnit n j u ∈ Set.Icc (0 : ℝ) 1 :=
  subInterval_subset j ((affineFromUnit_mem_subInterval_iff hn j).mpr hu)

lemma Ioo_subset_subIntervalPart {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    Set.Ioo (gridPt n j.1) (gridPt n (j.1 + 1)) ⊆ subIntervalPart n hn j := by
  dsimp only [subIntervalPart]; split_ifs; exacts [Set.Ioo_subset_Icc_self, Set.Ioo_subset_Ioc_self]

lemma Ioc_subset_subIntervalPart {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    Set.Ioc (gridPt n j.1) (gridPt n (j.1 + 1)) ⊆ subIntervalPart n hn j := by
  dsimp only [subIntervalPart]; split_ifs; exacts [Set.Ioc_subset_Icc_self, Subset.rfl]

lemma subIntervalPart_subset_subInterval {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    subIntervalPart n hn j ⊆ subInterval n j := by
  dsimp only [subIntervalPart, subInterval]; split_ifs; exacts [Subset.rfl, Set.Ioc_subset_Icc_self]

lemma subIntervalPart_subset_Icc {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    subIntervalPart n hn j ⊆ Set.Icc (0 : ℝ) 1 :=
  (subIntervalPart_subset_subInterval hn j).trans (subInterval_subset j)

lemma measurableSet_subIntervalPart {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    MeasurableSet (subIntervalPart n hn j) := by
  dsimp only [subIntervalPart]; split_ifs; exacts [measurableSet_Icc, measurableSet_Ioc]

lemma pairwiseDisjoint_subIntervalPart {n : ℕ} (hn : 1 ≤ n) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin n)) (subIntervalPart n hn) := by
  have haux : ∀ {a b : Fin n}, a.1 < b.1 → Disjoint (subIntervalPart n hn a)
      (subIntervalPart n hn b) := fun {a b} hab ↦ Set.disjoint_left.mpr fun t hta htb ↦ by
    have hb0 : b ≠ ⟨0, hn⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    have hle := (subIntervalPart_subset_subInterval hn a hta).2
    dsimp only [subIntervalPart] at htb; split_ifs at htb with h0
    exacts [hb0 h0, by linarith [htb.1, gridPt_mono n (Nat.succ_le_of_lt hab)]]
  intro j _ k _ hjk
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hjk) with hlt | hgt
  exacts [haux hlt, (haux hgt).symm]

lemma exists_unique_mem_subIntervalPart {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : ∃! j : Fin n, t ∈ subIntervalPart n hn j := by
  have huniq : ∀ j, t ∈ subIntervalPart n hn j → ∃! k, t ∈ subIntervalPart n hn k := fun j hj ↦
    ⟨j, hj, fun k hk ↦ (pairwiseDisjoint_subIntervalPart hn).eq (Set.mem_univ k) (Set.mem_univ j)
      (Set.not_disjoint_iff.mpr ⟨t, hk, hj⟩)⟩
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · refine huniq ⟨0, hn⟩ ?_; dsimp only [subIntervalPart]; split_ifs with h0
    · exact ⟨(gridPt_zero n).le, (gridPt_zero n).symm.trans_le (gridPt_lt_succ hn 0).le⟩
    · exact absurd rfl h0
  · set m : ℕ := ⌈t * (n : ℝ)⌉₊; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hm_le : m ≤ n := Nat.ceil_le.mpr (by nlinarith [ht.2])
    have hm_pos : 1 ≤ m := by
      by_contra! hm0; have h : t * (n : ℝ) ≤ (m : ℝ) := Nat.le_ceil (t * (n : ℝ))
      rw [show m = 0 by omega, Nat.cast_zero] at h; nlinarith
    let j : Fin n := ⟨m - 1, by omega⟩; have hj_eq : j.1 + 1 = m := Nat.sub_add_cancel hm_pos
    have hlt : gridPt n j.1 < t := by
      rw [gridPt, div_lt_iff₀ hn_pos]; by_contra! hle; have : m ≤ j.1 := Nat.ceil_le.mpr hle; omega
    have hle : t ≤ gridPt n (j.1 + 1) := by
      rw [gridPt, le_div_iff₀ hn_pos, hj_eq]; exact Nat.le_ceil _
    refine huniq j ?_; dsimp only [subIntervalPart]; split_ifs
    exacts [⟨hlt.le, hle⟩, ⟨hlt, hle⟩]

/-- Helper theorem `sum_subIntervalPart_eq_single` shared across paper modules. -/
lemma sum_subIntervalPart_eq_single {n : ℕ} (hn : 1 ≤ n) (j : Fin n) {t : ℝ}
    (ht : t ∈ subIntervalPart n hn j) (f : Fin n → ℝ)
    (hf : ∀ k, t ∉ subIntervalPart n hn k → f k = 0) : (∑ k : Fin n, f k) = f j := by
  classical
  exact Finset.sum_eq_single j (fun k _ hkj ↦ hf k (Set.disjoint_left.mp
    (pairwiseDisjoint_subIntervalPart hn (Set.mem_univ j) (Set.mem_univ k) hkj.symm) ht))
    (fun hj' ↦ absurd (Finset.mem_univ j) hj')

/-- Helper theorem `degree_lt_of_natDegree_le` shared across paper modules. -/
lemma degree_lt_of_natDegree_le {p : ℝ[X]} {m : ℕ} (hp : p.natDegree ≤ m) :
    p.degree < ((m + 1 : ℕ) : WithBot ℕ) :=
  lt_of_le_of_lt (Polynomial.degree_le_of_natDegree_le hp)
    (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self m))

private lemma ae_uIoc_eq_of_Icc {n : ℕ} (hn : 1 ≤ n) (j : Fin n) {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] g) :
    ∀ᵐ t ∂volume, t ∈ Set.uIoc (gridPt n j.1) (gridPt n (j.1 + 1)) → f t = g t :=
  ((ae_restrict_iff' measurableSet_Icc).mp h).mono fun _ ht hmem ↦
    ht (Set.Ioc_subset_Icc_self.trans (subInterval_subset j)
      (Set.uIoc_of_le (gridPt_lt_succ hn j.1).le ▸ hmem))

/-- Helper theorem `ae_eq_Icc_of_forall_Ioo` shared across paper modules. -/
lemma ae_eq_Icc_of_forall_Ioo {n : ℕ} (hn : 1 ≤ n) {f g : ℝ → ℝ}
    (h : ∀ j : Fin n, f =ᵐ[volume.restrict (Set.Ioo (gridPt n j.1) (gridPt n (j.1 + 1)))] g) :
    f =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] g := by
  have hunion : (⋃ j : Fin n, subInterval n j) = Set.Icc (0 : ℝ) 1 := Set.ext fun t ↦
    ⟨fun ht ↦ let ⟨j, hj⟩ := Set.mem_iUnion.mp ht; subInterval_subset j hj, fun ht ↦
      let ⟨j, hj, _⟩ := exists_unique_mem_subIntervalPart hn ht
      Set.mem_iUnion.mpr ⟨j, subIntervalPart_subset_subInterval hn j hj⟩⟩
  rw [← hunion, Filter.EventuallyEq, ae_restrict_iUnion_iff]
  exact fun j ↦ (Measure.restrict_congr_set (μ := (volume : Measure ℝ)) Ioo_ae_eq_Icc).symm ▸ h j

private lemma integral_Icc_eq_subInterval_of_support {n : ℕ} (hn : 1 ≤ n) (j : Fin n) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc (0 : ℝ) 1))
    (hsupp : ∀ t, t ∉ subIntervalPart n hn j → f t = 0) :
    ∫ t in (0 : ℝ)..1, f t = ∫ t in gridPt n j.1..gridPt n (j.1 + 1), f t := by
  classical
  have hunion : (⋃ k ∈ (Finset.univ : Finset (Fin n)), subIntervalPart n hn k) =
      Set.Icc (0 : ℝ) 1 := Set.ext fun t ↦ by
    simp only [Finset.mem_univ, Set.iUnion_true, Set.mem_iUnion]
    exact ⟨fun ⟨k, hk⟩ ↦ subIntervalPart_subset_Icc hn k hk,
      fun ht ↦ let ⟨k, hk, _⟩ := exists_unique_mem_subIntervalPart hn ht; ⟨k, hk⟩⟩
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc, ← hunion,
    integral_biUnion_finset Finset.univ (fun k _ ↦ measurableSet_subIntervalPart hn k)
      (fun a _ b _ hab ↦ pairwiseDisjoint_subIntervalPart hn (Set.mem_univ a) (Set.mem_univ b) hab)
      (fun k _ ↦ hf.mono_set (subIntervalPart_subset_Icc hn k)),
    Finset.sum_eq_single j (fun k _ hkj ↦ setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
      hsupp t (Set.disjoint_left.mp (pairwiseDisjoint_subIntervalPart hn
        (Set.mem_univ k) (Set.mem_univ j) hkj) ht))
      (fun hj ↦ absurd (Finset.mem_univ j) hj),
    intervalIntegral.integral_of_le (gridPt_lt_succ hn j.1).le]
  dsimp only [subIntervalPart]; split_ifs; exacts [integral_Icc_eq_integral_Ioc, rfl]

private lemma integral_comp_affineFromUnit {n : ℕ} (hn : 1 ≤ n) (j : Fin n) (g : ℝ → ℝ) :
    ∫ t in gridPt n j.1..gridPt n (j.1 + 1), g t =
      meshStep n * ∫ u in (0 : ℝ)..1, g (affineFromUnit n j u) := by
  have h := intervalIntegral.integral_comp_mul_add g (meshStep_pos hn).ne' (gridPt n j.1)
    (a := (0 : ℝ)) (b := 1)
  have hcongr : ∫ u in (0 : ℝ)..1, g (meshStep n * u + gridPt n j.1) =
      ∫ u in (0 : ℝ)..1, g (affineFromUnit n j u) :=
    intervalIntegral.integral_congr fun u _ ↦ by dsimp only [affineFromUnit]; ring_nf
  rw [mul_zero, zero_add, mul_one, add_comm (meshStep n), ← gridPt_succ, hcongr] at h
  rw [h, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (meshStep_pos hn).ne', one_mul]

/-- Helper theorem `coeFn_sum_smul_toLp` shared across paper modules. -/
lemma coeFn_sum_smul_toLp {α : Type*} [Fintype α] (c : α → ℝ)
    (g : α → ℝ → ℝ) (hg : ∀ a, MemLp (g a) ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    (⇑(∑ a : α, c a • (hg a).toLp (g a)) : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
      fun t ↦ ∑ a : α, c a * g a t := by
  classical
  suffices ∀ s : Finset α, (⇑(∑ a ∈ s, c a • (hg a).toLp (g a)) : ℝ → ℝ) =ᵐ[
      volume.restrict (Set.Icc (0 : ℝ) 1)] fun t ↦ ∑ a ∈ s, c a * g a t from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (Lp.coeFn_zero ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1))).mono fun _ ht ↦ by
      simpa using ht
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (c a • (hg a).toLp (g a)) (∑ i ∈ s, c i • (hg i).toLp (g i)),
      Lp.coeFn_smul (c a) ((hg a).toLp (g a)), (hg a).coeFn_toLp, ih] with t h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4]

private lemma iteratedDerivWithin_affineFromUnit {n : ℕ} (hn : 1 ≤ n) (j : Fin n)
    {x : ℝ → ℝ} {β : ℕ} (hx : ContDiffOn ℝ β x (Set.Icc (0 : ℝ) 1)) :
    ∀ k ≤ β, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      iteratedDerivWithin k (fun s ↦ x (affineFromUnit n j s)) (Set.Icc (0 : ℝ) 1) u =
        (meshStep n) ^ k * iteratedDerivWithin k x (Set.Icc (0 : ℝ) 1) (affineFromUnit n j u)
  | 0, _, u, _ => by simp [iteratedDerivWithin_zero]
  | k + 1, hk, u, hu => by
    have hud := uniqueDiffOn_Icc (zero_lt_one (α := ℝ))
    have hmaps : Set.MapsTo (affineFromUnit n j) (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) :=
      fun _ hs ↦ affineFromUnit_mem_Icc hn j hs
    have hφ : HasDerivAt (affineFromUnit n j) (meshStep n) u := by
      change HasDerivAt (fun x ↦ gridPt n j.1 + x * meshStep n) (meshStep n) u
      simpa only [id_eq, one_mul] using
        ((hasDerivAt_id u).mul_const (meshStep n)).const_add (gridPt n j.1)
    have h₁ : DifferentiableWithinAt ℝ (iteratedDerivWithin k x (Set.Icc (0 : ℝ) 1))
        (Set.Icc (0 : ℝ) 1) (affineFromUnit n j u) :=
      hx.differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr (Nat.lt_of_succ_le hk)) hud _
        (hmaps hu)
    have hc : DifferentiableWithinAt ℝ
        (fun s ↦ iteratedDerivWithin k x (Set.Icc (0 : ℝ) 1) (affineFromUnit n j s))
        (Set.Icc (0 : ℝ) 1) u := h₁.comp u hφ.differentiableAt.differentiableWithinAt hmaps
    rw [iteratedDerivWithin_succ, derivWithin_congr
        (fun s hs ↦ iteratedDerivWithin_affineFromUnit hn j hx k (Nat.le_of_succ_le hk) s hs)
        (iteratedDerivWithin_affineFromUnit hn j hx k (Nat.le_of_succ_le hk) u hu),
      derivWithin_const_mul _ hc, ← Function.comp_def,
      derivWithin.scomp u h₁ hφ.differentiableAt.differentiableWithinAt hmaps,
      hφ.hasDerivWithinAt.derivWithin (hud.uniqueDiffWithinAt hu), smul_eq_mul,
      iteratedDerivWithin_succ, pow_succ]
    ring

/-- Helper theorem `sSup_iteratedDerivWithin_nonneg` shared across paper modules. -/
lemma sSup_iteratedDerivWithin_nonneg {β : ℕ} {x : ℝ → ℝ}
    (hx : ContDiffOn ℝ β x (Set.Icc (0 : ℝ) 1)) :
    0 ≤ sSup ((fun s ↦ |iteratedDerivWithin β x (Set.Icc (0 : ℝ) 1) s|) '' Set.Icc (0 : ℝ) 1) :=
  (abs_nonneg _).trans (le_csSup (isCompact_Icc.image_of_continuousOn
    (hx.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc zero_lt_one)).abs).bddAbove
    ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)

/-- Helper theorem `sSup_iteratedDerivWithin_subInterval_le` shared across paper modules. -/
lemma sSup_iteratedDerivWithin_subInterval_le {n β : ℕ} (hn : 1 ≤ n) (j : Fin n)
    {x : ℝ → ℝ} (hx : ContDiffOn ℝ β x (Set.Icc (0 : ℝ) 1)) :
    sSup ((fun s ↦ |iteratedDerivWithin β x (Set.Icc (0 : ℝ) 1) s|) '' subInterval n j) ≤
      sSup ((fun s ↦ |iteratedDerivWithin β x (Set.Icc (0 : ℝ) 1) s|) '' Set.Icc (0 : ℝ) 1) :=
  csSup_le (Set.Nonempty.image _ ⟨gridPt n j.1, le_rfl, (gridPt_lt_succ hn j.1).le⟩)
    (fun _ ⟨s, hs, hEq⟩ ↦ hEq ▸ le_csSup (isCompact_Icc.image_of_continuousOn
      (hx.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc zero_lt_one)).abs).bddAbove
      ⟨s, subInterval_subset j hs, rfl⟩)

/-- Helper theorem `sSup_iteratedDerivWithin_affineFromUnit_le` shared across paper modules. -/
lemma sSup_iteratedDerivWithin_affineFromUnit_le {n β : ℕ} (hn : 1 ≤ n) (j : Fin n)
    {x : ℝ → ℝ} (hx : ContDiffOn ℝ β x (Set.Icc (0 : ℝ) 1)) :
    sSup ((fun s ↦ |iteratedDerivWithin β (fun u ↦ x (affineFromUnit n j u))
        (Set.Icc (0 : ℝ) 1) s|) '' Set.Icc (0 : ℝ) 1) ≤
      sSup ((fun s ↦ |iteratedDerivWithin β x (Set.Icc (0 : ℝ) 1) s|) '' subInterval n j) *
        (meshStep n) ^ β := by
  have hSx_bdd : BddAbove ((fun s ↦ |iteratedDerivWithin β x (Set.Icc (0 : ℝ) 1) s|) ''
      subInterval n j) := (isCompact_Icc.image_of_continuousOn
    ((hx.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc zero_lt_one)).abs.mono
      (subInterval_subset j))).bddAbove
  refine csSup_le (Set.Nonempty.image _ ⟨0, le_rfl, zero_le_one⟩) fun _ ⟨u, hu, hEq⟩ ↦ ?_
  rw [← hEq]; dsimp only
  rw [iteratedDerivWithin_affineFromUnit hn j hx β le_rfl u hu, abs_mul,
    abs_of_nonneg (pow_nonneg (meshStep_nonneg n) β), mul_comm]
  exact mul_le_mul_of_nonneg_right
    (le_csSup hSx_bdd ⟨affineFromUnit n j u, (affineFromUnit_mem_subInterval_iff hn j).mpr hu,
      rfl⟩) (pow_nonneg (meshStep_nonneg n) β)

/-- Helper theorem `exists_jackson_poly_unit` shared across paper modules. -/
lemma exists_jackson_poly_unit (r β : ℕ) (hβ1 : 1 ≤ β) (hβ2 : β ≤ 2 * r + 1) :
    ∃ C > 0, ∀ (y : ℝ → ℝ), ContDiffOn ℝ β y (Set.Icc (0 : ℝ) 1) →
      ∃ p : ℝ[X], p.natDegree ≤ 2 * r ∧ ∀ u ∈ Set.Icc (0 : ℝ) 1,
        |y u - p.eval u| ≤ C * sSup ((fun s ↦ |iteratedDerivWithin β y (Set.Icc (0 : ℝ) 1) s|) ''
          Set.Icc (0 : ℝ) 1) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · obtain rfl : β = 1 := by omega
    refine ⟨1, zero_lt_one, fun y hy ↦ ⟨Polynomial.C (y 0), by simp, fun u hu ↦ ?_⟩⟩
    have hS_bdd : BddAbove ((fun s ↦ |iteratedDerivWithin 1 y (Set.Icc (0 : ℝ) 1) s|) ''
        Set.Icc (0 : ℝ) 1) := (isCompact_Icc.image_of_continuousOn
      (hy.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc zero_lt_one)).abs).bddAbove
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := y) (f' := derivWithin y (Set.Icc (0 : ℝ) 1))
      (fun s hs ↦ (hy.differentiableOn one_ne_zero s hs).hasDerivWithinAt)
      (fun s hs ↦ by rw [Real.norm_eq_abs, ← iteratedDerivWithin_one]
                     exact le_csSup hS_bdd ⟨s, hs, rfl⟩)
      (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ hu
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hu.1] at hmv
    simpa only [Polynomial.eval_C, one_mul] using
      hmv.trans (mul_le_of_le_one_right (sSup_iteratedDerivWithin_nonneg hy) hu.2)
  · obtain ⟨C₀, hC₀_pos, hC₀⟩ := Polynomial.exists_poly_abs_sub_eval_le_of_contDiffOn β
    have h2r_pos : (0 : ℝ) < (2 * r : ℕ) := Nat.cast_pos.mpr (by omega)
    refine ⟨C₀ * ((2 * r : ℕ) : ℝ) ^ (-(β : ℤ)), by positivity, fun y hy ↦ ?_⟩
    obtain ⟨p, hp_deg, hp⟩ := hC₀ y hy (2 * r) (by omega) hβ2
    exact ⟨p, hp_deg, fun u hu ↦ (hp u hu).trans_eq (by ring)⟩

end Partition

section PiecewisePolySubspace

/-- The space $\mathcal{X}_n \le L^\infty[0, 1]$ of piecewise polynomials of degree at most $2r$
on the uniform partition $\Delta^{(n)}$. -/
@[nolint defsWithUnderscore]
def piecewisePolySubspace (n r : ℕ) (hn : 1 ≤ n) :
    Submodule ℝ (MeasureTheory.Lp ℝ ⊤ (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) where
  carrier := { u | ∀ j : Fin n, ∃ p : ℝ[X], p.natDegree ≤ 2 * r ∧
    (u : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (gridPt n j.1) (gridPt n (j.1 + 1)))]
      fun t ↦ p.eval t }
  zero_mem' j := ⟨0, by simp, Filter.Eventually.mono (ae_mono (Measure.restrict_mono
    ((Ioo_subset_subIntervalPart hn j).trans (subIntervalPart_subset_Icc hn j)) le_rfl)
    (Lp.coeFn_zero ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)))) fun _ ht ↦ by
      simpa using ht⟩
  add_mem' {u v} hu hv j := by
    obtain ⟨p, hp_deg, hp_ae⟩ := hu j; obtain ⟨q, hq_deg, hq_ae⟩ := hv j
    refine ⟨p + q, (Polynomial.natDegree_add_le p q).trans (max_le hp_deg hq_deg), ?_⟩
    filter_upwards [ae_mono (Measure.restrict_mono ((Ioo_subset_subIntervalPart hn j).trans
      (subIntervalPart_subset_Icc hn j)) le_rfl) (Lp.coeFn_add u v), hp_ae, hq_ae] with t h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, Polynomial.eval_add]
  smul_mem' c {u} hu j := by
    obtain ⟨p, hp_deg, hp_ae⟩ := hu j
    refine ⟨Polynomial.C c * p, (Polynomial.natDegree_C_mul_le c p).trans hp_deg, ?_⟩
    filter_upwards [ae_mono (Measure.restrict_mono ((Ioo_subset_subIntervalPart hn j).trans
      (subIntervalPart_subset_Icc hn j)) le_rfl) (Lp.coeFn_smul c u), hp_ae] with t h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, Polynomial.eval_mul, Polynomial.eval_C]

lemma mem_piecewisePolySubspace_iff (n r : ℕ) (hn : 1 ≤ n)
    (u : MeasureTheory.Lp ℝ ⊤ (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) :
    u ∈ piecewisePolySubspace n r hn ↔
      ∀ j : Fin n, ∃ p : ℝ[X], p.natDegree ≤ 2 * r ∧
        (u : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (gridPt n j.1) (gridPt n (j.1 + 1)))]
          fun t ↦ p.eval t := Iff.rfl

end PiecewisePolySubspace

section OrthogonalProjection

/-- The $L^2([0, 1])$-orthonormal piecewise shifted Legendre basis function $\psi_{j,\eta}$
supported on the $j$-th subinterval cell. -/
@[expose, nolint defsWithUnderscore]
def piecewiseLegendreBasis (n r : ℕ) (hn : 1 ≤ n) (j : Fin n) (η : Fin (2 * r + 1))
    (t : ℝ) : ℝ :=
  (subIntervalPart n hn j).indicator
    (fun s ↦ (1 / Real.sqrt (meshStep n)) *
      Polynomial.shiftedLegendreOrthonormal η.1 (affineToUnit n j s)) t

lemma piecewiseLegendreBasis_eq_of_mem_subIntervalPart {n r : ℕ} {hn : 1 ≤ n} {j : Fin n}
    (η : Fin (2 * r + 1)) {t : ℝ} (ht : t ∈ subIntervalPart n hn j) :
    piecewiseLegendreBasis n r hn j η t =
      (1 / Real.sqrt (meshStep n)) *
        Polynomial.shiftedLegendreOrthonormal η.1 (affineToUnit n j t) := Set.indicator_of_mem ht _

lemma piecewiseLegendreBasis_eq_zero_of_notMem {n r : ℕ} {hn : 1 ≤ n} {j : Fin n}
    (η : Fin (2 * r + 1)) {t : ℝ} (ht : t ∉ subIntervalPart n hn j) :
    piecewiseLegendreBasis n r hn j η t = 0 := Set.indicator_of_notMem ht _

/-- Supremum bound $|\psi_{j,\eta}(t)| \le \frac{1}{\sqrt{h}} \sqrt{2\eta + 1}$. -/
theorem abs_piecewiseLegendreBasis_le (n r : ℕ) (hn : 1 ≤ n) (j : Fin n)
    (η : Fin (2 * r + 1)) (t : ℝ) :
    |piecewiseLegendreBasis n r hn j η t| ≤
      (1 / Real.sqrt (meshStep n)) * Real.sqrt (2 * (η.1 : ℝ) + 1) := by
  by_cases ht : t ∈ subIntervalPart n hn j
  · rw [piecewiseLegendreBasis_eq_of_mem_subIntervalPart η ht, abs_mul,
      abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (Polynomial.abs_shiftedLegendreOrthonormal_le η.1
      ((affineToUnit_mem_Icc_iff hn j).mpr (subIntervalPart_subset_subInterval hn j ht)))
      (by positivity)
  · rw [piecewiseLegendreBasis_eq_zero_of_notMem η ht, abs_zero]; positivity

/-- Supremum bound $|\psi_{j,\eta}(t)| \le \sqrt{2 / h} \sqrt{2\eta + 1}$. -/
theorem abs_piecewiseLegendreBasis_le_sqrt_two (n r : ℕ) (hn : 1 ≤ n) (j : Fin n)
    (η : Fin (2 * r + 1)) (t : ℝ) :
    |piecewiseLegendreBasis n r hn j η t| ≤
      Real.sqrt (2 / meshStep n) * Real.sqrt (2 * (η.1 : ℝ) + 1) := by
  refine (abs_piecewiseLegendreBasis_le n r hn j η t).trans
    (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  rw [one_div, ← Real.sqrt_inv, ← one_div]
  exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by norm_num) (meshStep_nonneg n))

/-- Essential boundedness of `piecewiseLegendreBasis` on `[0, 1]`. -/
theorem memLp_piecewiseLegendreBasis (n r : ℕ) (hn : 1 ≤ n) (j : Fin n)
    (η : Fin (2 * r + 1)) :
    MeasureTheory.MemLp (piecewiseLegendreBasis n r hn j η) ⊤
      (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  memLp_top_of_bound
    ((continuous_const.mul ((Polynomial.continuous_shiftedLegendreOrthonormal η.1).comp
      ((continuous_id.sub continuous_const).div_const _))).measurable.indicator
      (measurableSet_subIntervalPart hn j)).aestronglyMeasurable
    ((1 / Real.sqrt (meshStep n)) * Real.sqrt (2 * (η.1 : ℝ) + 1))
    (.of_forall fun t ↦ (Real.norm_eq_abs _).trans_le (abs_piecewiseLegendreBasis_le n r hn j η t))

/-- The basis element `piecewiseLegendreBasis n r hn j η` as an element of $L^\infty[0, 1]$. -/
@[nolint defsWithUnderscore]
def piecewiseLegendreLp (n r : ℕ) (hn : 1 ≤ n) (j : Fin n) (η : Fin (2 * r + 1)) :
    MeasureTheory.Lp ℝ ⊤ (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  (memLp_piecewiseLegendreBasis n r hn j η).toLp (piecewiseLegendreBasis n r hn j η)

/-- Subinterval $L^2(\Delta_j)$-orthonormality of `piecewiseLegendreBasis`. -/
theorem integral_subInterval_piecewiseLegendreBasis_mul (n r : ℕ) (hn : 1 ≤ n)
    (j : Fin n) (η θ : Fin (2 * r + 1)) :
    ∫ t in gridPt n j.1..gridPt n (j.1 + 1),
      piecewiseLegendreBasis n r hn j η t * piecewiseLegendreBasis n r hn j θ t =
      if η = θ then 1 else 0 := by
  have hle := (gridPt_lt_succ hn j.1).le
  have hmul : (1 / Real.sqrt (meshStep n)) * (1 / Real.sqrt (meshStep n)) = 1 / meshStep n := by
    rw [one_div, one_div, ← mul_inv, Real.mul_self_sqrt (meshStep_nonneg n)]
  rw [intervalIntegral.integral_of_le hle, setIntegral_congr_fun measurableSet_Ioc
      (g := fun t ↦ (1 / meshStep n) *
        (Polynomial.shiftedLegendreOrthonormal η.1 (affineToUnit n j t) *
          Polynomial.shiftedLegendreOrthonormal θ.1 (affineToUnit n j t)))
      (fun t ht ↦ by
        have hmem := Ioc_subset_subIntervalPart hn j ht; dsimp only
        rw [piecewiseLegendreBasis_eq_of_mem_subIntervalPart η hmem,
          piecewiseLegendreBasis_eq_of_mem_subIntervalPart θ hmem, mul_mul_mul_comm, hmul]),
    ← intervalIntegral.integral_of_le hle, integral_comp_affineFromUnit hn j]
  simp_rw [affineToUnit_affineFromUnit hn j]
  rw [intervalIntegral.integral_const_mul, ← mul_assoc,
    mul_one_div_cancel (meshStep_pos hn).ne', one_mul,
    Polynomial.integral_shiftedLegendreOrthonormal_mul]
  by_cases hηθ : η = θ
  · subst hηθ; simp
  · simp [hηθ, Fin.val_ne_of_ne hηθ]

/-- Global $L^2([0, 1])$-orthonormality of `piecewiseLegendreBasis`. -/
theorem integral_piecewiseLegendreBasis_mul (n r : ℕ) (hn : 1 ≤ n)
    (j k : Fin n) (η θ : Fin (2 * r + 1)) :
    ∫ t in (0 : ℝ)..1,
      piecewiseLegendreBasis n r hn j η t * piecewiseLegendreBasis n r hn k θ t =
      if j = k ∧ η = θ then 1 else 0 := by
  by_cases hjk : j = k
  · subst hjk
    rw [integral_Icc_eq_subInterval_of_support hn j
        (f := fun t ↦ piecewiseLegendreBasis n r hn j η t * piecewiseLegendreBasis n r hn j θ t)
        ((((memLp_piecewiseLegendreBasis n r hn j η).mul
          (memLp_piecewiseLegendreBasis n r hn j θ)).integrable le_top).congr
          (.of_forall fun _ ↦ rfl))
        (fun t ht ↦ by simp [piecewiseLegendreBasis_eq_zero_of_notMem η ht]),
      integral_subInterval_piecewiseLegendreBasis_mul]; simp
  · have hzero : ∀ t, piecewiseLegendreBasis n r hn j η t *
        piecewiseLegendreBasis n r hn k θ t = 0 := fun t ↦ by
      by_cases htj : t ∈ subIntervalPart n hn j
      · rw [piecewiseLegendreBasis_eq_zero_of_notMem θ (Set.disjoint_left.mp
          (pairwiseDisjoint_subIntervalPart hn (Set.mem_univ j) (Set.mem_univ k) hjk) htj),
          mul_zero]
      · rw [piecewiseLegendreBasis_eq_zero_of_notMem η htj, zero_mul]
    simp_rw [hzero]; simp [hjk]

private lemma piecewiseLegendreLp_mem_piecewisePolySubspace (n r : ℕ) (hn : 1 ≤ n)
    (j : Fin n) (η : Fin (2 * r + 1)) :
    piecewiseLegendreLp n r hn j η ∈ piecewisePolySubspace n r hn := fun k ↦ by
  have hsub := (Ioo_subset_subIntervalPart hn k).trans (subIntervalPart_subset_Icc hn k)
  by_cases hjk : k = j
  · subst hjk
    let q : ℝ[X] := Polynomial.C ((1 / Real.sqrt (meshStep n)) * Real.sqrt (2 * (η.1 : ℝ) + 1)) *
      (Polynomial.legendre η.1).comp
        (Polynomial.C (2 / meshStep n) * (Polynomial.X - Polynomial.C (gridPt n k.1)) - 1)
    have hlin : (Polynomial.C (2 / meshStep n) *
        (Polynomial.X - Polynomial.C (gridPt n k.1)) - 1).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le ((Polynomial.natDegree_C_mul_le _ _).trans
        (by rw [Polynomial.natDegree_X_sub_C])) (by simp))
    refine ⟨q, (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_comp_le.trans
      (by rw [Polynomial.natDegree_legendre]; exact (Nat.mul_le_mul_left η.1 hlin).trans
            (by omega))), ?_⟩
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl)
      (memLp_piecewiseLegendreBasis n r hn k η).coeFn_toLp,
      ae_restrict_mem measurableSet_Ioo] with t ht_coe ht_mem
    rw [piecewiseLegendreLp, ht_coe, piecewiseLegendreBasis_eq_of_mem_subIntervalPart η
      (Ioo_subset_subIntervalPart hn k ht_mem), Polynomial.shiftedLegendreOrthonormal_apply]
    simp only [q, affineToUnit, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
    rw [show 2 * ((t - gridPt n k.1) / meshStep n) - 1 =
      2 / meshStep n * (t - gridPt n k.1) - 1 by ring, mul_assoc]
  · refine ⟨0, by simp, ?_⟩
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl)
      (memLp_piecewiseLegendreBasis n r hn j η).coeFn_toLp,
      ae_restrict_mem measurableSet_Ioo] with t ht_coe ht_mem
    rw [piecewiseLegendreLp, ht_coe, piecewiseLegendreBasis_eq_zero_of_notMem η
      (Set.disjoint_left.mp (pairwiseDisjoint_subIntervalPart hn (Set.mem_univ k)
        (Set.mem_univ j) hjk) (Ioo_subset_subIntervalPart hn k ht_mem)), Polynomial.eval_zero]

private lemma exists_coeffs_of_mem_piecewisePolySubspace (n r : ℕ) (hn : 1 ≤ n)
    {u : LInf01} (hu : u ∈ piecewisePolySubspace n r hn) :
    ∃ c : Fin n × Fin (2 * r + 1) → ℝ,
      u = ∑ p : Fin n × Fin (2 * r + 1), c p • piecewiseLegendreLp n r hn p.1 p.2 := by
  classical
  have h_ex : ∀ j : Fin n, ∃ d : ℕ → ℝ,
      (u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (gridPt n j.1) (gridPt n (j.1 + 1)))]
        fun t ↦ ∑ η : Fin (2 * r + 1),
          (Real.sqrt (meshStep n) * d η.1) * piecewiseLegendreBasis n r hn j η t := fun j ↦ by
    obtain ⟨p, hp_deg, hp_ae⟩ := hu j
    let L : ℝ[X] := Polynomial.C (gridPt n j.1) + Polynomial.C (meshStep n) * Polynomial.X
    have hL_deg : L.natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
    have hcomp_deg : (p.comp L).natDegree ≤ 2 * r := Polynomial.natDegree_comp_le.trans
      ((Nat.mul_le_mul_left p.natDegree hL_deg).trans (by omega))
    obtain ⟨d, hd⟩ := Polynomial.exists_eq_sum_shiftedLegendreOrthonormal
      (degree_lt_of_natDegree_le hcomp_deg)
    refine ⟨d, ?_⟩
    filter_upwards [hp_ae, ae_restrict_mem measurableSet_Ioo] with t ht_ae ht_mem
    have hev : p.eval t = (p.comp L).eval (affineToUnit n j t) := by
      simp only [L, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_mul, Polynomial.eval_X, mul_comm (meshStep n)]
      exact congrArg p.eval (affineFromUnit_affineToUnit hn j t).symm
    rw [ht_ae, hev, hd, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    rw [piecewiseLegendreBasis_eq_of_mem_subIntervalPart η (Ioo_subset_subIntervalPart hn j ht_mem)]
    have hsq : Real.sqrt (meshStep n) ≠ 0 := (Real.sqrt_pos.mpr (meshStep_pos hn)).ne'
    field_simp [hsq]
  choose d hd using h_ex
  let c : Fin n × Fin (2 * r + 1) → ℝ := fun p ↦ Real.sqrt (meshStep n) * d p.1 p.2.1
  refine ⟨c, Lp.ext_iff.mpr (ae_eq_Icc_of_forall_Ioo hn fun j ↦ ?_)⟩
  filter_upwards [hd j, ae_mono (Measure.restrict_mono
      ((Ioo_subset_subIntervalPart hn j).trans (subIntervalPart_subset_Icc hn j)) le_rfl)
      (coeFn_sum_smul_toLp c (fun p ↦ piecewiseLegendreBasis n r hn p.1 p.2)
        (fun p ↦ memLp_piecewiseLegendreBasis n r hn p.1 p.2)),
    ae_restrict_mem measurableSet_Ioo] with t ht_u ht_sum ht_mem
  simp only [piecewiseLegendreLp]; rw [ht_sum, ht_u, Fintype.sum_prod_type]
  exact (sum_subIntervalPart_eq_single hn j (Ioo_subset_subIntervalPart hn j ht_mem)
    (fun k ↦ ∑ η : Fin (2 * r + 1), c (k, η) * piecewiseLegendreBasis n r hn k η t)
    (fun k hnot ↦ Finset.sum_eq_zero fun η _ ↦ by
      rw [piecewiseLegendreBasis_eq_zero_of_notMem η hnot, mul_zero])).symm

/-- Dimension formula $\dim(\mathcal{X}_n) = n(2r + 1)$ (line 266). -/
theorem finrank_piecewisePolySubspace (n r : ℕ) (hn : 1 ≤ n) :
    Module.finrank ℝ (piecewisePolySubspace n r hn) = n * (2 * r + 1) := by
  classical
  let b : Fin n × Fin (2 * r + 1) → piecewisePolySubspace n r hn := fun p ↦
    ⟨piecewiseLegendreLp n r hn p.1 p.2,
      piecewiseLegendreLp_mem_piecewisePolySubspace n r hn p.1 p.2⟩
  have hli : LinearIndependent ℝ b := by
    refine (Fintype.linearIndependent_iff.mpr fun c hc q ↦ ?_).of_comp
      (Submodule.subtype (piecewisePolySubspace n r hn))
    have hsum_ae : (fun t ↦ ∑ p : Fin n × Fin (2 * r + 1),
        c p * piecewiseLegendreBasis n r hn p.1 p.2 t) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
        0 := by
      filter_upwards [hc ▸ Lp.coeFn_zero ℝ ⊤ (volume.restrict (Set.Icc (0 : ℝ) 1)),
        coeFn_sum_smul_toLp c (fun p ↦ piecewiseLegendreBasis n r hn p.1 p.2)
          (fun p ↦ memLp_piecewiseLegendreBasis n r hn p.1 p.2)] with t ht1 ht2
      simpa only [piecewiseLegendreLp, Pi.zero_apply] using ht2.symm.trans ht1
    have hint_zero : ∫ t in (0 : ℝ)..1,
        (∑ p : Fin n × Fin (2 * r + 1), c p * piecewiseLegendreBasis n r hn p.1 p.2 t) *
          piecewiseLegendreBasis n r hn q.1 q.2 t = 0 := by
      rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
        integral_congr_ae (hsum_ae.mono fun t ht ↦ show _ = (0 : ℝ) by simp [ht]), integral_zero]
    have hrew : (fun t ↦ (∑ p : Fin n × Fin (2 * r + 1),
          c p * piecewiseLegendreBasis n r hn p.1 p.2 t) *
          piecewiseLegendreBasis n r hn q.1 q.2 t) =
        fun t ↦ ∑ p ∈ Finset.univ, c p * (piecewiseLegendreBasis n r hn p.1 p.2 t *
          piecewiseLegendreBasis n r hn q.1 q.2 t) :=
      funext fun t ↦ by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hrew] at hint_zero
    rw [intervalIntegral.integral_finsetSum
        (f := fun p t ↦ c p * (piecewiseLegendreBasis n r hn p.1 p.2 t *
          piecewiseLegendreBasis n r hn q.1 q.2 t))
        fun p _ ↦
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
          (IntegrableOn.mono_set ((((memLp_piecewiseLegendreBasis n r hn p.1 p.2).mul
            (memLp_piecewiseLegendreBasis n r hn q.1 q.2)).integrable le_top).const_mul
              (c p) |>.congr (.of_forall fun _ ↦ rfl))
            Set.Ioc_subset_Icc_self)] at hint_zero
    simp_rw [intervalIntegral.integral_const_mul, integral_piecewiseLegendreBasis_mul] at hint_zero
    rw [Finset.sum_eq_single q (fun p _ hpq ↦ by
      have : ¬ (p.1 = q.1 ∧ p.2 = q.2) := fun ⟨h1, h2⟩ ↦ hpq (Prod.ext h1 h2)
      simp [this]) (fun hq ↦ absurd (Finset.mem_univ q) hq)] at hint_zero
    simpa using hint_zero
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range b) := fun u _ ↦ by
    obtain ⟨c, hc⟩ := exists_coeffs_of_mem_piecewisePolySubspace n r hn u.2
    rw [show u = ∑ p : Fin n × Fin (2 * r + 1), c p • b p from Subtype.ext
      (by simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using hc)]
    exact Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp),
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Local subinterval orthogonal projection $(P_{n,j} x)(t)$ on $\Delta_j$ ((7)). -/
@[expose, nolint defsWithUnderscore]
def subOrthoProjFun (n r : ℕ) (hn : 1 ≤ n) (j : Fin n) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ η : Fin (2 * r + 1),
    (∫ s in gridPt n j.1..gridPt n (j.1 + 1), x s * piecewiseLegendreBasis n r hn j η s) *
      ((1 / Real.sqrt (meshStep n)) *
        Polynomial.shiftedLegendreOrthonormal η.1 (affineToUnit n j t))

/-- Unfolding lemma for `subOrthoProjFun`. -/
theorem subOrthoProjFun_def (n r : ℕ) (hn : 1 ≤ n) (j : Fin n) (x : ℝ → ℝ) (t : ℝ) :
    subOrthoProjFun n r hn j x t =
      ∑ η : Fin (2 * r + 1),
        (∫ s in gridPt n j.1..gridPt n (j.1 + 1), x s * piecewiseLegendreBasis n r hn j η s) *
          ((1 / Real.sqrt (meshStep n)) *
            Polynomial.shiftedLegendreOrthonormal η.1 (affineToUnit n j t)) := rfl

/-- Pointwise representative of the orthogonal projection $(P_n x)(t)$ on $[0, 1]$
((7)). -/
@[expose, nolint defsWithUnderscore]
def orthoProjFun (n r : ℕ) (hn : 1 ≤ n) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ j : Fin n, ∑ η : Fin (2 * r + 1),
    (∫ s in gridPt n j.1..gridPt n (j.1 + 1), x s * piecewiseLegendreBasis n r hn j η s) *
      piecewiseLegendreBasis n r hn j η t

lemma orthoProjFun_eq_subOrthoProjFun {n r : ℕ} {hn : 1 ≤ n} {j : Fin n} (x : ℝ → ℝ)
    {t : ℝ} (ht : t ∈ subIntervalPart n hn j) :
    orthoProjFun n r hn x t = subOrthoProjFun n r hn j x t := by
  dsimp only [orthoProjFun, subOrthoProjFun]
  rw [sum_subIntervalPart_eq_single hn j ht
    (fun k ↦ ∑ η : Fin (2 * r + 1), (∫ s in gridPt n k.1..gridPt n (k.1 + 1),
      x s * piecewiseLegendreBasis n r hn k η s) * piecewiseLegendreBasis n r hn k η t)
    (fun k hnot ↦ Finset.sum_eq_zero fun η _ ↦ by
      rw [piecewiseLegendreBasis_eq_zero_of_notMem η hnot, mul_zero])]
  exact Finset.sum_congr rfl fun η _ ↦ by rw [piecewiseLegendreBasis_eq_of_mem_subIntervalPart η ht]

lemma subOrthoProjFun_eq_legendreProj (n r : ℕ) (hn : 1 ≤ n) (j : Fin n) (x : ℝ → ℝ) (t : ℝ) :
    subOrthoProjFun n r hn j x t =
      Polynomial.legendreProj (2 * r + 1) (fun u ↦ x (affineFromUnit n j u))
        (affineToUnit n j t) := by
  have hsq : Real.sqrt (meshStep n) ≠ 0 := (Real.sqrt_pos.mpr (meshStep_pos hn)).ne'
  rw [subOrthoProjFun, Polynomial.legendreProj_apply, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  have hint : ∫ s in gridPt n j.1..gridPt n (j.1 + 1),
      x s * piecewiseLegendreBasis n r hn j η s =
      Real.sqrt (meshStep n) *
        Polynomial.legendreCoeff (fun u ↦ x (affineFromUnit n j u)) η.1 := by
    have hle := (gridPt_lt_succ hn j.1).le
    rw [intervalIntegral.integral_of_le hle, setIntegral_congr_fun measurableSet_Ioc
        (g := fun s ↦ (1 / Real.sqrt (meshStep n)) *
          (x s * Polynomial.shiftedLegendreOrthonormal η.1 (affineToUnit n j s)))
        (fun s hs ↦ by
          dsimp only; rw [piecewiseLegendreBasis_eq_of_mem_subIntervalPart η
            (Ioc_subset_subIntervalPart hn j hs)]; ring),
      ← intervalIntegral.integral_of_le hle, integral_comp_affineFromUnit hn j]
    simp_rw [affineToUnit_affineFromUnit hn j]
    have hm : meshStep n * (1 / Real.sqrt (meshStep n)) = Real.sqrt (meshStep n) := by
      calc meshStep n * (1 / Real.sqrt (meshStep n))
          = (Real.sqrt (meshStep n) * Real.sqrt (meshStep n)) * (1 / Real.sqrt (meshStep n)) := by
              rw [Real.mul_self_sqrt (meshStep_nonneg n)]
        _ = Real.sqrt (meshStep n) := by field_simp [hsq]
    rw [intervalIntegral.integral_const_mul, Polynomial.legendreCoeff_def, ← mul_assoc, hm]
  rw [hint]; field_simp [hsq]

private lemma norm_orthoProjFun_le (n r : ℕ) (hn : 1 ≤ n) (u : LInf01) {t : ℝ}
    (ht_mem : t ∈ Set.Icc (0 : ℝ) 1) :
    |orthoProjFun n r hn u t| ≤ 2 * (2 * (r : ℝ) + 1) ^ 2 * ‖u‖ := by
  obtain ⟨j, hj, -⟩ := exists_unique_mem_subIntervalPart hn ht_mem
  rw [orthoProjFun_eq_subOrthoProjFun u hj, subOrthoProjFun]
  have hle := (gridPt_lt_succ hn j.1).le
  have hterm (η : Fin (2 * r + 1)) :
      |(∫ s in gridPt n j.1..gridPt n (j.1 + 1), u s * piecewiseLegendreBasis n r hn j η s) *
        ((1 / Real.sqrt (meshStep n)) *
          Polynomial.shiftedLegendreOrthonormal η.1 (affineToUnit n j t))| ≤
        2 * (2 * (r : ℝ) + 1) * ‖u‖ := by
    rw [abs_mul, ← piecewiseLegendreBasis_eq_of_mem_subIntervalPart η hj,
      intervalIntegral.integral_of_le hle]
    have hae : ∀ᵐ s ∂volume.restrict (Set.Ioc (gridPt n j.1) (gridPt n (j.1 + 1))),
        ‖u s * piecewiseLegendreBasis n r hn j η s‖ ≤
          ‖u‖ * ((1 / Real.sqrt (meshStep n)) * Real.sqrt (2 * (η.1 : ℝ) + 1)) := by
      filter_upwards [ae_mono (Measure.restrict_mono
        (Set.Ioc_subset_Icc_self.trans (subInterval_subset j)) le_rfl)
        (Lp.ae_norm_le_norm_top u)] with s hs
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (by simpa [Real.norm_eq_abs] using hs)
        (abs_piecewiseLegendreBasis_le n r hn j η s) (abs_nonneg _) (norm_nonneg u)
    have hint_le : |∫ s in Set.Ioc (gridPt n j.1) (gridPt n (j.1 + 1)),
        u s * piecewiseLegendreBasis n r hn j η s| ≤
        Real.sqrt (meshStep n) * Real.sqrt (2 * (η.1 : ℝ) + 1) * ‖u‖ := by
      refine (norm_integral_le_of_norm_le
        (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) hae).trans_eq ?_
      rw [setIntegral_const, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hle), gridPt_succ, add_sub_cancel_left, smul_eq_mul]
      have hsq : Real.sqrt (meshStep n) ≠ 0 := (Real.sqrt_pos.mpr (meshStep_pos hn)).ne'
      have hm : meshStep n * (1 / Real.sqrt (meshStep n)) = Real.sqrt (meshStep n) := by
        calc meshStep n * (1 / Real.sqrt (meshStep n))
            = (Real.sqrt (meshStep n) * Real.sqrt (meshStep n)) * (1 / Real.sqrt (meshStep n)) := by
                rw [Real.mul_self_sqrt (meshStep_nonneg n)]
          _ = Real.sqrt (meshStep n) := by field_simp [hsq]
      calc meshStep n * (‖u‖ * ((1 / Real.sqrt (meshStep n)) * Real.sqrt (2 * (η.1 : ℝ) + 1)))
          = (meshStep n * (1 / Real.sqrt (meshStep n))) * Real.sqrt (2 * (η.1 : ℝ) + 1) * ‖u‖ := by
              ring
        _ = Real.sqrt (meshStep n) * Real.sqrt (2 * (η.1 : ℝ) + 1) * ‖u‖ := by rw [hm]
    refine (mul_le_mul hint_le (abs_piecewiseLegendreBasis_le n r hn j η t)
      (abs_nonneg _) (by positivity)).trans ?_
    have hsq_h : Real.sqrt (meshStep n) * (1 / Real.sqrt (meshStep n)) = 1 :=
      mul_one_div_cancel (Real.sqrt_pos.mpr (meshStep_pos hn)).ne'
    have hsq_η : Real.sqrt (2 * (η.1 : ℝ) + 1) * Real.sqrt (2 * (η.1 : ℝ) + 1) =
        2 * (η.1 : ℝ) + 1 := Real.mul_self_sqrt (by positivity)
    rw [show (Real.sqrt (meshStep n) * Real.sqrt (2 * (η.1 : ℝ) + 1) * ‖u‖) *
        ((1 / Real.sqrt (meshStep n)) * Real.sqrt (2 * (η.1 : ℝ) + 1)) =
        (2 * (η.1 : ℝ) + 1) * ‖u‖ by
      calc _ = (Real.sqrt (meshStep n) * (1 / Real.sqrt (meshStep n))) *
            (Real.sqrt (2 * (η.1 : ℝ) + 1) * Real.sqrt (2 * (η.1 : ℝ) + 1)) * ‖u‖ := by ring
        _ = _ := by rw [hsq_h, hsq_η, one_mul]]
    have hη_le : (η.1 : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp η.2
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg u)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun η _ ↦ hterm η).trans_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; ring

/-- The $L^\infty[0, 1]$ orthogonal projection operator $P_n : L^\infty[0, 1] \toL[\mathbb{R}]
L^\infty[0, 1]$ onto $\mathcal{X}_n$ ((7)). -/
@[nolint defsWithUnderscore]
def orthoProjLInf (n r : ℕ) (hn : 1 ≤ n) :
    MeasureTheory.Lp ℝ ⊤ (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) →L[ℝ]
      MeasureTheory.Lp ℝ ⊤ (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ∑ j : Fin n, ∑ η : Fin (2 * r + 1),
        (∫ t in gridPt n j.1..gridPt n (j.1 + 1),
          u t * piecewiseLegendreBasis n r hn j η t) • piecewiseLegendreLp n r hn j η
      map_add' := fun u v ↦ by
        have hint (w : LInf01) (j : Fin n) (η : Fin (2 * r + 1)) :
            IntervalIntegrable (fun t ↦ w t * piecewiseLegendreBasis n r hn j η t) volume
              (gridPt n j.1) (gridPt n (j.1 + 1)) :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le (gridPt_lt_succ hn j.1).le).mpr
            (IntegrableOn.mono_set (((Lp.memLp w).mul
              (memLp_piecewiseLegendreBasis n r hn j η)).integrable le_top)
              (Set.Ioc_subset_Icc_self.trans (subInterval_subset j)))
        have hcongr (j : Fin n) (η : Fin (2 * r + 1)) :
            ∫ t in gridPt n j.1..gridPt n (j.1 + 1),
              (u + v) t * piecewiseLegendreBasis n r hn j η t =
            (∫ t in gridPt n j.1..gridPt n (j.1 + 1),
              u t * piecewiseLegendreBasis n r hn j η t) +
            (∫ t in gridPt n j.1..gridPt n (j.1 + 1),
              v t * piecewiseLegendreBasis n r hn j η t) := by
          rw [← intervalIntegral.integral_add (hint u j η) (hint v j η)]
          exact intervalIntegral.integral_congr_ae (μ := volume)
            ((ae_uIoc_eq_of_Icc hn j (Lp.coeFn_add u v)).mono fun t ht hmem ↦ by
              rw [ht hmem, Pi.add_apply, add_mul])
        simp_rw [hcongr, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ by
        simp only [RingHom.id_apply]; rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by
          rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun η _ ↦ ?_
          rw [← mul_smul]; congr 1; rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr_ae (μ := volume)
            ((ae_uIoc_eq_of_Icc hn j (Lp.coeFn_smul c u)).mono fun t ht hmem ↦ by
              rw [ht hmem, Pi.smul_apply, smul_eq_mul, mul_assoc]) }
    (2 * (2 * (r : ℝ) + 1) ^ 2)
    (fun u ↦ by
      refine Lp.norm_top_le_of_ae_bound (by positivity) ?_
      filter_upwards [coeFn_sum_smul_toLp (fun p : Fin n × Fin (2 * r + 1) ↦
          ∫ t in gridPt n p.1.1..gridPt n (p.1.1 + 1),
            u t * piecewiseLegendreBasis n r hn p.1 p.2 t)
        (fun p ↦ piecewiseLegendreBasis n r hn p.1 p.2)
        (fun p ↦ memLp_piecewiseLegendreBasis n r hn p.1 p.2),
        ae_restrict_mem measurableSet_Icc] with t ht_fn ht_mem
      have hfn : (⇑(∑ j : Fin n, ∑ η : Fin (2 * r + 1),
          (∫ s in gridPt n j.1..gridPt n (j.1 + 1), u s * piecewiseLegendreBasis n r hn j η s) •
            piecewiseLegendreLp n r hn j η) : ℝ → ℝ) t = orthoProjFun n r hn u t := by
        rw [← Fintype.sum_prod_type fun p : Fin n × Fin (2 * r + 1) ↦
          (∫ s in gridPt n p.1.1..gridPt n (p.1.1 + 1),
            u s * piecewiseLegendreBasis n r hn p.1 p.2 s) • piecewiseLegendreLp n r hn p.1 p.2]
        exact ht_fn.trans (Fintype.sum_prod_type fun p : Fin n × Fin (2 * r + 1) ↦
          (∫ s in gridPt n p.1.1..gridPt n (p.1.1 + 1),
            u s * piecewiseLegendreBasis n r hn p.1 p.2 s) *
            piecewiseLegendreBasis n r hn p.1 p.2 t)
      change |⇑(∑ j : Fin n, ∑ η : Fin (2 * r + 1),
        (∫ s in gridPt n j.1..gridPt n (j.1 + 1), u s * piecewiseLegendreBasis n r hn j η s) •
          piecewiseLegendreLp n r hn j η) t| ≤ _
      rw [hfn]; exact norm_orthoProjFun_le n r hn u ht_mem)

/-- Almost-everywhere agreement of `orthoProjLInf` with `orthoProjFun` on `[0, 1]`. -/
theorem orthoProjLInf_ae_eq_orthoProjFun (n r : ℕ) (hn : 1 ≤ n)
    (u : MeasureTheory.Lp ℝ ⊤ (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) :
    (orthoProjLInf n r hn u : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)]
      orthoProjFun n r hn u := by
  filter_upwards [coeFn_sum_smul_toLp (fun p : Fin n × Fin (2 * r + 1) ↦
      ∫ t in gridPt n p.1.1..gridPt n (p.1.1 + 1), u t * piecewiseLegendreBasis n r hn p.1 p.2 t)
    (fun p ↦ piecewiseLegendreBasis n r hn p.1 p.2)
    (fun p ↦ memLp_piecewiseLegendreBasis n r hn p.1 p.2)] with t ht
  change (⇑(∑ j : Fin n, ∑ η : Fin (2 * r + 1),
    (∫ s in gridPt n j.1..gridPt n (j.1 + 1), u s * piecewiseLegendreBasis n r hn j η s) •
      piecewiseLegendreLp n r hn j η) : ℝ → ℝ) t = _
  rw [← Fintype.sum_prod_type fun p : Fin n × Fin (2 * r + 1) ↦
    (∫ s in gridPt n p.1.1..gridPt n (p.1.1 + 1), u s * piecewiseLegendreBasis n r hn p.1 p.2 s) •
      piecewiseLegendreLp n r hn p.1 p.2]
  exact ht.trans (Fintype.sum_prod_type fun p : Fin n × Fin (2 * r + 1) ↦
    (∫ s in gridPt n p.1.1..gridPt n (p.1.1 + 1), u s * piecewiseLegendreBasis n r hn p.1 p.2 s) *
      piecewiseLegendreBasis n r hn p.1 p.2 t)

/-- Almost-everywhere agreement of `orthoProjLInf n r hn (hx.toLp x)` with `orthoProjFun n r hn x`.
-/
theorem orthoProjLInf_toLp_ae_eq (n r : ℕ) (hn : 1 ≤ n) {x : ℝ → ℝ}
    (hx : MeasureTheory.MemLp x ⊤ (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) :
    (orthoProjLInf n r hn (hx.toLp x) : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)]
      orthoProjFun n r hn x := by
  filter_upwards [orthoProjLInf_ae_eq_orthoProjFun n r hn (hx.toLp x)] with t ht
  rw [ht]; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun η _ ↦ ?_
  congr 1; exact intervalIntegral.integral_congr_ae (μ := volume)
    ((ae_uIoc_eq_of_Icc hn j hx.coeFn_toLp).mono fun _ hs hmem ↦ by rw [hs hmem])

private lemma orthoProjLInf_of_mem_piecewisePolySubspace (n r : ℕ) (hn : 1 ≤ n)
    {u : LInf01} (hu : u ∈ piecewisePolySubspace n r hn) : orthoProjLInf n r hn u = u := by
  classical
  have hbasis (k : Fin n) (θ : Fin (2 * r + 1)) :
      orthoProjLInf n r hn (piecewiseLegendreLp n r hn k θ) = piecewiseLegendreLp n r hn k θ := by
    change ∑ j : Fin n, ∑ η : Fin (2 * r + 1),
      (∫ t in gridPt n j.1..gridPt n (j.1 + 1),
        (piecewiseLegendreLp n r hn k θ) t * piecewiseLegendreBasis n r hn j η t) •
        piecewiseLegendreLp n r hn j η = _
    have hint (j : Fin n) (η : Fin (2 * r + 1)) :
        ∫ t in gridPt n j.1..gridPt n (j.1 + 1),
          (piecewiseLegendreLp n r hn k θ) t * piecewiseLegendreBasis n r hn j η t =
        if j = k ∧ η = θ then 1 else 0 := by
      rw [intervalIntegral.integral_congr_ae (μ := volume)
        ((ae_uIoc_eq_of_Icc hn j (memLp_piecewiseLegendreBasis n r hn k θ).coeFn_toLp).mono
          fun _ ht hmem ↦ by rw [piecewiseLegendreLp, ht hmem])]
      by_cases hjk : j = k
      · subst hjk; rw [integral_subInterval_piecewiseLegendreBasis_mul]
        by_cases hηθ : η = θ
        · subst hηθ; simp
        · simp [hηθ, Ne.symm hηθ]
      · have hzero : ∀ t, piecewiseLegendreBasis n r hn k θ t *
            piecewiseLegendreBasis n r hn j η t = 0 := fun t ↦ by
          by_cases htk : t ∈ subIntervalPart n hn k
          · rw [piecewiseLegendreBasis_eq_zero_of_notMem η (Set.disjoint_left.mp
              (pairwiseDisjoint_subIntervalPart hn (Set.mem_univ k) (Set.mem_univ j) (Ne.symm hjk))
              htk), mul_zero]
          · rw [piecewiseLegendreBasis_eq_zero_of_notMem θ htk, zero_mul]
        simp_rw [hzero]; simp [hjk]
    simp_rw [hint]
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ Finset.sum_eq_zero fun η _ ↦ by simp [hjk])
      (fun hk ↦ absurd (Finset.mem_univ k) hk),
      Finset.sum_eq_single θ (fun η _ hηθ ↦ by simp [hηθ])
        (fun hθ ↦ absurd (Finset.mem_univ θ) hθ)]; simp
  obtain ⟨c, hc⟩ := exists_coeffs_of_mem_piecewisePolySubspace n r hn hu
  rw [hc, map_sum]; exact Finset.sum_congr rfl fun p _ ↦ by rw [map_smul, hbasis]

private lemma orthoProjLInf_mem_piecewisePolySubspace (n r : ℕ) (hn : 1 ≤ n) (u : LInf01) :
    orthoProjLInf n r hn u ∈ piecewisePolySubspace n r hn :=
  Submodule.sum_mem _ fun j _ ↦ Submodule.sum_mem _ fun η _ ↦
    Submodule.smul_mem _ _ (piecewiseLegendreLp_mem_piecewisePolySubspace n r hn j η)

/-- Idempotence $P_n^2 = P_n$ of the orthogonal projection on $L^\infty[0, 1]$. -/
theorem orthoProjLInf_idem (n r : ℕ) (hn : 1 ≤ n) :
    orthoProjLInf n r hn * orthoProjLInf n r hn = orthoProjLInf n r hn :=
  ContinuousLinearMap.ext fun u ↦ orthoProjLInf_of_mem_piecewisePolySubspace n r hn
    (orthoProjLInf_mem_piecewisePolySubspace n r hn u)

/-- Range identification $\mathcal{R}(P_n) = \mathcal{X}_n$. -/
theorem range_orthoProjLInf (n r : ℕ) (hn : 1 ≤ n) :
    LinearMap.range (orthoProjLInf n r hn).toLinearMap = piecewisePolySubspace n r hn :=
  le_antisymm (by rintro _ ⟨u, rfl⟩; exact orthoProjLInf_mem_piecewisePolySubspace n r hn u)
    (fun u hu ↦ ⟨u, orthoProjLInf_of_mem_piecewisePolySubspace n r hn hu⟩)

/-- Uniform operator norm bound $\|P_n\| \le 2(2r + 1)^2$ ((8)). -/
theorem norm_orthoProjLInf_le (n r : ℕ) (hn : 1 ≤ n) :
    ‖orthoProjLInf n r hn‖ ≤ 2 * (2 * (r : ℝ) + 1) ^ 2 :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Subinterval polynomial orthogonality $\int_{t_j}^{t_{j+1}} (x(t) - P_n x(t)) p(t)\, dt = 0$
for all polynomials $p$ of degree at most $2r$. -/
theorem integral_sub_orthoProjFun_mul_eval (n r : ℕ) (hn : 1 ≤ n) (j : Fin n)
    {x : ℝ → ℝ} (hx : IntervalIntegrable x MeasureTheory.volume (gridPt n j.1) (gridPt n (j.1 + 1)))
    {p : ℝ[X]} (hp : p.natDegree ≤ 2 * r) :
    ∫ t in gridPt n j.1..gridPt n (j.1 + 1), (x t - orthoProjFun n r hn x t) * p.eval t = 0 := by
  have hle := (gridPt_lt_succ hn j.1).le
  rw [intervalIntegral.integral_of_le hle, setIntegral_congr_fun measurableSet_Ioc
      (g := fun t ↦ (x t - subOrthoProjFun n r hn j x t) * p.eval t)
      (fun t ht ↦ by dsimp only; rw [orthoProjFun_eq_subOrthoProjFun x
        (Ioc_subset_subIntervalPart hn j ht)]),
    ← intervalIntegral.integral_of_le hle, integral_comp_affineFromUnit hn j]
  simp_rw [subOrthoProjFun_eq_legendreProj, affineToUnit_affineFromUnit hn j]
  let L : ℝ[X] := Polynomial.C (gridPt n j.1) + Polynomial.C (meshStep n) * Polynomial.X
  have hL_deg : L.natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans
    (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  have hcomp_deg : (p.comp L).natDegree ≤ 2 * r :=
    Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul_left p.natDegree hL_deg).trans (by omega))
  have hy_int : IntervalIntegrable (fun u ↦ x (affineFromUnit n j u)) volume 0 1 := by
    have h1 := (hx.comp_add_left (gridPt n j.1)).comp_mul_right (c := meshStep n)
    rw [sub_self, zero_div, gridPt_succ, add_sub_cancel_left, div_self (meshStep_pos hn).ne'] at h1
    exact h1
  simp_rw [show ∀ u : ℝ, p.eval (affineFromUnit n j u) = (p.comp L).eval u from fun u ↦ by
    simp [L, affineFromUnit, Polynomial.eval_comp, mul_comm u (meshStep n)]]
  rw [Polynomial.integral_sub_legendreProj_mul_eval hy_int (degree_lt_of_natDegree_le hcomp_deg),
    mul_zero]

private lemma abs_legendreProj_le_on_Icc (m : ℕ) {g : ℝ → ℝ} {M : ℝ}
    (hM : ∀ u ∈ Set.Icc (0 : ℝ) 1, |g u| ≤ M) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    |Polynomial.legendreProj m g u| ≤ (2 * (m : ℝ) + 1) ^ 2 * M := by
  have hM_nn : 0 ≤ M := (abs_nonneg (g 0)).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  rw [Polynomial.legendreProj_apply]
  have hterm (k : ℕ) (hk : k ∈ Finset.range m) :
      |Polynomial.legendreCoeff g k * Polynomial.shiftedLegendreOrthonormal k u| ≤
        (2 * (m : ℝ) + 1) * M := by
    have hk_lt : k < m := Finset.mem_range.mp hk
    rw [abs_mul, Polynomial.legendreCoeff_def]
    have hc_le : |∫ s in (0 : ℝ)..1, g s * Polynomial.shiftedLegendreOrthonormal k s| ≤
        M * Real.sqrt (2 * (k : ℝ) + 1) := by
      rw [← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := M * Real.sqrt (2 * (k : ℝ) + 1)) fun s hs ↦ ?_).trans_eq ?_
      · rw [Set.uIoc_of_le zero_le_one] at hs
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hM s (Set.Ioc_subset_Icc_self hs))
          (Polynomial.abs_shiftedLegendreOrthonormal_le k (Set.Ioc_subset_Icc_self hs))
          (abs_nonneg _) hM_nn
      · simp
    refine (mul_le_mul hc_le (Polynomial.abs_shiftedLegendreOrthonormal_le k hu)
      (abs_nonneg _) (by positivity)).trans ?_
    rw [mul_assoc, Real.mul_self_sqrt (by positivity), mul_comm]
    have hk_le : (k : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hk_lt.le
    nlinarith [hM_nn]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m; nlinarith [sq_nonneg (m : ℝ)]

/-- Local subinterval Jackson error estimate (9) for $P_{n,j} x$ on $\Delta_j$. -/
theorem exists_subOrthoProj_error_const (r β : ℕ) (hβ1 : 1 ≤ β) (hβ2 : β ≤ 2 * r + 1) :
    ∃ C₃ > 0, ∀ (n : ℕ) (hn : 1 ≤ n) (x : ℝ → ℝ),
      ContDiffOn ℝ β x (Set.Icc (0 : ℝ) 1) →
      ∀ j : Fin n, ∀ t ∈ subInterval n j,
        |x t - subOrthoProjFun n r hn j x t| ≤
          C₃ * sSup ((fun s ↦ |iteratedDerivWithin β x (Set.Icc (0 : ℝ) 1) s|) ''
            subInterval n j) * (meshStep n) ^ β := by
  obtain ⟨C_J, hCJ_pos, hCJ⟩ := exists_jackson_poly_unit r β hβ1 hβ2
  let K : ℝ := 1 + (2 * ((2 * r + 1 : ℕ) : ℝ) + 1) ^ 2
  refine ⟨K * C_J, mul_pos (by positivity) hCJ_pos, fun n hn x hx j t ht ↦ ?_⟩
  let y : ℝ → ℝ := fun u ↦ x (affineFromUnit n j u)
  have hy_cd : ContDiffOn ℝ β y (Set.Icc (0 : ℝ) 1) :=
    hx.comp (contDiff_const.add (contDiff_id.mul contDiff_const)).contDiffOn
      (fun u hu ↦ affineFromUnit_mem_Icc hn j hu)
  obtain ⟨p, hp_deg, hp⟩ := hCJ y hy_cd
  have hu : affineToUnit n j t ∈ Set.Icc (0 : ℝ) 1 := (affineToUnit_mem_Icc_iff hn j).mpr ht
  have hlin : Polynomial.legendreProj (2 * r + 1) y (affineToUnit n j t) -
      p.eval (affineToUnit n j t) =
      Polynomial.legendreProj (2 * r + 1) (fun s ↦ y s - p.eval s) (affineToUnit n j t) := by
    rw [← Polynomial.legendreProj_eval_eq_of_degree_lt (degree_lt_of_natDegree_le hp_deg)
      (affineToUnit n j t), Polynomial.legendreProj_apply, Polynomial.legendreProj_apply,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← sub_mul, Polynomial.legendreCoeff_def, Polynomial.legendreCoeff_def,
      Polynomial.legendreCoeff_def,
      ← intervalIntegral.integral_sub (f := fun s ↦ y s * Polynomial.shiftedLegendreOrthonormal m s)
        (g := fun s ↦ p.eval s * Polynomial.shiftedLegendreOrthonormal m s)
        ((hy_cd.continuousOn.mul (Polynomial.continuous_shiftedLegendreOrthonormal
          m).continuousOn).intervalIntegrable_of_Icc zero_le_one)
        ((p.continuous.continuousOn.mul (Polynomial.continuous_shiftedLegendreOrthonormal
          m).continuousOn).intervalIntegrable_of_Icc zero_le_one)]
    congr 1; exact intervalIntegral.integral_congr fun s _ ↦ by ring
  rw [subOrthoProjFun_eq_legendreProj,
    show x t = y (affineToUnit n j t) by dsimp only [y]; rw [affineFromUnit_affineToUnit hn j t]]
  have htri : |y (affineToUnit n j t) - Polynomial.legendreProj (2 * r + 1) y
      (affineToUnit n j t)| ≤
      |y (affineToUnit n j t) - p.eval (affineToUnit n j t)| +
        |Polynomial.legendreProj (2 * r + 1) (fun s ↦ y s - p.eval s) (affineToUnit n j t)| := by
    rw [← hlin, abs_sub_comm (Polynomial.legendreProj (2 * r + 1) y _) _]; exact abs_sub_le _ _ _
  have hstep1 : |y (affineToUnit n j t) - Polynomial.legendreProj (2 * r + 1) y
      (affineToUnit n j t)| ≤
      (K * C_J) * sSup ((fun s ↦ |iteratedDerivWithin β y (Set.Icc (0 : ℝ) 1) s|) ''
        Set.Icc (0 : ℝ) 1) :=
    htri.trans ((add_le_add (hp _ hu) (abs_legendreProj_le_on_Icc (2 * r + 1) hp hu)).trans_eq
      (by dsimp only [K]; ring))
  exact hstep1.trans ((mul_le_mul_of_nonneg_left
    (sSup_iteratedDerivWithin_affineFromUnit_le hn j hx)
    (mul_nonneg (by positivity) hCJ_pos.le)).trans_eq (by ring))

/-- Subinterval-cell and global $[0, 1]$ Jackson error estimates (9)
and (10) for $P_n x$. -/
theorem exists_orthoProj_error_const (r β : ℕ) (hβ1 : 1 ≤ β) (hβ2 : β ≤ 2 * r + 1) :
    ∃ C₃ > 0, ∀ (n : ℕ) (hn : 1 ≤ n) (x : ℝ → ℝ),
      ContDiffOn ℝ β x (Set.Icc (0 : ℝ) 1) →
      (∀ j : Fin n, ∀ t ∈ subIntervalPart n hn j,
        |x t - orthoProjFun n r hn x t| ≤
          C₃ * sSup ((fun s ↦ |iteratedDerivWithin β x (Set.Icc (0 : ℝ) 1) s|) ''
            subInterval n j) * (meshStep n) ^ β) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        |x t - orthoProjFun n r hn x t| ≤
          C₃ * sSup ((fun s ↦ |iteratedDerivWithin β x (Set.Icc (0 : ℝ) 1) s|) ''
            Set.Icc (0 : ℝ) 1) * (meshStep n) ^ β) := by
  obtain ⟨C₃, hC₃_pos, hC₃⟩ := exists_subOrthoProj_error_const r β hβ1 hβ2
  refine ⟨C₃, hC₃_pos, fun n hn x hx ↦ ?_⟩
  have hpart : ∀ j : Fin n, ∀ t ∈ subIntervalPart n hn j,
      |x t - orthoProjFun n r hn x t| ≤
        C₃ * sSup ((fun s ↦ |iteratedDerivWithin β x (Set.Icc (0 : ℝ) 1) s|) ''
          subInterval n j) * (meshStep n) ^ β := fun j t ht ↦ by
    rw [orthoProjFun_eq_subOrthoProjFun x ht]
    exact hC₃ n hn x hx j t (subIntervalPart_subset_subInterval hn j ht)
  refine ⟨hpart, fun t ht ↦ ?_⟩
  obtain ⟨j, hj, -⟩ := exists_unique_mem_subIntervalPart hn ht
  exact (hpart j t hj).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sSup_iteratedDerivWithin_subInterval_le hn j hx) hC₃_pos.le)
    (pow_nonneg (meshStep_nonneg n) β))

/-- Global $L^\infty[0, 1]$ operator-space Jackson error bound (10) for $P_n$. -/
theorem exists_orthoProjLInf_error_const (r β : ℕ) (hβ1 : 1 ≤ β) (hβ2 : β ≤ 2 * r + 1) :
    ∃ C₃ > 0, ∀ (n : ℕ) (hn : 1 ≤ n) (x : ℝ → ℝ)
      (_hx : ContDiffOn ℝ β x (Set.Icc (0 : ℝ) 1))
      (hx_mem : MeasureTheory.MemLp x ⊤ (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))),
      ‖hx_mem.toLp x - orthoProjLInf n r hn (hx_mem.toLp x)‖ ≤
        C₃ * sSup ((fun s ↦ |iteratedDerivWithin β x (Set.Icc (0 : ℝ) 1) s|) ''
          Set.Icc (0 : ℝ) 1) * (meshStep n) ^ β := by
  obtain ⟨C₃, hC₃_pos, hC₃⟩ := exists_orthoProj_error_const r β hβ1 hβ2
  refine ⟨C₃, hC₃_pos, fun n hn x hx hx_mem ↦
    Lp.norm_top_le_of_ae_bound (mul_nonneg (mul_nonneg hC₃_pos.le
      (sSup_iteratedDerivWithin_nonneg hx)) (pow_nonneg (meshStep_nonneg n) β)) ?_⟩
  filter_upwards [Lp.coeFn_sub (hx_mem.toLp x) (orthoProjLInf n r hn (hx_mem.toLp x)),
    hx_mem.coeFn_toLp, orthoProjLInf_toLp_ae_eq n r hn hx_mem,
    ae_restrict_mem measurableSet_Icc] with t hsub hx_coe hp_coe ht_mem
  rw [Real.norm_eq_abs, hsub, Pi.sub_apply, hx_coe, hp_coe]; exact (hC₃ n hn x hx).2 t ht_mem

end OrthogonalProjection

section L2OrthogonalProjection

private lemma memLp_two_of_memLp_top_Icc {f : ℝ → ℝ}
    (hf : MeasureTheory.MemLp f ⊤ (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) :
    MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have : IsFiniteMeasure (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc]
        exact ENNReal.ofReal_lt_top⟩
  exact hf.mono_exponent le_top

/-- The piecewise polynomial subspace $\mathcal{X}_n \le L^2([0, 1])$ (`SKS-GR-ASR_v3.tex`,
lines 264, 271). -/
@[nolint defsWithUnderscore]
def piecewisePolySubspaceL2 (n r : ℕ) (hn : 1 ≤ n) :
    Submodule ℝ (MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) where
  carrier := { u | ∀ j : Fin n, ∃ p : ℝ[X], p.natDegree ≤ 2 * r ∧
    (u : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (gridPt n j.1) (gridPt n (j.1 + 1)))]
      fun t ↦ p.eval t }
  zero_mem' j := ⟨0, by simp, Filter.Eventually.mono (ae_mono (Measure.restrict_mono
    ((Ioo_subset_subIntervalPart hn j).trans (subIntervalPart_subset_Icc hn j)) le_rfl)
    (Lp.coeFn_zero ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)))) fun _ ht ↦ by
      simpa using ht⟩
  add_mem' {u v} hu hv j := by
    obtain ⟨p, hp_deg, hp_ae⟩ := hu j; obtain ⟨q, hq_deg, hq_ae⟩ := hv j
    refine ⟨p + q, (Polynomial.natDegree_add_le p q).trans (max_le hp_deg hq_deg), ?_⟩
    filter_upwards [ae_mono (Measure.restrict_mono ((Ioo_subset_subIntervalPart hn j).trans
      (subIntervalPart_subset_Icc hn j)) le_rfl) (Lp.coeFn_add u v), hp_ae, hq_ae] with t h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, Polynomial.eval_add]
  smul_mem' c {u} hu j := by
    obtain ⟨p, hp_deg, hp_ae⟩ := hu j
    refine ⟨Polynomial.C c * p, (Polynomial.natDegree_C_mul_le c p).trans hp_deg, ?_⟩
    filter_upwards [ae_mono (Measure.restrict_mono ((Ioo_subset_subIntervalPart hn j).trans
      (subIntervalPart_subset_Icc hn j)) le_rfl) (Lp.coeFn_smul c u), hp_ae] with t h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, Polynomial.eval_mul, Polynomial.eval_C]

/-- The basis element `piecewiseLegendreBasis n r hn j η` as an element of $L^2([0, 1])$. -/
@[nolint defsWithUnderscore]
def piecewiseLegendreL2 (n r : ℕ) (hn : 1 ≤ n) (j : Fin n) (η : Fin (2 * r + 1)) :
    MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  (memLp_two_of_memLp_top_Icc (memLp_piecewiseLegendreBasis n r hn j η)).toLp
    (piecewiseLegendreBasis n r hn j η)

private lemma coeFn_sum_smul_toLp_two {α : Type*} [Fintype α] (c : α → ℝ)
    (g : α → ℝ → ℝ) (hg : ∀ a, MemLp (g a) 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    (⇑(∑ a : α, c a • (hg a).toLp (g a)) : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
      fun t ↦ ∑ a : α, c a * g a t := by
  classical
  suffices ∀ s : Finset α, (⇑(∑ a ∈ s, c a • (hg a).toLp (g a)) : ℝ → ℝ) =ᵐ[
      volume.restrict (Set.Icc (0 : ℝ) 1)] fun t ↦ ∑ a ∈ s, c a * g a t from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (Lp.coeFn_zero ℝ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))).mono fun _ ht ↦ by
      simpa using ht
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (c a • (hg a).toLp (g a)) (∑ i ∈ s, c i • (hg i).toLp (g i)),
      Lp.coeFn_smul (c a) ((hg a).toLp (g a)), (hg a).coeFn_toLp, ih] with t h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul, h3, h4]

private lemma inner_piecewiseLegendreL2_eq_integral (n r : ℕ) (hn : 1 ≤ n)
    (u : L2_01) (j : Fin n) (η : Fin (2 * r + 1)) :
    ⟪piecewiseLegendreL2 n r hn j η, u⟫_ℝ =
      ∫ t in gridPt n j.1..gridPt n (j.1 + 1), u t * piecewiseLegendreBasis n r hn j η t := by
  rw [L2.inner_def]
  have h1 : (fun t ↦ ⟪(piecewiseLegendreL2 n r hn j η) t, u t⟫_ℝ) =ᵐ[
      volume.restrict (Set.Icc (0 : ℝ) 1)]
      fun t ↦ u t * piecewiseLegendreBasis n r hn j η t := by
    filter_upwards [(memLp_two_of_memLp_top_Icc
        (memLp_piecewiseLegendreBasis n r hn j η)).coeFn_toLp] with t ht
    rw [piecewiseLegendreL2, ht]; rfl
  rw [integral_congr_ae h1]
  have hIcc :
      IntegrableOn (fun t ↦ u t * piecewiseLegendreBasis n r hn j η t) (Set.Icc (0 : ℝ) 1) :=
    (L2.integrable_inner u (piecewiseLegendreL2 n r hn j η)).congr <| by
      filter_upwards [(memLp_two_of_memLp_top_Icc
          (memLp_piecewiseLegendreBasis n r hn j η)).coeFn_toLp] with t ht
      change ⟪u t, (piecewiseLegendreL2 n r hn j η) t⟫_ℝ = _
      rw [piecewiseLegendreL2, ht]; change piecewiseLegendreBasis n r hn j η t * u t = _
      rw [mul_comm]
  change (∫ t in Set.Icc (0 : ℝ) 1, u t * piecewiseLegendreBasis n r hn j η t) = _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hsupp : ∀ t, t ∉ subIntervalPart n hn j →
      u t * piecewiseLegendreBasis n r hn j η t = 0 := fun t ht ↦ by
    rw [piecewiseLegendreBasis_eq_zero_of_notMem η ht, mul_zero]
  exact integral_Icc_eq_subInterval_of_support hn j hIcc hsupp

/-- Orthonormality of `{piecewiseLegendreL2}` in $L^2([0, 1])$ (`SKS-GR-ASR_v3.tex`, line 299). -/
theorem inner_piecewiseLegendreL2 (n r : ℕ) (hn : 1 ≤ n)
    (j k : Fin n) (η θ : Fin (2 * r + 1)) :
    ⟪piecewiseLegendreL2 n r hn j η, piecewiseLegendreL2 n r hn k θ⟫_ℝ =
      if j = k ∧ η = θ then 1 else 0 := by
  rw [L2.inner_def]
  have h1 : (fun t ↦ ⟪(piecewiseLegendreL2 n r hn j η) t,
      (piecewiseLegendreL2 n r hn k θ) t⟫_ℝ) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
      fun t ↦ piecewiseLegendreBasis n r hn j η t * piecewiseLegendreBasis n r hn k θ t := by
    filter_upwards [(memLp_two_of_memLp_top_Icc
        (memLp_piecewiseLegendreBasis n r hn j η)).coeFn_toLp,
      (memLp_two_of_memLp_top_Icc
        (memLp_piecewiseLegendreBasis n r hn k θ)).coeFn_toLp] with t hj hk
    change (piecewiseLegendreL2 n r hn k θ) t * (piecewiseLegendreL2 n r hn j η) t = _
    rw [piecewiseLegendreL2, piecewiseLegendreL2, hj, hk, mul_comm]
  rw [integral_congr_ae h1]
  change (∫ t in Set.Icc (0 : ℝ) 1,
    piecewiseLegendreBasis n r hn j η t * piecewiseLegendreBasis n r hn k θ t) = _
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  exact integral_piecewiseLegendreBasis_mul n r hn j k η θ

private lemma piecewiseLegendreL2_mem_piecewisePolySubspaceL2 (n r : ℕ) (hn : 1 ≤ n)
    (j : Fin n) (η : Fin (2 * r + 1)) :
    piecewiseLegendreL2 n r hn j η ∈ piecewisePolySubspaceL2 n r hn := fun k ↦ by
  have hsub := (Ioo_subset_subIntervalPart hn k).trans (subIntervalPart_subset_Icc hn k)
  by_cases hjk : k = j
  · subst hjk
    let q : ℝ[X] := Polynomial.C ((1 / Real.sqrt (meshStep n)) * Real.sqrt (2 * (η.1 : ℝ) + 1)) *
      (Polynomial.legendre η.1).comp
        (Polynomial.C (2 / meshStep n) * (Polynomial.X - Polynomial.C (gridPt n k.1)) - 1)
    have hlin : (Polynomial.C (2 / meshStep n) *
        (Polynomial.X - Polynomial.C (gridPt n k.1)) - 1).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le ((Polynomial.natDegree_C_mul_le _ _).trans
        (by rw [Polynomial.natDegree_X_sub_C])) (by simp))
    refine ⟨q, (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_comp_le.trans
      (by rw [Polynomial.natDegree_legendre]; exact (Nat.mul_le_mul_left η.1 hlin).trans
            (by omega))), ?_⟩
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl)
      (memLp_two_of_memLp_top_Icc (memLp_piecewiseLegendreBasis n r hn k η)).coeFn_toLp,
      ae_restrict_mem measurableSet_Ioo] with t ht_coe ht_mem
    rw [piecewiseLegendreL2, ht_coe, piecewiseLegendreBasis_eq_of_mem_subIntervalPart η
      (Ioo_subset_subIntervalPart hn k ht_mem), Polynomial.shiftedLegendreOrthonormal_apply]
    simp only [q, affineToUnit, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
    rw [show 2 * ((t - gridPt n k.1) / meshStep n) - 1 =
      2 / meshStep n * (t - gridPt n k.1) - 1 by ring, mul_assoc]
  · refine ⟨0, by simp, ?_⟩
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl)
      (memLp_two_of_memLp_top_Icc (memLp_piecewiseLegendreBasis n r hn j η)).coeFn_toLp,
      ae_restrict_mem measurableSet_Ioo] with t ht_coe ht_mem
    rw [piecewiseLegendreL2, ht_coe, piecewiseLegendreBasis_eq_zero_of_notMem η
      (Set.disjoint_left.mp (pairwiseDisjoint_subIntervalPart hn (Set.mem_univ k)
        (Set.mem_univ j) hjk) (Ioo_subset_subIntervalPart hn k ht_mem)), Polynomial.eval_zero]

private lemma exists_coeffs_of_mem_piecewisePolySubspaceL2 (n r : ℕ) (hn : 1 ≤ n)
    {u : L2_01} (hu : u ∈ piecewisePolySubspaceL2 n r hn) :
    ∃ c : Fin n × Fin (2 * r + 1) → ℝ,
      u = ∑ p : Fin n × Fin (2 * r + 1), c p • piecewiseLegendreL2 n r hn p.1 p.2 := by
  classical
  have h_ex : ∀ j : Fin n, ∃ d : ℕ → ℝ,
      (u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo (gridPt n j.1) (gridPt n (j.1 + 1)))]
        fun t ↦ ∑ η : Fin (2 * r + 1),
          (Real.sqrt (meshStep n) * d η.1) * piecewiseLegendreBasis n r hn j η t := fun j ↦ by
    obtain ⟨p, hp_deg, hp_ae⟩ := hu j
    let L : ℝ[X] := Polynomial.C (gridPt n j.1) + Polynomial.C (meshStep n) * Polynomial.X
    have hL_deg : L.natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
    have hcomp_deg : (p.comp L).natDegree ≤ 2 * r := Polynomial.natDegree_comp_le.trans
      ((Nat.mul_le_mul_left p.natDegree hL_deg).trans (by omega))
    obtain ⟨d, hd⟩ := Polynomial.exists_eq_sum_shiftedLegendreOrthonormal
      (degree_lt_of_natDegree_le hcomp_deg)
    refine ⟨d, ?_⟩
    filter_upwards [hp_ae, ae_restrict_mem measurableSet_Ioo] with t ht_ae ht_mem
    have hev : p.eval t = (p.comp L).eval (affineToUnit n j t) := by
      simp only [L, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_mul, Polynomial.eval_X, mul_comm (meshStep n)]
      exact congrArg p.eval (affineFromUnit_affineToUnit hn j t).symm
    rw [ht_ae, hev, hd, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    rw [piecewiseLegendreBasis_eq_of_mem_subIntervalPart η (Ioo_subset_subIntervalPart hn j ht_mem)]
    have hsq : Real.sqrt (meshStep n) ≠ 0 := (Real.sqrt_pos.mpr (meshStep_pos hn)).ne'
    field_simp [hsq]
  choose d hd using h_ex
  let c : Fin n × Fin (2 * r + 1) → ℝ := fun p ↦ Real.sqrt (meshStep n) * d p.1 p.2.1
  refine ⟨c, Lp.ext_iff.mpr (ae_eq_Icc_of_forall_Ioo hn fun j ↦ ?_)⟩
  filter_upwards [hd j, ae_mono (Measure.restrict_mono
      ((Ioo_subset_subIntervalPart hn j).trans (subIntervalPart_subset_Icc hn j)) le_rfl)
      (coeFn_sum_smul_toLp_two c (fun p ↦ piecewiseLegendreBasis n r hn p.1 p.2)
        (fun p ↦ memLp_two_of_memLp_top_Icc (memLp_piecewiseLegendreBasis n r hn p.1 p.2))),
    ae_restrict_mem measurableSet_Ioo] with t ht_u ht_sum ht_mem
  simp only [piecewiseLegendreL2]; rw [ht_sum, ht_u, Fintype.sum_prod_type]
  exact (sum_subIntervalPart_eq_single hn j (Ioo_subset_subIntervalPart hn j ht_mem)
    (fun k ↦ ∑ η : Fin (2 * r + 1), c (k, η) * piecewiseLegendreBasis n r hn k η t)
    (fun k hnot ↦ Finset.sum_eq_zero fun η _ ↦ by
      rw [piecewiseLegendreBasis_eq_zero_of_notMem η hnot, mul_zero])).symm

/-- The $L^2([0, 1])$-orthogonal projection $P_n : L^2([0, 1]) \toL[\mathbb{R}] L^2([0, 1])$
onto $\mathcal{X}_n$ (`SKS-GR-ASR_v3.tex`, lines 266, 271--315). -/
@[nolint defsWithUnderscore]
def orthoProjL2 (n r : ℕ) (hn : 1 ≤ n) :
    MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) →L[ℝ]
      MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  ∑ j : Fin n, ∑ η : Fin (2 * r + 1),
    (innerSL ℝ (piecewiseLegendreL2 n r hn j η)).smulRight (piecewiseLegendreL2 n r hn j η)

theorem orthoProjL2_apply (n r : ℕ) (hn : 1 ≤ n)
    (u : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))) :
    orthoProjL2 n r hn u =
      ∑ j : Fin n, ∑ η : Fin (2 * r + 1),
        ⟪piecewiseLegendreL2 n r hn j η, u⟫_ℝ • piecewiseLegendreL2 n r hn j η := by
  simp only [orthoProjL2, sum_apply, ContinuousLinearMap.smulRight_apply]
  rfl

private lemma orthoProjL2_mem_piecewisePolySubspaceL2 (n r : ℕ) (hn : 1 ≤ n) (u : L2_01) :
    orthoProjL2 n r hn u ∈ piecewisePolySubspaceL2 n r hn := by
  rw [orthoProjL2_apply]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.sum_mem _ fun η _ ↦
    Submodule.smul_mem _ _ (piecewiseLegendreL2_mem_piecewisePolySubspaceL2 n r hn j η)

private lemma orthoProjL2_of_mem_piecewisePolySubspaceL2 (n r : ℕ) (hn : 1 ≤ n)
    {u : L2_01} (hu : u ∈ piecewisePolySubspaceL2 n r hn) : orthoProjL2 n r hn u = u := by
  classical
  have hbasis (k : Fin n) (θ : Fin (2 * r + 1)) :
      orthoProjL2 n r hn (piecewiseLegendreL2 n r hn k θ) = piecewiseLegendreL2 n r hn k θ := by
    rw [orthoProjL2_apply]
    simp_rw [inner_piecewiseLegendreL2]
    rw [Finset.sum_eq_single k
        (fun j _ hjk ↦ Finset.sum_eq_zero fun η _ ↦ by
          simp only [hjk, false_and, ↓reduceIte, zero_smul])
        (fun hk ↦ absurd (Finset.mem_univ k) hk),
      Finset.sum_eq_single θ
        (fun η _ hηθ ↦ by
          simp only [hηθ, and_false, ↓reduceIte, zero_smul])
        (fun hθ ↦ absurd (Finset.mem_univ θ) hθ)]
    simp
  obtain ⟨c, hc⟩ := exists_coeffs_of_mem_piecewisePolySubspaceL2 n r hn hu
  rw [hc, map_sum]; exact Finset.sum_congr rfl fun p _ ↦ by rw [map_smul, hbasis]

/-- Idempotence $P_n^2 = P_n$ of the $L^2([0, 1])$ orthogonal projection. -/
theorem orthoProjL2_idem (n r : ℕ) (hn : 1 ≤ n) :
    orthoProjL2 n r hn * orthoProjL2 n r hn = orthoProjL2 n r hn :=
  ContinuousLinearMap.ext fun u ↦ orthoProjL2_of_mem_piecewisePolySubspaceL2 n r hn
    (orthoProjL2_mem_piecewisePolySubspaceL2 n r hn u)

/-- Range identification $\mathcal{R}(P_n) = \mathcal{X}_n$ in $L^2([0, 1])$. -/
theorem range_orthoProjL2 (n r : ℕ) (hn : 1 ≤ n) :
    LinearMap.range (orthoProjL2 n r hn).toLinearMap = piecewisePolySubspaceL2 n r hn :=
  le_antisymm (by rintro _ ⟨u, rfl⟩; exact orthoProjL2_mem_piecewisePolySubspaceL2 n r hn u)
    (fun u hu ↦ ⟨u, orthoProjL2_of_mem_piecewisePolySubspaceL2 n r hn hu⟩)

/-- $L^2([0, 1])$ orthogonality $\langle u - P_n u, v \rangle = 0$ for all $v \in \mathcal{X}_n$. -/
theorem inner_sub_orthoProjL2_eq_zero (n r : ℕ) (hn : 1 ≤ n)
    (u : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)))
    {v : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))}
    (hv : v ∈ piecewisePolySubspaceL2 n r hn) :
    ⟪u - orthoProjL2 n r hn u, v⟫_ℝ = 0 := by
  classical
  have hbasis (k : Fin n) (θ : Fin (2 * r + 1)) :
      ⟪u - orthoProjL2 n r hn u, piecewiseLegendreL2 n r hn k θ⟫_ℝ = 0 := by
    rw [inner_sub_left, orthoProjL2_apply, sum_inner]
    simp_rw [sum_inner, real_inner_smul_left, inner_piecewiseLegendreL2]
    have hsum :
        (∑ j : Fin n, ∑ η : Fin (2 * r + 1),
          ⟪piecewiseLegendreL2 n r hn j η, u⟫_ℝ * (if j = k ∧ η = θ then 1 else 0)) =
        ⟪piecewiseLegendreL2 n r hn k θ, u⟫_ℝ := by
      rw [Finset.sum_eq_single k (fun j _ hjk ↦ Finset.sum_eq_zero fun η _ ↦ by simp [hjk])
        (fun hk ↦ absurd (Finset.mem_univ k) hk),
        Finset.sum_eq_single θ (fun η _ hηθ ↦ by simp [hηθ])
          (fun hθ ↦ absurd (Finset.mem_univ θ) hθ)]
      simp
    rw [hsum, real_inner_comm u, sub_self]
  obtain ⟨c, hc⟩ := exists_coeffs_of_mem_piecewisePolySubspaceL2 n r hn hv
  rw [hc, inner_sum]
  exact Finset.sum_eq_zero fun p _ ↦ by rw [real_inner_smul_right, hbasis, mul_zero]

/-- Contraction bound $\|P_n\|_{L^2 \to L^2} \le 1$. -/
theorem norm_orthoProjL2_le_one (n r : ℕ) (hn : 1 ≤ n) :
    ‖orthoProjL2 n r hn‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
  rw [one_mul]
  have horth : ⟪u - orthoProjL2 n r hn u, orthoProjL2 n r hn u⟫_ℝ = 0 :=
    inner_sub_orthoProjL2_eq_zero n r hn u (orthoProjL2_mem_piecewisePolySubspaceL2 n r hn u)
  have hpyth : ‖u - orthoProjL2 n r hn u‖ ^ 2 + ‖orthoProjL2 n r hn u‖ ^ 2 = ‖u‖ ^ 2 := by
    have h := norm_add_sq_real (u - orthoProjL2 n r hn u) (orthoProjL2 n r hn u)
    rw [sub_add_cancel, horth, mul_zero, add_zero] at h
    exact h.symm
  have hsq : ‖orthoProjL2 n r hn u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    linarith [sq_nonneg ‖u - orthoProjL2 n r hn u‖]
  exact le_of_sq_le_sq hsq (norm_nonneg u)

/-- Compatibility between $L^2([0, 1])$ and $L^\infty([0, 1])$ orthogonal projections:
`(orthoProjL2 n r hn u₂)` agrees a.e. with `(orthoProjLInf n r hn u_∞)` whenever `u₂ = u_∞` a.e.
(`SKS-GR-ASR_v3.tex`, line 266). -/
theorem orthoProjL2_ae_eq_orthoProjLInf (n r : ℕ) (hn : 1 ≤ n)
    {u_inf : MeasureTheory.Lp ℝ ⊤ (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))}
    {u_l2 : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1))}
    (hae : (u_l2 : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)]
      (u_inf : ℝ → ℝ)) :
    (orthoProjL2 n r hn u_l2 : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)]
      (orthoProjLInf n r hn u_inf : ℝ → ℝ) := by
  let c : Fin n × Fin (2 * r + 1) → ℝ := fun p ↦
    ∫ t in gridPt n p.1.1..gridPt n (p.1.1 + 1),
      (u_inf : ℝ → ℝ) t * piecewiseLegendreBasis n r hn p.1 p.2 t
  have hc_eq (j : Fin n) (η : Fin (2 * r + 1)) :
      ⟪piecewiseLegendreL2 n r hn j η, u_l2⟫_ℝ = c (j, η) := by
    rw [inner_piecewiseLegendreL2_eq_integral]
    refine intervalIntegral.integral_congr_ae ?_
    exact (ae_uIoc_eq_of_Icc hn j hae).mono fun t ht hmem ↦ by rw [ht hmem]
  have h2_ae : (orthoProjL2 n r hn u_l2 : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
      fun t ↦ ∑ p : Fin n × Fin (2 * r + 1), c p * piecewiseLegendreBasis n r hn p.1 p.2 t := by
    have hsum : orthoProjL2 n r hn u_l2 =
        ∑ p : Fin n × Fin (2 * r + 1), c p • piecewiseLegendreL2 n r hn p.1 p.2 := by
      rw [orthoProjL2_apply, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun η _ ↦ by rw [hc_eq j η]
    rw [hsum]
    exact coeFn_sum_smul_toLp_two c (fun p ↦ piecewiseLegendreBasis n r hn p.1 p.2)
      (fun p ↦ memLp_two_of_memLp_top_Icc (memLp_piecewiseLegendreBasis n r hn p.1 p.2))
  have hinf_ae : (orthoProjLInf n r hn u_inf : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
      fun t ↦ ∑ p : Fin n × Fin (2 * r + 1), c p * piecewiseLegendreBasis n r hn p.1 p.2 t := by
    filter_upwards [orthoProjLInf_ae_eq_orthoProjFun n r hn u_inf] with t ht
    rw [ht, orthoProjFun, Fintype.sum_prod_type]
  exact h2_ae.trans hinf_ae.symm

end L2OrthogonalProjection


end Papers.arxiv_2602_16191

end

end
