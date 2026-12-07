module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Klazar, "Thomassen's proof and
   Filippov's proof of the Weak Jordan Theorem", arXiv:2604.04296 (v4),
   https://arxiv.org/abs/2604.04296. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_04296.Basic

import Mathlib.Analysis.Convex.Segment
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2604_04296.Auxiliary
import Papers.arxiv_2604_04296.FilippovParity

/-!
# Filippov's Proof of the Weak Jordan Theorem (Step 3)

Formalization of Section 3, Step 3 of Martin Klazar's *"Thomassen's proof and Filippov's proof of
the Weak Jordan Theorem"* (`arXiv:2604.04296v4`), establishing the Weak Jordan Theorem directly
from Filippov's mod-2 parity invariant:

- Every circuit `f` on `[a, b]` admits two distinct points `c, d ∈ (intervalImage f a b)ᶜ` such
  that every piecewise-linear map `g` on `[a', b']` joining `c` to `d` meets `intervalImage f a b`
  (`exists_separated_points_compl_circuit_filippov`).
- Consequently, the complement `(intervalImage f a b)ᶜ` of any circuit is disconnected
  (`weak_jordan_theorem_filippov`) and cut by two open sets (`exists_cuts_compl_circuit_filippov`).

## Main declarations

- `Papers.arxiv_2604_04296.exists_separated_points_compl_circuit_filippov`
- `Papers.arxiv_2604_04296.weak_jordan_theorem_filippov`
- `Papers.arxiv_2604_04296.exists_cuts_compl_circuit_filippov`

## Source correspondence

- `ThoFilPr.tex` (`\label{sec_Filippov}`, Step 3, lines 914–990;
  `\label{thmWJT}`):
  - Step 3 separation of two complement points: `exists_separated_points_compl_circuit_filippov`.
  - Weak Jordan Theorem via Filippov's proof: `weak_jordan_theorem_filippov`,
    `exists_cuts_compl_circuit_filippov`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2604_04296

open Metric Set Topology

/-! ### Coordinate, Segment, and Translation Helpers -/

private lemma continuous_coordX : Continuous coordX :=
  PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0

private lemma continuous_coordY : Continuous coordY :=
  PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1

private lemma dist_left_le_of_mem_segment {A B z : Plane} (hz : z ∈ segment ℝ A B) :
    dist z A ≤ dist A B := by
  rw [segment_eq_image] at hz
  obtain ⟨r, ⟨hr0, hr1⟩, rfl⟩ := hz
  have hsub : ((1 - r) • A + r • B) - A = r • (B - A) := by module
  rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg hr0, ← dist_eq_norm, dist_comm]
  exact mul_le_of_le_one_left dist_nonneg hr1

private lemma coordX_pos_of_mem_segment {A B z : Plane} (hz : z ∈ segment ℝ A B)
    (hA : 0 < coordX A) (hB : 0 < coordX B) : 0 < coordX z := by
  rw [segment_eq_image] at hz
  obtain ⟨r, ⟨hr0, hr1⟩, rfl⟩ := hz
  simp only [coordX_add, coordX_smul]
  have hm : 0 < min (coordX A) (coordX B) := lt_min hA hB
  nlinarith [min_le_left (coordX A) (coordX B), min_le_right (coordX A) (coordX B)]

private lemma coordX_bounds_of_mem_segment {A B z : Plane} {lo hi : ℝ} (hz : z ∈ segment ℝ A B)
    (hA : lo ≤ coordX A ∧ coordX A ≤ hi) (hB : lo ≤ coordX B ∧ coordX B ≤ hi) :
    lo ≤ coordX z ∧ coordX z ≤ hi := by
  rw [segment_eq_image] at hz
  obtain ⟨r, ⟨hr0, hr1⟩, rfl⟩ := hz
  simp only [coordX_add, coordX_smul]
  exact ⟨by nlinarith, by nlinarith⟩

private lemma isPLMap_add_const {g : ℝ → Plane} {a b : ℝ} (hg : IsPLMap g a b) (v₀ : Plane) :
    IsPLMap (fun t ↦ g t + v₀) a b := by
  obtain ⟨hab, k, p, hp, hseg⟩ := hg
  refine ⟨hab, k, p, hp, fun i ↦ ?_⟩
  obtain ⟨u, v, hv, hgt⟩ := hseg i
  refine ⟨u + v₀, v, hv, fun t ht ↦ ?_⟩
  dsimp only
  rw [hgt t ht]
  module

private lemma isCircuit_add_const {f : ℝ → Plane} {a b : ℝ} (hf : IsCircuit f a b) (v₀ : Plane) :
    IsCircuit (fun t ↦ f t + v₀) a b := by
  refine ⟨hf.lt, hf.continuousOn.add continuousOn_const, fun x hx y hy hne ↦ ?_⟩
  simpa using hf.2.2 x hx y hy hne

/-! ### Polygonal Approximation of Arcs with Prescribed Nodes -/

private lemma exists_strictSubdiv_mesh_lt {δ : ℝ} (hδ : 0 < δ) (P : Finset ℝ) :
    ∃ (N : ℕ) (s : Fin (N + 2) → ℝ),
      Order.IsStrictIntervalSubdivision s 0 1 ∧
      (∀ q ∈ P, q ∈ Icc (0 : ℝ) 1 → q ∈ Set.range s) ∧
      ∀ i : Fin (N + 1), s i.succ - s i.castSucc < δ := by
  classical
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hδ
  have hMpos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
  let grid : Finset ℝ := (Finset.range (M + 2)).image fun j : ℕ ↦ (j : ℝ) / ((M : ℝ) + 1)
  let Q : Finset ℝ := P ∪ grid
  obtain ⟨N', s, hN', hs, hrange, hdisj⟩ :=
    Order.exists_strictIntervalSubdivision_disjoint_finset (zero_lt_one : (0 : ℝ) < 1) Q
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN'.ne'
  refine ⟨N, s, hs, fun q hq hq01 ↦ hrange q (Finset.mem_union_left grid hq) hq01, fun i ↦ ?_⟩
  suffices hle : s i.succ - s i.castSucc ≤ 1 / ((M : ℝ) + 1) from hle.trans_lt hM
  by_contra! hgt
  have ha0 : 0 ≤ s i.castSucc := (hs.isIntervalSubdivision.mem_Icc i.castSucc).1
  have hb1 : s i.succ ≤ 1 := (hs.isIntervalSubdivision.mem_Icc i.succ).2
  let j : ℕ := ⌊s i.castSucc * ((M : ℝ) + 1)⌋₊ + 1
  have hj_gt : s i.castSucc < (j : ℝ) / ((M : ℝ) + 1) := by
    rw [lt_div_iff₀ hMpos]
    simpa [j] using Nat.lt_floor_add_one (s i.castSucc * ((M : ℝ) + 1))
  have hj_le : (j : ℝ) / ((M : ℝ) + 1) ≤ s i.castSucc + 1 / ((M : ℝ) + 1) := by
    have hfl : (⌊s i.castSucc * ((M : ℝ) + 1)⌋₊ : ℝ) ≤ s i.castSucc * ((M : ℝ) + 1) :=
      Nat.floor_le (mul_nonneg ha0 hMpos.le)
    rw [div_le_iff₀ hMpos]
    have hpush : (j : ℝ) = (⌊s i.castSucc * ((M : ℝ) + 1)⌋₊ : ℝ) + 1 := by simp [j]
    rw [hpush, add_mul, one_div_mul_cancel hMpos.ne']
    linarith
  have hj_lt : (j : ℝ) / ((M : ℝ) + 1) < s i.succ := hj_le.trans_lt (by linarith)
  have hj_lt_one : (j : ℝ) / ((M : ℝ) + 1) < 1 := hj_lt.trans_le hb1
  have hj_lt_M : j < M + 2 := by
    have hj_real : (j : ℝ) < (M : ℝ) + 1 := by
      have := (div_lt_one hMpos).mp hj_lt_one
      exact this
    have hj_nat : j < M + 1 := by exact_mod_cast hj_real
    omega
  have hj_mem_Q : (j : ℝ) / ((M : ℝ) + 1) ∈ (↑Q : Set ℝ) := by
    rw [Finset.mem_coe]
    exact Finset.mem_union_right P (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj_lt_M, rfl⟩)
  exact Set.disjoint_left.mp (hdisj i) hj_mem_Q ⟨hj_gt, hj_lt⟩

private lemma isPLMap_polygonalInterp_of_isArc {φ : ℝ → Plane} (hφ : IsArc φ 0 1)
    {N : ℕ} {s : Fin (N + 2) → ℝ} (hs : Order.IsStrictIntervalSubdivision s 0 1) :
    IsPLMap (TauCeti.polygonalInterp s (φ ∘ s)) 0 1 := by
  refine ⟨zero_lt_one, N, s, hs, fun i ↦ ?_⟩
  have hlt : s i.castSucc < s i.succ := hs.apply_castSucc_lt_succ i
  have hden : (s i.succ - s i.castSucc)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hlt.ne')
  have hdiff : φ (s i.succ) - φ (s i.castSucc) ≠ 0 := by
    intro h0
    have heq : φ (s i.succ) = φ (s i.castSucc) := sub_eq_zero.mp h0
    exact hlt.ne' (hφ.injOn (hs.isIntervalSubdivision.mem_Icc i.succ)
      (hs.isIntervalSubdivision.mem_Icc i.castSucc) heq)
  let c : ℝ := (s i.succ - s i.castSucc)⁻¹
  refine ⟨φ (s i.castSucc) - (c * s i.castSucc) • (φ (s i.succ) - φ (s i.castSucc)),
    c • (φ (s i.succ) - φ (s i.castSucc)), smul_ne_zero hden hdiff, fun t ht ↦ ?_⟩
  rw [TauCeti.polygonalInterp_eq_secantAffineMap hs.strictMono (φ ∘ s) i ht,
    TauCeti.secantAffineMap_apply]
  change φ (s i.castSucc) + (c * (t - s i.castSucc)) • (φ (s i.succ) - φ (s i.castSucc)) =
    (φ (s i.castSucc) - (c * s i.castSucc) • (φ (s i.succ) - φ (s i.castSucc))) +
      t • (c • (φ (s i.succ) - φ (s i.castSucc)))
  module

private lemma exists_polygonal_approx_arc {φ : ℝ → Plane} (hφ : IsArc φ 0 1)
    {ε : ℝ} (hε : 0 < ε) (P : Finset ℝ) :
    ∃ (N : ℕ) (s : Fin (N + 2) → ℝ),
      Order.IsStrictIntervalSubdivision s 0 1 ∧
      (∀ q ∈ P, q ∈ Icc (0 : ℝ) 1 → q ∈ Set.range s) ∧
      IsPLMap (TauCeti.polygonalInterp s (φ ∘ s)) 0 1 ∧
      TauCeti.polygonalInterp s (φ ∘ s) 0 = φ 0 ∧
      TauCeti.polygonalInterp s (φ ∘ s) 1 = φ 1 ∧
      ∀ i : Fin (N + 1), dist (φ (s i.castSucc)) (φ (s i.succ)) < ε := by
  have hunif := Metric.uniformContinuousOn_iff.mp
    (uniformContinuousOn_Icc_of_continuousOn hφ.continuousOn)
  obtain ⟨δ, hδ, hδ_bound⟩ := hunif ε hε
  obtain ⟨N, s, hs, hrange, hmesh⟩ := exists_strictSubdiv_mesh_lt hδ P
  refine ⟨N, s, hs, hrange, isPLMap_polygonalInterp_of_isArc hφ hs, ?_, ?_, fun i ↦ ?_⟩
  · rw [← hs.isIntervalSubdivision.apply_zero, TauCeti.polygonalInterp_node hs.strictMono]; rfl
  · rw [← hs.isIntervalSubdivision.apply_last, TauCeti.polygonalInterp_node hs.strictMono]; rfl
  · refine hδ_bound (s i.castSucc) (hs.isIntervalSubdivision.mem_Icc i.castSucc)
      (s i.succ) (hs.isIntervalSubdivision.mem_Icc i.succ) ?_
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr (hs.apply_castSucc_lt_succ i))]
    exact hmesh i

private lemma polygonalInterp_mem_segment_cell {φ : ℝ → Plane} {N : ℕ} {s : Fin (N + 2) → ℝ}
    (hs : Order.IsStrictIntervalSubdivision s 0 1) {z : Plane}
    (hz : z ∈ intervalImage (TauCeti.polygonalInterp s (φ ∘ s)) 0 1) :
    ∃ i : Fin (N + 1), z ∈ segment ℝ (φ (s i.castSucc)) (φ (s i.succ)) := by
  obtain ⟨t, ht, rfl⟩ := hz
  rw [← hs.isIntervalSubdivision.iUnion_Icc_castSucc_succ (Nat.succ_pos N), mem_iUnion] at ht
  obtain ⟨i, hi⟩ := ht
  refine ⟨i, ?_⟩
  have hmem : TauCeti.polygonalInterp s (φ ∘ s) t ∈
      TauCeti.polygonalInterp s (φ ∘ s) '' Icc (s i.castSucc) (s i.succ) := ⟨t, hi, rfl⟩
  rw [TauCeti.image_polygonalInterp_Icc hs.strictMono (φ ∘ s) i, affineSegment_eq_segment] at hmem
  exact hmem

private lemma polygonalInterp_subinterval_isPLMap {φ : ℝ → Plane} (hφ : IsArc φ 0 1)
    {N : ℕ} {s : Fin (N + 2) → ℝ} (hs : Order.IsStrictIntervalSubdivision s 0 1)
    {i₀ i₁ : Fin (N + 2)} (hi : i₀ < i₁) :
    IsPLMap (TauCeti.polygonalInterp s (φ ∘ s)) (s i₀) (s i₁) ∧
      ∀ z ∈ intervalImage (TauCeti.polygonalInterp s (φ ∘ s)) (s i₀) (s i₁),
        ∃ k : Fin (N + 1), i₀ ≤ k.castSucc ∧ k.succ ≤ i₁ ∧
          z ∈ segment ℝ (φ (s k.castSucc)) (φ (s k.succ)) := by
  have hi_val : i₀.val < i₁.val := Fin.lt_def.mp hi
  let m : ℕ := i₁.val - i₀.val - 1
  let s' : Fin (m + 2) → ℝ := fun j ↦ s ⟨i₀.val + j.val, by omega⟩
  have hs' : Order.IsStrictIntervalSubdivision s' (s i₀) (s i₁) := by
    rw [Order.isStrictIntervalSubdivision_iff]
    refine ⟨fun a b hab ↦ hs.strictMono (Fin.mk_lt_mk.mpr (by
      have := Fin.lt_def.mp hab; omega)), ?_, ?_⟩
    · exact congrArg s (Fin.ext (by simp))
    · exact congrArg s (Fin.ext (by simp [m]; omega))
  refine ⟨⟨hs.strictMono hi, m, s', hs', fun j ↦ ?_⟩, fun z hz ↦ ?_⟩
  · let k : Fin (N + 1) := ⟨i₀.val + j.val, by omega⟩
    have hcs : s' j.castSucc = s k.castSucc := congrArg s (Fin.ext (by simp [k]))
    have hsc : s' j.succ = s k.succ := congrArg s (Fin.ext (by simp [k]; omega))
    have hlt : s k.castSucc < s k.succ := hs.apply_castSucc_lt_succ k
    have hden : (s k.succ - s k.castSucc)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hlt.ne')
    have hdiff : φ (s k.succ) - φ (s k.castSucc) ≠ 0 := by
      intro h0
      have heq : φ (s k.succ) = φ (s k.castSucc) := sub_eq_zero.mp h0
      exact hlt.ne' (hφ.injOn (hs.isIntervalSubdivision.mem_Icc k.succ)
        (hs.isIntervalSubdivision.mem_Icc k.castSucc) heq)
    let c : ℝ := (s k.succ - s k.castSucc)⁻¹
    refine ⟨φ (s k.castSucc) - (c * s k.castSucc) • (φ (s k.succ) - φ (s k.castSucc)),
      c • (φ (s k.succ) - φ (s k.castSucc)), smul_ne_zero hden hdiff, fun t ht ↦ ?_⟩
    rw [hcs, hsc] at ht
    rw [TauCeti.polygonalInterp_eq_secantAffineMap hs.strictMono (φ ∘ s) k ht,
      TauCeti.secantAffineMap_apply]
    change φ (s k.castSucc) + (c * (t - s k.castSucc)) • (φ (s k.succ) - φ (s k.castSucc)) =
      (φ (s k.castSucc) - (c * s k.castSucc) • (φ (s k.succ) - φ (s k.castSucc))) +
        t • (c • (φ (s k.succ) - φ (s k.castSucc)))
    module
  · obtain ⟨t, ht, rfl⟩ := hz
    rw [← hs'.isIntervalSubdivision.iUnion_Icc_castSucc_succ (Nat.succ_pos m), mem_iUnion] at ht
    obtain ⟨j, hj⟩ := ht
    let k : Fin (N + 1) := ⟨i₀.val + j.val, by omega⟩
    have hcs : s' j.castSucc = s k.castSucc := congrArg s (Fin.ext (by simp [k]))
    have hsc : s' j.succ = s k.succ := congrArg s (Fin.ext (by simp [k]; omega))
    rw [hcs, hsc] at hj
    have hmem : TauCeti.polygonalInterp s (φ ∘ s) t ∈
        TauCeti.polygonalInterp s (φ ∘ s) '' Icc (s k.castSucc) (s k.succ) := ⟨t, hj, rfl⟩
    rw [TauCeti.image_polygonalInterp_Icc hs.strictMono (φ ∘ s) k, affineSegment_eq_segment] at hmem
    refine ⟨k, ?_, ?_, hmem⟩
    · rw [Fin.le_iff_val_le_val, Fin.val_castSucc]; simp [k]
    · rw [Fin.le_iff_val_le_val, Fin.val_succ]; simp [k]; omega

/-! ### Horizontal Contraction Inside the Open Vertical Strip -/

private lemma filippovParity_eq_of_joinsIn_closedStrip {f₆ f₇ : ℝ → Plane}
    {l p b₀ a₀ : Plane} {x₀ : ℝ}
    (hf₆ : IsPLMap f₆ 0 1) (hf₆0 : f₆ 0 = p) (hf₆1 : f₆ 1 = l)
    (hlx₀ : coordX l < x₀) (hx₀p : x₀ < coordX p)
    (hb₀x : coordX b₀ = x₀) (ha₀x : coordX a₀ = x₀)
    (hf₇_cont : ContinuousOn f₇ (Icc 0 1)) (hf₇0 : f₇ 0 = b₀) (hf₇1 : f₇ 1 = a₀)
    (hdisj : Disjoint (intervalImage f₆ 0 1) (intervalImage f₇ 0 1))
    (hstrip : ∀ z ∈ intervalImage f₇ 0 1, coordX l ≤ coordX z ∧ coordX z ≤ coordX p) :
    filippovParity f₆ 0 1 b₀ = filippovParity f₆ 0 1 a₀ := by
  have hne₆ : (intervalImage f₆ 0 1).Nonempty :=
    ⟨f₆ 0, 0, left_mem_Icc.mpr zero_le_one, rfl⟩
  have hne₇ : (intervalImage f₇ 0 1).Nonempty :=
    ⟨f₇ 0, 0, left_mem_Icc.mpr zero_le_one, rfl⟩
  have hδ : 0 < setDist (intervalImage f₆ 0 1) (intervalImage f₇ 0 1) :=
    pos_setDist_of_isCompact_isCompact (isCompact_intervalImage hf₆.continuousOn)
      (isCompact_intervalImage hf₇_cont) hne₆ hne₇ hdisj
  set δ := setDist (intervalImage f₆ 0 1) (intervalImage f₇ 0 1)
  set W := coordX p - coordX l
  have hW : 0 < W := by linarith
  set ε := min ((1 : ℝ) / 2) (δ / (2 * W))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hδ (by linarith))
  have hε_lt_one : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hεW : ε * W < δ := by
    have hle : ε ≤ δ / (2 * W) := min_le_right _ _
    have hmul : ε * W ≤ δ / (2 * W) * W := mul_le_mul_of_nonneg_right hle hW.le
    have hsimp : δ / (2 * W) * W = δ / 2 := by field_simp [hW.ne']
    linarith
  let Φ : Plane → Plane := fun z ↦
    planePt (x₀ + (1 - ε) * (coordX z - x₀)) (coordY z)
  have hΦ_cont : Continuous Φ := by
    have h : Φ = fun z ↦ (x₀ + (1 - ε) * (coordX z - x₀)) • planePt 1 0 +
        coordY z • planePt 0 1 := by
      funext z
      exact planePt_eq_smul _ _
    rw [h]
    have hx := continuous_coordX
    have hy := continuous_coordY
    fun_prop
  let f₇' : ℝ → Plane := Φ ∘ f₇
  have hf₇'_cont : ContinuousOn f₇' (Icc 0 1) := hΦ_cont.comp_continuousOn hf₇_cont
  have hf₇'0 : f₇' 0 = b₀ := by
    apply plane_ext <;> simp [f₇', Φ, hf₇0, hb₀x]
  have hf₇'1 : f₇' 1 = a₀ := by
    apply plane_ext <;> simp [f₇', Φ, hf₇1, ha₀x]
  have hstrip' : intervalImage f₇' 0 1 ⊆ openVerticalStrip f₆ 0 1 := by
    rintro _ ⟨t, ht, rfl⟩
    have hz : f₇ t ∈ intervalImage f₇ 0 1 := ⟨t, ht, rfl⟩
    obtain ⟨hlo, hhi⟩ := hstrip (f₇ t) hz
    rw [mem_openVerticalStrip_iff, hf₆0, hf₆1, min_eq_right (hlx₀.trans hx₀p).le,
      max_eq_left (hlx₀.trans hx₀p).le]
    simp only [f₇', Function.comp_apply, Φ, coordX_planePt]
    exact ⟨by nlinarith, by nlinarith⟩
  have hdisj' : Disjoint (intervalImage f₆ 0 1) (intervalImage f₇' 0 1) := by
    rw [disjoint_left]
    rintro w hw₆ ⟨t, ht, hw_eq⟩
    have hz₇ : f₇ t ∈ intervalImage f₇ 0 1 := ⟨t, ht, rfl⟩
    obtain ⟨hlo, hhi⟩ := hstrip (f₇ t) hz₇
    have habs : |coordX (f₇ t) - x₀| ≤ W := abs_le.mpr ⟨by linarith, by linarith⟩
    have hdist_eq : dist w (f₇ t) = ε * |coordX (f₇ t) - x₀| := by
      rw [← hw_eq, dist_plane_eq]
      simp only [f₇', Function.comp_apply, Φ, coordX_planePt, coordY_planePt]
      have hxsub : x₀ + (1 - ε) * (coordX (f₇ t) - x₀) - coordX (f₇ t) =
          -(ε * (coordX (f₇ t) - x₀)) := by ring
      rw [hxsub, sub_self, zero_pow two_ne_zero, add_zero, neg_sq,
        Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos hε_pos]
    have hdist_lt : dist w (f₇ t) < δ := by
      rw [hdist_eq]
      exact (mul_le_mul_of_nonneg_left habs hε_pos.le).trans_lt hεW
    have hdist_ge : δ ≤ dist w (f₇ t) := setDist_le_dist hw₆ hz₇
    linarith
  have hconst := filippovParity_const_of_joinsIn hf₆ hf₇'_cont hdisj' (Or.inr hstrip')
    0 (left_mem_Icc.mpr zero_le_one) 1 (right_mem_Icc.mpr zero_le_one)
  rwa [hf₇'0, hf₇'1] at hconst

/-! ### Step 3 Main Proof in the Open Right Half-Plane -/

private lemma exists_separated_points_compl_circuit_posX {f : ℝ → Plane} {a b : ℝ}
    (hf : IsCircuit f a b) (hpos : ∀ z ∈ intervalImage f a b, 0 < coordX z) :
    ∃ c : Plane, c ∈ (intervalImage f a b)ᶜ ∧ (0 : Plane) ∈ (intervalImage f a b)ᶜ ∧ c ≠ 0 ∧
      ∀ g : ℝ → Plane, IsPLMap g 0 1 → JoinsIn g 0 1 c 0 Set.univ →
        (intervalImage g 0 1 ∩ intervalImage f a b).Nonempty := by
  have h0_not : (0 : Plane) ∈ (intervalImage f a b)ᶜ := fun h0 ↦ by
    have := hpos 0 h0
    simp at this
  have hcomp_f : IsCompact (intervalImage f a b) := isCompact_intervalImage hf.continuousOn
  have hne_f : (intervalImage f a b).Nonempty := ⟨f a, a, left_mem_Icc.mpr hf.lt.le, rfl⟩
  obtain ⟨p, l, _, _, hp, hl, _, _, hp_max, hl_min, _, _⟩ :=
    exists_extremal_coords_of_isCompact hcomp_f hne_f
  obtain ⟨u, v, _, _, hu, hv, _, _, huv_x, _⟩ := exists_strict_coords_intervalImage_circuit hf
  have hlp_x : coordX l < coordX p :=
    (hl_min u hu).trans_lt (huv_x.trans_le (hp_max v hv))
  have hlp_ne : l ≠ p := fun h ↦ hlp_x.ne (congrArg coordX h)
  obtain ⟨g₁, g₂, hg₁, hg₂, hdisj_g, hunion_g, hJg₁, hJg₂⟩ :=
    exists_arcs_join_circuit hf hl hp hlp_ne
  let f₁' : ℝ → Plane := reparam g₁ a b 0 1
  let f₂' : ℝ → Plane := reparam g₂ a b 0 1
  have hf₁' : IsArc f₁' 0 1 := hg₁.reparam zero_lt_one
  have hf₂' : IsArc f₂' 0 1 := hg₂.reparam zero_lt_one
  have hf₁'0 : f₁' 0 = l := by simpa [f₁'] using hJg₁.2.1
  have hf₁'1 : f₁' 1 = p := by
    change reparam g₁ a b 0 1 1 = p
    rw [reparam_right g₁ a b 0 zero_lt_one, hJg₁.2.2.1]
  have hf₂'0 : f₂' 0 = l := by simpa [f₂'] using hJg₂.2.1
  have hf₂'1 : f₂' 1 = p := by
    change reparam g₂ a b 0 1 1 = p
    rw [reparam_right g₂ a b 0 zero_lt_one, hJg₂.2.2.1]
  have hdisj_open' : Disjoint (openImage f₁' 0 1) (openImage f₂' 0 1) := by
    change Disjoint (openImage (reparam g₁ a b 0 1) 0 1) (openImage (reparam g₂ a b 0 1) 0 1)
    rwa [openImage_reparam g₁ hf.lt zero_lt_one, openImage_reparam g₂ hf.lt zero_lt_one]
  have hunion' : intervalImage f₁' 0 1 ∪ intervalImage f₂' 0 1 = intervalImage f a b := by
    change intervalImage (reparam g₁ a b 0 1) 0 1 ∪ intervalImage (reparam g₂ a b 0 1) 0 1 =
      intervalImage f a b
    rwa [intervalImage_reparam g₁ hf.lt zero_lt_one, intervalImage_reparam g₂ hf.lt zero_lt_one]
  let x₀ : ℝ := (coordX l + coordX p) / 2
  have hlx₀ : coordX l < x₀ := left_lt_add_div_two.mpr hlp_x
  have hx₀p : x₀ < coordX p := add_div_two_lt_right.mpr hlp_x
  let ℓ : Set Plane := {z : Plane | coordX z = x₀}
  have hℓ_closed : IsClosed ℓ := isClosed_eq continuous_coordX continuous_const
  have hℓ_ne : (intervalImage f a b ∩ ℓ).Nonempty := by
    have hmem_ioo : x₀ ∈ Ioo (coordX (f₁' 0)) (coordX (f₁' 1)) := by
      rw [hf₁'0, hf₁'1]
      exact ⟨hlx₀, hx₀p⟩
    obtain ⟨t, ht, htx⟩ := intermediate_value_Ioo zero_le_one
      (continuous_coordX.comp_continuousOn hf₁'.continuousOn) hmem_ioo
    exact ⟨f₁' t, hunion' ▸ Or.inl ⟨t, Ioo_subset_Icc_self ht, rfl⟩, htx⟩
  obtain ⟨_, _, a₀, _, _, _, ha₀, _, _, _, ha₀_max, _⟩ :=
    exists_extremal_coords_of_isCompact (hcomp_f.inter_right hℓ_closed) hℓ_ne
  have ha₀x : coordX a₀ = x₀ := ha₀.2
  suffices hmain : ∀ f₁ f₂ : ℝ → Plane,
      IsArc f₁ 0 1 → IsArc f₂ 0 1 →
      f₁ 0 = l → f₁ 1 = p → f₂ 0 = l → f₂ 1 = p →
      Disjoint (openImage f₁ 0 1) (openImage f₂ 0 1) →
      intervalImage f₁ 0 1 ∪ intervalImage f₂ 0 1 = intervalImage f a b →
      a₀ ∈ intervalImage f₁ 0 1 →
      ∃ c : Plane, c ∈ (intervalImage f a b)ᶜ ∧ (0 : Plane) ∈ (intervalImage f a b)ᶜ ∧ c ≠ 0 ∧
        ∀ g : ℝ → Plane, IsPLMap g 0 1 → JoinsIn g 0 1 c 0 Set.univ →
          (intervalImage g 0 1 ∩ intervalImage f a b).Nonempty by
    have ha₀_union : a₀ ∈ intervalImage f₁' 0 1 ∨ a₀ ∈ intervalImage f₂' 0 1 := by
      rw [← mem_union, hunion']
      exact ha₀.1
    rcases ha₀_union with ha₁ | ha₂
    · exact hmain f₁' f₂' hf₁' hf₂' hf₁'0 hf₁'1 hf₂'0 hf₂'1 hdisj_open' hunion' ha₁
    · exact hmain f₂' f₁' hf₂' hf₁' hf₂'0 hf₂'1 hf₁'0 hf₁'1 hdisj_open'.symm
        (union_comm _ _ ▸ hunion') ha₂
  intro f₁ f₂ hf₁ hf₂ hf₁0 hf₁1 hf₂0 hf₂1 hdisj_open hunion ha₀_f₁
  have hf₁_sub : intervalImage f₁ 0 1 ⊆ intervalImage f a b := hunion ▸ subset_union_left
  have hf₂_sub : intervalImage f₂ 0 1 ⊆ intervalImage f a b := hunion ▸ subset_union_right
  have hdisj_open₁_f₂ : Disjoint (openImage f₁ 0 1) (intervalImage f₂ 0 1) := by
    rw [disjoint_left]
    rintro z hz₁ ⟨t, ht, rfl⟩
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · exact Set.disjoint_left.mp hf₁.disjoint_openImage_endpoints hz₁
        (Or.inl (hf₂0.trans hf₁0.symm))
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · exact Set.disjoint_left.mp hf₁.disjoint_openImage_endpoints hz₁
          (Or.inr (hf₂1.trans hf₁1.symm))
      · exact Set.disjoint_left.mp hdisj_open hz₁ ⟨t, ⟨ht0, ht1⟩, rfl⟩
  have hmem_open₁_of_ℓ : ∀ z ∈ intervalImage f₁ 0 1, coordX z = x₀ → z ∈ openImage f₁ 0 1 := by
    rintro z ⟨t, ht, rfl⟩ hzx
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun h0 ↦ ?_, lt_of_le_of_ne ht.2 fun h1 ↦ ?_⟩, rfl⟩
    · rw [← h0, hf₁0] at hzx; linarith
    · rw [h1, hf₁1] at hzx; linarith
  have ha₀_open : a₀ ∈ openImage f₁ 0 1 := hmem_open₁_of_ℓ a₀ ha₀_f₁ ha₀x
  have ha₀_not_f₂ : a₀ ∉ intervalImage f₂ 0 1 :=
    Set.disjoint_left.mp hdisj_open₁_f₂ ha₀_open
  obtain ⟨t_a, ht_a, hfta⟩ := ha₀_open
  obtain ⟨_, _, _, b₀, _, _, _, hb₀, _, _, _, hb₀_min⟩ :=
    exists_extremal_coords_of_isCompact
      ((isCompact_intervalImage hf₁.continuousOn).inter_right hℓ_closed) ⟨a₀, ha₀_f₁, ha₀.2⟩
  have hb₀x : coordX b₀ = x₀ := hb₀.2
  have hb₀_open : b₀ ∈ openImage f₁ 0 1 := hmem_open₁_of_ℓ b₀ hb₀.1 hb₀x
  have hb₀_not_f₂ : b₀ ∉ intervalImage f₂ 0 1 :=
    Set.disjoint_left.mp hdisj_open₁_f₂ hb₀_open
  obtain ⟨t_b, ht_b, hftb⟩ := hb₀_open
  have hne_f₁ : (intervalImage f₁ 0 1).Nonempty :=
    ⟨l, 0, left_mem_Icc.mpr zero_le_one, hf₁0⟩
  have hne_f₂ : (intervalImage f₂ 0 1).Nonempty :=
    ⟨l, 0, left_mem_Icc.mpr zero_le_one, hf₂0⟩
  have hd₂ : 0 < setDist {b₀} (intervalImage f₂ 0 1) :=
    pos_setDist_of_isCompact_isCompact isCompact_singleton
      (isCompact_intervalImage hf₂.continuousOn) (singleton_nonempty b₀) hne_f₂
      (disjoint_singleton_left.mpr hb₀_not_f₂)
  let r_c : ℝ := setDist {b₀} (intervalImage f₂ 0 1) / 2
  have hr_c : 0 < r_c := half_pos hd₂
  let c : Plane := planePt x₀ (coordY b₀ - r_c)
  have hcx : coordX c = x₀ := coordX_planePt _ _
  have hcy : coordY c = coordY b₀ - r_c := coordY_planePt _ _
  have hc_ne_0 : c ≠ 0 := by
    intro h
    have hl_pos : 0 < coordX l := hpos l hl
    have : coordX c = 0 := by rw [h, coordX_zero]
    linarith
  have hdisj_cb_f₂ : Disjoint (segment ℝ c b₀) (intervalImage f₂ 0 1) := by
    rw [disjoint_left]
    intro z hz_seg hz₂
    rw [segment_eq_image] at hz_seg
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hz_seg
    have hdist_le : dist b₀ ((1 - t) • c + t • b₀) ≤ r_c := by
      rw [dist_plane_eq]
      simp only [coordX_add, coordX_smul, coordY_add, coordY_smul, hcx, hcy, hb₀x]
      have hx0 : x₀ - ((1 - t) * x₀ + t * x₀) = 0 := by ring
      have hy0 : coordY b₀ - ((1 - t) * (coordY b₀ - r_c) + t * coordY b₀) = (1 - t) * r_c := by
        ring
      rw [hx0, hy0, zero_pow two_ne_zero, zero_add,
        Real.sqrt_sq (mul_nonneg (sub_nonneg.mpr ht1) hr_c.le)]
      nlinarith
    have hdist_ge : setDist {b₀} (intervalImage f₂ 0 1) ≤ dist b₀ ((1 - t) • c + t • b₀) :=
      setDist_le_dist (mem_singleton b₀) hz₂
    dsimp only [r_c] at hdist_le
    linarith
  have hc_not_f₂ : c ∉ intervalImage f₂ 0 1 :=
    Set.disjoint_left.mp hdisj_cb_f₂ (left_mem_segment ℝ c b₀)
  have hc_not_f₁ : c ∉ intervalImage f₁ 0 1 := fun hc₁ ↦ by
    have hle := hb₀_min c ⟨hc₁, hcx⟩
    linarith
  have hc_compl : c ∈ (intervalImage f a b)ᶜ := by
    intro hc_f
    rw [← hunion] at hc_f
    exact hc_f.elim hc_not_f₁ hc_not_f₂
  refine ⟨c, hc_compl, h0_not, hc_ne_0, fun g hg_pl hg_join ↦ ?_⟩
  by_contra hnot_inter
  have hdisj_gf : Disjoint (intervalImage g 0 1) (intervalImage f a b) :=
    Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hnot_inter)
  let κ : Set Plane := filippovLowerRay c
  have hκ_closed : IsClosed κ := isClosed_lowerVerticalRay c
  have hκ_ne : κ.Nonempty := ⟨c, rfl, le_rfl⟩
  have hdisj_f₁_κ : Disjoint (intervalImage f₁ 0 1) κ := by
    rw [disjoint_left]
    rintro z hz₁ ⟨hzx, hzy⟩
    have hle := hb₀_min z ⟨hz₁, hzx.trans hcx⟩
    linarith
  let t_lo : ℝ := min t_b t_a
  let t_hi : ℝ := max t_b t_a
  have ht_lo_pos : 0 < t_lo := lt_min ht_b.1 ht_a.1
  have ht_hi_lt : t_hi < 1 := max_lt ht_b.2 ht_a.2
  have hS₃_sub_Ioo : Icc t_lo t_hi ⊆ Ioo (0 : ℝ) 1 :=
    fun _ ht ↦ ⟨ht_lo_pos.trans_le ht.1, ht.2.trans_lt ht_hi_lt⟩
  let S₃ : Set Plane := f₁ '' Icc t_lo t_hi
  have hS₃_cpt : IsCompact S₃ := isCompact_Icc.image_of_continuousOn
    (hf₁.continuousOn.mono (hS₃_sub_Ioo.trans Ioo_subset_Icc_self))
  have hdisj_S₃_f₂ : Disjoint S₃ (intervalImage f₂ 0 1) :=
    hdisj_open₁_f₂.mono_left (image_mono hS₃_sub_Ioo)
  have hdisj_ray_f₂ : Disjoint (filippovUpperRay a₀) (intervalImage f₂ 0 1) := by
    rw [disjoint_left]
    rintro z ⟨hzx, hzy⟩ hz₂
    have hle : coordY z ≤ coordY a₀ := ha₀_max z ⟨hf₂_sub hz₂, hzx.trans ha₀x⟩
    have hzeq : z = a₀ := plane_ext hzx (le_antisymm hle hzy)
    exact ha₀_not_f₂ (hzeq ▸ hz₂)
  let lamSet : Set Plane := segment ℝ c b₀ ∪ S₃ ∪ filippovUpperRay a₀
  have hseg_cpt : IsCompact (segment ℝ c b₀) := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  have hlam_closed : IsClosed lamSet :=
    (hseg_cpt.isClosed.union hS₃_cpt.isClosed).union (isClosed_upperVerticalRay a₀)
  have hlam_ne : lamSet.Nonempty := ⟨c, Or.inl (Or.inl (left_mem_segment ℝ c b₀))⟩
  have hdisj_f₂_lam : Disjoint (intervalImage f₂ 0 1) lamSet :=
    (hdisj_cb_f₂.symm.union_right hdisj_S₃_f₂.symm).union_right hdisj_ray_f₂.symm
  have hd_gf : 0 < setDist (intervalImage g 0 1) (intervalImage f a b) :=
    pos_setDist_of_isCompact_isCompact (isCompact_intervalImage hg_pl.continuousOn) hcomp_f
      ⟨c, 0, left_mem_Icc.mpr zero_le_one, hg_join.2.1⟩ hne_f hdisj_gf
  have hd_f₁κ : 0 < setDist (intervalImage f₁ 0 1) κ :=
    pos_setDist_of_isCompact_isClosed (isCompact_intervalImage hf₁.continuousOn) hκ_closed
      hne_f₁ hκ_ne hdisj_f₁_κ
  have hd_f₂lam : 0 < setDist (intervalImage f₂ 0 1) lamSet :=
    pos_setDist_of_isCompact_isClosed (isCompact_intervalImage hf₂.continuousOn) hlam_closed
      hne_f₂ hlam_ne hdisj_f₂_lam
  let h : ℝ := min (setDist (intervalImage g 0 1) (intervalImage f a b))
    (min (setDist (intervalImage f₁ 0 1) κ) (setDist (intervalImage f₂ 0 1) lamSet))
  have hh : 0 < h := lt_min hd_gf (lt_min hd_f₁κ hd_f₂lam)
  have hh_gf : h ≤ setDist (intervalImage g 0 1) (intervalImage f a b) := min_le_left _ _
  have hh_f₁κ : h ≤ setDist (intervalImage f₁ 0 1) κ :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hh_f₂lam : h ≤ setDist (intervalImage f₂ 0 1) lamSet :=
    (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨N₁, s₁, hs₁, hrange₁, hf₅_pl, hf₅0, hf₅1, hmesh₁⟩ :=
    exists_polygonal_approx_arc hf₁ (half_pos hh) ({t_b, t_a} : Finset ℝ)
  let f₅ : ℝ → Plane := TauCeti.polygonalInterp s₁ (f₁ ∘ s₁)
  have hf₅_l : f₅ 0 = l := hf₅0.trans hf₁0
  have hf₅_p : f₅ 1 = p := hf₅1.trans hf₁1
  have hf₅_close : ∀ z ∈ intervalImage f₅ 0 1, ∃ y ∈ intervalImage f₁ 0 1, dist z y < h / 2 := by
    intro z hz
    obtain ⟨i, hi⟩ := polygonalInterp_mem_segment_cell hs₁ hz
    exact ⟨f₁ (s₁ i.castSucc), ⟨s₁ i.castSucc, hs₁.isIntervalSubdivision.mem_Icc i.castSucc, rfl⟩,
      (dist_left_le_of_mem_segment hi).trans_lt (hmesh₁ i)⟩
  have hf₅_posX : ∀ z ∈ intervalImage f₅ 0 1, 0 < coordX z := by
    intro z hz
    obtain ⟨i, hi⟩ := polygonalInterp_mem_segment_cell hs₁ hz
    exact coordX_pos_of_mem_segment hi
      (hpos _ (hf₁_sub ⟨s₁ i.castSucc, hs₁.isIntervalSubdivision.mem_Icc i.castSucc, rfl⟩))
      (hpos _ (hf₁_sub ⟨s₁ i.succ, hs₁.isIntervalSubdivision.mem_Icc i.succ, rfl⟩))
  obtain ⟨N₂, s₂, hs₂, _, hf₆'_pl, hf₆'0, hf₆'1, hmesh₂⟩ :=
    exists_polygonal_approx_arc hf₂ (half_pos hh) ∅
  let f₆' : ℝ → Plane := TauCeti.polygonalInterp s₂ (f₂ ∘ s₂)
  let f₆ : ℝ → Plane := reverseCurve f₆' 0 1
  have hf₆_pl : IsPLMap f₆ 0 1 := hf₆'_pl.reverseCurve
  have hf₆_p : f₆ 0 = p := by
    change reverseCurve f₆' 0 1 0 = p
    rw [reverseCurve_left]
    exact hf₆'1.trans hf₂1
  have hf₆_l : f₆ 1 = l := by
    change reverseCurve f₆' 0 1 1 = l
    rw [reverseCurve_right]
    exact hf₆'0.trans hf₂0
  have hf₆_img : intervalImage f₆ 0 1 = intervalImage f₆' 0 1 :=
    intervalImage_reverseCurve f₆' 0 1
  have hf₆_close : ∀ z ∈ intervalImage f₆ 0 1, ∃ y ∈ intervalImage f₂ 0 1, dist z y < h / 2 := by
    intro z hz
    rw [hf₆_img] at hz
    obtain ⟨i, hi⟩ := polygonalInterp_mem_segment_cell hs₂ hz
    exact ⟨f₂ (s₂ i.castSucc), ⟨s₂ i.castSucc, hs₂.isIntervalSubdivision.mem_Icc i.castSucc, rfl⟩,
      (dist_left_le_of_mem_segment hi).trans_lt (hmesh₂ i)⟩
  have hf₆_posX : ∀ z ∈ intervalImage f₆ 0 1, 0 < coordX z := by
    intro z hz
    rw [hf₆_img] at hz
    obtain ⟨i, hi⟩ := polygonalInterp_mem_segment_cell hs₂ hz
    exact coordX_pos_of_mem_segment hi
      (hpos _ (hf₂_sub ⟨s₂ i.castSucc, hs₂.isIntervalSubdivision.mem_Icc i.castSucc, rfl⟩))
      (hpos _ (hf₂_sub ⟨s₂ i.succ, hs₂.isIntervalSubdivision.mem_Icc i.succ, rfl⟩))
  have hf₅₆ : f₅ 1 = f₆ 0 := hf₅_p.trans hf₆_p.symm
  let f₄ : ℝ → Plane := concat f₅ f₆ 0 1
  have hf₄_pl : IsPLMap f₄ 0 1 := hf₅_pl.concat hf₆_pl hf₅₆
  have hf₄_closed : f₄ 0 = f₄ 1 := by
    change concat f₅ f₆ 0 1 0 = concat f₅ f₆ 0 1 1
    rw [concat_left f₅ f₆ zero_le_one, concat_right f₅ f₆ zero_lt_one, hf₅_l, hf₆_l]
  have hf₄_img : intervalImage f₄ 0 1 = intervalImage f₅ 0 1 ∪ intervalImage f₆ 0 1 :=
    intervalImage_concat f₅ f₆ zero_lt_one hf₅₆
  have hdisj_f₅_g : Disjoint (intervalImage f₅ 0 1) (intervalImage g 0 1) := by
    rw [disjoint_left]
    intro z hz₅ hzg
    obtain ⟨y, hy₁, hdy⟩ := hf₅_close z hz₅
    have hge : h ≤ dist z y := hh_gf.trans (setDist_le_dist hzg (hf₁_sub hy₁))
    linarith
  have hdisj_f₆_g : Disjoint (intervalImage f₆ 0 1) (intervalImage g 0 1) := by
    rw [disjoint_left]
    intro z hz₆ hzg
    obtain ⟨y, hy₂, hdy⟩ := hf₆_close z hz₆
    have hge : h ≤ dist z y := hh_gf.trans (setDist_le_dist hzg (hf₂_sub hy₂))
    linarith
  have hdisj_f₄_g : Disjoint (intervalImage f₄ 0 1) (intervalImage g 0 1) := by
    rw [hf₄_img]
    exact hdisj_f₅_g.union_left hdisj_f₆_g
  have hdisj_f₅_κ : Disjoint (intervalImage f₅ 0 1) κ := by
    rw [disjoint_left]
    intro z hz₅ hzκ
    obtain ⟨y, hy₁, hdy⟩ := hf₅_close z hz₅
    have hge : h ≤ dist y z := hh_f₁κ.trans (setDist_le_dist hy₁ hzκ)
    rw [dist_comm] at hge
    linarith
  have hdisj_f₆_lam : Disjoint (intervalImage f₆ 0 1) lamSet := by
    rw [disjoint_left]
    intro z hz₆ hzlam
    obtain ⟨y, hy₂, hdy⟩ := hf₆_close z hz₆
    have hge : h ≤ dist y z := hh_f₂lam.trans (setDist_le_dist hy₂ hzlam)
    rw [dist_comm] at hge
    linarith
  have hN4_0 : filippovParity f₄ 0 1 0 = 0 := by
    refine filippovParity_eq_zero_of_disjoint_upperRay hf₄_pl ?_
    rw [disjoint_left]
    rintro z ⟨hzx, _⟩ hz₄
    rw [hf₄_img] at hz₄
    have hzx_pos : 0 < coordX z := hz₄.elim (hf₅_posX z) (hf₆_posX z)
    rw [coordX_zero] at hzx
    linarith
  have hN4_c : filippovParity f₄ 0 1 c = filippovParity f₄ 0 1 0 := by
    have hconst := filippovParity_const_of_joinsIn hf₄_pl hg_pl.continuousOn hdisj_f₄_g
      (Or.inl hf₄_closed) 0 (left_mem_Icc.mpr zero_le_one) 1 (right_mem_Icc.mpr zero_le_one)
    rwa [hg_join.2.1, hg_join.2.2.1] at hconst
  have hN4_add : filippovParity f₄ 0 1 c =
      filippovParity f₅ 0 1 c + filippovParity f₆ 0 1 c :=
    filippovParity_concat hf₅_pl hf₆_pl hf₅₆ c
  have hN5_c : filippovParity f₅ 0 1 c = 1 := by
    have hopen₅ : f₅ 0 ≠ f₅ 1 := by rw [hf₅_l, hf₅_p]; exact hlp_ne
    have hc_dom₅ : c ∈ filippovDomain f₅ 0 1 := by
      rw [mem_filippovDomain_of_not_isClosed hopen₅, mem_openVerticalStrip_iff,
        hf₅_l, hf₅_p, min_eq_left hlp_x.le, max_eq_right hlp_x.le, hcx]
      exact ⟨⟨hlx₀, hx₀p⟩, fun hc₅ ↦ Set.disjoint_left.mp hdisj_f₅_κ hc₅ ⟨rfl, le_rfl⟩⟩
    refine filippovParity_eq_one_of_below hf₅_pl hopen₅ hc_dom₅ fun z hz₅ hzx ↦ ?_
    by_contra! hle
    exact Set.disjoint_left.mp hdisj_f₅_κ hz₅ ⟨hzx, hle⟩
  have hN6_a₀ : filippovParity f₆ 0 1 a₀ = 0 :=
    filippovParity_eq_zero_of_disjoint_upperRay hf₆_pl
      (hdisj_f₆_lam.mono_right subset_union_right).symm
  have hN6_c_b₀ : filippovParity f₆ 0 1 c = filippovParity f₆ 0 1 b₀ := by
    let seg_cb : ℝ → Plane := fun t ↦ (1 - t) • c + t • b₀
    have hseg_cont : ContinuousOn seg_cb (Icc 0 1) := Continuous.continuousOn (by fun_prop)
    have hseg_img : intervalImage seg_cb 0 1 = segment ℝ c b₀ := by
      rw [intervalImage_def, segment_eq_image]
    have hdisj_seg : Disjoint (intervalImage f₆ 0 1) (intervalImage seg_cb 0 1) := by
      rw [hseg_img]
      exact hdisj_f₆_lam.mono_right (subset_union_left.trans subset_union_left)
    have hstrip_seg : intervalImage seg_cb 0 1 ⊆ openVerticalStrip f₆ 0 1 := by
      rintro _ ⟨t, _, rfl⟩
      rw [mem_openVerticalStrip_iff, hf₆_p, hf₆_l, min_eq_right hlp_x.le, max_eq_left hlp_x.le]
      simp only [seg_cb, coordX_add, coordX_smul, hcx, hb₀x]
      have hx_eq : (1 - t) * x₀ + t * x₀ = x₀ := by ring
      rw [hx_eq]
      exact ⟨hlx₀, hx₀p⟩
    have hconst := filippovParity_const_of_joinsIn hf₆_pl hseg_cont hdisj_seg (Or.inr hstrip_seg)
      0 (left_mem_Icc.mpr zero_le_one) 1 (right_mem_Icc.mpr zero_le_one)
    simpa [seg_cb] using hconst
  have hN6_b₀_a₀ : filippovParity f₆ 0 1 b₀ = filippovParity f₆ 0 1 a₀ := by
    by_cases htb_ta : t_b = t_a
    · have hba : b₀ = a₀ := by rw [← hftb, ← hfta, htb_ta]
      rw [hba]
    · obtain ⟨i_b, hib⟩ := hrange₁ t_b (by simp) (Ioo_subset_Icc_self ht_b)
      obtain ⟨i_a, hia⟩ := hrange₁ t_a (by simp) (Ioo_subset_Icc_self ht_a)
      let i_lo : Fin (N₁ + 2) := min i_b i_a
      let i_hi : Fin (N₁ + 2) := max i_b i_a
      have hib_ne : i_b ≠ i_a := fun h ↦ htb_ta (by rw [← hib, ← hia, h])
      have hi_lt : i_lo < i_hi := lt_of_le_of_ne (min_le_max) fun h ↦ hib_ne <| by
        dsimp only [i_lo, i_hi] at h
        rcases le_total i_b i_a with hba | hab
        · rwa [min_eq_left hba, max_eq_right hba] at h
        · exact (by rwa [min_eq_right hab, max_eq_left hab] at h : i_a = i_b).symm
      have hs₁_lo : s₁ i_lo = t_lo := by
        rw [hs₁.strictMono.monotone.map_min, hib, hia]
      have hs₁_hi : s₁ i_hi = t_hi := by
        rw [hs₁.strictMono.monotone.map_max, hib, hia]
      obtain ⟨hf₅_sub_pl, hf₅_sub_seg⟩ := polygonalInterp_subinterval_isPLMap hf₁ hs₁ hi_lt
      have hf₅_sub_close : ∀ z ∈ intervalImage f₅ t_lo t_hi,
          (∃ y₃ ∈ S₃, dist z y₃ < h / 2) ∧ coordX l ≤ coordX z ∧ coordX z ≤ coordX p := by
        intro z hz
        rw [← hs₁_lo, ← hs₁_hi] at hz
        obtain ⟨k, hk_lo, hk_hi, hzk⟩ := hf₅_sub_seg z hz
        have hsk_mem : s₁ k.castSucc ∈ Icc t_lo t_hi := by
          rw [← hs₁_lo, ← hs₁_hi]
          exact ⟨hs₁.strictMono.monotone hk_lo,
            hs₁.strictMono.monotone ((Fin.castSucc_le_succ k).trans hk_hi)⟩
        refine ⟨⟨f₁ (s₁ k.castSucc), ⟨s₁ k.castSucc, hsk_mem, rfl⟩,
          (dist_left_le_of_mem_segment hzk).trans_lt (hmesh₁ k)⟩, ?_⟩
        exact coordX_bounds_of_mem_segment hzk
          ⟨hl_min _ (hf₁_sub ⟨s₁ k.castSucc, hs₁.isIntervalSubdivision.mem_Icc k.castSucc, rfl⟩),
            hp_max _ (hf₁_sub ⟨s₁ k.castSucc, hs₁.isIntervalSubdivision.mem_Icc k.castSucc, rfl⟩)⟩
          ⟨hl_min _ (hf₁_sub ⟨s₁ k.succ, hs₁.isIntervalSubdivision.mem_Icc k.succ, rfl⟩),
            hp_max _ (hf₁_sub ⟨s₁ k.succ, hs₁.isIntervalSubdivision.mem_Icc k.succ, rfl⟩)⟩
      have ht_lo_lt : t_lo < t_hi := by
        rw [← hs₁_lo, ← hs₁_hi]
        exact hs₁.strictMono hi_lt
      let f₇ : ℝ → Plane :=
        if t_b < t_a then reparam f₅ t_lo t_hi 0 1
        else reverseCurve (reparam f₅ t_lo t_hi 0 1) 0 1
      have hf₅_tb : f₅ t_b = b₀ := by
        dsimp only [f₅]
        rw [← hib, TauCeti.polygonalInterp_node hs₁.strictMono, Function.comp_apply, hib, hftb]
      have hf₅_ta : f₅ t_a = a₀ := by
        dsimp only [f₅]
        rw [← hia, TauCeti.polygonalInterp_node hs₁.strictMono, Function.comp_apply, hia, hfta]
      have hf₅_sub_pl' : IsPLMap f₅ t_lo t_hi := by
        rwa [hs₁_lo, hs₁_hi] at hf₅_sub_pl
      have hf₇_pl : IsPLMap f₇ 0 1 := by
        dsimp only [f₇]
        split_ifs
        · exact hf₅_sub_pl'.reparam zero_lt_one
        · exact (hf₅_sub_pl'.reparam zero_lt_one).reverseCurve
      have hf₇0 : f₇ 0 = b₀ := by
        dsimp only [f₇]
        split_ifs with hlt
        · rw [reparam_left]; dsimp only [t_lo]; rw [min_eq_left hlt.le, hf₅_tb]
        · have hgt : t_a < t_b := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm htb_ta)
          rw [reverseCurve_left, reparam_right f₅ t_lo t_hi 0 zero_lt_one]
          dsimp only [t_hi]; rw [max_eq_left hgt.le, hf₅_tb]
      have hf₇1 : f₇ 1 = a₀ := by
        dsimp only [f₇]
        split_ifs with hlt
        · rw [reparam_right f₅ t_lo t_hi 0 zero_lt_one]
          dsimp only [t_hi]; rw [max_eq_right hlt.le, hf₅_ta]
        · have hgt : t_a < t_b := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm htb_ta)
          rw [reverseCurve_right, reparam_left]; dsimp only [t_lo]; rw [min_eq_right hgt.le, hf₅_ta]
      have hf₇_img : intervalImage f₇ 0 1 = intervalImage f₅ t_lo t_hi := by
        dsimp only [f₇]
        split_ifs
        · exact intervalImage_reparam f₅ ht_lo_lt zero_lt_one
        · rw [intervalImage_reverseCurve]
          exact intervalImage_reparam f₅ ht_lo_lt zero_lt_one
      have hdisj_f₆_f₇ : Disjoint (intervalImage f₆ 0 1) (intervalImage f₇ 0 1) := by
        rw [hf₇_img, disjoint_left]
        intro z hz₆ hz₇
        obtain ⟨y₂, hy₂, hdy₂⟩ := hf₆_close z hz₆
        obtain ⟨⟨y₃, hy₃, hdy₃⟩, -⟩ := hf₅_sub_close z hz₇
        have htri : dist y₂ y₃ ≤ dist y₂ z + dist z y₃ := dist_triangle y₂ z y₃
        have hge : h ≤ dist y₂ y₃ :=
          hh_f₂lam.trans (setDist_le_dist hy₂ (Or.inl (Or.inr hy₃)))
        rw [dist_comm y₂ z] at htri
        linarith
      exact filippovParity_eq_of_joinsIn_closedStrip hf₆_pl hf₆_p hf₆_l hlx₀ hx₀p hb₀x ha₀x
        hf₇_pl.continuousOn hf₇0 hf₇1 hdisj_f₆_f₇ fun z hz ↦
          (hf₅_sub_close z (hf₇_img ▸ hz)).2
  have hN6_c : filippovParity f₆ 0 1 c = 0 := hN6_c_b₀.trans (hN6_b₀_a₀.trans hN6_a₀)
  have h01 : (0 : ZMod 2) = 1 := by
    rw [← hN4_0, ← hN4_c, hN4_add, hN5_c, hN6_c, add_zero]
  exact zero_ne_one h01

/-! ### Public Separation Theorem and Weak Jordan Theorem -/

/-- Filippov's Step 3 separation theorem: for any circuit `f` on `[a, b]`, there exist two
distinct points `c, d ∈ (intervalImage f a b)ᶜ` such that every PL map `g` on any `[a', b']`
joining `c` to `d` meets `intervalImage f a b`. -/
theorem exists_separated_points_compl_circuit_filippov {f : ℝ → Plane} {a b : ℝ}
    (hf : IsCircuit f a b) :
    ∃ c d : Plane, c ∈ (intervalImage f a b)ᶜ ∧ d ∈ (intervalImage f a b)ᶜ ∧ c ≠ d ∧
      ∀ (g : ℝ → Plane) (a' b' : ℝ), IsPLMap g a' b' → JoinsIn g a' b' c d Set.univ →
        (intervalImage g a' b' ∩ intervalImage f a b).Nonempty := by
  have hcomp : IsCompact (intervalImage f a b) := isCompact_intervalImage hf.continuousOn
  have hne : (intervalImage f a b).Nonempty := ⟨f a, a, left_mem_Icc.mpr hf.lt.le, rfl⟩
  obtain ⟨_, v₀, _, _, _, _, _, _, _, hv₀_min, _, _⟩ :=
    exists_extremal_coords_of_isCompact hcomp hne
  let shift : Plane := planePt (1 - coordX v₀) 0
  let f' : ℝ → Plane := fun t ↦ f t + shift
  have hf' : IsCircuit f' a b := isCircuit_add_const hf shift
  have hpos : ∀ z ∈ intervalImage f' a b, 0 < coordX z := by
    rintro z ⟨t, ht, rfl⟩
    have hle : coordX v₀ ≤ coordX (f t) := hv₀_min (f t) ⟨t, ht, rfl⟩
    simp only [f', shift, coordX_add, coordX_planePt]
    linarith
  obtain ⟨c, hc_not, h0_not, hc_ne_0, hsep⟩ :=
    exists_separated_points_compl_circuit_posX hf' hpos
  refine ⟨c - shift, -shift, ?_, ?_, ?_, fun g a' b' hg_pl hg_join ↦ ?_⟩
  · rintro ⟨t, ht, hft⟩; exact hc_not ⟨t, ht, by simp [f', hft]⟩
  · rintro ⟨t, ht, hft⟩; exact h0_not ⟨t, ht, by simp [f', hft]⟩
  · intro heq
    exact hc_ne_0 (by
      have h : (c - shift) + shift = -shift + shift := congrArg (· + shift) heq
      simpa using h)
  · let g₀ : ℝ → Plane := reparam g a' b' 0 1
    have hg₀_pl : IsPLMap g₀ 0 1 := hg_pl.reparam zero_lt_one
    let g' : ℝ → Plane := fun t ↦ g₀ t + shift
    have hg'_pl : IsPLMap g' 0 1 := isPLMap_add_const hg₀_pl shift
    have hg'_join : JoinsIn g' 0 1 c 0 Set.univ := by
      refine ⟨zero_lt_one, ?_, ?_, subset_univ _⟩
      · have h0 : g₀ 0 = c - shift := (reparam_left g a' b' 0 1).trans hg_join.2.1
        simp [g', h0]
      · have h1 : g₀ 1 = -shift := (reparam_right g a' b' 0 zero_lt_one).trans hg_join.2.2.1
        simp [g', h1]
    obtain ⟨z, ⟨t₁, ht₁, hz₁⟩, ⟨t₂, ht₂, hz₂⟩⟩ := hsep g' hg'_pl hg'_join
    have hfg : g₀ t₁ = f t₂ := add_right_cancel (hz₁.trans hz₂.symm)
    rw [← intervalImage_reparam g hg_pl.lt zero_lt_one]
    exact ⟨g₀ t₁, ⟨t₁, ht₁, rfl⟩, ⟨t₂, ht₂, hfg.symm⟩⟩

/-- **Weak Jordan Theorem** (Filippov's proof): the complement `(intervalImage f a b)ᶜ` of any
circuit `f` on `[a, b]` in `Plane` is not connected. -/
theorem weak_jordan_theorem_filippov {f : ℝ → Plane} {a b : ℝ} (hf : IsCircuit f a b) :
    ¬ IsConnected (intervalImage f a b)ᶜ := by
  intro hconn
  obtain ⟨c, d, hc, hd, hcd, hsep⟩ := exists_separated_points_compl_circuit_filippov hf
  obtain ⟨g, hg_plArc, hg_join⟩ := exists_plArc_joinsIn_of_isOpen_isConnected
    (isOpen_compl_intervalImage hf.continuousOn) hconn hc hd hcd
  obtain ⟨z, hzg, hzf⟩ := hsep g 0 1 hg_plArc.1
    ⟨hg_join.1, hg_join.2.1, hg_join.2.2.1, subset_univ _⟩
  exact hg_join.2.2.2 hzg hzf

/-- **Weak Jordan Theorem (cuts form, Filippov's proof)**: for any circuit `f` on `[a, b]`
in `Plane`, there exist two open sets `A, B` cutting `(intervalImage f a b)ᶜ`. -/
theorem exists_cuts_compl_circuit_filippov {f : ℝ → Plane} {a b : ℝ} (hf : IsCircuit f a b) :
    ∃ A B : Set Plane, Cuts A B (intervalImage f a b)ᶜ := by
  rw [exists_cuts_iff_not_isPreconnected]
  intro hpre
  obtain ⟨c, d, hc, hd, hcd, hsep⟩ := exists_separated_points_compl_circuit_filippov hf
  obtain ⟨g, hg_plArc, hg_join⟩ := exists_plArc_joinsIn_of_isOpen_isConnected
    (isOpen_compl_intervalImage hf.continuousOn) ⟨⟨c, hc⟩, hpre⟩ hc hd hcd
  obtain ⟨z, hzg, hzf⟩ := hsep g 0 1 hg_plArc.1
    ⟨hg_join.1, hg_join.2.1, hg_join.2.2.1, subset_univ _⟩
  exact hg_join.2.2.2 hzg hzf

end Papers.arxiv_2604_04296
