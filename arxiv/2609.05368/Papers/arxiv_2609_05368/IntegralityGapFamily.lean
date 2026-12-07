module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Stamoulis, "Integrality Gap Bounds
   for the Goemans-Linial SDP on Finite Abelian Cayley Graphs", arXiv:2609.05368,
   https://arxiv.org/abs/2609.05368v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_05368.CycleTorusSpectra

import Mathlib.Tactic.IntervalCases

/-!
# Explicit `16/15` Goemans–Linial Integrality-Gap Family on Finite Abelian Cayley Graphs

This module formalizes the explicit 10-vertex Cayley graph $C = \mathrm{Cay}(\mathbb{Z}_{10},
\{\pm 1, \pm 3\})$ and its infinite $k$-fold Cartesian-power family
$G_k = C^{\square k} = \mathrm{Cay}((\mathbb{Z}_{10})^k, \bigcup_{i=1}^k \{e_i(\pm 1),
e_i(\pm 3)\})$ from `arXiv:2609.05368v1` under standard Lean axioms:

1. **10-vertex seed graph (`seedTenCayley`)**: 4-regular bipartite connected Cayley graph on
   `ZMod 10`, exact character Laplacian spectrum (`0`, `3/4`, `5/4`, `2`), spectral gap
   `lambda2_seedTenCayley = 3/4`, explicit Goemans–Linial feasible semimetric
   `seedTenMetric = (1/4) d_{χ_1} + (1/4) d_{χ_3}` proving `glSDP_seedTenCayley = 3/4`, bipartite
   parity edge-counting proof of `sparsestCut_seedTenCayley = 4/5` (attained on
   `halfCircleZMod 10 = {0, 1, 2, 3, 4}`), and exact integrality gap
   `integrality_gap_seedTenCayley = 16/15`.
2. **Infinite Cartesian-power family (`seedTenPower k`)**: connected `4 * k`-regular Cayley graphs
   on `10 ^ k` vertices, identification `seedTenPower_eq_boxPower` with `seedTenCayley.boxPower k`,
   exact scaling `lambda2_seedTenPower = 3 / (4 * k)`, `glSDP_seedTenPower = 3 / (4 * k)`, and
   `sparsestCut_seedTenPower = 4 / (5 * k)`, and constant integrality gap
   `integrality_gap_seedTenPower = 16/15` for all `k ≥ 1`.

## Main declarations

- `Papers.arxiv_2609_05368.seedTenMultiset`,
  `Papers.arxiv_2609_05368.isValidCayleyMultiset_seedTenMultiset`,
  `Papers.arxiv_2609_05368.seedTenCayley`,
  `Papers.arxiv_2609_05368.isConnected_seedTenCayley`,
  `Papers.arxiv_2609_05368.charLapEigenvalue_seedTenMultiset`,
  `Papers.arxiv_2609_05368.lambda2_seedTenCayley`,
  `Papers.arxiv_2609_05368.seedTenMetric`,
  `Papers.arxiv_2609_05368.seedTenMetric_eq_ite`,
  `Papers.arxiv_2609_05368.isGLFeasible_seedTenMetric`,
  `Papers.arxiv_2609_05368.glSDP_seedTenCayley`,
  `Papers.arxiv_2609_05368.sparsestCut_seedTenCayley`,
  `Papers.arxiv_2609_05368.integrality_gap_seedTenCayley`
- `Papers.arxiv_2609_05368.seedTenPowerMultiset`,
  `Papers.arxiv_2609_05368.isValidCayleyMultiset_seedTenPowerMultiset`,
  `Papers.arxiv_2609_05368.seedTenPower`,
  `Papers.arxiv_2609_05368.seedTenPower_eq_boxPower`,
  `Papers.arxiv_2609_05368.isConnected_seedTenPower`,
  `Papers.arxiv_2609_05368.card_seedTenPower_vertices`,
  `Papers.arxiv_2609_05368.lambda2_seedTenPower`,
  `Papers.arxiv_2609_05368.isGLFeasible_coordAvgMetric_seedTenMetric`,
  `Papers.arxiv_2609_05368.glSDP_seedTenPower`,
  `Papers.arxiv_2609_05368.sparsestCut_seedTenPower`,
  `Papers.arxiv_2609_05368.integrality_gap_seedTenPower`

## Source correspondence

Corresponds to `CayleyCharacterGeometry_Final_4_Sept.tex`:
- Section 1.1 (l. 235) & Section 6.4 (ll. 1301–1438):
  `seedTenCayley`, `lambda2_seedTenCayley`, `seedTenMetric`, `isGLFeasible_seedTenMetric`,
  `glSDP_seedTenCayley`, `sparsestCut_seedTenCayley`, `integrality_gap_seedTenCayley`,
  `seedTenPower`, `seedTenPower_eq_boxPower`, `lambda2_seedTenPower`, `glSDP_seedTenPower`,
  `sparsestCut_seedTenPower`, `integrality_gap_seedTenPower`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2609_05368

/-! ### 1. Explicit `16/15` Integrality-Gap Seed on `ZMod 10` -/

section SeedTen

private lemma sum_finset_multiset_map {α β : Type*} [Fintype α] (S : Multiset β)
    (g : α → β → ℝ) :
    (∑ x : α, (S.map fun s ↦ g x s).sum) = (S.map fun s ↦ ∑ x : α, g x s).sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons s T ih => simp [Finset.sum_add_distrib, ih]

/-- Generator multiset `{1, -1, 3, -3}` of degree `4` on `ZMod 10`. -/
def seedTenMultiset : Multiset (ZMod 10) :=
  (1 : ZMod 10) ::ₘ (-1 : ZMod 10) ::ₘ (3 : ZMod 10) ::ₘ (-3 : ZMod 10) ::ₘ 0

/-- Definitional unfolding of `seedTenMultiset`. -/
theorem seedTenMultiset_def : seedTenMultiset =
    (1 : ZMod 10) ::ₘ (-1 : ZMod 10) ::ₘ (3 : ZMod 10) ::ₘ (-3 : ZMod 10) ::ₘ 0 :=
  by rfl

/-- The generator multiset `seedTenMultiset` has cardinality `4`. -/
@[simp, grind =]
theorem card_seedTenMultiset : seedTenMultiset.card = 4 := by rfl

/-- `seedTenMultiset` is a valid primal Cayley generator multiset on `ZMod 10`. -/
theorem isValidCayleyMultiset_seedTenMultiset : IsValidCayleyMultiset seedTenMultiset := by
  refine ⟨by simp [seedTenMultiset_def], ?_, by decide⟩
  rw [isSymmMultiset_def]
  decide

/-- The 10-vertex 4-regular bipartite Cayley graph `C = Cay(ZMod 10, {±1, ±3})`. -/
noncomputable def seedTenCayley : RegularMultigraph (ZMod 10) :=
  isValidCayleyMultiset_seedTenMultiset.cayley

/-- Definitional unfolding of `seedTenCayley`. -/
theorem seedTenCayley_def : seedTenCayley = isValidCayleyMultiset_seedTenMultiset.cayley := by rfl

/-- The regularity degree of `seedTenCayley` equals `4`. -/
@[simp, grind =]
theorem degree_seedTenCayley : seedTenCayley.degree = 4 := by
  rw [seedTenCayley_def, IsValidCayleyMultiset.degree_cayley, card_seedTenMultiset]

/-- The 10-vertex seed graph `seedTenCayley` is walk-connected. -/
theorem isConnected_seedTenCayley : seedTenCayley.IsConnected := by
  rw [seedTenCayley_def, IsValidCayleyMultiset.cayley_def, isConnected_cayleyMultigraph_iff,
    AddSubgroup.eq_top_iff']
  intro x
  have h1 : (1 : ZMod 10) ∈ AddSubgroup.closure {s : ZMod 10 | s ∈ seedTenMultiset} :=
    AddSubgroup.subset_closure (by simp [seedTenMultiset_def])
  have hx : x = x.val • (1 : ZMod 10) := by rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
  rw [hx]
  exact AddSubgroup.nsmul_mem _ h1 x.val

private lemma cos_pi_div_five_eq : Real.cos (Real.pi / 5) = (1 + Real.sqrt 5) / 4 :=
  Real.cos_pi_div_five

private lemma cos_three_pi_div_five_eq :
    Real.cos (3 * Real.pi / 5) = (1 - Real.sqrt 5) / 4 := by
  have h : 3 * Real.pi / 5 = Real.pi - 2 * Real.pi / 5 := by ring
  rw [h, Real.cos_pi_sub, cos_two_pi_div_five]
  ring

private lemma stdAddChar_ten_re_1 : (ZMod.stdAddChar (1 : ZMod 10)).re = (1 + Real.sqrt 5) / 4 := by
  rw [zmod_stdAddChar_re, show (1 : ZMod 10).val = 1 by decide]
  norm_num; rw [show 2 * Real.pi / 10 = Real.pi / 5 by ring, cos_pi_div_five_eq]

private lemma stdAddChar_ten_re_2 : (ZMod.stdAddChar (2 : ZMod 10)).re = (Real.sqrt 5 - 1) / 4 := by
  rw [zmod_stdAddChar_re, show (2 : ZMod 10).val = 2 by decide]
  norm_num; rw [show 2 * Real.pi * 2 / 10 = 2 * Real.pi / 5 by ring, cos_two_pi_div_five]

private lemma stdAddChar_ten_re_3 : (ZMod.stdAddChar (3 : ZMod 10)).re = (1 - Real.sqrt 5) / 4 := by
  rw [zmod_stdAddChar_re, show (3 : ZMod 10).val = 3 by decide]
  norm_num; rw [show 2 * Real.pi * 3 / 10 = 3 * Real.pi / 5 by ring, cos_three_pi_div_five_eq]

private lemma stdAddChar_ten_re_4 :
    (ZMod.stdAddChar (4 : ZMod 10)).re = (-1 - Real.sqrt 5) / 4 := by
  rw [zmod_stdAddChar_re, show (4 : ZMod 10).val = 4 by decide]
  norm_num
  rw [show 2 * Real.pi * 4 / 10 = Real.pi - Real.pi / 5 by ring, Real.cos_pi_sub,
    cos_pi_div_five_eq]
  ring

private lemma stdAddChar_ten_re_5 : (ZMod.stdAddChar (5 : ZMod 10)).re = -1 := by
  rw [zmod_stdAddChar_re, show (5 : ZMod 10).val = 5 by decide]
  norm_num; rw [show 2 * Real.pi * 5 / 10 = Real.pi by ring, Real.cos_pi]

private def seedTenSumZ (t : ZMod 10) : ℤ :=
  if t = 0 then 4
  else if t = 1 ∨ t = 3 ∨ t = 7 ∨ t = 9 then 1
  else if t = 2 ∨ t = 4 ∨ t = 6 ∨ t = 8 then -1
  else -4

private def seedTenProfileZ (t : ZMod 10) : ℤ :=
  if t = 0 then 0
  else if t = 1 ∨ t = 3 ∨ t = 7 ∨ t = 9 then 3
  else if t = 2 ∨ t = 4 ∨ t = 6 ∨ t = 8 then 5
  else 8

private lemma stdAddChar_ten_re_add_three (t : ZMod 10) :
    (ZMod.stdAddChar t).re + (ZMod.stdAddChar (3 * t)).re = (seedTenSumZ t : ℝ) / 2 := by
  have hneg : ∀ u : ZMod 10, (ZMod.stdAddChar (-u)).re = (ZMod.stdAddChar u).re :=
    addChar_re_neg (ZMod.stdAddChar (N := 10))
  have hsymm : ∀ u : ZMod 10,
      (ZMod.stdAddChar (-u)).re + (ZMod.stdAddChar (3 * -u)).re =
      (ZMod.stdAddChar u).re + (ZMod.stdAddChar (3 * u)).re := fun u ↦ by
    rw [mul_neg, hneg u, hneg (3 * u)]
  have hsz : ∀ u : ZMod 10, seedTenSumZ (-u) = seedTenSumZ u := by decide
  have h1 : (ZMod.stdAddChar (1 : ZMod 10)).re + (ZMod.stdAddChar (3 * (1 : ZMod 10))).re =
      (seedTenSumZ 1 : ℝ) / 2 := by
    rw [show seedTenSumZ 1 = 1 from by decide, show (3 : ZMod 10) * 1 = 3 from by decide,
      stdAddChar_ten_re_1, stdAddChar_ten_re_3]; norm_num; ring
  have h2 : (ZMod.stdAddChar (2 : ZMod 10)).re + (ZMod.stdAddChar (3 * (2 : ZMod 10))).re =
      (seedTenSumZ 2 : ℝ) / 2 := by
    rw [show seedTenSumZ 2 = -1 from by decide,
      show (3 : ZMod 10) * 2 = -(4 : ZMod 10) from by decide, hneg,
      stdAddChar_ten_re_2, stdAddChar_ten_re_4]; norm_num; ring
  have h3 : (ZMod.stdAddChar (3 : ZMod 10)).re + (ZMod.stdAddChar (3 * (3 : ZMod 10))).re =
      (seedTenSumZ 3 : ℝ) / 2 := by
    rw [show seedTenSumZ 3 = 1 from by decide,
      show (3 : ZMod 10) * 3 = -(1 : ZMod 10) from by decide, hneg,
      stdAddChar_ten_re_3, stdAddChar_ten_re_1]; norm_num; ring
  have h4 : (ZMod.stdAddChar (4 : ZMod 10)).re + (ZMod.stdAddChar (3 * (4 : ZMod 10))).re =
      (seedTenSumZ 4 : ℝ) / 2 := by
    rw [show seedTenSumZ 4 = -1 from by decide, show (3 : ZMod 10) * 4 = 2 from by decide,
      stdAddChar_ten_re_4, stdAddChar_ten_re_2]; norm_num; ring
  have ht : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨
      t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 := by revert t; decide
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [seedTenSumZ]; norm_num
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · rw [show seedTenSumZ 5 = -4 from by decide, show (3 : ZMod 10) * 5 = 5 from by decide,
      stdAddChar_ten_re_5]; norm_num
  · rw [show (6 : ZMod 10) = -4 from by decide, hsymm, hsz, h4]
  · rw [show (7 : ZMod 10) = -3 from by decide, hsymm, hsz, h3]
  · rw [show (8 : ZMod 10) = -2 from by decide, hsymm, hsz, h2]
  · rw [show (9 : ZMod 10) = -1 from by decide, hsymm, hsz, h1]

private lemma one_sub_half_stdAddChar_add_three (t : ZMod 10) :
    1 - (1 / 2 : ℝ) * ((ZMod.stdAddChar t).re + (ZMod.stdAddChar (3 * t)).re) =
      (seedTenProfileZ t : ℝ) / 4 := by
  rw [stdAddChar_ten_re_add_three t]
  have hq : 4 - seedTenSumZ t = seedTenProfileZ t := by revert t; decide
  have hqR : (4 : ℝ) - (seedTenSumZ t : ℝ) = (seedTenProfileZ t : ℝ) := by exact_mod_cast hq
  linarith

/-- Exact character Laplacian spectrum of `seedTenMultiset`: on the `j`-th character
`ZMod.stdAddChar.mulShift j`, `charLapEigenvalue` equals `0` at `j = 0`, `3/4` on `{±1, ±3}`,
`5/4` on `{±2, ±4}`, and `2` at `j = 5`. -/
theorem charLapEigenvalue_seedTenMultiset (j : ZMod 10) :
    charLapEigenvalue seedTenMultiset (ZMod.stdAddChar.mulShift j) =
      if j = 0 then 0
      else if j = 1 ∨ j = 3 ∨ j = 7 ∨ j = 9 then 3 / 4
      else if j = 2 ∨ j = 4 ∨ j = 6 ∨ j = 8 then 5 / 4
      else 2 := by
  rw [charLapEigenvalue_eq_one_sub_re]
  have hsum : (seedTenMultiset.map fun s ↦ (ZMod.stdAddChar.mulShift j s).re).sum =
      2 * ((ZMod.stdAddChar j).re + (ZMod.stdAddChar (3 * j)).re) := by
    simp only [seedTenMultiset_def, Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons,
      Multiset.sum_zero, add_zero, AddChar.mulShift_apply]
    have hm1 : j * 1 = j := mul_one j
    have hm_n1 : j * (-1 : ZMod 10) = -j := mul_neg_one j
    have hm3 : j * 3 = 3 * j := mul_comm j 3
    have hm_n3 : j * (-3 : ZMod 10) = -(3 * j) := by ring
    rw [hm1, hm_n1, hm3, hm_n3, addChar_re_neg, addChar_re_neg]
    ring
  rw [hsum, card_seedTenMultiset]
  have hdiv : 1 - (1 / ((4 : ℕ) : ℝ)) *
      (2 * ((ZMod.stdAddChar j).re + (ZMod.stdAddChar (3 * j)).re)) =
      1 - (1 / 2 : ℝ) * ((ZMod.stdAddChar j).re + (ZMod.stdAddChar (3 * j)).re) := by
    norm_num; ring
  rw [hdiv, one_sub_half_stdAddChar_add_three j]
  simp only [seedTenProfileZ]
  split_ifs <;> norm_num

/-- Exact spectral gap of the 10-vertex seed graph: `seedTenCayley.lambda2 = 3 / 4`. -/
theorem lambda2_seedTenCayley : seedTenCayley.lambda2 = 3 / 4 := by
  rw [seedTenCayley_def, isValidCayleyMultiset_seedTenMultiset.lambda2_cayley]
  have h1_ne : ZMod.stdAddChar.mulShift (1 : ZMod 10) ≠ 1 := by
    intro h
    have h01 := (zmod_mulShift_eq_one_iff (1 : ZMod 10)).mp h
    exact absurd h01 (by decide)
  have h1_eig : charLapEigenvalue seedTenMultiset (ZMod.stdAddChar.mulShift (1 : ZMod 10)) =
      3 / 4 := by
    rw [charLapEigenvalue_seedTenMultiset]
    simp [show (1 : ZMod 10) ≠ 0 by decide]
  refine le_antisymm ?_ ?_
  · rw [← h1_eig]
    exact csInf_le ⟨0, fun _ ⟨ψ, _, hψ⟩ ↦ hψ ▸ charLapEigenvalue_nonneg _ ψ⟩
      ⟨ZMod.stdAddChar.mulShift 1, h1_ne, rfl⟩
  · refine le_csInf ⟨charLapEigenvalue seedTenMultiset (ZMod.stdAddChar.mulShift 1),
      ZMod.stdAddChar.mulShift 1, h1_ne, rfl⟩ ?_
    rintro _ ⟨χ, hχ, rfl⟩
    obtain ⟨j, rfl⟩ := zmod_addChar_eq_mulShift χ
    have hj0 : j ≠ 0 := fun hj ↦ hχ ((zmod_mulShift_eq_one_iff j).mpr hj)
    rw [charLapEigenvalue_seedTenMultiset]
    split_ifs with h0
    · exact absurd h0 hj0
    · norm_num
    · norm_num
    · norm_num

/-- Explicit Goemans–Linial feasible semimetric
$d_0 = \frac{1}{4} d_{\chi_1} + \frac{1}{4} d_{\chi_3}$ on `ZMod 10`. -/
noncomputable def seedTenMetric (x y : ZMod 10) : ℝ :=
  (1 / 4) * charMetric (1 • (ZMod.stdAddChar : AddChar (ZMod 10) ℂ)) x y +
    (1 / 4) * charMetric (3 • (ZMod.stdAddChar : AddChar (ZMod 10) ℂ)) x y

/-- Definitional unfolding of `seedTenMetric`. -/
theorem seedTenMetric_def (x y : ZMod 10) :
    seedTenMetric x y =
      (1 / 4) * charMetric (1 • (ZMod.stdAddChar : AddChar (ZMod 10) ℂ)) x y +
      (1 / 4) * charMetric (3 • (ZMod.stdAddChar : AddChar (ZMod 10) ℂ)) x y :=
  by rfl

private lemma nsmul_stdAddChar_apply {r : ℕ} [NeZero r] (n : ℕ) (t : ZMod r) :
    (n • (ZMod.stdAddChar : AddChar (ZMod r) ℂ)) t = ZMod.stdAddChar ((n : ZMod r) * t) := by
  rw [AddChar.nsmul_apply, ← (ZMod.stdAddChar (N := r)).map_nsmul_eq_pow, nsmul_eq_mul]

/-- Exact 4-case value table for `seedTenMetric x y` as a function of `y - x ∈ ZMod 10`. -/
theorem seedTenMetric_eq_ite (x y : ZMod 10) :
    seedTenMetric x y =
      if y - x = 0 then 0
      else if y - x = 1 ∨ y - x = 3 ∨ y - x = 7 ∨ y - x = 9 then 3 / 4
      else if y - x = 2 ∨ y - x = 4 ∨ y - x = 6 ∨ y - x = 8 then 5 / 4
      else 2 := by
  rw [seedTenMetric_def, charMetric_eq_two_mul_one_sub_re, charMetric_eq_two_mul_one_sub_re,
    nsmul_stdAddChar_apply, nsmul_stdAddChar_apply]
  have h1 : ((1 : ℕ) : ZMod 10) * (y - x) = y - x := by simp
  have h3 : ((3 : ℕ) : ZMod 10) * (y - x) = 3 * (y - x) := by norm_num
  rw [h1, h3]
  have halg : (1 / 4 : ℝ) * (2 * (1 - (ZMod.stdAddChar (y - x)).re)) +
      (1 / 4 : ℝ) * (2 * (1 - (ZMod.stdAddChar (3 * (y - x))).re)) =
      1 - (1 / 2 : ℝ) * ((ZMod.stdAddChar (y - x)).re + (ZMod.stdAddChar (3 * (y - x))).re) := by
    ring
  rw [halg, one_sub_half_stdAddChar_add_three (y - x)]
  simp only [seedTenProfileZ]
  split_ifs <;> norm_num

/-- `seedTenMetric` is squared Euclidean and satisfies all triangle inequalities on `ZMod 10`,
hence is feasible for the Goemans–Linial SDP relaxation. -/
theorem isGLFeasible_seedTenMetric : IsGLFeasible seedTenMetric := by
  refine ⟨?_, ?_⟩
  · let χ₁ : AddChar (ZMod 10) ℂ := 1 • ZMod.stdAddChar
    let χ₃ : AddChar (ZMod 10) ℂ := 3 • ZMod.stdAddChar
    let v : ZMod 10 → EuclideanSpace ℝ (Fin 4) := fun x ↦
      WithLp.toLp 2 ![ (1 / 2) * (χ₁ x).re, (1 / 2) * (χ₁ x).im,
        (1 / 2) * (χ₃ x).re, (1 / 2) * (χ₃ x).im ]
    refine ⟨4, v, fun x y ↦ ?_⟩
    rw [seedTenMetric_def, charMetric_apply, charMetric_apply, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_four]
    simp only [v, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons,
      Real.norm_eq_abs, sq_abs]
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    change (1 / 4) * (((χ₁ x).re - (χ₁ y).re) * ((χ₁ x).re - (χ₁ y).re) +
        ((χ₁ x).im - (χ₁ y).im) * ((χ₁ x).im - (χ₁ y).im)) +
      (1 / 4) * (((χ₃ x).re - (χ₃ y).re) * ((χ₃ x).re - (χ₃ y).re) +
        ((χ₃ x).im - (χ₃ y).im) * ((χ₃ x).im - (χ₃ y).im)) = _
    ring
  · intro x y z
    have htri_int : ∀ u v : ZMod 10, seedTenProfileZ (u + v) ≤
        seedTenProfileZ u + seedTenProfileZ v := by decide
    have hcast : ∀ a b : ZMod 10, seedTenMetric a b = (seedTenProfileZ (b - a) : ℝ) / 4 :=
      fun a b ↦ by rw [seedTenMetric_eq_ite]; simp only [seedTenProfileZ]; split_ifs <;> norm_num
    rw [hcast x z, hcast x y, hcast y z, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    rw [show z - x = (y - x) + (z - y) by abel]
    exact_mod_cast htri_int (y - x) (z - y)

/-- Exact edge expectation `seedTenCayley.metricNumerator seedTenMetric = 3 / 4`. -/
theorem metricNumerator_seedTenMetric : seedTenCayley.metricNumerator seedTenMetric = 3 / 4 := by
  have hlin : seedTenCayley.metricNumerator seedTenMetric =
      (1 / 4) * seedTenCayley.metricNumerator
        (charMetric (1 • (ZMod.stdAddChar : AddChar (ZMod 10) ℂ))) +
      (1 / 4) * seedTenCayley.metricNumerator
        (charMetric (3 • (ZMod.stdAddChar : AddChar (ZMod 10) ℂ))) := by
    simp only [RegularMultigraph.metricNumerator_def, seedTenMetric_def, mul_add]
    simp_rw [← mul_assoc, mul_comm (_ : ℝ) (1 / 4), mul_assoc, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    ring
  have hχ₁_eq : (1 • (ZMod.stdAddChar : AddChar (ZMod 10) ℂ)) = ZMod.stdAddChar.mulShift 1 := by
    ext t; rw [nsmul_stdAddChar_apply, AddChar.mulShift_apply]; simp
  have hχ₃_eq : (3 • (ZMod.stdAddChar : AddChar (ZMod 10) ℂ)) = ZMod.stdAddChar.mulShift 3 := by
    ext t; rw [nsmul_stdAddChar_apply, AddChar.mulShift_apply]; norm_num
  rw [hlin, seedTenCayley_def, IsValidCayleyMultiset.cayley_def, metricNumerator_charMetric,
    metricNumerator_charMetric, hχ₁_eq, hχ₃_eq, charLapEigenvalue_seedTenMultiset,
    charLapEigenvalue_seedTenMultiset]
  simp [show (1 : ZMod 10) ≠ 0 by decide, show (3 : ZMod 10) ≠ 0 by decide]
  norm_num

/-- Exact all-pairs expectation `metricDenominator seedTenMetric = 1`. -/
theorem metricDenominator_seedTenMetric : metricDenominator seedTenMetric = 1 := by
  have hlin : metricDenominator seedTenMetric =
      (1 / 4) * metricDenominator (charMetric (1 • (ZMod.stdAddChar : AddChar (ZMod 10) ℂ))) +
      (1 / 4) * metricDenominator (charMetric (3 • (ZMod.stdAddChar : AddChar (ZMod 10) ℂ))) := by
    simp only [metricDenominator_def, seedTenMetric_def, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hχ₁_ne : (1 • (ZMod.stdAddChar : AddChar (ZMod 10) ℂ)) ≠ 1 := by
    intro h
    have h1 := congrArg (fun ψ : AddChar (ZMod 10) ℂ ↦ ψ 1) h
    rw [nsmul_stdAddChar_apply, one_apply] at h1
    simp only [Nat.cast_one, mul_one, ← (ZMod.stdAddChar (N := 10)).map_zero_eq_one] at h1
    exact absurd (ZMod.injective_stdAddChar h1) (by decide)
  have hχ₃_ne : (3 • (ZMod.stdAddChar : AddChar (ZMod 10) ℂ)) ≠ 1 := by
    intro h
    have h1 := congrArg (fun ψ : AddChar (ZMod 10) ℂ ↦ ψ 1) h
    rw [nsmul_stdAddChar_apply, one_apply] at h1
    simp only [Nat.cast_ofNat, mul_one, ← (ZMod.stdAddChar (N := 10)).map_zero_eq_one] at h1
    exact absurd (ZMod.injective_stdAddChar h1) (by decide)
  rw [hlin, metricDenominator_charMetric hχ₁_ne, metricDenominator_charMetric hχ₃_ne]
  norm_num

/-- Exact Goemans–Linial SDP value of `seedTenCayley`: `seedTenCayley.glSDP = 3 / 4`. -/
theorem glSDP_seedTenCayley : seedTenCayley.glSDP = 3 / 4 := by
  have : Nontrivial (ZMod 10) := isValidCayleyMultiset_seedTenMultiset.nontrivial
  refine le_antisymm ?_ ?_
  · have hle := seedTenCayley.glSDP_le_of_isGLFeasible isGLFeasible_seedTenMetric
      (by rw [metricDenominator_seedTenMetric]; norm_num)
    rw [metricNumerator_seedTenMetric, metricDenominator_seedTenMetric, div_one] at hle
    exact hle
  · rw [← lambda2_seedTenCayley]
    exact seedTenCayley.lambda2_le_glSDP

private lemma cutSparsity_seedTen_halfCircle :
    seedTenCayley.cutSparsity (halfCircleZMod 10) = 4 / 5 := by
  classical
  have hden : cutDenominator (halfCircleZMod 10) = 1 / 2 := by
    rw [cutDenominator_halfCircleZMod (by decide)]; norm_num
  have hnum : seedTenCayley.cutNumerator (halfCircleZMod 10) = 2 / 5 := by
    rw [seedTenCayley_def, IsValidCayleyMultiset.cayley_def, cutNumerator_cayleyMultigraph,
      sum_finset_multiset_map]
    have hcross : ∀ (s : ZMod 10) (n : ℕ), n < 10 → (n : ZMod 10) = s →
        (∑ x : ZMod 10, cutMetric (halfCircleZMod 10) x (x + s)) =
          2 * (cycleDist 10 n : ℝ) := fun s n hn hns ↦ by
      rw [← hns, sum_cutMetric_halfCircleZMod (by decide) hn]
    have hc1 := hcross 1 1 (by decide) (by decide)
    have hcn1 := hcross (-1) 9 (by decide) (by decide)
    have hc3 := hcross 3 3 (by decide) (by decide)
    have hcn3 := hcross (-3) 7 (by decide) (by decide)
    simp only [seedTenMultiset_def, Multiset.map_cons, Multiset.map_zero, Multiset.sum_cons,
      Multiset.sum_zero, add_zero, hc1, hcn1, hc3, hcn3, ZMod.card, cycleDist_def]
    norm_num
  rw [RegularMultigraph.cutSparsity_def, hnum, hden]; norm_num

private lemma cutNumerator_eq_deg_sub_internal {V : Type*} [Fintype V] (H : RegularMultigraph V)
    (F : Finset V) :
    H.cutNumerator (F : Set V) =
      (2 * (H.degree : ℝ) * (F.card : ℝ) - 2 * ∑ x ∈ F, ∑ y ∈ F, (H.edgeMult x y : ℝ)) /
        ((Fintype.card V : ℝ) * (H.degree : ℝ)) := by
  classical
  rw [H.cutNumerator_eq_metricNumerator_cutMetric, RegularMultigraph.metricNumerator_def]
  have hcardF : (Nat.card (F : Set V) : ℝ) = (F.card : ℝ) := by
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have h1 : (∑ x : V, ∑ y : V, (H.edgeMult x y : ℝ) * cutInd (F : Set V) x) =
      (H.degree : ℝ) * (F.card : ℝ) := by
    have hr : ∀ x : V, (∑ y : V, (H.edgeMult x y : ℝ) * cutInd (F : Set V) x) =
        (H.degree : ℝ) * cutInd (F : Set V) x := fun x ↦ by
      rw [← Finset.sum_mul, ← Nat.cast_sum, H.sum_edgeMult]
    simp_rw [hr, ← Finset.mul_sum, sum_cutInd, hcardF]
  have h2 : (∑ x : V, ∑ y : V, (H.edgeMult x y : ℝ) * cutInd (F : Set V) y) =
      (H.degree : ℝ) * (F.card : ℝ) := by
    rw [Finset.sum_comm]
    have hc : ∀ y : V, (∑ x : V, (H.edgeMult x y : ℝ) * cutInd (F : Set V) y) =
        (H.degree : ℝ) * cutInd (F : Set V) y := fun y ↦ by
      rw [← Finset.sum_mul, ← Nat.cast_sum, H.sum_edgeMult_left]
    simp_rw [hc, ← Finset.mul_sum, sum_cutInd, hcardF]
  have h3 : (∑ x : V, ∑ y : V, (H.edgeMult x y : ℝ) *
        (2 * cutInd (F : Set V) x * cutInd (F : Set V) y)) =
      2 * ∑ x ∈ F, ∑ y ∈ F, (H.edgeMult x y : ℝ) := by
    have hite : ∀ x y : V, (H.edgeMult x y : ℝ) *
        (2 * cutInd (F : Set V) x * cutInd (F : Set V) y) =
        2 * if x ∈ F then (if y ∈ F then (H.edgeMult x y : ℝ) else 0) else 0 := fun x y ↦ by
      by_cases hx : x ∈ F <;> by_cases hy : y ∈ F
      · simp [hx, hy, mul_comm]
      · simp [hx, hy]
      · simp [hx]
      · simp [hx]
    have hrow : ∀ x : V, (∑ y : V,
          if x ∈ F then (if y ∈ F then (H.edgeMult x y : ℝ) else 0) else 0) =
        if x ∈ F then ∑ y ∈ F, (H.edgeMult x y : ℝ) else 0 := fun x ↦ by
      by_cases hx : x ∈ F <;> simp [hx, Finset.sum_ite_mem]
    simp_rw [hite, ← Finset.mul_sum, hrow, Finset.sum_ite_mem, Finset.univ_inter]
  have hexp : ∀ x y : V, (H.edgeMult x y : ℝ) * cutMetric (F : Set V) x y =
      (H.edgeMult x y : ℝ) * cutInd (F : Set V) x + (H.edgeMult x y : ℝ) * cutInd (F : Set V) y -
        (H.edgeMult x y : ℝ) * (2 * cutInd (F : Set V) x * cutInd (F : Set V) y) := fun x y ↦ by
    by_cases hx : x ∈ F <;> by_cases hy : y ∈ F
    · simp [cutMetric_apply, hx, hy]; ring
    · simp [cutMetric_apply, hx, hy]
    · simp [cutMetric_apply, hx, hy]
    · simp [cutMetric_apply, hx, hy]
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, h1, h2, h3]
  ring

private lemma sum_ite_and_mem {α : Type*} [DecidableEq α] (F S₁ S₂ : Finset α)
    (h₁ : S₁ ⊆ F) (h₂ : S₂ ⊆ F) :
    ∑ x ∈ F, ∑ y ∈ F, (if x ∈ S₁ ∧ y ∈ S₂ then 1 else 0) = S₁.card * S₂.card := by
  have hpt : ∀ x ∈ F, ∑ y ∈ F, (if x ∈ S₁ ∧ y ∈ S₂ then 1 else 0) =
      if x ∈ S₁ then S₂.card else 0 := fun x _ ↦ by
    by_cases hx : x ∈ S₁
    · simp only [hx, true_and, ↓reduceIte, Finset.sum_boole, Nat.cast_id]
      congr 1; ext y; simp only [Finset.mem_filter]
      exact ⟨fun ⟨_, hy⟩ ↦ hy, fun hy ↦ ⟨h₂ hy, hy⟩⟩
    · simp [hx]
  rw [Finset.sum_congr rfl hpt]
  simp only [Finset.sum_ite_mem, Finset.inter_eq_right.mpr h₁, Finset.sum_const, smul_eq_mul]

private lemma four_div_five_le_cutSparsity_seedTen_of_card_le_five (B : Set (ZMod 10))
    (hB : IsNontrivialCut B) (hcard : Nat.card B ≤ 5) :
    4 / 5 ≤ seedTenCayley.cutSparsity B := by
  classical
  let F : Finset (ZMod 10) := Finset.univ.filter fun x ↦ x ∈ B
  have hFB : (F : Set (ZMod 10)) = B := by ext x; simp [F]
  have hF_card : F.card = Nat.card B := by
    rw [← hFB, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  let F₀ : Finset (ZMod 10) := F.filter fun x ↦ x.val % 2 = 0
  let F₁ : Finset (ZMod 10) := F.filter fun x ↦ x.val % 2 = 1
  have hdisj : Disjoint F₀ F₁ := Finset.disjoint_left.mpr fun x h0 h1 ↦ by
    have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
  have hunion : F₀ ∪ F₁ = F := by
    ext x; simp only [F₀, F₁, Finset.mem_union, Finset.mem_filter]
    exact ⟨by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h, fun h ↦ by
      rcases Nat.mod_two_eq_zero_or_one x.val with m | m <;> [exact .inl ⟨h, m⟩; exact .inr ⟨h, m⟩]⟩
  have hsplit : F₀.card + F₁.card = F.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hedge_le : ∀ x ∈ F, ∀ y ∈ F, seedTenCayley.edgeMult x y ≤
      (if x ∈ F₀ ∧ y ∈ F₁ then 1 else 0) + (if x ∈ F₁ ∧ y ∈ F₀ then 1 else 0) := by
    intro x hxF y hyF
    have hcnt : ∀ z : ZMod 10, seedTenMultiset.count z ≤ 1 := by decide
    have hpar_z : ∀ z ∈ seedTenMultiset, z.val % 2 = 1 := by decide
    by_cases hpos : 0 < seedTenCayley.edgeMult x y
    · have hmem : y - x ∈ seedTenMultiset := by
        simpa [seedTenCayley_def, IsValidCayleyMultiset.cayley_def] using hpos
      have hmult : seedTenCayley.edgeMult x y ≤ 1 := by
        rw [seedTenCayley_def, IsValidCayleyMultiset.cayley_def, edgeMult_cayleyMultigraph]
        exact hcnt (y - x)
      have hdz : (y - x).val % 2 = 1 := hpar_z (y - x) hmem
      have hval : y.val = (x.val + (y - x).val) % 10 := by
        rw [← ZMod.val_add, show x + (y - x) = y by abel]
      have hxy_par : x.val % 2 ≠ y.val % 2 := by omega
      rcases Nat.mod_two_eq_zero_or_one x.val with hx0 | hx1 <;>
        rcases Nat.mod_two_eq_zero_or_one y.val with hy0 | hy1
      · exact absurd (hx0.trans hy0.symm) hxy_par
      · have h01 : x ∈ F₀ ∧ y ∈ F₁ :=
          ⟨Finset.mem_filter.mpr ⟨hxF, hx0⟩, Finset.mem_filter.mpr ⟨hyF, hy1⟩⟩
        simp [h01]; omega
      · have h10 : x ∈ F₁ ∧ y ∈ F₀ :=
          ⟨Finset.mem_filter.mpr ⟨hxF, hx1⟩, Finset.mem_filter.mpr ⟨hyF, hy0⟩⟩
        simp [h10]; omega
      · exact absurd (hx1.trans hy1.symm) hxy_par
    · have h0 : seedTenCayley.edgeMult x y = 0 := by omega
      rw [h0]; exact Nat.zero_le _
  have hint_sum : ∑ x ∈ F, ∑ y ∈ F, seedTenCayley.edgeMult x y ≤ 2 * F₀.card * F₁.card := by
    have hsum1 : ∑ x ∈ F, ∑ y ∈ F,
        ((if x ∈ F₀ ∧ y ∈ F₁ then 1 else 0) + (if x ∈ F₁ ∧ y ∈ F₀ then 1 else 0)) =
        2 * F₀.card * F₁.card := by
      simp_rw [Finset.sum_add_distrib]
      rw [sum_ite_and_mem F F₀ F₁ (Finset.filter_subset _ _) (Finset.filter_subset _ _),
        sum_ite_and_mem F F₁ F₀ (Finset.filter_subset _ _) (Finset.filter_subset _ _)]
      ring
    exact (Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ hedge_le x hx y hy).trans_eq
      hsum1
  have hnum_ge : (2 * (F.card : ℝ) - (F₀.card : ℝ) * (F₁.card : ℝ)) / 10 ≤
      seedTenCayley.cutNumerator B := by
    rw [← hFB, cutNumerator_eq_deg_sub_internal, degree_seedTenCayley, ZMod.card]
    have hintR : (∑ x ∈ F, ∑ y ∈ F, (seedTenCayley.edgeMult x y : ℝ)) ≤
        2 * (F₀.card : ℝ) * (F₁.card : ℝ) := by exact_mod_cast hint_sum
    push_cast; linarith
  have hden_eq : cutDenominator B = 2 * (F.card : ℝ) * (10 - (F.card : ℝ)) / 100 := by
    rw [cutDenominator_eq_two_mul_cutDensity, cutDensity_def, ← hF_card, ZMod.card]; push_cast; ring
  rw [RegularMultigraph.cutSparsity_def, le_div_iff₀ (cutDenominator_pos_iff.mpr hB), hden_eq]
  have hF_le : F.card ≤ 5 := hF_card.symm ▸ hcard
  have hint_ineq : ∀ a₀ a₁ : ℕ, a₀ + a₁ ≤ 5 →
      (4 : ℤ) * (a₀ + a₁) * (10 - (a₀ + a₁)) ≤ 50 * (a₀ + a₁) - 25 * (a₀ * a₁) := by
    intro a₀ a₁ _
    have : a₀ ≤ 5 := by omega
    have : a₁ ≤ 5 := by omega
    interval_cases a₀ <;> interval_cases a₁ <;> omega
  have hZ : (4 : ℝ) * ((F₀.card : ℝ) + (F₁.card : ℝ)) * (10 - ((F₀.card : ℝ) + (F₁.card : ℝ))) ≤
      50 * ((F₀.card : ℝ) + (F₁.card : ℝ)) - 25 * ((F₀.card : ℝ) * (F₁.card : ℝ)) := by
    exact_mod_cast hint_ineq F₀.card F₁.card (by omega)
  have hF_sum : (F.card : ℝ) = (F₀.card : ℝ) + (F₁.card : ℝ) := by exact_mod_cast hsplit.symm
  rw [hF_sum] at hnum_ge ⊢
  linarith

/-- Exact uniform sparsest cut of the 10-vertex seed graph: `seedTenCayley.sparsestCut = 4 / 5`,
attained on `halfCircleZMod 10 = {0, 1, 2, 3, 4}`. -/
theorem sparsestCut_seedTenCayley : seedTenCayley.sparsestCut = 4 / 5 := by
  have : Nontrivial (ZMod 10) := isValidCayleyMultiset_seedTenMultiset.nontrivial
  refine le_antisymm ?_ ?_
  · rw [← cutSparsity_seedTen_halfCircle]
    exact seedTenCayley.sparsestCut_le_cutSparsity (isNontrivialCut_halfCircleZMod (by decide))
  · obtain ⟨B₀, hB₀, hB₀_eq⟩ := seedTenCayley.exists_isNontrivialCut_cutSparsity_eq
    rw [← hB₀_eq]
    have hsum : Nat.card B₀ + Nat.card (B₀ᶜ : Set (ZMod 10)) = 10 := by
      classical
      have h1 : Nat.card B₀ = (Finset.univ.filter fun x : ZMod 10 ↦ x ∈ B₀).card := by
        rw [Nat.card_eq_fintype_card, Fintype.card_ofFinset]
      have h2 : Nat.card (B₀ᶜ : Set (ZMod 10)) =
          (Finset.univ.filter fun x : ZMod 10 ↦ x ∉ B₀).card := by
        rw [Nat.card_eq_fintype_card, Fintype.card_ofFinset]
        rfl
      rw [h1, h2, Finset.card_filter_add_card_filter_not, Finset.card_univ, ZMod.card]
    rcases le_or_gt (Nat.card B₀) 5 with hle | hgt
    · exact four_div_five_le_cutSparsity_seedTen_of_card_le_five B₀ hB₀ hle
    · rw [← seedTenCayley.cutSparsity_compl B₀]
      exact four_div_five_le_cutSparsity_seedTen_of_card_le_five B₀ᶜ hB₀.compl (by omega)

/-- Exact Goemans–Linial integrality gap on the 10-vertex seed graph:
`seedTenCayley.sparsestCut / seedTenCayley.glSDP = 16 / 15`. -/
theorem integrality_gap_seedTenCayley :
    seedTenCayley.sparsestCut / seedTenCayley.glSDP = 16 / 15 := by
  rw [sparsestCut_seedTenCayley, glSDP_seedTenCayley]
  norm_num

end SeedTen

/-! ### 2. Infinite Cartesian-Power Integrality-Gap Family (`C^{\square k}`) -/

section SeedTenPower

/-- Generator multiset of degree `4 * k` for the `k`-fold Cartesian power
$G_k = \mathrm{Cay}((\mathbb{Z}_{10})^k, \bigcup_{i=1}^k \{e_i (\pm 1), e_i (\pm 3)\})$. -/
def seedTenPowerMultiset (k : ℕ) : Multiset (Fin k → ZMod 10) :=
  (Finset.univ : Finset (Fin k)).val.bind fun i ↦ seedTenMultiset.map (Pi.single i)

/-- Definitional unfolding of `seedTenPowerMultiset`. -/
theorem seedTenPowerMultiset_def (k : ℕ) :
    seedTenPowerMultiset k =
      (Finset.univ : Finset (Fin k)).val.bind fun i ↦ seedTenMultiset.map (Pi.single i) :=
  by rfl

private lemma seedTenPowerMultiset_eq_boxMultiset (k : ℕ) :
    seedTenPowerMultiset k = boxMultiset k seedTenMultiset := by
  rw [seedTenPowerMultiset_def, boxMultiset_def]

/-- The generator multiset `seedTenPowerMultiset k` has cardinality (degree) `4 * k`. -/
@[simp, grind =]
theorem card_seedTenPowerMultiset (k : ℕ) : (seedTenPowerMultiset k).card = 4 * k := by
  rw [seedTenPowerMultiset_eq_boxMultiset, card_boxMultiset, card_seedTenMultiset]
  ring

/-- For every `k ≥ 1`, `seedTenPowerMultiset k` is a valid primal Cayley generator multiset. -/
theorem isValidCayleyMultiset_seedTenPowerMultiset (k : ℕ) [NeZero k] :
    IsValidCayleyMultiset (seedTenPowerMultiset k) := by
  rw [seedTenPowerMultiset_eq_boxMultiset]
  exact isValidCayleyMultiset_boxMultiset k isValidCayleyMultiset_seedTenMultiset

/-- The `k`-fold Cartesian power Cayley multigraph `G_k = C^{\square k}` on `Fin k → ZMod 10`. -/
noncomputable def seedTenPower (k : ℕ) [NeZero k] : RegularMultigraph (Fin k → ZMod 10) :=
  (isValidCayleyMultiset_seedTenPowerMultiset k).cayley

/-- Definitional unfolding of `seedTenPower`. -/
theorem seedTenPower_def (k : ℕ) [NeZero k] :
    seedTenPower k = (isValidCayleyMultiset_seedTenPowerMultiset k).cayley :=
  by rfl

/-- The regularity degree of `seedTenPower k` equals `4 * k`. -/
@[simp, grind =]
theorem degree_seedTenPower (k : ℕ) [NeZero k] : (seedTenPower k).degree = 4 * k := by
  rw [seedTenPower_def, IsValidCayleyMultiset.degree_cayley, card_seedTenPowerMultiset]

/-- The number of vertices of `seedTenPower k` equals `10 ^ k`. -/
theorem card_seedTenPower_vertices (k : ℕ) : Fintype.card (Fin k → ZMod 10) = 10 ^ k := by
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]

/-- `seedTenPower k` equals the `k`-fold Cartesian box power `seedTenCayley.boxPower k`. -/
theorem seedTenPower_eq_boxPower (k : ℕ) [NeZero k] :
    seedTenPower k = seedTenCayley.boxPower k := by
  rw [seedTenPower_def, seedTenCayley_def]
  have h1 : (isValidCayleyMultiset_seedTenPowerMultiset k).cayley =
      (isValidCayleyMultiset_boxMultiset k isValidCayleyMultiset_seedTenMultiset).cayley := by
    simp only [IsValidCayleyMultiset.cayley_def, seedTenPowerMultiset_eq_boxMultiset]
  rw [h1]
  exact cayley_boxMultiset_eq_boxPower k isValidCayleyMultiset_seedTenMultiset

/-- Every graph `seedTenPower k` (`k ≥ 1`) in the infinite family is walk-connected. -/
theorem isConnected_seedTenPower (k : ℕ) [NeZero k] : (seedTenPower k).IsConnected := by
  rw [seedTenPower_eq_boxPower, RegularMultigraph.isConnected_boxPower]
  exact isConnected_seedTenCayley

/-- Exact spectral gap of `seedTenPower k`: `(seedTenPower k).lambda2 = 3 / (4 * k)`. -/
theorem lambda2_seedTenPower (k : ℕ) [NeZero k] :
    (seedTenPower k).lambda2 = 3 / (4 * (k : ℝ)) := by
  have : Nontrivial (ZMod 10) := isValidCayleyMultiset_seedTenMultiset.nontrivial
  rw [seedTenPower_eq_boxPower, RegularMultigraph.lambda2_boxPower, lambda2_seedTenCayley]
  ring

/-- The coordinate-averaged metric `coordAvgMetric k seedTenMetric` is feasible for the
Goemans–Linial SDP on `seedTenPower k`, with `metricDenominator = 1` and
`metricNumerator = 3 / (4 * k)`. -/
theorem isGLFeasible_coordAvgMetric_seedTenMetric (k : ℕ) [NeZero k] :
    IsGLFeasible (coordAvgMetric k seedTenMetric) ∧
      metricDenominator (coordAvgMetric k seedTenMetric) = 1 ∧
      (seedTenPower k).metricNumerator (coordAvgMetric k seedTenMetric) = 3 / (4 * (k : ℝ)) := by
  refine ⟨isGLFeasible_seedTenMetric.coordAvgMetric k, ?_, ?_⟩
  · rw [metricDenominator_coordAvgMetric, metricDenominator_seedTenMetric]
  · rw [seedTenPower_eq_boxPower,
      seedTenCayley.metricNumerator_boxPower_coordAvgMetric k
        isGLFeasible_seedTenMetric.isSemimetric.2.1,
      metricNumerator_seedTenMetric]
    ring

/-- Exact Goemans–Linial SDP value of `seedTenPower k`: `(seedTenPower k).glSDP = 3 / (4 * k)`. -/
theorem glSDP_seedTenPower (k : ℕ) [NeZero k] :
    (seedTenPower k).glSDP = 3 / (4 * (k : ℝ)) := by
  have : Nontrivial (ZMod 10) := isValidCayleyMultiset_seedTenMultiset.nontrivial
  rw [seedTenPower_eq_boxPower,
    seedTenCayley.glSDP_boxPower_eq_of_glSDP_eq_lambda2 k
      (glSDP_seedTenCayley.trans lambda2_seedTenCayley.symm),
    glSDP_seedTenCayley]
  ring

/-- Exact uniform sparsest cut of `seedTenPower k`:
`(seedTenPower k).sparsestCut = 4 / (5 * k)`. -/
theorem sparsestCut_seedTenPower (k : ℕ) [NeZero k] :
    (seedTenPower k).sparsestCut = 4 / (5 * (k : ℝ)) := by
  have : Nontrivial (ZMod 10) := isValidCayleyMultiset_seedTenMultiset.nontrivial
  rw [seedTenPower_eq_boxPower, RegularMultigraph.sparsestCut_boxPower, sparsestCut_seedTenCayley]
  ring

/-- Constant Goemans–Linial integrality gap along the infinite connected Cartesian-power family:
`(seedTenPower k).sparsestCut / (seedTenPower k).glSDP = 16 / 15` for every `k ≥ 1`. -/
theorem integrality_gap_seedTenPower (k : ℕ) [NeZero k] :
    (seedTenPower k).sparsestCut / (seedTenPower k).glSDP = 16 / 15 := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  rw [sparsestCut_seedTenPower k, glSDP_seedTenPower k]
  field_simp
  norm_num

end SeedTenPower

end Papers.arxiv_2609_05368
