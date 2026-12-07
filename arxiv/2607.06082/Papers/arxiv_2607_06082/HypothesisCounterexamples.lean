module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lale Özkahya and Polat Sarıyerli,
"Star Coloring of Hypergraphs", arXiv:2607.06082 (v1), https://arxiv.org/abs/2607.06082v1.
Original paper copyright (c) 2026 Lale Özkahya and Polat Sarıyerli, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2607_06082.Colorings
public import Papers.arxiv_2607_06082.SharpnessWitnesses
public import Papers.arxiv_2607_06082.UpperBound

import Papers.arxiv_2607_06082.BoundaryCounterexamples
import Papers.arxiv_2607_06082.ExtremalBounds

/-!
# Hypothesis Counterexamples: $d = 0$ Boundary, Missing $r$-Uniformity, and Exponent Substitution

This module constructs explicit counterexamples and formula-comparison witnesses clarifying side
conditions and algebraic substitutions in Özkahya and Sarıyerli, *"Star Coloring of Hypergraphs"*
(`arXiv:2607.06082v1`):

1. **Maximum degree `d = 0`**: For `r ≥ 2`, `generalUpperBound r m a 0 = 0`, whereas the
   single-vertex edgeless hypergraph (which is finite, `r`-uniform, and linear of maximum degree
   `0`) forces `1 ≤ maxFamilyChromaticNumber r ℱ 0`, `1 ≤ starChromaticNumber H₀`,
   `1 ≤ maxStarChromaticNumber r 0`, and `1 ≤ maxAcyclicChromaticNumber r 0`.
2. **Linear hypergraph exponent substitution (`2 ^ (3 * r - 8)` vs `2 ^ (9 * r - 11)`)**: For all
   `3 ≤ r` and `1 ≤ d`, substituting `m = 3` and `a = 3 * r - 3` into `generalUpperBound` yields a
   ceiling strictly larger than `⌈(2 ^ (3 * r - 8) * 3 ^ 3 * (r * d) ^ 3) ^ (1 / (3 * r - 5))⌉₊`.
3. **Missing `$r$-uniformity` on `ℱ`**: At `r = 2`, forbidding `twoEdgeStar 3` (connected,
   order `5`, size `2`, but `3`-uniform rather than `2`-uniform) gives
   `maxFamilyChromaticNumber 2 {twoEdgeStar 3} d = d + 1`, violating `generalUpperBound 2 2 5 d`
   at `d = 10 ^ 6`.

## Main declarations

- `Papers.arxiv_2607_06082.generalUpperBound_zero_eq_zero`,
  `Papers.arxiv_2607_06082.one_le_maxFamilyChromaticNumber_zero`,
  `Papers.arxiv_2607_06082.zero_lt_starChromaticNumber_linear_zero`,
  `Papers.arxiv_2607_06082.zero_lt_maxStarChromaticNumber_zero`,
  `Papers.arxiv_2607_06082.zero_lt_maxAcyclicChromaticNumber_zero`: `d = 0` counterexamples.
- `Papers.arxiv_2607_06082.linearPrintedBound_lt_generalUpperBound`: strict gap between the
  `2 ^ (3 * r - 8)` formula and `generalUpperBound r 3 (3 * r - 3) d` for `3 ≤ r`, `1 ≤ d`.
- `Papers.arxiv_2607_06082.maxFamilyChromaticNumber_singleton_twoEdgeStar_three`,
  `Papers.arxiv_2607_06082.generalUpperBound_lt_maxFamilyChromaticNumber_twoEdgeStar_three`:
  missing `$r$-uniformity` counterexample.

## Source correspondence

- Theorem 1 (`submission_arxiv2026.tex:103-108`, Sec. 1), Section 2
  (`submission_arxiv2026.tex:127`), and Corollary 4 (`submission_arxiv2026.tex:146-148`, Sec. 2).

## Formalization Notes

Documents necessity of `1 ≤ d` in Theorem 1, Section 2 (`submission_arxiv2026.tex:127`), and
Corollary 4, the `9 * r - 11` vs `3 * r - 8` exponent in Section 2 (`submission_arxiv2026.tex:127`),
and necessity of `∀ F ∈ ℱ, F.IsUniform r` in Theorem 1.
-/

public section

namespace Papers.arxiv_2607_06082

open Hypergraph
open scoped Finset

/-! ### 1. Boundary `d = 0` counterexamples for Theorem 1 and Corollaries 3–4 -/

section DegreeZeroBoundary

private lemma trivialOn_fin1_subhypergraph_and_maxDegree (r : ℕ) :
    (trivialOn (Set.univ : Set (Fin 1))).IsSubhypergraph (completeUniform r 1) ∧
      (trivialOn (Set.univ : Set (Fin 1))).maxDegree = 0 := by
  have hsub : (trivialOn (Set.univ : Set (Fin 1))).IsSubhypergraph (completeUniform r 1) :=
    isSubhypergraph_iff.mpr ⟨by rw [completeUniform_vertexSet]; exact Set.subset_univ _,
      Set.empty_subset _⟩
  have hdeg : (trivialOn (Set.univ : Set (Fin 1))).maxDegree = 0 := by
    have himg : (trivialOn (Set.univ : Set (Fin 1))).degree '' Set.univ = {0} := by
      ext k; simp only [Set.mem_image, Set.mem_univ, true_and, trivialOn_degree,
        Set.mem_singleton_iff]
      exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨0, h.symm⟩⟩
    rw [maxDegree_def, trivialOn_vertexSet, himg, csSup_singleton]
  exact ⟨hsub, hdeg⟩

private lemma one_le_sInf_nat_pos {S : Set ℕ} (hne : S.Nonempty) (h0 : 0 ∉ S) : 1 ≤ sInf S := by
  have hmem := Nat.sInf_mem hne
  by_contra! hlt
  have hs0 : sInf S = 0 := by omega
  exact h0 (hs0 ▸ hmem)

/-- For `1 ≤ m` and `3 ≤ a`, `generalUpperBound r m a 0 = 0`. -/
theorem generalUpperBound_zero_eq_zero {r m a : ℕ} (hm : 1 ≤ m) (ha : 3 ≤ a) :
    generalUpperBound r m a 0 = 0 := by
  rw [generalUpperBound_def]
  have hm_ne : m ≠ 0 := by omega
  have ha_sub : (0 : ℝ) < (a : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (a : ℝ) := Nat.ofNat_le_cast.mpr ha
    linarith
  have hexp_ne : ((a : ℝ) - 2)⁻¹ ≠ 0 := inv_ne_zero ha_sub.ne'
  simp [hm_ne, hexp_ne]

/-- For `2 ≤ r` and any family `ℱ` of connected hypergraphs of order at least `3`,
`1 ≤ maxFamilyChromaticNumber r ℱ 0`, whereas `generalUpperBound r m a 0 = 0`. -/
theorem one_le_maxFamilyChromaticNumber_zero {U : Type*} {r : ℕ} (hr : 2 ≤ r)
    {ℱ : Set (Hypergraph U)} (hℱ : ∀ F ∈ ℱ, F.IsConnected ∧ 3 ≤ F.order) :
    1 ≤ maxFamilyChromaticNumber r ℱ 0 := by
  let H₀ : Hypergraph (Fin 1) := trivialOn Set.univ
  obtain ⟨hsub, hdeg⟩ := trivialOn_fin1_subhypergraph_and_maxDegree r
  have h1 : IsKFamilyColorable H₀ ℱ 1 := by
    refine (isKFamilyColorable_def H₀ ℱ 1).mpr ⟨fun _ ↦ 0, fun _ _ ↦ Nat.zero_lt_one,
      (isFamilyColoring_def H₀ ℱ _).mpr ⟨fun _ he ↦ ?_, fun H' _ ⟨F, hF, ⟨φ⟩⟩ _ ↦ ?_⟩⟩
    · simp [H₀] at he
    · have hV' : V(H').ncard ≤ 1 := by
        calc V(H').ncard ≤ (Set.univ : Set (Fin 1)).ncard :=
              Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
          _ = 1 := by rw [Set.ncard_univ, Nat.card_fin]
      rw [← order_def, φ.order_eq] at hV'
      have := (hℱ F hF).2; omega
  have hχ : 1 ≤ familyChromaticNumber H₀ ℱ := by
    rw [familyChromaticNumber_def]
    refine one_le_sInf_nat_pos ⟨1, h1⟩ fun h0 ↦ ?_
    obtain ⟨c, hlt, -⟩ := (isKFamilyColorable_def H₀ ℱ 0).mp h0
    have := hlt 0 (by simp [H₀])
    omega
  exact hχ.trans (hdeg ▸ familyChromaticNumber_le_maxFamilyChromaticNumber hr hℱ hsub)

/-- For `2 ≤ r`, `1 ≤ maxStarChromaticNumber r 0`, whereas the `d = 0` star-coloring radical
expression `⌈(2 ^ (3 * r + 1) * 3 ^ 3 * (r * 0) ^ 3) ^ (1 / (r - 1))⌉₊` evaluates to `0`. -/
theorem zero_lt_maxStarChromaticNumber_zero {r : ℕ} (hr : 2 ≤ r) :
    Nat.ceil (((2 : ℝ) ^ (3 * r + 1) * 3 ^ 3 * ((r * 0 : ℕ) : ℝ) ^ 3) ^
      ((1 : ℝ) / ((r : ℝ) - 1))) < maxStarChromaticNumber r 0 := by
  let H₀ : Hypergraph (Fin 1) := trivialOn Set.univ
  obtain ⟨hsub, hdeg⟩ := trivialOn_fin1_subhypergraph_and_maxDegree r
  have h1 : IsKStarColorable H₀ 1 := by
    refine (isKStarColorable_def H₀ 1).mpr ⟨fun _ ↦ 0, fun _ _ ↦ Nat.zero_lt_one,
      (isStarColoring_def H₀ _).mpr ⟨fun _ he ↦ by simp [H₀] at he,
        fun H' hH' _ hsize _ ↦ ?_⟩⟩
    have hE' : E(H') = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
      have : e ∈ E(H₀) := (isSubhypergraph_iff.mp hH').2 he
      simp [H₀] at this
    rw [size_def, hE', Set.ncard_empty] at hsize
    omega
  have hχ : 1 ≤ starChromaticNumber H₀ := by
    rw [starChromaticNumber_def]
    refine one_le_sInf_nat_pos ⟨1, h1⟩ fun h0 ↦ ?_
    obtain ⟨c, hlt0, -⟩ := (isKStarColorable_def H₀ 0).mp h0
    have := hlt0 0 (by simp [H₀])
    omega
  have hrhs : Nat.ceil (((2 : ℝ) ^ (3 * r + 1) * 3 ^ 3 * ((r * 0 : ℕ) : ℝ) ^ 3) ^
      ((1 : ℝ) / ((r : ℝ) - 1))) = 0 := by
    have hr_sub : (0 : ℝ) < (r : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (r : ℝ) := Nat.ofNat_le_cast.mpr hr
      linarith
    have hexp_ne : ((r : ℝ) - 1)⁻¹ ≠ 0 := inv_ne_zero hr_sub.ne'
    simp [hexp_ne]
  exact hrhs.symm ▸ hχ.trans (hdeg ▸ starChromaticNumber_le_maxStarChromaticNumber hr hsub)

/-- For `2 ≤ r`, `1 ≤ maxAcyclicChromaticNumber r 0`, whereas the `d = 0` acyclic-coloring bound
expression `2 ^ (9 * r / 2 - 2) * 3 ^ 3 * (r * 0) ^ (6 / (3 * r - 4))` evaluates to `0`. -/
theorem zero_lt_maxAcyclicChromaticNumber_zero {r : ℕ} (hr : 2 ≤ r) :
    (2 : ℝ) ^ ((9 : ℝ) * r / 2 - 2) * 3 ^ 3 * ((r * 0 : ℕ) : ℝ) ^
      ((6 : ℝ) / (3 * (r : ℝ) - 4)) < (maxAcyclicChromaticNumber r 0 : ℝ) := by
  let H₀ : Hypergraph (Fin 1) := trivialOn Set.univ
  obtain ⟨hsub, hdeg⟩ := trivialOn_fin1_subhypergraph_and_maxDegree r
  have h1 : IsKAcyclicColorable H₀ 1 := by
    refine (isKAcyclicColorable_def H₀ 1).mpr ⟨fun _ ↦ 0, fun _ _ ↦ Nat.zero_lt_one,
      (isAcyclicColoring_def H₀ _).mpr ⟨fun _ he ↦ by simp [H₀] at he,
        fun H' _ hH' hm hcyc _ ↦ ?_⟩⟩
    have hE' : E(H') = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
      have : e ∈ E(H₀) := (isSubhypergraph_iff.mp hH').2 he
      simp [H₀] at this
    have hsz := hcyc.size_eq
    rw [size_def, hE', Set.ncard_empty] at hsz
    omega
  have hχ : 1 ≤ acyclicChromaticNumber H₀ := by
    rw [acyclicChromaticNumber_def]
    refine one_le_sInf_nat_pos ⟨1, h1⟩ fun h0 ↦ ?_
    obtain ⟨c, hlt0, -⟩ := (isKAcyclicColorable_def H₀ 0).mp h0
    have := hlt0 0 (by simp [H₀])
    omega
  have hr_sub : (0 : ℝ) < 3 * (r : ℝ) - 4 := by
    have : (2 : ℝ) ≤ (r : ℝ) := Nat.ofNat_le_cast.mpr hr
    linarith
  have hexp_ne : (6 : ℝ) / (3 * (r : ℝ) - 4) ≠ 0 := div_ne_zero (by norm_num) hr_sub.ne'
  have h0 : (2 : ℝ) ^ ((9 : ℝ) * r / 2 - 2) * 3 ^ 3 * ((r * 0 : ℕ) : ℝ) ^
      ((6 : ℝ) / (3 * (r : ℝ) - 4)) = 0 := by
    simp [Real.zero_rpow hexp_ne]
  rw [h0]
  have h1le : 1 ≤ maxAcyclicChromaticNumber r 0 :=
    hχ.trans (hdeg ▸ acyclicChromaticNumber_le_maxAcyclicChromaticNumber hr hsub)
  exact Nat.cast_pos.mpr h1le

/-- For `2 ≤ r`, the single-vertex edgeless hypergraph `trivialOn Set.univ` on `Fin 1` is finite,
`r`-uniform, and linear with maximum degree `0`, yet its `starChromaticNumber` is at least `1`
whereas both `generalUpperBound r 3 (3 * r - 3) 0` and
`⌈(2 ^ (3 * r - 8) * 3 ^ 3 * (r * 0) ^ 3) ^ (1 / (3 * r - 5))⌉₊` evaluate to `0`. -/
theorem zero_lt_starChromaticNumber_linear_zero {r : ℕ} (hr : 2 ≤ r) :
    (trivialOn (Set.univ : Set (Fin 1))).IsLinear ∧
      V(trivialOn (Set.univ : Set (Fin 1))).Finite ∧
      (trivialOn (Set.univ : Set (Fin 1))).IsUniform r ∧
      (trivialOn (Set.univ : Set (Fin 1))).maxDegree = 0 ∧
      generalUpperBound r 3 (3 * r - 3) 0 <
        starChromaticNumber (trivialOn (Set.univ : Set (Fin 1))) ∧
      Nat.ceil (((2 : ℝ) ^ (3 * (r : ℝ) - 8) * 3 ^ 3 * ((r * 0 : ℕ) : ℝ) ^ 3) ^
        ((1 : ℝ) / (3 * (r : ℝ) - 5))) <
        starChromaticNumber (trivialOn (Set.univ : Set (Fin 1))) := by
  let H₀ : Hypergraph (Fin 1) := trivialOn Set.univ
  obtain ⟨_, hdeg⟩ := trivialOn_fin1_subhypergraph_and_maxDegree r
  have hlin : H₀.IsLinear := isLinear_def.mpr fun _ he ↦ by simp [H₀] at he
  have hunif : H₀.IsUniform r := fun _ he ↦ by simp [H₀] at he
  have h1 : IsKStarColorable H₀ 1 := by
    refine (isKStarColorable_def H₀ 1).mpr ⟨fun _ ↦ 0, fun _ _ ↦ Nat.zero_lt_one,
      (isStarColoring_def H₀ _).mpr ⟨fun _ he ↦ by simp [H₀] at he,
        fun H' hH' _ hsize _ ↦ ?_⟩⟩
    have hE' : E(H') = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
      have : e ∈ E(H₀) := (isSubhypergraph_iff.mp hH').2 he
      simp [H₀] at this
    rw [size_def, hE', Set.ncard_empty] at hsize; omega
  have hχ : 1 ≤ starChromaticNumber H₀ := by
    rw [starChromaticNumber_def]
    refine one_le_sInf_nat_pos ⟨1, h1⟩ fun h0 ↦ ?_
    obtain ⟨c, hlt0, -⟩ := (isKStarColorable_def H₀ 0).mp h0
    have := hlt0 0 (by simp [H₀]); omega
  have hg0 : generalUpperBound r 3 (3 * r - 3) 0 = 0 :=
    generalUpperBound_zero_eq_zero (by decide) (by omega)
  have hr_sub : (0 : ℝ) < 3 * (r : ℝ) - 5 := by
    have : (2 : ℝ) ≤ (r : ℝ) := Nat.ofNat_le_cast.mpr hr
    linarith
  have hexp_ne : (3 * (r : ℝ) - 5)⁻¹ ≠ 0 := inv_ne_zero hr_sub.ne'
  have hp0 : Nat.ceil (((2 : ℝ) ^ (3 * (r : ℝ) - 8) * 3 ^ 3 * ((r * 0 : ℕ) : ℝ) ^ 3) ^
      ((1 : ℝ) / (3 * (r : ℝ) - 5))) = 0 := by simp [hexp_ne]
  exact ⟨hlin, Set.toFinite _, hunif, hdeg, by rw [hg0]; exact hχ, by rw [hp0]; exact hχ⟩

/-- For all `3 ≤ r` and `1 ≤ d`, `generalUpperBound r 3 (3 * r - 3) d` (whose exponent of `2` is
`3 * (3 * r - 3) - 2 = 9 * r - 11`) strictly exceeds the `2 ^ (3 * r - 8)` radical expression
`⌈(2 ^ (3 * r - 8) * 3 ^ 3 * (r * d) ^ 3) ^ (1 / (3 * r - 5))⌉₊`. -/
theorem linearPrintedBound_lt_generalUpperBound {r d : ℕ} (hr : 3 ≤ r) (hd : 1 ≤ d) :
    Nat.ceil (((2 : ℝ) ^ (3 * (r : ℝ) - 8) * 3 ^ 3 * ((r * d : ℕ) : ℝ) ^ 3) ^
      ((1 : ℝ) / (3 * (r : ℝ) - 5))) < generalUpperBound r 3 (3 * r - 3) d := by
  have hr_ge : (3 : ℝ) ≤ (r : ℝ) := Nat.ofNat_le_cast.mpr hr
  have hden : (0 : ℝ) < 3 * (r : ℝ) - 5 := by linarith
  set q : ℝ := (1 : ℝ) / (3 * (r : ℝ) - 5)
  have hq_pos : 0 < q := by positivity
  set A : ℝ := (2 : ℝ) ^ (3 * (r : ℝ) - 8) * 3 ^ 3 * ((r * d : ℕ) : ℝ) ^ 3
  have hrd_ge : (1 : ℝ) ≤ ((r * d : ℕ) : ℝ) := Nat.one_le_cast.mpr (by nlinarith)
  have hA_ge : 1 ≤ A := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow (by norm_num) (by linarith)) (by norm_num))
    (one_le_pow₀ hrd_ge)
  have hX_ge : 1 ≤ A ^ q := Real.one_le_rpow hA_ge hq_pos.le
  have h2_split : (2 : ℝ) ^ (9 * r - 11) =
      (2 : ℝ) ^ (6 * (r : ℝ) - 3) * (2 : ℝ) ^ (3 * (r : ℝ) - 8) := by
    have hnat : ((9 * r - 11 : ℕ) : ℝ) = (6 * (r : ℝ) - 3) + (3 * (r : ℝ) - 8) := by
      rw [Nat.cast_sub (by omega : 11 ≤ 9 * r), Nat.cast_mul]; norm_num; ring
    rw [← Real.rpow_natCast, hnat, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  have h4_le : (4 : ℝ) ≤ ((2 : ℝ) ^ (6 * (r : ℝ) - 3)) ^ q := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hexp2 : (2 : ℝ) ≤ (6 * (r : ℝ) - 3) * q := by
      dsimp [q]; rw [mul_one_div, le_div_iff₀ hden]; linarith
    calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ ((6 * (r : ℝ) - 3) * q) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp2
  have hgub : generalUpperBound r 3 (3 * r - 3) d =
      Nat.ceil ((((2 : ℝ) ^ (6 * (r : ℝ) - 3) * A) ^ q)) := by
    rw [generalUpperBound_def, show 3 * (3 * r - 3) - 2 = 9 * r - 11 by omega,
      show min 3 ((3 * r - 3) - 1) = 3 by omega,
      show ((3 * r - 3 : ℕ) : ℝ) - 2 = 3 * (r : ℝ) - 5 by
        rw [Nat.cast_sub (by omega : 3 ≤ 3 * r), Nat.cast_mul]; norm_num; ring,
      h2_split]
    congr 2; dsimp [A]; push_cast; ring
  rw [hgub]
  have hY_eq : ((2 : ℝ) ^ (6 * (r : ℝ) - 3) * A) ^ q =
      ((2 : ℝ) ^ (6 * (r : ℝ) - 3)) ^ q * A ^ q :=
    Real.mul_rpow (by positivity) (by linarith)
  have hceil_lt : (Nat.ceil (A ^ q) : ℝ) < ((2 : ℝ) ^ (6 * (r : ℝ) - 3) * A) ^ q := by
    have hlt1 := Nat.ceil_lt_add_one (a := A ^ q) (by positivity)
    have h4X : 4 * A ^ q ≤ ((2 : ℝ) ^ (6 * (r : ℝ) - 3) * A) ^ q := by
      rw [hY_eq]; exact mul_le_mul_of_nonneg_right h4_le (by positivity)
    linarith
  exact Nat.cast_lt.mp (hceil_lt.trans_le (Nat.le_ceil _))

end DegreeZeroBoundary

/-! ### 2. Missing `r`-uniformity counterexample for Theorem 1 -/

section NonUniformFamilyBoundary

/-- At uniformity `r = 2`, forbidding `twoEdgeStar 3` (which is connected, size `2`, order `5`,
and `3`-uniform rather than `2`-uniform) imposes no constraint beyond proper coloring on any
`2`-uniform hypergraph, yielding `maxFamilyChromaticNumber 2 {twoEdgeStar 3} d = d + 1`. -/
theorem maxFamilyChromaticNumber_singleton_twoEdgeStar_three (d : ℕ) :
    maxFamilyChromaticNumber 2 {twoEdgeStar 3} d = d + 1 := by
  have hℱ : ∀ F ∈ ({twoEdgeStar 3} : Set (Hypergraph (Fin (2 * 3 - 1)))),
      F.IsConnected ∧ 3 ≤ F.order := by
    rintro F rfl
    exact ⟨twoEdgeStar_isConnected (by decide), by simp [order_def]⟩
  have hiff : ∀ {n : ℕ} {H : Hypergraph (Fin n)} {c : Fin n → ℕ},
      H.IsUniform 2 → (IsFamilyColoring H {twoEdgeStar 3} c ↔ H.IsProperColoring c) := by
    intro n H c hu
    rw [isFamilyColoring_def]
    refine ⟨fun h ↦ h.1, fun hc ↦ ⟨hc, fun H' hsub ⟨F, hF, ⟨φ⟩⟩ _ ↦ ?_⟩⟩
    rw [Set.mem_singleton_iff] at hF
    subst hF
    have hu3 : H'.IsUniform 3 := φ.symm.isUniform (twoEdgeStar_isUniform 3)
    have hE : ({i : Fin (2 * 3 - 1) | i.val < 3} : Set _) ∈ E(twoEdgeStar 3) := by
      rw [twoEdgeStar_edgeSet]; exact Or.inl rfl
    rw [← φ.map_edgeSet] at hE
    obtain ⟨e', he', -⟩ := hE
    have h2 : e'.ncard = 2 := hu.ncard_eq ((isSubhypergraph_iff.mp hsub).2 he')
    have h3 : e'.ncard = 3 := hu3.ncard_eq he'
    omega
  apply le_antisymm
  · obtain ⟨n, H, hsub, hdeg, heq⟩ := exists_maxFamilyChromaticNumber_eq (by decide : 2 ≤ 2) hℱ d
    rw [← heq]
    have hu : H.IsUniform 2 := isUniform_of_isSubhypergraph_completeUniform hsub
    obtain ⟨c, hlt, hc⟩ := (isKFamilyColorable_def H {balancedTriangle 2} _).mp
      (isKFamilyColorable_singleton_balancedTriangle_two_of_maxDegree_le hsub hdeg.le)
    exact familyChromaticNumber_le ((isKFamilyColorable_def H {twoEdgeStar 3} _).mpr
      ⟨c, hlt, (hiff hu).mpr ((isFamilyColoring_singleton_balancedTriangle_two_iff).mp hc)⟩)
  · let K := completeUniform 2 (d + 1)
    have hK_deg : K.maxDegree = d := by
      rw [completeUniform_maxDegree (by decide : 1 ≤ 2) (by omega : 1 ≤ d + 1)]
      simp
    have hK_le : familyChromaticNumber K {twoEdgeStar 3} ≤
        maxFamilyChromaticNumber 2 {twoEdgeStar 3} d :=
      (familyChromaticNumber_le_maxFamilyChromaticNumber (by decide : 2 ≤ 2) hℱ
        (IsSubhypergraph.refl K)).trans_eq (by rw [hK_deg])
    have hK_col : ∃ k, IsKFamilyColorable K {twoEdgeStar 3} k := by
      obtain ⟨c, hlt, hc⟩ := (isKFamilyColorable_def K {balancedTriangle 2} _).mp
        (isKFamilyColorable_singleton_balancedTriangle_two_of_maxDegree_le
          (IsSubhypergraph.refl K) hK_deg.le)
      exact ⟨d + 1, (isKFamilyColorable_def K {twoEdgeStar 3} _).mpr
        ⟨c, hlt, (hiff (isUniform_completeUniform 2 (d + 1))).mpr
          (isFamilyColoring_singleton_balancedTriangle_two_iff.mp hc)⟩⟩
    obtain ⟨c, hlt, hc⟩ := (isKFamilyColorable_def K {twoEdgeStar 3} _).mp
      (isKFamilyColorable_familyChromaticNumber hK_col)
    have hc_prop : K.IsProperColoring c :=
      (hiff (isUniform_completeUniform 2 (d + 1))).mp hc
    have hinj : Function.Injective c := by
      intro u v huv
      by_contra hne
      have he : ({u, v} : Set (Fin (d + 1))) ∈ E(K) :=
        mem_completeUniform_edgeSet_iff.mpr (Set.ncard_pair hne)
      obtain ⟨x, hx, y, hy, hxy⟩ := (isProperColoring_def K c).mp hc_prop _ he
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact hxy rfl
      · exact hxy huv
      · exact hxy huv.symm
      · exact hxy rfl
    have himg_sub : Finset.univ.image c ⊆
        Finset.range (familyChromaticNumber K {twoEdgeStar 3}) := by
      intro y hy
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_range.mpr (hlt v (completeUniform_vertexSet 2 (d + 1) ▸ Set.mem_univ v))
    have hcard_le : d + 1 ≤ familyChromaticNumber K {twoEdgeStar 3} := by
      calc d + 1 = #(Finset.univ : Finset (Fin (d + 1))) := by simp
        _ = #(Finset.univ.image c) := (Finset.card_image_of_injective _ hinj).symm
        _ ≤ #(Finset.range (familyChromaticNumber K {twoEdgeStar 3})) :=
          Finset.card_le_card himg_sub
        _ = familyChromaticNumber K {twoEdgeStar 3} := Finset.card_range _
    exact hcard_le.trans hK_le

/-- Concrete counterexample showing `r`-uniformity of `ℱ` cannot be dropped from the
`generalUpperBound` inequality: `twoEdgeStar 3` is connected of size `2` and order `5 ≥ 2 + 1`,
fails `IsUniform 2`, and at `d = 10 ^ 6` satisfies
`generalUpperBound 2 2 5 (10 ^ 6) < maxFamilyChromaticNumber 2 {twoEdgeStar 3} (10 ^ 6)`. -/
theorem generalUpperBound_lt_maxFamilyChromaticNumber_twoEdgeStar_three :
    (twoEdgeStar 3).IsConnected ∧ (twoEdgeStar 3).size = 2 ∧ (twoEdgeStar 3).order = 5 ∧
      ¬ (twoEdgeStar 3).IsUniform 2 ∧
      generalUpperBound 2 2 5 (10 ^ 6) < maxFamilyChromaticNumber 2 {twoEdgeStar 3} (10 ^ 6) := by
  refine ⟨twoEdgeStar_isConnected (by decide), twoEdgeStar_size (by decide),
    by simp [order_def], fun hu ↦ ?_, ?_⟩
  · have hE : ({i : Fin (2 * 3 - 1) | i.val < 3} : Set _) ∈ E(twoEdgeStar 3) := by
      rw [twoEdgeStar_edgeSet]; exact Or.inl rfl
    have h2 : ({i : Fin (2 * 3 - 1) | i.val < 3} : Set _).ncard = 2 := hu.ncard_eq hE
    have h3 : ({i : Fin (2 * 3 - 1) | i.val < 3} : Set _).ncard = 3 :=
      (twoEdgeStar_isUniform 3).ncard_eq hE
    omega
  · rw [maxFamilyChromaticNumber_singleton_twoEdgeStar_three, generalUpperBound_def]
    have hB : ((2 : ℝ) ^ (3 * 5 - 2) * (2 : ℝ) ^ min 2 (5 - 1) *
        ((2 * 10 ^ 6 : ℕ) : ℝ) ^ 2) ^ ((1 : ℝ) / ((5 : ℝ) - 2)) ≤ (10 ^ 6 : ℕ) := by
      have hpow : (2 : ℝ) ^ (3 * 5 - 2) * (2 : ℝ) ^ min 2 (5 - 1) *
          ((2 * 10 ^ 6 : ℕ) : ℝ) ^ 2 ≤ ((10 ^ 6 : ℕ) : ℝ) ^ (3 : ℕ) := by
        norm_num
      have hrp : (((2 : ℝ) ^ (3 * 5 - 2) * (2 : ℝ) ^ min 2 (5 - 1) *
          ((2 * 10 ^ 6 : ℕ) : ℝ) ^ 2) ^ ((1 : ℝ) / 3)) ≤
          ((((10 ^ 6 : ℕ) : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3)) :=
        Real.rpow_le_rpow (by positivity) hpow (by norm_num)
      have hrhs : ((((10 ^ 6 : ℕ) : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 3)) = ((10 ^ 6 : ℕ) : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      have hexp : (1 : ℝ) / ((5 : ℝ) - 2) = 1 / 3 := by norm_num
      rw [hexp]
      exact hrp.trans_eq hrhs
    exact (Nat.ceil_le.mpr (by simpa using hB)).trans_lt (Nat.lt_succ_self (10 ^ 6))

end NonUniformFamilyBoundary

end Papers.arxiv_2607_06082
