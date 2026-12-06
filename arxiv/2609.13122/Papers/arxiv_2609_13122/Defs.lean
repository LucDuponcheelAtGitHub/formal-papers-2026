module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Hisatsuga, Griffin Johnston, Rafael
   Miyazaki, "A base-$8$ upper bound for planar peeling sequences", arXiv:2609.13122,
   https://arxiv.org/abs/2609.13122. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.Peeling.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Flat Recursive Planar Point Sets and One-Sided Truncations

Formalizes the recursive planar point sets $S_n$, top-level ray blocks $B_1, B_2, B_3$,
left-to-right $x$-ordering, and one-sided truncations $S_n^-[a]$, $S_n^+[a]$, $h(n, a)$ for
`arXiv:2609.13122` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_13122.blockSize`, `Papers.arxiv_2609_13122.rayAngle`,
  `Papers.arxiv_2609_13122.rayDir`, `Papers.arxiv_2609_13122.rayNormal`,
  `Papers.arxiv_2609_13122.rayBlockEquiv`, `Papers.arxiv_2609_13122.flattenEquiv`.
* `Papers.arxiv_2609_13122.flatSet`, `Papers.arxiv_2609_13122.blockAffineEquiv`,
  `Papers.arxiv_2609_13122.blockSet`, `Papers.arxiv_2609_13122.flatOrderedList`,
  `Papers.arxiv_2609_13122.leftTrunc`, `Papers.arxiv_2609_13122.rightTrunc`,
  `Papers.arxiv_2609_13122.truncPeelingMax`.

## Source correspondence

Corresponds to `PeelingBase8UpperBound.tex`
(`\label{sec:construction}`, `arXiv:2609.13122`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_13122

local notation "Pt" => EuclideanSpace ℝ (Fin 2)

open PaperLib

/-! ### 1. Balanced three-block sizes -/

/-- Balanced three-way partition sizes $n_1 = \lceil n / 3 \rceil$, $n_2 = \lfloor (n + 1) / 3
\rfloor$, $n_3 = \lfloor n / 3 \rfloor$ indexed by `Fin 3`. -/
def blockSize (n : ℕ) (i : Fin 3) : ℕ :=
  match i with | 0 => (n + 2) / 3 | 1 => (n + 1) / 3 | 2 => n / 3
theorem blockSize_def (n : ℕ) (i : Fin 3) :
    blockSize n i = match i with | 0 => (n + 2) / 3 | 1 => (n + 1) / 3 | 2 => n / 3 := by rfl
@[simp] theorem blockSize_zero_idx (n : ℕ) : blockSize n 0 = (n + 2) / 3 := by rfl
@[simp] theorem blockSize_one_idx (n : ℕ) : blockSize n 1 = (n + 1) / 3 := by rfl
@[simp] theorem blockSize_two_idx (n : ℕ) : blockSize n 2 = n / 3 := by rfl
/-- The three block sizes sum to `n` explicitly. -/
theorem blockSize_add (n : ℕ) : blockSize n 0 + blockSize n 1 + blockSize n 2 = n := by
  simp only [blockSize_zero_idx, blockSize_one_idx, blockSize_two_idx]; omega
/-- The sum of `blockSize n i` over `i : Fin 3` equals `n`. -/
theorem sum_blockSize (n : ℕ) : ∑ i : Fin 3, blockSize n i = n := by
  rw [Fin.sum_univ_three]; exact blockSize_add n
/-- `blockSize n` is antitone on `Fin 3`. -/
theorem blockSize_antitone (n : ℕ) : Antitone (blockSize n) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all <;> omega
/-- Every `blockSize n i` equals either `⌊n / 3⌋` or `⌈n / 3⌉`. -/
theorem blockSize_eq_div_or_ceil (n : ℕ) (i : Fin 3) :
    blockSize n i = n / 3 ∨ blockSize n i = (n + 2) / 3 := by fin_cases i <;> simp; omega
/-- Every `blockSize n i` is at most `(n + 2) / 3`. -/
theorem blockSize_le_ceil (n : ℕ) (i : Fin 3) : blockSize n i ≤ (n + 2) / 3 := by
  fin_cases i <;> simp <;> omega
/-- Whenever `3 ≤ n`, every block has size at least `1`. -/
theorem one_le_blockSize {n : ℕ} (hn : 3 ≤ n) (i : Fin 3) : 1 ≤ blockSize n i :=
  by fin_cases i <;> simp <;> omega
/-- Whenever `4 ≤ n`, every block has size strictly less than `n`. -/
theorem blockSize_lt {n : ℕ} (hn : 4 ≤ n) (i : Fin 3) : blockSize n i < n :=
  by fin_cases i <;> simp <;> omega
/-- Uniform three-way remainder bound `n ≤ 3 * blockSize n i + 2`. -/
theorem le_three_mul_blockSize_add_two (n : ℕ) (i : Fin 3) : n ≤ 3 * blockSize n i + 2 :=
  by fin_cases i <;> simp <;> omega

/-! ### 2. Ray directions, scaling bounds, and invertible affine transformations -/

/-- Polar angles $2\pi/3$, $4\pi/3$, $0$ of the three rays $r_1, r_2, r_3$. -/
noncomputable def rayAngle : Fin 3 → ℝ | 0 => 2 * Real.pi / 3 | 1 => 4 * Real.pi / 3 | 2 => 0
@[simp] theorem rayAngle_zero : rayAngle 0 = 2 * Real.pi / 3 := by rfl
@[simp] theorem rayAngle_one : rayAngle 1 = 4 * Real.pi / 3 := by rfl
@[simp] theorem rayAngle_two : rayAngle 2 = 0 := by rfl

/-- Unit direction vectors of the three rays $r_1, r_2, r_3$ in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def rayDir : Fin 3 → Pt
  | 0 => !₂[-1 / 2, Real.sqrt 3 / 2] | 1 => !₂[-1 / 2, -Real.sqrt 3 / 2] | 2 => !₂[1, 0]
@[simp] theorem rayDir_zero : rayDir 0 = !₂[-1 / 2, Real.sqrt 3 / 2] := by rfl
@[simp] theorem rayDir_one : rayDir 1 = !₂[-1 / 2, -Real.sqrt 3 / 2] := by rfl
@[simp] theorem rayDir_two : rayDir 2 = !₂[1, 0] := by rfl
/-- Each `rayDir i` equals `(cos (rayAngle i), sin (rayAngle i))`. -/
theorem rayDir_eq_cos_sin (i : Fin 3) :
    rayDir i = !₂[Real.cos (rayAngle i), Real.sin (rayAngle i)] := by
  fin_cases i
  · simp only [Fin.zero_eta, rayDir_zero, rayAngle_zero,
      show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three, neg_div]
  · simp only [Fin.mk_one, rayDir_one, rayAngle_one,
      show (4 * Real.pi / 3 : ℝ) = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
      Real.sin_add_pi, Real.cos_pi_div_three, Real.sin_pi_div_three, neg_div]
  · simp

/-- Unit normal vectors orthogonal to `rayDir i` (obtained by quarter-turn rotation). -/
noncomputable def rayNormal : Fin 3 → Pt
  | 0 => !₂[-Real.sqrt 3 / 2, -1 / 2] | 1 => !₂[Real.sqrt 3 / 2, -1 / 2] | 2 => !₂[0, 1]
@[simp] theorem rayNormal_zero : rayNormal 0 = !₂[-Real.sqrt 3 / 2, -1 / 2] := by rfl
@[simp] theorem rayNormal_one : rayNormal 1 = !₂[Real.sqrt 3 / 2, -1 / 2] := by rfl
@[simp] theorem rayNormal_two : rayNormal 2 = !₂[0, 1] := by rfl
/-- Anchor distances $4, 2, 2$ along the three rays $r_1, r_2, r_3$. -/
def anchorDist : Fin 3 → ℝ | 0 => 4 | 1 => 2 | 2 => 2
@[simp] theorem anchorDist_zero : anchorDist 0 = 4 := by rfl
@[simp] theorem anchorDist_one : anchorDist 1 = 2 := by rfl
@[simp] theorem anchorDist_two : anchorDist 2 = 2 := by rfl

/-- Strict upper bound `1 + ∑ p ∈ P, (|p 0| + |p 1|)` on coordinate magnitudes of `P`. -/
noncomputable def coordBound (P : Finset Pt) : ℝ := 1 + ∑ p ∈ P, (|p 0| + |p 1|)
theorem coordBound_def (P : Finset Pt) : coordBound P = 1 + ∑ p ∈ P, (|p 0| + |p 1|) := by rfl
/-- Upper bound `1 + ∑ p ∈ P, ∑ q ∈ P, |p 1 - q 1| / |p 0 - q 0|` on pairwise slopes of `P`. -/
noncomputable def slopeBound (P : Finset Pt) : ℝ :=
  1 + ∑ p ∈ P, ∑ q ∈ P, |p 1 - q 1| / |p 0 - q 0|
theorem slopeBound_def (P : Finset Pt) :
    slopeBound P = 1 + ∑ p ∈ P, ∑ q ∈ P, |p 1 - q 1| / |p 0 - q 0| := by rfl
/-- Radial contraction scale `1 / (100 * coordBound P)` along a ray. -/
noncomputable def rayScale (P : Finset Pt) : ℝ := 1 / (100 * coordBound P)
theorem rayScale_def (P : Finset Pt) : rayScale P = 1 / (100 * coordBound P) := by rfl
/-- Transverse thinning scale `1 / (100 * slopeBound P)` normal to a ray. -/
noncomputable def thinScale (P : Finset Pt) : ℝ := 1 / (100 * slopeBound P)
theorem thinScale_def (P : Finset Pt) : thinScale P = 1 / (100 * slopeBound P) := by rfl

/-- `1 ≤ coordBound P` for every finite planar set `P`. -/
theorem one_le_coordBound (P : Finset Pt) : 1 ≤ coordBound P := by
  have h : 0 ≤ ∑ p ∈ P, (|p 0| + |p 1|) := Finset.sum_nonneg fun _ _ ↦ by positivity
  linarith [coordBound_def P]
/-- `0 < coordBound P` for every finite planar set `P`. -/
theorem coordBound_pos (P : Finset Pt) : 0 < coordBound P :=
  by exact lt_of_lt_of_le one_pos (one_le_coordBound P)
/-- Every coordinate of `p ∈ P` satisfies `|p k| < coordBound P`. -/
theorem abs_coord_lt_coordBound {P : Finset Pt} {p : Pt} (hp : p ∈ P) (k : Fin 2) :
    |p k| < coordBound P := by
  have hle := Finset.single_le_sum (f := fun q : Pt ↦ |q 0| + |q 1|)
    (fun _ _ ↦ by positivity) hp
  fin_cases k <;> simp <;> linarith [abs_nonneg (p 0), abs_nonneg (p 1), coordBound_def P]
/-- Every coordinate of `p ∈ P` satisfies `|p k| ≤ coordBound P`. -/
theorem abs_coord_le_coordBound {P : Finset Pt} {p : Pt} (hp : p ∈ P) (k : Fin 2) :
    |p k| ≤ coordBound P := by exact (abs_coord_lt_coordBound hp k).le
/-- `1 ≤ slopeBound P` for every finite planar set `P`. -/
theorem one_le_slopeBound (P : Finset Pt) : 1 ≤ slopeBound P := by
  have h : 0 ≤ ∑ p ∈ P, ∑ q ∈ P, |p 1 - q 1| / |p 0 - q 0| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  linarith [slopeBound_def P]
/-- `0 < slopeBound P` for every finite planar set `P`. -/
theorem slopeBound_pos (P : Finset Pt) : 0 < slopeBound P :=
  by exact lt_of_lt_of_le one_pos (one_le_slopeBound P)
/-- Distinct-$x$ pairs `p, q ∈ P` satisfy `|p 1 - q 1| ≤ slopeBound P * |p 0 - q 0|`. -/
theorem abs_sub_snd_le_slopeBound_mul {P : Finset Pt} {p q : Pt}
    (hp : p ∈ P) (hq : q ∈ P) (hne : p 0 ≠ q 0) :
    |p 1 - q 1| ≤ slopeBound P * |p 0 - q 0| := by
  have h1 := Finset.single_le_sum (f := fun r : Pt ↦ |p 1 - r 1| / |p 0 - r 0|)
    (fun _ _ ↦ by positivity) hq
  have h2 := Finset.single_le_sum (f := fun u : Pt ↦ ∑ r ∈ P, |u 1 - r 1| / |u 0 - r 0|)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) hp
  exact (div_le_iff₀ (abs_sub_pos.mpr hne)).mp (by linarith [slopeBound_def P])
/-- `0 < rayScale P` for every finite planar set `P`. -/
theorem rayScale_pos (P : Finset Pt) : 0 < rayScale P := by
  rw [rayScale_def]; have h := coordBound_pos P; positivity
/-- `0 < thinScale P` for every finite planar set `P`. -/
theorem thinScale_pos (P : Finset Pt) : 0 < thinScale P := by
  rw [thinScale_def]; have h := slopeBound_pos P; positivity
/-- `thinScale P ≤ 1 / 100` for every finite planar set `P`. -/
theorem thinScale_le_inv_hundred (P : Finset Pt) : thinScale P ≤ 1 / 100 := by
  rw [thinScale_def, div_le_div_iff₀ (mul_pos (by norm_num) (slopeBound_pos P)) (by norm_num)]
  linarith [one_le_slopeBound P]
/-- Strict coordinate contraction `|rayScale P * p k| < 1 / 100` for `p ∈ P`. -/
theorem abs_rayScale_mul_lt {P : Finset Pt} {p : Pt} (hp : p ∈ P) (k : Fin 2) :
    |rayScale P * p k| < 1 / 100 := by
  rw [abs_mul, abs_of_pos (rayScale_pos P), rayScale_def, one_div_mul_eq_div,
    div_lt_div_iff₀ (mul_pos (by norm_num) (coordBound_pos P)) (by norm_num)]
  linarith [abs_coord_lt_coordBound hp k]
/-- Coordinate contraction `|rayScale P * p k| ≤ 1 / 100` for `p ∈ P`. -/
theorem abs_rayScale_mul_le {P : Finset Pt} {p : Pt} (hp : p ∈ P) (k : Fin 2) :
    |rayScale P * p k| ≤ 1 / 100 := by exact (abs_rayScale_mul_lt hp k).le
/-- Normal-coordinate contraction `|rayScale P * thinScale P * p 1| ≤ 1 / 10000` for `p ∈ P`. -/
theorem abs_rayScale_thinScale_mul_le {P : Finset Pt} {p : Pt} (hp : p ∈ P) :
    |rayScale P * thinScale P * p 1| ≤ 1 / 10000 := by
  rw [show rayScale P * thinScale P * p 1 = thinScale P * (rayScale P * p 1) by ring,
    abs_mul, abs_of_nonneg (thinScale_pos P).le]
  exact (mul_le_mul (thinScale_le_inv_hundred P) (abs_rayScale_mul_le hp 1)
    (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
/-- Slope contraction `thinScale P * |p 1 - q 1| ≤ (1 / 100) * |p 0 - q 0|` for `p 0 ≠ q 0`. -/
theorem thinScale_mul_abs_sub_snd_le {P : Finset Pt} {p q : Pt}
    (hp : p ∈ P) (hq : q ∈ P) (hne : p 0 ≠ q 0) :
    thinScale P * |p 1 - q 1| ≤ (1 / 100) * |p 0 - q 0| := by
  rw [thinScale_def, one_div_mul_eq_div, div_le_iff₀ (mul_pos (by norm_num) (slopeBound_pos P))]
  linarith [abs_sub_snd_le_slopeBound_mul hp hq hne]

private lemma sq_sqrt_three : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
private lemma sqrt_three_lt_two : Real.sqrt 3 < 2 := by
  nlinarith [sq_sqrt_three, Real.sqrt_nonneg 3]
private lemma rayDir_norm_sq (i : Fin 3) :
    rayDir i 0 * rayDir i 0 + rayDir i 1 * rayDir i 1 = 1 :=
  by fin_cases i <;> simp [rayDir] <;> linear_combination (1 / 4 : ℝ) * sq_sqrt_three
private lemma rayNormal_coords (i : Fin 3) :
    rayNormal i 0 = -rayDir i 1 ∧ rayNormal i 1 = rayDir i 0 := by
  fin_cases i <;> simp [rayDir, rayNormal] <;> ring

private noncomputable def rayLinearEquiv (P : Finset Pt) (i : Fin 3) : Pt ≃ₗ[ℝ] Pt where
  toFun p := (rayScale P * p 0) • rayDir i + (rayScale P * thinScale P * p 1) • rayNormal i
  map_add' p q := by ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  map_smul' c p := by
    ext k; simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, RingHom.id_apply]; ring
  invFun q := !₂[(rayDir i 0 * q 0 + rayDir i 1 * q 1) / rayScale P,
    (rayNormal i 0 * q 0 + rayNormal i 1 * q 1) / (rayScale P * thinScale P)]
  left_inv p := by
    have hs : rayScale P ≠ 0 := (rayScale_pos P).ne'
    have hst : rayScale P * thinScale P ≠ 0 := mul_ne_zero hs (thinScale_pos P).ne'
    obtain ⟨hn0, hn1⟩ := rayNormal_coords i
    ext k; fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hn0, hn1, div_eq_iff hs, div_eq_iff hst]
    · linear_combination (rayScale P * p 0) * rayDir_norm_sq i
    · linear_combination (rayScale P * thinScale P * p 1) * rayDir_norm_sq i
  right_inv q := by
    have hs : rayScale P ≠ 0 := (rayScale_pos P).ne'
    have hst : rayScale P * thinScale P ≠ 0 := mul_ne_zero hs (thinScale_pos P).ne'
    obtain ⟨hn0, hn1⟩ := rayNormal_coords i
    ext k; fin_cases k <;>
      simp only [Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_div_cancel₀ _ hs, mul_div_cancel₀ _ hst,
        hn0, hn1]
    · linear_combination q 0 * rayDir_norm_sq i
    · linear_combination q 1 * rayDir_norm_sq i

/-- Invertible affine equivalence placing a scaled, thinned copy of `P` along ray `i`. -/
noncomputable def rayBlockEquiv (P : Finset Pt) (i : Fin 3) : Pt ≃ᵃ[ℝ] Pt :=
  (rayLinearEquiv P i).toAffineEquiv.trans (AffineEquiv.constVAdd ℝ Pt (anchorDist i • rayDir i))
@[simp] theorem rayBlockEquiv_apply (P : Finset Pt) (i : Fin 3) (p : Pt) :
    rayBlockEquiv P i p = (anchorDist i + rayScale P * p 0) • rayDir i +
      (rayScale P * thinScale P * p 1) • rayNormal i := by
  change anchorDist i • rayDir i +
    ((rayScale P * p 0) • rayDir i + (rayScale P * thinScale P * p 1) • rayNormal i) = _
  rw [← add_assoc, ← add_smul]

private noncomputable def flattenLinearEquiv : Pt ≃ₗ[ℝ] Pt where
  toFun q := !₂[q 0, (1 / 100 : ℝ) * q 1]
  map_add' p q := by ext k; fin_cases k <;> simp [mul_add]
  map_smul' c p := by ext k; fin_cases k <;> simp [mul_left_comm]
  invFun q := !₂[q 0, 100 * q 1]
  left_inv q := by ext k; fin_cases k <;> simp
  right_inv q := by ext k; fin_cases k <;> simp
/-- Global vertical flattening invertible affine equivalence `q ↦ (q 0, (1 / 100) * q 1)`. -/
noncomputable def flattenEquiv : Pt ≃ᵃ[ℝ] Pt := flattenLinearEquiv.toAffineEquiv
theorem flattenEquiv_apply (q : Pt) : flattenEquiv q = !₂[q 0, (1 / 100 : ℝ) * q 1] := by rfl
@[simp] theorem flattenEquiv_apply_zero (q : Pt) : (flattenEquiv q) 0 = q 0 := by rfl
@[simp] theorem flattenEquiv_apply_one (q : Pt) :
    (flattenEquiv q) 1 = (1 / 100 : ℝ) * q 1 := by
  rfl

/-! ### 3. Recursive planar configurations $S_n$ and top-level blocks $B_i$ -/

/-- Recursive planar point configuration $S_n$: empty for $n = 0$, a point for $n = 1$, two
points for $n = 2$, a flat obtuse triangle for $n = 3$, and the flattened union of three
ray-placed recursive blocks for $n \ge 4$. -/
noncomputable def flatSet : ℕ → Finset Pt
  | 0 => ∅ | 1 => by classical exact {!₂[(0 : ℝ), 0]}
  | 2 => by classical exact {!₂[(0 : ℝ), 0], !₂[(1 : ℝ), 0]}
  | 3 => by classical exact {!₂[(-1 : ℝ), 0], !₂[(0 : ℝ), 1 / 4], !₂[(1 : ℝ), 0]}
  | n + 4 => Finset.univ.biUnion fun i : Fin 3 ↦
      have : blockSize (n + 4) i < n + 4 := blockSize_lt (by omega) i
      let S := flatSet (blockSize (n + 4) i)
      S.map ((rayBlockEquiv S i).trans flattenEquiv).toEquiv.toEmbedding
termination_by n => n

/-- Invertible affine equivalence mapping `flatSet (blockSize n i)` onto `blockSet n i`. -/
noncomputable def blockAffineEquiv (n : ℕ) (i : Fin 3) : Pt ≃ᵃ[ℝ] Pt :=
  (rayBlockEquiv (flatSet (blockSize n i)) i).trans flattenEquiv
/-- The $i$-th top-level flattened block $B_i$ of `flatSet n`. -/
noncomputable def blockSet (n : ℕ) (i : Fin 3) : Finset Pt :=
  (flatSet (blockSize n i)).map (blockAffineEquiv n i).toEquiv.toEmbedding
@[simp] theorem flatSet_zero : flatSet 0 = ∅ := by unfold flatSet; rfl
/-- Base configuration $S_1 = \{(0, 0)\}$. -/
theorem flatSet_one : flatSet 1 = by classical exact {!₂[(0 : ℝ), 0]} := by unfold flatSet; rfl
/-- Base configuration $S_2 = \{(0, 0), (1, 0)\}$. -/
theorem flatSet_two :
    flatSet 2 = by classical exact {!₂[(0 : ℝ), 0], !₂[(1 : ℝ), 0]} := by unfold flatSet; rfl
/-- Base configuration $S_3 = \{(-1, 0), (0, 1 / 4), (1, 0)\}$ (a flat obtuse triangle). -/
theorem flatSet_three :
    flatSet 3 = by classical exact {!₂[(-1 : ℝ), 0], !₂[(0 : ℝ), 1 / 4], !₂[(1 : ℝ), 0]} := by
  unfold flatSet; rfl
theorem blockAffineEquiv_def (n : ℕ) (i : Fin 3) :
    blockAffineEquiv n i =
      (rayBlockEquiv (flatSet (blockSize n i)) i).trans flattenEquiv := by
  rfl
@[simp] theorem blockAffineEquiv_apply_zero (n : ℕ) (i : Fin 3) (p : Pt) :
    (blockAffineEquiv n i p) 0 = (rayBlockEquiv (flatSet (blockSize n i)) i p) 0 := by rfl
@[simp] theorem blockAffineEquiv_apply_one (n : ℕ) (i : Fin 3) (p : Pt) :
    (blockAffineEquiv n i p) 1 =
      (1 / 100 : ℝ) * (rayBlockEquiv (flatSet (blockSize n i)) i p) 1 :=
  by rfl
theorem blockSet_def (n : ℕ) (i : Fin 3) :
    blockSet n i =
      (flatSet (blockSize n i)).map (blockAffineEquiv n i).toEquiv.toEmbedding := by
  rfl
theorem mem_blockSet_iff {n : ℕ} {i : Fin 3} {q : Pt} :
    q ∈ blockSet n i ↔ ∃ p ∈ flatSet (blockSize n i), blockAffineEquiv n i p = q := by
  rw [blockSet_def, Finset.mem_map]; rfl
/-- Recursive unfolding of `flatSet n` into the union of `blockSet n i` for `4 ≤ n`. -/
theorem flatSet_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    flatSet n = Finset.univ.biUnion (blockSet n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩; conv_lhs => unfold flatSet
  rfl

/-- Every point `q ∈ blockSet n 0` has first coordinate strictly in `(-2.01, -1.99)`. -/
theorem coord0_mem_blockSet_zero {n : ℕ} {q : Pt} (hq : q ∈ blockSet n 0) :
    (-2.01 : ℝ) < q 0 ∧ q 0 < -1.99 := by
  obtain ⟨p, hp, rfl⟩ := mem_blockSet_iff.mp hq
  simp only [blockAffineEquiv_apply_zero, rayBlockEquiv_apply, anchorDist_zero, rayDir_zero,
    rayNormal_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
  have h1 := abs_lt.mp (abs_rayScale_mul_lt hp 0); have h2 := abs_le.mp
    (abs_rayScale_thinScale_mul_le hp)
  constructor <;> nlinarith [Real.sqrt_nonneg 3, sqrt_three_lt_two]
/-- Every point `q ∈ blockSet n 1` has first coordinate strictly in `(-1.01, -0.99)`. -/
theorem coord0_mem_blockSet_one {n : ℕ} {q : Pt} (hq : q ∈ blockSet n 1) :
    (-1.01 : ℝ) < q 0 ∧ q 0 < -0.99 := by
  obtain ⟨p, hp, rfl⟩ := mem_blockSet_iff.mp hq
  simp only [blockAffineEquiv_apply_zero, rayBlockEquiv_apply, anchorDist_one, rayDir_one,
    rayNormal_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
  have h1 := abs_lt.mp (abs_rayScale_mul_lt hp 0); have h2 := abs_le.mp
    (abs_rayScale_thinScale_mul_le hp)
  constructor <;> nlinarith [Real.sqrt_nonneg 3, sqrt_three_lt_two]
/-- Every point `q ∈ blockSet n 2` has first coordinate strictly in `(1.99, 2.01)`. -/
theorem coord0_mem_blockSet_two {n : ℕ} {q : Pt} (hq : q ∈ blockSet n 2) :
    (1.99 : ℝ) < q 0 ∧ q 0 < 2.01 := by
  obtain ⟨p, hp, rfl⟩ := mem_blockSet_iff.mp hq
  simp only [blockAffineEquiv_apply_zero, rayBlockEquiv_apply, anchorDist_two, rayDir_two,
    rayNormal_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
  have h1 := abs_lt.mp (abs_rayScale_mul_lt hp 0); constructor <;> linarith
/-- Combined first-coordinate interval bounds for all three blocks `blockSet n i`. -/
theorem blockSet_coord0_bounds (n : ℕ) :
    (∀ q ∈ blockSet n 0, (-2.01 : ℝ) < q 0 ∧ q 0 < -1.99) ∧
      (∀ q ∈ blockSet n 1, (-1.01 : ℝ) < q 0 ∧ q 0 < -0.99) ∧
      (∀ q ∈ blockSet n 2, (1.99 : ℝ) < q 0 ∧ q 0 < 2.01) := by
  exact ⟨fun _ hq ↦ coord0_mem_blockSet_zero hq, fun _ hq ↦ coord0_mem_blockSet_one hq,
    fun _ hq ↦ coord0_mem_blockSet_two hq⟩
/-- Every point of `blockSet n i` lies strictly to the left of every point of `blockSet n j`
whenever `i < j`. -/
theorem x_lt_of_mem_blockSet {n : ℕ} {i j : Fin 3} (hij : i < j) {p q : Pt}
    (hp : p ∈ blockSet n i) (hq : q ∈ blockSet n j) : p 0 < q 0 := by
  fin_cases i <;> fin_cases j <;> simp at hij
  · linarith [(coord0_mem_blockSet_zero hp).2, (coord0_mem_blockSet_one hq).1]
  · linarith [(coord0_mem_blockSet_zero hp).2, (coord0_mem_blockSet_two hq).1]
  · linarith [(coord0_mem_blockSet_one hp).2, (coord0_mem_blockSet_two hq).1]
/-- The three top-level blocks `blockSet n 0`, `blockSet n 1`, `blockSet n 2` are pairwise
disjoint. -/
theorem pairwise_disjoint_blockSet (n : ℕ) :
    Pairwise (Function.onFun Disjoint (blockSet n)) := by
  intro i j hij; rw [Function.onFun, Finset.disjoint_left]; intro p hpi hpj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact (lt_irrefl (p 0)) (x_lt_of_mem_blockSet hlt hpi hpj)
  · exact (lt_irrefl (p 0)) (x_lt_of_mem_blockSet hgt hpj hpi)

private lemma abs_thin_sqrt_le {S : Finset Pt} {p q : Pt}
    (hp : p ∈ S) (hq : q ∈ S) (hpq : p 0 < q 0) :
    |thinScale S * (q 1 - p 1) * (Real.sqrt 3 / 2)| ≤ (1 / 100) * (q 0 - p 0) := by
  have hthin := thinScale_mul_abs_sub_snd_le hq hp hpq.ne'
  rw [abs_of_pos (sub_pos.mpr hpq)] at hthin
  have hs3 : |Real.sqrt 3 / 2| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]; linarith [sqrt_three_lt_two]
  rw [abs_mul, abs_mul, abs_of_pos (thinScale_pos S)]
  exact (mul_le_mul_of_nonneg_left hs3 (mul_nonneg (thinScale_pos S).le (abs_nonneg _))).trans
    (by linarith)

/-- On `flatSet (blockSize n 0)`, `blockAffineEquiv n 0` strictly reverses first coordinates. -/
theorem blockAffineEquiv_coord0_lt_zero {n : ℕ} {p q : Pt}
    (hp : p ∈ flatSet (blockSize n 0)) (hq : q ∈ flatSet (blockSize n 0)) (hpq : p 0 < q 0) :
    (blockAffineEquiv n 0 q) 0 < (blockAffineEquiv n 0 p) 0 := by
  have hs := rayScale_pos (flatSet (blockSize n 0))
  have hb := abs_le.mp (abs_thin_sqrt_le hp hq hpq)
  simp only [blockAffineEquiv_apply_zero, rayBlockEquiv_apply, anchorDist_zero, rayDir_zero,
    rayNormal_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
  have hlin : -(1 / 2) * (q 0 - p 0) -
    thinScale (flatSet (blockSize n 0)) * (q 1 - p 1) * (Real.sqrt 3 / 2) < 0 := by linarith
  nlinarith
/-- On `flatSet (blockSize n 1)`, `blockAffineEquiv n 1` strictly reverses first coordinates. -/
theorem blockAffineEquiv_coord0_lt_one {n : ℕ} {p q : Pt}
    (hp : p ∈ flatSet (blockSize n 1)) (hq : q ∈ flatSet (blockSize n 1)) (hpq : p 0 < q 0) :
    (blockAffineEquiv n 1 q) 0 < (blockAffineEquiv n 1 p) 0 := by
  have hs := rayScale_pos (flatSet (blockSize n 1))
  have hb := abs_le.mp (abs_thin_sqrt_le hp hq hpq)
  simp only [blockAffineEquiv_apply_zero, rayBlockEquiv_apply, anchorDist_one, rayDir_one,
    rayNormal_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
  have hlin : -(1 / 2) * (q 0 - p 0) +
    thinScale (flatSet (blockSize n 1)) * (q 1 - p 1) * (Real.sqrt 3 / 2) < 0 := by linarith
  nlinarith
/-- On `flatSet (blockSize n 2)`, `blockAffineEquiv n 2` strictly preserves first coordinates. -/
theorem blockAffineEquiv_coord0_lt_two {n : ℕ} {p q : Pt}
    (_hp : p ∈ flatSet (blockSize n 2)) (_hq : q ∈ flatSet (blockSize n 2)) (hpq : p 0 < q 0) :
    (blockAffineEquiv n 2 p) 0 < (blockAffineEquiv n 2 q) 0 := by
  have hs := rayScale_pos (flatSet (blockSize n 2))
  simp only [blockAffineEquiv_apply_zero, rayBlockEquiv_apply, anchorDist_two, rayDir_two,
    rayNormal_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
  nlinarith
private lemma blockAffineEquiv_coord0_ne {n : ℕ} {i : Fin 3} {p q : Pt}
    (hp : p ∈ flatSet (blockSize n i)) (hq : q ∈ flatSet (blockSize n i)) (hne : p 0 ≠ q 0) :
    (blockAffineEquiv n i p) 0 ≠ (blockAffineEquiv n i q) 0 := by
  fin_cases i <;> rcases lt_or_gt_of_ne hne with h | h
  exacts [(blockAffineEquiv_coord0_lt_zero hp hq h).ne',
    (blockAffineEquiv_coord0_lt_zero hq hp h).ne, (blockAffineEquiv_coord0_lt_one hp hq h).ne',
    (blockAffineEquiv_coord0_lt_one hq hp h).ne, (blockAffineEquiv_coord0_lt_two hp hq h).ne,
    (blockAffineEquiv_coord0_lt_two hq hp h).ne']
/-- First coordinates are strictly injective on `flatSet n` for every `n : ℕ`. -/
theorem injOn_coord0_flatSet (n : ℕ) : Set.InjOn (fun p : Pt ↦ p 0) (flatSet n : Set Pt) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases lt_or_ge n 4 with hn4 | hn4
    · interval_cases n
      · simp
      · rw [flatSet_one]; simp
      · rw [flatSet_two]; intro p hp q hq hpq
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hp hq
        rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> first | rfl | norm_num at hpq
      · rw [flatSet_three]; intro p hp q hq hpq
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hp hq
        rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
          first | rfl | norm_num at hpq
    · rw [flatSet_of_four_le hn4]; intro p hp q hq hpq
      simp only [Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ, true_and] at hp hq
      obtain ⟨i, hpi⟩ := hp; obtain ⟨j, hqj⟩ := hq
      obtain rfl : i = j := by
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (x_lt_of_mem_blockSet hlt hpi hqj).ne hpq
        · exact (x_lt_of_mem_blockSet hgt hqj hpi).ne' hpq
      obtain ⟨p', hp', rfl⟩ := mem_blockSet_iff.mp hpi
      obtain ⟨q', hq', rfl⟩ := mem_blockSet_iff.mp hqj
      have hpq0 : p' 0 = q' 0 := by by_contra h0; exact blockAffineEquiv_coord0_ne hp' hq' h0 hpq
      exact congrArg (blockAffineEquiv n i) (ih _ (blockSize_lt hn4 i) hp' hq' hpq0)
/-- First coordinates are strictly injective on every block `blockSet n i`. -/
theorem injOn_coord0_blockSet (n : ℕ) (i : Fin 3) :
    Set.InjOn (fun p : Pt ↦ p 0) (blockSet n i : Set Pt) := by
  intro p hp q hq hpq
  obtain ⟨p', hp', rfl⟩ := mem_blockSet_iff.mp hp; obtain ⟨q', hq', rfl⟩ := mem_blockSet_iff.mp hq
  have hpq0 : p' 0 = q' 0 := by by_contra hne0; exact blockAffineEquiv_coord0_ne hp' hq' hne0 hpq
  exact congrArg (blockAffineEquiv n i) (injOn_coord0_flatSet (blockSize n i) hp' hq' hpq0)
private lemma ne_of_coord0_ne {p q : Pt} (h : p 0 ≠ q 0) : p ≠ q :=
  fun hpq ↦ h (congrArg (fun v : Pt ↦ v 0) hpq)
@[simp] theorem card_flatSet (n : ℕ) : (flatSet n).card = n := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases lt_or_ge n 4 with hn4 | hn4
    · interval_cases n
      · simp
      · rw [flatSet_one]; simp
      · rw [flatSet_two]
        simp [ne_of_coord0_ne (by norm_num : (!₂[(0 : ℝ), 0] : Pt) 0 ≠ !₂[1, 0] 0)]
      · rw [flatSet_three, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_singleton]
        · exact mt Finset.mem_singleton.mp (ne_of_coord0_ne (by norm_num))
        · exact mt Finset.mem_insert.mp (not_or.mpr ⟨ne_of_coord0_ne (by norm_num),
            mt Finset.mem_singleton.mp (ne_of_coord0_ne (by norm_num))⟩)
    · rw [flatSet_of_four_le hn4, Finset.card_biUnion]
      · simp_rw [blockSet_def, Finset.card_map]
        rw [Finset.sum_congr rfl (fun i _ ↦ ih _ (blockSize_lt hn4 i)), sum_blockSize]
      · intro i _ j _ hij; exact pairwise_disjoint_blockSet n hij
@[simp] theorem card_blockSet (n : ℕ) (i : Fin 3) : (blockSet n i).card = blockSize n i := by
  rw [blockSet_def, Finset.card_map, card_flatSet]

/-! ### 4. Left-to-right ordering, one-sided truncations, and $h(n, a)$ -/
private def coordLex (p q : Pt) : Prop := p 0 < q 0 ∨ (p 0 = q 0 ∧ p 1 ≤ q 1)
private local instance instIsTransCoordLex : IsTrans Pt coordLex :=
  ⟨fun _ _ _ hpq hqr ↦ by
    rcases hpq with h1 | ⟨h1, h2⟩ <;> rcases hqr with h3 | ⟨h3, h4⟩
    exacts [Or.inl (h1.trans h3), Or.inl (h1.trans_eq h3), Or.inl (h1.trans_lt h3),
      Or.inr ⟨h1.trans h3, h2.trans h4⟩]⟩
private local instance instAntisymmCoordLex : Std.Antisymm coordLex :=
  ⟨fun p q hpq hqp ↦ by
    rcases hpq with h1 | ⟨h0, h1⟩ <;> rcases hqp with h2 | ⟨h0', h2⟩
    exacts [absurd (h1.trans h2) (lt_irrefl _), absurd (h1.trans_eq h0') (lt_irrefl _),
      absurd (h2.trans_eq h0) (lt_irrefl _), by ext k; fin_cases k; exacts [h0, le_antisymm h1 h2]]⟩
private local instance instTotalCoordLex : Std.Total coordLex :=
  ⟨fun p q ↦ by
    rcases lt_trichotomy (p 0) (q 0) with hlt | heq | hgt
    exacts [Or.inl (Or.inl hlt),
      (le_total (p 1) (q 1)).imp (fun h ↦ Or.inr ⟨heq, h⟩) (fun h ↦ Or.inr ⟨heq.symm, h⟩),
      Or.inr (Or.inl hgt)]⟩
/-- Left-to-right enumeration of a finite planar point set `P` ordered by first coordinate. -/
noncomputable def sortByCoord0 (P : Finset Pt) : List Pt := by classical exact P.sort coordLex
/-- `sortByCoord0 P` is duplicate-free. -/
theorem sortByCoord0_nodup (P : Finset Pt) : (sortByCoord0 P).Nodup := by
  classical exact P.sort_nodup coordLex
@[simp] theorem length_sortByCoord0 (P : Finset Pt) : (sortByCoord0 P).length = P.card := by
  classical exact P.length_sort coordLex
@[simp] theorem mem_sortByCoord0_iff {P : Finset Pt} {p : Pt} :
    p ∈ sortByCoord0 P ↔ p ∈ P := by
  classical exact P.mem_sort coordLex
@[simp] theorem toFinset_sortByCoord0 [DecidableEq Pt] (P : Finset Pt) :
    (sortByCoord0 P).toFinset = P := by ext p; simp
/-- Whenever first coordinates are injective on `P`, `sortByCoord0 P` is strictly $x$-increasing. -/
theorem pairwise_coord0_lt_sortByCoord0 {P : Finset Pt}
    (hP : Set.InjOn (fun p : Pt ↦ p 0) (P : Set Pt)) :
    (sortByCoord0 P).Pairwise (fun p q ↦ p 0 < q 0) := by
  classical
  have hsort : (P.sort coordLex).Pairwise coordLex := P.pairwise_sort coordLex
  have hnodup : (P.sort coordLex).Nodup := P.sort_nodup coordLex
  have hmem : ∀ p ∈ P.sort coordLex, p ∈ P := fun p hp ↦ (P.mem_sort coordLex).mp hp
  change (P.sort coordLex).Pairwise (fun p q ↦ p 0 < q 0)
  rw [List.pairwise_iff_forall_sublist] at hsort ⊢; intro a b hab
  rcases hsort hab with hlt | ⟨heq, -⟩
  · exact hlt
  · obtain rfl := hP (hmem a (hab.subset (by simp))) (hmem b (hab.subset (by simp))) heq
    exact False.elim (List.nodup_iff_sublist.mp hnodup a hab)
/-- Uniqueness of `sortByCoord0 P` among duplicate-free strictly $x$-increasing lists. -/
theorem eq_sortByCoord0_of_pairwise_coord0_lt {P : Finset Pt} {L : List Pt}
    (hL_nodup : L.Nodup) (hL_mem : ∀ x, x ∈ L ↔ x ∈ P)
    (hL_pw : L.Pairwise (fun p q ↦ p 0 < q 0)) : L = sortByCoord0 P := by
  classical
  have hperm : L.Perm (sortByCoord0 P) := by
    rw [List.perm_ext_iff_of_nodup hL_nodup (sortByCoord0_nodup P)]
    intro x; rw [hL_mem, mem_sortByCoord0_iff]
  have hL_lex : L.Pairwise coordLex := hL_pw.imp fun hlt ↦ Or.inl hlt
  exact hperm.eq_of_pairwise' hL_lex (P.pairwise_sort coordLex)

/-- Unique left-to-right ordered list of `flatSet n` with strictly increasing $x$-coordinates. -/
noncomputable def flatOrderedList (n : ℕ) : List Pt := sortByCoord0 (flatSet n)
theorem flatOrderedList_def (n : ℕ) : flatOrderedList n = sortByCoord0 (flatSet n) := by rfl
/-- `flatOrderedList n` is duplicate-free. -/
theorem flatOrderedList_nodup (n : ℕ) : (flatOrderedList n).Nodup :=
  by exact sortByCoord0_nodup (flatSet n)
@[simp] theorem length_flatOrderedList (n : ℕ) : (flatOrderedList n).length = n := by
  rw [flatOrderedList_def, length_sortByCoord0, card_flatSet]
@[simp] theorem mem_flatOrderedList_iff {n : ℕ} {p : Pt} :
    p ∈ flatOrderedList n ↔ p ∈ flatSet n := by exact mem_sortByCoord0_iff
@[simp] theorem toFinset_flatOrderedList [DecidableEq Pt] (n : ℕ) :
    (flatOrderedList n).toFinset = flatSet n := by exact toFinset_sortByCoord0 (flatSet n)
/-- `flatOrderedList n` has strictly increasing first coordinates. -/
theorem pairwise_coord0_lt_flatOrderedList (n : ℕ) :
    (flatOrderedList n).Pairwise (fun p q ↦ p 0 < q 0) :=
  by exact pairwise_coord0_lt_sortByCoord0 (injOn_coord0_flatSet n)
/-- Uniqueness of `flatOrderedList n` by duplicate-freeness, membership, and strict $x$-order. -/
theorem eq_flatOrderedList_of_pairwise_coord0_lt {n : ℕ} {L : List Pt} (hL_nodup : L.Nodup)
    (hL_mem : ∀ x, x ∈ L ↔ x ∈ flatSet n) (hL_pw : L.Pairwise (fun p q ↦ p 0 < q 0)) :
    L = flatOrderedList n := by exact eq_sortByCoord0_of_pairwise_coord0_lt hL_nodup hL_mem hL_pw

/-- Left $a$-truncation $S_n^-[a]$ obtained by deleting the `a` leftmost points of `flatSet n`. -/
noncomputable def leftTrunc (n a : ℕ) : Finset Pt :=
  by classical exact ((flatOrderedList n).drop a).toFinset
theorem leftTrunc_def (n a : ℕ) :
    leftTrunc n a = by classical exact ((flatOrderedList n).drop a).toFinset := by rfl
/-- Right $a$-truncation $S_n^+[a]$ obtained by deleting the `a` rightmost points of `flatSet n`. -/
noncomputable def rightTrunc (n a : ℕ) : Finset Pt :=
  by classical exact ((flatOrderedList n).reverse.drop a).toFinset
theorem rightTrunc_def (n a : ℕ) :
    rightTrunc n a = by classical exact ((flatOrderedList n).reverse.drop a).toFinset := by rfl
/-- Maximum peeling number $h(n, a) = \max\{\pi(S_n^-[a]), \pi(S_n^+[a])\}$. -/
noncomputable def truncPeelingMax (n a : ℕ) : ℕ :=
  max (Convex.peelingNumber (leftTrunc n a)) (Convex.peelingNumber (rightTrunc n a))
theorem truncPeelingMax_def (n a : ℕ) : truncPeelingMax n a =
    max (Convex.peelingNumber (leftTrunc n a)) (Convex.peelingNumber (rightTrunc n a)) := by rfl
@[simp] theorem leftTrunc_zero (n : ℕ) : leftTrunc n 0 = flatSet n :=
  by classical rw [leftTrunc_def, List.drop_zero, toFinset_flatOrderedList]
@[simp] theorem rightTrunc_zero (n : ℕ) : rightTrunc n 0 = flatSet n :=
  by classical ext p; simp [rightTrunc_def]
@[simp] theorem truncPeelingMax_zero (n : ℕ) :
    truncPeelingMax n 0 = Convex.peelingNumber (flatSet n) := by
  rw [truncPeelingMax_def, leftTrunc_zero, rightTrunc_zero, max_self]
/-- Every left truncation `leftTrunc n a` is a subset of `flatSet n`. -/
theorem leftTrunc_subset (n a : ℕ) : leftTrunc n a ⊆ flatSet n := by
  classical intro p hp; rw [leftTrunc_def, List.mem_toFinset] at hp
  exact mem_flatOrderedList_iff.mp (List.mem_of_mem_drop hp)
/-- Every right truncation `rightTrunc n a` is a subset of `flatSet n`. -/
theorem rightTrunc_subset (n a : ℕ) : rightTrunc n a ⊆ flatSet n := by
  classical intro p hp; rw [rightTrunc_def, List.mem_toFinset] at hp
  exact mem_flatOrderedList_iff.mp (List.mem_reverse.mp (List.mem_of_mem_drop hp))
@[simp] theorem card_leftTrunc (n a : ℕ) : (leftTrunc n a).card = n - a := by
  classical rw [leftTrunc_def, List.toFinset_card_of_nodup (flatOrderedList_nodup n).drop,
    List.length_drop, length_flatOrderedList]
@[simp] theorem card_rightTrunc (n a : ℕ) : (rightTrunc n a).card = n - a := by
  classical rw [rightTrunc_def,
    List.toFinset_card_of_nodup (List.nodup_reverse.mpr (flatOrderedList_nodup n)).drop,
    List.length_drop, List.length_reverse, length_flatOrderedList]
/-- Upper bound `Convex.peelingNumber (leftTrunc n a) ≤ truncPeelingMax n a`. -/
theorem peelingNumber_leftTrunc_le_truncPeelingMax (n a : ℕ) :
    Convex.peelingNumber (leftTrunc n a) ≤ truncPeelingMax n a := by exact le_max_left _ _
/-- Upper bound `Convex.peelingNumber (rightTrunc n a) ≤ truncPeelingMax n a`. -/
theorem peelingNumber_rightTrunc_le_truncPeelingMax (n a : ℕ) :
    Convex.peelingNumber (rightTrunc n a) ≤ truncPeelingMax n a := by exact le_max_right _ _

end Papers.arxiv_2609_13122
