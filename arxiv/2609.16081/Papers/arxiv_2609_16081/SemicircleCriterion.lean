module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianqiang Zhao, "Largest Circle Enclosing
   Exactly $n$ Interior Lattice Points. II", arXiv:2609.16081 (v1),
   https://arxiv.org/abs/2609.16081. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2609_16081.Defs
public import Papers.arxiv_2609_16081.VolumeBounds
public import Papers.arxiv_2609_16081.Perturbation
import Mathlib.Analysis.Complex.Arg

/-!
# Non-MAC Decoration Triangle Criterion (Theorem 19)

This module formalizes Section 6, Theorem 19 of Jianqiang Zhao,
*"Largest Circle Enclosing Exactly $n$ Interior Lattice Points. II"* (`arXiv:2609.16081v1`):

- **Open-semicircle perturbation** (`exists_perturbed_larger_circle_of_open_semicircle`): if all
  decorations of a planar circle $(c, r)$ ($r > 0$) lie in an open semicircle
  $\langle p - c, v \rangle < 0$, pushing $c$ along $v$ with radius $\sqrt{r^2 + s^2}$ strictly
  increases the radius while preserving the set of interior lattice points.
- **No non-obtuse decoration triangle implies open semicircle**
  (`exists_open_semicircle_of_no_nonobtuse_triangle`): if a lattice circle has at least $3$
  decorations and no three distinct decorations form a non-obtuse triangle, then the largest
  empty arc between consecutive decorations has angle measure $> \pi$ (by Thales's theorem and
  the inscribed angle formula), so all decorations lie in an open semicircle.
- **Non-MAC criterion** (`not_isMAC_of_no_nonobtuse_decoration_triangle`,
  Theorem 19): if no three distinct decorations of any largest lattice
  $n$-circle form a non-obtuse triangle, then $n$ is a non-MAC number.

## Main declarations

- `IsNonObtuseTriangle2`, `IsAcuteTriangle2`
- `exists_perturbed_larger_circle_of_open_semicircle`
- `inner_circle_chord_eq_sin_sin_cos`
- `exists_open_semicircle_of_no_nonobtuse_triangle`
- `not_isMAC_of_no_nonobtuse_decoration_triangle`

## Source correspondence

- `arxiv2.tex` (`arXiv:2609.16081v1`), Section 6, lines 539–556
  (Theorem 19 and Figure 7).

## Formalization Notes

- In `arXiv:2609.16081v1` line 540, Theorem 19 states "acute" rather than
  "non-obtuse" (for $n = 0$, $M_0$ has four decorations forming a square, so every triple forms a
  right triangle rather than a strictly acute triangle, while $0$ is MAC; line 555 of the paper
  states the search condition as "non-obtuse triangles"). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2609_16081

open Metric

/-- A triangle `(p₁, p₂, p₃)` in `ℝ^2` is non-obtuse if all three interior angles are at most `90°`,
i.e., the inner products of the edge vectors at all three vertices are non-negative. -/
@[expose]
def IsNonObtuseTriangle2 (p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)) : Prop :=
  0 ≤ inner ℝ (p₂ - p₁) (p₃ - p₁) ∧
  0 ≤ inner ℝ (p₁ - p₂) (p₃ - p₂) ∧
  0 ≤ inner ℝ (p₁ - p₃) (p₂ - p₃)

/-- A triangle `(p₁, p₂, p₃)` in `ℝ^2` is strictly acute if all three interior angles are
strictly less than `90°`, i.e., the inner products of the edge vectors at all three vertices are
strictly positive. -/
@[expose]
def IsAcuteTriangle2 (p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)) : Prop :=
  0 < inner ℝ (p₂ - p₁) (p₃ - p₁) ∧
  0 < inner ℝ (p₁ - p₂) (p₃ - p₂) ∧
  0 < inner ℝ (p₁ - p₃) (p₂ - p₃)

/-- If all decorations of a circle `(c, r)` (`r > 0`) lie in an open semicircle
`inner ℝ (latticePoint 2 z - c) v < 0`, then pushing `c` along `v` strictly increases the radius
while keeping the interior lattice points unchanged. -/
lemma exists_perturbed_larger_circle_of_open_semicircle
    {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ = 1)
    (hsemi : ∀ z ∈ decorations 2 c r, inner ℝ (latticePoint 2 z - c) v < 0) :
    ∃ (c' : EuclideanSpace ℝ (Fin 2)) (r' : ℝ),
      r < r' ∧ interiorLatticePoints 2 c' r' = interiorLatticePoints 2 c r := by
  classical
  let InSet := interiorLatticePoints 2 c r
  let OutSet := (latticeBox 2 c (r + 2)).filter (fun z ↦ r < dist (latticePoint 2 z) c)
  let δ₁ : ℝ := if hne : InSet.Nonempty then
    min (1 / 2) ((InSet.inf' hne (fun z ↦ r - dist (latticePoint 2 z) c)) / 2)
  else 1 / 2
  let δ₂ : ℝ := if hne : OutSet.Nonempty then
    min (1 / 2) ((OutSet.inf' hne (fun z ↦ dist (latticePoint 2 z) c - r)) / 3)
  else 1 / 2
  have hδ₁_pos : 0 < δ₁ := by
    dsimp [δ₁]; split_ifs with hne
    · refine lt_min (by norm_num) (half_pos ?_)
      rw [Finset.lt_inf'_iff]; intro z hz
      exact sub_pos.mpr (mem_ball.mp (mem_interiorLatticePoints.mp hz))
    · norm_num
  have hδ₂_pos : 0 < δ₂ := by
    dsimp [δ₂]; split_ifs with hne
    · refine lt_min (by norm_num) (div_pos ?_ (by norm_num))
      rw [Finset.lt_inf'_iff]; intro z hz
      exact sub_pos.mpr (Finset.mem_filter.mp hz).2
    · norm_num
  let s : ℝ := min δ₁ δ₂
  have hs_pos : 0 < s := lt_min hδ₁_pos hδ₂_pos
  have hs_le_half : s ≤ 1 / 2 := le_trans (min_le_left _ _) (by
    dsimp [δ₁]; split_ifs <;> [exact min_le_left _ _; exact le_rfl])
  let c' : EuclideanSpace ℝ (Fin 2) := c + s • v
  let r' : ℝ := √(r ^ 2 + s ^ 2)
  have hr'_pos : 0 < r' := Real.sqrt_pos.mpr (by positivity)
  have hr_lt_r' : r < r' := by
    rw [← Real.sqrt_sq hr.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg r) (by nlinarith)
  have hr'_lt_rs : r' < r + s := by
    nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ r ^ 2 + s ^ 2)]
  refine ⟨c', r', hr_lt_r', ?_⟩
  ext z
  simp only [mem_interiorLatticePoints, mem_ball]
  constructor
  · intro hlt
    by_contra hge
    push Not at hge
    by_cases hdec : z ∈ decorations 2 c r
    · have hdist_z : dist (latticePoint 2 z) c = r := mem_sphere.mp (mem_decorations.mp hdec)
      have hsub : latticePoint 2 z - c' = (latticePoint 2 z - c) - s • v := by dsimp [c']; abel
      have hsq_gt : r' ^ 2 < dist (latticePoint 2 z) c' ^ 2 := by
        rw [dist_eq_norm, Real.sq_sqrt (by positivity), hsub, norm_sub_sq_real, norm_smul,
          hv, mul_one, Real.norm_of_nonneg hs_pos.le, ← dist_eq_norm, hdist_z, inner_smul_right]
        have hneg := hsemi z hdec
        nlinarith
      have hsq_lt : dist (latticePoint 2 z) c' ^ 2 < r' ^ 2 :=
        sq_lt_sq.mpr (by rw [abs_of_nonneg dist_nonneg, abs_of_pos hr'_pos]; exact hlt)
      linarith
    · have hne_r : dist (latticePoint 2 z) c ≠ r := fun heq ↦
        hdec (mem_decorations.mpr (mem_sphere.mpr heq))
      have hgt_r : r < dist (latticePoint 2 z) c := lt_of_le_of_ne hge (Ne.symm hne_r)
      have hcc' : dist c' c = s := by
        dsimp [c']; rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hv, mul_one,
          Real.norm_of_nonneg hs_pos.le]
      have htri : dist (latticePoint 2 z) c ≤ dist (latticePoint 2 z) c' + dist c' c :=
        dist_triangle _ _ _
      by_cases hz_box : z ∈ latticeBox 2 c (r + 2)
      · have hz_out : z ∈ OutSet := Finset.mem_filter.mpr ⟨hz_box, hgt_r⟩
        have hne : OutSet.Nonempty := ⟨z, hz_out⟩
        have hs_le_δ₂ : s ≤ δ₂ := min_le_right _ _
        have hδ₂_le : δ₂ ≤ (OutSet.inf' hne (fun w ↦ dist (latticePoint 2 w) c - r)) / 3 := by
          dsimp [δ₂]; simp only [hne, ↓reduceDIte]; exact min_le_right _ _
        have hinf_le : OutSet.inf' hne (fun w ↦ dist (latticePoint 2 w) c - r) ≤
            dist (latticePoint 2 z) c - r := Finset.inf'_le _ hz_out
        linarith
      · have hgt_r2 : r + 2 ≤ dist (latticePoint 2 z) c := by
          by_contra hlt2; push Not at hlt2
          exact hz_box (mem_latticeBox_iff.mpr (fun i ↦
            latticePoint_mem_ball_coord_bounds (mem_ball.mpr hlt2) i))
        linarith
  · intro hlt
    have hne : InSet.Nonempty := ⟨z, mem_interiorLatticePoints.mpr (mem_ball.mpr hlt)⟩
    have hs_le_δ₁ : s ≤ δ₁ := min_le_left _ _
    have hδ₁_le : δ₁ ≤ (InSet.inf' hne (fun w ↦ r - dist (latticePoint 2 w) c)) / 2 := by
      dsimp [δ₁]; simp only [hne, ↓reduceDIte]; exact min_le_right _ _
    have hinf_le : InSet.inf' hne (fun w ↦ r - dist (latticePoint 2 w) c) ≤
        r - dist (latticePoint 2 z) c :=
      Finset.inf'_le _ (mem_interiorLatticePoints.mpr (mem_ball.mpr hlt))
    have hcc' : dist c c' = s := by
      dsimp [c']; rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, hv, mul_one,
        Real.norm_of_nonneg hs_pos.le]
    have htri : dist (latticePoint 2 z) c' ≤ dist (latticePoint 2 z) c + dist c c' :=
      dist_triangle _ _ _
    linarith

/-- Trigonometric identity for the inner product of two chord vectors from a point on a circle
of radius `r`: for `qᵢ = r • (cos θᵢ, sin θᵢ)`,
`inner ℝ (q₂ - q₁) (q₃ - q₁) = 4 * r^2 * sin((θ₂ - θ₁)/2) * sin((θ₃ - θ₁)/2) * cos((θ₃ - θ₂)/2)`. -/
lemma inner_circle_chord_eq_sin_sin_cos (r θ₁ θ₂ θ₃ : ℝ) :
    let pt : ℝ → EuclideanSpace ℝ (Fin 2) := fun θ ↦ WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ]
    inner ℝ (pt θ₂ - pt θ₁) (pt θ₃ - pt θ₁) =
      4 * r ^ 2 * Real.sin ((θ₂ - θ₁) / 2) * Real.sin ((θ₃ - θ₁) / 2) *
        Real.cos ((θ₃ - θ₂) / 2) := by
  intro pt
  have hinner_pt : ∀ a b : ℝ, inner ℝ (pt a) (pt b) = r ^ 2 * Real.cos (a - b) := by
    intro a b
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp only [pt, Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial, Real.cos_sub]
    ring
  have hlhs : inner ℝ (pt θ₂ - pt θ₁) (pt θ₃ - pt θ₁) =
      r ^ 2 * (Real.cos (θ₂ - θ₃) - Real.cos (θ₂ - θ₁) - Real.cos (θ₃ - θ₁) + 1) := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hinner_pt θ₂ θ₃, hinner_pt θ₂ θ₁,
      hinner_pt θ₁ θ₃, hinner_pt θ₁ θ₁, sub_self, Real.cos_zero, Real.cos_sub θ₁ θ₃,
      Real.cos_sub θ₃ θ₁]
    ring
  rw [hlhs]
  have h1 : 2 * Real.sin ((θ₂ - θ₁) / 2) * Real.sin ((θ₃ - θ₁) / 2) =
      Real.cos ((θ₂ - θ₃) / 2) - Real.cos ((θ₂ + θ₃ - 2 * θ₁) / 2) := by
    have hs := Real.two_mul_sin_mul_sin ((θ₂ - θ₁) / 2) ((θ₃ - θ₁) / 2)
    have ha : (θ₂ - θ₁) / 2 - (θ₃ - θ₁) / 2 = (θ₂ - θ₃) / 2 := by ring
    have hb : (θ₂ - θ₁) / 2 + (θ₃ - θ₁) / 2 = (θ₂ + θ₃ - 2 * θ₁) / 2 := by ring
    rw [ha, hb] at hs
    exact hs
  have h2 : 2 * Real.cos ((θ₂ - θ₃) / 2) * Real.cos ((θ₃ - θ₂) / 2) =
      Real.cos (θ₂ - θ₃) + 1 := by
    have hc := Real.two_mul_cos_mul_cos ((θ₂ - θ₃) / 2) ((θ₃ - θ₂) / 2)
    have ha : (θ₂ - θ₃) / 2 - (θ₃ - θ₂) / 2 = θ₂ - θ₃ := by ring
    have hb : (θ₂ - θ₃) / 2 + (θ₃ - θ₂) / 2 = 0 := by ring
    rw [ha, hb, Real.cos_zero] at hc
    exact hc
  have h3 : 2 * Real.cos ((θ₂ + θ₃ - 2 * θ₁) / 2) * Real.cos ((θ₃ - θ₂) / 2) =
      Real.cos (θ₂ - θ₁) + Real.cos (θ₃ - θ₁) := by
    have hc := Real.two_mul_cos_mul_cos ((θ₂ + θ₃ - 2 * θ₁) / 2) ((θ₃ - θ₂) / 2)
    have ha : (θ₂ + θ₃ - 2 * θ₁) / 2 - (θ₃ - θ₂) / 2 = θ₂ - θ₁ := by ring
    have hb : (θ₂ + θ₃ - 2 * θ₁) / 2 + (θ₃ - θ₂) / 2 = θ₃ - θ₁ := by ring
    rw [ha, hb] at hc
    linarith
  calc r ^ 2 * (Real.cos (θ₂ - θ₃) - Real.cos (θ₂ - θ₁) - Real.cos (θ₃ - θ₁) + 1)
      = r ^ 2 * ((Real.cos (θ₂ - θ₃) + 1) - (Real.cos (θ₂ - θ₁) + Real.cos (θ₃ - θ₁))) := by ring
    _ = r ^ 2 * (2 * Real.cos ((θ₂ - θ₃) / 2) * Real.cos ((θ₃ - θ₂) / 2) -
          2 * Real.cos ((θ₂ + θ₃ - 2 * θ₁) / 2) * Real.cos ((θ₃ - θ₂) / 2)) := by rw [← h2, ← h3]
    _ = r ^ 2 * ((2 * Real.sin ((θ₂ - θ₁) / 2) * Real.sin ((θ₃ - θ₁) / 2)) *
          Real.cos ((θ₃ - θ₂) / 2)) * 2 := by rw [h1]; ring
    _ = 4 * r ^ 2 * Real.sin ((θ₂ - θ₁) / 2) * Real.sin ((θ₃ - θ₁) / 2) *
          Real.cos ((θ₃ - θ₂) / 2) := by ring

/-- If a circle `(c, r)` (`r > 0`) has at least `3` decorations and no three distinct decorations
form a non-obtuse triangle, then all decorations lie in an open semicircle. -/
lemma exists_open_semicircle_of_no_nonobtuse_triangle
    {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r)
    (hlat : 3 ≤ (decorations 2 c r).card)
    (hno : ∀ z₁ ∈ decorations 2 c r, ∀ z₂ ∈ decorations 2 c r, ∀ z₃ ∈ decorations 2 c r,
      z₁ ≠ z₂ → z₁ ≠ z₃ → z₂ ≠ z₃ →
      ¬ IsNonObtuseTriangle2 (latticePoint 2 z₁) (latticePoint 2 z₂) (latticePoint 2 z₃)) :
    ∃ v : EuclideanSpace ℝ (Fin 2), ‖v‖ = 1 ∧
      ∀ z ∈ decorations 2 c r, inner ℝ (latticePoint 2 z - c) v < 0 := by
  classical
  let D := decorations 2 c r
  let toC : (Fin 2 → ℤ) → ℂ := fun z ↦
    ⟨(latticePoint 2 z - c) 0, (latticePoint 2 z - c) 1⟩
  have hnorm_toC : ∀ z ∈ D, ‖toC z‖ = r := by
    intro z hz
    have hd : dist (latticePoint 2 z) c = r := mem_sphere.mp (mem_decorations.mp hz)
    rw [← hd, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [toC, Real.norm_eq_abs, sq_abs]; ring
  let θ : (Fin 2 → ℤ) → ℝ := fun z ↦ Complex.arg (toC z)
  have hpt_eq : ∀ z ∈ D,
      latticePoint 2 z - c = WithLp.toLp 2 ![r * Real.cos (θ z), r * Real.sin (θ z)] := by
    intro z hz
    have hre_im := Complex.norm_mul_exp_arg_mul_I (toC z)
    rw [hnorm_toC z hz, Complex.exp_mul_I] at hre_im
    ext i; fin_cases i
    · have h0 := congr_arg Complex.re hre_im
      simpa [toC, θ, Complex.cos_ofReal_re] using h0.symm
    · have h1 := congr_arg Complex.im hre_im
      simpa [toC, θ, Complex.sin_ofReal_re] using h1.symm
  have hθ_inj : Set.InjOn θ D := by
    intro z₁ hz₁ z₂ hz₂ heq
    have hsub : latticePoint 2 z₁ - c = latticePoint 2 z₂ - c := by
      rw [hpt_eq z₁ hz₁, hpt_eq z₂ hz₂, heq]
    exact latticePoint_injective 2 (sub_left_injective hsub)
  let Ang : Finset ℝ := D.image θ
  have hAng_card : 3 ≤ Ang.card := by
    rw [Finset.card_image_of_injOn hθ_inj]; exact hlat
  let m := Ang.card
  have hlen : (Ang.sort (· ≤ ·)).length = m := Ang.length_sort (· ≤ ·)
  let a : ℕ → ℝ := fun i ↦
    if h : i < (Ang.sort (· ≤ ·)).length then (Ang.sort (· ≤ ·))[i] else 0
  have ha_sorted : StrictMonoOn a (Set.Iio m) := by
    have hsort := Ang.pairwise_sort (· ≤ ·)
    rw [List.pairwise_iff_getElem] at hsort
    intro i hi j hj hij
    simp only [Set.mem_Iio] at hi hj
    have hi' : i < (Ang.sort (· ≤ ·)).length := hlen ▸ hi
    have hj' : j < (Ang.sort (· ≤ ·)).length := hlen ▸ hj
    have hle : (Ang.sort (· ≤ ·))[i] ≤ (Ang.sort (· ≤ ·))[j] := hsort i j hi' hj' hij
    have hne : (Ang.sort (· ≤ ·))[i] ≠ (Ang.sort (· ≤ ·))[j] := by
      intro heq
      have hnodup := Ang.sort_nodup (· ≤ ·)
      rw [List.nodup_iff_injective_getElem] at hnodup
      exact hij.ne (Fin.ext_iff.mp (@hnodup ⟨i, hi'⟩ ⟨j, hj'⟩ heq))
    simp only [a, hi', hj', ↓reduceDIte]
    exact lt_of_le_of_ne hle hne
  have ha_mem : ∀ i < m, a i ∈ Ang := by
    intro i hi
    have hi' : i < (Ang.sort (· ≤ ·)).length := hlen ▸ hi
    simp only [a, hi', ↓reduceDIte]
    exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi')
  have hmem_a : ∀ x ∈ Ang, ∃ i < m, a i = x := by
    intro x hx
    have hx' : x ∈ Ang.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hx
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hx'
    refine ⟨i, hlen ▸ hi, ?_⟩
    simp only [a, hi, ↓reduceDIte]
    exact hget
  have ha_range : ∀ i < m, -Real.pi < a i ∧ a i ≤ Real.pi := by
    intro i hi
    rcases Finset.mem_image.mp (ha_mem i hi) with ⟨z, _, hz_eq⟩
    rw [← hz_eq]
    exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  let a_ext : ℕ → ℝ := fun i ↦ if i < m then a i else a 0 + 2 * Real.pi
  have ha_ext_lt : ∀ i < m, a_ext i = a i := fun i hi ↦ by simp [a_ext, hi]
  have ha_ext_end : a_ext m = a 0 + 2 * Real.pi := by simp [a_ext]
  have hm1_succ : m - 1 + 1 = m := by omega
  let zOf : ℕ → (Fin 2 → ℤ) := fun i ↦ Classical.choose (Finset.mem_image.mp (ha_mem (i % m)
    (Nat.mod_lt _ (by omega))))
  have hzOf_spec : ∀ i < m, zOf i ∈ D ∧ θ (zOf i) = a i := by
    intro i hi
    have hmod : i % m = i := Nat.mod_eq_of_lt hi
    simpa [zOf, hmod] using Classical.choose_spec (Finset.mem_image.mp (ha_mem i hi))
  have not_antipodal : ∀ i j l : ℕ, i < m → j < m → l < m →
      i ≠ j → i ≠ l → j ≠ l →
      latticePoint 2 (zOf j) - c = -(latticePoint 2 (zOf i) - c) → False := by
    intro i j l hi hj hl hij hil hjl hanti
    have hzi := hzOf_spec i hi
    have hzj := hzOf_spec j hj
    have hzl := hzOf_spec l hl
    have h12 : zOf i ≠ zOf j := fun h ↦ hij (by
      have := congr_arg θ h; rw [hzi.2, hzj.2] at this
      rcases lt_or_gt_of_ne hij with hlt' | hgt'
      · exact absurd this (ha_sorted hi hj hlt').ne
      · exact absurd this.symm (ha_sorted hj hi hgt').ne)
    have h13 : zOf i ≠ zOf l := fun h ↦ hil (by
      have := congr_arg θ h; rw [hzi.2, hzl.2] at this
      rcases lt_or_gt_of_ne hil with hlt' | hgt'
      · exact absurd this (ha_sorted hi hl hlt').ne
      · exact absurd this.symm (ha_sorted hl hi hgt').ne)
    have h23 : zOf j ≠ zOf l := fun h ↦ hjl (by
      have := congr_arg θ h; rw [hzj.2, hzl.2] at this
      rcases lt_or_gt_of_ne hjl with hlt' | hgt'
      · exact absurd this (ha_sorted hj hl hlt').ne
      · exact absurd this.symm (ha_sorted hl hj hgt').ne)
    apply hno (zOf i) hzi.1 (zOf j) hzj.1 (zOf l) hzl.1 h12 h13 h23
    let q₁ := latticePoint 2 (zOf i) - c
    let q₃ := latticePoint 2 (zOf l) - c
    have hq₁_sq : inner ℝ q₁ q₁ = r ^ 2 := by
      rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, mem_sphere.mp (mem_decorations.mp hzi.1)]
    have hq₃_sq : inner ℝ q₃ q₃ = r ^ 2 := by
      rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, mem_sphere.mp (mem_decorations.mp hzl.1)]
    have hcs : |inner ℝ q₁ q₃| ≤ r ^ 2 := by
      calc |inner ℝ q₁ q₃| ≤ ‖q₁‖ * ‖q₃‖ := abs_real_inner_le_norm q₁ q₃
        _ = r * r := by
            rw [← dist_eq_norm, ← dist_eq_norm,
              mem_sphere.mp (mem_decorations.mp hzi.1),
              mem_sphere.mp (mem_decorations.mp hzl.1)]
        _ = r ^ 2 := by ring
    have he1 : latticePoint 2 (zOf j) - latticePoint 2 (zOf i) = (-2 : ℝ) • q₁ := by
      have : latticePoint 2 (zOf j) - latticePoint 2 (zOf i) =
          (latticePoint 2 (zOf j) - c) - (latticePoint 2 (zOf i) - c) := by abel
      rw [this, hanti]; dsimp [q₁]; module
    have he2 : latticePoint 2 (zOf l) - latticePoint 2 (zOf i) = q₃ - q₁ := by
      dsimp [q₁, q₃]; abel
    have he3 : latticePoint 2 (zOf i) - latticePoint 2 (zOf j) = (2 : ℝ) • q₁ := by
      have : latticePoint 2 (zOf i) - latticePoint 2 (zOf j) =
          (latticePoint 2 (zOf i) - c) - (latticePoint 2 (zOf j) - c) := by abel
      rw [this, hanti]; dsimp [q₁]; module
    have he4 : latticePoint 2 (zOf l) - latticePoint 2 (zOf j) = q₃ + q₁ := by
      have : latticePoint 2 (zOf l) - latticePoint 2 (zOf j) =
          (latticePoint 2 (zOf l) - c) - (latticePoint 2 (zOf j) - c) := by abel
      rw [this, hanti]; dsimp [q₁, q₃]; module
    have he5 : latticePoint 2 (zOf i) - latticePoint 2 (zOf l) = q₁ - q₃ := by
      dsimp [q₁, q₃]; abel
    have he6 : latticePoint 2 (zOf j) - latticePoint 2 (zOf l) = -q₁ - q₃ := by
      have : latticePoint 2 (zOf j) - latticePoint 2 (zOf l) =
          (latticePoint 2 (zOf j) - c) - (latticePoint 2 (zOf l) - c) := by abel
      rw [this, hanti]
    refine ⟨?_, ?_, ?_⟩
    · rw [he1, he2, inner_smul_left, inner_sub_right, hq₁_sq]
      simp only [conj_trivial]
      nlinarith [(abs_le.mp hcs).2]
    · rw [he3, he4, inner_smul_left, inner_add_right, hq₁_sq]
      simp only [conj_trivial]
      nlinarith [(abs_le.mp hcs).1]
    · have h56 : ∀ x₁ x₃ : EuclideanSpace ℝ (Fin 2),
          inner ℝ (x₁ - x₃) (-x₁ - x₃) = -(inner ℝ x₁ x₁) + inner ℝ x₃ x₃ := by
        intro x₁ x₃
        rw [inner_sub_left, inner_sub_right, inner_sub_right,
          inner_neg_right, inner_neg_right, real_inner_comm x₃ x₁]
        ring
      rw [he5, he6, h56 q₁ q₃, hq₁_sq, hq₃_sq]
      linarith
  have hacute_of_gaps : ∀ (i j l : ℕ), i < m → j < m → l < m →
      a i < a j → a j < a l →
      a j - a i < Real.pi → a l - a j < Real.pi → a i + 2 * Real.pi - a l < Real.pi → False := by
    intro i j l hi hj hl hij hjl hg1 hg2 hg3
    have hzi := hzOf_spec i hi
    have hzj := hzOf_spec j hj
    have hzl := hzOf_spec l hl
    have h12 : zOf i ≠ zOf j := fun h ↦ hij.ne (by rw [← hzi.2, ← hzj.2, h])
    have h13 : zOf i ≠ zOf l := fun h ↦ (lt_trans hij hjl).ne (by rw [← hzi.2, ← hzl.2, h])
    have h23 : zOf j ≠ zOf l := fun h ↦ hjl.ne (by rw [← hzj.2, ← hzl.2, h])
    apply hno (zOf i) hzi.1 (zOf j) hzj.1 (zOf l) hzl.1 h12 h13 h23
    have hsub_eq : ∀ u w : Fin 2 → ℤ,
        latticePoint 2 u - latticePoint 2 w = (latticePoint 2 u - c) - (latticePoint 2 w - c) := by
      intro u w; abel
    have hpos_angle : ∀ α β γ : ℝ, 0 < β - α → β - α < Real.pi →
        0 < γ - β → γ - β < Real.pi → 0 < α + 2 * Real.pi - γ → α + 2 * Real.pi - γ < Real.pi →
        0 < 4 * r ^ 2 * Real.sin ((β - α) / 2) * Real.sin ((γ - α) / 2) *
          Real.cos ((γ - β) / 2) := by
      intro α β γ hba1 hba2 hcb1 hcb2 hac1 hac2
      have hs1 : 0 < Real.sin ((β - α) / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hs2 : 0 < Real.sin ((γ - α) / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hc3 : 0 < Real.cos ((γ - β) / 2) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      positivity
    refine ⟨?_, ?_, ?_⟩
    · rw [hsub_eq, hsub_eq, hpt_eq _ hzi.1, hpt_eq _ hzj.1, hpt_eq _ hzl.1, hzi.2, hzj.2, hzl.2,
        inner_circle_chord_eq_sin_sin_cos]
      exact (hpos_angle (a i) (a j) (a l) (sub_pos.mpr hij) hg1 (sub_pos.mpr hjl) hg2
        (by linarith) hg3).le
    · rw [hsub_eq, hsub_eq, hpt_eq _ hzi.1, hpt_eq _ hzj.1, hpt_eq _ hzl.1, hzi.2, hzj.2, hzl.2,
        inner_circle_chord_eq_sin_sin_cos]
      have hsin_per : Real.sin (((a i + 2 * Real.pi) - a j) / 2) =
          Real.sin (((a i - a j) / 2) + Real.pi) := by ring_nf
      have hcos_per : Real.cos (((a i + 2 * Real.pi) - a l) / 2) =
          Real.cos (((a i - a l) / 2) + Real.pi) := by ring_nf
      have hcos_symm : Real.cos ((a i - a l) / 2) = Real.cos ((a l - a i) / 2) := by
        rw [← Real.cos_neg]; congr 1; ring
      have hpos := hpos_angle (a j) (a l) (a i + 2 * Real.pi) (sub_pos.mpr hjl) hg2
        (by linarith) hg3 (by linarith) (by linarith)
      rw [hsin_per, hcos_per, Real.sin_add_pi, Real.cos_add_pi, hcos_symm] at hpos
      have hmul : 4 * r ^ 2 * Real.sin ((a l - a j) / 2) * -Real.sin ((a i - a j) / 2) *
          -Real.cos ((a l - a i) / 2) =
          4 * r ^ 2 * Real.sin ((a i - a j) / 2) * Real.sin ((a l - a j) / 2) *
            Real.cos ((a l - a i) / 2) := by ring
      linarith
    · rw [hsub_eq, hsub_eq, hpt_eq _ hzi.1, hpt_eq _ hzj.1, hpt_eq _ hzl.1, hzi.2, hzj.2, hzl.2,
        inner_circle_chord_eq_sin_sin_cos]
      have hsin1 : Real.sin (((a i + 2 * Real.pi) - a l) / 2) =
          Real.sin (((a i - a l) / 2) + Real.pi) := by ring_nf
      have hsin2 : Real.sin (((a j + 2 * Real.pi) - a l) / 2) =
          Real.sin (((a j - a l) / 2) + Real.pi) := by ring_nf
      have hcos3 : Real.cos (((a j + 2 * Real.pi) - (a i + 2 * Real.pi)) / 2) =
          Real.cos ((a j - a i) / 2) := by ring_nf
      have hpos := hpos_angle (a l) (a i + 2 * Real.pi) (a j + 2 * Real.pi)
        (by linarith) hg3 (by linarith) (by linarith) (by linarith) (by linarith)
      rw [hsin1, hsin2, hcos3, Real.sin_add_pi, Real.sin_add_pi] at hpos
      have hmul : 4 * r ^ 2 * -Real.sin ((a i - a l) / 2) * -Real.sin ((a j - a l) / 2) *
          Real.cos ((a j - a i) / 2) =
          4 * r ^ 2 * Real.sin ((a i - a l) / 2) * Real.sin ((a j - a l) / 2) *
            Real.cos ((a j - a i) / 2) := by ring
      linarith
  have hex_gap : ∃ i < m, Real.pi ≤ a_ext (i + 1) - a_ext i := by
    by_contra hall_lt
    push Not at hall_lt
    have hlast_gap : a 0 + 2 * Real.pi - a (m - 1) < Real.pi := by
      have h := hall_lt (m - 1) (by omega)
      rw [hm1_succ, ha_ext_end, ha_ext_lt (m - 1) (by omega)] at h
      exact h
    have h0_lt : a 0 < 0 := by
      have hm1_lt : a (m - 1) ≤ Real.pi := (ha_range (m - 1) (by omega)).2
      linarith
    have h0_pi_mem : a 0 + Real.pi ∈ Set.Ioo (a 0) (a (m - 1)) :=
      ⟨by linarith [Real.pi_pos], by linarith⟩
    let J := (Finset.range m).filter (fun j ↦ a j ≤ a 0 + Real.pi)
    have hJ_ne : J.Nonempty := ⟨0, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), by linarith [Real.pi_pos]⟩⟩
    let j := J.max' hJ_ne
    have hj_mem := Finset.max'_mem J hJ_ne
    have hj_lt_m : j < m := Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1
    have hj_le : a j ≤ a 0 + Real.pi := (Finset.mem_filter.mp hj_mem).2
    have hj_lt_m1 : j < m - 1 := by
      by_contra hge
      have heq : j = m - 1 := by omega
      rw [heq] at hj_le
      linarith [h0_pi_mem.2]
    have hj1_gt : a 0 + Real.pi < a (j + 1) := by
      by_contra hle
      push Not at hle
      have hle_j := Finset.le_max' J (j + 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩)
      omega
    have hj_pos : 1 ≤ j := by
      by_contra h0
      have heq : j = 0 := by omega
      have hg0 := hall_lt 0 (by omega)
      rw [ha_ext_lt 1 (by omega), ha_ext_lt 0 (by omega)] at hg0
      rw [heq] at hj1_gt
      linarith [Real.pi_pos]
    have hj_ne_pi : a j ≠ a 0 + Real.pi := by
      intro heq
      have hzi := hzOf_spec 0 (by omega)
      have hzj := hzOf_spec j hj_lt_m
      have hanti : latticePoint 2 (zOf j) - c = -(latticePoint 2 (zOf 0) - c) := by
        rw [hpt_eq _ hzj.1, hpt_eq _ hzi.1, hzj.2, hzi.2, heq]
        ext idx; fin_cases idx
        · simp [Real.cos_add_pi]
        · simp [Real.sin_add_pi]
      exact not_antipodal 0 j (j + 1) (by omega) hj_lt_m (by omega) (by omega) (by omega) (by omega)
        hanti
    have ha0_lt_aj : a 0 < a j := ha_sorted (show 0 < m by omega) hj_lt_m (by omega)
    have haj_lt_aj1 : a j < a (j + 1) := ha_sorted hj_lt_m (show j + 1 < m by omega) (by omega)
    have hgap_j : a (j + 1) - a j < Real.pi := by
      have h := hall_lt j hj_lt_m
      rw [ha_ext_lt (j + 1) (by omega), ha_ext_lt j hj_lt_m] at h
      exact h
    have hgap_last : a 0 + 2 * Real.pi - a (j + 1) < Real.pi := by
      have hjm1 : a (j + 1) ≤ a (m - 1) := by
        rcases eq_or_lt_of_le (show j + 1 ≤ m - 1 by omega) with heq' | hlt'
        · rw [heq']
        · exact (ha_sorted (show j + 1 < m by omega) (show m - 1 < m by omega) hlt').le
      linarith
    exact hacute_of_gaps 0 j (j + 1) (by omega) hj_lt_m (by omega) ha0_lt_aj haj_lt_aj1
      (by linarith [lt_of_le_of_ne hj_le hj_ne_pi]) hgap_j hgap_last
  obtain ⟨i₀, hi₀, hgap_ge⟩ := hex_gap
  have hgap_gt : Real.pi < a_ext (i₀ + 1) - a_ext i₀ := by
    refine lt_of_le_of_ne hgap_ge (fun heq ↦ ?_)
    let j₁ := (i₀ + 1) % m
    have hj₁_lt : j₁ < m := Nat.mod_lt _ (by omega)
    have ha_j₁ : a_ext (i₀ + 1) = a j₁ ∨ a_ext (i₀ + 1) = a j₁ + 2 * Real.pi := by
      dsimp [a_ext, j₁]
      split_ifs with hlt
      · left; rw [Nat.mod_eq_of_lt hlt]
      · right; have : i₀ + 1 = m := by omega
        rw [this, Nat.mod_self]
    let l₀ := if i₀ = 0 ∧ j₁ = 1 then 2
      else if i₀ = 0 ∨ j₁ = 0 then (if i₀ = 1 ∨ j₁ = 1 then 2 else 1) else 0
    have hl₀_lt : l₀ < m := by dsimp [l₀]; split_ifs <;> omega
    have hl₀_ne_i₀ : l₀ ≠ i₀ := by dsimp [l₀]; split_ifs <;> omega
    have hl₀_ne_j₁ : l₀ ≠ j₁ := by dsimp [l₀]; split_ifs <;> omega
    have hi₀_ne_j₁ : i₀ ≠ j₁ := by
      dsimp [j₁]; by_cases hlt : i₀ + 1 < m
      · rw [Nat.mod_eq_of_lt hlt]; omega
      · have : i₀ + 1 = m := by omega
        rw [this, Nat.mod_self]; omega
    have hzi := hzOf_spec i₀ hi₀
    have hzj := hzOf_spec j₁ hj₁_lt
    have hanti : latticePoint 2 (zOf j₁) - c = -(latticePoint 2 (zOf i₀) - c) := by
      rw [hpt_eq _ hzj.1, hpt_eq _ hzi.1, hzj.2, hzi.2]
      rw [ha_ext_lt i₀ hi₀] at heq
      rcases ha_j₁ with hj₁_eq | hj₁_eq
      · have hdiff : a j₁ = a i₀ + Real.pi := by linarith
        ext idx; fin_cases idx
        · simp [hdiff, Real.cos_add_pi]
        · simp [hdiff, Real.sin_add_pi]
      · have hdiff : a j₁ = a i₀ - Real.pi := by linarith
        ext idx; fin_cases idx
        · simp [hdiff, Real.cos_sub_pi]
        · simp [hdiff, Real.sin_sub_pi]
    exact not_antipodal i₀ j₁ l₀ hi₀ hj₁_lt hl₀_lt hi₀_ne_j₁ hl₀_ne_i₀.symm hl₀_ne_j₁.symm hanti
  let φ : ℝ := (a_ext i₀ + a_ext (i₀ + 1)) / 2
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.cos φ, Real.sin φ]
  refine ⟨v, ?_, ?_⟩
  · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    linarith [Real.cos_sq_add_sin_sq φ]
  · intro z hz
    have hθz_mem : θ z ∈ Ang := Finset.mem_image_of_mem θ hz
    obtain ⟨j, hj_lt, hj_eq⟩ := hmem_a (θ z) hθz_mem
    have hpz := hpt_eq z hz
    rw [← hj_eq] at hpz
    rw [hpz]
    have hinner : inner ℝ (WithLp.toLp 2 ![r * Real.cos (a j), r * Real.sin (a j)]) v =
        r * Real.cos (a j - φ) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial, Real.cos_sub]
      ring
    rw [hinner]
    refine mul_neg_of_pos_of_neg hr ?_
    rw [ha_ext_lt i₀ hi₀] at hgap_gt
    dsimp [φ]; rw [ha_ext_lt i₀ hi₀]
    by_cases hlt_m : i₀ + 1 < m
    · rw [ha_ext_lt (i₀ + 1) hlt_m] at hgap_gt ⊢
      have hj_cases : j ≤ i₀ ∨ i₀ + 1 ≤ j := by omega
      rcases hj_cases with hle_i₀ | hge_i₁
      · have hj_le_i₀ : a j ≤ a i₀ := by
          rcases eq_or_lt_of_le hle_i₀ with rfl | hlt
          · exact le_rfl
          · exact (ha_sorted hj_lt hi₀ hlt).le
        have hlo : -3 * Real.pi / 2 < a j - (a i₀ + a (i₀ + 1)) / 2 := by
          have ha_lo := (ha_range j hj_lt).1
          have ha_hi := (ha_range (i₀ + 1) hlt_m).2
          linarith
        have hhi : a j - (a i₀ + a (i₀ + 1)) / 2 < -Real.pi / 2 := by linarith
        have hcos_pos : 0 < Real.cos (a j - (a i₀ + a (i₀ + 1)) / 2 + Real.pi) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
        rw [← neg_neg (Real.cos (a j - (a i₀ + a (i₀ + 1)) / 2)), ← Real.cos_add_pi]
        linarith
      · have hj_ge_i₁ : a (i₀ + 1) ≤ a j := by
          rcases eq_or_lt_of_le hge_i₁ with rfl | hlt
          · exact le_rfl
          · exact (ha_sorted hlt_m hj_lt hlt).le
        have hlo : Real.pi / 2 < a j - (a i₀ + a (i₀ + 1)) / 2 := by linarith
        have hhi : a j - (a i₀ + a (i₀ + 1)) / 2 < 3 * Real.pi / 2 := by
          have ha_lo := (ha_range i₀ hi₀).1
          have ha_hi := (ha_range j hj_lt).2
          linarith
        have hcos_pos : 0 < Real.cos (a j - (a i₀ + a (i₀ + 1)) / 2 - Real.pi) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
        rw [← neg_neg (Real.cos (a j - (a i₀ + a (i₀ + 1)) / 2)), ← Real.cos_sub_pi]
        linarith
    · have hi₀_eq : i₀ = m - 1 := by omega
      have hsucc_eq : i₀ + 1 = m := by omega
      rw [hsucc_eq, ha_ext_end] at hgap_gt ⊢
      have ha0_le_aj : a 0 ≤ a j := by
        rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hlt
        · exact le_rfl
        · exact (ha_sorted (show 0 < m by omega) hj_lt hlt).le
      have haj_le_ai₀ : a j ≤ a i₀ := by
        rcases eq_or_lt_of_le (show j ≤ i₀ by omega) with rfl | hlt
        · exact le_rfl
        · exact (ha_sorted hj_lt hi₀ hlt).le
      have hlo : -3 * Real.pi / 2 < a j - (a i₀ + (a 0 + 2 * Real.pi)) / 2 := by linarith
      have hhi : a j - (a i₀ + (a 0 + 2 * Real.pi)) / 2 < -Real.pi / 2 := by linarith
      have hcos_pos : 0 < Real.cos (a j - (a i₀ + (a 0 + 2 * Real.pi)) / 2 + Real.pi) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      rw [← neg_neg (Real.cos (a j - (a i₀ + (a 0 + 2 * Real.pi)) / 2)), ← Real.cos_add_pi]
      linarith

/-- Planar Theorem: if no three distinct decorations of any largest
lattice `n`-circle form a non-obtuse triangle, then `n` must be a non-MAC number. -/
theorem not_isMAC_of_no_nonobtuse_decoration_triangle {n : ℕ}
    (hno : ∀ c : EuclideanSpace ℝ (Fin 2),
      IsNEnclosing 2 n c (maxLatticeRadius 2 n) → IsLatticeSphere 2 c (maxLatticeRadius 2 n) →
      ∀ z₁ ∈ decorations 2 c (maxLatticeRadius 2 n),
      ∀ z₂ ∈ decorations 2 c (maxLatticeRadius 2 n),
      ∀ z₃ ∈ decorations 2 c (maxLatticeRadius 2 n),
      z₁ ≠ z₂ → z₁ ≠ z₃ → z₂ ≠ z₃ →
      ¬ IsNonObtuseTriangle2 (latticePoint 2 z₁) (latticePoint 2 z₂) (latticePoint 2 z₃)) :
    ¬ IsMAC n := by
  rintro ⟨c, hc⟩
  have hmax : maxLatticeRadius 2 n = lubor 2 n :=
    (isMAC_iff_maxLatticeRadius_eq_lubor n).mp ⟨c, hc⟩
  have hlat : IsLatticeSphere 2 c (lubor 2 n) := isLatticeCircle_of_isMAC hc
  have hno_c : ∀ z₁ ∈ decorations 2 c (lubor 2 n),
      ∀ z₂ ∈ decorations 2 c (lubor 2 n),
      ∀ z₃ ∈ decorations 2 c (lubor 2 n),
      z₁ ≠ z₂ → z₁ ≠ z₃ → z₂ ≠ z₃ →
      ¬ IsNonObtuseTriangle2 (latticePoint 2 z₁) (latticePoint 2 z₂) (latticePoint 2 z₃) := by
    intro z₁ hz₁ z₂ hz₂ z₃ hz₃ h12 h13 h23
    exact hno c (hmax ▸ hc) (hmax ▸ hlat) z₁ (hmax ▸ hz₁) z₂ (hmax ▸ hz₂) z₃ (hmax ▸ hz₃)
      h12 h13 h23
  obtain ⟨v, hv_norm, hsemi⟩ :=
    exists_open_semicircle_of_no_nonobtuse_triangle hc.1 hlat.2 hno_c
  obtain ⟨c', r', hr'_gt, hsame⟩ :=
    exists_perturbed_larger_circle_of_open_semicircle hc.1 hv_norm hsemi
  have hr'_mem : r' ∈ enclosingRadii 2 n :=
    ⟨c', lt_trans hc.1 hr'_gt, hsame.symm ▸ hc.2⟩
  have hr'_le : r' ≤ lubor 2 n := le_csSup (enclosingRadii_bddAbove le_rfl) hr'_mem
  linarith

end Papers.arxiv_2609_16081
