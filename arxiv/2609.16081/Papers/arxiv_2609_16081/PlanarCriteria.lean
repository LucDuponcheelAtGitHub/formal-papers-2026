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

public import Papers.arxiv_2609_16081.Defs
public import Papers.arxiv_2609_16081.VolumeBounds
public import Papers.arxiv_2609_16081.Perturbation
public import Papers.arxiv_2609_16081.MainTheorems

/-!
# Planar Fundamental Triangle Reduction and Base Case $n = 1$

This module formalizes Section 3.1 (Lemma 5) and the base case $n = 1$ of
Jianqiang Zhao, *"Largest Circle Enclosing Exactly $n$ Interior Lattice Points. II"*
(`arXiv:2609.16081v1`):

- **Equivalence relation on spheres** (`latticeEquivSphere_refl`, `latticeEquivSphere_trans`):
  reflexivity and transitivity of lattice-isometry equivalence of spheres.
- **Fundamental triangle reduction** (`existsUnique_latticeEquivCircle_mem_fundamentalTriangle`,
  Lemma 5): every planar circle is lattice-equivalent to a unique circle
  whose center lies in the fundamental triangle $\Delta = \{(x, y) \mid 0 \le y \le x \le 1/2\}$.
- **Base case $n = 1$** (`isMAC_one`): $1$ is a MAC number with $R_1 = 1$, realized at $(0, 0)$.

## Main declarations

- `latticeEquivSphere_refl`, `latticeEquivSphere_trans`
- `existsUnique_latticeEquivCircle_mem_fundamentalTriangle`
- `isMAC_one`

## Source correspondence

- `arxiv2.tex` (`arXiv:2609.16081v1`), Section 3.1, Lemma 5.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_16081

open Metric

/-! ### 1. Fundamental triangle and lattice equivalence (Lemma 5) -/

/-- Reflexivity of `LatticeEquivSphere`. -/
lemma latticeEquivSphere_refl (d : ℕ) (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    LatticeEquivSphere d c r c r :=
  ⟨rfl, IsometryEquiv.refl _, rfl, rfl⟩

/-- Transitivity of `LatticeEquivSphere`. -/
lemma latticeEquivSphere_trans {d : ℕ} {c₁ c₂ c₃ : EuclideanSpace ℝ (Fin d)} {r₁ r₂ r₃ : ℝ}
    (h12 : LatticeEquivSphere d c₁ r₁ c₂ r₂) (h23 : LatticeEquivSphere d c₂ r₂ c₃ r₃) :
    LatticeEquivSphere d c₁ r₁ c₃ r₃ := by
  rcases h12 with ⟨hr12, T₁, hT₁, hc12⟩
  rcases h23 with ⟨hr23, T₂, hT₂, hc23⟩
  refine ⟨hr12.trans hr23, T₁.trans T₂, ?_, ?_⟩
  · rw [IsLatticeIsometry_def] at hT₁ hT₂ ⊢
    have hcomp : ((T₁.trans T₂) ∘ latticePoint d) = T₂ ∘ (T₁ ∘ latticePoint d) := rfl
    rw [hcomp, Set.range_comp, hT₁, ← Set.range_comp, hT₂]
  · simp [hc12, hc23]

/-- Lattice translation by `-z` (`z : Fin 2 → ℤ`) as an `IsometryEquiv`. -/
private noncomputable def latticeTranslate2Equiv (z : Fin 2 → ℤ) :
    EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2) :=
  IsometryEquiv.vaddConst (-latticePoint 2 z)

private lemma isLatticeIsometry_latticeTranslate2Equiv (z : Fin 2 → ℤ) :
    IsLatticeIsometry 2 (latticeTranslate2Equiv z) := by
  rw [IsLatticeIsometry_def]
  dsimp [latticeTranslate2Equiv]
  ext p
  simp only [Set.mem_range, Function.comp_apply, IsometryEquiv.vaddConst_apply, vadd_eq_add]
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨w - z, ?_⟩
    ext i; fin_cases i <;> simp [latticePoint_apply] <;> ring
  · rintro ⟨w, rfl⟩
    refine ⟨w + z, ?_⟩
    ext i; fin_cases i <;> simp [latticePoint_apply]

/-- Reflection across the vertical line `x = 1/2`: `(x, y) ↦ (1 - x, y)`. -/
private def reflectXFun (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 - p 0, p 1]

private lemma reflectXFun_involutive (p : EuclideanSpace ℝ (Fin 2)) :
    reflectXFun (reflectXFun p) = p := by
  ext i; fin_cases i <;> simp [reflectXFun]

private lemma isometry_reflectXFun : Isometry reflectXFun := by
  rw [isometry_iff_dist_eq]
  intro p q
  rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, reflectXFun, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs]
  ring

/-- Reflection `(x, y) ↦ (1 - x, y)` as an `IsometryEquiv`. -/
private def latticeReflectXEquiv : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2) where
  toFun := reflectXFun
  invFun := reflectXFun
  left_inv := reflectXFun_involutive
  right_inv := reflectXFun_involutive
  isometry_toFun := isometry_reflectXFun

private lemma isLatticeIsometry_latticeReflectXEquiv :
    IsLatticeIsometry 2 latticeReflectXEquiv := by
  rw [IsLatticeIsometry_def]
  ext p
  simp only [Set.mem_range, Function.comp_apply]
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨![1 - w 0, w 1], ?_⟩
    ext i; fin_cases i <;> simp [latticeReflectXEquiv, reflectXFun, latticePoint_apply]
  · rintro ⟨w, rfl⟩
    refine ⟨![1 - w 0, w 1], ?_⟩
    ext i; fin_cases i <;> simp [latticeReflectXEquiv, reflectXFun, latticePoint_apply]

/-- Reflection across the horizontal line `y = 1/2`: `(x, y) ↦ (x, 1 - y)`. -/
private def reflectYFun (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![p 0, 1 - p 1]

private lemma reflectYFun_involutive (p : EuclideanSpace ℝ (Fin 2)) :
    reflectYFun (reflectYFun p) = p := by
  ext i; fin_cases i <;> simp [reflectYFun]

private lemma isometry_reflectYFun : Isometry reflectYFun := by
  rw [isometry_iff_dist_eq]
  intro p q
  rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, reflectYFun, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs]
  ring

/-- Reflection `(x, y) ↦ (x, 1 - y)` as an `IsometryEquiv`. -/
private def latticeReflectYEquiv : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2) where
  toFun := reflectYFun
  invFun := reflectYFun
  left_inv := reflectYFun_involutive
  right_inv := reflectYFun_involutive
  isometry_toFun := isometry_reflectYFun

private lemma isLatticeIsometry_latticeReflectYEquiv :
    IsLatticeIsometry 2 latticeReflectYEquiv := by
  rw [IsLatticeIsometry_def]
  ext p
  simp only [Set.mem_range, Function.comp_apply]
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨![w 0, 1 - w 1], ?_⟩
    ext i; fin_cases i <;> simp [latticeReflectYEquiv, reflectYFun, latticePoint_apply]
  · rintro ⟨w, rfl⟩
    refine ⟨![w 0, 1 - w 1], ?_⟩
    ext i; fin_cases i <;> simp [latticeReflectYEquiv, reflectYFun, latticePoint_apply]

/-- Diagonal reflection `(x, y) ↦ (y, x)` across the line `y = x`. -/
private def swapXYFun (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![p 1, p 0]

private lemma swapXYFun_involutive (p : EuclideanSpace ℝ (Fin 2)) :
    swapXYFun (swapXYFun p) = p := by
  ext i; fin_cases i <;> simp [swapXYFun]

private lemma isometry_swapXYFun : Isometry swapXYFun := by
  rw [isometry_iff_dist_eq]
  intro p q
  rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, swapXYFun, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs]
  ring

/-- Diagonal reflection `(x, y) ↦ (y, x)` as an `IsometryEquiv`. -/
private def latticeSwapXYEquiv : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2) where
  toFun := swapXYFun
  invFun := swapXYFun
  left_inv := swapXYFun_involutive
  right_inv := swapXYFun_involutive
  isometry_toFun := isometry_swapXYFun

private lemma isLatticeIsometry_latticeSwapXYEquiv :
    IsLatticeIsometry 2 latticeSwapXYEquiv := by
  rw [IsLatticeIsometry_def]
  ext p
  simp only [Set.mem_range, Function.comp_apply]
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨![w 1, w 0], ?_⟩
    ext i; fin_cases i <;> simp [latticeSwapXYEquiv, swapXYFun, latticePoint_apply]
  · rintro ⟨w, rfl⟩
    refine ⟨![w 1, w 0], ?_⟩
    ext i; fin_cases i <;> simp [latticeSwapXYEquiv, swapXYFun, latticePoint_apply]

/-- Any isometry `T : ℝ^2 ≃ᵢ ℝ^2` is affine:
`T x = T 0 + (x 0) • (T e₁ - T 0) + (x 1) • (T e₂ - T 0)`. -/
lemma isometryEquiv_two_affine (T : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    T x = T 0 + x 0 • (T e₁ - T 0) + x 1 • (T e₂ - T 0) := by
  intro e₁ e₂
  let L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦ T y - T 0
  have hL_norm : ∀ y, ‖L y‖ = ‖y‖ := fun y ↦ by
    dsimp [L]; rw [← dist_eq_norm, T.dist_eq, dist_zero_right]
  have hL_inner : ∀ y z, inner ℝ (L y) (L z) = inner ℝ y z := by
    intro y z
    have hd : ‖L y - L z‖ ^ 2 = ‖y - z‖ ^ 2 := by
      have hsub : L y - L z = T y - T z := by dsimp [L]; abel
      rw [hsub, ← dist_eq_norm, T.dist_eq, dist_eq_norm]
    rw [norm_sub_sq_real (L y) (L z), norm_sub_sq_real y z, hL_norm y, hL_norm z] at hd
    linarith
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [e₁]
  have he₂_norm : ‖e₂‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [e₂]
  have he₁₂ : inner ℝ e₁ e₂ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [e₁, e₂]
  have hxe₁ : inner ℝ x e₁ = x 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [e₁]
  have hxe₂ : inner ℝ x e₂ = x 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [e₂]
  let w : EuclideanSpace ℝ (Fin 2) := L x - (x 0 • L e₁ + x 1 • L e₂)
  have hw0 : ‖w‖ ^ 2 = 0 := by
    dsimp [w]
    rw [norm_sub_sq_real, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, inner_add_right,
      inner_smul_right, inner_smul_right, inner_smul_left, inner_smul_right,
      hL_norm x, hL_norm e₁, hL_norm e₂, hL_inner x e₁, hL_inner x e₂, hL_inner e₁ e₂,
      he₁_norm, he₂_norm, he₁₂, hxe₁, hxe₂]
    have hx_sq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hx_sq]
    ring
  have hw_eq : w = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hw0)
  have hLx : L x = x 0 • L e₁ + x 1 • L e₂ := sub_eq_zero.mp hw_eq
  calc T x = T 0 + L x := by dsimp [L]; abel
    _ = T 0 + x 0 • (T e₁ - T 0) + x 1 • (T e₂ - T 0) := by rw [hLx]; dsimp [L]; abel

/-- Helper for integer coordinates on `[0, 1/2]`: if `c₁, c₂ ∈ [0, 1/2]`, `a : ℤ`,
`ε ∈ {-1, 1}`, and `c₂ = a + ε * c₁`, then `c₂ = c₁`. -/
lemma eq_of_mem_Icc_half_int_shift {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁ ∧ c₁ ≤ 1 / 2)
    (hc₂ : 0 ≤ c₂ ∧ c₂ ≤ 1 / 2) (a : ℤ) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (heq : c₂ = (a : ℝ) + (ε : ℝ) * c₁) : c₂ = c₁ := by
  rcases hε with rfl | rfl
  · simp only [Int.cast_one, one_mul] at heq
    have ha0 : a = 0 := by
      have hlo : (-1 : ℝ) < (a : ℝ) := by linarith
      have hhi : (a : ℝ) < 1 := by linarith
      have hlo' : (-1 : ℤ) < a := by exact_mod_cast hlo
      have hhi' : a < (1 : ℤ) := by exact_mod_cast hhi
      omega
    subst ha0; simp only [Int.cast_zero, zero_add] at heq; exact heq
  · simp only [Int.cast_neg, Int.cast_one, neg_one_mul] at heq
    by_cases hc₁0 : c₁ = 0
    · subst hc₁0
      have ha0 : a = 0 := by
        have hlo : (-1 : ℝ) < (a : ℝ) := by linarith
        have hhi : (a : ℝ) < 1 := by linarith
        have hlo' : (-1 : ℤ) < a := by exact_mod_cast hlo
        have hhi' : a < (1 : ℤ) := by exact_mod_cast hhi
        omega
      subst ha0; simp only [Int.cast_zero, zero_add, neg_zero] at heq; exact heq
    · have hc₁_pos : 0 < c₁ := lt_of_le_of_ne hc₁.1 (Ne.symm hc₁0)
      have ha1 : a = 1 := by
        have hlo : (0 : ℝ) < (a : ℝ) := by linarith
        have hhi : (a : ℝ) < 2 := by linarith
        have hlo' : (0 : ℤ) < a := by exact_mod_cast hlo
        have hhi' : a < (2 : ℤ) := by exact_mod_cast hhi
        omega
      subst ha1; simp at heq; linarith

/-- Canonical representative in the fundamental triangle `Δ` obtained by floor translation
and reflections across `x = 1/2`, `y = 1/2`, and `y = x`. -/
private noncomputable def reduceToFundamentalTriangle
    (c : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  let z : Fin 2 → ℤ := fun i ↦ ⌊c i⌋
  let c₁ := latticeTranslate2Equiv z c
  let c₂ := if c₁ 0 ≤ 1 / 2 then c₁ else latticeReflectXEquiv c₁
  let c₃ := if c₂ 1 ≤ 1 / 2 then c₂ else latticeReflectYEquiv c₂
  if c₃ 1 ≤ c₃ 0 then c₃ else latticeSwapXYEquiv c₃

private lemma reduceToFundamentalTriangle_mem (c : EuclideanSpace ℝ (Fin 2)) :
    reduceToFundamentalTriangle c ∈ fundamentalTriangle := by
  let z : Fin 2 → ℤ := fun i ↦ ⌊c i⌋
  let c₁ := latticeTranslate2Equiv z c
  have hc₁_bounds : (0 ≤ c₁ 0 ∧ c₁ 0 ≤ 1) ∧ (0 ≤ c₁ 1 ∧ c₁ 1 ≤ 1) := by
    dsimp [c₁, latticeTranslate2Equiv, z]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simp [latticePoint_apply]; linarith [Int.floor_le (c 0)]
    · simp [latticePoint_apply]; linarith [Int.lt_floor_add_one (c 0)]
    · simp [latticePoint_apply]; linarith [Int.floor_le (c 1)]
    · simp [latticePoint_apply]; linarith [Int.lt_floor_add_one (c 1)]
  let c₂ := if c₁ 0 ≤ 1 / 2 then c₁ else latticeReflectXEquiv c₁
  have hc₂_bounds : (0 ≤ c₂ 0 ∧ c₂ 0 ≤ 1 / 2) ∧ (0 ≤ c₂ 1 ∧ c₂ 1 ≤ 1) := by
    dsimp [c₂]; split_ifs with h
    · exact ⟨⟨hc₁_bounds.1.1, h⟩, hc₁_bounds.2⟩
    · exact ⟨⟨by simp [latticeReflectXEquiv, reflectXFun]; linarith,
          by simp [latticeReflectXEquiv, reflectXFun]; linarith⟩, hc₁_bounds.2⟩
  let c₃ := if c₂ 1 ≤ 1 / 2 then c₂ else latticeReflectYEquiv c₂
  have hc₃_bounds : (0 ≤ c₃ 0 ∧ c₃ 0 ≤ 1 / 2) ∧ (0 ≤ c₃ 1 ∧ c₃ 1 ≤ 1 / 2) := by
    dsimp [c₃]; split_ifs with h
    · exact ⟨hc₂_bounds.1, ⟨hc₂_bounds.2.1, h⟩⟩
    · exact ⟨hc₂_bounds.1, ⟨by simp [latticeReflectYEquiv, reflectYFun]; linarith,
          by simp [latticeReflectYEquiv, reflectYFun]; linarith⟩⟩
  have hgoal : (if c₃ 1 ≤ c₃ 0 then c₃ else latticeSwapXYEquiv c₃) ∈ fundamentalTriangle := by
    rw [mem_fundamentalTriangle_iff]
    split_ifs with h
    · exact ⟨hc₃_bounds.2.1, h, hc₃_bounds.1.2⟩
    · refine ⟨?_, ?_, ?_⟩
      · simp [latticeSwapXYEquiv, swapXYFun]; linarith [hc₃_bounds.1.1]
      · simp [latticeSwapXYEquiv, swapXYFun]; linarith
      · simp [latticeSwapXYEquiv, swapXYFun]; linarith [hc₃_bounds.2.2]
  exact hgoal

private lemma latticeEquivSphere_reduceToFundamentalTriangle
    (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    LatticeEquivSphere 2 c r (reduceToFundamentalTriangle c) r := by
  let z : Fin 2 → ℤ := fun i ↦ ⌊c i⌋
  let c₁ := latticeTranslate2Equiv z c
  let c₂ := if c₁ 0 ≤ 1 / 2 then c₁ else latticeReflectXEquiv c₁
  let c₃ := if c₂ 1 ≤ 1 / 2 then c₂ else latticeReflectYEquiv c₂
  have heq₁ : LatticeEquivSphere 2 c r c₁ r :=
    ⟨rfl, latticeTranslate2Equiv z, isLatticeIsometry_latticeTranslate2Equiv z, rfl⟩
  have heq₂ : LatticeEquivSphere 2 c₁ r c₂ r := by
    dsimp [c₂]; split_ifs
    · exact latticeEquivSphere_refl 2 c₁ r
    · exact ⟨rfl, latticeReflectXEquiv, isLatticeIsometry_latticeReflectXEquiv, rfl⟩
  have heq₃ : LatticeEquivSphere 2 c₂ r c₃ r := by
    dsimp [c₃]; split_ifs
    · exact latticeEquivSphere_refl 2 c₂ r
    · exact ⟨rfl, latticeReflectYEquiv, isLatticeIsometry_latticeReflectYEquiv, rfl⟩
  have heq₄ : LatticeEquivSphere 2 c₃ r (reduceToFundamentalTriangle c) r := by
    dsimp [reduceToFundamentalTriangle]
    change LatticeEquivSphere 2 c₃ r (if c₃ 1 ≤ c₃ 0 then c₃ else latticeSwapXYEquiv c₃) r
    split_ifs
    · exact latticeEquivSphere_refl 2 c₃ r
    · exact ⟨rfl, latticeSwapXYEquiv, isLatticeIsometry_latticeSwapXYEquiv, rfl⟩
  exact latticeEquivSphere_trans (latticeEquivSphere_trans heq₁ heq₂)
    (latticeEquivSphere_trans heq₃ heq₄)

/-- Planar Lemma: every circle `(c, r)` in `ℝ^2` is lattice-equivalent
to a unique circle `(c₀, r)` with center `c₀` in the fundamental triangle `Δ`. -/
theorem existsUnique_latticeEquivCircle_mem_fundamentalTriangle
    (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    ∃! c₀ : EuclideanSpace ℝ (Fin 2),
      c₀ ∈ fundamentalTriangle ∧ LatticeEquivSphere 2 c r c₀ r := by
  refine ⟨reduceToFundamentalTriangle c,
    ⟨reduceToFundamentalTriangle_mem c, latticeEquivSphere_reduceToFundamentalTriangle c r⟩, ?_⟩
  rintro c₂ ⟨hc₂_tri, heq₂⟩
  set c₁ := reduceToFundamentalTriangle c
  have hc₁_tri : c₁ ∈ fundamentalTriangle := reduceToFundamentalTriangle_mem c
  have heq₁ : LatticeEquivSphere 2 c r c₁ r := latticeEquivSphere_reduceToFundamentalTriangle c r
  rcases heq₁ with ⟨_, T₁, hT₁, hc₁_eq⟩
  rcases heq₂ with ⟨_, T₂, hT₂, hc₂_eq⟩
  let T : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2) := T₁.symm.trans T₂
  have hT_lat : IsLatticeIsometry 2 T := by
    have hT₁_symm : IsLatticeIsometry 2 T₁.symm := by
      rw [IsLatticeIsometry_def] at hT₁ ⊢
      calc Set.range (T₁.symm ∘ latticePoint 2)
          = T₁.symm '' Set.range (latticePoint 2) := Set.range_comp _ _
        _ = T₁.symm '' Set.range (T₁ ∘ latticePoint 2) :=
            congr_arg (T₁.symm '' ·) hT₁.symm
        _ = T₁.symm '' (T₁ '' Set.range (latticePoint 2)) := by
            rw [Set.range_comp]
        _ = Set.range (latticePoint 2) := by
            ext x; simp
    have hcomp : (T ∘ latticePoint 2) = T₂ ∘ (T₁.symm ∘ latticePoint 2) := rfl
    rw [IsLatticeIsometry_def] at hT₂ ⊢
    rw [hcomp, Set.range_comp, hT₁_symm, ← Set.range_comp]
    exact hT₂
  have hTc₁ : T c₁ = c₂ := by simp [T, ← hc₁_eq, hc₂_eq]
  have hmem_range : ∀ w : Fin 2 → ℤ,
      ∃ z : Fin 2 → ℤ, T (latticePoint 2 w) = latticePoint 2 z := by
    intro w
    have hmem : T (latticePoint 2 w) ∈ Set.range (latticePoint 2) := by
      rw [← hT_lat]; exact ⟨w, rfl⟩
    rcases hmem with ⟨z, hz⟩
    exact ⟨z, hz.symm⟩
  obtain ⟨z₀, hz₀⟩ := hmem_range ![0, 0]
  obtain ⟨z₁, hz₁⟩ := hmem_range ![1, 0]
  obtain ⟨z₂, hz₂⟩ := hmem_range ![0, 1]
  have he₀ : latticePoint 2 ![0, 0] = 0 := by ext i; fin_cases i <;> simp [latticePoint_apply]
  have he₁ : latticePoint 2 ![1, 0] = WithLp.toLp 2 ![1, 0] := by
    ext i; fin_cases i <;> simp [latticePoint_apply]
  have he₂ : latticePoint 2 ![0, 1] = WithLp.toLp 2 ![0, 1] := by
    ext i; fin_cases i <;> simp [latticePoint_apply]
  let u0 : ℤ := z₁ 0 - z₀ 0
  let u1 : ℤ := z₁ 1 - z₀ 1
  let v0 : ℤ := z₂ 0 - z₀ 0
  let v1 : ℤ := z₂ 1 - z₀ 1
  have hu_sq : u0 ^ 2 + u1 ^ 2 = 1 := by
    have hd : dist (T (latticePoint 2 ![1, 0])) (T (latticePoint 2 ![0, 0])) ^ 2 =
        dist (latticePoint 2 ![1, 0]) (latticePoint 2 ![0, 0]) ^ 2 := by rw [T.dist_eq]
    rw [hz₁, hz₀, dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two] at hd
    simp only [PiLp.sub_apply, latticePoint_apply, Real.norm_eq_abs, sq_abs,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hd
    norm_num at hd
    have hdZ : (u0 : ℝ) ^ 2 + (u1 : ℝ) ^ 2 = 1 := by
      dsimp [u0, u1]; push_cast; linarith
    exact_mod_cast hdZ
  have hv_sq : v0 ^ 2 + v1 ^ 2 = 1 := by
    have hd : dist (T (latticePoint 2 ![0, 1])) (T (latticePoint 2 ![0, 0])) ^ 2 =
        dist (latticePoint 2 ![0, 1]) (latticePoint 2 ![0, 0]) ^ 2 := by rw [T.dist_eq]
    rw [hz₂, hz₀, dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two] at hd
    simp only [PiLp.sub_apply, latticePoint_apply, Real.norm_eq_abs, sq_abs,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hd
    norm_num at hd
    have hdZ : (v0 : ℝ) ^ 2 + (v1 : ℝ) ^ 2 = 1 := by
      dsimp [v0, v1]; push_cast; linarith
    exact_mod_cast hdZ
  have huv_sq : (u0 - v0) ^ 2 + (u1 - v1) ^ 2 = 2 := by
    have hd : dist (T (latticePoint 2 ![1, 0])) (T (latticePoint 2 ![0, 1])) ^ 2 =
        dist (latticePoint 2 ![1, 0]) (latticePoint 2 ![0, 1]) ^ 2 := by rw [T.dist_eq]
    rw [hz₁, hz₂, dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two] at hd
    simp only [PiLp.sub_apply, latticePoint_apply, Real.norm_eq_abs, sq_abs,
      Matrix.cons_val_zero, Matrix.cons_val_one] at hd
    norm_num at hd
    have hdZ : ((u0 : ℝ) - (v0 : ℝ)) ^ 2 + ((u1 : ℝ) - (v1 : ℝ)) ^ 2 = 2 := by
      dsimp [u0, u1, v0, v1]; push_cast; linear_combination hd
    exact_mod_cast hdZ
  have hunit_cases : ∀ a b : ℤ, a ^ 2 + b ^ 2 = 1 →
      (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = -1) := by
    intro a b hab
    have ha_lo : -1 ≤ a := by nlinarith
    have ha_hi : a ≤ 1 := by nlinarith
    have hb_lo : -1 ≤ b := by nlinarith
    have hb_hi : b ≤ 1 := by nlinarith
    interval_cases a <;> interval_cases b <;> simp at hab ⊢
  have haff := isometryEquiv_two_affine T c₁
  dsimp only at haff
  rw [← he₀, ← he₁, ← he₂, hz₀, hz₁, hz₂, hTc₁] at haff
  have hc₂_0 : c₂ 0 = (z₀ 0 : ℝ) + (u0 : ℝ) * c₁ 0 + (v0 : ℝ) * c₁ 1 := by
    have h0 := congr_arg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) haff
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      latticePoint_apply] at h0
    dsimp [u0, v0]; push_cast; linarith
  have hc₂_1 : c₂ 1 = (z₀ 1 : ℝ) + (u1 : ℝ) * c₁ 0 + (v1 : ℝ) * c₁ 1 := by
    have h1 := congr_arg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) haff
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      latticePoint_apply] at h1
    dsimp [u1, v1]; push_cast; linarith
  have hc₁_0 : 0 ≤ c₁ 0 ∧ c₁ 0 ≤ 1 / 2 := ⟨le_trans hc₁_tri.1 hc₁_tri.2.1, hc₁_tri.2.2⟩
  have hc₁_1 : 0 ≤ c₁ 1 ∧ c₁ 1 ≤ 1 / 2 := ⟨hc₁_tri.1, le_trans hc₁_tri.2.1 hc₁_tri.2.2⟩
  have hc₂_0b : 0 ≤ c₂ 0 ∧ c₂ 0 ≤ 1 / 2 := ⟨le_trans hc₂_tri.1 hc₂_tri.2.1, hc₂_tri.2.2⟩
  have hc₂_1b : 0 ≤ c₂ 1 ∧ c₂ 1 ≤ 1 / 2 := ⟨hc₂_tri.1, le_trans hc₂_tri.2.1 hc₂_tri.2.2⟩
  rcases hunit_cases u0 u1 hu_sq with ⟨hu0, hu1⟩ | ⟨hu0, hu1⟩ | ⟨hu0, hu1⟩ | ⟨hu0, hu1⟩ <;>
  rcases hunit_cases v0 v1 hv_sq with ⟨hv0, hv1⟩ | ⟨hv0, hv1⟩ | ⟨hv0, hv1⟩ | ⟨hv0, hv1⟩
  all_goals
    try (simp only [hu0, hu1, hv0, hv1] at huv_sq; norm_num at huv_sq; done)
  all_goals
    try (
      have h0eq := eq_of_mem_Icc_half_int_shift hc₁_0 hc₂_0b (z₀ 0) u0
        (by simp [hu0])
        (by simp only [hv0, Int.cast_zero, zero_mul, add_zero] at hc₂_0; exact hc₂_0)
      have h1eq := eq_of_mem_Icc_half_int_shift hc₁_1 hc₂_1b (z₀ 1) v1
        (by simp [hv1])
        (by simp only [hu1, Int.cast_zero, zero_mul, add_zero] at hc₂_1; exact hc₂_1)
      ext i; fin_cases i <;> simp [h0eq, h1eq])
  all_goals
    have h0eq := eq_of_mem_Icc_half_int_shift hc₁_1 hc₂_0b (z₀ 0) v0
      (by simp [hv0])
      (by simp only [hu0, Int.cast_zero, zero_mul, add_zero] at hc₂_0; exact hc₂_0)
    have h1eq := eq_of_mem_Icc_half_int_shift hc₁_0 hc₂_1b (z₀ 1) u1
      (by simp [hu1])
      (by simp only [hv1, Int.cast_zero, zero_mul, add_zero] at hc₂_1; exact hc₂_1)
    have h01 : c₁ 0 = c₁ 1 := le_antisymm (by linarith [hc₂_tri.2.1]) hc₁_tri.2.1
    ext i; fin_cases i <;> simp [h0eq, h1eq, h01]

/-! ### 2. Base case `n = 1` -/

/-- `n = 1` is a MAC number with `R_1 = 1` (`lubor 2 1 = 1`), realized at the origin `(0, 0)`. -/
theorem isMAC_one : IsMAC 1 ∧ lubor 2 1 = 1 := by
  have hinter : interiorLatticePoints 2 0 1 = {![0, 0]} := by
    ext z
    simp only [mem_interiorLatticePoints, mem_ball, dist_zero_right, Finset.mem_singleton]
    constructor
    · intro hlt
      have hsq : ‖latticePoint 2 z‖ ^ 2 < 1 := by
        nlinarith [norm_nonneg (latticePoint 2 z)]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
      simp only [latticePoint_apply, Real.norm_eq_abs, sq_abs] at hsq
      have hz0 : z 0 = 0 := by
        by_contra hne
        have h1 : (1 : ℝ) ≤ |(z 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hne
        have hsq0 : (1 : ℝ) ≤ (z 0 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith
        nlinarith [sq_nonneg (z 1 : ℝ)]
      have hz1 : z 1 = 0 := by
        by_contra hne
        have h1 : (1 : ℝ) ≤ |(z 1 : ℝ)| := by exact_mod_cast Int.one_le_abs hne
        have hsq1 : (1 : ℝ) ≤ (z 1 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith
        nlinarith [sq_nonneg (z 0 : ℝ)]
      ext i; fin_cases i <;> simp [hz0, hz1]
    · rintro rfl
      have h0 : latticePoint 2 ![0, 0] = 0 := by
        ext i; fin_cases i <;> simp [latticePoint_apply]
      rw [h0, norm_zero]
      exact zero_lt_one
  have h1_encl : IsNEnclosing 2 1 0 1 := ⟨zero_lt_one, by rw [hinter, Finset.card_singleton]⟩
  have hle1 : lubor 2 1 ≤ 1 := by
    refine csSup_le (enclosingRadii_nonempty (by decide)) ?_
    rintro r ⟨c, hr_pos, hcard1⟩
    by_contra hgt
    push Not at hgt
    let z₀ : Fin 2 → ℤ := fun i ↦ ⌊c i + 1 / 2⌋
    have ha_bounds : ∀ i : Fin 2, |(z₀ i : ℝ) - c i| ≤ 1 / 2 := by
      intro i
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · linarith [Int.lt_floor_add_one (c i + 1 / 2)]
      · linarith [Int.floor_le (c i + 1 / 2)]
    have hz₀_in : z₀ ∈ interiorLatticePoints 2 c r := by
      rw [mem_interiorLatticePoints, mem_ball, dist_eq_norm]
      have hsq : ‖latticePoint 2 z₀ - c‖ ^ 2 ≤ 1 / 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, latticePoint_apply, Real.norm_eq_abs, sq_abs]
        have h0 : ((z₀ 0 : ℝ) - c 0) ^ 2 ≤ (1 / 2) ^ 2 := by
          rw [← sq_abs]; nlinarith [ha_bounds 0, abs_nonneg ((z₀ 0 : ℝ) - c 0)]
        have h1 : ((z₀ 1 : ℝ) - c 1) ^ 2 ≤ (1 / 2) ^ 2 := by
          rw [← sq_abs]; nlinarith [ha_bounds 1, abs_nonneg ((z₀ 1 : ℝ) - c 1)]
        linarith
      have hnorm_le : ‖latticePoint 2 z₀ - c‖ ≤ 1 := by
        nlinarith [norm_nonneg (latticePoint 2 z₀ - c)]
      linarith
    let δ₀ : ℤ := if (z₀ 0 : ℝ) ≤ c 0 then 1 else -1
    let δ₁ : ℤ := if (z₀ 1 : ℝ) ≤ c 1 then 1 else -1
    let w₀ : Fin 2 → ℤ := ![z₀ 0 + δ₀, z₀ 1]
    let w₁ : Fin 2 → ℤ := ![z₀ 0, z₀ 1 + δ₁]
    have hstep0 : ((w₀ 0 : ℝ) - c 0) ^ 2 ≤ (1 - |(z₀ 0 : ℝ) - c 0|) ^ 2 := by
      dsimp [w₀, δ₀]; split_ifs with hle
      · rw [abs_of_nonpos (by linarith)]; push_cast; ring_nf; exact le_rfl
      · push Not at hle; rw [abs_of_pos (by linarith)]; push_cast; ring_nf; exact le_rfl
    have hstep1 : ((w₁ 1 : ℝ) - c 1) ^ 2 ≤ (1 - |(z₀ 1 : ℝ) - c 1|) ^ 2 := by
      dsimp [w₁, δ₁]; split_ifs with hle
      · rw [abs_of_nonpos (by linarith)]; push_cast; ring_nf; exact le_rfl
      · push Not at hle; rw [abs_of_pos (by linarith)]; push_cast; ring_nf; exact le_rfl
    have hmin_sq : ‖latticePoint 2 w₀ - c‖ ^ 2 ≤ 1 ∨ ‖latticePoint 2 w₁ - c‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, latticePoint_apply, Real.norm_eq_abs, sq_abs]
      have h00 : ((w₀ 1 : ℝ) - c 1) ^ 2 = |(z₀ 1 : ℝ) - c 1| ^ 2 := by
        simp [w₀, sq_abs]
      have h11 : ((w₁ 0 : ℝ) - c 0) ^ 2 = |(z₀ 0 : ℝ) - c 0| ^ 2 := by
        simp [w₁, sq_abs]
      set a := |(z₀ 0 : ℝ) - c 0|
      set b := |(z₀ 1 : ℝ) - c 1|
      have ha0 : 0 ≤ a := abs_nonneg _
      have hb0 : 0 ≤ b := abs_nonneg _
      have ha1 : a ≤ 1 / 2 := ha_bounds 0
      have hb1 : b ≤ 1 / 2 := ha_bounds 1
      rcases le_or_gt b a with hba | hab
      · left; nlinarith [hstep0, h00]
      · right; nlinarith [hstep1, h11]
    have hex_second : ∃ w ∈ interiorLatticePoints 2 c r, w ≠ z₀ := by
      rcases hmin_sq with hsq0 | hsq1
      · refine ⟨w₀, ?_, ?_⟩
        · rw [mem_interiorLatticePoints, mem_ball, dist_eq_norm]
          have hle : ‖latticePoint 2 w₀ - c‖ ≤ 1 := by
            nlinarith [norm_nonneg (latticePoint 2 w₀ - c)]
          linarith
        · intro heq
          have h0 := congr_fun heq 0
          dsimp [w₀, δ₀] at h0; split_ifs at h0 <;> omega
      · refine ⟨w₁, ?_, ?_⟩
        · rw [mem_interiorLatticePoints, mem_ball, dist_eq_norm]
          have hle : ‖latticePoint 2 w₁ - c‖ ≤ 1 := by
            nlinarith [norm_nonneg (latticePoint 2 w₁ - c)]
          linarith
        · intro heq
          have h1 := congr_fun heq 1
          dsimp [w₁, δ₁] at h1; split_ifs at h1 <;> omega
    obtain ⟨w, hw_in, hw_ne⟩ := hex_second
    have hcard_ge : 2 ≤ (interiorLatticePoints 2 c r).card :=
      Finset.one_lt_card.mpr ⟨w, hw_in, z₀, hz₀_in, hw_ne⟩
    omega
  have hlub : lubor 2 1 = 1 :=
    le_antisymm hle1 (le_csSup (enclosingRadii_bddAbove le_rfl) ⟨0, h1_encl⟩)
  exact ⟨⟨0, hlub ▸ h1_encl⟩, hlub⟩

end Papers.arxiv_2609_16081
