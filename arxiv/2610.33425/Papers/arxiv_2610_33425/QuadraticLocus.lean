module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiachen Lu, "Noncommutative algebraic sets are not generically nc manifolds", arXiv:2610.33425
(arXiv:2610.33425v1), https://arxiv.org/abs/2610.33425. Original paper copyright (c) 2026
Jiachen Lu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2610_33425.QCommutation
public import Papers.arxiv_2610_33425.QuadraticDiscZero

/-!
# Homogeneous Quadratic Free Polynomials: Reduction and Main Dimension Theorem

Formalizes Theorem 1.3 (Section 1 lines 111–118 and Section 4 lines 448–458) of
Jiachen Lu, *Noncommutative algebraic sets are not generically nc manifolds* (`arXiv:2610.33425v1`)
by combining the nonzero-discriminant linear change-of-variables reduction with `QCommutation` and
`QuadraticDiscZero`:

1. **Nonzero discriminant (`Δ = (b + c)² - 4 a d ≠ 0`)**: under `a * d ≠ b * c` and
   `s ^ 2 = (b + c) ^ 2 - 4 * a * d` (`s ≠ 0`), `homQuadCoordEquiv` reduces both zero loci of
   `a X² + b X Y + c Y X + d Y²` to `U V - q V U` (`q = -(s + b - c) / (s - b + c)`), equating
   their affine Zariski topological Krull dimensions
   (`topologicalKrullDim_ncZeroCoordsAt_homQuadFreePoly_eq`,
   `topologicalKrullDim_commZeroCoordsAt_homQuadFreePoly_eq`).
2. **Main theorem (Theorem 1.3 (i)–(iii))**:
   - `homQuadFreePoly_dim_eq_of_isPrimitiveRoot` (case (i)): when `Δ ≠ 0` and
     `q = -(s + b - c) / (s - b + c)` is a primitive `n`-th root of unity (`0 < n`), the
     noncommutative zero locus at matrix size `d₀ ≥ 1` has Zariski Krull dimension
     `d₀ ^ 2 + d₀ / n` and the commutative locus has dimension `d₀ ^ 2`.
   - `homQuadFreePoly_dim_eq_of_not_isRootOfUnity` (case (ii)): when `Δ ≠ 0` and `q` is not a root
     of unity, both zero loci have Zariski Krull dimension `d₀ ^ 2`.
   - `homQuadFreePoly_main_disc_zero` (case (iii)): when `Δ = 0` and `a * d ≠ b * c`, all
     solutions commute for `d₀ ≤ 2` or `a = d = 0`, and whenever `a ≠ 0 ∨ d ≠ 0` both zero loci
     have Zariski Krull dimension `d₀ ^ 2`.
   - `homQuadFreePoly_dim_eq_fin_two_example`: concrete non-vacuity check on `X² - Y²`
     (`(a, b, c, d) = (1, 0, 0, -1)`, `s = 2`, `q = -1`, `d₀ = 2`), yielding dimensions `5` and `4`.

## Main declarations

* `homQuad_branch_properties`, `homQuadChangeCoeffs`, `homQuadChangeCoeffs_def`,
  `homQuadChangeCoeffs_spec`
* `linCombPairEquiv`, `linCombPairEquiv_def`, `linCombPairEquiv_apply_zero`,
  `linCombPairEquiv_apply_one`
* `homQuadCoordEquiv`, `homQuadCoordEquiv_def`, `image_homQuadCoordEquiv_ncZeroCoordsAt`,
  `image_homQuadCoordEquiv_commZeroCoordsAt`
* `topologicalKrullDim_ncZeroCoordsAt_homQuadFreePoly_eq`,
  `topologicalKrullDim_commZeroCoordsAt_homQuadFreePoly_eq`
* `homQuadFreePoly_dim_eq_of_isPrimitiveRoot`, `homQuadFreePoly_dim_eq_of_not_isRootOfUnity`,
  `homQuadFreePoly_main_disc_zero`, `homQuadFreePoly_dim_eq_fin_two_example`

## Source correspondence

* Source file `Noncommutative_algebraic_sets_are_not_generically_nc_manifolds_new.tex`
  in `arXiv:2610.33425v1`:
  * Section 1, Theorem 1.3 (`lines 111–118`) and Section 4, proof of Theorem 1.3
    (`lines 448–458`): `homQuadCoordEquiv`, `homQuadFreePoly_dim_eq_of_isPrimitiveRoot`,
    `homQuadFreePoly_dim_eq_of_not_isRootOfUnity`, `homQuadFreePoly_main_disc_zero`.

## Formalization Notes

* Theorem 1.3 (`lines 111–118`) requires irreducibility `a * d ≠ b * c` (used on
  `line 457`); in case (iii) (`Δ = 0`), solutions commute for `d₀ ≤ 2` or `a = d = 0`, whereas
  non-commuting solutions exist for `d₀ ≥ 3`
  (`exists_noncommuting_mem_ncZeroLocusAt_homQuadFreePoly_disc_zero_fin_three`),
  and the dimension formula `d₀ ^ 2` requires `a ≠ 0 ∨ d ≠ 0` (counterexamples in `Errata.lean`).
-/

public section

open AlgebraicGeometry Matrix Order Set TopologicalSpace Topology

namespace Papers.arxiv_2610_33425

/-! ### 1. Linear Change-of-Variables Reduction for `Δ = (b + c)² - 4 a d ≠ 0` -/

section NonzeroDiscriminant

/-- Under `a * d ≠ b * c` and `s ^ 2 = (b + c) ^ 2 - 4 * a * d` (`s ≠ 0`), `s - b + c ≠ 0`,
`s + b - c ≠ 0`, and `q := -(s + b - c) / (s - b + c)` satisfies `q ≠ 0` and `q ≠ 1`. -/
theorem homQuad_branch_properties {a b c d s : ℂ} (had : a * d ≠ b * c)
    (hs : s ^ 2 = (b + c) ^ 2 - 4 * a * d) (hs0 : s ≠ 0) :
    s - b + c ≠ 0 ∧ s + b - c ≠ 0 ∧
      -(s + b - c) / (s - b + c) ≠ 0 ∧ -(s + b - c) / (s - b + c) ≠ 1 := by
  have hprod : (s - b + c) * (s + b - c) = 4 * (b * c - a * d) := by linear_combination hs
  have hprod_ne : (s - b + c) * (s + b - c) ≠ 0 := by
    rw [hprod]; exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr had.symm)
  have hden : s - b + c ≠ 0 := left_ne_zero_of_mul hprod_ne
  have hnum : s + b - c ≠ 0 := right_ne_zero_of_mul hprod_ne
  refine ⟨hden, hnum, div_ne_zero (neg_ne_zero.mpr hnum) hden, fun h1 ↦ ?_⟩
  rw [div_eq_iff hden, one_mul] at h1
  exact hs0 (by linear_combination -(1 / 2 : ℂ) * h1)

/-- Explicit `2 × 2` change-of-variables coefficients `(m₁, n₁, m₂, n₂)` sending `(U, V)` to
`(X, Y) = (m₁ U + m₂ V, n₁ U + n₂ V)` so that `a X² + b X Y + c Y X + d Y²` becomes a nonzero
scalar multiple of `U V - q V U`, uniformly handling `a = 0` and `a ≠ 0`. -/
@[expose]
noncomputable def homQuadChangeCoeffs (a b c d s : ℂ) : ℂ × ℂ × ℂ × ℂ :=
  if a = 0 then if s = b + c then (-d, b + c, 1, 0) else (1, 0, -d, b + c)
  else (s - (b + c), 2 * a, -s - (b + c), 2 * a)

/-- Definitional expansion of `homQuadChangeCoeffs`. -/
theorem homQuadChangeCoeffs_def (a b c d s : ℂ) :
    homQuadChangeCoeffs a b c d s =
      if a = 0 then if s = b + c then (-d, b + c, 1, 0) else (1, 0, -d, b + c)
      else (s - (b + c), 2 * a, -s - (b + c), 2 * a) :=
  rfl

/-- Algebraic compatibility of `homQuadChangeCoeffs` with `a X² + b X Y + c Y X + d Y²`. -/
theorem homQuadChangeCoeffs_spec {a b c d s : ℂ} (had : a * d ≠ b * c)
    (hs : s ^ 2 = (b + c) ^ 2 - 4 * a * d) (hs0 : s ≠ 0) :
    let coeffs := homQuadChangeCoeffs a b c d s
    coeffs.1 * coeffs.2.2.2 - coeffs.2.2.1 * coeffs.2.1 ≠ 0 ∧
      a * coeffs.1 ^ 2 + (b + c) * coeffs.1 * coeffs.2.1 + d * coeffs.2.1 ^ 2 = 0 ∧
      a * coeffs.2.2.1 ^ 2 + (b + c) * coeffs.2.2.1 * coeffs.2.2.2 + d * coeffs.2.2.2 ^ 2 = 0 ∧
      a * coeffs.1 * coeffs.2.2.1 + b * coeffs.1 * coeffs.2.2.2 +
        c * coeffs.2.2.1 * coeffs.2.1 + d * coeffs.2.1 * coeffs.2.2.2 ≠ 0 ∧
      a * coeffs.1 * coeffs.2.2.1 + b * coeffs.2.2.1 * coeffs.2.1 +
          c * coeffs.1 * coeffs.2.2.2 + d * coeffs.2.1 * coeffs.2.2.2 =
        -(-(s + b - c) / (s - b + c)) *
          (a * coeffs.1 * coeffs.2.2.1 + b * coeffs.1 * coeffs.2.2.2 +
            c * coeffs.2.2.1 * coeffs.2.1 + d * coeffs.2.1 * coeffs.2.2.2) := by
  obtain ⟨hden, _, _, _⟩ := homQuad_branch_properties had hs hs0
  dsimp only [homQuadChangeCoeffs]
  split_ifs with ha hsbc
  · subst ha hsbc
    have hc : c ≠ 0 := right_ne_zero_of_mul (by simpa using had.symm)
    refine ⟨?_, by ring, by ring, ?_, ?_⟩
    · rw [show -d * 0 - 1 * (b + c) = -(b + c) by ring]; exact neg_ne_zero.mpr hs0
    · rw [show 0 * (-d) * 1 + b * (-d) * 0 + c * 1 * (b + c) + d * (b + c) * 0 =
        c * (b + c) by ring]; exact mul_ne_zero hc hs0
    · rw [show b + c - b + c = 2 * c by ring]; field_simp [mul_ne_zero two_ne_zero hc]; ring
  · subst ha
    have hb : b ≠ 0 := left_ne_zero_of_mul (by simpa using had.symm)
    obtain rfl : s = -(b + c) :=
      (mul_eq_zero.mp (by linear_combination hs : (s - (b + c)) * (s + (b + c)) = 0)).elim
        (fun h1 ↦ absurd (sub_eq_zero.mp h1) hsbc) eq_neg_of_add_eq_zero_left
    refine ⟨?_, by ring, by ring, ?_, ?_⟩
    · rw [show 1 * (b + c) - -d * 0 = -(-(b + c)) by ring]; exact neg_ne_zero.mpr hs0
    · rw [show 0 * 1 * -d + b * 1 * (b + c) + c * -d * 0 + d * 0 * (b + c) =
        -b * -(b + c) by ring]; exact mul_ne_zero (neg_ne_zero.mpr hb) hs0
    · rw [show -(b + c) - b + c = -2 * b by ring]
      field_simp [mul_ne_zero (by norm_num : (-2 : ℂ) ≠ 0) hb]; ring
  · have hβ : a * (s - (b + c)) * (-s - (b + c)) + b * (s - (b + c)) * (2 * a) +
        c * (-s - (b + c)) * (2 * a) + d * (2 * a) * (2 * a) = -2 * a * s * (s - b + c) := by
      linear_combination a * hs
    have hγ : a * (s - (b + c)) * (-s - (b + c)) + b * (-s - (b + c)) * (2 * a) +
        c * (s - (b + c)) * (2 * a) + d * (2 * a) * (2 * a) = -2 * a * s * (s + b - c) := by
      linear_combination a * hs
    refine ⟨?_, by linear_combination a * hs, by linear_combination a * hs, ?_, ?_⟩
    · rw [show (s - (b + c)) * (2 * a) - (-s - (b + c)) * (2 * a) = 4 * a * s by ring]
      exact mul_ne_zero (mul_ne_zero (by norm_num) ha) hs0
    · rw [hβ]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ha) hs0) hden
    · rw [hβ, hγ]; field_simp [hden]

/-- Invertible `2 × 2` linear change of coordinates `(U, V) ↦ (m₁ U + m₂ V, n₁ U + n₂ V)` on
`Fin 2 × Fin d × Fin d → ℂ`. -/
@[expose]
noncomputable def linCombPairEquiv (m₁ n₁ m₂ n₂ : ℂ) (hdet : m₁ * n₂ - m₂ * n₁ ≠ 0) (d : ℕ) :
    (Fin 2 × Fin d × Fin d → ℂ) ≃ₗ[ℂ] (Fin 2 × Fin d × Fin d → ℂ) where
  toFun z p :=
    if p.1 = 0 then m₁ * z (0, p.2.1, p.2.2) + m₂ * z (1, p.2.1, p.2.2)
    else n₁ * z (0, p.2.1, p.2.2) + n₂ * z (1, p.2.1, p.2.2)
  invFun w p :=
    let Δ := m₁ * n₂ - m₂ * n₁
    if p.1 = 0 then (n₂ * w (0, p.2.1, p.2.2) - m₂ * w (1, p.2.1, p.2.2)) / Δ
    else (-n₁ * w (0, p.2.1, p.2.2) + m₁ * w (1, p.2.1, p.2.2)) / Δ
  left_inv z := by
    funext ⟨k, i, j⟩
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, one_ne_zero] <;>
      { rw [div_eq_iff hdet]; ring }
  right_inv w := by
    funext ⟨k, i, j⟩
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, one_ne_zero] <;>
      { rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hdet]; ring }
  map_add' z₁ z₂ := by funext ⟨k, i, j⟩; fin_cases k <;> simp <;> ring
  map_smul' r z := by funext ⟨k, i, j⟩; fin_cases k <;> simp <;> ring

/-- Definitional expansion of `linCombPairEquiv`. -/
theorem linCombPairEquiv_def (m₁ n₁ m₂ n₂ : ℂ) (hdet : m₁ * n₂ - m₂ * n₁ ≠ 0) (d : ℕ)
    (z : Fin 2 × Fin d × Fin d → ℂ) :
    linCombPairEquiv m₁ n₁ m₂ n₂ hdet d z = fun p ↦
      if p.1 = 0 then m₁ * z (0, p.2.1, p.2.2) + m₂ * z (1, p.2.1, p.2.2)
      else n₁ * z (0, p.2.1, p.2.2) + n₂ * z (1, p.2.1, p.2.2) :=
  rfl

@[simp, grind =]
theorem linCombPairEquiv_apply_zero (m₁ n₁ m₂ n₂ : ℂ) (hdet : m₁ * n₂ - m₂ * n₁ ≠ 0) (d : ℕ)
    (z : Fin 2 × Fin d × Fin d → ℂ) (i j : Fin d) :
    linCombPairEquiv m₁ n₁ m₂ n₂ hdet d z (0, i, j) = m₁ * z (0, i, j) + m₂ * z (1, i, j) :=
  rfl

@[simp, grind =]
theorem linCombPairEquiv_apply_one (m₁ n₁ m₂ n₂ : ℂ) (hdet : m₁ * n₂ - m₂ * n₁ ≠ 0) (d : ℕ)
    (z : Fin 2 × Fin d × Fin d → ℂ) (i j : Fin d) :
    linCombPairEquiv m₁ n₁ m₂ n₂ hdet d z (1, i, j) = n₁ * z (0, i, j) + n₂ * z (1, i, j) :=
  rfl

/-- Explicit `ℂ`-linear equivalence reducing `a X² + b X Y + c Y X + d Y²` (`a * d ≠ b * c`,
`s ^ 2 = (b + c) ^ 2 - 4 * a * d`, `s ≠ 0`) to `U V - q V U` with
`q = -(s + b - c) / (s - b + c)`. -/
@[expose]
noncomputable def homQuadCoordEquiv {a b c d s : ℂ} (had : a * d ≠ b * c)
    (hs : s ^ 2 = (b + c) ^ 2 - 4 * a * d) (hs0 : s ≠ 0) (n : ℕ) :
    (Fin 2 × Fin n × Fin n → ℂ) ≃ₗ[ℂ] (Fin 2 × Fin n × Fin n → ℂ) :=
  let coeffs := homQuadChangeCoeffs a b c d s
  linCombPairEquiv coeffs.1 coeffs.2.1 coeffs.2.2.1 coeffs.2.2.2
    (homQuadChangeCoeffs_spec had hs hs0).1 n

/-- Definitional expansion of `homQuadCoordEquiv`. -/
theorem homQuadCoordEquiv_def {a b c d s : ℂ} (had : a * d ≠ b * c)
    (hs : s ^ 2 = (b + c) ^ 2 - 4 * a * d) (hs0 : s ≠ 0) (n : ℕ) :
    homQuadCoordEquiv had hs hs0 n =
      let coeffs := homQuadChangeCoeffs a b c d s
      linCombPairEquiv coeffs.1 coeffs.2.1 coeffs.2.2.1 coeffs.2.2.2
        (homQuadChangeCoeffs_spec had hs hs0).1 n :=
  rfl

private lemma homQuad_expansion_identity (a b c d m₁ n₁ m₂ n₂ : ℂ) {n : ℕ}
    (U V : Matrix (Fin n) (Fin n) ℂ) :
    let X := m₁ • U + m₂ • V
    let Y := n₁ • U + n₂ • V
    a • (X * X) + b • (X * Y) + c • (Y * X) + d • (Y * Y) =
      (a * m₁ ^ 2 + (b + c) * m₁ * n₁ + d * n₁ ^ 2) • (U * U) +
        (a * m₁ * m₂ + b * m₁ * n₂ + c * m₂ * n₁ + d * n₁ * n₂) • (U * V) +
        (a * m₁ * m₂ + b * m₂ * n₁ + c * m₁ * n₂ + d * n₁ * n₂) • (V * U) +
        (a * m₂ ^ 2 + (b + c) * m₂ * n₂ + d * n₂ ^ 2) • (V * V) := by
  dsimp only; ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma commute_linComb_of_commute {α β γ δ : ℂ} {n : ℕ}
    {U V : Matrix (Fin n) (Fin n) ℂ} (h : Commute U V) :
    Commute (α • U + β • V) (γ • U + δ • V) :=
  Commute.add_left
    (Commute.add_right (((Commute.refl U).smul_left α).smul_right γ)
      ((h.smul_left α).smul_right δ))
    (Commute.add_right ((h.symm.smul_left β).smul_right γ)
      (((Commute.refl V).smul_left β).smul_right δ))

private lemma linearEquiv_image_eq_of_iff {V : Type*} [AddCommGroup V] [Module ℂ V]
    (e : V ≃ₗ[ℂ] V) {S T : Set V} (h : ∀ z, e z ∈ T ↔ z ∈ S) : e '' S = T := by
  ext w
  exact ⟨by rintro ⟨z, hz, rfl⟩; exact (h z).mpr hz,
    fun hw ↦ ⟨e.symm w, by rw [← h, e.apply_symm_apply]; exact hw, e.apply_symm_apply w⟩⟩

private lemma commute_linComb_iff {m₁ n₁ m₂ n₂ : ℂ} (hdet : m₁ * n₂ - m₂ * n₁ ≠ 0) {n : ℕ}
    (U V : Matrix (Fin n) (Fin n) ℂ) :
    Commute (m₁ • U + m₂ • V) (n₁ • U + n₂ • V) ↔ Commute U V := by
  refine ⟨fun hcomm ↦ ?_, commute_linComb_of_commute⟩
  let Δ := m₁ * n₂ - m₂ * n₁
  have hU : U = (n₂ / Δ) • (m₁ • U + m₂ • V) + (-m₂ / Δ) • (n₁ • U + n₂ • V) := by
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    dsimp only [Δ]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hdet]; ring
  have hV : V = (-n₁ / Δ) • (m₁ • U + m₂ • V) + (m₁ / Δ) • (n₁ • U + n₂ • V) := by
    ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    dsimp only [Δ]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hdet]; ring
  have hc := commute_linComb_of_commute
    (α := n₂ / Δ) (β := -m₂ / Δ) (γ := -n₁ / Δ) (δ := m₁ / Δ) hcomm
  rwa [← hU, ← hV] at hc

/-- `homQuadCoordEquiv had hs hs0 n` maps `ncZeroCoordsAt n {qCommutatorPoly q}` onto
`ncZeroCoordsAt n {homQuadFreePoly a b c d}`. -/
theorem image_homQuadCoordEquiv_ncZeroCoordsAt {a b c d s : ℂ} (had : a * d ≠ b * c)
    (hs : s ^ 2 = (b + c) ^ 2 - 4 * a * d) (hs0 : s ≠ 0) (n : ℕ) [NeZero n] :
    homQuadCoordEquiv had hs hs0 n ''
        ncZeroCoordsAt n {qCommutatorPoly (-(s + b - c) / (s - b + c))} =
      ncZeroCoordsAt n {homQuadFreePoly a b c d} := by
  let coeffs := homQuadChangeCoeffs a b c d s
  obtain ⟨_, hα, hδ, hβ, hγ⟩ := homQuadChangeCoeffs_spec had hs hs0
  let q := -(s + b - c) / (s - b + c)
  let β := a * coeffs.1 * coeffs.2.2.1 + b * coeffs.1 * coeffs.2.2.2 +
    c * coeffs.2.2.1 * coeffs.2.1 + d * coeffs.2.1 * coeffs.2.2.2
  refine linearEquiv_image_eq_of_iff (homQuadCoordEquiv had hs hs0 n) fun z ↦ ?_
  rw [mem_ncZeroCoordsAt_iff, mem_ncZeroCoordsAt_iff]
  simp only [Set.mem_singleton_iff, forall_eq, lift_homQuadFreePoly, lift_qCommutatorPoly]
  let U : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ z (0, i, j)
  let V : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ z (1, i, j)
  have hX : (Matrix.of fun i j : Fin n ↦ homQuadCoordEquiv had hs hs0 n z (0, i, j)) =
      coeffs.1 • U + coeffs.2.2.1 • V := by ext i j; rfl
  have hY : (Matrix.of fun i j : Fin n ↦ homQuadCoordEquiv had hs hs0 n z (1, i, j)) =
      coeffs.2.1 • U + coeffs.2.2.2 • V := by ext i j; rfl
  rw [hX, hY, homQuad_expansion_identity a b c d coeffs.1 coeffs.2.1 coeffs.2.2.1 coeffs.2.2.2]
  change _ • (U * U) + β • (U * V) + _ • (V * U) + _ • (V * V) = 0 ↔ U * V - q • (V * U) = 0
  rw [hα, hδ, hγ, zero_smul, zero_smul, zero_add, add_zero]
  have hfac : β • (U * V) + (-q * β) • (V * U) = β • (U * V - q • (V * U)) := by
    rw [smul_sub, ← mul_smul, mul_comm β q, neg_mul, neg_smul, sub_eq_add_neg]
  rw [hfac, smul_eq_zero, or_iff_right hβ]

/-- `homQuadCoordEquiv had hs hs0 n` maps `commZeroCoordsAt n {qCommutatorPoly q}` onto
`commZeroCoordsAt n {homQuadFreePoly a b c d}`. -/
theorem image_homQuadCoordEquiv_commZeroCoordsAt {a b c d s : ℂ} (had : a * d ≠ b * c)
    (hs : s ^ 2 = (b + c) ^ 2 - 4 * a * d) (hs0 : s ≠ 0) (n : ℕ) [NeZero n] :
    homQuadCoordEquiv had hs hs0 n ''
        commZeroCoordsAt n {qCommutatorPoly (-(s + b - c) / (s - b + c))} =
      commZeroCoordsAt n {homQuadFreePoly a b c d} := by
  let coeffs := homQuadChangeCoeffs a b c d s
  obtain ⟨hdet, _, _, _, _⟩ := homQuadChangeCoeffs_spec had hs hs0
  have hnc := image_homQuadCoordEquiv_ncZeroCoordsAt had hs hs0 n
  refine linearEquiv_image_eq_of_iff (homQuadCoordEquiv had hs hs0 n) fun z ↦ ?_
  rw [mem_commZeroCoordsAt_iff, mem_commZeroCoordsAt_iff]
  change homQuadCoordEquiv had hs hs0 n z ∈ ncZeroCoordsAt n {homQuadFreePoly a b c d} ∧ _ ↔
    z ∈ ncZeroCoordsAt n {qCommutatorPoly _} ∧ _
  refine and_congr
    (by rw [← hnc]; exact (homQuadCoordEquiv had hs hs0 n).injective.mem_set_image) ?_
  let U : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ z (0, i, j)
  let V : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ z (1, i, j)
  have hX : (Matrix.of fun i j : Fin n ↦ homQuadCoordEquiv had hs hs0 n z (0, i, j)) =
      coeffs.1 • U + coeffs.2.2.1 • V := by ext i j; rfl
  have hY : (Matrix.of fun i j : Fin n ↦ homQuadCoordEquiv had hs hs0 n z (1, i, j)) =
      coeffs.2.1 • U + coeffs.2.2.2 • V := by ext i j; rfl
  refine ⟨fun hcomm r s' ↦ ?_, fun hcomm r s' ↦ ?_⟩
  · fin_cases r <;> fin_cases s' <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · exact Commute.refl _
    · have h01 := hcomm 0 1; rw [hX, hY] at h01; exact (commute_linComb_iff hdet U V).mp h01
    · have h01 := hcomm 0 1; rw [hX, hY] at h01; exact ((commute_linComb_iff hdet U V).mp h01).symm
    · exact Commute.refl _
  · fin_cases r <;> fin_cases s' <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · exact Commute.refl _
    · rw [hX, hY]; exact (commute_linComb_iff hdet U V).mpr (hcomm 0 1)
    · rw [hX, hY]; exact ((commute_linComb_iff hdet U V).mpr (hcomm 0 1)).symm
    · exact Commute.refl _

/-- Equality of affine Zariski topological Krull dimensions of `ncZeroCoordsAt` under
`homQuadCoordEquiv`. -/
theorem topologicalKrullDim_ncZeroCoordsAt_homQuadFreePoly_eq {a b c d s : ℂ}
    (had : a * d ≠ b * c) (hs : s ^ 2 = (b + c) ^ 2 - 4 * a * d) (hs0 : s ≠ 0)
    (n : ℕ) [NeZero n] :
    @topologicalKrullDim {z // z ∈ ncZeroCoordsAt n {homQuadFreePoly a b c d}}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin 2 × Fin n × Fin n))) =
      @topologicalKrullDim
        {z // z ∈ ncZeroCoordsAt n {qCommutatorPoly (-(s + b - c) / (s - b + c))}}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin 2 × Fin n × Fin n))) := by
  rw [← image_homQuadCoordEquiv_ncZeroCoordsAt had hs hs0 n,
    topologicalKrullDim_affineZariski_image_linearEquiv]

/-- Equality of affine Zariski topological Krull dimensions of `commZeroCoordsAt` under
`homQuadCoordEquiv`. -/
theorem topologicalKrullDim_commZeroCoordsAt_homQuadFreePoly_eq {a b c d s : ℂ}
    (had : a * d ≠ b * c) (hs : s ^ 2 = (b + c) ^ 2 - 4 * a * d) (hs0 : s ≠ 0)
    (n : ℕ) [NeZero n] :
    @topologicalKrullDim {z // z ∈ commZeroCoordsAt n {homQuadFreePoly a b c d}}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin 2 × Fin n × Fin n))) =
      @topologicalKrullDim
        {z // z ∈ commZeroCoordsAt n {qCommutatorPoly (-(s + b - c) / (s - b + c))}}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin 2 × Fin n × Fin n))) := by
  rw [← image_homQuadCoordEquiv_commZeroCoordsAt had hs hs0 n,
    topologicalKrullDim_affineZariski_image_linearEquiv]

end NonzeroDiscriminant

/-! ### 2. Main Dimension Theorem for Homogeneous Quadratic Free Polynomials
(Theorem 1.3) -/

section MainTheorem

/-- **Main Theorem (Theorem 1.3 (i), Section 1 lines 111–115)**:
for an irreducible homogeneous quadratic free polynomial `a X² + b X Y + c Y X + d Y²`
(`a * d ≠ b * c`) with nonzero discriminant `s ^ 2 = (b + c) ^ 2 - 4 * a * d` (`s ≠ 0`), if
`q := -(s + b - c) / (s - b + c)` is a primitive `n`-th root of unity (`0 < n`), then for every
matrix size `d₀ ≥ 1`, the noncommutative zero locus has affine Zariski Krull dimension
`d₀ ^ 2 + d₀ / n` and the commutative zero locus has dimension `d₀ ^ 2`. -/
theorem homQuadFreePoly_dim_eq_of_isPrimitiveRoot {a b c d s : ℂ} {d₀ n : ℕ} [NeZero d₀]
    (had : a * d ≠ b * c) (hs : s ^ 2 = (b + c) ^ 2 - 4 * a * d) (hs0 : s ≠ 0)
    (hq : IsPrimitiveRoot (-(s + b - c) / (s - b + c)) n) (hn : 0 < n) :
    @topologicalKrullDim {z // z ∈ ncZeroCoordsAt d₀ {homQuadFreePoly a b c d}}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin 2 × Fin d₀ × Fin d₀))) =
      ((d₀ ^ 2 + d₀ / n : ℕ) : WithBot ℕ∞) ∧
    @topologicalKrullDim {z // z ∈ commZeroCoordsAt d₀ {homQuadFreePoly a b c d}}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin 2 × Fin d₀ × Fin d₀))) =
      ((d₀ ^ 2 : ℕ) : WithBot ℕ∞) := by
  have hq1 : -(s + b - c) / (s - b + c) ≠ 1 := (homQuad_branch_properties had hs hs0).2.2.2
  obtain ⟨hnc, hcomm⟩ := qCommutatorPoly_dim_eq_of_isPrimitiveRoot (d := d₀) hq hn hq1
  rw [topologicalKrullDim_ncZeroCoordsAt_homQuadFreePoly_eq had hs hs0 d₀,
    topologicalKrullDim_commZeroCoordsAt_homQuadFreePoly_eq had hs hs0 d₀]
  exact ⟨hnc, hcomm⟩

/-- **Main Theorem (Theorem 1.3 (ii), Section 1 lines 111–116)**:
for an irreducible homogeneous quadratic free polynomial `a X² + b X Y + c Y X + d Y²`
(`a * d ≠ b * c`) with nonzero discriminant `s ^ 2 = (b + c) ^ 2 - 4 * a * d` (`s ≠ 0`), if
`q := -(s + b - c) / (s - b + c)` is not a root of unity, then for every matrix size `d₀ ≥ 1`,
both the noncommutative and commutative zero loci have affine Zariski Krull dimension `d₀ ^ 2`. -/
theorem homQuadFreePoly_dim_eq_of_not_isRootOfUnity {a b c d s : ℂ} {d₀ : ℕ} [NeZero d₀]
    (had : a * d ≠ b * c) (hs : s ^ 2 = (b + c) ^ 2 - 4 * a * d) (hs0 : s ≠ 0)
    (hnru : ∀ k : ℕ, 0 < k → (-(s + b - c) / (s - b + c)) ^ k ≠ 1) :
    @topologicalKrullDim {z // z ∈ ncZeroCoordsAt d₀ {homQuadFreePoly a b c d}}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin 2 × Fin d₀ × Fin d₀))) =
      ((d₀ ^ 2 : ℕ) : WithBot ℕ∞) ∧
    @topologicalKrullDim {z // z ∈ commZeroCoordsAt d₀ {homQuadFreePoly a b c d}}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin 2 × Fin d₀ × Fin d₀))) =
      ((d₀ ^ 2 : ℕ) : WithBot ℕ∞) := by
  have hq0 : -(s + b - c) / (s - b + c) ≠ 0 := (homQuad_branch_properties had hs hs0).2.2.1
  obtain ⟨hnc, hcomm⟩ := qCommutatorPoly_dim_eq_of_not_isRootOfUnity (d := d₀) hq0 hnru
  rw [topologicalKrullDim_ncZeroCoordsAt_homQuadFreePoly_eq had hs hs0 d₀,
    topologicalKrullDim_commZeroCoordsAt_homQuadFreePoly_eq had hs hs0 d₀]
  exact ⟨hnc, hcomm⟩

/-- **Main Theorem (Theorem 1.3 (iii), Section 1 lines 111–118)**:
for an irreducible homogeneous quadratic free polynomial `a X² + b X Y + c Y X + d Y²`
(`a * d ≠ b * c`) with zero discriminant `(b + c) ^ 2 - 4 * a * d = 0`:
1. Every matrix solution `(X, Y) ∈ M_{d₀}(ℂ)²` commutes whenever `d₀ ≤ 2` or `a = 0 ∧ d = 0`.
2. Whenever `a ≠ 0 ∨ d ≠ 0` and `d₀ ≥ 1`, both the noncommutative and commutative zero loci have
   affine Zariski Krull dimension `d₀ ^ 2`. -/
theorem homQuadFreePoly_main_disc_zero {a b c d : ℂ} (had : a * d ≠ b * c)
    (hΔ : (b + c) ^ 2 - 4 * a * d = 0) :
    (∀ (d₀ : ℕ+), (d₀ : ℕ) ≤ 2 → ∀ (x : Fin 2 → Matrix (Fin d₀) (Fin d₀) ℂ),
      x ∈ ncZeroLocusAt d₀ {homQuadFreePoly a b c d} → Commute (x 0) (x 1)) ∧
    (a = 0 ∧ d = 0 → ∀ (d₀ : ℕ+) (x : Fin 2 → Matrix (Fin d₀) (Fin d₀) ℂ),
      x ∈ ncZeroLocusAt d₀ {homQuadFreePoly a b c d} → Commute (x 0) (x 1)) ∧
    (a ≠ 0 ∨ d ≠ 0 → ∀ (d₀ : ℕ) [NeZero d₀],
      @topologicalKrullDim {z // z ∈ ncZeroCoordsAt d₀ {homQuadFreePoly a b c d}}
          (@instTopologicalSpaceSubtype _ _
            (affineZariskiTopology ℂ (Fin 2 × Fin d₀ × Fin d₀))) =
        ((d₀ ^ 2 : ℕ) : WithBot ℕ∞) ∧
      @topologicalKrullDim {z // z ∈ commZeroCoordsAt d₀ {homQuadFreePoly a b c d}}
          (@instTopologicalSpaceSubtype _ _
            (affineZariskiTopology ℂ (Fin 2 × Fin d₀ × Fin d₀))) =
        ((d₀ ^ 2 : ℕ) : WithBot ℕ∞)) := by
  refine ⟨fun d₀ hd₀ x hx ↦
      commute_of_mem_ncZeroLocusAt_homQuadFreePoly_disc_zero_of_le_two had hΔ hd₀ hx,
    fun ⟨ha0, hd0⟩ d₀ x hx ↦ ?_,
    fun ha_or_hd d₀ _ ↦
      ⟨topologicalKrullDim_ncZeroCoordsAt_homQuadFreePoly_disc_zero_of_ne_zero
          ha_or_hd had hΔ d₀,
        topologicalKrullDim_commZeroCoordsAt_homQuadFreePoly_disc_zero_of_ne_zero
          ha_or_hd had hΔ d₀⟩⟩
  subst ha0 hd0
  exact commute_of_mem_ncZeroLocusAt_homQuadFreePoly_disc_zero_of_a_eq_zero_d_eq_zero
    had hΔ d₀ hx

/-- Concrete non-vacuity instantiation of `homQuadFreePoly_dim_eq_of_isPrimitiveRoot` for
`X² - Y²` (`(a, b, c, d) = (1, 0, 0, -1)`, `s = 2`, `q = -1`, `n = 2`) at matrix size `d₀ = 2`,
showing the noncommutative zero locus has Zariski Krull dimension `5` while the commutative locus
has dimension `4`. -/
theorem homQuadFreePoly_dim_eq_fin_two_example :
    @topologicalKrullDim {z // z ∈ ncZeroCoordsAt 2 {homQuadFreePoly 1 0 0 (-1)}}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin 2 × Fin 2 × Fin 2))) =
      (5 : WithBot ℕ∞) ∧
    @topologicalKrullDim {z // z ∈ commZeroCoordsAt 2 {homQuadFreePoly 1 0 0 (-1)}}
        (@instTopologicalSpaceSubtype _ _ (affineZariskiTopology ℂ (Fin 2 × Fin 2 × Fin 2))) =
      (4 : WithBot ℕ∞) := by
  have hq : -(2 + 0 - 0 : ℂ) / (2 - 0 + 0) = -1 := by norm_num
  have hprim : IsPrimitiveRoot (-(2 + 0 - 0 : ℂ) / (2 - 0 + 0)) 2 := by
    rw [hq]; exact IsPrimitiveRoot.neg_one 0 (by decide)
  simpa using homQuadFreePoly_dim_eq_of_isPrimitiveRoot (a := 1) (b := 0) (c := 0) (d := -1)
    (s := 2) (d₀ := 2) (n := 2) (by norm_num) (by norm_num) (by norm_num) hprim (by decide)

end MainTheorem

attribute [nolint defsWithUnderscore] homQuadChangeCoeffs linCombPairEquiv homQuadCoordEquiv

end Papers.arxiv_2610_33425
