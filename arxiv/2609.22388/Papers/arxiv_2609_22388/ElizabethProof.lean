module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Parrochia, "Descartes' Circle
   Theorem, Princess Elizabeth, and Spinors", arXiv:2609.22388 (v2),
   https://arxiv.org/abs/2609.22388. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_22388.FirstLetter

import PaperLib.Geometry.Euclidean.DescartesCircle.Spinor
import Mathlib.Tactic

/-!
# Princess Elizabeth's Method and Parrochia's Euclidean Proof via Euclid II.13

This module formalizes Section 3 of Daniel Parrochia's *"Descartes' Circle Theorem, Princess
Elizabeth, and Spinors"* (`arXiv:2609.22388v2`) under standard Lean axioms:

1. **Descartes' Second-Letter Projections via Euclid Book II Proposition 13**:
   - `Papers.«arxiv-2609.22388».descartesProjectionAK` and
     `Papers.«arxiv-2609.22388».descartesProjectionAD`: orthogonal projection formulas
     `AK = (d^2 + d * f + d * x - f * x) / (d + f)` and
     `AD = (d^2 + d * f + d * e - f * e) / (d + f)` derived via `euclid_II_13_AK` and
     `euclid_II_13_AD`.

2. **Parrochia's Right-Triangle Proof and Polynomial Cancellation**:
   - `Papers.«arxiv-2609.22388».parrochiaOmega_eq`,
     `Papers.«arxiv-2609.22388».parrochiaNumerator_eq`, and
     `Papers.«arxiv-2609.22388».parrochiaOmega_fraction`: cancellation of fourth- and third-degree
     monomials in `Ω = 2 * (d^2 + d * e + d * x - e * x - AK * AD)` to
     `N_Ω = 2 * d^2 * f * e + 2 * d^2 * f * x + 2 * d * f^2 * e + 2 * d * f^2 * x
     - 2 * d^2 * e * x - 2 * f^2 * e * x`.
   - `Papers.«arxiv-2609.22388».parrochia_rightTriangle_factorization`,
     `Papers.«arxiv-2609.22388».parrochia_section3_difference_factorization`, and
     `Papers.«arxiv-2609.22388».parrochia_descartes_from_euclid_II_13`: cleared polynomial
     factorizations and full deduction of `EuclideanGeometry.descartesRadiusPoly d e f x = 0` from
     right triangle `BHG`.

3. **Planar Euclid II.13 Proof and Coxeter's Reciprocal/Curvature Identities**:
   - `Papers.«arxiv-2609.22388».parrochia_euclid_II_13_plane`,
     `Papers.«arxiv-2609.22388».parrochia_euclid_II_13_plane_lengths`,
     `Papers.«arxiv-2609.22388».coxeter_reciprocal_identity`, and
     `Papers.«arxiv-2609.22388».coxeter_curvature_identity`: full planar derivation from four
     mutually externally tangent circles in `EuclideanSpace ℝ (Fin 2)` using
     `euclid_elements_II_13_plane`, instantiated on `secondLetterWitness` and
     `secondLetterPlaneCircles_descartes`.

## Source correspondence

- `Appolonius.tex` (`arXiv:2609.22388v2`), Section 3 (lines
  145--369).
-/

@[expose] public section

open scoped EuclideanSpace RealInnerProductSpace

namespace Papers.arxiv_2609_22388

/-- Orthogonal projection length `AK = (d^2 + d * f + d * x - f * x) / (d + f)` from Euclid
Book II Proposition 13 applied to triangle `AHC`. -/
noncomputable def descartesProjectionAK (d f x : ℝ) : ℝ :=
  (d ^ 2 + d * f + d * x - f * x) / (d + f)

/-- Orthogonal projection length `AD = (d^2 + d * f + d * e - f * e) / (d + f)` from Euclid
Book II Proposition 13 applied to triangle `ABC`. -/
noncomputable def descartesProjectionAD (d e f : ℝ) : ℝ :=
  (d ^ 2 + d * f + d * e - f * e) / (d + f)

lemma descartesProjectionAK_def (d f x : ℝ) :
    descartesProjectionAK d f x = (d ^ 2 + d * f + d * x - f * x) / (d + f) :=
  rfl

lemma descartesProjectionAD_def (d e f : ℝ) :
    descartesProjectionAD d e f = (d ^ 2 + d * f + d * e - f * e) / (d + f) :=
  rfl

/-- Euclid Book II Proposition 13 formula for `AK = (HA^2 + AC^2 - HC^2) / (2 * CA)` with
`HA = d + x`, `AC = d + f`, `HC = f + x`. -/
theorem euclid_II_13_AK (d f x : ℝ) (hdf : d + f ≠ 0) :
    ((d + x) ^ 2 + (f + d) ^ 2 - (f + x) ^ 2) / (2 * (d + f)) = descartesProjectionAK d f x := by
  rw [descartesProjectionAK_def]
  field_simp [hdf]
  ring

/-- Euclid Book II Proposition 13 formula for `AD = (BA^2 + AC^2 - BC^2) / (2 * CA)` with
`BA = d + e`, `AC = d + f`, `BC = f + e`. -/
theorem euclid_II_13_AD (d e f : ℝ) (hdf : d + f ≠ 0) :
    ((d + e) ^ 2 + (f + d) ^ 2 - (f + e) ^ 2) / (2 * (d + f)) = descartesProjectionAD d e f := by
  rw [descartesProjectionAD_def]
  field_simp [hdf]
  ring

/-- Reduction of Parrochia's intermediate expression
`Ω = KD^2 + (d + e)^2 - AD^2 + (d + x)^2 - AK^2 - (e + x)^2` to
`2 * (d^2 + d * e + d * x - e * x - AK * AD)` with `KD = AD - AK`. -/
theorem parrochiaOmega_eq (d e f x : ℝ) :
    let AK := descartesProjectionAK d f x
    let AD := descartesProjectionAD d e f
    let KD := AD - AK
    KD ^ 2 + (d + e) ^ 2 - AD ^ 2 + (d + x) ^ 2 - AK ^ 2 - (e + x) ^ 2 =
      2 * (d ^ 2 + d * e + d * x - e * x - AK * AD) := by
  intro AK AD KD
  dsimp only [KD]
  ring

/-- Complete polynomial cancellation of degree-four monomials in Parrochia's cleared numerator
`N_Ω = (d^2 + d * e + d * x - e * x) * (d + f)^2 -
(d^2 + d * f + d * x - f * x) * (d^2 + d * f + d * e - f * e)` to
`2 * d^2 * f * e + 2 * d^2 * f * x + 2 * d * f^2 * e + 2 * d * f^2 * x
- 2 * d^2 * e * x - 2 * f^2 * e * x`. -/
theorem parrochiaNumerator_eq (d e f x : ℝ) :
    (d ^ 2 + d * e + d * x - e * x) * (d + f) ^ 2 -
        (d ^ 2 + d * f + d * x - f * x) * (d ^ 2 + d * f + d * e - f * e) =
      2 * d ^ 2 * f * e + 2 * d ^ 2 * f * x + 2 * d * f ^ 2 * e + 2 * d * f ^ 2 * x -
        2 * d ^ 2 * e * x - 2 * f ^ 2 * e * x := by
  ring

/-- Simplified fractional form of Parrochia's intermediate quantity:
`Ω = (4 * d * f * (d + f) * (e + x) - 4 * (d^2 + f^2) * e * x) / (d + f)^2`. -/
theorem parrochiaOmega_fraction (d e f x : ℝ) (hdf : d + f ≠ 0) :
    let AK := descartesProjectionAK d f x
    let AD := descartesProjectionAD d e f
    let KD := AD - AK
    KD ^ 2 + (d + e) ^ 2 - AD ^ 2 + (d + x) ^ 2 - AK ^ 2 - (e + x) ^ 2 =
      (4 * d * f * (d + f) * (e + x) - 4 * (d ^ 2 + f ^ 2) * e * x) / (d + f) ^ 2 := by
  intro AK AD KD
  rw [parrochiaOmega_eq]
  simp only [descartesProjectionAK_def, descartesProjectionAD_def]
  field_simp [hdf]
  ring

/-- Exact algebraic factorization of Parrochia's cleared right-triangle identity for triangle `BHG`:
with `AK = descartesProjectionAK d f x`, `AD = descartesProjectionAD d e f`,
`BD_sq = (d + e)^2 - AD^2`, `HK_sq = (d + x)^2 - AK^2`, and
`Ω = (AD - AK)^2 + (d + e)^2 - AD^2 + (d + x)^2 - AK^2 - (e + x)^2`, we have
`(d + f)^2 * (Ω^2 - 4 * BD_sq * HK_sq) = 16 * EuclideanGeometry.descartesRadiusPoly d e f x`. -/
theorem parrochia_rightTriangle_factorization (d e f x : ℝ) (hdf : d + f ≠ 0) :
    let AK := descartesProjectionAK d f x
    let AD := descartesProjectionAD d e f
    let BD_sq := (d + e) ^ 2 - AD ^ 2
    let HK_sq := (d + x) ^ 2 - AK ^ 2
    let Ω := (AD - AK) ^ 2 + (d + e) ^ 2 - AD ^ 2 + (d + x) ^ 2 - AK ^ 2 - (e + x) ^ 2
    (d + f) ^ 2 * (Ω ^ 2 - 4 * BD_sq * HK_sq) =
      16 * EuclideanGeometry.descartesRadiusPoly d e f x := by
  intro AK AD BD_sq HK_sq Ω
  simp only [Ω, BD_sq, HK_sq, AK, AD, descartesProjectionAK_def, descartesProjectionAD_def,
    EuclideanGeometry.descartesRadiusPoly_def]
  field_simp [hdf]
  ring

/-- Exact cleared difference factorizations and projection-squared identities:
with `N_Ω = 2 * d^2 * f * e + 2 * d^2 * f * x + 2 * d * f^2 * e + 2 * d * f^2 * x -
2 * d^2 * e * x - 2 * f^2 * e * x`, `BD_sq_cleared = 4 * d * f * e * (d + e + f)`,
`HK_sq_cleared = 4 * d * f * x * (d + f + x)`, and `Ω = (AD - AK)^2 + (d + e)^2 - AD^2 +
(d + x)^2 - AK^2 - (e + x)^2`, when `d + f ≠ 0`:
1. `4 * BD_sq_cleared * HK_sq_cleared - 4 * N_Ω^2 =
   -16 * (d + f)^2 * EuclideanGeometry.descartesRadiusPoly d e f x`;
2. `BD_sq_cleared * HK_sq_cleared - N_Ω^2 =
   -4 * (d + f)^2 * EuclideanGeometry.descartesRadiusPoly d e f x`;
3. `BD_sq_cleared = (d + f)^2 * ((d + e)^2 - descartesProjectionAD d e f ^ 2)` and
   `HK_sq_cleared = (d + f)^2 * ((d + x)^2 - descartesProjectionAK d f x ^ 2)`;
4. `(d + f)^4 * Ω^2 = 4 * N_Ω^2`. -/
theorem parrochia_section3_difference_factorization (d e f x : ℝ) (hdf : d + f ≠ 0) :
    let AK := descartesProjectionAK d f x
    let AD := descartesProjectionAD d e f
    let Ω := (AD - AK) ^ 2 + (d + e) ^ 2 - AD ^ 2 + (d + x) ^ 2 - AK ^ 2 - (e + x) ^ 2
    let N_Ω :=
      2 * d ^ 2 * f * e + 2 * d ^ 2 * f * x + 2 * d * f ^ 2 * e + 2 * d * f ^ 2 * x -
        2 * d ^ 2 * e * x - 2 * f ^ 2 * e * x
    let BD_sq_cleared := 4 * d * f * e * (d + e + f)
    let HK_sq_cleared := 4 * d * f * x * (d + f + x)
    (4 * BD_sq_cleared * HK_sq_cleared - 4 * N_Ω ^ 2 =
        -16 * (d + f) ^ 2 * EuclideanGeometry.descartesRadiusPoly d e f x) ∧
      (BD_sq_cleared * HK_sq_cleared - N_Ω ^ 2 =
        -4 * (d + f) ^ 2 * EuclideanGeometry.descartesRadiusPoly d e f x) ∧
      BD_sq_cleared = (d + f) ^ 2 * ((d + e) ^ 2 - descartesProjectionAD d e f ^ 2) ∧
      HK_sq_cleared = (d + f) ^ 2 * ((d + x) ^ 2 - descartesProjectionAK d f x ^ 2) ∧
      (d + f) ^ 4 * Ω ^ 2 = 4 * N_Ω ^ 2 := by
  intro AK AD Ω N_Ω BD_sq_cleared HK_sq_cleared
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [N_Ω, BD_sq_cleared, HK_sq_cleared]
    rw [EuclideanGeometry.descartesRadiusPoly_def]
    ring
  · dsimp only [N_Ω, BD_sq_cleared, HK_sq_cleared]
    rw [EuclideanGeometry.descartesRadiusPoly_def]
    ring
  · rw [descartesProjectionAD_def]
    field_simp [hdf]
    ring
  · rw [descartesProjectionAK_def]
    field_simp [hdf]
    ring
  · have hω := parrochiaOmega_fraction d e f x hdf
    dsimp only at hω
    have hω' : Ω = 2 * N_Ω / (d + f) ^ 2 := by
      calc Ω = (4 * d * f * (d + f) * (e + x) - 4 * (d ^ 2 + f ^ 2) * e * x) / (d + f) ^ 2 :=
            hω
        _ = 2 * N_Ω / (d + f) ^ 2 := by dsimp only [N_Ω]; ring
    rw [hω']
    field_simp [hdf]
    ring

/-- **Parrochia's Euclidean Proof of Descartes' Circle Theorem via Euclid II.13**: given positive
radii `d, f > 0` (with arbitrary real radii `e, x` and segment lengths `BD, HK`) such that
`BD^2 = (d + e)^2 - descartesProjectionAD d e f ^ 2`,
`HK^2 = (d + x)^2 - descartesProjectionAK d f x ^ 2`, and the Pythagorean relation
`(descartesProjectionAK d f x - descartesProjectionAD d e f)^2 + (BD - HK)^2 = (e + x)^2` holds on
right triangle `BHG`, the four radii satisfy Descartes' quartic polynomial equation
`EuclideanGeometry.descartesRadiusPoly d e f x = 0`. -/
theorem parrochia_descartes_from_euclid_II_13 {d e f x BD HK : ℝ}
    (hd : 0 < d) (hf : 0 < f)
    (hBD : BD ^ 2 = (d + e) ^ 2 - descartesProjectionAD d e f ^ 2)
    (hHK : HK ^ 2 = (d + x) ^ 2 - descartesProjectionAK d f x ^ 2)
    (hBHG : (descartesProjectionAK d f x - descartesProjectionAD d e f) ^ 2 + (BD - HK) ^ 2 =
      (e + x) ^ 2) :
    EuclideanGeometry.descartesRadiusPoly d e f x = 0 := by
  set AK := descartesProjectionAK d f x
  set AD := descartesProjectionAD d e f
  set Ω := (AD - AK) ^ 2 + (d + e) ^ 2 - AD ^ 2 + (d + x) ^ 2 - AK ^ 2 - (e + x) ^ 2
  have h2BDHK : 2 * BD * HK = Ω := by
    have hdiff_sq : (AD - AK) ^ 2 = (AK - AD) ^ 2 := by ring
    linear_combination hBD + hHK + hdiff_sq - hBHG
  have hsq : Ω ^ 2 - 4 * BD ^ 2 * HK ^ 2 = 0 := by
    calc Ω ^ 2 - 4 * BD ^ 2 * HK ^ 2
      _ = (2 * BD * HK) ^ 2 - 4 * BD ^ 2 * HK ^ 2 := by rw [h2BDHK]
      _ = 0 := by ring
  have hdf : d + f ≠ 0 := (add_pos hd hf).ne'
  have hfac := parrochia_rightTriangle_factorization d e f x hdf
  dsimp only at hfac
  rw [← hBD, ← hHK, hsq, mul_zero] at hfac
  exact (mul_eq_zero.mp hfac.symm).resolve_left (by norm_num)

/-- Coxeter's reciprocal-square identity deduced directly from
`EuclideanGeometry.descartesRadiusPoly d e f x = 0` for nonzero radii `d, e, f, x`. -/
theorem coxeter_reciprocal_identity {d e f x : ℝ}
    (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0) (hx : x ≠ 0)
    (hpoly : EuclideanGeometry.descartesRadiusPoly d e f x = 0) :
    1 / d ^ 2 + 1 / e ^ 2 + 1 / f ^ 2 + 1 / x ^ 2 =
      2 / (e * f) + 2 / (f * d) + 2 / (d * e) + 2 / (d * x) + 2 / (e * x) + 2 / (f * x) := by
  rw [EuclideanGeometry.descartesRadiusPoly_def] at hpoly
  field_simp [hd, he, hf, hx]
  linear_combination hpoly

/-- Coxeter's curvature identity `(κ₁ + κ₂ + κ₃ + κ₄)^2 = 2 * (κ₁^2 + κ₂^2 + κ₃^2 + κ₄^2)`
deduced directly from `EuclideanGeometry.descartesRadiusPoly d e f x = 0` via curvatures
`κ₁ = 1 / d, κ₂ = 1 / e, κ₃ = 1 / f, κ₄ = 1 / x`. -/
theorem coxeter_curvature_identity {d e f x : ℝ}
    (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0) (hx : x ≠ 0)
    (hpoly : EuclideanGeometry.descartesRadiusPoly d e f x = 0) :
    (1 / d + 1 / e + 1 / f + 1 / x) ^ 2 =
      2 * ((1 / d) ^ 2 + (1 / e) ^ 2 + (1 / f) ^ 2 + (1 / x) ^ 2) := by
  have hrec := coxeter_reciprocal_identity hd he hf hx hpoly
  field_simp [hd, he, hf, hx] at hrec ⊢
  linear_combination -hrec

/-- Geometric Descartes circle theorem for four mutually externally tangent circles in the plane
(bridging `EuclideanGeometry.descartes_circle_theorem` and showing equivalence with
`EuclideanGeometry.descartesRadiusPoly`). -/
theorem geometric_descartes_radii_equation (c : Fin 4 → EuclideanGeometry.Sphere ℂ)
    (hr : ∀ j, 0 < (c j).radius)
    (htan : ∀ j k, j ≠ k → (c j).IsExtTangent (c k)) :
    EuclideanGeometry.descartesRadiusPoly (c 0).radius (c 1).radius (c 2).radius (c 3).radius =
      0 := by
  have hcurv := EuclideanGeometry.descartes_circle_theorem c hr htan
  rw [EuclideanGeometry.descartesRadiusPoly_def]
  have h0 := (hr 0).ne'
  have h1 := (hr 1).ne'
  have h2 := (hr 2).ne'
  have h3 := (hr 3).ne'
  field_simp [h0, h1, h2, h3] at hcurv
  linear_combination -hcurv

/-- Concrete non-degenerate rational instantiation of `parrochia_descartes_from_euclid_II_13` on
`(d, e, f, x) = (1, 2, 3, 6 / 23)` with `BD = 3` and `HK = 21 / 23`, showing that all hypotheses on
`AK`, `AD`, `BD`, `HK`, and right triangle `BHG` hold jointly by pure rational arithmetic and yield
`EuclideanGeometry.descartesRadiusPoly 1 2 3 (6 / 23) = 0`. -/
theorem secondLetterWitness : EuclideanGeometry.descartesRadiusPoly 1 2 3 (6 / 23) = 0 := by
  refine parrochia_descartes_from_euclid_II_13 (BD := 3) (HK := 21 / 23)
    (by norm_num) (by norm_num) ?_ ?_ ?_
  · rw [descartesProjectionAD_def]; norm_num
  · rw [descartesProjectionAK_def]; norm_num
  · rw [descartesProjectionAK_def, descartesProjectionAD_def]; norm_num

/-- **Geometric Second-Letter / Parrochia Proof via Euclid Book II Proposition 13**:
given four mutually externally tangent circles `cA, cB, cC, cH` in `EuclideanSpace ℝ (Fin 2)` with
radii `d, e, f, x` (`0 < d`, `0 < f`), let `D = lineProj A C B`, `K = lineProj A C H`, and
`G = perpLineProj A C B H` be the orthogonal projections of `B` onto `AC`, `H` onto `AC`, and `H`
onto `BD`, with signed projections `AD_s, AK_s, BD_s, HK_s`. Then:
1. `BD ⟂ AC`, `HK ⟂ AC`, and `HG ⟂ BD`;
2. Euclid Book II Proposition 13 (`euclid_elements_II_13_plane`) gives
   `AK_s = descartesProjectionAK d f x` and `AD_s = descartesProjectionAD d e f`;
3. right triangles `ABD`, `AHK`, and `BHG` satisfy
   `BD_s ^ 2 = (d + e) ^ 2 - descartesProjectionAD d e f ^ 2`,
   `HK_s ^ 2 = (d + x) ^ 2 - descartesProjectionAK d f x ^ 2`, and
   `(AK_s - AD_s) ^ 2 + (BD_s - HK_s) ^ 2 = (e + x) ^ 2`;
4. `parrochia_descartes_from_euclid_II_13` concludes
   `EuclideanGeometry.descartesRadiusPoly d e f x = 0`. -/
theorem parrochia_euclid_II_13_plane
    (cA cB cC cH : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)))
    (hd : 0 < cA.radius) (hf : 0 < cC.radius)
    (hAB : cA.IsExtTangent cB) (hBC : cB.IsExtTangent cC) (hCA : cC.IsExtTangent cA)
    (hAH : cA.IsExtTangent cH) (hBH : cB.IsExtTangent cH) (hCH : cC.IsExtTangent cH) :
    let A := cA.center
    let B := cB.center
    let C := cC.center
    let H := cH.center
    let D := lineProj A C B
    let K := lineProj A C H
    let G := perpLineProj A C B H
    let d := cA.radius
    let e := cB.radius
    let f := cC.radius
    let x := cH.radius
    let AD_s := ⟪B - A, lineUnit A C⟫
    let AK_s := ⟪H - A, lineUnit A C⟫
    let BD_s := ⟪B - A, lineNormal A C⟫
    let HK_s := ⟪H - A, lineNormal A C⟫
    (⟪B - D, C - A⟫ = 0 ∧ ⟪H - K, C - A⟫ = 0 ∧ ⟪H - G, B - D⟫ = 0) ∧
    (AK_s = descartesProjectionAK d f x ∧ AD_s = descartesProjectionAD d e f) ∧
    (BD_s ^ 2 = (d + e) ^ 2 - descartesProjectionAD d e f ^ 2 ∧
      HK_s ^ 2 = (d + x) ^ 2 - descartesProjectionAK d f x ^ 2 ∧
      (descartesProjectionAK d f x - descartesProjectionAD d e f) ^ 2 +
        (BD_s - HK_s) ^ 2 = (e + x) ^ 2) ∧
    EuclideanGeometry.descartesRadiusPoly d e f x = 0 := by
  intro A B C H D K G d e f x AD_s AK_s BD_s HK_s
  have hAC_dist : dist A C = d + f := by
    rw [EuclideanGeometry.Sphere.isExtTangent_iff_dist_center] at hCA
    dsimp only [A, C, d, f]
    rw [dist_comm, add_comm]; exact hCA.1
  have hAB_dist : dist A B = d + e := by
    rw [EuclideanGeometry.Sphere.isExtTangent_iff_dist_center] at hAB; exact hAB.1
  have hBC_dist : dist B C = e + f := by
    rw [EuclideanGeometry.Sphere.isExtTangent_iff_dist_center] at hBC; exact hBC.1
  have hAH_dist : dist A H = d + x := by
    rw [EuclideanGeometry.Sphere.isExtTangent_iff_dist_center] at hAH; exact hAH.1
  have hBH_dist : dist B H = e + x := by
    rw [EuclideanGeometry.Sphere.isExtTangent_iff_dist_center] at hBH; exact hBH.1
  have hCH_dist : dist C H = f + x := by
    rw [EuclideanGeometry.Sphere.isExtTangent_iff_dist_center] at hCH; exact hCH.1
  have hAC : A ≠ C := dist_ne_zero.mp (by linarith)
  have horth : ⟪B - D, C - A⟫ = 0 ∧ ⟪H - K, C - A⟫ = 0 ∧ ⟪H - G, B - D⟫ = 0 :=
    ⟨inner_sub_lineProj hAC B, inner_sub_lineProj hAC H, inner_sub_perpLineProj hAC B H⟩
  have hA0 : A - A = 0 := sub_self A
  have hA0u : ⟪A - A, lineUnit A C⟫ = 0 := by rw [hA0, inner_zero_left]
  have hA0v : ⟪A - A, lineNormal A C⟫ = 0 := by rw [hA0, inner_zero_left]
  have hdf : d + f ≠ 0 := (add_pos hd hf).ne'
  have hAK : AK_s = descartesProjectionAK d f x := by
    rw [← euclid_II_13_AK d f x hdf]
    have heuc := euclid_elements_II_13_plane (P := H) hAC
    rw [dist_comm H C, hCH_dist, dist_comm H A, hAH_dist, hAC_dist] at heuc
    field_simp [hdf]
    dsimp only [AK_s]
    linarith
  have hAD : AD_s = descartesProjectionAD d e f := by
    rw [← euclid_II_13_AD d e f hdf]
    have heuc := euclid_elements_II_13_plane (P := B) hAC
    rw [hBC_dist, dist_comm B A, hAB_dist, hAC_dist] at heuc
    field_simp [hdf]
    dsimp only [AD_s]
    linarith
  have hAB_sq : (d + e) ^ 2 = AD_s ^ 2 + BD_s ^ 2 := by
    have hfr := dist_sq_eq_frame_coords hAC A B
    rw [hAB_dist, hA0u, hA0v] at hfr
    dsimp only [AD_s, BD_s] at hfr ⊢
    linear_combination hfr
  have hAH_sq : (d + x) ^ 2 = AK_s ^ 2 + HK_s ^ 2 := by
    have hfr := dist_sq_eq_frame_coords hAC A H
    rw [hAH_dist, hA0u, hA0v] at hfr
    dsimp only [AK_s, HK_s] at hfr ⊢
    linear_combination hfr
  have hBD_sq : BD_s ^ 2 = (d + e) ^ 2 - descartesProjectionAD d e f ^ 2 := by
    rw [← hAD]; linarith
  have hHK_sq : HK_s ^ 2 = (d + x) ^ 2 - descartesProjectionAK d f x ^ 2 := by
    rw [← hAK]; linarith
  have hBHG : (descartesProjectionAK d f x - descartesProjectionAD d e f) ^ 2 +
      (BD_s - HK_s) ^ 2 = (e + x) ^ 2 := by
    have hfr := dist_sq_eq_frame_coords hAC B H
    rw [hBH_dist] at hfr
    have hAK' : ⟪H - A, lineUnit A C⟫ = descartesProjectionAK d f x := hAK
    have hAD' : ⟪B - A, lineUnit A C⟫ = descartesProjectionAD d e f := hAD
    rw [hAK', hAD'] at hfr
    change (e + x) ^ 2 =
      (descartesProjectionAD d e f - descartesProjectionAK d f x) ^ 2 + (BD_s - HK_s) ^ 2 at hfr
    linear_combination -hfr
  exact ⟨horth, ⟨hAK, hAD⟩, ⟨hBD_sq, hHK_sq, hBHG⟩,
    parrochia_descartes_from_euclid_II_13 hd hf hBD_sq hHK_sq hBHG⟩

/-- Unsigned Euclidean segment-length specialization of `parrochia_euclid_II_13_plane` when `B`
and `H` lie on the same half-plane relative to `AC` with acute angles at `A` (`0 ≤ AD_s, AK_s,
BD_s, HK_s`): literal Euclidean segment lengths `AD = dist A D`, `AK = dist A K`,
`BD = dist B D`, and `HK = dist H K` satisfy all right-triangle and Euclid II.13 projection
identities. -/
theorem parrochia_euclid_II_13_plane_lengths
    (cA cB cC cH : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)))
    (hd : 0 < cA.radius) (hf : 0 < cC.radius)
    (hAB : cA.IsExtTangent cB) (hBC : cB.IsExtTangent cC) (hCA : cC.IsExtTangent cA)
    (hAH : cA.IsExtTangent cH) (hBH : cB.IsExtTangent cH) (hCH : cC.IsExtTangent cH)
    (hAD_nn : 0 ≤ ⟪cB.center - cA.center, lineUnit cA.center cC.center⟫)
    (hAK_nn : 0 ≤ ⟪cH.center - cA.center, lineUnit cA.center cC.center⟫)
    (hBD_nn : 0 ≤ ⟪cB.center - cA.center, lineNormal cA.center cC.center⟫)
    (hHK_nn : 0 ≤ ⟪cH.center - cA.center, lineNormal cA.center cC.center⟫) :
    let A := cA.center
    let B := cB.center
    let C := cC.center
    let H := cH.center
    let D := lineProj A C B
    let K := lineProj A C H
    let d := cA.radius
    let e := cB.radius
    let f := cC.radius
    let x := cH.radius
    dist A K = descartesProjectionAK d f x ∧
      dist A D = descartesProjectionAD d e f ∧
      dist B D ^ 2 = (d + e) ^ 2 - dist A D ^ 2 ∧
      dist H K ^ 2 = (d + x) ^ 2 - dist A K ^ 2 ∧
      (dist A K - dist A D) ^ 2 + (dist B D - dist H K) ^ 2 = (e + x) ^ 2 ∧
      EuclideanGeometry.descartesRadiusPoly d e f x = 0 := by
  intro A B C H D K d e f x
  have hAC_dist : dist A C = d + f := by
    rw [EuclideanGeometry.Sphere.isExtTangent_iff_dist_center] at hCA
    dsimp only [A, C, d, f]
    rw [dist_comm, add_comm]; exact hCA.1
  have hAC : A ≠ C := dist_ne_zero.mp (by linarith)
  have hp := parrochia_euclid_II_13_plane cA cB cC cH hd hf hAB hBC hCA hAH hBH hCH
  dsimp only at hp
  have hAK_eq : dist A K = descartesProjectionAK d f x :=
    (dist_lineProj_eq hAC H hAK_nn).trans hp.2.1.1
  have hAD_eq : dist A D = descartesProjectionAD d e f :=
    (dist_lineProj_eq hAC B hAD_nn).trans hp.2.1.2
  have hBD_eq : dist B D = ⟪B - A, lineNormal A C⟫ := dist_sub_lineProj_eq hAC B hBD_nn
  have hHK_eq : dist H K = ⟪H - A, lineNormal A C⟫ := dist_sub_lineProj_eq hAC H hHK_nn
  refine ⟨hAK_eq, hAD_eq, ?_, ?_, ?_, hp.2.2.2⟩
  · rw [hAD_eq, hBD_eq]; exact hp.2.2.1.1
  · rw [hAK_eq, hHK_eq]; exact hp.2.2.1.2.1
  · rw [hAK_eq, hAD_eq, hBD_eq, hHK_eq]; exact hp.2.2.1.2.2

/-- Applying `parrochia_euclid_II_13_plane` directly to `secondLetterPlaneCircles` recovers
`EuclideanGeometry.descartesRadiusPoly 1 2 3 (6 / 23) = 0`. -/
theorem secondLetterPlaneCircles_descartes :
    EuclideanGeometry.descartesRadiusPoly
      (secondLetterPlaneCircles 0).radius (secondLetterPlaneCircles 1).radius
      (secondLetterPlaneCircles 2).radius (secondLetterPlaneCircles 3).radius = 0 :=
  (parrochia_euclid_II_13_plane (secondLetterPlaneCircles 0) (secondLetterPlaneCircles 1)
    (secondLetterPlaneCircles 2) (secondLetterPlaneCircles 3)
    (by simp) (by simp)
    (secondLetterPlaneCircles_isExtTangent 0 1 (by decide))
    (secondLetterPlaneCircles_isExtTangent 1 2 (by decide))
    (secondLetterPlaneCircles_isExtTangent 2 0 (by decide))
    (secondLetterPlaneCircles_isExtTangent 0 3 (by decide))
    (secondLetterPlaneCircles_isExtTangent 1 3 (by decide))
    (secondLetterPlaneCircles_isExtTangent 2 3 (by decide))).2.2.2

/-- Counterexample establishing both cleared-denominator and polynomial-divisibility inequalities:
1. On the mutually externally tangent four-circle configuration `secondLetterPlaneCircles`
   (`(d, e, f, x) = (1, 2, 3, 6 / 23)`), `(d + f)^4 * Ω^2 = 4 * N_Ω^2 ≠ N_Ω^2`,
   `4 * BD_sq_cleared * HK_sq_cleared ≠ N_Ω^2`, and
   `BD_sq_cleared * HK_sq_cleared ≠`
   `(d^2 * f * (e + x) + d * f^2 * (e + x) - (d^2 + f^2) * e * x)^2`;
2. On the mutually externally tangent outer triple `(d, e, f) = (2, 1, 3)` (radii of
   `secondLetterPlaneCircles 1, 0, 2`) and positive test radius `x = 1`, `d^2 * f^2` does not
   divide `BD_sq_cleared * HK_sq_cleared - N_Ω^2 =
   -4 * (d + f)^2 * EuclideanGeometry.descartesRadiusPoly d e f x` (whose common factor is
   `(d + f)^2` rather than `d^2 * f^2`). -/
theorem parrochia_section3_factor_counterexample :
    let d₀ := (secondLetterPlaneCircles 0).radius
    let e₀ := (secondLetterPlaneCircles 1).radius
    let f₀ := (secondLetterPlaneCircles 2).radius
    let x₀ := (secondLetterPlaneCircles 3).radius
    let AK₀ := descartesProjectionAK d₀ f₀ x₀
    let AD₀ := descartesProjectionAD d₀ e₀ f₀
    let Ω₀ := (AD₀ - AK₀) ^ 2 + (d₀ + e₀) ^ 2 - AD₀ ^ 2 + (d₀ + x₀) ^ 2 - AK₀ ^ 2 - (e₀ + x₀) ^ 2
    let N₀ : ℝ :=
      2 * d₀ ^ 2 * f₀ * e₀ + 2 * d₀ ^ 2 * f₀ * x₀ + 2 * d₀ * f₀ ^ 2 * e₀ +
        2 * d₀ * f₀ ^ 2 * x₀ - 2 * d₀ ^ 2 * e₀ * x₀ - 2 * f₀ ^ 2 * e₀ * x₀
    let BD₀ := 4 * d₀ * f₀ * e₀ * (d₀ + e₀ + f₀)
    let HK₀ := 4 * d₀ * f₀ * x₀ * (d₀ + f₀ + x₀)
    let d : ℤ := 2
    let e : ℤ := 1
    let f : ℤ := 3
    let x : ℤ := 1
    let poly : ℤ :=
      d ^ 2 * e ^ 2 * f ^ 2 + d ^ 2 * e ^ 2 * x ^ 2 + d ^ 2 * f ^ 2 * x ^ 2 +
        e ^ 2 * f ^ 2 * x ^ 2 - 2 * d * e * f ^ 2 * x ^ 2 - 2 * d * e ^ 2 * f ^ 2 * x -
        2 * d * e ^ 2 * f * x ^ 2 - 2 * d ^ 2 * e * f ^ 2 * x - 2 * d ^ 2 * e * f * x ^ 2 -
        2 * d ^ 2 * e ^ 2 * f * x
    (∀ j k, j ≠ k → (secondLetterPlaneCircles j).IsExtTangent (secondLetterPlaneCircles k)) ∧
      (d₀ + f₀) ^ 4 * Ω₀ ^ 2 = 4 * N₀ ^ 2 ∧
      (d₀ + f₀) ^ 4 * Ω₀ ^ 2 ≠ N₀ ^ 2 ∧
      4 * BD₀ * HK₀ ≠ N₀ ^ 2 ∧
      BD₀ * HK₀ ≠ (d₀ ^ 2 * f₀ * (e₀ + x₀) + d₀ * f₀ ^ 2 * (e₀ + x₀) -
        (d₀ ^ 2 + f₀ ^ 2) * e₀ * x₀) ^ 2 ∧
      ¬ ((d ^ 2 * f ^ 2 : ℤ) ∣ -4 * (d + f) ^ 2 * poly) := by
  refine ⟨secondLetterPlaneCircles_isExtTangent, ?_, ?_, ?_, ?_, by decide⟩
  · simpa using (parrochia_section3_difference_factorization 1 2 3 (6 / 23) (by norm_num)).2.2.2.2
  · simp [descartesProjectionAK_def, descartesProjectionAD_def]
    norm_num
  · simp
    norm_num
  · simp
    norm_num

end Papers.arxiv_2609_22388
