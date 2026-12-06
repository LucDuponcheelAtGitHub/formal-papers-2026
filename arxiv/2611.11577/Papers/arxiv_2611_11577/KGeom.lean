module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Levit, "No regular icosahedron has
   a rational point on every face: a proof checked in Lean", arXiv:2611.11577 (v1),
   https://arxiv.org/abs/2611.11577v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_11577.Defs
public import Papers.arxiv_2611_11577.Geometry
public import Papers.arxiv_2611_11577.Frames
public import Papers.arxiv_2611_11577.KCheck
public import Papers.arxiv_2611_11577.KSound
public import Papers.arxiv_2611_11577.CertAll

import Mathlib.Tactic

/-!
# Geometric Soundness of the Certificate Tree Checkers

Bridges the natural-number kernel checker arithmetic in `KCheck.lean` and `KSound.lean` to the
chart frames `Fr_c(u, v)` and separating families `M_r(σ, t)`, `M_c(X₀, Y₀, D z)`, proving
soundness of `checkTreeR` and `checkTreeC` and deducing Theorem `thm:cert`.

## Main declarations

- `Papers.arxiv_2611_11577.evVec3_normConj`, `evVec3_faceVert`, `evVec3_applyChartT`,
  `phaseXYZ_spec`: coordinate and Pythagorean phase bridges.
- `Papers.arxiv_2611_11577.InCellUV`, `InCellT`, `inCellUV_root`, `inCellT_root`,
  `inCellUV_split`, `inCellT_split`: dyadic cell parametrization and subdivision lemmas.
- `Papers.arxiv_2611_11577.evalPolyVec_qPolyVecFast`, `evalPoly1Vec_mrPolyVec`,
  `evalPolyVec_qPolyVecFast_applyChartT`: exact polynomial identities for `qPolyVecFast` and
  `mrPolyVec`.
- `Papers.arxiv_2611_11577.checkTreeR_sound`, `checkL1_sound`, `checkL1Half_sound`,
  `checkTreeC_sound`: soundness of the real and complex certificate tree checkers.
- `Papers.arxiv_2611_11577.certificates_R`, `certificates_C`: Theorem `thm:cert`.

## Source correspondence

- `icosahedron-rational-faces-en.tex`, Theorem `thm:cert` and
  Sections 4.2–4.4 (`arXiv:2611.11577v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2611_11577

open Matrix

/-! ### Coordinate and Phase Bridges -/

private def zphiToPair (x : ZPhi) : ℤ × ℤ :=
  ((x.ap : ℤ) - x.am, (x.bp : ℤ) - x.bm)

private def vec3Coord (v : Vec3) (r : Fin 3) : ZPhi :=
  match r with
  | 0 => v.x
  | 1 => v.y
  | 2 => v.z

private theorem evVec3_coord (v : Vec3) (r : Fin 3) :
    evVec3 v r = ev (zphiToPair (vec3Coord v r)) := by
  fin_cases r <;> simp [evVec3_apply, vec3Coord, zphiToPair]

/-- Evaluating `normConj i` in `ℝ^3` yields the conjugate normal `normalConj i`. -/
theorem evVec3_normConj (i : Fin 10) : evVec3 (normConj i.val) = normalConj i := by
  have hcode : ∀ (i : Fin 10) (r : Fin 3),
      zphiToPair (vec3Coord (normConj i.val) r) = normalConjCode i r := by
    simp only [normalConjCode_apply, normalCode_def, conjCode_apply]
    decide
  ext r
  rw [evVec3_coord, normalConj_apply, hcode i r]

/-- Evaluating `faceVert i k` in `ℝ^3` yields the face vertex `vertex (faceIdx i k)`. -/
theorem evVec3_faceVert (i : Fin 10) (k : Fin 3) :
    evVec3 (faceVert i.val k.val) = vertex (faceIdx (Fin.castAdd 10 i) k) := by
  have hcode : ∀ (i : Fin 10) (k : Fin 3) (r : Fin 3),
      zphiToPair (vec3Coord (faceVert i.val k.val) r) =
        vtxCode (faceIdx (Fin.castAdd 10 i) k) r := by
    simp only [vtxCode_def, faceIdx_def]
    decide
  ext r
  rw [evVec3_coord, vertex_apply, hcode i k r]

private theorem applyChartT_eq_0 (v : Vec3) : applyChartT 0 v = v := rfl
private theorem applyChartT_eq_1 (v : Vec3) :
    applyChartT 1 v = ⟨v.x, ZPhi.neg v.y, ZPhi.neg v.z⟩ := rfl
private theorem applyChartT_eq_2 (v : Vec3) : applyChartT 2 v = ⟨v.y, v.z, v.x⟩ := rfl
private theorem applyChartT_eq_3 (v : Vec3) :
    applyChartT 3 v = ⟨v.y, ZPhi.neg v.z, ZPhi.neg v.x⟩ := rfl
private theorem applyChartT_eq_4 (v : Vec3) : applyChartT 4 v = ⟨v.z, v.x, v.y⟩ := rfl
private theorem applyChartT_eq_5 (v : Vec3) :
    applyChartT 5 v = ⟨v.z, ZPhi.neg v.x, ZPhi.neg v.y⟩ := rfl

/-- Evaluating `applyChartT c v` in `ℝ^3` applies `(chartP c)ᵀ` to `evVec3 v`. -/
theorem evVec3_applyChartT (c : Fin 6) (v : Vec3) :
    evVec3 (applyChartT c.val v) = (chartP c)ᵀ *ᵥ evVec3 v := by
  fin_cases c
  · change evVec3 (applyChartT 0 v) = (chartP 0)ᵀ *ᵥ evVec3 v
    rw [applyChartT_eq_0, evVec3_apply]
    ext r; fin_cases r <;> simp [chartP_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · change evVec3 (applyChartT 1 v) = (chartP 1)ᵀ *ᵥ evVec3 v
    rw [applyChartT_eq_1, evVec3_apply, evVec3_apply, evZPhi_neg, evZPhi_neg]
    ext r; fin_cases r <;> simp [chartP_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · change evVec3 (applyChartT 2 v) = (chartP 2)ᵀ *ᵥ evVec3 v
    rw [applyChartT_eq_2, evVec3_apply, evVec3_apply]
    ext r; fin_cases r <;> simp [chartP_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · change evVec3 (applyChartT 3 v) = (chartP 3)ᵀ *ᵥ evVec3 v
    rw [applyChartT_eq_3, evVec3_apply, evVec3_apply, evZPhi_neg, evZPhi_neg]
    ext r; fin_cases r <;> simp [chartP_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · change evVec3 (applyChartT 4 v) = (chartP 4)ᵀ *ᵥ evVec3 v
    rw [applyChartT_eq_4, evVec3_apply, evVec3_apply]
    ext r; fin_cases r <;> simp [chartP_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · change evVec3 (applyChartT 5 v) = (chartP 5)ᵀ *ᵥ evVec3 v
    rw [applyChartT_eq_5, evVec3_apply, evVec3_apply, evZPhi_neg, evZPhi_neg]
    ext r; fin_cases r <;> simp [chartP_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Every entry `p : Fin 16` of `phaseXYZ` gives a positive Pythagorean triple
`(X⁺ - X⁻, Y, D)`. -/
theorem phaseXYZ_spec (p : Fin 16) :
    let (xp, xm, y, d) := phaseXYZ p.val
    0 < (d : ℝ) ∧ ((xp : ℝ) - (xm : ℝ)) ^ 2 + (y : ℝ) ^ 2 = (d : ℝ) ^ 2 := by
  have hd : ∀ p : Fin 16, 0 < (phaseXYZ p.val).2.2.2 := by decide
  have hsq : ∀ p : Fin 16,
      (((phaseXYZ p.val).1 : ℤ) - (phaseXYZ p.val).2.1) ^ 2 + ((phaseXYZ p.val).2.2.1 : ℤ) ^ 2 =
        ((phaseXYZ p.val).2.2.2 : ℤ) ^ 2 := by
    decide
  dsimp only
  refine ⟨?_, ?_⟩
  · exact_mod_cast hd p
  · exact_mod_cast hsq p

/-! ### Cell Parametrization Predicates and Splitting Lemmas -/

/-- Parametrization predicate placing `(u, v)` in the dyadic square cell `(m, j, k)` with
local coordinates `(s, t) ∈ [-1, 1]^2`. -/
def InCellUV (m j k : ℕ) (u v s t : ℝ) : Prop :=
  u = ((2 * j + 1 - (2 ^ m : ℝ)) + s) / (2 ^ (m + 1) : ℝ) ∧
    v = ((2 * k + 1 - (2 ^ m : ℝ)) + t) / (2 ^ (m + 1) : ℝ) ∧ |s| ≤ 1 ∧ |t| ≤ 1

/-- Equivalence unfolding `InCellUV`. -/
@[simp]
theorem inCellUV_iff (m j k : ℕ) (u v s t : ℝ) :
    InCellUV m j k u v s t ↔
      u = ((2 * j + 1 - (2 ^ m : ℝ)) + s) / (2 ^ (m + 1) : ℝ) ∧
        v = ((2 * k + 1 - (2 ^ m : ℝ)) + t) / (2 ^ (m + 1) : ℝ) ∧ |s| ≤ 1 ∧ |t| ≤ 1 := by
  unfold InCellUV
  rfl

/-- Parametrization predicate placing `x` in the dyadic interval `(mt, jt)` with local
coordinate `τ ∈ [-1, 1]`. -/
def InCellT (mt jt : ℕ) (x τ : ℝ) : Prop :=
  x = ((2 * jt + 1 - (2 ^ mt : ℝ)) + τ) / (2 ^ mt : ℝ) ∧ |τ| ≤ 1

/-- Equivalence unfolding `InCellT`. -/
@[simp]
theorem inCellT_iff (mt jt : ℕ) (x τ : ℝ) :
    InCellT mt jt x τ ↔
      x = ((2 * jt + 1 - (2 ^ mt : ℝ)) + τ) / (2 ^ mt : ℝ) ∧ |τ| ≤ 1 := by
  unfold InCellT
  rfl

/-- Root cell `(0, 0, 0)` covers `[-1/2, 1/2]^2`. -/
theorem inCellUV_root {u v : ℝ} (hu : |u| ≤ 1 / 2) (hv : |v| ≤ 1 / 2) :
    InCellUV 0 0 0 u v (2 * u) (2 * v) := by
  rw [inCellUV_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith

/-- Root interval `(0, 0)` covers `[-1, 1]`. -/
theorem inCellT_root {t : ℝ} (ht : |t| ≤ 1) : InCellT 0 0 t t := by
  rw [inCellT_iff]
  refine ⟨?_, ht⟩
  norm_num

/-- Subdivision of a `(u, v)` cell into its four quadrant subcells. -/
theorem inCellUV_split {m j k : ℕ} {u v s t : ℝ} (h : InCellUV m j k u v s t) :
    (∃ s' t', InCellUV (m + 1) (2 * j) (2 * k) u v s' t') ∨
    (∃ s' t', InCellUV (m + 1) (2 * j) (2 * k + 1) u v s' t') ∨
    (∃ s' t', InCellUV (m + 1) (2 * j + 1) (2 * k) u v s' t') ∨
    (∃ s' t', InCellUV (m + 1) (2 * j + 1) (2 * k + 1) u v s' t') := by
  rw [inCellUV_iff] at h
  rcases h with ⟨hu, hv, hs, ht⟩
  rcases abs_le.mp hs with ⟨hs_lo, hs_hi⟩
  rcases abs_le.mp ht with ⟨ht_lo, ht_hi⟩
  have h2m : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by ring
  have h2m2 : (2 : ℝ) ^ (m + 2) = 2 * (2 : ℝ) ^ (m + 1) := by ring
  have hpow_ne : (2 : ℝ) ^ (m + 1) ≠ 0 := by positivity
  by_cases hs0 : s ≤ 0
  · by_cases ht0 : t ≤ 0
    · refine Or.inl ⟨2 * s + 1, 2 * t + 1, ?_⟩
      rw [inCellUV_iff]
      refine ⟨?_, ?_, abs_le.mpr ⟨by linarith, by linarith⟩,
        abs_le.mpr ⟨by linarith, by linarith⟩⟩
      · rw [hu, h2m2, h2m]
        push_cast
        field_simp [hpow_ne]
        ring
      · rw [hv, h2m2, h2m]
        push_cast
        field_simp [hpow_ne]
        ring
    · have ht0' : 0 ≤ t := le_of_not_ge ht0
      refine Or.inr (Or.inl ⟨2 * s + 1, 2 * t - 1, ?_⟩)
      rw [inCellUV_iff]
      refine ⟨?_, ?_, abs_le.mpr ⟨by linarith, by linarith⟩,
        abs_le.mpr ⟨by linarith, by linarith⟩⟩
      · rw [hu, h2m2, h2m]
        push_cast
        field_simp [hpow_ne]
        ring
      · rw [hv, h2m2, h2m]
        push_cast
        field_simp [hpow_ne]
        ring
  · have hs0' : 0 ≤ s := le_of_not_ge hs0
    by_cases ht0 : t ≤ 0
    · refine Or.inr (Or.inr (Or.inl ⟨2 * s - 1, 2 * t + 1, ?_⟩))
      rw [inCellUV_iff]
      refine ⟨?_, ?_, abs_le.mpr ⟨by linarith, by linarith⟩,
        abs_le.mpr ⟨by linarith, by linarith⟩⟩
      · rw [hu, h2m2, h2m]
        push_cast
        field_simp [hpow_ne]
        ring
      · rw [hv, h2m2, h2m]
        push_cast
        field_simp [hpow_ne]
        ring
    · have ht0' : 0 ≤ t := le_of_not_ge ht0
      refine Or.inr (Or.inr (Or.inr ⟨2 * s - 1, 2 * t - 1, ?_⟩))
      rw [inCellUV_iff]
      refine ⟨?_, ?_, abs_le.mpr ⟨by linarith, by linarith⟩,
        abs_le.mpr ⟨by linarith, by linarith⟩⟩
      · rw [hu, h2m2, h2m]
        push_cast
        field_simp [hpow_ne]
        ring
      · rw [hv, h2m2, h2m]
        push_cast
        field_simp [hpow_ne]
        ring

/-- Subdivision of a `t` interval into its two halves. -/
theorem inCellT_split {mt jt : ℕ} {x τ : ℝ} (h : InCellT mt jt x τ) :
    (∃ τ', InCellT (mt + 1) (2 * jt) x τ') ∨
    (∃ τ', InCellT (mt + 1) (2 * jt + 1) x τ') := by
  rw [inCellT_iff] at h
  rcases h with ⟨hx, hτ⟩
  rcases abs_le.mp hτ with ⟨hτ_lo, hτ_hi⟩
  have h2m : (2 : ℝ) ^ (mt + 1) = 2 * (2 : ℝ) ^ mt := by ring
  have hpow_ne : (2 : ℝ) ^ mt ≠ 0 := by positivity
  by_cases h0 : τ ≤ 0
  · refine Or.inl ⟨2 * τ + 1, ?_⟩
    rw [inCellT_iff]
    refine ⟨?_, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    rw [hx, h2m]
    push_cast
    field_simp [hpow_ne]
    ring
  · have h0' : 0 ≤ τ := le_of_not_ge h0
    refine Or.inr ⟨2 * τ - 1, ?_⟩
    rw [inCellT_iff]
    refine ⟨?_, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    rw [hx, h2m]
    push_cast
    field_simp [hpow_ne]
    ring

/-! ### Exact Polynomial Identities -/

private theorem qPolyVecFast_eq (m j k : ℕ) (v : Vec3) :
    qPolyVecFast m j k v =
      let twoM := Nat.pow 2 m
      let n := 2 * twoM
      let n2 := n * n
      let up := 2 * j + 1
      let vp := 2 * k + 1
      let u2p := up * up + twoM * twoM
      let u2m := 2 * up * twoM
      let v2p := vp * vp + twoM * twoM
      let v2m := 2 * vp * twoM
      let uvp := up * vp + twoM * twoM
      let uvm := up * twoM + twoM * vp
      let q00p := n2 + u2p + v2m
      let q00m := u2m + v2p
      let q11p := n2 + v2p + u2m
      let q11m := v2m + u2p
      let q22p := n2 + u2m + v2m
      let q22m := u2p + v2p
      let q01p := 2 * uvp
      let q01m := 2 * uvm
      let twoN := 2 * n
      let q02p := twoN * vp
      let q02m := twoN * twoM
      let q12p := twoN * up
      let q12m := twoN * twoM
      let twoup := 2 * up
      let twoum := 2 * twoM
      let twovp := 2 * vp
      let twovm := 2 * twoM
      let x0 := ZPhi.norm (ZPhi.add (ZPhi.smulDiff q00p q00m v.x)
        (ZPhi.sub (ZPhi.smulDiff q01p q01m v.y) (ZPhi.smulDiff q02p q02m v.z)))
      let xs := ZPhi.norm (ZPhi.add (ZPhi.smulDiff twoup twoum v.x)
        (ZPhi.smulDiff twovp twovm v.y))
      let xt := ZPhi.norm (ZPhi.sub (ZPhi.smulDiff twoup twoum v.y)
        (ZPhi.add (ZPhi.smulDiff twovp twovm v.x) (ZPhi.smulNat twoN v.z)))
      let px : Poly2 := ⟨x0, xs, xt, v.x, ZPhi.smulNat 2 v.y, ZPhi.neg v.x⟩
      let y0 := ZPhi.norm (ZPhi.add (ZPhi.smulDiff q01p q01m v.x)
        (ZPhi.add (ZPhi.smulDiff q11p q11m v.y) (ZPhi.smulDiff q12p q12m v.z)))
      let ys := ZPhi.norm (ZPhi.add (ZPhi.smulDiff twovp twovm v.x)
        (ZPhi.sub (ZPhi.smulNat twoN v.z) (ZPhi.smulDiff twoup twoum v.y)))
      let yt := ZPhi.norm (ZPhi.add (ZPhi.smulDiff twoup twoum v.x)
        (ZPhi.smulDiff twovp twovm v.y))
      let py : Poly2 := ⟨y0, ys, yt, ZPhi.neg v.y, ZPhi.smulNat 2 v.x, v.y⟩
      let z0 := ZPhi.norm (ZPhi.add (ZPhi.smulDiff q02p q02m v.x)
        (ZPhi.sub (ZPhi.smulDiff q22p q22m v.z) (ZPhi.smulDiff q12p q12m v.y)))
      let zs := ZPhi.norm (ZPhi.neg (ZPhi.add (ZPhi.smulNat twoN v.y)
        (ZPhi.smulDiff twoup twoum v.z)))
      let zt := ZPhi.norm (ZPhi.sub (ZPhi.smulNat twoN v.x)
        (ZPhi.smulDiff twovp twovm v.z))
      let pz : Poly2 := ⟨z0, zs, zt, ZPhi.neg v.z, ⟨0, 0, 0, 0⟩, ZPhi.neg v.z⟩
      ⟨px, py, pz⟩ := rfl

private theorem mrPolyVec_eq (sig : Bool) (mt jt : ℕ) (v : Vec3) :
    mrPolyVec sig mt jt v =
      let nt := Nat.pow 2 mt
      let nt2 := nt * nt
      let t0p := 2 * jt + 1
      let pmp := nt2 + 2 * t0p * nt
      let pmm := t0p * t0p + nt2
      let pm1p := 2 * nt
      let pm1m := 2 * t0p
      let pcp := 2 * nt * t0p
      let pcm := 2 * nt2
      let pc1 := 2 * nt
      let ppp := nt2 + t0p * t0p + nt2
      let ppm := 2 * t0p * nt
      let pp1p := 2 * t0p
      let pp1m := 2 * nt
      let s (x : ZPhi) : ZPhi := cond sig x (ZPhi.neg x)
      let r0c0 := s (ZPhi.sub (ZPhi.smulDiff pmp pmm v.x) (ZPhi.smulDiff pcp pcm v.y))
      let r0c1 := s (ZPhi.sub (ZPhi.smulDiff pm1p pm1m v.x) (ZPhi.smulNat pc1 v.y))
      let r0c2 := s (ZPhi.neg v.x)
      let r1c0 := s (ZPhi.add (ZPhi.smulDiff pcp pcm v.x) (ZPhi.smulDiff pmp pmm v.y))
      let r1c1 := s (ZPhi.add (ZPhi.smulNat pc1 v.x) (ZPhi.smulDiff pm1p pm1m v.y))
      let r1c2 := s (ZPhi.neg v.y)
      let r2c0 := ZPhi.smulDiff ppp ppm v.z
      let r2c1 := ZPhi.smulDiff pp1p pp1m v.z
      let r2c2 := v.z
      ⟨⟨ZPhi.norm r0c0, ZPhi.norm r0c1, ZPhi.norm r0c2⟩,
       ⟨ZPhi.norm r1c0, ZPhi.norm r1c1, ZPhi.norm r1c2⟩,
       ⟨ZPhi.norm r2c0, ZPhi.norm r2c1, ZPhi.norm r2c2⟩⟩ := rfl

/-- `qPolyVecFast` evaluates to `2^(2(m+1)) • ((qMat u v)ᵀ *ᵥ evVec3 v3)` on cell `(m, j, k)`. -/
theorem evalPolyVec_qPolyVecFast {m j k : ℕ} {u v s t : ℝ} (v3 : Vec3)
    (h : InCellUV m j k u v s t) :
    evalPolyVec (qPolyVecFast m j k v3) s t =
      ((2 ^ (m + 1) : ℝ) ^ 2) • ((qMat u v)ᵀ *ᵥ evVec3 v3) := by
  rw [inCellUV_iff] at h
  rcases h with ⟨hu, hv, _, _⟩
  have hpow : ((Nat.pow 2 m : ℕ) : ℝ) = (2 : ℝ) ^ m := by
    have hnat : Nat.pow 2 m = 2 ^ m := rfl
    rw [hnat, Nat.cast_pow, Nat.cast_ofNat]
  have h2m : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by ring
  have hM_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
  rw [qPolyVecFast_eq]
  ext r
  fin_cases r <;>
    simp only [evalPolyVec_apply, Pi.smul_apply, smul_eq_mul, evalPoly2_apply,
      evZPhi_norm, evZPhi_add, evZPhi_sub, evZPhi_neg, evZPhi_smulDiff, evZPhi_smulNat,
      evZPhi_zero, Matrix.mulVec, Matrix.transpose_apply, dotProduct, Fin.sum_univ_three,
      qMat_apply, evVec3_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    push_cast <;>
    rw [hpow, hu, hv, h2m] <;>
    field_simp [hM_ne] <;>
    ring

/-- `mrPolyVec` evaluates to `2^(2*mt) • (mrMat sig t *ᵥ evVec3 v3)` on interval `(mt, jt)`. -/
theorem evalPoly1Vec_mrPolyVec {sig : Bool} {mt jt : ℕ} {t τ : ℝ} (v3 : Vec3)
    (h : InCellT mt jt t τ) :
    evalPoly1Vec (mrPolyVec sig mt jt v3) τ =
      ((2 ^ mt : ℝ) ^ 2) • (mrMat sig t *ᵥ evVec3 v3) := by
  rw [inCellT_iff] at h
  rcases h with ⟨ht, _⟩
  have hpow : ((Nat.pow 2 mt : ℕ) : ℝ) = (2 : ℝ) ^ mt := by
    have hnat : Nat.pow 2 mt = 2 ^ mt := rfl
    rw [hnat, Nat.cast_pow, Nat.cast_ofNat]
  have hM_ne : (2 : ℝ) ^ mt ≠ 0 := by positivity
  rw [mrPolyVec_eq]
  cases sig
  · ext r
    fin_cases r <;>
      simp only [evalPoly1Vec_apply, Pi.smul_apply, smul_eq_mul, Bool.cond_false,
        evalPoly1_apply, evZPhi_norm, evZPhi_add, evZPhi_sub, evZPhi_neg, evZPhi_smulDiff,
        evZPhi_smulNat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mrMat_apply,
        Bool.false_eq_true, ↓reduceIte, evVec3_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] <;>
      push_cast <;>
      rw [hpow, ht] <;>
      field_simp [hM_ne] <;>
      ring
  · ext r
    fin_cases r <;>
      simp only [evalPoly1Vec_apply, Pi.smul_apply, smul_eq_mul, Bool.cond_true,
        evalPoly1_apply, evZPhi_norm, evZPhi_add, evZPhi_sub, evZPhi_neg, evZPhi_smulDiff,
        evZPhi_smulNat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mrMat_apply,
        ↓reduceIte, evVec3_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] <;>
      push_cast <;>
      rw [hpow, ht] <;>
      field_simp [hM_ne] <;>
      ring

/-- Chart-frame corollary of `evalPolyVec_qPolyVecFast`. -/
theorem evalPolyVec_qPolyVecFast_applyChartT {m j k : ℕ} {u v s t : ℝ} (c : Fin 6) (v3 : Vec3)
    (h : InCellUV m j k u v s t) :
    evalPolyVec (qPolyVecFast m j k (applyChartT c.val v3)) s t =
      ((2 ^ (m + 1) : ℝ) ^ 2) • ((chartFrame c u v)ᵀ *ᵥ evVec3 v3) := by
  rw [evalPolyVec_qPolyVecFast (applyChartT c.val v3) h, evVec3_applyChartT c v3,
    chartFrame_def, Matrix.transpose_mul, Matrix.mulVec_mulVec]

/-! ### Soundness of `checkTreeR` and `checkTreeC` -/

private theorem cond_false_eq_true {a b : Bool} (h : cond a b false = true) :
    a = true ∧ b = true := by
  cases a <;> cases b <;> simp_all

private theorem dotProduct_transpose_mulVec_mulVec (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (x y : Fin 3 → ℝ) :
    dotProduct (Aᵀ *ᵥ x) (B *ᵥ y) = dotProduct x ((A * B) *ᵥ y) := by
  calc
    dotProduct (Aᵀ *ᵥ x) (B *ᵥ y) = dotProduct (x ᵥ* A) (B *ᵥ y) := by
      rw [Matrix.mulVec_transpose]
    _ = dotProduct x (A *ᵥ (B *ᵥ y)) := by
      rw [← Matrix.dotProduct_mulVec]
    _ = dotProduct x ((A * B) *ᵥ y) := by
      rw [Matrix.mulVec_mulVec]

private def pick3 {α : Type*} (x0 x1 x2 : α) (k : Fin 3) : α :=
  match k with
  | 0 => x0
  | 1 => x1
  | 2 => x2

private theorem check9R_sound {a1 a2 : PolyVec} {w10 w11 w12 w20 w21 w22 : Poly1Vec}
    (h00 : checkPairR a1 a2 (l1Vec a1) (l1Vec a2) w10 w20 = true)
    (h01 : checkPairR a1 a2 (l1Vec a1) (l1Vec a2) w10 w21 = true)
    (h02 : checkPairR a1 a2 (l1Vec a1) (l1Vec a2) w10 w22 = true)
    (h10 : checkPairR a1 a2 (l1Vec a1) (l1Vec a2) w11 w20 = true)
    (h11 : checkPairR a1 a2 (l1Vec a1) (l1Vec a2) w11 w21 = true)
    (h12 : checkPairR a1 a2 (l1Vec a1) (l1Vec a2) w11 w22 = true)
    (h20 : checkPairR a1 a2 (l1Vec a1) (l1Vec a2) w12 w20 = true)
    (h21 : checkPairR a1 a2 (l1Vec a1) (l1Vec a2) w12 w21 = true)
    (h22 : checkPairR a1 a2 (l1Vec a1) (l1Vec a2) w12 w22 = true) :
    ∀ (k₁ k₂ : Fin 3) (s t τ : ℝ), |s| ≤ 1 → |t| ≤ 1 → |τ| ≤ 1 →
      dotProduct (evalPolyVec a2 s t) (evalPoly1Vec (pick3 w20 w21 w22 k₂) τ) <
        dotProduct (evalPolyVec a1 s t) (evalPoly1Vec (pick3 w10 w11 w12 k₁) τ) := by
  intro k₁ k₂ s t τ hs ht hτ
  fin_cases k₁ <;> fin_cases k₂
  · exact checkPairR_sound a1 a2 w10 w20 h00 s t τ hs ht hτ
  · exact checkPairR_sound a1 a2 w10 w21 h01 s t τ hs ht hτ
  · exact checkPairR_sound a1 a2 w10 w22 h02 s t τ hs ht hτ
  · exact checkPairR_sound a1 a2 w11 w20 h10 s t τ hs ht hτ
  · exact checkPairR_sound a1 a2 w11 w21 h11 s t τ hs ht hτ
  · exact checkPairR_sound a1 a2 w11 w22 h12 s t τ hs ht hτ
  · exact checkPairR_sound a1 a2 w12 w20 h20 s t τ hs ht hτ
  · exact checkPairR_sound a1 a2 w12 w21 h21 s t τ hs ht hτ
  · exact checkPairR_sound a1 a2 w12 w22 h22 s t τ hs ht hτ

private theorem checkTreeR_leaf_eq (c : Nat) (sig : Bool) (m ju jv mt jt i1 i2 : Nat) :
    checkTreeR c sig m ju jv mt jt (.leaf i1 i2) =
      let a1 := qPolyVecFast m ju jv (applyChartT c (normConj i1))
      let a2 := qPolyVecFast m ju jv (applyChartT c (normConj i2))
      let l1a1 := l1Vec a1
      let l1a2 := l1Vec a2
      let w10 := mrPolyVec sig mt jt (faceVert i1 0)
      let w11 := mrPolyVec sig mt jt (faceVert i1 1)
      let w12 := mrPolyVec sig mt jt (faceVert i1 2)
      let w20 := mrPolyVec sig mt jt (faceVert i2 0)
      let w21 := mrPolyVec sig mt jt (faceVert i2 1)
      let w22 := mrPolyVec sig mt jt (faceVert i2 2)
      cond (Nat.ble (i1 + 1) 10) (cond (Nat.ble (i2 + 1) 10) (cond (Bool.not (Nat.beq i1 i2))
      (cond (checkPairR a1 a2 l1a1 l1a2 w10 w20)
      (cond (checkPairR a1 a2 l1a1 l1a2 w10 w21)
      (cond (checkPairR a1 a2 l1a1 l1a2 w10 w22)
      (cond (checkPairR a1 a2 l1a1 l1a2 w11 w20)
      (cond (checkPairR a1 a2 l1a1 l1a2 w11 w21)
      (cond (checkPairR a1 a2 l1a1 l1a2 w11 w22)
      (cond (checkPairR a1 a2 l1a1 l1a2 w12 w20)
      (cond (checkPairR a1 a2 l1a1 l1a2 w12 w21)
            (checkPairR a1 a2 l1a1 l1a2 w12 w22)
      false) false) false) false) false) false) false) false) false) false) false := rfl

/-- Soundness of `checkTreeR`: if `checkTreeR` returns `true` on `(c, sig, m, ju, jv, mt, jt)`
and `(u, v, x)` lies in that cell, then `chartFrame c u v * mrMat sig x` separates. -/
theorem checkTreeR_sound {c : Fin 6} {sig : Bool} {m ju jv mt jt : ℕ}
    {u v s t x τ : ℝ} {tree : CertTreeR}
    (hc : checkTreeR c.val sig m ju jv mt jt tree = true)
    (huv : InCellUV m ju jv u v s t) (hx : InCellT mt jt x τ) :
    Separates (chartFrame c u v * mrMat sig x) := by
  induction tree generalizing m ju jv mt jt s t τ with
  | leaf i1 i2 =>
    rw [checkTreeR_leaf_eq] at hc
    obtain ⟨hi1_ble, hc⟩ := cond_false_eq_true hc
    obtain ⟨hi2_ble, hc⟩ := cond_false_eq_true hc
    obtain ⟨_, hc⟩ := cond_false_eq_true hc
    obtain ⟨h00, hc⟩ := cond_false_eq_true hc
    obtain ⟨h01, hc⟩ := cond_false_eq_true hc
    obtain ⟨h02, hc⟩ := cond_false_eq_true hc
    obtain ⟨h10, hc⟩ := cond_false_eq_true hc
    obtain ⟨h11, hc⟩ := cond_false_eq_true hc
    obtain ⟨h12, hc⟩ := cond_false_eq_true hc
    obtain ⟨h20, hc⟩ := cond_false_eq_true hc
    obtain ⟨h21, h22⟩ := cond_false_eq_true hc
    have hi1 : i1 < 10 := by
      have h := Nat.ble_eq.mp hi1_ble
      omega
    have hi2 : i2 < 10 := by
      have h := Nat.ble_eq.mp hi2_ble
      omega
    let i₁ : Fin 10 := ⟨i1, hi1⟩
    let i₂ : Fin 10 := ⟨i2, hi2⟩
    have huv_s := (inCellUV_iff m ju jv u v s t).mp huv
    have hx_s := (inCellT_iff mt jt x τ).mp hx
    have h9 := check9R_sound h00 h01 h02 h10 h11 h12 h20 h21 h22
    refine separates_of_pair (i₁ := i₁) (i₂ := i₂) fun k₁ k₂ ↦ ?_
    have hdot := h9 k₁ k₂ s t τ huv_s.2.2.1 huv_s.2.2.2 hx_s.2
    have hpick1 :
        pick3 (mrPolyVec sig mt jt (faceVert i1 0)) (mrPolyVec sig mt jt (faceVert i1 1))
          (mrPolyVec sig mt jt (faceVert i1 2)) k₁ =
          mrPolyVec sig mt jt (faceVert i₁.val k₁.val) := by
      fin_cases k₁ <;> rfl
    have hpick2 :
        pick3 (mrPolyVec sig mt jt (faceVert i2 0)) (mrPolyVec sig mt jt (faceVert i2 1))
          (mrPolyVec sig mt jt (faceVert i2 2)) k₂ =
          mrPolyVec sig mt jt (faceVert i₂.val k₂.val) := by
      fin_cases k₂ <;> rfl
    rw [hpick1, hpick2] at hdot
    have hi1_eq : i1 = i₁.val := rfl
    have hi2_eq : i2 = i₂.val := rfl
    rw [hi1_eq, hi2_eq] at hdot
    rw [evalPolyVec_qPolyVecFast_applyChartT c (normConj i₁.val) huv,
      evalPolyVec_qPolyVecFast_applyChartT c (normConj i₂.val) huv,
      evalPoly1Vec_mrPolyVec (faceVert i₁.val k₁.val) hx,
      evalPoly1Vec_mrPolyVec (faceVert i₂.val k₂.val) hx,
      evVec3_normConj i₁, evVec3_normConj i₂, evVec3_faceVert i₁ k₁,
      evVec3_faceVert i₂ k₂, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      dotProduct_smul, smul_dotProduct, smul_eq_mul,
      dotProduct_transpose_mulVec_mulVec, dotProduct_transpose_mulVec_mulVec] at hdot
    have h1 :
        ((2 ^ (m + 1) : ℝ) ^ 2 * (2 ^ mt : ℝ) ^ 2) *
            faceForm (chartFrame c u v * mrMat sig x) i₂ k₂ <
          ((2 ^ (m + 1) : ℝ) ^ 2 * (2 ^ mt : ℝ) ^ 2) *
            faceForm (chartFrame c u v * mrMat sig x) i₁ k₁ := by
      simpa [faceForm_apply, mul_assoc, mul_left_comm, mul_comm] using hdot
    exact lt_of_mul_lt_mul_left h1 (by positivity)
  | splitUV t0 t1 t2 t3 ih0 ih1 ih2 ih3 =>
    have hsplit :
        checkTreeR c.val sig m ju jv mt jt (.splitUV t0 t1 t2 t3) =
          cond (checkTreeR c.val sig (m + 1) (2 * ju) (2 * jv) mt jt t0)
          (cond (checkTreeR c.val sig (m + 1) (2 * ju) (2 * jv + 1) mt jt t1)
          (cond (checkTreeR c.val sig (m + 1) (2 * ju + 1) (2 * jv) mt jt t2)
                (checkTreeR c.val sig (m + 1) (2 * ju + 1) (2 * jv + 1) mt jt t3)
          false) false) false := rfl
    rw [hsplit] at hc
    obtain ⟨h0, hc⟩ := cond_false_eq_true hc
    obtain ⟨h1, hc⟩ := cond_false_eq_true hc
    obtain ⟨h2, h3⟩ := cond_false_eq_true hc
    rcases inCellUV_split huv with ⟨s', t', hsub⟩ | ⟨s', t', hsub⟩ |
      ⟨s', t', hsub⟩ | ⟨s', t', hsub⟩
    · exact ih0 h0 hsub hx
    · exact ih1 h1 hsub hx
    · exact ih2 h2 hsub hx
    · exact ih3 h3 hsub hx
  | splitT t0 t1 ih0 ih1 =>
    have hsplit :
        checkTreeR c.val sig m ju jv mt jt (.splitT t0 t1) =
          cond (checkTreeR c.val sig m ju jv (mt + 1) (2 * jt) t0)
               (checkTreeR c.val sig m ju jv (mt + 1) (2 * jt + 1) t1)
               false := rfl
    rw [hsplit] at hc
    obtain ⟨h0, h1⟩ := cond_false_eq_true hc
    rcases inCellT_split hx with ⟨τ', hsub⟩ | ⟨τ', hsub⟩
    · exact ih0 h0 huv hsub
    · exact ih1 h1 huv hsub

private noncomputable def mcVal (a r : PolyVec) (xp xm y : ℕ) (dz s t s' t' : ℝ) : ℝ :=
  dotProduct (evalPolyVec a s t) (mcMat ((xp : ℝ) - xm) (y : ℝ) dz *ᵥ evalPolyVec r s' t')

private theorem mcVal_eq (a r : PolyVec) (xp xm y : ℕ) (dz s t s' t' : ℝ) :
    mcVal a r xp xm y dz s t s' t' =
      (evalPoly2 a.x s t *
          (((xp : ℝ) - xm) * evalPoly2 r.x s' t' - (y : ℝ) * evalPoly2 r.y s' t') +
        evalPoly2 a.y s t *
          ((y : ℝ) * evalPoly2 r.x s' t' + ((xp : ℝ) - xm) * evalPoly2 r.y s' t')) +
      evalPoly2 a.z s t * (dz * evalPoly2 r.z s' t') := by
  simp only [mcVal, dotProduct, Fin.sum_univ_three, Matrix.mulVec, evalPolyVec_apply, mcMat_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private theorem mcVal_convex (a r : PolyVec) (xp xm y : ℕ) (z0 z1 α β s t s' t' : ℝ)
    (hsum : α + β = 1) :
    mcVal a r xp xm y (α * z0 + β * z1) s t s' t' =
      α * mcVal a r xp xm y z0 s t s' t' + β * mcVal a r xp xm y z1 s t s' t' := by
  simp only [mcVal_eq]
  linear_combination
    -((evalPoly2 a.x s t *
          (((xp : ℝ) - xm) * evalPoly2 r.x s' t' - (y : ℝ) * evalPoly2 r.y s' t') +
        evalPoly2 a.y s t *
          ((y : ℝ) * evalPoly2 r.x s' t' + ((xp : ℝ) - xm) * evalPoly2 r.y s' t')) * hsum)

private theorem convex_comb_lt {α β a1 b1 a2 b2 : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hsum : α + β = 1) (ha : a1 < a2) (hb : b1 < b2) :
    α * a1 + β * b1 < α * a2 + β * b2 := by
  by_cases hα0 : α = 0
  · rw [hα0] at hsum ⊢
    have hβ1 : β = 1 := by linarith
    rw [hβ1]
    linarith
  · have hα_pos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
    have h1 : 0 < α * (a2 - a1) := mul_pos hα_pos (sub_pos.mpr ha)
    have h2 : 0 ≤ β * (b2 - b1) := mul_nonneg hβ (sub_nonneg.mpr hb.le)
    linarith

private theorem l1Vec_eq (a : PolyVec) :
    l1Vec a = (Poly2.l1Rest a.x, Poly2.l1Rest a.y, Poly2.l1Rest a.z) := rfl

private theorem mkFTermXY_mcVal (a r : PolyVec) (xp xm y : ℕ) :
    FTerm.Bounds (mkFTermXY a (l1Vec a).1 (l1Vec a).2.1 xp xm y r)
      (mcVal a r xp xm y 0) := by
  have hb := mkFTermXY_bounds a xp xm y r
  rw [FTerm.bounds_iff] at hb ⊢
  refine ⟨?_, ?_, fun s t s' t' hs ht hs' ht' ↦ ?_⟩
  · rw [l1Vec_eq]
    exact hb.1
  · rw [l1Vec_eq]
    exact hb.2.1
  · have h := hb.2.2 s t s' t' hs ht hs' ht'
    have heq :
        mcVal a r xp xm y 0 s t s' t' =
          evalPoly2 a.x s t *
              (((xp : ℝ) - xm) * evalPoly2 r.x s' t' - (y : ℝ) * evalPoly2 r.y s' t') +
            evalPoly2 a.y s t *
              ((y : ℝ) * evalPoly2 r.x s' t' + ((xp : ℝ) - xm) * evalPoly2 r.y s' t') := by
      rw [mcVal_eq]
      ring
    rw [l1Vec_eq, heq]
    exact h

private theorem addFTerm_mcVal (a r : PolyVec) (xp xm y d : ℕ) :
    FTerm.Bounds
      (addFTerm (mkFTermXY a (l1Vec a).1 (l1Vec a).2.1 xp xm y r)
        (mkFTermZ a (l1Vec a).2.2 d r.z))
      (mcVal a r xp xm y (d : ℝ)) := by
  have hb := addFTerm_bounds (mkFTermXY_bounds a xp xm y r) (mkFTermZ_bounds a d r.z)
  rw [FTerm.bounds_iff] at hb ⊢
  refine ⟨?_, ?_, fun s t s' t' hs ht hs' ht' ↦ ?_⟩
  · rw [l1Vec_eq]
    exact hb.1
  · rw [l1Vec_eq]
    exact hb.2.1
  · have h := hb.2.2 s t s' t' hs ht hs' ht'
    rw [l1Vec_eq]
    simpa [mcVal_eq] using h

private theorem subFTerm_mcVal (a r : PolyVec) (xp xm y d : ℕ) :
    FTerm.Bounds
      (subFTerm (mkFTermXY a (l1Vec a).1 (l1Vec a).2.1 xp xm y r)
        (mkFTermZ a (l1Vec a).2.2 d r.z))
      (mcVal a r xp xm y (-(d : ℝ))) := by
  have hb := subFTerm_bounds (mkFTermXY_bounds a xp xm y r) (mkFTermZ_bounds a d r.z)
  rw [FTerm.bounds_iff] at hb ⊢
  refine ⟨?_, ?_, fun s t s' t' hs ht hs' ht' ↦ ?_⟩
  · rw [l1Vec_eq]
    exact hb.1
  · rw [l1Vec_eq]
    exact hb.2.1
  · have h := hb.2.2 s t s' t' hs ht hs' ht'
    have heq :
        mcVal a r xp xm y (-(d : ℝ)) s t s' t' =
          (evalPoly2 a.x s t *
              (((xp : ℝ) - xm) * evalPoly2 r.x s' t' - (y : ℝ) * evalPoly2 r.y s' t') +
            evalPoly2 a.y s t *
              ((y : ℝ) * evalPoly2 r.x s' t' + ((xp : ℝ) - xm) * evalPoly2 r.y s' t')) -
          evalPoly2 a.z s t * ((d : ℝ) * evalPoly2 r.z s' t') := by
      rw [mcVal_eq]
      ring
    rw [l1Vec_eq, heq]
    exact h

private theorem check9_eq (t10 t11 t12 t20 t21 t22 : FTerm) :
    check9 t10 t11 t12 t20 t21 t22 =
      cond (checkFTermPair t10 t20)
      (cond (checkFTermPair t10 t21)
      (cond (checkFTermPair t10 t22)
      (cond (checkFTermPair t11 t20)
      (cond (checkFTermPair t11 t21)
      (cond (checkFTermPair t11 t22)
      (cond (checkFTermPair t12 t20)
      (cond (checkFTermPair t12 t21)
            (checkFTermPair t12 t22)
      false) false) false) false) false) false) false) false := rfl

private theorem check9_sound {t10 t11 t12 t20 t21 t22 : FTerm}
    {v10 v11 v12 v20 v21 v22 : ℝ → ℝ → ℝ → ℝ → ℝ}
    (h10 : FTerm.Bounds t10 v10) (h11 : FTerm.Bounds t11 v11) (h12 : FTerm.Bounds t12 v12)
    (h20 : FTerm.Bounds t20 v20) (h21 : FTerm.Bounds t21 v21) (h22 : FTerm.Bounds t22 v22)
    (hc : check9 t10 t11 t12 t20 t21 t22 = true) :
    ∀ (k₁ k₂ : Fin 3) (s t s' t' : ℝ), |s| ≤ 1 → |t| ≤ 1 → |s'| ≤ 1 → |t'| ≤ 1 →
      pick3 v20 v21 v22 k₂ s t s' t' < pick3 v10 v11 v12 k₁ s t s' t' := by
  rw [check9_eq] at hc
  obtain ⟨c00, hc⟩ := cond_false_eq_true hc
  obtain ⟨c01, hc⟩ := cond_false_eq_true hc
  obtain ⟨c02, hc⟩ := cond_false_eq_true hc
  obtain ⟨c10, hc⟩ := cond_false_eq_true hc
  obtain ⟨c11, hc⟩ := cond_false_eq_true hc
  obtain ⟨c12, hc⟩ := cond_false_eq_true hc
  obtain ⟨c20, hc⟩ := cond_false_eq_true hc
  obtain ⟨c21, c22⟩ := cond_false_eq_true hc
  intro k₁ k₂ s t s' t' hs ht hs' ht'
  fin_cases k₁ <;> fin_cases k₂
  · exact checkFTermPair_sound h10 h20 c00 s t s' t' hs ht hs' ht'
  · exact checkFTermPair_sound h10 h21 c01 s t s' t' hs ht hs' ht'
  · exact checkFTermPair_sound h10 h22 c02 s t s' t' hs ht hs' ht'
  · exact checkFTermPair_sound h11 h20 c10 s t s' t' hs ht hs' ht'
  · exact checkFTermPair_sound h11 h21 c11 s t s' t' hs ht hs' ht'
  · exact checkFTermPair_sound h11 h22 c12 s t s' t' hs ht hs' ht'
  · exact checkFTermPair_sound h12 h20 c20 s t s' t' hs ht hs' ht'
  · exact checkFTermPair_sound h12 h21 c21 s t s' t' hs ht hs' ht'
  · exact checkFTermPair_sound h12 h22 c22 s t s' t' hs ht hs' ht'

private theorem mcVal_separates {c1 c2 : Fin 6} {m1 j1 k1 m2 j2 k2 : ℕ}
    {u v s t u' v' s' t' x y dz : ℝ}
    {i₁ i₂ : Fin 10}
    (h1 : InCellUV m1 j1 k1 u v s t) (h2 : InCellUV m2 j2 k2 u' v' s' t')
    (hlt : ∀ k₁ k₂ : Fin 3,
      dotProduct
          (evalPolyVec (qPolyVecFast m1 j1 k1 (applyChartT c1.val (normConj i₂.val))) s t)
          (mcMat x y dz *ᵥ
            evalPolyVec (qPolyVecFast m2 j2 k2 (applyChartT c2.val (faceVert i₂.val k₂.val)))
              s' t') <
        dotProduct
          (evalPolyVec (qPolyVecFast m1 j1 k1 (applyChartT c1.val (normConj i₁.val))) s t)
          (mcMat x y dz *ᵥ
            evalPolyVec (qPolyVecFast m2 j2 k2 (applyChartT c2.val (faceVert i₁.val k₁.val)))
              s' t')) :
    Separates (chartFrame c1 u v * mcMat x y dz * (chartFrame c2 u' v')ᵀ) := by
  apply separates_of_pair (i₁ := i₁) (i₂ := i₂)
  intro k₁ k₂
  have hdot := hlt k₁ k₂
  rw [evalPolyVec_qPolyVecFast_applyChartT c1 (normConj i₁.val) h1,
    evalPolyVec_qPolyVecFast_applyChartT c1 (normConj i₂.val) h1,
    evalPolyVec_qPolyVecFast_applyChartT c2 (faceVert i₁.val k₁.val) h2,
    evalPolyVec_qPolyVecFast_applyChartT c2 (faceVert i₂.val k₂.val) h2,
    evVec3_normConj i₁, evVec3_normConj i₂, evVec3_faceVert i₁ k₁,
    evVec3_faceVert i₂ k₂, Matrix.mulVec_smul, Matrix.mulVec_smul,
    dotProduct_smul, smul_dotProduct, smul_eq_mul,
    dotProduct_smul, smul_dotProduct, smul_eq_mul,
    dotProduct_transpose_mulVec_mulVec, dotProduct_transpose_mulVec_mulVec] at hdot
  have hscale :
      ((2 ^ (m1 + 1) : ℝ) ^ 2 * (2 ^ (m2 + 1) : ℝ) ^ 2) *
          faceForm (chartFrame c1 u v * mcMat x y dz * (chartFrame c2 u' v')ᵀ) i₂ k₂ <
        ((2 ^ (m1 + 1) : ℝ) ^ 2 * (2 ^ (m2 + 1) : ℝ) ^ 2) *
          faceForm (chartFrame c1 u v * mcMat x y dz * (chartFrame c2 u' v')ᵀ) i₁ k₁ := by
    simpa [faceForm_apply, Matrix.mul_assoc, mul_assoc, mul_left_comm, mul_comm] using hdot
  exact lt_of_mul_lt_mul_left hscale (by positivity)

private theorem checkL1_eq (c1 c2 m1 j1 k1 m2 j2 k2 p i1 i2 : Nat) :
    checkL1 c1 c2 m1 j1 k1 m2 j2 k2 p i1 i2 =
      let (xp, xm, y, d) := phaseXYZ p
      let a1 := qPolyVecFast m1 j1 k1 (applyChartT c1 (normConj i1))
      let a2 := qPolyVecFast m1 j1 k1 (applyChartT c1 (normConj i2))
      let l1a1 := l1Vec a1
      let l1a2 := l1Vec a2
      let r10 := qPolyVecFast m2 j2 k2 (applyChartT c2 (faceVert i1 0))
      let r11 := qPolyVecFast m2 j2 k2 (applyChartT c2 (faceVert i1 1))
      let r12 := qPolyVecFast m2 j2 k2 (applyChartT c2 (faceVert i1 2))
      let r20 := qPolyVecFast m2 j2 k2 (applyChartT c2 (faceVert i2 0))
      let r21 := qPolyVecFast m2 j2 k2 (applyChartT c2 (faceVert i2 1))
      let r22 := qPolyVecFast m2 j2 k2 (applyChartT c2 (faceVert i2 2))
      let xy10 := mkFTermXY a1 l1a1.1 l1a1.2.1 xp xm y r10
      let xy11 := mkFTermXY a1 l1a1.1 l1a1.2.1 xp xm y r11
      let xy12 := mkFTermXY a1 l1a1.1 l1a1.2.1 xp xm y r12
      let xy20 := mkFTermXY a2 l1a2.1 l1a2.2.1 xp xm y r20
      let xy21 := mkFTermXY a2 l1a2.1 l1a2.2.1 xp xm y r21
      let xy22 := mkFTermXY a2 l1a2.1 l1a2.2.1 xp xm y r22
      let z10 := mkFTermZ a1 l1a1.2.2 d r10.z
      let z11 := mkFTermZ a1 l1a1.2.2 d r11.z
      let z12 := mkFTermZ a1 l1a1.2.2 d r12.z
      let z20 := mkFTermZ a2 l1a2.2.2 d r20.z
      let z21 := mkFTermZ a2 l1a2.2.2 d r21.z
      let z22 := mkFTermZ a2 l1a2.2.2 d r22.z
      cond (Nat.ble (i1 + 1) 10) (cond (Nat.ble (i2 + 1) 10)
      (cond (Bool.not (Nat.beq i1 i2)) (cond (Nat.ble (p + 1) 16)
      (cond (check9 (subFTerm xy10 z10) (subFTerm xy11 z11) (subFTerm xy12 z12)
                    (subFTerm xy20 z20) (subFTerm xy21 z21) (subFTerm xy22 z22))
            (check9 (addFTerm xy10 z10) (addFTerm xy11 z11) (addFTerm xy12 z12)
                    (addFTerm xy20 z20) (addFTerm xy21 z21) (addFTerm xy22 z22))
      false) false) false) false) false := rfl

private theorem checkL1Half_eq (c1 c2 m1 j1 k1 m2 j2 k2 p i1 i2 : Nat) (isPos : Bool) :
    checkL1Half c1 c2 m1 j1 k1 m2 j2 k2 p i1 i2 isPos =
      let (xp, xm, y, d) := phaseXYZ p
      let a1 := qPolyVecFast m1 j1 k1 (applyChartT c1 (normConj i1))
      let a2 := qPolyVecFast m1 j1 k1 (applyChartT c1 (normConj i2))
      let l1a1 := l1Vec a1
      let l1a2 := l1Vec a2
      let r10 := qPolyVecFast m2 j2 k2 (applyChartT c2 (faceVert i1 0))
      let r11 := qPolyVecFast m2 j2 k2 (applyChartT c2 (faceVert i1 1))
      let r12 := qPolyVecFast m2 j2 k2 (applyChartT c2 (faceVert i1 2))
      let r20 := qPolyVecFast m2 j2 k2 (applyChartT c2 (faceVert i2 0))
      let r21 := qPolyVecFast m2 j2 k2 (applyChartT c2 (faceVert i2 1))
      let r22 := qPolyVecFast m2 j2 k2 (applyChartT c2 (faceVert i2 2))
      let xy10 := mkFTermXY a1 l1a1.1 l1a1.2.1 xp xm y r10
      let xy11 := mkFTermXY a1 l1a1.1 l1a1.2.1 xp xm y r11
      let xy12 := mkFTermXY a1 l1a1.1 l1a1.2.1 xp xm y r12
      let xy20 := mkFTermXY a2 l1a2.1 l1a2.2.1 xp xm y r20
      let xy21 := mkFTermXY a2 l1a2.1 l1a2.2.1 xp xm y r21
      let xy22 := mkFTermXY a2 l1a2.1 l1a2.2.1 xp xm y r22
      let z10 := mkFTermZ a1 l1a1.2.2 d r10.z
      let z11 := mkFTermZ a1 l1a1.2.2 d r11.z
      let z12 := mkFTermZ a1 l1a1.2.2 d r12.z
      let z20 := mkFTermZ a2 l1a2.2.2 d r20.z
      let z21 := mkFTermZ a2 l1a2.2.2 d r21.z
      let z22 := mkFTermZ a2 l1a2.2.2 d r22.z
      cond (Nat.ble (i1 + 1) 10) (cond (Nat.ble (i2 + 1) 10)
      (cond (Bool.not (Nat.beq i1 i2)) (cond (Nat.ble (p + 1) 16)
      (cond (check9 xy10 xy11 xy12 xy20 xy21 xy22)
        (cond isPos
          (check9 (addFTerm xy10 z10) (addFTerm xy11 z11) (addFTerm xy12 z12)
                  (addFTerm xy20 z20) (addFTerm xy21 z21) (addFTerm xy22 z22))
          (check9 (subFTerm xy10 z10) (subFTerm xy11 z11) (subFTerm xy12 z12)
                  (subFTerm xy20 z20) (subFTerm xy21 z21) (subFTerm xy22 z22)))
      false) false) false) false) false := rfl

/-- Soundness of `checkL1`: if `checkL1 = true` on cell `(m₁, j₁, k₁, m₂, j₂, k₂)` with phase
`p`, then `phaseXYZ p` gives `(X₀, Y₀, D)` separating for all `|z| ≤ 1`. -/
theorem checkL1_sound {c1 c2 : Fin 6} {m1 j1 k1 m2 j2 k2 p i1 i2 : ℕ}
    {u v s t u' v' s' t' : ℝ}
    (hc : checkL1 c1.val c2.val m1 j1 k1 m2 j2 k2 p i1 i2 = true)
    (h1 : InCellUV m1 j1 k1 u v s t) (h2 : InCellUV m2 j2 k2 u' v' s' t') :
    let (xp, xm, y, d) := phaseXYZ p
    0 < (d : ℝ) ∧ ((xp : ℝ) - (xm : ℝ)) ^ 2 + (y : ℝ) ^ 2 = (d : ℝ) ^ 2 ∧
      ∀ z : ℝ, |z| ≤ 1 →
        Separates
          (chartFrame c1 u v * mcMat ((xp : ℝ) - xm) (y : ℝ) ((d : ℝ) * z) *
            (chartFrame c2 u' v')ᵀ) := by
  rw [checkL1_eq] at hc
  rcases hphase : phaseXYZ p with ⟨xp, xm, y, d⟩
  rw [hphase] at hc
  dsimp only at hc ⊢
  obtain ⟨hi1_ble, hc⟩ := cond_false_eq_true hc
  obtain ⟨hi2_ble, hc⟩ := cond_false_eq_true hc
  obtain ⟨_, hc⟩ := cond_false_eq_true hc
  obtain ⟨hp_ble, hc⟩ := cond_false_eq_true hc
  obtain ⟨hsub, hadd⟩ := cond_false_eq_true hc
  have hi1 : i1 < 10 := by
    have h := Nat.ble_eq.mp hi1_ble
    omega
  have hi2 : i2 < 10 := by
    have h := Nat.ble_eq.mp hi2_ble
    omega
  have hp : p < 16 := by
    have h := Nat.ble_eq.mp hp_ble
    omega
  let i₁ : Fin 10 := ⟨i1, hi1⟩
  let i₂ : Fin 10 := ⟨i2, hi2⟩
  have hspec := phaseXYZ_spec ⟨p, hp⟩
  dsimp only at hspec
  rw [hphase] at hspec
  refine ⟨hspec.1, hspec.2, fun z hz ↦ ?_⟩
  set a1 := qPolyVecFast m1 j1 k1 (applyChartT c1.val (normConj i1))
  set a2 := qPolyVecFast m1 j1 k1 (applyChartT c1.val (normConj i2))
  set r10 := qPolyVecFast m2 j2 k2 (applyChartT c2.val (faceVert i1 0))
  set r11 := qPolyVecFast m2 j2 k2 (applyChartT c2.val (faceVert i1 1))
  set r12 := qPolyVecFast m2 j2 k2 (applyChartT c2.val (faceVert i1 2))
  set r20 := qPolyVecFast m2 j2 k2 (applyChartT c2.val (faceVert i2 0))
  set r21 := qPolyVecFast m2 j2 k2 (applyChartT c2.val (faceVert i2 1))
  set r22 := qPolyVecFast m2 j2 k2 (applyChartT c2.val (faceVert i2 2))
  have hm := check9_sound
    (subFTerm_mcVal a1 r10 xp xm y d) (subFTerm_mcVal a1 r11 xp xm y d)
    (subFTerm_mcVal a1 r12 xp xm y d) (subFTerm_mcVal a2 r20 xp xm y d)
    (subFTerm_mcVal a2 r21 xp xm y d) (subFTerm_mcVal a2 r22 xp xm y d) hsub
  have hp' := check9_sound
    (addFTerm_mcVal a1 r10 xp xm y d) (addFTerm_mcVal a1 r11 xp xm y d)
    (addFTerm_mcVal a1 r12 xp xm y d) (addFTerm_mcVal a2 r20 xp xm y d)
    (addFTerm_mcVal a2 r21 xp xm y d) (addFTerm_mcVal a2 r22 xp xm y d) hadd
  have h1_s := (inCellUV_iff m1 j1 k1 u v s t).mp h1
  have h2_s := (inCellUV_iff m2 j2 k2 u' v' s' t').mp h2
  rcases abs_le.mp hz with ⟨hz_lo, hz_hi⟩
  have hα : 0 ≤ (1 - z) / 2 := by linarith
  have hβ : 0 ≤ (1 + z) / 2 := by linarith
  have hsum : (1 - z) / 2 + (1 + z) / 2 = 1 := by ring
  have hdz : (d : ℝ) * z = (1 - z) / 2 * (-(d : ℝ)) + (1 + z) / 2 * (d : ℝ) := by ring
  refine mcVal_separates (i₁ := i₁) (i₂ := i₂) h1 h2 fun k₁ k₂ ↦ ?_
  have hmlt := hm k₁ k₂ s t s' t' h1_s.2.2.1 h1_s.2.2.2 h2_s.2.2.1 h2_s.2.2.2
  have hplt := hp' k₁ k₂ s t s' t' h1_s.2.2.1 h1_s.2.2.2 h2_s.2.2.1 h2_s.2.2.2
  have hconv := convex_comb_lt hα hβ hsum hmlt hplt
  have hr1 :
      pick3 r10 r11 r12 k₁ =
        qPolyVecFast m2 j2 k2 (applyChartT c2.val (faceVert i₁.val k₁.val)) := by
    fin_cases k₁ <;> rfl
  have hr2 :
      pick3 r20 r21 r22 k₂ =
        qPolyVecFast m2 j2 k2 (applyChartT c2.val (faceVert i₂.val k₂.val)) := by
    fin_cases k₂ <;> rfl
  have hconv' :
      ((1 - z) / 2 * mcVal a2 (pick3 r20 r21 r22 k₂) xp xm y (-(d : ℝ)) s t s' t' +
          (1 + z) / 2 * mcVal a2 (pick3 r20 r21 r22 k₂) xp xm y (d : ℝ) s t s' t') <
        ((1 - z) / 2 * mcVal a1 (pick3 r10 r11 r12 k₁) xp xm y (-(d : ℝ)) s t s' t' +
          (1 + z) / 2 * mcVal a1 (pick3 r10 r11 r12 k₁) xp xm y (d : ℝ) s t s' t') := by
    have ha :
        pick3 (mcVal a2 r20 xp xm y (-(d : ℝ))) (mcVal a2 r21 xp xm y (-(d : ℝ)))
            (mcVal a2 r22 xp xm y (-(d : ℝ))) k₂ s t s' t' =
          mcVal a2 (pick3 r20 r21 r22 k₂) xp xm y (-(d : ℝ)) s t s' t' := by
      fin_cases k₂ <;> rfl
    have hb :
        pick3 (mcVal a2 r20 xp xm y (d : ℝ)) (mcVal a2 r21 xp xm y (d : ℝ))
            (mcVal a2 r22 xp xm y (d : ℝ)) k₂ s t s' t' =
          mcVal a2 (pick3 r20 r21 r22 k₂) xp xm y (d : ℝ) s t s' t' := by
      fin_cases k₂ <;> rfl
    have hc' :
        pick3 (mcVal a1 r10 xp xm y (-(d : ℝ))) (mcVal a1 r11 xp xm y (-(d : ℝ)))
            (mcVal a1 r12 xp xm y (-(d : ℝ))) k₁ s t s' t' =
          mcVal a1 (pick3 r10 r11 r12 k₁) xp xm y (-(d : ℝ)) s t s' t' := by
      fin_cases k₁ <;> rfl
    have hd' :
        pick3 (mcVal a1 r10 xp xm y (d : ℝ)) (mcVal a1 r11 xp xm y (d : ℝ))
            (mcVal a1 r12 xp xm y (d : ℝ)) k₁ s t s' t' =
          mcVal a1 (pick3 r10 r11 r12 k₁) xp xm y (d : ℝ) s t s' t' := by
      fin_cases k₁ <;> rfl
    rw [ha, hb, hc', hd'] at hconv
    exact hconv
  rw [← mcVal_convex a2 (pick3 r20 r21 r22 k₂) xp xm y (-(d : ℝ)) (d : ℝ)
      ((1 - z) / 2) ((1 + z) / 2) s t s' t' hsum,
    ← mcVal_convex a1 (pick3 r10 r11 r12 k₁) xp xm y (-(d : ℝ)) (d : ℝ)
      ((1 - z) / 2) ((1 + z) / 2) s t s' t' hsum,
    ← hdz, hr1, hr2] at hconv'
  exact hconv'

/-- Soundness of `checkL1Half`: if `checkL1Half = true` on cell `(m₁, j₁, k₁, m₂, j₂, k₂)` with
phase `p` and flag `isPos`, then `phaseXYZ p` gives `(X₀, Y₀, D)` separating on `[0, 1]` (if
`isPos = true`) or `[-1, 0]` (if `isPos = false`). -/
theorem checkL1Half_sound {c1 c2 : Fin 6} {m1 j1 k1 m2 j2 k2 p i1 i2 : ℕ} {isPos : Bool}
    {u v s t u' v' s' t' : ℝ}
    (hc : checkL1Half c1.val c2.val m1 j1 k1 m2 j2 k2 p i1 i2 isPos = true)
    (h1 : InCellUV m1 j1 k1 u v s t) (h2 : InCellUV m2 j2 k2 u' v' s' t') :
    let (xp, xm, y, d) := phaseXYZ p
    0 < (d : ℝ) ∧ ((xp : ℝ) - (xm : ℝ)) ^ 2 + (y : ℝ) ^ 2 = (d : ℝ) ^ 2 ∧
      ∀ z : ℝ, (if isPos then 0 ≤ z ∧ z ≤ 1 else -1 ≤ z ∧ z ≤ 0) →
        Separates
          (chartFrame c1 u v * mcMat ((xp : ℝ) - xm) (y : ℝ) ((d : ℝ) * z) *
            (chartFrame c2 u' v')ᵀ) := by
  rw [checkL1Half_eq] at hc
  rcases hphase : phaseXYZ p with ⟨xp, xm, y, d⟩
  rw [hphase] at hc
  dsimp only at hc ⊢
  obtain ⟨hi1_ble, hc⟩ := cond_false_eq_true hc
  obtain ⟨hi2_ble, hc⟩ := cond_false_eq_true hc
  obtain ⟨_, hc⟩ := cond_false_eq_true hc
  obtain ⟨hp_ble, hc⟩ := cond_false_eq_true hc
  obtain ⟨hmid, hend⟩ := cond_false_eq_true hc
  have hi1 : i1 < 10 := by
    have h := Nat.ble_eq.mp hi1_ble
    omega
  have hi2 : i2 < 10 := by
    have h := Nat.ble_eq.mp hi2_ble
    omega
  have hp : p < 16 := by
    have h := Nat.ble_eq.mp hp_ble
    omega
  let i₁ : Fin 10 := ⟨i1, hi1⟩
  let i₂ : Fin 10 := ⟨i2, hi2⟩
  have hspec := phaseXYZ_spec ⟨p, hp⟩
  dsimp only at hspec
  rw [hphase] at hspec
  refine ⟨hspec.1, hspec.2, fun z hz ↦ ?_⟩
  set a1 := qPolyVecFast m1 j1 k1 (applyChartT c1.val (normConj i1))
  set a2 := qPolyVecFast m1 j1 k1 (applyChartT c1.val (normConj i2))
  set r10 := qPolyVecFast m2 j2 k2 (applyChartT c2.val (faceVert i1 0))
  set r11 := qPolyVecFast m2 j2 k2 (applyChartT c2.val (faceVert i1 1))
  set r12 := qPolyVecFast m2 j2 k2 (applyChartT c2.val (faceVert i1 2))
  set r20 := qPolyVecFast m2 j2 k2 (applyChartT c2.val (faceVert i2 0))
  set r21 := qPolyVecFast m2 j2 k2 (applyChartT c2.val (faceVert i2 1))
  set r22 := qPolyVecFast m2 j2 k2 (applyChartT c2.val (faceVert i2 2))
  have h0 := check9_sound
    (mkFTermXY_mcVal a1 r10 xp xm y) (mkFTermXY_mcVal a1 r11 xp xm y)
    (mkFTermXY_mcVal a1 r12 xp xm y) (mkFTermXY_mcVal a2 r20 xp xm y)
    (mkFTermXY_mcVal a2 r21 xp xm y) (mkFTermXY_mcVal a2 r22 xp xm y) hmid
  have h1_s := (inCellUV_iff m1 j1 k1 u v s t).mp h1
  have h2_s := (inCellUV_iff m2 j2 k2 u' v' s' t').mp h2
  cases isPos
  · simp only [Bool.cond_false] at hend
    simp only [Bool.false_eq_true, ↓reduceIte] at hz
    have hp' := check9_sound
      (subFTerm_mcVal a1 r10 xp xm y d) (subFTerm_mcVal a1 r11 xp xm y d)
      (subFTerm_mcVal a1 r12 xp xm y d) (subFTerm_mcVal a2 r20 xp xm y d)
      (subFTerm_mcVal a2 r21 xp xm y d) (subFTerm_mcVal a2 r22 xp xm y d) hend
    have hα : 0 ≤ -z := by linarith [hz.2]
    have hβ : 0 ≤ 1 + z := by linarith [hz.1]
    have hsum : -z + (1 + z) = 1 := by ring
    have hdz : (d : ℝ) * z = (-z) * (-(d : ℝ)) + (1 + z) * (0 : ℝ) := by ring
    refine mcVal_separates (i₁ := i₁) (i₂ := i₂) h1 h2 fun k₁ k₂ ↦ ?_
    have hmlt := hp' k₁ k₂ s t s' t' h1_s.2.2.1 h1_s.2.2.2 h2_s.2.2.1 h2_s.2.2.2
    have h0lt := h0 k₁ k₂ s t s' t' h1_s.2.2.1 h1_s.2.2.2 h2_s.2.2.1 h2_s.2.2.2
    have hconv := convex_comb_lt hα hβ hsum hmlt h0lt
    have hr1 :
        pick3 r10 r11 r12 k₁ =
          qPolyVecFast m2 j2 k2 (applyChartT c2.val (faceVert i₁.val k₁.val)) := by
      fin_cases k₁ <;> rfl
    have hr2 :
        pick3 r20 r21 r22 k₂ =
          qPolyVecFast m2 j2 k2 (applyChartT c2.val (faceVert i₂.val k₂.val)) := by
      fin_cases k₂ <;> rfl
    have hconv' :
        ((-z) * mcVal a2 (pick3 r20 r21 r22 k₂) xp xm y (-(d : ℝ)) s t s' t' +
            (1 + z) * mcVal a2 (pick3 r20 r21 r22 k₂) xp xm y 0 s t s' t') <
          ((-z) * mcVal a1 (pick3 r10 r11 r12 k₁) xp xm y (-(d : ℝ)) s t s' t' +
            (1 + z) * mcVal a1 (pick3 r10 r11 r12 k₁) xp xm y 0 s t s' t') := by
      have ha :
          pick3 (mcVal a2 r20 xp xm y (-(d : ℝ))) (mcVal a2 r21 xp xm y (-(d : ℝ)))
              (mcVal a2 r22 xp xm y (-(d : ℝ))) k₂ s t s' t' =
            mcVal a2 (pick3 r20 r21 r22 k₂) xp xm y (-(d : ℝ)) s t s' t' := by
        fin_cases k₂ <;> rfl
      have hb :
          pick3 (mcVal a2 r20 xp xm y 0) (mcVal a2 r21 xp xm y 0)
              (mcVal a2 r22 xp xm y 0) k₂ s t s' t' =
            mcVal a2 (pick3 r20 r21 r22 k₂) xp xm y 0 s t s' t' := by
        fin_cases k₂ <;> rfl
      have hc' :
          pick3 (mcVal a1 r10 xp xm y (-(d : ℝ))) (mcVal a1 r11 xp xm y (-(d : ℝ)))
              (mcVal a1 r12 xp xm y (-(d : ℝ))) k₁ s t s' t' =
            mcVal a1 (pick3 r10 r11 r12 k₁) xp xm y (-(d : ℝ)) s t s' t' := by
        fin_cases k₁ <;> rfl
      have hd' :
          pick3 (mcVal a1 r10 xp xm y 0) (mcVal a1 r11 xp xm y 0)
              (mcVal a1 r12 xp xm y 0) k₁ s t s' t' =
            mcVal a1 (pick3 r10 r11 r12 k₁) xp xm y 0 s t s' t' := by
        fin_cases k₁ <;> rfl
      rw [ha, hb, hc', hd'] at hconv
      exact hconv
    rw [← mcVal_convex a2 (pick3 r20 r21 r22 k₂) xp xm y (-(d : ℝ)) 0 (-z) (1 + z)
        s t s' t' hsum,
      ← mcVal_convex a1 (pick3 r10 r11 r12 k₁) xp xm y (-(d : ℝ)) 0 (-z) (1 + z)
        s t s' t' hsum,
      ← hdz, hr1, hr2] at hconv'
    exact hconv'
  · simp only [Bool.cond_true] at hend
    simp only [↓reduceIte] at hz
    have hp' := check9_sound
      (addFTerm_mcVal a1 r10 xp xm y d) (addFTerm_mcVal a1 r11 xp xm y d)
      (addFTerm_mcVal a1 r12 xp xm y d) (addFTerm_mcVal a2 r20 xp xm y d)
      (addFTerm_mcVal a2 r21 xp xm y d) (addFTerm_mcVal a2 r22 xp xm y d) hend
    have hα : 0 ≤ 1 - z := by linarith [hz.2]
    have hβ : 0 ≤ z := hz.1
    have hsum : (1 - z) + z = 1 := by ring
    have hdz : (d : ℝ) * z = (1 - z) * (0 : ℝ) + z * (d : ℝ) := by ring
    refine mcVal_separates (i₁ := i₁) (i₂ := i₂) h1 h2 fun k₁ k₂ ↦ ?_
    have h0lt := h0 k₁ k₂ s t s' t' h1_s.2.2.1 h1_s.2.2.2 h2_s.2.2.1 h2_s.2.2.2
    have hplt := hp' k₁ k₂ s t s' t' h1_s.2.2.1 h1_s.2.2.2 h2_s.2.2.1 h2_s.2.2.2
    have hconv := convex_comb_lt hα hβ hsum h0lt hplt
    have hr1 :
        pick3 r10 r11 r12 k₁ =
          qPolyVecFast m2 j2 k2 (applyChartT c2.val (faceVert i₁.val k₁.val)) := by
      fin_cases k₁ <;> rfl
    have hr2 :
        pick3 r20 r21 r22 k₂ =
          qPolyVecFast m2 j2 k2 (applyChartT c2.val (faceVert i₂.val k₂.val)) := by
      fin_cases k₂ <;> rfl
    have hconv' :
        ((1 - z) * mcVal a2 (pick3 r20 r21 r22 k₂) xp xm y 0 s t s' t' +
            z * mcVal a2 (pick3 r20 r21 r22 k₂) xp xm y (d : ℝ) s t s' t') <
          ((1 - z) * mcVal a1 (pick3 r10 r11 r12 k₁) xp xm y 0 s t s' t' +
            z * mcVal a1 (pick3 r10 r11 r12 k₁) xp xm y (d : ℝ) s t s' t') := by
      have ha :
          pick3 (mcVal a2 r20 xp xm y 0) (mcVal a2 r21 xp xm y 0)
              (mcVal a2 r22 xp xm y 0) k₂ s t s' t' =
            mcVal a2 (pick3 r20 r21 r22 k₂) xp xm y 0 s t s' t' := by
        fin_cases k₂ <;> rfl
      have hb :
          pick3 (mcVal a2 r20 xp xm y (d : ℝ)) (mcVal a2 r21 xp xm y (d : ℝ))
              (mcVal a2 r22 xp xm y (d : ℝ)) k₂ s t s' t' =
            mcVal a2 (pick3 r20 r21 r22 k₂) xp xm y (d : ℝ) s t s' t' := by
        fin_cases k₂ <;> rfl
      have hc' :
          pick3 (mcVal a1 r10 xp xm y 0) (mcVal a1 r11 xp xm y 0)
              (mcVal a1 r12 xp xm y 0) k₁ s t s' t' =
            mcVal a1 (pick3 r10 r11 r12 k₁) xp xm y 0 s t s' t' := by
        fin_cases k₁ <;> rfl
      have hd' :
          pick3 (mcVal a1 r10 xp xm y (d : ℝ)) (mcVal a1 r11 xp xm y (d : ℝ))
              (mcVal a1 r12 xp xm y (d : ℝ)) k₁ s t s' t' =
            mcVal a1 (pick3 r10 r11 r12 k₁) xp xm y (d : ℝ) s t s' t' := by
        fin_cases k₁ <;> rfl
      rw [ha, hb, hc', hd'] at hconv
      exact hconv
    rw [← mcVal_convex a2 (pick3 r20 r21 r22 k₂) xp xm y 0 (d : ℝ) (1 - z) z
        s t s' t' hsum,
      ← mcVal_convex a1 (pick3 r10 r11 r12 k₁) xp xm y 0 (d : ℝ) (1 - z) z
        s t s' t' hsum,
      ← hdz, hr1, hr2] at hconv'
    exact hconv'

/-- Soundness of `checkTreeC`: if `checkTreeC` returns `true` on `(c₁, c₂)` and cells
`(m₁, j₁, k₁)` and `(m₂, j₂, k₂)` containing `(u, v)` and `(u', v')`, then there exist
`(X₀, Y₀, D)` with `D > 0` and `X₀^2 + Y₀^2 = D^2` such that
`chartFrame c₁ u v * mcMat X₀ Y₀ (D * z) * (chartFrame c₂ u' v')ᵀ` separates for all `|z| ≤ 1`. -/
theorem checkTreeC_sound {c1 c2 : Fin 6} {m1 j1 k1 m2 j2 k2 : ℕ}
    {u v s t u' v' s' t' : ℝ} {tree : CertTreeC}
    (hc : checkTreeC c1.val c2.val m1 j1 k1 m2 j2 k2 tree = true)
    (h1 : InCellUV m1 j1 k1 u v s t) (h2 : InCellUV m2 j2 k2 u' v' s' t') :
    ∃ X₀ Y₀ D : ℝ, 0 < D ∧ X₀ ^ 2 + Y₀ ^ 2 = D ^ 2 ∧
      ∀ z : ℝ, |z| ≤ 1 →
        Separates (chartFrame c1 u v * mcMat X₀ Y₀ (D * z) * (chartFrame c2 u' v')ᵀ) := by
  induction tree generalizing m1 j1 k1 m2 j2 k2 s t s' t' with
  | l1 p i1 i2 =>
    have heq :
        checkTreeC c1.val c2.val m1 j1 k1 m2 j2 k2 (.l1 p i1 i2) =
          checkL1 c1.val c2.val m1 j1 k1 m2 j2 k2 p i1 i2 := rfl
    rw [heq] at hc
    have hl := checkL1_sound hc h1 h2
    rcases hphase : phaseXYZ p with ⟨xp, xm, y, d⟩
    rw [hphase] at hl
    dsimp only at hl
    exact ⟨(xp : ℝ) - xm, (y : ℝ), (d : ℝ), hl⟩
  | l2 p i1 i2 j1_ j2_ =>
    have heq :
        checkTreeC c1.val c2.val m1 j1 k1 m2 j2 k2 (.l2 p i1 i2 j1_ j2_) =
          cond (checkL1Half c1.val c2.val m1 j1 k1 m2 j2 k2 p i1 i2 false)
               (checkL1Half c1.val c2.val m1 j1 k1 m2 j2 k2 p j1_ j2_ true)
               false := rfl
    rw [heq] at hc
    obtain ⟨hneg, hpos⟩ := cond_false_eq_true hc
    have hln := checkL1Half_sound hneg h1 h2
    have hlp := checkL1Half_sound hpos h1 h2
    rcases hphase : phaseXYZ p with ⟨xp, xm, y, d⟩
    rw [hphase] at hln hlp
    dsimp only at hln hlp
    refine ⟨(xp : ℝ) - xm, (y : ℝ), (d : ℝ), hln.1, hln.2.1, fun z hz ↦ ?_⟩
    rcases abs_le.mp hz with ⟨hz_lo, hz_hi⟩
    by_cases hz0 : 0 ≤ z
    · exact hlp.2.2 z ⟨hz0, hz_hi⟩
    · exact hln.2.2 z ⟨hz_lo, le_of_not_ge hz0⟩
  | s1 t0 t1 t2 t3 ih0 ih1 ih2 ih3 =>
    have heq :
        checkTreeC c1.val c2.val m1 j1 k1 m2 j2 k2 (.s1 t0 t1 t2 t3) =
          cond (checkTreeC c1.val c2.val (m1 + 1) (2 * j1) (2 * k1) m2 j2 k2 t0)
          (cond (checkTreeC c1.val c2.val (m1 + 1) (2 * j1) (2 * k1 + 1) m2 j2 k2 t1)
          (cond (checkTreeC c1.val c2.val (m1 + 1) (2 * j1 + 1) (2 * k1) m2 j2 k2 t2)
                (checkTreeC c1.val c2.val (m1 + 1) (2 * j1 + 1) (2 * k1 + 1) m2 j2 k2 t3)
          false) false) false := rfl
    rw [heq] at hc
    obtain ⟨h0, hc⟩ := cond_false_eq_true hc
    obtain ⟨h1', hc⟩ := cond_false_eq_true hc
    obtain ⟨h2', h3⟩ := cond_false_eq_true hc
    rcases inCellUV_split h1 with ⟨s'', t'', hsub⟩ | ⟨s'', t'', hsub⟩ |
      ⟨s'', t'', hsub⟩ | ⟨s'', t'', hsub⟩
    · exact ih0 h0 hsub h2
    · exact ih1 h1' hsub h2
    · exact ih2 h2' hsub h2
    · exact ih3 h3 hsub h2
  | s2 t0 t1 t2 t3 ih0 ih1 ih2 ih3 =>
    have heq :
        checkTreeC c1.val c2.val m1 j1 k1 m2 j2 k2 (.s2 t0 t1 t2 t3) =
          cond (checkTreeC c1.val c2.val m1 j1 k1 (m2 + 1) (2 * j2) (2 * k2) t0)
          (cond (checkTreeC c1.val c2.val m1 j1 k1 (m2 + 1) (2 * j2) (2 * k2 + 1) t1)
          (cond (checkTreeC c1.val c2.val m1 j1 k1 (m2 + 1) (2 * j2 + 1) (2 * k2) t2)
                (checkTreeC c1.val c2.val m1 j1 k1 (m2 + 1) (2 * j2 + 1) (2 * k2 + 1) t3)
          false) false) false := rfl
    rw [heq] at hc
    obtain ⟨h0, hc⟩ := cond_false_eq_true hc
    obtain ⟨h1', hc⟩ := cond_false_eq_true hc
    obtain ⟨h2', h3⟩ := cond_false_eq_true hc
    rcases inCellUV_split h2 with ⟨s'', t'', hsub⟩ | ⟨s'', t'', hsub⟩ |
      ⟨s'', t'', hsub⟩ | ⟨s'', t'', hsub⟩
    · exact ih0 h0 h1 hsub
    · exact ih1 h1' h1 hsub
    · exact ih2 h2' h1 hsub
    · exact ih3 h3 h1 hsub

/-- Real-case separation certificates (`thm:cert` part (R)): for every chart `c`, sign `sig`,
and parameters `|u|, |v| ≤ 1/2`, `|t| ≤ 1`, the matrix `Fr_c(u, v) M_r(sig, t)` separates. -/
theorem certificates_R (c : Fin 6) (sig : Bool) (u v t : ℝ)
    (hu : |u| ≤ 1 / 2) (hv : |v| ≤ 1 / 2) (ht : |t| ≤ 1) :
    Separates (chartFrame c u v * mrMat sig t) :=
  checkTreeR_sound (certTreeR_valid c sig) (inCellUV_root hu hv) (inCellT_root ht)

/-- Complex-case separation certificates (`thm:cert` part (C)): for every chart pair `(c₁, c₂)`
and `u, v, u', v' ∈ [-1/2, 1/2]`, there exists a phase `(X₀, Y₀, D)` with `D > 0` and
`X₀^2 + Y₀^2 = D^2` such that `Fr_{c₁}(u, v) M_c(X₀, Y₀, D z) Fr_{c₂}(u', v')ᵀ` separates for
all `|z| ≤ 1`. -/
theorem certificates_C (c₁ c₂ : Fin 6) (u v u' v' : ℝ)
    (hu : |u| ≤ 1 / 2) (hv : |v| ≤ 1 / 2) (hu' : |u'| ≤ 1 / 2) (hv' : |v'| ≤ 1 / 2) :
    ∃ X₀ Y₀ D : ℝ, 0 < D ∧ X₀ ^ 2 + Y₀ ^ 2 = D ^ 2 ∧
      ∀ z : ℝ, |z| ≤ 1 →
        Separates (chartFrame c₁ u v * mcMat X₀ Y₀ (D * z) * (chartFrame c₂ u' v')ᵀ) :=
  checkTreeC_sound (certTreeC_valid c₁ c₂) (inCellUV_root hu hv) (inCellUV_root hu' hv')

end Papers.arxiv_2611_11577
