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
public import Papers.arxiv_2611_11577.Embedding
import Mathlib.Tactic

/-!
# Algebraic Reduction for the Regular Icosahedron Rational Face Problem

Centers rational points on opposite faces and uses a complex field automorphism negating `√5`
to reduce the existence of rational points on all 20 faces of `t + s • (R *ᵥ I₀)` to a
complex orthogonal matrix `T ∈ SO(3, ℂ)` whose real linear combinations fail to separate the
ten face intervals.

## Main declarations

- `Papers.arxiv_2611_11577.centering_rational_point`: centering lemma (`lem:center`) producing
  a point `m ∈ Fᵢ` with `s • (R *ᵥ m)` rational.
- `Papers.arxiv_2611_11577.orthogonal_reduction_nonseparating`: algebraic reduction
  (`prop:red`) constructing `T ∈ SO(3, ℂ)` with `¬ Separates (α • re T + β • im T)` for all
  `α, β : ℝ`.

## Source correspondence

- `icosahedron-rational-faces-en.tex`, Lemma `lem:center` and
  Proposition `prop:red` (`arXiv:2611.11577v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2611_11577

open Matrix

/-- Centering lemma (`lem:center`): if opposite faces `Fᵢ` and `-Fᵢ` of `t + s R I₀` both
contain rational points, then `Fᵢ` contains a point `m` such that `s • (R *ᵥ m)` is rational. -/
theorem centering_rational_point (t : Fin 3 → ℝ) (s : ℝ)
    (R : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 10)
    (hp : HasRatPoint t s R (Fin.castAdd 10 i))
    (hq : HasRatPoint t s R (Fin.natAdd 10 i)) :
    ∃ m ∈ face (Fin.castAdd 10 i), IsRat (s • (R *ᵥ m)) := by
  rw [hasRatPoint_iff] at hp hq
  obtain ⟨x, hx, hp_rat⟩ := hp
  rw [isRat_iff] at hp_rat
  obtain ⟨p, hp_eq⟩ := hp_rat
  obtain ⟨y_neg, hy_neg, hq_rat⟩ := hq
  rw [isRat_iff] at hq_rat
  obtain ⟨q, hq_eq⟩ := hq_rat
  rw [face_neg_eq i] at hy_neg
  obtain ⟨y, hy, rfl⟩ := hy_neg
  let m : Fin 3 → ℝ := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  have hconv : Convex ℝ (face (Fin.castAdd 10 i)) := by
    rw [face_def]
    exact convex_convexHull ℝ _
  have hm : m ∈ face (Fin.castAdd 10 i) :=
    hconv hx hy (by norm_num) (by norm_num) (by norm_num)
  refine ⟨m, hm, ?_⟩
  rw [isRat_iff]
  refine ⟨fun c ↦ (p c - q c) / 2, fun c ↦ ?_⟩
  have hpx := hp_eq c
  have hqy := hq_eq c
  have hneg : (R *ᵥ (-y)) c = -(R *ᵥ y) c := by
    rw [mulVec_neg, Pi.neg_apply]
  have hm_mul : (R *ᵥ m) c = (1 / 2 : ℝ) * (R *ᵥ x) c + (1 / 2 : ℝ) * (R *ᵥ y) c := by
    change (R *ᵥ ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)) c = _
    rw [mulVec_add, mulVec_smul, mulVec_smul]
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hpx hqy
  rw [hneg] at hqy
  simp only [Pi.smul_apply, smul_eq_mul, hm_mul]
  push_cast
  linarith

/-- Algebraic reduction (`prop:red`): if every face of `t + s R I₀` contains a rational point
(with `s > 0` and `R ∈ O(3, ℝ)`), then there exists `T ∈ SO(3, ℂ)` such that no real linear
combination `α • re T + β • im T` separates the ten face intervals. -/
theorem orthogonal_reduction_nonseparating (t : Fin 3 → ℝ) (s : ℝ) (hs : 0 < s)
    (R : Matrix (Fin 3) (Fin 3) ℝ) (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hall : ∀ j : Fin 20, HasRatPoint t s R j) :
    ∃ T : Matrix (Fin 3) (Fin 3) ℂ, Tᵀ * T = 1 ∧ T.det = 1 ∧
      ∀ α β : ℝ, ¬ Separates (α • T.map Complex.re + β • T.map Complex.im) := by
  obtain ⟨τ, hτ⟩ := exists_complex_ringAut_sqrt_five
  let fτ : ℝ →+* ℂ := τ.toRingHom.comp Complex.ofRealHom
  let Rτ : Matrix (Fin 3) (Fin 3) ℂ := R.map fτ
  let RC : Matrix (Fin 3) (Fin 3) ℂ := R.map Complex.ofRealHom
  let T : Matrix (Fin 3) (Fin 3) ℂ := Rτᵀ * RC
  have hRRt : R * Rᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hR
  have hRtR : Rᵀ * R = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp hR
  have hRτ_mul : Rτ * Rτᵀ = 1 := by
    ext a b
    have hmul : (R * Rᵀ) a b = (1 : Matrix (Fin 3) (Fin 3) ℝ) a b := congrFun (congrFun hRRt a) b
    have hmap := congrArg fτ hmul
    simp only [Matrix.mul_apply, Matrix.transpose_apply, map_sum, map_mul,
      Matrix.one_apply] at hmap
    convert hmap using 1
    · simp [Rτ, Matrix.mul_apply, Matrix.transpose_apply]
    · simp [Matrix.one_apply]
  have hRC_mul : RCᵀ * RC = 1 := by
    ext a b
    have hmul : (Rᵀ * R) a b = (1 : Matrix (Fin 3) (Fin 3) ℝ) a b := congrFun (congrFun hRtR a) b
    have hmap := congrArg Complex.ofRealHom hmul
    simp only [Matrix.mul_apply, Matrix.transpose_apply, map_sum, map_mul,
      Matrix.one_apply] at hmap
    convert hmap using 1
    · simp [RC, Matrix.mul_apply, Matrix.transpose_apply]
    · simp [Matrix.one_apply]
  have hTT : Tᵀ * T = 1 := by
    dsimp only [T]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    calc
      (RCᵀ * Rτ) * (Rτᵀ * RC) = RCᵀ * (Rτ * Rτᵀ) * RC := by
        simp only [Matrix.mul_assoc]
      _ = RCᵀ * 1 * RC := by rw [hRτ_mul]
      _ = RCᵀ * RC := by rw [Matrix.mul_one]
      _ = 1 := hRC_mul
  have hdet_sq : R.det * R.det = 1 := by
    have h := congrArg Matrix.det hRtR
    simpa [Matrix.det_mul, Matrix.det_transpose] using h
  have hdet_pm : R.det = 1 ∨ R.det = -1 := mul_self_eq_one_iff.mp hdet_sq
  have hRτ_det : Rτ.det = (R.det : ℂ) := by
    have h1 : fτ R.det = Rτ.det := by
      simpa [Rτ] using fτ.map_det R
    rw [← h1]
    rcases hdet_pm with hd | hd <;> simp [hd, fτ]
  have hRC_det : RC.det = (R.det : ℂ) := by
    have h1 : Complex.ofRealHom R.det = RC.det := by
      simpa [RC] using Complex.ofRealHom.map_det R
    simpa [Complex.ofRealHom] using h1.symm
  have hTdet : T.det = 1 := by
    dsimp only [T]
    rw [Matrix.det_mul, Matrix.det_transpose, hRτ_det, hRC_det]
    norm_cast
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  let κ : ℂ := τ (s : ℂ) / (s : ℂ)
  have hdot_κ : ∀ i : Fin 10, ∃ m ∈ face (Fin.castAdd 10 i),
      dotProduct (fun d ↦ (normalConj i d : ℂ)) (T *ᵥ fun e ↦ (m e : ℂ)) =
        κ * (Real.goldenConj : ℂ) ^ 2 := by
    intro i
    obtain ⟨m, hm, hm_rat⟩ :=
      centering_rational_point t s R i (hall (Fin.castAdd 10 i)) (hall (Fin.natAdd 10 i))
    rw [isRat_iff] at hm_rat
    obtain ⟨p, hp⟩ := hm_rat
    refine ⟨m, hm, ?_⟩
    have hnorm : dotProduct (normal i) m = φ ^ 2 := normal_dot_mem_face hm
    have hreal_dot : dotProduct (R *ᵥ normal i) (s • (R *ᵥ m)) = s * φ ^ 2 := by
      rw [dotProduct_smul, smul_eq_mul]
      have hortho : dotProduct (R *ᵥ normal i) (R *ᵥ m) = dotProduct (normal i) m := by
        rw [← Matrix.vecMul_transpose R (normal i), Matrix.dotProduct_mulVec,
          Matrix.vecMul_vecMul, hRtR, Matrix.vecMul_one]
      rw [hortho, hnorm]
    have hrat_dot : ∑ c : Fin 3, ((R *ᵥ normal i) c : ℂ) * (p c : ℂ) =
        (s : ℂ) * (φ : ℂ) ^ 2 := by
      have hcast := congrArg Complex.ofReal hreal_dot
      simp only [dotProduct, Pi.smul_apply, smul_eq_mul] at hcast
      push_cast at hcast
      convert hcast using 2 with c _
      have hpc : (p c : ℂ) = (s : ℂ) * ((R *ᵥ m) c : ℂ) := by
        simpa [Pi.smul_apply, smul_eq_mul] using (congrArg Complex.ofReal (hp c)).symm
      rw [hpc]
    have hτ_dot := congrArg τ hrat_dot
    simp only [map_sum, map_mul, map_pow] at hτ_dot
    have hτ_LHS : ∑ c : Fin 3, τ ((R *ᵥ normal i) c : ℂ) * τ (p c : ℂ) =
        ∑ c : Fin 3, (∑ d : Fin 3, Rτ c d * (normalConj i d : ℂ)) * (p c : ℂ) := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [ringAut_ratCast τ (p c)]
      congr 1
      simp only [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, map_sum,
        map_mul]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      have hnc : τ (normal i d : ℂ) = (normalConj i d : ℂ) := by
        rw [normal_apply, ringAut_ev_of_sqrt_five τ hτ, normalConj_eq_evConj, evConj_apply]
        norm_cast
      rw [hnc]
      rfl
    rw [hτ_LHS, ringAut_goldenRatio_of_sqrt_five τ hτ] at hτ_dot
    have hLHS_T :
        ∑ c : Fin 3, (∑ d : Fin 3, Rτ c d * (normalConj i d : ℂ)) * (p c : ℂ) =
          (s : ℂ) * dotProduct (fun d ↦ (normalConj i d : ℂ)) (T *ᵥ fun e ↦ (m e : ℂ)) := by
      have hp_expand : ∀ c : Fin 3, (p c : ℂ) = (s : ℂ) * ∑ e : Fin 3, RC c e * (m e : ℂ) := by
        intro c
        have hc := congrArg Complex.ofReal (hp c)
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at hc
        push_cast at hc
        simpa [RC, Complex.ofRealHom] using hc.symm
      simp_rw [hp_expand]
      simp only [dotProduct, Matrix.mulVec, T, Matrix.mul_apply, Matrix.transpose_apply,
        Fin.sum_univ_three]
      ring
    rw [hLHS_T] at hτ_dot
    calc
      dotProduct (fun d ↦ (normalConj i d : ℂ)) (T *ᵥ fun e ↦ (m e : ℂ))
          = ((s : ℂ) * dotProduct (fun d ↦ (normalConj i d : ℂ)) (T *ᵥ fun e ↦ (m e : ℂ))) /
              (s : ℂ) := by
            rw [mul_div_cancel_left₀ _ hs_ne]
      _ = (τ (s : ℂ) * (Real.goldenConj : ℂ) ^ 2) / (s : ℂ) := by rw [hτ_dot]
      _ = κ * (Real.goldenConj : ℂ) ^ 2 := by
            dsimp only [κ]
            ring
  refine ⟨T, hTT, hTdet, fun α β hsep ↦ ?_⟩
  let A : Matrix (Fin 3) (Fin 3) ℝ := α • T.map Complex.re + β • T.map Complex.im
  let r₀ : ℝ := (α * κ.re + β * κ.im) * Real.goldenConj ^ 2
  have hr₀ : ∀ i : Fin 10, r₀ ∈ faceInterval A i := by
    intro i
    obtain ⟨m, hm, hdot⟩ := hdot_κ i
    have hre : dotProduct (normalConj i) ((T.map Complex.re) *ᵥ m) =
        κ.re * Real.goldenConj ^ 2 := by
      have h := congrArg Complex.re hdot
      have hL : (dotProduct (fun d ↦ (normalConj i d : ℂ)) (T *ᵥ fun e ↦ (m e : ℂ))).re =
          dotProduct (normalConj i) ((T.map Complex.re) *ᵥ m) := by
        simp [dotProduct, Matrix.mulVec, Complex.re_sum]
      have hR' : (κ * (Real.goldenConj : ℂ) ^ 2).re = κ.re * Real.goldenConj ^ 2 := by
        have hsq : ((Real.goldenConj : ℂ) ^ 2) = ((Real.goldenConj ^ 2 : ℝ) : ℂ) := by
          push_cast; rfl
        rw [hsq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        ring
      linarith
    have him : dotProduct (normalConj i) ((T.map Complex.im) *ᵥ m) =
        κ.im * Real.goldenConj ^ 2 := by
      have h := congrArg Complex.im hdot
      have hL : (dotProduct (fun d ↦ (normalConj i d : ℂ)) (T *ᵥ fun e ↦ (m e : ℂ))).im =
          dotProduct (normalConj i) ((T.map Complex.im) *ᵥ m) := by
        simp [dotProduct, Matrix.mulVec, Complex.im_sum]
      have hR' : (κ * (Real.goldenConj : ℂ) ^ 2).im = κ.im * Real.goldenConj ^ 2 := by
        have hsq : ((Real.goldenConj : ℂ) ^ 2) = ((Real.goldenConj ^ 2 : ℝ) : ℂ) := by
          push_cast; rfl
        rw [hsq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      linarith
    have hA_dot : dotProduct (normalConj i) (A *ᵥ m) = r₀ := by
      dsimp only [A, r₀]
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, hre, him]
      ring
    rw [← hA_dot]
    exact dotProduct_mem_faceInterval A i hm
  rw [separates_iff, Set.eq_empty_iff_forall_notMem] at hsep
  exact hsep r₀ (Set.mem_iInter.mpr hr₀)

end Papers.arxiv_2611_11577
