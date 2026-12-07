module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahryar Zehtabi, Dong-Jun Han, Seyyedali
   Hosseinalipour, Christopher Brinton, "Sporadic Gradient Tracking over Directed Graphs: A
   Theoretical Perspective on Decentralized Federated Learning", arXiv:2602.00791 (v1),
   https://arxiv.org/abs/2602.00791. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.SmallGain
public import Papers.arxiv_2602_00791.SystemRecursions

/-!
# Spectral Radius Bounds for the Coupled Consensus Transition Matrix (`Proposition 4.8`)

Learning-rate sufficiency conditions ensuring `ρ(Ψ^(k)) < 1` (`Proposition 4.8` for the verbatim
`Table 3` transition matrix `Ψ` and repaired `Proposition 4.8'` for `Ψ'`) together with
`Corollaries D.1–D.2` (`nonincreasing` and `constant` learning-rate regimes) for
`arXiv:2602.00791v1`.

## Main declarations

* `lrBoundVerbatim`, `lrBoundSharp`: learning-rate upper bounds of `Proposition 4.8` and its
  repaired counterpart.
* `spectralRadius_psiMat_lt_one`, `spectralRadius_psiMatSharp_lt_one`: proofs that
  `0 < perronRoot Ψ < 1` (`Proposition 4.8`, both verbatim and repaired).
* `nonincreasingLR_spectralRadius_lt_one`: `Corollary D.1` for nonincreasing step sizes.
* `constantLR_constScalars`: `Corollary D.2` guaranteeing time-invariant scalars and constant
  spectral radius `ρ_Ψ ∈ (0, 1)`.

## Source correspondence

Corresponds to `example_paper.tex` (`Proposition 4.8`) and `appendix.tex`
(`Appendix D`).

## Formalization Notes

* Provides both the exact verbatim `Proposition 4.8` bound on `psiMat` and the repaired
  counterpart on `psiMatSharp` incorporating `κ₄'`, `κ₅'`, `κ₇'`, and `c_{B0}`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2602_00791

noncomputable section

section SpectralRadiusHelpers

private lemma perronRoot_psi_pos {m n : ℕ} {P : DecentralizedLoss m n} {M : MixingGraph m}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {S : SpodGTProcess P M μ}
    {L : Matrix (Fin 2) (Fin 2) ℝ} (hL_nn : ∀ i j, 0 ≤ L i j)
    {R_A : Matrix.DirectedRouting M.A} (hA : rhoTildeA S R_A < 1) (k : ℕ)
    (h00 : psi11 S R_A k ≤ L 0 0) : 0 < Matrix.perronRoot L := by
  let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![psi11 S R_A k, 0], ![0, 0]]
  have hD_nn : D.IsEntrywiseNonneg := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [D, psi11_nonneg S R_A hA k]
  have hD_tri : D.IsLowerTriangular := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [D]
  have hD_le : ∀ i j, D i j ≤ L i j := fun i j ↦ by
    fin_cases i <;> fin_cases j
    · exact h00
    · exact hL_nn 0 1
    · exact hL_nn 1 0
    · exact hL_nn 1 1
  have hroot_D : Matrix.perronRoot D = psi11 S R_A k := by
    rw [Matrix.perronRoot_of_isLowerTriangular hD_nn hD_tri]
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 2 ↦ D i i) =
        max (psi11 S R_A k) 0 := by
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le _ _ fun i _ ↦ ?_
        fin_cases i <;> simp [D]
      · exact max_le (Finset.le_sup' (f := fun i : Fin 2 ↦ D i i) (Finset.mem_univ 0))
          (Finset.le_sup' (f := fun i : Fin 2 ↦ D i i) (Finset.mem_univ 1))
    rw [hsup, max_eq_left (psi11_nonneg S R_A hA k)]
  have h11_pos : 0 < psi11 S R_A k := by
    rw [psi11_def]
    have hrA := rhoTildeA_nonneg S R_A
    have hk1 := (kappa1_pos S).le
    have hk6 := (kappa6_pos S R_A hA).le
    have hk3 := (kappa3_pos S).le
    have h2 : 0 ≤ (m : ℝ) * kappa1 S * kappa6 S R_A * kappa3 S * maxEta S k ^ 2 := by positivity
    linarith
  exact h11_pos.trans_le (hroot_D ▸ Matrix.perronRoot_le_of_entrywise_le hD_nn hD_le)

private lemma perronRoot_finTwo_lt_one_of_bounds {L : Matrix (Fin 2) (Fin 2) ℝ}
    (hL_nn : ∀ i j, 0 ≤ L i j) (h00 : L 0 0 < 1) (h11 : L 1 1 < 1)
    (hdet : L 0 1 * L 1 0 < (1 - L 0 0) * (1 - L 1 1)) :
    Matrix.perronRoot L < 1 := by
  let C : Matrix (Fin 2) (Fin 2) ℝ := (1 : Matrix (Fin 2) (Fin 2) ℝ) - L
  have hZ : C.IsZMatrix := by
    rw [Matrix.isZMatrix_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [C]
  have hC00 : 0 < C 0 0 := by simp [C]; linarith
  have hC11 : 0 < C 1 1 := by simp [C]; linarith
  have hCdet : 0 < C.det := by
    rw [Matrix.det_fin_two]
    simp only [C, Matrix.sub_apply, Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true,
      Matrix.one_apply_ne, zero_sub, one_ne_zero]
    linarith
  have hM_iff : C.IsNonsingularMMatrix ↔ 0 < C 0 0 ∧ 0 < C 1 1 ∧ 0 < C.det :=
    (Matrix.isNonsingularMMatrix_finTwo_tfae hZ).out 1 2
  have hM1 : ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - L).IsNonsingularMMatrix := by
    simpa only [one_smul] using hM_iff.mpr ⟨hC00, hC11, hCdet⟩
  have hP_iff : Matrix.perronRoot L < 1 ↔
      ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - L).IsNonsingularMMatrix :=
    (Matrix.tfae_perronRoot_lt hL_nn one_pos).out 1 2
  exact hP_iff.mpr hM1

end SpectralRadiusHelpers

section VerbatimProp48

variable {m n : ℕ} {P : DecentralizedLoss m n} (G : GradDiversity P) {M : MixingGraph m}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (S : SpodGTProcess P M μ)
  (R_A : Matrix.DirectedRouting M.A) (R_B : Matrix.DirectedRouting M.B)

/-- Verbatim learning-rate upper bound of `Proposition 4.8` (`Eq. (14)`). -/
@[expose]
def lrBoundVerbatim : ℝ :=
  (1 / (2 * Real.sqrt (kappa3 S))) * min
    (min
      ((1 / (4 * Real.sqrt ((m : ℝ) + 1))) *
        ((1 - rhoTildeA S R_A) / Real.sqrt (1 + rhoTildeA S R_A)) *
        ((1 - rhoTildeB S R_B) / Real.sqrt (1 + rhoTildeB S R_B)) *
        (1 / Real.sqrt (2 * kappa4 S + (m : ℝ) * kappa5 G S * rho0A S)))
      (Real.sqrt (1 - rhoTildeA S R_A) / Real.sqrt (kappa5 G S)))
    ((1 / (2 * Real.sqrt ((m : ℝ) * ((m : ℝ) + 1)))) *
      ((1 - rhoTildeB S R_B) / Real.sqrt (1 + rhoTildeB S R_B)) *
      (1 / Real.sqrt (kappa5 G S)))

lemma lrBoundVerbatim_def : lrBoundVerbatim G S R_A R_B =
    (1 / (2 * Real.sqrt (kappa3 S))) * min
      (min
        ((1 / (4 * Real.sqrt ((m : ℝ) + 1))) *
          ((1 - rhoTildeA S R_A) / Real.sqrt (1 + rhoTildeA S R_A)) *
          ((1 - rhoTildeB S R_B) / Real.sqrt (1 + rhoTildeB S R_B)) *
          (1 / Real.sqrt (2 * kappa4 S + (m : ℝ) * kappa5 G S * rho0A S)))
        (Real.sqrt (1 - rhoTildeA S R_A) / Real.sqrt (kappa5 G S)))
      ((1 / (2 * Real.sqrt ((m : ℝ) * ((m : ℝ) + 1)))) *
        ((1 - rhoTildeB S R_B) / Real.sqrt (1 + rhoTildeB S R_B)) *
        (1 / Real.sqrt (kappa5 G S))) := rfl

lemma lrBoundVerbatim_pos (hA : rhoTildeA S R_A < 1) (hB : rhoTildeB S R_B < 1) :
    0 < lrBoundVerbatim G S R_A R_B := by
  have hm0 : (0 : ℝ) < m := by have hm := M.hm; exact_mod_cast (by omega : 0 < m)
  have hk3 := kappa3_pos S; have hk4 := kappa4_pos S; have hk5 := kappa5_pos G S
  have hrA := rhoTildeA_nonneg S R_A; have hrB := rhoTildeB_nonneg S R_B
  have hr0A := rho0A_nonneg S
  rw [lrBoundVerbatim_def]
  refine mul_pos (by positivity) (lt_min (lt_min ?_ ?_) ?_)
  · exact mul_pos (mul_pos (mul_pos (by positivity)
      (div_pos (sub_pos.mpr hA) (Real.sqrt_pos.mpr (by linarith))))
      (div_pos (sub_pos.mpr hB) (Real.sqrt_pos.mpr (by linarith))))
      (one_div_pos.mpr (Real.sqrt_pos.mpr (by positivity)))
  · exact div_pos (Real.sqrt_pos.mpr (sub_pos.mpr hA)) (Real.sqrt_pos.mpr hk5)
  · exact mul_pos (mul_pos (by positivity)
      (div_pos (sub_pos.mpr hB) (Real.sqrt_pos.mpr (by linarith))))
      (one_div_pos.mpr (Real.sqrt_pos.mpr hk5))

private lemma verbatim_maxEta_sq_bounds (hA : rhoTildeA S R_A < 1) (hB : rhoTildeB S R_B < 1)
    {k : ℕ} (hmax : maxEta S k < lrBoundVerbatim G S R_A R_B) :
    maxEta S k ^ 2 < (1 - rhoTildeA S R_A) ^ 2 * (1 - rhoTildeB S R_B) ^ 2 /
        (64 * ((m : ℝ) + 1) * (1 + rhoTildeA S R_A) * (1 + rhoTildeB S R_B) *
          kappa3 S * (2 * kappa4 S + (m : ℝ) * kappa5 G S * rho0A S)) ∧
      maxEta S k ^ 2 < (1 - rhoTildeA S R_A) / (4 * kappa3 S * kappa5 G S) ∧
      maxEta S k ^ 2 < (1 - rhoTildeB S R_B) ^ 2 /
        (16 * (m : ℝ) * ((m : ℝ) + 1) * (1 + rhoTildeB S R_B) * kappa3 S * kappa5 G S) := by
  have hm0 : (0 : ℝ) < m := by have hm := M.hm; exact_mod_cast (by omega : 0 < m)
  have hk3 := kappa3_pos S; have hk4 := kappa4_pos S; have hk5 := kappa5_pos G S
  have hrA := rhoTildeA_nonneg S R_A; have hrB := rhoTildeB_nonneg S R_B
  have hr0A := rho0A_nonneg S; have hme := maxEta_nonneg S k
  have hk3_pos : 0 < 1 / (2 * Real.sqrt (kappa3 S)) := by positivity
  have ht1 : maxEta S k < (1 / (2 * Real.sqrt (kappa3 S))) *
      ((1 / (4 * Real.sqrt ((m : ℝ) + 1))) *
        ((1 - rhoTildeA S R_A) / Real.sqrt (1 + rhoTildeA S R_A)) *
        ((1 - rhoTildeB S R_B) / Real.sqrt (1 + rhoTildeB S R_B)) *
        (1 / Real.sqrt (2 * kappa4 S + (m : ℝ) * kappa5 G S * rho0A S))) :=
    hmax.trans_le (by
      rw [lrBoundVerbatim_def]
      exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_left _ _)) hk3_pos.le)
  have ht2 : maxEta S k < (1 / (2 * Real.sqrt (kappa3 S))) *
      (Real.sqrt (1 - rhoTildeA S R_A) / Real.sqrt (kappa5 G S)) :=
    hmax.trans_le (by
      rw [lrBoundVerbatim_def]
      exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_right _ _)) hk3_pos.le)
  have ht3 : maxEta S k < (1 / (2 * Real.sqrt (kappa3 S))) *
      ((1 / (2 * Real.sqrt ((m : ℝ) * ((m : ℝ) + 1)))) *
        ((1 - rhoTildeB S R_B) / Real.sqrt (1 + rhoTildeB S R_B)) *
        (1 / Real.sqrt (kappa5 G S))) :=
    hmax.trans_le (by
      rw [lrBoundVerbatim_def]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) hk3_pos.le)
  refine ⟨?_, ?_, ?_⟩
  · have hlt := pow_lt_pow_left₀ ht1 hme two_ne_zero
    simp only [mul_pow, div_pow, one_pow, Real.sq_sqrt hk3.le,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1),
      Real.sq_sqrt (by linarith : 0 ≤ 1 + rhoTildeA S R_A),
      Real.sq_sqrt (by linarith : 0 ≤ 1 + rhoTildeB S R_B),
      Real.sq_sqrt (by positivity : 0 ≤ 2 * kappa4 S + (m : ℝ) * kappa5 G S * rho0A S)] at hlt
    refine hlt.trans_eq ?_
    field_simp [hk3.ne', (by positivity : (m : ℝ) + 1 ≠ 0),
      (by linarith : 1 + rhoTildeA S R_A ≠ 0), (by linarith : 1 + rhoTildeB S R_B ≠ 0),
      (by positivity : 2 * kappa4 S + (m : ℝ) * kappa5 G S * rho0A S ≠ 0)]
    norm_num
  · have hlt := pow_lt_pow_left₀ ht2 hme two_ne_zero
    simp only [mul_pow, div_pow, one_pow, Real.sq_sqrt hk3.le,
      Real.sq_sqrt (sub_pos.mpr hA).le, Real.sq_sqrt hk5.le] at hlt
    refine hlt.trans_eq ?_
    field_simp [hk3.ne', hk5.ne']
    norm_num
  · have hlt := pow_lt_pow_left₀ ht3 hme two_ne_zero
    simp only [mul_pow, div_pow, one_pow, Real.sq_sqrt hk3.le,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (m : ℝ) * ((m : ℝ) + 1)),
      Real.sq_sqrt (by linarith : 0 ≤ 1 + rhoTildeB S R_B), Real.sq_sqrt hk5.le] at hlt
    refine hlt.trans_eq ?_
    field_simp [hk3.ne', hm0.ne', (by positivity : (m : ℝ) + 1 ≠ 0),
      (by linarith : 1 + rhoTildeB S R_B ≠ 0), hk5.ne']
    norm_num

private lemma verbatim_psi_entries_lt (hA : rhoTildeA S R_A < 1) (hB : rhoTildeB S R_B < 1)
    (k : ℕ) (hmax : maxEta S k < lrBoundVerbatim G S R_A R_B) :
    psi12 S R_A k < (1 - rhoTildeB S R_B) /
        (8 * kappa7 S R_B * (2 * kappa4 S + (m : ℝ) * kappa5 G S * rho0A S)) *
        ((1 - rhoTildeA S R_A) / 4) ∧
      psi11 S R_A k < (3 + rhoTildeA S R_A) / 4 ∧
      psi21 G S R_A R_B k < kappa7 S R_B * (2 * kappa4 S + (m : ℝ) * kappa5 G S * rho0A S) ∧
      psi22 G S R_A R_B k < (7 + rhoTildeB S R_B) / 8 := by
  have hm0 : (0 : ℝ) < m := by have hm := M.hm; exact_mod_cast (by omega : 0 < m)
  have hk1 := kappa1_pos S; have hk3 := kappa3_pos S; have hk4 := kappa4_pos S
  have hk5 := kappa5_pos G S; have hk6 := kappa6_pos S R_A hA; have hk7 := kappa7_pos S R_B hB
  have hrA := rhoTildeA_nonneg S R_A; have hrB := rhoTildeB_nonneg S R_B
  have hr0A := rho0A_nonneg S
  obtain ⟨hsq1, hsq2, hsq3⟩ := verbatim_maxEta_sq_bounds G S R_A R_B hA hB hmax
  have hk6_le : kappa6 S R_A ≤ (1 + rhoTildeA S R_A) / (1 - rhoTildeA S R_A) := by
    rw [kappa6_def]
    exact div_le_div_of_nonneg_right (by rw [rhoTildeA_def]; linarith) (sub_pos.mpr hA).le
  have h12 : psi12 S R_A k <
      (1 - rhoTildeB S R_B) / (8 * kappa7 S R_B * (2 * kappa4 S + (m : ℝ) * kappa5 G S * rho0A S)) *
        ((1 - rhoTildeA S R_A) / 4) := by
    have hpow_le : psi12 S R_A k ≤
        ((1 + rhoTildeA S R_A) / (1 - rhoTildeA S R_A)) * (kappa3 S * maxEta S k ^ 2) := by
      rw [psi12_def, mul_assoc]
      exact mul_le_mul_of_nonneg_right hk6_le (by positivity)
    have hcoeff : ((1 + rhoTildeA S R_A) / (1 - rhoTildeA S R_A)) *
        (kappa3 S * ((1 - rhoTildeA S R_A) ^ 2 * (1 - rhoTildeB S R_B) ^ 2 /
          (64 * ((m : ℝ) + 1) * (1 + rhoTildeA S R_A) * (1 + rhoTildeB S R_B) *
            kappa3 S * (2 * kappa4 S + (m : ℝ) * kappa5 G S * rho0A S)))) =
        (1 - rhoTildeB S R_B) /
          (8 * kappa7 S R_B * (2 * kappa4 S + (m : ℝ) * kappa5 G S * rho0A S)) *
          ((1 - rhoTildeA S R_A) / 4) := by
      rw [kappa7_def]
      field_simp [(sub_pos.mpr hA).ne', (sub_pos.mpr hB).ne', hk3.ne']
      ring
    exact hpow_le.trans_lt ((mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hsq1 hk3)
      (div_pos (by linarith) (sub_pos.mpr hA))).trans_eq hcoeff)
  have h11 : psi11 S R_A k < (3 + rhoTildeA S R_A) / 4 := by
    have hk7_ge : 2 * ((m : ℝ) + 1) ≤ kappa7 S R_B := by
      rw [kappa7_def, le_div_iff₀ (sub_pos.mpr hB)]
      nlinarith only [mul_nonneg (show 0 ≤ 2 * ((m : ℝ) + 1) by positivity) hrB]
    have hk4_ge : 2 * kappa1 S ≤ 2 * kappa4 S + (m : ℝ) * kappa5 G S * rho0A S := by
      linarith only [kappa1_le_kappa4 S, show 0 ≤ (m : ℝ) * kappa5 G S * rho0A S by positivity]
    have h1 : 4 * ((m : ℝ) + 1) * kappa1 S ≤
        kappa7 S R_B * (2 * kappa4 S + (m : ℝ) * kappa5 G S * rho0A S) :=
      calc 4 * ((m : ℝ) + 1) * kappa1 S = (2 * ((m : ℝ) + 1)) * (2 * kappa1 S) := by ring
        _ ≤ kappa7 S R_B * (2 * kappa4 S + (m : ℝ) * kappa5 G S * rho0A S) :=
            mul_le_mul hk7_ge hk4_ge (by positivity) (by positivity)
    have hm_le : 4 * ((m : ℝ) * kappa1 S) ≤ 4 * ((m : ℝ) + 1) * kappa1 S := by
      nlinarith only [hk1.le]
    have h_mk : (m : ℝ) * kappa1 S * (1 - rhoTildeB S R_B) ≤
        8 * kappa7 S R_B * (2 * kappa4 S + (m : ℝ) * kappa5 G S * rho0A S) := by
      have hsub : (m : ℝ) * kappa1 S * (1 - rhoTildeB S R_B) ≤ (m : ℝ) * kappa1 S * 1 :=
        mul_le_mul_of_nonneg_left (by linarith only [hrB]) (by positivity)
      have hle4 : (m : ℝ) * kappa1 S ≤
          8 * kappa7 S R_B * (2 * kappa4 S + (m : ℝ) * kappa5 G S * rho0A S) := by
        have hpos : 0 ≤ (m : ℝ) * kappa1 S := by positivity
        linarith only [h1, hm_le, hpos]
      linarith only [hsub, hle4]
    have hmul : (m : ℝ) * kappa1 S * psi12 S R_A k < (1 - rhoTildeA S R_A) / 4 := by
      refine (mul_lt_mul_of_pos_left h12 (by positivity)).trans_le ?_
      have heq : (m : ℝ) * kappa1 S *
          ((1 - rhoTildeB S R_B) /
            (8 * kappa7 S R_B * (2 * kappa4 S + (m : ℝ) * kappa5 G S * rho0A S)) *
            ((1 - rhoTildeA S R_A) / 4)) =
          ((m : ℝ) * kappa1 S * (1 - rhoTildeB S R_B) /
            (8 * kappa7 S R_B * (2 * kappa4 S + (m : ℝ) * kappa5 G S * rho0A S))) *
            ((1 - rhoTildeA S R_A) / 4) := by ring
      rw [heq]
      exact mul_le_of_le_one_left (div_nonneg (sub_pos.mpr hA).le (by norm_num))
        ((div_le_one (by positivity)).mpr h_mk)
    have hpsi11_eq : psi11 S R_A k =
        (1 + rhoTildeA S R_A) / 2 + (m : ℝ) * kappa1 S * psi12 S R_A k := by
      rw [psi11_def, psi12_def]; ring
    linarith only [hmul, hpsi11_eq]
  have h21 : psi21 G S R_A R_B k <
      kappa7 S R_B * (2 * kappa4 S + (m : ℝ) * kappa5 G S * rho0A S) := by
    have hp1 : kappa4 S * (1 + psi11 S R_A k) < kappa4 S * (2 - (1 - rhoTildeA S R_A) / 4) :=
      mul_lt_mul_of_pos_left (by linarith only [h11]) hk4
    have hp2 : kappa5 G S * kappa3 S * kappa1 S * maxEta S k ^ 2 <
        kappa1 S * ((1 - rhoTildeA S R_A) / 4) := by
      have heq : (kappa5 G S * kappa3 S * kappa1 S) *
          ((1 - rhoTildeA S R_A) / (4 * kappa3 S * kappa5 G S)) =
          kappa1 S * ((1 - rhoTildeA S R_A) / 4) := by
        field_simp [hk3.ne', hk5.ne']
      exact (mul_lt_mul_of_pos_left hsq2 (by positivity)).trans_eq heq
    have hk14 : 0 ≤ (kappa4 S - kappa1 S) * ((1 - rhoTildeA S R_A) / 4) :=
      mul_nonneg (sub_nonneg.mpr (kappa1_le_kappa4 S))
        (div_nonneg (sub_pos.mpr hA).le (by norm_num))
    have hcomb : kappa4 S * (1 + psi11 S R_A k) +
        kappa5 G S * kappa3 S * kappa1 S * maxEta S k ^ 2 < 2 * kappa4 S := by
      linarith only [hp1, hp2, hk14]
    have hmul := mul_lt_mul_of_pos_left hcomb hk7
    rw [psi21_def]
    linarith only [hmul]
  have h22 : psi22 G S R_A R_B k < (7 + rhoTildeB S R_B) / 8 := by
    have hk4_le : kappa7 S R_B * kappa4 S ≤
        8 * kappa7 S R_B * (2 * kappa4 S + (m : ℝ) * kappa5 G S * rho0A S) := by
      have h0 : 0 ≤ (m : ℝ) * kappa5 G S * rho0A S := by positivity
      calc kappa7 S R_B * kappa4 S
          ≤ kappa7 S R_B * (8 * (2 * kappa4 S + (m : ℝ) * kappa5 G S * rho0A S)) :=
            mul_le_mul_of_nonneg_left (by linarith only [hk4, h0]) hk7.le
        _ = _ := by ring
    have hk74 : kappa7 S R_B * kappa4 S * psi12 S R_A k < (1 - rhoTildeB S R_B) / 4 := by
      refine (mul_lt_mul_of_pos_left h12 (mul_pos hk7 hk4)).trans_le ?_
      have heq : (kappa7 S R_B * kappa4 S) *
          ((1 - rhoTildeB S R_B) /
            (8 * kappa7 S R_B * (2 * kappa4 S + (m : ℝ) * kappa5 G S * rho0A S)) *
            ((1 - rhoTildeA S R_A) / 4)) =
          (kappa7 S R_B * kappa4 S /
            (8 * kappa7 S R_B * (2 * kappa4 S + (m : ℝ) * kappa5 G S * rho0A S))) *
            ((1 - rhoTildeA S R_A) * ((1 - rhoTildeB S R_B) / 4)) := by ring
      rw [heq]
      have hA1 : (1 - rhoTildeA S R_A) * ((1 - rhoTildeB S R_B) / 4) ≤
          (1 - rhoTildeB S R_B) / 4 :=
        mul_le_of_le_one_left (div_nonneg (sub_pos.mpr hB).le (by norm_num))
          (by linarith only [hrA])
      exact (mul_le_mul_of_nonneg_left hA1 (by positivity)).trans
        (mul_le_of_le_one_left (div_nonneg (sub_pos.mpr hB).le (by norm_num))
          ((div_le_one (by positivity)).mpr hk4_le))
    have htail : (m : ℝ) * kappa7 S R_B * kappa5 G S * kappa3 S * maxEta S k ^ 2 <
        (1 - rhoTildeB S R_B) / 8 := by
      have hm2 := mul_lt_mul_of_pos_left hsq3
        (show 0 < (m : ℝ) * kappa7 S R_B * kappa5 G S * kappa3 S by positivity)
      have heq : (m : ℝ) * kappa7 S R_B * kappa5 G S * kappa3 S *
          ((1 - rhoTildeB S R_B) ^ 2 /
            (16 * (m : ℝ) * ((m : ℝ) + 1) * (1 + rhoTildeB S R_B) * kappa3 S * kappa5 G S)) =
          (1 - rhoTildeB S R_B) / 8 := by
        rw [kappa7_def]
        field_simp [hm0.ne', (show (m : ℝ) + 1 ≠ 0 by positivity),
          (by linarith only [hrB] : 1 + rhoTildeB S R_B ≠ 0), (sub_pos.mpr hB).ne',
          hk3.ne', hk5.ne']
        ring
      simpa only [mul_assoc] using hm2.trans_eq heq
    rw [psi22_def]
    linarith only [hk74, htail]
  exact ⟨h12, h11, h21, h22⟩

/-- Verbatim `Proposition 4.8` (`proposition:lr`): under `Eq. (14)` on all learning rates
`η_i^(k)`, the verbatim transition matrix `Ψ^(k)` satisfies `0 < ρ(Ψ^(k)) < 1`. -/
theorem spectralRadius_psiMat_lt_one (hA : rhoTildeA S R_A < 1) (hB : rhoTildeB S R_B < 1)
    (k : ℕ) (hη : ∀ i, S.η k i < lrBoundVerbatim G S R_A R_B) :
    0 < Matrix.perronRoot (psiMat G S R_A R_B k) ∧
      Matrix.perronRoot (psiMat G S R_A R_B k) < 1 := by
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  have hm0 : (0 : ℝ) < m := by have hm := M.hm; exact_mod_cast (by omega : 0 < m)
  have hmax : maxEta S k < lrBoundVerbatim G S R_A R_B := by
    rw [maxEta_def, Matrix.maxVecEntry_def, Finset.sup'_lt_iff]
    exact fun i _ ↦ hη i
  obtain ⟨h12, h11, h21, h22⟩ := verbatim_psi_entries_lt G S R_A R_B hA hB k hmax
  have hk4 := kappa4_pos S
  have hk5 := kappa5_pos G S
  have hk7 := kappa7_pos S R_B hB
  have hr0A := rho0A_nonneg S
  have hpsi_nn : ∀ i j : Fin 2, 0 ≤ psiMat G S R_A R_B k i j := fun i j ↦ by
    fin_cases i <;> fin_cases j
    · exact psi11_nonneg S R_A hA k
    · exact psi12_nonneg S R_A hA k
    · change 0 ≤ psi21 G S R_A R_B k
      rw [psi21_def]
      have hp11 := psi11_nonneg S R_A hA k
      have hk1 := (kappa1_pos S).le
      have hk3 := (kappa3_pos S).le
      positivity
    · change 0 ≤ psi22 G S R_A R_B k
      rw [psi22_def]
      have hrB := rhoTildeB_nonneg S R_B
      have hp12 := psi12_nonneg S R_A hA k
      have hk3 := (kappa3_pos S).le
      positivity
  have h00 : psiMat G S R_A R_B k 0 0 < 1 := by simp; linarith only [h11, hA]
  have h11' : psiMat G S R_A R_B k 1 1 < 1 := by simp; linarith only [h22, hB]
  have hdet : psiMat G S R_A R_B k 0 1 * psiMat G S R_A R_B k 1 0 <
      (1 - psiMat G S R_A R_B k 0 0) * (1 - psiMat G S R_A R_B k 1 1) := by
    simp only [psiMat_zero_one, psiMat_one_zero, psiMat_zero_zero, psiMat_one_one]
    have hmul1 : psi12 S R_A k * psi21 G S R_A R_B k ≤
        psi12 S R_A k * (kappa7 S R_B * (2 * kappa4 S + (m : ℝ) * kappa5 G S * rho0A S)) :=
      mul_le_mul_of_nonneg_left h21.le (psi12_nonneg S R_A hA k)
    have hmul2 : psi12 S R_A k * (kappa7 S R_B * (2 * kappa4 S + (m : ℝ) * kappa5 G S * rho0A S)) <
        ((1 - rhoTildeA S R_A) / 4) * ((1 - rhoTildeB S R_B) / 8) := by
      have hpos : 0 < kappa7 S R_B * (2 * kappa4 S + (m : ℝ) * kappa5 G S * rho0A S) := by
        positivity
      have heq : (1 - rhoTildeB S R_B) /
            (8 * kappa7 S R_B * (2 * kappa4 S + (m : ℝ) * kappa5 G S * rho0A S)) *
            ((1 - rhoTildeA S R_A) / 4) *
            (kappa7 S R_B * (2 * kappa4 S + (m : ℝ) * kappa5 G S * rho0A S)) =
          ((1 - rhoTildeA S R_A) / 4) * ((1 - rhoTildeB S R_B) / 8) := by
        field_simp [hpos.ne']
      exact (mul_lt_mul_of_pos_right h12 hpos).trans_eq heq
    have hmul3 : ((1 - rhoTildeA S R_A) / 4) * ((1 - rhoTildeB S R_B) / 8) <
        (1 - psi11 S R_A k) * (1 - psi22 G S R_A R_B k) :=
      mul_lt_mul'' (by linarith only [h11]) (by linarith only [h22])
        (div_nonneg (sub_pos.mpr hA).le (by norm_num))
        (div_nonneg (sub_pos.mpr hB).le (by norm_num))
    exact hmul1.trans_lt (hmul2.trans hmul3)
  exact ⟨perronRoot_psi_pos hpsi_nn hA k (by simp),
    perronRoot_finTwo_lt_one_of_bounds hpsi_nn h00 h11' hdet⟩

end VerbatimProp48

section RepairedProp48AndCorollaries

variable {m n : ℕ} {P : DecentralizedLoss m n} {M : MixingGraph m}
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (S : SpodGTProcess P M μ)
  (R_A : Matrix.DirectedRouting M.A) (R_B : Matrix.DirectedRouting M.B)

/-- Repaired learning-rate upper bound `Proposition 4.8'` guaranteeing `ρ(Ψ'^(k)) < 1` for
the repaired transition matrix `psiMatSharp` incorporating `κ₄'`, `κ₅'`, `κ₇'`, and `c_{B0}`. -/
@[expose]
def lrBoundSharp : ℝ :=
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  let mPiEff := (Matrix.minVecEntry (piHat S))⁻¹ + (m : ℝ)
  let d21 := kappa7Sharp S R_B * (2 * kappa4Sharp S + (m : ℝ) * kappa5Sharp S * rho0A S) +
    cB0 S R_B * (m : ℝ) * kappa1 S
  (1 / (2 * Real.sqrt (kappa3 S))) * min
    (min
      ((1 / (2 * Real.sqrt 2)) *
        ((1 - rhoTildeA S R_A) / Real.sqrt (1 + rhoTildeA S R_A)) *
        Real.sqrt ((1 - rhoTildeB S R_B) / d21))
      (Real.sqrt (1 - rhoTildeA S R_A) / Real.sqrt (kappa5Sharp S)))
    ((1 / (2 * Real.sqrt ((m : ℝ) * mPiEff))) *
      ((1 - rhoTildeB S R_B) / Real.sqrt (1 + rhoTildeB S R_B)) *
      (1 / Real.sqrt (kappa5Sharp S)))

lemma lrBoundSharp_def : lrBoundSharp S R_A R_B =
    have : NeZero m := ⟨by have hm := M.hm; omega⟩
    let mPiEff := (Matrix.minVecEntry (piHat S))⁻¹ + (m : ℝ)
    let d21 := kappa7Sharp S R_B * (2 * kappa4Sharp S + (m : ℝ) * kappa5Sharp S * rho0A S) +
      cB0 S R_B * (m : ℝ) * kappa1 S
    (1 / (2 * Real.sqrt (kappa3 S))) * min
      (min
        ((1 / (2 * Real.sqrt 2)) *
          ((1 - rhoTildeA S R_A) / Real.sqrt (1 + rhoTildeA S R_A)) *
          Real.sqrt ((1 - rhoTildeB S R_B) / d21))
        (Real.sqrt (1 - rhoTildeA S R_A) / Real.sqrt (kappa5Sharp S)))
      ((1 / (2 * Real.sqrt ((m : ℝ) * mPiEff))) *
        ((1 - rhoTildeB S R_B) / Real.sqrt (1 + rhoTildeB S R_B)) *
        (1 / Real.sqrt (kappa5Sharp S))) := rfl

lemma lrBoundSharp_pos (hA : rhoTildeA S R_A < 1) (hB : rhoTildeB S R_B < 1) :
    0 < lrBoundSharp S R_A R_B := by
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  have hm0 : (0 : ℝ) < m := by have hm := M.hm; exact_mod_cast (by omega : 0 < m)
  have hpi := Matrix.minVecEntry_pos_of_pos (piHat_pos S)
  have hk1 := kappa1_pos S; have hk3 := kappa3_pos S; have hk4 := kappa4Sharp_pos S
  have hk5 := kappa5Sharp_pos S; have hk7 := kappa7Sharp_pos S R_B hB
  have hrA := rhoTildeA_nonneg S R_A; have hrB := rhoTildeB_nonneg S R_B
  have hr0A := rho0A_nonneg S; have hcB := cB0_nonneg S R_B
  rw [lrBoundSharp_def]
  refine mul_pos (by positivity) (lt_min (lt_min ?_ ?_) ?_)
  · exact mul_pos (mul_pos (by positivity)
      (div_pos (sub_pos.mpr hA) (Real.sqrt_pos.mpr (by linarith))))
      (Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hB) (by positivity)))
  · exact div_pos (Real.sqrt_pos.mpr (sub_pos.mpr hA)) (Real.sqrt_pos.mpr hk5)
  · exact mul_pos (mul_pos (by positivity)
      (div_pos (sub_pos.mpr hB) (Real.sqrt_pos.mpr (by linarith))))
      (one_div_pos.mpr (Real.sqrt_pos.mpr hk5))

private lemma sharp_maxEta_sq_bounds (hA : rhoTildeA S R_A < 1) (hB : rhoTildeB S R_B < 1)
    {k : ℕ} (hmax : maxEta S k < lrBoundSharp S R_A R_B) :
    have : NeZero m := ⟨by have hm := M.hm; omega⟩
    let mPiEff := (Matrix.minVecEntry (piHat S))⁻¹ + (m : ℝ)
    let d21 := kappa7Sharp S R_B * (2 * kappa4Sharp S + (m : ℝ) * kappa5Sharp S * rho0A S) +
      cB0 S R_B * (m : ℝ) * kappa1 S
    maxEta S k ^ 2 < (1 - rhoTildeA S R_A) ^ 2 * (1 - rhoTildeB S R_B) /
        (32 * (1 + rhoTildeA S R_A) * kappa3 S * d21) ∧
      maxEta S k ^ 2 < (1 - rhoTildeA S R_A) / (4 * kappa3 S * kappa5Sharp S) ∧
      maxEta S k ^ 2 < (1 - rhoTildeB S R_B) ^ 2 /
        (16 * (m : ℝ) * mPiEff * (1 + rhoTildeB S R_B) * kappa3 S * kappa5Sharp S) := by
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  have hm0 : (0 : ℝ) < m := by have hm := M.hm; exact_mod_cast (by omega : 0 < m)
  have hpi := Matrix.minVecEntry_pos_of_pos (piHat_pos S)
  have hk1 := kappa1_pos S; have hk3 := kappa3_pos S; have hk4s := kappa4Sharp_pos S
  have hk5s := kappa5Sharp_pos S; have hk7s := kappa7Sharp_pos S R_B hB
  have hrA := rhoTildeA_nonneg S R_A; have hrB := rhoTildeB_nonneg S R_B
  have hr0A := rho0A_nonneg S; have hcB := cB0_nonneg S R_B
  set mPiEff : ℝ := (Matrix.minVecEntry (piHat S))⁻¹ + (m : ℝ)
  set d21 : ℝ := kappa7Sharp S R_B * (2 * kappa4Sharp S + (m : ℝ) * kappa5Sharp S * rho0A S) +
    cB0 S R_B * (m : ℝ) * kappa1 S
  have hmPi_pos : 0 < mPiEff := by positivity
  have hd21_pos : 0 < d21 := by positivity
  have hme := maxEta_nonneg S k
  have hk3_pos : 0 < 1 / (2 * Real.sqrt (kappa3 S)) := by positivity
  have ht1 : maxEta S k < (1 / (2 * Real.sqrt (kappa3 S))) *
      ((1 / (2 * Real.sqrt 2)) *
        ((1 - rhoTildeA S R_A) / Real.sqrt (1 + rhoTildeA S R_A)) *
        Real.sqrt ((1 - rhoTildeB S R_B) / d21)) :=
    hmax.trans_le (by
      rw [lrBoundSharp_def]
      exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_left _ _)) hk3_pos.le)
  have ht2 : maxEta S k < (1 / (2 * Real.sqrt (kappa3 S))) *
      (Real.sqrt (1 - rhoTildeA S R_A) / Real.sqrt (kappa5Sharp S)) :=
    hmax.trans_le (by
      rw [lrBoundSharp_def]
      exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (min_le_right _ _)) hk3_pos.le)
  have ht3 : maxEta S k < (1 / (2 * Real.sqrt (kappa3 S))) *
      ((1 / (2 * Real.sqrt ((m : ℝ) * mPiEff))) *
        ((1 - rhoTildeB S R_B) / Real.sqrt (1 + rhoTildeB S R_B)) *
        (1 / Real.sqrt (kappa5Sharp S))) :=
    hmax.trans_le (by
      rw [lrBoundSharp_def]
      exact mul_le_mul_of_nonneg_left (min_le_right _ _) hk3_pos.le)
  refine ⟨?_, ?_, ?_⟩
  · have hlt := pow_lt_pow_left₀ ht1 hme two_ne_zero
    simp only [mul_pow, div_pow, one_pow, Real.sq_sqrt hk3.le, Real.sq_sqrt zero_le_two,
      Real.sq_sqrt (by linarith : 0 ≤ 1 + rhoTildeA S R_A),
      Real.sq_sqrt (div_nonneg (sub_pos.mpr hB).le hd21_pos.le)] at hlt
    refine hlt.trans_eq ?_
    field_simp [hk3.ne', (by linarith : 1 + rhoTildeA S R_A ≠ 0), hd21_pos.ne']
    norm_num
  · have hlt := pow_lt_pow_left₀ ht2 hme two_ne_zero
    simp only [mul_pow, div_pow, one_pow, Real.sq_sqrt hk3.le,
      Real.sq_sqrt (sub_pos.mpr hA).le, Real.sq_sqrt hk5s.le] at hlt
    refine hlt.trans_eq ?_
    field_simp [hk3.ne', hk5s.ne']
    norm_num
  · have hlt := pow_lt_pow_left₀ ht3 hme two_ne_zero
    simp only [mul_pow, div_pow, one_pow, Real.sq_sqrt hk3.le,
      Real.sq_sqrt (mul_nonneg hm0.le hmPi_pos.le),
      Real.sq_sqrt (by linarith : 0 ≤ 1 + rhoTildeB S R_B), Real.sq_sqrt hk5s.le] at hlt
    refine hlt.trans_eq ?_
    dsimp [mPiEff]
    field_simp [hk3.ne', hm0.ne', hpi.ne', hmPi_pos.ne',
      (by linarith : 1 + rhoTildeB S R_B ≠ 0), hk5s.ne']
    ring

/-- Entrywise upper bounds on `psiMatSharp` under the `Proposition 4.8'` bound. -/
lemma sharp_psi_entries_lt (hA : rhoTildeA S R_A < 1) (hB : rhoTildeB S R_B < 1)
    (k : ℕ) (hmax : maxEta S k < lrBoundSharp S R_A R_B) :
    let d21 := kappa7Sharp S R_B * (2 * kappa4Sharp S + (m : ℝ) * kappa5Sharp S * rho0A S) +
      cB0 S R_B * (m : ℝ) * kappa1 S
    psi12 S R_A k < ((1 - rhoTildeA S R_A) / 4) * ((1 - rhoTildeB S R_B) / (8 * d21)) ∧
      psi11 S R_A k < (3 + rhoTildeA S R_A) / 4 ∧
      psi21Sharp S R_A R_B k < d21 ∧
      psi22Sharp S R_A R_B k < (7 + rhoTildeB S R_B) / 8 := by
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  have hm0 : (0 : ℝ) < m := by have hm := M.hm; exact_mod_cast (by omega : 0 < m)
  have hpi := Matrix.minVecEntry_pos_of_pos (piHat_pos S)
  have hk1 := kappa1_pos S; have hk3 := kappa3_pos S
  have hk4s := kappa4Sharp_pos S; have hk5s := kappa5Sharp_pos S
  have hk6 := kappa6_pos S R_A hA; have hk7s := kappa7Sharp_pos S R_B hB
  have hrA := rhoTildeA_nonneg S R_A; have hrB := rhoTildeB_nonneg S R_B
  have hr0A := rho0A_nonneg S; have hcB := cB0_nonneg S R_B
  set mPiEff : ℝ := (Matrix.minVecEntry (piHat S))⁻¹ + (m : ℝ)
  set d21 : ℝ := kappa7Sharp S R_B * (2 * kappa4Sharp S + (m : ℝ) * kappa5Sharp S * rho0A S) +
    cB0 S R_B * (m : ℝ) * kappa1 S
  have hmPi_pos : 0 < mPiEff := by positivity
  have hd21_pos : 0 < d21 := by positivity
  obtain ⟨hsq1, hsq2, hsq3⟩ := sharp_maxEta_sq_bounds S R_A R_B hA hB hmax
  have hk6_le : kappa6 S R_A ≤ (1 + rhoTildeA S R_A) / (1 - rhoTildeA S R_A) := by
    rw [kappa6_def]
    exact div_le_div_of_nonneg_right (by rw [rhoTildeA_def]; linarith) (sub_pos.mpr hA).le
  have h12 : psi12 S R_A k < ((1 - rhoTildeA S R_A) / 4) * ((1 - rhoTildeB S R_B) / (8 * d21)) := by
    have hpow_le : psi12 S R_A k ≤
        ((1 + rhoTildeA S R_A) / (1 - rhoTildeA S R_A)) * (kappa3 S * maxEta S k ^ 2) := by
      rw [psi12_def, mul_assoc]
      exact mul_le_mul_of_nonneg_right hk6_le (by positivity)
    have hcoeff : ((1 + rhoTildeA S R_A) / (1 - rhoTildeA S R_A)) *
        (kappa3 S * ((1 - rhoTildeA S R_A) ^ 2 * (1 - rhoTildeB S R_B) /
          (32 * (1 + rhoTildeA S R_A) * kappa3 S * d21))) =
        ((1 - rhoTildeA S R_A) / 4) * ((1 - rhoTildeB S R_B) / (8 * d21)) := by
      field_simp [(sub_pos.mpr hA).ne', hk3.ne', hd21_pos.ne']
      ring
    exact hpow_le.trans_lt ((mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hsq1 hk3)
      (div_pos (by linarith) (sub_pos.mpr hA))).trans_eq hcoeff)
  have hm_le_inv_pi : (m : ℝ) ≤ (Matrix.minVecEntry (piHat S))⁻¹ := by
    have hmin_le : Matrix.minVecEntry (piHat S) ≤ (m : ℝ)⁻¹ := by
      simpa using Matrix.minVecEntry_le_inv_card_of_sum_eq_one (piHat_sum S)
    exact (le_inv_comm₀ hpi hm0).mp hmin_le
  have h11 : psi11 S R_A k < (3 + rhoTildeA S R_A) / 4 := by
    have hk7_ge : 4 * (m : ℝ) ≤ kappa7Sharp S R_B := by
      rw [kappa7Sharp_def, le_div_iff₀ (sub_pos.mpr hB)]
      have hmp : 4 * (m : ℝ) ≤ 2 * mPiEff := by dsimp [mPiEff]; linarith only [hm_le_inv_pi]
      have hmul : 2 * mPiEff * 1 ≤ 2 * mPiEff * (1 + rhoTildeB S R_B) :=
        mul_le_mul_of_nonneg_left (by linarith only [hrB]) (by positivity)
      have hle_sub : 4 * (m : ℝ) * (1 - rhoTildeB S R_B) ≤ 4 * (m : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (by linarith only [hrB]) (by positivity)
      linarith only [hmp, hmul, hle_sub]
    have hk4_ge : 2 * kappa1 S ≤ 2 * kappa4Sharp S := by
      rw [kappa4Sharp_def]; linarith only [kappa1_le_kappa4 S, kappa4_pos S]
    have h1 : 8 * (m : ℝ) * kappa1 S ≤ kappa7Sharp S R_B * (2 * kappa4Sharp S) :=
      calc 8 * (m : ℝ) * kappa1 S = (4 * (m : ℝ)) * (2 * kappa1 S) := by ring
        _ ≤ kappa7Sharp S R_B * (2 * kappa4Sharp S) :=
            mul_le_mul hk7_ge hk4_ge (by positivity) (by positivity)
    have hle_d21 : (m : ℝ) * kappa1 S ≤ d21 := by
      have hnon : 0 ≤ kappa7Sharp S R_B * ((m : ℝ) * kappa5Sharp S * rho0A S) +
          cB0 S R_B * (m : ℝ) * kappa1 S := by positivity
      have hpos : 0 ≤ (m : ℝ) * kappa1 S := by positivity
      have hd : d21 = kappa7Sharp S R_B * (2 * kappa4Sharp S) +
          (kappa7Sharp S R_B * ((m : ℝ) * kappa5Sharp S * rho0A S) +
            cB0 S R_B * (m : ℝ) * kappa1 S) := by dsimp [d21]; ring
      linarith only [h1, hnon, hpos, hd]
    have h_mk : (m : ℝ) * kappa1 S * (1 - rhoTildeB S R_B) ≤ 8 * d21 := by
      have hsub : (m : ℝ) * kappa1 S * (1 - rhoTildeB S R_B) ≤ (m : ℝ) * kappa1 S * 1 :=
        mul_le_mul_of_nonneg_left (by linarith only [hrB]) (by positivity)
      have hpos : 0 ≤ (m : ℝ) * kappa1 S := by positivity
      linarith only [hsub, hle_d21, hpos]
    have hmul : (m : ℝ) * kappa1 S * psi12 S R_A k < (1 - rhoTildeA S R_A) / 4 := by
      refine (mul_lt_mul_of_pos_left h12 (by positivity)).trans_le ?_
      have heq : (m : ℝ) * kappa1 S *
          (((1 - rhoTildeA S R_A) / 4) * ((1 - rhoTildeB S R_B) / (8 * d21))) =
          ((m : ℝ) * kappa1 S * (1 - rhoTildeB S R_B) / (8 * d21)) *
            ((1 - rhoTildeA S R_A) / 4) := by ring
      rw [heq]
      exact mul_le_of_le_one_left (div_nonneg (sub_pos.mpr hA).le (by norm_num))
        ((div_le_one (by positivity)).mpr h_mk)
    have hpsi11_eq : psi11 S R_A k =
        (1 + rhoTildeA S R_A) / 2 + (m : ℝ) * kappa1 S * psi12 S R_A k := by
      rw [psi11_def, psi12_def]; ring
    linarith only [hmul, hpsi11_eq]
  have hk1_lt_k4s : kappa1 S ≤ kappa4Sharp S := by
    rw [kappa4Sharp_def]; linarith only [kappa1_le_kappa4 S, kappa4_pos S]
  have h21 : psi21Sharp S R_A R_B k < d21 := by
    have hp1 : kappa4Sharp S * (1 + psi11 S R_A k) <
        kappa4Sharp S * (2 - (1 - rhoTildeA S R_A) / 4) :=
      mul_lt_mul_of_pos_left (by linarith only [h11]) hk4s
    have hp2 : kappa5Sharp S * kappa3 S * kappa1 S * maxEta S k ^ 2 <
        kappa1 S * ((1 - rhoTildeA S R_A) / 4) := by
      have heq : (kappa5Sharp S * kappa3 S * kappa1 S) *
          ((1 - rhoTildeA S R_A) / (4 * kappa3 S * kappa5Sharp S)) =
          kappa1 S * ((1 - rhoTildeA S R_A) / 4) := by
        field_simp [hk3.ne', hk5s.ne']
      exact (mul_lt_mul_of_pos_left hsq2 (by positivity)).trans_eq heq
    have hk14 : 0 ≤ (kappa4Sharp S - kappa1 S) * ((1 - rhoTildeA S R_A) / 4) :=
      mul_nonneg (sub_nonneg.mpr hk1_lt_k4s) (div_nonneg (sub_pos.mpr hA).le (by norm_num))
    have hcomb : kappa4Sharp S * (1 + psi11 S R_A k) +
        kappa5Sharp S * kappa3 S * kappa1 S * maxEta S k ^ 2 < 2 * kappa4Sharp S := by
      linarith only [hp1, hp2, hk14]
    have hmul := mul_lt_mul_of_pos_left hcomb hk7s
    rw [psi21Sharp_def]
    dsimp [d21]
    linarith only [hmul]
  have h22 : psi22Sharp S R_A R_B k < (7 + rhoTildeB S R_B) / 8 := by
    have hk4_le : kappa7Sharp S R_B * kappa4Sharp S ≤ 8 * d21 := by
      have h0 : 0 ≤ kappa7Sharp S R_B * (kappa4Sharp S + (m : ℝ) * kappa5Sharp S * rho0A S) +
          cB0 S R_B * (m : ℝ) * kappa1 S := by positivity
      have hk_pos : 0 ≤ kappa7Sharp S R_B * kappa4Sharp S := by positivity
      have hd : d21 = kappa7Sharp S R_B * kappa4Sharp S +
          (kappa7Sharp S R_B * (kappa4Sharp S + (m : ℝ) * kappa5Sharp S * rho0A S) +
            cB0 S R_B * (m : ℝ) * kappa1 S) := by dsimp [d21]; ring
      linarith only [h0, hk_pos, hd]
    have hk74 : kappa7Sharp S R_B * kappa4Sharp S * psi12 S R_A k < (1 - rhoTildeB S R_B) / 4 := by
      refine (mul_lt_mul_of_pos_left h12 (mul_pos hk7s hk4s)).trans_le ?_
      have heq : (kappa7Sharp S R_B * kappa4Sharp S) *
          (((1 - rhoTildeA S R_A) / 4) * ((1 - rhoTildeB S R_B) / (8 * d21))) =
          (kappa7Sharp S R_B * kappa4Sharp S / (8 * d21)) *
            ((1 - rhoTildeA S R_A) * ((1 - rhoTildeB S R_B) / 4)) := by ring
      rw [heq]
      have hA1 : (1 - rhoTildeA S R_A) * ((1 - rhoTildeB S R_B) / 4) ≤
          (1 - rhoTildeB S R_B) / 4 :=
        mul_le_of_le_one_left (div_nonneg (sub_pos.mpr hB).le (by norm_num))
          (by linarith only [hrA])
      exact (mul_le_mul_of_nonneg_left hA1 (by positivity)).trans
        (mul_le_of_le_one_left (div_nonneg (sub_pos.mpr hB).le (by norm_num))
          ((div_le_one (by positivity)).mpr hk4_le))
    have htail : (m : ℝ) * kappa7Sharp S R_B * kappa5Sharp S * kappa3 S * maxEta S k ^ 2 <
        (1 - rhoTildeB S R_B) / 8 := by
      have hm2 := mul_lt_mul_of_pos_left hsq3
        (show 0 < (m : ℝ) * kappa7Sharp S R_B * kappa5Sharp S * kappa3 S by positivity)
      have heq : (m : ℝ) * kappa7Sharp S R_B * kappa5Sharp S * kappa3 S *
          ((1 - rhoTildeB S R_B) ^ 2 /
            (16 * (m : ℝ) * mPiEff * (1 + rhoTildeB S R_B) * kappa3 S * kappa5Sharp S)) =
          (1 - rhoTildeB S R_B) / 8 := by
        rw [kappa7Sharp_def]
        dsimp [mPiEff]
        field_simp [hm0.ne', hmPi_pos.ne', (by linarith only [hrB] : 1 + rhoTildeB S R_B ≠ 0),
          (sub_pos.mpr hB).ne', hk3.ne', hk5s.ne']
        ring
      simpa only [mul_assoc] using hm2.trans_eq heq
    rw [psi22Sharp_def]
    linarith only [hk74, htail]
  exact ⟨h12, h11, h21, h22⟩

/-- Repaired `Proposition 4.8'`: under `S.η k i < lrBoundSharp S R_A R_B`, the repaired
transition matrix `psiMatSharp S R_A R_B k` satisfies `0 < ρ(Ψ'^(k)) < 1`. -/
theorem spectralRadius_psiMatSharp_lt_one (hA : rhoTildeA S R_A < 1) (hB : rhoTildeB S R_B < 1)
    (k : ℕ) (hη : ∀ i, S.η k i < lrBoundSharp S R_A R_B) :
    0 < Matrix.perronRoot (psiMatSharp S R_A R_B k) ∧
      Matrix.perronRoot (psiMatSharp S R_A R_B k) < 1 := by
  have : NeZero m := ⟨by have hm := M.hm; omega⟩
  have hm0 : (0 : ℝ) < m := by have hm := M.hm; exact_mod_cast (by omega : 0 < m)
  have hmax : maxEta S k < lrBoundSharp S R_A R_B := by
    rw [maxEta_def, Matrix.maxVecEntry_def, Finset.sup'_lt_iff]
    exact fun i _ ↦ hη i
  obtain ⟨h12, h11, h21, h22⟩ := sharp_psi_entries_lt S R_A R_B hA hB k hmax
  have hk1 := kappa1_pos S; have hk4s := kappa4Sharp_pos S; have hk5s := kappa5Sharp_pos S
  have hk7s := kappa7Sharp_pos S R_B hB; have hr0A := rho0A_nonneg S; have hcB := cB0_nonneg S R_B
  set d21 : ℝ := kappa7Sharp S R_B * (2 * kappa4Sharp S + (m : ℝ) * kappa5Sharp S * rho0A S) +
    cB0 S R_B * (m : ℝ) * kappa1 S
  have hd21_pos : 0 < d21 := by positivity
  have hpsi_nn := psiMatSharp_nonneg S R_A R_B hA hB k
  have h00 : psiMatSharp S R_A R_B k 0 0 < 1 := by simp; linarith only [h11, hA]
  have h11' : psiMatSharp S R_A R_B k 1 1 < 1 := by simp; linarith only [h22, hB]
  have hdet : psiMatSharp S R_A R_B k 0 1 * psiMatSharp S R_A R_B k 1 0 <
      (1 - psiMatSharp S R_A R_B k 0 0) * (1 - psiMatSharp S R_A R_B k 1 1) := by
    simp only [psiMatSharp_zero_one, psiMatSharp_one_zero, psiMatSharp_zero_zero,
      psiMatSharp_one_one]
    have hmul1 : psi12 S R_A k * psi21Sharp S R_A R_B k ≤ psi12 S R_A k * d21 :=
      mul_le_mul_of_nonneg_left h21.le (psi12_nonneg S R_A hA k)
    have hmul2 : psi12 S R_A k * d21 <
        ((1 - rhoTildeA S R_A) / 4) * ((1 - rhoTildeB S R_B) / 8) := by
      have heq : ((1 - rhoTildeA S R_A) / 4) * ((1 - rhoTildeB S R_B) / (8 * d21)) * d21 =
          ((1 - rhoTildeA S R_A) / 4) * ((1 - rhoTildeB S R_B) / 8) := by
        field_simp [hd21_pos.ne']
      exact (mul_lt_mul_of_pos_right h12 hd21_pos).trans_eq heq
    have hmul3 : ((1 - rhoTildeA S R_A) / 4) * ((1 - rhoTildeB S R_B) / 8) <
        (1 - psi11 S R_A k) * (1 - psi22Sharp S R_A R_B k) :=
      mul_lt_mul'' (by linarith only [h11]) (by linarith only [h22])
        (div_nonneg (sub_pos.mpr hA).le (by norm_num))
        (div_nonneg (sub_pos.mpr hB).le (by norm_num))
    exact hmul1.trans_lt (hmul2.trans hmul3)
  exact ⟨perronRoot_psi_pos hpsi_nn hA k (by simp),
    perronRoot_finTwo_lt_one_of_bounds hpsi_nn h00 h11' hdet⟩

/-- `Corollary D.1` (`corollary:nonincreasing`): if client learning rates are nonincreasing and
satisfy the initial `Proposition 4.8` / `4.8'` constraint at `k = 0`, then `0 < ρ(Ψ'^(k)) < 1`
(and `0 < ρ(Ψ^(k)) < 1`) for all `k ≥ 0`. -/
theorem nonincreasingLR_spectralRadius_lt_one (G : GradDiversity P) (hA : rhoTildeA S R_A < 1)
    (hB : rhoTildeB S R_B < 1) (hanti : ∀ k i, S.η (k + 1) i ≤ S.η k i) :
    ((∀ i, S.η 0 i < lrBoundSharp S R_A R_B) →
      ∀ k, 0 < Matrix.perronRoot (psiMatSharp S R_A R_B k) ∧
        Matrix.perronRoot (psiMatSharp S R_A R_B k) < 1) ∧
    ((∀ i, S.η 0 i < lrBoundVerbatim G S R_A R_B) →
      ∀ k, 0 < Matrix.perronRoot (psiMat G S R_A R_B k) ∧
        Matrix.perronRoot (psiMat G S R_A R_B k) < 1) := by
  refine ⟨fun h0 k ↦ spectralRadius_psiMatSharp_lt_one S R_A R_B hA hB k fun i ↦ ?_,
    fun h0 k ↦ spectralRadius_psiMat_lt_one G S R_A R_B hA hB k fun i ↦ ?_⟩
  · exact (eta_le_zero_of_antitone S hanti k i).trans_lt (h0 i)
  · exact (eta_le_zero_of_antitone S hanti k i).trans_lt (h0 i)

/-- `Corollary D.2` (`corollary:constant`): under constant learning rates `η_i^(k) = η_i^(0)`
satisfying the initial constraint, all `Table 3` scalars (repaired and verbatim) are constant in
`k` and there exists `ρ_Ψ ∈ (0, 1)` such that `ρ(Ψ'^(k)) = ρ_Ψ` for all `k ≥ 0`. -/
theorem constantLR_constScalars (G : GradDiversity P) (hA : rhoTildeA S R_A < 1)
    (hB : rhoTildeB S R_B < 1) (hconst : ∀ k i, S.η k i = S.η 0 i)
    (h0 : ∀ i, S.η 0 i < lrBoundSharp S R_A R_B) :
    (∀ k, psiMatSharp S R_A R_B k = psiMatSharp S R_A R_B 0 ∧
      gammaVecSharp G S R_A R_B k = gammaVecSharp G S R_A R_B 0 ∧
      omegaVecSharp G S R_A R_B k = omegaVecSharp G S R_A R_B 0 ∧
      psi0VecSharp S R_B k = psi0VecSharp S R_B 0 ∧
      gamma0Sharp G S k = gamma0Sharp G S 0 ∧
      omega0Sharp G S k = omega0Sharp G S 0) ∧
    ∃ ρ_Ψ ∈ Set.Ioo (0 : ℝ) 1, ∀ k, Matrix.perronRoot (psiMatSharp S R_A R_B k) = ρ_Ψ := by
  have hspec0 := spectralRadius_psiMatSharp_lt_one S R_A R_B hA hB 0 h0
  refine ⟨fun k ↦ ?_, Matrix.perronRoot (psiMatSharp S R_A R_B 0), hspec0, fun k ↦ ?_⟩
  · have hc := constLR_scalars_eq G S R_A R_B hconst k
    exact ⟨hc.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.1,
      hc.2.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  · rw [(constLR_scalars_eq G S R_A R_B hconst k).2.2.2.1]

end RepairedProp48AndCorollaries

end

end Papers.arxiv_2602_00791
