module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaku Omiya, Pierre-Louis Poirion, Akiko
   Takeda, "Convergence Analysis of Randomized Subspace Normalized SGD under Heavy-Tailed
   Noise", arXiv:2601.20399 (v2), https://arxiv.org/abs/2601.20399. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20399.HaarQuadratic

import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Randomized Subspace Normalized Gradient Descent (`RS-NGD`) Convergence

Expectation and high-probability stationarity bounds for deterministic-gradient Randomized
Subspace Normalized Gradient Descent (`RS-NGD`) under standard Lean axioms for the formalization
of `arXiv:2601.20399v2`.

## Main declarations

- `thm_rngd_exp`: expectation convergence bound for `RS-NGD` under lower-boundedness, Lipschitz
  gradient smoothness, and matrix-valued quadratic smoothness (`Lmat`).
- `thm_rngd_hp`: high-probability convergence bound for `RS-NGD` under lower-boundedness and
  `L`-smoothness via sequential Hoeffding martingale concentration and initial-gradient bounding.

## Source correspondence

- `arxiv.tex:3087-3208` (`app:rngd`, `thm:RNGD_exp`, `eq:sum_rngd`)
- `arxiv.tex:3210-3482` (`thm:RNGD_hp`, `eq:hp_rngd_base`, `eq:hp_mds`, `eq:RNGDconv`,
  `eq:grad_growth`)
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped BigOperators InnerProductSpace RealInnerProductSpace Matrix

namespace Papers.arxiv_2601_20399

/-! ### 1. Deterministic Descent Telescopes, Gradient Growth, and Step Disintegration -/

section Helpers

private lemma measurable_matrix_toEuclideanLin {m n : ℕ} {α : Type*} [MeasurableSpace α]
    {M : α → Matrix (Fin m) (Fin n) ℝ} (hM : Measurable M)
    {v : α → EuclideanSpace ℝ (Fin n)} (hv : Measurable v) :
    Measurable (fun a ↦ (M a).toEuclideanLin (v a)) := by
  have hfun : (fun a ↦ (M a).toEuclideanLin (v a)) =
      fun a ↦ WithLp.toLp 2 (fun i : Fin m ↦ ∑ j : Fin n, M a i j * v a j) := by
    ext a i; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [hfun]
  refine (WithLp.measurable_toLp 2 (Fin m → ℝ)).comp (measurable_pi_iff.mpr fun i ↦ ?_)
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    ((Matrix.measurable_apply (i := i) (j := j)).comp hM).mul
      ((measurable_pi_apply j).comp ((WithLp.measurable_ofLp 2 (Fin n → ℝ)).comp hv))

private lemma measurable_matrix_transpose {m n : ℕ} {α : Type*} [MeasurableSpace α]
    {M : α → Matrix (Fin m) (Fin n) ℝ} (hM : Measurable M) :
    Measurable (fun a ↦ (M a)ᵀ) :=
  (continuous_id.matrix_transpose :
    Continuous fun A : Matrix (Fin m) (Fin n) ℝ ↦ Aᵀ).measurable.comp hM

private lemma norm_toEuclideanLin_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    open scoped Matrix.Norms.L2Operator in ‖A.toEuclideanLin v‖ ≤ ‖A‖ * ‖v‖ :=
  open scoped Matrix.Norms.L2Operator in
  (LinearMap.toContinuousLinearMap A.toEuclideanLin).le_opNorm v

private lemma rpow_neg_mul_self {t : ℝ} (ht : 0 < t) (u : ℝ) : t ^ (-u) * t = t ^ (1 - u) := by
  calc t ^ (-u) * t = t ^ (-u) * t ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = t ^ (-u + 1) := (Real.rpow_add ht (-u) 1).symm
    _ = t ^ (1 - u) := by ring_nf

private lemma mul_sqrt_eq_rpow_three_halves {x : ℝ} (hx : 0 < x) :
    x * Real.sqrt x = x ^ (3 / 2 : ℝ) := by
  calc x * Real.sqrt x = x ^ (1 : ℝ) * x ^ (1 / 2 : ℝ) := by rw [Real.rpow_one, Real.sqrt_eq_rpow]
    _ = x ^ ((1 : ℝ) + 1 / 2) := (Real.rpow_add hx 1 (1 / 2)).symm
    _ = x ^ (3 / 2 : ℝ) := by norm_num

private lemma sum_range_sub_left (f : ℕ → ℝ) (T : ℕ) :
    ∑ k ∈ Finset.range T, (f k - f (k + 1)) = f 0 - f T := by
  induction T with
  | zero => simp
  | succ T ih => rw [Finset.sum_range_succ, ih]; ring

private lemma sum_norm_transpose_le_matrixSmooth {d r : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Lmat : Matrix (Fin d) (Fin d) ℝ} (hF : BddBelow (Set.range F))
    (hmat : HasMatrixSmoothness Lmat F gradF) (x0 : EuclideanSpace ℝ (Fin d)) (etaBar : ℝ)
    (Pseq : ℕ → Matrix (Fin d) (Fin r) ℝ) (T : ℕ) :
    etaBar * ∑ k ∈ Finset.range T,
        ‖(Pseq k)ᵀ.toEuclideanLin (gradF (rsNGDIter gradF x0 etaBar Pseq k))‖ ≤
      deltaZero F x0 +
        (etaBar ^ 2 / 2) * ∑ k ∈ Finset.range T,
          ⟪rsNSGDDir (Pseq k) (gradF (rsNGDIter gradF x0 etaBar Pseq k)),
            Lmat.toEuclideanLin
              (rsNSGDDir (Pseq k) (gradF (rsNGDIter gradF x0 etaBar Pseq k)))⟫_ℝ := by
  let x := rsNGDIter gradF x0 etaBar Pseq
  let G := fun k ↦ rsNSGDDir (Pseq k) (gradF (x k))
  have hstep (k : ℕ) : etaBar * ‖(Pseq k)ᵀ.toEuclideanLin (gradF (x k))‖ ≤
      (F (x k) - F (x (k + 1))) + (etaBar ^ 2 / 2) * ⟪G k, Lmat.toEuclideanLin (G k)⟫_ℝ := by
    have hdiff : x (k + 1) - x k = -(etaBar • G k) := by
      dsimp only [x, G]; rw [rsNGDIter_succ_eq]; exact sub_sub_cancel_left _ _
    have hquad := hmat.apply_sub_le (x k) (x (k + 1))
    rw [hdiff, inner_neg_right, inner_smul_right, inner_self_rsNSGDDir, map_neg, map_smul,
      inner_neg_left, inner_neg_right, neg_neg, inner_smul_left, inner_smul_right,
      starRingEnd_apply, star_trivial] at hquad
    linarith
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range T) ↦ hstep k
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, sum_range_sub_left,
    show x 0 = x0 from rsNGDIter_zero gradF x0 etaBar Pseq] at hsum
  linarith [sub_le_deltaZero hF x0 (x T)]

private lemma sum_norm_transpose_le_lipschitzSmooth {d r : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} (hF : BddBelow (Set.range F)) (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    (x0 : EuclideanSpace ℝ (Fin d)) {etaBar : ℝ} (heta : 0 ≤ etaBar)
    {Pseq : ℕ → Matrix (Fin d) (Fin r) ℝ} {T : ℕ}
    (hP_iso : ∀ k < T, (Pseq k)ᵀ * Pseq k = ((d : ℝ) / (r : ℝ)) • 1) :
    etaBar * ∑ k ∈ Finset.range T,
        ‖(Pseq k)ᵀ.toEuclideanLin (gradF (rsNGDIter gradF x0 etaBar Pseq k))‖ ≤
      deltaZero F x0 + (etaBar ^ 2 / 2) * ((d : ℝ) / (r : ℝ)) * L * (T : ℝ) := by
  let x := rsNGDIter gradF x0 etaBar Pseq
  let G := fun k ↦ rsNSGDDir (Pseq k) (gradF (x k))
  have hL_nn : 0 ≤ L := hsmooth.nonneg
  have hstep : ∀ k ∈ Finset.range T, etaBar * ‖(Pseq k)ᵀ.toEuclideanLin (gradF (x k))‖ ≤
      (F (x k) - F (x (k + 1))) + (etaBar ^ 2 / 2) * ((d : ℝ) / (r : ℝ)) * L := fun k hk ↦ by
    have hdiff : x (k + 1) - x k = -(etaBar • G k) := by
      dsimp only [x, G]; rw [rsNGDIter_succ_eq]; exact sub_sub_cancel_left _ _
    have hquad := hsmooth.apply_le_add_inner_add_div_norm_sq (x k) (x (k + 1))
    rw [hdiff, inner_neg_right, inner_smul_right, inner_self_rsNSGDDir, norm_neg, norm_smul,
      Real.norm_of_nonneg heta] at hquad
    have hG_le := norm_rsNSGDDir_le_of_transpose_mul_self
      (hP_iso k (Finset.mem_range.mp hk)) (gradF (x k))
    have hG_sq : ‖G k‖ ^ 2 ≤ (d : ℝ) / (r : ℝ) :=
      (pow_le_pow_left₀ (norm_nonneg _) hG_le 2).trans_eq (Real.sq_sqrt (by positivity))
    have hquad_term : L / 2 * (etaBar * ‖G k‖) ^ 2 ≤
        (etaBar ^ 2 / 2) * ((d : ℝ) / (r : ℝ)) * L := by
      calc L / 2 * (etaBar * ‖G k‖) ^ 2 = (L * etaBar ^ 2 / 2) * ‖G k‖ ^ 2 := by ring
        _ ≤ (L * etaBar ^ 2 / 2) * ((d : ℝ) / (r : ℝ)) :=
            mul_le_mul_of_nonneg_left hG_sq (by positivity)
        _ = (etaBar ^ 2 / 2) * ((d : ℝ) / (r : ℝ)) * L := by ring
    linarith
  have hsum := Finset.sum_le_sum hstep
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, sum_range_sub_left,
    show x 0 = x0 from rsNGDIter_zero gradF x0 etaBar Pseq] at hsum
  linarith [sub_le_deltaZero hF x0 (x T)]

private lemma norm_grad_rsNGDIter_le {d r : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    (x0 : EuclideanSpace ℝ (Fin d)) {etaBar : ℝ} (heta : 0 ≤ etaBar)
    {Pseq : ℕ → Matrix (Fin d) (Fin r) ℝ} :
    ∀ k : ℕ, (∀ j < k, (Pseq j)ᵀ * Pseq j = ((d : ℝ) / (r : ℝ)) • 1) →
      ‖gradF (rsNGDIter gradF x0 etaBar Pseq k)‖ ≤
        ‖gradF x0‖ + (k : ℝ) * etaBar * L * Real.sqrt ((d : ℝ) / (r : ℝ))
  | 0, _ => by simp
  | k + 1, hP_iso => by
      have hih := norm_grad_rsNGDIter_le hsmooth x0 heta k
        (fun j hj ↦ hP_iso j (Nat.lt_succ_of_lt hj))
      let xk := rsNGDIter gradF x0 etaBar Pseq k
      let xk1 := rsNGDIter gradF x0 etaBar Pseq (k + 1)
      have hdiff : xk1 - xk = -(etaBar • rsNSGDDir (Pseq k) (gradF xk)) := by
        dsimp only [xk1, xk]; rw [rsNGDIter_succ_eq]; exact sub_sub_cancel_left _ _
      have htri : ‖gradF xk1‖ ≤ ‖gradF xk‖ + ‖gradF xk1 - gradF xk‖ := by
        calc ‖gradF xk1‖ = ‖gradF xk + (gradF xk1 - gradF xk)‖ := by rw [add_sub_cancel]
          _ ≤ ‖gradF xk‖ + ‖gradF xk1 - gradF xk‖ := norm_add_le _ _
      have hlip : ‖gradF xk1 - gradF xk‖ ≤ etaBar * L * Real.sqrt ((d : ℝ) / (r : ℝ)) := by
        calc ‖gradF xk1 - gradF xk‖ ≤ L * ‖xk1 - xk‖ := hsmooth.lipschitz xk1 xk
          _ = L * (etaBar * ‖rsNSGDDir (Pseq k) (gradF xk)‖) := by
              rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg heta]
          _ ≤ L * (etaBar * Real.sqrt ((d : ℝ) / (r : ℝ))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left
                  (norm_rsNSGDDir_le_of_transpose_mul_self (hP_iso k (Nat.lt_succ_self k)) _)
                  heta)
                hsmooth.nonneg
          _ = etaBar * L * Real.sqrt ((d : ℝ) / (r : ℝ)) := by ring
      change ‖gradF xk1‖ ≤ _
      push_cast
      linarith

private lemma ae_all_lt_transpose_mul_self {d r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ d)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Pseq : ℕ → Ω → Matrix (Fin d) (Fin r) ℝ}
    (hP_law : ∀ k, ProbabilityTheory.HasLaw (Pseq k) (haarSubspaceMeasure d r hr) P) (n : ℕ) :
    ∀ᵐ ω ∂P, ∀ j < n, (Pseq j ω)ᵀ * Pseq j ω = ((d : ℝ) / (r : ℝ)) • 1 :=
  (ae_ball_iff (Set.to_countable {j : ℕ | j < n})).mpr fun j _ ↦
    ae_transpose_mul_self_of_hasLaw hr1 hr (hP_law j)

private lemma integrable_norm_transpose_grad_rsNGDIter {d r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ d)
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    (x0 : EuclideanSpace ℝ (Fin d)) {etaBar : ℝ} (heta : 0 ≤ etaBar)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Pseq : ℕ → Ω → Matrix (Fin d) (Fin r) ℝ}
    (hP_meas : ∀ k, Measurable (Pseq k))
    (hP_law : ∀ k, ProbabilityTheory.HasLaw (Pseq k) (haarSubspaceMeasure d r hr) P) (k : ℕ) :
    Integrable
      (fun ω ↦ ‖(Pseq k ω)ᵀ.toEuclideanLin
        (gradF (rsNGDIter gradF x0 etaBar (fun m ↦ Pseq m ω) k))‖) P := by
  have hgm := hsmooth.continuous_grad.measurable
  have hm := (measurable_matrix_toEuclideanLin (measurable_matrix_transpose (hP_meas k))
    (hgm.comp (measurable_rsNGDIter hgm x0 etaBar hP_meas k))).norm
  refine Integrable.of_bound hm.aestronglyMeasurable
    (Real.sqrt ((d : ℝ) / (r : ℝ)) *
      (‖gradF x0‖ + (k : ℝ) * etaBar * L * Real.sqrt ((d : ℝ) / (r : ℝ)))) ?_
  filter_upwards [ae_all_lt_transpose_mul_self hr1 hr hP_law (k + 1)] with ω hω
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact (norm_transpose_toEuclideanLin_le_of_transpose_mul_self (hω k (Nat.lt_succ_self k)) _).trans
    (mul_le_mul_of_nonneg_left
      (norm_grad_rsNGDIter_le hsmooth x0 heta k fun j hj ↦ hω j (Nat.lt_succ_of_lt hj))
      (Real.sqrt_nonneg _))

private lemma integrable_quadForm_rsNGDIter {d r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ d)
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hgm : Measurable gradF)
    (Lmat : Matrix (Fin d) (Fin d) ℝ) (x0 : EuclideanSpace ℝ (Fin d)) (etaBar : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Pseq : ℕ → Ω → Matrix (Fin d) (Fin r) ℝ}
    (hP_meas : ∀ k, Measurable (Pseq k))
    (hP_law : ∀ k, ProbabilityTheory.HasLaw (Pseq k) (haarSubspaceMeasure d r hr) P) (k : ℕ) :
    Integrable
      (fun ω ↦
        ⟪rsNSGDDir (Pseq k ω) (gradF (rsNGDIter gradF x0 etaBar (fun m ↦ Pseq m ω) k)),
          Lmat.toEuclideanLin
            (rsNSGDDir (Pseq k ω)
              (gradF (rsNGDIter gradF x0 etaBar (fun m ↦ Pseq m ω) k)))⟫_ℝ) P := by
  open scoped Matrix.Norms.L2Operator in
  have hGm : Measurable (fun ω ↦
      rsNSGDDir (Pseq k ω) (gradF (rsNGDIter gradF x0 etaBar (fun m ↦ Pseq m ω) k))) :=
    measurable_rsNSGDDir (hP_meas k) (hgm.comp (measurable_rsNGDIter hgm x0 etaBar hP_meas k))
  have hm : Measurable (fun ω ↦
      ⟪rsNSGDDir (Pseq k ω) (gradF (rsNGDIter gradF x0 etaBar (fun m ↦ Pseq m ω) k)),
        Lmat.toEuclideanLin
          (rsNSGDDir (Pseq k ω)
            (gradF (rsNGDIter gradF x0 etaBar (fun m ↦ Pseq m ω) k)))⟫_ℝ) :=
    continuous_inner.measurable.comp
      (hGm.prodMk (measurable_matrix_toEuclideanLin measurable_const hGm))
  refine Integrable.of_bound hm.aestronglyMeasurable (((d : ℝ) / (r : ℝ)) * ‖Lmat‖) ?_
  filter_upwards [ae_transpose_mul_self_of_hasLaw hr1 hr (hP_law k)] with ω hω
  let g := rsNSGDDir (Pseq k ω) (gradF (rsNGDIter gradF x0 etaBar (fun m ↦ Pseq m ω) k))
  have hg2 : ‖g‖ ^ 2 ≤ (d : ℝ) / (r : ℝ) :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_rsNSGDDir_le_of_transpose_mul_self hω _) 2).trans_eq
      (Real.sq_sqrt (by positivity))
  calc ‖⟪g, Lmat.toEuclideanLin g⟫_ℝ‖ ≤ ‖g‖ * ‖Lmat.toEuclideanLin g‖ := norm_inner_le_norm g _
    _ ≤ ‖g‖ * (‖Lmat‖ * ‖g‖) :=
        mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le Lmat g) (norm_nonneg g)
    _ = ‖g‖ ^ 2 * ‖Lmat‖ := by ring
    _ ≤ ((d : ℝ) / (r : ℝ)) * ‖Lmat‖ := mul_le_mul_of_nonneg_right hg2 (norm_nonneg Lmat)

private lemma avg_norm_grad_le_of_mds_and_iso {d r : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hr1 : 1 ≤ r) (hr : r ≤ d) (hF : BddBelow (Set.range F)) (hL : 0 < L)
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF) (x0 : EuclideanSpace ℝ (Fin d))
    {η : ℝ} (hη : 0 < η) (u : ℝ) {T : ℕ} (hT : 1 ≤ T)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {Pseq : ℕ → Matrix (Fin d) (Fin r) ℝ}
    (h_iso : ∀ k < T, (Pseq k)ᵀ * Pseq k = ((d : ℝ) / (r : ℝ)) • 1)
    (h_mds :
      let etaBar := η * (T : ℝ) ^ (-u)
      let x := rsNGDIter gradF x0 etaBar Pseq
      let M := ‖gradF x0‖ + etaBar * (T : ℝ) * L * Real.sqrt ((d : ℝ) / (r : ℝ))
      let lam := (2 / 3 : ℝ) * tauConst d r / (etaBar * ((d : ℝ) / (r : ℝ)) * M)
      etaBar * tauConst d r * (∑ k ∈ Finset.range T, ‖gradF (x k)‖) -
          etaBar * ∑ k ∈ Finset.range T, ‖(Pseq k)ᵀ.toEuclideanLin (gradF (x k))‖ ≤
        (3 / 4 : ℝ) * lam * etaBar ^ 2 * ((d : ℝ) / (r : ℝ)) *
            (∑ k ∈ Finset.range T, ‖gradF (x k)‖ ^ 2) +
          (1 / lam) * Real.log (1 / δ)) :
    let etaBar := η * (T : ℝ) ^ (-u)
    (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, ‖gradF (rsNGDIter gradF x0 etaBar Pseq k)‖ ≤
      2 * deltaZero F x0 / (η * tauConst d r * (T : ℝ) ^ (1 - u)) +
        (η / (tauConst d r * (T : ℝ) ^ u)) * ((d : ℝ) / (r : ℝ)) * L +
        (3 / tauConst d r ^ 2) *
          (((d : ℝ) / (r : ℝ)) * (Real.sqrt (2 * deltaZero F x0 * L) / (T : ℝ)) +
            (η / (T : ℝ) ^ u) * (((d : ℝ) / (r : ℝ)) ^ (3 / 2 : ℝ)) * L) *
          Real.log (1 / δ) := by
  intro etaBar
  let x := rsNGDIter gradF x0 etaBar Pseq
  let M : ℝ := ‖gradF x0‖ + etaBar * (T : ℝ) * L * Real.sqrt ((d : ℝ) / (r : ℝ))
  let lam : ℝ := (2 / 3 : ℝ) * tauConst d r / (etaBar * ((d : ℝ) / (r : ℝ)) * M)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdr_pos : 0 < (d : ℝ) / (r : ℝ) := div_pos hd_pos hr_pos
  have hsqrt_pos : 0 < Real.sqrt ((d : ℝ) / (r : ℝ)) := Real.sqrt_pos.mpr hdr_pos
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have heta_pos : 0 < etaBar := mul_pos hη (Real.rpow_pos_of_pos hT_pos (-u))
  have htau_pos : 0 < tauConst d r :=
    lt_of_lt_of_le (by positivity) (inv_sqrt_two_le_tauConst hr1 hr)
  have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1.le)
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos (norm_nonneg _) (by positivity)
  have hlam_pos : 0 < lam := by positivity
  have hbase : etaBar * ∑ k ∈ Finset.range T, ‖(Pseq k)ᵀ.toEuclideanLin (gradF (x k))‖ ≤
      deltaZero F x0 + (etaBar ^ 2 / 2) * ((d : ℝ) / (r : ℝ)) * L * (T : ℝ) :=
    sum_norm_transpose_le_lipschitzSmooth hF hsmooth x0 heta_pos.le h_iso
  have hgrad_le_M : ∀ k ∈ Finset.range T, ‖gradF (x k)‖ ≤ M := fun k hk ↦ by
    have hk_lt : k < T := Finset.mem_range.mp hk
    have hgrowth := norm_grad_rsNGDIter_le hsmooth x0 heta_pos.le k
      fun j hj ↦ h_iso j (hj.trans hk_lt)
    have hstep_le : (k : ℝ) * (etaBar * L * Real.sqrt ((d : ℝ) / (r : ℝ))) ≤
        (T : ℝ) * (etaBar * L * Real.sqrt ((d : ℝ) / (r : ℝ))) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk_lt.le) (by positivity)
    dsimp only [M, x]; linarith
  have hsum_sq_le :
      ∑ k ∈ Finset.range T, ‖gradF (x k)‖ ^ 2 ≤ M * ∑ k ∈ Finset.range T, ‖gradF (x k)‖ := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk ↦ by
      rw [sq]; exact mul_le_mul_of_nonneg_right (hgrad_le_M k hk) (norm_nonneg _)
  have hquad_coeff :
      (3 / 4 : ℝ) * lam * etaBar ^ 2 * ((d : ℝ) / (r : ℝ)) * M = etaBar * tauConst d r / 2 := by
    dsimp only [lam]
    field_simp [heta_pos.ne', hd_pos.ne', hr_pos.ne', hM_pos.ne']
    ring
  have hquad_bound :
      (3 / 4 : ℝ) * lam * etaBar ^ 2 * ((d : ℝ) / (r : ℝ)) *
          (∑ k ∈ Finset.range T, ‖gradF (x k)‖ ^ 2) ≤
        (etaBar * tauConst d r / 2) * ∑ k ∈ Finset.range T, ‖gradF (x k)‖ := by
    calc (3 / 4 : ℝ) * lam * etaBar ^ 2 * ((d : ℝ) / (r : ℝ)) *
          (∑ k ∈ Finset.range T, ‖gradF (x k)‖ ^ 2)
        ≤ (3 / 4 : ℝ) * lam * etaBar ^ 2 * ((d : ℝ) / (r : ℝ)) *
            (M * ∑ k ∈ Finset.range T, ‖gradF (x k)‖) :=
          mul_le_mul_of_nonneg_left hsum_sq_le (by positivity)
      _ = ((3 / 4 : ℝ) * lam * etaBar ^ 2 * ((d : ℝ) / (r : ℝ)) * M) *
            ∑ k ∈ Finset.range T, ‖gradF (x k)‖ := by ring
      _ = (etaBar * tauConst d r / 2) * ∑ k ∈ Finset.range T, ‖gradF (x k)‖ := by rw [hquad_coeff]
  have hmds' : etaBar * tauConst d r * (∑ k ∈ Finset.range T, ‖gradF (x k)‖) -
      etaBar * ∑ k ∈ Finset.range T, ‖(Pseq k)ᵀ.toEuclideanLin (gradF (x k))‖ ≤
        (3 / 4 : ℝ) * lam * etaBar ^ 2 * ((d : ℝ) / (r : ℝ)) *
          (∑ k ∈ Finset.range T, ‖gradF (x k)‖ ^ 2) + (1 / lam) * Real.log (1 / δ) := h_mds
  have hhalf : (etaBar * tauConst d r / 2) * ∑ k ∈ Finset.range T, ‖gradF (x k)‖ ≤
      deltaZero F x0 + (etaBar ^ 2 / 2) * ((d : ℝ) / (r : ℝ)) * L * (T : ℝ) +
        (1 / lam) * Real.log (1 / δ) := by linarith
  have hdiv_pos : 0 < etaBar * tauConst d r * (T : ℝ) / 2 := by positivity
  have hscaled := (div_le_div_iff_of_pos_right hdiv_pos).mpr hhalf
  have hlhs_div :
      ((etaBar * tauConst d r / 2) * ∑ k ∈ Finset.range T, ‖gradF (x k)‖) /
          (etaBar * tauConst d r * (T : ℝ) / 2) =
        (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, ‖gradF (x k)‖ := by
    field_simp [heta_pos.ne', htau_pos.ne', hT_pos.ne']
  have hTu_ne : (T : ℝ) ^ u ≠ 0 := (Real.rpow_pos_of_pos hT_pos u).ne'
  have hrhs_div :
      (deltaZero F x0 + (etaBar ^ 2 / 2) * ((d : ℝ) / (r : ℝ)) * L * (T : ℝ) +
          (1 / lam) * Real.log (1 / δ)) /
          (etaBar * tauConst d r * (T : ℝ) / 2) =
        2 * deltaZero F x0 / (η * tauConst d r * (T : ℝ) ^ (1 - u)) +
          (η / (tauConst d r * (T : ℝ) ^ u)) * ((d : ℝ) / (r : ℝ)) * L +
          (3 / tauConst d r ^ 2) *
            (((d : ℝ) / (r : ℝ)) * (‖gradF x0‖ / (T : ℝ)) +
              (η / (T : ℝ) ^ u) * (((d : ℝ) / (r : ℝ)) ^ (3 / 2 : ℝ)) * L) *
            Real.log (1 / δ) := by
    rw [add_div, add_div]
    congr 1
    · congr 1
      · have ht1 : deltaZero F x0 / (etaBar * tauConst d r * (T : ℝ) / 2) =
            2 * deltaZero F x0 / (etaBar * tauConst d r * (T : ℝ)) := by
          field_simp [heta_pos.ne', htau_pos.ne', hT_pos.ne']
        rw [ht1]; congr 1; dsimp only [etaBar]
        calc η * (T : ℝ) ^ (-u) * tauConst d r * (T : ℝ)
            = η * tauConst d r * ((T : ℝ) ^ (-u) * (T : ℝ)) := by ring
          _ = η * tauConst d r * (T : ℝ) ^ (1 - u) := by rw [rpow_neg_mul_self hT_pos u]
      · have ht2 : (etaBar ^ 2 / 2) * ((d : ℝ) / (r : ℝ)) * L * (T : ℝ) /
            (etaBar * tauConst d r * (T : ℝ) / 2) =
            (etaBar / tauConst d r) * ((d : ℝ) / (r : ℝ)) * L := by
          field_simp [heta_pos.ne', htau_pos.ne', hT_pos.ne']
        rw [ht2]; congr 2; dsimp only [etaBar]
        rw [Real.rpow_neg hT_pos.le u]; field_simp [htau_pos.ne', hTu_ne]
    · have ht3 : (1 / lam) * Real.log (1 / δ) / (etaBar * tauConst d r * (T : ℝ) / 2) =
          (3 / tauConst d r ^ 2) *
            (((d : ℝ) / (r : ℝ)) * (‖gradF x0‖ / (T : ℝ)) +
              etaBar * (((d : ℝ) / (r : ℝ)) * Real.sqrt ((d : ℝ) / (r : ℝ))) * L) *
            Real.log (1 / δ) := by
        dsimp only [lam, M]
        field_simp [heta_pos.ne', htau_pos.ne', hT_pos.ne', hd_pos.ne', hr_pos.ne', hM_pos.ne']
      rw [ht3, mul_sqrt_eq_rpow_three_halves hdr_pos]
      congr 2; congr 1; dsimp only [etaBar]; rw [Real.rpow_neg hT_pos.le u]; field_simp [hTu_ne]
  rw [hlhs_div, hrhs_div] at hscaled
  have hinit := lem_init_grad_bound hF hL hsmooth x0
  exact hscaled.trans (by gcongr)

end Helpers

/-! ### 2. Expectation Convergence Bound for `RS-NGD` -/

/-- Expectation convergence bound for Randomized Subspace Normalized Gradient Descent (`RS-NGD`):
for any lower-bounded objective `F` with `L`-Lipschitz gradient `gradF` and matrix-valued
quadratic smoothness `Lmat`, and any i.i.d. sequence `Pseq` of Haar random subspace matrices with
stepsize `etaBar = η * T ^ (-u)`, the average expected gradient norm over `T ≥ 1` steps is bounded
by `Δ₀ / (η * τ * T ^ (1 - u)) + η * ℓ(Lmat) * ‖Lmat‖ / (2 * τ * T ^ u)`. -/
theorem thm_rngd_exp {d r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ d)
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L : ℝ} {Lmat : Matrix (Fin d) (Fin d) ℝ}
    (hF : BddBelow (Set.range F))
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    (hmat : HasMatrixSmoothness Lmat F gradF)
    (x0 : EuclideanSpace ℝ (Fin d))
    {η : ℝ} (hη : 0 < η) (u : ℝ) {T : ℕ} (hT : 1 ≤ T)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Pseq : ℕ → Ω → Matrix (Fin d) (Fin r) ℝ}
    (hP_meas : ∀ k, Measurable (Pseq k))
    (hP_law : ∀ k, ProbabilityTheory.HasLaw (Pseq k) (haarSubspaceMeasure d r hr) P)
    (hP_indep : ProbabilityTheory.iIndepFun Pseq P) :
    open scoped Matrix.Norms.L2Operator in
    let etaBar : ℝ := η * (T : ℝ) ^ (-u)
    let x : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
      fun k ω ↦ rsNGDIter gradF x0 etaBar (fun m ↦ Pseq m ω) k
    (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, ∫ ω, ‖gradF (x k ω)‖ ∂P ≤
      deltaZero F x0 / (η * tauConst d r * (T : ℝ) ^ (1 - u)) +
        η * ellParam r Lmat * ‖Lmat‖ / (2 * tauConst d r * (T : ℝ) ^ u) := by
  open scoped Matrix.Norms.L2Operator in
  intro etaBar x
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have heta_pos : 0 < etaBar := mul_pos hη (Real.rpow_pos_of_pos hT_pos (-u))
  have htau_pos : 0 < tauConst d r :=
    lt_of_lt_of_le (by positivity) (inv_sqrt_two_le_tauConst hr1 hr)
  have hgm : Measurable gradF := hsmooth.continuous_grad.measurable
  let ν : ℕ → Measure (Matrix (Fin d) (Fin r) ℝ) := fun _ ↦ haarSubspaceMeasure d r hr
  have hproj_int (k : ℕ) :
      Integrable (fun ω ↦ ‖(Pseq k ω)ᵀ.toEuclideanLin (gradF (x k ω))‖) P :=
    integrable_norm_transpose_grad_rsNGDIter hr1 hr hsmooth x0 heta_pos.le hP_meas hP_law k
  have hquad_int (k : ℕ) :
      Integrable
        (fun ω ↦ ⟪rsNSGDDir (Pseq k ω) (gradF (x k ω)),
          Lmat.toEuclideanLin (rsNSGDDir (Pseq k ω) (gradF (x k ω)))⟫_ℝ) P :=
    integrable_quadForm_rsNGDIter hr1 hr hgm Lmat x0 etaBar hP_meas hP_law k
  have hstep_proj (k : ℕ) :
      ∫ ω, ‖(Pseq k ω)ᵀ.toEuclideanLin (gradF (x k ω))‖ ∂P =
        tauConst d r * ∫ ω, ‖gradF (x k ω)‖ ∂P := by
    let f₁ : (Fin k → Matrix (Fin d) (Fin r) ℝ) → Matrix (Fin d) (Fin r) ℝ → ℝ :=
      fun h Pk ↦ ‖Pkᵀ.toEuclideanLin (gradF (rsNGDIterPrefix gradF x0 etaBar k h))‖
    have hf₁_meas : Measurable (Function.uncurry f₁) := by
      have hg : Measurable
          (fun p : (Fin k → Matrix (Fin d) (Fin r) ℝ) × Matrix (Fin d) (Fin r) ℝ ↦
            gradF (rsNGDIterPrefix gradF x0 etaBar k p.1)) :=
        hgm.comp ((measurable_rsNGDIterPrefix hgm x0 etaBar k).comp measurable_fst)
      exact (measurable_matrix_toEuclideanLin (measurable_matrix_transpose measurable_snd) hg).norm
    have hf₁_eq : (fun ω ↦ f₁ (prefixTuple Pseq k ω) (Pseq k ω)) =
        fun ω ↦ ‖(Pseq k ω)ᵀ.toEuclideanLin (gradF (x k ω))‖ := by
      ext ω; dsimp only [f₁, x]; rw [rsNGDIterPrefix_prefixTuple_eq]
    have hdis := integral_step_eq_integral_prefix (ν := ν) hP_meas hP_indep hP_law k hf₁_meas
      (hf₁_eq.symm ▸ hproj_int k)
    rw [hf₁_eq] at hdis; rw [hdis]
    have hinner (ω : Ω) :
        (∫ Pk, f₁ (prefixTuple Pseq k ω) Pk ∂ν k) = tauConst d r * ‖gradF (x k ω)‖ := by
      dsimp only [f₁, ν, x]
      rw [integral_norm_transpose_haarSubspaceMeasure hr1 hr, rsNGDIterPrefix_prefixTuple_eq]
    simp_rw [hinner]; exact integral_const_mul (tauConst d r) _
  have hstep_quad (k : ℕ) :
      ∫ ω, ⟪rsNSGDDir (Pseq k ω) (gradF (x k ω)),
          Lmat.toEuclideanLin (rsNSGDDir (Pseq k ω) (gradF (x k ω)))⟫_ℝ ∂P ≤
        ellParam r Lmat * ‖Lmat‖ := by
    let f₂ : (Fin k → Matrix (Fin d) (Fin r) ℝ) → Matrix (Fin d) (Fin r) ℝ → ℝ := fun h Pk ↦
      ⟪rsNSGDDir Pk (gradF (rsNGDIterPrefix gradF x0 etaBar k h)),
        Lmat.toEuclideanLin (rsNSGDDir Pk (gradF (rsNGDIterPrefix gradF x0 etaBar k h)))⟫_ℝ
    have hf₂_meas : Measurable (Function.uncurry f₂) := by
      have hg : Measurable
          (fun p : (Fin k → Matrix (Fin d) (Fin r) ℝ) × Matrix (Fin d) (Fin r) ℝ ↦
            gradF (rsNGDIterPrefix gradF x0 etaBar k p.1)) :=
        hgm.comp ((measurable_rsNGDIterPrefix hgm x0 etaBar k).comp measurable_fst)
      have hG := measurable_rsNSGDDir measurable_snd hg
      exact continuous_inner.measurable.comp
        (hG.prodMk (measurable_matrix_toEuclideanLin measurable_const hG))
    have hf₂_eq : (fun ω ↦ f₂ (prefixTuple Pseq k ω) (Pseq k ω)) =
        fun ω ↦ ⟪rsNSGDDir (Pseq k ω) (gradF (x k ω)),
          Lmat.toEuclideanLin (rsNSGDDir (Pseq k ω) (gradF (x k ω)))⟫_ℝ := by
      ext ω; dsimp only [f₂, x]; rw [rsNGDIterPrefix_prefixTuple_eq]
    have hdis := integral_step_eq_integral_prefix (ν := ν) hP_meas hP_indep hP_law k hf₂_meas
      (hf₂_eq.symm ▸ hquad_int k)
    rw [hf₂_eq] at hdis; rw [hdis]
    have hpsd_nn (w : EuclideanSpace ℝ (Fin d)) : 0 ≤ ⟪w, Lmat.toEuclideanLin w⟫_ℝ := by
      have hdot := hmat.posSemidef.dotProduct_mulVec_nonneg w.ofLp
      simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial, dotProduct, star_trivial, mul_comm] using hdot
    calc ∫ ω, (∫ Pk, f₂ (prefixTuple Pseq k ω) Pk ∂ν k) ∂P
        ≤ ∫ _ : Ω, (ellParam r Lmat * ‖Lmat‖) ∂P :=
          integral_mono_of_nonneg (ae_of_all P fun _ ↦ integral_nonneg fun _ ↦ hpsd_nn _)
            (integrable_const _) (ae_of_all P fun _ ↦
              integral_quadForm_rsNSGDDir_le_haarSubspaceMeasure hr1 hr hmat.posSemidef
                hmat.ne_zero _)
      _ = ellParam r Lmat * ‖Lmat‖ := by simp
  have hsum_proj_int : Integrable
      (fun ω ↦ ∑ k ∈ Finset.range T, ‖(Pseq k ω)ᵀ.toEuclideanLin (gradF (x k ω))‖) P :=
    integrable_finsetSum (Finset.range T) fun k _ ↦ hproj_int k
  have hsum_quad_int : Integrable
      (fun ω ↦ ∑ k ∈ Finset.range T,
        ⟪rsNSGDDir (Pseq k ω) (gradF (x k ω)),
          Lmat.toEuclideanLin (rsNSGDDir (Pseq k ω) (gradF (x k ω)))⟫_ℝ) P :=
    integrable_finsetSum (Finset.range T) fun k _ ↦ hquad_int k
  have hlhs_int : Integrable
      (fun ω ↦ etaBar * ∑ k ∈ Finset.range T, ‖(Pseq k ω)ᵀ.toEuclideanLin (gradF (x k ω))‖) P :=
    hsum_proj_int.const_mul etaBar
  have hrhs_int : Integrable
      (fun ω ↦ deltaZero F x0 + (etaBar ^ 2 / 2) * ∑ k ∈ Finset.range T,
        ⟪rsNSGDDir (Pseq k ω) (gradF (x k ω)),
          Lmat.toEuclideanLin (rsNSGDDir (Pseq k ω) (gradF (x k ω)))⟫_ℝ) P :=
    (integrable_const _).add (hsum_quad_int.const_mul _)
  have hint_ineq := integral_mono hlhs_int hrhs_int fun ω ↦
    sum_norm_transpose_le_matrixSmooth hF hmat x0 etaBar (fun m ↦ Pseq m ω) T
  have hlhs_eq :
      (∫ ω, etaBar * ∑ k ∈ Finset.range T, ‖(Pseq k ω)ᵀ.toEuclideanLin (gradF (x k ω))‖ ∂P) =
        etaBar * tauConst d r * ∑ k ∈ Finset.range T, ∫ ω, ‖gradF (x k ω)‖ ∂P := by
    rw [integral_const_mul, integral_finsetSum (Finset.range T) fun k _ ↦ hproj_int k]
    simp_rw [hstep_proj, ← Finset.mul_sum, mul_assoc]
  have hrhs_le :
      (∫ ω, (deltaZero F x0 + (etaBar ^ 2 / 2) * ∑ k ∈ Finset.range T,
          ⟪rsNSGDDir (Pseq k ω) (gradF (x k ω)),
            Lmat.toEuclideanLin (rsNSGDDir (Pseq k ω) (gradF (x k ω)))⟫_ℝ) ∂P) ≤
        deltaZero F x0 + (etaBar ^ 2 / 2) * ((T : ℝ) * (ellParam r Lmat * ‖Lmat‖)) := by
    rw [integral_add (integrable_const _) (hsum_quad_int.const_mul _), integral_const,
      probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
      integral_finsetSum (Finset.range T) fun k _ ↦ hquad_int k]
    have hsum_le :
        (∑ k ∈ Finset.range T, ∫ ω, ⟪rsNSGDDir (Pseq k ω) (gradF (x k ω)),
            Lmat.toEuclideanLin (rsNSGDDir (Pseq k ω) (gradF (x k ω)))⟫_ℝ ∂P) ≤
          (T : ℝ) * (ellParam r Lmat * ‖Lmat‖) := by
      calc (∑ k ∈ Finset.range T, ∫ ω, ⟪rsNSGDDir (Pseq k ω) (gradF (x k ω)),
              Lmat.toEuclideanLin (rsNSGDDir (Pseq k ω) (gradF (x k ω)))⟫_ℝ ∂P)
          ≤ ∑ _k ∈ Finset.range T, (ellParam r Lmat * ‖Lmat‖) :=
            Finset.sum_le_sum fun k _ ↦ hstep_quad k
        _ = (T : ℝ) * (ellParam r Lmat * ‖Lmat‖) := by simp
    linarith [mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ etaBar ^ 2 / 2)]
  have hmain : etaBar * tauConst d r * ∑ k ∈ Finset.range T, ∫ ω, ‖gradF (x k ω)‖ ∂P ≤
      deltaZero F x0 + (etaBar ^ 2 / 2) * ((T : ℝ) * (ellParam r Lmat * ‖Lmat‖)) := by linarith
  have hdiv_pos : 0 < etaBar * tauConst d r * (T : ℝ) := by positivity
  have hscaled := (div_le_div_iff_of_pos_right hdiv_pos).mpr hmain
  have hlhs_div :
      (etaBar * tauConst d r * ∑ k ∈ Finset.range T, ∫ ω, ‖gradF (x k ω)‖ ∂P) /
          (etaBar * tauConst d r * (T : ℝ)) =
        (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, ∫ ω, ‖gradF (x k ω)‖ ∂P := by
    field_simp [heta_pos.ne', htau_pos.ne', hT_pos.ne']
  have hTu_ne : (T : ℝ) ^ u ≠ 0 := (Real.rpow_pos_of_pos hT_pos u).ne'
  have hrhs_div :
      (deltaZero F x0 + (etaBar ^ 2 / 2) * ((T : ℝ) * (ellParam r Lmat * ‖Lmat‖))) /
          (etaBar * tauConst d r * (T : ℝ)) =
        deltaZero F x0 / (η * tauConst d r * (T : ℝ) ^ (1 - u)) +
          η * ellParam r Lmat * ‖Lmat‖ / (2 * tauConst d r * (T : ℝ) ^ u) := by
    rw [add_div]
    congr 1
    · congr 1; dsimp only [etaBar]
      calc η * (T : ℝ) ^ (-u) * tauConst d r * (T : ℝ)
          = η * tauConst d r * ((T : ℝ) ^ (-u) * (T : ℝ)) := by ring
        _ = η * tauConst d r * (T : ℝ) ^ (1 - u) := by rw [rpow_neg_mul_self hT_pos u]
    · have hcancel : (etaBar ^ 2 / 2) * ((T : ℝ) * (ellParam r Lmat * ‖Lmat‖)) /
          (etaBar * tauConst d r * (T : ℝ)) =
          etaBar * ellParam r Lmat * ‖Lmat‖ / (2 * tauConst d r) := by
        field_simp [heta_pos.ne', htau_pos.ne', hT_pos.ne']
      rw [hcancel]; dsimp only [etaBar]; rw [Real.rpow_neg hT_pos.le u]
      field_simp [htau_pos.ne', hTu_ne]
  rwa [hlhs_div, hrhs_div] at hscaled

/-! ### 3. High-Probability Convergence Bound for `RS-NGD` -/

/-- High-probability convergence bound for Randomized Subspace Normalized Gradient Descent
(`RS-NGD`): for any lower-bounded `L`-smooth objective `F` (`0 < L`), any i.i.d. sequence `Pseq`
of Haar random subspace matrices with stepsize `etaBar = η * T ^ (-u)`, and any failure tolerance
`δ ∈ (0, 1)`, the average gradient norm over `T ≥ 1` steps satisfies the stated `log(1 / δ)`
concentration bound with probability at least `1 - δ`. -/
theorem thm_rngd_hp {d r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ d)
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : ℝ}
    (hF : BddBelow (Set.range F)) (hL : 0 < L)
    (hsmooth : TauCeti.HasLipschitzGrad L F gradF)
    (x0 : EuclideanSpace ℝ (Fin d))
    {η : ℝ} (hη : 0 < η) (u : ℝ) {T : ℕ} (hT : 1 ≤ T)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Pseq : ℕ → Ω → Matrix (Fin d) (Fin r) ℝ}
    (hP_meas : ∀ k, Measurable (Pseq k))
    (hP_law : ∀ k, ProbabilityTheory.HasLaw (Pseq k) (haarSubspaceMeasure d r hr) P)
    (hP_indep : ProbabilityTheory.iIndepFun Pseq P)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let etaBar : ℝ := η * (T : ℝ) ^ (-u)
    let x : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
      fun k ω ↦ rsNGDIter gradF x0 etaBar (fun m ↦ Pseq m ω) k
    1 - δ ≤ P.real {ω |
      (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, ‖gradF (x k ω)‖ ≤
        2 * deltaZero F x0 / (η * tauConst d r * (T : ℝ) ^ (1 - u)) +
          (η / (tauConst d r * (T : ℝ) ^ u)) * ((d : ℝ) / (r : ℝ)) * L +
          (3 / tauConst d r ^ 2) *
            (((d : ℝ) / (r : ℝ)) * (Real.sqrt (2 * deltaZero F x0 * L) / (T : ℝ)) +
              (η / (T : ℝ) ^ u) * (((d : ℝ) / (r : ℝ)) ^ (3 / 2 : ℝ)) * L) *
            Real.log (1 / δ)} := by
  intro etaBar x
  have hdr_pos : 0 < (d : ℝ) / (r : ℝ) :=
    div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  have hsqrt_dr_pos : 0 < Real.sqrt ((d : ℝ) / (r : ℝ)) := Real.sqrt_pos.mpr hdr_pos
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have heta_pos : 0 < etaBar := mul_pos hη (Real.rpow_pos_of_pos hT_pos (-u))
  have htau_pos : 0 < tauConst d r :=
    lt_of_lt_of_le (by positivity) (inv_sqrt_two_le_tauConst hr1 hr)
  have hgm : Measurable gradF := hsmooth.continuous_grad.measurable
  let ν : ℕ → Measure (Matrix (Fin d) (Fin r) ℝ) := fun _ ↦ haarSubspaceMeasure d r hr
  let Y : ∀ k : ℕ, (Fin k → Matrix (Fin d) (Fin r) ℝ) → Matrix (Fin d) (Fin r) ℝ → ℝ :=
    fun k h Pk ↦ -etaBar * ‖Pkᵀ.toEuclideanLin (gradF (rsNGDIterPrefix gradF x0 etaBar k h))‖
  let a : ∀ k : ℕ, (Fin k → Matrix (Fin d) (Fin r) ℝ) → ℝ := fun k h ↦
    -etaBar * Real.sqrt ((d : ℝ) / (r : ℝ)) * ‖gradF (rsNGDIterPrefix gradF x0 etaBar k h)‖
  let b : ∀ k : ℕ, (Fin k → Matrix (Fin d) (Fin r) ℝ) → ℝ := fun _ _ ↦ 0
  have hY_meas : ∀ k < T, Measurable (Function.uncurry (Y k)) := fun k _ ↦
    measurable_const.mul
      (measurable_matrix_toEuclideanLin (measurable_matrix_transpose measurable_snd)
        (hgm.comp ((measurable_rsNGDIterPrefix hgm x0 etaBar k).comp measurable_fst))).norm
  have ha_meas : ∀ k < T, Measurable (a k) := fun k _ ↦
    measurable_const.mul ((hgm.comp (measurable_rsNGDIterPrefix hgm x0 etaBar k)).norm)
  have hb_meas : ∀ k < T, Measurable (b k) := fun _ _ ↦ measurable_const
  have hab : ∀ k < T, ∀ h : Fin k → Matrix (Fin d) (Fin r) ℝ, a k h ≤ b k h := fun k _ h ↦ by
    dsimp only [a, b]
    linarith [show 0 ≤ etaBar * Real.sqrt ((d : ℝ) / (r : ℝ)) *
      ‖gradF (rsNGDIterPrefix gradF x0 etaBar k h)‖ by positivity]
  have hY_mem : ∀ k < T, ∀ h : Fin k → Matrix (Fin d) (Fin r) ℝ,
      ∀ᵐ Pk ∂ν k, Y k h Pk ∈ Set.Icc (a k h) (b k h) := fun k _ h ↦ by
    filter_upwards [ae_transpose_mul_self_haarSubspaceMeasure hr1 hr] with Pk hPk
    refine ⟨?_, ?_⟩
    · dsimp only [Y, a]
      linarith [mul_le_mul_of_nonneg_left
        (norm_transpose_toEuclideanLin_le_of_transpose_mul_self hPk
          (gradF (rsNGDIterPrefix gradF x0 etaBar k h)))
        heta_pos.le]
    · dsimp only [Y, b]
      linarith [show 0 ≤ etaBar *
        ‖Pkᵀ.toEuclideanLin (gradF (rsNGDIterPrefix gradF x0 etaBar k h))‖ by positivity]
  let M : ℝ := ‖gradF x0‖ + etaBar * (T : ℝ) * L * Real.sqrt ((d : ℝ) / (r : ℝ))
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos (norm_nonneg _) (by positivity)
  let lam : ℝ := (2 / 3 : ℝ) * tauConst d r / (etaBar * ((d : ℝ) / (r : ℝ)) * M)
  have hlam_pos : 0 < lam := by positivity
  have hmds := measureReal_sum_centered_le_of_step_mem_Icc (ν := ν) hP_meas hP_indep hP_law T
    Y a b hY_meas ha_meas hb_meas hab hY_mem hlam_pos hδ0
  let A_mds : Set Ω := {ω |
    ∑ k ∈ Finset.range T,
        (Y k (prefixTuple Pseq k ω) (Pseq k ω) - ∫ Pk, Y k (prefixTuple Pseq k ω) Pk ∂ν k) ≤
      (3 / 4 : ℝ) * lam *
          ∑ k ∈ Finset.range T, (b k (prefixTuple Pseq k ω) - a k (prefixTuple Pseq k ω)) ^ 2 +
        (1 / lam) * Real.log (1 / δ)}
  let E_iso : Set Ω := {ω | ∀ k < T, (Pseq k ω)ᵀ * Pseq k ω = ((d : ℝ) / (r : ℝ)) • 1}
  have hae_eq : (A_mds ∩ E_iso : Set Ω) =ᵐ[P] A_mds := by
    filter_upwards [ae_all_lt_transpose_mul_self hr1 hr hP_law T] with ω hω
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hω⟩⟩
  refine hmds.trans ((by simp only [Measure.real, measure_congr hae_eq] :
      P.real A_mds = P.real (A_mds ∩ E_iso)).trans_le (measureReal_mono ?_))
  rintro ω ⟨hω_mds, hω_iso⟩
  refine avg_norm_grad_le_of_mds_and_iso hr1 hr hF hL hsmooth x0 hη u hT hδ0 hδ1 hω_iso ?_
  have hdiff_eq (k : ℕ) :
      Y k (prefixTuple Pseq k ω) (Pseq k ω) - ∫ Pk, Y k (prefixTuple Pseq k ω) Pk ∂ν k =
        etaBar * tauConst d r * ‖gradF (x k ω)‖ -
          etaBar * ‖(Pseq k ω)ᵀ.toEuclideanLin (gradF (x k ω))‖ := by
    dsimp only [Y, ν, x]
    rw [integral_const_mul, integral_norm_transpose_haarSubspaceMeasure hr1 hr,
      rsNGDIterPrefix_prefixTuple_eq]; ring
  have hsq_eq (k : ℕ) :
      (b k (prefixTuple Pseq k ω) - a k (prefixTuple Pseq k ω)) ^ 2 =
        etaBar ^ 2 * ((d : ℝ) / (r : ℝ)) * ‖gradF (x k ω)‖ ^ 2 := by
    dsimp only [a, b, x]; rw [rsNGDIterPrefix_prefixTuple_eq]
    calc (0 - -etaBar * Real.sqrt ((d : ℝ) / (r : ℝ)) * ‖gradF (x k ω)‖) ^ 2
        = etaBar ^ 2 * Real.sqrt ((d : ℝ) / (r : ℝ)) ^ 2 * ‖gradF (x k ω)‖ ^ 2 := by ring
      _ = etaBar ^ 2 * ((d : ℝ) / (r : ℝ)) * ‖gradF (x k ω)‖ ^ 2 := by
          rw [Real.sq_sqrt hdr_pos.le]
  have h0 : ∑ k ∈ Finset.range T,
      (Y k (prefixTuple Pseq k ω) (Pseq k ω) - ∫ Pk, Y k (prefixTuple Pseq k ω) Pk ∂ν k) ≤
    (3 / 4 : ℝ) * lam *
        ∑ k ∈ Finset.range T, (b k (prefixTuple Pseq k ω) - a k (prefixTuple Pseq k ω)) ^ 2 +
      (1 / lam) * Real.log (1 / δ) := hω_mds
  simp_rw [hdiff_eq, hsq_eq, Finset.sum_sub_distrib, ← Finset.mul_sum] at h0
  dsimp only [etaBar, x, M, lam] at h0 ⊢
  linarith

end Papers.arxiv_2601_20399

end
