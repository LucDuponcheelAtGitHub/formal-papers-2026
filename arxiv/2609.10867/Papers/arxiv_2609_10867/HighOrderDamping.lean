module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Adarsh Ganeshram, Valentin Duruisseaux, and
Anima Anandkumar, "Self-Similar Singularity of the Euler Equations on R^3",
arXiv:2609.10867 (v2), https://arxiv.org/abs/2609.10867v2. Original paper copyright (c) 2026 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2609_10867.HighOrderLeibniz
public import Papers.arxiv_2609_10867.NonlinearStability

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# High-Order Signed Damping Matrix, Origin Weight Regularity, and Net Linear Margins

Complete $3(k+1) \times 3(k+1)$ symmetric signed high-order damping matrix
$\mathbb{M}_{\mathcal{L}}^{(k),\mathrm{full}}$, pointwise and integrated quadratic-form identities,
origin weight-ratio regularity under singular power-law low-order weights, matrix-level low/high
compatibility, assembly of net linear constants and stability margins, the computer-assisted
certificate gap $\mathcal{J}$, and a smooth $k = 4$ ($15 \times 15$) strict high-order damping
witness for `arXiv:2609.10867v2`.

## Main declarations

* `weightedHighOrderState`, `integral_dotProduct_weightedHighOrderState`
* `highOrderDampingMat`, `isHermitian_highOrderDampingMat`,
  `dotProduct_weightedHighOrderState_highOrderDampingMat`,
  `highOrderInner_transport_add_local_eq_matrix`
* `tendsto_compensatedWeight_nhds_zero`, `tendsto_swirlCrossEntry_nhds_zero`,
  `tendsto_meridionalRhoSq_pow_mul_nhds_zero_of_neg_rpow_bound`
* `integral_dotProduct_highOrderDampingMat_le`, `combined_localized_and_highOrder_matrix_le`,
  `highOrder_matrix_compatibility_iff`
* `netLowOrderDampingConst`, `netLowOrderLossConst`, `netHighOrderDampingConst`,
  `netHighOrderLossConst`, `lowOrder_linear_estimate_of_localized_and_remainder`,
  `highOrder_linear_estimate_of_matrix_and_remainder`, `exists_pos_stabilityMargin_iff`
* `certificateGap`, `certificateGap_lt_zero_iff`, `certificateGap_Ioi_eq`,
  `exists_smooth_strict_highOrderDampingMat_k4_witness`

## Source correspondence

* Source preprint: `arXiv:2609.10867v2` (`main_short_version.tex` Sections 3.7–3.9;
  `main_supplemental.tex` Sections 3.9, 4.7–4.8, and Section 12.2).
* `\label{sssec:complete-high-order-signed-matrix}`, `\label{app:high-order-linear}` —
  `weightedHighOrderState`, `integral_dotProduct_weightedHighOrderState`, `highOrderDampingMat`,
  `isHermitian_highOrderDampingMat`, `dotProduct_weightedHighOrderState_highOrderDampingMat`,
  `highOrderInner_transport_add_local_eq_matrix`.
* `\label{eq:origin-weight-power-model-revision}`,
  `\label{eq:high-weight-unit-floor-main}` — `tendsto_compensatedWeight_nhds_zero`,
  `tendsto_swirlCrossEntry_nhds_zero`,
  `tendsto_meridionalRhoSq_pow_mul_nhds_zero_of_neg_rpow_bound`.
* `\label{eq:high-linear-full-matrix-certificate-add}`,
  `\label{eq:strategy-optimized-closing}` — `integral_dotProduct_highOrderDampingMat_le`,
  `combined_localized_and_highOrder_matrix_le`, `highOrder_matrix_compatibility_iff`,
  `netLowOrderDampingConst`, `netLowOrderLossConst`, `netHighOrderDampingConst`,
  `netHighOrderLossConst`, `lowOrder_linear_estimate_of_localized_and_remainder`,
  `highOrder_linear_estimate_of_matrix_and_remainder`, `exists_pos_stabilityMargin_iff`,
  `certificateGap`, `certificateGap_lt_zero_iff`, `certificateGap_Ioi_eq`,
  `exists_smooth_strict_highOrderDampingMat_k4_witness`.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2609_10867

open Filter Matrix MeasureTheory Set TauCeti.PDE
open scoped ContDiff ENNReal Real Topology

/-! ### 1. Complete $3(k+1) \times 3(k+1)$ symmetric signed damping matrix and origin regularity -/

/-- Weighted top-order state vector $\mathbf{V}_k(p)_{(i, q)} =
\Phi_{i,k}(p)^{1/2} V_{i,q}(p)$. -/
def weightedHighOrderState (Φ : Fin 3 → (ℝ × ℝ → ℝ)) (k : ℕ) (v : Fin 3 → (ℝ × ℝ → ℝ))
    (p : ℝ × ℝ) : Fin 3 × Fin (k + 1) → ℝ :=
  fun idx ↦ Real.sqrt (compensatedWeight Φ k idx.1 p) * topOrderDerivVec k v idx.1 idx.2 p

@[simp, grind =] theorem weightedHighOrderState_apply (Φ : Fin 3 → (ℝ × ℝ → ℝ)) (k : ℕ)
    (v : Fin 3 → (ℝ × ℝ → ℝ)) (p : ℝ × ℝ) (idx : Fin 3 × Fin (k + 1)) :
    weightedHighOrderState Φ k v p idx =
      Real.sqrt (compensatedWeight Φ k idx.1 p) * topOrderDerivVec k v idx.1 idx.2 p := by rfl

private lemma dotProduct_weightedHighOrderState_ae {Φ : Fin 3 → (ℝ × ℝ → ℝ)} {k : ℕ}
    {v : Fin 3 → (ℝ × ℝ → ℝ)} (hΦ : ∀ i, ∀ᵐ p ∂halfPlaneMeasure, 0 ≤ Φ i p) :
    (fun p ↦ dotProduct (weightedHighOrderState Φ k v p) (weightedHighOrderState Φ k v p))
      =ᵐ[halfPlaneMeasure]
    fun p ↦ ∑ i : Fin 3, ∑ q : Fin (k + 1),
      bivDeriv q.val (k - q.val) (v i) p ^ 2 * compensatedWeight Φ k i p := by
  have hall : ∀ᵐ p ∂halfPlaneMeasure, ∀ i : Fin 3, 0 ≤ compensatedWeight Φ k i p :=
    ae_all_iff.mpr fun i ↦ compensatedWeight_nonneg_ae k (hΦ i)
  filter_upwards [hall] with p hp
  simp only [dotProduct, Fintype.sum_prod_type, weightedHighOrderState_apply,
    topOrderDerivVec_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  calc Real.sqrt (compensatedWeight Φ k i p) * bivDeriv q.val (k - q.val) (v i) p *
        (Real.sqrt (compensatedWeight Φ k i p) * bivDeriv q.val (k - q.val) (v i) p)
      = (Real.sqrt (compensatedWeight Φ k i p) * Real.sqrt (compensatedWeight Φ k i p)) *
          bivDeriv q.val (k - q.val) (v i) p ^ 2 := by ring
    _ = bivDeriv q.val (k - q.val) (v i) p ^ 2 * compensatedWeight Φ k i p := by
        rw [Real.mul_self_sqrt (hp i), mul_comm]

/-- Integral identity $\int_{\mathbb{D}} |\mathbf{V}_k|^2\,dr\,dz = \mathfrak{H}_k(v)^2$. -/
theorem integral_dotProduct_weightedHighOrderState {Φ : Fin 3 → (ℝ × ℝ → ℝ)} {k : ℕ}
    {v : Fin 3 → (ℝ × ℝ → ℝ)} (hΦ : ∀ i, ∀ᵐ p ∂halfPlaneMeasure, 0 ≤ Φ i p)
    (hint : ∀ i, ∀ m ∈ Finset.range (k + 1),
      Integrable (fun p ↦ bivDeriv m (k - m) (v i) p ^ 2 * compensatedWeight Φ k i p)
        halfPlaneMeasure) :
    ∫ p, dotProduct (weightedHighOrderState Φ k v p) (weightedHighOrderState Φ k v p)
        ∂halfPlaneMeasure =
      highOrderEnergySq Φ k v := by
  rw [integral_congr_ae (dotProduct_weightedHighOrderState_ae hΦ),
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun q _ ↦
      hint i q.val (Finset.mem_range.mpr q.isLt), highOrderEnergySq_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun q _ ↦ hint i q.val (Finset.mem_range.mpr q.isLt),
    ← Fin.sum_univ_eq_sum_range]
  rfl

/-- Complete $3(k+1) \times 3(k+1)$ symmetric signed high-order damping matrix
$\mathbb{M}_{\mathcal{L}}^{(k),\mathrm{full}}(p)$ on
$\mathrm{Fin}\;3 \times \mathrm{Fin}\;(k + 1)$. -/
def highOrderDampingMat (lam CBar cuBar cuRes : ℝ) (uBar ψBar : ℝ × ℝ → ℝ)
    (Φ : Fin 3 → (ℝ × ℝ → ℝ)) (k : ℕ) (p : ℝ × ℝ) :
    Matrix (Fin 3 × Fin (k + 1)) (Fin 3 × Fin (k + 1)) ℝ :=
  Matrix.of fun idx₁ idx₂ ↦
    let diag := highOrderTransportDiag (refTransportR lam ψBar) (refTransportZ lam CBar ψBar)
      Φ k idx₁.1 idx₁.2 p + cuBar - lam + cuRes
    let off (m : ℕ) := -(1 / 2 : ℝ) * (((k - m : ℕ) : ℝ) * partialZ (meridianVelR ψBar) p +
      ((m + 1 : ℕ) : ℝ) * partialRho (meridianVelZ ψBar) p)
    if idx₁.1 = idx₂.1 then
      if idx₁.2 = idx₂.2 then match idx₁.1 with
        | 0 => diag
        | 1 => diag + 2 * partialZ ψBar p - partialRho (meridianVelR ψBar) p
        | 2 => diag + 2 * partialZ ψBar p - partialZ (meridianVelZ ψBar) p
      else if idx₂.2.val = idx₁.2.val + 1 then off idx₁.2.val
      else if idx₁.2.val = idx₂.2.val + 1 then off idx₂.2.val else 0
    else if idx₁.2 = idx₂.2 then match idx₁.1, idx₂.1 with
      | 0, 2 | 2, 0 => uBar p * Real.sqrt (compensatedWeight Φ k 0 p / compensatedWeight Φ k 2 p)
      | 1, 2 | 2, 1 => -(1 / 2 : ℝ) *
          (partialRho (meridianVelZ ψBar) p *
              Real.sqrt (compensatedWeight Φ k 1 p / compensatedWeight Φ k 2 p) +
            partialZ (meridianVelR ψBar) p *
              Real.sqrt (compensatedWeight Φ k 2 p / compensatedWeight Φ k 1 p))
      | _, _ => 0
    else 0

@[simp, grind =] theorem highOrderDampingMat_apply (lam CBar cuBar cuRes : ℝ)
    (uBar ψBar : ℝ × ℝ → ℝ) (Φ : Fin 3 → (ℝ × ℝ → ℝ)) (k : ℕ) (p : ℝ × ℝ)
    (idx₁ idx₂ : Fin 3 × Fin (k + 1)) :
    highOrderDampingMat lam CBar cuBar cuRes uBar ψBar Φ k p idx₁ idx₂ =
      if idx₁.1 = idx₂.1 then
        if idx₁.2 = idx₂.2 then
          match idx₁.1 with
          | 0 => highOrderTransportDiag (refTransportR lam ψBar) (refTransportZ lam CBar ψBar)
              Φ k 0 idx₁.2 p + cuBar - lam + cuRes
          | 1 => highOrderTransportDiag (refTransportR lam ψBar) (refTransportZ lam CBar ψBar)
              Φ k 1 idx₁.2 p + 2 * partialZ ψBar p + cuBar - lam -
                partialRho (meridianVelR ψBar) p + cuRes
          | 2 => highOrderTransportDiag (refTransportR lam ψBar) (refTransportZ lam CBar ψBar)
              Φ k 2 idx₁.2 p + 2 * partialZ ψBar p + cuBar - lam -
                partialZ (meridianVelZ ψBar) p + cuRes
        else if idx₂.2.val = idx₁.2.val + 1 then
          -(1 / 2 : ℝ) * (((k - idx₁.2.val : ℕ) : ℝ) * partialZ (meridianVelR ψBar) p +
            ((idx₁.2.val + 1 : ℕ) : ℝ) * partialRho (meridianVelZ ψBar) p)
        else if idx₁.2.val = idx₂.2.val + 1 then
          -(1 / 2 : ℝ) * (((k - idx₂.2.val : ℕ) : ℝ) * partialZ (meridianVelR ψBar) p +
            ((idx₂.2.val + 1 : ℕ) : ℝ) * partialRho (meridianVelZ ψBar) p)
        else 0
      else if idx₁.2 = idx₂.2 then
        match idx₁.1, idx₂.1 with
        | 0, 2 | 2, 0 =>
            uBar p * Real.sqrt (compensatedWeight Φ k 0 p / compensatedWeight Φ k 2 p)
        | 1, 2 | 2, 1 => -(1 / 2 : ℝ) *
            (partialRho (meridianVelZ ψBar) p *
                Real.sqrt (compensatedWeight Φ k 1 p / compensatedWeight Φ k 2 p) +
              partialZ (meridianVelR ψBar) p *
                Real.sqrt (compensatedWeight Φ k 2 p / compensatedWeight Φ k 1 p))
        | _, _ => 0
      else 0 := by
  rcases idx₁ with ⟨i, q⟩; rcases idx₂ with ⟨j, rIdx⟩
  dsimp only [highOrderDampingMat, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; by_cases hqr : q = rIdx
    · subst hqr; fin_cases i <;> simp <;> ring
    · simp only [hqr, ↓reduceIte]
  · simp only [hij, ↓reduceIte]; by_cases hqr : q = rIdx
    · subst hqr; fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · simp only [hqr, ↓reduceIte]

/-- Symmetry (`IsHermitian`) of `highOrderDampingMat`. -/
theorem isHermitian_highOrderDampingMat (lam CBar cuBar cuRes : ℝ) (uBar ψBar : ℝ × ℝ → ℝ)
    (Φ : Fin 3 → (ℝ × ℝ → ℝ)) (k : ℕ) (p : ℝ × ℝ) :
    (highOrderDampingMat lam CBar cuBar cuRes uBar ψBar Φ k p).IsHermitian := by
  ext ⟨i, q⟩ ⟨j, rIdx⟩
  simp only [conjTranspose_apply, star_trivial, highOrderDampingMat_apply]
  by_cases hij : j = i
  · subst hij; simp only [↓reduceIte]; by_cases hqr : rIdx = q
    · subst hqr; simp
    · simp only [hqr, Ne.symm hqr, ↓reduceIte]; split_ifs <;> first | omega | rfl
  · simp only [hij, Ne.symm hij, ↓reduceIte]; by_cases hqr : rIdx = q
    · subst hqr; fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · simp [hqr, Ne.symm hqr]

private lemma tridiag_quadratic_sum {k : ℕ} (V A B : ℕ → ℝ) :
    (∑ q : Fin (k + 1), ∑ rIdx : Fin (k + 1), V q.val * V rIdx.val *
      (if q = rIdx then 0
       else if rIdx.val = q.val + 1 then -(1 / 2 : ℝ) * (A q.val + B (q.val + 1))
       else if q.val = rIdx.val + 1 then -(1 / 2 : ℝ) * (A rIdx.val + B (rIdx.val + 1))
       else 0)) =
      ∑ q : Fin (k + 1), (-B q.val * (if q.val = 0 then 0 else V (q.val - 1)) * V q.val -
        A q.val * (if q.val = k then 0 else V (q.val + 1)) * V q.val) := by
  let F (m n : ℕ) : ℝ := V m * V n *
    (if m = n then 0 else if n = m + 1 then -(1 / 2 : ℝ) * (A m + B (m + 1))
     else if m = n + 1 then -(1 / 2 : ℝ) * (A n + B (n + 1)) else 0)
  have hconv : (∑ q : Fin (k + 1), ∑ rIdx : Fin (k + 1), V q.val * V rIdx.val *
      (if q = rIdx then 0
       else if rIdx.val = q.val + 1 then -(1 / 2 : ℝ) * (A q.val + B (q.val + 1))
       else if q.val = rIdx.val + 1 then -(1 / 2 : ℝ) * (A rIdx.val + B (rIdx.val + 1))
       else 0)) = ∑ m ∈ Finset.range (k + 1), ∑ n ∈ Finset.range (k + 1), F m n := by
    simp only [Fin.ext_iff]
    exact (Finset.sum_congr rfl fun q _ ↦ Fin.sum_univ_eq_sum_range (F q.val) (k + 1)).trans
      (Fin.sum_univ_eq_sum_range (fun m ↦ ∑ n ∈ Finset.range (k + 1), F m n) (k + 1))
  rw [hconv, Fin.sum_univ_eq_sum_range
    (fun m ↦ -B m * (if m = 0 then 0 else V (m - 1)) * V m -
      A m * (if m = k then 0 else V (m + 1)) * V m) (k + 1)]
  clear hconv; induction k with
  | zero => simp [F]
  | succ k ih =>
    have hr1 : (∑ m ∈ Finset.range (k + 1), F m (k + 1)) =
        -(1 / 2 : ℝ) * (A k + B (k + 1)) * V k * V (k + 1) := by
      rw [Finset.sum_eq_single k]
      · have hne : k ≠ k + 1 := by omega
        simp only [F, hne, ↓reduceIte]; ring
      · intro m hm hmk; rw [Finset.mem_range] at hm
        have h1 : m ≠ k + 1 := by omega
        have h3 : m ≠ k + 1 + 1 := by omega
        simp [F, h1, h3, hmk.symm]
      · intro hk; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk
    have hr2 : (∑ n ∈ Finset.range (k + 1), F (k + 1) n) =
        -(1 / 2 : ℝ) * (A k + B (k + 1)) * V k * V (k + 1) := by
      rw [Finset.sum_eq_single k]
      · have h1 : k + 1 ≠ k := by omega
        have h2 : k ≠ k + 1 + 1 := by omega
        simp only [F, h1, h2, ↓reduceIte]; ring
      · intro n hn hnk; rw [Finset.mem_range] at hn
        have h1 : k + 1 ≠ n := by omega
        have h2 : n ≠ k + 1 + 1 := by omega
        simp [F, h1, h2, hnk.symm]
      · intro hk; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk
    have hlhs : (∑ m ∈ Finset.range (k + 2), ∑ n ∈ Finset.range (k + 2), F m n) =
        (∑ m ∈ Finset.range (k + 1), ∑ n ∈ Finset.range (k + 1), F m n) -
          (A k + B (k + 1)) * V k * V (k + 1) := by
      rw [Finset.sum_range_succ _ (k + 1)]
      simp_rw [Finset.sum_range_succ _ (k + 1), Finset.sum_add_distrib]
      have hdiag : F (k + 1) (k + 1) = 0 := by simp [F]
      linarith [hr1, hr2, hdiag]
    have hrhs : (∑ m ∈ Finset.range (k + 2), (-B m * (if m = 0 then 0 else V (m - 1)) * V m -
          A m * (if m = k + 1 then 0 else V (m + 1)) * V m)) =
        (∑ m ∈ Finset.range (k + 1), (-B m * (if m = 0 then 0 else V (m - 1)) * V m -
          A m * (if m = k then 0 else V (m + 1)) * V m)) -
          (A k + B (k + 1)) * V k * V (k + 1) := by
      rw [Finset.sum_range_succ _ (k + 1), Finset.sum_range_succ _ k, Finset.sum_range_succ _ k]
      have hk1 : k + 1 ≠ 0 := by omega
      have hk2 : k ≠ k + 1 := by omega
      simp only [hk1, hk2, Nat.add_sub_cancel, ↓reduceIte]
      have hpre : (∑ m ∈ Finset.range k, (-B m * (if m = 0 then 0 else V (m - 1)) * V m -
            A m * (if m = k + 1 then 0 else V (m + 1)) * V m)) =
          ∑ m ∈ Finset.range k, (-B m * (if m = 0 then 0 else V (m - 1)) * V m -
            A m * (if m = k then 0 else V (m + 1)) * V m) :=
        Finset.sum_congr rfl fun m hm ↦ by
          rw [Finset.mem_range] at hm
          have h1 : m ≠ k + 1 := by omega
          have h2 : m ≠ k := by omega
          simp [h1, h2]
      linarith [hpre]
    linarith [ih, hlhs, hrhs]

/-- **Pointwise high-order quadratic-form identity** expanding
$\mathbf{V}_k(p)^\top \mathbb{M}_{\mathcal{L}}^{(k),\mathrm{full}}(p)\,\mathbf{V}_k(p)$. -/
theorem dotProduct_weightedHighOrderState_highOrderDampingMat
    {lam CBar cuBar cuRes : ℝ} {uBar ψBar : ℝ × ℝ → ℝ} {Φ : Fin 3 → (ℝ × ℝ → ℝ)} {k : ℕ}
    {v : Fin 3 → (ℝ × ℝ → ℝ)} {p : ℝ × ℝ} (hΦ : ∀ i : Fin 3, 0 ≤ Φ i p) :
    dotProduct (weightedHighOrderState Φ k v p)
        (highOrderDampingMat lam CBar cuBar cuRes uBar ψBar Φ k p *ᵥ
          weightedHighOrderState Φ k v p) =
      ∑ i : Fin 3, ∑ q : Fin (k + 1),
        (topOrderDerivVec k v i q p ^ 2 * compensatedWeight Φ k i p *
            transportDampingCoeff (refTransportR lam ψBar) (refTransportZ lam CBar ψBar)
              (compensatedWeight Φ k i) p +
          ((-((q.val : ℝ) * partialRho (refTransportR lam ψBar) p +
                ((k - q.val : ℕ) : ℝ) * partialZ (refTransportZ lam CBar ψBar) p) *
              topOrderDerivVec k v i q p -
            (q.val : ℝ) * partialRho (refTransportZ lam CBar ψBar) p *
              bivDeriv (q.val - 1) (k - q.val + 1) (v i) p -
            ((k - q.val : ℕ) : ℝ) * partialZ (refTransportR lam ψBar) p *
              bivDeriv (q.val + 1) (k - q.val - 1) (v i) p) +
            highOrderLocalRetained lam cuBar cuRes uBar ψBar k v i q p) *
            topOrderDerivVec k v i q p * compensatedWeight Φ k i p) := by
  let W (i : Fin 3) : ℝ := compensatedWeight Φ k i p
  let M := highOrderDampingMat lam CBar cuBar cuRes uBar ψBar Φ k p
  let U (i : Fin 3) (q : Fin (k + 1)) : ℝ := Real.sqrt (W i) * topOrderDerivVec k v i q p
  have hW_pos (i : Fin 3) : 0 < W i := lt_of_lt_of_le one_pos (one_le_compensatedWeight (hΦ i))
  have hsq (i : Fin 3) : Real.sqrt (W i) * Real.sqrt (W i) = W i :=
    Real.mul_self_sqrt (hW_pos i).le
  have hdiv (i j : Fin 3) : Real.sqrt (W i) * Real.sqrt (W j) * Real.sqrt (W i / W j) = W i := by
    rw [Real.sqrt_div (hW_pos i).le, mul_assoc,
      mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr (hW_pos j)), hsq]
  let G_r := refTransportR lam ψBar; let G_z := refTransportZ lam CBar ψBar
  let tri (q rIdx : Fin (k + 1)) : ℝ :=
    if q = rIdx then 0
    else if rIdx.val = q.val + 1 then -(1 / 2 : ℝ) *
      (((k - q.val : ℕ) : ℝ) * partialZ (meridianVelR ψBar) p +
        ((q.val + 1 : ℕ) : ℝ) * partialRho (meridianVelZ ψBar) p)
    else if q.val = rIdx.val + 1 then -(1 / 2 : ℝ) *
      (((k - rIdx.val : ℕ) : ℝ) * partialZ (meridianVelR ψBar) p +
        ((rIdx.val + 1 : ℕ) : ℝ) * partialRho (meridianVelZ ψBar) p)
    else 0
  have htri_comp (i : Fin 3) :
      (∑ q : Fin (k + 1), ∑ rIdx : Fin (k + 1), U i q * tri q rIdx * U i rIdx) =
        ∑ q : Fin (k + 1),
          (-(q.val : ℝ) * partialRho G_z p * bivDeriv (q.val - 1) (k - q.val + 1) (v i) p -
            ((k - q.val : ℕ) : ℝ) * partialZ G_r p *
              bivDeriv (q.val + 1) (k - q.val - 1) (v i) p) *
            topOrderDerivVec k v i q p * W i := by
    let Vm (m : ℕ) : ℝ := bivDeriv m (k - m) (v i) p
    have htri := tridiag_quadratic_sum (k := k) Vm
      (fun m ↦ ((k - m : ℕ) : ℝ) * partialZ (meridianVelR ψBar) p)
      (fun m ↦ (m : ℝ) * partialRho (meridianVelZ ψBar) p)
    rw [show (∑ q : Fin (k + 1), ∑ r : Fin (k + 1), U i q * tri q r * U i r) =
        W i * ∑ q : Fin (k + 1), ∑ r : Fin (k + 1), Vm q.val * Vm r.val * tri q r by
      simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦
        Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [U, topOrderDerivVec_apply, Vm]
      linear_combination (Vm q.val * Vm r.val * tri q r) * hsq i]
    dsimp only [tri]; rw [htri, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    dsimp only [G_r, G_z, Vm]
    rw [topOrderDerivVec_apply, partialRho_refTransportZ lam CBar ψBar p,
      partialZ_refTransportR lam ψBar p]
    have hlt := q.isLt
    have ht1 : (-((q.val : ℝ) * partialRho (meridianVelZ ψBar) p) *
        if q.val = 0 then 0 else bivDeriv (q.val - 1) (k - (q.val - 1)) (v i) p) =
        -(q.val : ℝ) * partialRho (meridianVelZ ψBar) p *
          bivDeriv (q.val - 1) (k - q.val + 1) (v i) p := by
      by_cases hq0 : q.val = 0
      · simp [hq0]
      · simp only [hq0, ↓reduceIte, show k - (q.val - 1) = k - q.val + 1 by omega]; ring
    have ht2 : (((k - q.val : ℕ) : ℝ) * partialZ (meridianVelR ψBar) p *
        if q.val = k then 0 else bivDeriv (q.val + 1) (k - (q.val + 1)) (v i) p) =
        ((k - q.val : ℕ) : ℝ) * partialZ (meridianVelR ψBar) p *
          bivDeriv (q.val + 1) (k - q.val - 1) (v i) p := by
      by_cases hqk : q.val = k
      · simp [hqk]
      · simp only [hqk, ↓reduceIte, show k - (q.val + 1) = k - q.val - 1 by omega]
    rw [ht1, ht2]; ring
  have hexpand : dotProduct (weightedHighOrderState Φ k v p)
      (M *ᵥ weightedHighOrderState Φ k v p) =
      (∑ i : Fin 3, ∑ q : Fin (k + 1), U i q * M (i, q) (i, q) * U i q) +
      (∑ i : Fin 3, ∑ q : Fin (k + 1), ∑ rIdx : Fin (k + 1), U i q * tri q rIdx * U i rIdx) +
      (∑ q : Fin (k + 1), ∑ i : Fin 3, ∑ j : Fin 3,
        if i = j then 0 else U i q * M (i, q) (j, q) * U j q) := by
    have hsplit_ij (i : Fin 3) (q : Fin (k + 1)) :
        (∑ j : Fin 3, ∑ r : Fin (k + 1), U i q * (M (i, q) (j, r) * U j r)) =
        (U i q * M (i, q) (i, q) * U i q + ∑ r : Fin (k + 1), U i q * tri q r * U i r) +
        ∑ j : Fin 3, if i = j then 0 else U i q * M (i, q) (j, q) * U j q := by
      rw [← Finset.sum_add_sum_compl {i}, Finset.sum_singleton]; congr 1
      · rw [← Finset.sum_add_sum_compl {q},
          ← Finset.sum_add_sum_compl {q} (f := fun r ↦ U i q * tri q r * U i r)]
        simp only [Finset.sum_singleton, tri, ↓reduceIte, mul_zero, zero_mul, zero_add]
        refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun r hr ↦ ?_)
        have hqr : q ≠ r := (Finset.notMem_singleton.mp (Finset.mem_compl.mp hr)).symm
        simp only [M, highOrderDampingMat_apply, hqr, ↓reduceIte]; ring
      · rw [← Finset.sum_add_sum_compl {i}
          (f := fun j : Fin 3 ↦ if i = j then 0 else U i q * M (i, q) (j, q) * U j q)]
        simp only [Finset.sum_singleton, ↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hij : i ≠ j := (Finset.notMem_singleton.mp (Finset.mem_compl.mp hj)).symm
        simp only [hij, ↓reduceIte]
        rw [Finset.sum_eq_single q]
        · ring
        · intro r _ hrq; simp [M, highOrderDampingMat_apply, hij, hrq.symm]
        · intro hq; exact absurd (Finset.mem_univ q) hq
    have hdot : dotProduct (weightedHighOrderState Φ k v p)
        (M *ᵥ weightedHighOrderState Φ k v p) =
        ∑ i : Fin 3, ∑ q : Fin (k + 1), ∑ j : Fin 3, ∑ r : Fin (k + 1),
          U i q * (M (i, q) (j, r) * U j r) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, weightedHighOrderState_apply,
        W, U, Finset.mul_sum]
    rw [hdot]; simp_rw [hsplit_ij, Finset.sum_add_distrib]; congr 1; exact Finset.sum_comm
  rw [hexpand]; simp_rw [htri_comp]
  simp only [Fin.sum_univ_three, M, U, highOrderDampingMat_apply, highOrderTransportDiag_apply,
    highOrderLocalRetained_zero, highOrderLocalRetained_one, highOrderLocalRetained_two,
    Fin.isValue, ↓reduceIte, Fin.reduceEq, add_zero, zero_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_; dsimp only [W, G_r, G_z]
  let V (i : Fin 3) : ℝ := topOrderDerivVec k v i q p
  let d (i : Fin 3) : ℝ := transportDampingCoeff (refTransportR lam ψBar)
    (refTransportZ lam CBar ψBar) (compensatedWeight Φ k i) p -
    (q.val : ℝ) * partialRho (refTransportR lam ψBar) p -
    ((k - q.val : ℕ) : ℝ) * partialZ (refTransportZ lam CBar ψBar) p + cuBar - lam + cuRes
  change _ = _
  linear_combination (V 0 ^ 2 * d 0) * hsq 0 +
    (V 1 ^ 2 * (d 1 + 2 * partialZ ψBar p - partialRho (meridianVelR ψBar) p)) * hsq 1 +
    (V 2 ^ 2 * (d 2 + 2 * partialZ ψBar p - partialZ (meridianVelZ ψBar) p)) * hsq 2 +
    (2 * uBar p * V 0 * V 2) * hdiv 0 2 -
    (partialRho (meridianVelZ ψBar) p * V 1 * V 2) * hdiv 1 2 -
    (partialZ (meridianVelR ψBar) p * V 1 * V 2) * hdiv 2 1

/-- **Integrated half-plane high-order signed matrix identity** equating the compensated pairing
of `highOrderTransportOp + highOrderLocalRetained` to
$\int_{\mathbb{D}} \mathbf{V}_k^\top \mathbb{M}_{\mathcal{L}}^{(k),\mathrm{full}}
\mathbf{V}_k$. -/
theorem highOrderInner_transport_add_local_eq_matrix
    {lam CBar cuBar cuRes : ℝ} {uBar ψBar : ℝ × ℝ → ℝ} {Φ : Fin 3 → (ℝ × ℝ → ℝ)} {k : ℕ}
    {v : Fin 3 → (ℝ × ℝ → ℝ)}
    (hψBar : ∀ p : ℝ × ℝ, 0 ≤ p.1 → ContDiffAt ℝ 2 ψBar p)
    (hΦ_nn : ∀ i : Fin 3, ∀ p : ℝ × ℝ, 0 ≤ p.1 → 0 ≤ Φ i p)
    (hΦk_diff : ∀ (i : Fin 3), ∀ p : ℝ × ℝ, 0 ≤ p.1 →
      DifferentiableAt ℝ (compensatedWeight Φ k i) p)
    (hv_diff : ∀ (i : Fin 3) (q : Fin (k + 1)), ∀ p : ℝ × ℝ, 0 ≤ p.1 →
      DifferentiableAt ℝ (topOrderDerivVec k v i q) p)
    (h_tr_int : ∀ (i : Fin 3) (q : Fin (k + 1)), Integrable (fun p ↦
      (-refTransportR lam ψBar p * partialRho (topOrderDerivVec k v i q) p -
        refTransportZ lam CBar ψBar p * partialZ (topOrderDerivVec k v i q) p) *
        topOrderDerivVec k v i q p * compensatedWeight Φ k i p) halfPlaneMeasure)
    (h_damp_int : ∀ (i : Fin 3) (q : Fin (k + 1)), Integrable (fun p ↦
      topOrderDerivVec k v i q p ^ 2 * compensatedWeight Φ k i p *
        transportDampingCoeff (refTransportR lam ψBar) (refTransportZ lam CBar ψBar)
          (compensatedWeight Φ k i) p) halfPlaneMeasure)
    (h_rest_int : ∀ (i : Fin 3) (q : Fin (k + 1)), Integrable (fun p ↦
      ((-((q.val : ℝ) * partialRho (refTransportR lam ψBar) p +
            ((k - q.val : ℕ) : ℝ) * partialZ (refTransportZ lam CBar ψBar) p) *
          topOrderDerivVec k v i q p -
        (q.val : ℝ) * partialRho (refTransportZ lam CBar ψBar) p *
          bivDeriv (q.val - 1) (k - q.val + 1) (v i) p -
        ((k - q.val : ℕ) : ℝ) * partialZ (refTransportR lam ψBar) p *
          bivDeriv (q.val + 1) (k - q.val - 1) (v i) p) +
        highOrderLocalRetained lam cuBar cuRes uBar ψBar k v i q p) *
        topOrderDerivVec k v i q p * compensatedWeight Φ k i p) halfPlaneMeasure)
    (h_fluxR_int : ∀ (i : Fin 3) (q : Fin (k + 1)), Integrable (fun p ↦
      partialRho (fun x ↦ refTransportR lam ψBar x * topOrderDerivVec k v i q x ^ 2 *
        compensatedWeight Φ k i x) p) halfPlaneMeasure)
    (h_fluxZ_int : ∀ (i : Fin 3) (q : Fin (k + 1)), Integrable (fun p ↦
      partialZ (fun x ↦ refTransportZ lam CBar ψBar x * topOrderDerivVec k v i q x ^ 2 *
        compensatedWeight Φ k i x) p) halfPlaneMeasure)
    (h_decayR : ∀ (i : Fin 3) (q : Fin (k + 1)), ∀ᵐ z ∂volume,
      Tendsto (fun r ↦ refTransportR lam ψBar (r, z) * topOrderDerivVec k v i q (r, z) ^ 2 *
        compensatedWeight Φ k i (r, z)) atTop (𝓝 0))
    (h_decayZ_bot : ∀ (i : Fin 3) (q : Fin (k + 1)), ∀ r : ℝ, 0 ≤ r →
      Tendsto (fun z ↦ refTransportZ lam CBar ψBar (r, z) * topOrderDerivVec k v i q (r, z) ^ 2 *
        compensatedWeight Φ k i (r, z)) atBot (𝓝 0))
    (h_decayZ_top : ∀ (i : Fin 3) (q : Fin (k + 1)), ∀ r : ℝ, 0 ≤ r →
      Tendsto (fun z ↦ refTransportZ lam CBar ψBar (r, z) * topOrderDerivVec k v i q (r, z) ^ 2 *
        compensatedWeight Φ k i (r, z)) atTop (𝓝 0)) :
    (∑ i : Fin 3, ∑ q : Fin (k + 1),
      weightedInner (compensatedWeight Φ k i)
        (fun p ↦ highOrderTransportOp (refTransportR lam ψBar) (refTransportZ lam CBar ψBar)
            k q (v i) p +
          highOrderLocalRetained lam cuBar cuRes uBar ψBar k v i q p)
        (topOrderDerivVec k v i q)) =
      ∫ p, dotProduct (weightedHighOrderState Φ k v p)
        (highOrderDampingMat lam CBar cuBar cuRes uBar ψBar Φ k p *ᵥ
          weightedHighOrderState Φ k v p) ∂halfPlaneMeasure := by
  let rem1 (i : Fin 3) (q : Fin (k + 1)) (p : ℝ × ℝ) : ℝ :=
    (-((q.val : ℝ) * partialRho (refTransportR lam ψBar) p +
          ((k - q.val : ℕ) : ℝ) * partialZ (refTransportZ lam CBar ψBar) p) *
        topOrderDerivVec k v i q p -
      (q.val : ℝ) * partialRho (refTransportZ lam CBar ψBar) p *
        bivDeriv (q.val - 1) (k - q.val + 1) (v i) p -
      ((k - q.val : ℕ) : ℝ) * partialZ (refTransportR lam ψBar) p *
        bivDeriv (q.val + 1) (k - q.val - 1) (v i) p) +
      highOrderLocalRetained lam cuBar cuRes uBar ψBar k v i q p
  let f0 (i : Fin 3) (q : Fin (k + 1)) (p : ℝ × ℝ) : ℝ :=
    topOrderDerivVec k v i q p ^ 2 * compensatedWeight Φ k i p *
      transportDampingCoeff (refTransportR lam ψBar) (refTransportZ lam CBar ψBar)
        (compensatedWeight Φ k i) p
  let f1 (i : Fin 3) (q : Fin (k + 1)) (p : ℝ × ℝ) : ℝ :=
    rem1 i q p * topOrderDerivVec k v i q p * compensatedWeight Φ k i p
  have hterm (i : Fin 3) (q : Fin (k + 1)) :
      weightedInner (compensatedWeight Φ k i)
        (fun p ↦ highOrderTransportOp (refTransportR lam ψBar) (refTransportZ lam CBar ψBar)
            k q (v i) p + highOrderLocalRetained lam cuBar cuRes uBar ψBar k v i q p)
        (topOrderDerivVec k v i q) =
      ∫ p, (f0 i q + f1 i q) p ∂halfPlaneMeasure := by
    have hsplit : (fun p ↦ highOrderTransportOp (refTransportR lam ψBar)
          (refTransportZ lam CBar ψBar) k q (v i) p +
        highOrderLocalRetained lam cuBar cuRes uBar ψBar k v i q p) =
        (fun p ↦ -refTransportR lam ψBar p * partialRho (topOrderDerivVec k v i q) p -
          refTransportZ lam CBar ψBar p * partialZ (topOrderDerivVec k v i q) p) + rem1 i q := by
      ext p; simp only [Pi.add_apply, highOrderTransportOp_apply, topOrderDerivVec_def, rem1]; ring
    rw [hsplit, weightedInner_add_left (h_tr_int i q) (h_rest_int i q),
      weightedInner_refTransport_eq hψBar
        (fun p hp ↦ lt_of_lt_of_le one_pos (one_le_compensatedWeight (hΦ_nn i p hp)))
        (hΦk_diff i) (hv_diff i q) (h_damp_int i q) (h_fluxR_int i q) (h_fluxZ_int i q)
        (h_decayR i q) (h_decayZ_bot i q) (h_decayZ_top i q),
      weightedInner_def, ← integral_add (h_damp_int i q) (h_rest_int i q)]
    rfl
  simp_rw [hterm]
  have hsum (i : Fin 3) :
      (∑ q : Fin (k + 1), ∫ p, (f0 i q + f1 i q) p ∂halfPlaneMeasure) =
        ∫ p, (∑ q : Fin (k + 1), (f0 i q + f1 i q) p) ∂halfPlaneMeasure :=
    (integral_finsetSum Finset.univ fun q _ ↦ (h_damp_int i q).add (h_rest_int i q)).symm
  simp_rw [hsum]
  rw [← integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun q _ ↦ (h_damp_int i q).add (h_rest_int i q)]
  refine integral_congr_ae ?_
  filter_upwards [self_mem_ae_restrict (measurableSet_le measurable_const measurable_fst)]
    with p hp
  simpa only [Pi.add_apply, f0, f1, rem1] using
    (dotProduct_weightedHighOrderState_highOrderDampingMat (fun i ↦ hΦ_nn i p hp)).symm

/-- **Origin compensated-weight limit**: $\Phi_{i,k}(p) \to 1$ when
$\rho(p)^k \Phi_i(p) \to 0$. -/
theorem tendsto_compensatedWeight_nhds_zero {Φ : Fin 3 → (ℝ × ℝ → ℝ)} {k : ℕ} {i : Fin 3}
    (h : Tendsto (fun p ↦ meridionalRhoSq p ^ k * Φ i p) (𝓝 (0, 0)) (𝓝 0)) :
    Tendsto (compensatedWeight Φ k i) (𝓝 (0, 0)) (𝓝 1) := by
  simpa only [funext (compensatedWeight_apply Φ k i), add_zero] using
    (tendsto_const_nhds (x := (1 : ℝ))).add h

/-- **Origin regularity of the $\omega$–$z$ weight-conversion entry**
$\bar u\sqrt{\Phi_{0,k}/\Phi_{2,k}}$. -/
theorem tendsto_swirlCrossEntry_nhds_zero {uBar : ℝ × ℝ → ℝ} {Φ : Fin 3 → (ℝ × ℝ → ℝ)} {k : ℕ}
    (h0 : Tendsto (fun p ↦ meridionalRhoSq p ^ k * Φ 0 p) (𝓝 (0, 0)) (𝓝 0))
    (h2 : Tendsto (fun p ↦ meridionalRhoSq p ^ k * Φ 2 p) (𝓝 (0, 0)) (𝓝 0))
    (hu : ContinuousAt uBar (0, 0)) :
    Tendsto
      (fun p ↦ uBar p * Real.sqrt (compensatedWeight Φ k 0 p / compensatedWeight Φ k 2 p))
      (𝓝 (0, 0)) (𝓝 (uBar (0, 0))) := by
  have hratio : Tendsto (fun p ↦ compensatedWeight Φ k 0 p / compensatedWeight Φ k 2 p)
      (𝓝 (0, 0)) (𝓝 1) :=
    (div_one (1 : ℝ)) ▸ (tendsto_compensatedWeight_nhds_zero h0).div
      (tendsto_compensatedWeight_nhds_zero h2) one_ne_zero
  simpa only [mul_one, Real.sqrt_one, Function.comp_def] using
    hu.tendsto.mul (Real.continuous_sqrt.continuousAt.tendsto.comp hratio)

/-- **Singular-weight power-law sufficiency at the origin**:
$|\Phi_i(x)| \le C\rho(x)^{-p_{\mathrm{exp}}}$ with $p_{\mathrm{exp}} < k$ implies
$\rho(x)^k \Phi_i(x) \to 0$. -/
theorem tendsto_meridionalRhoSq_pow_mul_nhds_zero_of_neg_rpow_bound
    {Φ : Fin 3 → (ℝ × ℝ → ℝ)} {k : ℕ} {i : Fin 3} {C p_exp : ℝ}
    (hk : 0 < k) (hp : p_exp < (k : ℝ))
    (hbound : ∀ᶠ x in 𝓝[≠] (0, 0), |Φ i x| ≤ C * meridionalRhoSq x ^ (-p_exp)) :
    Tendsto (fun x ↦ meridionalRhoSq x ^ k * Φ i x) (𝓝 (0, 0)) (𝓝 0) := by
  have hg0 : meridionalRhoSq (0, 0) ^ k * Φ i (0, 0) = 0 := by
    simp [meridionalRhoSq_apply, zero_pow hk.ne']
  suffices hwithin :
      ContinuousWithinAt (fun x ↦ meridionalRhoSq x ^ k * Φ i x) {(0, 0)}ᶜ (0, 0) by
    simpa only [hg0] using (continuousWithinAt_compl_self.mp hwithin).tendsto
  rw [ContinuousWithinAt, hg0, tendsto_zero_iff_norm_tendsto_zero]
  have hexp_pos : 0 < (k : ℝ) - p_exp := sub_pos.mpr hp
  have hρ : Continuous meridionalRhoSq :=
    (funext meridionalRhoSq_apply) ▸ (continuous_fst.pow 2).add (continuous_snd.pow 2)
  have hrpow : Tendsto (fun t : ℝ ↦ t ^ ((k : ℝ) - p_exp)) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow hexp_pos.ne'] using
      (Real.continuousAt_rpow_const 0 ((k : ℝ) - p_exp) (Or.inr hexp_pos.le)).tendsto
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (((mul_zero |C|) ▸ (tendsto_const_nhds (x := |C|)).mul (hrpow.comp
      (by simpa [meridionalRhoSq_apply] using (hρ.continuousAt (x := (0, 0))).tendsto))).mono_left
      nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin, hbound] with x hx hΦx
  have hρ_pos : 0 < meridionalRhoSq x := meridionalRhoSq_pos_iff.mpr hx
  dsimp only [Function.comp_def]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hρ_pos k), ← Real.rpow_natCast,
    show (k : ℝ) - p_exp = (k : ℝ) + -p_exp from sub_eq_add_neg _ _, Real.rpow_add hρ_pos,
    mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (hΦx.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg hρ_pos.le _)))
    (Real.rpow_nonneg hρ_pos.le _)

/-! ### 2. High-order matrix certificate, low/high compatibility, net margins, and gap -/

/-- **High-order matrix certificate**:
$\lambda_{\max}(\mathbb{M}_{\mathcal{L}}^{(k),\mathrm{full}}) \le
-\Lambda_{D^\alpha L}^{\mathrm{full}}$ a.e. implies
$\int_{\mathbb{D}} \mathbf{V}_k^\top \mathbb{M}_{\mathcal{L}}^{(k),\mathrm{full}} \mathbf{V}_k
\le -\Lambda_{D^\alpha L}^{\mathrm{full}}\,\mathfrak{H}_k(v)^2$. -/
theorem integral_dotProduct_highOrderDampingMat_le
    {lam CBar cuBar cuRes Λ_DL_full : ℝ} {uBar ψBar : ℝ × ℝ → ℝ}
    {Φ : Fin 3 → (ℝ × ℝ → ℝ)} {k : ℕ} {v : Fin 3 → (ℝ × ℝ → ℝ)}
    (heig : ∀ᵐ p ∂halfPlaneMeasure,
      maxHermitianEigenvalue
        (isHermitian_highOrderDampingMat lam CBar cuBar cuRes uBar ψBar Φ k p) ≤ -Λ_DL_full)
    (hΦ : ∀ i : Fin 3, ∀ᵐ p ∂halfPlaneMeasure, 0 ≤ Φ i p)
    (hv_int : ∀ i : Fin 3, ∀ m ∈ Finset.range (k + 1),
      Integrable (fun p ↦ bivDeriv m (k - m) (v i) p ^ 2 * compensatedWeight Φ k i p)
        halfPlaneMeasure)
    (hquad_int : Integrable (fun p ↦ dotProduct (weightedHighOrderState Φ k v p)
      (highOrderDampingMat lam CBar cuBar cuRes uBar ψBar Φ k p *ᵥ
        weightedHighOrderState Φ k v p)) halfPlaneMeasure) :
    ∫ p, dotProduct (weightedHighOrderState Φ k v p)
        (highOrderDampingMat lam CBar cuBar cuRes uBar ψBar Φ k p *ᵥ
          weightedHighOrderState Φ k v p) ∂halfPlaneMeasure ≤
      -Λ_DL_full * highOrderEnergySq Φ k v := by
  have hnorm_int : Integrable (fun p ↦ dotProduct (weightedHighOrderState Φ k v p)
      (weightedHighOrderState Φ k v p)) halfPlaneMeasure :=
    (integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun q _ ↦
      hv_int i q.val (Finset.mem_range.mpr q.isLt)).congr
        (dotProduct_weightedHighOrderState_ae hΦ).symm
  rw [← integral_dotProduct_weightedHighOrderState hΦ hv_int, ← integral_const_mul]
  refine integral_mono_ae hquad_int (hnorm_int.const_mul (-Λ_DL_full)) ?_
  filter_upwards [heig] with p hp
  exact (dotProduct_mulVec_le_maxHermitianEigenvalue _ _).trans
    (mul_le_mul_of_nonneg_right hp (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))

/-- **Matrix-level low-order and high-order compatibility** with weight $\mu_k \ge 0$. -/
theorem combined_localized_and_highOrder_matrix_le
    {lam CBar cuBar cuRes μ_k Λ_mat_loc A_Lk_loc Λ_DL_full : ℝ} {uBar ψBar : ℝ × ℝ → ℝ}
    {Φ v : Fin 3 → (ℝ × ℝ → ℝ)} {k : ℕ} (hμ : 0 ≤ μ_k)
    (hlow : ∫ p, dotProduct (weightedLowOrderState Φ v p)
        (lowOrderDampingMat lam CBar cuBar cuRes ψBar Φ p *ᵥ weightedLowOrderState Φ v p)
        ∂halfPlaneMeasure ≤
      -Λ_mat_loc * lowOrderEnergySq Φ v + A_Lk_loc * highOrderEnergySq Φ k v)
    (hhigh : ∫ p, dotProduct (weightedHighOrderState Φ k v p)
        (highOrderDampingMat lam CBar cuBar cuRes uBar ψBar Φ k p *ᵥ
          weightedHighOrderState Φ k v p) ∂halfPlaneMeasure ≤
      -Λ_DL_full * highOrderEnergySq Φ k v) :
    (∫ p, dotProduct (weightedLowOrderState Φ v p)
        (lowOrderDampingMat lam CBar cuBar cuRes ψBar Φ p *ᵥ weightedLowOrderState Φ v p)
        ∂halfPlaneMeasure) +
      μ_k * ∫ p, dotProduct (weightedHighOrderState Φ k v p)
        (highOrderDampingMat lam CBar cuBar cuRes uBar ψBar Φ k p *ᵥ
          weightedHighOrderState Φ k v p) ∂halfPlaneMeasure ≤
      -Λ_mat_loc * lowOrderEnergySq Φ v -
        (μ_k * Λ_DL_full - A_Lk_loc) * highOrderEnergySq Φ k v := by
  linarith [mul_le_mul_of_nonneg_left hhigh hμ]

/-- Strict positivity of the combined matrix-level top-order margin holds iff
$A_{\mathcal{L}}^{k,\mathrm{loc}} < \mu_k \Lambda_{D^\alpha L}^{\mathrm{full}}$. -/
theorem highOrder_matrix_compatibility_iff (μ_k Λ_DL_full A_Lk_loc : ℝ) :
    0 < μ_k * Λ_DL_full - A_Lk_loc ↔ A_Lk_loc < μ_k * Λ_DL_full := sub_pos

/-- Net low-order linear damping constant $\Lambda_{\mathcal{L},\mathrm{low}}$. -/
def netLowOrderDampingConst (Λ_mat_loc A_L0 : ℝ) : ℝ := Λ_mat_loc - A_L0
@[simp, grind =] theorem netLowOrderDampingConst_apply (Λ_mat_loc A_L0 : ℝ) :
    netLowOrderDampingConst Λ_mat_loc A_L0 = Λ_mat_loc - A_L0 := by rfl

/-- Net low-order top-derivative loss constant $\Lambda_{\mathcal{L},\mathrm{high}}$. -/
def netLowOrderLossConst (A_Lk A_Lk_loc : ℝ) : ℝ := A_Lk + A_Lk_loc
@[simp, grind =] theorem netLowOrderLossConst_apply (A_Lk A_Lk_loc : ℝ) :
    netLowOrderLossConst A_Lk A_Lk_loc = A_Lk + A_Lk_loc := by rfl

/-- Net high-order linear damping constant $\Lambda_{D^\alpha L,\mathrm{high}}$. -/
def netHighOrderDampingConst (Λ_DL_full A_lin_k_rem : ℝ) : ℝ := Λ_DL_full - A_lin_k_rem
@[simp, grind =] theorem netHighOrderDampingConst_apply (Λ_DL_full A_lin_k_rem : ℝ) :
    netHighOrderDampingConst Λ_DL_full A_lin_k_rem = Λ_DL_full - A_lin_k_rem := by rfl

/-- Net high-order low-norm loss constant $\Lambda_{D^\alpha L,\mathrm{low}}$. -/
def netHighOrderLossConst (A_lin_0_rem : ℝ) : ℝ := A_lin_0_rem
@[simp, grind =] theorem netHighOrderLossConst_apply (A_lin_0_rem : ℝ) :
    netHighOrderLossConst A_lin_0_rem = A_lin_0_rem := by rfl

/-- **Aggregate low-order linear estimate** combining localized matrix bound and remainder. -/
theorem lowOrder_linear_estimate_of_localized_and_remainder
    {Φ matOp rem v : Fin 3 → (ℝ × ℝ → ℝ)} {k : ℕ} {Λ_mat_loc A_Lk_loc A_L0 A_Lk : ℝ}
    (hΦ : ∀ i : Fin 3, ∀ᵐ p ∂halfPlaneMeasure, 0 ≤ Φ i p)
    (hmat_int : ∀ i : Fin 3, Integrable (fun p ↦ matOp i p * v i p * Φ i p) halfPlaneMeasure)
    (hrem_int : ∀ i : Fin 3, Integrable (fun p ↦ rem i p * v i p * Φ i p) halfPlaneMeasure)
    (hmat : vecWeightedInner Φ matOp v ≤
      -Λ_mat_loc * lowOrderEnergySq Φ v + A_Lk_loc * highOrderEnergySq Φ k v)
    (hrem : |vecWeightedInner Φ rem v| ≤
      A_L0 * lowOrderEnergySq Φ v + A_Lk * highOrderEnergySq Φ k v) :
    vecWeightedInner Φ (matOp + rem) v ≤
      -netLowOrderDampingConst Λ_mat_loc A_L0 * lowOrderEnergy Φ v ^ 2 +
        netLowOrderLossConst A_Lk A_Lk_loc * highOrderEnergy Φ k v ^ 2 := by
  rw [vecWeightedInner_add_left hmat_int hrem_int, lowOrderEnergy_sq hΦ, highOrderEnergy_sq hΦ,
    netLowOrderDampingConst_apply, netLowOrderLossConst_apply]
  linarith [(le_abs_self (vecWeightedInner Φ rem v)).trans hrem]

/-- **Aggregate high-order linear estimate** combining full matrix bound and remainder. -/
theorem highOrder_linear_estimate_of_matrix_and_remainder
    {lam CBar cuBar cuRes : ℝ} {uBar ψBar : ℝ × ℝ → ℝ}
    {Φ L v : Fin 3 → (ℝ × ℝ → ℝ)} {k : ℕ} {Λ_DL_full A_lin_k_rem A_lin_0_rem : ℝ}
    (hΦ : ∀ i : Fin 3, ∀ᵐ p ∂halfPlaneMeasure, 0 ≤ Φ i p)
    (hmat : ∫ p, dotProduct (weightedHighOrderState Φ k v p)
        (highOrderDampingMat lam CBar cuBar cuRes uBar ψBar Φ k p *ᵥ
          weightedHighOrderState Φ k v p) ∂halfPlaneMeasure ≤
      -Λ_DL_full * highOrderEnergySq Φ k v)
    (hrem : |highOrderInner Φ k L v -
        ∫ p, dotProduct (weightedHighOrderState Φ k v p)
          (highOrderDampingMat lam CBar cuBar cuRes uBar ψBar Φ k p *ᵥ
            weightedHighOrderState Φ k v p) ∂halfPlaneMeasure| ≤
      A_lin_k_rem * highOrderEnergySq Φ k v + A_lin_0_rem * lowOrderEnergySq Φ v) :
    highOrderInner Φ k L v ≤
      netHighOrderLossConst A_lin_0_rem * lowOrderEnergy Φ v ^ 2 -
        netHighOrderDampingConst Λ_DL_full A_lin_k_rem * highOrderEnergy Φ k v ^ 2 := by
  rw [lowOrderEnergy_sq hΦ, highOrderEnergy_sq hΦ, netHighOrderLossConst_apply,
    netHighOrderDampingConst_apply]
  linarith [(le_abs_self _).trans hrem]

/-- **Necessary and sufficient condition for a positive linear stability margin**:
$\exists \mu_k > 0,\ \Lambda_{\mathrm{stab}}(\mu_k) > 0 \iff
\Lambda_{\mathcal{L},\mathrm{high}} \Lambda_{D^\alpha L,\mathrm{low}} <
\Lambda_{\mathcal{L},\mathrm{low}} \Lambda_{D^\alpha L,\mathrm{high}}$. -/
theorem exists_pos_stabilityMargin_iff
    {Λ_L_low Λ_L_high Λ_DL_low Λ_DL_high : ℝ}
    (hL_low : 0 < Λ_L_low) (hDL_high : 0 < Λ_DL_high)
    (hL_high : 0 ≤ Λ_L_high) (hDL_low : 0 ≤ Λ_DL_low) :
    (∃ μ_k > 0, 0 < stabilityMargin Λ_L_low Λ_L_high Λ_DL_low Λ_DL_high μ_k) ↔
      Λ_L_high * Λ_DL_low < Λ_L_low * Λ_DL_high := by
  constructor
  · rintro ⟨μ, hμ, hpos⟩
    rw [stabilityMargin_apply, lt_min_iff, sub_pos, sub_pos, div_lt_iff₀ hμ] at hpos
    rcases eq_or_lt_of_le hDL_low with rfl | hDL_pos
    · simpa using mul_pos hL_low hDL_high
    · have h2 : Λ_L_high < Λ_DL_high * (Λ_L_low / Λ_DL_low) := hpos.2.trans
        (mul_lt_mul_of_pos_left ((lt_div_iff₀ hDL_pos).mpr (by linarith [hpos.1])) hDL_high)
      have h3 := mul_lt_mul_of_pos_right h2 hDL_pos
      rw [mul_assoc, div_mul_cancel₀ _ hDL_pos.ne'] at h3; linarith
  · intro hprod; rcases eq_or_lt_of_le hDL_low with rfl | hDL_pos
    · refine ⟨(Λ_L_high + 1) / Λ_DL_high, by positivity, ?_⟩
      rw [stabilityMargin_apply, lt_min_iff, mul_zero, sub_zero, sub_pos,
        div_lt_iff₀ (by positivity)]
      exact ⟨hL_low, by rw [mul_div_cancel₀ _ hDL_high.ne']; linarith⟩
    · let μ := (Λ_L_high / Λ_DL_high + Λ_L_low / Λ_DL_low) / 2
      have hlt : Λ_L_high / Λ_DL_high < Λ_L_low / Λ_DL_low := by
        rw [div_lt_div_iff₀ hDL_high hDL_pos]; linarith
      have hμ_pos : 0 < μ :=
        lt_of_le_of_lt (div_nonneg hL_high hDL_high.le) (by dsimp [μ]; linarith)
      refine ⟨μ, hμ_pos, ?_⟩
      rw [stabilityMargin_apply, lt_min_iff, sub_pos, sub_pos, div_lt_iff₀ hμ_pos]
      have h3 : Λ_L_high < μ * Λ_DL_high :=
        (div_lt_iff₀ hDL_high).mp (show Λ_L_high / Λ_DL_high < μ by dsimp [μ]; linarith)
      exact ⟨by linarith [(lt_div_iff₀ hDL_pos).mp (show μ < Λ_L_low / Λ_DL_low by
            dsimp [μ]; linarith)], by linarith⟩

/-- Computer-assisted weight/profile optimization gap functional
$\mathcal{J} = \inf_{\delta \in A_\delta} (\Lambda_3 \delta + \Lambda_{\mathcal{R}} / \delta) -
\Lambda_{\mathrm{stab}}$. -/
def certificateGap (Λ₃ Λ_R Λ_stab : ℝ) (A_δ : Set ℝ) : ℝ :=
  sInf ((fun δ ↦ Λ₃ * δ + Λ_R / δ) '' A_δ) - Λ_stab
@[simp, grind =] theorem certificateGap_apply (Λ₃ Λ_R Λ_stab : ℝ) (A_δ : Set ℝ) :
    certificateGap Λ₃ Λ_R Λ_stab A_δ =
      sInf ((fun δ ↦ Λ₃ * δ + Λ_R / δ) '' A_δ) - Λ_stab := by rfl

/-- **Exact certification criterion $\mathcal{J} < 0$**: `certificateGap < 0` iff
$\exists \delta_* \in A_\delta,\ \Lambda_3 \delta_* + \Lambda_{\mathcal{R}} / \delta_* <
\Lambda_{\mathrm{stab}}$. -/
theorem certificateGap_lt_zero_iff {Λ₃ Λ_R Λ_stab : ℝ} {A_δ : Set ℝ}
    (hA_ne : A_δ.Nonempty) (hA_pos : A_δ ⊆ Ioi 0) (hΛ₃ : 0 ≤ Λ₃) (hΛ_R : 0 ≤ Λ_R) :
    certificateGap Λ₃ Λ_R Λ_stab A_δ < 0 ↔
      ∃ δ_star ∈ A_δ, Λ₃ * δ_star + Λ_R / δ_star < Λ_stab := by
  rw [certificateGap_apply, sub_lt_zero, csInf_lt_iff
    ⟨0, by rintro _ ⟨δ, hδ, rfl⟩; have : 0 < δ := hA_pos hδ; positivity⟩ (hA_ne.image _)]
  simp only [mem_image, exists_exists_and_eq_and]

/-- Unconstrained optimization formula over $A_\delta = (0, \infty)$:
$\mathcal{J} = 2\sqrt{\Lambda_3 \Lambda_{\mathcal{R}}} - \Lambda_{\mathrm{stab}}$. -/
theorem certificateGap_Ioi_eq {Λ₃ Λ_R : ℝ} (Λ_stab : ℝ)
    (hΛ₃ : 0 < Λ₃) (hΛ_R : 0 < Λ_R) :
    certificateGap Λ₃ Λ_R Λ_stab (Ioi 0) = 2 * Real.sqrt (Λ₃ * Λ_R) - Λ_stab := by
  rw [certificateGap_apply]; congr 1; refine le_antisymm ?_ ?_
  · exact csInf_le ⟨0, by rintro _ ⟨δ, hδ : 0 < δ, rfl⟩; positivity⟩
      ⟨Real.sqrt (Λ_R / Λ₃), Real.sqrt_pos.mpr (div_pos hΛ_R hΛ₃), closing_radius_opt_eq hΛ₃ hΛ_R⟩
  · refine le_csInf ((nonempty_Ioi (a := (0 : ℝ))).image _) ?_
    rintro _ ⟨δ, hδ : 0 < δ, rfl⟩
    have hprod : Real.sqrt (Λ₃ * δ) * Real.sqrt (Λ_R / δ) = Real.sqrt (Λ₃ * Λ_R) := by
      rw [← Real.sqrt_mul (by positivity),
        show Λ₃ * δ * (Λ_R / δ) = Λ₃ * Λ_R by field_simp [hδ.ne']]
    nlinarith [sq_nonneg (Real.sqrt (Λ₃ * δ) - Real.sqrt (Λ_R / δ)),
      Real.sq_sqrt (mul_nonneg hΛ₃.le hδ.le), Real.sq_sqrt (div_nonneg hΛ_R.le hδ.le), hprod]

/-- **Concrete intended-domain $k = 4$ ($15 \times 15$) strict high-order damping witness**
with $\lambda_{\max}(\mathbb{M}_{\mathcal{L}}^{(4),\mathrm{full}}(p)) \le -1/2 < 0$ everywhere. -/
theorem exists_smooth_strict_highOrderDampingMat_k4_witness :
    ∃ (lam CBar cuBar cuRes : ℝ) (uBar ψBar : ℝ × ℝ → ℝ) (Φ : Fin 3 → (ℝ × ℝ → ℝ)),
      ContDiff ℝ ∞ uBar ∧ ContDiff ℝ ∞ ψBar ∧
      (∀ i, ContDiff ℝ ∞ (Φ i) ∧ ∀ p, 1 ≤ Φ i p) ∧
      HasWeightCoercivityFloor 1 Φ ∧ HasFarFieldVelocityGrowth 1 1 Φ ∧
      (∀ i, IsRadiallyEven (Φ i)) ∧
      ∀ p : ℝ × ℝ,
        maxHermitianEigenvalue
          (isHermitian_highOrderDampingMat lam CBar cuBar cuRes uBar ψBar Φ 4 p) ≤ -(1 / 2 : ℝ) ∧
        maxHermitianEigenvalue
          (isHermitian_highOrderDampingMat lam CBar cuBar cuRes uBar ψBar Φ 4 p) < 0 := by
  refine ⟨1 / 2, 0, -1, 0, 0, 0, smoothQuadraticWeight, contDiff_const, contDiff_const,
    fun _ ↦ ⟨contDiff_const.add ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)), fun p ↦ by
      simp only [smoothQuadraticWeight_apply]; linarith [meridionalRhoSq_nonneg p]⟩,
    admissible_smoothQuadraticWeight.1, admissible_smoothQuadraticWeight.2.1,
    admissible_smoothQuadraticWeight.2.2, fun p ↦ ?_⟩
  let Gr := refTransportR (1 / 2) (0 : ℝ × ℝ → ℝ)
  let Gz := refTransportZ (1 / 2) 0 (0 : ℝ × ℝ → ℝ)
  have hpR0 (x : ℝ × ℝ) : partialRho (0 : ℝ × ℝ → ℝ) x = 0 := by simp [partialRho_def]
  have hpZ0 (x : ℝ × ℝ) : partialZ (0 : ℝ × ℝ → ℝ) x = 0 := by simp [partialZ_def]
  have hur0 : meridianVelR (0 : ℝ × ℝ → ℝ) = 0 :=
    funext fun x ↦ by simp [meridianVelR_apply, hpZ0 x]
  have huz0 : meridianVelZ (0 : ℝ × ℝ → ℝ) = 0 :=
    funext fun x ↦ by simp [meridianVelZ_apply, hpR0 x]
  have hGr_eq : Gr = fun x ↦ (1 / 2 : ℝ) * x.1 :=
    funext fun x ↦ by rw [show Gr x = refTransportR (1 / 2) 0 x from rfl, refTransportR_apply, hur0]
                      simp
  have hGz_eq : Gz = fun x ↦ (1 / 2 : ℝ) * x.2 :=
    funext fun x ↦ by rw [show Gz x = refTransportZ (1 / 2) 0 0 x from rfl, refTransportZ_apply,
                        huz0]; simp
  have hGr_r : partialRho Gr p = 1 / 2 := by
    rw [hGr_eq, partialRho_def]; have := ((hasDerivAt_id p.1).const_mul (1 / 2 : ℝ)).deriv; simp
  have hGz_z : partialZ Gz p = 1 / 2 := by
    rw [hGz_eq, partialZ_def]; have := ((hasDerivAt_id p.2).const_mul (1 / 2 : ℝ)).deriv; simp
  let d : Fin 3 × Fin 5 → ℝ := fun idx ↦
    highOrderTransportDiag Gr Gz smoothQuadraticWeight 4 idx.1 idx.2 p - 3 / 2
  have hdiag : highOrderDampingMat (1 / 2) 0 (-1) 0 (0 : ℝ × ℝ → ℝ) (0 : ℝ × ℝ → ℝ)
      smoothQuadraticWeight 4 p = Matrix.diagonal d := by
    ext ⟨i, q⟩ ⟨j, rIdx⟩
    by_cases hij : i = j <;> by_cases hqr : q = rIdx
    · subst hij hqr; dsimp only [d]; fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, highOrderDampingMat_apply,
          Matrix.diagonal_apply, ↓reduceIte, Gr, Gz, hur0, huz0, hpR0, hpZ0] <;> ring
    · subst hij
      simp only [highOrderDampingMat_apply, Matrix.diagonal_apply, Prod.mk.injEq, true_and, hqr,
        ↓reduceIte, hur0, huz0, hpR0, hpZ0]; split_ifs <;> ring
    · subst hqr
      simp only [highOrderDampingMat_apply, Matrix.diagonal_apply, Prod.mk.injEq, hij, false_and,
        ↓reduceIte]; fin_cases i <;> fin_cases j <;> simp [hur0, huz0, hpR0, hpZ0] at hij ⊢
    · simp [highOrderDampingMat_apply, hij, hqr]
  have hle : maxHermitianEigenvalue
      (isHermitian_highOrderDampingMat (1 / 2) 0 (-1) 0 0 0 smoothQuadraticWeight 4 p) ≤
        -(1 / 2 : ℝ) := by
    rw [maxHermitianEigenvalue_congr _ (Matrix.isHermitian_diagonal d) hdiag,
      maxHermitianEigenvalue_diagonal, Finset.sup'_le_iff]
    rintro ⟨i, q⟩ _
    let W4 := compensatedWeight smoothQuadraticWeight 4 i; let ρ2 := meridionalRhoSq p
    let φ4 : ℝ → ℝ := fun ρ ↦ 1 + ρ ^ 4 + ρ ^ 5
    have hW_eq : W4 = fun x ↦ φ4 (meridionalRhoSq x) := funext fun _ ↦ by
      simp only [W4, compensatedWeight_apply, smoothQuadraticWeight_apply, φ4]; ring
    have hW_pos : 0 < W4 p := by
      rw [hW_eq]; have := meridionalRhoSq_nonneg p; dsimp [φ4]; positivity
    have hφ4_hd (ρ : ℝ) : HasDerivAt φ4 (4 * ρ ^ 3 + 5 * ρ ^ 4) ρ :=
      ((((hasDerivAt_pow 4 ρ).const_add (1 : ℝ)).add (hasDerivAt_pow 5 ρ)).congr_deriv (by ring))
    have hpd (t : ℝ) (f : ℝ → ℝ) (hf : HasDerivAt f (2 * t) t) :
        HasDerivAt (fun s ↦ φ4 (f s)) (2 * t * (4 * f t ^ 3 + 5 * f t ^ 4)) t :=
      ((hφ4_hd (f t)).comp t hf).congr_deriv (by ring)
    have hW_diff : DifferentiableAt ℝ W4 p := by
      rw [hW_eq]; exact (hφ4_hd ρ2).differentiableAt.comp p
        (((show ContDiff ℝ ∞ meridionalRhoSq from (funext meridionalRhoSq_apply) ▸
          (contDiff_fst.pow 2).add (contDiff_snd.pow 2)).contDiffAt (x := p)).differentiableAt
            (by simp))
    have hpr : partialRho W4 p = 2 * p.1 * (4 * ρ2 ^ 3 + 5 * ρ2 ^ 4) := hW_eq ▸
      (hpd p.1 (fun r ↦ r ^ 2 + p.2 ^ 2)
        (((hasDerivAt_pow 2 p.1).add_const _).congr_deriv (by ring))).deriv
    have hpz : partialZ W4 p = 2 * p.2 * (4 * ρ2 ^ 3 + 5 * ρ2 ^ 4) := hW_eq ▸
      (hpd p.2 (fun z ↦ p.1 ^ 2 + z ^ 2)
        (((hasDerivAt_pow 2 p.2).const_add _).congr_deriv (by ring))).deriv
    have hmul_D := mul_transportDampingCoeff_eq hW_pos hW_diff (G_r := Gr) (G_z := Gz)
    rw [hGr_r, hGz_z, hpr, hpz, congrFun hGr_eq p, congrFun hGz_eq p] at hmul_D
    dsimp only [d]; rw [highOrderTransportDiag_apply, hGr_r, hGz_z]
    refine le_of_mul_le_mul_left ?_ hW_pos
    rw [show W4 p * (transportDampingCoeff Gr Gz W4 p -
          (q.val : ℝ) * (1 / 2) - ((4 - q.val : ℕ) : ℝ) * (1 / 2) - 3 / 2) =
        -3 - ρ2 ^ 4 - (1 / 2 : ℝ) * ρ2 ^ 5 by
      have hq_sum : (q.val : ℝ) + ((4 - q.val : ℕ) : ℝ) = 4 := by
        exact_mod_cast (show q.val + (4 - q.val) = 4 by have := q.isLt; omega)
      linear_combination hmul_D - ((1 / 2 : ℝ) * W4 p) * hq_sum + (-3 : ℝ) * (congrFun hW_eq p) +
        ((1 / 2 : ℝ) * (4 * ρ2 ^ 3 + 5 * ρ2 ^ 4)) * (meridionalRhoSq_apply p).symm,
      congrFun hW_eq p]
    nlinarith [pow_nonneg (meridionalRhoSq_nonneg p) 4, pow_nonneg (meridionalRhoSq_nonneg p) 5]
  exact ⟨hle, by linarith⟩

end Papers.arxiv_2609_10867
end
