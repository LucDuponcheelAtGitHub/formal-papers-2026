module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenxuan Guo, Panos Toulis, Yuhao Wang,
   "Finite-sample Valid Permutation Inference under Multi-way Clustering", arXiv:2601.08610
   (v2), https://arxiv.org/abs/2601.08610. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_08610.DyadicTest
public import Papers.arxiv_2601_08610.PowerUpperBounds

/-!
# Asymptotic Quadratic-Gap Analysis for Dyadic Invariant Permutation Tests

This module formalizes the single-regressor covariate model, the deterministic rejection gap
criterion for the invariant permutation test, and the uniform/sequential quadratic-form lower
bounds on the partialling-out projections (without variance-normalization assumptions) from
Section 4, Appendix G.1, and Appendix G.2 of Guo, Toulis, and Wang (2026), *Finite-sample Valid
Permutation Inference under Multi-way Clustering* (`arXiv:2601.08610v2`).

## Main declarations

* `dyadicTreatmentMat`, `iptPValue_eq_inv_succ_of_gap`, `not_inv_succ_lt_iptPValue_of_gap`:
  Linear covariate model $\mathbf{D} = \mathbf{X}\beta^D + e$ ($d = 1$) and deterministic
  rejection criterion forcing $\mathrm{pval} = 1 / (K + 1)$.
* `lemma2LowerBound`, `lemma2LowerBound_pos`, `eventually_lemma2_low_bound_of_abs_trace_le`,
  `lemma2_low_bound`, `lemma2_low_bound_algConstructPerm`: Asymptotic quadratic-gap constant,
  uniform bounded-trace lower bound, and sequential high-probability lower bounds for
  $(e^\top V_j V_j^\top e \mp e^\top V_k V_k^\top P_k e) / n^2$.

## Source correspondence

* Section 4 (lines 382–386): Linear covariate representation
  $\mathbf{D} = \mathbf{X}\beta^D + e$.
* Appendix G.1 (lines 1360–1503): Lemma 2,
  nine-term quadratic expansion, and rejection gap criteria.

## Formalization Notes

* Appendix G (Eq. (20), lines 1265–1267, and line 1441) invokes variance
  normalization $1 \le \mathbb{E}[(\xi_1^e)^2] \le 2$ and $\mathbb{E}[(\zeta_{11}^e)^2] \ge 1$;
  the Lemma 2 lower bounds here are proved directly for general positive finite second moments
  without variance normalization, and without assuming $(K + 1) \mid n$ in
  `lemma2_low_bound_algConstructPerm`.
-/

public section

namespace Papers.arxiv_2601_08610

open Filter MeasureTheory Matrix ProbabilityTheory Topology
open scoped ENNReal Finset Matrix

/-! ### 1. Linear Covariate Design Carrier and Deterministic Rejection Algebra -/

/-- Single-regressor ($d = 1$) linear covariate matrix $\mathbf{D} = \mathbf{X}\beta^D + e \in
\mathbb{R}^{N \times 1}$ with nuisance projection $\mathbf{X}\beta^D$ and residual $e$. -/
def dyadicTreatmentMat {N p : ℕ} (X : Matrix (Fin N) (Fin p) ℝ)
    (β_D : Fin p → ℝ) (e : Fin N → ℝ) : Matrix (Fin N) (Fin 1) ℝ :=
  Matrix.of fun r _ ↦ X.mulVec β_D r + e r

/-- Unfolding identity for `dyadicTreatmentMat`. -/
theorem dyadicTreatmentMat_def {N p : ℕ} (X : Matrix (Fin N) (Fin p) ℝ)
    (β_D : Fin p → ℝ) (e : Fin N → ℝ) :
    dyadicTreatmentMat X β_D e = Matrix.of fun r _ ↦ X.mulVec β_D r + e r := by rfl

@[simp, grind =]
theorem dyadicTreatmentMat_apply {N p : ℕ} (X : Matrix (Fin N) (Fin p) ℝ)
    (β_D : Fin p → ℝ) (e : Fin N → ℝ) (r : Fin N) (m : Fin 1) :
    dyadicTreatmentMat X β_D e r m = X.mulVec β_D r + e r := by rfl

private lemma dyadicTreatmentMat_mulVec_const {N p : ℕ}
    (X : Matrix (Fin N) (Fin p) ℝ) (β_D : Fin p → ℝ) (e : Fin N → ℝ) (b : ℝ) :
    (dyadicTreatmentMat X β_D e).mulVec (fun _ ↦ b) = X.mulVec (b • β_D) + b • e := by
  ext r
  rw [Matrix.mulVec_smul]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, dyadicTreatmentMat_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma dotProduct_transpose_mulVec_eq {N r : ℕ}
    (V : Matrix (Fin N) (Fin r) ℝ) (u w : Fin N → ℝ) :
    dotProduct (Vᵀ.mulVec u) (Vᵀ.mulVec w) = dotProduct u ((V * Vᵀ).mulVec w) := by
  symm
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

private lemma partiallingStat_dyadicTreatmentMat_eq {N p r : ℕ}
    {X X_perm : Matrix (Fin N) (Fin p) ℝ} {V : Matrix (Fin N) (Fin r) ℝ}
    (hV : IsPartiallingOutMatrix X X_perm V) (β_D γ : Fin p → ℝ) (b : ℝ) (e ε : Fin N → ℝ) :
    partiallingStat (dyadicTreatmentMat X β_D e) V
      (X.mulVec γ + (dyadicTreatmentMat X β_D e).mulVec (fun _ ↦ b) + ε) =
      |b * dotProduct e ((V * Vᵀ).mulVec e) + dotProduct e ((V * Vᵀ).mulVec ε)| := by
  rw [partiallingStat_fin_one]
  have hcol : (fun i ↦ dyadicTreatmentMat X β_D e i 0) = X.mulVec β_D + e := by
    ext i; simp [dyadicTreatmentMat_apply]
  have hy : X.mulVec γ + (dyadicTreatmentMat X β_D e).mulVec (fun _ ↦ b) + ε =
      X.mulVec (γ + b • β_D) + (b • e + ε) := by
    rw [dyadicTreatmentMat_mulVec_const, Matrix.mulVec_add]; abel
  rw [hcol, hy, hV.transpose_mulVec_null β_D e, hV.transpose_mulVec_null (γ + b • β_D) (b • e + ε),
    Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul,
    dotProduct_transpose_mulVec_eq, dotProduct_transpose_mulVec_eq]

private lemma partiallingStat_perm_dyadicTreatmentMat_eq {N p r : ℕ}
    {X : Matrix (Fin N) (Fin p) ℝ} {P : Matrix (Fin N) (Fin N) ℝ} {V : Matrix (Fin N) (Fin r) ℝ}
    (hV : IsPartiallingOutMatrix X (P * X) V) (β_D γ : Fin p → ℝ) (b : ℝ) (e ε : Fin N → ℝ) :
    partiallingStat (dyadicTreatmentMat X β_D e) V
      (P.mulVec (X.mulVec γ + (dyadicTreatmentMat X β_D e).mulVec (fun _ ↦ b) + ε)) =
      |b * dotProduct e ((V * Vᵀ * P).mulVec e) + dotProduct e ((V * Vᵀ * P).mulVec ε)| := by
  rw [partiallingStat_fin_one]
  have hcol : (fun i ↦ dyadicTreatmentMat X β_D e i 0) = X.mulVec β_D + e := by
    ext i; simp [dyadicTreatmentMat_apply]
  have hy : X.mulVec γ + (dyadicTreatmentMat X β_D e).mulVec (fun _ ↦ b) + ε =
      X.mulVec (γ + b • β_D) + (b • e + ε) := by
    rw [dyadicTreatmentMat_mulVec_const, Matrix.mulVec_add]; abel
  rw [hcol, hy, hV.transpose_mulVec_null β_D e,
    hV.transpose_mulVec_perm_null (γ + b • β_D) (b • e + ε),
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
    dotProduct_add, dotProduct_smul, smul_eq_mul,
    dotProduct_transpose_mulVec_eq, dotProduct_transpose_mulVec_eq,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- Deterministic rejection algebra: when $b \ne 0$, $(e^\top V_j V_j^\top e \mp
e^\top V_k V_k^\top P_k e) \ge c_0 S$, and both error inner products $|e^\top V_j V_j^\top
\varepsilon|$ and $|e^\top V_k V_k^\top P_k \varepsilon|$ are strictly below $(c_0 / 3) |b| S$
for all $j, k$, every permuted statistic is strictly dominated by `minorizedStat` and
`iptPValue` equals $1 / (K + 1)$. -/
theorem iptPValue_eq_inv_succ_of_gap {N p r K : ℕ} [NeZero K]
    (X : Matrix (Fin N) (Fin p) ℝ) (β_D γ : Fin p → ℝ) {b : ℝ} (hb : b ≠ 0)
    (e ε : Fin N → ℝ) (P : Fin K → Matrix (Fin N) (Fin N) ℝ)
    (V : Fin K → Matrix (Fin N) (Fin r) ℝ)
    (hV : ∀ k : Fin K, IsPartiallingOutMatrix X (P k * X) (V k))
    {c₀ S : ℝ} (hc₀ : 0 < c₀) (hS : 0 < S)
    (hgap_sub : ∀ j k : Fin K,
      c₀ * S ≤ dotProduct e ((V j * (V j)ᵀ).mulVec e) -
        dotProduct e ((V k * (V k)ᵀ * P k).mulVec e))
    (hgap_add : ∀ j k : Fin K,
      c₀ * S ≤ dotProduct e ((V j * (V j)ᵀ).mulVec e) +
        dotProduct e ((V k * (V k)ᵀ * P k).mulVec e))
    (herr_unperm : ∀ j : Fin K,
      |dotProduct e ((V j * (V j)ᵀ).mulVec ε)| < (c₀ / 3) * |b| * S)
    (herr_perm : ∀ k : Fin K,
      |dotProduct e ((V k * (V k)ᵀ * P k).mulVec ε)| < (c₀ / 3) * |b| * S) :
    iptPValue (dyadicTreatmentMat X β_D e) V P
      (X.mulVec γ + (dyadicTreatmentMat X β_D e).mulVec (fun _ ↦ b) + ε) =
      1 / ((K + 1 : ℕ) : ℝ) := by
  let D := dyadicTreatmentMat X β_D e
  let y := X.mulVec γ + D.mulVec (fun _ ↦ b) + ε
  have hlt : ∀ j k : Fin K, partiallingStat D (V k) ((P k).mulVec y) < partiallingStat D (V j) y :=
    fun j k ↦ by
      rw [partiallingStat_dyadicTreatmentMat_eq (hV j) β_D γ b e ε,
        partiallingStat_perm_dyadicTreatmentMat_eq (hV k) β_D γ b e ε]
      let A_j := dotProduct e ((V j * (V j)ᵀ).mulVec e)
      let B_k := dotProduct e ((V k * (V k)ᵀ * P k).mulVec e)
      let R_j := dotProduct e ((V j * (V j)ᵀ).mulVec ε)
      let S_k := dotProduct e ((V k * (V k)ᵀ * P k).mulVec ε)
      have hcs_pos : 0 < c₀ * S := mul_pos hc₀ hS
      have hB_abs : |B_k| + c₀ * S ≤ A_j := by
        have h1 := hgap_sub j k; have h2 := hgap_add j k
        have hle : |B_k| ≤ A_j - c₀ * S := abs_le.mpr ⟨by linarith, by linarith⟩
        linarith
      have hA_pos : 0 < A_j := by linarith [abs_nonneg B_k]
      have hb_pos : 0 < |b| := abs_pos.mpr hb
      have hmul : |b| * |B_k| + c₀ * |b| * S ≤ |b| * A_j := by
        nlinarith [mul_le_mul_of_nonneg_left hB_abs hb_pos.le]
      have htri_k : |b * B_k + S_k| ≤ |b| * |B_k| + |S_k| :=
        (abs_add_le _ _).trans_eq (by rw [abs_mul])
      have htri_j : |b| * A_j ≤ |b * A_j + R_j| + |R_j| := by
        have h1 : |b * A_j| ≤ |b * A_j + R_j| + |-R_j| := by
          simpa using abs_add_le (b * A_j + R_j) (-R_j)
        rwa [abs_mul, abs_of_pos hA_pos, abs_neg] at h1
      have hu := herr_unperm j; have hp := herr_perm k
      have hcbs : 0 < c₀ * |b| * S := mul_pos (mul_pos hc₀ hb_pos) hS
      linarith
  have hempty : (Finset.univ.filter fun k : Fin K ↦
      minorizedStat D V y ≤ partiallingStat D (V k) ((P k).mulVec y)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro k _
    rw [minorizedStat_def, not_le]
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun j : Fin K ↦ partiallingStat D (V j) y)
    rw [hj₀]; exact hlt j₀ k
  rw [iptPValue_def, hempty, Finset.card_empty, Nat.cast_zero, add_zero]

/-- Specialization of `iptPValue_eq_inv_succ_of_gap` to stacked dyadic arrays of size $n^2$: under
the quadratic-gap and cross-term bounds, $1 / (K + 1) < \mathrm{pval}$ cannot occur. -/
theorem not_inv_succ_lt_iptPValue_of_gap {n p r K : ℕ} [NeZero K]
    (X : Matrix (Fin (n ^ 2)) (Fin p) ℝ) (β_D γ : Fin p → ℝ) {b : ℝ} (hb : b ≠ 0)
    (e ε : Fin (n ^ 2) → ℝ) (P : Fin K → Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) ℝ)
    (V : Fin K → Matrix (Fin (n ^ 2)) (Fin r) ℝ)
    (hV : ∀ k : Fin K, IsPartiallingOutMatrix X (P k * X) (V k))
    {c₀ S : ℝ} (hc₀ : 0 < c₀) (hS : 0 < S)
    (hgap_sub : ∀ j k : Fin K,
      c₀ * S ≤ dotProduct e ((V j * (V j)ᵀ).mulVec e) -
        dotProduct e ((V k * (V k)ᵀ * P k).mulVec e))
    (hgap_add : ∀ j k : Fin K,
      c₀ * S ≤ dotProduct e ((V j * (V j)ᵀ).mulVec e) +
        dotProduct e ((V k * (V k)ᵀ * P k).mulVec e))
    (herr_unperm : ∀ j : Fin K,
      |dotProduct e ((V j * (V j)ᵀ).mulVec ε)| < (c₀ / 3) * |b| * S)
    (herr_perm : ∀ k : Fin K,
      |dotProduct e ((V k * (V k)ᵀ * P k).mulVec ε)| < (c₀ / 3) * |b| * S) :
    ¬ (1 / ((K + 1 : ℕ) : ℝ) <
      iptPValue (dyadicTreatmentMat X β_D e) V P
        (dyadicOutcomeVec X (dyadicTreatmentMat X β_D e) γ (fun _ ↦ b) ε)) := by
  rw [dyadicOutcomeVec_def,
    iptPValue_eq_inv_succ_of_gap X β_D γ hb e ε P V hV hc₀ hS hgap_sub hgap_add herr_unperm
      herr_perm]
  exact lt_irrefl _

/-! ### 2. Quadratic-Gap Lower Bound Without Variance Normalization -/

/-- Asymptotic positive quadratic-gap constant
$\frac{\kappa^2 m}{2(2 + \kappa m)} (\mathbb{E}[(\xi_1^e)^2] + \mathbb{E}[(\eta_1^e)^2])$
lower-bounding $(e^\top V_j V_j^\top e \mp e^\top V_k V_k^\top P_k e) / n^2$. -/
noncomputable def lemma2LowerBound (κ m_gap : ℝ) (μ_ηe μ_ξe : Measure ℝ) : ℝ :=
  (κ ^ 2 * m_gap / (2 * (2 + κ * m_gap))) * ((∫ x : ℝ, x ^ 2 ∂μ_ξe) + ∫ x : ℝ, x ^ 2 ∂μ_ηe)

/-- Unfolding identity for `lemma2LowerBound`. -/
theorem lemma2LowerBound_def (κ m_gap : ℝ) (μ_ηe μ_ξe : Measure ℝ) :
    lemma2LowerBound κ m_gap μ_ηe μ_ξe =
      (κ ^ 2 * m_gap / (2 * (2 + κ * m_gap))) *
        ((∫ x : ℝ, x ^ 2 ∂μ_ξe) + ∫ x : ℝ, x ^ 2 ∂μ_ηe) := by rfl

/-- `lemma2LowerBound κ m_gap μ_ηe μ_ξe` is strictly positive whenever $m_{\mathrm{gap}} > 0$ and
`IsCovariateErrorMoment μ_ηe μ_ξe μ_ζe κ` holds. -/
theorem lemma2LowerBound_pos {κ m_gap : ℝ} {μ_ηe μ_ξe μ_ζe : Measure ℝ}
    (hm : 0 < m_gap) (hCov : IsCovariateErrorMoment μ_ηe μ_ξe μ_ζe κ) :
    0 < lemma2LowerBound κ m_gap μ_ηe μ_ξe := by
  rw [lemma2LowerBound_def]
  rcases (isCovariateErrorMoment_iff μ_ηe μ_ξe μ_ζe κ).mp hCov with
    ⟨hκ, _, hη, _, hξ, _, _, _⟩
  positivity

private lemma measureReal_biUnion_finset_le {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (s : Finset ι) (A : ι → Set Ω) :
    μ.real (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, μ.real (A i) :=
  MeasureTheory.measureReal_biUnion_finset_le s A

private lemma measureReal_preimage_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μa : Measure α} {μb : Measure β} {f : α → β} (hf : MeasurePreserving f μa μb)
    {s : Set β} (hs : MeasurableSet s) :
    μa.real (f ⁻¹' s) = μb.real s := by
  simp [measureReal_def, hf.measure_preimage hs.nullMeasurableSet]

private lemma measurePreserving_dyadicCellVec_pi (n : ℕ) (ν : Measure ℝ) [SigmaFinite ν] :
    MeasurePreserving (dyadicCellVec n)
      (Measure.pi fun _ : Fin n × Fin n ↦ ν) (Measure.pi fun _ : Fin (n ^ 2) ↦ ν) := by
  convert measurePreserving_piCongrLeft (fun _ : Fin (n ^ 2) ↦ ν) (dyadicIdxEquiv n)
  ext ζ r; simp [dyadicCellVec_apply, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]

private lemma frobeniusNormSq_add_le {m k : ℕ} (A B : Matrix (Fin m) (Fin k) ℝ) :
    frobeniusNormSq (A + B) ≤ 2 * (frobeniusNormSq A + frobeniusNormSq B) := by
  rw [frobeniusNormSq_def, frobeniusNormSq_def, frobeniusNormSq_def, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ by
    simp only [Matrix.add_apply]; nlinarith [sq_nonneg (A i j - B i j)]

private lemma frobeniusNormSq_sub_le {m k : ℕ} (A B : Matrix (Fin m) (Fin k) ℝ) :
    frobeniusNormSq (A - B) ≤ 2 * (frobeniusNormSq A + frobeniusNormSq B) := by
  rw [frobeniusNormSq_def, frobeniusNormSq_def, frobeniusNormSq_def, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦ by
    simp only [Matrix.sub_apply]; nlinarith [sq_nonneg (A i j + B i j)]

private lemma frobeniusNormSq_proj_diff_mul_le {N r k : ℕ}
    {V₁ V₂ : Matrix (Fin N) (Fin r) ℝ} (hV₁ : V₁ᵀ * V₁ = 1) (hV₂ : V₂ᵀ * V₂ = 1)
    {Q : Matrix (Fin N) (Fin N) ℝ} (hQ_left : Qᵀ * Q = 1) (C : Matrix (Fin N) (Fin k) ℝ) :
    frobeniusNormSq ((V₁ * V₁ᵀ - V₂ * V₂ᵀ * Q) * C) ≤ 4 * frobeniusNormSq C := by
  rw [Matrix.sub_mul, Matrix.mul_assoc (V₂ * V₂ᵀ) Q C]
  have h1 := frobeniusNormSq_proj_mul_le hV₁ C
  have h2 := (frobeniusNormSq_proj_mul_le hV₂ (Q * C)).trans_eq
    (frobeniusNormSq_orth_mul_eq hQ_left C)
  linarith [frobeniusNormSq_sub_le (V₁ * V₁ᵀ * C) (V₂ * V₂ᵀ * (Q * C))]

private lemma frobeniusNormSq_proj_diff_transpose_mul_le {N r k : ℕ}
    {V₁ V₂ : Matrix (Fin N) (Fin r) ℝ} (hV₁ : V₁ᵀ * V₁ = 1) (hV₂ : V₂ᵀ * V₂ = 1)
    {Q : Matrix (Fin N) (Fin N) ℝ} (hQ_right : Q * Qᵀ = 1) (C : Matrix (Fin N) (Fin k) ℝ) :
    frobeniusNormSq ((V₁ * V₁ᵀ - V₂ * V₂ᵀ * Q)ᵀ * C) ≤ 4 * frobeniusNormSq C := by
  have hrew : (V₁ * V₁ᵀ - V₂ * V₂ᵀ * Q)ᵀ * C = V₁ * V₁ᵀ * C - Qᵀ * (V₂ * V₂ᵀ * C) := by
    have ht1 : (V₁ * V₁ᵀ)ᵀ = V₁ * V₁ᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    have ht2 : (V₂ * V₂ᵀ * Q)ᵀ = Qᵀ * (V₂ * V₂ᵀ) := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [Matrix.transpose_sub, ht1, ht2, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [hrew]
  have hQt : (Qᵀ)ᵀ * Qᵀ = 1 := by rw [Matrix.transpose_transpose]; exact hQ_right
  have h1 := frobeniusNormSq_proj_mul_le hV₁ C
  have h2 := (frobeniusNormSq_orth_mul_eq hQt (V₂ * V₂ᵀ * C)).trans_le
    (frobeniusNormSq_proj_mul_le hV₂ C)
  linarith [frobeniusNormSq_sub_le (V₁ * V₁ᵀ * C) (Qᵀ * (V₂ * V₂ᵀ * C))]

private lemma quadForm_randomEffectsVec_eq {n : ℕ}
    (W : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) ℝ) (ω : RandomEffectsSpace n) :
    dotProduct (randomEffectsVec n ω) (W.mulVec (randomEffectsVec n ω)) =
      quadFormVec ((rowClusterMatrix n)ᵀ * W * rowClusterMatrix n) ω.1 +
      quadFormVec ((colClusterMatrix n)ᵀ * W * colClusterMatrix n) ω.2.1 +
      quadFormVec W (dyadicCellVec n ω.2.2) +
      bilinFormVec ((rowClusterMatrix n)ᵀ * (W + Wᵀ) * colClusterMatrix n) ω.1 ω.2.1 +
      bilinFormVec ((rowClusterMatrix n)ᵀ * (W + Wᵀ)) ω.1 (dyadicCellVec n ω.2.2) +
      bilinFormVec ((colClusterMatrix n)ᵀ * (W + Wᵀ)) ω.2.1 (dyadicCellVec n ω.2.2) := by
  let A₁ := rowClusterMatrix n; let A₂ := colClusterMatrix n
  let η := ω.1; let ξ := ω.2.1; let ζ := dyadicCellVec n ω.2.2
  have hsymm : ∀ u v : Fin (n ^ 2) → ℝ,
      dotProduct u (W.mulVec v) + dotProduct v (W.mulVec u) =
        dotProduct u ((W + Wᵀ).mulVec v) := fun u v ↦ by
    have hv : dotProduct v (W.mulVec u) = dotProduct u (Wᵀ.mulVec v) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
    rw [hv, Matrix.add_mulVec, dotProduct_add]
  have hmat1 : ∀ {a : ℕ} (C : Matrix (Fin (n ^ 2)) (Fin a) ℝ)
      (M : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) ℝ) (x : Fin a → ℝ) (y : Fin (n ^ 2) → ℝ),
      dotProduct (C.mulVec x) (M.mulVec y) = dotProduct x ((Cᵀ * M).mulVec y) := fun C M x y ↦ by
    rw [← Matrix.mulVec_mulVec, dotProduct_comm, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, dotProduct_comm]
  have hmat2 : ∀ {a b : ℕ} (C : Matrix (Fin (n ^ 2)) (Fin a) ℝ)
      (D : Matrix (Fin (n ^ 2)) (Fin b) ℝ) (M : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) ℝ)
      (x : Fin a → ℝ) (y : Fin b → ℝ),
      dotProduct (C.mulVec x) (M.mulVec (D.mulVec y)) =
        dotProduct x ((Cᵀ * M * D).mulVec y) := fun C D M x y ↦ by
    rw [hmat1 C M x (D.mulVec y), Matrix.mulVec_mulVec]
  rw [randomEffectsVec_eq_cluster_sum]
  simp only [quadFormVec_eq_dotProduct_mulVec, bilinFormVec_eq_dotProduct_mulVec]
  rw [← hmat2 A₁ A₁ W, ← hmat2 A₂ A₂ W, ← hmat2 A₁ A₂ (W + Wᵀ),
    ← hmat1 A₁ (W + Wᵀ), ← hmat1 A₂ (W + Wᵀ),
    ← hsymm (A₁.mulVec η) (A₂.mulVec ξ), ← hsymm (A₁.mulVec η) ζ, ← hsymm (A₂.mulVec ξ) ζ]
  simp only [A₁, A₂, η, ξ, ζ, Matrix.mulVec_add, dotProduct_add, add_dotProduct]
  ring

private lemma quadFormVec_div_eq_offDiag_add_trace_add_centered {m n : ℕ}
    (M : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ) (σ_sq : ℝ) :
    quadFormVec M u / (n : ℝ) ^ 2 =
      quadFormVec (offDiagMatrix M) u / (n : ℝ) ^ 2 +
      (M.trace / (n : ℝ) ^ 2) * σ_sq +
      ∑ i : Fin m, (M i i / (n : ℝ) ^ 2) * ((u i) ^ 2 - σ_sq) := by
  rw [quadFormVec_eq_offDiagMatrix_add_diag, add_div, Matrix.trace]
  simp only [Matrix.diag_apply, Finset.sum_div, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib]
  have h1 : (∑ i : Fin m, M i i * (u i) ^ 2 / (n : ℝ) ^ 2) =
      ∑ i : Fin m, M i i / (n : ℝ) ^ 2 * (u i) ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ mul_div_right_comm _ _ _
  rw [h1]; ring

private lemma trace_cluster_quad_diff_div_ge {n p : ℕ} (hn : 0 < n)
    (hp : 2 * (p : ℝ) < (n : ℝ)) {A : Matrix (Fin (n ^ 2)) (Fin n) ℝ}
    (hP_idem : IsSymmIdempotent ((1 / (n : ℝ)) • (A * Aᵀ)))
    (hP_tr : ((1 / (n : ℝ)) • (A * Aᵀ)).trace = (n : ℝ))
    {V₁ V₂ : Matrix (Fin (n ^ 2)) (Fin (n ^ 2 - 2 * p)) ℝ}
    (hV₁ : V₁ᵀ * V₁ = 1) (hV₂ : V₂ᵀ * V₂ = 1)
    {Q : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) ℝ} (hQ_right : Q * Qᵀ = 1) :
    -(2 * (p : ℝ) / (n : ℝ)) ≤
      (Aᵀ * (V₁ * V₁ᵀ - V₂ * V₂ᵀ * Q) * A).trace / ((n : ℝ) ^ 2) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have h2p_le : 2 * p ≤ n ^ 2 := by
    have hlt : 2 * p < n := by exact_mod_cast hp
    have hn_sq : n ≤ n ^ 2 := by nlinarith
    omega
  have hr_cast : ((n ^ 2 - 2 * p : ℕ) : ℝ) = (n : ℝ) ^ 2 - 2 * (p : ℝ) := by
    rw [Nat.cast_sub h2p_le, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
  let P_A := (1 / (n : ℝ)) • (A * Aᵀ)
  have hAA : A * Aᵀ = (n : ℝ) • P_A := by
    dsimp [P_A]; rw [smul_smul, mul_one_div_cancel hn_pos.ne', one_smul]
  have hV₁_idem := isSymmIdempotent_mul_transpose_of_transpose_mul_self hV₁
  have hV₂_idem := isSymmIdempotent_mul_transpose_of_transpose_mul_self hV₂
  have hV₁_tr : (V₁ * V₁ᵀ).trace = (n : ℝ) ^ 2 - 2 * (p : ℝ) := by
    rw [Matrix.trace_mul_comm, hV₁, Matrix.trace_one, Fintype.card_fin, hr_cast]
  have hM_tr : (n : ℝ) * ((n : ℝ) - 2 * (p : ℝ)) ≤ (Aᵀ * (V₁ * V₁ᵀ) * A).trace := by
    have hrew : (Aᵀ * (V₁ * V₁ᵀ) * A).trace = (n : ℝ) * (P_A * (V₁ * V₁ᵀ)).trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hAA, Matrix.smul_mul, Matrix.trace_smul,
        smul_eq_mul]
    have hlow := max_zero_trace_add_sub_le_trace_mul hP_idem hV₁_idem
    rw [hP_tr, hV₁_tr, Nat.cast_pow] at hlow
    have hge : (n : ℝ) - 2 * (p : ℝ) ≤ (P_A * (V₁ * V₁ᵀ)).trace :=
      by linarith [le_max_right (0 : ℝ) ((n : ℝ) + ((n : ℝ) ^ 2 - 2 * (p : ℝ)) - (n : ℝ) ^ 2)]
    rw [hrew]; exact mul_le_mul_of_nonneg_left hge hn_pos.le
  have hN_tr : (Aᵀ * (V₂ * V₂ᵀ * Q) * A).trace ≤ (n : ℝ) ^ 2 := by
    have hrew : (Aᵀ * (V₂ * V₂ᵀ * Q) * A).trace = (n : ℝ) * (P_A * (V₂ * V₂ᵀ) * Q).trace := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc A Aᵀ, hAA, Matrix.smul_mul,
        ← Matrix.mul_assoc P_A, Matrix.trace_smul, smul_eq_mul]
    have hupp := (trace_proj_mul_proj_mul_orth_le_min hP_idem hV₂_idem hQ_right).trans
      (min_le_left _ _)
    rw [hP_tr] at hupp
    rw [hrew, sq (n : ℝ)]
    exact mul_le_mul_of_nonneg_left hupp hn_pos.le
  have hdiff : -2 * (p : ℝ) * (n : ℝ) ≤ (Aᵀ * (V₁ * V₁ᵀ - V₂ * V₂ᵀ * Q) * A).trace := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]; nlinarith
  rw [le_div_iff₀ (sq_pos_of_pos hn_pos)]
  have hlhs : -(2 * (p : ℝ) / (n : ℝ)) * (n : ℝ) ^ 2 = -2 * (p : ℝ) * (n : ℝ) := by
    field_simp [hn_pos.ne']
  linarith

private lemma eventually_measureReal_weighted_sq_centered_lt {m : ℕ → ℕ}
    (hm_t : Tendsto (fun n ↦ (m n : ℝ)) atTop atTop)
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hsq : Integrable (fun x : ℝ ↦ x ^ 2) ν)
    (B : ℝ) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (a : Fin (m n) → ℝ), (∀ i : Fin (m n), |a i| ≤ B / (m n : ℝ)) →
      (Measure.pi fun _ : Fin (m n) ↦ ν).real
        {u : Fin (m n) → ℝ | c ≤ |∑ i : Fin (m n), a i * ((u i) ^ 2 - ∫ y : ℝ, y ^ 2 ∂ν)|} ≤
      ε := by
  have htail : Tendsto (fun L : ℝ ↦ (4 * B * ∫ x : ℝ, |tailFun (fun y : ℝ ↦ y ^ 2) L x| ∂ν) / c)
      atTop (𝓝 0) := by
    simpa using ((tendsto_integral_abs_tailFun_zero hsq).const_mul (4 * B)).div_const c
  obtain ⟨L, hL⟩ := (htail.eventually (gt_mem_nhds (half_pos hε))).exists
  have htrunc : Tendsto (fun n : ℕ ↦ (4 * B ^ 2 * L ^ 4) / (c ^ 2 * (m n : ℝ))) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
      (Tendsto.const_mul_atTop (sq_pos_of_pos hc) hm_t)).const_mul (4 * B ^ 2 * L ^ 4)
  filter_upwards [htrunc.eventually (gt_mem_nhds (half_pos hε)),
    hm_t.eventually_gt_atTop 0] with n hn_tr hn_pos a ha
  exact (measureReal_weighted_sq_centered_ge_le (Nat.cast_pos.mp hn_pos) hsq ha L hc).trans
    (by linarith)

private lemma eventually_measureReal_quadFormVec_lt {m : ℕ → ℕ} {C_F : ℝ}
    {ν : Measure ℝ} [IsProbabilityMeasure ν] (hmean : ∫ x : ℝ, x ∂ν = 0)
    (hsq : Integrable (fun x : ℝ ↦ x ^ 2) ν) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (M : Matrix (Fin (m n)) (Fin (m n)) ℝ),
      (∀ i : Fin (m n), M i i = 0) → frobeniusNormSq M ≤ C_F * (n : ℝ) ^ 3 →
      (Measure.pi fun _ : Fin (m n) ↦ ν).real
        {u : Fin (m n) → ℝ | c ≤ |quadFormVec M u / (n : ℝ) ^ 2|} ≤ ε := by
  let σ2 := ∫ x : ℝ, x ^ 2 ∂ν
  have hlim : Tendsto (fun n : ℕ ↦ ((2 * σ2 ^ 2 * C_F) / c ^ 2) * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    have h0 := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
      ((2 * σ2 ^ 2 * C_F) / c ^ 2)
    rwa [mul_zero] at h0
  filter_upwards [hlim.eventually (gt_mem_nhds hε), eventually_ge_atTop (1 : ℕ)]
    with n hn_lim hn1 M hM0 hMF
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcheb := measureReal_abs_quadFormVec_div_ge_le (n := n) (by omega) hmean hsq le_rfl hM0 hc
  have hbound : (2 * σ2 ^ 2 * frobeniusNormSq M) / ((n : ℝ) ^ 4 * c ^ 2) ≤
      ((2 * σ2 ^ 2 * C_F) / c ^ 2) * (n : ℝ)⁻¹ := by
    calc (2 * σ2 ^ 2 * frobeniusNormSq M) / ((n : ℝ) ^ 4 * c ^ 2)
        ≤ (2 * σ2 ^ 2 * (C_F * (n : ℝ) ^ 3)) / ((n : ℝ) ^ 4 * c ^ 2) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hMF (by positivity)) (by positivity)
      _ = ((2 * σ2 ^ 2 * C_F) / c ^ 2) * (n : ℝ)⁻¹ := by
          field_simp [hn0, hc.ne']
  exact hcheb.trans (hbound.trans hn_lim.le)

private lemma eventually_measureReal_bilinFormVec_lt {m k : ℕ → ℕ} {C_F : ℝ}
    {ν₁ ν₂ : Measure ℝ} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hmean₁ : ∫ x : ℝ, x ∂ν₁ = 0) (hsq₁ : Integrable (fun x : ℝ ↦ x ^ 2) ν₁)
    (hmean₂ : ∫ x : ℝ, x ∂ν₂ = 0) (hsq₂ : Integrable (fun x : ℝ ↦ x ^ 2) ν₂)
    {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ (N : Matrix (Fin (m n)) (Fin (k n)) ℝ),
      frobeniusNormSq N ≤ C_F * (n : ℝ) ^ 3 →
      ((Measure.pi fun _ : Fin (m n) ↦ ν₁).prod (Measure.pi fun _ : Fin (k n) ↦ ν₂)).real
        {p : (Fin (m n) → ℝ) × (Fin (k n) → ℝ) | c ≤ |bilinFormVec N p.1 p.2 / (n : ℝ) ^ 2|} ≤
      ε := by
  let σ₁ := ∫ x : ℝ, x ^ 2 ∂ν₁; let σ₂ := ∫ x : ℝ, x ^ 2 ∂ν₂
  have hσ₁_nn : 0 ≤ σ₁ := integral_nonneg fun x ↦ sq_nonneg x
  have hσ₂_nn : 0 ≤ σ₂ := integral_nonneg fun x ↦ sq_nonneg x
  have hlim : Tendsto (fun n : ℕ ↦ ((σ₁ * σ₂ * C_F) / c ^ 2) * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    have h0 := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
      ((σ₁ * σ₂ * C_F) / c ^ 2)
    rwa [mul_zero] at h0
  filter_upwards [hlim.eventually (gt_mem_nhds hε), eventually_ge_atTop (1 : ℕ)]
    with n hn_lim hn1 N hNF
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcheb := measureReal_abs_bilinFormVec_div_ge_le (n := n) (by omega) hmean₁ hsq₁ hmean₂ hsq₂
    le_rfl le_rfl N hc
  have hbound : (σ₁ * σ₂ * frobeniusNormSq N) / ((n : ℝ) ^ 4 * c ^ 2) ≤
      ((σ₁ * σ₂ * C_F) / c ^ 2) * (n : ℝ)⁻¹ := by
    calc (σ₁ * σ₂ * frobeniusNormSq N) / ((n : ℝ) ^ 4 * c ^ 2)
        ≤ (σ₁ * σ₂ * (C_F * (n : ℝ) ^ 3)) / ((n : ℝ) ^ 4 * c ^ 2) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hNF (mul_nonneg hσ₁_nn hσ₂_nn)) (by positivity)
      _ = ((σ₁ * σ₂ * C_F) / c ^ 2) * (n : ℝ)⁻¹ := by
          field_simp [hn0, hc.ne']
  exact hcheb.trans (hbound.trans hn_lim.le)

private lemma diag_diff_bound_cluster {n r : ℕ}
    {V₁ V₂ : Matrix (Fin (n ^ 2)) (Fin r) ℝ} (hV₁ : V₁ᵀ * V₁ = 1) (hV₂ : V₂ᵀ * V₂ = 1)
    {Q : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) ℝ} (hQ_left : Qᵀ * Q = 1)
    {A : Matrix (Fin (n ^ 2)) (Fin n) ℝ} (hA : ∀ i : Fin n, ∑ s : Fin (n ^ 2), (A s i) ^ 2 = n)
    (hn : 0 < n) (i : Fin n) :
    |(Aᵀ * (V₁ * V₁ᵀ - V₂ * V₂ᵀ * Q) * A) i i / (n : ℝ) ^ 2| ≤ 2 / (n : ℝ) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let I : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) ℝ := 1
  have hI : Iᵀ * I = 1 := by simp [I]
  have hrew : (Aᵀ * (V₁ * V₁ᵀ - V₂ * V₂ᵀ * Q) * A) i i =
      (Aᵀ * (V₁ * V₁ᵀ * I) * A) i i - (Aᵀ * (V₂ * V₂ᵀ * Q) * A) i i := by
    simp only [I, Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]
  have h1 := (abs_diag_transpose_mul_proj_mul_orth_mul_le hV₁ hI A i).trans_eq (hA i)
  have h2 := (abs_diag_transpose_mul_proj_mul_orth_mul_le hV₂ hQ_left A i).trans_eq (hA i)
  rw [hrew, abs_div, abs_of_pos (sq_pos_of_pos hn_pos)]
  calc |(Aᵀ * (V₁ * V₁ᵀ * I) * A) i i - (Aᵀ * (V₂ * V₂ᵀ * Q) * A) i i| / (n : ℝ) ^ 2
      ≤ (2 * (n : ℝ)) / (n : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right ((abs_sub _ _).trans (by linarith)) (by positivity)
    _ = 2 / (n : ℝ) := by field_simp [hn_pos.ne']

private lemma diag_diff_bound_cell {n r : ℕ}
    {V₁ V₂ : Matrix (Fin (n ^ 2)) (Fin r) ℝ} (hV₁ : V₁ᵀ * V₁ = 1) (hV₂ : V₂ᵀ * V₂ = 1)
    {Q : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) ℝ} (hQ_left : Qᵀ * Q = 1) (s : Fin (n ^ 2)) :
    |(V₁ * V₁ᵀ - V₂ * V₂ᵀ * Q) s s / (n : ℝ) ^ 2| ≤ 2 / ((n ^ 2 : ℕ) : ℝ) := by
  by_cases hn : n = 0
  · subst hn; exact Fin.elim0 s
  · have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    let I : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) ℝ := 1
    have hI : Iᵀ * I = 1 := by simp [I]
    have hsum1 : ∑ t : Fin (n ^ 2), (I t s) ^ 2 = 1 := by
      have h : ∀ t : Fin (n ^ 2), (I t s) ^ 2 = if t = s then 1 else 0 := fun t ↦ by
        by_cases hts : t = s <;> simp [I, hts]
      simp_rw [h]; simp
    have h1 := abs_diag_transpose_mul_proj_mul_orth_mul_le hV₁ hI I s
    have h2 := abs_diag_transpose_mul_proj_mul_orth_mul_le hV₂ hQ_left I s
    simp only [I, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, hsum1] at h1 h2
    rw [Matrix.sub_apply, abs_div, abs_of_pos (sq_pos_of_pos hn_pos), Nat.cast_pow]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (by linarith)) (by positivity)

private lemma lemma2_expectation_lower_bound {n p : ℕ} {κ m_gap B c₀ : ℝ}
    (hn1 : 1 ≤ n) (hnB : B + 3 ≤ (n : ℝ)) (hκ : 0 < κ) (hm : 0 < m_gap)
    (hp : (max (2 / κ) 2 + m_gap) * (p : ℝ) < (n : ℝ))
    {V₁ V₂ : Matrix (Fin (n ^ 2)) (Fin (n ^ 2 - 2 * p)) ℝ}
    (hV₁ : V₁ᵀ * V₁ = 1) (hV₂ : V₂ᵀ * V₂ = 1)
    {Q : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) ℝ} (hQ_right : Q * Qᵀ = 1)
    {σ_η σ_ξ σ_ζ : ℝ} (hη_pos : 0 < σ_η) (hξ_pos : 0 < σ_ξ)
    (hdom : κ * (σ_η + σ_ξ) ≤ σ_ζ)
    (hVQ_tr : |(V₂ * V₂ᵀ * Q).trace| ≤ B + 2 * (p : ℝ))
    (hc₀_eq : (κ - 2 * κ / (2 + κ * m_gap)) * (σ_ξ + σ_η) = 2 * c₀)
    (hrem : (2 * κ * (n : ℝ)⁻¹ + B * κ * ((n : ℝ) ^ 2)⁻¹) * (σ_ξ + σ_η) < c₀ / 2)
    (hB : 0 ≤ B) :
    let W := V₁ * V₁ᵀ - V₂ * V₂ᵀ * Q
    (3 / 2 : ℝ) * c₀ ≤
      ((rowClusterMatrix n)ᵀ * W * rowClusterMatrix n).trace / (n : ℝ) ^ 2 * σ_η +
      ((colClusterMatrix n)ᵀ * W * colClusterMatrix n).trace / (n : ℝ) ^ 2 * σ_ξ +
      W.trace / (n : ℝ) ^ 2 * σ_ζ := by
  intro W
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn1
  have h2p_lt : 2 * (p : ℝ) < (n : ℝ) := by
    have hle : (2 : ℝ) ≤ max (2 / κ) 2 + m_gap := by linarith [le_max_right (2 / κ) 2]
    exact (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg p)).trans_lt hp
  have h2p_le_sq : 2 * p ≤ n ^ 2 := by
    have hlt : 2 * p < n := by exact_mod_cast h2p_lt
    have hsq : n ≤ n ^ 2 := by nlinarith
    omega
  have htr1 := trace_cluster_quad_diff_div_ge hn1 h2p_lt
    (isSymmIdempotent_rowClusterProj hn1) (trace_rowClusterProj hn1) hV₁ hV₂ hQ_right
  have htr2 := trace_cluster_quad_diff_div_ge hn1 h2p_lt
    (isSymmIdempotent_colClusterProj hn1) (trace_colClusterProj hn1) hV₁ hV₂ hQ_right
  have hV₁_tr : (V₁ * V₁ᵀ).trace = (n : ℝ) ^ 2 - 2 * (p : ℝ) := by
    rw [Matrix.trace_mul_comm, hV₁, Matrix.trace_one, Fintype.card_fin,
      Nat.cast_sub h2p_le_sq, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
  have hW_tr : (n : ℝ) ^ 2 - 4 * (p : ℝ) - B ≤ W.trace := by
    dsimp [W]; rw [Matrix.trace_sub, hV₁_tr]; linarith [le_abs_self (V₂ * V₂ᵀ * Q).trace]
  have h3n_sq : 3 * (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by linarith
    nlinarith
  have hn_ge3 : B + 2 * (p : ℝ) < (n : ℝ) ^ 2 - 2 * (p : ℝ) := by
    linarith [h2p_lt, hnB, h3n_sq]
  have hW_nn : 0 ≤ (n : ℝ) ^ 2 - 4 * (p : ℝ) - B := by linarith
  have hE3 : (κ - (2 * κ * (n : ℝ)⁻¹ + B * κ * ((n : ℝ) ^ 2)⁻¹)) * (σ_ξ + σ_η) ≤
      (W.trace / (n : ℝ) ^ 2) * σ_ζ := by
    have h1 : (((n : ℝ) ^ 2 - 4 * (p : ℝ) - B) / (n : ℝ) ^ 2) * (κ * (σ_η + σ_ξ)) ≤
        (W.trace / (n : ℝ) ^ 2) * σ_ζ :=
      mul_le_mul (div_le_div_of_nonneg_right hW_tr (by positivity)) hdom
        (by positivity) (div_nonneg (hW_nn.trans hW_tr) (by positivity))
    have h2 : (4 * (p : ℝ) + B) / (n : ℝ) ^ 2 ≤ 2 * (n : ℝ)⁻¹ + B * ((n : ℝ) ^ 2)⁻¹ := by
      have h4p : 4 * (p : ℝ) + B ≤ 2 * (n : ℝ) + B := by linarith
      calc (4 * (p : ℝ) + B) / (n : ℝ) ^ 2
          ≤ (2 * (n : ℝ) + B) / (n : ℝ) ^ 2 := div_le_div_of_nonneg_right h4p (by positivity)
        _ = 2 * (n : ℝ)⁻¹ + B * ((n : ℝ) ^ 2)⁻¹ := by field_simp [hn_pos.ne']
    have h3 : ((n : ℝ) ^ 2 - 4 * (p : ℝ) - B) / (n : ℝ) ^ 2 =
        1 - (4 * (p : ℝ) + B) / (n : ℝ) ^ 2 := by field_simp [hn_pos.ne']; ring
    rw [h3] at h1
    have hσ_pos : 0 < σ_ξ + σ_η := add_pos hξ_pos hη_pos
    nlinarith [mul_le_mul_of_nonneg_right h2 (mul_pos hκ hσ_pos).le]
  have h2pn_le : 2 * (p : ℝ) / (n : ℝ) ≤ 2 * κ / (2 + κ * m_gap) := by
    have hp_lt : ((2 + κ * m_gap) / κ) * (p : ℝ) ≤ (n : ℝ) := by
      have h1 : (2 + κ * m_gap) / κ = 2 / κ + m_gap := by field_simp [hκ.ne']
      rw [h1]
      exact (mul_le_mul_of_nonneg_right
        (by linarith [le_max_left (2 / κ) 2]) (Nat.cast_nonneg p)).trans hp.le
    rw [div_le_div_iff₀ hn_pos (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hp_lt (mul_pos (by norm_num : (0 : ℝ) < 2) hκ).le
    have hlhs : 2 * κ * (((2 + κ * m_gap) / κ) * (p : ℝ)) =
        2 * (p : ℝ) * (2 + κ * m_gap) := by field_simp [hκ.ne']
    linarith
  have hE12 : -(2 * κ / (2 + κ * m_gap)) * (σ_ξ + σ_η) ≤
      ((rowClusterMatrix n)ᵀ * W * rowClusterMatrix n).trace / (n : ℝ) ^ 2 * σ_η +
      ((colClusterMatrix n)ᵀ * W * colClusterMatrix n).trace / (n : ℝ) ^ 2 * σ_ξ := by
    have h1 := mul_le_mul_of_nonneg_right htr1 hη_pos.le
    have h2 := mul_le_mul_of_nonneg_right htr2 hξ_pos.le
    have h3 := mul_le_mul_of_nonneg_right (neg_le_neg h2pn_le) (add_pos hξ_pos hη_pos).le
    linarith
  linarith

private lemma lemma2_frobenius_bounds {n r : ℕ} (hn1 : 1 ≤ n)
    {V₁ V₂ : Matrix (Fin (n ^ 2)) (Fin r) ℝ} (hV₁ : V₁ᵀ * V₁ = 1) (hV₂ : V₂ᵀ * V₂ = 1)
    {Q : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) ℝ}
    (hQ_left : Qᵀ * Q = 1) (hQ_right : Q * Qᵀ = 1) :
    let W := V₁ * V₁ᵀ - V₂ * V₂ᵀ * Q
    let A₁ := rowClusterMatrix n
    let A₂ := colClusterMatrix n
    frobeniusNormSq (offDiagMatrix (A₁ᵀ * W * A₁)) ≤ 4 * (n : ℝ) ^ 3 ∧
    frobeniusNormSq (offDiagMatrix (A₂ᵀ * W * A₂)) ≤ 4 * (n : ℝ) ^ 3 ∧
    frobeniusNormSq (offDiagMatrix W) ≤ 4 * (n : ℝ) ^ 3 ∧
    frobeniusNormSq (A₁ᵀ * (W + Wᵀ) * A₂) ≤ 16 * (n : ℝ) ^ 3 ∧
    frobeniusNormSq (A₁ᵀ * (W + Wᵀ)) ≤ 16 * (n : ℝ) ^ 3 ∧
    frobeniusNormSq (A₂ᵀ * (W + Wᵀ)) ≤ 16 * (n : ℝ) ^ 3 := by
  intro W A₁ A₂
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
  have h_one_frob : frobeniusNormSq (1 : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) ℝ) = (n : ℝ) ^ 2 := by
    rw [frobeniusNormSq_eq_trace_transpose_mul, Matrix.transpose_one, Matrix.one_mul,
      Matrix.trace_one, Fintype.card_fin, Nat.cast_pow]
  have hF_M₁ : frobeniusNormSq (offDiagMatrix (A₁ᵀ * W * A₁)) ≤ 4 * (n : ℝ) ^ 3 := by
    calc frobeniusNormSq (offDiagMatrix (A₁ᵀ * W * A₁))
        ≤ frobeniusNormSq (A₁ᵀ * (W * A₁)) := by
          rw [← Matrix.mul_assoc]; exact frobeniusNormSq_offDiagMatrix_le _
      _ ≤ (n : ℝ) * frobeniusNormSq (W * A₁) :=
          frobeniusNormSq_rowClusterMatrix_transpose_mul_le _
      _ ≤ (n : ℝ) * (4 * frobeniusNormSq A₁) :=
          mul_le_mul_of_nonneg_left (frobeniusNormSq_proj_diff_mul_le hV₁ hV₂ hQ_left A₁)
            hn_pos.le
      _ = 4 * (n : ℝ) ^ 3 := by dsimp [A₁]; rw [frobeniusNormSq_rowClusterMatrix]; ring
  have hF_M₂ : frobeniusNormSq (offDiagMatrix (A₂ᵀ * W * A₂)) ≤ 4 * (n : ℝ) ^ 3 := by
    calc frobeniusNormSq (offDiagMatrix (A₂ᵀ * W * A₂))
        ≤ frobeniusNormSq (A₂ᵀ * (W * A₂)) := by
          rw [← Matrix.mul_assoc]; exact frobeniusNormSq_offDiagMatrix_le _
      _ ≤ (n : ℝ) * frobeniusNormSq (W * A₂) :=
          frobeniusNormSq_colClusterMatrix_transpose_mul_le _
      _ ≤ (n : ℝ) * (4 * frobeniusNormSq A₂) :=
          mul_le_mul_of_nonneg_left (frobeniusNormSq_proj_diff_mul_le hV₁ hV₂ hQ_left A₂)
            hn_pos.le
      _ = 4 * (n : ℝ) ^ 3 := by dsimp [A₂]; rw [frobeniusNormSq_colClusterMatrix]; ring
  have hF_W : frobeniusNormSq (offDiagMatrix W) ≤ 4 * (n : ℝ) ^ 3 := by
    have h1 : frobeniusNormSq W ≤ 4 * (n : ℝ) ^ 2 := by
      simpa [Matrix.mul_one, h_one_frob] using
        frobeniusNormSq_proj_diff_mul_le hV₁ hV₂ hQ_left
          (1 : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) ℝ)
    have hsq_le : 4 * (n : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ 3 := by nlinarith
    exact (frobeniusNormSq_offDiagMatrix_le W).trans (h1.trans hsq_le)
  have hF_sum : ∀ {k' : ℕ} (C : Matrix (Fin (n ^ 2)) (Fin k') ℝ),
      frobeniusNormSq ((W + Wᵀ) * C) ≤ 16 * frobeniusNormSq C := fun C ↦ by
    rw [Matrix.add_mul]
    have h1 := frobeniusNormSq_proj_diff_mul_le hV₁ hV₂ hQ_left C
    have h2 := frobeniusNormSq_proj_diff_transpose_mul_le hV₁ hV₂ hQ_right C
    linarith [frobeniusNormSq_add_le (W * C) (Wᵀ * C)]
  have hF_N₁₂ : frobeniusNormSq (A₁ᵀ * (W + Wᵀ) * A₂) ≤ 16 * (n : ℝ) ^ 3 := by
    calc frobeniusNormSq (A₁ᵀ * (W + Wᵀ) * A₂)
        = frobeniusNormSq (A₁ᵀ * ((W + Wᵀ) * A₂)) := by rw [Matrix.mul_assoc]
      _ ≤ (n : ℝ) * frobeniusNormSq ((W + Wᵀ) * A₂) :=
          frobeniusNormSq_rowClusterMatrix_transpose_mul_le _
      _ ≤ (n : ℝ) * (16 * frobeniusNormSq A₂) :=
          mul_le_mul_of_nonneg_left (hF_sum A₂) hn_pos.le
      _ = 16 * (n : ℝ) ^ 3 := by dsimp [A₂]; rw [frobeniusNormSq_colClusterMatrix]; ring
  have hF_N₁₃ : frobeniusNormSq (A₁ᵀ * (W + Wᵀ)) ≤ 16 * (n : ℝ) ^ 3 := by
    calc frobeniusNormSq (A₁ᵀ * (W + Wᵀ))
        ≤ (n : ℝ) * frobeniusNormSq (W + Wᵀ) :=
          frobeniusNormSq_rowClusterMatrix_transpose_mul_le _
      _ = (n : ℝ) * frobeniusNormSq ((W + Wᵀ) * 1) := by rw [Matrix.mul_one]
      _ ≤ (n : ℝ) * (16 * frobeniusNormSq (1 : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) ℝ)) :=
          mul_le_mul_of_nonneg_left (hF_sum 1) hn_pos.le
      _ = 16 * (n : ℝ) ^ 3 := by rw [h_one_frob]; ring
  have hF_N₂₃ : frobeniusNormSq (A₂ᵀ * (W + Wᵀ)) ≤ 16 * (n : ℝ) ^ 3 := by
    calc frobeniusNormSq (A₂ᵀ * (W + Wᵀ))
        ≤ (n : ℝ) * frobeniusNormSq (W + Wᵀ) :=
          frobeniusNormSq_colClusterMatrix_transpose_mul_le _
      _ = (n : ℝ) * frobeniusNormSq ((W + Wᵀ) * 1) := by rw [Matrix.mul_one]
      _ ≤ (n : ℝ) * (16 * frobeniusNormSq (1 : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) ℝ)) :=
          mul_le_mul_of_nonneg_left (hF_sum 1) hn_pos.le
      _ = 16 * (n : ℝ) ^ 3 := by rw [h_one_frob]; ring
  exact ⟨hF_M₁, hF_M₂, hF_W, hF_N₁₂, hF_N₁₃, hF_N₂₃⟩

private lemma measureReal_union9_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {S A₁ A₂ A₃ A₄ A₅ A₆ A₇ A₈ A₉ : Set Ω} {ε₁ : ℝ}
    (hsub : S ⊆ A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ A₅ ∪ A₆ ∪ A₇ ∪ A₈ ∪ A₉)
    (h1 : μ.real A₁ ≤ ε₁) (h2 : μ.real A₂ ≤ ε₁) (h3 : μ.real A₃ ≤ ε₁)
    (h4 : μ.real A₄ ≤ ε₁) (h5 : μ.real A₅ ≤ ε₁) (h6 : μ.real A₆ ≤ ε₁)
    (h7 : μ.real A₇ ≤ ε₁) (h8 : μ.real A₈ ≤ ε₁) (h9 : μ.real A₉ ≤ ε₁) :
    μ.real S ≤ 9 * ε₁ := by
  have hu := (measureReal_mono hsub).trans (measureReal_union_le (μ := μ) _ _)
  have hu1 := measureReal_union_le (μ := μ) (A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ A₅ ∪ A₆ ∪ A₇) A₈
  have hu2 := measureReal_union_le (μ := μ) (A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ A₅ ∪ A₆) A₇
  have hu3 := measureReal_union_le (μ := μ) (A₁ ∪ A₂ ∪ A₃ ∪ A₄ ∪ A₅) A₆
  have hu4 := measureReal_union_le (μ := μ) (A₁ ∪ A₂ ∪ A₃ ∪ A₄) A₅
  have hu5 := measureReal_union_le (μ := μ) (A₁ ∪ A₂ ∪ A₃) A₄
  have hu6 := measureReal_union_le (μ := μ) (A₁ ∪ A₂) A₃
  have hu7 := measureReal_union_le (μ := μ) A₁ A₂
  linarith

private lemma lemma2_single_bound {n r : ℕ} (hn1 : 1 ≤ n)
    {μ_ηe μ_ξe μ_ζe : Measure ℝ} [IsProbabilityMeasure μ_ηe] [IsProbabilityMeasure μ_ξe]
    [IsProbabilityMeasure μ_ζe]
    {c₀ ε₁ : ℝ}
    (V₁ V₂ : Matrix (Fin (n ^ 2)) (Fin r) ℝ) (hV₁ : V₁ᵀ * V₁ = 1) (hV₂ : V₂ᵀ * V₂ = 1)
    (Q : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) ℝ) (hQ_left : Qᵀ * Q = 1) (hQ_right : Q * Qᵀ = 1)
    (hE_low :
      let W := V₁ * V₁ᵀ - V₂ * V₂ᵀ * Q
      (3 / 2 : ℝ) * c₀ ≤
        ((rowClusterMatrix n)ᵀ * W * rowClusterMatrix n).trace / (n : ℝ) ^ 2 *
          (∫ x : ℝ, x ^ 2 ∂μ_ηe) +
        ((colClusterMatrix n)ᵀ * W * colClusterMatrix n).trace / (n : ℝ) ^ 2 *
          (∫ x : ℝ, x ^ 2 ∂μ_ξe) +
        W.trace / (n : ℝ) ^ 2 * (∫ x : ℝ, x ^ 2 ∂μ_ζe))
    (hq_η : ∀ M : Matrix (Fin n) (Fin n) ℝ, (∀ i, M i i = 0) →
      frobeniusNormSq M ≤ 4 * (n : ℝ) ^ 3 →
      (Measure.pi fun _ : Fin n ↦ μ_ηe).real
        {u | c₀ / 18 ≤ |quadFormVec M u / (n : ℝ) ^ 2|} ≤ ε₁)
    (hq_ξ : ∀ M : Matrix (Fin n) (Fin n) ℝ, (∀ i, M i i = 0) →
      frobeniusNormSq M ≤ 4 * (n : ℝ) ^ 3 →
      (Measure.pi fun _ : Fin n ↦ μ_ξe).real
        {u | c₀ / 18 ≤ |quadFormVec M u / (n : ℝ) ^ 2|} ≤ ε₁)
    (hq_ζ : ∀ M : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) ℝ, (∀ i, M i i = 0) →
      frobeniusNormSq M ≤ 4 * (n : ℝ) ^ 3 →
      (Measure.pi fun _ : Fin (n ^ 2) ↦ μ_ζe).real
        {u | c₀ / 18 ≤ |quadFormVec M u / (n : ℝ) ^ 2|} ≤ ε₁)
    (hw_η : ∀ a : Fin n → ℝ, (∀ i, |a i| ≤ 2 / (n : ℝ)) →
      (Measure.pi fun _ : Fin n ↦ μ_ηe).real
        {u | c₀ / 18 ≤ |∑ i : Fin n, a i * ((u i) ^ 2 - ∫ x : ℝ, x ^ 2 ∂μ_ηe)|} ≤ ε₁)
    (hw_ξ : ∀ a : Fin n → ℝ, (∀ i, |a i| ≤ 2 / (n : ℝ)) →
      (Measure.pi fun _ : Fin n ↦ μ_ξe).real
        {u | c₀ / 18 ≤ |∑ i : Fin n, a i * ((u i) ^ 2 - ∫ x : ℝ, x ^ 2 ∂μ_ξe)|} ≤ ε₁)
    (hw_ζ : ∀ a : Fin (n ^ 2) → ℝ, (∀ i, |a i| ≤ 2 / ((n ^ 2 : ℕ) : ℝ)) →
      (Measure.pi fun _ : Fin (n ^ 2) ↦ μ_ζe).real
        {u | c₀ / 18 ≤ |∑ i : Fin (n ^ 2), a i * ((u i) ^ 2 - ∫ x : ℝ, x ^ 2 ∂μ_ζe)|} ≤ ε₁)
    (hb_ηξ : ∀ N : Matrix (Fin n) (Fin n) ℝ, frobeniusNormSq N ≤ 16 * (n : ℝ) ^ 3 →
      ((Measure.pi fun _ : Fin n ↦ μ_ηe).prod (Measure.pi fun _ : Fin n ↦ μ_ξe)).real
        {p | c₀ / 18 ≤ |bilinFormVec N p.1 p.2 / (n : ℝ) ^ 2|} ≤ ε₁)
    (hb_ηζ : ∀ N : Matrix (Fin n) (Fin (n ^ 2)) ℝ, frobeniusNormSq N ≤ 16 * (n : ℝ) ^ 3 →
      ((Measure.pi fun _ : Fin n ↦ μ_ηe).prod (Measure.pi fun _ : Fin (n ^ 2) ↦ μ_ζe)).real
        {p | c₀ / 18 ≤ |bilinFormVec N p.1 p.2 / (n : ℝ) ^ 2|} ≤ ε₁)
    (hb_ξζ : ∀ N : Matrix (Fin n) (Fin (n ^ 2)) ℝ, frobeniusNormSq N ≤ 16 * (n : ℝ) ^ 3 →
      ((Measure.pi fun _ : Fin n ↦ μ_ξe).prod (Measure.pi fun _ : Fin (n ^ 2) ↦ μ_ζe)).real
        {p | c₀ / 18 ≤ |bilinFormVec N p.1 p.2 / (n : ℝ) ^ 2|} ≤ ε₁) :
    (randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).real
      {ω_e | dotProduct (randomEffectsVec n ω_e)
          ((V₁ * V₁ᵀ - V₂ * V₂ᵀ * Q).mulVec (randomEffectsVec n ω_e)) /
          ((n : ℝ) ^ 2) < c₀} ≤ 9 * ε₁ := by
  let δ := c₀ / 18
  let σ_η := ∫ x : ℝ, x ^ 2 ∂μ_ηe
  let σ_ξ := ∫ x : ℝ, x ^ 2 ∂μ_ξe
  let σ_ζ := ∫ x : ℝ, x ^ 2 ∂μ_ζe
  let W := V₁ * V₁ᵀ - V₂ * V₂ᵀ * Q
  let A₁ := rowClusterMatrix n; let A₂ := colClusterMatrix n
  let M₁ := A₁ᵀ * W * A₁; let M₂ := A₂ᵀ * W * A₂
  let N₁₂ := A₁ᵀ * (W + Wᵀ) * A₂
  let N₁₃ := A₁ᵀ * (W + Wᵀ); let N₂₃ := A₂ᵀ * (W + Wᵀ)
  let S₁ := {u : Fin n → ℝ | δ ≤ |quadFormVec (offDiagMatrix M₁) u / (n : ℝ) ^ 2|}
  let S₂ := {u : Fin n → ℝ | δ ≤ |quadFormVec (offDiagMatrix M₂) u / (n : ℝ) ^ 2|}
  let S₃ := {u : Fin (n ^ 2) → ℝ | δ ≤ |quadFormVec (offDiagMatrix W) u / (n : ℝ) ^ 2|}
  let S₄ := {u : Fin n → ℝ | δ ≤ |∑ i : Fin n, (M₁ i i / (n : ℝ) ^ 2) * ((u i) ^ 2 - σ_η)|}
  let S₅ := {u : Fin n → ℝ | δ ≤ |∑ i : Fin n, (M₂ i i / (n : ℝ) ^ 2) * ((u i) ^ 2 - σ_ξ)|}
  let S₆ := {u : Fin (n ^ 2) → ℝ |
    δ ≤ |∑ s : Fin (n ^ 2), (W s s / (n : ℝ) ^ 2) * ((u s) ^ 2 - σ_ζ)|}
  let S₇ := {q : (Fin n → ℝ) × (Fin n → ℝ) | δ ≤ |bilinFormVec N₁₂ q.1 q.2 / (n : ℝ) ^ 2|}
  let S₈ := {q : (Fin n → ℝ) × (Fin (n ^ 2) → ℝ) |
    δ ≤ |bilinFormVec N₁₃ q.1 q.2 / (n : ℝ) ^ 2|}
  let S₉ := {q : (Fin n → ℝ) × (Fin (n ^ 2) → ℝ) |
    δ ≤ |bilinFormVec N₂₃ q.1 q.2 / (n : ℝ) ^ 2|}
  let φ₁ : RandomEffectsSpace n → Fin n → ℝ := Prod.fst
  let φ₂ : RandomEffectsSpace n → Fin n → ℝ := Prod.fst ∘ Prod.snd
  let φ₃ : RandomEffectsSpace n → Fin (n ^ 2) → ℝ := dyadicCellVec n ∘ Prod.snd ∘ Prod.snd
  let φ₇ : RandomEffectsSpace n → (Fin n → ℝ) × (Fin n → ℝ) := Prod.map id Prod.fst
  let φ₈ : RandomEffectsSpace n → (Fin n → ℝ) × (Fin (n ^ 2) → ℝ) :=
    Prod.map id (dyadicCellVec n ∘ Prod.snd)
  let φ₉ : RandomEffectsSpace n → (Fin n → ℝ) × (Fin (n ^ 2) → ℝ) :=
    Prod.map id (dyadicCellVec n) ∘ Prod.snd
  have hsub : {ω_e : RandomEffectsSpace n |
      dotProduct (randomEffectsVec n ω_e) (W.mulVec (randomEffectsVec n ω_e)) / (n : ℝ) ^ 2 <
        c₀} ⊆
      (φ₁ ⁻¹' S₁) ∪ (φ₂ ⁻¹' S₂) ∪ (φ₃ ⁻¹' S₃) ∪ (φ₁ ⁻¹' S₄) ∪ (φ₂ ⁻¹' S₅) ∪ (φ₃ ⁻¹' S₆) ∪
        (φ₇ ⁻¹' S₇) ∪ (φ₈ ⁻¹' S₈) ∪ (φ₉ ⁻¹' S₉) := by
    intro ω_e hω
    change _ < c₀ at hω
    rw [quadForm_randomEffectsVec_eq] at hω
    have hd1 := quadFormVec_div_eq_offDiag_add_trace_add_centered (n := n) M₁ ω_e.1 σ_η
    have hd2 := quadFormVec_div_eq_offDiag_add_trace_add_centered (n := n) M₂ ω_e.2.1 σ_ξ
    have hd3 := quadFormVec_div_eq_offDiag_add_trace_add_centered (n := n) W
      (dyadicCellVec n ω_e.2.2) σ_ζ
    have hdiv_sum : (quadFormVec M₁ ω_e.1 + quadFormVec M₂ ω_e.2.1 +
        quadFormVec W (dyadicCellVec n ω_e.2.2) + bilinFormVec N₁₂ ω_e.1 ω_e.2.1 +
        bilinFormVec N₁₃ ω_e.1 (dyadicCellVec n ω_e.2.2) +
        bilinFormVec N₂₃ ω_e.2.1 (dyadicCellVec n ω_e.2.2)) / (n : ℝ) ^ 2 =
        quadFormVec M₁ ω_e.1 / (n : ℝ) ^ 2 + quadFormVec M₂ ω_e.2.1 / (n : ℝ) ^ 2 +
        quadFormVec W (dyadicCellVec n ω_e.2.2) / (n : ℝ) ^ 2 +
        bilinFormVec N₁₂ ω_e.1 ω_e.2.1 / (n : ℝ) ^ 2 +
        bilinFormVec N₁₃ ω_e.1 (dyadicCellVec n ω_e.2.2) / (n : ℝ) ^ 2 +
        bilinFormVec N₂₃ ω_e.2.1 (dyadicCellVec n ω_e.2.2) / (n : ℝ) ^ 2 := by ring
    rw [hdiv_sum, hd1, hd2, hd3] at hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq, φ₁, φ₂, φ₃, φ₇, φ₈, φ₉,
      S₁, S₂, S₃, S₄, S₅, S₆, S₇, S₈, S₉, Function.comp_apply, not_or, not_le] at hnot
    rcases hnot with ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩
    have hn1' := (abs_lt.mp h1).1; have hn2' := (abs_lt.mp h2).1
    have hn3' := (abs_lt.mp h3).1; have hn4' := (abs_lt.mp h4).1
    have hn5' := (abs_lt.mp h5).1; have hn6' := (abs_lt.mp h6).1
    have hn7' := (abs_lt.mp h7).1; have hn8' := (abs_lt.mp h8).1
    have hn9' := (abs_lt.mp h9).1
    have hE' : (3 / 2 : ℝ) * c₀ ≤
        M₁.trace / (n : ℝ) ^ 2 * σ_η + M₂.trace / (n : ℝ) ^ 2 * σ_ξ +
        W.trace / (n : ℝ) ^ 2 * σ_ζ := hE_low
    dsimp [δ] at hn1' hn2' hn3' hn4' hn5' hn6' hn7' hn8' hn9'
    linarith
  have hmp_cell := measurePreserving_dyadicCellVec_pi n μ_ζe
  have hmp₁ : MeasurePreserving φ₁ (randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe)
      (Measure.pi fun _ : Fin n ↦ μ_ηe) := by
    rw [randomEffectsMeasure_def]; exact measurePreserving_fst
  have hmp₂ : MeasurePreserving φ₂ (randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe)
      (Measure.pi fun _ : Fin n ↦ μ_ξe) := by
    rw [randomEffectsMeasure_def]; exact measurePreserving_fst.comp measurePreserving_snd
  have hmp₃ : MeasurePreserving φ₃ (randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe)
      (Measure.pi fun _ : Fin (n ^ 2) ↦ μ_ζe) := by
    rw [randomEffectsMeasure_def]
    exact hmp_cell.comp (measurePreserving_snd.comp measurePreserving_snd)
  have hmp₇ : MeasurePreserving φ₇ (randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe)
      ((Measure.pi fun _ : Fin n ↦ μ_ηe).prod (Measure.pi fun _ : Fin n ↦ μ_ξe)) := by
    rw [randomEffectsMeasure_def]; exact (MeasurePreserving.id _).prod measurePreserving_fst
  have hmp₈ : MeasurePreserving φ₈ (randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe)
      ((Measure.pi fun _ : Fin n ↦ μ_ηe).prod (Measure.pi fun _ : Fin (n ^ 2) ↦ μ_ζe)) := by
    rw [randomEffectsMeasure_def]
    exact (MeasurePreserving.id _).prod (hmp_cell.comp measurePreserving_snd)
  have hmp₉ : MeasurePreserving φ₉ (randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe)
      ((Measure.pi fun _ : Fin n ↦ μ_ξe).prod (Measure.pi fun _ : Fin (n ^ 2) ↦ μ_ζe)) := by
    rw [randomEffectsMeasure_def]
    exact ((MeasurePreserving.id _).prod hmp_cell).comp measurePreserving_snd
  have hm_q : ∀ {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ),
      MeasurableSet {u : Fin m → ℝ | δ ≤ |quadFormVec M u / (n : ℝ) ^ 2|} := fun M ↦
    measurableSet_le measurable_const ((measurable_quadFormVec M).div_const _).norm
  have hm_w : ∀ {m : ℕ} (a : Fin m → ℝ) (s : ℝ),
      MeasurableSet {u : Fin m → ℝ | δ ≤ |∑ i : Fin m, a i * ((u i) ^ 2 - s)|} := fun a s ↦
    measurableSet_le measurable_const
      (Finset.measurable_sum Finset.univ fun i _ ↦
        measurable_const.mul (((measurable_pi_apply i).pow_const 2).sub measurable_const)).norm
  have hm_b : ∀ {m k : ℕ} (N : Matrix (Fin m) (Fin k) ℝ),
      MeasurableSet {q : (Fin m → ℝ) × (Fin k → ℝ) |
        δ ≤ |bilinFormVec N q.1 q.2 / (n : ℝ) ^ 2|} :=
    fun N ↦ measurableSet_le measurable_const
      ((measurable_bilinFormVec_uncurry N).div_const _).norm
  rcases lemma2_frobenius_bounds hn1 hV₁ hV₂ hQ_left hQ_right with
    ⟨hF_M₁, hF_M₂, hF_W, hF_N₁₂, hF_N₁₃, hF_N₂₃⟩
  refine measureReal_union9_le _ hsub ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [measureReal_preimage_eq hmp₁ (hm_q _)]
    exact hq_η (offDiagMatrix M₁) (offDiagMatrix_diag M₁) hF_M₁
  · rw [measureReal_preimage_eq hmp₂ (hm_q _)]
    exact hq_ξ (offDiagMatrix M₂) (offDiagMatrix_diag M₂) hF_M₂
  · rw [measureReal_preimage_eq hmp₃ (hm_q _)]
    exact hq_ζ (offDiagMatrix W) (offDiagMatrix_diag W) hF_W
  · rw [measureReal_preimage_eq hmp₁ (hm_w _ _)]
    exact hw_η (fun i ↦ M₁ i i / (n : ℝ) ^ 2)
      (diag_diff_bound_cluster hV₁ hV₂ hQ_left (sum_rowClusterMatrix_sq n) hn1)
  · rw [measureReal_preimage_eq hmp₂ (hm_w _ _)]
    exact hw_ξ (fun i ↦ M₂ i i / (n : ℝ) ^ 2)
      (diag_diff_bound_cluster hV₁ hV₂ hQ_left (sum_colClusterMatrix_sq n) hn1)
  · rw [measureReal_preimage_eq hmp₃ (hm_w _ _)]
    exact hw_ζ (fun s ↦ W s s / (n : ℝ) ^ 2) (diag_diff_bound_cell hV₁ hV₂ hQ_left)
  · rw [measureReal_preimage_eq hmp₇ (hm_b _)]; exact hb_ηξ N₁₂ hF_N₁₂
  · rw [measureReal_preimage_eq hmp₈ (hm_b _)]; exact hb_ηζ N₁₃ hF_N₁₃
  · rw [measureReal_preimage_eq hmp₉ (hm_b _)]; exact hb_ξζ N₂₃ hF_N₂₃

/-- Uniform eventual quadratic-gap lower bound: eventually in $n$, uniformly over all $p$ with
$(\max(2 / \kappa, 2) + m_{\mathrm{gap}}) p < n$, all orthonormal $V_k \in
\mathbb{R}^{n^2 \times (n^2 - 2p)}$, and all two-way permutations $(\pi_k, \sigma_k)$ with
$|\mathrm{tr}(P_k)| \le B$, the probability that $(e^\top V_j V_j^\top e \mp e^\top V_k V_k^\top
P_k e) / n^2$ falls below `lemma2LowerBound` for any $j, k \in \mathrm{Fin}\,K$ is at most
$\varepsilon_{\mathrm{prob}}$. -/
theorem eventually_lemma2_low_bound_of_abs_trace_le {K : ℕ} [NeZero K]
    {κ m_gap B : ℝ} (hm : 0 < m_gap) (hB : 0 ≤ B)
    {μ_ηe μ_ξe μ_ζe : Measure ℝ}
    (hηe : IsZeroMeanLaw μ_ηe) (hξe : IsZeroMeanLaw μ_ξe) (hζe : IsZeroMeanLaw μ_ζe)
    (hCov : IsCovariateErrorMoment μ_ηe μ_ξe μ_ζe κ)
    {ε_prob : ℝ} (hε : 0 < ε_prob) :
    ∀ᶠ n : ℕ in atTop, ∀ (p : ℕ), (max (2 / κ) 2 + m_gap) * (p : ℝ) < (n : ℝ) →
      ∀ (V : Fin K → Matrix (Fin (n ^ 2)) (Fin (n ^ 2 - 2 * p)) ℝ),
        (∀ k : Fin K, (V k)ᵀ * V k = 1) →
      ∀ (π σ : Fin K → Equiv.Perm (Fin n)),
        (∀ k : Fin K, |(dyadicPermMat (π k) (σ k)).trace| ≤ B) →
        (randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).real
          {ω_e | ∃ j k : Fin K,
            (dotProduct (randomEffectsVec n ω_e) ((V j * (V j)ᵀ).mulVec (randomEffectsVec n ω_e)) -
              dotProduct (randomEffectsVec n ω_e)
                ((V k * (V k)ᵀ * dyadicPermMat (π k) (σ k)).mulVec (randomEffectsVec n ω_e))) /
                ((n : ℝ) ^ 2) < lemma2LowerBound κ m_gap μ_ηe μ_ξe ∨
            (dotProduct (randomEffectsVec n ω_e) ((V j * (V j)ᵀ).mulVec (randomEffectsVec n ω_e)) +
              dotProduct (randomEffectsVec n ω_e)
                ((V k * (V k)ᵀ * dyadicPermMat (π k) (σ k)).mulVec (randomEffectsVec n ω_e))) /
                ((n : ℝ) ^ 2) < lemma2LowerBound κ m_gap μ_ηe μ_ξe} ≤ ε_prob := by
  rcases (isZeroMeanLaw_iff μ_ηe).mp hηe with ⟨_, _, hηe0⟩
  rcases (isZeroMeanLaw_iff μ_ξe).mp hξe with ⟨_, _, hξe0⟩
  rcases (isZeroMeanLaw_iff μ_ζe).mp hζe with ⟨_, _, hζe0⟩
  rcases (isCovariateErrorMoment_iff μ_ηe μ_ξe μ_ζe κ).mp hCov with
    ⟨hκ, hηe2, hηe_pos, hξe2, hξe_pos, hζe2, _, hdom⟩
  have hK_pos : 0 < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  set c₀ := lemma2LowerBound κ m_gap μ_ηe μ_ξe
  have hc₀ : 0 < c₀ := lemma2LowerBound_pos hm hCov
  set δ := c₀ / 18
  have hδ : 0 < δ := by positivity
  set ε₁ := ε_prob / (18 * (K : ℝ) ^ 2)
  have hε₁ : 0 < ε₁ := by positivity
  set σ_η := ∫ x : ℝ, x ^ 2 ∂μ_ηe
  set σ_ξ := ∫ x : ℝ, x ^ 2 ∂μ_ξe
  set σ_ζ := ∫ x : ℝ, x ^ 2 ∂μ_ζe
  have hc₀_eq : (κ - 2 * κ / (2 + κ * m_gap)) * (σ_ξ + σ_η) = 2 * c₀ := by
    dsimp [c₀]; rw [lemma2LowerBound_def]
    have hd : (2 + κ * m_gap : ℝ) ≠ 0 := by positivity
    field_simp [hd]; ring
  have hrem_lim : Tendsto
      (fun n : ℕ ↦ (2 * κ * (n : ℝ)⁻¹ + B * κ * ((n : ℝ) ^ 2)⁻¹) * (σ_ξ + σ_η)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) atTop (𝓝 0) := by
      simpa [inv_pow] using h1.pow 2
    have h3 := ((h1.const_mul (2 * κ)).add (h2.const_mul (B * κ))).mul_const (σ_ξ + σ_η)
    simpa using h3
  have hn_sq_t : Tendsto (fun n : ℕ ↦ ((n ^ 2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  filter_upwards [
    eventually_ge_atTop (1 : ℕ),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (B + 3),
    hrem_lim.eventually (gt_mem_nhds (half_pos hc₀)),
    eventually_measureReal_quadFormVec_lt (m := id) (C_F := 4) hηe0 hηe2 hδ hε₁,
    eventually_measureReal_quadFormVec_lt (m := id) (C_F := 4) hξe0 hξe2 hδ hε₁,
    eventually_measureReal_quadFormVec_lt (m := fun n ↦ n ^ 2) (C_F := 4) hζe0 hζe2 hδ hε₁,
    eventually_measureReal_weighted_sq_centered_lt (m := id) tendsto_natCast_atTop_atTop
      hηe2 2 hδ hε₁,
    eventually_measureReal_weighted_sq_centered_lt (m := id) tendsto_natCast_atTop_atTop
      hξe2 2 hδ hε₁,
    eventually_measureReal_weighted_sq_centered_lt (m := fun n ↦ n ^ 2) hn_sq_t hζe2 2 hδ hε₁,
    eventually_measureReal_bilinFormVec_lt (m := id) (k := id) (C_F := 16) hηe0 hηe2 hξe0 hξe2
      hδ hε₁,
    eventually_measureReal_bilinFormVec_lt (m := id) (k := fun n ↦ n ^ 2) (C_F := 16)
      hηe0 hηe2 hζe0 hζe2 hδ hε₁,
    eventually_measureReal_bilinFormVec_lt (m := id) (k := fun n ↦ n ^ 2) (C_F := 16)
      hξe0 hξe2 hζe0 hζe2 hδ hε₁]
    with n hn1 hnB hrem hq_η hq_ξ hq_ζ hw_η hw_ξ hw_ζ hb_ηξ hb_ηζ hb_ξζ
      p hp V hV π σ htrP
  have h2p_le_sq : 2 * p ≤ n ^ 2 := by
    have hle : (2 : ℝ) ≤ max (2 / κ) 2 + m_gap := by linarith [le_max_right (2 / κ) 2]
    have h2p_lt : 2 * (p : ℝ) < (n : ℝ) :=
      (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg p)).trans_lt hp
    have hlt : 2 * p < n := by exact_mod_cast h2p_lt
    have hsq : n ≤ n ^ 2 := by nlinarith
    omega
  have hsingle_Q : ∀ (j k : Fin K) (Q : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) ℝ),
      Qᵀ * Q = 1 → Q * Qᵀ = 1 → |(V k * (V k)ᵀ * Q).trace| ≤ B + 2 * (p : ℝ) →
      (randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).real
        {ω_e | dotProduct (randomEffectsVec n ω_e)
            ((V j * (V j)ᵀ - V k * (V k)ᵀ * Q).mulVec (randomEffectsVec n ω_e)) /
            ((n : ℝ) ^ 2) < c₀} ≤ 9 * ε₁ := by
    intro j k Q hQ_left hQ_right hVQ_tr
    have hE_low := lemma2_expectation_lower_bound hn1 hnB hκ hm hp (hV j) (hV k) hQ_right
      hηe_pos hξe_pos hdom hVQ_tr hc₀_eq hrem hB
    exact lemma2_single_bound hn1 (V j) (V k) (hV j) (hV k) Q hQ_left hQ_right
      hE_low hq_η hq_ξ hq_ζ hw_η hw_ξ hw_ζ hb_ηξ hb_ηζ hb_ξζ
  let A_pair : Fin K × Fin K → Set (RandomEffectsSpace n) := fun q ↦
    {ω_e | (dotProduct (randomEffectsVec n ω_e)
        ((V q.1 * (V q.1)ᵀ).mulVec (randomEffectsVec n ω_e)) -
      dotProduct (randomEffectsVec n ω_e)
        ((V q.2 * (V q.2)ᵀ * dyadicPermMat (π q.2) (σ q.2)).mulVec (randomEffectsVec n ω_e))) /
        ((n : ℝ) ^ 2) < c₀} ∪
    {ω_e | (dotProduct (randomEffectsVec n ω_e)
        ((V q.1 * (V q.1)ᵀ).mulVec (randomEffectsVec n ω_e)) +
      dotProduct (randomEffectsVec n ω_e)
        ((V q.2 * (V q.2)ᵀ * dyadicPermMat (π q.2) (σ q.2)).mulVec (randomEffectsVec n ω_e))) /
        ((n : ℝ) ^ 2) < c₀}
  have hcov : {ω_e | ∃ j k : Fin K,
      (dotProduct (randomEffectsVec n ω_e) ((V j * (V j)ᵀ).mulVec (randomEffectsVec n ω_e)) -
        dotProduct (randomEffectsVec n ω_e)
          ((V k * (V k)ᵀ * dyadicPermMat (π k) (σ k)).mulVec (randomEffectsVec n ω_e))) /
          ((n : ℝ) ^ 2) < c₀ ∨
      (dotProduct (randomEffectsVec n ω_e) ((V j * (V j)ᵀ).mulVec (randomEffectsVec n ω_e)) +
        dotProduct (randomEffectsVec n ω_e)
          ((V k * (V k)ᵀ * dyadicPermMat (π k) (σ k)).mulVec (randomEffectsVec n ω_e))) /
          ((n : ℝ) ^ 2) < c₀} ⊆ ⋃ q ∈ (Finset.univ : Finset (Fin K × Fin K)), A_pair q := by
    intro ω_e ⟨j, k, hjk⟩
    exact Set.mem_biUnion (Finset.mem_univ (j, k)) hjk
  have hpair_le : ∀ q : Fin K × Fin K,
      (randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).real (A_pair q) ≤ 18 * ε₁ := fun q ↦ by
    have hP_tr : |(V q.2 * (V q.2)ᵀ * dyadicPermMat (π q.2) (σ q.2)).trace| ≤ B + 2 * (p : ℝ) := by
      have hle := abs_trace_proj_mul_dyadicPermMat_le_add_abs_trace (hV q.2) (π q.2) (σ q.2)
      rw [Nat.cast_sub h2p_le_sq, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat] at hle
      linarith [htrP q.2]
    have h1 := hsingle_Q q.1 q.2 (dyadicPermMat (π q.2) (σ q.2))
      (dyadicPermMat_transpose_mul_self _ _) (dyadicPermMat_mul_transpose_self _ _) hP_tr
    have h2 := hsingle_Q q.1 q.2 (-dyadicPermMat (π q.2) (σ q.2))
      (by rw [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
        dyadicPermMat_transpose_mul_self])
      (by rw [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
        dyadicPermMat_mul_transpose_self])
      (by rw [Matrix.mul_neg, Matrix.trace_neg, abs_neg]; exact hP_tr)
    have hsub_eq : {ω_e : RandomEffectsSpace n | (dotProduct (randomEffectsVec n ω_e)
        ((V q.1 * (V q.1)ᵀ).mulVec (randomEffectsVec n ω_e)) -
      dotProduct (randomEffectsVec n ω_e)
        ((V q.2 * (V q.2)ᵀ * dyadicPermMat (π q.2) (σ q.2)).mulVec
          (randomEffectsVec n ω_e))) / ((n : ℝ) ^ 2) < c₀} =
      {ω_e | dotProduct (randomEffectsVec n ω_e)
        ((V q.1 * (V q.1)ᵀ - V q.2 * (V q.2)ᵀ * dyadicPermMat (π q.2) (σ q.2)).mulVec
          (randomEffectsVec n ω_e)) / ((n : ℝ) ^ 2) < c₀} := by
      ext ω_e; simp [Matrix.sub_mulVec, dotProduct_sub]
    have hadd_eq : {ω_e : RandomEffectsSpace n | (dotProduct (randomEffectsVec n ω_e)
        ((V q.1 * (V q.1)ᵀ).mulVec (randomEffectsVec n ω_e)) +
      dotProduct (randomEffectsVec n ω_e)
        ((V q.2 * (V q.2)ᵀ * dyadicPermMat (π q.2) (σ q.2)).mulVec
          (randomEffectsVec n ω_e))) / ((n : ℝ) ^ 2) < c₀} =
      {ω_e | dotProduct (randomEffectsVec n ω_e)
        ((V q.1 * (V q.1)ᵀ - V q.2 * (V q.2)ᵀ * (-dyadicPermMat (π q.2) (σ q.2))).mulVec
          (randomEffectsVec n ω_e)) / ((n : ℝ) ^ 2) < c₀} := by
      ext ω_e
      rw [Matrix.mul_neg, sub_neg_eq_add]
      simp [Matrix.add_mulVec, dotProduct_add]
    rw [← hsub_eq] at h1; rw [← hadd_eq] at h2
    exact (measureReal_union_le (μ := randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe) _ _).trans
      (by linarith)
  calc (randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).real _
      ≤ ∑ q ∈ (Finset.univ : Finset (Fin K × Fin K)),
          (randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).real (A_pair q) :=
        (measureReal_mono hcov (measure_ne_top _ _)).trans
          (measureReal_biUnion_finset_le _ (Finset.univ : Finset (Fin K × Fin K)) A_pair)
    _ ≤ ∑ _ ∈ (Finset.univ : Finset (Fin K × Fin K)), (18 * ε₁) :=
        Finset.sum_le_sum fun q _ ↦ hpair_le q
    _ = ε_prob := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_mul, ε₁]
        have hK0 : (K : ℝ) ≠ 0 := hK_pos.ne'
        field_simp [hK0]

private lemma measurableSet_lemma2_good {n r K : ℕ}
    (V : Fin K → Matrix (Fin (n ^ 2)) (Fin r) ℝ)
    (P : Fin K → Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) ℝ) (c : ℝ) :
    MeasurableSet {ω_e : RandomEffectsSpace n | ∀ j k : Fin K,
      c ≤ (dotProduct (randomEffectsVec n ω_e)
          ((V j * (V j)ᵀ).mulVec (randomEffectsVec n ω_e)) -
        dotProduct (randomEffectsVec n ω_e)
          ((V k * (V k)ᵀ * P k).mulVec (randomEffectsVec n ω_e))) / ((n : ℝ) ^ 2) ∧
      c ≤ (dotProduct (randomEffectsVec n ω_e)
          ((V j * (V j)ᵀ).mulVec (randomEffectsVec n ω_e)) +
        dotProduct (randomEffectsVec n ω_e)
          ((V k * (V k)ᵀ * P k).mulVec (randomEffectsVec n ω_e))) / ((n : ℝ) ^ 2)} := by
  have hq : ∀ (M : Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) ℝ),
      Measurable fun ω_e : RandomEffectsSpace n ↦
        dotProduct (randomEffectsVec n ω_e) (M.mulVec (randomEffectsVec n ω_e)) := fun M ↦ by
    have heq : (fun ω_e : RandomEffectsSpace n ↦
        dotProduct (randomEffectsVec n ω_e) (M.mulVec (randomEffectsVec n ω_e))) =
        quadFormVec M ∘ randomEffectsVec n :=
      funext fun ω_e ↦ (quadFormVec_eq_dotProduct_mulVec M (randomEffectsVec n ω_e)).symm
    rw [heq]; exact (measurable_quadFormVec M).comp (measurable_randomEffectsVec n)
  have hset : {ω_e : RandomEffectsSpace n | ∀ j k : Fin K,
      c ≤ (dotProduct (randomEffectsVec n ω_e)
          ((V j * (V j)ᵀ).mulVec (randomEffectsVec n ω_e)) -
        dotProduct (randomEffectsVec n ω_e)
          ((V k * (V k)ᵀ * P k).mulVec (randomEffectsVec n ω_e))) / ((n : ℝ) ^ 2) ∧
      c ≤ (dotProduct (randomEffectsVec n ω_e)
          ((V j * (V j)ᵀ).mulVec (randomEffectsVec n ω_e)) +
        dotProduct (randomEffectsVec n ω_e)
          ((V k * (V k)ᵀ * P k).mulVec (randomEffectsVec n ω_e))) / ((n : ℝ) ^ 2)} =
      ⋂ j : Fin K, ⋂ k : Fin K,
        ({ω_e | c ≤ (dotProduct (randomEffectsVec n ω_e)
            ((V j * (V j)ᵀ).mulVec (randomEffectsVec n ω_e)) -
          dotProduct (randomEffectsVec n ω_e)
            ((V k * (V k)ᵀ * P k).mulVec (randomEffectsVec n ω_e))) / ((n : ℝ) ^ 2)} ∩
         {ω_e | c ≤ (dotProduct (randomEffectsVec n ω_e)
            ((V j * (V j)ᵀ).mulVec (randomEffectsVec n ω_e)) +
          dotProduct (randomEffectsVec n ω_e)
            ((V k * (V k)ᵀ * P k).mulVec (randomEffectsVec n ω_e))) / ((n : ℝ) ^ 2)}) := by
    ext ω_e; simp
  rw [hset]
  exact MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun k ↦
    (measurableSet_le measurable_const (((hq _).sub (hq _)).div_const _)).inter
      (measurableSet_le measurable_const (((hq _).add (hq _)).div_const _))

/-- Sequential high-probability quadratic-gap lower bound for zero-trace two-way permutation
matrices ($\mathrm{tr}(P_k) = 0$): as $n \to \infty$, both
$(e^\top V_j V_j^\top e \mp e^\top V_k V_k^\top P_k e) / n^2$ simultaneously exceed
`lemma2LowerBound` for all $j, k \in \mathrm{Fin}\,K$ with probability converging to $1$. -/
theorem lemma2_low_bound {K : ℕ} [NeZero K] {κ m_gap : ℝ} (hm : 0 < m_gap)
    {μ_ηe μ_ξe μ_ζe : Measure ℝ}
    (hηe : IsZeroMeanLaw μ_ηe) (hξe : IsZeroMeanLaw μ_ξe) (hζe : IsZeroMeanLaw μ_ζe)
    (hCov : IsCovariateErrorMoment μ_ηe μ_ξe μ_ζe κ)
    {p : ℕ → ℕ} (hp : ∀ᶠ n : ℕ in atTop, (max (2 / κ) 2 + m_gap) * (p n : ℝ) < (n : ℝ))
    {V : (n : ℕ) → Fin K → Matrix (Fin (n ^ 2)) (Fin (n ^ 2 - 2 * p n)) ℝ}
    (hV : ∀ n : ℕ, ∀ k : Fin K, (V n k)ᵀ * V n k = 1)
    {π σ : (n : ℕ) → Fin K → Equiv.Perm (Fin n)}
    (htr : ∀ᶠ n : ℕ in atTop, ∀ k : Fin K, (dyadicPermMat (π n k) (σ n k)).trace = 0) :
    Tendsto (fun n : ℕ ↦ (randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).real
      {ω_e | ∀ j k : Fin K,
        lemma2LowerBound κ m_gap μ_ηe μ_ξe ≤
          (dotProduct (randomEffectsVec n ω_e)
              ((V n j * (V n j)ᵀ).mulVec (randomEffectsVec n ω_e)) -
            dotProduct (randomEffectsVec n ω_e)
              ((V n k * (V n k)ᵀ * dyadicPermMat (π n k) (σ n k)).mulVec
                (randomEffectsVec n ω_e))) / ((n : ℝ) ^ 2) ∧
        lemma2LowerBound κ m_gap μ_ηe μ_ξe ≤
          (dotProduct (randomEffectsVec n ω_e)
              ((V n j * (V n j)ᵀ).mulVec (randomEffectsVec n ω_e)) +
            dotProduct (randomEffectsVec n ω_e)
              ((V n k * (V n k)ᵀ * dyadicPermMat (π n k) (σ n k)).mulVec
                (randomEffectsVec n ω_e))) / ((n : ℝ) ^ 2)}) atTop (𝓝 1) := by
  have := hηe.isProbabilityMeasure; have := hξe.isProbabilityMeasure
  have := hζe.isProbabilityMeasure
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [hp, htr, eventually_lemma2_low_bound_of_abs_trace_le (K := K) hm le_rfl
    hηe hξe hζe hCov (half_pos hε)] with n hpn htrn hn
  have hbad := hn (p n) hpn (V n) (hV n) (π n) (σ n) (fun k ↦ by simp [htrn k])
  let G := {ω_e : RandomEffectsSpace n | ∀ j k : Fin K,
    lemma2LowerBound κ m_gap μ_ηe μ_ξe ≤
      (dotProduct (randomEffectsVec n ω_e) ((V n j * (V n j)ᵀ).mulVec (randomEffectsVec n ω_e)) -
        dotProduct (randomEffectsVec n ω_e)
          ((V n k * (V n k)ᵀ * dyadicPermMat (π n k) (σ n k)).mulVec (randomEffectsVec n ω_e))) /
        ((n : ℝ) ^ 2) ∧
    lemma2LowerBound κ m_gap μ_ηe μ_ξe ≤
      (dotProduct (randomEffectsVec n ω_e) ((V n j * (V n j)ᵀ).mulVec (randomEffectsVec n ω_e)) +
        dotProduct (randomEffectsVec n ω_e)
          ((V n k * (V n k)ᵀ * dyadicPermMat (π n k) (σ n k)).mulVec (randomEffectsVec n ω_e))) /
        ((n : ℝ) ^ 2)}
  have hG_meas : MeasurableSet G :=
    measurableSet_lemma2_good (V n) (fun k ↦ dyadicPermMat (π n k) (σ n k)) _
  have hGc : Gᶜ = {ω_e | ∃ j k : Fin K,
      (dotProduct (randomEffectsVec n ω_e) ((V n j * (V n j)ᵀ).mulVec (randomEffectsVec n ω_e)) -
        dotProduct (randomEffectsVec n ω_e)
          ((V n k * (V n k)ᵀ * dyadicPermMat (π n k) (σ n k)).mulVec (randomEffectsVec n ω_e))) /
        ((n : ℝ) ^ 2) < lemma2LowerBound κ m_gap μ_ηe μ_ξe ∨
      (dotProduct (randomEffectsVec n ω_e) ((V n j * (V n j)ᵀ).mulVec (randomEffectsVec n ω_e)) +
        dotProduct (randomEffectsVec n ω_e)
          ((V n k * (V n k)ᵀ * dyadicPermMat (π n k) (σ n k)).mulVec (randomEffectsVec n ω_e))) /
        ((n : ℝ) ^ 2) < lemma2LowerBound κ m_gap μ_ηe μ_ξe} := by
    ext ω_e
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, G, not_forall, not_and_or, not_le]
  have h1 := probReal_compl_eq_one_sub (μ := randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe) hG_meas
  rw [hGc] at h1
  change dist ((randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).real G) 1 < ε
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr measureReal_le_one)]
  linarith

/-- Sequential high-probability quadratic-gap lower bound for the cyclic block permutations
`algConstructPerm K`, valid for all $n$ without assuming $(K + 1) \mid n$. -/
theorem lemma2_low_bound_algConstructPerm {K : ℕ} [NeZero K] {κ m_gap : ℝ} (hm : 0 < m_gap)
    {μ_ηe μ_ξe μ_ζe : Measure ℝ}
    (hηe : IsZeroMeanLaw μ_ηe) (hξe : IsZeroMeanLaw μ_ξe) (hζe : IsZeroMeanLaw μ_ζe)
    (hCov : IsCovariateErrorMoment μ_ηe μ_ξe μ_ζe κ)
    {p : ℕ → ℕ} (hp : ∀ᶠ n : ℕ in atTop, (max (2 / κ) 2 + m_gap) * (p n : ℝ) < (n : ℝ))
    {V : (n : ℕ) → Fin K → Matrix (Fin (n ^ 2)) (Fin (n ^ 2 - 2 * p n)) ℝ}
    (hV : ∀ n : ℕ, ∀ k : Fin K, (V n k)ᵀ * V n k = 1)
    (π_row π_col : (n : ℕ) → Equiv.Perm (Fin n)) :
    Tendsto (fun n : ℕ ↦ (randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).real
      {ω_e | ∀ j k : Fin K,
        lemma2LowerBound κ m_gap μ_ηe μ_ξe ≤
          (dotProduct (randomEffectsVec n ω_e)
              ((V n j * (V n j)ᵀ).mulVec (randomEffectsVec n ω_e)) -
            dotProduct (randomEffectsVec n ω_e)
              ((V n k * (V n k)ᵀ * dyadicPermMat (algConstructPerm K (π_row n) k.succ)
                (algConstructPerm K (π_col n) k.succ)).mulVec (randomEffectsVec n ω_e))) /
            ((n : ℝ) ^ 2) ∧
        lemma2LowerBound κ m_gap μ_ηe μ_ξe ≤
          (dotProduct (randomEffectsVec n ω_e)
              ((V n j * (V n j)ᵀ).mulVec (randomEffectsVec n ω_e)) +
            dotProduct (randomEffectsVec n ω_e)
              ((V n k * (V n k)ᵀ * dyadicPermMat (algConstructPerm K (π_row n) k.succ)
                (algConstructPerm K (π_col n) k.succ)).mulVec (randomEffectsVec n ω_e))) /
            ((n : ℝ) ^ 2)}) atTop (𝓝 1) := by
  have := hηe.isProbabilityMeasure; have := hξe.isProbabilityMeasure
  have := hζe.isProbabilityMeasure
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [eventually_lemma2_low_bound_of_abs_trace_le (K := K) (B := (K : ℝ) ^ 2) hm
    (sq_nonneg _) hηe hξe hζe hCov (half_pos hε), hp] with n hn hpn
  have hbad := hn (p n) hpn (V n) (hV n) (fun k ↦ algConstructPerm K (π_row n) k.succ)
    (fun k ↦ algConstructPerm K (π_col n) k.succ)
    (fun k ↦ abs_trace_dyadicPermMat_algConstructPerm_le (π_row n) (π_col n) k)
  let P : Fin K → Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) ℝ :=
    fun k ↦ dyadicPermMat (algConstructPerm K (π_row n) k.succ)
      (algConstructPerm K (π_col n) k.succ)
  let G := {ω_e : RandomEffectsSpace n | ∀ j k : Fin K,
    lemma2LowerBound κ m_gap μ_ηe μ_ξe ≤
      (dotProduct (randomEffectsVec n ω_e) ((V n j * (V n j)ᵀ).mulVec (randomEffectsVec n ω_e)) -
        dotProduct (randomEffectsVec n ω_e)
          ((V n k * (V n k)ᵀ * P k).mulVec (randomEffectsVec n ω_e))) / ((n : ℝ) ^ 2) ∧
    lemma2LowerBound κ m_gap μ_ηe μ_ξe ≤
      (dotProduct (randomEffectsVec n ω_e) ((V n j * (V n j)ᵀ).mulVec (randomEffectsVec n ω_e)) +
        dotProduct (randomEffectsVec n ω_e)
          ((V n k * (V n k)ᵀ * P k).mulVec (randomEffectsVec n ω_e))) / ((n : ℝ) ^ 2)}
  have hG_meas : MeasurableSet G := measurableSet_lemma2_good (V n) P _
  have hGc : Gᶜ = {ω_e | ∃ j k : Fin K,
      (dotProduct (randomEffectsVec n ω_e) ((V n j * (V n j)ᵀ).mulVec (randomEffectsVec n ω_e)) -
        dotProduct (randomEffectsVec n ω_e)
          ((V n k * (V n k)ᵀ * P k).mulVec (randomEffectsVec n ω_e))) / ((n : ℝ) ^ 2) <
        lemma2LowerBound κ m_gap μ_ηe μ_ξe ∨
      (dotProduct (randomEffectsVec n ω_e) ((V n j * (V n j)ᵀ).mulVec (randomEffectsVec n ω_e)) +
        dotProduct (randomEffectsVec n ω_e)
          ((V n k * (V n k)ᵀ * P k).mulVec (randomEffectsVec n ω_e))) / ((n : ℝ) ^ 2) <
        lemma2LowerBound κ m_gap μ_ηe μ_ξe} := by
    ext ω_e
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, G, not_forall, not_and_or, not_le]
  have h1 := probReal_compl_eq_one_sub (μ := randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe) hG_meas
  rw [hGc] at h1
  change dist ((randomEffectsMeasure (n := n) μ_ηe μ_ξe μ_ζe).real G) 1 < ε
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr measureReal_le_one)]
  linarith

end Papers.arxiv_2601_08610

