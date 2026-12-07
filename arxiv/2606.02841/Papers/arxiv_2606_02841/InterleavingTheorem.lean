module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sigurd Gaukstad, Melvin Vaupel, Valdemar
   Kargård Olsen, Erik Hermansen, Benjamin Dunn, "Learning Coherent Representations: A
   Topological Approach to Interpretability", arXiv:2606.02841 (v1),
   https://arxiv.org/abs/2606.02841v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02841.Preliminaries
public import Papers.arxiv_2606_02841.CoherentMatrices

/-!
# Main Vietoris--Rips Interleaving Theorem, Remark 3.13 Analysis, and Witnesses

This module formalizes under standard Lean axioms the main Vietoris--Rips interleaving theorem for
coherent matrices, the complete formal analysis (counterexamples and
sharp repairs) of Remark 3.13 (`main.tex`, lines 328--330), and concrete non-degenerate matrix
witnesses satisfying all joint hypotheses of Theorem 3.12 and Proposition E.1:

1. **Main Vietoris--Rips Interleaving Theorem** (Theorem 3.12): for any
   admissible $\epsilon$-coherent matrix $M \in \mathbb{R}_+^{m \times n}$ whose barycentric maps
   $\phi, \psi$ admit $1$-Lipschitz affine extensions (`IsBarycentricOneLipschitz`, equivalently
   genuine `LipschitzOnWith 1` affine extensions on `rowConvexHull M` and `colConvexHull M`), any
   row and column snapping barycentric maps $\Phi, \Psi$ induce a contiguous and topological
   $\epsilon^{1/2}$-interleaving between $\mathrm{VR}(\mathcal{R}, d_2)$ and
   $\mathrm{VR}(\mathcal{C}, d_2)$.
2. **Remark 3.13 Disproof and Sharp Repairs** (`main.tex`, lines 328--330):
   - *Counterexamples*:
     - For $K > 1$ (`counterexample_remark_kLipschitz_interleaving`): the admissible $2 \times 4$
       matrix `remarkCounterexampleMatrix = ![![1, 1, 0, 0], ![0, 0, 1, 1]]` is $0$-coherent
       ($\epsilon = 0$) and has $\sqrt{2}$-Lipschitz (hence $2$-Lipschitz) affine barycentric
       extensions under $L^1$ normalization, yet its row and column Vietoris--Rips filtrations admit
       no $\delta$-interleaving for any $\delta < 1 - \sqrt{2}/2$ (in particular, not for
       $\delta = K \epsilon^{1/2} = 0$).
     - For $0 \le K < 1$ (`counterexample_remark_kLipschitz_zero_interleaving`): the admissible
       $2 \times 2$ matrix `remarkZeroLipschitzCounterexampleMatrix = ![![1, 1], ![2, 2]]` is
       $(8/9)$-coherent and $0$-Lipschitz under $L^1$ normalization, so $K \epsilon^{1/2} = 0$,
       yet its row and column Vietoris--Rips filtrations admit no $\delta$-interleaving for any
       $\delta < \sqrt{2}/4$ (in particular, not for $\delta = 0$).
   - *Sharp repairs*: for $0 \le K \le 1$, $K$-Lipschitz barycentric maps yield an
     $\epsilon^{1/2}$-interleaving (`coherent_vietorisRips_areInterleaved_of_kLipschitz_le_one`);
     for $K \ge 1$, they yield an affine $(K, \epsilon^{1/2})$-interleaving on non-negative scales
     with scale shift $t \mapsto K t + \epsilon^{1/2}$
     (`coherent_vietorisRips_areAffineInterleaved_of_kLipschitz`).
3. **Concrete Non-Degenerate Matrix Witnesses**:
   - `coherentWitnessMatrix` ($2 \times 2$ strictly positive non-diagonal matrix with
     $\epsilon = 3/2$ and $1$-Lipschitz barycentric maps, yielding a $(3/2)^{1/2}$-interleaving);
   - the $n \times n$ identity matrix $I_n$ ($\epsilon = 0$, yielding a $0$-interleaving);
   - a concrete Proposition E.1 witness using `softmaxNormalizationKernel 2`.

## Main declarations

* `Papers.arxiv_2606_02841.coherentContiguousInterleavingDataOfSnappingMaps`,
  `Papers.arxiv_2606_02841.coherent_vietorisRips_areInterleaved_of_snappingMaps`,
  `Papers.arxiv_2606_02841.coherentContiguousInterleavingData`,
  `Papers.arxiv_2606_02841.coherent_vietorisRips_areInterleaved`,
  `Papers.arxiv_2606_02841.coherent_vietorisRips_areInterleaved_of_affineExt`
* `Papers.arxiv_2606_02841.remarkCounterexampleMatrix`,
  `Papers.arxiv_2606_02841.counterexample_remark_kLipschitz_interleaving`,
  `Papers.arxiv_2606_02841.remarkZeroLipschitzCounterexampleMatrix`,
  `Papers.arxiv_2606_02841.counterexample_remark_kLipschitz_zero_interleaving`,
  `Papers.arxiv_2606_02841.coherent_vietorisRips_areInterleaved_of_kLipschitz_le_one`,
  `Papers.arxiv_2606_02841.coherent_vietorisRips_areAffineInterleaved_of_kLipschitz`
* `Papers.arxiv_2606_02841.coherentWitnessMatrix`,
  `Papers.arxiv_2606_02841.areInterleaved_coherentWitnessMatrix`,
  `Papers.arxiv_2606_02841.areInterleaved_one`,
  `Papers.arxiv_2606_02841.softmax_rowBarycenter_lipschitz_coherentWitnessMatrix`

## Source correspondence

* `main.tex`, Section 3 & Appendix D:
  - Definition 3.8 (lines 279--291) and Theorem 3.12 (lines 320--326, proof lines 1298--1330).
  - Remark 3.13 (lines 328--330): counterexample and sharp $K \le 1$ / $K \ge 1$ repairs.

## Formalization Notes

See `README.md#formalization-notes` for the counterexamples and sharp repairs of Remark 3.13
(`main.tex`, lines 328--330).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_02841

open scoped BigOperators Matrix InnerProductSpace NNReal

attribute [local instance] Classical.propDecidable

variable {m n : ℕ}

/-! ### 1. Main Vietoris--Rips Interleaving Theorem for Coherent Matrices -/

private theorem norm_sub_le_three' {E : Type*} [SeminormedAddCommGroup E] (a b c d : E) :
    ‖a - d‖ ≤ ‖b - a‖ + ‖b - c‖ + ‖c - d‖ := by
  have hsub : a - d = -(b - a) + (b - c) + (c - d) := by abel
  rw [hsub, ← norm_neg (b - a)]
  exact le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)

/-- General $K$-Lipschitz forward metric bound for any row snapping map $\Phi$: if
$\|r_1 - r_2\|_2 \le 2t$ and $K \ge 0$, then
$\|\Phi(r_1) - \Phi(r_2)\|_2 \le 2(K t + \epsilon^{1/2})$. -/
theorem dist_of_isRowSnappingMap_le_of_kLipschitz {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsAdmissibleMatrix M) {σR : NormalizationKernel n} {σC : NormalizationKernel m}
    {ε K : ℝ} (hK : 0 ≤ K) (hcoh : IsEpsCoherent M σR σC ε)
    (hLip : IsBarycentricLipschitz M σR σC K) {Φ : rowFinset M → colFinset M}
    (hΦ : IsRowSnappingMap M σR Φ) {r₁ r₂ : rowFinset M} {t : ℝ} (hd : dist r₁.1 r₂.1 ≤ 2 * t) :
    dist (Φ r₁).1 (Φ r₂).1 ≤ 2 * (K * t + Real.sqrt ε) := by
  let i₁ := rowReprIndex M r₁
  let i₂ := rowReprIndex M r₂
  have hi₁ : rowVec M i₁ = r₁.1 := rowVec_rowReprIndex M r₁
  have hi₂ : rowVec M i₂ = r₂.1 := rowVec_rowReprIndex M r₂
  rw [dist_eq_norm] at hd ⊢; rw [← hi₁, ← hi₂] at hd
  have hlip : ‖rowBarycenter M σR i₁ - rowBarycenter M σR i₂‖ ≤
      K * ‖rowVec M i₁ - rowVec M i₂‖ := by
    have h := hLip.1 (Pi.single i₁ 1) (isProbVec_single i₁) (Pi.single i₂ 1) (isProbVec_single i₂)
    simpa [Pi.single_apply] using h
  have hmul : K * ‖rowVec M i₁ - rowVec M i₂‖ ≤ K * (2 * t) :=
    mul_le_mul_of_nonneg_left hd hK
  linarith [norm_rowBarycenter_sub_snappingMap_le hM hcoh.1 hΦ r₁ hi₁,
    norm_rowBarycenter_sub_snappingMap_le hM hcoh.1 hΦ r₂ hi₂,
    norm_sub_le_three' (Φ r₁).1 (rowBarycenter M σR i₁) (rowBarycenter M σR i₂) (Φ r₂).1]

/-- General $K$-Lipschitz forward metric bound for any column snapping map $\Psi$: if
$\|c_1 - c_2\|_2 \le 2t$ and $K \ge 0$, then
$\|\Psi(c_1) - \Psi(c_2)\|_2 \le 2(K t + \epsilon^{1/2})$. -/
theorem dist_of_isColSnappingMap_le_of_kLipschitz {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsAdmissibleMatrix M) {σR : NormalizationKernel n} {σC : NormalizationKernel m}
    {ε K : ℝ} (hK : 0 ≤ K) (hcoh : IsEpsCoherent M σR σC ε)
    (hLip : IsBarycentricLipschitz M σR σC K) {Ψ : colFinset M → rowFinset M}
    (hΨ : IsColSnappingMap M σC Ψ) {c₁ c₂ : colFinset M} {t : ℝ} (hd : dist c₁.1 c₂.1 ≤ 2 * t) :
    dist (Ψ c₁).1 (Ψ c₂).1 ≤ 2 * (K * t + Real.sqrt ε) := by
  let j₁ := colReprIndex M c₁
  let j₂ := colReprIndex M c₂
  have hj₁ : colVec M j₁ = c₁.1 := colVec_colReprIndex M c₁
  have hj₂ : colVec M j₂ = c₂.1 := colVec_colReprIndex M c₂
  rw [dist_eq_norm] at hd ⊢; rw [← hj₁, ← hj₂] at hd
  have hlip : ‖colBarycenter M σC j₁ - colBarycenter M σC j₂‖ ≤
      K * ‖colVec M j₁ - colVec M j₂‖ := by
    have h := hLip.2 (Pi.single j₁ 1) (isProbVec_single j₁) (Pi.single j₂ 1) (isProbVec_single j₂)
    simpa [Pi.single_apply] using h
  have hmul : K * ‖colVec M j₁ - colVec M j₂‖ ≤ K * (2 * t) :=
    mul_le_mul_of_nonneg_left hd hK
  linarith [norm_colBarycenter_sub_snappingMap_le hM hcoh.1 hΨ c₁ hj₁,
    norm_colBarycenter_sub_snappingMap_le hM hcoh.1 hΨ c₂ hj₂,
    norm_sub_le_three' (Ψ c₁).1 (colBarycenter M σC j₁) (colBarycenter M σC j₂) (Ψ c₂).1]

/-- General $K$-Lipschitz round-trip metric bound on rows: if $\|r_1 - r_2\|_2 \le 2t$ and
$K \ge 0$, then $\|r_1 - \Psi(\Phi(r_2))\|_2 \le 2t + (2 + K)\epsilon^{1/2}$. -/
theorem dist_roundtrip_of_isSnappingMap_row_le_of_kLipschitz {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsAdmissibleMatrix M) {σR : NormalizationKernel n} {σC : NormalizationKernel m}
    {ε K : ℝ} (hK : 0 ≤ K) (hcoh : IsEpsCoherent M σR σC ε)
    (hLip : IsBarycentricLipschitz M σR σC K) {Φ : rowFinset M → colFinset M}
    (hΦ : IsRowSnappingMap M σR Φ) {Ψ : colFinset M → rowFinset M} (hΨ : IsColSnappingMap M σC Ψ)
    {r₁ r₂ : rowFinset M} {t : ℝ} (hd : dist r₁.1 r₂.1 ≤ 2 * t) :
    dist r₁.1 (Ψ (Φ r₂)).1 ≤ 2 * t + (2 + K) * Real.sqrt ε := by
  let i₂ := rowReprIndex M r₂
  let j₂ := colReprIndex M (Φ r₂)
  have hi₂ : rowVec M i₂ = r₂.1 := rowVec_rowReprIndex M r₂
  have hj₂ : colVec M j₂ = (Φ r₂).1 := colVec_colReprIndex M (Φ r₂)
  have hcov := norm_rowVec_sub_rowRoundtrip_le hM hcoh.2 i₂
  have hlip : ‖rowRoundtrip M σR σC i₂ - colBarycenter M σC j₂‖ ≤
      K * ‖rowBarycenter M σR i₂ - colVec M j₂‖ := by
    have h := hLip.2 (rowWeightMatrix M σR i₂) (rowWeightMatrix_isProbVec hM σR i₂)
      (Pi.single j₂ 1) (isProbVec_single j₂)
    simpa [rowRoundtrip_def, rowBarycenter_def, psiLinearExt_def, Pi.single_apply] using h
  rw [hj₂] at hlip
  have hsnapR := norm_rowBarycenter_sub_snappingMap_le hM hcoh.1 hΦ r₂ hi₂
  have hsnapC := norm_colBarycenter_sub_snappingMap_le hM hcoh.1 hΨ (Φ r₂) hj₂
  have hmul : K * ‖rowBarycenter M σR i₂ - (Φ r₂).1‖ ≤ K * Real.sqrt ε :=
    mul_le_mul_of_nonneg_left hsnapR hK
  have hsub : r₂.1 - (Ψ (Φ r₂)).1 =
      (rowVec M i₂ - rowRoundtrip M σR σC i₂) +
        (rowRoundtrip M σR σC i₂ - colBarycenter M σC j₂) +
        (colBarycenter M σC j₂ - (Ψ (Φ r₂)).1) := by rw [hi₂]; abel
  have hrt : dist r₂.1 (Ψ (Φ r₂)).1 ≤ (2 + K) * Real.sqrt ε := by
    rw [dist_eq_norm, hsub]
    have htri :
        ‖(rowVec M i₂ - rowRoundtrip M σR σC i₂) +
          (rowRoundtrip M σR σC i₂ - colBarycenter M σC j₂) +
          (colBarycenter M σC j₂ - (Ψ (Φ r₂)).1)‖ ≤
        ‖rowVec M i₂ - rowRoundtrip M σR σC i₂‖ +
          ‖rowRoundtrip M σR σC i₂ - colBarycenter M σC j₂‖ +
          ‖colBarycenter M σC j₂ - (Ψ (Φ r₂)).1‖ :=
      le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)
    linarith
  have htri2 := dist_triangle r₁.1 r₂.1 (Ψ (Φ r₂)).1
  linarith

/-- General $K$-Lipschitz round-trip metric bound on columns: if $\|c_1 - c_2\|_2 \le 2t$ and
$K \ge 0$, then $\|c_1 - \Phi(\Psi(c_2))\|_2 \le 2t + (2 + K)\epsilon^{1/2}$. -/
theorem dist_roundtrip_of_isSnappingMap_col_le_of_kLipschitz {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsAdmissibleMatrix M) {σR : NormalizationKernel n} {σC : NormalizationKernel m}
    {ε K : ℝ} (hK : 0 ≤ K) (hcoh : IsEpsCoherent M σR σC ε)
    (hLip : IsBarycentricLipschitz M σR σC K) {Φ : rowFinset M → colFinset M}
    (hΦ : IsRowSnappingMap M σR Φ) {Ψ : colFinset M → rowFinset M} (hΨ : IsColSnappingMap M σC Ψ)
    {c₁ c₂ : colFinset M} {t : ℝ} (hd : dist c₁.1 c₂.1 ≤ 2 * t) :
    dist c₁.1 (Φ (Ψ c₂)).1 ≤ 2 * t + (2 + K) * Real.sqrt ε := by
  let j₂ := colReprIndex M c₂
  let i₂ := rowReprIndex M (Ψ c₂)
  have hj₂ : colVec M j₂ = c₂.1 := colVec_colReprIndex M c₂
  have hi₂ : rowVec M i₂ = (Ψ c₂).1 := rowVec_rowReprIndex M (Ψ c₂)
  have hcov := norm_colVec_sub_colRoundtrip_le hM hcoh.2 j₂
  have hlip : ‖colRoundtrip M σR σC j₂ - rowBarycenter M σR i₂‖ ≤
      K * ‖colBarycenter M σC j₂ - rowVec M i₂‖ := by
    have h := hLip.1 (colWeightMatrix M σC j₂) (colWeightMatrix_isProbVec hM σC j₂)
      (Pi.single i₂ 1) (isProbVec_single i₂)
    simpa [colRoundtrip_def, colBarycenter_def, phiLinearExt_def, Pi.single_apply] using h
  rw [hi₂] at hlip
  have hsnapC := norm_colBarycenter_sub_snappingMap_le hM hcoh.1 hΨ c₂ hj₂
  have hsnapR := norm_rowBarycenter_sub_snappingMap_le hM hcoh.1 hΦ (Ψ c₂) hi₂
  have hmul : K * ‖colBarycenter M σC j₂ - (Ψ c₂).1‖ ≤ K * Real.sqrt ε :=
    mul_le_mul_of_nonneg_left hsnapC hK
  have hsub : c₂.1 - (Φ (Ψ c₂)).1 =
      (colVec M j₂ - colRoundtrip M σR σC j₂) +
        (colRoundtrip M σR σC j₂ - rowBarycenter M σR i₂) +
        (rowBarycenter M σR i₂ - (Φ (Ψ c₂)).1) := by rw [hj₂]; abel
  have hrt : dist c₂.1 (Φ (Ψ c₂)).1 ≤ (2 + K) * Real.sqrt ε := by
    rw [dist_eq_norm, hsub]
    have htri :
        ‖(colVec M j₂ - colRoundtrip M σR σC j₂) +
          (colRoundtrip M σR σC j₂ - rowBarycenter M σR i₂) +
          (rowBarycenter M σR i₂ - (Φ (Ψ c₂)).1)‖ ≤
        ‖colVec M j₂ - colRoundtrip M σR σC j₂‖ +
          ‖colRoundtrip M σR σC j₂ - rowBarycenter M σR i₂‖ +
          ‖rowBarycenter M σR i₂ - (Φ (Ψ c₂)).1‖ :=
      le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)
    linarith
  have htri2 := dist_triangle c₁.1 c₂.1 (Φ (Ψ c₂)).1
  linarith

/-- First metric interleaving inequality for an arbitrary row snapping barycentric map $\Phi$:
if $\|r_1 - r_2\|_2 \le 2t$, then $\|\Phi(r_1) - \Phi(r_2)\|_2 \le 2t + 2\epsilon^{1/2}$. -/
theorem dist_of_isRowSnappingMap_le {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsAdmissibleMatrix M) {σR : NormalizationKernel n} {σC : NormalizationKernel m}
    {ε : ℝ} (hcoh : IsEpsCoherent M σR σC ε) (hLip : IsBarycentricOneLipschitz M σR σC)
    {Φ : rowFinset M → colFinset M} (hΦ : IsRowSnappingMap M σR Φ)
    {r₁ r₂ : rowFinset M} {t : ℝ} (hd : dist r₁.1 r₂.1 ≤ 2 * t) :
    dist (Φ r₁).1 (Φ r₂).1 ≤ 2 * t + 2 * Real.sqrt ε := by
  have h := dist_of_isRowSnappingMap_le_of_kLipschitz hM (by norm_num) hcoh hLip hΦ hd
  linarith

/-- Second metric interleaving inequality for an arbitrary column snapping barycentric map $\Psi$:
if $\|c_1 - c_2\|_2 \le 2t$, then $\|\Psi(c_1) - \Psi(c_2)\|_2 \le 2t + 2\epsilon^{1/2}$. -/
theorem dist_of_isColSnappingMap_le {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsAdmissibleMatrix M) {σR : NormalizationKernel n} {σC : NormalizationKernel m}
    {ε : ℝ} (hcoh : IsEpsCoherent M σR σC ε) (hLip : IsBarycentricOneLipschitz M σR σC)
    {Ψ : colFinset M → rowFinset M} (hΨ : IsColSnappingMap M σC Ψ)
    {c₁ c₂ : colFinset M} {t : ℝ} (hd : dist c₁.1 c₂.1 ≤ 2 * t) :
    dist (Ψ c₁).1 (Ψ c₂).1 ≤ 2 * t + 2 * Real.sqrt ε := by
  have h := dist_of_isColSnappingMap_le_of_kLipschitz hM (by norm_num) hcoh hLip hΨ hd
  linarith

/-- Third metric interleaving inequality for arbitrary row and column snapping barycentric maps
$\Phi$ and $\Psi$: if $\|r_1 - r_2\|_2 \le 2t$, then
$\|r_1 - \Psi(\Phi(r_2))\|_2 \le 2t + 4\epsilon^{1/2}$. -/
theorem dist_roundtrip_of_isSnappingMap_row_le {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsAdmissibleMatrix M) {σR : NormalizationKernel n} {σC : NormalizationKernel m}
    {ε : ℝ} (hcoh : IsEpsCoherent M σR σC ε) (hLip : IsBarycentricOneLipschitz M σR σC)
    {Φ : rowFinset M → colFinset M} (hΦ : IsRowSnappingMap M σR Φ)
    {Ψ : colFinset M → rowFinset M} (hΨ : IsColSnappingMap M σC Ψ)
    {r₁ r₂ : rowFinset M} {t : ℝ} (hd : dist r₁.1 r₂.1 ≤ 2 * t) :
    dist r₁.1 (Ψ (Φ r₂)).1 ≤ 2 * t + 4 * Real.sqrt ε := by
  have h := dist_roundtrip_of_isSnappingMap_row_le_of_kLipschitz hM (by norm_num) hcoh hLip hΦ hΨ hd
  linarith [Real.sqrt_nonneg ε]

/-- Fourth metric interleaving inequality for arbitrary row and column snapping barycentric maps
$\Phi$ and $\Psi$: if $\|c_1 - c_2\|_2 \le 2t$, then
$\|c_1 - \Phi(\Psi(c_2))\|_2 \le 2t + 4\epsilon^{1/2}$. -/
theorem dist_roundtrip_of_isSnappingMap_col_le {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsAdmissibleMatrix M) {σR : NormalizationKernel n} {σC : NormalizationKernel m}
    {ε : ℝ} (hcoh : IsEpsCoherent M σR σC ε) (hLip : IsBarycentricOneLipschitz M σR σC)
    {Φ : rowFinset M → colFinset M} (hΦ : IsRowSnappingMap M σR Φ)
    {Ψ : colFinset M → rowFinset M} (hΨ : IsColSnappingMap M σC Ψ)
    {c₁ c₂ : colFinset M} {t : ℝ} (hd : dist c₁.1 c₂.1 ≤ 2 * t) :
    dist c₁.1 (Φ (Ψ c₂)).1 ≤ 2 * t + 4 * Real.sqrt ε := by
  have h := dist_roundtrip_of_isSnappingMap_col_le_of_kLipschitz hM (by norm_num) hcoh hLip hΦ hΨ hd
  linarith [Real.sqrt_nonneg ε]

/-- Contiguous $\epsilon^{1/2}$-interleaving between the row and column Vietoris--Rips filtrations
$\mathrm{VR}(\mathcal{R}, d_2)$ and $\mathrm{VR}(\mathcal{C}, d_2)$ induced by any row and column
snapping barycentric maps $\Phi$ and $\Psi$ on an $\epsilon$-coherent matrix $M$ with
$1$-Lipschitz barycentric maps. -/
def coherentContiguousInterleavingDataOfSnappingMaps {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsAdmissibleMatrix M) {σR : NormalizationKernel n} {σC : NormalizationKernel m}
    {ε : ℝ} (hcoh : IsEpsCoherent M σR σC ε) (hLip : IsBarycentricOneLipschitz M σR σC)
    {Φ : rowFinset M → colFinset M} (hΦ : IsRowSnappingMap M σR Φ)
    {Ψ : colFinset M → rowFinset M} (hΨ : IsColSnappingMap M σC Ψ) :
    ContiguousInterleavingData
      (finsetVietorisRipsFiltration (rowFinset M))
      (finsetVietorisRipsFiltration (colFinset M))
      (Real.sqrt ε) :=
  finsetMetricContiguousInterleavingData (rowFinset M) (colFinset M) (Real.sqrt_nonneg ε) Φ Ψ
    (fun _ _ _ hd ↦ dist_of_isRowSnappingMap_le hM hcoh hLip hΦ hd)
    (fun _ _ _ hd ↦ dist_of_isColSnappingMap_le hM hcoh hLip hΨ hd)
    (fun _ _ _ hd ↦ dist_roundtrip_of_isSnappingMap_row_le hM hcoh hLip hΦ hΨ hd)
    (fun _ _ _ hd ↦ dist_roundtrip_of_isSnappingMap_col_le hM hcoh hLip hΦ hΨ hd)

/-- Theorem 3.12 for arbitrary snapping barycentric maps $\Phi, \Psi$.
-/
theorem coherent_vietorisRips_areInterleaved_of_snappingMaps {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsAdmissibleMatrix M) {σR : NormalizationKernel n} {σC : NormalizationKernel m}
    {ε : ℝ} (hcoh : IsEpsCoherent M σR σC ε) (hLip : IsBarycentricOneLipschitz M σR σC)
    {Φ : rowFinset M → colFinset M} (hΦ : IsRowSnappingMap M σR Φ)
    {Ψ : colFinset M → rowFinset M} (hΨ : IsColSnappingMap M σC Ψ) :
    AreInterleaved
      (finsetVietorisRipsFiltration (rowFinset M))
      (finsetVietorisRipsFiltration (colFinset M))
      (Real.sqrt ε) :=
  (coherentContiguousInterleavingDataOfSnappingMaps hM hcoh hLip hΦ hΨ).areInterleaved

/-- Contiguous $\epsilon^{1/2}$-interleaving between $\mathrm{VR}(\mathcal{R}, d_2)$ and
$\mathrm{VR}(\mathcal{C}, d_2)$ induced by the canonical snapping barycentric maps
`rowSnappingMap M σR` and `colSnappingMap M σC`. -/
def coherentContiguousInterleavingData [NeZero m] [NeZero n] {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsAdmissibleMatrix M) {σR : NormalizationKernel n} {σC : NormalizationKernel m}
    {ε : ℝ} (hcoh : IsEpsCoherent M σR σC ε) (hLip : IsBarycentricOneLipschitz M σR σC) :
    ContiguousInterleavingData
      (finsetVietorisRipsFiltration (rowFinset M))
      (finsetVietorisRipsFiltration (colFinset M))
      (Real.sqrt ε) :=
  coherentContiguousInterleavingDataOfSnappingMaps hM hcoh hLip
    (isRowSnappingMap_rowSnappingMap M σR) (isColSnappingMap_colSnappingMap M σC)

/-- Theorem 3.12: if $M \in \mathbb{R}_+^{m \times n}$ is admissible
and $\epsilon$-coherent and its barycentric maps $\phi, \psi$ are $1$-Lipschitz, then the snapping
barycentric maps induce an $\epsilon^{1/2}$-interleaving between $\mathrm{VR}(\mathcal{R}, d_2)$
and $\mathrm{VR}(\mathcal{C}, d_2)$. -/
theorem coherent_vietorisRips_areInterleaved [NeZero m] [NeZero n] {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsAdmissibleMatrix M) {σR : NormalizationKernel n} {σC : NormalizationKernel m}
    {ε : ℝ} (hcoh : IsEpsCoherent M σR σC ε) (hLip : IsBarycentricOneLipschitz M σR σC) :
    AreInterleaved
      (finsetVietorisRipsFiltration (rowFinset M))
      (finsetVietorisRipsFiltration (colFinset M))
      (Real.sqrt ε) :=
  (coherentContiguousInterleavingData hM hcoh hLip).areInterleaved

/-- Theorem 3.12 stated directly in terms of genuine $1$-Lipschitz
affine extensions $\phi : \mathrm{conv}(\mathcal{R}) \to \mathrm{conv}(\mathcal{C})$ and
$\psi : \mathrm{conv}(\mathcal{C}) \to \mathrm{conv}(\mathcal{R})$ (`LipschitzOnWith 1`). -/
theorem coherent_vietorisRips_areInterleaved_of_affineExt [NeZero m] [NeZero n]
    {M : Matrix (Fin m) (Fin n) ℝ} (hM : IsAdmissibleMatrix M)
    {σR : NormalizationKernel n} {σC : NormalizationKernel m} {ε : ℝ}
    (hcoh : IsEpsCoherent M σR σC ε)
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hφ : IsAffineRowBarycenterExt M σR φ) (hφ_lip : LipschitzOnWith 1 φ (rowConvexHull M))
    {ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hψ : IsAffineColBarycenterExt M σC ψ) (hψ_lip : LipschitzOnWith 1 ψ (colConvexHull M)) :
    AreInterleaved
      (finsetVietorisRipsFiltration (rowFinset M))
      (finsetVietorisRipsFiltration (colFinset M))
      (Real.sqrt ε) := by
  have hLip : IsBarycentricOneLipschitz M σR σC := by
    rw [isBarycentricOneLipschitz_def]
    simpa using (isBarycentricLipschitz_iff_exists_affine_lipschitzOn (M := M) (σR := σR)
      (σC := σC) (1 : ℝ≥0)).mpr ⟨⟨φ, hφ, hφ_lip⟩, ⟨ψ, hψ, hψ_lip⟩⟩
  exact coherent_vietorisRips_areInterleaved hM hcoh hLip

/-! ### 2. Remark 3.13: Counterexample to Additive Interleaving and Sharp Repairs -/

/-- Counterexample matrix $M = \begin{pmatrix} 1 & 1 & 0 & 0 \\ 0 & 0 & 1 & 1 \end{pmatrix}$ for
Remark 3.13 (`main.tex`, lines 328--330): admissible, $0$-coherent ($\epsilon = 0$), and
$\sqrt{2}$-Lipschitz under $L^1$ normalization, yet its row and column Vietoris--Rips filtrations
are not $\delta$-interleaved for any $\delta < 1 - \sqrt{2}/2$ (in particular not for
$\delta = K \epsilon^{1/2} = 0$). -/
def remarkCounterexampleMatrix : Matrix (Fin 2) (Fin 4) ℝ :=
  ![![1, 1, 0, 0], ![0, 0, 1, 1]]

/-- `remarkCounterexampleMatrix` satisfies all standing admissibility assumptions. -/
theorem isAdmissibleMatrix_remarkCounterexampleMatrix :
    IsAdmissibleMatrix remarkCounterexampleMatrix := by
  refine ⟨fun i j ↦ ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [remarkCounterexampleMatrix]
  · rw [hasNoZeroRows_iff]
    intro i; fin_cases i
    · exact ⟨0, by norm_num [remarkCounterexampleMatrix]⟩
    · exact ⟨2, by norm_num [remarkCounterexampleMatrix]⟩
  · rw [hasNoZeroCols_iff]
    intro j; fin_cases j
    · exact ⟨0, by norm_num [remarkCounterexampleMatrix]⟩
    · exact ⟨0, by norm_num [remarkCounterexampleMatrix]⟩
    · exact ⟨1, by norm_num [remarkCounterexampleMatrix]⟩
    · exact ⟨1, by norm_num [remarkCounterexampleMatrix]⟩

private theorem rowWeight_remarkCounterexample (i : Fin 2) (j : Fin 4) :
    rowWeightMatrix remarkCounterexampleMatrix (l1NormalizationKernel 4) i j =
      if i = 0 then (if j = 0 ∨ j = 1 then 1 / 2 else 0)
      else (if j = 2 ∨ j = 3 then 1 / 2 else 0) := by
  rw [rowWeightMatrix_apply, l1NormalizationKernel_apply, Fin.sum_univ_four]
  simp only [rowVec_apply]
  fin_cases i <;> fin_cases j <;> norm_num [remarkCounterexampleMatrix]

private theorem colWeight_remarkCounterexample (j : Fin 4) (i : Fin 2) :
    colWeightMatrix remarkCounterexampleMatrix (l1NormalizationKernel 2) j i =
      if j = 0 ∨ j = 1 then (if i = 0 then 1 else 0)
      else (if i = 1 then 1 else 0) := by
  rw [colWeightMatrix_apply, l1NormalizationKernel_apply, Fin.sum_univ_two]
  simp only [colVec_apply]
  fin_cases j <;> fin_cases i <;> norm_num [remarkCounterexampleMatrix]

private theorem rowBarycenter_remarkCounterexample (i : Fin 2) :
    rowBarycenter remarkCounterexampleMatrix (l1NormalizationKernel 4) i =
      if i = 0 then colVec remarkCounterexampleMatrix 0
      else colVec remarkCounterexampleMatrix 2 := by
  ext k
  split_ifs with hi
  · subst hi
    change rowBarycenter remarkCounterexampleMatrix (l1NormalizationKernel 4) 0 k =
      colVec remarkCounterexampleMatrix 0 k
    rw [rowBarycenter_apply, colVec_apply, Matrix.mul_apply, Fin.sum_univ_four]
    simp only [rowWeight_remarkCounterexample, Matrix.transpose_apply]
    fin_cases k <;> norm_num [remarkCounterexampleMatrix]
  · have hi1 : i = 1 := by fin_cases i <;> simp_all
    subst hi1
    change rowBarycenter remarkCounterexampleMatrix (l1NormalizationKernel 4) 1 k =
      colVec remarkCounterexampleMatrix 2 k
    rw [rowBarycenter_apply, colVec_apply, Matrix.mul_apply, Fin.sum_univ_four]
    simp only [rowWeight_remarkCounterexample, Matrix.transpose_apply]
    fin_cases k <;> norm_num [remarkCounterexampleMatrix]

private theorem colBarycenter_remarkCounterexample (j : Fin 4) :
    colBarycenter remarkCounterexampleMatrix (l1NormalizationKernel 2) j =
      if j = 0 ∨ j = 1 then rowVec remarkCounterexampleMatrix 0
      else rowVec remarkCounterexampleMatrix 1 := by
  ext k
  fin_cases j
  · change colBarycenter remarkCounterexampleMatrix (l1NormalizationKernel 2) 0 k =
      rowVec remarkCounterexampleMatrix 0 k
    rw [colBarycenter_apply, rowVec_apply, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [colWeight_remarkCounterexample]
    fin_cases k <;> norm_num [remarkCounterexampleMatrix]
  · change colBarycenter remarkCounterexampleMatrix (l1NormalizationKernel 2) 1 k =
      rowVec remarkCounterexampleMatrix 0 k
    rw [colBarycenter_apply, rowVec_apply, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [colWeight_remarkCounterexample]
    fin_cases k <;> norm_num [remarkCounterexampleMatrix]
  · change colBarycenter remarkCounterexampleMatrix (l1NormalizationKernel 2) 2 k =
      rowVec remarkCounterexampleMatrix 1 k
    rw [colBarycenter_apply, rowVec_apply, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [colWeight_remarkCounterexample]
    fin_cases k <;> norm_num [remarkCounterexampleMatrix]
  · change colBarycenter remarkCounterexampleMatrix (l1NormalizationKernel 2) 3 k =
      rowVec remarkCounterexampleMatrix 1 k
    rw [colBarycenter_apply, rowVec_apply, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [colWeight_remarkCounterexample]
    fin_cases k <;> norm_num [remarkCounterexampleMatrix]

private theorem colVec_remarkCounterexample_one :
    colVec remarkCounterexampleMatrix 1 = colVec remarkCounterexampleMatrix 0 := by
  ext k
  change colVec remarkCounterexampleMatrix 1 k = colVec remarkCounterexampleMatrix 0 k
  rw [colVec_apply, colVec_apply]
  fin_cases k <;> norm_num [remarkCounterexampleMatrix]

private theorem colVec_remarkCounterexample_three :
    colVec remarkCounterexampleMatrix 3 = colVec remarkCounterexampleMatrix 2 := by
  ext k
  change colVec remarkCounterexampleMatrix 3 k = colVec remarkCounterexampleMatrix 2 k
  rw [colVec_apply, colVec_apply]
  fin_cases k <;> norm_num [remarkCounterexampleMatrix]

/-- `remarkCounterexampleMatrix` is $0$-coherent ($\epsilon = 0$) under $L^1$ normalization. -/
theorem isEpsCoherent_remarkCounterexampleMatrix :
    IsEpsCoherent remarkCounterexampleMatrix
      (l1NormalizationKernel 4) (l1NormalizationKernel 2) 0 := by
  refine ⟨⟨fun i ↦ ?_, fun j ↦ ?_⟩, ⟨fun i ↦ ?_, fun j ↦ ?_⟩⟩
  · rw [rowFrechetVar_def, Fin.sum_univ_four]
    simp only [rowWeight_remarkCounterexample, rowBarycenter_remarkCounterexample,
      colVec_remarkCounterexample_one, colVec_remarkCounterexample_three]
    fin_cases i <;> simp
  · rw [colFrechetVar_def, Fin.sum_univ_two]
    simp only [colWeight_remarkCounterexample, colBarycenter_remarkCounterexample]
    fin_cases j <;> simp
  · rw [rowCovering_def, Fin.sum_univ_four]
    simp only [rowWeight_remarkCounterexample, colBarycenter_remarkCounterexample]
    fin_cases i <;> simp
  · rw [colCovering_def, Fin.sum_univ_two]
    simp only [colWeight_remarkCounterexample, rowBarycenter_remarkCounterexample]
    fin_cases j <;> simp [colVec_remarkCounterexample_one, colVec_remarkCounterexample_three]

private theorem norm_rowVec_sub_remarkCounterexample :
    ‖rowVec remarkCounterexampleMatrix 0 - rowVec remarkCounterexampleMatrix 1‖ = 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_four]
  have h : ∀ j : Fin 4,
      ‖(rowVec remarkCounterexampleMatrix 0 - rowVec remarkCounterexampleMatrix 1) j‖ ^ 2 = 1 := by
    intro j; change |rowVec remarkCounterexampleMatrix 0 j -
      rowVec remarkCounterexampleMatrix 1 j| ^ 2 = 1
    simp only [rowVec_apply]; fin_cases j <;> norm_num [remarkCounterexampleMatrix]
  rw [h 0, h 1, h 2, h 3, show (1 : ℝ) + 1 + 1 + 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem norm_colVec_sub_remarkCounterexample :
    ‖colVec remarkCounterexampleMatrix 0 - colVec remarkCounterexampleMatrix 2‖ = Real.sqrt 2 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  have h : ∀ i : Fin 2,
      ‖(colVec remarkCounterexampleMatrix 0 - colVec remarkCounterexampleMatrix 2) i‖ ^ 2 = 1 := by
    intro i; change |colVec remarkCounterexampleMatrix 0 i -
      colVec remarkCounterexampleMatrix 2 i| ^ 2 = 1
    simp only [colVec_apply]; fin_cases i <;> norm_num [remarkCounterexampleMatrix]
  rw [h 0, h 1]; norm_num

/-- The linearly extended barycentric maps of `remarkCounterexampleMatrix` under $L^1$
normalization are $\sqrt{2}$-Lipschitz (and hence $K$-Lipschitz for every $K \ge \sqrt{2}$). -/
theorem isBarycentricLipschitz_remarkCounterexampleMatrix :
    IsBarycentricLipschitz remarkCounterexampleMatrix
      (l1NormalizationKernel 4) (l1NormalizationKernel 2) (Real.sqrt 2) := by
  refine ⟨fun α₁ hα₁ α₂ hα₂ ↦ ?_, fun β₁ hβ₁ β₂ hβ₂ ↦ ?_⟩
  · have hsum1 : α₁ 1 = 1 - α₁ 0 := by linarith [Fin.sum_univ_two α₁ ▸ hα₁.2]
    have hsum2 : α₂ 1 = 1 - α₂ 0 := by linarith [Fin.sum_univ_two α₂ ▸ hα₂.2]
    have hphi : phiLinearExt remarkCounterexampleMatrix (l1NormalizationKernel 4) α₁ -
        phiLinearExt remarkCounterexampleMatrix (l1NormalizationKernel 4) α₂ =
        (α₁ 0 - α₂ 0) • (colVec remarkCounterexampleMatrix 0 -
          colVec remarkCounterexampleMatrix 2) := by
      rw [phiLinearExt_def, phiLinearExt_def, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [rowBarycenter_remarkCounterexample, ↓reduceIte, Fin.one_eq_zero_iff, hsum1, hsum2]
      ext k; simp [colVec_apply]; ring
    have hr : (∑ i : Fin 2, α₁ i • rowVec remarkCounterexampleMatrix i) -
        ∑ i : Fin 2, α₂ i • rowVec remarkCounterexampleMatrix i =
        (α₁ 0 - α₂ 0) • (rowVec remarkCounterexampleMatrix 0 -
          rowVec remarkCounterexampleMatrix 1) := by
      rw [Fin.sum_univ_two, Fin.sum_univ_two, hsum1, hsum2]
      ext k; simp; ring
    rw [hphi, hr, norm_smul, norm_smul, norm_colVec_sub_remarkCounterexample,
      norm_rowVec_sub_remarkCounterexample, Real.norm_eq_abs]
    have hsq : Real.sqrt 2 ≤ 2 * Real.sqrt 2 := by linarith [Real.sqrt_nonneg 2]
    nlinarith [abs_nonneg (α₁ 0 - α₂ 0)]
  · have hs1 : β₁ 2 + β₁ 3 = 1 - (β₁ 0 + β₁ 1) := by linarith [Fin.sum_univ_four β₁ ▸ hβ₁.2]
    have hs2 : β₂ 2 + β₂ 3 = 1 - (β₂ 0 + β₂ 1) := by linarith [Fin.sum_univ_four β₂ ▸ hβ₂.2]
    have hpsi : psiLinearExt remarkCounterexampleMatrix (l1NormalizationKernel 2) β₁ -
        psiLinearExt remarkCounterexampleMatrix (l1NormalizationKernel 2) β₂ =
        ((β₁ 0 + β₁ 1) - (β₂ 0 + β₂ 1)) • (rowVec remarkCounterexampleMatrix 0 -
          rowVec remarkCounterexampleMatrix 1) := by
      rw [psiLinearExt_def, psiLinearExt_def, Fin.sum_univ_four, Fin.sum_univ_four]
      simp only [colBarycenter_remarkCounterexample, ↓reduceIte, or_true, true_or]
      have h2 : ¬ ((2 : Fin 4) = 0 ∨ (2 : Fin 4) = 1) := by decide
      have h3 : ¬ ((3 : Fin 4) = 0 ∨ (3 : Fin 4) = 1) := by decide
      simp only [h2, h3, ↓reduceIte]
      ext k
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination
        rowVec remarkCounterexampleMatrix 1 k * hs1 -
          rowVec remarkCounterexampleMatrix 1 k * hs2
    have hc : (∑ j : Fin 4, β₁ j • colVec remarkCounterexampleMatrix j) -
        ∑ j : Fin 4, β₂ j • colVec remarkCounterexampleMatrix j =
        ((β₁ 0 + β₁ 1) - (β₂ 0 + β₂ 1)) • (colVec remarkCounterexampleMatrix 0 -
          colVec remarkCounterexampleMatrix 2) := by
      rw [Fin.sum_univ_four, Fin.sum_univ_four,
        colVec_remarkCounterexample_one, colVec_remarkCounterexample_three]
      ext k
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination
        colVec remarkCounterexampleMatrix 2 k * hs1 -
          colVec remarkCounterexampleMatrix 2 k * hs2
    rw [hpsi, hc, norm_smul, norm_smul, norm_rowVec_sub_remarkCounterexample,
      norm_colVec_sub_remarkCounterexample, Real.norm_eq_abs]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    nlinarith [abs_nonneg ((β₁ 0 + β₁ 1) - (β₂ 0 + β₂ 1))]

private theorem dist_colVec_remarkCounterexample_le (j₁ j₂ : Fin 4) :
    dist (colVec remarkCounterexampleMatrix j₁) (colVec remarkCounterexampleMatrix j₂) ≤
      Real.sqrt 2 := by
  have hcol : ∀ j : Fin 4, colVec remarkCounterexampleMatrix j =
      colVec remarkCounterexampleMatrix 0 ∨
      colVec remarkCounterexampleMatrix j = colVec remarkCounterexampleMatrix 2 := fun j ↦ by
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inl colVec_remarkCounterexample_one
    · exact Or.inr rfl
    · exact Or.inr colVec_remarkCounterexample_three
  rcases hcol j₁ with h1 | h1 <;> rcases hcol j₂ with h2 | h2 <;> rw [h1, h2]
  · rw [dist_self]; exact Real.sqrt_nonneg 2
  · rw [dist_eq_norm, norm_colVec_sub_remarkCounterexample]
  · rw [dist_comm, dist_eq_norm, norm_colVec_sub_remarkCounterexample]
  · rw [dist_self]; exact Real.sqrt_nonneg 2

private theorem rowVec_eq_of_dist_lt_two_remarkCounterexample {i₁ i₂ : Fin 2}
    (h : dist (rowVec remarkCounterexampleMatrix i₁) (rowVec remarkCounterexampleMatrix i₂) < 2) :
    rowVec remarkCounterexampleMatrix i₁ = rowVec remarkCounterexampleMatrix i₂ := by
  fin_cases i₁ <;> fin_cases i₂
  · rfl
  · exfalso; rw [dist_eq_norm] at h; exact absurd h (by
      change ¬ ‖rowVec remarkCounterexampleMatrix 0 - rowVec remarkCounterexampleMatrix 1‖ < 2
      rw [norm_rowVec_sub_remarkCounterexample]; norm_num)
  · exfalso; rw [dist_comm, dist_eq_norm] at h; exact absurd h (by
      change ¬ ‖rowVec remarkCounterexampleMatrix 0 - rowVec remarkCounterexampleMatrix 1‖ < 2
      rw [norm_rowVec_sub_remarkCounterexample]; norm_num)
  · rfl

/-- Disproof of the literal additive $K \epsilon^{1/2}$-interleaving claim in Remark 3.13
(`main.tex`, lines 328--330): for `remarkCounterexampleMatrix` (which is admissible,
$0$-coherent, and $\sqrt{2}$-Lipschitz under $L^1$ normalization), there is no
$\delta$-interleaving between $\mathrm{VR}(\mathcal{R}, d_2)$ and $\mathrm{VR}(\mathcal{C}, d_2)$
for any $\delta < 1 - \sqrt{2}/2$ (in particular, not for $\delta = \sqrt{2} \cdot 0^{1/2} = 0$).
-/
theorem counterexample_remark_kLipschitz_interleaving {δ : ℝ} (hδ : δ < 1 - Real.sqrt 2 / 2) :
    ¬ AreInterleaved
      (finsetVietorisRipsFiltration (rowFinset remarkCounterexampleMatrix))
      (finsetVietorisRipsFiltration (colFinset remarkCounterexampleMatrix)) δ := by
  rintro ⟨D⟩
  have hδ_nonneg : 0 ≤ δ := D.nonneg_δ
  set R := rowFinset remarkCounterexampleMatrix
  set C := colFinset remarkCounterexampleMatrix
  let t : ℝ := Real.sqrt 2 / 2 - δ
  have hsqrt2_gt1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have ht_nonneg : 0 ≤ t := by dsimp only [t]; linarith
  have htd_eq : 2 * (t + δ) = Real.sqrt 2 := by dsimp only [t]; ring
  have ht2d_lt : 2 * ((t + δ) + δ) < 2 := by dsimp only [t]; linarith
  let r₀ : R := ⟨rowVec remarkCounterexampleMatrix 0, rowVec_mem_rowFinset _ 0⟩
  let r₁ : R := ⟨rowVec remarkCounterexampleMatrix 1, rowVec_mem_rowFinset _ 1⟩
  have hr_ne : r₀ ≠ r₁ := by
    intro h
    have h0 : rowVec remarkCounterexampleMatrix 0 0 = rowVec remarkCounterexampleMatrix 1 0 :=
      congr_arg (fun x : R ↦ x.1 0) h
    rw [rowVec_apply, rowVec_apply] at h0
    norm_num [remarkCounterexampleMatrix] at h0
  have hC_dist : ∀ x y : C, dist (x : EuclideanSpace ℝ (Fin 2)) (y : EuclideanSpace ℝ (Fin 2)) ≤
      Real.sqrt 2 := by
    intro x y
    obtain ⟨j₁, hj₁⟩ := (mem_colFinset_iff remarkCounterexampleMatrix x.1).mp x.2
    obtain ⟨j₂, hj₂⟩ := (mem_colFinset_iff remarkCounterexampleMatrix y.1).mp y.2
    rw [← hj₁, ← hj₂]
    exact dist_colVec_remarkCounterexample_le j₁ j₂
  have hgf_eq : D.g (t + δ) (D.f t r₀) = D.g (t + δ) (D.f t r₁) := by
    let σC : Finset C := {D.f t r₀, D.f t r₁}
    have hσC_mem : σC ∈ (finsetVietorisRipsFiltration C).complex (t + δ) := by
      rw [finsetVietorisRipsFiltration_complex, mem_vietorisRipsComplexAt_iff]
      refine ⟨Finset.insert_nonempty _ _, fun x _ y _ ↦ ?_⟩
      exact (hC_dist x y).trans (le_of_eq htd_eq.symm)
    have himg : σC.image (D.g (t + δ)) ∈ vietorisRipsComplexAt R ((t + δ) + δ) :=
      (D.g (t + δ)).map_face hσC_mem
    rw [mem_vietorisRipsComplexAt_iff] at himg
    have hpair : dist ((D.g (t + δ) (D.f t r₀) : R) : EuclideanSpace ℝ (Fin 4))
        ((D.g (t + δ) (D.f t r₁) : R) : EuclideanSpace ℝ (Fin 4)) < 2 :=
      (himg.2 _ (Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)) _
        (Finset.mem_image_of_mem _
          (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))).trans_lt ht2d_lt
    obtain ⟨i₁, hi₁⟩ := (mem_rowFinset_iff remarkCounterexampleMatrix (D.g (t + δ) (D.f t r₀)).1).mp
      (D.g (t + δ) (D.f t r₀)).2
    obtain ⟨i₂, hi₂⟩ := (mem_rowFinset_iff remarkCounterexampleMatrix (D.g (t + δ) (D.f t r₁)).1).mp
      (D.g (t + δ) (D.f t r₁)).2
    apply Subtype.ext
    rw [← hi₁, ← hi₂] at hpair ⊢
    exact rowVec_eq_of_dist_lt_two_remarkCounterexample hpair
  let rstar : R := D.g (t + δ) (D.f t r₀)
  have hv_exists : ∃ v : R, v ≠ rstar ∧ D.g (t + δ) (D.f t v) = rstar := by
    by_cases h0 : r₀ = rstar
    · exact ⟨r₁, fun h ↦ hr_ne (h0.trans h.symm), hgf_eq.symm⟩
    · exact ⟨r₀, h0, rfl⟩
  obtain ⟨v, hv_ne, hgv⟩ := hv_exists
  have hv_mem_t : v ∈ ((finsetVietorisRipsFiltration R).complex t).vertices := by
    rw [finsetVietorisRipsFiltration_complex, vertices_vietorisRipsComplexAt_of_nonneg ht_nonneg]
    exact Set.mem_univ v
  have hv_mem_t2 : v ∈ ((finsetVietorisRipsFiltration R).complex ((t + δ) + δ)).vertices := by
    rw [finsetVietorisRipsFiltration_complex,
      vertices_vietorisRipsComplexAt_of_nonneg (by linarith)]
    exact Set.mem_univ v
  have hrstar_mem_t2 :
      rstar ∈ ((finsetVietorisRipsFiltration R).complex ((t + δ) + δ)).vertices := by
    rw [finsetVietorisRipsFiltration_complex,
      vertices_vietorisRipsComplexAt_of_nonneg (by linarith)]
    exact Set.mem_univ rstar
  let vt : ((finsetVietorisRipsFiltration R).complex t).vertices := ⟨v, hv_mem_t⟩
  let vt2 : ((finsetVietorisRipsFiltration R).complex ((t + δ) + δ)).vertices := ⟨v, hv_mem_t2⟩
  let rstar2 : ((finsetVietorisRipsFiltration R).complex ((t + δ) + δ)).vertices :=
    ⟨rstar, hrstar_mem_t2⟩
  obtain ⟨H⟩ := D.tri_K t
  let K2 := ((finsetVietorisRipsFiltration R).complex ((t + δ) + δ)).vertexComplex
  let γ : unitInterval → ℝ := fun s ↦
    (H (s, AbstractSimplicialComplex.vertex
      ((finsetVietorisRipsFiltration R).complex t).vertexComplex vt)).1 vt2
  have hγ_cont : Continuous γ :=
    (continuous_apply vt2).comp
      ((AbstractSimplicialComplex.continuous_realization_coe K2).comp
        (H.continuous.comp (Continuous.prodMk_left _)))
  have hγ_zero : γ 0 = 0 := by
    have h0 := H.map_zero_left (AbstractSimplicialComplex.vertex
      ((finsetVietorisRipsFiltration R).complex t).vertexComplex vt)
    change (H.toFun (0, _)).1 vt2 = 0
    rw [h0, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_vertex]
    have hgv2 : ((D.g (t + δ)).comp (D.f t)).onVertexComplex vt = rstar2 := by
      apply Subtype.ext
      simpa [PreAbstractSimplicialComplex.SimplicialMap.onVertexComplex_apply] using hgv
    rw [hgv2, AbstractSimplicialComplex.vertex_val, Finsupp.single_apply]
    have hne : rstar2 ≠ vt2 := fun h ↦ hv_ne (congr_arg Subtype.val h.symm)
    simp [hne]
  have hγ_one : γ 1 = 1 := by
    have h1 := H.map_one_left (AbstractSimplicialComplex.vertex
      ((finsetVietorisRipsFiltration R).complex t).vertexComplex vt)
    change (H.toFun (1, _)).1 vt2 = 1
    rw [h1, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_vertex]
    have hinc : ((finsetVietorisRipsFiltration R).inclusion
        (by linarith : t ≤ (t + δ) + δ)).onVertexComplex vt = vt2 := by
      apply Subtype.ext
      simp [PreAbstractSimplicialComplex.SimplicialMap.onVertexComplex_apply, vt, vt2]
    rw [hinc, AbstractSimplicialComplex.vertex_val, Finsupp.single_apply]
    simp
  have hγ_range : Set.Icc (0 : ℝ) 1 ⊆ Set.range γ := by
    have hconn : IsPreconnected (Set.range γ) := by
      rw [← Set.image_univ]
      exact isPreconnected_univ.image γ hγ_cont.continuousOn
    exact hconn.Icc_subset ⟨0, hγ_zero⟩ ⟨1, hγ_one⟩
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨s, hs⟩ := hγ_range hhalf
  let z : AbstractSimplicialComplex.Realization K2 :=
    H (s, AbstractSimplicialComplex.vertex
      ((finsetVietorisRipsFiltration R).complex t).vertexComplex vt)
  have hsupp_mem : z.1.support.image Subtype.val ∈ vietorisRipsComplexAt R ((t + δ) + δ) :=
    PreAbstractSimplicialComplex.mem_vertexComplex.mp (AbstractSimplicialComplex.support_mem K2 z)
  rw [mem_vietorisRipsComplexAt_iff] at hsupp_mem
  obtain ⟨u, hu⟩ := hsupp_mem.1
  obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
  have hsupp_eq : z.1.support = {u'} := by
    ext w
    simp only [Finset.mem_singleton]
    refine ⟨fun hw ↦ ?_, fun hw ↦ hw ▸ hu'⟩
    have hd : dist (w.1 : EuclideanSpace ℝ (Fin 4)) (u'.1 : EuclideanSpace ℝ (Fin 4)) < 2 :=
      (hsupp_mem.2 w.1 (Finset.mem_image_of_mem _ hw) u'.1
        (Finset.mem_image_of_mem _ hu')).trans_lt ht2d_lt
    obtain ⟨iw, hiw⟩ := (mem_rowFinset_iff remarkCounterexampleMatrix w.1.1).mp w.1.2
    obtain ⟨iu, hiu⟩ := (mem_rowFinset_iff remarkCounterexampleMatrix u'.1.1).mp u'.1.2
    apply Subtype.ext; apply Subtype.ext
    rw [← hiw, ← hiu] at hd ⊢
    exact rowVec_eq_of_dist_lt_two_remarkCounterexample hd
  have hz_eq : z = AbstractSimplicialComplex.vertex K2 u' :=
    AbstractSimplicialComplex.Realization.eq_vertex_of_support_eq K2 z hsupp_eq
  have hval : γ s = if u' = vt2 then 1 else 0 := by
    change z.1 vt2 = _
    rw [hz_eq, AbstractSimplicialComplex.vertex_val, Finsupp.single_apply]
  rw [hval] at hs
  split_ifs at hs <;> norm_num at hs

/-- Sharp repair of Remark 3.13 for $0 \le K \le 1$: if $M$ is admissible, $\epsilon$-coherent,
and its barycentric maps are $K$-Lipschitz with $K \le 1$, then they are $1$-Lipschitz and hence
induce an $\epsilon^{1/2}$-interleaving between $\mathrm{VR}(\mathcal{R}, d_2)$ and
$\mathrm{VR}(\mathcal{C}, d_2)$. -/
theorem coherent_vietorisRips_areInterleaved_of_kLipschitz_le_one [NeZero m] [NeZero n]
    {M : Matrix (Fin m) (Fin n) ℝ} (hM : IsAdmissibleMatrix M)
    {σR : NormalizationKernel n} {σC : NormalizationKernel m} {ε K : ℝ}
    (hcoh : IsEpsCoherent M σR σC ε) (hLip : IsBarycentricLipschitz M σR σC K) (hK : K ≤ 1) :
    AreInterleaved
      (finsetVietorisRipsFiltration (rowFinset M))
      (finsetVietorisRipsFiltration (colFinset M))
      (Real.sqrt ε) := by
  have hLip1 : IsBarycentricOneLipschitz M σR σC := by
    refine ⟨fun α₁ hα₁ α₂ hα₂ ↦ (hLip.1 α₁ hα₁ α₂ hα₂).trans ?_,
      fun β₁ hβ₁ β₂ hβ₂ ↦ (hLip.2 β₁ hβ₁ β₂ hβ₂).trans ?_⟩
    · exact mul_le_mul_of_nonneg_right hK (norm_nonneg _)
    · exact mul_le_mul_of_nonneg_right hK (norm_nonneg _)
  exact coherent_vietorisRips_areInterleaved hM hcoh hLip1

/-- Sharp repair of Remark 3.13 for $K \ge 1$: if $M$ is admissible, $\epsilon$-coherent, and its
barycentric maps are $K$-Lipschitz with $K \ge 1$, then any snapping barycentric maps $\Phi, \Psi$
induce an affine $(K, \epsilon^{1/2})$-interleaving on non-negative filtration scales
($t \mapsto K t + \epsilon^{1/2}$) between $\mathrm{VR}(\mathcal{R}, d_2)$ and
$\mathrm{VR}(\mathcal{C}, d_2)$. -/
theorem coherent_vietorisRips_areAffineInterleaved_of_kLipschitz [NeZero m] [NeZero n]
    {M : Matrix (Fin m) (Fin n) ℝ} (hM : IsAdmissibleMatrix M)
    {σR : NormalizationKernel n} {σC : NormalizationKernel m} {ε K : ℝ}
    (hcoh : IsEpsCoherent M σR σC ε) (hLip : IsBarycentricLipschitz M σR σC K) (hK : 1 ≤ K) :
    AreAffineInterleaved
      (finsetVietorisRipsFiltration (rowFinset M))
      (finsetVietorisRipsFiltration (colFinset M))
      K (Real.sqrt ε) :=
  finsetMetricAreAffineInterleaved (rowFinset M) (colFinset M) hK (Real.sqrt_nonneg ε)
    (rowSnappingMap M σR) (colSnappingMap M σC)
    (fun _ _ _ hd ↦ dist_of_isRowSnappingMap_le_of_kLipschitz hM (by linarith) hcoh hLip
      (isRowSnappingMap_rowSnappingMap M σR) hd)
    (fun _ _ _ hd ↦ dist_of_isColSnappingMap_le_of_kLipschitz hM (by linarith) hcoh hLip
      (isColSnappingMap_colSnappingMap M σC) hd)
    (fun _ _ _ hd ↦ dist_roundtrip_of_isSnappingMap_row_le_of_kLipschitz hM (by linarith) hcoh hLip
      (isRowSnappingMap_rowSnappingMap M σR) (isColSnappingMap_colSnappingMap M σC) hd)
    (fun _ _ _ hd ↦ dist_roundtrip_of_isSnappingMap_col_le_of_kLipschitz hM (by linarith) hcoh hLip
      (isRowSnappingMap_rowSnappingMap M σR) (isColSnappingMap_colSnappingMap M σC) hd)

/-- Non-vacuity of the affine repair on `remarkCounterexampleMatrix`: its row and column
Vietoris--Rips filtrations are affinely $(\sqrt{2}, 0)$-interleaved on non-negative scales. -/
theorem areAffineInterleaved_remarkCounterexampleMatrix :
    AreAffineInterleaved
      (finsetVietorisRipsFiltration (rowFinset remarkCounterexampleMatrix))
      (finsetVietorisRipsFiltration (colFinset remarkCounterexampleMatrix))
      (Real.sqrt 2) 0 := by
  have hsqrt2 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  simpa using coherent_vietorisRips_areAffineInterleaved_of_kLipschitz
    isAdmissibleMatrix_remarkCounterexampleMatrix isEpsCoherent_remarkCounterexampleMatrix
    isBarycentricLipschitz_remarkCounterexampleMatrix hsqrt2

private theorem not_areInterleaved_of_collapse {M : Matrix (Fin m) (Fin n) ℝ}
    {δ t : ℝ} (ht : 0 ≤ t) (r₀ r₁ : rowFinset M) (hr_ne : r₀ ≠ r₁)
    (hcoll : ∀ D : InterleavingData (finsetVietorisRipsFiltration (rowFinset M))
      (finsetVietorisRipsFiltration (colFinset M)) δ,
      D.g (t + δ) (D.f t r₀) = D.g (t + δ) (D.f t r₁))
    (hsep : ∀ x y : rowFinset M,
      dist (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin n)) ≤
        2 * ((t + δ) + δ) → x = y) :
    ¬ AreInterleaved
      (finsetVietorisRipsFiltration (rowFinset M))
      (finsetVietorisRipsFiltration (colFinset M)) δ := by
  rintro ⟨D⟩
  have hδ_nonneg : 0 ≤ δ := D.nonneg_δ
  have hgf_eq : D.g (t + δ) (D.f t r₀) = D.g (t + δ) (D.f t r₁) := hcoll D
  let rstar : rowFinset M := D.g (t + δ) (D.f t r₀)
  have hv_exists :
      ∃ v : rowFinset M, v ≠ rstar ∧ D.g (t + δ) (D.f t v) = rstar := by
    by_cases h0 : r₀ = rstar
    · exact ⟨r₁, fun h ↦ hr_ne (h0.trans h.symm), hgf_eq.symm⟩
    · exact ⟨r₀, h0, rfl⟩
  obtain ⟨v, hv_ne, hgv⟩ := hv_exists
  let R := rowFinset M
  have hv_mem_t : v ∈ ((finsetVietorisRipsFiltration R).complex t).vertices := by
    rw [finsetVietorisRipsFiltration_complex, vertices_vietorisRipsComplexAt_of_nonneg ht]
    exact Set.mem_univ v
  have hv_mem_t2 : v ∈ ((finsetVietorisRipsFiltration R).complex ((t + δ) + δ)).vertices := by
    rw [finsetVietorisRipsFiltration_complex,
      vertices_vietorisRipsComplexAt_of_nonneg (by linarith)]
    exact Set.mem_univ v
  have hrstar_mem_t2 :
      rstar ∈ ((finsetVietorisRipsFiltration R).complex ((t + δ) + δ)).vertices := by
    rw [finsetVietorisRipsFiltration_complex,
      vertices_vietorisRipsComplexAt_of_nonneg (by linarith)]
    exact Set.mem_univ rstar
  let vt : ((finsetVietorisRipsFiltration R).complex t).vertices := ⟨v, hv_mem_t⟩
  let vt2 : ((finsetVietorisRipsFiltration R).complex ((t + δ) + δ)).vertices := ⟨v, hv_mem_t2⟩
  let rstar2 : ((finsetVietorisRipsFiltration R).complex ((t + δ) + δ)).vertices :=
    ⟨rstar, hrstar_mem_t2⟩
  obtain ⟨H⟩ := D.tri_K t
  let K2 := ((finsetVietorisRipsFiltration R).complex ((t + δ) + δ)).vertexComplex
  let γ : unitInterval → ℝ := fun s ↦
    (H (s, AbstractSimplicialComplex.vertex
      ((finsetVietorisRipsFiltration R).complex t).vertexComplex vt)).1 vt2
  have hγ_cont : Continuous γ :=
    (continuous_apply vt2).comp
      ((AbstractSimplicialComplex.continuous_realization_coe K2).comp
        (H.continuous.comp (Continuous.prodMk_left _)))
  have hγ_zero : γ 0 = 0 := by
    have h0 := H.map_zero_left (AbstractSimplicialComplex.vertex
      ((finsetVietorisRipsFiltration R).complex t).vertexComplex vt)
    change (H.toFun (0, _)).1 vt2 = 0
    rw [h0, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_vertex]
    have hgv2 : ((D.g (t + δ)).comp (D.f t)).onVertexComplex vt = rstar2 := by
      apply Subtype.ext
      simpa [PreAbstractSimplicialComplex.SimplicialMap.onVertexComplex_apply] using hgv
    rw [hgv2, AbstractSimplicialComplex.vertex_val, Finsupp.single_apply]
    have hne : rstar2 ≠ vt2 := fun h ↦ hv_ne (congr_arg Subtype.val h.symm)
    simp [hne]
  have hγ_one : γ 1 = 1 := by
    have h1 := H.map_one_left (AbstractSimplicialComplex.vertex
      ((finsetVietorisRipsFiltration R).complex t).vertexComplex vt)
    change (H.toFun (1, _)).1 vt2 = 1
    rw [h1, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_vertex]
    have hinc : ((finsetVietorisRipsFiltration R).inclusion
        (by linarith : t ≤ (t + δ) + δ)).onVertexComplex vt = vt2 := by
      apply Subtype.ext
      simp [PreAbstractSimplicialComplex.SimplicialMap.onVertexComplex_apply, vt, vt2]
    rw [hinc, AbstractSimplicialComplex.vertex_val, Finsupp.single_apply]
    simp
  have hγ_range : Set.Icc (0 : ℝ) 1 ⊆ Set.range γ := by
    have hconn : IsPreconnected (Set.range γ) := by
      rw [← Set.image_univ]
      exact isPreconnected_univ.image γ hγ_cont.continuousOn
    exact hconn.Icc_subset ⟨0, hγ_zero⟩ ⟨1, hγ_one⟩
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨s, hs⟩ := hγ_range hhalf
  let z : AbstractSimplicialComplex.Realization K2 :=
    H (s, AbstractSimplicialComplex.vertex
      ((finsetVietorisRipsFiltration R).complex t).vertexComplex vt)
  have hsupp_mem : z.1.support.image Subtype.val ∈ vietorisRipsComplexAt R ((t + δ) + δ) :=
    PreAbstractSimplicialComplex.mem_vertexComplex.mp (AbstractSimplicialComplex.support_mem K2 z)
  rw [mem_vietorisRipsComplexAt_iff] at hsupp_mem
  obtain ⟨u, hu⟩ := hsupp_mem.1
  obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hu
  have hsupp_eq : z.1.support = {u'} := by
    ext w
    simp only [Finset.mem_singleton]
    refine ⟨fun hw ↦ ?_, fun hw ↦ hw ▸ hu'⟩
    exact Subtype.ext (hsep w.1 u'.1 (hsupp_mem.2 w.1 (Finset.mem_image_of_mem _ hw) u'.1
      (Finset.mem_image_of_mem _ hu')))
  have hz_eq : z = AbstractSimplicialComplex.vertex K2 u' :=
    AbstractSimplicialComplex.Realization.eq_vertex_of_support_eq K2 z hsupp_eq
  have hval : γ s = if u' = vt2 then 1 else 0 := by
    change z.1 vt2 = _
    rw [hz_eq, AbstractSimplicialComplex.vertex_val, Finsupp.single_apply]
  rw [hval] at hs
  split_ifs at hs <;> norm_num at hs

/-- Counterexample matrix $M = \begin{pmatrix} 1 & 1 \\ 2 & 2 \end{pmatrix}$ showing that the
literal $K \epsilon^{1/2}$-interleaving formula in Remark 3.13 also fails for $0 \le K < 1$:
under $L^1$ normalization, $M$ is admissible, $(8/9)$-coherent, and $0$-Lipschitz (constant
barycenters), so $K \epsilon^{1/2} = 0$, yet $\mathrm{VR}(\mathcal{R}, d_2)$ and
$\mathrm{VR}(\mathcal{C}, d_2)$ admit no $\delta$-interleaving for $\delta < \sqrt{2}/4$
(in particular not for $\delta = 0$). -/
def remarkZeroLipschitzCounterexampleMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![1, 1], ![2, 2]]

/-- `remarkZeroLipschitzCounterexampleMatrix` satisfies all standing admissibility assumptions. -/
theorem isAdmissibleMatrix_remarkZeroLipschitzCounterexampleMatrix :
    IsAdmissibleMatrix remarkZeroLipschitzCounterexampleMatrix := by
  refine ⟨fun i j ↦ ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [remarkZeroLipschitzCounterexampleMatrix]
  · rw [hasNoZeroRows_iff]
    intro i; fin_cases i <;> exact ⟨0, by norm_num [remarkZeroLipschitzCounterexampleMatrix]⟩
  · rw [hasNoZeroCols_iff]
    intro j; fin_cases j <;> exact ⟨0, by norm_num [remarkZeroLipschitzCounterexampleMatrix]⟩

private theorem colVec_remarkZero_eq (j : Fin 2) :
    colVec remarkZeroLipschitzCounterexampleMatrix j =
      colVec remarkZeroLipschitzCounterexampleMatrix 0 := by
  ext i
  change colVec remarkZeroLipschitzCounterexampleMatrix j i =
    colVec remarkZeroLipschitzCounterexampleMatrix 0 i
  rw [colVec_apply, colVec_apply]
  fin_cases j <;> fin_cases i <;> norm_num [remarkZeroLipschitzCounterexampleMatrix]

private theorem rowWeight_remarkZero (i j : Fin 2) :
    rowWeightMatrix remarkZeroLipschitzCounterexampleMatrix (l1NormalizationKernel 2) i j =
      1 / 2 := by
  rw [rowWeightMatrix_apply, l1NormalizationKernel_apply, Fin.sum_univ_two]
  simp only [rowVec_apply]
  fin_cases i <;> fin_cases j <;> norm_num [remarkZeroLipschitzCounterexampleMatrix]

private theorem colWeight_remarkZero (j i : Fin 2) :
    colWeightMatrix remarkZeroLipschitzCounterexampleMatrix (l1NormalizationKernel 2) j i =
      if i = 0 then 1 / 3 else 2 / 3 := by
  rw [colWeightMatrix_apply, l1NormalizationKernel_apply, Fin.sum_univ_two]
  simp only [colVec_apply]
  fin_cases j <;> fin_cases i <;> norm_num [remarkZeroLipschitzCounterexampleMatrix]

private theorem rowBarycenter_remarkZero (i : Fin 2) :
    rowBarycenter remarkZeroLipschitzCounterexampleMatrix (l1NormalizationKernel 2) i =
      colVec remarkZeroLipschitzCounterexampleMatrix 0 := by
  ext k
  rw [rowBarycenter_apply, colVec_apply, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [rowWeight_remarkZero, Matrix.transpose_apply]
  fin_cases k <;> norm_num [remarkZeroLipschitzCounterexampleMatrix]

private theorem colBarycenter_remarkZero (j : Fin 2) :
    colBarycenter remarkZeroLipschitzCounterexampleMatrix (l1NormalizationKernel 2) j =
      WithLp.toLp 2 (fun _ : Fin 2 ↦ (5 / 3 : ℝ)) := by
  ext k
  change colBarycenter remarkZeroLipschitzCounterexampleMatrix (l1NormalizationKernel 2) j k = 5 / 3
  rw [colBarycenter_apply, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [colWeight_remarkZero]
  fin_cases k <;> norm_num [remarkZeroLipschitzCounterexampleMatrix]

/-- `remarkZeroLipschitzCounterexampleMatrix` is $(8/9)$-coherent under $L^1$ normalization. -/
theorem isEpsCoherent_remarkZeroLipschitzCounterexampleMatrix :
    IsEpsCoherent remarkZeroLipschitzCounterexampleMatrix
      (l1NormalizationKernel 2) (l1NormalizationKernel 2) (8 / 9) := by
  have hsq0 : ‖WithLp.toLp 2 (fun _ : Fin 2 ↦ (5 / 3 : ℝ)) -
      rowVec remarkZeroLipschitzCounterexampleMatrix 0‖ ^ 2 = 8 / 9 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_two]
    change |((5 / 3 : ℝ) - rowVec remarkZeroLipschitzCounterexampleMatrix 0 0)| ^ 2 +
      |((5 / 3 : ℝ) - rowVec remarkZeroLipschitzCounterexampleMatrix 0 1)| ^ 2 = 8 / 9
    simp only [rowVec_apply]; norm_num [remarkZeroLipschitzCounterexampleMatrix]
  have hsq1 : ‖WithLp.toLp 2 (fun _ : Fin 2 ↦ (5 / 3 : ℝ)) -
      rowVec remarkZeroLipschitzCounterexampleMatrix 1‖ ^ 2 = 2 / 9 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_two]
    change |((5 / 3 : ℝ) - rowVec remarkZeroLipschitzCounterexampleMatrix 1 0)| ^ 2 +
      |((5 / 3 : ℝ) - rowVec remarkZeroLipschitzCounterexampleMatrix 1 1)| ^ 2 = 2 / 9
    simp only [rowVec_apply]; norm_num [remarkZeroLipschitzCounterexampleMatrix]
  have hsq0' : ‖rowVec remarkZeroLipschitzCounterexampleMatrix 0 -
      WithLp.toLp 2 (fun _ : Fin 2 ↦ (5 / 3 : ℝ))‖ ^ 2 = 8 / 9 := by
    rw [norm_sub_rev, hsq0]
  have hsq1' : ‖rowVec remarkZeroLipschitzCounterexampleMatrix 1 -
      WithLp.toLp 2 (fun _ : Fin 2 ↦ (5 / 3 : ℝ))‖ ^ 2 = 2 / 9 := by
    rw [norm_sub_rev, hsq1]
  refine ⟨⟨fun i ↦ ?_, fun j ↦ ?_⟩, ⟨fun i ↦ ?_, fun j ↦ ?_⟩⟩
  · rw [rowFrechetVar_def, Fin.sum_univ_two]
    simp only [rowBarycenter_remarkZero, colVec_remarkZero_eq, sub_self, norm_zero]
    norm_num
  · rw [colFrechetVar_def, Fin.sum_univ_two]
    simp only [colWeight_remarkZero, colBarycenter_remarkZero]
    fin_cases j <;> simp [hsq0, hsq1] <;> norm_num
  · rw [rowCovering_def, Fin.sum_univ_two]
    simp only [rowWeight_remarkZero, colBarycenter_remarkZero]
    fin_cases i <;> simp [hsq0', hsq1'] <;> norm_num
  · rw [colCovering_def, Fin.sum_univ_two]
    simp only [rowBarycenter_remarkZero, colVec_remarkZero_eq, sub_self, norm_zero]
    norm_num

/-- Under $L^1$ normalization, the linearly extended barycentric maps of
`remarkZeroLipschitzCounterexampleMatrix` are $0$-Lipschitz (constant). -/
theorem isBarycentricLipschitz_zero_remarkZeroLipschitzCounterexampleMatrix :
    IsBarycentricLipschitz remarkZeroLipschitzCounterexampleMatrix
      (l1NormalizationKernel 2) (l1NormalizationKernel 2) 0 := by
  refine ⟨fun α₁ hα₁ α₂ hα₂ ↦ ?_, fun β₁ hβ₁ β₂ hβ₂ ↦ ?_⟩
  · have hsum1 : ∑ i : Fin 2, α₁ i = 1 := hα₁.2
    have hsum2 : ∑ i : Fin 2, α₂ i = 1 := hα₂.2
    have hphi : phiLinearExt remarkZeroLipschitzCounterexampleMatrix
        (l1NormalizationKernel 2) α₁ =
        phiLinearExt remarkZeroLipschitzCounterexampleMatrix (l1NormalizationKernel 2) α₂ := by
      simp_rw [phiLinearExt_def, rowBarycenter_remarkZero, ← Finset.sum_smul, hsum1, hsum2]
    rw [hphi, sub_self, norm_zero, zero_mul]
  · have hsum1 : ∑ j : Fin 2, β₁ j = 1 := hβ₁.2
    have hsum2 : ∑ j : Fin 2, β₂ j = 1 := hβ₂.2
    have hpsi : psiLinearExt remarkZeroLipschitzCounterexampleMatrix
        (l1NormalizationKernel 2) β₁ =
        psiLinearExt remarkZeroLipschitzCounterexampleMatrix (l1NormalizationKernel 2) β₂ := by
      simp_rw [psiLinearExt_def, colBarycenter_remarkZero, ← Finset.sum_smul, hsum1, hsum2]
    rw [hpsi, sub_self, norm_zero, zero_mul]

/-- Disproof of the literal $K \epsilon^{1/2}$-interleaving formula in Remark 3.13 for
$0 \le K < 1$: for `remarkZeroLipschitzCounterexampleMatrix` ($K = 0$, $\epsilon = 8/9$, so
$K \epsilon^{1/2} = 0$), there is no $\delta$-interleaving for any $\delta < \sqrt{2}/4$
(in particular not for $\delta = 0$). -/
theorem counterexample_remark_kLipschitz_zero_interleaving {δ : ℝ} (hδ : δ < Real.sqrt 2 / 4) :
    ¬ AreInterleaved
      (finsetVietorisRipsFiltration (rowFinset remarkZeroLipschitzCounterexampleMatrix))
      (finsetVietorisRipsFiltration (colFinset remarkZeroLipschitzCounterexampleMatrix)) δ := by
  let r₀ : rowFinset remarkZeroLipschitzCounterexampleMatrix :=
    ⟨rowVec remarkZeroLipschitzCounterexampleMatrix 0, rowVec_mem_rowFinset _ 0⟩
  let r₁ : rowFinset remarkZeroLipschitzCounterexampleMatrix :=
    ⟨rowVec remarkZeroLipschitzCounterexampleMatrix 1, rowVec_mem_rowFinset _ 1⟩
  have hr_ne : r₀ ≠ r₁ := by
    intro h
    have h0 := congr_arg (fun x : rowFinset remarkZeroLipschitzCounterexampleMatrix ↦ x.1 0) h
    rw [rowVec_apply, rowVec_apply] at h0
    norm_num [remarkZeroLipschitzCounterexampleMatrix] at h0
  have hC_subsingleton : ∀ x y : colFinset remarkZeroLipschitzCounterexampleMatrix, x = y := by
    intro x y
    obtain ⟨jx, hjx⟩ := (mem_colFinset_iff remarkZeroLipschitzCounterexampleMatrix x.1).mp x.2
    obtain ⟨jy, hjy⟩ := (mem_colFinset_iff remarkZeroLipschitzCounterexampleMatrix y.1).mp y.2
    apply Subtype.ext
    rw [← hjx, ← hjy, colVec_remarkZero_eq jx, colVec_remarkZero_eq jy]
  have hnorm_row : ‖rowVec remarkZeroLipschitzCounterexampleMatrix 0 -
      rowVec remarkZeroLipschitzCounterexampleMatrix 1‖ = Real.sqrt 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have h0 : ‖(rowVec remarkZeroLipschitzCounterexampleMatrix 0 -
        rowVec remarkZeroLipschitzCounterexampleMatrix 1) 0‖ ^ 2 = 1 := by
      change |rowVec remarkZeroLipschitzCounterexampleMatrix 0 0 -
        rowVec remarkZeroLipschitzCounterexampleMatrix 1 0| ^ 2 = 1
      simp only [rowVec_apply]; norm_num [remarkZeroLipschitzCounterexampleMatrix]
    have h1 : ‖(rowVec remarkZeroLipschitzCounterexampleMatrix 0 -
        rowVec remarkZeroLipschitzCounterexampleMatrix 1) 1‖ ^ 2 = 1 := by
      change |rowVec remarkZeroLipschitzCounterexampleMatrix 0 1 -
        rowVec remarkZeroLipschitzCounterexampleMatrix 1 1| ^ 2 = 1
      simp only [rowVec_apply]; norm_num [remarkZeroLipschitzCounterexampleMatrix]
    rw [h0, h1]; norm_num
  refine not_areInterleaved_of_collapse le_rfl r₀ r₁ hr_ne
    (fun D ↦ congr_arg (D.g (0 + δ)) (hC_subsingleton _ _)) (fun x y hxy ↦ ?_)
  obtain ⟨ix, hix⟩ := (mem_rowFinset_iff remarkZeroLipschitzCounterexampleMatrix x.1).mp x.2
  obtain ⟨iy, hiy⟩ := (mem_rowFinset_iff remarkZeroLipschitzCounterexampleMatrix y.1).mp y.2
  apply Subtype.ext
  rw [← hix, ← hiy] at hxy ⊢
  fin_cases ix <;> fin_cases iy
  · rfl
  · exfalso; rw [dist_eq_norm] at hxy
    change ‖rowVec remarkZeroLipschitzCounterexampleMatrix 0 -
      rowVec remarkZeroLipschitzCounterexampleMatrix 1‖ ≤ 2 * ((0 + δ) + δ) at hxy
    rw [hnorm_row] at hxy; linarith
  · exfalso; rw [dist_comm, dist_eq_norm] at hxy
    change ‖rowVec remarkZeroLipschitzCounterexampleMatrix 0 -
      rowVec remarkZeroLipschitzCounterexampleMatrix 1‖ ≤ 2 * ((0 + δ) + δ) at hxy
    rw [hnorm_row] at hxy; linarith
  · rfl

/-! ### 3. Concrete Non-Degenerate Intended-Domain Witnesses -/

/-- Witness 1: a strictly positive non-diagonal $2 \times 2$ matrix
$M = \begin{pmatrix} 3 & 1 \\ 1 & 3 \end{pmatrix}$ with distinct rows and columns, positive
coherence $\epsilon = 3/2$, and $1$-Lipschitz barycentric extensions under $L^1$ normalization. -/
def coherentWitnessMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 3 else 1

@[simp, grind =] theorem coherentWitnessMatrix_apply (i j : Fin 2) :
    coherentWitnessMatrix i j = if i = j then 3 else 1 := by rfl

/-- Every entry of `coherentWitnessMatrix` is strictly positive. -/
theorem coherentWitnessMatrix_pos (i j : Fin 2) : 0 < coherentWitnessMatrix i j := by
  rw [coherentWitnessMatrix_apply]; split_ifs <;> norm_num

/-- `coherentWitnessMatrix` is an admissible matrix. -/
theorem isAdmissibleMatrix_coherentWitnessMatrix : IsAdmissibleMatrix coherentWitnessMatrix := by
  refine ⟨fun i j ↦ le_of_lt (coherentWitnessMatrix_pos i j), ?_, ?_⟩
  · rw [hasNoZeroRows_iff]; exact fun i ↦ ⟨0, ne_of_gt (coherentWitnessMatrix_pos i 0)⟩
  · rw [hasNoZeroCols_iff]; exact fun j ↦ ⟨0, ne_of_gt (coherentWitnessMatrix_pos 0 j)⟩

/-- The two rows of `coherentWitnessMatrix` are distinct. -/
theorem rowVec_coherentWitnessMatrix_zero_ne_one :
    rowVec coherentWitnessMatrix 0 ≠ rowVec coherentWitnessMatrix 1 := by
  intro h
  have h0 : rowVec coherentWitnessMatrix 0 0 = rowVec coherentWitnessMatrix 1 0 := by rw [h]
  rw [rowVec_apply, rowVec_apply, coherentWitnessMatrix_apply, coherentWitnessMatrix_apply] at h0
  norm_num at h0

/-- The two columns of `coherentWitnessMatrix` are distinct. -/
theorem colVec_coherentWitnessMatrix_zero_ne_one :
    colVec coherentWitnessMatrix 0 ≠ colVec coherentWitnessMatrix 1 := by
  intro h
  have h0 : colVec coherentWitnessMatrix 0 0 = colVec coherentWitnessMatrix 1 0 := by rw [h]
  rw [colVec_apply, colVec_apply, coherentWitnessMatrix_apply, coherentWitnessMatrix_apply] at h0
  norm_num at h0

/-- By symmetry of `coherentWitnessMatrix`, its $i$-th column vector equals its $i$-th row
vector. -/
theorem colVec_coherentWitnessMatrix (i : Fin 2) :
    colVec coherentWitnessMatrix i = rowVec coherentWitnessMatrix i := by
  ext j
  rw [colVec_apply, rowVec_apply, coherentWitnessMatrix_apply, coherentWitnessMatrix_apply]
  simp [eq_comm]

/-- Each row of `coherentWitnessMatrix` has $L^1$ sum equal to $4$. -/
theorem sum_rowVec_coherentWitnessMatrix (i : Fin 2) :
    ∑ k : Fin 2, rowVec coherentWitnessMatrix i k = 4 := by
  rw [Fin.sum_univ_two, rowVec_apply, rowVec_apply,
    coherentWitnessMatrix_apply, coherentWitnessMatrix_apply]
  fin_cases i <;> norm_num

/-- Closed form of the row weights of `coherentWitnessMatrix` under $L^1$ normalization. -/
theorem rowWeightMatrix_coherentWitnessMatrix_apply (i j : Fin 2) :
    rowWeightMatrix coherentWitnessMatrix (l1NormalizationKernel 2) i j =
      if i = j then 3 / 4 else 1 / 4 := by
  rw [rowWeightMatrix_apply, l1NormalizationKernel_apply, sum_rowVec_coherentWitnessMatrix,
    rowVec_apply, coherentWitnessMatrix_apply]
  split_ifs <;> ring

/-- By symmetry, the column weight matrix of `coherentWitnessMatrix` under $L^1$ normalization
equals its row weight matrix. -/
theorem colWeightMatrix_coherentWitnessMatrix :
    colWeightMatrix coherentWitnessMatrix (l1NormalizationKernel 2) =
      rowWeightMatrix coherentWitnessMatrix (l1NormalizationKernel 2) := by
  ext j i; rw [colWeightMatrix_apply, rowWeightMatrix_apply, colVec_coherentWitnessMatrix]

/-- Closed form of the row barycenter of `coherentWitnessMatrix` under $L^1$ normalization:
$\phi(r_i)_k = 5/2$ if $i = k$ and $3/2$ if $i \neq k$. -/
theorem rowBarycenter_coherentWitnessMatrix_apply (i k : Fin 2) :
    rowBarycenter coherentWitnessMatrix (l1NormalizationKernel 2) i k =
      if i = k then 5 / 2 else 3 / 2 := by
  rw [rowBarycenter_apply, Matrix.mul_apply, Fin.sum_univ_two,
    rowWeightMatrix_coherentWitnessMatrix_apply, rowWeightMatrix_coherentWitnessMatrix_apply,
    Matrix.transpose_apply, Matrix.transpose_apply,
    coherentWitnessMatrix_apply, coherentWitnessMatrix_apply]
  fin_cases i <;> fin_cases k <;> norm_num

/-- By symmetry, the column barycenter of `coherentWitnessMatrix` equals its row barycenter. -/
theorem colBarycenter_coherentWitnessMatrix (j : Fin 2) :
    colBarycenter coherentWitnessMatrix (l1NormalizationKernel 2) j =
      rowBarycenter coherentWitnessMatrix (l1NormalizationKernel 2) j := by
  rw [colBarycenter_def, rowBarycenter_def, colWeightMatrix_coherentWitnessMatrix]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_); rw [colVec_coherentWitnessMatrix]

/-- Affine representation of the row barycenter of `coherentWitnessMatrix`:
$\phi(r_i) = \frac{1}{2} r_i + (1, 1)$. -/
theorem rowBarycenter_coherentWitnessMatrix_eq_half_smul_add (i : Fin 2) :
    rowBarycenter coherentWitnessMatrix (l1NormalizationKernel 2) i =
      (1 / 2 : ℝ) • rowVec coherentWitnessMatrix i + WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)) := by
  ext k
  change rowBarycenter coherentWitnessMatrix (l1NormalizationKernel 2) i k =
    (1 / 2 : ℝ) * rowVec coherentWitnessMatrix i k + 1
  rw [rowBarycenter_coherentWitnessMatrix_apply, rowVec_apply, coherentWitnessMatrix_apply]
  split_ifs <;> norm_num

private theorem sq_norm_fin_two (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _)),
    Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private theorem sq_norm_rowBarycenter_sub_colVec_coherentWitnessMatrix (i j : Fin 2) :
    ‖rowBarycenter coherentWitnessMatrix (l1NormalizationKernel 2) i -
      colVec coherentWitnessMatrix j‖ ^ 2 = if i = j then 1 / 2 else 9 / 2 := by
  rw [sq_norm_fin_two]
  change (rowBarycenter coherentWitnessMatrix (l1NormalizationKernel 2) i 0 -
      colVec coherentWitnessMatrix j 0) ^ 2 +
    (rowBarycenter coherentWitnessMatrix (l1NormalizationKernel 2) i 1 -
      colVec coherentWitnessMatrix j 1) ^ 2 = if i = j then 1 / 2 else 9 / 2
  rw [rowBarycenter_coherentWitnessMatrix_apply, rowBarycenter_coherentWitnessMatrix_apply,
    colVec_apply, colVec_apply, coherentWitnessMatrix_apply, coherentWitnessMatrix_apply]
  fin_cases i <;> fin_cases j <;> norm_num

/-- Every row of `coherentWitnessMatrix` has exact Fréchet variance $3/2$ under $L^1$
normalization. -/
theorem rowFrechetVar_coherentWitnessMatrix (i : Fin 2) :
    rowFrechetVar coherentWitnessMatrix (l1NormalizationKernel 2) i = 3 / 2 := by
  rw [rowFrechetVar_def, Fin.sum_univ_two,
    rowWeightMatrix_coherentWitnessMatrix_apply, rowWeightMatrix_coherentWitnessMatrix_apply,
    sq_norm_rowBarycenter_sub_colVec_coherentWitnessMatrix,
    sq_norm_rowBarycenter_sub_colVec_coherentWitnessMatrix]
  fin_cases i <;> norm_num

/-- Every column of `coherentWitnessMatrix` has exact Fréchet variance $3/2$ under $L^1$
normalization. -/
theorem colFrechetVar_coherentWitnessMatrix (j : Fin 2) :
    colFrechetVar coherentWitnessMatrix (l1NormalizationKernel 2) j = 3 / 2 := by
  rw [colFrechetVar_def, ← rowFrechetVar_coherentWitnessMatrix j, rowFrechetVar_def,
    colWeightMatrix_coherentWitnessMatrix, colBarycenter_coherentWitnessMatrix]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_); rw [colVec_coherentWitnessMatrix]

/-- Every row of `coherentWitnessMatrix` has exact covering $3/2$ under $L^1$ normalization. -/
theorem rowCovering_coherentWitnessMatrix (i : Fin 2) :
    rowCovering coherentWitnessMatrix (l1NormalizationKernel 2) (l1NormalizationKernel 2) i =
      3 / 2 := by
  have hterm : ∀ j : Fin 2,
      ‖rowVec coherentWitnessMatrix i -
        colBarycenter coherentWitnessMatrix (l1NormalizationKernel 2) j‖ ^ 2 =
        if j = i then 1 / 2 else 9 / 2 := fun j ↦ by
    rw [colBarycenter_coherentWitnessMatrix, ← colVec_coherentWitnessMatrix i, norm_sub_rev,
      sq_norm_rowBarycenter_sub_colVec_coherentWitnessMatrix]
  rw [rowCovering_def, Fin.sum_univ_two,
    rowWeightMatrix_coherentWitnessMatrix_apply, rowWeightMatrix_coherentWitnessMatrix_apply,
    hterm 0, hterm 1]
  fin_cases i <;> norm_num

/-- Every column of `coherentWitnessMatrix` has exact covering $3/2$ under $L^1$ normalization. -/
theorem colCovering_coherentWitnessMatrix (j : Fin 2) :
    colCovering coherentWitnessMatrix (l1NormalizationKernel 2) (l1NormalizationKernel 2) j =
      3 / 2 := by
  rw [colCovering_def, ← rowCovering_coherentWitnessMatrix j, rowCovering_def,
    colWeightMatrix_coherentWitnessMatrix, colVec_coherentWitnessMatrix]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_); rw [colBarycenter_coherentWitnessMatrix]

/-- `coherentWitnessMatrix` is $(3/2)$-coherent under $L^1$ normalization. -/
theorem isEpsCoherent_coherentWitnessMatrix :
    IsEpsCoherent coherentWitnessMatrix
      (l1NormalizationKernel 2) (l1NormalizationKernel 2) (3 / 2) :=
  ⟨⟨fun i ↦ le_of_eq (rowFrechetVar_coherentWitnessMatrix i),
    fun j ↦ le_of_eq (colFrechetVar_coherentWitnessMatrix j)⟩,
   ⟨fun i ↦ le_of_eq (rowCovering_coherentWitnessMatrix i),
    fun j ↦ le_of_eq (colCovering_coherentWitnessMatrix j)⟩⟩

/-- The linearly extended barycentric maps of `coherentWitnessMatrix` under $L^1$ normalization are
$(1/2)$-Lipschitz, and hence $1$-Lipschitz. -/
theorem isBarycentricOneLipschitz_coherentWitnessMatrix :
    IsBarycentricOneLipschitz coherentWitnessMatrix
      (l1NormalizationKernel 2) (l1NormalizationKernel 2) := by
  have hphi : ∀ α₁ : Fin 2 → ℝ, IsProbVec α₁ → ∀ α₂ : Fin 2 → ℝ, IsProbVec α₂ →
      phiLinearExt coherentWitnessMatrix (l1NormalizationKernel 2) α₁ -
        phiLinearExt coherentWitnessMatrix (l1NormalizationKernel 2) α₂ =
      (1 / 2 : ℝ) •
        ((∑ i : Fin 2, α₁ i • rowVec coherentWitnessMatrix i) -
          ∑ i : Fin 2, α₂ i • rowVec coherentWitnessMatrix i) := by
    intro α₁ hα₁ α₂ hα₂
    simp_rw [phiLinearExt_def, rowBarycenter_coherentWitnessMatrix_eq_half_smul_add, smul_add,
      Finset.sum_add_distrib, ← Finset.sum_smul, hα₁.2, hα₂.2, add_sub_add_right_eq_sub,
      smul_comm _ (1 / 2 : ℝ), ← Finset.smul_sum, smul_sub]
  refine ⟨fun α₁ hα₁ α₂ hα₂ ↦ ?_, fun β₁ hβ₁ β₂ hβ₂ ↦ ?_⟩
  · rw [hphi α₁ hα₁ α₂ hα₂, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    linarith [norm_nonneg ((∑ i : Fin 2, α₁ i • rowVec coherentWitnessMatrix i) -
      ∑ i : Fin 2, α₂ i • rowVec coherentWitnessMatrix i)]
  · have hpsi : psiLinearExt coherentWitnessMatrix (l1NormalizationKernel 2) =
        phiLinearExt coherentWitnessMatrix (l1NormalizationKernel 2) := by
      ext β k; simp_rw [psiLinearExt_def, phiLinearExt_def, colBarycenter_coherentWitnessMatrix]
    simp_rw [hpsi, colVec_coherentWitnessMatrix]
    rw [hphi β₁ hβ₁ β₂ hβ₂, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    linarith [norm_nonneg ((∑ j : Fin 2, β₁ j • rowVec coherentWitnessMatrix j) -
      ∑ j : Fin 2, β₂ j • rowVec coherentWitnessMatrix j)]

/-- Joint non-vacuity corollary: the row and column Vietoris--Rips filtrations of
`coherentWitnessMatrix` are $(3/2)^{1/2}$-interleaved. -/
theorem areInterleaved_coherentWitnessMatrix :
    AreInterleaved
      (finsetVietorisRipsFiltration (rowFinset coherentWitnessMatrix))
      (finsetVietorisRipsFiltration (colFinset coherentWitnessMatrix))
      (Real.sqrt (3 / 2)) :=
  coherent_vietorisRips_areInterleaved isAdmissibleMatrix_coherentWitnessMatrix
    isEpsCoherent_coherentWitnessMatrix isBarycentricOneLipschitz_coherentWitnessMatrix

/-- Joint non-vacuity corollary for Proposition E.1: under the 2D
softmax kernel, the row barycenter map of `coherentWitnessMatrix` satisfies the derived Lipschitz
bound with $L_{\sigma_R} = \sqrt{2}/2$. -/
theorem softmax_rowBarycenter_lipschitz_coherentWitnessMatrix (i₁ i₂ : Fin 2) :
    ‖rowBarycenter coherentWitnessMatrix (softmaxNormalizationKernel 2) i₁ -
      rowBarycenter coherentWitnessMatrix (softmaxNormalizationKernel 2) i₂‖ ≤
      ((Real.sqrt 2 / 2) * maxColNorm coherentWitnessMatrix) *
        ‖rowVec coherentWitnessMatrix i₁ - rowVec coherentWitnessMatrix i₂‖ :=
  norm_rowBarycenter_sub_le_of_kernelLipschitz isAdmissibleMatrix_coherentWitnessMatrix
    isKernelL2ToL1Lipschitz_softmax_two i₁ i₂

/-- Witness 2: the $n \times n$ identity matrix $I_n$ is admissible for any $n \ge 1$. -/
theorem isAdmissibleMatrix_one : IsAdmissibleMatrix (1 : Matrix (Fin n) (Fin n) ℝ) := by
  refine ⟨fun i j ↦ ?_, ?_, ?_⟩
  · simp only [Matrix.one_apply]; split_ifs <;> norm_num
  · rw [hasNoZeroRows_iff]; exact fun i ↦ ⟨i, by simp⟩
  · rw [hasNoZeroCols_iff]; exact fun j ↦ ⟨j, by simp⟩

@[simp] theorem colVec_one (i : Fin n) :
    colVec (1 : Matrix (Fin n) (Fin n) ℝ) i = rowVec (1 : Matrix (Fin n) (Fin n) ℝ) i := by
  ext j; rw [colVec_apply, rowVec_apply, Matrix.one_apply, Matrix.one_apply]; simp [eq_comm]

theorem sum_rowVec_one (i : Fin n) :
    ∑ k : Fin n, rowVec (1 : Matrix (Fin n) (Fin n) ℝ) i k = 1 := by
  simp_rw [rowVec_apply, Matrix.one_apply]; simp

@[simp] theorem rowWeightMatrix_one :
    rowWeightMatrix (1 : Matrix (Fin n) (Fin n) ℝ) (l1NormalizationKernel n) = 1 := by
  ext i j
  rw [rowWeightMatrix_apply, l1NormalizationKernel_apply, sum_rowVec_one, div_one, rowVec_apply]

@[simp] theorem colWeightMatrix_one :
    colWeightMatrix (1 : Matrix (Fin n) (Fin n) ℝ) (l1NormalizationKernel n) = 1 := by
  ext j i
  rw [colWeightMatrix_apply, colVec_one, l1NormalizationKernel_apply, sum_rowVec_one, div_one,
    rowVec_apply]

@[simp] theorem rowBarycenter_one (i : Fin n) :
    rowBarycenter (1 : Matrix (Fin n) (Fin n) ℝ) (l1NormalizationKernel n) i =
      rowVec (1 : Matrix (Fin n) (Fin n) ℝ) i := by
  ext k; simp [rowBarycenter_apply]

@[simp] theorem colBarycenter_one (j : Fin n) :
    colBarycenter (1 : Matrix (Fin n) (Fin n) ℝ) (l1NormalizationKernel n) j =
      colVec (1 : Matrix (Fin n) (Fin n) ℝ) j := by
  ext k; simp [colBarycenter_apply]

/-- Every row of the identity matrix $I_n$ has zero Fréchet variance under $L^1$ normalization. -/
@[simp] theorem rowFrechetVar_one_eq_zero (i : Fin n) :
    rowFrechetVar (1 : Matrix (Fin n) (Fin n) ℝ) (l1NormalizationKernel n) i = 0 := by
  rw [rowFrechetVar_def]
  refine Finset.sum_eq_zero (fun j _ ↦ ?_)
  rw [rowWeightMatrix_one, rowBarycenter_one, ← colVec_one i, Matrix.one_apply]
  split_ifs with h
  · subst h; simp
  · simp

/-- Every column of the identity matrix $I_n$ has zero Fréchet variance under $L^1$
normalization. -/
@[simp] theorem colFrechetVar_one_eq_zero (j : Fin n) :
    colFrechetVar (1 : Matrix (Fin n) (Fin n) ℝ) (l1NormalizationKernel n) j = 0 := by
  rw [colFrechetVar_def]
  refine Finset.sum_eq_zero (fun i _ ↦ ?_)
  rw [colWeightMatrix_one, colBarycenter_one, colVec_one j, Matrix.one_apply]
  split_ifs with h
  · subst h; simp
  · simp

/-- Every row of the identity matrix $I_n$ has zero covering under $L^1$ normalization. -/
@[simp] theorem rowCovering_one_eq_zero (i : Fin n) :
    rowCovering (1 : Matrix (Fin n) (Fin n) ℝ)
      (l1NormalizationKernel n) (l1NormalizationKernel n) i = 0 := by
  rw [rowCovering_def]
  refine Finset.sum_eq_zero (fun j _ ↦ ?_)
  rw [rowWeightMatrix_one, colBarycenter_one, colVec_one j, Matrix.one_apply]
  split_ifs with h
  · subst h; simp
  · simp

/-- Every column of the identity matrix $I_n$ has zero covering under $L^1$ normalization. -/
@[simp] theorem colCovering_one_eq_zero (j : Fin n) :
    colCovering (1 : Matrix (Fin n) (Fin n) ℝ)
      (l1NormalizationKernel n) (l1NormalizationKernel n) j = 0 := by
  rw [colCovering_def]
  refine Finset.sum_eq_zero (fun i _ ↦ ?_)
  rw [colWeightMatrix_one, rowBarycenter_one, ← colVec_one i, Matrix.one_apply]
  split_ifs with h
  · subst h; simp
  · simp

/-- The identity matrix $I_n$ is $0$-coherent under $L^1$ normalization. -/
theorem isEpsCoherent_one :
    IsEpsCoherent (1 : Matrix (Fin n) (Fin n) ℝ)
      (l1NormalizationKernel n) (l1NormalizationKernel n) 0 :=
  ⟨⟨fun _ ↦ by simp, fun _ ↦ by simp⟩, ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩⟩

/-- The linearly extended barycentric maps of $I_n$ under $L^1$ normalization are the identity on
convex combinations, and hence $1$-Lipschitz. -/
theorem isBarycentricOneLipschitz_one :
    IsBarycentricOneLipschitz (1 : Matrix (Fin n) (Fin n) ℝ)
      (l1NormalizationKernel n) (l1NormalizationKernel n) := by
  refine ⟨fun α₁ _ α₂ _ ↦ ?_, fun β₁ _ β₂ _ ↦ ?_⟩
  · simp_rw [phiLinearExt_def, rowBarycenter_one, one_mul, le_rfl]
  · simp_rw [psiLinearExt_def, colBarycenter_one, colVec_one, one_mul, le_rfl]

/-- The row and column Vietoris--Rips filtrations of the identity matrix $I_n$ ($n \ge 1$) are
$0$-interleaved. -/
theorem areInterleaved_one [NeZero n] :
    AreInterleaved
      (finsetVietorisRipsFiltration (rowFinset (1 : Matrix (Fin n) (Fin n) ℝ)))
      (finsetVietorisRipsFiltration (colFinset (1 : Matrix (Fin n) (Fin n) ℝ)))
      0 := by
  simpa using coherent_vietorisRips_areInterleaved (m := n) (n := n)
    isAdmissibleMatrix_one isEpsCoherent_one isBarycentricOneLipschitz_one

end Papers.arxiv_2606_02841

end
