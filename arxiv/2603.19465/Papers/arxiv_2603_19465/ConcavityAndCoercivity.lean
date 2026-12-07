module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keith Rush,
   "Global Convergence of Multiplicative Updates for the Matrix Mechanism:
   A Collaborative Proof with Gemini 3", arXiv:2603.19465 (v2),
   https://arxiv.org/abs/2603.19465. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2603_19465.Defs

import PaperLib.InformationTheory.QuantumEntropy.FidelityVariational
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.PosDef

/-!
# Continuity, Strict Concavity, and Coercivity of the Potential Function

Regularity, strict concavity on the positive orthant, and `ℓ¹` coercivity with compact-box
maximizer existence for the matrix mechanism potential `potentialJ` and multiplicative update
`phiMap` from Sections 1 and 2.1 of Keith Rush, *"Global Convergence of Multiplicative Updates for
the Matrix Mechanism: A Collaborative Proof with Gemini 3"* (`arXiv:2603.19465v2`):

- **Continuity**: `Papers.arxiv_2603_19465.continuous_phiMap`,
  `Papers.arxiv_2603_19465.continuous_potentialJ`,
  `Papers.arxiv_2603_19465.continuousOn_psiMap`.
- **Strict concavity (Lemma 2)**:
  `Papers.arxiv_2603_19465.strictConcaveOn_trace_sqrt_posDef`,
  `Papers.arxiv_2603_19465.strictConcaveOn_potentialJ`,
  `Papers.arxiv_2603_19465.concaveOn_potentialJ`.
- **Coercivity & compact-box maximizer existence**:
  `Papers.arxiv_2603_19465.potentialJ_le_of_nonneg`,
  `Papers.arxiv_2603_19465.potentialJ_le_of_nonneg_l1`,
  `Papers.arxiv_2603_19465.tendsto_potentialJ_atBot`,
  `Papers.arxiv_2603_19465.tendsto_potentialJ_atBot_l1`,
  `Papers.arxiv_2603_19465.exists_isMaxOn_potentialJ`.

## Source correspondence

- `main.tex`:
  - Section 2.1, Lemma 2 (Strict concavity): `strictConcaveOn_trace_sqrt_posDef`,
    `strictConcaveOn_potentialJ`, `concaveOn_potentialJ`.
  - Section 2.1, Lemma 3 (Coercivity & compact-box maximizer existence): `potentialJ_le_of_nonneg`,
    `potentialJ_le_of_nonneg_l1`, `tendsto_potentialJ_atBot`, `tendsto_potentialJ_atBot_l1`,
    `exists_isMaxOn_potentialJ`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Matrix Topology
open scoped MatrixOrder ComplexOrder

namespace Papers.arxiv_2603_19465

section Continuity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
private lemma continuous_diagonal_sqrt :
    Continuous (fun v : ι → ℝ ↦ Matrix.diagonal (fun i ↦ Real.sqrt (v i))) := by
  refine continuous_matrix fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq]
    exact Real.continuous_sqrt.comp (continuous_apply i)
  · simp only [Matrix.diagonal_apply_ne _ hij]
    exact continuous_const

private lemma cfc_sqrt_eq_cfc_real {A : Matrix ι ι ℝ} (hA : 0 ≤ A) :
    CFC.sqrt A = cfc Real.sqrt A := by
  have hspec : spectrum ℝ A ⊆ {x : ℝ | 0 ≤ x} :=
    (Matrix.posSemidef_iff_isHermitian_and_spectrum_nonneg.mp hA.posSemidef).2
  rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ A]
  refine cfc_congr fun x hx ↦ ?_
  have hx0 : 0 ≤ x := hspec hx
  simp [Real.toNNReal_of_nonneg hx0]

private lemma sandwich_posSemidef {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (v : ι → ℝ) :
    (Matrix.diagonal (fun i ↦ Real.sqrt (v i)) * M *
      Matrix.diagonal (fun i ↦ Real.sqrt (v i))).PosSemidef := by
  have hDt : (Matrix.diagonal (fun i ↦ Real.sqrt (v i)))ᴴ =
      Matrix.diagonal (fun i ↦ Real.sqrt (v i)) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose]
  simpa only [hDt] using
    hM.mul_mul_conjTranspose_same (Matrix.diagonal (fun i ↦ Real.sqrt (v i)))

private lemma continuous_cfc_sqrt_sandwich {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    Continuous (fun v : ι → ℝ ↦ CFC.sqrt (Matrix.diagonal (fun i ↦ Real.sqrt (v i)) * M *
      Matrix.diagonal (fun i ↦ Real.sqrt (v i)))) := by
  have hsand : Continuous (fun v : ι → ℝ ↦ Matrix.diagonal (fun i ↦ Real.sqrt (v i)) * M *
      Matrix.diagonal (fun i ↦ Real.sqrt (v i))) :=
    (continuous_diagonal_sqrt.mul continuous_const).mul continuous_diagonal_sqrt
  have hcfc : Continuous (fun v : ι → ℝ ↦ cfc Real.sqrt
      (Matrix.diagonal (fun i ↦ Real.sqrt (v i)) * M *
        Matrix.diagonal (fun i ↦ Real.sqrt (v i)))) :=
    (TauCeti.continuousOn_matrix_cfc (n := ι) (𝕜 := ℝ) Real.continuous_sqrt).comp_continuous
      hsand fun v ↦ (sandwich_posSemidef hM v).isHermitian
  refine hcfc.congr fun v ↦ ?_
  exact (cfc_sqrt_eq_cfc_real (sandwich_posSemidef hM v).nonneg).symm

/-- For positive semidefinite `M`, the map `phiMap M : (ι → ℝ) → (ι → ℝ)` is continuous
everywhere. -/
theorem continuous_phiMap {M : Matrix ι ι ℝ} (hM : M.PosSemidef) : Continuous (phiMap M) := by
  refine continuous_pi fun i ↦ ?_
  simp only [phiMap_apply]
  exact (continuous_apply i).comp ((continuous_apply i).comp (continuous_cfc_sqrt_sandwich hM))

/-- For positive semidefinite `M`, the potential function `potentialJ M : (ι → ℝ) → ℝ` is
continuous everywhere. -/
theorem continuous_potentialJ {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    Continuous (potentialJ M) := by
  have htr : Continuous (fun A : Matrix ι ι ℝ ↦ A.trace) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    fun_prop
  have h1 : Continuous (fun v : ι → ℝ ↦ 2 * (CFC.sqrt (Matrix.diagonal (fun i ↦ Real.sqrt (v i)) *
      M * Matrix.diagonal (fun i ↦ Real.sqrt (v i)))).trace) :=
    continuous_const.mul (htr.comp (continuous_cfc_sqrt_sandwich hM))
  have h2 : Continuous (fun v : ι → ℝ ↦ ∑ i, v i) := by fun_prop
  have hdef : potentialJ M = fun v ↦ 2 * (CFC.sqrt (Matrix.diagonal (fun i ↦ Real.sqrt (v i)) *
      M * Matrix.diagonal (fun i ↦ Real.sqrt (v i)))).trace - ∑ i, v i :=
    funext (potentialJ_def M)
  rw [hdef]
  exact h1.sub h2

/-- For positive semidefinite `M`, the jump map `psiMap M` is continuous on vectors with nonzero
coordinates (in particular on the positive orthant `ℝ_{++}^ι`). -/
theorem continuousOn_psiMap {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    ContinuousOn (psiMap M) {v : ι → ℝ | ∀ i, v i ≠ 0} := by
  refine continuousOn_pi.mpr fun i ↦ ?_
  have hnum : ContinuousOn (fun v : ι → ℝ ↦ (phiMap M v i) ^ 2) {v : ι → ℝ | ∀ i, v i ≠ 0} :=
    (((continuous_apply i).comp (continuous_phiMap hM)).pow 2).continuousOn
  have hden : ContinuousOn (fun v : ι → ℝ ↦ v i) {v : ι → ℝ | ∀ i, v i ≠ 0} :=
    (continuous_apply i).continuousOn
  exact (hnum.div hden fun _ hv ↦ hv i).congr fun _ _ ↦ by rw [psiMap_apply]; rfl

end Continuity

section StrictConcavity

private lemma convex_posDef_selfAdjoint {ι : Type*} :
    Convex ℝ {A : selfAdjoint (Matrix ι ι ℝ) | (A : Matrix ι ι ℝ).PosDef} := by
  intro A hA B hB a b ha hb hab
  change ((a • A + b • B : selfAdjoint (Matrix ι ι ℝ)) : Matrix ι ι ℝ).PosDef
  have hcoe : ((a • A + b • B : selfAdjoint (Matrix ι ι ℝ)) : Matrix ι ι ℝ) =
      a • (A : Matrix ι ι ℝ) + b • (B : Matrix ι ι ℝ) := rfl
  rw [hcoe]
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [zero_add] at hab
    rw [hab, zero_smul, zero_add, one_smul]
    exact hB
  · exact (hA.smul ha_pos).add_posSemidef (hB.posSemidef.smul hb)

/-- **Strict concavity of `X ↦ Tr(X^{1/2})` on the real positive definite cone**:
for distinct `A, B ≻ 0` in `selfAdjoint (Matrix ι ι ℝ)` and `a, b > 0` with `a + b = 1`,
`a * Tr(A^{1/2}) + b * Tr(B^{1/2}) < Tr((a • A + b • B)^{1/2})`. -/
theorem strictConcaveOn_trace_sqrt_posDef {ι : Type*} [Fintype ι] :
    StrictConcaveOn ℝ {A : selfAdjoint (Matrix ι ι ℝ) | (A : Matrix ι ι ℝ).PosDef}
      (fun A ↦ have := Classical.decEq ι; (CFC.sqrt (A : Matrix ι ι ℝ)).trace) := by
  refine ⟨convex_posDef_selfAdjoint, fun A hA B hB hne a b ha hb hab ↦ ?_⟩
  have hne' : (A : Matrix ι ι ℝ) ≠ (B : Matrix ι ι ℝ) := fun h ↦ hne (Subtype.ext h)
  have hcoe : ((a • A + b • B : selfAdjoint (Matrix ι ι ℝ)) : Matrix ι ι ℝ) =
      a • (A : Matrix ι ι ℝ) + b • (B : Matrix ι ι ℝ) := rfl
  have hsc := (Matrix.strictConcaveOn_re_trace_cfc_sqrt (m := ι) (𝕜 := ℝ)).2
    hA.posSemidef hB.posSemidef hne' ha hb hab
  dsimp only
  rw [hcoe]
  simpa only [RCLike.re_to_real] using hsc

private lemma convex_posOrthant {ι : Type*} : Convex ℝ {v : ι → ℝ | ∀ i, 0 < v i} := by
  intro v hv w hw a b ha hb hab i
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [zero_add] at hab
    simpa [hab] using hw i
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos (hv i)) (mul_nonneg hb (hw i).le)

private lemma convex_nonnegOrthant {ι : Type*} : Convex ℝ {v : ι → ℝ | ∀ i, 0 ≤ v i} := by
  intro v hv w hw a b ha hb _ i
  exact add_nonneg (mul_nonneg ha (hv i)) (mul_nonneg hb (hw i))

private lemma isSelfAdjoint_conj_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.IsHermitian) (v : ι → ℝ) :
    IsSelfAdjoint (S * Matrix.diagonal v * S) := by
  rw [← isHermitian_iff_isSelfAdjoint, Matrix.IsHermitian,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.diagonal_transpose, ← Matrix.conjTranspose_eq_transpose_of_trivial, hS.eq,
    Matrix.mul_assoc]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Lemma 2 (Strict concavity of `J`)**:
for a symmetric positive definite matrix `M ≻ 0`, `potentialJ M` is strictly concave on the positive
orthant `ℝ_{++}^ι = {v : ι → ℝ | ∀ i, 0 < v i}`. -/
theorem strictConcaveOn_potentialJ {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    StrictConcaveOn ℝ {v : ι → ℝ | ∀ i, 0 < v i} (potentialJ M) := by
  let S : Matrix ι ι ℝ := CFC.sqrt M
  have hS : S.PosDef := by
    simpa only [S, CFC.sqrt_eq_rpow] using hM.rpow_posDef (1 / 2 : ℝ)
  have hS_herm : S.IsHermitian := hS.isHermitian
  let L : (ι → ℝ) →ₗ[ℝ] selfAdjoint (Matrix ι ι ℝ) :=
    { toFun := fun v ↦ ⟨S * Matrix.diagonal v * S, isSelfAdjoint_conj_diag hS_herm v⟩
      map_add' := fun v w ↦ Subtype.ext (by
        have hdiag : Matrix.diagonal (v + w) = Matrix.diagonal v + Matrix.diagonal w :=
          (Matrix.diagonal_add v w).symm
        change S * Matrix.diagonal (v + w) * S =
          S * Matrix.diagonal v * S + S * Matrix.diagonal w * S
        rw [hdiag, Matrix.mul_add, Matrix.add_mul])
      map_smul' := fun r v ↦ Subtype.ext (by
        change S * Matrix.diagonal (r • v) * S = r • (S * Matrix.diagonal v * S)
        rw [Matrix.diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]) }
  have hL_inj : Function.Injective L := fun v w hvw ↦ by
    have hmat : S * Matrix.diagonal v * S = S * Matrix.diagonal w * S := congrArg Subtype.val hvw
    have hdiag : Matrix.diagonal v = Matrix.diagonal w := by
      have h1 := hS.isUnit.mul_left_cancel
        (by simpa only [Matrix.mul_assoc] using hmat)
      exact hS.isUnit.mul_right_cancel h1
    ext i
    simpa only [Matrix.diagonal_apply_eq] using congrFun (congrFun hdiag i) i
  have hL_posDef : ∀ {v : ι → ℝ}, (∀ i, 0 < v i) → ((L v : selfAdjoint (Matrix ι ι ℝ)) :
      Matrix ι ι ℝ).PosDef := fun {v} hv ↦ by
    have hD : (Matrix.diagonal v).PosDef := Matrix.PosDef.diagonal hv
    simpa only [L, LinearMap.coe_mk, AddHom.coe_mk, hS_herm.eq] using
      hD.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hS.isUnit)
  have htr_strict : StrictConcaveOn ℝ {v : ι → ℝ | ∀ i, 0 < v i}
      (fun v ↦ (CFC.sqrt (Matrix.diagonal (fun i ↦ Real.sqrt (v i)) * M *
        Matrix.diagonal (fun i ↦ Real.sqrt (v i)))).trace) := by
    refine ⟨convex_posOrthant, fun v hv w hw hvw a b ha hb hab ↦ ?_⟩
    have h1 := trace_sqrt_diag_mul_diag_eq_trace_sqrt_mul_diag_mul hM.posSemidef
      (fun i ↦ (hv i).le)
    have h2 := trace_sqrt_diag_mul_diag_eq_trace_sqrt_mul_diag_mul hM.posSemidef
      (fun i ↦ (hw i).le)
    have h3 := trace_sqrt_diag_mul_diag_eq_trace_sqrt_mul_diag_mul hM.posSemidef
      (fun i ↦ (convex_posOrthant hv hw ha.le hb.le hab i).le)
    dsimp only
    rw [h1, h2, h3]
    have hsc := strictConcaveOn_trace_sqrt_posDef.2 (hL_posDef hv) (hL_posDef hw)
      (fun heq ↦ hvw (hL_inj heq)) ha hb hab
    have hmap : ((a • L v + b • L w : selfAdjoint (Matrix ι ι ℝ)) : Matrix ι ι ℝ) =
        (L (a • v + b • w) : Matrix ι ι ℝ) := by
      rw [← map_smul, ← map_smul, ← map_add]
    change a • (CFC.sqrt (L v : Matrix ι ι ℝ)).trace +
        b • (CFC.sqrt (L w : Matrix ι ι ℝ)).trace <
      (CFC.sqrt (L (a • v + b • w) : Matrix ι ι ℝ)).trace
    rw [← hmap]
    exact hsc
  have hlin : ConvexOn ℝ {v : ι → ℝ | ∀ i, 0 < v i} (fun v : ι → ℝ ↦ ∑ i, v i) := by
    refine ⟨convex_posOrthant, fun v _ w _ a b _ _ _ ↦ ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact le_of_eq (Finset.sum_congr rfl fun i _ ↦ by ring)
  have h2tr : StrictConcaveOn ℝ {v : ι → ℝ | ∀ i, 0 < v i}
      (fun v ↦ 2 * (CFC.sqrt (Matrix.diagonal (fun i ↦ Real.sqrt (v i)) * M *
        Matrix.diagonal (fun i ↦ Real.sqrt (v i)))).trace) := by
    refine ⟨convex_posOrthant, fun v hv w hw hvw a b ha hb hab ↦ ?_⟩
    dsimp only
    have hlt := htr_strict.2 hv hw hvw ha hb hab
    simp only [smul_eq_mul] at hlt ⊢
    linarith
  exact (h2tr.sub_convexOn hlin).congr fun v _ ↦ by simp [potentialJ_def]

/-- For symmetric positive definite `M ≻ 0`, `potentialJ M` is concave on the nonnegative orthant
`ℝ_+^ι = {v : ι → ℝ | ∀ i, 0 ≤ v i}`. -/
theorem concaveOn_potentialJ {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    ConcaveOn ℝ {v : ι → ℝ | ∀ i, 0 ≤ v i} (potentialJ M) := by
  refine ⟨convex_nonnegOrthant, fun v hv w hw a b ha hb hab ↦ ?_⟩
  let g : ℝ → ℝ := fun ε ↦ potentialJ M (a • (v + fun _ : ι ↦ ε) + b • (w + fun _ : ι ↦ ε)) -
    (a * potentialJ M (v + fun _ : ι ↦ ε) + b * potentialJ M (w + fun _ : ι ↦ ε))
  have hg_cont : Continuous g := by
    have hc := continuous_potentialJ hM.posSemidef
    have h1 : Continuous (fun ε : ℝ ↦ v + fun _ : ι ↦ ε) := by fun_prop
    have h2 : Continuous (fun ε : ℝ ↦ w + fun _ : ι ↦ ε) := by fun_prop
    exact (hc.comp (by fun_prop)).sub
      ((continuous_const.mul (hc.comp h1)).add (continuous_const.mul (hc.comp h2)))
  have hg_nonneg : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 ≤ g ε := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hvε : ∀ i, 0 < (v + fun _ : ι ↦ ε) i := fun i ↦ add_pos_of_nonneg_of_pos (hv i) hε
    have hwε : ∀ i, 0 < (w + fun _ : ι ↦ ε) i := fun i ↦ add_pos_of_nonneg_of_pos (hw i) hε
    have hle := (strictConcaveOn_potentialJ hM).concaveOn.2 hvε hwε ha hb hab
    simp only [smul_eq_mul] at hle
    exact sub_nonneg.mpr hle
  have h0 := ge_of_tendsto (hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hg_nonneg
  have hv0 : v + (fun _ : ι ↦ (0 : ℝ)) = v := by ext i; simp
  have hw0 : w + (fun _ : ι ↦ (0 : ℝ)) = w := by ext i; simp
  dsimp only [g] at h0
  rw [hv0, hw0, sub_nonneg] at h0
  exact h0

end StrictConcavity

section CoercivityAndMaximizer

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma frobenius_sqrt_mul_diagonal_sq {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) :
    open scoped Matrix.Norms.Frobenius in
    ‖CFC.sqrt M * Matrix.diagonal (fun i ↦ Real.sqrt (v i))‖ ^ 2 = ∑ i, M i i * v i := by
  open scoped Matrix.Norms.Frobenius in
  have hSt : (CFC.sqrt M)ᵀ = CFC.sqrt M := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq
  rw [Matrix.frobenius_norm_sq_eq_trace_transpose_mul_self, Matrix.transpose_mul,
    Matrix.diagonal_transpose, hSt, Matrix.mul_assoc, ← Matrix.mul_assoc (CFC.sqrt M) (CFC.sqrt M),
    CFC.sqrt_mul_sqrt_self M hM.nonneg, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  rw [← Matrix.mul_assoc, diagonal_sqrt_mul_diagonal_sqrt hv]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma potentialJ_le_sqrt_sum {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (C : ℝ)
    (hC : ∀ i, M i i ≤ C) {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) :
    potentialJ M v ≤ 2 * Real.sqrt ((Fintype.card ι : ℝ) * C * ∑ i, v i) - ∑ i, v i := by
  open scoped Matrix.Norms.Frobenius in
  have hnuc := Matrix.nuclearNorm_le_sqrt_mul_frobeniusNorm
    (CFC.sqrt M * Matrix.diagonal (fun i ↦ Real.sqrt (v i)))
  rw [min_self] at hnuc
  have hfrob_sq : ‖CFC.sqrt M * Matrix.diagonal (fun i ↦ Real.sqrt (v i))‖ ^ 2 ≤
      C * ∑ i, v i := by
    rw [frobenius_sqrt_mul_diagonal_sq hM hv, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hC i) (hv i)
  have hfrob : ‖CFC.sqrt M * Matrix.diagonal (fun i ↦ Real.sqrt (v i))‖ ≤
      Real.sqrt (C * ∑ i, v i) := Real.le_sqrt_of_sq_le hfrob_sq
  have hsum_nn : 0 ≤ ∑ i, v i := Finset.sum_nonneg fun i _ ↦ hv i
  have hmul : (CFC.sqrt M * Matrix.diagonal (fun i ↦ Real.sqrt (v i))).nuclearNorm ≤
      Real.sqrt ((Fintype.card ι : ℝ) * C * ∑ i, v i) := by
    calc (CFC.sqrt M * Matrix.diagonal (fun i ↦ Real.sqrt (v i))).nuclearNorm
        ≤ Real.sqrt (Fintype.card ι : ℕ) *
            ‖CFC.sqrt M * Matrix.diagonal (fun i ↦ Real.sqrt (v i))‖ := hnuc
      _ ≤ Real.sqrt (Fintype.card ι : ℝ) * Real.sqrt (C * ∑ i, v i) :=
          mul_le_mul_of_nonneg_left hfrob (Real.sqrt_nonneg _)
      _ = Real.sqrt ((Fintype.card ι : ℝ) * C * ∑ i, v i) := by
          rw [← Real.sqrt_mul (Nat.cast_nonneg _), mul_assoc]
  rw [potentialJ_eq_two_mul_nuclearNorm_sub_sum hM v]
  linarith

/-- **Lemma 3 (Coercivity bound on `ℝ_+^ι`)**: for `M ≽ 0`, `Nonempty ι`, and `v ≥ 0`,
`J(v) ≤ 2 * √(N * (max_i M_{ii}) * ∑ i, v_i) - ∑ i, v_i`. -/
theorem potentialJ_le_of_nonneg {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {v : ι → ℝ}
    (hv : ∀ i, 0 ≤ v i) (hne : Nonempty ι) :
    let mMax : ℝ := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hne) (fun i ↦ M i i)
    potentialJ M v ≤ 2 * Real.sqrt ((Fintype.card ι : ℝ) * mMax * ∑ i, v i) - ∑ i, v i := by
  intro mMax
  exact potentialJ_le_sqrt_sum hM mMax
    (fun i ↦ Finset.le_sup' (fun j ↦ M j j) (Finset.mem_univ i)) hv

/-- **Lemma 3 (`ℓ¹` coercivity bound on `ℝ_+^ι`)**: for `M ≽ 0`, `Nonempty ι`, and `v ≥ 0`,
`J(v) ≤ 2 * √(N * (max_i M_{ii}) * ‖v‖₁) - ‖v‖₁` where `‖v‖₁ = ∑ i, |v_i|`. -/
theorem potentialJ_le_of_nonneg_l1 {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {v : ι → ℝ}
    (hv : ∀ i, 0 ≤ v i) (hne : Nonempty ι) :
    let mMax : ℝ := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr hne) (fun i ↦ M i i)
    potentialJ M v ≤
      2 * Real.sqrt ((Fintype.card ι : ℝ) * mMax * ∑ i, |v i|) - ∑ i, |v i| := by
  have habs : (∑ i, |v i|) = ∑ i, v i :=
    Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hv i)
  intro mMax
  rw [habs]
  exact potentialJ_le_of_nonneg hM hv hne

/-- **Lemma 3 (Coercivity)**: on the nonnegative orthant `ℝ_+^ι`, `J(v) → -∞` as
`∑ i, v_i → ∞`. -/
theorem tendsto_potentialJ_atBot {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    Tendsto (fun v : {v : ι → ℝ // ∀ i, 0 ≤ v i} ↦ potentialJ M v.1)
      (Filter.comap (fun v ↦ ∑ i, v.1 i) atTop) atBot := by
  let C : ℝ := ∑ i : ι, M i i
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ hM.diag_nonneg
  have hCi : ∀ i, M i i ≤ C := fun i ↦
    Finset.single_le_sum (fun j _ ↦ hM.diag_nonneg (i := j)) (Finset.mem_univ i)
  have h1d : Tendsto (fun s : ℝ ↦ 2 * Real.sqrt ((Fintype.card ι : ℝ) * C * s) - s)
      atTop atBot := by
    rw [tendsto_atBot]
    intro b
    let K : ℝ := (Fintype.card ι : ℝ) * C
    have hK0 : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) hC0
    refine eventually_atTop.mpr ⟨(2 * Real.sqrt K + Real.sqrt (|b| + 1)) ^ 2 + 1, fun s hs ↦ ?_⟩
    have hs_pos : 0 < s := by
      linarith [sq_nonneg (2 * Real.sqrt K + Real.sqrt (|b| + 1))]
    have hrt_gt : 2 * Real.sqrt K + Real.sqrt (|b| + 1) < Real.sqrt s := by
      refine Real.lt_sqrt_of_sq_lt ?_
      linarith
    have hdiff : Real.sqrt (|b| + 1) < Real.sqrt s - 2 * Real.sqrt K := by linarith
    have hmul_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs_pos
    have hsq : |b| + 1 ≤ Real.sqrt s * (Real.sqrt s - 2 * Real.sqrt K) := by
      have h1 : Real.sqrt (|b| + 1) ≤ Real.sqrt s := by
        have := Real.sqrt_nonneg K
        linarith
      calc |b| + 1 = Real.sqrt (|b| + 1) * Real.sqrt (|b| + 1) :=
            (Real.mul_self_sqrt (by positivity)).symm
        _ ≤ Real.sqrt s * (Real.sqrt s - 2 * Real.sqrt K) :=
            mul_le_mul h1 hdiff.le (Real.sqrt_nonneg _) hmul_pos.le
    have hrewrite : 2 * Real.sqrt (K * s) - s =
        -(Real.sqrt s * (Real.sqrt s - 2 * Real.sqrt K)) := by
      rw [Real.sqrt_mul hK0 s]
      have hss := Real.mul_self_sqrt hs_pos.le
      ring_nf
      nlinarith [hss]
    rw [hrewrite]
    linarith [neg_abs_le b]
  refine tendsto_atBot_mono (fun v ↦ ?_) (h1d.comp tendsto_comap)
  exact potentialJ_le_sqrt_sum hM C hCi v.2

/-- **Lemma 3 (`ℓ¹` coercivity)**: on the nonnegative orthant `ℝ_+^ι`, `J(v) → -∞` as the
`ℓ¹` norm `‖v‖₁ = ∑ i, |v_i| → ∞`. -/
theorem tendsto_potentialJ_atBot_l1 {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    Tendsto (fun v : {v : ι → ℝ // ∀ i, 0 ≤ v i} ↦ potentialJ M v.1)
      (Filter.comap (fun v ↦ ∑ i, |v.1 i|) atTop) atBot := by
  have hfun : (fun v : {v : ι → ℝ // ∀ i, 0 ≤ v i} ↦ ∑ i, |v.1 i|) =
      (fun v : {v : ι → ℝ // ∀ i, 0 ≤ v i} ↦ ∑ i, v.1 i) :=
    funext fun v ↦ Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (v.2 i)
  rw [hfun]
  exact tendsto_potentialJ_atBot hM

/-- Existence of a global maximizer of `potentialJ M` over the nonnegative orthant `ℝ_+^ι` for
every positive semidefinite matrix `M`. -/
theorem exists_isMaxOn_potentialJ {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    ∃ v : ι → ℝ, (∀ i, 0 ≤ v i) ∧ IsMaxOn (potentialJ M) {w | ∀ i, 0 ≤ w i} v := by
  let C : ℝ := ∑ i : ι, M i i
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ hM.diag_nonneg
  have hCi : ∀ i, M i i ≤ C := fun i ↦
    Finset.single_le_sum (fun j _ ↦ hM.diag_nonneg (i := j)) (Finset.mem_univ i)
  let R : ℝ := 4 * ((Fintype.card ι : ℝ) * C) + 1
  have hR : 0 < R := by positivity
  let K : Set (ι → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) R
  have hK_comp : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hK_ne : K.Nonempty := ⟨0, fun _ _ ↦ ⟨le_rfl, hR.le⟩⟩
  obtain ⟨v, hvK, hvMax⟩ := hK_comp.exists_isMaxOn hK_ne (continuous_potentialJ hM).continuousOn
  have hv_nn : ∀ i, 0 ≤ v i := fun i ↦ (hvK i (Set.mem_univ i)).1
  have h0K : (0 : ι → ℝ) ∈ K := fun _ _ ↦ ⟨le_rfl, hR.le⟩
  have hJ0 : potentialJ M 0 = 0 := by simp [potentialJ_def]
  refine ⟨v, hv_nn, fun w hw ↦ ?_⟩
  by_cases hwK : w ∈ K
  · exact hvMax hwK
  · have hex : ∃ i₀, R < w i₀ := by
      by_contra! hle
      exact hwK fun i _ ↦ ⟨hw i, hle i⟩
    obtain ⟨i₀, hi₀⟩ := hex
    have hsum_gt : R < ∑ i, w i :=
      lt_of_lt_of_le hi₀ (Finset.single_le_sum (fun i _ ↦ hw i) (Finset.mem_univ i₀))
    have hbound := potentialJ_le_sqrt_sum hM C hCi hw
    have hsum_nn : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ ↦ hw i
    have hlt_sq : (2 * Real.sqrt ((Fintype.card ι : ℝ) * C * ∑ i, w i)) ^ 2 < (∑ i, w i) ^ 2 := by
      have hK_mul : 4 * ((Fintype.card ι : ℝ) * C) < ∑ i, w i := by linarith
      have hnn : 0 ≤ (Fintype.card ι : ℝ) * C * ∑ i, w i :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC0) hsum_nn
      calc (2 * Real.sqrt ((Fintype.card ι : ℝ) * C * ∑ i, w i)) ^ 2
          = 4 * ((Fintype.card ι : ℝ) * C * ∑ i, w i) := by
            rw [mul_pow, Real.sq_sqrt hnn]; norm_num
        _ = (4 * ((Fintype.card ι : ℝ) * C)) * ∑ i, w i := by ring
        _ < (∑ i, w i) * ∑ i, w i := mul_lt_mul_of_pos_right hK_mul (by linarith)
        _ = (∑ i, w i) ^ 2 := (sq _).symm
    have hlt : 2 * Real.sqrt ((Fintype.card ι : ℝ) * C * ∑ i, w i) < ∑ i, w i :=
      lt_of_pow_lt_pow_left₀ 2 hsum_nn hlt_sq
    have hJw : potentialJ M w ≤ 0 := by linarith
    exact hJw.trans (hJ0 ▸ hvMax h0K)

end CoercivityAndMaximizer

end Papers.arxiv_2603_19465

end
