module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismail Belgacem, "A Bias-Corrected Weighted
   Logistic Model for Gene Regulatory Networks: Functional Equivalence with the
   Product-of-Logistics and Comparison with Weighted-Sum Formulations", arXiv:2606.04709,
   https://arxiv.org/abs/2606.04709. Original paper copyright (c) 2026 Ismail Belgacem, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2606_04709.StructuralLimits

/-!
# Shared Critical-Point Equilibria and Global Contractive Convergence (§6.1)

Formalization of the dynamical Jacobians, shared critical-point equilibrium theorem
(`thm:shared_equilibrium`), and global `ℓ^∞`-contractive uniqueness corollary (`cor:global_unique`)
from Section 6.1 of Ismail Belgacem, *A Bias-Corrected Weighted Logistic Model for Gene Regulatory
Networks: Functional Equivalence with the Product-of-Logistics and Comparison with Weighted-Sum
Formulations* (`arXiv:2606.04709`).

## Main declarations

- **Jacobian matrices & linearizations**:
  `RegulatoryNetwork.prodJacobian`, `RegulatoryNetwork.bcwJacobian`,
  `RegulatoryNetwork.slopeRatioDiag`, `RegulatoryNetwork.degradationDiag`,
  `RegulatoryNetwork.prodJacobian_apply`, `RegulatoryNetwork.bcwJacobian_apply`,
  `RegulatoryNetwork.hasFDerivAt_prodVecField_matrix`,
  `RegulatoryNetwork.hasFDerivAt_bcwVecField_matrix`,
  `RegulatoryNetwork.slopeRatioDiagCLM_opNorm_le`.
- **Shared critical-point equilibria (`thm:shared_equilibrium`)**:
  `RegulatoryNetwork.prodReg_canonicalEquilibrium`,
  `RegulatoryNetwork.bcwReg_canonicalEquilibrium`,
  `RegulatoryNetwork.prodVecField_canonicalEquilibrium`,
  `RegulatoryNetwork.bcwVecField_canonicalEquilibrium`,
  `RegulatoryNetwork.thm_shared_equilibrium`,
  `RegulatoryNetwork.canonicalEquilibrium_mem_invariantBox`,
  `RegulatoryNetwork.isSelfConsistent_withθ_canonicalEquilibrium`.
- **Global `ℓ^∞` contraction & uniqueness (`cor:global_unique`)**:
  `RegulatoryNetwork.contractionRate`, `RegulatoryNetwork.contractionRate_le`,
  `RegulatoryNetwork.contractionRate_pos`,
  `RegulatoryNetwork.prod_contraction_on_Ici`, `RegulatoryNetwork.bcw_contraction_on_Ici`,
  `RegulatoryNetwork.prod_eq_canonicalEquilibrium_of_vecField_eq_zero`,
  `RegulatoryNetwork.bcw_eq_canonicalEquilibrium_of_vecField_eq_zero`,
  `RegulatoryNetwork.cor_global_unique`.

## Source correspondence

From `journal_paper.tex` (`arXiv:2606.04709`):

- Section 6.1, Theorem 4, Eq. (47)–(50) (`journal_paper.tex:2069–2110`):
  `RegulatoryNetwork.thm_shared_equilibrium`,
  `RegulatoryNetwork.prodVecField_canonicalEquilibrium`,
  `RegulatoryNetwork.bcwVecField_canonicalEquilibrium`.
- Corollary 6, Eq. (51)–(54) (`journal_paper.tex:2123–2188`):
  `RegulatoryNetwork.contractionRate`, `RegulatoryNetwork.prod_contraction_on_Ici`,
  `RegulatoryNetwork.bcw_contraction_on_Ici`, `RegulatoryNetwork.cor_global_unique`.

## Formalization Notes

None.
-/

public section

open Filter Function Set
open scoped BigOperators ContDiff NNReal Topology

namespace Papers.arxiv_2606_04709

namespace RegulatoryNetwork

/-! ### 1. Dynamical Jacobians and Diagonal Scaling Matrices -/

section Jacobians

variable {n : ℕ} (G : RegulatoryNetwork n)

/-- Product-of-logistics Jacobian matrix `J^{prod}(x)` with `(i, l)` entry
`∂_{x_l} F_i^{prod}(x)`. -/
@[nolint defsWithUnderscore]
noncomputable def prodJacobian (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i l ↦ (fderiv ℝ (fun y ↦ G.prodVecField y i) x) (Pi.single l 1)

/-- Bias-corrected weighted Jacobian matrix `J^{bcw}(x)` with `(i, l)` entry
`∂_{x_l} F_i^{bcw}(x)`. -/
@[nolint defsWithUnderscore]
noncomputable def bcwJacobian (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i l ↦ (fderiv ℝ (fun y ↦ G.bcwVecField y i) x) (Pi.single l 1)

/-- Diagonal slope-ratio matrix `D = diag(2 - 2^{1 - m_i})`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def slopeRatioDiag : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i ↦ slopeRatio (G.inDegree i)

/-- Diagonal degradation matrix `Γ = diag(γ_1, ..., γ_n)`. -/
@[expose, nolint defsWithUnderscore]
def degradationDiag : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal G.γ

lemma slopeRatioDiag_def :
    G.slopeRatioDiag = Matrix.diagonal fun i ↦ slopeRatio (G.inDegree i) := rfl

lemma degradationDiag_def : G.degradationDiag = Matrix.diagonal G.γ := rfl

/-- Entrywise expansion of `prodJacobian`:
`J^{prod}_{il}(x) = κ_i ∂_{x_l} f_i^{prod}(x) - γ_i δ_{il}`. -/
theorem prodJacobian_apply (x : Fin n → ℝ) (i l : Fin n) :
    G.prodJacobian x i l =
      G.κ i * (fderiv ℝ (G.prodReg i) x) (Pi.single l 1) - if i = l then G.γ i else 0 := by
  classical
  have h1 : HasFDerivAt (fun y ↦ G.κ i * G.prodReg i y)
      (G.κ i • fderiv ℝ (G.prodReg i) x) x :=
    ((G.contDiff_prodReg i (k := (1 : ℕ∞))).differentiable (by simp) x).hasFDerivAt.const_mul
      (G.κ i)
  have h2 : HasFDerivAt (fun y : Fin n → ℝ ↦ G.γ i * y i)
      (G.γ i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) x := by
    simpa [smul_eq_mul] using
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt.const_mul
        (G.γ i))
  have hsub : HasFDerivAt (fun y ↦ G.prodVecField y i)
      (G.κ i • fderiv ℝ (G.prodReg i) x -
        G.γ i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) x :=
    (h1.sub h2).congr_of_eventuallyEq (.of_forall fun y ↦ (G.prodVecField_apply y i).symm)
  rw [prodJacobian, Matrix.of_apply, hsub.fderiv]
  simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  congr 1
  rcases eq_or_ne i l with rfl | hne
  · simp
  · simp [hne]

/-- Entrywise expansion of `bcwJacobian`:
`J^{bcw}_{il}(x) = κ_i ∂_{x_l} f_i^{wgt,bc}(x) - γ_i δ_{il}`. -/
theorem bcwJacobian_apply (x : Fin n → ℝ) (i l : Fin n) :
    G.bcwJacobian x i l =
      G.κ i * (fderiv ℝ (G.bcwReg i) x) (Pi.single l 1) - if i = l then G.γ i else 0 := by
  classical
  rw [bcwJacobian, Matrix.of_apply, (G.hasFDerivAt_bcwVecField_coord i x).fderiv,
    G.fderiv_bcwReg_apply_single i l x]
  simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, Pi.smul_apply,
    FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  have hsum : (∑ j : Fin n, G.w i j * (Pi.single l (1 : ℝ) : Fin n → ℝ) j) = G.w i l := by
    rw [Finset.sum_eq_single l]
    · simp
    · intro j _ hjl; simp [Pi.single_eq_of_ne hjl]
    · intro h; exact absurd (Finset.mem_univ l) h
  rw [hsum]
  rcases eq_or_ne i l with rfl | hne
  · simp [mul_assoc, mul_left_comm, mul_comm]
  · simp [hne, mul_assoc, mul_left_comm, mul_comm]

/-- Matrix Fréchet derivative of `prodVecField` at `x`. -/
theorem hasFDerivAt_prodVecField_matrix (x : Fin n → ℝ) :
    HasFDerivAt G.prodVecField
      (LinearMap.toContinuousLinearMap (G.prodJacobian x).mulVecLin) x := by
  classical
  have hd : DifferentiableAt ℝ G.prodVecField x :=
    (G.contDiff_prodVecField (k := (1 : ℕ∞))).differentiable (by simp) x
  refine hd.hasFDerivAt.congr_fderiv ?_
  ext v i
  have hv : v = ∑ l : Fin n, v l • (Pi.single l (1 : ℝ) : Fin n → ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hcoord : HasFDerivAt (fun y ↦ G.prodVecField y i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
        (fderiv ℝ G.prodVecField x)) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt.comp x
      hd.hasFDerivAt
  have hfi : (fderiv ℝ G.prodVecField x v) i = (fderiv ℝ (fun y ↦ G.prodVecField y i) x) v := by
    rw [hcoord.fderiv]; rfl
  rw [hfi]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, smul_eq_mul, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, prodJacobian, Matrix.of_apply]
  exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _

/-- Matrix Fréchet derivative of `bcwVecField` at `x`. -/
theorem hasFDerivAt_bcwVecField_matrix (x : Fin n → ℝ) :
    HasFDerivAt G.bcwVecField
      (LinearMap.toContinuousLinearMap (G.bcwJacobian x).mulVecLin) x := by
  classical
  have hd : DifferentiableAt ℝ G.bcwVecField x :=
    (G.contDiff_bcwVecField (k := (1 : ℕ∞))).differentiable (by simp) x
  refine hd.hasFDerivAt.congr_fderiv ?_
  ext v i
  have hv : v = ∑ l : Fin n, v l • (Pi.single l (1 : ℝ) : Fin n → ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hcoord : HasFDerivAt (fun y ↦ G.bcwVecField y i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
        (fderiv ℝ G.bcwVecField x)) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt.comp x
      hd.hasFDerivAt
  have hfi : (fderiv ℝ G.bcwVecField x v) i = (fderiv ℝ (fun y ↦ G.bcwVecField y i) x) v := by
    rw [hcoord.fderiv]; rfl
  rw [hfi]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, smul_eq_mul, LinearMap.coe_toContinuousLinearMap',
    Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, bcwJacobian, Matrix.of_apply]
  exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _

/-- Uniform operator-norm bound `‖D‖ ≤ 2` on `ℝ^n` (`prop:robustness_eq`, `eq:eq_dev_bound`). -/
theorem slopeRatioDiagCLM_opNorm_le (hm : ∀ i, 1 ≤ G.inDegree i) :
    ‖(LinearMap.toContinuousLinearMap G.slopeRatioDiag.mulVecLin :
      (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have hsr := slopeRatio_mem_Ico (hm i)
  have hvi : |v i| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v i
  simp only [LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, slopeRatioDiag_def,
    Matrix.mulVec_diagonal, Real.norm_eq_abs, abs_mul]
  calc |slopeRatio (G.inDegree i)| * |v i|
      ≤ 2 * |v i| := by
        gcongr; rw [abs_of_nonneg (by linarith [hsr.1])]; exact hsr.2.le
    _ ≤ 2 * ‖v‖ := by gcongr

end Jacobians

/-! ### 2. Shared Critical-Point Equilibria (`thm:shared_equilibrium`) -/

section SharedEquilibrium

variable {n : ℕ} (G : RegulatoryNetwork n)

/-- Under self-consistency, `prodReg i` evaluates to `(1 / 2) ^ m_i` at `canonicalEquilibrium`. -/
theorem prodReg_canonicalEquilibrium (hSC : G.IsSelfConsistent) (i : Fin n) :
    G.prodReg i G.canonicalEquilibrium = (1 / 2 : ℝ) ^ G.inDegree i :=
  G.prodReg_at_criticalPoint (G.isCriticalPointAt_canonicalEquilibrium hSC i)

/-- Under self-consistency, `m_i ≥ 1`, and `λ ≠ 0`, `bcwReg i` evaluates to `(1 / 2) ^ m_i` at
`canonicalEquilibrium`. -/
theorem bcwReg_canonicalEquilibrium (hSC : G.IsSelfConsistent) {i : Fin n}
    (hm : 1 ≤ G.inDegree i) (hlam : G.lam ≠ 0) :
    G.bcwReg i G.canonicalEquilibrium = (1 / 2 : ℝ) ^ G.inDegree i :=
  G.bcwReg_at_criticalPoint hm hlam (G.isCriticalPointAt_canonicalEquilibrium hSC i)

/-- Under self-consistency and `γ_i ≠ 0`, `canonicalEquilibrium` is an equilibrium of
`prodVecField`. -/
theorem prodVecField_canonicalEquilibrium (hSC : G.IsSelfConsistent) (hγ : ∀ i, G.γ i ≠ 0) :
    G.prodVecField G.canonicalEquilibrium = 0 := by
  ext i
  rw [Pi.zero_apply, prodVecField_apply, G.prodReg_canonicalEquilibrium hSC i,
    canonicalEquilibrium_apply]
  have h2ne : (2 : ℝ) ^ G.inDegree i ≠ 0 := by positivity
  rw [one_div, inv_pow]
  field_simp [hγ i, h2ne]
  ring

/-- Under self-consistency, `m_i ≥ 1`, `λ ≠ 0`, and `γ_i ≠ 0`, `canonicalEquilibrium` is an
equilibrium of `bcwVecField`. -/
theorem bcwVecField_canonicalEquilibrium (hSC : G.IsSelfConsistent) (hm : ∀ i, 1 ≤ G.inDegree i)
    (hlam : G.lam ≠ 0) (hγ : ∀ i, G.γ i ≠ 0) :
    G.bcwVecField G.canonicalEquilibrium = 0 := by
  ext i
  rw [Pi.zero_apply, bcwVecField_apply, G.bcwReg_canonicalEquilibrium hSC (hm i) hlam,
    canonicalEquilibrium_apply]
  have h2ne : (2 : ℝ) ^ G.inDegree i ≠ 0 := by positivity
  rw [one_div, inv_pow]
  field_simp [hγ i, h2ne]
  ring

/-- Shared critical-point equilibrium theorem (`thm:shared_equilibrium`): under critical-point
self-consistency, `m_i ≥ 1`, `λ ≠ 0`, and `γ_i ≠ 0`, `x^* = (κ_i / (γ_i 2^{m_i}))` is a
simultaneous equilibrium of both `prodVecField` and `bcwVecField`, with both regulatory outputs
equal to `(1 / 2) ^ m_i`. -/
theorem thm_shared_equilibrium (hSC : G.IsSelfConsistent) (hm : ∀ i, 1 ≤ G.inDegree i)
    (hlam : G.lam ≠ 0) (hγ : ∀ i, G.γ i ≠ 0) :
    G.prodVecField G.canonicalEquilibrium = 0 ∧
      G.bcwVecField G.canonicalEquilibrium = 0 ∧
      (∀ i, G.prodReg i G.canonicalEquilibrium = (1 / 2 : ℝ) ^ G.inDegree i ∧
        G.bcwReg i G.canonicalEquilibrium = (1 / 2 : ℝ) ^ G.inDegree i) :=
  ⟨G.prodVecField_canonicalEquilibrium hSC hγ,
    G.bcwVecField_canonicalEquilibrium hSC hm hlam hγ,
    fun i ↦ ⟨G.prodReg_canonicalEquilibrium hSC i, G.bcwReg_canonicalEquilibrium hSC (hm i) hlam⟩⟩

/-- Under `HasPosParams`, `canonicalEquilibrium` lies inside the positively invariant box
`∏_i [0, κ_i / γ_i]`. -/
theorem canonicalEquilibrium_mem_invariantBox (hpos : G.HasPosParams) :
    G.canonicalEquilibrium ∈ G.invariantBox := by
  obtain ⟨_, hκ, hγ, _⟩ := hpos
  intro i
  rw [canonicalEquilibrium_apply]
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ G.inDegree i := one_le_pow₀ (by norm_num)
  have hden_pos : 0 < G.γ i * (2 : ℝ) ^ G.inDegree i := mul_pos (hγ i) (by positivity)
  refine ⟨div_nonneg (hκ i).le hden_pos.le, ?_⟩
  exact div_le_div_of_nonneg_left (hκ i).le (hγ i) (le_mul_of_one_le_right (hγ i).le h2)

/-- Replacing thresholds with `θ^0_{ij} = x^*_j` always yields a self-consistent network. -/
theorem isSelfConsistent_withθ_canonicalEquilibrium :
    (G.withθ (Matrix.of fun _ j ↦ G.canonicalEquilibrium j)).IsSelfConsistent := by
  intro i j _
  simp [canonicalEquilibrium_apply]

end SharedEquilibrium

/-! ### 3. Global `ℓ^∞` Contraction and Uniqueness (`cor:global_unique`) -/

section Contraction

variable {n : ℕ} (G : RegulatoryNetwork n)

/-- Contraction margin `α = min_i (γ_i - κ_i λ m_i / 4)` (`cor:global_unique`,
`eq:contraction_rate`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def contractionRate [NeZero n] : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    fun i ↦ G.γ i - G.κ i * (G.lam * (G.inDegree i : ℝ) / 4)

lemma contractionRate_def [NeZero n] :
    G.contractionRate =
      Finset.univ.inf' Finset.univ_nonempty
        fun i ↦ G.γ i - G.κ i * (G.lam * (G.inDegree i : ℝ) / 4) := rfl

/-- For every gene `i`, `contractionRate ≤ γ_i - κ_i λ m_i / 4`. -/
theorem contractionRate_le [NeZero n] (i : Fin n) :
    G.contractionRate ≤ G.γ i - G.κ i * (G.lam * (G.inDegree i : ℝ) / 4) :=
  Finset.inf'_le (f := fun i ↦ G.γ i - G.κ i * (G.lam * (G.inDegree i : ℝ) / 4))
    (Finset.mem_univ i)

/-- Under `γ_i > κ_i λ m_i / 4` for all `i`, `contractionRate > 0`. -/
theorem contractionRate_pos [NeZero n]
    (hcontract : ∀ i, G.κ i * (G.lam * (G.inDegree i : ℝ) / 4) < G.γ i) :
    0 < G.contractionRate :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ sub_pos.mpr (hcontract i)

private lemma hasDerivWithinAt_left_nonneg_of_isMaxOn {ψ : ℝ → ℝ} {ψ' T t₀ : ℝ}
    (ht0 : 0 < t₀) (htT : t₀ ≤ T)
    (hderiv : HasDerivWithinAt ψ ψ' (Ici 0) t₀)
    (hmax : IsMaxOn ψ (Icc 0 T) t₀) : 0 ≤ ψ' := by
  have hsub : Icc 0 t₀ ⊆ Ici 0 := fun s hs ↦ hs.1
  have hderiv' : HasDerivWithinAt ψ ψ' (Iio t₀) t₀ := by
    have h1 : HasDerivWithinAt ψ ψ' (Icc 0 t₀) t₀ := hderiv.mono hsub
    have hnhds : Icc 0 t₀ ∈ 𝓝[<] t₀ := by
      have hIoo : Ioo 0 t₀ ∈ 𝓝[<] t₀ := Ioo_mem_nhdsLT ht0
      exact Filter.mem_of_superset hIoo Ioo_subset_Icc_self
    exact h1.mono_of_mem_nhdsWithin hnhds
  have htend : Tendsto (fun s ↦ (s - t₀)⁻¹ • (ψ s - ψ t₀)) (𝓝[<] t₀) (𝓝 ψ') :=
    hasDerivWithinAt_iff_tendsto_slope.mp hderiv' |>.mono_left
      (nhdsWithin_mono t₀ fun s hs ↦ ⟨hs, hs.ne⟩)
  have hev : ∀ᶠ s in 𝓝[<] t₀, 0 ≤ (s - t₀)⁻¹ • (ψ s - ψ t₀) := by
    filter_upwards [Ioo_mem_nhdsLT ht0] with s hs
    have hs_mem : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le.trans htT⟩
    have hψ_le : ψ s - ψ t₀ ≤ 0 := sub_nonpos.mpr (hmax hs_mem)
    have hinv_neg : (s - t₀)⁻¹ ≤ 0 := inv_nonpos.mpr (sub_nonpos.mpr hs.2.le)
    rw [smul_eq_mul]
    exact mul_nonneg_of_nonpos_of_nonpos hinv_neg hψ_le
  exact ge_of_tendsto htend hev

private lemma contraction_of_componentwise_bound [NeZero n]
    {v : (Fin n → ℝ) → (Fin n → ℝ)} {α : ℝ} (hα : 0 < α)
    (hbound : ∀ i x y, |v x i - v y i + G.γ i * (x i - y i)| ≤ (G.γ i - α) * ‖x - y‖)
    {x x' : ℝ → Fin n → ℝ}
    (hx : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (v (x t)) (Ici 0) t)
    (hx' : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x' (v (x' t)) (Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖x t - x' t‖ ≤ Real.exp (-α * t) * ‖x 0 - x' 0‖ := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  have hx_cont : ContinuousOn x (Icc 0 t) := fun s hs ↦
    (hx s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hx'_cont : ContinuousOn x' (Icc 0 t) := fun s hs ↦
    (hx' s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hnorm_cont : ContinuousOn (fun s ↦ ‖x s - x' s‖) (Icc 0 t) :=
    (hx_cont.sub hx'_cont).norm
  have hε_bound : ∀ ε ∈ Ioo (0 : ℝ) α,
      ‖x t - x' t‖ ≤ Real.exp (-(α - ε) * t) * ‖x 0 - x' 0‖ := by
    intro ε hε
    let φ : ℝ → ℝ := fun s ↦ Real.exp ((α - ε) * s) * ‖x s - x' s‖
    have hφ_cont : ContinuousOn φ (Icc 0 t) :=
      (Continuous.continuousOn (by fun_prop)).mul hnorm_cont
    obtain ⟨t₀, ht₀_mem, ht₀_max⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr ht_pos.le⟩ hφ_cont
    have hφ_le : φ t₀ ≤ φ 0 := by
      by_contra hlt
      push Not at hlt
      have ht0_pos : 0 < t₀ := by
        rcases eq_or_lt_of_le ht₀_mem.1 with rfl | hpos
        · exact absurd hlt (lt_irrefl _)
        · exact hpos
      have hφ0_nn : 0 ≤ φ 0 := by simp only [φ]; positivity
      have hφ_pos : 0 < φ t₀ := hφ0_nn.trans_lt hlt
      have hnorm_pos : 0 < ‖x t₀ - x' t₀‖ := by
        by_contra hle
        push Not at hle
        have hn0 : ‖x t₀ - x' t₀‖ = 0 := le_antisymm hle (norm_nonneg _)
        simp only [φ, hn0, mul_zero, lt_self_iff_false] at hφ_pos
      obtain ⟨i, _, _⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
        (fun j : Fin n ↦ |x t₀ j - x' t₀ j|)
      have hsup_eq : ‖x t₀ - x' t₀‖ = |x t₀ i - x' t₀ i| := by
        have hle1 : Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ |x t₀ j - x' t₀ j|) ≤
            ‖x t₀ - x' t₀‖ := Finset.sup'_le _ _ fun j _ ↦ by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm (x t₀ - x' t₀) j
        have hle2 : ‖x t₀ - x' t₀‖ ≤
            Finset.univ.sup' Finset.univ_nonempty (fun j : Fin n ↦ |x t₀ j - x' t₀ j|) := by
          rw [pi_norm_le_iff_of_nonneg (by
            have := Finset.le_sup' (fun j : Fin n ↦ |x t₀ j - x' t₀ j|) (Finset.mem_univ i)
            exact (abs_nonneg _).trans this)]
          intro j
          rw [Real.norm_eq_abs]
          exact Finset.le_sup' (fun k : Fin n ↦ |x t₀ k - x' t₀ k|) (Finset.mem_univ j)
        linarith [le_antisymm hle2 hle1]
      let sgn : ℝ := if 0 ≤ x t₀ i - x' t₀ i then 1 else -1
      have hsgn_abs : sgn * (x t₀ i - x' t₀ i) = |x t₀ i - x' t₀ i| := by
        dsimp [sgn]; split_ifs with h
        · rw [one_mul, abs_of_nonneg h]
        · rw [neg_one_mul, abs_of_neg (not_le.mp h)]
      have hsgn_le : ∀ z : ℝ, sgn * z ≤ |z| := fun z ↦ by
        dsimp [sgn]; split_ifs
        · rw [one_mul]; exact le_abs_self z
        · rw [neg_one_mul]; exact neg_le_abs z
      let ψ : ℝ → ℝ := fun s ↦ Real.exp ((α - ε) * s) * (sgn * (x s i - x' s i))
      have hψ_t0 : ψ t₀ = φ t₀ := by dsimp [ψ, φ]; rw [hsgn_abs, hsup_eq]
      have hψ_max : IsMaxOn ψ (Icc 0 t) t₀ := by
        intro s hs
        rw [hψ_t0]
        calc ψ s ≤ Real.exp ((α - ε) * s) * |x s i - x' s i| :=
              mul_le_mul_of_nonneg_left (hsgn_le _) (Real.exp_pos _).le
          _ ≤ Real.exp ((α - ε) * s) * ‖x s - x' s‖ := by
              gcongr
              simpa [Real.norm_eq_abs] using norm_le_pi_norm (x s - x' s) i
          _ = φ s := rfl
          _ ≤ φ t₀ := ht₀_max hs
      have hcoord : HasDerivWithinAt (fun s ↦ x s i - x' s i)
          (v (x t₀) i - v (x' t₀) i) (Ici 0) t₀ := by
        have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt
          |>.comp_hasDerivWithinAt t₀ (hx t₀ ht₀_mem.1))
        have h2 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt
          |>.comp_hasDerivWithinAt t₀ (hx' t₀ ht₀_mem.1))
        exact h1.sub h2
      have hexp_d : HasDerivWithinAt (fun s ↦ Real.exp ((α - ε) * s))
          (Real.exp ((α - ε) * t₀) * (α - ε)) (Ici 0) t₀ :=
        (((hasDerivAt_id t₀).const_mul (α - ε)).exp.hasDerivWithinAt).congr_deriv (by
          simp [mul_comm])
      let ψ' : ℝ := Real.exp ((α - ε) * t₀) * ((α - ε) * (sgn * (x t₀ i - x' t₀ i)) +
          sgn * (v (x t₀) i - v (x' t₀) i))
      have hψ_deriv : HasDerivWithinAt ψ ψ' (Ici 0) t₀ := by
        have hm := hexp_d.mul (hcoord.const_mul sgn)
        refine hm.congr_deriv ?_
        dsimp [ψ']; ring
      have hψ'_nn : 0 ≤ ψ' :=
        hasDerivWithinAt_left_nonneg_of_isMaxOn ht0_pos ht₀_mem.2 hψ_deriv hψ_max
      have hb := hsgn_le (v (x t₀) i - v (x' t₀) i + G.γ i * (x t₀ i - x' t₀ i)) |>.trans
        (hbound i (x t₀) (x' t₀))
      rw [hsup_eq] at hb
      have hb' : sgn * (v (x t₀) i - v (x' t₀) i) ≤
          (G.γ i - α) * |x t₀ i - x' t₀ i| - G.γ i * |x t₀ i - x' t₀ i| := by
        rw [← hsgn_abs] at hb ⊢
        linarith [show sgn * (v (x t₀) i - v (x' t₀) i + G.γ i * (x t₀ i - x' t₀ i)) =
          sgn * (v (x t₀) i - v (x' t₀) i) + G.γ i * (sgn * (x t₀ i - x' t₀ i)) by ring]
      have hlin : (α - ε) * (sgn * (x t₀ i - x' t₀ i)) + sgn * (v (x t₀) i - v (x' t₀) i) ≤
          -ε * |x t₀ i - x' t₀ i| := by
        rw [hsgn_abs]
        linarith
      have hneg_prod : ψ' < 0 := by
        dsimp [ψ']
        refine mul_neg_of_pos_of_neg (Real.exp_pos _) ?_
        have hpos_abs : 0 < |x t₀ i - x' t₀ i| := by rwa [← hsup_eq]
        nlinarith [hε.1]
      linarith
    have hφt : φ t ≤ φ 0 := (ht₀_max ⟨ht_pos.le, le_rfl⟩).trans hφ_le
    simp only [φ, mul_zero, Real.exp_zero, one_mul] at hφt
    calc ‖x t - x' t‖
        = Real.exp (-(α - ε) * t) * (Real.exp ((α - ε) * t) * ‖x t - x' t‖) := by
          rw [← mul_assoc, ← Real.exp_add, show -(α - ε) * t + (α - ε) * t = 0 by ring,
            Real.exp_zero, one_mul]
      _ ≤ Real.exp (-(α - ε) * t) * ‖x 0 - x' 0‖ :=
          mul_le_mul_of_nonneg_left hφt (Real.exp_pos _).le
  have htend : Tendsto (fun ε : ℝ ↦ Real.exp (-(α - ε) * t) * ‖x 0 - x' 0‖)
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp (-α * t) * ‖x 0 - x' 0‖)) := by
    have hcont : Continuous fun ε : ℝ ↦ Real.exp (-(α - ε) * t) * ‖x 0 - x' 0‖ := by fun_prop
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto htend (by
    filter_upwards [Ioo_mem_nhdsGT hα] with ε hε
    exact hε_bound ε hε)

/-- Global `ℓ^∞` contraction of `prodVecField` trajectories on `[0, ∞)` in the contractive
regime `γ_i > κ_i λ m_i / 4` (`cor:global_unique`, `eq:exponential_contraction`). -/
theorem prod_contraction_on_Ici [NeZero n] (hpos : G.HasPosParams)
    (hcontract : ∀ i, G.κ i * (G.lam * (G.inDegree i : ℝ) / 4) < G.γ i)
    {x x' : ℝ → Fin n → ℝ}
    (hx : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (G.prodVecField (x t)) (Ici 0) t)
    (hx' : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x' (G.prodVecField (x' t)) (Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖x t - x' t‖ ≤ Real.exp (-G.contractionRate * t) * ‖x 0 - x' 0‖ := by
  obtain ⟨hlam, hκ, _, _⟩ := hpos
  refine G.contraction_of_componentwise_bound (G.contractionRate_pos hcontract) ?_ hx hx' ht
  intro i y z
  rw [prodVecField_apply, prodVecField_apply,
    show G.κ i * G.prodReg i y - G.γ i * y i - (G.κ i * G.prodReg i z - G.γ i * z i) +
      G.γ i * (y i - z i) = G.κ i * (G.prodReg i y - G.prodReg i z) by ring,
    abs_mul, abs_of_pos (hκ i)]
  have hreg := G.abs_prodReg_sub_le i y z
  rw [abs_of_pos hlam] at hreg
  have hle : G.κ i * (G.lam * (G.inDegree i : ℝ) / 4) ≤ G.γ i - G.contractionRate := by
    linarith [G.contractionRate_le i]
  calc G.κ i * |G.prodReg i y - G.prodReg i z|
      ≤ G.κ i * ((G.lam / 4) * (G.inDegree i : ℝ) * ‖y - z‖) := mul_le_mul_of_nonneg_left hreg
        (hκ i).le
    _ = (G.κ i * (G.lam * (G.inDegree i : ℝ) / 4)) * ‖y - z‖ := by ring
    _ ≤ (G.γ i - G.contractionRate) * ‖y - z‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)

/-- Global `ℓ^∞` contraction of `bcwVecField` trajectories on `[0, ∞)` in the contractive
regime `γ_i > κ_i λ m_i / 4` (`cor:global_unique`, `eq:exponential_contraction`). -/
theorem bcw_contraction_on_Ici [NeZero n] (hpos : G.HasPosParams) (hunit : G.IsUnitMagnitude)
    (hcontract : ∀ i, G.κ i * (G.lam * (G.inDegree i : ℝ) / 4) < G.γ i)
    {x x' : ℝ → Fin n → ℝ}
    (hx : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (G.bcwVecField (x t)) (Ici 0) t)
    (hx' : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x' (G.bcwVecField (x' t)) (Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖x t - x' t‖ ≤ Real.exp (-G.contractionRate * t) * ‖x 0 - x' 0‖ := by
  obtain ⟨hlam, hκ, _, _⟩ := hpos
  refine G.contraction_of_componentwise_bound (G.contractionRate_pos hcontract) ?_ hx hx' ht
  intro i y z
  rw [bcwVecField_apply, bcwVecField_apply,
    show G.κ i * G.bcwReg i y - G.γ i * y i - (G.κ i * G.bcwReg i z - G.γ i * z i) +
      G.γ i * (y i - z i) = G.κ i * (G.bcwReg i y - G.bcwReg i z) by ring,
    abs_mul, abs_of_pos (hκ i)]
  have hreg := G.abs_bcwReg_sub_le i y z
  rw [abs_of_pos hlam, G.sum_abs_w_eq_inDegree hunit i] at hreg
  have hle : G.κ i * (G.lam * (G.inDegree i : ℝ) / 4) ≤ G.γ i - G.contractionRate := by
    linarith [G.contractionRate_le i]
  calc G.κ i * |G.bcwReg i y - G.bcwReg i z|
      ≤ G.κ i * ((G.lam / 4) * (G.inDegree i : ℝ) * ‖y - z‖) := mul_le_mul_of_nonneg_left hreg
        (hκ i).le
    _ = (G.κ i * (G.lam * (G.inDegree i : ℝ) / 4)) * ‖y - z‖ := by ring
    _ ≤ (G.γ i - G.contractionRate) * ‖y - z‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)

/-- Uniqueness of equilibrium for `prodVecField` in the self-consistent contractive regime. -/
theorem prod_eq_canonicalEquilibrium_of_vecField_eq_zero [NeZero n] (hpos : G.HasPosParams)
    (hSC : G.IsSelfConsistent)
    (hcontract : ∀ i, G.κ i * (G.lam * (G.inDegree i : ℝ) / 4) < G.γ i)
    {x : Fin n → ℝ} (hx : G.prodVecField x = 0) :
    x = G.canonicalEquilibrium := by
  have hα := G.contractionRate_pos hcontract
  have hγ : ∀ i, G.γ i ≠ 0 := fun i ↦ (hpos.2.2.1 i).ne'
  have hstar := G.prodVecField_canonicalEquilibrium hSC hγ
  have hbound : ∀ t ≥ (0 : ℝ), ‖x - G.canonicalEquilibrium‖ ≤
      Real.exp (-G.contractionRate * t) * ‖x - G.canonicalEquilibrium‖ := fun t ht ↦
    G.prod_contraction_on_Ici hpos hcontract
      (fun s _ ↦ (hasDerivWithinAt_const s (Ici 0) x).congr_deriv hx.symm)
      (fun s _ ↦ (hasDerivWithinAt_const s (Ici 0) G.canonicalEquilibrium).congr_deriv hstar.symm)
      ht
  have htend : Tendsto (fun t : ℝ ↦ Real.exp (-G.contractionRate * t) *
      ‖x - G.canonicalEquilibrium‖) atTop (𝓝 0) := by
    have hexp := Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hα))
    simpa [mul_comm] using hexp.mul_const ‖x - G.canonicalEquilibrium‖
  have hle0 : ‖x - G.canonicalEquilibrium‖ ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun t ↦ by
      by_cases ht : 0 ≤ t
      · exact hbound t ht
      · have : 1 ≤ Real.exp (-G.contractionRate * t) :=
          Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hα.le) (not_le.mp ht).le)
        nlinarith [norm_nonneg (x - G.canonicalEquilibrium)]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle0)

/-- Uniqueness of equilibrium for `bcwVecField` in the self-consistent contractive regime. -/
theorem bcw_eq_canonicalEquilibrium_of_vecField_eq_zero [NeZero n] (hpos : G.HasPosParams)
    (hunit : G.IsUnitMagnitude) (hm : ∀ i, 1 ≤ G.inDegree i) (hSC : G.IsSelfConsistent)
    (hcontract : ∀ i, G.κ i * (G.lam * (G.inDegree i : ℝ) / 4) < G.γ i)
    {x : Fin n → ℝ} (hx : G.bcwVecField x = 0) :
    x = G.canonicalEquilibrium := by
  have hα := G.contractionRate_pos hcontract
  have hγ : ∀ i, G.γ i ≠ 0 := fun i ↦ (hpos.2.2.1 i).ne'
  have hstar := G.bcwVecField_canonicalEquilibrium hSC hm hpos.1.ne' hγ
  have hbound : ∀ t ≥ (0 : ℝ), ‖x - G.canonicalEquilibrium‖ ≤
      Real.exp (-G.contractionRate * t) * ‖x - G.canonicalEquilibrium‖ := fun t ht ↦
    G.bcw_contraction_on_Ici hpos hunit hcontract
      (fun s _ ↦ (hasDerivWithinAt_const s (Ici 0) x).congr_deriv hx.symm)
      (fun s _ ↦ (hasDerivWithinAt_const s (Ici 0) G.canonicalEquilibrium).congr_deriv hstar.symm)
      ht
  have htend : Tendsto (fun t : ℝ ↦ Real.exp (-G.contractionRate * t) *
      ‖x - G.canonicalEquilibrium‖) atTop (𝓝 0) := by
    have hexp := Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hα))
    simpa [mul_comm] using hexp.mul_const ‖x - G.canonicalEquilibrium‖
  have hle0 : ‖x - G.canonicalEquilibrium‖ ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun t ↦ by
      by_cases ht : 0 ≤ t
      · exact hbound t ht
      · have : 1 ≤ Real.exp (-G.contractionRate * t) :=
          Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hα.le) (not_le.mp ht).le)
        nlinarith [norm_nonneg (x - G.canonicalEquilibrium)]
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle0)

/-- Global uniqueness and exponential convergence theorem (`cor:global_unique`): under
self-consistency, `HasPosParams`, `IsUnitMagnitude`, `m_i ≥ 1`, and `γ_i > κ_i λ m_i / 4`,
`α = G.contractionRate > 0`, both `prodVecField` and `bcwVecField` are globally `ℓ^∞`-contractive
on `[0, ∞)` at rate `α`, admit `x^* = G.canonicalEquilibrium` as the unique equilibrium, and every
solution converges exponentially to `x^*` at rate `α`. -/
theorem cor_global_unique [NeZero n] (hpos : G.HasPosParams) (hunit : G.IsUnitMagnitude)
    (hm : ∀ i, 1 ≤ G.inDegree i) (hSC : G.IsSelfConsistent)
    (hcontract : ∀ i, G.κ i * (G.lam * (G.inDegree i : ℝ) / 4) < G.γ i) :
    0 < G.contractionRate ∧
      (∀ {x x' : ℝ → Fin n → ℝ},
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (G.prodVecField (x t)) (Ici 0) t) →
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x' (G.prodVecField (x' t)) (Ici 0) t) →
        ∀ t ≥ (0 : ℝ), ‖x t - x' t‖ ≤ Real.exp (-G.contractionRate * t) * ‖x 0 - x' 0‖) ∧
      (∀ {x x' : ℝ → Fin n → ℝ},
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (G.bcwVecField (x t)) (Ici 0) t) →
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x' (G.bcwVecField (x' t)) (Ici 0) t) →
        ∀ t ≥ (0 : ℝ), ‖x t - x' t‖ ≤ Real.exp (-G.contractionRate * t) * ‖x 0 - x' 0‖) ∧
      (∀ x : Fin n → ℝ, G.prodVecField x = 0 ↔ x = G.canonicalEquilibrium) ∧
      (∀ x : Fin n → ℝ, G.bcwVecField x = 0 ↔ x = G.canonicalEquilibrium) ∧
      (∀ x₀ : Fin n → ℝ, ∀ t ≥ (0 : ℝ),
        ‖G.prodTrajectory x₀ t - G.canonicalEquilibrium‖ ≤
          Real.exp (-G.contractionRate * t) * ‖x₀ - G.canonicalEquilibrium‖ ∧
        ‖G.bcwTrajectory x₀ t - G.canonicalEquilibrium‖ ≤
          Real.exp (-G.contractionRate * t) * ‖x₀ - G.canonicalEquilibrium‖) ∧
      (∀ x₀ : Fin n → ℝ,
        Tendsto (G.prodTrajectory x₀) atTop (𝓝 G.canonicalEquilibrium) ∧
        Tendsto (G.bcwTrajectory x₀) atTop (𝓝 G.canonicalEquilibrium)) := by
  have hα := G.contractionRate_pos hcontract
  have hγ : ∀ i, G.γ i ≠ 0 := fun i ↦ (hpos.2.2.1 i).ne'
  have hp0 := G.prodVecField_canonicalEquilibrium hSC hγ
  have hb0 := G.bcwVecField_canonicalEquilibrium hSC hm hpos.1.ne' hγ
  have hdec : ∀ x₀ : Fin n → ℝ, ∀ t ≥ (0 : ℝ),
      ‖G.prodTrajectory x₀ t - G.canonicalEquilibrium‖ ≤
        Real.exp (-G.contractionRate * t) * ‖x₀ - G.canonicalEquilibrium‖ ∧
      ‖G.bcwTrajectory x₀ t - G.canonicalEquilibrium‖ ≤
        Real.exp (-G.contractionRate * t) * ‖x₀ - G.canonicalEquilibrium‖ := fun x₀ t ht ↦ by
    refine ⟨?_, ?_⟩
    · have := G.prod_contraction_on_Ici hpos hcontract
        (fun s _ ↦ (G.hasDerivAt_prodTrajectory x₀ s).hasDerivWithinAt)
        (fun s _ ↦ (hasDerivWithinAt_const s (Ici 0) G.canonicalEquilibrium).congr_deriv hp0.symm)
        ht
      simpa [prodTrajectory_zero] using this
    · have := G.bcw_contraction_on_Ici hpos hunit hcontract
        (fun s _ ↦ (G.hasDerivAt_bcwTrajectory x₀ s).hasDerivWithinAt)
        (fun s _ ↦ (hasDerivWithinAt_const s (Ici 0) G.canonicalEquilibrium).congr_deriv hb0.symm)
        ht
      simpa [bcwTrajectory_zero] using this
  refine ⟨hα,
    fun hx hx' _ ht ↦ G.prod_contraction_on_Ici hpos hcontract hx hx' ht,
    fun hx hx' _ ht ↦ G.bcw_contraction_on_Ici hpos hunit hcontract hx hx' ht,
    fun x ↦ ⟨G.prod_eq_canonicalEquilibrium_of_vecField_eq_zero hpos hSC hcontract,
      fun h ↦ h ▸ hp0⟩,
    fun x ↦ ⟨G.bcw_eq_canonicalEquilibrium_of_vecField_eq_zero hpos hunit hm hSC hcontract,
      fun h ↦ h ▸ hb0⟩,
    hdec, fun x₀ ↦ ?_⟩
  have hexp : Tendsto (fun t : ℝ ↦
      Real.exp (-G.contractionRate * t) * ‖x₀ - G.canonicalEquilibrium‖) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hα))
    simpa [mul_comm] using h.mul_const ‖x₀ - G.canonicalEquilibrium‖
  refine ⟨tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_ge_atTop 0 |>.mono fun t ht ↦ (hdec x₀ t ht).1) hexp),
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_ge_atTop 0 |>.mono fun t ht ↦ (hdec x₀ t ht).2) hexp)⟩

end Contraction

end RegulatoryNetwork

end Papers.arxiv_2606_04709
