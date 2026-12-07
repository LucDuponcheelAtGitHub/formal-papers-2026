module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmet M. Elbir, Abdulkadir Celik, Asmaa
   Abdallah, Ahmed M. Eltawil, "Boosting Spectral Efficiency via Spatial Path Index Modulation
   in RIS-Aided mMIMO", arXiv:2603.12619 (v1), https://arxiv.org/abs/2603.12619v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianLogDetExt
public import PaperLib.Analysis.Matrix.SubspaceLogDet
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.RankReduction.UnitarySVD
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2603_12619.SystemModel

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Sort
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Channel Acquisition, Hybrid Beamforming, RIS Design, and SPIM Receiver

Formalization of Section IV (*SPIM for RIS-mMIMO*) of Ahmet M. Elbir, Abdulkadir Celik, Asmaa
Abdallah, and Ahmed M. Eltawil, *"Boosting Spectral Efficiency via Spatial Path Index Modulation
in RIS-Aided mMIMO"* (`arXiv:2603.12619v1`, Section IV `L461–669`).

## Main declarations

- **Steering vectors**: `ulaSteeringVector`, `norm_ulaSteeringVector_apply`,
  `normSq_sum_ulaSteeringVector`, `upaSteeringVector`, `norm_upaSteeringVector_apply`,
  `normSq_sum_upaSteeringVector`.
- **SV channels & sparse recovery**: `svUplinkChannelBR`, `svUplinkChannelRU`, `bsDictionary`,
  `hasConstantModulus_bsDictionary`, `pilotEffectiveMatrix`, `collectedPilots`, `l20Norm`,
  `sparseRecoveryObj`, `l20Norm_mul_le_card_rowSupport`.
- **OMP & hybrid beamformers**: `ompColumnEnergy`, `ompColumnEnergy_eq_row_normSq`,
  `ompSelectCol`, `ompResidualUpdate`, `ompResidual_orth_of_eq_R`, `selectionMatrix`,
  `hasConstantModulus_mul_selectionMatrix`, `basebandUnnormalized`, `basebandNormalized`,
  `hasHybridPower_basebandNormalized`, `hybridBeamformer`.
- **RIS upper bound & phase design**: `logb_det_fd_le_jensen_trace`,
  `sum_sq_singularValues_le_cascaded_trace`, `logb_det_fd_le_cascaded_trace_bound`,
  `risQuadraticMatrix`, `posSemidef_risQuadraticMatrix`, `isHermitian_risQuadraticMatrix`,
  `re_trace_cascaded_eq_quadForm`, `risQuadForm_coord_decomp_re`, `risCoordOptPhase`,
  `re_exp_neg_I_mul_le_norm`, `re_exp_neg_I_mul_arg_eq_norm`,
  `risQuadForm_update_le_update_opt`, `risQuantizePhase`,
  `risQuantizePhase_mem_risDiscretePhaseSet`.
- **SPIM receiver & alternating update**: `receiverStrength`, `spimTopKIndices`,
  `spimTopKIndices_card`, `spimTopKIndices_spec`, `algSPIMStep`, `algSPIMStep_spec`.

## Source correspondence

Corresponds to `p141_SPIM_IRS_v3_TWC_revision.tex`
(`arXiv:2603.12619v1`, Section IV, L461–669):
- Section IV-A, Eq. (18)–(21) (L462–476): `ulaSteeringVector`,
  `norm_ulaSteeringVector_apply`, `normSq_sum_ulaSteeringVector`, `upaSteeringVector`,
  `norm_upaSteeringVector_apply`, `normSq_sum_upaSteeringVector`, `svUplinkChannelBR`,
  `svUplinkChannelRU`.
- Section IV-A.1, Eq. (22)–(27) (L483–523) and Algorithm 1 (L592–607):
  `bsDictionary`, `hasConstantModulus_bsDictionary`,
  `pilotEffectiveMatrix`, `collectedPilots`, `collectedPilots_col_eq_receivedPilot`, `l20Norm`,
  `l20Norm_eq_sum_ite`, `sparseRecoveryObj`, `l20Norm_mul_le_left`,
  `l20Norm_mul_le_card_rowSupport`, `ompColumnEnergy`, `ompColumnEnergy_eq_row_normSq`,
  `ompSelectCol`, `ompSelectCol_spec`, `ompResidualUpdate`, `ompResidual_orth_of_eq_R`.
- Section IV-A.2, Eq. (28)–(29) (L572–584):
  `selectionMatrix`, `hasConstantModulus_mul_selectionMatrix`,
  `selectionMatrix_conjTranspose_mul_self`, `basebandUnnormalized`, `basebandNormalized`,
  `hasHybridPower_basebandNormalized`, `hybridBeamformer`.
- Section IV-B, Eq. (30)–(33) (L617–645): `logb_det_fd_le_jensen_trace`,
  `sum_sq_singularValues_le_cascaded_trace`, `logb_det_fd_le_cascaded_trace_bound`,
  `risQuadraticMatrix`, `posSemidef_risQuadraticMatrix`, `isHermitian_risQuadraticMatrix`,
  `re_trace_cascaded_eq_quadForm`, `risQuadForm_coord_decomp_re`, `risCoordOptPhase`,
  `risQuadForm_update_le_update_opt`, `risQuantizePhase`,
  `risQuantizePhase_mem_risDiscretePhaseSet`, `risQuantizePhase_eq_floor_of_mem_Ico`.
- Section IV-B.1, Eq. (34) (L650–654) and Algorithm 2 (L656–668):
  `receiverStrength`, `spimTopKIndices`, `spimTopKIndices_card`,
  `spimTopKIndices_spec`, `algSPIMStep`, `algSPIMStep_spec`.

## Formalization Notes

- **Algorithm 1 Step 5 (L603)**: the pseudocode writes
  `R_res = R - A_bar ((A_barᴴ A_bar)† A_barᴴ R_res)` with `R_res` rather than `R` on the
  right-hand side. Orthogonality `A_barᴴ * R_next = 0` holds when projecting `R`
  (`ompResidual_orth_of_eq_R`, at `R_res = R`), and fails for general intermediate `R_res ≠ R`
  (`ompResidualUpdate_not_orth_ne_R` in `ErrataWitnesses.lean`).
- **Eq. (33) (L637–641) and inline subproblem at L643**: expanding
  `ψᴴ Q ψ = ∑_{m₁, m₂} e^{-j ψ_{m₁}} Q_{m₁, m₂} e^{j ψ_{m₂}}` yields exponents
  `e^{j (ψ_{m₂} - ψ_{m₁})}` and coordinate cross-term
  `2 Re{ e^{-j ψ_m} ∑_{j ≠ m} Q_{m, j} e^{j ψ_j} }`, whereas Eq. (33) and L643 write the
  conjugated exponents `e^{j (ψ_{m₁} - ψ_{m₂})}` and
  `2 Re{ e^{j ψ_m} ∑_{j ≠ m} Q_{m, j} e^{-j ψ_j} }`. Repaired in `risQuadForm_coord_decomp_re`
  and `risQuadForm_update_le_update_opt` (counterexample in `ErrataWitnesses.lean`).
- **Discrete RIS phase quantization (L644)**: `risQuantizePhase` wraps the bin index modulo
  `2^Δ` so negative angles from `Complex.arg` (`(-π, 0)`) still land in `risDiscretePhaseSet Δ`
  (`risQuantizePhase_mem_risDiscretePhaseSet`), agreeing with the literal floor expression on
  `[0, 2π)` (`risQuantizePhase_eq_floor_of_mem_Ico`).
- **Inline prose after Eq. (31) (L630)**: the inequality in Step (b) of
  Eq. (31) (`∑_{k=1}^{N_S} λ_k² ≤ Tr(H Hᴴ)`) is valid (`sum_sq_singularValues_le_cascaded_trace`),
  while the prose justification on L630 writes `≤` backward between `∑_{n=1}^{rank(Σ)} λ_n²` and
  `∑_{n=1}^{N_S} λ_n²`.
-/

public section

namespace Papers.arxiv_2603_12619

open scoped BigOperators ComplexOrder Matrix Matrix.Norms.Frobenius

/-! ### 1. ULA and UPA steering vectors -/

/-- Normalized `N`-element uniform linear array (ULA) steering vector
`(a(θ))_n = (√N)⁻¹ exp(i (2π d / lam) n sin θ)`. -/
@[expose]
noncomputable def ulaSteeringVector (N : ℕ) (d lam θ : ℝ) : Fin N → ℂ := fun n ↦
  ((Real.sqrt N)⁻¹ : ℂ) *
    Complex.exp (Complex.I * ((2 * Real.pi * d / lam * (n : ℝ) * Real.sin θ : ℝ) : ℂ))

/-- Entrywise evaluation of `ulaSteeringVector`. -/
@[simp, grind =]
theorem ulaSteeringVector_apply (N : ℕ) (d lam θ : ℝ) (n : Fin N) :
    ulaSteeringVector N d lam θ n = ((Real.sqrt N)⁻¹ : ℂ) *
      Complex.exp (Complex.I * ((2 * Real.pi * d / lam * (n : ℝ) * Real.sin θ : ℝ) : ℂ)) :=
  rfl

/-- Every entry of an `N`-element ULA steering vector has modulus `(√N)⁻¹`. -/
theorem norm_ulaSteeringVector_apply (N : ℕ) (d lam θ : ℝ) (n : Fin N) :
    ‖ulaSteeringVector N d lam θ n‖ = (Real.sqrt N)⁻¹ := by
  rw [ulaSteeringVector_apply, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
    mul_one, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- When `0 < N`, the ULA steering vector has unit squared Euclidean norm. -/
theorem normSq_sum_ulaSteeringVector {N : ℕ} (hN : 0 < N) (d lam θ : ℝ) :
    ∑ n : Fin N, Complex.normSq (ulaSteeringVector N d lam θ n) = 1 := by
  have hterm : ∀ n : Fin N,
      Complex.normSq (ulaSteeringVector N d lam θ n) = (N : ℝ)⁻¹ := fun n ↦ by
    rw [Complex.normSq_eq_norm_sq, norm_ulaSteeringVector_apply, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg N)]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')

/-- Normalized `(My × Mz)`-element uniform planar array (UPA) steering vector on the `yz`-plane. -/
@[expose]
noncomputable def upaSteeringVector (My Mz : ℕ) (d lam θ φ : ℝ) : Fin (My * Mz) → ℂ := fun m ↦
  let idx := finProdFinEquiv.symm m
  ((Real.sqrt (My * Mz : ℕ))⁻¹ : ℂ) *
    Complex.exp (Complex.I * ((2 * Real.pi * d / lam *
      ((idx.1 : ℝ) * Real.cos φ * Real.sin θ + (idx.2 : ℝ) * Real.sin φ) : ℝ) : ℂ))

/-- Entrywise evaluation of `upaSteeringVector`. -/
@[simp, grind =]
theorem upaSteeringVector_apply (My Mz : ℕ) (d lam θ φ : ℝ) (m : Fin (My * Mz)) :
    upaSteeringVector My Mz d lam θ φ m =
      let idx := finProdFinEquiv.symm m
      ((Real.sqrt (My * Mz : ℕ))⁻¹ : ℂ) *
        Complex.exp (Complex.I * ((2 * Real.pi * d / lam *
          ((idx.1 : ℝ) * Real.cos φ * Real.sin θ + (idx.2 : ℝ) * Real.sin φ) : ℝ) : ℂ)) :=
  rfl

/-- Every entry of a `(My × Mz)`-element UPA steering vector has modulus `(√(My * Mz))⁻¹`. -/
theorem norm_upaSteeringVector_apply (My Mz : ℕ) (d lam θ φ : ℝ) (m : Fin (My * Mz)) :
    ‖upaSteeringVector My Mz d lam θ φ m‖ = (Real.sqrt (My * Mz : ℕ))⁻¹ := by
  rw [upaSteeringVector_apply, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
    mul_one, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- When `0 < My * Mz`, the UPA steering vector has unit squared Euclidean norm. -/
theorem normSq_sum_upaSteeringVector {My Mz : ℕ} (hM : 0 < My * Mz) (d lam θ φ : ℝ) :
    ∑ m : Fin (My * Mz), Complex.normSq (upaSteeringVector My Mz d lam θ φ m) = 1 := by
  have hterm : ∀ m : Fin (My * Mz),
      Complex.normSq (upaSteeringVector My Mz d lam θ φ m) = ((My * Mz : ℕ) : ℝ)⁻¹ := fun m ↦ by
    rw [Complex.normSq_eq_norm_sq, norm_upaSteeringVector_apply, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg (My * Mz))]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hM.ne')

/-! ### 2. Saleh–Valenzuela uplink channels, dictionary model, and `l_{2,0}` sparsity -/

/-- Saleh–Valenzuela BS–RIS uplink channel `G_BR` with `L_BR` multipath components. -/
@[expose]
noncomputable def svUplinkChannelBR {N My Mz L_BR : ℕ} (d lam : ℝ)
    (α : Fin L_BR → ℂ) (ϑr θt φt : Fin L_BR → ℝ) :
    Matrix (Fin N) (Fin (My * Mz)) ℂ :=
  ((Real.sqrt ((N * (My * Mz) : ℕ) / (L_BR : ℝ)) : ℝ) : ℂ) •
    ∑ ℓ : Fin L_BR, α ℓ • Matrix.vecMulVec
      (ulaSteeringVector N d lam (ϑr ℓ))
      (star (upaSteeringVector My Mz d lam (θt ℓ) (φt ℓ)))

/-- Saleh–Valenzuela RIS–user uplink channel `G_RU` with `L_RU` multipath components. -/
@[expose]
noncomputable def svUplinkChannelRU {My Mz NBar L_RU : ℕ} (d lam : ℝ)
    (β : Fin L_RU → ℂ) (θr φr ϑt : Fin L_RU → ℝ) :
    Matrix (Fin (My * Mz)) (Fin NBar) ℂ :=
  ((Real.sqrt (((My * Mz) * NBar : ℕ) / (L_RU : ℝ)) : ℝ) : ℂ) •
    ∑ ℓ : Fin L_RU, β ℓ • Matrix.vecMulVec
      (upaSteeringVector My Mz d lam (θr ℓ) (φr ℓ))
      (star (ulaSteeringVector NBar d lam (ϑt ℓ)))

/-- Overcomplete BS ULA dictionary `D ∈ ℂ^{N × P_BS}` on the angular grid `grid`. -/
@[expose]
noncomputable def bsDictionary {N P_BS : ℕ} (d lam : ℝ) (grid : Fin P_BS → ℝ) :
    Matrix (Fin N) (Fin P_BS) ℂ :=
  Matrix.of fun n p ↦ ulaSteeringVector N d lam (grid p) n

/-- Entrywise evaluation of `bsDictionary`. -/
@[simp, grind =]
theorem bsDictionary_apply {N P_BS : ℕ} (d lam : ℝ) (grid : Fin P_BS → ℝ)
    (n : Fin N) (p : Fin P_BS) :
    bsDictionary (N := N) d lam grid n p = ulaSteeringVector N d lam (grid p) n :=
  rfl

/-- Every overcomplete BS dictionary satisfies `HasConstantModulus`. -/
theorem hasConstantModulus_bsDictionary {N P_BS : ℕ} (d lam : ℝ) (grid : Fin P_BS → ℝ) :
    HasConstantModulus (bsDictionary (N := N) d lam grid) :=
  fun n p ↦ norm_ulaSteeringVector_apply N d lam (grid p) n

/-- Effective RIS-modulated uplink pilot matrix `X̃ ∈ ℂ^{M × T}` whose `t`-th column is
`Ψ_t *ᵥ (G_RU *ᵥ s̃_t)`. -/
@[expose]
def pilotEffectiveMatrix {M NBar T : ℕ} (Ψ : Fin T → Matrix (Fin M) (Fin M) ℂ)
    (G_RU : Matrix (Fin M) (Fin NBar) ℂ) (S_tilde : Matrix (Fin NBar) (Fin T) ℂ) :
    Matrix (Fin M) (Fin T) ℂ :=
  Matrix.of fun m t ↦ (Ψ t *ᵥ (G_RU *ᵥ fun j ↦ S_tilde j t)) m

/-- Collected uplink pilot observation matrix `R = D * X + N` at the BS. -/
@[expose]
def collectedPilots {N P_BS T : ℕ} (D : Matrix (Fin N) (Fin P_BS) ℂ)
    (X : Matrix (Fin P_BS) (Fin T) ℂ) (Nmat : Matrix (Fin N) (Fin T) ℂ) :
    Matrix (Fin N) (Fin T) ℂ :=
  D * X + Nmat

/-- Columnwise pilot identity: under `G_BR = D * Λ_BR * A_RISᴴ` and `X = Λ_BR * A_RISᴴ * X̃`,
column `t` of `collectedPilots D X Nmat` equals `G_BR *ᵥ (Ψ_t *ᵥ (G_RU *ᵥ s̃_t)) + n_t`. -/
theorem collectedPilots_col_eq_receivedPilot {N P_BS L M NBar T : ℕ}
    (D : Matrix (Fin N) (Fin P_BS) ℂ) (Λ_BR : Matrix (Fin P_BS) (Fin L) ℂ)
    (A_RIS : Matrix (Fin M) (Fin L) ℂ) (G_BR : Matrix (Fin N) (Fin M) ℂ)
    (hG : G_BR = D * Λ_BR * A_RISᴴ) (Ψ : Fin T → Matrix (Fin M) (Fin M) ℂ)
    (G_RU : Matrix (Fin M) (Fin NBar) ℂ) (S_tilde : Matrix (Fin NBar) (Fin T) ℂ)
    (Nmat : Matrix (Fin N) (Fin T) ℂ) (t : Fin T) (i : Fin N) :
    collectedPilots D (Λ_BR * A_RISᴴ * pilotEffectiveMatrix Ψ G_RU S_tilde) Nmat i t =
      (G_BR *ᵥ (Ψ t *ᵥ (G_RU *ᵥ fun j ↦ S_tilde j t)) + fun r ↦ Nmat r t) i := by
  rw [collectedPilots, Matrix.add_apply, Pi.add_apply, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, ← hG]
  simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, pilotEffectiveMatrix, Matrix.of_apply]

/-- Row-sparsity `l_{2,0}` norm `‖X‖_{2,0}` counting nonzero rows of `X`. -/
@[expose]
noncomputable def l20Norm {P T : ℕ} (X : Matrix (Fin P) (Fin T) ℂ) : ℕ :=
  (Finset.univ.filter fun p : Fin P ↦ X.row p ≠ 0).card

/-- Indicator-sum characterization `‖X‖_{2,0} = ∑ p, if ‖X.row p‖ = 0 then 0 else 1`. -/
theorem l20Norm_eq_sum_ite {P T : ℕ} (X : Matrix (Fin P) (Fin T) ℂ) :
    l20Norm X = ∑ p : Fin P, if ‖X.row p‖ = 0 then 0 else 1 := by
  rw [l20Norm, Finset.card_filter]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases hp : X.row p = 0 <;> simp [hp, norm_eq_zero]

/-- Frobenius squared residual objective `‖R - D * X‖_F^2` for sparse dictionary recovery. -/
@[expose]
noncomputable def sparseRecoveryObj {N P T : ℕ} (R : Matrix (Fin N) (Fin T) ℂ)
    (D : Matrix (Fin N) (Fin P) ℂ) (X : Matrix (Fin P) (Fin T) ℂ) : ℝ :=
  ‖R - D * X‖ ^ 2

/-- Right matrix multiplication cannot increase the row-sparsity count `l20Norm`. -/
theorem l20Norm_mul_le_left {P K T : ℕ} (A : Matrix (Fin P) (Fin K) ℂ)
    (B : Matrix (Fin K) (Fin T) ℂ) :
    l20Norm (A * B) ≤ l20Norm A := by
  refine Finset.card_le_card fun p hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  intro hrow
  apply hp
  ext t
  rw [Matrix.row_apply, Matrix.mul_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hAk : A p k = 0 := congrFun hrow k
  rw [hAk, zero_mul]

/-- The product `Λ_BR * A_RISᴴ * X_tilde` satisfies `l20Norm (Λ_BR * A_RISᴴ * X_tilde) ≤ S.card`
whenever `Λ_BR` is supported on rows in `S`. -/
theorem l20Norm_mul_le_card_rowSupport {P_BS L M T : ℕ}
    (Λ_BR : Matrix (Fin P_BS) (Fin L) ℂ) (A_RIS : Matrix (Fin M) (Fin L) ℂ)
    (X_tilde : Matrix (Fin M) (Fin T) ℂ) {S : Finset (Fin P_BS)}
    (hsupp : ∀ p : Fin P_BS, p ∉ S → Λ_BR.row p = 0) :
    l20Norm (Λ_BR * A_RISᴴ * X_tilde) ≤ S.card := by
  rw [Matrix.mul_assoc]
  refine (l20Norm_mul_le_left Λ_BR (A_RISᴴ * X_tilde)).trans ?_
  refine Finset.card_le_card fun p hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  by_contra hpS
  exact hp (hsupp p hpS)

/-! ### 3. Orthogonal matching pursuit: correlation energy and residual orthogonality -/

/-- Dictionary atom correlation energy `[(Dᴴ R_res)(Dᴴ R_res)ᴴ]_{ℓ,ℓ}` for atom `ℓ`. -/
@[expose]
noncomputable def ompColumnEnergy {N P_BS T : ℕ} (D : Matrix (Fin N) (Fin P_BS) ℂ)
    (R_res : Matrix (Fin N) (Fin T) ℂ) (ℓ : Fin P_BS) : ℝ :=
  (((Dᴴ * R_res) * (Dᴴ * R_res)ᴴ) ℓ ℓ).re

/-- Exact equality `ompColumnEnergy D R_res ℓ = ∑ t, Complex.normSq ((Dᴴ * R_res) ℓ t)`. -/
theorem ompColumnEnergy_eq_row_normSq {N P_BS T : ℕ} (D : Matrix (Fin N) (Fin P_BS) ℂ)
    (R_res : Matrix (Fin N) (Fin T) ℂ) (ℓ : Fin P_BS) :
    ompColumnEnergy D R_res ℓ = ∑ t : Fin T, Complex.normSq ((Dᴴ * R_res) ℓ t) := by
  rw [ompColumnEnergy, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Matrix.conjTranspose_apply, RCLike.star_def, Complex.mul_conj, Complex.ofReal_re]

/-- Correlation energy `ompColumnEnergy D R_res ℓ` is nonnegative. -/
theorem ompColumnEnergy_nonneg {N P_BS T : ℕ} (D : Matrix (Fin N) (Fin P_BS) ℂ)
    (R_res : Matrix (Fin N) (Fin T) ℂ) (ℓ : Fin P_BS) :
    0 ≤ ompColumnEnergy D R_res ℓ := by
  rw [ompColumnEnergy_eq_row_normSq]
  exact Finset.sum_nonneg fun t _ ↦ Complex.normSq_nonneg _

/-- Greedy dictionary atom index maximizing `ompColumnEnergy D R_res` over `Fin P_BS`. -/
@[expose]
noncomputable def ompSelectCol {N P_BS T : ℕ} [NeZero P_BS] (D : Matrix (Fin N) (Fin P_BS) ℂ)
    (R_res : Matrix (Fin N) (Fin T) ℂ) : Fin P_BS :=
  (Finset.exists_max_image Finset.univ (ompColumnEnergy D R_res) Finset.univ_nonempty).choose

/-- Optimality of `ompSelectCol`: every atom `ℓ` has correlation energy at most that of
`ompSelectCol D R_res`. -/
theorem ompSelectCol_spec {N P_BS T : ℕ} [NeZero P_BS] (D : Matrix (Fin N) (Fin P_BS) ℂ)
    (R_res : Matrix (Fin N) (Fin T) ℂ) (ℓ : Fin P_BS) :
    ompColumnEnergy D R_res ℓ ≤ ompColumnEnergy D R_res (ompSelectCol D R_res) :=
  (Finset.exists_max_image Finset.univ (ompColumnEnergy D R_res)
    Finset.univ_nonempty).choose_spec.2 ℓ (Finset.mem_univ ℓ)

/-- Least-squares OMP residual update `R - A_bar ((A_barᴴ A_bar)† A_barᴴ R_res)`. -/
@[expose]
noncomputable def ompResidualUpdate {N K T : ℕ} (R : Matrix (Fin N) (Fin T) ℂ)
    (A_bar : Matrix (Fin N) (Fin K) ℂ) (R_res : Matrix (Fin N) (Fin T) ℂ) :
    Matrix (Fin N) (Fin T) ℂ :=
  R - A_bar * ((A_barᴴ * A_bar).pinv * A_barᴴ * R_res)

/-- Definitional expansion of `ompResidualUpdate`. -/
theorem ompResidualUpdate_def {N K T : ℕ} (R : Matrix (Fin N) (Fin T) ℂ)
    (A_bar : Matrix (Fin N) (Fin K) ℂ) (R_res : Matrix (Fin N) (Fin T) ℂ) :
    ompResidualUpdate R A_bar R_res =
      R - A_bar * ((A_barᴴ * A_bar).pinv * A_barᴴ * R_res) :=
  rfl

private lemma pinv_conjTranspose_mul_self_mul_conjTranspose {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) :
    (Aᴴ * A).pinv * Aᴴ = A.pinv := by
  let G : Matrix (Fin n) (Fin n) ℂ := Aᴴ * A
  have hG_pinv_herm : G.pinv.IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.pinv_conjTranspose,
      (Matrix.isHermitian_conjTranspose_mul_self A).eq]
  have hGG : (1 - G * G.pinv) * G = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_pinv_mul_self, sub_self]
  have hGG_eq : G * G.pinv * Aᴴ = Aᴴ := by
    have hGA := (Matrix.mul_conjTranspose_mul_self_eq_zero A (1 - G * G.pinv)).mp hGG
    rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at hGA
    exact hGA.symm
  have hAG_eq : A * G.pinv * G = A := by
    simpa only [G, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hG_pinv_herm.eq, Matrix.mul_assoc] using congrArg Matrix.conjTranspose hGG_eq
  refine (Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩).symm
  · simpa only [G, Matrix.mul_assoc] using hAG_eq
  · calc (G.pinv * Aᴴ) * A * (G.pinv * Aᴴ) = (G.pinv * G * G.pinv) * Aᴴ := by
          simp only [G, Matrix.mul_assoc]
      _ = G.pinv * Aᴴ := by rw [Matrix.pinv_mul_self_mul_pinv]
  · rw [← Matrix.mul_assoc]
    exact Matrix.isHermitian_mul_mul_conjTranspose A hG_pinv_herm
  · rw [Matrix.mul_assoc]
    exact Matrix.isHermitian_pinv_mul G

/-- Orthogonality of the least-squares OMP residual against `A_barᴴ`:
`A_barᴴ * ompResidualUpdate R A_bar R = 0`. -/
theorem ompResidual_orth_of_eq_R {N K T : ℕ} (R : Matrix (Fin N) (Fin T) ℂ)
    (A_bar : Matrix (Fin N) (Fin K) ℂ) :
    A_barᴴ * ompResidualUpdate R A_bar R = 0 := by
  have hproj : A_barᴴ * (A_bar * ((A_barᴴ * A_bar).pinv * A_barᴴ * R)) = A_barᴴ * R := by
    calc A_barᴴ * (A_bar * ((A_barᴴ * A_bar).pinv * A_barᴴ * R))
        = A_barᴴ * A_bar * ((A_barᴴ * A_bar).pinv * A_barᴴ) * R := by
            simp only [Matrix.mul_assoc]
      _ = A_barᴴ * A_bar * A_bar.pinv * R := by
            rw [pinv_conjTranspose_mul_self_mul_conjTranspose]
      _ = A_barᴴ * R := by rw [Matrix.conjTranspose_mul_self_mul_pinv]
  rw [ompResidualUpdate, Matrix.mul_sub, hproj, sub_self]

/-! ### 4. Hybrid beamformer construction -/

/-- Column selection matrix `E_i = [e_{idx 0}, ..., e_{idx (L_S - 1)}] ∈ ℂ^{L × L_S}`. -/
@[expose]
def selectionMatrix {L L_S : ℕ} (idx : Fin L_S → Fin L) : Matrix (Fin L) (Fin L_S) ℂ :=
  Matrix.of fun l r ↦ if l = idx r then 1 else 0

/-- Entrywise evaluation of `selectionMatrix`. -/
@[simp, grind =]
theorem selectionMatrix_apply {L L_S : ℕ} (idx : Fin L_S → Fin L) (l : Fin L) (r : Fin L_S) :
    selectionMatrix idx l r = if l = idx r then 1 else 0 :=
  rfl

/-- Right multiplication by `selectionMatrix idx` selects the indexed columns of `A`. -/
theorem mul_selectionMatrix_apply {N L L_S : ℕ} (A : Matrix (Fin N) (Fin L) ℂ)
    (idx : Fin L_S → Fin L) (n : Fin N) (r : Fin L_S) :
    (A * selectionMatrix idx) n r = A n (idx r) := by
  rw [Matrix.mul_apply]
  simp [selectionMatrix_apply]

/-- Selecting columns from a constant-modulus analog codebook preserves `HasConstantModulus`. -/
theorem hasConstantModulus_mul_selectionMatrix {N L L_S : ℕ} {A_C : Matrix (Fin N) (Fin L) ℂ}
    (hA : HasConstantModulus A_C) (idx : Fin L_S → Fin L) :
    HasConstantModulus (A_C * selectionMatrix idx) :=
  fun n r ↦ (mul_selectionMatrix_apply A_C idx n r).symm ▸ hA n (idx r)

/-- For an injective index map `idx`, `selectionMatrix idx` has orthonormal columns. -/
theorem selectionMatrix_conjTranspose_mul_self {L L_S : ℕ} {idx : Fin L_S → Fin L}
    (hidx : Function.Injective idx) :
    (selectionMatrix idx)ᴴ * selectionMatrix idx = 1 := by
  ext a b
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, selectionMatrix_apply]
  rw [Finset.sum_eq_single (idx a)]
  · by_cases hab : a = b
    · subst hab; simp
    · have hne : idx a ≠ idx b := fun h ↦ hab (hidx h)
      simp [hab, hne]
  · intro l _ hl; simp [hl]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

/-- Unnormalized Moore–Penrose least-squares baseband beamformer `B_i = A_i† F`. -/
@[expose]
noncomputable def basebandUnnormalized {N N_RF N_S : ℕ} (A_i : Matrix (Fin N) (Fin N_RF) ℂ)
    (F : Matrix (Fin N) (Fin N_S) ℂ) : Matrix (Fin N_RF) (Fin N_S) ℂ :=
  A_i.pinv * F

/-- Power-normalized baseband beamformer `(√N_S / ‖A_i (A_i† F)‖_F) (A_i† F)`. -/
@[expose]
noncomputable def basebandNormalized {N N_RF : ℕ} (N_S : ℕ) (A_i : Matrix (Fin N) (Fin N_RF) ℂ)
    (F : Matrix (Fin N) (Fin N_S) ℂ) : Matrix (Fin N_RF) (Fin N_S) ℂ :=
  ((Real.sqrt N_S / ‖A_i * (A_i.pinv * F)‖ : ℝ) : ℂ) • (A_i.pinv * F)

/-- Whenever `A_i * (A_i.pinv * F) ≠ 0`, `basebandNormalized` enforces the total hybrid power
constraint `HasHybridPower (A_i * basebandNormalized N_S A_i F)` (`‖A_i B_i‖_F^2 = N_S`). -/
theorem hasHybridPower_basebandNormalized {N N_RF N_S : ℕ} {A_i : Matrix (Fin N) (Fin N_RF) ℂ}
    {F : Matrix (Fin N) (Fin N_S) ℂ} (hne : A_i * (A_i.pinv * F) ≠ 0) :
    HasHybridPower (A_i * basebandNormalized N_S A_i F) := by
  rw [hasHybridPower_iff, basebandNormalized, Matrix.mul_smul, norm_smul, Complex.norm_real]
  have hnorm_pos : 0 < ‖A_i * (A_i.pinv * F)‖ := norm_pos_iff.mpr hne
  have hc_nonneg : 0 ≤ Real.sqrt N_S / ‖A_i * (A_i.pinv * F)‖ := by positivity
  rw [Real.norm_of_nonneg hc_nonneg, div_mul_cancel₀ _ hnorm_pos.ne',
    Real.sq_sqrt (Nat.cast_nonneg N_S)]

/-- Hybrid beamformer `F_i = A_C * selectionMatrix idx * B_i` formed from codebook `A_C`,
column selection `idx`, and baseband precoder `B_i`. -/
@[expose]
def hybridBeamformer {N L L_S N_S : ℕ} (A_C : Matrix (Fin N) (Fin L) ℂ)
    (idx : Fin L_S → Fin L) (B_i : Matrix (Fin L_S) (Fin N_S) ℂ) :
    Matrix (Fin N) (Fin N_S) ℂ :=
  A_C * selectionMatrix idx * B_i

/-! ### 5. RIS upper bound, quadratic form `Q`, coordinate decomposition, and quantization -/

/-- Jensen log-determinant trace upper bound on the top-`N_S` singular values of `H`. -/
theorem logb_det_fd_le_jensen_trace {NBar N N_S : ℕ} (hNS : N_S ≤ min NBar N)
    (hNS_pos : 0 < N_S) {σSq : ℝ} (hσ : 0 < σSq) (σ : Fin (min NBar N) → ℝ) :
    Real.logb 2 (1 + Matrix.diagonal (fun k : Fin N_S ↦
      (((σSq * N_S)⁻¹ * σ (Fin.castLE hNS k) ^ 2 : ℝ) : ℂ))).det.re ≤
      (N_S : ℝ) * Real.logb 2
        (1 + (σSq * (N_S : ℝ) ^ 2)⁻¹ * ∑ k : Fin N_S, σ (Fin.castLE hNS k) ^ 2) := by
  have : Nonempty (Fin N_S) := Fin.pos_iff_nonempty.mp hNS_pos
  let A : Matrix (Fin N_S) (Fin N_S) ℂ :=
    Matrix.diagonal fun k : Fin N_S ↦ ((σ (Fin.castLE hNS k) ^ 2 : ℝ) : ℂ)
  have hA : A.PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun k ↦ RCLike.ofReal_nonneg.mpr (sq_nonneg _)
  let c : ℝ := (σSq * (N_S : ℝ))⁻¹
  have hjensen := hA.log_re_det_one_add_le
    (inv_nonneg.mpr (mul_nonneg hσ.le (Nat.cast_nonneg N_S)))
  have hcA : (c : ℂ) • A = Matrix.diagonal (fun k : Fin N_S ↦
      (((σSq * N_S)⁻¹ * σ (Fin.castLE hNS k) ^ 2 : ℝ) : ℂ)) := by
    ext i j; by_cases hij : i = j <;> simp [A, c, hij]
  have htr : RCLike.re A.trace = ∑ k : Fin N_S, σ (Fin.castLE hNS k) ^ 2 := by
    simp [A, Matrix.trace_diagonal, -Complex.ofReal_pow]
  have hc_div : c / Fintype.card (Fin N_S) = (σSq * (N_S : ℝ) ^ 2)⁻¹ := by
    have hN_ne : (N_S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNS_pos.ne'
    rw [Fintype.card_fin]; dsimp [c]; field_simp [hσ.ne', hN_ne]
  have hjensen' :
      Real.log (1 + Matrix.diagonal (fun k : Fin N_S ↦
        (((σSq * N_S)⁻¹ * σ (Fin.castLE hNS k) ^ 2 : ℝ) : ℂ))).det.re ≤
      (N_S : ℝ) * Real.log
        (1 + (σSq * (N_S : ℝ) ^ 2)⁻¹ * ∑ k : Fin N_S, σ (Fin.castLE hNS k) ^ 2) := by
    change Real.log (1 + (c : ℂ) • A).det.re ≤
      (Fintype.card (Fin N_S) : ℝ) * Real.log (1 + c / Fintype.card (Fin N_S) * RCLike.re A.trace)
        at hjensen
    rwa [hcA, htr, hc_div, Fintype.card_fin] at hjensen
  rw [Real.logb, Real.logb, ← mul_div_assoc]
  exact (div_le_div_iff_of_pos_right (Real.log_pos one_lt_two)).mpr hjensen'

/-- Partial singular-value trace inequality: for `N_S ≤ min NBar N`, the sum of the `N_S` largest
squared singular values of `H` is bounded above by `(H * Hᴴ).trace.re`. -/
theorem sum_sq_singularValues_le_cascaded_trace {NBar N N_S : ℕ} (hNS : N_S ≤ min NBar N)
    {H : Matrix (Fin NBar) (Fin N) ℂ} {U : Matrix.unitaryGroup (Fin NBar) ℂ}
    {σ : Fin (min NBar N) → ℝ} {V : Matrix.unitaryGroup (Fin N) ℂ}
    (hSVD : Matrix.IsUnitaryFullSVD H U σ V) :
    ∑ k : Fin N_S, σ (Fin.castLE hNS k) ^ 2 ≤ (H * Hᴴ).trace.re := by
  have hσ_eq : ∀ k : Fin N_S,
      σ (Fin.castLE hNS k) = (Matrix.toEuclideanLin H).singularValues k := fun k ↦ by
    simpa only [Fin.val_castLE] using Matrix.singularValues_eq_of_isUnitaryFullSVD hSVD
      (Fin.castLE hNS k)
  simp_rw [hσ_eq]
  simpa only [RCLike.re_eq_complex_re] using Matrix.sum_sq_singularValues_le_re_trace H N_S

/-- Combined Jensen and singular-value trace upper bound
`N_S log₂(1 + (σ_n² N_S²)⁻¹ Tr(H Hᴴ))` on the full-digital spectral efficiency. -/
theorem logb_det_fd_le_cascaded_trace_bound {NBar N N_S : ℕ} (hNS : N_S ≤ min NBar N)
    (hNS_pos : 0 < N_S) {σSq : ℝ} (hσ : 0 < σSq)
    {H : Matrix (Fin NBar) (Fin N) ℂ} {U : Matrix.unitaryGroup (Fin NBar) ℂ}
    {σ : Fin (min NBar N) → ℝ} {V : Matrix.unitaryGroup (Fin N) ℂ}
    (hSVD : Matrix.IsUnitaryFullSVD H U σ V) :
    Real.logb 2 (1 + Matrix.diagonal (fun k : Fin N_S ↦
      (((σSq * N_S)⁻¹ * σ (Fin.castLE hNS k) ^ 2 : ℝ) : ℂ))).det.re ≤
      (N_S : ℝ) * Real.logb 2 (1 + (σSq * (N_S : ℝ) ^ 2)⁻¹ * (H * Hᴴ).trace.re) := by
  refine (logb_det_fd_le_jensen_trace hNS hNS_pos hσ σ).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N_S)
  have htr := sum_sq_singularValues_le_cascaded_trace hNS hSVD
  have hpos : 0 < 1 + (σSq * (N_S : ℝ) ^ 2)⁻¹ * ∑ k : Fin N_S, σ (Fin.castLE hNS k) ^ 2 := by
    have : 0 ≤ (σSq * (N_S : ℝ) ^ 2)⁻¹ * ∑ k : Fin N_S, σ (Fin.castLE hNS k) ^ 2 :=
      mul_nonneg (inv_nonneg.mpr (mul_nonneg hσ.le (sq_nonneg _)))
        (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
    linarith
  refine Real.logb_le_logb_of_le one_lt_two hpos ?_
  gcongr

/-- Quadratic RIS channel matrix
`Q = (∑ n, diag(H_RU n) * H_BR * H_BRᴴ * diag(star (H_RU n)))ᵀ`. -/
@[expose]
def risQuadraticMatrix {NBar M N : ℕ} (H_RU : Matrix (Fin NBar) (Fin M) ℂ)
    (H_BR : Matrix (Fin M) (Fin N) ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  (∑ n : Fin NBar,
    Matrix.diagonal (H_RU n) * H_BR * H_BRᴴ * Matrix.diagonal (star (H_RU n)))ᵀ

/-- Definitional expansion of `risQuadraticMatrix`. -/
theorem risQuadraticMatrix_def {NBar M N : ℕ} (H_RU : Matrix (Fin NBar) (Fin M) ℂ)
    (H_BR : Matrix (Fin M) (Fin N) ℂ) :
    risQuadraticMatrix H_RU H_BR =
      (∑ n : Fin NBar,
        Matrix.diagonal (H_RU n) * H_BR * H_BRᴴ * Matrix.diagonal (star (H_RU n)))ᵀ :=
  rfl

/-- `risQuadraticMatrix H_RU H_BR` is positive semidefinite. -/
theorem posSemidef_risQuadraticMatrix {NBar M N : ℕ} (H_RU : Matrix (Fin NBar) (Fin M) ℂ)
    (H_BR : Matrix (Fin M) (Fin N) ℂ) :
    (risQuadraticMatrix H_RU H_BR).PosSemidef := by
  refine Matrix.PosSemidef.transpose ?_
  refine Finset.sum_induction _ (fun A : Matrix (Fin M) (Fin M) ℂ ↦ A.PosSemidef)
    (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun n _ ↦ ?_
  have heq : Matrix.diagonal (H_RU n) * H_BR * H_BRᴴ * Matrix.diagonal (star (H_RU n)) =
      (Matrix.diagonal (H_RU n) * H_BR) * (Matrix.diagonal (H_RU n) * H_BR)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  rw [heq]
  exact Matrix.posSemidef_self_mul_conjTranspose _

/-- `risQuadraticMatrix H_RU H_BR` is Hermitian. -/
theorem isHermitian_risQuadraticMatrix {NBar M N : ℕ} (H_RU : Matrix (Fin NBar) (Fin M) ℂ)
    (H_BR : Matrix (Fin M) (Fin N) ℂ) :
    (risQuadraticMatrix H_RU H_BR).IsHermitian :=
  (posSemidef_risQuadraticMatrix H_RU H_BR).isHermitian

/-- Exact quadratic-form identity `Re(Tr(H Hᴴ)) = Re(vᴴ Q v)` for
`H = cascadedChannel H_RU (risPhaseMatrix ψ) H_BR` and `v = risPhaseVector ψ`. -/
theorem re_trace_cascaded_eq_quadForm {NBar M N : ℕ} (H_RU : Matrix (Fin NBar) (Fin M) ℂ)
    (H_BR : Matrix (Fin M) (Fin N) ℂ) (ψ : Fin M → ℝ) :
    ((cascadedChannel H_RU (risPhaseMatrix ψ) H_BR) *
      (cascadedChannel H_RU (risPhaseMatrix ψ) H_BR)ᴴ).trace.re =
      (star (risPhaseVector ψ) ⬝ᵥ risQuadraticMatrix H_RU H_BR *ᵥ risPhaseVector ψ).re := by
  let v : Fin M → ℂ := risPhaseVector ψ
  have hdiag : ∀ n : Fin NBar,
      ((H_RU * risPhaseMatrix ψ * H_BR) * (H_RU * risPhaseMatrix ψ * H_BR)ᴴ) n n =
        ∑ m₁ : Fin M, ∑ m₂ : Fin M,
          star (v m₂) *
            (Matrix.diagonal (H_RU n) * H_BR * H_BRᴴ * Matrix.diagonal (star (H_RU n))) m₁ m₂ *
            v m₁ := by
    intro n
    have hentry : ∀ k : Fin N,
        (H_RU * risPhaseMatrix ψ * H_BR) n k = ∑ m : Fin M, H_RU n m * v m * H_BR m k := by
      intro k; rw [risPhaseMatrix_def, Matrix.mul_assoc, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [Matrix.diagonal_mul]; simp [v, mul_assoc]
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, hentry, star_sum, star_mul']
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
    have hterm :
        (Matrix.diagonal (H_RU n) * H_BR * H_BRᴴ * Matrix.diagonal (star (H_RU n))) m₁ m₂ =
          H_RU n m₁ * (∑ k : Fin N, H_BR m₁ k * star (H_BR m₂ k)) * star (H_RU n m₂) := by
      rw [Matrix.mul_diagonal, Matrix.mul_apply]
      simp only [Matrix.diagonal_mul, Matrix.conjTranspose_apply, Pi.star_apply, Finset.mul_sum,
        Finset.sum_mul, mul_assoc]
    rw [hterm, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hc : ((cascadedChannel H_RU (risPhaseMatrix ψ) H_BR) *
      (cascadedChannel H_RU (risPhaseMatrix ψ) H_BR)ᴴ).trace =
      star v ⬝ᵥ risQuadraticMatrix H_RU H_BR *ᵥ v := by
    calc ((cascadedChannel H_RU (risPhaseMatrix ψ) H_BR) *
          (cascadedChannel H_RU (risPhaseMatrix ψ) H_BR)ᴴ).trace
        = ∑ n : Fin NBar, ∑ m₂ : Fin M, ∑ m₁ : Fin M,
            star (v m₂) *
              (Matrix.diagonal (H_RU n) * H_BR * H_BRᴴ * Matrix.diagonal (star (H_RU n))) m₁ m₂ *
              v m₁ := Finset.sum_congr rfl fun n _ ↦ by
                rw [cascadedChannel_def]
                dsimp only [Matrix.diag]
                rw [hdiag n, Finset.sum_comm]
      _ = ∑ m₂ : Fin M, ∑ m₁ : Fin M,
            star (v m₂) * (risQuadraticMatrix H_RU H_BR m₂ m₁ * v m₁) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
          simp only [risQuadraticMatrix, Matrix.transpose_apply, Matrix.sum_apply,
            Finset.mul_sum, Finset.sum_mul, mul_assoc]
      _ = star v ⬝ᵥ risQuadraticMatrix H_RU H_BR *ᵥ v := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  exact congrArg Complex.re hc

private lemma risPhaseTerm_eq {M : ℕ} (Q : Matrix (Fin M) (Fin M) ℂ) (ψ : Fin M → ℝ)
    (i j : Fin M) :
    star (risPhaseVector ψ i) * Q i j * risPhaseVector ψ j =
      Q i j * Complex.exp (Complex.I * ((ψ j - ψ i : ℝ) : ℂ)) := by
  simp only [risPhaseVector_apply, RCLike.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal]
  rw [mul_right_comm, ← Complex.exp_add, mul_comm _ (Q i j)]
  congr 2; push_cast; ring

/-- Exact coordinate decomposition of the real quadratic form
`(star (risPhaseVector ψ) ⬝ᵥ Q *ᵥ risPhaseVector ψ).re` isolating phase `ψ m` for any Hermitian
matrix `Q`. -/
theorem risQuadForm_coord_decomp_re {M : ℕ} {Q : Matrix (Fin M) (Fin M) ℂ}
    (hQ : Q.IsHermitian) (ψ : Fin M → ℝ) (m : Fin M) :
    (star (risPhaseVector ψ) ⬝ᵥ Q *ᵥ risPhaseVector ψ).re =
      (∑ m₁ ∈ Finset.univ.erase m, ∑ m₂ ∈ Finset.univ.erase m,
        Q m₁ m₂ * Complex.exp (Complex.I * ((ψ m₂ - ψ m₁ : ℝ) : ℂ))).re +
      (Q m m).re +
      2 * (Complex.exp (-Complex.I * (ψ m : ℂ)) *
        ∑ j ∈ Finset.univ.erase m, Q m j * Complex.exp (Complex.I * (ψ j : ℂ))).re := by
  let v : Fin M → ℂ := risPhaseVector ψ
  let f : Fin M → Fin M → ℂ := fun i j ↦ star (v i) * Q i j * v j
  let w : ℂ := Complex.exp (-Complex.I * (ψ m : ℂ)) *
    ∑ j ∈ Finset.univ.erase m, Q m j * Complex.exp (Complex.I * (ψ j : ℂ))
  have hw₁ : ∑ j ∈ Finset.univ.erase m, f m j = w := by
    dsimp only [w]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [f, v, risPhaseVector_apply, RCLike.star_def, ← Complex.exp_conj, map_mul,
      Complex.conj_I, Complex.conj_ofReal]; ring
  have hw₂ : ∑ i ∈ Finset.univ.erase m, f i m = star w := by
    dsimp only [w]
    simp only [f, v, risPhaseVector_apply, RCLike.star_def, map_mul, map_neg, map_sum,
      ← Complex.exp_conj, Complex.conj_I, Complex.conj_ofReal, neg_neg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hQi : starRingEnd ℂ (Q m i) = Q i m := hQ.apply i m
    rw [hQi]; ring
  have hsplit : star v ⬝ᵥ Q *ᵥ v =
      (∑ m₁ ∈ Finset.univ.erase m, ∑ m₂ ∈ Finset.univ.erase m, f m₁ m₂) +
      Q m m + (w + star w) := by
    have hdot : star v ⬝ᵥ Q *ᵥ v = ∑ m₁ : Fin M, ∑ m₂ : Fin M, f m₁ m₂ := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, f, mul_assoc]
    have hf_diag : f m m = Q m m := by
      simp only [f, v, risPhaseTerm_eq, sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        mul_one]
    rw [hdot, ← Finset.add_sum_erase _ _ (Finset.mem_univ m),
      ← Finset.add_sum_erase Finset.univ (f m) (Finset.mem_univ m)]
    have hinner :
        ∑ m₁ ∈ Finset.univ.erase m, ∑ m₂ : Fin M, f m₁ m₂ =
          (∑ m₁ ∈ Finset.univ.erase m, f m₁ m) +
            ∑ m₁ ∈ Finset.univ.erase m, ∑ m₂ ∈ Finset.univ.erase m, f m₁ m₂ := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m₁ _ ↦
        (Finset.add_sum_erase _ (f m₁) (Finset.mem_univ m)).symm
    rw [hinner, hf_diag, hw₁, hw₂]; ring
  have hdouble :
      (∑ m₁ ∈ Finset.univ.erase m, ∑ m₂ ∈ Finset.univ.erase m, f m₁ m₂) =
        ∑ m₁ ∈ Finset.univ.erase m, ∑ m₂ ∈ Finset.univ.erase m,
          Q m₁ m₂ * Complex.exp (Complex.I * ((ψ m₂ - ψ m₁ : ℝ) : ℂ)) :=
    Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ risPhaseTerm_eq Q ψ m₁ m₂
  have hw_re : (w + star w).re = 2 * w.re := by
    rw [Complex.add_re, RCLike.star_def, Complex.conj_re]; ring
  change (star v ⬝ᵥ Q *ᵥ v).re = _
  rw [hsplit, Complex.add_re, Complex.add_re, hdouble, hw_re]

/-- Continuous optimal coordinate phase angle `ζ_m = arg (∑ j ≠ m, Q m j * exp (i ψ_j))`
maximizing the `m`-th coordinate of `risQuadForm_coord_decomp_re`. -/
@[expose]
noncomputable def risCoordOptPhase {M : ℕ} (Q : Matrix (Fin M) (Fin M) ℂ) (ψ : Fin M → ℝ)
    (m : Fin M) : ℝ :=
  Complex.arg (∑ j ∈ Finset.univ.erase m, Q m j * Complex.exp (Complex.I * (ψ j : ℂ)))

/-- Coordinate phase bound: `(exp (-i φ) * z).re ≤ ‖z‖` for every `φ : ℝ` and `z : ℂ`. -/
theorem re_exp_neg_I_mul_le_norm (φ : ℝ) (z : ℂ) :
    (Complex.exp (-Complex.I * (φ : ℂ)) * z).re ≤ ‖z‖ := by
  have h1 : -Complex.I * (φ : ℂ) = ((-φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  calc (Complex.exp (-Complex.I * (φ : ℂ)) * z).re
      ≤ ‖Complex.exp (-Complex.I * (φ : ℂ)) * z‖ := Complex.re_le_norm _
    _ = ‖Complex.exp (((-φ : ℝ) : ℂ) * Complex.I)‖ * ‖z‖ := by rw [norm_mul, h1]
    _ = ‖z‖ := by rw [Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Exact attainment of the coordinate phase bound at `φ = Complex.arg z`:
`(exp (-i (Complex.arg z)) * z).re = ‖z‖` for every `z : ℂ` (including `z = 0`). -/
theorem re_exp_neg_I_mul_arg_eq_norm (z : ℂ) :
    (Complex.exp (-Complex.I * (Complex.arg z : ℂ)) * z).re = ‖z‖ := by
  have h : Complex.exp (-Complex.I * (Complex.arg z : ℂ)) * z = (‖z‖ : ℂ) := by
    nth_rewrite 2 [← Complex.norm_mul_exp_arg_mul_I z]
    rw [show -Complex.I * (Complex.arg z : ℂ) = -((Complex.arg z : ℂ) * Complex.I) by ring,
      Complex.exp_neg, mul_left_comm, inv_mul_cancel₀ (Complex.exp_ne_zero _), mul_one]
  rw [h, Complex.ofReal_re]

/-- Coordinatewise optimality of `risCoordOptPhase`: updating coordinate `m` to
`risCoordOptPhase Q ψ m` maximizes `(star (risPhaseVector ·) ⬝ᵥ Q *ᵥ risPhaseVector ·).re`
over all `φ : ℝ` whenever `Q` is Hermitian. -/
theorem risQuadForm_update_le_update_opt {M : ℕ} {Q : Matrix (Fin M) (Fin M) ℂ}
    (hQ : Q.IsHermitian) (ψ : Fin M → ℝ) (m : Fin M) (φ : ℝ) :
    (star (risPhaseVector (Function.update ψ m φ)) ⬝ᵥ
      Q *ᵥ risPhaseVector (Function.update ψ m φ)).re ≤
      (star (risPhaseVector (Function.update ψ m (risCoordOptPhase Q ψ m))) ⬝ᵥ
        Q *ᵥ risPhaseVector (Function.update ψ m (risCoordOptPhase Q ψ m))).re := by
  have hdouble : ∀ x : ℝ,
      (∑ m₁ ∈ Finset.univ.erase m, ∑ m₂ ∈ Finset.univ.erase m,
        Q m₁ m₂ * Complex.exp (Complex.I *
          ((Function.update ψ m x m₂ - Function.update ψ m x m₁ : ℝ) : ℂ))) =
        ∑ m₁ ∈ Finset.univ.erase m, ∑ m₂ ∈ Finset.univ.erase m,
          Q m₁ m₂ * Complex.exp (Complex.I * ((ψ m₂ - ψ m₁ : ℝ) : ℂ)) := fun x ↦
    Finset.sum_congr rfl fun m₁ hm₁ ↦ Finset.sum_congr rfl fun m₂ hm₂ ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hm₂),
        Function.update_of_ne (Finset.ne_of_mem_erase hm₁)]
  have hc : ∀ x : ℝ,
      (∑ j ∈ Finset.univ.erase m,
        Q m j * Complex.exp (Complex.I * (Function.update ψ m x j : ℂ))) =
        ∑ j ∈ Finset.univ.erase m, Q m j * Complex.exp (Complex.I * (ψ j : ℂ)) := fun x ↦
    Finset.sum_congr rfl fun j hj ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [risQuadForm_coord_decomp_re hQ, risQuadForm_coord_decomp_re hQ, hdouble φ,
    hdouble (risCoordOptPhase Q ψ m), hc φ, hc (risCoordOptPhase Q ψ m),
    Function.update_self, Function.update_self]
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ zero_le_two) _
  dsimp only [risCoordOptPhase]
  rw [re_exp_neg_I_mul_arg_eq_norm]
  exact re_exp_neg_I_mul_le_norm φ _

/-- Discrete `Δ`-bit phase quantizer projecting any continuous phase `φ : ℝ` onto
`risDiscretePhaseSet Δ` modulo `2π`. -/
@[expose]
noncomputable def risQuantizePhase (Δ : ℕ) (φ : ℝ) : ℝ :=
  let step : ℝ := 2 * Real.pi / (2 ^ Δ : ℝ)
  let b : ℕ := (Int.floor (φ / step) % (2 ^ Δ : ℤ)).toNat
  2 * Real.pi * (b : ℝ) / (2 ^ Δ : ℝ)

/-- Every quantized phase lies in `risDiscretePhaseSet Δ`. -/
theorem risQuantizePhase_mem_risDiscretePhaseSet (Δ : ℕ) (φ : ℝ) :
    risQuantizePhase Δ φ ∈ risDiscretePhaseSet Δ := by
  let q : ℤ := Int.floor (φ / (2 * Real.pi / (2 ^ Δ : ℝ)))
  have hmod_nn : 0 ≤ q % (2 ^ Δ : ℤ) := Int.emod_nonneg q (by positivity)
  have hmod_lt : q % (2 ^ Δ : ℤ) < (2 ^ Δ : ℤ) := Int.emod_lt_of_pos q (by positivity)
  refine ⟨⟨(q % (2 ^ Δ : ℤ)).toNat, (Int.toNat_lt hmod_nn).mpr (by exact_mod_cast hmod_lt)⟩, rfl⟩

/-- On `[0, 2π)`, `risQuantizePhase Δ φ` coincides with the unshifted floor quantizer
`⌊φ / (2π / 2^Δ)⌋ (2π / 2^Δ)`. -/
theorem risQuantizePhase_eq_floor_of_mem_Ico {Δ : ℕ} {φ : ℝ}
    (hφ : φ ∈ Set.Ico 0 (2 * Real.pi)) :
    risQuantizePhase Δ φ =
      (Int.floor (φ / (2 * Real.pi / (2 ^ Δ : ℝ))) : ℝ) * (2 * Real.pi / (2 ^ Δ : ℝ)) := by
  let step : ℝ := 2 * Real.pi / (2 ^ Δ : ℝ)
  have hstep_pos : 0 < step := by positivity
  have hq_nn : 0 ≤ Int.floor (φ / step) := Int.floor_nonneg.mpr (div_nonneg hφ.1 hstep_pos.le)
  have hdiv_lt : φ / step < (2 ^ Δ : ℝ) := by
    rw [div_lt_iff₀ hstep_pos]
    calc φ < 2 * Real.pi := hφ.2
      _ = (2 ^ Δ : ℝ) * step := by dsimp [step]; field_simp
  have hq_lt : Int.floor (φ / step) < (2 ^ Δ : ℤ) :=
    Int.cast_lt.mp ((Int.floor_le (φ / step)).trans_lt (by simpa using hdiv_lt))
  have htoNat :
      ((Int.floor (φ / step) % (2 ^ Δ : ℤ)).toNat : ℝ) = (Int.floor (φ / step) : ℝ) := by
    rw [Int.emod_eq_of_lt hq_nn hq_lt]
    exact_mod_cast Int.toNat_of_nonneg hq_nn
  change 2 * Real.pi * ((Int.floor (φ / step) % (2 ^ Δ : ℤ)).toNat : ℝ) / (2 ^ Δ : ℝ) =
    (Int.floor (φ / step) : ℝ) * step
  rw [htoNat]; dsimp [step]; ring

/-! ### 6. Receiver path-strength metric and alternating SPIM update -/

/-- Normalized receiver path-strength metric `ν_{i,ℓ} = (1 / N̄) ‖c̃_{i,ℓ}ᴴ y_i‖`. -/
@[expose]
noncomputable def receiverStrength {NBar : ℕ} (c y : Fin NBar → ℂ) : ℝ :=
  (NBar : ℝ)⁻¹ * ‖star c ⬝ᵥ y‖

/-- Receiver strength `receiverStrength c y` is always nonnegative. -/
theorem receiverStrength_nonneg {NBar : ℕ} (c y : Fin NBar → ℂ) :
    0 ≤ receiverStrength c y :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg NBar)) (norm_nonneg _)

/-- Top-`L_S` spatial path index recovery by sorting `Fin L` in descending order of `ν`. -/
@[expose]
noncomputable def spimTopKIndices {L : ℕ} (L_S : ℕ) (ν : Fin L → ℝ) : Finset (Fin L) :=
  (((List.finRange L).mergeSort (fun a b ↦ @decide (ν b ≤ ν a) (Classical.propDecidable _))).take
    L_S).toFinset

/-- When `L_S ≤ L`, `spimTopKIndices L_S ν` recovers exactly `L_S` distinct path indices. -/
theorem spimTopKIndices_card {L L_S : ℕ} (hLS : L_S ≤ L) (ν : Fin L → ℝ) :
    (spimTopKIndices L_S ν).card = L_S := by
  let cmp : Fin L → Fin L → Bool := fun a b ↦ @decide (ν b ≤ ν a) (Classical.propDecidable _)
  let sorted : List (Fin L) := (List.finRange L).mergeSort cmp
  have hperm := List.mergeSort_perm (List.finRange L) cmp
  have hlen : sorted.length = L := (List.Perm.length_eq hperm).trans List.length_finRange
  have hnodup : sorted.Nodup := (List.Perm.nodup_iff hperm).mpr (List.nodup_finRange L)
  have htake_nodup : (sorted.take L_S).Nodup := hnodup.sublist (List.take_sublist _ _)
  change (sorted.take L_S).toFinset.card = L_S
  rw [List.toFinset_card_of_nodup htake_nodup, List.length_take_of_le (by omega)]

/-- Threshold optimality of `spimTopKIndices`: every recovered index `i ∈ spimTopKIndices L_S ν`
has score at least that of every non-recovered index `j ∉ spimTopKIndices L_S ν`. -/
theorem spimTopKIndices_spec {L L_S : ℕ} (ν : Fin L → ℝ) {i j : Fin L}
    (hi : i ∈ spimTopKIndices L_S ν) (hj : j ∉ spimTopKIndices L_S ν) :
    ν j ≤ ν i := by
  let r : Fin L → Fin L → Prop := fun a b ↦ ν b ≤ ν a
  have : IsTrans (Fin L) r := ⟨fun _ _ _ h₁ h₂ ↦ le_trans h₂ h₁⟩
  have : Std.Total r := ⟨fun a b ↦ le_total (ν b) (ν a)⟩
  have : Std.Refl r := ⟨fun _ ↦ le_rfl⟩
  let sorted : List (Fin L) :=
    (List.finRange L).mergeSort (fun a b ↦ @decide (r a b) (Classical.propDecidable _))
  have hpair : sorted.Pairwise r := List.pairwise_mergeSort' r (List.finRange L)
  have hperm := List.mergeSort_perm (List.finRange L)
    (fun a b ↦ @decide (r a b) (Classical.propDecidable _))
  have hi_take : i ∈ sorted.take L_S := by simpa [spimTopKIndices, sorted, r] using hi
  have hj_not_take : j ∉ sorted.take L_S := by simpa [spimTopKIndices, sorted, r] using hj
  obtain ⟨k₁, hk₁_lt, hk₁_eq⟩ := List.mem_iff_getElem.mp hi_take
  obtain ⟨k₂, hk₂_lt, hk₂_eq⟩ :=
    List.mem_iff_getElem.mp ((List.Perm.mem_iff hperm).mpr (List.mem_finRange j))
  have hk₁_lt_take : k₁ < L_S :=
    lt_of_lt_of_le hk₁_lt (by rw [List.length_take]; exact Nat.min_le_left _ _)
  have hk₁_lt_sorted : k₁ < sorted.length :=
    lt_of_lt_of_le hk₁_lt (by rw [List.length_take]; exact Nat.min_le_right _ _)
  have hk₂_ge : L_S ≤ k₂ := by
    by_contra hlt
    have hk₂_lt_take : k₂ < (sorted.take L_S).length := by
      rw [List.length_take]; exact lt_min (Nat.lt_of_not_le hlt) hk₂_lt
    exact hj_not_take (by rw [← hk₂_eq, ← List.getElem_take]; exact List.getElem_mem hk₂_lt_take)
  have hrel := hpair.rel_get_of_le (a := ⟨k₁, hk₁_lt_sorted⟩) (b := ⟨k₂, hk₂_lt⟩)
    (Fin.mk_le_mk.mpr (hk₁_lt_take.le.trans hk₂_ge))
  have hk₁_val : sorted[k₁] = i := by simpa [List.getElem_take] using hk₁_eq
  rw [← hk₁_val, ← hk₂_eq]
  exact hrel

/-- One alternating SPIM update step: forms the hybrid beamformer `F_i`, updates and quantizes
RIS phase coordinate `m`, and recovers the top-`L_S` received path indices. -/
@[expose]
noncomputable def algSPIMStep {N L L_S N_S NBar M : ℕ}
    (A_C : Matrix (Fin N) (Fin L) ℂ) (idx : Fin L_S → Fin L)
    (F_fd : Matrix (Fin N) (Fin N_S) ℂ) (H_RU : Matrix (Fin NBar) (Fin M) ℂ)
    (H_BR : Matrix (Fin M) (Fin N) ℂ) (ψ : Fin M → ℝ) (m : Fin M) (Δ : ℕ)
    (C_rx : Fin L → Fin NBar → ℂ) (y : Fin NBar → ℂ) :
    Matrix (Fin N) (Fin N_S) ℂ × (Fin M → ℝ) × Finset (Fin L) :=
  let A_i := A_C * selectionMatrix idx
  let B_i := basebandNormalized N_S A_i F_fd
  let F_i := hybridBeamformer A_C idx B_i
  let Q := risQuadraticMatrix H_RU H_BR
  let ψ_next := Function.update ψ m (risQuantizePhase Δ (risCoordOptPhase Q ψ m))
  let recovered := spimTopKIndices L_S (fun ℓ ↦ receiverStrength (C_rx ℓ) y)
  (F_i, ψ_next, recovered)

/-- Soundness of `algSPIMStep` combining constant-modulus analog selection, hybrid power
normalization, discrete RIS phase feasibility, and top-`L_S` receiver index recovery. -/
theorem algSPIMStep_spec {N L L_S N_S NBar M : ℕ}
    {A_C : Matrix (Fin N) (Fin L) ℂ} (hA : HasConstantModulus A_C)
    (idx : Fin L_S → Fin L) (F_fd : Matrix (Fin N) (Fin N_S) ℂ)
    (hne : (A_C * selectionMatrix idx) * ((A_C * selectionMatrix idx).pinv * F_fd) ≠ 0)
    (H_RU : Matrix (Fin NBar) (Fin M) ℂ) (H_BR : Matrix (Fin M) (Fin N) ℂ)
    (Δ : ℕ) {ψ : Fin M → ℝ} (hψ : ∀ j, ψ j ∈ risDiscretePhaseSet Δ) (m : Fin M)
    (C_rx : Fin L → Fin NBar → ℂ) (y : Fin NBar → ℂ) (hLS : L_S ≤ L) :
    let res := algSPIMStep A_C idx F_fd H_RU H_BR ψ m Δ C_rx y
    HasConstantModulus (A_C * selectionMatrix idx) ∧
      HasHybridPower res.1 ∧
      (∀ j, res.2.1 j ∈ risDiscretePhaseSet Δ) ∧
      res.2.2.card = L_S ∧
      (∀ a ∈ res.2.2, ∀ b ∉ res.2.2,
        receiverStrength (C_rx b) y ≤ receiverStrength (C_rx a) y) := by
  refine ⟨hasConstantModulus_mul_selectionMatrix hA idx, ?_, ?_, ?_, ?_⟩
  · simpa only [algSPIMStep, hybridBeamformer] using
      hasHybridPower_basebandNormalized (N_S := N_S) hne
  · intro j
    by_cases hjm : j = m
    · subst hjm
      simp only [algSPIMStep, Function.update_self]
      exact risQuantizePhase_mem_risDiscretePhaseSet Δ _
    · simp only [algSPIMStep, Function.update_of_ne hjm]
      exact hψ j
  · exact spimTopKIndices_card hLS _
  · intro a ha b hb
    exact spimTopKIndices_spec _ ha hb

end Papers.arxiv_2603_12619
