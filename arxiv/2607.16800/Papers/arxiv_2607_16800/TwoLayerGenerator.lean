module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Athanasios Hadjidimoulas, Tirthak Patel,
   Anastasios Kyrillidis, "Identity-Paired Progressive Depth Training: When Trainability
   Persists Beyond Expressibility", arXiv:2607.16800 (v2), https://arxiv.org/abs/2607.16800.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2607_16800.CircuitArchitecture

import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Spectral Norm, Single-Qubit Wire Embeddings, and Closed-Form $\mathrm{SU}(2)$ Generators

This module formalizes spectral ($L^2$ operator) norm invariance, single-qubit wire embeddings,
and the closed-form Hermitian matrix-logarithm generator $\mathbf{G}(\boldsymbol{\phi})$ of two
appended rotation layers on $\mathrm{SU}(2)^{\otimes n}$ from Appendices A.2 and B.2 of
Hadjidimoulas, Patel, and Kyrillidis (`arXiv:2607.16800v2`).

## Source correspondence (`IP-PDT_new.tex`)

* Appendix A.2 (`2750-2876`, ): `norm_unitary_conj`,
  `norm_conjTranspose_unitary_conj`, `abs_vqeStateEnergy_le_norm`, `vqeStateEnergy_applyMat`.
* Appendix B.2 (`3198-3260`, , ,
  ): `embedSingleQubit`, `TwoLayerFlatParams`, `qubitPerturbL1`,
  `twoLayerWire`, `twoLayerUnitary`, `su2SkewPart`, `su2LogScale`, `su2Generator`,
  `exp_neg_I_smul_su2Generator`, `twoLayerGenerator`, `exp_neg_I_smul_twoLayerGenerator`.

## Formalization Notes

None.
-/

@[expose] public section
open scoped BigOperators ComplexOrder InnerProductSpace Matrix Matrix.Norms.L2Operator
namespace Papers.arxiv_2607_16800

local notation "Mat2" => Matrix (Fin 2) (Fin 2) ℂ
local notation "SU2" => Matrix.specialUnitaryGroup (Fin 2) ℂ
local notation "U2" => Matrix.unitaryGroup (Fin 2) ℂ
local notation "UGroup" n => Matrix.unitaryGroup (Fin n → Fin 2) ℂ
local notation "toECLM" => Matrix.toEuclideanCLM (𝕜 := ℂ)
local notation "esingle" => EuclideanSpace.single

/-! ### 1. Spectral Norm, Single-Qubit Wire Embeddings, and Expectation Bounds -/
lemma applyMat_eq_toEuclideanCLM {n : ℕ} (U : NQuBitMatrix n) (ψ : NQuBitState n) :
    applyMat U ψ = toECLM U ψ := (Matrix.toEuclideanCLM_apply U ψ).symm
lemma norm_unitary_mul {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (M : Matrix ι κ ℂ) : ‖U * M‖ = ‖M‖ := by
  have hU' : U.conjTranspose * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hsq : ‖U * M‖ * ‖U * M‖ = ‖M‖ * ‖M‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, ← Matrix.l2_opNorm_conjTranspose_mul_self,
      Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U.conjTranspose, hU',
      Matrix.one_mul]
  nlinarith [norm_nonneg (U * M), norm_nonneg M]
lemma norm_mul_unitary {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℂ) {U : Matrix κ κ ℂ} (hU : U ∈ Matrix.unitaryGroup κ ℂ) : ‖M * U‖ = ‖M‖ := by
  classical rw [← Matrix.l2_opNorm_conjTranspose (M * U), Matrix.conjTranspose_mul,
    norm_unitary_mul (conjTranspose_mem_unitaryGroup hU), Matrix.l2_opNorm_conjTranspose]
theorem norm_unitary_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (M : Matrix ι ι ℂ) :
    ‖U * M * U.conjTranspose‖ = ‖M‖ := by
  rw [norm_mul_unitary _ (conjTranspose_mem_unitaryGroup hU), norm_unitary_mul hU]
theorem norm_conjTranspose_unitary_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (M : Matrix ι ι ℂ) :
    ‖U.conjTranspose * M * U‖ = ‖M‖ := by
  rw [norm_mul_unitary _ hU, norm_unitary_mul (conjTranspose_mem_unitaryGroup hU)]
lemma norm_one_matrix {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    ‖(1 : Matrix ι ι ℂ)‖ = 1 := by
  obtain ⟨i⟩ := ‹Nonempty ι›; have h := Matrix.norm_apply_le_l2_opNorm (1 : Matrix ι ι ℂ) i i
  rw [Matrix.one_apply_eq, norm_one] at h; exact le_antisymm Matrix.l2_opNorm_one_le h
private lemma norm_inv {σ : Mat2} (hH : σ.IsHermitian) (hσ : σ * σ = 1) : ‖σ‖ = 1 := by
  have h : ‖σ‖ * ‖σ‖ = 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hH.eq, hσ, norm_one_matrix]
  nlinarith [norm_nonneg σ]
lemma norm_pauliI : ‖pauliI‖ = 1 := by rw [pauliI_eq_one, norm_one_matrix]
@[simp] lemma norm_pauliX : ‖pauliX‖ = 1 := norm_inv pauliX_isHermitian pauliX_mul_self
@[simp] lemma norm_pauliY : ‖pauliY‖ = 1 := norm_inv pauliY_isHermitian pauliY_mul_self
@[simp] lemma norm_pauliZ : ‖pauliZ‖ = 1 := norm_inv pauliZ_isHermitian pauliZ_mul_self
/-- Embeds a $2 \times 2$ matrix $A$ onto wire $q$ of an $n$-qubit register via Kronecker
tensoring with $\mathbf{I}_2$ on all other wires. -/
noncomputable def embedSingleQubit {n : ℕ} (q : Fin n) (A : Mat2) : NQuBitMatrix n :=
  tensorProdMat (Function.update (fun _ ↦ 1) q A)
lemma embedSingleQubit_def {n : ℕ} (q : Fin n) (A : Mat2) :
    embedSingleQubit q A = tensorProdMat (Function.update (fun _ ↦ 1) q A) := rfl
private lemma embed_split {n : ℕ} (q : Fin n) (A : Mat2) (x y : Fin n → Fin 2) :
    embedSingleQubit q A x y =
      A (x q) (y q) * ∏ i ∈ Finset.univ.erase q, (1 : Mat2) (x i) (y i) := by
  rw [embedSingleQubit_def, tensorProdMat_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ q),
    Function.update_self]
  exact congr_arg _ (Finset.prod_congr rfl fun i hi ↦
    by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])
@[simp] lemma embedSingleQubit_one {n : ℕ} (q : Fin n) : embedSingleQubit q 1 = 1 := by
  rw [embedSingleQubit_def, Function.update_eq_self, tensorProdMat_one]
@[simp] lemma embedSingleQubit_zero {n : ℕ} (q : Fin n) : embedSingleQubit q 0 = 0 := by
  ext x y; simp [embed_split]
lemma embedSingleQubit_add {n : ℕ} (q : Fin n) (A B : Mat2) :
    embedSingleQubit q (A + B) = embedSingleQubit q A + embedSingleQubit q B := by
  ext x y; simp [embed_split, add_mul]
lemma embedSingleQubit_sub {n : ℕ} (q : Fin n) (A B : Mat2) :
    embedSingleQubit q (A - B) = embedSingleQubit q A - embedSingleQubit q B := by
  ext x y; simp [embed_split, sub_mul]
lemma embedSingleQubit_smul {n : ℕ} (q : Fin n) (c : ℂ) (A : Mat2) :
    embedSingleQubit q (c • A) = c • embedSingleQubit q A := by
  ext x y; simp [embed_split, mul_assoc]
lemma embedSingleQubit_mul {n : ℕ} (q : Fin n) (A B : Mat2) :
    embedSingleQubit q (A * B) = embedSingleQubit q A * embedSingleQubit q B := by
  rw [embedSingleQubit_def, embedSingleQubit_def, embedSingleQubit_def, tensorProdMat_mul]
  congr 1; funext i; by_cases hi : i = q <;> simp [hi]
lemma embedSingleQubit_conjTranspose {n : ℕ} (q : Fin n) (A : Mat2) :
    (embedSingleQubit q A).conjTranspose = embedSingleQubit q A.conjTranspose := by
  rw [embedSingleQubit_def, embedSingleQubit_def, tensorProdMat_conjTranspose]
  congr 1; funext i; by_cases hi : i = q <;> simp [hi]
lemma embedSingleQubit_isHermitian {n : ℕ} (q : Fin n) {A : Mat2} (hA : A.IsHermitian) :
    (embedSingleQubit q A).IsHermitian := by
  change (embedSingleQubit q A).conjTranspose = _; rw [embedSingleQubit_conjTranspose, hA.eq]
theorem commute_embedSingleQubit_of_ne {n : ℕ} {q₁ q₂ : Fin n} (hne : q₁ ≠ q₂) (A B : Mat2) :
    Commute (embedSingleQubit q₁ A) (embedSingleQubit q₂ B) := by
  change embedSingleQubit q₁ A * embedSingleQubit q₂ B = _
  rw [embedSingleQubit_def, embedSingleQubit_def, tensorProdMat_mul, tensorProdMat_mul]
  congr 1; funext i; by_cases h1 : i = q₁
  · subst h1; simp [hne]
  · by_cases h2 : i = q₂ <;> simp [h1, h2, hne.symm]
/-- Star-algebra homomorphism embedding single-qubit $2 \times 2$ matrices onto wire $q$. -/
noncomputable def embedStarHom {n : ℕ} (q : Fin n) : Mat2 →⋆ₐ[ℂ] NQuBitMatrix n where
  toFun := embedSingleQubit q; map_one' := embedSingleQubit_one q
  map_mul' := embedSingleQubit_mul q; map_zero' := embedSingleQubit_zero q
  map_add' := embedSingleQubit_add q; map_star' A := (embedSingleQubit_conjTranspose q A).symm
  commutes' c := by rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
    embedSingleQubit_smul, embedSingleQubit_one]
/-- Continuous real-linear map embedding single-qubit $2 \times 2$ matrices onto wire $q$. -/
noncomputable def embedCLM {n : ℕ} (q : Fin n) : Mat2 →L[ℝ] NQuBitMatrix n :=
  ((embedStarHom q).toLinearMap.restrictScalars ℝ).toContinuousLinearMap
@[simp] lemma embedCLM_apply {n : ℕ} (q : Fin n) (A : Mat2) :
    embedCLM q A = embedSingleQubit q A := rfl
/-- Continuous real-linear evaluation map $M \mapsto M|0^n\rangle$ on $n$-qubit matrices. -/
noncomputable def evalKetCLM (n : ℕ) : NQuBitMatrix n →L[ℝ] NQuBitState n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ toECLM M (ketZero n)
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp only [RingHom.id_apply, ← Complex.coe_smul, map_smul]; rfl }
theorem embedSingleQubit_exp {n : ℕ} (q : Fin n) (A : Mat2) :
    embedSingleQubit q (NormedSpace.exp A) = NormedSpace.exp (embedSingleQubit q A) := by
  let +nondep : NormedAlgebra ℚ Mat2 := .restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ (NQuBitMatrix n) := .restrictScalars ℚ ℂ _
  exact NormedSpace.map_exp (embedStarHom q).toAlgHom
    (embedStarHom q).toLinearMap.continuous_of_finiteDimensional A
theorem norm_embedSingleQubit {n : ℕ} (q : Fin n) (A : Mat2) : ‖embedSingleQubit q A‖ = ‖A‖ := by
  refine NonUnitalStarAlgHom.norm_map (embedStarHom q) (fun X Y hXY ↦ ?_) A
  ext a b; let z : Fin n → Fin 2 := fun _ ↦ 0
  have h := congr_fun (congr_fun hXY (Function.update z q a)) (Function.update z q b)
  change embedSingleQubit q X _ _ = embedSingleQubit q Y _ _ at h
  rw [embed_split, embed_split, Function.update_self, Function.update_self,
    Finset.prod_eq_one fun i hi ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi),
        Function.update_of_ne (Finset.ne_of_mem_erase hi), Matrix.one_apply_eq]] at h
  simpa using h
theorem norm_half_embedSingleQubit_pauli {n : ℕ} (q : Fin n) {P : Mat2}
    (hP : P ∈ ({pauliX, pauliY, pauliZ} : Set Mat2)) :
    ‖(1 / 2 : ℝ) • embedSingleQubit q P‖ = 1 / 2 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_embedSingleQubit]
  rcases hP with rfl | rfl | rfl <;> simp
theorem abs_vqeStateEnergy_le_norm {n : ℕ} (M : NQuBitMatrix n) {ψ : NQuBitState n}
    (hψ : QuantumInformation.IsNormalizedState ψ) : |vqeStateEnergy M ψ| ≤ ‖M‖ := by
  rw [vqeStateEnergy_def, QuantumInformation.expectationValue_apply, ← Matrix.toEuclideanCLM_apply]
  calc |RCLike.re ⟪ψ, toECLM M ψ⟫_ℂ| ≤ ‖ψ‖ * ‖toECLM M ψ‖ :=
        (RCLike.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
    _ ≤ ‖ψ‖ * (‖toECLM M‖ * ‖ψ‖) :=
        mul_le_mul_of_nonneg_left ((toECLM M).le_opNorm ψ) (norm_nonneg _)
    _ = ‖M‖ := by rw [hψ.norm_eq_one, Matrix.l2_opNorm_toEuclideanCLM]; ring
lemma vqeStateEnergy_applyMat {n : ℕ} (H W : NQuBitMatrix n) (ψ : NQuBitState n) :
    vqeStateEnergy H (applyMat W ψ) = vqeStateEnergy (W.conjTranspose * H * W) ψ := by
  rw [vqeStateEnergy_def, vqeStateEnergy_def, QuantumInformation.expectationValue_apply,
    QuantumInformation.expectationValue_apply, applyMat_eq_toEuclideanCLM,
    Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanLin_toEuclideanLin]

/-! ### 2. Two-Layer Unitary, Closed-Form $\mathrm{SU}(2)$ Generator, and Quadratic Remainder -/
/-- Flattened Euclidean parameter space $\mathbb{R}^{6n}$ for two $n$-qubit rotation layers. -/
abbrev TwoLayerFlatParams (n : ℕ) : Type := EuclideanSpace ℝ (Fin 2 × Fin n × Fin 3)
/-- Splits a flattened $6n$-vector into two $n$-qubit rotation layer parameter blocks. -/
def unflattenTwoLayer {n : ℕ} (φ : TwoLayerFlatParams n) : LayerParams n × LayerParams n :=
  (fun q i ↦ φ.ofLp (0, q, i), fun q i ↦ φ.ofLp (1, q, i))
lemma unflattenTwoLayer_def {n : ℕ} (φ : TwoLayerFlatParams n) :
    unflattenTwoLayer φ = (fun q i ↦ φ.ofLp (0, q, i), fun q i ↦ φ.ofLp (1, q, i)) := rfl
@[simp] lemma unflattenTwoLayer_fst_apply {n : ℕ} (φ : TwoLayerFlatParams n) (q : Fin n)
    (i : Fin 3) : (unflattenTwoLayer φ).1 q i = φ.ofLp (0, q, i) := rfl
@[simp] lemma unflattenTwoLayer_snd_apply {n : ℕ} (φ : TwoLayerFlatParams n) (q : Fin n)
    (i : Fin 3) : (unflattenTwoLayer φ).2 q i = φ.ofLp (1, q, i) := rfl
@[simp] lemma unflattenTwoLayer_zero {n : ℕ} :
    unflattenTwoLayer (0 : TwoLayerFlatParams n) = (0, 0) := by ext <;> simp [unflattenTwoLayer]
/-- Packs two $n$-qubit rotation layer parameter blocks into `TwoLayerFlatParams n`. -/
def flattenTwoLayer {n : ℕ} (ξ₁ ξ₂ : LayerParams n) : TwoLayerFlatParams n :=
  WithLp.toLp 2 (fun p ↦ if p.1 = 0 then ξ₁ p.2.1 p.2.2 else ξ₂ p.2.1 p.2.2)
lemma flattenTwoLayer_def {n : ℕ} (ξ₁ ξ₂ : LayerParams n) : flattenTwoLayer ξ₁ ξ₂ =
    WithLp.toLp 2 (fun p ↦ if p.1 = 0 then ξ₁ p.2.1 p.2.2 else ξ₂ p.2.1 p.2.2) := rfl
@[simp] lemma unflattenTwoLayer_flattenTwoLayer {n : ℕ} (ξ₁ ξ₂ : LayerParams n) :
    unflattenTwoLayer (flattenTwoLayer ξ₁ ξ₂) = (ξ₁, ξ₂) := rfl
@[simp] lemma flattenTwoLayer_unflattenTwoLayer {n : ℕ} (φ : TwoLayerFlatParams n) :
    flattenTwoLayer (unflattenTwoLayer φ).1 (unflattenTwoLayer φ).2 = φ := by
  ext ⟨b, q, i⟩; fin_cases b <;> rfl
/-- Per-qubit $\ell_1$ perturbation norm $\sum_{i=0}^{2} (|\xi_{1,q,i}| + |\xi_{2,q,i}|)$ across
the two appended rotation layers. -/
def qubitPerturbL1 {n : ℕ} (φ : TwoLayerFlatParams n) (q : Fin n) : ℝ :=
  ∑ i : Fin 3, |(unflattenTwoLayer φ).1 q i| + ∑ i : Fin 3, |(unflattenTwoLayer φ).2 q i|
lemma qubitPerturbL1_def {n : ℕ} (φ : TwoLayerFlatParams n) (q : Fin n) : qubitPerturbL1 φ q =
    ∑ i : Fin 3, |(unflattenTwoLayer φ).1 q i| + ∑ i : Fin 3, |(unflattenTwoLayer φ).2 q i| := rfl
@[simp] lemma qubitPerturbL1_zero {n : ℕ} (q : Fin n) : qubitPerturbL1 0 q = 0 := by
  simp [qubitPerturbL1]
lemma qubitPerturbL1_le_sqrt_six_mul_norm {n : ℕ} (φ : TwoLayerFlatParams n) (q : Fin n) :
    qubitPerturbL1 φ q ≤ Real.sqrt 6 * ‖φ‖ := by
  have hs : qubitPerturbL1 φ q = ∑ p : Fin 2 × Fin 3, |φ.ofLp (p.1, q, p.2)| := by
    rw [qubitPerturbL1_def, Fintype.sum_prod_type, Fin.sum_univ_two]; rfl
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 2 × Fin 3))
    (fun _ ↦ (1 : ℝ)) (fun p ↦ |φ.ofLp (p.1, q, p.2)|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Nat.reduceMul, nsmul_eq_mul, mul_one, sq_abs] at hcs
  have hle : ∑ p : Fin 2 × Fin 3, φ.ofLp (p.1, q, p.2) ^ 2 ≤ ‖φ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp_rw [Real.norm_eq_abs, sq_abs]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]; refine Finset.sum_le_sum fun b _ ↦ ?_
    rw [Fintype.sum_prod_type]
    exact Finset.single_le_sum (f := fun q' ↦ ∑ i, φ.ofLp (b, q', i) ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ q)
  have hsq : qubitPerturbL1 φ q ^ 2 ≤ (Real.sqrt 6 * ‖φ‖) ^ 2 := by
    rw [hs, mul_pow, Real.sq_sqrt (by positivity)]; norm_num at hcs; nlinarith
  nlinarith [mul_nonneg (Real.sqrt_nonneg 6) (norm_nonneg φ),
    show 0 ≤ qubitPerturbL1 φ q by rw [hs]; exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _]
lemma qubitPerturbL1_lt_pi_of_norm_le_one {n : ℕ} {φ : TwoLayerFlatParams n} (hφ : ‖φ‖ ≤ 1)
    (q : Fin n) : qubitPerturbL1 φ q < Real.pi := by
  have hs6 : Real.sqrt 6 < 3 := by rw [Real.sqrt_lt' (by positivity)]; norm_num
  linarith [qubitPerturbL1_le_sqrt_six_mul_norm φ q,
    mul_le_mul_of_nonneg_left hφ (Real.sqrt_nonneg 6), Real.pi_gt_three]
/-- Single-wire parity-alternating Euler rotation gate ($\mathbf{R}^{\mathrm{inv}}$ for odd $k$,
$\mathbf{R}^{\mathrm{fwd}}$ for even $k$). -/
noncomputable def seWire (k : ℕ) (θ : EulerAngles) : Mat2 :=
  if k % 2 = 1 then rotInv θ else rotFwd θ
lemma seWire_def (k : ℕ) (θ : EulerAngles) :
    seWire k θ = if k % 2 = 1 then rotInv θ else rotFwd θ := rfl
lemma seWire_mem_su2 (k : ℕ) (θ : EulerAngles) : seWire k θ ∈ SU2 := by
  dsimp [seWire]; split_ifs
  · exact rotInv_mem_specialUnitaryGroup _
  · exact rotFwd_mem_specialUnitaryGroup _
lemma seLayer_eq_tensor_seWire {n : ℕ} (k : ℕ) (θ : LayerParams n) :
    seLayer k θ = tensorProdMat (fun q ↦ seWire k (θ q)) := by
  rw [seLayer_def]; split_ifs with hk
  · rw [rotInvLayer_def]; simp [seWire, hk]
  · rw [rotFwdLayer_def]; simp [seWire, hk]
lemma pauli_props {P : Mat2} (hP : P ∈ ({pauliX, pauliY, pauliZ} : Set Mat2)) :
    P.IsHermitian ∧ P * P = 1 ∧ ‖P‖ = 1 := by
  rcases hP with rfl | rfl | rfl
  · exact ⟨pauliX_isHermitian, pauliX_mul_self, norm_pauliX⟩
  · exact ⟨pauliY_isHermitian, pauliY_mul_self, norm_pauliY⟩
  · exact ⟨pauliZ_isHermitian, pauliZ_mul_self, norm_pauliZ⟩
lemma contDiff_pauliRot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : WithTop ℕ∞} (σ : Mat2) {f : E → ℝ} (hf : ContDiff ℝ m f) :
    ContDiff ℝ m (fun x ↦ pauliRot σ (f x)) :=
  ((Complex.ofRealCLM.contDiff.comp (Real.contDiff_cos.comp (hf.div_const 2))).smul
    contDiff_const).sub (((contDiff_const (c := Complex.I)).mul
      (Complex.ofRealCLM.contDiff.comp (Real.contDiff_sin.comp (hf.div_const 2)))).smul
      contDiff_const)
lemma contDiff_seWire {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : WithTop ℕ∞} (k : ℕ) {f : E → EulerAngles} (hf : ∀ i, ContDiff ℝ m (fun x ↦ f x i)) :
    ContDiff ℝ m (fun x ↦ seWire k (f x)) := by
  dsimp [seWire]; split_ifs
  · exact ((contDiff_pauliRot pauliX (hf 2).neg).mul (contDiff_pauliRot pauliZ (hf 1).neg)).mul
      (contDiff_pauliRot pauliY (hf 0).neg)
  · exact ((contDiff_pauliRot pauliY (hf 0)).mul (contDiff_pauliRot pauliZ (hf 1))).mul
      (contDiff_pauliRot pauliX (hf 2))
lemma hasDerivAt_pauliRot_scale (σ : Mat2) (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ pauliRot σ (s * u)) (-(s / 2 : ℝ) • (Complex.I • σ)) 0 := by
  have hl : HasDerivAt (fun u : ℝ ↦ s * u / 2) (s / 2) 0 := by
    simpa [mul_div_assoc] using ((hasDerivAt_id (0 : ℝ)).const_mul s).div_const (2 : ℝ)
  refine (((hl.cos.ofReal_comp).smul_const (1 : Mat2)).sub
    ((hl.sin.ofReal_comp.const_mul Complex.I).smul_const σ)).congr_deriv ?_
  ext i j; simp [Complex.real_smul]; ring
/-- Single-qubit product unitary $w_q(\boldsymbol{\phi}_q) \in \mathrm{SU}(2)$ across the two
appended rotation layers at depth $D$ around reference angles `θ_ref`. -/
noncomputable def twoLayerWire (D : ℕ) (θ_ref ξ₁ ξ₂ : EulerAngles) : Mat2 :=
  (if (D + 1) % 2 = 1 then rotInv (θ_ref + ξ₂) else rotFwd (θ_ref + ξ₂)) *
    (if D % 2 = 1 then rotInv (θ_ref + ξ₁) else rotFwd (θ_ref + ξ₁))
lemma twoLayerWire_def (D : ℕ) (θ_ref ξ₁ ξ₂ : EulerAngles) : twoLayerWire D θ_ref ξ₁ ξ₂ =
    (if (D + 1) % 2 = 1 then rotInv (θ_ref + ξ₂) else rotFwd (θ_ref + ξ₂)) *
      (if D % 2 = 1 then rotInv (θ_ref + ξ₁) else rotFwd (θ_ref + ξ₁)) := rfl
lemma twoLayerWire_eq_seWire (D : ℕ) (θ_ref ξ₁ ξ₂ : EulerAngles) :
    twoLayerWire D θ_ref ξ₁ ξ₂ = seWire (D + 1) (θ_ref + ξ₂) * seWire D (θ_ref + ξ₁) := rfl
@[simp] lemma twoLayerWire_zero (D : ℕ) (θ_ref : EulerAngles) : twoLayerWire D θ_ref 0 0 = 1 := by
  rw [twoLayerWire_def, add_zero]; by_cases h : D % 2 = 1
  · rw [ite_eq_right (by omega : (D + 1) % 2 ≠ 1), ite_eq_left h, rotFwd_mul_rotInv]
  · rw [ite_eq_left (by omega : (D + 1) % 2 = 1), ite_eq_right h, rotInv_mul_rotFwd]
lemma twoLayerWire_mem_specialUnitaryGroup (D : ℕ) (θ_ref ξ₁ ξ₂ : EulerAngles) :
    twoLayerWire D θ_ref ξ₁ ξ₂ ∈ SU2 := by
  rw [twoLayerWire_eq_seWire]; exact Submonoid.mul_mem _ (seWire_mem_su2 _ _) (seWire_mem_su2 _ _)
/-- Global $n$-qubit unitary $\mathbf{W}(\boldsymbol{\phi}) = \mathbf{W}_{D+1}\mathbf{W}_D$ of the
two appended rotation layers around reference `θ_ref`. -/
noncomputable def twoLayerUnitary {n : ℕ} (D : ℕ) (θ_ref : LayerParams n)
    (φ : TwoLayerFlatParams n) : NQuBitMatrix n :=
  seLayer (D + 1) (θ_ref + (unflattenTwoLayer φ).2) * seLayer D (θ_ref + (unflattenTwoLayer φ).1)
lemma twoLayerUnitary_def {n : ℕ} (D : ℕ) (θ_ref : LayerParams n) (φ : TwoLayerFlatParams n) :
    twoLayerUnitary D θ_ref φ = seLayer (D + 1) (θ_ref + (unflattenTwoLayer φ).2) *
      seLayer D (θ_ref + (unflattenTwoLayer φ).1) := rfl
theorem twoLayerUnitary_eq_tensorProdMat {n : ℕ} (D : ℕ) (θ_ref : LayerParams n)
    (φ : TwoLayerFlatParams n) : twoLayerUnitary D θ_ref φ = tensorProdMat (fun q ↦
      twoLayerWire D (θ_ref q) ((unflattenTwoLayer φ).1 q) ((unflattenTwoLayer φ).2 q)) := by
  rw [twoLayerUnitary_def, seLayer_eq_tensor_seWire, seLayer_eq_tensor_seWire, tensorProdMat_mul]
  rfl
@[simp] theorem twoLayerUnitary_zero {n : ℕ} (D : ℕ) (θ_ref : LayerParams n) :
    twoLayerUnitary D θ_ref 0 = 1 := by rw [twoLayerUnitary_eq_tensorProdMat]; simp
lemma twoLayerUnitary_mem_unitaryGroup {n : ℕ} (D : ℕ) (θ_ref : LayerParams n)
    (φ : TwoLayerFlatParams n) : twoLayerUnitary D θ_ref φ ∈ UGroup n :=
  mem_unitaryGroup_of_mem_localSU2Subgroup
    (mul_mem_localSU2Subgroup (seLayer_mem_localSU2Subgroup _ _) (seLayer_mem_localSU2Subgroup _ _))
theorem seCircuit_jitterExpand {n : ℕ} (U_ent : NQuBitMatrix n) {D : ℕ} (hD : 1 ≤ D)
    (θ_ref ξ₁ ξ₂ : LayerParams n) (θ : Fin D → LayerParams n) :
    seCircuit U_ent (D + 2) (jitterExpand θ_ref ξ₁ ξ₂ θ) =
      twoLayerUnitary D θ_ref (flattenTwoLayer ξ₁ ξ₂) * seCircuit U_ent D θ := by
  rw [seCircuit_add_two_of_pos U_ent hD, jitterExpand_def, appendTwoLayers_last,
    appendTwoLayers_castSucc_last, twoLayerUnitary_def, unflattenTwoLayer_flattenTwoLayer]
  simp only [appendTwoLayers_castSucc_castSucc]
/-- Hermitian skew-imaginary part $\frac{i}{2}(w - w^\dagger)$ of a $2 \times 2$ matrix $w$. -/
noncomputable def su2SkewPart (w : Mat2) : Mat2 := (Complex.I / 2) • (w - w.conjTranspose)
lemma su2SkewPart_def (w : Mat2) : su2SkewPart w = (Complex.I / 2) • (w - w.conjTranspose) := rfl
@[simp] lemma su2SkewPart_one : su2SkewPart 1 = 0 := by simp [su2SkewPart]
lemma isHermitian_su2SkewPart (w : Mat2) : (su2SkewPart w).IsHermitian := by
  change (su2SkewPart w).conjTranspose = _; rw [su2SkewPart_def, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]; ext i j; simp; ring
theorem su2SkewPart_eq_pauli_sum {w : Mat2} (hw : w ∈ SU2) : su2SkewPart w =
    (-(w 1 0).im : ℂ) • pauliX + ((w 1 0).re : ℂ) • pauliY + (-(w 0 0).im : ℂ) • pauliZ := by
  have h11 := specialUnitaryGroup_apply_one_one hw
  have h01 := specialUnitaryGroup_apply_zero_one hw
  ext i j; fin_cases i <;> fin_cases j <;>
    (apply Complex.ext <;> simp [su2SkewPart, h11, h01] <;> ring)
private lemma eq_re_sub_I_skew {w : Mat2} (hw : w ∈ SU2) :
    w = ((w 0 0).re : ℂ) • 1 - Complex.I • su2SkewPart w := by
  have h11 := specialUnitaryGroup_apply_one_one hw
  have h01 := specialUnitaryGroup_apply_zero_one hw
  ext i j; fin_cases i <;> fin_cases j <;>
    (apply Complex.ext <;> simp [su2SkewPart, h11, h01] <;> ring)
theorem su2SkewPart_mul_self {w : Mat2} (hw : w ∈ SU2) :
    su2SkewPart w * su2SkewPart w = ((1 - (w 0 0).re ^ 2 : ℝ) : ℂ) • 1 := by
  have hn : (w 0 0).re ^ 2 + (w 0 0).im ^ 2 + (w 1 0).re ^ 2 + (w 1 0).im ^ 2 = 1 := by
    have h := specialUnitaryGroup_norm_sq_add_norm_sq hw
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at h; linarith
  rw [su2SkewPart_eq_pauli_sum hw]; ext i j; fin_cases i <;> fin_cases j <;>
    (apply Complex.ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two, pow_two] <;> nlinarith)
lemma re_sq_le_one {w : Mat2} (hw : w ∈ SU2) : (w 0 0).re ^ 2 ≤ 1 := by
  have h := specialUnitaryGroup_norm_sq_add_norm_sq hw
  rw [Complex.sq_norm, Complex.normSq_apply] at h
  nlinarith [sq_nonneg (w 0 0).im, sq_nonneg ‖w 1 0‖]
lemma norm_su2SkewPart {w : Mat2} (hw : w ∈ SU2) :
    ‖su2SkewPart w‖ = √(1 - (w 0 0).re ^ 2) := by
  have hle : 0 ≤ 1 - (w 0 0).re ^ 2 := sub_nonneg.mpr (re_sq_le_one hw)
  have hsq : ‖su2SkewPart w‖ * ‖su2SkewPart w‖ = 1 - (w 0 0).re ^ 2 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, (isHermitian_su2SkewPart w).eq,
      su2SkewPart_mul_self hw, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hle,
      norm_one_matrix, mul_one]
  nlinarith [norm_nonneg (su2SkewPart w), Real.sqrt_nonneg (1 - (w 0 0).re ^ 2),
    Real.mul_self_sqrt hle]
lemma norm_su2_sub_one_sq {w : Mat2} (hw : w ∈ SU2) :
    ‖w - 1‖ * ‖w - 1‖ = 2 * (1 - (w 0 0).re) := by
  have h11 := specialUnitaryGroup_apply_one_one hw
  have h01 := specialUnitaryGroup_apply_zero_one hw
  have hs : w + w.conjTranspose = ((2 * (w 0 0).re : ℝ) : ℂ) • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      apply Complex.ext <;> simp [h11, h01, two_mul, add_comm]
  have hp : (w - 1).conjTranspose * (w - 1) = ((2 * (1 - (w 0 0).re) : ℝ) : ℂ) • 1 := by
    have h : w.conjTranspose * w = 1 := Matrix.mem_unitaryGroup_iff'.mp hw.1
    calc (w - 1).conjTranspose * (w - 1) = w.conjTranspose * w - (w + w.conjTranspose) + 1 := by
          rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul, Matrix.mul_sub,
            Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one]; abel
      _ = _ := by rw [h, hs]; ext i j; simp; ring
  rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hp, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by nlinarith [re_sq_le_one hw]), norm_one_matrix, mul_one]
/-- Principal $\mathrm{SU}(2)$ logarithm scaling factor $\arccos(u)/\sqrt{1 - u^2}$ (equal to $1$
when $\sqrt{1 - u^2} = 0$). -/
noncomputable def su2LogScale (u : ℝ) : ℝ :=
  if √(1 - u ^ 2) = 0 then 1 else Real.arccos u / √(1 - u ^ 2)
lemma su2LogScale_def (u : ℝ) :
    su2LogScale u = if √(1 - u ^ 2) = 0 then 1 else Real.arccos u / √(1 - u ^ 2) := rfl
@[simp] lemma su2LogScale_one : su2LogScale 1 = 1 := by simp [su2LogScale]
/-- Closed-form Hermitian generator $g(w) = i \log w$ of a single-qubit $\mathrm{SU}(2)$ matrix
$w$ with $\mathrm{Re}(w_{0,0}) > -1$, satisfying $\exp(-i g(w)) = w$. -/
noncomputable def su2Generator (w : Mat2) : Mat2 := (su2LogScale (w 0 0).re : ℂ) • su2SkewPart w
lemma su2Generator_def (w : Mat2) : su2Generator w = (su2LogScale (w 0 0).re : ℂ) • su2SkewPart w :=
  rfl
theorem isHermitian_su2Generator (w : Mat2) : (su2Generator w).IsHermitian := by
  change (su2Generator w).conjTranspose = _; rw [su2Generator_def, Matrix.conjTranspose_smul,
    (isHermitian_su2SkewPart w).eq, Complex.star_def, Complex.conj_ofReal]
@[simp] theorem su2Generator_one : su2Generator 1 = 0 := by simp [su2Generator]
theorem exp_neg_I_smul_su2Generator {w : Mat2} (hw : w ∈ SU2) (hu : -1 < (w 0 0).re) :
    NormedSpace.exp (-Complex.I • su2Generator w) = w := by
  set u := (w 0 0).re with hu_def; have h1u : 0 ≤ 1 - u ^ 2 := sub_nonneg.mpr (re_sq_le_one hw)
  by_cases hr : √(1 - u ^ 2) = 0
  · have hskew : su2SkewPart w = 0 := by rw [← norm_eq_zero, norm_su2SkewPart hw]; exact hr
    rw [su2Generator_def, hskew, smul_zero, smul_zero, NormedSpace.exp_zero, eq_re_sub_I_skew hw,
      ← hu_def, show u = 1 by nlinarith [Real.sqrt_eq_zero'.mp hr], hskew]; simp
  · set r := √(1 - u ^ 2); set σ : Mat2 := ((r⁻¹ : ℝ) : ℂ) • su2SkewPart w
    have hσ : σ * σ = 1 := by
      dsimp [σ]; rw [Matrix.smul_mul, Matrix.mul_smul, su2SkewPart_mul_self hw, ← hu_def]
      ext i j; simp only [Matrix.smul_apply, Matrix.one_apply, Complex.real_smul, smul_eq_mul]
      split_ifs
      · rw [mul_one, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.sq_sqrt h1u]
        exact_mod_cast (by field_simp [hr] : r⁻¹ * r⁻¹ * r ^ 2 = 1)
      · simp
    have hlhs : pauliRot σ (2 * Real.arccos u) = w := by
      rw [pauliRot_def, (by ring : 2 * Real.arccos u / 2 = Real.arccos u),
        Real.cos_arccos (by linarith) (by nlinarith [re_sq_le_one hw]), Real.sin_arccos,
        eq_re_sub_I_skew hw, ← hu_def]
      ext i j; simp only [σ, r, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.ofReal_inv]
      have hrc : Complex.I * (√(1 - u ^ 2) : ℂ) * (√(1 - u ^ 2) : ℂ)⁻¹ = Complex.I := by
        rw [mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr), mul_one]
      simpa [mul_assoc] using congr_arg (((u : ℂ) * (1 : Mat2) i j) - · * su2SkewPart w i j) hrc
    have hrhs : -((Complex.I * ((2 * Real.arccos u : ℝ) / 2 : ℂ)) • σ) =
        -Complex.I • su2Generator w := by
      rw [su2Generator_def, ← hu_def, su2LogScale_def, ite_eq_right hr]
      ext i j; simp only [σ, r, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
    rw [← hrhs, ← pauliRot_eq_exp hσ (2 * Real.arccos u), hlhs]
private lemma norm_pauliRot_sub_one_le {σ : Mat2} (hH : σ.IsHermitian) (hσ : σ * σ = 1) (α : ℝ) :
    ‖pauliRot σ α - 1‖ ≤ |α| / 2 := by
  have hp : (pauliRot σ α - 1).conjTranspose * (pauliRot σ α - 1) =
      ((2 - 2 * Real.cos (α / 2) : ℝ) : ℂ) • 1 := by
    have hu : (pauliRot σ α).conjTranspose * pauliRot σ α = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (pauliRot_mem_unitaryGroup hH hσ α)
    have hs : pauliRot σ α + (pauliRot σ α).conjTranspose = ((2 * Real.cos (α / 2) : ℝ) : ℂ) • 1 :=
      by rw [pauliRot_conjTranspose hH, pauliRot_def, pauliRot_def, (by ring : -α / 2 = -(α / 2)),
           Real.cos_neg, Real.sin_neg]
         ext i j; simp [-Complex.ofReal_cos, -Complex.ofReal_sin]; ring
    calc (pauliRot σ α - 1).conjTranspose * (pauliRot σ α - 1)
        = (pauliRot σ α).conjTranspose * pauliRot σ α -
            (pauliRot σ α + (pauliRot σ α).conjTranspose) + 1 := by
          rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul,
            Matrix.mul_sub, Matrix.mul_sub, one_mul, mul_one, mul_one]; abel
      _ = _ := by rw [hu, hs]; ext i j; simp [-Complex.ofReal_cos]; ring
  have hsq : ‖pauliRot σ α - 1‖ * ‖pauliRot σ α - 1‖ ≤ (|α| / 2) ^ 2 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hp, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by linarith [Real.cos_le_one (α / 2)]), norm_one_matrix,
      mul_one, div_pow, sq_abs]
    linarith [Real.one_sub_sq_div_two_le_cos (x := α / 2)]
  nlinarith [norm_nonneg (pauliRot σ α - 1), abs_nonneg α]
private lemma norm_unitary_mul_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U₁ U₂ V₁ V₂ : Matrix ι ι ℂ} (hU₂ : U₂ ∈ Matrix.unitaryGroup ι ℂ)
    (hV₁ : V₁ ∈ Matrix.unitaryGroup ι ℂ) : ‖U₁ * V₁ - U₂ * V₂‖ ≤ ‖U₁ - U₂‖ + ‖V₁ - V₂‖ := by
  rw [show U₁ * V₁ - U₂ * V₂ = (U₁ - U₂) * V₁ + U₂ * (V₁ - V₂) by
    rw [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel]]
  exact (norm_add_le _ _).trans_eq (by rw [norm_mul_unitary _ hV₁, norm_unitary_mul hU₂])
lemma norm_twoLayerWire_sub_one_le (D : ℕ) (θ_ref ξ₁ ξ₂ : EulerAngles) :
    ‖twoLayerWire D θ_ref ξ₁ ξ₂ - 1‖ ≤ (∑ i : Fin 3, |ξ₁ i| + ∑ i : Fin 3, |ξ₂ i|) / 2 := by
  have hp : ∀ (σ : Mat2), σ.IsHermitian → σ * σ = 1 → ∀ a b, ‖pauliRot σ (a + b) - pauliRot σ a‖ ≤
      |b| / 2 := fun σ hH hσ a b ↦ by
    rw [show pauliRot σ (a + b) - pauliRot σ a = pauliRot σ a * (pauliRot σ b - 1) by
      rw [pauliRot_add hσ, Matrix.mul_sub, mul_one],
      norm_unitary_mul (pauliRot_mem_unitaryGroup hH hσ a)]
    exact norm_pauliRot_sub_one_le hH hσ b
  have hse : ∀ k ξ, ‖seWire k (θ_ref + ξ) - seWire k θ_ref‖ ≤ (∑ i : Fin 3, |ξ i|) / 2 :=
    fun k ξ ↦ by
      have hf : ‖rotFwd (θ_ref + ξ) - rotFwd θ_ref‖ ≤ (∑ i : Fin 3, |ξ i|) / 2 := by
        rw [rotFwd_def, rotFwd_def, Fin.sum_univ_three]
        have hy : ‖rotY ((θ_ref + ξ) 0) - rotY (θ_ref 0)‖ ≤ |ξ 0| / 2 := by
          rw [rotY_def, rotY_def]; exact hp pauliY pauliY_isHermitian pauliY_mul_self _ _
        have hz : ‖rotZ ((θ_ref + ξ) 1) - rotZ (θ_ref 1)‖ ≤ |ξ 1| / 2 := by
          rw [rotZ_def, rotZ_def]; exact hp pauliZ pauliZ_isHermitian pauliZ_mul_self _ _
        have hx : ‖rotX ((θ_ref + ξ) 2) - rotX (θ_ref 2)‖ ≤ |ξ 2| / 2 := by
          rw [rotX_def, rotX_def]; exact hp pauliX pauliX_isHermitian pauliX_mul_self _ _
        linarith [norm_unitary_mul_sub (rotY_mem_unitaryGroup (θ_ref 0))
            (rotZ_mem_unitaryGroup ((θ_ref + ξ) 1))
            (U₁ := rotY ((θ_ref + ξ) 0)) (V₂ := rotZ (θ_ref 1)),
          norm_unitary_mul_sub (Submonoid.mul_mem _ (rotY_mem_unitaryGroup (θ_ref 0))
            (rotZ_mem_unitaryGroup (θ_ref 1))) (rotX_mem_unitaryGroup ((θ_ref + ξ) 2))
            (U₁ := rotY ((θ_ref + ξ) 0) * rotZ ((θ_ref + ξ) 1)) (V₂ := rotX (θ_ref 2))]
      dsimp [seWire]; split_ifs
      · rw [rotInv_eq_conjTranspose_rotFwd, rotInv_eq_conjTranspose_rotFwd,
          ← Matrix.conjTranspose_sub, Matrix.l2_opNorm_conjTranspose]; exact hf
      · exact hf
  have h0 : seWire (D + 1) θ_ref * seWire D θ_ref = 1 := by
    have h := twoLayerWire_zero D θ_ref; rw [twoLayerWire_eq_seWire, add_zero] at h; exact h
  rw [twoLayerWire_eq_seWire, ← h0]; linarith [norm_unitary_mul_sub (seWire_mem_su2 (D + 1) θ_ref).1
    (seWire_mem_su2 D (θ_ref + ξ₁)).1 (U₁ := seWire (D + 1) (θ_ref + ξ₂)) (V₂ := seWire D θ_ref),
    hse (D + 1) ξ₂, hse D ξ₁]
theorem neg_one_lt_re_twoLayerWire (D : ℕ) (θ_ref ξ₁ ξ₂ : EulerAngles)
    (hξ : ∑ i : Fin 3, |ξ₁ i| + ∑ i : Fin 3, |ξ₂ i| < Real.pi) :
    -1 < (twoLayerWire D θ_ref ξ₁ ξ₂ 0 0).re := by
  nlinarith [norm_su2_sub_one_sq (twoLayerWire_mem_specialUnitaryGroup D θ_ref ξ₁ ξ₂),
    norm_twoLayerWire_sub_one_le D θ_ref ξ₁ ξ₂, norm_nonneg (twoLayerWire D θ_ref ξ₁ ξ₂ - 1),
    Real.pi_lt_four]
/-- Commuting sum $\mathbf{G}(\boldsymbol{\phi}) = \sum_q \iota_q(g_q(\boldsymbol{\phi}_q))$ of
single-qubit Hermitian generators for `twoLayerUnitary`. -/
noncomputable def twoLayerGenerator {n : ℕ} (D : ℕ) (θ_ref : LayerParams n)
    (φ : TwoLayerFlatParams n) : NQuBitMatrix n :=
  ∑ q : Fin n, embedSingleQubit q (su2Generator
    (twoLayerWire D (θ_ref q) ((unflattenTwoLayer φ).1 q) ((unflattenTwoLayer φ).2 q)))
lemma twoLayerGenerator_def {n : ℕ} (D : ℕ) (θ_ref : LayerParams n) (φ : TwoLayerFlatParams n) :
    twoLayerGenerator D θ_ref φ = ∑ q : Fin n, embedSingleQubit q
      (su2Generator (twoLayerWire D (θ_ref q) ((unflattenTwoLayer φ).1 q)
        ((unflattenTwoLayer φ).2 q))) := rfl
theorem isHermitian_twoLayerGenerator {n : ℕ} (D : ℕ) (θ_ref : LayerParams n)
    (φ : TwoLayerFlatParams n) : (twoLayerGenerator D θ_ref φ).IsHermitian := by
  change (twoLayerGenerator D θ_ref φ).conjTranspose = _; rw [twoLayerGenerator_def,
    Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun q _ ↦ embedSingleQubit_isHermitian q (isHermitian_su2Generator _)
@[simp] theorem twoLayerGenerator_zero {n : ℕ} (D : ℕ) (θ_ref : LayerParams n) :
    twoLayerGenerator D θ_ref 0 = 0 := by simp [twoLayerGenerator]
theorem exp_neg_I_smul_twoLayerGenerator {n : ℕ} (D : ℕ) (θ_ref : LayerParams n)
    {φ : TwoLayerFlatParams n} (hφ : ∀ q : Fin n, qubitPerturbL1 φ q < Real.pi) :
    NormedSpace.exp (-Complex.I • twoLayerGenerator D θ_ref φ) = twoLayerUnitary D θ_ref φ := by
  have hexp_sum : ∀ g : Fin n → Mat2, NormedSpace.exp (∑ q, embedSingleQubit q (g q)) =
      tensorProdMat (fun q ↦ NormedSpace.exp (g q)) := fun g ↦ by
    let +nondep : NormedAlgebra ℚ (NQuBitMatrix n) := .restrictScalars ℚ ℂ _
    suffices ∀ s : Finset (Fin n), NormedSpace.exp (∑ q ∈ s, embedSingleQubit q (g q)) =
        tensorProdMat (fun q ↦ if q ∈ s then NormedSpace.exp (g q) else 1) by simpa using this .univ
    intro s; induction s using Finset.cons_induction with
    | empty => simp [NormedSpace.exp_zero]
    | cons q t hqt ih =>
      rw [Finset.sum_cons, NormedSpace.exp_add_of_commute (Commute.sum_right _ _ _ fun i hi ↦
        commute_embedSingleQubit_of_ne (ne_of_mem_of_not_mem hi hqt).symm _ _),
        ← embedSingleQubit_exp, ih, embedSingleQubit_def, tensorProdMat_mul]
      congr 1; funext i; by_cases hi : i = q
      · subst hi; simp [hqt]
      · simp [hi]
  rw [twoLayerGenerator_def, Finset.smul_sum]; simp_rw [← embedSingleQubit_smul]
  rw [hexp_sum, twoLayerUnitary_eq_tensorProdMat]; congr 1; funext q
  exact exp_neg_I_smul_su2Generator (twoLayerWire_mem_specialUnitaryGroup _ _ _ _)
    (neg_one_lt_re_twoLayerWire _ _ _ _ (hφ q))

end Papers.arxiv_2607_16800
