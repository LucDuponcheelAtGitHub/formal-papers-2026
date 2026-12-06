module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Klein, Mario Ohlberger, Thomas
   Schuster, "Adaptive Reduced-Basis Trust-Region Methods for Defect Identification in Elastic
   Materials", arXiv:2605.19896 (v1), https://arxiv.org/abs/2605.19896. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19896.ElasticDomain

import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Stored Energy Densities, Affine Stiffness Forms, and Isotropic Hooke–Lamé Bridge
(`arXiv:2605.19896v1`)

Formalization of Assumption 2.1, the induced parametric affine stiffness forms $A(q)$ on
$V = H^1_{\Gamma_D}(\Omega; \mathbb{R}^3)$, Fréchet differentiability $\partial_q A$, and the
isotropic Hooke–Lamé stored-energy bridge from Sections 2.1, 2.3, and 5.1 of *Adaptive
Reduced-Basis Trust-Region Methods for Defect Identification in Elastic Materials*
(`arXiv:2605.19896v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_19896.StoredEnergyComponent`, `Papers.arxiv_2605_19896.StoredEnergySystem`:
  quadratic stored-energy components $C_0, C_p$ and parametric affine decomposition
  `\eqref{eq:linear_decomp_stored_energy}` with major symmetry `\eqref{eq:major_symmetry}` and
  uniform ellipticity `\eqref{eq:coercivity}`.
* `Papers.arxiv_2605_19896.symStrainMatrix`, `Papers.arxiv_2605_19896.elasticForm`,
  `Papers.arxiv_2605_19896.AffineElasticSystem`, `Papers.arxiv_2605_19896.affineBilinForm`,
  `Papers.arxiv_2605_19896.affineBilinLinear`,
  `Papers.arxiv_2605_19896.hasFDerivAt_affineBilinForm`:
  induced symmetric uniformly coercive bilinear forms `\eqref{eq:def_bilinear_form}` and affine
  operator `\eqref{eq:A_affine}` on `StateV cfg`.
* `Papers.arxiv_2605_19896.isotropicTensor`,
  `Papers.arxiv_2605_19896.isotropicStoredEnergyComponent`,
  `Papers.arxiv_2605_19896.elasticForm_isotropicStoredEnergyComponent_eq`,
  `Papers.arxiv_2605_19896.exists_isotropic_storedEnergy_witness`: isotropic Hooke–Lamé tensor
  and joint 3D non-vacuity witness.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2605.19896v1`), Assumption 2.1,
`\eqref{eq:def_bilinear_form}`, `\eqref{eq:A_affine}`,
and Section 5.1.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_19896

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Matrix NNReal

/-! ### 1. Quadratic Stored Energy Components and Parametric System (Assumption 2.1) -/

section StoredEnergy

private lemma sq_le_mul_of_quad_nonneg {a b c : ℝ} (hc0 : 0 ≤ c)
    (hquad : ∀ t : ℝ, 0 ≤ a + 2 * t * b + t ^ 2 * c) : b ^ 2 ≤ a * c := by
  rcases eq_or_lt_of_le hc0 with rfl | hc_pos
  · have hb0 : b = 0 := by
      by_contra hbne
      have hneg := hquad (-(a + 1) / (2 * b))
      have hmul : 2 * (-(a + 1) / (2 * b)) * b = -(a + 1) := by field_simp
      rw [mul_zero, add_zero, hmul] at hneg; linarith
    rw [hb0]; norm_num
  · have hmin := hquad (-b / c)
    have hsimpl : a + 2 * (-b / c) * b + (-b / c) ^ 2 * c = a - b ^ 2 / c := by field_simp; ring
    rw [hsimpl] at hmin
    exact (div_le_iff₀ hc_pos).mp (by linarith)

/-- A single measurable quadratic stored-energy component `C(x, Y) = \frac{1}{2} \mathbb{C}(x)Y : Y`
with linear Hooke stress tensor `tensor x` satisfying minor symmetry, major symmetry,
essential boundedness, and nonnegative semicoercivity on `\Omega`. -/
structure StoredEnergyComponent (cfg : ElasticBodyConfig) where
  /-- Linearized Hooke stress tensor `Y \mapsto \nabla_Y C(x, Y)`. -/
  tensor : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ
  /-- Measurability of every entry `x \mapsto (\mathbb{C}(x) Y)_{ij}` on `\Omega`. -/
  aestronglyMeasurable_entry : ∀ (Y : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3),
    AEStronglyMeasurable (fun x ↦ tensor x Y i j)
      (volume.restrict (cfg.Ω : Set (EuclideanSpace ℝ (Fin 3))))
  /-- Left minor symmetry: `\mathbb{C}(x)(Y_{\mathrm{sym}}) = \mathbb{C}(x)(Y)`. -/
  minorSymmLeft : ∀ (x : EuclideanSpace ℝ (Fin 3)) (Y : Matrix (Fin 3) (Fin 3) ℝ),
    tensor x (symPart3 Y) = tensor x Y
  /-- Right minor symmetry: `(\mathbb{C}(x) Y)^\top = \mathbb{C}(x) Y`. -/
  minorSymmRight : ∀ (x : EuclideanSpace ℝ (Fin 3)) (Y : Matrix (Fin 3) (Fin 3) ℝ),
    (tensor x Y)ᵀ = tensor x Y
  /-- Major symmetry `\eqref{eq:major_symmetry}`: `\mathbb{C}(x)Y : Z = Y : \mathbb{C}(x)Z`. -/
  majorSymm : ∀ (x : EuclideanSpace ℝ (Fin 3)) (Y Z : Matrix (Fin 3) (Fin 3) ℝ),
    frobeniusInner (tensor x Y) Z = frobeniusInner Y (tensor x Z)
  /-- Nonnegative coercivity constant `\alpha \ge 0` (`\kappa_p` in `\eqref{eq:coercivity}`). -/
  α : ℝ
  /-- Essential upper bound `\beta \ge 0` (`\mu_p` in `\eqref{eq:coercivity}`). -/
  β : ℝ
  /-- Nonnegativity of `\alpha`. -/
  hα_nonneg : 0 ≤ α
  /-- Nonnegativity of `\beta`. -/
  hβ_nonneg : 0 ≤ β
  /-- Almost-everywhere lower bound `\alpha \|Y_{\mathrm{sym}}\|_F² \le \mathbb{C}(x)Y : Y`. -/
  coercive_ae :
    ∀ᵐ x ∂volume.restrict (cfg.Ω : Set (EuclideanSpace ℝ (Fin 3))),
      ∀ Y : Matrix (Fin 3) (Fin 3) ℝ,
        α * frobeniusNormSq (symPart3 Y) ≤ frobeniusInner (tensor x Y) Y
  /-- Almost-everywhere upper bound `\mathbb{C}(x)Y : Y \le \beta \|Y_{\mathrm{sym}}\|_F²`. -/
  bounded_ae :
    ∀ᵐ x ∂volume.restrict (cfg.Ω : Set (EuclideanSpace ℝ (Fin 3))),
      ∀ Y : Matrix (Fin 3) (Fin 3) ℝ,
        frobeniusInner (tensor x Y) Y ≤ β * frobeniusNormSq (symPart3 Y)

/-- Quadratic stored energy density `C(x, Y) = \frac{1}{2} \mathbb{C}(x)Y : Y`. -/
def StoredEnergyComponent.energy {cfg : ElasticBodyConfig} (C : StoredEnergyComponent cfg)
    (x : EuclideanSpace ℝ (Fin 3)) (Y : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (1 / 2 : ℝ) * frobeniusInner (C.tensor x Y) Y

/-- Explicit formula `C.energy x Y = (1 / 2) * frobeniusInner (C.tensor x Y) Y`. -/
theorem StoredEnergyComponent.energy_def {cfg : ElasticBodyConfig} (C : StoredEnergyComponent cfg)
    (x : EuclideanSpace ℝ (Fin 3)) (Y : Matrix (Fin 3) (Fin 3) ℝ) :
    C.energy x Y = (1 / 2 : ℝ) * frobeniusInner (C.tensor x Y) Y := by rfl

@[simp]
theorem StoredEnergyComponent.energy_zero {cfg : ElasticBodyConfig} (C : StoredEnergyComponent cfg)
    (x : EuclideanSpace ℝ (Fin 3)) : C.energy x 0 = 0 := by
  simp [StoredEnergyComponent.energy_def]

@[simp]
theorem StoredEnergyComponent.energy_smul {cfg : ElasticBodyConfig} (C : StoredEnergyComponent cfg)
    (x : EuclideanSpace ℝ (Fin 3)) (c : ℝ) (Y : Matrix (Fin 3) (Fin 3) ℝ) :
    C.energy x (c • Y) = c ^ 2 * C.energy x Y := by
  simp only [StoredEnergyComponent.energy_def, map_smul, frobeniusInner_smul_left,
    frobeniusInner_smul_right]
  ring

@[simp]
theorem StoredEnergyComponent.energy_symPart3 {cfg : ElasticBodyConfig}
    (C : StoredEnergyComponent cfg) (x : EuclideanSpace ℝ (Fin 3))
    (Y : Matrix (Fin 3) (Fin 3) ℝ) :
    C.energy x (symPart3 Y) = C.energy x Y := by
  rw [StoredEnergyComponent.energy_def, StoredEnergyComponent.energy_def, C.minorSymmLeft x Y,
    frobeniusInner_symPart3_right (C.minorSymmRight x Y)]

/-- Second-order Taylor identity verifying `\nabla_Y C(x, Y) = C.tensor x Y`. -/
theorem StoredEnergyComponent.energy_add_smul {cfg : ElasticBodyConfig}
    (C : StoredEnergyComponent cfg) (x : EuclideanSpace ℝ (Fin 3))
    (Y Z : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) :
    C.energy x (Y + t • Z) =
      C.energy x Y + t * frobeniusInner (C.tensor x Y) Z + t ^ 2 * C.energy x Z := by
  simp only [StoredEnergyComponent.energy_def, map_add, map_smul, frobeniusInner_add_left,
    frobeniusInner_add_right, frobeniusInner_smul_left, frobeniusInner_smul_right]
  rw [C.majorSymm x Z Y, frobeniusInner_comm Z]; ring

/-- Almost-everywhere Cauchy--Schwarz upper bound for `C.tensor`. -/
theorem StoredEnergyComponent.abs_frobeniusInner_tensor_le_ae {cfg : ElasticBodyConfig}
    (C : StoredEnergyComponent cfg) :
    ∀ᵐ x ∂volume.restrict (cfg.Ω : Set (EuclideanSpace ℝ (Fin 3))),
      ∀ Y Z : Matrix (Fin 3) (Fin 3) ℝ,
        |frobeniusInner (C.tensor x Y) Z| ≤
          C.β * Real.sqrt (frobeniusNormSq (symPart3 Y)) *
            Real.sqrt (frobeniusNormSq (symPart3 Z)) := by
  filter_upwards [C.coercive_ae, C.bounded_ae] with x hcoer hbdd Y Z
  set a := frobeniusInner (C.tensor x Y) Y
  set b := frobeniusInner (C.tensor x Y) Z
  set c := frobeniusInner (C.tensor x Z) Z
  have hc0 : 0 ≤ c := (mul_nonneg C.hα_nonneg (frobeniusNormSq_nonneg _)).trans (hcoer Z)
  have hquad : ∀ t : ℝ, 0 ≤ a + 2 * t * b + t ^ 2 * c := fun t ↦ by
    have h0 := (mul_nonneg C.hα_nonneg (frobeniusNormSq_nonneg _)).trans (hcoer (Y + t • Z))
    have hexp : frobeniusInner (C.tensor x (Y + t • Z)) (Y + t • Z) =
        a + 2 * t * b + t ^ 2 * c := by
      simp only [map_add, map_smul, frobeniusInner_add_left, frobeniusInner_add_right,
        frobeniusInner_smul_left, frobeniusInner_smul_right]
      rw [C.majorSymm x Z Y, frobeniusInner_comm Z]; ring
    linarith
  have hbsq := sq_le_mul_of_quad_nonneg hc0 hquad
  have hprod : a * c ≤ (C.β * Real.sqrt (frobeniusNormSq (symPart3 Y)) *
      Real.sqrt (frobeniusNormSq (symPart3 Z))) ^ 2 := by
    refine (mul_le_mul (hbdd Y) (hbdd Z) hc0
      (mul_nonneg C.hβ_nonneg (frobeniusNormSq_nonneg _))).trans_eq ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (frobeniusNormSq_nonneg _),
      Real.sq_sqrt (frobeniusNormSq_nonneg _)]; ring
  exact abs_le.mpr (abs_le_of_sq_le_sq' (hbsq.trans hprod)
    (mul_nonneg (mul_nonneg C.hβ_nonneg (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)))

/-- Almost-everywhere Frobenius bound `\|\mathbb{C}(x)Y\|_F² ≤ \beta² \|Y_{\mathrm{sym}}\|_F²`. -/
theorem StoredEnergyComponent.frobeniusNormSq_tensor_le_ae {cfg : ElasticBodyConfig}
    (C : StoredEnergyComponent cfg) :
    ∀ᵐ x ∂volume.restrict (cfg.Ω : Set (EuclideanSpace ℝ (Fin 3))),
      ∀ Y : Matrix (Fin 3) (Fin 3) ℝ,
        frobeniusNormSq (C.tensor x Y) ≤ C.β ^ 2 * frobeniusNormSq (symPart3 Y) := by
  filter_upwards [C.abs_frobeniusInner_tensor_le_ae] with x hcs Y
  rcases eq_or_lt_of_le (frobeniusNormSq_nonneg (C.tensor x Y)) with h0 | hpos
  · rw [← h0]; exact mul_nonneg (sq_nonneg C.β) (frobeniusNormSq_nonneg _)
  · have hinner := hcs Y (C.tensor x Y)
    rw [symPart3_eq_self_of_transpose_eq (C.minorSymmRight x Y), ← frobeniusNormSq_def,
      abs_of_nonneg (frobeniusNormSq_nonneg _)] at hinner
    have hle : Real.sqrt (frobeniusNormSq (C.tensor x Y)) *
        Real.sqrt (frobeniusNormSq (C.tensor x Y)) ≤
        C.β * Real.sqrt (frobeniusNormSq (symPart3 Y)) *
          Real.sqrt (frobeniusNormSq (C.tensor x Y)) := by
      rwa [Real.mul_self_sqrt (frobeniusNormSq_nonneg _)]
    have hpow := pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (le_of_mul_le_mul_right hle (Real.sqrt_pos.mpr hpos)) 2
    rwa [Real.sq_sqrt (frobeniusNormSq_nonneg _), mul_pow,
      Real.sq_sqrt (frobeniusNormSq_nonneg _)] at hpow

/-- Parametric affine stored-energy decomposition
`C_q(x, Y) = C_0(x, Y) + \sum_{p=1}^{N_Q} q_p C_p(x, Y)` over `Qad qa qb` (Assumption 2.1). -/
structure StoredEnergySystem (cfg : ElasticBodyConfig) (N_Q : ℕ) where
  /-- Background stored-energy component `C_0`. -/
  C0 : StoredEnergyComponent cfg
  /-- Affine basis stored-energy components `C_p`. -/
  Cp : Fin N_Q → StoredEnergyComponent cfg
  /-- Lower parameter box bounds `q_a`. -/
  qa : Fin N_Q → ℝ
  /-- Upper parameter box bounds `q_b`. -/
  qb : Fin N_Q → ℝ
  /-- Nonnegativity of lower box bounds. -/
  hqa_nonneg : ∀ p, 0 ≤ qa p
  /-- Compatibility of lower and upper box bounds (`Q_ad ≠ ∅`). -/
  hqa_le_qb : ∀ p, qa p ≤ qb p
  /-- Uniform coercivity constant `\alpha_{\min} > 0` on `Qad qa qb`. -/
  αMin : ℝ
  /-- Strict positivity of `\alpha_{\min}`. -/
  hαMin_pos : 0 < αMin
  /-- Uniform coercivity across `Qad qa qb`. -/
  total_coercive_ae :
    ∀ q ∈ Qad qa qb,
      ∀ᵐ x ∂volume.restrict (cfg.Ω : Set (EuclideanSpace ℝ (Fin 3))),
        ∀ Y : Matrix (Fin 3) (Fin 3) ℝ,
          αMin * frobeniusNormSq (symPart3 Y) ≤
            frobeniusInner (C0.tensor x Y + ∑ p, q p • (Cp p).tensor x Y) Y

/-- Parametric Hooke stress tensor `Y \mapsto \nabla_Y C_q(x, Y)`. -/
def StoredEnergySystem.totalTensor {cfg : ElasticBodyConfig} {N_Q : ℕ}
    (sys : StoredEnergySystem cfg N_Q) (q : ParamQ N_Q) (x : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
  sys.C0.tensor x + ∑ p : Fin N_Q, q p • (sys.Cp p).tensor x

/-- Parametric stored energy `C_q(x, Y) = C_0(x, Y) + \sum_{p} q_p C_p(x, Y)`
(`\eqref{eq:linear_decomp_stored_energy}`). -/
def StoredEnergySystem.totalEnergy {cfg : ElasticBodyConfig} {N_Q : ℕ}
    (sys : StoredEnergySystem cfg N_Q) (q : ParamQ N_Q) (x : EuclideanSpace ℝ (Fin 3))
    (Y : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  sys.C0.energy x Y + ∑ p : Fin N_Q, q p * (sys.Cp p).energy x Y

/-- Explicit affine decomposition of `sys.totalTensor q x`. -/
theorem StoredEnergySystem.totalTensor_def {cfg : ElasticBodyConfig} {N_Q : ℕ}
    (sys : StoredEnergySystem cfg N_Q) (q : ParamQ N_Q) (x : EuclideanSpace ℝ (Fin 3)) :
    sys.totalTensor q x = sys.C0.tensor x + ∑ p : Fin N_Q, q p • (sys.Cp p).tensor x := by rfl

@[simp]
theorem StoredEnergySystem.totalTensor_apply {cfg : ElasticBodyConfig} {N_Q : ℕ}
    (sys : StoredEnergySystem cfg N_Q) (q : ParamQ N_Q) (x : EuclideanSpace ℝ (Fin 3))
    (Y : Matrix (Fin 3) (Fin 3) ℝ) :
    sys.totalTensor q x Y =
      sys.C0.tensor x Y + ∑ p : Fin N_Q, q p • (sys.Cp p).tensor x Y := by
  simp [StoredEnergySystem.totalTensor_def]

/-- Explicit affine decomposition of `sys.totalEnergy q x Y`. -/
theorem StoredEnergySystem.totalEnergy_def {cfg : ElasticBodyConfig} {N_Q : ℕ}
    (sys : StoredEnergySystem cfg N_Q) (q : ParamQ N_Q) (x : EuclideanSpace ℝ (Fin 3))
    (Y : Matrix (Fin 3) (Fin 3) ℝ) :
    sys.totalEnergy q x Y = sys.C0.energy x Y + ∑ p : Fin N_Q, q p * (sys.Cp p).energy x Y := by
  rfl

@[simp]
theorem StoredEnergySystem.totalEnergy_zero {cfg : ElasticBodyConfig} {N_Q : ℕ}
    (sys : StoredEnergySystem cfg N_Q) (q : ParamQ N_Q) (x : EuclideanSpace ℝ (Fin 3)) :
    sys.totalEnergy q x 0 = 0 := by
  simp [StoredEnergySystem.totalEnergy_def]

/-- Quadratic energy identity `C_q(x, Y) = \frac{1}{2} \nabla_Y C_q(x, Y) : Y`. -/
theorem StoredEnergySystem.totalEnergy_eq_half_frobeniusInner {cfg : ElasticBodyConfig} {N_Q : ℕ}
    (sys : StoredEnergySystem cfg N_Q) (q : ParamQ N_Q) (x : EuclideanSpace ℝ (Fin 3))
    (Y : Matrix (Fin 3) (Fin 3) ℝ) :
    sys.totalEnergy q x Y = (1 / 2 : ℝ) * frobeniusInner (sys.totalTensor q x Y) Y := by
  simp only [StoredEnergySystem.totalEnergy_def, StoredEnergySystem.totalTensor_apply,
    StoredEnergyComponent.energy_def, frobeniusInner_add_left, frobeniusInner_sum_left,
    frobeniusInner_smul_left, mul_add, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun p _ ↦ by ring

/-- Left minor symmetry of `totalTensor q x`. -/
theorem StoredEnergySystem.totalTensor_minorSymmLeft {cfg : ElasticBodyConfig} {N_Q : ℕ}
    (sys : StoredEnergySystem cfg N_Q) (q : ParamQ N_Q) (x : EuclideanSpace ℝ (Fin 3))
    (Y : Matrix (Fin 3) (Fin 3) ℝ) :
    sys.totalTensor q x (symPart3 Y) = sys.totalTensor q x Y := by
  simp only [StoredEnergySystem.totalTensor_apply, sys.C0.minorSymmLeft x Y]
  congr 1; exact Finset.sum_congr rfl fun p _ ↦ by rw [(sys.Cp p).minorSymmLeft x Y]

/-- Right minor symmetry of `totalTensor q x`. -/
theorem StoredEnergySystem.totalTensor_minorSymmRight {cfg : ElasticBodyConfig} {N_Q : ℕ}
    (sys : StoredEnergySystem cfg N_Q) (q : ParamQ N_Q) (x : EuclideanSpace ℝ (Fin 3))
    (Y : Matrix (Fin 3) (Fin 3) ℝ) :
    (sys.totalTensor q x Y)ᵀ = sys.totalTensor q x Y := by
  simp only [StoredEnergySystem.totalTensor_apply, Matrix.transpose_add, Matrix.transpose_sum,
    Matrix.transpose_smul, sys.C0.minorSymmRight x Y]
  congr 1; exact Finset.sum_congr rfl fun p _ ↦ by rw [(sys.Cp p).minorSymmRight x Y]

/-- Major symmetry (`\eqref{eq:major_symmetry}`) of `totalTensor q x`. -/
theorem StoredEnergySystem.totalTensor_majorSymm {cfg : ElasticBodyConfig} {N_Q : ℕ}
    (sys : StoredEnergySystem cfg N_Q) (q : ParamQ N_Q) (x : EuclideanSpace ℝ (Fin 3))
    (Y Z : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusInner (sys.totalTensor q x Y) Z = frobeniusInner Y (sys.totalTensor q x Z) := by
  simp only [StoredEnergySystem.totalTensor_apply, frobeniusInner_add_left,
    frobeniusInner_add_right, frobeniusInner_sum_left, frobeniusInner_sum_right,
    frobeniusInner_smul_left, frobeniusInner_smul_right, sys.C0.majorSymm x Y Z]
  congr 1; exact Finset.sum_congr rfl fun p _ ↦ by rw [(sys.Cp p).majorSymm x Y Z]

/-- Uniform upper bound `\mu_{\max}` for `totalTensor q x` across `Qad qa qb`. -/
theorem StoredEnergySystem.totalTensor_bounded_ae {cfg : ElasticBodyConfig} {N_Q : ℕ}
    (sys : StoredEnergySystem cfg N_Q) {q : ParamQ N_Q} (hq : q ∈ Qad sys.qa sys.qb) :
    ∀ᵐ x ∂volume.restrict (cfg.Ω : Set (EuclideanSpace ℝ (Fin 3))),
      ∀ Y : Matrix (Fin 3) (Fin 3) ℝ,
        frobeniusInner (sys.totalTensor q x Y) Y ≤
          (sys.C0.β + ∑ p : Fin N_Q, sys.qb p * (sys.Cp p).β) *
            frobeniusNormSq (symPart3 Y) := by
  rw [mem_Qad_iff] at hq
  filter_upwards [sys.C0.bounded_ae,
    ae_all_iff.mpr fun p : Fin N_Q ↦ (sys.Cp p).bounded_ae,
    ae_all_iff.mpr fun p : Fin N_Q ↦ (sys.Cp p).coercive_ae] with x h0 hp_bdd hp_coer Y
  simp only [StoredEnergySystem.totalTensor_apply, frobeniusInner_add_left,
    frobeniusInner_sum_left, frobeniusInner_smul_left, add_mul, Finset.sum_mul]
  refine add_le_add (h0 Y) (Finset.sum_le_sum fun p _ ↦ ?_)
  have hnonneg : 0 ≤ frobeniusInner ((sys.Cp p).tensor x Y) Y :=
    (mul_nonneg (sys.Cp p).hα_nonneg (frobeniusNormSq_nonneg _)).trans (hp_coer p Y)
  calc q p * frobeniusInner ((sys.Cp p).tensor x Y) Y
      ≤ sys.qb p * frobeniusInner ((sys.Cp p).tensor x Y) Y :=
        mul_le_mul_of_nonneg_right (hq p).2 hnonneg
    _ ≤ sys.qb p * ((sys.Cp p).β * frobeniusNormSq (symPart3 Y)) :=
        mul_le_mul_of_nonneg_left (hp_bdd p Y) ((sys.hqa_nonneg p).trans (hq p).1 |>.trans (hq p).2)
    _ = sys.qb p * (sys.Cp p).β * frobeniusNormSq (symPart3 Y) := by ring

/-- Construct a `StoredEnergySystem` whenever `0 < C0.α + ∑ p, qa p * (Cp p).α`. -/
def StoredEnergySystem.ofComponentCoercive {cfg : ElasticBodyConfig} {N_Q : ℕ}
    (C0 : StoredEnergyComponent cfg) (Cp : Fin N_Q → StoredEnergyComponent cfg)
    (qa qb : Fin N_Q → ℝ) (hqa_nonneg : ∀ p, 0 ≤ qa p) (hqa_le_qb : ∀ p, qa p ≤ qb p)
    (hα_pos : 0 < C0.α + ∑ p : Fin N_Q, qa p * (Cp p).α) :
    StoredEnergySystem cfg N_Q where
  C0 := C0; Cp := Cp; qa := qa; qb := qb
  hqa_nonneg := hqa_nonneg; hqa_le_qb := hqa_le_qb
  αMin := C0.α + ∑ p : Fin N_Q, qa p * (Cp p).α
  hαMin_pos := hα_pos
  total_coercive_ae q hq := by
    rw [mem_Qad_iff] at hq
    filter_upwards [C0.coercive_ae,
      ae_all_iff.mpr fun p : Fin N_Q ↦ (Cp p).coercive_ae] with x h0 hp Y
    simp only [frobeniusInner_add_left, frobeniusInner_sum_left, frobeniusInner_smul_left,
      add_mul, Finset.sum_mul]
    refine add_le_add (h0 Y) (Finset.sum_le_sum fun p _ ↦ ?_)
    calc qa p * (Cp p).α * frobeniusNormSq (symPart3 Y)
        = qa p * ((Cp p).α * frobeniusNormSq (symPart3 Y)) := by ring
      _ ≤ qa p * frobeniusInner ((Cp p).tensor x Y) Y :=
          mul_le_mul_of_nonneg_left (hp p Y) (hqa_nonneg p)
      _ ≤ q p * frobeniusInner ((Cp p).tensor x Y) Y :=
          mul_le_mul_of_nonneg_right (hq p).1
            ((mul_nonneg (Cp p).hα_nonneg (frobeniusNormSq_nonneg _)).trans (hp p Y))

@[simp]
theorem StoredEnergySystem.ofComponentCoercive_C0 {cfg : ElasticBodyConfig} {N_Q : ℕ}
    (C0 : StoredEnergyComponent cfg) (Cp : Fin N_Q → StoredEnergyComponent cfg)
    (qa qb : Fin N_Q → ℝ) (hqa_nonneg : ∀ p, 0 ≤ qa p) (hqa_le_qb : ∀ p, qa p ≤ qb p)
    (hα_pos : 0 < C0.α + ∑ p : Fin N_Q, qa p * (Cp p).α) :
    (StoredEnergySystem.ofComponentCoercive C0 Cp qa qb hqa_nonneg hqa_le_qb hα_pos).C0 = C0 := by
  rfl

@[simp]
theorem StoredEnergySystem.ofComponentCoercive_Cp {cfg : ElasticBodyConfig} {N_Q : ℕ}
    (C0 : StoredEnergyComponent cfg) (Cp : Fin N_Q → StoredEnergyComponent cfg)
    (qa qb : Fin N_Q → ℝ) (hqa_nonneg : ∀ p, 0 ≤ qa p) (hqa_le_qb : ∀ p, qa p ≤ qb p)
    (hα_pos : 0 < C0.α + ∑ p : Fin N_Q, qa p * (Cp p).α) :
    (StoredEnergySystem.ofComponentCoercive C0 Cp qa qb hqa_nonneg hqa_le_qb hα_pos).Cp = Cp := by
  rfl

@[simp]
theorem StoredEnergySystem.ofComponentCoercive_qa {cfg : ElasticBodyConfig} {N_Q : ℕ}
    (C0 : StoredEnergyComponent cfg) (Cp : Fin N_Q → StoredEnergyComponent cfg)
    (qa qb : Fin N_Q → ℝ) (hqa_nonneg : ∀ p, 0 ≤ qa p) (hqa_le_qb : ∀ p, qa p ≤ qb p)
    (hα_pos : 0 < C0.α + ∑ p : Fin N_Q, qa p * (Cp p).α) :
    (StoredEnergySystem.ofComponentCoercive C0 Cp qa qb hqa_nonneg hqa_le_qb hα_pos).qa = qa := by
  rfl

@[simp]
theorem StoredEnergySystem.ofComponentCoercive_qb {cfg : ElasticBodyConfig} {N_Q : ℕ}
    (C0 : StoredEnergyComponent cfg) (Cp : Fin N_Q → StoredEnergyComponent cfg)
    (qa qb : Fin N_Q → ℝ) (hqa_nonneg : ∀ p, 0 ≤ qa p) (hqa_le_qb : ∀ p, qa p ≤ qb p)
    (hα_pos : 0 < C0.α + ∑ p : Fin N_Q, qa p * (Cp p).α) :
    (StoredEnergySystem.ofComponentCoercive C0 Cp qa qb hqa_nonneg hqa_le_qb hα_pos).qb = qb := by
  rfl

@[simp]
theorem StoredEnergySystem.ofComponentCoercive_αMin {cfg : ElasticBodyConfig} {N_Q : ℕ}
    (C0 : StoredEnergyComponent cfg) (Cp : Fin N_Q → StoredEnergyComponent cfg)
    (qa qb : Fin N_Q → ℝ) (hqa_nonneg : ∀ p, 0 ≤ qa p) (hqa_le_qb : ∀ p, qa p ≤ qb p)
    (hα_pos : 0 < C0.α + ∑ p : Fin N_Q, qa p * (Cp p).α) :
    (StoredEnergySystem.ofComponentCoercive C0 Cp qa qb hqa_nonneg hqa_le_qb hα_pos).αMin =
      C0.α + ∑ p : Fin N_Q, qa p * (Cp p).α := by rfl

end StoredEnergy

/-! ### 2. Induced Parametric Bilinear Forms `A(q)` and Isotropic Bridge -/

section BilinearForms

/-- Pointwise symmetric strain matrix `\varepsilon(u)(x)` of `u : SobolevH1Vec cfg.Ω`. -/
def symStrainMatrix {cfg : ElasticBodyConfig} (u : TauCeti.PDE.SobolevH1Vec cfg.Ω)
    (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ TauCeti.PDE.sobolevSymmStrainL u i j x

/-- Explicit matrix-constructor formula for `symStrainMatrix u x`. -/
theorem symStrainMatrix_def {cfg : ElasticBodyConfig} (u : TauCeti.PDE.SobolevH1Vec cfg.Ω)
    (x : EuclideanSpace ℝ (Fin 3)) :
    symStrainMatrix u x = Matrix.of fun i j ↦ TauCeti.PDE.sobolevSymmStrainL u i j x := by rfl

@[simp]
theorem symStrainMatrix_apply {cfg : ElasticBodyConfig} (u : TauCeti.PDE.SobolevH1Vec cfg.Ω)
    (x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    symStrainMatrix u x i j = TauCeti.PDE.sobolevSymmStrainL u i j x := by rfl

/-- The pointwise strain matrix `symStrainMatrix u x` is symmetric everywhere. -/
theorem symStrainMatrix_transpose {cfg : ElasticBodyConfig} (u : TauCeti.PDE.SobolevH1Vec cfg.Ω)
    (x : EuclideanSpace ℝ (Fin 3)) : (symStrainMatrix u x)ᵀ = symStrainMatrix u x := by
  ext i j
  simp only [Matrix.transpose_apply, symStrainMatrix_apply, TauCeti.PDE.sobolevSymmStrainL_symm]

@[simp]
theorem symPart3_symStrainMatrix {cfg : ElasticBodyConfig} (u : TauCeti.PDE.SobolevH1Vec cfg.Ω)
    (x : EuclideanSpace ℝ (Fin 3)) :
    symPart3 (symStrainMatrix u x) = symStrainMatrix u x :=
  symPart3_eq_self_of_transpose_eq (symStrainMatrix_transpose u x)

private lemma symStrainMatrix_add_ae {cfg : ElasticBodyConfig}
    (u v : TauCeti.PDE.SobolevH1Vec cfg.Ω) :
    ∀ᵐ x ∂volume.restrict (cfg.Ω : Set (EuclideanSpace ℝ (Fin 3))),
      symStrainMatrix (u + v) x = symStrainMatrix u x + symStrainMatrix v x := by
  have hae : ∀ i j : Fin 3,
      ∀ᵐ x ∂volume.restrict (cfg.Ω : Set (EuclideanSpace ℝ (Fin 3))),
        TauCeti.PDE.sobolevSymmStrainL (u + v) i j x =
          TauCeti.PDE.sobolevSymmStrainL u i j x + TauCeti.PDE.sobolevSymmStrainL v i j x :=
    fun i j ↦ by
      rw [map_add, PiLp.add_apply, PiLp.add_apply]
      exact Lp.coeFn_add _ _
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (hae i)] with x hx
  ext i j; exact hx i j

private lemma symStrainMatrix_smul_ae {cfg : ElasticBodyConfig} (c : ℝ)
    (u : TauCeti.PDE.SobolevH1Vec cfg.Ω) :
    ∀ᵐ x ∂volume.restrict (cfg.Ω : Set (EuclideanSpace ℝ (Fin 3))),
      symStrainMatrix (c • u) x = c • symStrainMatrix u x := by
  have hae : ∀ i j : Fin 3,
      ∀ᵐ x ∂volume.restrict (cfg.Ω : Set (EuclideanSpace ℝ (Fin 3))),
        TauCeti.PDE.sobolevSymmStrainL (c • u) i j x =
          c * TauCeti.PDE.sobolevSymmStrainL u i j x :=
    fun i j ↦ by
      rw [map_smul, PiLp.smul_apply, PiLp.smul_apply]
      exact Lp.coeFn_smul c _
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (hae i)] with x hx
  ext i j; exact hx i j

/-- Integrability of the pointwise squared Frobenius strain norm `‖ε(u)(x)‖_F²` on `\Omega`. -/
theorem integrable_frobeniusNormSq_symStrainMatrix {cfg : ElasticBodyConfig}
    (u : TauCeti.PDE.SobolevH1Vec cfg.Ω) :
    Integrable (fun x ↦ frobeniusNormSq (symStrainMatrix u x))
      (volume.restrict (cfg.Ω : Set (EuclideanSpace ℝ (Fin 3)))) := by
  simp only [frobeniusNormSq_def, frobeniusInner_def, symStrainMatrix_apply]
  refine integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ ?_
  exact ((Lp.memLp (TauCeti.PDE.sobolevSymmStrainL u i j)).norm.integrable_sq).congr
    (Filter.Eventually.of_forall fun _ ↦ by simp only [sq, Real.norm_eq_abs, abs_mul_abs_self])

/-- Identity between the `L¹` integral of `‖ε(u)(x)‖_F²` and `‖sobolevSymmStrainL u‖_{L²}²`. -/
theorem integral_frobeniusNormSq_symStrainMatrix {cfg : ElasticBodyConfig}
    (u : TauCeti.PDE.SobolevH1Vec cfg.Ω) :
    ∫ x in (cfg.Ω : Set (EuclideanSpace ℝ (Fin 3))), frobeniusNormSq (symStrainMatrix u x) =
      ‖TauCeti.PDE.sobolevSymmStrainL u‖ ^ 2 := by
  simp only [frobeniusNormSq_def, frobeniusInner_def, symStrainMatrix_apply]
  have hint : ∀ i j : Fin 3,
      Integrable (fun x ↦ TauCeti.PDE.sobolevSymmStrainL u i j x *
        TauCeti.PDE.sobolevSymmStrainL u i j x)
        (volume.restrict (cfg.Ω : Set (EuclideanSpace ℝ (Fin 3)))) := fun i j ↦
    ((Lp.memLp (TauCeti.PDE.sobolevSymmStrainL u i j)).norm.integrable_sq).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp only [sq, Real.norm_eq_abs, abs_mul_abs_self])
  rw [integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint i j, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint i j, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Lp.integral_norm_sq_eq_norm_sq (TauCeti.PDE.sobolevSymmStrainL u i j)]
  exact integral_congr_ae
    (Filter.Eventually.of_forall fun _ ↦ by simp only [sq, Real.norm_eq_abs, abs_mul_abs_self])

private lemma aestronglyMeasurable_elasticIntegrand {cfg : ElasticBodyConfig}
    (C : StoredEnergyComponent cfg) (u v : TauCeti.PDE.SobolevH1Vec cfg.Ω) :
    AEStronglyMeasurable
      (fun x ↦ frobeniusInner (C.tensor x (symStrainMatrix u x)) (symStrainMatrix v x))
      (volume.restrict (cfg.Ω : Set (EuclideanSpace ℝ (Fin 3)))) := by
  have hexp : ∀ x, frobeniusInner (C.tensor x (symStrainMatrix u x)) (symStrainMatrix v x) =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
        TauCeti.PDE.sobolevSymmStrainL u a b x *
          C.tensor x (Matrix.single a b (1 : ℝ)) i j *
          TauCeti.PDE.sobolevSymmStrainL v i j x := by
    intro x
    have hdecomp : symStrainMatrix u x =
        ∑ a : Fin 3, ∑ b : Fin 3,
          TauCeti.PDE.sobolevSymmStrainL u a b x • Matrix.single a b (1 : ℝ) := by
      ext k l
      simp only [symStrainMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single k (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [ha])
          (fun hk ↦ absurd (Finset.mem_univ k) hk),
        Finset.sum_eq_single l (fun b _ hb ↦ by simp [hb])
          (fun hl ↦ absurd (Finset.mem_univ l) hl)]
      simp
    rw [hdecomp, map_sum]
    simp_rw [map_sum, map_smul, frobeniusInner_sum_left, frobeniusInner_smul_left,
      frobeniusInner_def, symStrainMatrix_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hexp]
  refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun a _ ↦
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun b _ ↦
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_
  exact (((Lp.memLp _).aestronglyMeasurable).mul
    (C.aestronglyMeasurable_entry (Matrix.single a b (1 : ℝ)) i j)).mul
    ((Lp.memLp _).aestronglyMeasurable)

private lemma integrable_elasticIntegrand {cfg : ElasticBodyConfig}
    (C : StoredEnergyComponent cfg) (u v : TauCeti.PDE.SobolevH1Vec cfg.Ω) :
    Integrable
      (fun x ↦ frobeniusInner (C.tensor x (symStrainMatrix u x)) (symStrainMatrix v x))
      (volume.restrict (cfg.Ω : Set (EuclideanSpace ℝ (Fin 3)))) := by
  refine Integrable.mono'
    (((integrable_frobeniusNormSq_symStrainMatrix u).add
      (integrable_frobeniusNormSq_symStrainMatrix v)).const_mul (C.β / 2))
    (aestronglyMeasurable_elasticIntegrand C u v) ?_
  filter_upwards [C.abs_frobeniusInner_tensor_le_ae] with x hcs
  have hle := hcs (symStrainMatrix u x) (symStrainMatrix v x)
  simp only [symPart3_symStrainMatrix] at hle
  rw [← Real.norm_eq_abs] at hle
  have h2 : Real.sqrt (frobeniusNormSq (symStrainMatrix u x)) *
      Real.sqrt (frobeniusNormSq (symStrainMatrix v x)) ≤
      (frobeniusNormSq (symStrainMatrix u x) + frobeniusNormSq (symStrainMatrix v x)) / 2 := by
    nlinarith [sq_nonneg (Real.sqrt (frobeniusNormSq (symStrainMatrix u x)) -
        Real.sqrt (frobeniusNormSq (symStrainMatrix v x))),
      Real.sq_sqrt (frobeniusNormSq_nonneg (symStrainMatrix u x)),
      Real.sq_sqrt (frobeniusNormSq_nonneg (symStrainMatrix v x))]
  calc ‖frobeniusInner (C.tensor x (symStrainMatrix u x)) (symStrainMatrix v x)‖
      ≤ C.β * (Real.sqrt (frobeniusNormSq (symStrainMatrix u x)) *
          Real.sqrt (frobeniusNormSq (symStrainMatrix v x))) := by
        simpa only [mul_assoc] using hle
    _ ≤ C.β * ((frobeniusNormSq (symStrainMatrix u x) +
          frobeniusNormSq (symStrainMatrix v x)) / 2) := mul_le_mul_of_nonneg_left h2 C.hβ_nonneg
    _ = C.β / 2 * ((fun x ↦ frobeniusNormSq (symStrainMatrix u x)) +
          fun x ↦ frobeniusNormSq (symStrainMatrix v x)) x := by
        simp only [Pi.add_apply]; ring

private lemma memLp_sqrt_frobeniusNormSq {cfg : ElasticBodyConfig}
    (u : TauCeti.PDE.SobolevH1Vec cfg.Ω) :
    MemLp (fun x ↦ Real.sqrt (frobeniusNormSq (symStrainMatrix u x))) 2
      (volume.restrict (cfg.Ω : Set (EuclideanSpace ℝ (Fin 3)))) := by
  have hmeas : AEStronglyMeasurable (fun x ↦ Real.sqrt (frobeniusNormSq (symStrainMatrix u x)))
      (volume.restrict (cfg.Ω : Set (EuclideanSpace ℝ (Fin 3)))) := by
    refine Real.continuous_sqrt.comp_aestronglyMeasurable ?_
    simp only [frobeniusNormSq_def, frobeniusInner_def, symStrainMatrix_apply]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
        ((Lp.memLp _).aestronglyMeasurable).mul ((Lp.memLp _).aestronglyMeasurable)
  refine (memLp_two_iff_integrable_sq hmeas).mpr ?_
  exact (integrable_frobeniusNormSq_symStrainMatrix u).congr
    (Filter.Eventually.of_forall fun x ↦ (Real.sq_sqrt (frobeniusNormSq_nonneg _)).symm)

private lemma abs_integral_elasticIntegrand_le {cfg : ElasticBodyConfig}
    (C : StoredEnergyComponent cfg) (u v : TauCeti.PDE.SobolevH1Vec cfg.Ω) :
    |∫ x in (cfg.Ω : Set (EuclideanSpace ℝ (Fin 3))),
        frobeniusInner (C.tensor x (symStrainMatrix u x)) (symStrainMatrix v x)| ≤
      C.β * ‖TauCeti.PDE.sobolevSymmStrainL u‖ * ‖TauCeti.PDE.sobolevSymmStrainL v‖ := by
  let μ := volume.restrict (cfg.Ω : Set (EuclideanSpace ℝ (Fin 3)))
  let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ Real.sqrt (frobeniusNormSq (symStrainMatrix u x))
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ Real.sqrt (frobeniusNormSq (symStrainMatrix v x))
  have hfg_int : Integrable (fun x ↦ C.β * (f x * g x)) μ :=
    ((memLp_sqrt_frobeniusNormSq u).integrable_mul (memLp_sqrt_frobeniusNormSq v)).const_mul C.β
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (memLp_sqrt_frobeniusNormSq u) (memLp_sqrt_frobeniusNormSq v)
  have hfu : ∫ x, f x ^ 2 ∂μ = ‖TauCeti.PDE.sobolevSymmStrainL u‖ ^ 2 := by
    rw [← integral_frobeniusNormSq_symStrainMatrix u]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦
      Real.sq_sqrt (frobeniusNormSq_nonneg _))
  have hgv : ∫ x, g x ^ 2 ∂μ = ‖TauCeti.PDE.sobolevSymmStrainL v‖ ^ 2 := by
    rw [← integral_frobeniusNormSq_symStrainMatrix v]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦
      Real.sq_sqrt (frobeniusNormSq_nonneg _))
  rw [hfu, hgv] at hcs
  have hint_fg : ∫ x, f x * g x ∂μ ≤
      ‖TauCeti.PDE.sobolevSymmStrainL u‖ * ‖TauCeti.PDE.sobolevSymmStrainL v‖ := by
    have hsq := Real.sqrt_le_sqrt hcs
    have hnn : 0 ≤ ∫ x, f x * g x ∂μ :=
      integral_nonneg fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rwa [Real.sqrt_sq hnn, ← mul_pow,
      Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at hsq
  have hpoint : ∀ᵐ x ∂μ,
      ‖frobeniusInner (C.tensor x (symStrainMatrix u x)) (symStrainMatrix v x)‖ ≤
        C.β * (f x * g x) := by
    filter_upwards [C.abs_frobeniusInner_tensor_le_ae] with x hx
    simpa only [f, g, Real.norm_eq_abs, symPart3_symStrainMatrix, mul_assoc] using
      hx (symStrainMatrix u x) (symStrainMatrix v x)
  calc |∫ x, frobeniusInner (C.tensor x (symStrainMatrix u x)) (symStrainMatrix v x) ∂μ|
      ≤ ∫ x, C.β * (f x * g x) ∂μ := (norm_integral_le_integral_norm _).trans
          (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
            hfg_int hpoint)
    _ = C.β * ∫ x, f x * g x ∂μ := integral_const_mul _ _
    _ ≤ C.β * (‖TauCeti.PDE.sobolevSymmStrainL u‖ * ‖TauCeti.PDE.sobolevSymmStrainL v‖) :=
        mul_le_mul_of_nonneg_left hint_fg C.hβ_nonneg
    _ = C.β * ‖TauCeti.PDE.sobolevSymmStrainL u‖ * ‖TauCeti.PDE.sobolevSymmStrainL v‖ := by ring

/-- The symmetric strain `L²` norm on `StateV cfg` is bounded by the `H¹` norm `‖u‖_V`. -/
theorem norm_sobolevSymmStrainL_le_stateV {cfg : ElasticBodyConfig} (u : StateV cfg) :
    ‖TauCeti.PDE.sobolevSymmStrainL (u : TauCeti.PDE.SobolevH1Vec cfg.Ω)‖ ≤ ‖u‖ := by
  have h1 := TauCeti.PDE.norm_sobolevSymmStrainL_le_norm_sobolevGradL
    (u : TauCeti.PDE.SobolevH1Vec cfg.Ω)
  have h2 : ‖TauCeti.PDE.sobolevGradL (u : TauCeti.PDE.SobolevH1Vec cfg.Ω)‖ ≤
      ‖(u : TauCeti.PDE.SobolevH1Vec cfg.Ω)‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [TauCeti.PDE.norm_sobolevH1Vec_sq_eq]
    linarith [sq_nonneg ‖TauCeti.PDE.sobolevH1VecValueL (u : TauCeti.PDE.SobolevH1Vec cfg.Ω)‖]
  exact (h1.trans h2).trans_eq (Submodule.norm_coe u).symm

private def elasticFormRaw (cfg : ElasticBodyConfig) (C : StoredEnergyComponent cfg)
    (u v : StateV cfg) : ℝ :=
  ∫ x in (cfg.Ω : Set (EuclideanSpace ℝ (Fin 3))),
    frobeniusInner (C.tensor x (symStrainMatrix (u : TauCeti.PDE.SobolevH1Vec cfg.Ω) x))
      (symStrainMatrix (v : TauCeti.PDE.SobolevH1Vec cfg.Ω) x)

private lemma elasticFormRaw_add_right (cfg : ElasticBodyConfig) (C : StoredEnergyComponent cfg)
    (u v₁ v₂ : StateV cfg) :
    elasticFormRaw cfg C u (v₁ + v₂) =
      elasticFormRaw cfg C u v₁ + elasticFormRaw cfg C u v₂ := by
  dsimp only [elasticFormRaw]
  have hcongr :
      (∫ x in (cfg.Ω : Set (EuclideanSpace ℝ (Fin 3))),
        frobeniusInner
          (C.tensor x (symStrainMatrix (u : TauCeti.PDE.SobolevH1Vec cfg.Ω) x))
          (symStrainMatrix ((v₁ + v₂ : StateV cfg) :
            TauCeti.PDE.SobolevH1Vec cfg.Ω) x)) =
        ∫ x in (cfg.Ω : Set (EuclideanSpace ℝ (Fin 3))),
          (frobeniusInner
              (C.tensor x (symStrainMatrix (u : TauCeti.PDE.SobolevH1Vec cfg.Ω) x))
              (symStrainMatrix (v₁ : TauCeti.PDE.SobolevH1Vec cfg.Ω) x) +
            frobeniusInner
              (C.tensor x (symStrainMatrix (u : TauCeti.PDE.SobolevH1Vec cfg.Ω) x))
              (symStrainMatrix (v₂ : TauCeti.PDE.SobolevH1Vec cfg.Ω) x)) := by
    refine integral_congr_ae ?_
    filter_upwards [symStrainMatrix_add_ae (v₁ : TauCeti.PDE.SobolevH1Vec cfg.Ω) v₂] with x hx
    rw [Submodule.coe_add v₁ v₂, hx, frobeniusInner_add_right]
  rw [hcongr, integral_add (integrable_elasticIntegrand C _ _)
    (integrable_elasticIntegrand C _ _)]

private lemma elasticFormRaw_smul_right (cfg : ElasticBodyConfig) (C : StoredEnergyComponent cfg)
    (u : StateV cfg) (c : ℝ) (v : StateV cfg) :
    elasticFormRaw cfg C u (c • v) = (RingHom.id ℝ c) • elasticFormRaw cfg C u v := by
  dsimp only [elasticFormRaw, RingHom.id_apply, smul_eq_mul]
  have hcongr :
      (∫ x in (cfg.Ω : Set (EuclideanSpace ℝ (Fin 3))),
        frobeniusInner
          (C.tensor x (symStrainMatrix (u : TauCeti.PDE.SobolevH1Vec cfg.Ω) x))
          (symStrainMatrix ((c • v : StateV cfg) :
            TauCeti.PDE.SobolevH1Vec cfg.Ω) x)) =
        ∫ x in (cfg.Ω : Set (EuclideanSpace ℝ (Fin 3))),
          c * frobeniusInner
            (C.tensor x (symStrainMatrix (u : TauCeti.PDE.SobolevH1Vec cfg.Ω) x))
            (symStrainMatrix (v : TauCeti.PDE.SobolevH1Vec cfg.Ω) x) := by
    refine integral_congr_ae ?_
    filter_upwards [symStrainMatrix_smul_ae c (v : TauCeti.PDE.SobolevH1Vec cfg.Ω)] with x hx
    rw [Submodule.coe_smul c v, hx, frobeniusInner_smul_right]
  rw [hcongr, integral_const_mul c]

private lemma elasticFormRaw_add_left (cfg : ElasticBodyConfig) (C : StoredEnergyComponent cfg)
    (u₁ u₂ v : StateV cfg) :
    elasticFormRaw cfg C (u₁ + u₂) v =
      elasticFormRaw cfg C u₁ v + elasticFormRaw cfg C u₂ v := by
  dsimp only [elasticFormRaw]
  have hcongr :
      (∫ x in (cfg.Ω : Set (EuclideanSpace ℝ (Fin 3))),
        frobeniusInner (C.tensor x (symStrainMatrix ((u₁ + u₂ : StateV cfg) :
          TauCeti.PDE.SobolevH1Vec cfg.Ω) x))
          (symStrainMatrix (v : TauCeti.PDE.SobolevH1Vec cfg.Ω) x)) =
        ∫ x in (cfg.Ω : Set (EuclideanSpace ℝ (Fin 3))),
          (frobeniusInner
              (C.tensor x (symStrainMatrix (u₁ : TauCeti.PDE.SobolevH1Vec cfg.Ω) x))
              (symStrainMatrix (v : TauCeti.PDE.SobolevH1Vec cfg.Ω) x) +
            frobeniusInner
              (C.tensor x (symStrainMatrix (u₂ : TauCeti.PDE.SobolevH1Vec cfg.Ω) x))
              (symStrainMatrix (v : TauCeti.PDE.SobolevH1Vec cfg.Ω) x)) := by
    refine integral_congr_ae ?_
    filter_upwards [symStrainMatrix_add_ae (u₁ : TauCeti.PDE.SobolevH1Vec cfg.Ω) u₂] with x hx
    rw [Submodule.coe_add u₁ u₂, hx, map_add, frobeniusInner_add_left]
  rw [hcongr, integral_add (integrable_elasticIntegrand C _ _)
    (integrable_elasticIntegrand C _ _)]

private lemma elasticFormRaw_smul_left (cfg : ElasticBodyConfig) (C : StoredEnergyComponent cfg)
    (c : ℝ) (u v : StateV cfg) :
    elasticFormRaw cfg C (c • u) v = c * elasticFormRaw cfg C u v := by
  dsimp only [elasticFormRaw]
  have hcongr :
      (∫ x in (cfg.Ω : Set (EuclideanSpace ℝ (Fin 3))),
        frobeniusInner (C.tensor x (symStrainMatrix ((c • u : StateV cfg) :
          TauCeti.PDE.SobolevH1Vec cfg.Ω) x))
          (symStrainMatrix (v : TauCeti.PDE.SobolevH1Vec cfg.Ω) x)) =
        ∫ x in (cfg.Ω : Set (EuclideanSpace ℝ (Fin 3))),
          c * frobeniusInner
            (C.tensor x (symStrainMatrix (u : TauCeti.PDE.SobolevH1Vec cfg.Ω) x))
            (symStrainMatrix (v : TauCeti.PDE.SobolevH1Vec cfg.Ω) x) := by
    refine integral_congr_ae ?_
    filter_upwards [symStrainMatrix_smul_ae c (u : TauCeti.PDE.SobolevH1Vec cfg.Ω)] with x hx
    rw [Submodule.coe_smul c u, hx, map_smul, frobeniusInner_smul_left]
  rw [hcongr, integral_const_mul c]

private def elasticFormLinear (cfg : ElasticBodyConfig) (C : StoredEnergyComponent cfg) :
    StateV cfg →ₗ[ℝ] StateV cfg →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := elasticFormRaw cfg C u
      map_add' := elasticFormRaw_add_right cfg C u
      map_smul' := elasticFormRaw_smul_right cfg C u }
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ elasticFormRaw_add_left cfg C u₁ u₂ v
  map_smul' c u := LinearMap.ext fun v ↦ elasticFormRaw_smul_left cfg C c u v

private lemma elasticFormLinear_bound (cfg : ElasticBodyConfig) (C : StoredEnergyComponent cfg)
    (u v : StateV cfg) :
    ‖elasticFormLinear cfg C u v‖ ≤ C.β * ‖u‖ * ‖v‖ := by
  change |elasticFormRaw cfg C u v| ≤ C.β * ‖u‖ * ‖v‖
  dsimp only [elasticFormRaw]
  refine (abs_integral_elasticIntegrand_le C _ _).trans ?_
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (norm_sobolevSymmStrainL_le_stateV u) C.hβ_nonneg)
    (norm_sobolevSymmStrainL_le_stateV v) (norm_nonneg _)
    (mul_nonneg C.hβ_nonneg (norm_nonneg _))

/-- Continuous symmetric elasticity bilinear form `V \times V \to \mathbb{R}` induced by a
`StoredEnergyComponent cfg`. -/
def elasticForm (cfg : ElasticBodyConfig) (C : StoredEnergyComponent cfg) :
    StateV cfg →L[ℝ] StateV cfg →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂ (elasticFormLinear cfg C) C.β (elasticFormLinear_bound cfg C)

@[simp]
theorem elasticForm_apply (cfg : ElasticBodyConfig) (C : StoredEnergyComponent cfg)
    (u v : StateV cfg) :
    elasticForm cfg C u v =
      ∫ x in (cfg.Ω : Set (EuclideanSpace ℝ (Fin 3))),
        frobeniusInner (C.tensor x (symStrainMatrix (u : TauCeti.PDE.SobolevH1Vec cfg.Ω) x))
          (symStrainMatrix (v : TauCeti.PDE.SobolevH1Vec cfg.Ω) x) := by rfl

/-- Symmetry of `elasticForm cfg C` from major symmetry of `C.tensor`. -/
theorem elasticForm_symm (cfg : ElasticBodyConfig) (C : StoredEnergyComponent cfg)
    (u v : StateV cfg) : elasticForm cfg C u v = elasticForm cfg C v u := by
  simp only [elasticForm_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [C.majorSymm, frobeniusInner_comm]

/-- Operator-norm bound `‖elasticForm cfg C‖ ≤ C.β`. -/
theorem opNorm_elasticForm_le (cfg : ElasticBodyConfig) (C : StoredEnergyComponent cfg) :
    ‖elasticForm cfg C‖ ≤ C.β :=
  LinearMap.mkContinuous₂_norm_le _ C.hβ_nonneg _

/-- Strain lower bound `C.α * ‖ε(u)‖² ≤ elasticForm cfg C u u`. -/
theorem elasticForm_strain_lower (cfg : ElasticBodyConfig) (C : StoredEnergyComponent cfg)
    (u : StateV cfg) :
    C.α * ‖TauCeti.PDE.sobolevSymmStrainL (u : TauCeti.PDE.SobolevH1Vec cfg.Ω)‖ ^ 2 ≤
      elasticForm cfg C u u := by
  calc C.α * ‖TauCeti.PDE.sobolevSymmStrainL (u : TauCeti.PDE.SobolevH1Vec cfg.Ω)‖ ^ 2
      = ∫ x in (cfg.Ω : Set (EuclideanSpace ℝ (Fin 3))),
          C.α * frobeniusNormSq (symStrainMatrix (u : TauCeti.PDE.SobolevH1Vec cfg.Ω) x) := by
        rw [integral_const_mul, integral_frobeniusNormSq_symStrainMatrix]
    _ ≤ ∫ x in (cfg.Ω : Set (EuclideanSpace ℝ (Fin 3))),
          frobeniusInner (C.tensor x (symStrainMatrix (u : TauCeti.PDE.SobolevH1Vec cfg.Ω) x))
            (symStrainMatrix (u : TauCeti.PDE.SobolevH1Vec cfg.Ω) x) := by
        refine integral_mono_ae ((integrable_frobeniusNormSq_symStrainMatrix _).const_mul C.α)
          (integrable_elasticIntegrand C _ _) ?_
        filter_upwards [C.coercive_ae] with x hcoer
        simpa only [symPart3_symStrainMatrix] using
          hcoer (symStrainMatrix (u : TauCeti.PDE.SobolevH1Vec cfg.Ω) x)
    _ = elasticForm cfg C u u := (elasticForm_apply cfg C u u).symm

/-- Strain upper bound `elasticForm cfg C u u ≤ C.β * ‖ε(u)‖²`. -/
theorem elasticForm_strain_upper (cfg : ElasticBodyConfig) (C : StoredEnergyComponent cfg)
    (u : StateV cfg) :
    elasticForm cfg C u u ≤
      C.β * ‖TauCeti.PDE.sobolevSymmStrainL (u : TauCeti.PDE.SobolevH1Vec cfg.Ω)‖ ^ 2 := by
  calc elasticForm cfg C u u
      = ∫ x in (cfg.Ω : Set (EuclideanSpace ℝ (Fin 3))),
          frobeniusInner (C.tensor x (symStrainMatrix (u : TauCeti.PDE.SobolevH1Vec cfg.Ω) x))
            (symStrainMatrix (u : TauCeti.PDE.SobolevH1Vec cfg.Ω) x) :=
        elasticForm_apply cfg C u u
    _ ≤ ∫ x in (cfg.Ω : Set (EuclideanSpace ℝ (Fin 3))),
          C.β * frobeniusNormSq (symStrainMatrix (u : TauCeti.PDE.SobolevH1Vec cfg.Ω) x) := by
        refine integral_mono_ae (integrable_elasticIntegrand C _ _)
          ((integrable_frobeniusNormSq_symStrainMatrix _).const_mul C.β) ?_
        filter_upwards [C.bounded_ae] with x hbdd
        simpa only [symPart3_symStrainMatrix] using
          hbdd (symStrainMatrix (u : TauCeti.PDE.SobolevH1Vec cfg.Ω) x)
    _ = C.β * ‖TauCeti.PDE.sobolevSymmStrainL (u : TauCeti.PDE.SobolevH1Vec cfg.Ω)‖ ^ 2 := by
        rw [integral_const_mul, integral_frobeniusNormSq_symStrainMatrix]

/-- Symmetry `∀ u v, B u v = B v u` of a continuous real bilinear form on `V`. -/
def BilinFormSymm {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) : Prop :=
  ∀ u v : V, B u v = B v u

/-- Explicit quantifier characterization of `BilinFormSymm`. -/
theorem bilinFormSymm_iff {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {B : V →L[ℝ] V →L[ℝ] ℝ} :
    BilinFormSymm B ↔ ∀ u v : V, B u v = B v u := by rfl

/-- Uniform coercivity `∀ q ∈ Qad qa qb, ∀ u, c_A * ‖u‖ ^ 2 ≤ (A0 + ∑ p, q p • Ap p) u u`
of an affine bilinear family across `Qad qa qb`. -/
def AffineBilinCoerciveOnQad {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {N_Q : ℕ} (A0 : V →L[ℝ] V →L[ℝ] ℝ) (Ap : Fin N_Q → V →L[ℝ] V →L[ℝ] ℝ)
    (qa qb : Fin N_Q → ℝ) (c_A : ℝ) : Prop :=
  ∀ q ∈ Qad qa qb, ∀ u : V, c_A * ‖u‖ ^ 2 ≤ (A0 + ∑ p : Fin N_Q, q p • Ap p) u u

/-- Explicit quantifier characterization of `AffineBilinCoerciveOnQad`. -/
theorem affineBilinCoerciveOnQad_iff {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {N_Q : ℕ} {A0 : V →L[ℝ] V →L[ℝ] ℝ} {Ap : Fin N_Q → V →L[ℝ] V →L[ℝ] ℝ}
    {qa qb : Fin N_Q → ℝ} {c_A : ℝ} :
    AffineBilinCoerciveOnQad A0 Ap qa qb c_A ↔
      ∀ q ∈ Qad qa qb, ∀ u : V, c_A * ‖u‖ ^ 2 ≤ (A0 + ∑ p : Fin N_Q, q p • Ap p) u u := by rfl

/-- Affine stiffness system `A(q) = A_0 + \sum_{p=1}^{N_Q} q_p A_p` (`\eqref{eq:A_affine}`) on
`StateV cfg`, symmetric and uniformly coercive across `Qad qa qb`. -/
structure AffineElasticSystem (cfg : ElasticBodyConfig) (N_Q : ℕ) where
  /-- Background stiffness bilinear form `A_0`. -/
  A0 : StateV cfg →L[ℝ] StateV cfg →L[ℝ] ℝ
  /-- Basis stiffness bilinear forms `A_p`. -/
  Ap : Fin N_Q → StateV cfg →L[ℝ] StateV cfg →L[ℝ] ℝ
  /-- Lower parameter box bounds `q_a`. -/
  qa : Fin N_Q → ℝ
  /-- Upper parameter box bounds `q_b`. -/
  qb : Fin N_Q → ℝ
  /-- Uniform coercivity constant `c_A > 0` on `Qad qa qb`. -/
  coercivityConst : ℝ
  /-- Compatibility `q_a \le q_b` (`Q_ad \ne \emptyset`). -/
  hqa_le_qb : ∀ p, qa p ≤ qb p
  /-- Symmetry of `A_0`. -/
  hA0_symm : BilinFormSymm A0
  /-- Symmetry of each `A_p`. -/
  hAp_symm : ∀ p, BilinFormSymm (Ap p)
  /-- Strict positivity of `coercivityConst`. -/
  hcoercivityConst_pos : 0 < coercivityConst
  /-- Uniform coercivity of `A_0 + \sum_p q_p A_p` on `Qad qa qb`. -/
  hcoercive_Qad : AffineBilinCoerciveOnQad A0 Ap qa qb coercivityConst

private lemma affineBilin_add_sum_apply {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {N_Q : ℕ} (A0 : V →L[ℝ] V →L[ℝ] ℝ) (Ap : Fin N_Q → V →L[ℝ] V →L[ℝ] ℝ)
    (q : ParamQ N_Q) (u v : V) :
    (A0 + ∑ p : Fin N_Q, q p • Ap p) u v = A0 u v + ∑ p : Fin N_Q, q p * Ap p u v := by
  simp only [add_apply, sum_apply, smul_apply, smul_eq_mul]

private lemma affineBilin_linear_apply {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {N_Q : ℕ} (Ap : Fin N_Q → V →L[ℝ] V →L[ℝ] ℝ) (d : ParamQ N_Q) :
    (∑ p : Fin N_Q, (EuclideanSpace.proj (𝕜 := ℝ) p).smulRight (Ap p)) d =
      ∑ p : Fin N_Q, d p • Ap p := by
  simp [sum_apply, ContinuousLinearMap.smulRight_apply]

private lemma affineBilin_hasFDerivAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {N_Q : ℕ} (A0 : V →L[ℝ] V →L[ℝ] ℝ) (Ap : Fin N_Q → V →L[ℝ] V →L[ℝ] ℝ)
    (q : ParamQ N_Q) :
    HasFDerivAt (fun q' : ParamQ N_Q ↦ A0 + ∑ p : Fin N_Q, q' p • Ap p)
      (∑ p : Fin N_Q, (EuclideanSpace.proj (𝕜 := ℝ) p).smulRight (Ap p)) q := by
  let L : ParamQ N_Q →L[ℝ] (V →L[ℝ] V →L[ℝ] ℝ) :=
    ∑ p : Fin N_Q, (EuclideanSpace.proj (𝕜 := ℝ) p).smulRight (Ap p)
  have heq : (fun q' : ParamQ N_Q ↦ A0 + ∑ p : Fin N_Q, q' p • Ap p) = fun q' ↦ A0 + L q' := by
    funext q'; congr 1; exact (affineBilin_linear_apply Ap q').symm
  rw [heq]
  exact L.hasFDerivAt.const_add A0

private lemma affineBilin_symm {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {N_Q : ℕ} (A0 : V →L[ℝ] V →L[ℝ] ℝ) (Ap : Fin N_Q → V →L[ℝ] V →L[ℝ] ℝ)
    (hA0 : ∀ u v : V, A0 u v = A0 v u) (hAp : ∀ p (u v : V), Ap p u v = Ap p v u)
    (q : ParamQ N_Q) (u v : V) :
    (A0 + ∑ p : Fin N_Q, q p • Ap p) u v = (A0 + ∑ p : Fin N_Q, q p • Ap p) v u := by
  simp only [affineBilin_add_sum_apply, hA0 u v]
  congr 1; exact Finset.sum_congr rfl fun p _ ↦ by rw [hAp p u v]

private lemma affineBilin_eq_add_linear {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {N_Q : ℕ} (A0 : V →L[ℝ] V →L[ℝ] ℝ) (Ap : Fin N_Q → V →L[ℝ] V →L[ℝ] ℝ)
    (q : ParamQ N_Q) :
    A0 + ∑ p : Fin N_Q, q p • Ap p =
      A0 + (∑ p : Fin N_Q, (EuclideanSpace.proj (𝕜 := ℝ) p).smulRight (Ap p)) q := by
  rw [affineBilin_linear_apply]

private lemma affineBilin_linear_symm {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {N_Q : ℕ} (Ap : Fin N_Q → V →L[ℝ] V →L[ℝ] ℝ)
    (hAp : ∀ p (u v : V), Ap p u v = Ap p v u) (d : ParamQ N_Q) (u v : V) :
    ((∑ p : Fin N_Q, (EuclideanSpace.proj (𝕜 := ℝ) p).smulRight (Ap p)) d) u v =
      ((∑ p : Fin N_Q, (EuclideanSpace.proj (𝕜 := ℝ) p).smulRight (Ap p)) d) v u := by
  rw [affineBilin_linear_apply Ap d]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [hAp p u v]

private lemma affineBilin_uniform_bounded {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {N_Q : ℕ} (A0 : V →L[ℝ] V →L[ℝ] ℝ) (Ap : Fin N_Q → V →L[ℝ] V →L[ℝ] ℝ)
    (qa qb : Fin N_Q → ℝ) :
    ∃ C_B : ℝ, 0 < C_B ∧ ∀ q ∈ Qad qa qb, ‖A0 + ∑ p : Fin N_Q, q p • Ap p‖ ≤ C_B := by
  refine ⟨‖A0‖ + (∑ p : Fin N_Q, max |qa p| |qb p| * ‖Ap p‖) + 1, by positivity, fun q hq ↦ ?_⟩
  rw [mem_Qad_iff] at hq
  refine ((norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))).trans ?_
  have hsum : ∑ p : Fin N_Q, ‖q p • Ap p‖ ≤
      ∑ p : Fin N_Q, max |qa p| |qb p| * ‖Ap p‖ := by
    refine Finset.sum_le_sum fun p _ ↦ ?_
    rw [norm_smul, Real.norm_eq_abs]
    have habs : |q p| ≤ max |qa p| |qb p| := abs_le.mpr
      ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le (qa p)).trans (hq p).1),
        (hq p).2.trans ((le_abs_self (qb p)).trans (le_max_right _ _))⟩
    exact mul_le_mul_of_nonneg_right habs (norm_nonneg _)
  linarith

private lemma affineBilin_coercive_nbhd {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {N_Q : ℕ} (A0 : V →L[ℝ] V →L[ℝ] ℝ) (Ap : Fin N_Q → V →L[ℝ] V →L[ℝ] ℝ)
    (qa qb : Fin N_Q → ℝ) (c0 : ℝ) (hc0 : 0 < c0)
    (hcoer : ∀ q ∈ Qad qa qb, ∀ u : V, c0 * ‖u‖ ^ 2 ≤ (A0 + ∑ p : Fin N_Q, q p • Ap p) u u) :
    ∃ c_A δ : ℝ, 0 < c_A ∧ 0 < δ ∧
      ∀ q : ParamQ N_Q, (∃ q₀ ∈ Qad qa qb, dist q q₀ < δ) →
        ∀ u : V, c_A * ‖u‖ ^ 2 ≤ (A0 + ∑ p : Fin N_Q, q p • Ap p) u u := by
  let S : ℝ := ∑ p : Fin N_Q, ‖Ap p‖
  let δ : ℝ := c0 / (2 * (S + 1))
  have hS : 0 ≤ S := Finset.sum_nonneg fun p _ ↦ norm_nonneg (Ap p)
  have hδ_pos : 0 < δ := div_pos hc0 (by positivity)
  refine ⟨c0 / 2, δ, half_pos hc0, hδ_pos, ?_⟩
  rintro q ⟨q₀, hq₀, hdist⟩ u
  have hcoer0 := hcoer q₀ hq₀ u
  have hdiff_eq : (A0 + ∑ p : Fin N_Q, q p • Ap p) u u -
      (A0 + ∑ p : Fin N_Q, q₀ p • Ap p) u u =
      ∑ p : Fin N_Q, (q p - q₀ p) * Ap p u u := by
    simp only [affineBilin_add_sum_apply]
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ by ring
  have hdiff_abs : |(A0 + ∑ p : Fin N_Q, q p • Ap p) u u -
      (A0 + ∑ p : Fin N_Q, q₀ p • Ap p) u u| ≤ δ * S * ‖u‖ ^ 2 := by
    rw [hdiff_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ p : Fin N_Q, |(q p - q₀ p) * Ap p u u| ≤ δ * ‖Ap p‖ * ‖u‖ ^ 2 := fun p ↦ by
      rw [abs_mul]
      have hqp : |q p - q₀ p| ≤ δ := by
        rw [← Real.norm_eq_abs, ← PiLp.sub_apply]
        exact (PiLp.norm_apply_le (q - q₀) p).trans (by rw [← dist_eq_norm]; exact hdist.le)
      have hAp : |Ap p u u| ≤ ‖Ap p‖ * ‖u‖ ^ 2 := by
        rw [← Real.norm_eq_abs]
        exact ((Ap p u).le_opNorm u).trans
          ((mul_le_mul_of_nonneg_right ((Ap p).le_opNorm u) (norm_nonneg _)).trans_eq (by ring))
      exact (mul_le_mul hqp hAp (abs_nonneg _) hδ_pos.le).trans_eq (by ring)
    exact (Finset.sum_le_sum fun p _ ↦ hterm p).trans_eq (by
      simp [S, ← Finset.sum_mul, ← Finset.mul_sum])
  have hδS : δ * S ≤ c0 / 2 := by
    dsimp only [δ]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith [hc0]
  have hlower := (abs_le.mp hdiff_abs).1
  nlinarith [sq_nonneg ‖u‖]

private lemma affineBilin_coercive_infDist {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    {N_Q : ℕ} (A0 : V →L[ℝ] V →L[ℝ] ℝ) (Ap : Fin N_Q → V →L[ℝ] V →L[ℝ] ℝ)
    (qa qb : Fin N_Q → ℝ) (hqa : ∀ p, qa p ≤ qb p) (c0 : ℝ) (hc0 : 0 < c0)
    (hcoer : ∀ q ∈ Qad qa qb, ∀ u : V, c0 * ‖u‖ ^ 2 ≤ (A0 + ∑ p : Fin N_Q, q p • Ap p) u u) :
    ∃ c_A δ : ℝ, 0 < c_A ∧ 0 < δ ∧
      ∀ q : ParamQ N_Q, Metric.infDist q (Qad qa qb) < δ →
        ∀ u : V, c_A * ‖u‖ ^ 2 ≤ (A0 + ∑ p : Fin N_Q, q p • Ap p) u u := by
  obtain ⟨c_A, δ, hc_A, hδ, hnbhd⟩ := affineBilin_coercive_nbhd A0 Ap qa qb c0 hc0 hcoer
  have hne : (Qad qa qb).Nonempty := (nonempty_Qad_iff qa qb).mpr hqa
  exact ⟨c_A, δ, hc_A, hδ, fun q hq u ↦ hnbhd q ((Metric.infDist_lt_iff hne).mp hq) u⟩

private lemma integrable_totalTensor_elasticIntegrand {cfg : ElasticBodyConfig} {N_Q : ℕ}
    (sys : StoredEnergySystem cfg N_Q) (q : ParamQ N_Q)
    (u v : TauCeti.PDE.SobolevH1Vec cfg.Ω) :
    Integrable
      (fun x ↦ frobeniusInner (sys.totalTensor q x (symStrainMatrix u x)) (symStrainMatrix v x))
      (volume.restrict (cfg.Ω : Set (EuclideanSpace ℝ (Fin 3)))) := by
  have hsum_int : Integrable
      (fun x ↦ ∑ p : Fin N_Q, q p *
        frobeniusInner ((sys.Cp p).tensor x (symStrainMatrix u x)) (symStrainMatrix v x))
      (volume.restrict (cfg.Ω : Set (EuclideanSpace ℝ (Fin 3)))) :=
    integrable_finsetSum Finset.univ fun p _ ↦
      (integrable_elasticIntegrand (sys.Cp p) u v).const_mul (q p)
  refine ((integrable_elasticIntegrand sys.C0 u v).add hsum_int).congr ?_
  filter_upwards with x
  simp only [Pi.add_apply, StoredEnergySystem.totalTensor_apply, frobeniusInner_add_left,
    frobeniusInner_sum_left, frobeniusInner_smul_left]

private lemma integral_totalTensor_eq {cfg : ElasticBodyConfig} {N_Q : ℕ}
    (sys : StoredEnergySystem cfg N_Q) (q : ParamQ N_Q)
    (u v : TauCeti.PDE.SobolevH1Vec cfg.Ω) :
    ∫ x in (cfg.Ω : Set (EuclideanSpace ℝ (Fin 3))),
        frobeniusInner (sys.totalTensor q x (symStrainMatrix u x)) (symStrainMatrix v x) =
      (∫ x in (cfg.Ω : Set (EuclideanSpace ℝ (Fin 3))),
        frobeniusInner (sys.C0.tensor x (symStrainMatrix u x)) (symStrainMatrix v x)) +
      ∑ p : Fin N_Q, q p * ∫ x in (cfg.Ω : Set (EuclideanSpace ℝ (Fin 3))),
        frobeniusInner ((sys.Cp p).tensor x (symStrainMatrix u x)) (symStrainMatrix v x) := by
  have hint : ∀ p : Fin N_Q,
      Integrable (fun x ↦ q p * frobeniusInner ((sys.Cp p).tensor x (symStrainMatrix u x))
          (symStrainMatrix v x))
        (volume.restrict (cfg.Ω : Set (EuclideanSpace ℝ (Fin 3)))) := fun p ↦
    (integrable_elasticIntegrand (sys.Cp p) u v).const_mul (q p)
  have hsum_int := integrable_finsetSum Finset.univ fun p _ ↦ hint p
  have hcongr :
      (∫ x in (cfg.Ω : Set (EuclideanSpace ℝ (Fin 3))),
        frobeniusInner (sys.totalTensor q x (symStrainMatrix u x)) (symStrainMatrix v x)) =
      ∫ x in (cfg.Ω : Set (EuclideanSpace ℝ (Fin 3))),
        (frobeniusInner (sys.C0.tensor x (symStrainMatrix u x)) (symStrainMatrix v x) +
          ∑ p : Fin N_Q, q p * frobeniusInner ((sys.Cp p).tensor x (symStrainMatrix u x))
            (symStrainMatrix v x)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [StoredEnergySystem.totalTensor_apply, frobeniusInner_add_left,
      frobeniusInner_sum_left, frobeniusInner_smul_left]
  rw [hcongr, integral_add (integrable_elasticIntegrand sys.C0 u v) hsum_int,
    integral_finsetSum Finset.univ fun p _ ↦ hint p]
  congr 1
  exact Finset.sum_congr rfl fun p _ ↦ integral_const_mul (q p) _

private lemma totalTensor_strain_lower {cfg : ElasticBodyConfig} {N_Q : ℕ}
    (sys : StoredEnergySystem cfg N_Q) {q : ParamQ N_Q} (hq : q ∈ Qad sys.qa sys.qb)
    (u : TauCeti.PDE.SobolevH1Vec cfg.Ω) :
    sys.αMin * ‖TauCeti.PDE.sobolevSymmStrainL u‖ ^ 2 ≤
      ∫ x in (cfg.Ω : Set (EuclideanSpace ℝ (Fin 3))),
        frobeniusInner (sys.totalTensor q x (symStrainMatrix u x)) (symStrainMatrix u x) := by
  calc sys.αMin * ‖TauCeti.PDE.sobolevSymmStrainL u‖ ^ 2
      = ∫ x in (cfg.Ω : Set (EuclideanSpace ℝ (Fin 3))),
          sys.αMin * frobeniusNormSq (symStrainMatrix u x) := by
        rw [integral_const_mul, integral_frobeniusNormSq_symStrainMatrix]
    _ ≤ ∫ x in (cfg.Ω : Set (EuclideanSpace ℝ (Fin 3))),
          frobeniusInner (sys.totalTensor q x (symStrainMatrix u x)) (symStrainMatrix u x) := by
        refine integral_mono_ae
          ((integrable_frobeniusNormSq_symStrainMatrix u).const_mul sys.αMin)
          (integrable_totalTensor_elasticIntegrand sys q u u) ?_
        filter_upwards [sys.total_coercive_ae q hq] with x hx
        simpa only [StoredEnergySystem.totalTensor_apply, symPart3_symStrainMatrix] using
          hx (symStrainMatrix u x)

private lemma elasticForm_totalTensor_eq {cfg : ElasticBodyConfig} {N_Q : ℕ}
    (sys : StoredEnergySystem cfg N_Q) (q : ParamQ N_Q) (u v : StateV cfg) :
    (elasticForm cfg sys.C0 + ∑ p : Fin N_Q, q p • elasticForm cfg (sys.Cp p)) u v =
      ∫ x in (cfg.Ω : Set (EuclideanSpace ℝ (Fin 3))),
        frobeniusInner (sys.totalTensor q x
          (symStrainMatrix (u : TauCeti.PDE.SobolevH1Vec cfg.Ω) x))
          (symStrainMatrix (v : TauCeti.PDE.SobolevH1Vec cfg.Ω) x) := by
  refine (affineBilin_add_sum_apply (elasticForm cfg sys.C0)
    (fun p ↦ elasticForm cfg (sys.Cp p)) q u v).trans ?_
  refine (congrArg₂ (· + ·) (elasticForm_apply cfg sys.C0 u v)
    (Finset.sum_congr rfl fun p _ ↦
      congrArg (q p * ·) (elasticForm_apply cfg (sys.Cp p) u v))).trans ?_
  exact (integral_totalTensor_eq sys q u v).symm

private lemma toAffineElasticSystem_coercive {cfg : ElasticBodyConfig} {N_Q : ℕ}
    (sys : StoredEnergySystem cfg N_Q) {cK : ℝ}
    (hKorn : ∀ u : StateV cfg,
      cK * ‖u‖ ^ 2 ≤
        ‖TauCeti.PDE.sobolevSymmStrainL (u : TauCeti.PDE.SobolevH1Vec cfg.Ω)‖ ^ 2)
    (q : ParamQ N_Q) (hq : q ∈ Qad sys.qa sys.qb) (u : StateV cfg) :
    (sys.αMin * cK) * ‖u‖ ^ 2 ≤
      (elasticForm cfg sys.C0 + ∑ p : Fin N_Q, q p • elasticForm cfg (sys.Cp p)) u u := by
  rw [elasticForm_totalTensor_eq sys q u u]
  have hcoer := totalTensor_strain_lower sys hq (u : TauCeti.PDE.SobolevH1Vec cfg.Ω)
  nlinarith [hKorn u, sys.hαMin_pos]

/-- Induced `AffineElasticSystem` from a `StoredEnergySystem` via `elasticForm` and clamped Korn. -/
def StoredEnergySystem.toAffineElasticSystem {cfg : ElasticBodyConfig} {N_Q : ℕ}
    (sys : StoredEnergySystem cfg N_Q) : AffineElasticSystem cfg N_Q where
  A0 := elasticForm cfg sys.C0
  Ap p := elasticForm cfg (sys.Cp p)
  qa := sys.qa
  qb := sys.qb
  hqa_le_qb := sys.hqa_le_qb
  hA0_symm := elasticForm_symm cfg sys.C0
  hAp_symm p := elasticForm_symm cfg (sys.Cp p)
  coercivityConst := sys.αMin * (exists_clampedKorn cfg).choose
  hcoercivityConst_pos := mul_pos sys.hαMin_pos (exists_clampedKorn cfg).choose_spec.1
  hcoercive_Qad := toAffineElasticSystem_coercive sys (exists_clampedKorn cfg).choose_spec.2

@[simp]
theorem StoredEnergySystem.toAffineElasticSystem_A0 {cfg : ElasticBodyConfig} {N_Q : ℕ}
    (sys : StoredEnergySystem cfg N_Q) :
    sys.toAffineElasticSystem.A0 = elasticForm cfg sys.C0 := by rfl

@[simp]
theorem StoredEnergySystem.toAffineElasticSystem_Ap {cfg : ElasticBodyConfig} {N_Q : ℕ}
    (sys : StoredEnergySystem cfg N_Q) :
    sys.toAffineElasticSystem.Ap = fun p ↦ elasticForm cfg (sys.Cp p) := by rfl

@[simp]
theorem StoredEnergySystem.toAffineElasticSystem_qa {cfg : ElasticBodyConfig} {N_Q : ℕ}
    (sys : StoredEnergySystem cfg N_Q) :
    sys.toAffineElasticSystem.qa = sys.qa := by rfl

@[simp]
theorem StoredEnergySystem.toAffineElasticSystem_qb {cfg : ElasticBodyConfig} {N_Q : ℕ}
    (sys : StoredEnergySystem cfg N_Q) :
    sys.toAffineElasticSystem.qb = sys.qb := by rfl

/-- Parametric affine elasticity bilinear form `A(q) = A_0 + \sum_p q_p A_p`
(`\eqref{eq:A_affine}`). -/
def affineBilinForm {cfg : ElasticBodyConfig} {N_Q : ℕ}
    (sys : AffineElasticSystem cfg N_Q) (q : ParamQ N_Q) :
    StateV cfg →L[ℝ] StateV cfg →L[ℝ] ℝ :=
  sys.A0 + ∑ p : Fin N_Q, q p • sys.Ap p

/-- Explicit affine decomposition of `affineBilinForm sys q`. -/
theorem affineBilinForm_def {cfg : ElasticBodyConfig} {N_Q : ℕ}
    (sys : AffineElasticSystem cfg N_Q) (q : ParamQ N_Q) :
    affineBilinForm sys q = sys.A0 + ∑ p : Fin N_Q, q p • sys.Ap p := by rfl

@[simp]
theorem affineBilinForm_apply {cfg : ElasticBodyConfig} {N_Q : ℕ}
    (sys : AffineElasticSystem cfg N_Q) (q : ParamQ N_Q) (u v : StateV cfg) :
    affineBilinForm sys q u v = sys.A0 u v + ∑ p : Fin N_Q, q p * sys.Ap p u v :=
  affineBilin_add_sum_apply sys.A0 sys.Ap q u v

/-- Symmetry of the background bilinear form `sys.A0`. -/
theorem AffineElasticSystem.A0_symm {cfg : ElasticBodyConfig} {N_Q : ℕ}
    (sys : AffineElasticSystem cfg N_Q) (u v : StateV cfg) :
    sys.A0 u v = sys.A0 v u :=
  sys.hA0_symm u v

/-- Symmetry of each basis bilinear form `sys.Ap p`. -/
theorem AffineElasticSystem.Ap_symm {cfg : ElasticBodyConfig} {N_Q : ℕ}
    (sys : AffineElasticSystem cfg N_Q) (p : Fin N_Q) (u v : StateV cfg) :
    sys.Ap p u v = sys.Ap p v u :=
  sys.hAp_symm p u v

/-- Pointwise `Qad`-coercivity bound `sys.coercivityConst * ‖u‖ ^ 2 ≤ affineBilinForm sys q u u`. -/
theorem AffineElasticSystem.coercive_Qad {cfg : ElasticBodyConfig} {N_Q : ℕ}
    (sys : AffineElasticSystem cfg N_Q) {q : ParamQ N_Q} (hq : q ∈ Qad sys.qa sys.qb)
    (u : StateV cfg) :
    sys.coercivityConst * ‖u‖ ^ 2 ≤ affineBilinForm sys q u u :=
  sys.hcoercive_Qad q hq u

/-- Integral representation of `affineBilinForm` on `sys.toAffineElasticSystem`
(`\eqref{eq:def_bilinear_form}`, `\eqref{eq:A_affine}`). -/
theorem StoredEnergySystem.affineBilinForm_toAffineElasticSystem_eq
    {cfg : ElasticBodyConfig} {N_Q : ℕ} (sys : StoredEnergySystem cfg N_Q)
    (q : ParamQ N_Q) (u v : StateV cfg) :
    affineBilinForm sys.toAffineElasticSystem q u v =
      ∫ x in (cfg.Ω : Set (EuclideanSpace ℝ (Fin 3))),
        frobeniusInner (sys.totalTensor q x
          (symStrainMatrix (u : TauCeti.PDE.SobolevH1Vec cfg.Ω) x))
          (symStrainMatrix (v : TauCeti.PDE.SobolevH1Vec cfg.Ω) x) :=
  elasticForm_totalTensor_eq sys q u v

/-- Linear part `\partial_q A(d) = \sum_{p=1}^{N_Q} d_p A_p` of `q \mapsto A(q)`. -/
def affineBilinLinear {cfg : ElasticBodyConfig} {N_Q : ℕ}
    (sys : AffineElasticSystem cfg N_Q) :
    ParamQ N_Q →L[ℝ] (StateV cfg →L[ℝ] StateV cfg →L[ℝ] ℝ) :=
  ∑ p : Fin N_Q, (EuclideanSpace.proj (𝕜 := ℝ) p).smulRight (sys.Ap p)

/-- Explicit sum-of-projections formula for `affineBilinLinear sys`. -/
theorem affineBilinLinear_def {cfg : ElasticBodyConfig} {N_Q : ℕ}
    (sys : AffineElasticSystem cfg N_Q) :
    affineBilinLinear sys =
      ∑ p : Fin N_Q, (EuclideanSpace.proj (𝕜 := ℝ) p).smulRight (sys.Ap p) := by rfl

@[simp]
theorem affineBilinLinear_apply {cfg : ElasticBodyConfig} {N_Q : ℕ}
    (sys : AffineElasticSystem cfg N_Q) (d : ParamQ N_Q) :
    affineBilinLinear sys d = ∑ p : Fin N_Q, d p • sys.Ap p :=
  affineBilin_linear_apply sys.Ap d

/-- Operator-level decomposition `affineBilinForm sys q = sys.A0 + affineBilinLinear sys q`. -/
theorem affineBilinForm_eq_add_linear {cfg : ElasticBodyConfig} {N_Q : ℕ}
    (sys : AffineElasticSystem cfg N_Q) (q : ParamQ N_Q) :
    affineBilinForm sys q = sys.A0 + affineBilinLinear sys q :=
  affineBilin_eq_add_linear sys.A0 sys.Ap q

/-- Symmetry of `affineBilinLinear sys d` for every parameter direction `d`. -/
theorem affineBilinLinear_symm {cfg : ElasticBodyConfig} {N_Q : ℕ}
    (sys : AffineElasticSystem cfg N_Q) (d : ParamQ N_Q) (u v : StateV cfg) :
    affineBilinLinear sys d u v = affineBilinLinear sys d v u :=
  affineBilin_linear_symm sys.Ap sys.hAp_symm d u v

/-- Fréchet differentiability of `q \mapsto A(q)` with constant derivative. -/
theorem hasFDerivAt_affineBilinForm {cfg : ElasticBodyConfig} {N_Q : ℕ}
    (sys : AffineElasticSystem cfg N_Q) (q : ParamQ N_Q) :
    HasFDerivAt (affineBilinForm sys) (affineBilinLinear sys) q :=
  affineBilin_hasFDerivAt sys.A0 sys.Ap q

/-- Symmetry of `affineBilinForm sys q` for every parameter `q`. -/
theorem affineBilinForm_symm {cfg : ElasticBodyConfig} {N_Q : ℕ}
    (sys : AffineElasticSystem cfg N_Q) (q : ParamQ N_Q) (u v : StateV cfg) :
    affineBilinForm sys q u v = affineBilinForm sys q v u :=
  affineBilin_symm sys.A0 sys.Ap sys.hA0_symm sys.hAp_symm q u v

/-- Uniform operator-norm bound on `affineBilinForm sys q` across `Qad`. -/
theorem affineBilinForm_uniform_bounded {cfg : ElasticBodyConfig} {N_Q : ℕ}
    (sys : AffineElasticSystem cfg N_Q) :
    ∃ C_B : ℝ, 0 < C_B ∧ ∀ q ∈ Qad sys.qa sys.qb, ‖affineBilinForm sys q‖ ≤ C_B :=
  affineBilin_uniform_bounded sys.A0 sys.Ap sys.qa sys.qb

/-- Uniform coercivity of `affineBilinForm sys q` across `Qad sys.qa sys.qb`. -/
theorem affineBilinForm_coercive_Qad {cfg : ElasticBodyConfig} {N_Q : ℕ}
    (sys : AffineElasticSystem cfg N_Q) :
    ∃ c_A : ℝ, 0 < c_A ∧ ∀ q ∈ Qad sys.qa sys.qb, ∀ u : StateV cfg,
      c_A * ‖u‖ ^ 2 ≤ affineBilinForm sys q u u :=
  ⟨sys.coercivityConst, sys.hcoercivityConst_pos, fun q hq u ↦ sys.hcoercive_Qad q hq u⟩

/-- Uniform coercivity of `affineBilinForm sys q` on an open `δ`-neighborhood of `Qad`. -/
theorem affineBilinForm_coercive_nbhd {cfg : ElasticBodyConfig} {N_Q : ℕ}
    (sys : AffineElasticSystem cfg N_Q) :
    ∃ c_A δ : ℝ, 0 < c_A ∧ 0 < δ ∧
      ∀ q : ParamQ N_Q, (∃ q₀ ∈ Qad sys.qa sys.qb, dist q q₀ < δ) →
        ∀ u : StateV cfg, c_A * ‖u‖ ^ 2 ≤ affineBilinForm sys q u u :=
  affineBilin_coercive_nbhd sys.A0 sys.Ap sys.qa sys.qb sys.coercivityConst
    sys.hcoercivityConst_pos sys.hcoercive_Qad

/-- Uniform coercivity of `affineBilinForm sys q` in `Metric.infDist q (Qad sys.qa sys.qb)`. -/
theorem affineBilinForm_coercive_infDist {cfg : ElasticBodyConfig} {N_Q : ℕ}
    (sys : AffineElasticSystem cfg N_Q) :
    ∃ c_A δ : ℝ, 0 < c_A ∧ 0 < δ ∧
      ∀ q : ParamQ N_Q, Metric.infDist q (Qad sys.qa sys.qb) < δ →
        ∀ u : StateV cfg, c_A * ‖u‖ ^ 2 ≤ affineBilinForm sys q u u :=
  affineBilin_coercive_infDist sys.A0 sys.Ap sys.qa sys.qb sys.hqa_le_qb sys.coercivityConst
    sys.hcoercivityConst_pos sys.hcoercive_Qad

/-- Isotropic Hooke--Lamé elasticity tensor
`Y \mapsto 2\mu Y_{\mathrm{sym}} + \lambda \mathrm{tr}(Y) I`. -/
def isotropicTensor (μ lam : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ where
  toFun Y := (2 * μ) • symPart3 Y + (lam * Matrix.trace Y) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
  map_add' Y Z := by
    simp only [symPart3_add, Matrix.trace_add, mul_add, smul_add, add_smul]; abel
  map_smul' c Y := by
    simp only [symPart3_smul, Matrix.trace_smul, smul_eq_mul, RingHom.id_apply, smul_add,
      smul_smul, mul_comm (2 * μ) c, mul_left_comm lam c]

@[simp]
theorem isotropicTensor_apply (μ lam : ℝ) (Y : Matrix (Fin 3) (Fin 3) ℝ) :
    isotropicTensor μ lam Y = (2 * μ) • symPart3 Y + (lam * Matrix.trace Y) • 1 := by rfl

/-- Isotropic Hooke--Lamé stored-energy component (Section 5.1) with
`\alpha = \min(2\mu, 2\mu + 3\lambda)` and `\beta = \max(2\mu, 2\mu + 3\lambda)`. -/
def isotropicStoredEnergyComponent (cfg : ElasticBodyConfig) {μ lam : ℝ} (hμ : 0 ≤ μ)
    (hbulk : 0 ≤ 2 * μ + 3 * lam) : StoredEnergyComponent cfg where
  tensor _ := isotropicTensor μ lam
  aestronglyMeasurable_entry _ _ _ := aestronglyMeasurable_const
  minorSymmLeft _ Y := by simp only [isotropicTensor_apply, symPart3_idem, trace_symPart3]
  minorSymmRight _ Y := by
    simp only [isotropicTensor_apply, Matrix.transpose_add, Matrix.transpose_smul,
      symPart3_transpose, Matrix.transpose_one]
  majorSymm _ Y Z := by
    simp only [isotropicTensor_apply, frobeniusInner_add_left, frobeniusInner_add_right,
      frobeniusInner_smul_left, frobeniusInner_smul_right, frobeniusInner_one_left,
      frobeniusInner_one_right]
    conv_lhs => rw [← frobeniusInner_symPart3_right (symPart3_transpose Y)]
    conv_rhs => rw [← frobeniusInner_symPart3_left (symPart3_transpose Z)]
    rw [frobeniusInner_comm (symPart3 Y) (symPart3 Z)]; ring
  α := min (2 * μ) (2 * μ + 3 * lam)
  β := max (2 * μ) (2 * μ + 3 * lam)
  hα_nonneg := le_min (by linarith) hbulk
  hβ_nonneg := (by linarith : 0 ≤ 2 * μ).trans (le_max_left _ _)
  coercive_ae := Filter.Eventually.of_forall fun _ Y ↦ by
    simp only [isotropicTensor_apply, frobeniusInner_add_left, frobeniusInner_smul_left,
      frobeniusInner_one_left]
    rw [← frobeniusInner_symPart3_right (symPart3_transpose Y), ← trace_symPart3 Y,
      ← frobeniusNormSq_def]
    rcases le_or_gt 0 lam with hlam | hlam
    · nlinarith [mul_nonneg hlam (sq_nonneg (Matrix.trace (symPart3 Y))),
        min_le_left (2 * μ) (2 * μ + 3 * lam), frobeniusNormSq_nonneg (symPart3 Y)]
    · nlinarith [mul_le_mul_of_nonpos_left
          (trace_sq_le_three_mul_frobeniusNormSq (symPart3 Y)) hlam.le,
        min_le_right (2 * μ) (2 * μ + 3 * lam), frobeniusNormSq_nonneg (symPart3 Y)]
  bounded_ae := Filter.Eventually.of_forall fun _ Y ↦ by
    simp only [isotropicTensor_apply, frobeniusInner_add_left, frobeniusInner_smul_left,
      frobeniusInner_one_left]
    rw [← frobeniusInner_symPart3_right (symPart3_transpose Y), ← trace_symPart3 Y,
      ← frobeniusNormSq_def]
    rcases le_or_gt 0 lam with hlam | hlam
    · nlinarith [mul_le_mul_of_nonneg_left
          (trace_sq_le_three_mul_frobeniusNormSq (symPart3 Y)) hlam,
        le_max_right (2 * μ) (2 * μ + 3 * lam), frobeniusNormSq_nonneg (symPart3 Y)]
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg hlam.le (sq_nonneg (Matrix.trace (symPart3 Y))),
        le_max_left (2 * μ) (2 * μ + 3 * lam), frobeniusNormSq_nonneg (symPart3 Y)]

@[simp]
theorem isotropicStoredEnergyComponent_tensor (cfg : ElasticBodyConfig) {μ lam : ℝ} (hμ : 0 ≤ μ)
    (hbulk : 0 ≤ 2 * μ + 3 * lam) (x : EuclideanSpace ℝ (Fin 3)) :
    (isotropicStoredEnergyComponent cfg hμ hbulk).tensor x = isotropicTensor μ lam := by rfl

@[simp]
theorem isotropicStoredEnergyComponent_energy (cfg : ElasticBodyConfig) {μ lam : ℝ} (hμ : 0 ≤ μ)
    (hbulk : 0 ≤ 2 * μ + 3 * lam) (x : EuclideanSpace ℝ (Fin 3))
    (Y : Matrix (Fin 3) (Fin 3) ℝ) :
    (isotropicStoredEnergyComponent cfg hμ hbulk).energy x Y =
      μ * frobeniusNormSq (symPart3 Y) + (lam / 2) * (Matrix.trace Y) ^ 2 := by
  simp only [StoredEnergyComponent.energy_def, isotropicStoredEnergyComponent_tensor,
    isotropicTensor_apply, frobeniusInner_add_left, frobeniusInner_smul_left,
    frobeniusInner_one_left]
  rw [← frobeniusInner_symPart3_right (symPart3_transpose Y), ← frobeniusNormSq_def]
  ring

@[simp]
theorem isotropicStoredEnergyComponent_α (cfg : ElasticBodyConfig) {μ lam : ℝ} (hμ : 0 ≤ μ)
    (hbulk : 0 ≤ 2 * μ + 3 * lam) :
    (isotropicStoredEnergyComponent cfg hμ hbulk).α = min (2 * μ) (2 * μ + 3 * lam) := by rfl

@[simp]
theorem isotropicStoredEnergyComponent_β (cfg : ElasticBodyConfig) {μ lam : ℝ} (hμ : 0 ≤ μ)
    (hbulk : 0 ≤ 2 * μ + 3 * lam) :
    (isotropicStoredEnergyComponent cfg hμ hbulk).β = max (2 * μ) (2 * μ + 3 * lam) := by rfl

private lemma inner_L2_real {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (f g : Lp ℝ 2 ν) : ⟪f, g⟫_ℝ = ∫ x, f x * g x ∂ν := by
  rw [L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm])

private lemma elastic_comb_integral {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (μ lam : ℝ)
    (A B : PiLp 2 fun _ : Fin 3 ↦ PiLp 2 fun _ : Fin 3 ↦ Lp ℝ 2 ν)
    (D₁ D₂ : Lp ℝ 2 ν)
    (hD₁ : (D₁ : α → ℝ) =ᵐ[ν] fun x ↦ ∑ i : Fin 3, A i i x)
    (hD₂ : (D₂ : α → ℝ) =ᵐ[ν] fun x ↦ ∑ i : Fin 3, B i i x) :
    2 * μ * ⟪A, B⟫_ℝ + lam * ⟪D₁, D₂⟫_ℝ =
      ∫ x, ((2 * μ) * (∑ i : Fin 3, ∑ j : Fin 3, A i j x * B i j x) +
        lam * ((∑ i : Fin 3, A i i x) * (∑ i : Fin 3, B i i x))) ∂ν := by
  have hint : ∀ i j : Fin 3, Integrable (fun x ↦ A i j x * B i j x) ν := fun i j ↦
    (Lp.memLp (A i j)).integrable_mul (Lp.memLp (B i j))
  have hS_int : Integrable (fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3, A i j x * B i j x) ν :=
    integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦ hint i j
  have hD_int : Integrable (fun x ↦ D₁ x * D₂ x) ν := (Lp.memLp D₁).integrable_mul (Lp.memLp D₂)
  have hAB : ⟪A, B⟫_ℝ = ∫ x, (∑ i : Fin 3, ∑ j : Fin 3, A i j x * B i j x) ∂ν := by
    rw [integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hint i j,
      PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint i j, PiLp.inner_apply]
    exact Finset.sum_congr rfl fun j _ ↦ inner_L2_real (A i j) (B i j)
  rw [hAB, inner_L2_real D₁ D₂, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hS_int.const_mul (2 * μ)) (hD_int.const_mul lam)]
  refine integral_congr_ae ?_
  filter_upwards [hD₁, hD₂] with x hx₁ hx₂
  exact congrArg₂ (· + ·) rfl (congrArg (lam * ·) (congrArg₂ (· * ·) hx₁ hx₂))

private lemma sobolevDivL_ae_sum_diag {cfg : ElasticBodyConfig}
    (u : TauCeti.PDE.SobolevH1Vec cfg.Ω) :
    (TauCeti.PDE.sobolevDivL u : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[
      volume.restrict (cfg.Ω : Set (EuclideanSpace ℝ (Fin 3)))]
      fun x ↦ ∑ i : Fin 3, TauCeti.PDE.sobolevSymmStrainL u i i x := by
  have heq : TauCeti.PDE.sobolevDivL u = ∑ i : Fin 3, TauCeti.PDE.sobolevSymmStrainL u i i := by
    rw [TauCeti.PDE.sobolevDivL_apply]
    exact Finset.sum_congr rfl fun i _ ↦ (TauCeti.PDE.sobolevSymmStrainL_diag u i).symm
  rw [heq]
  exact Lp.coeFn_fun_finsetSum Finset.univ fun i ↦ TauCeti.PDE.sobolevSymmStrainL u i i

private lemma isotropicIntegral_eq_isotropicElasticBilin (cfg : ElasticBodyConfig) (μ lam : ℝ)
    (u v : TauCeti.PDE.SobolevH1Vec cfg.Ω) :
    ∫ x in (cfg.Ω : Set (EuclideanSpace ℝ (Fin 3))),
        frobeniusInner (isotropicTensor μ lam (symStrainMatrix u x)) (symStrainMatrix v x) =
      TauCeti.PDE.isotropicElasticBilin μ lam u v := by
  have hpt : ∀ x,
      frobeniusInner (isotropicTensor μ lam (symStrainMatrix u x)) (symStrainMatrix v x) =
        (2 * μ) * (∑ i : Fin 3, ∑ j : Fin 3,
          TauCeti.PDE.sobolevSymmStrainL u i j x * TauCeti.PDE.sobolevSymmStrainL v i j x) +
        lam * ((∑ i : Fin 3, TauCeti.PDE.sobolevSymmStrainL u i i x) *
          (∑ i : Fin 3, TauCeti.PDE.sobolevSymmStrainL v i i x)) := fun x ↦ by
    simp only [isotropicTensor_apply, frobeniusInner_add_left, frobeniusInner_smul_left,
      frobeniusInner_one_left, symPart3_symStrainMatrix]
    simp only [frobeniusInner_def, Matrix.trace, Matrix.diag_apply, symStrainMatrix_apply]
    ring
  refine (integral_congr_ae (Filter.Eventually.of_forall hpt)).trans ?_
  refine (elastic_comb_integral μ lam (TauCeti.PDE.sobolevSymmStrainL u)
    (TauCeti.PDE.sobolevSymmStrainL v) (TauCeti.PDE.sobolevDivL u) (TauCeti.PDE.sobolevDivL v)
    (sobolevDivL_ae_sum_diag u) (sobolevDivL_ae_sum_diag v)).symm.trans ?_
  exact (TauCeti.PDE.isotropicElasticBilin_apply μ lam u v).symm

/-- `elasticForm` on `isotropicStoredEnergyComponent` agrees identically with
`TauCeti.PDE.isotropicElasticBilin μ lam` restricted to `StateV cfg`. -/
theorem elasticForm_isotropicStoredEnergyComponent_eq (cfg : ElasticBodyConfig) {μ lam : ℝ}
    (hμ : 0 ≤ μ) (hbulk : 0 ≤ 2 * μ + 3 * lam) (u v : StateV cfg) :
    elasticForm cfg (isotropicStoredEnergyComponent cfg hμ hbulk) u v =
      TauCeti.PDE.isotropicElasticBilin μ lam
        (u : TauCeti.PDE.SobolevH1Vec cfg.Ω) (v : TauCeti.PDE.SobolevH1Vec cfg.Ω) := by
  refine (elasticForm_apply cfg (isotropicStoredEnergyComponent cfg hμ hbulk) u v).trans ?_
  exact isotropicIntegral_eq_isotropicElasticBilin cfg μ lam u v

/-- Joint non-vacuity witness on `unitBox3Config` with `Q_ad = [1, 2]`. -/
theorem exists_isotropic_storedEnergy_witness :
    ∃ (sys : AffineElasticSystem unitBox3Config 1),
      Function.Injective (pivotMap unitBox3Config) ∧
      DenseRange (pivotMap unitBox3Config) ∧
      (Qad sys.qa sys.qb).Nonempty ∧
      (∃ C_B : ℝ, 0 < C_B ∧ ∀ q ∈ Qad sys.qa sys.qb, ‖affineBilinForm sys q‖ ≤ C_B) ∧
      (∃ c_A δ : ℝ, 0 < c_A ∧ 0 < δ ∧
        ∀ q : ParamQ 1, Metric.infDist q (Qad sys.qa sys.qb) < δ →
          ∀ u : StateV unitBox3Config, c_A * ‖u‖ ^ 2 ≤ affineBilinForm sys q u u) := by
  let C0 : StoredEnergyComponent unitBox3Config :=
    isotropicStoredEnergyComponent unitBox3Config (μ := 1) (lam := 1) zero_le_one (by norm_num)
  let sys0 : StoredEnergySystem unitBox3Config 1 :=
    StoredEnergySystem.ofComponentCoercive C0 (fun _ ↦ C0) (fun _ ↦ 1) (fun _ ↦ 2)
      (fun _ ↦ zero_le_one) (fun _ ↦ by norm_num) (by simp [C0])
  let sys : AffineElasticSystem unitBox3Config 1 := sys0.toAffineElasticSystem
  exact ⟨sys, pivotMap_injective unitBox3Config, pivotMap_denseRange unitBox3Config,
    (nonempty_Qad_iff sys.qa sys.qb).mpr sys.hqa_le_qb,
    affineBilinForm_uniform_bounded sys, affineBilinForm_coercive_infDist sys⟩

end BilinearForms

end Papers.arxiv_2605_19896

end
