module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoang T. Nguyen, Shaohui Liu, Reetam Sen
   Biswas, Varsha Pendyala, Nurali Virani, Deepjyoti Deka, Priya L. Donti, "Scalable
   Self-Supervised Learning for Multiphase AC-OPF in Distribution Systems with Topology
   Reconfiguration", arXiv:2608.25095 (v2), https://arxiv.org/abs/2608.25095v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25095.Formulation
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Star
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Linearized Power-Flow and Network Constraint Model

Formalizes Section III.F.1 (`sec:linearized model`) and Appendix D (`appendix:lin_constraints`) of
`arXiv:2608.25095v2` under standard Lean axioms: the fixed-point affine voltage model `(6)`, the
extended sensitivity matrix $\mathbf{B}^{\mathrm{full}}$, the four Jacobian blocks $\mathbf{A}_v$,
$\mathbf{A}_s$, $\mathbf{A}_{\mathrm{ang}}$, $\mathbf{A}_{\mathrm{br}}$, exact real Fréchet
derivative (`HasFDerivAt`) proofs for each block and the stacked constraint vector, and the
linearized offset consistency identity.

## Main declarations

* `Papers.arxiv_2608_25095.linSensitivityH`, `linMatrixBp`, `linMatrixBq`, `linMatrixB`,
  `stackDerSetpoint`, `affineVoltageModel`, `fixedPoint_frozen_affine_eq`,
  `linMatrixB_mulVec_sub_eq`: Fixed-point sensitivity matrices $\mathbf{H}$, $\mathbf{B}$ and exact
  algebraic derivation of Equation `(6)` (`eq:lin_pf_simple`).
* `Papers.arxiv_2608_25095.fullSensitivityB`, `affineFullVoltageModel`,
  `affineFullVoltageModel_apply`: Extended sensitivity matrix $\mathbf{B}^{\mathrm{full}}$ and
  full-bus affine voltage model (`appendix.tex:135-137`).
* `Papers.arxiv_2608_25095.linVoltageMagJac`, `linSubstationJac`, `linAngleXiHat`, `linAngleD`,
  `linAngleRHS`, `linAngleJac`, `linBranchCurrentD`, `linBranchCurrentJac`: Explicit Jacobian blocks
  `(8)`, `(11)`, `(13)`–`(15)`.
* `Papers.arxiv_2608_25095.realMatrixRowCLM`, `realMatrixMulVecCLM`,
  `hasFDerivAt_affineVoltage_norm`, `hasFDerivAt_affineSubstation_norm`,
  `hasFDerivAt_affineAngleRHS`, `hasFDerivAt_affineBranchCurrent_norm`: Exact real Fréchet
  derivatives of all four constraint blocks under the affine voltage model.
* `Papers.arxiv_2608_25095.NetworkConstraintIdx`, `linearizedOffset`,
  `mulVec_add_linearizedOffset`, `stackedNetworkConstraints`, `stackedLinJac`,
  `stackedLinUpperBound`, `hasFDerivAt_stackedNetworkConstraints`: Stacked network constraints,
  offset consistency, and joint Fréchet differentiability (`appendix.tex:182-212`).

## Source correspondence

* `sec:linearized model`, `eq:lin_pf_simple`, `eq:vmag_matrix`, `eq:Av_vmag` (`main.tex:424-461`).
* `appendix:lin_constraints`, `eq:As_sub`–`eq:A_br` (`appendix.tex:101-213`).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2608_25095

open Matrix
open scoped BigOperators Matrix ComplexConjugate

/-! ### Section III.F.1: Fixed-Point Voltage Sensitivity Matrices and Equation `(6)` -/

section VoltageSensitivity

variable {N_p N_c : ℕ} {col : Type*}

/-- Fixed-point voltage sensitivity matrix $\mathbf{H} = \mathbf{Y}_{LL}^{-1}(\mathbf{z})
\mathrm{diag}(\overline{\widehat{\mathbf{v}}})^{-1}$ (`main.tex:431`), with
$\mathbf{R} = \mathbf{Y}_{LL}^{-1}$. -/
noncomputable def linSensitivityH (R : Matrix (Fin N_p) (Fin N_p) ℂ) (vHat : Fin N_p → ℂ) :
    Matrix (Fin N_p) (Fin N_p) ℂ :=
  R * Matrix.diagonal (fun n ↦ (star (vHat n))⁻¹)

lemma linSensitivityH_def (R : Matrix (Fin N_p) (Fin N_p) ℂ) (vHat : Fin N_p → ℂ) :
    linSensitivityH R vHat = R * Matrix.diagonal (fun n ↦ (star (vHat n))⁻¹) := by rfl

@[simp] lemma linSensitivityH_apply (R : Matrix (Fin N_p) (Fin N_p) ℂ) (vHat : Fin N_p → ℂ)
    (i j : Fin N_p) : linSensitivityH R vHat i j = R i j * (star (vHat j))⁻¹ := by
  rw [linSensitivityH_def, Matrix.mul_diagonal]

/-- Active-power voltage sensitivity block $(\mathbf{B}_p)_{:,k} = \mathbf{H}_{:,n_k}$
(`main.tex:443`). -/
def linMatrixBp (H : Matrix (Fin N_p) (Fin N_p) ℂ) (injNode : Fin N_c → Fin N_p) :
    Matrix (Fin N_p) (Fin N_c) ℂ := fun n k ↦ H n (injNode k)

@[simp] lemma linMatrixBp_apply (H : Matrix (Fin N_p) (Fin N_p) ℂ) (injNode : Fin N_c → Fin N_p)
    (n : Fin N_p) (k : Fin N_c) : linMatrixBp H injNode n k = H n (injNode k) := by rfl

/-- Reactive-power voltage sensitivity block $(\mathbf{B}_q)_{:,k} = -\jmath\,\mathbf{H}_{:,n_k}$
(`main.tex:443`). -/
def linMatrixBq (H : Matrix (Fin N_p) (Fin N_p) ℂ) (injNode : Fin N_c → Fin N_p) :
    Matrix (Fin N_p) (Fin N_c) ℂ := fun n k ↦ -Complex.I * H n (injNode k)

@[simp] lemma linMatrixBq_apply (H : Matrix (Fin N_p) (Fin N_p) ℂ) (injNode : Fin N_c → Fin N_p)
    (n : Fin N_p) (k : Fin N_c) : linMatrixBq H injNode n k = -Complex.I * H n (injNode k) := by
  rfl

/-- Stacked DER voltage sensitivity matrix $\mathbf{B} = [\mathbf{B}_p \; \mathbf{B}_q]$ in
Equation `(6)` (`eq:lin_pf_simple`, `main.tex:443`). -/
def linMatrixB (H : Matrix (Fin N_p) (Fin N_p) ℂ) (injNode : Fin N_c → Fin N_p) :
    Matrix (Fin N_p) (Fin N_c ⊕ Fin N_c) ℂ :=
  fun n col ↦ match col with
    | Sum.inl k => linMatrixBp H injNode n k
    | Sum.inr k => linMatrixBq H injNode n k

@[simp] lemma linMatrixB_inl (H : Matrix (Fin N_p) (Fin N_p) ℂ) (injNode : Fin N_c → Fin N_p)
    (n : Fin N_p) (k : Fin N_c) :
    linMatrixB H injNode n (Sum.inl k) = linMatrixBp H injNode n k := by rfl

@[simp] lemma linMatrixB_inr (H : Matrix (Fin N_p) (Fin N_p) ℂ) (injNode : Fin N_c → Fin N_p)
    (n : Fin N_p) (k : Fin N_c) :
    linMatrixB H injNode n (Sum.inr k) = linMatrixBq H injNode n k := by rfl

/-- Stacked DER setpoint vector $\mathbf{x} = (\mathbf{p}^{\mathrm{der}},
\mathbf{q}^{\mathrm{der}})$ on `Fin N_c ⊕ Fin N_c`. -/
def stackDerSetpoint (p q : Fin N_c → ℝ) : Fin N_c ⊕ Fin N_c → ℝ := Sum.elim p q

@[simp] lemma stackDerSetpoint_inl (p q : Fin N_c → ℝ) (k : Fin N_c) :
    stackDerSetpoint p q (Sum.inl k) = p k := by rfl

@[simp] lemma stackDerSetpoint_inr (p q : Fin N_c → ℝ) (k : Fin N_c) :
    stackDerSetpoint p q (Sum.inr k) = q k := by rfl

/-- Affine voltage model $\widehat{\mathbf{v}} + \mathbf{B}(\mathbf{x} - \widehat{\mathbf{x}})$
from Equation `(6)` (`eq:lin_pf_simple`, `main.tex:440`), polymorphic in column index `col`. -/
def affineVoltageModel [Fintype col] (vHat : Fin N_p → ℂ) (B : Matrix (Fin N_p) col ℂ)
    (x xHat : col → ℝ) : Fin N_p → ℂ :=
  fun n ↦ vHat n + ∑ c : col, B n c * ((x c - xHat c : ℝ) : ℂ)

@[simp] lemma affineVoltageModel_apply [Fintype col] (vHat : Fin N_p → ℂ)
    (B : Matrix (Fin N_p) col ℂ) (x xHat : col → ℝ) (n : Fin N_p) :
    affineVoltageModel vHat B x xHat n =
      vHat n + ∑ c : col, B n c * ((x c - xHat c : ℝ) : ℂ) := by rfl

/-- Evaluating `affineVoltageModel` at $\widehat{\mathbf{x}}$ recovers $\widehat{\mathbf{v}}$. -/
@[simp] lemma affineVoltageModel_self [Fintype col] (vHat : Fin N_p → ℂ)
    (B : Matrix (Fin N_p) col ℂ) (xHat : col → ℝ) :
    affineVoltageModel vHat B xHat xHat = vHat := by
  funext n; simp

/-- Frozen-voltage fixed-point centering identity (`main.tex:431-436`): if $\widehat{\mathbf{v}}$
solves the fixed-point equation at $\widehat{\mathbf{s}}$, then
$\mathbf{w} + \mathbf{H}\overline{\mathbf{s}} = \widehat{\mathbf{v}} +
\mathbf{H}(\overline{\mathbf{s}} - \overline{\widehat{\mathbf{s}}})$. -/
theorem fixedPoint_frozen_affine_eq (R : Matrix (Fin N_p) (Fin N_p) ℂ)
    (w vHat s sHat : Fin N_p → ℂ)
    (hfp : vHat = w + R.mulVec (fun n ↦ (star (vHat n))⁻¹ * star (sHat n))) :
    w + (linSensitivityH R vHat).mulVec (fun n ↦ star (s n)) =
      vHat + (linSensitivityH R vHat).mulVec (fun n ↦ star (s n) - star (sHat n)) := by
  set H := linSensitivityH R vHat
  have hHmul : H.mulVec (fun n ↦ star (sHat n)) =
      R.mulVec (fun n ↦ (star (vHat n))⁻¹ * star (sHat n)) := by
    rw [show H = R * Matrix.diagonal (fun n ↦ (star (vHat n))⁻¹) from linSensitivityH_def R vHat,
      ← Matrix.mulVec_mulVec]
    congr 1; funext n; simp [Matrix.mulVec_diagonal]
  have h1 : w + H.mulVec (fun n ↦ star (sHat n)) = vHat := by rw [hHmul]; exact hfp.symm
  have hsub : H.mulVec (fun n ↦ star (s n) - star (sHat n)) =
      H.mulVec (fun n ↦ star (s n)) - H.mulVec (fun n ↦ star (sHat n)) := by
    simpa [Pi.sub_def] using Matrix.mulVec_sub H (fun n ↦ star (s n)) (fun n ↦ star (sHat n))
  rw [hsub, ← h1]; abel

/-- Exact derivation of Equation `(6)` (`eq:lin_pf_simple`, `main.tex:437-443`): for fixed load
$\mathbf{s}^{\mathrm{load}}$ and DER injections $\mathbf{s}^{\mathrm{der}}$,
$\widehat{\mathbf{v}} + \mathbf{H}(\overline{\mathbf{s}} - \overline{\widehat{\mathbf{s}}})$ equals
the affine voltage model $\widehat{\mathbf{v}} + \mathbf{B}(\mathbf{x} - \widehat{\mathbf{x}})$. -/
theorem linMatrixB_mulVec_sub_eq (R : Matrix (Fin N_p) (Fin N_p) ℂ) (injNode : Fin N_c → Fin N_p)
    (vHat sLoad : Fin N_p → ℂ) (p q pHat qHat : Fin N_c → ℝ) :
    let sDer := derNodalInjection injNode p q
    let sDerHat := derNodalInjection injNode pHat qHat
    let s := sDer - sLoad
    let sHat := sDerHat - sLoad
    vHat + (linSensitivityH R vHat).mulVec (fun n ↦ star (s n) - star (sHat n)) =
      affineVoltageModel vHat (linMatrixB (linSensitivityH R vHat) injNode)
        (stackDerSetpoint p q) (stackDerSetpoint pHat qHat) := by
  intro sDer sDerHat s sHat
  set H := linSensitivityH R vHat
  funext n
  simp only [Pi.add_apply, affineVoltageModel_apply, Matrix.mulVec, dotProduct]
  congr 1
  have hdiff : ∀ m : Fin N_p, star (s m) - star (sHat m) =
      ∑ k ∈ Finset.univ.filter (fun k ↦ injNode k = m),
        (((p k - pHat k : ℝ) : ℂ) + (-Complex.I) * ((q k - qHat k : ℝ) : ℂ)) := by
    intro m
    simp only [s, sHat, sDer, sDerHat, Pi.sub_apply, star_sub, sub_sub_sub_cancel_right,
      derNodalInjection_apply, star_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [star_add, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
      Complex.ofReal_sub]; ring
  calc
    ∑ m : Fin N_p, H n m * (star (s m) - star (sHat m))
        = ∑ m : Fin N_p, ∑ k ∈ Finset.univ.filter (fun k ↦ injNode k = m),
            H n (injNode k) *
              (((p k - pHat k : ℝ) : ℂ) + (-Complex.I) * ((q k - qHat k : ℝ) : ℂ)) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [hdiff m, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k hk ↦ by rw [(Finset.mem_filter.mp hk).2]
    _ = ∑ k : Fin N_c, H n (injNode k) *
          (((p k - pHat k : ℝ) : ℂ) + (-Complex.I) * ((q k - qHat k : ℝ) : ℂ)) :=
          Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
    _ = ∑ k : Fin N_c, H n (injNode k) * ((p k - pHat k : ℝ) : ℂ) +
          ∑ k : Fin N_c, (-Complex.I * H n (injNode k)) * ((q k - qHat k : ℝ) : ℂ) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ c : Fin N_c ⊕ Fin N_c, linMatrixB H injNode n c *
          ((stackDerSetpoint p q c - stackDerSetpoint pHat qHat c : ℝ) : ℂ) := by
          rw [Fintype.sum_sum_type]; simp

end VoltageSensitivity

/-! ### Appendix D: Extended Full Voltage and Sensitivity Model -/

section FullSensitivity

variable {N_p N_0 : ℕ} {col : Type*}

/-- Extended sensitivity matrix $\mathbf{B}^{\mathrm{full}}$ (`appendix.tex:136-137`), equal to
$\mathbf{B}$ on non-slack load buses (`Sum.inl`) and zero on slack phases (`Sum.inr`). -/
def fullSensitivityB (B : Matrix (Fin N_p) col ℂ) : Matrix (Fin N_p ⊕ Fin N_0) col ℂ :=
  fun r c ↦ match r with | Sum.inl n => B n c | Sum.inr _ => 0

@[simp] lemma fullSensitivityB_inl (B : Matrix (Fin N_p) col ℂ) (n : Fin N_p) (c : col) :
    fullSensitivityB (N_0 := N_0) B (Sum.inl n) c = B n c := by rfl

@[simp] lemma fullSensitivityB_inr (B : Matrix (Fin N_p) col ℂ) (φ : Fin N_0) (c : col) :
    fullSensitivityB B (Sum.inr φ) c = 0 := by rfl

/-- Extended full-bus affine voltage vector $\mathbf{v}^{\mathrm{full}}(\mathbf{x}) =
(\mathbf{v}(\mathbf{x})^\top, \mathbf{v}_0^\top)^\top$ (`appendix.tex:135-136`). -/
def affineFullVoltageModel [Fintype col] (vHat : Fin N_p → ℂ) (v0 : Fin N_0 → ℂ)
    (B : Matrix (Fin N_p) col ℂ) (x xHat : col → ℝ) : Fin N_p ⊕ Fin N_0 → ℂ :=
  fullBusVoltage (affineVoltageModel vHat B x xHat) v0

@[simp] lemma affineFullVoltageModel_inl [Fintype col] (vHat : Fin N_p → ℂ) (v0 : Fin N_0 → ℂ)
    (B : Matrix (Fin N_p) col ℂ) (x xHat : col → ℝ) (n : Fin N_p) :
    affineFullVoltageModel vHat v0 B x xHat (Sum.inl n) = affineVoltageModel vHat B x xHat n :=
  fullBusVoltage_inl _ _ _

@[simp] lemma affineFullVoltageModel_inr [Fintype col] (vHat : Fin N_p → ℂ) (v0 : Fin N_0 → ℂ)
    (B : Matrix (Fin N_p) col ℂ) (x xHat : col → ℝ) (φ : Fin N_0) :
    affineFullVoltageModel vHat v0 B x xHat (Sum.inr φ) = v0 φ :=
  fullBusVoltage_inr _ _ _

@[simp] lemma affineFullVoltageModel_self [Fintype col] (vHat : Fin N_p → ℂ) (v0 : Fin N_0 → ℂ)
    (B : Matrix (Fin N_p) col ℂ) (xHat : col → ℝ) :
    affineFullVoltageModel vHat v0 B xHat xHat = fullBusVoltage vHat v0 := by
  funext r; cases r <;> simp

/-- Componentwise extended affine formula $v_r^{\mathrm{full}}(\mathbf{x}) = \hat{v}_r +
\mathbf{B}^{\mathrm{full}}_{r,:}(\mathbf{x} - \widehat{\mathbf{x}})$ (`appendix.tex:136`). -/
theorem affineFullVoltageModel_apply [Fintype col] (vHat : Fin N_p → ℂ) (v0 : Fin N_0 → ℂ)
    (B : Matrix (Fin N_p) col ℂ) (x xHat : col → ℝ) (r : Fin N_p ⊕ Fin N_0) :
    affineFullVoltageModel vHat v0 B x xHat r =
      fullBusVoltage vHat v0 r +
        ∑ c : col, fullSensitivityB B r c * ((x c - xHat c : ℝ) : ℂ) := by
  cases r <;> simp

end FullSensitivity

/-! ### Section III.F.1 & Appendix D: Four Linearized Constraint Jacobians -/

section LinearizedJacobians

variable {N_p N_0 N_e : ℕ} {col : Type*}

/-- Voltage-magnitude Jacobian $\mathbf{A}_v = \mathrm{diag}(|\widehat{\mathbf{v}}|)^{-1}
\Re\{\mathrm{diag}(\overline{\widehat{\mathbf{v}}})\mathbf{B}\}$ (`eq:Av_vmag`, `main.tex:450`). -/
noncomputable def linVoltageMagJac (vHat : Fin N_p → ℂ) (B : Matrix (Fin N_p) col ℂ) :
    Matrix (Fin N_p) col ℝ :=
  fun n c ↦ (‖vHat n‖)⁻¹ * (star (vHat n) * B n c).re

@[simp] lemma linVoltageMagJac_apply (vHat : Fin N_p → ℂ) (B : Matrix (Fin N_p) col ℂ)
    (n : Fin N_p) (c : col) :
    linVoltageMagJac vHat B n c = (‖vHat n‖)⁻¹ * (star (vHat n) * B n c).re := by rfl

/-- Substation power Jacobian $\mathbf{A}_s = \mathrm{diag}(|\widehat{\mathbf{s}}_0|)^{-1}
\Re\{\mathrm{diag}(\overline{\widehat{\mathbf{s}}_0})\mathrm{diag}(\mathbf{v}_0)
\overline{\mathbf{Y}_{0L}\mathbf{B}}\}$ (`eq:As_sub`, `appendix.tex:120`). -/
noncomputable def linSubstationJac (s0Hat v0 : Fin N_0 → ℂ) (y0L : Matrix (Fin N_0) (Fin N_p) ℂ)
    (B : Matrix (Fin N_p) col ℂ) : Matrix (Fin N_0) col ℝ :=
  let YB := y0L * B
  fun φ c ↦ (‖s0Hat φ‖)⁻¹ * (star (s0Hat φ) * v0 φ * star (YB φ c)).re

@[simp] lemma linSubstationJac_apply (s0Hat v0 : Fin N_0 → ℂ) (y0L : Matrix (Fin N_0) (Fin N_p) ℂ)
    (B : Matrix (Fin N_p) col ℂ) (φ : Fin N_0) (c : col) :
    linSubstationJac s0Hat v0 y0L B φ c =
      (‖s0Hat φ‖)⁻¹ * (star (s0Hat φ) * v0 φ * star ((y0L * B) φ c)).re := by rfl

/-- Reference complex product $\hat{\xi}_{mn} = \overline{\hat{v}_m}\hat{v}_n$ on static branches
(`appendix.tex:140`). -/
def linAngleXiHat (vFromHat vToHat : Fin N_e → ℂ) : Fin N_e → ℂ :=
  fun e ↦ star (vFromHat e) * vToHat e

@[simp] lemma linAngleXiHat_apply (vFromHat vToHat : Fin N_e → ℂ) (e : Fin N_e) :
    linAngleXiHat vFromHat vToHat e = star (vFromHat e) * vToHat e := by rfl

/-- Sensitivity row $\mathbf{D}_{mn} = \overline{\mathbf{B}^{\mathrm{full}}_{m,:}}\hat{v}_n +
\overline{\hat{v}_m}\mathbf{B}^{\mathrm{full}}_{n,:}$ (`appendix.tex:141`). -/
def linAngleD (vFromHat vToHat : Fin N_e → ℂ) (BFrom BTo : Matrix (Fin N_e) col ℂ) :
    Matrix (Fin N_e) col ℂ :=
  fun e c ↦ star (BFrom e c) * vToHat e + star (vFromHat e) * BTo e c

@[simp] lemma linAngleD_apply (vFromHat vToHat : Fin N_e → ℂ) (BFrom BTo : Matrix (Fin N_e) col ℂ)
    (e : Fin N_e) (c : col) :
    linAngleD vFromHat vToHat BFrom BTo e c =
      star (BFrom e c) * vToHat e + star (vFromHat e) * BTo e c := by rfl

/-- Stacked angle-difference vector $\mathbf{b}_{\mathrm{ang}}$ (`eq:g_ang`, `appendix.tex:148`). -/
noncomputable def linAngleRHS (vFromHat vToHat : Fin N_e → ℂ) (alphaMax : Fin N_e → ℝ) :
    Fin N_e ⊕ Fin N_e → ℝ :=
  let ξ := linAngleXiHat vFromHat vToHat
  fun row ↦ match row with
    | Sum.inl e => (ξ e).im - Real.tan (alphaMax e) * (ξ e).re
    | Sum.inr e => -(ξ e).im - Real.tan (alphaMax e) * (ξ e).re

@[simp] lemma linAngleRHS_inl (vFromHat vToHat : Fin N_e → ℂ) (alphaMax : Fin N_e → ℝ)
    (e : Fin N_e) : linAngleRHS vFromHat vToHat alphaMax (Sum.inl e) =
      (linAngleXiHat vFromHat vToHat e).im -
        Real.tan (alphaMax e) * (linAngleXiHat vFromHat vToHat e).re := by rfl

@[simp] lemma linAngleRHS_inr (vFromHat vToHat : Fin N_e → ℂ) (alphaMax : Fin N_e → ℝ)
    (e : Fin N_e) : linAngleRHS vFromHat vToHat alphaMax (Sum.inr e) =
      -(linAngleXiHat vFromHat vToHat e).im -
        Real.tan (alphaMax e) * (linAngleXiHat vFromHat vToHat e).re := by rfl

/-- Stacked angle-difference Jacobian $\mathbf{A}_{\mathrm{ang}}$ (`eq:A_ang`,
`appendix.tex:153`). -/
noncomputable def linAngleJac (vFromHat vToHat : Fin N_e → ℂ) (BFrom BTo : Matrix (Fin N_e) col ℂ)
    (alphaMax : Fin N_e → ℝ) : Matrix (Fin N_e ⊕ Fin N_e) col ℝ :=
  let D := linAngleD vFromHat vToHat BFrom BTo
  fun row c ↦ match row with
    | Sum.inl e => (D e c).im - Real.tan (alphaMax e) * (D e c).re
    | Sum.inr e => -(D e c).im - Real.tan (alphaMax e) * (D e c).re

@[simp] lemma linAngleJac_inl (vFromHat vToHat : Fin N_e → ℂ) (BFrom BTo : Matrix (Fin N_e) col ℂ)
    (alphaMax : Fin N_e → ℝ) (e : Fin N_e) (c : col) :
    linAngleJac vFromHat vToHat BFrom BTo alphaMax (Sum.inl e) c =
      (linAngleD vFromHat vToHat BFrom BTo e c).im -
        Real.tan (alphaMax e) * (linAngleD vFromHat vToHat BFrom BTo e c).re := by rfl

@[simp] lemma linAngleJac_inr (vFromHat vToHat : Fin N_e → ℂ) (BFrom BTo : Matrix (Fin N_e) col ℂ)
    (alphaMax : Fin N_e → ℝ) (e : Fin N_e) (c : col) :
    linAngleJac vFromHat vToHat BFrom BTo alphaMax (Sum.inr e) c =
      -(linAngleD vFromHat vToHat BFrom BTo e c).im -
        Real.tan (alphaMax e) * (linAngleD vFromHat vToHat BFrom BTo e c).re := by rfl

/-- Branch-current sensitivity $\mathbf{D}^{\mathrm{br}}_{mn} = y_{mn}
(\mathbf{B}^{\mathrm{full}}_{m,:} - \mathbf{B}^{\mathrm{full}}_{n,:})$ (`appendix.tex:167`). -/
def linBranchCurrentD (yBr : Fin N_e → ℂ) (BFrom BTo : Matrix (Fin N_e) col ℂ) :
    Matrix (Fin N_e) col ℂ := fun e c ↦ yBr e * (BFrom e c - BTo e c)

@[simp] lemma linBranchCurrentD_apply (yBr : Fin N_e → ℂ) (BFrom BTo : Matrix (Fin N_e) col ℂ)
    (e : Fin N_e) (c : col) :
    linBranchCurrentD yBr BFrom BTo e c = yBr e * (BFrom e c - BTo e c) := by rfl

/-- Branch-current magnitude Jacobian $\mathbf{A}_{\mathrm{br}} =
\mathrm{diag}(|\hat{\mathbf{i}}^{\mathrm{br}}|)^{-1}\Re\{\mathrm{diag}(
\overline{\hat{\mathbf{i}}^{\mathrm{br}}})\mathbf{D}^{\mathrm{br}}\}$ (`eq:A_br`,
`appendix.tex:178`). -/
noncomputable def linBranchCurrentJac (yBr vFromHat vToHat : Fin N_e → ℂ)
    (BFrom BTo : Matrix (Fin N_e) col ℂ) : Matrix (Fin N_e) col ℝ :=
  let iHat := branchCurrent yBr vFromHat vToHat
  let Dbr := linBranchCurrentD yBr BFrom BTo
  fun e c ↦ (‖iHat e‖)⁻¹ * (star (iHat e) * Dbr e c).re

@[simp] lemma linBranchCurrentJac_apply (yBr vFromHat vToHat : Fin N_e → ℂ)
    (BFrom BTo : Matrix (Fin N_e) col ℂ) (e : Fin N_e) (c : col) :
    linBranchCurrentJac yBr vFromHat vToHat BFrom BTo e c =
      (‖branchCurrent yBr vFromHat vToHat e‖)⁻¹ *
        (star (branchCurrent yBr vFromHat vToHat e) *
          linBranchCurrentD yBr BFrom BTo e c).re := by rfl

end LinearizedJacobians

/-! ### Exact Real Fréchet Derivatives for All Four Constraint Blocks -/

section FrechetDerivatives

variable {N_p N_0 N_e : ℕ} {row col : Type*}

/-- Real continuous linear functional $x \mapsto \sum_c a_c x_c$ on `col → ℝ`. -/
def realMatrixRowCLM [Fintype col] (a : col → ℝ) : (col → ℝ) →L[ℝ] ℝ :=
  ∑ c : col, a c • ContinuousLinearMap.proj (R := ℝ) c

lemma realMatrixRowCLM_def [Fintype col] (a : col → ℝ) :
    realMatrixRowCLM a = ∑ c : col, a c • ContinuousLinearMap.proj (R := ℝ) c := by rfl

@[simp] lemma realMatrixRowCLM_apply [Fintype col] (a x : col → ℝ) :
    realMatrixRowCLM a x = ∑ c : col, a c * x c := by simp [realMatrixRowCLM_def]

/-- Real continuous linear map $x \mapsto A x$ associated with a real matrix `A`. -/
def realMatrixMulVecCLM [Fintype col] (A : Matrix row col ℝ) : (col → ℝ) →L[ℝ] (row → ℝ) :=
  ContinuousLinearMap.pi fun r ↦ realMatrixRowCLM (A r)

lemma realMatrixMulVecCLM_def [Fintype col] (A : Matrix row col ℝ) :
    realMatrixMulVecCLM A = ContinuousLinearMap.pi fun r ↦ realMatrixRowCLM (A r) := by rfl

@[simp] lemma realMatrixMulVecCLM_apply [Fintype col] (A : Matrix row col ℝ) (x : col → ℝ) :
    realMatrixMulVecCLM A x = A.mulVec x := by
  funext r; simp [realMatrixMulVecCLM_def, Matrix.mulVec, dotProduct]

private lemma hasFDerivAt_complex_affine [Fintype col] (z₀ : ℂ) (d : col → ℂ) (xHat : col → ℝ) :
    HasFDerivAt (fun x : col → ℝ ↦ z₀ + ∑ c : col, d c * ((x c - xHat c : ℝ) : ℂ))
      (∑ c : col, (ContinuousLinearMap.proj (R := ℝ) c).smulRight (d c)) xHat := by
  have hterm : ∀ c ∈ (Finset.univ : Finset col),
      HasFDerivAt (fun x : col → ℝ ↦ d c * ((x c - xHat c : ℝ) : ℂ))
        ((ContinuousLinearMap.proj (R := ℝ) c).smulRight (d c)) xHat := by
    intro c _
    have hproj : HasFDerivAt (fun x : col → ℝ ↦ x c - xHat c)
        (ContinuousLinearMap.proj (R := ℝ) c) xHat := by
      simpa using (hasFDerivAt_apply c xHat).fun_sub (hasFDerivAt_const (xHat c) xHat)
    convert hproj.smul_const (d c) using 1
    funext x; rw [Complex.real_smul, mul_comm]
  have hsum : HasFDerivAt (fun x : col → ℝ ↦ ∑ c : col, d c * ((x c - xHat c : ℝ) : ℂ))
      (∑ c : col, (ContinuousLinearMap.proj (R := ℝ) c).smulRight (d c)) xHat :=
    HasFDerivAt.fun_sum hterm
  simpa using (hasFDerivAt_const z₀ xHat).fun_add hsum

private lemma hasFDerivAt_complex_affine_norm [Fintype col] (z₀ : ℂ) (hz₀ : z₀ ≠ 0)
    (d : col → ℂ) (xHat : col → ℝ) :
    HasFDerivAt (fun x : col → ℝ ↦ ‖z₀ + ∑ c : col, d c * ((x c - xHat c : ℝ) : ℂ)‖)
      (realMatrixRowCLM fun c ↦ (‖z₀‖)⁻¹ * (star z₀ * d c).re) xHat := by
  have hf := hasFDerivAt_complex_affine z₀ d xHat
  have hval : z₀ + ∑ c : col, d c * ((xHat c - xHat c : ℝ) : ℂ) = z₀ := by simp
  have hnorm := (TauCeti.hasFDerivAt_norm_of_ne (by simpa [hval] using hz₀)).comp xHat hf
  convert hnorm using 1
  · rfl
  · ext h
    simp only [realMatrixRowCLM_apply, ContinuousLinearMap.comp_apply, smul_apply, sum_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, innerSL_apply_apply,
      hval, smul_eq_mul, map_sum, inner_smul_right]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hinner : inner ℝ z₀ (d c) = (star z₀ * d c).re := by rw [Complex.inner, mul_comm]; rfl
    rw [hinner]; ring

/-- Exact real Fréchet derivative of $x \mapsto |\widehat{\mathbf{v}} + \mathbf{B}
(\mathbf{x} - \widehat{\mathbf{x}})|$ at $\widehat{\mathbf{x}}$ (`eq:Av_vmag`, `main.tex:450`). -/
theorem hasFDerivAt_affineVoltage_norm [Fintype col] (vHat : Fin N_p → ℂ)
    (B : Matrix (Fin N_p) col ℂ) (xHat : col → ℝ) (hv : ∀ n, vHat n ≠ 0) :
    HasFDerivAt (fun x n ↦ ‖affineVoltageModel vHat B x xHat n‖)
      (realMatrixMulVecCLM (linVoltageMagJac vHat B)) xHat := by
  rw [realMatrixMulVecCLM_def, hasFDerivAt_pi]
  intro n
  convert hasFDerivAt_complex_affine_norm (vHat n) (hv n) (fun c ↦ B n c) xHat using 1
  · funext x; rfl
  · exact congrArg realMatrixRowCLM (funext fun c ↦ linVoltageMagJac_apply vHat B n c)

/-- Exact affine expansion of substation complex power under `affineVoltageModel`
(`appendix.tex:115`). -/
theorem substationPower_affineVoltageModel [Fintype col] (Y : AdmittanceBlocks N_p N_0)
    (v0 : Fin N_0 → ℂ) (vHat : Fin N_p → ℂ) (B : Matrix (Fin N_p) col ℂ)
    (x xHat : col → ℝ) (φ : Fin N_0) :
    substationPower Y v0 (affineVoltageModel vHat B x xHat) φ =
      substationPower Y v0 vHat φ +
        ∑ c : col, (v0 φ * star ((Y.y0L * B) φ c)) * ((x c - xHat c : ℝ) : ℂ) := by
  have hmul : Y.y0L.mulVec (affineVoltageModel vHat B x xHat) φ =
      Y.y0L.mulVec vHat φ + ∑ c : col, (Y.y0L * B) φ c * ((x c - xHat c : ℝ) : ℂ) := by
    simp only [Matrix.mulVec, dotProduct, affineVoltageModel_apply, mul_add,
      Finset.sum_add_distrib, Matrix.mul_apply]
    congr 1
    calc
      ∑ n : Fin N_p, Y.y0L φ n * ∑ c : col, B n c * ((x c - xHat c : ℝ) : ℂ)
          = ∑ n : Fin N_p, ∑ c : col, (Y.y0L φ n * B n c) * ((x c - xHat c : ℝ) : ℂ) := by
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ by ring
      _ = ∑ c : col, ∑ n : Fin N_p, (Y.y0L φ n * B n c) * ((x c - xHat c : ℝ) : ℂ) :=
            Finset.sum_comm
      _ = ∑ c : col, (∑ n : Fin N_p, Y.y0L φ n * B n c) * ((x c - xHat c : ℝ) : ℂ) :=
            Finset.sum_congr rfl fun c _ ↦ by rw [Finset.sum_mul]
  rw [substationPower_apply, substationPower_apply, hmul, star_add, star_sum]
  have hstar : ∑ c : col, star ((Y.y0L * B) φ c * ((x c - xHat c : ℝ) : ℂ)) =
      ∑ c : col, star ((Y.y0L * B) φ c) * ((x c - xHat c : ℝ) : ℂ) :=
    Finset.sum_congr rfl fun c _ ↦ by
      rw [star_mul', Complex.star_def, Complex.conj_ofReal, mul_comm]
  rw [hstar, ← add_assoc, mul_add, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun c _ ↦ by ring

/-- Exact real Fréchet derivative of $x \mapsto |\mathbf{s}_0(\mathbf{v}(\mathbf{x}))|$ at
$\widehat{\mathbf{x}}$ (`eq:As_sub`, `appendix.tex:107-123`). -/
theorem hasFDerivAt_affineSubstation_norm [Fintype col] (Y : AdmittanceBlocks N_p N_0)
    (v0 : Fin N_0 → ℂ) (vHat : Fin N_p → ℂ) (B : Matrix (Fin N_p) col ℂ) (xHat : col → ℝ)
    (hs0 : ∀ φ, substationPower Y v0 vHat φ ≠ 0) :
    HasFDerivAt (fun x φ ↦ ‖substationPower Y v0 (affineVoltageModel vHat B x xHat) φ‖)
      (realMatrixMulVecCLM (linSubstationJac (substationPower Y v0 vHat) v0 Y.y0L B)) xHat := by
  rw [realMatrixMulVecCLM_def, hasFDerivAt_pi]
  intro φ
  have h := hasFDerivAt_complex_affine_norm (substationPower Y v0 vHat φ) (hs0 φ)
    (fun c ↦ v0 φ * star ((Y.y0L * B) φ c)) xHat
  convert h using 1
  · funext x; rw [substationPower_affineVoltageModel]
  · exact congrArg realMatrixRowCLM (funext fun c ↦ by
      simp only [linSubstationJac_apply, mul_assoc])

private lemma hasFDerivAt_affineAngleXi [Fintype col] (vFromHat vToHat : ℂ) (bFrom bTo : col → ℂ)
    (xHat : col → ℝ) :
    HasFDerivAt
      (fun x : col → ℝ ↦
        star (vFromHat + ∑ c : col, bFrom c * ((x c - xHat c : ℝ) : ℂ)) *
          (vToHat + ∑ c : col, bTo c * ((x c - xHat c : ℝ) : ℂ)))
      (∑ c : col, (ContinuousLinearMap.proj (R := ℝ) c).smulRight
        (star (bFrom c) * vToHat + star vFromHat * bTo c)) xHat := by
  have hFrom := hasFDerivAt_complex_affine vFromHat bFrom xHat
  have hTo := hasFDerivAt_complex_affine vToHat bTo xHat
  have hvalFrom : vFromHat + ∑ c : col, bFrom c * ((xHat c - xHat c : ℝ) : ℂ) = vFromHat := by
    simp
  have hvalTo : vToHat + ∑ c : col, bTo c * ((xHat c - xHat c : ℝ) : ℂ) = vToHat := by simp
  convert hFrom.star.mul hTo using 1
  ext h
  simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
    hvalFrom, hvalTo, Complex.real_smul, smul_eq_mul, map_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  change ((h c : ℝ) : ℂ) * (star (bFrom c) * vToHat + star vFromHat * bTo c) =
    star vFromHat * (((h c : ℝ) : ℂ) * bTo c) + vToHat * star (((h c : ℝ) : ℂ) * bFrom c)
  rw [star_mul', Complex.star_def, Complex.conj_ofReal]; ring

/-- Exact real Fréchet derivative of $\mathbf{b}_{\mathrm{ang}}(\mathbf{x})$ under the affine
branch-terminal voltage model (`eq:g_ang`–`eq:A_ang`, `appendix.tex:125-159`). -/
theorem hasFDerivAt_affineAngleRHS [Fintype col] (vFromHat vToHat : Fin N_e → ℂ)
    (BFrom BTo : Matrix (Fin N_e) col ℂ) (alphaMax : Fin N_e → ℝ) (xHat : col → ℝ) :
    HasFDerivAt
      (fun x : col → ℝ ↦
        linAngleRHS
          (fun e ↦ vFromHat e + ∑ c : col, BFrom e c * ((x c - xHat c : ℝ) : ℂ))
          (fun e ↦ vToHat e + ∑ c : col, BTo e c * ((x c - xHat c : ℝ) : ℂ))
          alphaMax)
      (realMatrixMulVecCLM (linAngleJac vFromHat vToHat BFrom BTo alphaMax)) xHat := by
  rw [realMatrixMulVecCLM_def, hasFDerivAt_pi]
  intro row
  cases row with
  | inl e =>
    have hxi := hasFDerivAt_affineAngleXi (vFromHat e) (vToHat e) (BFrom e) (BTo e) xHat
    convert (Complex.imCLM.hasFDerivAt.comp xHat hxi).sub
      ((Complex.reCLM.hasFDerivAt.comp xHat hxi).const_mul (Real.tan (alphaMax e))) using 1
    · funext x; simp [linAngleRHS_inl, linAngleXiHat_apply]
    · ext h
      simp only [realMatrixRowCLM_apply, linAngleJac_inl, linAngleD_apply, sub_apply, smul_apply,
        ContinuousLinearMap.comp_apply, sum_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.proj_apply, Complex.real_smul, smul_eq_mul, map_sum,
        Complex.imCLM_apply, Complex.reCLM_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
  | inr e =>
    have hxi := hasFDerivAt_affineAngleXi (vFromHat e) (vToHat e) (BFrom e) (BTo e) xHat
    convert (Complex.imCLM.hasFDerivAt.comp xHat hxi).neg.sub
      ((Complex.reCLM.hasFDerivAt.comp xHat hxi).const_mul (Real.tan (alphaMax e))) using 1
    · funext x; simp [linAngleRHS_inr, linAngleXiHat_apply]
    · ext h
      simp only [realMatrixRowCLM_apply, linAngleJac_inr, linAngleD_apply, sub_apply, neg_apply,
        smul_apply, ContinuousLinearMap.comp_apply, sum_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.proj_apply, Complex.real_smul, smul_eq_mul, map_sum,
        Complex.imCLM_apply, Complex.reCLM_apply, Finset.mul_sum, ← Finset.sum_neg_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring

/-- Exact affine expansion of static branch current under affine terminal voltages
(`appendix.tex:166-169`). -/
theorem branchCurrent_affine [Fintype col] (yBr vFromHat vToHat : Fin N_e → ℂ)
    (BFrom BTo : Matrix (Fin N_e) col ℂ) (x xHat : col → ℝ) (e : Fin N_e) :
    branchCurrent yBr
        (fun e' ↦ vFromHat e' + ∑ c : col, BFrom e' c * ((x c - xHat c : ℝ) : ℂ))
        (fun e' ↦ vToHat e' + ∑ c : col, BTo e' c * ((x c - xHat c : ℝ) : ℂ)) e =
      branchCurrent yBr vFromHat vToHat e +
        ∑ c : col, linBranchCurrentD yBr BFrom BTo e c * ((x c - xHat c : ℝ) : ℂ) := by
  simp only [branchCurrent_apply, linBranchCurrentD_apply]
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib, mul_add, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun c _ ↦ by ring

/-- Exact real Fréchet derivative of $x \mapsto |i_{mn}(\mathbf{x})|$ at $\widehat{\mathbf{x}}$
(`eq:A_br`, `appendix.tex:161-179`). -/
theorem hasFDerivAt_affineBranchCurrent_norm [Fintype col] (yBr vFromHat vToHat : Fin N_e → ℂ)
    (BFrom BTo : Matrix (Fin N_e) col ℂ) (xHat : col → ℝ)
    (hi : ∀ e, branchCurrent yBr vFromHat vToHat e ≠ 0) :
    HasFDerivAt
      (fun x : col → ℝ ↦ fun e ↦
        ‖branchCurrent yBr
          (fun e' ↦ vFromHat e' + ∑ c : col, BFrom e' c * ((x c - xHat c : ℝ) : ℂ))
          (fun e' ↦ vToHat e' + ∑ c : col, BTo e' c * ((x c - xHat c : ℝ) : ℂ)) e‖)
      (realMatrixMulVecCLM (linBranchCurrentJac yBr vFromHat vToHat BFrom BTo)) xHat := by
  rw [realMatrixMulVecCLM_def, hasFDerivAt_pi]
  intro e
  have h := hasFDerivAt_complex_affine_norm (branchCurrent yBr vFromHat vToHat e) (hi e)
    (fun c ↦ linBranchCurrentD yBr BFrom BTo e c) xHat
  convert h using 1
  · funext x; rw [branchCurrent_affine]
  · exact congrArg realMatrixRowCLM
      (funext fun c ↦ linBranchCurrentJac_apply yBr vFromHat vToHat BFrom BTo e c)

end FrechetDerivatives

/-! ### Appendix D: Stacked Network Constraints, Offset, and Consistency -/

section StackedConstraints

/-- Row index type for the four stacked network constraint blocks (`appendix.tex:182-212`). -/
abbrev NetworkConstraintIdx (N_p N_0 N_e : ℕ) :=
  Fin N_p ⊕ Fin N_0 ⊕ (Fin N_e ⊕ Fin N_e) ⊕ Fin N_e

/-- Offset vector $\mathbf{b}(\widehat{\mathbf{x}}) = \mathbf{g}(\widehat{\mathbf{x}}) -
\mathbf{A}(\widehat{\mathbf{x}})\widehat{\mathbf{x}}$ (`appendix.tex:190-195`). -/
def linearizedOffset {row col : Type*} [Fintype col] (g : (col → ℝ) → (row → ℝ))
    (A : (col → ℝ) → Matrix row col ℝ) (xHat : col → ℝ) : row → ℝ :=
  g xHat - (A xHat).mulVec xHat

lemma linearizedOffset_def {row col : Type*} [Fintype col] (g : (col → ℝ) → (row → ℝ))
    (A : (col → ℝ) → Matrix row col ℝ) (xHat : col → ℝ) :
    linearizedOffset g A xHat = g xHat - (A xHat).mulVec xHat := by rfl

@[simp] lemma linearizedOffset_apply {row col : Type*} [Fintype col] (g : (col → ℝ) → (row → ℝ))
    (A : (col → ℝ) → Matrix row col ℝ) (xHat : col → ℝ) (r : row) :
    linearizedOffset g A xHat r = g xHat r - (A xHat).mulVec xHat r := by rfl

/-- Consistency identity $\mathbf{A}(\widehat{\mathbf{x}})\widehat{\mathbf{x}} +
\mathbf{b}(\widehat{\mathbf{x}}) = \mathbf{g}(\widehat{\mathbf{x}})$ (`as:linear_model`,
`main.tex:499`). -/
@[simp] theorem mulVec_add_linearizedOffset {row col : Type*} [Fintype col]
    (g : (col → ℝ) → (row → ℝ)) (A : (col → ℝ) → Matrix row col ℝ) (xHat : col → ℝ) :
    (A xHat).mulVec xHat + linearizedOffset g A xHat = g xHat :=
  add_sub_cancel _ _

section StackedBlocks

variable {N_p N_0 N_e : ℕ} {col : Type*}
  (Y : AdmittanceBlocks N_p N_0) (v0 : Fin N_0 → ℂ)
  (fromNode toNode : Fin N_e → Fin N_p ⊕ Fin N_0)
  (yBr : Fin N_e → ℂ) (alphaMax : Fin N_e → ℝ)

/-- Stacked nonlinear network constraint vector $\mathbf{g}(\mathbf{v}) =
(|\mathbf{v}|, |\mathbf{s}_0|, \mathbf{b}_{\mathrm{ang}}, |\mathbf{i}^{\mathrm{br}}|)$
(`appendix.tex:182-195`). -/
noncomputable def stackedNetworkConstraints (v : Fin N_p → ℂ) :
    NetworkConstraintIdx N_p N_0 N_e → ℝ :=
  let vFull := fullBusVoltage v v0
  let vFrom := fun e ↦ vFull (fromNode e)
  let vTo := fun e ↦ vFull (toNode e)
  fun idx ↦ match idx with
    | Sum.inl n => ‖v n‖
    | Sum.inr (Sum.inl φ) => ‖substationPower Y v0 v φ‖
    | Sum.inr (Sum.inr (Sum.inl r)) => linAngleRHS vFrom vTo alphaMax r
    | Sum.inr (Sum.inr (Sum.inr e)) => ‖branchCurrent yBr vFrom vTo e‖

@[simp] lemma stackedNetworkConstraints_v (v : Fin N_p → ℂ) (n : Fin N_p) :
    stackedNetworkConstraints Y v0 fromNode toNode yBr alphaMax v (Sum.inl n) = ‖v n‖ := by rfl
@[simp] lemma stackedNetworkConstraints_s (v : Fin N_p → ℂ) (φ : Fin N_0) :
    stackedNetworkConstraints Y v0 fromNode toNode yBr alphaMax v (Sum.inr (Sum.inl φ)) =
      ‖substationPower Y v0 v φ‖ := by rfl
@[simp] lemma stackedNetworkConstraints_ang (v : Fin N_p → ℂ) (r : Fin N_e ⊕ Fin N_e) :
    stackedNetworkConstraints Y v0 fromNode toNode yBr alphaMax v
        (Sum.inr (Sum.inr (Sum.inl r))) =
      linAngleRHS (fun e ↦ fullBusVoltage v v0 (fromNode e))
        (fun e ↦ fullBusVoltage v v0 (toNode e)) alphaMax r := by rfl
@[simp] lemma stackedNetworkConstraints_br (v : Fin N_p → ℂ) (e : Fin N_e) :
    stackedNetworkConstraints Y v0 fromNode toNode yBr alphaMax v
        (Sum.inr (Sum.inr (Sum.inr e))) =
      ‖branchCurrent yBr (fun e' ↦ fullBusVoltage v v0 (fromNode e'))
        (fun e' ↦ fullBusVoltage v v0 (toNode e')) e‖ := by rfl

/-- Stacked linearized network constraint Jacobian $\mathbf{A}(\widehat{\mathbf{x}}) =
[\mathbf{A}_v^\top, \mathbf{A}_s^\top, \mathbf{A}_{\mathrm{ang}}^\top,
\mathbf{A}_{\mathrm{br}}^\top]^\top$ (`appendix.tex:184-189`). -/
noncomputable def stackedLinJac (vHat : Fin N_p → ℂ) (B : Matrix (Fin N_p) col ℂ) :
    Matrix (NetworkConstraintIdx N_p N_0 N_e) col ℝ :=
  let s0Hat := substationPower Y v0 vHat
  let vFullHat := fullBusVoltage vHat v0
  let BFull := fullSensitivityB B
  let vFromHat := fun e ↦ vFullHat (fromNode e)
  let vToHat := fun e ↦ vFullHat (toNode e)
  let BFrom : Matrix (Fin N_e) col ℂ := fun e c ↦ BFull (fromNode e) c
  let BTo : Matrix (Fin N_e) col ℂ := fun e c ↦ BFull (toNode e) c
  fun idx c ↦ match idx with
    | Sum.inl n => linVoltageMagJac vHat B n c
    | Sum.inr (Sum.inl φ) => linSubstationJac s0Hat v0 Y.y0L B φ c
    | Sum.inr (Sum.inr (Sum.inl r)) => linAngleJac vFromHat vToHat BFrom BTo alphaMax r c
    | Sum.inr (Sum.inr (Sum.inr e)) => linBranchCurrentJac yBr vFromHat vToHat BFrom BTo e c

@[simp] lemma stackedLinJac_v (vHat : Fin N_p → ℂ) (B : Matrix (Fin N_p) col ℂ)
    (n : Fin N_p) (c : col) :
    stackedLinJac Y v0 fromNode toNode yBr alphaMax vHat B (Sum.inl n) c =
      linVoltageMagJac vHat B n c := by rfl
@[simp] lemma stackedLinJac_s (vHat : Fin N_p → ℂ) (B : Matrix (Fin N_p) col ℂ)
    (φ : Fin N_0) (c : col) :
    stackedLinJac Y v0 fromNode toNode yBr alphaMax vHat B (Sum.inr (Sum.inl φ)) c =
      linSubstationJac (substationPower Y v0 vHat) v0 Y.y0L B φ c := by rfl
@[simp] lemma stackedLinJac_ang (vHat : Fin N_p → ℂ) (B : Matrix (Fin N_p) col ℂ)
    (r : Fin N_e ⊕ Fin N_e) (c : col) :
    stackedLinJac Y v0 fromNode toNode yBr alphaMax vHat B (Sum.inr (Sum.inr (Sum.inl r))) c =
      linAngleJac (fun e ↦ fullBusVoltage vHat v0 (fromNode e))
        (fun e ↦ fullBusVoltage vHat v0 (toNode e))
        (fun e c' ↦ fullSensitivityB B (fromNode e) c')
        (fun e c' ↦ fullSensitivityB B (toNode e) c') alphaMax r c := by rfl
@[simp] lemma stackedLinJac_br (vHat : Fin N_p → ℂ) (B : Matrix (Fin N_p) col ℂ)
    (e : Fin N_e) (c : col) :
    stackedLinJac Y v0 fromNode toNode yBr alphaMax vHat B (Sum.inr (Sum.inr (Sum.inr e))) c =
      linBranchCurrentJac yBr (fun e' ↦ fullBusVoltage vHat v0 (fromNode e'))
        (fun e' ↦ fullBusVoltage vHat v0 (toNode e'))
        (fun e' c' ↦ fullSensitivityB B (fromNode e') c')
        (fun e' c' ↦ fullSensitivityB B (toNode e') c') e c := by rfl

/-- Stacked upper bound vector $\mathbf{u} = (|\mathbf{v}|^{\mathrm{max}},
\mathbf{s}_0^{\mathrm{max}}, \mathbf{0}, \mathbf{i}^{\mathrm{br,max}})$ (`appendix.tex:203-209`). -/
def stackedLinUpperBound (vMax : Fin N_p → ℝ) (s0Max : Fin N_0 → ℝ) (iMax : Fin N_e → ℝ) :
    NetworkConstraintIdx N_p N_0 N_e → ℝ :=
  fun idx ↦ match idx with
    | Sum.inl n => vMax n
    | Sum.inr (Sum.inl φ) => s0Max φ
    | Sum.inr (Sum.inr (Sum.inl _)) => 0
    | Sum.inr (Sum.inr (Sum.inr e)) => iMax e

@[simp] lemma stackedLinUpperBound_v (vMax : Fin N_p → ℝ) (s0Max : Fin N_0 → ℝ)
    (iMax : Fin N_e → ℝ) (n : Fin N_p) :
    stackedLinUpperBound vMax s0Max iMax (Sum.inl n) = vMax n := by rfl
@[simp] lemma stackedLinUpperBound_s (vMax : Fin N_p → ℝ) (s0Max : Fin N_0 → ℝ)
    (iMax : Fin N_e → ℝ) (φ : Fin N_0) :
    stackedLinUpperBound vMax s0Max iMax (Sum.inr (Sum.inl φ)) = s0Max φ := by rfl
@[simp] lemma stackedLinUpperBound_ang (vMax : Fin N_p → ℝ) (s0Max : Fin N_0 → ℝ)
    (iMax : Fin N_e → ℝ) (r : Fin N_e ⊕ Fin N_e) :
    stackedLinUpperBound vMax s0Max iMax (Sum.inr (Sum.inr (Sum.inl r))) = 0 := by rfl
@[simp] lemma stackedLinUpperBound_br (vMax : Fin N_p → ℝ) (s0Max : Fin N_0 → ℝ)
    (iMax : Fin N_e → ℝ) (e : Fin N_e) :
    stackedLinUpperBound vMax s0Max iMax (Sum.inr (Sum.inr (Sum.inr e))) = iMax e := by rfl

/-- Joint exact real Fréchet derivative of `stackedNetworkConstraints` composed with
`affineVoltageModel` at $\widehat{\mathbf{x}}$, showing that `stackedLinJac` is its exact Jacobian
matrix (`appendix.tex:182-212`). -/
theorem hasFDerivAt_stackedNetworkConstraints [Fintype col]
    (vHat : Fin N_p → ℂ) (B : Matrix (Fin N_p) col ℂ) (xHat : col → ℝ)
    (hv : ∀ n, vHat n ≠ 0) (hs0 : ∀ φ, substationPower Y v0 vHat φ ≠ 0)
    (hi : ∀ e, branchCurrent yBr (fun e' ↦ fullBusVoltage vHat v0 (fromNode e'))
      (fun e' ↦ fullBusVoltage vHat v0 (toNode e')) e ≠ 0) :
    HasFDerivAt
      (fun x : col → ℝ ↦
        stackedNetworkConstraints Y v0 fromNode toNode yBr alphaMax
          (affineVoltageModel vHat B x xHat))
      (realMatrixMulVecCLM (stackedLinJac Y v0 fromNode toNode yBr alphaMax vHat B)) xHat := by
  let vF := fun e ↦ fullBusVoltage vHat v0 (fromNode e)
  let vT := fun e ↦ fullBusVoltage vHat v0 (toNode e)
  let BF : Matrix (Fin N_e) col ℂ := fun e c ↦ fullSensitivityB B (fromNode e) c
  let BT : Matrix (Fin N_e) col ℂ := fun e c ↦ fullSensitivityB B (toNode e) c
  have hV := hasFDerivAt_affineVoltage_norm vHat B xHat hv
  have hS := hasFDerivAt_affineSubstation_norm Y v0 vHat B xHat hs0
  have hAng := hasFDerivAt_affineAngleRHS vF vT BF BT alphaMax xHat
  have hBr := hasFDerivAt_affineBranchCurrent_norm yBr vF vT BF BT xHat hi
  rw [realMatrixMulVecCLM_def] at hV hS hAng hBr ⊢
  rw [hasFDerivAt_pi] at hV hS hAng hBr ⊢
  intro idx
  cases idx with
  | inl n =>
    convert hV n using 1
    · rfl
    · exact congrArg realMatrixRowCLM
        (funext fun c ↦ stackedLinJac_v Y v0 fromNode toNode yBr alphaMax vHat B n c)
  | inr idx1 =>
    cases idx1 with
    | inl φ =>
      convert hS φ using 1
      · rfl
      · exact congrArg realMatrixRowCLM
          (funext fun c ↦ stackedLinJac_s Y v0 fromNode toNode yBr alphaMax vHat B φ c)
    | inr idx2 =>
      cases idx2 with
      | inl r =>
        convert hAng r using 1
        · funext x; simp only [stackedNetworkConstraints_ang]
          congr 1 <;> funext e <;>
            simpa [affineFullVoltageModel] using affineFullVoltageModel_apply vHat v0 B x xHat _
        · exact congrArg realMatrixRowCLM
            (funext fun c ↦ stackedLinJac_ang Y v0 fromNode toNode yBr alphaMax vHat B r c)
      | inr e =>
        convert hBr e using 1
        · funext x; simp only [stackedNetworkConstraints_br]
          congr 2 <;> funext e' <;>
            simpa [affineFullVoltageModel] using affineFullVoltageModel_apply vHat v0 B x xHat _
        · exact congrArg realMatrixRowCLM
            (funext fun c ↦ stackedLinJac_br Y v0 fromNode toNode yBr alphaMax vHat B e c)

end StackedBlocks

end StackedConstraints

end Papers.arxiv_2608_25095
