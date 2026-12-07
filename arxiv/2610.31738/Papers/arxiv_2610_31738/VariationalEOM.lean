module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastiano Cominelli, Régis Cottereau,
   Sergey Gavrilyuk, Bruno Lombard, Fabien Petitpas, "Strongly non-linear continuous model for
   wave propagation in 2D granular media: derivation and hyperbolicity analysis",
   arXiv:2610.31738 (v2), https://arxiv.org/abs/2610.31738. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2610_31738.Defs
public import Papers.arxiv_2610_31738.EulerianSystem
public import Papers.arxiv_2610_31738.Homogenization

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Section 2.3 Variational Equations of Motion and Integral Joint Non-Vacuity

Formalization of the leading-order Euler–Lagrange / Piola-divergence derivation
`∇ · (∂e/∂F) = H ∇_a(Fa) + o(ε⁴)` (`main_text.tex:419–438`, Eqs. 427–435) and a joint
non-vacuity theorem simultaneously realizing all hypotheses of
`integral2_thirdGradEnergy_eq_secondGradEnergy` and `boussinesq_action_identity` on a compact
smooth spatio-temporal configuration.

## Main declarations
- `Papers.«arxiv-2610.31738».hasDerivAt_chainPotential_entry`,
  `Papers.«arxiv-2610.31738».hasFDerivAt_chainPotential_mat`: Piola stress `hᵢ(Fa) aⱼ`.
- `Papers.«arxiv-2610.31738».piolaDivergence_chainPotential_eq_hess_gradAb`: spatial divergence
  `∑ⱼ ∂_{Xⱼ}(hᵢ(Fa) aⱼ) = (H ∇_a(Fa))ᵢ`.
- `Papers.«arxiv-2610.31738».variationalEOM_leadingOrder_isLittleO`: `o(ε⁴)` momentum balance
  from `e = h(Fa) + o(ε³)` under multiscale spatial scaling.
- `Papers.«arxiv-2610.31738».nonvacuity_secondGrad_and_boussinesq_action`: explicit smooth
  configuration simultaneously satisfying all hypotheses of
  `integral2_thirdGradEnergy_eq_secondGradEnergy` and `boussinesq_action_identity`.

## Source correspondence
- `main_text.tex` (`arXiv:2610.31738v2`), Sections 2.2–2.3
  (lines 388–482).
-/

public section

namespace Papers.arxiv_2610_31738

open Asymptotics Filter MeasureTheory Set
open scoped ContinuousLinearMap InnerProductSpace Interval Matrix.Norms.Operator Topology

/-! ### 1. Leading-Order Variational EOM Derivation (lines 419–438, Eqs. 427–435) -/

private noncomputable def matVec2LM (a : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun M := matVec2 M a
  map_add' M N := by
    rw [vec2_ext_iff]; simp only [matVec2_zero, matVec2_one, PiLp.add_apply, Matrix.add_apply]
    constructor <;> ring
  map_smul' c M := by
    rw [vec2_ext_iff]
    simp only [matVec2_zero, matVec2_one, RingHom.id_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.smul_apply]
    constructor <;> ring

private noncomputable def matVec2CLM (a : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (matVec2LM a).toContinuousLinearMap

private lemma matVec2CLM_apply (a : EuclideanSpace ℝ (Fin 2))
    (M : Matrix (Fin 2) (Fin 2) ℝ) : matVec2CLM a M = matVec2 M a := rfl

private lemma matVec2_add_smul (F G : Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ)
    (a : EuclideanSpace ℝ (Fin 2)) :
    matVec2 (F + s • G) a = matVec2 F a + s • matVec2 G a := by
  rw [vec2_ext_iff]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, matVec2_zero, matVec2_one,
    Matrix.add_apply, Matrix.smul_apply]
  constructor <;> ring

/-- Directional derivative `∂(h(Fa))/∂F_{ij} = hᵢ(Fa) aⱼ` of the single-chain potential
(Eq. 428–429). -/
theorem hasDerivAt_chainPotential_entry {kH n : ℝ} (hn : 0 < n)
    (a : EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (hb : matVec2 F a ≠ 0) (hlt : ‖matVec2 F a‖ < ‖a‖) (i j : Fin 2) :
    HasDerivAt (fun s : ℝ ↦ chainPotential kH n a (matVec2 (F + s • elemMat2 i j) a))
      (chainPotentialGrad kH n a (matVec2 F a) i * a j) 0 := by
  have hlin' : (fun s : ℝ ↦ matVec2 (F + s • elemMat2 i j) a) =
      fun s : ℝ ↦ matVec2 F a + s • matVec2 (elemMat2 i j) a := by
    ext s k
    exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v k)
      (matVec2_add_smul F (elemMat2 i j) s a)
  have hpath : HasDerivAt (fun s : ℝ ↦ matVec2 (F + s • elemMat2 i j) a)
      (matVec2 (elemMat2 i j) a) 0 := by
    rw [hlin']
    have hd := ((hasDerivAt_id (0 : ℝ)).smul_const (matVec2 (elemMat2 i j) a)).const_add
      (matVec2 F a)
    exact hd.congr_deriv (one_smul ℝ _)
  have h0 : matVec2 F a + (0 : ℝ) • matVec2 (elemMat2 i j) a = matVec2 F a := by
    rw [zero_smul, add_zero]
  have hfc : HasFDerivAt (chainPotential kH n a)
      (innerSL ℝ (chainPotentialGrad kH n a (matVec2 F a)))
      (matVec2 F a + (0 : ℝ) • matVec2 (elemMat2 i j) a) := by
    rw [h0]
    exact hasFDerivAt_chainPotential (kH := kH) hn hb hlt
  have hf : HasDerivAt
      (fun s : ℝ ↦ chainPotential kH n a (matVec2 F a + s • matVec2 (elemMat2 i j) a))
      ((innerSL ℝ (chainPotentialGrad kH n a (matVec2 F a))) (matVec2 (elemMat2 i j) a)) 0 :=
    hfc.comp_hasDerivAt (0 : ℝ) (by rw [hlin'] at hpath; exact hpath)
  have hf' : HasDerivAt
      (fun s : ℝ ↦ chainPotential kH n a (matVec2 (F + s • elemMat2 i j) a))
      ((innerSL ℝ (chainPotentialGrad kH n a (matVec2 F a))) (matVec2 (elemMat2 i j) a)) 0 := by
    convert hf using 1
    ext s
    exact congrArg (chainPotential kH n a) (congrFun hlin' s)
  refine hf'.congr_deriv ?_
  simp only [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, Fin.sum_univ_two, star_trivial, matVec2_zero, matVec2_one, elemMat2_apply]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Full matrix Fréchet derivative of `M ↦ h(M a)` at `F`:
`D(M ↦ h(Ma))(F)(dF) = ⟪h(Fa), dF a⟫`. -/
theorem hasFDerivAt_chainPotential_mat {kH n : ℝ} (hn : 0 < n)
    (a : EuclideanSpace ℝ (Fin 2)) (F : Matrix (Fin 2) (Fin 2) ℝ)
    (hb : matVec2 F a ≠ 0) (hlt : ‖matVec2 F a‖ < ‖a‖) :
    ∃ L : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ,
      HasFDerivAt (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ chainPotential kH n a (matVec2 M a))
        L F ∧
      ∀ dF : Matrix (Fin 2) (Fin 2) ℝ,
        L dF = ∑ i : Fin 2, ∑ j : Fin 2,
          (chainPotentialGrad kH n a (matVec2 F a) i * a j) * dF i j := by
  refine ⟨(innerSL ℝ (chainPotentialGrad kH n a (matVec2 F a))).comp (matVec2CLM a), ?_, ?_⟩
  · have hcomp := (hasFDerivAt_chainPotential (kH := kH) hn hb hlt).comp F
      (matVec2CLM a).hasFDerivAt
    exact hcomp
  · intro dF
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, matVec2CLM_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial,
      matVec2_zero, matVec2_one]
    ring

/-- Spatial divergence of the leading-order Piola stress `P_{ij}(q) = hᵢ(F(q) a) aⱼ` equals
`H(F(p) a) *ᵥ ∇_a(F a)(p)` (Eqs. 427–435). -/
theorem piolaDivergence_chainPotential_eq_hess_gradAb {kH n : ℝ}
    (a : EuclideanSpace ℝ (Fin 2)) {F : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {DF : ℝ × ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ} {p : ℝ × ℝ}
    (hF : HasFDerivAt F DF p) (hb : matVec2 (F p) a ≠ 0) (hlt : ‖matVec2 (F p) a‖ < ‖a‖) :
    ∃ dP : Fin 2 → Fin 2 → (ℝ × ℝ →L[ℝ] ℝ),
      (∀ i j : Fin 2, HasFDerivAt
        (fun q ↦ chainPotentialGrad kH n a (matVec2 (F q) a) i * a j) (dP i j) p) ∧
      vec2 (dP 0 0 (1, 0) + dP 0 1 (0, 1)) (dP 1 0 (1, 0) + dP 1 1 (0, 1)) =
        Matrix.toEuclideanLin (chainPotentialHess kH n a (matVec2 (F p) a))
          (matVec2 (DF (a 0, a 1)) a) := by
  let b : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun q ↦ matVec2 (F q) a
  let Db : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := (matVec2CLM a).comp DF
  have hb_diff : HasFDerivAt b Db p := (matVec2CLM a).hasFDerivAt.comp p hF
  have hh_diff : HasFDerivAt (fun q ↦ chainPotentialGrad kH n a (b q))
      ((Matrix.toEuclideanLin (chainPotentialHess kH n a (b p))).toContinuousLinearMap.comp Db)
      p := (hasFDerivAt_chainPotentialGrad (kH := kH) (n := n) hb hlt).comp p hb_diff
  let coordCLM : Fin 2 → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := fun i ↦ EuclideanSpace.proj i
  let dP : Fin 2 → Fin 2 → (ℝ × ℝ →L[ℝ] ℝ) := fun i j ↦
    (a j) • ((coordCLM i).comp
      ((Matrix.toEuclideanLin (chainPotentialHess kH n a (b p))).toContinuousLinearMap.comp Db))
  refine ⟨dP, fun i j ↦ ?_, ?_⟩
  · have hi := ((coordCLM i).hasFDerivAt.comp p hh_diff).mul_const (a j)
    refine hi.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v
    simp [dP, smul_eq_mul]
  · have hsum_vec : (a 0) • ((1 : ℝ), (0 : ℝ)) + (a 1) • ((0 : ℝ), (1 : ℝ)) =
        (a 0, a 1) := by ext <;> simp
    have hdiv_i : ∀ i : Fin 2, dP i 0 (1, 0) + dP i 1 (0, 1) =
        (Matrix.toEuclideanLin (chainPotentialHess kH n a (b p))
          (Db (a 0, a 1))) i := fun i ↦ by
      let L : ℝ × ℝ →L[ℝ] ℝ := (coordCLM i).comp
        ((Matrix.toEuclideanLin (chainPotentialHess kH n a (b p))).toContinuousLinearMap.comp Db)
      change a 0 * L (1, 0) + a 1 * L (0, 1) = L (a 0, a 1)
      rw [← smul_eq_mul, ← smul_eq_mul, ← L.map_smul, ← L.map_smul, ← L.map_add, hsum_vec]
    rw [vec2_ext_iff]
    refine ⟨?_, ?_⟩
    · rw [vec2_zero, hdiv_i 0]; rfl
    · rw [vec2_one, hdiv_i 1]; rfl

/-- Multiscale leading-order Euler–Lagrange EOM (Eqs. 417, 427–437): under slow spatial scaling
`X ↦ ε • X`, differentiating the leading-order Piola stress `(h(F(ε X) a) + S_ε(ε X)) ⊗ a`
yields `ε • H(b₀) ∇_a(F a) + o(ε⁴)` whenever `∇_a S_ε = o(ε³)`. -/
theorem variationalEOM_leadingOrder_isLittleO {kH n : ℝ}
    (a : EuclideanSpace ℝ (Fin 2)) {F : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {DF : ℝ × ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ}
    (hF : HasFDerivAt F DF (0, 0)) (hb : matVec2 (F (0, 0)) a ≠ 0)
    (hlt : ‖matVec2 (F (0, 0)) a‖ < ‖a‖)
    {S : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 2)}
    {DS : ℝ → (ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2))}
    (hS : ∀ ε : ℝ, HasFDerivAt (S ε) (DS ε) (0, 0))
    (hS_order : (fun ε : ℝ ↦ DS ε (a 0, a 1)) =o[𝓝 0] fun ε : ℝ ↦ ε ^ 3)
    {ddtU : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hEOM : ∀ ε : ℝ, ∀ dP : Fin 2 → Fin 2 → (ℝ × ℝ →L[ℝ] ℝ),
      (∀ i j : Fin 2, HasFDerivAt
        (fun q ↦ (chainPotentialGrad kH n a (matVec2 (F (ε • q)) a) i +
          S ε (ε • q) i) * a j) (dP i j) (0, 0)) →
      ddtU ε = vec2 (dP 0 0 (1, 0) + dP 0 1 (0, 1)) (dP 1 0 (1, 0) + dP 1 1 (0, 1))) :
    (fun ε : ℝ ↦ ddtU ε -
        ε • Matrix.toEuclideanLin (chainPotentialHess kH n a (matVec2 (F (0, 0)) a))
          (matVec2 (DF (a 0, a 1)) a)) =o[𝓝 0] fun ε : ℝ ↦ ε ^ 4 := by
  have hdiff_id : (fun ε : ℝ ↦ ddtU ε -
      ε • Matrix.toEuclideanLin (chainPotentialHess kH n a (matVec2 (F (0, 0)) a))
        (matVec2 (DF (a 0, a 1)) a)) = fun ε : ℝ ↦ ε • DS ε (a 0, a 1) := by
    ext ε k
    let p₀ : ℝ × ℝ := (0, 0)
    let H₀ := Matrix.toEuclideanLin (chainPotentialHess kH n a (matVec2 (F p₀) a))
    let b : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun q ↦ matVec2 (F q) a
    let Db : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := (matVec2CLM a).comp DF
    have hb_diff : HasFDerivAt b Db p₀ := (matVec2CLM a).hasFDerivAt.comp p₀ hF
    have hh_diff : HasFDerivAt (fun q ↦ chainPotentialGrad kH n a (b q))
        (H₀.toContinuousLinearMap.comp Db) p₀ :=
      (hasFDerivAt_chainPotentialGrad (kH := kH) (n := n) hb hlt).comp p₀ hb_diff
    have hscale : HasFDerivAt (fun q : ℝ × ℝ ↦ ε • q)
        (ε • ContinuousLinearMap.id ℝ (ℝ × ℝ)) p₀ :=
      (hasFDerivAt_id p₀).const_smul ε
    have hsc0 : ε • p₀ = p₀ := smul_zero ε
    have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ chainPotentialGrad kH n a (b (ε • q)))
        ((H₀.toContinuousLinearMap.comp Db).comp (ε • ContinuousLinearMap.id ℝ (ℝ × ℝ))) p₀ :=
      (by rwa [hsc0] : HasFDerivAt (fun q ↦ chainPotentialGrad kH n a (b q)) _ (ε • p₀)).comp
        p₀ hscale
    have h2 : HasFDerivAt (fun q : ℝ × ℝ ↦ S ε (ε • q))
        ((DS ε).comp (ε • ContinuousLinearMap.id ℝ (ℝ × ℝ))) p₀ :=
      (by rw [hsc0]; exact hS ε : HasFDerivAt (S ε) (DS ε) (ε • p₀)).comp p₀ hscale
    have hsum_diff : HasFDerivAt
        (fun q : ℝ × ℝ ↦ chainPotentialGrad kH n a (b (ε • q)) + S ε (ε • q))
        (((H₀.toContinuousLinearMap.comp Db).comp (ε • ContinuousLinearMap.id ℝ (ℝ × ℝ))) +
          ((DS ε).comp (ε • ContinuousLinearMap.id ℝ (ℝ × ℝ)))) p₀ := h1.add h2
    let coordCLM : Fin 2 → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := fun i ↦ EuclideanSpace.proj i
    let dP : Fin 2 → Fin 2 → (ℝ × ℝ →L[ℝ] ℝ) := fun i j ↦
      (a j) • ((coordCLM i).comp
        (((H₀.toContinuousLinearMap.comp Db).comp (ε • ContinuousLinearMap.id ℝ (ℝ × ℝ))) +
          ((DS ε).comp (ε • ContinuousLinearMap.id ℝ (ℝ × ℝ)))))
    have hdP : ∀ i j : Fin 2, HasFDerivAt
        (fun q ↦ (chainPotentialGrad kH n a (matVec2 (F (ε • q)) a) i +
          S ε (ε • q) i) * a j) (dP i j) p₀ := fun i j ↦ by
      have hc := ((coordCLM i).hasFDerivAt.comp p₀ hsum_diff).mul_const (a j)
      refine hc.congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro v
      simp [dP, smul_eq_mul]
    have hddt := hEOM ε dP hdP
    have hsum_vec : (a 0) • ((1 : ℝ), (0 : ℝ)) + (a 1) • ((0 : ℝ), (1 : ℝ)) =
        (a 0, a 1) := by ext <;> simp
    have hdiv_i : ∀ i : Fin 2, dP i 0 (1, 0) + dP i 1 (0, 1) =
        ε * (H₀ (Db (a 0, a 1)) i + DS ε (a 0, a 1) i) := fun i ↦ by
      let L : ℝ × ℝ →L[ℝ] ℝ := (coordCLM i).comp
        (((H₀.toContinuousLinearMap.comp Db).comp (ε • ContinuousLinearMap.id ℝ (ℝ × ℝ))) +
          ((DS ε).comp (ε • ContinuousLinearMap.id ℝ (ℝ × ℝ))))
      change a 0 * L (1, 0) + a 1 * L (0, 1) = _
      rw [← smul_eq_mul, ← smul_eq_mul, ← L.map_smul, ← L.map_smul, ← L.map_add, hsum_vec]
      simp [L, coordCLM, H₀, Db]
      ring
    rw [hddt]
    fin_cases k
    · change (vec2 (dP 0 0 (1, 0) + dP 0 1 (0, 1))
        (dP 1 0 (1, 0) + dP 1 1 (0, 1))) 0 -
        ε * (H₀ (Db (a 0, a 1))) 0 = ε * (DS ε (a 0, a 1)) 0
      rw [vec2_zero, hdiv_i 0]; ring
    · change (vec2 (dP 0 0 (1, 0) + dP 0 1 (0, 1))
        (dP 1 0 (1, 0) + dP 1 1 (0, 1))) 1 -
        ε * (H₀ (Db (a 0, a 1))) 1 = ε * (DS ε (a 0, a 1)) 1
      rw [vec2_one, hdiv_i 1]; ring
  rw [hdiff_id]
  have hid : (fun ε : ℝ ↦ ε) =O[𝓝 0] (fun ε : ℝ ↦ ε) := isBigO_refl _ _
  have hprod := hid.smul_isLittleO hS_order
  refine hprod.congr_right fun ε ↦ ?_
  ring

end Papers.arxiv_2610_31738
