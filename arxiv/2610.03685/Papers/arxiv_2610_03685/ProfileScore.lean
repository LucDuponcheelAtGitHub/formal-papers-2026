module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvio C. Patricio, "Boundary inference for
   the Makeham term in mortality models", arXiv:2610.03685 (v2),
   https://arxiv.org/abs/2610.03685v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_03685.MainTheorem

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Profile Score, Observed Profile Information, and Envelope Theorems

Concrete score functions `kappaScore`, `thetaScore`, `profileScore`, observed Hessian information
matrix `obsInfoMatrix`, Schur-complement observed profile information `obsProfileInfo`, studentized
profile score `profileZScore`, profile log-likelihood `profileLogLik`, exact negative Hessian
identity, and first- and second-order profile envelope theorems (`U_n = ℓ_p'(0)`,
`J_n = -ℓ_p''(0)`).

## Source correspondence

* Section 2.1 and Appendix B.4
  in `main.tex` (`arXiv:2610.03685v2`).

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2610_03685

private abbrev Ep (p : ℕ) := EuclideanSpace ℝ (Fin p)
private abbrev E1 (p : ℕ) := EuclideanSpace ℝ (Fin (p + 1))
private abbrev toCLM {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) : Ep k →L[ℝ] Ep k :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) A

/-! ### 1. Concrete Scores, Observed Information, and Profile Functions -/

section ConcreteDefinitions

variable {m p : ℕ}

/-- Scalar score for the Makeham parameter `κ` evaluated at `(κ, θ)`. -/
def kappaScore (M : MakehamModel m p) (n : ℕ) (d : Fin m → ℕ) (κ : ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∑ i : Fin m, ((d i : ℝ) / totalHazard M κ θ i - (n : ℝ) * M.eBar i)

theorem kappaScore_def (M : MakehamModel m p) (n : ℕ) (d : Fin m → ℕ) (κ : ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) : kappaScore M n d κ θ =
    ∑ i : Fin m, ((d i : ℝ) / totalHazard M κ θ i - (n : ℝ) * M.eBar i) := by dsimp [kappaScore]

/-- Nuisance score vector `∇_θ ℓ_n(κ, θ) ∈ ℝ^p` evaluated at `(κ, θ)`. -/
def thetaScore (M : MakehamModel m p) (n : ℕ) (d : Fin m → ℕ) (κ : ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  ∑ i : Fin m, ((d i : ℝ) / totalHazard M κ θ i - (n : ℝ) * M.eBar i) • gradient (M.h i) θ

theorem thetaScore_def (M : MakehamModel m p) (n : ℕ) (d : Fin m → ℕ) (κ : ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) : thetaScore M n d κ θ = ∑ i : Fin m,
      ((d i : ℝ) / totalHazard M κ θ i - (n : ℝ) * M.eBar i) • gradient (M.h i) θ := by
  dsimp [thetaScore]

/-- Profile score `U_n(θ) = ∂_κ ℓ_n(0, θ)` evaluated at a nuisance parameter `θ`. -/
def profileScore (M : MakehamModel m p) (n : ℕ) (d : Fin m → ℕ)
    (θ : EuclideanSpace ℝ (Fin p)) : ℝ := kappaScore M n d 0 θ

theorem profileScore_def (M : MakehamModel m p) (n : ℕ) (d : Fin m → ℕ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    profileScore M n d θ = kappaScore M n d 0 θ := by dsimp [profileScore]

/-- Hessian matrix `∇_θ^2 h_i(θ)` of the age-specific baseline hazard `h_i` at `θ`. -/
def hessH (M : MakehamModel m p) (i : Fin m) (θ : EuclideanSpace ℝ (Fin p)) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun j k ↦ fderiv ℝ (fun φ ↦ gradient (M.h i) φ j) θ (EuclideanSpace.single k 1)

theorem hessH_def (M : MakehamModel m p) (i : Fin m) (θ : EuclideanSpace ℝ (Fin p)) :
    hessH M i θ = Matrix.of fun j k ↦
      fderiv ℝ (fun φ ↦ gradient (M.h i) φ j) θ (EuclideanSpace.single k 1) := by dsimp [hessH]

@[simp] theorem hessH_apply (M : MakehamModel m p) (i : Fin m) (θ : EuclideanSpace ℝ (Fin p))
    (j k : Fin p) : hessH M i θ j k =
    fderiv ℝ (fun φ ↦ gradient (M.h i) φ j) θ (EuclideanSpace.single k 1) := by
  rw [hessH_def]; rfl

/-- Observed `(κ, κ)` information entry `v_{κκ,n}(θ) = ∑_i D_i / h_i(θ)^2`. -/
def obsInfoKappaKappa (M : MakehamModel m p) (_n : ℕ) (d : Fin m → ℕ)
    (θ : EuclideanSpace ℝ (Fin p)) : ℝ := ∑ i : Fin m, (d i : ℝ) / (M.h i θ) ^ 2

theorem obsInfoKappaKappa_def (M : MakehamModel m p) (_n : ℕ) (d : Fin m → ℕ)
    (θ : EuclideanSpace ℝ (Fin p)) : obsInfoKappaKappa M _n d θ =
    ∑ i : Fin m, (d i : ℝ) / (M.h i θ) ^ 2 := by dsimp [obsInfoKappaKappa]

/-- Observed cross-information vector `v_{θκ,n}(θ) = ∑_i (D_i / h_i(θ)^2) ∇ h_i(θ)`. -/
def obsInfoThetaKappa (M : MakehamModel m p) (_n : ℕ) (d : Fin m → ℕ)
    (θ : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  ∑ i : Fin m, ((d i : ℝ) / (M.h i θ) ^ 2) • gradient (M.h i) θ

theorem obsInfoThetaKappa_def (M : MakehamModel m p) (_n : ℕ) (d : Fin m → ℕ)
    (θ : EuclideanSpace ℝ (Fin p)) : obsInfoThetaKappa M _n d θ = ∑ i : Fin m,
      ((d i : ℝ) / (M.h i θ) ^ 2) • gradient (M.h i) θ := by dsimp [obsInfoThetaKappa]

/-- Observed nuisance information matrix `V_{θθ,n}(θ) = -∇_{θθ}^2 ℓ_n(0, θ)`. -/
def obsInfoThetaTheta (M : MakehamModel m p) (n : ℕ) (d : Fin m → ℕ)
    (θ : EuclideanSpace ℝ (Fin p)) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun j k ↦ ∑ i : Fin m, ((d i : ℝ) / (M.h i θ) ^ 2 * gradient (M.h i) θ j *
    gradient (M.h i) θ k - ((d i : ℝ) / M.h i θ - (n : ℝ) * M.eBar i) * hessH M i θ j k)

theorem obsInfoThetaTheta_def (M : MakehamModel m p) (n : ℕ) (d : Fin m → ℕ)
    (θ : EuclideanSpace ℝ (Fin p)) : obsInfoThetaTheta M n d θ = Matrix.of fun j k ↦
      ∑ i : Fin m, ((d i : ℝ) / (M.h i θ) ^ 2 * gradient (M.h i) θ j * gradient (M.h i) θ k -
        ((d i : ℝ) / M.h i θ - (n : ℝ) * M.eBar i) * hessH M i θ j k) := by
  dsimp [obsInfoThetaTheta]

@[simp] theorem obsInfoThetaTheta_apply (M : MakehamModel m p) (n : ℕ) (d : Fin m → ℕ)
    (θ : EuclideanSpace ℝ (Fin p)) (j k : Fin p) : obsInfoThetaTheta M n d θ j k = ∑ i : Fin m,
      ((d i : ℝ) / (M.h i θ) ^ 2 * gradient (M.h i) θ j * gradient (M.h i) θ k -
        ((d i : ℝ) / M.h i θ - (n : ℝ) * M.eBar i) * hessH M i θ j k) := by
  rw [obsInfoThetaTheta_def]; rfl

/-- Observed Fisher information matrix `V_n(θ) = -∇^2 ℓ_n(0, θ)` partitioned by `(κ, θ)`. -/
def obsInfoMatrix (M : MakehamModel m p) (n : ℕ) (d : Fin m → ℕ)
    (θ : EuclideanSpace ℝ (Fin p)) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  Matrix.of fun a b ↦ Fin.cases
    (Fin.cases (obsInfoKappaKappa M n d θ) (fun k ↦ obsInfoThetaKappa M n d θ k) b)
    (fun j ↦ Fin.cases (obsInfoThetaKappa M n d θ j) (obsInfoThetaTheta M n d θ j) b) a

theorem obsInfoMatrix_def (M : MakehamModel m p) (n : ℕ) (d : Fin m → ℕ)
    (θ : EuclideanSpace ℝ (Fin p)) : obsInfoMatrix M n d θ = Matrix.of fun a b ↦ Fin.cases
      (Fin.cases (obsInfoKappaKappa M n d θ) (fun k ↦ obsInfoThetaKappa M n d θ k) b)
      (fun j ↦ Fin.cases (obsInfoThetaKappa M n d θ j) (obsInfoThetaTheta M n d θ j) b) a := by
  dsimp [obsInfoMatrix]

@[simp] theorem obsInfoMatrix_zero_zero (M : MakehamModel m p) (n : ℕ) (d : Fin m → ℕ)
    (θ : EuclideanSpace ℝ (Fin p)) : obsInfoMatrix M n d θ 0 0 = obsInfoKappaKappa M n d θ := by
  rw [obsInfoMatrix_def]; rfl

@[simp] theorem obsInfoMatrix_succ_zero (M : MakehamModel m p) (n : ℕ) (d : Fin m → ℕ)
    (θ : EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    obsInfoMatrix M n d θ j.succ 0 = obsInfoThetaKappa M n d θ j := by rw [obsInfoMatrix_def]; rfl

@[simp] theorem obsInfoMatrix_zero_succ (M : MakehamModel m p) (n : ℕ) (d : Fin m → ℕ)
    (θ : EuclideanSpace ℝ (Fin p)) (k : Fin p) :
    obsInfoMatrix M n d θ 0 k.succ = obsInfoThetaKappa M n d θ k := by rw [obsInfoMatrix_def]; rfl

@[simp] theorem obsInfoMatrix_succ_succ (M : MakehamModel m p) (n : ℕ) (d : Fin m → ℕ)
    (θ : EuclideanSpace ℝ (Fin p)) (j k : Fin p) :
    obsInfoMatrix M n d θ j.succ k.succ = obsInfoThetaTheta M n d θ j k := by
  rw [obsInfoMatrix_def]; rfl

/-- Observed profile information `J_n(θ) = v_{κκ,n}(θ) - v_{θκ,n}(θ)^⊤ V_{θθ,n}(θ)^{-1}
v_{θκ,n}(θ)`. -/
def obsProfileInfo (M : MakehamModel m p) (n : ℕ) (d : Fin m → ℕ)
    (θ : EuclideanSpace ℝ (Fin p)) : ℝ := obsInfoKappaKappa M n d θ - ⟪obsInfoThetaKappa M n d θ,
  Matrix.toEuclideanCLM (𝕜 := ℝ) (obsInfoThetaTheta M n d θ)⁻¹ (obsInfoThetaKappa M n d θ)⟫

theorem obsProfileInfo_def (M : MakehamModel m p) (n : ℕ) (d : Fin m → ℕ)
    (θ : EuclideanSpace ℝ (Fin p)) : obsProfileInfo M n d θ = obsInfoKappaKappa M n d θ -
      ⟪obsInfoThetaKappa M n d θ, Matrix.toEuclideanCLM (𝕜 := ℝ) (obsInfoThetaTheta M n d θ)⁻¹
        (obsInfoThetaKappa M n d θ)⟫ := by dsimp [obsProfileInfo]

/-- Standardized profile score statistic `Z_n(θ) = U_n(θ) / √J_n(θ)`. -/
def profileZScore (M : MakehamModel m p) (n : ℕ) (d : Fin m → ℕ)
    (θ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  profileScore M n d θ / Real.sqrt (obsProfileInfo M n d θ)

theorem profileZScore_def (M : MakehamModel m p) (n : ℕ) (d : Fin m → ℕ)
    (θ : EuclideanSpace ℝ (Fin p)) : profileZScore M n d θ =
      profileScore M n d θ / Real.sqrt (obsProfileInfo M n d θ) := by dsimp [profileZScore]

/-- Profile log-likelihood `ℓ_p(κ) = sup_{θ ∈ 𝒯} ℓ_n(κ, θ)`. -/
def profileLogLik (M : MakehamModel m p) (n : ℕ) (κ : ℝ) (d : Fin m → ℕ) : ℝ :=
  sSup {y | ∃ θ ∈ M.paramSet, y = logLik M n κ θ d}

theorem profileLogLik_def (M : MakehamModel m p) (n : ℕ) (κ : ℝ) (d : Fin m → ℕ) :
    profileLogLik M n κ d = sSup {y | ∃ θ ∈ M.paramSet, y = logLik M n κ θ d} := by
  dsimp [profileLogLik]

end ConcreteDefinitions

/-! ### 2. Exact Hessian and Envelope Theorems -/

section HessianAndEnvelope

variable {m p : ℕ}

private lemma inner_single_one (v : Ep p) (k : Fin p) :
    ⟪v, EuclideanSpace.single k (1 : ℝ)⟫ = v k := by
  simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]

private lemma fderiv_eq_inner_gradient {f : Ep p → ℝ} {θ : Ep p} (hf : DifferentiableAt ℝ f θ)
    (v : Ep p) : fderiv ℝ f θ v = ⟪gradient f θ, v⟫ := by
  rw [hf.hasGradientAt.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply]

private lemma fderiv_apply_single_eq_gradient {f : Ep p → ℝ} {θ : Ep p}
    (hf : DifferentiableAt ℝ f θ) (k : Fin p) :
    fderiv ℝ f θ (EuclideanSpace.single k (1 : ℝ)) = gradient f θ k := by
  rw [fderiv_eq_inner_gradient hf, inner_single_one]

private lemma contDiffAt_eventually_differentiableAt {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x : E}
    {k : WithTop ℕ∞} (hk : 1 ≤ k) (hc : ContDiffAt ℝ k f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  let ⟨_, hU, hUc⟩ := (hc.of_le hk).contDiffOn le_rfl (by simp)
  let ⟨_, hV_sub, hV_open, hx_V⟩ := mem_nhds_iff.mp hU
  eventually_of_mem (hV_open.mem_nhds hx_V) fun _ hy ↦
    ((hUc.mono hV_sub).contDiffAt (hV_open.mem_nhds hy)).differentiableAt one_ne_zero

private lemma hessH_symm (M : MakehamModel m p) (i : Fin m) {θ : Ep p}
    (hcont : ContDiffAt ℝ 2 (M.h i) θ) (j k : Fin p) : hessH M i θ j k = hessH M i θ k j := by
  have h1 (a : Fin p) : (fun φ ↦ gradient (M.h i) φ a) =ᶠ[𝓝 θ]
      fun φ ↦ fderiv ℝ (M.h i) φ (EuclideanSpace.single a (1 : ℝ)) :=
    (contDiffAt_eventually_differentiableAt (by norm_num) hcont).mono fun _ hφ ↦
      (fderiv_apply_single_eq_gradient hφ a).symm
  have hev_eq (a b : Fin p) : fderiv ℝ (fun φ ↦ fderiv ℝ (M.h i) φ
      (EuclideanSpace.single a (1 : ℝ))) θ (EuclideanSpace.single b (1 : ℝ)) =
      fderiv ℝ (fderiv ℝ (M.h i)) θ (EuclideanSpace.single b (1 : ℝ))
        (EuclideanSpace.single a (1 : ℝ)) := by
    have hclm := (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single a (1 : ℝ) : Ep p)
      ).hasFDerivAt.comp θ
      ((hcont.fderiv_right (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    simpa [Function.comp_def] using
      congrArg (fun L ↦ L (EuclideanSpace.single b (1 : ℝ))) hclm.fderiv
  rw [hessH_apply, hessH_apply, (h1 j).fderiv_eq, (h1 k).fderiv_eq, hev_eq j k, hev_eq k j]
  exact (hcont.isSymmSndFDerivAt (by norm_num)).eq _ _

private lemma contDiffAt_gradient_h (M : MakehamModel m p) (i : Fin m) {k : ℕ} {θ : Ep p}
    (hcont : ContDiffAt ℝ (k + 1) (M.h i) θ) : ContDiffAt ℝ k (gradient (M.h i)) θ :=
  (((InnerProductSpace.toDual ℝ (Ep p)).symm.toContinuousLinearMap.contDiff.contDiffAt).comp θ
    (hcont.fderiv_right (m := (k : WithTop ℕ∞)) (by norm_cast))).congr_of_eventuallyEq
    ((contDiffAt_eventually_differentiableAt le_add_self hcont).mono fun _ hφ ↦
      hφ.hasFDerivAt.hasGradientAt.gradient)

private lemma eventually_totalHazard_pos_and_diff {α : Type*} [TopologicalSpace α]
    (M : MakehamModel m p) {κf : α → ℝ} {θf : α → Ep p} {x : α} (hκ : ContinuousAt κf x)
    (hκ0 : κf x = 0) (hθ : ContinuousAt θf x) (hh_pos : ∀ i : Fin m, 0 < M.h i (θf x))
    (hcont : ∀ i : Fin m, ContDiffAt ℝ 2 (M.h i) (θf x)) :
    ∀ᶠ y in 𝓝 x, (∀ i : Fin m, 0 < totalHazard M (κf y) (θf y) i) ∧
      (∀ i : Fin m, DifferentiableAt ℝ (M.h i) (θf y)) :=
  (eventually_all.mpr fun i ↦ (((show ContinuousAt (fun y ↦ κf y + M.h i (θf y)) x from
      hκ.add ((hcont i).continuousAt.comp hθ)).eventually
      (Ioi_mem_nhds (by simpa [hκ0] using hh_pos i))).and
    (hθ.eventually (contDiffAt_eventually_differentiableAt (by norm_num) (hcont i))))).mono
    fun _ hw ↦ ⟨fun i ↦ by rw [totalHazard_def]; exact (hw i).1, fun i ↦ (hw i).2⟩

private def projZeroCLM (p : ℕ) : E1 p →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin (p + 1) ↦ ℝ) 0
private def tailVecCLM (p : ℕ) : E1 p →L[ℝ] Ep p := LinearMap.toContinuousLinearMap
  { toFun := tailVec, map_add' := fun _ _ ↦ by ext _; simp
    map_smul' := fun _ _ ↦ by ext _; simp }
private def splitCLM (p : ℕ) : E1 p →L[ℝ] ℝ × Ep p := (projZeroCLM p).prod (tailVecCLM p)
private lemma splitCLM_single_zero :
    splitCLM p (EuclideanSpace.single (0 : Fin (p + 1)) (1 : ℝ)) = (1, 0) := by
  ext l <;> simp [splitCLM, projZeroCLM, tailVecCLM, tailVec_apply, Fin.succ_ne_zero]
private lemma splitCLM_single_succ (j : Fin p) :
    splitCLM p (EuclideanSpace.single j.succ (1 : ℝ)) = (0, EuclideanSpace.single j (1 : ℝ)) := by
  ext l <;> simp [splitCLM, projZeroCLM, tailVecCLM, tailVec_apply,
    (Fin.succ_ne_zero j).symm, Fin.succ_inj]

private lemma hasFDerivAt_totalHazard_prod (M : MakehamModel m p) (i : Fin m) {κ₀ : ℝ} {θ₀ : Ep p}
    (hdiff : DifferentiableAt ℝ (M.h i) θ₀) :
    HasFDerivAt (fun q : ℝ × Ep p ↦ totalHazard M q.1 q.2 i) (ContinuousLinearMap.fst ℝ ℝ (Ep p) +
      (fderiv ℝ (M.h i) θ₀).comp (ContinuousLinearMap.snd ℝ ℝ (Ep p))) (κ₀, θ₀) := by
  rw [show (fun q : ℝ × Ep p ↦ totalHazard M q.1 q.2 i) = fun q ↦ q.1 + M.h i q.2 from
    funext fun _ ↦ totalHazard_def M _ _ i]
  exact (hasFDerivAt_fst (E := ℝ) (F := Ep p)).fun_add (hdiff.hasFDerivAt.comp _ hasFDerivAt_snd)

private lemma hasFDerivAt_invHazard_coef (M : MakehamModel m p) (n : ℕ) (d : Fin m → ℕ)
    (i : Fin m) {θ₀ : Ep p} (hh_pos : 0 < M.h i θ₀) (hdiff : DifferentiableAt ℝ (M.h i) θ₀) :
    HasFDerivAt (fun q : ℝ × Ep p ↦ (d i : ℝ) / totalHazard M q.1 q.2 i - (n : ℝ) * M.eBar i)
      ((-(d i : ℝ) / (M.h i θ₀) ^ 2) • (ContinuousLinearMap.fst ℝ ℝ (Ep p) +
        (fderiv ℝ (M.h i) θ₀).comp (ContinuousLinearMap.snd ℝ ℝ (Ep p)))) ((0 : ℝ), θ₀) :=
  ((((hasDerivAt_inv (by rw [totalHazard_zero]; exact hh_pos.ne')).comp_hasFDerivAt ((0 : ℝ), θ₀)
    (hasFDerivAt_totalHazard_prod M i hdiff)).const_mul (d i : ℝ)).sub_const ((n : ℝ) * M.eBar i)
    |>.congr_fderiv (DFunLike.ext _ _ fun _ ↦ by rw [totalHazard_zero]; simp [smul_eq_mul]; ring)
    |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by dsimp; rw [div_eq_mul_inv]))

private lemma hasFDerivAt_kappaScore (M : MakehamModel m p) (n : ℕ) (d : Fin m → ℕ)
    {θ₀ : Ep p} (hh_pos : ∀ i : Fin m, 0 < M.h i θ₀)
    (hdiff : ∀ i : Fin m, DifferentiableAt ℝ (M.h i) θ₀) :
    HasFDerivAt (fun q : ℝ × Ep p ↦ kappaScore M n d q.1 q.2)
      (-(obsInfoKappaKappa M n d θ₀) • ContinuousLinearMap.fst ℝ ℝ (Ep p) -
        (InnerProductSpace.toDual ℝ (Ep p) (obsInfoThetaKappa M n d θ₀)).comp
          (ContinuousLinearMap.snd ℝ ℝ (Ep p))) ((0 : ℝ), θ₀) := by
  refine ((HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hasFDerivAt_invHazard_coef M n d i
    (hh_pos i) (hdiff i)).congr_of_eventuallyEq (Eventually.of_forall fun q ↦
      kappaScore_def M n d q.1 q.2)).congr_fderiv (DFunLike.ext _ _ fun _ ↦ ?_)
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, sub_apply,
    add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', InnerProductSpace.toDual_apply_apply, smul_eq_mul,
    obsInfoKappaKappa_def, obsInfoThetaKappa_def, sum_inner, real_inner_smul_left]
  simp_rw [fderiv_eq_inner_gradient (hdiff _)]
  simp only [neg_div, neg_mul, mul_add, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    Finset.sum_mul]; ring

private lemma hasFDerivAt_thetaScore (M : MakehamModel m p) (n : ℕ) (d : Fin m → ℕ)
    {θ₀ : Ep p} (hh_pos : ∀ i : Fin m, 0 < M.h i θ₀)
    (hcont : ∀ i : Fin m, ContDiffAt ℝ 2 (M.h i) θ₀) :
    HasFDerivAt (fun q : ℝ × Ep p ↦ thetaScore M n d q.1 q.2)
      (-((ContinuousLinearMap.fst ℝ ℝ (Ep p)).smulRight (obsInfoThetaKappa M n d θ₀) +
        (toCLM (obsInfoThetaTheta M n d θ₀)).comp (ContinuousLinearMap.snd ℝ ℝ (Ep p))))
      ((0 : ℝ), θ₀) := by
  have hdiff₀ (i : Fin m) := (hcont i).differentiableAt two_ne_zero
  have hg₀ (i : Fin m) : HasFDerivAt (gradient (M.h i)) (fderiv ℝ (gradient (M.h i)) θ₀) θ₀ :=
    ((contDiffAt_gradient_h M i (hcont i)).differentiableAt one_ne_zero).hasFDerivAt
  have hsum := (HasFDerivAt.fun_sum (u := Finset.univ) fun i (_ : i ∈ Finset.univ) ↦ by
    have hs := (hasFDerivAt_invHazard_coef M n d i (hh_pos i) (hdiff₀ i)).fun_smul
      ((hg₀ i).comp ((0 : ℝ), θ₀) hasFDerivAt_snd)
    rw [totalHazard_zero] at hs; exact hs).congr_of_eventuallyEq
    (Eventually.of_forall fun q : ℝ × Ep p ↦ thetaScore_def M n d q.1 q.2)
  refine hsum.congr_fderiv (DFunLike.ext _ _ fun dq ↦ ?_); ext j
  simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, neg_apply,
    PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, obsInfoThetaKappa_def,
    obsInfoThetaTheta_apply, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, WithLp.ofLp_sum]
  have hlin (i : Fin m) : fderiv ℝ (M.h i) θ₀ dq.2 =
      ∑ k : Fin p, gradient (M.h i) θ₀ k * dq.2 k := by
    rw [fderiv_eq_inner_gradient (hdiff₀ i), PiLp.inner_apply]; simp [mul_comm]
  have hfgrad (i : Fin m) : fderiv ℝ (gradient (M.h i)) θ₀ dq.2 j =
      ∑ k : Fin p, hessH M i θ₀ j k * dq.2 k := by
    let pj : Ep p →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin p ↦ ℝ) j
    have hdq : dq.2 = ∑ k : Fin p, dq.2 k • EuclideanSpace.single k (1 : ℝ) := by
      ext _; simp [WithLp.ofLp_sum, Finset.sum_apply, Pi.single_apply]
    change (pj.comp (fderiv ℝ (gradient (M.h i)) θ₀)) dq.2 = _
    rw [← (pj.hasFDerivAt.comp θ₀ (hg₀ i)).fderiv, show (⇑pj ∘ gradient (M.h i)) =
      fun φ ↦ gradient (M.h i) φ j from rfl]
    conv_lhs => rw [hdq, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul, hessH_apply, mul_comm]
  simp_rw [hlin, hfgrad, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), neg_add, ← Finset.sum_neg_distrib,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [← Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul, mul_add, add_mul]
  rw [add_left_comm, ← Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)

private lemma logLik_fderiv_single (M : MakehamModel m p) (n : ℕ) (d : Fin m → ℕ) {w : E1 p}
    (hμ : ∀ i : Fin m, 0 < totalHazard M (w 0) (tailVec w) i)
    (hdiff : ∀ i : Fin m, DifferentiableAt ℝ (M.h i) (tailVec w)) (b : Fin (p + 1)) :
    fderiv ℝ (fun w' : E1 p ↦ logLik M n (w' 0) (tailVec w') d) w
      (EuclideanSpace.single b (1 : ℝ)) = Fin.cases (kappaScore M n d (w 0) (tailVec w))
        (fun k ↦ thetaScore M n d (w 0) (tailVec w) k) b := by
  have hsum : HasFDerivAt (fun w' ↦ logLik M n (w' 0) (tailVec w') d)
      (∑ i : Fin m, ((d i : ℝ) / totalHazard M (w 0) (tailVec w) i - (n : ℝ) * M.eBar i) •
        (projZeroCLM p + (fderiv ℝ (M.h i) (tailVec w)).comp (tailVecCLM p))) w := by
    rw [show (fun w' ↦ logLik M n (w' 0) (tailVec w') d) = fun w' ↦ ∑ i : Fin m, ((d i : ℝ) *
        Real.log (totalHazard M (w' 0) (tailVec w') i) - (n : ℝ) * M.eBar i *
        totalHazard M (w' 0) (tailVec w') i) from funext fun _ ↦ logLik_def M n _ _ d]
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have hμ_f : HasFDerivAt (fun w' ↦ totalHazard M (w' 0) (tailVec w') i)
        (projZeroCLM p + (fderiv ℝ (M.h i) (tailVec w)).comp (tailVecCLM p)) w := by
      rw [show (fun w' ↦ totalHazard M (w' 0) (tailVec w') i) = fun w' ↦ w' 0 + M.h i (tailVec w')
        from funext fun _ ↦ totalHazard_def M _ _ i]
      exact (projZeroCLM p).hasFDerivAt.fun_add
        ((hdiff i).hasFDerivAt.comp w (tailVecCLM p).hasFDerivAt)
    exact (((Real.hasDerivAt_log (hμ i).ne').comp_hasFDerivAt w hμ_f).const_mul (d i : ℝ)
      |>.fun_sub (hμ_f.const_mul ((n : ℝ) * M.eBar i))).congr_fderiv
      (DFunLike.ext _ _ fun _ ↦ by simp [add_apply]; ring)
  rw [hsum.fderiv]; simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply, smul_eq_mul]
  refine Fin.cases ?_ (fun k ↦ ?_) b
  · have ht0 : tailVec (EuclideanSpace.single (0 : Fin (p + 1)) (1 : ℝ)) = 0 := by
      ext _; simp [tailVec_apply, Fin.succ_ne_zero]
    simp [projZeroCLM, tailVecCLM, ht0, kappaScore_def, Finset.sum_sub_distrib]
  · simp only [projZeroCLM, tailVecCLM, PiLp.proj_apply, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, PiLp.single_apply, (Fin.succ_ne_zero k).symm, ↓reduceIte,
      zero_add, Fin.cases_succ, thetaScore_def, WithLp.ofLp_sum, Finset.sum_apply,
      PiLp.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [show tailVec (EuclideanSpace.single k.succ (1 : ℝ)) = EuclideanSpace.single k 1 from by
        ext _; simp [tailVec_apply, Fin.succ_inj], fderiv_apply_single_eq_gradient (hdiff i) k]

/-- **Exact negative Hessian identity**: at any `(0, θ)` where `h_i(θ) > 0` and each `h_i` is
`C^2` near `θ`, `obsInfoMatrix M n d θ a b` is the exact `(a, b)` entry of `-∇^2 ℓ_n(0, θ)`. -/
theorem obsInfoMatrix_eq_neg_hessian_logLik (M : MakehamModel m p) (n : ℕ) (d : Fin m → ℕ)
    {θ : EuclideanSpace ℝ (Fin p)} (hh_pos : ∀ i : Fin m, 0 < M.h i θ)
    (hcont : ∀ i : Fin m, ContDiffAt ℝ 2 (M.h i) θ) (a b : Fin (p + 1)) :
    obsInfoMatrix M n d θ a b =
      - fderiv ℝ (fun w : EuclideanSpace ℝ (Fin (p + 1)) ↦
          fderiv ℝ (fun w' : EuclideanSpace ℝ (Fin (p + 1)) ↦
            logLik M n (w' 0) (tailVec w') d) w (EuclideanSpace.single b (1 : ℝ)))
        (consVec 0 θ) (EuclideanSpace.single a (1 : ℝ)) := by
  let w₀ := consVec 0 θ
  have hsplit₀ : splitCLM p w₀ = (0, θ) := Prod.ext (consVec_zero 0 θ) (tailVec_consVec 0 θ)
  have hev_eq : (fun w : E1 p ↦ fderiv ℝ (fun w' ↦
        logLik M n (w' 0) (tailVec w') d) w (EuclideanSpace.single b (1 : ℝ))) =ᶠ[𝓝 w₀]
      fun w ↦ Fin.cases (kappaScore M n d (w 0) (tailVec w))
        (fun k ↦ thetaScore M n d (w 0) (tailVec w) k) b :=
    (eventually_totalHazard_pos_and_diff M (projZeroCLM p).continuous.continuousAt
      (consVec_zero 0 θ) (tailVecCLM p).continuous.continuousAt
      (by simpa [tailVecCLM, tailVec_consVec] using hh_pos)
      (by simpa [tailVecCLM, tailVec_consVec] using hcont)).mono fun _ ⟨hμ, hdiff⟩ ↦
      logLik_fderiv_single M n d hμ hdiff b
  rw [hev_eq.fderiv_eq]; have hdiff₀ (i : Fin m) := (hcont i).differentiableAt two_ne_zero
  have hsp : HasFDerivAt (splitCLM p) (splitCLM p) w₀ := (splitCLM p).hasFDerivAt
  refine Fin.cases ?_ (fun k ↦ ?_) b
  · have hfk := hasFDerivAt_kappaScore M n d hh_pos hdiff₀; rw [← hsplit₀] at hfk
    have hfk_w : HasFDerivAt (fun w : E1 p ↦ kappaScore M n d (w 0) (tailVec w)) _ w₀ :=
      (hfk.comp w₀ hsp).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    simp only [Fin.cases_zero]; rw [hfk_w.fderiv]
    refine Fin.cases ?_ (fun j ↦ ?_) a <;>
      simp [splitCLM_single_zero, splitCLM_single_succ, inner_single_one]
  · let pk : Ep p →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin p ↦ ℝ) k
    have hft := (pk.hasFDerivAt (x := thetaScore M n d 0 θ)).comp (0, θ)
      (hasFDerivAt_thetaScore M n d hh_pos hcont); rw [← hsplit₀] at hft
    have hft_w : HasFDerivAt (fun w : E1 p ↦ thetaScore M n d (w 0) (tailVec w) k) _ w₀ :=
      (hft.comp w₀ hsp).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    simp only [Fin.cases_succ]; rw [hft_w.fderiv]
    refine Fin.cases ?_ (fun j ↦ ?_) a
    · simp [pk, splitCLM_single_zero]
    · simp only [pk, obsInfoMatrix_succ_succ, ContinuousLinearMap.coe_comp, Function.comp_apply,
        PiLp.proj_apply, neg_apply, add_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', splitCLM_single_succ,
        zero_smul, zero_add, PiLp.neg_apply, neg_neg, Matrix.toEuclideanCLM_apply,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      rw [show ∑ x : Fin p, obsInfoThetaTheta M n d θ k x * (EuclideanSpace.single j (1 : ℝ)) x =
        obsInfoThetaTheta M n d θ k j by simp [PiLp.single_apply],
        obsInfoThetaTheta_apply, obsInfoThetaTheta_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hessH_symm M i (hcont i) j k]; ring

private lemma hasDerivAt_logLik_curve (M : MakehamModel m p) (n : ℕ) (d : Fin m → ℕ)
    {θ_curve : ℝ → Ep p} {θ' : Ep p} {κ : ℝ} (hθ : HasDerivAt θ_curve θ' κ)
    (hμ : ∀ i : Fin m, 0 < totalHazard M κ (θ_curve κ) i)
    (hdiff : ∀ i : Fin m, DifferentiableAt ℝ (M.h i) (θ_curve κ)) :
    HasDerivAt (fun s : ℝ ↦ logLik M n s (θ_curve s) d)
      (kappaScore M n d κ (θ_curve κ) + ⟪thetaScore M n d κ (θ_curve κ), θ'⟫) κ := by
  have hi (i : Fin m) :=
    let hμ_d : HasDerivAt (fun s : ℝ ↦ totalHazard M s (θ_curve s) i)
        (1 + ⟪gradient (M.h i) (θ_curve κ), θ'⟫) κ := by
      rw [show (fun s ↦ totalHazard M s (θ_curve s) i) = fun s ↦ s + M.h i (θ_curve s) from
        funext fun s ↦ totalHazard_def M s (θ_curve s) i]
      exact (hasDerivAt_id' κ).fun_add ((hdiff i).hasGradientAt.hasFDerivAt.comp_hasDerivAt κ hθ)
    ((Real.hasDerivAt_log (hμ i).ne').comp κ hμ_d).const_mul (d i : ℝ) |>.fun_sub
      (hμ_d.const_mul ((n : ℝ) * M.eBar i))
  refine ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hi i).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ logLik_def M n s (θ_curve s) d)).congr_deriv ?_
  simp only [kappaScore_def, thetaScore_def, sum_inner, real_inner_smul_left,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [div_eq_mul_inv]; ring

/-- **First-order profile envelope theorem (`U = ℓ_p'(0)`)**: along any differentiable curve
`θ_curve` satisfying `thetaScore M n d 0 (θ_curve 0) = 0`, the derivative of
`κ ↦ ℓ_n(κ, θ_curve κ)` at `κ = 0` equals `profileScore M n d (θ_curve 0)`. -/
theorem hasDerivAt_profile_eq_profileScore (M : MakehamModel m p) (n : ℕ) (d : Fin m → ℕ)
    {θ_curve : ℝ → EuclideanSpace ℝ (Fin p)} {θ' : EuclideanSpace ℝ (Fin p)}
    (hθ : HasDerivAt θ_curve θ' 0) (hh_pos : ∀ i : Fin m, 0 < M.h i (θ_curve 0))
    (hdiff : ∀ i : Fin m, DifferentiableAt ℝ (M.h i) (θ_curve 0))
    (hscore : thetaScore M n d 0 (θ_curve 0) = 0) :
    HasDerivAt (fun κ : ℝ ↦ logLik M n κ (θ_curve κ) d) (profileScore M n d (θ_curve 0)) 0 := by
  simpa only [hscore, inner_zero_left, add_zero, profileScore_def] using
    hasDerivAt_logLik_curve M n d hθ (fun i ↦ by rw [totalHazard_zero]; exact hh_pos i) hdiff

/-- **Second-order profile envelope theorem (`J = -ℓ_p''(0)`)**: along a curve `θ_curve`
satisfying `thetaScore M n d κ (θ_curve κ) = 0` near `0` with `HasDerivAt θ_curve θ' 0`, the
derivative of `κ ↦ deriv (fun s ↦ ℓ_n(s, θ_curve s)) κ` at `κ = 0` equals
`-obsProfileInfo M n d (θ_curve 0)`. -/
theorem hasDerivAt_profile_firstDeriv_eq_neg_obsProfileInfo (M : MakehamModel m p) (n : ℕ)
    (d : Fin m → ℕ) {θ_curve : ℝ → EuclideanSpace ℝ (Fin p)} {θ' : EuclideanSpace ℝ (Fin p)}
    (hθ : HasDerivAt θ_curve θ' 0) (hscore : ∀ᶠ κ in 𝓝 0, thetaScore M n d κ (θ_curve κ) = 0)
    (hh_pos : ∀ i : Fin m, 0 < M.h i (θ_curve 0))
    (hcont : ∀ i : Fin m, ContDiffAt ℝ 2 (M.h i) (θ_curve 0))
    (hdet : IsUnit (obsInfoThetaTheta M n d (θ_curve 0)).det) :
    HasDerivAt (fun κ : ℝ ↦ deriv (fun s : ℝ ↦ logLik M n s (θ_curve s) d) κ)
      (-obsProfileInfo M n d (θ_curve 0)) 0 := by
  let θ₀ := θ_curve 0; let F : ℝ × Ep p → Ep p := fun q ↦ thetaScore M n d q.1 q.2
  let Φ : ℝ × Ep p → Ep p × ℝ := fun q ↦ (F q, q.1)
  have hF_cd : ContDiffAt ℝ 1 F ((0 : ℝ), θ₀) := by
    rw [show F = fun q ↦ ∑ i : Fin m, ((d i : ℝ) / totalHazard M q.1 q.2 i -
      (n : ℝ) * M.eBar i) • gradient (M.h i) q.2 from funext fun q ↦ thetaScore_def M n d q.1 q.2]
    refine ContDiffAt.sum fun i _ ↦ ?_
    have hμ_cd : ContDiffAt ℝ 1 (fun q : ℝ × Ep p ↦ totalHazard M q.1 q.2 i) ((0 : ℝ), θ₀) := by
      rw [show (fun q : ℝ × Ep p ↦ totalHazard M q.1 q.2 i) = fun q ↦ q.1 + M.h i q.2 from
        funext fun q ↦ totalHazard_def M _ _ i]
      exact (contDiff_fst (E := ℝ) (F := Ep p)).contDiffAt.add
        (((hcont i).of_le (by norm_num)).comp ((0 : ℝ), θ₀) contDiff_snd.contDiffAt)
    have hgrad := (contDiffAt_gradient_h M i (k := 1) (hcont i)).comp ((0 : ℝ), θ₀)
      (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := Ep p)).contDiffAt
    exact (((contDiffAt_const (c := (d i : ℝ))).div hμ_cd (by rw [totalHazard_zero]; exact
      (hh_pos i).ne')).sub (contDiffAt_const (c := (n : ℝ) * M.eBar i))).smul hgrad
  let vθκ := obsInfoThetaKappa M n d θ₀; let Vθθ := obsInfoThetaTheta M n d θ₀
  have hinv_eq {A B : Matrix (Fin p) (Fin p) ℝ} (h : A * B = 1) (v : Ep p) :
      toCLM A (toCLM B v) = v := by
    ext _; simp [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, h]
  have hinv_l := hinv_eq (Matrix.nonsing_inv_mul Vθθ hdet)
  have hinv_r := hinv_eq (Matrix.mul_nonsing_inv Vθθ hdet)
  let dΦ : (ℝ × Ep p) ≃L[ℝ] (Ep p × ℝ) :=
    { toFun := fun dq ↦ (-(dq.1 • vθκ + toCLM Vθθ dq.2), dq.1)
      invFun := fun yk ↦ (yk.2, -toCLM Vθθ⁻¹ (yk.1 + yk.2 • vθκ))
      left_inv := fun ⟨δκ, δθ⟩ ↦ Prod.ext rfl (by dsimp only; rw [show -(δκ • vθκ +
        toCLM Vθθ δθ) + δκ • vθκ = -toCLM Vθθ δθ from by abel, map_neg, neg_neg, hinv_l])
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext (by dsimp only; rw [map_neg, hinv_r]; abel) rfl
      map_add' := fun _ _ ↦ by ext <;> simp [add_smul, map_add]; abel
      map_smul' := fun _ _ ↦ by ext <;> simp [smul_smul, map_smul, smul_add, smul_neg]
      continuous_toFun := by fun_prop, continuous_invFun := by fun_prop }
  have hΦ_cd : ContDiffAt ℝ 1 Φ ((0 : ℝ), θ₀) := hF_cd.prodMk contDiff_fst.contDiffAt
  have hΦ_fd : HasFDerivAt Φ (dΦ : (ℝ × Ep p) →L[ℝ] _) ((0 : ℝ), θ₀) :=
    ((hasFDerivAt_thetaScore M n d hh_pos hcont).prodMk (hasFDerivAt_fst (E := ℝ)
      (F := Ep p))).congr_fderiv (DFunLike.ext _ _ fun _ ↦ Prod.ext
        (by simp [dΦ, vθκ, Vθθ, θ₀]) rfl)
  let g := hΦ_cd.localInverse hΦ_fd one_ne_zero
  have hg_diff : ∀ᶠ y in 𝓝 (0, 0), DifferentiableAt ℝ g y :=
    contDiffAt_eventually_differentiableAt le_rfl (by
      rw [← show Φ ((0 : ℝ), θ₀) = (0, 0) from Prod.ext hscore.self_of_nhds rfl]
      exact hΦ_cd.to_localInverse hΦ_fd one_ne_zero)
  have hcurve_eq : ∀ᶠ κ in 𝓝 0, θ_curve κ = (g (0, κ)).2 := by
    filter_upwards [hscore, (tendsto_id.prodMk_nhds hθ.continuousAt).eventually
      (hΦ_cd.hasStrictFDerivAt hΦ_fd one_ne_zero).eventually_left_inverse] with κ hs hl
    have hΦκ : Φ (κ, θ_curve κ) = (0, κ) := Prod.ext hs rfl
    dsimp only [id_eq] at hl; rw [hΦκ] at hl; exact congrArg Prod.snd hl.symm
  have hcurve_diff : ∀ᶠ κ in 𝓝 0, DifferentiableAt ℝ θ_curve κ := by
    filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id : Tendsto (fun κ : ℝ ↦
        ((0 : Ep p), κ)) (𝓝 0) (𝓝 (0, 0))).eventually hg_diff,
      eventually_eventually_nhds.mpr hcurve_eq] with κ hκ heq
    exact ((hκ.comp κ ((differentiableAt_const _).prodMk differentiableAt_id)).snd
      ).congr_of_eventuallyEq heq
  have hev_deriv : (fun κ : ℝ ↦ deriv (fun s : ℝ ↦ logLik M n s (θ_curve s) d) κ) =ᶠ[𝓝 0]
      fun κ ↦ kappaScore M n d κ (θ_curve κ) := by
    filter_upwards [hcurve_diff, hscore, eventually_totalHazard_pos_and_diff M continuousAt_id rfl
      hθ.continuousAt hh_pos hcont] with κ hd hs hcond
    simpa only [hs, inner_zero_left, add_zero] using
      (hasDerivAt_logLik_curve M n d hd.hasDerivAt hcond.1 hcond.2).deriv
  have hθ'_sol : θ' = -toCLM Vθθ⁻¹ vθκ := by
    have hcomp := (hasFDerivAt_thetaScore M n d hh_pos hcont).comp (0 : ℝ)
      ((hasDerivAt_id' (0 : ℝ)).hasFDerivAt.prodMk hθ.hasFDerivAt)
    have huniq : -(vθκ + toCLM Vθθ θ') = 0 := by
      simpa [vθκ, Vθθ, θ₀] using congrArg (fun L : ℝ →L[ℝ] Ep p ↦ L 1)
        (hcomp.unique ((hasDerivAt_const 0 0).congr_of_eventuallyEq hscore).hasFDerivAt)
    simpa only [hinv_l, map_neg] using
      congrArg (toCLM Vθθ⁻¹) (eq_neg_of_add_eq_zero_right (neg_eq_zero.mp huniq))
  have hk_fd := (hasFDerivAt_kappaScore M n d hh_pos fun i ↦
    (hcont i).differentiableAt two_ne_zero).comp (0 : ℝ)
    ((hasDerivAt_id' (0 : ℝ)).hasFDerivAt.prodMk hθ.hasFDerivAt)
  refine (hk_fd.hasDerivAt.congr_deriv ?_).congr_of_eventuallyEq hev_deriv
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, sub_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul,
    smul_eq_mul, InnerProductSpace.toDual_apply_apply, hθ'_sol, obsProfileInfo_def]
  dsimp only [vθκ, Vθθ, θ₀]; rw [inner_neg_right]; ring

end HessianAndEnvelope

end Papers.arxiv_2610_03685

end
