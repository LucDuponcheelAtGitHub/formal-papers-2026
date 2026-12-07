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

public import Papers.arxiv_2610_03685.MortalityModels
public import Papers.arxiv_2610_03685.QuadraticRate
public import PaperLib.Probability.Cdf.QuantileConvergence

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Main Asymptotic Theorem, Testing Rule, Parametric Specializations, and Non-Vacuity Witness

Profile quadratic maximization, `T - [W_n]_+^2 / j_eff = o_P(1)`, Theorem 2.1
(`T ->_d (1/2) δ_0 + (1/2) χ²_1`), upper-tail quantile/p-value rules, Propositions 2.2--2.3,
and an explicit `AssumptionsA1toA4` witness (`main.tex`, `arXiv:2610.03685v2`).

## Formalization Notes
None.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2610_03685

private abbrev P0 {m p : ℕ} (M : MakehamModel m p) (n : ℕ) := poissonExperiment M n 0 M.theta0

/-! ### 1. Profile Quadratic Maximizer and Local Profile Gain -/

section MainAsymptotics

variable {m p : ℕ}

private abbrev TightAbs (M : MakehamModel m p) (u : ℕ → (Fin m → ℕ) → ℝ) : Prop :=
  ∀ δ, 0 < δ → ∃ K, 0 < K ∧ ∀ᶠ n in atTop, (P0 M n).real {d | K ≤ |u n d|} < δ

private abbrev TightNorm (M : MakehamModel m p) {α : Type*} [Norm α]
    (X : ℕ → (Fin m → ℕ) → α) : Prop :=
  ∀ δ, 0 < δ → ∃ K, 0 < K ∧ ∀ᶠ n in atTop, (P0 M n).real {d | K ≤ ‖X n d‖} < δ

private lemma tendsto_union_two {M : MakehamModel m p} {A B E : ℕ → Set (Fin m → ℕ)}
    (hA : Tendsto (fun n ↦ (P0 M n).real (A n)) atTop (𝓝 0))
    (hB : Tendsto (fun n ↦ (P0 M n).real (B n)) atTop (𝓝 0))
    (hsub : ∀ᶠ n in atTop, E n ⊆ A n ∪ B n) :
    Tendsto (fun n ↦ (P0 M n).real (E n)) atTop (𝓝 0) :=
  squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) (hsub.mono fun _ hn ↦
    (measureReal_mono hn).trans (measureReal_union_le _ _)) (by simpa using hA.add hB)

private lemma tendsto_union_three {M : MakehamModel m p} {A B C E : ℕ → Set (Fin m → ℕ)}
    (hA : Tendsto (fun n ↦ (P0 M n).real (A n)) atTop (𝓝 0))
    (hB : Tendsto (fun n ↦ (P0 M n).real (B n)) atTop (𝓝 0))
    (hC : Tendsto (fun n ↦ (P0 M n).real (C n)) atTop (𝓝 0))
    (hsub : ∀ᶠ n in atTop, E n ⊆ A n ∪ B n ∪ C n) :
    Tendsto (fun n ↦ (P0 M n).real (E n)) atTop (𝓝 0) :=
  tendsto_union_two (tendsto_union_two hA hB (Eventually.of_forall fun _ ↦ Subset.rfl)) hC hsub

private lemma infoThetaTheta_mul_inv {M : MakehamModel m p} (hIθ : (infoThetaTheta M).PosDef)
    (v : EuclideanSpace ℝ (Fin p)) : Matrix.toEuclideanCLM (𝕜 := ℝ) (infoThetaTheta M)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (infoThetaTheta M)⁻¹ v) = v := by
  ext j; simp [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hIθ.det_pos.ne')]

private lemma infoThetaTheta_inner_symm (M : MakehamModel m p) (a b : EuclideanSpace ℝ (Fin p)) :
    ⟪a, Matrix.toEuclideanCLM (𝕜 := ℝ) (infoThetaTheta M) b⟫ =
      ⟪b, Matrix.toEuclideanCLM (𝕜 := ℝ) (infoThetaTheta M) a⟫ := by
  simp only [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show infoThetaTheta M k j = infoThetaTheta M j k from
    congrFun (congrFun (infoThetaTheta_isSymm M).eq j) k]; ring

private lemma norm_tailVec_le (v : EuclideanSpace ℝ (Fin (p + 1))) : ‖tailVec v‖ ≤ ‖v‖ := by
  refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg v)).2
  rw [EuclideanSpace.norm_sq_eq (tailVec v), EuclideanSpace.norm_sq_eq v, Fin.sum_univ_succ]
  simp only [Real.norm_eq_abs, sq_abs, tailVec_apply]; linarith [sq_nonneg (v 0)]

private lemma norm_consVec_le (u : ℝ) (t : EuclideanSpace ℝ (Fin p)) :
    ‖consVec u t‖ ≤ |u| + ‖t‖ := by
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [EuclideanSpace.norm_sq_eq (consVec u t), Fin.sum_univ_succ, add_pow_two,
    EuclideanSpace.norm_sq_eq t]; simp only [Real.norm_eq_abs, sq_abs, consVec_zero, consVec_succ]
  linarith [mul_nonneg (abs_nonneg u) (norm_nonneg t)]

private lemma tight_const (M : MakehamModel m p) (c : ℝ) : TightAbs M (fun _ _ ↦ c) :=
  fun _ _ ↦ ⟨|c| + 1, by positivity, Eventually.of_forall fun _ ↦ by
    rwa [show {d : Fin m → ℕ | |c| + 1 ≤ |c|} = ∅ from by ext _; simp, measureReal_empty]⟩

private lemma tight_consVec {M : MakehamModel m p} {u : ℕ → (Fin m → ℕ) → ℝ}
    {t : ℕ → (Fin m → ℕ) → EuclideanSpace ℝ (Fin p)} (hu : TightAbs M u) (ht : TightNorm M t) :
    TightNorm M (fun n d ↦ consVec (u n d) (t n d)) := by
  intro ε hε; obtain ⟨K₁, _, hev₁⟩ := hu (ε / 2) (by positivity)
  obtain ⟨K₂, _, hev₂⟩ := ht (ε / 2) (by positivity); refine ⟨K₁ + K₂, by positivity, ?_⟩
  filter_upwards [hev₁, hev₂] with n h₁ h₂
  refine (measureReal_mono fun d hd ↦ ?_).trans_lt
    ((measureReal_union_le {d | K₁ ≤ |u n d|} {d | K₂ ≤ ‖t n d‖}).trans_lt (by linarith))
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hd ⊢
  by_contra! hlt; linarith [norm_consVec_le (u n d) (t n d)]

/-- Quadratic profile nuisance optimizer `T_*(u) = I_{θθ}^{-1} (S_{θ,n} - u i_{θκ})`. -/
def quadProfileMinimizer (M : MakehamModel m p) (n : ℕ) (d : Fin m → ℕ) (u : ℝ) :
    EuclideanSpace ℝ (Fin p) := Matrix.toEuclideanCLM (𝕜 := ℝ) (infoThetaTheta M)⁻¹
  (tailVec (normScore M n d) - u • infoThetaKappa M)

theorem quadProfileMinimizer_def (M : MakehamModel m p) (n : ℕ) (d : Fin m → ℕ) (u : ℝ) :
    quadProfileMinimizer M n d u = Matrix.toEuclideanCLM (𝕜 := ℝ) (infoThetaTheta M)⁻¹
      (tailVec (normScore M n d) - u • infoThetaKappa M) := by dsimp only [quadProfileMinimizer]

/-- Profile quadratic gain `q_n(u) = Q_n(u, T_*(u)) - Q_n(0, T_*(0))`. -/
def quadProfileGain (M : MakehamModel m p) (n : ℕ) (d : Fin m → ℕ) (u : ℝ) : ℝ :=
  lanQuad M n d (consVec u (quadProfileMinimizer M n d u)) -
    lanQuad M n d (consVec 0 (quadProfileMinimizer M n d 0))

theorem quadProfileGain_def (M : MakehamModel m p) (n : ℕ) (d : Fin m → ℕ) (u : ℝ) :
    quadProfileGain M n d u = lanQuad M n d (consVec u (quadProfileMinimizer M n d u)) -
      lanQuad M n d (consVec 0 (quadProfileMinimizer M n d 0)) := by dsimp only [quadProfileGain]

/-- Exact completion of the square for `t ↦ Q_n(u, t)` around `T_*(u)`. -/
theorem quadProfileMinimizer_sub_opt (M : MakehamModel m p) (n : ℕ) (d : Fin m → ℕ)
    (hIθ : (infoThetaTheta M).PosDef) (u : ℝ) (t : EuclideanSpace ℝ (Fin p)) :
    lanQuad M n d (consVec u t) = lanQuad M n d (consVec u (quadProfileMinimizer M n d u)) -
      (1 / 2) * ⟪t - quadProfileMinimizer M n d u,
        Matrix.toEuclideanCLM (𝕜 := ℝ) (infoThetaTheta M) (t - quadProfileMinimizer M n d u)⟫ := by
  let tS := quadProfileMinimizer M n d u
  let Iθ := Matrix.toEuclideanCLM (𝕜 := ℝ) (infoThetaTheta M)
  have hdot (v) : ⟪v, Iθ tS⟫ = ⟪v, tailVec (normScore M n d)⟫ - u * ⟪infoThetaKappa M, v⟫ := by
    rw [show Iθ tS = tailVec (normScore M n d) - u • infoThetaKappa M from
      infoThetaTheta_mul_inv hIθ _, inner_sub_right, inner_smul_right, real_inner_comm v]
  rw [lanQuad_consVec, lanQuad_consVec]; change _ = _ - (1 / 2) * ⟪t - tS, Iθ (t - tS)⟫
  rw [show ⟪t - tS, Iθ (t - tS)⟫ = ⟪t, Iθ t⟫ - 2 * ⟪t, Iθ tS⟫ + ⟪tS, Iθ tS⟫ from by
    rw [inner_sub_left, map_sub, inner_sub_right, inner_sub_right,
      infoThetaTheta_inner_symm M tS t]; dsimp only [Iθ]; ring, hdot t, hdot tS]; ring

/-- Global optimality `Q_n(u, t) ≤ Q_n(u, T_*(u))` of the quadratic profile optimizer `T_*(u)`. -/
theorem lanQuad_consVec_le_quadProfileMinimizer (M : MakehamModel m p) (n : ℕ) (d : Fin m → ℕ)
    (hIθ : (infoThetaTheta M).PosDef) (u : ℝ) (t : EuclideanSpace ℝ (Fin p)) :
    lanQuad M n d (consVec u t) ≤ lanQuad M n d (consVec u (quadProfileMinimizer M n d u)) := by
  rw [quadProfileMinimizer_sub_opt M n d hIθ u t]; let dt := t - quadProfileMinimizer M n d u
  have h1 := hIθ.posSemidef.dotProduct_mulVec_nonneg dt.ofLp; rw [star_trivial] at h1
  suffices 0 ≤ ⟪dt, Matrix.toEuclideanCLM (𝕜 := ℝ) (infoThetaTheta M) dt⟫ by linarith
  convert h1 using 1; simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Exact identity `q_n(u) = u W_n - (1 / 2) j_eff u^2`. -/
theorem quadProfileGain_eq (M : MakehamModel m p) (n : ℕ) (d : Fin m → ℕ)
    (hIθ : (infoThetaTheta M).PosDef) (u : ℝ) :
    quadProfileGain M n d u = u * efficientScore M n d - (1 / 2) * efficientInfo M * u ^ 2 := by
  let Iθi := Matrix.toEuclideanCLM (𝕜 := ℝ) (infoThetaTheta M)⁻¹
  let qS := Iθi (infoThetaKappa M); let t0 := Iθi (tailVec (normScore M n d))
  have hq : Matrix.toEuclideanCLM (𝕜 := ℝ) (infoThetaTheta M) qS = infoThetaKappa M :=
    infoThetaTheta_mul_inv hIθ _
  have h0 : Matrix.toEuclideanCLM (𝕜 := ℝ) (infoThetaTheta M) t0 = tailVec (normScore M n d) :=
    infoThetaTheta_mul_inv hIθ _
  have ht0 : quadProfileMinimizer M n d 0 = t0 := by
    rw [quadProfileMinimizer_def, zero_smul, sub_zero]
  have htU : quadProfileMinimizer M n d u = t0 - u • qS := by
    dsimp only [t0, qS, Iθi]; rw [quadProfileMinimizer_def, map_sub, map_smul]
  have hit : ⟪t0, infoThetaKappa M⟫ = ⟪qS, tailVec (normScore M n d)⟫ := by
    rw [← hq, infoThetaTheta_inner_symm M t0 qS, h0]
  rw [quadProfileGain_def, ht0, htU, lanQuad_consVec, lanQuad_consVec, efficientScore_def,
    efficientInfo_def, show Matrix.toEuclideanCLM (𝕜 := ℝ) (infoThetaTheta M) (t0 - u • qS) =
      tailVec (normScore M n d) - u • infoThetaKappa M from by rw [map_sub, map_smul, h0, hq],
    h0]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial]
  rw [real_inner_comm t0 (infoThetaKappa M), hit, real_inner_comm (infoThetaKappa M) qS]
  dsimp only [qS, Iθi]; ring

/-- Uniform tightness `‖S_n‖ = O_P(1)` of the normalized score vector under `H_0`. -/
theorem normScore_tight (M : MakehamModel m p) (hh_pos : ∀ i : Fin m, 0 < M.h i M.theta0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, (poissonExperiment M n 0 M.theta0).real
      {d : Fin m → ℕ | K ≤ ‖normScore M n d‖} < ε := by
  let C : ℝ := (∑ i : Fin m, ‖scoreBasis M i‖ / M.h i M.theta0) + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun i _ ↦ div_nonneg (norm_nonneg _) (hh_pos i).le) zero_lt_one
  obtain ⟨R, hR, hev⟩ := resid_norm_tight hh_pos hε
  refine ⟨C * R, mul_pos hC hR, hev.mono fun n hn ↦ (measureReal_mono fun d hd ↦ ?_).trans_lt hn⟩
  refine le_of_mul_le_mul_left ((Set.mem_ofPred_eq.mp hd).trans ?_) hC
  rw [normScore_def, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hc : ‖scoreBasis M i‖ / M.h i M.theta0 ≤ C := (Finset.single_le_sum (fun j _ ↦
    div_nonneg (norm_nonneg _) (hh_pos j).le) (Finset.mem_univ i)).trans (by linarith)
  rw [norm_smul, Real.norm_eq_abs, div_mul_eq_div_div, abs_div, abs_of_pos (hh_pos i)]
  exact (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans_eq' (by ring)

/-- Uniform tightness `‖T_*(u_hat n)‖ = O_P(1)` for any `O_P(1)` sequence `u_hat`. -/
theorem quadProfileMinimizer_tight (M : MakehamModel m p)
    (hh_pos : ∀ i : Fin m, 0 < M.h i M.theta0) {u_hat : ℕ → (Fin m → ℕ) → ℝ}
    (hu_tight : ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      (poissonExperiment M n 0 M.theta0).real {d : Fin m → ℕ | K ≤ |u_hat n d|} < δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, (poissonExperiment M n 0 M.theta0).real
      {d : Fin m → ℕ | K ≤ ‖quadProfileMinimizer M n d (u_hat n d)‖} < ε := by
  let A := Matrix.toEuclideanCLM (𝕜 := ℝ) (infoThetaTheta M)⁻¹
  obtain ⟨K_S, _, hev_S⟩ := normScore_tight M hh_pos (by positivity : 0 < ε / 2)
  obtain ⟨K_u, _, hev_u⟩ := hu_tight (ε / 2) (by positivity)
  refine ⟨‖A‖ * (K_S + K_u * ‖infoThetaKappa M‖) + 1, by positivity, ?_⟩
  filter_upwards [hev_S, hev_u] with n hS hu
  refine (measureReal_mono fun d hd ↦ ?_).trans_lt ((measureReal_union_le
    {d | K_S ≤ ‖normScore M n d‖} {d | K_u ≤ |u_hat n d|}).trans_lt (by linarith))
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hd ⊢; by_contra! hlt
  have h1 := (A.le_opNorm (tailVec (normScore M n d) - u_hat n d • infoThetaKappa M)).trans
    (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (norm_tailVec_le _)
      (by rw [norm_smul, Real.norm_eq_abs]))) (norm_nonneg A))
  rw [← quadProfileMinimizer_def] at h1
  have h2 : ‖A‖ * (‖normScore M n d‖ + |u_hat n d| * ‖infoThetaKappa M‖) ≤
      ‖A‖ * (K_S + K_u * ‖infoThetaKappa M‖) := mul_le_mul_of_nonneg_left (add_le_add
    hlt.1.le (mul_le_mul_of_nonneg_right hlt.2.le (norm_nonneg _))) (norm_nonneg A)
  linarith

/-- Local profile log-likelihood gain expansion: for any fixed
`u : ℝ`, `ℓ_n(u / √n, θ_0 + T_*(u) / √n) - ℓ_n(0, θ_0 + T_*(0) / √n) - q_n(u) →_P 0`. -/
theorem local_profile_gain_tendstoInMeasure (M : MakehamModel m p)
    (hh_pos : ∀ i : Fin m, 0 < M.h i M.theta0)
    (hcont : ∃ U ∈ 𝓝 M.theta0, ∀ i : Fin m, ContDiffOn ℝ 3 (M.h i) U)
    (u : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (poissonExperiment M n 0 M.theta0).real
      {d : Fin m → ℕ | ε ≤ |logLik M n (u / Real.sqrt (n : ℝ))
          (M.theta0 + (Real.sqrt (n : ℝ))⁻¹ • quadProfileMinimizer M n d u) d -
        logLik M n 0 (M.theta0 + (Real.sqrt (n : ℝ))⁻¹ • quadProfileMinimizer M n d 0) d -
        quadProfileGain M n d u|}) atTop (𝓝 0) := by
  let err (u' : ℝ) (n : ℕ) (d : Fin m → ℕ) := logLik M n (u' / Real.sqrt (n : ℝ))
    (M.theta0 + (Real.sqrt (n : ℝ))⁻¹ • quadProfileMinimizer M n d u') d -
    logLik M n 0 M.theta0 d - lanQuad M n d (consVec u' (quadProfileMinimizer M n d u'))
  have hlan (u' : ℝ) : Tendsto (fun n ↦ (P0 M n).real {d | ε / 2 ≤ |err u' n d|})
      atTop (𝓝 0) := by
    simpa only [consVec_zero, tailVec_consVec] using tendsto_lan_at_tight_sequence M hh_pos hcont
      (tight_consVec (tight_const M u') fun _ ↦ quadProfileMinimizer_tight M hh_pos
        (tight_const M u')) (by positivity : 0 < ε / 2)
  refine tendsto_union_two (hlan u) (hlan 0) (Eventually.of_forall fun n d hd ↦ ?_)
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hd ⊢; by_contra! hlt
  dsimp only [err] at hlt; rw [zero_div] at hlt; rw [quadProfileGain_def] at hd
  rcases le_abs.mp hd with h | h <;> linarith [abs_lt.mp hlt.1, abs_lt.mp hlt.2]

/-! ### 2. Boundary Quadratic Maximization and Asymptotic Equivalence -/

/-- Constrained nonnegative optimizer `U_* = max(W_n, 0) / j_eff`. -/
def boundaryQuadMaximizer (M : MakehamModel m p) (n : ℕ) (d : Fin m → ℕ) : ℝ :=
  max (efficientScore M n d) 0 / efficientInfo M

theorem boundaryQuadMaximizer_def (M : MakehamModel m p) (n : ℕ) (d : Fin m → ℕ) :
    boundaryQuadMaximizer M n d = max (efficientScore M n d) 0 / efficientInfo M := by
  dsimp only [boundaryQuadMaximizer]

/-- Twice the nonnegative quadratic maximum `[W_n]_+^2 / j_eff`. -/
def boundaryQuadMax (M : MakehamModel m p) (n : ℕ) (d : Fin m → ℕ) : ℝ :=
  (max (efficientScore M n d) 0) ^ 2 / efficientInfo M

theorem boundaryQuadMax_def (M : MakehamModel m p) (n : ℕ) (d : Fin m → ℕ) :
    boundaryQuadMax M n d = (max (efficientScore M n d) 0) ^ 2 / efficientInfo M := by
  dsimp only [boundaryQuadMax]

/-- Boundary quadratic upper bound `2 q_n(u) ≤ [W_n]_+^2 / j_eff` for all `u ≥ 0`. -/
theorem two_mul_quadProfileGain_le_boundaryQuadMax (M : MakehamModel m p) (n : ℕ) (d : Fin m → ℕ)
    (hIθ : (infoThetaTheta M).PosDef) (hj : 0 < efficientInfo M) {u : ℝ} (hu : 0 ≤ u) :
    2 * quadProfileGain M n d u ≤ boundaryQuadMax M n d := by
  rw [quadProfileGain_eq M n d hIθ u, boundaryQuadMax_def, le_div_iff₀ hj]
  nlinarith [mul_le_mul_of_nonneg_left (le_max_left (efficientScore M n d) 0)
    (mul_nonneg hu hj.le), sq_nonneg (max (efficientScore M n d) 0 - efficientInfo M * u)]

/-- Attainment `2 q_n(U_*) = [W_n]_+^2 / j_eff` at the boundary optimizer `U_*`. -/
theorem two_mul_quadProfileGain_boundaryQuadMaximizer (M : MakehamModel m p) (n : ℕ)
    (d : Fin m → ℕ) (hIθ : (infoThetaTheta M).PosDef) (hj : 0 < efficientInfo M) :
    2 * quadProfileGain M n d (boundaryQuadMaximizer M n d) = boundaryQuadMax M n d := by
  rw [quadProfileGain_eq M n d hIθ, boundaryQuadMaximizer_def, boundaryQuadMax_def]
  rcases le_or_gt (efficientScore M n d) 0 with hW | hW
  · rw [max_eq_right hW]; simp
  · rw [max_eq_left hW.le]; field_simp [hj.ne']; ring

private lemma tendsto_prob_div_sqrt_ge_zero (M : MakehamModel m p) {T : ℕ → (Fin m → ℕ) → ℝ}
    (hT : ∀ δ, 0 < δ → ∃ K, 0 < K ∧ ∀ᶠ n in atTop, (P0 M n).real {d | K ≤ T n d} < δ)
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n ↦ (P0 M n).real {d | r ≤ T n d / Real.sqrt (n : ℝ)}) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro δ hδ; obtain ⟨K, _, hev_T⟩ := hT δ hδ
  have hev_r := ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
    hr).eventually (Filter.eventually_gt_atTop K)
  obtain ⟨N, hN⟩ := ((eventually_ge_atTop 1).and (hev_T.and hev_r)).exists_forall_of_atTop
  refine ⟨N, fun n hn ↦ let ⟨hn1, hTn, hKr⟩ := hN n hn; ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono fun d hd ↦ hKr.le.trans ((le_div_iff₀
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1))).mp hd)).trans_lt hTn

private lemma tendsto_prob_not_mem_paramSet (M : MakehamModel m p)
    (hint : M.theta0 ∈ interior M.paramSet)
    {t_hat : ℕ → (Fin m → ℕ) → EuclideanSpace ℝ (Fin p)} (ht : TightNorm M t_hat) :
    Tendsto (fun n ↦ (P0 M n).real
      {d | M.theta0 + (Real.sqrt (n : ℝ))⁻¹ • t_hat n d ∉ M.paramSet}) atTop (𝓝 0) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendsto_prob_div_sqrt_ge_zero M ht hr)
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine measureReal_mono fun d hd ↦ ?_; simp only [Set.mem_ofPred_eq] at hd ⊢; by_contra! hlt
  apply hd <| hball ?_; rwa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_mul_eq_div]

private lemma boundaryQuadMaximizer_tight (M : MakehamModel m p)
    (hh_pos : ∀ i : Fin m, 0 < M.h i M.theta0) (hj : 0 < efficientInfo M) :
    TightAbs M (boundaryQuadMaximizer M) := by
  intro δ hδ; obtain ⟨K_S, _, hev_S⟩ := normScore_tight M hh_pos hδ
  let C := ‖efficientScoreDir M‖ / efficientInfo M + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos (div_nonneg (norm_nonneg _) hj.le) zero_lt_one
  refine ⟨C * K_S, by positivity, hev_S.mono fun n hn ↦ (measureReal_mono fun d hd ↦ ?_).trans_lt
    hn⟩
  have hW : max (efficientScore M n d) 0 ≤ ‖efficientScoreDir M‖ * ‖normScore M n d‖ :=
    max_le ((le_abs_self (efficientScore M n d)).trans <| by
      rw [efficientScore_eq_inner]; exact abs_real_inner_le_norm _ _) (by positivity)
  have hCi : ‖efficientScoreDir M‖ ≤ C * efficientInfo M := by
    rw [show C = ‖efficientScoreDir M‖ / efficientInfo M + 1 from rfl, add_mul,
      div_mul_cancel₀ _ hj.ne']; linarith
  refine le_of_mul_le_mul_left ((Set.mem_ofPred_eq.mp hd).trans ?_) hC
  rw [boundaryQuadMaximizer_def, abs_div, abs_of_pos hj, abs_of_nonneg (le_max_right _ _),
    div_le_iff₀ hj]
  exact hW.trans ((mul_le_mul_of_nonneg_right hCi (norm_nonneg _)).trans_eq (by ring))

private lemma consVec_unscale {n : ℕ} (hn : 1 ≤ n) (κ : ℝ) (θ θ₀ : EuclideanSpace ℝ (Fin p)) :
    let w := consVec (Real.sqrt (n : ℝ) * κ) (Real.sqrt (n : ℝ) • (θ - θ₀))
    w 0 / Real.sqrt (n : ℝ) = κ ∧ θ₀ + (Real.sqrt (n : ℝ))⁻¹ • tailVec w = θ := by
  have hs : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  exact ⟨by simp [hs], by simp [smul_smul, inv_mul_cancel₀ hs]⟩

/-- Asymptotic equivalence `T - [W_n]_+^2 / j_eff = o_P(1)`. -/
theorem lrtStat_sub_boundaryQuadMax_tendstoInMeasure (M : MakehamModel m p)
    {kappa_hat : ℕ → (Fin m → ℕ) → ℝ}
    {theta_hat θ0_hat : ℕ → (Fin m → ℕ) → EuclideanSpace ℝ (Fin p)}
    (hA : AssumptionsA1toA4 M kappa_hat theta_hat θ0_hat) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (poissonExperiment M n 0 M.theta0).real
      {d : Fin m → ℕ | ε ≤ |lrtStat M n (kappa_hat n d) (theta_hat n d) (θ0_hat n d) d -
        boundaryQuadMax M n d|}) atTop (𝓝 0) := by
  have hh_pos := hA.h_theta0_pos; have hcont := hA.h_contDiff; have hI := hA.fisherInfo_posDef
  have hIθ := infoThetaTheta_posDef M hI; have hj := efficientInfo_pos M hI
  have hη : 0 < ε / 6 := by positivity
  let s (n : ℕ) := Real.sqrt (n : ℝ)
  let T n d := lrtStat M n (kappa_hat n d) (theta_hat n d) (θ0_hat n d) d
  let t0 n d := quadProfileMinimizer M n d 0
  let u_star n d := min (boundaryQuadMaximizer M n d) (s n * M.kappaBar)
  let tu n d := quadProfileMinimizer M n d (u_star n d)
  have ht0_t : TightNorm M t0 := fun _ ↦ quadProfileMinimizer_tight M hh_pos (tight_const M 0)
  have hU_t := boundaryQuadMaximizer_tight M hh_pos hj
  have hu_t : TightAbs M u_star := fun δ hδ ↦ let ⟨K, hK, hev⟩ := hU_t δ hδ
    ⟨K, hK, hev.mono fun n hn ↦ (measureReal_mono fun d hd ↦ (Set.mem_ofPred_eq.mp hd).trans <| by
      have hnn : 0 ≤ boundaryQuadMaximizer M n d := div_nonneg (le_max_right _ _) hj.le
      have hm : 0 ≤ s n * M.kappaBar := mul_nonneg (Real.sqrt_nonneg _) M.kappaBar_pos.le
      rw [abs_of_nonneg (le_min hnn hm), abs_of_nonneg hnn]; exact min_le_left _ _).trans_lt hn⟩
  have htu_t : TightNorm M tu := fun _ ↦ quadProfileMinimizer_tight M hh_pos hu_t
  have lan {w} (hw : TightNorm M w) := tendsto_lan_at_tight_sequence M hh_pos hcont hw hη
  have hL_f := lan (fun _ ↦ full_hat_scaled_tight M hA)
  have hL_0 := lan (fun _ ↦ theta0_hat_scaled_tight M hA)
  have hL_s0 := lan (tight_consVec (tight_const M 0) ht0_t)
  have hL_su := lan (tight_consVec hu_t htu_t)
  simp only [consVec_zero, tailVec_consVec, zero_div] at hL_s0 hL_su
  have hU_eq : Tendsto (fun n ↦ (P0 M n).real
      {d | u_star n d ≠ boundaryQuadMaximizer M n d}) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (eventually_ge_atTop 1 |>.mono fun n hn ↦ measureReal_mono fun d hd ↦ by
        rw [Set.mem_ofPred_eq, le_div_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)), mul_comm]
        exact (not_le.mp fun h ↦ hd (min_eq_left h)).le.trans (le_abs_self _))
      (tendsto_prob_div_sqrt_ge_zero M hU_t M.kappaBar_pos)
  have hA_t0 : Tendsto (fun n ↦ (P0 M n).real {d | ε / 6 ≤ logLik M n 0
      (M.theta0 + (s n)⁻¹ • t0 n d) d - logLik M n 0 (θ0_hat n d) d}) atTop (𝓝 0) :=
    tendsto_union_two (tendsto_prob_not_mem_paramSet M hA.theta0_mem_interior ht0_t)
      (hA.θ0_hat_approxMax (ε / 6) hη) (Eventually.of_forall fun n d hd ↦ by_cases (fun hm :
        M.theta0 + (s n)⁻¹ • t0 n d ∈ M.paramSet ↦
          Or.inr ⟨_, hm, by linarith [Set.mem_ofPred_eq.mp hd]⟩) Or.inl)
  have hA_full : Tendsto (fun n ↦ (P0 M n).real {d | ε / 6 ≤ logLik M n (u_star n d / s n)
      (M.theta0 + (s n)⁻¹ • tu n d) d - logLik M n (kappa_hat n d) (theta_hat n d) d})
      atTop (𝓝 0) :=
    tendsto_union_two (tendsto_prob_not_mem_paramSet M hA.theta0_mem_interior htu_t)
      (hA.full_hat_approxMax (ε / 6) hη) (eventually_ge_atTop 1 |>.mono fun n hn d hd ↦ by
        by_cases hm : M.theta0 + (s n)⁻¹ • tu n d ∈ M.paramSet
        · have hs := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
          have h0 : 0 ≤ u_star n d := le_min (div_nonneg (le_max_right _ _) hj.le)
            (mul_nonneg hs.le M.kappaBar_pos.le)
          exact Or.inr ⟨_, ⟨div_nonneg h0 hs.le,
            (div_le_iff₀ hs).mpr ((min_le_right _ _).trans_eq (mul_comm _ _))⟩, _, hm,
            by linarith [Set.mem_ofPred_eq.mp hd]⟩
        · exact Or.inl hm)
  have hUpper : Tendsto (fun n ↦ (P0 M n).real
      {d | ε ≤ T n d - boundaryQuadMax M n d}) atTop (𝓝 0) :=
    tendsto_union_three hL_f hL_s0 hA_t0 (eventually_ge_atTop 1 |>.mono fun n hn d hd ↦ by
      simp only [T, lrtStat_def, Set.mem_ofPred_eq, Set.mem_union] at hd ⊢; by_contra! hlt
      have ⟨hwk, hwt⟩ := consVec_unscale hn (kappa_hat n d) (theta_hat n d) M.theta0
      rw [hwk, hwt] at hlt; dsimp only [s] at hlt ⊢
      linarith [(abs_lt.mp hlt.1.1).2, (abs_lt.mp hlt.1.2).1, hlt.2,
        lanQuad_consVec_le_quadProfileMinimizer M n d hIθ (Real.sqrt (n : ℝ) * kappa_hat n d)
          (Real.sqrt (n : ℝ) • (theta_hat n d - M.theta0)),
        two_mul_quadProfileGain_le_boundaryQuadMax M n d hIθ hj
          (mul_nonneg (Real.sqrt_nonneg (n : ℝ)) (hA.kappa_hat_mem n d).1),
        quadProfileGain_def M n d (Real.sqrt (n : ℝ) * kappa_hat n d)])
  have hLower_sub : Tendsto (fun n ↦ (P0 M n).real
      {d | u_star n d = boundaryQuadMaximizer M n d ∧ ε ≤ boundaryQuadMax M n d - T n d})
      atTop (𝓝 0) :=
    tendsto_union_three hL_0 hL_su hA_full (eventually_ge_atTop 1 |>.mono fun n hn d ⟨hq, hd⟩ ↦ by
      simp only [T, lrtStat_def, Set.mem_ofPred_eq, Set.mem_union] at hd ⊢; by_contra! hlt
      have ⟨hw0k, hw0t⟩ := consVec_unscale hn 0 (θ0_hat n d) M.theta0
      rw [mul_zero] at hw0k hw0t; rw [hw0k, hw0t] at hlt; dsimp only [s] at hlt ⊢
      linarith [(abs_lt.mp hlt.1.1).2, (abs_lt.mp hlt.1.2).1, hlt.2,
        lanQuad_consVec_le_quadProfileMinimizer M n d hIθ 0
          (Real.sqrt (n : ℝ) • (θ0_hat n d - M.theta0)),
        two_mul_quadProfileGain_boundaryQuadMaximizer M n d hIθ hj,
        quadProfileGain_def M n d (u_star n d), congrArg (quadProfileGain M n d) hq])
  refine tendsto_union_three hUpper hU_eq hLower_sub (Eventually.of_forall fun n d hd ↦ ?_)
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hd ⊢
  rcases le_abs.mp hd with h | h; · exact Or.inl (Or.inl h)
  · exact (em _).elim (fun hu ↦ Or.inr ⟨hu, by linarith⟩) (fun hu ↦ Or.inl (Or.inr hu))

/-! ### 3. Main Theorem (Theorem 2.1) and Hypothesis-Testing Rules -/

/-- **Theorem 2.1 (Positive-part Gaussian representation)**: under `H_0`, proportional exposure
growth, and `AssumptionsA1toA4`, `T →_d [Z]_+^2` for `Z ~ N(0, 1)`. -/
theorem lrtStat_tendstoInDistribution_max_zero_sq (M : MakehamModel m p)
    {kappa_hat : ℕ → (Fin m → ℕ) → ℝ}
    {theta_hat θ0_hat : ℕ → (Fin m → ℕ) → EuclideanSpace ℝ (Fin p)}
    (hA : AssumptionsA1toA4 M kappa_hat theta_hat θ0_hat) :
    TendstoInDistribution
      (fun n d ↦ lrtStat M n (kappa_hat n d) (theta_hat n d) (θ0_hat n d) d)
      atTop (fun z : ℝ ↦ (max z 0) ^ 2) (fun n ↦ poissonExperiment M n 0 M.theta0)
      (gaussianReal 0 1) := by
  have hj := efficientInfo_pos M hA.fisherInfo_posDef; let jNN : ℝ≥0 := ⟨efficientInfo M, hj.le⟩
  have := ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 jNN
  let g : ℝ → ℝ := fun w ↦ (max w 0) ^ 2 / efficientInfo M
  have hcomp := (efficientScore_tendstoInDistribution M hA.h_theta0_pos
    hA.fisherInfo_posDef).continuous_comp (by fun_prop : Continuous g)
  have hmap : (gaussianReal 0 jNN).map (g ∘ id) =
      (gaussianReal 0 1).map (fun z : ℝ ↦ (max z 0) ^ 2) := by
    have hg : (gaussianReal 0 1).map (fun z : ℝ ↦ Real.sqrt (efficientInfo M) * z) =
        gaussianReal 0 jNN := by
      rw [gaussianReal_map_const_mul, mul_zero, mul_one]
      exact congrArg (gaussianReal 0) (NNReal.coe_injective (Real.sq_sqrt hj.le))
    rw [← hg, Measure.map_map (by fun_prop) (by fun_prop)]; congr 1; ext z
    simp only [Function.comp_apply, g, id_eq]
    rw [← mul_zero (Real.sqrt (efficientInfo M)), ← mul_max_of_nonneg z 0 (Real.sqrt_nonneg _),
      mul_zero, mul_pow, Real.sq_sqrt hj.le]; field_simp [hj.ne']
  refine tendstoInDistribution_of_tendsto_measure_dist_ge
    ⟨fun _ ↦ Measurable.of_discrete.aemeasurable, by fun_prop, ?_⟩
    (fun _ ↦ Measurable.of_discrete.aemeasurable) fun ε hε ↦ by
      simpa only [Real.dist_eq] using lrtStat_sub_boundaryQuadMax_tendstoInMeasure M hA hε
  rw [show (fun n ↦ (⟨(P0 M n).map (boundaryQuadMax M n), inferInstance⟩ :
      ProbabilityMeasure ℝ)) = fun n ↦ ⟨(P0 M n).map (g ∘ efficientScore M n), inferInstance⟩
      from funext fun n ↦ ProbabilityMeasure.toMeasure_injective
        (congrArg ((P0 M n).map) (funext fun d ↦ boundaryQuadMax_def M n d)),
    show (⟨(gaussianReal 0 1).map (fun z : ℝ ↦ (max z 0) ^ 2), inferInstance⟩ :
      ProbabilityMeasure ℝ) = ⟨(gaussianReal 0 jNN).map (g ∘ id), inferInstance⟩ from
    ProbabilityMeasure.toMeasure_injective hmap.symm]; exact hcomp.tendsto

/-- **Theorem 2.1**: under `H_0`, proportional
exposure growth, and `AssumptionsA1toA4`, `T →_d (1 / 2) δ_0 + (1 / 2) χ²_1`. -/
theorem lrtStat_tendstoInDistribution (M : MakehamModel m p)
    {kappa_hat : ℕ → (Fin m → ℕ) → ℝ}
    {theta_hat θ0_hat : ℕ → (Fin m → ℕ) → EuclideanSpace ℝ (Fin p)}
    (hA : AssumptionsA1toA4 M kappa_hat theta_hat θ0_hat) :
    TendstoInDistribution
      (fun n d ↦ lrtStat M n (kappa_hat n d) (theta_hat n d) (θ0_hat n d) d)
      atTop (id : ℝ → ℝ) (fun n ↦ poissonExperiment M n 0 M.theta0) halfChiSqOneMeasure := by
  have h := lrtStat_tendstoInDistribution_max_zero_sq M hA
  have hm : (⟨halfChiSqOneMeasure.map id, inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨(gaussianReal 0 1).map (fun z : ℝ ↦ (max z 0) ^ 2), inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective
      (Measure.map_id.trans map_max_zero_sq_gaussianReal_eq_halfChiSqOneMeasure.symm)
  exact ⟨h.forall_aemeasurable, aemeasurable_id, hm.symm ▸ h.tendsto⟩

/-- For `0 < α < 1 / 2`, the standard normal upper quantile `z_{1-α}` is strictly positive. -/
theorem stdNormalUpperQuantile_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    0 < stdNormalUpperQuantile α := by
  rw [stdNormalUpperQuantile_apply, ← stdNormalQuantile_one_half]
  exact strictMonoOn_stdNormalQuantile ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩
    (by linarith)

/-- Exact size calibration `halfChiSqOneMeasure.real (Ioi (z_{1-α}^2)) = α` for `0 < α < 1/2`. -/
theorem halfChiSqOneMeasure_real_Ioi_stdNormalUpperQuantile_sq {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1 / 2) :
    halfChiSqOneMeasure.real (Set.Ioi (stdNormalUpperQuantile α ^ 2)) = α := by
  have hz := stdNormalUpperQuantile_pos hα0 hα1
  rw [halfChiSqOneMeasure_real_Ioi (sq_pos_of_pos hz), half_chiSquared_Ioi_eq_gaussianReal_Ioi_sqrt
    (sq_pos_of_pos hz), Real.sqrt_sq hz.le, Measure.measureReal_Ioi_eq_one_sub_cdf,
    cdf_gaussianReal_stdNormalUpperQuantile hα0 (by linarith)]; ring

private lemma chiSquaredOne_singleton_eq_zero (c : ℝ) : chiSquaredMeasure 1 {c} = 0 := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [← gaussianReal_map_sq, Measure.map_apply (by fun_prop) (measurableSet_singleton c)]
  refine measure_mono_null (t := {√c} ∪ {-√c}) (fun z hz ↦ ?_)
    (nonpos_iff_eq_zero.mp ((measure_union_le _ _).trans (by simp)))
  rcases eq_or_eq_neg_of_abs_eq (by rw [← Real.sqrt_sq_eq_abs,
    Set.mem_singleton_iff.mp (Set.mem_preimage.mp hz)] : |z| = √c) with h | h <;> simp [h]

/-- Every strictly positive point has measure zero under `halfChiSqOneMeasure`. -/
theorem halfChiSqOneMeasure_singleton_of_pos {c : ℝ} (hc : 0 < c) :
    halfChiSqOneMeasure {c} = 0 := by
  rw [halfChiSqOneMeasure_def]; simp [Measure.dirac_apply' _ (measurableSet_singleton c), hc.ne,
    chiSquaredOne_singleton_eq_zero c]

/-- **Asymptotic type I error calibration**: for `0 < α < 1 / 2`, rejecting
`H_0` when `T > z_{1-α}^2` has null rejection probability converging to `α`. -/
theorem lrtStat_rejection_prob_tendsto (M : MakehamModel m p)
    {kappa_hat : ℕ → (Fin m → ℕ) → ℝ}
    {theta_hat θ0_hat : ℕ → (Fin m → ℕ) → EuclideanSpace ℝ (Fin p)}
    (hA : AssumptionsA1toA4 M kappa_hat theta_hat θ0_hat) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    Tendsto (fun n : ℕ ↦ (poissonExperiment M n 0 M.theta0).real
      {d : Fin m → ℕ | stdNormalUpperQuantile α ^ 2 <
        lrtStat M n (kappa_hat n d) (theta_hat n d) (θ0_hat n d) d}) atTop (𝓝 α) := by
  let c := stdNormalUpperQuantile α ^ 2
  have hm_id : (⟨halfChiSqOneMeasure.map id, inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨halfChiSqOneMeasure, inferInstance⟩ := ProbabilityMeasure.toMeasure_injective Measure.map_id
  have htend := (lrtStat_tendstoInDistribution M hA).tendsto; rw [hm_id] at htend
  have hcdf := ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt htend
    ((Measure.continuousAt_cdf_iff halfChiSqOneMeasure c).mpr (halfChiSqOneMeasure_singleton_of_pos
      (sq_pos_of_pos (stdNormalUpperQuantile_pos hα0 hα1))))
  have heq (n : ℕ) : (P0 M n).real
        {d | c < lrtStat M n (kappa_hat n d) (theta_hat n d) (θ0_hat n d) d} = 1 - cdf
      ((P0 M n).map (fun d ↦ lrtStat M n (kappa_hat n d) (theta_hat n d) (θ0_hat n d) d)) c := by
    rw [← Measure.measureReal_Ioi_eq_one_sub_cdf, Measure.real_def, Measure.real_def,
      Measure.map_apply Measurable.of_discrete measurableSet_Ioi]; rfl
  rw [funext heq, (halfChiSqOneMeasure_real_Ioi_stdNormalUpperQuantile_sq hα0 hα1).symm.trans
    (Measure.measureReal_Ioi_eq_one_sub_cdf halfChiSqOneMeasure c)]
  exact tendsto_const_nhds.sub hcdf

private lemma makehamPValue_of_pos_eq_sub_cdf {t : ℝ} (ht : 0 < t) :
    makehamPValue t = 1 - cdf (gaussianReal 0 1) √t := by
  have := isProbabilityMeasure_chiSquaredMeasure zero_le_one
  have hIci : (chiSquaredMeasure 1).real (Set.Ici t) = (chiSquaredMeasure 1).real (Set.Ioi t) := by
    rw [show Set.Ici t = {t} ∪ Set.Ioi t from by ext y; simp [le_iff_lt_or_eq],
      measureReal_union (Set.disjoint_singleton_left.mpr (lt_irrefl t)) measurableSet_Ioi]
    simp [Measure.real, chiSquaredOne_singleton_eq_zero t]
  rw [makehamPValue_of_pos ht, hIci, half_chiSquared_Ioi_eq_gaussianReal_Ioi_sqrt ht,
    Measure.measureReal_Ioi_eq_one_sub_cdf]

/-- Strict p-value rejection equivalence `p(t) < α ↔ z_{1-α}^2 < t` for `0 < α < 1/2`, `0 ≤ t`. -/
theorem makehamPValue_lt_iff {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) (ht : 0 ≤ t) :
    makehamPValue t < α ↔ stdNormalUpperQuantile α ^ 2 < t := by
  have hz := stdNormalUpperQuantile_pos hα0 hα1
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [makehamPValue_zero]; exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith [sq_pos_of_pos hz]⟩
  · rw [makehamPValue_of_pos_eq_sub_cdf ht_pos, sub_lt_comm,
      ← cdf_gaussianReal_stdNormalUpperQuantile hα0 (by linarith),
      (strictMono_cdf_gaussianReal 0 one_ne_zero).lt_iff_lt, Real.lt_sqrt hz.le]

/-- Non-strict equivalence `p(t) ≤ α ↔ z_{1-α}^2 ≤ t` for `0 < α < 1/2`, `0 ≤ t`. -/
theorem makehamPValue_le_iff {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) (ht : 0 ≤ t) :
    makehamPValue t ≤ α ↔ stdNormalUpperQuantile α ^ 2 ≤ t := by
  have hz := stdNormalUpperQuantile_pos hα0 hα1
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [makehamPValue_zero]; exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith [sq_pos_of_pos hz]⟩
  · rw [makehamPValue_of_pos_eq_sub_cdf ht_pos, sub_le_comm,
      ← cdf_gaussianReal_stdNormalUpperQuantile hα0 (by linarith),
      (strictMono_cdf_gaussianReal 0 one_ne_zero).le_iff_le, Real.le_sqrt hz.le ht_pos.le]

/-- **P-value testing rule**: rejecting when `p(max(T, 0)) < α` has null
rejection probability converging to `α`. -/
theorem makehamPValue_rejection_prob_tendsto (M : MakehamModel m p)
    {kappa_hat : ℕ → (Fin m → ℕ) → ℝ}
    {theta_hat θ0_hat : ℕ → (Fin m → ℕ) → EuclideanSpace ℝ (Fin p)}
    (hA : AssumptionsA1toA4 M kappa_hat theta_hat θ0_hat) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    Tendsto (fun n : ℕ ↦ (poissonExperiment M n 0 M.theta0).real
      {d : Fin m → ℕ | makehamPValue
        (max (lrtStat M n (kappa_hat n d) (theta_hat n d) (θ0_hat n d) d) 0) < α})
      atTop (𝓝 α) := by
  have hz_pos := sq_pos_of_pos (stdNormalUpperQuantile_pos hα0 hα1)
  refine (lrtStat_rejection_prob_tendsto M hA hα0 hα1).congr fun n ↦ ?_; congr 1; ext d
  simp only [Set.mem_ofPred_eq, makehamPValue_lt_iff hα0 hα1 (le_max_right _ _)]
  exact ⟨fun h ↦ lt_max_iff.mpr (Or.inl h),
    fun h ↦ (lt_max_iff.mp h).elim id fun h0 ↦ absurd hz_pos h0.asymm⟩

/-- Untruncated p-value testing rule when the likelihood-ratio statistic is eventually nonneg. -/
theorem makehamPValue_rejection_prob_tendsto_of_nonneg (M : MakehamModel m p)
    {kappa_hat : ℕ → (Fin m → ℕ) → ℝ}
    {theta_hat θ0_hat : ℕ → (Fin m → ℕ) → EuclideanSpace ℝ (Fin p)}
    (hA : AssumptionsA1toA4 M kappa_hat theta_hat θ0_hat)
    (hnonneg : ∀ᶠ n : ℕ in atTop, ∀ d : Fin m → ℕ,
      0 ≤ lrtStat M n (kappa_hat n d) (theta_hat n d) (θ0_hat n d) d)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    Tendsto (fun n : ℕ ↦ (poissonExperiment M n 0 M.theta0).real
      {d : Fin m → ℕ | makehamPValue
        (lrtStat M n (kappa_hat n d) (theta_hat n d) (θ0_hat n d) d) < α})
      atTop (𝓝 α) := by
  refine (makehamPValue_rejection_prob_tendsto M hA hα0 hα1).congr' ?_
  filter_upwards [hnonneg] with n hn; congr 1; ext d
  simp only [Set.mem_ofPred_eq, max_eq_left (hn d)]

end MainAsymptotics

/-! ### 4. Parametric Specializations: Gompertz--Makeham and Gamma-Gompertz--Makeham -/

private lemma fisherInfoMatrix_congr {m p : ℕ} (M M' : MakehamModel m p)
    (hh : M'.h = M.h) (he : M'.eBar = M.eBar) (ht : M'.theta0 = M.theta0) :
    fisherInfoMatrix M' = fisherInfoMatrix M := by
  have hsb (i) : scoreBasis M' i = scoreBasis M i := by
    ext k
    refine Fin.cases (by simp) (fun j ↦ by simp only [scoreBasis_succ, gradH_def, hh, ht]) k
  simp only [fisherInfoMatrix_def, hsb, hh, he, ht]

private lemma makehamModel_lrtStat_of_fields {m p : ℕ} (M : MakehamModel m p) (κB : ℝ)
    (hκB : 0 < κB) (P : Set (EuclideanSpace ℝ (Fin p))) (θ₀ : EuclideanSpace ℝ (Fin p))
    {κ_hat : ℕ → (Fin m → ℕ) → ℝ} {θ_hat θ0_hat : ℕ → (Fin m → ℕ) → EuclideanSpace ℝ (Fin p)}
    (ht : M.theta0 = θ₀) (hcomp : IsCompact P) (hint : θ₀ ∈ interior P)
    (hh_c : ∀ i, ContinuousOn (M.h i) P) (hident : ∀ κ₁ ∈ Icc 0 κB, ∀ θ₁ ∈ P, ∀ κ₂ ∈ Icc 0 κB,
      ∀ θ₂ ∈ P, (∀ i, totalHazard M κ₁ θ₁ i = totalHazard M κ₂ θ₂ i) → κ₁ = κ₂ ∧ θ₁ = θ₂)
    (hh_low : ∃ ε > 0, ∀ i, ∀ κ ∈ Icc 0 κB, ∀ θ ∈ P, ε ≤ totalHazard M κ θ i)
    (hcd : ∃ U ∈ 𝓝 θ₀, ∀ i, ContDiffOn ℝ 3 (M.h i) U) (hI : (fisherInfoMatrix M).PosDef)
    (hθ0_m : ∀ n, Measurable (θ0_hat n)) (hθ0_P : ∀ n d, θ0_hat n d ∈ P)
    (hθ0_ap : ∀ ε > 0, Tendsto (fun n ↦ (poissonExperiment M n 0 θ₀).real {d | ∃ θ ∈ P,
      logLik M n 0 (θ0_hat n d) d + ε ≤ logLik M n 0 θ d}) atTop (𝓝 0))
    (hκ_m : ∀ n, Measurable (κ_hat n)) (hθ_m : ∀ n, Measurable (θ_hat n))
    (hκ_P : ∀ n d, κ_hat n d ∈ Icc 0 κB) (hθ_P : ∀ n d, θ_hat n d ∈ P)
    (hf_ap : ∀ ε > 0, Tendsto (fun n ↦ (poissonExperiment M n 0 θ₀).real {d | ∃ κ ∈ Icc 0 κB,
      ∃ θ ∈ P, logLik M n (κ_hat n d) (θ_hat n d) d + ε ≤ logLik M n κ θ d}) atTop (𝓝 0)) :
    TendstoInDistribution (fun n d ↦ lrtStat M n (κ_hat n d) (θ_hat n d) (θ0_hat n d) d)
      atTop (id : ℝ → ℝ) (fun n ↦ poissonExperiment M n 0 θ₀) halfChiSqOneMeasure := by
  let M' : MakehamModel m p := ⟨M.h, M.eBar, M.eBar_pos, κB, hκB, P, θ₀⟩
  have hth (κ θ i) : totalHazard M' κ θ i = totalHazard M κ θ i := by
    simp only [totalHazard_def]; rfl
  have hh_pos (i) : 0 < M.h i θ₀ := by
    have ⟨ε, hε, hl⟩ := hh_low; have h0 := hl i 0 ⟨le_rfl, hκB.le⟩ θ₀ (interior_subset hint)
    rw [totalHazard_def, zero_add] at h0; exact hε.trans_le h0
  have hexp (n) : poissonExperiment M' n 0 M'.theta0 = poissonExperiment M n 0 θ₀ := by
    have hr (i) : poissonRate M' n 0 M'.theta0 i = poissonRate M n 0 θ₀ i :=
      NNReal.coe_injective <| by
        have h0 : 0 ≤ totalHazard M 0 θ₀ i := by rw [totalHazard_zero]; exact (hh_pos i).le
        rw [poissonRate_coe_of_nonneg M' n 0 M'.theta0 i (by rwa [hth]),
          poissonRate_coe_of_nonneg M n 0 θ₀ i h0, totalHazard_zero, totalHazard_zero]
    simp only [poissonExperiment_def, hr]
  have hlog (n κ θ d) : logLik M' n κ θ d = logLik M n κ θ d := by simp only [logLik_def, hth]; rfl
  simpa only [hexp, lrtStat_def, hlog] using lrtStat_tendstoInDistribution M'
    { paramSet_compact := hcomp, theta0_mem_interior := hint, h_continuousOn := hh_c
      identifiable := fun κ₁ h₁ θ₁ h₂ κ₂ h₃ θ₂ h₄ e ↦
        hident κ₁ h₁ θ₁ h₂ κ₂ h₃ θ₂ h₄ fun i ↦ by simpa only [hth] using e i
      hazard_pos_lower := let ⟨ε, hε, hl⟩ := hh_low
        ⟨ε, hε, fun i κ hκ θ hθ ↦ by simpa only [hth] using hl i κ hκ θ hθ⟩
      h_contDiff := hcd, θ0_hat_measurable := hθ0_m, θ0_hat_mem := hθ0_P
      fisherInfo_posDef := by rw [fisherInfoMatrix_congr M M' rfl rfl ht.symm]; exact hI
      θ0_hat_approxMax := fun ε hε ↦ by simp only [hexp, hlog]; exact hθ0_ap ε hε
      kappa_hat_measurable := hκ_m, theta_hat_measurable := hθ_m
      kappa_hat_mem := hκ_P, theta_hat_mem := hθ_P
      full_hat_approxMax := fun ε hε ↦ by simp only [hexp, hlog]; exact hf_ap ε hε }

/-- **Proposition 2.2**: under `H_0`, proportional exposure growth,
compactness/interiority, global identifiability, positivity lower bound, three distinct ages,
`β_0 ≠ 0`, and `(A4)`, the Gompertz--Makeham LRT statistic converges to `(1/2) δ_0 + (1/2) χ²_1`. -/
theorem gmMakehamModel_lrtStat_tendstoInDistribution {m : ℕ} (x eBar : Fin m → ℝ)
    (heBar : ∀ i : Fin m, 0 < eBar i) (kappaBar : ℝ) (hkappaBar : 0 < kappaBar)
    (paramSet : Set (EuclideanSpace ℝ (Fin 2))) (theta0 : EuclideanSpace ℝ (Fin 2))
    {kappa_hat : ℕ → (Fin m → ℕ) → ℝ}
    {theta_hat θ0_hat : ℕ → (Fin m → ℕ) → EuclideanSpace ℝ (Fin 2)}
    (hcomp : IsCompact paramSet) (hint : theta0 ∈ interior paramSet)
    (hident : ∀ κ₁ ∈ Set.Icc 0 kappaBar, ∀ θ₁ ∈ paramSet, ∀ κ₂ ∈ Set.Icc 0 kappaBar,
      ∀ θ₂ ∈ paramSet, (∀ i : Fin m, κ₁ + gmHazard (x i) θ₁ = κ₂ + gmHazard (x i) θ₂) →
      κ₁ = κ₂ ∧ θ₁ = θ₂)
    (hh_low : ∃ ε : ℝ, 0 < ε ∧ ∀ i : Fin m, ∀ κ ∈ Set.Icc 0 kappaBar, ∀ θ ∈ paramSet,
      ε ≤ κ + gmHazard (x i) θ)
    (hβ : theta0 1 ≠ 0) {i₁ i₂ i₃ : Fin m} (hx₁₂ : x i₁ ≠ x i₂) (hx₁₃ : x i₁ ≠ x i₃)
    (hx₂₃ : x i₂ ≠ x i₃) (hθ0_meas : ∀ n : ℕ, Measurable (θ0_hat n))
    (hθ0_mem : ∀ (n : ℕ) (d : Fin m → ℕ), θ0_hat n d ∈ paramSet)
    (hθ0_approx : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ (poissonExperiment (gmMakehamModel x eBar
      heBar kappaBar hkappaBar paramSet theta0) n 0 theta0).real {d : Fin m → ℕ | ∃ θ ∈ paramSet,
      logLik (gmMakehamModel x eBar heBar kappaBar hkappaBar paramSet theta0) n 0 (θ0_hat n d) d +
      ε ≤ logLik (gmMakehamModel x eBar heBar kappaBar hkappaBar paramSet theta0) n 0 θ d})
      atTop (𝓝 0))
    (hκ_meas : ∀ n : ℕ, Measurable (kappa_hat n)) (hθ_meas : ∀ n : ℕ, Measurable (theta_hat n))
    (hκ_mem : ∀ (n : ℕ) (d : Fin m → ℕ), kappa_hat n d ∈ Set.Icc 0 kappaBar)
    (hθ_mem : ∀ (n : ℕ) (d : Fin m → ℕ), theta_hat n d ∈ paramSet)
    (hfull_approx : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ (poissonExperiment (gmMakehamModel x
      eBar heBar kappaBar hkappaBar paramSet theta0) n 0 theta0).real {d : Fin m → ℕ |
      ∃ κ ∈ Set.Icc 0 kappaBar, ∃ θ ∈ paramSet, logLik (gmMakehamModel x eBar heBar kappaBar
      hkappaBar paramSet theta0) n (kappa_hat n d) (theta_hat n d) d + ε ≤ logLik
      (gmMakehamModel x eBar heBar kappaBar hkappaBar paramSet theta0) n κ θ d}) atTop (𝓝 0)) :
    let M := gmMakehamModel x eBar heBar kappaBar hkappaBar paramSet theta0
    TendstoInDistribution (fun n d ↦ lrtStat M n (kappa_hat n d) (theta_hat n d) (θ0_hat n d) d)
      atTop (id : ℝ → ℝ) (fun n ↦ poissonExperiment M n 0 theta0) halfChiSqOneMeasure :=
  have hcd := gmMakehamModel_h_contDiff x eBar heBar kappaBar hkappaBar paramSet theta0
  makehamModel_lrtStat_of_fields _ kappaBar hkappaBar paramSet theta0
    (gmMakehamModel_theta0 _ _ _ _ _ _ _) hcomp hint (fun i ↦ (hcd i).continuous.continuousOn)
    (fun κ₁ h₁ θ₁ h₂ κ₂ h₃ θ₂ h₄ e ↦ hident κ₁ h₁ θ₁ h₂ κ₂ h₃ θ₂ h₄ fun i ↦ by
      simpa only [totalHazard_def, gmMakehamModel_h] using e i)
    (let ⟨ε, hε, hl⟩ := hh_low; ⟨ε, hε, fun i κ h₁ θ h₂ ↦ by
      simpa only [totalHazard_def, gmMakehamModel_h] using hl i κ h₁ θ h₂⟩)
    ⟨univ, univ_mem, fun i ↦ (hcd i).contDiffOn⟩
    (gmMakehamModel_fisherInfoMatrix_posDef _ _ _ _ _ _ _ hβ hx₁₂ hx₁₃ hx₂₃)
    hθ0_meas hθ0_mem hθ0_approx hκ_meas hθ_meas hκ_mem hθ_mem hfull_approx

/-- **Proposition 2.3**: under `H_0`, proportional exposure growth, `γ_0 > 0`,
`β_0 > 0`, `λ_0 γ_0 ≠ β_0`, nonnegative ages `x_i ≥ 0`, four distinct ages, `(A1)`--`(A2)`
(including `ContinuousOn`), and `(A4)`, the gamma-Gompertz--Makeham LRT statistic converges to
`(1/2) δ_0 + (1/2) χ²_1`. -/
theorem ggmMakehamModel_lrtStat_tendstoInDistribution {m : ℕ} (x eBar : Fin m → ℝ)
    (heBar : ∀ i : Fin m, 0 < eBar i) (kappaBar : ℝ) (hkappaBar : 0 < kappaBar)
    (paramSet : Set (EuclideanSpace ℝ (Fin 3))) (theta0 : EuclideanSpace ℝ (Fin 3))
    {kappa_hat : ℕ → (Fin m → ℕ) → ℝ}
    {theta_hat θ0_hat : ℕ → (Fin m → ℕ) → EuclideanSpace ℝ (Fin 3)}
    (hcomp : IsCompact paramSet) (hint : theta0 ∈ interior paramSet)
    (hh_cont : ∀ i : Fin m, ContinuousOn (fun θ ↦ ggHazard (x i) θ) paramSet)
    (hident : ∀ κ₁ ∈ Set.Icc 0 kappaBar, ∀ θ₁ ∈ paramSet, ∀ κ₂ ∈ Set.Icc 0 kappaBar,
      ∀ θ₂ ∈ paramSet, (∀ i : Fin m, κ₁ + ggHazard (x i) θ₁ = κ₂ + ggHazard (x i) θ₂) →
      κ₁ = κ₂ ∧ θ₁ = θ₂)
    (hh_low : ∃ ε : ℝ, 0 < ε ∧ ∀ i : Fin m, ∀ κ ∈ Set.Icc 0 kappaBar, ∀ θ ∈ paramSet,
      ε ≤ κ + ggHazard (x i) θ)
    (hx_nonneg : ∀ i : Fin m, 0 ≤ x i) (hβ : 0 < theta0 1) (hγ : 0 < theta0 2)
    (hno_cancel : Real.exp (theta0 0) * theta0 2 ≠ theta0 1) {i₁ i₂ i₃ i₄ : Fin m}
    (hx₁₂ : x i₁ ≠ x i₂) (hx₁₃ : x i₁ ≠ x i₃) (hx₁₄ : x i₁ ≠ x i₄) (hx₂₃ : x i₂ ≠ x i₃)
    (hx₂₄ : x i₂ ≠ x i₄) (hx₃₄ : x i₃ ≠ x i₄) (hθ0_meas : ∀ n : ℕ, Measurable (θ0_hat n))
    (hθ0_mem : ∀ (n : ℕ) (d : Fin m → ℕ), θ0_hat n d ∈ paramSet)
    (hθ0_approx : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ (poissonExperiment (ggmMakehamModel x eBar
      heBar kappaBar hkappaBar paramSet theta0) n 0 theta0).real {d : Fin m → ℕ | ∃ θ ∈ paramSet,
      logLik (ggmMakehamModel x eBar heBar kappaBar hkappaBar paramSet theta0) n 0 (θ0_hat n d) d +
      ε ≤ logLik (ggmMakehamModel x eBar heBar kappaBar hkappaBar paramSet theta0) n 0 θ d})
      atTop (𝓝 0))
    (hκ_meas : ∀ n : ℕ, Measurable (kappa_hat n)) (hθ_meas : ∀ n : ℕ, Measurable (theta_hat n))
    (hκ_mem : ∀ (n : ℕ) (d : Fin m → ℕ), kappa_hat n d ∈ Set.Icc 0 kappaBar)
    (hθ_mem : ∀ (n : ℕ) (d : Fin m → ℕ), theta_hat n d ∈ paramSet)
    (hfull_approx : ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ ↦ (poissonExperiment (ggmMakehamModel x
      eBar heBar kappaBar hkappaBar paramSet theta0) n 0 theta0).real {d : Fin m → ℕ |
      ∃ κ ∈ Set.Icc 0 kappaBar, ∃ θ ∈ paramSet, logLik (ggmMakehamModel x eBar heBar kappaBar
      hkappaBar paramSet theta0) n (kappa_hat n d) (theta_hat n d) d + ε ≤ logLik
      (ggmMakehamModel x eBar heBar kappaBar hkappaBar paramSet theta0) n κ θ d}) atTop (𝓝 0)) :
    let M := ggmMakehamModel x eBar heBar kappaBar hkappaBar paramSet theta0
    TendstoInDistribution (fun n d ↦ lrtStat M n (kappa_hat n d) (theta_hat n d) (θ0_hat n d) d)
      atTop (id : ℝ → ℝ) (fun n ↦ poissonExperiment M n 0 theta0) halfChiSqOneMeasure :=
  makehamModel_lrtStat_of_fields _ kappaBar hkappaBar paramSet theta0
    (ggmMakehamModel_theta0 _ _ _ _ _ _ _) hcomp hint
    (fun i ↦ by rw [show (ggmMakehamModel x eBar heBar kappaBar hkappaBar paramSet theta0).h i =
      fun θ ↦ ggHazard (x i) θ from funext (ggmMakehamModel_h _ _ _ _ _ _ _ i)]; exact hh_cont i)
    (fun κ₁ h₁ θ₁ h₂ κ₂ h₃ θ₂ h₄ e ↦ hident κ₁ h₁ θ₁ h₂ κ₂ h₃ θ₂ h₄ fun i ↦ by
      simpa only [totalHazard_def, ggmMakehamModel_h] using e i)
    (let ⟨ε, hε, hl⟩ := hh_low; ⟨ε, hε, fun i κ h₁ θ h₂ ↦ by
      simpa only [totalHazard_def, ggmMakehamModel_h] using hl i κ h₁ θ h₂⟩)
    (ggmMakehamModel_h_contDiffOn _ _ _ _ _ _ _ hβ.ne' fun i ↦
      ggS_pos_of_nonneg (hx_nonneg i) (Real.exp_pos _) hβ hγ.le)
    (ggmMakehamModel_fisherInfoMatrix_posDef _ _ _ _ _ _ _
      hx_nonneg hβ hγ.le hno_cancel hx₁₂ hx₁₃ hx₁₄ hx₂₃ hx₂₄ hx₃₄)
    hθ0_meas hθ0_mem hθ0_approx hκ_meas hθ_meas hκ_mem hθ_mem hfull_approx

/-! ### 5. Explicit Non-Vacuity Witness -/

/-- Explicit non-vacuity witness on `Fin 3 → ℝ` (`m = 3` ages `{0, 1, 2}`): Gompertz--Makeham model
with exact compact-domain maximum likelihood estimators satisfying `AssumptionsA1toA4`,
`0 < efficientInfo M`, and the limiting half-chi-squared law of Theorem 2.1. -/
theorem exists_gmMakehamModel_assumptionsA1toA4_witness :
    Nontrivial (Fin 3 → ℝ) ∧
      ∃ (M : MakehamModel 3 2) (kappa_hat : ℕ → (Fin 3 → ℕ) → ℝ)
        (theta_hat θ0_hat : ℕ → (Fin 3 → ℕ) → EuclideanSpace ℝ (Fin 2)),
        AssumptionsA1toA4 M kappa_hat theta_hat θ0_hat ∧ 0 < efficientInfo M ∧
        TendstoInDistribution
          (fun n d ↦ lrtStat M n (kappa_hat n d) (theta_hat n d) (θ0_hat n d) d)
          atTop (id : ℝ → ℝ) (fun n ↦ poissonExperiment M n 0 M.theta0) halfChiSqOneMeasure := by
  let x : Fin 3 → ℝ := ![0, 1, 2]; let eBar : Fin 3 → ℝ := ![1, 1, 1]
  have heBar : ∀ i, 0 < eBar i := fun i ↦ by fin_cases i <;> norm_num [eBar]
  let P : Set (EuclideanSpace ℝ (Fin 2)) := {θ | θ 0 ∈ Icc (-1) 1 ∧ θ 1 ∈ Icc (1 / 2) 2}
  let θ₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]
  let M : MakehamModel 3 2 := ⟨fun i θ ↦ gmHazard (x i) θ, eBar, heBar, 1, zero_lt_one, P, θ₀⟩
  let M₀ := gmMakehamModel x eBar heBar 1 zero_lt_one P θ₀
  have hh0 (i) : M.h i = M₀.h i := funext fun θ ↦ (gmMakehamModel_h _ _ _ _ _ _ _ i θ).symm
  have hcd := gmMakehamModel_h_contDiff x eBar heBar 1 zero_lt_one P θ₀
  let p (k : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ ↦ ℝ) k
  have hcomp : IsCompact P := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2))
    3).of_isClosed_subset ((isClosed_Icc.preimage (p 0).continuous).inter
      (isClosed_Icc.preimage (p 1).continuous)) fun θ hθ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; refine (abs_le_of_sq_le_sq' ?_ (by norm_num)).2
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [hθ.1.1, hθ.1.2, hθ.2.1, hθ.2.2]
  have hU : p 0 ⁻¹' Ioo (-1 : ℝ) 1 ∩ p 1 ⁻¹' Ioo (1 / 2 : ℝ) 2 ⊆ P := fun _ hθ ↦
    ⟨Ioo_subset_Icc_self hθ.1, Ioo_subset_Icc_self hθ.2⟩
  have hint : θ₀ ∈ interior P := interior_maximal hU
    ((isOpen_Ioo.preimage (p 0).continuous).inter (isOpen_Ioo.preimage (p 1).continuous))
    ⟨by norm_num [p, θ₀], by norm_num [p, θ₀]⟩
  have hlow : ∀ i, ∀ κ ∈ Icc (0 : ℝ) 1, ∀ θ ∈ P, Real.exp (-1) ≤ totalHazard M κ θ i :=
    fun i κ hκ θ hθ ↦ by
      rw [totalHazard_def]; dsimp only [M]; rw [gmHazard_def]
      nlinarith [hκ.1, Real.exp_pos (-1), Real.exp_le_exp.mpr hθ.1.1, Real.one_le_exp
        (mul_nonneg (by linarith [hθ.2.1]) (by fin_cases i <;> norm_num [x] : 0 ≤ x i))]
  have hident : ∀ κ₁ ∈ Icc (0 : ℝ) 1, ∀ θ₁ ∈ P, ∀ κ₂ ∈ Icc (0 : ℝ) 1, ∀ θ₂ ∈ P,
      (∀ i : Fin 3, totalHazard M κ₁ θ₁ i = totalHazard M κ₂ θ₂ i) → κ₁ = κ₂ ∧ θ₁ = θ₂ := by
    intro κ₁ _ θ₁ hθ₁ κ₂ _ θ₂ hθ₂ heq; have h0 := heq 0; have h1 := heq 1; have h2 := heq 2
    simp only [totalHazard_def, M, gmHazard_def, show x 0 = 0 from rfl, show x 1 = 1 from rfl,
      show x 2 = 2 from rfl, mul_zero, Real.exp_zero, mul_one, mul_two, Real.exp_add]
      at h0 h1 h2
    have hb₁ := Real.one_lt_exp_iff.mpr (by linarith [hθ₁.2.1] : 0 < θ₁ 1)
    have hb_eq : Real.exp (θ₁ 1) = Real.exp (θ₂ 1) := mul_right_cancel₀
      (mul_ne_zero (Real.exp_ne_zero (θ₁ 0)) (sub_ne_zero.mpr hb₁.ne'))
      (by linear_combination (h2 - h1) - Real.exp (θ₂ 1) * (h1 - h0))
    have ha_eq : Real.exp (θ₁ 0) = Real.exp (θ₂ 0) := by
      rw [← hb_eq] at h1
      exact mul_right_cancel₀ (sub_ne_zero.mpr hb₁.ne') (by linear_combination h1 - h0)
    have hθ_eq : θ₁ = θ₂ := by
      ext k; fin_cases k <;> [exact Real.exp_injective ha_eq; exact Real.exp_injective hb_eq]
    subst hθ_eq; exact ⟨by linarith, rfl⟩
  have hlog_cont (n : ℕ) (d : Fin 3 → ℕ) : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      logLik M n q.1 q.2 d) (Icc (0 : ℝ) 1 ×ˢ P) := by
    simp only [logLik_def]; refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
    have hμ : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ totalHazard M q.1 q.2 i)
        (Icc (0 : ℝ) 1 ×ˢ P) := by
      simp only [totalHazard_def, hh0]
      exact (continuous_fst.add ((hcd i).continuous.comp continuous_snd)).continuousOn
    exact (continuousOn_const.mul (Real.continuousOn_log.comp hμ fun q hq ↦
      ((Real.exp_pos (-1)).trans_le (hlow i q.1 hq.1 q.2 hq.2)).ne')).sub
      (continuousOn_const.mul hμ)
  have hex0 (n d) := hcomp.exists_isMaxOn ⟨θ₀, interior_subset hint⟩ ((hlog_cont n d).comp
    (continuous_const.prodMk continuous_id).continuousOn fun _ hθ ↦ ⟨⟨le_rfl, zero_le_one⟩, hθ⟩)
  have hex_full (n d) := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hcomp).exists_isMaxOn
    ⟨((0 : ℝ), θ₀), ⟨⟨le_rfl, zero_le_one⟩, interior_subset hint⟩⟩ (hlog_cont n d)
  let θ0_hat n d := Classical.choose (hex0 n d)
  let kappa_hat n d := (Classical.choose (hex_full n d)).1
  let theta_hat n d := (Classical.choose (hex_full n d)).2
  have hI : (fisherInfoMatrix M).PosDef := by
    rw [fisherInfoMatrix_congr M₀ M (funext hh0) (gmMakehamModel_eBar _ _ _ _ _ _ _).symm
      (gmMakehamModel_theta0 _ _ _ _ _ _ _).symm]
    exact gmMakehamModel_fisherInfoMatrix_posDef x eBar heBar 1 zero_lt_one P θ₀ (i₁ := 0)
      (i₂ := 1) (i₃ := 2) (by norm_num [θ₀]) (by norm_num [x]) (by norm_num [x])
      (by norm_num [x])
  have hzero {S : ℕ → Set (Fin 3 → ℕ)} (hS : ∀ n d, d ∉ S n) :
      Tendsto (fun n ↦ (P0 M n).real (S n)) atTop (𝓝 0) := tendsto_const_nhds.congr
    fun n ↦ by rw [eq_empty_iff_forall_notMem.mpr (hS n), measureReal_empty]
  have hA : AssumptionsA1toA4 M kappa_hat theta_hat θ0_hat :=
    { paramSet_compact := hcomp, theta0_mem_interior := hint, identifiable := hident
      h_continuousOn := fun i ↦ by rw [hh0 i]; exact (hcd i).continuous.continuousOn
      hazard_pos_lower := ⟨Real.exp (-1), Real.exp_pos _, hlow⟩, fisherInfo_posDef := hI
      h_contDiff := ⟨univ, univ_mem, fun i ↦ by rw [hh0 i]; exact (hcd i).contDiffOn⟩
      θ0_hat_measurable := fun _ ↦ .of_discrete, kappa_hat_measurable := fun _ ↦ .of_discrete
      theta_hat_measurable := fun _ ↦ .of_discrete
      θ0_hat_mem := fun n d ↦ (Classical.choose_spec (hex0 n d)).1
      kappa_hat_mem := fun n d ↦ (Classical.choose_spec (hex_full n d)).1.1
      theta_hat_mem := fun n d ↦ (Classical.choose_spec (hex_full n d)).1.2
      θ0_hat_approxMax := fun _ hε ↦ hzero fun n d ⟨_, hθ, h⟩ ↦ not_le.mpr
        (lt_add_of_le_of_pos ((Classical.choose_spec (hex0 n d)).2 hθ) hε) h
      full_hat_approxMax := fun _ hε ↦ hzero fun n d ⟨_, hκ, _, hθ, h⟩ ↦ not_le.mpr
        (lt_add_of_le_of_pos ((Classical.choose_spec (hex_full n d)).2 (mk_mem_prod hκ hθ)) hε) h }
  exact ⟨inferInstance, M, kappa_hat, theta_hat, θ0_hat, hA, efficientInfo_pos M hI,
    lrtStat_tendstoInDistribution M hA⟩

end Papers.arxiv_2610_03685

end
