module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Talamucci, "On the commutation of
   variation and differentiation in nonholonomic Systems: A Chetaev-based approach",
   arXiv:2602.03869 (v1), https://arxiv.org/abs/2602.03869. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03869.Transposition

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Exact Constraints, Integrating Factors, and Multiplier Characterization (Proposition 1)

Formalization of the d'Alembert–Lagrange multiplier step in Section 1 (Eqs. 3–4) and Sections
2.1–2.2 (including Proposition 1) of Federico Talamucci, *"On the commutation of variation and
differentiation in nonholonomic Systems: A Chetaev-based approach"* (`arXiv:2602.03869v1`).

## Main declarations

- **Orthogonal-complement and d'Alembert–Lagrange multipliers**:
  `Papers.arxiv_2602_03869.orthogonal_ker_iff_mem_span`,
  `Papers.arxiv_2602_03869.orthogonal_ker_iff_exists_multipliers`,
  `Papers.arxiv_2602_03869.existsUnique_multipliers_of_linearIndependent`,
  `Papers.arxiv_2602_03869.dalembert_lagrange_multipliers`.
- **Main problem, exactness, and integrating factors (Sections 2 & 2.1)**:
  `Papers.arxiv_2602_03869.IsChetaevOrthogonal`,
  `Papers.arxiv_2602_03869.SatisfiesMainProblem`,
  `Papers.arxiv_2602_03869.totalTimeDeriv`,
  `Papers.arxiv_2602_03869.lagrangianDeriv_totalTimeDeriv_eq_zero`,
  `Papers.arxiv_2602_03869.exact_constraint_satisfies_main_problem`,
  `Papers.arxiv_2602_03869.mul_lagrangianDeriv_of_integratingFactor`,
  `Papers.arxiv_2602_03869.integrating_factor_deriv_identity`,
  `Papers.arxiv_2602_03869.integrating_factor_satisfies_main_problem`.
- **Proposition 1 and explicit multiplier formulas (Section 2.2)**:
  `Papers.arxiv_2602_03869.prop1_multiplier_characterization`,
  `Papers.arxiv_2602_03869.prop1_unique_multipliers`,
  `Papers.arxiv_2602_03869.exact_multipliers_zero`,
  `Papers.arxiv_2602_03869.integrating_factor_multipliers_formula`,
  `Papers.arxiv_2602_03869.autonomous_integrating_factor_multipliers_formula`.

## Source correspondence

* `derlagrarxiv.tex` (`arXiv:2602.03869v1`):
  - Section 1 (Eqs. 3–4, L200–205): `dalembert_lagrange_multipliers`.
  - Section 2 & 2.1 (`\label{vincg}`, `\label{derlagrsomma0}`–`\label{derlagrgif}`):
    `IsChetaevOrthogonal`, `SatisfiesMainProblem`, `totalTimeDeriv`,
    `lagrangianDeriv_totalTimeDeriv_eq_zero`, `exact_constraint_satisfies_main_problem`,
    `mul_lagrangianDeriv_of_integratingFactor`, `integrating_factor_deriv_identity`,
    `integrating_factor_satisfies_main_problem`.
  - Section 2.2 (`Proposition 1`, multiplier formulas at L366):
    `prop1_multiplier_characterization`, `prop1_unique_multipliers`,
    `exact_multipliers_zero`, `integrating_factor_multipliers_formula`,
    `autonomous_integrating_factor_multipliers_formula`.

## Formalization Notes

None in Sections 2.1–2.2; see `README.md#formalization-notes` for Section 3.1.3 (Examples 1 and
4), Section 5, and Appendix A (Remark 4).
-/

public section

namespace Papers.arxiv_2602_03869

open Filter
open scoped Topology

section MultipliersAndIntegrability

private theorem coordPartial_eq_fderiv {n : ℕ} (f : TauCeti.CoordinateSpace n → ℝ)
    (q : TauCeti.CoordinateSpace n) (i : Fin n) :
    coordPartial f q i = fderiv ℝ f q (EuclideanSpace.single i 1) := by
  rw [coordPartial_apply, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]

private theorem coordPartial_const_smul {n : ℕ} (c : ℝ) (f : TauCeti.CoordinateSpace n → ℝ)
    (q : TauCeti.CoordinateSpace n) (i : Fin n) :
    coordPartial (fun x ↦ c * f x) q i = c * coordPartial f q i := by
  rw [coordPartial_apply, coordPartial_apply]
  change TauCeti.coordinateDeriv [i] (c • f) q = c * TauCeti.coordinateDeriv [i] f q
  rw [TauCeti.coordinateDeriv_const_smul]
  rfl

private theorem coordPartial_mul {n : ℕ} {φ ψ : TauCeti.CoordinateSpace n → ℝ}
    {q : TauCeti.CoordinateSpace n}
    (hφ : DifferentiableAt ℝ φ q) (hψ : DifferentiableAt ℝ ψ q) (i : Fin n) :
    coordPartial (fun x ↦ φ x * ψ x) q i =
      φ q * coordPartial ψ q i + coordPartial φ q i * ψ q := by
  have hm : HasFDerivAt (fun x ↦ φ x * ψ x)
      (φ q • fderiv ℝ ψ q + ψ q • fderiv ℝ φ q) q :=
    hφ.hasFDerivAt.mul hψ.hasFDerivAt
  rw [coordPartial_eq_fderiv, hm.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul, coordPartial_eq_fderiv]
  ring

/-- Orthogonal-complement span characterization in `ℝⁿ`: `d ∈ ℝⁿ` is orthogonal to
`⋂ μ, ker ⟨b μ, ·⟩` if and only if `d ∈ span {b₁, …, b_κ}`. -/
theorem orthogonal_ker_iff_mem_span {κ n : ℕ}
    (b : Fin κ → TauCeti.CoordinateSpace n) (d : TauCeti.CoordinateSpace n) :
    (∀ δq : TauCeti.CoordinateSpace n,
      (∀ μ : Fin κ, inner ℝ (b μ) δq = 0) → inner ℝ d δq = 0) ↔
      d ∈ Submodule.span ℝ (Set.range b) := by
  let S : Submodule ℝ (TauCeti.CoordinateSpace n) := Submodule.span ℝ (Set.range b)
  have hker : ∀ δq : TauCeti.CoordinateSpace n,
      δq ∈ Sᗮ ↔ ∀ μ : Fin κ, inner ℝ (b μ) δq = 0 := by
    intro δq
    rw [Submodule.mem_orthogonal]
    refine ⟨fun h μ ↦ h (b μ) (Submodule.subset_span (Set.mem_range_self μ)), fun h u hu ↦ ?_⟩
    induction hu using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨μ, rfl⟩ := hx
      exact h μ
    | zero => exact inner_zero_left δq
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_left, conj_trivial, hx, mul_zero]
  have horth : d ∈ Sᗮᗮ ↔ ∀ δq : TauCeti.CoordinateSpace n,
      (∀ μ : Fin κ, inner ℝ (b μ) δq = 0) → inner ℝ d δq = 0 := by
    rw [Submodule.mem_orthogonal']
    simp_rw [hker]
  rw [← horth, S.orthogonal_orthogonal]

/-- Multiplier existence equivalence in `ℝⁿ`: `d` annihilates `⋂ μ, ker ⟨b μ, ·⟩` if and only if
`d = ∑ μ, ρ μ • b μ` for some `ρ : Fin κ → ℝ`. -/
theorem orthogonal_ker_iff_exists_multipliers {κ n : ℕ}
    (b : Fin κ → TauCeti.CoordinateSpace n) (d : TauCeti.CoordinateSpace n) :
    (∀ δq : TauCeti.CoordinateSpace n,
      (∀ μ : Fin κ, inner ℝ (b μ) δq = 0) → inner ℝ d δq = 0) ↔
      ∃ ρ : Fin κ → ℝ, ∑ μ : Fin κ, ρ μ • b μ = d := by
  rw [orthogonal_ker_iff_mem_span, Submodule.mem_span_range_iff_exists_fun]

/-- Uniqueness of multipliers when `b₁, …, b_κ ∈ ℝⁿ` are linearly independent. -/
theorem existsUnique_multipliers_of_linearIndependent {κ n : ℕ}
    (b : Fin κ → TauCeti.CoordinateSpace n) (d : TauCeti.CoordinateSpace n)
    (hb : LinearIndependent ℝ b)
    (hd : ∀ δq : TauCeti.CoordinateSpace n,
      (∀ μ : Fin κ, inner ℝ (b μ) δq = 0) → inner ℝ d δq = 0) :
    ∃! ρ : Fin κ → ℝ, ∑ μ : Fin κ, ρ μ • b μ = d := by
  obtain ⟨ρ, hρ⟩ := (orthogonal_ker_iff_exists_multipliers b d).1 hd
  refine ⟨ρ, hρ, fun σ hσ ↦ ?_⟩
  have hsub : ∑ μ : Fin κ, (σ μ - ρ μ) • b μ = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, hσ, hρ, sub_self]
  ext μ
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.1 hb (fun μ ↦ σ μ - ρ μ) hsub μ)

/-- Algebraic d'Alembert–Lagrange multiplier theorem (Section 1, Eqs. 3–4): instantaneous virtual
work vanishing `∑ᵢ 𝒟ᵢ L(q, v)(t) δqᵢ = 0` for all Chetaev-admissible virtual displacements `δq`
holds if and only if there exist Lagrange multipliers `lam : Fin κ → ℝ` such that
`𝒟ᵢ L(q, v)(t) = ∑_ν lam_ν (∂g_ν/∂vᵢ)(t, q(t), v(t))` for every `i : Fin n` (without invoking
commutation of `δ` and `d/dt`). -/
theorem dalembert_lagrange_multipliers {κ n : ℕ}
    (L : ℝ → TangentCoord n → ℝ) (g : Fin κ → ℝ → TangentCoord n → ℝ)
    (q v : ℝ → TauCeti.CoordinateSpace n) (t : ℝ) :
    (∀ δq : TauCeti.CoordinateSpace n,
      (∀ ν : Fin κ, chetaevVariation (g ν) t (q t) (v t) δq = 0) →
      ∑ i : Fin n, lagrangianDeriv L q v t i * δq i = 0) ↔
      ∃ lam : Fin κ → ℝ, ∀ i : Fin n,
        lagrangianDeriv L q v t i = ∑ ν : Fin κ, lam ν * velPartial (g ν) t (q t) (v t) i := by
  let b : Fin κ → TauCeti.CoordinateSpace n :=
    fun ν ↦ WithLp.toLp 2 (velPartial (g ν) t (q t) (v t))
  let d : TauCeti.CoordinateSpace n := WithLp.toLp 2 (lagrangianDeriv L q v t)
  have hb_in : ∀ (ν : Fin κ) (δq : TauCeti.CoordinateSpace n),
      inner ℝ (b ν) δq = chetaevVariation (g ν) t (q t) (v t) δq := fun ν δq ↦ by
    simp only [b, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      chetaevVariation_apply, mul_comm]
  have hd_in : ∀ δq : TauCeti.CoordinateSpace n,
      inner ℝ d δq = ∑ i : Fin n, lagrangianDeriv L q v t i * δq i := fun δq ↦ by
    simp only [d, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  have hspan : (∃ lam : Fin κ → ℝ, ∑ ν : Fin κ, lam ν • b ν = d) ↔
      ∃ lam : Fin κ → ℝ, ∀ i : Fin n,
        lagrangianDeriv L q v t i = ∑ ν : Fin κ, lam ν * velPartial (g ν) t (q t) (v t) i := by
    refine exists_congr fun lam ↦ ?_
    rw [PiLp.ext_iff]
    simp [b, d, eq_comm]
  simp_rw [← hb_in, ← hd_in]
  exact (orthogonal_ker_iff_exists_multipliers b d).trans hspan

/-- Chetaev orthogonality of the `ν`-th constraint's Lagrangian derivative along `(q, v)` at `t`:
`∑ᵢ 𝒟ᵢ g_ν(q, v)(t) δqᵢ = 0` for every virtual displacement `δq` satisfying `δ^(c) g_μ = 0` for
all `μ`. -/
def IsChetaevOrthogonal {κ n : ℕ} (g : Fin κ → ℝ → TangentCoord n → ℝ)
    (q v : ℝ → TauCeti.CoordinateSpace n) (t : ℝ) (ν : Fin κ) : Prop :=
  ∀ δq : TauCeti.CoordinateSpace n,
    (∀ μ : Fin κ, chetaevVariation (g μ) t (q t) (v t) δq = 0) →
    ∑ i : Fin n, lagrangianDeriv (g ν) q v t i * δq i = 0

/-- Definitional formula for `IsChetaevOrthogonal`. -/
theorem isChetaevOrthogonal_def {κ n : ℕ} (g : Fin κ → ℝ → TangentCoord n → ℝ)
    (q v : ℝ → TauCeti.CoordinateSpace n) (t : ℝ) (ν : Fin κ) :
    IsChetaevOrthogonal g q v t ν =
      (∀ δq : TauCeti.CoordinateSpace n,
        (∀ μ : Fin κ, chetaevVariation (g μ) t (q t) (v t) δq = 0) →
        ∑ i : Fin n, lagrangianDeriv (g ν) q v t i * δq i = 0) := by
  rfl

/-- Characterization of `IsChetaevOrthogonal`. -/
@[simp, grind =]
theorem isChetaevOrthogonal_iff {κ n : ℕ} (g : Fin κ → ℝ → TangentCoord n → ℝ)
    (q v : ℝ → TauCeti.CoordinateSpace n) (t : ℝ) (ν : Fin κ) :
    IsChetaevOrthogonal g q v t ν ↔
      ∀ δq : TauCeti.CoordinateSpace n,
        (∀ μ : Fin κ, chetaevVariation (g μ) t (q t) (v t) δq = 0) →
        ∑ i : Fin n, lagrangianDeriv (g ν) q v t i * δq i = 0 := by
  rfl

/-- Main problem condition for constraints `g₁, …, g_κ` along `(q, v)` at
time `t`: every constraint index `ν` is Chetaev-orthogonal. -/
def SatisfiesMainProblem {κ n : ℕ} (g : Fin κ → ℝ → TangentCoord n → ℝ)
    (q v : ℝ → TauCeti.CoordinateSpace n) (t : ℝ) : Prop :=
  ∀ ν : Fin κ, IsChetaevOrthogonal g q v t ν

/-- Definitional formula for `SatisfiesMainProblem`. -/
theorem satisfiesMainProblem_def {κ n : ℕ} (g : Fin κ → ℝ → TangentCoord n → ℝ)
    (q v : ℝ → TauCeti.CoordinateSpace n) (t : ℝ) :
    SatisfiesMainProblem g q v t = ∀ ν : Fin κ, IsChetaevOrthogonal g q v t ν := by
  rfl

/-- Characterization of `SatisfiesMainProblem`. -/
@[simp, grind =]
theorem satisfiesMainProblem_iff {κ n : ℕ} (g : Fin κ → ℝ → TangentCoord n → ℝ)
    (q v : ℝ → TauCeti.CoordinateSpace n) (t : ℝ) :
    SatisfiesMainProblem g q v t ↔ ∀ ν : Fin κ, IsChetaevOrthogonal g q v t ν := by
  rfl

variable {κ n : ℕ}

/-- Total time derivative `(df/dt)(t, q, v) = ∂f/∂t(t, q) + ∑ j, (∂f/∂qⱼ)(t, q) vⱼ` of a
time-dependent configuration function `f : ℝ → ℝⁿ → ℝ`. -/
noncomputable def totalTimeDeriv (f : ℝ → TauCeti.CoordinateSpace n → ℝ)
    (t : ℝ) (p : TangentCoord n) : ℝ :=
  deriv (fun s ↦ f s p.1) t + ∑ j : Fin n, coordPartial (f t) p.1 j * p.2 j

/-- Definitional formula for `totalTimeDeriv`. -/
theorem totalTimeDeriv_def (f : ℝ → TauCeti.CoordinateSpace n → ℝ) (t : ℝ) :
    totalTimeDeriv f t = fun p : TangentCoord n ↦
      deriv (fun s ↦ f s p.1) t + ∑ j : Fin n, coordPartial (f t) p.1 j * p.2 j := by
  rfl

/-- Evaluation of `totalTimeDeriv` at `(t, p)`. -/
@[simp, grind =]
theorem totalTimeDeriv_apply (f : ℝ → TauCeti.CoordinateSpace n → ℝ)
    (t : ℝ) (p : TangentCoord n) :
    totalTimeDeriv f t p =
      deriv (fun s ↦ f s p.1) t + ∑ j : Fin n, coordPartial (f t) p.1 j * p.2 j := by
  rfl

private theorem velPartial_totalTimeDeriv (f : ℝ → TauCeti.CoordinateSpace n → ℝ)
    (s : ℝ) (x w : TauCeti.CoordinateSpace n) (i : Fin n) :
    velPartial (totalTimeDeriv f) s x w i = coordPartial (f s) x i := by
  let L : TauCeti.CoordinateSpace n →L[ℝ] ℝ :=
    ∑ j : Fin n, coordPartial (f s) x j • innerSL ℝ (EuclideanSpace.single j (1 : ℝ))
  have hL : ∀ u : TauCeti.CoordinateSpace n, L u = ∑ j : Fin n, coordPartial (f s) x j * u j := by
    intro u
    simp [L, EuclideanSpace.inner_single_left, smul_eq_mul]
  have hfd : HasFDerivAt (fun u ↦ totalTimeDeriv f s (x, u)) L w := by
    have hfun : (fun u ↦ totalTimeDeriv f s (x, u)) =
        (fun _ : TauCeti.CoordinateSpace n ↦ deriv (fun τ ↦ f τ x) s) + L := by
      ext u
      simp [totalTimeDeriv_apply, hL]
    rw [hfun]
    simpa only [zero_add] using (hasFDerivAt_const (deriv (fun τ ↦ f τ x) s) w).add L.hasFDerivAt
  rw [velPartial_apply, coordPartial_eq_fderiv, hfd.fderiv]
  simp [hL, PiLp.single_apply, mul_comm]

/-- Vanishing of all Lagrangian derivatives `𝒟ᵢ(df/dt) = 0` for a `C²` holonomic potential `f`
along any differentiable trajectory `q` with velocity `v(t) = q'(t)`. -/
theorem lagrangianDeriv_totalTimeDeriv_eq_zero
    (f : ℝ → TauCeti.CoordinateSpace n → ℝ)
    (q v : ℝ → TauCeti.CoordinateSpace n) (t : ℝ)
    (hf : ContDiff ℝ 2 (Function.uncurry f)) (hq : HasDerivAt q (v t) t)
    (i : Fin n) :
    lagrangianDeriv (totalTimeDeriv f) q v t i = 0 := by
  let F : ℝ × TauCeti.CoordinateSpace n → ℝ := Function.uncurry f
  let e : Fin n → ℝ × TauCeti.CoordinateSpace n := fun k ↦ (0, EuclideanSpace.single k 1)
  have hF_diff : Differentiable ℝ F := hf.differentiable two_ne_zero
  have hcoord : ∀ (k : Fin n) (s : ℝ) (x : TauCeti.CoordinateSpace n),
      coordPartial (f s) x k = fderiv ℝ F (s, x) (e k) := by
    intro k s x
    have hcomp : HasFDerivAt (f s)
        ((fderiv ℝ F (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ (TauCeti.CoordinateSpace n))) x :=
      (hF_diff (s, x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right s x)
    rw [coordPartial_eq_fderiv, hcomp.fderiv]
    rfl
  have hfdF_diff : Differentiable ℝ (fderiv ℝ F) :=
    (hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have hvel_eq : (fun s ↦ velPartial (totalTimeDeriv f) s (q s) (v s) i) =
      fun s ↦ fderiv ℝ F (s, q s) (e i) := by
    ext s
    rw [velPartial_totalTimeDeriv, hcoord i s (q s)]
  have hcurve : HasDerivAt (fun s ↦ (s, q s)) (1, v t) t :=
    (hasDerivAt_id t).prodMk hq
  have hderiv_vel : HasDerivAt (fun s ↦ velPartial (totalTimeDeriv f) s (q s) (v s) i)
      (fderiv ℝ (fderiv ℝ F) (t, q t) (1, v t) (e i)) t := by
    rw [hvel_eq]
    have h1 := (hfdF_diff (t, q t)).hasFDerivAt.clm_apply (hasFDerivAt_const (e i) (t, q t))
    have hd := h1.comp_hasDerivAt t hcurve
    change HasDerivAt (fun s ↦ fderiv ℝ F (s, q s) (e i))
      ((fderiv ℝ F (t, q t)) 0 + (fderiv ℝ (fderiv ℝ F) (t, q t) (1, v t)) (e i)) t at hd
    rwa [map_zero, zero_add] at hd
  have htot_eq : ∀ x : TauCeti.CoordinateSpace n,
      totalTimeDeriv f t (x, v t) = fderiv ℝ F (t, x) (1, v t) := by
    intro x
    have ht_deriv : HasDerivAt (fun s ↦ f s x) (fderiv ℝ F (t, x) (1, 0)) t := by
      have hc := HasFDerivAt.comp t (hF_diff (t, x)).hasFDerivAt
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x)
      exact hc.hasDerivAt
    have hsum_v : ∑ j : Fin n, v t j • EuclideanSpace.single j (1 : ℝ) = v t := by
      simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (v t)
    rw [totalTimeDeriv_apply]
    dsimp only
    rw [ht_deriv.deriv]
    have hsum_eq : ∑ j : Fin n, coordPartial (f t) x j * v t j = fderiv ℝ F (t, x) (0, v t) := by
      simp_rw [hcoord _ t x, mul_comm _ (v t _), ← smul_eq_mul, ← map_smul, ← map_sum]
      congr 1
      ext
      · rw [Prod.fst_sum]
        simp [e]
      · rw [Prod.snd_sum]
        simp only [Prod.smul_snd, e]
        rw [hsum_v]
    rw [hsum_eq, ← map_add]
    congr 1
    ext <;> simp
  have hpos_val : posPartial (totalTimeDeriv f) t (q t) (v t) i =
      fderiv ℝ (fderiv ℝ F) (t, q t) (e i) (1, v t) := by
    rw [posPartial_apply, coordPartial_eq_fderiv]
    have hfun : (fun x ↦ totalTimeDeriv f t (x, v t)) =
        fun x ↦ fderiv ℝ F (t, x) (1, v t) := funext htot_eq
    rw [hfun]
    have hcomp : HasFDerivAt (fun x : TauCeti.CoordinateSpace n ↦ fderiv ℝ F (t, x) (1, v t))
        _ (q t) :=
      ((hfdF_diff (t, q t)).hasFDerivAt.clm_apply
        (hasFDerivAt_const (1, v t) (t, q t))).comp (q t) (hasFDerivAt_prodMk_right t (q t))
    rw [hcomp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, add_apply, zero_apply, map_zero,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.inr_apply, zero_add]
    rfl
  rw [lagrangianDeriv_apply, hderiv_vel.deriv, hpos_val,
    (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq (1, v t) (e i), sub_self]

/-- Exact constraints `g_ν = df_ν/dt` with `f_ν ∈ C²` satisfy the main problem identically along
any differentiable trajectory `q` with `v(t) = q'(t)`. -/
theorem exact_constraint_satisfies_main_problem (g : Fin κ → ℝ → TangentCoord n → ℝ)
    (f : Fin κ → ℝ → TauCeti.CoordinateSpace n → ℝ)
    (q v : ℝ → TauCeti.CoordinateSpace n) (t : ℝ)
    (hf : ∀ ν : Fin κ, ContDiff ℝ 2 (Function.uncurry (f ν)))
    (hq : HasDerivAt q (v t) t)
    (hg : ∀ (ν : Fin κ) s p, g ν s p = totalTimeDeriv (f ν) s p) :
    SatisfiesMainProblem g q v t := by
  intro ν δq _
  have hg_eq : g ν = totalTimeDeriv (f ν) := funext fun s ↦ funext fun p ↦ hg ν s p
  rw [hg_eq]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [lagrangianDeriv_totalTimeDeriv_eq_zero (f ν) q v t (hf ν) hq i, zero_mul]

private theorem lagrangianDeriv_congr_nhds {g₁ g₂ : ℝ → TangentCoord n → ℝ}
    {q v : ℝ → TauCeti.CoordinateSpace n} {t : ℝ}
    (hq : ContinuousAt q t) (hv : ContinuousAt v t)
    (hrel : ∀ᶠ p : ℝ × TangentCoord n in 𝓝 (t, (q t, v t)), g₁ p.1 p.2 = g₂ p.1 p.2)
    (i : Fin n) :
    lagrangianDeriv g₁ q v t i = lagrangianDeriv g₂ q v t i := by
  obtain ⟨U, hU_sub, hU_open, hU_mem⟩ := eventually_nhds_iff.1 hrel
  have hpos_eq : posPartial g₁ t (q t) (v t) i = posPartial g₂ t (q t) (v t) i := by
    have hcont : ContinuousAt (fun x : TauCeti.CoordinateSpace n ↦ (t, (x, v t))) (q t) :=
      continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)
    have hev : (fun x ↦ g₁ t (x, v t)) =ᶠ[𝓝 (q t)] fun x ↦ g₂ t (x, v t) :=
      (hcont.tendsto.eventually hrel).mono fun x hx ↦ hx
    rw [posPartial_apply, posPartial_apply, coordPartial_apply, coordPartial_apply]
    exact (hev.coordinateDeriv [i]).eq_of_nhds
  have hvel_eq : deriv (fun s ↦ velPartial g₁ s (q s) (v s) i) t =
      deriv (fun s ↦ velPartial g₂ s (q s) (v s) i) t := by
    have hcont_s : ContinuousAt (fun s : ℝ ↦ (s, (q s, v s))) t :=
      continuousAt_id.prodMk (hq.prodMk hv)
    have hs_U : ∀ᶠ s in 𝓝 t, (s, (q s, v s)) ∈ U :=
      hcont_s.tendsto.eventually (hU_open.mem_nhds hU_mem)
    have hev : (fun s ↦ velPartial g₁ s (q s) (v s) i) =ᶠ[𝓝 t]
        fun s ↦ velPartial g₂ s (q s) (v s) i := by
      filter_upwards [hs_U] with s hs
      have hcont_w : ContinuousAt (fun w : TauCeti.CoordinateSpace n ↦ (s, (q s, w))) (v s) :=
        continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)
      have hw : (fun w ↦ g₁ s (q s, w)) =ᶠ[𝓝 (v s)] fun w ↦ g₂ s (q s, w) :=
        (hcont_w.tendsto.eventually (hU_open.mem_nhds hs)).mono fun w hw ↦ hU_sub _ hw
      rw [velPartial_apply, velPartial_apply, coordPartial_apply, coordPartial_apply]
      exact (hw.coordinateDeriv [i]).eq_of_nhds
    exact hev.deriv_eq
  rw [lagrangianDeriv_apply, lagrangianDeriv_apply, hpos_eq, hvel_eq]

/-- Full integrating-factor identity both on and off the constraint zero locus: if `φ` is `C¹`,
`f` is `C²`, and `φ(t, q) g(t, q, v) = (df/dt)(t, q, v)` near `(t, q(t), v(t))` with
`v(t) = q'(t)`, then
`φ(t, q(t)) 𝒟ᵢ g(q, v)(t) = - d/dt(φ(s, q(s)))(t) ∂g/∂vᵢ + ∂φ/∂qᵢ g(t, q(t), v(t))`. -/
theorem mul_lagrangianDeriv_of_integratingFactor
    (φ f : ℝ → TauCeti.CoordinateSpace n → ℝ) (g : ℝ → TangentCoord n → ℝ)
    (q v : ℝ → TauCeti.CoordinateSpace n) (t : ℝ) (i : Fin n)
    (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hq : HasDerivAt q (v t) t) (hv : ContinuousAt v t)
    (hvel : DifferentiableAt ℝ (fun s ↦ velPartial g s (q s) (v s) i) t)
    (hgpos : DifferentiableAt ℝ (fun x ↦ g t (x, v t)) (q t))
    (hrel : ∀ᶠ p : ℝ × TangentCoord n in 𝓝 (t, (q t, v t)),
      φ p.1 p.2.1 * g p.1 p.2 = totalTimeDeriv f p.1 p.2) :
    φ t (q t) * lagrangianDeriv g q v t i =
      - deriv (fun s ↦ φ s (q s)) t * velPartial g t (q t) (v t) i +
        coordPartial (φ t) (q t) i * g t (q t, v t) := by
  let g_tilde : ℝ → TangentCoord n → ℝ := fun s p ↦ φ s p.1 * g s p
  have hcongr : lagrangianDeriv g_tilde q v t i = lagrangianDeriv (totalTimeDeriv f) q v t i :=
    lagrangianDeriv_congr_nhds hq.continuousAt hv hrel i
  have hzero : lagrangianDeriv g_tilde q v t i = 0 :=
    hcongr.trans (lagrangianDeriv_totalTimeDeriv_eq_zero f q v t hf hq i)
  have hφ_diff : Differentiable ℝ (Function.uncurry φ) := hφ.differentiable one_ne_zero
  have hcurve : DifferentiableAt ℝ (fun s : ℝ ↦ (s, q s)) t :=
    differentiableAt_id.prodMk hq.differentiableAt
  have hφ_curve : DifferentiableAt ℝ (fun s ↦ φ s (q s)) t :=
    (hφ_diff (t, q t)).comp (f := fun s : ℝ ↦ (s, q s)) t hcurve
  have hpos_map : DifferentiableAt ℝ (fun x : TauCeti.CoordinateSpace n ↦ (t, x)) (q t) :=
    (differentiableAt_const t).prodMk differentiableAt_id
  have hφ_pos : DifferentiableAt ℝ (φ t) (q t) :=
    (hφ_diff (t, q t)).comp (q t) hpos_map
  have hvel_tilde : (fun s ↦ velPartial g_tilde s (q s) (v s) i) =
      fun s ↦ φ s (q s) * velPartial g s (q s) (v s) i := by
    ext s
    rw [velPartial_apply, velPartial_apply]
    exact coordPartial_const_smul (φ s (q s)) (fun w ↦ g s (q s, w)) (v s) i
  have hpos_tilde : posPartial g_tilde t (q t) (v t) i =
      φ t (q t) * posPartial g t (q t) (v t) i +
        coordPartial (φ t) (q t) i * g t (q t, v t) := by
    rw [posPartial_apply, posPartial_apply]
    exact coordPartial_mul hφ_pos hgpos i
  have hdm : deriv (fun s ↦ φ s (q s) * velPartial g s (q s) (v s) i) t =
      deriv (fun s ↦ φ s (q s)) t * velPartial g t (q t) (v t) i +
        φ t (q t) * deriv (fun s ↦ velPartial g s (q s) (v s) i) t :=
    deriv_mul hφ_curve hvel
  rw [lagrangianDeriv_apply, hvel_tilde, hdm, hpos_tilde] at hzero
  rw [lagrangianDeriv_apply]
  linarith

/-- Integrating-factor derivative identity on the constraint locus `g(t, q(t), v(t)) = 0`: `φ(t,
q(t)) 𝒟ᵢ g(q, v)(t) = - d/dt(φ(s, q(s)))(t) ∂g/∂vᵢ(t, q(t), v(t))`. -/
theorem integrating_factor_deriv_identity (φ f : ℝ → TauCeti.CoordinateSpace n → ℝ)
    (g : ℝ → TangentCoord n → ℝ) (q v : ℝ → TauCeti.CoordinateSpace n) (t : ℝ) (i : Fin n)
    (hφ : ContDiff ℝ 1 (Function.uncurry φ)) (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hq : HasDerivAt q (v t) t) (hv : ContinuousAt v t)
    (hvel : DifferentiableAt ℝ (fun s ↦ velPartial g s (q s) (v s) i) t)
    (hgpos : DifferentiableAt ℝ (fun x ↦ g t (x, v t)) (q t))
    (hrel : ∀ᶠ p : ℝ × TangentCoord n in 𝓝 (t, (q t, v t)),
      φ p.1 p.2.1 * g p.1 p.2 = totalTimeDeriv f p.1 p.2)
    (hloc : g t (q t, v t) = 0) :
    φ t (q t) * lagrangianDeriv g q v t i =
      - deriv (fun s ↦ φ s (q s)) t * velPartial g t (q t) (v t) i := by
  have h := mul_lagrangianDeriv_of_integratingFactor φ f g q v t i hφ hf hq hv hvel hgpos hrel
  rwa [hloc, mul_zero, add_zero] at h

/-- Constraints admitting nonvanishing `C¹` integrating factors `φ_ν` with `φ_ν g_ν = df_ν/dt`
satisfy the main problem along the constraint zero locus `g_ν(t, q(t), v(t)) = 0`. -/
theorem integrating_factor_satisfies_main_problem (g : Fin κ → ℝ → TangentCoord n → ℝ)
    (φ f : Fin κ → ℝ → TauCeti.CoordinateSpace n → ℝ)
    (q v : ℝ → TauCeti.CoordinateSpace n) (t : ℝ)
    (hφ : ∀ ν : Fin κ, ContDiff ℝ 1 (Function.uncurry (φ ν)))
    (hf : ∀ ν : Fin κ, ContDiff ℝ 2 (Function.uncurry (f ν)))
    (hq : HasDerivAt q (v t) t) (hv : ContinuousAt v t)
    (hvel : ∀ (ν : Fin κ) (i : Fin n),
      DifferentiableAt ℝ (fun s ↦ velPartial (g ν) s (q s) (v s) i) t)
    (hgpos : ∀ ν : Fin κ, DifferentiableAt ℝ (fun x ↦ g ν t (x, v t)) (q t))
    (hrel : ∀ ν : Fin κ, ∀ᶠ p : ℝ × TangentCoord n in 𝓝 (t, (q t, v t)),
      φ ν p.1 p.2.1 * g ν p.1 p.2 = totalTimeDeriv (f ν) p.1 p.2)
    (hloc : ∀ ν : Fin κ, g ν t (q t, v t) = 0)
    (hφne : ∀ ν : Fin κ, φ ν t (q t) ≠ 0) :
    SatisfiesMainProblem g q v t := by
  intro ν δq hδq
  have hmul : φ ν t (q t) * ∑ i : Fin n, lagrangianDeriv (g ν) q v t i * δq i = 0 := by
    rw [Finset.mul_sum]
    have hterm : ∑ i : Fin n, φ ν t (q t) * (lagrangianDeriv (g ν) q v t i * δq i) =
        - deriv (fun s ↦ φ ν s (q s)) t * chetaevVariation (g ν) t (q t) (v t) δq := by
      rw [chetaevVariation_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi := integrating_factor_deriv_identity (φ ν) (f ν) (g ν) q v t i
        (hφ ν) (hf ν) hq hv (hvel ν i) (hgpos ν) (hrel ν) (hloc ν)
      calc φ ν t (q t) * (lagrangianDeriv (g ν) q v t i * δq i)
          = (φ ν t (q t) * lagrangianDeriv (g ν) q v t i) * δq i := by ring
        _ = (- deriv (fun s ↦ φ ν s (q s)) t * velPartial (g ν) t (q t) (v t) i) * δq i := by
            rw [hi]
        _ = - deriv (fun s ↦ φ ν s (q s)) t * (velPartial (g ν) t (q t) (v t) i * δq i) := by
            ring
    rw [hterm, hδq ν, mul_zero]
  exact (mul_eq_zero.mp hmul).resolve_left (hφne ν)

/-- **Proposition 1**: for fixed `ν`, Chetaev orthogonality
`∑ᵢ 𝒟ᵢ g_ν(q, v)(t) δqᵢ = 0` holds for all Chetaev-admissible virtual displacements `δq` if and
only if `𝒟ᵢ g_ν` is a linear combination `∑_μ ϱ_μ^(ν) ∂g_μ/∂vᵢ` of the constraint velocity
gradients. -/
theorem prop1_multiplier_characterization (g : Fin κ → ℝ → TangentCoord n → ℝ)
    (q v : ℝ → TauCeti.CoordinateSpace n) (t : ℝ) (ν : Fin κ) :
    IsChetaevOrthogonal g q v t ν ↔
      ∃ ρ : Fin κ → ℝ, ∀ i : Fin n,
        lagrangianDeriv (g ν) q v t i = ∑ μ : Fin κ, ρ μ * velPartial (g μ) t (q t) (v t) i := by
  rw [isChetaevOrthogonal_iff]
  exact dalembert_lagrange_multipliers (g ν) g q v t

/-- **Proposition 1 (uniqueness under `\label{gind}`)**: when the velocity gradients
`(∂g_μ/∂v)(t, q(t), v(t))` have full rank `κ` (linear independence), the multiplier tuple
`ρ : Fin κ → ℝ` in Proposition 1 is uniquely determined. -/
theorem prop1_unique_multipliers (g : Fin κ → ℝ → TangentCoord n → ℝ)
    (q v : ℝ → TauCeti.CoordinateSpace n) (t : ℝ) (ν : Fin κ)
    (hb : LinearIndependent ℝ (fun μ : Fin κ ↦ WithLp.toLp 2 (velPartial (g μ) t (q t) (v t))))
    (horth : IsChetaevOrthogonal g q v t ν) :
    ∃! ρ : Fin κ → ℝ, ∀ i : Fin n,
      lagrangianDeriv (g ν) q v t i = ∑ μ : Fin κ, ρ μ * velPartial (g μ) t (q t) (v t) i := by
  let b : Fin κ → TauCeti.CoordinateSpace n :=
    fun μ ↦ WithLp.toLp 2 (velPartial (g μ) t (q t) (v t))
  let d : TauCeti.CoordinateSpace n := WithLp.toLp 2 (lagrangianDeriv (g ν) q v t)
  have hd : ∀ δq : TauCeti.CoordinateSpace n,
      (∀ μ : Fin κ, inner ℝ (b μ) δq = 0) → inner ℝ d δq = 0 := by
    intro δq hδq
    have h1 : ∀ μ : Fin κ, chetaevVariation (g μ) t (q t) (v t) δq = 0 := fun μ ↦ by
      simpa only [b, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.toLp_apply,
        chetaevVariation_apply, mul_comm] using hδq μ
    simpa only [d, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.toLp_apply,
      mul_comm] using horth δq h1
  obtain ⟨ρ, hρ, huniq⟩ := existsUnique_multipliers_of_linearIndependent b d hb hd
  have hiff : ∀ σ : Fin κ → ℝ,
      (∀ i : Fin n, lagrangianDeriv (g ν) q v t i =
        ∑ μ : Fin κ, σ μ * velPartial (g μ) t (q t) (v t) i) ↔
      ∑ μ : Fin κ, σ μ • b μ = d := fun σ ↦ by
    rw [PiLp.ext_iff]
    simp [b, d, eq_comm]
  exact ⟨ρ, (hiff ρ).2 hρ, fun σ hσ ↦ huniq σ ((hiff σ).1 hσ)⟩

/-- Explicit Proposition 1 multipliers for exact constraints `g_ν = totalTimeDeriv f_ν`:
`ρ_μ^(ν) = 0` for all `μ`. -/
theorem exact_multipliers_zero (g : Fin κ → ℝ → TangentCoord n → ℝ)
    (f : ℝ → TauCeti.CoordinateSpace n → ℝ)
    (q v : ℝ → TauCeti.CoordinateSpace n) (t : ℝ) (ν : Fin κ)
    (hf : ContDiff ℝ 2 (Function.uncurry f)) (hq : HasDerivAt q (v t) t)
    (hg : ∀ s p, g ν s p = totalTimeDeriv f s p) (i : Fin n) :
    lagrangianDeriv (g ν) q v t i =
      ∑ μ : Fin κ, (0 : ℝ) * velPartial (g μ) t (q t) (v t) i := by
  have hg_eq : g ν = totalTimeDeriv f := funext fun s ↦ funext fun p ↦ hg s p
  rw [hg_eq, lagrangianDeriv_totalTimeDeriv_eq_zero f q v t hf hq i]
  simp

/-- Explicit Proposition 1 multipliers for a constraint `g_ν` with time-dependent integrating
factor `φ_ν` (`φ_ν(t, q(t)) ≠ 0`, `g_ν(t, q(t), v(t)) = 0`):
`ρ_μ^(ν) = - δ_{μ,ν} (dφ_ν/dt) / φ_ν`. -/
theorem integrating_factor_multipliers_formula
    (g : Fin κ → ℝ → TangentCoord n → ℝ)
    (φ f : ℝ → TauCeti.CoordinateSpace n → ℝ)
    (q v : ℝ → TauCeti.CoordinateSpace n) (t : ℝ) (ν : Fin κ)
    (hφ : ContDiff ℝ 1 (Function.uncurry φ)) (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hq : HasDerivAt q (v t) t) (hv : ContinuousAt v t)
    (hvel : ∀ i : Fin n, DifferentiableAt ℝ (fun s ↦ velPartial (g ν) s (q s) (v s) i) t)
    (hgpos : DifferentiableAt ℝ (fun x ↦ g ν t (x, v t)) (q t))
    (hrel : ∀ᶠ p : ℝ × TangentCoord n in 𝓝 (t, (q t, v t)),
      φ p.1 p.2.1 * g ν p.1 p.2 = totalTimeDeriv f p.1 p.2)
    (hloc : g ν t (q t, v t) = 0) (hφne : φ t (q t) ≠ 0) (i : Fin n) :
    lagrangianDeriv (g ν) q v t i =
      ∑ μ : Fin κ,
        (if μ = ν then - deriv (fun s ↦ φ s (q s)) t / φ t (q t) else 0) *
          velPartial (g μ) t (q t) (v t) i := by
  classical
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hid := integrating_factor_deriv_identity φ f (g ν) q v t i hφ hf hq hv (hvel i) hgpos
    hrel hloc
  calc lagrangianDeriv (g ν) q v t i
      = (φ t (q t))⁻¹ * (φ t (q t) * lagrangianDeriv (g ν) q v t i) := by
          rw [← mul_assoc, inv_mul_cancel₀ hφne, one_mul]
    _ = (φ t (q t))⁻¹ * (- deriv (fun s ↦ φ s (q s)) t * velPartial (g ν) t (q t) (v t) i) := by
          rw [hid]
    _ = - deriv (fun s ↦ φ s (q s)) t / φ t (q t) * velPartial (g ν) t (q t) (v t) i := by
          ring

/-- Autonomous integrating-factor multiplier formula (Section 2.2, second bullet): for a
time-independent `C¹` integrating factor `Φ : ℝⁿ → ℝ` (`Φ(q(t)) ≠ 0`) with `Φ g_ν = df/dt` on
`g_ν(t, q(t), v(t)) = 0` and `q'(t) = v(t)`,
`ρ_μ^(ν) = - δ_{μ,ν} (1 / Φ(q(t))) ∑_j (∂Φ/∂q_j)(q(t)) v_j(t)`. -/
theorem autonomous_integrating_factor_multipliers_formula
    (g : Fin κ → ℝ → TangentCoord n → ℝ)
    (Φ : TauCeti.CoordinateSpace n → ℝ) (f : ℝ → TauCeti.CoordinateSpace n → ℝ)
    (q v : ℝ → TauCeti.CoordinateSpace n) (t : ℝ) (ν : Fin κ)
    (hΦ : ContDiff ℝ 1 Φ) (hf : ContDiff ℝ 2 (Function.uncurry f))
    (hq : HasDerivAt q (v t) t) (hv : ContinuousAt v t)
    (hvel : ∀ i : Fin n, DifferentiableAt ℝ (fun s ↦ velPartial (g ν) s (q s) (v s) i) t)
    (hgpos : DifferentiableAt ℝ (fun x ↦ g ν t (x, v t)) (q t))
    (hrel : ∀ᶠ p : ℝ × TangentCoord n in 𝓝 (t, (q t, v t)),
      Φ p.2.1 * g ν p.1 p.2 = totalTimeDeriv f p.1 p.2)
    (hloc : g ν t (q t, v t) = 0) (hΦne : Φ (q t) ≠ 0) (i : Fin n) :
    lagrangianDeriv (g ν) q v t i =
      ∑ μ : Fin κ,
        (if μ = ν then
          - (1 / Φ (q t)) * ∑ j : Fin n, coordPartial Φ (q t) j * v t j else 0) *
          velPartial (g μ) t (q t) (v t) i := by
  have hΦ_unc : ContDiff ℝ 1 (Function.uncurry fun _ : ℝ ↦ Φ) :=
    hΦ.comp contDiff_snd
  have hchain : deriv (fun s ↦ Φ (q s)) t = ∑ j : Fin n, coordPartial Φ (q t) j * v t j := by
    have hd : HasDerivAt (fun s ↦ Φ (q s)) (fderiv ℝ Φ (q t) (v t)) t :=
      ((hΦ.differentiable one_ne_zero) (q t)).hasFDerivAt.comp_hasDerivAt t hq
    rw [hd.deriv]
    have hv_exp : v t = ∑ j : Fin n, v t j • EuclideanSpace.single j (1 : ℝ) := by
      simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (v t)).symm
    conv_lhs => rw [hv_exp, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm, coordPartial_eq_fderiv]
  rw [integrating_factor_multipliers_formula g (fun _ ↦ Φ) f q v t ν hΦ_unc hf hq hv hvel hgpos
    hrel hloc hΦne i]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  by_cases hμ : μ = ν
  · subst hμ
    simp only [↓reduceIte, hchain]
    ring
  · simp [hμ]

end MultipliersAndIntegrability

end Papers.arxiv_2602_03869
