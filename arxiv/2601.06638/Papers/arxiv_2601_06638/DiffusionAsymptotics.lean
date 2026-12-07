module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan J. Segura, "A Conservative Log-Size
   Master Equation for Fragmentation PBEs: Jump Transport, Drift--Diffusion Asymptotics, and PSD
   Inference", arXiv:2601.06638 (v2), https://arxiv.org/abs/2601.06638. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.StationaryFokkerPlanck
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Papers.arxiv_2601_06638.LogJumpTransport

/-!
# Diffusive (Small-Jump) Limit and Drift--Diffusion Asymptotics in Log-Size

This module formalizes Section 6 and Appendix A of Juan J. Segura,
*"A Conservative Log-Size Master Equation for Fragmentation PBEs: Jump Transport,
Drift--Diffusion Asymptotics, and PSD Inference"* (`arXiv:2601.06638v2`).

## Main declarations

- `Papers.arxiv_2601_06638.jumpMoment` and
  `Papers.arxiv_2601_06638.jumpMoment_zero`:
  moments `m_n = \int_0^\infty u^n K(u) \mathrm{d}u` of the log-size jump kernel
  (`\eqref{eq:moments}`).
- `Papers.arxiv_2601_06638.kramersMoyalSecondOrderOp`, `Papers.arxiv_2601_06638.fpDrift`,
  `Papers.arxiv_2601_06638.fpDiffusion`, `Papers.arxiv_2601_06638.fokkerPlanckOp`,
  `Papers.arxiv_2601_06638.fokkerPlanckOp_eq_fokkerPlanckAdjoint`, and
  `Papers.arxiv_2601_06638.fokkerPlanckOp_eq_kramersMoyalSecondOrderOp`:
  second-order Kramers--Moyal expansion (`\eqref{eq:FP-raw}`), conservative Fokker--Planck
  operator (`\eqref{eq:FP}`) defined via `ProbabilityTheory.fokkerPlanckAdjoint`, and their
  exact algebraic equivalence.
- `Papers.arxiv_2601_06638.secondOrderJumpExpansion`,
  `Papers.arxiv_2601_06638.secondOrderTaylor_logMasterRhs_eq_fokkerPlanckOp`,
  `Papers.arxiv_2601_06638.abs_logMasterRhs_sub_fokkerPlanckOp_le_thirdMoment`,
  `Papers.arxiv_2601_06638.abs_sub_secondOrderJumpExpansion_le_of_contDiff`, and
  `Papers.arxiv_2601_06638.abs_logMasterRhs_sub_fokkerPlanckOp_le_of_contDiff`:
  cancellation of the loss term under `m_0 = 1` and quantitative `\mathcal{O}(m_3)`
  Kramers--Moyal error bounds proved directly from `C^3` Taylor remainder estimates.
- `Papers.arxiv_2601_06638.expFamilyDaughter`, `Papers.arxiv_2601_06638.expJumpKernel`,
  `Papers.arxiv_2601_06638.jumpMoment_expJumpKernel_nat`,
  `Papers.arxiv_2601_06638.jumpMoment_expJumpKernel_one`,
  `Papers.arxiv_2601_06638.jumpMoment_expJumpKernel_two`,
  `Papers.arxiv_2601_06638.jumpMoment_expJumpKernel_three`,
  `Papers.arxiv_2601_06638.abs_logMasterRhs_sub_fokkerPlanckOp_expJumpKernel_le`, and
  `Papers.arxiv_2601_06638.kramersMoyal_expJumpKernel_witness`:
  worked moments `m_1 = 1 / \beta`, `m_2 = 2 / \beta^2`, `m_3 = 6 / \beta^3`, small-jump
  `\mathcal{O}(\beta^{-3})` asymptotic bound, and an unconditional concrete witness for the
  Appendix A exponential-jump family `B(z) = \beta z^{\beta - 1}`,
  `K(u) = \beta \mathrm{e}^{-\beta u}`.

## Source correspondence

- Section 6 (compiled `.tex` lines 258–284, `\eqref{eq:moments}`–`\eqref{eq:FP}`)
- Appendix A (compiled `.tex` lines 480–482)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_06638

open MeasureTheory Set

/-! ### Section 6: Diffusive (small-jump) limit: drift--diffusion transport in log-size -/

/-- The `n`-th moment `m_n = \int_0^\infty u^n K(u) \mathrm{d}u` of the log-size jump kernel `K`
(`\eqref{eq:moments}`). -/
noncomputable def jumpMoment (K : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ u in Ioi 0, u ^ n * K u

theorem jumpMoment_def (K : ℝ → ℝ) (n : ℕ) :
    jumpMoment K n = ∫ u in Ioi 0, u ^ n * K u := by rfl

@[simp, grind =]
theorem jumpMoment_apply (K : ℝ → ℝ) (n : ℕ) :
    jumpMoment K n = ∫ u in Ioi 0, u ^ n * K u := by rfl

/-- Zeroth jump-kernel moment `m_0 = \int_0^\infty K(u) \mathrm{d}u`. -/
theorem jumpMoment_zero (K : ℝ → ℝ) :
    jumpMoment K 0 = ∫ u in Ioi 0, K u := by
  simp only [jumpMoment_apply, pow_zero, one_mul]

/-- Second-order Kramers--Moyal drift--diffusion operator
`m_1 \partial_\xi(\lambda p) + (m_2 / 2) \partial_{\xi\xi}(\lambda p)` (`\eqref{eq:FP-raw}`). -/
noncomputable def kramersMoyalSecondOrderOp (m₁ m₂ : ℝ) (lam p : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  m₁ * deriv (fun η ↦ lam η * p η) ξ +
    (m₂ / 2) * deriv (deriv (fun η ↦ lam η * p η)) ξ

theorem kramersMoyalSecondOrderOp_def (m₁ m₂ : ℝ) (lam p : ℝ → ℝ) :
    kramersMoyalSecondOrderOp m₁ m₂ lam p =
      fun ξ ↦ m₁ * deriv (fun η ↦ lam η * p η) ξ +
        (m₂ / 2) * deriv (deriv (fun η ↦ lam η * p η)) ξ := by rfl

@[simp, grind =]
theorem kramersMoyalSecondOrderOp_apply (m₁ m₂ : ℝ) (lam p : ℝ → ℝ) (ξ : ℝ) :
    kramersMoyalSecondOrderOp m₁ m₂ lam p ξ =
      m₁ * deriv (fun η ↦ lam η * p η) ξ +
        (m₂ / 2) * deriv (deriv (fun η ↦ lam η * p η)) ξ := by rfl

/-- Effective Fokker--Planck drift coefficient `A(\xi) = -m_1 \lambda(\xi)` in log-size space
(`\eqref{eq:FP}`). -/
def fpDrift (m₁ : ℝ) (lam : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  -m₁ * lam ξ

theorem fpDrift_def (m₁ : ℝ) (lam : ℝ → ℝ) :
    fpDrift m₁ lam = fun ξ ↦ -m₁ * lam ξ := by rfl

@[simp, grind =]
theorem fpDrift_apply (m₁ : ℝ) (lam : ℝ → ℝ) (ξ : ℝ) :
    fpDrift m₁ lam ξ = -m₁ * lam ξ := by rfl

/-- Effective Fokker--Planck diffusivity `D(\xi) = (m_2 / 2) \lambda(\xi)` in log-size space
(`\eqref{eq:FP}`). -/
noncomputable def fpDiffusion (m₂ : ℝ) (lam : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  (m₂ / 2) * lam ξ

theorem fpDiffusion_def (m₂ : ℝ) (lam : ℝ → ℝ) :
    fpDiffusion m₂ lam = fun ξ ↦ (m₂ / 2) * lam ξ := by rfl

@[simp, grind =]
theorem fpDiffusion_apply (m₂ : ℝ) (lam : ℝ → ℝ) (ξ : ℝ) :
    fpDiffusion m₂ lam ξ = (m₂ / 2) * lam ξ := by rfl

/-- Conservative Fokker--Planck operator
`-\partial_\xi(A(\xi) p(\xi)) + \partial_{\xi\xi}(D(\xi) p(\xi))` (`\eqref{eq:FP}`), defined via
the canonical one-dimensional Fokker--Planck adjoint `ProbabilityTheory.fokkerPlanckAdjoint`. -/
noncomputable def fokkerPlanckOp (A D p : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  ProbabilityTheory.fokkerPlanckAdjoint A (fun η ↦ 2 * D η) p ξ

theorem fokkerPlanckOp_def (A D p : ℝ → ℝ) :
    fokkerPlanckOp A D p = ProbabilityTheory.fokkerPlanckAdjoint A (fun η ↦ 2 * D η) p := by
  rfl

@[simp, grind =]
theorem fokkerPlanckOp_apply (A D p : ℝ → ℝ) (ξ : ℝ) :
    fokkerPlanckOp A D p ξ =
      -deriv (fun η ↦ A η * p η) ξ + deriv (deriv (fun η ↦ D η * p η)) ξ := by
  rw [fokkerPlanckOp, ProbabilityTheory.fokkerPlanckAdjoint_apply]
  have hmul : (fun η ↦ (2 * D η) * p η) = fun η ↦ 2 * (D η * p η) := by
    ext η
    ring
  have hd1 : deriv (fun η ↦ 2 * (D η * p η)) = fun η ↦ 2 * deriv (fun ζ ↦ D ζ * p ζ) η := by
    ext η
    exact deriv_const_mul_field 2
  rw [hmul, hd1, deriv_const_mul_field 2]
  ring

/-- Explicit bridge identifying `fokkerPlanckOp A D p \xi` with
`ProbabilityTheory.fokkerPlanckAdjoint A (fun \eta \mapsto 2 * D \eta) p \xi`. -/
theorem fokkerPlanckOp_eq_fokkerPlanckAdjoint (A D p : ℝ → ℝ) (ξ : ℝ) :
    fokkerPlanckOp A D p ξ = ProbabilityTheory.fokkerPlanckAdjoint A (fun η ↦ 2 * D η) p ξ := by
  rfl

/-- Exact algebraic equivalence between the conservative Fokker--Planck form `\eqref{eq:FP}` with
`A(\xi) = -m_1 \lambda(\xi)`, `D(\xi) = (m_2 / 2)\lambda(\xi)` and the raw Kramers--Moyal
second-order expansion `\eqref{eq:FP-raw}`. -/
theorem fokkerPlanckOp_eq_kramersMoyalSecondOrderOp (m₁ m₂ : ℝ) (lam p : ℝ → ℝ) (ξ : ℝ) :
    fokkerPlanckOp (fpDrift m₁ lam) (fpDiffusion m₂ lam) p ξ =
      kramersMoyalSecondOrderOp m₁ m₂ lam p ξ := by
  simp only [fokkerPlanckOp_apply, fpDrift_apply, fpDiffusion_apply,
    kramersMoyalSecondOrderOp_apply]
  have hA : (fun η ↦ -m₁ * lam η * p η) = fun η ↦ (-m₁) * (lam η * p η) := by
    ext η
    ring
  have hD : (fun η ↦ m₂ / 2 * lam η * p η) = fun η ↦ (m₂ / 2) * (lam η * p η) := by
    ext η
    ring
  have hD' : deriv (fun η ↦ (m₂ / 2) * (lam η * p η)) =
      fun η ↦ (m₂ / 2) * deriv (fun ζ ↦ lam ζ * p ζ) η := by
    ext η
    exact deriv_const_mul_field (m₂ / 2)
  rw [hA, deriv_const_mul_field (-m₁), hD, hD', deriv_const_mul_field (m₂ / 2)]
  ring

/-- Second-order Taylor expansion in jump length `u` of `q(\xi + u) = \lambda(\xi + u) p(\xi + u)`
around `u = 0`. -/
noncomputable def secondOrderJumpExpansion (lam p : ℝ → ℝ) (ξ u : ℝ) : ℝ :=
  lam ξ * p ξ + deriv (fun η ↦ lam η * p η) ξ * u +
    (deriv (deriv (fun η ↦ lam η * p η)) ξ / 2) * u ^ 2

theorem secondOrderJumpExpansion_def (lam p : ℝ → ℝ) (ξ : ℝ) :
    secondOrderJumpExpansion lam p ξ =
      fun u ↦ lam ξ * p ξ + deriv (fun η ↦ lam η * p η) ξ * u +
        (deriv (deriv (fun η ↦ lam η * p η)) ξ / 2) * u ^ 2 := by rfl

@[simp, grind =]
theorem secondOrderJumpExpansion_apply (lam p : ℝ → ℝ) (ξ u : ℝ) :
    secondOrderJumpExpansion lam p ξ u =
      lam ξ * p ξ + deriv (fun η ↦ lam η * p η) ξ * u +
        (deriv (deriv (fun η ↦ lam η * p η)) ξ / 2) * u ^ 2 := by rfl

/-- Substituting the second-order Taylor expansion of `\lambda(\xi + u) p(\xi + u)` into the
log-size master equation generator `\eqref{eq:master}` cancels the zeroth-order loss term
`-\lambda(\xi) p(\xi)` via `m_0 = 1` and yields the conservative Fokker--Planck operator
`\eqref{eq:FP}` (Section 6, lines 267–283). -/
theorem secondOrderTaylor_logMasterRhs_eq_fokkerPlanckOp (lam K p : ℝ → ℝ) (ξ : ℝ)
    (hm₀ : jumpMoment K 0 = 1)
    (hK₀ : IntegrableOn K (Ioi 0))
    (hK₁ : IntegrableOn (fun u ↦ u ^ 1 * K u) (Ioi 0))
    (hK₂ : IntegrableOn (fun u ↦ u ^ 2 * K u) (Ioi 0)) :
    -lam ξ * p ξ + (∫ u in Ioi 0, secondOrderJumpExpansion lam p ξ u * K u) =
      fokkerPlanckOp (fpDrift (jumpMoment K 1) lam) (fpDiffusion (jumpMoment K 2) lam) p ξ := by
  rw [fokkerPlanckOp_eq_kramersMoyalSecondOrderOp]
  set q₀ : ℝ := lam ξ * p ξ
  set q₁ : ℝ := deriv (fun η ↦ lam η * p η) ξ
  set q₂ : ℝ := deriv (deriv (fun η ↦ lam η * p η)) ξ
  have hsplit :
      (fun u ↦ secondOrderJumpExpansion lam p ξ u * K u) =
        fun u ↦ (q₀ * K u + q₁ * (u ^ 1 * K u)) + (q₂ / 2) * (u ^ 2 * K u) := by
    ext u
    simp only [secondOrderJumpExpansion_apply, q₀, q₁, q₂]
    ring
  have hint0 : IntegrableOn (fun u ↦ q₀ * K u) (Ioi 0) := hK₀.const_mul q₀
  have hint1 : IntegrableOn (fun u ↦ q₁ * (u ^ 1 * K u)) (Ioi 0) := hK₁.const_mul q₁
  have hint01 : IntegrableOn (fun u ↦ q₀ * K u + q₁ * (u ^ 1 * K u)) (Ioi 0) := hint0.add hint1
  have hint2 : IntegrableOn (fun u ↦ (q₂ / 2) * (u ^ 2 * K u)) (Ioi 0) :=
    hK₂.const_mul (q₂ / 2)
  rw [hsplit, integral_add hint01 hint2, integral_add hint0 hint1,
    integral_const_mul, integral_const_mul, integral_const_mul]
  rw [jumpMoment_zero] at hm₀
  simp only [kramersMoyalSecondOrderOp_apply, jumpMoment_apply, hm₀, q₀, q₁, q₂]
  ring

/-- Quantitative `\mathcal{O}(m_3)` Kramers--Moyal error bound (`\eqref{eq:FP-raw}`): if the
second-order Taylor remainder of `q(\xi + u) = \lambda(\xi + u) p(\xi + u)` is bounded by
`(M_3 / 6) u^3` on `u > 0`, then the discrepancy between the nonlocal jump master equation
generator `\eqref{eq:master}` and the Fokker--Planck drift--diffusion generator `\eqref{eq:FP}`
is bounded by `(M_3 / 6) m_3`. -/
theorem abs_logMasterRhs_sub_fokkerPlanckOp_le_thirdMoment (lam K p : ℝ → ℝ) (ξ M₃ : ℝ)
    (hm₀ : jumpMoment K 0 = 1)
    (hK_nonneg : ∀ u > 0, 0 ≤ K u)
    (hK₀ : IntegrableOn K (Ioi 0))
    (hK₁ : IntegrableOn (fun u ↦ u ^ 1 * K u) (Ioi 0))
    (hK₂ : IntegrableOn (fun u ↦ u ^ 2 * K u) (Ioi 0))
    (hK₃ : IntegrableOn (fun u ↦ u ^ 3 * K u) (Ioi 0))
    (hgain : IntegrableOn (fun u ↦ lam (ξ + u) * K u * p (ξ + u)) (Ioi 0))
    (htaylor : ∀ u > 0,
      |lam (ξ + u) * p (ξ + u) - secondOrderJumpExpansion lam p ξ u| ≤ (M₃ / 6) * u ^ 3) :
    |logMasterRhs lam K p ξ -
        fokkerPlanckOp (fpDrift (jumpMoment K 1) lam) (fpDiffusion (jumpMoment K 2) lam) p ξ| ≤
      (M₃ / 6) * jumpMoment K 3 := by
  rw [← secondOrderTaylor_logMasterRhs_eq_fokkerPlanckOp lam K p ξ hm₀ hK₀ hK₁ hK₂,
    logMasterRhs_apply]
  have h1 : IntegrableOn (fun u ↦ secondOrderJumpExpansion lam p ξ u * K u) (Ioi 0) := by
    have hsplit :
        (fun u ↦ secondOrderJumpExpansion lam p ξ u * K u) =
          fun u ↦ ((lam ξ * p ξ) * K u +
            deriv (fun η ↦ lam η * p η) ξ * (u ^ 1 * K u)) +
            (deriv (deriv (fun η ↦ lam η * p η)) ξ / 2) * (u ^ 2 * K u) := by
      ext u
      simp only [secondOrderJumpExpansion_apply]
      ring
    rw [hsplit]
    exact ((hK₀.const_mul _).add (hK₁.const_mul _)).add (hK₂.const_mul _)
  have hsub_eq :
      (-lam ξ * p ξ + ∫ u in Ioi 0, lam (ξ + u) * K u * p (ξ + u)) -
        (-lam ξ * p ξ + ∫ u in Ioi 0, secondOrderJumpExpansion lam p ξ u * K u) =
      ∫ u in Ioi 0,
        (lam (ξ + u) * p (ξ + u) - secondOrderJumpExpansion lam p ξ u) * K u := by
    rw [add_sub_add_left_eq_sub, ← integral_sub hgain h1]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    ring
  rw [hsub_eq]
  calc
    |∫ u in Ioi 0, (lam (ξ + u) * p (ξ + u) - secondOrderJumpExpansion lam p ξ u) * K u|
        ≤ ∫ u in Ioi 0,
          |(lam (ξ + u) * p (ξ + u) - secondOrderJumpExpansion lam p ξ u) * K u| :=
      abs_integral_le_integral_abs
    _ ≤ ∫ u in Ioi 0, (M₃ / 6) * (u ^ 3 * K u) := by
      refine setIntegral_mono_on ?_ (hK₃.const_mul (M₃ / 6)) measurableSet_Ioi fun u hu ↦ ?_
      · have hdiff : IntegrableOn
            (fun u ↦ (lam (ξ + u) * p (ξ + u) - secondOrderJumpExpansion lam p ξ u) * K u)
            (Ioi 0) := by
          have hcongr :
              (fun u ↦ (lam (ξ + u) * p (ξ + u) - secondOrderJumpExpansion lam p ξ u) * K u) =
                fun u ↦ lam (ξ + u) * K u * p (ξ + u) -
                  secondOrderJumpExpansion lam p ξ u * K u := by
            ext u
            ring
          rw [hcongr]
          exact hgain.sub h1
        exact hdiff.norm
      · rw [abs_mul, abs_of_nonneg (hK_nonneg u hu), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (htaylor u hu) (hK_nonneg u hu)
    _ = (M₃ / 6) * jumpMoment K 3 := by
      rw [integral_const_mul, jumpMoment_apply]

/-- Pointwise third-order Taylor remainder estimate on `[\xi, \xi + u]` (`u > 0`): if
`q(\eta) = \lambda(\eta) p(\eta)` is `C^3` on `\mathbb{R}` with
`|\partial^3 q(\eta)| \le M_3` for all `\eta \ge \xi`, then
`|q(\xi + u) - secondOrderJumpExpansion \lambda p \xi u| \le (M_3 / 6) u^3`. -/
theorem abs_sub_secondOrderJumpExpansion_le_of_contDiff (lam p : ℝ → ℝ) (ξ M₃ : ℝ)
    (hq : ContDiff ℝ 3 (fun η ↦ lam η * p η))
    (hM₃ : ∀ η ≥ ξ, |iteratedDeriv 3 (fun ζ ↦ lam ζ * p ζ) η| ≤ M₃)
    {u : ℝ} (hu : 0 < u) :
    |lam (ξ + u) * p (ξ + u) - secondOrderJumpExpansion lam p ξ u| ≤ (M₃ / 6) * u ^ 3 := by
  set q : ℝ → ℝ := fun η ↦ lam η * p η
  set s : Set ℝ := Icc ξ (ξ + u)
  have hle : ξ ≤ ξ + u := by linarith
  have hlt : ξ < ξ + u := by linarith
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc hlt
  have hq_on : ContDiffOn ℝ ((2 : ℕ) + 1) q (uIcc ξ (ξ + u)) := hq.contDiffOn
  obtain ⟨x', hx', hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hlt.ne hq_on
  rw [uIcc_of_le hle] at hrem
  rw [uIoo_of_le hle] at hx'
  have htaylor_eq : taylorWithinEval q 2 s ξ (ξ + u) = secondOrderJumpExpansion lam p ξ u := by
    have h0 : taylorWithinEval q 0 s ξ (ξ + u) = q ξ :=
      taylor_within_zero_eval q s ξ (ξ + u)
    have h1 : taylorWithinEval q 1 s ξ (ξ + u) =
        q ξ + iteratedDerivWithin 1 q s ξ * u := by
      rw [taylorWithinEval_succ, h0]
      simp [Nat.factorial, smul_eq_mul, mul_comm]
    have h2 : taylorWithinEval q 2 s ξ (ξ + u) =
        q ξ + iteratedDerivWithin 1 q s ξ * u +
          (iteratedDerivWithin 2 q s ξ / 2) * u ^ 2 := by
      rw [taylorWithinEval_succ, h1]
      simp only [Nat.factorial, add_sub_cancel_left, smul_eq_mul]
      ring
    have hd1 : iteratedDerivWithin 1 q s ξ = deriv q ξ := by
      rw [iteratedDerivWithin_eq_iteratedDeriv hs
        (hq.contDiffAt.of_le (by norm_num)) (left_mem_Icc.mpr hle), iteratedDeriv_one]
    have hd2 : iteratedDerivWithin 2 q s ξ = deriv (deriv q) ξ := by
      rw [iteratedDerivWithin_eq_iteratedDeriv hs
        (hq.contDiffAt.of_le (by norm_num)) (left_mem_Icc.mpr hle),
        iteratedDeriv_succ, iteratedDeriv_one]
    rw [h2, hd1, hd2, secondOrderJumpExpansion_apply]
  rw [htaylor_eq] at hrem
  have hsub_eq :
      lam (ξ + u) * p (ξ + u) - secondOrderJumpExpansion lam p ξ u =
        iteratedDeriv 3 q x' * u ^ 3 / 6 := by
    change q (ξ + u) - secondOrderJumpExpansion lam p ξ u = _
    rw [hrem]
    have hfact : ((2 + 1 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [hfact]
    ring_nf
  rw [hsub_eq, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6),
    abs_of_pos (pow_pos hu 3)]
  have hx'_bound : |iteratedDeriv 3 q x'| ≤ M₃ := hM₃ x' hx'.1.le
  calc
    |iteratedDeriv 3 q x'| * u ^ 3 / 6
        ≤ M₃ * u ^ 3 / 6 := by gcongr
    _ = (M₃ / 6) * u ^ 3 := by ring

/-- Quantitative `\mathcal{O}(m_3)` Kramers--Moyal error bound (`\eqref{eq:FP-raw}`) deduced
directly from `C^3` regularity of `\eta \mapsto \lambda(\eta) p(\eta)` and a uniform bound
`|\partial^3(\lambda p)(\eta)| \le M_3` on `[\xi, \infty)`. -/
theorem abs_logMasterRhs_sub_fokkerPlanckOp_le_of_contDiff (lam K p : ℝ → ℝ) (ξ M₃ : ℝ)
    (hm₀ : jumpMoment K 0 = 1)
    (hK_nonneg : ∀ u > 0, 0 ≤ K u)
    (hK₀ : IntegrableOn K (Ioi 0))
    (hK₁ : IntegrableOn (fun u ↦ u ^ 1 * K u) (Ioi 0))
    (hK₂ : IntegrableOn (fun u ↦ u ^ 2 * K u) (Ioi 0))
    (hK₃ : IntegrableOn (fun u ↦ u ^ 3 * K u) (Ioi 0))
    (hgain : IntegrableOn (fun u ↦ lam (ξ + u) * K u * p (ξ + u)) (Ioi 0))
    (hq : ContDiff ℝ 3 (fun η ↦ lam η * p η))
    (hM₃ : ∀ η ≥ ξ, |iteratedDeriv 3 (fun ζ ↦ lam ζ * p ζ) η| ≤ M₃) :
    |logMasterRhs lam K p ξ -
        fokkerPlanckOp (fpDrift (jumpMoment K 1) lam) (fpDiffusion (jumpMoment K 2) lam) p ξ| ≤
      (M₃ / 6) * jumpMoment K 3 :=
  abs_logMasterRhs_sub_fokkerPlanckOp_le_thirdMoment lam K p ξ M₃ hm₀ hK_nonneg hK₀ hK₁ hK₂ hK₃
    hgain fun _ hu ↦ abs_sub_secondOrderJumpExpansion_le_of_contDiff lam p ξ M₃ hq hM₃ hu

/-! ### Appendix A: A convenient exponential-jump family (worked moments) -/

/-- Self-similar daughter profile `B(z) = \beta z^{\beta - 1}` on `z \in (0, 1)` for `\beta > 0`
(Appendix A, line 481). -/
noncomputable def expFamilyDaughter (β z : ℝ) : ℝ :=
  β * z ^ (β - 1)

theorem expFamilyDaughter_def (β : ℝ) :
    expFamilyDaughter β = fun z ↦ β * z ^ (β - 1) := by rfl

@[simp, grind =]
theorem expFamilyDaughter_apply (β z : ℝ) :
    expFamilyDaughter β z = β * z ^ (β - 1) := by rfl

/-- Exponential log-size jump kernel `K(u) = \beta \mathrm{e}^{-\beta u}` for `u \ge 0` and
`\beta > 0` (Appendix A, line 481). -/
noncomputable def expJumpKernel (β u : ℝ) : ℝ :=
  β * Real.exp (-β * u)

theorem expJumpKernel_def (β : ℝ) :
    expJumpKernel β = fun u ↦ β * Real.exp (-β * u) := by rfl

@[simp, grind =]
theorem expJumpKernel_apply (β u : ℝ) :
    expJumpKernel β u = β * Real.exp (-β * u) := by rfl

/-- Strict positivity `expJumpKernel \beta u > 0` for `\beta > 0`. -/
theorem expJumpKernel_pos {β : ℝ} (hβ : 0 < β) (u : ℝ) :
    0 < expJumpKernel β u :=
  mul_pos hβ (Real.exp_pos (-β * u))

/-- Under the log-size transform `K(u) = \mathrm{e}^{-u} B(\mathrm{e}^{-u})`, the power-law
self-similar profile `B(z) = \beta z^{\beta - 1}` yields the exponential jump kernel
`K(u) = \beta \mathrm{e}^{-\beta u}` (Appendix A, line 481). -/
theorem logJumpKernel_expFamilyDaughter_eq (β u : ℝ) :
    logJumpKernel (expFamilyDaughter β) u = expJumpKernel β u := by
  simp only [logJumpKernel_apply, expFamilyDaughter_apply, expJumpKernel_apply]
  rw [← Real.exp_mul, ← mul_left_comm β, ← Real.exp_add]
  congr 2
  ring

/-- General moment formula
`m_n = \int_0^\infty u^n \beta \mathrm{e}^{-\beta u} \mathrm{d}u = n! / \beta^n`
for the exponential jump kernel `K(u) = \beta \mathrm{e}^{-\beta u}` (`\beta > 0`). -/
theorem jumpMoment_expJumpKernel_nat {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    jumpMoment (expJumpKernel β) n = (Nat.factorial n : ℝ) / β ^ n := by
  simp only [jumpMoment_apply, expJumpKernel_apply]
  have hfun :
      (∫ u in Ioi (0 : ℝ), u ^ n * (β * Real.exp (-β * u))) =
        ∫ u in Ioi (0 : ℝ), β * (u ^ (((n : ℝ) + 1) - 1) * Real.exp (-(β * u))) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [add_sub_cancel_right, Real.rpow_natCast, neg_mul]
    ring
  rw [hfun, integral_const_mul]
  have ha : 0 < (n : ℝ) + 1 := by positivity
  rw [Real.integral_rpow_mul_exp_neg_mul_Ioi ha hβ, Real.Gamma_nat_eq_factorial,
    Real.rpow_add (one_div_pos.mpr hβ), Real.rpow_one, Real.rpow_natCast, one_div_pow]
  field_simp [hβ.ne']

/-- Integrability of `u \mapsto u^n K(u)` on `(0, \infty)` for the exponential jump kernel
`K(u) = \beta \mathrm{e}^{-\beta u}` (`\beta > 0`). -/
theorem integrableOn_pow_mul_expJumpKernel {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    IntegrableOn (fun u : ℝ ↦ u ^ n * expJumpKernel β u) (Ioi 0) := by
  by_contra hnot
  have hzero : jumpMoment (expJumpKernel β) n = 0 := integral_undef hnot
  have hpos : 0 < jumpMoment (expJumpKernel β) n := by
    rw [jumpMoment_expJumpKernel_nat hβ n]
    exact div_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) (pow_pos hβ n)
  exact hpos.ne' hzero

/-- Zeroth moment `m_0 = \int_0^\infty \beta \mathrm{e}^{-\beta u} \mathrm{d}u = 1` for
`\beta > 0`. -/
theorem jumpMoment_expJumpKernel_zero {β : ℝ} (hβ : 0 < β) :
    jumpMoment (expJumpKernel β) 0 = 1 := by
  simpa using jumpMoment_expJumpKernel_nat hβ 0

/-- Unit normalization `\int_0^1 \beta z^{\beta - 1} \mathrm{d}z = 1` of the Appendix A daughter
profile `B(z) = \beta z^{\beta - 1}` for `\beta > 0`. -/
theorem isNormalizedSelfSimilarProfile_expFamilyDaughter {β : ℝ} (hβ : 0 < β) :
    IsNormalizedSelfSimilarProfile (expFamilyDaughter β) := by
  rw [isNormalizedSelfSimilarProfile_iff]
  have hK_int : IntegrableOn (logJumpKernel (expFamilyDaughter β)) (Ioi 0) := by
    have hcongr : logJumpKernel (expFamilyDaughter β) = fun u ↦ u ^ 0 * expJumpKernel β u := by
      ext u
      rw [pow_zero, one_mul, logJumpKernel_expFamilyDaughter_eq]
    rw [hcongr]
    exact integrableOn_pow_mul_expJumpKernel hβ 0
  have hK_eq : (∫ u in Ioi 0, logJumpKernel (expFamilyDaughter β) u) = 1 := by
    have hcongr : logJumpKernel (expFamilyDaughter β) = expJumpKernel β := by
      ext u
      exact logJumpKernel_expFamilyDaughter_eq β u
    rw [hcongr, ← jumpMoment_zero]
    exact jumpMoment_expJumpKernel_zero hβ
  exact ⟨(integrableOn_logJumpKernel_iff (expFamilyDaughter β)).mp hK_int,
    (integral_logJumpKernel_eq (expFamilyDaughter β)).symm.trans hK_eq⟩

/-- Worked first moment `m_1 = 1 / \beta` for the exponential jump kernel
`K(u) = \beta \mathrm{e}^{-\beta u}` (`\beta > 0`, Appendix A, line 481). -/
theorem jumpMoment_expJumpKernel_one {β : ℝ} (hβ : 0 < β) :
    jumpMoment (expJumpKernel β) 1 = 1 / β := by
  simpa using jumpMoment_expJumpKernel_nat hβ 1

/-- Worked second moment `m_2 = 2 / \beta^2` for the exponential jump kernel
`K(u) = \beta \mathrm{e}^{-\beta u}` (`\beta > 0`, Appendix A, line 481). -/
theorem jumpMoment_expJumpKernel_two {β : ℝ} (hβ : 0 < β) :
    jumpMoment (expJumpKernel β) 2 = 2 / β ^ 2 := by
  simpa [Nat.factorial] using jumpMoment_expJumpKernel_nat hβ 2

/-- Worked third moment `m_3 = 6 / \beta^3` for the exponential jump kernel
`K(u) = \beta \mathrm{e}^{-\beta u}` (`\beta > 0`). -/
theorem jumpMoment_expJumpKernel_three {β : ℝ} (hβ : 0 < β) :
    jumpMoment (expJumpKernel β) 3 = 6 / β ^ 3 := by
  have h3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [jumpMoment_expJumpKernel_nat hβ 3, h3]

/-- Worked Fokker--Planck drift `A(\xi) = -(1 / \beta) \lambda(\xi)` for the exponential jump
family `K(u) = \beta \mathrm{e}^{-\beta u}` (`\beta > 0`). -/
theorem fpDrift_expJumpKernel {β : ℝ} (hβ : 0 < β) (lam : ℝ → ℝ) (ξ : ℝ) :
    fpDrift (jumpMoment (expJumpKernel β) 1) lam ξ = -(1 / β) * lam ξ := by
  rw [fpDrift_apply, jumpMoment_expJumpKernel_one hβ]

/-- Worked Fokker--Planck diffusivity `D(\xi) = (1 / \beta^2) \lambda(\xi)` for the exponential
jump family `K(u) = \beta \mathrm{e}^{-\beta u}` (`\beta > 0`). -/
theorem fpDiffusion_expJumpKernel {β : ℝ} (hβ : 0 < β) (lam : ℝ → ℝ) (ξ : ℝ) :
    fpDiffusion (jumpMoment (expJumpKernel β) 2) lam ξ = (1 / β ^ 2) * lam ξ := by
  rw [fpDiffusion_apply, jumpMoment_expJumpKernel_two hβ]
  ring

/-- Small-jump asymptotic error bound `\mathcal{O}(\beta^{-3})` for the Appendix A exponential
jump kernel `K(u) = \beta \mathrm{e}^{-\beta u}` (`\beta > 0`): when
`\eta \mapsto \lambda(\eta) p(\eta)` is `C^3` with `|\partial^3(\lambda p)(\eta)| \le M_3` on
`[\xi, \infty)`, the discrepancy between the jump master equation generator and the
Fokker--Planck operator with `A = -(1/\beta)\lambda` and `D = (1/\beta^2)\lambda` is bounded by
`M_3 / \beta^3`. -/
theorem abs_logMasterRhs_sub_fokkerPlanckOp_expJumpKernel_le (lam p : ℝ → ℝ) {β : ℝ} (hβ : 0 < β)
    (ξ M₃ : ℝ)
    (hgain : IntegrableOn (fun u ↦ lam (ξ + u) * expJumpKernel β u * p (ξ + u)) (Ioi 0))
    (hq : ContDiff ℝ 3 (fun η ↦ lam η * p η))
    (hM₃ : ∀ η ≥ ξ, |iteratedDeriv 3 (fun ζ ↦ lam ζ * p ζ) η| ≤ M₃) :
    |logMasterRhs lam (expJumpKernel β) p ξ -
        fokkerPlanckOp (fpDrift (1 / β) lam) (fpDiffusion (2 / β ^ 2) lam) p ξ| ≤
      M₃ / β ^ 3 := by
  have hK₀ : IntegrableOn (expJumpKernel β) (Ioi 0) := by
    have hcongr : expJumpKernel β = fun u : ℝ ↦ u ^ 0 * expJumpKernel β u := by
      ext u
      rw [pow_zero, one_mul]
    rw [hcongr]
    exact integrableOn_pow_mul_expJumpKernel hβ 0
  have hbound := abs_logMasterRhs_sub_fokkerPlanckOp_le_of_contDiff lam (expJumpKernel β) p ξ M₃
    (jumpMoment_expJumpKernel_zero hβ)
    (fun u _ ↦ (expJumpKernel_pos hβ u).le)
    hK₀
    (integrableOn_pow_mul_expJumpKernel hβ 1)
    (integrableOn_pow_mul_expJumpKernel hβ 2)
    (integrableOn_pow_mul_expJumpKernel hβ 3)
    hgain hq hM₃
  rw [jumpMoment_expJumpKernel_one hβ, jumpMoment_expJumpKernel_two hβ,
    jumpMoment_expJumpKernel_three hβ] at hbound
  calc
    |logMasterRhs lam (expJumpKernel β) p ξ -
        fokkerPlanckOp (fpDrift (1 / β) lam) (fpDiffusion (2 / β ^ 2) lam) p ξ|
      ≤ (M₃ / 6) * (6 / β ^ 3) := hbound
    _ = M₃ / β ^ 3 := by ring

private lemma hasDerivAt_exp_neg_sq (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2)) ((-2 * x) * Real.exp (-x ^ 2)) x := by
  have hsq : HasDerivAt (fun t : ℝ ↦ -t ^ 2) (-2 * x) x := by
    convert (hasDerivAt_pow 2 x).neg using 1
    ring
  convert hsq.exp using 1
  ring

private lemma iteratedDeriv_three_gauss (η : ℝ) :
    iteratedDeriv 3 (fun ζ : ℝ ↦ (1 : ℝ) * Real.exp (-ζ ^ 2)) η =
      (-8 * η ^ 3 + 12 * η) * Real.exp (-η ^ 2) := by
  have hf : (fun ζ : ℝ ↦ (1 : ℝ) * Real.exp (-ζ ^ 2)) = fun ζ ↦ Real.exp (-ζ ^ 2) := by
    ext ζ
    ring
  rw [hf, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
  have hd1 : deriv (fun ζ : ℝ ↦ Real.exp (-ζ ^ 2)) =
      fun ζ ↦ (-2 * ζ) * Real.exp (-ζ ^ 2) := by
    ext ζ
    exact (hasDerivAt_exp_neg_sq ζ).deriv
  have hd2 : deriv (deriv (fun ζ : ℝ ↦ Real.exp (-ζ ^ 2))) =
      fun ζ ↦ (4 * ζ ^ 2 - 2) * Real.exp (-ζ ^ 2) := by
    rw [hd1]
    ext ζ
    have h1 : HasDerivAt (fun x : ℝ ↦ -2 * x) (-2) ζ := by
      simpa using (hasDerivAt_id ζ).const_mul (-2 : ℝ)
    have hprod := h1.mul (hasDerivAt_exp_neg_sq ζ)
    convert hprod.deriv using 1
    ring
  rw [hd2]
  have h1 : HasDerivAt (fun x : ℝ ↦ 4 * x ^ 2 - 2) (8 * η) η := by
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * η) η := by
      simpa using hasDerivAt_pow 2 η
    convert (hsq.const_mul (4 : ℝ)).sub_const (2 : ℝ) using 1
    ring
  have hprod := h1.mul (hasDerivAt_exp_neg_sq η)
  convert hprod.deriv using 1
  ring

private lemma abs_iteratedDeriv_three_gauss_le (η : ℝ) :
    |iteratedDeriv 3 (fun ζ : ℝ ↦ (1 : ℝ) * Real.exp (-ζ ^ 2)) η| ≤ 28 := by
  rw [iteratedDeriv_three_gauss, abs_mul, abs_of_pos (Real.exp_pos (-η ^ 2))]
  have hpoly : |-8 * η ^ 3 + 12 * η| ≤ 8 * |η| ^ 3 + 12 * |η| := by
    calc
      |-8 * η ^ 3 + 12 * η| ≤ |-8 * η ^ 3| + |12 * η| := abs_add_le _ _
      _ = 8 * |η| ^ 3 + 12 * |η| := by
        rw [abs_mul, abs_mul, abs_pow]
        norm_num
  have hexp1 : |η| ≤ Real.exp (η ^ 2) := by
    have hsq : |η| ≤ 1 + η ^ 2 := by
      nlinarith [sq_abs η, abs_nonneg η]
    have hexp := Real.add_one_le_exp (η ^ 2)
    linarith
  have hexp3 : |η| ^ 3 ≤ 2 * Real.exp (η ^ 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (sq_nonneg η) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at hsum
    norm_num at hsum
    have hpoly3 : |η| ^ 3 ≤ 2 + 2 * η ^ 2 + η ^ 4 := by
      nlinarith [sq_nonneg (|η| ^ 2 - |η|), sq_abs η, abs_nonneg η]
    have hexp_mul : 2 + 2 * η ^ 2 + η ^ 4 ≤ 2 * Real.exp (η ^ 2) := by
      linarith
    exact hpoly3.trans hexp_mul
  calc
    |-8 * η ^ 3 + 12 * η| * Real.exp (-η ^ 2)
      ≤ (8 * |η| ^ 3 + 12 * |η|) * Real.exp (-η ^ 2) :=
        mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
    _ ≤ (8 * (2 * Real.exp (η ^ 2)) + 12 * Real.exp (η ^ 2)) * Real.exp (-η ^ 2) := by
        gcongr
    _ = 28 * (Real.exp (η ^ 2) * Real.exp (-η ^ 2)) := by ring
    _ = 28 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- Unconditional non-vacuity witness for `abs_logMasterRhs_sub_fokkerPlanckOp_expJumpKernel_le`
with constant jump rate `\lambda(\xi) = 1`, Gaussian profile `p(\eta) = \mathrm{e}^{-\eta^2}`,
rate parameter `\beta > 0`, basepoint `\xi = 0`, and explicit third-derivative bound `M_3 = 28`. -/
theorem kramersMoyal_expJumpKernel_witness {β : ℝ} (hβ : 0 < β) :
    IntegrableOn (fun u ↦ (1 : ℝ) * expJumpKernel β u * Real.exp (-(0 + u) ^ 2)) (Ioi 0) ∧
      ContDiff ℝ 3 (fun η : ℝ ↦ (1 : ℝ) * Real.exp (-η ^ 2)) ∧
      (∀ η ≥ (0 : ℝ),
        |iteratedDeriv 3 (fun ζ : ℝ ↦ (1 : ℝ) * Real.exp (-ζ ^ 2)) η| ≤ 28) ∧
      |logMasterRhs (fun _ ↦ 1) (expJumpKernel β) (fun η ↦ Real.exp (-η ^ 2)) 0 -
          fokkerPlanckOp (fpDrift (1 / β) (fun _ ↦ 1))
            (fpDiffusion (2 / β ^ 2) (fun _ ↦ 1)) (fun η ↦ Real.exp (-η ^ 2)) 0| ≤
        28 / β ^ 3 := by
  have hgain :
      IntegrableOn (fun u ↦ (1 : ℝ) * expJumpKernel β u * Real.exp (-(0 + u) ^ 2)) (Ioi 0) := by
    refine (integrableOn_pow_mul_expJumpKernel hβ 0).mono' ?_ ?_
    · refine Continuous.aestronglyMeasurable ?_
      simp only [expJumpKernel_apply]
      fun_prop
    · filter_upwards with u
      rw [Real.norm_eq_abs, abs_of_nonneg]
      · have hexp : Real.exp (-(0 + u) ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
        calc
          (1 : ℝ) * expJumpKernel β u * Real.exp (-(0 + u) ^ 2)
            ≤ (1 : ℝ) * expJumpKernel β u * 1 := by
              gcongr
              exact mul_nonneg zero_le_one (expJumpKernel_pos hβ u).le
          _ = u ^ 0 * expJumpKernel β u := by simp
      · exact mul_nonneg (mul_nonneg zero_le_one (expJumpKernel_pos hβ u).le)
          (Real.exp_pos _).le
  have hq : ContDiff ℝ 3 (fun η : ℝ ↦ (1 : ℝ) * Real.exp (-η ^ 2)) := by
    have hinf : ContDiff ℝ (⊤ : WithTop ℕ∞) (fun η : ℝ ↦ (1 : ℝ) * Real.exp (-η ^ 2)) := by
      fun_prop
    exact hinf.of_le le_top
  have hM₃ : ∀ η ≥ (0 : ℝ),
      |iteratedDeriv 3 (fun ζ : ℝ ↦ (1 : ℝ) * Real.exp (-ζ ^ 2)) η| ≤ 28 :=
    fun η _ ↦ abs_iteratedDeriv_three_gauss_le η
  exact ⟨hgain, hq, hM₃,
    abs_logMasterRhs_sub_fokkerPlanckOp_expJumpKernel_le (fun _ ↦ 1) (fun η ↦ Real.exp (-η ^ 2))
      hβ 0 28 hgain hq hM₃⟩

end Papers.arxiv_2601_06638
