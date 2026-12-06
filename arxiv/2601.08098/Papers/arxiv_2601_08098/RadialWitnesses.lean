module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Philip Korman, "Generalized Pohozhaev's identity for radial solutions of
p-Laplace equations", arXiv:2601.08098 (v1), https://arxiv.org/abs/2601.08098
(Georgian Math. J. 30 (2023), no. 2, 263-267).
Original paper copyright (c) 2026 Philip Korman. Licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
Modifications: mathematical statements and proofs translated and formalized
in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2601_08098.PLaplaceIdentity
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Concrete Radial Witnesses and Boundary Counterexamples

This module constructs smooth non-trivial radial profiles instantiating `IsRadialLaplaceSolution`,
`IsRadialPLaplaceSolution`, Theorem 1.1 (`pohozhaev_laplace`), and Theorem 3.1
(`pohozhaev_pLaplace`) across the classical ($p = 2$), degenerate ($p = 4 > 2$), and singular
($p = 3/2 \in (1, 2)$) $p$-Laplace regimes, and records the two concrete shared-carrier
boundary counterexamples documented in `README.md` (`arXiv:2601.08098v1`, `p-Pohozhaev5.tex`).

## Main declarations

* `Papers.arxiv_2601_08098.isRadialLaplaceSolution_torsion` and
  `Papers.arxiv_2601_08098.witness_pohozhaev_torsion`: classical $p = 2$ radial torsion
  witness $u(r) = 1 - r^2$.
* `Papers.arxiv_2601_08098.isRadialPLaplaceSolution_degFour` and
  `Papers.arxiv_2601_08098.witness_pohozhaev_degFour`: degenerate $p = 4$ radial witness
  $u(r) = 1 - r^2$ with affine nonlinearity $f(t) = (8n + 16)(1 - t)$.
* `Papers.arxiv_2601_08098.isRadialPLaplaceSolution_singThreeHalves` and
  `Papers.arxiv_2601_08098.witness_pohozhaev_singThreeHalves`: singular $p = 3/2$ radial
  witness $u(r) = 1 - r^3$ with constant nonlinearity $f(t) = n \sqrt{3}$.
* `Papers.arxiv_2601_08098.counterexample_pohozhaev_dim_one_nonzero_psi0`: shared-carrier
  counterexample in dimension $n = 1$ when $\psi(0) \neq 0$.
* `Papers.arxiv_2601_08098.radial_dilation_pde_interior` and
  `Papers.arxiv_2601_08098.counterexample_radial_dilation_boundary_zero`: interior radial
  dilation PDE `(1.3)` and counterexample to $z = 0$ on $\partial D$.

## Source correspondence

* `p-Pohozhaev5.tex:90-92`: interior dilation equation and boundary note
  (`radial_dilation_pde_interior`, `counterexample_radial_dilation_boundary_zero`).
* `p-Pohozhaev5.tex:97-112,244-260`: concrete witnesses and $n = 1$ boundary counterexample
  for Theorems 1.1 and 3.1 (`witness_pohozhaev_torsion`, `witness_pohozhaev_degFour`,
  `witness_pohozhaev_singThreeHalves`, `counterexample_pohozhaev_dim_one_nonzero_psi0`).

## Formalization Notes

1. In dimension $n = 1$ with $\psi(0) \neq 0$, equations `(1.5)` and `(3.2)` require the
   origin boundary term $-p \psi(0) F(u(0))$ (`counterexample_pohozhaev_dim_one_nonzero_psi0`).
2. In motivational equation `(1.3)` (`p-Pohozhaev5.tex:91`), $z = x \cdot \nabla u$ satisfies
   $\Delta z + f'(u) z = -2 f(u)$ in $D$ (`radial_dilation_pde_interior`), whereas $z \neq 0$
   on $\partial D$ in general (`counterexample_radial_dilation_boundary_zero`).
-/

@[expose] public section

namespace Papers.arxiv_2601_08098

open Set Filter Topology intervalIntegral

private theorem hasDerivAt_one_sub_sq (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * r) r := by
  have h := (hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_pow 2 r)
  change HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) _ r at h
  refine h.congr_deriv ?_
  ring

private theorem deriv_one_sub_sq :
    deriv (fun s : ℝ ↦ 1 - s ^ 2) = fun r ↦ -2 * r := by
  ext r
  exact (hasDerivAt_one_sub_sq r).deriv

private theorem hasDerivAt_one_sub_cube (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 1 - s ^ 3) (-3 * r ^ 2) r := by
  have h := (hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_pow 3 r)
  change HasDerivAt (fun s : ℝ ↦ 1 - s ^ 3) _ r at h
  refine h.congr_deriv ?_
  ring

private theorem deriv_one_sub_cube :
    deriv (fun s : ℝ ↦ 1 - s ^ 3) = fun r ↦ -3 * r ^ 2 := by
  ext r
  exact (hasDerivAt_one_sub_cube r).deriv

/-- Classical radial torsion profile $u(r) = 1 - r^2$ solves
`IsRadialLaplaceSolution n (fun _ ↦ 2 * n)` for every $n \in \mathbb{N}$. -/
theorem isRadialLaplaceSolution_torsion (n : ℕ) :
    IsRadialLaplaceSolution n (fun _ ↦ 2 * (n : ℝ)) (fun r ↦ 1 - r ^ 2) := by
  have hcd : ContDiff ℝ 2 (fun r : ℝ ↦ 1 - r ^ 2) :=
    contDiff_const.sub (contDiff_id.pow 2)
  have hd2 : deriv (deriv (fun r : ℝ ↦ 1 - r ^ 2)) = fun _ ↦ -2 := by
    rw [deriv_one_sub_sq]
    ext r
    have h := (hasDerivAt_id r).const_mul (-2 : ℝ)
    change HasDerivAt (fun s : ℝ ↦ -2 * s) _ r at h
    rw [h.deriv]
    ring
  refine
    { contDiffOn_u := hcd.contDiffOn
      radial_eq := ?_
      deriv_zero := ?_
      eval_one := by ring }
  · intro r hr
    rw [hd2, deriv_one_sub_sq]
    field_simp [ne_of_gt hr.1]
    ring
  · have hdiff0 : DifferentiableAt ℝ (fun r : ℝ ↦ 1 - r ^ 2) 0 :=
      (hasDerivAt_one_sub_sq 0).differentiableAt
    rw [hdiff0.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.mpr zero_le_one))]
    rw [deriv_one_sub_sq]
    ring

/-- Degenerate $p$-Laplace witness ($p = 4 > 2$): $u(r) = 1 - r^2$ solves
`IsRadialPLaplaceSolution 4 n (fun t ↦ (8 * n + 16) * (1 - t))` for every $n \in \mathbb{N}$. -/
theorem isRadialPLaplaceSolution_degFour (n : ℕ) :
    IsRadialPLaplaceSolution 4 n (fun t ↦ (8 * (n : ℝ) + 16) * (1 - t))
      (fun r ↦ 1 - r ^ 2) := by
  have hcd : ContDiff ℝ 2 (fun r : ℝ ↦ 1 - r ^ 2) :=
    contDiff_const.sub (contDiff_id.pow 2)
  have hflux_pt : ∀ r : ℝ, pLaplacePhi 4 (deriv (fun s : ℝ ↦ 1 - s ^ 2) r) = -8 * r ^ 3 := by
    intro r
    rw [deriv_one_sub_sq, pLaplacePhi_def]
    have hexp : (4 : ℝ) - 2 = (2 : ℕ) := by norm_num
    rw [hexp, Real.rpow_natCast, sq_abs]
    ring
  have hflux : (fun r : ℝ ↦ pLaplacePhi 4 (deriv (fun s : ℝ ↦ 1 - s ^ 2) r)) =
      fun r ↦ -8 * r ^ 3 := by
    ext r
    exact hflux_pt r
  have hd_flux : deriv (fun r : ℝ ↦ -8 * r ^ 3) = fun r ↦ -24 * r ^ 2 := by
    ext r
    have h := (hasDerivAt_pow 3 r).const_mul (-8 : ℝ)
    change HasDerivAt (fun s : ℝ ↦ -8 * s ^ 3) _ r at h
    rw [h.deriv]
    ring
  refine
    { one_lt_p := by norm_num
      contDiffOn_u := hcd.contDiffOn
      differentiableOn_flux := ?_
      radial_eq := ?_
      deriv_zero := ?_
      eval_one := by ring }
  · rw [hflux]
    exact ((differentiable_const _).mul (differentiable_pow 3)).differentiableOn
  · intro r hr
    rw [hflux, hd_flux, hflux_pt r]
    field_simp [ne_of_gt hr.1]
    ring
  · have hdiff0 : DifferentiableAt ℝ (fun r : ℝ ↦ 1 - r ^ 2) 0 :=
      (hasDerivAt_one_sub_sq 0).differentiableAt
    rw [hdiff0.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.mpr zero_le_one))]
    rw [deriv_one_sub_sq]
    ring

/-- Singular $p$-Laplace witness ($p = 3/2 \in (1, 2)$): $u(r) = 1 - r^3$ solves
`IsRadialPLaplaceSolution (3 / 2) n (fun _ ↦ n * √3)` for every $n \in \mathbb{N}$. -/
theorem isRadialPLaplaceSolution_singThreeHalves (n : ℕ) :
    IsRadialPLaplaceSolution (3 / 2) n (fun _ ↦ (n : ℝ) * Real.sqrt 3)
      (fun r ↦ 1 - r ^ 3) := by
  have hcd : ContDiff ℝ 2 (fun r : ℝ ↦ 1 - r ^ 3) :=
    contDiff_const.sub (contDiff_id.pow 3)
  have hflux_pos : ∀ r : ℝ, 0 < r →
      pLaplacePhi (3 / 2) (deriv (fun s : ℝ ↦ 1 - s ^ 3) r) = -Real.sqrt 3 * r := by
    intro r hr
    rw [deriv_one_sub_cube]
    have hneg : -3 * r ^ 2 < 0 := by nlinarith
    rw [pLaplacePhi_of_neg (3 / 2) hneg]
    have hexp : (3 : ℝ) / 2 - 1 = 1 / 2 := by norm_num
    rw [show -(-3 * r ^ 2) = 3 * r ^ 2 by ring, hexp, Real.mul_rpow (by norm_num) (sq_nonneg r)]
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_sq (le_of_lt hr)]
    ring
  refine
    { one_lt_p := by norm_num
      contDiffOn_u := hcd.contDiffOn
      differentiableOn_flux := ?_
      radial_eq := ?_
      deriv_zero := ?_
      eval_one := by ring }
  · intro r hr
    have hev : (fun s : ℝ ↦ pLaplacePhi (3 / 2) (deriv (fun τ : ℝ ↦ 1 - τ ^ 3) s)) =ᶠ[𝓝 r]
        fun s ↦ -Real.sqrt 3 * s := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
      exact hflux_pos s hs.1
    have hd_lin : DifferentiableAt ℝ (fun s : ℝ ↦ -Real.sqrt 3 * s) r :=
      (differentiableAt_const _).mul differentiableAt_id
    exact (hd_lin.congr_of_eventuallyEq hev).differentiableWithinAt
  · intro r hr
    have hev : (fun s : ℝ ↦ pLaplacePhi (3 / 2) (deriv (fun τ : ℝ ↦ 1 - τ ^ 3) s)) =ᶠ[𝓝 r]
        fun s ↦ -Real.sqrt 3 * s := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs
      exact hflux_pos s hs.1
    have hd_at : deriv (fun s : ℝ ↦ pLaplacePhi (3 / 2) (deriv (fun τ : ℝ ↦ 1 - τ ^ 3) s)) r =
        -Real.sqrt 3 := by
      have hd_lin : HasDerivAt (fun s : ℝ ↦ -Real.sqrt 3 * s) (-Real.sqrt 3 * 1) r :=
        (hasDerivAt_id r).const_mul (-Real.sqrt 3)
      rw [(hd_lin.congr_of_eventuallyEq hev).deriv]
      ring
    rw [hd_at, hflux_pos r hr.1]
    field_simp [ne_of_gt hr.1]
    ring
  · have hdiff0 : DifferentiableAt ℝ (fun r : ℝ ↦ 1 - r ^ 3) 0 :=
      (hasDerivAt_one_sub_cube 0).differentiableAt
    rw [hdiff0.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.mpr zero_le_one))]
    rw [deriv_one_sub_cube]
    ring

/-- Concrete instantiation of the generalized radial $p$-Laplace Pohozhaev identity on the
degenerate $p = 4$ radial witness $u(r) = 1 - r^2 \neq 0$ for every $n \ge 2$ and every
$\psi \in C^2[0, 1]$. -/
theorem witness_pohozhaev_degFour {n : ℕ} (hn : 2 ≤ n) {ψ : ℝ → ℝ}
    (hψ : ContDiffOn ℝ 2 ψ (Icc 0 1)) :
    ∃ u f : ℝ → ℝ, u 0 = 1 ∧
      IsRadialPLaplaceSolution 4 n f u ∧
      (∫ r in (0 : ℝ)..1,
          ((4 * primitiveF f (u r) - u r * f (u r)) * deriv (fun s ↦ ψ s * s ^ (n - 1)) r +
            4 * deriv ψ r * u r * f (u r) * r ^ (n - 1) -
            pLaplacePhi 4 (deriv u r) * u r *
              eulerOperatorPLaplace 4 n ψ r * r ^ ((n : ℤ) - 3))) =
        48 * ψ 1 := by
  refine ⟨fun r ↦ 1 - r ^ 2, fun t ↦ (8 * (n : ℝ) + 16) * (1 - t), by ring,
    isRadialPLaplaceSolution_degFour n, ?_⟩
  have hf_cont : Continuous (fun t : ℝ ↦ (8 * (n : ℝ) + 16) * (1 - t)) :=
    continuous_const.mul (continuous_const.sub continuous_id)
  have hd_at1 : DifferentiableAt ℝ (fun r : ℝ ↦ 1 - r ^ 2) 1 :=
    (hasDerivAt_one_sub_sq 1).differentiableAt
  have h := pohozhaev_pLaplace_deriv hn hf_cont (isRadialPLaplaceSolution_degFour n) hd_at1 hψ
  have hd_val : deriv (fun r : ℝ ↦ 1 - r ^ 2) 1 = -2 := by
    rw [deriv_one_sub_sq]
    ring
  rw [h, hd_val, pLaplacePhi_def]
  have hexp : (4 : ℝ) - 2 = (2 : ℕ) := by norm_num
  rw [hexp, Real.rpow_natCast, abs_neg, abs_of_pos zero_lt_two]
  ring

/-- Concrete instantiation of the generalized radial $p$-Laplace Pohozhaev identity on the
singular $p = 3/2$ radial witness $u(r) = 1 - r^3 \neq 0$ for every $n \ge 2$ and every
$\psi \in C^2[0, 1]$. -/
theorem witness_pohozhaev_singThreeHalves {n : ℕ} (hn : 2 ≤ n) {ψ : ℝ → ℝ}
    (hψ : ContDiffOn ℝ 2 ψ (Icc 0 1)) :
    ∃ u f : ℝ → ℝ, u 0 = 1 ∧
      IsRadialPLaplaceSolution (3 / 2) n f u ∧
      (∫ r in (0 : ℝ)..1,
          (((3 / 2 : ℝ) * primitiveF f (u r) - u r * f (u r)) *
              deriv (fun s ↦ ψ s * s ^ (n - 1)) r +
            (3 / 2 : ℝ) * deriv ψ r * u r * f (u r) * r ^ (n - 1) -
            pLaplacePhi (3 / 2) (deriv u r) * u r *
              eulerOperatorPLaplace (3 / 2) n ψ r * r ^ ((n : ℤ) - 3))) =
        (3 * Real.sqrt 3 / 2) * ψ 1 := by
  refine ⟨fun r ↦ 1 - r ^ 3, fun _ ↦ (n : ℝ) * Real.sqrt 3, by ring,
    isRadialPLaplaceSolution_singThreeHalves n, ?_⟩
  have hd_at1 : DifferentiableAt ℝ (fun r : ℝ ↦ 1 - r ^ 3) 1 :=
    (hasDerivAt_one_sub_cube 1).differentiableAt
  have h := pohozhaev_pLaplace_deriv hn continuous_const
    (isRadialPLaplaceSolution_singThreeHalves n) hd_at1 hψ
  have hd_val : deriv (fun r : ℝ ↦ 1 - r ^ 3) 1 = -3 := by
    rw [deriv_one_sub_cube]
    ring
  rw [h, hd_val, pLaplacePhi_of_neg (3 / 2) (by norm_num : (-3 : ℝ) < 0)]
  have hexp : (3 : ℝ) / 2 - 1 = 1 / 2 := by norm_num
  rw [show -(-3 : ℝ) = 3 by norm_num, hexp, ← Real.sqrt_eq_rpow]
  ring

/-- Concrete instantiation of the generalized radial Laplace Pohozhaev identity on the radial
torsion witness $u(r) = 1 - r^2 \neq 0$ for every $n \ge 2$ and every $\psi \in C^2[0, 1]$. -/
theorem witness_pohozhaev_torsion {n : ℕ} (hn : 2 ≤ n) {ψ : ℝ → ℝ}
    (hψ : ContDiffOn ℝ 2 ψ (Icc 0 1)) :
    ∃ u f : ℝ → ℝ, u 0 = 1 ∧
      IsRadialLaplaceSolution n f u ∧
      (∫ r in (0 : ℝ)..1,
          (2 * deriv (fun s ↦ ψ s * s ^ (n - 1)) r * primitiveF f (u r) +
            (2 * deriv ψ r * r ^ (n - 1) - deriv (fun s ↦ ψ s * s ^ (n - 1)) r) *
              u r * f (u r) -
            u r * deriv u r * eulerOperatorLaplace n ψ r * r ^ ((n : ℤ) - 3))) =
        4 * ψ 1 := by
  refine ⟨fun r ↦ 1 - r ^ 2, fun _ ↦ 2 * (n : ℝ), by ring,
    isRadialLaplaceSolution_torsion n, ?_⟩
  have hd_at1 : DifferentiableAt ℝ (fun r : ℝ ↦ 1 - r ^ 2) 1 :=
    (hasDerivAt_one_sub_sq 1).differentiableAt
  have h := pohozhaev_laplace_deriv hn continuous_const (isRadialLaplaceSolution_torsion n)
    hd_at1 hψ
  have hd_val : deriv (fun r : ℝ ↦ 1 - r ^ 2) 1 = -2 := by
    rw [deriv_one_sub_sq]
    ring
  rw [h, hd_val]
  ring

/-- Shared-carrier counterexample showing that in dimension $n = 1$, Theorems 1.1 and 3.1 do
not hold without $\psi(0) = 0$: for $u(r) = 1 - r^2 \in C^2[0, 1]$, $f(t) = 2$, and
$\psi(r) = 1 \in C^2[0, 1]$, the integral on the left-hand side of `(1.5)` / `(3.2)` equals $0$
whereas $\psi(1) u'(1)^2 = 4 \neq 0$. -/
theorem counterexample_pohozhaev_dim_one_nonzero_psi0 :
    let u : ℝ → ℝ := fun r ↦ 1 - r ^ 2
    let f : ℝ → ℝ := fun _ ↦ 2
    let ψ : ℝ → ℝ := fun _ ↦ 1
    IsRadialLaplaceSolution 1 f u ∧
      IsRadialPLaplaceSolution 2 1 f u ∧
      ContDiffOn ℝ 2 ψ (Icc 0 1) ∧
      (∫ r in (0 : ℝ)..1,
          (2 * deriv (fun s ↦ ψ s * s ^ (1 - 1)) r * primitiveF f (u r) +
            (2 * deriv ψ r * r ^ (1 - 1) - deriv (fun s ↦ ψ s * s ^ (1 - 1)) r) *
              u r * f (u r) -
            u r * deriv u r * eulerOperatorLaplace 1 ψ r * r ^ ((1 : ℤ) - 3))) = 0 ∧
      ψ 1 * (derivWithin u (Icc 0 1) 1) ^ 2 = 4 ∧
      (∫ r in (0 : ℝ)..1,
          (2 * deriv (fun s ↦ ψ s * s ^ (1 - 1)) r * primitiveF f (u r) +
            (2 * deriv ψ r * r ^ (1 - 1) - deriv (fun s ↦ ψ s * s ^ (1 - 1)) r) *
              u r * f (u r) -
            u r * deriv u r * eulerOperatorLaplace 1 ψ r * r ^ ((1 : ℤ) - 3))) ≠
        ψ 1 * (derivWithin u (Icc 0 1) 1) ^ 2 := by
  dsimp only
  have hlap : IsRadialLaplaceSolution 1 (fun _ ↦ (2 : ℝ)) (fun r ↦ 1 - r ^ 2) := by
    simpa using isRadialLaplaceSolution_torsion 1
  have hplap : IsRadialPLaplaceSolution 2 1 (fun _ ↦ (2 : ℝ)) (fun r ↦ 1 - r ^ 2) :=
    (isRadialPLaplaceSolution_two_iff 1 _ _).mpr hlap
  have hψ : ContDiffOn ℝ 2 (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 1) := contDiffOn_const
  have hint0 :
      (∫ r in (0 : ℝ)..1,
          (2 * deriv (fun s : ℝ ↦ (1 : ℝ) * s ^ (1 - 1)) r *
              primitiveF (fun _ ↦ (2 : ℝ)) (1 - r ^ 2) +
            (2 * deriv (fun _ : ℝ ↦ (1 : ℝ)) r * r ^ (1 - 1) -
                deriv (fun s : ℝ ↦ (1 : ℝ) * s ^ (1 - 1)) r) *
              (1 - r ^ 2) * 2 -
            (1 - r ^ 2) * deriv (fun s : ℝ ↦ 1 - s ^ 2) r *
              eulerOperatorLaplace 1 (fun _ : ℝ ↦ (1 : ℝ)) r * r ^ ((1 : ℤ) - 3))) = 0 := by
    simp [eulerOperatorLaplace_def]
  have hrhs : (1 : ℝ) * (derivWithin (fun r : ℝ ↦ 1 - r ^ 2) (Icc 0 1) 1) ^ 2 = 4 := by
    have hd_at1 : DifferentiableAt ℝ (fun r : ℝ ↦ 1 - r ^ 2) 1 :=
      (hasDerivAt_one_sub_sq 1).differentiableAt
    rw [hd_at1.derivWithin (uniqueDiffOn_Icc zero_lt_one 1 (right_mem_Icc.mpr zero_le_one))]
    rw [deriv_one_sub_sq]
    norm_num
  refine ⟨hlap, hplap, hψ, hint0, hrhs, ?_⟩
  rw [hint0, hrhs]
  norm_num

/-- Interior radial dilation equation: for a radial solution $u \in C^3(0, 1)$ of
$u'' + \frac{n - 1}{r} u' + f(u) = 0$ with $f \in C^1(\mathbb{R})$, the radial dilation
$z(r) = r u'(r)$ satisfies $z'' + \frac{n - 1}{r} z' + f'(u) z = -2 f(u)$ on $(0, 1)$. -/
theorem radial_dilation_pde_interior {n : ℕ} {f u : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hu3 : ContDiffOn ℝ 3 u (Ioo 0 1))
    (heq : ∀ r ∈ Ioo (0 : ℝ) 1, deriv (deriv u) r + ((n : ℝ) - 1) / r * deriv u r + f (u r) = 0)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    let z : ℝ → ℝ := fun s ↦ s * deriv u s
    deriv (deriv z) r + ((n : ℝ) - 1) / r * deriv z r + deriv f (u r) * z r = -2 * f (u r) := by
  intro z
  have hr0 : r ≠ 0 := ne_of_gt hr.1
  have hs_ioo : UniqueDiffOn ℝ (Ioo (0 : ℝ) 1) := uniqueDiffOn_Ioo 0 1
  have hu2 : ContDiffOn ℝ 2 (derivWithin u (Ioo 0 1)) (Ioo 0 1) :=
    hu3.derivWithin hs_ioo (by norm_num)
  have hu1 : ContDiffOn ℝ 1 (derivWithin (derivWithin u (Ioo 0 1)) (Ioo 0 1)) (Ioo 0 1) :=
    hu2.derivWithin hs_ioo (by norm_num)
  have hev_du : derivWithin u (Ioo 0 1) =ᶠ[𝓝 r] deriv u := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs_mem
    exact derivWithin_of_mem_nhds (Ioo_mem_nhds hs_mem.1 hs_mem.2)
  have hev_ddu : derivWithin (derivWithin u (Ioo 0 1)) (Ioo 0 1) =ᶠ[𝓝 r] deriv (deriv u) := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs_mem
    have h1 : derivWithin (derivWithin u (Ioo 0 1)) (Ioo 0 1) s =
        deriv (derivWithin u (Ioo 0 1)) s :=
      derivWithin_of_mem_nhds (Ioo_mem_nhds hs_mem.1 hs_mem.2)
    have hev_s : derivWithin u (Ioo 0 1) =ᶠ[𝓝 s] deriv u := by
      filter_upwards [Ioo_mem_nhds hs_mem.1 hs_mem.2] with τ hτ
      exact derivWithin_of_mem_nhds (Ioo_mem_nhds hτ.1 hτ.2)
    rw [h1, hev_s.deriv_eq]
  have hd_u : HasDerivAt u (deriv u r) r :=
    ((hu3.contDiffAt (Ioo_mem_nhds hr.1 hr.2)).differentiableAt (by norm_num)).hasDerivAt
  have hd_du : HasDerivAt (deriv u) (deriv (deriv u) r) r := by
    have h := ((hu2.contDiffAt (Ioo_mem_nhds hr.1 hr.2)).differentiableAt
      (by norm_num)).hasDerivAt.congr_of_eventuallyEq hev_du.symm
    exact h.congr_deriv h.deriv.symm
  have hd_ddu : HasDerivAt (deriv (deriv u)) (deriv (deriv (deriv u)) r) r := by
    have h := ((hu1.contDiffAt (Ioo_mem_nhds hr.1 hr.2)).differentiableAt
      one_ne_zero).hasDerivAt.congr_of_eventuallyEq hev_ddu.symm
    exact h.congr_deriv h.deriv.symm
  have hev_z' : deriv z =ᶠ[𝓝 r] fun s ↦ deriv u s + s * deriv (deriv u) s := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs_mem
    have hs_du : HasDerivAt (deriv u) (deriv (deriv u) s) s := by
      have hev_s : derivWithin u (Ioo 0 1) =ᶠ[𝓝 s] deriv u := by
        filter_upwards [Ioo_mem_nhds hs_mem.1 hs_mem.2] with τ hτ
        exact derivWithin_of_mem_nhds (Ioo_mem_nhds hτ.1 hτ.2)
      have h := ((hu2.contDiffAt (Ioo_mem_nhds hs_mem.1 hs_mem.2)).differentiableAt
        (by norm_num)).hasDerivAt.congr_of_eventuallyEq hev_s.symm
      exact h.congr_deriv h.deriv.symm
    have h := (hasDerivAt_id s).mul hs_du
    change HasDerivAt z _ s at h
    rw [h.deriv]
    dsimp only [id]
    ring
  have hz' : deriv z r = deriv u r + r * deriv (deriv u) r := hev_z'.self_of_nhds
  have hz'' : deriv (deriv z) r = 2 * deriv (deriv u) r + r * deriv (deriv (deriv u)) r := by
    have h := (hd_du.add ((hasDerivAt_id r).mul hd_ddu)).congr_of_eventuallyEq hev_z'
    rw [h.deriv]
    dsimp only [id]
    ring
  have hev_eq : (fun s ↦ deriv (deriv u) s + ((n : ℝ) - 1) / s * deriv u s + f (u s)) =ᶠ[𝓝 r]
      fun _ ↦ 0 := by
    filter_upwards [Ioo_mem_nhds hr.1 hr.2] with s hs_mem
    exact heq s hs_mem
  have hd_inv : HasDerivAt (fun s : ℝ ↦ ((n : ℝ) - 1) / s) (-(((n : ℝ) - 1) / r ^ 2)) r := by
    have h1 := (hasDerivAt_inv hr0).const_mul ((n : ℝ) - 1)
    change HasDerivAt (fun s : ℝ ↦ ((n : ℝ) - 1) * s⁻¹) _ r at h1
    have hfun : (fun s : ℝ ↦ ((n : ℝ) - 1) * s⁻¹) = fun s : ℝ ↦ ((n : ℝ) - 1) / s := by
      ext s
      rw [div_eq_mul_inv]
    rw [hfun] at h1
    refine h1.congr_deriv ?_
    ring
  have hd_fu : HasDerivAt (fun s ↦ f (u s)) (deriv f (u r) * deriv u r) r :=
    ((hf.differentiable one_ne_zero (u r)).hasDerivAt).comp r hd_u
  have hd_ode : deriv (deriv (deriv u)) r +
      (-(((n : ℝ) - 1) / r ^ 2) * deriv u r + ((n : ℝ) - 1) / r * deriv (deriv u) r) +
      deriv f (u r) * deriv u r = 0 := by
    have h := ((hd_ddu.add (hd_inv.mul hd_du)).add hd_fu).congr_of_eventuallyEq hev_eq.symm
    have h0 : deriv (fun _ : ℝ ↦ (0 : ℝ)) r = 0 := deriv_const r 0
    linarith [h.deriv]
  have h_ode0 := heq r hr
  have hd3_sub : r * deriv (deriv (deriv u)) r =
      ((n : ℝ) - 1) / r * deriv u r - ((n : ℝ) - 1) * deriv (deriv u) r -
        r * deriv f (u r) * deriv u r := by
    have hmul : r * (deriv (deriv (deriv u)) r +
        (-(((n : ℝ) - 1) / r ^ 2) * deriv u r + ((n : ℝ) - 1) / r * deriv (deriv u) r) +
        deriv f (u r) * deriv u r) = 0 := by
      rw [hd_ode, mul_zero]
    have hexp : r * (-(((n : ℝ) - 1) / r ^ 2) * deriv u r) =
        -(((n : ℝ) - 1) / r * deriv u r) := by
      field_simp [hr0]
    have hexp2 : r * (((n : ℝ) - 1) / r * deriv (deriv u) r) =
        ((n : ℝ) - 1) * deriv (deriv u) r := by
      field_simp [hr0]
    linarith
  have hd2_sub : deriv (deriv u) r = -(((n : ℝ) - 1) / r * deriv u r) - f (u r) := by
    linarith
  change deriv (deriv z) r + ((n : ℝ) - 1) / r * deriv z r +
    deriv f (u r) * (r * deriv u r) = -2 * f (u r)
  rw [hz'', hz', hd3_sub, hd2_sub]
  field_simp [hr0]
  ring

/-- Counterexample to vanishing boundary values for the radial dilation $z(r) = r u'(r)$: for
the smooth radial Dirichlet solution $u(r) = 1 - r^2$ on the unit ball in $\mathbb{R}^n$
($n \ge 1$) with $f(t) = 2n$, $z(r) = r u'(r)$ satisfies the interior PDE
$z'' + \frac{n - 1}{r} z' + f'(u) z = -2 f(u)$ on $(0, 1)$, yet $z(1) = -2 \neq 0$ on $r = 1$. -/
theorem counterexample_radial_dilation_boundary_zero (n : ℕ) :
    let u : ℝ → ℝ := fun r ↦ 1 - r ^ 2
    let f : ℝ → ℝ := fun _ ↦ 2 * (n : ℝ)
    let z : ℝ → ℝ := fun r ↦ r * deriv u r
    IsRadialLaplaceSolution n f u ∧
      (∀ r ∈ Ioo (0 : ℝ) 1,
        deriv (deriv z) r + ((n : ℝ) - 1) / r * deriv z r + deriv f (u r) * z r =
          -2 * f (u r)) ∧
      z 1 = -2 ∧
      z 1 ≠ 0 := by
  dsimp only
  refine ⟨isRadialLaplaceSolution_torsion n, ?_, ?_, by norm_num⟩
  · intro r hr
    have hu3 : ContDiff ℝ 3 (fun r : ℝ ↦ 1 - r ^ 2) :=
      contDiff_const.sub (contDiff_id.pow 2)
    exact radial_dilation_pde_interior contDiff_const hu3.contDiffOn
      (isRadialLaplaceSolution_torsion n).radial_eq hr
  · rw [deriv_one_sub_sq]
    ring

end Papers.arxiv_2601_08098

end
