module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yuerong Bian, Xu Xu,
"Combinatorial Yamabe flow on infinitely triangulated hyperbolic surfaces",
arXiv:2607.25691 (v2), https://arxiv.org/abs/2607.25691v2. Original paper copyright (c) 2026
Yuerong Bian, Xu Xu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2607_25691.Defs

import PaperLib.Geometry.DiscreteConformal.HyperbolicEnergy
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Admissible Space Topology, Real-Analytic Boundary, and Angle Extension

Formalizes Section 2.2 (*Admissible space and extension of the flow*, lines 381–467) of
Yuerong Bian and Xu Xu, *Combinatorial Yamabe flow on infinitely triangulated hyperbolic surfaces*,
`arXiv:2607.25691v2`, establishing the explicit quadratic decomposition of the hyperbolic
single-triangle admissible space, disjointness of the three degeneration regions, contractibility
and simply connectedness of $\Omega_{ijk}^H(d_0)$, global real-analyticity of its boundary graphs,
continuity of the extended inner angles and generalized combinatorial curvature, and boundary
derivative blowup / non-Lipschitz behavior.

## Main declarations

- `DiscreteConformal.phTriHalfSinh`, `DiscreteConformal.phDegenA`, `DiscreteConformal.phDegenB`,
  `DiscreteConformal.phDegenDiscrim`, `DiscreteConformal.phDegenSetU`,
  `DiscreteConformal.phDegenThresh`: half-sinh edge vector, quadratic coefficients, explicit
  degeneration regions $U_\alpha$, and real-analytic boundary graphs $\psi_\alpha$.
- `DiscreteConformal.phDegenSetU_eq_hyperDegenRegion`,
  `DiscreteConformal.phDegenSetU_pairwise_disjoint`,
  `DiscreteConformal.phTriAdmissibleSpace_eq_univ_diff_iUnion`,
  `DiscreteConformal.phTriAdmissibleSpace_nonempty`,
  `DiscreteConformal.contractibleSpace_phTriAdmissibleSpace`,
  `DiscreteConformal.simplyConnectedSpace_phTriAdmissibleSpace`,
  `DiscreteConformal.contDiff_analytic_phDegenThresh`,
  `DiscreteConformal.mem_frontier_phDegenSetU_iff`,
  `DiscreteConformal.frontier_phTriAdmissibleSpace`: Theorem 2.5.
- `DiscreteConformal.phTriAngleExt_of_mem_phTriAdmissibleSpace`,
  `DiscreteConformal.phTriAngleExt_of_mem_phDegenSetU_zero`,
  `DiscreteConformal.phTriAngleExt_of_mem_phDegenSetU_one_or_two`,
  `DiscreteConformal.continuous_hyperAngleExt_zero_phTriEta`,
  `DiscreteConformal.continuous_extHyperCurvature`: Lemma 2.6 and
  continuity of generalized combinatorial curvature.
- `DiscreteConformal.tendsto_hyperEdgeWeight_two_atTop_of_frontier_phDegenSetU_zero`,
  `DiscreteConformal.tendsto_hyperEdgeWeight_one_atTop_of_frontier_phDegenSetU_zero`,
  `DiscreteConformal.tendsto_areaPartial_atTop_of_frontier_phDegenSetU_zero`,
  `DiscreteConformal.tendsto_angleDiagPartial_atBot_of_frontier_phDegenSetU_zero`,
  `DiscreteConformal.not_lipschitzOnWith_hyperAngleExt_zero_phTriEta`,
  `DiscreteConformal.not_lipschitzWith_hyperAngleExt_zero_phTriEta`: Remark 2.7.

## Source correspondence

Corresponds to Yuerong Bian and Xu Xu, *Combinatorial Yamabe flow on infinitely triangulated
hyperbolic surfaces*, `arXiv:2607.25691v2`, Section 2.2 (*Admissible space and extension of the
flow*):
- Theorem 2.5: `phTriHalfSinh`, `phDegenA`, `phDegenB`,
  `phDegenDiscrim`, `phDegenSetU`, `phDegenThresh`, `phDegenSetU_eq_hyperDegenRegion`,
  `phDegenSetU_pairwise_disjoint`, `phTriAdmissibleSpace_eq_univ_diff_iUnion`,
  `phTriAdmissibleSpace_nonempty`, `contractibleSpace_phTriAdmissibleSpace`,
  `simplyConnectedSpace_phTriAdmissibleSpace`, `contDiff_analytic_phDegenThresh`,
  `mem_frontier_phDegenSetU_iff`, `frontier_phTriAdmissibleSpace`.
- Lemma 2.6: `phTriAngleExt_of_mem_phTriAdmissibleSpace`,
  `phTriAngleExt_of_mem_phDegenSetU_zero`, `phTriAngleExt_of_mem_phDegenSetU_one_or_two`,
  `continuous_hyperAngleExt_zero_phTriEta`, `continuous_extHyperCurvature`.
- Remark 2.7:
  `tendsto_hyperEdgeWeight_two_atTop_of_frontier_phDegenSetU_zero`,
  `tendsto_hyperEdgeWeight_one_atTop_of_frontier_phDegenSetU_zero`,
  `tendsto_areaPartial_atTop_of_frontier_phDegenSetU_zero`,
  `tendsto_angleDiagPartial_atBot_of_frontier_phDegenSetU_zero`,
  `not_lipschitzOnWith_hyperAngleExt_zero_phTriEta`,
  `not_lipschitzWith_hyperAngleExt_zero_phTriEta`.

## Formalization Notes

None.
-/

@[expose] public section

namespace DiscreteConformal

open Set Filter PreAbstractSimplicialComplex AbstractSimplicialComplex
open scoped Topology ContDiff

section AdmissibleSpaceAndExtension

variable {V : Type*}

/-- Half-length hyperbolic sine vector
$S = \bigl(\sinh\frac{(d_0)_{jk}}{2}, \sinh\frac{(d_0)_{ik}}{2},
\sinh\frac{(d_0)_{ij}}{2}\bigr)$ for a triangle `(i, j, k)`. -/
noncomputable def phTriHalfSinh (d₀ : V → V → ℝ) (i j k : V) : Fin 3 → ℝ :=
  ![Real.sinh (d₀ j k / 2), Real.sinh (d₀ i k / 2), Real.sinh (d₀ i j / 2)]

lemma phTriHalfSinh_def (d₀ : V → V → ℝ) (i j k : V) :
    phTriHalfSinh d₀ i j k =
      ![Real.sinh (d₀ j k / 2), Real.sinh (d₀ i k / 2), Real.sinh (d₀ i j / 2)] := rfl

@[simp, grind =] lemma phTriHalfSinh_zero (d₀ : V → V → ℝ) (i j k : V) :
    phTriHalfSinh d₀ i j k 0 = Real.sinh (d₀ j k / 2) := rfl

@[simp, grind =] lemma phTriHalfSinh_one (d₀ : V → V → ℝ) (i j k : V) :
    phTriHalfSinh d₀ i j k 1 = Real.sinh (d₀ i k / 2) := rfl

@[simp, grind =] lemma phTriHalfSinh_two (d₀ : V → V → ℝ) (i j k : V) :
    phTriHalfSinh d₀ i j k 2 = Real.sinh (d₀ i j / 2) := rfl

/-- Leading quadratic coefficient $A_\alpha = S_\alpha^4$ of the BPS/Xu–Zheng degeneration
inequality for vertex `α : Fin 3`. -/
def phDegenA (S : Fin 3 → ℝ) (α : Fin 3) : ℝ := S α ^ 4

lemma phDegenA_def (S : Fin 3 → ℝ) (α : Fin 3) : phDegenA S α = S α ^ 4 := rfl

/-- Linear quadratic coefficient
$B_\alpha = -2 S_\alpha^2 (S_\beta^2 \xi_\beta + S_\gamma^2 \xi_\gamma)$ with
$\xi_a = e^{-w_a}$. -/
noncomputable def phDegenB (S w : Fin 3 → ℝ) (α : Fin 3) : ℝ :=
  -2 * S α ^ 2 * (S (triNext α) ^ 2 * Real.exp (-w (triNext α)) +
    S (triPrev α) ^ 2 * Real.exp (-w (triPrev α)))

lemma phDegenB_def (S w : Fin 3 → ℝ) (α : Fin 3) :
    phDegenB S w α = -2 * S α ^ 2 * (S (triNext α) ^ 2 * Real.exp (-w (triNext α)) +
      S (triPrev α) ^ 2 * Real.exp (-w (triPrev α))) := rfl

/-- Discriminant
$\Delta_\alpha = 16 S_\alpha^4 S_\beta^2 S_\gamma^2 \xi_\beta \xi_\gamma
+ 16 S_\alpha^6 S_\beta^2 S_\gamma^2$ of the BPS/Xu–Zheng degeneration inequality. -/
noncomputable def phDegenDiscrim (S w : Fin 3 → ℝ) (α : Fin 3) : ℝ :=
  16 * S α ^ 4 * S (triNext α) ^ 2 * S (triPrev α) ^ 2 *
      Real.exp (-w (triNext α)) * Real.exp (-w (triPrev α)) +
    16 * S α ^ 6 * S (triNext α) ^ 2 * S (triPrev α) ^ 2

lemma phDegenDiscrim_def (S w : Fin 3 → ℝ) (α : Fin 3) :
    phDegenDiscrim S w α =
      16 * S α ^ 4 * S (triNext α) ^ 2 * S (triPrev α) ^ 2 *
          Real.exp (-w (triNext α)) * Real.exp (-w (triPrev α)) +
        16 * S α ^ 6 * S (triNext α) ^ 2 * S (triPrev α) ^ 2 := rfl

/-- Explicit degenerate region $U_\alpha$:
$\left\{ w \in \mathbb{R}^3 \;\middle|\; e^{-w_\alpha} \ge
\frac{-B_\alpha(w) + \sqrt{\Delta_\alpha(w)}}{2 A_\alpha} \right\}$. -/
noncomputable def phDegenSetU (d₀ : V → V → ℝ) (i j k : V) (α : Fin 3) : Set (Fin 3 → ℝ) :=
  let S := phTriHalfSinh d₀ i j k
  {w : Fin 3 → ℝ |
    (-phDegenB S w α + Real.sqrt (phDegenDiscrim S w α)) / (2 * phDegenA S α) ≤
      Real.exp (-w α)}

lemma phDegenSetU_def (d₀ : V → V → ℝ) (i j k : V) (α : Fin 3) :
    phDegenSetU d₀ i j k α =
      let S := phTriHalfSinh d₀ i j k
      {w : Fin 3 → ℝ |
        (-phDegenB S w α + Real.sqrt (phDegenDiscrim S w α)) / (2 * phDegenA S α) ≤
          Real.exp (-w α)} := rfl

/-- Explicit real-analytic boundary threshold function $\psi_\alpha(x, y)$ such that
$w \in U_\alpha \iff w_\alpha \le \psi_\alpha(w_{\mathrm{next}(\alpha)},
w_{\mathrm{prev}(\alpha)})$. -/
noncomputable def phDegenThresh (d₀ : V → V → ℝ) (i j k : V) (α : Fin 3) (x y : ℝ) : ℝ :=
  -Real.log (((phTriHalfSinh d₀ i j k (triNext α) ^ 2 * Real.exp (-x) +
      phTriHalfSinh d₀ i j k (triPrev α) ^ 2 * Real.exp (-y)) +
    Real.sqrt (4 * phTriHalfSinh d₀ i j k (triNext α) ^ 2 *
      phTriHalfSinh d₀ i j k (triPrev α) ^ 2 *
      (Real.exp (-x - y) + phTriHalfSinh d₀ i j k α ^ 2))) /
    phTriHalfSinh d₀ i j k α ^ 2)

lemma phDegenThresh_def (d₀ : V → V → ℝ) (i j k : V) (α : Fin 3) (x y : ℝ) :
    phDegenThresh d₀ i j k α x y =
      -Real.log (((phTriHalfSinh d₀ i j k (triNext α) ^ 2 * Real.exp (-x) +
          phTriHalfSinh d₀ i j k (triPrev α) ^ 2 * Real.exp (-y)) +
        Real.sqrt (4 * phTriHalfSinh d₀ i j k (triNext α) ^ 2 *
          phTriHalfSinh d₀ i j k (triPrev α) ^ 2 *
          (Real.exp (-x - y) + phTriHalfSinh d₀ i j k α ^ 2))) /
        phTriHalfSinh d₀ i j k α ^ 2) := rfl

private lemma phTriHalfSinh_pos {d₀ : V → V → ℝ} {i j k : V}
    (hdjk : 0 < d₀ j k) (hdik : 0 < d₀ i k) (hdij : 0 < d₀ i j) (α : Fin 3) :
    0 < phTriHalfSinh d₀ i j k α := by
  fin_cases α
  · exact Real.sinh_pos_iff.mpr (half_pos hdjk)
  · exact Real.sinh_pos_iff.mpr (half_pos hdik)
  · exact Real.sinh_pos_iff.mpr (half_pos hdij)

private lemma phDegenRatio_eq_threshExp {d₀ : V → V → ℝ} {i j k : V}
    (hdjk : 0 < d₀ j k) (hdik : 0 < d₀ i k) (hdij : 0 < d₀ i j) (w : Fin 3 → ℝ) (α : Fin 3) :
    let S := phTriHalfSinh d₀ i j k
    let b := S (triNext α) ^ 2 * Real.exp (-w (triNext α)) +
      S (triPrev α) ^ 2 * Real.exp (-w (triPrev α))
    let disc := 4 * S (triNext α) ^ 2 * S (triPrev α) ^ 2 *
      (Real.exp (-w (triNext α) - w (triPrev α)) + S α ^ 2)
    (-phDegenB S w α + Real.sqrt (phDegenDiscrim S w α)) / (2 * phDegenA S α) =
      (b + Real.sqrt disc) / S α ^ 2 := by
  intro S b disc
  have hSα : 0 < S α := phTriHalfSinh_pos hdjk hdik hdij α
  have hdisc_eq : phDegenDiscrim S w α = (2 * S α ^ 2) ^ 2 * disc := by
    dsimp [phDegenDiscrim, disc]
    rw [show -w (triNext α) - w (triPrev α) = -w (triNext α) + -w (triPrev α) by ring,
      Real.exp_add]
    ring
  rw [hdisc_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
    phDegenB_def, phDegenA_def]
  rw [show -(-2 * S α ^ 2 * (S (triNext α) ^ 2 * Real.exp (-w (triNext α)) +
      S (triPrev α) ^ 2 * Real.exp (-w (triPrev α)))) + 2 * S α ^ 2 * Real.sqrt disc =
    2 * S α ^ 2 * (b + Real.sqrt disc) by dsimp [b]; ring]
  field_simp [hSα.ne']

private lemma hyperCoshEdgeLen_zero_phTriEta_eq_xi {d₀ : V → V → ℝ} (i j k : V)
    (w : Fin 3 → ℝ) (m : Fin 3) :
    let S := phTriHalfSinh d₀ i j k
    hyperCoshEdgeLen (fun _ ↦ 0) (phTriEta d₀ i j k) w m =
      1 + 2 * S m ^ 2 / (Real.exp (-w (triNext m)) * Real.exp (-w (triPrev m))) := by
  intro S
  have hSm : phTriEta d₀ i j k m = 2 * S m ^ 2 := by fin_cases m <;> rfl
  rw [hyperCoshEdgeLen_def, hyperVertexCosh_zero, hyperVertexCosh_zero, hyperVertexSinh_zero,
    hyperVertexSinh_zero, one_mul, hSm, Real.exp_neg, Real.exp_neg]
  field_simp

private lemma phDegen_hyperGram_identity (S0 S1 S2 x0 x1 x2 : ℝ)
    (hx0 : x0 ≠ 0) (hx1 : x1 ≠ 0) (hx2 : x2 ≠ 0) :
    let c0 := 1 + 2 * S0 ^ 2 / (x1 * x2)
    let c1 := 1 + 2 * S1 ^ 2 / (x2 * x0)
    let c2 := 1 + 2 * S2 ^ 2 / (x0 * x1)
    let G := 1 + 2 * c0 * c1 * c2 - c0 ^ 2 - c1 ^ 2 - c2 ^ 2
    let Q := S0 ^ 4 * x0 ^ 2 - 2 * S0 ^ 2 * (S1 ^ 2 * x1 + S2 ^ 2 * x2) * x0 +
      ((S1 ^ 2 * x1 - S2 ^ 2 * x2) ^ 2 - 4 * S0 ^ 2 * S1 ^ 2 * S2 ^ 2)
    (-G) * (x0 * x1 * x2) ^ 2 = 4 * Q ∧
      (c0 - c1 * c2) * (x0 ^ 2 * x1 * x2) =
        2 * S0 ^ 2 * x0 ^ 2 - 2 * (S1 ^ 2 * x1 + S2 ^ 2 * x2) * x0 - 4 * S1 ^ 2 * S2 ^ 2 := by
  intro c0 c1 c2 G Q
  refine ⟨?_, ?_⟩
  · dsimp only [G, c0, c1, c2, Q]; field_simp; ring
  · dsimp only [c0, c1, c2]; field_simp; ring

private lemma phDegen_quad_ge_root_iff {A B C x : ℝ} (hA : 0 < A)
    (hC_disc : 0 ≤ B ^ 2 - 4 * A * C) :
    0 ≤ A * x ^ 2 + B * x + C ∧ 0 ≤ 2 * A * x + B ↔
      (-B + Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A) ≤ x := by
  set r := Real.sqrt (B ^ 2 - 4 * A * C)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = B ^ 2 - 4 * A * C := Real.sq_sqrt hC_disc
  have hfac : 4 * A * (A * x ^ 2 + B * x + C) = (2 * A * x + B - r) * (2 * A * x + B + r) := by
    linear_combination hr_sq
  constructor
  · rintro ⟨hQ, hlin⟩
    have hprod_nn : 0 ≤ (2 * A * x + B - r) * (2 * A * x + B + r) :=
      hfac ▸ mul_nonneg (by positivity) hQ
    have hsub : 0 ≤ 2 * A * x + B - r := by
      by_cases hsum : 2 * A * x + B + r = 0
      · have hzero : 2 * A * x + B = 0 := by linarith
        have hr0 : r = 0 := by linarith
        linarith
      · exact nonneg_of_mul_nonneg_left hprod_nn (lt_of_le_of_ne (by linarith) (Ne.symm hsum))
    rw [div_le_iff₀ (by positivity)]; linarith
  · intro hge
    have hge' : -B + r ≤ x * (2 * A) := (div_le_iff₀ (by positivity)).mp hge
    have hlin : 0 ≤ 2 * A * x + B := by linarith
    have hQ : 0 ≤ A * x ^ 2 + B * x + C :=
      nonneg_of_mul_nonneg_right (hfac.symm ▸ mul_nonneg (by linarith) (by linarith))
        (by positivity)
    exact ⟨hQ, hlin⟩

private lemma phDegen_zero_iff_algebraic {S0 S1 S2 x0 x1 x2 c0 c1 c2 A B C : ℝ}
    (hS0 : 0 < S0) (hS1 : 0 < S1) (hS2 : 0 < S2)
    (hx0 : 0 < x0) (hx1 : 0 < x1) (hx2 : 0 < x2)
    (hc1 : 1 < c1) (hc2 : 1 < c2) (hA_eq : A = S0 ^ 4)
    (hB_eq : B = -2 * S0 ^ 2 * (S1 ^ 2 * x1 + S2 ^ 2 * x2))
    (hC_eq : C = (S1 ^ 2 * x1 - S2 ^ 2 * x2) ^ 2 - 4 * S0 ^ 2 * S1 ^ 2 * S2 ^ 2)
    (hQ_eq : -(1 + 2 * c0 * c1 * c2 - c0 ^ 2 - c1 ^ 2 - c2 ^ 2) * (x0 * x1 * x2) ^ 2 =
      4 * (A * x0 ^ 2 + B * x0 + C))
    (hpoly2 : (c0 - c1 * c2) * (x0 ^ 2 * x1 * x2) =
      2 * S0 ^ 2 * x0 ^ 2 - 2 * (S1 ^ 2 * x1 + S2 ^ 2 * x2) * x0 - 4 * S1 ^ 2 * S2 ^ 2) :
    (0 ≤ A * x0 ^ 2 + B * x0 + C ∧ 0 ≤ 2 * A * x0 + B) ↔
      c1 * c2 + Real.sqrt (c1 ^ 2 - 1) * Real.sqrt (c2 ^ 2 - 1) ≤ c0 := by
  have hG_sq : -(1 + 2 * c0 * c1 * c2 - c0 ^ 2 - c1 ^ 2 - c2 ^ 2) =
      (c0 - c1 * c2) ^ 2 - (c1 ^ 2 - 1) * (c2 ^ 2 - 1) := by ring
  have hd1 : 0 < c1 ^ 2 - 1 := by nlinarith
  have hd2 : 0 < c2 ^ 2 - 1 := by nlinarith
  have hs12 : 0 < Real.sqrt (c1 ^ 2 - 1) * Real.sqrt (c2 ^ 2 - 1) := by positivity
  have hs12_sq : (Real.sqrt (c1 ^ 2 - 1) * Real.sqrt (c2 ^ 2 - 1)) ^ 2 =
      (c1 ^ 2 - 1) * (c2 ^ 2 - 1) := by
    rw [mul_pow, Real.sq_sqrt hd1.le, Real.sq_sqrt hd2.le]
  constructor
  · rintro ⟨hQ, hlin⟩
    have hid0 : S0 ^ 2 * (2 * S0 ^ 2 * x0 ^ 2 - 2 * (S1 ^ 2 * x1 + S2 ^ 2 * x2) * x0 -
          4 * S1 ^ 2 * S2 ^ 2) =
        2 * (A * x0 ^ 2 + B * x0 + C) +
          (2 * A * x0 + B) * (S1 ^ 2 * x1 + S2 ^ 2 * x2) / S0 ^ 2 +
          8 * S1 ^ 2 * S2 ^ 2 * x1 * x2 + 4 * S0 ^ 2 * S1 ^ 2 * S2 ^ 2 := by
      rw [hA_eq, hB_eq, hC_eq]
      rw [show (2 * S0 ^ 4 * x0 + -2 * S0 ^ 2 * (S1 ^ 2 * x1 + S2 ^ 2 * x2)) *
            (S1 ^ 2 * x1 + S2 ^ 2 * x2) / S0 ^ 2 =
          2 * (S0 ^ 2 * x0 - (S1 ^ 2 * x1 + S2 ^ 2 * x2)) *
            (S1 ^ 2 * x1 + S2 ^ 2 * x2) * (S0 ^ 2 / S0 ^ 2) by ring,
        div_self (sq_pos_of_pos hS0).ne']
      ring
    have hid : S0 ^ 2 * (c0 - c1 * c2) * (x0 ^ 2 * x1 * x2) =
        2 * (A * x0 ^ 2 + B * x0 + C) +
          (2 * A * x0 + B) * (S1 ^ 2 * x1 + S2 ^ 2 * x2) / S0 ^ 2 +
          8 * S1 ^ 2 * S2 ^ 2 * x1 * x2 + 4 * S0 ^ 2 * S1 ^ 2 * S2 ^ 2 := by
      rw [mul_assoc, hpoly2, hid0]
    have hterm1 : 0 ≤ 2 * (A * x0 ^ 2 + B * x0 + C) := by positivity
    have hterm2 : 0 ≤ (2 * A * x0 + B) * (S1 ^ 2 * x1 + S2 ^ 2 * x2) / S0 ^ 2 := by positivity
    have hterm3 : 0 < 8 * S1 ^ 2 * S2 ^ 2 * x1 * x2 := by positivity
    have hterm4 : 0 < 4 * S0 ^ 2 * S1 ^ 2 * S2 ^ 2 := by positivity
    have hpos_rhs : 0 < (c0 - c1 * c2) * (S0 ^ 2 * (x0 ^ 2 * x1 * x2)) := by
      have hpos : 0 < S0 ^ 2 * (c0 - c1 * c2) * (x0 ^ 2 * x1 * x2) := by rw [hid]; positivity
      linarith
    have hc_diff_pos : 0 < c0 - c1 * c2 := pos_of_mul_pos_left hpos_rhs (by positivity)
    have hG_le : 0 ≤ -(1 + 2 * c0 * c1 * c2 - c0 ^ 2 - c1 ^ 2 - c2 ^ 2) :=
      nonneg_of_mul_nonneg_left (hQ_eq ▸ mul_nonneg (by positivity) hQ) (by positivity)
    have hsq_ge : (Real.sqrt (c1 ^ 2 - 1) * Real.sqrt (c2 ^ 2 - 1)) ^ 2 ≤ (c0 - c1 * c2) ^ 2 := by
      linarith
    have hle_diff : Real.sqrt (c1 ^ 2 - 1) * Real.sqrt (c2 ^ 2 - 1) ≤ c0 - c1 * c2 :=
      le_of_sq_le_sq hsq_ge hc_diff_pos.le
    linarith
  · intro hle
    have hc_diff : Real.sqrt (c1 ^ 2 - 1) * Real.sqrt (c2 ^ 2 - 1) ≤ c0 - c1 * c2 := by linarith
    have hc_diff_pos : 0 < c0 - c1 * c2 := lt_of_lt_of_le hs12 hc_diff
    have hsq : (Real.sqrt (c1 ^ 2 - 1) * Real.sqrt (c2 ^ 2 - 1)) ^ 2 ≤ (c0 - c1 * c2) ^ 2 :=
      pow_le_pow_left₀ hs12.le hc_diff 2
    have hG_nn : 0 ≤ -(1 + 2 * c0 * c1 * c2 - c0 ^ 2 - c1 ^ 2 - c2 ^ 2) := by linarith
    have hQ : 0 ≤ A * x0 ^ 2 + B * x0 + C :=
      nonneg_of_mul_nonneg_right (hQ_eq ▸ mul_nonneg hG_nn (by positivity)) (by positivity)
    have h2 : (c0 - c1 * c2) * (x0 ^ 2 * x1 * x2) =
        (2 * A * x0 + B) * x0 / S0 ^ 2 - 4 * S1 ^ 2 * S2 ^ 2 := by
      rw [hA_eq, hB_eq]
      rw [show (2 * S0 ^ 4 * x0 + -2 * S0 ^ 2 * (S1 ^ 2 * x1 + S2 ^ 2 * x2)) * x0 / S0 ^ 2 =
          (2 * S0 ^ 2 * x0 - 2 * (S1 ^ 2 * x1 + S2 ^ 2 * x2)) * x0 * (S0 ^ 2 / S0 ^ 2) by
        ring, div_self (sq_pos_of_pos hS0).ne', hpoly2]
      ring
    have hprod_pos : 0 < (2 * A * x0 + B) * x0 / S0 ^ 2 := by
      have hlhs : 0 < (c0 - c1 * c2) * (x0 ^ 2 * x1 * x2) := by positivity
      have h4 : 0 < 4 * S1 ^ 2 * S2 ^ 2 := by positivity
      linarith
    have h1 : 0 < (2 * A * x0 + B) * x0 :=
      pos_of_mul_pos_left (by simpa [div_eq_mul_inv] using hprod_pos) (by positivity)
    exact ⟨hQ, (pos_of_mul_pos_left h1 hx0.le).le⟩

private lemma phDegenSetU_eq_hyperDegenRegion_zero {d₀ : V → V → ℝ} {i j k : V}
    (hdjk : 0 < d₀ j k) (hdik : 0 < d₀ i k) (hdij : 0 < d₀ i j) :
    phDegenSetU d₀ i j k 0 = hyperDegenRegion (fun _ ↦ 0) (phTriEta d₀ i j k) 0 := by
  ext w
  have hvalid : HyperParamValid (fun _ ↦ 0) w := fun _ h ↦ absurd h zero_ne_one
  have hstruct := hyperTriStructCond_zero_phTriEta hdjk hdik hdij
  have hc := fun m ↦ hstruct.one_lt_hyperCoshEdgeLen hvalid m
  set S := phTriHalfSinh d₀ i j k
  have hS0 := phTriHalfSinh_pos hdjk hdik hdij 0
  have hS1 := phTriHalfSinh_pos hdjk hdik hdij 1
  have hS2 := phTriHalfSinh_pos hdjk hdik hdij 2
  set x0 := Real.exp (-w 0); set x1 := Real.exp (-w 1); set x2 := Real.exp (-w 2)
  have hx0 := Real.exp_pos (-w 0); have hx1 := Real.exp_pos (-w 1)
  have hx2 := Real.exp_pos (-w 2)
  have hc0 : hyperCoshEdgeLen (fun _ ↦ 0) (phTriEta d₀ i j k) w 0 = 1 + 2 * S 0 ^ 2 / (x1 * x2) :=
    by simpa [S, x1, x2] using hyperCoshEdgeLen_zero_phTriEta_eq_xi i j k w 0
  have hc1 : hyperCoshEdgeLen (fun _ ↦ 0) (phTriEta d₀ i j k) w 1 = 1 + 2 * S 1 ^ 2 / (x2 * x0) :=
    by simpa [S, x2, x0] using hyperCoshEdgeLen_zero_phTriEta_eq_xi i j k w 1
  have hc2 : hyperCoshEdgeLen (fun _ ↦ 0) (phTriEta d₀ i j k) w 2 = 1 + 2 * S 2 ^ 2 / (x0 * x1) :=
    by simpa [S, x0, x1] using hyperCoshEdgeLen_zero_phTriEta_eq_xi i j k w 2
  set c0 := hyperCoshEdgeLen (fun _ ↦ 0) (phTriEta d₀ i j k) w 0
  set c1 := hyperCoshEdgeLen (fun _ ↦ 0) (phTriEta d₀ i j k) w 1
  set c2 := hyperCoshEdgeLen (fun _ ↦ 0) (phTriEta d₀ i j k) w 2
  obtain ⟨hpoly1, hpoly2⟩ := phDegen_hyperGram_identity (S 0) (S 1) (S 2) x0 x1 x2 hx0.ne' hx1.ne'
    hx2.ne'
  rw [← hc0, ← hc1, ← hc2] at hpoly1 hpoly2
  set A := phDegenA S 0; set B := phDegenB S w 0
  set C := (S 1 ^ 2 * x1 - S 2 ^ 2 * x2) ^ 2 - 4 * S 0 ^ 2 * S 1 ^ 2 * S 2 ^ 2
  have hA_eq : A = S 0 ^ 4 := rfl
  have hB_eq : B = -2 * S 0 ^ 2 * (S 1 ^ 2 * x1 + S 2 ^ 2 * x2) := rfl
  have hdisc_eq : B ^ 2 - 4 * A * C = phDegenDiscrim S w 0 := by
    rw [hA_eq, hB_eq, phDegenDiscrim_def, triNext_zero, triPrev_zero]; ring
  have hA_pos : 0 < A := by rw [hA_eq]; positivity
  have hdisc_nn : 0 ≤ B ^ 2 - 4 * A * C := by rw [hdisc_eq, phDegenDiscrim_def]; positivity
  rw [phDegenSetU_def, Set.mem_ofPred_eq, mem_hyperDegenRegion_iff, and_iff_right hvalid,
    triNext_zero, triPrev_zero]
  change (-B + Real.sqrt (phDegenDiscrim S w 0)) / (2 * A) ≤ x0 ↔
    hyperEdgeLen (fun _ ↦ 0) (phTriEta d₀ i j k) w 1 +
      hyperEdgeLen (fun _ ↦ 0) (phTriEta d₀ i j k) w 2 ≤
      hyperEdgeLen (fun _ ↦ 0) (phTriEta d₀ i j k) w 0
  rw [← hdisc_eq, ← phDegen_quad_ge_root_iff hA_pos hdisc_nn]
  have hQ_eq : -(1 + 2 * c0 * c1 * c2 - c0 ^ 2 - c1 ^ 2 - c2 ^ 2) * (x0 * x1 * x2) ^ 2 =
      4 * (A * x0 ^ 2 + B * x0 + C) := by
    rw [hA_eq, hB_eq]; dsimp only [C]; linear_combination hpoly1
  have hcosh_add : Real.cosh (hyperEdgeLen (fun _ ↦ 0) (phTriEta d₀ i j k) w 1 +
      hyperEdgeLen (fun _ ↦ 0) (phTriEta d₀ i j k) w 2) =
      c1 * c2 + Real.sqrt (c1 ^ 2 - 1) * Real.sqrt (c2 ^ 2 - 1) := by
    rw [Real.cosh_add, hyperEdgeLen_def, hyperEdgeLen_def, Real.cosh_arcosh (hc 1).le,
      Real.cosh_arcosh (hc 2).le, Real.sinh_arcosh (hc 1).le, Real.sinh_arcosh (hc 2).le]
  have hle_iff_cosh : hyperEdgeLen (fun _ ↦ 0) (phTriEta d₀ i j k) w 1 +
      hyperEdgeLen (fun _ ↦ 0) (phTriEta d₀ i j k) w 2 ≤
      hyperEdgeLen (fun _ ↦ 0) (phTriEta d₀ i j k) w 0 ↔
      c1 * c2 + Real.sqrt (c1 ^ 2 - 1) * Real.sqrt (c2 ^ 2 - 1) ≤ c0 := by
    have hl0 : 0 ≤ hyperEdgeLen (fun _ ↦ 0) (phTriEta d₀ i j k) w 0 :=
      (Real.arcosh_pos (hc 0)).le
    have hl12 : 0 ≤ hyperEdgeLen (fun _ ↦ 0) (phTriEta d₀ i j k) w 1 +
        hyperEdgeLen (fun _ ↦ 0) (phTriEta d₀ i j k) w 2 :=
      add_nonneg (Real.arcosh_pos (hc 1)).le (Real.arcosh_pos (hc 2)).le
    rw [← abs_of_nonneg hl12, ← abs_of_nonneg hl0, ← Real.cosh_le_cosh, hcosh_add]
    have hc0_cosh : Real.cosh (hyperEdgeLen (fun _ ↦ 0) (phTriEta d₀ i j k) w 0) = c0 := by
      rw [hyperEdgeLen_def, Real.cosh_arcosh (hc 0).le]
    rw [hc0_cosh]
  rw [hle_iff_cosh]
  exact phDegen_zero_iff_algebraic hS0 hS1 hS2 hx0 hx1 hx2 (hc 1) (hc 2) hA_eq hB_eq rfl hQ_eq
    hpoly2

private lemma phDegenSetU_perm {d₀ : V → V → ℝ} {i j k : V}
    (σ : Equiv.Perm (Fin 3)) (w : Fin 3 → ℝ) (α : Fin 3) :
    let S := phTriHalfSinh d₀ i j k
    (w ∘ σ) ∈
      {v : Fin 3 → ℝ |
        (-phDegenB (S ∘ σ) v α + Real.sqrt (phDegenDiscrim (S ∘ σ) v α)) /
            (2 * phDegenA (S ∘ σ) α) ≤
          Real.exp (-v α)} ↔
      w ∈ phDegenSetU d₀ i j k (σ α) := by
  intro S
  simp only [phDegenSetU_def, Set.mem_ofPred_eq, phDegenB_def, phDegenDiscrim_def, phDegenA_def,
    Function.comp_apply]
  rcases unordered_triNext_triPrev_perm σ α with ⟨hn, hp⟩ | ⟨hn, hp⟩
  · rw [hn, hp]
  · rw [hn, hp]
    have hb_eq : S (σ (triPrev α)) ^ 2 * Real.exp (-w (σ (triPrev α))) +
          S (σ (triNext α)) ^ 2 * Real.exp (-w (σ (triNext α))) =
        S (σ (triNext α)) ^ 2 * Real.exp (-w (σ (triNext α))) +
          S (σ (triPrev α)) ^ 2 * Real.exp (-w (σ (triPrev α))) := add_comm _ _
    have hd_eq : 16 * S (σ α) ^ 4 * S (σ (triPrev α)) ^ 2 * S (σ (triNext α)) ^ 2 *
          Real.exp (-w (σ (triPrev α))) * Real.exp (-w (σ (triNext α))) +
        16 * S (σ α) ^ 6 * S (σ (triPrev α)) ^ 2 * S (σ (triNext α)) ^ 2 =
        16 * S (σ α) ^ 4 * S (σ (triNext α)) ^ 2 * S (σ (triPrev α)) ^ 2 *
          Real.exp (-w (σ (triNext α))) * Real.exp (-w (σ (triPrev α))) +
        16 * S (σ α) ^ 6 * S (σ (triNext α)) ^ 2 * S (σ (triPrev α)) ^ 2 := by ring
    rw [hb_eq, hd_eq]

/-- Under positive initial edge lengths on `(i, j, k)`, `phDegenSetU d₀ i j k α` ($U_\alpha$)
coincides with `hyperDegenRegion (fun _ ↦ 0) (phTriEta d₀ i j k) α`. -/
theorem phDegenSetU_eq_hyperDegenRegion {d₀ : V → V → ℝ} {i j k : V}
    (hdjk : 0 < d₀ j k) (hdik : 0 < d₀ i k) (hdij : 0 < d₀ i j) (α : Fin 3) :
    phDegenSetU d₀ i j k α = hyperDegenRegion (fun _ ↦ 0) (phTriEta d₀ i j k) α := by
  fin_cases α
  · exact phDegenSetU_eq_hyperDegenRegion_zero hdjk hdik hdij
  · let d₁ : Fin 3 → Fin 3 → ℝ := fun a b ↦
      if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then d₀ i j
      else if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) then d₀ j k else d₀ i k
    have hd₁_01 : d₁ 0 1 = d₀ i j := by simp [d₁]
    have hd₁_02 : d₁ 0 2 = d₀ j k := by simp [d₁]
    have hd₁_12 : d₁ 1 2 = d₀ i k := by simp [d₁]
    have hS_eq : phTriHalfSinh d₁ 0 1 2 = phTriHalfSinh d₀ i j k ∘ Equiv.swap (0 : Fin 3) 1 := by
      ext m; fin_cases m
      · change Real.sinh (d₁ 1 2 / 2) = Real.sinh (d₀ i k / 2); rw [hd₁_12]
      · change Real.sinh (d₁ 0 2 / 2) = Real.sinh (d₀ j k / 2); rw [hd₁_02]
      · change Real.sinh (d₁ 0 1 / 2) = Real.sinh (d₀ i j / 2); rw [hd₁_01]
    have hη_eq : phTriEta d₁ 0 1 2 = phTriEta d₀ i j k ∘ Equiv.swap (0 : Fin 3) 1 := by
      ext m; fin_cases m
      · change 2 * Real.sinh (d₁ 1 2 / 2) ^ 2 = 2 * Real.sinh (d₀ i k / 2) ^ 2; rw [hd₁_12]
      · change 2 * Real.sinh (d₁ 0 2 / 2) ^ 2 = 2 * Real.sinh (d₀ j k / 2) ^ 2; rw [hd₁_02]
      · change 2 * Real.sinh (d₁ 0 1 / 2) ^ 2 = 2 * Real.sinh (d₀ i j / 2) ^ 2; rw [hd₁_01]
    have h0 := phDegenSetU_eq_hyperDegenRegion_zero (d₀ := d₁) (i := (0 : Fin 3)) (j := 1) (k := 2)
      (hd₁_12 ▸ hdik) (hd₁_02 ▸ hdjk) (hd₁_01 ▸ hdij)
    ext w
    have hmem : (w ∘ Equiv.swap (0 : Fin 3) 1) ∈ phDegenSetU d₁ 0 1 2 0 ↔
        (w ∘ Equiv.swap (0 : Fin 3) 1) ∈
          hyperDegenRegion (fun _ ↦ 0) (phTriEta d₁ 0 1 2) 0 := by rw [h0]
    rw [phDegenSetU_def, Set.mem_ofPred_eq, hS_eq, hη_eq] at hmem
    have hp := (phDegenSetU_perm (d₀ := d₀) (i := i) (j := j) (k := k)
      (Equiv.swap 0 1) w 0).symm
    have hr := hyperDegenRegion_perm_iff (Equiv.swap (0 : Fin 3) 1) (fun _ ↦ 0)
      (phTriEta d₀ i j k) w 0
    rw [show Equiv.swap (0 : Fin 3) 1 0 = 1 by decide] at hp hr
    exact hp.trans (hmem.trans hr)
  · let d₂ : Fin 3 → Fin 3 → ℝ := fun a b ↦
      if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then d₀ j k
      else if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) then d₀ i k else d₀ i j
    have hd₂_01 : d₂ 0 1 = d₀ j k := by simp [d₂]
    have hd₂_02 : d₂ 0 2 = d₀ i k := by simp [d₂]
    have hd₂_12 : d₂ 1 2 = d₀ i j := by simp [d₂]
    have hS_eq : phTriHalfSinh d₂ 0 1 2 = phTriHalfSinh d₀ i j k ∘ Equiv.swap (0 : Fin 3) 2 := by
      ext m; fin_cases m
      · change Real.sinh (d₂ 1 2 / 2) = Real.sinh (d₀ i j / 2); rw [hd₂_12]
      · change Real.sinh (d₂ 0 2 / 2) = Real.sinh (d₀ i k / 2); rw [hd₂_02]
      · change Real.sinh (d₂ 0 1 / 2) = Real.sinh (d₀ j k / 2); rw [hd₂_01]
    have hη_eq : phTriEta d₂ 0 1 2 = phTriEta d₀ i j k ∘ Equiv.swap (0 : Fin 3) 2 := by
      ext m; fin_cases m
      · change 2 * Real.sinh (d₂ 1 2 / 2) ^ 2 = 2 * Real.sinh (d₀ i j / 2) ^ 2; rw [hd₂_12]
      · change 2 * Real.sinh (d₂ 0 2 / 2) ^ 2 = 2 * Real.sinh (d₀ i k / 2) ^ 2; rw [hd₂_02]
      · change 2 * Real.sinh (d₂ 0 1 / 2) ^ 2 = 2 * Real.sinh (d₀ j k / 2) ^ 2; rw [hd₂_01]
    have h0 := phDegenSetU_eq_hyperDegenRegion_zero (d₀ := d₂) (i := (0 : Fin 3)) (j := 1) (k := 2)
      (hd₂_12 ▸ hdij) (hd₂_02 ▸ hdik) (hd₂_01 ▸ hdjk)
    ext w
    have hmem : (w ∘ Equiv.swap (0 : Fin 3) 2) ∈ phDegenSetU d₂ 0 1 2 0 ↔
        (w ∘ Equiv.swap (0 : Fin 3) 2) ∈
          hyperDegenRegion (fun _ ↦ 0) (phTriEta d₂ 0 1 2) 0 := by rw [h0]
    rw [phDegenSetU_def, Set.mem_ofPred_eq, hS_eq, hη_eq] at hmem
    have hp := (phDegenSetU_perm (d₀ := d₀) (i := i) (j := j) (k := k)
      (Equiv.swap 0 2) w 0).symm
    have hr := hyperDegenRegion_perm_iff (Equiv.swap (0 : Fin 3) 2) (fun _ ↦ 0)
      (phTriEta d₀ i j k) w 0
    rw [show Equiv.swap (0 : Fin 3) 2 0 = 2 by decide] at hp hr
    exact hp.trans (hmem.trans hr)

/-- The degenerate regions `phDegenSetU d₀ i j k α` are pairwise disjoint. -/
theorem phDegenSetU_pairwise_disjoint {d₀ : V → V → ℝ} {i j k : V}
    (hdjk : 0 < d₀ j k) (hdik : 0 < d₀ i k) (hdij : 0 < d₀ i j) :
    Pairwise fun α β ↦ Disjoint (phDegenSetU d₀ i j k α) (phDegenSetU d₀ i j k β) := by
  intro α β hab
  rw [phDegenSetU_eq_hyperDegenRegion hdjk hdik hdij α,
    phDegenSetU_eq_hyperDegenRegion hdjk hdik hdij β]
  exact hyperDegenRegion_pairwise_disjoint (hyperTriStructCond_zero_phTriEta hdjk hdik hdij) hab

/-- Admissible space complement decomposition:
$\Omega_{ijk}^H(d_0) = \mathbb{R}^3 \setminus \bigcup_{\alpha \in \mathrm{Fin}\, 3} U_\alpha$. -/
theorem phTriAdmissibleSpace_eq_univ_diff_iUnion {d₀ : V → V → ℝ} {i j k : V}
    (hdjk : 0 < d₀ j k) (hdik : 0 < d₀ i k) (hdij : 0 < d₀ i j) :
    phTriAdmissibleSpace d₀ i j k = Set.univ \ ⋃ α : Fin 3, phDegenSetU d₀ i j k α := by
  have hdiff := hyperParamValid_diff_hyperTriAdmissible
    (hyperTriStructCond_zero_phTriEta hdjk hdik hdij)
  have hU : {u : Fin 3 → ℝ | HyperParamValid (fun _ ↦ 0) u} = Set.univ := by
    ext u; simp [hyperParamValid_iff]
  have hIdx : hyperDegenIdx (fun _ ↦ 0) (phTriEta d₀ i j k) = Finset.univ := by
    ext α; simp only [mem_hyperDegenIdx, hyperDegenCoeff_def, zero_mul, sub_zero,
      Finset.mem_univ, iff_true]
    fin_cases α
    · have := phTriHalfSinh_pos hdjk hdik hdij 0
      simp only [Fin.zero_eta, Fin.isValue, phTriEta_zero]; positivity
    · have := phTriHalfSinh_pos hdjk hdik hdij 1
      simp only [Fin.mk_one, Fin.isValue, phTriEta_one]; positivity
    · have := phTriHalfSinh_pos hdjk hdik hdij 2
      simp only [Fin.reduceFinMk, phTriEta_two]; positivity
  rw [phTriAdmissibleSpace_eq_hyperUAdm hdjk hdik hdij, hyperUAdm_def]
  rw [hU, hIdx] at hdiff
  have hcomp : Set.univ \ {u : Fin 3 → ℝ |
      IsHyperTriAdmissible (fun _ ↦ 0) (phTriEta d₀ i j k) u} =
      ⋃ α : Fin 3, hyperDegenRegion (fun _ ↦ 0) (phTriEta d₀ i j k) α := by
    simpa using hdiff
  ext w
  simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_iUnion,
    phDegenSetU_eq_hyperDegenRegion hdjk hdik hdij]
  have hmem : w ∉ {u : Fin 3 → ℝ | IsHyperTriAdmissible (fun _ ↦ 0) (phTriEta d₀ i j k) u} ↔
      ∃ α : Fin 3, w ∈ hyperDegenRegion (fun _ ↦ 0) (phTriEta d₀ i j k) α := by
    have h := Set.ext_iff.mp hcomp w; simpa using h
  tauto

/-- Nonemptiness of the single-triangle admissible space. -/
theorem phTriAdmissibleSpace_nonempty {d₀ : V → V → ℝ} {i j k : V}
    (hdjk : 0 < d₀ j k) (hdik : 0 < d₀ i k) (hdij : 0 < d₀ i j) :
    (phTriAdmissibleSpace d₀ i j k).Nonempty := by
  rw [phTriAdmissibleSpace_eq_hyperUAdm hdjk hdik hdij, hyperUAdm_def]
  exact isHyperTriAdmissible_nonempty (hyperTriStructCond_zero_phTriEta hdjk hdik hdij)

private lemma mem_phDegenSetU_iff_le_thresh {d₀ : V → V → ℝ} {i j k : V}
    (hdjk : 0 < d₀ j k) (hdik : 0 < d₀ i k) (hdij : 0 < d₀ i j) (w : Fin 3 → ℝ) (α : Fin 3) :
    w ∈ phDegenSetU d₀ i j k α ↔
      w α ≤ phDegenThresh d₀ i j k α (w (triNext α)) (w (triPrev α)) := by
  rw [phDegenSetU_def, Set.mem_ofPred_eq, phDegenRatio_eq_threshExp hdjk hdik hdij w α,
    phDegenThresh_def]
  set S := phTriHalfSinh d₀ i j k
  have hS0 := phTriHalfSinh_pos hdjk hdik hdij α
  have hS1 := phTriHalfSinh_pos hdjk hdik hdij (triNext α)
  have hS2 := phTriHalfSinh_pos hdjk hdik hdij (triPrev α)
  set r := (S (triNext α) ^ 2 * Real.exp (-w (triNext α)) +
      S (triPrev α) ^ 2 * Real.exp (-w (triPrev α)) +
      Real.sqrt (4 * S (triNext α) ^ 2 * S (triPrev α) ^ 2 *
        (Real.exp (-w (triNext α) - w (triPrev α)) + S α ^ 2))) / S α ^ 2
  have hr_pos : 0 < r := by
    have hsqrt_pos : 0 < Real.sqrt (4 * S (triNext α) ^ 2 * S (triPrev α) ^ 2 *
        (Real.exp (-w (triNext α) - w (triPrev α)) + S α ^ 2)) :=
      Real.sqrt_pos.mpr (by positivity)
    dsimp [r]; positivity
  change r ≤ Real.exp (-w α) ↔ w α ≤ -Real.log r
  rw [← Real.exp_log hr_pos, Real.exp_le_exp, Real.log_exp]
  constructor <;> intro h <;> linarith

private lemma mem_phTriAdmissibleSpace_add_const_of_nonneg {d₀ : V → V → ℝ} {i j k : V}
    (hdjk : 0 < d₀ j k) (hdik : 0 < d₀ i k) (hdij : 0 < d₀ i j)
    {w : Fin 3 → ℝ} (hw : w ∈ phTriAdmissibleSpace d₀ i j k) {t : ℝ} (ht : 0 ≤ t) :
    (fun α ↦ w α + t) ∈ phTriAdmissibleSpace d₀ i j k := by
  rw [phTriAdmissibleSpace_eq_univ_diff_iUnion hdjk hdik hdij, Set.mem_sdiff,
    Set.mem_iUnion, not_exists] at hw ⊢
  refine ⟨trivial, fun α hmem ↦ hw.2 α ?_⟩
  rw [mem_phDegenSetU_iff_le_thresh hdjk hdik hdij] at hmem ⊢
  set S := phTriHalfSinh d₀ i j k
  have hSα := phTriHalfSinh_pos hdjk hdik hdij α
  have hS1 := phTriHalfSinh_pos hdjk hdik hdij (triNext α)
  have hS2 := phTriHalfSinh_pos hdjk hdik hdij (triPrev α)
  set x := w (triNext α); set y := w (triPrev α)
  set b0 := S (triNext α) ^ 2 * Real.exp (-x) + S (triPrev α) ^ 2 * Real.exp (-y)
  set disc0 := 4 * S (triNext α) ^ 2 * S (triPrev α) ^ 2 * (Real.exp (-x - y) + S α ^ 2)
  set bt := S (triNext α) ^ 2 * Real.exp (-(x + t)) + S (triPrev α) ^ 2 * Real.exp (-(y + t))
  set disct := 4 * S (triNext α) ^ 2 * S (triPrev α) ^ 2 *
    (Real.exp (-(x + t) - (y + t)) + S α ^ 2)
  have hbt : bt = Real.exp (-t) * b0 := by
    dsimp [bt, b0]
    rw [show -(x + t) = -t + -x by ring, show -(y + t) = -t + -y by ring,
      Real.exp_add, Real.exp_add]
    ring
  have hdisct : disct = Real.exp (-t) ^ 2 * (4 * S (triNext α) ^ 2 * S (triPrev α) ^ 2 *
      (Real.exp (-x - y) + Real.exp (2 * t) * S α ^ 2)) := by
    dsimp [disct]
    have hexp_split : Real.exp (-(x + t) - (y + t)) = Real.exp (-t) ^ 2 * Real.exp (-x - y) := by
      rw [show -(x + t) - (y + t) = (-t + -t) + (-x - y) by ring, Real.exp_add, Real.exp_add, sq]
    have hmul2 : Real.exp (-t) ^ 2 * Real.exp (2 * t) = 1 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]; ring_nf; exact Real.exp_zero
    rw [hexp_split]
    calc 4 * S (triNext α) ^ 2 * S (triPrev α) ^ 2 *
          (Real.exp (-t) ^ 2 * Real.exp (-x - y) + S α ^ 2)
        = Real.exp (-t) ^ 2 * (4 * S (triNext α) ^ 2 * S (triPrev α) ^ 2 * Real.exp (-x - y)) +
            (Real.exp (-t) ^ 2 * Real.exp (2 * t)) *
              (4 * S (triNext α) ^ 2 * S (triPrev α) ^ 2 * S α ^ 2) := by rw [hmul2]; ring
      _ = Real.exp (-t) ^ 2 * (4 * S (triNext α) ^ 2 * S (triPrev α) ^ 2 *
            (Real.exp (-x - y) + Real.exp (2 * t) * S α ^ 2)) := by ring
  have hdisc_le : Real.exp (-t) * Real.sqrt disc0 ≤ Real.sqrt disct := by
    rw [hdisct, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.exp_pos _).le
    have hexp_ge : 1 ≤ Real.exp (2 * t) := Real.one_le_exp (by linarith)
    have hmul_pos : 0 ≤ 4 * S (triNext α) ^ 2 * S (triPrev α) ^ 2 := by positivity
    dsimp only [disc0]
    refine mul_le_mul_of_nonneg_left ?_ hmul_pos
    nlinarith [sq_pos_of_pos hSα]
  have hrhs_ge : Real.exp (-t) * ((b0 + Real.sqrt disc0) / S α ^ 2) ≤
      (bt + Real.sqrt disct) / S α ^ 2 := by
    rw [hbt, show Real.exp (-t) * ((b0 + Real.sqrt disc0) / S α ^ 2) =
      (Real.exp (-t) * b0 + Real.exp (-t) * Real.sqrt disc0) / S α ^ 2 by ring]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  have hlog : phDegenThresh d₀ i j k α (x + t) (y + t) ≤ phDegenThresh d₀ i j k α x y + t := by
    rw [phDegenThresh_def, phDegenThresh_def]
    change -Real.log ((bt + Real.sqrt disct) / S α ^ 2) ≤
      -Real.log ((b0 + Real.sqrt disc0) / S α ^ 2) + t
    have hpos0 : 0 < (b0 + Real.sqrt disc0) / S α ^ 2 := by
      have hs : 0 < Real.sqrt disc0 := Real.sqrt_pos.mpr (by dsimp [disc0]; positivity)
      positivity
    have hlog_eq : -Real.log (Real.exp (-t) * ((b0 + Real.sqrt disc0) / S α ^ 2)) =
        -Real.log ((b0 + Real.sqrt disc0) / S α ^ 2) + t := by
      rw [Real.log_mul (Real.exp_pos _).ne' hpos0.ne', Real.log_exp]; ring
    linarith [Real.log_le_log (mul_pos (Real.exp_pos _) hpos0) hrhs_ge]
  dsimp only [x, y] at hlog
  change w α + t ≤ phDegenThresh d₀ i j k α (w (triNext α) + t) (w (triPrev α) + t) at hmem
  exact le_trans (by linarith : w α ≤ phDegenThresh d₀ i j k α (x + t) (y + t) - t) (by linarith)

/-- Contractibility of the single-triangle admissible space `phTriAdmissibleSpace d₀ i j k`. -/
theorem contractibleSpace_phTriAdmissibleSpace {d₀ : V → V → ℝ} {i j k : V}
    (hdjk : 0 < d₀ j k) (hdik : 0 < d₀ i k) (hdij : 0 < d₀ i j) :
    ContractibleSpace ↥(phTriAdmissibleSpace d₀ i j k) := by
  set S := phTriHalfSinh d₀ i j k
  have hc_pos : ∀ α : Fin 3, 0 < 2 * S (triNext α) * S (triPrev α) / S α := fun α ↦ by
    have h1 := phTriHalfSinh_pos hdjk hdik hdij α
    have h2 := phTriHalfSinh_pos hdjk hdik hdij (triNext α)
    have h3 := phTriHalfSinh_pos hdjk hdik hdij (triPrev α)
    positivity
  let M : ℝ := max (-Real.log (2 * S (triNext 0) * S (triPrev 0) / S 0))
    (max (-Real.log (2 * S (triNext 1) * S (triPrev 1) / S 1))
      (-Real.log (2 * S (triNext 2) * S (triPrev 2) / S 2)))
  have hM_mem : ∀ w : Fin 3 → ℝ, (∀ α : Fin 3, M ≤ w α) →
      w ∈ phTriAdmissibleSpace d₀ i j k := fun w hw ↦ by
    rw [phTriAdmissibleSpace_eq_univ_diff_iUnion hdjk hdik hdij, Set.mem_sdiff,
      Set.mem_iUnion, not_exists]
    refine ⟨trivial, fun α hmem ↦ ?_⟩
    rw [phDegenSetU_def, Set.mem_ofPred_eq, phDegenRatio_eq_threshExp hdjk hdik hdij w α] at hmem
    have hSα := phTriHalfSinh_pos hdjk hdik hdij α
    have hS1 := phTriHalfSinh_pos hdjk hdik hdij (triNext α)
    have hS2 := phTriHalfSinh_pos hdjk hdik hdij (triPrev α)
    have hMα : -Real.log (2 * S (triNext α) * S (triPrev α) / S α) ≤ M := by
      fin_cases α
      · exact le_max_left _ _
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    have hexp_lt : Real.exp (-w α) ≤ 2 * S (triNext α) * S (triPrev α) / S α := by
      calc Real.exp (-w α)
          ≤ Real.exp (Real.log (2 * S (triNext α) * S (triPrev α) / S α)) :=
            Real.exp_le_exp.mpr (by linarith [hw α, hMα])
        _ = 2 * S (triNext α) * S (triPrev α) / S α := Real.exp_log (hc_pos α)
    have hsqrt_gt : 2 * S (triNext α) * S (triPrev α) * S α <
        Real.sqrt (4 * S (triNext α) ^ 2 * S (triPrev α) ^ 2 *
          (Real.exp (-w (triNext α) - w (triPrev α)) + S α ^ 2)) := by
      rw [show 2 * S (triNext α) * S (triPrev α) * S α =
          Real.sqrt (4 * S (triNext α) ^ 2 * S (triPrev α) ^ 2 * S α ^ 2) by
        rw [show 4 * S (triNext α) ^ 2 * S (triPrev α) ^ 2 * S α ^ 2 =
          (2 * S (triNext α) * S (triPrev α) * S α) ^ 2 by ring, Real.sqrt_sq (by positivity)]]
      refine Real.sqrt_lt_sqrt (by positivity) ?_
      have hexp_pos : 0 < Real.exp (-w (triNext α) - w (triPrev α)) := Real.exp_pos _
      have hcoef : 0 < 4 * S (triNext α) ^ 2 * S (triPrev α) ^ 2 := by positivity
      nlinarith
    have hb_pos : 0 < S (triNext α) ^ 2 * Real.exp (-w (triNext α)) +
        S (triPrev α) ^ 2 * Real.exp (-w (triPrev α)) := by positivity
    have hratio_gt : 2 * S (triNext α) * S (triPrev α) / S α <
        (S (triNext α) ^ 2 * Real.exp (-w (triNext α)) +
          S (triPrev α) ^ 2 * Real.exp (-w (triPrev α)) +
          Real.sqrt (4 * S (triNext α) ^ 2 * S (triPrev α) ^ 2 *
            (Real.exp (-w (triNext α) - w (triPrev α)) + S α ^ 2))) / S α ^ 2 := by
      rw [div_lt_div_iff₀ hSα (sq_pos_of_pos hSα)]; nlinarith
    linarith
  let shift : (Fin 3 → ℝ) → ℝ := fun w ↦ max 0 (max (M - w 0) (max (M - w 1) (M - w 2)))
  have hshift_cont : Continuous shift := by dsimp [shift]; fun_prop
  have hshift_nn : ∀ w, 0 ≤ shift w := fun w ↦ le_max_left _ _
  have hshift_ge : ∀ w (α : Fin 3), M ≤ w α + shift w := fun w α ↦ by
    have hle : M - w α ≤ shift w := by
      fin_cases α
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
      · exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    linarith
  let p₀ : phTriAdmissibleSpace d₀ i j k := ⟨fun _ ↦ M, hM_mem _ fun _ ↦ le_rfl⟩
  let Hfun : unitInterval × phTriAdmissibleSpace d₀ i j k → Fin 3 → ℝ := fun tx α ↦
    if (tx.1 : ℝ) ≤ 1 / 2 then tx.2.1 α + (2 * (tx.1 : ℝ)) * shift tx.2.1
    else (2 - 2 * (tx.1 : ℝ)) * (tx.2.1 α + shift tx.2.1) + (2 * (tx.1 : ℝ) - 1) * M
  have hHfun_mem : ∀ tx, Hfun tx ∈ phTriAdmissibleSpace d₀ i j k := fun tx ↦ by
    dsimp only [Hfun]
    split_ifs with ht
    · exact mem_phTriAdmissibleSpace_add_const_of_nonneg hdjk hdik hdij tx.2.2
        (mul_nonneg (by linarith [tx.1.2.1]) (hshift_nn tx.2.1))
    · push Not at ht
      refine hM_mem _ fun α ↦ ?_
      have h1 : 0 ≤ 2 - 2 * (tx.1 : ℝ) := by linarith [tx.1.2.2]
      have h2 : 0 ≤ 2 * (tx.1 : ℝ) - 1 := by linarith
      nlinarith [hshift_ge tx.2.1 α]
  have hHfun_cont : Continuous Hfun := by
    refine continuous_pi fun α ↦ ?_
    have ht_cont :
        Continuous (fun tx : unitInterval × phTriAdmissibleSpace d₀ i j k ↦ (tx.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hw_cont : Continuous (fun tx : unitInterval × phTriAdmissibleSpace d₀ i j k ↦ tx.2.1) :=
      continuous_subtype_val.comp continuous_snd
    have hc1 : Continuous (fun tx : unitInterval × phTriAdmissibleSpace d₀ i j k ↦
        tx.2.1 α + (2 * (tx.1 : ℝ)) * shift tx.2.1) :=
      ((continuous_apply α).comp hw_cont).add ((continuous_const.mul ht_cont).mul
        (hshift_cont.comp hw_cont))
    have hc2 : Continuous (fun tx : unitInterval × phTriAdmissibleSpace d₀ i j k ↦
        (2 - 2 * (tx.1 : ℝ)) * (tx.2.1 α + shift tx.2.1) + (2 * (tx.1 : ℝ) - 1) * M) :=
      ((continuous_const.sub (continuous_const.mul ht_cont)).mul
        (((continuous_apply α).comp hw_cont).add (hshift_cont.comp hw_cont))).add
        (((continuous_const.mul ht_cont).sub continuous_const).mul continuous_const)
    refine Continuous.if (fun tx hfr ↦ ?_) hc1 hc2
    have hmem_fr := ht_cont.frontier_preimage_subset (Set.Iic (1 / 2 : ℝ)) hfr
    change (tx.1 : ℝ) ∈ frontier (Set.Iic (1 / 2 : ℝ)) at hmem_fr
    rw [frontier_Iic, Set.mem_singleton_iff] at hmem_fr
    rw [hmem_fr]; ring
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨p₀, ⟨⟨⟨fun tx ↦ ⟨Hfun tx, hHfun_mem tx⟩, hHfun_cont.subtype_mk _⟩, fun x ↦ ?_,
    fun x ↦ ?_⟩⟩⟩
  · ext α; simp [Hfun]
  · ext α; simp [Hfun, p₀]; norm_num

/-- Simply connectedness of the single-triangle admissible space `phTriAdmissibleSpace d₀ i j k`.
-/
theorem simplyConnectedSpace_phTriAdmissibleSpace {d₀ : V → V → ℝ} {i j k : V}
    (hdjk : 0 < d₀ j k) (hdik : 0 < d₀ i k) (hdij : 0 < d₀ i j) :
    SimplyConnectedSpace ↥(phTriAdmissibleSpace d₀ i j k) :=
  let _ := contractibleSpace_phTriAdmissibleSpace hdjk hdik hdij
  inferInstance

/-- Global real-analyticity (`ContDiff ℝ ω` on `ℝ × ℝ`) of the boundary threshold function
`phDegenThresh d₀ i j k α`. -/
theorem contDiff_analytic_phDegenThresh {d₀ : V → V → ℝ} {i j k : V}
    (hdjk : 0 < d₀ j k) (hdik : 0 < d₀ i k) (hdij : 0 < d₀ i j) (α : Fin 3) :
    ContDiff ℝ ω (fun p : ℝ × ℝ ↦ phDegenThresh d₀ i j k α p.1 p.2) := by
  set S := phTriHalfSinh d₀ i j k
  have hSα := phTriHalfSinh_pos hdjk hdik hdij α
  have hS1 := phTriHalfSinh_pos hdjk hdik hdij (triNext α)
  have hS2 := phTriHalfSinh_pos hdjk hdik hdij (triPrev α)
  have hb_cd : ContDiff ℝ ω (fun p : ℝ × ℝ ↦
      S (triNext α) ^ 2 * Real.exp (-p.1) + S (triPrev α) ^ 2 * Real.exp (-p.2)) :=
    (contDiff_const.mul (contDiff_fst.neg.exp)).add (contDiff_const.mul (contDiff_snd.neg.exp))
  have hdisc_cd : ContDiff ℝ ω (fun p : ℝ × ℝ ↦
      4 * S (triNext α) ^ 2 * S (triPrev α) ^ 2 * (Real.exp (-p.1 - p.2) + S α ^ 2)) :=
    contDiff_const.mul (((contDiff_fst.neg.sub contDiff_snd).exp).add contDiff_const)
  have hdisc_pos : ∀ p : ℝ × ℝ,
      4 * S (triNext α) ^ 2 * S (triPrev α) ^ 2 * (Real.exp (-p.1 - p.2) + S α ^ 2) ≠ 0 :=
    fun p ↦ (by positivity :
      0 < 4 * S (triNext α) ^ 2 * S (triPrev α) ^ 2 * (Real.exp (-p.1 - p.2) + S α ^ 2)).ne'
  have hnum_pos : ∀ p : ℝ × ℝ,
      (S (triNext α) ^ 2 * Real.exp (-p.1) + S (triPrev α) ^ 2 * Real.exp (-p.2) +
        Real.sqrt (4 * S (triNext α) ^ 2 * S (triPrev α) ^ 2 *
          (Real.exp (-p.1 - p.2) + S α ^ 2))) / S α ^ 2 ≠ 0 := fun p ↦ by
    have hs : 0 < Real.sqrt (4 * S (triNext α) ^ 2 * S (triPrev α) ^ 2 *
        (Real.exp (-p.1 - p.2) + S α ^ 2)) := Real.sqrt_pos.mpr (by positivity)
    positivity
  have hcd : ContDiff ℝ ω (fun p : ℝ × ℝ ↦
      -Real.log (((S (triNext α) ^ 2 * Real.exp (-p.1) + S (triPrev α) ^ 2 * Real.exp (-p.2)) +
        Real.sqrt (4 * S (triNext α) ^ 2 * S (triPrev α) ^ 2 *
          (Real.exp (-p.1 - p.2) + S α ^ 2))) / S α ^ 2)) :=
    (((hb_cd.add (hdisc_cd.sqrt hdisc_pos)).div_const (S α ^ 2)).log hnum_pos).neg
  simpa only [phDegenThresh] using hcd

/-- Characterization of the boundary $\partial U_\alpha$ as the graph of the real-analytic
function `phDegenThresh d₀ i j k α`. -/
theorem mem_frontier_phDegenSetU_iff {d₀ : V → V → ℝ} {i j k : V}
    (hdjk : 0 < d₀ j k) (hdik : 0 < d₀ i k) (hdij : 0 < d₀ i j) (w : Fin 3 → ℝ) (α : Fin 3) :
    w ∈ frontier (phDegenSetU d₀ i j k α) ↔
      w α = phDegenThresh d₀ i j k α (w (triNext α)) (w (triPrev α)) := by
  have hcont : Continuous (fun v : Fin 3 → ℝ ↦
      phDegenThresh d₀ i j k α (v (triNext α)) (v (triPrev α))) :=
    (contDiff_analytic_phDegenThresh hdjk hdik hdij α).continuous.comp
      (Continuous.prodMk (continuous_apply (triNext α)) (continuous_apply (triPrev α)))
  have hclosed : IsClosed (phDegenSetU d₀ i j k α) := by
    rw [show phDegenSetU d₀ i j k α = {v : Fin 3 → ℝ |
        v α ≤ phDegenThresh d₀ i j k α (v (triNext α)) (v (triPrev α))} from
      Set.ext fun v ↦ mem_phDegenSetU_iff_le_thresh hdjk hdik hdij v α]
    exact isClosed_le (continuous_apply α) hcont
  have hint : interior (phDegenSetU d₀ i j k α) =
      {v : Fin 3 → ℝ | v α < phDegenThresh d₀ i j k α (v (triNext α)) (v (triPrev α))} := by
    apply Subset.antisymm
    · intro v hv
      have hv_le : v α ≤ phDegenThresh d₀ i j k α (v (triNext α)) (v (triPrev α)) :=
        (mem_phDegenSetU_iff_le_thresh hdjk hdik hdij v α).mp (interior_subset hv)
      refine lt_of_le_of_ne hv_le fun heq ↦ ?_
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior v hv
      let v' : Fin 3 → ℝ := fun a ↦ if a = α then v α + r / 2 else v a
      have hv'_ball : v' ∈ Metric.ball v r := by
        rw [Metric.mem_ball, dist_pi_lt_iff hr]
        intro a; by_cases ha : a = α
        · subst ha; simp only [v', ↓reduceIte, Real.dist_eq, add_sub_cancel_left]
          rw [abs_of_pos (half_pos hr)]; linarith
        · simp [v', ha, hr]
      have hv'_le := (mem_phDegenSetU_iff_le_thresh hdjk hdik hdij v' α).mp
        (interior_subset (hball hv'_ball))
      simp only [v', ↓reduceIte, (triNext_ne_self α), (triPrev_ne_self α)] at hv'_le
      linarith
    · exact interior_maximal (fun v hv ↦
        (mem_phDegenSetU_iff_le_thresh hdjk hdik hdij v α).mpr hv.le)
        (isOpen_lt (continuous_apply α) hcont)
  rw [frontier, hclosed.closure_eq, hint, Set.mem_sdiff, Set.mem_ofPred_eq]
  change w ∈ phDegenSetU d₀ i j k α ∧ ¬ w α < phDegenThresh d₀ i j k α (w (triNext α))
      (w (triPrev α)) ↔ _
  rw [mem_phDegenSetU_iff_le_thresh hdjk hdik hdij]
  exact ⟨fun ⟨hle, hnot⟩ ↦ le_antisymm hle (not_lt.mp hnot), fun heq ↦ ⟨heq.le, not_lt.mpr heq.ge⟩⟩

/-- The frontier of the admissible space equals the union of the real-analytic boundary
hypersurfaces $\bigcup_\alpha \partial U_\alpha$. -/
theorem frontier_phTriAdmissibleSpace {d₀ : V → V → ℝ} {i j k : V}
    (hdjk : 0 < d₀ j k) (hdik : 0 < d₀ i k) (hdij : 0 < d₀ i j) :
    frontier (phTriAdmissibleSpace d₀ i j k) = ⋃ α : Fin 3, frontier (phDegenSetU d₀ i j k α) := by
  have hclosed_U (α : Fin 3) : IsClosed (phDegenSetU d₀ i j k α) := by
    have hcont : Continuous (fun v : Fin 3 → ℝ ↦
        phDegenThresh d₀ i j k α (v (triNext α)) (v (triPrev α))) :=
      (contDiff_analytic_phDegenThresh hdjk hdik hdij α).continuous.comp
        (Continuous.prodMk (continuous_apply (triNext α)) (continuous_apply (triPrev α)))
    rw [show phDegenSetU d₀ i j k α = {v : Fin 3 → ℝ |
        v α ≤ phDegenThresh d₀ i j k α (v (triNext α)) (v (triPrev α))} from
      Set.ext fun v ↦ mem_phDegenSetU_iff_le_thresh hdjk hdik hdij v α]
    exact isClosed_le (continuous_apply α) hcont
  have hclosed_union : IsClosed (⋃ α : Fin 3, phDegenSetU d₀ i j k α) :=
    isClosed_iUnion_of_finite hclosed_U
  have hcomp : phTriAdmissibleSpace d₀ i j k = (⋃ α : Fin 3, phDegenSetU d₀ i j k α)ᶜ := by
    rw [phTriAdmissibleSpace_eq_univ_diff_iUnion hdjk hdik hdij]
    ext w; simp
  have hfr_eq : frontier (phTriAdmissibleSpace d₀ i j k) =
      frontier (⋃ α : Fin 3, phDegenSetU d₀ i j k α) := by
    rw [hcomp, frontier_compl]
  rw [hfr_eq]
  ext w; simp only [Set.mem_iUnion]
  constructor
  · intro hfr
    have hw_mem : w ∈ ⋃ α : Fin 3, phDegenSetU d₀ i j k α := by
      rw [← hclosed_union.closure_eq]; exact hfr.1
    obtain ⟨α, hα⟩ := Set.mem_iUnion.mp hw_mem
    refine ⟨α, subset_closure hα, fun hint ↦ hfr.2 (interior_mono (Set.subset_iUnion _ α) hint)⟩
  · rintro ⟨α, hα_fr⟩
    refine ⟨subset_closure (Set.mem_iUnion.mpr ⟨α, hclosed_U α |>.closure_eq ▸ hα_fr.1⟩), ?_⟩
    intro hint
    have hdisj : Disjoint (phDegenSetU d₀ i j k α)
        (⋃ (β : Fin 3) (_ : β ≠ α), phDegenSetU d₀ i j k β) := by
      rw [Set.disjoint_iUnion_right]; intro β; rw [Set.disjoint_iUnion_right]; intro hβα
      exact phDegenSetU_pairwise_disjoint hdjk hdik hdij hβα.symm
    have hclosed_rest : IsClosed (⋃ (β : Fin 3) (_ : β ≠ α), phDegenSetU d₀ i j k β) :=
      isClosed_iUnion_of_finite fun β ↦ isClosed_iUnion_of_finite fun _ ↦ hclosed_U β
    let W : Set (Fin 3 → ℝ) := (⋃ (β : Fin 3) (_ : β ≠ α), phDegenSetU d₀ i j k β)ᶜ
    have hw_W : w ∈ W := fun hmem ↦
      Set.disjoint_left.mp hdisj ((hclosed_U α).closure_eq ▸ hα_fr.1) hmem
    have hsub : W ∩ interior (⋃ β : Fin 3, phDegenSetU d₀ i j k β) ⊆ phDegenSetU d₀ i j k α := by
      intro v ⟨hvW, hv_int⟩
      obtain ⟨β, hβ⟩ := Set.mem_iUnion.mp (interior_subset hv_int)
      by_cases hβα : β = α
      · rwa [← hβα]
      · exact False.elim (hvW (Set.mem_iUnion.mpr ⟨β, Set.mem_iUnion.mpr ⟨hβα, hβ⟩⟩))
    exact hα_fr.2 (interior_maximal hsub (hclosed_rest.isOpen_compl.inter isOpen_interior)
      ⟨hw_W, hint⟩)

/-- On `phTriAdmissibleSpace d₀ i j k`, `phTriAngleExt` agrees with `phTriAngle`. -/
theorem phTriAngleExt_of_mem_phTriAdmissibleSpace {d₀ : V → V → ℝ} {u : V → ℝ} {i j k : V}
    (hdjk : 0 < d₀ j k) (hdik : 0 < d₀ i k) (hdij : 0 < d₀ i j)
    (hu : ![u i, u j, u k] ∈ phTriAdmissibleSpace d₀ i j k) :
    phTriAngleExt d₀ u i j k = phTriAngle (hyperConformalScale u d₀) i j k := by
  rw [phTriAdmissibleSpace_eq_hyperUAdm hdjk hdik hdij, mem_hyperUAdm_iff] at hu
  exact phTriAngleExt_of_admissible hdjk.le hdik.le hdij.le hu

/-- On `phDegenSetU d₀ i j k 0` ($U_i$), `phTriAngleExt` equals $\pi$. -/
theorem phTriAngleExt_of_mem_phDegenSetU_zero {d₀ : V → V → ℝ} {u : V → ℝ} {i j k : V}
    (hdjk : 0 < d₀ j k) (hdik : 0 < d₀ i k) (hdij : 0 < d₀ i j)
    (hu : ![u i, u j, u k] ∈ phDegenSetU d₀ i j k 0) :
    phTriAngleExt d₀ u i j k = Real.pi := by
  rw [phDegenSetU_eq_hyperDegenRegion hdjk hdik hdij 0] at hu
  exact hyperAngleExt_of_mem_degenRegion hu

/-- On `phDegenSetU d₀ i j k 1 ∪ phDegenSetU d₀ i j k 2` ($U_j \cup U_k$), `phTriAngleExt`
equals `0`. -/
theorem phTriAngleExt_of_mem_phDegenSetU_one_or_two {d₀ : V → V → ℝ} {u : V → ℝ} {i j k : V}
    (hdjk : 0 < d₀ j k) (hdik : 0 < d₀ i k) (hdij : 0 < d₀ i j)
    (hu : ![u i, u j, u k] ∈ phDegenSetU d₀ i j k 1 ∪ phDegenSetU d₀ i j k 2) :
    phTriAngleExt d₀ u i j k = 0 := by
  have hstruct := hyperTriStructCond_zero_phTriEta hdjk hdik hdij
  rcases hu with h1 | h2
  · rw [phDegenSetU_eq_hyperDegenRegion hdjk hdik hdij 1] at h1
    exact hyperAngleExt_of_mem_degenRegion_of_ne hstruct h1 (by decide)
  · rw [phDegenSetU_eq_hyperDegenRegion hdjk hdik hdij 2] at h2
    exact hyperAngleExt_of_mem_degenRegion_of_ne hstruct h2 (by decide)

/-- The extended interior angle `w ↦ hyperAngleExt (fun _ ↦ 0) (phTriEta d₀ i j k) w r` is
globally continuous on `Fin 3 → ℝ`. -/
theorem continuous_hyperAngleExt_zero_phTriEta {d₀ : V → V → ℝ} {i j k : V}
    (hdjk : 0 < d₀ j k) (hdik : 0 < d₀ i k) (hdij : 0 < d₀ i j) (r : Fin 3) :
    Continuous (fun w : Fin 3 → ℝ ↦ hyperAngleExt (fun _ ↦ 0) (phTriEta d₀ i j k) w r) := by
  have hcont := continuousOn_hyperAngleExt (hyperTriStructCond_zero_phTriEta hdjk hdik hdij) r
  rwa [hyperUDom_def, show {u : Fin 3 → ℝ | HyperParamValid (fun _ ↦ 0) u} = Set.univ by
    ext u; simp [hyperParamValid_iff], continuousOn_univ] at hcont

/-- Continuity of the extended combinatorial curvature `w ↦ extHyperCurvature T d₀ (Function.extend
Subtype.val w 0) i` on any finite 1-ring carrier `S : Finset V`. -/
theorem continuous_extHyperCurvature {T : AbstractSimplicialComplex V}
    (hT : IsInfTriangulatedSurface T) {d₀ : V → V → ℝ} (hd₀ : IsPHMetric T d₀)
    {i : V} {S : Finset V} (hi : i ∈ S) (hS : ∀ j : V, T.oneSkeleton.Adj i j → j ∈ S) :
    Continuous (fun w : S → ℝ ↦ extHyperCurvature T d₀ (Function.extend Subtype.val w 0) i) := by
  obtain ⟨m, hm, c, hc_inj, hverts, hadj_cyc, hc_adj, htri_c⟩ :=
    exists_cyclic_enum_triangles (hT.isLinkCycle i)
  have hm0 : 0 < m := by omega
  let nxt := cycNext hm0
  have hc_mem (r : Fin m) : c r ∈ S := hS (c r) (hc_adj r)
  have hext (w : S → ℝ) (v : V) (hv : v ∈ S) : Function.extend Subtype.val w 0 v = w ⟨v, hv⟩ :=
    Subtype.val_injective.extend_apply w 0 ⟨v, hv⟩
  have hfun : (fun w : S → ℝ ↦ extHyperCurvature T d₀ (Function.extend Subtype.val w 0) i) =
      fun w ↦ 2 * Real.pi - ∑ r : Fin m, hyperAngleExt (fun _ ↦ 0)
        (phTriEta d₀ i (c r) (c (nxt r)))
        ![w ⟨i, hi⟩, w ⟨c r, hc_mem r⟩, w ⟨c (nxt r), hc_mem (nxt r)⟩] 0 := by
    ext w
    rw [extHyperCurvature_eq_two_pi_sub_sum_cyclic hd₀.symm _ hm c hc_inj hverts hadj_cyc]
    congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [phTriAngleExt_def, hext w i hi, hext w (c r) (hc_mem r), hext w (c (nxt r))
      (hc_mem (nxt r))]
  rw [hfun]
  refine continuous_const.sub (continuous_finsetSum Finset.univ fun r _ ↦ ?_)
  have htr := htri_c r
  have hc := continuous_hyperAngleExt_zero_phTriEta (hd₀.pos_23 htr) (hd₀.pos_13 htr)
    (hd₀.pos_12 htr) 0
  exact hc.comp (continuous_pi fun a ↦ by fin_cases a <;> exact continuous_apply _)

/-- Boundary blowup of `hyperEdgeWeight ... 2` to $+\infty$ at
`wbar ∈ frontier (phDegenSetU d₀ i j k 0)`. -/
theorem tendsto_hyperEdgeWeight_two_atTop_of_frontier_phDegenSetU_zero
    {d₀ : V → V → ℝ} {i j k : V} (hdjk : 0 < d₀ j k) (hdik : 0 < d₀ i k) (hdij : 0 < d₀ i j)
    {wbar : Fin 3 → ℝ} (hfr : wbar ∈ frontier (phDegenSetU d₀ i j k 0)) :
    Tendsto (fun w : Fin 3 → ℝ ↦ hyperEdgeWeight (fun _ ↦ 0) (phTriEta d₀ i j k) w 2)
      (𝓝[phTriAdmissibleSpace d₀ i j k] wbar) atTop := by
  have hwbar : HyperParamValid (fun _ ↦ 0) wbar := fun _ h ↦ absurd h zero_ne_one
  rw [phDegenSetU_eq_hyperDegenRegion hdjk hdik hdij 0] at hfr
  rw [phTriAdmissibleSpace_eq_hyperUAdm hdjk hdik hdij, hyperUAdm_def]
  exact tendsto_hyperEdgeWeight_atTop_of_frontier
    (hyperTriStructCond_zero_phTriEta hdjk hdik hdij) hwbar hfr (by decide)

/-- Boundary blowup of `hyperEdgeWeight ... 1` to $+\infty$ at
`wbar ∈ frontier (phDegenSetU d₀ i j k 0)`. -/
theorem tendsto_hyperEdgeWeight_one_atTop_of_frontier_phDegenSetU_zero
    {d₀ : V → V → ℝ} {i j k : V} (hdjk : 0 < d₀ j k) (hdik : 0 < d₀ i k) (hdij : 0 < d₀ i j)
    {wbar : Fin 3 → ℝ} (hfr : wbar ∈ frontier (phDegenSetU d₀ i j k 0)) :
    Tendsto (fun w : Fin 3 → ℝ ↦ hyperEdgeWeight (fun _ ↦ 0) (phTriEta d₀ i j k) w 1)
      (𝓝[phTriAdmissibleSpace d₀ i j k] wbar) atTop := by
  have hwbar : HyperParamValid (fun _ ↦ 0) wbar := fun _ h ↦ absurd h zero_ne_one
  rw [phDegenSetU_eq_hyperDegenRegion hdjk hdik hdij 0] at hfr
  rw [phTriAdmissibleSpace_eq_hyperUAdm hdjk hdik hdij, hyperUAdm_def]
  exact tendsto_hyperEdgeWeight_atTop_of_frontier
    (hyperTriStructCond_zero_phTriEta hdjk hdik hdij) hwbar hfr (by decide)

/-- Boundary blowup of $\frac{\partial \mathrm{Area}(\triangle ijk)}{\partial u_i}$ to $+\infty$
at `wbar ∈ frontier (phDegenSetU d₀ i j k 0)`. -/
theorem tendsto_areaPartial_atTop_of_frontier_phDegenSetU_zero
    {d₀ : V → V → ℝ} {i j k : V} (hdjk : 0 < d₀ j k) (hdik : 0 < d₀ i k) (hdij : 0 < d₀ i j)
    {wbar : Fin 3 → ℝ} (hfr : wbar ∈ frontier (phDegenSetU d₀ i j k 0)) :
    Tendsto (fun w : Fin 3 → ℝ ↦
        (hyperCoshEdgeLen (fun _ ↦ 0) (phTriEta d₀ i j k) w 1 - 1) *
            hyperEdgeWeight (fun _ ↦ 0) (phTriEta d₀ i j k) w 1 +
          (hyperCoshEdgeLen (fun _ ↦ 0) (phTriEta d₀ i j k) w 2 - 1) *
            hyperEdgeWeight (fun _ ↦ 0) (phTriEta d₀ i j k) w 2)
      (𝓝[phTriAdmissibleSpace d₀ i j k] wbar) atTop := by
  have hstruct := hyperTriStructCond_zero_phTriEta hdjk hdik hdij
  have hwbar : HyperParamValid (fun _ ↦ 0) wbar := fun _ h ↦ absurd h zero_ne_one
  have hc1_wbar := hstruct.one_lt_hyperCoshEdgeLen hwbar 1
  have hc2_wbar := hstruct.one_lt_hyperCoshEdgeLen hwbar 2
  have hcont1 := (continuousOn_hyperCoshEdgeLen (fun _ ↦ Or.inl rfl) (phTriEta d₀ i j k) 1
    ).continuousAt ((isOpen_hyperParamValid _).mem_nhds hwbar)
  have hcont2 := (continuousOn_hyperCoshEdgeLen (fun _ ↦ Or.inl rfl) (phTriEta d₀ i j k) 2
    ).continuousAt ((isOpen_hyperParamValid _).mem_nhds hwbar)
  have hev_c1 : ∀ᶠ w in 𝓝[phTriAdmissibleSpace d₀ i j k] wbar,
      (hyperCoshEdgeLen (fun _ ↦ 0) (phTriEta d₀ i j k) wbar 1 - 1) / 2 ≤
        hyperCoshEdgeLen (fun _ ↦ 0) (phTriEta d₀ i j k) w 1 - 1 :=
    ((hcont1.sub continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds).eventually
      (le_mem_nhds (by linarith :
        (hyperCoshEdgeLen (fun _ ↦ 0) (phTriEta d₀ i j k) wbar 1 - 1) / 2 <
          hyperCoshEdgeLen (fun _ ↦ 0) (phTriEta d₀ i j k) wbar 1 - 1))
  have hev_c2 : ∀ᶠ w in 𝓝[phTriAdmissibleSpace d₀ i j k] wbar,
      0 ≤ hyperCoshEdgeLen (fun _ ↦ 0) (phTriEta d₀ i j k) w 2 - 1 :=
    ((hcont2.sub continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds).eventually
      (le_mem_nhds (by linarith : (0 : ℝ) <
        hyperCoshEdgeLen (fun _ ↦ 0) (phTriEta d₀ i j k) wbar 2 - 1))
  have ht1 := tendsto_hyperEdgeWeight_one_atTop_of_frontier_phDegenSetU_zero hdjk hdik hdij hfr
  have ht2 := tendsto_hyperEdgeWeight_two_atTop_of_frontier_phDegenSetU_zero hdjk hdik hdij hfr
  have hpos1 : 0 < (hyperCoshEdgeLen (fun _ ↦ 0) (phTriEta d₀ i j k) wbar 1 - 1) / 2 := by
    linarith
  refine tendsto_atTop.mpr fun M ↦ ?_
  filter_upwards [hev_c1, hev_c2,
    tendsto_atTop.mp ht1
      (max (M / ((hyperCoshEdgeLen (fun _ ↦ 0) (phTriEta d₀ i j k) wbar 1 - 1) / 2)) 0),
    tendsto_atTop.mp ht2 0] with w hc1 hc2 hw1 hw2
  have h1 : M ≤ (hyperCoshEdgeLen (fun _ ↦ 0) (phTriEta d₀ i j k) w 1 - 1) *
      hyperEdgeWeight (fun _ ↦ 0) (phTriEta d₀ i j k) w 1 := by
    have ha : M / ((hyperCoshEdgeLen (fun _ ↦ 0) (phTriEta d₀ i j k) wbar 1 - 1) / 2) ≤
        hyperEdgeWeight (fun _ ↦ 0) (phTriEta d₀ i j k) w 1 := (le_max_left _ _).trans hw1
    have hb : 0 ≤ hyperEdgeWeight (fun _ ↦ 0) (phTriEta d₀ i j k) w 1 :=
      (le_max_right _ _).trans hw1
    calc M = ((hyperCoshEdgeLen (fun _ ↦ 0) (phTriEta d₀ i j k) wbar 1 - 1) / 2) *
          (M / ((hyperCoshEdgeLen (fun _ ↦ 0) (phTriEta d₀ i j k) wbar 1 - 1) / 2)) := by
            field_simp [hpos1.ne']
      _ ≤ (hyperCoshEdgeLen (fun _ ↦ 0) (phTriEta d₀ i j k) w 1 - 1) *
          hyperEdgeWeight (fun _ ↦ 0) (phTriEta d₀ i j k) w 1 := by
        by_cases hM : 0 ≤ M / ((hyperCoshEdgeLen (fun _ ↦ 0) (phTriEta d₀ i j k) wbar 1 - 1) / 2)
        · exact mul_le_mul hc1 ha hM (by linarith)
        · have hM_neg : M < 0 := by
            by_contra! hnn
            exact hM (div_nonneg hnn hpos1.le)
          have hrhs_nn : 0 ≤ (hyperCoshEdgeLen (fun _ ↦ 0) (phTriEta d₀ i j k) w 1 - 1) *
              hyperEdgeWeight (fun _ ↦ 0) (phTriEta d₀ i j k) w 1 :=
            mul_nonneg (by linarith) hb
          calc ((hyperCoshEdgeLen (fun _ ↦ 0) (phTriEta d₀ i j k) wbar 1 - 1) / 2) *
                (M / ((hyperCoshEdgeLen (fun _ ↦ 0) (phTriEta d₀ i j k) wbar 1 - 1) / 2))
              = M := by field_simp [hpos1.ne']
            _ ≤ _ := hM_neg.le.trans hrhs_nn
  have h2 : 0 ≤ (hyperCoshEdgeLen (fun _ ↦ 0) (phTriEta d₀ i j k) w 2 - 1) *
      hyperEdgeWeight (fun _ ↦ 0) (phTriEta d₀ i j k) w 2 := mul_nonneg hc2 hw2
  linarith

/-- Boundary blowup of $\frac{\partial \theta_i^{jk}}{\partial u_i}$ (`-hyperTriJacobian ... 0 0`)
to $-\infty$ at `wbar ∈ frontier (phDegenSetU d₀ i j k 0)`. -/
theorem tendsto_angleDiagPartial_atBot_of_frontier_phDegenSetU_zero
    {d₀ : V → V → ℝ} {i j k : V} (hdjk : 0 < d₀ j k) (hdik : 0 < d₀ i k) (hdij : 0 < d₀ i j)
    {wbar : Fin 3 → ℝ} (hfr : wbar ∈ frontier (phDegenSetU d₀ i j k 0)) :
    Tendsto (fun w : Fin 3 → ℝ ↦ -hyperTriJacobian (fun _ ↦ 0) (phTriEta d₀ i j k) w 0 0)
      (𝓝[phTriAdmissibleSpace d₀ i j k] wbar) atBot := by
  have hwbar : HyperParamValid (fun _ ↦ 0) wbar := fun _ h ↦ absurd h zero_ne_one
  rw [phDegenSetU_eq_hyperDegenRegion hdjk hdik hdij 0] at hfr
  rw [phTriAdmissibleSpace_eq_hyperUAdm hdjk hdik hdij, hyperUAdm_def]
  exact tendsto_neg_atTop_atBot.comp
    (tendsto_hyperTriJacobian_diag_atTop_of_frontier
      (hyperTriStructCond_zero_phTriEta hdjk hdik hdij) hwbar hfr)

/-- Around any boundary point `wbar ∈ frontier (phDegenSetU d₀ i j k r)`, the extended angle is not
Lipschitz on `Metric.ball wbar ρ`. -/
theorem not_lipschitzOnWith_hyperAngleExt_zero_phTriEta {d₀ : V → V → ℝ} {i j k : V}
    (hdjk : 0 < d₀ j k) (hdik : 0 < d₀ i k) (hdij : 0 < d₀ i j) {r : Fin 3}
    {wbar : Fin 3 → ℝ} (hfr : wbar ∈ frontier (phDegenSetU d₀ i j k r)) {ρ : ℝ} (hρ : 0 < ρ)
    (K : NNReal) :
    ¬ LipschitzOnWith K (fun w : Fin 3 → ℝ ↦ hyperAngleExt (fun _ ↦ 0) (phTriEta d₀ i j k) w r)
      (Metric.ball wbar ρ) := by
  have hwbar : HyperParamValid (fun _ ↦ 0) wbar := fun _ h ↦ absurd h zero_ne_one
  rw [phDegenSetU_eq_hyperDegenRegion hdjk hdik hdij r] at hfr
  exact not_lipschitzOnWith_hyperAngleExt (hyperTriStructCond_zero_phTriEta hdjk hdik hdij) hwbar
    hfr hρ K

/-- The extended interior angle is not globally Lipschitz on `Fin 3 → ℝ`. -/
theorem not_lipschitzWith_hyperAngleExt_zero_phTriEta {d₀ : V → V → ℝ} {i j k : V}
    (hdjk : 0 < d₀ j k) (hdik : 0 < d₀ i k) (hdij : 0 < d₀ i j) (r : Fin 3) (K : NNReal) :
    ¬ LipschitzWith K (fun w : Fin 3 → ℝ ↦ hyperAngleExt (fun _ ↦ 0) (phTriEta d₀ i j k) w r) := by
  intro hLip
  let wbar : Fin 3 → ℝ := fun a ↦ if a = r then phDegenThresh d₀ i j k r 0 0 else 0
  have hfr : wbar ∈ frontier (phDegenSetU d₀ i j k r) := by
    rw [mem_frontier_phDegenSetU_iff hdjk hdik hdij]
    simp [wbar, triNext_ne_self r, triPrev_ne_self r]
  exact not_lipschitzOnWith_hyperAngleExt_zero_phTriEta hdjk hdik hdij hfr zero_lt_one K
    (fun x _ y _ ↦ hLip x y)

end AdmissibleSpaceAndExtension

end DiscreteConformal
