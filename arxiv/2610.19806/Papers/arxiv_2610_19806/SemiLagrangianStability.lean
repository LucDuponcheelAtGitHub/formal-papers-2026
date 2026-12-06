module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Ferretti, Michel Mehrenberger,
   "Stability of the P_2 semi-Lagrangian scheme", arXiv:2610.19806,
   https://arxiv.org/abs/2610.19806. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import PaperLib.NumericalAnalysis.SemiLagrangian.GridNorm
public import Papers.arxiv_2610_19806.SchemeOperators
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Unconditional $L^2$ Stability of the $\mathbb{P}_2$ Semi-Lagrangian Scheme

This module formalizes Section 1 and Section 3.3 (Theorem 3.2) of Roberto Ferretti and
Michel Mehrenberger, "Stability of the $\mathbb{P}_2$ semi-Lagrangian scheme"
(`arXiv:2610.19806`, v6), connecting the discrete matrix operators $A(\lambda)$, $B(\lambda)$,
and $R(k)$ to the 1D periodic constant-coefficient advection equation and the piecewise
$\mathbb{P}_2$ periodic Lagrange semi-Lagrangian scheme.

## Main Definitions

* `Papers.arxiv_2610_19806.gridSpacing`, `Papers.arxiv_2610_19806.gridNode`, and
  `Papers.arxiv_2610_19806.gridNodeMod`: uniform mesh spacing $\Delta x = 1 / (2N)$ and
  periodic nodes $x_j = j \Delta x$ on $[0, 1)$.
* `Papers.arxiv_2610_19806.advectionCharacteristicSol`: exact periodic characteristic solution
  $u(x, t) = u_0(x - at)$ of \eqref{eq:transp}.
* `Papers.arxiv_2610_19806.piecewiseP2Interp`: piecewise quadratic ($\mathbb{P}_2$) periodic
  Lagrange interpolation operator $I[V](x)$ on macro-intervals $[x_{2m}, x_{2m+2}]$.
* `Papers.arxiv_2610_19806.slStepP2`, `Papers.arxiv_2610_19806.slIterateP2`, and
  `Papers.arxiv_2610_19806.slEvolutionMatrix`: one-step and $n$-step semi-Lagrangian evolution
  \eqref{eq:sl} and its $2N \times 2N$ evolution matrix.

## Main Results

* `Papers.arxiv_2610_19806.advectionCharacteristicSol_pde`: verification that
  $u(x, t) = u_0(x - at)$ satisfies $u_t + a u_x = 0$, $u(x, 0) = u_0(x)$, and $u(1, t) = u(0, t)$.
* `Papers.arxiv_2610_19806.piecewiseP2Interp_periodic` and
  `Papers.arxiv_2610_19806.piecewiseP2Interp_gridNode`: $1$-periodicity and nodal interpolation
  $I[V](x_j) = V_j$.
* `Papers.arxiv_2610_19806.slEvolutionMatrix_eq_negSpeedMatrix` and
  `Papers.arxiv_2610_19806.slEvolutionMatrix_eq_posSpeedMatrix`: recovery of $A(\lambda)$
  \eqref{eq:schema_01} for $a \le 0$ and $B(\lambda)$ \eqref{eq:schema_02} for $a \ge 0$ when
  $|a|\Delta t / \Delta x \in [0, 1]$.
* `Papers.arxiv_2610_19806.slEvolutionMatrix_eq_evenShift_decomp`: decomposition of the
  $\mathbb{P}_2$-SL operator for arbitrary speed $a \in \mathbb{R}$ and Courant number into
  $A(\lambda) R(k)$ or $B(\lambda) R(k)$ with $\lambda \in [0, 1]$.
* `Papers.arxiv_2610_19806.theorem2_sl_p2_unconditional_stability`: **Theorem 3.2** establishing
  unconditional $L^2$-norm stability $\|(S_{a,\Delta t})^n\|_2 \le 100$ and
  $\|V^n\|_2 \le 100 \|V^0\|_2$ for all $N \ge 1$, $a \in \mathbb{R}$, $\Delta t \in \mathbb{R}$,
  and $n \in \mathbb{N}$.

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_19806

open scoped Matrix Matrix.Norms.L2Operator

section PeriodicGridAndAdvection

/-- Uniform mesh spacing $\Delta x = \frac{1}{2N}$ on $[0, 1)$ with $2N$ nodes. -/
@[expose] noncomputable def gridSpacing (N : ℕ) : ℝ :=
  1 / (2 * (N : ℝ))

theorem gridSpacing_def (N : ℕ) : gridSpacing N = 1 / (2 * (N : ℝ)) :=
  rfl

@[simp, grind =]
theorem gridSpacing_apply (N : ℕ) : gridSpacing N = 1 / (2 * (N : ℝ)) :=
  rfl

theorem gridSpacing_pos (N : ℕ) [NeZero N] : 0 < gridSpacing N := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  rw [gridSpacing_apply]
  positivity

theorem gridSpacing_ne_zero (N : ℕ) [NeZero N] : gridSpacing N ≠ 0 :=
  (gridSpacing_pos N).ne'

theorem two_mul_natCast_mul_gridSpacing (N : ℕ) [NeZero N] :
    2 * (N : ℝ) * gridSpacing N = 1 := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [gridSpacing_apply]
  field_simp

/-- Grid coordinate $x_j = j \Delta x$ for an integer index $j \in \mathbb{Z}$. -/
@[expose] noncomputable def gridNode (N : ℕ) (j : ℤ) : ℝ :=
  (j : ℝ) * gridSpacing N

theorem gridNode_def (N : ℕ) (j : ℤ) : gridNode N j = (j : ℝ) * gridSpacing N :=
  rfl

@[simp, grind =]
theorem gridNode_apply (N : ℕ) (j : ℤ) : gridNode N j = (j : ℝ) * gridSpacing N :=
  rfl

theorem gridNode_add_two_mul (N : ℕ) [NeZero N] (j : ℤ) :
    gridNode N (j + 2 * (N : ℤ)) = gridNode N j + 1 := by
  simp only [gridNode_apply, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]
  calc
    ((j : ℝ) + 2 * (N : ℝ)) * gridSpacing N
      = (j : ℝ) * gridSpacing N + 2 * (N : ℝ) * gridSpacing N := by ring
    _ = (j : ℝ) * gridSpacing N + 1 := by rw [two_mul_natCast_mul_gridSpacing]

/-- Canonical grid coordinate $x_i = i.\mathrm{val} \cdot \Delta x \in [0, 1)$ for
$i \in \mathbb{Z}/(2N)\mathbb{Z}$. -/
@[expose] noncomputable def gridNodeMod (N : ℕ) (i : ZMod (2 * N)) : ℝ :=
  (i.val : ℝ) * gridSpacing N

theorem gridNodeMod_def (N : ℕ) (i : ZMod (2 * N)) :
    gridNodeMod N i = (i.val : ℝ) * gridSpacing N :=
  rfl

@[simp, grind =]
theorem gridNodeMod_apply (N : ℕ) (i : ZMod (2 * N)) :
    gridNodeMod N i = (i.val : ℝ) * gridSpacing N :=
  rfl

theorem gridNodeMod_eq_gridNode (N : ℕ) (i : ZMod (2 * N)) :
    gridNodeMod N i = gridNode N (i.val : ℤ) := by
  simp [gridNodeMod_apply, gridNode_apply]

/-- Exact characteristic solution $u(x, t) = u_0(x - a t)$ of the 1D constant-coefficient
advection equation \eqref{eq:transp}. -/
@[expose] def advectionCharacteristicSol (a : ℝ) (u₀ : ℝ → ℂ) (x t : ℝ) : ℂ :=
  u₀ (x - a * t)

theorem advectionCharacteristicSol_def (a : ℝ) (u₀ : ℝ → ℂ) (x t : ℝ) :
    advectionCharacteristicSol a u₀ x t = u₀ (x - a * t) :=
  rfl

@[simp, grind =]
theorem advectionCharacteristicSol_apply (a : ℝ) (u₀ : ℝ → ℂ) (x t : ℝ) :
    advectionCharacteristicSol a u₀ x t = u₀ (x - a * t) :=
  rfl

/-- Initial condition $u(x, 0) = u_0(x)$ of \eqref{eq:transp}. -/
theorem advectionCharacteristicSol_zero (a : ℝ) (u₀ : ℝ → ℂ) (x : ℝ) :
    advectionCharacteristicSol a u₀ x 0 = u₀ x := by
  simp [advectionCharacteristicSol_apply]

/-- Spatial $1$-periodicity of $u(x, t) = u_0(x - a t)$ when $u_0$ is $1$-periodic. -/
theorem advectionCharacteristicSol_periodic {a : ℝ} {u₀ : ℝ → ℂ}
    (hu₀ : Function.Periodic u₀ 1) (x t : ℝ) :
    advectionCharacteristicSol a u₀ (x + 1) t = advectionCharacteristicSol a u₀ x t := by
  simp only [advectionCharacteristicSol_apply]
  have harg : x + 1 - a * t = (x - a * t) + 1 := by ring
  rw [harg, hu₀]

/-- Periodic boundary condition $u(1, t) = u(0, t)$ of \eqref{eq:transp}. -/
theorem advectionCharacteristicSol_boundary {a : ℝ} {u₀ : ℝ → ℂ}
    (hu₀ : Function.Periodic u₀ 1) (t : ℝ) :
    advectionCharacteristicSol a u₀ 1 t = advectionCharacteristicSol a u₀ 0 t := by
  simpa using advectionCharacteristicSol_periodic hu₀ 0 t

/-- Exact semi-Lagrangian characteristic propagation
$u(x, (n + 1)\Delta t) = u(x - a\Delta t, n\Delta t)$. -/
theorem advectionCharacteristicSol_semigroup (a : ℝ) (u₀ : ℝ → ℂ) (x dt : ℝ) (n : ℕ) :
    advectionCharacteristicSol a u₀ x ((n + 1 : ℕ) * dt) =
      advectionCharacteristicSol a u₀ (x - a * dt) ((n : ℝ) * dt) := by
  simp only [advectionCharacteristicSol_apply, Nat.cast_add, Nat.cast_one]
  congr 1
  ring

/-- Verification that $u(x, t) = u_0(x - a t)$ solves the advection PDE $u_t + a u_x = 0$
\eqref{eq:transp} wherever $u_0$ is differentiable at $x - a t$. -/
theorem advectionCharacteristicSol_pde (a : ℝ) {u₀ : ℝ → ℂ} {x t : ℝ}
    (hdiff : DifferentiableAt ℝ u₀ (x - a * t)) :
    deriv (fun s ↦ advectionCharacteristicSol a u₀ x s) t +
      (a : ℂ) * deriv (fun y ↦ advectionCharacteristicSol a u₀ y t) x = 0 := by
  have ht_lin : HasDerivAt (fun s : ℝ ↦ x - a * s) (-a) t := by
    simpa using ((hasDerivAt_id t).const_mul a).const_sub x
  have hx_lin : HasDerivAt (fun y : ℝ ↦ y - a * t) 1 x := by
    simpa using (hasDerivAt_id x).sub_const (a * t)
  have ht_comp :
      HasDerivAt (fun s : ℝ ↦ u₀ (x - a * s)) ((-a) • deriv u₀ (x - a * t)) t :=
    (hdiff.hasDerivAt).scomp t ht_lin
  have hx_comp :
      HasDerivAt (fun y : ℝ ↦ u₀ (y - a * t)) ((1 : ℝ) • deriv u₀ (x - a * t)) x :=
    (hdiff.hasDerivAt).scomp x hx_lin
  have hdt :
      deriv (fun s ↦ advectionCharacteristicSol a u₀ x s) t =
        -(a : ℂ) * deriv u₀ (x - a * t) := by
    rw [show (fun s ↦ advectionCharacteristicSol a u₀ x s) = (fun s ↦ u₀ (x - a * s)) from rfl,
      ht_comp.deriv, Complex.real_smul]
    push_cast
    ring
  have hdx :
      deriv (fun y ↦ advectionCharacteristicSol a u₀ y t) x = deriv u₀ (x - a * t) := by
    rw [show (fun y ↦ advectionCharacteristicSol a u₀ y t) = (fun y ↦ u₀ (y - a * t)) from rfl,
      hx_comp.deriv, one_smul]
  rw [hdt, hdx]
  ring

end PeriodicGridAndAdvection

section PiecewiseP2Interpolation

/-- Macro-cell index $m = \lfloor x / (2 \Delta x) \rfloor \in \mathbb{Z}$ identifying the
quadratic element $[x_{2m}, x_{2m+2})$ containing $x$. -/
@[expose] noncomputable def macroCellIndex (N : ℕ) (x : ℝ) : ℤ :=
  ⌊x / (2 * gridSpacing N)⌋

theorem macroCellIndex_def (N : ℕ) (x : ℝ) :
    macroCellIndex N x = ⌊x / (2 * gridSpacing N)⌋ :=
  rfl

@[simp, grind =]
theorem macroCellIndex_apply (N : ℕ) (x : ℝ) :
    macroCellIndex N x = ⌊x / (2 * gridSpacing N)⌋ :=
  rfl

/-- Local element coordinate $t = (x - x_{2m}) / \Delta x \in [0, 2)$ within the macro-interval
$[x_{2m}, x_{2m+2})$. -/
@[expose] noncomputable def macroLocalCoord (N : ℕ) (x : ℝ) : ℝ :=
  x / gridSpacing N - 2 * (macroCellIndex N x : ℝ)

theorem macroLocalCoord_def (N : ℕ) (x : ℝ) :
    macroLocalCoord N x = x / gridSpacing N - 2 * (macroCellIndex N x : ℝ) :=
  rfl

@[simp, grind =]
theorem macroLocalCoord_apply (N : ℕ) (x : ℝ) :
    macroLocalCoord N x = x / gridSpacing N - 2 * (macroCellIndex N x : ℝ) :=
  rfl

/-- Piecewise quadratic ($\mathbb{P}_2$) periodic Lagrange interpolation operator $I[V](x)$
associated with a $2N$-node periodic vector $V : \mathbb{Z}/(2N)\mathbb{Z} \to \mathbb{C}$. -/
@[expose] noncomputable def piecewiseP2Interp (N : ℕ)
    (V : ZMod (2 * N) → ℂ) (x : ℝ) : ℂ :=
  (lagrangeP2_0 (macroLocalCoord N x) : ℂ) * V ((2 * macroCellIndex N x : ℤ) : ZMod (2 * N)) +
    (lagrangeP2_1 (macroLocalCoord N x) : ℂ) *
      V ((2 * macroCellIndex N x + 1 : ℤ) : ZMod (2 * N)) +
    (lagrangeP2_2 (macroLocalCoord N x) : ℂ) *
      V ((2 * macroCellIndex N x + 2 : ℤ) : ZMod (2 * N))

theorem piecewiseP2Interp_def (N : ℕ) (V : ZMod (2 * N) → ℂ) (x : ℝ) :
    piecewiseP2Interp N V x =
      (lagrangeP2_0 (macroLocalCoord N x) : ℂ) * V ((2 * macroCellIndex N x : ℤ) : ZMod (2 * N)) +
        (lagrangeP2_1 (macroLocalCoord N x) : ℂ) *
          V ((2 * macroCellIndex N x + 1 : ℤ) : ZMod (2 * N)) +
        (lagrangeP2_2 (macroLocalCoord N x) : ℂ) *
          V ((2 * macroCellIndex N x + 2 : ℤ) : ZMod (2 * N)) :=
  rfl

private lemma macroCellIndex_add_one (N : ℕ) [NeZero N] (x : ℝ) :
    macroCellIndex N (x + 1) = macroCellIndex N x + (N : ℤ) := by
  have hdx : gridSpacing N ≠ 0 := gridSpacing_ne_zero N
  have h1 : (1 : ℝ) = (N : ℝ) * (2 * gridSpacing N) := by
    linarith [two_mul_natCast_mul_gridSpacing N]
  simp only [macroCellIndex_apply]
  have hdiv : (x + 1) / (2 * gridSpacing N) = x / (2 * gridSpacing N) + (N : ℝ) := by
    rw [h1, add_div, mul_div_cancel_right₀ _ (mul_ne_zero two_ne_zero hdx)]
  rw [hdiv, show (N : ℝ) = ((N : ℤ) : ℝ) by norm_cast, Int.floor_add_intCast]

private lemma macroLocalCoord_add_one (N : ℕ) [NeZero N] (x : ℝ) :
    macroLocalCoord N (x + 1) = macroLocalCoord N x := by
  have hdx : gridSpacing N ≠ 0 := gridSpacing_ne_zero N
  have h1 : (1 : ℝ) = 2 * (N : ℝ) * gridSpacing N := (two_mul_natCast_mul_gridSpacing N).symm
  simp only [macroLocalCoord_apply, macroCellIndex_add_one, Int.cast_add, Int.cast_natCast]
  rw [h1, add_div, mul_div_cancel_right₀ _ hdx]
  ring

/-- Spatial $1$-periodicity $I[V](x + 1) = I[V](x)$ of the $\mathbb{P}_2$ interpolation
operator. -/
theorem piecewiseP2Interp_periodic (N : ℕ) [NeZero N] (V : ZMod (2 * N) → ℂ) (x : ℝ) :
    piecewiseP2Interp N V (x + 1) = piecewiseP2Interp N V x := by
  have hper : ∀ c : ℤ,
      ((2 * (macroCellIndex N x + (N : ℤ)) + c : ℤ) : ZMod (2 * N)) =
        ((2 * macroCellIndex N x + c : ℤ) : ZMod (2 * N)) := by
    intro c
    have hsplit :
        2 * (macroCellIndex N x + (N : ℤ)) + c =
          (2 * macroCellIndex N x + c) + ((2 * N : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hsplit, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, add_zero]
  have h0 :
      ((2 * (macroCellIndex N x + (N : ℤ)) : ℤ) : ZMod (2 * N)) =
        ((2 * macroCellIndex N x : ℤ) : ZMod (2 * N)) := by
    simpa using hper 0
  simp only [piecewiseP2Interp_def, macroLocalCoord_add_one, macroCellIndex_add_one, h0, hper 1,
    hper 2]

private lemma even_val_intCast_zmod_two_mul {N : ℕ} [NeZero N] (q : ℤ) :
    Even (q : ZMod (2 * N)).val ↔ Even q := by
  have hdvd : ((2 * N : ℕ) : ℤ) ∣ q - ((q : ZMod (2 * N)).val : ℤ) := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
    simp
  rcases hdvd with ⟨c, hc⟩
  have hq : q = ((q : ZMod (2 * N)).val : ℤ) + 2 * ((N : ℤ) * c) := by
    push_cast at hc
    linarith
  conv_rhs => rw [hq]
  rw [Int.even_add, Int.even_mul, Int.even_natCast]
  simp

private lemma macroCellIndex_and_coord_of_even_shift {N : ℕ} [NeZero N] (m : ℤ) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 2) :
    macroCellIndex N ((((2 * m : ℤ) : ℝ) + θ) * gridSpacing N) = m ∧
      macroLocalCoord N ((((2 * m : ℤ) : ℝ) + θ) * gridSpacing N) = θ := by
  have hdx : gridSpacing N ≠ 0 := gridSpacing_ne_zero N
  have hdiv2 :
      ((((2 * m : ℤ) : ℝ) + θ) * gridSpacing N) / (2 * gridSpacing N) = (m : ℝ) + θ / 2 := by
    push_cast
    field_simp [hdx]
  have hm : macroCellIndex N ((((2 * m : ℤ) : ℝ) + θ) * gridSpacing N) = m := by
    rw [macroCellIndex_apply, hdiv2, Int.floor_eq_iff]
    constructor <;> linarith
  refine ⟨hm, ?_⟩
  rw [macroLocalCoord_apply, hm]
  field_simp [hdx]
  push_cast
  ring

/-- Evaluation of $I[V]((q + \theta)\Delta x)$ for any integer index $q \in \mathbb{Z}$ and
fractional offset $\theta \in [0, 1]$ agrees with the negative-speed matrix $A(\theta)$. -/
theorem piecewiseP2Interp_gridNode_add_unit {N : ℕ} [NeZero N] (V : ZMod (2 * N) → ℂ)
    (q : ℤ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    piecewiseP2Interp N V (((q : ℝ) + θ) * gridSpacing N) =
      (negSpeedMatrix N θ *ᵥ V) (q : ZMod (2 * N)) := by
  rcases eq_or_lt_of_le hθ1 with rfl | hθ_lt1
  · rcases Int.even_or_odd q with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have harg : (((m + m : ℤ) : ℝ) + 1) * gridSpacing N =
          (((2 * m : ℤ) : ℝ) + 1) * gridSpacing N := by
        push_cast
        ring
      obtain ⟨hm, ht⟩ :=
        macroCellIndex_and_coord_of_even_shift (N := N) m (by norm_num : (0 : ℝ) ≤ 1)
          (by norm_num : (1 : ℝ) < 2)
      have heven : Even ((m + m : ℤ) : ZMod (2 * N)).val :=
        (even_val_intCast_zmod_two_mul (m + m)).mpr ⟨m, rfl⟩
      rw [harg, piecewiseP2Interp_def, hm, ht, negSpeedMatrix_mulVec_even N 1 V heven]
      simp only [lagrangeP2_0_one, lagrangeP2_1_one, lagrangeP2_2_one, Complex.ofReal_zero,
        Complex.ofReal_one, zero_mul, one_mul, zero_add, add_zero]
      congr 1
      push_cast
      ring
    · have harg : (((2 * m + 1 : ℤ) : ℝ) + 1) * gridSpacing N =
          (((2 * (m + 1) : ℤ) : ℝ) + 0) * gridSpacing N := by
        push_cast
        ring
      obtain ⟨hm, ht⟩ :=
        macroCellIndex_and_coord_of_even_shift (N := N) (m + 1) le_rfl (by norm_num : (0 : ℝ) < 2)
      have hodd : Odd ((2 * m + 1 : ℤ) : ZMod (2 * N)).val := by
        refine Nat.not_even_iff_odd.mp fun hev ↦ ?_
        rcases (even_val_intCast_zmod_two_mul (2 * m + 1)).mp hev with ⟨c, hc⟩
        omega
      rw [harg, piecewiseP2Interp_def, hm, ht, negSpeedMatrix_mulVec_odd N 1 V hodd]
      have hL0 : lagrangeP2_0 (1 + 1) = 0 := by
        rw [show (1 + 1 : ℝ) = 2 by norm_num]
        exact lagrangeP2_0_two
      have hL1 : lagrangeP2_1 (1 + 1) = 0 := by
        rw [show (1 + 1 : ℝ) = 2 by norm_num]
        exact lagrangeP2_1_two
      have hL2 : lagrangeP2_2 (1 + 1) = 1 := by
        rw [show (1 + 1 : ℝ) = 2 by norm_num]
        exact lagrangeP2_2_two
      simp only [lagrangeP2_0_zero, lagrangeP2_1_zero, lagrangeP2_2_zero, hL0, hL1, hL2,
        Complex.ofReal_zero, Complex.ofReal_one, zero_mul, one_mul, zero_add, add_zero]
      congr 1
      push_cast
      ring
  · rcases Int.even_or_odd q with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have harg : (((m + m : ℤ) : ℝ) + θ) * gridSpacing N =
          (((2 * m : ℤ) : ℝ) + θ) * gridSpacing N := by
        push_cast
        ring
      obtain ⟨hm, ht⟩ :=
        macroCellIndex_and_coord_of_even_shift (N := N) m hθ0 (by linarith)
      have heven : Even ((m + m : ℤ) : ZMod (2 * N)).val :=
        (even_val_intCast_zmod_two_mul (m + m)).mpr ⟨m, rfl⟩
      rw [harg, piecewiseP2Interp_def, hm, ht, negSpeedMatrix_mulVec_even N θ V heven]
      have hc0 : ((2 * m : ℤ) : ZMod (2 * N)) = ((m + m : ℤ) : ZMod (2 * N)) := by
        push_cast
        ring
      have hc1 :
          ((2 * m + 1 : ℤ) : ZMod (2 * N)) = ((m + m : ℤ) : ZMod (2 * N)) + 1 := by
        push_cast
        ring
      have hc2 :
          ((2 * m + 2 : ℤ) : ZMod (2 * N)) = ((m + m : ℤ) : ZMod (2 * N)) + 2 := by
        push_cast
        ring
      rw [hc0, hc1, hc2]
    · have harg : (((2 * m + 1 : ℤ) : ℝ) + θ) * gridSpacing N =
          (((2 * m : ℤ) : ℝ) + (1 + θ)) * gridSpacing N := by
        push_cast
        ring
      obtain ⟨hm, ht⟩ :=
        macroCellIndex_and_coord_of_even_shift (N := N) m (θ := 1 + θ) (by linarith) (by linarith)
      have hodd : Odd ((2 * m + 1 : ℤ) : ZMod (2 * N)).val := by
        refine Nat.not_even_iff_odd.mp fun hev ↦ ?_
        rcases (even_val_intCast_zmod_two_mul (2 * m + 1)).mp hev with ⟨c, hc⟩
        omega
      rw [harg, piecewiseP2Interp_def, hm, ht, negSpeedMatrix_mulVec_odd N θ V hodd]
      have hc0 :
          ((2 * m : ℤ) : ZMod (2 * N)) = ((2 * m + 1 : ℤ) : ZMod (2 * N)) - 1 := by
        push_cast
        ring
      have hc2 :
          ((2 * m + 2 : ℤ) : ZMod (2 * N)) = ((2 * m + 1 : ℤ) : ZMod (2 * N)) + 1 := by
        push_cast
        ring
      rw [hc0, hc2]

/-- Nodal interpolation property $I[V](x_j) = V(j \bmod 2N)$ for every grid index
$j \in \mathbb{Z}$. -/
theorem piecewiseP2Interp_gridNode (N : ℕ) [NeZero N] (V : ZMod (2 * N) → ℂ) (j : ℤ) :
    piecewiseP2Interp N V (gridNode N j) = V (j : ZMod (2 * N)) := by
  have h0 : gridNode N j = (((j : ℝ) + 0) * gridSpacing N) := by
    simp [gridNode_apply]
  rw [h0, piecewiseP2Interp_gridNode_add_unit V j le_rfl zero_le_one]
  have hev_or_odd := Nat.even_or_odd (j : ZMod (2 * N)).val
  rcases hev_or_odd with hev | hodd
  · rw [negSpeedMatrix_mulVec_even N 0 V hev]
    simp
  · rw [negSpeedMatrix_mulVec_odd N 0 V hodd]
    simp; norm_num

/-- Nodal interpolation property $I[V](x_i) = V_i$ for $i \in \mathbb{Z}/(2N)\mathbb{Z}$. -/
theorem piecewiseP2Interp_gridNodeMod (N : ℕ) [NeZero N] (V : ZMod (2 * N) → ℂ)
    (i : ZMod (2 * N)) :
    piecewiseP2Interp N V (gridNodeMod N i) = V i := by
  rw [gridNodeMod_eq_gridNode, piecewiseP2Interp_gridNode]
  simp

private lemma neg_one_val_zmod_two_mul (N : ℕ) [NeZero N] :
    (-1 : ZMod (2 * N)).val = 2 * N - 1 := by
  have hpos : 0 < 2 * N := Nat.mul_pos two_pos (Nat.pos_of_ne_zero (NeZero.ne N))
  have h1 : (-1 : ZMod (2 * N)) = ((2 * N - 1 : ℕ) : ZMod (2 * N)) := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_one]
  rw [h1, ZMod.val_cast_of_lt (by omega)]

private lemma sub_one_val_zmod_two_mul {N : ℕ} [NeZero N] {i : ZMod (2 * N)} (hi0 : i ≠ 0) :
    (i - 1).val = i.val - 1 := by
  have hpos : 0 < 2 * N := Nat.mul_pos two_pos (Nat.pos_of_ne_zero (NeZero.ne N))
  have hival_pos : 0 < i.val := Nat.pos_of_ne_zero fun h ↦ hi0 ((ZMod.val_eq_zero i).mp h)
  have h1val : (1 : ZMod (2 * N)).val = 1 := ZMod.val_one'' (by omega)
  rw [ZMod.val_sub (by omega), h1val]

/-- Evaluation of $I[V]((q - \lambda)\Delta x)$ for any integer index $q \in \mathbb{Z}$ and
offset $\lambda \in [0, 1]$ agrees with the positive-speed matrix $B(\lambda)$. -/
theorem piecewiseP2Interp_gridNode_sub_unit {N : ℕ} [NeZero N] (V : ZMod (2 * N) → ℂ)
    (q : ℤ) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    piecewiseP2Interp N V (((q : ℝ) - lam) * gridSpacing N) =
      (posSpeedMatrix N lam *ᵥ V) (q : ZMod (2 * N)) := by
  have hshift :
      (((q : ℝ) - lam) * gridSpacing N) = (((q - 1 : ℤ) : ℝ) + (1 - lam)) * gridSpacing N := by
    push_cast
    ring
  rw [hshift, piecewiseP2Interp_gridNode_add_unit V (q - 1) (by linarith) (by linarith)]
  have hneg :
      (negSpeedMatrix N (1 - lam) *ᵥ V) ((q - 1 : ℤ) : ZMod (2 * N)) =
        (negSpeedMatrix N (1 - lam) *ᵥ V) ((q : ZMod (2 * N)) - 1) := by
    congr 1
    push_cast
    ring
  rw [hneg]
  set i : ZMod (2 * N) := (q : ZMod (2 * N))
  by_cases hi : Even i.val
  · have him1_odd : Odd (i - 1).val := by
      have hpos : 0 < 2 * N := Nat.mul_pos two_pos (Nat.pos_of_ne_zero (NeZero.ne N))
      by_cases hi0 : i = 0
      · rw [hi0, zero_sub, neg_one_val_zmod_two_mul]
        exact ⟨N - 1, by omega⟩
      · have hival_pos : 0 < i.val := Nat.pos_of_ne_zero fun h ↦ hi0 ((ZMod.val_eq_zero i).mp h)
        rcases hi with ⟨k, hk⟩
        rw [sub_one_val_zmod_two_mul hi0]
        exact ⟨k - 1, by omega⟩
    rw [negSpeedMatrix_mulVec_odd N (1 - lam) V him1_odd, posSpeedMatrix_mulVec_even N lam V hi]
    have h1sub : 1 + (1 - lam) = 2 - lam := by ring
    rw [h1sub, lagrangeP2_0_two_sub, lagrangeP2_1_two_sub, lagrangeP2_2_two_sub]
    have hsub2 : i - 1 - 1 = i - 2 := by ring
    have hsub0 : i - 1 + 1 = i := sub_add_cancel i 1
    rw [hsub2, hsub0]
    ring
  · have hodd : Odd i.val := Nat.not_even_iff_odd.mp hi
    have him1_even : Even (i - 1).val := by
      have hi0 : i ≠ 0 := by
        intro h
        rw [h, ZMod.val_zero] at hi
        exact hi Even.zero
      rcases hodd with ⟨k, hk⟩
      rw [sub_one_val_zmod_two_mul hi0]
      exact ⟨k, by omega⟩
    rw [negSpeedMatrix_mulVec_even N (1 - lam) V him1_even, posSpeedMatrix_mulVec_odd N lam V hodd]
    have hsub0 : i - 1 + 1 = i := sub_add_cancel i 1
    have hsub1 : i - 1 + 2 = i + 1 := by ring
    rw [hsub0, hsub1]

end PiecewiseP2Interpolation

section SemiLagrangianEvolutionAndStability

/-- Single time step $V^{n+1}_j = I[V^n](x_j - a \Delta t)$ of the $\mathbb{P}_2$ semi-Lagrangian
scheme \eqref{eq:sl}. -/
@[expose] noncomputable def slStepP2 (N : ℕ) (a dt : ℝ)
    (V : ZMod (2 * N) → ℂ) (i : ZMod (2 * N)) : ℂ :=
  piecewiseP2Interp N V (gridNodeMod N i - a * dt)

theorem slStepP2_def (N : ℕ) (a dt : ℝ) (V : ZMod (2 * N) → ℂ) (i : ZMod (2 * N)) :
    slStepP2 N a dt V i = piecewiseP2Interp N V (gridNodeMod N i - a * dt) :=
  rfl

/-- Initial nodal sampling $v_j^0 = u_0(x_j)$ of \eqref{eq:sl}. -/
@[expose] noncomputable def initialGridSample (N : ℕ) (u₀ : ℝ → ℂ)
    (i : ZMod (2 * N)) : ℂ :=
  u₀ (gridNodeMod N i)

theorem initialGridSample_def (N : ℕ) (u₀ : ℝ → ℂ) (i : ZMod (2 * N)) :
    initialGridSample N u₀ i = u₀ (gridNodeMod N i) :=
  rfl

/-- $n$-th time iterate $V^n$ of the $\mathbb{P}_2$ semi-Lagrangian scheme \eqref{eq:sl}. -/
@[expose] noncomputable def slIterateP2 (N : ℕ) (a dt : ℝ)
    (u₀ : ℝ → ℂ) : ℕ → ZMod (2 * N) → ℂ
  | 0 => initialGridSample N u₀
  | n + 1 => slStepP2 N a dt (slIterateP2 N a dt u₀ n)

@[simp]
theorem slIterateP2_zero (N : ℕ) (a dt : ℝ) (u₀ : ℝ → ℂ) :
    slIterateP2 N a dt u₀ 0 = initialGridSample N u₀ :=
  rfl

@[simp]
theorem slIterateP2_succ (N : ℕ) (a dt : ℝ) (u₀ : ℝ → ℂ) (n : ℕ) :
    slIterateP2 N a dt u₀ (n + 1) = slStepP2 N a dt (slIterateP2 N a dt u₀ n) :=
  rfl

/-- The $2N \times 2N$ evolution matrix $S_{a,\Delta t}$ representing `slStepP2 N a dt` on
`ZMod (2 * N) → ℂ`. -/
@[expose] noncomputable def slEvolutionMatrix (N : ℕ) (a dt : ℝ) :
    Matrix (ZMod (2 * N)) (ZMod (2 * N)) ℂ :=
  Matrix.of fun i j ↦ slStepP2 N a dt (fun r ↦ if r = j then 1 else 0) i

theorem slEvolutionMatrix_def (N : ℕ) (a dt : ℝ) :
    slEvolutionMatrix N a dt =
      Matrix.of fun i j ↦ slStepP2 N a dt (fun r ↦ if r = j then 1 else 0) i :=
  rfl

@[simp]
theorem slEvolutionMatrix_apply (N : ℕ) (a dt : ℝ) (i j : ZMod (2 * N)) :
    slEvolutionMatrix N a dt i j = slStepP2 N a dt (fun r ↦ if r = j then 1 else 0) i :=
  rfl

private lemma piecewiseP2Interp_linear (N : ℕ) (U V : ZMod (2 * N) → ℂ)
    (c₁ c₂ : ℂ) (x : ℝ) :
    piecewiseP2Interp N (fun r ↦ c₁ * U r + c₂ * V r) x =
      c₁ * piecewiseP2Interp N U x + c₂ * piecewiseP2Interp N V x := by
  simp only [piecewiseP2Interp_def]
  ring

private lemma piecewiseP2Interp_sum (N : ℕ) {ι : Type*} (s : Finset ι)
    (f : ι → ZMod (2 * N) → ℂ) (x : ℝ) :
    piecewiseP2Interp N (fun r ↦ ∑ k ∈ s, f k r) x = ∑ k ∈ s, piecewiseP2Interp N (f k) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [piecewiseP2Interp_def]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [show (fun r ↦ f a r + ∑ k ∈ s, f k r) =
      (fun r ↦ 1 * f a r + 1 * ∑ k ∈ s, f k r) by ext r; ring]
    rw [piecewiseP2Interp_linear, one_mul, one_mul, ih]

/-- Matrix representation $V^{n+1} = S_{a,\Delta t} V^n$ of the $\mathbb{P}_2$ semi-Lagrangian
step \eqref{eq:sl}. -/
theorem slStepP2_eq_mulVec (N : ℕ) [NeZero N] (a dt : ℝ) (V : ZMod (2 * N) → ℂ) :
    slStepP2 N a dt V = slEvolutionMatrix N a dt *ᵥ V := by
  ext i
  have hvec : V = fun r ↦ ∑ j : ZMod (2 * N), V j * (if r = j then (1 : ℂ) else 0) := by
    ext r
    simp
  conv_lhs => rw [hvec]
  simp only [slStepP2_def, Matrix.mulVec, dotProduct, slEvolutionMatrix_apply]
  rw [piecewiseP2Interp_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsmul :
      (fun r ↦ V j * (if r = j then (1 : ℂ) else 0)) =
        (fun r ↦ V j * (if r = j then (1 : ℂ) else 0) + 0 * (0 : ZMod (2 * N) → ℂ) r) := by
    ext r
    ring
  rw [hsmul, piecewiseP2Interp_linear, mul_comm (V j)]
  ring

/-- Power evolution formula $V^n = (S_{a,\Delta t})^n V^0$ for the iterates of \eqref{eq:sl}. -/
theorem slIterateP2_eq_pow_mulVec (N : ℕ) [NeZero N] (a dt : ℝ) (u₀ : ℝ → ℂ) (n : ℕ) :
    slIterateP2 N a dt u₀ n = (slEvolutionMatrix N a dt) ^ n *ᵥ initialGridSample N u₀ := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [slIterateP2_succ, slStepP2_eq_mulVec, ih, pow_succ', Matrix.mulVec_mulVec]

private lemma foot_eq_gridNode_sub_courant (N : ℕ) [NeZero N] (a dt : ℝ) (i : ZMod (2 * N)) :
    gridNodeMod N i - a * dt =
      (((i.val : ℤ) : ℝ) - NumericalAnalysis.courantNumber a dt (gridSpacing N)) *
        gridSpacing N := by
  have hdx : gridSpacing N ≠ 0 := gridSpacing_ne_zero N
  simp only [gridNodeMod_apply, NumericalAnalysis.courantNumber_apply, Int.cast_natCast]
  field_simp [hdx]

private lemma intCast_add_two_mul_eq {N : ℕ} [NeZero N] (i : ZMod (2 * N)) (k : ℤ) :
    (((i.val : ℤ) + 2 * k : ℤ) : ZMod (2 * N)) =
      i + ((2 * (k : ZMod N).val : ℕ) : ZMod (2 * N)) := by
  have hdvd : (N : ℤ) ∣ k - ((k : ZMod N).val : ℤ) := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
    simp
  rcases hdvd with ⟨c, hc⟩
  have hdvd2N : ((2 * N : ℕ) : ℤ) ∣
      ((i.val + 2 * (k : ZMod N).val : ℕ) : ℤ) - ((i.val : ℤ) + 2 * k) := by
    refine ⟨-c, ?_⟩
    push_cast
    linarith
  have hcast :
      (((i.val : ℤ) + 2 * k : ℤ) : ZMod (2 * N)) =
        (((i.val + 2 * (k : ZMod N).val : ℕ) : ℤ) : ZMod (2 * N)) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ (2 * N)).mpr hdvd2N
  rw [hcast, Int.cast_natCast, Nat.cast_add, ZMod.natCast_zmod_val]

private lemma evenShiftMatrix_mulVec_intCast {N : ℕ} [NeZero N] (k : ℤ) (V : ZMod (2 * N) → ℂ)
    (i : ZMod (2 * N)) :
    (evenShiftMatrix N (k : ZMod N) *ᵥ V) i =
      V (((i.val : ℤ) + 2 * k : ℤ) : ZMod (2 * N)) := by
  rw [evenShiftMatrix_mulVec, intCast_add_two_mul_eq]

private lemma even_val_add_two_mul_intCast {N : ℕ} [NeZero N] (i : ZMod (2 * N)) (k : ℤ) :
    Even (((i.val : ℤ) + 2 * k : ℤ) : ZMod (2 * N)).val ↔ Even i.val := by
  rw [even_val_intCast_zmod_two_mul, Int.even_add, Int.even_mul, Int.even_natCast]
  simp

private lemma negSpeedMatrix_mulVec_evenShift_intCast {N : ℕ} [NeZero N] (lam : ℝ) (k : ℤ)
    (V : ZMod (2 * N) → ℂ) (i : ZMod (2 * N)) :
    (negSpeedMatrix N lam *ᵥ V) (((i.val : ℤ) + 2 * k : ℤ) : ZMod (2 * N)) =
      (negSpeedMatrix N lam *ᵥ (evenShiftMatrix N (k : ZMod N) *ᵥ V)) i := by
  by_cases hi : Even i.val
  · have hev_shift : Even (((i.val : ℤ) + 2 * k : ℤ) : ZMod (2 * N)).val :=
      (even_val_add_two_mul_intCast i k).mpr hi
    rw [negSpeedMatrix_mulVec_even N lam V hev_shift,
      negSpeedMatrix_mulVec_even N lam (evenShiftMatrix N (k : ZMod N) *ᵥ V) hi,
      intCast_add_two_mul_eq]
    simp only [evenShiftMatrix_mulVec]
    congr 1
    · congr 1
      ring_nf
    · congr 1
      ring_nf
  · have hodd : Odd i.val := Nat.not_even_iff_odd.mp hi
    have hodd_shift : Odd (((i.val : ℤ) + 2 * k : ℤ) : ZMod (2 * N)).val :=
      Nat.not_even_iff_odd.mp fun hev ↦ hi ((even_val_add_two_mul_intCast i k).mp hev)
    rw [negSpeedMatrix_mulVec_odd N lam V hodd_shift,
      negSpeedMatrix_mulVec_odd N lam (evenShiftMatrix N (k : ZMod N) *ᵥ V) hodd,
      intCast_add_two_mul_eq]
    simp only [evenShiftMatrix_mulVec]
    congr 1
    · congr 1
      ring_nf
    · congr 1
      ring_nf

private lemma posSpeedMatrix_mulVec_evenShift_intCast {N : ℕ} [NeZero N] (lam : ℝ) (k : ℤ)
    (V : ZMod (2 * N) → ℂ) (i : ZMod (2 * N)) :
    (posSpeedMatrix N lam *ᵥ V) (((i.val : ℤ) + 2 * k : ℤ) : ZMod (2 * N)) =
      (posSpeedMatrix N lam *ᵥ (evenShiftMatrix N (k : ZMod N) *ᵥ V)) i := by
  by_cases hi : Even i.val
  · have hev_shift : Even (((i.val : ℤ) + 2 * k : ℤ) : ZMod (2 * N)).val :=
      (even_val_add_two_mul_intCast i k).mpr hi
    rw [posSpeedMatrix_mulVec_even N lam V hev_shift,
      posSpeedMatrix_mulVec_even N lam (evenShiftMatrix N (k : ZMod N) *ᵥ V) hi,
      intCast_add_two_mul_eq]
    simp only [evenShiftMatrix_mulVec]
    congr 1
    · congr 1
      ring_nf
    · congr 1
      ring_nf
  · have hodd : Odd i.val := Nat.not_even_iff_odd.mp hi
    have hodd_shift : Odd (((i.val : ℤ) + 2 * k : ℤ) : ZMod (2 * N)).val :=
      Nat.not_even_iff_odd.mp fun hev ↦ hi ((even_val_add_two_mul_intCast i k).mp hev)
    rw [posSpeedMatrix_mulVec_odd N lam V hodd_shift,
      posSpeedMatrix_mulVec_odd N lam (evenShiftMatrix N (k : ZMod N) *ᵥ V) hodd,
      intCast_add_two_mul_eq]
    simp only [evenShiftMatrix_mulVec]
    congr 1
    · congr 1
      ring_nf
    · congr 1
      ring_nf

private lemma matrix_eq_of_mulVec {n : Type*} [Fintype n]
    {A B : Matrix n n ℂ} (h : ∀ v : n → ℂ, A *ᵥ v = B *ᵥ v) : A = B := by
  classical
  ext i j
  simpa [Matrix.mulVec, dotProduct] using congrFun (h fun r ↦ if r = j then 1 else 0) i

/-- General decomposition of the $\mathbb{P}_2$ semi-Lagrangian evolution matrix for arbitrary
advection speed $a \in \mathbb{R}$ and arbitrary time step $\Delta t \in \mathbb{R}$ into either
$A(\lambda) R(k)$ or $B(\lambda) R(k)$ with $\lambda \in [0, 1]$ and
$k \in \mathbb{Z}/N\mathbb{Z}$. -/
theorem slEvolutionMatrix_eq_evenShift_decomp (N : ℕ) [NeZero N] (a dt : ℝ) :
    ∃ lam ∈ Set.Icc (0 : ℝ) 1, ∃ k : ZMod N,
      slEvolutionMatrix N a dt = negSpeedMatrix N lam * evenShiftMatrix N k ∨
        slEvolutionMatrix N a dt = posSpeedMatrix N lam * evenShiftMatrix N k := by
  set C : ℝ := NumericalAnalysis.courantNumber a dt (gridSpacing N)
  set m : ℤ := ⌊-C⌋
  set θ : ℝ := -C - (m : ℝ)
  have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Int.floor_le (-C))
  have hθ1 : θ < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (-C))
  rcases Int.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
  · refine ⟨θ, ⟨hθ0, hθ1.le⟩, (k : ZMod N), Or.inl ?_⟩
    apply matrix_eq_of_mulVec
    intro V
    ext i
    rw [← slStepP2_eq_mulVec, slStepP2_def, foot_eq_gridNode_sub_courant]
    have harg :
        (((i.val : ℤ) : ℝ) - C) * gridSpacing N =
          ((((i.val : ℤ) + 2 * k : ℤ) : ℝ) + θ) * gridSpacing N := by
      have hm2k : (m : ℝ) = 2 * (k : ℝ) := by
        rw [hk]
        push_cast
        ring
      congr 1
      simp only [θ, C]
      push_cast
      linarith
    rw [harg, piecewiseP2Interp_gridNode_add_unit V ((i.val : ℤ) + 2 * k) hθ0 hθ1.le,
      ← Matrix.mulVec_mulVec]
    exact negSpeedMatrix_mulVec_evenShift_intCast θ k V i
  · set lam : ℝ := 1 - θ
    refine ⟨lam, ⟨by linarith, by linarith⟩, ((k + 1 : ℤ) : ZMod N), Or.inr ?_⟩
    apply matrix_eq_of_mulVec
    intro V
    ext i
    rw [← slStepP2_eq_mulVec, slStepP2_def, foot_eq_gridNode_sub_courant]
    have harg :
        (((i.val : ℤ) : ℝ) - C) * gridSpacing N =
          ((((i.val : ℤ) + 2 * (k + 1) : ℤ) : ℝ) - lam) * gridSpacing N := by
      have hm2k1 : (m : ℝ) = 2 * (k : ℝ) + 1 := by
        rw [hk]
        push_cast
        ring
      congr 1
      simp only [lam, θ, C]
      push_cast
      linarith
    rw [harg, piecewiseP2Interp_gridNode_sub_unit V ((i.val : ℤ) + 2 * (k + 1))
      (by linarith) (by linarith), ← Matrix.mulVec_mulVec]
    exact posSpeedMatrix_mulVec_evenShift_intCast lam (k + 1) V i

/-- For negative advection speed $a \le 0$ and Courant number
$\lambda = -a\Delta t / \Delta x \in [0, 1]$, the $\mathbb{P}_2$ semi-Lagrangian evolution matrix
equals $A(\lambda)$ \eqref{eq:schema_01}. -/
theorem slEvolutionMatrix_eq_negSpeedMatrix (N : ℕ) [NeZero N] {a dt : ℝ}
    (hlam0 : 0 ≤ -NumericalAnalysis.courantNumber a dt (gridSpacing N))
    (hlam1 : -NumericalAnalysis.courantNumber a dt (gridSpacing N) ≤ 1) :
    slEvolutionMatrix N a dt =
      negSpeedMatrix N (-NumericalAnalysis.courantNumber a dt (gridSpacing N)) := by
  apply matrix_eq_of_mulVec
  intro V
  ext i
  rw [← slStepP2_eq_mulVec, slStepP2_def, foot_eq_gridNode_sub_courant]
  have harg :
      (((i.val : ℤ) : ℝ) - NumericalAnalysis.courantNumber a dt (gridSpacing N)) *
        gridSpacing N =
      (((i.val : ℤ) : ℝ) + (-NumericalAnalysis.courantNumber a dt (gridSpacing N))) *
        gridSpacing N := by
    ring
  rw [harg, piecewiseP2Interp_gridNode_add_unit V (i.val : ℤ) hlam0 hlam1]
  simp

/-- For positive advection speed $a \ge 0$ and Courant number
$\lambda = a\Delta t / \Delta x \in [0, 1]$, the $\mathbb{P}_2$ semi-Lagrangian evolution matrix
equals $B(\lambda)$ \eqref{eq:schema_02}. -/
theorem slEvolutionMatrix_eq_posSpeedMatrix (N : ℕ) [NeZero N] {a dt : ℝ}
    (hlam0 : 0 ≤ NumericalAnalysis.courantNumber a dt (gridSpacing N))
    (hlam1 : NumericalAnalysis.courantNumber a dt (gridSpacing N) ≤ 1) :
    slEvolutionMatrix N a dt =
      posSpeedMatrix N (NumericalAnalysis.courantNumber a dt (gridSpacing N)) := by
  apply matrix_eq_of_mulVec
  intro V
  ext i
  rw [← slStepP2_eq_mulVec, slStepP2_def, foot_eq_gridNode_sub_courant,
    piecewiseP2Interp_gridNode_sub_unit V (i.val : ℤ) hlam0 hlam1]
  simp

/-- Worked Courant-number decomposition from Section 3.3 (`SL_P2_v6.tex:848`): when
$a \Delta t / \Delta x = 3.4$ ($a > 0$), the evolution matrix factors as
$A(0.6) R(-2)$ ($A(3/5) R(N - 2)$). -/
theorem slEvolutionMatrix_example_pos_3_4 (N : ℕ) [NeZero N] {a dt : ℝ}
    (hC : NumericalAnalysis.courantNumber a dt (gridSpacing N) = 34 / 10) :
    slEvolutionMatrix N a dt =
      negSpeedMatrix N (3 / 5) * evenShiftMatrix N ((-2 : ℤ) : ZMod N) := by
  apply matrix_eq_of_mulVec
  intro V
  ext i
  rw [← slStepP2_eq_mulVec, slStepP2_def, foot_eq_gridNode_sub_courant, hC]
  have harg :
      (((i.val : ℤ) : ℝ) - 34 / 10) * gridSpacing N =
        ((((i.val : ℤ) + 2 * (-2) : ℤ) : ℝ) + 3 / 5) * gridSpacing N := by
    push_cast
    ring
  rw [harg, piecewiseP2Interp_gridNode_add_unit V ((i.val : ℤ) + 2 * (-2))
    (by norm_num) (by norm_num), ← Matrix.mulVec_mulVec]
  exact negSpeedMatrix_mulVec_evenShift_intCast (3 / 5) (-2) V i

/-- Worked Courant-number decomposition from Section 3.3 (`SL_P2_v6.tex:848`): when
$a \Delta t / \Delta x = -5.6$ ($a < 0$, $|a|\Delta t / \Delta x = 5.6$), the evolution matrix
factors as $B(0.4) R(3)$ ($B(2/5) R(3)$). -/
theorem slEvolutionMatrix_example_neg_5_6 (N : ℕ) [NeZero N] {a dt : ℝ}
    (hC : NumericalAnalysis.courantNumber a dt (gridSpacing N) = -(56 / 10)) :
    slEvolutionMatrix N a dt =
      posSpeedMatrix N (2 / 5) * evenShiftMatrix N ((3 : ℤ) : ZMod N) := by
  apply matrix_eq_of_mulVec
  intro V
  ext i
  rw [← slStepP2_eq_mulVec, slStepP2_def, foot_eq_gridNode_sub_courant, hC]
  have harg :
      (((i.val : ℤ) : ℝ) - -(56 / 10)) * gridSpacing N =
        ((((i.val : ℤ) + 2 * 3 : ℤ) : ℝ) - 2 / 5) * gridSpacing N := by
    push_cast
    ring
  rw [harg, piecewiseP2Interp_gridNode_sub_unit V ((i.val : ℤ) + 2 * 3)
    (by norm_num) (by norm_num), ← Matrix.mulVec_mulVec]
  exact posSpeedMatrix_mulVec_evenShift_intCast (2 / 5) 3 V i

/-- **Theorem 3.2** (`SL_P2_v6.tex:897–899`): Given the 1D periodic constant-coefficient
advection equation \eqref{eq:transp}, the $\mathbb{P}_2$ semi-Lagrangian scheme \eqref{eq:sl}
(in both forms \eqref{eq:schema_01} for $a < 0$ and \eqref{eq:schema_02} for $a > 0$) is
unconditionally stable in the discrete $L^2$ norm for all grid sizes $2N$ ($N \ge 1$), arbitrary
advection speeds $a \in \mathbb{R}$, arbitrary time steps $\Delta t \in \mathbb{R}$ (arbitrary
Courant numbers), and all step counts $n \in \mathbb{N}$:
$\|(S_{a,\Delta t})^n\|_2 \le 100$ and $\|V^n\|_2 \le 100 \|V^0\|_2$. -/
theorem theorem2_sl_p2_unconditional_stability (N : ℕ) [NeZero N] (a dt : ℝ) :
    (∀ n : ℕ, ‖(slEvolutionMatrix N a dt) ^ n‖ ≤ 100) ∧
      ∀ (u₀ : ℝ → ℂ) (n : ℕ),
        ‖WithLp.toLp 2 (slIterateP2 N a dt u₀ n)‖ ≤
          100 * ‖WithLp.toLp 2 (slIterateP2 N a dt u₀ 0)‖ := by
  have hop : ∀ n : ℕ, ‖(slEvolutionMatrix N a dt) ^ n‖ ≤ 100 := by
    intro n
    obtain ⟨lam, hlam, k, hdecomp⟩ := slEvolutionMatrix_eq_evenShift_decomp N a dt
    rcases hdecomp with hA | hB
    · rw [hA]
      exact l2_opNorm_negSpeed_mul_evenShift_pow_le hlam k n
    · rw [hB]
      exact l2_opNorm_posSpeed_mul_evenShift_pow_le hlam k n
  refine ⟨hop, fun u₀ n ↦ ?_⟩
  rw [slIterateP2_eq_pow_mulVec, slIterateP2_zero]
  set T := Matrix.toEuclideanCLM (n := ZMod (2 * N)) (𝕜 := ℂ) ((slEvolutionMatrix N a dt) ^ n)
  have hvec :
      WithLp.toLp 2 ((slEvolutionMatrix N a dt) ^ n *ᵥ initialGridSample N u₀) =
        T (WithLp.toLp 2 (initialGridSample N u₀)) := rfl
  rw [hvec]
  calc
    ‖T (WithLp.toLp 2 (initialGridSample N u₀))‖
      ≤ ‖T‖ * ‖WithLp.toLp 2 (initialGridSample N u₀)‖ := T.le_opNorm _
    _ = ‖(slEvolutionMatrix N a dt) ^ n‖ * ‖WithLp.toLp 2 (initialGridSample N u₀)‖ := rfl
    _ ≤ 100 * ‖WithLp.toLp 2 (initialGridSample N u₀)‖ :=
        mul_le_mul_of_nonneg_right (hop n) (norm_nonneg _)

end SemiLagrangianEvolutionAndStability

end Papers.arxiv_2610_19806
