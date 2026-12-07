module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandr Semenov, Alexander Fradkov, "A
   Priori Integral Persistent Excitation in Conservative Polynomial ODEs with Higher-Order
   Interactions", arXiv:2607.00091, https://arxiv.org/abs/2607.00091. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Dynamics.Flow
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2607_00091.Basic
public import Papers.arxiv_2607_00091.ThreeWaves
public import TauCeti.Geometry.Manifold.Flow.Complete

import PaperLib.Analysis.ODE.LiouvilleVolume
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Group.CocompactMap
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Papers.arxiv_2607_00091.ParamNondegeneracy
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow

/-!
# Global Flow, Liouville Volume Preservation, and Conservative System for Three-Wave Interactions

This module completes the dynamical-systems setup for the reduced three-wave interaction model on
$\mathbb{R}^6$ (`Papers.arxiv_2607_00091.ThreeWaves`) under standard Lean axioms:

1. **Complex–real equivalence**: Splitting $A_j = x_j + i y_j$ identifies the complex three-wave
   ODE (`eq:triad_complex_2`) with the 6-dimensional real polynomial system (`eq:triad_real_2`)
   both pointwise on derivatives (`triad_complex_iff_real`) and along curves
   (`triad_complex_ode_iff_real_ode`).
2. **Completeness and global flow**: Using a coercive linear combination
   $c_1 I_{13}^\kappa(z) + c_2 I_{23}^\kappa(z)$ of the Manley–Rowe first integrals, the
   three-wave polynomial vector field is complete for every coupling parameter
   $\kappa \in \mathbb{R}^3$ in the six non-explosive nonzero octants ($\kappa_i \ne 0$ and
   $\kappa_0 \kappa_2 > 0 \lor \kappa_1 \kappa_2 > 0$) (`triad_isCompleteVectorField`), inducing
   the global flow `triadFlow` on $\mathbb{R}^6$ that leaves every spectral band $K_\kappa$
   invariant (`mapsTo_triadFlow_band`). Conversely, `triad_blowup_explosive_octant` exhibits an
   explicit finite-time blowup solution at $\kappa = (1, 1, -1)$.
3. **Liouville Lebesgue-measure preservation**: Combining the zero-divergence identity
   `triad_divergence_zero` with Liouville's theorem
   (`ODE.measurePreserving_flow_pi_of_divergence_eq_zero`), the three-wave flow preserves
   6-dimensional Lebesgue measure (`triad_measurePreserving`) on all six non-explosive octants,
   completing Proposition `prop:triad_basic_2`.
4. **Band volume positivity and `ConservativePolyODESystem 6` instantiation**: On the three
   non-explosive octants with $\kappa_2 > 0$ and $\kappa_0 > 0 \lor \kappa_1 > 0$ (i.e. $(+,+,+)$,
   $(-,+,+)$, and $(+,-,+)$), for admissible band parameters $0 < a_1 < b_1$, $0 < a_2 < b_2$, and
   $\delta > 0$ satisfying the sharp octant gap condition, the compact band $K_\kappa$ has
   strictly positive finite Lebesgue measure (`triad_band_volume_pos`), yielding the full
   conservative polynomial ODE system instance `triadConservativeSystem` equipped with normalized
   Lebesgue measure on $K_\kappa$, together with the concrete non-degenerate 6D witness
   `triadTestConservativeSystem` at $(z_*, \kappa^0)$.
5. **Generic parametric nondegeneracy**: Expressing `triadPolyField` as a linearly parameterized
   polynomial family in $\kappa \in \mathbb{R}^3$ and combining `param_nondegeneracy` with
   `triad_test_point_nondegenerate` proves that the degenerate parameter locus
   $\{\kappa \in D : Q(z_*, \kappa) = 0\}$ has Lebesgue measure zero whenever $\kappa^0 \in D$
   (`triad_param_nondegeneracy`).

## Main declarations

- `Papers.arxiv_2607_00091.triad_complex_iff_real`,
  `Papers.arxiv_2607_00091.triad_complex_ode_iff_real_ode`: algebraic and curve-level equivalence
  between the complex three-wave ODE (`eq:triad_complex_2`) and the real 6D polynomial ODE
  (`eq:triad_real_2`).
- `Papers.arxiv_2607_00091.triad_isCompleteVectorField`: completeness of the three-wave vector
  field on $\mathbb{R}^6$ across all six non-explosive nonzero octants.
- `Papers.arxiv_2607_00091.triad_blowup_explosive_octant`: finite-time blowup witness at
  $\kappa = (1, 1, -1)$ showing completeness fails in explosive octants.
- `Papers.arxiv_2607_00091.triadFlow`: global flow of the three-wave system on $\mathbb{R}^6$,
  with group, continuity, ODE, conservation, and band-invariance lemmas.
- `Papers.arxiv_2607_00091.triad_measurePreserving`: 6-dimensional Lebesgue measure preservation
  of `triadFlow` via Liouville's theorem.
- `Papers.arxiv_2607_00091.triad_band_volume_pos`: strict positivity and finiteness of the
  Lebesgue volume of the spectral band $K_\kappa$ across $(+,+,+)$, $(-,+,+)$, and $(+,-,+)$.
- `Papers.arxiv_2607_00091.triadConservativeSystem`: instantiation of
  `ConservativePolyODESystem 6` on the three-wave band $K_\kappa$ with normalized Lebesgue measure.
- `Papers.arxiv_2607_00091.triadTestConservativeSystem`: concrete non-degenerate 6D instance at
  $z_* = (1, 2, 3, 4, 5, 6)$ and $\kappa^0 = (1/3, 1/3, 1/3)$.
- `Papers.arxiv_2607_00091.triad_param_nondegeneracy`: Lebesgue measure zero of the degenerate
  parameter locus $\{\kappa \in D : Q(z_*, \kappa) = 0\}$.

## Source correspondence

Corresponds to `main_34_.tex` (Section 5 and Subsection 5.1):

- Eqs. (7)–(8): `triad_complex_iff_real`,
  `triad_complex_ode_iff_real_ode`.
- Proposition 6: `triad_isCompleteVectorField`, `triadFlow`,
  `triad_measurePreserving`, `triad_blowup_explosive_octant`.
- Eq. (10), Assumption 2: `mapsTo_triadFlow_band`,
  `triad_band_volume_pos`, `triadConservativeSystem`, `triadTestConservativeSystem`.
- Subsection 5.1 (application of Proposition 3):
  `triad_param_nondegeneracy`.

## Formalization Notes

- Global completeness and Lebesgue-measure preservation (`triad_isCompleteVectorField`,
  `triadFlow`, `triad_measurePreserving`) are established on all six non-explosive nonzero octants
  ($\kappa_i \ne 0$ and $\kappa_0 \kappa_2 > 0 \lor \kappa_1 \kappa_2 > 0$); the remaining
  mixed-sign octants $(+,+,-)$ and $(-,-,+)$ admit finite-time blowup
  (`triad_blowup_explosive_octant`).
- Band compactness, positive volume, and `triadConservativeSystem` cover all three non-explosive
  octants $(+,+,+)$, $(-,+,+)$, and $(+,-,+)$ where $K_\kappa$ can be nonempty.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Manifold Topology

namespace Papers.arxiv_2607_00091

@[elab_as_elim]
private lemma fin6_cases {P : Fin 6 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (i : Fin 6) : P i := by
  rcases i with ⟨_ | _ | _ | _ | _ | _ | _, hi⟩
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · omega

section ComplexRealEquivalence

/-- **Algebraic equivalence between complex and real three-wave equations** (`eq:triad_complex_2`,
`eq:triad_real_2`): writing $A_j = x_j + i y_j$ and $\dot{A}_j = \dot{x}_j + i \dot{y}_j$ for
$z = (x_1, y_1, x_2, y_2, x_3, y_3)$ and $z' = (\dot{x}_1, \dot{y}_1, \dot{x}_2, \dot{y}_2,
\dot{x}_3, \dot{y}_3)$, the complex three-wave relations
$i \dot{A}_1 = \kappa_1 \overline{A_2} A_3$, $i \dot{A}_2 = \kappa_2 \overline{A_1} A_3$, and
$i \dot{A}_3 = \kappa_3 A_1 A_2$ hold if and only if $z' = f(z, \kappa)$ for the real polynomial
vector field `triadPolyField κ`. -/
theorem triad_complex_iff_real (κ : Fin 3 → ℝ) (z z' : Fin 6 → ℝ) :
    (Complex.I * ((z' 0 : ℂ) + Complex.I * (z' 1 : ℂ)) =
        (κ 0 : ℂ) * star ((z 2 : ℂ) + Complex.I * (z 3 : ℂ)) *
          ((z 4 : ℂ) + Complex.I * (z 5 : ℂ)) ∧
      Complex.I * ((z' 2 : ℂ) + Complex.I * (z' 3 : ℂ)) =
        (κ 1 : ℂ) * star ((z 0 : ℂ) + Complex.I * (z 1 : ℂ)) *
          ((z 4 : ℂ) + Complex.I * (z 5 : ℂ)) ∧
      Complex.I * ((z' 4 : ℂ) + Complex.I * (z' 5 : ℂ)) =
        (κ 2 : ℂ) * ((z 0 : ℂ) + Complex.I * (z 1 : ℂ)) *
          ((z 2 : ℂ) + Complex.I * (z 3 : ℂ))) ↔
      z' = polyVecFieldEval (triadPolyField κ) z := by
  simp only [Complex.ext_iff, Complex.star_def, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, one_mul,
    add_zero, zero_add, sub_zero, zero_sub]
  constructor
  · rintro ⟨⟨h1re, h1im⟩, ⟨h2re, h2im⟩, ⟨h3re, h3im⟩⟩
    ext i
    induction i using fin6_cases
    · simp only [polyVecFieldEval_apply, triadPolyField_zero, map_mul, map_sub,
        MvPolynomial.eval_C, MvPolynomial.eval_X]
      rw [h1im]; ring
    · simp only [polyVecFieldEval_apply, triadPolyField_one, map_mul, map_add, map_neg,
        MvPolynomial.eval_C, MvPolynomial.eval_X]
      have h : z' 1 = -(-z' 1) := by ring
      rw [h, h1re]; ring
    · simp only [polyVecFieldEval_apply, triadPolyField_two, map_mul, map_sub,
        MvPolynomial.eval_C, MvPolynomial.eval_X]
      rw [h2im]; ring
    · simp only [polyVecFieldEval_apply, triadPolyField_three, map_mul, map_add, map_neg,
        MvPolynomial.eval_C, MvPolynomial.eval_X]
      have h : z' 3 = -(-z' 3) := by ring
      rw [h, h2re]; ring
    · simp only [polyVecFieldEval_apply, triadPolyField_four, map_mul, map_add,
        MvPolynomial.eval_C, MvPolynomial.eval_X]
      rw [h3im]; ring
    · simp only [polyVecFieldEval_apply, triadPolyField_five, map_mul, map_sub, map_neg,
        MvPolynomial.eval_C, MvPolynomial.eval_X]
      have h : z' 5 = -(-z' 5) := by ring
      rw [h, h3re]; ring
  · intro hz
    have h0 := congr_fun hz 0
    have h1 := congr_fun hz 1
    have h2 := congr_fun hz 2
    have h3 := congr_fun hz 3
    have h4 := congr_fun hz 4
    have h5 := congr_fun hz 5
    simp only [polyVecFieldEval_apply, triadPolyField_zero, triadPolyField_one,
      triadPolyField_two, triadPolyField_three, triadPolyField_four, triadPolyField_five,
      map_mul, map_sub, map_add, map_neg, MvPolynomial.eval_C,
      MvPolynomial.eval_X] at h0 h1 h2 h3 h4 h5
    refine ⟨⟨by rw [h1]; ring, by rw [h0]; ring⟩,
      ⟨by rw [h3]; ring, by rw [h2]; ring⟩,
      ⟨by rw [h5]; ring, by rw [h4]; ring⟩⟩

/-- **Curve-level equivalence between the complex and real three-wave ODEs** (`eq:triad_complex_2`,
`eq:triad_real_2`): a trajectory $z : \mathbb{R} \to \mathbb{R}^6$ satisfies the real polynomial
ODE $\dot{z}(t) = f(z(t), \kappa)$ at $t \in \mathbb{R}$ if and only if the complex amplitudes
$A_j(s) = z_{2j-2}(s) + i z_{2j-1}(s)$ ($j = 1, 2, 3$) are differentiable at $t$ and satisfy the
complex three-wave system (`eq:triad_complex_2`) at $t$. -/
theorem triad_complex_ode_iff_real_ode (κ : Fin 3 → ℝ) (z : ℝ → Fin 6 → ℝ) (t : ℝ) :
    (∃ A₁' A₂' A₃' : ℂ,
        HasDerivAt (fun s ↦ (z s 0 : ℂ) + Complex.I * (z s 1 : ℂ)) A₁' t ∧
        HasDerivAt (fun s ↦ (z s 2 : ℂ) + Complex.I * (z s 3 : ℂ)) A₂' t ∧
        HasDerivAt (fun s ↦ (z s 4 : ℂ) + Complex.I * (z s 5 : ℂ)) A₃' t ∧
        Complex.I * A₁' = (κ 0 : ℂ) * star ((z t 2 : ℂ) + Complex.I * (z t 3 : ℂ)) *
          ((z t 4 : ℂ) + Complex.I * (z t 5 : ℂ)) ∧
        Complex.I * A₂' = (κ 1 : ℂ) * star ((z t 0 : ℂ) + Complex.I * (z t 1 : ℂ)) *
          ((z t 4 : ℂ) + Complex.I * (z t 5 : ℂ)) ∧
        Complex.I * A₃' = (κ 2 : ℂ) * ((z t 0 : ℂ) + Complex.I * (z t 1 : ℂ)) *
          ((z t 2 : ℂ) + Complex.I * (z t 3 : ℂ))) ↔
      HasDerivAt z (polyVecFieldEval (triadPolyField κ) (z t)) t := by
  have hcomp : ∀ (x y : ℝ → ℝ) (A' : ℂ),
      HasDerivAt (fun s ↦ (x s : ℂ) + Complex.I * (y s : ℂ)) A' t →
      HasDerivAt x A'.re t ∧ HasDerivAt y A'.im t := by
    intro x y A' hA
    constructor
    · have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hA
      have hfn : (⇑Complex.reCLM ∘ fun s ↦ (x s : ℂ) + Complex.I * (y s : ℂ)) = x := by
        funext s
        simp [Complex.reCLM_apply]
      rwa [hfn] at hre
    · have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hA
      have hfn : (⇑Complex.imCLM ∘ fun s ↦ (x s : ℂ) + Complex.I * (y s : ℂ)) = y := by
        funext s
        simp [Complex.imCLM_apply]
      rwa [hfn] at him
  have hbuild : ∀ (x y : ℝ → ℝ) (x' y' : ℝ),
      HasDerivAt x x' t → HasDerivAt y y' t →
      HasDerivAt (fun s ↦ (x s : ℂ) + Complex.I * (y s : ℂ))
        ((x' : ℂ) + Complex.I * (y' : ℂ)) t := by
    intro x y x' y' hx hy
    have hxc : HasDerivAt (fun s ↦ (x s : ℂ)) (x' : ℂ) t :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hx
    have hyc : HasDerivAt (fun s ↦ (y s : ℂ)) (y' : ℂ) t :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hy
    exact hxc.add (hyc.const_mul Complex.I)
  constructor
  · rintro ⟨A₁', A₂', A₃', hA₁, hA₂, hA₃, heq1, heq2, heq3⟩
    obtain ⟨hx1, hy1⟩ := hcomp _ _ _ hA₁
    obtain ⟨hx2, hy2⟩ := hcomp _ _ _ hA₂
    obtain ⟨hx3, hy3⟩ := hcomp _ _ _ hA₃
    let z' : Fin 6 → ℝ := ![A₁'.re, A₁'.im, A₂'.re, A₂'.im, A₃'.re, A₃'.im]
    have hsplit : ∀ w : ℂ, (w.re : ℂ) + Complex.I * (w.im : ℂ) = w := fun w ↦ by
      rw [mul_comm Complex.I, Complex.re_add_im]
    have hz' : z' = polyVecFieldEval (triadPolyField κ) (z t) := by
      refine (triad_complex_iff_real κ (z t) z').mp ?_
      simpa only [z', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hsplit] using
        ⟨heq1, heq2, heq3⟩
    rw [← hz', hasDerivAt_pi]
    intro i
    induction i using fin6_cases
    · exact hx1
    · exact hy1
    · exact hx2
    · exact hy2
    · exact hx3
    · exact hy3
  · intro hz
    have hcoord := hasDerivAt_pi.mp hz
    let z' := polyVecFieldEval (triadPolyField κ) (z t)
    obtain ⟨heq1, heq2, heq3⟩ := (triad_complex_iff_real κ (z t) z').mpr rfl
    exact ⟨(z' 0 : ℂ) + Complex.I * (z' 1 : ℂ),
      (z' 2 : ℂ) + Complex.I * (z' 3 : ℂ),
      (z' 4 : ℂ) + Complex.I * (z' 5 : ℂ),
      hbuild _ _ _ _ (hcoord 0) (hcoord 1),
      hbuild _ _ _ _ (hcoord 2) (hcoord 3),
      hbuild _ _ _ _ (hcoord 4) (hcoord 5),
      heq1, heq2, heq3⟩

end ComplexRealEquivalence

section GlobalFlow

private lemma contDiff_eval_mvPolynomial {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ 1 (fun x : Fin n → ℝ ↦ MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa only [MvPolynomial.eval_C] using contDiff_const
  | add p q ihp ihq =>
    simpa only [MvPolynomial.eval_add] using ihp.add ihq
  | mul_X p k ihp =>
    simpa only [MvPolynomial.eval_mul, MvPolynomial.eval_X] using
      ihp.mul (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) k)

private lemma contDiff_triadVecField (κ : Fin 3 → ℝ) :
    ContDiff ℝ 1 (polyVecFieldEval (triadPolyField κ)) :=
  contDiff_pi.mpr fun i ↦ contDiff_eval_mvPolynomial (triadPolyField κ i)

private noncomputable def triadEnergyCoeffs (κ : Fin 3 → ℝ) : ℝ × ℝ :=
  if 0 < κ 2 then
    if 0 < κ 0 ∧ 0 < κ 1 then (1, 1)
    else if 0 < κ 1 then (-1, 2)
    else (2, -1)
  else
    if κ 0 < 0 ∧ κ 1 < 0 then (-1, -1)
    else if κ 1 < 0 then (1, -2)
    else (-2, 1)

private noncomputable def triadEnergy (κ : Fin 3 → ℝ) (z : Fin 6 → ℝ) : ℝ :=
  (triadEnergyCoeffs κ).1 * triadIntegral13 κ z +
    (triadEnergyCoeffs κ).2 * triadIntegral23 κ z

private lemma triadEnergyCoeffs_pos {κ : Fin 3 → ℝ}
    (hκ0 : κ 0 ≠ 0) (hκ1 : κ 1 ≠ 0) (hκ2 : κ 2 ≠ 0)
    (hsign : 0 < κ 0 * κ 2 ∨ 0 < κ 1 * κ 2) :
    0 < (triadEnergyCoeffs κ).1 / κ 0 ∧
      0 < (triadEnergyCoeffs κ).2 / κ 1 ∧
      0 < ((triadEnergyCoeffs κ).1 + (triadEnergyCoeffs κ).2) / κ 2 := by
  dsimp only [triadEnergyCoeffs]
  rcases lt_or_gt_of_ne hκ2 with h2neg | h2pos
  · have hnot2 : ¬ 0 < κ 2 := not_lt.mpr h2neg.le
    simp only [hnot2, ↓reduceIte]
    have h01 : κ 0 < 0 ∨ κ 1 < 0 := by
      rcases hsign with h | h
      · exact Or.inl (by nlinarith)
      · exact Or.inr (by nlinarith)
    by_cases hboth : κ 0 < 0 ∧ κ 1 < 0
    · simp only [hboth, ↓reduceIte]
      refine ⟨div_pos_of_neg_of_neg (by norm_num) hboth.1,
        div_pos_of_neg_of_neg (by norm_num) hboth.2,
        div_pos_of_neg_of_neg (by norm_num) h2neg⟩
    · simp only [hboth, ↓reduceIte]
      by_cases h1 : κ 1 < 0
      · simp only [h1, ↓reduceIte]
        have h0 : 0 < κ 0 := lt_of_le_of_ne (not_lt.mp fun h0' ↦ hboth ⟨h0', h1⟩) hκ0.symm
        refine ⟨div_pos (by norm_num) h0, div_pos_of_neg_of_neg (by norm_num) h1,
          div_pos_of_neg_of_neg (by norm_num) h2neg⟩
      · simp only [h1, ↓reduceIte]
        have h0 : κ 0 < 0 := h01.resolve_right h1
        have h1pos : 0 < κ 1 := lt_of_le_of_ne (not_lt.mp h1) hκ1.symm
        refine ⟨div_pos_of_neg_of_neg (by norm_num) h0, div_pos (by norm_num) h1pos,
          div_pos_of_neg_of_neg (by norm_num) h2neg⟩
  · simp only [h2pos, ↓reduceIte]
    have h01 : 0 < κ 0 ∨ 0 < κ 1 := by
      rcases hsign with h | h
      · exact Or.inl (by nlinarith)
      · exact Or.inr (by nlinarith)
    by_cases hboth : 0 < κ 0 ∧ 0 < κ 1
    · simp only [hboth, ↓reduceIte]
      refine ⟨div_pos (by norm_num) hboth.1, div_pos (by norm_num) hboth.2,
        div_pos (by norm_num) h2pos⟩
    · simp only [hboth, ↓reduceIte]
      by_cases h1 : 0 < κ 1
      · simp only [h1, ↓reduceIte]
        have h0 : κ 0 < 0 := lt_of_le_of_ne (not_lt.mp fun h0' ↦ hboth ⟨h0', h1⟩) hκ0
        refine ⟨div_pos_of_neg_of_neg (by norm_num) h0, div_pos (by norm_num) h1,
          div_pos (by norm_num) h2pos⟩
      · simp only [h1, ↓reduceIte]
        have h0 : 0 < κ 0 := h01.resolve_right h1
        have h1neg : κ 1 < 0 := lt_of_le_of_ne (not_lt.mp h1) hκ1
        refine ⟨div_pos (by norm_num) h0, div_pos_of_neg_of_neg (by norm_num) h1neg,
          div_pos (by norm_num) h2pos⟩

private lemma triadEnergy_eq (κ : Fin 3 → ℝ) (z : Fin 6 → ℝ) :
    triadEnergy κ z =
      ((triadEnergyCoeffs κ).1 / κ 0) * (z 0 ^ 2 + z 1 ^ 2) +
        ((triadEnergyCoeffs κ).2 / κ 1) * (z 2 ^ 2 + z 3 ^ 2) +
        (((triadEnergyCoeffs κ).1 + (triadEnergyCoeffs κ).2) / κ 2) * (z 4 ^ 2 + z 5 ^ 2) := by
  dsimp only [triadEnergy]
  rw [triadIntegral13_def, triadIntegral23_def]
  ring

private lemma triadEnergy_nonneg {κ : Fin 3 → ℝ}
    (hκ0 : κ 0 ≠ 0) (hκ1 : κ 1 ≠ 0) (hκ2 : κ 2 ≠ 0)
    (hsign : 0 < κ 0 * κ 2 ∨ 0 < κ 1 * κ 2) (z : Fin 6 → ℝ) :
    0 ≤ triadEnergy κ z := by
  obtain ⟨hc0, hc1, hc2⟩ := triadEnergyCoeffs_pos hκ0 hκ1 hκ2 hsign
  rw [triadEnergy_eq]
  positivity

private lemma differentiable_triadEnergy (κ : Fin 3 → ℝ) :
    Differentiable ℝ (triadEnergy κ) := by
  have h13 : Differentiable ℝ (triadIntegral13 κ) := by
    have h : triadIntegral13 κ = fun z ↦
        (z 0 ^ 2 + z 1 ^ 2) * (κ 0)⁻¹ + (z 4 ^ 2 + z 5 ^ 2) * (κ 2)⁻¹ := by
      ext z
      rw [triadIntegral13_def, div_eq_mul_inv, div_eq_mul_inv]
    rw [h]
    exact ((((differentiable_apply 0).pow 2).add ((differentiable_apply 1).pow 2)).mul_const _).add
      ((((differentiable_apply 4).pow 2).add ((differentiable_apply 5).pow 2)).mul_const _)
  have h23 : Differentiable ℝ (triadIntegral23 κ) := by
    have h : triadIntegral23 κ = fun z ↦
        (z 2 ^ 2 + z 3 ^ 2) * (κ 1)⁻¹ + (z 4 ^ 2 + z 5 ^ 2) * (κ 2)⁻¹ := by
      ext z
      rw [triadIntegral23_def, div_eq_mul_inv, div_eq_mul_inv]
    rw [h]
    exact ((((differentiable_apply 2).pow 2).add ((differentiable_apply 3).pow 2)).mul_const _).add
      ((((differentiable_apply 4).pow 2).add ((differentiable_apply 5).pow 2)).mul_const _)
  exact (h13.const_mul _).add (h23.const_mul _)

private lemma fderiv_triadEnergy_vecField {κ : Fin 3 → ℝ}
    (hκ0 : κ 0 ≠ 0) (hκ1 : κ 1 ≠ 0) (hκ2 : κ 2 ≠ 0) (z : Fin 6 → ℝ) :
    fderiv ℝ (triadEnergy κ) z (polyVecFieldEval (triadPolyField κ) z) = 0 := by
  have hp : ∀ i : Fin 6, HasFDerivAt (fun y : Fin 6 → ℝ ↦ y i ^ 2)
      (((2 : ℕ) • z i ^ (2 - 1)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) i) z := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) i).hasFDerivAt.pow 2
  have h13 : HasFDerivAt (triadIntegral13 κ)
      ((κ 0)⁻¹ • (((2 : ℕ) • z 0 ^ (2 - 1)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 0 +
        ((2 : ℕ) • z 1 ^ (2 - 1)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 1) +
        (κ 2)⁻¹ • (((2 : ℕ) • z 4 ^ (2 - 1)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 4 +
        ((2 : ℕ) • z 5 ^ (2 - 1)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 5)) z := by
    have hsum := (((hp 0).fun_add (hp 1)).const_smul (κ 0)⁻¹).fun_add
      (((hp 4).fun_add (hp 5)).const_smul (κ 2)⁻¹)
    convert hsum using 1
    ext y
    rw [triadIntegral13_def]
    simp only [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  have h23 : HasFDerivAt (triadIntegral23 κ)
      ((κ 1)⁻¹ • (((2 : ℕ) • z 2 ^ (2 - 1)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 2 +
        ((2 : ℕ) • z 3 ^ (2 - 1)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 3) +
        (κ 2)⁻¹ • (((2 : ℕ) • z 4 ^ (2 - 1)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 4 +
        ((2 : ℕ) • z 5 ^ (2 - 1)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 5)) z := by
    have hsum := (((hp 2).fun_add (hp 3)).const_smul (κ 1)⁻¹).fun_add
      (((hp 4).fun_add (hp 5)).const_smul (κ 2)⁻¹)
    convert hsum using 1
    ext y
    rw [triadIntegral23_def]
    simp only [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  have hED : HasFDerivAt (triadEnergy κ)
      ((triadEnergyCoeffs κ).1 •
          ((κ 0)⁻¹ • (((2 : ℕ) • z 0 ^ (2 - 1)) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 0 +
            ((2 : ℕ) • z 1 ^ (2 - 1)) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 1) +
            (κ 2)⁻¹ • (((2 : ℕ) • z 4 ^ (2 - 1)) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 4 +
            ((2 : ℕ) • z 5 ^ (2 - 1)) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 5)) +
        (triadEnergyCoeffs κ).2 •
          ((κ 1)⁻¹ • (((2 : ℕ) • z 2 ^ (2 - 1)) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 2 +
            ((2 : ℕ) • z 3 ^ (2 - 1)) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 3) +
            (κ 2)⁻¹ • (((2 : ℕ) • z 4 ^ (2 - 1)) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 4 +
            ((2 : ℕ) • z 5 ^ (2 - 1)) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 5))) z := by
    have hraw := (h13.const_smul (triadEnergyCoeffs κ).1).fun_add
      (h23.const_smul (triadEnergyCoeffs κ).2)
    convert hraw using 1
    ext y
    simp [triadEnergy, smul_eq_mul]
  rw [hED.fderiv]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.proj_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul,
    polyVecFieldEval_apply, triadPolyField_zero, triadPolyField_one, triadPolyField_two,
    triadPolyField_three, triadPolyField_four, triadPolyField_five, map_mul, map_sub,
    map_add, map_neg, MvPolynomial.eval_C, MvPolynomial.eval_X]
  field_simp [hκ0, hκ1, hκ2]
  ring

private noncomputable def triadEnergyLowerCoeff (κ : Fin 3 → ℝ) : ℝ :=
  min ((triadEnergyCoeffs κ).1 / κ 0)
    (min ((triadEnergyCoeffs κ).2 / κ 1)
      (((triadEnergyCoeffs κ).1 + (triadEnergyCoeffs κ).2) / κ 2))

private lemma triadEnergyLowerCoeff_pos {κ : Fin 3 → ℝ}
    (hκ0 : κ 0 ≠ 0) (hκ1 : κ 1 ≠ 0) (hκ2 : κ 2 ≠ 0)
    (hsign : 0 < κ 0 * κ 2 ∨ 0 < κ 1 * κ 2) :
    0 < triadEnergyLowerCoeff κ := by
  obtain ⟨hc0, hc1, hc2⟩ := triadEnergyCoeffs_pos hκ0 hκ1 hκ2 hsign
  exact lt_min hc0 (lt_min hc1 hc2)

private lemma triadEnergy_coercive {κ : Fin 3 → ℝ}
    (hκ0 : κ 0 ≠ 0) (hκ1 : κ 1 ≠ 0) (hκ2 : κ 2 ≠ 0)
    (hsign : 0 < κ 0 * κ 2 ∨ 0 < κ 1 * κ 2) (z : Fin 6 → ℝ) :
    triadEnergyLowerCoeff κ * ‖z‖ ^ 2 ≤ triadEnergy κ z := by
  set c : ℝ := triadEnergyLowerCoeff κ
  have hc_pos : 0 < c := triadEnergyLowerCoeff_pos hκ0 hκ1 hκ2 hsign
  have hG_nn : 0 ≤ triadEnergy κ z := triadEnergy_nonneg hκ0 hκ1 hκ2 hsign z
  obtain ⟨hc0, hc1, hc2⟩ := triadEnergyCoeffs_pos hκ0 hκ1 hκ2 hsign
  have hcoord : ∀ i : Fin 6, c * z i ^ 2 ≤ triadEnergy κ z := by
    intro i
    rw [triadEnergy_eq]
    have h0 : 0 ≤ (triadEnergyCoeffs κ).1 / κ 0 * z 0 ^ 2 := mul_nonneg hc0.le (sq_nonneg _)
    have h1 : 0 ≤ (triadEnergyCoeffs κ).1 / κ 0 * z 1 ^ 2 := mul_nonneg hc0.le (sq_nonneg _)
    have h2 : 0 ≤ (triadEnergyCoeffs κ).2 / κ 1 * z 2 ^ 2 := mul_nonneg hc1.le (sq_nonneg _)
    have h3 : 0 ≤ (triadEnergyCoeffs κ).2 / κ 1 * z 3 ^ 2 := mul_nonneg hc1.le (sq_nonneg _)
    have h4 : 0 ≤ ((triadEnergyCoeffs κ).1 + (triadEnergyCoeffs κ).2) / κ 2 * z 4 ^ 2 :=
      mul_nonneg hc2.le (sq_nonneg _)
    have h5 : 0 ≤ ((triadEnergyCoeffs κ).1 + (triadEnergyCoeffs κ).2) / κ 2 * z 5 ^ 2 :=
      mul_nonneg hc2.le (sq_nonneg _)
    have hsplit : (triadEnergyCoeffs κ).1 / κ 0 * (z 0 ^ 2 + z 1 ^ 2) +
        (triadEnergyCoeffs κ).2 / κ 1 * (z 2 ^ 2 + z 3 ^ 2) +
        ((triadEnergyCoeffs κ).1 + (triadEnergyCoeffs κ).2) / κ 2 * (z 4 ^ 2 + z 5 ^ 2) =
        (triadEnergyCoeffs κ).1 / κ 0 * z 0 ^ 2 + (triadEnergyCoeffs κ).1 / κ 0 * z 1 ^ 2 +
        (triadEnergyCoeffs κ).2 / κ 1 * z 2 ^ 2 + (triadEnergyCoeffs κ).2 / κ 1 * z 3 ^ 2 +
        ((triadEnergyCoeffs κ).1 + (triadEnergyCoeffs κ).2) / κ 2 * z 4 ^ 2 +
        ((triadEnergyCoeffs κ).1 + (triadEnergyCoeffs κ).2) / κ 2 * z 5 ^ 2 := by ring
    rw [hsplit]
    induction i using fin6_cases
    · have hle : c ≤ (triadEnergyCoeffs κ).1 / κ 0 := min_le_left _ _
      have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg (z 0))
      linarith
    · have hle : c ≤ (triadEnergyCoeffs κ).1 / κ 0 := min_le_left _ _
      have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg (z 1))
      linarith
    · have hle : c ≤ (triadEnergyCoeffs κ).2 / κ 1 := (min_le_right _ _).trans (min_le_left _ _)
      have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg (z 2))
      linarith
    · have hle : c ≤ (triadEnergyCoeffs κ).2 / κ 1 := (min_le_right _ _).trans (min_le_left _ _)
      have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg (z 3))
      linarith
    · have hle : c ≤ ((triadEnergyCoeffs κ).1 + (triadEnergyCoeffs κ).2) / κ 2 :=
        (min_le_right _ _).trans (min_le_right _ _)
      have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg (z 4))
      linarith
    · have hle : c ≤ ((triadEnergyCoeffs κ).1 + (triadEnergyCoeffs κ).2) / κ 2 :=
        (min_le_right _ _).trans (min_le_right _ _)
      have hmul := mul_le_mul_of_nonneg_right hle (sq_nonneg (z 5))
      linarith
  have hnorm_le : ‖z‖ ≤ Real.sqrt (triadEnergy κ z / c) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    rw [le_div_iff₀ hc_pos, mul_comm]
    exact hcoord i
  have hsq : ‖z‖ ^ 2 ≤ triadEnergy κ z / c := by
    calc ‖z‖ ^ 2 ≤ (Real.sqrt (triadEnergy κ z / c)) ^ 2 := by
          nlinarith [norm_nonneg z, Real.sqrt_nonneg (triadEnergy κ z / c)]
      _ = triadEnergy κ z / c := Real.sq_sqrt (div_nonneg hG_nn hc_pos.le)
  rw [le_div_iff₀ hc_pos, mul_comm] at hsq
  exact hsq

private lemma isProperMap_triadEnergy {κ : Fin 3 → ℝ}
    (hκ0 : κ 0 ≠ 0) (hκ1 : κ 1 ≠ 0) (hκ2 : κ 2 ≠ 0)
    (hsign : 0 < κ 0 * κ 2 ∨ 0 < κ 1 * κ 2) :
    IsProperMap (triadEnergy κ) := by
  have hcont : Continuous (triadEnergy κ) := (differentiable_triadEnergy κ).continuous
  refine isProperMap_iff_tendsto_cocompact.mpr ⟨hcont, ?_⟩
  set c : ℝ := triadEnergyLowerCoeff κ
  have hc_pos : 0 < c := triadEnergyLowerCoeff_pos hκ0 hκ1 hκ2 hsign
  refine Filter.tendsto_cocompact_cocompact_of_norm fun ε ↦ ?_
  refine ⟨Real.sqrt (max ε 0 / c), fun z hz ↦ ?_⟩
  have hsq_lt : max ε 0 / c < ‖z‖ ^ 2 := by
    have h1 : (Real.sqrt (max ε 0 / c)) ^ 2 < ‖z‖ ^ 2 := by
      nlinarith [Real.sqrt_nonneg (max ε 0 / c), hz]
    rwa [Real.sq_sqrt (div_nonneg (le_max_right ε 0) hc_pos.le)] at h1
  have hlt_G : max ε 0 < triadEnergy κ z := by
    have hmul : max ε 0 < c * ‖z‖ ^ 2 := by
      rwa [div_lt_iff₀ hc_pos, mul_comm] at hsq_lt
    exact lt_of_lt_of_le hmul (triadEnergy_coercive hκ0 hκ1 hκ2 hsign z)
  rw [Real.norm_of_nonneg (triadEnergy_nonneg hκ0 hκ1 hκ2 hsign z)]
  exact lt_of_le_of_lt (le_max_left ε 0) hlt_G

/-- **Completeness of the three-wave vector field** (`prop:triad_basic_2`): for any coupling
parameters $\kappa_0, \kappa_1, \kappa_2 \ne 0$ in the six non-explosive octants
($\kappa_0 \kappa_2 > 0 \lor \kappa_1 \kappa_2 > 0$), a suitable linear combination of the
Manley–Rowe invariants $I_{13}^\kappa, I_{23}^\kappa$ is a proper differentiable first integral,
so the real three-wave polynomial vector field on $\mathbb{R}^6$ is complete. -/
theorem triad_isCompleteVectorField {κ : Fin 3 → ℝ}
    (hκ0 : κ 0 ≠ 0) (hκ1 : κ 1 ≠ 0) (hκ2 : κ 2 ≠ 0)
    (hsign : 0 < κ 0 * κ 2 ∨ 0 < κ 1 * κ 2) :
    TauCeti.IsCompleteVectorField (I := 𝓘(ℝ, Fin 6 → ℝ))
      (polyVecFieldEval (triadPolyField κ)) :=
  ODE.isCompleteVectorField_of_proper_firstIntegral
    (contDiff_triadVecField κ)
    (isProperMap_triadEnergy hκ0 hκ1 hκ2 hsign)
    (differentiable_triadEnergy κ)
    (fderiv_triadEnergy_vecField hκ0 hκ1 hκ2)

/-- **Finite-time blowup in the explosive octant** $\kappa = (1, 1, -1)$: the explicit curve
$z(t) = ((1 - t)^{-1}, 0, (1 - t)^{-1}, 0, 0, (1 - t)^{-1})$ solves the real three-wave ODE on
$(-\infty, 1)$ and satisfies $\|z(t)\| \to \infty$ as $t \uparrow 1$, so global completeness fails
outside the non-explosive octants (`prop:triad_basic_2`). -/
theorem triad_blowup_explosive_octant :
    let κ : Fin 3 → ℝ := ![1, 1, -1]
    let z : ℝ → Fin 6 → ℝ := fun t ↦ ![(1 - t)⁻¹, 0, (1 - t)⁻¹, 0, 0, (1 - t)⁻¹]
    (∀ t < (1 : ℝ), HasDerivAt z (polyVecFieldEval (triadPolyField κ) (z t)) t) ∧
      Tendsto (fun t ↦ ‖z t‖) (𝓝[<] (1 : ℝ)) atTop := by
  intro κ z
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · have hne : 1 - t ≠ 0 := sub_ne_zero.mpr ht.ne'
    have hinv : HasDerivAt (fun s : ℝ ↦ (1 - s)⁻¹) ((1 - t)⁻¹ ^ 2) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
        ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).congr_deriv (by norm_num)
      convert hlin.inv hne using 1
      field_simp [hne]
    have hpi : HasDerivAt z
        ![(1 - t)⁻¹ ^ 2, 0, (1 - t)⁻¹ ^ 2, 0, 0, (1 - t)⁻¹ ^ 2] t := by
      rw [hasDerivAt_pi]
      intro i
      induction i using fin6_cases
      · simpa [z] using hinv
      · simpa [z] using hasDerivAt_const t (0 : ℝ)
      · simpa [z] using hinv
      · simpa [z] using hasDerivAt_const t (0 : ℝ)
      · simpa [z] using hasDerivAt_const t (0 : ℝ)
      · simpa [z] using hinv
    convert hpi using 1
    ext i
    induction i using fin6_cases <;>
      simp [κ, z, polyVecFieldEval_apply, triadPolyField_zero, triadPolyField_one,
        triadPolyField_two, triadPolyField_three, triadPolyField_four, triadPolyField_five, sq]
  · have htend : Tendsto (fun t : ℝ ↦ (1 - t)⁻¹) (𝓝[<] (1 : ℝ)) atTop := by
      refine tendsto_inv_nhdsGT_zero.comp ?_
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_const.sub continuous_id).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds |>.trans_eq (by simp))
        (eventually_nhdsWithin_of_forall fun t ht ↦ sub_pos.mpr ht)
    refine tendsto_atTop_mono (fun t ↦ ?_) htend
    have h0 : |(1 - t)⁻¹| ≤ ‖z t‖ := by
      simpa [z, Real.norm_eq_abs] using norm_le_pi_norm (z t) 0
    exact (le_abs_self _).trans h0

/-- Global flow $\Phi^t_\kappa : \mathbb{R}^6 \to \mathbb{R}^6$ of the real three-wave interaction
system (`eq:triad_real_2`) for non-explosive nonzero coupling parameters
($\kappa_0, \kappa_1, \kappa_2 \ne 0$ and $\kappa_0 \kappa_2 > 0 \lor \kappa_1 \kappa_2 > 0$). -/
noncomputable def triadFlow {κ : Fin 3 → ℝ}
    (hκ0 : κ 0 ≠ 0) (hκ1 : κ 1 ≠ 0) (hκ2 : κ 2 ≠ 0)
    (hsign : 0 < κ 0 * κ 2 ∨ 0 < κ 1 * κ 2) : Flow ℝ (Fin 6 → ℝ) :=
  TauCeti.globalFlow (I := 𝓘(ℝ, Fin 6 → ℝ))
    (polyVecFieldEval (triadPolyField κ))
    (ODE.contMDiff_tangentBundle_of_contDiff (contDiff_triadVecField κ))
    (triad_isCompleteVectorField hκ0 hκ1 hκ2 hsign)

/-- Identity property $\Phi^0_\kappa(z) = z$ of the three-wave global flow. -/
@[simp]
theorem triadFlow_zero {κ : Fin 3 → ℝ}
    (hκ0 : κ 0 ≠ 0) (hκ1 : κ 1 ≠ 0) (hκ2 : κ 2 ≠ 0)
    (hsign : 0 < κ 0 * κ 2 ∨ 0 < κ 1 * κ 2) (z : Fin 6 → ℝ) :
    triadFlow hκ0 hκ1 hκ2 hsign 0 z = z :=
  (triadFlow hκ0 hκ1 hκ2 hsign).map_zero_apply z

/-- Flow group law $\Phi^{s+t}_\kappa(z) = \Phi^t_\kappa(\Phi^s_\kappa(z))$ for the three-wave
global flow. -/
theorem triadFlow_add {κ : Fin 3 → ℝ}
    (hκ0 : κ 0 ≠ 0) (hκ1 : κ 1 ≠ 0) (hκ2 : κ 2 ≠ 0)
    (hsign : 0 < κ 0 * κ 2 ∨ 0 < κ 1 * κ 2) (s t : ℝ) (z : Fin 6 → ℝ) :
    triadFlow hκ0 hκ1 hκ2 hsign (s + t) z =
      triadFlow hκ0 hκ1 hκ2 hsign t (triadFlow hκ0 hκ1 hκ2 hsign s z) := by
  rw [add_comm s t]
  exact (triadFlow hκ0 hκ1 hκ2 hsign).map_add t s z

/-- Joint continuity $(t, z) \mapsto \Phi^t_\kappa(z)$ of the three-wave global flow. -/
theorem continuous_triadFlow {κ : Fin 3 → ℝ}
    (hκ0 : κ 0 ≠ 0) (hκ1 : κ 1 ≠ 0) (hκ2 : κ 2 ≠ 0)
    (hsign : 0 < κ 0 * κ 2 ∨ 0 < κ 1 * κ 2) :
    Continuous (Function.uncurry (triadFlow hκ0 hκ1 hκ2 hsign)) :=
  (triadFlow hκ0 hκ1 hκ2 hsign).cont'

/-- Every orbit of `triadFlow` solves the three-wave polynomial ODE (`eq:triad_real_2`) everywhere
in time. -/
theorem hasDerivAt_triadFlow {κ : Fin 3 → ℝ}
    (hκ0 : κ 0 ≠ 0) (hκ1 : κ 1 ≠ 0) (hκ2 : κ 2 ≠ 0)
    (hsign : 0 < κ 0 * κ 2 ∨ 0 < κ 1 * κ 2) (z : Fin 6 → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ triadFlow hκ0 hκ1 hκ2 hsign s z)
      (polyVecFieldEval (triadPolyField κ) (triadFlow hκ0 hκ1 hκ2 hsign t z)) t :=
  ODE.hasDerivAt_globalFlow_normedSpace
    (contDiff_triadVecField κ) (triad_isCompleteVectorField hκ0 hκ1 hκ2 hsign) z t

/-- Conservation of the first Manley–Rowe invariant $I_{13}^\kappa$ along `triadFlow`. -/
@[simp]
theorem triadIntegral13_triadFlow {κ : Fin 3 → ℝ}
    (hκ0 : κ 0 ≠ 0) (hκ1 : κ 1 ≠ 0) (hκ2 : κ 2 ≠ 0)
    (hsign : 0 < κ 0 * κ 2 ∨ 0 < κ 1 * κ 2) (t : ℝ) (z : Fin 6 → ℝ) :
    triadIntegral13 κ (triadFlow hκ0 hκ1 hκ2 hsign t z) = triadIntegral13 κ z := by
  have h := (triad_first_integrals hκ0 hκ1 hκ2
    (hasDerivAt_triadFlow hκ0 hκ1 hκ2 hsign z)).2.2.1 t
  simpa only [triadFlow_zero] using h

/-- Conservation of the second Manley–Rowe invariant $I_{23}^\kappa$ along `triadFlow`. -/
@[simp]
theorem triadIntegral23_triadFlow {κ : Fin 3 → ℝ}
    (hκ0 : κ 0 ≠ 0) (hκ1 : κ 1 ≠ 0) (hκ2 : κ 2 ≠ 0)
    (hsign : 0 < κ 0 * κ 2 ∨ 0 < κ 1 * κ 2) (t : ℝ) (z : Fin 6 → ℝ) :
    triadIntegral23 κ (triadFlow hκ0 hκ1 hκ2 hsign t z) = triadIntegral23 κ z := by
  have h := (triad_first_integrals hκ0 hκ1 hκ2
    (hasDerivAt_triadFlow hκ0 hκ1 hκ2 hsign z)).2.2.2.1 t
  simpa only [triadFlow_zero] using h

/-- Forward and backward invariance of every spectral band $K_\kappa$ under `triadFlow`
(`prop:triad_basic_2`, `eq:triad_band_2`). -/
theorem mapsTo_triadFlow_band {κ : Fin 3 → ℝ}
    (hκ0 : κ 0 ≠ 0) (hκ1 : κ 1 ≠ 0) (hκ2 : κ 2 ≠ 0)
    (hsign : 0 < κ 0 * κ 2 ∨ 0 < κ 1 * κ 2)
    (a₁ b₁ a₂ b₂ δ t : ℝ) :
    MapsTo (triadFlow hκ0 hκ1 hκ2 hsign t)
      (triadBandDomain κ a₁ b₁ a₂ b₂ δ) (triadBandDomain κ a₁ b₁ a₂ b₂ δ) := by
  intro z hz
  have h := (triad_first_integrals hκ0 hκ1 hκ2
    (hasDerivAt_triadFlow hκ0 hκ1 hκ2 hsign z)).2.2.2.2 a₁ b₁ a₂ b₂ δ
  rw [triadFlow_zero] at h
  exact h hz t

/-- **Liouville Lebesgue-measure preservation for the three-wave flow** (`prop:triad_basic_2`):
since the real three-wave polynomial vector field has identically zero divergence in
$\mathbb{R}^6$, its global flow `triadFlow` preserves 6-dimensional Lebesgue measure for every
$t \in \mathbb{R}$ across all six non-explosive nonzero octants. -/
theorem triad_measurePreserving {κ : Fin 3 → ℝ}
    (hκ0 : κ 0 ≠ 0) (hκ1 : κ 1 ≠ 0) (hκ2 : κ 2 ≠ 0)
    (hsign : 0 < κ 0 * κ 2 ∨ 0 < κ 1 * κ 2) (t : ℝ) :
    MeasurePreserving (triadFlow hκ0 hκ1 hκ2 hsign t) volume volume := by
  refine ODE.measurePreserving_flow_pi_of_divergence_eq_zero
    (contDiff_triadVecField κ) (triadFlow hκ0 hκ1 hκ2 hsign)
    (hasDerivAt_triadFlow hκ0 hκ1 hκ2 hsign) (fun z ↦ ?_) t
  have hfd : ∀ i : Fin 6,
      fderiv ℝ (polyVecFieldEval (triadPolyField κ)) z (Pi.single i 1) i =
        MvPolynomial.eval z (MvPolynomial.pderiv i (triadPolyField κ i)) := by
    intro i
    have hf : polyVecFieldEval (triadPolyField κ) =
        fun y j ↦ MvPolynomial.eval y (triadPolyField κ j) := rfl
    rw [hf, (TauCeti.hasFDerivAt_eval_family (triadPolyField κ) z).fderiv]
    simp [ContinuousLinearMap.pi_apply, Pi.single_apply]
  simp_rw [hfd]
  exact triad_divergence_zero κ z

end GlobalFlow

section BandVolumeAndSystem

private lemma exists_band_level_values_gt {a₁ b₁ a₂ b₂ δ : ℝ}
    (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂) (hδ : 0 < δ) (hgap : δ < b₁ - a₂) :
    ∃ u v : ℝ, a₁ < u ∧ u < b₁ ∧ a₂ < v ∧ v < b₂ ∧ v < u ∧ δ < |u - v| := by
  let ε : ℝ := min ((b₁ - a₁) / 3) (min ((b₂ - a₂) / 3) ((b₁ - a₂ - δ) / 3))
  have hε_pos : 0 < ε := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hε1 : ε ≤ (b₁ - a₁) / 3 := min_le_left _ _
  have hε2 : ε ≤ (b₂ - a₂) / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have hε3 : ε ≤ (b₁ - a₂ - δ) / 3 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨b₁ - ε, a₂ + ε, by linarith, by linarith, by linarith, by linarith,
    by linarith, lt_of_lt_of_le (by linarith) (le_abs_self _)⟩

private lemma exists_band_level_values_lt {a₁ b₁ a₂ b₂ δ : ℝ}
    (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂) (hδ : 0 < δ) (hgap : δ < b₂ - a₁) :
    ∃ u v : ℝ, a₁ < u ∧ u < b₁ ∧ a₂ < v ∧ v < b₂ ∧ u < v ∧ δ < |u - v| := by
  let ε : ℝ := min ((b₁ - a₁) / 3) (min ((b₂ - a₂) / 3) ((b₂ - a₁ - δ) / 3))
  have hε_pos : 0 < ε := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hε1 : ε ≤ (b₁ - a₁) / 3 := min_le_left _ _
  have hε2 : ε ≤ (b₂ - a₂) / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have hε3 : ε ≤ (b₂ - a₁ - δ) / 3 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨a₁ + ε, b₂ - ε, by linarith, by linarith, by linarith, by linarith,
    by linarith, ?_⟩
  have hneg : δ < -((a₁ + ε) - (b₂ - ε)) := by linarith
  exact lt_of_lt_of_le hneg (neg_le_abs _)

/-- **Positive finite volume of the three-wave spectral band** (`eq:triad_band_2`): for coupling
parameters $\kappa_0, \kappa_1 \ne 0$, $\kappa_2 > 0$ with $\kappa_0 > 0 \lor \kappa_1 > 0$
(covering $(+,+,+)$, $(-,+,+)$, and $(+,-,+)$) and admissible band bounds $0 < a_1 < b_1$,
$0 < a_2 < b_2$, $\delta > 0$ satisfying the sharp octant gap condition, the compact spectral band
$K_\kappa$ has strictly positive finite 6-dimensional Lebesgue measure. -/
theorem triad_band_volume_pos {κ : Fin 3 → ℝ}
    (hκ0 : κ 0 ≠ 0) (hκ1 : κ 1 ≠ 0) (hκ2 : 0 < κ 2) (hκ01 : 0 < κ 0 ∨ 0 < κ 1)
    {a₁ b₁ a₂ b₂ δ : ℝ}
    (ha₁ : 0 < a₁) (hab₁ : a₁ < b₁) (ha₂ : 0 < a₂) (hab₂ : a₂ < b₂) (hδ : 0 < δ)
    (hgap : (0 < κ 0 ∧ 0 < κ 1 → δ < max (b₁ - a₂) (b₂ - a₁)) ∧
      (κ 0 < 0 → δ < b₂ - a₁) ∧ (κ 1 < 0 → δ < b₁ - a₂)) :
    0 < volume (triadBandDomain κ a₁ b₁ a₂ b₂ δ) ∧
      volume (triadBandDomain κ a₁ b₁ a₂ b₂ δ) < ⊤ := by
  refine ⟨?_, (triad_band_isCompact hκ0 hκ1 hκ2 hκ01 a₁ b₁ a₂ b₂ δ).measure_lt_top⟩
  let U : Set (Fin 6 → ℝ) :=
    {z | a₁ < triadIntegral13 κ z ∧ triadIntegral13 κ z < b₁ ∧
      a₂ < triadIntegral23 κ z ∧ triadIntegral23 κ z < b₂ ∧
      δ < |triadIntegral13 κ z - triadIntegral23 κ z|}
  have hc13 : Continuous (triadIntegral13 κ) := by
    have h : triadIntegral13 κ = fun z ↦
        (z 0 ^ 2 + z 1 ^ 2) / κ 0 + (z 4 ^ 2 + z 5 ^ 2) / κ 2 :=
      funext (triadIntegral13_def κ)
    rw [h]
    fun_prop
  have hc23 : Continuous (triadIntegral23 κ) := by
    have h : triadIntegral23 κ = fun z ↦
        (z 2 ^ 2 + z 3 ^ 2) / κ 1 + (z 4 ^ 2 + z 5 ^ 2) / κ 2 :=
      funext (triadIntegral23_def κ)
    rw [h]
    fun_prop
  have hU_open : IsOpen U := by
    have hU_eq : U =
        (triadIntegral13 κ ⁻¹' Ioi a₁) ∩ (triadIntegral13 κ ⁻¹' Iio b₁) ∩
        (triadIntegral23 κ ⁻¹' Ioi a₂) ∩ (triadIntegral23 κ ⁻¹' Iio b₂) ∩
        ((fun z ↦ |triadIntegral13 κ z - triadIntegral23 κ z|) ⁻¹' Ioi δ) := by
      ext z
      simp [U, and_assoc]
    rw [hU_eq]
    exact ((((isOpen_Ioi.preimage hc13).inter (isOpen_Iio.preimage hc13)).inter
      (isOpen_Ioi.preimage hc23)).inter (isOpen_Iio.preimage hc23)).inter
      (isOpen_Ioi.preimage (hc13.sub hc23).abs)
  have hU_sub : U ⊆ triadBandDomain κ a₁ b₁ a₂ b₂ δ := by
    intro z hz
    rw [mem_triadBandDomain_iff]
    exact ⟨hz.1.le, hz.2.1.le, hz.2.2.1.le, hz.2.2.2.1.le, hz.2.2.2.2.le⟩
  have hU_nonempty : U.Nonempty := by
    by_cases h0 : 0 < κ 0
    · by_cases h1 : 0 < κ 1
      · have hmax := hgap.1 ⟨h0, h1⟩
        obtain ⟨u, v, hau, hub, hav, hvb, hdiff⟩ :
            ∃ u v : ℝ, a₁ < u ∧ u < b₁ ∧ a₂ < v ∧ v < b₂ ∧ δ < |u - v| := by
          rcases lt_max_iff.mp hmax with hgt | hlt
          · obtain ⟨u, v, h1', h2', h3', h4', _, h6'⟩ :=
              exists_band_level_values_gt hab₁ hab₂ hδ hgt
            exact ⟨u, v, h1', h2', h3', h4', h6'⟩
          · obtain ⟨u, v, h1', h2', h3', h4', _, h6'⟩ :=
              exists_band_level_values_lt hab₁ hab₂ hδ hlt
            exact ⟨u, v, h1', h2', h3', h4', h6'⟩
        have hu_pos : 0 < u := ha₁.trans hau
        have hv_pos : 0 < v := ha₂.trans hav
        let z₀ : Fin 6 → ℝ := ![Real.sqrt (κ 0 * u), 0, Real.sqrt (κ 1 * v), 0, 0, 0]
        refine ⟨z₀, ?_⟩
        have hz0_13 : triadIntegral13 κ z₀ = u := by
          rw [triadIntegral13_def]
          simp only [z₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_div]
          rw [Real.sq_sqrt (mul_nonneg h0.le hu_pos.le), mul_div_cancel_left₀ u h0.ne']
        have hz0_23 : triadIntegral23 κ z₀ = v := by
          rw [triadIntegral23_def]
          simp only [z₀, Matrix.cons_val, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow, add_zero, zero_div]
          rw [Real.sq_sqrt (mul_nonneg h1.le hv_pos.le), mul_div_cancel_left₀ v h1.ne']
        simp only [U, mem_ofPred_eq, hz0_13, hz0_23]
        exact ⟨hau, hub, hav, hvb, hdiff⟩
      · have h1neg : κ 1 < 0 := lt_of_le_of_ne (not_lt.mp h1) hκ1
        obtain ⟨u, v, hau, hub, hav, hvb, hvu, hdiff⟩ :=
          exists_band_level_values_gt hab₁ hab₂ hδ (hgap.2.2 h1neg)
        let w : ℝ := (u + v) / 2
        have hw_pos : 0 < w := by
          have hv_pos : 0 < v := ha₂.trans hav
          change 0 < (u + v) / 2
          linarith
        let z₀ : Fin 6 → ℝ :=
          ![Real.sqrt (κ 0 * (u - w)), 0, Real.sqrt ((-κ 1) * (w - v)), 0,
            Real.sqrt (κ 2 * w), 0]
        refine ⟨z₀, ?_⟩
        have hz0_13 : triadIntegral13 κ z₀ = u := by
          rw [triadIntegral13_def]
          simp only [z₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
            ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
          rw [Real.sq_sqrt (mul_nonneg h0.le (by dsimp [w]; linarith)),
            Real.sq_sqrt (mul_nonneg hκ2.le hw_pos.le),
            mul_div_cancel_left₀ _ h0.ne', mul_div_cancel_left₀ _ hκ2.ne']
          ring
        have hz0_23 : triadIntegral23 κ z₀ = v := by
          rw [triadIntegral23_def]
          simp only [z₀, Matrix.cons_val, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow, add_zero]
          rw [Real.sq_sqrt (mul_nonneg (neg_pos.mpr h1neg).le (by dsimp [w]; linarith)),
            Real.sq_sqrt (mul_nonneg hκ2.le hw_pos.le),
            mul_div_cancel_left₀ _ hκ2.ne']
          field_simp [hκ1]
          ring
        simp only [U, mem_ofPred_eq, hz0_13, hz0_23]
        exact ⟨hau, hub, hav, hvb, hdiff⟩
    · have h0neg : κ 0 < 0 := lt_of_le_of_ne (not_lt.mp h0) hκ0
      have h1pos : 0 < κ 1 := hκ01.resolve_left h0
      obtain ⟨u, v, hau, hub, hav, hvb, huv, hdiff⟩ :=
        exists_band_level_values_lt hab₁ hab₂ hδ (hgap.2.1 h0neg)
      let w : ℝ := (u + v) / 2
      have hw_pos : 0 < w := by
        have hu_pos : 0 < u := ha₁.trans hau
        change 0 < (u + v) / 2
        linarith
      let z₀ : Fin 6 → ℝ :=
        ![Real.sqrt ((-κ 0) * (w - u)), 0, Real.sqrt (κ 1 * (v - w)), 0,
          Real.sqrt (κ 2 * w), 0]
      refine ⟨z₀, ?_⟩
      have hz0_13 : triadIntegral13 κ z₀ = u := by
        rw [triadIntegral13_def]
        simp only [z₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
        rw [Real.sq_sqrt (mul_nonneg (neg_pos.mpr h0neg).le (by dsimp [w]; linarith)),
          Real.sq_sqrt (mul_nonneg hκ2.le hw_pos.le),
          mul_div_cancel_left₀ _ hκ2.ne']
        field_simp [hκ0]
        ring
      have hz0_23 : triadIntegral23 κ z₀ = v := by
        rw [triadIntegral23_def]
        simp only [z₀, Matrix.cons_val, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, add_zero]
        rw [Real.sq_sqrt (mul_nonneg h1pos.le (by dsimp [w]; linarith)),
          Real.sq_sqrt (mul_nonneg hκ2.le hw_pos.le),
          mul_div_cancel_left₀ _ h1pos.ne', mul_div_cancel_left₀ _ hκ2.ne']
        ring
      simp only [U, mem_ofPred_eq, hz0_13, hz0_23]
      exact ⟨hau, hub, hav, hvb, hdiff⟩
  exact lt_of_lt_of_le (hU_open.measure_pos volume hU_nonempty) (measure_mono hU_sub)

private lemma triad_sign_of_kappa2_pos {κ : Fin 3 → ℝ} (hκ2 : 0 < κ 2)
    (hκ01 : 0 < κ 0 ∨ 0 < κ 1) : 0 < κ 0 * κ 2 ∨ 0 < κ 1 * κ 2 := by
  rcases hκ01 with h0 | h1
  · exact Or.inl (mul_pos h0 hκ2)
  · exact Or.inr (mul_pos h1 hκ2)

/-- **Conservative polynomial ODE system instance for the three-wave model** (`ass:main_2`,
`prop:triad_basic_2`, `eq:triad_band_2`): equips the compact invariant band $K_\kappa \subset
\mathbb{R}^6$ with the global three-wave flow `triadFlow` and normalized Lebesgue probability
measure $\mu_\kappa = (\mathrm{vol}(K_\kappa))^{-1}\,\mathrm{vol}|_{K_\kappa}$ whenever
$\kappa_0, \kappa_1 \ne 0$, $\kappa_2 > 0$, $\kappa_0 > 0 \lor \kappa_1 > 0$,
$\mathrm{vol}(K_\kappa) > 0$, and $K_\kappa$ contains a non-degenerate point. -/
noncomputable def triadConservativeSystem {κ : Fin 3 → ℝ}
    (hκ0 : κ 0 ≠ 0) (hκ1 : κ 1 ≠ 0) (hκ2 : 0 < κ 2) (hκ01 : 0 < κ 0 ∨ 0 < κ 1)
    {a₁ b₁ a₂ b₂ δ : ℝ}
    (hvol_pos : 0 < volume (triadBandDomain κ a₁ b₁ a₂ b₂ δ))
    (hnondeg : ∃ zstar ∈ triadBandDomain κ a₁ b₁ a₂ b₂ δ,
      observabilityDet (triadPolyField κ) zstar ≠ 0) :
    ConservativePolyODESystem 6 :=
  let hsign : 0 < κ 0 * κ 2 ∨ 0 < κ 1 * κ 2 := triad_sign_of_kappa2_pos hκ2 hκ01
  let K := triadBandDomain κ a₁ b₁ a₂ b₂ δ
  have hK_compact : IsCompact K := triad_band_isCompact hκ0 hκ1 hκ2 hκ01 a₁ b₁ a₂ b₂ δ
  have hK_meas : MeasurableSet K := hK_compact.measurableSet
  have hvol_ne_zero : volume K ≠ 0 := hvol_pos.ne'
  have hvol_ne_top : volume K ≠ ⊤ := hK_compact.measure_lt_top.ne
  have hvol_toReal_pos : 0 < (volume K).toReal := ENNReal.toReal_pos hvol_ne_zero hvol_ne_top
  { polyField := triadPolyField κ
    domain := K
    flow := triadFlow hκ0 hκ1 hκ2.ne' hsign
    measure := (volume K)⁻¹ • volume.restrict K
    density := fun _ ↦ (volume K).toReal⁻¹
    densityLower := (volume K).toReal⁻¹
    densityUpper := (volume K).toReal⁻¹
    isCompact_domain := hK_compact
    flow_zero := triadFlow_zero hκ0 hκ1 hκ2.ne' hsign
    flow_add := triadFlow_add hκ0 hκ1 hκ2.ne' hsign
    continuous_flow := continuous_triadFlow hκ0 hκ1 hκ2.ne' hsign
    hasDerivAt_flow := fun z _ t ↦ hasDerivAt_triadFlow hκ0 hκ1 hκ2.ne' hsign z t
    mapsTo_flow := mapsTo_triadFlow_band hκ0 hκ1 hκ2.ne' hsign a₁ b₁ a₂ b₂ δ
    isProbabilityMeasure := ⟨by
      simp only [smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
      exact ENNReal.inv_mul_cancel hvol_ne_zero hvol_ne_top⟩
    measure_compl_domain := by
      simp [Measure.restrict_apply hK_meas.compl]
    measurePreserving_flow := fun t ↦ by
      have hmp : MeasurePreserving (triadFlow hκ0 hκ1 hκ2.ne' hsign t)
          (volume.restrict K) (volume.restrict K) :=
        ODE.measurePreserving_flow_restrict_of_invariant hK_meas
          (mapsTo_triadFlow_band hκ0 hκ1 hκ2.ne' hsign a₁ b₁ a₂ b₂ δ)
          (triad_measurePreserving hκ0 hκ1 hκ2.ne' hsign) t
      exact hmp.smul_measure (volume K)⁻¹
    densityLower_pos := inv_pos.mpr hvol_toReal_pos
    densityLower_le_upper := le_rfl
    measurable_density := measurable_const
    density_bounds := fun _ _ ↦ ⟨le_rfl, le_rfl⟩
    measure_eq_withDensity := by
      ext s hs
      rw [smul_apply, withDensity_apply _ hs, setLIntegral_const, smul_eq_mul,
        ENNReal.ofReal_inv_of_pos hvol_toReal_pos, ENNReal.ofReal_toReal hvol_ne_top]
    exists_nondegenerate := hnondeg }

@[simp]
lemma triadConservativeSystem_polyField {κ : Fin 3 → ℝ}
    (hκ0 : κ 0 ≠ 0) (hκ1 : κ 1 ≠ 0) (hκ2 : 0 < κ 2) (hκ01 : 0 < κ 0 ∨ 0 < κ 1)
    {a₁ b₁ a₂ b₂ δ : ℝ}
    (hvol_pos : 0 < volume (triadBandDomain κ a₁ b₁ a₂ b₂ δ))
    (hnondeg : ∃ zstar ∈ triadBandDomain κ a₁ b₁ a₂ b₂ δ,
      observabilityDet (triadPolyField κ) zstar ≠ 0) :
    (triadConservativeSystem hκ0 hκ1 hκ2 hκ01 hvol_pos hnondeg).polyField =
      triadPolyField κ := by
  rfl

@[simp]
lemma triadConservativeSystem_domain {κ : Fin 3 → ℝ}
    (hκ0 : κ 0 ≠ 0) (hκ1 : κ 1 ≠ 0) (hκ2 : 0 < κ 2) (hκ01 : 0 < κ 0 ∨ 0 < κ 1)
    {a₁ b₁ a₂ b₂ δ : ℝ}
    (hvol_pos : 0 < volume (triadBandDomain κ a₁ b₁ a₂ b₂ δ))
    (hnondeg : ∃ zstar ∈ triadBandDomain κ a₁ b₁ a₂ b₂ δ,
      observabilityDet (triadPolyField κ) zstar ≠ 0) :
    (triadConservativeSystem hκ0 hκ1 hκ2 hκ01 hvol_pos hnondeg).domain =
      triadBandDomain κ a₁ b₁ a₂ b₂ δ := by
  rfl

@[simp]
lemma triadConservativeSystem_flow {κ : Fin 3 → ℝ}
    (hκ0 : κ 0 ≠ 0) (hκ1 : κ 1 ≠ 0) (hκ2 : 0 < κ 2) (hκ01 : 0 < κ 0 ∨ 0 < κ 1)
    {a₁ b₁ a₂ b₂ δ : ℝ}
    (hvol_pos : 0 < volume (triadBandDomain κ a₁ b₁ a₂ b₂ δ))
    (hnondeg : ∃ zstar ∈ triadBandDomain κ a₁ b₁ a₂ b₂ δ,
      observabilityDet (triadPolyField κ) zstar ≠ 0) :
    (triadConservativeSystem hκ0 hκ1 hκ2 hκ01 hvol_pos hnondeg).flow =
      triadFlow hκ0 hκ1 hκ2.ne'
        (hκ01.elim (fun h0 ↦ Or.inl (mul_pos h0 hκ2)) (fun h1 ↦ Or.inr (mul_pos h1 hκ2))) := by
  rfl

@[simp]
lemma triadConservativeSystem_measure {κ : Fin 3 → ℝ}
    (hκ0 : κ 0 ≠ 0) (hκ1 : κ 1 ≠ 0) (hκ2 : 0 < κ 2) (hκ01 : 0 < κ 0 ∨ 0 < κ 1)
    {a₁ b₁ a₂ b₂ δ : ℝ}
    (hvol_pos : 0 < volume (triadBandDomain κ a₁ b₁ a₂ b₂ δ))
    (hnondeg : ∃ zstar ∈ triadBandDomain κ a₁ b₁ a₂ b₂ δ,
      observabilityDet (triadPolyField κ) zstar ≠ 0) :
    (triadConservativeSystem hκ0 hκ1 hκ2 hκ01 hvol_pos hnondeg).measure =
      (volume (triadBandDomain κ a₁ b₁ a₂ b₂ δ))⁻¹ •
        volume.restrict (triadBandDomain κ a₁ b₁ a₂ b₂ δ) := by
  rfl

@[simp]
lemma triadConservativeSystem_density_apply {κ : Fin 3 → ℝ}
    (hκ0 : κ 0 ≠ 0) (hκ1 : κ 1 ≠ 0) (hκ2 : 0 < κ 2) (hκ01 : 0 < κ 0 ∨ 0 < κ 1)
    {a₁ b₁ a₂ b₂ δ : ℝ}
    (hvol_pos : 0 < volume (triadBandDomain κ a₁ b₁ a₂ b₂ δ))
    (hnondeg : ∃ zstar ∈ triadBandDomain κ a₁ b₁ a₂ b₂ δ,
      observabilityDet (triadPolyField κ) zstar ≠ 0) (z : Fin 6 → ℝ) :
    (triadConservativeSystem hκ0 hκ1 hκ2 hκ01 hvol_pos hnondeg).density z =
      (volume (triadBandDomain κ a₁ b₁ a₂ b₂ δ)).toReal⁻¹ := by
  rfl

private lemma triadTestParam_pos :
    0 < triadTestParam 0 ∧ 0 < triadTestParam 1 ∧ 0 < triadTestParam 2 := by
  rw [triadTestParam_def]
  norm_num

private lemma triadTestPoint_mem_testBand :
    triadTestPoint ∈ triadBandDomain triadTestParam 100 300 200 300 10 := by
  rw [mem_triadBandDomain_iff, triadIntegral13_def, triadIntegral23_def,
    triadTestPoint_def, triadTestParam_def]
  norm_num

/-- **Concrete non-degenerate 6D conservative system witness** (`eq:triad_test_point_2`–
`eq:triad_delta_value_2`): instantiates `ConservativePolyODESystem 6` on the resonant three-wave
system at $\kappa^0 = (1/3, 1/3, 1/3)$ and the spectral band
$K_{\kappa^0}(100, 300, 200, 300, 10)$, containing the non-degenerate test point
$z_* = (1, 2, 3, 4, 5, 6)$ where $I_{13}^{\kappa^0}(z_*) = 198$ and
$I_{23}^{\kappa^0}(z_*) = 258$. -/
noncomputable def triadTestConservativeSystem : ConservativePolyODESystem 6 :=
  triadConservativeSystem
    triadTestParam_pos.1.ne' triadTestParam_pos.2.1.ne' triadTestParam_pos.2.2
    (Or.inl triadTestParam_pos.1)
    (triad_band_volume_pos
      triadTestParam_pos.1.ne' triadTestParam_pos.2.1.ne' triadTestParam_pos.2.2
      (Or.inl triadTestParam_pos.1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ⟨fun _ ↦ by norm_num, fun h ↦ by linarith [triadTestParam_pos.1],
        fun h ↦ by linarith [triadTestParam_pos.2.1]⟩).1
    ⟨triadTestPoint, triadTestPoint_mem_testBand, triad_test_point_nondegenerate⟩

@[simp]
lemma triadTestConservativeSystem_polyField :
    triadTestConservativeSystem.polyField = triadPolyField triadTestParam := by
  rfl

@[simp]
lemma triadTestConservativeSystem_domain :
    triadTestConservativeSystem.domain =
      triadBandDomain triadTestParam 100 300 200 300 10 := by
  rfl

end BandVolumeAndSystem

section ParametricNondegeneracy

private noncomputable def triadParamBasis : Fin 6 → Fin 3 → MvPolynomial (Fin 6) ℝ :=
  ![![MvPolynomial.X 2 * MvPolynomial.X 5 - MvPolynomial.X 3 * MvPolynomial.X 4, 0, 0],
    ![-(MvPolynomial.X 2 * MvPolynomial.X 4 + MvPolynomial.X 3 * MvPolynomial.X 5), 0, 0],
    ![0, MvPolynomial.X 0 * MvPolynomial.X 5 - MvPolynomial.X 1 * MvPolynomial.X 4, 0],
    ![0, -(MvPolynomial.X 0 * MvPolynomial.X 4 + MvPolynomial.X 1 * MvPolynomial.X 5), 0],
    ![0, 0, MvPolynomial.X 0 * MvPolynomial.X 3 + MvPolynomial.X 1 * MvPolynomial.X 2],
    ![0, 0, -(MvPolynomial.X 0 * MvPolynomial.X 2 - MvPolynomial.X 1 * MvPolynomial.X 3)]]

private lemma triadPolyField_eq_paramPolyField (κ : Fin 3 → ℝ) :
    triadPolyField κ = paramPolyField triadParamBasis κ := by
  ext i
  induction i using fin6_cases <;>
    simp [paramPolyField_apply, triadParamBasis, Fin.sum_univ_three] <;>
    ring

/-- **Generic parametric nondegeneracy for the three-wave model** (`sec:triad_application_2`): for
every parameter domain $D \subseteq \mathbb{R}^3$ containing the test parameter
$\kappa^0 = (1/3, 1/3, 1/3)$, the degenerate parameter locus
$\{\kappa \in D : Q(z_*, \kappa) = 0\}$ at $z_* = (1, 2, 3, 4, 5, 6)$ has 3-dimensional Lebesgue
measure zero. -/
theorem triad_param_nondegeneracy (D : Set (Fin 3 → ℝ)) (hD : triadTestParam ∈ D) :
    volume {κ ∈ D | observabilityDet (triadPolyField κ) triadTestPoint = 0} = 0 := by
  simp_rw [triadPolyField_eq_paramPolyField]
  refine param_nondegeneracy triadParamBasis triadTestPoint D ⟨triadTestParam, hD, ?_⟩
  rw [← triadPolyField_eq_paramPolyField]
  exact triad_test_point_nondegenerate

end ParametricNondegeneracy

end Papers.arxiv_2607_00091
