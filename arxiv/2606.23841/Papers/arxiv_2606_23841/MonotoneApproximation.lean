module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Esteban Leiva, Andrés L. Medaglia, and
Luis F. Zuluaga, "Computational Framework for Bézier Distributions", arXiv:2606.23841 (v1),
https://arxiv.org/abs/2606.23841v1. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Algebra.Polynomial.ConstructiveApproximationCarleman.BernsteinOperator
public import Papers.arxiv_2606_23841.BezierConvolution

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Asymptotically Lossless Monotone Restriction for Bézier Distributions

Formalization of minimum-error empirical distribution fitting, the monotone control-point
restriction, and its quantitative $O(1/n)$ uniform and empirical MSE approximation guarantees from
Sections 3 and 3.1 (and Appendix B) of Leiva, Medaglia, and Zuluaga (`arXiv:2606.23841v1`):

1. **Bernstein control-point sampling and moments**: resampling at $i / n$
   (`bernsteinSampleCoords`), polynomial identification with `Polynomial.bernsteinOperator`, and the
   zero-, first-, and second-order central Bernstein moment identities on $\mathbb{R}$.
2. **Supremum norms, minimum derivatives, and curvature constants**: interval supremum norm
   `supNormIcc`, minimum derivative `infDerivIcc`, curvature bound `bezierCurvatureBound`, and PDF
   Lipschitz ratio `bezierPdfLipschitzRatio` on `[0, 1]`.
3. **Uniform $O(1/n)$ monotone approximation**: membership of resampled control points in
   `bezierMonotoneSet n a b` (`bernsteinSampleCoords_mem_bezierMonotoneSet`) and `bezierValidSet`,
   pointwise quadratic error bound, and uniform $\kappa / (8 n)$ supremum bound
   (`bernsteinSampleCoords_mem_and_sSup_norm_sub_le`).
4. **Empirical MSE fitting and MSE gap bound**: feasible sets `bezierMseFeasibleSet` and
   `bezierRestrictedMseFeasibleSet`, inner inclusion, unique inverse parameter characterization via
   `bezierParamInv`, and $(1 + \rho) \kappa / (4 n)$ empirical MSE gap bounds
   (`abs_bezierMseObj_sub_le`, `abs_bezierMseObj_sub_le_bezierParamInv`,
   `sInf_bezierRestrictedMseFeasibleSet_le_bezierMseObj_add`).

## Main declarations

- **Bernstein sampling and moments**: `bernsteinSampleCoords`, `bernsteinSampleCoords_def`,
  `bernsteinSampleCoords_apply`, `bernsteinSampleCoords_zero`, `bernsteinSampleCoords_last`,
  `bezierPoly_bernsteinSampleCoords`, `bezierCoord_bernsteinSampleCoords`,
  `sum_eval_bernsteinPolynomial`, `sum_sub_mul_eval_bernsteinPolynomial`,
  `sum_sq_sub_mul_eval_bernsteinPolynomial`.
- **Analytic constants on `[0, 1]`**: `supNormIcc`, `supNormIcc_def`, `supNormIcc_nonneg`,
  `abs_le_supNormIcc`, `supNormIcc_le_iff`, `exists_mem_Icc_abs_eq_supNormIcc`, `infDerivIcc`,
  `infDerivIcc_def`, `infDerivIcc_le_deriv`, `le_infDerivIcc_iff`,
  `exists_mem_Icc_deriv_eq_infDerivIcc`, `iteratedDeriv_two_bezierCoord`,
  `continuous_iteratedDeriv_two_bezierCoord`, `bezierCurvatureBound`, `bezierCurvatureBound_def`,
  `bezierCurvatureBound_nonneg`, `bezierPdfLipschitzRatio`, `bezierPdfLipschitzRatio_def`,
  `bezierPdfLipschitzRatio_nonneg`.
- **Uniform monotone approximation**: `bernsteinSampleCoords_mem_bezierMonotoneSet`,
  `bernsteinSampleCoords_mem_bezierValidSet`, `abs_bezierCoord_bernsteinSampleCoords_sub_le`,
  `norm_bezierCurve_bernsteinSampleCoords_sub_le_quadratic`,
  `norm_bezierCurve_bernsteinSampleCoords_sub_le`,
  `sSup_norm_bezierCurve_bernsteinSampleCoords_sub_le`,
  `bernsteinSampleCoords_mem_and_sSup_norm_sub_le`.
- **Empirical MSE fitting and gap bounds**: `bezierMseFeasibleSet`, `bezierMseFeasibleSet_def`,
  `mem_bezierMseFeasibleSet_iff`, `bezierRestrictedMseFeasibleSet`,
  `bezierRestrictedMseFeasibleSet_def`, `mem_bezierRestrictedMseFeasibleSet_iff`,
  `bezierRestrictedMseFeasibleSet_subset_bezierMseFeasibleSet`,
  `mem_Icc_and_eq_bezierParamInv_of_mem_bezierMseFeasibleSet`,
  `bezierParamInv_mem_bezierMseFeasibleSet`, `bezierParamInv_mem_bezierRestrictedMseFeasibleSet`,
  `abs_bezierMseObj_sub_le`, `abs_bezierMseObj_sub_le_bezierParamInv`,
  `sInf_bezierRestrictedMseFeasibleSet_le_bezierMseObj_add`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2606.23841v1`, Section 3.1):
- Section 3 (`main.tex:210-233`, Eqs. (4a)–(4d)): `bezierMseFeasibleSet`,
  `mem_Icc_and_eq_bezierParamInv_of_mem_bezierMseFeasibleSet`,
  `bezierParamInv_mem_bezierMseFeasibleSet`.
- Section 3.1 (`main.tex:234-334`, Eqs. (9a)–(9d)): `bezierRestrictedMseFeasibleSet`,
  `bezierRestrictedMseFeasibleSet_subset_bezierMseFeasibleSet`,
  `bezierParamInv_mem_bezierRestrictedMseFeasibleSet`.
- Eq. (6) (`main.tex:270-276`): `bernsteinSampleCoords`, `bezierPoly_bernsteinSampleCoords`,
  `bezierCoord_bernsteinSampleCoords`.
- Theorem 1 (`main.tex:267-285`, Eq. (7) and Eq. (18) at `main.tex:986-988`):
  `sum_eval_bernsteinPolynomial`, `sum_sub_mul_eval_bernsteinPolynomial`,
  `sum_sq_sub_mul_eval_bernsteinPolynomial`, `bezierCurvatureBound`,
  `bernsteinSampleCoords_mem_bezierMonotoneSet`,
  `norm_bezierCurve_bernsteinSampleCoords_sub_le_quadratic`,
  `bernsteinSampleCoords_mem_and_sSup_norm_sub_le`.
- Corollary 1 (`main.tex:292-307`, Eq. (8)): `infDerivIcc`, `bezierPdfLipschitzRatio`,
  `abs_bezierMseObj_sub_le`, `abs_bezierMseObj_sub_le_bezierParamInv`,
  `sInf_bezierRestrictedMseFeasibleSet_le_bezierMseObj_add`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_23841

open Polynomial ProbabilityTheory Set
open scoped Topology

/-! ### Section 1: Bernstein control-point sampling and exact moment identities -/

section BernsteinSamplingAndMoments

/-- Resampled degree-$n$ control coordinates $x_i = P_x(i / n; \tilde{n}, \tilde{\mathbf{x}})$ for
$i \in \mathrm{Fin}(n + 1)$, embedded in `EuclideanSpace ℝ (Fin (n + 1))`. -/
@[expose]
noncomputable def bernsteinSampleCoords (nTilde n : ℕ) (xTilde : Fin (nTilde + 1) → ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (fun i : Fin (n + 1) ↦ bezierCoord nTilde xTilde ((i : ℝ) / (n : ℝ)))

/-- Definitional unfolding of `bernsteinSampleCoords`. -/
theorem bernsteinSampleCoords_def (nTilde n : ℕ) (xTilde : Fin (nTilde + 1) → ℝ) :
    bernsteinSampleCoords nTilde n xTilde =
      WithLp.toLp 2 (fun i : Fin (n + 1) ↦ bezierCoord nTilde xTilde ((i : ℝ) / (n : ℝ))) :=
  rfl

/-- Coordinate evaluation of `bernsteinSampleCoords`. -/
@[simp, grind =]
theorem bernsteinSampleCoords_apply (nTilde n : ℕ) (xTilde : Fin (nTilde + 1) → ℝ)
    (i : Fin (n + 1)) :
    bernsteinSampleCoords nTilde n xTilde i = bezierCoord nTilde xTilde ((i : ℝ) / (n : ℝ)) :=
  rfl

/-- Left-endpoint preservation of `bernsteinSampleCoords`: at index $0$, the sampled coordinate
equals $\tilde{x}_0$. -/
theorem bernsteinSampleCoords_zero (nTilde n : ℕ) (xTilde : Fin (nTilde + 1) → ℝ) :
    bernsteinSampleCoords nTilde n xTilde 0 = xTilde 0 := by
  simp [bernsteinSampleCoords_apply]

/-- Right-endpoint preservation of `bernsteinSampleCoords`: for $n \ge 1$, at index `Fin.last n`,
the sampled coordinate equals $\tilde{x}_{\tilde{n}}$. -/
theorem bernsteinSampleCoords_last {nTilde n : ℕ} (hn : 1 ≤ n) (xTilde : Fin (nTilde + 1) → ℝ) :
    bernsteinSampleCoords nTilde n xTilde (Fin.last n) = xTilde (Fin.last nTilde) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [bernsteinSampleCoords_apply, div_self hn0]

/-- The Bézier polynomial generated by `bernsteinSampleCoords nTilde n xTilde` equals the algebraic
Bernstein operator `Polynomial.bernsteinOperator n` applied to `bezierCoord nTilde xTilde`. -/
theorem bezierPoly_bernsteinSampleCoords (nTilde n : ℕ) (xTilde : Fin (nTilde + 1) → ℝ) :
    bezierPoly n (bernsteinSampleCoords nTilde n xTilde) =
      PaperLib.Polynomial.bernsteinOperator n (bezierCoord nTilde xTilde) := by
  rw [bezierPoly_def, PaperLib.Polynomial.bernsteinOperator_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [bernsteinSampleCoords_apply]

/-- Evaluating `bezierCoord n (bernsteinSampleCoords nTilde n xTilde)` at $t \in \mathbb{R}$
coincides with `(PaperLib.Polynomial.bernsteinOperator n (bezierCoord nTilde xTilde)).eval t`. -/
theorem bezierCoord_bernsteinSampleCoords (nTilde n : ℕ) (xTilde : Fin (nTilde + 1) → ℝ)
    (t : ℝ) :
    bezierCoord n (bernsteinSampleCoords nTilde n xTilde) t =
      (PaperLib.Polynomial.bernsteinOperator n (bezierCoord nTilde xTilde)).eval t := by
  rw [bezierCoord_def, bezierPoly_bernsteinSampleCoords]

/-- Zero-order Bernstein partition-of-unity identity
$\sum_{i=0}^{n} B_{n, i}(t) = 1$ for all $t \in \mathbb{R}$. -/
theorem sum_eval_bernsteinPolynomial (n : ℕ) (t : ℝ) :
    ∑ i : Fin (n + 1), (bernsteinPolynomial ℝ n i).eval t = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ (bernsteinPolynomial ℝ n i).eval t),
    ← eval_finsetSum, bernsteinPolynomial.sum, eval_one]

/-- First-order central Bernstein moment identity
$\sum_{i=0}^{n} \bigl(\frac{i}{n} - t\bigr) B_{n, i}(t) = 0$ for all $n \ge 1$ and
$t \in \mathbb{R}$. -/
theorem sum_sub_mul_eval_bernsteinPolynomial {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    ∑ i : Fin (n + 1), (((i : ℝ) / (n : ℝ)) - t) * (bernsteinPolynomial ℝ n i).eval t = 0 := by
  have hid : (PaperLib.Polynomial.bernsteinOperator n id).eval t = t := by
    rw [PaperLib.Polynomial.bernsteinOperator_id (by omega : n ≠ 0), eval_X]
  rw [PaperLib.Polynomial.eval_bernsteinOperator] at hid
  have hsum : ∑ i : Fin (n + 1), (((i : ℝ) / (n : ℝ)) - t) * (bernsteinPolynomial ℝ n i).eval t =
      (∑ i : Fin (n + 1), id ((i : ℝ) / (n : ℝ)) * (bernsteinPolynomial ℝ n i).eval t) -
        t * ∑ i : Fin (n + 1), (bernsteinPolynomial ℝ n i).eval t := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, id_eq, ← Finset.mul_sum]
  rw [hsum, hid, sum_eval_bernsteinPolynomial, mul_one, sub_self]

/-- Second-order central Bernstein moment identity
$\sum_{i=0}^{n} \bigl(\frac{i}{n} - t\bigr)^2 B_{n, i}(t) = \frac{t (1 - t)}{n}$ for all
$n \ge 1$ and $t \in \mathbb{R}$. -/
theorem sum_sq_sub_mul_eval_bernsteinPolynomial {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    ∑ i : Fin (n + 1), (((i : ℝ) / (n : ℝ)) - t) ^ 2 * (bernsteinPolynomial ℝ n i).eval t =
      t * (1 - t) / (n : ℝ) := by
  have hn0 : n ≠ 0 := by omega
  have hid : ∑ i : Fin (n + 1), ((i : ℝ) / (n : ℝ)) * (bernsteinPolynomial ℝ n i).eval t = t := by
    have h := congrArg (eval t) (PaperLib.Polynomial.bernsteinOperator_id hn0)
    simpa [PaperLib.Polynomial.eval_bernsteinOperator] using h
  have hsq : ∑ i : Fin (n + 1), ((i : ℝ) / (n : ℝ)) ^ 2 * (bernsteinPolynomial ℝ n i).eval t =
      t ^ 2 + (1 / (n : ℝ)) * t * (1 - t) := by
    have h := congrArg (eval t) (PaperLib.Polynomial.bernsteinOperator_sq hn0)
    simpa [PaperLib.Polynomial.eval_bernsteinOperator] using h
  have hexpand :
      ∑ i : Fin (n + 1), (((i : ℝ) / (n : ℝ)) - t) ^ 2 * (bernsteinPolynomial ℝ n i).eval t =
        (∑ i : Fin (n + 1), ((i : ℝ) / (n : ℝ)) ^ 2 * (bernsteinPolynomial ℝ n i).eval t) -
          2 * t * (∑ i : Fin (n + 1), ((i : ℝ) / (n : ℝ)) * (bernsteinPolynomial ℝ n i).eval t) +
          t ^ 2 * (∑ i : Fin (n + 1), (bernsteinPolynomial ℝ n i).eval t) := by
    simp_rw [show ∀ i : Fin (n + 1),
        (((i : ℝ) / (n : ℝ)) - t) ^ 2 * (bernsteinPolynomial ℝ n i).eval t =
          ((i : ℝ) / (n : ℝ)) ^ 2 * (bernsteinPolynomial ℝ n i).eval t -
            2 * t * (((i : ℝ) / (n : ℝ)) * (bernsteinPolynomial ℝ n i).eval t) +
            t ^ 2 * (bernsteinPolynomial ℝ n i).eval t from fun i ↦ by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hexpand, hsq, hid, sum_eval_bernsteinPolynomial]
  ring

end BernsteinSamplingAndMoments

/-! ### Section 2: Supremum norms, minimum derivatives, and curvature constants on `[0, 1]` -/

section IntervalNormsAndConstants

private lemma nonempty_image_Icc (g : ℝ → ℝ) : (g '' Set.Icc (0 : ℝ) 1).Nonempty :=
  ⟨g 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩

private lemma bddAbove_image_Icc {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) :
    BddAbove (g '' Set.Icc (0 : ℝ) 1) :=
  (isCompact_Icc.image_of_continuousOn hg).bddAbove

private lemma bddBelow_image_Icc {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) :
    BddBelow (g '' Set.Icc (0 : ℝ) 1) :=
  (isCompact_Icc.image_of_continuousOn hg).bddBelow

/-- Supremum norm $\|g\|_\infty = \sup_{t \in [0, 1]} |g(t)|$ on the unit interval `[0, 1]`. -/
@[expose]
noncomputable def supNormIcc (g : ℝ → ℝ) : ℝ :=
  sSup ((fun t ↦ |g t|) '' Set.Icc (0 : ℝ) 1)

/-- Definitional unfolding of `supNormIcc`. -/
theorem supNormIcc_def (g : ℝ → ℝ) :
    supNormIcc g = sSup ((fun t ↦ |g t|) '' Set.Icc (0 : ℝ) 1) := rfl

/-- Pointwise bound $|g(t)| \le \mathrm{supNormIcc}(g)$ for $t \in [0, 1]$ when $g$ is
continuous on `[0, 1]`. -/
theorem abs_le_supNormIcc {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |g t| ≤ supNormIcc g :=
  le_csSup (bddAbove_image_Icc hg.abs) ⟨t, ht, rfl⟩

/-- Non-negativity of `supNormIcc g` for functions continuous on `[0, 1]`. -/
theorem supNormIcc_nonneg {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) :
    0 ≤ supNormIcc g :=
  (abs_nonneg (g 0)).trans (abs_le_supNormIcc hg ⟨le_rfl, zero_le_one⟩)

/-- Upper-bound characterization of `supNormIcc g` on `[0, 1]` for functions continuous on
`[0, 1]`. -/
theorem supNormIcc_le_iff {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) {C : ℝ} :
    supNormIcc g ≤ C ↔ ∀ t ∈ Set.Icc (0 : ℝ) 1, |g t| ≤ C := by
  refine ⟨fun h t ht ↦ (abs_le_supNormIcc hg ht).trans h, fun h ↦ ?_⟩
  exact csSup_le (nonempty_image_Icc (fun t ↦ |g t|)) (by rintro _ ⟨t, ht, rfl⟩; exact h t ht)

/-- Attainment of `supNormIcc g` on `[0, 1]` for any function continuous on `[0, 1]`. -/
theorem exists_mem_Icc_abs_eq_supNormIcc {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc (0 : ℝ) 1)) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, |g t| = supNormIcc g := by
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, zero_le_one⟩ hg.abs
  exact ⟨t, ht, le_antisymm (abs_le_supNormIcc hg ht)
    ((supNormIcc_le_iff hg).mpr fun _ hs ↦ hmax hs)⟩

/-- Infimum of the derivative $\inf_{t \in [0, 1]} g'(t)$ on the unit interval `[0, 1]`. -/
@[expose]
noncomputable def infDerivIcc (g : ℝ → ℝ) : ℝ :=
  sInf ((deriv g) '' Set.Icc (0 : ℝ) 1)

/-- Definitional unfolding of `infDerivIcc`. -/
theorem infDerivIcc_def (g : ℝ → ℝ) :
    infDerivIcc g = sInf ((deriv g) '' Set.Icc (0 : ℝ) 1) := rfl

/-- Pointwise lower bound $\mathrm{infDerivIcc}(g) \le g'(t)$ for $t \in [0, 1]$ when `deriv g`
is continuous on `[0, 1]`. -/
theorem infDerivIcc_le_deriv {g : ℝ → ℝ} (hg : ContinuousOn (deriv g) (Set.Icc (0 : ℝ) 1))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    infDerivIcc g ≤ deriv g t :=
  csInf_le (bddBelow_image_Icc hg) ⟨t, ht, rfl⟩

/-- Lower-bound characterization of `infDerivIcc g` on `[0, 1]` when `deriv g` is continuous on
`[0, 1]`. -/
theorem le_infDerivIcc_iff {g : ℝ → ℝ} (hg : ContinuousOn (deriv g) (Set.Icc (0 : ℝ) 1))
    {c : ℝ} :
    c ≤ infDerivIcc g ↔ ∀ t ∈ Set.Icc (0 : ℝ) 1, c ≤ deriv g t := by
  refine ⟨fun h t ht ↦ h.trans (infDerivIcc_le_deriv hg ht), fun h ↦ ?_⟩
  exact le_csInf (nonempty_image_Icc (deriv g)) (by rintro _ ⟨t, ht, rfl⟩; exact h t ht)

/-- Attainment of `infDerivIcc g` on `[0, 1]` when `deriv g` is continuous on `[0, 1]`. -/
theorem exists_mem_Icc_deriv_eq_infDerivIcc {g : ℝ → ℝ}
    (hg : ContinuousOn (deriv g) (Set.Icc (0 : ℝ) 1)) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, deriv g t = infDerivIcc g := by
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, zero_le_one⟩ hg
  exact ⟨t, ht, le_antisymm ((le_infDerivIcc_iff hg).mpr fun _ hs ↦ hmin hs)
    (infDerivIcc_le_deriv hg ht)⟩

/-- Identification of the second iterated derivative `iteratedDeriv 2 (bezierCoord n x)` with
`deriv (deriv (bezierCoord n x))`. -/
theorem iteratedDeriv_two_bezierCoord (n : ℕ) (x : Fin (n + 1) → ℝ) :
    iteratedDeriv 2 (bezierCoord n x) = deriv (deriv (bezierCoord n x)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

/-- Continuity of the second iterated derivative `iteratedDeriv 2 (bezierCoord n x)` on
$\mathbb{R}$. -/
theorem continuous_iteratedDeriv_two_bezierCoord (n : ℕ) (x : Fin (n + 1) → ℝ) :
    Continuous (iteratedDeriv 2 (bezierCoord n x)) := by
  have h1 : deriv (bezierCoord n x) = fun t ↦ (bezierPoly n x).derivative.eval t :=
    funext fun _ ↦ (bezierPoly n x).deriv
  have h2 : iteratedDeriv 2 (bezierCoord n x) =
      fun t ↦ (bezierPoly n x).derivative.derivative.eval t := by
    ext t; rw [iteratedDeriv_two_bezierCoord, h1]; exact (bezierPoly n x).derivative.deriv
  rw [h2]
  exact (bezierPoly n x).derivative.derivative.continuous

/-- Curvature bound $\kappa = \max(\|P_x''(\cdot; \tilde{n}, \tilde{\mathbf{x}})\|_\infty,
\|P_z''(\cdot; \tilde{n}, \tilde{\mathbf{z}})\|_\infty)$ on `[0, 1]`. -/
@[expose]
noncomputable def bezierCurvatureBound (nTilde : ℕ) (xTilde zTilde : Fin (nTilde + 1) → ℝ) : ℝ :=
  max (supNormIcc (iteratedDeriv 2 (bezierCoord nTilde xTilde)))
    (supNormIcc (iteratedDeriv 2 (bezierCoord nTilde zTilde)))

/-- Definitional unfolding of `bezierCurvatureBound`. -/
theorem bezierCurvatureBound_def (nTilde : ℕ) (xTilde zTilde : Fin (nTilde + 1) → ℝ) :
    bezierCurvatureBound nTilde xTilde zTilde =
      max (supNormIcc (iteratedDeriv 2 (bezierCoord nTilde xTilde)))
        (supNormIcc (iteratedDeriv 2 (bezierCoord nTilde zTilde))) := rfl

/-- Non-negativity of `bezierCurvatureBound`. -/
theorem bezierCurvatureBound_nonneg (nTilde : ℕ) (xTilde zTilde : Fin (nTilde + 1) → ℝ) :
    0 ≤ bezierCurvatureBound nTilde xTilde zTilde :=
  le_max_of_le_left
    (supNormIcc_nonneg (continuous_iteratedDeriv_two_bezierCoord nTilde xTilde).continuousOn)

/-- Parametric PDF Lipschitz ratio
$\rho = \|P_z'(\cdot; \tilde{n}, \tilde{\mathbf{z}})\|_\infty / \tilde{\delta}$, where
$\tilde{\delta} = \min_{t \in [0, 1]} P_x'(t; \tilde{n}, \tilde{\mathbf{x}})$. -/
@[expose]
noncomputable def bezierPdfLipschitzRatio (nTilde : ℕ)
    (xTilde zTilde : Fin (nTilde + 1) → ℝ) : ℝ :=
  supNormIcc (deriv (bezierCoord nTilde zTilde)) / infDerivIcc (bezierCoord nTilde xTilde)

/-- Definitional unfolding of `bezierPdfLipschitzRatio`. -/
theorem bezierPdfLipschitzRatio_def (nTilde : ℕ) (xTilde zTilde : Fin (nTilde + 1) → ℝ) :
    bezierPdfLipschitzRatio nTilde xTilde zTilde =
      supNormIcc (deriv (bezierCoord nTilde zTilde)) / infDerivIcc (bezierCoord nTilde xTilde) :=
  rfl

/-- Non-negativity of `bezierPdfLipschitzRatio` when $\tilde{\delta} > 0$. -/
theorem bezierPdfLipschitzRatio_nonneg {nTilde : ℕ} {xTilde zTilde : Fin (nTilde + 1) → ℝ}
    (hδ : 0 < infDerivIcc (bezierCoord nTilde xTilde)) :
    0 ≤ bezierPdfLipschitzRatio nTilde xTilde zTilde :=
  div_nonneg (supNormIcc_nonneg (continuous_deriv_bezierCoord nTilde zTilde).continuousOn) hδ.le

end IntervalNormsAndConstants

/-! ### Section 3: Asymptotically tight monotone approximation -/

section MonotoneApproximationTheorem

private lemma node_div_mem_Icc (n : ℕ) (i : Fin (n + 1)) :
    (i : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).mpr
      (by exact_mod_cast Fin.is_le i)

/-- For any valid degree-$\tilde{n}$ Bézier distribution
$\tilde{\mathbf{p}} \in \mathcal{S}_{\tilde{n}}$ and any $n \ge 1$, the resampled control
points `(bernsteinSampleCoords nTilde n pTilde.1, bernsteinSampleCoords nTilde n pTilde.2)` lie
in the monotone restriction `bezierMonotoneSet n a b`. -/
theorem bernsteinSampleCoords_mem_bezierMonotoneSet {nTilde n : ℕ} {a b : ℝ}
    {pTilde : EuclideanSpace ℝ (Fin (nTilde + 1)) × EuclideanSpace ℝ (Fin (nTilde + 1))}
    (hp : pTilde ∈ bezierValidSet nTilde a b) (hn : 1 ≤ n) :
    (bernsteinSampleCoords nTilde n pTilde.1, bernsteinSampleCoords nTilde n pTilde.2) ∈
      bezierMonotoneSet n a b := by
  rw [mem_bezierValidSet_iff] at hp
  rw [mem_bezierMonotoneSet_iff, mem_monotoneEndpointSet_iff, mem_bezierMonotoneZ_iff]
  have hmono_x := (strictMonoOn_bezierCoord_fst ((mem_bezierValidSet_iff).mpr hp)).monotoneOn
  have hmono_z := monotoneOn_bezierCoord_snd ((mem_bezierValidSet_iff).mpr hp)
  have hnode_le : ∀ i : Fin n, ((i.castSucc : ℝ) / (n : ℝ)) ≤ (i.succ : ℝ) / (n : ℝ) := by
    intro i
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    exact_mod_cast (show (i.castSucc : ℕ) ≤ i.succ by simp)
  refine ⟨⟨?_, ?_, fun i ↦ ?_⟩, ⟨?_, ?_, fun i ↦ ?_⟩⟩
  · rw [bernsteinSampleCoords_zero, hp.1]
  · rw [bernsteinSampleCoords_last hn, hp.2.1]
  · exact hmono_x (node_div_mem_Icc n i.castSucc) (node_div_mem_Icc n i.succ) (hnode_le i)
  · rw [bernsteinSampleCoords_zero, hp.2.2.1]
  · rw [bernsteinSampleCoords_last hn, hp.2.2.2.1]
  · exact hmono_z (node_div_mem_Icc n i.castSucc) (node_div_mem_Icc n i.succ) (hnode_le i)

/-- Every resampled control-point pair of a valid degree-$\tilde{n}$ Bézier distribution also
defines a valid degree-$n$ Bézier distribution in `bezierValidSet n a b` for $n \ge 1$. -/
theorem bernsteinSampleCoords_mem_bezierValidSet {nTilde n : ℕ} {a b : ℝ}
    {pTilde : EuclideanSpace ℝ (Fin (nTilde + 1)) × EuclideanSpace ℝ (Fin (nTilde + 1))}
    (hp : pTilde ∈ bezierValidSet nTilde a b) (hn : 1 ≤ n) :
    (bernsteinSampleCoords nTilde n pTilde.1, bernsteinSampleCoords nTilde n pTilde.2) ∈
      bezierValidSet n a b :=
  bezierMonotoneSet_subset_bezierValidSet (lt_of_mem_bezierValidSet hp)
    (bernsteinSampleCoords_mem_bezierMonotoneSet hp hn)

private lemma taylorWithinEval_one_univ (f : ℝ → ℝ) (t y : ℝ) :
    taylorWithinEval f 1 Set.univ t y = f t + deriv f t * (y - t) := by
  rw [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_univ, iteratedDeriv_one]
  norm_num [smul_eq_mul]
  ring

/-- Pointwise quadratic Bernstein–Taylor error bound on a single coordinate: for any $n \ge 1$ and
$t \in [0, 1]$,
$|P_c(t; n, \mathbf{c}) - P_{\tilde{c}}(t; \tilde{n}, \tilde{\mathbf{c}})| \le
\frac{1}{2} \|P_{\tilde{c}}''\|_\infty \frac{t(1 - t)}{n}$. -/
theorem abs_bezierCoord_bernsteinSampleCoords_sub_le {nTilde n : ℕ} (hn : 1 ≤ n)
    (cTilde : Fin (nTilde + 1) → ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |bezierCoord n (bernsteinSampleCoords nTilde n cTilde) t - bezierCoord nTilde cTilde t| ≤
      (supNormIcc (iteratedDeriv 2 (bezierCoord nTilde cTilde)) / 2) *
        (t * (1 - t) / (n : ℝ)) := by
  let f : ℝ → ℝ := bezierCoord nTilde cTilde
  let M : ℝ := supNormIcc (iteratedDeriv 2 f)
  have hcont2 : ContinuousOn (iteratedDeriv 2 f) (Set.Icc 0 1) :=
    (continuous_iteratedDeriv_two_bezierCoord nTilde cTilde).continuousOn
  have hlin :
      bezierCoord n (bernsteinSampleCoords nTilde n cTilde) t - f t =
        ∑ i : Fin (n + 1), (bernsteinPolynomial ℝ n i).eval t *
          (f ((i : ℝ) / (n : ℝ)) - (f t + deriv f t * (((i : ℝ) / (n : ℝ)) - t))) := by
    have hfirst : ∑ i : Fin (n + 1), (bernsteinPolynomial ℝ n i).eval t *
        (f t + deriv f t * (((i : ℝ) / (n : ℝ)) - t)) = f t := by
      simp_rw [show ∀ i : Fin (n + 1),
          (bernsteinPolynomial ℝ n i).eval t * (f t + deriv f t * (((i : ℝ) / (n : ℝ)) - t)) =
            f t * (bernsteinPolynomial ℝ n i).eval t +
              deriv f t * ((((i : ℝ) / (n : ℝ)) - t) * (bernsteinPolynomial ℝ n i).eval t)
        from fun i ↦ by ring, Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_eval_bernsteinPolynomial, sum_sub_mul_eval_bernsteinPolynomial hn, mul_one, mul_zero,
        add_zero]
    have hexp : bezierCoord n (bernsteinSampleCoords nTilde n cTilde) t =
        ∑ i : Fin (n + 1), (bernsteinPolynomial ℝ n i).eval t * f ((i : ℝ) / (n : ℝ)) := by
      rw [bezierCoord_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [bernsteinSampleCoords_apply]
    simp_rw [show ∀ i : Fin (n + 1),
        (bernsteinPolynomial ℝ n i).eval t *
            (f ((i : ℝ) / (n : ℝ)) - (f t + deriv f t * (((i : ℝ) / (n : ℝ)) - t))) =
          (bernsteinPolynomial ℝ n i).eval t * f ((i : ℝ) / (n : ℝ)) -
            (bernsteinPolynomial ℝ n i).eval t * (f t + deriv f t * (((i : ℝ) / (n : ℝ)) - t))
      from fun i ↦ mul_sub _ _ _, Finset.sum_sub_distrib]
    rw [← hexp, hfirst]
  have hrem : ∀ i : Fin (n + 1),
      |f ((i : ℝ) / (n : ℝ)) - (f t + deriv f t * (((i : ℝ) / (n : ℝ)) - t))| ≤
        (M / 2) * (((i : ℝ) / (n : ℝ)) - t) ^ 2 := fun i ↦ by
    have hTaylor := TauCeti.abs_sub_taylorWithinEval_le (f := f) (n := 1) (M := M)
      (x₀ := t) (x := (i : ℝ) / (n : ℝ))
      (fun s _ ↦ (contDiff_bezierCoord (k := (2 : ℕ))).contDiffAt)
      (fun s hs ↦ abs_le_supNormIcc hcont2
        (uIcc_subset_Icc ht (node_div_mem_Icc n i) (uIoo_subset_uIcc_self hs)))
    rw [taylorWithinEval_one_univ, show ((1 + 1 : ℕ).factorial : ℝ) = 2 by norm_num, sq_abs]
      at hTaylor
    linarith
  calc |bezierCoord n (bernsteinSampleCoords nTilde n cTilde) t - f t|
      = |∑ i : Fin (n + 1), (bernsteinPolynomial ℝ n i).eval t *
          (f ((i : ℝ) / (n : ℝ)) - (f t + deriv f t * (((i : ℝ) / (n : ℝ)) - t)))| := by
        rw [hlin]
    _ ≤ ∑ i : Fin (n + 1), |(bernsteinPolynomial ℝ n i).eval t *
          (f ((i : ℝ) / (n : ℝ)) - (f t + deriv f t * (((i : ℝ) / (n : ℝ)) - t)))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (n + 1),
          (bernsteinPolynomial ℝ n i).eval t * ((M / 2) * (((i : ℝ) / (n : ℝ)) - t) ^ 2) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hb : 0 ≤ (bernsteinPolynomial ℝ n i).eval t :=
          Polynomial.bernsteinPolynomial_eval_nonneg ht.1 ht.2
        rw [abs_mul, abs_of_nonneg hb]
        exact mul_le_mul_of_nonneg_left (hrem i) hb
    _ = (M / 2) * ∑ i : Fin (n + 1),
          (((i : ℝ) / (n : ℝ)) - t) ^ 2 * (bernsteinPolynomial ℝ n i).eval t := by
        simp_rw [show ∀ i : Fin (n + 1),
            (bernsteinPolynomial ℝ n i).eval t * ((M / 2) * (((i : ℝ) / (n : ℝ)) - t) ^ 2) =
              (M / 2) * ((((i : ℝ) / (n : ℝ)) - t) ^ 2 * (bernsteinPolynomial ℝ n i).eval t)
          from fun i ↦ by ring, ← Finset.mul_sum]
    _ = (M / 2) * (t * (1 - t) / (n : ℝ)) := by
        rw [sum_sq_sub_mul_eval_bernsteinPolynomial hn t]

/-- Pointwise quadratic $\ell_\infty$ approximation bound for the resampled Bézier curve: for any
$n \ge 1$ and $t \in [0, 1]$,
$\|\mathbf{P}(t) - \tilde{\mathbf{P}}(t)\|_\infty \le \frac{\kappa}{2} \frac{t (1 - t)}{n}$. -/
theorem norm_bezierCurve_bernsteinSampleCoords_sub_le_quadratic {nTilde n : ℕ} (hn : 1 ≤ n)
    (xTilde zTilde : Fin (nTilde + 1) → ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖bezierCurve n (bernsteinSampleCoords nTilde n xTilde)
        (bernsteinSampleCoords nTilde n zTilde) t -
        bezierCurve nTilde xTilde zTilde t‖ ≤
      (bezierCurvatureBound nTilde xTilde zTilde / 2) * (t * (1 - t) / (n : ℝ)) := by
  rw [norm_bezierCurve_sub]
  have hvar : 0 ≤ t * (1 - t) / (n : ℝ) :=
    div_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (Nat.cast_nonneg n)
  have hx := abs_bezierCoord_bernsteinSampleCoords_sub_le hn xTilde ht
  have hz := abs_bezierCoord_bernsteinSampleCoords_sub_le hn zTilde ht
  have hκx : supNormIcc (iteratedDeriv 2 (bezierCoord nTilde xTilde)) ≤
      bezierCurvatureBound nTilde xTilde zTilde := le_max_left _ _
  have hκz : supNormIcc (iteratedDeriv 2 (bezierCoord nTilde zTilde)) ≤
      bezierCurvatureBound nTilde xTilde zTilde := le_max_right _ _
  refine max_le (hx.trans ?_) (hz.trans ?_)
  · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hκx (by norm_num)) hvar
  · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hκz (by norm_num)) hvar

/-- Pointwise uniform $O(1/n)$ $\ell_\infty$ bound: for any $n \ge 1$ and $t \in [0, 1]$,
$\|\mathbf{P}(t) - \tilde{\mathbf{P}}(t)\|_\infty \le \frac{\kappa}{8 n}$. -/
theorem norm_bezierCurve_bernsteinSampleCoords_sub_le {nTilde n : ℕ} (hn : 1 ≤ n)
    (xTilde zTilde : Fin (nTilde + 1) → ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖bezierCurve n (bernsteinSampleCoords nTilde n xTilde)
        (bernsteinSampleCoords nTilde n zTilde) t -
        bezierCurve nTilde xTilde zTilde t‖ ≤
      bezierCurvatureBound nTilde xTilde zTilde / (8 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hκ : 0 ≤ bezierCurvatureBound nTilde xTilde zTilde :=
    bezierCurvatureBound_nonneg nTilde xTilde zTilde
  have ht_quad : t * (1 - t) ≤ 1 / 4 := by
    have hsq : 0 ≤ (2 * t - 1) ^ 2 := sq_nonneg (2 * t - 1)
    linarith
  have hdiv : t * (1 - t) / (n : ℝ) ≤ (1 / 4 : ℝ) / (n : ℝ) :=
    div_le_div_of_nonneg_right ht_quad hn_pos.le
  refine (norm_bezierCurve_bernsteinSampleCoords_sub_le_quadratic hn xTilde zTilde ht).trans ?_
  calc
    (bezierCurvatureBound nTilde xTilde zTilde / 2) * (t * (1 - t) / (n : ℝ))
        ≤ (bezierCurvatureBound nTilde xTilde zTilde / 2) * ((1 / 4 : ℝ) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiv (div_nonneg hκ (by norm_num))
    _ = bezierCurvatureBound nTilde xTilde zTilde / (8 * (n : ℝ)) := by ring

/-- Uniform supremum $O(1/n)$ $\ell_\infty$ approximation bound on `[0, 1]` for arbitrary
control coordinates $\tilde{\mathbf{x}}, \tilde{\mathbf{z}}$. -/
theorem sSup_norm_bezierCurve_bernsteinSampleCoords_sub_le {nTilde n : ℕ} (hn : 1 ≤ n)
    (xTilde zTilde : Fin (nTilde + 1) → ℝ) :
    sSup ((fun t ↦
        ‖bezierCurve n (bernsteinSampleCoords nTilde n xTilde)
            (bernsteinSampleCoords nTilde n zTilde) t -
            bezierCurve nTilde xTilde zTilde t‖) '' Set.Icc (0 : ℝ) 1) ≤
      bezierCurvatureBound nTilde xTilde zTilde / (8 * (n : ℝ)) := by
  refine csSup_le (nonempty_image_Icc _) ?_
  rintro _ ⟨t, ht, rfl⟩
  exact norm_bezierCurve_bernsteinSampleCoords_sub_le hn xTilde zTilde ht

/-- Asymptotically tight monotone approximation: for any valid degree-$\tilde{n}$ Bézier
distribution $\tilde{\mathbf{p}} \in \mathcal{S}_{\tilde{n}}$ and any $n \ge 1$, the Bernstein
sampled control points lie in $\mathcal{C}_n$ and approximate the original Bézier curve uniformly
on `[0, 1]` with error at most $\kappa / (8 n)$. -/
theorem bernsteinSampleCoords_mem_and_sSup_norm_sub_le {nTilde n : ℕ} {a b : ℝ}
    {pTilde : EuclideanSpace ℝ (Fin (nTilde + 1)) × EuclideanSpace ℝ (Fin (nTilde + 1))}
    (hp : pTilde ∈ bezierValidSet nTilde a b) (hn : 1 ≤ n) :
    (bernsteinSampleCoords nTilde n pTilde.1, bernsteinSampleCoords nTilde n pTilde.2) ∈
        bezierMonotoneSet n a b ∧
      sSup ((fun t ↦
          ‖bezierCurve n (bernsteinSampleCoords nTilde n pTilde.1)
              (bernsteinSampleCoords nTilde n pTilde.2) t -
              bezierCurve nTilde pTilde.1 pTilde.2 t‖) '' Set.Icc (0 : ℝ) 1) ≤
        bezierCurvatureBound nTilde pTilde.1 pTilde.2 / (8 * (n : ℝ)) :=
  ⟨bernsteinSampleCoords_mem_bezierMonotoneSet hp hn,
    sSup_norm_bezierCurve_bernsteinSampleCoords_sub_le hn pTilde.1 pTilde.2⟩

end MonotoneApproximationTheorem

/-! ### Section 4: Empirical MSE fitting problems and MSE gap bounds -/

section FittingProblemsAndMseBound

/-- Feasible control-point and parameter triples `(p, t)` for the unconstrained degree-$n$ MSE
fitting problem on sample `X : Fin m → ℝ` and support `[a, b]`. -/
@[expose]
def bezierMseFeasibleSet (m n : ℕ) (X : Fin m → ℝ) (a b : ℝ) :
    Set ((EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) × (Fin m → ℝ)) :=
  {q | q.1 ∈ bezierValidSet n a b ∧
    ∀ j : Fin m, q.2 j ∈ Set.Icc (0 : ℝ) 1 ∧ bezierCoord n q.1.1 (q.2 j) = X j}

/-- Definitional unfolding of `bezierMseFeasibleSet`. -/
theorem bezierMseFeasibleSet_def (m n : ℕ) (X : Fin m → ℝ) (a b : ℝ) :
    bezierMseFeasibleSet m n X a b =
      {q | q.1 ∈ bezierValidSet n a b ∧
        ∀ j : Fin m, q.2 j ∈ Set.Icc (0 : ℝ) 1 ∧ bezierCoord n q.1.1 (q.2 j) = X j} := rfl

/-- Membership characterization for `bezierMseFeasibleSet`. -/
@[simp, grind =]
theorem mem_bezierMseFeasibleSet_iff {m n : ℕ} {X : Fin m → ℝ} {a b : ℝ}
    {q : (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) × (Fin m → ℝ)} :
    q ∈ bezierMseFeasibleSet m n X a b ↔
      q.1 ∈ bezierValidSet n a b ∧
        ∀ j : Fin m, q.2 j ∈ Set.Icc (0 : ℝ) 1 ∧ bezierCoord n q.1.1 (q.2 j) = X j :=
  Iff.rfl

/-- Feasible control-point and parameter triples `(p, t)` for the monotone-restricted degree-$n$
MSE fitting problem on sample `X : Fin m → ℝ` and support `[a, b]`. -/
@[expose]
def bezierRestrictedMseFeasibleSet (m n : ℕ) (X : Fin m → ℝ) (a b : ℝ) :
    Set ((EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) × (Fin m → ℝ)) :=
  {q | q.1 ∈ bezierMonotoneSet n a b ∧
    ∀ j : Fin m, q.2 j ∈ Set.Icc (0 : ℝ) 1 ∧ bezierCoord n q.1.1 (q.2 j) = X j}

/-- Definitional unfolding of `bezierRestrictedMseFeasibleSet`. -/
theorem bezierRestrictedMseFeasibleSet_def (m n : ℕ) (X : Fin m → ℝ) (a b : ℝ) :
    bezierRestrictedMseFeasibleSet m n X a b =
      {q | q.1 ∈ bezierMonotoneSet n a b ∧
        ∀ j : Fin m, q.2 j ∈ Set.Icc (0 : ℝ) 1 ∧ bezierCoord n q.1.1 (q.2 j) = X j} := rfl

/-- Membership characterization for `bezierRestrictedMseFeasibleSet`. -/
@[simp, grind =]
theorem mem_bezierRestrictedMseFeasibleSet_iff {m n : ℕ} {X : Fin m → ℝ} {a b : ℝ}
    {q : (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) × (Fin m → ℝ)} :
    q ∈ bezierRestrictedMseFeasibleSet m n X a b ↔
      q.1 ∈ bezierMonotoneSet n a b ∧
        ∀ j : Fin m, q.2 j ∈ Set.Icc (0 : ℝ) 1 ∧ bezierCoord n q.1.1 (q.2 j) = X j :=
  Iff.rfl

/-- Whenever $a < b$, the monotone-restricted MSE feasible set is an inner restriction of the
full MSE feasible set. -/
theorem bezierRestrictedMseFeasibleSet_subset_bezierMseFeasibleSet {m n : ℕ} {X : Fin m → ℝ}
    {a b : ℝ} (hab : a < b) :
    bezierRestrictedMseFeasibleSet m n X a b ⊆ bezierMseFeasibleSet m n X a b :=
  fun _ hq ↦ ⟨bezierMonotoneSet_subset_bezierValidSet hab hq.1, hq.2⟩

/-- Every feasible triple `(p, t)` for the MSE problem forces all sample values `X j` to lie in
`[a, b]` and uniquely identifies each parameter coordinate `t j` with `bezierParamInv n p.1 (X j)`.
-/
theorem mem_Icc_and_eq_bezierParamInv_of_mem_bezierMseFeasibleSet {m n : ℕ} {X : Fin m → ℝ}
    {a b : ℝ} {p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    {t : Fin m → ℝ} (hq : (p, t) ∈ bezierMseFeasibleSet m n X a b) (j : Fin m) :
    X j ∈ Set.Icc a b ∧ t j = bezierParamInv n p.1 (X j) := by
  rw [mem_bezierMseFeasibleSet_iff] at hq
  have htj := hq.2 j
  refine ⟨?_, ?_⟩
  · rw [← htj.2]
    exact bezierCoord_fst_mem_Icc hq.1 htj.1
  · rw [← htj.2, bezierParamInv_bezierCoord hq.1 htj.1]

/-- For any `p ∈ bezierValidSet n a b` and sample `X` supported in `[a, b]`, the inverse parameter
vector `fun j ↦ bezierParamInv n p.1 (X j)` yields the unique feasible parameter assignment in
`bezierMseFeasibleSet m n X a b`. -/
theorem bezierParamInv_mem_bezierMseFeasibleSet {m n : ℕ} {X : Fin m → ℝ} {a b : ℝ}
    {p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ bezierValidSet n a b) (hX : ∀ j : Fin m, X j ∈ Set.Icc a b) :
    (p, fun j ↦ bezierParamInv n p.1 (X j)) ∈ bezierMseFeasibleSet m n X a b ∧
      ∀ j : Fin m, ∃! tj, tj ∈ Set.Icc (0 : ℝ) 1 ∧ bezierCoord n p.1 tj = X j := by
  refine ⟨⟨hp, fun j ↦ ⟨bezierParamInv_mem_Icc hp (hX j), bezierCoord_bezierParamInv hp (hX j)⟩⟩,
    fun j ↦ existsUnique_param_of_mem_bezierValidSet hp (X j) (hX j)⟩

/-- When $a < b$ and all sample values lie in `[a, b]`, any monotone control-point pair
`p ∈ bezierMonotoneSet n a b` combined with `fun j ↦ bezierParamInv n p.1 (X j)` is feasible for
`bezierRestrictedMseFeasibleSet m n X a b`. -/
theorem bezierParamInv_mem_bezierRestrictedMseFeasibleSet {m n : ℕ} {X : Fin m → ℝ} {a b : ℝ}
    (hab : a < b) {p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))}
    (hp : p ∈ bezierMonotoneSet n a b) (hX : ∀ j : Fin m, X j ∈ Set.Icc a b) :
    (p, fun j ↦ bezierParamInv n p.1 (X j)) ∈ bezierRestrictedMseFeasibleSet m n X a b := by
  have hpv : p ∈ bezierValidSet n a b := bezierMonotoneSet_subset_bezierValidSet hab hp
  exact ⟨hp, fun j ↦ ⟨bezierParamInv_mem_Icc hpv (hX j), bezierCoord_bezierParamInv hpv (hX j)⟩⟩

private lemma mul_abs_sub_le_abs_deriv_sub {g : ℝ → ℝ} (hg_diff : Differentiable ℝ g)
    {δ : ℝ} (hδ : ∀ s ∈ Set.Icc (0 : ℝ) 1, δ ≤ deriv g s)
    {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    δ * |u - v| ≤ |g u - g v| := by
  let h : ℝ → ℝ := fun s ↦ g s - δ * s
  have hmono : MonotoneOn h (Set.Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (hg_diff.continuous.sub (continuous_const.mul continuous_id)).continuousOn
      (hg_diff.sub (differentiable_const δ |>.mul differentiable_id)).differentiableOn
      fun s hs ↦ ?_
    have hd : deriv h s = deriv g s - δ := by
      have hsub := (hg_diff s).hasDerivAt.fun_sub ((hasDerivAt_id s).const_mul δ)
      simpa using hsub.deriv
    rw [hd]
    exact sub_nonneg.mpr (hδ s (interior_subset hs))
  rcases le_total u v with huv | hvu
  · have hle := hmono hu hv huv
    have hdiff : δ * (v - u) ≤ g v - g u := by dsimp [h] at hle; linarith
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv), abs_sub_comm (g u)]
    exact hdiff.trans (le_abs_self _)
  · have hle := hmono hv hu hvu
    have hdiff : δ * (u - v) ≤ g u - g v := by dsimp [h] at hle; linarith
    rw [abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact hdiff.trans (le_abs_self _)

/-- Empirical MSE gap bound: if $\tilde{\mathbf{p}} \in \mathcal{S}_{\tilde{n}}$ satisfies
$\tilde{\delta} = \inf_{t \in [0, 1]} P_x'(t; \tilde{n}, \tilde{\mathbf{x}}) > 0$, then for any
$n \ge 1$ and sample parameter matches $t, \tilde{t} : \mathrm{Fin}\, m \to [0, 1]$ with
$P_x(t_j; n, \mathbf{x}) = X_j = P_x(\tilde{t}_j; \tilde{n}, \tilde{\mathbf{x}})$, the
difference in empirical MSE between the Bernstein-sampled monotone curve and $\tilde{\mathbf{p}}$
is bounded by $(1 + \rho) \kappa / (4 n)$. -/
theorem abs_bezierMseObj_sub_le {m : ℕ} [NeZero m] {X : Fin m → ℝ} {nTilde n : ℕ} {a b : ℝ}
    {pTilde : EuclideanSpace ℝ (Fin (nTilde + 1)) × EuclideanSpace ℝ (Fin (nTilde + 1))}
    (hpTilde : pTilde ∈ bezierValidSet nTilde a b)
    (hδ : 0 < infDerivIcc (bezierCoord nTilde pTilde.1))
    (hn : 1 ≤ n)
    {t tTilde : Fin m → ℝ}
    (ht_mem : ∀ j : Fin m, t j ∈ Set.Icc (0 : ℝ) 1)
    (htTilde_mem : ∀ j : Fin m, tTilde j ∈ Set.Icc (0 : ℝ) 1)
    (ht_eq : ∀ j : Fin m, bezierCoord n (bernsteinSampleCoords nTilde n pTilde.1) (t j) = X j)
    (htTilde_eq : ∀ j : Fin m, bezierCoord nTilde pTilde.1 (tTilde j) = X j) :
    |bezierMseObj X n (bernsteinSampleCoords nTilde n pTilde.2) t -
        bezierMseObj X nTilde pTilde.2 tTilde| ≤
      (1 + bezierPdfLipschitzRatio nTilde pTilde.1 pTilde.2) *
        bezierCurvatureBound nTilde pTilde.1 pTilde.2 / (4 * (n : ℝ)) := by
  let x := bernsteinSampleCoords nTilde n pTilde.1
  let z := bernsteinSampleCoords nTilde n pTilde.2
  let κ := bezierCurvatureBound nTilde pTilde.1 pTilde.2
  let δ := infDerivIcc (bezierCoord nTilde pTilde.1)
  let L := supNormIcc (deriv (bezierCoord nTilde pTilde.2))
  let ρ := bezierPdfLipschitzRatio nTilde pTilde.1 pTilde.2
  have hp_valid : (x, z) ∈ bezierValidSet n a b :=
    bernsteinSampleCoords_mem_bezierValidSet hpTilde hn
  have hcont_dx : ContinuousOn (deriv (bezierCoord nTilde pTilde.1)) (Set.Icc (0 : ℝ) 1) :=
    (continuous_deriv_bezierCoord nTilde pTilde.1).continuousOn
  have hcont_dz : ContinuousOn (deriv (bezierCoord nTilde pTilde.2)) (Set.Icc (0 : ℝ) 1) :=
    (continuous_deriv_bezierCoord nTilde pTilde.2).continuousOn
  have hL_nonneg : 0 ≤ L := supNormIcc_nonneg hcont_dz
  have hpoint : ∀ j : Fin m,
      |bezierCoord n z (t j) - bezierCoord nTilde pTilde.2 (tTilde j)| ≤
        (1 + ρ) * κ / (8 * (n : ℝ)) := fun j ↦ by
    have hrate_j := norm_bezierCurve_bernsteinSampleCoords_sub_le hn pTilde.1 pTilde.2 (ht_mem j)
    rw [norm_bezierCurve_sub] at hrate_j
    have hzx_j := (le_max_right _ _).trans hrate_j
    have hxx_j := (le_max_left _ _).trans hrate_j
    have hmvt_z :
        |bezierCoord nTilde pTilde.2 (t j) - bezierCoord nTilde pTilde.2 (tTilde j)| ≤
          L * |t j - tTilde j| := by
      simpa [Real.norm_eq_abs] using
        (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
          (fun _ _ ↦ differentiable_bezierCoord.differentiableAt)
          (fun s hs ↦ abs_le_supNormIcc hcont_dz hs) (htTilde_mem j) (ht_mem j)
    have hlower_x := mul_abs_sub_le_abs_deriv_sub (g := bezierCoord nTilde pTilde.1)
      differentiable_bezierCoord (fun s hs ↦ infDerivIcc_le_deriv hcont_dx hs)
      (ht_mem j) (htTilde_mem j)
    have heq_x :
        |bezierCoord nTilde pTilde.1 (t j) - bezierCoord nTilde pTilde.1 (tTilde j)| =
          |bezierCoord n x (t j) - bezierCoord nTilde pTilde.1 (t j)| := by
      rw [htTilde_eq j, ← ht_eq j, abs_sub_comm]
    have ht_dist : |t j - tTilde j| ≤ (κ / (8 * (n : ℝ))) / δ :=
      (le_div_iff₀' hδ).mpr (hlower_x.trans (heq_x ▸ hxx_j))
    have hsecond :
        |bezierCoord nTilde pTilde.2 (t j) - bezierCoord nTilde pTilde.2 (tTilde j)| ≤
          ρ * κ / (8 * (n : ℝ)) :=
      calc |bezierCoord nTilde pTilde.2 (t j) - bezierCoord nTilde pTilde.2 (tTilde j)|
          ≤ L * |t j - tTilde j| := hmvt_z
        _ ≤ L * ((κ / (8 * (n : ℝ))) / δ) := mul_le_mul_of_nonneg_left ht_dist hL_nonneg
        _ = ρ * κ / (8 * (n : ℝ)) := by simp [ρ, L, δ, bezierPdfLipschitzRatio_def]; ring
    calc |bezierCoord n z (t j) - bezierCoord nTilde pTilde.2 (tTilde j)|
        ≤ |bezierCoord n z (t j) - bezierCoord nTilde pTilde.2 (t j)| +
            |bezierCoord nTilde pTilde.2 (t j) - bezierCoord nTilde pTilde.2 (tTilde j)| :=
          abs_sub_le _ _ _
      _ ≤ κ / (8 * (n : ℝ)) + ρ * κ / (8 * (n : ℝ)) := add_le_add hzx_j hsecond
      _ = (1 + ρ) * κ / (8 * (n : ℝ)) := by ring
  have hterm : ∀ j : Fin m,
      |(empiricalCdfOfFintype X (X j) - bezierCoord n z (t j)) ^ 2 -
          (empiricalCdfOfFintype X (X j) - bezierCoord nTilde pTilde.2 (tTilde j)) ^ 2| ≤
        (1 + ρ) * κ / (4 * (n : ℝ)) := fun j ↦ by
    have hf_mem := empiricalCdfOfFintype_mem_Icc X (X j)
    have ha_mem := bezierCoord_snd_mem_Icc hp_valid (ht_mem j)
    have hb_mem := bezierCoord_snd_mem_Icc hpTilde (htTilde_mem j)
    have hfac :
        (empiricalCdfOfFintype X (X j) - bezierCoord n z (t j)) ^ 2 -
            (empiricalCdfOfFintype X (X j) - bezierCoord nTilde pTilde.2 (tTilde j)) ^ 2 =
          (bezierCoord nTilde pTilde.2 (tTilde j) - bezierCoord n z (t j)) *
            (2 * empiricalCdfOfFintype X (X j) - bezierCoord n z (t j) -
              bezierCoord nTilde pTilde.2 (tTilde j)) := by ring
    have hbound2 : |2 * empiricalCdfOfFintype X (X j) - bezierCoord n z (t j) -
        bezierCoord nTilde pTilde.2 (tTilde j)| ≤ 2 :=
      abs_le.mpr ⟨by linarith [hf_mem.1, ha_mem.2, hb_mem.2],
        by linarith [hf_mem.2, ha_mem.1, hb_mem.1]⟩
    have h1ρ : 0 ≤ 1 + ρ := by linarith [bezierPdfLipschitzRatio_nonneg (zTilde := pTilde.2) hδ]
    rw [hfac, abs_mul, abs_sub_comm (bezierCoord nTilde pTilde.2 (tTilde j))]
    calc |bezierCoord n z (t j) - bezierCoord nTilde pTilde.2 (tTilde j)| *
          |2 * empiricalCdfOfFintype X (X j) - bezierCoord n z (t j) -
            bezierCoord nTilde pTilde.2 (tTilde j)|
        ≤ ((1 + ρ) * κ / (8 * (n : ℝ))) * 2 :=
          mul_le_mul (hpoint j) hbound2 (abs_nonneg _)
            (div_nonneg (mul_nonneg h1ρ (bezierCurvatureBound_nonneg nTilde pTilde.1 pTilde.2))
              (by positivity))
      _ = (1 + ρ) * κ / (4 * (n : ℝ)) := by ring
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  rw [bezierMseObj_apply, bezierMseObj_apply, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))]
  calc (1 / (m : ℝ)) * |∑ j : Fin m,
          ((empiricalCdfOfFintype X (X j) - bezierCoord n z (t j)) ^ 2 -
            (empiricalCdfOfFintype X (X j) - bezierCoord nTilde pTilde.2 (tTilde j)) ^ 2)|
      ≤ (1 / (m : ℝ)) * ∑ j : Fin m,
          |(empiricalCdfOfFintype X (X j) - bezierCoord n z (t j)) ^ 2 -
            (empiricalCdfOfFintype X (X j) - bezierCoord nTilde pTilde.2 (tTilde j)) ^ 2| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / (m : ℝ)) * ∑ _j : Fin m, ((1 + ρ) * κ / (4 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hterm j) (by positivity)
    _ = (1 + ρ) * κ / (4 * (n : ℝ)) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hm_pos.ne']

/-- Companion existence-of-parameters MSE gap bound at canonical `bezierParamInv` parameters: for
any sample `X : Fin m → ℝ` supported in `[a, b]` and valid degree-$\tilde{n}$ Bézier
distribution $\tilde{\mathbf{p}} \in \mathcal{S}_{\tilde{n}}$ with $\tilde{\delta} > 0$, the
Bernstein-sampled monotone control points with `bezierParamInv` lie in
`bezierRestrictedMseFeasibleSet m n X a b`, the original distribution lies in
`bezierMseFeasibleSet m nTilde X a b`, and their empirical MSEs differ by at most
$(1 + \rho) \kappa / (4 n)$. -/
theorem abs_bezierMseObj_sub_le_bezierParamInv {m : ℕ} [NeZero m] {X : Fin m → ℝ}
    {nTilde n : ℕ} {a b : ℝ}
    {pTilde : EuclideanSpace ℝ (Fin (nTilde + 1)) × EuclideanSpace ℝ (Fin (nTilde + 1))}
    (hpTilde : pTilde ∈ bezierValidSet nTilde a b)
    (hδ : 0 < infDerivIcc (bezierCoord nTilde pTilde.1))
    (hn : 1 ≤ n)
    (hX : ∀ j : Fin m, X j ∈ Set.Icc a b) :
    let p := (bernsteinSampleCoords nTilde n pTilde.1, bernsteinSampleCoords nTilde n pTilde.2)
    let t := fun j : Fin m ↦ bezierParamInv n p.1 (X j)
    let tTilde := fun j : Fin m ↦ bezierParamInv nTilde pTilde.1 (X j)
    (p, t) ∈ bezierRestrictedMseFeasibleSet m n X a b ∧
      (pTilde, tTilde) ∈ bezierMseFeasibleSet m nTilde X a b ∧
      |bezierMseObj X n p.2 t - bezierMseObj X nTilde pTilde.2 tTilde| ≤
        (1 + bezierPdfLipschitzRatio nTilde pTilde.1 pTilde.2) *
          bezierCurvatureBound nTilde pTilde.1 pTilde.2 / (4 * (n : ℝ)) := by
  have hp_mono := bernsteinSampleCoords_mem_bezierMonotoneSet hpTilde hn
  have hp_valid := bernsteinSampleCoords_mem_bezierValidSet hpTilde hn
  refine ⟨bezierParamInv_mem_bezierRestrictedMseFeasibleSet (lt_of_mem_bezierValidSet hpTilde)
      hp_mono hX,
    (bezierParamInv_mem_bezierMseFeasibleSet hpTilde hX).1,
    abs_bezierMseObj_sub_le hpTilde hδ hn
      (fun j ↦ bezierParamInv_mem_Icc hp_valid (hX j))
      (fun j ↦ bezierParamInv_mem_Icc hpTilde (hX j))
      (fun j ↦ bezierCoord_bezierParamInv hp_valid (hX j))
      (fun j ↦ bezierCoord_bezierParamInv hpTilde (hX j))⟩

/-- Optimal-value suboptimality bound for the monotone-restricted MSE problem: for any
$((\tilde{\mathbf{x}}, \tilde{\mathbf{z}}), \tilde{\mathbf{t}}) \in
\mathrm{bezierMseFeasibleSet}\, m\, \tilde{n}\, X\, a\, b$ with $\tilde{\delta} > 0$, the
infimum empirical MSE over `bezierRestrictedMseFeasibleSet m n X a b` exceeds the MSE of
$(\tilde{\mathbf{p}}, \tilde{\mathbf{t}})$ by at most $(1 + \rho) \kappa / (4 n)$. -/
theorem sInf_bezierRestrictedMseFeasibleSet_le_bezierMseObj_add {m : ℕ} [NeZero m]
    {X : Fin m → ℝ} {nTilde n : ℕ} {a b : ℝ}
    {pTilde : EuclideanSpace ℝ (Fin (nTilde + 1)) × EuclideanSpace ℝ (Fin (nTilde + 1))}
    {tTilde : Fin m → ℝ}
    (hqTilde : (pTilde, tTilde) ∈ bezierMseFeasibleSet m nTilde X a b)
    (hδ : 0 < infDerivIcc (bezierCoord nTilde pTilde.1))
    (hn : 1 ≤ n) :
    sInf ((fun q : (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) ×
          (Fin m → ℝ) ↦ bezierMseObj X n q.1.2 q.2) ''
        bezierRestrictedMseFeasibleSet m n X a b) ≤
      bezierMseObj X nTilde pTilde.2 tTilde +
        (1 + bezierPdfLipschitzRatio nTilde pTilde.1 pTilde.2) *
          bezierCurvatureBound nTilde pTilde.1 pTilde.2 / (4 * (n : ℝ)) := by
  have hpTilde := hqTilde.1
  have hX : ∀ j : Fin m, X j ∈ Set.Icc a b :=
    fun j ↦ (mem_Icc_and_eq_bezierParamInv_of_mem_bezierMseFeasibleSet hqTilde j).1
  have hcompat := abs_bezierMseObj_sub_le_bezierParamInv hpTilde hδ hn hX
  let p := (bernsteinSampleCoords nTilde n pTilde.1, bernsteinSampleCoords nTilde n pTilde.2)
  let t := fun j : Fin m ↦ bezierParamInv n p.1 (X j)
  have hgap := abs_bezierMseObj_sub_le hpTilde hδ hn
    (fun j ↦ bezierParamInv_mem_Icc (bernsteinSampleCoords_mem_bezierValidSet hpTilde hn) (hX j))
    (fun j ↦ (hqTilde.2 j).1)
    (fun j ↦ bezierCoord_bezierParamInv (bernsteinSampleCoords_mem_bezierValidSet hpTilde hn)
      (hX j))
    (fun j ↦ (hqTilde.2 j).2)
  have hbdd : BddBelow ((fun q : (EuclideanSpace ℝ (Fin (n + 1)) ×
        EuclideanSpace ℝ (Fin (n + 1))) × (Fin m → ℝ) ↦ bezierMseObj X n q.1.2 q.2) ''
      bezierRestrictedMseFeasibleSet m n X a b) :=
    ⟨0, by rintro _ ⟨q, _, rfl⟩; exact bezierMseObj_nonneg X n q.1.2 q.2⟩
  linarith [(abs_le.mp hgap).2, csInf_le hbdd ⟨(p, t), hcompat.1, rfl⟩]

end FittingProblemsAndMseBound

end Papers.arxiv_2606_23841
