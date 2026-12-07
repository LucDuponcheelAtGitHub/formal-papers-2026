module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joan Hernández, Joan Mateu, Laura Prat,
   "Uniform $L^2$-bounds for the $n$-th Calderón commutator on Lipschitz graphs",
   arXiv:2610.20489, https://arxiv.org/abs/2610.20489. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_20489.ComplexFamily

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Contour Integral Representation of Calderón Commutators

This module formalizes the contour integration machinery of Section 5 and Section 2.2 of
Hernández, Mateu, and Prat (`arXiv:2610.20489v3`):

* Piecewise $C^1$ closed contours $\Gamma \subset \mathbb{C} \setminus [-1, 1]$ and positively
  oriented Jordan curves enclosing $[-1, 1]$, together with the polynomial Cauchy formula
  $(2\pi i)^{-1} \int_\Gamma \frac{\lambda^n}{\lambda - q}\,d\lambda = q^n$ for $q \in [-1, 1]$.
* **Lemma 8** (`lem:coef`): for any positively oriented piecewise $C^1$ Jordan curve
  $\Gamma \subset \mathbb{C} \setminus [-1, 1]$ enclosing $[-1, 1]$ and any
  $f, g \in C_c^\infty(\mathbb{R})$,
  $$t_n(f, g) = \frac{1}{2\pi i} \int_\Gamma \lambda^n r_\lambda(f, g)\,d\lambda.$$
* Circle contour $\Gamma_\rho(t) = \rho e^{it}$ ($\rho > 1$) and the initial $L^2$ bilinear
  estimate $\|t_n(f, g)\| \le 2^{n+1} C_1 \|f\|_2 \|g\|_2$ on $C_c^\infty(\mathbb{R})$
  (Section 2.2).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2610_20489

/-! ### 1. Piecewise $C^1$ Contours and Cauchy Formula for $\lambda^n / (\lambda - q)$ -/

/-- A $C^1$ parameterized curve segment $\gamma : [a, b] \to \mathbb{C}$ with explicit derivative
$\gamma'$. -/
structure SmoothCurvePiece where
  /-- Left endpoint of the parameter interval. -/
  a : ℝ
  /-- Right endpoint of the parameter interval. -/
  b : ℝ
  hab : a ≤ b
  /-- Parameterization $\gamma : [a, b] \to \mathbb{C}$. -/
  γ : ℝ → ℂ
  /-- Derivative $\gamma' : [a, b] \to \mathbb{C}$ along the piece. -/
  γ' : ℝ → ℂ
  hasDeriv : ∀ t ∈ Set.Icc a b, HasDerivAt γ (γ' t) t
  contDeriv : ContinuousOn γ' (Set.Icc a b)

theorem SmoothCurvePiece.continuousOn (p : SmoothCurvePiece) :
    ContinuousOn p.γ (Set.Icc p.a p.b) :=
  fun t ht ↦ (p.hasDeriv t ht).continuousAt.continuousWithinAt

/-- Adjacent concatenation condition for a chain of smooth curve pieces. -/
@[expose] def IsChain : List SmoothCurvePiece → Prop
  | [] | [_] => True
  | p :: q :: rest => p.γ p.b = q.γ q.a ∧ IsChain (q :: rest)

@[simp] theorem IsChain_nil : IsChain [] = True := rfl
@[simp] theorem IsChain_singleton (p : SmoothCurvePiece) : IsChain [p] = True := rfl
@[simp] theorem IsChain_cons_cons (p q : SmoothCurvePiece) (rest : List SmoothCurvePiece) :
    IsChain (p :: q :: rest) = (p.γ p.b = q.γ q.a ∧ IsChain (q :: rest)) := rfl

/-- Continuous concatenation and closure condition for a closed chain of smooth curve pieces. -/
@[expose] def IsClosedChain : List SmoothCurvePiece → Prop
  | [] => True
  | p :: rest => IsChain (p :: rest) ∧ (rest.getLastD p).γ (rest.getLastD p).b = p.γ p.a

@[simp] theorem IsClosedChain_nil : IsClosedChain [] = True := rfl
@[simp] theorem IsClosedChain_cons (p : SmoothCurvePiece) (rest : List SmoothCurvePiece) :
    IsClosedChain (p :: rest) =
      (IsChain (p :: rest) ∧ (rest.getLastD p).γ (rest.getLastD p).b = p.γ p.a) := rfl

/-- Telescoping sum of endpoint differences along a chain of smooth pieces. -/
theorem IsChain.sum_sub_eq {ps : List SmoothCurvePiece} (hc : IsChain ps) (H : ℂ → ℂ) :
    match ps with
    | [] => True
    | p :: rest => (ps.map fun r ↦ H (r.γ r.b) - H (r.γ r.a)).sum =
        H ((rest.getLastD p).γ (rest.getLastD p).b) - H (p.γ p.a) := by
  induction ps with
  | nil => trivial
  | cons p rest ih =>
    cases rest with
    | nil => simp [List.getLastD]
    | cons q tail =>
      rcases hc with ⟨hpq, hrest⟩
      have ih_val := ih hrest
      simp only [List.map_cons, List.sum_cons] at ih_val ⊢
      rw [ih_val, hpq, List.getLastD]
      cases tail <;> simp [List.getLastD]

/-- Telescoping sum of endpoint differences along a closed chain of smooth pieces. -/
theorem IsClosedChain.sum_sub_eq_zero {ps : List SmoothCurvePiece} (hcl : IsClosedChain ps)
    (H : ℂ → ℂ) :
    (ps.map fun p ↦ H (p.γ p.b) - H (p.γ p.a)).sum = 0 := by
  cases ps with
  | nil => simp
  | cons p rest =>
    rcases hcl with ⟨hc, hclose⟩
    have h1 := hc.sum_sub_eq H
    dsimp only at h1
    rw [h1, hclose, sub_self]

/-- A closed piecewise $C^1$ contour in $\mathbb{C}$. -/
structure PiecewiseC1Contour where
  /-- Ordered list of $C^1$ curve segments forming the contour. -/
  pieces : List SmoothCurvePiece
  closed : IsClosedChain pieces

/-- Image set (trace) of a piecewise $C^1$ contour. -/
@[expose] def PiecewiseC1Contour.carrier (Γ : PiecewiseC1Contour) : Set ℂ :=
  {z : ℂ | ∃ p ∈ Γ.pieces, ∃ t ∈ Set.Icc p.a p.b, p.γ t = z}

/-- Complex contour integral $\int_\Gamma F(\lambda)\,d\lambda$. -/
@[expose] noncomputable def contourIntegral (Γ : PiecewiseC1Contour) (F : ℂ → ℂ) : ℂ :=
  (Γ.pieces.map fun p ↦ ∫ t in p.a..p.b, F (p.γ t) * p.γ' t).sum

theorem contourIntegral_def (Γ : PiecewiseC1Contour) (F : ℂ → ℂ) :
    contourIntegral Γ F = (Γ.pieces.map fun p ↦ ∫ t in p.a..p.b, F (p.γ t) * p.γ' t).sum := rfl

/-- Arclength integral $\int_\Gamma G(\lambda)\,|d\lambda|$. -/
@[expose] noncomputable def contourArcIntegral (Γ : PiecewiseC1Contour) (G : ℂ → ℝ) : ℝ :=
  (Γ.pieces.map fun p ↦ ∫ t in p.a..p.b, G (p.γ t) * ‖p.γ' t‖).sum

theorem contourArcIntegral_def (Γ : PiecewiseC1Contour) (G : ℂ → ℝ) :
    contourArcIntegral Γ G =
      (Γ.pieces.map fun p ↦ ∫ t in p.a..p.b, G (p.γ t) * ‖p.γ' t‖).sum := rfl

/-- Supremum slope bound $M_\Gamma = \sup_{\lambda \in \Gamma} M(\lambda)$ (Section 5, line 782). -/
noncomputable def contourLipBound (Γ : PiecewiseC1Contour) : ℝ :=
  sSup (graphLipBound '' Γ.carrier)

/-- Triangle inequality $\|\int_\Gamma F(\lambda)\,d\lambda\| \le
\int_\Gamma \|F(\lambda)\|\,|d\lambda|$. -/
theorem norm_contourIntegral_le (Γ : PiecewiseC1Contour) (F : ℂ → ℂ) :
    ‖contourIntegral Γ F‖ ≤ contourArcIntegral Γ (fun z ↦ ‖F z‖) := by
  simp only [contourIntegral, contourArcIntegral]
  induction Γ.pieces with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons]
    refine (norm_add_le _ _).trans (add_le_add ?_ ih)
    calc ‖∫ t in p.a..p.b, F (p.γ t) * p.γ' t‖
        ≤ ∫ t in p.a..p.b, ‖F (p.γ t) * p.γ' t‖ :=
          intervalIntegral.norm_integral_le_integral_norm p.hab
      _ = ∫ t in p.a..p.b, ‖F (p.γ t)‖ * ‖p.γ' t‖ :=
          intervalIntegral.integral_congr fun t _ ↦ norm_mul _ _

/-- Fundamental theorem of calculus on a closed piecewise $C^1$ contour: if
$H : \mathbb{C} \to \mathbb{C}$ is entire with continuous derivative $H'$, then
$\int_\Gamma H'(\lambda)\,d\lambda = 0$. -/
theorem contourIntegral_deriv_eq_zero (Γ : PiecewiseC1Contour) {H H' : ℂ → ℂ}
    (hH : ∀ z : ℂ, HasDerivAt H (H' z) z) (hH' : Continuous H') :
    contourIntegral Γ H' = 0 := by
  simp only [contourIntegral]
  have hpiece : (Γ.pieces.map fun p ↦ ∫ t in p.a..p.b, H' (p.γ t) * p.γ' t) =
      (Γ.pieces.map fun p ↦ H (p.γ p.b) - H (p.γ p.a)) := by
    refine List.map_congr_left fun p _ ↦ ?_
    have hd : ∀ t ∈ Set.uIcc p.a p.b, HasDerivAt (H ∘ p.γ) (H' (p.γ t) * p.γ' t) t := by
      intro t ht
      rw [Set.uIcc_of_le p.hab] at ht
      exact (hH (p.γ t)).comp t (p.hasDeriv t ht)
    have hint : IntervalIntegrable (fun t : ℝ ↦ H' (p.γ t) * p.γ' t) volume p.a p.b := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le p.hab]
      exact ((hH'.comp_continuousOn p.continuousOn).mul p.contDeriv).integrableOn_Icc
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  rw [hpiece]
  exact Γ.closed.sum_sub_eq_zero H

/-- Vanishing of $\int_\Gamma \lambda^j\,d\lambda$ for every $j \in \mathbb{N}$ on any closed
piecewise $C^1$ contour $\Gamma$. -/
theorem contourIntegral_pow_eq_zero (Γ : PiecewiseC1Contour) (j : ℕ) :
    contourIntegral Γ (fun lam : ℂ ↦ lam ^ j) = 0 := by
  let H : ℂ → ℂ := fun lam ↦ lam ^ (j + 1) / ((j + 1 : ℕ) : ℂ)
  refine contourIntegral_deriv_eq_zero Γ (H := H) ?_ (continuous_id.pow j)
  intro z
  have hpow : HasDerivAt (fun w : ℂ ↦ w ^ (j + 1)) (((j + 1 : ℕ) : ℂ) * z ^ j) z := by
    induction j with
    | zero => simpa using hasDerivAt_id' z
    | succ m ihm =>
      have hmul := ihm.mul (hasDerivAt_id' z)
      refine hmul.congr_deriv ?_
      push_cast; ring
  have hj1 : ((j + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
  refine (hpow.div_const ((j + 1 : ℕ) : ℂ)).congr_deriv ?_
  field_simp [hj1]

/-- Simple closed (Jordan) property for a piecewise $C^1$ contour. -/
@[expose] def IsJordanContour (Γ : PiecewiseC1Contour) : Prop :=
  Γ.pieces ≠ [] ∧
  (∀ p ∈ Γ.pieces, ∀ t₁ ∈ Set.Icc p.a p.b, ∀ t₂ ∈ Set.Icc p.a p.b,
    p.γ t₁ = p.γ t₂ → t₁ = t₂ ∨ (t₁ = p.a ∧ t₂ = p.b) ∨ (t₁ = p.b ∧ t₂ = p.a)) ∧
  (∀ i j (hi : i < Γ.pieces.length) (hj : j < Γ.pieces.length), i ≠ j →
    ∀ t₁ ∈ Set.Icc (Γ.pieces[i]).a (Γ.pieces[i]).b,
    ∀ t₂ ∈ Set.Icc (Γ.pieces[j]).a (Γ.pieces[j]).b,
    (Γ.pieces[i]).γ t₁ = (Γ.pieces[j]).γ t₂ →
      (t₁ = (Γ.pieces[i]).b ∧ t₂ = (Γ.pieces[j]).a) ∨
      (t₁ = (Γ.pieces[i]).a ∧ t₂ = (Γ.pieces[j]).b))

/-- Predicate stating that $\Gamma$ is a positively oriented piecewise $C^1$ Jordan curve
contained in $\mathbb{C} \setminus [-1, 1]$ with $[-1, 1]$ in its interior (Section 5,
Lemma 8 and Corollary 9). -/
@[expose] def IsPositivelyOrientedJordanEnclosingUnitSegment (Γ : PiecewiseC1Contour) : Prop :=
  IsJordanContour Γ ∧
  Disjoint Γ.carrier realUnitSegment ∧
  ∀ q ∈ Set.Icc (-1 : ℝ) 1,
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      contourIntegral Γ (fun lam : ℂ ↦ 1 / (lam - (q : ℂ))) = 1

/-- **Cauchy integral formula for $\lambda^n / (\lambda - q)$** on any positively oriented
piecewise $C^1$ Jordan contour enclosing $[-1, 1]$: for every $n \in \mathbb{N}$ and every
$q \in [-1, 1]$,
$$\frac{1}{2\pi i} \int_\Gamma \frac{\lambda^n}{\lambda - q}\,d\lambda = q^n.$$ -/
theorem cauchy_monomial_div_sub {Γ : PiecewiseC1Contour}
    (hΓ : IsPositivelyOrientedJordanEnclosingUnitSegment Γ) (n : ℕ) {q : ℝ}
    (hq : q ∈ Set.Icc (-1 : ℝ) 1) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      contourIntegral Γ (fun lam : ℂ ↦ lam ^ n / (lam - (q : ℂ))) = (q : ℂ) ^ n := by
  have hdecomp : ∀ lam : ℂ, lam ≠ (q : ℂ) →
      lam ^ n / (lam - (q : ℂ)) =
        (∑ j ∈ Finset.range n, (q : ℂ) ^ (n - 1 - j) * lam ^ j) +
          (q : ℂ) ^ n * (1 / (lam - (q : ℂ))) := by
    intro lam hne
    have hsub_ne : lam - (q : ℂ) ≠ 0 := sub_ne_zero.mpr hne
    have hgeom : (lam - (q : ℂ)) * (∑ j ∈ Finset.range n, (q : ℂ) ^ (n - 1 - j) * lam ^ j) =
        lam ^ n - (q : ℂ) ^ n := by
      have h1 := geom_sum₂_mul lam (q : ℂ) n
      have hsum_eq : (∑ j ∈ Finset.range n, lam ^ j * (q : ℂ) ^ (n - 1 - j)) =
          ∑ j ∈ Finset.range n, (q : ℂ) ^ (n - 1 - j) * lam ^ j :=
        Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [mul_comm, ← hsum_eq]
      exact h1
    rw [div_eq_iff hsub_ne]
    calc lam ^ n
        = (lam ^ n - (q : ℂ) ^ n) + (q : ℂ) ^ n := by ring
      _ = (lam - (q : ℂ)) * (∑ j ∈ Finset.range n, (q : ℂ) ^ (n - 1 - j) * lam ^ j) +
            (q : ℂ) ^ n := by rw [hgeom]
      _ = ((∑ j ∈ Finset.range n, (q : ℂ) ^ (n - 1 - j) * lam ^ j) +
            (q : ℂ) ^ n * (1 / (lam - (q : ℂ)))) * (lam - (q : ℂ)) := by
          field_simp [hsub_ne]
  have hcont_poly : ∀ (p : SmoothCurvePiece) (s : Finset ℕ),
      ContinuousOn (fun t : ℝ ↦ ∑ j ∈ s, (q : ℂ) ^ (n - 1 - j) * p.γ t ^ j)
        (Set.Icc p.a p.b) := by
    intro p s
    induction s using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | @insert a s' ha ihs =>
      simp_rw [Finset.sum_insert ha]
      exact (continuousOn_const.mul (p.continuousOn.pow a)).add ihs
  have hpoly_zero : contourIntegral Γ
      (fun lam : ℂ ↦ ∑ j ∈ Finset.range n, (q : ℂ) ^ (n - 1 - j) * lam ^ j) = 0 := by
    have hsum_swap : contourIntegral Γ
        (fun lam : ℂ ↦ ∑ j ∈ Finset.range n, (q : ℂ) ^ (n - 1 - j) * lam ^ j) =
        ∑ j ∈ Finset.range n, (q : ℂ) ^ (n - 1 - j) *
          contourIntegral Γ (fun lam : ℂ ↦ lam ^ j) := by
      simp only [contourIntegral]
      have hpiece_sum : ∀ (p : SmoothCurvePiece) (s : Finset ℕ),
          (∫ t in p.a..p.b,
            (∑ j ∈ s, (q : ℂ) ^ (n - 1 - j) * p.γ t ^ j) * p.γ' t) =
          ∑ j ∈ s, (q : ℂ) ^ (n - 1 - j) *
            ∫ t in p.a..p.b, p.γ t ^ j * p.γ' t := by
        intro p s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s' ha ihs =>
          simp_rw [Finset.sum_insert ha, add_mul]
          have ha_int : IntervalIntegrable
              (fun t : ℝ ↦ (q : ℂ) ^ (n - 1 - a) * p.γ t ^ a * p.γ' t) volume p.a p.b := by
            rw [intervalIntegrable_iff_integrableOn_Icc_of_le p.hab]
            exact ((continuousOn_const.mul (p.continuousOn.pow a)).mul
              p.contDeriv).integrableOn_Icc
          have hs_int : IntervalIntegrable
              (fun t : ℝ ↦ (∑ j ∈ s', (q : ℂ) ^ (n - 1 - j) * p.γ t ^ j) * p.γ' t)
              volume p.a p.b := by
            rw [intervalIntegrable_iff_integrableOn_Icc_of_le p.hab]
            exact ((hcont_poly p s').mul p.contDeriv).integrableOn_Icc
          rw [intervalIntegral.integral_add ha_int hs_int, ihs]
          congr 1
          have hmul : (fun t : ℝ ↦ (q : ℂ) ^ (n - 1 - a) * p.γ t ^ a * p.γ' t) =
              fun t : ℝ ↦ (q : ℂ) ^ (n - 1 - a) * (p.γ t ^ a * p.γ' t) := by
            ext t; ring
          rw [hmul, intervalIntegral.integral_const_mul]
      simp_rw [hpiece_sum _ (Finset.range n)]
      induction Γ.pieces with
      | nil => simp
      | cons p ps ih =>
        simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib, mul_add]
    rw [hsum_swap]
    simp [contourIntegral_pow_eq_zero]
  have hsplit : contourIntegral Γ (fun lam : ℂ ↦ lam ^ n / (lam - (q : ℂ))) =
      contourIntegral Γ (fun lam : ℂ ↦ ∑ j ∈ Finset.range n, (q : ℂ) ^ (n - 1 - j) * lam ^ j) +
      (q : ℂ) ^ n * contourIntegral Γ (fun lam : ℂ ↦ 1 / (lam - (q : ℂ))) := by
    simp only [contourIntegral]
    have hpiece : (Γ.pieces.map fun p ↦ ∫ t in p.a..p.b, (p.γ t ^ n / (p.γ t - (q : ℂ))) * p.γ' t) =
        (Γ.pieces.map fun p ↦
          (∫ t in p.a..p.b, (∑ j ∈ Finset.range n, (q : ℂ) ^ (n - 1 - j) * p.γ t ^ j) * p.γ' t) +
          (q : ℂ) ^ n * ∫ t in p.a..p.b, (1 / (p.γ t - (q : ℂ))) * p.γ' t) := by
      refine List.map_congr_left fun p hp ↦ ?_
      have hne_all : ∀ t ∈ Set.Icc p.a p.b, p.γ t ≠ (q : ℂ) := by
        intro t ht heq
        exact Set.disjoint_left.mp hΓ.2.1 ⟨p, hp, t, ht, rfl⟩ ⟨q, hq, heq.symm⟩
      have h1 : IntervalIntegrable (fun t : ℝ ↦
          (∑ j ∈ Finset.range n, (q : ℂ) ^ (n - 1 - j) * p.γ t ^ j) * p.γ' t) volume p.a p.b := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le p.hab]
        exact ((hcont_poly p (Finset.range n)).mul p.contDeriv).integrableOn_Icc
      have h2 : IntervalIntegrable (fun t : ℝ ↦
          (q : ℂ) ^ n * ((1 / (p.γ t - (q : ℂ))) * p.γ' t)) volume p.a p.b := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le p.hab]
        refine (continuousOn_const.mul ((continuousOn_const.div
          (p.continuousOn.sub continuousOn_const) fun t ht ↦ sub_ne_zero.mpr (hne_all t ht)).mul
          p.contDeriv)).integrableOn_Icc
      have hcongr_p : (∫ t in p.a..p.b, (p.γ t ^ n / (p.γ t - (q : ℂ))) * p.γ' t) =
          ∫ t in p.a..p.b,
            ((∑ j ∈ Finset.range n, (q : ℂ) ^ (n - 1 - j) * p.γ t ^ j) * p.γ' t +
              (q : ℂ) ^ n * ((1 / (p.γ t - (q : ℂ))) * p.γ' t)) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le p.hab] at ht
        rw [hdecomp (p.γ t) (hne_all t ht)]
        ring
      rw [hcongr_p, intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul]
    rw [hpiece]
    induction Γ.pieces with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, ih, mul_add]
      ring
  rw [hsplit, hpoly_zero, zero_add, mul_left_comm, hΓ.2.2 q hq, mul_one]

/-! ### 2. Lemma 8 (`lem:coef`): Contour Integral Recovery of $t_n(f, g)$ -/

/-- Minimum distance to $[-1, 1]$ and maximum speed along a $C^1$ piece
$\gamma : [a, b] \to \mathbb{C} \setminus [-1, 1]$. -/
theorem piece_exists_dist_and_speed_bounds {Γ : PiecewiseC1Contour}
    (hΓ : IsPositivelyOrientedJordanEnclosingUnitSegment Γ) {p : SmoothCurvePiece}
    (hp : p ∈ Γ.pieces) :
    ∃ (d_min M_speed : ℝ), 0 < d_min ∧ 0 ≤ M_speed ∧
      ∀ t ∈ Set.Icc p.a p.b,
        d_min ≤ unitSegmentDist (p.γ t) ∧ ‖p.γ' t‖ ≤ M_speed := by
  have hcont_dist : ContinuousOn (fun t : ℝ ↦ unitSegmentDist (p.γ t)) (Set.Icc p.a p.b) :=
    (Metric.continuous_infDist_pt realUnitSegment).comp_continuousOn p.continuousOn
  have hne : (Set.Icc p.a p.b).Nonempty := ⟨p.a, left_mem_Icc.mpr p.hab⟩
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne hcont_dist
  obtain ⟨t₁, ht₁, hmax⟩ := isCompact_Icc.exists_isMaxOn hne p.contDeriv.norm
  have hd₀ : 0 < unitSegmentDist (p.γ t₀) :=
    unitSegmentDist_pos fun hmem ↦ Set.disjoint_left.mp hΓ.2.1 ⟨p, hp, t₀, ht₀, rfl⟩ hmem
  refine ⟨unitSegmentDist (p.γ t₀), max ‖p.γ' t₁‖ 0, hd₀, le_max_right _ _, fun t ht ↦ ?_⟩
  exact ⟨hmin ht, (hmax ht).trans (le_max_left _ _)⟩

/-- Strong measurability of $t \mapsto r_{\gamma(t)}(f, g)$ on $[a, b]$ along any $C^1$ piece
$\gamma : [a, b] \to \mathbb{C} \setminus [-1, 1]$. -/
theorem aestronglyMeasurable_deformedBilinearForm_on_piece {A : ℝ → ℝ} (hA : LipschitzWith 1 A)
    {Γ : PiecewiseC1Contour} (hΓ : IsPositivelyOrientedJordanEnclosingUnitSegment Γ)
    {p : SmoothCurvePiece} (hp : p ∈ Γ.pieces)
    {f g : ℝ → ℂ} (hf : IsTestFunction f) (hg : IsTestFunction g) :
    AEStronglyMeasurable (fun t : ℝ ↦ deformedBilinearForm A (p.γ t) f g)
      (volume.restrict (Set.Icc p.a p.b)) := by
  obtain ⟨c, R, _, _, hsupp, hdiff⟩ := exists_antisymm_diff_bound hf hg
  obtain ⟨d_min, _, hd_min, _, hbounds⟩ := piece_exists_dist_and_speed_bounds hΓ hp
  let S : Set (ℝ × ℝ) := Set.Icc (-R) R ×ˢ Set.Icc (-R) R
  have hS_meas : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hS_fin : (volume.prod volume) S < ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top
  have hae_ne : ∀ᵐ q : ℝ × ℝ ∂(volume.prod volume), q.1 ≠ q.2 := by
    have hmeas : MeasurableSet {q : ℝ × ℝ | q.1 ≠ q.2} :=
      (isOpen_ne_fun continuous_fst continuous_snd).measurableSet
    rw [Measure.ae_prod_iff_ae_ae hmeas]
    exact Filter.Eventually.of_forall fun x ↦ (Measure.ae_ne volume x).mono fun _ hy ↦ hy.symm
  let D : ℝ × ℝ → ℂ := fun q ↦ f q.2 * g q.1 - f q.1 * g q.2
  have hD_cont : Continuous D :=
    ((hf.1.continuous.comp continuous_snd).mul (hg.1.continuous.comp continuous_fst)).sub
      ((hf.1.continuous.comp continuous_fst).mul (hg.1.continuous.comp continuous_snd))
  let μt : Measure ℝ := volume.restrict (Set.Icc p.a p.b)
  have hμt_fin : IsFiniteMeasure μt := ⟨by simp [μt, Real.volume_Icc]⟩
  let Ψ : ℝ × (ℝ × ℝ) → ℂ := fun z ↦
    deformedCauchyKernel A (p.γ z.1) z.2.1 z.2.2 * D z.2
  have hΨ_meas : AEStronglyMeasurable Ψ (μt.prod (volume.prod volume)) := by
    have hγ_ae : AEStronglyMeasurable p.γ μt :=
      p.continuousOn.aestronglyMeasurable measurableSet_Icc
    have hdiag : MeasurableSet {z : ℝ × (ℝ × ℝ) | z.2.1 = z.2.2} :=
      (isClosed_eq (continuous_fst.comp continuous_snd)
        (continuous_snd.comp continuous_snd)).measurableSet
    have hK_m : AEStronglyMeasurable
        (fun z : ℝ × (ℝ × ℝ) ↦ deformedCauchyKernel A (p.γ z.1) z.2.1 z.2.2)
        (μt.prod (volume.prod volume)) := by
      change AEStronglyMeasurable (fun z : ℝ × (ℝ × ℝ) ↦
        if z.2.1 = z.2.2 then (0 : ℂ)
        else 1 / (deformedCurve A (p.γ z.1) z.2.1 - deformedCurve A (p.γ z.1) z.2.2))
        (μt.prod (volume.prod volume))
      refine (aestronglyMeasurable_const (b := (0 : ℂ))
        (μ := (μt.prod (volume.prod volume)).restrict {z : ℝ × (ℝ × ℝ) | z.2.1 = z.2.2})
        ).piecewise hdiag.nullMeasurableSet ?_
      have hden : AEStronglyMeasurable (fun z : ℝ × (ℝ × ℝ) ↦
          deformedCurve A (p.γ z.1) z.2.1 - deformedCurve A (p.γ z.1) z.2.2)
          (μt.prod (volume.prod volume)) := by
        have h1 : AEStronglyMeasurable (fun z : ℝ × (ℝ × ℝ) ↦ p.γ z.1 * (z.2.1 : ℂ))
            (μt.prod (volume.prod volume)) :=
          hγ_ae.comp_fst.mul
            (Complex.continuous_ofReal.comp
              (continuous_fst.comp
                (continuous_snd : Continuous fun z : ℝ × (ℝ × ℝ) ↦ z.2))).aestronglyMeasurable
        have h2 : AEStronglyMeasurable (fun z : ℝ × (ℝ × ℝ) ↦ (A z.2.1 : ℂ))
            (μt.prod (volume.prod volume)) :=
          (Complex.continuous_ofReal.comp (hA.continuous.comp
            (continuous_fst.comp
              (continuous_snd : Continuous fun z : ℝ × (ℝ × ℝ) ↦ z.2)))).aestronglyMeasurable
        have h3 : AEStronglyMeasurable (fun z : ℝ × (ℝ × ℝ) ↦ p.γ z.1 * (z.2.2 : ℂ))
            (μt.prod (volume.prod volume)) :=
          hγ_ae.comp_fst.mul
            (Complex.continuous_ofReal.comp
              (continuous_snd.comp
                (continuous_snd : Continuous fun z : ℝ × (ℝ × ℝ) ↦ z.2))).aestronglyMeasurable
        have h4 : AEStronglyMeasurable (fun z : ℝ × (ℝ × ℝ) ↦ (A z.2.2 : ℂ))
            (μt.prod (volume.prod volume)) :=
          (Complex.continuous_ofReal.comp (hA.continuous.comp
            (continuous_snd.comp
              (continuous_snd : Continuous fun z : ℝ × (ℝ × ℝ) ↦ z.2)))).aestronglyMeasurable
        exact (h1.sub h2).sub (h3.sub h4)
      exact ((measurable_const.div measurable_id).comp_aemeasurable
        hden.aemeasurable).aestronglyMeasurable.restrict
    exact hK_m.mul (hD_cont.comp continuous_snd).aestronglyMeasurable
  have hdom_int : Integrable (fun z : ℝ × (ℝ × ℝ) ↦ (1 : ℝ) * (S.indicator (fun _ ↦ c / d_min) z.2))
      (μt.prod (volume.prod volume)) := by
    have h1_int : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μt :=
      integrableOn_const (by simp [Real.volume_Icc])
    exact h1_int.mul_prod
      ((integrableOn_const (C := c / d_min) hS_fin.ne).integrable_indicator hS_meas)
  have hΨ_int : Integrable Ψ (μt.prod (volume.prod volume)) := by
    refine hdom_int.mono' hΨ_meas ?_
    have hae_t : ∀ᵐ z : ℝ × (ℝ × ℝ) ∂(μt.prod (volume.prod volume)),
        z.1 ∈ Set.Icc p.a p.b ∧ z.2.1 ≠ z.2.2 := by
      have hfst : ∀ᵐ z : ℝ × (ℝ × ℝ) ∂(μt.prod (volume.prod volume)),
          z.1 ∈ Set.Icc p.a p.b := by
        rw [Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_fst)]
        exact (ae_restrict_mem measurableSet_Icc).mono fun _ ht ↦
          Filter.Eventually.of_forall fun _ ↦ ht
      refine hfst.and ?_
      change ∀ᵐ z : ℝ × (ℝ × ℝ) ∂(μt.prod (volume.prod volume)),
        z.2 ∈ {y : ℝ × ℝ | y.1 ≠ y.2}
      rw [Measure.ae_prod_iff_ae_ae
        ((isOpen_ne_fun continuous_fst continuous_snd).measurableSet.preimage measurable_snd)]
      exact Filter.Eventually.of_forall fun _ ↦ hae_ne
    filter_upwards [hae_t] with ⟨t, ⟨x, y⟩⟩ ⟨ht_icc, hxy⟩
    obtain ⟨hd_le, _⟩ := hbounds t ht_icc
    have hγt_not : p.γ t ∉ realUnitSegment :=
      fun hmem ↦ Set.disjoint_left.mp hΓ.2.1 ⟨p, hp, t, ht_icc, rfl⟩ hmem
    dsimp only [Ψ]
    by_cases hqS : (x, y) ∈ S
    · rw [indicator_of_mem hqS, one_mul, norm_mul]
      have habs : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
      have hK_le' : ‖deformedCauchyKernel A (p.γ t) x y‖ ≤ 1 / (d_min * |x - y|) :=
        (norm_deformedCauchyKernel_le hA hγt_not hxy).trans
          (div_le_div_of_nonneg_left zero_le_one (mul_pos hd_min habs)
            (mul_le_mul_of_nonneg_right hd_le habs.le))
      calc ‖deformedCauchyKernel A (p.γ t) x y‖ * ‖D (x, y)‖
          ≤ (1 / (d_min * |x - y|)) * (c * |x - y|) :=
            mul_le_mul hK_le' (hdiff x y) (norm_nonneg _) (by positivity)
        _ = c / d_min := by field_simp [hd_min.ne', habs.ne']
    · rw [indicator_of_notMem hqS, mul_zero, norm_mul]
      have hout : R < |x| ∨ R < |y| := by
        simp only [S, mem_prod, mem_Icc] at hqS
        by_contra hnot; push Not at hnot
        exact hqS ⟨⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩,
          ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩⟩
      simp [D, hsupp x y hout]
  exact hΨ_int.integral_prod_left.aestronglyMeasurable.const_mul (1 / 2 : ℂ)

/-- **Lemma 8 (`lem:coef`)**: Let $\Gamma \subset \mathbb{C} \setminus [-1, 1]$ be a positively
oriented piecewise $C^1$ Jordan curve with $[-1, 1]$ in its interior. Then for every $n \ge 1$,
every $1$-Lipschitz function $A : \mathbb{R} \to \mathbb{R}$, and all
$f, g \in C_c^\infty(\mathbb{R})$,
$$
t_n(f, g) = \frac{1}{2\pi i} \int_\Gamma \lambda^n r_\lambda(f, g)\,d\lambda.
$$ -/
theorem calderonBilinearForm_eq_contourIntegral {A : ℝ → ℝ} (hA : LipschitzWith 1 A)
    {Γ : PiecewiseC1Contour} (hΓ : IsPositivelyOrientedJordanEnclosingUnitSegment Γ)
    {n : ℕ} (_hn : 1 ≤ n) {f g : ℝ → ℂ} (hf : IsTestFunction f) (hg : IsTestFunction g) :
    calderonBilinearForm A n f g =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        contourIntegral Γ (fun lam : ℂ ↦ lam ^ n * deformedBilinearForm A lam f g) := by
  obtain ⟨c, R, _, _, hsupp, hdiff⟩ := exists_antisymm_diff_bound hf hg
  let S : Set (ℝ × ℝ) := Set.Icc (-R) R ×ˢ Set.Icc (-R) R
  have hS_meas : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hS_fin : (volume.prod volume) S < ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top
  have hae_ne : ∀ᵐ q : ℝ × ℝ ∂(volume.prod volume), q.1 ≠ q.2 := by
    have hmeas : MeasurableSet {q : ℝ × ℝ | q.1 ≠ q.2} :=
      (isOpen_ne_fun continuous_fst continuous_snd).measurableSet
    rw [Measure.ae_prod_iff_ae_ae hmeas]
    exact Filter.Eventually.of_forall fun x ↦ (Measure.ae_ne volume x).mono fun _ hy ↦ hy.symm
  let D : ℝ × ℝ → ℂ := fun q ↦ f q.2 * g q.1 - f q.1 * g q.2
  have hD_cont : Continuous D :=
    ((hf.1.continuous.comp continuous_snd).mul (hg.1.continuous.comp continuous_fst)).sub
      ((hf.1.continuous.comp continuous_fst).mul (hg.1.continuous.comp continuous_snd))
  have hpiece_integrable : ∀ p ∈ Γ.pieces,
      Integrable (fun q : ℝ × ℝ ↦ ∫ t in Set.Ioc p.a p.b,
        (p.γ t ^ n * p.γ' t) * (deformedCauchyKernel A (p.γ t) q.1 q.2 * D q))
        (volume.prod volume) ∧
      (∫ t in p.a..p.b, (p.γ t ^ n * deformedBilinearForm A (p.γ t) f g) * p.γ' t) =
      (1 / 2 : ℂ) * ∫ q : ℝ × ℝ,
        (∫ t in Set.Ioc p.a p.b,
          (p.γ t ^ n * p.γ' t) * (deformedCauchyKernel A (p.γ t) q.1 q.2 * D q))
        ∂(volume.prod volume) := by
    intro p hp
    obtain ⟨d_min, M_sp, hd_min, _, hbounds⟩ := piece_exists_dist_and_speed_bounds hΓ hp
    obtain ⟨t₂, _, hmax_norm⟩ := isCompact_Icc.exists_isMaxOn
      (⟨p.a, left_mem_Icc.mpr p.hab⟩ : (Set.Icc p.a p.b).Nonempty)
      (p.continuousOn.norm.pow n)
    let M_pow : ℝ := max (‖p.γ t₂‖ ^ n) 0
    let C_dom : ℝ := (M_pow * M_sp * c) / d_min
    let μt : Measure ℝ := volume.restrict (Set.Ioc p.a p.b)
    have hμt_fin : IsFiniteMeasure μt := ⟨by simp [μt, Real.volume_Ioc]⟩
    let Φ : ℝ × (ℝ × ℝ) → ℂ := fun z ↦
      (p.γ z.1 ^ n * p.γ' z.1) * (deformedCauchyKernel A (p.γ z.1) z.2.1 z.2.2 * D z.2)
    have hΦ_meas : AEStronglyMeasurable Φ (μt.prod (volume.prod volume)) := by
      have hγ_m : AEStronglyMeasurable (fun z : ℝ × (ℝ × ℝ) ↦ p.γ z.1 ^ n * p.γ' z.1)
          (μt.prod (volume.prod volume)) :=
        (((p.continuousOn.pow n).mul p.contDeriv).aestronglyMeasurable
          measurableSet_Icc |>.mono_set Ioc_subset_Icc_self).comp_fst
      have hK_m : AEStronglyMeasurable
          (fun z : ℝ × (ℝ × ℝ) ↦ deformedCauchyKernel A (p.γ z.1) z.2.1 z.2.2)
          (μt.prod (volume.prod volume)) := by
        have hγ_ae : AEStronglyMeasurable p.γ μt :=
          (p.continuousOn.aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self
        have hdiag : MeasurableSet {z : ℝ × (ℝ × ℝ) | z.2.1 = z.2.2} :=
          (isClosed_eq (continuous_fst.comp continuous_snd)
            (continuous_snd.comp continuous_snd)).measurableSet
        change AEStronglyMeasurable (fun z : ℝ × (ℝ × ℝ) ↦
          if z.2.1 = z.2.2 then (0 : ℂ)
          else 1 / (deformedCurve A (p.γ z.1) z.2.1 - deformedCurve A (p.γ z.1) z.2.2))
          (μt.prod (volume.prod volume))
        refine (aestronglyMeasurable_const (b := (0 : ℂ))
          (μ := (μt.prod (volume.prod volume)).restrict {z : ℝ × (ℝ × ℝ) | z.2.1 = z.2.2})
          ).piecewise hdiag.nullMeasurableSet ?_
        have hden : AEStronglyMeasurable (fun z : ℝ × (ℝ × ℝ) ↦
            deformedCurve A (p.γ z.1) z.2.1 - deformedCurve A (p.γ z.1) z.2.2)
            (μt.prod (volume.prod volume)) := by
          have h1 : AEStronglyMeasurable (fun z : ℝ × (ℝ × ℝ) ↦ p.γ z.1 * (z.2.1 : ℂ))
              (μt.prod (volume.prod volume)) :=
            hγ_ae.comp_fst.mul
              (Complex.continuous_ofReal.comp
                (continuous_fst.comp
                  (continuous_snd : Continuous fun z : ℝ × (ℝ × ℝ) ↦ z.2))).aestronglyMeasurable
          have h2 : AEStronglyMeasurable (fun z : ℝ × (ℝ × ℝ) ↦ (A z.2.1 : ℂ))
              (μt.prod (volume.prod volume)) :=
            (Complex.continuous_ofReal.comp (hA.continuous.comp
              (continuous_fst.comp
                (continuous_snd : Continuous fun z : ℝ × (ℝ × ℝ) ↦ z.2)))).aestronglyMeasurable
          have h3 : AEStronglyMeasurable (fun z : ℝ × (ℝ × ℝ) ↦ p.γ z.1 * (z.2.2 : ℂ))
              (μt.prod (volume.prod volume)) :=
            hγ_ae.comp_fst.mul
              (Complex.continuous_ofReal.comp
                (continuous_snd.comp
                  (continuous_snd : Continuous fun z : ℝ × (ℝ × ℝ) ↦ z.2))).aestronglyMeasurable
          have h4 : AEStronglyMeasurable (fun z : ℝ × (ℝ × ℝ) ↦ (A z.2.2 : ℂ))
              (μt.prod (volume.prod volume)) :=
            (Complex.continuous_ofReal.comp (hA.continuous.comp
              (continuous_snd.comp
                (continuous_snd : Continuous fun z : ℝ × (ℝ × ℝ) ↦ z.2)))).aestronglyMeasurable
          exact (h1.sub h2).sub (h3.sub h4)
        exact ((measurable_const.div measurable_id).comp_aemeasurable
          hden.aemeasurable).aestronglyMeasurable.restrict
      exact hγ_m.mul (hK_m.mul (hD_cont.comp continuous_snd).aestronglyMeasurable)
    have hdom_int : Integrable (fun z : ℝ × (ℝ × ℝ) ↦ (1 : ℝ) * (S.indicator (fun _ ↦ C_dom) z.2))
        (μt.prod (volume.prod volume)) := by
      have h1_int : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μt :=
        integrableOn_const (by simp [Real.volume_Ioc])
      exact h1_int.mul_prod
        ((integrableOn_const (C := C_dom) hS_fin.ne).integrable_indicator hS_meas)
    have hΦ_int : Integrable Φ (μt.prod (volume.prod volume)) := by
      refine hdom_int.mono' hΦ_meas ?_
      have hae_t : ∀ᵐ z : ℝ × (ℝ × ℝ) ∂(μt.prod (volume.prod volume)),
          z.1 ∈ Set.Ioc p.a p.b ∧ z.2.1 ≠ z.2.2 := by
        have hfst_ioc : ∀ᵐ z : ℝ × (ℝ × ℝ) ∂(μt.prod (volume.prod volume)),
            z.1 ∈ Set.Ioc p.a p.b := by
          rw [Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_fst)]
          exact (ae_restrict_mem measurableSet_Ioc).mono fun _ ht ↦
            Filter.Eventually.of_forall fun _ ↦ ht
        refine hfst_ioc.and ?_
        change ∀ᵐ z : ℝ × (ℝ × ℝ) ∂(μt.prod (volume.prod volume)),
          z.2 ∈ {y : ℝ × ℝ | y.1 ≠ y.2}
        rw [Measure.ae_prod_iff_ae_ae
          ((isOpen_ne_fun continuous_fst continuous_snd).measurableSet.preimage measurable_snd)]
        exact Filter.Eventually.of_forall fun _ ↦ hae_ne
      filter_upwards [hae_t] with ⟨t, ⟨x, y⟩⟩ ⟨ht_ioc, hxy⟩
      have ht_icc : t ∈ Set.Icc p.a p.b := Ioc_subset_Icc_self ht_ioc
      obtain ⟨hd_le, hsp_le⟩ := hbounds t ht_icc
      have hp_le : ‖p.γ t‖ ^ n ≤ M_pow := (hmax_norm ht_icc).trans (le_max_left _ _)
      have hM_pow_nn : 0 ≤ M_pow := le_max_right _ _
      have hγt_not : p.γ t ∉ realUnitSegment :=
        fun hmem ↦ Set.disjoint_left.mp hΓ.2.1 ⟨p, hp, t, ht_icc, rfl⟩ hmem
      dsimp only [Φ]
      rw [norm_mul, norm_mul, norm_pow, norm_mul]
      by_cases hqS : (x, y) ∈ S
      · rw [indicator_of_mem hqS, one_mul]
        have habs : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
        have hK_le' : ‖deformedCauchyKernel A (p.γ t) x y‖ ≤ 1 / (d_min * |x - y|) :=
          (norm_deformedCauchyKernel_le hA hγt_not hxy).trans
            (div_le_div_of_nonneg_left zero_le_one (mul_pos hd_min habs)
              (mul_le_mul_of_nonneg_right hd_le habs.le))
        calc (‖p.γ t‖ ^ n * ‖p.γ' t‖) * (‖deformedCauchyKernel A (p.γ t) x y‖ * ‖D (x, y)‖)
            ≤ (M_pow * M_sp) * ((1 / (d_min * |x - y|)) * (c * |x - y|)) :=
              mul_le_mul (mul_le_mul hp_le hsp_le (norm_nonneg _) hM_pow_nn)
                (mul_le_mul hK_le' (hdiff x y) (norm_nonneg _) (by positivity))
                (by positivity) (by positivity)
          _ = C_dom := by
              dsimp only [C_dom]
              field_simp [hd_min.ne', habs.ne']
      · rw [indicator_of_notMem hqS, mul_zero]
        have hout : R < |x| ∨ R < |y| := by
          simp only [S, mem_prod, mem_Icc] at hqS
          by_contra hnot; push Not at hnot
          exact hqS ⟨⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩,
            ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩⟩
        simp [D, hsupp x y hout]
    refine ⟨hΦ_int.integral_prod_right, ?_⟩
    have hswap := MeasureTheory.integral_integral_swap (f := Function.curry Φ)
      (by simpa [Function.uncurry_curry] using hΦ_int)
    dsimp only [Function.curry] at hswap
    simp only [intervalIntegral.integral_of_le p.hab]
    have hLHS : (∫ t in Set.Ioc p.a p.b,
        (p.γ t ^ n * deformedBilinearForm A (p.γ t) f g) * p.γ' t) =
        (1 / 2 : ℂ) * ∫ t in Set.Ioc p.a p.b, ∫ q : ℝ × ℝ, Φ (t, q) ∂(volume.prod volume) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
      simp only [deformedBilinearForm_def, Φ, D]
      have hmul : (p.γ t ^ n * ((1 / 2 : ℂ) * ∫ q : ℝ × ℝ,
          deformedCauchyKernel A (p.γ t) q.1 q.2 * (f q.2 * g q.1 - f q.1 * g q.2)
          ∂(volume.prod volume))) * p.γ' t =
          (1 / 2 : ℂ) * ((p.γ t ^ n * p.γ' t) * ∫ q : ℝ × ℝ,
          deformedCauchyKernel A (p.γ t) q.1 q.2 * (f q.2 * g q.1 - f q.1 * g q.2)
          ∂(volume.prod volume)) := by ring
      rw [hmul, ← integral_const_mul]
    rw [hLHS, hswap]
  have hInt_list : ∀ ls : List SmoothCurvePiece,
      (∀ r ∈ ls, r ∈ Γ.pieces) →
      Integrable (fun q : ℝ × ℝ ↦
        (ls.map fun r ↦ ∫ t in r.a..r.b,
          (r.γ t ^ n * r.γ' t) * (deformedCauchyKernel A (r.γ t) q.1 q.2 * D q)).sum)
        (volume.prod volume) := by
    intro ls
    induction ls with
    | nil => intro _; simp
    | cons r rs ihr =>
      intro hsub_r
      obtain ⟨hInt_r, _⟩ := hpiece_integrable r (hsub_r r (List.mem_cons_self ..))
      have ihr_val := ihr fun s hs ↦ hsub_r s (List.mem_cons_of_mem _ hs)
      simp only [List.map_cons, List.sum_cons, intervalIntegral.integral_of_le r.hab]
      exact hInt_r.add ihr_val
  have hsum_pieces : ∀ ps : List SmoothCurvePiece,
      (∀ p ∈ ps, p ∈ Γ.pieces) →
      (ps.map fun p ↦ ∫ t in p.a..p.b,
        (p.γ t ^ n * deformedBilinearForm A (p.γ t) f g) * p.γ' t).sum =
      (1 / 2 : ℂ) * ∫ q : ℝ × ℝ,
        (ps.map fun p ↦ ∫ t in p.a..p.b,
          (p.γ t ^ n * p.γ' t) * (deformedCauchyKernel A (p.γ t) q.1 q.2 * D q)).sum
        ∂(volume.prod volume) := by
    intro ps
    induction ps with
    | nil => intro _; simp
    | cons p rest ih =>
      intro hsub
      obtain ⟨hInt_p, hEq_p⟩ := hpiece_integrable p (hsub p (List.mem_cons_self ..))
      have ih_val := ih fun r hr ↦ hsub r (List.mem_cons_of_mem _ hr)
      have hInt_rest := hInt_list rest fun r hr ↦ hsub r (List.mem_cons_of_mem _ hr)
      simp only [List.map_cons, List.sum_cons, hEq_p, ih_val, ← mul_add,
        intervalIntegral.integral_of_le p.hab]
      rw [← integral_add hInt_p hInt_rest]
  rw [calderonBilinearForm_def, contourIntegral, hsum_pieces Γ.pieces fun _ hp ↦ hp,
    mul_left_comm ((2 * (Real.pi : ℂ) * Complex.I)⁻¹)]
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hae_ne] with ⟨x, y⟩ hxy
  have hpull_D : (Γ.pieces.map fun p ↦ ∫ t in p.a..p.b,
      (p.γ t ^ n * p.γ' t) * (deformedCauchyKernel A (p.γ t) x y * D (x, y))).sum =
      (contourIntegral Γ (fun lam : ℂ ↦ lam ^ n * deformedCauchyKernel A lam x y)) * D (x, y) := by
    simp only [contourIntegral]
    have hmap_p : (Γ.pieces.map fun p ↦ ∫ t in p.a..p.b,
        (p.γ t ^ n * p.γ' t) * (deformedCauchyKernel A (p.γ t) x y * D (x, y))) =
        (Γ.pieces.map fun p ↦
          (∫ t in p.a..p.b, (p.γ t ^ n * deformedCauchyKernel A (p.γ t) x y) * p.γ' t) *
          D (x, y)) := by
      refine List.map_congr_left fun p _ ↦ ?_
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hmap_p]
    induction Γ.pieces with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, ih, add_mul]
  rw [hpull_D, ← mul_assoc]
  congr 1
  have hK_eq : ∀ lam : ℂ, lam ≠ (secantSlope A x y : ℂ) →
      lam ^ n * deformedCauchyKernel A lam x y =
        (lam ^ n / (lam - (secantSlope A x y : ℂ))) * ((x - y : ℝ) : ℂ)⁻¹ := by
    intro lam _
    have hxyn : ((x - y : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hxy)
    simp only [deformedCauchyKernel_def, ite_eq_right_of_eq_false _ _ (eq_false hxy),
      deformedCurve_sub_eq A lam hxy]
    field_simp [hxyn]
  have hcongr_c : contourIntegral Γ (fun lam : ℂ ↦ lam ^ n * deformedCauchyKernel A lam x y) =
      (contourIntegral Γ (fun lam : ℂ ↦ lam ^ n / (lam - (secantSlope A x y : ℂ)))) *
        ((x - y : ℝ) : ℂ)⁻¹ := by
    simp only [contourIntegral]
    have hq_mem : secantSlope A x y ∈ Set.Icc (-1 : ℝ) 1 :=
      abs_le.mp (by simpa using abs_secantSlope_le hA x y)
    have hmap_c : (Γ.pieces.map fun p ↦
        ∫ t in p.a..p.b, (p.γ t ^ n * deformedCauchyKernel A (p.γ t) x y) * p.γ' t) =
        (Γ.pieces.map fun p ↦
          (∫ t in p.a..p.b, (p.γ t ^ n / (p.γ t - (secantSlope A x y : ℂ))) * p.γ' t) *
            ((x - y : ℝ) : ℂ)⁻¹) := by
      refine List.map_congr_left fun p hp ↦ ?_
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le p.hab] at ht
      have hne : p.γ t ≠ (secantSlope A x y : ℂ) := by
        intro heq
        exact Set.disjoint_left.mp hΓ.2.1 ⟨p, hp, t, ht, rfl⟩ ⟨secantSlope A x y, hq_mem, heq.symm⟩
      rw [hK_eq (p.γ t) hne]
      ring
    rw [hmap_c]
    induction Γ.pieces with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.sum_cons, ih, add_mul]
  have hq_mem : secantSlope A x y ∈ Set.Icc (-1 : ℝ) 1 :=
    abs_le.mp (by simpa using abs_secantSlope_le hA x y)
  rw [hcongr_c, ← mul_assoc, cauchy_monomial_div_sub hΓ n hq_mem, calderonKernel_def,
    div_eq_mul_inv]

/-! ### 3. Circle Contour and Initial $L^2$ Bilinear Bound (Section 2.2) -/

/-- Circle contour $\Gamma_\rho(t) = \rho e^{it}$ for $t \in [0, 2\pi]$. -/
@[expose] noncomputable def circleContour (ρ : ℝ) : PiecewiseC1Contour where
  pieces :=
    [{ a := 0
       b := 2 * Real.pi
       hab := by positivity
       γ := fun t ↦ (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
       γ' := fun t ↦ (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) * Complex.I
       hasDeriv := fun t _ ↦ by
         have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.I) Complex.I t := by
           simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := t)).mul_const Complex.I
         have h2 := (Complex.hasDerivAt_exp ((t : ℂ) * Complex.I)).comp t h1
         simpa [mul_assoc] using h2.const_mul (ρ : ℂ)
       contDeriv := by fun_prop }]
  closed := by
    simp [IsClosedChain, IsChain, List.getLastD, Complex.exp_two_pi_mul_I]

theorem circleContour_pieces (ρ : ℝ) :
    (circleContour ρ).pieces =
      [{ a := 0
         b := 2 * Real.pi
         hab := by positivity
         γ := fun t ↦ (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
         γ' := fun t ↦ (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) * Complex.I
         hasDeriv := fun t _ ↦ by
           have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.I) Complex.I t := by
             simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := t)).mul_const Complex.I
           have h2 := (Complex.hasDerivAt_exp ((t : ℂ) * Complex.I)).comp t h1
           simpa [mul_assoc] using h2.const_mul (ρ : ℂ)
         contDeriv := by fun_prop }] := rfl

/-- For every $\rho > 1$, `circleContour ρ` is a positively oriented piecewise $C^1$ Jordan
contour in $\mathbb{C} \setminus [-1, 1]$ enclosing $[-1, 1]$. -/
theorem circleContour_isPositivelyOrientedJordanEnclosingUnitSegment {ρ : ℝ} (hρ : 1 < ρ) :
    IsPositivelyOrientedJordanEnclosingUnitSegment (circleContour ρ) := by
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ
  refine ⟨⟨by simp [circleContour], ?_, ?_⟩, ?_, ?_⟩
  · intro p hp t₁ ht₁ t₂ ht₂ heq
    simp only [circleContour, List.mem_singleton] at hp
    subst hp
    dsimp only at ht₁ ht₂ heq
    rw [Set.mem_Icc] at ht₁ ht₂
    have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ_pos.ne'
    have hexp : Complex.exp ((t₁ : ℂ) * Complex.I) = Complex.exp ((t₂ : ℂ) * Complex.I) :=
      mul_left_cancel₀ hρc heq
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    rcases hexp with ⟨k, hk⟩
    have hreal : t₁ = t₂ + (k : ℝ) * (2 * Real.pi) := by
      have him := congrArg Complex.im hk
      simp at him
      linarith
    have hk_le : k ≤ 1 := by
      have : (k : ℝ) * (2 * Real.pi) ≤ 2 * Real.pi := by linarith [ht₁.2, ht₂.1]
      have h1 : (k : ℝ) ≤ 1 := by nlinarith [Real.pi_pos]
      exact Int.cast_le.mp (by exact_mod_cast h1)
    have hk_ge : -1 ≤ k := by
      have : -(2 * Real.pi) ≤ (k : ℝ) * (2 * Real.pi) := by linarith [ht₁.1, ht₂.2]
      have h1 : (-1 : ℝ) ≤ (k : ℝ) := by nlinarith [Real.pi_pos]
      exact Int.cast_le.mp (by exact_mod_cast h1)
    interval_cases k
    · right; left
      dsimp only
      simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hreal
      exact ⟨by linarith [ht₁.1, ht₂.2], by linarith [ht₁.1, ht₂.2]⟩
    · left
      simp only [Int.cast_zero, zero_mul, add_zero] at hreal
      exact hreal
    · right; right
      dsimp only
      simp only [Int.cast_one, one_mul] at hreal
      exact ⟨by linarith [ht₁.2, ht₂.1], by linarith [ht₁.2, ht₂.1]⟩
  · intro i j hi hj hij
    simp [circleContour] at hi hj
    omega
  · rw [Set.disjoint_left]
    rintro z ⟨p, hp, t, _, rfl⟩ ⟨a, ha, ha_eq⟩
    simp only [circleContour, List.mem_singleton] at hp
    subst hp
    dsimp only at ha_eq
    have hnorm : ‖(ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)‖ = ρ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have ha_norm : ‖(a : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact ha
    rw [← ha_eq] at hnorm
    linarith
  · intro q hq
    simp only [contourIntegral, circleContour, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    let w : ℝ → ℂ := fun t ↦ ((q : ℂ) / (ρ : ℂ)) * Complex.exp (-(t : ℂ) * Complex.I)
    let r : ℝ := 1 / ρ
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r < 1 := (div_lt_one hρ_pos).mpr hρ
    have hw_norm : ∀ t : ℝ, ‖w t‖ ≤ r := fun t ↦ by
      have h1 : -(t : ℂ) * Complex.I = ((-t : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg hρ_pos.le, h1, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact div_le_div_of_nonneg_right (abs_le.mpr hq) hρ_pos.le
    have hgeom_eq : ∀ t : ℝ,
        (1 / ((ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) - (q : ℂ))) *
          ((ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) * Complex.I) =
        ∑' k : ℕ, Complex.I * (w t) ^ k := by
      intro t
      have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ_pos.ne'
      have hexp_ne : Complex.exp ((t : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
      have hw_lt : ‖w t‖ < 1 := (hw_norm t).trans_lt hr1
      have h1w : 1 - w t ≠ 0 := by
        intro h0
        have : w t = 1 := sub_eq_zero.mp h0 |>.symm
        rw [this, norm_one] at hw_lt
        exact lt_irrefl 1 hw_lt
      have hden : (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) - (q : ℂ) =
          (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) * (1 - w t) := by
        simp only [w]
        have hexp_mul : Complex.exp ((t : ℂ) * Complex.I) *
            Complex.exp (-(t : ℂ) * Complex.I) = 1 := by
          rw [← Complex.exp_add]; simp
        calc (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) - (q : ℂ)
            = (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) -
                (ρ : ℂ) * ((q : ℂ) / (ρ : ℂ)) *
                (Complex.exp ((t : ℂ) * Complex.I) * Complex.exp (-(t : ℂ) * Complex.I)) := by
                rw [hexp_mul, mul_div_cancel₀ _ hρc, mul_one]
          _ = (ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) *
                (1 - ((q : ℂ) / (ρ : ℂ)) * Complex.exp (-(t : ℂ) * Complex.I)) := by ring
      rw [hden, (summable_geometric_of_norm_lt_one hw_lt).tsum_mul_left,
        tsum_geometric_of_norm_lt_one hw_lt]
      field_simp [hρc, hexp_ne, h1w]
    have htsum_int : (∫ t in (0 : ℝ)..(2 * Real.pi), ∑' k : ℕ, Complex.I * (w t) ^ k) =
        ∑' k : ℕ, ∫ t in (0 : ℝ)..(2 * Real.pi), Complex.I * (w t) ^ k := by
      simp only [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      refine MeasureTheory.integral_tsum ?_ ?_
      · intro k
        exact (by fun_prop : Continuous fun t : ℝ ↦ Complex.I * (w t) ^ k).aestronglyMeasurable
      · have hsum_eq : ∑' k : ℕ, ENNReal.ofReal ((2 * Real.pi) * r ^ k) =
            ENNReal.ofReal (∑' k : ℕ, (2 * Real.pi) * r ^ k) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity)
            ((summable_geometric_of_lt_one hr0 hr1).mul_left (2 * Real.pi))).symm
        refine ne_top_of_le_ne_top (hsum_eq ▸ ENNReal.ofReal_ne_top) ?_
        refine tsum_le_tsum fun k ↦ ?_
        have hle : ∀ t ∈ Set.Ioc (0 : ℝ) (2 * Real.pi),
            ‖Complex.I * (w t) ^ k‖ₑ ≤ ENNReal.ofReal (r ^ k) := fun t _ ↦ by
          rw [← ofReal_norm, norm_mul, Complex.norm_I, one_mul, norm_pow]
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hw_norm t) k)
        calc ∫⁻ t in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖Complex.I * (w t) ^ k‖ₑ
            ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (r ^ k) :=
              setLIntegral_mono' measurableSet_Ioc hle
          _ = ENNReal.ofReal (r ^ k) * volume (Set.Ioc (0 : ℝ) (2 * Real.pi)) :=
              setLIntegral_const _ _
          _ = ENNReal.ofReal ((2 * Real.pi) * r ^ k) := by
              rw [Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by positivity), mul_comm]
    have hterm_zero : ∀ m : ℕ,
        (∫ t in (0 : ℝ)..(2 * Real.pi), Complex.I * (w t) ^ (m + 1)) = 0 := by
      intro m
      let k : ℕ := m + 1
      let c_k : ℂ := Complex.I * ((q : ℂ) / (ρ : ℂ)) ^ k / (-((k : ℂ) * Complex.I))
      have hk_cast_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hk_ne : -((k : ℂ) * Complex.I) ≠ 0 :=
        neg_ne_zero.mpr (mul_ne_zero hk_cast_ne Complex.I_ne_zero)
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
          HasDerivAt (fun s : ℝ ↦ c_k * Complex.exp (-((k : ℂ) * ((s : ℂ) * Complex.I))))
            (Complex.I * (w t) ^ k) t := by
        intro t _
        have h1 : HasDerivAt (fun s : ℝ ↦ -((k : ℂ) * ((s : ℂ) * Complex.I)))
            (-((k : ℂ) * Complex.I)) t := by
          have hs : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.I) Complex.I t := by
            simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := t)).mul_const Complex.I
          exact (hs.const_mul (k : ℂ)).neg
        have h2 :=
          ((Complex.hasDerivAt_exp (-((k : ℂ) * ((t : ℂ) * Complex.I)))).comp t h1).const_mul c_k
        refine h2.congr_deriv ?_
        have hexp_pow : Complex.exp (-((k : ℂ) * ((t : ℂ) * Complex.I))) =
            (Complex.exp (-(t : ℂ) * Complex.I)) ^ k := by
          rw [← Complex.exp_nat_mul]; congr 1; ring
        simp only [c_k, w, mul_pow, hexp_pow]
        field_simp [hk_cast_ne, Complex.I_ne_zero]
      have hint :
          IntervalIntegrable (fun t : ℝ ↦ Complex.I * (w t) ^ k) volume 0 (2 * Real.pi) := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by positivity)]
        exact (by fun_prop : Continuous fun t : ℝ ↦
          Complex.I * (w t) ^ k).continuousOn.integrableOn_Icc
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
      have hexp2pi : Complex.exp (-((k : ℂ) * ((2 * (Real.pi : ℂ)) * Complex.I))) = 1 := by
        have : -((k : ℂ) * ((2 * (Real.pi : ℂ)) * Complex.I)) =
            ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
        rw [this, Complex.exp_int_mul_two_pi_mul_I]
      simp [hexp2pi]
    have hcongr_int : (∫ t in (0 : ℝ)..(2 * Real.pi),
        (1 / ((ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) - (q : ℂ))) *
          ((ρ : ℂ) * Complex.exp ((t : ℂ) * Complex.I) * Complex.I)) =
        ∫ t in (0 : ℝ)..(2 * Real.pi), ∑' k : ℕ, Complex.I * (w t) ^ k :=
      intervalIntegral.integral_congr fun t _ ↦ hgeom_eq t
    rw [hcongr_int, htsum_int, Summable.tsum_eq_zero_add]
    · simp only [pow_zero, mul_one, intervalIntegral.integral_const, sub_zero,
        Complex.real_smul, hterm_zero, tsum_zero, add_zero]
      have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      push_cast
      field_simp [h2pi]
    · refine Summable.of_norm_bounded
        ((summable_geometric_of_lt_one hr0 hr1).mul_left (2 * Real.pi)) fun k ↦ ?_
      rw [intervalIntegral.integral_of_le (by positivity)]
      calc ‖∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), Complex.I * (w t) ^ k‖
          ≤ ∫ t in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖Complex.I * (w t) ^ k‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _ in Set.Ioc (0 : ℝ) (2 * Real.pi), r ^ k := by
            refine setIntegral_mono_on
              (by fun_prop : Continuous fun t : ℝ ↦
                ‖Complex.I * (w t) ^ k‖).integrableOn_Ioc
              (integrableOn_const (by simp [Real.volume_Ioc, ENNReal.mul_eq_top]))
              measurableSet_Ioc fun t _ ↦ ?_
            rw [norm_mul, Complex.norm_I, one_mul, norm_pow]
            exact pow_le_pow_left₀ (norm_nonneg _) (hw_norm t) k
        _ = (2 * Real.pi) * r ^ k := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
              ENNReal.toReal_ofReal (by positivity)]

/-- Initial $L^2$-boundedness of $t_n(f, g)$ on $C_c^\infty(\mathbb{R})$ for $1$-Lipschitz $A$,
proved via Cauchy's integral representation on the circle $|\lambda| = 2$ (Section 2.2). -/
theorem norm_calderonBilinearForm_le_of_lipschitzOne {A : ℝ → ℝ} (hA : LipschitzWith 1 A)
    {n : ℕ} (hn : 1 ≤ n) {f g : ℝ → ℂ} (hf : IsTestFunction f) (hg : IsTestFunction g) :
    ‖calderonBilinearForm A n f g‖ ≤
      ((2 : ℝ) ^ (n + 1) * cmmConstant 1) * ‖hf.toLp‖ * ‖hg.toLp‖ := by
  have hcirc := circleContour_isPositivelyOrientedJordanEnclosingUnitSegment (ρ := 2) (by norm_num)
  rw [calderonBilinearForm_eq_contourIntegral hA hcirc hn hf hg, norm_mul, norm_inv]
  have h2pi : ‖2 * (Real.pi : ℂ) * Complex.I‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  rw [h2pi]
  let lam : ℝ → ℂ := fun t ↦ (2 : ℂ) * Complex.exp ((t : ℂ) * Complex.I)
  have harc : ‖contourIntegral (circleContour 2)
      (fun z : ℂ ↦ z ^ n * deformedBilinearForm A z f g)‖ ≤
      (2 * Real.pi) * ((2 : ℝ) ^ (n + 1) * cmmConstant 1 * ‖hf.toLp‖ * ‖hg.toLp‖) := by
    refine (norm_contourIntegral_le _ _).trans ?_
    simp only [contourArcIntegral, circleContour, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero,
      intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    have hconst : ∫ _ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ((2 : ℝ) ^ (n + 1) * cmmConstant 1 * ‖hf.toLp‖ * ‖hg.toLp‖) =
        (2 * Real.pi) * ((2 : ℝ) ^ (n + 1) * cmmConstant 1 * ‖hf.toLp‖ * ‖hg.toLp‖) := by
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal (by positivity)]
    have hpt : ∀ t ∈ Set.Ioc (0 : ℝ) (2 * Real.pi),
        ‖lam t ^ n * deformedBilinearForm A (lam t) f g‖ * ‖lam t * Complex.I‖ ≤
        (2 : ℝ) ^ (n + 1) * cmmConstant 1 * ‖hf.toLp‖ * ‖hg.toLp‖ := by
      intro t _
      have hlam_norm : ‖lam t‖ = 2 := by
        simp [lam, Complex.norm_exp_ofReal_mul_I]
      have hlam_not : lam t ∉ realUnitSegment := by
        rintro ⟨a, ha, ha_eq⟩
        have ha_norm : ‖(a : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; exact ha
        rw [← ha_eq] at hlam_norm
        linarith
      have hd_ge : 1 ≤ unitSegmentDist (lam t) := by
        have := norm_sub_one_le_unitSegmentDist (lam t)
        linarith
      have hω_lt : visualAngle (lam t) < Real.pi / 2 :=
        (visualAngle_lt_pi_div_two_iff hlam_not).mpr (by linarith)
      have hM_le : graphLipBound (lam t) ≤ 1 := by
        rw [graphLipBound_def, ← Real.tan_pi_div_four]
        refine Real.strictMonoOn_tan.monotoneOn ?_ ?_ (by linarith)
        · exact ⟨by linarith [visualAngle_nonneg (lam t)], by linarith [Real.pi_pos]⟩
        · constructor <;> linarith [Real.pi_pos]
      have hCM_le : cmmConstant (graphLipBound (lam t)) ≤ cmmConstant 1 :=
        cmmConstant_mono (graphLipBound_nonneg hlam_not) hM_le
      have hr := norm_deformedBilinearForm_le hA hlam_not hf hg
      have hr' : ‖deformedBilinearForm A (lam t) f g‖ ≤
          cmmConstant 1 * ‖hf.toLp‖ * ‖hg.toLp‖ := by
        calc ‖deformedBilinearForm A (lam t) f g‖
            ≤ (cmmConstant (graphLipBound (lam t)) / unitSegmentDist (lam t)) *
                ‖hf.toLp‖ * ‖hg.toLp‖ := hr
          _ ≤ (cmmConstant 1 / 1) * ‖hf.toLp‖ * ‖hg.toLp‖ := by
              have hdiv : cmmConstant (graphLipBound (lam t)) / unitSegmentDist (lam t) ≤
                  cmmConstant 1 / 1 :=
                div_le_div₀ (cmmConstant_nonneg 1) hCM_le zero_lt_one hd_ge
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hdiv (norm_nonneg _)) (norm_nonneg _)
          _ = cmmConstant 1 * ‖hf.toLp‖ * ‖hg.toLp‖ := by ring
      have hsp : ‖lam t * Complex.I‖ = 2 := by
        rw [norm_mul, hlam_norm, Complex.norm_I, mul_one]
      have hpow : ‖lam t ^ n‖ = (2 : ℝ) ^ n := by
        rw [norm_pow, hlam_norm]
      calc ‖lam t ^ n * deformedBilinearForm A (lam t) f g‖ * ‖lam t * Complex.I‖
          = (‖lam t ^ n‖ * ‖deformedBilinearForm A (lam t) f g‖) * ‖lam t * Complex.I‖ := by
            rw [norm_mul]
        _ ≤ ((2 : ℝ) ^ n * (cmmConstant 1 * ‖hf.toLp‖ * ‖hg.toLp‖)) * 2 := by
            rw [hpow, hsp]
            gcongr
        _ = (2 : ℝ) ^ (n + 1) * cmmConstant 1 * ‖hf.toLp‖ * ‖hg.toLp‖ := by
            rw [pow_succ]; ring
    rw [← hconst]
    refine setIntegral_mono_on ?_
      (integrableOn_const (by simp [Real.volume_Ioc, ENNReal.mul_eq_top]))
      measurableSet_Ioc fun t ht ↦ ?_
    · refine IntegrableOn.of_bound measure_Ioc_lt_top ?_
        ((2 : ℝ) ^ (n + 1) * cmmConstant 1 * ‖hf.toLp‖ * ‖hg.toLp‖)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_)
      · have hmeas_r : Measurable fun t : ℝ ↦ deformedBilinearForm A (lam t) f g := by
          simp only [deformedBilinearForm_def, deformedCauchyKernel_def]
          refine Measurable.const_mul ?_ _
          refine (StronglyMeasurable.integral_prod_left ?_).measurable
          have hlam_c : Continuous lam := by unfold lam; fun_prop
          have hγ_c : Continuous fun z : (ℝ × ℝ) × ℝ ↦
              deformedCurve A (lam z.2) z.1.1 - deformedCurve A (lam z.2) z.1.2 := by
            simp only [deformedCurve_def]
            exact ((hlam_c.comp continuous_snd).mul
                (Complex.continuous_ofReal.comp (continuous_fst.comp continuous_fst))).sub
              (Complex.continuous_ofReal.comp (hA.continuous.comp
                (continuous_fst.comp continuous_fst))) |>.sub
              (((hlam_c.comp continuous_snd).mul
                (Complex.continuous_ofReal.comp (continuous_snd.comp continuous_fst))).sub
              (Complex.continuous_ofReal.comp (hA.continuous.comp
                (continuous_snd.comp continuous_fst))))
          have hdiag : MeasurableSet {z : (ℝ × ℝ) × ℝ | z.1.1 = z.1.2} :=
            (isClosed_eq (continuous_fst.comp continuous_fst)
              (continuous_snd.comp continuous_fst)).measurableSet
          have hK_m : Measurable fun z : (ℝ × ℝ) × ℝ ↦
              if z.1.1 = z.1.2 then (0 : ℂ)
              else 1 / (deformedCurve A (lam z.2) z.1.1 - deformedCurve A (lam z.2) z.1.2) :=
            Measurable.ite hdiag measurable_const (measurable_const.div hγ_c.measurable)
          have hD_c : Continuous fun z : (ℝ × ℝ) × ℝ ↦
              f z.1.2 * g z.1.1 - f z.1.1 * g z.1.2 :=
            ((hf.1.continuous.comp (continuous_snd.comp continuous_fst)).mul
              (hg.1.continuous.comp (continuous_fst.comp continuous_fst))).sub
              ((hf.1.continuous.comp (continuous_fst.comp continuous_fst)).mul
              (hg.1.continuous.comp (continuous_snd.comp continuous_fst)))
          exact (hK_m.mul hD_c.measurable).stronglyMeasurable
        exact (((by fun_prop : Continuous fun t : ℝ ↦ lam t ^ n).measurable.mul
          hmeas_r).norm.mul (by fun_prop : Continuous fun t : ℝ ↦
            ‖lam t * Complex.I‖).measurable).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact hpt t ht
    · exact hpt t ht
  calc (2 * Real.pi)⁻¹ *
        ‖contourIntegral (circleContour 2)
          (fun z : ℂ ↦ z ^ n * deformedBilinearForm A z f g)‖
      ≤ (2 * Real.pi)⁻¹ *
          ((2 * Real.pi) * ((2 : ℝ) ^ (n + 1) * cmmConstant 1 * ‖hf.toLp‖ * ‖hg.toLp‖)) :=
        mul_le_mul_of_nonneg_left harc (by positivity)
    _ = ((2 : ℝ) ^ (n + 1) * cmmConstant 1) * ‖hf.toLp‖ * ‖hg.toLp‖ := by
        have hpi : 2 * Real.pi ≠ 0 := by positivity
        field_simp [hpi]

end Papers.arxiv_2610_20489
