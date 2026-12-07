module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phi Dung Hoang, Hong Duc Nguyen, "On the
   separation Łojasiewicz exponents of real analytic sets in the real plane", arXiv:2603.15532 (v2),
   https://arxiv.org/abs/2603.15532. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_15532.EffectiveSeparation
public import Papers.arxiv_2603_15532.ArcDistance
public import Papers.arxiv_2603_15532.SeparationFormula
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Polynomial Shear Coordinates, Mini-Regularity, and Bi-Lipschitz Invariance

Provides the coordinate-change and Taylor-expansion infrastructure needed to reduce arbitrary
nonzero bivariate real polynomials $f, g \in \mathbb{R}[X_0, X_1]$ vanishing at $(0, 0)$ to the
mini-regular setting of `SeparationTheorem`:

1. **Symmetry and zero-polynomial boundary cases**: `HasSeparationLojasiewiczBound.symm`,
   `effective_separation_of_left_zero`, and `effective_separation_of_right_zero`.
2. **Linear shear and vertical reflection of bivariate polynomials**: `shearPoly`
   ($(x, y) \mapsto (x, y + a x)$) and `reflectYPoly` ($(x, y) \mapsto (x, -y)$), with evaluation
   identities and total-degree bounds.
3. **Analyticity and Taylor coefficients of bivariate polynomials**: `analyticAt_polyEval2D` and
   `taylorCoeff2D_polyEval2D`.
4. **Simultaneous generic shear to mini-regularity**: `exists_shear_isMiniRegularInX`, choosing
   $a \in \mathbb{R}$ avoiding roots of the lowest homogeneous diagonal polynomials so that both
   `shearPoly a f` and `shearPoly a g` are mini-regular in $x$ of order at most their total
   degrees.
5. **Bi-Lipschitz shear invariance**: `hasSeparationLojasiewiczBound_of_shear`.

## Main declarations

* `Papers.«arxiv-2603.15532».HasSeparationLojasiewiczBound.symm`
* `Papers.«arxiv-2603.15532».effective_separation_of_left_zero`
* `Papers.«arxiv-2603.15532».effective_separation_of_right_zero`
* `Papers.«arxiv-2603.15532».shearPoly`
* `Papers.«arxiv-2603.15532».polyEval2D_shearPoly`
* `Papers.«arxiv-2603.15532».totalDegree_shearPoly_le`
* `Papers.«arxiv-2603.15532».analyticAt_polyEval2D`
* `Papers.«arxiv-2603.15532».taylorCoeff2D_polyEval2D`
* `Papers.«arxiv-2603.15532».exists_shear_isMiniRegularInX`
* `Papers.«arxiv-2603.15532».hasSeparationLojasiewiczBound_of_shear`
* `Papers.«arxiv-2603.15532».reflectYPoly`
* `Papers.«arxiv-2603.15532».polyEval2D_reflectYPoly`
* `Papers.«arxiv-2603.15532».totalDegree_reflectYPoly_le`

## Source correspondence

* Supports the effective separation theorem (`\label{effective-separation}`) in Section 4
  (`\label{section4}`, lines 410–443) of `Separation_Loj_8.tex`
  via linear change of coordinates to make $f, g$ regular in $x$.
-/

public section

open Filter Metric Set Topology
open scoped Polynomial

namespace Papers.arxiv_2603_15532

/-! ### 1. Symmetry and Zero-Polynomial Boundary Cases -/

/-- Symmetry of the separation Łojasiewicz inequality in the two planar sets `A` and `B`. -/
theorem HasSeparationLojasiewiczBound.symm {A B : Set (ℝ × ℝ)} {β : ℝ}
    (h : HasSeparationLojasiewiczBound A B β) :
    HasSeparationLojasiewiczBound B A β := by
  rw [hasSeparationLojasiewiczBound_def] at h ⊢
  rcases h with ⟨hβ, C, hC, r, hr, hbound⟩
  refine ⟨hβ, C, hC, r, hr, fun p hp ↦ ?_⟩
  rw [Set.inter_comm, add_comm (setDist p B) (setDist p A)]
  exact hbound p hp

private theorem mem_zeroLocus2D_iff (f : ℝ → ℝ → ℝ) (p : ℝ × ℝ) :
    p ∈ zeroLocus2D f ↔ f p.1 p.2 = 0 := by
  rfl

/-- Separation Łojasiewicz bound when the right polynomial is identically zero. -/
theorem effective_separation_of_right_zero {f : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    (hd : 1 ≤ d) (hf0 : polyEval2D f 0 0 = 0) :
    HasSeparationLojasiewiczBound (zeroLocus2D (polyEval2D f)) (zeroLocus2D (polyEval2D 0))
      (((2 * (d : ℝ) - 1) ^ 2 + 1) / 2) := by
  have huniv : zeroLocus2D (polyEval2D 0) = Set.univ := by
    ext ⟨x, y⟩
    simp only [mem_zeroLocus2D_iff, polyEval2D_zero, Set.mem_univ]
  have hf_mem : (0, 0) ∈ zeroLocus2D (polyEval2D f) := hf0
  have hsub : zeroLocus2D (polyEval2D f) ⊆ zeroLocus2D (polyEval2D 0) := by
    rw [huniv]
    exact Set.subset_univ _
  exact effective_separation_of_subset hf_mem hsub hd

/-- Separation Łojasiewicz bound when the left polynomial is identically zero. -/
theorem effective_separation_of_left_zero {g : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    (hd : 1 ≤ d) (hg0 : polyEval2D g 0 0 = 0) :
    HasSeparationLojasiewiczBound (zeroLocus2D (polyEval2D 0)) (zeroLocus2D (polyEval2D g))
      (((2 * (d : ℝ) - 1) ^ 2 + 1) / 2) :=
  (effective_separation_of_right_zero hd hg0).symm

/-! ### 2. Polynomial Shear and Vertical Reflection -/

/-- Algebra endomorphism on `MvPolynomial (Fin 2) ℝ` induced by the linear shear
`(x, y) ↦ (x, y + a * x)`. -/
noncomputable def shearPoly (a : ℝ) : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1 + MvPolynomial.C a * MvPolynomial.X 0]

/-- Defining equation for `shearPoly`. -/
theorem shearPoly_def (a : ℝ) :
    shearPoly a =
      MvPolynomial.aeval
        ![MvPolynomial.X 0, MvPolynomial.X 1 + MvPolynomial.C a * MvPolynomial.X 0] := by
  rfl

/-- Algebra endomorphism on `MvPolynomial (Fin 2) ℝ` induced by vertical reflection
`(x, y) ↦ (x, -y)`. -/
noncomputable def reflectYPoly : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.aeval ![MvPolynomial.X 0, -MvPolynomial.X 1]

/-- Defining equation for `reflectYPoly`. -/
theorem reflectYPoly_def :
    reflectYPoly = MvPolynomial.aeval ![MvPolynomial.X 0, -MvPolynomial.X 1] := by
  rfl

private theorem eval_aeval_fin2 (v : Fin 2 → ℝ) (w : Fin 2 → MvPolynomial (Fin 2) ℝ)
    (p : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.eval v (MvPolynomial.aeval w p) =
      MvPolynomial.eval (fun i ↦ MvPolynomial.eval v (w i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add f g ihf ihg =>
    rw [map_add, map_add, map_add, ihf, ihg]
  | mul_X f i ih =>
    rw [map_mul, map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X, ih]

/-- Evaluating the sheared polynomial `shearPoly a p` at `(x, y)` equals evaluating `p` at
`(x, y + a * x)`. -/
theorem polyEval2D_shearPoly (a : ℝ) (p : MvPolynomial (Fin 2) ℝ) (x y : ℝ) :
    polyEval2D (shearPoly a p) x y = polyEval2D p x (y + a * x) := by
  rw [polyEval2D_apply, shearPoly_def, eval_aeval_fin2]
  have hvec : (fun i : Fin 2 ↦
      MvPolynomial.eval ![x, y]
        (![MvPolynomial.X 0, MvPolynomial.X 1 + MvPolynomial.C a * MvPolynomial.X 0] i)) =
      ![x, y + a * x] := by
    ext i
    fin_cases i <;> simp
  rw [hvec, polyEval2D_apply]

/-- Evaluating the reflected polynomial `reflectYPoly u` coincides with
`reflectY (polyEval2D u)`. -/
theorem polyEval2D_reflectYPoly (u : MvPolynomial (Fin 2) ℝ) :
    polyEval2D (reflectYPoly u) = reflectY (polyEval2D u) := by
  ext x y
  rw [polyEval2D_apply, reflectYPoly_def, eval_aeval_fin2]
  have hvec : (fun i : Fin 2 ↦
      MvPolynomial.eval ![x, y] (![MvPolynomial.X 0, -MvPolynomial.X 1] i)) = ![x, -y] := by
    ext i
    fin_cases i <;> simp
  rw [hvec, reflectY_apply, polyEval2D_apply]

/-- Pointwise evaluation formula for `reflectYPoly`. -/
theorem polyEval2D_reflectYPoly_apply (u : MvPolynomial (Fin 2) ℝ) (x y : ℝ) :
    polyEval2D (reflectYPoly u) x y = polyEval2D u x (-y) := by
  rw [polyEval2D_reflectYPoly, reflectY_apply]

private theorem totalDegree_finset_sum_le {ι : Type*} (S : Finset ι)
    (F : ι → MvPolynomial (Fin 2) ℝ) :
    (∑ i ∈ S, F i).totalDegree ≤ S.sup (fun i ↦ (F i).totalDegree) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max_left _ ih)

private theorem aeval_monomial_fin2 (w : Fin 2 → MvPolynomial (Fin 2) ℝ)
    (s : Fin 2 →₀ ℕ) (c : ℝ) :
    MvPolynomial.aeval w (MvPolynomial.monomial s c) =
      MvPolynomial.C c * (w 0 ^ s 0 * w 1 ^ s 1) := by
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
    Finsupp.prod_fintype _ _ (fun _ ↦ by simp), Fin.prod_univ_two, map_mul,
    map_pow, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X]

private theorem totalDegree_aeval_le {w : Fin 2 → MvPolynomial (Fin 2) ℝ}
    (hw0 : (w 0).totalDegree ≤ 1) (hw1 : (w 1).totalDegree ≤ 1)
    (p : MvPolynomial (Fin 2) ℝ) :
    (MvPolynomial.aeval w p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [MvPolynomial.as_sum p, map_sum]
  refine (totalDegree_finset_sum_le _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  rw [aeval_monomial_fin2]
  have h1 : (MvPolynomial.C (p.coeff s) * (w 0 ^ s 0 * w 1 ^ s 1)).totalDegree ≤
      (MvPolynomial.C (p.coeff s)).totalDegree +
        ((w 0 ^ s 0).totalDegree + (w 1 ^ s 1).totalDegree) :=
    (MvPolynomial.totalDegree_mul _ _).trans
      (Nat.add_le_add_left (MvPolynomial.totalDegree_mul _ _) _)
  have hpow0 : (w 0 ^ s 0).totalDegree ≤ s 0 :=
    (MvPolynomial.totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (s 0) hw0)
  have hpow1 : (w 1 ^ s 1).totalDegree ≤ s 1 :=
    (MvPolynomial.totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (s 1) hw1)
  have hdeg_s : s 0 + s 1 ≤ p.totalDegree := by
    have hsum : (s.sum fun _ e ↦ e) = s 0 + s 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
    exact hsum ▸ MvPolynomial.le_totalDegree hs
  calc (MvPolynomial.C (p.coeff s) * (w 0 ^ s 0 * w 1 ^ s 1)).totalDegree
      ≤ 0 + (s 0 + s 1) := by
        rw [MvPolynomial.totalDegree_C] at h1
        exact h1.trans (Nat.add_le_add_left (Nat.add_le_add hpow0 hpow1) 0)
    _ ≤ p.totalDegree := by simpa using hdeg_s

/-- Shearing does not increase the total degree of a bivariate polynomial. -/
theorem totalDegree_shearPoly_le (a : ℝ) (p : MvPolynomial (Fin 2) ℝ) :
    (shearPoly a p).totalDegree ≤ p.totalDegree := by
  rw [shearPoly_def]
  refine totalDegree_aeval_le ?_ ?_ p
  · simp [MvPolynomial.totalDegree_X]
  · have hca : (MvPolynomial.C a * MvPolynomial.X (σ := Fin 2) 0).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_X])
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (by simp [MvPolynomial.totalDegree_X]) hca)

/-- Vertical reflection does not increase the total degree of a bivariate polynomial. -/
theorem totalDegree_reflectYPoly_le (u : MvPolynomial (Fin 2) ℝ) :
    (reflectYPoly u).totalDegree ≤ u.totalDegree := by
  rw [reflectYPoly_def]
  refine totalDegree_aeval_le ?_ ?_ u
  · simp [MvPolynomial.totalDegree_X]
  · simp [MvPolynomial.totalDegree_neg, MvPolynomial.totalDegree_X]

/-! ### 3. Analyticity and Taylor Coefficients of Bivariate Polynomials -/

/-- Every bivariate polynomial evaluates to a real analytic function at `(0, 0)`. -/
theorem analyticAt_polyEval2D (p : MvPolynomial (Fin 2) ℝ) :
    AnalyticAt ℝ (Function.uncurry (polyEval2D p)) (0, 0) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have hfun : Function.uncurry (polyEval2D (MvPolynomial.C a)) = fun _ : ℝ × ℝ ↦ a := by
      ext ⟨x, y⟩
      exact polyEval2D_C a x y
    rw [hfun]
    exact analyticAt_const
  | add f g ihf ihg =>
    have hfun : Function.uncurry (polyEval2D (f + g)) =
        fun q : ℝ × ℝ ↦
          Function.uncurry (polyEval2D f) q + Function.uncurry (polyEval2D g) q := by
      ext ⟨x, y⟩
      exact polyEval2D_add f g x y
    rw [hfun]
    exact ihf.add ihg
  | mul_X f i ih =>
    have hfun : Function.uncurry (polyEval2D (f * MvPolynomial.X i)) =
        fun q : ℝ × ℝ ↦
          Function.uncurry (polyEval2D f) q * polyEval2D (MvPolynomial.X i) q.1 q.2 := by
      ext ⟨x, y⟩
      exact polyEval2D_mul f (MvPolynomial.X i) x y
    rw [hfun]
    refine ih.mul ?_
    fin_cases i
    · simpa [polyEval2D_X_zero] using analyticAt_fst
    · simpa [polyEval2D_X_one] using analyticAt_snd

private theorem iteratedDeriv_pow_zero (j k : ℕ) :
    iteratedDeriv j (fun y : ℝ ↦ y ^ k) 0 = if j = k then (k.factorial : ℝ) else 0 := by
  induction j generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp
  | succ j ih =>
    rw [iteratedDeriv_succ']
    cases k with
    | zero =>
      have hconst : deriv (fun y : ℝ ↦ y ^ 0) = fun _ : ℝ ↦ (0 : ℝ) := by
        ext y
        simp
      rw [hconst, iteratedDeriv_const]
      simp
    | succ k =>
      have hderiv : deriv (fun y : ℝ ↦ y ^ (k + 1)) =
          fun y : ℝ ↦ ((k + 1 : ℕ) : ℝ) * y ^ k := by
        ext y
        exact (hasDerivAt_pow (k + 1) y).deriv
      rw [hderiv, iteratedDeriv_const_mul_field, ih k]
      by_cases hjk : j = k
      · subst hjk
        simp [Nat.factorial_succ]
      · simp [hjk]

/-- The `(i, j)`-th bivariate Taylor coefficient of `polyEval2D p` at `(0, 0)` equals the
coefficient of `X₀^i X₁^j` in `p`. -/
theorem taylorCoeff2D_polyEval2D (p : MvPolynomial (Fin 2) ℝ) (i j : ℕ) :
    taylorCoeff2D (polyEval2D p) i j =
      p.coeff (Finsupp.single 0 i + Finsupp.single 1 j) := by
  induction p using MvPolynomial.induction_on' with
  | add f g ihf ihg =>
    have hfun : polyEval2D (f + g) = fun x y ↦ polyEval2D f x y + polyEval2D g x y := by
      ext x y
      exact polyEval2D_add f g x y
    rw [hfun, taylorCoeff2D_add (analyticAt_polyEval2D f) (analyticAt_polyEval2D g) i j,
      ihf, ihg, show (f + g).coeff (Finsupp.single 0 i + Finsupp.single 1 j) =
        (MvPolynomial.lcoeff ℝ (Finsupp.single 0 i + Finsupp.single 1 j)) (f + g) from rfl,
      (MvPolynomial.lcoeff ℝ _).map_add f g,
      MvPolynomial.lcoeff_apply, MvPolynomial.lcoeff_apply]
  | monomial s c =>
    have hfun : polyEval2D (MvPolynomial.monomial s c) =
        fun x y : ℝ ↦ c * (x ^ s 0 * y ^ s 1) := by
      ext x y
      rw [polyEval2D_apply, MvPolynomial.eval_monomial,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two]
      rfl
    rw [taylorCoeff2D_def, hfun]
    have hinner : (fun x : ℝ ↦ iteratedDeriv j (fun y : ℝ ↦ c * (x ^ s 0 * y ^ s 1)) 0) =
        fun x : ℝ ↦ (c * iteratedDeriv j (fun y : ℝ ↦ y ^ s 1) 0) * x ^ s 0 := by
      ext x
      have hmul : (fun y : ℝ ↦ c * (x ^ s 0 * y ^ s 1)) =
          fun y : ℝ ↦ (c * x ^ s 0) * y ^ s 1 := by
        ext y
        ring
      rw [hmul, iteratedDeriv_const_mul_field]
      ring
    rw [hinner, iteratedDeriv_const_mul_field, iteratedDeriv_pow_zero, iteratedDeriv_pow_zero,
      MvPolynomial.coeff_monomial]
    have hs_iff : s = Finsupp.single 0 i + Finsupp.single 1 j ↔ i = s 0 ∧ j = s 1 := by
      constructor
      · intro hs
        subst hs
        simp only [Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add, and_self]
      · rintro ⟨hi, hj⟩
        ext k
        fin_cases k <;> simp [hi, hj]
    by_cases hcond : i = s 0 ∧ j = s 1
    · rcases hcond with ⟨hi, hj⟩
      have hs : s = Finsupp.single 0 i + Finsupp.single 1 j := hs_iff.mpr ⟨hi, hj⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hj h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hs h), ← hi, ← hj]
      have hfac_ne : (i.factorial : ℝ) * (j.factorial : ℝ) ≠ 0 := by positivity
      field_simp [hfac_ne]
    · have hs : s ≠ Finsupp.single 0 i + Finsupp.single 1 j := fun h ↦ hcond (hs_iff.mp h)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hs)]
      by_cases hi : i = s 0
      · have hj : j ≠ s 1 := fun h ↦ hcond ⟨hi, h⟩
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
        simp only [mul_zero, zero_mul, zero_div]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]
        simp only [mul_zero, zero_div]

/-! ### 4. Generic Shear to Simultaneous Mini-Regularity -/

private noncomputable def minTotalDeg (p : MvPolynomial (Fin 2) ℝ) : ℕ := by
  classical
  exact if h : p.support.Nonempty then p.support.inf' h (fun s ↦ s 0 + s 1) else 0

private theorem coeff_zero_eq_polyEval2D_zero (p : MvPolynomial (Fin 2) ℝ) :
    p.coeff 0 = polyEval2D p 0 0 := by
  have h0 : (![(0 : ℝ), 0] : Fin 2 → ℝ) = 0 := by
    ext i
    fin_cases i <;> rfl
  rw [polyEval2D_apply, h0, MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]

private theorem one_le_minTotalDeg {p : MvPolynomial (Fin 2) ℝ}
    (hp : p ≠ 0) (hp0 : polyEval2D p 0 0 = 0) : 1 ≤ minTotalDeg p := by
  classical
  have hne : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
  rw [minTotalDeg, dite_eq_left hne, Finset.le_inf'_iff]
  intro s hs
  have hs0 : s ≠ 0 := by
    intro h0
    subst h0
    rw [MvPolynomial.mem_support_iff, coeff_zero_eq_polyEval2D_zero] at hs
    exact hs hp0
  by_contra hlt
  push Not at hlt
  apply hs0
  ext i
  fin_cases i
  · change s 0 = 0; omega
  · change s 1 = 0; omega

private theorem minTotalDeg_le_totalDegree {p : MvPolynomial (Fin 2) ℝ} (hp : p ≠ 0) :
    minTotalDeg p ≤ p.totalDegree := by
  classical
  have hne : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
  obtain ⟨s₀, hs₀, hs₀_eq⟩ := Finset.exists_mem_eq_inf' hne (fun s ↦ s 0 + s 1)
  rw [minTotalDeg, dite_eq_left hne, hs₀_eq]
  have hsum : (s₀.sum fun _ e ↦ e) = s₀ 0 + s₀ 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
  exact hsum ▸ MvPolynomial.le_totalDegree hs₀

private theorem minTotalDeg_le_of_mem_support {p : MvPolynomial (Fin 2) ℝ} {s : Fin 2 →₀ ℕ}
    (hs : s ∈ p.support) : minTotalDeg p ≤ s 0 + s 1 := by
  classical
  have hne : p.support.Nonempty := ⟨s, hs⟩
  rw [minTotalDeg, dite_eq_left hne]
  exact Finset.inf'_le (fun s ↦ s 0 + s 1) hs

private theorem coeff_X_mul_eq_zero_of_homog {q : MvPolynomial (Fin 2) ℝ} {d : ℕ}
    (hq : ∀ t : Fin 2 →₀ ℕ, t 0 + t 1 ≠ d → q.coeff t = 0)
    (i : Fin 2) {t : Fin 2 →₀ ℕ} (ht : t 0 + t 1 ≠ d + 1) :
    (MvPolynomial.X i * q).coeff t = 0 := by
  classical
  rw [MvPolynomial.coeff_X_mul']
  split_ifs with hi
  · have hti : 1 ≤ t i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    apply hq
    rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
    · have h0 : (t - Finsupp.single (0 : Fin 2) (1 : ℕ) : Fin 2 →₀ ℕ) 0 = t 0 - 1 := by
        simp [Finsupp.tsub_apply]
      have h1 : (t - Finsupp.single (0 : Fin 2) (1 : ℕ) : Fin 2 →₀ ℕ) 1 = t 1 := by
        simp [Finsupp.tsub_apply]
      change 1 ≤ t 0 at hti
      rw [h0, h1]
      omega
    · have h0 : (t - Finsupp.single (1 : Fin 2) (1 : ℕ) : Fin 2 →₀ ℕ) 0 = t 0 := by
        simp [Finsupp.tsub_apply]
      have h1 : (t - Finsupp.single (1 : Fin 2) (1 : ℕ) : Fin 2 →₀ ℕ) 1 = t 1 - 1 := by
        simp [Finsupp.tsub_apply]
      change 1 ≤ t 1 at hti
      rw [h0, h1]
      omega
  · rfl

private theorem coeff_shearPoly_monomial_ne (a c : ℝ) (s t : Fin 2 →₀ ℕ)
    (ht : t 0 + t 1 ≠ s 0 + s 1) :
    (shearPoly a (MvPolynomial.monomial s c)).coeff t = 0 := by
  have hpow0 : ∀ (m : ℕ) (u : Fin 2 →₀ ℕ), u 0 + u 1 ≠ m →
      ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ m).coeff u = 0 := by
    intro m
    induction m with
    | zero =>
      intro u hu
      rw [pow_zero, MvPolynomial.coeff_one]
      split_ifs with h0
      · subst h0; simp at hu
      · rfl
    | succ m ih =>
      intro u hu
      rw [pow_succ']
      exact coeff_X_mul_eq_zero_of_homog ih 0 hu
  have hpow01 : ∀ (m k : ℕ) (u : Fin 2 →₀ ℕ), u 0 + u 1 ≠ m + k →
      ((MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ) ^ m *
        (MvPolynomial.X 1 + MvPolynomial.C a * MvPolynomial.X 0) ^ k).coeff u = 0 := by
    intro m k
    induction k with
    | zero =>
      intro u hu
      rw [pow_zero, mul_one]
      exact hpow0 m u (by simpa using hu)
    | succ k ih =>
      intro u hu
      rw [pow_succ', ← mul_assoc,
        mul_comm (MvPolynomial.X (σ := Fin 2) 0 ^ m)
          (MvPolynomial.X 1 + MvPolynomial.C a * MvPolynomial.X 0),
        mul_assoc (MvPolynomial.X (σ := Fin 2) 1 + MvPolynomial.C a * MvPolynomial.X 0),
        add_mul, mul_assoc (MvPolynomial.C a), ← MvPolynomial.lcoeff_apply ℝ u, map_add,
        MvPolynomial.lcoeff_apply, MvPolynomial.lcoeff_apply, MvPolynomial.coeff_C_mul]
      have h1 : (MvPolynomial.X (σ := Fin 2) 1 * (MvPolynomial.X 0 ^ m *
          (MvPolynomial.X 1 + MvPolynomial.C a * MvPolynomial.X 0) ^ k)).coeff u = 0 :=
        coeff_X_mul_eq_zero_of_homog ih 1 (by simpa [Nat.add_assoc] using hu)
      have h2 : (MvPolynomial.X (σ := Fin 2) 0 * (MvPolynomial.X 0 ^ m *
          (MvPolynomial.X 1 + MvPolynomial.C a * MvPolynomial.X 0) ^ k)).coeff u = 0 :=
        coeff_X_mul_eq_zero_of_homog ih 0 (by simpa [Nat.add_assoc] using hu)
      rw [h1, h2, mul_zero, add_zero]
  rw [shearPoly_def, aeval_monomial_fin2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [MvPolynomial.coeff_C_mul, hpow01 (s 0) (s 1) t ht, mul_zero]

private theorem taylorCoeff2D_shearPoly_eq_zero_of_lt (a : ℝ) {p : MvPolynomial (Fin 2) ℝ}
    {i j : ℕ} (hij : i + j < minTotalDeg p) :
    taylorCoeff2D (polyEval2D (shearPoly a p)) i j = 0 := by
  rw [taylorCoeff2D_polyEval2D]
  conv_lhs => rw [MvPolynomial.as_sum p, map_sum, MvPolynomial.coeff_sum]
  apply Finset.sum_eq_zero
  intro s hs
  have hmin : minTotalDeg p ≤ s 0 + s 1 := minTotalDeg_le_of_mem_support hs
  have hne : (Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) j) 0 +
      (Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) j) 1 ≠ s 0 + s 1 := by
    simp only [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
      Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero, zero_add]
    omega
  exact coeff_shearPoly_monomial_ne a (p.coeff s) s _ hne

private noncomputable def evalXOnly (q : MvPolynomial (Fin 2) ℝ) : Polynomial ℝ :=
  MvPolynomial.aeval ![Polynomial.X, 0] q

private theorem evalXOnly_coeff (q : MvPolynomial (Fin 2) ℝ) (m : ℕ) :
    (evalXOnly q).coeff m = q.coeff (Finsupp.single 0 m) := by
  induction q using MvPolynomial.induction_on' with
  | add f g ihf ihg =>
    rw [evalXOnly, map_add, Polynomial.coeff_add, ← evalXOnly, ← evalXOnly, ihf, ihg,
      show (f + g).coeff (Finsupp.single 0 m) =
        (MvPolynomial.lcoeff ℝ (Finsupp.single 0 m)) (f + g) from rfl,
      map_add, MvPolynomial.lcoeff_apply, MvPolynomial.lcoeff_apply]
  | monomial s c =>
    conv_lhs =>
      rw [evalXOnly, MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C,
        Polynomial.algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ ↦ by simp),
        Fin.prod_univ_two, map_mul, map_pow, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [MvPolynomial.coeff_monomial]
    by_cases hs1 : s 1 = 0
    · rw [hs1, pow_zero, mul_one, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial]
      have hs_iff : s = Finsupp.single 0 m ↔ s 0 = m := by
        constructor
        · intro hs; subst hs; simp
        · intro hm; ext k; fin_cases k <;> simp [hm, hs1]
      by_cases hm : s 0 = m
      · simp [hs_iff.mpr hm]
      · have hs_ne : s ≠ Finsupp.single 0 m := fun h ↦ hm (hs_iff.mp h)
        simp [hm, hs_ne]
    · rw [zero_pow hs1, mul_zero, mul_zero, Polynomial.coeff_zero]
      have hs_ne : s ≠ Finsupp.single 0 m := by
        intro h
        have h1 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h
        simp [hs1] at h1
      simp [hs_ne]

private noncomputable def leadingDiagPoly (p : MvPolynomial (Fin 2) ℝ) : Polynomial ℝ := by
  classical
  exact ∑ s ∈ p.support.filter (fun s ↦ s 0 + s 1 = minTotalDeg p),
    Polynomial.monomial (s 1) (p.coeff s)

private theorem evalXOnly_shearPoly_coeff_minTotalDeg (a : ℝ) (p : MvPolynomial (Fin 2) ℝ) :
    (shearPoly a p).coeff (Finsupp.single 0 (minTotalDeg p)) = (leadingDiagPoly p).eval a := by
  classical
  rw [← evalXOnly_coeff]
  have hsum_eval : evalXOnly (shearPoly a p) =
      ∑ s ∈ p.support, Polynomial.monomial (s 0 + s 1) (p.coeff s * a ^ s 1) := by
    conv_lhs => rw [MvPolynomial.as_sum p, map_sum, evalXOnly, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [shearPoly_def, aeval_monomial_fin2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [map_mul, MvPolynomial.aeval_C, Polynomial.algebraMap_eq, map_mul, map_pow, map_pow,
      map_add, map_mul, MvPolynomial.aeval_C, Polynomial.algebraMap_eq, MvPolynomial.aeval_X,
      MvPolynomial.aeval_X]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_add]
    rw [mul_pow, ← map_pow, ← Polynomial.C_mul_X_pow_eq_monomial, pow_add, map_mul]
    ring
  rw [hsum_eval, ← Polynomial.lcoeff_apply (R := ℝ) (minTotalDeg p), map_sum, leadingDiagPoly,
    ← Polynomial.coe_evalRingHom, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply,
    Polynomial.coe_evalRingHom, Polynomial.eval_monomial]

private theorem leadingDiagPoly_ne_zero {p : MvPolynomial (Fin 2) ℝ} (hp : p ≠ 0) :
    leadingDiagPoly p ≠ 0 := by
  classical
  have hne : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hp
  obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ := Finset.exists_mem_eq_inf' hne (fun s ↦ s 0 + s 1)
  have hs₀_min : s₀ 0 + s₀ 1 = minTotalDeg p := by
    rw [minTotalDeg, dite_eq_left hne, hs₀_eq]
  have hs₀_filt : s₀ ∈ p.support.filter (fun s ↦ s 0 + s 1 = minTotalDeg p) :=
    Finset.mem_filter.mpr ⟨hs₀_mem, hs₀_min⟩
  intro hzero
  have hcoeff0 : (leadingDiagPoly p).coeff (s₀ 1) = 0 := by
    rw [hzero, Polynomial.coeff_zero]
  rw [leadingDiagPoly, ← Polynomial.lcoeff_apply (R := ℝ) (s₀ 1), map_sum,
    Finset.sum_eq_single s₀] at hcoeff0
  · simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial_same] at hcoeff0
    exact (MvPolynomial.mem_support_iff.mp hs₀_mem) hcoeff0
  · intro s hs hne_s
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply]
    split_ifs with h1
    · exfalso
      apply hne_s
      have hs_eq : s 0 + s 1 = minTotalDeg p := (Finset.mem_filter.mp hs).2
      ext k
      fin_cases k
      · change s 0 = s₀ 0; omega
      · exact h1
    · rfl
  · intro hnot
    exact absurd hs₀_filt hnot

/-- Given two nonzero bivariate polynomials `f, g` vanishing at `(0, 0)`, there exists a shear
parameter `a : ℝ` such that both `shearPoly a f` and `shearPoly a g` are mini-regular in `x` of
orders `m_f, m_g` satisfying `1 ≤ m_f ≤ f.totalDegree` and `1 ≤ m_g ≤ g.totalDegree`. -/
theorem exists_shear_isMiniRegularInX {f g : MvPolynomial (Fin 2) ℝ}
    (hf_ne : f ≠ 0) (hg_ne : g ≠ 0)
    (hf0 : polyEval2D f 0 0 = 0) (hg0 : polyEval2D g 0 0 = 0) :
    ∃ a : ℝ, ∃ m_f m_g : ℕ,
      1 ≤ m_f ∧ m_f ≤ f.totalDegree ∧ 1 ≤ m_g ∧ m_g ≤ g.totalDegree ∧
      IsMiniRegularInX (polyEval2D (shearPoly a f)) m_f ∧
      IsMiniRegularInX (polyEval2D (shearPoly a g)) m_g := by
  have hprod_ne : leadingDiagPoly f * leadingDiagPoly g ≠ 0 :=
    mul_ne_zero (leadingDiagPoly_ne_zero hf_ne) (leadingDiagPoly_ne_zero hg_ne)
  obtain ⟨a, ha⟩ :=
    Infinite.exists_notMem_finset (leadingDiagPoly f * leadingDiagPoly g).roots.toFinset
  have ha_eval : (leadingDiagPoly f * leadingDiagPoly g).eval a ≠ 0 := by
    intro h0
    apply ha
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hprod_ne]
    exact h0
  rw [Polynomial.eval_mul] at ha_eval
  have haf : (leadingDiagPoly f).eval a ≠ 0 := left_ne_zero_of_mul ha_eval
  have hag : (leadingDiagPoly g).eval a ≠ 0 := right_ne_zero_of_mul ha_eval
  refine ⟨a, minTotalDeg f, minTotalDeg g,
    one_le_minTotalDeg hf_ne hf0, minTotalDeg_le_totalDegree hf_ne,
    one_le_minTotalDeg hg_ne hg0, minTotalDeg_le_totalDegree hg_ne, ?_, ?_⟩
  · refine ⟨analyticAt_polyEval2D (shearPoly a f),
      fun i j hij ↦ taylorCoeff2D_shearPoly_eq_zero_of_lt a hij, ?_⟩
    rw [taylorCoeff2D_polyEval2D, Finsupp.single_zero, add_zero,
      evalXOnly_shearPoly_coeff_minTotalDeg]
    exact haf
  · refine ⟨analyticAt_polyEval2D (shearPoly a g),
      fun i j hij ↦ taylorCoeff2D_shearPoly_eq_zero_of_lt a hij, ?_⟩
    rw [taylorCoeff2D_polyEval2D, Finsupp.single_zero, add_zero,
      evalXOnly_shearPoly_coeff_minTotalDeg]
    exact hag

/-! ### 5. Bi-Lipschitz Shear Invariance of Separation Łojasiewicz Bounds -/

private def shearMap (a : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1, p.2 + a * p.1)

private def shearInvMap (a : ℝ) (q : ℝ × ℝ) : ℝ × ℝ := (q.1, q.2 - a * q.1)

private theorem shearMap_shearInvMap (a : ℝ) (q : ℝ × ℝ) :
    shearMap a (shearInvMap a q) = q := by
  ext <;> simp [shearMap, shearInvMap]

private noncomputable def shearLipConst (a : ℝ) : ℝ := Real.sqrt (2 + 2 * a ^ 2)

private theorem one_le_shearLipConst (a : ℝ) : 1 ≤ shearLipConst a := by
  rw [shearLipConst, ← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg a])

private theorem dist_shearMap_le (a : ℝ) (p q : ℝ × ℝ) :
    dist (euclidPt (shearMap a p)) (euclidPt (shearMap a q)) ≤
      shearLipConst a * dist (euclidPt p) (euclidPt q) := by
  rw [euclidPt_dist, euclidPt_dist, shearLipConst,
    ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 + 2 * a ^ 2)]
  apply Real.sqrt_le_sqrt
  dsimp only [shearMap]
  have h1 : (p.2 + a * p.1 - (q.2 + a * q.1)) ^ 2 ≤
      2 * (p.2 - q.2) ^ 2 + 2 * a ^ 2 * (p.1 - q.1) ^ 2 := by
    have hrewrite : p.2 + a * p.1 - (q.2 + a * q.1) = (p.2 - q.2) + a * (p.1 - q.1) := by ring
    rw [hrewrite]
    nlinarith [sq_nonneg ((p.2 - q.2) - a * (p.1 - q.1))]
  nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2), sq_nonneg a]

private theorem dist_shearInvMap_le (a : ℝ) (p q : ℝ × ℝ) :
    dist (euclidPt (shearInvMap a p)) (euclidPt (shearInvMap a q)) ≤
      shearLipConst a * dist (euclidPt p) (euclidPt q) := by
  have hinv : shearInvMap a = shearMap (-a) := by
    ext p <;> simp [shearInvMap, shearMap, sub_eq_add_neg]
  have hK : shearLipConst (-a) = shearLipConst a := by simp [shearLipConst]
  rw [hinv, ← hK]
  exact dist_shearMap_le (-a) p q

private theorem norm_shearInvMap_le (a : ℝ) (p : ℝ × ℝ) :
    ‖euclidPt (shearInvMap a p)‖ ≤ shearLipConst a * ‖euclidPt p‖ := by
  have h0 : shearInvMap a (0, 0) = (0, 0) := by simp [shearInvMap]
  simpa [h0, euclidPt_zero, dist_zero_right] using dist_shearInvMap_le a p (0, 0)

private theorem setDist_le_shearLipConst_mul_preimage (a : ℝ) (p : ℝ × ℝ) (X : Set (ℝ × ℝ)) :
    setDist p X ≤ shearLipConst a * setDist (shearInvMap a p) (shearMap a ⁻¹' X) := by
  have hK1 : 1 ≤ shearLipConst a := one_le_shearLipConst a
  have hK_pos : 0 < shearLipConst a := zero_lt_one.trans_le hK1
  by_cases hX : X.Nonempty
  · have hpre : (shearMap a ⁻¹' X).Nonempty := by
      obtain ⟨q, hq⟩ := hX
      exact ⟨shearInvMap a q, by simpa [Set.mem_preimage, shearMap_shearInvMap] using hq⟩
    rw [← div_le_iff₀' hK_pos]
    refine le_setDist_of_forall_mem hpre fun w hw ↦ ?_
    rw [div_le_iff₀' hK_pos]
    calc setDist p X
        ≤ dist (euclidPt p) (euclidPt (shearMap a w)) := setDist_le_dist_of_mem hw
      _ = dist (euclidPt (shearMap a (shearInvMap a p))) (euclidPt (shearMap a w)) := by
          rw [shearMap_shearInvMap]
      _ ≤ shearLipConst a * dist (euclidPt (shearInvMap a p)) (euclidPt w) :=
          dist_shearMap_le a (shearInvMap a p) w
  · rw [Set.not_nonempty_iff_eq_empty] at hX
    subst hX
    simp [hK1]

private theorem setDist_preimage_le_shearLipConst_mul (a : ℝ) (p : ℝ × ℝ) (X : Set (ℝ × ℝ)) :
    setDist (shearInvMap a p) (shearMap a ⁻¹' X) ≤ shearLipConst a * setDist p X := by
  have hK1 : 1 ≤ shearLipConst a := one_le_shearLipConst a
  have hK_pos : 0 < shearLipConst a := zero_lt_one.trans_le hK1
  by_cases hX : X.Nonempty
  · rw [← div_le_iff₀' hK_pos]
    refine le_setDist_of_forall_mem hX fun q hq ↦ ?_
    rw [div_le_iff₀' hK_pos]
    have hq_pre : shearInvMap a q ∈ shearMap a ⁻¹' X := by
      simpa [Set.mem_preimage, shearMap_shearInvMap] using hq
    calc setDist (shearInvMap a p) (shearMap a ⁻¹' X)
        ≤ dist (euclidPt (shearInvMap a p)) (euclidPt (shearInvMap a q)) :=
          setDist_le_dist_of_mem hq_pre
      _ ≤ shearLipConst a * dist (euclidPt p) (euclidPt q) := dist_shearInvMap_le a p q
  · rw [Set.not_nonempty_iff_eq_empty] at hX
    subst hX
    simp [hK1]

private theorem zeroLocus2D_shearPoly_eq_preimage (a : ℝ) (f : MvPolynomial (Fin 2) ℝ) :
    zeroLocus2D (polyEval2D (shearPoly a f)) = shearMap a ⁻¹' zeroLocus2D (polyEval2D f) := by
  ext ⟨x, y⟩
  simp only [mem_zeroLocus2D_iff, Set.mem_preimage, polyEval2D_shearPoly, shearMap]

/-- **Bi-Lipschitz invariance of the separation Łojasiewicz bound under linear shear**:
if the sheared curves $V_{\text{shearPoly}\,a\,f}$ and $V_{\text{shearPoly}\,a\,g}$ satisfy a
separation Łojasiewicz bound with exponent $\beta$, then so do $V_f$ and $V_g$ with the same
exponent $\beta$. -/
theorem hasSeparationLojasiewiczBound_of_shear (a : ℝ)
    {f g : MvPolynomial (Fin 2) ℝ} {β : ℝ}
    (h : HasSeparationLojasiewiczBound
      (zeroLocus2D (polyEval2D (shearPoly a f)))
      (zeroLocus2D (polyEval2D (shearPoly a g))) β) :
    HasSeparationLojasiewiczBound
      (zeroLocus2D (polyEval2D f)) (zeroLocus2D (polyEval2D g)) β := by
  rw [hasSeparationLojasiewiczBound_def] at h ⊢
  rcases h with ⟨hβ, C, hC, r, hr, hbound⟩
  let A := zeroLocus2D (polyEval2D f)
  let B := zeroLocus2D (polyEval2D g)
  let K := shearLipConst a
  have hK1 : 1 ≤ K := one_le_shearLipConst a
  have hK_pos : 0 < K := zero_lt_one.trans_le hK1
  have hKβ_pos : 0 < K ^ β := Real.rpow_pos_of_pos hK_pos β
  refine ⟨hβ, C / (K ^ β * K), by positivity, r / K, div_pos hr hK_pos, fun p hp ↦ ?_⟩
  have hp_inv : ‖euclidPt (shearInvMap a p)‖ ≤ r := by
    calc ‖euclidPt (shearInvMap a p)‖
        ≤ K * ‖euclidPt p‖ := norm_shearInvMap_le a p
      _ ≤ K * (r / K) := mul_le_mul_of_nonneg_left hp hK_pos.le
      _ = r := mul_div_cancel₀ r hK_pos.ne'
  have h_shear := hbound (shearInvMap a p) hp_inv
  rw [zeroLocus2D_shearPoly_eq_preimage, zeroLocus2D_shearPoly_eq_preimage,
    ← Set.preimage_inter] at h_shear
  have h_ab : setDist p (A ∩ B) ^ β ≤
      K ^ β * setDist (shearInvMap a p) (shearMap a ⁻¹' (A ∩ B)) ^ β := by
    rw [← Real.mul_rpow hK_pos.le (setDist_nonneg _ _)]
    exact Real.rpow_le_rpow (setDist_nonneg _ _)
      (setDist_le_shearLipConst_mul_preimage a p (A ∩ B)) (zero_le_one.trans hβ)
  have h_sum : setDist (shearInvMap a p) (shearMap a ⁻¹' A) +
      setDist (shearInvMap a p) (shearMap a ⁻¹' B) ≤ K * (setDist p A + setDist p B) := by
    calc setDist (shearInvMap a p) (shearMap a ⁻¹' A) +
          setDist (shearInvMap a p) (shearMap a ⁻¹' B)
        ≤ K * setDist p A + K * setDist p B :=
          add_le_add (setDist_preimage_le_shearLipConst_mul a p A)
            (setDist_preimage_le_shearLipConst_mul a p B)
      _ = K * (setDist p A + setDist p B) := by ring
  calc (C / (K ^ β * K)) * setDist p (A ∩ B) ^ β
      ≤ (C / (K ^ β * K)) *
          (K ^ β * setDist (shearInvMap a p) (shearMap a ⁻¹' (A ∩ B)) ^ β) :=
        mul_le_mul_of_nonneg_left h_ab (by positivity)
    _ = (C * setDist (shearInvMap a p) (shearMap a ⁻¹' (A ∩ B)) ^ β) / K := by
        field_simp [hKβ_pos.ne', hK_pos.ne']
    _ ≤ (setDist (shearInvMap a p) (shearMap a ⁻¹' A) +
          setDist (shearInvMap a p) (shearMap a ⁻¹' B)) / K :=
        div_le_div_of_nonneg_right h_shear hK_pos.le
    _ ≤ (K * (setDist p A + setDist p B)) / K :=
        div_le_div_of_nonneg_right h_sum hK_pos.le
    _ = setDist p A + setDist p B := by
        field_simp [hK_pos.ne']

end Papers.arxiv_2603_15532
