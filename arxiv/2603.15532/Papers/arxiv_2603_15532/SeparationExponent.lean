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

public import Papers.arxiv_2603_15532.NewtonSliding

/-!
# Product Rules and Newton Edge Slope Comparison (Section 3.1)

Formalizes the analytic product rules and Newton edge slope comparison results from Section 3
(`\label{Section3}`) of Phi-Dung Hoang and Hong-Duc Nguyen, *On the separation Łojasiewicz
exponents of real analytic sets in the real plane* (`arXiv:2603.15532v2`):

1. **Two-variable Leibniz rule and mini-regularity of products**: `taylorCoeff2D_mul` and
   `IsMiniRegularInX.mul`.
2. **Multiplicativity of shifted Taylor series and substitution**: `shiftSeries_mul`,
   `substPuiseux_mul`, and `puiseuxOrder_substPuiseux_mul`.
3. **Newton edge slope and edge polynomial of products**: `newtonEdgeSlope_le_of_mul`,
   Equation (12) (`\label{compare-3-tan}`): `min_newtonEdgeSlope_ge_of_dvd`
   ($\min\{\tan\theta_{F_1}, \tan\theta_{G_1}\} \ge \tan\theta_{H_1}$ for $h = \gcd(f, g)$),
   `newtonEdgeSlope_mul`, and `newtonEdgePoly_mul_of_slope_eq`.

## Main declarations

* `Papers.«arxiv-2603.15532».taylorCoeff2D_mul`
* `Papers.«arxiv-2603.15532».IsMiniRegularInX.mul`
* `Papers.«arxiv-2603.15532».shiftSeries_mul`
* `Papers.«arxiv-2603.15532».substPuiseux_mul`
* `Papers.«arxiv-2603.15532».newtonEdgeSlope_le_of_mul`
* `Papers.«arxiv-2603.15532».min_newtonEdgeSlope_ge_of_dvd`
* `Papers.«arxiv-2603.15532».newtonEdgeSlope_mul`
* `Papers.«arxiv-2603.15532».newtonEdgePoly_mul_of_slope_eq`

## Source correspondence

* `Separation_Loj_8.tex`, Section `\label{Section3}`:
  - Eq. `\label{compare-3-tan}` (line 302): `min_newtonEdgeSlope_ge_of_dvd`.
  - Highest Newton edge slope and edge polynomial of $f \cdot g$ (lines 352–353):
    `newtonEdgeSlope_mul`, `newtonEdgePoly_mul_of_slope_eq`.

## Formalization notes

None in this module.
-/

@[expose] public section

open Filter HahnSeries Metric Set Topology
open scoped Polynomial

namespace Papers.arxiv_2603_15532

/-! ### 1. Product Rules for Taylor Coefficients, Shifted Series, and Newton Edge Slopes -/

private theorem sum_range_shift_eq_Icc (g : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), g (k + 1)) = ∑ k ∈ Finset.Icc 1 (n + 1), g k := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 2) = insert (n + 2) (Finset.Icc 1 (n + 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [Finset.sum_range_succ, ih, hIcc, Finset.sum_insert (by simp), add_comm]

private theorem iteratedDeriv_mul_leibniz {u v : ℝ → ℝ} {x : ℝ}
    (hu : ContDiffAt ℝ ⊤ u x) (hv : ContDiffAt ℝ ⊤ v x) (n : ℕ) :
    iteratedDeriv n (fun t ↦ u t * v t) x =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * iteratedDeriv k u x * iteratedDeriv (n - k) v x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hu' : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ⊤ u y := hu.eventually (by simp)
    have hv' : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ⊤ v y := hv.eventually (by simp)
    have hev : (fun y ↦ iteratedDeriv n (fun t ↦ u t * v t) y) =ᶠ[𝓝 x]
        fun y ↦ ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * iteratedDeriv k u y * iteratedDeriv (n - k) v y :=
      (hu'.and hv').mono fun y ⟨huy, hvy⟩ ↦ ih huy hvy
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hdiff_k : ∀ k : ℕ, DifferentiableAt ℝ (iteratedDeriv k u) x := by
      intro k
      have heq : iteratedDeriv k u = fun y ↦ iteratedFDeriv ℝ k u y (fun _ ↦ (1 : ℝ)) := by
        ext y; exact iteratedDeriv_eq_iteratedFDeriv
      rw [heq]
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ) ℝ
        (fun _ ↦ (1 : ℝ))).differentiableAt.comp x
        ((hu.iteratedFDeriv_right (m := 1) (by simp)).differentiableAt one_ne_zero)
    have hdiff_nk : ∀ k : ℕ, DifferentiableAt ℝ (iteratedDeriv (n - k) v) x := by
      intro k
      have heq : iteratedDeriv (n - k) v =
          fun y ↦ iteratedFDeriv ℝ (n - k) v y (fun _ ↦ (1 : ℝ)) := by
        ext y; exact iteratedDeriv_eq_iteratedFDeriv
      rw [heq]
      exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (n - k) ↦ ℝ) ℝ
        (fun _ ↦ (1 : ℝ))).differentiableAt.comp x
        ((hv.iteratedFDeriv_right (m := 1) (by simp)).differentiableAt one_ne_zero)
    have hdiff : ∀ k ∈ Finset.range (n + 1),
        DifferentiableAt ℝ
          (fun y ↦ (n.choose k : ℝ) * iteratedDeriv k u y * iteratedDeriv (n - k) v y) x :=
      fun k _ ↦ ((hdiff_k k).const_mul _).mul (hdiff_nk k)
    rw [deriv_fun_sum hdiff]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        deriv (fun y ↦ (n.choose k : ℝ) * iteratedDeriv k u y * iteratedDeriv (n - k) v y) x =
          (n.choose k : ℝ) * iteratedDeriv (k + 1) u x * iteratedDeriv (n - k) v x +
          (n.choose k : ℝ) * iteratedDeriv k u x * iteratedDeriv (n - k + 1) v x := by
      intro k _
      have h1 := deriv_mul ((hdiff_k k).const_mul (n.choose k : ℝ)) (hdiff_nk k)
      rw [deriv_const_mul _ (hdiff_k k), ← iteratedDeriv_succ, ← iteratedDeriv_succ] at h1
      exact h1
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have hshift : (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * iteratedDeriv (k + 1) u x * iteratedDeriv (n - k) v x) =
        ∑ k ∈ Finset.Icc 1 (n + 1),
          (n.choose (k - 1) : ℝ) * iteratedDeriv k u x * iteratedDeriv (n + 1 - k) v x := by
      have h1 := sum_range_shift_eq_Icc
        (fun k ↦ (n.choose (k - 1) : ℝ) * iteratedDeriv k u x * iteratedDeriv (n + 1 - k) v x) n
      simp only [Nat.succ_sub_succ_eq_sub] at h1
      exact h1
    rw [hshift]
    have hsplit1 : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsplit2 : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have hsplit3 : Finset.range (n + 2) = insert 0 (insert (n + 1) (Finset.Icc 1 n)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit1, Finset.sum_insert (by simp), hsplit2, Finset.sum_insert (by simp),
      hsplit3, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [Nat.add_sub_cancel, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
      iteratedDeriv_zero, Nat.choose_zero_right, Nat.sub_zero]
    have hmid : (∑ k ∈ Finset.Icc 1 n,
        (n.choose (k - 1) : ℝ) * iteratedDeriv k u x * iteratedDeriv (n + 1 - k) v x) +
        ∑ k ∈ Finset.Icc 1 n,
          (n.choose k : ℝ) * iteratedDeriv k u x * iteratedDeriv (n - k + 1) v x =
        ∑ k ∈ Finset.Icc 1 n,
          ((n + 1).choose k : ℝ) * iteratedDeriv k u x * iteratedDeriv (n + 1 - k) v x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_bounds := Finset.mem_Icc.mp hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      have hchoose : (n + 1).choose (m + 1) = n.choose m + n.choose (m + 1) :=
        Nat.choose_succ_succ n m
      have hsub : n - (m + 1) + 1 = n + 1 - (m + 1) := by omega
      simp only [Nat.succ_sub_one, hchoose, Nat.cast_add, hsub]
      ring
    linarith

private theorem iteratedDeriv_snd_eq_iteratedFDeriv {f : ℝ → ℝ → ℝ} {x y : ℝ}
    (hf : ContDiffAt ℝ ⊤ (Function.uncurry f) (x, y)) (j : ℕ) :
    iteratedDeriv j (fun y' ↦ f x y') y =
      iteratedFDeriv ℝ j (Function.uncurry f) (x, y) (fun _ ↦ ((0 : ℝ), (1 : ℝ))) := by
  induction j generalizing y with
  | zero => simp
  | succ j ih =>
    have hf_ev : ∀ᶠ y' in 𝓝 y, ContDiffAt ℝ ⊤ (Function.uncurry f) (x, y') :=
      (continuousAt_const.prodMk continuousAt_id).eventually (hf.eventually (by simp))
    have hev : (fun y' ↦ iteratedDeriv j (fun y'' ↦ f x y'') y') =ᶠ[𝓝 y]
        fun y' ↦ iteratedFDeriv ℝ j (Function.uncurry f) (x, y')
          (fun _ ↦ ((0 : ℝ), (1 : ℝ))) :=
      hf_ev.mono fun y' hy' ↦ ih hy'
    rw [iteratedDeriv_succ, hev.deriv_eq, iteratedFDeriv_succ_apply_left]
    have hdiff_it : DifferentiableAt ℝ (iteratedFDeriv ℝ j (Function.uncurry f)) (x, y) :=
      (hf.iteratedFDeriv_right (m := 1) (by simp)).differentiableAt one_ne_zero
    have hdiff_eval : DifferentiableAt ℝ
        (fun p : ℝ × ℝ ↦ iteratedFDeriv ℝ j (Function.uncurry f) p
          (fun _ ↦ ((0 : ℝ), (1 : ℝ)))) (x, y) :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ ℝ × ℝ) ℝ
        (fun _ ↦ ((0 : ℝ), (1 : ℝ)))).differentiableAt.comp (x, y) hdiff_it
    have hline : HasDerivAt (fun y' : ℝ ↦ (x, y')) ((0 : ℝ), (1 : ℝ)) y :=
      (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
    have hcomp := HasFDerivAt.comp_hasDerivAt y hdiff_eval.hasFDerivAt hline
    change deriv ((fun p : ℝ × ℝ ↦ iteratedFDeriv ℝ j (Function.uncurry f) p
      (fun _ ↦ ((0 : ℝ), (1 : ℝ)))) ∘ (fun y' : ℝ ↦ (x, y'))) y = _
    rw [hcomp.deriv]
    have h1 := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ ℝ × ℝ) ℝ
      (fun _ ↦ ((0 : ℝ), (1 : ℝ)))).hasFDerivAt.comp (x, y) hdiff_it.hasFDerivAt).fderiv
    have hcomp_eq : (fun p : ℝ × ℝ ↦ iteratedFDeriv ℝ j (Function.uncurry f) p
        (fun _ ↦ ((0 : ℝ), (1 : ℝ)))) =
        ⇑(ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ ℝ × ℝ) ℝ
          (fun _ ↦ ((0 : ℝ), (1 : ℝ)))) ∘ iteratedFDeriv ℝ j (Function.uncurry f) := rfl
    rw [hcomp_eq, h1, ContinuousLinearMap.comp_apply]
    rfl

private theorem contDiffAt_iteratedDeriv_snd {f : ℝ → ℝ → ℝ}
    (hf : ContDiffAt ℝ ⊤ (Function.uncurry f) (0, 0)) (j : ℕ) :
    ContDiffAt ℝ ⊤ (fun x ↦ iteratedDeriv j (fun y ↦ f x y) 0) 0 := by
  have hf_ev : ∀ᶠ x in 𝓝 (0 : ℝ), ContDiffAt ℝ ⊤ (Function.uncurry f) (x, 0) :=
    (continuousAt_id.prodMk continuousAt_const).eventually (hf.eventually (by simp))
  have hev : (fun x ↦ iteratedDeriv j (fun y ↦ f x y) 0) =ᶠ[𝓝 (0 : ℝ)]
      fun x ↦ iteratedFDeriv ℝ j (Function.uncurry f) (x, 0) (fun _ ↦ ((0 : ℝ), (1 : ℝ))) :=
    hf_ev.mono fun x hx ↦ iteratedDeriv_snd_eq_iteratedFDeriv hx j
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  have hit : ContDiffAt ℝ ⊤ (iteratedFDeriv ℝ j (Function.uncurry f)) (0, 0) :=
    hf.iteratedFDeriv_right (by simp)
  have heval : ContDiff ℝ ⊤
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ ℝ × ℝ) ℝ
        (fun _ ↦ ((0 : ℝ), (1 : ℝ)))) :=
    ContinuousLinearMap.contDiff _
  have hid0 : ContDiffAt ℝ ⊤ (fun x : ℝ ↦ (x, (0 : ℝ))) 0 :=
    contDiffAt_id.prodMk contDiffAt_const
  exact ContDiffAt.comp (f := fun x : ℝ ↦ (x, (0 : ℝ))) (0 : ℝ)
    (heval.contDiffAt.comp (0, 0) hit) hid0

/-- Leibniz formula for the `(i, j)`-Taylor coefficient of the pointwise product `f * g`. -/
theorem taylorCoeff2D_mul (f g : ℝ → ℝ → ℝ) (hf : AnalyticAt ℝ (Function.uncurry f) (0, 0))
    (hg : AnalyticAt ℝ (Function.uncurry g) (0, 0)) (i j : ℕ) :
    taylorCoeff2D (fun x y ↦ f x y * g x y) i j =
      ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
        taylorCoeff2D f a b * taylorCoeff2D g (i - a) (j - b) := by
  have hfc : ContDiffAt ℝ ⊤ (Function.uncurry f) (0, 0) := hf.contDiffAt
  have hgc : ContDiffAt ℝ ⊤ (Function.uncurry g) (0, 0) := hg.contDiffAt
  have hinner : (fun x ↦ iteratedDeriv j (fun y ↦ f x y * g x y) 0) =ᶠ[𝓝 (0 : ℝ)]
      fun x ↦ ∑ b ∈ Finset.range (j + 1),
        (j.choose b : ℝ) * iteratedDeriv b (fun y ↦ f x y) 0 *
          iteratedDeriv (j - b) (fun y ↦ g x y) 0 := by
    have hfx : ∀ᶠ x in 𝓝 (0 : ℝ), ContDiffAt ℝ ⊤ (Function.uncurry f) (x, 0) :=
      (continuousAt_id.prodMk continuousAt_const).eventually (hfc.eventually (by simp))
    have hgx : ∀ᶠ x in 𝓝 (0 : ℝ), ContDiffAt ℝ ⊤ (Function.uncurry g) (x, 0) :=
      (continuousAt_id.prodMk continuousAt_const).eventually (hgc.eventually (by simp))
    refine (hfx.and hgx).mono fun x ⟨hx1, hx2⟩ ↦ ?_
    have hfy : ContDiffAt ℝ ⊤ (fun y ↦ f x y) 0 :=
      hx1.comp 0 (contDiffAt_const.prodMk contDiffAt_id)
    have hgy : ContDiffAt ℝ ⊤ (fun y ↦ g x y) 0 :=
      hx2.comp 0 (contDiffAt_const.prodMk contDiffAt_id)
    exact iteratedDeriv_mul_leibniz hfy hgy j
  rw [taylorCoeff2D_def, hinner.iteratedDeriv_eq]
  have hdiff_prod : ∀ b ∈ Finset.range (j + 1),
      ContDiffAt ℝ i (fun x ↦ (j.choose b : ℝ) *
        (iteratedDeriv b (fun y ↦ f x y) 0 * iteratedDeriv (j - b) (fun y ↦ g x y) 0)) 0 := by
    intro b _
    exact contDiffAt_const.mul
      (((contDiffAt_iteratedDeriv_snd hfc b).mul
        (contDiffAt_iteratedDeriv_snd hgc (j - b))).of_le (by simp))
  have hfun_eq : (fun x ↦ ∑ b ∈ Finset.range (j + 1),
      (j.choose b : ℝ) * iteratedDeriv b (fun y ↦ f x y) 0 *
        iteratedDeriv (j - b) (fun y ↦ g x y) 0) =
      fun x ↦ ∑ b ∈ Finset.range (j + 1),
        (j.choose b : ℝ) * (iteratedDeriv b (fun y ↦ f x y) 0 *
          iteratedDeriv (j - b) (fun y ↦ g x y) 0) := by
    ext x; refine Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hfun_eq, iteratedDeriv_fun_sum hdiff_prod]
  have hsum_deriv : (∑ b ∈ Finset.range (j + 1),
      iteratedDeriv i (fun x ↦ (j.choose b : ℝ) *
        (iteratedDeriv b (fun y ↦ f x y) 0 * iteratedDeriv (j - b) (fun y ↦ g x y) 0)) 0) =
      ∑ b ∈ Finset.range (j + 1),
        (j.choose b : ℝ) * ∑ a ∈ Finset.range (i + 1),
          (i.choose a : ℝ) * iteratedDeriv a (fun x ↦ iteratedDeriv b (fun y ↦ f x y) 0) 0 *
            iteratedDeriv (i - a) (fun x ↦ iteratedDeriv (j - b) (fun y ↦ g x y) 0) 0 := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [iteratedDeriv_const_mul _ (((contDiffAt_iteratedDeriv_snd hfc b).mul
      (contDiffAt_iteratedDeriv_snd hgc (j - b))).of_le (by simp))]
    congr 1
    exact iteratedDeriv_mul_leibniz
      (contDiffAt_iteratedDeriv_snd hfc b) (contDiffAt_iteratedDeriv_snd hgc (j - b)) i
  rw [hsum_deriv, Finset.sum_comm]
  simp only [Finset.sum_div]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have haj : a ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hbi : b ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  simp only [taylorCoeff2D_def]
  have hci : (i.choose b : ℝ) * (b.factorial : ℝ) * ((i - b).factorial : ℝ) =
      (i.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hbi
  have hcj : (j.choose a : ℝ) * (a.factorial : ℝ) * ((j - a).factorial : ℝ) =
      (j.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial haj
  have hfac_ne : ((b.factorial : ℝ) * (a.factorial : ℝ)) *
      (((i - b).factorial : ℝ) * ((j - a).factorial : ℝ)) ≠ 0 := by
    positivity
  have hfac_ij_ne : ((i.factorial : ℝ) * (j.factorial : ℝ)) ≠ 0 := by
    positivity
  rw [div_mul_div_comm, div_eq_div_iff hfac_ij_ne hfac_ne]
  calc (j.choose a : ℝ) * ((i.choose b : ℝ) *
        iteratedDeriv b (fun x ↦ iteratedDeriv a (fun y ↦ f x y) 0) 0 *
        iteratedDeriv (i - b) (fun x ↦ iteratedDeriv (j - a) (fun y ↦ g x y) 0) 0) *
        ((b.factorial : ℝ) * (a.factorial : ℝ) *
          (((i - b).factorial : ℝ) * ((j - a).factorial : ℝ)))
      = ((i.choose b : ℝ) * (b.factorial : ℝ) * ((i - b).factorial : ℝ)) *
        ((j.choose a : ℝ) * (a.factorial : ℝ) * ((j - a).factorial : ℝ)) *
        (iteratedDeriv b (fun x ↦ iteratedDeriv a (fun y ↦ f x y) 0) 0 *
          iteratedDeriv (i - b) (fun x ↦ iteratedDeriv (j - a) (fun y ↦ g x y) 0) 0) := by
        ring
    _ = iteratedDeriv b (fun x ↦ iteratedDeriv a (fun y ↦ f x y) 0) 0 *
        iteratedDeriv (i - b) (fun x ↦ iteratedDeriv (j - a) (fun y ↦ g x y) 0) 0 *
        ((i.factorial : ℝ) * (j.factorial : ℝ)) := by
        rw [hci, hcj]; ring

/-- If `f` is mini-regular in `x` of order `m₁` and `g` is mini-regular in `x` of order `m₂`,
then `f * g` is mini-regular in `x` of order `m₁ + m₂`. -/
theorem IsMiniRegularInX.mul {f g : ℝ → ℝ → ℝ} {m₁ m₂ : ℕ}
    (hf : IsMiniRegularInX f m₁) (hg : IsMiniRegularInX g m₂) :
    IsMiniRegularInX (fun x y ↦ f x y * g x y) (m₁ + m₂) := by
  refine ⟨hf.1.mul hg.1, fun i j hij ↦ ?_, ?_⟩
  · rw [taylorCoeff2D_mul f g hf.1 hg.1]
    apply Finset.sum_eq_zero; intro a ha
    apply Finset.sum_eq_zero; intro b hb
    have hai : a ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hbj : b ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    by_cases h1 : a + b < m₁
    · rw [hf.2.1 a b h1, zero_mul]
    · have h2 : (i - a) + (j - b) < m₂ := by omega
      rw [hg.2.1 (i - a) (j - b) h2, mul_zero]
  · rw [taylorCoeff2D_mul f g hf.1 hg.1, Finset.range_one]
    rw [Finset.sum_eq_single m₁]
    · rw [Finset.sum_singleton, Nat.add_sub_cancel_left, Nat.sub_zero]
      exact mul_ne_zero hf.2.2 hg.2.2
    · intro a ha hne
      have ha_le : a ≤ m₁ + m₂ := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [Finset.sum_singleton, Nat.sub_zero]
      by_cases h1 : a < m₁
      · rw [hf.2.1 a 0 (by omega), zero_mul]
      · have h2 : m₁ + m₂ - a < m₂ := by omega
        rw [hg.2.1 (m₁ + m₂ - a) 0 (by omega), mul_zero]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot

private theorem puiseuxCoeff_single_zero_mul (z : ℂ) (x : PuiseuxSeries) (r : ℚ) :
    puiseuxCoeff (TauCeti.puiseuxField.single ℂ 0 z * x) r = z * puiseuxCoeff x r := by
  rw [puiseuxCoeff_def, puiseuxCoeff_def, IntermediateField.coe_mul,
    TauCeti.puiseuxField.coe_single, HahnSeries.coeff_single_mul, sub_zero]

private theorem shiftSeries_mul_rhs_term {f g : ℝ → ℝ → ℝ} {ϕ : PuiseuxSeries}
    (hϕ : (0 : WithTop ℚ) < puiseuxOrder ϕ) (k a : ℕ) (hak : a ≤ k) (q : ℚ) :
    let M := k + substTruncationBound ϕ q
    puiseuxCoeff (shiftSeries f ϕ a * shiftSeries g ϕ (k - a)) q =
      ∑ i₁ ∈ Finset.range (k + M + 1), ∑ j₁ ∈ Finset.range (k + M + 1),
        ∑ i₂ ∈ Finset.range (k + M + 1), ∑ j₂ ∈ Finset.range (k + M + 1),
          if a ≤ i₁ ∧ k - a ≤ i₂ then
            ((Nat.choose i₁ a : ℂ) * (taylorCoeff2D f i₁ j₁ : ℂ)) *
              ((Nat.choose i₂ (k - a) : ℂ) * (taylorCoeff2D g i₂ j₂ : ℂ)) *
              puiseuxCoeff (ϕ ^ ((i₁ + i₂) - k) * puiseuxY ^ (j₁ + j₂)) q
          else 0 := by
  intro M
  let B := substTruncationBound ϕ q
  have hB_mono : ∀ r ≤ q, substTruncationBound ϕ r ≤ M := by
    intro r hr
    have h1 : substTruncationBound ϕ r ≤ B := by
      dsimp only [B]
      rw [substTruncationBound_def, substTruncationBound_def]
      exact Int.toNat_le_toNat (Int.ceil_mono (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)))
    omega
  let Sa : PuiseuxSeries :=
    ∑ i₁ ∈ Finset.range (k + M + 1), ∑ j₁ ∈ Finset.range (k + M + 1),
      if a ≤ i₁ then
        TauCeti.puiseuxField.single ℂ 0
          ((Nat.choose i₁ a : ℂ) * (taylorCoeff2D f i₁ j₁ : ℂ)) *
          (ϕ ^ (i₁ - a) * puiseuxY ^ j₁)
      else 0
  let Sb : PuiseuxSeries :=
    ∑ i₂ ∈ Finset.range (k + M + 1), ∑ j₂ ∈ Finset.range (k + M + 1),
      if k - a ≤ i₂ then
        TauCeti.puiseuxField.single ℂ 0
          ((Nat.choose i₂ (k - a) : ℂ) * (taylorCoeff2D g i₂ j₂ : ℂ)) *
          (ϕ ^ (i₂ - (k - a)) * puiseuxY ^ j₂)
      else 0
  have htrunc : ∀ (u : ℝ → ℝ → ℝ) (b : ℕ) (hbk : b ≤ k),
      ∀ r ≤ q, puiseuxCoeff (shiftSeries u ϕ b -
        ∑ i ∈ Finset.range (k + M + 1), ∑ j ∈ Finset.range (k + M + 1),
          if b ≤ i then
            TauCeti.puiseuxField.single ℂ 0
              ((Nat.choose i b : ℂ) * (taylorCoeff2D u i j : ℂ)) *
              (ϕ ^ (i - b) * puiseuxY ^ j)
          else 0) r = 0 := by
    intro u b hbk r hr
    rw [puiseuxCoeff_sub, sub_eq_zero, puiseuxCoeff_shiftSeries,
      shiftCoeffAt_eq_sum_of_le hϕ b r (hB_mono r hr)]
    have hsub_b : Finset.Icc b (b + M) ⊆ Finset.range (k + M + 1) := by
      intro i hi; simp only [Finset.mem_Icc] at hi; exact Finset.mem_range.mpr (by omega)
    rw [puiseuxCoeff_def, AddSubmonoidClass.coe_finsetSum, HahnSeries.coeff_sum]
    rw [← Finset.sum_subset hsub_b]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hbi : b ≤ i := (Finset.mem_Icc.mp hi).1
      rw [AddSubmonoidClass.coe_finsetSum, HahnSeries.coeff_sum]
      rw [← Finset.sum_subset (Finset.range_mono (by omega : M + 1 ≤ k + M + 1))]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [ite_eq_left_iff.mpr (fun nh ↦ absurd hbi nh)]
        exact (puiseuxCoeff_single_zero_mul _ _ r).symm
      · intro j _ hjnot
        have hjgt : B < j := by
          simp only [Finset.mem_range] at hjnot; dsimp only [M, B] at hjnot; omega
        have hBr : substTruncationBound ϕ r ≤ B := by
          dsimp only [B]
          rw [substTruncationBound_def, substTruncationBound_def]
          exact Int.toNat_le_toNat
            (Int.ceil_mono (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)))
        rw [ite_eq_left_iff.mpr (fun nh ↦ absurd hbi nh)]
        change puiseuxCoeff _ r = 0
        rw [puiseuxCoeff_single_zero_mul,
          puiseuxCoeff_pow_mul_puiseuxY_pow_eq_zero_of_gt hϕ (by omega), mul_zero]
    · intro i _ hinot
      rw [AddSubmonoidClass.coe_finsetSum, HahnSeries.coeff_sum]
      apply Finset.sum_eq_zero; intro j _
      by_cases hbi : b ≤ i
      · have higt : b + M < i := by
          by_contra hle; exact hinot (Finset.mem_Icc.mpr ⟨hbi, by omega⟩)
        have hBr : substTruncationBound ϕ r ≤ B := by
          dsimp only [B]
          rw [substTruncationBound_def, substTruncationBound_def]
          exact Int.toNat_le_toNat
            (Int.ceil_mono (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)))
        rw [ite_eq_left_iff.mpr (fun nh ↦ absurd hbi nh)]
        change puiseuxCoeff _ r = 0
        rw [puiseuxCoeff_single_zero_mul,
          puiseuxCoeff_pow_mul_puiseuxY_pow_eq_zero_of_gt hϕ (by dsimp only [M, B] at higt; omega),
          mul_zero]
      · rw [ite_eq_right_iff.mpr (fun nh ↦ absurd nh hbi)]; simp
  have hSa_nn : (0 : WithTop ℚ) ≤ puiseuxOrder Sa := by
    change ((0 : ℚ) : WithTop ℚ) ≤ puiseuxOrder Sa
    rw [coe_le_puiseuxOrder_iff]; intro r hr
    dsimp only [Sa]
    rw [puiseuxCoeff_def, AddSubmonoidClass.coe_finsetSum, HahnSeries.coeff_sum]
    apply Finset.sum_eq_zero; intro i₁ _
    rw [AddSubmonoidClass.coe_finsetSum, HahnSeries.coeff_sum]
    apply Finset.sum_eq_zero; intro j₁ _
    split_ifs with ha1
    · change puiseuxCoeff _ r = 0
      rw [puiseuxCoeff_single_zero_mul]
      have h0 : puiseuxCoeff (ϕ ^ (i₁ - a) * puiseuxY ^ j₁) r = 0 := by
        refine (coe_le_puiseuxOrder_iff.mp (le_trans ?_
          (le_puiseuxOrder_pow_mul_puiseuxY_pow hϕ (i₁ - a) j₁))) r hr
        rw [WithTop.coe_le_coe]
        exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      rw [h0, mul_zero]
    · simp
  have hdiff1 : puiseuxCoeff ((shiftSeries f ϕ a - Sa) * shiftSeries g ϕ (k - a)) q = 0 :=
    puiseuxCoeff_mul_eq_zero_of_left_vanish
      (zero_le_puiseuxOrder_shiftSeries g ϕ (k - a)) (htrunc f a hak)
  have hdiff2 : puiseuxCoeff (Sa * (shiftSeries g ϕ (k - a) - Sb)) q = 0 := by
    rw [mul_comm]
    exact puiseuxCoeff_mul_eq_zero_of_left_vanish hSa_nn (htrunc g (k - a) (Nat.sub_le k a))
  have hprod_eq : puiseuxCoeff (shiftSeries f ϕ a * shiftSeries g ϕ (k - a)) q =
      puiseuxCoeff (Sa * Sb) q := by
    have hid : shiftSeries f ϕ a * shiftSeries g ϕ (k - a) =
        (shiftSeries f ϕ a - Sa) * shiftSeries g ϕ (k - a) +
          Sa * (shiftSeries g ϕ (k - a) - Sb) + Sa * Sb := by ring
    rw [hid, puiseuxCoeff_add, puiseuxCoeff_add, hdiff1, hdiff2, zero_add, zero_add]
  rw [hprod_eq]
  dsimp only [Sa, Sb]
  rw [Finset.sum_mul, puiseuxCoeff_def, AddSubmonoidClass.coe_finsetSum, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  rw [Finset.sum_mul, AddSubmonoidClass.coe_finsetSum, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [Finset.mul_sum, AddSubmonoidClass.coe_finsetSum, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
  rw [Finset.mul_sum, AddSubmonoidClass.coe_finsetSum, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
  by_cases hcond : a ≤ i₁ ∧ k - a ≤ i₂
  · rcases hcond with ⟨ha1, hb2⟩
    rw [ite_eq_left_iff.mpr (fun nh ↦ absurd ha1 nh),
      ite_eq_left_iff.mpr (fun nh ↦ absurd hb2 nh),
      ite_eq_left_iff.mpr (fun nh ↦ absurd ⟨ha1, hb2⟩ nh)]
    have hexp : i₁ - a + (i₂ - (k - a)) = i₁ + i₂ - k := by omega
    have hs_mul : TauCeti.puiseuxField.single ℂ 0
        ((Nat.choose i₁ a : ℂ) * (taylorCoeff2D f i₁ j₁ : ℂ)) *
        TauCeti.puiseuxField.single ℂ 0
        ((Nat.choose i₂ (k - a) : ℂ) * (taylorCoeff2D g i₂ j₂ : ℂ)) =
        TauCeti.puiseuxField.single ℂ 0
          (((Nat.choose i₁ a : ℂ) * (taylorCoeff2D f i₁ j₁ : ℂ)) *
            ((Nat.choose i₂ (k - a) : ℂ) * (taylorCoeff2D g i₂ j₂ : ℂ))) := by
      ext r
      simp only [puiseuxCoeff_def, IntermediateField.coe_mul,
        TauCeti.puiseuxField.coe_single, HahnSeries.coeff_single_mul,
        HahnSeries.coeff_single, sub_zero]
      split_ifs <;> simp
    have hterm_eq : (TauCeti.puiseuxField.single ℂ 0
        ((Nat.choose i₁ a : ℂ) * (taylorCoeff2D f i₁ j₁ : ℂ)) *
        (ϕ ^ (i₁ - a) * puiseuxY ^ j₁)) *
        (TauCeti.puiseuxField.single ℂ 0
        ((Nat.choose i₂ (k - a) : ℂ) * (taylorCoeff2D g i₂ j₂ : ℂ)) *
        (ϕ ^ (i₂ - (k - a)) * puiseuxY ^ j₂)) =
        TauCeti.puiseuxField.single ℂ 0
          (((Nat.choose i₁ a : ℂ) * (taylorCoeff2D f i₁ j₁ : ℂ)) *
            ((Nat.choose i₂ (k - a) : ℂ) * (taylorCoeff2D g i₂ j₂ : ℂ))) *
          (ϕ ^ (i₁ + i₂ - k) * puiseuxY ^ (j₁ + j₂)) := by
      rw [← hs_mul, ← hexp, pow_add, pow_add]; ring
    change puiseuxCoeff _ q = _
    rw [hterm_eq, puiseuxCoeff_single_zero_mul]
  · rw [ite_eq_right_iff.mpr (fun nh ↦ absurd nh hcond)]
    by_cases ha1 : a ≤ i₁
    · have hb2 : ¬ k - a ≤ i₂ := fun hb2 ↦ hcond ⟨ha1, hb2⟩
      rw [ite_eq_left_iff.mpr (fun nh ↦ absurd ha1 nh),
        ite_eq_right_iff.mpr (fun nh ↦ absurd nh hb2), mul_zero]; simp
    · rw [ite_eq_right_iff.mpr (fun nh ↦ absurd nh ha1), zero_mul]; simp

private theorem vandermonde_complex_if (k i₁ i₂ : ℕ) :
    (∑ a ∈ Finset.range (k + 1),
      if a ≤ i₁ ∧ k - a ≤ i₂ then (i₁.choose a : ℂ) * (i₂.choose (k - a) : ℂ) else 0) =
    if k ≤ i₁ + i₂ then ((i₁ + i₂).choose k : ℂ) else 0 := by
  have hnat : (∑ a ∈ Finset.range (k + 1),
      if a ≤ i₁ ∧ k - a ≤ i₂ then i₁.choose a * i₂.choose (k - a) else 0) =
      ∑ a ∈ Finset.range (k + 1), i₁.choose a * i₂.choose (k - a) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs with h
    · rfl
    · by_cases ha1 : a ≤ i₁
      · have hb2 : ¬ k - a ≤ i₂ := fun hb2 ↦ h ⟨ha1, hb2⟩
        rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hb2), mul_zero]
      · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge ha1), zero_mul]
  have hcast : (∑ a ∈ Finset.range (k + 1),
      if a ≤ i₁ ∧ k - a ≤ i₂ then (i₁.choose a : ℂ) * (i₂.choose (k - a) : ℂ) else 0) =
      ((∑ a ∈ Finset.range (k + 1),
        if a ≤ i₁ ∧ k - a ≤ i₂ then i₁.choose a * i₂.choose (k - a) else 0 : ℕ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs <;> simp
  have hanti : (∑ a ∈ Finset.range (k + 1), i₁.choose a * i₂.choose (k - a)) =
      (i₁ + i₂).choose k := by
    rw [Nat.add_choose_eq, Finset.Nat.antidiagonal_eq_map, Finset.sum_map]
    rfl
  rw [hcast, hnat, hanti]
  split_ifs with hki
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

private theorem sum_swap6 {α : Type*} [AddCommMonoid α] (N : ℕ)
    (F : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → α) :
    (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
      ∑ i₁ ∈ Finset.range N, ∑ j₁ ∈ Finset.range N,
        ∑ i₂ ∈ Finset.range N, ∑ j₂ ∈ Finset.range N, F i j i₁ j₁ i₂ j₂) =
    ∑ i₁ ∈ Finset.range N, ∑ j₁ ∈ Finset.range N,
      ∑ i₂ ∈ Finset.range N, ∑ j₂ ∈ Finset.range N,
        ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, F i j i₁ j₁ i₂ j₂ := by
  have hstep4 : ∀ (G : ℕ → ℕ → ℕ → ℕ → ℕ → α),
      (∑ i ∈ Finset.range N, ∑ a ∈ Finset.range N,
        ∑ b ∈ Finset.range N, ∑ c ∈ Finset.range N, ∑ d ∈ Finset.range N, G i a b c d) =
      ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N,
        ∑ c ∈ Finset.range N, ∑ d ∈ Finset.range N, ∑ i ∈ Finset.range N, G i a b c d := by
    intro G
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  have h1 : (∑ j ∈ Finset.range N, ∑ i ∈ Finset.range N,
      ∑ i₁ ∈ Finset.range N, ∑ j₁ ∈ Finset.range N,
        ∑ i₂ ∈ Finset.range N, ∑ j₂ ∈ Finset.range N, F i j i₁ j₁ i₂ j₂) =
      ∑ j ∈ Finset.range N, ∑ i₁ ∈ Finset.range N, ∑ j₁ ∈ Finset.range N,
        ∑ i₂ ∈ Finset.range N, ∑ j₂ ∈ Finset.range N,
          ∑ i ∈ Finset.range N, F i j i₁ j₁ i₂ j₂ :=
    Finset.sum_congr rfl fun j _ ↦ hstep4 (fun i i₁ j₁ i₂ j₂ ↦ F i j i₁ j₁ i₂ j₂)
  rw [h1, hstep4 (fun j i₁ j₁ i₂ j₂ ↦ ∑ i ∈ Finset.range N, F i j i₁ j₁ i₂ j₂)]
  refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦
    Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
  exact Finset.sum_comm

/-- Multiplicativity of `shiftSeries` under pointwise product of analytic germs:
`shiftSeries (f * g) ϕ k` equals the Cauchy sum over `a ≤ k` of
`shiftSeries f ϕ a * shiftSeries g ϕ (k - a)`. -/
theorem shiftSeries_mul (f g : ℝ → ℝ → ℝ) (hf : AnalyticAt ℝ (Function.uncurry f) (0, 0))
    (hg : AnalyticAt ℝ (Function.uncurry g) (0, 0)) {ϕ : PuiseuxSeries}
    (hϕ : (0 : WithTop ℚ) < puiseuxOrder ϕ) (k : ℕ) :
    shiftSeries (fun x y ↦ f x y * g x y) ϕ k =
      ∑ a ∈ Finset.range (k + 1), shiftSeries f ϕ a * shiftSeries g ϕ (k - a) := by
  ext q
  rw [puiseuxCoeff_shiftSeries, puiseuxCoeff_def, AddSubmonoidClass.coe_finsetSum,
    HahnSeries.coeff_sum]
  let B := substTruncationBound ϕ q
  let M := k + B
  rw [shiftCoeffAt_eq_sum_of_le hϕ k q (Nat.le_add_left B k)]
  have hsub_rng : Finset.Icc k (k + M) ⊆ Finset.range (k + M + 1) := fun i hi ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2)
  have hlhs_rng : (∑ i ∈ Finset.Icc k (k + M), ∑ j ∈ Finset.range (M + 1),
      ((Nat.choose i k : ℂ) * (taylorCoeff2D (fun x y ↦ f x y * g x y) i j : ℂ)) *
        puiseuxCoeff (ϕ ^ (i - k) * puiseuxY ^ j) q) =
      ∑ i ∈ Finset.range (k + M + 1), ∑ j ∈ Finset.range (k + M + 1),
        if k ≤ i then
          ((Nat.choose i k : ℂ) * (taylorCoeff2D (fun x y ↦ f x y * g x y) i j : ℂ)) *
            puiseuxCoeff (ϕ ^ (i - k) * puiseuxY ^ j) q
        else 0 := by
    rw [← Finset.sum_subset hsub_rng]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hki : k ≤ i := (Finset.mem_Icc.mp hi).1
      rw [← Finset.sum_subset (Finset.range_mono (by omega : M + 1 ≤ k + M + 1))]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [ite_eq_left_iff.mpr (fun nh ↦ absurd hki nh)]
      · intro j _ hjnot
        have hjgt : B < j := by
          simp only [Finset.mem_range] at hjnot; dsimp only [M] at hjnot; omega
        rw [puiseuxCoeff_pow_mul_puiseuxY_pow_eq_zero_of_gt hϕ (by omega), mul_zero,
          ite_eq_left_iff.mpr (fun nh ↦ absurd hki nh)]
    · intro i hi hinot
      have hki : ¬ k ≤ i := by
        simp only [Finset.mem_range] at hi; simp only [Finset.mem_Icc] at hinot; omega
      apply Finset.sum_eq_zero; intro j _; rw [ite_eq_right_iff.mpr (fun nh ↦ absurd nh hki)]
  rw [hlhs_rng]
  have hrhs_eq : (∑ a ∈ Finset.range (k + 1),
      ((shiftSeries f ϕ a * shiftSeries g ϕ (k - a) : PuiseuxSeries) : HahnSeries ℚ ℂ).coeff q) =
      ∑ i₁ ∈ Finset.range (k + M + 1), ∑ j₁ ∈ Finset.range (k + M + 1),
        ∑ i₂ ∈ Finset.range (k + M + 1), ∑ j₂ ∈ Finset.range (k + M + 1),
          if k ≤ i₁ + i₂ then
            ((Nat.choose (i₁ + i₂) k : ℂ) * (taylorCoeff2D f i₁ j₁ : ℂ) *
              (taylorCoeff2D g i₂ j₂ : ℂ)) *
              puiseuxCoeff (ϕ ^ ((i₁ + i₂) - k) * puiseuxY ^ (j₁ + j₂)) q
          else 0 := by
    have hcongr := Finset.sum_congr rfl fun a ha ↦
      shiftSeries_mul_rhs_term (f := f) (g := g) hϕ k a
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)) q
    change (∑ a ∈ Finset.range (k + 1),
      puiseuxCoeff (shiftSeries f ϕ a * shiftSeries g ϕ (k - a)) q) = _
    rw [hcongr]
    simp_rw [Finset.sum_comm (s := Finset.range (k + 1))]
    refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦
      Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
    have hfactor : (∑ a ∈ Finset.range (k + 1),
        if a ≤ i₁ ∧ k - a ≤ i₂ then
          ((Nat.choose i₁ a : ℂ) * (taylorCoeff2D f i₁ j₁ : ℂ)) *
            ((Nat.choose i₂ (k - a) : ℂ) * (taylorCoeff2D g i₂ j₂ : ℂ)) *
            puiseuxCoeff (ϕ ^ ((i₁ + i₂) - k) * puiseuxY ^ (j₁ + j₂)) q
        else 0) =
        (∑ a ∈ Finset.range (k + 1),
          if a ≤ i₁ ∧ k - a ≤ i₂ then (i₁.choose a : ℂ) * (i₂.choose (k - a) : ℂ) else 0) *
          ((taylorCoeff2D f i₁ j₁ : ℂ) * (taylorCoeff2D g i₂ j₂ : ℂ) *
            puiseuxCoeff (ϕ ^ ((i₁ + i₂) - k) * puiseuxY ^ (j₁ + j₂)) q) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      split_ifs <;> ring
    rw [hfactor, vandermonde_complex_if k i₁ i₂]
    split_ifs <;> ring
  rw [hrhs_eq]
  have hlhs_exp : (∑ i ∈ Finset.range (k + M + 1), ∑ j ∈ Finset.range (k + M + 1),
      if k ≤ i then
        ((Nat.choose i k : ℂ) * (taylorCoeff2D (fun x y ↦ f x y * g x y) i j : ℂ)) *
          puiseuxCoeff (ϕ ^ (i - k) * puiseuxY ^ j) q
      else 0) =
      ∑ i ∈ Finset.range (k + M + 1), ∑ j ∈ Finset.range (k + M + 1),
        ∑ i₁ ∈ Finset.range (k + M + 1), ∑ j₁ ∈ Finset.range (k + M + 1),
          ∑ i₂ ∈ Finset.range (k + M + 1), ∑ j₂ ∈ Finset.range (k + M + 1),
            if i₁ + i₂ = i ∧ j₁ + j₂ = j ∧ k ≤ i then
              ((Nat.choose i k : ℂ) * (taylorCoeff2D f i₁ j₁ : ℂ) *
                (taylorCoeff2D g i₂ j₂ : ℂ)) *
                puiseuxCoeff (ϕ ^ (i - k) * puiseuxY ^ j) q
            else 0 := by
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    have hiM : i ≤ k + M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hjM : j ≤ k + M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [taylorCoeff2D_mul f g hf hg i j]
    push_cast
    by_cases hki : k ≤ i
    · rw [ite_eq_left_iff.mpr (fun nh ↦ absurd hki nh), Finset.mul_sum, Finset.sum_mul]
      rw [← Finset.sum_subset (Finset.range_mono (by omega : i + 1 ≤ k + M + 1))]
      · refine Finset.sum_congr rfl fun i₁ hi₁ ↦ ?_
        have hi₁_le : i₁ ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi₁)
        rw [Finset.mul_sum, Finset.sum_mul]
        rw [← Finset.sum_subset (Finset.range_mono (by omega : j + 1 ≤ k + M + 1))]
        · refine Finset.sum_congr rfl fun j₁ hj₁ ↦ ?_
          have hj₁_le : j₁ ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₁)
          rw [Finset.sum_eq_single (i - i₁)]
          · rw [Finset.sum_eq_single (j - j₁)]
            · have hi_eq : i₁ + (i - i₁) = i := Nat.add_sub_of_le hi₁_le
              have hj_eq : j₁ + (j - j₁) = j := Nat.add_sub_of_le hj₁_le
              rw [ite_eq_left_iff.mpr (fun nh ↦ absurd ⟨hi_eq, hj_eq, hki⟩ nh)]; ring
            · intro j₂ _ hj₂_ne
              rw [ite_eq_right_iff.mpr (fun (h : i₁ + (i - i₁) = i ∧ j₁ + j₂ = j ∧ k ≤ i) ↦
                False.elim (hj₂_ne (by omega)))]
            · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
          · intro i₂ _ hi₂_ne
            apply Finset.sum_eq_zero; intro j₂ _
            rw [ite_eq_right_iff.mpr (fun (h : i₁ + i₂ = i ∧ j₁ + j₂ = j ∧ k ≤ i) ↦
              False.elim (hi₂_ne (by omega)))]
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        · intro j₁ _ hj₁_not
          have hj₁_gt : j < j₁ := by simp only [Finset.mem_range] at hj₁_not; omega
          apply Finset.sum_eq_zero; intro i₂ _
          apply Finset.sum_eq_zero; intro j₂ _
          rw [ite_eq_right_iff.mpr (fun (h : i₁ + i₂ = i ∧ j₁ + j₂ = j ∧ k ≤ i) ↦ by omega)]
      · intro i₁ _ hi₁_not
        have hi₁_gt : i < i₁ := by simp only [Finset.mem_range] at hi₁_not; omega
        apply Finset.sum_eq_zero; intro j₁ _
        apply Finset.sum_eq_zero; intro i₂ _
        apply Finset.sum_eq_zero; intro j₂ _
        rw [ite_eq_right_iff.mpr (fun (h : i₁ + i₂ = i ∧ j₁ + j₂ = j ∧ k ≤ i) ↦ by omega)]
    · rw [ite_eq_right_iff.mpr (fun nh ↦ absurd nh hki)]
      symm
      apply Finset.sum_eq_zero; intro i₁ _; apply Finset.sum_eq_zero; intro j₁ _
      apply Finset.sum_eq_zero; intro i₂ _; apply Finset.sum_eq_zero; intro j₂ _
      rw [ite_eq_right_iff.mpr (fun (h : i₁ + i₂ = i ∧ j₁ + j₂ = j ∧ k ≤ i) ↦
        False.elim (hki h.2.2))]
  rw [hlhs_exp, sum_swap6]
  refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦
    Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
  by_cases hki : k ≤ i₁ + i₂
  · rw [ite_eq_left_iff.mpr (fun nh ↦ absurd hki nh)]
    by_cases hsum_le : i₁ + i₂ ≤ k + M ∧ j₁ + j₂ ≤ k + M
    · rw [Finset.sum_eq_single (i₁ + i₂)]
      · rw [Finset.sum_eq_single (j₁ + j₂)]
        · rw [ite_eq_left_iff.mpr (fun nh ↦ absurd ⟨rfl, rfl, hki⟩ nh)]
        · intro j _ hjne
          rw [ite_eq_right_iff.mpr (fun (h : i₁ + i₂ = i₁ + i₂ ∧ j₁ + j₂ = j ∧ k ≤ i₁ + i₂) ↦
            False.elim (hjne h.2.1.symm))]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · intro i _ hine
        apply Finset.sum_eq_zero; intro j _
        rw [ite_eq_right_iff.mpr (fun (h : i₁ + i₂ = i ∧ j₁ + j₂ = j ∧ k ≤ i) ↦
          False.elim (hine h.1.symm))]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · have hgt_B : B < (i₁ + i₂ - k) + (j₁ + j₂) := by
        dsimp only [M] at hsum_le; omega
      have hcoeff0 : puiseuxCoeff (ϕ ^ (i₁ + i₂ - k) * puiseuxY ^ (j₁ + j₂)) q = 0 :=
        puiseuxCoeff_pow_mul_puiseuxY_pow_eq_zero_of_gt hϕ hgt_B
      rw [hcoeff0, mul_zero]
      apply Finset.sum_eq_zero; intro i _
      apply Finset.sum_eq_zero; intro j _
      split_ifs with hcond
      · rcases hcond with ⟨rfl, rfl, _⟩; rw [hcoeff0, mul_zero]
      · rfl
  · rw [ite_eq_right_iff.mpr (fun nh ↦ absurd nh hki)]
    apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro j _
    rw [ite_eq_right_iff.mpr (fun (h : i₁ + i₂ = i ∧ j₁ + j₂ = j ∧ k ≤ i) ↦
      False.elim (by rcases h with ⟨rfl, _, hk'⟩; exact hki hk'))]

/-- Product rule for `substPuiseux`: `(f * g)(ϕ(y), y) = f(ϕ(y), y) * g(ϕ(y), y)`. -/
theorem substPuiseux_mul (f g : ℝ → ℝ → ℝ) (hf : AnalyticAt ℝ (Function.uncurry f) (0, 0))
    (hg : AnalyticAt ℝ (Function.uncurry g) (0, 0)) {ϕ : PuiseuxSeries}
    (hϕ : (0 : WithTop ℚ) < puiseuxOrder ϕ) :
    substPuiseux (fun x y ↦ f x y * g x y) ϕ = substPuiseux f ϕ * substPuiseux g ϕ := by
  rw [substPuiseux_def, shiftSeries_mul f g hf hg hϕ 0]
  simp [substPuiseux_def]

/-- Order of product substitution `ord((f * g)(ϕ(y), y)) = ord f(ϕ(y), y) + ord g(ϕ(y), y)`. -/
theorem puiseuxOrder_substPuiseux_mul (f g : ℝ → ℝ → ℝ)
    (hf : AnalyticAt ℝ (Function.uncurry f) (0, 0))
    (hg : AnalyticAt ℝ (Function.uncurry g) (0, 0)) {ϕ : PuiseuxSeries}
    (hϕ : (0 : WithTop ℚ) < puiseuxOrder ϕ) :
    puiseuxOrder (substPuiseux (fun x y ↦ f x y * g x y) ϕ) =
      puiseuxOrder (substPuiseux f ϕ) + puiseuxOrder (substPuiseux g ϕ) := by
  rw [substPuiseux_mul f g hf hg hϕ, puiseuxOrder_mul]

/-- Leading-term product formula for Puiseux series: if `ord A ≥ r₁` and `ord B ≥ r₂`, then
the `(r₁ + r₂)`-coefficient of `A * B` equals `puiseuxCoeff A r₁ * puiseuxCoeff B r₂`. -/
private theorem puiseuxCoeff_mul_of_ge_order {A B : PuiseuxSeries} {r₁ r₂ : ℚ}
    (hA : (r₁ : WithTop ℚ) ≤ puiseuxOrder A) (hB : (r₂ : WithTop ℚ) ≤ puiseuxOrder B) :
    puiseuxCoeff (A * B) (r₁ + r₂) = puiseuxCoeff A r₁ * puiseuxCoeff B r₂ := by
  classical
  rw [puiseuxCoeff_def, Subalgebra.coe_mul, HahnSeries.coeff_mul]
  rw [Finset.sum_eq_single (r₁, r₂)]
  · rfl
  · intro p hp hne
    have hp_sum : p.1 + p.2 = r₁ + r₂ := (Finset.mem_antidiagonal.mp hp).2.2
    by_cases h1 : p.1 < r₁
    · have h0 : ((A : HahnSeries ℚ ℂ).coeff p.1) = 0 := (coe_le_puiseuxOrder_iff.mp hA) p.1 h1
      rw [h0, zero_mul]
    · push Not at h1
      have h2 : p.2 < r₂ := by
        by_contra h2ge; push Not at h2ge
        apply hne; ext <;> dsimp only <;> linarith
      have h0 : ((B : HahnSeries ℚ ℂ).coeff p.2) = 0 := (coe_le_puiseuxOrder_iff.mp hB) p.2 h2
      rw [h0, mul_zero]
  · intro hnot
    by_cases hA0 : ((A : HahnSeries ℚ ℂ).coeff r₁) = 0
    · dsimp only; rw [hA0, zero_mul]
    · by_cases hB0 : ((B : HahnSeries ℚ ℂ).coeff r₂) = 0
      · dsimp only; rw [hB0, mul_zero]
      · exfalso; apply hnot
        rw [Finset.mem_antidiagonal]
        exact ⟨(HahnSeries.mem_support _ _).mpr hA0,
               (HahnSeries.mem_support _ _).mpr hB0, rfl⟩

/-- If `f = h * q` near `(0, 0)` with `f` mini-regular of order `m_f`, `h` mini-regular of order
`m_h`, `q` analytic at `(0, 0)`, and `f(ϕ(y), y) ≠ 0`, then `tan θ_{H_1} ≤ tan θ_{F_1}`. -/
theorem newtonEdgeSlope_le_of_mul {f h q : ℝ → ℝ → ℝ} {m_f m_h : ℕ}
    (hf : IsMiniRegularInX f m_f) (hh : IsMiniRegularInX h m_h)
    (hq : AnalyticAt ℝ (Function.uncurry q) (0, 0))
    (hf0 : f 0 0 = 0) (hh0 : h 0 0 = 0)
    (heq : ∀ x y, f x y = h x y * q x y)
    {ϕ : PuiseuxSeries} (hϕ : (0 : WithTop ℚ) < puiseuxOrder ϕ)
    (hf_not_root : substPuiseux f ϕ ≠ 0) :
    newtonEdgeSlope h ϕ m_h ≤ newtonEdgeSlope f ϕ m_f := by
  have hfeq : (fun x y ↦ h x y * q x y) = f := funext fun x ↦ funext fun y ↦ (heq x y).symm
  have hsub_mul : substPuiseux f ϕ = substPuiseux h ϕ * substPuiseux q ϕ := by
    rw [← hfeq]; exact substPuiseux_mul h q hh.1 hq hϕ
  have hh_not_root : substPuiseux h ϕ ≠ 0 := by
    intro h0; apply hf_not_root; rw [hsub_mul, h0, zero_mul]
  have hq_not_root : substPuiseux q ϕ ≠ 0 := by
    intro h0; apply hf_not_root; rw [hsub_mul, h0, mul_zero]
  obtain ⟨hf_ord, hhf_ord⟩ := exists_puiseuxOrder_eq_coe hf_not_root
  obtain ⟨hh_ord, hhh_ord⟩ := exists_puiseuxOrder_eq_coe hh_not_root
  obtain ⟨hq_ord, hhq_ord⟩ := exists_puiseuxOrder_eq_coe hq_not_root
  have hord_sum : hf_ord = hh_ord + hq_ord := by
    have h1 : (hf_ord : WithTop ℚ) = ((hh_ord + hq_ord : ℚ) : WithTop ℚ) := by
      rw [WithTop.coe_add, ← hhf_ord, ← hhh_ord, ← hhq_ord, hsub_mul, puiseuxOrder_mul]
    exact WithTop.coe_inj.mp h1
  have hm_le : m_h ≤ m_f := by
    by_contra hlt
    push Not at hlt
    have hfm0 : taylorCoeff2D f m_f 0 = 0 := by
      rw [← hfeq, taylorCoeff2D_mul h q hh.1 hq]
      apply Finset.sum_eq_zero; intro a ha
      apply Finset.sum_eq_zero; intro b hb
      have ha_le : a ≤ m_f := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hb0 : b = 0 := Nat.lt_one_iff.mp (Finset.mem_range.mp hb)
      rw [hh.2.1 a b (by omega), zero_mul]
    exact hf.2.2 hfm0
  obtain ⟨_, hs_h_pos, hdot_h_ge, _, k₀, hk₀, hdot_k₀⟩ := newtonEdgeSlope_spec hh hh0 hhh_ord
  obtain ⟨_, _, hdot_f_ge, _, _⟩ := newtonEdgeSlope_spec hf hf0 hhf_ord
  have hk₀_1 : 1 ≤ k₀ := (Finset.mem_Icc.mp hk₀).1
  have hk₀_mf : k₀ ≤ m_f := (Finset.mem_Icc.mp hk₀).2.trans hm_le
  have hk₀_pos : (0 : ℚ) < (k₀ : ℚ) := Nat.cast_pos.mpr (by omega)
  let s_h := newtonEdgeSlope h ϕ m_h
  let s_f := newtonEdgeSlope f ϕ m_f
  by_cases hq_all : ∀ (a : ℕ) (r : ℚ), 1 ≤ a → newtonDotCoeff q ϕ a r ≠ 0 →
      hq_ord < r + (a : ℚ) * s_h
  · have hdot_f_k₀ : newtonDotCoeff f ϕ k₀ (hf_ord - (k₀ : ℚ) * s_h) ≠ 0 := by
      rw [newtonDotCoeff_def, ← hfeq, shiftSeries_mul h q hh.1 hq hϕ k₀,
        puiseuxCoeff_def, AddSubmonoidClass.coe_finsetSum, HahnSeries.coeff_sum]
      rw [Finset.sum_eq_single k₀]
      · have h_ord_k₀ : puiseuxOrder (shiftSeries h ϕ k₀) =
            ((hh_ord - (k₀ : ℚ) * s_h : ℚ) : WithTop ℚ) := by
          rw [puiseuxOrder_eq_coe_iff]
          refine ⟨hdot_k₀, fun r hr ↦ ?_⟩
          by_contra hne
          have hle := hdot_h_ge k₀ r hk₀_1 hne
          linarith
        have hq0_ord : puiseuxOrder (shiftSeries q ϕ 0) = (hq_ord : WithTop ℚ) := by
          rw [← substPuiseux_def]; exact hhq_ord
        have hmul_ord : puiseuxOrder (shiftSeries h ϕ k₀ * shiftSeries q ϕ (k₀ - k₀)) =
            ((hf_ord - (k₀ : ℚ) * s_h : ℚ) : WithTop ℚ) := by
          rw [Nat.sub_self, puiseuxOrder_mul, h_ord_k₀, hq0_ord, ← WithTop.coe_add]
          congr 1; linarith
        intro h0
        exact (puiseuxOrder_eq_coe_iff.mp hmul_ord).1 h0
      · intro a ha hne
        have ha_le : a ≤ k₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have hka_pos : 1 ≤ k₀ - a := by omega
        apply (coe_lt_puiseuxOrder_iff.mp _) _ le_rfl
        rw [puiseuxOrder_mul]
        have hh_a : ((hh_ord - (a : ℚ) * s_h : ℚ) : WithTop ℚ) ≤
            puiseuxOrder (shiftSeries h ϕ a) := by
          by_cases ha0 : a = 0
          · subst ha0
            rw [← substPuiseux_def, hhh_ord]; simp
          · rw [coe_le_puiseuxOrder_iff]; intro r hr; by_contra hne'
            have hle := hdot_h_ge a r (Nat.pos_of_ne_zero ha0) hne'
            linarith
        have hq_ka : ((hq_ord - ((k₀ - a : ℕ) : ℚ) * s_h : ℚ) : WithTop ℚ) <
            puiseuxOrder (shiftSeries q ϕ (k₀ - a)) := by
          rw [coe_lt_puiseuxOrder_iff]; intro r hr; by_contra hne'
          have hlt := hq_all (k₀ - a) r hka_pos hne'
          linarith
        have hsum_eq : ((hf_ord - (k₀ : ℚ) * s_h : ℚ) : WithTop ℚ) =
            ((hh_ord - (a : ℚ) * s_h : ℚ) : WithTop ℚ) +
              ((hq_ord - ((k₀ - a : ℕ) : ℚ) * s_h : ℚ) : WithTop ℚ) := by
          rw [← WithTop.coe_add, WithTop.coe_inj, Nat.cast_sub ha_le]
          linarith
        rw [hsum_eq]
        exact WithTop.add_lt_add_of_le_of_lt WithTop.coe_ne_top hh_a hq_ka
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    have hle := hdot_f_ge k₀ (hf_ord - (k₀ : ℚ) * s_h) hk₀_1 hdot_f_k₀
    have hmul_le : (k₀ : ℚ) * s_h ≤ (k₀ : ℚ) * s_f := by linarith
    exact (mul_le_mul_iff_of_pos_left hk₀_pos).mp hmul_le
  · push Not at hq_all
    obtain ⟨a₀, r₀, ha₀_1, hdot_q_r₀, hr₀_le⟩ := hq_all
    have ha₀_pos : (0 : ℚ) < (a₀ : ℚ) := Nat.cast_pos.mpr (by omega)
    let B_q : ℕ := Int.toNat ⌈hq_ord / s_h⌉ + 1
    have ha_le_Bq : ∀ (a : ℕ) (r : ℚ), newtonDotCoeff q ϕ a r ≠ 0 →
        r + (a : ℚ) * s_h ≤ hq_ord → a ≤ B_q := by
      intro a r hdot hr_le
      have hr_nn : 0 ≤ r := by
        by_contra hrneg; push Not at hrneg
        exact hdot ((coe_le_puiseuxOrder_iff.mp (zero_le_puiseuxOrder_shiftSeries q ϕ a)) _ hrneg)
      have ha_div : (a : ℚ) ≤ hq_ord / s_h := by
        rw [le_div_iff₀ hs_h_pos]; linarith
      have ha_ceil : ((a : ℕ) : ℤ) ≤ ⌈hq_ord / s_h⌉ := Int.le_ceil_iff.mpr (by
        have : ((a : ℤ) : ℚ) - 1 < hq_ord / s_h := by push_cast; linarith
        exact_mod_cast this)
      dsimp only [B_q]; omega
    let S_q := (Finset.Icc 1 B_q).biUnion fun a ↦
      ((supportLtFinset (shiftSeries q ϕ a) (hq_ord + 1)).filter (fun r ↦ r ≤ hq_ord)).image
        fun r ↦ (hq_ord - r) / (a : ℚ)
    have hr₀_le_hq : r₀ ≤ hq_ord := by
      have : 0 ≤ (a₀ : ℚ) * s_h := mul_nonneg ha₀_pos.le hs_h_pos.le
      linarith
    have hmem_Sq : (hq_ord - r₀) / (a₀ : ℚ) ∈ S_q := by
      rw [Finset.mem_biUnion]
      refine ⟨a₀, Finset.mem_Icc.mpr ⟨ha₀_1, ha_le_Bq a₀ r₀ hdot_q_r₀ hr₀_le⟩,
        Finset.mem_image.mpr ⟨r₀, ?_, rfl⟩⟩
      rw [Finset.mem_filter, mem_supportLtFinset_iff]
      exact ⟨⟨hdot_q_r₀, by linarith⟩, hr₀_le_hq⟩
    have hne_Sq : S_q.Nonempty := ⟨_, hmem_Sq⟩
    let s_q := S_q.max' hne_Sq
    have hsh_le_sq : s_h ≤ s_q := by
      have h1 : (hq_ord - r₀) / (a₀ : ℚ) ≤ s_q := Finset.le_max' S_q _ hmem_Sq
      rw [div_le_iff₀ ha₀_pos] at h1
      have h2 : (a₀ : ℚ) * s_h ≤ (a₀ : ℚ) * s_q := by linarith
      exact (mul_le_mul_iff_of_pos_left ha₀_pos).mp h2
    have hmax_Sq := Finset.max'_mem S_q hne_Sq
    rw [Finset.mem_biUnion] at hmax_Sq
    obtain ⟨a₁, ha₁_mem, hmax_Sq'⟩ := hmax_Sq
    rw [Finset.mem_image] at hmax_Sq'
    obtain ⟨r₁, hr₁_mem, hr₁_eq⟩ := hmax_Sq'
    rw [Finset.mem_filter, mem_supportLtFinset_iff] at hr₁_mem
    have ha₁_1 : 1 ≤ a₁ := (Finset.mem_Icc.mp ha₁_mem).1
    have ha₁_pos : (0 : ℚ) < (a₁ : ℚ) := Nat.cast_pos.mpr (by omega)
    have hr₁_val : r₁ = hq_ord - (a₁ : ℚ) * s_q := by
      dsimp only [s_q]; rw [← hr₁_eq]; field_simp [ha₁_pos.ne']; ring
    have hdot_q_a₁ : newtonDotCoeff q ϕ a₁ (hq_ord - (a₁ : ℚ) * s_q) ≠ 0 :=
      hr₁_val ▸ hr₁_mem.1.1
    have hdot_q_ge : ∀ (a : ℕ) (r : ℚ), 1 ≤ a → newtonDotCoeff q ϕ a r ≠ 0 →
        hq_ord ≤ r + (a : ℚ) * s_q := by
      intro a r ha1 hdot
      have hapos : (0 : ℚ) < (a : ℚ) := Nat.cast_pos.mpr (by omega)
      have hsq_pos : 0 ≤ s_q := hs_h_pos.le.trans hsh_le_sq
      by_cases hrh : r + (a : ℚ) * s_h ≤ hq_ord
      · have hrhq : r ≤ hq_ord := by
          have : 0 ≤ (a : ℚ) * s_h := mul_nonneg hapos.le hs_h_pos.le
          linarith
        have hmem : (hq_ord - r) / (a : ℚ) ∈ S_q := by
          rw [Finset.mem_biUnion]
          refine ⟨a, Finset.mem_Icc.mpr ⟨ha1, ha_le_Bq a r hdot hrh⟩,
            Finset.mem_image.mpr ⟨r, ?_, rfl⟩⟩
          rw [Finset.mem_filter, mem_supportLtFinset_iff]
          exact ⟨⟨hdot, by linarith⟩, hrhq⟩
        have hle := Finset.le_max' S_q _ hmem
        rw [div_le_iff₀ hapos] at hle
        linarith
      · push Not at hrh
        have : (a : ℚ) * s_h ≤ (a : ℚ) * s_q := mul_le_mul_of_nonneg_left hsh_le_sq hapos.le
        linarith
    by_cases hsh_lt : s_h < s_q
    · have hdot_f_a₁ : newtonDotCoeff f ϕ a₁ (hf_ord - (a₁ : ℚ) * s_q) ≠ 0 := by
        rw [newtonDotCoeff_def, ← hfeq, shiftSeries_mul h q hh.1 hq hϕ a₁,
          puiseuxCoeff_def, AddSubmonoidClass.coe_finsetSum, HahnSeries.coeff_sum]
        rw [Finset.sum_eq_single 0]
        · have hh0_ord : puiseuxOrder (shiftSeries h ϕ 0) = (hh_ord : WithTop ℚ) := by
            rw [← substPuiseux_def]; exact hhh_ord
          have hq_a₁_ord : puiseuxOrder (shiftSeries q ϕ a₁) =
              ((hq_ord - (a₁ : ℚ) * s_q : ℚ) : WithTop ℚ) := by
            rw [puiseuxOrder_eq_coe_iff]
            refine ⟨hdot_q_a₁, fun r hr ↦ ?_⟩
            by_contra hne
            have hle := hdot_q_ge a₁ r ha₁_1 hne
            linarith
          have hmul_ord : puiseuxOrder (shiftSeries h ϕ 0 * shiftSeries q ϕ (a₁ - 0)) =
              ((hf_ord - (a₁ : ℚ) * s_q : ℚ) : WithTop ℚ) := by
            rw [Nat.sub_zero, puiseuxOrder_mul, hh0_ord, hq_a₁_ord, ← WithTop.coe_add]
            congr 1; linarith
          intro h0
          exact (puiseuxOrder_eq_coe_iff.mp hmul_ord).1 h0
        · intro a ha hne
          have ha_pos : 1 ≤ a := Nat.pos_of_ne_zero hne
          have ha_le_a₁ : a ≤ a₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          apply (coe_lt_puiseuxOrder_iff.mp _) _ le_rfl
          rw [puiseuxOrder_mul]
          have hh_a : ((hh_ord - (a : ℚ) * s_h : ℚ) : WithTop ℚ) ≤
              puiseuxOrder (shiftSeries h ϕ a) := by
            rw [coe_le_puiseuxOrder_iff]; intro r hr; by_contra hne'
            have hle := hdot_h_ge a r ha_pos hne'
            linarith
          have hq_a₁a : ((hq_ord - ((a₁ - a : ℕ) : ℚ) * s_q : ℚ) : WithTop ℚ) ≤
              puiseuxOrder (shiftSeries q ϕ (a₁ - a)) := by
            by_cases ha_eq : a₁ - a = 0
            · rw [ha_eq, ← substPuiseux_def, hhq_ord]; simp
            · rw [coe_le_puiseuxOrder_iff]; intro r hr; by_contra hne'
              have hle := hdot_q_ge (a₁ - a) r (Nat.pos_of_ne_zero ha_eq) hne'
              linarith
          have hstrict : ((hf_ord - (a₁ : ℚ) * s_q : ℚ) : WithTop ℚ) <
              ((hh_ord - (a : ℚ) * s_h : ℚ) : WithTop ℚ) +
                ((hq_ord - ((a₁ - a : ℕ) : ℚ) * s_q : ℚ) : WithTop ℚ) := by
            rw [← WithTop.coe_add, WithTop.coe_lt_coe, Nat.cast_sub ha_le_a₁]
            have hap : (0 : ℚ) < (a : ℚ) := Nat.cast_pos.mpr ha_pos
            have : (0 : ℚ) < (a : ℚ) * (s_q - s_h) := mul_pos hap (sub_pos.mpr hsh_lt)
            linarith
          exact lt_of_lt_of_le hstrict (add_le_add hh_a hq_a₁a)
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ a₁)) hnot
      have hle := hdot_f_ge a₁ (hf_ord - (a₁ : ℚ) * s_q) ha₁_1 hdot_f_a₁
      have hmul_le : (a₁ : ℚ) * s_q ≤ (a₁ : ℚ) * s_f := by linarith
      exact hsh_le_sq.trans ((mul_le_mul_iff_of_pos_left ha₁_pos).mp hmul_le)
    · have hsh_eq : s_h = s_q := le_antisymm hsh_le_sq (not_lt.mp hsh_lt)
      let P_h : ℂ[X] := ∑ a ∈ Finset.range (m_h + 1),
        Polynomial.monomial a (newtonDotCoeff h ϕ a (hh_ord - (a : ℚ) * s_h))
      let P_q : ℂ[X] := ∑ b ∈ Finset.range (B_q + 1),
        Polynomial.monomial b (newtonDotCoeff q ϕ b (hq_ord - (b : ℚ) * s_h))
      have hPh_coeff : ∀ a : ℕ, P_h.coeff a =
          if a ≤ m_h then newtonDotCoeff h ϕ a (hh_ord - (a : ℚ) * s_h) else 0 := by
        intro a
        change (Polynomial.lcoeff ℂ a) P_h = _
        rw [map_sum]
        by_cases ham : a ≤ m_h
        · rw [Finset.sum_eq_single a]
          · simp [ham]
          · intro x _ hxa; simp [Polynomial.coeff_monomial, hxa]
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        · simp only [ham, ↓reduceIte]
          apply Finset.sum_eq_zero; intro x hx
          have hxm : x ≤ m_h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
          have hne : x ≠ a := by omega
          simp [Polynomial.coeff_monomial, hne]
      have hPq_coeff : ∀ b : ℕ, P_q.coeff b =
          if b ≤ B_q then newtonDotCoeff q ϕ b (hq_ord - (b : ℚ) * s_h) else 0 := by
        intro b
        change (Polynomial.lcoeff ℂ b) P_q = _
        rw [map_sum]
        by_cases hbk : b ≤ B_q
        · rw [Finset.sum_eq_single b]
          · simp [hbk]
          · intro x _ hxb; simp [Polynomial.coeff_monomial, hxb]
          · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
        · simp only [hbk, ↓reduceIte]
          apply Finset.sum_eq_zero; intro x hx
          have hxk : x ≤ B_q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
          have hne : x ≠ b := by omega
          simp [Polynomial.coeff_monomial, hne]
      have hPh_ne : P_h ≠ 0 := by
        intro h0
        have hc := congrArg (fun p : ℂ[X] ↦ p.coeff k₀) h0
        rw [hPh_coeff, ite_eq_left_iff.mpr (fun nh ↦ absurd (Finset.mem_Icc.mp hk₀).2 nh),
          Polynomial.coeff_zero] at hc
        exact hdot_k₀ hc
      have hPq_ne : P_q ≠ 0 := by
        intro h0
        have hc := congrArg (fun p : ℂ[X] ↦ p.coeff 0) h0
        rw [hPq_coeff, ite_eq_left_iff.mpr (fun nh ↦ absurd (Nat.zero_le B_q) nh),
          Polynomial.coeff_zero] at hc
        simp only [Nat.cast_zero, zero_mul, sub_zero, newtonDotCoeff_def, ← substPuiseux_def] at hc
        exact (puiseuxOrder_eq_coe_iff.mp hhq_ord).1 hc
      let d₀ := P_h.natDegree + P_q.natDegree
      have hPh_deg_le : P_h.natDegree ≤ m_h := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro N hN
        rw [hPh_coeff, ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega))]
      have hPq_deg_le : P_q.natDegree ≤ B_q := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro N hN
        rw [hPq_coeff, ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega))]
      have hk₀_deg : k₀ ≤ P_h.natDegree := by
        refine Polynomial.le_natDegree_of_ne_zero ?_
        rw [hPh_coeff, ite_eq_left_iff.mpr (fun nh ↦ absurd (Finset.mem_Icc.mp hk₀).2 nh)]
        exact hdot_k₀
      have hd₀_pos : 1 ≤ d₀ := by dsimp only [d₀]; omega
      have hd₀_pos_q : (0 : ℚ) < (d₀ : ℚ) := Nat.cast_pos.mpr (by omega)
      have hprod_coeff : (P_h * P_q).coeff d₀ ≠ 0 := by
        have hdeg_mul : (P_h * P_q).natDegree = d₀ := Polynomial.natDegree_mul hPh_ne hPq_ne
        rw [← hdeg_mul]
        exact Polynomial.leadingCoeff_ne_zero.mpr (mul_ne_zero hPh_ne hPq_ne)
      have hprod_sum : (P_h * P_q).coeff d₀ =
          ∑ a ∈ Finset.range (d₀ + 1), P_h.coeff a * P_q.coeff (d₀ - a) := by
        rw [Polynomial.coeff_mul, Finset.Nat.antidiagonal_eq_map, Finset.sum_map]
        rfl
      have hdot_f_d₀ : newtonDotCoeff f ϕ d₀ (hf_ord - (d₀ : ℚ) * s_h) ≠ 0 := by
        rw [newtonDotCoeff_def, ← hfeq, shiftSeries_mul h q hh.1 hq hϕ d₀,
          puiseuxCoeff_def, AddSubmonoidClass.coe_finsetSum, HahnSeries.coeff_sum]
        rw [hprod_sum] at hprod_coeff
        intro hzero
        apply hprod_coeff
        rw [← hzero]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have ha_le : a ≤ d₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have hq_ge : ((hq_ord - ((d₀ - a : ℕ) : ℚ) * s_h : ℚ) : WithTop ℚ) ≤
            puiseuxOrder (shiftSeries q ϕ (d₀ - a)) := by
          by_cases hb0 : d₀ - a = 0
          · rw [hb0, ← substPuiseux_def, hhq_ord]; simp
          · rw [coe_le_puiseuxOrder_iff]; intro r hr; by_contra hne'
            have hle := hdot_q_ge (d₀ - a) r (Nat.pos_of_ne_zero hb0) hne'
            rw [← hsh_eq] at hle
            linarith
        have hsum_r : ((hf_ord - (d₀ : ℚ) * s_h : ℚ) : WithTop ℚ) =
            ((hh_ord - (a : ℚ) * s_h : ℚ) : WithTop ℚ) +
              ((hq_ord - ((d₀ - a : ℕ) : ℚ) * s_h : ℚ) : WithTop ℚ) := by
          rw [← WithTop.coe_add, WithTop.coe_inj, Nat.cast_sub ha_le]; linarith
        rw [hPh_coeff, hPq_coeff]
        by_cases ham : a ≤ m_h
        · have hh_ge : ((hh_ord - (a : ℚ) * s_h : ℚ) : WithTop ℚ) ≤
              puiseuxOrder (shiftSeries h ϕ a) := by
            by_cases ha0 : a = 0
            · subst ha0; rw [← substPuiseux_def, hhh_ord]; simp
            · rw [coe_le_puiseuxOrder_iff]; intro r hr; by_contra hne'
              have hle := hdot_h_ge a r (Nat.pos_of_ne_zero ha0) hne'
              linarith
          by_cases hbk : d₀ - a ≤ B_q
          · rw [ite_eq_left_iff.mpr (fun nh ↦ absurd ham nh),
              ite_eq_left_iff.mpr (fun nh ↦ absurd hbk nh)]
            have hsum_q : (hh_ord - (a : ℚ) * s_h) + (hq_ord - ((d₀ - a : ℕ) : ℚ) * s_h) =
                hf_ord - (d₀ : ℚ) * s_h := by
              rw [Nat.cast_sub ha_le]; linarith
            have hc_mul := puiseuxCoeff_mul_of_ge_order hh_ge hq_ge
            rw [hsum_q] at hc_mul
            exact hc_mul.symm
          · rw [ite_eq_right_iff.mpr (fun nh ↦ absurd nh hbk), mul_zero]
            symm
            apply (coe_lt_puiseuxOrder_iff.mp _) _ le_rfl
            rw [puiseuxOrder_mul]
            have hq_gt : ((hq_ord - ((d₀ - a : ℕ) : ℚ) * s_h : ℚ) : WithTop ℚ) <
                puiseuxOrder (shiftSeries q ϕ (d₀ - a)) := by
              rw [coe_lt_puiseuxOrder_iff]; intro r hr; by_contra hne'
              have hle_b := ha_le_Bq (d₀ - a) r hne' (by linarith)
              omega
            rw [hsum_r]
            exact WithTop.add_lt_add_of_le_of_lt WithTop.coe_ne_top hh_ge hq_gt
        · rw [ite_eq_right_iff.mpr (fun nh ↦ absurd nh ham), zero_mul]
          symm
          apply (coe_lt_puiseuxOrder_iff.mp _) _ le_rfl
          rw [puiseuxOrder_mul]
          have hh_gt : ((hh_ord - (a : ℚ) * s_h : ℚ) : WithTop ℚ) <
              puiseuxOrder (shiftSeries h ϕ a) := by
            obtain ⟨_, _, _, hdot_h_gt, _⟩ := newtonEdgeSlope_spec hh hh0 hhh_ord
            rw [coe_lt_puiseuxOrder_iff]; intro r hr; by_contra hne'
            have hgt := hdot_h_gt a r (by omega) hne'
            linarith
          rw [hsum_r]
          exact WithTop.add_lt_add_of_lt_of_le WithTop.coe_ne_top hh_gt hq_ge
      have hle := hdot_f_ge d₀ (hf_ord - (d₀ : ℚ) * s_h) hd₀_pos hdot_f_d₀
      have hmul_le : (d₀ : ℚ) * s_h ≤ (d₀ : ℚ) * s_f := by linarith
      exact (mul_le_mul_iff_of_pos_left hd₀_pos_q).mp hmul_le

/-- **Equation (12) (`\label{compare-3-tan}`, line 302)**: if $h = \gcd(f, g)$ divides $f$ and $g$
near $(0, 0)$ (so $f = h \cdot q_1$ and $g = h \cdot q_2$ with $q_1, q_2$ analytic at $(0, 0)$),
and $\phi$ is not a Newton–Puiseux root of $f$ or $g$, then
$\min\{\tan\theta_{F_1}, \tan\theta_{G_1}\} \ge \tan\theta_{H_1}$. -/
theorem min_newtonEdgeSlope_ge_of_dvd {f g h : ℝ → ℝ → ℝ} {m_f m_g m_h : ℕ}
    (hf : IsMiniRegularInX f m_f) (hg : IsMiniRegularInX g m_g) (hh : IsMiniRegularInX h m_h)
    (hf0 : f 0 0 = 0) (hg0 : g 0 0 = 0) (hh0 : h 0 0 = 0)
    (h_dvd_f : ∃ q₁, AnalyticAt ℝ (Function.uncurry q₁) (0, 0) ∧ ∀ x y, f x y = h x y * q₁ x y)
    (h_dvd_g : ∃ q₂, AnalyticAt ℝ (Function.uncurry q₂) (0, 0) ∧ ∀ x y, g x y = h x y * q₂ x y)
    {ϕ : PuiseuxSeries} (hϕ : (0 : WithTop ℚ) < puiseuxOrder ϕ)
    (hf_not_root : substPuiseux f ϕ ≠ 0) (hg_not_root : substPuiseux g ϕ ≠ 0) :
    newtonEdgeSlope h ϕ m_h ≤ min (newtonEdgeSlope f ϕ m_f) (newtonEdgeSlope g ϕ m_g) := by
  obtain ⟨q₁, hq₁, heq₁⟩ := h_dvd_f
  obtain ⟨q₂, hq₂, heq₂⟩ := h_dvd_g
  exact le_min
    (newtonEdgeSlope_le_of_mul hf hh hq₁ hf0 hh0 heq₁ hϕ hf_not_root)
    (newtonEdgeSlope_le_of_mul hg hh hq₂ hg0 hh0 heq₂ hϕ hg_not_root)

/-- For mini-regular analytic germs $f, g$ vanishing at $(0, 0)$ and $\phi$ not a root of $f$ or
$g$, the highest Newton edge slope of $f \cdot g$ relative to $\phi$ equals
$\max\{\tan\theta_{F_1}, \tan\theta_{G_1}\}$. -/
theorem newtonEdgeSlope_mul {f g : ℝ → ℝ → ℝ} {m_f m_g : ℕ}
    (hf : IsMiniRegularInX f m_f) (hg : IsMiniRegularInX g m_g)
    (hf0 : f 0 0 = 0) (hg0 : g 0 0 = 0)
    {ϕ : PuiseuxSeries} (hϕ : (0 : WithTop ℚ) < puiseuxOrder ϕ)
    (hf_not_root : substPuiseux f ϕ ≠ 0) (hg_not_root : substPuiseux g ϕ ≠ 0) :
    newtonEdgeSlope (fun x y ↦ f x y * g x y) ϕ (m_f + m_g) =
      max (newtonEdgeSlope f ϕ m_f) (newtonEdgeSlope g ϕ m_g) := by
  have hfg : IsMiniRegularInX (fun x y ↦ f x y * g x y) (m_f + m_g) := hf.mul hg
  have hfg0 : f 0 0 * g 0 0 = 0 := by simp [hf0]
  have hfg_not_root : substPuiseux (fun x y ↦ f x y * g x y) ϕ ≠ 0 := by
    rw [substPuiseux_mul f g hf.1 hg.1 hϕ]
    exact mul_ne_zero hf_not_root hg_not_root
  have h_ge : max (newtonEdgeSlope f ϕ m_f) (newtonEdgeSlope g ϕ m_g) ≤
      newtonEdgeSlope (fun x y ↦ f x y * g x y) ϕ (m_f + m_g) :=
    max_le
      (newtonEdgeSlope_le_of_mul hfg hf hg.1 hfg0 hf0 (fun _ _ ↦ rfl) hϕ hfg_not_root)
      (newtonEdgeSlope_le_of_mul hfg hg hf.1 hfg0 hg0 (fun _ _ ↦ mul_comm _ _) hϕ hfg_not_root)
  refine le_antisymm ?_ h_ge
  obtain ⟨hf_ord, hhf_ord⟩ := exists_puiseuxOrder_eq_coe hf_not_root
  obtain ⟨hg_ord, hhg_ord⟩ := exists_puiseuxOrder_eq_coe hg_not_root
  have hhfg_ord : puiseuxOrder (substPuiseux (fun x y ↦ f x y * g x y) ϕ) =
      ((hf_ord + hg_ord : ℚ) : WithTop ℚ) := by
    rw [substPuiseux_mul f g hf.1 hg.1 hϕ, puiseuxOrder_mul, hhf_ord, hhg_ord, ← WithTop.coe_add]
  obtain ⟨_, _, hdot_f_ge, _, _⟩ := newtonEdgeSlope_spec hf hf0 hhf_ord
  obtain ⟨_, _, hdot_g_ge, _, _⟩ := newtonEdgeSlope_spec hg hg0 hhg_ord
  obtain ⟨_, _, _, _, k₀, hk₀, hdot_k₀⟩ := newtonEdgeSlope_spec hfg hfg0 hhfg_ord
  have hk₀_1 : 1 ≤ k₀ := (Finset.mem_Icc.mp hk₀).1
  have hk₀_pos : (0 : ℚ) < (k₀ : ℚ) := Nat.cast_pos.mpr (by omega)
  let s_fg := newtonEdgeSlope (fun x y ↦ f x y * g x y) ϕ (m_f + m_g)
  let s_m := max (newtonEdgeSlope f ϕ m_f) (newtonEdgeSlope g ϕ m_g)
  rw [newtonDotCoeff_def, shiftSeries_mul f g hf.1 hg.1 hϕ k₀,
    puiseuxCoeff_def, AddSubmonoidClass.coe_finsetSum, HahnSeries.coeff_sum] at hdot_k₀
  have hex : ∃ a ∈ Finset.range (k₀ + 1),
      puiseuxCoeff (shiftSeries f ϕ a * shiftSeries g ϕ (k₀ - a))
        (hf_ord + hg_ord - (k₀ : ℚ) * s_fg) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hdot_k₀ (Finset.sum_eq_zero hall)
  obtain ⟨a, ha, hne_a⟩ := hex
  have ha_le : a ≤ k₀ := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hf_a : ((hf_ord - (a : ℚ) * s_m : ℚ) : WithTop ℚ) ≤
      puiseuxOrder (shiftSeries f ϕ a) := by
    by_cases ha0 : a = 0
    · subst ha0; rw [← substPuiseux_def, hhf_ord]; simp
    · rw [coe_le_puiseuxOrder_iff]; intro r hr; by_contra hne'
      have hle := hdot_f_ge a r (Nat.pos_of_ne_zero ha0) hne'
      have hs : (a : ℚ) * newtonEdgeSlope f ϕ m_f ≤ (a : ℚ) * s_m :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)
      linarith
  have hg_ka : ((hg_ord - ((k₀ - a : ℕ) : ℚ) * s_m : ℚ) : WithTop ℚ) ≤
      puiseuxOrder (shiftSeries g ϕ (k₀ - a)) := by
    by_cases hka0 : k₀ - a = 0
    · rw [hka0, ← substPuiseux_def, hhg_ord]; simp
    · rw [coe_le_puiseuxOrder_iff]; intro r hr; by_contra hne'
      have hle := hdot_g_ge (k₀ - a) r (Nat.pos_of_ne_zero hka0) hne'
      have hs : ((k₀ - a : ℕ) : ℚ) * newtonEdgeSlope g ϕ m_g ≤ ((k₀ - a : ℕ) : ℚ) * s_m :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _)
      linarith
  have hprod_le : ((hf_ord + hg_ord - (k₀ : ℚ) * s_m : ℚ) : WithTop ℚ) ≤
      puiseuxOrder (shiftSeries f ϕ a * shiftSeries g ϕ (k₀ - a)) := by
    rw [puiseuxOrder_mul]
    have hsum_q : ((hf_ord + hg_ord - (k₀ : ℚ) * s_m : ℚ) : WithTop ℚ) =
        ((hf_ord - (a : ℚ) * s_m : ℚ) : WithTop ℚ) +
          ((hg_ord - ((k₀ - a : ℕ) : ℚ) * s_m : ℚ) : WithTop ℚ) := by
      rw [← WithTop.coe_add, WithTop.coe_inj, Nat.cast_sub ha_le]; linarith
    rw [hsum_q]
    exact add_le_add hf_a hg_ka
  have hle_ord : hf_ord + hg_ord - (k₀ : ℚ) * s_m ≤ hf_ord + hg_ord - (k₀ : ℚ) * s_fg := by
    by_contra hlt; push Not at hlt
    exact hne_a ((coe_le_puiseuxOrder_iff.mp hprod_le) _ hlt)
  have hmul_le : (k₀ : ℚ) * s_fg ≤ (k₀ : ℚ) * s_m := by linarith
  exact (mul_le_mul_iff_of_pos_left hk₀_pos).mp hmul_le

/-- When $\tan\theta_{F_1} = \tan\theta_{G_1}$, the highest Newton edge polynomial of $f \cdot g$
relative to $\phi$ factors as $\mathcal{E}_{F_1} \cdot \mathcal{E}_{G_1}$. -/
theorem newtonEdgePoly_mul_of_slope_eq {f g : ℝ → ℝ → ℝ} {m_f m_g : ℕ}
    (hf : IsMiniRegularInX f m_f) (hg : IsMiniRegularInX g m_g)
    (hf0 : f 0 0 = 0) (hg0 : g 0 0 = 0)
    {ϕ : PuiseuxSeries} (hϕ : (0 : WithTop ℚ) < puiseuxOrder ϕ)
    (hf_not_root : substPuiseux f ϕ ≠ 0) (hg_not_root : substPuiseux g ϕ ≠ 0)
    (hslope : newtonEdgeSlope f ϕ m_f = newtonEdgeSlope g ϕ m_g) :
    newtonEdgePoly (fun x y ↦ f x y * g x y) ϕ (m_f + m_g) =
      newtonEdgePoly f ϕ m_f * newtonEdgePoly g ϕ m_g := by
  have hfg : IsMiniRegularInX (fun x y ↦ f x y * g x y) (m_f + m_g) := hf.mul hg
  have hfg0 : f 0 0 * g 0 0 = 0 := by simp [hf0]
  obtain ⟨hf_ord, hhf_ord⟩ := exists_puiseuxOrder_eq_coe hf_not_root
  obtain ⟨hg_ord, hhg_ord⟩ := exists_puiseuxOrder_eq_coe hg_not_root
  have hhfg_ord : puiseuxOrder (substPuiseux (fun x y ↦ f x y * g x y) ϕ) =
      ((hf_ord + hg_ord : ℚ) : WithTop ℚ) := by
    rw [substPuiseux_mul f g hf.1 hg.1 hϕ, puiseuxOrder_mul, hhf_ord, hhg_ord, ← WithTop.coe_add]
  obtain ⟨_, _, hdot_f_ge, hdot_f_gt, _⟩ := newtonEdgeSlope_spec hf hf0 hhf_ord
  obtain ⟨_, _, hdot_g_ge, hdot_g_gt, _⟩ := newtonEdgeSlope_spec hg hg0 hhg_ord
  let s := newtonEdgeSlope f ϕ m_f
  have hs_fg : newtonEdgeSlope (fun x y ↦ f x y * g x y) ϕ (m_f + m_g) = s := by
    rw [newtonEdgeSlope_mul hf hg hf0 hg0 hϕ hf_not_root hg_not_root, ← hslope, max_self]
  have hcoeff_poly : ∀ (u : ℝ → ℝ → ℝ) (m : ℕ) (u_ord : ℚ),
      puiseuxOrder (substPuiseux u ϕ) = (u_ord : WithTop ℚ) →
      ∀ k : ℕ, (newtonEdgePoly u ϕ m).coeff k =
        if k ≤ m then newtonDotCoeff u ϕ k (u_ord - (k : ℚ) * newtonEdgeSlope u ϕ m) else 0 := by
    intro u m u_ord hu_ord k
    simp only [newtonEdgePoly_def, hu_ord]
    change (Polynomial.lcoeff ℂ k) _ = _
    rw [map_sum]
    by_cases hkm : k ≤ m
    · rw [Finset.sum_eq_single k]
      · simp [hkm]
      · intro x _ hxk; simp [Polynomial.coeff_monomial, hxk]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · simp only [hkm, ↓reduceIte]
      apply Finset.sum_eq_zero; intro x hx
      have hxm : x ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      have hne : x ≠ k := by omega
      simp [Polynomial.coeff_monomial, hne]
  ext k
  rw [hcoeff_poly (fun x y ↦ f x y * g x y) (m_f + m_g) (hf_ord + hg_ord) hhfg_ord k,
    hs_fg, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun x y ↦ (newtonEdgePoly f ϕ m_f).coeff x * (newtonEdgePoly g ϕ m_g).coeff y) k]
  by_cases hkm : k ≤ m_f + m_g
  · rw [ite_eq_left_iff.mpr (fun nh ↦ absurd hkm nh), newtonDotCoeff_def,
      shiftSeries_mul f g hf.1 hg.1 hϕ k,
      puiseuxCoeff_def, AddSubmonoidClass.coe_finsetSum, HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha_le : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [hcoeff_poly f m_f hf_ord hhf_ord a, hcoeff_poly g m_g hg_ord hhg_ord (k - a), ← hslope]
    have hsum_r : ((hf_ord + hg_ord - (k : ℚ) * s : ℚ) : WithTop ℚ) =
        ((hf_ord - (a : ℚ) * s : ℚ) : WithTop ℚ) +
          ((hg_ord - ((k - a : ℕ) : ℚ) * s : ℚ) : WithTop ℚ) := by
      rw [← WithTop.coe_add, WithTop.coe_inj, Nat.cast_sub ha_le]; linarith
    have hf_ge : ((hf_ord - (a : ℚ) * s : ℚ) : WithTop ℚ) ≤
        puiseuxOrder (shiftSeries f ϕ a) := by
      by_cases ha0 : a = 0
      · subst ha0; rw [← substPuiseux_def, hhf_ord]; simp
      · rw [coe_le_puiseuxOrder_iff]; intro r hr; by_contra hne'
        have hle := hdot_f_ge a r (Nat.pos_of_ne_zero ha0) hne'
        linarith
    have hg_ge : ((hg_ord - ((k - a : ℕ) : ℚ) * s : ℚ) : WithTop ℚ) ≤
        puiseuxOrder (shiftSeries g ϕ (k - a)) := by
      by_cases hka0 : k - a = 0
      · rw [hka0, ← substPuiseux_def, hhg_ord]; simp
      · rw [coe_le_puiseuxOrder_iff]; intro r hr; by_contra hne'
        have hle := hdot_g_ge (k - a) r (Nat.pos_of_ne_zero hka0) hne'
        rw [← hslope] at hle; linarith
    by_cases ham : a ≤ m_f
    · by_cases hkam : k - a ≤ m_g
      · rw [ite_eq_left_iff.mpr (fun nh ↦ absurd ham nh),
          ite_eq_left_iff.mpr (fun nh ↦ absurd hkam nh)]
        have hsum_q : (hf_ord - (a : ℚ) * s) + (hg_ord - ((k - a : ℕ) : ℚ) * s) =
            hf_ord + hg_ord - (k : ℚ) * s := by
          rw [Nat.cast_sub ha_le]; linarith
        have hc_mul := puiseuxCoeff_mul_of_ge_order hf_ge hg_ge
        rw [hsum_q] at hc_mul
        exact hc_mul
      · rw [ite_eq_right_iff.mpr (fun nh ↦ absurd nh hkam), mul_zero]
        apply (coe_lt_puiseuxOrder_iff.mp _) _ le_rfl
        rw [puiseuxOrder_mul, hsum_r]
        have hg_gt : ((hg_ord - ((k - a : ℕ) : ℚ) * s : ℚ) : WithTop ℚ) <
            puiseuxOrder (shiftSeries g ϕ (k - a)) := by
          rw [coe_lt_puiseuxOrder_iff]; intro r hr; by_contra hne'
          have hgt := hdot_g_gt (k - a) r (by omega) hne'
          rw [← hslope] at hgt; linarith
        exact WithTop.add_lt_add_of_le_of_lt WithTop.coe_ne_top hf_ge hg_gt
    · rw [ite_eq_right_iff.mpr (fun nh ↦ absurd nh ham), zero_mul]
      apply (coe_lt_puiseuxOrder_iff.mp _) _ le_rfl
      rw [puiseuxOrder_mul, hsum_r]
      have hf_gt : ((hf_ord - (a : ℚ) * s : ℚ) : WithTop ℚ) <
          puiseuxOrder (shiftSeries f ϕ a) := by
        rw [coe_lt_puiseuxOrder_iff]; intro r hr; by_contra hne'
        have hgt := hdot_f_gt a r (by omega) hne'
        linarith
      exact WithTop.add_lt_add_of_lt_of_le WithTop.coe_ne_top hf_gt hg_ge
  · rw [ite_eq_right_iff.mpr (fun nh ↦ absurd nh hkm)]
    symm
    apply Finset.sum_eq_zero; intro a ha
    have ha_le : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [hcoeff_poly f m_f hf_ord hhf_ord a, hcoeff_poly g m_g hg_ord hhg_ord (k - a)]
    by_cases ham : a ≤ m_f
    · have hkam : ¬ (k - a ≤ m_g) := by omega
      rw [ite_eq_right_iff.mpr (fun nh ↦ absurd nh hkam), mul_zero]
    · rw [ite_eq_right_iff.mpr (fun nh ↦ absurd nh ham), zero_mul]

end Papers.arxiv_2603_15532
