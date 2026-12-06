module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tien-Son Pham, "The local minimality of
   differentiable functions", arXiv:2602.13965, https://arxiv.org/abs/2602.13965v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13965.Preliminaries

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply
import TauCeti.LinearAlgebra.Multilinear.Polarization

/-!
# Taylor Polynomials, Horn Neighbourhoods, and Relative Flatness on Euclidean Space

This module formalizes the Section 3 definitions and Lemma 3.1 of Tien-Son Pham,
*"The local minimality of differentiable functions"*, `arXiv:2602.13965v1`, in Lean with standard
axioms on `EuclideanSpace ℝ (Fin n)`.

## Main declarations

- **Taylor polynomials (`Papers.arxiv_2602_13965.taylorPoly`, `taylorPolyReduced`)**:
  - `taylorPoly r f z x = ∑ j ∈ Finset.range (r + 1), (j ! : ℝ)⁻¹ * D^j f(z)[x - z]`
    (full degree-`r` Taylor polynomial including the `j = 0` constant term `f z`).
  - `taylorPolyReduced r f z x = ∑ j ∈ Finset.Icc 1 r, (j ! : ℝ)⁻¹ * D^j f(z)[x - z]`
    (source-formula Taylor polynomial starting at `j = 1`, with
    `taylorPoly_eq_add_taylorPolyReduced`).
  - `taylorPoly_eq_sum_single`, `taylorPolyReduced_eq_sum_single`: explicit coordinate partial
    derivative expansion matching lines 190–193 of the source paper.
  - `taylorPoly_self`, `taylorPolyReduced_self`, `taylorPoly_zero`, `taylorPoly_succ`,
    `taylorPoly_add`, `taylorPoly_sub`, `taylorPoly_const_smul`,
    `taylorPoly_congr_nhds`, `taylorPoly_eq_zero_iff_of_contDiffAt`, `fderiv_taylorPoly_apply`,
    `taylorPoly_isLittleO_remainder`, `gradient_taylorPoly_isLittleO_remainder`.
- **Horn-neighbourhoods (`Papers.arxiv_2602_13965.hornNhd`)**:
  - `hornNhd Σ r f xBar wBar = {x | |f x - f xBar| ≤ wBar * Metric.infDist x Σ ^ r}` with
    definitional unfolding and membership lemmas.
- **Relative flatness (`Papers.arxiv_2602_13965.flatPerturbSet`)**:
  - `flatPerturbSet Σ r xBar`: set of functions `g : ℝ^n → ℝ` that are `C^r` on an open
    neighbourhood `U` of `xBar` such that `taylorPoly r g z = 0` for all `z ∈ Σ ∩ U`.
- **Lemma 3.1**:
  - `flatPerturbSet_bounds`: for `Σ` nonempty and `g ∈ flatPerturbSet Σ r xBar` (`r ≥ 1`), there
    exist `c > 0` and `δ > 0` such that `|g x| ≤ c * (Metric.infDist x Σ) ^ r` and
    `‖gradient g x‖ ≤ c * (Metric.infDist x Σ) ^ (r - 1)` for all `x ∈ Metric.closedBall xBar δ`.
  - `flatPerturbSet_edist_bounds` & `exists_counterexample_flatPerturbSet_bounds_empty_sigma`:
    unconditional `edistToSet` version (`dist(x, ∅) = ∞`) and explicit counterexample showing why
    `Σ.Nonempty` (guaranteed in Section 3 by `{x ∈ V | ∇f(x) = 0} ⊆ Σ` at a local minimum `x̄`)
    is required under `Metric.infDist`.

## Source correspondence

- Section 3 (lines 189–193): `taylorPoly`, `taylorPolyReduced`, `taylorPoly_eq_sum_single`.
- Section 3 (lines 195–198): `hornNhd`, `mem_hornNhd_iff`.
- Section 3 (lines 201–202): `flatPerturbSet`, `mem_flatPerturbSet_iff`.
- Section 3, Lemma 3.1 (lines 205–215): `flatPerturbSet_bounds`,
  `flatPerturbSet_edist_bounds`.

## Formalization Notes

- In `arXiv:2602.13965v1`, `T^r f(z)(x)` is written with `j = 1, ..., r` (lines 190–192), omitting
  the constant term `f(z)`, even though `T^r g(z) ≡ 0` (line 202), `T^r f(x̄)` having a local
  minimum (Corollaries 3.4–3.6), and `T^{r-1} f(x̄) ≡ f(x̄)` (Corollary 3.6, line 527) require the
  standard `j = 0` constant term. Here `taylorPoly` uses `j = 0, ..., r` while `taylorPolyReduced`
  captures the literal `j = 1, ..., r` formula, and `taylorPoly_eq_add_taylorPolyReduced` bridges
  the two. (For Lemma 3.1, `flatPerturbSet_edist_bounds` matches Section 2.1's `dist(x, ∅) = ∞`
  convention unconditionally, while `flatPerturbSet_bounds` adds `Σ.Nonempty` to guard Mathlib's
  totalized `Metric.infDist x ∅ = 0`.)
-/

public section

open Filter Set Asymptotics Metric
open scoped Topology NNReal ContDiff InnerProductSpace

namespace Papers.arxiv_2602_13965

/-! ### Private Helpers -/

private lemma integral_one_sub_pow (k : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ k = ((k + 1 : ℕ) : ℝ)⁻¹ := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ -((k + 1 : ℕ) : ℝ)⁻¹ * (1 - t) ^ (k + 1)) ((1 - t) ^ k) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) t := by simpa using (hasDerivAt_id t).const_sub 1
    convert (h1.pow (k + 1)).const_mul (-((k + 1 : ℕ) : ℝ)⁻¹) using 1
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ k).intervalIntegrable 0 1)]
  simp

private lemma euclidean_eq_sum_single {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext k
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single k]
  · simp
  · intro i _ hik; simp [hik]
  · intro hk; exact False.elim (hk (Finset.mem_univ k))

private lemma map_smul_univ_const {n j : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ EuclideanSpace ℝ (Fin n)) ℝ)
    (t : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    M (fun _ ↦ t • v) = t ^ j * M (fun _ ↦ v) := by
  simpa [smul_eq_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    M.map_smul_univ (fun _ : Fin j ↦ t) (fun _ : Fin j ↦ v)

private lemma iteratedFDeriv_perm_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → F} {k : ℕ} {z : E}
    (hg : ContDiffAt ℝ k g z) (σ : Equiv.Perm (Fin k)) (v : Fin k → E) :
    iteratedFDeriv ℝ k g z (v ∘ σ) = iteratedFDeriv ℝ k g z v := by
  obtain ⟨U, hU_mem, hU_cd⟩ := hg.contDiffOn (m := k) le_rfl (by simp)
  obtain ⟨V, hVU, hVopen, hzV⟩ := _root_.mem_nhds_iff.mp hU_mem
  have hV : ContDiffOn ℝ k g V := hU_cd.mono hVU
  have hAlong : ∀ (j : ℕ), (j : WithTop ℕ∞) ≤ k → ∀ (m : Fin j → E) {x : E}, x ∈ V →
      TauCeti.iteratedFDerivAlong ℝ (List.ofFn m) g x = iteratedFDeriv ℝ j g x m := fun j ↦ by
    induction j with
    | zero => intro _ m _ _; simp [Subsingleton.elim m Fin.elim0]
    | succ j ih =>
      intro hj m x hx
      have hlt : (j : WithTop ℕ∞) < k := lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self j) hj
      have hev : TauCeti.iteratedFDerivAlong ℝ (List.ofFn fun i : Fin j ↦ m i.succ) g =ᶠ[𝓝 x]
          fun y ↦ iteratedFDeriv ℝ j g y (fun i : Fin j ↦ m i.succ) :=
        Filter.eventually_of_mem (hVopen.mem_nhds hx) fun y hy ↦ ih hlt.le _ hy
      rw [List.ofFn_succ, TauCeti.iteratedFDerivAlong_cons_apply, hev.fderiv_eq,
        fderiv_continuousMultilinear_apply_const_apply
          ((hV.contDiffAt (hVopen.mem_nhds hx)).differentiableAt_iteratedFDeriv hlt),
        iteratedFDeriv_succ_apply_left]
      rfl
  have hSwap : ∀ (u w : E) (vs : List E), ((u :: w :: vs).length : WithTop ℕ∞) ≤ k →
      ∀ {x : E}, x ∈ V → TauCeti.iteratedFDerivAlong ℝ (u :: w :: vs) g x =
        TauCeti.iteratedFDerivAlong ℝ (w :: u :: vs) g x := fun u w vs hlen x hx ↦ by
    have h2 : ContDiffAt ℝ 2 (TauCeti.iteratedFDerivAlong ℝ vs g) x :=
      (hV.iteratedFDerivAlong hVopen vs
        (le_of_eq_of_le (by simp only [List.length_cons]; push_cast; ring) hlen)).contDiffAt
        (hVopen.mem_nhds hx)
    have hd : DifferentiableAt ℝ (fderiv ℝ (TauCeti.iteratedFDerivAlong ℝ vs g)) x :=
      (h2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    rw [TauCeti.iteratedFDerivAlong_cons_apply, TauCeti.iteratedFDerivAlong_cons,
      fderiv_clm_apply hd (differentiableAt_const w), TauCeti.iteratedFDerivAlong_cons_apply,
      TauCeti.iteratedFDerivAlong_cons, fderiv_clm_apply hd (differentiableAt_const u),
      fderiv_const_apply w, fderiv_const_apply u]
    simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
    exact h2.isSymmSndFDerivAt (by simp) u w
  have hPerm : ∀ {vs ws : List E}, vs.Perm ws → (vs.length : WithTop ℕ∞) ≤ k →
      ∀ {x : E}, x ∈ V →
        TauCeti.iteratedFDerivAlong ℝ vs g x = TauCeti.iteratedFDerivAlong ℝ ws g x := by
    intro vs ws h; induction h with
    | nil => intro _ _ _; rfl
    | @cons a l₁ l₂ _ ih =>
      intro hlen x hx
      have hev : TauCeti.iteratedFDerivAlong ℝ l₁ g =ᶠ[𝓝 x] TauCeti.iteratedFDerivAlong ℝ l₂ g :=
        Filter.eventually_of_mem (hVopen.mem_nhds hx) fun y hy ↦
          ih (le_trans (by exact_mod_cast Nat.le_succ _) hlen) hy
      rw [TauCeti.iteratedFDerivAlong_cons_apply, TauCeti.iteratedFDerivAlong_cons_apply,
        hev.fderiv_eq]
    | swap a b l => intro hlen x hx; exact hSwap b a l hlen hx
    | trans h₁₂ _ ih₁ ih₂ =>
      intro hlen x hx; exact (ih₁ hlen hx).trans (ih₂ (h₁₂.length_eq ▸ hlen) hx)
  rw [← hAlong k le_rfl (v ∘ σ) hzV, ← hAlong k le_rfl v hzV]
  refine hPerm ?_ (by simp) hzV
  classical
  rw [List.perm_iff_count]
  intro a
  simp only [List.count_ofFn]
  exact Finset.card_bij (fun i _ ↦ σ i)
    (fun i hi ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2⟩)
    (fun _ _ _ _ h ↦ σ.injective h)
    (fun i hi ↦ ⟨σ.symm i, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      simpa using (Finset.mem_filter.1 hi).2⟩, by simp⟩)

private lemma iteratedFDeriv_fderiv_apply_at {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {k : ℕ} {z : E}
    (hf : ContDiffAt ℝ (k + 1) f z) (u : E) :
    iteratedFDeriv ℝ k (fun y ↦ fderiv ℝ f y u) z = fderiv ℝ (iteratedFDeriv ℝ k f) z u := by
  obtain ⟨U, hU_mem, hU_cd⟩ := hf.contDiffOn (m := k + 1) le_rfl (by simp)
  obtain ⟨V, hVU, hVopen, hzV⟩ := _root_.mem_nhds_iff.mp hU_mem
  have hV : ContDiffOn ℝ (k + 1) f V := hU_cd.mono hVU
  suffices h : ∀ (i : ℕ), (i : WithTop ℕ∞) ≤ k → ∀ {x : E}, x ∈ V →
      iteratedFDeriv ℝ i (fun y ↦ fderiv ℝ f y u) x = fderiv ℝ (iteratedFDeriv ℝ i f) x u from
    h k le_rfl hzV
  intro i
  induction i with
  | zero =>
    intro _ x _
    ext m
    simp [iteratedFDeriv_zero_eq_comp, LinearIsometryEquiv.comp_fderiv]
  | succ i ih =>
    intro hik x hx
    have hik' : (i : WithTop ℕ∞) ≤ k :=
      le_trans (by exact_mod_cast Nat.le_succ i) hik
    have h2i : ((2 + i : ℕ) : WithTop ℕ∞) ≤ (k + 1 : ℕ) := by
      have hle : i + 1 ≤ k := by exact_mod_cast hik
      exact_mod_cast show 2 + i ≤ k + 1 by omega
    have hg : ContDiffAt ℝ 2 (iteratedFDeriv ℝ i f) x := by
      refine (hV.contDiffAt (hVopen.mem_nhds hx)).iteratedFDeriv_right ?_
      simpa [Nat.cast_add] using h2i
    have hD : DifferentiableAt ℝ (fderiv ℝ (iteratedFDeriv ℝ i f)) x :=
      (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hev : iteratedFDeriv ℝ i (fun y ↦ fderiv ℝ f y u) =ᶠ[𝓝 x]
        fun y ↦ fderiv ℝ (iteratedFDeriv ℝ i f) y u :=
      Filter.eventually_of_mem (hVopen.mem_nhds hx) fun y hy ↦ ih hik' hy
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hev.fderiv_eq,
      iteratedFDeriv_succ_eq_comp_left]
    let iso := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => E) F).symm
    have hcomp_deriv : HasFDerivAt (fun y ↦ iso (fderiv ℝ (iteratedFDeriv ℝ i f) y))
        (iso.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ i f)) x)) x :=
      iso.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp x hD.hasFDerivAt
    have hval : fderiv ℝ (fun y ↦ fderiv ℝ (iteratedFDeriv ℝ i f) y u) x =
        (fderiv ℝ (fderiv ℝ (iteratedFDeriv ℝ i f)) x).flip u :=
      ContinuousLinearMap.ext fun w ↦ by
        rw [fderiv_clm_apply hD (differentiableAt_const u), fderiv_const_apply u]
        simp [ContinuousLinearMap.flip_apply]
    ext w
    change (iso (fderiv ℝ (fun y ↦ (fderiv ℝ (iteratedFDeriv ℝ i f) y) u) x)) w =
      ((fderiv ℝ (fun y ↦ iso (fderiv ℝ (iteratedFDeriv ℝ i f) y)) x) u) w
    rw [hval, hcomp_deriv.fderiv]
    simp only [iso, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      continuousMultilinearCurryLeftEquiv_symm_apply]
    exact congrArg (fun M ↦ M (Fin.tail w)) (hg.isSymmSndFDerivAt (by simp) (w 0) u)

/-! ### Section 3.1: Taylor Polynomials on Euclidean Space -/

/-- The `r`-th Taylor polynomial of `f : ℝ^n → ℝ` at `z`,
`T^r f(z)(x) = ∑ j ∈ Finset.range (r + 1), (j ! : ℝ)⁻¹ * iteratedFDeriv ℝ j f z (fun _ ↦ x - z)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def taylorPoly {n : ℕ} (r : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (z x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ j ∈ Finset.range (r + 1), (j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j f z (fun _ ↦ x - z)

/-- Definitional unfolding of `taylorPoly`. -/
theorem taylorPoly_def {n : ℕ} (r : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (z x : EuclideanSpace ℝ (Fin n)) :
    taylorPoly r f z x =
      ∑ j ∈ Finset.range (r + 1), (j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j f z (fun _ ↦ x - z) :=
  rfl

/-- The reduced (`j = 1 .. r`) homogeneous Taylor sum omitting the constant `j = 0` term:
`∑ j ∈ Finset.Icc 1 r, (j ! : ℝ)⁻¹ * iteratedFDeriv ℝ j f z (fun _ ↦ x - z)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def taylorPolyReduced {n : ℕ} (r : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (z x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ j ∈ Finset.Icc 1 r, (j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j f z (fun _ ↦ x - z)

/-- Definitional unfolding of `taylorPolyReduced`. -/
theorem taylorPolyReduced_def {n : ℕ} (r : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (z x : EuclideanSpace ℝ (Fin n)) :
    taylorPolyReduced r f z x =
      ∑ j ∈ Finset.Icc 1 r, (j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j f z (fun _ ↦ x - z) :=
  rfl

/-- Exact relation between `taylorPoly` (`j = 0 .. r`) and `taylorPolyReduced` (`j = 1 .. r`). -/
theorem taylorPoly_eq_add_taylorPolyReduced {n : ℕ} (r : ℕ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (z x : EuclideanSpace ℝ (Fin n)) :
    taylorPoly r f z x = f z + taylorPolyReduced r f z x := by
  rw [taylorPoly_def, taylorPolyReduced_def, Finset.sum_range_succ']
  simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, iteratedFDeriv_zero_apply]
  rw [add_comm]
  congr 1
  have hIcc : Finset.Icc 1 r = Finset.image (fun k ↦ k + 1) (Finset.range r) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨h1, hr⟩
      refine ⟨j - 1, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      omega
  rw [hIcc, Finset.sum_image]
  intro a _ b _ hab
  exact Nat.succ_injective hab

/-- Coordinate partial derivative expansion of `taylorPoly` in the standard basis of `ℝ^n`. -/
theorem taylorPoly_eq_sum_single {n : ℕ} (r : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (z x : EuclideanSpace ℝ (Fin n)) :
    taylorPoly r f z x =
      ∑ j ∈ Finset.range (r + 1), (j.factorial : ℝ)⁻¹ *
        ∑ σ : Fin j → Fin n,
          iteratedFDeriv ℝ j f z (fun k ↦ EuclideanSpace.single (σ k) (1 : ℝ)) *
            ∏ k : Fin j, (x (σ k) - z (σ k)) := by
  rw [taylorPoly_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  have hsub : (fun _ : Fin j ↦ x - z) =
      fun _ : Fin j ↦ ∑ i : Fin n, (x i - z i) • EuclideanSpace.single i (1 : ℝ) :=
    funext fun _ ↦ euclidean_eq_sum_single (x - z)
  change (iteratedFDeriv ℝ j f z).toMultilinearMap (fun _ : Fin j ↦ x - z) = _
  rw [hsub, (iteratedFDeriv ℝ j f z).toMultilinearMap.map_sum_finset, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hsmul :
      (iteratedFDeriv ℝ j f z).toMultilinearMap
          (fun k : Fin j ↦ (x (σ k) - z (σ k)) • EuclideanSpace.single (σ k) (1 : ℝ)) =
        (∏ k : Fin j, (x (σ k) - z (σ k))) *
          iteratedFDeriv ℝ j f z (fun k ↦ EuclideanSpace.single (σ k) (1 : ℝ)) := by
    simpa [smul_eq_mul] using (iteratedFDeriv ℝ j f z).toMultilinearMap.map_smul_univ
      (fun k : Fin j ↦ x (σ k) - z (σ k))
      (fun k ↦ EuclideanSpace.single (σ k) (1 : ℝ))
  rw [hsmul, mul_comm]

/-- Coordinate partial derivative expansion of `taylorPolyReduced` (`1 ≤ j ≤ r`). -/
theorem taylorPolyReduced_eq_sum_single {n : ℕ} (r : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (z x : EuclideanSpace ℝ (Fin n)) :
    taylorPolyReduced r f z x =
      ∑ j ∈ Finset.Icc 1 r, (j.factorial : ℝ)⁻¹ *
        ∑ σ : Fin j → Fin n,
          iteratedFDeriv ℝ j f z (fun k ↦ EuclideanSpace.single (σ k) (1 : ℝ)) *
            ∏ k : Fin j, (x (σ k) - z (σ k)) := by
  have h1 := taylorPoly_eq_add_taylorPolyReduced r f z x
  have h2 := taylorPoly_eq_sum_single r f z x
  rw [Finset.sum_range_succ'] at h2
  have h0 : ((0 : ℕ).factorial : ℝ)⁻¹ *
      ∑ σ : Fin 0 → Fin n,
        iteratedFDeriv ℝ 0 f z (fun k ↦ EuclideanSpace.single (σ k) (1 : ℝ)) *
          ∏ k : Fin 0, (x (σ k) - z (σ k)) = f z := by
    simp
  rw [h0, add_comm] at h2
  have hIcc : Finset.Icc 1 r = Finset.image (fun k ↦ k + 1) (Finset.range r) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨h1', hr'⟩; exact ⟨j - 1, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩; omega
  have hsum : (∑ k ∈ Finset.range r,
      ((k + 1).factorial : ℝ)⁻¹ * ∑ σ : Fin (k + 1) → Fin n,
        iteratedFDeriv ℝ (k + 1) f z (fun i ↦ EuclideanSpace.single (σ i) (1 : ℝ)) *
          ∏ i : Fin (k + 1), (x (σ i) - z (σ i))) =
      ∑ j ∈ Finset.Icc 1 r, (j.factorial : ℝ)⁻¹ *
        ∑ σ : Fin j → Fin n,
          iteratedFDeriv ℝ j f z (fun k ↦ EuclideanSpace.single (σ k) (1 : ℝ)) *
            ∏ k : Fin j, (x (σ k) - z (σ k)) := by
    rw [hIcc, Finset.sum_image]
    intro a _ b _ hab; exact Nat.succ_injective hab
  linarith

/-- At `x = z`, `taylorPoly r f z z = f z`. -/
@[simp, grind =]
theorem taylorPoly_self {n : ℕ} (r : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : taylorPoly r f z z = f z := by
  rw [taylorPoly_def, Finset.sum_range_succ']
  have hzero : ∀ k ∈ Finset.range r,
      ((k + 1).factorial : ℝ)⁻¹ * iteratedFDeriv ℝ (k + 1) f z (fun _ ↦ z - z) = 0 := fun k _ ↦ by
    rw [sub_self, (iteratedFDeriv ℝ (k + 1) f z).map_coord_zero (0 : Fin (k + 1)) rfl, mul_zero]
  rw [Finset.sum_eq_zero hzero, zero_add]
  simp

/-- At `x = z`, `taylorPolyReduced r f z z = 0`. -/
@[simp, grind =]
theorem taylorPolyReduced_self {n : ℕ} (r : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : taylorPolyReduced r f z z = 0 := by
  have h := taylorPoly_eq_add_taylorPolyReduced r f z z
  rw [taylorPoly_self] at h
  linarith

/-- Degree-0 Taylor polynomial `taylorPoly 0 f z x = f z`. -/
@[simp, grind =]
theorem taylorPoly_zero {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (z x : EuclideanSpace ℝ (Fin n)) : taylorPoly 0 f z x = f z := by
  rw [taylorPoly_def]
  simp

/-- Successor recurrence for `taylorPoly`. -/
theorem taylorPoly_succ {n : ℕ} (r : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (z x : EuclideanSpace ℝ (Fin n)) :
    taylorPoly (r + 1) f z x =
      taylorPoly r f z x +
        ((r + 1).factorial : ℝ)⁻¹ * iteratedFDeriv ℝ (r + 1) f z (fun _ ↦ x - z) := by
  rw [taylorPoly_def, taylorPoly_def, Finset.sum_range_succ]

/-- Degree-`r` Taylor polynomial of a sum of `C^r` functions. -/
theorem taylorPoly_add {n : ℕ} {r : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ r f z) (hg : ContDiffAt ℝ r g z)
    (x : EuclideanSpace ℝ (Fin n)) :
    taylorPoly r (fun y ↦ f y + g y) z x = taylorPoly r f z x + taylorPoly r g z x := by
  simp only [taylorPoly_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjr : (j : WithTop ℕ∞) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hfd : iteratedFDeriv ℝ j (fun y ↦ f y + g y) z =
      iteratedFDeriv ℝ j f z + iteratedFDeriv ℝ j g z :=
    iteratedFDeriv_add_apply (hf.of_le hjr) (hg.of_le hjr)
  rw [hfd, add_apply, mul_add]

/-- Degree-`r` Taylor polynomial of a difference of `C^r` functions. -/
theorem taylorPoly_sub {n : ℕ} {r : ℕ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ r f z) (hg : ContDiffAt ℝ r g z)
    (x : EuclideanSpace ℝ (Fin n)) :
    taylorPoly r (fun y ↦ f y - g y) z x = taylorPoly r f z x - taylorPoly r g z x := by
  simp only [taylorPoly_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjr : (j : WithTop ℕ∞) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hfd : iteratedFDeriv ℝ j (fun y ↦ f y - g y) z =
      iteratedFDeriv ℝ j f z - iteratedFDeriv ℝ j g z :=
    iteratedFDeriv_sub_apply (hf.of_le hjr) (hg.of_le hjr)
  rw [hfd, sub_apply, mul_sub]

/-- Degree-`r` Taylor polynomial of a scalar multiple of a `C^r` function. -/
theorem taylorPoly_const_smul {n : ℕ} {r : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ r f z) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    taylorPoly r (fun y ↦ c * f y) z x = c * taylorPoly r f z x := by
  simp only [taylorPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjr : (j : WithTop ℕ∞) ≤ r := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hfd : iteratedFDeriv ℝ j (fun y ↦ c • f y) z = c • iteratedFDeriv ℝ j f z :=
    iteratedFDeriv_const_smul_apply' (hf.of_le hjr)
  simpa [smul_eq_mul, mul_left_comm] using congrArg ((j.factorial : ℝ)⁻¹ * ·)
    (congrFun (congrArg DFunLike.coe hfd) (fun _ ↦ x - z))

/-- Degree-`r` Taylor polynomial of the constant zero function vanishes. -/
@[simp, grind =]
theorem taylorPoly_fun_zero {n : ℕ} (r : ℕ) (z x : EuclideanSpace ℝ (Fin n)) :
    taylorPoly r (fun _ ↦ (0 : ℝ)) z x = 0 := by
  rw [taylorPoly_def]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [iteratedFDeriv_fun_zero]
  simp

/-- Degree-`r` Taylor polynomial of a constant `c` equals `c`. -/
theorem taylorPoly_const {n : ℕ} (r : ℕ) (c : ℝ) (z x : EuclideanSpace ℝ (Fin n)) :
    taylorPoly r (fun _ ↦ c) z x = c := by
  rw [taylorPoly_eq_add_taylorPolyReduced, taylorPolyReduced_def]
  have hzero : ∀ j ∈ Finset.Icc 1 r,
      (j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j (fun _ ↦ c) z (fun _ ↦ x - z) = 0 := by
    intro j hj
    have hj0 : j ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.1 hj).1
    rw [iteratedFDeriv_const_of_ne hj0]
    simp
  rw [Finset.sum_eq_zero hzero, add_zero]

/-- Local congruence of `taylorPoly` under neighbourhood equality `f =ᶠ[𝓝 z] g`. -/
theorem taylorPoly_congr_nhds {n : ℕ} (r : ℕ) {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin n)} (hfg : f =ᶠ[𝓝 z] g) (x : EuclideanSpace ℝ (Fin n)) :
    taylorPoly r f z x = taylorPoly r g z x := by
  rw [taylorPoly_def, taylorPoly_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(hfg.iteratedFDeriv ℝ j).eq_of_nhds]

/-- Smoothness of `taylorPoly r f z` as a function of `x`. -/
theorem contDiff_taylorPoly {n : ℕ} (r : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : ContDiff ℝ ∞ (taylorPoly r f z) := by
  unfold taylorPoly
  refine ContDiff.sum fun j _ ↦ ContDiff.mul contDiff_const ?_
  exact (iteratedFDeriv ℝ j f z).contDiff.comp
    (contDiff_pi.2 fun _ ↦ contDiff_id.sub contDiff_const)

/-- For `g` that is `C^r` at `z`, `taylorPoly r g z = 0` everywhere iff all iterated Fréchet
derivatives `iteratedFDeriv ℝ j g z` (`j ≤ r`) vanish at `z`. -/
theorem taylorPoly_eq_zero_iff_of_contDiffAt {n r : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin n)} (hg : ContDiffAt ℝ r g z) :
    (∀ x, taylorPoly r g z x = 0) ↔ ∀ j ≤ r, iteratedFDeriv ℝ j g z = 0 := by
  constructor
  · intro hT j hj
    have hdiag : ∀ v : EuclideanSpace ℝ (Fin n),
        iteratedFDeriv ℝ j g z (fun _ ↦ v) = 0 := by
      have hhom : ∀ v : EuclideanSpace ℝ (Fin n), ∀ t : ℝ,
          ∑ k ∈ Finset.range (r + 1),
            ((k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k g z (fun _ ↦ v)) * t ^ k = 0 := by
        intro v t
        have h := hT (z + t • v)
        rw [taylorPoly_def] at h
        refine Eq.trans ?_ h
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [add_sub_cancel_left, map_smul_univ_const]
        ring
      intro v
      let P : Polynomial ℝ := ∑ k ∈ Finset.range (r + 1),
        Polynomial.C ((k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k g z (fun _ ↦ v)) *
          Polynomial.X ^ k
      have hP_eval : ∀ t : ℝ, P.eval t = 0 := fun t ↦ by
        rw [← Polynomial.coe_evalRingHom, map_sum]
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        exact hhom v t
      have hP_zero : P = 0 := Polynomial.funext fun t ↦ by simp [hP_eval t]
      have hcoeff : P.coeff j =
          (j.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ j g z (fun _ ↦ v) := by
        dsimp only [P]
        rw [← Polynomial.lcoeff_apply, map_sum]
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [Ne.symm hkj]
        · intro hjr; exact False.elim (hjr (Finset.mem_range.2 (Nat.lt_succ_of_le hj)))
      rw [hP_zero, Polynomial.coeff_zero] at hcoeff
      have hfac_ne : (j.factorial : ℝ)⁻¹ ≠ 0 :=
        inv_ne_zero (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j))
      exact (mul_eq_zero.1 hcoeff.symm).resolve_left hfac_ne
    have hsym : ∀ σ : Equiv.Perm (Fin j), (iteratedFDeriv ℝ j g z).domDomCongr σ =
        iteratedFDeriv ℝ j g z := fun σ ↦ by
      ext v
      exact iteratedFDeriv_perm_eq (hg.of_le (by exact_mod_cast hj)) σ v
    ext v
    have h1 := MultilinearMap.sum_neg_one_pow_card_smul_apply_sum_compl
      (iteratedFDeriv ℝ j g z).toMultilinearMap v
    have hperm_sum : (∑ σ : Equiv.Perm (Fin j),
        (iteratedFDeriv ℝ j g z).toMultilinearMap (fun i ↦ v (σ i))) =
        (j.factorial : ℝ) • iteratedFDeriv ℝ j g z v := by
      have hterm (σ : Equiv.Perm (Fin j)) :
          (iteratedFDeriv ℝ j g z).toMultilinearMap (fun i ↦ v (σ i)) =
            iteratedFDeriv ℝ j g z v := by
        simpa [ContinuousMultilinearMap.domDomCongr_apply] using DFunLike.congr_fun (hsym σ) v
      rw [Finset.sum_congr rfl fun σ _ ↦ hterm σ, Finset.sum_const, Finset.card_univ,
        Fintype.card_perm, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
    have hsum0 : (j.factorial : ℝ) • iteratedFDeriv ℝ j g z v = 0 := by
      rw [← hperm_sum, ← h1]
      refine Finset.sum_eq_zero fun S _ ↦ ?_
      change (-1 : ℝ) ^ S.card • iteratedFDeriv ℝ j g z (fun _ ↦ ∑ i ∈ Sᶜ, v i) = 0
      rw [hdiag, smul_zero]
    exact (smul_eq_zero.1 hsum0).resolve_left (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j))
  · intro h x
    rw [taylorPoly_def]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [h j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]
    simp

/-- Fréchet derivative of `taylorPoly r f z` at `x` for `C^r` functions at `z`. -/
theorem hasFDerivAt_taylorPoly {n r : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ r f z) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (taylorPoly r f z)
      (∑ j ∈ Finset.range r, (j.factorial : ℝ)⁻¹ •
        ((iteratedFDeriv ℝ (j + 1) f z).toContinuousLinearMap (fun _ : Fin (j + 1) ↦ x - z) 0))
      x := by
  have heq : taylorPoly r f z = fun y ↦ f z + ∑ j ∈ Finset.range r,
      ((j + 1).factorial : ℝ)⁻¹ * iteratedFDeriv ℝ (j + 1) f z (fun _ ↦ y - z) := by
    ext y
    rw [taylorPoly_def, Finset.sum_range_succ']
    simp [add_comm]
  rw [heq]
  have hsum_term : ∀ j ∈ Finset.range r,
      HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin n) ↦
          ((j + 1).factorial : ℝ)⁻¹ * iteratedFDeriv ℝ (j + 1) f z (fun _ ↦ y - z))
        ((j.factorial : ℝ)⁻¹ •
          ((iteratedFDeriv ℝ (j + 1) f z).toContinuousLinearMap
            (fun _ : Fin (j + 1) ↦ x - z) 0)) x := by
    intro j hj
    have hjr : ((j + 1 : ℕ) : WithTop ℕ∞) ≤ r := by
      exact_mod_cast Finset.mem_range.1 hj
    have hraw := HasFDerivAt.multilinear_comp (f := iteratedFDeriv ℝ (j + 1) f z)
      (g := fun (_ : Fin (j + 1)) (y : EuclideanSpace ℝ (Fin n)) ↦ y - z)
      (g' := fun _ : Fin (j + 1) ↦ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))
      (x := x) (fun _ ↦ (hasFDerivAt_id x).sub_const z)
    have hconst : ∀ k : Fin (j + 1),
        ((iteratedFDeriv ℝ (j + 1) f z).toContinuousLinearMap (fun _ : Fin (j + 1) ↦ x - z) k) =
          ((iteratedFDeriv ℝ (j + 1) f z).toContinuousLinearMap
            (fun _ : Fin (j + 1) ↦ x - z) 0) := by
      intro k
      ext u
      simp only [ContinuousMultilinearMap.toContinuousLinearMap_apply]
      let σ := Equiv.swap k (0 : Fin (j + 1))
      rw [show Function.update (fun _ : Fin (j + 1) ↦ x - z) k u =
          Function.update (fun _ : Fin (j + 1) ↦ x - z) 0 u ∘ σ from by
        ext i
        by_cases hik : i = k
        · subst hik; simp [σ]
        · by_cases hi0 : i = 0
          · subst hi0; simp [σ, Equiv.swap_apply_right, hik, Ne.symm hik]
          · simp [σ, Equiv.swap_apply_of_ne_of_ne hik hi0, hik, hi0]]
      exact iteratedFDeriv_perm_eq (hf.of_le hjr) σ _
    have hsum_clm :
        (∑ k : Fin (j + 1),
            ((iteratedFDeriv ℝ (j + 1) f z).toContinuousLinearMap
                (fun _ : Fin (j + 1) ↦ x - z) k).comp
              (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) =
          ((j + 1 : ℕ) : ℝ) •
            ((iteratedFDeriv ℝ (j + 1) f z).toContinuousLinearMap
              (fun _ : Fin (j + 1) ↦ x - z) 0) := by
      ext u
      rw [sum_apply]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_apply,
        smul_eq_mul, hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmul := (hsum_clm ▸ hraw).const_mul (((j + 1).factorial : ℝ)⁻¹)
    convert hmul using 1
    rw [smul_smul]
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
    have hne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have hsum_deriv : ∀ s : Finset ℕ, s ⊆ Finset.range r →
      HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ j ∈ s,
          ((j + 1).factorial : ℝ)⁻¹ * iteratedFDeriv ℝ (j + 1) f z (fun _ ↦ y - z))
        (∑ j ∈ s, (j.factorial : ℝ)⁻¹ •
          ((iteratedFDeriv ℝ (j + 1) f z).toContinuousLinearMap
            (fun _ : Fin (j + 1) ↦ x - z) 0)) x := by
    intro s hs
    classical
    induction s using Finset.induction with
    | empty =>
      simpa using hasFDerivAt_const (0 : ℝ) x
    | @insert a s ha ih =>
      have ha_mem : a ∈ Finset.range r := hs (Finset.mem_insert_self a s)
      have hs_sub : s ⊆ Finset.range r := fun k hk ↦ hs (Finset.mem_insert_of_mem hk)
      have hadd := (hsum_term a ha_mem).fun_add (ih hs_sub)
      simpa [Finset.sum_insert ha] using hadd
  have hc0 :
      HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin n) ↦ f z)
        (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x :=
    hasFDerivAt_const (f z) x
  have htotal := hc0.fun_add (hsum_deriv (Finset.range r) Subset.rfl)
  rw [zero_add] at htotal
  exact htotal

/-- The directional derivative of `taylorPoly r f z` equals `taylorPoly (r - 1)` of the
directional derivative for `r ≥ 1` and `C^r` functions at `z`. -/
theorem fderiv_taylorPoly_apply {n r : ℕ} (hr : 1 ≤ r) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ r f z)
    (x u : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (taylorPoly r f z) x u =
      taylorPoly (r - 1) (fun y ↦ fderiv ℝ f y u) z x := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  rw [Nat.succ_sub_one, (hasFDerivAt_taylorPoly hf x).fderiv, taylorPoly_def]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
    smul_eq_mul, ContinuousMultilinearMap.toContinuousLinearMap_apply]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  congr 1
  have hq : ((j + 1 : ℕ) : WithTop ℕ∞) ≤ (q + 1 : ℕ) := by
    exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.1 hj)
  rw [iteratedFDeriv_fderiv_apply_at (hf.of_le hq) u,
    show Function.update (fun _ : Fin (j + 1) ↦ x - z) 0 u =
        Fin.cons u (fun _ : Fin j ↦ x - z) from by
      ext k; exact Fin.cases (by simp) (fun i ↦ by simp [Fin.succ_ne_zero]) k]
  exact (iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (f := f) (x := z)
    (Fin.cons u (fun _ : Fin j ↦ x - z))).trans (by simp)

/-- When `taylorPoly r g z ≡ 0`, the derivative `fderiv ℝ g z` and `gradient g z` vanish for `r ≥ 1`
(`C^r` at `z`). -/
theorem gradient_eq_zero_of_taylorPoly_eq_zero {n r : ℕ} (hr : 1 ≤ r)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {z : EuclideanSpace ℝ (Fin n)}
    (hg : ContDiffAt ℝ r g z) (hT : ∀ x, taylorPoly r g z x = 0) :
    gradient g z = 0 := by
  have hiter : iteratedFDeriv ℝ 1 g z = 0 :=
    (taylorPoly_eq_zero_iff_of_contDiffAt hg).1 hT 1 hr
  have hfderiv : fderiv ℝ g z = 0 := by
    ext u
    have h1 := congrFun (congrArg DFunLike.coe hiter) (fun _ : Fin 1 ↦ u)
    simpa [iteratedFDeriv_one_apply] using h1
  rw [gradient, hfderiv, map_zero]

/-- Integral Taylor remainder estimate on a closed ball `Metric.closedBall z δ ⊆ U` for a `C^r`
function `f` (`r ≥ 1`): if `‖iteratedFDeriv ℝ r f y - iteratedFDeriv ℝ r f z‖ ≤ ε` for all
`y ∈ Metric.closedBall z δ`, then `|f x - taylorPoly r f z x| ≤ (ε / r!) * ‖x - z‖ ^ r`
for all `x ∈ Metric.closedBall z δ`. -/
theorem abs_sub_taylorPoly_le_of_norm_iteratedFDeriv_sub_le {n r : ℕ} (hr : 1 ≤ r)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {z : EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hf : ContDiffOn ℝ r f U)
    {δ ε : ℝ} (_hδ : 0 ≤ δ) (_hε : 0 ≤ ε) (hsub : Metric.closedBall z δ ⊆ U)
    (hbound : ∀ y ∈ Metric.closedBall z δ,
      ‖iteratedFDeriv ℝ r f y - iteratedFDeriv ℝ r f z‖ ≤ ε)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.closedBall z δ) :
    |f x - taylorPoly r f z x| ≤ (ε / (r.factorial : ℝ)) * ‖x - z‖ ^ r := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, z + t • (x - z) ∈ Metric.closedBall z δ := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht.1]
    have hxn : ‖x - z‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hxn
  have hcd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (q + 1) f (z + t • (x - z)) :=
    fun t ht ↦ hf.contDiffAt (hU.mem_nhds (hsub (hseg t ht)))
  have htay := map_add_eq_sum_add_integral_iteratedFDeriv hcd
  rw [add_sub_cancel] at htay
  have hint_const : ((q.factorial : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1,
      (1 - t) ^ q • iteratedFDeriv ℝ (q + 1) f z (fun _ ↦ x - z)) =
      ((q + 1).factorial : ℝ)⁻¹ * iteratedFDeriv ℝ (q + 1) f z (fun _ ↦ x - z) := by
    rw [intervalIntegral.integral_smul_const, smul_eq_mul, smul_eq_mul, integral_one_sub_pow,
      Nat.factorial_succ]
    push_cast
    have hq0 : (q.factorial : ℝ) ≠ 0 := by positivity
    have hq1 : ((q : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hq0, hq1]
  have hpoly : taylorPoly (q + 1) f z x =
      (∑ k ∈ Finset.range (q + 1),
          ((k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k f z (fun _ ↦ x - z))) +
        ((q.factorial : ℝ)⁻¹ • ∫ t in (0 : ℝ)..1,
          (1 - t) ^ q • iteratedFDeriv ℝ (q + 1) f z (fun _ ↦ x - z)) := by
    rw [taylorPoly_succ, taylorPoly_def, hint_const]
    simp [smul_eq_mul]
  have hcont1 : ContinuousOn (fun t : ℝ ↦
      (1 - t) ^ q • iteratedFDeriv ℝ (q + 1) f (z + t • (x - z)) (fun _ ↦ x - z))
      (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    refine (by fun_prop : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ q) (Set.Icc 0 1)).smul
      fun t ht ↦ ?_
    have hct : ContinuousAt (iteratedFDeriv ℝ (q + 1) f) (z + t • (x - z)) :=
      ((hcd t ht).iteratedFDeriv_right (i := q + 1) (m := 0) (by simp)).continuousAt
    have hline : ContinuousAt (fun s : ℝ ↦ z + s • (x - z)) t :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    exact (hct.comp_of_eq hline rfl).continuousWithinAt.eval_const _
  have hdiff : f x - taylorPoly (q + 1) f z x =
      (q.factorial : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, (1 - t) ^ q *
        (iteratedFDeriv ℝ (q + 1) f (z + t • (x - z)) - iteratedFDeriv ℝ (q + 1) f z)
          (fun _ ↦ x - z) := by
    rw [htay, hpoly, add_sub_add_left_eq_sub, smul_eq_mul, smul_eq_mul, ← mul_sub,
      ← intervalIntegral.integral_sub (hcont1.intervalIntegrable)
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    congr 1
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp [smul_eq_mul, mul_sub]
  rw [hdiff, abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)), ← Real.norm_eq_abs]
  have hbound_int :
      ‖∫ t in (0 : ℝ)..1, (1 - t) ^ q *
          (iteratedFDeriv ℝ (q + 1) f (z + t • (x - z)) - iteratedFDeriv ℝ (q + 1) f z)
            (fun _ ↦ x - z)‖ ≤
        ∫ t in (0 : ℝ)..1, (1 - t) ^ q * (ε * ‖x - z‖ ^ (q + 1)) := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall fun t ht ↦ ?_) (Continuous.intervalIntegrable (by fun_prop) 0 1)
    have ht0 : 0 ≤ (1 - t) ^ q := pow_nonneg (sub_nonneg.2 ht.2) q
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ht0]
    refine mul_le_mul_of_nonneg_left ?_ ht0
    have hop := (iteratedFDeriv ℝ (q + 1) f (z + t • (x - z)) -
      iteratedFDeriv ℝ (q + 1) f z).le_opNorm (fun _ ↦ x - z)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hop
    have hbd := hbound (z + t • (x - z)) (hseg t ⟨ht.1.le, ht.2⟩)
    exact hop.trans (mul_le_mul_of_nonneg_right hbd (pow_nonneg (norm_nonneg _) _))
  have hRHS : ∫ t in (0 : ℝ)..1, (1 - t) ^ q * (ε * ‖x - z‖ ^ (q + 1)) =
      ((q + 1 : ℕ) : ℝ)⁻¹ * (ε * ‖x - z‖ ^ (q + 1)) := by
    rw [intervalIntegral.integral_mul_const, integral_one_sub_pow]
  refine (mul_le_mul_of_nonneg_left (hbound_int.trans_eq hRHS)
    (inv_nonneg.2 (Nat.cast_nonneg _))).trans_eq ?_
  rw [Nat.factorial_succ]
  push_cast
  have hq0 : (q.factorial : ℝ) ≠ 0 := by positivity
  have hq1 : ((q : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hq0, hq1]

/-- Integral Taylor remainder estimate on a closed ball `Metric.closedBall z δ ⊆ U` for a `C^r`
function `f` (`r ≥ 1`): if `‖iteratedFDeriv ℝ r f y‖ ≤ M` for all `y ∈ Metric.closedBall z δ`,
then `|f x - taylorPoly (r - 1) f z x| ≤ (M / r!) * ‖x - z‖ ^ r` for all
`x ∈ Metric.closedBall z δ`. -/
theorem abs_sub_taylorPoly_pred_le_of_norm_iteratedFDeriv_le {n r : ℕ} (hr : 1 ≤ r)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {z : EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hf : ContDiffOn ℝ r f U)
    {δ M : ℝ} (_hδ : 0 ≤ δ) (_hM : 0 ≤ M) (hsub : Metric.closedBall z δ ⊆ U)
    (hbound : ∀ y ∈ Metric.closedBall z δ, ‖iteratedFDeriv ℝ r f y‖ ≤ M)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.closedBall z δ) :
    |f x - taylorPoly (r - 1) f z x| ≤ (M / (r.factorial : ℝ)) * ‖x - z‖ ^ r := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  rw [Nat.succ_sub_one]
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, z + t • (x - z) ∈ Metric.closedBall z δ := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht.1]
    have hxn : ‖x - z‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hxn
  have hcd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (q + 1) f (z + t • (x - z)) :=
    fun t ht ↦ hf.contDiffAt (hU.mem_nhds (hsub (hseg t ht)))
  have htay := map_add_eq_sum_add_integral_iteratedFDeriv hcd
  rw [add_sub_cancel] at htay
  have hdiff : f x - taylorPoly q f z x =
      (q.factorial : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1, (1 - t) ^ q *
        iteratedFDeriv ℝ (q + 1) f (z + t • (x - z)) (fun _ ↦ x - z) := by
    rw [htay, taylorPoly_def]
    simp only [smul_eq_mul, add_sub_cancel_left]
  rw [hdiff, abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)), ← Real.norm_eq_abs]
  have hbound_int :
      ‖∫ t in (0 : ℝ)..1, (1 - t) ^ q *
          iteratedFDeriv ℝ (q + 1) f (z + t • (x - z)) (fun _ ↦ x - z)‖ ≤
        ∫ t in (0 : ℝ)..1, (1 - t) ^ q * (M * ‖x - z‖ ^ (q + 1)) := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall fun t ht ↦ ?_) (Continuous.intervalIntegrable (by fun_prop) 0 1)
    have ht0 : 0 ≤ (1 - t) ^ q := pow_nonneg (sub_nonneg.2 ht.2) q
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ht0]
    refine mul_le_mul_of_nonneg_left ?_ ht0
    have hop := (iteratedFDeriv ℝ (q + 1) f (z + t • (x - z))).le_opNorm (fun _ ↦ x - z)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hop
    have hbd := hbound (z + t • (x - z)) (hseg t ⟨ht.1.le, ht.2⟩)
    exact hop.trans (mul_le_mul_of_nonneg_right hbd (pow_nonneg (norm_nonneg _) _))
  have hRHS : ∫ t in (0 : ℝ)..1, (1 - t) ^ q * (M * ‖x - z‖ ^ (q + 1)) =
      ((q + 1 : ℕ) : ℝ)⁻¹ * (M * ‖x - z‖ ^ (q + 1)) := by
    rw [intervalIntegral.integral_mul_const, integral_one_sub_pow]
  refine (mul_le_mul_of_nonneg_left (hbound_int.trans_eq hRHS)
    (inv_nonneg.2 (Nat.cast_nonneg _))).trans_eq ?_
  rw [Nat.factorial_succ]
  push_cast
  have hq0 : (q.factorial : ℝ) ≠ 0 := by positivity
  have hq1 : ((q : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hq0, hq1]

/-- If `f` is `C^r` at `z`, then `f x - taylorPoly r f z x = o(‖x - z‖ ^ r)` as `x → z`. -/
theorem taylorPoly_isLittleO_remainder {n r : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ r f z) :
    (fun x ↦ f x - taylorPoly r f z x) =o[𝓝 z] (fun x ↦ ‖x - z‖ ^ r) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have hcont : ContinuousAt f z := hf.continuousAt
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hcont ε hε
    filter_upwards [Metric.ball_mem_nhds z hδ] with x hx
    rw [taylorPoly_zero, Real.norm_eq_abs, pow_zero, norm_one, mul_one]
    exact (by simpa [Real.dist_eq] using hball hx : |f x - f z| < ε).le
  · obtain ⟨U, hU_mem, hU_cd⟩ := hf.contDiffOn (m := r) le_rfl (by simp)
    obtain ⟨V, hVU, hVopen, hzV⟩ := _root_.mem_nhds_iff.mp hU_mem
    have hV : ContDiffOn ℝ r f V := hU_cd.mono hVU
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    have hcont_iter : ContinuousAt (iteratedFDeriv ℝ r f) z :=
      (hf.iteratedFDeriv_right (i := r) (m := 0) (by simp)).continuousAt
    obtain ⟨δ₁, hδ₁, hball_sub⟩ := Metric.mem_nhds_iff.1 (hVopen.mem_nhds hzV)
    obtain ⟨δ₂, hδ₂, hcont_ball⟩ := Metric.continuousAt_iff.1 hcont_iter (ε * (r.factorial : ℝ))
      (by positivity)
    let δ : ℝ := min (δ₁ / 2) (δ₂ / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hδ₁) (half_pos hδ₂)
    have hsub1 : Metric.closedBall z δ ⊆ V :=
      (Metric.closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hδ₁))).trans
        hball_sub
    have hsub2 : Metric.closedBall z δ ⊆ Metric.ball z δ₂ :=
      Metric.closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hδ₂))
    filter_upwards [Metric.closedBall_mem_nhds z hδ_pos] with x hx
    have hbd := abs_sub_taylorPoly_le_of_norm_iteratedFDeriv_sub_le hr hVopen hV hδ_pos.le
      (by positivity : 0 ≤ ε * (r.factorial : ℝ)) hsub1 (fun y hy ↦ by
        rw [← dist_eq_norm]
        exact (hcont_ball (hsub2 hy)).le) hx
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    have hfac : ε * (r.factorial : ℝ) / (r.factorial : ℝ) = ε := by
      have hne : (r.factorial : ℝ) ≠ 0 := by positivity
      field_simp [hne]
    rwa [hfac] at hbd

/-- Gradient Taylor remainder for `C^r` (`r ≥ 1`) functions at `z`:
`‖gradient f x - gradient (taylorPoly r f z) x‖ = o(‖x - z‖ ^ (r - 1))` as `x → z`. -/
theorem gradient_taylorPoly_isLittleO_remainder {n r : ℕ} (hr : 1 ≤ r)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {z : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ r f z) :
    (fun x ↦ ‖gradient f x - gradient (taylorPoly r f z) x‖) =o[𝓝 z]
      (fun x ↦ ‖x - z‖ ^ (r - 1)) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  rw [Nat.succ_sub_one, Asymptotics.isLittleO_iff]
  intro ε hε
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let c₀ : ℝ := ε / ((n : ℝ) + 1)
  have hc₀ : 0 < c₀ := by positivity
  have hcoord : ∀ i : Fin n,
      (fun x ↦ fderiv ℝ f x (b i) - fderiv ℝ (taylorPoly (q + 1) f z) x (b i)) =o[𝓝 z]
        (fun x ↦ ‖x - z‖ ^ q) := fun i ↦ by
    have hfi : ContDiffAt ℝ q (fun y ↦ fderiv ℝ f y (b i)) z := by
      have hfd : ContDiffAt ℝ q (fderiv ℝ f) z := hf.fderiv_right le_rfl
      exact hfd.clm_apply contDiffAt_const
    have hlo := taylorPoly_isLittleO_remainder hfi
    refine hlo.congr' (Filter.Eventually.of_forall fun x ↦ ?_)
      (Filter.Eventually.of_forall fun _ ↦ rfl)
    dsimp only
    rw [fderiv_taylorPoly_apply (Nat.succ_pos q) hf x (b i), Nat.succ_sub_one]
  have hev_coord : ∀ᶠ x in 𝓝 z, ∀ i : Fin n,
      |fderiv ℝ f x (b i) - fderiv ℝ (taylorPoly (q + 1) f z) x (b i)| ≤ c₀ * ‖x - z‖ ^ q := by
    rw [eventually_all]
    intro i
    simpa [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)] using
      (Asymptotics.isLittleO_iff.1 (hcoord i)) hc₀
  filter_upwards [hev_coord] with x hx
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  have hgrad_sq : ‖gradient f x - gradient (taylorPoly (q + 1) f z) x‖ ^ 2 =
      ∑ i : Fin n, (fderiv ℝ f x (b i) - fderiv ℝ (taylorPoly (q + 1) f z) x (b i)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hgf : (gradient f x) i = fderiv ℝ f x (b i) := by
      have hbi : b i = EuclideanSpace.single i (1 : ℝ) := by
        ext j
        simp [b, EuclideanSpace.basisFun_apply]
      calc (gradient f x) i
          = ⟪gradient f x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by
              rw [EuclideanSpace.inner_single_right]; simp
        _ = fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) := inner_gradient_left
        _ = fderiv ℝ f x (b i) := by rw [hbi]
    have hgt : (gradient (taylorPoly (q + 1) f z) x) i =
        fderiv ℝ (taylorPoly (q + 1) f z) x (b i) := by
      have hbi : b i = EuclideanSpace.single i (1 : ℝ) := by
        ext j
        simp [b, EuclideanSpace.basisFun_apply]
      calc (gradient (taylorPoly (q + 1) f z) x) i
          = ⟪gradient (taylorPoly (q + 1) f z) x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by
              rw [EuclideanSpace.inner_single_right]; simp
        _ = fderiv ℝ (taylorPoly (q + 1) f z) x (EuclideanSpace.single i (1 : ℝ)) :=
              inner_gradient_left
        _ = fderiv ℝ (taylorPoly (q + 1) f z) x (b i) := by rw [hbi]
    rw [PiLp.sub_apply, hgf, hgt, Real.norm_eq_abs, sq_abs]
  have hsum_le : ∑ i : Fin n,
      (fderiv ℝ f x (b i) - fderiv ℝ (taylorPoly (q + 1) f z) x (b i)) ^ 2 ≤
      (n : ℝ) * (c₀ * ‖x - z‖ ^ q) ^ 2 := by
    calc ∑ i : Fin n, (fderiv ℝ f x (b i) - fderiv ℝ (taylorPoly (q + 1) f z) x (b i)) ^ 2
        ≤ ∑ _i : Fin n, (c₀ * ‖x - z‖ ^ q) ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
      _ = (n : ℝ) * (c₀ * ‖x - z‖ ^ q) ^ 2 := by simp
  have hsq_le : ‖gradient f x - gradient (taylorPoly (q + 1) f z) x‖ ^ 2 ≤
      (ε * ‖x - z‖ ^ q) ^ 2 := by
    have h1 : (n : ℝ) * c₀ ^ 2 ≤ ε ^ 2 := by
      dsimp [c₀]
      have hn : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
      rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg ε]
    calc ‖gradient f x - gradient (taylorPoly (q + 1) f z) x‖ ^ 2
        ≤ (n : ℝ) * (c₀ * ‖x - z‖ ^ q) ^ 2 := hgrad_sq ▸ hsum_le
      _ = ((n : ℝ) * c₀ ^ 2) * (‖x - z‖ ^ q) ^ 2 := by ring
      _ ≤ ε ^ 2 * (‖x - z‖ ^ q) ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = (ε * ‖x - z‖ ^ q) ^ 2 := by ring
  exact le_of_sq_le_sq hsq_le (mul_nonneg hε.le (pow_nonneg (norm_nonneg _) _))

/-! ### Section 3.2: Horn-Neighbourhoods and Relative Flatness -/

/-- The horn-neighbourhood `H_r^Σ(f, x̄; w̄) = {x ∈ ℝ^n | |f x - f x̄| ≤ w̄ · dist(x, Σ)^r}`
relative to `Σ` of degree `r` and width `w̄`. -/
@[expose, nolint defsWithUnderscore]
def hornNhd {n : ℕ} («Σ» : Set (EuclideanSpace ℝ (Fin n))) (r : ℕ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (xBar : EuclideanSpace ℝ (Fin n)) (wBar : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | |f x - f xBar| ≤ wBar * Metric.infDist x «Σ» ^ r}

/-- Definitional unfolding of `hornNhd`. -/
theorem hornNhd_def {n : ℕ} («Σ» : Set (EuclideanSpace ℝ (Fin n))) (r : ℕ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (xBar : EuclideanSpace ℝ (Fin n)) (wBar : ℝ) :
    hornNhd «Σ» r f xBar wBar = {x | |f x - f xBar| ≤ wBar * Metric.infDist x «Σ» ^ r} := rfl

/-- Membership characterization for `hornNhd`. -/
@[simp, grind =]
theorem mem_hornNhd_iff {n : ℕ} {«Σ» : Set (EuclideanSpace ℝ (Fin n))} {r : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xBar : EuclideanSpace ℝ (Fin n)} {wBar : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ hornNhd «Σ» r f xBar wBar ↔ |f x - f xBar| ≤ wBar * Metric.infDist x «Σ» ^ r :=
  Iff.rfl

/-- Base point `xBar` always belongs to `hornNhd Σ r f xBar wBar` when `wBar ≥ 0`. -/
theorem self_mem_hornNhd {n : ℕ} {«Σ» : Set (EuclideanSpace ℝ (Fin n))} {r : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xBar : EuclideanSpace ℝ (Fin n)} {wBar : ℝ}
    (hw : 0 ≤ wBar) : xBar ∈ hornNhd «Σ» r f xBar wBar := by
  rw [mem_hornNhd_iff, sub_self, abs_zero]
  exact mul_nonneg hw (pow_nonneg Metric.infDist_nonneg r)

/-- Monotonicity of `hornNhd` in the width parameter `wBar`. -/
theorem hornNhd_mono_width {n : ℕ} {«Σ» : Set (EuclideanSpace ℝ (Fin n))} {r : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xBar : EuclideanSpace ℝ (Fin n)}
    {w₁ w₂ : ℝ} (hw : w₁ ≤ w₂) :
    hornNhd «Σ» r f xBar w₁ ⊆ hornNhd «Σ» r f xBar w₂ := fun _ hx ↦
  hx.trans (mul_le_mul_of_nonneg_right hw (pow_nonneg Metric.infDist_nonneg r))

/-- The set `F_r^Σ(x̄)` of functions `g : ℝ^n → ℝ` that are `C^r` on some open neighbourhood `U`
of `x̄` and satisfy `T^r g(z) ≡ 0` for all `z ∈ Σ ∩ U`. -/
@[expose, nolint defsWithUnderscore]
def flatPerturbSet {n : ℕ} («Σ» : Set (EuclideanSpace ℝ (Fin n))) (r : ℕ)
    (xBar : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n) → ℝ) :=
  {g | ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ xBar ∈ U ∧ ContDiffOn ℝ r g U ∧
    ∀ z ∈ «Σ» ∩ U, ∀ x, taylorPoly r g z x = 0}

/-- Definitional unfolding of `flatPerturbSet`. -/
theorem flatPerturbSet_def {n : ℕ} («Σ» : Set (EuclideanSpace ℝ (Fin n))) (r : ℕ)
    (xBar : EuclideanSpace ℝ (Fin n)) :
    flatPerturbSet «Σ» r xBar =
      {g | ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ xBar ∈ U ∧ ContDiffOn ℝ r g U ∧
        ∀ z ∈ «Σ» ∩ U, ∀ x, taylorPoly r g z x = 0} :=
  rfl

/-- Membership characterization for `flatPerturbSet`. -/
@[simp, grind =]
theorem mem_flatPerturbSet_iff {n : ℕ} {«Σ» : Set (EuclideanSpace ℝ (Fin n))} {r : ℕ}
    {xBar : EuclideanSpace ℝ (Fin n)} {g : EuclideanSpace ℝ (Fin n) → ℝ} :
    g ∈ flatPerturbSet «Σ» r xBar ↔
      ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ xBar ∈ U ∧ ContDiffOn ℝ r g U ∧
        ∀ z ∈ «Σ» ∩ U, ∀ x, taylorPoly r g z x = 0 :=
  Iff.rfl

/-- The zero function belongs to `flatPerturbSet Σ r xBar`. -/
theorem zero_mem_flatPerturbSet {n : ℕ} («Σ» : Set (EuclideanSpace ℝ (Fin n))) (r : ℕ)
    (xBar : EuclideanSpace ℝ (Fin n)) :
    (0 : EuclideanSpace ℝ (Fin n) → ℝ) ∈ flatPerturbSet «Σ» r xBar :=
  ⟨Set.univ, isOpen_univ, mem_univ xBar, contDiffOn_const, fun _ _ x ↦ taylorPoly_fun_zero r _ x⟩

/-- Negation preserves `flatPerturbSet Σ r xBar`. -/
theorem neg_mem_flatPerturbSet {n : ℕ} {«Σ» : Set (EuclideanSpace ℝ (Fin n))} {r : ℕ}
    {xBar : EuclideanSpace ℝ (Fin n)} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : g ∈ flatPerturbSet «Σ» r xBar) : (-g) ∈ flatPerturbSet «Σ» r xBar := by
  obtain ⟨U, hU, hxBar, hcd, hflat⟩ := hg
  refine ⟨U, hU, hxBar, hcd.neg, fun z hz x ↦ ?_⟩
  have hgz : ContDiffAt ℝ r g z := hcd.contDiffAt (hU.mem_nhds hz.2)
  have hneg : (-g) = fun y ↦ (-1 : ℝ) * g y := by ext y; simp
  rw [hneg, taylorPoly_const_smul hgz (-1) x, hflat z hz x, mul_zero]

/-- Addition preserves `flatPerturbSet Σ r xBar`. -/
theorem add_mem_flatPerturbSet {n : ℕ} {«Σ» : Set (EuclideanSpace ℝ (Fin n))} {r : ℕ}
    {xBar : EuclideanSpace ℝ (Fin n)} {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg₁ : g₁ ∈ flatPerturbSet «Σ» r xBar) (hg₂ : g₂ ∈ flatPerturbSet «Σ» r xBar) :
    (g₁ + g₂) ∈ flatPerturbSet «Σ» r xBar := by
  obtain ⟨U₁, hU₁, hx₁, hcd₁, hflat₁⟩ := hg₁
  obtain ⟨U₂, hU₂, hx₂, hcd₂, hflat₂⟩ := hg₂
  refine ⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨hx₁, hx₂⟩,
    (hcd₁.mono inter_subset_left).add (hcd₂.mono inter_subset_right), fun z hz x ↦ ?_⟩
  have h1 : ContDiffAt ℝ r g₁ z := hcd₁.contDiffAt (hU₁.mem_nhds hz.2.1)
  have h2 : ContDiffAt ℝ r g₂ z := hcd₂.contDiffAt (hU₂.mem_nhds hz.2.2)
  change taylorPoly r (fun y ↦ g₁ y + g₂ y) z x = 0
  rw [taylorPoly_add h1 h2 x, hflat₁ z ⟨hz.1, hz.2.1⟩ x, hflat₂ z ⟨hz.1, hz.2.2⟩ x, add_zero]

/-- Scalar multiplication preserves `flatPerturbSet Σ r xBar`. -/
theorem smul_mem_flatPerturbSet {n : ℕ} {«Σ» : Set (EuclideanSpace ℝ (Fin n))} {r : ℕ}
    {xBar : EuclideanSpace ℝ (Fin n)} (c : ℝ) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : g ∈ flatPerturbSet «Σ» r xBar) : (c • g) ∈ flatPerturbSet «Σ» r xBar := by
  obtain ⟨U, hU, hxBar, hcd, hflat⟩ := hg
  refine ⟨U, hU, hxBar, hcd.const_smul c, fun z hz x ↦ ?_⟩
  have hgz : ContDiffAt ℝ r g z := hcd.contDiffAt (hU.mem_nhds hz.2)
  change taylorPoly r (fun y ↦ c * g y) z x = 0
  rw [taylorPoly_const_smul hgz c x, hflat z hz x, mul_zero]

/-- Any function vanishing on a neighbourhood of `Σ ∩ U` belongs to `flatPerturbSet Σ r xBar`. -/
theorem mem_flatPerturbSet_of_eventuallyEq_zero_nhds {n : ℕ}
    («Σ» : Set (EuclideanSpace ℝ (Fin n))) (r : ℕ) (xBar : EuclideanSpace ℝ (Fin n))
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) (hxBar : xBar ∈ U) (hcd : ContDiffOn ℝ r g U)
    (hzero : ∀ z ∈ «Σ» ∩ U, g =ᶠ[𝓝 z] 0) :
    g ∈ flatPerturbSet «Σ» r xBar := by
  refine ⟨U, hU, hxBar, hcd, fun z hz x ↦ ?_⟩
  rw [taylorPoly_congr_nhds r (hzero z hz) x]
  exact taylorPoly_fun_zero r z x

/-! ### Section 3.3: Lemma 3.1 -/

private lemma norm_gradient_eq_norm_fderiv {n : ℕ} (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ‖gradient g x‖ = ‖fderiv ℝ g x‖ := by
  rw [gradient, LinearIsometryEquiv.norm_map]

private lemma norm_gradient_le_of_flat_on_ball {n r : ℕ} (hr : 1 ≤ r)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} {z : EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hg : ContDiffOn ℝ r g U)
    {δ M : ℝ} (hδ : 0 ≤ δ) (hM : 0 ≤ M) (hsub : Metric.closedBall z δ ⊆ U)
    (hbound : ∀ y ∈ Metric.closedBall z δ, ‖iteratedFDeriv ℝ r g y‖ ≤ M)
    (hflat : ∀ t, taylorPoly r g z t = 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.closedBall z δ) :
    ‖gradient g x‖ ≤ (M / ((r - 1).factorial : ℝ)) * ‖x - z‖ ^ (r - 1) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  rw [Nat.succ_sub_one, norm_gradient_eq_norm_fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  have hg_z : ContDiffAt ℝ (q + 1) g z :=
    hg.contDiffAt (hU.mem_nhds (hsub (Metric.mem_closedBall_self hδ)))
  have hderiv_flat : ∀ t, taylorPoly q (fun y ↦ fderiv ℝ g y u) z t = 0 := fun t ↦ by
    have hfd : fderiv ℝ (taylorPoly (q + 1) g z) t u = 0 := by
      have h0 : taylorPoly (q + 1) g z = 0 := funext hflat
      rw [h0]
      simp
    have heq := fderiv_taylorPoly_apply (Nat.succ_pos q) hg_z t u
    rw [Nat.succ_sub_one] at heq
    rw [← heq, hfd]
  rcases eq_or_ne q 0 with rfl | hq_pos
  · have hflat0 : fderiv ℝ g z u = 0 := by simpa using hderiv_flat z
    have hdiff : fderiv ℝ g x u = fderiv ℝ g x u - fderiv ℝ g z u := by rw [hflat0, sub_zero]
    rw [Real.norm_eq_abs, hdiff, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
    have hfz0 : fderiv ℝ g z = 0 := by
      have hg1 := (taylorPoly_eq_zero_iff_of_contDiffAt hg_z).1 hflat 1 le_rfl
      ext w
      have := congrFun (congrArg DFunLike.coe hg1) (fun _ : Fin 1 ↦ w)
      simpa [iteratedFDeriv_one_apply] using this
    have hfx_le : ‖fderiv ℝ g x - fderiv ℝ g z‖ ≤ M := by
      rw [hfz0, sub_zero, ← norm_iteratedFDeriv_one g]
      exact hbound x hx
    calc |fderiv ℝ g x u - fderiv ℝ g z u|
        = ‖(fderiv ℝ g x - fderiv ℝ g z) u‖ := by simp [Real.norm_eq_abs]
      _ ≤ ‖fderiv ℝ g x - fderiv ℝ g z‖ * ‖u‖ := (fderiv ℝ g x - fderiv ℝ g z).le_opNorm u
      _ ≤ M * ‖u‖ := mul_le_mul_of_nonneg_right hfx_le (norm_nonneg u)
  · have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.2 hq_pos
    have hfu_cd : ContDiffOn ℝ q (fun y ↦ fderiv ℝ g y u) U := by
      have hfd_on : ContDiffOn ℝ q (fderiv ℝ g) U := by
        intro y hy
        exact ((hg.contDiffAt (hU.mem_nhds hy)).fderiv_right le_rfl).contDiffWithinAt
      exact hfd_on.clm_apply contDiffOn_const
    have hfu_bd : ∀ y ∈ Metric.closedBall z δ,
        ‖iteratedFDeriv ℝ q (fun w ↦ fderiv ℝ g w u) y‖ ≤ M * ‖u‖ := fun y hy ↦ by
      have hyU : y ∈ U := hsub hy
      have hy_cd : ContDiffAt ℝ (q + 1) g y := hg.contDiffAt (hU.mem_nhds hyU)
      rw [iteratedFDeriv_fderiv_apply_at hy_cd u]
      have hfderiv_norm : ‖fderiv ℝ (iteratedFDeriv ℝ q g) y u‖ ≤
          ‖fderiv ℝ (iteratedFDeriv ℝ q g) y‖ * ‖u‖ :=
        (fderiv ℝ (iteratedFDeriv ℝ q g) y).le_opNorm u
      rw [norm_fderiv_iteratedFDeriv] at hfderiv_norm
      exact hfderiv_norm.trans (mul_le_mul_of_nonneg_right (hbound y hy) (norm_nonneg u))
    have hbd := abs_sub_taylorPoly_pred_le_of_norm_iteratedFDeriv_le hq1 hU hfu_cd hδ
      (mul_nonneg hM (norm_nonneg u)) hsub hfu_bd hx
    have hpred0 : taylorPoly (q - 1) (fun y ↦ fderiv ℝ g y u) z x = 0 := by
      have hz_cd := hfu_cd.contDiffAt (hU.mem_nhds (hsub (Metric.mem_closedBall_self hδ)))
      have hall := (taylorPoly_eq_zero_iff_of_contDiffAt hz_cd).1 hderiv_flat
      have hsub_le : ((q - 1 : ℕ) : WithTop ℕ∞) ≤ (q : ℕ) := by
        exact_mod_cast Nat.sub_le q 1
      have hsub_cd := hz_cd.of_le hsub_le
      exact (taylorPoly_eq_zero_iff_of_contDiffAt hsub_cd).2
        (fun j hj ↦ hall j (hj.trans (Nat.sub_le q 1))) x
    rw [hpred0, sub_zero] at hbd
    refine hbd.trans_eq ?_
    ring

/-- Relative Taylor flatness bounds: if `Σ` is nonempty, `r ≥ 1`, and `g ∈ flatPerturbSet Σ r xBar`,
then there exist positive constants `c > 0` and `δ > 0` such that
`|g x| ≤ c * (Metric.infDist x Σ) ^ r` and `‖gradient g x‖ ≤ c * (Metric.infDist x Σ) ^ (r - 1)`
for all `x ∈ Metric.closedBall xBar δ`. -/
theorem flatPerturbSet_bounds {n r : ℕ} (hr : 1 ≤ r)
    {«Σ» : Set (EuclideanSpace ℝ (Fin n))} (hS_ne : «Σ».Nonempty)
    {xBar : EuclideanSpace ℝ (Fin n)} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : g ∈ flatPerturbSet «Σ» r xBar) :
    ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ Metric.closedBall xBar δ,
      |g x| ≤ c * Metric.infDist x «Σ» ^ r ∧
      ‖gradient g x‖ ≤ c * Metric.infDist x «Σ» ^ (r - 1) := by
  obtain ⟨U, hU, hxBar, hcd, hflat⟩ := hg
  obtain ⟨R, hR, hball_sub⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds hxBar)
  let δ : ℝ := R / 6
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hcb_5δ : Metric.closedBall xBar (5 * δ) ⊆ U :=
    (Metric.closedBall_subset_ball (by dsimp [δ]; linarith)).trans hball_sub
  have hcont_iter :
      ContinuousOn (iteratedFDeriv ℝ r g) (Metric.closedBall xBar (5 * δ)) := fun y hy ↦
    ((hcd.contDiffAt (hU.mem_nhds (hcb_5δ hy))).iteratedFDeriv_right (i := r) (m := 0)
      (by simp)).continuousAt.continuousWithinAt
  have hM_ex : ∃ M : ℝ, 0 < M ∧
      ∀ y ∈ Metric.closedBall xBar (5 * δ), ‖iteratedFDeriv ℝ r g y‖ ≤ M := by
    have hK_cpt : IsCompact (Metric.closedBall xBar (5 * δ)) := isCompact_closedBall xBar (5 * δ)
    have hK_ne : (Metric.closedBall xBar (5 * δ)).Nonempty :=
      ⟨xBar, Metric.mem_closedBall_self (by positivity)⟩
    obtain ⟨y₀, _, hy₀_max⟩ :=
      hK_cpt.exists_isMaxOn hK_ne (continuous_norm.comp_continuousOn hcont_iter)
    refine ⟨max 1 ‖iteratedFDeriv ℝ r g y₀‖, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
      fun y hy ↦ (hy₀_max hy).trans (le_max_right _ _)⟩
  obtain ⟨M, hM, hM_bd⟩ := hM_ex
  have hcb_δ : Metric.closedBall xBar δ ⊆ U :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hcb_5δ
  have hK_cpt_δ : IsCompact (Metric.closedBall xBar δ) := isCompact_closedBall xBar δ
  have hK_ne_δ : (Metric.closedBall xBar δ).Nonempty := ⟨xBar, Metric.mem_closedBall_self hδ.le⟩
  have hMg_ex : ∃ Mg : ℝ, 0 ≤ Mg ∧ ∀ x ∈ Metric.closedBall xBar δ, |g x| ≤ Mg := by
    have hcont_g : ContinuousOn g (Metric.closedBall xBar δ) := hcd.continuousOn.mono hcb_δ
    obtain ⟨y₁, _, hy₁_max⟩ :=
      hK_cpt_δ.exists_isMaxOn hK_ne_δ (continuous_abs.comp_continuousOn hcont_g)
    exact ⟨|g y₁|, abs_nonneg _, fun x hx ↦ hy₁_max hx⟩
  obtain ⟨Mg, hMg, hMg_bd⟩ := hMg_ex
  have hMgr_ex : ∃ Mgr : ℝ, 0 ≤ Mgr ∧ ∀ x ∈ Metric.closedBall xBar δ, ‖gradient g x‖ ≤ Mgr := by
    have hr_cast : ((0 : WithTop ℕ∞) + 1) ≤ (r : ℕ) := by
      simpa using (show ((1 : ℕ) : WithTop ℕ∞) ≤ (r : ℕ) from by exact_mod_cast hr)
    have hcont_fd : ContinuousOn (fderiv ℝ g) (Metric.closedBall xBar δ) := by
      have hfd1 : ContinuousOn (fderiv ℝ g) U := fun y hy ↦
        ((hcd.contDiffAt (hU.mem_nhds hy)).fderiv_right (m := 0)
          hr_cast).continuousAt.continuousWithinAt
      exact hfd1.mono hcb_δ
    have hcont_grad : ContinuousOn (gradient g) (Metric.closedBall xBar δ) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp_continuousOn
        hcont_fd
    obtain ⟨y₂, _, hy₂_max⟩ :=
      hK_cpt_δ.exists_isMaxOn hK_ne_δ (continuous_norm.comp_continuousOn hcont_grad)
    exact ⟨‖gradient g y₂‖, norm_nonneg _, fun x hx ↦ hy₂_max hx⟩
  obtain ⟨Mgr, hMgr, hMgr_bd⟩ := hMgr_ex
  let K : ℝ :=
    max (M * 2 ^ r / ((r - 1).factorial : ℝ) + M * 2 ^ r / (r.factorial : ℝ) + 1)
      (Mg / δ ^ r + Mgr / δ ^ (r - 1) + 1)
  have hK : 0 < K := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨K, hK, δ, hδ, fun x hx ↦ ?_⟩
  by_cases hd_ge : δ ≤ Metric.infDist x «Σ»
  · have hg_bd : |g x| ≤ K * Metric.infDist x «Σ» ^ r := by
      have h1 : Mg ≤ (Mg / δ ^ r) * Metric.infDist x «Σ» ^ r := by
        have hpow : δ ^ r ≤ Metric.infDist x «Σ» ^ r := pow_le_pow_left₀ hδ.le hd_ge r
        calc Mg = (Mg / δ ^ r) * δ ^ r := by field_simp [hδ.ne']
          _ ≤ (Mg / δ ^ r) * Metric.infDist x «Σ» ^ r :=
              mul_le_mul_of_nonneg_left hpow (div_nonneg hMg (pow_nonneg hδ.le r))
      have h2 : (Mg / δ ^ r) ≤ K :=
        le_trans (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg le_rfl
          (div_nonneg hMgr (pow_nonneg hδ.le _))) zero_le_one) (le_max_right _ _)
      exact (hMg_bd x hx).trans (h1.trans (mul_le_mul_of_nonneg_right h2
        (pow_nonneg Metric.infDist_nonneg r)))
    have hgr_bd : ‖gradient g x‖ ≤ K * Metric.infDist x «Σ» ^ (r - 1) := by
      have h1 : Mgr ≤ (Mgr / δ ^ (r - 1)) * Metric.infDist x «Σ» ^ (r - 1) := by
        have hpow : δ ^ (r - 1) ≤ Metric.infDist x «Σ» ^ (r - 1) :=
          pow_le_pow_left₀ hδ.le hd_ge (r - 1)
        calc Mgr = (Mgr / δ ^ (r - 1)) * δ ^ (r - 1) := by field_simp [hδ.ne']
          _ ≤ (Mgr / δ ^ (r - 1)) * Metric.infDist x «Σ» ^ (r - 1) :=
              mul_le_mul_of_nonneg_left hpow (div_nonneg hMgr (pow_nonneg hδ.le _))
      have h2 : (Mgr / δ ^ (r - 1)) ≤ K :=
        le_trans (le_add_of_le_of_nonneg (le_add_of_nonneg_of_le
          (div_nonneg hMg (pow_nonneg hδ.le r)) le_rfl) zero_le_one) (le_max_right _ _)
      exact (hMgr_bd x hx).trans (h1.trans (mul_le_mul_of_nonneg_right h2
        (pow_nonneg Metric.infDist_nonneg _)))
    exact ⟨hg_bd, hgr_bd⟩
  · push Not at hd_ge
    let d := Metric.infDist x «Σ»
    have hd_nonneg : 0 ≤ d := Metric.infDist_nonneg
    have hd_lt : d < δ := hd_ge
    rcases eq_or_lt_of_le hd_nonneg with hd0 | hd_pos
    · have hx_cl : x ∈ closure «Σ» := (Metric.mem_closure_iff_infDist_zero hS_ne).2 hd0.symm
      have hxU : x ∈ U := hcb_δ hx
      have hnear : ∀ m : ℕ, ∃ z ∈ «Σ» ∩ U, dist x z < 1 / ((m : ℝ) + 1) := fun m ↦ by
        obtain ⟨ρ, hρ, hball_U⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds hxU)
        obtain ⟨z, hz_mem, hz_ball⟩ := Metric.mem_closure_iff.1 hx_cl
          (min ρ (1 / ((m : ℝ) + 1))) (lt_min hρ (by positivity))
        refine ⟨z, ⟨hz_mem, hball_U (Metric.mem_ball.2 ((lt_of_lt_of_le
          (by simpa [dist_comm] using hz_ball) (min_le_left _ _))))⟩, ?_⟩
        exact lt_of_lt_of_le hz_ball (min_le_right _ _)
      choose z_seq hz_mem hz_dist using hnear
      have hz_tend : Tendsto z_seq atTop (𝓝 x) := by
        rw [Metric.tendsto_atTop]
        intro τ hτ
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hτ
        refine ⟨N, fun m hm ↦ ?_⟩
        rw [dist_comm]
        have hlt := hz_dist m
        have hle : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
        exact hlt.trans (hle.trans_lt hN)
      have hgx_zero : g x = 0 := by
        have hseq_zero : ∀ m, g (z_seq m) = 0 := fun m ↦ by
          have hz_cd := hcd.contDiffAt (hU.mem_nhds (hz_mem m).2)
          have hall := (taylorPoly_eq_zero_iff_of_contDiffAt hz_cd).1 (hflat (z_seq m) (hz_mem m)) 0
            (Nat.zero_le r)
          have h0 := congrFun (congrArg DFunLike.coe hall) Fin.elim0
          simpa using h0
        have hlim : Tendsto (fun m ↦ g (z_seq m)) atTop (𝓝 (g x)) :=
          (hcd.continuousOn.continuousAt (hU.mem_nhds hxU)).tendsto.comp hz_tend
        have hlim0 : Tendsto (fun m ↦ g (z_seq m)) atTop (𝓝 (0 : ℝ)) := by simp [hseq_zero]
        exact tendsto_nhds_unique hlim hlim0
      have hgrad_zero : gradient g x = 0 := by
        have hseq_zero : ∀ m, gradient g (z_seq m) = 0 := fun m ↦
          gradient_eq_zero_of_taylorPoly_eq_zero hr (hcd.contDiffAt (hU.mem_nhds (hz_mem m).2))
            (hflat (z_seq m) (hz_mem m))
        have hcont_grad : ContinuousAt (gradient g) x := by
          have hr_cast : ((0 : WithTop ℕ∞) + 1) ≤ (r : ℕ) := by
            simpa using (show ((1 : ℕ) : WithTop ℕ∞) ≤ (r : ℕ) from by exact_mod_cast hr)
          have hfd_at : ContinuousAt (fderiv ℝ g) x :=
            ((hcd.contDiffAt (hU.mem_nhds hxU)).fderiv_right (m := 0) hr_cast).continuousAt
          exact (InnerProductSpace.toDual ℝ
            (EuclideanSpace ℝ (Fin n))).symm.continuous.continuousAt.comp hfd_at
        have hlim : Tendsto (fun m ↦ gradient g (z_seq m)) atTop (𝓝 (gradient g x)) :=
          hcont_grad.tendsto.comp hz_tend
        have hlim0 : Tendsto (fun m ↦ gradient g (z_seq m)) atTop
            (𝓝 (0 : EuclideanSpace ℝ (Fin n))) := by simp [hseq_zero]
        exact tendsto_nhds_unique hlim hlim0
      rw [hgx_zero, hgrad_zero, abs_zero, norm_zero]
      exact ⟨mul_nonneg hK.le (pow_nonneg hd_nonneg r),
        mul_nonneg hK.le (pow_nonneg hd_nonneg (r - 1))⟩
    · have hd_lt2 : d < 2 * d := by linarith
      obtain ⟨z, hz_mem, hxz⟩ := (Metric.infDist_lt_iff hS_ne).1 hd_lt2
      have hxz_norm : ‖x - z‖ < 2 * d := by simpa [dist_eq_norm] using hxz
      have hx_xBar : ‖x - xBar‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
      have hcb_z : Metric.closedBall z ‖x - z‖ ⊆ Metric.closedBall xBar (5 * δ) := fun y hy ↦ by
        rw [Metric.mem_closedBall, dist_eq_norm] at hy ⊢
        have htri : ‖y - xBar‖ ≤ ‖y - z‖ + (‖z - x‖ + ‖x - xBar‖) := by
          linarith [norm_sub_le_norm_sub_add_norm_sub y z xBar,
            norm_sub_le_norm_sub_add_norm_sub z x xBar]
        rw [norm_sub_rev z x] at htri
        linarith
      have hcb_z_U : Metric.closedBall z ‖x - z‖ ⊆ U := hcb_z.trans hcb_5δ
      have hzU : z ∈ U := hcb_z_U (Metric.mem_closedBall_self (norm_nonneg _))
      have hbound_z : ∀ y ∈ Metric.closedBall z ‖x - z‖, ‖iteratedFDeriv ℝ r g y‖ ≤ M :=
        fun y hy ↦ hM_bd y (hcb_z hy)
      have hflat_z : ∀ t, taylorPoly r g z t = 0 := hflat z ⟨hz_mem, hzU⟩
      have hx_cbz : x ∈ Metric.closedBall z ‖x - z‖ := by simp [Metric.mem_closedBall, dist_eq_norm]
      have hg_est := abs_sub_taylorPoly_pred_le_of_norm_iteratedFDeriv_le hr hU hcd
        (norm_nonneg (x - z)) hM.le hcb_z_U hbound_z hx_cbz
      have hg_pred0 : taylorPoly (r - 1) g z x = 0 := by
        have hz_cd := hcd.contDiffAt (hU.mem_nhds hzU)
        have hall := (taylorPoly_eq_zero_iff_of_contDiffAt hz_cd).1 hflat_z
        have hsub_le : ((r - 1 : ℕ) : WithTop ℕ∞) ≤ (r : ℕ) := by
          exact_mod_cast Nat.sub_le r 1
        have hsub_cd := hz_cd.of_le hsub_le
        exact (taylorPoly_eq_zero_iff_of_contDiffAt hsub_cd).2
          (fun j hj ↦ hall j (hj.trans (Nat.sub_le r 1))) x
      rw [hg_pred0, sub_zero] at hg_est
      have hgr_est := norm_gradient_le_of_flat_on_ball hr hU hcd (norm_nonneg (x - z)) hM.le
        hcb_z_U hbound_z hflat_z hx_cbz
      have hpow_r : ‖x - z‖ ^ r ≤ (2 * d) ^ r :=
        pow_le_pow_left₀ (norm_nonneg _) hxz_norm.le r
      have hpow_r1 : ‖x - z‖ ^ (r - 1) ≤ (2 * d) ^ (r - 1) :=
        pow_le_pow_left₀ (norm_nonneg _) hxz_norm.le (r - 1)
      have hmul_r : (M / (r.factorial : ℝ)) * ‖x - z‖ ^ r ≤ K * d ^ r := by
        have h1 : (M / (r.factorial : ℝ)) * ‖x - z‖ ^ r ≤
            (M * 2 ^ r / (r.factorial : ℝ)) * d ^ r := by
          calc (M / (r.factorial : ℝ)) * ‖x - z‖ ^ r
              ≤ (M / (r.factorial : ℝ)) * (2 * d) ^ r :=
                  mul_le_mul_of_nonneg_left hpow_r (by positivity)
            _ = (M * 2 ^ r / (r.factorial : ℝ)) * d ^ r := by rw [mul_pow]; ring
        have h2 : M * 2 ^ r / (r.factorial : ℝ) ≤ K :=
          le_trans (by
            have : 0 ≤ M * 2 ^ r / ((r - 1).factorial : ℝ) := by positivity
            linarith) (le_max_left _ _)
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (pow_nonneg hd_nonneg r))
      have hmul_r1 : (M / ((r - 1).factorial : ℝ)) * ‖x - z‖ ^ (r - 1) ≤ K * d ^ (r - 1) := by
        have h1 : (M / ((r - 1).factorial : ℝ)) * ‖x - z‖ ^ (r - 1) ≤
            (M * 2 ^ r / ((r - 1).factorial : ℝ)) * d ^ (r - 1) := by
          have h2_le : (2 : ℝ) ^ (r - 1) ≤ 2 ^ r :=
            pow_le_pow_right₀ (by norm_num) (Nat.sub_le r 1)
          calc (M / ((r - 1).factorial : ℝ)) * ‖x - z‖ ^ (r - 1)
              ≤ (M / ((r - 1).factorial : ℝ)) * (2 * d) ^ (r - 1) :=
                  mul_le_mul_of_nonneg_left hpow_r1 (by positivity)
            _ = (M * 2 ^ (r - 1) / ((r - 1).factorial : ℝ)) * d ^ (r - 1) := by
                  rw [mul_pow]; ring
            _ ≤ (M * 2 ^ r / ((r - 1).factorial : ℝ)) * d ^ (r - 1) := by
                  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hd_nonneg _)
                  gcongr
        have h2 : M * 2 ^ r / ((r - 1).factorial : ℝ) ≤ K :=
          le_trans (by
            have : 0 ≤ M * 2 ^ r / (r.factorial : ℝ) := by positivity
            linarith) (le_max_left _ _)
        exact h1.trans (mul_le_mul_of_nonneg_right h2 (pow_nonneg hd_nonneg _))
      exact ⟨hg_est.trans hmul_r, hgr_est.trans hmul_r1⟩

/-- Extended-real (`edistToSet`) relative Taylor flatness bounds, holding unconditionally even when
`Σ = ∅` under the extended distance `edistToSet x ∅ = ⊤`. -/
theorem flatPerturbSet_edist_bounds {n r : ℕ} (hr : 1 ≤ r)
    {«Σ» : Set (EuclideanSpace ℝ (Fin n))} {xBar : EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : g ∈ flatPerturbSet «Σ» r xBar) :
    ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ Metric.closedBall xBar δ,
      (ENNReal.ofReal |g x| ≤ ENNReal.ofReal c * edistToSet x «Σ» ^ r) ∧
      (ENNReal.ofReal ‖gradient g x‖ ≤ ENNReal.ofReal c * edistToSet x «Σ» ^ (r - 1)) := by
  by_cases hS_ne : «Σ».Nonempty
  · obtain ⟨c, hc, δ, hδ, hbd⟩ := flatPerturbSet_bounds hr hS_ne hg
    refine ⟨c, hc, δ, hδ, fun x hx ↦ ?_⟩
    rw [edistToSet_of_nonempty x hS_ne, ← ENNReal.ofReal_pow Metric.infDist_nonneg,
      ← ENNReal.ofReal_pow Metric.infDist_nonneg,
      ← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_mul hc.le]
    exact ⟨ENNReal.ofReal_le_ofReal (hbd x hx).1, ENNReal.ofReal_le_ofReal (hbd x hx).2⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hS_ne
    subst hS_ne
    obtain ⟨U, hU, hxBar, hcd, _⟩ := hg
    obtain ⟨R, hR, hball_sub⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds hxBar)
    let δ : ℝ := R / 2
    have hδ : 0 < δ := half_pos hR
    have hcb : Metric.closedBall xBar δ ⊆ U :=
      (Metric.closedBall_subset_ball (half_lt_self hR)).trans hball_sub
    have hcont_fd : ContinuousOn (fderiv ℝ g) (Metric.closedBall xBar δ) := by
      have hr_cast : ((0 : WithTop ℕ∞) + 1) ≤ (r : ℕ) := by
        simpa using (show ((1 : ℕ) : WithTop ℕ∞) ≤ (r : ℕ) from by exact_mod_cast hr)
      have hfd1 : ContinuousOn (fderiv ℝ g) U := fun y hy ↦
        ((hcd.contDiffAt (hU.mem_nhds hy)).fderiv_right (m := 0)
          hr_cast).continuousAt.continuousWithinAt
      exact hfd1.mono hcb
    have hcont_grad : ContinuousOn (gradient g) (Metric.closedBall xBar δ) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp_continuousOn
        hcont_fd
    have hK_ne : (Metric.closedBall xBar δ).Nonempty := ⟨xBar, Metric.mem_closedBall_self hδ.le⟩
    obtain ⟨y₀, _, hy₀⟩ :=
      (isCompact_closedBall xBar δ).exists_isMaxOn hK_ne
        (continuous_norm.comp_continuousOn hcont_grad)
    let c : ℝ := max 1 ‖gradient g y₀‖
    have hc : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨c, hc, δ, hδ, fun x hx ↦ ?_⟩
    rw [edistToSet_empty]
    have hr0 : r ≠ 0 := Nat.ne_of_gt hr
    have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
    rw [ENNReal.top_pow hr0, ENNReal.mul_top hc0]
    refine ⟨le_top, ?_⟩
    rcases eq_or_ne (r - 1) 0 with h0 | hpos
    · rw [h0, pow_zero, mul_one]
      exact ENNReal.ofReal_le_ofReal ((hy₀ hx).trans (le_max_right _ _))
    · rw [ENNReal.top_pow hpos, ENNReal.mul_top hc0]
      exact le_top

/-- Sharpness of the `Σ.Nonempty` guard on `flatPerturbSet_bounds` under Mathlib's totalized
`Metric.infDist x ∅ = 0`: the constant function `g ≡ 1` lies in `flatPerturbSet ∅ r xBar` yet
violates `|g x| ≤ c * (Metric.infDist x ∅) ^ r` for every `r ≥ 1`. -/
theorem exists_counterexample_flatPerturbSet_bounds_empty_sigma (n r : ℕ) (hr : 1 ≤ r)
    (xBar : EuclideanSpace ℝ (Fin n)) :
    ∃ g : EuclideanSpace ℝ (Fin n) → ℝ,
      g ∈ flatPerturbSet (∅ : Set (EuclideanSpace ℝ (Fin n))) r xBar ∧
      ¬ ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ x ∈ Metric.closedBall xBar δ,
        |g x| ≤ c * Metric.infDist x (∅ : Set (EuclideanSpace ℝ (Fin n))) ^ r := by
  refine ⟨fun _ ↦ 1, ⟨Set.univ, isOpen_univ, mem_univ xBar, contDiffOn_const, fun z hz ↦ ?_⟩, ?_⟩
  · exact False.elim hz.1
  · rintro ⟨c, hc, δ, hδ, hbd⟩
    have h1 := hbd xBar (Metric.mem_closedBall_self hδ.le)
    simp only [Metric.infDist_empty, zero_pow (Nat.ne_of_gt hr), mul_zero, abs_one] at h1
    linarith

end Papers.arxiv_2602_13965
