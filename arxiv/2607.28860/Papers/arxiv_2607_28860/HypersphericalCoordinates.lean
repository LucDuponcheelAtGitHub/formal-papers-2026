module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralph Saxton, Katarzyna Saxton, "Some
   remarks on structured Keyfitz-Kranzer systems", arXiv:2607.28860,
   https://arxiv.org/abs/2607.28860, DOI: https://doi.org/10.1007/s10659-026-10220-5. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2607_28860.PolarDecomposition

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Norm

/-!
# Hyperspherical Coordinates and Angular Characteristic Transport

Formalization of the hyperspherical coordinate parametrization of $S^{n-1}$, antipodal reflection
symmetry, orthogonality and norms of coordinate partial derivatives $\partial_{\vartheta_i}\Theta$,
and the angular characteristic transport equation $D_\lambda \vartheta = 0$ away from polar
singularities from Section 2 (and Eq. `\re{odd}`) of Ralph Saxton and Katarzyna Saxton,
*Some remarks on structured Keyfitz-Kranzer systems* (`arXiv:2607.28860`,
`Ohio-finref4.tex`, lines 252–276 and 700).

## Main declarations

- `polarSphere`, `norm_polarSphere`, `polarSphere_mem_sphere`: hyperspherical parametrization
  `\re{polar}` of $S^{n-1}$.
- `antipodeAngles`, `polarSphere_antipodeAngles`: antipodal reflection `\re{odd}`.
- `contDiff_polarSphere`, `inner_polarSphere_deriv_eq_zero`,
  `inner_deriv_polarSphere_update_eq_zero`, `norm_sq_deriv_polarSphere_update`: smoothness,
  orthogonality, and norms of $\partial_{\vartheta_i} \Theta$.
- `dirDerivVec_polarSphere_eq_sum`, `dirDeriv_angles_eq_zero_of_dirDerivVec_polarSphere`:
  angular transport $D_c \vartheta = 0$ away from polar singularities (`\re{Rpolar}`), together
  with the polar-singularity sharpness witness `not_dirDeriv_angles_eq_zero_at_pole_sol`.

## Source correspondence

- `Ohio-finref4.tex`:
  Section 2 (`lines 252–276`, `\re{polar}`, footnote `\re{Rpolar}`) and Section 4.2 (`line 700`,
  `\re{odd}`).

## Formalization Notes

None for this module. Routine domain hypotheses made explicit in Lean: `sin ϑ_k ≠ 0`
(`k + 1 < n - 1`) to avoid coordinate singularities of the hyperspherical chart in `\re{Rpolar}`.
-/

@[expose] public section

noncomputable section

open Filter Metric Topology RealInnerProductSpace
open scoped ContDiff

namespace Papers.arxiv_2607_28860

section Helpers

private lemma inner_deriv_eq_zero_of_eventually_norm_eq' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {γ : ℝ → E} {τ : ℝ} (hγ : ∀ᶠ s in 𝓝 τ, ‖γ s‖ = ‖γ τ‖) :
    ⟪γ τ, deriv γ τ⟫ = 0 := by
  have hextr : IsLocalExtr (fun s ↦ ‖γ s‖) τ :=
    IsMinFilter.isExtrFilter (hγ.mono fun _ hs ↦ hs.ge)
  simpa [fderiv_apply_one_eq_deriv] using hextr.inner_fderiv_eq_zero (1 : ℝ)

private lemma hasDerivAt_euclidean_iff {n : ℕ} {γ : ℝ → EuclideanSpace ℝ (Fin n)}
    {v : EuclideanSpace ℝ (Fin n)} {τ : ℝ} :
    HasDerivAt γ v τ ↔ ∀ j : Fin n, HasDerivAt (fun s ↦ γ s j) (v j) τ :=
  ⟨fun h j ↦ (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) j).hasFDerivAt.comp_hasDerivAt τ h,
    fun h ↦ (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt
      τ (hasDerivAt_pi.mpr h)⟩

private lemma deriv_pi_apply {m : ℕ} {f : ℝ → (Fin m → ℝ)} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (i : Fin m) : deriv f x i = deriv (fun t ↦ f t i) x :=
  ((hasDerivAt_pi.mp hf.hasDerivAt) i).deriv.symm

end Helpers

section HypersphericalCoordinates

/-- Hyperspherical parametrization `polarSphere n ϑ : EuclideanSpace ℝ (Fin n)` of $S^{n-1}$
(`\re{polar}`). -/
def polarSphere (n : ℕ) (ϑ : Fin (n - 1) → ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j : Fin n ↦
    (∏ k ∈ Finset.univ.filter (fun k : Fin (n - 1) ↦ k.1 < j.1), Real.sin (ϑ k)) *
      if h : j.1 < n - 1 then Real.cos (ϑ ⟨j.1, h⟩) else 1

theorem polarSphere_def (n : ℕ) :
    polarSphere n = fun ϑ ↦ WithLp.toLp 2 fun j : Fin n ↦
      (∏ k ∈ Finset.univ.filter (fun k : Fin (n - 1) ↦ k.1 < j.1), Real.sin (ϑ k)) *
        if h : j.1 < n - 1 then Real.cos (ϑ ⟨j.1, h⟩) else 1 := rfl

@[simp, grind =]
theorem polarSphere_apply (n : ℕ) (ϑ : Fin (n - 1) → ℝ) (j : Fin n) :
    polarSphere n ϑ j =
      (∏ k ∈ Finset.univ.filter (fun k : Fin (n - 1) ↦ k.1 < j.1), Real.sin (ϑ k)) *
        if h : j.1 < n - 1 then Real.cos (ϑ ⟨j.1, h⟩) else 1 := rfl

/-- Leading coordinate of `polarSphere (k + 2) ϑ` is `cos (ϑ 0)`. -/
theorem polarSphere_succ_zero (k : ℕ) (ϑ : Fin (k + 1) → ℝ) :
    polarSphere (k + 2) ϑ 0 = Real.cos (ϑ 0) := by
  simp [polarSphere_apply]

/-- Inductive coordinate formula for `polarSphere (k + 2) ϑ`:
`polarSphere (k + 2) ϑ j.succ = sin (ϑ 0) * polarSphere (k + 1) (ϑ ∘ Fin.succ) j`. -/
theorem polarSphere_succ_succ (k : ℕ) (ϑ : Fin (k + 1) → ℝ) (j : Fin (k + 1)) :
    polarSphere (k + 2) ϑ j.succ =
      Real.sin (ϑ 0) * polarSphere (k + 1) (fun q ↦ ϑ q.succ) j := by
  rw [polarSphere_apply, polarSphere_apply, Finset.prod_filter, Finset.prod_filter]
  have hprod :
      (∏ a : Fin (k + 1), if a.1 < j.succ.1 then Real.sin (ϑ a) else 1) =
        Real.sin (ϑ 0) *
          ∏ a : Fin k, if a.1 < j.1 then Real.sin (ϑ a.succ) else 1 := by
    rw [Fin.prod_univ_succ]
    simp [Fin.val_succ]
  have hcos :
      (if h : j.succ.1 < k + 2 - 1 then Real.cos (ϑ ⟨j.succ.1, h⟩) else 1) =
        if h : j.1 < k + 1 - 1 then Real.cos (ϑ (Fin.succ ⟨j.1, h⟩)) else 1 := by
    have hiff : j.succ.1 < k + 2 - 1 ↔ j.1 < k + 1 - 1 := by simp [Fin.val_succ]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · rfl
  have hL :
      (∏ a : Fin (k + 2 - 1), if a.1 < j.succ.1 then Real.sin (ϑ a) else 1) =
        Real.sin (ϑ 0) *
          ∏ a : Fin (k + 1 - 1), if a.1 < j.1 then Real.sin (ϑ a.succ) else 1 := hprod
  rw [hL, hcos, mul_assoc]

private lemma sum_sq_polarSphere_succ :
    ∀ (m : ℕ) (ϑ : Fin m → ℝ), ∑ j : Fin (m + 1), (polarSphere (m + 1) ϑ j) ^ 2 = 1
  | 0, ϑ => by simp [polarSphere_apply]
  | k + 1, ϑ => by
    rw [Fin.sum_univ_succ]
    simp_rw [polarSphere_succ_zero, polarSphere_succ_succ, mul_pow, ← Finset.mul_sum]
    have hih : (∑ j : Fin (k + 1), (polarSphere (k + 1) (fun q ↦ ϑ q.succ) j) ^ 2) = 1 :=
      sum_sq_polarSphere_succ k (fun q ↦ ϑ q.succ)
    have hsum : Real.sin (ϑ 0) ^ 2 *
        ∑ j : Fin (k + 1), (polarSphere (k + 1) (fun q ↦ ϑ q.succ) j) ^ 2 =
        Real.sin (ϑ 0) ^ 2 :=
      (congrArg (Real.sin (ϑ 0) ^ 2 * ·) hih).trans (mul_one _)
    rw [hsum, Real.cos_sq_add_sin_sq]

/-- Every hyperspherical point `polarSphere n ϑ` has unit norm for `1 ≤ n`. -/
theorem norm_polarSphere {n : ℕ} (hn : 1 ≤ n) (ϑ : Fin (n - 1) → ℝ) :
    ‖polarSphere n ϑ‖ = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hnorm_sq : ‖polarSphere (m + 1) ϑ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]; exact sum_sq_polarSphere_succ m ϑ
  exact (sq_eq_one_iff.mp hnorm_sq).resolve_right
    (by linarith [norm_nonneg (polarSphere (m + 1) ϑ)])

/-- Every hyperspherical point `polarSphere n ϑ` lies on `Metric.sphere 0 1` for `1 ≤ n`. -/
theorem polarSphere_mem_sphere {n : ℕ} (hn : 1 ≤ n) (ϑ : Fin (n - 1) → ℝ) :
    polarSphere n ϑ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  rw [Metric.mem_sphere, dist_zero_right]; exact norm_polarSphere hn ϑ

/-- Antipodal reflection in hyperspherical angles (`\re{odd}`):
$(\vartheta_0, \dots, \vartheta_{n-3}, \vartheta_{n-2}) \mapsto
(\pi - \vartheta_0, \dots, \pi - \vartheta_{n-3}, \pi + \vartheta_{n-2})$. -/
def antipodeAngles (n : ℕ) (ϑ : Fin (n - 1) → ℝ) (i : Fin (n - 1)) : ℝ :=
  if i.1 + 1 < n - 1 then Real.pi - ϑ i else Real.pi + ϑ i

theorem antipodeAngles_def (n : ℕ) :
    antipodeAngles n = fun ϑ i ↦
      if i.1 + 1 < n - 1 then Real.pi - ϑ i else Real.pi + ϑ i := rfl

@[simp, grind =]
theorem antipodeAngles_apply (n : ℕ) (ϑ : Fin (n - 1) → ℝ) (i : Fin (n - 1)) :
    antipodeAngles n ϑ i = if i.1 + 1 < n - 1 then Real.pi - ϑ i else Real.pi + ϑ i := rfl

private lemma polarSphere_antipodeAngles_succ :
    ∀ (k : ℕ) (ϑ : Fin (k + 1) → ℝ),
      polarSphere (k + 2) (antipodeAngles (k + 2) ϑ) = -polarSphere (k + 2) ϑ
  | 0, ϑ => by
    ext j; fin_cases j
    · simp [polarSphere_apply, antipodeAngles_apply, add_comm Real.pi, Real.cos_add_pi]
    · simp [polarSphere_apply, antipodeAngles_apply, add_comm Real.pi, Real.sin_add_pi]
  | k + 1, ϑ => by
    ext j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp only [PiLp.neg_apply]
      rw [polarSphere_succ_zero (k + 1), polarSphere_succ_zero (k + 1), antipodeAngles_apply]
      simp [Real.cos_pi_sub]
    · simp only [PiLp.neg_apply]
      rw [polarSphere_succ_succ (k + 1), polarSphere_succ_succ (k + 1)]
      let i0 : Fin (k + 2) := 0
      have h0 : antipodeAngles (k + 3) ϑ i0 = Real.pi - ϑ i0 := by
        simp [antipodeAngles_apply, i0]
      have hsucc : (fun q : Fin (k + 1) ↦ antipodeAngles (k + 1 + 2) ϑ q.succ) =
          antipodeAngles (k + 1 + 1) (fun q ↦ ϑ q.succ) := by
        funext q; simp only [antipodeAngles_apply, Fin.val_succ]
        have hiff : q.1 + 1 + 1 < k + 1 + 2 - 1 ↔ q.1 + 1 < k + 1 + 1 - 1 := by omega
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd (hiff.mp h1) h2
        · exact absurd (hiff.mpr h2) h1
        · rfl
      rw [show (0 : Fin (k + 2)) = i0 from rfl, h0, Real.sin_pi_sub]
      have hih := congrArg (fun v : EuclideanSpace ℝ (Fin (k + 2)) ↦ v i)
        (polarSphere_antipodeAngles_succ k (fun q ↦ ϑ q.succ))
      simp only [PiLp.neg_apply] at hih
      have hterm :
          (polarSphere (k + 1 + 1) (fun q ↦ antipodeAngles (k + 1 + 2) ϑ q.succ)).ofLp i =
            -((polarSphere (k + 1 + 1) fun q ↦ ϑ q.succ).ofLp i) :=
        (congrArg (fun α ↦ (polarSphere (k + 1 + 1) α).ofLp i) hsucc).trans hih
      rw [hterm]; ring

/-- Applying `antipodeAngles n` negates `polarSphere n` (`\re{odd}`) for all `2 ≤ n`. -/
theorem polarSphere_antipodeAngles {n : ℕ} (hn : 2 ≤ n) (ϑ : Fin (n - 1) → ℝ) :
    polarSphere n (antipodeAngles n ϑ) = -polarSphere n ϑ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact polarSphere_antipodeAngles_succ k ϑ

/-- Smoothness (`C^∞`) of `polarSphere n`. -/
theorem contDiff_polarSphere (n : ℕ) : ContDiff ℝ ∞ (polarSphere n) := by
  rw [contDiff_euclidean]
  intro j
  refine ContDiff.mul
    (contDiff_prod fun k _ ↦
      Real.contDiff_sin.comp (contDiff_apply ℝ (fun _ : Fin (n - 1) ↦ ℝ) k)) ?_
  split_ifs with h
  · exact Real.contDiff_cos.comp
      (contDiff_apply ℝ (fun _ : Fin (n - 1) ↦ ℝ) (⟨j.1, h⟩ : Fin (n - 1)))
  · exact contDiff_const

/-- Differentiability of `polarSphere n`. -/
theorem differentiable_polarSphere (n : ℕ) : Differentiable ℝ (polarSphere n) :=
  (contDiff_polarSphere n).differentiable (by simp)

private lemma hasDerivAt_polarSphere_update_succ_zero (k : ℕ) (ϑ : Fin (k + 1) → ℝ) :
    HasDerivAt (fun θ ↦ polarSphere (k + 2) (Function.update ϑ (0 : Fin (k + 1)) θ))
      (WithLp.toLp 2 <| Fin.cons (-Real.sin (ϑ (0 : Fin (k + 1))))
        (fun j : Fin (k + 1) ↦
          Real.cos (ϑ (0 : Fin (k + 1))) * polarSphere (k + 1) (fun q ↦ ϑ q.succ) j))
      (ϑ (0 : Fin (k + 1))) := by
  rw [hasDerivAt_euclidean_iff]
  intro j
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · simp only [Fin.cons_zero]
    have hfun : (fun θ ↦ polarSphere (k + 2) (Function.update ϑ (0 : Fin (k + 1)) θ) 0) =
        fun θ ↦ Real.cos θ := funext fun θ ↦ by
      rw [polarSphere_succ_zero]; simp
    rw [hfun]; exact Real.hasDerivAt_cos _
  · simp only [Fin.cons_succ]
    have hfun : (fun θ ↦ polarSphere (k + 2) (Function.update ϑ (0 : Fin (k + 1)) θ) i.succ) =
        fun θ ↦ Real.sin θ * polarSphere (k + 1) (fun q ↦ ϑ q.succ) i := by
      funext θ; rw [polarSphere_succ_succ, Function.update_self]
      have hsub : (fun q : Fin k ↦ Function.update ϑ (0 : Fin (k + 1)) θ q.succ) =
          fun q : Fin k ↦ ϑ q.succ :=
        funext fun q ↦ Function.update_of_ne (Fin.succ_ne_zero q) θ ϑ
      exact congrArg (fun α ↦ Real.sin θ * polarSphere (k + 1) α i) hsub
    rw [hfun]; exact (Real.hasDerivAt_sin _).mul_const _

private lemma hasDerivAt_polarSphere_update_succ_succ (k : ℕ) (ϑ : Fin (k + 1) → ℝ) (m : Fin k) :
    HasDerivAt (fun θ ↦ polarSphere (k + 2) (Function.update ϑ m.succ θ))
      (WithLp.toLp 2 <| Fin.cons 0 (fun j : Fin (k + 1) ↦
        Real.sin (ϑ (0 : Fin (k + 1))) *
          deriv (fun θ ↦ polarSphere (k + 1) (Function.update (fun q ↦ ϑ q.succ) m θ))
            (ϑ m.succ) j)) (ϑ m.succ) := by
  have hdiff : DifferentiableAt ℝ
      (fun θ ↦ polarSphere (k + 1) (Function.update (fun q ↦ ϑ q.succ) m θ)) (ϑ m.succ) := by
    refine (differentiable_polarSphere (k + 1) _).comp (ϑ m.succ) ?_
    rw [differentiableAt_pi]; intro q
    by_cases hqm : q = m
    · subst hqm; simp
    · simp [Function.update_of_ne hqm, differentiableAt_const]
  rw [hasDerivAt_euclidean_iff]; intro j
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · simp only [Fin.cons_zero]
    have hfun : (fun θ ↦ polarSphere (k + 2) (Function.update ϑ m.succ θ) 0) =
        fun _ ↦ Real.cos (ϑ (0 : Fin (k + 1))) := funext fun θ ↦ by
      rw [polarSphere_succ_zero, Function.update_of_ne (Fin.succ_ne_zero m).symm]
    rw [hfun]; exact hasDerivAt_const _ _
  · simp only [Fin.cons_succ]
    have hfun : (fun θ ↦ polarSphere (k + 2) (Function.update ϑ m.succ θ) i.succ) =
        fun θ ↦ Real.sin (ϑ (0 : Fin (k + 1))) *
          polarSphere (k + 1) (Function.update (fun q ↦ ϑ q.succ) m θ) i := by
      funext θ; rw [polarSphere_succ_succ, Function.update_of_ne (Fin.succ_ne_zero m).symm]
      have hsub : (fun q : Fin k ↦ Function.update ϑ m.succ θ q.succ) =
          Function.update (fun q : Fin k ↦ ϑ q.succ) m θ := by
        funext q; by_cases hqm : q = m
        · subst hqm; simp
        · simp [Function.update_of_ne hqm, Function.update_of_ne (mt Fin.succ_inj.mp hqm)]
      exact congrArg (fun α ↦ Real.sin (ϑ (0 : Fin (k + 1))) * polarSphere (k + 1) α i) hsub
    rw [hfun]; exact ((hasDerivAt_euclidean_iff.mp hdiff.hasDerivAt) i).const_mul _

/-- Orthogonality of `polarSphere n ϑ` to each coordinate partial derivative
`∂_{ϑ_i} polarSphere n ϑ`. -/
theorem inner_polarSphere_deriv_eq_zero {n : ℕ} (hn : 1 ≤ n) (ϑ : Fin (n - 1) → ℝ)
    (i : Fin (n - 1)) :
    ⟪polarSphere n ϑ, deriv (fun θ ↦ polarSphere n (Function.update ϑ i θ)) (ϑ i)⟫ = 0 := by
  have h0 := inner_deriv_eq_zero_of_eventually_norm_eq'
    (γ := fun θ ↦ polarSphere n (Function.update ϑ i θ)) (τ := ϑ i)
    (Eventually.of_forall fun θ ↦ by rw [norm_polarSphere hn, norm_polarSphere hn])
  simpa [Function.update_eq_self] using h0

private lemma sum_mul_inner_eq {m : ℕ} (a b : ℝ) (x y : EuclideanSpace ℝ (Fin m)) :
    (∑ l : Fin m, (a * x l) * (b * y l)) = a * b * ⟪y, x⟫ := by
  rw [PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma inner_deriv_polarSphere_zero_succ (k : ℕ) (ϑ : Fin (k + 2) → ℝ) (m : Fin (k + 1)) :
    ⟪deriv (fun θ ↦ polarSphere (k + 3) (Function.update ϑ (0 : Fin (k + 2)) θ))
        (ϑ (0 : Fin (k + 2))),
      deriv (fun θ ↦ polarSphere (k + 3) (Function.update ϑ m.succ θ)) (ϑ m.succ)⟫ = 0 := by
  rw [(hasDerivAt_polarSphere_update_succ_zero (k + 1) ϑ).deriv,
    (hasDerivAt_polarSphere_update_succ_succ (k + 1) ϑ m).deriv, PiLp.inner_apply,
    Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, RCLike.inner_apply, conj_trivial, zero_mul, zero_add]
  change (∑ l : Fin (k + 2),
      (Real.sin (ϑ (0 : Fin (k + 2))) *
        deriv (fun θ ↦ polarSphere (k + 2) (Function.update (fun q ↦ ϑ q.succ) m θ))
          (ϑ m.succ) l) *
      (Real.cos (ϑ (0 : Fin (k + 2))) * polarSphere (k + 2) (fun q ↦ ϑ q.succ) l)) = 0
  rw [sum_mul_inner_eq, inner_polarSphere_deriv_eq_zero (by omega), mul_zero]

private lemma inner_deriv_polarSphere_succ_eq_zero :
    ∀ (k : ℕ) (ϑ : Fin (k + 1) → ℝ) (i j : Fin (k + 1)), i ≠ j →
      ⟪deriv (fun θ ↦ polarSphere (k + 2) (Function.update ϑ i θ)) (ϑ i),
        deriv (fun θ ↦ polarSphere (k + 2) (Function.update ϑ j θ)) (ϑ j)⟫ = 0
  | 0, _, i, j, hij => absurd (Fin.ext (by omega)) hij
  | k + 1, ϑ, i, j, hij => by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨m₁, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨m₂, rfl⟩
    · exact absurd rfl hij
    · exact inner_deriv_polarSphere_zero_succ k ϑ m₂
    · rw [real_inner_comm]; exact inner_deriv_polarSphere_zero_succ k ϑ m₁
    · have hm12 : m₁ ≠ m₂ := fun heq ↦ hij (congrArg Fin.succ heq)
      rw [(hasDerivAt_polarSphere_update_succ_succ (k + 1) ϑ m₁).deriv,
        (hasDerivAt_polarSphere_update_succ_succ (k + 1) ϑ m₂).deriv, PiLp.inner_apply,
        Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, RCLike.inner_apply, conj_trivial, mul_zero,
        zero_add]
      have hinner := sum_mul_inner_eq (Real.sin (ϑ (0 : Fin (k + 2))))
        (Real.sin (ϑ (0 : Fin (k + 2))))
        (deriv (fun θ ↦ polarSphere (k + 2) (Function.update (fun q ↦ ϑ q.succ) m₂ θ))
          (ϑ m₂.succ))
        (deriv (fun θ ↦ polarSphere (k + 2) (Function.update (fun q ↦ ϑ q.succ) m₁ θ))
          (ϑ m₁.succ))
      have hih := inner_deriv_polarSphere_succ_eq_zero k (fun q ↦ ϑ q.succ) m₁ m₂ hm12
      exact (hinner.trans (congrArg _ hih)).trans (mul_zero _)

/-- Pairwise orthogonality of distinct coordinate partial derivatives of `polarSphere n`. -/
theorem inner_deriv_polarSphere_update_eq_zero {n : ℕ} (ϑ : Fin (n - 1) → ℝ)
    {i j : Fin (n - 1)} (hij : i ≠ j) :
    ⟪deriv (fun θ ↦ polarSphere n (Function.update ϑ i θ)) (ϑ i),
      deriv (fun θ ↦ polarSphere n (Function.update ϑ j θ)) (ϑ j)⟫ = 0 := by
  rcases n with _ | _ | k
  · exact Fin.elim0 i
  · exact Fin.elim0 i
  · exact inner_deriv_polarSphere_succ_eq_zero k ϑ i j hij

private lemma norm_sq_deriv_polarSphere_succ :
    ∀ (k : ℕ) (ϑ : Fin (k + 1) → ℝ) (i : Fin (k + 1)),
      ‖deriv (fun θ ↦ polarSphere (k + 2) (Function.update ϑ i θ)) (ϑ i)‖ ^ 2 =
        ∏ m : Fin (k + 1), if m.1 < i.1 then Real.sin (ϑ m) ^ 2 else 1
  | 0, ϑ, i => by
    have hi : i = 0 := Fin.ext (by omega)
    subst hi
    rw [(hasDerivAt_polarSphere_update_succ_zero 0 ϑ).deriv, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_succ]
    simp [polarSphere_apply, Real.sin_sq_add_cos_sq]
  | k + 1, ϑ, i => by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨m, rfl⟩
    · rw [(hasDerivAt_polarSphere_update_succ_zero (k + 1) ϑ).deriv,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, mul_pow, ← Finset.mul_sum, Fin.val_zero]
      have hnorm : ∑ l : Fin (k + 2), polarSphere (k + 2) (fun q ↦ ϑ q.succ) l ^ 2 = 1 := by
        have hsq := congrArg (fun r : ℝ ↦ r ^ 2)
          (norm_polarSphere (n := k + 2) (by omega) (fun q ↦ ϑ q.succ))
        rw [EuclideanSpace.real_norm_sq_eq] at hsq
        simpa using hsq
      rw [hnorm, mul_one, neg_sq, Real.sin_sq_add_cos_sq]; simp
    · rw [(hasDerivAt_polarSphere_update_succ_succ (k + 1) ϑ m).deriv,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_add, mul_pow, ← Finset.mul_sum]
      have hih := norm_sq_deriv_polarSphere_succ k (fun q ↦ ϑ q.succ) m
      rw [EuclideanSpace.real_norm_sq_eq] at hih
      rw [Fin.prod_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ, ↓reduceIte,
        Nat.add_lt_add_iff_right]
      exact congrArg (Real.sin (ϑ (0 : Fin (k + 2))) ^ 2 * ·) hih

/-- Squared Euclidean norm of `∂_{ϑ_i} polarSphere n ϑ`:
$$\|\partial_{\vartheta_i} \Theta\|^2 = \prod_{k < i} \sin^2 \vartheta_k.$$ -/
theorem norm_sq_deriv_polarSphere_update (n : ℕ) (ϑ : Fin (n - 1) → ℝ) (i : Fin (n - 1)) :
    ‖deriv (fun θ ↦ polarSphere n (Function.update ϑ i θ)) (ϑ i)‖ ^ 2 =
      ∏ k : Fin (n - 1), if k.1 < i.1 then Real.sin (ϑ k) ^ 2 else 1 := by
  rcases n with _ | _ | k
  · exact Fin.elim0 i
  · exact Fin.elim0 i
  · exact norm_sq_deriv_polarSphere_succ k ϑ i

/-- Fréchet derivative of `polarSphere n` on standard basis vectors equals the slice derivative. -/
theorem fderiv_polarSphere_single (n : ℕ) (ϑ : Fin (n - 1) → ℝ) (i : Fin (n - 1)) :
    fderiv ℝ (polarSphere n) ϑ (Pi.single i 1) =
      deriv (fun θ ↦ polarSphere n (Function.update ϑ i θ)) (ϑ i) := by
  have hline : HasDerivAt (fun θ : ℝ ↦ Function.update ϑ i θ) (Pi.single i 1) (ϑ i) := by
    rw [hasDerivAt_pi]; intro q
    by_cases hqi : q = i
    · subst hqi
      have hfun : (fun θ ↦ Function.update ϑ q θ q) = id :=
        funext fun θ ↦ Function.update_self q θ ϑ
      rw [hfun, Pi.single_eq_same]; exact hasDerivAt_id (ϑ q)
    · simp [Function.update_of_ne hqi, Pi.single_eq_of_ne hqi, hasDerivAt_const]
  have hf := (differentiable_polarSphere n ϑ).hasFDerivAt
  rw [← Function.update_eq_self i ϑ] at hf
  have hcomp := hf.comp_hasDerivAt (ϑ i) hline
  rw [Function.update_eq_self] at hcomp
  exact hcomp.deriv.symm

private lemma deriv_polarSphere_comp {n : ℕ} {α : ℝ → (Fin (n - 1) → ℝ)} {τ : ℝ}
    (hα : DifferentiableAt ℝ α τ) :
    deriv (fun s ↦ polarSphere n (α s)) τ =
      ∑ i : Fin (n - 1), deriv (fun s ↦ α s i) τ •
        deriv (fun θ ↦ polarSphere n (Function.update (α τ) i θ)) (α τ i) := by
  have hd := ((differentiable_polarSphere n (α τ)).hasFDerivAt.comp_hasDerivAt τ
    hα.hasDerivAt).deriv
  have hvec : deriv α τ = ∑ i : Fin (n - 1), deriv (fun s ↦ α s i) τ • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply, deriv_pi_apply hα]
  change deriv (polarSphere n ∘ α) τ = _
  rw [hd, hvec, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, fderiv_polarSphere_single]

/-- Chain-rule decomposition of `dirDerivVec c (polarSphere n ∘ ϑ)` into coordinate partial
derivatives along `polarSphere n`. -/
theorem dirDerivVec_polarSphere_eq_sum {n : ℕ} {c : ℝ × ℝ → ℝ}
    {Θ : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {ϑ : ℝ × ℝ → (Fin (n - 1) → ℝ)} {t x : ℝ}
    (hΘ : ∀ p, Θ p = polarSphere n (ϑ p))
    (hϑt : DifferentiableAt ℝ (fun s ↦ ϑ (s, x)) t)
    (hϑx : DifferentiableAt ℝ (fun y ↦ ϑ (t, y)) x) :
    dirDerivVec c Θ t x =
      ∑ i : Fin (n - 1),
        dirDeriv c (fun p ↦ ϑ p i) t x •
          deriv (fun θ ↦ polarSphere n (Function.update (ϑ (t, x)) i θ)) (ϑ (t, x) i) := by
  have hfun : Θ = fun p ↦ polarSphere n (ϑ p) := funext hΘ
  rw [dirDerivVec_apply, hfun]
  change deriv (fun s ↦ polarSphere n (ϑ (s, x))) t +
      c (t, x) • deriv (fun y ↦ polarSphere n (ϑ (t, y))) x = _
  rw [deriv_polarSphere_comp hϑt, deriv_polarSphere_comp hϑx, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, ← add_smul, dirDeriv_apply]

/-- **Angular characteristic transport** (`\re{Rpolar}`, footnote line 252): away from polar
singularities (`sin (ϑ (t, x) k) ≠ 0` for `k + 1 < n - 1`), `D_c Θ = 0` implies `D_c (ϑ i) = 0`. -/
theorem dirDeriv_angles_eq_zero_of_dirDerivVec_polarSphere {n : ℕ} {c : ℝ × ℝ → ℝ}
    {Θ : ℝ × ℝ → EuclideanSpace ℝ (Fin n)} {ϑ : ℝ × ℝ → (Fin (n - 1) → ℝ)} {t x : ℝ}
    (hΘ : ∀ p, Θ p = polarSphere n (ϑ p))
    (hϑt : DifferentiableAt ℝ (fun s ↦ ϑ (s, x)) t)
    (hϑx : DifferentiableAt ℝ (fun y ↦ ϑ (t, y)) x)
    (hDΘ : dirDerivVec c Θ t x = 0)
    (hnonsing : ∀ k : Fin (n - 1), k.1 + 1 < n - 1 → Real.sin (ϑ (t, x) k) ≠ 0)
    (i : Fin (n - 1)) :
    dirDeriv c (fun p ↦ ϑ p i) t x = 0 := by
  let V : Fin (n - 1) → EuclideanSpace ℝ (Fin n) :=
    fun j ↦ deriv (fun θ ↦ polarSphere n (Function.update (ϑ (t, x)) j θ)) (ϑ (t, x) j)
  have hsum : ∑ j : Fin (n - 1), dirDeriv c (fun p ↦ ϑ p j) t x • V j = 0 :=
    (dirDerivVec_polarSphere_eq_sum hΘ hϑt hϑx).symm.trans hDΘ
  have hinner : ⟪V i, ∑ j : Fin (n - 1), dirDeriv c (fun p ↦ ϑ p j) t x • V j⟫ = 0 := by
    rw [hsum, inner_zero_right]
  rw [inner_sum] at hinner
  have hsingle :
      (∑ j : Fin (n - 1), ⟪V i, dirDeriv c (fun p ↦ ϑ p j) t x • V j⟫) =
        dirDeriv c (fun p ↦ ϑ p i) t x * ‖V i‖ ^ 2 := by
    rw [Finset.sum_eq_single i]
    · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, mul_comm]
    · intro j _ hji
      rw [real_inner_smul_right, inner_deriv_polarSphere_update_eq_zero (ϑ (t, x)) hji.symm,
        mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsingle] at hinner
  have hnorm_ne : ‖V i‖ ^ 2 ≠ 0 := by
    rw [norm_sq_deriv_polarSphere_update, Finset.prod_ne_zero_iff]
    intro k _
    split_ifs with hki
    · exact pow_ne_zero 2 (hnonsing k (by omega))
    · exact one_ne_zero
  exact (mul_eq_zero.mp hinner).resolve_right hnorm_ne

/-- Sharpness witness for `\re{Rpolar}` at a polar singularity (`n = 3`, `ϑ₀ = 0`): when
`sin (ϑ₀) = 0`, `D_c Θ = 0` holds for `ϑ(t, x) = ![0, t]`, while `D_c (ϑ₁) = 1 ≠ 0`. -/
theorem not_dirDeriv_angles_eq_zero_at_pole (c : ℝ × ℝ → ℝ) (t x : ℝ) :
    let ϑ : ℝ × ℝ → (Fin 2 → ℝ) := fun p ↦ ![0, p.1]
    let Θ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p ↦ polarSphere 3 (ϑ p)
    dirDerivVec c Θ t x = 0 ∧ dirDeriv c (fun p ↦ ϑ p 1) t x = 1 := by
  intro ϑ Θ
  have hconst : Θ = fun _ ↦ !₂[1, 0, 0] := by
    funext p; ext j; fin_cases j <;> simp [Θ, ϑ, polarSphere_apply, Finset.prod_filter]
  exact ⟨by rw [dirDerivVec_apply, hconst]; simp [deriv_const'], by simp [dirDeriv_apply, ϑ]⟩

/-- Genuine `n = 3` classical Keyfitz–Kranzer solution (`IsClassicalKKSol`, `u ≠ 0`) showing
regularity away from poles is needed in `\re{Rpolar}` (`ϑ₀ = 0`). -/
theorem not_dirDeriv_angles_eq_zero_at_pole_sol (t x : ℝ) :
    let φ : EuclideanSpace ℝ (Fin 3) → ℝ := fun v ↦ v 0
    let u : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun _ ↦ !₂[1, 0, 0]
    let ϑ : ℝ × ℝ → (Fin 2 → ℝ) := fun p ↦ ![0, p.1]
    IsClassicalKKSol φ u Set.univ ∧ u (t, x) ≠ 0 ∧
      (∀ p, unitTheta u p = polarSphere 3 (ϑ p)) ∧
      dirDerivVec (fun p ↦ φ (u p)) (unitTheta u) t x = 0 ∧
      dirDeriv (fun p ↦ φ (u p)) (fun p ↦ ϑ p 1) t x = 1 := by
  intro φ u ϑ
  have hnorm : ‖(!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    have hsq : ‖(!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; norm_num
    nlinarith [norm_nonneg (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))]
  have hunit : unitTheta u = fun _ ↦ !₂[1, 0, 0] := by
    funext p; rw [unitTheta_apply]; simp [u, hnorm]
  have hsph : ∀ p, unitTheta u p = polarSphere 3 (ϑ p) := fun p ↦ by
    rw [hunit]; ext j; fin_cases j <;> simp [ϑ, polarSphere_apply, Finset.prod_filter]
  have hsol : IsClassicalKKSol φ u Set.univ := fun s y _ ↦
    ⟨differentiableAt_const _,
      differentiableAt_const (𝕜 := ℝ) (φ !₂[1, 0, 0] • !₂[1, 0, 0]),
      by simp [u, φ, deriv_const']⟩
  have hne : u (t, x) ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h0; simp [u] at h
  exact ⟨hsol, hne, hsph,
    by rw [dirDerivVec_apply, hunit]; simp [deriv_const'],
    by simp [dirDeriv_apply, ϑ]⟩

end HypersphericalCoordinates

end Papers.arxiv_2607_28860
