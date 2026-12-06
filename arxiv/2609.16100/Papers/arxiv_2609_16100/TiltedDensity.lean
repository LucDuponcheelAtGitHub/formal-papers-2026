module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Bansal, Yunbum Kook, "A simpler
   proof of the Matrix Spencer Theorem", arXiv:2609.16100, https://arxiv.org/abs/2609.16100.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2609_16100.Barrier
public import Papers.arxiv_2609_16100.Interpolation
public import Papers.arxiv_2609_16100.SmoothWeight

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Open Barrier Domain, Smooth Tilted Density, and Resolvent Weight

This module bridges the tilted Gaussian probability measure $\mu_t$ from Section 2.2 of Nikhil
Bansal and Yunbum Kook, *A Simpler Proof of the Matrix Spencer Theorem* (`arXiv:2609.16100`),
with Lebesgue integration on the open convex barrier domain
$\Omega_t = \{g \in \mathbb{R}^n : \|t X(g)\| < 1\}$, under standard Lean axioms. On $\Omega_t$,
the scalar density $\rho_t(g) = \frac{(2\pi)^{-n/2}}{Z_t} \exp(-\|g\|^2/2 - V(t X(g)))$ and the
resolvent $R_t(g) = (I - t X(g))^{-1}$ are smooth ($C^\infty$) and strictly positive / positive
definite; both $\rho_t$ and the weighted product $\rho_t R_t$ are Lebesgue-integrable on
$\Omega_t$, and integration against $\mu_t$ coincides with Lebesgue integration against $\rho_t$
over $\Omega_t$.

## Main declarations

- `Papers.«arxiv-2609.16100».barrierDomain`: the open, nonempty, convex, origin-symmetric domain
  $\Omega_t = \{g \in \mathbb{R}^n : \|t X(g)\| < 1\}$.
- `Papers.«arxiv-2609.16100».barrierResolvent`: the resolvent field $R_t(g) = (I - t X(g))^{-1}$,
  with positive-definiteness and $C^\infty$ regularity on $\Omega_t$.
- `Papers.«arxiv-2609.16100».tiltedDensity`: the normalized scalar Lebesgue density $\rho_t$ on
  $\Omega_t$, with positivity, $C^\infty$ regularity, unit total mass on $\Omega_t$, and
  equivalence between `tiltedMeasure` integrals and set integrals over $\Omega_t$.
- `Papers.«arxiv-2609.16100».resolventExpectation`: the expected resolvent
  $S_t = \mathbb{E}_{\mu_t}[(I - t X)^{-1}]$.

## Source correspondence

- Nikhil Bansal and Yunbum Kook, *A Simpler Proof of the Matrix Spencer Theorem*
  (`arXiv:2609.16100`), Section 2.2--2.3 and Appendix B (`\label{app:curvature}`):
  `barrierDomain`, `barrierResolvent`, `tiltedDensity`, `resolventExpectation`,
  `integral_tiltedMeasure_eq_setIntegral`, `integrableOn_tiltedDensity_smul_barrierResolvent`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Topology
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder

namespace Papers.arxiv_2609_16100

/-- The open convex barrier domain $\Omega_t = \{g \in \mathbb{R}^n : \|t X(g)\| < 1\}$. -/
def barrierDomain (r : ℝ) {n d : ℕ} (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {g | ‖t • rescaledMatrix r A g‖ < 1}

/-- Definitional equation for `Papers.«arxiv-2609.16100».barrierDomain`. -/
theorem barrierDomain_def (r : ℝ) {n d : ℕ} (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    barrierDomain r A t = {g | ‖t • rescaledMatrix r A g‖ < 1} := by
  rfl

/-- Membership characterization for `Papers.«arxiv-2609.16100».barrierDomain`. -/
@[simp]
theorem mem_barrierDomain_iff {r : ℝ} {n d : ℕ} {A : Fin n → Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    {g : EuclideanSpace ℝ (Fin n)} :
    g ∈ barrierDomain r A t ↔ ‖t • rescaledMatrix r A g‖ < 1 := by
  rfl

/-- The origin belongs to `barrierDomain r A t` for all parameters. -/
theorem zero_mem_barrierDomain (r : ℝ) {n d : ℕ} (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ barrierDomain r A t := by
  simp

/-- Nonemptiness of `barrierDomain r A t`. -/
theorem barrierDomain_nonempty (r : ℝ) {n d : ℕ} (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    (barrierDomain r A t).Nonempty :=
  ⟨0, zero_mem_barrierDomain r A t⟩

/-- Origin-symmetry of `barrierDomain r A t`. -/
theorem neg_mem_barrierDomain {r : ℝ} {n d : ℕ} {A : Fin n → Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    {g : EuclideanSpace ℝ (Fin n)} (hg : g ∈ barrierDomain r A t) :
    -g ∈ barrierDomain r A t := by
  simpa [smul_neg] using hg

private noncomputable def rescaledLinearCLM (r : ℝ) {n d : ℕ}
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  let lm : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    { toFun := fun g ↦ t • rescaledMatrix r A g
      map_add' := fun _ _ ↦ by
        simp [rescaledMatrix_def, add_smul, Finset.sum_add_distrib, smul_add]
      map_smul' := fun c _ ↦ by
        ext i j
        simp only [rescaledMatrix_def, Matrix.smul_apply, Matrix.sum_apply,
          PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        simp_rw [mul_assoc, ← Finset.mul_sum]
        ring }
  { toLinearMap := lm, cont := LinearMap.continuous_of_finiteDimensional lm }

@[simp]
private lemma rescaledLinearCLM_apply (r : ℝ) {n d : ℕ}
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) (g : EuclideanSpace ℝ (Fin n)) :
    rescaledLinearCLM r A t g = t • rescaledMatrix r A g := rfl

/-- Openness of `barrierDomain r A t`. -/
theorem isOpen_barrierDomain (r : ℝ) {n d : ℕ} (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    IsOpen (barrierDomain r A t) := by
  rw [barrierDomain_def]
  exact isOpen_lt (rescaledLinearCLM r A t).continuous.norm continuous_const

/-- Convexity of `barrierDomain r A t`. -/
theorem convex_barrierDomain (r : ℝ) {n d : ℕ} (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    Convex ℝ (barrierDomain r A t) := by
  intro x hx y hy a b ha hb hab
  rw [mem_barrierDomain_iff] at hx hy ⊢
  let Y₁ : Matrix (Fin d) (Fin d) ℝ := t • rescaledMatrix r A x
  let Y₂ : Matrix (Fin d) (Fin d) ℝ := t • rescaledMatrix r A y
  have hlin : t • rescaledMatrix r A (a • x + b • y) = a • Y₁ + b • Y₂ := by
    rw [← rescaledLinearCLM_apply, map_add, map_smul, map_smul]
    rfl
  rw [hlin]
  have haY : ‖a • Y₁‖ = a * ‖Y₁‖ := by rw [norm_smul a Y₁, Real.norm_of_nonneg ha]
  have hbY : ‖b • Y₂‖ = b * ‖Y₂‖ := by rw [norm_smul b Y₂, Real.norm_of_nonneg hb]
  have htri : ‖a • Y₁ + b • Y₂‖ ≤ a * ‖Y₁‖ + b * ‖Y₂‖ :=
    (norm_add_le _ _).trans_eq (by rw [haY, hbY])
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab
    subst hab
    simpa [Y₂] using hy
  · have h1 : a * ‖Y₁‖ < a * 1 := mul_lt_mul_of_pos_left hx ha_pos
    have h2 : b * ‖Y₂‖ ≤ b * 1 := mul_le_mul_of_nonneg_left hy.le hb
    linarith

/-- The resolvent matrix field $R_t(g) = (I - t X(g))^{-1}$. -/
def barrierResolvent (r : ℝ) {n d : ℕ} (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (g : EuclideanSpace ℝ (Fin n)) : Matrix (Fin d) (Fin d) ℝ :=
  (1 - t • rescaledMatrix r A g)⁻¹

/-- Definitional equation for `Papers.«arxiv-2609.16100».barrierResolvent`. -/
theorem barrierResolvent_def (r : ℝ) {n d : ℕ} (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    barrierResolvent r A t = fun g ↦ (1 - t • rescaledMatrix r A g)⁻¹ := by
  rfl

/-- Evaluation of `Papers.«arxiv-2609.16100».barrierResolvent` at `g`. -/
@[simp]
theorem barrierResolvent_apply (r : ℝ) {n d : ℕ} (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (t : ℝ)
    (g : EuclideanSpace ℝ (Fin n)) :
    barrierResolvent r A t g = (1 - t • rescaledMatrix r A g)⁻¹ := by
  rfl

/-- Positive definiteness of `barrierResolvent r A t g` for `g ∈ barrierDomain r A t`. -/
theorem posDef_barrierResolvent {r : ℝ} {n d : ℕ} {A : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ i, (A i).IsHermitian) {t : ℝ} {g : EuclideanSpace ℝ (Fin n)}
    (hg : g ∈ barrierDomain r A t) :
    (barrierResolvent r A t g).PosDef := by
  rw [barrierResolvent_apply]
  have hHerm : (t • rescaledMatrix r A g).IsHermitian := by
    have h := isHermitian_rescaledMatrix (r := r) hA g
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, h.eq]
  exact (posDef_one_sub_of_norm_lt_one hHerm hg).1.inv

/-- Symmetry of `barrierResolvent r A t g` for `g ∈ barrierDomain r A t`. -/
theorem isHermitian_barrierResolvent {r : ℝ} {n d : ℕ} {A : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ i, (A i).IsHermitian) {t : ℝ} {g : EuclideanSpace ℝ (Fin n)}
    (hg : g ∈ barrierDomain r A t) :
    (barrierResolvent r A t g).IsHermitian :=
  (posDef_barrierResolvent hA hg).isHermitian

private lemma continuous_entry_l2Op {d : ℕ} (i j : Fin d) :
    Continuous (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i j) :=
  continuous_iff_continuousAt.mpr fun M ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
    ⟨ε, hε, fun {N} hNM ↦ by
      rw [Real.dist_eq, dist_eq_norm] at *
      exact (Matrix.norm_apply_le_l2_opNorm (N - M) i j).trans_lt hNM⟩

private def entryProjCLM {d : ℕ} (i j : Fin d) : Matrix (Fin d) (Fin d) ℝ →L[ℝ] ℝ :=
  { toFun := fun M ↦ M i j
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    cont := continuous_entry_l2Op i j }

@[simp]
private lemma entryProjCLM_apply {d : ℕ} (i j : Fin d) (M : Matrix (Fin d) (Fin d) ℝ) :
    entryProjCLM i j M = M i j := rfl

private def singleEntryCLM {d : ℕ} (i j : Fin d) : ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  let lm : ℝ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    { toFun := fun x ↦ Matrix.of fun a b ↦ if a = i ∧ b = j then x else 0
      map_add' := fun x y ↦ by
        ext a b
        simp only [Matrix.of_apply, Matrix.add_apply]
        split_ifs <;> simp
      map_smul' := fun c x ↦ by
        ext a b
        simp only [Matrix.of_apply, Matrix.smul_apply]
        split_ifs <;> simp }
  { toLinearMap := lm, cont := LinearMap.continuous_of_finiteDimensional lm }

@[simp]
private lemma singleEntryCLM_apply {d : ℕ} (i j a b : Fin d) (x : ℝ) :
    singleEntryCLM i j x a b = if a = i ∧ b = j then x else 0 := rfl

private lemma contDiff_top_det_l2Op (d : ℕ) :
    ContDiff ℝ ⊤ (Matrix.det : Matrix (Fin d) (Fin d) ℝ → ℝ) := by
  have hdet_eq : (Matrix.det : Matrix (Fin d) (Fin d) ℝ → ℝ) = fun M ↦
      ∑ σ : Equiv.Perm (Fin d),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin d, entryProjCLM (σ i) i M := by
    ext M
    simp only [Matrix.det_apply, entryProjCLM_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [hdet_eq]
  fun_prop

private lemma contDiff_top_matrix_of_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : ℕ} {F : E → Matrix (Fin d) (Fin d) ℝ}
    (hF : ∀ i j : Fin d, ContDiff ℝ ⊤ (fun x ↦ F x i j)) :
    ContDiff ℝ ⊤ F := by
  have hsum : F = fun x ↦ ∑ i : Fin d, ∑ j : Fin d, singleEntryCLM i j (F x i j) := by
    ext x a b
    simp only [Matrix.sum_apply, singleEntryCLM_apply]
    rw [Finset.sum_eq_single a (fun i _ hia ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hia.symm])
      (fun ha ↦ (ha (Finset.mem_univ a)).elim)]
    rw [Finset.sum_eq_single b (fun j _ hjb ↦ by simp [hjb.symm])
      (fun hb ↦ (hb (Finset.mem_univ b)).elim)]
    simp
  rw [hsum]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ (singleEntryCLM i j).contDiff.comp (hF i j)

private lemma contDiff_top_adjugate_l2Op (d : ℕ) :
    ContDiff ℝ ⊤ (Matrix.adjugate : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) := by
  refine contDiff_top_matrix_of_entries fun i j ↦ ?_
  have h_eq : (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M.adjugate i j) =
      Matrix.det ∘ fun M : Matrix (Fin d) (Fin d) ℝ ↦ M.updateRow j (Pi.single i 1) := by
    ext M
    exact Matrix.adjugate_apply M i j
  rw [h_eq]
  refine (contDiff_top_det_l2Op d).comp (contDiff_top_matrix_of_entries fun k l ↦ ?_)
  by_cases hkj : k = j
  · subst hkj
    simp only [Matrix.updateRow_self]
    exact contDiff_const
  · simp only [Matrix.updateRow_ne hkj]
    exact (entryProjCLM k l).contDiff

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `barrierResolvent r A t` on `barrierDomain r A t`. -/
theorem contDiffOn_barrierResolvent {r : ℝ} {n d : ℕ} {A : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ i, (A i).IsHermitian) (t : ℝ) :
    ContDiffOn ℝ ⊤ (barrierResolvent r A t) (barrierDomain r A t) := by
  have hmap : ContDiff ℝ ⊤ (fun g : EuclideanSpace ℝ (Fin n) ↦ 1 - t • rescaledMatrix r A g) :=
    contDiff_const.sub (rescaledLinearCLM r A t).contDiff
  have hdet : ContDiff ℝ ⊤
      (fun g : EuclideanSpace ℝ (Fin n) ↦ (1 - t • rescaledMatrix r A g).det) :=
    (contDiff_top_det_l2Op d).comp hmap
  have hadj : ContDiff ℝ ⊤
      (fun g : EuclideanSpace ℝ (Fin n) ↦ (1 - t • rescaledMatrix r A g).adjugate) :=
    (contDiff_top_adjugate_l2Op d).comp hmap
  have hne : ∀ g ∈ barrierDomain r A t, (1 - t • rescaledMatrix r A g).det ≠ 0 := by
    intro g hg
    have hHerm : (t • rescaledMatrix r A g).IsHermitian := by
      have h := isHermitian_rescaledMatrix (r := r) hA g
      simp only [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, h.eq]
    exact (posDef_one_sub_of_norm_lt_one hHerm hg).1.det_pos.ne'
  have h_eq : barrierResolvent r A t = fun g ↦
      ((1 - t • rescaledMatrix r A g).det)⁻¹ • (1 - t • rescaledMatrix r A g).adjugate := by
    ext g i j
    rw [barrierResolvent_apply, Matrix.inv_def, Ring.inverse_eq_inv']
  rw [h_eq]
  exact (hdet.contDiffOn.inv hne).smul hadj.contDiffOn

/-- The normalized scalar Lebesgue probability density on `barrierDomain r A t`:
$\rho_t(g) = \frac{(2\pi)^{-n/2}}{Z_t} \exp(-\|g\|^2/2 - V(t X(g)))$. -/
def tiltedDensity (b α r : ℝ) {n d : ℕ} (A : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ i, (A i).IsHermitian) (t : ℝ) (g : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (2 * Real.pi) ^ (-(n : ℝ) / 2) / partitionZ b α r A hA t *
    Real.exp (-‖g‖ ^ 2 / 2 - barrierPotential b α (t • rescaledMatrix r A g))

/-- Definitional equation for `Papers.«arxiv-2609.16100».tiltedDensity`. -/
theorem tiltedDensity_def (b α r : ℝ) {n d : ℕ} (A : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ i, (A i).IsHermitian) (t : ℝ) :
    tiltedDensity b α r A hA t = fun g ↦
      (2 * Real.pi) ^ (-(n : ℝ) / 2) / partitionZ b α r A hA t *
        Real.exp (-‖g‖ ^ 2 / 2 - barrierPotential b α (t • rescaledMatrix r A g)) := by
  rfl

/-- Evaluation of `Papers.«arxiv-2609.16100».tiltedDensity` at `g`. -/
@[simp]
theorem tiltedDensity_apply (b α r : ℝ) {n d : ℕ} (A : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ i, (A i).IsHermitian) (t : ℝ) (g : EuclideanSpace ℝ (Fin n)) :
    tiltedDensity b α r A hA t g =
      (2 * Real.pi) ^ (-(n : ℝ) / 2) / partitionZ b α r A hA t *
        Real.exp (-‖g‖ ^ 2 / 2 - barrierPotential b α (t • rescaledMatrix r A g)) := by
  rfl

/-- Strict positivity of `tiltedDensity b α r A hA t g` when `1 < α`. -/
theorem tiltedDensity_pos {b α r : ℝ} {n d : ℕ} (hα : 1 < α)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).IsHermitian) (t : ℝ)
    (g : EuclideanSpace ℝ (Fin n)) :
    0 < tiltedDensity b α r A hA t g := by
  rw [tiltedDensity_apply]
  have hZ : 0 < partitionZ b α r A hA t := partitionZ_pos hα A hA t
  positivity

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `g ↦ barrierPotential b α (t • rescaledMatrix r A g)` on
`barrierDomain r A t`. -/
theorem contDiffOn_barrierPotential_rescaled (b α r : ℝ) {n d : ℕ}
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).IsHermitian) (t : ℝ) :
    ContDiffOn ℝ ⊤ (fun g : EuclideanSpace ℝ (Fin n) ↦
      barrierPotential b α (t • rescaledMatrix r A g)) (barrierDomain r A t) := by
  let L := rescaledLinearCLM r A t
  have hsq : ContDiff ℝ ⊤ (fun g : EuclideanSpace ℝ (Fin n) ↦ L g * L g) :=
    contDiff_top_matrix_of_entries fun i j ↦ by
      have heq : (fun g : EuclideanSpace ℝ (Fin n) ↦ (L g * L g) i j) =
          fun g ↦ ∑ k : Fin d, entryProjCLM i k (L g) * entryProjCLM k j (L g) := by
        ext g
        simp [Matrix.mul_apply]
      rw [heq]
      fun_prop
  have htr : ContDiff ℝ ⊤ (fun g : EuclideanSpace ℝ (Fin n) ↦ (L g * L g).trace) := by
    have htr_eq : (fun g : EuclideanSpace ℝ (Fin n) ↦ (L g * L g).trace) =
        fun g ↦ ∑ i : Fin d, entryProjCLM i i (L g * L g) := by
      ext g
      simp [Matrix.trace]
    rw [htr_eq]
    exact ContDiff.sum fun i _ ↦ (entryProjCLM i i).contDiff.comp hsq
  have hdet : ContDiff ℝ ⊤ (fun g : EuclideanSpace ℝ (Fin n) ↦ (1 - L g * L g).det) :=
    (contDiff_top_det_l2Op d).comp (contDiff_const.sub hsq)
  have hdet_ne : ∀ g ∈ barrierDomain r A t, (1 - L g * L g).det ≠ 0 := by
    intro g hg
    have hHerm : (L g).IsHermitian := by
      change (t • rescaledMatrix r A g).IsHermitian
      have h := isHermitian_rescaledMatrix (r := r) hA g
      simp only [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, h.eq]
    exact (posDef_one_sub_of_norm_lt_one hHerm hg).2.2.2.ne'
  have hpot_eq : (fun g : EuclideanSpace ℝ (Fin n) ↦
      barrierPotential b α (t • rescaledMatrix r A g)) =
      fun g ↦ (b - α) * (L g * L g).trace - α * Real.log (1 - L g * L g).det := by
    ext g
    rw [barrierPotential_def]
    rfl
  rw [hpot_eq]
  exact (contDiffOn_const.mul htr.contDiffOn).sub
    (contDiffOn_const.mul (hdet.contDiffOn.log hdet_ne))

/-- Smoothness (`ContDiffOn ℝ ⊤`) of `tiltedDensity b α r A hA t` on `barrierDomain r A t`. -/
theorem contDiffOn_tiltedDensity (b α r : ℝ) {n d : ℕ}
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).IsHermitian) (t : ℝ) :
    ContDiffOn ℝ ⊤ (tiltedDensity b α r A hA t) (barrierDomain r A t) := by
  have hnorm_sq : ContDiff ℝ ⊤ (fun g : EuclideanSpace ℝ (Fin n) ↦ ‖g‖ ^ 2) := by
    have heq : (fun g : EuclideanSpace ℝ (Fin n) ↦ ‖g‖ ^ 2) =
        fun g ↦ ∑ i : Fin n, (EuclideanSpace.proj i g) ^ 2 := by
      ext g
      exact EuclideanSpace.real_norm_sq_eq g
    rw [heq]
    fun_prop
  have hexp_arg : ContDiffOn ℝ ⊤ (fun g : EuclideanSpace ℝ (Fin n) ↦
      -‖g‖ ^ 2 / 2 - barrierPotential b α (t • rescaledMatrix r A g)) (barrierDomain r A t) :=
    ((hnorm_sq.neg.div_const 2).contDiffOn).sub (contDiffOn_barrierPotential_rescaled b α r A hA t)
  rw [tiltedDensity_def]
  exact contDiffOn_const.mul hexp_arg.exp

private lemma measurable_tiltedDensity (b α r : ℝ) {n d : ℕ}
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).IsHermitian) (t : ℝ) :
    Measurable (tiltedDensity b α r A hA t) := by
  let L := rescaledLinearCLM r A t
  have hsq : Continuous (fun g : EuclideanSpace ℝ (Fin n) ↦ L g * L g) :=
    L.continuous.mul L.continuous
  have htr : Continuous (fun g : EuclideanSpace ℝ (Fin n) ↦ (L g * L g).trace) :=
    hsq.matrix_trace
  have hdet : Continuous (fun g : EuclideanSpace ℝ (Fin n) ↦ (1 - L g * L g).det) :=
    (contDiff_top_det_l2Op d).continuous.comp (continuous_const.sub hsq)
  have hpot : Measurable (fun g : EuclideanSpace ℝ (Fin n) ↦
      barrierPotential b α (t • rescaledMatrix r A g)) := by
    have heq : (fun g : EuclideanSpace ℝ (Fin n) ↦
        barrierPotential b α (t • rescaledMatrix r A g)) =
        fun g ↦ (b - α) * (L g * L g).trace - α * Real.log (1 - L g * L g).det := by
      ext g
      rw [barrierPotential_def]
      rfl
    rw [heq]
    exact (measurable_const.mul htr.measurable).sub
      (measurable_const.mul (Real.measurable_log.comp hdet.measurable))
  rw [tiltedDensity_def]
  exact measurable_const.mul (Real.measurable_exp.comp
    (((continuous_norm.pow 2).neg.div_const 2).measurable.sub hpot))

private lemma tiltedMeasure_eq_volume_withDensity {b α r : ℝ} {n d : ℕ} (hα : 1 < α)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).IsHermitian) (t : ℝ) :
    tiltedMeasure b α r A hA t =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity fun g ↦
        ENNReal.ofReal ((barrierDomain r A t).indicator (tiltedDensity b α r A hA t) g) := by
  let E := EuclideanSpace ℝ (Fin n)
  let ρG : E → ℝ := fun g ↦ (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖g‖ ^ 2 / 2)
  have hρG_meas : Measurable ρG := by fun_prop
  have hρG_nonneg : ∀ g, 0 ≤ ρG g := fun g ↦ by positivity
  let w : E → ℝ := fun g ↦
    smoothBarrierWeight b α (t • rescaledSelfAdjoint r A hA g) / partitionZ b α r A hA t
  have hw_cont : Continuous w := by
    refine Continuous.div_const ?_ _
    exact (differentiable_smoothBarrierWeight d hα).continuous.comp
      ((continuous_const (y := t)).smul (rescaledSelfAdjointCLM r A hA).continuous)
  have hγ : ProbabilityTheory.stdGaussian E =
      volume.withDensity fun g ↦ ENNReal.ofReal (ρG g) := by
    simpa [E, ρG] using (TauCeti.Probability.stdGaussian_eq_withDensity (ι := Fin n))
  have hmul := (withDensity_mul (μ := (volume : Measure E))
    hρG_meas.ennreal_ofReal hw_cont.measurable.ennreal_ofReal).symm
  rw [tiltedMeasure_def, hγ]
  change ((volume : Measure E).withDensity fun g ↦ ENNReal.ofReal (ρG g)).withDensity
      (fun g ↦ ENNReal.ofReal (w g)) = _
  rw [hmul]
  congr 1
  ext g
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hρG_nonneg g)]
  congr 1
  by_cases hg : g ∈ barrierDomain r A t
  · rw [Set.indicator_of_mem hg, tiltedDensity_apply]
    have hg_lt : ‖((t • rescaledSelfAdjoint r A hA g : selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) :
        Matrix (Fin d) (Fin d) ℝ)‖ < 1 := hg
    change (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖g‖ ^ 2 / 2) *
        (smoothBarrierWeight b α (t • rescaledSelfAdjoint r A hA g) /
          partitionZ b α r A hA t) = _
    rw [smoothBarrierWeight_eq_exp_neg_barrierPotential hg_lt]
    have hcoe : ((t • rescaledSelfAdjoint r A hA g : selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) :
        Matrix (Fin d) (Fin d) ℝ) = t • rescaledMatrix r A g := rfl
    rw [hcoe]
    have hexp : Real.exp (-‖g‖ ^ 2 / 2) *
        Real.exp (-barrierPotential b α (t • rescaledMatrix r A g)) =
        Real.exp (-‖g‖ ^ 2 / 2 - barrierPotential b α (t • rescaledMatrix r A g)) := by
      rw [sub_eq_add_neg, Real.exp_add]
    calc (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖g‖ ^ 2 / 2) *
          (Real.exp (-barrierPotential b α (t • rescaledMatrix r A g)) /
            partitionZ b α r A hA t)
        = (2 * Real.pi) ^ (-(n : ℝ) / 2) / partitionZ b α r A hA t *
            (Real.exp (-‖g‖ ^ 2 / 2) *
              Real.exp (-barrierPotential b α (t • rescaledMatrix r A g))) := by ring
      _ = (2 * Real.pi) ^ (-(n : ℝ) / 2) / partitionZ b α r A hA t *
            Real.exp (-‖g‖ ^ 2 / 2 - barrierPotential b α (t • rescaledMatrix r A g)) := by
          rw [hexp]
  · rw [Set.indicator_of_notMem hg]
    have hg_ge : 1 ≤ ‖((t • rescaledSelfAdjoint r A hA g :
        selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) : Matrix (Fin d) (Fin d) ℝ)‖ :=
      not_lt.mp hg
    change (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖g‖ ^ 2 / 2) *
        (smoothBarrierWeight b α (t • rescaledSelfAdjoint r A hA g) /
          partitionZ b α r A hA t) = 0
    rw [smoothBarrierWeight_eq_zero_of_one_le_norm hg_ge, zero_div, mul_zero]

/-- Equivalence between `Integrable` under `tiltedMeasure` and `IntegrableOn` against
`tiltedDensity` over `barrierDomain r A t`. -/
theorem integrable_tiltedMeasure_iff_integrableOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {b α r : ℝ} {n d : ℕ} (hα : 1 < α)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).IsHermitian) (t : ℝ)
    (F : EuclideanSpace ℝ (Fin n) → E) :
    Integrable F (tiltedMeasure b α r A hA t) ↔
      IntegrableOn (fun g ↦ tiltedDensity b α r A hA t g • F g) (barrierDomain r A t) volume := by
  rw [tiltedMeasure_eq_volume_withDensity hα A hA t]
  set Ω := barrierDomain r A t
  have hΩ_meas : MeasurableSet Ω := (isOpen_barrierDomain r A t).measurableSet
  have hρ_meas : Measurable (fun g ↦ ENNReal.ofReal (Ω.indicator (tiltedDensity b α r A hA t) g)) :=
    ((measurable_tiltedDensity b α r A hA t).indicator hΩ_meas).ennreal_ofReal
  have hρ_nonneg : ∀ g, 0 ≤ Ω.indicator (tiltedDensity b α r A hA t) g := fun g ↦
    Set.indicator_nonneg (fun y _ ↦ (tiltedDensity_pos hα A hA t y).le) g
  rw [integrable_withDensity_iff_integrable_smul' hρ_meas
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have h_eq : (fun g ↦ (ENNReal.ofReal (Ω.indicator (tiltedDensity b α r A hA t) g)).toReal • F g) =
      Ω.indicator (fun g ↦ tiltedDensity b α r A hA t g • F g) := by
    ext g
    rw [ENNReal.toReal_ofReal (hρ_nonneg g)]
    by_cases hg : g ∈ Ω
    · simp [hg]
    · simp [hg]
  rw [h_eq, integrable_indicator_iff hΩ_meas]

/-- Integration against `tiltedMeasure` equals the Lebesgue set integral against `tiltedDensity`
over `barrierDomain r A t`. -/
theorem integral_tiltedMeasure_eq_setIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b α r : ℝ} {n d : ℕ} (hα : 1 < α)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).IsHermitian) (t : ℝ)
    (F : EuclideanSpace ℝ (Fin n) → E) :
    ∫ g, F g ∂(tiltedMeasure b α r A hA t) =
      ∫ g in barrierDomain r A t, tiltedDensity b α r A hA t g • F g := by
  rw [tiltedMeasure_eq_volume_withDensity hα A hA t]
  set Ω := barrierDomain r A t
  have hΩ_meas : MeasurableSet Ω := (isOpen_barrierDomain r A t).measurableSet
  have hρ_meas : Measurable (fun g ↦ ENNReal.ofReal (Ω.indicator (tiltedDensity b α r A hA t) g)) :=
    ((measurable_tiltedDensity b α r A hA t).indicator hΩ_meas).ennreal_ofReal
  have hρ_nonneg : ∀ g, 0 ≤ Ω.indicator (tiltedDensity b α r A hA t) g := fun g ↦
    Set.indicator_nonneg (fun y _ ↦ (tiltedDensity_pos hα A hA t y).le) g
  rw [integral_withDensity_eq_integral_toReal_smul hρ_meas
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have h_eq : (fun g ↦ (ENNReal.ofReal (Ω.indicator (tiltedDensity b α r A hA t) g)).toReal • F g) =
      Ω.indicator (fun g ↦ tiltedDensity b α r A hA t g • F g) := by
    ext g
    rw [ENNReal.toReal_ofReal (hρ_nonneg g)]
    by_cases hg : g ∈ Ω
    · simp [hg]
    · simp [hg]
  rw [h_eq, integral_indicator hΩ_meas]

/-- Unit total mass `∫ g in barrierDomain r A t, tiltedDensity b α r A hA t g = 1`. -/
theorem setIntegral_tiltedDensity_eq_one {b α r : ℝ} {n d : ℕ}
    (hb : 0 ≤ b) (hbα : b ≤ α) (hα : 1 < α)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).IsHermitian) (t : ℝ) :
    (∫ g in barrierDomain r A t, tiltedDensity b α r A hA t g) = 1 := by
  have hprob : IsProbabilityMeasure (tiltedMeasure b α r A hA t) :=
    isProbabilityMeasure_tiltedMeasure hb hbα hα A hA t
  have h1 : (∫ _g : EuclideanSpace ℝ (Fin n), (1 : ℝ) ∂(tiltedMeasure b α r A hA t)) = 1 := by
    simp
  rw [integral_tiltedMeasure_eq_setIntegral hα A hA t] at h1
  simpa using h1

/-- Lebesgue integrability of `g ↦ tiltedDensity b α r A hA t g • barrierResolvent r A t g` on
`barrierDomain r A t` for `0 ≤ b ≤ α` and `1 < α`. -/
theorem integrableOn_tiltedDensity_smul_barrierResolvent {b α r : ℝ} {n d : ℕ}
    (hb : 0 ≤ b) (hbα : b ≤ α) (hα : 1 < α)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).IsHermitian) (t : ℝ) :
    IntegrableOn (fun g ↦ tiltedDensity b α r A hA t g • barrierResolvent r A t g)
      (barrierDomain r A t) volume := by
  rw [← integrable_tiltedMeasure_iff_integrableOn hα A hA t]
  let Z := partitionZ b α r A hA t
  have hZ_pos : 0 < Z := partitionZ_pos hα A hA t
  let wt : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun g ↦ smoothBarrierWeight b α (t • rescaledSelfAdjoint r A hA g)
  have hwt_cont : Continuous wt :=
    (differentiable_smoothBarrierWeight d hα).continuous.comp
      ((continuous_const (y := t)).smul (rescaledSelfAdjointCLM r A hA).continuous)
  have hwt_nonneg : ∀ g, 0 ≤ wt g := fun g ↦ smoothBarrierWeight_nonneg b α _
  have hR_meas : Measurable (barrierResolvent r A t) := by
    have hadj : Continuous
        (Matrix.adjugate : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) :=
      (contDiff_top_adjugate_l2Op d).continuous
    have hdet : Continuous (Matrix.det : Matrix (Fin d) (Fin d) ℝ → ℝ) :=
      (contDiff_top_det_l2Op d).continuous
    have hinv_meas :
        Measurable (Inv.inv : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) := by
      have heq : (Inv.inv : Matrix (Fin d) (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) =
          fun M ↦ (M.det)⁻¹ • M.adjugate := by
        ext M i j
        rw [Matrix.inv_def, Ring.inverse_eq_inv']
      rw [heq]
      exact hdet.measurable.inv.smul hadj.measurable
    rw [barrierResolvent_def]
    exact hinv_meas.comp (continuous_const.sub (rescaledLinearCLM r A t).continuous).measurable
  rw [tiltedMeasure_def]
  change Integrable (barrierResolvent r A t)
    ((ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).withDensity fun g ↦
      ENNReal.ofReal (wt g / Z))
  have hwt_meas : Measurable (fun g ↦ ENNReal.ofReal (wt g / Z)) :=
    (hwt_cont.div_const Z).measurable.ennreal_ofReal
  rw [integrable_withDensity_iff_integrable_smul' hwt_meas
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  let C_res : ℝ := Real.exp (α - b) * (2 ^ (α - 1) * 2 ^ α)
  refine Integrable.of_bound
    ((hwt_meas.ennreal_toReal.smul hR_meas).aestronglyMeasurable)
    (C_res / Z) (Filter.Eventually.of_forall fun g ↦ ?_)
  rw [ENNReal.toReal_ofReal (div_nonneg (hwt_nonneg g) hZ_pos.le)]
  have hsmul : (wt g / Z) • barrierResolvent r A t g =
      (1 / Z) • (wt g • (1 - ((t • rescaledSelfAdjoint r A hA g :
        selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) : Matrix (Fin d) (Fin d) ℝ))⁻¹) := by
    rw [barrierResolvent_apply, div_eq_mul_inv, mul_comm (wt g) Z⁻¹, ← smul_smul, ← one_div]
    rfl
  rw [hsmul, norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_one hZ_pos.le)]
  calc (1 / Z) * ‖wt g • (1 - ((t • rescaledSelfAdjoint r A hA g :
          selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) : Matrix (Fin d) (Fin d) ℝ))⁻¹‖
      ≤ (1 / Z) * C_res := mul_le_mul_of_nonneg_left
          (norm_smoothBarrierWeight_smul_inv_one_sub_le hb hbα hα
            (t • rescaledSelfAdjoint r A hA g)) (div_nonneg zero_le_one hZ_pos.le)
    _ = C_res / Z := by ring

/-- The expected resolvent matrix $S_t = \mathbb{E}_{\mu_t}[(I - t X)^{-1}]$. -/
def resolventExpectation (b α r : ℝ) {n d : ℕ} (A : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ i, (A i).IsHermitian) (t : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ∫ g, barrierResolvent r A t g ∂(tiltedMeasure b α r A hA t)

/-- Definitional equation for `Papers.«arxiv-2609.16100».resolventExpectation`. -/
theorem resolventExpectation_def (b α r : ℝ) {n d : ℕ} (A : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ i, (A i).IsHermitian) (t : ℝ) :
    resolventExpectation b α r A hA t =
      ∫ g, barrierResolvent r A t g ∂(tiltedMeasure b α r A hA t) := by
  rfl

/-- Expression of `resolventExpectation` as a Lebesgue set integral on `barrierDomain r A t`. -/
theorem resolventExpectation_eq_setIntegral {b α r : ℝ} {n d : ℕ} (hα : 1 < α)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).IsHermitian) (t : ℝ) :
    resolventExpectation b α r A hA t =
      ∫ g in barrierDomain r A t, tiltedDensity b α r A hA t g • barrierResolvent r A t g := by
  rw [resolventExpectation_def]
  exact integral_tiltedMeasure_eq_setIntegral hα A hA t (barrierResolvent r A t)

/-- At `t = 0`, the expected resolvent equals the identity matrix `1`. -/
@[simp]
theorem resolventExpectation_zero {b α r : ℝ} {n d : ℕ}
    (hb : 0 ≤ b) (hbα : b ≤ α) (hα : 1 < α)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).IsHermitian) :
    resolventExpectation b α r A hA 0 = 1 := by
  have hprob : IsProbabilityMeasure (tiltedMeasure b α r A hA 0) :=
    isProbabilityMeasure_tiltedMeasure hb hbα hα A hA 0
  rw [resolventExpectation_def]
  have hconst : barrierResolvent r A 0 = fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ) := by
    ext g i j
    simp [barrierResolvent_apply]
  rw [hconst]
  simp

end Papers.arxiv_2609_16100
