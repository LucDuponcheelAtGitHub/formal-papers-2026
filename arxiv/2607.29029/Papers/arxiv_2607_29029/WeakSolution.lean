module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard De la cruz, Rakib Mondal, Wladimir
   Neves, "Wave interactions and stability of Riemann solutions for a nonautonomous
   Chromatography-type system of Langmuir isotherm", arXiv:2607.29029v1,
   https://arxiv.org/abs/2607.29029v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.TestFunction
public import Papers.arxiv_2607_29029.Preliminaries
public import Papers.arxiv_2607_29029.RadonSpaces

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Distributional and Cauchy Weak Formulations of the Nonautonomous Langmuir System

Defines spacetime partial derivatives (`partialX`, `partialT`), the distributional weak solution
predicate `IsDistributionalWeakSolution` on the open upper half-plane against bundled
`TestFunction upperHalfPlane ℝ ⊤`, and the global Cauchy weak solution predicate
`IsCauchyWeakSolution` pairing initial data at `t = 0` against smooth compactly supported test
functions on `ℝ × ℝ`, together with Radon Borel-integral evaluation and slice-integrability lemmas
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2607_29029.partialX`, `Papers.arxiv_2607_29029.partialT`,
  `Papers.arxiv_2607_29029.hasDerivAt_comp_curve`: spacetime partial derivatives, smoothness,
  compact-support enclosure, and curve chain rule on `ℝ × ℝ`.
* `Papers.arxiv_2607_29029.IsDistributionalWeakSolution`,
  `Papers.arxiv_2607_29029.IsCauchyWeakSolution`,
  `Papers.arxiv_2607_29029.isCauchyWeakSolution_of_cauchyIdentities`: distributional and Cauchy
  weak formulations for `(v, μw)` and bridge from the two Cauchy identities.
* `Papers.arxiv_2607_29029.borelIntegral_testOp_eq`,
  `Papers.arxiv_2607_29029.integrableOn_Ioi_slice_bulkTest`: Radon Borel-integral decomposition
  into bulk Lebesgue + singular curve integrals and `Ioi 0` slice integrability.

## Source correspondence

* Eq. (1) — nonautonomous Langmuir chromatography system.
* Eqs. (30a)–(30b) — distributional and Cauchy weak
  formulations for `(v, w)` with signed Radon measure `w`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_29029

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff Topology ENNReal

/-! ### 1. Spacetime Partial Derivatives and Distributional Weak Formulation -/

/-- Spatial partial derivative `∂_x ψ(x, t)` of `ψ : ℝ × ℝ → ℝ`. -/
@[expose] def partialX (ψ : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ := deriv (fun y ↦ ψ (y, t)) x

/-- Temporal partial derivative `∂_t ψ(x, t)` of `ψ : ℝ × ℝ → ℝ`. -/
@[expose] def partialT (ψ : ℝ × ℝ → ℝ) (x t : ℝ) : ℝ := deriv (fun s ↦ ψ (x, s)) t

theorem partialX_def (ψ : ℝ × ℝ → ℝ) (x t : ℝ) :
    partialX ψ x t = deriv (fun y ↦ ψ (y, t)) x := rfl

theorem partialT_def (ψ : ℝ × ℝ → ℝ) (x t : ℝ) :
    partialT ψ x t = deriv (fun s ↦ ψ (x, s)) t := rfl

theorem hasDerivAt_partialX {ψ : ℝ × ℝ → ℝ} {x t : ℝ} (hψ : DifferentiableAt ℝ ψ (x, t)) :
    HasDerivAt (fun y ↦ ψ (y, t)) (partialX ψ x t) x := by
  have hd : HasDerivAt (fun y ↦ ψ (y, t)) (fderiv ℝ ψ (x, t) (1, 0)) x :=
    hψ.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))
  rwa [partialX_def, hd.deriv]

theorem hasDerivAt_partialT {ψ : ℝ × ℝ → ℝ} {x t : ℝ} (hψ : DifferentiableAt ℝ ψ (x, t)) :
    HasDerivAt (fun s ↦ ψ (x, s)) (partialT ψ x t) t := by
  have hd : HasDerivAt (fun s ↦ ψ (x, s)) (fderiv ℝ ψ (x, t) (0, 1)) t :=
    hψ.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  rwa [partialT_def, hd.deriv]

theorem partialX_eq_fderiv {ψ : ℝ × ℝ → ℝ} {x t : ℝ} (hψ : DifferentiableAt ℝ ψ (x, t)) :
    partialX ψ x t = fderiv ℝ ψ (x, t) (1, 0) :=
  ((hψ.hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))).unique (hasDerivAt_partialX hψ)).symm

theorem partialT_eq_fderiv {ψ : ℝ × ℝ → ℝ} {x t : ℝ} (hψ : DifferentiableAt ℝ ψ (x, t)) :
    partialT ψ x t = fderiv ℝ ψ (x, t) (0, 1) :=
  ((hψ.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))).unique (hasDerivAt_partialT hψ)).symm

theorem contDiff_uncurry_partialX {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (uncurry (partialX ψ)) := by
  have heq : uncurry (partialX ψ) =
      fun p : ℝ × ℝ ↦ (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)) (fderiv ℝ ψ p) := by
    ext ⟨x, t⟩; exact partialX_eq_fderiv (hψ.differentiable (by simp) (x, t))
  rw [heq]; exact (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).contDiff.comp
    (hψ.fderiv_right (m := ∞) (by simp))

theorem contDiff_uncurry_partialT {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (uncurry (partialT ψ)) := by
  have heq : uncurry (partialT ψ) =
      fun p : ℝ × ℝ ↦ (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)) (fderiv ℝ ψ p) := by
    ext ⟨x, t⟩; exact partialT_eq_fderiv (hψ.differentiable (by simp) (x, t))
  rw [heq]; exact (ContinuousLinearMap.apply ℝ ℝ ((0, 1) : ℝ × ℝ)).contDiff.comp
    (hψ.fderiv_right (m := ∞) (by simp))

theorem continuous_uncurry_partialX {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    Continuous (uncurry (partialX ψ)) := (contDiff_uncurry_partialX hψ).continuous

theorem continuous_uncurry_partialT {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    Continuous (uncurry (partialT ψ)) := (contDiff_uncurry_partialT hψ).continuous

theorem measurable_uncurry_partialX {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    Measurable (uncurry (partialX ψ)) := (continuous_uncurry_partialX hψ).measurable

theorem measurable_uncurry_partialT {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    Measurable (uncurry (partialT ψ)) := (continuous_uncurry_partialT hψ).measurable

theorem tsupport_uncurry_partialX_subset (ψ : ℝ × ℝ → ℝ) :
    tsupport (uncurry (partialX ψ)) ⊆ tsupport ψ := by
  refine closure_minimal (fun p hp ↦ ?_) (isClosed_tsupport ψ); by_contra hnot
  have hev : (fun y ↦ ψ (y, p.2)) =ᶠ[𝓝 p.1] fun _ ↦ (0 : ℝ) := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds
      ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot)] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  exact hp (by change deriv (fun y ↦ ψ (y, p.2)) p.1 = 0; rw [hev.deriv_eq, deriv_const])

theorem tsupport_uncurry_partialT_subset (ψ : ℝ × ℝ → ℝ) :
    tsupport (uncurry (partialT ψ)) ⊆ tsupport ψ := by
  refine closure_minimal (fun p hp ↦ ?_) (isClosed_tsupport ψ); by_contra hnot
  have hev : (fun s ↦ ψ (p.1, s)) =ᶠ[𝓝 p.2] fun _ ↦ (0 : ℝ) := by
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).preimage_mem_nhds
      ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot)] with s hs
    exact image_eq_zero_of_notMem_tsupport hs
  exact hp (by change deriv (fun s ↦ ψ (p.1, s)) p.2 = 0; rw [hev.deriv_eq, deriv_const])

theorem hasCompactSupport_uncurry_partialX {ψ : ℝ × ℝ → ℝ} (hsupp : HasCompactSupport ψ) :
    HasCompactSupport (uncurry (partialX ψ)) :=
  hsupp.of_isClosed_subset (isClosed_tsupport _) (tsupport_uncurry_partialX_subset ψ)

theorem hasCompactSupport_uncurry_partialT {ψ : ℝ × ℝ → ℝ} (hsupp : HasCompactSupport ψ) :
    HasCompactSupport (uncurry (partialT ψ)) :=
  hsupp.of_isClosed_subset (isClosed_tsupport _) (tsupport_uncurry_partialT_subset ψ)

/-- Uniform global bound on `|ψ (x, t)|`, `|partialX ψ x t|`, and `|partialT ψ x t|`. -/
theorem exists_bound_psi_and_partials {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hsupp : HasCompactSupport ψ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x t : ℝ,
      |ψ (x, t)| ≤ B ∧ |partialX ψ x t| ≤ B ∧ |partialT ψ x t| ≤ B := by
  obtain ⟨C₀, hC₀⟩ := hψ.continuous.bounded_above_of_compact_support hsupp
  obtain ⟨C₁, hC₁⟩ := (continuous_uncurry_partialX hψ).bounded_above_of_compact_support
    (hasCompactSupport_uncurry_partialX hsupp)
  obtain ⟨C₂, hC₂⟩ := (continuous_uncurry_partialT hψ).bounded_above_of_compact_support
    (hasCompactSupport_uncurry_partialT hsupp)
  refine ⟨max 0 (max C₀ (max C₁ C₂)), le_max_left _ _, fun x t ↦ ⟨?_, ?_, ?_⟩⟩
  · exact (Real.norm_eq_abs _ ▸ hC₀ (x, t)).trans ((le_max_left _ _).trans (le_max_right 0 _))
  · exact (Real.norm_eq_abs _ ▸ hC₁ (x, t)).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right 0 _)))
  · exact (Real.norm_eq_abs _ ▸ hC₂ (x, t)).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right 0 _)))

/-- Rectangular enclosure `[-R, R] × [-T, T]` for `tsupport ψ`. -/
theorem exists_box_of_hasCompactSupport_fst_snd {ψ : ℝ × ℝ → ℝ}
    (hsupp : HasCompactSupport ψ) :
    ∃ R T : ℝ, 0 < R ∧ 0 < T ∧ ∀ x t : ℝ, (x ∉ Icc (-R) R ∨ t ∉ Icc (-T) T) →
      (x, t) ∉ tsupport ψ := by
  have hK : IsCompact (tsupport ψ) := hsupp
  obtain ⟨a₁, ha₁⟩ := (hK.image continuous_fst).bddBelow
  obtain ⟨b₁, hb₁⟩ := (hK.image continuous_fst).bddAbove
  obtain ⟨a₂, ha₂⟩ := (hK.image continuous_snd).bddBelow
  obtain ⟨b₂, hb₂⟩ := (hK.image continuous_snd).bddAbove
  let R := max 1 (max (-a₁) b₁); let T := max 1 (max (-a₂) b₂)
  refine ⟨R, T, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun x t h_out hmem ↦ ?_⟩
  have hxIcc : x ∈ Icc (-R) R :=
    ⟨by linarith [ha₁ ⟨(x, t), hmem, rfl⟩,
        (le_max_left (-a₁) b₁).trans (le_max_right 1 (max (-a₁) b₁))],
      (hb₁ ⟨(x, t), hmem, rfl⟩).trans ((le_max_right (-a₁) b₁).trans (le_max_right 1 _))⟩
  have htIcc : t ∈ Icc (-T) T :=
    ⟨by linarith [ha₂ ⟨(x, t), hmem, rfl⟩,
        (le_max_left (-a₂) b₂).trans (le_max_right 1 (max (-a₂) b₂))],
      (hb₂ ⟨(x, t), hmem, rfl⟩).trans ((le_max_right (-a₂) b₂).trans (le_max_right 1 _))⟩
  exact h_out.elim (fun h ↦ h hxIcc) (fun h ↦ h htIcc)

/-- Compact box enclosure for `ψ` and its spacetime partial derivatives. -/
theorem exists_box_of_hasCompactSupport_prod {ψ : ℝ × ℝ → ℝ} (hsupp : HasCompactSupport ψ) :
    ∃ R T : ℝ, 0 < R ∧ 0 < T ∧ ∀ x t : ℝ, (x ∉ Icc (-R) R ∨ t ∉ Icc (-T) T) →
      ψ (x, t) = 0 ∧ partialX ψ x t = 0 ∧ partialT ψ x t = 0 := by
  obtain ⟨R, T, hR, hT, hnot⟩ := exists_box_of_hasCompactSupport_fst_snd hsupp
  refine ⟨R, T, hR, hT, fun x t h_out ↦ ?_⟩
  have hnt := hnot x t h_out
  exact ⟨image_eq_zero_of_notMem_tsupport hnt,
    image_eq_zero_of_notMem_tsupport (f := uncurry (partialX ψ))
      (fun h ↦ hnt (tsupport_uncurry_partialX_subset ψ h)),
    image_eq_zero_of_notMem_tsupport (f := uncurry (partialT ψ))
      (fun h ↦ hnt (tsupport_uncurry_partialT_subset ψ h))⟩

/-- Chain rule along a spacetime curve `t ↦ (γ t, t)`. -/
theorem hasDerivAt_comp_curve {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {γ : ℝ → ℝ} {t γ' : ℝ}
    (hγ : HasDerivAt γ γ' t) :
    HasDerivAt (fun s ↦ ψ (γ s, s)) (partialT ψ (γ t) t + γ' * partialX ψ (γ t) t) t := by
  have hdiff : DifferentiableAt ℝ ψ (γ t, t) := hψ.differentiable (by simp) (γ t, t)
  have hd := hdiff.hasFDerivAt.comp_hasDerivAt (f := fun s ↦ (γ s, s)) t
    (hγ.prodMk (hasDerivAt_id t))
  have hvec : ((γ', 1) : ℝ × ℝ) = (0, 1) + γ' • (1, 0) := by ext <;> simp
  refine hd.congr_deriv ?_
  rw [hvec, map_add, map_smul, smul_eq_mul, ← partialT_eq_fderiv hdiff,
    ← partialX_eq_fderiv hdiff]

/-- Distributional weak solution `(v, μw)` on the open upper half-plane against bundled test
functions `TestFunction upperHalfPlane ℝ ⊤`. -/
@[expose] def IsDistributionalWeakSolution (σ : ℝ → ℝ) (v : ℝ → ℝ → ℝ)
    (μw : LocallyFiniteRadonMeasure ClosedUpperHalfPlane) : Prop :=
  IsLocallyBoundedOnHalfPlane v ∧ (∀ x t : ℝ, 0 ≤ t → 0 ≤ v x t) ∧
    ∀ φ : TestFunction upperHalfPlane ℝ ⊤,
      (∫ t in Set.Ioi (0 : ℝ), ∫ x : ℝ, (v x t * partialT φ x t +
          langmuirFluxV (dampingFactor σ t) (v x t) * partialX φ x t) =
        ∫ t in Set.Ioi (0 : ℝ), ∫ x : ℝ, σ t * v x t * φ (x, t)) ∧
      (μw.borelIntegral (fun p ↦ partialT φ p.1.1 p.1.2 +
          (1 / (dampingFactor σ p.1.2 + v p.1.1 p.1.2)) * partialX φ p.1.1 p.1.2) =
        μw.borelIntegral (fun p ↦ σ p.1.2 * φ p.1))

theorem IsDistributionalWeakSolution_def (σ : ℝ → ℝ) (v : ℝ → ℝ → ℝ)
    (μw : LocallyFiniteRadonMeasure ClosedUpperHalfPlane) :
    IsDistributionalWeakSolution σ v μw =
      (IsLocallyBoundedOnHalfPlane v ∧ (∀ x t : ℝ, 0 ≤ t → 0 ≤ v x t) ∧
        ∀ φ : TestFunction upperHalfPlane ℝ ⊤,
          (∫ t in Set.Ioi (0 : ℝ), ∫ x : ℝ, (v x t * partialT φ x t +
              langmuirFluxV (dampingFactor σ t) (v x t) * partialX φ x t) =
            ∫ t in Set.Ioi (0 : ℝ), ∫ x : ℝ, σ t * v x t * φ (x, t)) ∧
          (μw.borelIntegral (fun p ↦ partialT φ p.1.1 p.1.2 +
              (1 / (dampingFactor σ p.1.2 + v p.1.1 p.1.2)) * partialX φ p.1.1 p.1.2) =
            μw.borelIntegral (fun p ↦ σ p.1.2 * φ p.1))) := rfl

theorem isDistributionalWeakSolution_iff {σ : ℝ → ℝ} {v : ℝ → ℝ → ℝ}
    {μw : LocallyFiniteRadonMeasure ClosedUpperHalfPlane} :
    IsDistributionalWeakSolution σ v μw ↔
      IsLocallyBoundedOnHalfPlane v ∧ (∀ x t : ℝ, 0 ≤ t → 0 ≤ v x t) ∧
        ∀ φ : TestFunction upperHalfPlane ℝ ⊤,
          (∫ t in Set.Ioi (0 : ℝ), ∫ x : ℝ, (v x t * partialT φ x t +
              langmuirFluxV (dampingFactor σ t) (v x t) * partialX φ x t) =
            ∫ t in Set.Ioi (0 : ℝ), ∫ x : ℝ, σ t * v x t * φ (x, t)) ∧
          (μw.borelIntegral (fun p ↦ partialT φ p.1.1 p.1.2 +
              (1 / (dampingFactor σ p.1.2 + v p.1.1 p.1.2)) * partialX φ p.1.1 p.1.2) =
            μw.borelIntegral (fun p ↦ σ p.1.2 * φ p.1)) := Iff.rfl

/-- Global weak solution `(v, μw)` of the Cauchy initial-value problem with data `(v₀, w₀)`
at `t = 0`, pairing against smooth compactly supported `ψ : ℝ × ℝ → ℝ`. -/
@[expose] def IsCauchyWeakSolution (σ : ℝ → ℝ) (v₀ w₀ : ℝ → ℝ) (v : ℝ → ℝ → ℝ)
    (μw : LocallyFiniteRadonMeasure ClosedUpperHalfPlane) : Prop :=
  IsDistributionalWeakSolution σ v μw ∧
    ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ((∫ t in Set.Ioi (0 : ℝ), ∫ x : ℝ, (v x t * partialT ψ x t +
          langmuirFluxV (dampingFactor σ t) (v x t) * partialX ψ x t -
          σ t * v x t * ψ (x, t))) + ∫ x : ℝ, v₀ x * ψ (x, 0) = 0) ∧
      ((μw.borelIntegral (fun p ↦ partialT ψ p.1.1 p.1.2 +
          (1 / (dampingFactor σ p.1.2 + v p.1.1 p.1.2)) * partialX ψ p.1.1 p.1.2 -
          σ p.1.2 * ψ p.1)) + ∫ x : ℝ, w₀ x * ψ (x, 0) = 0)

theorem IsCauchyWeakSolution_def (σ : ℝ → ℝ) (v₀ w₀ : ℝ → ℝ) (v : ℝ → ℝ → ℝ)
    (μw : LocallyFiniteRadonMeasure ClosedUpperHalfPlane) :
    IsCauchyWeakSolution σ v₀ w₀ v μw =
      (IsDistributionalWeakSolution σ v μw ∧
        ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
          ((∫ t in Set.Ioi (0 : ℝ), ∫ x : ℝ, (v x t * partialT ψ x t +
              langmuirFluxV (dampingFactor σ t) (v x t) * partialX ψ x t -
              σ t * v x t * ψ (x, t))) + ∫ x : ℝ, v₀ x * ψ (x, 0) = 0) ∧
          ((μw.borelIntegral (fun p ↦ partialT ψ p.1.1 p.1.2 +
              (1 / (dampingFactor σ p.1.2 + v p.1.1 p.1.2)) * partialX ψ p.1.1 p.1.2 -
              σ p.1.2 * ψ p.1)) + ∫ x : ℝ, w₀ x * ψ (x, 0) = 0)) := rfl

theorem isCauchyWeakSolution_iff {σ : ℝ → ℝ} {v₀ w₀ : ℝ → ℝ} {v : ℝ → ℝ → ℝ}
    {μw : LocallyFiniteRadonMeasure ClosedUpperHalfPlane} :
    IsCauchyWeakSolution σ v₀ w₀ v μw ↔
      IsDistributionalWeakSolution σ v μw ∧
        ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
          ((∫ t in Set.Ioi (0 : ℝ), ∫ x : ℝ, (v x t * partialT ψ x t +
              langmuirFluxV (dampingFactor σ t) (v x t) * partialX ψ x t -
              σ t * v x t * ψ (x, t))) + ∫ x : ℝ, v₀ x * ψ (x, 0) = 0) ∧
          ((μw.borelIntegral (fun p ↦ partialT ψ p.1.1 p.1.2 +
              (1 / (dampingFactor σ p.1.2 + v p.1.1 p.1.2)) * partialX ψ p.1.1 p.1.2 -
              σ p.1.2 * ψ p.1)) + ∫ x : ℝ, w₀ x * ψ (x, 0) = 0) := Iff.rfl

theorem IsCauchyWeakSolution.isDistributionalWeakSolution {σ : ℝ → ℝ} {v₀ w₀ : ℝ → ℝ}
    {v : ℝ → ℝ → ℝ} {μw : LocallyFiniteRadonMeasure ClosedUpperHalfPlane}
    (h : IsCauchyWeakSolution σ v₀ w₀ v μw) :
    IsDistributionalWeakSolution σ v μw := h.1

/-! #### Regularity and Radon Evaluation of Test-Function Transport Operators -/

private lemma hasCompactSupport_on_closedUpperHalfPlane_of_vanish {g : ClosedUpperHalfPlane → ℝ}
    {ψ : ℝ × ℝ → ℝ} (hsupp : HasCompactSupport ψ)
    (hvan : ∀ p : ClosedUpperHalfPlane, p.1 ∉ tsupport ψ → g p = 0) :
    HasCompactSupport g := by
  have hK : IsCompact (Subtype.val ⁻¹' (tsupport ψ) : Set ClosedUpperHalfPlane) :=
    isClosed_closedUpperHalfPlaneSet.isClosedEmbedding_subtypeVal.isCompact_preimage hsupp
  refine hK.of_isClosed_subset (isClosed_tsupport g) (closure_minimal ?_ hK.isClosed)
  intro p hp; by_contra hnot; exact hp (hvan p hnot)

private lemma transportTestLhs_regularity {σ : ℝ → ℝ} (hσ : Continuous σ) {v : ℝ → ℝ → ℝ}
    (hv : IsLocallyBoundedOnHalfPlane v) (hv_nn : ∀ x t : ℝ, 0 ≤ t → 0 ≤ v x t)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ) :
    Measurable (fun p : ClosedUpperHalfPlane ↦ partialT ψ p.1.1 p.1.2 +
        (1 / (dampingFactor σ p.1.2 + v p.1.1 p.1.2)) * partialX ψ p.1.1 p.1.2) ∧
      HasCompactSupport (fun p : ClosedUpperHalfPlane ↦ partialT ψ p.1.1 p.1.2 +
        (1 / (dampingFactor σ p.1.2 + v p.1.1 p.1.2)) * partialX ψ p.1.1 p.1.2) ∧
      ∃ M : ℝ, ∀ p : ClosedUpperHalfPlane, |partialT ψ p.1.1 p.1.2 +
        (1 / (dampingFactor σ p.1.2 + v p.1.1 p.1.2)) * partialX ψ p.1.1 p.1.2| ≤ M := by
  have hm_pt : Measurable (fun p : ClosedUpperHalfPlane ↦ partialT ψ p.1.1 p.1.2) :=
    (measurable_uncurry_partialT hψ).comp measurable_subtype_coe
  have hm_px : Measurable (fun p : ClosedUpperHalfPlane ↦ partialX ψ p.1.1 p.1.2) :=
    (measurable_uncurry_partialX hψ).comp measurable_subtype_coe
  have hm_h : Measurable (fun p : ClosedUpperHalfPlane ↦ dampingFactor σ p.1.2) :=
    (continuous_dampingFactor hσ).measurable.comp (measurable_snd.comp measurable_subtype_coe)
  have hm_v : Measurable (fun p : ClosedUpperHalfPlane ↦ v p.1.1 p.1.2) :=
    hv.1.comp measurable_subtype_coe
  refine ⟨hm_pt.add ((measurable_const.div (hm_h.add hm_v)).mul hm_px), ?_, ?_⟩
  · refine hasCompactSupport_on_closedUpperHalfPlane_of_vanish hsupp fun p hp ↦ ?_
    have hpt0 : partialT ψ p.1.1 p.1.2 = 0 := image_eq_zero_of_notMem_tsupport
      (f := uncurry (partialT ψ)) fun h ↦ hp (tsupport_uncurry_partialT_subset ψ h)
    have hpx0 : partialX ψ p.1.1 p.1.2 = 0 := image_eq_zero_of_notMem_tsupport
      (f := uncurry (partialX ψ)) fun h ↦ hp (tsupport_uncurry_partialX_subset ψ h)
    rw [hpt0, hpx0, mul_zero, add_zero]
  · obtain ⟨B, _, hB⟩ := exists_bound_psi_and_partials hψ hsupp
    obtain ⟨R, T, _, _, hbox⟩ := exists_box_of_hasCompactSupport_prod hsupp
    obtain ⟨Ch, hCh⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) T)
      ((continuous_dampingFactor hσ).inv₀ (dampingFactor_ne_zero σ)).continuousOn
    refine ⟨B + max 0 Ch * B, fun p ↦ ?_⟩
    by_cases hp_in : p.1.1 ∈ Icc (-R) R ∧ p.1.2 ∈ Icc (-T) T
    · have hdenom := add_pos_of_pos_of_nonneg (dampingFactor_pos σ p.1.2)
        (hv_nn p.1.1 p.1.2 p.2)
      have hcoef : |1 / (dampingFactor σ p.1.2 + v p.1.1 p.1.2)| ≤ max 0 Ch := by
        rw [abs_of_pos (one_div_pos.mpr hdenom)]
        have h1 := one_div_le_one_div_of_le (dampingFactor_pos σ p.1.2)
          (le_add_of_nonneg_right (hv_nn p.1.1 p.1.2 p.2))
        rw [one_div, one_div] at h1
        have h2 := (le_abs_self _).trans (Real.norm_eq_abs _ ▸ hCh p.1.2 ⟨p.2, hp_in.2.2⟩)
        rw [one_div]; exact (h1.trans h2).trans (le_max_right 0 Ch)
      refine (abs_add_le _ _).trans (add_le_add (hB p.1.1 p.1.2).2.2 ?_)
      rw [abs_mul]; exact mul_le_mul hcoef (hB p.1.1 p.1.2).2.1 (abs_nonneg _) (le_max_left 0 Ch)
    · have hor : p.1.1 ∉ Icc (-R) R ∨ p.1.2 ∉ Icc (-T) T := by
        by_contra hnot; push Not at hnot; exact hp_in hnot
      obtain ⟨_, hpx0, hpt0⟩ := hbox p.1.1 p.1.2 hor
      rw [hpt0, hpx0, mul_zero, add_zero, abs_zero]
      have : 0 ≤ max 0 Ch := le_max_left 0 Ch; positivity

private lemma sourceTestRhs_regularity {σ : ℝ → ℝ} (hσ : Continuous σ) {ψ : ℝ × ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ) :
    Measurable (fun p : ClosedUpperHalfPlane ↦ σ p.1.2 * ψ p.1) ∧
      HasCompactSupport (fun p : ClosedUpperHalfPlane ↦ σ p.1.2 * ψ p.1) ∧
      ∃ M : ℝ, ∀ p : ClosedUpperHalfPlane, |σ p.1.2 * ψ p.1| ≤ M := by
  have hcont : Continuous (fun p : ClosedUpperHalfPlane ↦ σ p.1.2 * ψ p.1) :=
    (hσ.comp (continuous_snd.comp continuous_subtype_val)).mul
      (hψ.continuous.comp continuous_subtype_val)
  have hcs := hasCompactSupport_on_closedUpperHalfPlane_of_vanish hsupp
    (g := fun p : ClosedUpperHalfPlane ↦ σ p.1.2 * ψ p.1)
    fun p hp ↦ by rw [image_eq_zero_of_notMem_tsupport hp, mul_zero]
  obtain ⟨M, hM⟩ := hcont.bounded_above_of_compact_support hcs
  exact ⟨hcont.measurable, hcs, M, fun p ↦ by simpa [Real.norm_eq_abs] using hM p⟩

/-- Measurability, compact support, and global boundedness of the second-component test
operator integrand on `ClosedUpperHalfPlane`. -/
theorem testOpIntegrand_regularity {σ : ℝ → ℝ} (hσ : Continuous σ) {v : ℝ → ℝ → ℝ}
    (hv : IsLocallyBoundedOnHalfPlane v) (hv_nn : ∀ x t : ℝ, 0 ≤ t → 0 ≤ v x t)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ) :
    Measurable (fun p : ClosedUpperHalfPlane ↦ partialT ψ p.1.1 p.1.2 +
        (1 / (dampingFactor σ p.1.2 + v p.1.1 p.1.2)) * partialX ψ p.1.1 p.1.2 -
        σ p.1.2 * ψ p.1) ∧
      HasCompactSupport (fun p : ClosedUpperHalfPlane ↦ partialT ψ p.1.1 p.1.2 +
        (1 / (dampingFactor σ p.1.2 + v p.1.1 p.1.2)) * partialX ψ p.1.1 p.1.2 -
        σ p.1.2 * ψ p.1) ∧
      ∃ M : ℝ, ∀ p : ClosedUpperHalfPlane, |partialT ψ p.1.1 p.1.2 +
        (1 / (dampingFactor σ p.1.2 + v p.1.1 p.1.2)) * partialX ψ p.1.1 p.1.2 -
        σ p.1.2 * ψ p.1| ≤ M := by
  obtain ⟨hm₁, hs₁, M₁, hM₁⟩ := transportTestLhs_regularity hσ hv hv_nn hψ hsupp
  obtain ⟨hm₂, hs₂, M₂, hM₂⟩ := sourceTestRhs_regularity hσ hψ hsupp
  exact ⟨hm₁.sub hm₂, hs₁.sub hs₂, M₁ + M₂,
    fun p ↦ (abs_sub _ _).trans (add_le_add (hM₁ p) (hM₂ p))⟩

theorem borelIntegral_add_testOp_eq {σ : ℝ → ℝ} (hσ : Continuous σ) {v : ℝ → ℝ → ℝ}
    (hv : IsLocallyBoundedOnHalfPlane v) (hv_nn : ∀ x t : ℝ, 0 ≤ t → 0 ≤ v x t)
    (μ₁ μ₂ : LocallyFiniteRadonMeasure ClosedUpperHalfPlane)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ) :
    (μ₁ + μ₂).borelIntegral (fun p ↦ partialT ψ p.1.1 p.1.2 +
        (1 / (dampingFactor σ p.1.2 + v p.1.1 p.1.2)) * partialX ψ p.1.1 p.1.2 -
        σ p.1.2 * ψ p.1) =
      μ₁.borelIntegral (fun p ↦ partialT ψ p.1.1 p.1.2 +
          (1 / (dampingFactor σ p.1.2 + v p.1.1 p.1.2)) * partialX ψ p.1.1 p.1.2 -
          σ p.1.2 * ψ p.1) +
        μ₂.borelIntegral (fun p ↦ partialT ψ p.1.1 p.1.2 +
          (1 / (dampingFactor σ p.1.2 + v p.1.1 p.1.2)) * partialX ψ p.1.1 p.1.2 -
          σ p.1.2 * ψ p.1) := by
  obtain ⟨hm, hs, hb⟩ := testOpIntegrand_regularity hσ hv hv_nn hψ hsupp
  exact LocallyFiniteRadonMeasure.borelIntegral_add μ₁ μ₂ hm hs hb

theorem borelIntegral_testOp_fun_eq {σ : ℝ → ℝ} (hσ : Continuous σ) {v wReg : ℝ → ℝ → ℝ}
    (hv : IsLocallyBoundedOnHalfPlane v) (hv_nn : ∀ x t : ℝ, 0 ≤ t → 0 ≤ v x t)
    (hw : IsLocallyBoundedOnHalfPlane wReg)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ) :
    (radonOfSpacetimeFun wReg hw).borelIntegral (fun p ↦ partialT ψ p.1.1 p.1.2 +
        (1 / (dampingFactor σ p.1.2 + v p.1.1 p.1.2)) * partialX ψ p.1.1 p.1.2 -
        σ p.1.2 * ψ p.1) =
      ∫ t in Set.Ioi (0 : ℝ), ∫ x : ℝ, (wReg x t * partialT ψ x t +
        langmuirFluxW (dampingFactor σ t) (v x t) (wReg x t) * partialX ψ x t -
        σ t * wReg x t * ψ (x, t)) := by
  obtain ⟨hm, hs, hb⟩ := testOpIntegrand_regularity hσ hv hv_nn hψ hsupp
  rw [borelIntegral_radonOfSpacetimeFun wReg hw hm hs hb]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  congr 1 with x; rw [extendClosedHalfPlane_of_nonneg _ ht.le, langmuirFluxW_def]; ring

theorem borelIntegral_radonOfSpacetimeCurve_testOp_eq {σ : ℝ → ℝ} (hσ : Continuous σ)
    {v : ℝ → ℝ → ℝ} (hv : IsLocallyBoundedOnHalfPlane v) (hv_nn : ∀ x t : ℝ, 0 ≤ t → 0 ≤ v x t)
    {I : Set ℝ} {γ α : ℝ → ℝ} (hα : IsLocallyBoundedCurveWeight I γ α)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ) :
    (radonOfSpacetimeCurve I γ α hα).borelIntegral (fun p ↦ partialT ψ p.1.1 p.1.2 +
        (1 / (dampingFactor σ p.1.2 + v p.1.1 p.1.2)) * partialX ψ p.1.1 p.1.2 -
        σ p.1.2 * ψ p.1) =
      ∫ t in I, α t * (partialT ψ (γ t) t +
        (1 / (dampingFactor σ t + v (γ t) t)) * partialX ψ (γ t) t - σ t * ψ (γ t, t)) := by
  obtain ⟨hm, hs, hb⟩ := testOpIntegrand_regularity hσ hv hv_nn hψ hsupp
  rw [borelIntegral_radonOfSpacetimeCurve I γ α hα hm hs hb]
  refine setIntegral_congr_fun hα.1 fun t htI ↦ ?_
  rw [extendClosedHalfPlane_of_nonneg _ (hα.2.1 htI)]

/-- Decomposition of the Radon Borel integral of the second-component test operator against
`radonOfSpacetimeFun wReg hw + radonOfSpacetimeCurve I γ α hα`. -/
theorem borelIntegral_testOp_eq {σ : ℝ → ℝ} (hσ : Continuous σ) {v wReg : ℝ → ℝ → ℝ}
    (hv : IsLocallyBoundedOnHalfPlane v) (hv_nn : ∀ x t : ℝ, 0 ≤ t → 0 ≤ v x t)
    (hw : IsLocallyBoundedOnHalfPlane wReg)
    {I : Set ℝ} {γ α : ℝ → ℝ} (hα : IsLocallyBoundedCurveWeight I γ α)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ) :
    (radonOfSpacetimeFun wReg hw + radonOfSpacetimeCurve I γ α hα).borelIntegral (fun p ↦
        partialT ψ p.1.1 p.1.2 +
          (1 / (dampingFactor σ p.1.2 + v p.1.1 p.1.2)) * partialX ψ p.1.1 p.1.2 -
          σ p.1.2 * ψ p.1) =
      (∫ t in Set.Ioi (0 : ℝ), ∫ x : ℝ, (wReg x t * partialT ψ x t +
          langmuirFluxW (dampingFactor σ t) (v x t) (wReg x t) * partialX ψ x t -
          σ t * wReg x t * ψ (x, t))) +
        ∫ t in I, α t * (partialT ψ (γ t) t +
          (1 / (dampingFactor σ t + v (γ t) t)) * partialX ψ (γ t) t - σ t * ψ (γ t, t)) := by
  rw [borelIntegral_add_testOp_eq hσ hv hv_nn _ _ hψ hsupp,
    borelIntegral_testOp_fun_eq hσ hv hv_nn hw hψ hsupp,
    borelIntegral_radonOfSpacetimeCurve_testOp_eq hσ hv hv_nn hα hψ hsupp]

private lemma integrable_iterated_and_slice_of_box {F : ℝ → ℝ → ℝ}
    (hF_meas : Measurable (uncurry F)) {R T : ℝ}
    (hvan : ∀ x t : ℝ, (x ∉ Icc (-R) R ∨ t ∉ Icc (-T) T) → F x t = 0)
    (hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Icc (-R) R, ∀ t ∈ Icc 0 T, |F x t| ≤ M) :
    Integrable (fun t : ℝ ↦ ∫ x : ℝ, F x t) (volume.restrict (Set.Ioi (0 : ℝ))) ∧
      ∀ {t : ℝ}, 0 ≤ t → Integrable (fun x : ℝ ↦ F x t) := by
  obtain ⟨M, _, hM⟩ := hbdd
  have h2d : Integrable (fun p : ℝ × ℝ ↦ F p.1 p.2) (volume.restrict {p : ℝ × ℝ | 0 < p.2}) := by
    let box : Set (ℝ × ℝ) := Icc (-R) R ×ˢ Icc 0 T
    have hbox_fin :
        ((volume : Measure (ℝ × ℝ)).restrict {p : ℝ × ℝ | 0 < p.2}) box < (⊤ : ℝ≥0∞) := by
      refine (Measure.restrict_apply_le _ box).trans_lt ?_
      rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod]
      exact ENNReal.mul_lt_top isCompact_Icc.measure_lt_top isCompact_Icc.measure_lt_top
    have hind : box.indicator (fun p : ℝ × ℝ ↦ F p.1 p.2) =ᶠ[
        ae (volume.restrict {p : ℝ × ℝ | 0 < p.2})] fun p : ℝ × ℝ ↦ F p.1 p.2 := by
      refine (ae_restrict_iff' (isOpen_lt continuous_const continuous_snd).measurableSet).2
        (Eventually.of_forall fun p (hp : 0 < p.2) ↦ ?_)
      by_cases hp_box : p ∈ box
      · exact indicator_of_mem hp_box _
      · rw [indicator_of_notMem hp_box]
        refine (hvan p.1 p.2 ?_).symm
        by_contra hnot; push Not at hnot; exact hp_box ⟨hnot.1, ⟨hp.le, hnot.2.2⟩⟩
    rw [integrable_congr hind.symm,
      integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)]
    refine (integrableOn_const (C := M) hbox_fin.ne).mono' hF_meas.aestronglyMeasurable.restrict ?_
    rw [ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)]
    exact Eventually.of_forall fun p hp ↦ by rw [Real.norm_eq_abs]; exact hM p.1 hp.1 p.2 hp.2
  refine ⟨?_, fun {t} ht ↦ ?_⟩
  · have hset : {p : ℝ × ℝ | 0 < p.2} = (univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ) := by ext ⟨x, t⟩; simp
    have hint_prod : IntegrableOn (fun p : ℝ × ℝ ↦ F p.1 p.2)
        ((univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)) ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
      rwa [← Measure.volume_eq_prod ℝ ℝ, ← hset]
    have hint_pr : Integrable (fun z : ℝ × ℝ ↦ F z.swap.1 z.swap.2)
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod (volume.restrict (univ : Set ℝ))) := by
      rw [Measure.prod_restrict]; exact hint_prod.swap
    rw [Measure.restrict_univ] at hint_pr; exact hint_pr.integral_prod_left
  · by_cases htT : t ≤ T
    · have hind : (Icc (-R) R).indicator (fun x ↦ F x t) = fun x ↦ F x t := by
        ext x; by_cases hx : x ∈ Icc (-R) R
        · exact indicator_of_mem hx _
        · rw [indicator_of_notMem hx, hvan x t (Or.inl hx)]
      rw [← hind, integrable_indicator_iff measurableSet_Icc]
      refine (integrableOn_const (C := M) isCompact_Icc.measure_lt_top.ne).mono'
        (hF_meas.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable.restrict ?_
      rw [ae_restrict_iff' measurableSet_Icc]
      exact Eventually.of_forall fun x hx ↦ by rw [Real.norm_eq_abs]; exact hM x hx t ⟨ht, htT⟩
    · have hzero : (fun x : ℝ ↦ F x t) = 0 := funext fun x ↦ hvan x t (Or.inr fun h ↦ htT h.2)
      rw [hzero]; exact integrable_zero _ _ _

private lemma integrable_iterated_bulk_parts {σ : ℝ → ℝ} (hσ : Continuous σ)
    {v u : ℝ → ℝ → ℝ} (hv : IsLocallyBoundedOnHalfPlane v) (hv_nn : ∀ x t : ℝ, 0 ≤ t → 0 ≤ v x t)
    (hu : IsLocallyBoundedOnHalfPlane u) {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hsupp : HasCompactSupport ψ) :
    (Integrable (fun t : ℝ ↦ ∫ x : ℝ, (u x t * partialT ψ x t +
        langmuirFluxW (dampingFactor σ t) (v x t) (u x t) * partialX ψ x t))
        (volume.restrict (Set.Ioi 0)) ∧
      ∀ {t : ℝ}, 0 ≤ t → Integrable (fun x : ℝ ↦ u x t * partialT ψ x t +
        langmuirFluxW (dampingFactor σ t) (v x t) (u x t) * partialX ψ x t)) ∧
    (Integrable (fun t : ℝ ↦ ∫ x : ℝ, σ t * u x t * ψ (x, t)) (volume.restrict (Set.Ioi 0)) ∧
      ∀ {t : ℝ}, 0 ≤ t → Integrable (fun x : ℝ ↦ σ t * u x t * ψ (x, t))) := by
  obtain ⟨R, T, hR, hT, hbox⟩ := exists_box_of_hasCompactSupport_prod hsupp
  obtain ⟨B, _, hB⟩ := exists_bound_psi_and_partials hψ hsupp
  obtain ⟨Mu, hMu0, hMu⟩ := hu.2 R T hR.le hT.le
  obtain ⟨Cσ, hCσ⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) T)
    hσ.continuousOn
  obtain ⟨Ch, hCh⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) T)
    ((continuous_dampingFactor hσ).inv₀ (dampingFactor_ne_zero σ)).continuousOn
  let F₁ : ℝ → ℝ → ℝ := fun x t ↦
    u x t * partialT ψ x t + langmuirFluxW (dampingFactor σ t) (v x t) (u x t) * partialX ψ x t
  let F₂ : ℝ → ℝ → ℝ := fun x t ↦ σ t * u x t * ψ (x, t)
  have hm_h : Measurable (fun p : ℝ × ℝ ↦ dampingFactor σ p.2) :=
    (continuous_dampingFactor hσ).measurable.comp measurable_snd
  have hm_σ : Measurable (fun p : ℝ × ℝ ↦ σ p.2) := hσ.measurable.comp measurable_snd
  have hF₁_meas : Measurable (uncurry F₁) := by
    have hflux : Measurable (fun p : ℝ × ℝ ↦
        langmuirFluxW (dampingFactor σ p.2) (v p.1 p.2) (u p.1 p.2)) := by
      have heq : (fun p : ℝ × ℝ ↦ langmuirFluxW (dampingFactor σ p.2) (v p.1 p.2) (u p.1 p.2)) =
          fun p ↦ u p.1 p.2 / (dampingFactor σ p.2 + v p.1 p.2) := by
        ext p; rw [langmuirFluxW_def]
      rw [heq]; exact hu.1.div (hm_h.add hv.1)
    exact (hu.1.mul (measurable_uncurry_partialT hψ)).add
      (hflux.mul (measurable_uncurry_partialX hψ))
  have hF₂_meas : Measurable (uncurry F₂) := (hm_σ.mul hu.1).mul hψ.continuous.measurable
  refine ⟨integrable_iterated_and_slice_of_box hF₁_meas
      (fun x t h ↦ by obtain ⟨_, hpx0, hpt0⟩ := hbox x t h; simp [hpx0, hpt0])
      ⟨Mu * B + max 0 Ch * Mu * B, by positivity, fun x hx t ht ↦ by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]; exact mul_le_mul (hMu x hx t ht) (hB x t).2.2 (abs_nonneg _) hMu0
        · rw [abs_mul]; refine mul_le_mul ?_ (hB x t).2.1 (abs_nonneg _) (by positivity)
          rw [langmuirFluxW_def, abs_div]
          have hdenom := add_pos_of_pos_of_nonneg (dampingFactor_pos σ t) (hv_nn x t ht.1)
          rw [abs_of_pos hdenom]
          have hdiv : |u x t| / (dampingFactor σ t + v x t) ≤ (dampingFactor σ t)⁻¹ * Mu :=
            (div_le_div_of_nonneg_right (hMu x hx t ht) hdenom.le).trans
              ((div_le_div_of_nonneg_left hMu0 (dampingFactor_pos σ t)
                (le_add_of_nonneg_right (hv_nn x t ht.1))).trans_eq (div_eq_inv_mul _ _))
          exact hdiv.trans (mul_le_mul_of_nonneg_right
            (((le_abs_self _).trans (Real.norm_eq_abs _ ▸ hCh t ht)).trans (le_max_right 0 Ch))
            hMu0)⟩,
    integrable_iterated_and_slice_of_box hF₂_meas
      (fun x t h ↦ by obtain ⟨hψ0, _, _⟩ := hbox x t h; simp [hψ0])
      ⟨max 0 Cσ * Mu * B, by positivity, fun x hx t ht ↦ by
        rw [abs_mul, abs_mul]
        have hσ_le := (Real.norm_eq_abs _ ▸ hCσ t ht).trans (le_max_right 0 Cσ)
        exact mul_le_mul (mul_le_mul hσ_le (hMu x hx t ht) (abs_nonneg _) (le_max_left 0 Cσ))
          (hB x t).1 (abs_nonneg _) (by positivity)⟩⟩

/-- Spatial slice integrability of the bulk weak-formulation integrand at any `t ≥ 0`. -/
theorem integrable_slice_bulkTest {σ : ℝ → ℝ} (hσ : Continuous σ)
    {v u : ℝ → ℝ → ℝ} (hv : IsLocallyBoundedOnHalfPlane v) (hv_nn : ∀ x t : ℝ, 0 ≤ t → 0 ≤ v x t)
    (hu : IsLocallyBoundedOnHalfPlane u) {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hsupp : HasCompactSupport ψ) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x : ℝ ↦ u x t * partialT ψ x t +
      langmuirFluxW (dampingFactor σ t) (v x t) (u x t) * partialX ψ x t -
      σ t * u x t * ψ (x, t)) := by
  obtain ⟨h1, h2⟩ := integrable_iterated_bulk_parts hσ hv hv_nn hu hψ hsupp
  exact (h1.2 ht).sub (h2.2 ht)

/-- Integrability on `Ioi 0` of the spatial slice of the bulk weak-formulation integrand for any
locally bounded pair `(v, u)` with `v ≥ 0`. -/
theorem integrableOn_Ioi_slice_bulkTest {σ : ℝ → ℝ} (hσ : Continuous σ)
    {v u : ℝ → ℝ → ℝ} (hv : IsLocallyBoundedOnHalfPlane v) (hv_nn : ∀ x t : ℝ, 0 ≤ t → 0 ≤ v x t)
    (hu : IsLocallyBoundedOnHalfPlane u) {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hsupp : HasCompactSupport ψ) :
    IntegrableOn (fun t : ℝ ↦ ∫ x : ℝ, (u x t * partialT ψ x t +
        langmuirFluxW (dampingFactor σ t) (v x t) (u x t) * partialX ψ x t -
        σ t * u x t * ψ (x, t))) (Set.Ioi 0) := by
  obtain ⟨h1, h2⟩ := integrable_iterated_bulk_parts hσ hv hv_nn hu hψ hsupp
  have heq : (fun t : ℝ ↦ ∫ x : ℝ, (u x t * partialT ψ x t +
        langmuirFluxW (dampingFactor σ t) (v x t) (u x t) * partialX ψ x t -
        σ t * u x t * ψ (x, t))) =ᶠ[ae (volume.restrict (Set.Ioi 0))]
      fun t : ℝ ↦ (∫ x : ℝ, (u x t * partialT ψ x t +
          langmuirFluxW (dampingFactor σ t) (v x t) (u x t) * partialX ψ x t)) -
        ∫ x : ℝ, σ t * u x t * ψ (x, t) := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
    exact Eventually.of_forall fun t (ht : 0 < t) ↦ integral_sub (h1.2 ht.le) (h2.2 ht.le)
  exact (h1.1.sub h2.1).congr heq.symm

/-- Constructor for `IsCauchyWeakSolution` from the two Cauchy integral identities. -/
theorem isCauchyWeakSolution_of_cauchyIdentities {σ : ℝ → ℝ} (hσ : Continuous σ)
    (v₀ w₀ : ℝ → ℝ) {v : ℝ → ℝ → ℝ} (hv : IsLocallyBoundedOnHalfPlane v)
    (hv_nn : ∀ x t : ℝ, 0 ≤ t → 0 ≤ v x t)
    (μw : LocallyFiniteRadonMeasure ClosedUpperHalfPlane)
    (hcauchy : ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ((∫ t in Set.Ioi (0 : ℝ), ∫ x : ℝ, (v x t * partialT ψ x t +
          langmuirFluxV (dampingFactor σ t) (v x t) * partialX ψ x t -
          σ t * v x t * ψ (x, t))) + ∫ x : ℝ, v₀ x * ψ (x, 0) = 0) ∧
      ((μw.borelIntegral (fun p ↦ partialT ψ p.1.1 p.1.2 +
          (1 / (dampingFactor σ p.1.2 + v p.1.1 p.1.2)) * partialX ψ p.1.1 p.1.2 -
          σ p.1.2 * ψ p.1)) + ∫ x : ℝ, w₀ x * ψ (x, 0) = 0)) :
    IsCauchyWeakSolution σ v₀ w₀ v μw := by
  refine ⟨⟨hv, hv_nn, fun φ ↦ ?_⟩, hcauchy⟩
  have hφ_cd : ContDiff ℝ ∞ (φ : ℝ × ℝ → ℝ) := φ.contDiff
  have hφ_supp : HasCompactSupport (φ : ℝ × ℝ → ℝ) := φ.hasCompactSupport
  have hφ_zero : ∀ x : ℝ, φ (x, 0) = 0 := fun x ↦ φ.zero_on_compl (by simp [mem_upperHalfPlane])
  obtain ⟨hc1, hc2⟩ := hcauchy (φ : ℝ × ℝ → ℝ) hφ_cd hφ_supp
  simp only [hφ_zero, mul_zero, integral_zero, add_zero] at hc1 hc2
  obtain ⟨h1, h2⟩ := integrable_iterated_bulk_parts hσ hv hv_nn hv hφ_cd hφ_supp
  have hflux_eq : ∀ x t : ℝ, langmuirFluxV (dampingFactor σ t) (v x t) =
      langmuirFluxW (dampingFactor σ t) (v x t) (v x t) := by
    intro x t; rw [langmuirFluxV_def, langmuirFluxW_def]
  constructor
  · have hc1' : ∫ t in Set.Ioi (0 : ℝ), ∫ x : ℝ,
        ((v x t * partialT φ x t + langmuirFluxW (dampingFactor σ t) (v x t) (v x t) *
          partialX φ x t) - σ t * v x t * φ (x, t)) = 0 := by
      simpa [hflux_eq] using hc1
    rw [setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦
        integral_sub (h1.2 ht.le) (h2.2 ht.le), integral_sub h1.1 h2.1] at hc1'
    simpa [hflux_eq] using sub_eq_zero.mp hc1'
  · obtain ⟨hm₁, hs₁, hb₁⟩ := transportTestLhs_regularity hσ hv hv_nn hφ_cd hφ_supp
    obtain ⟨hm₂, hs₂, hb₂⟩ := sourceTestRhs_regularity hσ hφ_cd hφ_supp
    let g₁ : ClosedUpperHalfPlane → ℝ := fun p ↦ partialT φ p.1.1 p.1.2 +
      (1 / (dampingFactor σ p.1.2 + v p.1.1 p.1.2)) * partialX φ p.1.1 p.1.2
    let g₂ : ClosedUpperHalfPlane → ℝ := fun p ↦ σ p.1.2 * φ p.1
    have hsub_bi : μw.borelIntegral (fun p ↦ g₁ p - g₂ p) =
        μw.borelIntegral g₁ - μw.borelIntegral g₂ := by
      simp only [LocallyFiniteRadonMeasure.borelIntegral_def]
      rw [integral_sub
          (LocallyFiniteRadonMeasure.integrable_of_measurable_hasCompactSupport_bounded
            hm₁ hs₁ hb₁ _)
          (LocallyFiniteRadonMeasure.integrable_of_measurable_hasCompactSupport_bounded
            hm₂ hs₂ hb₂ _),
        integral_sub
          (LocallyFiniteRadonMeasure.integrable_of_measurable_hasCompactSupport_bounded
            hm₁ hs₁ hb₁ _)
          (LocallyFiniteRadonMeasure.integrable_of_measurable_hasCompactSupport_bounded
            hm₂ hs₂ hb₂ _)]
      ring
    change μw.borelIntegral (fun p ↦ g₁ p - g₂ p) = 0 at hc2
    rw [hsub_bi] at hc2; exact sub_eq_zero.mp hc2

end Papers.arxiv_2607_29029
