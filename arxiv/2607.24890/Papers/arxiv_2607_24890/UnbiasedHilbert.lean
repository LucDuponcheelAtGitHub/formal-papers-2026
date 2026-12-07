module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul W. Vos, "A New Look at the Classical
   Estimation Problem", arXiv:2607.24890v1, https://arxiv.org/abs/2607.24890. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Papers.arxiv_2607_24890.PointwiseRisk

/-!
# Likelihood-Ratio Hilbert Subspaces and Locally Minimum-Variance Unbiased Estimation

Formalization in Lean with standard axioms of Sections 3.1--3.3 of Paul W. Vos,
*A New Look at the Classical Estimation Problem* (`arXiv:2607.24890v2`).

## Main declarations

- `unbiasedEstimates`, `zeroUnbiasedEstimates`, `likelihoodRatio`, `likelihoodRatioSpan`:
  unbiased estimator classes $U_g$ and $\tilde{U}$, Radon--Nikodym likelihood ratios
  $\Omega_{\delta,\theta}$, and closed likelihood-ratio spans $W_\theta \subseteq L^2(P_\theta)$.
- `integral_mul_likelihoodRatio_eq`, `inner_toLp_likelihoodRatio_eq`, `lmvueProj`,
  `lmvueProj_unbiased_and_mem`, `lmvueProj_unique`, `lmvueProj_variance_le`,
  `lmvue_iff_mem_likelihoodRatioSpan`, `umvue_iff_forall_mem_likelihoodRatioSpan`,
  `lehmann_scheffe_umvue_iff`, `assembledLmvue`: family expectation inner-product identity,
  local minimum-variance unbiased projection, Lehmann--Scheffé orthogonality, and LMVUE assembly.

## Source correspondence

Corresponds to `NewLookAtClassicalEstimation.tex`, Sections 3.1--3.3: `\eqref{eq:family-inner}`,
`\label{subsec:LMVUE}` (Items 8--10), and
`\eqref{eq:assembled}`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2607_24890

/-! ### Section 3.1--3.3: Likelihood-ratio subspaces, LMVUE, UMVUE, and Lehmann--Scheffé -/

section UnbiasedHilbertGeometry

variable {Θ S : Type*} [MeasurableSpace S]

/-- The class $U_g$ of unbiased Bahadur estimates of $g$ on $\Theta_{\mathrm{sub}}$. -/
def unbiasedEstimates (P : Θ → Measure S) (Θ_sub : Set Θ) (g : Θ → ℝ) : Set (S → ℝ) :=
  {t | IsBahadurEstimate P Θ_sub t ∧ ∀ θ ∈ Θ_sub, ∫ s, t s ∂(P θ) = g θ}

/-- Definitional unfolding of `unbiasedEstimates`. -/
lemma unbiasedEstimates_def (P : Θ → Measure S) (Θ_sub : Set Θ) (g : Θ → ℝ) :
    unbiasedEstimates P Θ_sub g =
      {t | IsBahadurEstimate P Θ_sub t ∧ ∀ θ ∈ Θ_sub, ∫ s, t s ∂(P θ) = g θ} := rfl

/-- Membership characterization for `unbiasedEstimates`. -/
@[simp, grind =] lemma mem_unbiasedEstimates_iff {P : Θ → Measure S} {Θ_sub : Set Θ} {g : Θ → ℝ}
    {t : S → ℝ} :
    t ∈ unbiasedEstimates P Θ_sub g ↔
      IsBahadurEstimate P Θ_sub t ∧ ∀ θ ∈ Θ_sub, ∫ s, t s ∂(P θ) = g θ := Iff.rfl

/-- The class $\tilde{U}$ of measurable zero-mean statistics across $\Theta_{\mathrm{sub}}$. -/
def zeroUnbiasedEstimates (P : Θ → Measure S) (Θ_sub : Set Θ) : Set (S → ℝ) :=
  {u | Measurable u ∧ ∀ δ ∈ Θ_sub, Integrable u (P δ) ∧ ∫ s, u s ∂(P δ) = 0}

/-- Definitional unfolding of `zeroUnbiasedEstimates`. -/
lemma zeroUnbiasedEstimates_def (P : Θ → Measure S) (Θ_sub : Set Θ) :
    zeroUnbiasedEstimates P Θ_sub =
      {u | Measurable u ∧ ∀ δ ∈ Θ_sub, Integrable u (P δ) ∧ ∫ s, u s ∂(P δ) = 0} := rfl

/-- Membership characterization for `zeroUnbiasedEstimates`. -/
@[simp, grind =] lemma mem_zeroUnbiasedEstimates_iff {P : Θ → Measure S} {Θ_sub : Set Θ}
    {u : S → ℝ} :
    u ∈ zeroUnbiasedEstimates P Θ_sub ↔
      Measurable u ∧ ∀ δ ∈ Θ_sub, Integrable u (P δ) ∧ ∫ s, u s ∂(P δ) = 0 := Iff.rfl

/-- Real-valued Radon--Nikodym likelihood ratio $\Omega_{\delta,\theta} = dP_\delta / dP_\theta$. -/
noncomputable def likelihoodRatio (P : Θ → Measure S) (δ θ : Θ) (s : S) : ℝ :=
  ((P δ).rnDeriv (P θ) s).toReal

/-- Definitional unfolding of `likelihoodRatio`. -/
lemma likelihoodRatio_def (P : Θ → Measure S) (δ θ : Θ) :
    likelihoodRatio P δ θ = fun s ↦ ((P δ).rnDeriv (P θ) s).toReal := rfl

/-- Pointwise evaluation of `likelihoodRatio`. -/
@[simp, grind =] lemma likelihoodRatio_apply (P : Θ → Measure S) (δ θ : Θ) (s : S) :
    likelihoodRatio P δ θ s = ((P δ).rnDeriv (P θ) s).toReal := rfl

/-- Measurability of `likelihoodRatio`. -/
@[fun_prop] theorem measurable_likelihoodRatio (P : Θ → Measure S) (δ θ : Θ) :
    Measurable (likelihoodRatio P δ θ) := (Measure.measurable_rnDeriv (P δ) (P θ)).ennreal_toReal

/-- At $\delta = \theta$, $\Omega_{\theta,\theta} = 1$ $P_\theta$-almost everywhere. -/
theorem likelihoodRatio_self_ae (P : Θ → Measure S) (θ : Θ) [SigmaFinite (P θ)] :
    likelihoodRatio P θ θ =ᵐ[P θ] fun _ ↦ 1 :=
  (Measure.rnDeriv_self (P θ)).mono fun _ hs ↦ by simp [likelihoodRatio_apply, hs]

/-- The closed Hilbert subspace $W_\theta \subseteq L^2(P_\theta)$ generated by
$\{\Omega_{\delta,\theta} : \delta \in \Theta_{\mathrm{sub}}\}$. -/
noncomputable def likelihoodRatioSpan (P : Θ → Measure S) (Θ_sub : Set Θ) (θ : Θ) :
    Submodule ℝ (Lp ℝ 2 (P θ)) :=
  (Submodule.span ℝ
    {x : Lp ℝ 2 (P θ) | ∃ δ ∈ Θ_sub, (x : S → ℝ) =ᵐ[P θ] likelihoodRatio P δ θ}).topologicalClosure

/-- Definitional unfolding of `likelihoodRatioSpan`. -/
lemma likelihoodRatioSpan_def (P : Θ → Measure S) (Θ_sub : Set Θ) (θ : Θ) :
    likelihoodRatioSpan P Θ_sub θ =
      (Submodule.span ℝ {x : Lp ℝ 2 (P θ) |
        ∃ δ ∈ Θ_sub, (x : S → ℝ) =ᵐ[P θ] likelihoodRatio P δ θ}).topologicalClosure := rfl

/-- `likelihoodRatioSpan` is closed in $L^2(P_\theta)$. -/
theorem isClosed_likelihoodRatioSpan (P : Θ → Measure S) (Θ_sub : Set Θ) (θ : Θ) :
    IsClosed (likelihoodRatioSpan P Θ_sub θ : Set (Lp ℝ 2 (P θ))) :=
  Submodule.isClosed_topologicalClosure _

/-- Orthogonal-projection instance on `likelihoodRatioSpan`. -/
instance instHasOrthogonalProjectionLikelihoodRatioSpan (P : Θ → Measure S) (Θ_sub : Set Θ)
    (θ : Θ) : (likelihoodRatioSpan P Θ_sub θ).HasOrthogonalProjection :=
  have : CompleteSpace (likelihoodRatioSpan P Θ_sub θ) :=
    (isClosed_likelihoodRatioSpan P Θ_sub θ).completeSpace_coe
  Submodule.HasOrthogonalProjection.ofCompleteSpace _

/-- Every $L^2(P_\theta)$ likelihood ratio $\Omega_{\delta,\theta}$
($\delta \in \Theta_{\mathrm{sub}}$) belongs to `likelihoodRatioSpan` at $\theta$. -/
theorem toLp_likelihoodRatio_mem_likelihoodRatioSpan {P : Θ → Measure S} {Θ_sub : Set Θ}
    {δ θ : Θ} (hδ : δ ∈ Θ_sub) (hLR : MemLp (likelihoodRatio P δ θ) 2 (P θ)) :
    hLR.toLp (likelihoodRatio P δ θ) ∈ likelihoodRatioSpan P Θ_sub θ :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨δ, hδ, hLR.coeFn_toLp⟩)

/-- For $\theta \in \Theta_{\mathrm{sub}}$ and finite $P_\theta$, the unit constant lies in
`likelihoodRatioSpan`. -/
theorem one_mem_likelihoodRatioSpan {P : Θ → Measure S} {Θ_sub : Set Θ} {θ : Θ}
    (hθ : θ ∈ Θ_sub) [IsFiniteMeasure (P θ)] :
    (memLp_const (1 : ℝ)).toLp (fun _ ↦ 1) ∈ likelihoodRatioSpan P Θ_sub θ :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨θ, hθ,
    (memLp_const (1 : ℝ)).coeFn_toLp.trans (likelihoodRatio_self_ae P θ).symm⟩)

/-- Every constant function lies in `likelihoodRatioSpan` for $\theta \in \Theta_{\mathrm{sub}}$. -/
theorem const_mem_likelihoodRatioSpan {P : Θ → Measure S} {Θ_sub : Set Θ} {θ : Θ}
    (hθ : θ ∈ Θ_sub) [IsFiniteMeasure (P θ)] (c : ℝ) :
    (memLp_const c).toLp (fun _ ↦ c) ∈ likelihoodRatioSpan P Θ_sub θ := by
  have hcLp : MemLp (fun _ : S ↦ c) 2 (P θ) := memLp_const c
  have h1Lp : MemLp (fun _ : S ↦ (1 : ℝ)) 2 (P θ) := memLp_const 1
  have heq : hcLp.toLp (fun _ : S ↦ c) = c • h1Lp.toLp (fun _ : S ↦ 1) := by
    rw [Lp.ext_iff]
    filter_upwards [hcLp.coeFn_toLp, Lp.coeFn_smul c (h1Lp.toLp (fun _ : S ↦ 1)),
      h1Lp.coeFn_toLp] with s hs₁ hs₂ hs₃
    rw [hs₁, hs₂, Pi.smul_apply, hs₃, smul_eq_mul, mul_one]
  exact heq ▸ (likelihoodRatioSpan P Θ_sub θ).smul_mem c (one_mem_likelihoodRatioSpan hθ)

/-- Integrability transfer under $P_\delta \ll P_\theta$ when $t$ and $\Omega_{\delta,\theta}$
belong to $L^2(P_\theta)$. -/
theorem integrable_of_memLp_likelihoodRatio {P : Θ → Measure S} {δ θ : Θ}
    [SigmaFinite (P δ)] [SigmaFinite (P θ)] (hac : P δ ≪ P θ) {t : S → ℝ}
    (ht : MemLp t 2 (P θ)) (hΩ : MemLp (likelihoodRatio P δ θ) 2 (P θ)) :
    Integrable t (P δ) := by
  rw [← Measure.withDensity_rnDeriv_eq (P δ) (P θ) hac,
    integrable_withDensity_iff (Measure.measurable_rnDeriv (P δ) (P θ))
      (Measure.rnDeriv_lt_top (P δ) (P θ))]
  exact (ht.integrable_mul hΩ).congr (ae_of_all _ fun s ↦ by simp [likelihoodRatio_apply])

/-- Family expectation identity $\int t\,\Omega_{\delta,\theta}\,dP_\theta = \int t\,dP_\delta$. -/
theorem integral_mul_likelihoodRatio_eq {P : Θ → Measure S} {δ θ : Θ}
    [SigmaFinite (P δ)] [SigmaFinite (P θ)] (hac : P δ ≪ P θ) (t : S → ℝ) :
    ∫ s, t s * likelihoodRatio P δ θ s ∂(P θ) = ∫ s, t s ∂(P δ) := by
  conv_rhs => rw [← Measure.withDensity_rnDeriv_eq (P δ) (P θ) hac]
  rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv (P δ) (P θ))
    (Measure.rnDeriv_lt_top (P δ) (P θ))]
  exact integral_congr_ae (ae_of_all _ fun s ↦ by simp [likelihoodRatio_apply, mul_comm])

/-- Hilbert inner-product identity $\langle t, \Omega_{\delta,\theta} \rangle_{L^2(P_\theta)} =
\int t\,dP_\delta$. -/
theorem inner_toLp_likelihoodRatio_eq {P : Θ → Measure S} {δ θ : Θ}
    [SigmaFinite (P δ)] [SigmaFinite (P θ)] (hac : P δ ≪ P θ) {t : S → ℝ}
    (ht : MemLp t 2 (P θ)) (hΩ : MemLp (likelihoodRatio P δ θ) 2 (P θ)) :
    inner ℝ (ht.toLp t) (hΩ.toLp (likelihoodRatio P δ θ)) = ∫ s, t s ∂(P δ) := by
  rw [L2.inner_def]
  have hcongr : (fun s ↦ inner ℝ ((ht.toLp t) s) ((hΩ.toLp (likelihoodRatio P δ θ)) s)) =ᵐ[P θ]
      fun s ↦ t s * likelihoodRatio P δ θ s := by
    filter_upwards [ht.coeFn_toLp, hΩ.coeFn_toLp] with s hs₁ hs₂
    rw [hs₁, hs₂]; simp [mul_comm]
  rw [integral_congr_ae hcongr]
  exact integral_mul_likelihoodRatio_eq hac t

private lemma eq_zero_of_mem_likelihoodRatioSpan_of_inner_eq_zero {P : Θ → Measure S}
    {Θ_sub : Set Θ} {θ : Θ} {v : Lp ℝ 2 (P θ)}
    (hv : v ∈ likelihoodRatioSpan P Θ_sub θ)
    (hLR : ∀ δ ∈ Θ_sub, MemLp (likelihoodRatio P δ θ) 2 (P θ))
    (h0 : ∀ (δ : Θ) (hδ : δ ∈ Θ_sub),
      inner ℝ v ((hLR δ hδ).toLp (likelihoodRatio P δ θ)) = 0) :
    v = 0 := by
  let S₀ : Set (Lp ℝ 2 (P θ)) :=
    {x | ∃ δ ∈ Θ_sub, (x : S → ℝ) =ᵐ[P θ] likelihoodRatio P δ θ}
  let K : Submodule ℝ (Lp ℝ 2 (P θ)) := LinearMap.ker (innerSL ℝ v).toLinearMap
  have hK_closed : IsClosed (K : Set (Lp ℝ 2 (P θ))) :=
    isClosed_singleton.preimage (innerSL ℝ v).continuous
  have hS₀ : S₀ ⊆ K := by
    rintro x ⟨δ, hδ, hx⟩
    have hx_eq : x = (hLR δ hδ).toLp (likelihoodRatio P δ θ) :=
      Lp.ext (hx.trans (hLR δ hδ).coeFn_toLp.symm)
    change inner ℝ v x = 0; exact hx_eq ▸ h0 δ hδ
  exact inner_self_eq_zero.mp
    ((Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr hS₀) hK_closed) hv)

/-- Orthogonal projection $\pi_{W_\theta} : L^2(P_\theta) \to L^2(P_\theta)$ onto $W_\theta$. -/
noncomputable def lmvueProj (P : Θ → Measure S) (Θ_sub : Set Θ) (θ : Θ) :
    Lp ℝ 2 (P θ) →L[ℝ] Lp ℝ 2 (P θ) :=
  Submodule.starProjection (likelihoodRatioSpan P Θ_sub θ)

/-- Definitional unfolding of `lmvueProj`. -/
lemma lmvueProj_def (P : Θ → Measure S) (Θ_sub : Set Θ) (θ : Θ) :
    lmvueProj P Θ_sub θ = Submodule.starProjection (likelihoodRatioSpan P Θ_sub θ) := rfl

/-- Pointwise evaluation of `lmvueProj`. -/
@[simp, grind =] lemma lmvueProj_apply (P : Θ → Measure S) (Θ_sub : Set Θ) (θ : Θ)
    (v : Lp ℝ 2 (P θ)) :
    lmvueProj P Θ_sub θ v = Submodule.starProjection (likelihoodRatioSpan P Θ_sub θ) v := rfl

/-- `lmvueProj` lands in `likelihoodRatioSpan` and preserves expectations across
$\Theta_{\mathrm{sub}}$. -/
theorem lmvueProj_unbiased_and_mem {P : Θ → Measure S} {Θ_sub : Set Θ} {g : Θ → ℝ} {θ : Θ}
    (hprob : ∀ δ ∈ Θ_sub, IsProbabilityMeasure (P δ))
    (hac : ∀ δ ∈ Θ_sub, P δ ≪ P θ)
    (hLR : ∀ δ ∈ Θ_sub, MemLp (likelihoodRatio P δ θ) 2 (P θ))
    {t : S → ℝ} (ht : t ∈ unbiasedEstimates P Θ_sub g) (hθ : θ ∈ Θ_sub) :
    let w := lmvueProj P Θ_sub θ ((ht.1.2 θ hθ).toLp t)
    w ∈ likelihoodRatioSpan P Θ_sub θ ∧
      ∀ δ ∈ Θ_sub, Integrable (w : S → ℝ) (P δ) ∧ ∫ s, (w : S → ℝ) s ∂(P δ) = g δ := by
  have := hprob θ hθ
  let tLp := (ht.1.2 θ hθ).toLp t
  let w := lmvueProj P Θ_sub θ tLp
  refine ⟨Submodule.starProjection_apply_mem _ tLp, fun δ hδ ↦ ?_⟩
  have := hprob δ hδ; have hw_Lp : MemLp (w : S → ℝ) 2 (P θ) := Lp.memLp w
  refine ⟨integrable_of_memLp_likelihoodRatio (hac δ hδ) hw_Lp (hLR δ hδ), ?_⟩
  rw [← inner_toLp_likelihoodRatio_eq (hac δ hδ) hw_Lp (hLR δ hδ), Lp.toLp_coeFn w hw_Lp]
  change inner ℝ (Submodule.starProjection (likelihoodRatioSpan P Θ_sub θ) tLp) _ = g δ
  rw [Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr
      (toLp_likelihoodRatio_mem_likelihoodRatioSpan hδ (hLR δ hδ)),
    inner_toLp_likelihoodRatio_eq (hac δ hδ) (ht.1.2 θ hθ) (hLR δ hδ), ht.2 δ hδ]

/-- Almost-everywhere uniqueness in $W_\theta$ among functions with expectation $g$ on
$\Theta_{\mathrm{sub}}$. -/
theorem lmvueProj_unique {P : Θ → Measure S} {Θ_sub : Set Θ} {g : Θ → ℝ} {θ : Θ}
    (hprob : ∀ δ ∈ Θ_sub, IsProbabilityMeasure (P δ))
    (hac : ∀ δ ∈ Θ_sub, P δ ≪ P θ)
    (hLR : ∀ δ ∈ Θ_sub, MemLp (likelihoodRatio P δ θ) 2 (P θ))
    {t : S → ℝ} (ht : t ∈ unbiasedEstimates P Θ_sub g) (hθ : θ ∈ Θ_sub)
    {f : S → ℝ} (hf : MemLp f 2 (P θ))
    (hf_mem : hf.toLp f ∈ likelihoodRatioSpan P Θ_sub θ)
    (hf_unb : ∀ δ ∈ Θ_sub, ∫ s, f s ∂(P δ) = g δ) :
    hf.toLp f = lmvueProj P Θ_sub θ ((ht.1.2 θ hθ).toLp t) := by
  have := hprob θ hθ; have hw := lmvueProj_unbiased_and_mem hprob hac hLR ht hθ
  refine sub_eq_zero.mp (eq_zero_of_mem_likelihoodRatioSpan_of_inner_eq_zero
    ((likelihoodRatioSpan P Θ_sub θ).sub_mem hf_mem hw.1) hLR fun δ hδ ↦ ?_)
  have := hprob δ hδ
  have hw_Lp : MemLp ((lmvueProj P Θ_sub θ ((ht.1.2 θ hθ).toLp t) : Lp ℝ 2 (P θ)) : S → ℝ)
      2 (P θ) := Lp.memLp _
  have hw_inner : inner ℝ (lmvueProj P Θ_sub θ ((ht.1.2 θ hθ).toLp t))
      ((hLR δ hδ).toLp (likelihoodRatio P δ θ)) = g δ := by
    rw [← Lp.toLp_coeFn _ hw_Lp, inner_toLp_likelihoodRatio_eq (hac δ hδ) hw_Lp (hLR δ hδ),
      (hw.2 δ hδ).2]
  rw [inner_sub_left, inner_toLp_likelihoodRatio_eq (hac δ hδ) hf (hLR δ hδ),
    hf_unb δ hδ, hw_inner, sub_self]

/-- Invariance of `lmvueProj` across $U_g$: any $t_1, t_2 \in U_g$ have identical projections. -/
theorem lmvueProj_eq_of_unbiased {P : Θ → Measure S} {Θ_sub : Set Θ} {g : Θ → ℝ} {θ : Θ}
    (hprob : ∀ δ ∈ Θ_sub, IsProbabilityMeasure (P δ))
    (hac : ∀ δ ∈ Θ_sub, P δ ≪ P θ)
    (hLR : ∀ δ ∈ Θ_sub, MemLp (likelihoodRatio P δ θ) 2 (P θ))
    {t₁ t₂ : S → ℝ} (ht₁ : t₁ ∈ unbiasedEstimates P Θ_sub g)
    (ht₂ : t₂ ∈ unbiasedEstimates P Θ_sub g) (hθ : θ ∈ Θ_sub) :
    lmvueProj P Θ_sub θ ((ht₁.1.2 θ hθ).toLp t₁) =
      lmvueProj P Θ_sub θ ((ht₂.1.2 θ hθ).toLp t₂) := by
  have hw₁ := lmvueProj_unbiased_and_mem hprob hac hLR ht₁ hθ
  have hw₁_Lp : MemLp ((lmvueProj P Θ_sub θ ((ht₁.1.2 θ hθ).toLp t₁) : Lp ℝ 2 (P θ)) : S → ℝ)
      2 (P θ) := Lp.memLp _
  have hw₁_toLp := Lp.toLp_coeFn (lmvueProj P Θ_sub θ ((ht₁.1.2 θ hθ).toLp t₁)) hw₁_Lp
  exact hw₁_toLp.symm.trans (lmvueProj_unique hprob hac hLR ht₂ hθ hw₁_Lp
    (hw₁_toLp.symm ▸ hw₁.1) fun δ hδ ↦ (hw₁.2 δ hδ).2)

private lemma variance_eq_norm_toLp_sq_sub {μ : Measure S} [IsProbabilityMeasure μ] {f : S → ℝ}
    (hf : MemLp f 2 μ) :
    variance f μ = ‖hf.toLp f‖ ^ 2 - (∫ s, f s ∂μ) ^ 2 := by
  rw [variance_eq_sub hf, ← real_inner_self_eq_norm_sq (hf.toLp f), L2.inner_def]; congr 1
  exact integral_congr_ae (hf.coeFn_toLp.mono fun s hs ↦ by simp [Pi.pow_apply, hs, sq])

/-- Minimum-variance optimality of `lmvueProj` among all $f \in L^2(P_\theta)$ sharing the
expectations $g$ on $\Theta_{\mathrm{sub}}$. -/
theorem lmvueProj_variance_le_of_local_unbiased {P : Θ → Measure S} {Θ_sub : Set Θ} {g : Θ → ℝ}
    {θ : Θ} (hprob : ∀ δ ∈ Θ_sub, IsProbabilityMeasure (P δ))
    (hac : ∀ δ ∈ Θ_sub, P δ ≪ P θ)
    (hLR : ∀ δ ∈ Θ_sub, MemLp (likelihoodRatio P δ θ) 2 (P θ))
    {t : S → ℝ} (ht : t ∈ unbiasedEstimates P Θ_sub g) (hθ : θ ∈ Θ_sub)
    {f : S → ℝ} (hf : MemLp f 2 (P θ)) (hf_unb : ∀ δ ∈ Θ_sub, ∫ s, f s ∂(P δ) = g δ) :
    variance (lmvueProj P Θ_sub θ ((ht.1.2 θ hθ).toLp t)) (P θ) ≤ variance f (P θ) := by
  have := hprob θ hθ
  let w := lmvueProj P Θ_sub θ ((ht.1.2 θ hθ).toLp t); let w' := lmvueProj P Θ_sub θ (hf.toLp f)
  have hw := lmvueProj_unbiased_and_mem hprob hac hLR ht hθ
  have hw_Lp : MemLp (w : S → ℝ) 2 (P θ) := Lp.memLp w
  have hw'_eq : w = w' := by
    refine sub_eq_zero.mp (eq_zero_of_mem_likelihoodRatioSpan_of_inner_eq_zero
      ((likelihoodRatioSpan P Θ_sub θ).sub_mem hw.1 (Submodule.starProjection_apply_mem _ _))
      hLR fun δ hδ ↦ ?_)
    have := hprob δ hδ
    rw [inner_sub_left, ← Lp.toLp_coeFn w hw_Lp,
      inner_toLp_likelihoodRatio_eq (hac δ hδ) hw_Lp (hLR δ hδ), (hw.2 δ hδ).2]
    have hw'_inner : inner ℝ w' ((hLR δ hδ).toLp (likelihoodRatio P δ θ)) = g δ := by
      change inner ℝ (Submodule.starProjection (likelihoodRatioSpan P Θ_sub θ) (hf.toLp f)) _ = g δ
      rw [Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr
          (toLp_likelihoodRatio_mem_likelihoodRatioSpan hδ (hLR δ hδ)),
        inner_toLp_likelihoodRatio_eq (hac δ hδ) hf (hLR δ hδ), hf_unb δ hδ]
    rw [hw'_inner, sub_self]
  rw [variance_eq_norm_toLp_sq_sub hw_Lp, variance_eq_norm_toLp_sq_sub hf,
    Lp.toLp_coeFn w hw_Lp, (hw.2 θ hθ).2, hf_unb θ hθ, show w = w' from hw'_eq]
  gcongr; exact Submodule.norm_starProjection_apply_le _ (hf.toLp f)

/-- Minimum-variance optimality of `lmvueProj` over all unbiased Bahadur estimates $t' \in U_g$. -/
theorem lmvueProj_variance_le {P : Θ → Measure S} {Θ_sub : Set Θ} {g : Θ → ℝ} {θ : Θ}
    (hprob : ∀ δ ∈ Θ_sub, IsProbabilityMeasure (P δ))
    (hac : ∀ δ ∈ Θ_sub, P δ ≪ P θ)
    (hLR : ∀ δ ∈ Θ_sub, MemLp (likelihoodRatio P δ θ) 2 (P θ))
    {t t' : S → ℝ} (ht : t ∈ unbiasedEstimates P Θ_sub g)
    (ht' : t' ∈ unbiasedEstimates P Θ_sub g) (hθ : θ ∈ Θ_sub) :
    variance (lmvueProj P Θ_sub θ ((ht.1.2 θ hθ).toLp t)) (P θ) ≤ variance t' (P θ) :=
  lmvueProj_variance_le_of_local_unbiased hprob hac hLR ht hθ (ht'.1.2 θ hθ) ht'.2

/-- Locally minimum-variance unbiased estimate (LMVUE) of $g$ at $\theta$. -/
def IsLmvueAt (P : Θ → Measure S) (Θ_sub : Set Θ) (g : Θ → ℝ) (θ : Θ) (t : S → ℝ) : Prop :=
  t ∈ unbiasedEstimates P Θ_sub g ∧
    ∀ f : S → ℝ, MemLp f 2 (P θ) →
      (∀ δ ∈ Θ_sub, Integrable f (P δ) ∧ ∫ s, f s ∂(P δ) = g δ) →
      variance t (P θ) ≤ variance f (P θ)

/-- Definitional unfolding of `IsLmvueAt`. -/
lemma isLmvueAt_def (P : Θ → Measure S) (Θ_sub : Set Θ) (g : Θ → ℝ) (θ : Θ) (t : S → ℝ) :
    IsLmvueAt P Θ_sub g θ t =
      (t ∈ unbiasedEstimates P Θ_sub g ∧
        ∀ f : S → ℝ, MemLp f 2 (P θ) →
          (∀ δ ∈ Θ_sub, Integrable f (P δ) ∧ ∫ s, f s ∂(P δ) = g δ) →
          variance t (P θ) ≤ variance f (P θ)) := rfl

/-- Equivalence characterization of `IsLmvueAt`. -/
@[grind =] lemma isLmvueAt_iff {P : Θ → Measure S} {Θ_sub : Set Θ} {g : Θ → ℝ} {θ : Θ}
    {t : S → ℝ} :
    IsLmvueAt P Θ_sub g θ t ↔
      t ∈ unbiasedEstimates P Θ_sub g ∧
        ∀ f : S → ℝ, MemLp f 2 (P θ) →
          (∀ δ ∈ Θ_sub, Integrable f (P δ) ∧ ∫ s, f s ∂(P δ) = g δ) →
          variance t (P θ) ≤ variance f (P θ) := Iff.rfl

/-- Uniformly minimum-variance unbiased estimate (UMVUE) of $g$ across $\Theta_{\mathrm{sub}}$. -/
def IsUmvue (P : Θ → Measure S) (Θ_sub : Set Θ) (g : Θ → ℝ) (t : S → ℝ) : Prop :=
  t ∈ unbiasedEstimates P Θ_sub g ∧ ∀ θ ∈ Θ_sub, IsLmvueAt P Θ_sub g θ t

/-- Definitional unfolding of `IsUmvue`. -/
lemma isUmvue_def (P : Θ → Measure S) (Θ_sub : Set Θ) (g : Θ → ℝ) (t : S → ℝ) :
    IsUmvue P Θ_sub g t =
      (t ∈ unbiasedEstimates P Θ_sub g ∧ ∀ θ ∈ Θ_sub, IsLmvueAt P Θ_sub g θ t) := rfl

/-- Equivalence characterization of `IsUmvue`. -/
@[grind =] lemma isUmvue_iff {P : Θ → Measure S} {Θ_sub : Set Θ} {g : Θ → ℝ} {t : S → ℝ} :
    IsUmvue P Θ_sub g t ↔
      t ∈ unbiasedEstimates P Θ_sub g ∧ ∀ θ ∈ Θ_sub, IsLmvueAt P Θ_sub g θ t := Iff.rfl

/-- Subspace characterization of LMVUE: a Bahadur estimate $t$ is the LMVUE at $\theta$ of its own
expectation function iff its $L^2(P_\theta)$ class lies in $W_\theta$. -/
theorem lmvue_iff_mem_likelihoodRatioSpan {P : Θ → Measure S} {Θ_sub : Set Θ} {θ : Θ}
    (hprob : ∀ δ ∈ Θ_sub, IsProbabilityMeasure (P δ)) (hac : ∀ δ ∈ Θ_sub, P δ ≪ P θ)
    (hLR : ∀ δ ∈ Θ_sub, MemLp (likelihoodRatio P δ θ) 2 (P θ))
    {t : S → ℝ} (ht : IsBahadurEstimate P Θ_sub t) (hθ : θ ∈ Θ_sub) :
    IsLmvueAt P Θ_sub (fun δ ↦ ∫ s, t s ∂(P δ)) θ t ↔
      (ht.2 θ hθ).toLp t ∈ likelihoodRatioSpan P Θ_sub θ := by
  have := hprob θ hθ
  have ht_unb : t ∈ unbiasedEstimates P Θ_sub (fun δ ↦ ∫ s, t s ∂(P δ)) := ⟨ht, fun _ _ ↦ rfl⟩
  let tLp := (ht.2 θ hθ).toLp t
  refine ⟨fun hlmvue ↦ ?_, fun hmem ↦ ⟨ht_unb, fun f hf hf_unb ↦ ?_⟩⟩
  · let w := lmvueProj P Θ_sub θ tLp
    have hw := lmvueProj_unbiased_and_mem hprob hac hLR ht_unb hθ
    have hw_Lp : MemLp (w : S → ℝ) 2 (P θ) := Lp.memLp w
    have hvar_le : variance t (P θ) ≤ variance (w : S → ℝ) (P θ) := hlmvue.2 (w : S → ℝ) hw_Lp hw.2
    rw [variance_eq_norm_toLp_sq_sub (ht.2 θ hθ), variance_eq_norm_toLp_sq_sub hw_Lp,
      Lp.toLp_coeFn w hw_Lp, (hw.2 θ hθ).2] at hvar_le
    have hnorm_le : ‖tLp‖ ≤ ‖w‖ := by nlinarith [norm_nonneg tLp, norm_nonneg w]
    exact (Submodule.mem_iff_norm_starProjection _ tLp).mpr
      (le_antisymm (Submodule.norm_starProjection_apply_le _ tLp) hnorm_le)
  · have hproj_eq : lmvueProj P Θ_sub θ tLp = tLp := Submodule.starProjection_eq_self_iff.mpr hmem
    have hle := lmvueProj_variance_le_of_local_unbiased hprob hac hLR ht_unb hθ hf
      fun δ hδ ↦ (hf_unb δ hδ).2
    rw [hproj_eq] at hle
    have hvar_congr : variance (tLp : S → ℝ) (P θ) = variance t (P θ) := by
      rw [variance_eq_norm_toLp_sq_sub (Lp.memLp tLp), variance_eq_norm_toLp_sq_sub (ht.2 θ hθ),
        Lp.toLp_coeFn tLp (Lp.memLp tLp), integral_congr_ae (ht.2 θ hθ).coeFn_toLp]
    exact hvar_congr ▸ hle

/-- Global intersection characterization of UMVUE: $t$ is the UMVUE of its own expectation function
on $\Theta_{\mathrm{sub}}$ iff its $L^2(P_\theta)$ class lies in $W_\theta$ across
$\Theta_{\mathrm{sub}}$. -/
theorem umvue_iff_forall_mem_likelihoodRatioSpan {P : Θ → Measure S} {Θ_sub : Set Θ}
    (hprob : ∀ θ ∈ Θ_sub, IsProbabilityMeasure (P θ)) (hac : ∀ δ ∈ Θ_sub, ∀ θ ∈ Θ_sub, P δ ≪ P θ)
    (hLR : ∀ δ ∈ Θ_sub, ∀ θ ∈ Θ_sub, MemLp (likelihoodRatio P δ θ) 2 (P θ))
    {t : S → ℝ} (ht : IsBahadurEstimate P Θ_sub t) :
    IsUmvue P Θ_sub (fun δ ↦ ∫ s, t s ∂(P δ)) t ↔
      ∀ (θ : Θ) (hθ : θ ∈ Θ_sub), (ht.2 θ hθ).toLp t ∈ likelihoodRatioSpan P Θ_sub θ :=
  ⟨fun h θ hθ ↦ (lmvue_iff_mem_likelihoodRatioSpan hprob (fun δ hδ ↦ hac δ hδ θ hθ)
    (fun δ hδ ↦ hLR δ hδ θ hθ) ht hθ).mp (h.2 θ hθ),
   fun h ↦ ⟨⟨ht, fun _ _ ↦ rfl⟩, fun θ hθ ↦ (lmvue_iff_mem_likelihoodRatioSpan hprob
    (fun δ hδ ↦ hac δ hδ θ hθ) (fun δ hδ ↦ hLR δ hδ θ hθ) ht hθ).mpr (h θ hθ)⟩⟩

/-- Lehmann--Scheffé orthogonality characterization: $t$ lies in $\bigcap_\theta W_\theta$ iff at
every $\theta \in \Theta_{\mathrm{sub}}$, $t$ is orthogonal in $L^2(P_\theta)$ to every zero-mean
statistic $u \in L^2(P_\theta)$. -/
theorem lehmann_scheffe_umvue_iff {P : Θ → Measure S} {Θ_sub : Set Θ}
    (hprob : ∀ θ ∈ Θ_sub, IsProbabilityMeasure (P θ)) (hac : ∀ δ ∈ Θ_sub, ∀ θ ∈ Θ_sub, P δ ≪ P θ)
    (hLR : ∀ δ ∈ Θ_sub, ∀ θ ∈ Θ_sub, MemLp (likelihoodRatio P δ θ) 2 (P θ))
    {t : S → ℝ} (ht : IsBahadurEstimate P Θ_sub t) :
    (∀ (θ : Θ) (hθ : θ ∈ Θ_sub), (ht.2 θ hθ).toLp t ∈ likelihoodRatioSpan P Θ_sub θ) ↔
      ∀ θ ∈ Θ_sub, ∀ u : S → ℝ, MemLp u 2 (P θ) →
        (∀ δ ∈ Θ_sub, Integrable u (P δ) ∧ ∫ s, u s ∂(P δ) = 0) →
        ∫ s, t s * u s ∂(P θ) = 0 := by
  refine ⟨fun hC θ hθ u hu hu_zero ↦ ?_, fun horth θ hθ ↦ ?_⟩
  · have := hprob θ hθ
    let S₀ : Set (Lp ℝ 2 (P θ)) := {x | ∃ δ ∈ Θ_sub, (x : S → ℝ) =ᵐ[P θ] likelihoodRatio P δ θ}
    let K : Submodule ℝ (Lp ℝ 2 (P θ)) := LinearMap.ker (innerSL ℝ (hu.toLp u)).toLinearMap
    have hK_closed : IsClosed (K : Set (Lp ℝ 2 (P θ))) :=
      isClosed_singleton.preimage (innerSL ℝ (hu.toLp u)).continuous
    have hS₀ : S₀ ⊆ K := by
      rintro x ⟨δ, hδ, hx⟩; have := hprob δ hδ
      have hx_eq : x = (hLR δ hδ θ hθ).toLp (likelihoodRatio P δ θ) :=
        Lp.ext (hx.trans (hLR δ hδ θ hθ).coeFn_toLp.symm)
      change inner ℝ (hu.toLp u) x = 0
      rw [hx_eq, inner_toLp_likelihoodRatio_eq (hac δ hδ θ hθ) hu (hLR δ hδ θ hθ),
        (hu_zero δ hδ).2]
    have htK : (ht.2 θ hθ).toLp t ∈ K :=
      (Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr hS₀) hK_closed) (hC θ hθ)
    change inner ℝ (hu.toLp u) ((ht.2 θ hθ).toLp t) = 0 at htK
    rw [real_inner_comm, L2.inner_def] at htK; rw [← htK]; refine integral_congr_ae ?_
    filter_upwards [(ht.2 θ hθ).coeFn_toLp, hu.coeFn_toLp] with s hs₁ hs₂
    rw [hs₁, hs₂]; simp [mul_comm]
  · have := hprob θ hθ
    let tLp := (ht.2 θ hθ).toLp t; let w := lmvueProj P Θ_sub θ tLp; let r := tLp - w
    have hr_orth : r ∈ (likelihoodRatioSpan P Θ_sub θ)ᗮ :=
      Submodule.sub_starProjection_mem_orthogonal tLp
    have hr_Lp : MemLp (r : S → ℝ) 2 (P θ) := Lp.memLp r
    have hr_zero : ∀ δ ∈ Θ_sub, Integrable (r : S → ℝ) (P δ) ∧ ∫ s, (r : S → ℝ) s ∂(P δ) = 0 := by
      intro δ hδ; have := hprob δ hδ
      refine ⟨integrable_of_memLp_likelihoodRatio (hac δ hδ θ hθ) hr_Lp (hLR δ hδ θ hθ), ?_⟩
      rw [← inner_toLp_likelihoodRatio_eq (hac δ hδ θ hθ) hr_Lp (hLR δ hδ θ hθ),
        Lp.toLp_coeFn r hr_Lp]
      exact (Submodule.mem_orthogonal' _ r).mp hr_orth _
        (toLp_likelihoodRatio_mem_likelihoodRatioSpan hδ (hLR δ hδ θ hθ))
    have hinner_tr : inner ℝ tLp r = 0 := by
      rw [L2.inner_def, ← horth θ hθ (r : S → ℝ) hr_Lp hr_zero]; refine integral_congr_ae ?_
      filter_upwards [(ht.2 θ hθ).coeFn_toLp] with s hs
      change inner ℝ (((ht.2 θ hθ).toLp t) s) ((r : S → ℝ) s) = t s * (r : S → ℝ) s
      rw [hs]; simp [mul_comm]
    have hinner_wr : inner ℝ w r = 0 := hr_orth w (Submodule.starProjection_apply_mem _ tLp)
    have hrr : inner ℝ r r = 0 := by rw [inner_sub_left tLp w r, hinner_tr, hinner_wr, sub_self]
    have ht_eq : (ht.2 θ hθ).toLp t = w := sub_eq_zero.mp (inner_self_eq_zero.mp hrr)
    exact ht_eq ▸ Submodule.starProjection_apply_mem _ tLp

/-- Lehmann--Scheffé characterization phrased directly via `zeroUnbiasedEstimates`. -/
theorem lehmann_scheffe_umvue_iff_zeroUnbiasedEstimates {P : Θ → Measure S} {Θ_sub : Set Θ}
    (hprob : ∀ θ ∈ Θ_sub, IsProbabilityMeasure (P θ)) (hac : ∀ δ ∈ Θ_sub, ∀ θ ∈ Θ_sub, P δ ≪ P θ)
    (hLR : ∀ δ ∈ Θ_sub, ∀ θ ∈ Θ_sub, MemLp (likelihoodRatio P δ θ) 2 (P θ))
    {t : S → ℝ} (ht : IsBahadurEstimate P Θ_sub t) :
    (∀ (θ : Θ) (hθ : θ ∈ Θ_sub), (ht.2 θ hθ).toLp t ∈ likelihoodRatioSpan P Θ_sub θ) ↔
      ∀ θ ∈ Θ_sub, ∀ u ∈ zeroUnbiasedEstimates P Θ_sub, MemLp u 2 (P θ) →
        ∫ s, t s * u s ∂(P θ) = 0 := by
  rw [lehmann_scheffe_umvue_iff hprob hac hLR ht]
  refine ⟨fun h θ hθ u hu huLp ↦ h θ hθ u huLp hu.2, fun h θ hθ u huLp hu_zero ↦ ?_⟩
  let u₀ : S → ℝ := (huLp.toLp u : S → ℝ); have hu₀_ae : u₀ =ᵐ[P θ] u := huLp.coeFn_toLp
  have hu₀_mem : u₀ ∈ zeroUnbiasedEstimates P Θ_sub := by
    refine ⟨(Lp.stronglyMeasurable (huLp.toLp u)).measurable, fun δ hδ ↦ ?_⟩
    have hae_δ : u₀ =ᵐ[P δ] u := (hac δ hδ θ hθ).ae_le hu₀_ae
    exact ⟨(hu_zero δ hδ).1.congr hae_δ.symm, (integral_congr_ae hae_δ).trans (hu_zero δ hδ).2⟩
  rw [← h θ hθ u₀ hu₀_mem (Lp.memLp (huLp.toLp u))]
  exact integral_congr_ae (hu₀_ae.mono fun s hs ↦ congrArg (t s * ·) hs.symm)

/-- Assembled recentered LMVUE generalized estimator
$\tau(s, \theta) = (\pi_{W_\theta} t)(s) - g(\theta)$. -/
noncomputable def assembledLmvue (P : Θ → Measure S) (Θ_sub : Set Θ) (g : Θ → ℝ) (t : S → ℝ)
    (s : S) (θ : Θ) : ℝ := by
  classical
  exact if ht : MemLp t 2 (P θ) then (lmvueProj P Θ_sub θ (ht.toLp t) : S → ℝ) s - g θ else 0

/-- Unfolding of `assembledLmvue` when $t \in L^2(P_\theta)$. -/
theorem assembledLmvue_eq_of_memLp {P : Θ → Measure S} {Θ_sub : Set Θ} {g : Θ → ℝ} {t : S → ℝ}
    {θ : Θ} (ht : MemLp t 2 (P θ)) (s : S) :
    assembledLmvue P Θ_sub g t s θ = (lmvueProj P Θ_sub θ (ht.toLp t) : S → ℝ) s - g θ := by
  simp [assembledLmvue, ht]

/-- Centering identity for `assembledLmvue`: $\mathbb{E}_\theta[\tau(\cdot, \theta)] = 0$. -/
theorem assembledLmvue_integral_eq_zero {P : Θ → Measure S} {Θ_sub : Set Θ} {g : Θ → ℝ}
    {θ : Θ} (hprob : ∀ δ ∈ Θ_sub, IsProbabilityMeasure (P δ)) (hac : ∀ δ ∈ Θ_sub, P δ ≪ P θ)
    (hLR : ∀ δ ∈ Θ_sub, MemLp (likelihoodRatio P δ θ) 2 (P θ))
    {t : S → ℝ} (ht : t ∈ unbiasedEstimates P Θ_sub g) (hθ : θ ∈ Θ_sub) :
    ∫ s, assembledLmvue P Θ_sub g t s θ ∂(P θ) = 0 := by
  have := hprob θ hθ; simp_rw [assembledLmvue_eq_of_memLp (ht.1.2 θ hθ)]
  have hw := lmvueProj_unbiased_and_mem hprob hac hLR ht hθ
  rw [integral_sub (hw.2 θ hθ).1 (integrable_const (g θ)), (hw.2 θ hθ).2, integral_const,
    probReal_univ, one_smul, sub_self]

/-- Granted almost-sure $C^1$ smoothness in $\theta$ and positive projection variance,
`assembledLmvue` on $\Theta \subseteq \mathbb{R}$ satisfies `IsGeneralizedEstimator`. -/
theorem isGeneralizedEstimator_assembledLmvue {P : ℝ → Measure S} {Θ : Set ℝ} {g : ℝ → ℝ}
    {t : S → ℝ} (hprob : ∀ θ ∈ Θ, IsProbabilityMeasure (P θ))
    (hac : ∀ δ ∈ Θ, ∀ θ ∈ Θ, P δ ≪ P θ)
    (hLR : ∀ δ ∈ Θ, ∀ θ ∈ Θ, MemLp (likelihoodRatio P δ θ) 2 (P θ))
    (ht : t ∈ unbiasedEstimates P Θ g)
    (hsmooth : ∀ θ ∈ Θ, ∀ᵐ s ∂(P θ), ContDiffOn ℝ 1 (assembledLmvue P Θ g t s) Θ)
    (hpos : ∀ (θ : ℝ) (hθ : θ ∈ Θ),
      0 < variance (lmvueProj P Θ θ ((ht.1.2 θ hθ).toLp t) : S → ℝ) (P θ)) :
    IsGeneralizedEstimator P Θ (assembledLmvue P Θ g t) := by
  refine ⟨fun θ hθ ↦ ?_, hsmooth, fun θ hθ ↦ ?_⟩
  · have := hprob θ hθ; have hLp : MemLp t 2 (P θ) := ht.1.2 θ hθ
    have hzero := assembledLmvue_integral_eq_zero hprob (fun δ hδ ↦ hac δ hδ θ hθ)
      (fun δ hδ ↦ hLR δ hδ θ hθ) ht hθ
    have hfn : (fun s ↦ assembledLmvue P Θ g t s θ) =
        fun s ↦ (lmvueProj P Θ θ (hLp.toLp t) : S → ℝ) s - g θ :=
      funext fun s ↦ assembledLmvue_eq_of_memLp hLp s
    rw [hfn] at hzero ⊢
    exact ⟨(Lp.stronglyMeasurable _).measurable.sub measurable_const,
      (Lp.memLp _).sub (memLp_const (g θ)), hzero⟩
  · have := hprob θ hθ; simp_rw [assembledLmvue_eq_of_memLp (ht.1.2 θ hθ)]
    rw [variance_sub_const (Lp.stronglyMeasurable _).aestronglyMeasurable]; exact hpos θ hθ

end UnbiasedHilbertGeometry

end Papers.arxiv_2607_24890
