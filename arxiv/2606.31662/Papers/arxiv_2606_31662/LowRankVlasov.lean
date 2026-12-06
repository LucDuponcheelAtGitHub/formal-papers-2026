module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katharina Kormann, Murtazo Nazarov, Junjie
   Wen, "Positivity-preserving dynamical low-rank methods for the Vlasov equation",
   arXiv:2606.31662 (v1), https://arxiv.org/abs/2606.31662. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.KineticTransport.VlasovPoisson
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Low-Rank Vlasov–Poisson Decomposition, Projector Splitting, and Continuous Conservation

Formalizes the dynamical low-rank Vlasov–Poisson framework of Section 2 and the
continuous mass and momentum conservation properties referenced in Section 4
of Kormann, Nazarov, and Wen (`arXiv:2606.31662v1`):

1. **Continuous Vlasov–Poisson conservation laws**: total mass conservation
   $\int_{\mathbb{R}^d \times \mathbb{R}^d} f(t,x,v)\,dx\,dv = \int f(0,x,v)\,dx\,dv$ via
   `KineticTransport.IsClassicalVlasovPoissonOn.integral_uncurry_eq`, together with time-derivative
   vanishing $\frac{d}{dt}\int_{\mathbb{R}}\int_{\mathbb{R}} f(t,x,v)\,dv\,dx = 0$ and
   $\frac{d}{dt}\int_{\mathbb{R}}\int_{\mathbb{R}} v f(t,x,v)\,dv\,dx = 0$ derived from the 1D1V
   Vlasov–Poisson PDE $\partial_t f + v\partial_x f + E\partial_v f = 0$, $E = -\partial_x\Phi$,
   $-\partial_x^2\Phi = \rho = \int f\,dv$, Leibniz differentiation under the integral sign, and
   integration by parts.
2. **Continuous and discrete low-rank decompositions**: continuous rank-$r$ expansion
   $f_h(x,v) = \sum_{i,j=1}^r X_i(x) S_{ij} V_j(v) = \sum_{j=1}^r K_j(x) V_j(v) =
   \sum_{i=1}^r X_i(x) L_i(v)$, discrete low-rank matrix factorization
   $\mathbf{F} = \mathbf{X}\mathbf{S}\mathbf{V}^\top = \mathbf{K}\mathbf{V}^\top =
   \mathbf{X}\mathbf{L}^\top$, entrywise nonnegativity $\mathbf{F} \succeq \mathbf{0}$, and column
   orthonormality $\mathbf{X}^\top\mathbf{X} = \mathbf{I}_r$,
   $\mathbf{V}^\top\mathbf{V} = \mathbf{I}_r$.
3. **Orthonormal-frame Frobenius norm preservation**:
   $\|\mathbf{X}\mathbf{S}\mathbf{V}^\top\|_F = \|\mathbf{S}\|_F$,
   $\|\mathbf{K}\|_F = \|\mathbf{S}\|_F$, and $\|\mathbf{L}\|_F = \|\mathbf{S}\|_F$.
4. **Tangent-space orthogonal projector splitting**: the projector
   $P_{\mathcal{T}_f\mathcal{M}}(\mathbf{Z}) = \mathbf{Z}\mathbf{V}\mathbf{V}^\top -
   \mathbf{X}\mathbf{X}^\top \mathbf{Z}\mathbf{V}\mathbf{V}^\top +
   \mathbf{X}\mathbf{X}^\top \mathbf{Z}$ is idempotent and self-adjoint under the Frobenius inner
   product, its range coincides with the rank-$r$ manifold tangent space, and tangent vectors admit
   a unique gauge-fixed representation $\dot{\mathbf{X}}\mathbf{S}\mathbf{V}^\top +
   \mathbf{X}\dot{\mathbf{S}}\mathbf{V}^\top + \mathbf{X}\mathbf{S}\dot{\mathbf{V}}^\top$ with
   $\mathbf{X}^\top\dot{\mathbf{X}} = \mathbf{0}$ and
   $\mathbf{V}^\top\dot{\mathbf{V}} = \mathbf{0}$ whenever $\mathbf{S}$ is invertible.
5. **Rank-adaptive SVD truncation error**: Frobenius-norm tail identity and relative error bound
   $\|\overline{\mathbf{S}} - \overline{\mathbf{S}}_{r_1}\|_F \le
   \varepsilon \|\overline{\mathbf{S}}\|_F$.

## Main declarations

- `Papers.arxiv_2606_31662.vlasovPoisson_mass_conserved`,
  `Papers.arxiv_2606_31662.hasDerivAt_vlasov_continuousMass`,
  `Papers.arxiv_2606_31662.vlasov_continuousMass_deriv_eq_zero`,
  `Papers.arxiv_2606_31662.hasDerivAt_vlasov_continuousMomentum`,
  `Papers.arxiv_2606_31662.vlasov_continuousMomentum_deriv_eq_zero`.
- `Papers.arxiv_2606_31662.evalLowRankContinuous`, `Papers.arxiv_2606_31662.factorKContinuous`,
  `Papers.arxiv_2606_31662.factorLContinuous`,
  `Papers.arxiv_2606_31662.evalLowRankContinuous_eq_sum_factorK`,
  `Papers.arxiv_2606_31662.evalLowRankContinuous_eq_sum_factorL`.
- `Papers.arxiv_2606_31662.EntrywiseLe`, `Papers.arxiv_2606_31662.EntrywiseNonneg`,
  `Papers.arxiv_2606_31662.HasOrthonormalCols`,
  `Papers.arxiv_2606_31662.lowRankMatrix`, `Papers.arxiv_2606_31662.factorK`,
  `Papers.arxiv_2606_31662.factorL`, `Papers.arxiv_2606_31662.lowRankMatrix_eq_factorK_mul`,
  `Papers.arxiv_2606_31662.lowRankMatrix_eq_mul_factorL`,
  `Papers.arxiv_2606_31662.frobeniusInner`.
- `Papers.arxiv_2606_31662.frobeniusNorm_mul_transpose_of_hasOrthonormalCols`,
  `Papers.arxiv_2606_31662.frobeniusNorm_of_hasOrthonormalCols_mul`,
  `Papers.arxiv_2606_31662.frobeniusNorm_lowRankMatrix_eq`.
- `Papers.arxiv_2606_31662.projX`, `Papers.arxiv_2606_31662.projV`,
  `Papers.arxiv_2606_31662.projXV`, `Papers.arxiv_2606_31662.tangentProjector`,
  `Papers.arxiv_2606_31662.tangentProjector_idempotent`,
  `Papers.arxiv_2606_31662.frobeniusInner_tangentProjector_left`,
  `Papers.arxiv_2606_31662.mem_range_tangentProjector_iff`,
  `Papers.arxiv_2606_31662.existsUnique_gauge_tangent_decomp`.
- `Papers.arxiv_2606_31662.svdTailNormSq`, `Papers.arxiv_2606_31662.frobeniusNorm_sq_diag`,
  `Papers.arxiv_2606_31662.svdTruncatedMatrix`,
  `Papers.arxiv_2606_31662.frobeniusNorm_svd_truncation_error_sq`,
  `Papers.arxiv_2606_31662.frobeniusNorm_svd_truncation_le`.

## Source correspondence

- `vlasov.tex` (`arXiv:2606.31662v1`):
  - Section 2.1–2.3 (Eqs. (2.1)–(2.7), Algorithm 1).
  - Section 4 (continuous mass and momentum conservation identities).
-/

public section

namespace Papers.arxiv_2606_31662

open Matrix Set MeasureTheory PaperLib.Analysis
open scoped BigOperators Matrix.Norms.Frobenius

/-! ### Continuous Vlasov–Poisson Mass and Momentum Conservation -/

section ContinuousConservation

open Filter Topology

/-- Total phase-space mass conservation for classical Vlasov–Poisson solutions
(Eqs. (2.1)–(2.3), Section 4 mass conservation):
$\int_{\mathbb{R}^d \times \mathbb{R}^d} f(t,x,v)\,dx\,dv = \int f(0,x,v)\,dx\,dv$. -/
theorem vlasovPoisson_mass_conserved {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d) →
    EuclideanSpace ℝ (Fin d) → ℝ} {I : Set ℝ}
    (hf : KineticTransport.IsClassicalVlasovPoissonOn d f I) {t : ℝ} (ht : t ∈ I) :
    ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), f t p.1 p.2 =
      ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d), f 0 p.1 p.2 :=
  hf.integral_uncurry_eq ht

/-- Differential form (`HasDerivAt`) of mass conservation for the 1D1V Vlasov equation
$\partial_t f + v \partial_x f + E(t, x) \partial_v f = 0$: under dominated time-differentiability
and decay $f(t, x, v) \to 0$ as $|x|, |v| \to \infty$,
$\frac{d}{dt}\int_{\mathbb{R}}\int_{\mathbb{R}} f(t, x, v)\,dv\,dx = 0$. -/
theorem hasDerivAt_vlasov_continuousMass
    {f : ℝ → ℝ → ℝ → ℝ} {E : ℝ → ℝ → ℝ} {t δ : ℝ} (hδ : 0 < δ)
    (hft_diff : ∀ s ∈ Metric.ball t δ, ∀ x v, DifferentiableAt ℝ (fun r ↦ f r x v) s)
    (hfx_diff : ∀ x v, DifferentiableAt ℝ (fun y ↦ f t y v) x)
    (hfv_diff : ∀ x v, DifferentiableAt ℝ (fun u ↦ f t x u) v)
    (hvlasov : ∀ x v, deriv (fun r ↦ f r x v) t + v * deriv (fun y ↦ f t y v) x +
      E t x * deriv (fun u ↦ f t x u) v = 0)
    (hf_int_nhds : ∀ᶠ s in 𝓝 t, Integrable (fun p : ℝ × ℝ ↦ f s p.1 p.2) volume)
    (hdt_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ deriv (fun r ↦ f r p.1 p.2) t) volume)
    {bound : ℝ × ℝ → ℝ} (hbound_int : Integrable bound volume)
    (hbound : ∀ᵐ p ∂volume, ∀ s ∈ Metric.ball t δ,
      ‖deriv (fun r ↦ f r p.1 p.2) s‖ ≤ bound p)
    (hvx_int : Integrable (fun p : ℝ × ℝ ↦ p.2 * deriv (fun y ↦ f t y p.2) p.1) volume)
    (hEv_int : Integrable (fun p : ℝ × ℝ ↦ E t p.1 * deriv (fun u ↦ f t p.1 u) p.2) volume)
    (hdx_int : ∀ v, Integrable (fun x ↦ deriv (fun y ↦ f t y v) x) volume)
    (hdv_int : ∀ x, Integrable (fun v ↦ deriv (fun u ↦ f t x u) v) volume)
    (hdecay_x : ∀ v, Tendsto (fun x ↦ f t x v) atBot (𝓝 0) ∧
      Tendsto (fun x ↦ f t x v) atTop (𝓝 0))
    (hdecay_v : ∀ x, Tendsto (fun v ↦ f t x v) atBot (𝓝 0) ∧
      Tendsto (fun v ↦ f t x v) atTop (𝓝 0)) :
    HasDerivAt (fun s ↦ ∫ x : ℝ, ∫ v : ℝ, f s x v) 0 t := by
  have hleibniz := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure (ℝ × ℝ)))
    (F := fun s (p : ℝ × ℝ) ↦ f s p.1 p.2)
    (F' := fun s (p : ℝ × ℝ) ↦ deriv (fun r ↦ f r p.1 p.2) s)
    (Metric.ball_mem_nhds t hδ)
    (hf_int_nhds.mono fun s hs ↦ hs.aestronglyMeasurable)
    hf_int_nhds.self_of_nhds
    hdt_meas
    hbound
    hbound_int
    (Filter.Eventually.of_forall fun p s hs ↦ (hft_diff s hs p.1 p.2).hasDerivAt)
  have hdt_int : Integrable (fun p : ℝ × ℝ ↦ deriv (fun r ↦ f r p.1 p.2) t) volume :=
    hleibniz.1
  have hderiv_prod : HasDerivAt (fun s ↦ ∫ p : ℝ × ℝ, f s p.1 p.2)
      (∫ p : ℝ × ℝ, deriv (fun r ↦ f r p.1 p.2) t) t := hleibniz.2
  have heq : (fun s ↦ ∫ p : ℝ × ℝ, f s p.1 p.2) =ᶠ[𝓝 t]
      (fun s ↦ ∫ x : ℝ, ∫ v : ℝ, f s x v) :=
    hf_int_nhds.mono fun s hs ↦ by
      simpa only [Measure.volume_eq_prod ℝ ℝ] using integral_prod (fun p : ℝ × ℝ ↦ f s p.1 p.2) hs
  have hderiv_iter : HasDerivAt (fun s ↦ ∫ x : ℝ, ∫ v : ℝ, f s x v)
      (∫ p : ℝ × ℝ, deriv (fun r ↦ f r p.1 p.2) t) t :=
    hderiv_prod.congr_of_eventuallyEq heq.symm
  have hflux_x : ∫ p : ℝ × ℝ, p.2 * deriv (fun y ↦ f t y p.2) p.1 = 0 := by
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from Measure.volume_eq_prod ℝ ℝ]
    rw [integral_prod_symm _ (by simpa only [Measure.volume_eq_prod ℝ ℝ] using hvx_int)]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    change (∫ x : ℝ, v * deriv (fun y ↦ f t y v) x) = 0
    rw [integral_const_mul]
    have hix : ∫ x : ℝ, deriv (fun y ↦ f t y v) x = 0 := by
      have h := integral_of_hasDerivAt_of_tendsto (fun x ↦ (hfx_diff x v).hasDerivAt)
        (hdx_int v) (hdecay_x v).1 (hdecay_x v).2
      simpa using h
    rw [hix, mul_zero]
  have hflux_v : ∫ p : ℝ × ℝ, E t p.1 * deriv (fun u ↦ f t p.1 u) p.2 = 0 := by
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from Measure.volume_eq_prod ℝ ℝ]
    rw [integral_prod _ (by simpa only [Measure.volume_eq_prod ℝ ℝ] using hEv_int)]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    change (∫ v : ℝ, E t x * deriv (fun u ↦ f t x u) v) = 0
    rw [integral_const_mul]
    have hiv : ∫ v : ℝ, deriv (fun u ↦ f t x u) v = 0 := by
      have h := integral_of_hasDerivAt_of_tendsto (fun v ↦ (hfv_diff x v).hasDerivAt)
        (hdv_int x) (hdecay_v x).1 (hdecay_v x).2
      simpa using h
    rw [hiv, mul_zero]
  have hsum : ∫ p : ℝ × ℝ, (deriv (fun r ↦ f r p.1 p.2) t +
      p.2 * deriv (fun y ↦ f t y p.2) p.1 +
      E t p.1 * deriv (fun u ↦ f t p.1 u) p.2) = 0 := by
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    exact hvlasov p.1 p.2
  have hadd1 := integral_add hdt_int hvx_int
  have hadd2 := integral_add (hdt_int.add hvx_int) hEv_int
  change (∫ p : ℝ × ℝ, deriv (fun r ↦ f r p.1 p.2) t +
      p.2 * deriv (fun y ↦ f t y p.2) p.1) =
      (∫ p : ℝ × ℝ, deriv (fun r ↦ f r p.1 p.2) t) +
      (∫ p : ℝ × ℝ, p.2 * deriv (fun y ↦ f t y p.2) p.1) at hadd1
  change (∫ p : ℝ × ℝ, deriv (fun r ↦ f r p.1 p.2) t +
      p.2 * deriv (fun y ↦ f t y p.2) p.1 +
      E t p.1 * deriv (fun u ↦ f t p.1 u) p.2) =
      (∫ p : ℝ × ℝ, deriv (fun r ↦ f r p.1 p.2) t +
      p.2 * deriv (fun y ↦ f t y p.2) p.1) +
      (∫ p : ℝ × ℝ, E t p.1 * deriv (fun u ↦ f t p.1 u) p.2) at hadd2
  have hdt_zero : ∫ p : ℝ × ℝ, deriv (fun r ↦ f r p.1 p.2) t = 0 := by linarith
  simpa [hdt_zero] using hderiv_iter

/-- Differential form of mass conservation for the 1D1V Vlasov equation (`vlasov.tex:440`):
$\frac{d}{dt}\left(\int_{\mathbb{R}}\int_{\mathbb{R}} f(t, x, v)\,dv\,dx\right) = 0$. -/
theorem vlasov_continuousMass_deriv_eq_zero
    {f : ℝ → ℝ → ℝ → ℝ} {E : ℝ → ℝ → ℝ} {t δ : ℝ} (hδ : 0 < δ)
    (hft_diff : ∀ s ∈ Metric.ball t δ, ∀ x v, DifferentiableAt ℝ (fun r ↦ f r x v) s)
    (hfx_diff : ∀ x v, DifferentiableAt ℝ (fun y ↦ f t y v) x)
    (hfv_diff : ∀ x v, DifferentiableAt ℝ (fun u ↦ f t x u) v)
    (hvlasov : ∀ x v, deriv (fun r ↦ f r x v) t + v * deriv (fun y ↦ f t y v) x +
      E t x * deriv (fun u ↦ f t x u) v = 0)
    (hf_int_nhds : ∀ᶠ s in 𝓝 t, Integrable (fun p : ℝ × ℝ ↦ f s p.1 p.2) volume)
    (hdt_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ deriv (fun r ↦ f r p.1 p.2) t) volume)
    {bound : ℝ × ℝ → ℝ} (hbound_int : Integrable bound volume)
    (hbound : ∀ᵐ p ∂volume, ∀ s ∈ Metric.ball t δ,
      ‖deriv (fun r ↦ f r p.1 p.2) s‖ ≤ bound p)
    (hvx_int : Integrable (fun p : ℝ × ℝ ↦ p.2 * deriv (fun y ↦ f t y p.2) p.1) volume)
    (hEv_int : Integrable (fun p : ℝ × ℝ ↦ E t p.1 * deriv (fun u ↦ f t p.1 u) p.2) volume)
    (hdx_int : ∀ v, Integrable (fun x ↦ deriv (fun y ↦ f t y v) x) volume)
    (hdv_int : ∀ x, Integrable (fun v ↦ deriv (fun u ↦ f t x u) v) volume)
    (hdecay_x : ∀ v, Tendsto (fun x ↦ f t x v) atBot (𝓝 0) ∧
      Tendsto (fun x ↦ f t x v) atTop (𝓝 0))
    (hdecay_v : ∀ x, Tendsto (fun v ↦ f t x v) atBot (𝓝 0) ∧
      Tendsto (fun v ↦ f t x v) atTop (𝓝 0)) :
    deriv (fun s ↦ ∫ x : ℝ, ∫ v : ℝ, f s x v) t = 0 :=
  (hasDerivAt_vlasov_continuousMass hδ hft_diff hfx_diff hfv_diff hvlasov hf_int_nhds hdt_meas
    hbound_int hbound hvx_int hEv_int hdx_int hdv_int hdecay_x hdecay_v).deriv

/-- Differential form (`HasDerivAt`) of momentum conservation for the 1D1V Vlasov–Poisson system:
from $\partial_t f + v \partial_x f + E \partial_v f = 0$, $E = -\partial_x \Phi$,
$-\partial_x^2 \Phi = \rho = \int f\,dv$, decay $f, v f \to 0$, and symmetric asymptotic field
$c_{\mathrm{top}}^2 = c_{\mathrm{bot}}^2$, we obtain
$\frac{d}{dt}\int_{\mathbb{R}}\int_{\mathbb{R}} v f(t, x, v)\,dv\,dx = 0$. -/
theorem hasDerivAt_vlasov_continuousMomentum
    {f : ℝ → ℝ → ℝ → ℝ} {Φ E ρ : ℝ → ℝ → ℝ} {t δ : ℝ} (hδ : 0 < δ)
    (hft_diff : ∀ s ∈ Metric.ball t δ, ∀ x v, DifferentiableAt ℝ (fun r ↦ f r x v) s)
    (hfx_diff : ∀ x v, DifferentiableAt ℝ (fun y ↦ f t y v) x)
    (hfv_diff : ∀ x v, DifferentiableAt ℝ (fun u ↦ f t x u) v)
    (hvlasov : ∀ x v, deriv (fun r ↦ f r x v) t + v * deriv (fun y ↦ f t y v) x +
      E t x * deriv (fun u ↦ f t x u) v = 0)
    (hPhi'_diff : ∀ x, DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ Φ t z) y) x)
    (hE_eq : ∀ x, E t x = -deriv (fun y ↦ Φ t y) x)
    (hpoisson : ∀ x, -deriv (fun y ↦ deriv (fun z ↦ Φ t z) y) x = ρ t x)
    (hrho : ∀ x, ρ t x = ∫ v : ℝ, f t x v)
    (hvf_int_nhds : ∀ᶠ s in 𝓝 t, Integrable (fun p : ℝ × ℝ ↦ p.2 * f s p.1 p.2) volume)
    (hvdt_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ p.2 * deriv (fun r ↦ f r p.1 p.2) t)
      volume)
    {bound : ℝ × ℝ → ℝ} (hbound_int : Integrable bound volume)
    (hbound : ∀ᵐ p ∂volume, ∀ s ∈ Metric.ball t δ,
      ‖p.2 * deriv (fun r ↦ f r p.1 p.2) s‖ ≤ bound p)
    (hv2x_int : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2 * deriv (fun y ↦ f t y p.2) p.1) volume)
    (hEvdv_int : Integrable (fun p : ℝ × ℝ ↦ E t p.1 * (p.2 * deriv (fun u ↦ f t p.1 u) p.2))
      volume)
    (hdx_int : ∀ v, Integrable (fun x ↦ deriv (fun y ↦ f t y v) x) volume)
    (hfv_int : ∀ x, Integrable (fun v ↦ f t x v) volume)
    (hvdv_int : ∀ x, Integrable (fun v ↦ v * deriv (fun u ↦ f t x u) v) volume)
    (hrhoE_int : Integrable (fun x ↦ ρ t x * E t x) volume)
    (hdecay_x : ∀ v, Tendsto (fun x ↦ f t x v) atBot (𝓝 0) ∧
      Tendsto (fun x ↦ f t x v) atTop (𝓝 0))
    (hdecay_vf : ∀ x, Tendsto (fun v ↦ v * f t x v) atBot (𝓝 0) ∧
      Tendsto (fun v ↦ v * f t x v) atTop (𝓝 0))
    {c_bot c_top : ℝ} (hc_sq : c_top ^ 2 = c_bot ^ 2)
    (hdecay_E : Tendsto (fun x ↦ E t x) atBot (𝓝 c_bot) ∧
      Tendsto (fun x ↦ E t x) atTop (𝓝 c_top)) :
    HasDerivAt (fun s ↦ ∫ x : ℝ, ∫ v : ℝ, v * f s x v) 0 t := by
  have hleibniz := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (volume : Measure (ℝ × ℝ)))
    (F := fun s (p : ℝ × ℝ) ↦ p.2 * f s p.1 p.2)
    (F' := fun s (p : ℝ × ℝ) ↦ p.2 * deriv (fun r ↦ f r p.1 p.2) s)
    (Metric.ball_mem_nhds t hδ)
    (hvf_int_nhds.mono fun s hs ↦ hs.aestronglyMeasurable)
    hvf_int_nhds.self_of_nhds
    hvdt_meas
    hbound
    hbound_int
    (Filter.Eventually.of_forall fun p s hs ↦ (hft_diff s hs p.1 p.2).hasDerivAt.const_mul p.2)
  have hvdt_int : Integrable (fun p : ℝ × ℝ ↦ p.2 * deriv (fun r ↦ f r p.1 p.2) t) volume :=
    hleibniz.1
  have hderiv_prod : HasDerivAt (fun s ↦ ∫ p : ℝ × ℝ, p.2 * f s p.1 p.2)
      (∫ p : ℝ × ℝ, p.2 * deriv (fun r ↦ f r p.1 p.2) t) t := hleibniz.2
  have heq : (fun s ↦ ∫ p : ℝ × ℝ, p.2 * f s p.1 p.2) =ᶠ[𝓝 t]
      (fun s ↦ ∫ x : ℝ, ∫ v : ℝ, v * f s x v) :=
    hvf_int_nhds.mono fun s hs ↦ by
      simpa only [Measure.volume_eq_prod ℝ ℝ] using
        integral_prod (fun p : ℝ × ℝ ↦ p.2 * f s p.1 p.2) hs
  have hderiv_iter : HasDerivAt (fun s ↦ ∫ x : ℝ, ∫ v : ℝ, v * f s x v)
      (∫ p : ℝ × ℝ, p.2 * deriv (fun r ↦ f r p.1 p.2) t) t :=
    hderiv_prod.congr_of_eventuallyEq heq.symm
  have hflux_x : ∫ p : ℝ × ℝ, p.2 ^ 2 * deriv (fun y ↦ f t y p.2) p.1 = 0 := by
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from Measure.volume_eq_prod ℝ ℝ]
    rw [integral_prod_symm _ (by simpa only [Measure.volume_eq_prod ℝ ℝ] using hv2x_int)]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun v ↦ ?_)
    change (∫ x : ℝ, v ^ 2 * deriv (fun y ↦ f t y v) x) = 0
    rw [integral_const_mul]
    have hix : ∫ x : ℝ, deriv (fun y ↦ f t y v) x = 0 := by
      have h := integral_of_hasDerivAt_of_tendsto (fun x ↦ (hfx_diff x v).hasDerivAt)
        (hdx_int v) (hdecay_x v).1 (hdecay_x v).2
      simpa using h
    rw [hix, mul_zero]
  have hibp_v : ∀ x, ∫ v : ℝ, v * deriv (fun u ↦ f t x u) v = -∫ v : ℝ, f t x v := by
    intro x
    have hderiv_prod_v : ∀ v, HasDerivAt (fun u ↦ u * f t x u)
        (f t x v + v * deriv (fun u ↦ f t x u) v) v := fun v ↦ by
      have h : HasDerivAt (fun u ↦ u * f t x u)
          (1 * f t x v + v * deriv (fun u ↦ f t x u) v) v :=
        (hasDerivAt_id v).mul (hfv_diff x v).hasDerivAt
      rwa [one_mul] at h
    have hzero := integral_of_hasDerivAt_of_tendsto hderiv_prod_v
      ((hfv_int x).add (hvdv_int x)) (hdecay_vf x).1 (hdecay_vf x).2
    rw [sub_self, integral_add (hfv_int x) (hvdv_int x)] at hzero
    linarith
  have hE_deriv : ∀ x, HasDerivAt (fun y ↦ E t y) (ρ t x) x := fun x ↦ by
    have h1 : HasDerivAt (fun y ↦ -deriv (fun z ↦ Φ t z) y)
        (-deriv (fun y ↦ deriv (fun z ↦ Φ t z) y) x) x :=
      (hPhi'_diff x).hasDerivAt.neg
    have h2 : (fun y ↦ -deriv (fun z ↦ Φ t z) y) = fun y ↦ E t y :=
      funext fun y ↦ (hE_eq y).symm
    rw [h2, hpoisson x] at h1
    exact h1
  have hpoisson_int : ∫ x : ℝ, ρ t x * E t x = 0 := by
    have hderiv_sq : ∀ x, HasDerivAt (fun y ↦ (1 / 2 : ℝ) * E t y ^ 2) (ρ t x * E t x) x :=
      fun x ↦ by
        have h := ((hE_deriv x).pow 2).const_mul (1 / 2 : ℝ)
        refine h.congr_deriv ?_
        ring
    have hbot : Tendsto (fun x ↦ (1 / 2 : ℝ) * E t x ^ 2) atBot (𝓝 ((1 / 2 : ℝ) * c_bot ^ 2)) :=
      ((hdecay_E.1.pow 2).const_mul (1 / 2 : ℝ))
    have htop : Tendsto (fun x ↦ (1 / 2 : ℝ) * E t x ^ 2) atTop (𝓝 ((1 / 2 : ℝ) * c_top ^ 2)) :=
      ((hdecay_E.2.pow 2).const_mul (1 / 2 : ℝ))
    have h := integral_of_hasDerivAt_of_tendsto hderiv_sq hrhoE_int hbot htop
    rw [hc_sq, sub_self] at h
    exact h
  have hmom_v : ∫ p : ℝ × ℝ, E t p.1 * (p.2 * deriv (fun u ↦ f t p.1 u) p.2) = 0 := by
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from Measure.volume_eq_prod ℝ ℝ]
    rw [integral_prod _ (by simpa only [Measure.volume_eq_prod ℝ ℝ] using hEvdv_int)]
    have heq_v' : (fun x : ℝ ↦ ∫ v : ℝ,
          E t (x, v).1 * ((x, v).2 * deriv (fun u ↦ f t (x, v).1 u) (x, v).2)) =
        fun x : ℝ ↦ -(ρ t x * E t x) := by
      ext x
      change (∫ v : ℝ, E t x * (v * deriv (fun u ↦ f t x u) v)) = -(ρ t x * E t x)
      rw [integral_const_mul, hibp_v x, ← hrho x]
      ring
    rw [heq_v', integral_neg, hpoisson_int, neg_zero]
  have hsum : ∫ p : ℝ × ℝ, (p.2 * deriv (fun r ↦ f r p.1 p.2) t +
      p.2 ^ 2 * deriv (fun y ↦ f t y p.2) p.1 +
      E t p.1 * (p.2 * deriv (fun u ↦ f t p.1 u) p.2)) = 0 := by
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    have hmul := congrArg (p.2 * ·) (hvlasov p.1 p.2)
    have hlin : p.2 * deriv (fun r ↦ f r p.1 p.2) t +
        p.2 ^ 2 * deriv (fun y ↦ f t y p.2) p.1 +
        E t p.1 * (p.2 * deriv (fun u ↦ f t p.1 u) p.2) =
        p.2 * (deriv (fun r ↦ f r p.1 p.2) t + p.2 * deriv (fun y ↦ f t y p.2) p.1 +
          E t p.1 * deriv (fun u ↦ f t p.1 u) p.2) := by ring
    dsimp only
    rw [hlin, hmul, mul_zero]
    rfl
  have hadd1 := integral_add hvdt_int hv2x_int
  have hadd2 := integral_add (hvdt_int.add hv2x_int) hEvdv_int
  change (∫ p : ℝ × ℝ, p.2 * deriv (fun r ↦ f r p.1 p.2) t +
      p.2 ^ 2 * deriv (fun y ↦ f t y p.2) p.1) =
      (∫ p : ℝ × ℝ, p.2 * deriv (fun r ↦ f r p.1 p.2) t) +
      (∫ p : ℝ × ℝ, p.2 ^ 2 * deriv (fun y ↦ f t y p.2) p.1) at hadd1
  change (∫ p : ℝ × ℝ, p.2 * deriv (fun r ↦ f r p.1 p.2) t +
      p.2 ^ 2 * deriv (fun y ↦ f t y p.2) p.1 +
      E t p.1 * (p.2 * deriv (fun u ↦ f t p.1 u) p.2)) =
      (∫ p : ℝ × ℝ, p.2 * deriv (fun r ↦ f r p.1 p.2) t +
      p.2 ^ 2 * deriv (fun y ↦ f t y p.2) p.1) +
      (∫ p : ℝ × ℝ, E t p.1 * (p.2 * deriv (fun u ↦ f t p.1 u) p.2)) at hadd2
  have hvdt_zero : ∫ p : ℝ × ℝ, p.2 * deriv (fun r ↦ f r p.1 p.2) t = 0 := by linarith
  simpa [hvdt_zero] using hderiv_iter

/-- Differential form of momentum conservation for the 1D1V Vlasov–Poisson system
(`vlasov.tex:441`):
$\frac{d}{dt}\left(\int_{\mathbb{R}}\int_{\mathbb{R}} v f(t, x, v)\,dv\,dx\right) = 0$. -/
theorem vlasov_continuousMomentum_deriv_eq_zero
    {f : ℝ → ℝ → ℝ → ℝ} {Φ E ρ : ℝ → ℝ → ℝ} {t δ : ℝ} (hδ : 0 < δ)
    (hft_diff : ∀ s ∈ Metric.ball t δ, ∀ x v, DifferentiableAt ℝ (fun r ↦ f r x v) s)
    (hfx_diff : ∀ x v, DifferentiableAt ℝ (fun y ↦ f t y v) x)
    (hfv_diff : ∀ x v, DifferentiableAt ℝ (fun u ↦ f t x u) v)
    (hvlasov : ∀ x v, deriv (fun r ↦ f r x v) t + v * deriv (fun y ↦ f t y v) x +
      E t x * deriv (fun u ↦ f t x u) v = 0)
    (hPhi'_diff : ∀ x, DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ Φ t z) y) x)
    (hE_eq : ∀ x, E t x = -deriv (fun y ↦ Φ t y) x)
    (hpoisson : ∀ x, -deriv (fun y ↦ deriv (fun z ↦ Φ t z) y) x = ρ t x)
    (hrho : ∀ x, ρ t x = ∫ v : ℝ, f t x v)
    (hvf_int_nhds : ∀ᶠ s in 𝓝 t, Integrable (fun p : ℝ × ℝ ↦ p.2 * f s p.1 p.2) volume)
    (hvdt_meas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ p.2 * deriv (fun r ↦ f r p.1 p.2) t)
      volume)
    {bound : ℝ × ℝ → ℝ} (hbound_int : Integrable bound volume)
    (hbound : ∀ᵐ p ∂volume, ∀ s ∈ Metric.ball t δ,
      ‖p.2 * deriv (fun r ↦ f r p.1 p.2) s‖ ≤ bound p)
    (hv2x_int : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2 * deriv (fun y ↦ f t y p.2) p.1) volume)
    (hEvdv_int : Integrable (fun p : ℝ × ℝ ↦ E t p.1 * (p.2 * deriv (fun u ↦ f t p.1 u) p.2))
      volume)
    (hdx_int : ∀ v, Integrable (fun x ↦ deriv (fun y ↦ f t y v) x) volume)
    (hfv_int : ∀ x, Integrable (fun v ↦ f t x v) volume)
    (hvdv_int : ∀ x, Integrable (fun v ↦ v * deriv (fun u ↦ f t x u) v) volume)
    (hrhoE_int : Integrable (fun x ↦ ρ t x * E t x) volume)
    (hdecay_x : ∀ v, Tendsto (fun x ↦ f t x v) atBot (𝓝 0) ∧
      Tendsto (fun x ↦ f t x v) atTop (𝓝 0))
    (hdecay_vf : ∀ x, Tendsto (fun v ↦ v * f t x v) atBot (𝓝 0) ∧
      Tendsto (fun v ↦ v * f t x v) atTop (𝓝 0))
    {c_bot c_top : ℝ} (hc_sq : c_top ^ 2 = c_bot ^ 2)
    (hdecay_E : Tendsto (fun x ↦ E t x) atBot (𝓝 c_bot) ∧
      Tendsto (fun x ↦ E t x) atTop (𝓝 c_top)) :
    deriv (fun s ↦ ∫ x : ℝ, ∫ v : ℝ, v * f s x v) t = 0 :=
  (hasDerivAt_vlasov_continuousMomentum hδ hft_diff hfx_diff hfv_diff hvlasov hPhi'_diff hE_eq
    hpoisson hrho hvf_int_nhds hvdt_meas hbound_int hbound hv2x_int hEvdv_int hdx_int hfv_int
    hvdv_int hrhoE_int hdecay_x hdecay_vf hc_sq hdecay_E).deriv

end ContinuousConservation

/-! ### Continuous and Discrete Low-Rank Decompositions -/

section LowRankDecomp

/-- Continuous rank-$r$ low-rank approximation
$f_h(x, v) = \sum_{i,j} X_i(x) S_{ij} V_j(v)$ (Section 2.2). -/
@[nolint defsWithUnderscore]
def evalLowRankContinuous {α β ι κ R : Type*} [Fintype ι] [Fintype κ] [Semiring R]
    (X : ι → α → R) (S : Matrix ι κ R) (V : κ → β → R) (x : α) (v : β) : R :=
  ∑ i : ι, ∑ j : κ, X i x * S i j * V j v

lemma evalLowRankContinuous_def {α β ι κ R : Type*} [Fintype ι] [Fintype κ] [Semiring R]
    (X : ι → α → R) (S : Matrix ι κ R) (V : κ → β → R) (x : α) (v : β) :
    evalLowRankContinuous X S V x v = ∑ i : ι, ∑ j : κ, X i x * S i j * V j v := by rfl

/-- Continuous $K$-factor $K_j(x) = \sum_i X_i(x) S_{ij}$ (Section 2.3). -/
@[nolint defsWithUnderscore]
def factorKContinuous {α ι κ R : Type*} [Fintype ι] [Semiring R]
    (X : ι → α → R) (S : Matrix ι κ R) (j : κ) (x : α) : R :=
  ∑ i : ι, X i x * S i j

lemma factorKContinuous_def {α ι κ R : Type*} [Fintype ι] [Semiring R]
    (X : ι → α → R) (S : Matrix ι κ R) (j : κ) (x : α) :
    factorKContinuous X S j x = ∑ i : ι, X i x * S i j := by rfl

/-- Continuous $L$-factor $L_i(v) = \sum_j V_j(v) S_{ij}$ (Section 2.3). -/
@[nolint defsWithUnderscore]
def factorLContinuous {β ι κ R : Type*} [Fintype κ] [Semiring R]
    (V : κ → β → R) (S : Matrix ι κ R) (i : ι) (v : β) : R :=
  ∑ j : κ, V j v * S i j

lemma factorLContinuous_def {β ι κ R : Type*} [Fintype κ] [Semiring R]
    (V : κ → β → R) (S : Matrix ι κ R) (i : ι) (v : β) :
    factorLContinuous V S i v = ∑ j : κ, V j v * S i j := by rfl

/-- Factorization $f_h(x, v) = \sum_j K_j(x) V_j(v)$ (Section 2.3). -/
theorem evalLowRankContinuous_eq_sum_factorK {α β ι κ R : Type*} [Fintype ι] [Fintype κ]
    [Semiring R] (X : ι → α → R) (S : Matrix ι κ R) (V : κ → β → R) (x : α) (v : β) :
    evalLowRankContinuous X S V x v = ∑ j : κ, factorKContinuous X S j x * V j v := by
  simp only [evalLowRankContinuous, factorKContinuous, Finset.sum_mul]
  exact Finset.sum_comm

/-- Factorization $f_h(x, v) = \sum_i X_i(x) L_i(v)$ (Section 2.3). -/
theorem evalLowRankContinuous_eq_sum_factorL {α β ι κ R : Type*} [Fintype ι] [Fintype κ]
    [CommSemiring R] (X : ι → α → R) (S : Matrix ι κ R) (V : κ → β → R) (x : α) (v : β) :
    evalLowRankContinuous X S V x v = ∑ i : ι, X i x * factorLContinuous V S i v := by
  simp only [evalLowRankContinuous, factorLContinuous, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Entrywise matrix inequality $A \preceq B$ (`∀ i j, A i j ≤ B i j`). -/
@[nolint defsWithUnderscore]
def EntrywiseLe {m n α : Type*} [LE α] (A B : Matrix m n α) : Prop :=
  ∀ i j, A i j ≤ B i j

lemma entrywiseLe_def {m n α : Type*} [LE α] (A B : Matrix m n α) :
    EntrywiseLe A B = ∀ i j, A i j ≤ B i j := by rfl

@[simp, grind =] lemma entrywiseLe_iff {m n α : Type*} [LE α] {A B : Matrix m n α} :
    EntrywiseLe A B ↔ ∀ i j, A i j ≤ B i j := by exact Iff.rfl

/-- Entrywise matrix nonnegativity $A \succeq \mathbf{0}$ (`∀ i j, 0 ≤ A i j`). -/
@[nolint defsWithUnderscore]
def EntrywiseNonneg {m n α : Type*} [Zero α] [LE α] (A : Matrix m n α) : Prop :=
  ∀ i j, 0 ≤ A i j

lemma entrywiseNonneg_def {m n α : Type*} [Zero α] [LE α] (A : Matrix m n α) :
    EntrywiseNonneg A = ∀ i j, 0 ≤ A i j := by rfl

@[simp, grind =] lemma entrywiseNonneg_iff {m n α : Type*} [Zero α] [LE α] {A : Matrix m n α} :
    EntrywiseNonneg A ↔ ∀ i j, 0 ≤ A i j := by exact Iff.rfl

/-- Equivalence between $A + B \succeq \mathbf{0}$ and $-B \preceq A$ (Eqs. (3.1), (4.1)). -/
theorem entrywiseNonneg_add_iff_neg_le {m n α : Type*} [AddCommGroup α] [LE α]
    [AddRightMono α] [AddLeftMono α] (A B : Matrix m n α) :
    EntrywiseNonneg (A + B) ↔ EntrywiseLe (-B) A := by
  simp only [entrywiseNonneg_iff, entrywiseLe_iff, Matrix.add_apply, Matrix.neg_apply]
  refine forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
  constructor
  · intro h
    have := sub_le_iff_le_add.mpr (by simpa [add_comm] using h)
    simpa [sub_eq_add_neg] using this
  · intro h
    have := add_le_add_right h (B i j)
    simpa [add_comm] using this

/-- Orthonormal-column predicate $\mathbf{Q}^\top \mathbf{Q} = \mathbf{I}_r$ (Section 2.3). -/
@[nolint defsWithUnderscore]
def HasOrthonormalCols {m r R : Type*} [Fintype m] [DecidableEq r] [Mul R] [AddCommMonoid R]
    [One R] [Zero R] (Q : Matrix m r R) : Prop :=
  Qᵀ * Q = 1

lemma hasOrthonormalCols_def {m r R : Type*} [Fintype m] [DecidableEq r] [Mul R]
    [AddCommMonoid R] [One R] [Zero R] (Q : Matrix m r R) :
    HasOrthonormalCols Q = (Qᵀ * Q = 1) := by rfl

@[simp, grind =] lemma hasOrthonormalCols_iff {m r R : Type*} [Fintype m] [DecidableEq r]
    [Mul R] [AddCommMonoid R] [One R] [Zero R] {Q : Matrix m r R} :
    HasOrthonormalCols Q ↔ Qᵀ * Q = 1 := by exact Iff.rfl

/-- Reconstructed discrete distribution matrix $\mathbf{F} = \mathbf{X}\mathbf{S}\mathbf{V}^\top$
(Section 2.3). -/
@[nolint defsWithUnderscore]
def lowRankMatrix {nx nv rx rv R : Type*} [Fintype rx] [Fintype rv] [Mul R] [AddCommMonoid R]
    (X : Matrix nx rx R) (S : Matrix rx rv R) (V : Matrix nv rv R) : Matrix nx nv R :=
  X * S * Vᵀ

lemma lowRankMatrix_def {nx nv rx rv R : Type*} [Fintype rx] [Fintype rv] [Mul R] [AddCommMonoid R]
    (X : Matrix nx rx R) (S : Matrix rx rv R) (V : Matrix nv rv R) :
    lowRankMatrix X S V = X * S * Vᵀ := by rfl

/-- Discrete $K$-matrix $\mathbf{K} = \mathbf{X}\mathbf{S}$ (Section 2.3). -/
@[nolint defsWithUnderscore]
def factorK {nx rx rv R : Type*} [Fintype rx] [Mul R] [AddCommMonoid R]
    (X : Matrix nx rx R) (S : Matrix rx rv R) : Matrix nx rv R :=
  X * S

lemma factorK_def {nx rx rv R : Type*} [Fintype rx] [Mul R] [AddCommMonoid R]
    (X : Matrix nx rx R) (S : Matrix rx rv R) :
    factorK X S = X * S := by rfl

/-- Discrete $L$-matrix $\mathbf{L} = \mathbf{V}\mathbf{S}^\top$ (Section 2.3). -/
@[nolint defsWithUnderscore]
def factorL {nv rx rv R : Type*} [Fintype rv] [Mul R] [AddCommMonoid R]
    (V : Matrix nv rv R) (S : Matrix rx rv R) : Matrix nv rx R :=
  V * Sᵀ

lemma factorL_def {nv rx rv R : Type*} [Fintype rv] [Mul R] [AddCommMonoid R]
    (V : Matrix nv rv R) (S : Matrix rx rv R) :
    factorL V S = V * Sᵀ := by rfl

/-- Identity $\mathbf{F} = \mathbf{K}\mathbf{V}^\top$ (Section 2.3). -/
theorem lowRankMatrix_eq_factorK_mul {nx nv rx rv R : Type*} [Fintype rx] [Fintype rv]
    [Mul R] [AddCommMonoid R] (X : Matrix nx rx R) (S : Matrix rx rv R) (V : Matrix nv rv R) :
    lowRankMatrix X S V = factorK X S * Vᵀ := by rfl

/-- Identity $\mathbf{F} = \mathbf{X}\mathbf{L}^\top$ (Section 2.3). -/
theorem lowRankMatrix_eq_mul_factorL {nx nv rx rv R : Type*} [Fintype rx] [Fintype rv]
    [CommSemiring R] (X : Matrix nx rx R) (S : Matrix rx rv R) (V : Matrix nv rv R) :
    lowRankMatrix X S V = X * (factorL V S)ᵀ := by
  rw [lowRankMatrix, factorL, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Frobenius inner product $\langle A, B \rangle_F = \sum_{i,j} A_{ij} B_{ij}$. -/
@[nolint defsWithUnderscore]
def frobeniusInner {m n R : Type*} [Fintype m] [Fintype n] [Mul R] [AddCommMonoid R]
    (A B : Matrix m n R) : R :=
  ∑ i : m, ∑ j : n, A i j * B i j

lemma frobeniusInner_def {m n R : Type*} [Fintype m] [Fintype n] [Mul R] [AddCommMonoid R]
    (A B : Matrix m n R) :
    frobeniusInner A B = ∑ i : m, ∑ j : n, A i j * B i j := by rfl

/-- Trace expression $\langle A, B \rangle_F = \mathrm{tr}(A^\top B)$. -/
theorem frobeniusInner_eq_trace_transpose_mul {m n R : Type*} [Fintype m] [Fintype n]
    [AddCommMonoid R] [Mul R] (A B : Matrix m n R) :
    frobeniusInner A B = (Aᵀ * B).trace := by
  simp only [frobeniusInner, Matrix.trace, Matrix.diag, Matrix.mul_apply, transpose_apply]
  exact Finset.sum_comm

/-- Trace expression $\langle A, B \rangle_F = \mathrm{tr}(A B^\top)$. -/
theorem frobeniusInner_eq_trace_mul_transpose {m n R : Type*} [Fintype m] [Fintype n]
    [AddCommMonoid R] [Mul R] (A B : Matrix m n R) :
    frobeniusInner A B = (A * Bᵀ).trace := by
  simp only [frobeniusInner, Matrix.trace, Matrix.diag, Matrix.mul_apply, transpose_apply]

/-- Squared Frobenius norm identity $\|A\|_F^2 = \sum_{i,j} A_{ij}^2$ for real matrices. -/
theorem frobeniusNorm_sq_eq_sum {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt]
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Squared Frobenius norm identity $\|A\|_F^2 = \langle A, A \rangle_F$. -/
theorem frobeniusNorm_sq_eq_frobeniusInner {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = frobeniusInner A A := by
  rw [frobeniusNorm_sq_eq_sum, frobeniusInner_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Right multiplication by $\mathbf{V}^\top$ with $\mathbf{V}^\top \mathbf{V} = \mathbf{I}_r$
preserves the Frobenius norm: $\|\mathbf{M}\mathbf{V}^\top\|_F = \|\mathbf{M}\|_F$. -/
theorem frobeniusNorm_mul_transpose_of_hasOrthonormalCols {m n r : Type*} [Fintype m]
    [Fintype n] [Fintype r] [DecidableEq r] (M : Matrix m r ℝ) {V : Matrix n r ℝ}
    (hV : HasOrthonormalCols V) : ‖M * Vᵀ‖ = ‖M‖ := by
  have hsq : ‖M * Vᵀ‖ ^ 2 = ‖M‖ ^ 2 := by
    rw [frobeniusNorm_sq_eq_frobeniusInner, frobeniusInner_eq_trace_mul_transpose,
      frobeniusNorm_sq_eq_frobeniusInner, frobeniusInner_eq_trace_mul_transpose,
      Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc,
      Matrix.mul_assoc M Vᵀ V, hasOrthonormalCols_iff.mp hV, Matrix.mul_one]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Left multiplication by $\mathbf{X}$ with $\mathbf{X}^\top \mathbf{X} = \mathbf{I}_r$
preserves the Frobenius norm: $\|\mathbf{X}\mathbf{M}\|_F = \|\mathbf{M}\|_F$. -/
theorem frobeniusNorm_of_hasOrthonormalCols_mul {m n r : Type*} [Fintype m] [Fintype n]
    [Fintype r] [DecidableEq r] {X : Matrix m r ℝ} (hX : HasOrthonormalCols X)
    (M : Matrix r n ℝ) : ‖X * M‖ = ‖M‖ := by
  have hsq : ‖X * M‖ ^ 2 = ‖M‖ ^ 2 := by
    rw [frobeniusNorm_sq_eq_frobeniusInner, frobeniusInner_eq_trace_transpose_mul,
      frobeniusNorm_sq_eq_frobeniusInner, frobeniusInner_eq_trace_transpose_mul,
      Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Mᵀ Xᵀ X,
      hasOrthonormalCols_iff.mp hX, Matrix.mul_one]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Frobenius norm preservation for low-rank factorization $\mathbf{F} = \mathbf{X}\mathbf{S}
\mathbf{V}^\top$: when $\mathbf{X}$ and $\mathbf{V}$ have orthonormal columns,
$\|\mathbf{F}\|_F = \|\mathbf{S}\|_F$. -/
theorem frobeniusNorm_lowRankMatrix_eq {nx nv rx rv : Type*} [Fintype nx] [Fintype nv]
    [Fintype rx] [Fintype rv] [DecidableEq rx] [DecidableEq rv] {X : Matrix nx rx ℝ}
    {V : Matrix nv rv ℝ} (hX : HasOrthonormalCols X) (hV : HasOrthonormalCols V)
    (S : Matrix rx rv ℝ) : ‖lowRankMatrix X S V‖ = ‖S‖ := by
  rw [lowRankMatrix, frobeniusNorm_mul_transpose_of_hasOrthonormalCols (X * S) hV,
    frobeniusNorm_of_hasOrthonormalCols_mul hX S]

/-- Frobenius norm of an orthonormal-column matrix $\mathbf{Q} \in \mathbb{R}^{m \times r}$:
$\|\mathbf{Q}\|_F = \sqrt{r}$. -/
theorem frobeniusNorm_of_hasOrthonormalCols {m r : Type*} [Fintype m] [Fintype r]
    [DecidableEq r] {Q : Matrix m r ℝ} (hQ : HasOrthonormalCols Q) :
    ‖Q‖ = Real.sqrt (Fintype.card r : ℝ) := by
  have hsq : ‖Q‖ ^ 2 = (Fintype.card r : ℝ) := by
    rw [frobeniusNorm_sq_eq_frobeniusInner, frobeniusInner_eq_trace_transpose_mul,
      hasOrthonormalCols_iff.mp hQ, Matrix.trace_one, Fintype.card]
  rw [← Real.sqrt_sq (norm_nonneg Q), hsq]

end LowRankDecomp

/-! ### Tangent-Space Orthogonal Projector Splitting -/

section TangentProjector

/-- Orthogonal column projector $P_{\mathcal{X}}(\mathbf{Z}) = \mathbf{X}\mathbf{X}^\top\mathbf{Z}$
(Section 2.2). -/
@[nolint defsWithUnderscore]
def projX {nx nv r R : Type*} [Fintype nx] [Fintype r] [Mul R] [AddCommMonoid R]
    (X : Matrix nx r R) (Z : Matrix nx nv R) : Matrix nx nv R :=
  X * Xᵀ * Z

lemma projX_def {nx nv r R : Type*} [Fintype nx] [Fintype r] [Mul R] [AddCommMonoid R]
    (X : Matrix nx r R) (Z : Matrix nx nv R) :
    projX X Z = X * Xᵀ * Z := by rfl

/-- Orthogonal row projector $P_{\mathcal{V}}(\mathbf{Z}) = \mathbf{Z}\mathbf{V}\mathbf{V}^\top$
(Section 2.2). -/
@[nolint defsWithUnderscore]
def projV {nx nv r R : Type*} [Fintype nv] [Fintype r] [Mul R] [AddCommMonoid R]
    (V : Matrix nv r R) (Z : Matrix nx nv R) : Matrix nx nv R :=
  Z * V * Vᵀ

lemma projV_def {nx nv r R : Type*} [Fintype nv] [Fintype r] [Mul R] [AddCommMonoid R]
    (V : Matrix nv r R) (Z : Matrix nx nv R) :
    projV V Z = Z * V * Vᵀ := by rfl

/-- Tensor-product projector $P_{\mathcal{X}\mathcal{V}}(\mathbf{Z}) =
\mathbf{X}\mathbf{X}^\top \mathbf{Z}\mathbf{V}\mathbf{V}^\top$ (Section 2.2). -/
@[nolint defsWithUnderscore]
def projXV {nx nv rx rv R : Type*} [Fintype nx] [Fintype nv] [Fintype rx] [Fintype rv]
    [Mul R] [AddCommMonoid R] (X : Matrix nx rx R) (V : Matrix nv rv R) (Z : Matrix nx nv R) :
    Matrix nx nv R :=
  X * Xᵀ * Z * V * Vᵀ

lemma projXV_def {nx nv rx rv R : Type*} [Fintype nx] [Fintype nv] [Fintype rx] [Fintype rv]
    [Mul R] [AddCommMonoid R] (X : Matrix nx rx R) (V : Matrix nv rv R) (Z : Matrix nx nv R) :
    projXV X V Z = X * Xᵀ * Z * V * Vᵀ := by rfl

/-- Tangent-space projector splitting
$P_{\mathcal{T}_f\mathcal{M}}(\mathbf{Z}) = P_{\mathcal{V}}(\mathbf{Z}) -
P_{\mathcal{X}\mathcal{V}}(\mathbf{Z}) + P_{\mathcal{X}}(\mathbf{Z})$ (Section 2.2). -/
@[nolint defsWithUnderscore]
def tangentProjector {nx nv rx rv R : Type*} [Fintype nx] [Fintype nv] [Fintype rx]
    [Fintype rv] [Ring R] (X : Matrix nx rx R) (V : Matrix nv rv R) (Z : Matrix nx nv R) :
    Matrix nx nv R :=
  projV V Z - projXV X V Z + projX X Z

lemma tangentProjector_def {nx nv rx rv R : Type*} [Fintype nx] [Fintype nv] [Fintype rx]
    [Fintype rv] [Ring R] (X : Matrix nx rx R) (V : Matrix nv rv R) (Z : Matrix nx nv R) :
    tangentProjector X V Z = projV V Z - projXV X V Z + projX X Z := by rfl

/-- Idempotence of $P_{\mathcal{X}}$ when $\mathbf{X}^\top\mathbf{X} = \mathbf{I}_r$. -/
theorem projX_idem {nx nv r R : Type*} [Fintype nx] [Fintype r] [DecidableEq r] [Semiring R]
    {X : Matrix nx r R} (hX : HasOrthonormalCols X) (Z : Matrix nx nv R) :
    projX X (projX X Z) = projX X Z := by
  simp only [projX, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Xᵀ X, hasOrthonormalCols_iff.mp hX, Matrix.one_mul]

/-- Idempotence of $P_{\mathcal{V}}$ when $\mathbf{V}^\top\mathbf{V} = \mathbf{I}_r$. -/
theorem projV_idem {nx nv r R : Type*} [Fintype nv] [Fintype r] [DecidableEq r] [Semiring R]
    {V : Matrix nv r R} (hV : HasOrthonormalCols V) (Z : Matrix nx nv R) :
    projV V (projV V Z) = projV V Z := by
  simp only [projV, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Vᵀ V, hasOrthonormalCols_iff.mp hV, Matrix.one_mul]

/-- Idempotence of the tangent-space projector $P_{\mathcal{T}_f\mathcal{M}}^2 =
P_{\mathcal{T}_f\mathcal{M}}$ (Section 2.2). -/
theorem tangentProjector_idempotent {nx nv rx rv R : Type*} [Fintype nx] [Fintype nv]
    [Fintype rx] [Fintype rv] [DecidableEq rx] [DecidableEq rv] [Ring R]
    {X : Matrix nx rx R} {V : Matrix nv rv R}
    (hX : HasOrthonormalCols X) (hV : HasOrthonormalCols V) (Z : Matrix nx nv R) :
    tangentProjector X V (tangentProjector X V Z) = tangentProjector X V Z := by
  have hXV_eq : projXV X V Z = projX X (projV V Z) := by
    simp only [projXV, projX, projV, Matrix.mul_assoc]
  have hXV_eq' : projXV X V Z = projV V (projX X Z) := by
    simp only [projXV, projX, projV, Matrix.mul_assoc]
  have h1 : projV V (projV V Z) = projV V Z := projV_idem hV Z
  have h2 : projV V (projXV X V Z) = projXV X V Z := by
    rw [hXV_eq', projV_idem hV]
  have h3 : projV V (projX X Z) = projXV X V Z := hXV_eq'.symm
  have h4 : projXV X V (projV V Z) = projXV X V Z := by
    calc projXV X V (projV V Z) = projX X (projV V (projV V Z)) := by
          simp only [projXV, projX, projV, Matrix.mul_assoc]
      _ = projX X (projV V Z) := by rw [projV_idem hV]
      _ = projXV X V Z := hXV_eq.symm
  have h5 : projXV X V (projXV X V Z) = projXV X V Z := by
    calc projXV X V (projXV X V Z) = projX X (projXV X V (projV V Z)) := by
          simp only [projXV, projX, projV, Matrix.mul_assoc]
      _ = projX X (projXV X V Z) := by rw [h4]
      _ = projXV X V Z := by rw [hXV_eq, projX_idem hX]
  have h6 : projXV X V (projX X Z) = projXV X V Z := by
    calc projXV X V (projX X Z) = projV V (projX X (projX X Z)) := by
          simp only [projXV, projX, projV, Matrix.mul_assoc]
      _ = projV V (projX X Z) := by rw [projX_idem hX]
      _ = projXV X V Z := hXV_eq'.symm
  have h7 : projX X (projV V Z) = projXV X V Z := hXV_eq.symm
  have h8 : projX X (projXV X V Z) = projXV X V Z := by
    rw [hXV_eq, projX_idem hX]
  have h9 : projX X (projX X Z) = projX X Z := projX_idem hX Z
  have hV_lin : projV V (tangentProjector X V Z) =
      projV V (projV V Z) - projV V (projXV X V Z) + projV V (projX X Z) := by
    simp only [tangentProjector, projV, Matrix.sub_mul, Matrix.add_mul]
  have hXV_lin : projXV X V (tangentProjector X V Z) =
      projXV X V (projV V Z) - projXV X V (projXV X V Z) + projXV X V (projX X Z) := by
    simp only [tangentProjector, projXV, Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul,
      Matrix.add_mul]
  have hX_lin : projX X (tangentProjector X V Z) =
      projX X (projV V Z) - projX X (projXV X V Z) + projX X (projX X Z) := by
    simp only [tangentProjector, projX, Matrix.mul_sub, Matrix.mul_add]
  change projV V (tangentProjector X V Z) - projXV X V (tangentProjector X V Z) +
    projX X (tangentProjector X V Z) = tangentProjector X V Z
  rw [hV_lin, hXV_lin, hX_lin, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  simp only [tangentProjector]
  abel

/-- Symmetry (self-adjointness) of $P_{\mathcal{T}_f\mathcal{M}}$ under the Frobenius inner
product: $\langle P_{\mathcal{T}_f\mathcal{M}}(\mathbf{Z}_1), \mathbf{Z}_2 \rangle_F =
\langle \mathbf{Z}_1, P_{\mathcal{T}_f\mathcal{M}}(\mathbf{Z}_2) \rangle_F$. -/
theorem frobeniusInner_tangentProjector_left {nx nv rx rv R : Type*} [Fintype nx] [Fintype nv]
    [Fintype rx] [Fintype rv] [CommRing R] (X : Matrix nx rx R) (V : Matrix nv rv R)
    (Z₁ Z₂ : Matrix nx nv R) :
    frobeniusInner (tangentProjector X V Z₁) Z₂ = frobeniusInner Z₁ (tangentProjector X V Z₂) := by
  simp only [frobeniusInner_eq_trace_transpose_mul, tangentProjector, projV, projXV, projX,
    Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.trace_sub,
    Matrix.trace_add, Matrix.mul_assoc]
  have htV : (V * (Vᵀ * (Z₁ᵀ * Z₂))).trace = (Z₁ᵀ * (Z₂ * (V * Vᵀ))).trace := by
    calc (V * (Vᵀ * (Z₁ᵀ * Z₂))).trace = ((V * Vᵀ) * (Z₁ᵀ * Z₂)).trace := by
          simp only [Matrix.mul_assoc]
      _ = ((Z₁ᵀ * Z₂) * (V * Vᵀ)).trace := Matrix.trace_mul_comm _ _
      _ = (Z₁ᵀ * (Z₂ * (V * Vᵀ))).trace := by simp only [Matrix.mul_assoc]
  have htXV : (V * (Vᵀ * (Z₁ᵀ * (X * (Xᵀ * Z₂))))).trace =
      (Z₁ᵀ * (X * (Xᵀ * (Z₂ * (V * Vᵀ))))).trace := by
    calc (V * (Vᵀ * (Z₁ᵀ * (X * (Xᵀ * Z₂))))).trace
        = ((V * Vᵀ) * (Z₁ᵀ * (X * (Xᵀ * Z₂)))).trace := by simp only [Matrix.mul_assoc]
      _ = ((Z₁ᵀ * (X * (Xᵀ * Z₂))) * (V * Vᵀ)).trace := Matrix.trace_mul_comm _ _
      _ = (Z₁ᵀ * (X * (Xᵀ * (Z₂ * (V * Vᵀ))))).trace := by simp only [Matrix.mul_assoc]
  rw [htV, htXV]

/-- Characterization of the range of $P_{\mathcal{T}_f\mathcal{M}}$ as the rank-$r$ manifold
tangent space $\{\dot{\mathbf{X}}\mathbf{S}\mathbf{V}^\top +
\mathbf{X}\dot{\mathbf{S}}\mathbf{V}^\top + \mathbf{X}\mathbf{S}\dot{\mathbf{V}}^\top\}$
(Section 2.2). -/
theorem mem_range_tangentProjector_iff {nx nv r R : Type*} [Fintype nx] [Fintype nv]
    [Fintype r] [DecidableEq r] [CommRing R] {X : Matrix nx r R} {V : Matrix nv r R}
    {S : Matrix r r R} (hX : HasOrthonormalCols X) (hV : HasOrthonormalCols V)
    (hS : IsUnit S) (W : Matrix nx nv R) :
    (∃ Z : Matrix nx nv R, tangentProjector X V Z = W) ↔
      ∃ (dX : Matrix nx r R) (dS : Matrix r r R) (dV : Matrix nv r R),
        W = dX * S * Vᵀ + X * dS * Vᵀ + X * S * dVᵀ := by
  obtain ⟨uS, rfl⟩ := hS
  have hXT : Xᵀ * X = 1 := hasOrthonormalCols_iff.mp hX
  have hVT : Vᵀ * V = 1 := hasOrthonormalCols_iff.mp hV
  let Smat : Matrix r r R := uS
  let Sinv : Matrix r r R := ↑uS⁻¹
  have hinv_S : Sinv * Smat = 1 := Units.inv_mul uS
  have hS_inv : Smat * Sinv = 1 := Units.mul_inv uS
  constructor
  · rintro ⟨Z, rfl⟩
    refine ⟨(Z * V - X * (Xᵀ * Z * V)) * Sinv, 0, Zᵀ * X * Sinvᵀ, ?_⟩
    have h1 : ((Z * V - X * (Xᵀ * Z * V)) * Sinv) * Smat * Vᵀ =
        Z * (V * Vᵀ) - X * (Xᵀ * (Z * (V * Vᵀ))) := by
      calc ((Z * V - X * (Xᵀ * Z * V)) * Sinv) * Smat * Vᵀ
          = ((Z * V - X * (Xᵀ * Z * V)) * (Sinv * Smat)) * Vᵀ := by simp only [Matrix.mul_assoc]
        _ = Z * (V * Vᵀ) - X * (Xᵀ * (Z * (V * Vᵀ))) := by
            rw [hinv_S, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_assoc]
            simp only [Matrix.mul_assoc]
    have h2 : X * Smat * (Zᵀ * X * Sinvᵀ)ᵀ = X * (Xᵀ * Z) := by
      have ht : (Zᵀ * X * Sinvᵀ)ᵀ = Sinv * (Xᵀ * Z) := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.transpose_transpose]
      calc X * Smat * (Zᵀ * X * Sinvᵀ)ᵀ
          = X * ((Smat * Sinv) * (Xᵀ * Z)) := by rw [ht]; simp only [Matrix.mul_assoc]
        _ = X * (Xᵀ * Z) := by rw [hS_inv, Matrix.one_mul]
    change projV V Z - projXV X V Z + projX X Z =
      ((Z * V - X * (Xᵀ * Z * V)) * Sinv) * Smat * Vᵀ + X * 0 * Vᵀ +
        X * Smat * (Zᵀ * X * Sinvᵀ)ᵀ
    rw [h1, h2, Matrix.mul_zero, Matrix.zero_mul]
    simp only [projV, projXV, projX, Matrix.mul_assoc]
    abel
  · rintro ⟨dX, dS, dV, rfl⟩
    let Z₀ : Matrix nx nv R := dX * Smat * Vᵀ + X * dS * Vᵀ + X * Smat * dVᵀ
    refine ⟨Z₀, ?_⟩
    have hZ₀_V : Z₀ * V = dX * Smat + X * dS + X * (Smat * (dVᵀ * V)) := by
      calc Z₀ * V = dX * (Smat * (Vᵀ * V)) + X * (dS * (Vᵀ * V)) + X * (Smat * (dVᵀ * V)) := by
            simp only [Z₀, Matrix.add_mul, Matrix.mul_assoc]
        _ = dX * Smat + X * dS + X * (Smat * (dVᵀ * V)) := by
            rw [hVT, Matrix.mul_one, Matrix.mul_one]
    have hX_Z₀ : X * (Xᵀ * Z₀) =
        X * (Xᵀ * (dX * (Smat * Vᵀ))) + X * (dS * Vᵀ) + X * (Smat * dVᵀ) := by
      calc X * (Xᵀ * Z₀)
          = X * (Xᵀ * (dX * (Smat * Vᵀ))) + (X * (Xᵀ * X)) * (dS * Vᵀ) +
              (X * (Xᵀ * X)) * (Smat * dVᵀ) := by
            simp only [Z₀, Matrix.mul_add, Matrix.mul_assoc]
        _ = X * (Xᵀ * (dX * (Smat * Vᵀ))) + X * (dS * Vᵀ) + X * (Smat * dVᵀ) := by
            rw [hXT, Matrix.mul_one]
    have hXV_Z₀ : projXV X V Z₀ =
        X * (Xᵀ * (dX * (Smat * Vᵀ))) + X * (dS * Vᵀ) + X * (Smat * (dVᵀ * (V * Vᵀ))) := by
      calc projXV X V Z₀ = X * ((Xᵀ * (Z₀ * V)) * Vᵀ) := by
            simp only [projXV, Matrix.mul_assoc]
        _ = X * (((Xᵀ * dX) * Smat + (Xᵀ * X) * dS + (Xᵀ * X) * (Smat * (dVᵀ * V))) * Vᵀ) := by
            rw [hZ₀_V]; simp only [Matrix.mul_add, Matrix.mul_assoc]
        _ = X * (Xᵀ * (dX * (Smat * Vᵀ))) + X * (dS * Vᵀ) + X * (Smat * (dVᵀ * (V * Vᵀ))) := by
            rw [hXT, Matrix.one_mul, Matrix.one_mul, Matrix.add_mul, Matrix.add_mul,
              Matrix.mul_add, Matrix.mul_add]
            simp only [Matrix.mul_assoc]
    have hV_Z₀ : projV V Z₀ =
        dX * (Smat * Vᵀ) + X * (dS * Vᵀ) + X * (Smat * (dVᵀ * (V * Vᵀ))) := by
      change (Z₀ * V) * Vᵀ = _
      rw [hZ₀_V, Matrix.add_mul, Matrix.add_mul]
      simp only [Matrix.mul_assoc]
    have hX_Z₀' : projX X Z₀ =
        X * (Xᵀ * (dX * (Smat * Vᵀ))) + X * (dS * Vᵀ) + X * (Smat * dVᵀ) := by
      change X * Xᵀ * Z₀ = _
      simpa only [Matrix.mul_assoc] using hX_Z₀
    change projV V Z₀ - projXV X V Z₀ + projX X Z₀ = Z₀
    rw [hV_Z₀, hXV_Z₀, hX_Z₀']
    simp only [Z₀, Matrix.mul_assoc]
    abel

/-- Existence and uniqueness of the gauge-fixed tangent representation
$\mathbf{W} = \dot{\mathbf{X}}\mathbf{S}\mathbf{V}^\top +
\mathbf{X}\dot{\mathbf{S}}\mathbf{V}^\top + \mathbf{X}\mathbf{S}\dot{\mathbf{V}}^\top$
subject to the gauge conditions $\mathbf{X}^\top \dot{\mathbf{X}} = \mathbf{0}$ and
$\mathbf{V}^\top \dot{\mathbf{V}} = \mathbf{0}$ for any $\mathbf{W}$ in the range of
$P_{\mathcal{T}_f\mathcal{M}}$ (Section 2.2). -/
theorem existsUnique_gauge_tangent_decomp {nx nv r R : Type*} [Fintype nx] [Fintype nv]
    [Fintype r] [DecidableEq r] [CommRing R] {X : Matrix nx r R} {V : Matrix nv r R}
    {S : Matrix r r R} (hX : HasOrthonormalCols X) (hV : HasOrthonormalCols V)
    (hS : IsUnit S) {W : Matrix nx nv R} (hW : tangentProjector X V W = W) :
    ∃! t : Matrix nx r R × Matrix r r R × Matrix nv r R,
      W = t.1 * S * Vᵀ + X * t.2.1 * Vᵀ + X * S * t.2.2ᵀ ∧
      Xᵀ * t.1 = 0 ∧ Vᵀ * t.2.2 = 0 := by
  obtain ⟨uS, rfl⟩ := hS
  have hXT : Xᵀ * X = 1 := hasOrthonormalCols_iff.mp hX
  have hVT : Vᵀ * V = 1 := hasOrthonormalCols_iff.mp hV
  let Smat : Matrix r r R := uS
  let Sinv : Matrix r r R := ↑uS⁻¹
  have hS_inv : Smat * Sinv = 1 := Units.mul_inv uS
  have hinv_S : Sinv * Smat = 1 := Units.inv_mul uS
  have hST_invT : Smatᵀ * Sinvᵀ = 1 := by
    rw [← Matrix.transpose_mul, hinv_S, Matrix.transpose_one]
  let dX₀ : Matrix nx r R := (W * V - X * (Xᵀ * W * V)) * Sinv
  let dS₀ : Matrix r r R := Xᵀ * W * V
  let dV₀ : Matrix nv r R := (Wᵀ * X - V * (Vᵀ * Wᵀ * X)) * Sinvᵀ
  have hdX₀_gauge : Xᵀ * dX₀ = 0 := by
    calc Xᵀ * dX₀ = ((Xᵀ * (W * V) - (Xᵀ * X) * (Xᵀ * (W * V))) * Sinv) := by
          dsimp only [dX₀]
          rw [← Matrix.mul_assoc Xᵀ, Matrix.mul_sub, Matrix.mul_assoc Xᵀ X]
          simp only [Matrix.mul_assoc]
      _ = (Xᵀ * (W * V) - Xᵀ * (W * V)) * Sinv := by rw [hXT, Matrix.one_mul]
      _ = 0 := by rw [sub_self, Matrix.zero_mul]
  have hdV₀_gauge : Vᵀ * dV₀ = 0 := by
    calc Vᵀ * dV₀ = ((Vᵀ * (Wᵀ * X) - (Vᵀ * V) * (Vᵀ * (Wᵀ * X))) * Sinvᵀ) := by
          dsimp only [dV₀]
          rw [← Matrix.mul_assoc Vᵀ, Matrix.mul_sub, Matrix.mul_assoc Vᵀ V]
          simp only [Matrix.mul_assoc]
      _ = (Vᵀ * (Wᵀ * X) - Vᵀ * (Wᵀ * X)) * Sinvᵀ := by rw [hVT, Matrix.one_mul]
      _ = 0 := by rw [sub_self, Matrix.zero_mul]
  have hdecomp₀ : W = dX₀ * Smat * Vᵀ + X * dS₀ * Vᵀ + X * Smat * dV₀ᵀ := by
    have h1 : dX₀ * Smat * Vᵀ = W * (V * Vᵀ) - X * (Xᵀ * (W * (V * Vᵀ))) := by
      calc dX₀ * Smat * Vᵀ
          = ((W * V - X * (Xᵀ * W * V)) * (Sinv * Smat)) * Vᵀ := by
              simp only [dX₀, Matrix.mul_assoc]
        _ = W * (V * Vᵀ) - X * (Xᵀ * (W * (V * Vᵀ))) := by
              rw [hinv_S, Matrix.mul_one, Matrix.sub_mul]
              simp only [Matrix.mul_assoc]
    have h2 : X * Smat * dV₀ᵀ = X * (Xᵀ * W) - X * (Xᵀ * (W * (V * Vᵀ))) := by
      have hdV₀T : dV₀ᵀ = Sinv * (Xᵀ * W - Xᵀ * (W * (V * Vᵀ))) := by
        calc dV₀ᵀ = Sinv * (Wᵀ * X - V * (Vᵀ * Wᵀ * X))ᵀ := by
              rw [Matrix.transpose_mul, Matrix.transpose_transpose]
          _ = Sinv * (Xᵀ * W - Xᵀ * (W * (V * Vᵀ))) := by
              simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
                Matrix.mul_assoc]
      calc X * Smat * dV₀ᵀ
          = X * ((Smat * Sinv) * (Xᵀ * W - Xᵀ * (W * (V * Vᵀ)))) := by
              rw [hdV₀T]; simp only [Matrix.mul_assoc]
        _ = X * (Xᵀ * W) - X * (Xᵀ * (W * (V * Vᵀ))) := by
              rw [hS_inv, Matrix.one_mul, Matrix.mul_sub]
    have hproj : tangentProjector X V W =
        W * (V * Vᵀ) - X * (Xᵀ * (W * (V * Vᵀ))) + X * (Xᵀ * W) := by
      simp only [tangentProjector, projV, projXV, projX, Matrix.mul_assoc]
    calc W = tangentProjector X V W := hW.symm
      _ = W * (V * Vᵀ) - X * (Xᵀ * (W * (V * Vᵀ))) + X * (Xᵀ * W) := hproj
      _ = dX₀ * Smat * Vᵀ + X * dS₀ * Vᵀ + X * Smat * dV₀ᵀ := by
          rw [h1, h2]; simp only [dS₀, Matrix.mul_assoc]; abel
  refine ⟨(dX₀, dS₀, dV₀), ⟨hdecomp₀, hdX₀_gauge, hdV₀_gauge⟩, ?_⟩
  rintro ⟨dX, dS, dV⟩ ⟨heq, hgX, hgV⟩
  dsimp only at heq hgX hgV
  have hdVT : dVᵀ * V = 0 := by
    have := congrArg Matrix.transpose hgV
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] at this
    exact this
  have hdS_eq : dS = dS₀ := by
    calc dS = ((Xᵀ * dX) * (Smat * (Vᵀ * V)) + (Xᵀ * X) * (dS * (Vᵀ * V)) +
            (Xᵀ * X) * (Smat * (dVᵀ * V))) := by
          rw [hgX, hXT, hVT, hdVT]
          simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one,
            zero_add, add_zero]
      _ = Xᵀ * (dX * Smat * Vᵀ + X * dS * Vᵀ + X * Smat * dVᵀ) * V := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      _ = dS₀ := by rw [← heq]
  have hdX_eq : dX = dX₀ := by
    have hMV : W * V = dX * Smat + X * dS := by
      calc W * V = (dX * Smat * Vᵀ + X * dS * Vᵀ + X * Smat * dVᵀ) * V := by rw [← heq]
        _ = dX * (Smat * (Vᵀ * V)) + X * (dS * (Vᵀ * V)) + X * (Smat * (dVᵀ * V)) := by
            simp only [Matrix.add_mul, Matrix.mul_assoc]
        _ = dX * Smat + X * dS := by
            rw [hVT, hdVT]
            simp only [Matrix.mul_one, Matrix.mul_zero, add_zero]
    have hXMV : X * (Xᵀ * W * V) = X * dS := by
      calc X * (Xᵀ * W * V) = X * (Xᵀ * (W * V)) := by simp only [Matrix.mul_assoc]
        _ = X * ((Xᵀ * dX) * Smat + (Xᵀ * X) * dS) := by
            rw [hMV]; simp only [Matrix.mul_add, Matrix.mul_assoc]
        _ = X * dS := by rw [hgX, Matrix.zero_mul, zero_add, hXT, Matrix.one_mul]
    calc dX = dX * (Smat * Sinv) := by rw [hS_inv, Matrix.mul_one]
      _ = ((dX * Smat + X * dS) - X * dS) * Sinv := by
          rw [add_sub_cancel_right, Matrix.mul_assoc]
      _ = dX₀ := by rw [← hMV, ← hXMV]
  have hdV_eq : dV = dV₀ := by
    have hXTW : Xᵀ * W = dS * Vᵀ + Smat * dVᵀ := by
      calc Xᵀ * W = Xᵀ * (dX * Smat * Vᵀ + X * dS * Vᵀ + X * Smat * dVᵀ) := by rw [← heq]
        _ = (Xᵀ * dX) * (Smat * Vᵀ) + (Xᵀ * X) * (dS * Vᵀ) + (Xᵀ * X) * (Smat * dVᵀ) := by
            simp only [Matrix.mul_add, Matrix.mul_assoc]
        _ = dS * Vᵀ + Smat * dVᵀ := by
            rw [hgX, Matrix.zero_mul, zero_add, hXT, Matrix.one_mul, Matrix.one_mul]
    have hWTX : Wᵀ * X = V * dSᵀ + dV * Smatᵀ := by
      have := congrArg Matrix.transpose hXTW
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_add,
        Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul,
        Matrix.transpose_transpose] at this
      exact this
    have hVWTX : V * (Vᵀ * Wᵀ * X) = V * dSᵀ := by
      calc V * (Vᵀ * Wᵀ * X) = V * (Vᵀ * (Wᵀ * X)) := by simp only [Matrix.mul_assoc]
        _ = V * ((Vᵀ * V) * dSᵀ + (Vᵀ * dV) * Smatᵀ) := by
            rw [hWTX]; simp only [Matrix.mul_add, Matrix.mul_assoc]
        _ = V * dSᵀ := by rw [hVT, Matrix.one_mul, hgV, Matrix.zero_mul, add_zero]
    calc dV = dV * (Smatᵀ * Sinvᵀ) := by rw [hST_invT, Matrix.mul_one]
      _ = ((V * dSᵀ + dV * Smatᵀ) - V * dSᵀ) * Sinvᵀ := by
          rw [add_sub_cancel_left, Matrix.mul_assoc]
      _ = dV₀ := by rw [← hWTX, ← hVWTX]
  exact Prod.ext hdX_eq (Prod.ext hdS_eq hdV_eq)

end TangentProjector

/-! ### Rank-Adaptive SVD Truncation Error Identity -/

section RankAdaptiveSVD

/-- Tail sum of squared singular values $\sum_{j \ge r_1} \sigma_j^2$ (Algorithm 1 Step 7). -/
@[nolint defsWithUnderscore]
def svdTailNormSq {m : ℕ} (σ : Fin m → ℝ) (r₁ : ℕ) : ℝ :=
  ∑ j : Fin m, if r₁ ≤ j.val then σ j ^ 2 else 0

lemma svdTailNormSq_def {m : ℕ} (σ : Fin m → ℝ) (r₁ : ℕ) :
    svdTailNormSq σ r₁ = ∑ j : Fin m, if r₁ ≤ j.val then σ j ^ 2 else 0 := by rfl

/-- Squared Frobenius norm of a diagonal matrix $\mathrm{diag}(\sigma)$:
$\|\mathrm{diag}(\sigma)\|_F^2 = \sum_j \sigma_j^2$. -/
theorem frobeniusNorm_sq_diag {ι : Type*} [Fintype ι] [DecidableEq ι] (σ : ι → ℝ) :
    ‖Matrix.diagonal σ‖ ^ 2 = ∑ j : ι, σ j ^ 2 := by
  rw [Matrix.frobenius_norm_diagonal, PiLp.norm_eq_of_L2, Real.sq_sqrt]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  · exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Rank-$r_1$ truncated SVD approximation $\mathbf{P} \, \mathrm{diag}(\sigma_{< r_1}) \,
\mathbf{Q}^\top$ (Algorithm 1 Step 8). -/
@[nolint defsWithUnderscore]
def svdTruncatedMatrix {nx nv : Type*} {m : ℕ} (P : Matrix nx (Fin m) ℝ) (σ : Fin m → ℝ)
    (Q : Matrix nv (Fin m) ℝ) (r₁ : ℕ) : Matrix nx nv ℝ :=
  P * Matrix.diagonal (fun j : Fin m ↦ if j.val < r₁ then σ j else 0) * Qᵀ

lemma svdTruncatedMatrix_def {nx nv : Type*} {m : ℕ} (P : Matrix nx (Fin m) ℝ) (σ : Fin m → ℝ)
    (Q : Matrix nv (Fin m) ℝ) (r₁ : ℕ) :
    svdTruncatedMatrix P σ Q r₁ =
      P * Matrix.diagonal (fun j : Fin m ↦ if j.val < r₁ then σ j else 0) * Qᵀ := by rfl

/-- Exact Frobenius-norm squared truncation error identity for rank-adaptive SVD truncation:
$\|\mathbf{P}\mathrm{diag}(\sigma)\mathbf{Q}^\top -
\mathbf{P}\mathrm{diag}(\sigma_{<r_1})\mathbf{Q}^\top\|_F^2 = \sum_{j \ge r_1} \sigma_j^2$
(Algorithm 1 Steps 6–8). -/
theorem frobeniusNorm_svd_truncation_error_sq {nx nv : Type*} [Fintype nx] [Fintype nv]
    {m : ℕ} {P : Matrix nx (Fin m) ℝ} {Q : Matrix nv (Fin m) ℝ}
    (hP : HasOrthonormalCols P) (hQ : HasOrthonormalCols Q) (σ : Fin m → ℝ) (r₁ : ℕ) :
    ‖P * Matrix.diagonal σ * Qᵀ - svdTruncatedMatrix P σ Q r₁‖ ^ 2 = svdTailNormSq σ r₁ := by
  have hdiff : P * Matrix.diagonal σ * Qᵀ - svdTruncatedMatrix P σ Q r₁ =
      P * Matrix.diagonal (fun j : Fin m ↦ if r₁ ≤ j.val then σ j else 0) * Qᵀ := by
    ext i j
    simp only [svdTruncatedMatrix, Matrix.sub_apply, Matrix.mul_apply, Matrix.diagonal_apply]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← sub_mul]
    congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hlk : l = k
    · subst hlk
      by_cases hk : l.val < r₁
      · simp [hk, not_le.mpr hk]
      · simp [hk, le_of_not_gt hk]
    · simp [hlk]
  rw [hdiff, frobeniusNorm_mul_transpose_of_hasOrthonormalCols _ hQ,
    frobeniusNorm_of_hasOrthonormalCols_mul hP, frobeniusNorm_sq_diag, svdTailNormSq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

/-- Relative SVD truncation error bound $\|\overline{\mathbf{S}} - \overline{\mathbf{S}}_{r_1}\|_F
\le \varepsilon \|\overline{\mathbf{S}}\|_F$ from Algorithm 1 Step 7. -/
theorem frobeniusNorm_svd_truncation_le {nx nv : Type*} [Fintype nx] [Fintype nv]
    {m : ℕ} {P : Matrix nx (Fin m) ℝ} {Q : Matrix nv (Fin m) ℝ}
    (hP : HasOrthonormalCols P) (hQ : HasOrthonormalCols Q) (σ : Fin m → ℝ) (r₁ : ℕ) {ε : ℝ}
    (htol : Real.sqrt (svdTailNormSq σ r₁) ≤ ε * ‖Matrix.diagonal σ‖) :
    ‖P * Matrix.diagonal σ * Qᵀ - svdTruncatedMatrix P σ Q r₁‖ ≤
      ε * ‖P * Matrix.diagonal σ * Qᵀ‖ := by
  have hnorm : ‖P * Matrix.diagonal σ * Qᵀ - svdTruncatedMatrix P σ Q r₁‖ =
      Real.sqrt (svdTailNormSq σ r₁) := by
    rw [← Real.sqrt_sq (norm_nonneg _), frobeniusNorm_svd_truncation_error_sq hP hQ]
  have hS : ‖P * Matrix.diagonal σ * Qᵀ‖ = ‖Matrix.diagonal σ‖ := by
    rw [frobeniusNorm_mul_transpose_of_hasOrthonormalCols _ hQ,
      frobeniusNorm_of_hasOrthonormalCols_mul hP]
  rw [hnorm, hS]
  exact htol

end RankAdaptiveSVD

end Papers.arxiv_2606_31662
