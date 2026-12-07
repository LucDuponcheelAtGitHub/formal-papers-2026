module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ratan Bahadur Thapa, Ali Darijani, Jürgen
   Beyerer, Steffen Staab, "Compositional Boundaries for Density Fusion", arXiv:2606.05871 (v2),
   https://arxiv.org/abs/2606.05871, DOI: https://doi.org/10.1007/978-3-032-43514-9_9. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_05871.Defs
public import TauCeti.Probability.Distributions.Gaussian.Density
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.GroupTheory.Congruence.Defs
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Compression Congruences for Finite Gaussian Mixtures

Formalization of finite Gaussian-mixture densities on $\mathbb{R}^d$, exact closure under
normalized weighted linear pooling, the compression-congruence characterization for
order-invariant stepwise compressed fusion, positive congruence examples (identity and fixed
dictionary assignment), and the non-associativity counterexample for local top-1 pruning.

## Main declarations

- `GaussianComponent`, `GaussianParam`, `GaussianMixture`, `GaussianMixture.density`,
  `GaussianMixture.isPDF`: finite Gaussian-mixture representations on `EuclideanSpace ℝ (Fin d)`
  and proof that every finite mixture defines a probability density with respect to `volume`.
- `fuseGaussianMixtures`, `prop_gmm_exact_closure`: exact weighted linear fusion of finite
  Gaussian mixtures, component count bound $\sum_i m_i$, and exactness under positive weights and
  distinct `(mean, cov)` pairs.
- `GaussianComponentMeasure`, `totalMass`, `weightedGMMToMeasure`: commutative monoid of
  unnormalized Gaussian component measures $M = \sum_r \beta_r \delta_{(\mu_r, \Sigma_r)}$.
- `thm_compression_congruence`, `thm_compression_congruence_gmm`: equivalence between binary-tree
  order invariance of $M \odot_C N = C(M + N)$, incremental compatibility $C(C(M) + N) = C(M + N)$,
  and additive monoid congruence of the kernel relation $C(M) = C(N)$.
- `idCompression_safe`, `mapDomainCompression_safe`: verification of identity compression and
  fixed-dictionary compression.
- `top1Prune`, `ex_gmm_pruning_nonassociative`: one-dimensional top-1 component pruning with
  smaller-mean tie-breaking, proving idempotence, mass preservation, and non-associativity on
  $(1, \mathcal{N}(0, 1))$, $(1, \mathcal{N}(1, 1))$, $(1, \mathcal{N}(2, 1))$.

## Source correspondence

- `main.tex`, Section 5 (`sec:gmm`), Equations `(eq:gmm)`--`(eq:compressed-product)`, Proposition
  `\ref{prop:gmm-exact-closure}`, Theorem `\ref{thm:compression-congruence}`, and Example
  `\ref{ex:gmm-pruning-nonassociative}` (lines 611--730).
- `main.tex`, Appendix, Subsections `Proof of Proposition~\ref{prop:gmm-exact-closure}`,
  `Proof of Theorem~\ref{thm:compression-congruence}`, and `Verification of the pruning example`
  (lines 1132--1212).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_05871

open MeasureTheory

section FiniteGaussianMixtures

/-- A single weighted Gaussian component $\alpha \mathcal{N}(\cdot; \mu, \Sigma)$ on
$\mathbb{R}^d$ with $\alpha \ge 0$ and $\Sigma \succ 0$. -/
structure GaussianComponent (d : ℕ) where
  /-- Non-negative mixture weight $\alpha$. -/
  weight : ℝ
  /-- Mean vector $\mu \in \mathbb{R}^d$. -/
  mean : EuclideanSpace ℝ (Fin d)
  /-- Covariance matrix $\Sigma \in \mathbb{R}^{d \times d}$. -/
  cov : Matrix (Fin d) (Fin d) ℝ
  /-- Non-negativity of the mixture weight. -/
  hweight : 0 ≤ weight
  /-- Positive definiteness of the covariance matrix. -/
  hcov : cov.PosDef

/-- Parameter pair $\theta = (\mu, \Sigma)$ of a non-degenerate $d$-dimensional Gaussian. -/
abbrev GaussianParam (d : ℕ) :=
  EuclideanSpace ℝ (Fin d) × {S : Matrix (Fin d) (Fin d) ℝ // S.PosDef}

/-- Extract the Gaussian parameter pair $(\mu, \Sigma)$ from a weighted component. -/
def GaussianComponent.param {d : ℕ} (c : GaussianComponent d) : GaussianParam d :=
  ⟨c.mean, ⟨c.cov, c.hcov⟩⟩

/-- Definitional expansion of `GaussianComponent.param`. -/
theorem GaussianComponent.param_def {d : ℕ} (c : GaussianComponent d) :
    c.param = ⟨c.mean, ⟨c.cov, c.hcov⟩⟩ := by
  simp [GaussianComponent.param]

/-- First projection of `GaussianComponent.param`. -/
@[simp]
theorem GaussianComponent.fst_param {d : ℕ} (c : GaussianComponent d) :
    c.param.1 = c.mean := by
  simp [GaussianComponent.param]

/-- Covariance matrix underlying `GaussianComponent.param`. -/
@[simp]
theorem GaussianComponent.val_snd_param {d : ℕ} (c : GaussianComponent d) :
    c.param.2.1 = c.cov := by
  simp [GaussianComponent.param]

/-- A finite Gaussian-mixture representation $p(x) = \sum_{r=1}^m \alpha_r \mathcal{N}(x; \mu_r,
\Sigma_r)$ with $\alpha_r \ge 0$ and $\sum_{r=1}^m \alpha_r = 1$. -/
structure GaussianMixture (d : ℕ) where
  /-- Displayed Gaussian components. -/
  components : List (GaussianComponent d)
  /-- Normalization of component weights to `1`. -/
  hsum : (components.map (·.weight)).sum = 1

/-- Evaluate the density $p(x) = \sum_{r=1}^m \alpha_r \mathcal{N}(x; \mu_r, \Sigma_r)$ of a
finite Gaussian mixture at $x \in \mathbb{R}^d$. -/
noncomputable def GaussianMixture.density {d : ℕ} (g : GaussianMixture d)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (g.components.map fun c ↦
    c.weight * TauCeti.Probability.multivariateGaussianPDFReal c.mean c.cov x).sum

/-- Unapplied definitional expansion of `GaussianMixture.density`. -/
theorem GaussianMixture.density_def {d : ℕ} (g : GaussianMixture d) :
    g.density = fun x ↦ (g.components.map fun c ↦
      c.weight * TauCeti.Probability.multivariateGaussianPDFReal c.mean c.cov x).sum := by
  ext x
  simp [GaussianMixture.density]

/-- Pointwise evaluation formula for `GaussianMixture.density`. -/
@[simp]
theorem GaussianMixture.density_apply {d : ℕ} (g : GaussianMixture d)
    (x : EuclideanSpace ℝ (Fin d)) :
    g.density x = (g.components.map fun c ↦
      c.weight * TauCeti.Probability.multivariateGaussianPDFReal c.mean c.cov x).sum := by
  simp [GaussianMixture.density]

/-- Each multivariate Gaussian density with positive definite covariance is Bochner integrable
and integrates to `1` against Lebesgue measure `volume`. -/
private theorem integrable_and_integral_gaussianPDF {d : ℕ} (m : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    Integrable (TauCeti.Probability.multivariateGaussianPDFReal m S) volume ∧
      ∫ x, TauCeti.Probability.multivariateGaussianPDFReal m S x ∂volume = 1 := by
  let f := TauCeti.Probability.multivariateGaussianPDFReal m S
  have hf_meas : Measurable f := TauCeti.Probability.measurable_multivariateGaussianPDFReal m S
  have hf_nonneg : ∀ x, 0 ≤ f x := TauCeti.Probability.multivariateGaussianPDFReal_nonneg m S
  have hwith : ProbabilityTheory.multivariateGaussian m S =
      volume.withDensity (fun x ↦ ENNReal.ofReal (f x)) := by
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS m,
      TauCeti.Probability.multivariateGaussianPDF_def]
  have hlint : ∫⁻ x, ENNReal.ofReal (f x) ∂volume = 1 := by
    have huniv : (ProbabilityTheory.multivariateGaussian m S) Set.univ = 1 := measure_univ
    rw [hwith, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at huniv
    exact huniv
  have hfin : HasFiniteIntegral f volume :=
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hf_nonneg)).mpr
      (by rw [hlint]; exact ENNReal.one_lt_top)
  have hint : Integrable f volume := ⟨hf_meas.aestronglyMeasurable, hfin⟩
  have h_ofReal : ENNReal.ofReal (∫ x, f x ∂volume) = ENNReal.ofReal 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hf_nonneg), hlint,
      ENNReal.ofReal_one]
  have hnonneg_int : 0 ≤ ∫ x, f x ∂volume :=
    integral_nonneg hf_nonneg
  exact ⟨hint, (ENNReal.ofReal_eq_ofReal_iff hnonneg_int zero_le_one).mp h_ofReal⟩

/-- Measurability, non-negativity, integrability, and integral formula for any list of Gaussian
components. -/
private theorem componentList_density_props {d : ℕ} (cs : List (GaussianComponent d)) :
    Measurable (fun x ↦ (cs.map fun c ↦
      c.weight * TauCeti.Probability.multivariateGaussianPDFReal c.mean c.cov x).sum) ∧
    (∀ x, 0 ≤ (cs.map fun c ↦
      c.weight * TauCeti.Probability.multivariateGaussianPDFReal c.mean c.cov x).sum) ∧
    Integrable (fun x ↦ (cs.map fun c ↦
      c.weight * TauCeti.Probability.multivariateGaussianPDFReal c.mean c.cov x).sum) volume ∧
    ∫ x, (cs.map fun c ↦
      c.weight * TauCeti.Probability.multivariateGaussianPDFReal c.mean c.cov x).sum ∂volume =
      (cs.map (·.weight)).sum := by
  induction cs with
  | nil =>
    refine ⟨measurable_const, fun _ ↦ le_rfl, integrable_zero _ _ _, by simp⟩
  | cons c rest ih =>
    rcases ih with ⟨ih_meas, ih_nonneg, ih_int, ih_val⟩
    rcases integrable_and_integral_gaussianPDF c.mean c.hcov with ⟨hc_int, hc_val⟩
    have hc_meas : Measurable (fun x ↦
        c.weight * TauCeti.Probability.multivariateGaussianPDFReal c.mean c.cov x) :=
      measurable_const.mul (TauCeti.Probability.measurable_multivariateGaussianPDFReal c.mean c.cov)
    have hc_nonneg : ∀ x, 0 ≤
        c.weight * TauCeti.Probability.multivariateGaussianPDFReal c.mean c.cov x := fun x ↦
      mul_nonneg c.hweight (TauCeti.Probability.multivariateGaussianPDFReal_nonneg c.mean c.cov x)
    simp only [List.map_cons, List.sum_cons]
    refine ⟨hc_meas.add ih_meas, fun x ↦ add_nonneg (hc_nonneg x) (ih_nonneg x),
      (hc_int.const_mul c.weight).add ih_int, ?_⟩
    rw [integral_add (hc_int.const_mul c.weight) ih_int, integral_const_mul, hc_val, mul_one,
      ih_val]

/-- Every finite Gaussian mixture defines a probability density function with respect to Lebesgue
measure `volume`. -/
theorem GaussianMixture.isPDF {d : ℕ} (g : GaussianMixture d) : IsPDF volume g.density := by
  rw [isPDF_iff]
  rcases componentList_density_props g.components with ⟨hmeas, hnonneg, _, hint_val⟩
  exact ⟨hmeas.aestronglyMeasurable, Filter.Eventually.of_forall hnonneg,
    hint_val.trans g.hsum⟩

end FiniteGaussianMixtures

section ExactClosure

/-- Helper: mapping a function over a non-empty list yields a non-empty list. -/
private theorem map_ne_nil_of_ne_nil {α β : Type*} (f : α → β) {l : List α} (hl : l ≠ []) :
    l.map f ≠ [] := by
  cases l with
  | nil => exact absurd rfl hl
  | cons _ _ => simp

/-- Helper: total weight of a non-empty list of positively weighted mixtures is strictly
positive. -/
private theorem sum_weights_pos {d : ℕ}
    (inputs : List ({w : ℝ // 0 < w} × GaussianMixture d)) (hne : inputs ≠ []) :
    0 < (inputs.map fun wp ↦ wp.1.1).sum := by
  refine List.sum_pos _ ?_ (map_ne_nil_of_ne_nil _ hne)
  intro u hu
  rcases List.mem_map.mp hu with ⟨wp', _, rfl⟩
  exact wp'.1.2

/-- Exact normalized weighted fusion $p_{\mathrm{fused}}(x) = \sum_i \sum_{r=1}^{m_i}
\frac{w_i \alpha_{ir}}{\sum_j w_j} \mathcal{N}(x; \mu_{ir}, \Sigma_{ir})$ of a non-empty list
of positively weighted finite Gaussian mixtures (`prop:gmm-exact-closure`). -/
noncomputable def fuseGaussianMixtures {d : ℕ}
    (inputs : List ({w : ℝ // 0 < w} × GaussianMixture d)) (hne : inputs ≠ []) :
    GaussianMixture d where
  components :=
    let totalW : ℝ := (inputs.map fun wp ↦ wp.1.1).sum
    inputs.flatMap fun wp ↦
      wp.2.components.map fun c ↦
        { weight := wp.1.1 * c.weight / totalW
          mean := c.mean
          cov := c.cov
          hweight := div_nonneg (mul_nonneg wp.1.2.le c.hweight) (sum_weights_pos inputs hne).le
          hcov := c.hcov }
  hsum := by
    let totalW : ℝ := (inputs.map fun wp ↦ wp.1.1).sum
    have htot : 0 < totalW := sum_weights_pos inputs hne
    have hflat : ∀ (W : ℝ) (hW : 0 ≤ W)
        (ls : List ({w : ℝ // 0 < w} × GaussianMixture d)),
        ((ls.flatMap fun wp ↦ wp.2.components.map fun c ↦
            ({ weight := wp.1.1 * c.weight / W
               mean := c.mean
               cov := c.cov
               hweight := div_nonneg (mul_nonneg wp.1.2.le c.hweight) hW
               hcov := c.hcov } : GaussianComponent d)).map (·.weight)).sum =
          (ls.map fun wp ↦ wp.1.1 * (wp.2.components.map (·.weight)).sum / W).sum := by
      intro W hW ls
      induction ls with
      | nil => simp
      | cons wp rest ih =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
          List.sum_cons, List.map_map]
        have hcomp :
            (wp.2.components.map (Function.comp (·.weight) fun c ↦
              ({ weight := wp.1.1 * c.weight / W
                 mean := c.mean
                 cov := c.cov
                 hweight := div_nonneg (mul_nonneg wp.1.2.le c.hweight) hW
                 hcov := c.hcov } : GaussianComponent d))).sum =
              wp.1.1 * (wp.2.components.map (·.weight)).sum / W := by
          induction wp.2.components with
          | nil => simp
          | cons c cs ihc =>
            simp only [List.map_cons, Function.comp_apply, List.sum_cons]
            rw [ihc]
            ring
        rw [hcomp, ih]
    rw [hflat totalW htot.le inputs]
    have hnum : (inputs.map fun wp ↦ wp.1.1 * (wp.2.components.map (·.weight)).sum / totalW).sum =
        totalW / totalW := by
      have h1 : (inputs.map fun wp ↦ wp.1.1 * (wp.2.components.map (·.weight)).sum / totalW).sum =
          (inputs.map fun wp ↦ wp.1.1 / totalW).sum := by
        congr 1
        refine List.map_congr_left fun wp _ ↦ ?_
        rw [wp.2.hsum, mul_one]
      have hdiv : ∀ (W : ℝ) (ls : List ({w : ℝ // 0 < w} × GaussianMixture d)),
          (ls.map fun wp ↦ wp.1.1 / W).sum = (ls.map fun wp ↦ wp.1.1).sum / W := by
        intro W ls
        induction ls with
        | nil => simp
        | cons wp rest ih =>
          simp only [List.map_cons, List.sum_cons]
          rw [ih]
          ring
      rw [h1, hdiv totalW inputs]
    rw [hnum, div_self htot.ne']

/-- Proposition `prop:gmm-exact-closure`:
1. `fuseGaussianMixtures inputs hne` evaluates at every $x \in \mathbb{R}^d$ to the normalized
   linear pool $(\sum_j w_j)^{-1} \sum_i w_i p_i(x)$.
2. Its concatenated representation has $\sum_i m_i$ displayed components.
3. If every input component has strictly positive weight and no two displayed components across
   all inputs share the same `(mean, cov)` pair, then every component in the fused mixture has
   strictly positive weight and all `(mean, cov)` pairs remain pairwise distinct. -/
theorem prop_gmm_exact_closure {d : ℕ}
    (inputs : List ({w : ℝ // 0 < w} × GaussianMixture d)) (hne : inputs ≠ []) :
    (∀ x : EuclideanSpace ℝ (Fin d),
      (fuseGaussianMixtures inputs hne).density x =
        ((inputs.map fun wp ↦ wp.1.1).sum)⁻¹ *
          (inputs.map fun wp ↦ wp.1.1 * wp.2.density x).sum) ∧
    (fuseGaussianMixtures inputs hne).components.length =
      (inputs.map fun wp ↦ wp.2.components.length).sum ∧
    ((∀ wp ∈ inputs, ∀ c ∈ wp.2.components, 0 < c.weight) →
      (inputs.flatMap fun wp ↦ wp.2.components.map fun c ↦ (c.mean, c.cov)).Nodup →
      (∀ c ∈ (fuseGaussianMixtures inputs hne).components, 0 < c.weight) ∧
        ((fuseGaussianMixtures inputs hne).components.map fun c ↦ (c.mean, c.cov)).Nodup) := by
  let totalW : ℝ := (inputs.map fun wp ↦ wp.1.1).sum
  have htot : 0 < totalW := sum_weights_pos inputs hne
  refine ⟨?_, ?_, ?_⟩
  · intro x
    simp only [GaussianMixture.density_apply, fuseGaussianMixtures]
    have hsum_gen : ∀ (W : ℝ) (hW : 0 ≤ W)
        (ls : List ({w : ℝ // 0 < w} × GaussianMixture d)),
        ((ls.flatMap fun wp ↦ wp.2.components.map fun c ↦
            ({ weight := wp.1.1 * c.weight / W
               mean := c.mean
               cov := c.cov
               hweight := div_nonneg (mul_nonneg wp.1.2.le c.hweight) hW
               hcov := c.hcov } : GaussianComponent d)).map fun c ↦
            c.weight * TauCeti.Probability.multivariateGaussianPDFReal c.mean c.cov x).sum =
          W⁻¹ * (ls.map fun wp ↦ wp.1.1 *
            (wp.2.components.map fun c ↦
              c.weight *
                TauCeti.Probability.multivariateGaussianPDFReal c.mean c.cov x).sum).sum := by
      intro W hW ls
      induction ls with
      | nil => simp
      | cons wp rest ih =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
          List.sum_cons, List.map_map]
        have hcomp :
            (wp.2.components.map (Function.comp
              (fun c : GaussianComponent d ↦
                c.weight * TauCeti.Probability.multivariateGaussianPDFReal c.mean c.cov x)
              (fun c ↦
                ({ weight := wp.1.1 * c.weight / W
                   mean := c.mean
                   cov := c.cov
                   hweight := div_nonneg (mul_nonneg wp.1.2.le c.hweight) hW
                   hcov := c.hcov } : GaussianComponent d)))).sum =
              W⁻¹ * (wp.1.1 * (wp.2.components.map fun c ↦
                c.weight *
                  TauCeti.Probability.multivariateGaussianPDFReal c.mean c.cov x).sum) := by
          induction wp.2.components with
          | nil => simp
          | cons c cs ihc =>
            simp only [List.map_cons, Function.comp_apply, List.sum_cons]
            rw [ihc]
            ring
        rw [hcomp, ih]
        ring
    exact hsum_gen totalW htot.le inputs
  · simp only [fuseGaussianMixtures]
    have hlen_gen : ∀ (W : ℝ) (hW : 0 ≤ W)
        (ls : List ({w : ℝ // 0 < w} × GaussianMixture d)),
        (ls.flatMap fun wp ↦ wp.2.components.map fun c ↦
            ({ weight := wp.1.1 * c.weight / W
               mean := c.mean
               cov := c.cov
               hweight := div_nonneg (mul_nonneg wp.1.2.le c.hweight) hW
               hcov := c.hcov } : GaussianComponent d)).length =
          (ls.map fun wp ↦ wp.2.components.length).sum := by
      intro W hW ls
      induction ls with
      | nil => simp
      | cons wp rest ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.map_cons,
          List.sum_cons]
        rw [ih]
    exact hlen_gen totalW htot.le inputs
  · intro hpos hnodup
    refine ⟨?_, ?_⟩
    · intro c hc
      simp only [fuseGaussianMixtures, List.mem_flatMap, List.mem_map] at hc
      rcases hc with ⟨wp, hwp, c₀, hc₀, rfl⟩
      exact div_pos (mul_pos wp.1.2 (hpos wp hwp c₀ hc₀)) htot
    · have hmap_gen : ∀ (W : ℝ) (hW : 0 ≤ W)
          (ls : List ({w : ℝ // 0 < w} × GaussianMixture d)),
          ((ls.flatMap fun wp ↦ wp.2.components.map fun c ↦
              ({ weight := wp.1.1 * c.weight / W
                 mean := c.mean
                 cov := c.cov
                 hweight := div_nonneg (mul_nonneg wp.1.2.le c.hweight) hW
                 hcov := c.hcov } : GaussianComponent d)).map fun c ↦ (c.mean, c.cov)) =
            ls.flatMap fun wp ↦ wp.2.components.map fun c ↦ (c.mean, c.cov) := by
        intro W hW ls
        induction ls with
        | nil => simp
        | cons wp rest ih =>
          simp only [List.flatMap_cons, List.map_append, List.map_map]
          rw [ih]
          rfl
      simp only [fuseGaussianMixtures]
      rw [hmap_gen totalW htot.le inputs]
      exact hnodup

end ExactClosure

section CompressionCongruence

/-- Commutative monoid $\mathcal{M}$ of unnormalized finite Gaussian component measures
$M = \sum_{r=1}^m \beta_r \delta_{(\mu_r, \Sigma_r)}$ with $\beta_r \ge 0$
(`eq:component-measure`). -/
abbrev GaussianComponentMeasure (d : ℕ) :=
  GaussianParam d →₀ NNReal

/-- Total unnormalized mass $W(M) = \sum_r \beta_r$ of a component measure. -/
def totalMass {d : ℕ} (M : GaussianComponentMeasure d) : ℝ :=
  M.sum fun _ β ↦ (β : ℝ)

/-- Definitional expansion of `totalMass`. -/
theorem totalMass_def {d : ℕ} (M : GaussianComponentMeasure d) :
    totalMass M = M.sum fun _ β ↦ (β : ℝ) := by
  simp [totalMass]

/-- Total mass of the zero component measure is `0`. -/
@[simp]
theorem totalMass_zero {d : ℕ} :
    totalMass (0 : GaussianComponentMeasure d) = 0 := by
  simp [totalMass]

/-- Total mass of a single weighted Dirac component measure. -/
@[simp]
theorem totalMass_single {d : ℕ} (θ : GaussianParam d) (β : NNReal) :
    totalMass (Finsupp.single θ β) = (β : ℝ) := by
  rw [totalMass_def, Finsupp.sum_single_index rfl]

/-- Total mass is additive on unnormalized component measures. -/
theorem totalMass_add {d : ℕ} (M N : GaussianComponentMeasure d) :
    totalMass (M + N) = totalMass M + totalMass N := by
  rw [totalMass_def, totalMass_def, totalMass_def]
  exact Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ NNReal.coe_add _ _)

/-- Map associating to a positively weighted finite Gaussian mixture $(w, p)$ its unnormalized
component measure $M_{(w, p)} = \sum_r (w \alpha_r) \delta_{(\mu_r, \Sigma_r)}$. -/
noncomputable def weightedGMMToMeasure {d : ℕ} (w : {w : ℝ // 0 < w}) (g : GaussianMixture d) :
    GaussianComponentMeasure d :=
  (g.components.map fun c ↦
    Finsupp.single c.param (NNReal.mk (w.1 * c.weight) (mul_nonneg w.2.le c.hweight))).sum

/-- Definitional expansion of `weightedGMMToMeasure`. -/
theorem weightedGMMToMeasure_def {d : ℕ} (w : {w : ℝ // 0 < w}) (g : GaussianMixture d) :
    weightedGMMToMeasure w g =
      (g.components.map fun c ↦
        Finsupp.single c.param (NNReal.mk (w.1 * c.weight) (mul_nonneg w.2.le c.hweight))).sum := by
  simp [weightedGMMToMeasure]

/-- The total mass of $M_{(w, p)}$ equals the state weight $w$. -/
theorem totalMass_weightedGMMToMeasure {d : ℕ} (w : {w : ℝ // 0 < w}) (g : GaussianMixture d) :
    totalMass (weightedGMMToMeasure w g) = w.1 := by
  rw [weightedGMMToMeasure_def]
  have hlist : ∀ cs : List (GaussianComponent d),
      totalMass ((cs.map fun c ↦
        Finsupp.single c.param (NNReal.mk (w.1 * c.weight) (mul_nonneg w.2.le c.hweight))).sum) =
        w.1 * (cs.map (·.weight)).sum := by
    intro cs
    induction cs with
    | nil => simp
    | cons c rest ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [totalMass_add, totalMass_single, ih]
      simp only [NNReal.coe_mk]
      ring
  rw [hlist, g.hsum, mul_one]

/-- Helper for `thm_compression_congruence`: incremental compatibility implies every binary
aggregation tree evaluates to `C` applied to the sum of its leaves. -/
private theorem eval_compressed_eq_of_incremental {M : Type*} [AddCommMonoid M]
    (C : M → M) (hinc : ∀ a b : M, C (C a + b) = C (a + b)) :
    ∀ (T : AggTree M), 2 ≤ T.leaves.length → T.eval (fun a b ↦ C (a + b)) = C T.leaves.sum
  | .leaf _, hlen => by simp at hlen
  | .node l r, _ => by
    have hinc_right : ∀ a b : M, C (a + C b) = C (a + b) := fun a b ↦ by
      rw [add_comm a (C b), hinc b a, add_comm]
    have hinc_both : ∀ a b : M, C (C a + C b) = C (a + b) := fun a b ↦ by
      rw [hinc a (C b), hinc_right a b]
    cases l with
    | leaf a =>
      cases r with
      | leaf b => simp
      | node r₁ r₂ =>
        have hr_len : 2 ≤ (AggTree.node r₁ r₂).leaves.length := by
          have hl1 : 1 ≤ r₁.leaves.length := List.length_pos_of_ne_nil (AggTree.leaves_ne_nil r₁)
          have hl2 : 1 ≤ r₂.leaves.length := List.length_pos_of_ne_nil (AggTree.leaves_ne_nil r₂)
          simp only [AggTree.leaves_node, List.length_append]
          omega
        rw [AggTree.eval_node, AggTree.eval_leaf,
          eval_compressed_eq_of_incremental C hinc (.node r₁ r₂) hr_len, hinc_right]
        simp [List.sum_append]
    | node l₁ l₂ =>
      have hl_len : 2 ≤ (AggTree.node l₁ l₂).leaves.length := by
        have hl1 : 1 ≤ l₁.leaves.length := List.length_pos_of_ne_nil (AggTree.leaves_ne_nil l₁)
        have hl2 : 1 ≤ l₂.leaves.length := List.length_pos_of_ne_nil (AggTree.leaves_ne_nil l₂)
        simp only [AggTree.leaves_node, List.length_append]
        omega
      cases r with
      | leaf b =>
        rw [AggTree.eval_node, AggTree.eval_leaf,
          eval_compressed_eq_of_incremental C hinc (.node l₁ l₂) hl_len, hinc]
        simp [List.sum_append, add_assoc]
      | node r₁ r₂ =>
        have hr_len : 2 ≤ (AggTree.node r₁ r₂).leaves.length := by
          have hl1 : 1 ≤ r₁.leaves.length := List.length_pos_of_ne_nil (AggTree.leaves_ne_nil r₁)
          have hl2 : 1 ≤ r₂.leaves.length := List.length_pos_of_ne_nil (AggTree.leaves_ne_nil r₂)
          simp only [AggTree.leaves_node, List.length_append]
          omega
        rw [AggTree.eval_node,
          eval_compressed_eq_of_incremental C hinc (.node l₁ l₂) hl_len,
          eval_compressed_eq_of_incremental C hinc (.node r₁ r₂) hr_len, hinc_both]
        simp [List.sum_append, add_assoc]

/-- Theorem `thm:compression-congruence`: for any commutative monoid `M` and idempotent map
`C : M → M` with `C 0 = 0`, the following three conditions are equivalent:
1. Every binary aggregation tree with at least two leaves evaluates under `a ⊙_C b = C (a + b)`
   to `C (∑ Mᵢ)`.
2. `C` is incrementally compatible with addition: `C (C a + b) = C (a + b)` for all `a, b`.
3. The kernel equivalence relation `a ~ b ↔ C a = C b` is an additive monoid congruence
   (`AddCon M`). -/
theorem thm_compression_congruence {M : Type*} [AddCommMonoid M] (C : M → M)
    (_hC0 : C 0 = 0) (hidem : ∀ x : M, C (C x) = C x) :
    ((∀ (T : AggTree M), 2 ≤ T.leaves.length → T.eval (fun a b ↦ C (a + b)) = C T.leaves.sum) ↔
      (∀ a b : M, C (C a + b) = C (a + b))) ∧
    ((∀ a b : M, C (C a + b) = C (a + b)) ↔
      (∃ con : AddCon M, ∀ a b : M, con a b ↔ C a = C b)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro htree a b
    let T : AggTree M := .node (.node (.leaf a) (.leaf 0)) (.leaf b)
    have hlen : 2 ≤ T.leaves.length := by simp [T]
    have hev := htree T hlen
    simpa [T] using hev
  · intro hinc T hlen
    exact eval_compressed_eq_of_incremental C hinc T hlen
  · intro hinc
    refine ⟨{
      r := fun a b ↦ C a = C b
      iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
      add' := fun {a₁ a₂ b₁ b₂} ha hb ↦ by
        calc
          C (a₁ + b₁) = C (C a₁ + b₁) := (hinc a₁ b₁).symm
          _ = C (C a₂ + b₁) := by rw [ha]
          _ = C (a₂ + b₁) := hinc a₂ b₁
          _ = C (b₁ + a₂) := by rw [add_comm]
          _ = C (C b₁ + a₂) := (hinc b₁ a₂).symm
          _ = C (C b₂ + a₂) := by rw [hb]
          _ = C (b₂ + a₂) := hinc b₂ a₂
          _ = C (a₂ + b₂) := by rw [add_comm]
    }, fun _ _ ↦ Iff.rfl⟩
  · rintro ⟨con, hcon⟩ a b
    have hca : con (C a) a := (hcon (C a) a).mpr (hidem a)
    have hcb : con b b := con.refl b
    exact (hcon (C a + b) (a + b)).mp (con.add hca hcb)

/-- Specialization of `thm_compression_congruence` to the commutative monoid
`GaussianComponentMeasure d` of unnormalized finite Gaussian component measures. -/
theorem thm_compression_congruence_gmm {d : ℕ}
    (C : GaussianComponentMeasure d → GaussianComponentMeasure d)
    (hC0 : C 0 = 0) (hidem : ∀ M, C (C M) = C M) :
    ((∀ (T : AggTree (GaussianComponentMeasure d)), 2 ≤ T.leaves.length →
        T.eval (fun A B ↦ C (A + B)) = C T.leaves.sum) ↔
      (∀ A B, C (C A + B) = C (A + B))) ∧
    ((∀ A B, C (C A + B) = C (A + B)) ↔
      (∃ con : AddCon (GaussianComponentMeasure d), ∀ A B, con A B ↔ C A = C B)) :=
  thm_compression_congruence C hC0 hidem

/-- Identity compression `id` preserves zero, is idempotent, preserves total mass, and satisfies
incremental compatibility (`main.tex`, Section 5, line 701). -/
theorem idCompression_safe {d : ℕ} :
    (id : GaussianComponentMeasure d → GaussianComponentMeasure d) 0 = 0 ∧
    (∀ M : GaussianComponentMeasure d, id (id M) = id M) ∧
    (∀ M : GaussianComponentMeasure d, totalMass (id M) = totalMass M) ∧
    (∀ M N : GaussianComponentMeasure d, id (id M + N) = id (M + N)) :=
  ⟨rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Fixed-dictionary compression `Finsupp.mapDomain π` for an idempotent dictionary assignment
`π : GaussianParam d → GaussianParam d` preserves zero, is idempotent, preserves total mass,
and satisfies incremental compatibility (`main.tex`, Section 5, line 701). -/
theorem mapDomainCompression_safe {d : ℕ} (π : GaussianParam d → GaussianParam d)
    (hπ : ∀ θ, π (π θ) = π θ) :
    Finsupp.mapDomain π (0 : GaussianComponentMeasure d) = 0 ∧
    (∀ M : GaussianComponentMeasure d,
      Finsupp.mapDomain π (Finsupp.mapDomain π M) = Finsupp.mapDomain π M) ∧
    (∀ M : GaussianComponentMeasure d,
      totalMass (Finsupp.mapDomain π M) = totalMass M) ∧
    (∀ M N : GaussianComponentMeasure d,
      Finsupp.mapDomain π (Finsupp.mapDomain π M + N) = Finsupp.mapDomain π (M + N)) := by
  have hidem : ∀ M : GaussianComponentMeasure d,
      Finsupp.mapDomain π (Finsupp.mapDomain π M) = Finsupp.mapDomain π M := by
    intro M
    rw [← Finsupp.mapDomain_comp, show π ∘ π = π from funext hπ]
  refine ⟨Finsupp.mapDomain_zero, hidem, ?_, ?_⟩
  · intro M
    rw [totalMass_def, totalMass_def,
      Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ NNReal.coe_add _ _)]
  · intro M N
    rw [Finsupp.mapDomain_add, hidem M, Finsupp.mapDomain_add]

end CompressionCongruence

section PruningNonAssociativity

/-- Positive definiteness of the $1 \times 1$ identity covariance matrix. -/
theorem posDef_one_fin1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef where
  left := Matrix.isHermitian_one
  right x hx := by
    have hx0 : x 0 ≠ 0 := by
      intro h0
      apply hx
      exact Finsupp.ext fun i ↦ by fin_cases i; exact h0
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.one_apply_eq, mul_one, star_trivial]
    exact mul_self_pos.mpr hx0

/-- Choose the Gaussian parameter in a list maximizing component mass `M θ`, breaking ties in
favor of smaller one-dimensional mean `θ.1 0`. -/
noncomputable def pickBest (M : GaussianComponentMeasure 1) :
    List (GaussianParam 1) → GaussianParam 1
  | [] => ⟨0, ⟨1, posDef_one_fin1⟩⟩
  | [θ] => θ
  | θ₁ :: θ₂ :: rest =>
    let best := pickBest M (θ₂ :: rest)
    if M best < M θ₁ ∨ (M θ₁ = M best ∧ θ₁.1 0 ≤ best.1 0) then θ₁ else best

/-- Definitional expansion of `pickBest`. -/
theorem pickBest_def (M : GaussianComponentMeasure 1) (l : List (GaussianParam 1)) :
    pickBest M l = match l with
      | [] => ⟨0, ⟨1, posDef_one_fin1⟩⟩
      | [θ] => θ
      | θ₁ :: θ₂ :: rest =>
        let best := pickBest M (θ₂ :: rest)
        if M best < M θ₁ ∨ (M θ₁ = M best ∧ θ₁.1 0 ≤ best.1 0) then θ₁ else best := by
  cases l with
  | nil => simp [pickBest]
  | cons θ₁ t =>
    cases t with
    | nil => simp [pickBest]
    | cons θ₂ rest => simp [pickBest]

/-- Evaluation of `pickBest` on a singleton list. -/
@[simp]
theorem pickBest_singleton (M : GaussianComponentMeasure 1) (θ : GaussianParam 1) :
    pickBest M [θ] = θ := by
  simp [pickBest]

/-- Top-1 component pruning operator `C` on one-dimensional unnormalized Gaussian component
measures: maps `0` to `0`, and maps `M ≠ 0` to a single component at the highest-mass parameter
(ties broken by smaller mean) carrying the full total mass `M.sum fun _ β ↦ β`. -/
noncomputable def top1Prune (M : GaussianComponentMeasure 1) : GaussianComponentMeasure 1 := by
  classical
  exact if M = 0 then 0
    else Finsupp.single (pickBest M M.support.toList) (M.sum fun _ β ↦ β)

/-- `top1Prune` maps the zero component measure to `0`. -/
@[simp]
theorem top1Prune_zero :
    top1Prune 0 = 0 := by
  simp [top1Prune]

/-- Helper: for a non-zero component measure, the sum of all masses is non-zero. -/
private theorem sum_ne_zero_of_ne_zero {M : GaussianComponentMeasure 1} (hM : M ≠ 0) :
    (M.sum fun _ β ↦ β) ≠ 0 := by
  classical
  intro hsum
  obtain ⟨θ, hθ⟩ := Finsupp.support_nonempty_iff.mpr hM
  have hle : M θ ≤ M.sum fun _ β ↦ β :=
    Finset.single_le_sum (fun _ _ ↦ bot_le) hθ
  rw [hsum, nonpos_iff_eq_zero] at hle
  exact (Finsupp.mem_support_iff.mp hθ) hle

/-- `top1Prune` preserves total unnormalized mass. -/
theorem totalMass_top1Prune (M : GaussianComponentMeasure 1) :
    totalMass (top1Prune M) = totalMass M := by
  classical
  simp only [top1Prune]
  split_ifs with hM
  · subst hM; simp
  · rw [totalMass_single, totalMass_def]
    simp [Finsupp.sum, NNReal.coe_sum]

/-- `top1Prune` is idempotent: `top1Prune (top1Prune M) = top1Prune M`. -/
theorem top1Prune_idem (M : GaussianComponentMeasure 1) :
    top1Prune (top1Prune M) = top1Prune M := by
  classical
  by_cases hM : M = 0
  · subst hM; simp
  · set θBest := pickBest M M.support.toList
    set S := M.sum fun _ β ↦ β
    have hS : S ≠ 0 := sum_ne_zero_of_ne_zero hM
    have hsupp : (Finsupp.single θBest S).support = {θBest} :=
      Finsupp.support_single θBest hS
    have hlist : (Finsupp.single θBest S).support.toList = [θBest] := by
      rw [hsupp, Finset.toList_singleton]
    have hne : Finsupp.single θBest S ≠ 0 := Finsupp.single_ne_zero.mpr hS
    have houter : top1Prune M = Finsupp.single θBest S := by
      simp only [top1Prune, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hM)]
      rfl
    rw [houter]
    simp only [top1Prune, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 hne), hlist,
      pickBest_singleton]
    rw [Finsupp.sum_single_index (h := fun (_ : GaussianParam 1) (β : NNReal) ↦ β) rfl]

/-- Helper evaluating `pickBest` on a 2-element support `{a, b}` with common covariance. -/
private theorem pickBest_pair_support (M : GaussianComponentMeasure 1)
    {a b : GaussianParam 1} (hab : a ≠ b) (hcov : a.2 = b.2) (hsupp : M.support = {a, b})
    (hprefer : M b < M a ∨ (M a = M b ∧ a.1 0 ≤ b.1 0)) :
    pickBest M M.support.toList = a := by
  have hcard : M.support.toList.length = 2 := by
    rw [Finset.length_toList, hsupp, Finset.card_pair hab]
  have hnodup : M.support.toList.Nodup := Finset.nodup_toList M.support
  cases h : M.support.toList with
  | nil => simp [h] at hcard
  | cons u t =>
    cases t with
    | nil => simp [h] at hcard
    | cons v rest =>
      cases rest with
      | cons w ws => simp [h] at hcard
      | nil =>
        rw [h] at hnodup
        have huv : u ≠ v := fun huv_eq ↦
          (List.nodup_cons.mp hnodup).1 (List.mem_singleton.mpr huv_eq)
        have hu_mem : u ∈ M.support := Finset.mem_toList.mp (by simp [h])
        have hv_mem : v ∈ M.support := Finset.mem_toList.mp (by simp [h])
        rw [hsupp, Finset.mem_insert, Finset.mem_singleton] at hu_mem hv_mem
        simp only [pickBest_def]
        rcases hu_mem with hu_a | hu_b <;> rcases hv_mem with hv_a | hv_b
        · exact absurd (hu_a.trans hv_a.symm) huv
        · rw [hu_a, hv_b]
          exact ite_eq_left_iff.mpr fun hnot ↦ absurd hprefer hnot
        · rw [hu_b, hv_a]
          refine ite_eq_right_iff.mpr fun hba ↦ False.elim ?_
          rcases hprefer with hlt | ⟨heq, hle⟩
          · rcases hba with hlt' | ⟨heq', _⟩
            · exact lt_asymm hlt hlt'
            · exact hlt.ne heq'
          · rcases hba with hlt' | ⟨_, hle'⟩
            · exact hlt'.ne heq
            · have h0 : a.1 0 = b.1 0 := le_antisymm hle hle'
              have h1 : a.1 = b.1 := by
                ext i
                fin_cases i
                exact h0
              exact hab (Prod.ext h1 hcov)
        · exact absurd (hu_b.trans hv_b.symm) huv

/-- Helper computing `top1Prune` on a two-point combination
`Finsupp.single a α + Finsupp.single b β` with `a ≠ b`, common covariance, and non-zero
weights. -/
private theorem top1Prune_single_add_single {a b : GaussianParam 1} (hab : a ≠ b)
    (hcov : a.2 = b.2) {α β : NNReal} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hprefer : β < α ∨ (α = β ∧ a.1 0 ≤ b.1 0)) :
    top1Prune (Finsupp.single a α + Finsupp.single b β) = Finsupp.single a (α + β) := by
  classical
  set M := Finsupp.single a α + Finsupp.single b β
  have hMa : M a = α := by simp [M, hab.symm]
  have hMb : M b = β := by simp [M, hab]
  have hM0 : M ≠ 0 := by
    intro h0
    have := congrFun (congrArg DFunLike.coe h0) a
    simp [hMa, hα] at this
  have hsupp : M.support = {a, b} := by
    ext θ
    simp only [M, Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hne
      by_cases hθa : a = θ
      · exact Or.inl hθa.symm
      · by_cases hθb : b = θ
        · exact Or.inr hθb.symm
        · simp [hθa, hθb] at hne
    · rintro (rfl | rfl)
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hab.symm), add_zero]
        exact hα
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hab),
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), zero_add]
        exact hβ
  have hbest : pickBest M M.support.toList = a := by
    refine pickBest_pair_support M hab hcov hsupp ?_
    rw [hMa, hMb]
    exact hprefer
  have hsum : (M.sum fun _ γ ↦ γ) = α + β := by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
  simp only [top1Prune]
  split_ifs with h0
  · exact absurd h0 hM0
  · rw [hbest, hsum]

/-- Example `ex:gmm-pruning-nonassociative`: for the three unit-weight one-dimensional Gaussians
$x = (1, \mathcal{N}(0, 1))$, $y = (1, \mathcal{N}(1, 1))$, and $z = (1, \mathcal{N}(2, 1))$,
top-1 pruning with smaller-mean tie-breaking yields $(x \oplus_C y) \oplus_C z = (3,
\mathcal{N}(0, 1))$ and $x \oplus_C (y \oplus_C z) = (3, \mathcal{N}(1, 1))$, which are
distinct, showing that local pruning is not associative. -/
theorem ex_gmm_pruning_nonassociative :
    let θ₀ : GaussianParam 1 := ⟨EuclideanSpace.single 0 0, ⟨1, posDef_one_fin1⟩⟩
    let θ₁ : GaussianParam 1 := ⟨EuclideanSpace.single 0 1, ⟨1, posDef_one_fin1⟩⟩
    let θ₂ : GaussianParam 1 := ⟨EuclideanSpace.single 0 2, ⟨1, posDef_one_fin1⟩⟩
    let x : GaussianComponentMeasure 1 := Finsupp.single θ₀ 1
    let y : GaussianComponentMeasure 1 := Finsupp.single θ₁ 1
    let z : GaussianComponentMeasure 1 := Finsupp.single θ₂ 1
    top1Prune (top1Prune (x + y) + z) = Finsupp.single θ₀ 3 ∧
      top1Prune (x + top1Prune (y + z)) = Finsupp.single θ₁ 3 ∧
      top1Prune (top1Prune (x + y) + z) ≠ top1Prune (x + top1Prune (y + z)) := by
  intro θ₀ θ₁ θ₂ x y z
  have h01 : θ₀ ≠ θ₁ := by
    intro h
    have h0 := congrFun (congrArg (fun p : GaussianParam 1 ↦ (p.1 : Fin 1 → ℝ)) h) 0
    simp [θ₀, θ₁] at h0
  have h12 : θ₁ ≠ θ₂ := by
    intro h
    have h0 := congrFun (congrArg (fun p : GaussianParam 1 ↦ (p.1 : Fin 1 → ℝ)) h) 0
    simp [θ₁, θ₂] at h0
  have h02 : θ₀ ≠ θ₂ := by
    intro h
    have h0 := congrFun (congrArg (fun p : GaussianParam 1 ↦ (p.1 : Fin 1 → ℝ)) h) 0
    simp [θ₀, θ₂] at h0
  have hxy : top1Prune (x + y) = Finsupp.single θ₀ 2 := by
    have h := top1Prune_single_add_single h01 rfl (α := 1) (β := 1) one_ne_zero one_ne_zero
      (Or.inr ⟨rfl, by simp [θ₀, θ₁]⟩)
    rw [one_add_one_eq_two] at h
    exact h
  have hyz : top1Prune (y + z) = Finsupp.single θ₁ 2 := by
    have h := top1Prune_single_add_single h12 rfl (α := 1) (β := 1) one_ne_zero one_ne_zero
      (Or.inr ⟨rfl, by simp [θ₁, θ₂]⟩)
    rw [one_add_one_eq_two] at h
    exact h
  have hleft : top1Prune (top1Prune (x + y) + z) = Finsupp.single θ₀ 3 := by
    rw [hxy]
    have h := top1Prune_single_add_single h02 rfl (α := 2) (β := 1)
      (by norm_num) one_ne_zero (Or.inl (by norm_num))
    rw [show (2 : NNReal) + 1 = 3 by norm_num] at h
    exact h
  have hright : top1Prune (x + top1Prune (y + z)) = Finsupp.single θ₁ 3 := by
    rw [hyz, add_comm]
    have h := top1Prune_single_add_single h01.symm rfl (α := 2) (β := 1)
      (by norm_num) one_ne_zero (Or.inl (by norm_num))
    rw [show (2 : NNReal) + 1 = 3 by norm_num] at h
    exact h
  refine ⟨hleft, hright, ?_⟩
  rw [hleft, hright]
  intro heq
  have h0 := congrFun (congrArg DFunLike.coe heq) θ₀
  simp [h01.symm] at h0

end PruningNonAssociativity

end Papers.arxiv_2606_05871
