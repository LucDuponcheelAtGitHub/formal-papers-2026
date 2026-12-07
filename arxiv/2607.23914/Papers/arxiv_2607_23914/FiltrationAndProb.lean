module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Apratim Dey, "The Phase Transition in
   Online PCA Depends on $n/d\log(d)$, not $n/d$", arXiv:2607.23914 (v2),
   https://arxiv.org/abs/2607.23914. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23914.Defs
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Process.Filtration

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Orthogonal Decomposition, Streaming Filtration, and Convergence in Probability

Measurable orthogonal decomposition
$\hat v_{k-1} = \rho_{k-1} v_0 + \sqrt{1 - \rho_{k-1}^2} e_{k-1}$,
the natural streaming filtration $\mathcal{F}_k = \sigma(\hat v_0, X_0, \dots, X_{k-1})$, and
convergence in probability across varying probability spaces for Apratim Dey, *The Phase Transition
in Online PCA Depends on $n/d\log(d)$, not $n/d$* (`arXiv:2607.23914v2`).

## Main declarations

* `orthoUnitVec`, `sphere_decomp`, `inner_sphere_decomp`, `projOrtho`, `norm_sq_decomp_ortho`:
  measurable orthonormal basis extension $\{v_0, e(u)\}$ and orthogonal projection $P^\perp$.
* `streamingFiltration`, `measurable_ojaIterate_streamingFiltration`,
  `measurable_sphericalOjaIterate_streamingFiltration`: adaptedness of ordinary and spherical Oja.
* `TendstoInProb`, `tendstoInProb_of_tendsto_integral_abs`,
  `tendstoInProb_of_tendsto_integral_sq`, `TendstoInProb.abs`, `TendstoInProb.add`:
  convergence in probability to a constant across varying probability spaces.

## Source correspondence

* `sections/related_works.tex` (Notations), `sections/main_results.tex` (orthogonal decomposition
  preceding `lemma:Xk_components_indep`).

## Formalization Notes

None in this module.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Topology ENNReal

namespace Papers.arxiv_2607_23914

/-! ### Measurable Orthogonal Decomposition -/

/-- Existence of a deterministic unit vector orthogonal to `v₀` whenever $d \ge 2$. -/
theorem exists_unit_ortho {d : ℕ} (hd : 2 ≤ d) (v₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ w : EuclideanSpace ℝ (Fin d), ‖w‖ = 1 ∧ ⟪w, v₀⟫ = 0 := by
  have hfin : Module.finrank ℝ (Submodule.span ℝ ({v₀} : Set (EuclideanSpace ℝ (Fin d)))) ≤ 1 := by
    simpa using finrank_span_le_card ({v₀} : Set (EuclideanSpace ℝ (Fin d)))
  have hadd : Module.finrank ℝ (Submodule.span ℝ ({v₀} : Set (EuclideanSpace ℝ (Fin d)))) +
      Module.finrank ℝ (Submodule.span ℝ ({v₀} : Set (EuclideanSpace ℝ (Fin d))))ᗮ = d := by
    simpa [finrank_euclideanSpace_fin] using
      Submodule.finrank_add_finrank_orthogonal
        (Submodule.span ℝ ({v₀} : Set (EuclideanSpace ℝ (Fin d))))
  have hpos :
      0 < Module.finrank ℝ (Submodule.span ℝ ({v₀} : Set (EuclideanSpace ℝ (Fin d))))ᗮ := by
    omega
  have hnt : Nontrivial (Submodule.span ℝ ({v₀} : Set (EuclideanSpace ℝ (Fin d))))ᗮ :=
    Module.nontrivial_of_finrank_pos hpos
  obtain ⟨⟨w, hw⟩, hne⟩ := exists_ne (0 : (Submodule.span ℝ ({v₀} : Set _))ᗮ)
  have hw_ne : w ≠ 0 := fun h ↦ hne (Subtype.ext h)
  have horth : ⟪w, v₀⟫ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).mp hw v₀ (Submodule.subset_span (Set.mem_singleton v₀))
  refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
  · rw [inner_smul_left, RCLike.conj_to_real, horth, mul_zero]

/-- A fixed fallback unit vector orthogonal to `v₀` for $d \ge 2$. -/
noncomputable def fallbackOrthoVec {d : ℕ} (hd : 2 ≤ d) (v₀ : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  (exists_unit_ortho hd v₀).choose

theorem norm_fallbackOrthoVec {d : ℕ} (hd : 2 ≤ d) (v₀ : EuclideanSpace ℝ (Fin d)) :
    ‖fallbackOrthoVec hd v₀‖ = 1 :=
  (exists_unit_ortho hd v₀).choose_spec.1

theorem inner_fallbackOrthoVec_eq_zero {d : ℕ} (hd : 2 ≤ d) (v₀ : EuclideanSpace ℝ (Fin d)) :
    ⟪fallbackOrthoVec hd v₀, v₀⟫ = 0 :=
  (exists_unit_ortho hd v₀).choose_spec.2

/-- Measurable orthogonal unit vector $e(u) \in \mathbb{S}^{d-1}$ with $e(u) \perp v_0$ and
$u = \langle u, v_0 \rangle v_0 + \sqrt{1 - \langle u, v_0 \rangle^2} e(u)$. -/
noncomputable def orthoUnitVec {d : ℕ} (hd : 2 ≤ d) (v₀ : EuclideanSpace ℝ (Fin d))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : EuclideanSpace ℝ (Fin d) :=
  let w : EuclideanSpace ℝ (Fin d) :=
    (u : EuclideanSpace ℝ (Fin d)) - ⟪(u : EuclideanSpace ℝ (Fin d)), v₀⟫ • v₀
  if w = 0 then fallbackOrthoVec hd v₀ else ‖w‖⁻¹ • w

theorem norm_orthoUnitVec {d : ℕ} (hd : 2 ≤ d) (v₀ : EuclideanSpace ℝ (Fin d))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ‖orthoUnitVec hd v₀ u‖ = 1 := by
  unfold orthoUnitVec
  dsimp only
  split_ifs with hw
  · exact norm_fallbackOrthoVec hd v₀
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]

theorem inner_orthoUnitVec_eq_zero {d : ℕ} (hd : 2 ≤ d) {v₀ : EuclideanSpace ℝ (Fin d)}
    (hv₀ : ‖v₀‖ = 1) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ⟪orthoUnitVec hd v₀ u, v₀⟫ = 0 := by
  unfold orthoUnitVec
  dsimp only
  split_ifs with hw
  · exact inner_fallbackOrthoVec_eq_zero hd v₀
  · rw [inner_smul_left, RCLike.conj_to_real, inner_sub_left, inner_smul_left,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, hv₀, one_pow, mul_one, sub_self, mul_zero]

/-- Exact unit-sphere orthogonal decomposition
$u = \langle u, v_0 \rangle v_0 + \sqrt{1 - \langle u, v_0 \rangle^2} e(u)$. -/
theorem sphere_decomp {d : ℕ} (hd : 2 ≤ d) {v₀ : EuclideanSpace ℝ (Fin d)}
    (hv₀ : ‖v₀‖ = 1) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    (u : EuclideanSpace ℝ (Fin d)) =
      ⟪(u : EuclideanSpace ℝ (Fin d)), v₀⟫ • v₀ +
        Real.sqrt (1 - ⟪(u : EuclideanSpace ℝ (Fin d)), v₀⟫ ^ 2) • orthoUnitVec hd v₀ u := by
  have hu : ‖(u : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
  set r : ℝ := ⟪(u : EuclideanSpace ℝ (Fin d)), v₀⟫
  set w : EuclideanSpace ℝ (Fin d) := (u : EuclideanSpace ℝ (Fin d)) - r • v₀
  have hw_sq : ‖w‖ ^ 2 = 1 - r ^ 2 := by
    rw [show w = (u : EuclideanSpace ℝ (Fin d)) - r • v₀ from rfl, norm_sub_sq_real, hu, one_pow,
      inner_smul_right, norm_smul, hv₀, mul_one, Real.norm_eq_abs, sq_abs]
    ring
  have hw_norm : ‖w‖ = Real.sqrt (1 - r ^ 2) := by
    rw [← hw_sq, Real.sqrt_sq (norm_nonneg w)]
  unfold orthoUnitVec
  dsimp only
  split_ifs with hw0
  · have hw0' : w = 0 := hw0
    have hr : 1 - r ^ 2 = 0 := by
      rw [← hw_sq, hw0', norm_zero, zero_pow two_ne_zero]
    rw [hr, Real.sqrt_zero, zero_smul, add_zero]
    exact sub_eq_zero.mp hw0'
  · have hw0' : w ≠ 0 := hw0
    rw [← hw_norm, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw0'), one_smul]
    abel

theorem measurable_orthoUnitVec {d : ℕ} (hd : 2 ≤ d) (v₀ : EuclideanSpace ℝ (Fin d)) :
    Measurable (orthoUnitVec hd v₀) := by
  have hcoe : Measurable fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      (u : EuclideanSpace ℝ (Fin d)) := continuous_subtype_val.measurable
  have hinner : Measurable fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      ⟪(u : EuclideanSpace ℝ (Fin d)), v₀⟫ :=
    continuous_inner.measurable.comp (hcoe.prodMk measurable_const)
  have hw : Measurable fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      (u : EuclideanSpace ℝ (Fin d)) - ⟪(u : EuclideanSpace ℝ (Fin d)), v₀⟫ • v₀ :=
    hcoe.sub (hinner.smul measurable_const)
  have hset : MeasurableSet {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
      (u : EuclideanSpace ℝ (Fin d)) - ⟪(u : EuclideanSpace ℝ (Fin d)), v₀⟫ • v₀ = 0} :=
    measurableSet_eq_fun hw measurable_const
  exact Measurable.ite hset measurable_const ((measurable_norm.comp hw).inv.smul hw)

/-- Orthogonal projection of $x$ onto $\mathrm{Span}(\{v_0, e\})^\perp$. -/
noncomputable def projOrtho {d : ℕ} (v₀ e x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  x - ⟪x, v₀⟫ • v₀ - ⟪x, e⟫ • e

theorem projOrtho_def {d : ℕ} (v₀ e x : EuclideanSpace ℝ (Fin d)) :
    projOrtho v₀ e x = x - ⟪x, v₀⟫ • v₀ - ⟪x, e⟫ • e := by rfl

/-- Pythagorean norm decomposition $\|x\|^2 = \langle x, v_0 \rangle^2 + \langle x, e \rangle^2 +
\|P_{\{v_0, e\}}^\perp x\|^2$ for orthonormal $\{v_0, e\}$. -/
theorem norm_sq_decomp_ortho {d : ℕ} {v₀ e : EuclideanSpace ℝ (Fin d)}
    (hv₀ : ‖v₀‖ = 1) (he : ‖e‖ = 1) (horth : ⟪e, v₀⟫ = 0) (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ^ 2 = ⟪x, v₀⟫ ^ 2 + ⟪x, e⟫ ^ 2 + ‖projOrtho v₀ e x‖ ^ 2 := by
  have horth' : ⟪v₀, e⟫ = 0 := by rw [real_inner_comm]; exact horth
  rw [projOrtho_def, norm_sub_sq_real, norm_sub_sq_real,
    inner_smul_right, inner_smul_right, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
    horth', mul_zero, sub_zero, norm_smul, norm_smul, hv₀, he, mul_one, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  ring

/-- Inner-product expansion $B = \rho A + \sqrt{1 - \rho^2} C$ for any $u \in \mathbb{S}^{d-1}$. -/
theorem inner_sphere_decomp {d : ℕ} (hd : 2 ≤ d) {v₀ : EuclideanSpace ℝ (Fin d)}
    (hv₀ : ‖v₀‖ = 1) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    ⟪x, (u : EuclideanSpace ℝ (Fin d))⟫ =
      ⟪(u : EuclideanSpace ℝ (Fin d)), v₀⟫ * ⟪x, v₀⟫ +
        Real.sqrt (1 - ⟪(u : EuclideanSpace ℝ (Fin d)), v₀⟫ ^ 2) *
          ⟪x, orthoUnitVec hd v₀ u⟫ := by
  conv_lhs => rw [sphere_decomp hd hv₀ u]
  rw [inner_add_right, inner_smul_right, inner_smul_right]

/-! ### Streaming Filtration -/

/-- The $\sigma$-algebra generated by $(\hat v_0, X_0, \dots, X_{k-1})$. -/
@[instance_reducible]
def streamingSigma {Ω : Type*} {d : ℕ}
    (vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) : ℕ → MeasurableSpace Ω
  | 0 => MeasurableSpace.comap vHat₀ inferInstance
  | k + 1 => streamingSigma vHat₀ X k ⊔ MeasurableSpace.comap (X k) inferInstance

theorem streamingSigma_mono {Ω : Type*} {d : ℕ}
    (vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    Monotone (streamingSigma vHat₀ X) :=
  monotone_nat_of_le_succ fun _ ↦ le_sup_left

theorem streamingSigma_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hvHat₀ : Measurable vHat₀) (hX : ∀ j, Measurable (X j)) (k : ℕ) :
    streamingSigma vHat₀ X k ≤ mΩ := by
  induction k with
  | zero => exact hvHat₀.comap_le
  | succ k ih => exact sup_le ih (hX k).comap_le

/-- The natural streaming filtration $\mathcal{F}_k = \sigma(\hat v_0, X_0, \dots, X_{k-1})$. -/
def streamingFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hvHat₀ : Measurable vHat₀) (hX : ∀ j, Measurable (X j)) : Filtration ℕ mΩ where
  seq := streamingSigma vHat₀ X
  mono' := streamingSigma_mono vHat₀ X
  le' := streamingSigma_le vHat₀ X hvHat₀ hX

theorem streamingFiltration_apply {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hvHat₀ : Measurable vHat₀) (hX : ∀ j, Measurable (X j)) (k : ℕ) :
    streamingFiltration vHat₀ X hvHat₀ hX k = streamingSigma vHat₀ X k := by rfl

/-- Measurability of the initialization $\hat v_0$ with respect to $\mathcal{F}_k$. -/
theorem measurable_vHat₀_streamingFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hvHat₀ : Measurable vHat₀) (hX : ∀ j, Measurable (X j)) (k : ℕ) :
    Measurable[streamingFiltration vHat₀ X hvHat₀ hX k] vHat₀ := by
  have h0 : Measurable[streamingSigma vHat₀ X 0] vHat₀ := fun s hs ↦ ⟨s, hs, rfl⟩
  exact h0.mono (streamingSigma_mono vHat₀ X (Nat.zero_le k)) le_rfl

/-- Measurability of sample $X_j$ with respect to $\mathcal{F}_k$ for $j < k$. -/
theorem measurable_sample_streamingFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hvHat₀ : Measurable vHat₀) (hX : ∀ j, Measurable (X j)) {j k : ℕ} (hjk : j < k) :
    Measurable[streamingFiltration vHat₀ X hvHat₀ hX k] (X j) := by
  have hj : Measurable[streamingSigma vHat₀ X (j + 1)] (X j) := fun s hs ↦
    (le_sup_right : MeasurableSpace.comap (X j) inferInstance ≤
      streamingSigma vHat₀ X (j + 1)) (X j ⁻¹' s) ⟨s, hs, rfl⟩
  exact hj.mono (streamingSigma_mono vHat₀ X hjk) le_rfl

/-- Ordinary Oja iterates are adapted to the streaming filtration $\mathcal{F}_k$. -/
theorem measurable_ojaIterate_streamingFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (δ : ℝ) (vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hvHat₀ : Measurable vHat₀) (hX : ∀ j, Measurable (X j)) (k : ℕ) :
    Measurable[streamingFiltration vHat₀ X hvHat₀ hX k]
      (fun ω ↦ ojaIterate δ (vHat₀ ω) (fun j ↦ X j ω) k) := by
  induction k with
  | zero =>
    simpa only [ojaIterate_zero] using measurable_vHat₀_streamingFiltration vHat₀ X hvHat₀ hX 0
  | succ k ih =>
    have hprev : Measurable[streamingFiltration vHat₀ X hvHat₀ hX (k + 1)]
        (fun ω ↦ ojaIterate δ (vHat₀ ω) (fun j ↦ X j ω) k) :=
      ih.mono ((streamingFiltration vHat₀ X hvHat₀ hX).mono (Nat.le_succ k)) le_rfl
    have hXk : Measurable[streamingFiltration vHat₀ X hvHat₀ hX (k + 1)] (X k) :=
      measurable_sample_streamingFiltration vHat₀ X hvHat₀ hX (Nat.lt_succ_self k)
    simpa only [ojaIterate_succ, Function.comp_def] using
      (measurable_ojaStep δ).comp (hprev.prodMk hXk)

/-- Spherical Oja iterates are adapted to the streaming filtration $\mathcal{F}_k$. -/
theorem measurable_sphericalOjaIterate_streamingFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {d : ℕ} (δ : ℝ) (vHat₀ : Ω → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hvHat₀ : Measurable vHat₀) (hX : ∀ j, Measurable (X j)) (k : ℕ) :
    Measurable[streamingFiltration vHat₀ X hvHat₀ hX k]
      (fun ω ↦ sphericalOjaIterate δ (vHat₀ ω) (fun j ↦ X j ω) k) := by
  induction k with
  | zero =>
    simpa only [sphericalOjaIterate_zero] using
      measurable_vHat₀_streamingFiltration vHat₀ X hvHat₀ hX 0
  | succ k ih =>
    have hprev : Measurable[streamingFiltration vHat₀ X hvHat₀ hX (k + 1)]
        (fun ω ↦ sphericalOjaIterate δ (vHat₀ ω) (fun j ↦ X j ω) k) :=
      ih.mono ((streamingFiltration vHat₀ X hvHat₀ hX).mono (Nat.le_succ k)) le_rfl
    have hXk : Measurable[streamingFiltration vHat₀ X hvHat₀ hX (k + 1)] (X k) :=
      measurable_sample_streamingFiltration vHat₀ X hvHat₀ hX (Nat.lt_succ_self k)
    simpa only [sphericalOjaIterate_succ, Function.comp_def] using
      (measurable_sphericalOjaStep δ).comp (hprev.prodMk hXk)

/-! ### Convergence in Probability Across Varying Probability Spaces -/

/-- Convergence in probability $X_i \stackrel{p}{\to} c$ to a constant $c \in \mathbb{R}$ across
a family of probability spaces $(\Omega_i, P_i)$: for every $\varepsilon > 0$,
$P_i(|X_i - c| > \varepsilon) \to 0$. -/
def TendstoInProb {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (P : ∀ i, Measure (Ω i)) (X : ∀ i, Ω i → ℝ) (l : Filter ι) (c : ℝ) : Prop :=
  ∀ ε > 0, Tendsto (fun i ↦ (P i).real {ω | ε < |X i ω - c|}) l (𝓝 0)

theorem tendstoInProb_iff {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (P : ∀ i, Measure (Ω i)) (X : ∀ i, Ω i → ℝ) (l : Filter ι) (c : ℝ) :
    TendstoInProb P X l c ↔
      ∀ ε > 0, Tendsto (fun i ↦ (P i).real {ω | ε < |X i ω - c|}) l (𝓝 0) := by rfl

/-- Equivalent non-strict threshold characterization of `TendstoInProb`. -/
theorem tendstoInProb_iff_le {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (P : ∀ i, Measure (Ω i)) [∀ i, IsFiniteMeasure (P i)] (X : ∀ i, Ω i → ℝ) (l : Filter ι)
    (c : ℝ) :
    TendstoInProb P X l c ↔
      ∀ ε > 0, Tendsto (fun i ↦ (P i).real {ω | ε ≤ |X i ω - c|}) l (𝓝 0) := by
  constructor
  · intro h ε hε
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun i ↦ measureReal_mono ?_)
      (h (ε / 2) (half_pos hε))
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact lt_of_lt_of_le (half_lt_self hε) hω
  · intro h ε hε
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun i ↦ measureReal_mono ?_) (h ε hε)
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact le_of_lt hω

/-- Equivalent `ℝ≥0∞`-measure characterization of `TendstoInProb` for probability measures. -/
theorem tendstoInProb_iff_ennreal_le {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    (P : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)] (X : ∀ i, Ω i → ℝ) (l : Filter ι)
    (c : ℝ) :
    TendstoInProb P X l c ↔
      ∀ ε > 0, Tendsto (fun i ↦ (P i) {ω | ε ≤ |X i ω - c|}) l (𝓝 0) := by
  rw [tendstoInProb_iff_le]
  constructor
  · intro h ε hε
    have h0 := ENNReal.tendsto_ofReal (h ε hε)
    rw [ENNReal.ofReal_zero] at h0
    refine h0.congr fun i ↦ ?_
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  · intro h ε hε
    simpa only [Function.comp_def, measureReal_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h ε hε)

/-- $L^1$ convergence to a constant implies convergence in probability (Markov's inequality). -/
theorem tendstoInProb_of_tendsto_integral_abs {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {X : ∀ i, Ω i → ℝ} {l : Filter ι} {c : ℝ}
    (hint : ∀ᶠ i in l, Integrable (fun ω ↦ |X i ω - c|) (P i))
    (hL1 : Tendsto (fun i ↦ ∫ ω, |X i ω - c| ∂P i) l (𝓝 0)) :
    TendstoInProb P X l c := by
  rw [tendstoInProb_iff_le]
  intro ε hε
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa using hL1.div_const ε)
  filter_upwards [hint] with i hi
  have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) hi ε
  rw [le_div_iff₀' hε]
  simpa [measureReal_def] using hmark

/-- $L^2$ convergence to a constant implies convergence in probability (Chebyshev's inequality). -/
theorem tendstoInProb_of_tendsto_integral_sq {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {X : ∀ i, Ω i → ℝ} {l : Filter ι} {c : ℝ}
    (hint : ∀ᶠ i in l, Integrable (fun ω ↦ (X i ω - c) ^ 2) (P i))
    (hL2 : Tendsto (fun i ↦ ∫ ω, (X i ω - c) ^ 2 ∂P i) l (𝓝 0)) :
    TendstoInProb P X l c := by
  rw [tendstoInProb_iff_le]
  intro ε hε
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa using hL2.div_const (ε ^ 2))
  filter_upwards [hint] with i hi
  have hsub : {ω | ε ≤ |X i ω - c|} ⊆ {ω | ε ^ 2 ≤ (X i ω - c) ^ 2} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    simpa [sq_abs] using pow_le_pow_left₀ hε.le hω 2
  have hmark := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) hi (ε ^ 2)
  rw [le_div_iff₀' (sq_pos_of_pos hε)]
  calc ε ^ 2 * (P i).real {ω | ε ≤ |X i ω - c|}
      ≤ ε ^ 2 * (P i).real {ω | ε ^ 2 ≤ (X i ω - c) ^ 2} :=
        mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg ε)
    _ ≤ ∫ ω, (X i ω - c) ^ 2 ∂P i := by simpa [measureReal_def] using hmark

/-- Convergence in probability is preserved by taking absolute values. -/
theorem TendstoInProb.abs {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : ∀ i, Measure (Ω i)} [∀ i, IsFiniteMeasure (P i)] {X : ∀ i, Ω i → ℝ} {l : Filter ι}
    {c : ℝ} (h : TendstoInProb P X l c) :
    TendstoInProb P (fun i ω ↦ |X i ω|) l |c| := by
  intro ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun i ↦ measureReal_mono ?_) (h ε hε)
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  exact lt_of_lt_of_le hω (abs_abs_sub_abs_le (X i ω) c)

/-- Convergence in probability is closed under addition. -/
theorem TendstoInProb.add {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : ∀ i, Measure (Ω i)} [∀ i, IsFiniteMeasure (P i)] {X Y : ∀ i, Ω i → ℝ} {l : Filter ι}
    {a b : ℝ} (hX : TendstoInProb P X l a) (hY : TendstoInProb P Y l b) :
    TendstoInProb P (fun i ω ↦ X i ω + Y i ω) l (a + b) := by
  intro ε hε
  have hsum : Tendsto (fun i ↦ (P i).real {ω | ε / 2 < |X i ω - a|} +
      (P i).real {ω | ε / 2 < |Y i ω - b|}) l (𝓝 0) := by
    simpa using (hX (ε / 2) (half_pos hε)).add (hY (ε / 2) (half_pos hε))
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun i ↦ ?_) hsum
  calc (P i).real {ω | ε < |X i ω + Y i ω - (a + b)|}
      ≤ (P i).real ({ω | ε / 2 < |X i ω - a|} ∪ {ω | ε / 2 < |Y i ω - b|}) := by
        refine measureReal_mono fun ω hω ↦ ?_
        simp only [Set.mem_ofPred_eq] at hω
        by_contra hnot
        rw [Set.mem_union, not_or] at hnot
        simp only [Set.mem_ofPred_eq, not_lt] at hnot
        have htri : |X i ω + Y i ω - (a + b)| ≤ |X i ω - a| + |Y i ω - b| := by
          simpa [add_sub_add_comm] using abs_add_le (X i ω - a) (Y i ω - b)
        linarith [hnot.1, hnot.2]
    _ ≤ (P i).real {ω | ε / 2 < |X i ω - a|} + (P i).real {ω | ε / 2 < |Y i ω - b|} :=
        measureReal_union_le _ _

end Papers.arxiv_2607_23914
