module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor B. Furtat, "Convex Density Design for
   Regional Phase-Volume Contraction of Nonlinear Systems", arXiv:2610.06066,
   https://arxiv.org/abs/2610.06066. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Minimax.CompactDanskinSubdiff
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Papers.arxiv_2610_06066.Defs
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Sion
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Convex Density Design Certificates

Semi-infinite convex optimization properties, finite active-point first-order optimality
conditions, finite-dimensional minimax duality, finite `\varepsilon`-net error bounds, and
extended-real scalar power-exponent feasibility intervals for log-affine reference densities.

## Main declarations

* `Papers.arxiv_2610_06066.concaveOn_contractionMargin` and
  `Papers.arxiv_2610_06066.lipschitz_contractionMargin`: global concavity and explicit Lipschitz
  modulus `sSup ((fun x ↦ ‖baseLie f ψ x‖) '' K)` of the certified contraction margin.
* `Papers.arxiv_2610_06066.isCompact_admissibleSet`,
  `Papers.arxiv_2610_06066.convex_admissibleSet`, and
  `Papers.arxiv_2610_06066.admissibleSet_eq_iInter_halfspaces`: compactness, convexity, and
  half-space intersection representation of rate-feasible parameters.
* `Papers.arxiv_2610_06066.exists_isMaxOn_contractionMargin` and
  `Papers.arxiv_2610_06066.isMaxOn_contractionMargin_iff_semiInfiniteProgram`: existence of a
  constrained optimal parameter and equivalence with the hypograph semi-infinite convex program.
* `Papers.arxiv_2610_06066.isCompact_conditioningRestrictedSet`,
  `Papers.arxiv_2610_06066.convex_conditioningRestrictedSet`, and
  `Papers.arxiv_2610_06066.exists_isMaxOn_conditioningRestrictedSet`: compactness, convexity, and
  optimum attainment under density-conditioning oscillation constraints.
* `Papers.arxiv_2610_06066.isMaxOn_contractionMargin_iff_normalCone` and
  `Papers.arxiv_2610_06066.isMaxOn_contractionMargin_iff_balance_of_mem_interior`: finite
  Carathéodory active-point normal-cone and interior balance characterizations via compact Danskin
  subdifferentials.
* `Papers.arxiv_2610_06066.optimalMargin_eq_sInf_dual`,
  `Papers.arxiv_2610_06066.exists_isMinOn_dual`, and
  `Papers.arxiv_2610_06066.exists_finite_support_of_isMinOn_dual`: Sion minimax duality over the
  moment convex hull and finite active-point support representation.
* `Papers.arxiv_2610_06066.contractionMargin_ge_epsNet`,
  `Papers.arxiv_2610_06066.densityDiv_le_of_epsNet`, and
  `Papers.arxiv_2610_06066.densityDiv_le_of_epsNet_uniform`: finite `\varepsilon`-net margin
  lower bounds and continuum divergence certificates.
* `Papers.arxiv_2610_06066.feasiblePowerSet_eq_Icc_ereal`,
  `Papers.arxiv_2610_06066.feasiblePowerSet_eq_empty_of_not_zeroCompat`,
  `Papers.arxiv_2610_06066.feasiblePowerSet_nonempty_iff`, and
  `Papers.arxiv_2610_06066.feasiblePowerSet_inter_Icc`: closed-form extended-real feasibility
  interval for the scalar power family `ρ_α = w^α`.

## Source correspondence

* `SCL_density_design_SCL_ready_v2_arxiv.tex` (`arXiv:2610.06066v1`):
  - Section 3: Theorem 1 (Eqs. (5)–(9)).
  - Section 3: Proposition 2 (Eqs. (10)–(11)).
  - Section 3: Proposition 3 (Eqs. (12)–(13)).
  - Section 3: Proposition 4 and Remark 2 (Eqs. (14)–(15)).
  - Section 3: Corollary 1 (Eqs. (17)–(19)).

## Formalization Notes

None.
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold

namespace Papers.arxiv_2610_06066

section MarginStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

private lemma continuousOn_densityDiv {p : ℕ} {f : (x : M) → TangentSpace I x}
    {ψ : M → EuclideanSpace ℝ (Fin p)} {K : Set M}
    (ha : ContinuousOn (baseDiv (I := I) f) K) (hb : ContinuousOn (baseLie (I := I) f ψ) K)
    (θ : EuclideanSpace ℝ (Fin p)) :
    ContinuousOn (densityDiv (I := I) f ψ θ) K :=
  ha.add (continuousOn_const.inner hb)

private lemma bddBelow_neg_densityDiv_image {p : ℕ} {f : (x : M) → TangentSpace I x}
    {ψ : M → EuclideanSpace ℝ (Fin p)} {K : Set M} (hK_comp : IsCompact K)
    (ha : ContinuousOn (baseDiv (I := I) f) K) (hb : ContinuousOn (baseLie (I := I) f ψ) K)
    (θ : EuclideanSpace ℝ (Fin p)) :
    BddBelow ((fun x ↦ -densityDiv (I := I) f ψ θ x) '' K) :=
  (hK_comp.image_of_continuousOn (continuousOn_densityDiv ha hb θ).neg).bddBelow

private lemma bddAbove_densityDiv_image {p : ℕ} {f : (x : M) → TangentSpace I x}
    {ψ : M → EuclideanSpace ℝ (Fin p)} {K : Set M} (hK_comp : IsCompact K)
    (ha : ContinuousOn (baseDiv (I := I) f) K) (hb : ContinuousOn (baseLie (I := I) f ψ) K)
    (θ : EuclideanSpace ℝ (Fin p)) :
    BddAbove ((fun x ↦ densityDiv (I := I) f ψ θ x) '' K) :=
  (hK_comp.image_of_continuousOn (continuousOn_densityDiv ha hb θ)).bddAbove

/-- Pointwise upper bound: on a compact region `K` where `a` and `b` are continuous,
`q_K(θ) ≤ -D_θ f(x)` for every `x ∈ K`. -/
theorem contractionMargin_le {p : ℕ} {f : (x : M) → TangentSpace I x}
    {ψ : M → EuclideanSpace ℝ (Fin p)} {K : Set M} (hK_comp : IsCompact K)
    (ha : ContinuousOn (baseDiv (I := I) f) K) (hb : ContinuousOn (baseLie (I := I) f ψ) K)
    (θ : EuclideanSpace ℝ (Fin p)) {x : M} (hx : x ∈ K) :
    contractionMargin (I := I) f ψ K θ ≤ -densityDiv (I := I) f ψ θ x :=
  csInf_le (bddBelow_neg_densityDiv_image hK_comp ha hb θ) ⟨x, hx, rfl⟩

/-- Lower bound criterion: on a nonempty region `K`, if `c ≤ -D_θ f(x)` for all `x ∈ K`, then
`c ≤ q_K(θ)`. -/
theorem le_contractionMargin {p : ℕ} {f : (x : M) → TangentSpace I x}
    {ψ : M → EuclideanSpace ℝ (Fin p)} {K : Set M} (hK_ne : K.Nonempty)
    (θ : EuclideanSpace ℝ (Fin p)) {c : ℝ}
    (hc : ∀ x ∈ K, c ≤ -densityDiv (I := I) f ψ θ x) :
    c ≤ contractionMargin (I := I) f ψ K θ := by
  refine le_csInf (hK_ne.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hc x hx

private lemma contractionMargin_eq_neg_supEnvelope {p : ℕ} {f : (x : M) → TangentSpace I x}
    {ψ : M → EuclideanSpace ℝ (Fin p)} {K : Set M} (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    (ha : ContinuousOn (baseDiv (I := I) f) K) (hb : ContinuousOn (baseLie (I := I) f ψ) K)
    (θ : EuclideanSpace ℝ (Fin p)) :
    contractionMargin (I := I) f ψ K θ =
      -Optimization.supEnvelope K (fun x θ' ↦ densityDiv (I := I) f ψ θ' x) θ := by
  rw [contractionMargin_def, Optimization.supEnvelope_def]
  refine le_antisymm ?_ ?_
  · rw [le_neg]
    refine csSup_le (hK_ne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [le_neg]
    exact csInf_le (bddBelow_neg_densityDiv_image hK_comp ha hb θ) ⟨x, hx, rfl⟩
  · refine le_csInf (hK_ne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [neg_le_neg_iff]
    exact le_csSup (bddAbove_densityDiv_image hK_comp ha hb θ) ⟨x, hx, rfl⟩

/-- The certified contraction margin `q_K(θ)` is concave on `ℝ^p`. -/
theorem concaveOn_contractionMargin {p : ℕ} {f : (x : M) → TangentSpace I x}
    {ψ : M → EuclideanSpace ℝ (Fin p)} {K : Set M} (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    (ha : ContinuousOn (baseDiv (I := I) f) K) (hb : ContinuousOn (baseLie (I := I) f ψ) K) :
    ConcaveOn ℝ Set.univ (contractionMargin (I := I) f ψ K) := by
  have hconv : ConvexOn ℝ Set.univ
      (Optimization.supEnvelope K (fun x θ' ↦ densityDiv (I := I) f ψ θ' x)) := by
    refine Optimization.convexOn_supEnvelope convex_univ hK_ne hK_comp ?_ ?_
    · intro x _
      refine ⟨convex_univ, fun θ₁ _ θ₂ _ a b _ _ hab ↦ ?_⟩
      simp only [densityDiv_def, smul_eq_mul, inner_add_left, real_inner_smul_left]
      calc baseDiv (I := I) f x +
              (a * inner ℝ θ₁ (baseLie (I := I) f ψ x) +
                b * inner ℝ θ₂ (baseLie (I := I) f ψ x))
          = (a + b) * baseDiv (I := I) f x +
              a * inner ℝ θ₁ (baseLie (I := I) f ψ x) +
              b * inner ℝ θ₂ (baseLie (I := I) f ψ x) := by rw [hab, one_mul]; ring
        _ ≤ a * (baseDiv (I := I) f x + inner ℝ θ₁ (baseLie (I := I) f ψ x)) +
              b * (baseDiv (I := I) f x + inner ℝ θ₂ (baseLie (I := I) f ψ x)) := by linarith
    · intro θ _
      exact continuousOn_densityDiv ha hb θ
  have heq : contractionMargin (I := I) f ψ K =
      fun θ ↦ -Optimization.supEnvelope K (fun x θ' ↦ densityDiv (I := I) f ψ θ' x) θ :=
    funext (contractionMargin_eq_neg_supEnvelope hK_ne hK_comp ha hb)
  rw [heq]
  exact hconv.neg

/-- Global Lipschitz continuity of `q_K` with modulus `B_K = sup_{x ∈ K} ‖b(x)‖`. -/
theorem lipschitz_contractionMargin {p : ℕ} {f : (x : M) → TangentSpace I x}
    {ψ : M → EuclideanSpace ℝ (Fin p)} {K : Set M} (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    (ha : ContinuousOn (baseDiv (I := I) f) K) (hb : ContinuousOn (baseLie (I := I) f ψ) K)
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin p)) :
    |contractionMargin (I := I) f ψ K θ₁ - contractionMargin (I := I) f ψ K θ₂| ≤
      sSup ((fun x ↦ ‖baseLie (I := I) f ψ x‖) '' K) * ‖θ₁ - θ₂‖ := by
  set BK := sSup ((fun x ↦ ‖baseLie (I := I) f ψ x‖) '' K)
  have hB_bdd : BddAbove ((fun x ↦ ‖baseLie (I := I) f ψ x‖) '' K) :=
    (hK_comp.image_of_continuousOn hb.norm).bddAbove
  have hone : ∀ u₁ u₂ : EuclideanSpace ℝ (Fin p),
      contractionMargin (I := I) f ψ K u₂ - contractionMargin (I := I) f ψ K u₁ ≤
        BK * ‖u₁ - u₂‖ := by
    intro u₁ u₂
    have hle : contractionMargin (I := I) f ψ K u₂ - BK * ‖u₁ - u₂‖ ≤
        contractionMargin (I := I) f ψ K u₁ := by
      refine le_contractionMargin hK_ne u₁ fun x hx ↦ ?_
      have hbx : ‖baseLie (I := I) f ψ x‖ ≤ BK := le_csSup hB_bdd ⟨x, hx, rfl⟩
      have hdiff : -densityDiv (I := I) f ψ u₂ x - (-densityDiv (I := I) f ψ u₁ x) ≤
          BK * ‖u₁ - u₂‖ := by
        have hid : -densityDiv (I := I) f ψ u₂ x - (-densityDiv (I := I) f ψ u₁ x) =
            inner ℝ (u₁ - u₂) (baseLie (I := I) f ψ x) := by
          simp only [densityDiv_def, inner_sub_left]
          ring
        rw [hid]
        calc inner ℝ (u₁ - u₂) (baseLie (I := I) f ψ x)
            ≤ ‖u₁ - u₂‖ * ‖baseLie (I := I) f ψ x‖ := real_inner_le_norm _ _
          _ ≤ ‖u₁ - u₂‖ * BK :=
              mul_le_mul_of_nonneg_left hbx (norm_nonneg _)
          _ = BK * ‖u₁ - u₂‖ := mul_comm _ _
      have hq₂ : contractionMargin (I := I) f ψ K u₂ ≤ -densityDiv (I := I) f ψ u₂ x :=
        contractionMargin_le hK_comp ha hb u₂ hx
      linarith
    linarith
  have h2 : contractionMargin (I := I) f ψ K θ₁ - contractionMargin (I := I) f ψ K θ₂ ≤
      BK * ‖θ₁ - θ₂‖ := by
    simpa [norm_sub_rev] using hone θ₂ θ₁
  exact abs_le.mpr ⟨by linarith [hone θ₁ θ₂], h2⟩

/-- The certified contraction margin `q_K` is globally continuous on `ℝ^p`. -/
theorem continuous_contractionMargin {p : ℕ} {f : (x : M) → TangentSpace I x}
    {ψ : M → EuclideanSpace ℝ (Fin p)} {K : Set M} (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    (ha : ContinuousOn (baseDiv (I := I) f) K) (hb : ContinuousOn (baseLie (I := I) f ψ) K) :
    Continuous (contractionMargin (I := I) f ψ K) := by
  set BK := sSup ((fun x ↦ ‖baseLie (I := I) f ψ x‖) '' K)
  have hBK_nonneg : 0 ≤ BK := by
    obtain ⟨x₀, hx₀⟩ := hK_ne
    have hbdd : BddAbove ((fun x ↦ ‖baseLie (I := I) f ψ x‖) '' K) :=
      (hK_comp.image_of_continuousOn hb.norm).bddAbove
    exact (norm_nonneg _).trans (le_csSup hbdd ⟨x₀, hx₀, rfl⟩)
  refine Metric.continuous_iff.mpr fun θ ε hε ↦ ?_
  refine ⟨ε / (BK + 1), div_pos hε (by positivity), fun θ' hdist ↦ ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hdist
  calc |contractionMargin (I := I) f ψ K θ' - contractionMargin (I := I) f ψ K θ|
      ≤ BK * ‖θ' - θ‖ := lipschitz_contractionMargin hK_ne hK_comp ha hb θ' θ
    _ ≤ (BK + 1) * ‖θ' - θ‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (BK + 1) * (ε / (BK + 1)) := mul_lt_mul_of_pos_left hdist (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Half-space intersection representation `A_K(λ) = Θ ∩ ⋂_{x ∈ K} {θ | ⟪θ, b(x)⟫ ≤ -λ - a(x)}`. -/
theorem admissibleSet_eq_iInter_halfspaces {p : ℕ} (f : (x : M) → TangentSpace I x)
    (ψ : M → EuclideanSpace ℝ (Fin p)) (Θ : Set (EuclideanSpace ℝ (Fin p)))
    (K : Set M) (lam : ℝ) :
    admissibleSet (I := I) f ψ Θ K lam =
      Θ ∩ ⋂ x ∈ K, {θ : EuclideanSpace ℝ (Fin p) |
        inner ℝ θ (baseLie (I := I) f ψ x) ≤ -lam - baseDiv (I := I) f x} := by
  ext θ
  change (θ ∈ Θ ∧ ∀ x ∈ K, densityDiv (I := I) f ψ θ x ≤ -lam) ↔ _
  simp only [densityDiv_def, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ?_
  constructor <;> intro h <;> linarith

/-- The admissible parameter set `A_K(λ)` is convex whenever `Θ` is convex. -/
theorem convex_admissibleSet {p : ℕ} {f : (x : M) → TangentSpace I x}
    {ψ : M → EuclideanSpace ℝ (Fin p)} {Θ : Set (EuclideanSpace ℝ (Fin p))}
    (hΘ_conv : Convex ℝ Θ) (K : Set M) (lam : ℝ) :
    Convex ℝ (admissibleSet (I := I) f ψ Θ K lam) := by
  rw [admissibleSet_eq_iInter_halfspaces]
  refine hΘ_conv.inter (convex_iInter fun x ↦ convex_iInter fun _ ↦ ?_)
  intro θ₁ h₁ θ₂ h₂ u v hu hv huv
  simp only [mem_ofPred_eq, inner_add_left, real_inner_smul_left] at h₁ h₂ ⊢
  calc u * inner ℝ θ₁ (baseLie (I := I) f ψ x) + v * inner ℝ θ₂ (baseLie (I := I) f ψ x)
      ≤ u * (-lam - baseDiv (I := I) f x) + v * (-lam - baseDiv (I := I) f x) :=
        add_le_add (mul_le_mul_of_nonneg_left h₁ hu) (mul_le_mul_of_nonneg_left h₂ hv)
    _ = (u + v) * (-lam - baseDiv (I := I) f x) := by ring
    _ = -lam - baseDiv (I := I) f x := by rw [huv, one_mul]

/-- The admissible parameter set `A_K(λ)` is compact whenever `Θ` is compact. -/
theorem isCompact_admissibleSet {p : ℕ} {f : (x : M) → TangentSpace I x}
    {ψ : M → EuclideanSpace ℝ (Fin p)} {Θ : Set (EuclideanSpace ℝ (Fin p))}
    (hΘ_comp : IsCompact Θ) (K : Set M) (lam : ℝ) :
    IsCompact (admissibleSet (I := I) f ψ Θ K lam) := by
  rw [admissibleSet_eq_iInter_halfspaces]
  refine hΘ_comp.inter_right (isClosed_biInter fun x _ ↦ ?_)
  exact isClosed_le (continuous_id.inner continuous_const) continuous_const

/-- Attainment of the constrained optimal contraction margin `q_K^*` over a nonempty compact set
`Θ`. -/
theorem exists_isMaxOn_contractionMargin {p : ℕ} {f : (x : M) → TangentSpace I x}
    {ψ : M → EuclideanSpace ℝ (Fin p)} {K : Set M} {Θ : Set (EuclideanSpace ℝ (Fin p))}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hΘ_ne : Θ.Nonempty) (hΘ_comp : IsCompact Θ)
    (ha : ContinuousOn (baseDiv (I := I) f) K) (hb : ContinuousOn (baseLie (I := I) f ψ) K) :
    ∃ θstar ∈ Θ, IsMaxOn (contractionMargin (I := I) f ψ K) Θ θstar :=
  hΘ_comp.exists_isMaxOn hΘ_ne (continuous_contractionMargin hK_ne hK_comp ha hb).continuousOn

/-- At any constrained maximizer `θ^* ∈ Θ`, `q_K(θ^*)` equals `q_K^*`. -/
theorem IsMaxOn.contractionMargin_eq_optimalMargin {p : ℕ} {f : (x : M) → TangentSpace I x}
    {ψ : M → EuclideanSpace ℝ (Fin p)} {K : Set M} {Θ : Set (EuclideanSpace ℝ (Fin p))}
    {θstar : EuclideanSpace ℝ (Fin p)} (hθstar : θstar ∈ Θ)
    (hmax : IsMaxOn (contractionMargin (I := I) f ψ K) Θ θstar) :
    contractionMargin (I := I) f ψ K θstar = optimalMargin (I := I) f ψ K Θ := by
  refine le_antisymm (le_csSup ?_ ⟨θstar, hθstar, rfl⟩) (csSup_le ⟨_, ⟨θstar, hθstar, rfl⟩⟩ ?_)
  · refine ⟨contractionMargin (I := I) f ψ K θstar, ?_⟩
    rintro _ ⟨θ, hθ, rfl⟩
    exact hmax hθ
  · rintro _ ⟨θ, hθ, rfl⟩
    exact hmax hθ

/-- Equivalence between maximizing `q_K` over `Θ` and solving the hypograph semi-infinite convex
program `max_{(θ, λ)} λ` subject to `θ ∈ Θ` and `a(x) + ⟪θ, b(x)⟫ + λ ≤ 0` for all `x ∈ K`. -/
theorem isMaxOn_contractionMargin_iff_semiInfiniteProgram {p : ℕ}
    {f : (x : M) → TangentSpace I x} {ψ : M → EuclideanSpace ℝ (Fin p)}
    {K : Set M} {Θ : Set (EuclideanSpace ℝ (Fin p))} (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    (ha : ContinuousOn (baseDiv (I := I) f) K) (hb : ContinuousOn (baseLie (I := I) f ψ) K)
    {θstar : EuclideanSpace ℝ (Fin p)} (hθstar : θstar ∈ Θ) (lamstar : ℝ) :
    (IsMaxOn (contractionMargin (I := I) f ψ K) Θ θstar ∧
        lamstar = contractionMargin (I := I) f ψ K θstar) ↔
      (∀ x ∈ K, baseDiv (I := I) f x + inner ℝ θstar (baseLie (I := I) f ψ x) + lamstar ≤ 0) ∧
        ∀ θ ∈ Θ, ∀ lam : ℝ,
          (∀ x ∈ K, baseDiv (I := I) f x + inner ℝ θ (baseLie (I := I) f ψ x) + lam ≤ 0) →
            lam ≤ lamstar := by
  constructor
  · rintro ⟨hmax, rfl⟩
    refine ⟨fun x hx ↦ ?_, fun θ hθ lam hfeas ↦ ?_⟩
    · have hle := contractionMargin_le hK_comp ha hb θstar hx
      rw [densityDiv_def] at hle
      linarith
    · have hle : lam ≤ contractionMargin (I := I) f ψ K θ := by
        refine le_contractionMargin hK_ne θ fun x hx ↦ ?_
        rw [densityDiv_def]
        linarith [hfeas x hx]
      exact hle.trans (hmax hθ)
  · rintro ⟨hfeas, hopt⟩
    have hle_star : lamstar ≤ contractionMargin (I := I) f ψ K θstar := by
      refine le_contractionMargin hK_ne θstar fun x hx ↦ ?_
      rw [densityDiv_def]
      linarith [hfeas x hx]
    have hge_all : ∀ θ ∈ Θ, contractionMargin (I := I) f ψ K θ ≤ lamstar := by
      intro θ hθ
      refine hopt θ hθ (contractionMargin (I := I) f ψ K θ) fun x hx ↦ ?_
      have hle := contractionMargin_le hK_comp ha hb θ hx
      rw [densityDiv_def] at hle
      linarith
    have heq : lamstar = contractionMargin (I := I) f ψ K θstar :=
      le_antisymm hle_star (hge_all θstar hθstar)
    exact ⟨fun θ hθ ↦ (hge_all θ hθ).trans_eq heq, heq⟩

private lemma oscillation_inner_eq_add_supEnvelope {p : ℕ}
    (ψ : M → EuclideanSpace ℝ (Fin p)) {K : Set M} (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    (hψ : ContinuousOn ψ K) (θ : EuclideanSpace ℝ (Fin p)) :
    oscillation K (fun x ↦ inner ℝ θ (ψ x)) =
      Optimization.supEnvelope K (fun x θ' ↦ inner ℝ θ' (ψ x)) θ +
        Optimization.supEnvelope K (fun x θ' ↦ inner ℝ θ' (-ψ x)) θ := by
  have h1 : ContinuousOn (fun x ↦ inner ℝ θ (ψ x)) K := continuousOn_const.inner hψ
  have h2 : ContinuousOn (fun x ↦ inner ℝ θ (-ψ x)) K := continuousOn_const.inner hψ.neg
  have hbdd1 : BddAbove ((fun x ↦ inner ℝ θ (ψ x)) '' K) :=
    (hK_comp.image_of_continuousOn h1).bddAbove
  have hbdd2 : BddAbove ((fun x ↦ inner ℝ θ (-ψ x)) '' K) :=
    (hK_comp.image_of_continuousOn h2).bddAbove
  have hbdd_inf : BddBelow ((fun x ↦ inner ℝ θ (ψ x)) '' K) :=
    (hK_comp.image_of_continuousOn h1).bddBelow
  have hneg : -sInf ((fun x ↦ inner ℝ θ (ψ x)) '' K) =
      sSup ((fun x ↦ inner ℝ θ (-ψ x)) '' K) := by
    refine le_antisymm ?_ ?_
    · rw [neg_le]
      refine le_csInf (hK_ne.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [neg_le, ← inner_neg_right]
      exact le_csSup hbdd2 ⟨x, hx, rfl⟩
    · refine csSup_le (hK_ne.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      rw [inner_neg_right, le_neg]
      exact csInf_le hbdd_inf ⟨x, hx, by simp⟩
  change sSup ((fun x ↦ inner ℝ θ (ψ x)) '' K) - sInf ((fun x ↦ inner ℝ θ (ψ x)) '' K) = _
  rw [sub_eq_add_neg, hneg, Optimization.supEnvelope_def, Optimization.supEnvelope_def]

private lemma convexOn_oscillation_inner {p : ℕ}
    (ψ : M → EuclideanSpace ℝ (Fin p)) {K : Set M} (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    (hψ : ContinuousOn ψ K) :
    ConvexOn ℝ Set.univ (fun θ : EuclideanSpace ℝ (Fin p) ↦
      oscillation K (fun x ↦ inner ℝ θ (ψ x))) := by
  have hlin (φ : M → EuclideanSpace ℝ (Fin p)) (hφ : ContinuousOn φ K) :
      ConvexOn ℝ Set.univ (Optimization.supEnvelope K (fun x θ' ↦ inner ℝ θ' (φ x))) := by
    refine Optimization.convexOn_supEnvelope convex_univ hK_ne hK_comp ?_ ?_
    · intro x _
      refine ⟨convex_univ, fun θ₁ _ θ₂ _ a b _ _ _ ↦ ?_⟩
      simp only [smul_eq_mul, inner_add_left, real_inner_smul_left, le_rfl]
    · intro θ _
      exact continuousOn_const.inner hφ
  have heq : (fun θ : EuclideanSpace ℝ (Fin p) ↦ oscillation K (fun x ↦ inner ℝ θ (ψ x))) =
      fun θ ↦ Optimization.supEnvelope K (fun x θ' ↦ inner ℝ θ' (ψ x)) θ +
        Optimization.supEnvelope K (fun x θ' ↦ inner ℝ θ' (-ψ x)) θ :=
    funext (oscillation_inner_eq_add_supEnvelope ψ hK_ne hK_comp hψ)
  rw [heq]
  exact (hlin ψ hψ).add (hlin (-ψ) hψ.neg)

/-- The conditioning-restricted parameter set `Θ_{κ_ρ}` is convex whenever `Θ` is convex. -/
theorem convex_conditioningRestrictedSet {p : ℕ} {ψ : M → EuclideanSpace ℝ (Fin p)}
    {Θ : Set (EuclideanSpace ℝ (Fin p))} {K : Set M} (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    (hΘ_conv : Convex ℝ Θ) (hψ : ContinuousOn ψ K) (kappa : ℝ) :
    Convex ℝ (conditioningRestrictedSet ψ Θ K kappa) := by
  have heq : conditioningRestrictedSet ψ Θ K kappa =
      Θ ∩ {θ | oscillation K (fun x ↦ inner ℝ θ (ψ x)) ≤ Real.log kappa} := rfl
  rw [heq]
  refine hΘ_conv.inter fun θ₁ h₁ θ₂ h₂ a b ha hb hab ↦ ?_
  have hosc := (convexOn_oscillation_inner ψ hK_ne hK_comp hψ).2 (mem_univ θ₁) (mem_univ θ₂)
    ha hb hab
  simp only [mem_ofPred_eq, smul_eq_mul] at h₁ h₂ hosc ⊢
  calc oscillation K (fun x ↦ inner ℝ (a • θ₁ + b • θ₂) (ψ x))
      ≤ a * oscillation K (fun x ↦ inner ℝ θ₁ (ψ x)) +
          b * oscillation K (fun x ↦ inner ℝ θ₂ (ψ x)) := hosc
    _ ≤ a * Real.log kappa + b * Real.log kappa :=
          add_le_add (mul_le_mul_of_nonneg_left h₁ ha) (mul_le_mul_of_nonneg_left h₂ hb)
    _ = (a + b) * Real.log kappa := by ring
    _ = Real.log kappa := by rw [hab, one_mul]

/-- The conditioning-restricted parameter set `Θ_{κ_ρ}` is compact whenever `Θ` is compact. -/
theorem isCompact_conditioningRestrictedSet {p : ℕ} {ψ : M → EuclideanSpace ℝ (Fin p)}
    {Θ : Set (EuclideanSpace ℝ (Fin p))} {K : Set M} (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    (hΘ_comp : IsCompact Θ) (hψ : ContinuousOn ψ K) (kappa : ℝ) :
    IsCompact (conditioningRestrictedSet ψ Θ K kappa) := by
  have hcont : Continuous (fun θ : EuclideanSpace ℝ (Fin p) ↦
      oscillation K (fun x ↦ inner ℝ θ (ψ x))) :=
    (convexOn_oscillation_inner ψ hK_ne hK_comp hψ).locallyLipschitz.continuous
  exact hΘ_comp.inter_right (isClosed_le hcont continuous_const)

/-- Whenever `Θ_{κ_ρ}` is nonempty, the conditioning-restricted max-margin problem attains its
optimum. -/
theorem exists_isMaxOn_conditioningRestrictedSet {p : ℕ} {f : (x : M) → TangentSpace I x}
    {ψ : M → EuclideanSpace ℝ (Fin p)} {Θ : Set (EuclideanSpace ℝ (Fin p))} {K : Set M}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hΘ_comp : IsCompact Θ)
    (ha : ContinuousOn (baseDiv (I := I) f) K) (hb : ContinuousOn (baseLie (I := I) f ψ) K)
    (hψ : ContinuousOn ψ K) (kappa : ℝ)
    (hne : (conditioningRestrictedSet ψ Θ K kappa).Nonempty) :
    ∃ θstar ∈ conditioningRestrictedSet ψ Θ K kappa,
      IsMaxOn (contractionMargin (I := I) f ψ K) (conditioningRestrictedSet ψ Θ K kappa) θstar :=
  (isCompact_conditioningRestrictedSet hK_ne hK_comp hΘ_comp hψ kappa).exists_isMaxOn hne
    (continuous_contractionMargin hK_ne hK_comp ha hb).continuousOn

end MarginStructure

section ActivePointOptimality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

private lemma subdifferential_densityDiv_eq {p : ℕ} (f : (x : M) → TangentSpace I x)
    (ψ : M → EuclideanSpace ℝ (Fin p)) (x : M) (θbar : EuclideanSpace ℝ (Fin p)) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin p)))
      (fun θ ↦ (densityDiv (I := I) f ψ θ x : EReal)) θbar =
      {baseLie (I := I) f ψ x} := by
  ext g
  rw [TauCeti.mem_subdifferential_coe_iff, mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun hg θ ↦ ?_⟩
  · have h1 := h (θbar + (g - baseLie (I := I) f ψ x))
    simp only [innerₗ_apply_apply, densityDiv_def, add_sub_cancel_left, inner_add_left,
      inner_sub_left, real_inner_self_eq_norm_sq] at h1
    have hcomm : inner ℝ (baseLie (I := I) f ψ x) g = inner ℝ g (baseLie (I := I) f ψ x) :=
      real_inner_comm _ _
    have hsq : ‖g - baseLie (I := I) f ψ x‖ ^ 2 =
        ‖g‖ ^ 2 - 2 * inner ℝ g (baseLie (I := I) f ψ x) +
          ‖baseLie (I := I) f ψ x‖ ^ 2 :=
      norm_sub_sq_real g (baseLie (I := I) f ψ x)
    have hnorm : ‖g - baseLie (I := I) f ψ x‖ ^ 2 ≤ 0 := by linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
      (by nlinarith [norm_nonneg (g - baseLie (I := I) f ψ x)]) (norm_nonneg _)))
  · rw [hg]
    simp only [innerₗ_apply_apply, densityDiv_def, inner_sub_left]
    linarith

private lemma activeSupSet_densityDiv_eq_activeSet {p : ℕ} {f : (x : M) → TangentSpace I x}
    {ψ : M → EuclideanSpace ℝ (Fin p)} {K : Set M} (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    (ha : ContinuousOn (baseDiv (I := I) f) K) (hb : ContinuousOn (baseLie (I := I) f ψ) K)
    (θbar : EuclideanSpace ℝ (Fin p)) :
    Optimization.activeSupSet K (fun x θ ↦ densityDiv (I := I) f ψ θ x) θbar =
      activeSet (I := I) f ψ K θbar := by
  ext x
  change (x ∈ K ∧
      densityDiv (I := I) f ψ θbar x =
        Optimization.supEnvelope K (fun x θ ↦ densityDiv (I := I) f ψ θ x) θbar) ↔
    (x ∈ K ∧
      -baseDiv (I := I) f x - inner ℝ θbar (baseLie (I := I) f ψ x) =
        contractionMargin (I := I) f ψ K θbar)
  rw [contractionMargin_eq_neg_supEnvelope hK_ne hK_comp ha hb θbar, densityDiv_def]
  refine and_congr_right fun _ ↦ ?_
  constructor <;> intro h <;> linarith

private lemma mem_convexHull_baseLie_activeSet_iff {p : ℕ} (f : (x : M) → TangentSpace I x)
    (ψ : M → EuclideanSpace ℝ (Fin p)) (K : Set M) (θbar : EuclideanSpace ℝ (Fin p))
    (g : EuclideanSpace ℝ (Fin p)) :
    g ∈ convexHull ℝ ((baseLie (I := I) f ψ) '' activeSet (I := I) f ψ K θbar) ↔
      ∃ (m : ℕ) (_ : m ≤ p + 1) (x : Fin m → M) (ν : Fin m → ℝ),
        (∀ i, x i ∈ activeSet (I := I) f ψ K θbar) ∧
        (∀ i, 0 ≤ ν i) ∧
        (∑ i, ν i = 1) ∧
        g = ∑ i, ν i • baseLie (I := I) f ψ (x i) := by
  classical
  constructor
  · intro hg
    rw [convexHull_eq_union] at hg
    simp only [mem_iUnion, exists_prop] at hg
    obtain ⟨t, ht_sub, ht_aff, hg_t⟩ := hg
    have hcard : Fintype.card t ≤ p + 1 := by
      have h1 := ht_aff.card_le_finrank_succ
      have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : t → EuclideanSpace ℝ (Fin p)))) ≤
          Module.finrank ℝ (EuclideanSpace ℝ (Fin p)) := Submodule.finrank_le _
      rw [finrank_euclideanSpace_fin] at h2
      omega
    set m := Fintype.card t
    let e : Fin m ≃ t := (Fintype.equivFin t).symm
    have hx_ex : ∀ i : Fin m,
        ∃ xi ∈ activeSet (I := I) f ψ K θbar, baseLie (I := I) f ψ xi = (e i).1 := by
      intro i
      exact ht_sub (e i).2
    choose x hxA hbx using hx_ex
    rw [t.convexHull_eq, mem_ofPred_eq] at hg_t
    obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := hg_t
    refine ⟨m, hcard, x, fun i ↦ w (e i).1, hxA, fun i ↦ hw_nn _ (e i).2, ?_, ?_⟩
    · rw [Equiv.sum_comp e (fun u : t ↦ w u.1), Finset.sum_coe_sort t w, hw_sum]
    · rw [t.centerMass_eq_of_sum_1 id hw_sum] at hw_eq
      simp only [id_eq] at hw_eq
      rw [← hw_eq, ← Finset.sum_coe_sort t (fun u ↦ w u • u),
        ← Equiv.sum_comp e (fun u : t ↦ w u.1 • u.1)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hbx i]
  · rintro ⟨m, _, x, ν, hxA, hν_nn, hν_sum, rfl⟩
    exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hν_nn i) hν_sum
      fun i _ ↦ subset_convexHull ℝ _ ⟨x i, hxA i, rfl⟩

/-- Finite active-point first-order optimality certificate: `θ̄ ∈ Θ` maximizes `q_K` over `Θ`
if and only if there exist at most `p + 1` active points `x_1, …, x_m ∈ X(θ̄)` and convex weights
`ν_i ≥ 0`, `∑ ν_i = 1` with `-∑ ν_i b(x_i) ∈ N_Θ(θ̄)`. -/
theorem isMaxOn_contractionMargin_iff_normalCone {p : ℕ} {f : (x : M) → TangentSpace I x}
    {ψ : M → EuclideanSpace ℝ (Fin p)} {K : Set M} {Θ : Set (EuclideanSpace ℝ (Fin p))}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hΘ_conv : Convex ℝ Θ)
    (ha : ContinuousOn (baseDiv (I := I) f) K) (hb : ContinuousOn (baseLie (I := I) f ψ) K)
    {θbar : EuclideanSpace ℝ (Fin p)} (hθbar : θbar ∈ Θ) :
    IsMaxOn (contractionMargin (I := I) f ψ K) Θ θbar ↔
      ∃ (m : ℕ) (_ : m ≤ p + 1) (x : Fin m → M) (ν : Fin m → ℝ),
        (∀ i, x i ∈ activeSet (I := I) f ψ K θbar) ∧
        (∀ i, 0 ≤ ν i) ∧
        (∑ i, ν i = 1) ∧
        -(∑ i, ν i • baseLie (I := I) f ψ (x i)) ∈ Optimization.normalCone Θ θbar := by
  let Φ : M → EuclideanSpace ℝ (Fin p) → ℝ := fun x θ ↦ densityDiv (I := I) f ψ θ x
  have hconv_Φ : ∀ x ∈ K, ConvexOn ℝ Set.univ (Φ x) := by
    intro x _
    refine ⟨convex_univ, fun θ₁ _ θ₂ _ a b _ _ hab ↦ ?_⟩
    simp only [Φ, densityDiv_def, smul_eq_mul, inner_add_left, real_inner_smul_left]
    calc baseDiv (I := I) f x +
            (a * inner ℝ θ₁ (baseLie (I := I) f ψ x) +
              b * inner ℝ θ₂ (baseLie (I := I) f ψ x))
        = (a + b) * baseDiv (I := I) f x +
            a * inner ℝ θ₁ (baseLie (I := I) f ψ x) +
            b * inner ℝ θ₂ (baseLie (I := I) f ψ x) := by rw [hab, one_mul]; ring
      _ ≤ a * (baseDiv (I := I) f x + inner ℝ θ₁ (baseLie (I := I) f ψ x)) +
            b * (baseDiv (I := I) f x + inner ℝ θ₂ (baseLie (I := I) f ψ x)) := by linarith
  have hcont_Φ : ∀ θ : EuclideanSpace ℝ (Fin p), ContinuousOn (fun x ↦ Φ x θ) K :=
    fun θ ↦ continuousOn_densityDiv ha hb θ
  have hconv_sup : ConvexOn ℝ Set.univ (Optimization.supEnvelope K Φ) :=
    Optimization.convexOn_supEnvelope convex_univ hK_ne hK_comp hconv_Φ fun θ _ ↦ hcont_Φ θ
  have hmax_iff_min : IsMaxOn (contractionMargin (I := I) f ψ K) Θ θbar ↔
      IsMinOn (Optimization.supEnvelope K Φ) Θ θbar := by
    have heq : Optimization.supEnvelope K Φ = fun θ ↦ -contractionMargin (I := I) f ψ K θ := by
      ext θ
      rw [contractionMargin_eq_neg_supEnvelope hK_ne hK_comp ha hb θ, neg_neg]
    rw [heq]
    exact ⟨fun h θ hθ ↦ neg_le_neg (h hθ), fun h θ hθ ↦ neg_le_neg_iff.mp (h hθ)⟩
  rw [hmax_iff_min,
    Optimization.isMinOn_iff_exists_neg_mem_normalCone_of_finiteDimensional hΘ_conv hconv_sup hθbar,
    Optimization.subdifferential_innerₗ_supEnvelope_eq_convexHull hK_ne hK_comp
      hconv_Φ hcont_Φ θbar]
  have hunion :
      (⋃ x ∈ Optimization.activeSupSet K Φ θbar,
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin p)))
          (fun θ ↦ (Φ x θ : EReal)) θbar) =
        (baseLie (I := I) f ψ) '' activeSet (I := I) f ψ K θbar := by
    rw [activeSupSet_densityDiv_eq_activeSet hK_ne hK_comp ha hb θbar]
    ext g
    dsimp only [Φ]
    simp only [mem_iUnion, exists_prop, mem_image, subdifferential_densityDiv_eq,
      mem_singleton_iff]
    exact ⟨fun ⟨x, hx, hg⟩ ↦ ⟨x, hx, hg.symm⟩, fun ⟨x, hx, hg⟩ ↦ ⟨x, hx, hg.symm⟩⟩
  rw [hunion]
  constructor
  · rintro ⟨g, hg, hneg⟩
    obtain ⟨m, hm, x, ν, hxA, hν_nn, hν_sum, rfl⟩ :=
      (mem_convexHull_baseLie_activeSet_iff f ψ K θbar g).mp hg
    exact ⟨m, hm, x, ν, hxA, hν_nn, hν_sum, hneg⟩
  · rintro ⟨m, hm, x, ν, hxA, hν_nn, hν_sum, hneg⟩
    exact ⟨∑ i, ν i • baseLie (I := I) f ψ (x i),
      (mem_convexHull_baseLie_activeSet_iff f ψ K θbar _).mpr
        ⟨m, hm, x, ν, hxA, hν_nn, hν_sum, rfl⟩, hneg⟩

private lemma normalCone_eq_singleton_zero_of_mem_interior {p : ℕ}
    {Θ : Set (EuclideanSpace ℝ (Fin p))} {θbar : EuclideanSpace ℝ (Fin p)}
    (hθbar : θbar ∈ interior Θ) :
    Optimization.normalCone Θ θbar = {0} := by
  ext v
  rw [Optimization.mem_normalCone_iff, mem_singleton_iff]
  refine ⟨fun ⟨_, hv⟩ ↦ ?_, fun hv ↦ ⟨interior_subset hθbar, fun _ _ ↦ by simp [hv]⟩⟩
  by_contra hv0
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior θbar hθbar
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  set y : EuclideanSpace ℝ (Fin p) := θbar + (r / (2 * ‖v‖)) • v
  have hy_mem : y ∈ Θ := by
    refine interior_subset (hr_ball ?_)
    rw [Metric.mem_ball, dist_eq_norm, show y - θbar = (r / (2 * ‖v‖)) • v by simp [y],
      norm_smul, Real.norm_of_nonneg (by positivity)]
    have hcalc : r / (2 * ‖v‖) * ‖v‖ = r / 2 := by field_simp [hv_pos.ne']
    linarith
  have hle := hv y hy_mem
  rw [show y - θbar = (r / (2 * ‖v‖)) • v by simp [y], real_inner_smul_right,
    real_inner_self_eq_norm_sq] at hle
  have hpos : 0 < r / (2 * ‖v‖) * ‖v‖ ^ 2 := by positivity
  linarith

/-- Interior balance characterization: when `θ̄ ∈ interior Θ`, `θ̄` maximizes `q_K` over `Θ` if and
only if `0` is a convex combination of at most `p + 1` active Lie derivatives `b(x_i)`. -/
theorem isMaxOn_contractionMargin_iff_balance_of_mem_interior {p : ℕ}
    {f : (x : M) → TangentSpace I x} {ψ : M → EuclideanSpace ℝ (Fin p)}
    {K : Set M} {Θ : Set (EuclideanSpace ℝ (Fin p))} (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    (hΘ_conv : Convex ℝ Θ) (ha : ContinuousOn (baseDiv (I := I) f) K)
    (hb : ContinuousOn (baseLie (I := I) f ψ) K) {θbar : EuclideanSpace ℝ (Fin p)}
    (hθbar : θbar ∈ interior Θ) :
    IsMaxOn (contractionMargin (I := I) f ψ K) Θ θbar ↔
      ∃ (m : ℕ) (_ : m ≤ p + 1) (x : Fin m → M) (ν : Fin m → ℝ),
        (∀ i, x i ∈ activeSet (I := I) f ψ K θbar) ∧
        (∀ i, 0 ≤ ν i) ∧
        (∑ i, ν i = 1) ∧
        ∑ i, ν i • baseLie (I := I) f ψ (x i) = 0 := by
  rw [isMaxOn_contractionMargin_iff_normalCone hK_ne hK_comp hΘ_conv ha hb (interior_subset hθbar),
    normalCone_eq_singleton_zero_of_mem_interior hθbar]
  simp only [mem_singleton_iff, neg_eq_zero]

end ActivePointOptimality

section MinimaxDuality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

private lemma isCompact_momentConvexHull {p : ℕ} {f : (x : M) → TangentSpace I x}
    {ψ : M → EuclideanSpace ℝ (Fin p)} {K : Set M} (hK_comp : IsCompact K)
    (ha : ContinuousOn (baseDiv (I := I) f) K) (hb : ContinuousOn (baseLie (I := I) f ψ) K) :
    IsCompact (momentConvexHull (I := I) f ψ K) :=
  (hK_comp.image_of_continuousOn (ha.prodMk hb)).convexHull

private lemma nonempty_momentConvexHull {p : ℕ} (f : (x : M) → TangentSpace I x)
    (ψ : M → EuclideanSpace ℝ (Fin p)) {K : Set M} (hK_ne : K.Nonempty) :
    (momentConvexHull (I := I) f ψ K).Nonempty :=
  (hK_ne.image _).convexHull

private lemma continuous_supportFun {p : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin p))}
    (hΘ_ne : Θ.Nonempty) (hΘ_comp : IsCompact Θ) :
    Continuous (supportFun Θ) := by
  set R := sSup ((fun θ : EuclideanSpace ℝ (Fin p) ↦ ‖θ‖) '' Θ)
  have hR_bdd : BddAbove ((fun θ : EuclideanSpace ℝ (Fin p) ↦ ‖θ‖) '' Θ) :=
    (hΘ_comp.image continuous_norm).bddAbove
  have hR_nonneg : 0 ≤ R := by
    obtain ⟨θ₀, hθ₀⟩ := hΘ_ne
    exact (norm_nonneg _).trans (le_csSup hR_bdd ⟨θ₀, hθ₀, rfl⟩)
  have hdiff (y₁ y₂ : EuclideanSpace ℝ (Fin p)) :
      supportFun Θ y₁ - supportFun Θ y₂ ≤ R * ‖y₁ - y₂‖ := by
    have hle : supportFun Θ y₁ ≤ supportFun Θ y₂ + R * ‖y₁ - y₂‖ := by
      refine csSup_le (hΘ_ne.image _) ?_
      rintro _ ⟨θ, hθ, rfl⟩
      have hcont : Continuous (fun θ' : EuclideanSpace ℝ (Fin p) ↦ inner ℝ θ' y₂) := by fun_prop
      have hbdd : BddAbove ((fun θ' : EuclideanSpace ℝ (Fin p) ↦ inner ℝ θ' y₂) '' Θ) :=
        (hΘ_comp.image hcont).bddAbove
      have h1 : inner ℝ θ y₂ ≤ supportFun Θ y₂ := le_csSup hbdd ⟨θ, hθ, rfl⟩
      have hθR : ‖θ‖ ≤ R := le_csSup hR_bdd ⟨θ, hθ, rfl⟩
      have h2 : inner ℝ θ (y₁ - y₂) ≤ R * ‖y₁ - y₂‖ :=
        (real_inner_le_norm θ (y₁ - y₂)).trans
          (mul_le_mul_of_nonneg_right hθR (norm_nonneg _))
      have hid : inner ℝ θ y₁ = inner ℝ θ y₂ + inner ℝ θ (y₁ - y₂) := by
        rw [← inner_add_right, add_sub_cancel]
      linarith
    linarith
  refine Metric.continuous_iff.mpr fun y ε hε ↦ ?_
  refine ⟨ε / (R + 1), div_pos hε (by positivity), fun y' hdist ↦ ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at hdist
  have h1 := hdiff y' y
  have h2 : supportFun Θ y - supportFun Θ y' ≤ R * ‖y' - y‖ := by
    simpa [norm_sub_rev] using hdiff y y'
  calc |supportFun Θ y' - supportFun Θ y|
      ≤ R * ‖y' - y‖ := abs_le.mpr ⟨by linarith, h1⟩
    _ ≤ (R + 1) * ‖y' - y‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (R + 1) * (ε / (R + 1)) := mul_lt_mul_of_pos_left hdist (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Finite-dimensional minimax duality: `q_K^* = inf_{(A, B) ∈ C_K} (-A + σ_Θ(-B))`. -/
theorem optimalMargin_eq_sInf_dual {p : ℕ} {f : (x : M) → TangentSpace I x}
    {ψ : M → EuclideanSpace ℝ (Fin p)} {K : Set M} {Θ : Set (EuclideanSpace ℝ (Fin p))}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hΘ_ne : Θ.Nonempty) (hΘ_comp : IsCompact Θ)
    (hΘ_conv : Convex ℝ Θ) (ha : ContinuousOn (baseDiv (I := I) f) K)
    (hb : ContinuousOn (baseLie (I := I) f ψ) K) :
    optimalMargin (I := I) f ψ K Θ =
      sInf ((fun pair : ℝ × EuclideanSpace ℝ (Fin p) ↦ -pair.1 + supportFun Θ (-pair.2)) ''
        momentConvexHull (I := I) f ψ K) := by
  let V := EuclideanSpace ℝ (Fin p)
  let X : Set (ℝ × V) := momentConvexHull (I := I) f ψ K
  let F : (ℝ × V) → V → ℝ := fun pair θ ↦ -pair.1 - inner ℝ θ pair.2
  have hX_ne : (momentConvexHull (I := I) f ψ K).Nonempty :=
    nonempty_momentConvexHull f ψ hK_ne
  have hX_comp : IsCompact (momentConvexHull (I := I) f ψ K) :=
    isCompact_momentConvexHull hK_comp ha hb
  have hX_conv : Convex ℝ X :=
    convex_convexHull ℝ ((fun x ↦ (baseDiv (I := I) f x, baseLie (I := I) f ψ x)) '' K)
  have hF_cont : Continuous (fun q : (ℝ × V) × V ↦ F q.1 q.2) :=
    (continuous_fst.comp continuous_fst).neg.sub
      (continuous_snd.inner (continuous_snd.comp continuous_fst))
  have hfy : ∀ θ ∈ Θ, LowerSemicontinuousOn (fun pair ↦ F pair θ) X := fun θ _ ↦
    (hF_cont.comp (continuous_id.prodMk continuous_const)).continuousOn.lowerSemicontinuousOn
  have hfy' : ∀ θ ∈ Θ, QuasiconvexOn ℝ X (fun pair ↦ F pair θ) := by
    intro θ _
    refine ConvexOn.quasiconvexOn ⟨hX_conv, fun p₁ _ p₂ _ a b _ _ hab ↦ ?_⟩
    simp only [F, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul,
      inner_add_right, real_inner_smul_right]
    linarith
  have hfx : ∀ pair ∈ X, UpperSemicontinuousOn (fun θ ↦ F pair θ) Θ := fun pair _ ↦
    (hF_cont.comp (continuous_const.prodMk continuous_id)).continuousOn.upperSemicontinuousOn
  have hfx' : ∀ pair ∈ X, QuasiconcaveOn ℝ Θ (fun θ ↦ F pair θ) := by
    intro pair _
    refine ConcaveOn.quasiconcaveOn ⟨hΘ_conv, fun θ₁ _ θ₂ _ a b _ _ hab ↦ ?_⟩
    simp only [F, smul_eq_mul, inner_add_left, real_inner_smul_left]
    calc a * (-pair.1 - inner ℝ θ₁ pair.2) + b * (-pair.1 - inner ℝ θ₂ pair.2)
        = (a + b) * (-pair.1) -
            (a * inner ℝ θ₁ pair.2 + b * inner ℝ θ₂ pair.2) := by ring
      _ = -pair.1 - (a * inner ℝ θ₁ pair.2 + b * inner ℝ θ₂ pair.2) := by rw [hab, one_mul]
      _ ≤ -pair.1 - (a * inner ℝ θ₁ pair.2 + b * inner ℝ θ₂ pair.2) := le_rfl
  let sup_y : ℝ × V → ℝ := fun pair ↦ -pair.1 + supportFun Θ (-pair.2)
  have hsup_y : ∀ pair ∈ X, IsLUB {F pair θ | θ ∈ Θ} (sup_y pair) := by
    intro pair _
    have hset : {F pair θ | θ ∈ Θ} = (fun θ ↦ -pair.1 + inner ℝ θ (-pair.2)) '' Θ := by
      ext y
      simp only [F, mem_ofPred_eq, mem_image, inner_neg_right]
      exact ⟨fun ⟨θ, hθ, hy⟩ ↦ ⟨θ, hθ, by linarith⟩, fun ⟨θ, hθ, hy⟩ ↦ ⟨θ, hθ, by linarith⟩⟩
    rw [hset]
    have hcont_inner : Continuous (fun θ : V ↦ inner ℝ θ (-pair.2)) :=
      continuous_id.inner continuous_const
    have hbdd : BddAbove ((fun θ : V ↦ inner ℝ θ (-pair.2)) '' Θ) :=
      (hΘ_comp.image hcont_inner).bddAbove
    refine ⟨?_, ?_⟩
    · rintro _ ⟨θ, hθ, rfl⟩
      exact add_le_add_right (le_csSup hbdd ⟨θ, hθ, rfl⟩) (-pair.1)
    · intro b hb_up
      have hle : supportFun Θ (-pair.2) ≤ b + pair.1 := by
        refine csSup_le (hΘ_ne.image _) ?_
        rintro _ ⟨θ, hθ, rfl⟩
        linarith [hb_up ⟨θ, hθ, rfl⟩]
      linarith
  let inf_sup : ℝ := sInf (sup_y '' X)
  have hinf_sup : IsGLB {sup_y pair | pair ∈ X} inf_sup := by
    have hset : {sup_y pair | pair ∈ X} = sup_y '' X := by
      ext y; rfl
    rw [hset]
    have hcont_sup : Continuous sup_y :=
      continuous_fst.neg.add ((continuous_supportFun hΘ_ne hΘ_comp).comp continuous_snd.neg)
    exact isGLB_csInf (hX_ne.image _) (hX_comp.image hcont_sup).bddBelow
  let inf_x : V → ℝ := contractionMargin (I := I) f ψ K
  have hinf_x : ∀ θ ∈ Θ, IsGLB {F pair θ | pair ∈ X} (inf_x θ) := by
    intro θ _
    have hset : {F pair θ | pair ∈ X} = (fun pair ↦ F pair θ) '' X := by
      ext y; rfl
    rw [hset]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨pair, hpair, rfl⟩
      have hconv_sub : Convex ℝ {q : ℝ × V | inf_x θ ≤ F q θ} := by
        intro q₁ hq₁ q₂ hq₂ a b ha hb hab
        simp only [F, inf_x, mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
          Prod.snd_add, smul_eq_mul, inner_add_right, real_inner_smul_right] at hq₁ hq₂ ⊢
        calc contractionMargin (I := I) f ψ K θ
            = (a + b) * contractionMargin (I := I) f ψ K θ := by rw [hab, one_mul]
          _ = a * contractionMargin (I := I) f ψ K θ +
                b * contractionMargin (I := I) f ψ K θ := by ring
          _ ≤ a * (-q₁.1 - inner ℝ θ q₁.2) + b * (-q₂.1 - inner ℝ θ q₂.2) :=
              add_le_add (mul_le_mul_of_nonneg_left hq₁ ha) (mul_le_mul_of_nonneg_left hq₂ hb)
          _ = -(a * q₁.1 + b * q₂.1) - (a * inner ℝ θ q₁.2 + b * inner ℝ θ q₂.2) := by ring
      have hsub_gen : (fun x ↦ (baseDiv (I := I) f x, baseLie (I := I) f ψ x)) '' K ⊆
          {q : ℝ × V | inf_x θ ≤ F q θ} := by
        rintro _ ⟨x, hx, rfl⟩
        rw [mem_ofPred_eq]
        dsimp only [F, inf_x]
        have hle := contractionMargin_le hK_comp ha hb θ hx
        rw [densityDiv_def] at hle
        linarith
      exact convexHull_min hsub_gen hconv_sub hpair
    · intro c hc_low
      refine le_contractionMargin hK_ne θ fun x hx ↦ ?_
      have hmem : (baseDiv (I := I) f x, baseLie (I := I) f ψ x) ∈ X :=
        subset_convexHull ℝ _ ⟨x, hx, rfl⟩
      have hle := hc_low ⟨_, hmem, rfl⟩
      simp only [F, densityDiv_def] at hle ⊢
      linarith
  let sup_inf : ℝ := optimalMargin (I := I) f ψ K Θ
  have hsup_inf : IsLUB {inf_x θ | θ ∈ Θ} sup_inf := by
    have hset : {inf_x θ | θ ∈ Θ} = inf_x '' Θ := by
      ext y; rfl
    rw [hset]
    exact isLUB_csSup (hΘ_ne.image _)
      (hΘ_comp.image (continuous_contractionMargin hK_ne hK_comp ha hb)).bddAbove
  exact (Sion.minimax hX_ne hX_comp hfy hfy' hΘ_conv hfx hfx' hX_conv
    sup_y hsup_y inf_sup hinf_sup inf_x hinf_x sup_inf hsup_inf).symm

/-- Attainment of the finite-dimensional minimax dual problem over `C_K`. -/
theorem exists_isMinOn_dual {p : ℕ} {f : (x : M) → TangentSpace I x}
    {ψ : M → EuclideanSpace ℝ (Fin p)} {K : Set M} {Θ : Set (EuclideanSpace ℝ (Fin p))}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hΘ_ne : Θ.Nonempty) (hΘ_comp : IsCompact Θ)
    (ha : ContinuousOn (baseDiv (I := I) f) K) (hb : ContinuousOn (baseLie (I := I) f ψ) K) :
    ∃ pair ∈ momentConvexHull (I := I) f ψ K,
      IsMinOn (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ -q.1 + supportFun Θ (-q.2))
        (momentConvexHull (I := I) f ψ K) pair := by
  have hcont : Continuous
      (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ -q.1 + supportFun Θ (-q.2)) :=
    continuous_fst.neg.add ((continuous_supportFun hΘ_ne hΘ_comp).comp continuous_snd.neg)
  exact (isCompact_momentConvexHull hK_comp ha hb).exists_isMinOn
    (nonempty_momentConvexHull f ψ hK_ne) hcont.continuousOn

/-- Any dual optimizer `(A^*, B^*) ∈ C_K` is a strictly positive convex combination of at most
`p + 2` pairs `(a(x_i), b(x_i))` supported on the active set `X(θ^*)` of any primal optimizer
`θ^* ∈ Θ`. -/
theorem exists_finite_support_of_isMinOn_dual {p : ℕ} {f : (x : M) → TangentSpace I x}
    {ψ : M → EuclideanSpace ℝ (Fin p)} {K : Set M} {Θ : Set (EuclideanSpace ℝ (Fin p))}
    (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hΘ_ne : Θ.Nonempty) (hΘ_comp : IsCompact Θ)
    (hΘ_conv : Convex ℝ Θ) (ha : ContinuousOn (baseDiv (I := I) f) K)
    (hb : ContinuousOn (baseLie (I := I) f ψ) K)
    {θstar : EuclideanSpace ℝ (Fin p)} (hθstar : θstar ∈ Θ)
    (hmax : IsMaxOn (contractionMargin (I := I) f ψ K) Θ θstar)
    {pair : ℝ × EuclideanSpace ℝ (Fin p)} (hpair : pair ∈ momentConvexHull (I := I) f ψ K)
    (hmin : IsMinOn (fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ -q.1 + supportFun Θ (-q.2))
      (momentConvexHull (I := I) f ψ K) pair) :
    ∃ (m : ℕ) (_ : m ≤ p + 2) (x : Fin m → M) (ν : Fin m → ℝ),
      (∀ i, x i ∈ activeSet (I := I) f ψ K θstar) ∧
      (∀ i, 0 < ν i) ∧
      (∑ i, ν i = 1) ∧
      pair = ∑ i, ν i • (baseDiv (I := I) f (x i), baseLie (I := I) f ψ (x i)) := by
  classical
  obtain ⟨ι, _, z, w, hz_range, hz_aff, hw_pos, hw_sum, hw_eq⟩ :=
    eq_pos_convex_span_of_mem_convexHull hpair
  have hcard : Fintype.card ι ≤ p + 2 := by
    have h1 := hz_aff.card_le_finrank_succ
    have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤
        Module.finrank ℝ (ℝ × EuclideanSpace ℝ (Fin p)) := Submodule.finrank_le _
    rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin] at h2
    omega
  set m := Fintype.card ι
  let e : Fin m ≃ ι := (Fintype.equivFin ι).symm
  have hx_ex : ∀ i : Fin m,
      ∃ xi ∈ K, (baseDiv (I := I) f xi, baseLie (I := I) f ψ xi) = z (e i) := by
    intro i
    exact hz_range ⟨e i, rfl⟩
  choose x hxK hzx using hx_ex
  let ν : Fin m → ℝ := fun i ↦ w (e i)
  have hν_pos : ∀ i, 0 < ν i := fun i ↦ hw_pos (e i)
  have hν_sum : ∑ i, ν i = 1 := by
    rw [Equiv.sum_comp e w, hw_sum]
  have hpair_eq : pair = ∑ i, ν i • (baseDiv (I := I) f (x i), baseLie (I := I) f ψ (x i)) := by
    rw [← hw_eq, ← Equiv.sum_comp e (fun j ↦ w j • z j)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [ν]
    rw [hzx i]
  have hdual_val : -pair.1 + supportFun Θ (-pair.2) = contractionMargin (I := I) f ψ K θstar := by
    have hmin_eq : -pair.1 + supportFun Θ (-pair.2) =
        sInf ((fun q : ℝ × EuclideanSpace ℝ (Fin p) ↦ -q.1 + supportFun Θ (-q.2)) ''
          momentConvexHull (I := I) f ψ K) := by
      have hC_ne : (momentConvexHull (I := I) f ψ K).Nonempty := ⟨pair, hpair⟩
      refine le_antisymm (le_csInf (hC_ne.image _) ?_)
        (csInf_le ?_ ⟨pair, hpair, rfl⟩)
      · rintro _ ⟨q, hq, rfl⟩
        exact hmin hq
      · refine ⟨-pair.1 + supportFun Θ (-pair.2), ?_⟩
        rintro _ ⟨q, hq, rfl⟩
        exact hmin hq
    rw [hmin_eq, ← optimalMargin_eq_sInf_dual hK_ne hK_comp hΘ_ne hΘ_comp hΘ_conv ha hb,
      IsMaxOn.contractionMargin_eq_optimalMargin hθstar hmax]
  have hsupp_ge : inner ℝ θstar (-pair.2) ≤ supportFun Θ (-pair.2) := by
    have hbdd : BddAbove ((fun θ : EuclideanSpace ℝ (Fin p) ↦ inner ℝ θ (-pair.2)) '' Θ) :=
      (hΘ_comp.image (continuous_id.inner continuous_const)).bddAbove
    exact le_csSup hbdd ⟨θstar, hθstar, rfl⟩
  have havg_le :
      ∑ i, ν i * (-baseDiv (I := I) f (x i) - inner ℝ θstar (baseLie (I := I) f ψ (x i))) ≤
        contractionMargin (I := I) f ψ K θstar := by
    have h1 : -pair.1 - inner ℝ θstar pair.2 ≤ contractionMargin (I := I) f ψ K θstar := by
      rw [inner_neg_right] at hsupp_ge
      linarith
    have hfst : pair.1 = ∑ i, ν i * baseDiv (I := I) f (x i) := by
      have h := congrArg Prod.fst hpair_eq
      simpa [Prod.fst_sum, smul_eq_mul] using h
    have hsnd : pair.2 = ∑ i, ν i • baseLie (I := I) f ψ (x i) := by
      have h := congrArg Prod.snd hpair_eq
      simpa [Prod.snd_sum] using h
    rw [hfst, hsnd, inner_sum] at h1
    have hsum_eq :
        -(∑ i, ν i * baseDiv (I := I) f (x i)) -
          ∑ i, inner ℝ θstar (ν i • baseLie (I := I) f ψ (x i)) =
        ∑ i, ν i * (-baseDiv (I := I) f (x i) - inner ℝ θstar (baseLie (I := I) f ψ (x i))) := by
      simp only [real_inner_smul_right, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rwa [hsum_eq] at h1
  refine ⟨m, hcard, x, ν, fun i ↦ ⟨hxK i, ?_⟩, hν_pos, hν_sum, hpair_eq⟩
  have hterm_ge : ∀ j : Fin m,
      contractionMargin (I := I) f ψ K θstar ≤
        -baseDiv (I := I) f (x j) - inner ℝ θstar (baseLie (I := I) f ψ (x j)) := by
    intro j
    have hle := contractionMargin_le hK_comp ha hb θstar (hxK j)
    rw [densityDiv_def] at hle
    linarith
  by_contra hne
  have hstrict : contractionMargin (I := I) f ψ K θstar <
      -baseDiv (I := I) f (x i) - inner ℝ θstar (baseLie (I := I) f ψ (x i)) :=
    lt_of_le_of_ne (hterm_ge i) (Ne.symm hne)
  have hsum_gt :
      ∑ j, ν j * contractionMargin (I := I) f ψ K θstar <
        ∑ j, ν j * (-baseDiv (I := I) f (x j) - inner ℝ θstar (baseLie (I := I) f ψ (x j))) :=
    Finset.sum_lt_sum (fun j _ ↦ mul_le_mul_of_nonneg_left (hterm_ge j) (hν_pos j).le)
      ⟨i, Finset.mem_univ i, mul_lt_mul_of_pos_left hstrict (hν_pos i)⟩
  rw [← Finset.sum_mul, hν_sum, one_mul] at hsum_gt
  linarith

end MinimaxDuality

section FiniteNetSampling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

private lemma pointwise_epsNet_bound {p : ℕ} {f : (x : M) → TangentSpace I x}
    {ψ : M → EuclideanSpace ℝ (Fin p)} {K : Set M} {G : Finset M} (hGK : (G : Set M) ⊆ K)
    {La Lb eps : ℝ} (hLa_nonneg : 0 ≤ La) (hLb_nonneg : 0 ≤ Lb)
    (hLa : ∀ x ∈ K, ∀ y ∈ K, |baseDiv (I := I) f x - baseDiv (I := I) f y| ≤ La * dist x y)
    (hLb : ∀ x ∈ K, ∀ y ∈ K, ‖baseLie (I := I) f ψ x - baseLie (I := I) f ψ y‖ ≤ Lb * dist x y)
    (hnet : ∀ x ∈ K, ∃ z ∈ G, dist x z ≤ eps) (θ : EuclideanSpace ℝ (Fin p))
    {x : M} (hx : x ∈ K) :
    ∃ z ∈ G,
      -densityDiv (I := I) f ψ θ z - (La + ‖θ‖ * Lb) * eps ≤ -densityDiv (I := I) f ψ θ x := by
  obtain ⟨z, hzG, hdist⟩ := hnet x hx
  have hzK : z ∈ K := hGK hzG
  refine ⟨z, hzG, ?_⟩
  have hdiff : -densityDiv (I := I) f ψ θ z - (-densityDiv (I := I) f ψ θ x) ≤
      (La + ‖θ‖ * Lb) * eps := by
    have hid : -densityDiv (I := I) f ψ θ z - (-densityDiv (I := I) f ψ θ x) =
        (baseDiv (I := I) f x - baseDiv (I := I) f z) +
          inner ℝ θ (baseLie (I := I) f ψ x - baseLie (I := I) f ψ z) := by
      simp only [densityDiv_def, inner_sub_right]
      ring
    rw [hid]
    have h1 : baseDiv (I := I) f x - baseDiv (I := I) f z ≤ La * dist x z :=
      (le_abs_self _).trans (hLa x hx z hzK)
    have h2 : inner ℝ θ (baseLie (I := I) f ψ x - baseLie (I := I) f ψ z) ≤
        ‖θ‖ * (Lb * dist x z) :=
      (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hLb x hx z hzK) (norm_nonneg θ))
    have hnonneg : 0 ≤ La + ‖θ‖ * Lb := by positivity
    calc (baseDiv (I := I) f x - baseDiv (I := I) f z) +
            inner ℝ θ (baseLie (I := I) f ψ x - baseLie (I := I) f ψ z)
        ≤ La * dist x z + ‖θ‖ * (Lb * dist x z) := add_le_add h1 h2
      _ = (La + ‖θ‖ * Lb) * dist x z := by ring
      _ ≤ (La + ‖θ‖ * Lb) * eps := mul_le_mul_of_nonneg_left hdist hnonneg
  linarith

/-- Finite `ε`-net contraction margin lower bound:
`q_K(θ) ≥ min_{z ∈ G_ε} [-a(z) - ⟪θ, b(z)⟫] - (L_a + ‖θ‖ L_b) ε`. -/
theorem contractionMargin_ge_epsNet {p : ℕ} {f : (x : M) → TangentSpace I x}
    {ψ : M → EuclideanSpace ℝ (Fin p)} {K : Set M} (hK_ne : K.Nonempty)
    {G : Finset M} (hGK : (G : Set M) ⊆ K) {La Lb eps : ℝ}
    (hLa_nonneg : 0 ≤ La) (hLb_nonneg : 0 ≤ Lb)
    (hLa : ∀ x ∈ K, ∀ y ∈ K, |baseDiv (I := I) f x - baseDiv (I := I) f y| ≤ La * dist x y)
    (hLb : ∀ x ∈ K, ∀ y ∈ K, ‖baseLie (I := I) f ψ x - baseLie (I := I) f ψ y‖ ≤ Lb * dist x y)
    (hnet : ∀ x ∈ K, ∃ z ∈ G, dist x z ≤ eps) (θ : EuclideanSpace ℝ (Fin p)) :
    contractionMargin (I := I) f ψ (G : Set M) θ - (La + ‖θ‖ * Lb) * eps ≤
      contractionMargin (I := I) f ψ K θ := by
  have hG_bdd : BddBelow ((fun z ↦ -densityDiv (I := I) f ψ θ z) '' (G : Set M)) :=
    (G.finite_toSet.image _).bddBelow
  refine le_contractionMargin hK_ne θ fun x hx ↦ ?_
  obtain ⟨z, hzG, hpt⟩ := pointwise_epsNet_bound hGK hLa_nonneg hLb_nonneg hLa hLb hnet θ hx
  have hGz : contractionMargin (I := I) f ψ (G : Set M) θ ≤ -densityDiv (I := I) f ψ θ z :=
    csInf_le hG_bdd ⟨z, hzG, rfl⟩
  linarith

/-- Finite-grid continuum certificate: if `a(z) + ⟪θ, b(z)⟫ ≤ -λ - (L_a + ‖θ‖ L_b) ε` on a finite
`ε`-net `G_ε ⊆ K`, then `D_θ f(x) ≤ -λ` on all of `K`. -/
theorem densityDiv_le_of_epsNet {p : ℕ} {f : (x : M) → TangentSpace I x}
    {ψ : M → EuclideanSpace ℝ (Fin p)} {K : Set M} {G : Finset M} (hGK : (G : Set M) ⊆ K)
    {La Lb eps lam : ℝ} (hLa_nonneg : 0 ≤ La) (hLb_nonneg : 0 ≤ Lb)
    (hLa : ∀ x ∈ K, ∀ y ∈ K, |baseDiv (I := I) f x - baseDiv (I := I) f y| ≤ La * dist x y)
    (hLb : ∀ x ∈ K, ∀ y ∈ K, ‖baseLie (I := I) f ψ x - baseLie (I := I) f ψ y‖ ≤ Lb * dist x y)
    (hnet : ∀ x ∈ K, ∃ z ∈ G, dist x z ≤ eps) {θ : EuclideanSpace ℝ (Fin p)}
    (hcert : ∀ z ∈ G, densityDiv (I := I) f ψ θ z ≤ -lam - (La + ‖θ‖ * Lb) * eps) :
    ∀ x ∈ K, densityDiv (I := I) f ψ θ x ≤ -lam := by
  intro x hx
  obtain ⟨z, hzG, hpt⟩ := pointwise_epsNet_bound hGK hLa_nonneg hLb_nonneg hLa hLb hnet θ hx
  have hz_cert := hcert z hzG
  linarith

/-- Uniform compact-domain finite-grid certificate using `R_Θ = sup_{θ ∈ Θ} ‖θ‖`:
if `a(z) + ⟪θ, b(z)⟫ ≤ -λ - (L_a + R_Θ L_b) ε` on `G_ε ⊆ K` for `θ ∈ Θ`, then `D_θ f ≤ -λ` on
all of `K`. -/
theorem densityDiv_le_of_epsNet_uniform {p : ℕ} {f : (x : M) → TangentSpace I x}
    {ψ : M → EuclideanSpace ℝ (Fin p)} {K : Set M} {Θ : Set (EuclideanSpace ℝ (Fin p))}
    (hΘ_comp : IsCompact Θ) {G : Finset M} (hGK : (G : Set M) ⊆ K)
    {La Lb eps lam : ℝ} (hLa_nonneg : 0 ≤ La) (hLb_nonneg : 0 ≤ Lb) (heps_nonneg : 0 ≤ eps)
    (hLa : ∀ x ∈ K, ∀ y ∈ K, |baseDiv (I := I) f x - baseDiv (I := I) f y| ≤ La * dist x y)
    (hLb : ∀ x ∈ K, ∀ y ∈ K, ‖baseLie (I := I) f ψ x - baseLie (I := I) f ψ y‖ ≤ Lb * dist x y)
    (hnet : ∀ x ∈ K, ∃ z ∈ G, dist x z ≤ eps) {θ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ Θ)
    (hcert : ∀ z ∈ G, densityDiv (I := I) f ψ θ z ≤
      -lam - (La + sSup ((fun θ' : EuclideanSpace ℝ (Fin p) ↦ ‖θ'‖) '' Θ) * Lb) * eps) :
    ∀ x ∈ K, densityDiv (I := I) f ψ θ x ≤ -lam := by
  have hR_bdd : BddAbove ((fun θ' : EuclideanSpace ℝ (Fin p) ↦ ‖θ'‖) '' Θ) :=
    (hΘ_comp.image continuous_norm).bddAbove
  have hθ_le : ‖θ‖ ≤ sSup ((fun θ' : EuclideanSpace ℝ (Fin p) ↦ ‖θ'‖) '' Θ) :=
    le_csSup hR_bdd ⟨θ, hθ, rfl⟩
  refine densityDiv_le_of_epsNet hGK hLa_nonneg hLb_nonneg hLa hLb hnet fun z hz ↦ ?_
  have hprod : ‖θ‖ * Lb ≤ sSup ((fun θ' : EuclideanSpace ℝ (Fin p) ↦ ‖θ'‖) '' Θ) * Lb :=
    mul_le_mul_of_nonneg_right hθ_le hLb_nonneg
  have hslack : (La + ‖θ‖ * Lb) * eps ≤
      (La + sSup ((fun θ' : EuclideanSpace ℝ (Fin p) ↦ ‖θ'‖) '' Θ) * Lb) * eps :=
    mul_le_mul_of_nonneg_right (by linarith) heps_nonneg
  linarith [hcert z hz]

end FiniteNetSampling

section PowerFamilyInterval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

private lemma lowerPowerBound_le_coe_iff {f : (x : M) → TangentSpace I x} (w : M → ℝ)
    (K : Set M) (lam α : ℝ) :
    lowerPowerBound (I := I) f w K lam ≤ (α : EReal) ↔
      ∀ x ∈ K, mvfderiv I (fun y ↦ Real.log (w y)) x (f x) < 0 →
        baseDiv (I := I) f x + α * mvfderiv I (fun y ↦ Real.log (w y)) x (f x) ≤ -lam := by
  change sSup _ ≤ _ ↔ _
  rw [sSup_le_iff]
  refine ⟨fun h x hx hb ↦ ?_, ?_⟩
  · have hle := h _ ⟨x, ⟨hx, hb⟩, rfl⟩
    rw [EReal.coe_le_coe_iff, div_le_iff_of_neg hb] at hle
    linarith
  · rintro h _ ⟨x, ⟨hx, hb⟩, rfl⟩
    rw [EReal.coe_le_coe_iff, div_le_iff_of_neg hb]
    linarith [h x hx hb]

private lemma coe_le_upperPowerBound_iff {f : (x : M) → TangentSpace I x} (w : M → ℝ)
    (K : Set M) (lam α : ℝ) :
    (α : EReal) ≤ upperPowerBound (I := I) f w K lam ↔
      ∀ x ∈ K, 0 < mvfderiv I (fun y ↦ Real.log (w y)) x (f x) →
        baseDiv (I := I) f x + α * mvfderiv I (fun y ↦ Real.log (w y)) x (f x) ≤ -lam := by
  change _ ≤ sInf _ ↔ _
  rw [le_sInf_iff]
  refine ⟨fun h x hx hb ↦ ?_, ?_⟩
  · have hle := h _ ⟨x, ⟨hx, hb⟩, rfl⟩
    rw [EReal.coe_le_coe_iff, le_div_iff₀ hb] at hle
    linarith
  · rintro h _ ⟨x, ⟨hx, hb⟩, rfl⟩
    rw [EReal.coe_le_coe_iff, le_div_iff₀ hb]
    linarith [h x hx hb]

/-- Under the zero-Lie-derivative compatibility condition `a(x) ≤ -λ` whenever `L_f(ln w)(x) = 0`,
the set `I_λ` of finite feasible power exponents coincides with `{α ∈ ℝ | L_λ ≤ α ≤ U_λ}`. -/
theorem feasiblePowerSet_eq_Icc_ereal {f : (x : M) → TangentSpace I x} (w : M → ℝ)
    (K : Set M) (lam : ℝ)
    (hzero : ∀ x ∈ K,
      mvfderiv I (fun y ↦ Real.log (w y)) x (f x) = 0 → baseDiv (I := I) f x ≤ -lam) :
    feasiblePowerSet (I := I) f w K lam =
      {α : ℝ | lowerPowerBound (I := I) f w K lam ≤ (α : EReal) ∧
        (α : EReal) ≤ upperPowerBound (I := I) f w K lam} := by
  ext α
  simp only [mem_ofPred_eq, lowerPowerBound_le_coe_iff, coe_le_upperPowerBound_iff]
  refine ⟨fun h ↦ ⟨fun x hx _ ↦ h x hx, fun x hx _ ↦ h x hx⟩, fun ⟨hL, hU⟩ x hx ↦ ?_⟩
  rcases lt_trichotomy (mvfderiv I (fun y ↦ Real.log (w y)) x (f x)) 0 with hneg | h0 | hpos
  · exact hL x hx hneg
  · rw [h0, mul_zero, add_zero]
    exact hzero x hx h0
  · exact hU x hx hpos

/-- If the zero-Lie-derivative compatibility condition fails at some point of `K`, then no finite
power exponent is feasible (`I_λ = ∅`). -/
theorem feasiblePowerSet_eq_empty_of_not_zeroCompat {f : (x : M) → TangentSpace I x} (w : M → ℝ)
    (K : Set M) (lam : ℝ)
    (hnot : ¬ ∀ x ∈ K,
      mvfderiv I (fun y ↦ Real.log (w y)) x (f x) = 0 → baseDiv (I := I) f x ≤ -lam) :
    feasiblePowerSet (I := I) f w K lam = ∅ := by
  push Not at hnot
  obtain ⟨x, hx, hb0, ha_gt⟩ := hnot
  ext α
  change (∀ y ∈ K, baseDiv (I := I) f y +
      α * mvfderiv I (fun z ↦ Real.log (w z)) y (f y) ≤ -lam) ↔ False
  simp only [iff_false, not_forall]
  refine ⟨x, hx, ?_⟩
  rw [hb0, mul_zero, add_zero]
  linarith

/-- Under zero-Lie-derivative compatibility, `I_λ` is nonempty if and only if `L_λ ≤ U_λ`,
`L_λ < +∞`, and `U_λ > -∞`. -/
theorem feasiblePowerSet_nonempty_iff {f : (x : M) → TangentSpace I x} (w : M → ℝ)
    (K : Set M) (lam : ℝ)
    (hzero : ∀ x ∈ K,
      mvfderiv I (fun y ↦ Real.log (w y)) x (f x) = 0 → baseDiv (I := I) f x ≤ -lam) :
    (feasiblePowerSet (I := I) f w K lam).Nonempty ↔
      lowerPowerBound (I := I) f w K lam ≤ upperPowerBound (I := I) f w K lam ∧
      lowerPowerBound (I := I) f w K lam < ⊤ ∧
      (⊥ : EReal) < upperPowerBound (I := I) f w K lam := by
  rw [feasiblePowerSet_eq_Icc_ereal w K lam hzero]
  set L := lowerPowerBound (I := I) f w K lam
  set U := upperPowerBound (I := I) f w K lam
  refine ⟨fun ⟨α, hLα, hαU⟩ ↦ ⟨hLα.trans hαU, hLα.trans_lt (EReal.coe_lt_top α),
    (EReal.bot_lt_coe α).trans_le hαU⟩, fun ⟨hLU, hL_top, hU_bot⟩ ↦ ?_⟩
  revert hLU hL_top hU_bot
  induction L <;> induction U <;> intro hLU hL_top hU_bot
  · exact absurd hU_bot (lt_irrefl _)
  · rename_i u
    exact ⟨u, bot_le, le_rfl⟩
  · exact ⟨0, bot_le, le_top⟩
  · exact absurd hU_bot (lt_irrefl _)
  · rename_i l u
    exact ⟨l, le_rfl, hLU⟩
  · rename_i l
    exact ⟨l, le_rfl, le_top⟩
  · exact absurd hL_top (lt_irrefl _)
  · exact absurd hL_top (lt_irrefl _)
  · exact absurd hL_top (lt_irrefl _)

/-- Constrained power-family feasibility on `[α_min, α_max]` intersects `I_λ` with
`[α_min, α_max]`, tightening the extended-real endpoints to `max L_λ α_min` and
`min U_λ α_max`. -/
theorem feasiblePowerSet_inter_Icc {f : (x : M) → TangentSpace I x} (w : M → ℝ)
    (K : Set M) (lam αmin αmax : ℝ)
    (hzero : ∀ x ∈ K,
      mvfderiv I (fun y ↦ Real.log (w y)) x (f x) = 0 → baseDiv (I := I) f x ≤ -lam) :
    feasiblePowerSet (I := I) f w K lam ∩ Set.Icc αmin αmax =
      {α : ℝ | max (lowerPowerBound (I := I) f w K lam) (αmin : EReal) ≤ (α : EReal) ∧
        (α : EReal) ≤ min (upperPowerBound (I := I) f w K lam) (αmax : EReal)} := by
  rw [feasiblePowerSet_eq_Icc_ereal w K lam hzero]
  ext α
  simp only [mem_inter_iff, mem_ofPred_eq, mem_Icc, max_le_iff, le_min_iff, EReal.coe_le_coe_iff]
  tauto

end PowerFamilyInterval

end Papers.arxiv_2610_06066
