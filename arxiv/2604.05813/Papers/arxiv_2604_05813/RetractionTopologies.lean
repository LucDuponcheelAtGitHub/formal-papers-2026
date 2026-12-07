module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Judyta Bąk, Joanna Garbulińska-Węgrzyn,
   and Michał Popławski, "Topological size of the set of universal and ultrahomogeneous
   retractions on the Urysohn space", arXiv:2604.05813 (v1),
   https://arxiv.org/abs/2604.05813v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or copyright holders is implied.
   See README.md. -/

public import Papers.arxiv_2604_05813.Equivalences
public import Papers.arxiv_2604_05813.DouchaExtension
public import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Topologies on the Space of 1-Lipschitz Retractions: Density, Non-Density, and Dichotomy

This module formalizes the topological properties of the space $\mathcal{R}(\mathbb{U})$ of
$1$-Lipschitz retractions on the Urysohn universal metric space $\mathbb{U}$ and its subspace
$\mathcal{U}(\mathbb{U})$ of universal and ultrahomogeneous $1$-Lipschitz retractions from
Section 4 of Bąk, Garbulińska-Węgrzyn, and Popławski (`arXiv:2604.05813v1`), under standard Lean
axioms.

## Main declarations

- `isOpen_basicPointwiseNhds`, `mem_nhds_pointwiseTopology_iff`, `isOpen_basicRetractNhds`,
  `mem_nhds_pointwiseRetractTopology_iff`, `basicUniformNhds_mem_nhds_uniformTopology`,
  `mem_nhds_uniformTopology_iff`: neighborhood bases $\mathcal{O}(U)_{X,\varepsilon}$,
  $W(U)_{X,\varepsilon}$, $V(U)_\varepsilon$ for $\tau_p$, $\tau_{pr}$, and $\tau_u$.
- `pointwiseRetractTopology_isInducing_continuousMap_prod`,
  `pointwiseRetractTopology_isEmbedding_continuousMap_prod`: topological embedding of
  $(\mathcal{R}(\mathbb{U}), \tau_{pr})$ into
  $C(\mathbb{U}, \mathbb{U}) \times C(\mathbb{U}, \mathbb{R})$ with the pointwise product
  topology via $R \mapsto (R, D_R)$.
- `pointwiseRetractTopology_le_pointwiseTopology`, `uniformTopology_le_pointwiseRetractTopology`,
  `uniformTopology_le_pointwiseTopology`: inclusion chain
  $\tau_p \subseteq \tau_{pr} \subseteq \tau_u$.
- `subspaceTopology_pointwiseRetract_eq_pointwise` (Remark 4.1): coincidence of
  $\tau_{pr}$ and $\tau_p$ on every fixed-retract slice $\mathcal{R}(\mathbb{U}, F)$.
- `const_notMem_universalRetractionSet`, `id_notMem_universalRetractionSet`,
  `exists_hypercube_retract`, `exists_separable_bounded_nonuniversal_retract`: non-universal
  $1$-Lipschitz retractions, including isometric copies of $[0, 1]^n$ ($1$-LAR retracts).
- `dense_universalRetractionSet_pointwiseRetract`, `dense_universalRetractionSet_pointwise`
  (Theorem 4.4): density of $\mathcal{U}(\mathbb{U})$ in $\mathcal{R}(\mathbb{U})$
  under $\tau_{pr}$ and $\tau_p$.
- `disjoint_basicUniformNhds_const_universalRetractionSet`,
  `not_dense_universalRetractionSet_uniform` (Proposition 4.6): non-density of
  $\mathcal{U}(\mathbb{U})$ in $\mathcal{R}(\mathbb{U})$ under $\tau_u$.
- `conjRetraction`, `dense_universalFixedRetract_iff_of_mem_family`,
  `dense_or_not_dense_universalFixedRetract` (Proposition 4.7),
  `dense_universalRetractionSet_in_union_of_exists_dense` (Corollary 4.8): autoisometric
  conjugation homeomorphisms across $\tau_p, \tau_{pr}, \tau_u$, the density/non-density dichotomy
  across $T = \{U[\mathbb{U}] : U \in \mathcal{U}(\mathbb{U})\}$, and slice-to-union density.

## Source correspondence

`main.tex` (`arXiv:2604.05813v1`):
- Section 4, topologies, bases, product embedding, and $\tau_p \subseteq \tau_{pr} \subseteq \tau_u$
  (lines 1367–1388).
- Section 4, Remark 4.1 (lines 1392–1394) and non-universal retracts
  (lines 1397–1399).
- Section 4, Theorem 4.4 (lines 1506–1529).
- Section 4, Proposition 4.6 (lines 1546–1557).
- Section 4, Proposition 4.7 (lines 1562–1569) and Corollary 4.8 (lines 1571–1577).
-/

public section

namespace Papers.arxiv_2604_05813

open Set Filter Topology Metric

/-! ### Topologies, Neighborhood Bases, Product Embedding, and Inclusions -/

private lemma continuous_eval_pointwise (x : CompleteUrysohn) :
    @Continuous _ _ pointwiseTopology _ (fun R : LipschitzRetraction ↦ R x) := by
  let : TopologicalSpace LipschitzRetraction := pointwiseTopology
  have h1 : Continuous (fun R : LipschitzRetraction ↦ (R : CompleteUrysohn → CompleteUrysohn)) :=
    @continuous_induced_dom _ _
      (fun R : LipschitzRetraction ↦ (R : CompleteUrysohn → CompleteUrysohn)) inferInstance
  exact (continuous_apply x).comp h1

private lemma continuous_prod_pointwiseRetract :
    @Continuous _ _ pointwiseRetractTopology _
      (fun R : LipschitzRetraction ↦ ((R : CompleteUrysohn → CompleteUrysohn), retractDist R)) :=
  @continuous_induced_dom _ _
    (fun R : LipschitzRetraction ↦ ((R : CompleteUrysohn → CompleteUrysohn), retractDist R))
    inferInstance

private lemma continuous_eval_pointwiseRetract (x : CompleteUrysohn) :
    @Continuous _ _ pointwiseRetractTopology _ (fun R : LipschitzRetraction ↦ R x) := by
  let : TopologicalSpace LipschitzRetraction := pointwiseRetractTopology
  exact (continuous_apply x).comp (continuous_fst.comp continuous_prod_pointwiseRetract)

private lemma continuous_retractDist_eval_pointwiseRetract (x : CompleteUrysohn) :
    @Continuous _ _ pointwiseRetractTopology _
      (fun R : LipschitzRetraction ↦ retractDist R x) := by
  let : TopologicalSpace LipschitzRetraction := pointwiseRetractTopology
  exact (continuous_apply x).comp (continuous_snd.comp continuous_prod_pointwiseRetract)

/-- Basic pointwise neighborhoods $\mathcal{O}(U)_{X,\varepsilon}$ are open in $\tau_p$. -/
theorem isOpen_basicPointwiseNhds (U : LipschitzRetraction) (X : Finset CompleteUrysohn) (ε : ℝ) :
    @IsOpen _ pointwiseTopology (basicPointwiseNhds U X ε) := by
  let : TopologicalSpace LipschitzRetraction := pointwiseTopology
  have heq : basicPointwiseNhds U X ε =
      ⋂ x ∈ X, (fun R : LipschitzRetraction ↦ R x) ⁻¹' Metric.ball (U x) ε := by
    ext R; simp [Metric.mem_ball]
  rw [heq]
  exact X.finite_toSet.isOpen_biInter fun x _ ↦
    Metric.isOpen_ball.preimage (continuous_eval_pointwise x)

/-- Every $\mathcal{O}(U)_{X,\varepsilon}$ with $0 < \varepsilon$ is a $\tau_p$-neighborhood
of `U`. -/
theorem basicPointwiseNhds_mem_nhds_pointwiseTopology (U : LipschitzRetraction)
    (X : Finset CompleteUrysohn) {ε : ℝ} (hε : 0 < ε) :
    basicPointwiseNhds U X ε ∈ @nhds _ pointwiseTopology U :=
  @IsOpen.mem_nhds _ pointwiseTopology _ _ (isOpen_basicPointwiseNhds U X ε)
    fun x _ ↦ by simpa using hε

/-- The sets $\mathcal{O}(U)_{X,\varepsilon}$ ($X \subset \mathbb{U}$ finite, $\varepsilon > 0$)
form a neighborhood basis at `U` in the pointwise convergence topology $\tau_p$. -/
theorem mem_nhds_pointwiseTopology_iff (U : LipschitzRetraction) (S : Set LipschitzRetraction) :
    S ∈ @nhds _ pointwiseTopology U ↔
      ∃ (X : Finset CompleteUrysohn) (ε : ℝ), 0 < ε ∧ basicPointwiseNhds U X ε ⊆ S := by
  classical
  constructor
  · intro hS
    rw [pointwiseTopology_def, nhds_induced, Filter.mem_comap] at hS
    obtain ⟨T, hT, hTS⟩ := hS
    rw [nhds_pi, Filter.mem_pi] at hT
    obtain ⟨I, hIfin, p, hp, hpT⟩ := hT
    have hball : ∀ x : I, ∃ ε : ℝ, 0 < ε ∧ Metric.ball (U x.1) ε ⊆ p x.1 := fun x ↦
      Metric.mem_nhds_iff.mp (hp x.1)
    choose r hr_pos hr_sub using hball
    let X : Finset CompleteUrysohn := hIfin.toFinset
    by_cases hX : X = ∅
    · refine ⟨∅, 1, zero_lt_one, fun R _ ↦ hTS (hpT fun x hx ↦ ?_)⟩
      have hxX : x ∈ X := hIfin.mem_toFinset.mpr hx
      rw [hX] at hxX
      exact absurd hxX (Finset.notMem_empty x)
    · have hXne : X.attach.Nonempty :=
        Finset.attach_nonempty_iff.mpr (Finset.nonempty_iff_ne_empty.mpr hX)
      let ε : ℝ := X.attach.inf' hXne fun x ↦ r ⟨x.1, hIfin.mem_toFinset.mp x.2⟩
      have hε : 0 < ε := by
        rw [Finset.lt_inf'_iff]; exact fun x _ ↦ hr_pos _
      refine ⟨X, ε, hε, fun R hR ↦ hTS (hpT fun x hx ↦ ?_)⟩
      have hxX : x ∈ X := hIfin.mem_toFinset.mpr hx
      have hle : ε ≤ r ⟨x, hx⟩ :=
        Finset.inf'_le (f := fun y : {z // z ∈ X} ↦ r ⟨y.1, hIfin.mem_toFinset.mp y.2⟩)
          (Finset.mem_attach _ ⟨x, hxX⟩)
      exact hr_sub ⟨x, hx⟩ (lt_of_lt_of_le (hR x hxX) hle)
  · rintro ⟨X, ε, hε, hsub⟩
    exact Filter.mem_of_superset (basicPointwiseNhds_mem_nhds_pointwiseTopology U X hε) hsub

/-- Basic pointwise retract neighborhoods $W(U)_{X,\varepsilon}$ are open in $\tau_{pr}$. -/
theorem isOpen_basicRetractNhds (U : LipschitzRetraction) (X : Finset CompleteUrysohn) (ε : ℝ) :
    @IsOpen _ pointwiseRetractTopology (basicRetractNhds U X ε) := by
  let : TopologicalSpace LipschitzRetraction := pointwiseRetractTopology
  have heq : basicRetractNhds U X ε =
      ⋂ x ∈ X, ((fun R : LipschitzRetraction ↦ R x) ⁻¹' Metric.ball (U x) ε ∩
        (fun R : LipschitzRetraction ↦ retractDist R x) ⁻¹' Metric.ball (retractDist U x) ε) := by
    ext R; simp [Metric.mem_ball, Real.dist_eq]
  rw [heq]
  exact X.finite_toSet.isOpen_biInter fun x _ ↦
    (Metric.isOpen_ball.preimage (continuous_eval_pointwiseRetract x)).inter
      (Metric.isOpen_ball.preimage (continuous_retractDist_eval_pointwiseRetract x))

/-- Every $W(U)_{X,\varepsilon}$ with $0 < \varepsilon$ is a $\tau_{pr}$-neighborhood
of `U`. -/
theorem basicRetractNhds_mem_nhds_pointwiseRetractTopology (U : LipschitzRetraction)
    (X : Finset CompleteUrysohn) {ε : ℝ} (hε : 0 < ε) :
    basicRetractNhds U X ε ∈ @nhds _ pointwiseRetractTopology U :=
  @IsOpen.mem_nhds _ pointwiseRetractTopology _ _ (isOpen_basicRetractNhds U X ε)
    fun x _ ↦ by simpa using hε

/-- The sets $W(U)_{X,\varepsilon}$ ($X \subset \mathbb{U}$ finite, $\varepsilon > 0$) form a
neighborhood basis at `U` in the pointwise retract convergence topology $\tau_{pr}$. -/
theorem mem_nhds_pointwiseRetractTopology_iff (U : LipschitzRetraction)
    (S : Set LipschitzRetraction) :
    S ∈ @nhds _ pointwiseRetractTopology U ↔
      ∃ (X : Finset CompleteUrysohn) (ε : ℝ), 0 < ε ∧ basicRetractNhds U X ε ⊆ S := by
  classical
  constructor
  · intro hS
    rw [pointwiseRetractTopology_def, nhds_induced, Filter.mem_comap] at hS
    obtain ⟨T, hT, hTS⟩ := hS
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hT
    obtain ⟨T₁, hT₁, T₂, hT₂, hT₁₂⟩ := hT
    rw [nhds_pi, Filter.mem_pi] at hT₁ hT₂
    obtain ⟨I₁, hI₁fin, p₁, hp₁, hp₁T₁⟩ := hT₁
    obtain ⟨I₂, hI₂fin, p₂, hp₂, hp₂T₂⟩ := hT₂
    have hb₁ : ∀ x : I₁, ∃ ε : ℝ, 0 < ε ∧ Metric.ball (U x.1) ε ⊆ p₁ x.1 := fun x ↦
      Metric.mem_nhds_iff.mp (hp₁ x.1)
    have hb₂ : ∀ x : I₂, ∃ ε : ℝ, 0 < ε ∧ Metric.ball (retractDist U x.1) ε ⊆ p₂ x.1 := fun x ↦
      Metric.mem_nhds_iff.mp (hp₂ x.1)
    choose r₁ hr₁_pos hr₁_sub using hb₁
    choose r₂ hr₂_pos hr₂_sub using hb₂
    let X₁ : Finset CompleteUrysohn := hI₁fin.toFinset
    let X₂ : Finset CompleteUrysohn := hI₂fin.toFinset
    let X : Finset CompleteUrysohn := X₁ ∪ X₂
    let ε₁ : ℝ := if h₁ : X₁.attach.Nonempty then
      X₁.attach.inf' h₁ fun x ↦ r₁ ⟨x.1, hI₁fin.mem_toFinset.mp x.2⟩ else 1
    let ε₂ : ℝ := if h₂ : X₂.attach.Nonempty then
      X₂.attach.inf' h₂ fun x ↦ r₂ ⟨x.1, hI₂fin.mem_toFinset.mp x.2⟩ else 1
    have hε₁ : 0 < ε₁ := by
      dsimp only [ε₁]; split_ifs with h₁
      · rw [Finset.lt_inf'_iff]; exact fun x _ ↦ hr₁_pos _
      · exact zero_lt_one
    have hε₂ : 0 < ε₂ := by
      dsimp only [ε₂]; split_ifs with h₂
      · rw [Finset.lt_inf'_iff]; exact fun x _ ↦ hr₂_pos _
      · exact zero_lt_one
    refine ⟨X, min ε₁ ε₂, lt_min hε₁ hε₂, fun R hR ↦ hTS (hT₁₂ (Set.mk_mem_prod ?_ ?_))⟩
    · refine hp₁T₁ fun x hx ↦ ?_
      have hx₁ : x ∈ X₁ := hI₁fin.mem_toFinset.mpr hx
      have hne : X₁.attach.Nonempty := ⟨⟨x, hx₁⟩, Finset.mem_attach _ _⟩
      have hle : ε₁ ≤ r₁ ⟨x, hx⟩ := by
        dsimp only [ε₁]; split_ifs
        exact Finset.inf'_le (f := fun y : {z // z ∈ X₁} ↦ r₁ ⟨y.1, hI₁fin.mem_toFinset.mp y.2⟩)
          (Finset.mem_attach _ ⟨x, hx₁⟩)
      exact hr₁_sub ⟨x, hx⟩
        (lt_of_lt_of_le (hR x (Finset.mem_union_left _ hx₁)).1 ((min_le_left _ _).trans hle))
    · refine hp₂T₂ fun x hx ↦ ?_
      have hx₂ : x ∈ X₂ := hI₂fin.mem_toFinset.mpr hx
      have hne : X₂.attach.Nonempty := ⟨⟨x, hx₂⟩, Finset.mem_attach _ _⟩
      have hle : ε₂ ≤ r₂ ⟨x, hx⟩ := by
        dsimp only [ε₂]; split_ifs
        exact Finset.inf'_le (f := fun y : {z // z ∈ X₂} ↦ r₂ ⟨y.1, hI₂fin.mem_toFinset.mp y.2⟩)
          (Finset.mem_attach _ ⟨x, hx₂⟩)
      have hdist : dist (retractDist R x) (retractDist U x) < r₂ ⟨x, hx⟩ := by
        rw [Real.dist_eq]
        exact lt_of_lt_of_le (hR x (Finset.mem_union_right _ hx₂)).2 ((min_le_right _ _).trans hle)
      exact hr₂_sub ⟨x, hx⟩ hdist
  · rintro ⟨X, ε, hε, hsub⟩
    exact Filter.mem_of_superset (basicRetractNhds_mem_nhds_pointwiseRetractTopology U X hε) hsub

/-- Filter basis characterization of `@nhds _ uniformTopology U` via `basicUniformNhds U ε`. -/
theorem nhds_basis_uniformTopology (U : LipschitzRetraction) :
    (@nhds _ uniformTopology U).HasBasis (fun ε : ℝ ↦ 0 < ε) (basicUniformNhds U) := by
  rw [uniformTopology_def, nhds_induced]
  have hb := UniformFun.hasBasis_nhds_of_basis CompleteUrysohn CompleteUrysohn
    (UniformFun.ofFun (U : CompleteUrysohn → CompleteUrysohn)) Metric.uniformity_basis_dist
  convert hb.comap (fun R : LipschitzRetraction ↦
    UniformFun.ofFun (R : CompleteUrysohn → CompleteUrysohn)) using 1
  ext ε R
  simp [UniformFun.gen, dist_comm]

/-- Every $V(U)_\varepsilon$ with $0 < \varepsilon$ is a $\tau_u$-neighborhood of `U`. -/
theorem basicUniformNhds_mem_nhds_uniformTopology (U : LipschitzRetraction) {ε : ℝ} (hε : 0 < ε) :
    basicUniformNhds U ε ∈ @nhds _ uniformTopology U :=
  (nhds_basis_uniformTopology U).mem_of_mem hε

/-- The sets $V(U)_\varepsilon$ ($\varepsilon > 0$) form a neighborhood basis at `U` in the
uniform convergence topology $\tau_u$. -/
theorem mem_nhds_uniformTopology_iff (U : LipschitzRetraction) (S : Set LipschitzRetraction) :
    S ∈ @nhds _ uniformTopology U ↔ ∃ ε : ℝ, 0 < ε ∧ basicUniformNhds U ε ⊆ S :=
  (nhds_basis_uniformTopology U).mem_iff

/-- Pointwise product topology on $C(\mathbb{U}, \mathbb{U}) \times C(\mathbb{U}, \mathbb{R})$
induced by evaluation `(f, g) ↦ (⇑f, ⇑g)`. -/
@[instance_reducible]
noncomputable def continuousMapProdPointwiseTopology :
    TopologicalSpace (C(CompleteUrysohn, CompleteUrysohn) × C(CompleteUrysohn, ℝ)) :=
  TopologicalSpace.induced
    (fun p : C(CompleteUrysohn, CompleteUrysohn) × C(CompleteUrysohn, ℝ) ↦
      ((p.1 : CompleteUrysohn → CompleteUrysohn), (p.2 : CompleteUrysohn → ℝ)))
    inferInstance

/-- The map $R \mapsto (R, D_R)$ from $(\mathcal{R}(\mathbb{U}), \tau_{pr})$ into
$C(\mathbb{U}, \mathbb{U}) \times C(\mathbb{U}, \mathbb{R})$ equipped with the pointwise product
topology is topologically inducing. -/
theorem pointwiseRetractTopology_isInducing_continuousMap_prod :
    @Topology.IsInducing LipschitzRetraction
      (C(CompleteUrysohn, CompleteUrysohn) × C(CompleteUrysohn, ℝ))
      pointwiseRetractTopology
      continuousMapProdPointwiseTopology
      (fun R ↦
        (⟨R, R.continuous⟩, ⟨retractDist R, (lipschitzWith_one_retractDist R).continuous⟩)) :=
  @Topology.IsInducing.mk _ _ pointwiseRetractTopology continuousMapProdPointwiseTopology _
    (by
      rw [pointwiseRetractTopology_def, continuousMapProdPointwiseTopology, induced_compose]
      rfl)

/-- The map $R \mapsto (R, D_R)$ from $(\mathcal{R}(\mathbb{U}), \tau_{pr})$ into
$C(\mathbb{U}, \mathbb{U}) \times C(\mathbb{U}, \mathbb{R})$ equipped with the pointwise product
topology is a topological embedding. -/
theorem pointwiseRetractTopology_isEmbedding_continuousMap_prod :
    @Topology.IsEmbedding LipschitzRetraction
      (C(CompleteUrysohn, CompleteUrysohn) × C(CompleteUrysohn, ℝ))
      pointwiseRetractTopology
      continuousMapProdPointwiseTopology
      (fun R ↦
        (⟨R, R.continuous⟩, ⟨retractDist R, (lipschitzWith_one_retractDist R).continuous⟩)) :=
  @Topology.IsEmbedding.mk _ _ pointwiseRetractTopology continuousMapProdPointwiseTopology _
    pointwiseRetractTopology_isInducing_continuousMap_prod
    fun _ _ h ↦ LipschitzRetraction.ext
      (congrArg (fun p : C(CompleteUrysohn, CompleteUrysohn) × C(CompleteUrysohn, ℝ) ↦
        (p.1 : CompleteUrysohn → CompleteUrysohn)) h)

/-- $\tau_p \subseteq \tau_{pr}$: `pointwiseRetractTopology` is finer than `pointwiseTopology`. -/
theorem pointwiseRetractTopology_le_pointwiseTopology :
    pointwiseRetractTopology ≤ pointwiseTopology := by
  let : TopologicalSpace LipschitzRetraction := pointwiseRetractTopology
  rw [pointwiseTopology_def, ← continuous_iff_le_induced]
  exact continuous_fst.comp continuous_prod_pointwiseRetract

/-- Every $\tau_p$-open set in $\mathcal{R}(\mathbb{U})$ is $\tau_{pr}$-open. -/
theorem isOpen_pointwiseRetractTopology_of_isOpen_pointwiseTopology
    {s : Set LipschitzRetraction} (hs : @IsOpen _ pointwiseTopology s) :
    @IsOpen _ pointwiseRetractTopology s :=
  pointwiseRetractTopology_le_pointwiseTopology s hs

/-- For every finite $X \subset \mathbb{U}$ and $\varepsilon > 0$,
$V(U)_{\varepsilon/2} \subseteq W(U)_{X,\varepsilon}$. -/
theorem basicUniformNhds_subset_basicRetractNhds (U : LipschitzRetraction)
    (X : Finset CompleteUrysohn) {ε : ℝ} (hε : 0 < ε) :
    basicUniformNhds U (ε / 2) ⊆ basicRetractNhds U X ε := by
  intro R hR x _
  refine ⟨lt_trans (hR x) (half_lt_self hε), ?_⟩
  have hle1 : retractDist R x - ε / 2 ≤ retractDist U x := by
    rw [retractDist_def U, Metric.le_infDist ⟨U x, Set.mem_range_self x⟩]
    rintro _ ⟨y, rfl⟩
    have htri : dist x (R y) ≤ dist x (U y) + dist (U y) (R y) := dist_triangle _ _ _
    have hre : retractDist R x ≤ dist x (R y) := retractDist_le_dist_apply R x y
    rw [dist_comm (U y) (R y)] at htri
    linarith [(hR y).le]
  have hle2 : retractDist U x - ε / 2 ≤ retractDist R x := by
    rw [retractDist_def R, Metric.le_infDist ⟨R x, Set.mem_range_self x⟩]
    rintro _ ⟨y, rfl⟩
    have htri : dist x (U y) ≤ dist x (R y) + dist (R y) (U y) := dist_triangle _ _ _
    have hue : retractDist U x ≤ dist x (U y) := retractDist_le_dist_apply U x y
    linarith [(hR y).le]
  rw [abs_lt]
  constructor <;> linarith

/-- $\tau_{pr} \subseteq \tau_u$: `uniformTopology` is finer than `pointwiseRetractTopology`. -/
theorem uniformTopology_le_pointwiseRetractTopology :
    uniformTopology ≤ pointwiseRetractTopology := by
  intro s hs
  rw [@isOpen_iff_mem_nhds _ uniformTopology]
  intro U hU
  obtain ⟨X, ε, hε, hsub⟩ :=
    (mem_nhds_pointwiseRetractTopology_iff U s).mp
      (@IsOpen.mem_nhds _ pointwiseRetractTopology _ _ hs hU)
  exact Filter.mem_of_superset (basicUniformNhds_mem_nhds_uniformTopology U (half_pos hε))
    ((basicUniformNhds_subset_basicRetractNhds U X hε).trans hsub)

/-- Every $\tau_{pr}$-open set in $\mathcal{R}(\mathbb{U})$ is $\tau_u$-open. -/
theorem isOpen_uniformTopology_of_isOpen_pointwiseRetractTopology
    {s : Set LipschitzRetraction} (hs : @IsOpen _ pointwiseRetractTopology s) :
    @IsOpen _ uniformTopology s :=
  uniformTopology_le_pointwiseRetractTopology s hs

/-- $\tau_p \subseteq \tau_u$: `uniformTopology` is finer than `pointwiseTopology`. -/
theorem uniformTopology_le_pointwiseTopology :
    uniformTopology ≤ pointwiseTopology :=
  le_trans uniformTopology_le_pointwiseRetractTopology pointwiseRetractTopology_le_pointwiseTopology

/-- Every $\tau_p$-open set in $\mathcal{R}(\mathbb{U})$ is $\tau_u$-open. -/
theorem isOpen_uniformTopology_of_isOpen_pointwiseTopology
    {s : Set LipschitzRetraction} (hs : @IsOpen _ pointwiseTopology s) :
    @IsOpen _ uniformTopology s :=
  uniformTopology_le_pointwiseTopology s hs

/-! ### Coincidence on Fixed-Retract Slices (Remark 4.1) and Non-Universal Retracts -/

/-- **Remark 4.1**: on any fixed-retract slice $\mathcal{R}(\mathbb{U}, F)$, the
subspace topologies induced by $\tau_{pr}$ and $\tau_p$ coincide. -/
theorem subspaceTopology_pointwiseRetract_eq_pointwise (F : Set CompleteUrysohn) :
    subspaceTopology pointwiseRetractTopology (FixedRetractSet F) =
      subspaceTopology pointwiseTopology (FixedRetractSet F) := by
  apply le_antisymm
  · exact induced_mono pointwiseRetractTopology_le_pointwiseTopology
  · simp only [subspaceTopology_def, pointwiseRetractTopology_def, pointwiseTopology_def,
      induced_compose, ← continuous_iff_le_induced]
    let τ_sub := TopologicalSpace.induced
      (fun R : FixedRetractSet F ↦ (R.1 : CompleteUrysohn → CompleteUrysohn)) inferInstance
    have hfst : @Continuous _ _ τ_sub _
        (fun R : FixedRetractSet F ↦ (R.1 : CompleteUrysohn → CompleteUrysohn)) :=
      @continuous_induced_dom _ _
        (fun R : FixedRetractSet F ↦ (R.1 : CompleteUrysohn → CompleteUrysohn)) inferInstance
    have hsnd : @Continuous _ _ τ_sub _ (fun R : FixedRetractSet F ↦ retractDist R.1) := by
      have heq : (fun R : FixedRetractSet F ↦ retractDist R.1) =
          fun _ ↦ (fun x : CompleteUrysohn ↦ Metric.infDist x F) := by
        ext R x
        rw [retractDist_def, R.2]
      rw [heq]
      exact @continuous_const _ _ τ_sub _ _
    exact hfst.prodMk hsnd

/-- The range of `LipschitzRetraction.const c` is the singleton `{c}`. -/
@[simp]
lemma range_const_eq_singleton (c : CompleteUrysohn) :
    Set.range (LipschitzRetraction.const c) = {c} := by
  ext y; simp [eq_comm]

/-- The range of `LipschitzRetraction.id` is `Set.univ`. -/
@[simp]
lemma range_id_eq_univ :
    Set.range LipschitzRetraction.id = Set.univ :=
  Set.range_id

/-- Every universal $1$-Lipschitz retraction on `CompleteUrysohn` has proper range
(`≠ Set.univ`). -/
theorem range_ne_univ_of_mem_universalRetractionSet {U : LipschitzRetraction}
    (hU : U ∈ UniversalRetractionSet) :
    Set.range U ≠ Set.univ := by
  intro huniv
  let X := Set.Icc (0 : ℝ) 1
  let x₀ : X := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  let x₁ : X := ⟨1, right_mem_Icc.mpr zero_le_one⟩
  let r : X → X := fun _ ↦ x₀
  have hr : IsLipschitzRetraction r :=
    ⟨LipschitzWith.of_dist_le_mul fun _ _ ↦ by simp [r, dist_nonneg], fun _ ↦ rfl⟩
  obtain ⟨i, _, _, hi_dist⟩ := hU.1.exists_isometry X r hr
  have h1 : 1 ≤ retractDist r x₁ := by
    rw [retractDist_def, Metric.le_infDist ⟨x₀, Set.mem_range_self x₀⟩]
    rintro _ ⟨y, rfl⟩
    change (1 : ℝ) ≤ dist (1 : ℝ) 0
    rw [Real.dist_eq, sub_zero, abs_one]
  have h0 : retractDist U (i x₁) = 0 :=
    retractDist_eq_zero_of_mem_range (huniv ▸ Set.mem_univ (i x₁))
  linarith [hi_dist x₁]

/-- `{c}` does not belong to `UniversalRetractFamily`. -/
theorem range_const_notMem_universalRetractFamily (c : CompleteUrysohn) :
    Set.range (LipschitzRetraction.const c) ∉ UniversalRetractFamily := by
  rintro ⟨U, hU, hrange⟩
  apply not_isBounded_range_of_mem_universalRetractionSet hU
  rw [hrange, range_const_eq_singleton]
  exact Bornology.isBounded_singleton

/-- No constant retraction `LipschitzRetraction.const c` belongs to `UniversalRetractionSet`. -/
theorem const_notMem_universalRetractionSet (c : CompleteUrysohn) :
    LipschitzRetraction.const c ∉ UniversalRetractionSet :=
  fun h ↦ range_const_notMem_universalRetractFamily c ⟨LipschitzRetraction.const c, h, rfl⟩

/-- `Set.univ` does not belong to `UniversalRetractFamily`. -/
theorem range_id_notMem_universalRetractFamily :
    Set.range LipschitzRetraction.id ∉ UniversalRetractFamily := by
  rintro ⟨U, hU, hrange⟩
  exact range_ne_univ_of_mem_universalRetractionSet hU (hrange.trans range_id_eq_univ)

/-- The identity retraction `LipschitzRetraction.id` does not belong to `UniversalRetractionSet`. -/
theorem id_notMem_universalRetractionSet :
    LipschitzRetraction.id ∉ UniversalRetractionSet :=
  fun h ↦ range_id_notMem_universalRetractFamily ⟨LipschitzRetraction.id, h, rfl⟩

private noncomputable def clampUnit (u : ℝ) : ℝ := max 0 (min 1 u)

private lemma clampUnit_mem_Icc (u : ℝ) : clampUnit u ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 u)⟩

private lemma clampUnit_eq_of_mem_Icc {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : clampUnit u = u := by
  simp [clampUnit, min_eq_right hu.2, max_eq_right hu.1]

private lemma abs_clampUnit_sub_le (u v : ℝ) : |clampUnit u - clampUnit v| ≤ |u - v| := by
  have hstep : ∀ a b : ℝ, clampUnit a - clampUnit b ≤ |a - b| := fun a b ↦ by
    have hab : a ≤ b + |a - b| := by linarith [le_abs_self (a - b)]
    have hmin : min 1 a ≤ min 1 b + |a - b| := by
      rcases min_cases 1 b with ⟨hb, _⟩ | ⟨hb, _⟩
      · linarith [min_le_left 1 a, abs_nonneg (a - b)]
      · linarith [min_le_right 1 a]
    have hmax : max 0 (min 1 a) ≤ max 0 (min 1 b) + |a - b| :=
      max_le (by linarith [abs_nonneg (a - b), le_max_left 0 (min 1 b)])
        (by linarith [le_max_right 0 (min 1 b)])
    dsimp only [clampUnit]
    linarith
  rw [abs_le]
  exact ⟨by linarith [hstep v u, abs_sub_comm u v], hstep u v⟩

/-- For every $n \in \mathbb{N}$, the unit cube $[0, 1]^n$ with the supremum metric embeds
isometrically into $\mathbb{U}$ as the range of a $1$-Lipschitz retraction `R : LipschitzRetraction`
outside `UniversalRetractionSet` (with `Set.range R ∉ UniversalRetractFamily`). -/
theorem exists_hypercube_retract (n : ℕ) :
    ∃ (R : LipschitzRetraction) (i : (Fin n → Set.Icc (0 : ℝ) 1) → CompleteUrysohn),
      Isometry i ∧ Set.range R = Set.range i ∧
      TopologicalSpace.SeparableSpace (Set.range R) ∧
      Bornology.IsBounded (Set.range R) ∧
      Set.range R ∉ UniversalRetractFamily ∧ R ∉ UniversalRetractionSet := by
  let Q := Fin n → Set.Icc (0 : ℝ) 1
  obtain ⟨i, hi⟩ := CompleteUrysohn.exists_isometry_of_separable Q
  let q₀ : Q := fun _ ↦ ⟨0, left_mem_Icc.mpr zero_le_one⟩
  let S (k : Fin n) (x : CompleteUrysohn) : Set ℝ :=
    {t : ℝ | ∃ q : Q, t = (q k : ℝ) + dist x (i q)}
  have hS_ne : ∀ k x, (S k x).Nonempty := fun k x ↦ ⟨(q₀ k : ℝ) + dist x (i q₀), q₀, rfl⟩
  have hS_bdd : ∀ k x, BddBelow (S k x) := fun k x ↦
    ⟨0, by rintro _ ⟨q, rfl⟩; linarith [(q k).2.1, dist_nonneg (x := x) (y := i q)]⟩
  have hsInf_eq : ∀ (k : Fin n) (q : Q), sInf (S k (i q)) = (q k : ℝ) := by
    intro k q
    apply le_antisymm
    · exact (csInf_le (hS_bdd k (i q)) ⟨q, rfl⟩).trans (by simp [dist_self])
    · refine le_csInf (hS_ne k (i q)) ?_
      rintro _ ⟨q', rfl⟩
      have hcoord : dist (q k : ℝ) (q' k : ℝ) ≤ dist q q' := by
        simpa [Subtype.dist_eq] using dist_le_pi_dist q q' k
      have habs : (q k : ℝ) - (q' k : ℝ) ≤ dist (q k : ℝ) (q' k : ℝ) := by
        rw [Real.dist_eq]; exact le_abs_self _
      rw [hi.dist_eq]
      linarith
  have hsInf_lip : ∀ (k : Fin n) (x y : CompleteUrysohn),
      |sInf (S k x) - sInf (S k y)| ≤ dist x y := by
    have hle : ∀ (k : Fin n) (x y : CompleteUrysohn), sInf (S k x) - sInf (S k y) ≤ dist x y := by
      intro k x y
      have h1 : sInf (S k x) - dist x y ≤ sInf (S k y) := by
        refine le_csInf (hS_ne k y) ?_
        rintro _ ⟨q, rfl⟩
        have hqx : sInf (S k x) ≤ (q k : ℝ) + dist x (i q) :=
          csInf_le (hS_bdd k x) ⟨q, rfl⟩
        have htri := dist_triangle x y (i q)
        linarith
      linarith
    intro k x y; rw [abs_le]
    exact ⟨by linarith [hle k y x, dist_comm x y], hle k x y⟩
  let g : CompleteUrysohn → Q := fun x k ↦ ⟨clampUnit (sInf (S k x)), clampUnit_mem_Icc _⟩
  have hg_i : ∀ q : Q, g (i q) = q := fun q ↦ by
    ext k
    change clampUnit (sInf (S k (i q))) = (q k : ℝ)
    rw [hsInf_eq k q, clampUnit_eq_of_mem_Icc (q k).2]
  have hg_lip : ∀ x y : CompleteUrysohn, dist (g x) (g y) ≤ dist x y := by
    intro x y
    rw [dist_pi_le_iff dist_nonneg]
    intro k
    change |clampUnit (sInf (S k x)) - clampUnit (sInf (S k y))| ≤ dist x y
    exact (abs_clampUnit_sub_le _ _).trans (hsInf_lip k x y)
  let R : LipschitzRetraction :=
    { toFun := fun x ↦ i (g x)
      lipschitz' := LipschitzWith.of_dist_le_mul fun x y ↦ by
        simpa [hi.dist_eq] using hg_lip x y
      idem' := fun x ↦ by rw [hg_i (g x)] }
  have hrange : Set.range R = Set.range i := by
    ext y; constructor
    · rintro ⟨x, rfl⟩; exact ⟨g x, rfl⟩
    · rintro ⟨q, rfl⟩; exact ⟨i q, by change i (g (i q)) = i q; rw [hg_i q]⟩
  have hcomp : IsCompact (Set.range R) := hrange ▸ isCompact_range hi.continuous
  have hsep : TopologicalSpace.SeparableSpace (Set.range R) := by
    rw [hrange]
    have hdense : DenseRange (Set.rangeFactorization i) :=
      Function.Surjective.denseRange Set.rangeFactorization_surjective
    exact hdense.separableSpace (hi.continuous.subtype_mk _)
  have hbdd : Bornology.IsBounded (Set.range R) := hcomp.isBounded
  have hnotFam : Set.range R ∉ UniversalRetractFamily := by
    rintro ⟨U, hU, hUrange⟩
    exact not_isBounded_range_of_mem_universalRetractionSet hU (hUrange.symm ▸ hbdd)
  exact ⟨R, i, hi, hrange, hsep, hbdd, hnotFam, fun hR ↦ hnotFam ⟨R, hR, rfl⟩⟩

/-- Existence of a $1$-Lipschitz retraction on `CompleteUrysohn` with nonempty separable bounded
retract outside `UniversalRetractFamily`. -/
theorem exists_separable_bounded_nonuniversal_retract :
    ∃ R : LipschitzRetraction,
      TopologicalSpace.SeparableSpace (Set.range R) ∧
      Bornology.IsBounded (Set.range R) ∧
      (Set.range R).Nonempty ∧
      Set.range R ∉ UniversalRetractFamily ∧
      R ∉ UniversalRetractionSet := by
  obtain ⟨R, _, _, _, hsep, hbdd, hnotFam, hnotSet⟩ := exists_hypercube_retract 1
  exact ⟨R, hsep, hbdd, ⟨R (CompleteUrysohn.coeRat ⟨0⟩), Set.mem_range_self _⟩, hnotFam, hnotSet⟩

/-! ### Autoisometric Conjugation Action and Invariance of Topologies -/

/-- Conjugation $R \mapsto I \circ R \circ I^{-1}$ of a $1$-Lipschitz retraction by a surjective
autoisometry $I : \mathbb{U} \simeq_i \mathbb{U}$. -/
@[expose] noncomputable def conjRetraction (I : CompleteUrysohn ≃ᵢ CompleteUrysohn)
    (R : LipschitzRetraction) :
    LipschitzRetraction where
  toFun x := I (R (I.symm x))
  lipschitz' := by
    have hcomp := I.isometry.lipschitzWith.comp (R.lipschitz.comp I.symm.isometry.lipschitzWith)
    rw [mul_one, mul_one] at hcomp
    exact hcomp
  idem' x := by simp [R.idem]

@[simp, grind =]
lemma conjRetraction_apply (I : CompleteUrysohn ≃ᵢ CompleteUrysohn) (R : LipschitzRetraction)
    (x : CompleteUrysohn) :
    conjRetraction I R x = I (R (I.symm x)) := rfl

@[simp]
lemma conjRetraction_refl (R : LipschitzRetraction) :
    conjRetraction (IsometryEquiv.refl CompleteUrysohn) R = R := by
  ext x
  exact (rfl : conjRetraction (IsometryEquiv.refl CompleteUrysohn) R x = R x)

lemma conjRetraction_trans (I J : CompleteUrysohn ≃ᵢ CompleteUrysohn) (R : LipschitzRetraction) :
    conjRetraction (I.trans J) R = conjRetraction J (conjRetraction I R) := by
  ext x
  exact (rfl : conjRetraction (I.trans J) R x = conjRetraction J (conjRetraction I R) x)

@[simp]
lemma conjRetraction_symm_apply (I : CompleteUrysohn ≃ᵢ CompleteUrysohn) (R : LipschitzRetraction) :
    conjRetraction I.symm (conjRetraction I R) = R := by
  ext x
  exact (by simp : conjRetraction I.symm (conjRetraction I R) x = R x)

@[simp]
lemma conjRetraction_apply_symm (I : CompleteUrysohn ≃ᵢ CompleteUrysohn) (R : LipschitzRetraction) :
    conjRetraction I (conjRetraction I.symm R) = R := by
  ext x
  exact (by simp : conjRetraction I (conjRetraction I.symm R) x = R x)

/-- The retract of $I \circ R \circ I^{-1}$ is $I[R[\mathbb{U}]]$. -/
theorem range_conjRetraction (I : CompleteUrysohn ≃ᵢ CompleteUrysohn) (R : LipschitzRetraction) :
    Set.range (conjRetraction I R) = I '' Set.range R :=
  range_eq_image_of_isometryEquiv_comm I fun x ↦ by
    rw [conjRetraction_apply I R, I.symm_apply_apply]

/-- Conjugation transforms $D_R$ via $D_{I \circ R \circ I^{-1}}(x) = D_R(I^{-1}(x))$. -/
theorem retractDist_conjRetraction (I : CompleteUrysohn ≃ᵢ CompleteUrysohn)
    (R : LipschitzRetraction)
    (x : CompleteUrysohn) :
    retractDist (conjRetraction I R) x = retractDist R (I.symm x) :=
  (retractDist_isometry_conj I.symm
    (fun y ↦ by rw [conjRetraction_apply I R, I.symm_apply_apply]) x).symm

/-- Conjugation by an autoisometry preserves `UniversalRetractionSet`. -/
theorem conjRetraction_mem_universalRetractionSet_iff {I : CompleteUrysohn ≃ᵢ CompleteUrysohn}
    {R : LipschitzRetraction} :
    conjRetraction I R ∈ UniversalRetractionSet ↔ R ∈ UniversalRetractionSet := by
  rw [mem_universalRetractionSet_iff_hasOnePointRetractionExt,
    mem_universalRetractionSet_iff_hasOnePointRetractionExt]
  exact ⟨fun h ↦ hasOnePointRetractionExt_of_isometryEquiv_comm h I (fun x ↦ by simp),
    fun h ↦ hasOnePointRetractionExt_of_isometryEquiv_comm h I.symm (fun x ↦ by simp)⟩

/-- If $I[F_1] = F_2$, then $I \circ R \circ I^{-1} \in \mathcal{R}(\mathbb{U}, F_2)$ iff
$R \in \mathcal{R}(\mathbb{U}, F_1)$. -/
theorem conjRetraction_mem_fixedRetractSet_iff {I : CompleteUrysohn ≃ᵢ CompleteUrysohn}
    {R : LipschitzRetraction} {F₁ F₂ : Set CompleteUrysohn} (hF : I '' F₁ = F₂) :
    conjRetraction I R ∈ FixedRetractSet F₂ ↔ R ∈ FixedRetractSet F₁ := by
  rw [mem_fixedRetractSet, mem_fixedRetractSet, range_conjRetraction, ← hF,
    Set.image_eq_image I.injective]

/-- Conjugation `conjRetraction I` is continuous in `pointwiseTopology`. -/
theorem continuous_conjRetraction_pointwise (I : CompleteUrysohn ≃ᵢ CompleteUrysohn) :
    @Continuous _ _ pointwiseTopology pointwiseTopology (conjRetraction I) := by
  let : TopologicalSpace LipschitzRetraction := pointwiseTopology
  rw [pointwiseTopology_def, continuous_induced_rng, continuous_pi_iff]
  intro x
  exact I.continuous.comp (continuous_eval_pointwise (I.symm x))

/-- Conjugation `conjRetraction I` is continuous in `pointwiseRetractTopology`. -/
theorem continuous_conjRetraction_pointwiseRetract (I : CompleteUrysohn ≃ᵢ CompleteUrysohn) :
    @Continuous _ _ pointwiseRetractTopology pointwiseRetractTopology (conjRetraction I) := by
  let : TopologicalSpace LipschitzRetraction := pointwiseRetractTopology
  rw [pointwiseRetractTopology_def, continuous_induced_rng]
  refine Continuous.prodMk ?_ ?_
  · rw [continuous_pi_iff]
    intro x
    exact I.continuous.comp (continuous_eval_pointwiseRetract (I.symm x))
  · rw [continuous_pi_iff]
    intro x
    have heq : (fun R : LipschitzRetraction ↦ retractDist (conjRetraction I R) x) =
        fun R : LipschitzRetraction ↦ retractDist R (I.symm x) :=
      funext fun R ↦ retractDist_conjRetraction I R x
    rw [heq]
    exact continuous_retractDist_eval_pointwiseRetract (I.symm x)

/-- Conjugation `conjRetraction I` is continuous in `uniformTopology`. -/
theorem continuous_conjRetraction_uniform (I : CompleteUrysohn ≃ᵢ CompleteUrysohn) :
    @Continuous _ _ uniformTopology uniformTopology (conjRetraction I) := by
  rw [@continuous_iff_continuousAt _ _ uniformTopology uniformTopology]
  intro R
  rw [@continuousAt_def _ _ uniformTopology uniformTopology]
  intro S hS
  obtain ⟨ε, hε, hsub⟩ := (mem_nhds_uniformTopology_iff (conjRetraction I R) S).mp hS
  refine Filter.mem_of_superset (basicUniformNhds_mem_nhds_uniformTopology R hε) ?_
  intro T hT
  apply hsub
  intro x
  rw [conjRetraction_apply, conjRetraction_apply, I.dist_eq]
  exact hT (I.symm x)

/-- Conjugation `conjRetraction I` is continuous in each of $\tau_p, \tau_{pr}, \tau_u$. -/
theorem continuous_conjRetraction_of_mem_family
    {τ : TopologicalSpace LipschitzRetraction}
    (hτ : τ = pointwiseTopology ∨ τ = pointwiseRetractTopology ∨ τ = uniformTopology)
    (I : CompleteUrysohn ≃ᵢ CompleteUrysohn) :
    @Continuous _ _ τ τ (conjRetraction I) := by
  rcases hτ with rfl | rfl | rfl
  · exact continuous_conjRetraction_pointwise I
  · exact continuous_conjRetraction_pointwiseRetract I
  · exact continuous_conjRetraction_uniform I

/-- Conjugation by `I : CompleteUrysohn ≃ᵢ CompleteUrysohn` is a homeomorphism of
$\mathcal{R}(\mathbb{U})$ in each of $\tau_p, \tau_{pr}, \tau_u$. -/
noncomputable def conjRetractionHomeomorph {τ : TopologicalSpace LipschitzRetraction}
    (hτ : τ = pointwiseTopology ∨ τ = pointwiseRetractTopology ∨ τ = uniformTopology)
    (I : CompleteUrysohn ≃ᵢ CompleteUrysohn) :
    @Homeomorph LipschitzRetraction LipschitzRetraction τ τ where
  toFun := conjRetraction I
  invFun := conjRetraction I.symm
  left_inv := conjRetraction_symm_apply I
  right_inv := conjRetraction_apply_symm I
  continuous_toFun := continuous_conjRetraction_of_mem_family hτ I
  continuous_invFun := continuous_conjRetraction_of_mem_family hτ I.symm

/-- Conjugation homeomorphism in `pointwiseTopology`. -/
noncomputable def conjRetractionHomeomorphPointwise (I : CompleteUrysohn ≃ᵢ CompleteUrysohn) :
    @Homeomorph LipschitzRetraction LipschitzRetraction pointwiseTopology pointwiseTopology :=
  conjRetractionHomeomorph (Or.inl rfl) I

/-- Conjugation homeomorphism in `pointwiseRetractTopology`. -/
noncomputable def conjRetractionHomeomorphPointwiseRetract
    (I : CompleteUrysohn ≃ᵢ CompleteUrysohn) :
    @Homeomorph LipschitzRetraction LipschitzRetraction
      pointwiseRetractTopology pointwiseRetractTopology :=
  conjRetractionHomeomorph (Or.inr (Or.inl rfl)) I

/-- Conjugation homeomorphism in `uniformTopology`. -/
noncomputable def conjRetractionHomeomorphUniform (I : CompleteUrysohn ≃ᵢ CompleteUrysohn) :
    @Homeomorph LipschitzRetraction LipschitzRetraction uniformTopology uniformTopology :=
  conjRetractionHomeomorph (Or.inr (Or.inr rfl)) I

/-- When $I[F_1] = F_2$, conjugation by $I$ restricts to a homeomorphism between the fixed-retract
subspaces $\mathcal{R}(\mathbb{U}, F_1)$ and $\mathcal{R}(\mathbb{U}, F_2)$ in each of
$\tau_p, \tau_{pr}, \tau_u$. -/
noncomputable def conjFixedRetractHomeomorph {τ : TopologicalSpace LipschitzRetraction}
    (hτ : τ = pointwiseTopology ∨ τ = pointwiseRetractTopology ∨ τ = uniformTopology)
    (I : CompleteUrysohn ≃ᵢ CompleteUrysohn) {F₁ F₂ : Set CompleteUrysohn} (hF : I '' F₁ = F₂) :
    @Homeomorph (FixedRetractSet F₁) (FixedRetractSet F₂)
      (subspaceTopology τ (FixedRetractSet F₁)) (subspaceTopology τ (FixedRetractSet F₂)) :=
  { toFun := fun R ↦ ⟨conjRetraction I R.1, (conjRetraction_mem_fixedRetractSet_iff hF).mpr R.2⟩
    invFun := fun S ↦
      ⟨conjRetraction I.symm S.1,
        (conjRetraction_mem_fixedRetractSet_iff (by rw [← hF]; ext x; simp)).mpr S.2⟩
    left_inv := fun R ↦ Subtype.ext (conjRetraction_symm_apply I R.1)
    right_inv := fun S ↦ Subtype.ext (conjRetraction_apply_symm I S.1)
    continuous_toFun := by
      rw [subspaceTopology_def, continuous_induced_rng]
      have hdom : @Continuous _ _ (subspaceTopology τ (FixedRetractSet F₁)) τ
          (Subtype.val : FixedRetractSet F₁ → LipschitzRetraction) :=
        @continuous_induced_dom (FixedRetractSet F₁) LipschitzRetraction Subtype.val τ
      exact (continuous_conjRetraction_of_mem_family hτ I).comp hdom
    continuous_invFun := by
      rw [subspaceTopology_def, continuous_induced_rng]
      have hdom : @Continuous _ _ (subspaceTopology τ (FixedRetractSet F₂)) τ
          (Subtype.val : FixedRetractSet F₂ → LipschitzRetraction) :=
        @continuous_induced_dom (FixedRetractSet F₂) LipschitzRetraction Subtype.val τ
      exact (continuous_conjRetraction_of_mem_family hτ I.symm).comp hdom }

/-- Fixed-retract slice conjugation homeomorphism in `pointwiseTopology`. -/
noncomputable def conjFixedRetractHomeomorphPointwise (I : CompleteUrysohn ≃ᵢ CompleteUrysohn)
    {F₁ F₂ : Set CompleteUrysohn} (hF : I '' F₁ = F₂) :
    @Homeomorph (FixedRetractSet F₁) (FixedRetractSet F₂)
      (subspaceTopology pointwiseTopology (FixedRetractSet F₁))
      (subspaceTopology pointwiseTopology (FixedRetractSet F₂)) :=
  conjFixedRetractHomeomorph (Or.inl rfl) I hF

/-- Fixed-retract slice conjugation homeomorphism in `pointwiseRetractTopology`. -/
noncomputable def conjFixedRetractHomeomorphPointwiseRetract
    (I : CompleteUrysohn ≃ᵢ CompleteUrysohn) {F₁ F₂ : Set CompleteUrysohn} (hF : I '' F₁ = F₂) :
    @Homeomorph (FixedRetractSet F₁) (FixedRetractSet F₂)
      (subspaceTopology pointwiseRetractTopology (FixedRetractSet F₁))
      (subspaceTopology pointwiseRetractTopology (FixedRetractSet F₂)) :=
  conjFixedRetractHomeomorph (Or.inr (Or.inl rfl)) I hF

/-- Fixed-retract slice conjugation homeomorphism in `uniformTopology`. -/
noncomputable def conjFixedRetractHomeomorphUniform (I : CompleteUrysohn ≃ᵢ CompleteUrysohn)
    {F₁ F₂ : Set CompleteUrysohn} (hF : I '' F₁ = F₂) :
    @Homeomorph (FixedRetractSet F₁) (FixedRetractSet F₂)
      (subspaceTopology uniformTopology (FixedRetractSet F₁))
      (subspaceTopology uniformTopology (FixedRetractSet F₂)) :=
  conjFixedRetractHomeomorph (Or.inr (Or.inr rfl)) I hF

/-! ### Density in $\tau_{pr}$ and $\tau_p$ (Theorem 4.4) and Non-Density in $\tau_u$
(Proposition 4.6) -/

/-- Exact finite-set approximation of any $T \in \mathcal{R}(\mathbb{U})$ by a universal,
ultrahomogeneous retraction $S \in \mathcal{U}(\mathbb{U})$ matching both $T$ and $D_T$ on $X$. -/
theorem exists_universalRetraction_eq_on_finset (T : LipschitzRetraction)
    (X : Finset CompleteUrysohn) :
    ∃ S ∈ UniversalRetractionSet,
      (∀ x ∈ X, S x = T x) ∧ (∀ x ∈ X, retractDist S x = retractDist T x) := by
  classical
  obtain ⟨U, hUR, _, _⟩ := exists_onePointRetractionExt
  have hU : U ∈ UniversalRetractionSet :=
    mem_universalRetractionSet_iff_hasOnePointRetractionExt.mpr hUR
  obtain ⟨i_bar, hi_bar, hi_comm, hi_dist⟩ :=
    hU.1.exists_isometry CompleteUrysohn T T.isLipschitzRetraction
  let Z : Finset CompleteUrysohn := X ∪ X.image T
  let i_Z : Z → CompleteUrysohn := fun z ↦ i_bar z.1
  have hi_Z : Isometry i_Z := hi_bar.comp isometry_subtype_coe
  obtain ⟨I, hI_ext⟩ := CompleteUrysohn.exists_isometry_extend_of_finite Z i_Z hi_Z
  refine ⟨conjRetraction I.symm U, conjRetraction_mem_universalRetractionSet_iff.mpr hU,
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hxZ : x ∈ Z := Finset.mem_union_left _ hx
    have hTxZ : T x ∈ Z := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)
    have hIx : I x = i_bar x := hI_ext ⟨x, hxZ⟩
    have hITx : I (T x) = i_bar (T x) := hI_ext ⟨T x, hTxZ⟩
    rw [conjRetraction_apply, I.symm_symm, hIx, ← hi_comm x, ← hITx, I.symm_apply_apply]
  · have hxZ : x ∈ Z := Finset.mem_union_left _ hx
    have hIx : I x = i_bar x := hI_ext ⟨x, hxZ⟩
    rw [retractDist_conjRetraction, I.symm_symm, hIx, ← hi_dist x]

/-- **Theorem 4.4 ($\tau_{pr}$ part)**: $\mathcal{U}(\mathbb{U})$ is dense in
$(\mathcal{R}(\mathbb{U}), \tau_{pr})$. -/
theorem dense_universalRetractionSet_pointwiseRetract :
    @Dense _ pointwiseRetractTopology UniversalRetractionSet := by
  rw [@dense_iff_inter_open _ pointwiseRetractTopology]
  intro V hV ⟨T, hTV⟩
  obtain ⟨X, ε, hε, hsub⟩ :=
    (mem_nhds_pointwiseRetractTopology_iff T V).mp
      (@IsOpen.mem_nhds _ pointwiseRetractTopology _ _ hV hTV)
  obtain ⟨S, hS_mem, hS_eq, hS_dist⟩ := exists_universalRetraction_eq_on_finset T X
  refine ⟨S, hsub fun x hx ↦ ?_, hS_mem⟩
  rw [hS_eq x hx, hS_dist x hx, dist_self, sub_self, abs_zero]
  exact ⟨hε, hε⟩

/-- **Theorem 4.4 ($\tau_p$ part)**: $\mathcal{U}(\mathbb{U})$ is dense in
$(\mathcal{R}(\mathbb{U}), \tau_p)$. -/
theorem dense_universalRetractionSet_pointwise :
    @Dense _ pointwiseTopology UniversalRetractionSet := by
  rw [@dense_iff_inter_open _ pointwiseTopology]
  intro V hV hVne
  exact (@dense_iff_inter_open _ pointwiseRetractTopology _).mp
    dense_universalRetractionSet_pointwiseRetract V
    (isOpen_pointwiseRetractTopology_of_isOpen_pointwiseTopology hV) hVne

/-- For every $c \in \mathbb{U}$ and $\varepsilon \in \mathbb{R}$, the uniform neighborhood
$V(\mathrm{const}_c)_\varepsilon$ is disjoint from $\mathcal{U}(\mathbb{U})$. -/
theorem disjoint_basicUniformNhds_const_universalRetractionSet_of_all
    (c : CompleteUrysohn) (ε : ℝ) :
    Disjoint (basicUniformNhds (LipschitzRetraction.const c) ε) UniversalRetractionSet := by
  rw [Set.disjoint_left]
  intro U hU_nhds hU_univ
  apply not_isBounded_range_of_mem_universalRetractionSet hU_univ
  refine (Metric.isBounded_ball (x := c) (r := ε)).subset ?_
  rintro _ ⟨x, rfl⟩
  exact hU_nhds x

/-- For every $c \in \mathbb{U}$, the uniform neighborhood $V(\mathrm{const}_c)_1$ is disjoint from
$\mathcal{U}(\mathbb{U})$. -/
theorem disjoint_basicUniformNhds_const_universalRetractionSet (c : CompleteUrysohn) :
    Disjoint (basicUniformNhds (LipschitzRetraction.const c) 1) UniversalRetractionSet :=
  disjoint_basicUniformNhds_const_universalRetractionSet_of_all c 1

/-- **Proposition 4.6**: $\mathcal{U}(\mathbb{U})$ is not dense in
$(\mathcal{R}(\mathbb{U}), \tau_u)$. -/
theorem not_dense_universalRetractionSet_uniform :
    ¬ @Dense _ uniformTopology UniversalRetractionSet := by
  intro hdense
  let c : CompleteUrysohn := CompleteUrysohn.coeRat ⟨0⟩
  have hmem : LipschitzRetraction.const c ∈ @closure _ uniformTopology UniversalRetractionSet := by
    rw [@Dense.closure_eq _ uniformTopology _ hdense]; exact Set.mem_univ _
  obtain ⟨U, hU_nhds, hU_univ⟩ :=
    (@_root_.mem_closure_iff_nhds _ uniformTopology _ _).mp hmem
      (basicUniformNhds (LipschitzRetraction.const c) 1)
      (basicUniformNhds_mem_nhds_uniformTopology _ zero_lt_one)
  exact Set.disjoint_left.mp (disjoint_basicUniformNhds_const_universalRetractionSet c)
    hU_nhds hU_univ

/-- $\tau_u$ is strictly finer than $\tau_{pr}$ on $\mathcal{R}(\mathbb{U})$. -/
theorem uniformTopology_ne_pointwiseRetractTopology :
    uniformTopology ≠ pointwiseRetractTopology := by
  intro h
  exact not_dense_universalRetractionSet_uniform
    (h ▸ dense_universalRetractionSet_pointwiseRetract)

/-- $\tau_u$ is strictly finer than $\tau_p$ on $\mathcal{R}(\mathbb{U})$. -/
theorem uniformTopology_ne_pointwiseTopology :
    uniformTopology ≠ pointwiseTopology := by
  intro h
  exact not_dense_universalRetractionSet_uniform (h ▸ dense_universalRetractionSet_pointwise)

/-! ### Dichotomy and Slice-to-Union Density (Proposition 4.7 and Corollary 4.8) -/

/-- For any $F_1, F_2 \in T$ and $\tau \in \{\tau_p, \tau_{pr}, \tau_u\}$,
$\mathcal{U}(\mathbb{U}, F_1)$ is dense in $\mathcal{R}(\mathbb{U}, F_1)$ iff
$\mathcal{U}(\mathbb{U}, F_2)$ is dense in $\mathcal{R}(\mathbb{U}, F_2)$. -/
theorem dense_universalFixedRetract_iff_of_mem_family
    {τ : TopologicalSpace LipschitzRetraction}
    (hτ : τ = pointwiseTopology ∨ τ = pointwiseRetractTopology ∨ τ = uniformTopology)
    {F₁ F₂ : Set CompleteUrysohn} (hF₁ : F₁ ∈ UniversalRetractFamily)
    (hF₂ : F₂ ∈ UniversalRetractFamily) :
    @Dense _ (subspaceTopology τ (FixedRetractSet F₁)) (UniversalFixedRetractSubtypeSet F₁) ↔
      @Dense _ (subspaceTopology τ (FixedRetractSet F₂)) (UniversalFixedRetractSubtypeSet F₂) := by
  obtain ⟨U₁, hU₁, rfl⟩ := hF₁
  obtain ⟨U₂, hU₂, rfl⟩ := hF₂
  obtain ⟨I, hcomm⟩ := (mem_universalRetractionSet_iff_exists_isometryEquiv_comm hU₂ U₁).mp hU₁
  have hrange : I '' Set.range U₁ = Set.range U₂ :=
    image_range_eq_of_isometryEquiv_comm I hcomm
  let e := conjFixedRetractHomeomorph hτ I hrange
  let τ₁ := subspaceTopology τ (FixedRetractSet (Set.range U₁))
  let τ₂ := subspaceTopology τ (FixedRetractSet (Set.range U₂))
  have h_apply : ∀ R : FixedRetractSet (Set.range U₁),
      (conjFixedRetractHomeomorph hτ I hrange R).1 = conjRetraction I R.1 := fun _ ↦ rfl
  have hpre : (conjFixedRetractHomeomorph hτ I hrange) ⁻¹'
      UniversalFixedRetractSubtypeSet (Set.range U₂) =
      UniversalFixedRetractSubtypeSet (Set.range U₁) := by
    ext R
    simp only [Set.mem_preimage, mem_universalFixedRetractSubtypeSet, h_apply]
    exact conjRetraction_mem_universalRetractionSet_iff
  change @Dense _ τ₁ (UniversalFixedRetractSubtypeSet (Set.range U₁)) ↔
    @Dense _ τ₂ (UniversalFixedRetractSubtypeSet (Set.range U₂))
  rw [← hpre, @dense_iff_inter_open _ τ₁, @dense_iff_inter_open _ τ₂]
  constructor
  · intro h V hV ⟨y, hy⟩
    have hV' : @IsOpen _ τ₁ (e ⁻¹' V) :=
      (@Homeomorph.continuous _ _ τ₁ τ₂ e).isOpen_preimage V hV
    obtain ⟨x, hxV, hxU⟩ := h (e ⁻¹' V) hV' ⟨e.symm y, by simpa using hy⟩
    exact ⟨e x, hxV, hxU⟩
  · intro h U hU ⟨x, hx⟩
    have hU' : @IsOpen _ τ₂ (e '' U) :=
      (@Homeomorph.isOpenMap _ _ τ₁ τ₂ e) U hU
    obtain ⟨y, hyU, hyU'⟩ := h (e '' U) hU' ⟨e x, x, hx, rfl⟩
    obtain ⟨x', hx'U, rfl⟩ := hyU
    exact ⟨x', hx'U, hyU'⟩

/-- Slice density invariance across $T$ in `pointwiseTopology`. -/
theorem dense_universalFixedRetract_iff_of_mem_family_pointwise
    {F₁ F₂ : Set CompleteUrysohn} (hF₁ : F₁ ∈ UniversalRetractFamily)
    (hF₂ : F₂ ∈ UniversalRetractFamily) :
    @Dense _ (subspaceTopology pointwiseTopology (FixedRetractSet F₁))
        (UniversalFixedRetractSubtypeSet F₁) ↔
      @Dense _ (subspaceTopology pointwiseTopology (FixedRetractSet F₂))
        (UniversalFixedRetractSubtypeSet F₂) :=
  dense_universalFixedRetract_iff_of_mem_family (Or.inl rfl) hF₁ hF₂

/-- Slice density invariance across $T$ in `pointwiseRetractTopology`. -/
theorem dense_universalFixedRetract_iff_of_mem_family_pointwiseRetract
    {F₁ F₂ : Set CompleteUrysohn} (hF₁ : F₁ ∈ UniversalRetractFamily)
    (hF₂ : F₂ ∈ UniversalRetractFamily) :
    @Dense _ (subspaceTopology pointwiseRetractTopology (FixedRetractSet F₁))
        (UniversalFixedRetractSubtypeSet F₁) ↔
      @Dense _ (subspaceTopology pointwiseRetractTopology (FixedRetractSet F₂))
        (UniversalFixedRetractSubtypeSet F₂) :=
  dense_universalFixedRetract_iff_of_mem_family (Or.inr (Or.inl rfl)) hF₁ hF₂

/-- Slice density invariance across $T$ in `uniformTopology`. -/
theorem dense_universalFixedRetract_iff_of_mem_family_uniform
    {F₁ F₂ : Set CompleteUrysohn} (hF₁ : F₁ ∈ UniversalRetractFamily)
    (hF₂ : F₂ ∈ UniversalRetractFamily) :
    @Dense _ (subspaceTopology uniformTopology (FixedRetractSet F₁))
        (UniversalFixedRetractSubtypeSet F₁) ↔
      @Dense _ (subspaceTopology uniformTopology (FixedRetractSet F₂))
        (UniversalFixedRetractSubtypeSet F₂) :=
  dense_universalFixedRetract_iff_of_mem_family (Or.inr (Or.inr rfl)) hF₁ hF₂

/-- **Proposition 4.7**: in each of $\tau_p, \tau_{pr}, \tau_u$, either
$\mathcal{U}(\mathbb{U}, F)$ is dense in $\mathcal{R}(\mathbb{U}, F)$ for every $F \in T$, or
$\mathcal{U}(\mathbb{U}, F)$ is non-dense in $\mathcal{R}(\mathbb{U}, F)$ for every $F \in T$. -/
theorem dense_or_not_dense_universalFixedRetract
    {τ : TopologicalSpace LipschitzRetraction}
    (hτ : τ = pointwiseTopology ∨ τ = pointwiseRetractTopology ∨ τ = uniformTopology) :
    (∀ F ∈ UniversalRetractFamily,
      @Dense _ (subspaceTopology τ (FixedRetractSet F)) (UniversalFixedRetractSubtypeSet F)) ∨
    (∀ F ∈ UniversalRetractFamily,
      ¬ @Dense _ (subspaceTopology τ (FixedRetractSet F)) (UniversalFixedRetractSubtypeSet F)) := by
  by_cases h : ∃ F ∈ UniversalRetractFamily,
      @Dense _ (subspaceTopology τ (FixedRetractSet F)) (UniversalFixedRetractSubtypeSet F)
  · obtain ⟨F₀, hF₀, hdense₀⟩ := h
    exact Or.inl fun F hF ↦ (dense_universalFixedRetract_iff_of_mem_family hτ hF₀ hF).mp hdense₀
  · push Not at h
    exact Or.inr h

/-- Proposition 4.7 dichotomy in `pointwiseTopology`. -/
theorem dense_or_not_dense_universalFixedRetract_pointwise :
    (∀ F ∈ UniversalRetractFamily,
      @Dense _ (subspaceTopology pointwiseTopology (FixedRetractSet F))
        (UniversalFixedRetractSubtypeSet F)) ∨
    (∀ F ∈ UniversalRetractFamily,
      ¬ @Dense _ (subspaceTopology pointwiseTopology (FixedRetractSet F))
        (UniversalFixedRetractSubtypeSet F)) :=
  dense_or_not_dense_universalFixedRetract (Or.inl rfl)

/-- Proposition 4.7 dichotomy in `pointwiseRetractTopology`. -/
theorem dense_or_not_dense_universalFixedRetract_pointwiseRetract :
    (∀ F ∈ UniversalRetractFamily,
      @Dense _ (subspaceTopology pointwiseRetractTopology (FixedRetractSet F))
        (UniversalFixedRetractSubtypeSet F)) ∨
    (∀ F ∈ UniversalRetractFamily,
      ¬ @Dense _ (subspaceTopology pointwiseRetractTopology (FixedRetractSet F))
        (UniversalFixedRetractSubtypeSet F)) :=
  dense_or_not_dense_universalFixedRetract (Or.inr (Or.inl rfl))

/-- Proposition 4.7 dichotomy in `uniformTopology`. -/
theorem dense_or_not_dense_universalFixedRetract_uniform :
    (∀ F ∈ UniversalRetractFamily,
      @Dense _ (subspaceTopology uniformTopology (FixedRetractSet F))
        (UniversalFixedRetractSubtypeSet F)) ∨
    (∀ F ∈ UniversalRetractFamily,
      ¬ @Dense _ (subspaceTopology uniformTopology (FixedRetractSet F))
        (UniversalFixedRetractSubtypeSet F)) :=
  dense_or_not_dense_universalFixedRetract (Or.inr (Or.inr rfl))

/-- **Corollary 4.8** (closure inclusion form): if there exists $F_0 \in T$ with
$\mathcal{U}(\mathbb{U}, F_0)$ dense in $\mathcal{R}(\mathbb{U}, F_0)$ under $\tau$, then
$\bigcup_{F \in T} \mathcal{R}(\mathbb{U}, F) \subseteq \overline{\mathcal{U}(\mathbb{U})}$. -/
theorem union_fixedRetractSet_subset_closure_universalRetractionSet
    {τ : TopologicalSpace LipschitzRetraction}
    (hτ : τ = pointwiseTopology ∨ τ = pointwiseRetractTopology ∨ τ = uniformTopology)
    (hex : ∃ F ∈ UniversalRetractFamily,
      @Dense _ (subspaceTopology τ (FixedRetractSet F)) (UniversalFixedRetractSubtypeSet F)) :
    (⋃ F ∈ UniversalRetractFamily, FixedRetractSet F) ⊆ @closure _ τ UniversalRetractionSet := by
  obtain ⟨F₀, hF₀, hdense₀⟩ := hex
  intro R hR
  simp only [Set.mem_iUnion] at hR
  obtain ⟨F, hF, hRF⟩ := hR
  have hdenseF := (dense_universalFixedRetract_iff_of_mem_family hτ hF₀ hF).mp hdense₀
  rw [@_root_.mem_closure_iff _ τ]
  intro V hV hRV
  have hV_sub : @IsOpen _ (subspaceTopology τ (FixedRetractSet F))
      (Subtype.val ⁻¹' V : Set (FixedRetractSet F)) :=
    (@continuous_induced_dom (FixedRetractSet F) LipschitzRetraction Subtype.val τ).isOpen_preimage
      V hV
  obtain ⟨U, hUV, hU_univ⟩ :=
    (@dense_iff_inter_open _ (subspaceTopology τ (FixedRetractSet F)) _).mp
      hdenseF (Subtype.val ⁻¹' V) hV_sub ⟨⟨R, hRF⟩, hRV⟩
  exact ⟨U.1, hUV, hU_univ⟩

/-- **Corollary 4.8**: in each of $\tau_p, \tau_{pr}, \tau_u$, if there exists $F \in T$ such that
$\mathcal{U}(\mathbb{U}, F)$ is dense in $\mathcal{R}(\mathbb{U}, F)$, then
$\mathcal{U}(\mathbb{U})$ is dense in $\bigcup_{F \in T} \mathcal{R}(\mathbb{U}, F)$. -/
theorem dense_universalRetractionSet_in_union_of_exists_dense
    {τ : TopologicalSpace LipschitzRetraction}
    (hτ : τ = pointwiseTopology ∨ τ = pointwiseRetractTopology ∨ τ = uniformTopology)
    (hex : ∃ F ∈ UniversalRetractFamily,
      @Dense _ (subspaceTopology τ (FixedRetractSet F)) (UniversalFixedRetractSubtypeSet F)) :
    @Dense (⋃ F ∈ UniversalRetractFamily, FixedRetractSet F)
      (subspaceTopology τ (⋃ F ∈ UniversalRetractFamily, FixedRetractSet F))
      {R | R.1 ∈ UniversalRetractionSet} := by
  have hsub := union_fixedRetractSet_subset_closure_universalRetractionSet hτ hex
  rw [@dense_iff_inter_open _
    (subspaceTopology τ (⋃ F ∈ UniversalRetractFamily, FixedRetractSet F))]
  intro W hW ⟨R, hRW⟩
  rw [subspaceTopology_def, isOpen_induced_iff] at hW
  obtain ⟨V, hV, rfl⟩ := hW
  obtain ⟨U, hUV, hU_univ⟩ := (@_root_.mem_closure_iff _ τ _ _).mp (hsub R.2) V hV hRW
  have hU_mem : U ∈ ⋃ F ∈ UniversalRetractFamily, FixedRetractSet F :=
    Set.mem_biUnion ⟨U, hU_univ, rfl⟩ rfl
  exact ⟨⟨U, hU_mem⟩, hUV, hU_univ⟩

/-- Corollary 4.8 in `pointwiseTopology`. -/
theorem dense_universalRetractionSet_in_union_of_exists_dense_pointwise
    (hex : ∃ F ∈ UniversalRetractFamily,
      @Dense _ (subspaceTopology pointwiseTopology (FixedRetractSet F))
        (UniversalFixedRetractSubtypeSet F)) :
    @Dense (⋃ F ∈ UniversalRetractFamily, FixedRetractSet F)
      (subspaceTopology pointwiseTopology (⋃ F ∈ UniversalRetractFamily, FixedRetractSet F))
      {R | R.1 ∈ UniversalRetractionSet} :=
  dense_universalRetractionSet_in_union_of_exists_dense (Or.inl rfl) hex

/-- Corollary 4.8 in `pointwiseRetractTopology`. -/
theorem dense_universalRetractionSet_in_union_of_exists_dense_pointwiseRetract
    (hex : ∃ F ∈ UniversalRetractFamily,
      @Dense _ (subspaceTopology pointwiseRetractTopology (FixedRetractSet F))
        (UniversalFixedRetractSubtypeSet F)) :
    @Dense (⋃ F ∈ UniversalRetractFamily, FixedRetractSet F)
      (subspaceTopology pointwiseRetractTopology (⋃ F ∈ UniversalRetractFamily, FixedRetractSet F))
      {R | R.1 ∈ UniversalRetractionSet} :=
  dense_universalRetractionSet_in_union_of_exists_dense (Or.inr (Or.inl rfl)) hex

/-- Corollary 4.8 in `uniformTopology`. -/
theorem dense_universalRetractionSet_in_union_of_exists_dense_uniform
    (hex : ∃ F ∈ UniversalRetractFamily,
      @Dense _ (subspaceTopology uniformTopology (FixedRetractSet F))
        (UniversalFixedRetractSubtypeSet F)) :
    @Dense (⋃ F ∈ UniversalRetractFamily, FixedRetractSet F)
      (subspaceTopology uniformTopology (⋃ F ∈ UniversalRetractFamily, FixedRetractSet F))
      {R | R.1 ∈ UniversalRetractionSet} :=
  dense_universalRetractionSet_in_union_of_exists_dense (Or.inr (Or.inr rfl)) hex

/-! ### Intended-Domain Non-Vacuity Witnesses -/

/-- `UniversalRetractionSet` is nonempty (witnessed by Doucha's construction). -/
theorem universalRetractionSet_nonempty : UniversalRetractionSet.Nonempty := by
  obtain ⟨U, hUR, _, _⟩ := exists_onePointRetractionExt
  exact ⟨U, mem_universalRetractionSet_iff_hasOnePointRetractionExt.mpr hUR⟩

/-- `UniversalRetractionSet` is a proper subset of `LipschitzRetraction` (`≠ Set.univ`). -/
theorem universalRetractionSet_ne_univ : UniversalRetractionSet ≠ Set.univ :=
  fun h ↦ id_notMem_universalRetractionSet (h.symm ▸ Set.mem_univ _)

/-- `UniversalRetractFamily` is nonempty. -/
theorem universalRetractFamily_nonempty : UniversalRetractFamily.Nonempty := by
  obtain ⟨U, hU⟩ := universalRetractionSet_nonempty
  exact ⟨Set.range U, U, hU, rfl⟩

/-- `UniversalRetractFamily` contains a proper unbounded retract of `CompleteUrysohn`. -/
theorem exists_mem_universalRetractFamily_proper_unbounded :
    ∃ F ∈ UniversalRetractFamily, F ≠ Set.univ ∧ ¬ Bornology.IsBounded F := by
  obtain ⟨U, hUR, hproper, hunbdd⟩ := exists_onePointRetractionExt
  have hU : U ∈ UniversalRetractionSet :=
    mem_universalRetractionSet_iff_hasOnePointRetractionExt.mpr hUR
  exact ⟨Set.range U, ⟨U, hU, rfl⟩, hproper, hunbdd⟩

end Papers.arxiv_2604_05813
