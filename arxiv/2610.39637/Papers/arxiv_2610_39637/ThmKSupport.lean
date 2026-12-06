module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, Yong Su, "Solutions to several
   problems on infinite sumset configurations", arXiv:2610.39637 (v1),
   https://arxiv.org/abs/2610.39637. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_39637.ThmKFactor
public import Papers.arxiv_2610_39637.ThmKPairsB

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.IsUniformGroup.Defs
import Mathlib.Topology.UniformSpace.Compact

/-!
# Re-basing, Graph-Measure Support, Phase Returns, and Pointwise Support

This module formalizes Subsection 2.6 (`\label{K:ssec:support}`,
`sections/thmK.tex`, lines 765–923) of Shisheng Li and Yong Su,
*Solutions to several problems on infinite sumset configurations* (`arXiv:2610.39637v1`), proved
unconditionally under standard Lean axioms:

1. **Re-basing**: both for an arbitrary compact metrizable abelian
   topological group `K` (`lem_rebase_general`) and for `AbelianKroneckerGroup α`
   (`lem_rebase_of_support_subset`, `lem_rebase`), using `lem_generic_subseq_ae` (`(G4)`).
2. **Support of the graph measure**: `lem_stab`
   (`mem_support_graphMeasure_of_isFolnerGeneric`), showing `(p, θ) ∈ (graphMeasure ν ι).support`
   whenever `(p, θ)` is generic for `graphMeasure ν ι` and `p ∈ ν.support`.
3. **Phase returns** (`\label{K:lem:phase}` (a)–(b)): `lem_phase_a` (`phase_const`) and
   `lem_phase_b` (`phase_returns`), including positivity of upper Banach density.
4. **Pointwise support** (`\label{K:lem:PS}` and `\label{K:rem:PS}`):
   `IsRotationFactor.ae_mem_support_relativeProduct`, `lem_PS` (with explicit Borel `ρ`-null
   superset), and `rem_PS`.

## Main declarations

* `Papers.arxiv_2610_39637.lem_rebase_general`,
  `Papers.arxiv_2610_39637.lem_rebase_of_support_subset`,
  `Papers.arxiv_2610_39637.lem_rebase`.
* `Papers.arxiv_2610_39637.mem_support_graphMeasure_of_isFolnerGeneric`,
  `Papers.arxiv_2610_39637.lem_stab`.
* `Papers.arxiv_2610_39637.phase_const`, `Papers.arxiv_2610_39637.lem_phase_a`,
  `Papers.arxiv_2610_39637.phase_returns`, `Papers.arxiv_2610_39637.lem_phase_b`.
* `Papers.arxiv_2610_39637.IsRotationFactor.ae_mem_support_relativeProduct`,
  `Papers.arxiv_2610_39637.lem_PS`, `Papers.arxiv_2610_39637.rem_PS`.

## Source correspondence

* `sections/thmK.tex`:
  * Lemma `\label{K:lem:rebase}` (lines 776–807): `lem_rebase_general`,
    `lem_rebase_of_support_subset`, `lem_rebase`.
  * Lemma `\label{K:lem:stab}` (lines 809–830):
    `mem_support_graphMeasure_of_isFolnerGeneric`, `lem_stab`.
  * Lemma `\label{K:lem:phase}` (a)–(b) (lines 832–868): `phase_const`, `lem_phase_a`,
    `phase_returns`, `lem_phase_b`.
  * Lemma `\label{K:lem:PS}` (lines 870–917):
    `IsRotationFactor.graphMeasure_null_of_mem_support`,
    `IsRotationFactor.ae_mem_support_relativeProduct`, `lem_PS`.
  * Remark `\label{K:rem:PS}` (lines 919–923): `rem_PS`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate ENNReal Topology Uniformity

namespace Papers.arxiv_2610_39637

/-! ### 1. Unconditional Re-basing Lemma -/

section Rebase

/-- General form of Lemma `\label{K:lem:rebase}` for any compact metrizable abelian topological
group `K`: if `μ` is an ergodic probability measure on a compact metric `Γ`-system `W` whose
support is contained in the orbit closure of `w ∈ W`, and `κ : W → K` is Borel measurable with
`κ (γ +ᵥ x) = κ x + α₀ γ` for `μ`-almost every `x`, then there exist `d ∈ K` and a Følner sequence
`Ψ` along which `(w, d)` is generic for `(id, κ)_* μ` under the diagonal action
`γ +ᵥ (x, t) = (γ +ᵥ x, α₀ γ + t)`. -/
theorem lem_rebase_general {Γ W K : Type*} [AddCommGroup Γ] [Countable Γ]
    [MetricSpace W] [CompactSpace W] [MeasurableSpace W] [BorelSpace W]
    [AddAction Γ W] [ContinuousConstVAdd Γ W]
    [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K]
    [TopologicalSpace.MetrizableSpace K] [MeasurableSpace K] [BorelSpace K] [AddAction Γ K]
    {μ : Measure W} [IsProbabilityMeasure μ] [ErgodicVAdd Γ W μ]
    {w : W} (hw : μ.support ⊆ closure (Set.range fun γ : Γ ↦ γ +ᵥ w))
    (α₀ : Γ →+ K) (hvaddK : ∀ (γ : Γ) (k : K), γ +ᵥ k = α₀ γ + k)
    {κ : W → K} (hκ : Measurable κ)
    (hκe : ∀ γ : Γ, ∀ᵐ x ∂μ, κ (γ +ᵥ x) = κ x + α₀ γ) :
    ∃ d : K, ∃ Ψ : ℕ → Finset Γ,
      AddCommGroup.IsFolnerSeq Ψ ∧
        IsFolnerGeneric (μ.map fun x ↦ (x, κ x)) Ψ (w, d) := by
  classical
  have _ : ContinuousConstVAdd Γ K :=
    ⟨fun γ ↦ by simp only [hvaddK]; exact continuous_const.add continuous_id'⟩
  have _ : MeasurableConstVAdd Γ K := ⟨fun γ ↦ (continuous_const_vadd γ).measurable⟩
  have _ : MeasurableConstVAdd Γ (W × K) :=
    ⟨fun γ ↦ ((measurable_const_vadd γ).comp measurable_fst).prodMk
      ((measurable_const_vadd γ).comp measurable_snd)⟩
  set μhat : Measure (W × K) := μ.map fun x ↦ (x, κ x)
  have hprob : IsProbabilityMeasure μhat :=
    ⟨by rw [Measure.map_apply (measurable_id'.prodMk hκ) .univ, Set.preimage_univ, measure_univ]⟩
  have herg : ErgodicVAdd Γ (W × K) μhat :=
    ergodicVAdd_map_ae (measurable_id'.prodMk hκ) fun γ ↦
      (hκe γ).mono fun x hx ↦ by simp [Prod.vadd_def, hx, hvaddK, add_comm]
  obtain ⟨Φ, hΦ⟩ := AddCommGroup.exists_isFolnerSeq (G := Γ)
  obtain ⟨φ, hφ, hgen⟩ := lem_generic_subseq_ae μhat hΦ
  set C := closure (Set.range fun γ : Γ ↦ γ +ᵥ w)
  have hC : ∀ᵐ p ∂μhat, p.1 ∈ C := by
    rw [ae_map_iff (measurable_id'.prodMk hκ).aemeasurable
      (isClosed_closure.measurableSet.preimage measurable_fst)]
    exact Filter.mem_of_superset Measure.support_mem_ae hw
  obtain ⟨⟨x1, z1⟩, hgen1, hx1⟩ := (hgen.and hC).exists
  have happrox : ∀ N, ∃ h : Γ, ∀ γ ∈ Φ (φ N), dist (γ +ᵥ (h +ᵥ w)) (γ +ᵥ x1) < 1 / (N + 1) := by
    intro N
    set U := {x : W | ∀ γ ∈ Φ (φ N), dist (γ +ᵥ x) (γ +ᵥ x1) < 1 / (N + 1)}
    have hUo : IsOpen U := by
      have heq : U = ⋂ γ ∈ Φ (φ N), {x : W | dist (γ +ᵥ x) (γ +ᵥ x1) < 1 / (N + 1)} := by
        ext x; simp [U]
      rw [heq]
      exact isOpen_biInter_finset fun γ _ ↦
        isOpen_lt ((continuous_const_vadd γ).dist continuous_const) continuous_const
    have hx1U : x1 ∈ U := fun _ _ ↦ by simp only [dist_self]; positivity
    obtain ⟨_, hy, h, rfl⟩ := mem_closure_iff.mp hx1 U hUo hx1U
    exact ⟨h, hy⟩
  choose h hh using happrox
  obtain ⟨u, ψ, hψ, hu⟩ := CompactSpace.tendsto_subseq (fun N ↦ α₀ (h N))
  refine ⟨z1 - u, fun j ↦ (Φ (φ (ψ j))).image (· + h (ψ j)),
    ((hΦ.comp hφ).comp hψ).image_add_right (fun j ↦ h (ψ j)), ?_⟩
  intro F
  have hb : Tendsto (fun j ↦ folnerSumAvg (Φ (φ (ψ j))) fun γ ↦ F (γ +ᵥ (x1, z1))) atTop
      (𝓝 (∫ x, F x ∂μhat)) := (hgen1 F).comp hψ.tendsto_atTop
  let _ : UniformSpace K := IsTopologicalAddGroup.rightUniformSpace K
  have _ : IsUniformAddGroup K := isUniformAddGroup_of_addCommGroup
  have hFu : UniformContinuous F := CompactSpace.uniformContinuous_of_continuous F.continuous
  have hdiff : Tendsto
      (fun j ↦ (folnerSumAvg ((Φ (φ (ψ j))).image (· + h (ψ j))) fun γ ↦ F (γ +ᵥ (w, z1 - u))) -
        folnerSumAvg (Φ (φ (ψ j))) fun γ ↦ F (γ +ᵥ (x1, z1)))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hT := hFu (Metric.dist_mem_uniformity (half_pos hε))
    rw [uniformity_prod_eq_prod] at hT
    obtain ⟨V1, hV1, V2, hV2, hV⟩ := Filter.mem_prod_iff.mp (Filter.mem_map.mp hT)
    obtain ⟨δ, hδ, hδV⟩ := Metric.mem_uniformity_dist.mp hV1
    rw [uniformity_eq_comap_nhds_zero, mem_comap] at hV2
    obtain ⟨U, hU, hUV⟩ := hV2
    have hev1 : ∀ᶠ j in atTop, 1 / ((ψ j : ℝ) + 1) < δ :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop).eventually (gt_mem_nhds hδ)
    have hev2 : ∀ᶠ j in atTop, α₀ (h (ψ j)) - u ∈ U := by
      have hsub : Tendsto (fun j ↦ α₀ (h (ψ j)) - u) atTop (𝓝 0) := by
        simpa using hu.sub_const u
      exact hsub.eventually hU
    obtain ⟨J, hJ⟩ := (hev1.and hev2).exists_forall_of_atTop
    refine ⟨J, fun j hj ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hJ j hj
    rw [folnerSumAvg_image_add_right, dist_zero_right, ← folnerSumAvg_sub]
    refine (norm_folnerSumAvg_le_bound _ (B := ε / 2) (fun γ hγ ↦ ?_)
      (by positivity)).trans_lt (half_lt_self hε)
    have hpair : ((γ +ᵥ (x1, z1)), ((γ + h (ψ j)) +ᵥ (w, z1 - u))) ∈
        (fun p : (W × K) × (W × K) ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))) ⁻¹' (V1 ×ˢ V2) := by
      refine ⟨hδV ?_, hUV ?_⟩
      · simp only [Prod.vadd_def]
        rw [add_vadd, dist_comm]
        exact (hh (ψ j) γ hγ).trans h1
      · simp only [Prod.vadd_def, Set.mem_preimage, hvaddK, map_add]
        convert h2 using 1
        abel
    have hFpair : dist (F (γ +ᵥ (x1, z1))) (F ((γ + h (ψ j)) +ᵥ (w, z1 - u))) < ε / 2 := hV hpair
    rw [Real.norm_eq_abs, ← Real.dist_eq, dist_comm]
    exact hFpair.le
  simpa using hb.add hdiff

/-- Orbit-closure form of Lemma `\label{K:lem:rebase}` on `AbelianKroneckerGroup α`: if
`μ.support ⊆ closure (orbit w)`, then `(w, d)` is generic for `graphMeasure μ κ` along some Følner
sequence `Ψ`. -/
theorem lem_rebase_of_support_subset {Γ W : Type*} [AddCommGroup Γ] [Countable Γ]
    [MetricSpace W] [CompactSpace W] [MeasurableSpace W] [BorelSpace W]
    [AddAction Γ W] [ContinuousConstVAdd Γ W] {μ : Measure W} [IsProbabilityMeasure μ]
    [ErgodicVAdd Γ W μ] {w : W}
    (hw : μ.support ⊆ closure (Set.range fun γ : Γ ↦ γ +ᵥ w)) {α : Γ →+ CountableTorus}
    {κ : W → AbelianKroneckerGroup α} (hκ : Measurable κ)
    (hκe : ∀ γ : Γ, ∀ᵐ y ∂μ, κ (γ +ᵥ y) = κ y + abelianKroneckerHom α γ) :
    ∃ d : AbelianKroneckerGroup α, ∃ Ψ : ℕ → Finset Γ,
      AddCommGroup.IsFolnerSeq Ψ ∧ IsFolnerGeneric (graphMeasure μ κ) Ψ (w, d) := by
  simpa only [graphMeasure_def] using
    lem_rebase_general hw (abelianKroneckerHom α) vadd_abelianKroneckerGroup hκ hκe

/-- Lemma `\label{K:lem:rebase}` (Re-basing) when `w ∈ W` has dense orbit in `W`: there exist
`d ∈ AbelianKroneckerGroup α` and a Følner sequence `Ψ` such that `(w, d)` is generic for
`graphMeasure μ κ` along `Ψ`. -/
theorem lem_rebase {Γ W : Type*} [AddCommGroup Γ] [Countable Γ]
    [MetricSpace W] [CompactSpace W] [MeasurableSpace W] [BorelSpace W]
    [AddAction Γ W] [ContinuousConstVAdd Γ W] {μ : Measure W} [IsProbabilityMeasure μ]
    [ErgodicVAdd Γ W μ] {w : W} (hw : Dense (Set.range fun γ : Γ ↦ γ +ᵥ w))
    {α : Γ →+ CountableTorus} {κ : W → AbelianKroneckerGroup α} (hκ : Measurable κ)
    (hκe : ∀ γ : Γ, ∀ᵐ y ∂μ, κ (γ +ᵥ y) = κ y + abelianKroneckerHom α γ) :
    ∃ d : AbelianKroneckerGroup α, ∃ Ψ : ℕ → Finset Γ,
      AddCommGroup.IsFolnerSeq Ψ ∧ IsFolnerGeneric (graphMeasure μ κ) Ψ (w, d) :=
  lem_rebase_of_support_subset (by rw [hw.closure_eq]; exact subset_univ _) hκ hκe

end Rebase

/-! ### 2. Support of the graph measure -/

section Stab

/-- Lemma `\label{K:lem:stab}` (Support of the graph measure) for any measurable a.e.-equivariant
map `ι : Z → AbelianKroneckerGroup α`: if `(p, θ)` is generic for `graphMeasure ν ι` along some
sequence `Ψ` and `p ∈ ν.support`, then `(p, θ) ∈ (graphMeasure ν ι).support`. -/
theorem mem_support_graphMeasure_of_isFolnerGeneric {Γ Z : Type*} [AddCommGroup Γ]
    {α : Γ →+ CountableTorus} [TopologicalSpace Z] [CompactSpace Z]
    [TopologicalSpace.MetrizableSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [AddAction Γ Z] [ContinuousConstVAdd Γ Z] {ν : Measure Z} [IsProbabilityMeasure ν]
    [ErgodicVAdd Γ Z ν] {ι : Z → AbelianKroneckerGroup α} (hι : Measurable ι)
    (hιe : ∀ γ : Γ, ∀ᵐ z ∂ν, ι (γ +ᵥ z) = ι z + abelianKroneckerHom α γ)
    {Ψ : ℕ → Finset Γ} {p : Z} {θ : AbelianKroneckerGroup α}
    (hgen : IsFolnerGeneric (graphMeasure ν ι) Ψ (p, θ)) (hp : p ∈ ν.support) :
    (p, θ) ∈ (graphMeasure ν ι).support := by
  set ρ := graphMeasure ν ι with hρ
  have herg : ErgodicVAdd Γ (Z × AbelianKroneckerGroup α) ρ := ergodicVAdd_graphMeasure hι hιe
  have _ : VAddInvariantMeasure Γ (Z × AbelianKroneckerGroup α) ρ := herg.toVAddInvariantMeasure
  have _ : IsProbabilityMeasure ρ := isProbabilityMeasure_graphMeasure hι
  set Sg := ρ.support
  have hSgc : IsClosed Sg := Measure.isClosed_support
  have hproj : ν.support ⊆ Prod.fst '' Sg := by
    have hcl : IsClosed (Prod.fst '' Sg) := (hSgc.isCompact.image continuous_fst).isClosed
    refine Measure.support_subset_of_isClosed hcl ?_
    have hmap : ρ.map Prod.fst = ν := by
      rw [hρ, graphMeasure_def, Measure.map_map measurable_fst (measurable_id'.prodMk hι)]
      exact Measure.map_id
    rw [← hmap]
    refine (ae_map_iff measurable_fst.aemeasurable hcl.measurableSet).mpr ?_
    exact Filter.mem_of_superset Measure.support_mem_ae fun x hx ↦ ⟨x, hx, rfl⟩
  obtain ⟨⟨p', θ0⟩, hθ0, rfl⟩ := hproj hp
  set ζ := θ - θ0 with hζ
  set S : AbelianKroneckerGroup α → Z × AbelianKroneckerGroup α →
      Z × AbelianKroneckerGroup α := fun u x ↦ (x.1, x.2 + u) with hS
  have hScont :
      Continuous fun q : AbelianKroneckerGroup α × (Z × AbelianKroneckerGroup α) ↦ S q.1 q.2 :=
    continuous_snd.fst.prodMk (continuous_snd.snd.add continuous_fst)
  have hSvadd : ∀ (u : AbelianKroneckerGroup α) (γ : Γ) x, γ +ᵥ S u x = S u (γ +ᵥ x) := by
    intro u γ x
    simp only [hS, Prod.vadd_def, vadd_abelianKroneckerGroup]
    ext
    · rfl
    · simp [add_assoc]
  set Sgz := S ζ '' Sg
  have hSgzc : IsClosed Sgz := by
    have heq : Sgz =
        (Homeomorph.prodCongr (Homeomorph.refl Z) (Homeomorph.addRight ζ)) '' Sg := rfl
    rw [heq]
    exact (Homeomorph.isClosed_image _).mpr hSgc
  have hmem : (p', θ) ∈ Sgz := ⟨(p', θ0), hθ0, by simp [hS, hζ]⟩
  have horbit : closure (Set.range fun γ : Γ ↦ γ +ᵥ (p', θ)) ⊆ Sgz := by
    refine closure_minimal ?_ hSgzc
    rintro _ ⟨γ, rfl⟩
    obtain ⟨x, hx, hxe⟩ := hmem
    exact ⟨γ +ᵥ x, vadd_mem_support hx γ, by rw [← hSvadd, hxe]⟩
  have hsub : ∀ x ∈ Sg, S (-ζ) x ∈ Sg := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := horbit (support_subset_closure_orbit_of_isFolnerGeneric hgen hx)
    rw [← hyx]
    simpa [hS] using hy
  have hiter : ∀ n : ℕ, ∀ x ∈ Sg, S (-(n • ζ)) x ∈ Sg := by
    intro n
    induction n with
    | zero => intro x hx; simpa [hS] using hx
    | succ n ih =>
      intro x hx
      have hstep := hsub _ (ih x hx)
      have heq : -((n + 1) • ζ) = -(n • ζ) + -ζ := by rw [succ_nsmul, neg_add]
      simp only [hS] at hstep ⊢
      rwa [heq, ← add_assoc]
  obtain ⟨ζs, φ, hφ, hlim⟩ :=
    CompactSpace.tendsto_subseq (fun n : ℕ ↦ (n • ζ : AbelianKroneckerGroup α))
  set q : ℕ → ℕ := fun l ↦ φ (2 * l + 2) - φ (2 * l) - 1 with hq
  have hq1 : ∀ l, φ (2 * l + 2) = φ (2 * l) + q l + 1 := by
    intro l
    have h1 : φ (2 * l) < φ (2 * l + 1) := hφ (by omega)
    have h2 : φ (2 * l + 1) < φ (2 * l + 2) := hφ (by omega)
    simp only [hq]; omega
  have hconv : Tendsto (fun l ↦ -(q l • ζ)) atTop (𝓝 ζ) := by
    have h2 : Tendsto (fun l ↦ φ (2 * l + 2) • ζ - φ (2 * l) • ζ) atTop (𝓝 (ζs - ζs)) := by
      refine (hlim.comp ?_).sub (hlim.comp ?_)
      · exact tendsto_atTop_mono (fun l ↦ show l ≤ 2 * l + 2 by omega) tendsto_id
      · exact tendsto_atTop_mono (fun l ↦ show l ≤ 2 * l by omega) tendsto_id
    rw [sub_self] at h2
    have h3 : (fun l ↦ -(q l • ζ)) =
        fun l ↦ ζ - (φ (2 * l + 2) • ζ - φ (2 * l) • ζ) := by
      funext l
      rw [hq1 l, add_smul, add_smul, one_smul]
      abel
    rw [h3]
    simpa using (tendsto_const_nhds (x := ζ)).sub h2
  have hlimS : Tendsto (fun l ↦ S (-(q l • ζ)) (p', θ0)) atTop (𝓝 (S ζ (p', θ0))) :=
    (hScont.tendsto (ζ, (p', θ0))).comp (hconv.prodMk_nhds tendsto_const_nhds)
  have hmem0 := hSgc.mem_of_tendsto hlimS (.of_forall fun l ↦ hiter _ _ hθ0)
  simpa [hS, hζ] using hmem0

/-- Named statement `lem_stab` of Lemma `\label{K:lem:stab}` for a Kronecker map `ι`. -/
theorem lem_stab {Γ Z : Type*} [AddCommGroup Γ] {α : Γ →+ CountableTorus}
    [TopologicalSpace Z] [CompactSpace Z] [TopologicalSpace.MetrizableSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [AddAction Γ Z] [ContinuousConstVAdd Γ Z]
    {ν : Measure Z} [IsProbabilityMeasure ν] [ErgodicVAdd Γ Z ν]
    {ι : Z → AbelianKroneckerGroup α} (hι : IsAbelianKroneckerMap ν α ι)
    {Ψ : ℕ → Finset Γ} (hΨ : AddCommGroup.IsFolnerSeq Ψ) {p : Z}
    {θ : AbelianKroneckerGroup α} (hgen : IsFolnerGeneric (graphMeasure ν ι) Ψ (p, θ))
    (hp : p ∈ ν.support) :
    (p, θ) ∈ (graphMeasure ν ι).support := by
  have _ := hΨ.nonempty 0
  exact mem_support_graphMeasure_of_isFolnerGeneric hι.measurable hι.ae_equivariant hgen hp

end Stab

/-! ### 3. Phase Returns (`\label{K:lem:phase}` (a)–(b)) -/

section Phase

/-- Lemma `\label{K:lem:phase}` (a) (`phase_const`): for two factor maps `L, U : W → Z` from an
ergodic system `(W, μ)` to `(Z, ν)` and a rotation factor `ι : Z → AbelianKroneckerGroup α`,
there is `r : AbelianKroneckerGroup α` with `ι ∘ U =ᵐ[μ] ι ∘ L + r`. -/
theorem phase_const {Γ W Z : Type*} [AddCommGroup Γ] [MeasurableSpace W] [MeasurableSpace Z]
    [AddAction Γ W] [AddAction Γ Z] {α : Γ →+ CountableTorus}
    {μ : Measure W} [ErgodicVAdd Γ W μ] {ν : Measure Z} {L U : W → Z}
    (hL : IsFactorMap (Γ := Γ) μ ν L) (hU : IsFactorMap (Γ := Γ) μ ν U)
    {ι : Z → AbelianKroneckerGroup α} (hι : IsRotationFactor ν α ι) :
    ∃ r : AbelianKroneckerGroup α, ∀ᵐ x ∂μ, ι (U x) = ι (L x) + r := by
  have hg : Measurable fun x ↦ ι (U x) - ι (L x) :=
    (hι.measurable.comp hU.measurable).sub (hι.measurable.comp hL.measurable)
  obtain ⟨r, hr⟩ := ergodicVAdd_ae_eq_const (Γ := Γ) hg fun γ ↦ by
    filter_upwards [hU.ae_equivariant_comp hι γ, hL.ae_equivariant_comp hι γ] with y h1 h2
    simp only [h1, h2]; abel
  exact ⟨r, hr.mono fun y hy ↦ by
    have hy' : ι (U y) - ι (L y) = r := hy
    rw [← hy']; abel⟩

/-- Named statement `lem_phase_a` of Lemma `\label{K:lem:phase}` (a) for a Kronecker map `ι`. -/
theorem lem_phase_a {Γ W Z : Type*} [AddCommGroup Γ] [MeasurableSpace W] [MeasurableSpace Z]
    [AddAction Γ W] [AddAction Γ Z] {α : Γ →+ CountableTorus}
    {μ : Measure W} [ErgodicVAdd Γ W μ] {ν : Measure Z} {L U : W → Z}
    (hL : IsFactorMap (Γ := Γ) μ ν L) (hU : IsFactorMap (Γ := Γ) μ ν U)
    {ι : Z → AbelianKroneckerGroup α} (hι : IsAbelianKroneckerMap ν α ι) :
    ∃ r : AbelianKroneckerGroup α, ∀ᵐ x ∂μ, ι (U x) = ι (L x) + r :=
  phase_const hL hU (isRotationFactor_of_isAbelianKroneckerMap hι)

/-- Lemma `\label{K:lem:phase}` (b) (`phase_returns`): if `U w ∈ ν.support`, then for every open
`V ∋ U w` and every open `O ∋ 0` in `AbelianKroneckerGroup α`, there exist a Følner sequence `Ω`
and `c > 0` such that `{γ : γ +ᵥ L w ∈ V ∧ abelianKroneckerHom α γ - r ∈ O}` has relative density
`> c` eventually along `Ω`. -/
theorem phase_returns {Γ W Z : Type*} [AddCommGroup Γ] [Countable Γ] [MetricSpace W]
    [CompactSpace W] [MeasurableSpace W] [BorelSpace W] [AddAction Γ W]
    [ContinuousConstVAdd Γ W] [TopologicalSpace Z] [CompactSpace Z]
    [TopologicalSpace.MetrizableSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [AddAction Γ Z] [ContinuousConstVAdd Γ Z] {μ : Measure W} [IsProbabilityMeasure μ]
    [ErgodicVAdd Γ W μ] {Ψ : ℕ → Finset Γ} {w : W} (hw : IsFolnerGeneric μ Ψ w)
    {ν : Measure Z} [IsProbabilityMeasure ν] [ErgodicVAdd Γ Z ν] {L U : W → Z}
    (hLc : Continuous L) (hUc : Continuous U)
    (hLe : ∀ (γ : Γ) (x : W), L (γ +ᵥ x) = γ +ᵥ L x)
    (hUe : ∀ (γ : Γ) (x : W), U (γ +ᵥ x) = γ +ᵥ U x)
    (hLmap : μ.map L = ν) (hUmap : μ.map U = ν)
    {α : Γ →+ CountableTorus} {ι : Z → AbelianKroneckerGroup α} (hι : IsRotationFactor ν α ι)
    {r : AbelianKroneckerGroup α} (hr : ∀ᵐ x ∂μ, ι (U x) = ι (L x) + r)
    (hUw : U w ∈ ν.support) {V : Set Z} (hV : IsOpen V) (hwV : U w ∈ V)
    {O : Set (AbelianKroneckerGroup α)} (hO : IsOpen O) (hO0 : (0 : AbelianKroneckerGroup α) ∈ O) :
    ∃ Ω : ℕ → Finset Γ, AddCommGroup.IsFolnerSeq Ω ∧ ∃ c : ℝ, 0 < c ∧
      ∀ᶠ M in atTop, c < AddCommGroup.folnerRelDensity (Ω M)
        {γ : Γ | γ +ᵥ L w ∈ V ∧ abelianKroneckerHom α γ - r ∈ O} := by
  have hL : IsFactorMap (Γ := Γ) μ ν L := IsFactorMap.of_equivariant hLc.measurable hLe hLmap
  have hsupp := support_subset_closure_orbit_of_isFolnerGeneric hw
  set κ' : W → AbelianKroneckerGroup α := fun x ↦ ι (L x) with hκ'
  have hκ'm : Measurable κ' := hι.measurable.comp hLc.measurable
  have hκ'e : ∀ γ : Γ, ∀ᵐ y ∂μ, κ' (γ +ᵥ y) = κ' y + abelianKroneckerHom α γ :=
    hL.ae_equivariant_comp hι
  obtain ⟨d, Ω, hΩ, hgen⟩ := lem_rebase_of_support_subset hsupp hκ'm hκ'e
  set ΦL : W × AbelianKroneckerGroup α → Z × AbelianKroneckerGroup α := fun x ↦ (L x.1, x.2)
  set ΦU : W × AbelianKroneckerGroup α → Z × AbelianKroneckerGroup α := fun x ↦ (U x.1, x.2 + r)
  have hΦLc : Continuous ΦL := (hLc.comp continuous_fst).prodMk continuous_snd
  have hΦUc : Continuous ΦU :=
    (hUc.comp continuous_fst).prodMk (continuous_snd.add continuous_const)
  have hΦLe : ∀ (γ : Γ) x, ΦL (γ +ᵥ x) = γ +ᵥ ΦL x := fun γ x ↦ by
    simp [ΦL, Prod.vadd_def, hLe]
  have hΦUe : ∀ (γ : Γ) x, ΦU (γ +ᵥ x) = γ +ᵥ ΦU x := fun γ x ↦ by
    simp [ΦU, Prod.vadd_def, hUe, vadd_abelianKroneckerGroup, add_assoc]
  have hmapL : (graphMeasure μ κ').map ΦL = graphMeasure ν ι := by
    rw [graphMeasure_def, graphMeasure_def, Measure.map_map hΦLc.measurable
      (measurable_id'.prodMk hκ'm), ← hLmap,
      Measure.map_map (measurable_id'.prodMk hι.measurable) hLc.measurable]
    rfl
  have hmapU : (graphMeasure μ κ').map ΦU = graphMeasure ν ι := by
    rw [graphMeasure_def, graphMeasure_def, Measure.map_map hΦUc.measurable
      (measurable_id'.prodMk hκ'm), ← hUmap,
      Measure.map_map (measurable_id'.prodMk hι.measurable) hUc.measurable]
    refine Measure.map_congr (hr.mono fun x hx ↦ ?_)
    simp [ΦU, hκ', hx]
  have hgL : IsFolnerGeneric (graphMeasure ν ι) Ω (L w, d) := by
    have h1 := isFolnerGeneric_map_continuous hgen hΦLc (fun γ ↦ hΦLe γ (w, d))
    rwa [hmapL] at h1
  have hgU : IsFolnerGeneric (graphMeasure ν ι) Ω (U w, d + r) := by
    have h1 := isFolnerGeneric_map_continuous hgen hΦUc (fun γ ↦ hΦUe γ (w, d))
    rwa [hmapU] at h1
  have hmemU := mem_support_graphMeasure_of_isFolnerGeneric hι.measurable hι.ae_equivariant
    hgU hUw
  set S : Set (Z × AbelianKroneckerGroup α) := {x | x.1 ∈ V ∧ x.2 - (d + r) ∈ O}
  have hSo : IsOpen S :=
    (hV.preimage continuous_fst).inter (hO.preimage (continuous_snd.sub continuous_const))
  have hSmem : (U w, d + r) ∈ S := ⟨hwV, by simpa using hO0⟩
  have hpos : 0 < graphMeasure ν ι S :=
    (Measure.mem_support_iff_forall _).mp hmemU S (hSo.mem_nhds hSmem)
  have _ : IsProbabilityMeasure (graphMeasure ν ι) :=
    isProbabilityMeasure_graphMeasure hι.measurable
  obtain ⟨c, hc, hev⟩ := exists_eventually_lt_folnerRelDensity_of_isFolnerGeneric hgL hSo hpos
  refine ⟨Ω, hΩ, c, hc, hev.mono fun M hM ↦ ?_⟩
  convert hM using 2
  ext γ
  simp only [S, Set.mem_ofPred_eq, Prod.vadd_def, vadd_abelianKroneckerGroup]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩ <;> convert h2 using 1 <;> abel

/-- Full statement of Lemma `\label{K:lem:phase}` (b) (`lem_phase_b`), including positive lower
density along `Ω` and positive upper Banach density of
`{γ : γ +ᵥ L w ∈ V ∧ abelianKroneckerHom α γ ∈ (r + ·) '' O}`. -/
theorem lem_phase_b {Γ W Z : Type*} [AddCommGroup Γ] [Countable Γ] [MetricSpace W]
    [CompactSpace W] [MeasurableSpace W] [BorelSpace W] [AddAction Γ W]
    [ContinuousConstVAdd Γ W] [TopologicalSpace Z] [CompactSpace Z]
    [TopologicalSpace.MetrizableSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [AddAction Γ Z] [ContinuousConstVAdd Γ Z] {μ : Measure W} [IsProbabilityMeasure μ]
    [ErgodicVAdd Γ W μ] {Ψ : ℕ → Finset Γ} (hΨ : AddCommGroup.IsFolnerSeq Ψ) {w : W}
    (hw : IsFolnerGeneric μ Ψ w) {ν : Measure Z} [IsProbabilityMeasure ν]
    [ErgodicVAdd Γ Z ν] {L U : W → Z} (hLc : Continuous L) (hUc : Continuous U)
    (hLe : ∀ (γ : Γ) (x : W), L (γ +ᵥ x) = γ +ᵥ L x)
    (hUe : ∀ (γ : Γ) (x : W), U (γ +ᵥ x) = γ +ᵥ U x)
    (hLmap : μ.map L = ν) (hUmap : μ.map U = ν)
    {α : Γ →+ CountableTorus} {ι : Z → AbelianKroneckerGroup α}
    (hι : IsAbelianKroneckerMap ν α ι) {r : AbelianKroneckerGroup α}
    (hr : ∀ᵐ x ∂μ, ι (U x) = ι (L x) + r) (hUw : U w ∈ ν.support) {V : Set Z} (hV : IsOpen V)
    (hwV : U w ∈ V) {O : Set (AbelianKroneckerGroup α)} (hO : IsOpen O)
    (hO0 : (0 : AbelianKroneckerGroup α) ∈ O) :
    let R := {γ : Γ | γ +ᵥ L w ∈ V ∧ abelianKroneckerHom α γ ∈ (r + ·) '' O}
    (∃ Ω : ℕ → Finset Γ, AddCommGroup.IsFolnerSeq Ω ∧ ∃ c : ℝ, 0 < c ∧
      ∀ᶠ M in atTop, c < AddCommGroup.folnerRelDensity (Ω M) R) ∧
      0 < AddCommGroup.upperBanachDensity R := by
  have _ := hΨ.nonempty 0
  set R := {γ : Γ | γ +ᵥ L w ∈ V ∧ abelianKroneckerHom α γ ∈ (r + ·) '' O}
  have hR_eq : R = {γ : Γ | γ +ᵥ L w ∈ V ∧ abelianKroneckerHom α γ - r ∈ O} := by
    ext γ
    simp only [R, Set.mem_ofPred_eq, Set.mem_image]
    refine and_congr_right fun _ ↦ ⟨?_, fun h ↦ ⟨abelianKroneckerHom α γ - r, h, by abel⟩⟩
    rintro ⟨o, ho, heq⟩
    rwa [← heq, add_sub_cancel_left]
  obtain ⟨Ω, hΩ, c, hc, hev⟩ := phase_returns hw hLc hUc hLe hUe hLmap hUmap
    (isRotationFactor_of_isAbelianKroneckerMap hι) hr hUw hV hwV hO hO0
  rw [← hR_eq] at hev
  refine ⟨⟨Ω, hΩ, c, hc, hev⟩, ?_⟩
  have hle_upper : c ≤ AddCommGroup.folnerUpperDensity Ω R :=
    le_limsup_of_frequently_le (hev.mono fun _ h ↦ h.le).frequently
      ⟨1, eventually_map.mpr (.of_forall fun _ ↦ AddCommGroup.folnerRelDensity_le_one _ _)⟩
  exact hc.trans_le (hle_upper.trans (AddCommGroup.folnerUpperDensity_le_upperBanachDensity hΩ R))

end Phase

/-! ### 4. Pointwise Support (`\label{K:lem:PS}` and `\label{K:rem:PS}`) -/

section PointwiseSupport

/-- Key null-set estimate in the proof of Lemma `\label{K:lem:PS}`: if `(p, θ) ∈ supp ρ_ν` and
`O₁ ∋ p`, `O₂` are open in `Z`, then `graphMeasure ν ι (O₂ ×ˢ {φ | J_{φ - θ}(O₁ × O₂) = 0}) = 0`. -/
theorem IsRotationFactor.graphMeasure_null_of_mem_support {Γ Z : Type*} [AddCommGroup Γ]
    {α : Γ →+ CountableTorus} [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [StandardBorelSpace Z] [AddAction Γ Z] {ν : Measure Z} [IsProbabilityMeasure ν]
    {ι : Z → AbelianKroneckerGroup α} (hι : IsRotationFactor ν α ι) {p : Z}
    {θ : AbelianKroneckerGroup α} (hpθ : (p, θ) ∈ (graphMeasure ν ι).support)
    {O₁ O₂ : Set Z} (hO₁ : IsOpen O₁) (hp : p ∈ O₁) (hO₂ : IsOpen O₂) :
    graphMeasure ν ι
      (O₂ ×ˢ {φ : AbelianKroneckerGroup α |
        (relativeProduct ν ι (φ - θ)).real (O₁ ×ˢ O₂) = 0}) = 0 := by
  have hm₁ := hO₁.measurableSet
  have hm₂ := hO₂.measurableSet
  set f := fiberMeasureReal ν ι O₁
  set g := fiberMeasureReal ν ι O₂
  have hfm : Measurable f := measurable_fiberMeasureReal hm₁
  have hgm : Measurable g := measurable_fiberMeasureReal hm₂
  set F : AbelianKroneckerGroup α → ℝ := fun t ↦ ∫ ξ, f ξ * g (ξ + t) ∂abelianKroneckerHaar α
    with hF
  have hFc : Continuous F :=
    continuous_integral_mul_translate hfm hgm (abs_fiberMeasureReal_le_one ν ι O₁)
      (abs_fiberMeasureReal_le_one ν ι O₂)
  have hJF : ∀ t, (relativeProduct ν ι t).real (O₁ ×ˢ O₂) = F t :=
    fun t ↦ relativeProduct_real_prod hm₁ hm₂ t
  set C := {φ : AbelianKroneckerGroup α | F (φ - θ) = 0} with hCdef
  have hCset : {φ | (relativeProduct ν ι (φ - θ)).real (O₁ ×ˢ O₂) = 0} = C := by
    ext φ; simp [hCdef, hJF]
  rw [hCset]
  have hCc : IsClosed C :=
    isClosed_eq (hFc.comp (continuous_id.sub continuous_const)) continuous_const
  have hCm := hCc.measurableSet
  have _ : IsProbabilityMeasure (graphMeasure ν ι) :=
    isProbabilityMeasure_graphMeasure hι.measurable
  rw [← measureReal_eq_zero_iff, graphMeasure_real_prod hι hm₂ hCm]
  set h : AbelianKroneckerGroup α → ℝ := fun φ ↦ C.indicator (fun _ ↦ (1 : ℝ)) φ * g φ with hh
  have hhm : Measurable h := (measurable_const.indicator hCm).mul hgm
  have hh0 : ∀ φ, 0 ≤ h φ := fun _ ↦
    mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      (fiberMeasureReal_nonneg ν ι O₂ _)
  have hh1 : ∀ φ, |h φ| ≤ 1 := fun φ ↦ by
    rw [abs_of_nonneg (hh0 φ)]
    simp only [hh, Set.indicator]
    split_ifs
    · simpa using fiberMeasureReal_le_one ν ι O₂ φ
    · simp
  have hint_h : Integrable h (abelianKroneckerHaar α) :=
    Integrable.of_bound hhm.aestronglyMeasurable 1
      (.of_forall fun φ ↦ by simpa [Real.norm_eq_abs] using hh1 φ)
  by_contra hne
  have hI : 0 < ∫ φ, h φ ∂abelianKroneckerHaar α :=
    lt_of_le_of_ne (integral_nonneg hh0) (Ne.symm hne)
  set R0 : AbelianKroneckerGroup α → ℝ := fun s ↦ ∫ φ, h φ * g (φ + s) ∂abelianKroneckerHaar α
    with hR0
  have hR0c : Continuous R0 :=
    continuous_integral_mul_translate hhm hgm hh1 (abs_fiberMeasureReal_le_one ν ι O₂)
  set R : AbelianKroneckerGroup α → ℝ := fun k ↦ R0 (k - θ) with hR
  have hRc : Continuous R := hR0c.comp (continuous_id.sub continuous_const)
  have hR_nonneg : ∀ k, 0 ≤ R k := fun _ ↦
    integral_nonneg fun φ ↦ mul_nonneg (hh0 φ) (fiberMeasureReal_nonneg ν ι O₂ _)
  have hRθ : 0 < R θ := by
    have heq : R θ = ∫ φ, h φ ^ 2 ∂abelianKroneckerHaar α := by
      simp only [hR, hR0, sub_self, add_zero]
      congr 1; funext φ
      simp only [hh, Set.indicator]
      split_ifs
      · ring
      · ring
    have hcs := integral_mul_sq_le (μ := abelianKroneckerHaar α) (F := h) (G := fun _ ↦ 1)
      (Integrable.of_bound (hhm.pow_const 2).aestronglyMeasurable 1 (.of_forall fun φ ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (hh1 φ)))
      (integrable_const _) (by simpa using hint_h)
    have e2 : ∫ _φ, (1 : ℝ) ^ 2 ∂abelianKroneckerHaar α = 1 := by simp
    simp only [mul_one] at hcs
    rw [e2, mul_one] at hcs
    rw [heq]
    nlinarith
  set N := {k : AbelianKroneckerGroup α | R θ / 2 < R k}
  have hNo : IsOpen N := isOpen_lt continuous_const hRc
  have hθN : θ ∈ N := by simp [N]; linarith
  have hpos : 0 < (graphMeasure ν ι).real (O₁ ×ˢ N) := by
    have hpN := (Measure.mem_support_iff_forall _).mp hpθ _ ((hO₁.prod hNo).mem_nhds ⟨hp, hθN⟩)
    exact ENNReal.toReal_pos hpN.ne' (measure_ne_top _ _)
  rw [graphMeasure_real_prod hι hm₁ hNo.measurableSet] at hpos
  have hfR_int : Integrable (fun k ↦ f k * R k) (abelianKroneckerHaar α) := by
    refine Integrable.of_bound (hfm.mul hRc.measurable).aestronglyMeasurable 1
      (.of_forall fun k ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hR1 : |R k| ≤ 1 := by
      rw [abs_of_nonneg (hR_nonneg k)]
      calc R k ≤ ∫ _φ, (1 : ℝ) ∂abelianKroneckerHaar α := by
            refine integral_mono_of_nonneg
              (.of_forall fun φ ↦ mul_nonneg (hh0 φ) (fiberMeasureReal_nonneg ν ι O₂ _))
              (integrable_const _) (.of_forall fun φ ↦ ?_)
            have h1 := hh1 φ
            have h2 := fiberMeasureReal_le_one ν ι O₂ (φ + (k - θ))
            have h3 := fiberMeasureReal_nonneg ν ι O₂ (φ + (k - θ))
            rw [abs_of_nonneg (hh0 φ)] at h1
            nlinarith
        _ = 1 := by simp
    exact (mul_le_mul (abs_fiberMeasureReal_le_one ν ι O₁ k) hR1 (abs_nonneg _)
      zero_le_one).trans (by norm_num)
  have hlow : (R θ / 2) * ∫ k, N.indicator (fun _ ↦ (1 : ℝ)) k * f k ∂abelianKroneckerHaar α ≤
      ∫ k, f k * R k ∂abelianKroneckerHaar α := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun k ↦ ?_) hfR_int (.of_forall fun k ↦ ?_)
    · exact mul_nonneg (by linarith)
        (mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
          (fiberMeasureReal_nonneg ν ι O₁ k))
    · dsimp only
      simp only [Set.indicator]
      split_ifs with hk
      · have hk' : R θ / 2 < R k := hk
        have hf0 := fiberMeasureReal_nonneg ν ι O₁ k
        nlinarith
      · simp only [zero_mul, mul_zero]
        exact mul_nonneg (fiberMeasureReal_nonneg ν ι O₁ k) (hR_nonneg k)
  have hfub : ∫ k, f k * R k ∂abelianKroneckerHaar α =
      ∫ φ, h φ * F (φ - θ) ∂abelianKroneckerHaar α := by
    have hprod : Integrable (Function.uncurry fun k φ ↦ f k * (h φ * g (φ + (k - θ))))
        ((abelianKroneckerHaar α).prod (abelianKroneckerHaar α)) := by
      refine Integrable.of_bound ?_ 1 (.of_forall fun q ↦ ?_)
      · exact ((hfm.comp measurable_fst).mul ((hhm.comp measurable_snd).mul
          (hgm.comp (measurable_snd.add (measurable_fst.sub_const θ))))).aestronglyMeasurable
      · simp only [Function.uncurry, Real.norm_eq_abs, abs_mul]
        have hab1 : |h q.2| * |fiberMeasureReal ν ι O₂ (q.2 + (q.1 - θ))| ≤ 1 := by
          nlinarith [hh1 q.2, abs_fiberMeasureReal_le_one ν ι O₂ (q.2 + (q.1 - θ)),
            abs_nonneg (h q.2), abs_nonneg (fiberMeasureReal ν ι O₂ (q.2 + (q.1 - θ)))]
        nlinarith [abs_fiberMeasureReal_le_one ν ι O₁ q.1,
          abs_nonneg (fiberMeasureReal ν ι O₁ q.1),
          mul_nonneg (abs_nonneg (h q.2)) (abs_nonneg (fiberMeasureReal ν ι O₂ (q.2 + (q.1 - θ))))]
    calc ∫ k, f k * R k ∂abelianKroneckerHaar α
        = ∫ k, ∫ φ, f k * (h φ * g (φ + (k - θ))) ∂abelianKroneckerHaar α
            ∂abelianKroneckerHaar α := by
          congr 1; funext k; simp only [hR, hR0]; rw [integral_const_mul]
      _ = ∫ φ, ∫ k, f k * (h φ * g (φ + (k - θ))) ∂abelianKroneckerHaar α
            ∂abelianKroneckerHaar α := integral_integral_swap hprod
      _ = ∫ φ, h φ * F (φ - θ) ∂abelianKroneckerHaar α := by
          congr 1; funext φ
          rw [hF, ← integral_const_mul]
          congr 1; funext k
          rw [show φ + (k - θ) = k + (φ - θ) by abel]
          ring
  have hzero : ∫ φ, h φ * F (φ - θ) ∂abelianKroneckerHaar α = 0 := by
    refine integral_eq_zero_of_ae (.of_forall fun φ ↦ ?_)
    simp only [hh, Set.indicator, Pi.zero_apply]
    split_ifs with hφ
    · have hF0 : F (φ - θ) = 0 := hφ
      rw [hF0, mul_zero]
    · simp
  have hmul_pos :
      0 < (R θ / 2) * ∫ k, N.indicator (fun _ ↦ (1 : ℝ)) k * f k ∂abelianKroneckerHaar α :=
    mul_pos (half_pos hRθ) hpos
  linarith [hlow, hfub, hzero, hmul_pos]

/-- Explicit Borel `ρ_ν`-null superset form of Lemma `\label{K:lem:PS}` (`lem_PS`): if
`(p, θ) ∈ (graphMeasure ν ι).support`, there is a Borel set `N ⊆ Z × AbelianKroneckerGroup α`
with `graphMeasure ν ι N = 0` containing
`{(q, φ) | (p, q) ∉ (relativeProduct ν ι (φ - θ)).support}`; in particular
`(p, q) ∈ (relativeProduct ν ι (φ - θ)).support` for `graphMeasure ν ι`-almost every `(q, φ)`. -/
theorem lem_PS {Γ Z : Type*} [AddCommGroup Γ] {α : Γ →+ CountableTorus}
    [TopologicalSpace Z] [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z]
    [StandardBorelSpace Z] [AddAction Γ Z] {ν : Measure Z} [IsProbabilityMeasure ν]
    {ι : Z → AbelianKroneckerGroup α} (hι : IsRotationFactor ν α ι) {p : Z}
    {θ : AbelianKroneckerGroup α} (hpθ : (p, θ) ∈ (graphMeasure ν ι).support) :
    (∃ N : Set (Z × AbelianKroneckerGroup α),
      MeasurableSet N ∧ graphMeasure ν ι N = 0 ∧
        {x : Z × AbelianKroneckerGroup α |
          (p, x.1) ∉ (relativeProduct ν ι (x.2 - θ)).support} ⊆ N) ∧
      ∀ᵐ x ∂graphMeasure ν ι, (p, x.1) ∈ (relativeProduct ν ι (x.2 - θ)).support := by
  classical
  set B := TopologicalSpace.countableBasis Z
  have hB := TopologicalSpace.isBasis_countableBasis Z
  have hBc : B.Countable := TopologicalSpace.countable_countableBasis Z
  have _ : Countable (B × B) := by have _ := hBc.to_subtype; infer_instance
  let cell : B × B → Set (Z × AbelianKroneckerGroup α) := fun o ↦
    if p ∈ (o.1 : Set Z) then
      (o.2 : Set Z) ×ˢ
        {φ : AbelianKroneckerGroup α |
          (relativeProduct ν ι (φ - θ)).real ((o.1 : Set Z) ×ˢ (o.2 : Set Z)) = 0}
    else ∅
  have hcell_m : ∀ o : B × B, MeasurableSet (cell o) := fun o ↦ by
    dsimp only [cell]
    split_ifs with hpo
    · have hm₁ := (hB.isOpen o.1.2).measurableSet
      have hm₂ := (hB.isOpen o.2.2).measurableSet
      have hFc : Continuous fun t ↦ (relativeProduct ν ι t).real ((o.1 : Set Z) ×ˢ (o.2 : Set Z)) :=
        by
          simp only [relativeProduct_real_prod hm₁ hm₂]
          exact continuous_integral_mul_translate (measurable_fiberMeasureReal hm₁)
            (measurable_fiberMeasureReal hm₂) (abs_fiberMeasureReal_le_one ν ι _)
            (abs_fiberMeasureReal_le_one ν ι _)
      have hCc : IsClosed
          {φ : AbelianKroneckerGroup α |
            (relativeProduct ν ι (φ - θ)).real ((o.1 : Set Z) ×ˢ (o.2 : Set Z)) = 0} :=
        isClosed_eq (hFc.comp (continuous_id.sub continuous_const)) continuous_const
      exact hm₂.prod hCc.measurableSet
    · exact MeasurableSet.empty
  have hcell_0 : ∀ o : B × B, graphMeasure ν ι (cell o) = 0 := fun o ↦ by
    dsimp only [cell]
    split_ifs with hpo
    · exact hι.graphMeasure_null_of_mem_support hpθ (hB.isOpen o.1.2) hpo (hB.isOpen o.2.2)
    · simp
  set N := ⋃ o : B × B, cell o
  have hNm : MeasurableSet N := MeasurableSet.iUnion hcell_m
  have hN0 : graphMeasure ν ι N = 0 := measure_iUnion_null hcell_0
  have hsub : {x : Z × AbelianKroneckerGroup α |
      (p, x.1) ∉ (relativeProduct ν ι (x.2 - θ)).support} ⊆ N := by
    intro x hx
    rw [Set.mem_ofPred_eq, Measure.notMem_support_iff_exists] at hx
    obtain ⟨U, hU, hU0⟩ := hx
    obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp hU
    obtain ⟨O₁, hO₁B, hpO₁, hO₁u⟩ := hB.mem_nhds_iff.mp hu
    obtain ⟨O₂, hO₂B, hqO₂, hO₂v⟩ := hB.mem_nhds_iff.mp hv
    have hJ0 : (relativeProduct ν ι (x.2 - θ)).real (O₁ ×ˢ O₂) = 0 := by
      rw [measureReal_eq_zero_iff]
      exact measure_mono_null ((Set.prod_mono hO₁u hO₂v).trans huv) hU0
    refine Set.mem_iUnion.mpr ⟨(⟨O₁, hO₁B⟩, ⟨O₂, hO₂B⟩), ?_⟩
    simp only [cell, hpO₁, ↓reduceIte]
    exact ⟨hqO₂, hJ0⟩
  refine ⟨⟨N, hNm, hN0, hsub⟩, ?_⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hN0] with x hxN
  by_contra hns
  exact hxN (hsub hns)

/-- Almost-everywhere projection of Lemma `\label{K:lem:PS}` on `IsRotationFactor`. -/
theorem IsRotationFactor.ae_mem_support_relativeProduct {Γ Z : Type*} [AddCommGroup Γ]
    {α : Γ →+ CountableTorus} [TopologicalSpace Z] [SecondCountableTopology Z]
    [MeasurableSpace Z] [BorelSpace Z] [StandardBorelSpace Z] [AddAction Γ Z]
    {ν : Measure Z} [IsProbabilityMeasure ν] {ι : Z → AbelianKroneckerGroup α}
    (hι : IsRotationFactor ν α ι) {p : Z} {θ : AbelianKroneckerGroup α}
    (hpθ : (p, θ) ∈ (graphMeasure ν ι).support) :
    ∀ᵐ x ∂graphMeasure ν ι, (p, x.1) ∈ (relativeProduct ν ι (x.2 - θ)).support :=
  (lem_PS hι hpθ).2

/-- Remark `\label{K:rem:PS}`: `(p, θ) ∈ (graphMeasure ν ι).support` is equivalent to
`θ ∈ ((abelianKroneckerHaar α).withDensity (fun ξ ↦ dis ν ι ξ O₁)).support` for every open
neighborhood `O₁` of `p`. -/
theorem rem_PS {Γ Z : Type*} [AddCommGroup Γ] {α : Γ →+ CountableTorus}
    [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z] [StandardBorelSpace Z]
    [AddAction Γ Z] {ν : Measure Z} [IsProbabilityMeasure ν]
    {ι : Z → AbelianKroneckerGroup α} (hι : IsRotationFactor ν α ι)
    (p : Z) (θ : AbelianKroneckerGroup α) :
    (p, θ) ∈ (graphMeasure ν ι).support ↔
      ∀ O₁ : Set Z, IsOpen O₁ → p ∈ O₁ →
        θ ∈ ((abelianKroneckerHaar α).withDensity fun ξ ↦ dis ν ι ξ O₁).support := by
  constructor
  · intro hpθ O₁ hO₁ hp
    rw [Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨N, hNU, hNo, hθN⟩ := mem_nhds_iff.mp hU
    have hpos := (Measure.mem_support_iff_forall _).mp hpθ (O₁ ×ˢ N)
      ((hO₁.prod hNo).mem_nhds ⟨hp, hθN⟩)
    rw [graphMeasure_apply_prod hι hO₁.measurableSet hNo.measurableSet,
      ← withDensity_apply _ hNo.measurableSet] at hpos
    exact hpos.trans_le (measure_mono hNU)
  · intro h
    rw [Measure.mem_support_iff_forall]
    intro W hW
    obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp hW
    obtain ⟨O₁, hO₁u, hO₁o, hpO₁⟩ := mem_nhds_iff.mp hu
    obtain ⟨N, hNv, hNo, hθN⟩ := mem_nhds_iff.mp hv
    have hpos := (Measure.mem_support_iff_forall _).mp (h O₁ hO₁o hpO₁) N (hNo.mem_nhds hθN)
    rw [withDensity_apply _ hNo.measurableSet,
      ← graphMeasure_apply_prod hι hO₁o.measurableSet hNo.measurableSet] at hpos
    exact hpos.trans_le (measure_mono ((Set.prod_mono hO₁u hNv).trans huv))

end PointwiseSupport

end Papers.arxiv_2610_39637
