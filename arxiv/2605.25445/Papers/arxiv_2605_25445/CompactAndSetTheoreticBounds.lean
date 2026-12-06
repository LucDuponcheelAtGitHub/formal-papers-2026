module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuan Gong, Dekui Peng, "Cofinal types of
   topological groups", arXiv:2605.25445, https://arxiv.org/abs/2605.25445. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Filter.RevInclusionDedekind
public import PaperLib.Order.Filter.TukeyTop
public import PaperLib.Order.Filter.Tukey.Additivity
public import PaperLib.SetTheory.Cardinal.PcfCovering
public import PaperLib.Topology.Algebra.Group.FreeUniformTopological
public import Mathlib.Order.Filter.CountableInter
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.Separation.CompletelyRegular
public import Mathlib.Topology.UniformSpace.Pi
public import Papers.arxiv_2605_25445.FinenessAndPBase
public import Papers.arxiv_2605_25445.FreeUniformAbelian
public import Papers.arxiv_2605_25445.FreeUniformGroupTukey
public import Papers.arxiv_2605_25445.PrecompactUniformWeight

import PaperLib.Topology.Cardinal.ProductWeightCellularity
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Algebra.FilterBasis
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Topology.UniformSpace.Separation

/-!
# Compact Spaces, Uniform $P$-Spaces, and Set-Theoretic Tukey Bounds

This module formalizes the compact-space corollaries, set-theoretic consequences under Shelah's
Strong Hypothesis (`Cardinal.ShelahStrongHypothesis`), $\omega$-narrow uniform $P$-space
corollaries, countable-unbounded non-equivalence results, and supplementary universal
subset-poset embeddings and intended-domain witnesses of Gong and Peng
(`arXiv:2605.25445` v2, `CofTypeTopG_revised.tex:1043–1227`):

1. **Compact Hausdorff Spaces (`Corollary \ref{compact}`, `CofTypeTopG_revised.tex:1043–1054`)**:
   for every infinite compact Hausdorff space $X$ of weight $\tau$,
   $\mathcal{N}_e(F(X)) =_T \mathcal{N}_0(A(X)) =_T ([\tau]^{<\omega})^\omega$ (stated directly on
   `[TopologicalSpace X] [CompactSpace X] [T2Space X] [Infinite X]` for `MarkovFreeTopologicalGroup`
   and `FreeAbelianTopologicalGroup`, as well as on `[UniformSpace X]` for their uniform
   counterparts).
2. **Cofinality, Character, and Precompact Tukey Collapse under $\mathrm{SSH}$ (`Lemma \ref{cofp}`,
   `Corollary`, and `Corollary \ref{SSH}`, `CofTypeTopG_revised.tex:1069–1135`)**: under
   `Cardinal.ShelahStrongHypothesis`, exact formulas for $\mathrm{cof}(([\tau]^{<\omega})^\omega)$
   and $\chi(F(X)) = \chi(A(X))$, plus the collapse
   $\mathcal{N}_e(F(X, \mathcal{U})) =_T \mathcal{N}_0(A(X, \mathcal{U})) =_T [\tau]^{<\omega}$
   when $\tau \ge \mathfrak{d}$ and $\mathrm{cf}(\tau) > \aleph_0$.
3. **$\omega$-Narrow Uniform $P$-Spaces (`Corollary`, `CofTypeTopG_revised.tex:1139–1150`)**: for
   every $\omega$-narrow uniform $P$-space $(X, \mathcal{U})$ (via $\mathrm{add}(\mathcal{U}) >
   \aleph_0$ or `[CountableInterFilter (uniformity X)]`),
   $\mathcal{N}_e(F(X, \mathcal{U})) =_T \mathcal{N}_0(A(X, \mathcal{U})) =_T \mathcal{U}$.
4. **Non-Equivalence with $\omega^\omega \times [\tau]^{<\omega_1}$ (`Remark` and
   `Claim \ref{countub}`, `CofTypeTopG_revised.tex:1152–1227`)**: countable unbounded subsets in
   $([\tau]^{<\omega})^\omega$, non-reduction to $\omega^\omega \times [\tau]^{<\omega_1}$ for
   $\tau > \aleph_0$, and the reverse Tukey reduction.
5. **Supplementary Universal Subset-Poset Embedding and Intended-Domain Non-Vacuity Witnesses**:
   $P \le_T [\kappa]^{<\tau}$ when
   $\aleph_0 \le \tau \le \mathrm{add}(P) \le \mathrm{cof}(P) \le \kappa$, plus uncountable
   Cantor-cube and non-discrete $\omega$-narrow uniform $P$-space witnesses.

## Main declarations

- `Papers.arxiv_2605_25445.freeUniformTopologicalGroup_nhds_one_tukeyEquiv_of_compact_t2`,
  `Papers.arxiv_2605_25445.freeUniformAbelian_nhds_zero_tukeyEquiv_of_compact_t2`,
  `Papers.arxiv_2605_25445.markovFreeTopologicalGroup_nhds_one_tukeyEquiv_of_compact_t2`,
  `Papers.arxiv_2605_25445.freeAbelianTopologicalGroup_nhds_zero_tukeyEquiv_of_compact_t2`
- `Papers.arxiv_2605_25445.cof_fun_nat_finset_of_ssh_cases`,
  `Papers.arxiv_2605_25445.pointCharacter_freeGroups_of_compact_t2_of_ssh`,
  `Papers.arxiv_2605_25445.precompact_nhds_tukeyEquiv_finset_of_ssh`
- `Papers.arxiv_2605_25445.omegaNarrow_uniformPSpace_nhds_tukeyEquiv`,
  `Papers.arxiv_2605_25445.omegaNarrow_countableInter_nhds_tukeyEquiv`
- `Papers.arxiv_2605_25445.claim_countub`,
  `Papers.arxiv_2605_25445.fun_nat_finset_not_tukeyLe_prod_countableSubsetPoset`,
  `markovFreeTopologicalGroup_nhds_one_not_tukeyEquiv_prod_countableSubsetPoset`,
  `Papers.arxiv_2605_25445.prod_countableSubsetPoset_tukeyLe_fun_nat_finset`
- `Papers.arxiv_2605_25445.tukeyGe_boundedCardSubsetPoset_of_directed`,
  `Papers.arxiv_2605_25445.exists_uncountable_cantorCube_witness`,
  `Papers.arxiv_2605_25445.exists_nondiscrete_omegaNarrow_uniformPSpace_witness`

## Source correspondence

In `CofTypeTopG_revised.tex` (`arXiv:2605.25445` v2):

- Corollary `compact` (`\label{compact}`, `CofTypeTopG_revised.tex:1043–1054`):
  `freeUniformTopologicalGroup_nhds_one_tukeyEquiv_of_compact_t2`,
  `freeUniformAbelian_nhds_zero_tukeyEquiv_of_compact_t2`,
  `markovFreeTopologicalGroup_nhds_one_tukeyEquiv_of_compact_t2`,
  `freeAbelianTopologicalGroup_nhds_zero_tukeyEquiv_of_compact_t2`.
- Lemma `cofp`, Corollary, and Corollary `SSH` (`\label{cofp}`, `\label{SSH}`,
  `CofTypeTopG_revised.tex:1069–1135`): `cof_fun_nat_finset_of_ssh_cases`,
  `pointCharacter_freeGroups_of_compact_t2_of_ssh`, `precompact_nhds_tukeyEquiv_finset_of_ssh`.
- Corollary (`CofTypeTopG_revised.tex:1139–1150`): `omegaNarrow_uniformPSpace_nhds_tukeyEquiv`,
  `omegaNarrow_countableInter_nhds_tukeyEquiv`.
- Remark and Claim `countub` (`\label{countub}`, `CofTypeTopG_revised.tex:1152–1227`):
  `claim_countub`, `fun_nat_finset_not_tukeyLe_prod_countableSubsetPoset`,
  `markovFreeTopologicalGroup_nhds_one_not_tukeyEquiv_prod_countableSubsetPoset`,
  `prod_countableSubsetPoset_tukeyLe_fun_nat_finset`.

## Formalization notes

None for the definitions and theorems of `CofTypeTopG_revised.tex` (`arXiv:2605.25445` v2).
The theorem `tukeyGe_boundedCardSubsetPoset_of_directed` is retained as a supplementary universal
subset-poset embedding result alongside the v2 theorems.
-/

public section

open Filter Order PaperLib PaperLib.Order PaperLib.UniformSpace Set Topology UniformSpace
open scoped Cardinal Ordinal SetRel Uniformity

namespace Papers.arxiv_2605_25445

universe u v

/-! ### Compact Hausdorff spaces -/

section CompactCorollary

private def orderIsoRevInclusionNhdsOfMulEquiv {G : Type u} {H : Type v}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    (e : G ≃ₜ* H) :
    (nhds (1 : G)).RevInclusionPoset ≃o (nhds (1 : H)).RevInclusionPoset where
  toFun U := Filter.RevInclusionPoset.ofMem (e '' U.elem.1) (by
    have heq : (e '' U.elem.1) = e.symm ⁻¹' U.elem.1 := by
      ext y; refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ by simpa using hx,
        fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩
    rw [heq]
    exact e.symm.continuous.continuousAt.preimage_mem_nhds ((map_one e.symm).symm ▸ U.elem.2))
  invFun V := Filter.RevInclusionPoset.ofMem (e ⁻¹' V.elem.1)
    (e.continuous.continuousAt.preimage_mem_nhds ((map_one e).symm ▸ V.elem.2))
  left_inv U := Filter.RevInclusionPoset.ext (e.toEquiv.preimage_image U.elem.1)
  right_inv V := Filter.RevInclusionPoset.ext (e.toEquiv.image_preimage V.elem.1)
  map_rel_iff' := fun {_ _} ↦ Set.image_subset_image_iff e.injective

private def orderIsoRevInclusionNhdsOfAddEquiv {A : Type u} {B : Type v}
    [AddGroup A] [TopologicalSpace A] [AddGroup B] [TopologicalSpace B]
    (e : A ≃ₜ+ B) :
    (nhds (0 : A)).RevInclusionPoset ≃o (nhds (0 : B)).RevInclusionPoset where
  toFun U := Filter.RevInclusionPoset.ofMem (e '' U.elem.1) (by
    have heq : (e '' U.elem.1) = e.symm ⁻¹' U.elem.1 := by
      ext y; refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ by simpa using hx,
        fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩
    rw [heq]
    exact e.symm.continuous.continuousAt.preimage_mem_nhds ((map_zero e.symm).symm ▸ U.elem.2))
  invFun V := Filter.RevInclusionPoset.ofMem (e ⁻¹' V.elem.1)
    (e.continuous.continuousAt.preimage_mem_nhds ((map_zero e).symm ▸ V.elem.2))
  left_inv U := Filter.RevInclusionPoset.ext (e.toEquiv.preimage_image U.elem.1)
  right_inv V := Filter.RevInclusionPoset.ext (e.toEquiv.image_preimage V.elem.1)
  map_rel_iff' := fun {_ _} ↦ Set.image_subset_image_iff e.injective

private lemma uniformity_tukeyEquiv_finset_topologicalWeight_of_compact_t2
    (X : Type u) [UniformSpace X] [CompactSpace X] [T2Space X] [Infinite X] :
    Order.TukeyEquiv (uniformity X).RevInclusionPoset
      (Finset (TopologicalSpace.topologicalWeight X).ord.ToType) := by
  have hpre : IsPrecompactUniformSpace X := IsPrecompactUniformSpace.of_compactSpace X
  have h1 := uniformity_tukeyEquiv_finset_of_precompact X hpre
  have hcard : #(QuasiUniformity.uniformCharacter (uniformity X).sets).ord.ToType =
      #(TopologicalSpace.topologicalWeight X).ord.ToType := by
    rw [Cardinal.mk_ord_toType, Cardinal.mk_ord_toType]
    exact uniformCharacter_eq_topologicalWeight_of_compact_t2 X
  exact h1.trans (Order.tukeyEquiv_finset_of_cardinal_eq hcard)

/-- For every infinite compact Hausdorff uniform space `X` of topological weight `τ`, the
reverse-inclusion neighborhood filter at `1` in `FreeUniformTopologicalGroup X` is Tukey equivalent
to `(ℕ → Finset τ.ord.ToType)`. -/
theorem freeUniformTopologicalGroup_nhds_one_tukeyEquiv_of_compact_t2
    (X : Type u) [UniformSpace X] [CompactSpace X] [T2Space X] [Infinite X] :
    Order.TukeyEquiv (nhds (1 : FreeUniformTopologicalGroup X)).RevInclusionPoset
      (ℕ → Finset (TopologicalSpace.topologicalWeight X).ord.ToType) := by
  have hU_fin := uniformity_tukeyEquiv_finset_topologicalWeight_of_compact_t2 X
  have hcof_ne_one : Order.cof (uniformity X).RevInclusionPoset ≠ 1 := by
    intro hcof1
    rcases Order.cof_eq_one_iff.mp hcof1 with ⟨U₀, hU₀⟩
    have hU₀_le : ∀ U ∈ uniformity X, U₀.elem.1 ⊆ U := fun U hU ↦
      Filter.RevInclusionPoset.le_iff.mp (hU₀ (Filter.RevInclusionPoset.ofMem U hU))
    have hdisc : DiscreteTopology X := by
      rw [discreteTopology_iff_singleton_mem_nhds]
      intro x
      refine UniformSpace.mem_nhds_iff.mpr ⟨U₀.elem.1, U₀.elem.2, fun y hy ↦ ?_⟩
      rw [Set.mem_singleton_iff]
      by_contra hne
      rcases t2_separation (Ne.symm hne) with ⟨O₁, O₂, hO₁o, _, hxO₁, hyO₂, hdisj⟩
      rcases UniformSpace.mem_nhds_iff.mp (hO₁o.mem_nhds hxO₁) with ⟨E, hE, hEO₁⟩
      exact Set.disjoint_left.mp hdisj (hEO₁ (hU₀_le E hE hy)) hyO₂
    have : Finite X := Set.finite_univ_iff.mp isCompact_univ.finite_of_discrete
    exact _root_.not_finite X
  have : NoTopOrder (uniformity X).RevInclusionPoset :=
    Order.cof_ne_one_iff.mp hcof_ne_one
  have hpre_add : IsTauPrecompactUniformSpace
      (Order.additivity (uniformity X).RevInclusionPoset) X :=
    (isPrecompactUniformSpace_iff_isTauPrecompact_aleph0 X).mp
      (IsPrecompactUniformSpace.of_compactSpace X) |>.mono
      (Order.aleph0_le_additivity_of_noTopOrder (uniformity X).RevInclusionPoset)
  exact
    (freeUniformTopologicalGroup_nhds_one_tukeyEquiv_uniformity_pow X hcof_ne_one hpre_add).trans
      (Order.TukeyEquiv.piCongr fun _ ↦ hU_fin)

/-- For every infinite compact Hausdorff uniform space `X` of topological weight `τ`, the
reverse-inclusion neighborhood filter at `0` in `FreeUniformAbelianTopologicalGroup X` is Tukey
equivalent to `(ℕ → Finset τ.ord.ToType)`. -/
theorem freeUniformAbelian_nhds_zero_tukeyEquiv_of_compact_t2
    (X : Type u) [UniformSpace X] [CompactSpace X] [T2Space X] [Infinite X] :
    Order.TukeyEquiv (nhds (0 : FreeUniformAbelianTopologicalGroup X)).RevInclusionPoset
      (ℕ → Finset (TopologicalSpace.topologicalWeight X).ord.ToType) :=
  (freeUniformAbelian_nhds_zero_tukeyEquiv_uniformity_pow X).1.trans
    (Order.TukeyEquiv.piCongr fun _ ↦
      uniformity_tukeyEquiv_finset_topologicalWeight_of_compact_t2 X)

/-- For every infinite compact Hausdorff space `X` of topological weight `τ`, the reverse-inclusion
neighborhood filter at `1` in `MarkovFreeTopologicalGroup X` is Tukey equivalent to
`(ℕ → Finset τ.ord.ToType)`. -/
theorem markovFreeTopologicalGroup_nhds_one_tukeyEquiv_of_compact_t2
    (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] [Infinite X] :
    Order.TukeyEquiv
      (nhds (1 : MarkovFreeTopologicalGroup X)).RevInclusionPoset
      (ℕ → Finset (TopologicalSpace.topologicalWeight X).ord.ToType) := by
  let t₀ : TopologicalSpace X := inferInstance
  let uFine : UniformSpace X := TopologicalSpace.fineUniformity X
  have htFine : uFine.toTopologicalSpace = t₀ :=
    TopologicalSpace.fineUniformity_toTopologicalSpace_of_completelyRegular X
  have hcomp : @CompactSpace X uFine.toTopologicalSpace := htFine ▸ ‹CompactSpace X›
  have ht2 : @T2Space X uFine.toTopologicalSpace := htFine ▸ ‹T2Space X›
  let e := FreeUniformTopologicalGroup.equivMarkovOfCompletelyRegular X
  have he : Order.TukeyEquiv
      (nhds (1 : MarkovFreeTopologicalGroup X)).RevInclusionPoset
      (@nhds (@FreeUniformTopologicalGroup X uFine)
        (@FreeUniformTopologicalGroup.instTopologicalSpace X uFine) 1).RevInclusionPoset :=
    (orderIsoRevInclusionNhdsOfMulEquiv e).tukeyEquiv
  have hunif : Order.TukeyEquiv
      (@nhds (@FreeUniformTopologicalGroup X uFine)
        (@FreeUniformTopologicalGroup.instTopologicalSpace X uFine) 1).RevInclusionPoset
      (ℕ → Finset (@TopologicalSpace.topologicalWeight X uFine.toTopologicalSpace).ord.ToType) :=
    @freeUniformTopologicalGroup_nhds_one_tukeyEquiv_of_compact_t2 X uFine hcomp ht2 _
  rw [htFine] at hunif
  exact he.trans hunif

/-- For every infinite compact Hausdorff space `X` of topological weight `τ`, the reverse-inclusion
neighborhood filter at `0` in `FreeAbelianTopologicalGroup X` is Tukey equivalent to
`(ℕ → Finset τ.ord.ToType)`. -/
theorem freeAbelianTopologicalGroup_nhds_zero_tukeyEquiv_of_compact_t2
    (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] [Infinite X] :
    Order.TukeyEquiv
      (nhds (0 : FreeAbelianTopologicalGroup X)).RevInclusionPoset
      (ℕ → Finset (TopologicalSpace.topologicalWeight X).ord.ToType) := by
  let t₀ : TopologicalSpace X := inferInstance
  let uFine : UniformSpace X := TopologicalSpace.fineUniformity X
  have htFine : uFine.toTopologicalSpace = t₀ :=
    TopologicalSpace.fineUniformity_toTopologicalSpace_of_completelyRegular X
  have hcomp : @CompactSpace X uFine.toTopologicalSpace := htFine ▸ ‹CompactSpace X›
  have ht2 : @T2Space X uFine.toTopologicalSpace := htFine ▸ ‹T2Space X›
  let e := FreeUniformAbelianTopologicalGroup.equivFreeAbelianOfCompletelyRegular X
  have he : Order.TukeyEquiv
      (nhds (0 : FreeAbelianTopologicalGroup X)).RevInclusionPoset
      (@nhds (@FreeUniformAbelianTopologicalGroup X uFine)
        (@FreeUniformAbelianTopologicalGroup.instTopologicalSpace X uFine) 0).RevInclusionPoset :=
    (orderIsoRevInclusionNhdsOfAddEquiv e).tukeyEquiv
  have hunif : Order.TukeyEquiv
      (@nhds (@FreeUniformAbelianTopologicalGroup X uFine)
        (@FreeUniformAbelianTopologicalGroup.instTopologicalSpace X uFine) 0).RevInclusionPoset
      (ℕ → Finset (@TopologicalSpace.topologicalWeight X uFine.toTopologicalSpace).ord.ToType) :=
    @freeUniformAbelian_nhds_zero_tukeyEquiv_of_compact_t2 X uFine hcomp ht2 _
  rw [htFine] at hunif
  exact he.trans hunif

end CompactCorollary

/-! ### Consequences of Shelah's Strong Hypothesis -/

section ShelahStrongHypothesisBounds

private lemma pointCharacter_eq_cof_nhds {Y : Type u} [TopologicalSpace Y] (y : Y) :
    TopologicalSpace.pointCharacter y = Order.cof (nhds y).RevInclusionPoset := by
  apply le_antisymm
  · rcases Order.exists_cof_eq (nhds y).RevInclusionPoset with ⟨C, hC_cof, hC_mk⟩
    have hopen : ∀ c : C, ∃ U : Set Y, (IsOpen U ∧ y ∈ U) ∧ U ⊆ c.1.elem.1 := fun c ↦
      let ⟨U, hU_sub, hUo, hyU⟩ := mem_nhds_iff.mp c.1.elem.2
      ⟨U, ⟨hUo, hyU⟩, hU_sub⟩
    choose U hU_open hU_sub using hopen
    refine (TopologicalSpace.pointCharacter_le_of_isBase
      (ℬ := Set.range U) (Set.range_subset_iff.mpr hU_open) fun V hV ↦ ?_).trans
      (Cardinal.mk_range_le.trans hC_mk.le)
    rcases hC_cof (Filter.RevInclusionPoset.ofMem V (hV.1.mem_nhds hV.2)) with ⟨c, hcC, hle⟩
    exact ⟨U ⟨c, hcC⟩, Set.mem_range_self _,
      (hU_sub ⟨c, hcC⟩).trans (Filter.RevInclusionPoset.le_iff.mp hle)⟩
  · rcases TopologicalSpace.exists_eq_pointCharacter y with ⟨ℬ, ⟨hℬ_sub, hℬ_base⟩, hℬ_mk⟩
    have hcof : IsCofinal ((fun U : ℬ ↦ Filter.RevInclusionPoset.ofMem U.1
        ((hℬ_sub U.2).1.mem_nhds (hℬ_sub U.2).2)) '' Set.univ) := fun W ↦ by
      rcases mem_nhds_iff.mp W.elem.2 with ⟨V, hVW, hV_open, hyV⟩
      rcases hℬ_base V ⟨hV_open, hyV⟩ with ⟨B, hBℬ, hBV⟩
      refine ⟨Filter.RevInclusionPoset.ofMem B ((hℬ_sub hBℬ).1.mem_nhds (hℬ_sub hBℬ).2),
        ⟨⟨B, hBℬ⟩, Set.mem_univ _, rfl⟩, ?_⟩
      rw [Filter.RevInclusionPoset.le_iff, Filter.RevInclusionPoset.elem_val_ofMem]
      exact hBV.trans hVW
    exact (Order.cof_le hcof).trans ((Cardinal.mk_image_le.trans (by simp)).trans hℬ_mk.le)

/-- Under Shelah's Strong Hypothesis, for every uncountable cardinal `τ > ℵ₀`, the cofinality of
`(ℕ → Finset τ.ord.ToType)` equals `lift(𝔡) * τ` when `ℵ₀ < τ.ord.cof` and
`lift(𝔡) * Order.succ τ` when `τ.ord.cof = ℵ₀`. -/
theorem cof_fun_nat_finset_of_ssh_cases
    (hssh : Cardinal.ShelahStrongHypothesis.{u}) {τ : Cardinal.{u}} (hτ : ℵ₀ < τ) :
    (ℵ₀ < τ.ord.cof →
      Order.cof (ℕ → Finset τ.ord.ToType) =
        Cardinal.lift.{u} Order.dominatingNumber * τ) ∧
    (τ.ord.cof = ℵ₀ →
      Order.cof (ℕ → Finset τ.ord.ToType) =
        Cardinal.lift.{u} Order.dominatingNumber * Order.succ τ) := by
  have hdom_inf : (ℵ₀ : Cardinal.{u}) ≤ Cardinal.lift.{u} Order.dominatingNumber :=
    (Cardinal.aleph0_lt_lift.mpr
      (Order.aleph0_lt_boundingNumber.trans_le Order.boundingNumber_le_dominatingNumber)).le
  refine ⟨fun hcof ↦ ?_, fun hcof ↦ ?_⟩
  · rw [Cardinal.cof_fun_nat_finset_of_ssh_of_aleph0_lt_cof_ord hssh hcof,
      Order.cof_fun_nat_eq_dominatingNumber, Cardinal.mul_eq_max hdom_inf hτ.le]
  · rw [Cardinal.cof_fun_nat_finset_of_ssh_of_cof_ord_eq_aleph0 hssh hτ hcof,
      Order.cof_fun_nat_eq_dominatingNumber,
      Cardinal.mul_eq_max hdom_inf (hτ.le.trans (Order.le_succ τ))]

/-- Under Shelah's Strong Hypothesis, for every infinite compact Hausdorff space `X` of
topological weight `τ`, the local characters of `MarkovFreeTopologicalGroup X` and
`FreeAbelianTopologicalGroup X` equal `lift(𝔡) * τ` when `ℵ₀ < τ.ord.cof` and
`lift(𝔡) * Order.succ τ` when `τ.ord.cof = ℵ₀`. -/
theorem pointCharacter_freeGroups_of_compact_t2_of_ssh
    (hssh : Cardinal.ShelahStrongHypothesis.{u})
    (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] [Infinite X] :
    let τ := TopologicalSpace.topologicalWeight X
    (ℵ₀ < τ.ord.cof →
      TopologicalSpace.pointCharacter (1 : MarkovFreeTopologicalGroup X) =
        Cardinal.lift.{u} Order.dominatingNumber * τ ∧
      TopologicalSpace.pointCharacter (0 : FreeAbelianTopologicalGroup X) =
        Cardinal.lift.{u} Order.dominatingNumber * τ) ∧
    (τ.ord.cof = ℵ₀ →
      TopologicalSpace.pointCharacter (1 : MarkovFreeTopologicalGroup X) =
        Cardinal.lift.{u} Order.dominatingNumber * Order.succ τ ∧
      TopologicalSpace.pointCharacter (0 : FreeAbelianTopologicalGroup X) =
        Cardinal.lift.{u} Order.dominatingNumber * Order.succ τ) := by
  intro τ
  have hχF : TopologicalSpace.pointCharacter (1 : MarkovFreeTopologicalGroup X) =
      Order.cof (ℕ → Finset τ.ord.ToType) :=
    (pointCharacter_eq_cof_nhds _).trans
      (markovFreeTopologicalGroup_nhds_one_tukeyEquiv_of_compact_t2 X).cof_congr
  have hχA : TopologicalSpace.pointCharacter (0 : FreeAbelianTopologicalGroup X) =
      Order.cof (ℕ → Finset τ.ord.ToType) :=
    (pointCharacter_eq_cof_nhds _).trans
      (freeAbelianTopologicalGroup_nhds_zero_tukeyEquiv_of_compact_t2 X).cof_congr
  refine ⟨fun hcof ↦ ?_, fun hcof ↦ ?_⟩
  · have hτ : ℵ₀ < τ := hcof.trans_le (Ordinal.cof_ord_le τ)
    have hc := (cof_fun_nat_finset_of_ssh_cases hssh hτ).1 hcof
    exact ⟨hχF.trans hc, hχA.trans hc⟩
  · have hτ_ge : ℵ₀ ≤ τ :=
      (TopologicalSpace.aleph0_le_piWeight (X := X)).trans
        (TopologicalSpace.piWeight_le_topologicalWeight X)
    rcases eq_or_lt_of_le hτ_ge with hτ_eq | hτ_lt
    · have hdom_gt : (ℵ₀ : Cardinal.{u}) < Cardinal.lift.{u} Order.dominatingNumber :=
        Cardinal.aleph0_lt_lift.mpr
          (Order.aleph0_lt_boundingNumber.trans_le Order.boundingNumber_le_dominatingNumber)
      have hc : Order.cof (ℕ → Finset τ.ord.ToType) =
          Cardinal.lift.{u} Order.dominatingNumber * Order.succ τ := by
        rw [← hτ_eq, Cardinal.cof_fun_nat_finset_aleph0, Order.cof_fun_nat_eq_dominatingNumber,
          Cardinal.mul_eq_max hdom_gt.le (Order.le_succ ℵ₀),
          max_eq_left (Order.succ_le_of_lt hdom_gt)]
      exact ⟨hχF.trans hc, hχA.trans hc⟩
    · have hc := (cof_fun_nat_finset_of_ssh_cases hssh hτ_lt).2 hcof
      exact ⟨hχF.trans hc, hχA.trans hc⟩

/-- Under Shelah's Strong Hypothesis, for every infinite separated precompact uniform space `(X, 𝒰)`
whose uniform weight `τ` satisfies `lift(𝔡) ≤ τ` and `ℵ₀ < τ.ord.cof`, the identity neighborhood
filters of `FreeUniformTopologicalGroup X` and `FreeUniformAbelianTopologicalGroup X` are both
Tukey equivalent to `Finset τ.ord.ToType`. -/
theorem precompact_nhds_tukeyEquiv_finset_of_ssh
    (hssh : Cardinal.ShelahStrongHypothesis.{u})
    (X : Type u) [UniformSpace X] [T0Space X] [Infinite X]
    (hpre : IsPrecompactUniformSpace X)
    (hdom : Cardinal.lift.{u} Order.dominatingNumber ≤
      QuasiUniformity.uniformCharacter (uniformity X).sets)
    (hcof : ℵ₀ < (QuasiUniformity.uniformCharacter (uniformity X).sets).ord.cof) :
    let τ := QuasiUniformity.uniformCharacter (uniformity X).sets
    Order.TukeyEquiv (nhds (1 : FreeUniformTopologicalGroup X)).RevInclusionPoset
      (Finset τ.ord.ToType) ∧
    Order.TukeyEquiv (nhds (0 : FreeUniformAbelianTopologicalGroup X)).RevInclusionPoset
      (Finset τ.ord.ToType) := by
  intro τ
  have hU_fin : Order.TukeyEquiv (uniformity X).RevInclusionPoset (Finset τ.ord.ToType) :=
    uniformity_tukeyEquiv_finset_of_precompact X hpre
  have hτ : ℵ₀ < τ := hcof.trans_le (Ordinal.cof_ord_le τ)
  have hinf_τ : Infinite τ.ord.ToType := by
    rw [Cardinal.infinite_iff, Cardinal.mk_ord_toType]
    exact hτ.le
  have hcof_ne_one : Order.cof (uniformity X).RevInclusionPoset ≠ 1 := by
    rw [hU_fin.cof_congr, Order.cof_finset_of_infinite, Cardinal.mk_ord_toType]
    exact (Cardinal.one_lt_aleph0.trans hτ).ne'
  have : NoTopOrder (uniformity X).RevInclusionPoset := Order.cof_ne_one_iff.mp hcof_ne_one
  have hpre_add : IsTauPrecompactUniformSpace
      (Order.additivity (uniformity X).RevInclusionPoset) X :=
    (isPrecompactUniformSpace_iff_isTauPrecompact_aleph0 X).mp hpre |>.mono
      (Order.aleph0_le_additivity_of_noTopOrder (uniformity X).RevInclusionPoset)
  have hpow_fin : Order.TukeyEquiv (ℕ → Finset τ.ord.ToType) (Finset τ.ord.ToType) := by
    have hcof_pow : Order.cof (ℕ → Finset τ.ord.ToType) = τ :=
      Cardinal.cof_fun_nat_finset_eq_of_ssh_of_cof_le hssh hcof
        (Order.cof_fun_nat_eq_dominatingNumber ▸ hdom)
    refine ⟨Order.tukeyGe_iff_exists_forall_exists_le.mpr
      ⟨fun f ↦ f 0, fun s ↦ ⟨fun _ ↦ s, fun _ hf ↦ hf 0⟩⟩,
      Order.tukeyGe_finset_of_cof_le hcof_pow.le⟩
  exact
    ⟨(freeUniformTopologicalGroup_nhds_one_tukeyEquiv_uniformity_pow X hcof_ne_one hpre_add).trans
      ((Order.TukeyEquiv.piCongr fun _ ↦ hU_fin).trans hpow_fin),
     (freeUniformAbelian_nhds_zero_tukeyEquiv_uniformity_pow X).1.trans
      ((Order.TukeyEquiv.piCongr fun _ ↦ hU_fin).trans hpow_fin)⟩

end ShelahStrongHypothesisBounds

/-! ### $\omega$-narrow uniform $P$-spaces -/

section OmegaNarrowUniformPSpace

/-- If `(X, 𝒰)` is an `ℵ₁`-precompact uniform space with `ℵ₀ < additivity(𝒰)`, then the
reverse-inclusion identity neighborhood filters of `FreeUniformTopologicalGroup X` and
`FreeUniformAbelianTopologicalGroup X` are both Tukey equivalent to
`(uniformity X).RevInclusionPoset`. -/
theorem omegaNarrow_uniformPSpace_nhds_tukeyEquiv
    (X : Type u) [UniformSpace X]
    (hnarrow : IsTauPrecompactUniformSpace (Order.succ ℵ₀) X)
    (hp : ℵ₀ < Order.additivity (uniformity X).RevInclusionPoset) :
    Order.TukeyEquiv (nhds (1 : FreeUniformTopologicalGroup X)).RevInclusionPoset
        (uniformity X).RevInclusionPoset ∧
      Order.TukeyEquiv (nhds (0 : FreeUniformAbelianTopologicalGroup X)).RevInclusionPoset
        (uniformity X).RevInclusionPoset := by
  have hsucc_le : Order.succ ℵ₀ ≤ Order.additivity (uniformity X).RevInclusionPoset :=
    Order.succ_le_of_lt hp
  have hpre : IsTauPrecompactUniformSpace
      (Order.additivity (uniformity X).RevInclusionPoset) X :=
    hnarrow.mono hsucc_le
  have hcof_ne_one : Order.cof (uniformity X).RevInclusionPoset ≠ 1 := by
    intro h
    have hle := Order.additivity_le_cof (uniformity X).RevInclusionPoset
    rw [h] at hle
    exact (Cardinal.one_lt_aleph0.trans hp).not_ge hle
  have hcard_lt : #(ULift.{u} ℕ) < Order.additivity (uniformity X).RevInclusionPoset := by
    simpa using hp
  have hulift_eq : Order.TukeyEquiv (ℕ → (uniformity X).RevInclusionPoset)
      (ULift.{u} ℕ → (uniformity X).RevInclusionPoset) := by
    refine ⟨Order.tukeyGe_iff_exists_isGaloisTukeyConnection.mpr
        ⟨fun g (n : ℕ) ↦ g (ULift.up.{u} n), fun f (k : ULift.{u} ℕ) ↦ f k.down, ?_⟩,
      Order.tukeyGe_iff_exists_isGaloisTukeyConnection.mpr
        ⟨fun f (k : ULift.{u} ℕ) ↦ f k.down, fun g (n : ℕ) ↦ g (ULift.up.{u} n), ?_⟩⟩
    · rw [Order.isGaloisTukeyConnection_iff]
      intro g f h (k : ULift.{u} ℕ)
      exact h k.down
    · rw [Order.isGaloisTukeyConnection_iff]
      intro f g h (n : ℕ)
      exact h (ULift.up.{u} n)
  have hpow : Order.TukeyEquiv (ℕ → (uniformity X).RevInclusionPoset)
      (uniformity X).RevInclusionPoset :=
    hulift_eq.trans (Order.tukeyEquiv_pi_const_of_lt_additivity hcard_lt)
  exact
    ⟨(freeUniformTopologicalGroup_nhds_one_tukeyEquiv_uniformity_pow X
        hcof_ne_one hpre).trans hpow,
      (freeUniformAbelian_nhds_zero_tukeyEquiv_uniformity_pow X).1.trans hpow⟩

private lemma aleph0_lt_additivity_of_countableInterFilter {α : Type u} (F : Filter α)
    [CountableInterFilter F] (hcof : Order.cof F.RevInclusionPoset ≠ 1) :
    ℵ₀ < Order.additivity F.RevInclusionPoset := by
  have : NoTopOrder F.RevInclusionPoset := Order.cof_ne_one_iff.mp hcof
  by_contra! hle
  rcases Order.exists_not_bddAbove_cardinal_eq_additivity F.RevInclusionPoset with
    ⟨A, hA_unb, hA_mk⟩
  have hA_cnt : A.Countable := Cardinal.le_aleph0_iff_set_countable.mp (hA_mk.trans_le hle)
  let S : Set (Set α) := (fun U : F.RevInclusionPoset ↦ U.elem.1) '' A
  have hS_mem : ⋂₀ S ∈ F := (countable_sInter_mem (hA_cnt.image _)).mpr (by
    rintro _ ⟨U, _, rfl⟩
    exact U.elem.2)
  refine hA_unb ⟨Filter.RevInclusionPoset.ofMem (⋂₀ S) hS_mem, fun U hUA ↦ ?_⟩
  rw [Filter.RevInclusionPoset.le_iff, Filter.RevInclusionPoset.elem_val_ofMem]
  exact Set.sInter_subset_of_mem ⟨U, hUA, rfl⟩

private lemma cof_nhds_one_freeUniformTopologicalGroup_eq_one_of_cof_eq_one
    (X : Type u) [UniformSpace X]
    (hcof1 : Order.cof (uniformity X).RevInclusionPoset = 1) :
    Order.cof (nhds (1 : FreeUniformTopologicalGroup X)).RevInclusionPoset = 1 := by
  let F := FreeUniformTopologicalGroup X
  rcases Order.cof_eq_one_iff.mp hcof1 with ⟨U₀, hU₀⟩
  have hU₀_min : ∀ E ∈ uniformity X, U₀.elem.1 ⊆ E := fun E hE ↦
    Filter.RevInclusionPoset.le_iff.mp (hU₀ (Filter.RevInclusionPoset.ofMem E hE))
  let H : Subgroup F :=
    { carrier := {g : F | ∀ V ∈ nhds (1 : F), g ∈ V}
      one_mem' := fun _ hV ↦ mem_of_mem_nhds hV
      mul_mem' := fun {a b} ha hb V hV ↦ by
        rcases exists_open_nhds_one_mul_subset hV with ⟨W, hWo, h1W, hWW⟩
        exact hWW (Set.mul_mem_mul (ha W (hWo.mem_nhds h1W)) (hb W (hWo.mem_nhds h1W)))
      inv_mem' := fun {a} ha V hV ↦
        ha _ (continuous_inv.continuousAt.preimage_mem_nhds (by simpa using hV)) }
  let B : GroupFilterBasis F :=
    { sets := {(H : Set F)}
      nonempty := ⟨(H : Set F), rfl⟩
      inter_sets := by rintro _ _ rfl rfl; exact ⟨(H : Set F), rfl, Set.subset_inter .rfl .rfl⟩
      one' := by rintro _ rfl; exact H.one_mem
      mul' := by
        rintro _ rfl; refine ⟨(H : Set F), rfl, ?_⟩
        rintro _ ⟨a, ha, b, hb, rfl⟩; exact H.mul_mem ha hb
      inv' := by rintro _ rfl; exact ⟨(H : Set F), rfl, fun _ hg ↦ H.inv_mem hg⟩
      conj' := by
        rintro x _ rfl; refine ⟨(H : Set F), rfl, fun g hg V hV ↦ ?_⟩
        have hcont : Continuous (fun y : F ↦ x * y * x⁻¹) :=
          (continuous_const.mul continuous_id).mul continuous_const
        exact hg _ (hcont.continuousAt.preimage_mem_nhds (by simpa using hV)) }
  have hnhds : @nhds F B.topology 1 = B.toFilterBasis.filter := B.nhds_one_eq
  have hof_uc : @UniformContinuous X F ‹UniformSpace X›
      (@IsTopologicalGroup.twoSidedUniformSpace F _ B.topology B.isTopologicalGroup)
      FreeUniformTopologicalGroup.of := by
    refine Filter.tendsto_def.mpr fun s hs ↦ ?_
    rcases (@IsTopologicalGroup.mem_uniformity_twoSided_iff F _ B.topology
      B.isTopologicalGroup s).mp hs with ⟨U, hU, hUs⟩
    rcases B.toFilterBasis.mem_filter_iff.mp (hnhds ▸ hU) with ⟨_, rfl, hHU⟩
    refine Filter.mem_of_superset U₀.elem.2 ?_
    rintro ⟨x, y⟩ hxy
    have hboth : ∀ V ∈ nhds (1 : F),
        (FreeUniformTopologicalGroup.of x)⁻¹ * FreeUniformTopologicalGroup.of y ∈ V ∧
          FreeUniformTopologicalGroup.of y * (FreeUniformTopologicalGroup.of x)⁻¹ ∈ V :=
      fun V hV ↦ hU₀_min _ (FreeUniformTopologicalGroup.uniformContinuous_of
        ((IsTopologicalGroup.mem_uniformity_twoSided_iff (G := F)).mpr ⟨V, hV, .rfl⟩)) hxy
    exact hUs ⟨hHU fun V hV ↦ (hboth V hV).1, hHU fun V hV ↦ (hboth V hV).2⟩
  have hle : FreeUniformTopologicalGroup.instTopologicalSpace ≤ B.topology :=
    FreeUniformTopologicalGroup.topologicalSpace_le B.topology B.isTopologicalGroup hof_uc
  have hH_tB : (H : Set F) ∈ @nhds F B.topology 1 :=
    hnhds ▸ B.toFilterBasis.mem_filter_iff.mpr ⟨(H : Set F), rfl, .rfl⟩
  have hH_nhds : (H : Set F) ∈ nhds (1 : F) := nhds_mono hle hH_tB
  refine Order.cof_eq_one_iff.mpr ⟨Filter.RevInclusionPoset.ofMem (H : Set F) hH_nhds, fun V ↦ ?_⟩
  rw [Filter.RevInclusionPoset.le_iff, Filter.RevInclusionPoset.elem_val_ofMem]
  exact fun g hg ↦ hg V.elem.1 V.elem.2

private lemma tukeyEquiv_of_cof_eq_one {P Q : Type u} [Preorder P] [Preorder Q]
    (hP : Order.cof P = 1) (hQ : Order.cof Q = 1) : Order.TukeyEquiv P Q := by
  rcases Order.cof_eq_one_iff.mp hP with ⟨p₀, hp₀⟩
  rcases Order.cof_eq_one_iff.mp hQ with ⟨q₀, hq₀⟩
  exact
    ⟨@Order.TukeyGe.of_monotone_isCofinal P Q _ _ (fun _ ↦ q₀) (fun _ _ _ ↦ le_rfl)
      fun q ↦ ⟨q₀, ⟨p₀, rfl⟩, hq₀ q⟩,
     @Order.TukeyGe.of_monotone_isCofinal Q P _ _ (fun _ ↦ p₀) (fun _ _ _ ↦ le_rfl)
      fun p ↦ ⟨p₀, ⟨q₀, rfl⟩, hp₀ p⟩⟩

/-- If `(X, 𝒰)` is an `ℵ₁`-precompact uniform space whose uniformity filter is closed under
countable intersections (`[CountableInterFilter (uniformity X)]`), then the reverse-inclusion
identity neighborhood filters of `FreeUniformTopologicalGroup X` and
`FreeUniformAbelianTopologicalGroup X` are both Tukey equivalent to
`(uniformity X).RevInclusionPoset`. -/
theorem omegaNarrow_countableInter_nhds_tukeyEquiv
    (X : Type u) [UniformSpace X] [CountableInterFilter (uniformity X)]
    (hnarrow : IsTauPrecompactUniformSpace (Order.succ ℵ₀) X) :
    Order.TukeyEquiv (nhds (1 : FreeUniformTopologicalGroup X)).RevInclusionPoset
        (uniformity X).RevInclusionPoset ∧
      Order.TukeyEquiv (nhds (0 : FreeUniformAbelianTopologicalGroup X)).RevInclusionPoset
        (uniformity X).RevInclusionPoset := by
  by_cases hcof1 : Order.cof (uniformity X).RevInclusionPoset = 1
  · have hF1 : Order.cof (nhds (1 : FreeUniformTopologicalGroup X)).RevInclusionPoset = 1 :=
      cof_nhds_one_freeUniformTopologicalGroup_eq_one_of_cof_eq_one X hcof1
    have hpow1 : Order.cof (ℕ → (uniformity X).RevInclusionPoset) = 1 := by
      rcases Order.cof_eq_one_iff.mp hcof1 with ⟨U₀, hU₀⟩
      exact Order.cof_eq_one_iff.mpr ⟨fun _ ↦ U₀, fun f n ↦ hU₀ (f n)⟩
    have hA1 : Order.cof (nhds (0 : FreeUniformAbelianTopologicalGroup X)).RevInclusionPoset = 1 :=
      ((freeUniformAbelian_nhds_zero_tukeyEquiv_uniformity_pow X).1.cof_congr).trans hpow1
    exact ⟨tukeyEquiv_of_cof_eq_one hF1 hcof1, tukeyEquiv_of_cof_eq_one hA1 hcof1⟩
  · exact omegaNarrow_uniformPSpace_nhds_tukeyEquiv X hnarrow
      (aleph0_lt_additivity_of_countableInterFilter (uniformity X) hcof1)

end OmegaNarrowUniformPSpace

/-! ### Countable-unbounded non-equivalence with $\omega^\omega \times [\tau]^{<\omega_1}$ -/

section CountubRemark

/-- Every unbounded subset of `(ℕ → Finset X)` contains a countable unbounded subset. -/
theorem claim_countub (X : Type u) {A : Set (ℕ → Finset X)} (hA : ¬ BddAbove A) :
    ∃ B ⊆ A, B.Countable ∧ ¬ BddAbove B := by
  classical
  have hn : ∃ n : ℕ, ¬ BddAbove ((fun f : ℕ → Finset X ↦ f n) '' A) := by
    by_contra! hall
    choose g hg using hall
    exact hA ⟨g, fun f hf n ↦ hg n (Set.mem_image_of_mem _ hf)⟩
  rcases hn with ⟨n, hn⟩
  let U : Set X := ⋃ F ∈ (fun f : ℕ → Finset X ↦ f n) '' A, (F : Set X)
  have hU_inf : U.Infinite := fun hU_fin ↦ hn ⟨hU_fin.toFinset, fun F hFS x hx ↦
    hU_fin.mem_toFinset.mpr (Set.mem_biUnion hFS hx)⟩
  let e : ℕ ↪ U := hU_inf.natEmbedding
  have hpick : ∀ k : ℕ, ∃ a ∈ A, (e k).1 ∈ a n := fun k ↦ by
    rcases Set.mem_iUnion₂.mp (e k).2 with ⟨F, ⟨a, haA, rfl⟩, hmem⟩
    exact ⟨a, haA, hmem⟩
  choose a haA hamem using hpick
  refine ⟨Set.range a, Set.range_subset_iff.mpr haA, Set.countable_range a, ?_⟩
  rintro ⟨G, hG⟩
  have hsub : Set.range (fun k : ℕ ↦ (e k).1) ⊆ (G n : Set X) := by
    rintro _ ⟨k, rfl⟩
    exact hG (Set.mem_range_self k) n (hamem k)
  exact Set.infinite_range_of_injective (fun k₁ k₂ h ↦ e.injective (Subtype.ext h))
    ((G n).finite_toSet.subset hsub)

private lemma not_tukeyGe_fun_nat_finset_of_uncountable (X : Type u) [Uncountable X] :
    ¬ Order.TukeyGe (ℕ → ℕ) (Finset X) := by
  classical
  intro hge
  rcases Order.exists_finite_setOf_le_of_tukeyGe_finset hge with ⟨p, hp⟩
  have hstep : ∀ S : Set X, ¬ S.Countable →
      ∀ k : ℕ, ∃ m : ℕ, ¬ (S ∩ {x : X | p x k = m}).Countable := fun S hS k ↦ by
    by_contra! hall
    have hcov : S ⊆ ⋃ m : ℕ, S ∩ {x : X | p x k = m} := fun x hx ↦
      Set.mem_iUnion.mpr ⟨p x k, ⟨hx, rfl⟩⟩
    exact hS ((Set.countable_iUnion hall).mono hcov)
  have huniv_unc : ¬ (Set.univ : Set X).Countable :=
    fun hc ↦ not_countable (Set.countable_univ_iff.mp hc)
  let pair : ℕ → {S : Set X // ¬ S.Countable} × ℕ :=
    Nat.rec (⟨Set.univ, huniv_unc⟩, 0) fun k prev ↦
      let m := (hstep prev.1.1 prev.1.2 k).choose
      (⟨prev.1.1 ∩ {x : X | p x k = m}, (hstep prev.1.1 prev.1.2 k).choose_spec⟩, m)
  let S : ℕ → Set X := fun k ↦ (pair k).1.1
  let nVal : ℕ → ℕ := fun k ↦ (pair (k + 1)).2
  have hS_unc : ∀ k, ¬ (S k).Countable := fun k ↦ (pair k).1.2
  have hS_antitone : ∀ k₁ k₂, k₁ ≤ k₂ → S k₂ ⊆ S k₁ := fun k₁ k₂ hle ↦ by
    induction hle with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact Set.inter_subset_left.trans ih
  let pickStep : ∀ (k : ℕ) (ih : ∀ j : ℕ, j < k → X),
      {x : X // x ∈ S (k + 1) ∧ ∀ j : ℕ, ∀ hj : j < k, x ≠ ih j hj} := fun k ih ↦ by
    have hne : (S (k + 1) \ Set.range (fun j : Fin k ↦ ih j.1 j.2)).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
      exact hS_unc (k + 1) ((Set.countable_range _).mono h)
    exact ⟨hne.choose, hne.choose_spec.1, fun j hj heq ↦
      hne.choose_spec.2 ⟨⟨j, hj⟩, heq.symm⟩⟩
  let a : ℕ → X := Nat.lt_wfRel.wf.fix fun k ih ↦ (pickStep k ih).1
  have ha_spec : ∀ k : ℕ, a k ∈ S (k + 1) ∧ ∀ j < k, a k ≠ a j := fun k ↦ by
    have hfix : a k = (pickStep k (fun j _ ↦ a j)).1 :=
      WellFounded.fix_eq Nat.lt_wfRel.wf (fun k ih ↦ (pickStep k ih).1) k
    have hprop := (pickStep k (fun j _ ↦ a j)).2
    rwa [← hfix] at hprop
  have ha_inj : Function.Injective a := fun k₁ k₂ h ↦ by
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact False.elim ((ha_spec k₂).2 k₁ hlt h.symm)
    · rfl
    · exact False.elim ((ha_spec k₁).2 k₂ hgt h)
  let g : ℕ → ℕ := fun j ↦ max (nVal j) ((Finset.range (j + 1)).sup fun k ↦ p (a k) j)
  have hsub : Set.range a ⊆ {x : X | p x ≤ g} := by
    rintro _ ⟨k, rfl⟩ j
    by_cases hkj : k ≤ j
    · exact (Finset.le_sup (f := fun m ↦ p (a m) j)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hkj))).trans (le_max_right _ _)
    · have hj1 : j + 1 ≤ k + 1 := Nat.succ_le_succ (Nat.le_of_lt (Nat.lt_of_not_ge hkj))
      have haS : a k ∈ S (j + 1) := hS_antitone (j + 1) (k + 1) hj1 (ha_spec k).1
      rw [show p (a k) j = nVal j from haS.2]
      exact le_max_left _ _
  exact Set.infinite_range_of_injective ha_inj ((hp g).subset hsub)

/-- For every uncountable cardinal `τ > ℵ₀`, `(ℕ → Finset τ.ord.ToType)` does not Tukey-reduce to
`(ℕ → ℕ) × Order.CountableSubsetPoset τ.ord.ToType`. -/
theorem fun_nat_finset_not_tukeyLe_prod_countableSubsetPoset
    (τ : Cardinal.{u}) (hτ : ℵ₀ < τ) :
    ¬ Order.TukeyGe ((ℕ → ℕ) × Order.CountableSubsetPoset τ.ord.ToType)
      (ℕ → Finset τ.ord.ToType) := by
  have : Uncountable τ.ord.ToType := by
    rw [← Cardinal.aleph0_lt_mk_iff, Cardinal.mk_ord_toType]; exact hτ
  intro hge
  rcases Order.tukeyGe_iff_exists_isTukeyMap.mp hge with ⟨φ, hφ⟩
  have h1_not : ¬ Order.IsTukeyMap (Prod.fst ∘ φ) := fun h1 ↦
    not_tukeyGe_fun_nat_finset_of_uncountable τ.ord.ToType <|
      (Order.tukeyGe_iff_exists_isTukeyMap.mpr ⟨Prod.fst ∘ φ, h1⟩).trans
        (Order.tukeyGe_iff_exists_forall_exists_le.mpr
          ⟨fun f ↦ f 0, fun F ↦ ⟨fun _ ↦ F, fun _ hf ↦ hf 0⟩⟩)
  simp only [Order.isTukeyMap_iff, not_forall] at h1_not
  rcases h1_not with ⟨B, hB_bdd, hA_unb⟩
  rcases claim_countub τ.ord.ToType hA_unb with ⟨A', hA'_sub, hA'_cnt, hA'_unb⟩
  rcases hB_bdd.mono (Set.image_subset_iff.mpr hA'_sub) with ⟨u₁, hu₁⟩
  rcases Order.IsCountablyDirected.bddAbove (hA'_cnt.image (Prod.snd ∘ φ)) with ⟨u₂, hu₂⟩
  have hφ_bdd : BddAbove (φ '' A') := ⟨(u₁, u₂), by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨hu₁ (Set.mem_image_of_mem _ hx), hu₂ (Set.mem_image_of_mem _ hx)⟩⟩
  rcases hφ (φ '' A') hφ_bdd with ⟨w, hw⟩
  exact hA'_unb ⟨w, fun x hx ↦ hw (Set.mem_image_of_mem φ hx)⟩

/-- For every infinite compact Hausdorff space `X` of uncountable topological weight `τ > ℵ₀`, the
reverse-inclusion neighborhood filter at `1` in `MarkovFreeTopologicalGroup X` is not Tukey
equivalent to `(ℕ → ℕ) × Order.CountableSubsetPoset τ.ord.ToType`. -/
theorem markovFreeTopologicalGroup_nhds_one_not_tukeyEquiv_prod_countableSubsetPoset
    (X : Type u) [TopologicalSpace X] [CompactSpace X] [T2Space X] [Infinite X]
    (hτ : ℵ₀ < TopologicalSpace.topologicalWeight X) :
    ¬ Order.TukeyEquiv
      (nhds (1 : MarkovFreeTopologicalGroup X)).RevInclusionPoset
      ((ℕ → ℕ) ×
        Order.CountableSubsetPoset (TopologicalSpace.topologicalWeight X).ord.ToType) := by
  intro heq
  have hcomp := markovFreeTopologicalGroup_nhds_one_tukeyEquiv_of_compact_t2 X
  exact fun_nat_finset_not_tukeyLe_prod_countableSubsetPoset
    (TopologicalSpace.topologicalWeight X) hτ
    (heq.2.trans hcomp.1)

/-- For every uncountable cardinal `τ > ℵ₀`, `(ℕ → ℕ) × Order.CountableSubsetPoset τ.ord.ToType`
Tukey-reduces to `(ℕ → Finset τ.ord.ToType)`. -/
theorem prod_countableSubsetPoset_tukeyLe_fun_nat_finset
    (τ : Cardinal.{u}) (hτ : ℵ₀ < τ) :
    Order.TukeyGe (ℕ → Finset τ.ord.ToType)
      ((ℕ → ℕ) × Order.CountableSubsetPoset τ.ord.ToType) := by
  have hle_fin : Order.TukeyGe (Finset τ.ord.ToType) (Finset ℕ) := by
    have hle : Cardinal.lift.{u} #(ℕ : Type) ≤ Cardinal.lift.{0} #τ.ord.ToType := by
      simp only [Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.mk_ord_toType]
      exact (Cardinal.lift_le.mpr hτ.le).trans' (by simp)
    rw [Cardinal.lift_mk_le'] at hle
    rcases hle with ⟨e⟩
    exact Order.tukeyGe_finset_of_embedding e
  have h_fun_nat : Order.TukeyGe (ℕ → Finset τ.ord.ToType) (ℕ → ℕ) :=
    Order.TukeyGe.pi fun _ ↦ hle_fin.trans Order.tukeyEquiv_finset_nat_nat.1
  have h_csp : Order.TukeyGe (ℕ → Finset τ.ord.ToType)
      (Order.CountableSubsetPoset τ.ord.ToType) := by
    let φ : (ℕ → Finset τ.ord.ToType) → Order.CountableSubsetPoset τ.ord.ToType := fun f ↦
      Order.CountableSubsetPoset.ofCountable (⋃ n : ℕ, (f n : Set τ.ord.ToType))
        (Set.countable_iUnion fun n ↦ (f n).countable_toSet)
    refine Order.TukeyGe.of_monotone_isCofinal (φ := φ) (fun f g hfg x hx ↦ ?_) (fun C ↦ ?_)
    · rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
      exact Set.mem_iUnion_of_mem n (hfg n hn)
    · rcases (C : Set τ.ord.ToType).eq_empty_or_nonempty with hC_emp | hC_ne
      · refine ⟨φ (fun _ ↦ ∅), Set.mem_range_self _, fun x hx ↦ ?_⟩
        change x ∈ (C : Set τ.ord.ToType) at hx
        rw [hC_emp] at hx
        exact hx.elim
      · rcases C.2.exists_eq_range hC_ne with ⟨g, hg⟩
        refine ⟨φ (fun n ↦ {g n}), Set.mem_range_self _, fun x hx ↦ ?_⟩
        have hsub : (C : Set τ.ord.ToType) ⊆ Set.range g := hg.le
        rcases hsub hx with ⟨n, rfl⟩
        simp only [φ, Order.CountableSubsetPoset.mem_ofCountable, Set.mem_iUnion,
          Finset.mem_coe, Finset.mem_singleton]
        exact ⟨n, rfl⟩
  exact Order.tukeyGe_prod_of_tukeyGe h_fun_nat h_csp

end CountubRemark

/-! ### Universal subset-poset embedding and intended-domain witnesses -/

section LemmaTtopAndWitnesses

/-- For every preordered set `P` and infinite cardinals `τ` and `κ` satisfying
`τ ≤ Order.additivity P` and `Order.cof P ≤ κ`, `P` Tukey-reduces to
`Order.BoundedCardSubsetPoset κ τ`. -/
theorem tukeyGe_boundedCardSubsetPoset_of_directed
    (P : Type u) [Preorder P]
    {τ κ : Cardinal.{u}} (hτ : ℵ₀ ≤ τ)
    (hadd : τ ≤ Order.additivity P) (hcof : Order.cof P ≤ κ) :
    Order.TukeyGe (Order.BoundedCardSubsetPoset κ τ) P :=
  Order.tukeyGe_boundedCardSubsetPoset_of_additivity_le_cof hτ hadd hcof

private lemma hasBasis_uniformity_cantorCube (I : Type u) :
    (uniformity (I → Bool)).HasBasis (fun _ : Finset I ↦ True)
      (fun s : Finset I ↦ {p : (I → Bool) × (I → Bool) | ∀ i ∈ s, p.1 i = p.2 i}) := by
  have heq : uniformity (I → Bool) =
      ⨅ i : I, 𝓟 {p : (I → Bool) × (I → Bool) | p.1 i = p.2 i} := by
    rw [Pi.uniformity, discreteUniformity_iff_eq_principal_setRelId.mp
      (inferInstance : DiscreteUniformity Bool)]
    refine iInf_congr fun i ↦ ?_
    rw [Filter.comap_principal]
    rfl
  rw [heq]
  have hB := Filter.hasBasis_iInf_principal_finite
    (fun i : I ↦ {p : (I → Bool) × (I → Bool) | p.1 i = p.2 i})
  refine Filter.HasBasis.mk fun W ↦ ?_
  rw [hB.mem_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨t, ht_fin, htW⟩
    refine ⟨ht_fin.toFinset, trivial, fun p hp ↦ htW ?_⟩
    exact Set.mem_iInter₂.mpr fun i hi ↦ hp i (ht_fin.mem_toFinset.mpr hi)
  · rintro ⟨s, _, hsW⟩
    refine ⟨(s : Set I), s.finite_toSet, fun p hp ↦ hsW ?_⟩
    exact fun i hi ↦ Set.mem_iInter₂.mp hp i hi

private lemma uniformCharacter_cantorCube (I : Type u) [Infinite I] :
    QuasiUniformity.uniformCharacter (uniformity (I → Bool)).sets = #I := by
  classical
  let X := I → Bool
  let cyl : Finset I → Set (X × X) := fun s ↦ {p : X × X | ∀ i ∈ s, p.1 i = p.2 i}
  have hBasis := hasBasis_uniformity_cantorCube I
  apply le_antisymm
  · have hBase : QuasiUniformity.IsQuasiUniformityBase (uniformity X).sets (Set.range cyl) := by
      refine ⟨?_, fun W hW ↦ ?_⟩
      · rintro _ ⟨s, rfl⟩
        exact hBasis.mem_of_mem trivial
      · rcases hBasis.mem_iff.mp hW with ⟨s, _, hsW⟩
        exact ⟨cyl s, Set.mem_range_self s, hsW⟩
    calc QuasiUniformity.uniformCharacter (uniformity X).sets
        ≤ #(Set.range cyl) :=
          QuasiUniformity.uniformCharacter_le_card_of_isQuasiUniformityBase hBase
      _ ≤ #(Finset I) := Cardinal.mk_range_le
      _ = #I := Cardinal.mk_finset_of_infinite I
  · rcases QuasiUniformity.exists_isQuasiUniformityBase_card_eq_uniformCharacter
      (uniformity X).sets with ⟨ℬ, hℬ, hℬ_card⟩
    have hex_s : ∀ B : ℬ, ∃ s : Finset I, cyl s ⊆ B.1 := fun B ↦ by
      rcases hBasis.mem_iff.mp (hℬ.subset B.2) with ⟨s, _, hsB⟩
      exact ⟨s, hsB⟩
    choose s_of hs_of using hex_s
    have hex_B : ∀ i : I, ∃ B : ℬ, B.1 ⊆ cyl {i} := fun i ↦ by
      rcases hℬ.exists_subset (hBasis.mem_of_mem (i := {i}) trivial) with ⟨B, hB, hBi⟩
      exact ⟨⟨B, hB⟩, hBi⟩
    choose B_of hB_of using hex_B
    have hmem_s : ∀ i : I, i ∈ s_of (B_of i) := fun i ↦ by
      by_contra hni
      let g : X := Function.update (fun _ ↦ false) i true
      have hg_mem : ((fun _ ↦ false), g) ∈ cyl (s_of (B_of i)) := fun j hj ↦ by
        have hji : j ≠ i := fun h ↦ hni (h ▸ hj)
        simp [g, hji]
      have hfalse_eq_true : false = g i :=
        hB_of i (hs_of (B_of i) hg_mem) i (Finset.mem_singleton_self i)
      simp [g] at hfalse_eq_true
    have hinj : Function.Injective
        (fun i : I ↦ (⟨B_of i, ⟨i, hmem_s i⟩⟩ : Σ B : ℬ, s_of B)) := fun i₁ i₂ h ↦ by
      have hval := congrArg (fun z : Σ B : ℬ, s_of B ↦ (z.2 : I)) h
      exact hval
    have hI_le : #I ≤ #(Σ B : ℬ, s_of B) := Cardinal.mk_le_of_injective hinj
    have hℬ_inf : Infinite ℬ := by
      by_contra hfin
      rw [not_infinite_iff_finite] at hfin
      have : Finite ℬ := hfin
      have : Finite (Σ B : ℬ, s_of B) := Finite.instSigma
      have : Finite I := Finite.of_injective _ hinj
      exact _root_.not_finite I
    calc #I ≤ #(Σ B : ℬ, s_of B) := hI_le
      _ = Cardinal.sum fun B : ℬ ↦ #(s_of B) := Cardinal.mk_sigma _
      _ ≤ Cardinal.sum fun _ : ℬ ↦ (ℵ₀ : Cardinal.{u}) :=
          Cardinal.sum_le_sum _ _ fun B ↦
            (Cardinal.lt_aleph0_iff_set_finite.mpr (s_of B).finite_toSet).le
      _ = #ℬ * ℵ₀ := Cardinal.sum_const' _ _
      _ = #ℬ := (Cardinal.mul_eq_max (Cardinal.infinite_iff.mp hℬ_inf) le_rfl).trans
        (max_eq_left (Cardinal.infinite_iff.mp hℬ_inf))
      _ = QuasiUniformity.uniformCharacter (uniformity X).sets := hℬ_card

/-- Uncountable Cantor-cube witness `X := κ.ord.ToType → Bool` at
`κ := Order.succ (Cardinal.lift Order.dominatingNumber)` simultaneously satisfying compactness,
Hausdorff separation, infiniteness, non-metrizability, precompactness, non-discrete uniformity,
`additivity(𝒰)`-precompactness, `lift(𝔡) ≤ w(𝒰)`, and uncountable cofinality of `w(𝒰)`. -/
theorem exists_uncountable_cantorCube_witness :
    let κ := Order.succ (Cardinal.lift.{u} Order.dominatingNumber)
    let X := κ.ord.ToType → Bool
    CompactSpace X ∧ T2Space X ∧ Infinite X ∧ ¬ TopologicalSpace.MetrizableSpace X ∧
      IsPrecompactUniformSpace X ∧ Order.cof (uniformity X).RevInclusionPoset ≠ 1 ∧
      IsTauPrecompactUniformSpace (Order.additivity (uniformity X).RevInclusionPoset) X ∧
      Cardinal.lift.{u} Order.dominatingNumber ≤
        QuasiUniformity.uniformCharacter (uniformity X).sets ∧
      ℵ₀ < (QuasiUniformity.uniformCharacter (uniformity X).sets).ord.cof := by
  classical
  intro κ X
  let I := κ.ord.ToType
  have hdom_gt : (ℵ₀ : Cardinal.{u}) < Cardinal.lift.{u} Order.dominatingNumber :=
    Cardinal.aleph0_lt_lift.mpr
      (Order.aleph0_lt_boundingNumber.trans_le Order.boundingNumber_le_dominatingNumber)
  have hκ_gt : ℵ₀ < κ := hdom_gt.trans (Order.lt_succ _)
  have hinf_I : Infinite I := by
    rw [Cardinal.infinite_iff, Cardinal.mk_ord_toType]
    exact hκ_gt.le
  have hinf_X : Infinite X := Infinite.of_injective
    (fun i : I ↦ Function.update (fun _ : I ↦ false) i true) fun i₁ i₂ h ↦ by
      by_contra hne
      have hval := congrFun h i₁
      simp [hne] at hval
  have hchar : QuasiUniformity.uniformCharacter (uniformity X).sets = κ :=
    (uniformCharacter_cantorCube I).trans (Cardinal.mk_ord_toType κ)
  have hnot_metr : ¬ TopologicalSpace.MetrizableSpace X := by
    intro hmetr
    have : FirstCountableTopology X := inferInstance
    rcases Filter.isCountablyGenerated_iff_exists_antitone_basis.mp
      (inferInstance : (nhds (fun _ : I ↦ false)).IsCountablyGenerated) with ⟨B, hB⟩
    have hBasis := hasBasis_uniformity_cantorCube I
    have hex_s : ∀ n : ℕ, ∃ s : Finset I,
        {g : X | ∀ i ∈ s, g i = false} ⊆ B n := fun n ↦ by
      rcases UniformSpace.mem_nhds_iff.mp (hB.toHasBasis.mem_of_mem (i := n) trivial) with
        ⟨W, hW, hWB⟩
      rcases hBasis.mem_iff.mp hW with ⟨s, _, hsW⟩
      exact ⟨s, fun g hg ↦ hWB (hsW fun i hi ↦ hg i hi)⟩
    choose s_of hs_of using hex_s
    let S : Set I := ⋃ n : ℕ, (s_of n : Set I)
    have hS_cnt : S.Countable := Set.countable_iUnion fun n ↦ (s_of n).countable_toSet
    have hS_lt : #S < #I := by
      rw [Cardinal.mk_ord_toType]
      exact (Cardinal.le_aleph0_iff_set_countable.mpr hS_cnt).trans_lt hκ_gt
    have hne_univ : S ≠ Set.univ := fun heq ↦ hS_lt.ne (by rw [heq, Cardinal.mk_univ])
    rcases Set.nonempty_compl.mpr hne_univ with ⟨i₀, hi₀⟩
    have hnhds_i₀ : {g : X | g i₀ = false} ∈ nhds (fun _ : I ↦ false) :=
      UniformSpace.mem_nhds_iff.mpr
        ⟨{p : X × X | ∀ i ∈ ({i₀} : Finset I), p.1 i = p.2 i},
          hBasis.mem_of_mem trivial, fun g hg ↦ hg i₀ (Finset.mem_singleton_self i₀)⟩
    rcases hB.toHasBasis.mem_iff.mp hnhds_i₀ with ⟨n, _, hn_sub⟩
    let g₀ : X := Function.update (fun _ : I ↦ false) i₀ true
    have hg₀_mem : g₀ ∈ B n := hs_of n fun i hi ↦ by
      have hii₀ : i ≠ i₀ := fun h ↦ hi₀ (Set.mem_iUnion.mpr ⟨n, h ▸ hi⟩)
      simp [g₀, hii₀]
    have hfalse : g₀ i₀ = false := hn_sub hg₀_mem
    simp [g₀] at hfalse
  have hpre : IsPrecompactUniformSpace X := IsPrecompactUniformSpace.of_compactSpace X
  have hcof_ne_one : Order.cof (uniformity X).RevInclusionPoset ≠ 1 := by
    have hU_fin := uniformity_tukeyEquiv_finset_of_precompact X hpre
    rw [hU_fin.cof_congr, hchar, Order.cof_finset_of_infinite, Cardinal.mk_ord_toType]
    exact (Cardinal.one_lt_aleph0.trans hκ_gt).ne'
  have : NoTopOrder (uniformity X).RevInclusionPoset := Order.cof_ne_one_iff.mp hcof_ne_one
  have hpre_add : IsTauPrecompactUniformSpace
      (Order.additivity (uniformity X).RevInclusionPoset) X :=
    (isPrecompactUniformSpace_iff_isTauPrecompact_aleph0 X).mp hpre |>.mono
      (Order.aleph0_le_additivity_of_noTopOrder (uniformity X).RevInclusionPoset)
  have hκ_reg : κ.IsRegular := Cardinal.isRegular_succ hdom_gt.le
  refine ⟨inferInstance, inferInstance, hinf_X, hnot_metr, hpre, hcof_ne_one, hpre_add, ?_, ?_⟩
  · rw [hchar]
    exact Order.le_succ _
  · rw [hchar, hκ_reg.cof_ord]
    exact hκ_gt

/-- Non-discrete `ℵ₁`-precompact uniform `P`-space witness constructed on
`(ℵ₁ : Cardinal.{u}).ord.ToType →₀ ZMod 2` with the countable-coordinate uniformity, jointly
satisfying Hausdorff separation, non-discreteness, countable-intersection closure of the
uniformity, `ℵ₁`-precompactness, and `ℵ₀ < Order.additivity (uniformity X).RevInclusionPoset`. -/
theorem exists_nondiscrete_omegaNarrow_uniformPSpace_witness :
    ∃ (X : Type u) (_ : UniformSpace X),
      T2Space X ∧ ¬ DiscreteUniformity X ∧ CountableInterFilter (uniformity X) ∧
        IsTauPrecompactUniformSpace (Order.succ ℵ₀) X ∧
        ℵ₀ < Order.additivity (uniformity X).RevInclusionPoset := by
  classical
  let I := (ℵ₁ : Cardinal.{u}).ord.ToType
  let Y := I →₀ ZMod 2
  let ent : Order.CountableSubsetPoset I → Set (Y × Y) :=
    fun S ↦ {p : Y × Y | ∀ i ∈ (S : Set I), p.1 i = p.2 i}
  have hdir : Directed (· ⊇ ·) ent := fun S₁ S₂ ↦
    ⟨S₁ ⊔ S₂,
      fun _ hp i hi ↦ hp i (Order.CountableSubsetPoset.mem_sup.mpr (Or.inl hi)),
      fun _ hp i hi ↦ hp i (Order.CountableSubsetPoset.mem_sup.mpr (Or.inr hi))⟩
  let U : Filter (Y × Y) := ⨅ S : Order.CountableSubsetPoset I, 𝓟 (ent S)
  have hBasis : U.HasBasis (fun _ ↦ True) ent := Filter.hasBasis_iInf_principal hdir
  let uY : UniformSpace Y := UniformSpace.ofCore (UniformSpace.Core.mk' U
    (fun r hr x ↦ by rcases hBasis.mem_iff.mp hr with ⟨S, _, hSr⟩; exact hSr fun _ _ ↦ rfl)
    (fun r hr ↦ by
      rcases hBasis.mem_iff.mp hr with ⟨S, _, hSr⟩
      exact hBasis.mem_iff.mpr ⟨S, trivial, fun p hp ↦ hSr fun i hi ↦ (hp i hi).symm⟩)
    (fun r hr ↦ by
      rcases hBasis.mem_iff.mp hr with ⟨S, _, hSr⟩
      refine ⟨ent S, hBasis.mem_of_mem trivial, ?_⟩
      rintro ⟨x, z⟩ ⟨y, hxy, hyz⟩
      exact hSr fun i hi ↦ (hxy i hi).trans (hyz i hi)))
  let _ : UniformSpace Y := uY
  have ht0 : T0Space Y := t0Space_iff_uniformity.mpr fun f g hfg ↦ by
    ext i
    exact hfg (ent (Order.CountableSubsetPoset.ofCountable {i} (Set.countable_singleton i)))
      (hBasis.mem_of_mem trivial) i rfl
  have ht2 : T2Space Y := inferInstance
  have hnot_disc : ¬ DiscreteUniformity Y := by
    intro hdisc
    rcases hBasis.mem_iff.mp (discreteUniformity_iff_setRelId_mem_uniformity.mp hdisc) with
      ⟨S, _, hSid⟩
    have hS_lt : #(S : Set I) < #I := by
      rw [Cardinal.mk_ord_toType]
      exact (Cardinal.le_aleph0_iff_set_countable.mpr S.2).trans_lt Cardinal.aleph0_lt_aleph_one
    have hne_univ : (S : Set I) ≠ Set.univ := fun heq ↦
      hS_lt.ne (by rw [heq, Cardinal.mk_univ])
    rcases Set.nonempty_compl.mpr hne_univ with ⟨i₀, hi₀⟩
    have h0_eq : (0 : Y) = Finsupp.single i₀ (1 : ZMod 2) :=
      SetRel.mem_id.mp (hSid fun i hi ↦ by
        have hii₀ : i ≠ i₀ := fun h ↦ hi₀ (h ▸ hi)
        dsimp only
        rw [Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_eq_of_ne hii₀])
    have hval := congrArg (fun f : Y ↦ f i₀) h0_eq
    rw [Finsupp.coe_zero, Pi.zero_apply, Finsupp.single_eq_same] at hval
    exact zero_ne_one hval
  have hci : CountableInterFilter (uniformity Y) :=
    CountableInterFilter.mk fun 𝒜 h𝒜_cnt h𝒜_mem ↦ by
      have hex_S : ∀ r : 𝒜, ∃ S : Order.CountableSubsetPoset I, ent S ⊆ r.1 := fun r ↦ by
        rcases hBasis.mem_iff.mp (h𝒜_mem r.1 r.2) with ⟨S, _, hSr⟩
        exact ⟨S, hSr⟩
      choose S_of hS_of using hex_S
      have : Countable 𝒜 := h𝒜_cnt.to_subtype
      let T : Set I := ⋃ r : 𝒜, (S_of r : Set I)
      have hT_cnt : T.Countable := Set.countable_iUnion fun r ↦ (S_of r).2
      refine hBasis.mem_iff.mpr ⟨Order.CountableSubsetPoset.ofCountable T hT_cnt, trivial, ?_⟩
      exact fun p hp r hr ↦ hS_of ⟨r, hr⟩ fun i hi ↦ hp i (Set.mem_iUnion.mpr ⟨⟨r, hr⟩, hi⟩)
  have hnarrow : IsTauPrecompactUniformSpace (Order.succ ℵ₀) Y :=
    isTauPrecompactUniformSpace_iff.mpr fun r hr ↦ by
      rcases hBasis.mem_iff.mp hr with ⟨S, _, hSr⟩
      let A : Set Y := {f : Y | (f.support : Set I) ⊆ (S : Set I)}
      have : Countable (S : Set I) := S.2.to_subtype
      have hz2 : ∀ z₁ z₂ : ZMod 2, (z₁ ≠ 0 ↔ z₂ ≠ 0) → z₁ = z₂ := by decide
      have hinj_supp : Function.Injective
          (fun a : A ↦ a.1.support.subtype (· ∈ (S : Set I))) := fun a₁ a₂ h ↦ by
        apply Subtype.ext; ext i
        apply hz2; rw [← Finsupp.mem_support_iff, ← Finsupp.mem_support_iff]
        refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
        · have hm := congrArg (fun s : Finset (S : Set I) ↦ (⟨i, a₁.2 h1⟩ : (S : Set I)) ∈ s) h
          exact Finset.mem_subtype.mp (hm.mp (Finset.mem_subtype.mpr h1))
        · have hm := congrArg (fun s : Finset (S : Set I) ↦ (⟨i, a₂.2 h2⟩ : (S : Set I)) ∈ s) h
          exact Finset.mem_subtype.mp (hm.mpr (Finset.mem_subtype.mpr h2))
      have : Countable A := hinj_supp.countable
      have hA_lt : #A < Order.succ ℵ₀ :=
        Order.lt_succ_iff.mpr (Cardinal.le_aleph0_iff_set_countable.mpr (Set.to_countable A))
      refine ⟨A, hA_lt, Set.eq_univ_of_forall fun g ↦ ?_⟩
      let a : Y := g.filter (· ∈ (S : Set I))
      have haA : a ∈ A := fun i hi ↦ by
        have hmem : i ∈ a.support := Finset.mem_coe.mp hi
        rw [Finsupp.mem_support_iff, Finsupp.filter_apply] at hmem
        by_contra hni; simp [hni] at hmem
      refine Set.mem_iUnion₂.mpr ⟨a, haA, hSr fun i hi ↦ ?_⟩
      dsimp only [a]
      rw [Finsupp.filter_apply]
      exact ite_eq_left_iff.mpr fun hni ↦ absurd hi hni
  have hcof_ne_one : Order.cof (uniformity Y).RevInclusionPoset ≠ 1 :=
    (cof_uniformity_ne_one_iff_not_discreteUniformity Y).mpr hnot_disc
  have hadd : ℵ₀ < Order.additivity (uniformity Y).RevInclusionPoset :=
    @aleph0_lt_additivity_of_countableInterFilter _ (uniformity Y) hci hcof_ne_one
  exact ⟨Y, uY, ht2, hnot_disc, hci, hnarrow, hadd⟩

end LemmaTtopAndWitnesses

end Papers.arxiv_2605_25445
