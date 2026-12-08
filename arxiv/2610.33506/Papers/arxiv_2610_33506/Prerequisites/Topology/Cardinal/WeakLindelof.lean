module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mandeep Kumar, Brij Kishore Tyagi, "On some
   bounds for cardinal invariants of the space of quasicontinuous functions with the topology of
   pointwise convergence", arXiv:2610.33506, https://arxiv.org/abs/2610.33506. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Cardinal.SeparatedSeq
public import PaperLib.Topology.Compactness.LindelofSigma
public import PaperLib.Topology.Order.SorgenfreyLine

/-!
# Weak Lindelöf Degree, Density Tightness, Cardinal Bridges, and Sorgenfrey Covers

This module develops the *weak Lindelöf degree* $wl(X)$ (`TopologicalSpace.weakLindelofDegree`) and
weakly Lindelöf spaces (`TopologicalSpace.IsWeaklyLindelof`), the *$\kappa$-closure* operator
$[A]_\kappa$ (`TopologicalSpace.kappaClosure`), *$\kappa$-dense* subsets
(`TopologicalSpace.IsKappaDense`), local and global *density tightness* $dt(x, X)$ and $dt(X)$
(`TopologicalSpace.pointDensityTightness`, `TopologicalSpace.densityTightness`), cardinal-invariant
product, weight, subspace, surjection, and universe-polymorphic embedding and homeomorphism transfer
bridges, the Lindelöf property of the Sorgenfrey line contrasted with the non-Lindelöf Sorgenfrey
plane, and exact cardinal evaluations on $\mathbb{R}$.

Note that in ZFC the true general relation between weak Lindelöf degree and cellularity is Hodel's
inequality $wl(X) \le c(X)$ (`TopologicalSpace.weakLindelofDegree_le_cellularity`), whereas the
converse $c(X) \le wl(X)$ fails even for compact Hausdorff spaces as witnessed on the Alexandroff
one-point compactification of discrete $\mathbb{R}$
(`TopologicalSpace.not_cellularity_le_weakLindelofDegree_onePoint_discrete_real`).

## Main declarations

- `TopologicalSpace.weakLindelofDegree`, `TopologicalSpace.IsWeaklyLindelof`,
  `TopologicalSpace.weakLindelofDegree_le_lindelofDegree`,
  `TopologicalSpace.weakLindelofDegree_le_cellularity`,
  `TopologicalSpace.weakLindelofDegree_le_of_continuous_surjective`,
  `Homeomorph.weakLindelofDegree_eq`, `Homeomorph.weakLindelofDegree_lift_eq`: weak Lindelöf degree
  $wl(X)$, weakly Lindelöf spaces, bounds by $l(X)$ and $c(X)$, and continuous-surjection and
  homeomorphism invariance.
- `TopologicalSpace.kappaClosure`, `TopologicalSpace.IsKappaDense`,
  `TopologicalSpace.pointDensityTightness`, `TopologicalSpace.densityTightness`,
  `TopologicalSpace.densityTightness_eq_iSup_pointDensityTightness`,
  `TopologicalSpace.densityTightness_le_topologicalTightness`,
  `TopologicalSpace.densityTightness_le_aleph0_of_firstCountableTopology`,
  `Homeomorph.densityTightness_eq`, `Homeomorph.densityTightness_lift_eq`: $\kappa$-closure,
  $\kappa$-density, local and global density tightness $dt$, supremum formula, tightness bound, and
  homeomorphism invariance.
- `TopologicalSpace.spaceCharacter_le_aleph0_iff_firstCountableTopology`,
  `TopologicalSpace.lindelofDegree_prod_compact_le`, `LindelofSpace.prod_of_compactSpace`,
  `TopologicalSpace.topologicalWeight_pi_le_max_aleph0`,
  `TopologicalSpace.lindelofDegree_isClosed_le`,
  `TopologicalSpace.lindelofDegree_le_of_continuous_surjective`: first-countability character
  equivalence, compact-factor product Lindelöf degree, product topological weight, and
  closed-subspace and continuous-surjection Lindelöf degree bounds.
- `Topology.IsEmbedding.topologicalSpread_lift_le`,
  `Topology.IsEmbedding.hereditaryDensity_lift_le`,
  `Topology.IsEmbedding.hereditaryLindelofDegree_lift_le`,
  `Homeomorph.lindelofDegree_lift_eq`, `Homeomorph.spaceCharacter_lift_eq`,
  `Homeomorph.spacePseudocharacter_lift_eq`, `Homeomorph.topologicalTightness_lift_eq`,
  `Homeomorph.cellularity_lift_eq`, `Homeomorph.topologicalSpread_lift_eq`,
  `Homeomorph.hereditaryDensity_lift_eq`, `Homeomorph.hereditaryLindelofDegree_lift_eq`:
  universe-polymorphic embedding monotonicity and homeomorphism invariance across `Type u` and
  `Type v`.
- `TopologicalSpace.SorgenfreyLine.lindelofSpace`,
  `TopologicalSpace.SorgenfreyLine.lindelofDegree_eq`,
  `TopologicalSpace.SorgenfreyLine.not_lindelofSpace_prod_self`,
  `TopologicalSpace.SorgenfreyLine.aleph0_lt_lindelofDegree_prod_self`,
  `TopologicalSpace.weakLindelofDegree_real`, `TopologicalSpace.densityTightness_real`: Lindelöf
  properties of the Sorgenfrey line and Sorgenfrey plane, and exact evaluations on $\mathbb{R}$.
-/

@[expose] public section

open Cardinal Set Topology PaperLib.TopologicalSpace

universe u v

section WeakLindelofDegree

variable {X : Type u} [TopologicalSpace X]

namespace TopologicalSpace

variable (X) in
/-- The *weak Lindelöf degree* (or *weak covering number*) $wl(X)$ of a topological space $X$,
defined as the smallest cardinal $\kappa$ such that every open cover $\mathcal{U}$ of $X$ admits a
subfamily $\mathcal{V} \subseteq \mathcal{U}$ with $\#\mathcal{V} \le \kappa$ and dense union
$\overline{\bigcup \mathcal{V}} = X$. -/
noncomputable def weakLindelofDegree : Cardinal.{u} :=
  sInf {κ : Cardinal.{u} | ∀ 𝒰 : Set (Set X), 𝒰.IsOpenCover →
    ∃ 𝒱 : Set (Set X), 𝒱 ⊆ 𝒰 ∧ #𝒱 ≤ κ ∧ Dense (⋃₀ 𝒱)}

variable (X) in
/-- Definitional unfolding of `TopologicalSpace.weakLindelofDegree`. -/
lemma weakLindelofDegree_def :
    weakLindelofDegree X = sInf {κ : Cardinal.{u} | ∀ 𝒰 : Set (Set X), 𝒰.IsOpenCover →
      ∃ 𝒱 : Set (Set X), 𝒱 ⊆ 𝒰 ∧ #𝒱 ≤ κ ∧ Dense (⋃₀ 𝒱)} :=
  rfl

variable (X) in
/-- The defining cardinal set for `TopologicalSpace.weakLindelofDegree` is bounded below. -/
theorem bddBelow_weakLindelofDegree_set :
    BddBelow {κ : Cardinal.{u} | ∀ 𝒰 : Set (Set X), 𝒰.IsOpenCover →
      ∃ 𝒱 : Set (Set X), 𝒱 ⊆ 𝒰 ∧ #𝒱 ≤ κ ∧ Dense (⋃₀ 𝒱)} :=
  OrderBot.bddBelow _

variable (X) in
/-- The defining cardinal set for `TopologicalSpace.weakLindelofDegree` is nonempty. -/
theorem nonempty_weakLindelofDegree_set :
    {κ : Cardinal.{u} | ∀ 𝒰 : Set (Set X), 𝒰.IsOpenCover →
      ∃ 𝒱 : Set (Set X), 𝒱 ⊆ 𝒰 ∧ #𝒱 ≤ κ ∧ Dense (⋃₀ 𝒱)}.Nonempty :=
  ⟨#(Set X), fun 𝒰 h𝒰 ↦
    ⟨𝒰, Set.Subset.rfl, Cardinal.mk_set_le 𝒰, h𝒰.sUnion_eq_univ.symm ▸ dense_univ⟩⟩

/-- Every open cover $\mathcal{U}$ of $X$ admits a subfamily $\mathcal{V} \subseteq \mathcal{U}$ of
cardinality at most `TopologicalSpace.weakLindelofDegree X` whose union is dense in $X$. -/
lemma weakLindelofDegree_spec {𝒰 : Set (Set X)} (h𝒰 : 𝒰.IsOpenCover) :
    ∃ 𝒱 : Set (Set X), 𝒱 ⊆ 𝒰 ∧ #𝒱 ≤ weakLindelofDegree X ∧ Dense (⋃₀ 𝒱) :=
  csInf_mem (nonempty_weakLindelofDegree_set X) 𝒰 h𝒰

/-- Threshold characterization of `TopologicalSpace.weakLindelofDegree`: $wl(X) \le \kappa$ if and
only if every open cover $\mathcal{U}$ of $X$ admits a subfamily of cardinality at most $\kappa$
with dense union. -/
theorem weakLindelofDegree_le_iff {κ : Cardinal.{u}} :
    weakLindelofDegree X ≤ κ ↔ ∀ 𝒰 : Set (Set X), 𝒰.IsOpenCover →
      ∃ 𝒱 : Set (Set X), 𝒱 ⊆ 𝒰 ∧ #𝒱 ≤ κ ∧ Dense (⋃₀ 𝒱) :=
  ⟨fun h _ h𝒰 ↦ let ⟨𝒱, h₁, h₂, h₃⟩ := weakLindelofDegree_spec h𝒰; ⟨𝒱, h₁, h₂.trans h, h₃⟩,
    fun h ↦ csInf_le (bddBelow_weakLindelofDegree_set X) h⟩

variable (X) in
/-- A topological space $X$ is *weakly Lindelöf* if $wl(X) \le \aleph_0$, i.e., every open cover of
$X$ admits a countable subfamily with dense union. -/
def IsWeaklyLindelof : Prop :=
  weakLindelofDegree X ≤ Cardinal.aleph0

variable (X) in
/-- Definitional unfolding of `TopologicalSpace.IsWeaklyLindelof`. -/
lemma isWeaklyLindelof_def : IsWeaklyLindelof X = (weakLindelofDegree X ≤ Cardinal.aleph0) :=
  rfl

@[simp, grind =]
lemma isWeaklyLindelof_iff : IsWeaklyLindelof X ↔ weakLindelofDegree X ≤ Cardinal.aleph0 :=
  Iff.rfl

variable (X) in
/-- For any topological space $X$, the weak Lindelöf degree is at most the Lindelöf degree:
$wl(X) \le l(X)$. -/
theorem weakLindelofDegree_le_lindelofDegree : weakLindelofDegree X ≤ lindelofDegree X :=
  weakLindelofDegree_le_iff.mpr fun _ h𝒰 ↦
    let ⟨𝒱, hsub, hcard, huniv⟩ := lindelofDegree_spec h𝒰
    ⟨𝒱, hsub, hcard, huniv.symm ▸ dense_univ⟩

end TopologicalSpace

namespace LindelofSpace

open TopologicalSpace

/-- Every Lindelöf space is weakly Lindelöf. -/
theorem isWeaklyLindelof [LindelofSpace X] : IsWeaklyLindelof X :=
  isWeaklyLindelof_iff.mpr <|
    (weakLindelofDegree_le_lindelofDegree X).trans
      (lindelofSpace_iff_lindelofDegree_le_aleph0.mp ‹_›)

end LindelofSpace

namespace TopologicalSpace

variable (X) in
/-- Hodel's inequality: for any topological space $X$, the weak Lindelöf degree is at most the
cellularity, $wl(X) \le c(X)$. -/
theorem weakLindelofDegree_le_cellularity : weakLindelofDegree X ≤ cellularity X := by
  rw [weakLindelofDegree_le_iff]
  intro 𝒰 h𝒰
  let ℱ : Set (Set (Set X)) :=
    {𝒞 : Set (Set X) | IsCellularFamily 𝒞 ∧ ∀ W ∈ 𝒞, ∃ U ∈ 𝒰, W ⊆ U}
  have hchain : ∀ K ⊆ ℱ, IsChain (· ⊆ ·) K → ∃ ub ∈ ℱ, ∀ 𝒞 ∈ K, 𝒞 ⊆ ub := by
    intro K hKℱ hKc
    refine ⟨⋃₀ K, ⟨isCellularFamily_iff.mpr ⟨?_, ?_⟩, ?_⟩, fun _ h𝒞 ↦ Set.subset_sUnion_of_mem h𝒞⟩
    · rintro W ⟨𝒞, h𝒞K, hW𝒞⟩
      exact ⟨(hKℱ h𝒞K).1.isOpen hW𝒞, (hKℱ h𝒞K).1.nonempty hW𝒞⟩
    · rintro W₁ ⟨𝒞₁, h𝒞₁K, hW₁⟩ W₂ ⟨𝒞₂, h𝒞₂K, hW₂⟩ hne
      rcases hKc.total h𝒞₁K h𝒞₂K with hsub | hsub
      · exact (hKℱ h𝒞₂K).1.pairwiseDisjoint (hsub hW₁) hW₂ hne
      · exact (hKℱ h𝒞₁K).1.pairwiseDisjoint hW₁ (hsub hW₂) hne
    · rintro W ⟨𝒞, h𝒞K, hW𝒞⟩
      exact (hKℱ h𝒞K).2 W hW𝒞
  obtain ⟨𝒞, h𝒞max⟩ := zorn_subset ℱ hchain
  have h𝒞ℱ : 𝒞 ∈ ℱ := h𝒞max.prop
  have hdense : Dense (⋃₀ 𝒞) := by
    rw [dense_iff_inter_open]
    rintro G hGo ⟨x, hxG⟩
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    obtain ⟨U, hU𝒰, hxU⟩ := h𝒰.exists_mem x
    let W₀ : Set X := G ∩ U
    have hW₀o : IsOpen W₀ := hGo.inter (h𝒰.isOpen hU𝒰)
    have hW₀ne : W₀.Nonempty := ⟨x, hxG, hxU⟩
    have hdisj : ∀ W ∈ 𝒞, Disjoint W₀ W := fun W hW ↦
      Set.disjoint_left.mpr fun y hyW₀ hyW ↦ by
        have hy : y ∈ G ∩ ⋃₀ 𝒞 := ⟨hyW₀.1, Set.mem_sUnion.mpr ⟨W, hW, hyW⟩⟩
        rw [h_empty] at hy
        exact hy
    have hW₀not : W₀ ∉ 𝒞 := fun hmem ↦
      let ⟨y, hy⟩ := hW₀ne
      Set.disjoint_left.mp (hdisj W₀ hmem) hy hy
    have hins : insert W₀ 𝒞 ∈ ℱ := by
      refine ⟨isCellularFamily_iff.mpr ⟨?_, ?_⟩, ?_⟩
      · rintro W (rfl | hW)
        · exact ⟨hW₀o, hW₀ne⟩
        · exact ⟨h𝒞ℱ.1.isOpen hW, h𝒞ℱ.1.nonempty hW⟩
      · rw [Set.pairwise_insert_of_symm]
        exact ⟨h𝒞ℱ.1.pairwiseDisjoint, fun W hW _ ↦ hdisj W hW⟩
      · rintro W (rfl | hW)
        · exact ⟨U, hU𝒰, Set.inter_subset_right⟩
        · exact h𝒞ℱ.2 W hW
    exact hW₀not (h𝒞max.2 hins (Set.subset_insert W₀ 𝒞) (Set.mem_insert W₀ 𝒞))
  choose f hf𝒰 hfsub using fun W : ↥𝒞 ↦ h𝒞ℱ.2 W.1 W.2
  refine ⟨Set.range f, by rintro _ ⟨W, rfl⟩; exact hf𝒰 W,
    Cardinal.mk_range_le.trans (card_le_cellularity_of_isCellularFamily h𝒞ℱ.1),
    hdense.mono fun x hx ↦ ?_⟩
  obtain ⟨W, hW𝒞, hxW⟩ := Set.mem_sUnion.mp hx
  exact Set.mem_sUnion.mpr ⟨f ⟨W, hW𝒞⟩, ⟨⟨W, hW𝒞⟩, rfl⟩, hfsub ⟨W, hW𝒞⟩ hxW⟩

/-- Every topological space satisfying the Suslin property ($c(X) \le \aleph_0$) is weakly
Lindelöf. -/
theorem HasSuslinProperty.isWeaklyLindelof (h : HasSuslinProperty X) : IsWeaklyLindelof X :=
  isWeaklyLindelof_iff.mpr <|
    (weakLindelofDegree_le_cellularity X).trans (hasSuslinProperty_iff.mp h)

variable (X) in
/-- The weak Lindelöf degree of a discrete topological space $X$ equals its cardinality $\#X$. -/
theorem weakLindelofDegree_eq_card_of_discreteTopology [DiscreteTopology X] :
    weakLindelofDegree X = #X := by
  refine le_antisymm ?_ ?_
  · exact (weakLindelofDegree_le_cellularity X).trans <|
      (cellularity_le_topologicalSpread X).trans_eq
        (topologicalSpread_eq_card_of_discreteTopology X)
  · let 𝒰 : Set (Set X) := Set.range fun x : X ↦ ({x} : Set X)
    have h𝒰 : 𝒰.IsOpenCover := ⟨by rintro _ ⟨x, rfl⟩; exact isOpen_discrete _,
      by ext x; simp only [Set.mem_sUnion, Set.mem_univ, iff_true]; exact ⟨{x}, ⟨x, rfl⟩, rfl⟩⟩
    obtain ⟨𝒱, h𝒱sub, h𝒱card, h𝒱dense⟩ := weakLindelofDegree_spec h𝒰
    have hmem : ∀ x : X, ({x} : Set X) ∈ 𝒱 := fun x ↦ by
      obtain ⟨y, hyx, hyV⟩ := h𝒱dense.inter_open_nonempty {x} (isOpen_discrete _) ⟨x, rfl⟩
      rw [Set.mem_singleton_iff.mp hyx] at hyV
      obtain ⟨V, hV𝒱, hxV⟩ := Set.mem_sUnion.mp hyV
      obtain ⟨z, rfl⟩ := h𝒱sub hV𝒱
      exact Set.mem_singleton_iff.mp hxV ▸ hV𝒱
    exact (Cardinal.mk_le_of_injective (f := fun x : X ↦ (⟨{x}, hmem x⟩ : ↥𝒱))
      fun _ _ h ↦ Set.singleton_injective (congrArg Subtype.val h)).trans h𝒱card

variable (X) in
/-- On any discrete topological space $X$, cellularity and weak Lindelöf degree both equal $\#X$. -/
theorem cellularity_eq_weakLindelofDegree_of_discreteTopology [DiscreteTopology X] :
    cellularity X = weakLindelofDegree X :=
  le_antisymm
    ((cellularity_le_topologicalSpread X).trans <|
      (topologicalSpread_eq_card_of_discreteTopology X).trans_le
        (weakLindelofDegree_eq_card_of_discreteTopology X).symm.le)
    (weakLindelofDegree_le_cellularity X)

/-- Counterexample to the converse of Hodel's inequality: on the compact Hausdorff Alexandroff
one-point compactification `OnePoint (WithTopology ℝ ⊥)` of discrete $\mathbb{R}$,
$wl \le \aleph_0 < 2^{\aleph_0} \le c$, so $c(X) \le wl(X)$ does not hold in general. -/
theorem not_cellularity_le_weakLindelofDegree_onePoint_discrete_real :
    ¬ cellularity (OnePoint (WithTopology ℝ ⊥)) ≤
      weakLindelofDegree (OnePoint (WithTopology ℝ ⊥)) := by
  have hdisc : DiscreteTopology (WithTopology ℝ ⊥) :=
    discreteTopology_iff_isOpen_singleton.mpr fun _ ↦ trivial
  let C : Set (Set (OnePoint (WithTopology ℝ ⊥))) :=
    Set.range fun r : ℝ ↦ ({((WithTopology.toTopology ⊥ r : WithTopology ℝ ⊥) :
      OnePoint (WithTopology ℝ ⊥))} : Set (OnePoint (WithTopology ℝ ⊥)))
  have hcell : IsCellularFamily C := by
    refine isCellularFamily_iff.mpr ⟨?_, ?_⟩
    · rintro _ ⟨r, rfl⟩
      dsimp only
      rw [← Set.image_singleton]
      exact ⟨OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_discrete _),
        ⟨((WithTopology.toTopology ⊥ r : WithTopology ℝ ⊥) : OnePoint (WithTopology ℝ ⊥)),
          Set.mem_image_of_mem _ rfl⟩⟩
    · rintro _ ⟨r₁, rfl⟩ _ ⟨r₂, rfl⟩ hne
      exact Set.disjoint_singleton.mpr fun h ↦ hne (congrArg _ h)
  have hinj : Function.Injective (fun r : ℝ ↦
      ({((WithTopology.toTopology ⊥ r : WithTopology ℝ ⊥) :
        OnePoint (WithTopology ℝ ⊥))} : Set (OnePoint (WithTopology ℝ ⊥)))) :=
    fun _ _ h ↦ congrArg WithTopology.ofTopology
      (OnePoint.coe_injective (Set.singleton_injective h))
  have hc_ge : Cardinal.continuum ≤ cellularity (OnePoint (WithTopology ℝ ⊥)) := by
    rw [← Cardinal.mk_real, ← Cardinal.mk_range_eq _ hinj]
    exact card_le_cellularity_of_isCellularFamily hcell
  have hwl_le : weakLindelofDegree (OnePoint (WithTopology ℝ ⊥)) ≤ Cardinal.aleph0 :=
    isWeaklyLindelof_iff.mp LindelofSpace.isWeaklyLindelof
  exact not_le_of_gt (hwl_le.trans_lt (Cardinal.aleph0_lt_continuum.trans_le hc_ge))

variable (X) in
/-- The weak Lindelöf degree of an empty topological space is $0$. -/
@[simp, grind =]
theorem weakLindelofDegree_of_isEmpty [IsEmpty X] : weakLindelofDegree X = 0 :=
  nonpos_iff_eq_zero.mp <|
    (weakLindelofDegree_le_lindelofDegree X).trans_eq (lindelofDegree_of_isEmpty X)

variable (X) in
/-- The weak Lindelöf degree $wl(X)$ equals $0$ if and only if $X$ is empty. -/
@[simp]
theorem weakLindelofDegree_eq_zero_iff : weakLindelofDegree X = 0 ↔ IsEmpty X := by
  refine ⟨fun h ↦ ⟨fun x ↦ ?_⟩, fun _ ↦ weakLindelofDegree_of_isEmpty X⟩
  obtain ⟨𝒱, -, h𝒱card, h𝒱dense⟩ :=
    weakLindelofDegree_spec (Set.isOpenCover_singleton_univ X)
  have h0 : #𝒱 = 0 := nonpos_iff_eq_zero.mp (h𝒱card.trans_eq h)
  have h𝒱empty : 𝒱 = ∅ := Set.eq_empty_of_forall_notMem fun U hU ↦
    (Cardinal.mk_eq_zero_iff.mp h0).false ⟨U, hU⟩
  rw [h𝒱empty, Set.sUnion_empty] at h𝒱dense
  obtain ⟨_, -, hy0⟩ := h𝒱dense.inter_open_nonempty Set.univ isOpen_univ ⟨x, Set.mem_univ x⟩
  exact hy0

/-- Monotonicity of `TopologicalSpace.weakLindelofDegree` under continuous surjections across
universes: if $f : X \to Y$ is continuous and surjective, then $wl(Y) \le wl(X)$ after cardinal
lift. -/
theorem weakLindelofDegree_le_of_continuous_surjective {Y : Type v} [TopologicalSpace Y]
    {f : X → Y} (hc : Continuous f) (hs : Function.Surjective f) :
    Cardinal.lift.{u} (weakLindelofDegree Y) ≤ Cardinal.lift.{v} (weakLindelofDegree X) := by
  by_contra! hlt
  obtain ⟨κ, hκlt, hκeq⟩ := Cardinal.lt_lift_iff.mp hlt
  refine not_le_of_gt hκlt (weakLindelofDegree_le_iff.mpr fun 𝒰 h𝒰 ↦ ?_)
  obtain ⟨𝒱', h𝒱'sub, h𝒱'card, h𝒱'dense⟩ := weakLindelofDegree_spec (h𝒰.preimage hc)
  choose g hg𝒰 hgeq using fun V : ↥𝒱' ↦ h𝒱'sub V.2
  have hcard : #(Set.range g) ≤ κ := Cardinal.lift_le.{u}.mp <|
    (Cardinal.mk_range_le_lift (f := g)).trans
      ((Cardinal.lift_le.{v}.mpr h𝒱'card).trans_eq hκeq.symm)
  refine ⟨Set.range g, by rintro _ ⟨V, rfl⟩; exact hg𝒰 V, hcard, ?_⟩
  refine (hs.denseRange.dense_image hc h𝒱'dense).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨V, hV, hxV⟩ := Set.mem_sUnion.mp hx
  have hpre : f ⁻¹' g ⟨V, hV⟩ = V := hgeq ⟨V, hV⟩
  have hfx : f x ∈ g ⟨V, hV⟩ := by
    change x ∈ f ⁻¹' g ⟨V, hV⟩
    rw [hpre]
    exact hxV
  exact Set.mem_sUnion.mpr ⟨g ⟨V, hV⟩, ⟨⟨V, hV⟩, rfl⟩, hfx⟩

end TopologicalSpace

namespace Homeomorph

open TopologicalSpace

/-- Universe-polymorphic homeomorphism invariance of `TopologicalSpace.weakLindelofDegree`. -/
theorem weakLindelofDegree_lift_eq {Y : Type v} [TopologicalSpace Y]
    (e : X ≃ₜ Y) :
    Cardinal.lift.{v} (weakLindelofDegree X) = Cardinal.lift.{u} (weakLindelofDegree Y) :=
  le_antisymm
    (weakLindelofDegree_le_of_continuous_surjective e.symm.continuous e.symm.surjective)
    (weakLindelofDegree_le_of_continuous_surjective e.continuous e.surjective)

/-- Homeomorphic topological spaces in the same universe have equal weak Lindelöf degree. -/
theorem weakLindelofDegree_eq {Y : Type u} [TopologicalSpace Y] (e : X ≃ₜ Y) :
    weakLindelofDegree X = weakLindelofDegree Y := by
  simpa using e.weakLindelofDegree_lift_eq

end Homeomorph

end WeakLindelofDegree

/-! ### 2. $\kappa$-closure and density tightness -/

section DensityTightness

variable {X : Type u} [TopologicalSpace X]

namespace TopologicalSpace

/-- The *$\kappa$-closure*
$[A]_\kappa = \bigcup\{\overline{B} \mid B \subseteq A,\; \#B \le \kappa\}$
of a subset $A \subseteq X$ for a cardinal $\kappa$. -/
def kappaClosure (κ : Cardinal.{u}) (A : Set X) : Set X :=
  ⋃₀ {closure B | (B : Set X) (_ : B ⊆ A ∧ #B ≤ κ)}

/-- Definitional unfolding of `TopologicalSpace.kappaClosure`. -/
lemma kappaClosure_def (κ : Cardinal.{u}) (A : Set X) :
    kappaClosure κ A = ⋃₀ {closure B | (B : Set X) (_ : B ⊆ A ∧ #B ≤ κ)} :=
  rfl

/-- Point membership characterization of `TopologicalSpace.kappaClosure`: $x \in [A]_\kappa$ if and
only if there exists $B \subseteq A$ with $\#B \le \kappa$ and $x \in \overline{B}$. -/
@[simp, grind =]
lemma mem_kappaClosure_iff {κ : Cardinal.{u}} {A : Set X} {x : X} :
    x ∈ kappaClosure κ A ↔ ∃ B : Set X, B ⊆ A ∧ #B ≤ κ ∧ x ∈ closure B := by
  simp only [kappaClosure_def, Set.mem_sUnion, Set.mem_ofPred_eq]
  exact ⟨by rintro ⟨_, ⟨B, ⟨hBA, hBκ⟩, rfl⟩, hxB⟩; exact ⟨B, hBA, hBκ, hxB⟩,
    by rintro ⟨B, hBA, hBκ, hxB⟩; exact ⟨closure B, ⟨B, ⟨hBA, hBκ⟩, rfl⟩, hxB⟩⟩

/-- For any $\kappa$ and $A \subseteq X$, $[A]_\kappa \subseteq \overline{A}$. -/
theorem kappaClosure_subset_closure (κ : Cardinal.{u}) (A : Set X) :
    kappaClosure κ A ⊆ closure A := by
  intro x hx
  obtain ⟨B, hBA, -, hxB⟩ := mem_kappaClosure_iff.mp hx
  exact closure_mono hBA hxB

/-- Joint monotonicity of `TopologicalSpace.kappaClosure` in the cardinal bound and subset. -/
theorem kappaClosure_mono {κ₁ κ₂ : Cardinal.{u}} (hκ : κ₁ ≤ κ₂) {A₁ A₂ : Set X}
    (hA : A₁ ⊆ A₂) : kappaClosure κ₁ A₁ ⊆ kappaClosure κ₂ A₂ := by
  intro x hx
  obtain ⟨B, hBA₁, hBκ₁, hxB⟩ := mem_kappaClosure_iff.mp hx
  exact mem_kappaClosure_iff.mpr ⟨B, hBA₁.trans hA, hBκ₁.trans hκ, hxB⟩

/-- A subset $A \subseteq X$ is *$\kappa$-dense* in $X$ if $[A]_\kappa = X$. -/
def IsKappaDense (κ : Cardinal.{u}) (A : Set X) : Prop :=
  kappaClosure κ A = Set.univ

/-- Definitional unfolding of `TopologicalSpace.IsKappaDense`. -/
lemma isKappaDense_def (κ : Cardinal.{u}) (A : Set X) :
    IsKappaDense κ A = (kappaClosure κ A = Set.univ) :=
  rfl

@[simp, grind =]
lemma isKappaDense_iff {κ : Cardinal.{u}} {A : Set X} :
    IsKappaDense κ A ↔ kappaClosure κ A = Set.univ :=
  Iff.rfl

/-- Pointwise characterization of `TopologicalSpace.IsKappaDense`: $A$ is $\kappa$-dense in $X$ if
and only if every $x \in X$ lies in $\overline{B}$ for some $B \subseteq A$ with
$\#B \le \kappa$. -/
theorem isKappaDense_iff_forall {κ : Cardinal.{u}} {A : Set X} :
    IsKappaDense κ A ↔ ∀ x : X, ∃ B : Set X, B ⊆ A ∧ #B ≤ κ ∧ x ∈ closure B := by
  rw [isKappaDense_iff, Set.eq_univ_iff_forall]
  exact forall_congr' fun _ ↦ mem_kappaClosure_iff

/-- Upward monotonicity of `TopologicalSpace.IsKappaDense` in the cardinal bound $\kappa$. -/
theorem IsKappaDense.mono {κ₁ κ₂ : Cardinal.{u}} {A : Set X} (h : IsKappaDense κ₁ A)
    (hκ : κ₁ ≤ κ₂) : IsKappaDense κ₂ A :=
  Set.eq_univ_of_subset (kappaClosure_mono hκ Set.Subset.rfl) h

/-- Every $\kappa$-dense subset of $X$ is dense in $X$. -/
theorem IsKappaDense.dense {κ : Cardinal.{u}} {A : Set X} (h : IsKappaDense κ A) : Dense A :=
  dense_iff_closure_eq.mpr <| Set.eq_univ_of_subset (kappaClosure_subset_closure κ A) h

/-- The *local density tightness* $dt(x, X)$ of a topological space $X$ at a point $x$, defined as
the smallest cardinal $\kappa$ such that for every dense subset $D \subseteq X$ there exists
$B \subseteq D$ with $\#B \le \kappa$ and $x \in \overline{B}$. -/
noncomputable def pointDensityTightness (x : X) : Cardinal.{u} :=
  sInf {κ : Cardinal.{u} | ∀ ⦃D : Set X⦄, Dense D →
    ∃ B : Set X, B ⊆ D ∧ #B ≤ κ ∧ x ∈ closure B}

/-- Definitional unfolding of `TopologicalSpace.pointDensityTightness`. -/
lemma pointDensityTightness_def (x : X) :
    pointDensityTightness x = sInf {κ : Cardinal.{u} | ∀ ⦃D : Set X⦄, Dense D →
      ∃ B : Set X, B ⊆ D ∧ #B ≤ κ ∧ x ∈ closure B} :=
  rfl

/-- The defining cardinal set for `TopologicalSpace.pointDensityTightness` is bounded below. -/
theorem bddBelow_pointDensityTightness_set (x : X) :
    BddBelow {κ : Cardinal.{u} | ∀ ⦃D : Set X⦄, Dense D →
      ∃ B : Set X, B ⊆ D ∧ #B ≤ κ ∧ x ∈ closure B} :=
  OrderBot.bddBelow _

/-- The defining cardinal set for `TopologicalSpace.pointDensityTightness` is nonempty. -/
theorem nonempty_pointDensityTightness_set (x : X) :
    {κ : Cardinal.{u} | ∀ ⦃D : Set X⦄, Dense D →
      ∃ B : Set X, B ⊆ D ∧ #B ≤ κ ∧ x ∈ closure B}.Nonempty :=
  ⟨#X, fun ⦃D⦄ hD ↦ ⟨D, Set.Subset.rfl, Cardinal.mk_set_le D, hD x⟩⟩

/-- For any dense subset $D \subseteq X$ and point $x \in X$, there exists $B \subseteq D$ of
cardinality at most `TopologicalSpace.pointDensityTightness x` with $x \in \overline{B}$. -/
lemma pointDensityTightness_spec (x : X) {D : Set X} (hD : Dense D) :
    ∃ B : Set X, B ⊆ D ∧ #B ≤ pointDensityTightness x ∧ x ∈ closure B :=
  csInf_mem (nonempty_pointDensityTightness_set x) hD

/-- Threshold characterization of `TopologicalSpace.pointDensityTightness`: $dt(x, X) \le \kappa$ if
and only if every dense $D \subseteq X$ contains $B \subseteq D$ with $\#B \le \kappa$ and
$x \in \overline{B}$. -/
theorem pointDensityTightness_le_iff {x : X} {κ : Cardinal.{u}} :
    pointDensityTightness x ≤ κ ↔ ∀ ⦃D : Set X⦄, Dense D →
      ∃ B : Set X, B ⊆ D ∧ #B ≤ κ ∧ x ∈ closure B :=
  ⟨fun h _ hD ↦
    let ⟨B, h₁, h₂, h₃⟩ := pointDensityTightness_spec x hD; ⟨B, h₁, h₂.trans h, h₃⟩,
    fun h ↦ csInf_le (bddBelow_pointDensityTightness_set x) h⟩

/-- At every point $x \in X$, the local density tightness is at most the local tightness:
$dt(x, X) \le t(x, X)$. -/
theorem pointDensityTightness_le_pointTightness (x : X) :
    pointDensityTightness x ≤ pointTightness x :=
  pointDensityTightness_le_iff.mpr fun _ hD ↦ pointTightness_spec (hD x)

variable (X) in
/-- The *density tightness* (or *$d$-tightness*) $dt(X)$ of a topological space $X$, defined as the
smallest cardinal $\kappa$ such that every dense subset of $X$ is $\kappa$-dense in $X$. -/
noncomputable def densityTightness : Cardinal.{u} :=
  sInf {κ : Cardinal.{u} | ∀ ⦃D : Set X⦄, Dense D → IsKappaDense κ D}

variable (X) in
/-- Definitional unfolding of `TopologicalSpace.densityTightness`. -/
lemma densityTightness_def :
    densityTightness X = sInf {κ : Cardinal.{u} | ∀ ⦃D : Set X⦄, Dense D → IsKappaDense κ D} :=
  rfl

variable (X) in
/-- The defining cardinal set for `TopologicalSpace.densityTightness` is bounded below. -/
theorem bddBelow_densityTightness_set :
    BddBelow {κ : Cardinal.{u} | ∀ ⦃D : Set X⦄, Dense D → IsKappaDense κ D} :=
  OrderBot.bddBelow _

variable (X) in
/-- The defining cardinal set for `TopologicalSpace.densityTightness` is nonempty. -/
theorem nonempty_densityTightness_set :
    {κ : Cardinal.{u} | ∀ ⦃D : Set X⦄, Dense D → IsKappaDense κ D}.Nonempty :=
  ⟨#X, fun ⦃D⦄ hD ↦ isKappaDense_iff_forall.mpr fun x ↦
    ⟨D, Set.Subset.rfl, Cardinal.mk_set_le D, hD x⟩⟩

/-- Every dense subset $D \subseteq X$ is `densityTightness X`-dense in $X$. -/
lemma densityTightness_spec {D : Set X} (hD : Dense D) :
    IsKappaDense (densityTightness X) D :=
  csInf_mem (nonempty_densityTightness_set X) hD

/-- Threshold characterization of `TopologicalSpace.densityTightness`: $dt(X) \le \kappa$ if and
only if every dense subset $D \subseteq X$ is $\kappa$-dense in $X$. -/
theorem densityTightness_le_iff {κ : Cardinal.{u}} :
    densityTightness X ≤ κ ↔ ∀ ⦃D : Set X⦄, Dense D → IsKappaDense κ D :=
  ⟨fun h _ hD ↦ (densityTightness_spec hD).mono h,
    fun h ↦ csInf_le (bddBelow_densityTightness_set X) h⟩

/-- At every point $x \in X$, $dt(x, X) \le dt(X)$. -/
theorem pointDensityTightness_le_densityTightness (x : X) :
    pointDensityTightness x ≤ densityTightness X :=
  pointDensityTightness_le_iff.mpr fun _ hD ↦
    isKappaDense_iff_forall.mp (densityTightness_spec hD) x

variable (X) in
/-- The range of local density tightnesses $dt(x, X)$ is bounded above by $dt(X)$. -/
theorem bddAbove_range_pointDensityTightness :
    BddAbove (Set.range fun x : X ↦ pointDensityTightness x) :=
  ⟨densityTightness X, by rintro _ ⟨x, rfl⟩; exact pointDensityTightness_le_densityTightness x⟩

variable (X) in
/-- The global density tightness $dt(X)$ equals the supremum $\sup_{x \in X} dt(x, X)$ of local
density tightnesses. -/
theorem densityTightness_eq_iSup_pointDensityTightness :
    densityTightness X = ⨆ x : X, pointDensityTightness x := by
  refine le_antisymm ?_ (ciSup_le' pointDensityTightness_le_densityTightness)
  rw [densityTightness_le_iff]
  intro D hD
  refine isKappaDense_iff_forall.mpr fun x ↦ ?_
  obtain ⟨B, hBD, hBcard, hxB⟩ := pointDensityTightness_spec x hD
  exact ⟨B, hBD, hBcard.trans (le_ciSup (bddAbove_range_pointDensityTightness X) x), hxB⟩

variable (X) in
/-- For any topological space $X$, the density tightness is at most the tightness:
$dt(X) \le t(X)$. -/
theorem densityTightness_le_topologicalTightness :
    densityTightness X ≤ topologicalTightness X := by
  rw [densityTightness_eq_iSup_pointDensityTightness]
  exact ciSup_le' fun x ↦
    (pointDensityTightness_le_pointTightness x).trans (pointTightness_le_topologicalTightness x)

variable (X) in
/-- The density tightness of an empty topological space is $0$. -/
@[simp, grind =]
theorem densityTightness_of_isEmpty [IsEmpty X] : densityTightness X = 0 :=
  nonpos_iff_eq_zero.mp <|
    (densityTightness_le_topologicalTightness X).trans_eq (topologicalTightness_of_isEmpty X)

private lemma densityTightness_lift_le_of_homeomorph {Y : Type v} [TopologicalSpace Y]
    (e : X ≃ₜ Y) :
    Cardinal.lift.{u} (densityTightness Y) ≤ Cardinal.lift.{v} (densityTightness X) := by
  by_contra! hlt
  obtain ⟨κ, hκlt, hκeq⟩ := Cardinal.lt_lift_iff.mp hlt
  refine not_le_of_gt hκlt (densityTightness_le_iff.mpr fun D hD ↦ isKappaDense_iff_forall.mpr
    fun y ↦ ?_)
  have hD' : Dense (e.symm '' D) := e.symm.surjective.denseRange.dense_image e.symm.continuous hD
  obtain ⟨B, hBD, hBcard, hxB⟩ :=
    isKappaDense_iff_forall.mp (densityTightness_spec hD') (e.symm y)
  have hcard : #(e '' B) ≤ κ := Cardinal.lift_le.{u}.mp <|
    (Cardinal.mk_image_eq_lift e B e.injective).trans_le
      ((Cardinal.lift_le.{v}.mpr hBcard).trans_eq hκeq.symm)
  refine ⟨e '' B, ?_, hcard, ?_⟩
  · exact (Set.image_mono hBD).trans (by rw [← Set.image_comp, e.self_comp_symm, Set.image_id])
  · rw [← e.image_closure B]
    exact ⟨e.symm y, hxB, e.apply_symm_apply y⟩

end TopologicalSpace

namespace Homeomorph

open TopologicalSpace

/-- Universe-polymorphic homeomorphism invariance of `TopologicalSpace.densityTightness`. -/
theorem densityTightness_lift_eq {Y : Type v} [TopologicalSpace Y]
    (e : X ≃ₜ Y) :
    Cardinal.lift.{v} (densityTightness X) = Cardinal.lift.{u} (densityTightness Y) :=
  le_antisymm (densityTightness_lift_le_of_homeomorph e.symm)
    (densityTightness_lift_le_of_homeomorph e)

/-- Homeomorphic topological spaces in the same universe have equal density tightness. -/
theorem densityTightness_eq {Y : Type u} [TopologicalSpace Y] (e : X ≃ₜ Y) :
    densityTightness X = densityTightness Y := by
  simpa using e.densityTightness_lift_eq

end Homeomorph

namespace TopologicalSpace

variable (X) in
/-- Every first-countable topological space $X$ has countable density tightness
$dt(X) \le \aleph_0$. -/
theorem densityTightness_le_aleph0_of_firstCountableTopology [FirstCountableTopology X] :
    densityTightness X ≤ Cardinal.aleph0 :=
  (densityTightness_le_topologicalTightness X).trans <|
    (isCountablyTight_iff_topologicalTightness_le_aleph0 X).mp
      (isCountablyTight_of_firstCountableTopology X)

end TopologicalSpace

end DensityTightness

/-! ### 3. Cardinal-invariant bridges and universe-polymorphic transfer lemmas -/

section CardinalBridges

namespace TopologicalSpace

/-- A topological space $X$ has countable character $\chi(X) \le \aleph_0$ if and only if $X$ is
first-countable (`FirstCountableTopology X`). -/
theorem spaceCharacter_le_aleph0_iff_firstCountableTopology (X : Type u) [TopologicalSpace X] :
    spaceCharacter X ≤ Cardinal.aleph0 ↔ FirstCountableTopology X := by
  constructor
  · intro hchar
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨ℬ, ⟨hsub, hbase⟩, hcard⟩ := exists_eq_pointCharacter x
    have hℬcnt : ℬ.Countable := Cardinal.mk_le_aleph0_iff.mp <|
      hcard.trans_le ((pointCharacter_le_spaceCharacter x).trans hchar)
    have : Countable ↥ℬ := hℬcnt.to_subtype
    have hbasis : (𝓝 x).HasBasis (fun _ : ↥ℬ ↦ True) (fun B ↦ B.1) := by
      rw [Filter.hasBasis_iff]
      intro s
      constructor
      · intro hs
        obtain ⟨U, hUs, hUo, hxU⟩ := mem_nhds_iff.mp hs
        obtain ⟨B, hBℬ, hBU⟩ := hbase U ⟨hUo, hxU⟩
        exact ⟨⟨B, hBℬ⟩, trivial, hBU.trans hUs⟩
      · rintro ⟨B, -, hBs⟩
        exact Filter.mem_of_superset ((hsub B.2).1.mem_nhds (hsub B.2).2) hBs
    exact hbasis.isCountablyGenerated
  · intro hfc
    refine ciSup_le' fun x ↦ ?_
    obtain ⟨g, hg⟩ := (𝓝 x).exists_antitone_basis
    let ℬ : Set (Set X) := Set.range fun n : ℕ ↦ interior (g n)
    have hsub : ℬ ⊆ openNhds x := by
      rintro _ ⟨n, rfl⟩
      exact ⟨isOpen_interior, mem_interior_iff_mem_nhds.mpr (hg.toHasBasis.mem_of_mem trivial)⟩
    have hbase : ∀ U ∈ openNhds x, ∃ B ∈ ℬ, B ⊆ U := by
      rintro U ⟨hUo, hxU⟩
      obtain ⟨n, -, hnU⟩ := hg.toHasBasis.mem_iff.mp (hUo.mem_nhds hxU)
      exact ⟨interior (g n), ⟨n, rfl⟩, interior_subset.trans hnU⟩
    have : Countable ↥ℬ := (Set.countable_range _).to_subtype
    exact (pointCharacter_le_of_isBase hsub hbase).trans Cardinal.mk_le_aleph0

/-- For a compact space $K$ and any topological space $Z$ in the same universe,
$l(K \times Z) \le \max(\aleph_0, l(Z))$. -/
theorem lindelofDegree_prod_compact_le {K Z : Type u} [TopologicalSpace K] [TopologicalSpace Z]
    [CompactSpace K] :
    lindelofDegree (K × Z) ≤ max Cardinal.aleph0 (lindelofDegree Z) := by
  let κ : Cardinal.{u} := max Cardinal.aleph0 (lindelofDegree Z)
  have hκ_inf : Cardinal.aleph0 ≤ κ := le_max_left _ _
  have hZ_le : lindelofDegree Z ≤ κ := le_max_right _ _
  rw [lindelofDegree_le_iff]
  intro 𝒰 h𝒰
  have hrect : ∀ (k : K) (z : Z), ∃ (W : Set (K × Z)) (A : Set K) (B : Set Z),
      W ∈ 𝒰 ∧ IsOpen A ∧ IsOpen B ∧ k ∈ A ∧ z ∈ B ∧ A ×ˢ B ⊆ W := fun k z ↦ by
    obtain ⟨W, hW𝒰, hkzW⟩ := h𝒰.exists_mem (k, z)
    obtain ⟨A, B, hAo, hBo, hkA, hzB, hABW⟩ := isOpen_prod_iff.mp (h𝒰.isOpen hW𝒰) k z hkzW
    exact ⟨W, A, B, hW𝒰, hAo, hBo, hkA, hzB, hABW⟩
  choose W A B hW𝒰 hAo hBo hkA hzB hABW using hrect
  have hslice : ∀ z : Z, ∃ F : Finset K, (Set.univ : Set K) ⊆ ⋃ k ∈ F, A k z := fun z ↦
    isCompact_univ.elim_finite_subcover (fun k : K ↦ A k z) (fun k ↦ hAo k z)
      fun k _ ↦ Set.mem_iUnion.mpr ⟨k, hkA k z⟩
  choose F hF using hslice
  let V : Z → Set Z := fun z ↦ ⋂ k ∈ F z, B k z
  have hVcov : (Set.range V).IsOpenCover := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨z, rfl⟩
      exact isOpen_biInter_finset fun k _ ↦ hBo k z
    · ext z
      simp only [Set.mem_sUnion, Set.mem_range, exists_exists_eq_and, Set.mem_univ, iff_true]
      exact ⟨z, Set.mem_iInter₂.mpr fun k _ ↦ hzB k z⟩
  obtain ⟨𝒢, h𝒢sub, h𝒢card, h𝒢univ⟩ := lindelofDegree_spec hVcov
  choose zOf hzOf using fun G : ↥𝒢 ↦ h𝒢sub G.2
  let idx : (Σ G : ↥𝒢, ↥(F (zOf G))) → Set (K × Z) := fun p ↦ W p.2.1 (zOf p.1)
  have hcard : #(Set.range idx) ≤ κ := by
    have hdom : #(Σ G : ↥𝒢, ↥(F (zOf G))) ≤ κ := by
      rw [Cardinal.mk_sigma]
      have h1 := Cardinal.sum_le_lift_mk_mul_iSup (fun G : ↥𝒢 ↦ #(↥(F (zOf G))))
      rw [Cardinal.lift_id] at h1
      have h2 : ⨆ G : ↥𝒢, #(↥(F (zOf G))) ≤ Cardinal.aleph0 :=
        ciSup_le' fun G ↦ (Cardinal.lt_aleph0_of_finite _).le
      calc
        Cardinal.sum (fun G : ↥𝒢 ↦ #(↥(F (zOf G))))
            ≤ #↥𝒢 * ⨆ G : ↥𝒢, #(↥(F (zOf G))) := h1
        _ ≤ κ * Cardinal.aleph0 := mul_le_mul' (h𝒢card.trans hZ_le) h2
        _ = κ := Cardinal.mul_eq_left hκ_inf hκ_inf Cardinal.aleph0_ne_zero
    exact Cardinal.mk_range_le.trans hdom
  refine ⟨Set.range idx, by rintro _ ⟨p, rfl⟩; exact hW𝒰 p.2.1 (zOf p.1), hcard, ?_⟩
  ext ⟨k₀, z₀⟩
  simp only [Set.mem_sUnion, Set.mem_range, Set.mem_univ, iff_true]
  obtain ⟨G, hG𝒢, hz₀G⟩ := Set.mem_sUnion.mp (h𝒢univ.symm ▸ Set.mem_univ z₀)
  have hz₀V : z₀ ∈ V (zOf ⟨G, hG𝒢⟩) := (hzOf ⟨G, hG𝒢⟩).symm ▸ hz₀G
  obtain ⟨k, hkF, hk₀A⟩ := Set.mem_iUnion₂.mp (hF (zOf ⟨G, hG𝒢⟩) (Set.mem_univ k₀))
  exact ⟨idx ⟨⟨G, hG𝒢⟩, ⟨k, hkF⟩⟩, ⟨⟨⟨G, hG𝒢⟩, ⟨k, hkF⟩⟩, rfl⟩,
    hABW k (zOf ⟨G, hG𝒢⟩) ⟨hk₀A, Set.mem_iInter₂.mp hz₀V k hkF⟩⟩

end TopologicalSpace

namespace LindelofSpace

open TopologicalSpace

/-- The Cartesian product $K \times Z$ of a compact space $K$ and a Lindelöf space $Z$ is a
Lindelöf space. -/
theorem prod_of_compactSpace {K : Type u} {Z : Type v} [TopologicalSpace K]
    [TopologicalSpace Z] [_root_.CompactSpace K] [LindelofSpace Z] : LindelofSpace (K × Z) := by
  have : _root_.CompactSpace (ULift.{v} K) := Homeomorph.ulift.symm.compactSpace
  have hZL : LindelofSpace (ULift.{u} Z) :=
    LindelofSpace.of_continuous_surjective Homeomorph.ulift.symm.continuous
      Homeomorph.ulift.symm.surjective
  have hprodL : LindelofSpace (ULift.{v} K × ULift.{u} Z) :=
    lindelofSpace_iff_lindelofDegree_le_aleph0.mpr <|
      lindelofDegree_prod_compact_le.trans
        (max_le le_rfl (lindelofSpace_iff_lindelofDegree_le_aleph0.mp hZL))
  let e : (ULift.{v} K × ULift.{u} Z) ≃ₜ K × Z := Homeomorph.ulift.prodCongr Homeomorph.ulift
  exact LindelofSpace.of_continuous_surjective e.continuous e.surjective

end LindelofSpace

namespace TopologicalSpace

private def listPiCylinder {X : Type u} {Y : Type v} {B₀ : Set (Set Y)}
    (l : List (X × ↥B₀)) : Set (X → Y) :=
  {g : X → Y | ∀ p ∈ l, g p.1 ∈ p.2.1}

private lemma isOpen_listPiCylinder {X : Type u} {Y : Type v} [TopologicalSpace Y]
    {B₀ : Set (Set Y)} (hB₀ : IsTopologicalBasis B₀) :
    ∀ l : List (X × ↥B₀), IsOpen (listPiCylinder l)
  | [] => by
    have heq : listPiCylinder ([] : List (X × ↥B₀)) = Set.univ := by ext g; simp [listPiCylinder]
    exact heq ▸ isOpen_univ
  | p :: l => by
    have heq : listPiCylinder (p :: l) =
        ((fun g : X → Y ↦ g p.1) ⁻¹' p.2.1) ∩ listPiCylinder l := by
      ext g; simp [listPiCylinder, List.mem_cons, forall_eq_or_imp]
    rw [heq]
    exact ((hB₀.isOpen p.2.2).preimage (continuous_apply p.1)).inter
      (isOpen_listPiCylinder hB₀ l)

private lemma isTopologicalBasis_range_listPiCylinder (X : Type u) {Y : Type v}
    [TopologicalSpace Y] {B₀ : Set (Set Y)} (hB₀ : IsTopologicalBasis B₀) :
    IsTopologicalBasis (Set.range (listPiCylinder (X := X) (Y := Y) (B₀ := B₀))) := by
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨l, rfl⟩
    exact isOpen_listPiCylinder hB₀ l
  · intro z₀ W hz₀W hWopen
    obtain ⟨I, U, hU, hsub⟩ := isOpen_pi_iff.mp hWopen z₀ hz₀W
    choose b hbB hzb hbsub using fun s : ↥I ↦
      hB₀.exists_subset_of_mem_open (hU s.1 s.2).2 (hU s.1 s.2).1
    let l : List (X × ↥B₀) := I.attach.toList.map fun s ↦ (s.1, ⟨b s, hbB s⟩)
    refine ⟨listPiCylinder l, Set.mem_range_self l, ?_, ?_⟩
    · intro p hp
      rcases List.mem_map.mp hp with ⟨s, -, rfl⟩
      exact hzb s
    · intro z hz
      refine hsub fun s hsI ↦ ?_
      let sSub : ↥I := ⟨s, Finset.mem_coe.mp hsI⟩
      have hmem_l : (s, (⟨b sSub, hbB sSub⟩ : ↥B₀)) ∈ l :=
        List.mem_map.mpr ⟨sSub, Finset.mem_toList.mpr (Finset.mem_attach I sSub), rfl⟩
      exact hbsub sSub (hz _ hmem_l)

/-- For any index type $X$ (`Type u`) and second-countable topological space $Y$ (`Type v`), the
topological weight of the function space $X \to Y$ satisfies
$w(X \to Y) \le \max(\aleph_0, \mathrm{lift}\,\#X)$. -/
theorem topologicalWeight_pi_le_max_aleph0 (X : Type u) (Y : Type v) [TopologicalSpace Y]
    [SecondCountableTopology Y] :
    topologicalWeight (X → Y) ≤ max Cardinal.aleph0 (Cardinal.lift.{v} #X) := by
  obtain ⟨B₀, hB₀cnt, -, hB₀basis⟩ := exists_countable_basis Y
  have : Countable ↥B₀ := hB₀cnt.to_subtype
  have hB₀card : Cardinal.lift.{u} #↥B₀ ≤ Cardinal.aleph0 :=
    Cardinal.lift_le_aleph0.mpr Cardinal.mk_le_aleph0
  have hbasis : IsTopologicalBasis (Set.range (listPiCylinder (X := X) (Y := Y) (B₀ := B₀))) :=
    isTopologicalBasis_range_listPiCylinder X hB₀basis
  have hle₁ : topologicalWeight (X → Y) ≤ #(List (X × ↥B₀)) :=
    (topologicalWeight_le_card_of_isTopologicalBasis hbasis).trans Cardinal.mk_range_le
  have hle₂ : #(List (X × ↥B₀)) ≤ max Cardinal.aleph0 #(X × ↥B₀) :=
    Cardinal.mk_list_le_max (X × ↥B₀)
  let μ : Cardinal.{max u v} := max Cardinal.aleph0 (Cardinal.lift.{v} #X)
  have hμ_inf : Cardinal.aleph0 ≤ μ := le_max_left _ _
  have hprod : #(X × ↥B₀) ≤ μ := by
    rw [Cardinal.mk_prod]
    calc
      Cardinal.lift.{v} #X * Cardinal.lift.{u} #↥B₀
          ≤ μ * Cardinal.aleph0 := mul_le_mul' (le_max_right _ _) hB₀card
      _ = μ := Cardinal.mul_eq_left hμ_inf hμ_inf Cardinal.aleph0_ne_zero
  exact hle₁.trans (hle₂.trans (max_le hμ_inf hprod))

/-- Closed-subspace monotonicity of `TopologicalSpace.lindelofDegree`: for every closed subset
$F \subseteq X$, $l(F) \le l(X)$. -/
theorem lindelofDegree_isClosed_le {X : Type u} [TopologicalSpace X] {F : Set X}
    (hF : IsClosed F) : lindelofDegree ↥F ≤ lindelofDegree X := by
  rcases F.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  · rw [lindelofDegree_le_iff]
    intro 𝒰 h𝒰
    choose W hWo hWpre using fun U : ↥𝒰 ↦ isOpen_induced_iff.mp (h𝒰.isOpen U.2)
    let G : ↥𝒰 → Set X := fun U ↦ W U ∪ Fᶜ
    obtain ⟨U₀, hU₀𝒰, hx₀U₀⟩ := h𝒰.exists_mem ⟨x₀, hx₀⟩
    have hGcov : (Set.range G).IsOpenCover := by
      refine ⟨by rintro _ ⟨U, rfl⟩; exact (hWo U).union hF.isOpen_compl, ?_⟩
      ext x
      simp only [Set.mem_sUnion, Set.mem_range, exists_exists_eq_and, Set.mem_univ, iff_true]
      by_cases hxF : x ∈ F
      · obtain ⟨U, hU𝒰, hxU⟩ := h𝒰.exists_mem ⟨x, hxF⟩
        have hpre : Subtype.val ⁻¹' W ⟨U, hU𝒰⟩ = U := hWpre ⟨U, hU𝒰⟩
        have hxW : x ∈ W ⟨U, hU𝒰⟩ := by
          change (⟨x, hxF⟩ : ↥F) ∈ Subtype.val ⁻¹' W ⟨U, hU𝒰⟩
          rw [hpre]
          exact hxU
        exact ⟨⟨U, hU𝒰⟩, Or.inl hxW⟩
      · exact ⟨⟨U₀, hU₀𝒰⟩, Or.inr hxF⟩
    obtain ⟨𝒱X, h𝒱Xsub, h𝒱Xcard, h𝒱Xuniv⟩ := lindelofDegree_spec hGcov
    choose idx hidx using fun V : ↥𝒱X ↦ h𝒱Xsub V.2
    refine ⟨Set.range fun V : ↥𝒱X ↦ (idx V).1,
      by rintro _ ⟨V, rfl⟩; exact (idx V).2,
      Cardinal.mk_range_le.trans h𝒱Xcard, ?_⟩
    ext y
    simp only [Set.mem_sUnion, Set.mem_range, exists_exists_eq_and, Set.mem_univ, iff_true]
    obtain ⟨V, hV𝒱, hyV⟩ := Set.mem_sUnion.mp (h𝒱Xuniv.symm ▸ Set.mem_univ y.1)
    have hyG : y.1 ∈ G (idx ⟨V, hV𝒱⟩) := (hidx ⟨V, hV𝒱⟩).symm ▸ hyV
    rcases hyG with hyW | hyFc
    · have hpre : Subtype.val ⁻¹' W (idx ⟨V, hV𝒱⟩) = (idx ⟨V, hV𝒱⟩).1 := hWpre (idx ⟨V, hV𝒱⟩)
      refine ⟨⟨V, hV𝒱⟩, ?_⟩
      rw [← hpre]
      exact hyW
    · exact False.elim (hyFc y.2)

/-- Monotonicity of `TopologicalSpace.lindelofDegree` under continuous surjections across
universes: if $f : X \to Y$ is continuous and surjective, then $l(Y) \le l(X)$ after cardinal
lift. -/
theorem lindelofDegree_le_of_continuous_surjective {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hc : Continuous f) (hs : Function.Surjective f) :
    Cardinal.lift.{u} (lindelofDegree Y) ≤ Cardinal.lift.{v} (lindelofDegree X) := by
  by_contra! hlt
  obtain ⟨κ, hκlt, hκeq⟩ := Cardinal.lt_lift_iff.mp hlt
  refine not_le_of_gt hκlt (lindelofDegree_le_iff.mpr fun 𝒰 h𝒰 ↦ ?_)
  obtain ⟨𝒱', h𝒱'sub, h𝒱'card, h𝒱'univ⟩ := lindelofDegree_spec (h𝒰.preimage hc)
  choose g hg𝒰 hgeq using fun V : ↥𝒱' ↦ h𝒱'sub V.2
  have hcard : #(Set.range g) ≤ κ := Cardinal.lift_le.{u}.mp <|
    (Cardinal.mk_range_le_lift (f := g)).trans
      ((Cardinal.lift_le.{v}.mpr h𝒱'card).trans_eq hκeq.symm)
  refine ⟨Set.range g, by rintro _ ⟨V, rfl⟩; exact hg𝒰 V, hcard, ?_⟩
  ext y
  simp only [Set.mem_sUnion, Set.mem_range, exists_exists_eq_and, Set.mem_univ, iff_true]
  obtain ⟨x, rfl⟩ := hs y
  obtain ⟨V, hV, hxV⟩ := Set.mem_sUnion.mp (h𝒱'univ.symm ▸ Set.mem_univ x)
  have hpre : f ⁻¹' g ⟨V, hV⟩ = V := hgeq ⟨V, hV⟩
  refine ⟨⟨V, hV⟩, ?_⟩
  change x ∈ f ⁻¹' g ⟨V, hV⟩
  rw [hpre]
  exact hxV

end TopologicalSpace

open TopologicalSpace

namespace Homeomorph

/-- Universe-polymorphic homeomorphism invariance of `TopologicalSpace.lindelofDegree`. -/
theorem lindelofDegree_lift_eq {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) :
    Cardinal.lift.{v} (lindelofDegree X) = Cardinal.lift.{u} (lindelofDegree Y) :=
  le_antisymm
    (lindelofDegree_le_of_continuous_surjective e.symm.continuous e.symm.surjective)
    (lindelofDegree_le_of_continuous_surjective e.continuous e.surjective)

end Homeomorph

private noncomputable def isEmbeddingSubtypeHomeomorphLift {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : IsEmbedding f) (S : Set X) :
    ↥S ≃ₜ ↥(f '' S) :=
  (hf.comp IsEmbedding.subtypeVal).toHomeomorph.trans (Homeomorph.setCongr (by ext y; simp))

private lemma topologicalDensity_lift_le_of_homeomorph {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    Cardinal.lift.{u} (topologicalDensity Y) ≤ Cardinal.lift.{v} (topologicalDensity X) := by
  obtain ⟨D, hDdense, hDcard⟩ := exists_dense_card_eq_topologicalDensity X
  have himg : Dense (e '' D) := e.surjective.denseRange.dense_image e.continuous hDdense
  calc
    Cardinal.lift.{u} (topologicalDensity Y)
        ≤ Cardinal.lift.{u} #(e '' D) :=
          Cardinal.lift_le.mpr (topologicalDensity_le_card_of_dense himg)
    _ = Cardinal.lift.{v} #D := Cardinal.mk_image_eq_lift e D e.injective
    _ = Cardinal.lift.{v} (topologicalDensity X) := congrArg _ hDcard

namespace Topology.IsEmbedding

/-- Universe-polymorphic embedding monotonicity of `TopologicalSpace.topologicalSpread`. -/
theorem topologicalSpread_lift_le {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : IsEmbedding f) :
    Cardinal.lift.{v} (topologicalSpread X) ≤ Cardinal.lift.{u} (topologicalSpread Y) := by
  by_contra! hlt
  obtain ⟨κ, hκlt, hκeq⟩ := Cardinal.lt_lift_iff.mp hlt
  refine not_le_of_gt hκlt (topologicalSpread_le_iff.mpr fun S hS ↦ ?_)
  let e := isEmbeddingSubtypeHomeomorphLift hf S
  have hdisc : DiscreteTopology ↥(f '' S) := e.discreteTopology_iff.mp hS
  refine Cardinal.lift_le.{v}.mp ?_
  calc
    Cardinal.lift.{v} #S = Cardinal.lift.{u} #(f '' S) := Cardinal.lift_mk_eq'.mpr ⟨e.toEquiv⟩
    _ ≤ Cardinal.lift.{u} (topologicalSpread Y) :=
      Cardinal.lift_le.mpr (card_le_topologicalSpread_of_discreteTopology hdisc)
    _ = Cardinal.lift.{v} κ := hκeq.symm

/-- Universe-polymorphic embedding monotonicity of `TopologicalSpace.hereditaryDensity`. -/
theorem hereditaryDensity_lift_le {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : IsEmbedding f) :
    Cardinal.lift.{v} (hereditaryDensity X) ≤ Cardinal.lift.{u} (hereditaryDensity Y) := by
  by_contra! hlt
  obtain ⟨κ, hκlt, hκeq⟩ := Cardinal.lt_lift_iff.mp hlt
  refine not_le_of_gt hκlt (hereditaryDensity_le_iff.mpr fun S ↦ Cardinal.lift_le.{v}.mp ?_)
  calc
    Cardinal.lift.{v} (topologicalDensity ↥S)
        ≤ Cardinal.lift.{u} (topologicalDensity ↥(f '' S)) :=
          topologicalDensity_lift_le_of_homeomorph (isEmbeddingSubtypeHomeomorphLift hf S).symm
    _ ≤ Cardinal.lift.{u} (hereditaryDensity Y) :=
      Cardinal.lift_le.mpr (topologicalDensity_subtype_le_hereditaryDensity (f '' S))
    _ = Cardinal.lift.{v} κ := hκeq.symm

/-- Universe-polymorphic embedding monotonicity of `TopologicalSpace.hereditaryLindelofDegree`. -/
theorem hereditaryLindelofDegree_lift_le {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : IsEmbedding f) :
    Cardinal.lift.{v} (hereditaryLindelofDegree X) ≤
      Cardinal.lift.{u} (hereditaryLindelofDegree Y) := by
  by_contra! hlt
  obtain ⟨κ, hκlt, hκeq⟩ := Cardinal.lt_lift_iff.mp hlt
  refine not_le_of_gt hκlt (hereditaryLindelofDegree_le_iff.mpr fun S ↦ Cardinal.lift_le.{v}.mp ?_)
  calc
    Cardinal.lift.{v} (lindelofDegree ↥S)
        = Cardinal.lift.{u} (lindelofDegree ↥(f '' S)) :=
          (isEmbeddingSubtypeHomeomorphLift hf S).lindelofDegree_lift_eq
    _ ≤ Cardinal.lift.{u} (hereditaryLindelofDegree Y) :=
      Cardinal.lift_le.mpr (lindelofDegree_subtype_le_hereditaryLindelofDegree (f '' S))
    _ = Cardinal.lift.{v} κ := hκeq.symm

end Topology.IsEmbedding

namespace Homeomorph

private lemma spaceCharacter_lift_le_of_homeomorph {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) :
    Cardinal.lift.{u} (spaceCharacter Y) ≤ Cardinal.lift.{v} (spaceCharacter X) := by
  rw [spaceCharacter_def Y, Cardinal.lift_iSup (bddAbove_range_pointCharacter Y)]
  refine ciSup_le' fun y ↦ ?_
  obtain ⟨ℬ, ⟨hsub, hbase⟩, hcard⟩ := exists_eq_pointCharacter (e.symm y)
  let ℬ' : Set (Set Y) := (Set.image e) '' ℬ
  have hsub' : ℬ' ⊆ openNhds y := by
    rintro _ ⟨B, hB, rfl⟩
    exact ⟨e.isOpenMap B (hsub hB).1, ⟨e.symm y, (hsub hB).2, e.apply_symm_apply y⟩⟩
  have hbase' : ∀ V ∈ openNhds y, ∃ B' ∈ ℬ', B' ⊆ V := by
    rintro V ⟨hVo, hyV⟩
    obtain ⟨B, hB, hBV⟩ := hbase (e ⁻¹' V) ⟨hVo.preimage e.continuous, by simpa using hyV⟩
    exact ⟨e '' B, Set.mem_image_of_mem _ hB, Set.image_subset_iff.mpr hBV⟩
  calc
    Cardinal.lift.{u} (pointCharacter y)
        ≤ Cardinal.lift.{u} #ℬ' := Cardinal.lift_le.mpr (pointCharacter_le_of_isBase hsub' hbase')
    _ = Cardinal.lift.{v} #ℬ :=
      Cardinal.mk_image_eq_lift (Set.image e) ℬ e.injective.image_injective
    _ = Cardinal.lift.{v} (pointCharacter (e.symm y)) := congrArg _ hcard
    _ ≤ Cardinal.lift.{v} (spaceCharacter X) :=
      Cardinal.lift_le.mpr (pointCharacter_le_spaceCharacter (e.symm y))

/-- Universe-polymorphic homeomorphism invariance of `TopologicalSpace.spaceCharacter`. -/
theorem spaceCharacter_lift_eq {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) :
    Cardinal.lift.{v} (spaceCharacter X) = Cardinal.lift.{u} (spaceCharacter Y) :=
  le_antisymm (spaceCharacter_lift_le_of_homeomorph e.symm)
    (spaceCharacter_lift_le_of_homeomorph e)

private lemma spacePseudocharacter_lift_le_of_homeomorph {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    Cardinal.lift.{u} (spacePseudocharacter Y) ≤ Cardinal.lift.{v} (spacePseudocharacter X) := by
  rw [spacePseudocharacter_def Y, Cardinal.lift_iSup (bddAbove_range_pointPseudocharacter Y)]
  refine ciSup_le' fun y ↦ ?_
  obtain ⟨𝒰, ⟨hsub, hinter⟩, hcard⟩ := csInf_mem (nonempty_pointPseudocharacter_set (e.symm y))
  let 𝒰' : Set (Set Y) := (Set.image e) '' 𝒰
  have hsub' : 𝒰' ⊆ openNhds y := by
    rintro _ ⟨U, hU, rfl⟩
    exact ⟨e.isOpenMap U (hsub hU).1, ⟨e.symm y, (hsub hU).2, e.apply_symm_apply y⟩⟩
  have hinter' : (⋂ V ∈ 𝒰', V) = ⋂ V ∈ openNhds y, V := by
    refine Set.Subset.antisymm (fun z hz ↦ ?_) (Set.biInter_subset_biInter_left hsub')
    simp only [Set.mem_iInter] at hz ⊢
    intro V ⟨hVo, hyV⟩
    have hxinter : e.symm z ∈ ⋂ U ∈ 𝒰, U := by
      simp only [Set.mem_iInter]
      intro U hU
      obtain ⟨x', hx'U, hzx'⟩ := hz (e '' U) ⟨U, hU, rfl⟩
      exact (e.symm_apply_eq.mpr hzx'.symm) ▸ hx'U
    rw [hinter] at hxinter
    have hmem : e.symm z ∈ e ⁻¹' V :=
      Set.mem_iInter₂.mp hxinter (e ⁻¹' V) ⟨hVo.preimage e.continuous, by simpa using hyV⟩
    simpa using hmem
  have hle : pointPseudocharacter y ≤ #𝒰' :=
    csInf_le (bddBelow_pointPseudocharacter_set y) ⟨𝒰', ⟨hsub', hinter'⟩, rfl⟩
  calc
    Cardinal.lift.{u} (pointPseudocharacter y)
        ≤ Cardinal.lift.{u} #𝒰' := Cardinal.lift_le.mpr hle
    _ = Cardinal.lift.{v} #𝒰 :=
      Cardinal.mk_image_eq_lift (Set.image e) 𝒰 e.injective.image_injective
    _ = Cardinal.lift.{v} (pointPseudocharacter (e.symm y)) := congrArg _ hcard
    _ ≤ Cardinal.lift.{v} (spacePseudocharacter X) :=
      Cardinal.lift_le.mpr (pointPseudocharacter_le_spacePseudocharacter (e.symm y))

/-- Universe-polymorphic homeomorphism invariance of `TopologicalSpace.spacePseudocharacter`. -/
theorem spacePseudocharacter_lift_eq {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    Cardinal.lift.{v} (spacePseudocharacter X) = Cardinal.lift.{u} (spacePseudocharacter Y) :=
  le_antisymm (spacePseudocharacter_lift_le_of_homeomorph e.symm)
    (spacePseudocharacter_lift_le_of_homeomorph e)

/-- Homeomorphic topological spaces in the same universe have equal pseudocharacter. -/
theorem spacePseudocharacter_eq {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) : spacePseudocharacter X = spacePseudocharacter Y := by
  simpa using e.spacePseudocharacter_lift_eq

private lemma topologicalTightness_lift_le_of_homeomorph {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    Cardinal.lift.{u} (topologicalTightness Y) ≤ Cardinal.lift.{v} (topologicalTightness X) := by
  by_contra! hlt
  obtain ⟨κ, hκlt, hκeq⟩ := Cardinal.lt_lift_iff.mp hlt
  refine not_le_of_gt hκlt (topologicalTightness_le_iff.mpr fun A y hy ↦ ?_)
  have hx : e.symm y ∈ closure (e.symm '' A) := by
    rw [← e.symm.image_closure A]
    exact Set.mem_image_of_mem _ hy
  obtain ⟨B, hBA, hBcard, hxB⟩ := (topologicalTightness_le_iff.mp le_rfl) hx
  have hcard : #(e '' B) ≤ κ := Cardinal.lift_le.{u}.mp <|
    (Cardinal.mk_image_eq_lift e B e.injective).trans_le
      ((Cardinal.lift_le.{v}.mpr hBcard).trans_eq hκeq.symm)
  refine ⟨e '' B, ?_, hcard, ?_⟩
  · exact (Set.image_mono hBA).trans (by rw [← Set.image_comp, e.self_comp_symm, Set.image_id])
  · rw [← e.image_closure B]
    exact ⟨e.symm y, hxB, e.apply_symm_apply y⟩

/-- Universe-polymorphic homeomorphism invariance of `TopologicalSpace.topologicalTightness`. -/
theorem topologicalTightness_lift_eq {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    Cardinal.lift.{v} (topologicalTightness X) = Cardinal.lift.{u} (topologicalTightness Y) :=
  le_antisymm (topologicalTightness_lift_le_of_homeomorph e.symm)
    (topologicalTightness_lift_le_of_homeomorph e)

/-- Homeomorphic topological spaces in the same universe have equal tightness. -/
theorem topologicalTightness_eq {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) : topologicalTightness X = topologicalTightness Y := by
  simpa using e.topologicalTightness_lift_eq

private lemma cellularity_lift_le_of_homeomorph {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) :
    Cardinal.lift.{v} (cellularity X) ≤ Cardinal.lift.{u} (cellularity Y) := by
  by_contra! hlt
  obtain ⟨κ, hκlt, hκeq⟩ := Cardinal.lt_lift_iff.mp hlt
  refine not_le_of_gt hκlt ?_
  rw [cellularity_def X]
  refine csSup_le (nonempty_cellularity_set X) ?_
  rintro _ ⟨C, hC, rfl⟩
  refine Cardinal.lift_le.{v}.mp ?_
  calc
    Cardinal.lift.{v} #C
        = Cardinal.lift.{u} #((Set.image e) '' C) :=
          (Cardinal.mk_image_eq_lift (Set.image e) C e.injective.image_injective).symm
    _ ≤ Cardinal.lift.{u} (cellularity Y) :=
      Cardinal.lift_le.mpr (card_le_cellularity_of_isCellularFamily (e.isCellularFamily_image hC))
    _ = Cardinal.lift.{v} κ := hκeq.symm

/-- Universe-polymorphic homeomorphism invariance of `TopologicalSpace.cellularity`. -/
theorem cellularity_lift_eq {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) :
    Cardinal.lift.{v} (cellularity X) = Cardinal.lift.{u} (cellularity Y) :=
  le_antisymm (cellularity_lift_le_of_homeomorph e) (cellularity_lift_le_of_homeomorph e.symm)

/-- Universe-polymorphic homeomorphism invariance of `TopologicalSpace.topologicalSpread`. -/
theorem topologicalSpread_lift_eq {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) :
    Cardinal.lift.{v} (topologicalSpread X) = Cardinal.lift.{u} (topologicalSpread Y) :=
  le_antisymm e.isEmbedding.topologicalSpread_lift_le e.symm.isEmbedding.topologicalSpread_lift_le

/-- Universe-polymorphic homeomorphism invariance of `TopologicalSpace.hereditaryDensity`. -/
theorem hereditaryDensity_lift_eq {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) :
    Cardinal.lift.{v} (hereditaryDensity X) = Cardinal.lift.{u} (hereditaryDensity Y) :=
  le_antisymm e.isEmbedding.hereditaryDensity_lift_le e.symm.isEmbedding.hereditaryDensity_lift_le

/-- Universe-polymorphic homeomorphism invariance of
`TopologicalSpace.hereditaryLindelofDegree`. -/
theorem hereditaryLindelofDegree_lift_eq {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    Cardinal.lift.{v} (hereditaryLindelofDegree X) =
      Cardinal.lift.{u} (hereditaryLindelofDegree Y) :=
  le_antisymm e.isEmbedding.hereditaryLindelofDegree_lift_le
    e.symm.isEmbedding.hereditaryLindelofDegree_lift_le

end Homeomorph

end CardinalBridges

/-! ### 4. Sorgenfrey line Lindelöf properties -/

namespace TopologicalSpace

namespace SorgenfreyLine

/-- The Sorgenfrey line $\mathbb{R}_\ell$ is a Lindelöf space: for any open cover by half-open
intervals $[x, b_x)$, the Euclidean open interiors $(x, b_x)$ admit a countable subcover in
$\mathbb{R}$, and the remaining uncovered left endpoints inject into $\mathbb{Q}$. -/
instance lindelofSpace : LindelofSpace SorgenfreyLine := by
  refine isLindelof_univ_iff.mp <| isLindelof_of_countable_subcover fun {ι} U hUo hUcov ↦ ?_
  have hex : ∀ x : SorgenfreyLine, ∃ (i : ι) (b : SorgenfreyLine),
      x < b ∧ Set.Ico x b ⊆ U i := fun x ↦ by
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (hUcov (Set.mem_univ x))
    obtain ⟨b, hxb, hsub⟩ := isOpen_iff_forall_exists_Ico.mp (hUo i) x hxi
    exact ⟨i, b, hxb, hsub⟩
  choose idx b hxb hsub using hex
  obtain ⟨C₁, hC₁cnt, hC₁eq⟩ :=
    eq_open_union_countable (fun x : SorgenfreyLine ↦ Set.Ioo x.toReal (b x).toReal)
      fun _ ↦ isOpen_Ioo
  let E : Set SorgenfreyLine :=
    {y : SorgenfreyLine | y.toReal ∉ ⋃ x : SorgenfreyLine, Set.Ioo x.toReal (b x).toReal}
  choose q hqy hqb using fun y : ↥E ↦ exists_rat_btwn (toReal_lt_toReal.mpr (hxb y.1))
  have hqinj : Function.Injective q := by
    intro y₁ y₂ heq
    by_contra hne
    have hlt_or_gt : y₁.1 < y₂.1 ∨ y₂.1 < y₁.1 :=
      lt_or_gt_of_ne fun h ↦ hne (Subtype.ext h)
    rcases hlt_or_gt with h12 | h21
    · have hnot : y₂.1.toReal ∉ Set.Ioo y₁.1.toReal (b y₁.1).toReal :=
        fun hm ↦ y₂.2 (Set.mem_iUnion.mpr ⟨y₁.1, hm⟩)
      have hle : (b y₁.1).toReal ≤ y₂.1.toReal :=
        not_lt.mp fun hlt ↦ hnot ⟨toReal_lt_toReal.mpr h12, hlt⟩
      have hq1 : (q y₁ : ℝ) < (b y₁.1).toReal := hqb y₁
      have hq2 : y₂.1.toReal < (q y₂ : ℝ) := hqy y₂
      have hqq : (q y₁ : ℝ) = (q y₂ : ℝ) := congrArg (fun r : ℚ ↦ (r : ℝ)) heq
      linarith
    · have hnot : y₁.1.toReal ∉ Set.Ioo y₂.1.toReal (b y₂.1).toReal :=
        fun hm ↦ y₁.2 (Set.mem_iUnion.mpr ⟨y₂.1, hm⟩)
      have hle : (b y₂.1).toReal ≤ y₁.1.toReal :=
        not_lt.mp fun hlt ↦ hnot ⟨toReal_lt_toReal.mpr h21, hlt⟩
      have hq2 : (q y₂ : ℝ) < (b y₂.1).toReal := hqb y₂
      have hq1 : y₁.1.toReal < (q y₁ : ℝ) := hqy y₁
      have hqq : (q y₁ : ℝ) = (q y₂ : ℝ) := congrArg (fun r : ℚ ↦ (r : ℝ)) heq
      linarith
  have hEcnt : E.Countable := Set.countable_coe_iff.mp hqinj.countable
  refine ⟨idx '' (C₁ ∪ E), (hC₁cnt.union hEcnt).image idx, fun y _ ↦ ?_⟩
  by_cases hyE : y ∈ E
  · exact Set.mem_iUnion₂.mpr
      ⟨idx y, ⟨y, Or.inr hyE, rfl⟩, hsub y (Set.left_mem_Ico.mpr (hxb y))⟩
  · have hyG : y.toReal ∈ ⋃ x ∈ C₁, Set.Ioo x.toReal (b x).toReal := by
      rw [hC₁eq]
      exact not_not.mp hyE
    obtain ⟨x, hxC₁, hxy, hyb⟩ := Set.mem_iUnion₂.mp hyG
    exact Set.mem_iUnion₂.mpr
      ⟨idx x, ⟨x, Or.inl hxC₁, rfl⟩, hsub x ⟨(toReal_lt_toReal.mp hxy).le, toReal_lt_toReal.mp hyb⟩⟩

/-- The Lindelöf degree of the Sorgenfrey line equals $\aleph_0$. -/
theorem lindelofDegree_eq : lindelofDegree SorgenfreyLine = Cardinal.aleph0 := by
  refine le_antisymm (lindelofSpace_iff_lindelofDegree_le_aleph0.mp inferInstance) ?_
  let f : ℤ → Set SorgenfreyLine := fun m ↦ Set.Ico (ofReal m) (ofReal ((m : ℝ) + 1))
  have hcov : (Set.range f).IsOpenCover := by
    refine ⟨by rintro _ ⟨m, rfl⟩; exact isOpen_Ico _ _, ?_⟩
    ext x
    simp only [Set.mem_sUnion, Set.mem_range, exists_exists_eq_and, Set.mem_univ, iff_true]
    exact ⟨⌊x.toReal⌋, toReal_le_toReal.mp (Int.floor_le x.toReal),
      toReal_lt_toReal.mp (Int.lt_floor_add_one x.toReal)⟩
  obtain ⟨𝒱, h𝒱sub, h𝒱card, h𝒱univ⟩ := lindelofDegree_spec hcov
  have hmem : ∀ m : ℤ, f m ∈ 𝒱 := fun m ↦ by
    obtain ⟨V, hV𝒱, hmV⟩ := Set.mem_sUnion.mp (h𝒱univ.symm ▸ Set.mem_univ (ofReal m))
    obtain ⟨k, rfl⟩ := h𝒱sub hV𝒱
    have hk1 : (k : ℝ) ≤ (m : ℝ) := ofReal_le_ofReal.mp hmV.1
    have hk2 : (m : ℝ) < (k : ℝ) + 1 := ofReal_lt_ofReal.mp hmV.2
    have hkm : k = m := by
      have h1 : k ≤ m := Int.cast_le.mp hk1
      have h2 : m < k + 1 := by exact_mod_cast hk2
      omega
    exact hkm ▸ hV𝒱
  have hinj : Function.Injective (fun m : ℤ ↦ (⟨f m, hmem m⟩ : ↥𝒱)) := by
    intro m₁ m₂ heq
    have hfeq : f m₁ = f m₂ := congrArg Subtype.val heq
    have hm : ofReal m₁ ∈ f m₂ := by
      have hmem₁ : ofReal m₁ ∈ f m₁ := ⟨le_rfl, ofReal_lt_ofReal.mpr (by linarith)⟩
      exact hfeq ▸ hmem₁
    have h1 : m₂ ≤ m₁ := Int.cast_le.mp (ofReal_le_ofReal.mp hm.1)
    have h2 : m₁ < m₂ + 1 := by exact_mod_cast (ofReal_lt_ofReal.mp hm.2)
    omega
  simpa [Cardinal.mk_int] using (Cardinal.mk_le_of_injective hinj).trans h𝒱card

/-- The Sorgenfrey plane $\mathbb{R}_\ell \times \mathbb{R}_\ell$ is not a Lindelöf space, since
its anti-diagonal $\{(x, y) \mid x + y = 0\}$ is an uncountable closed discrete subspace. -/
theorem not_lindelofSpace_prod_self : ¬ LindelofSpace (SorgenfreyLine × SorgenfreyLine) := by
  intro hL
  let A : Set (SorgenfreyLine × SorgenfreyLine) :=
    {p : SorgenfreyLine × SorgenfreyLine | p.1 + p.2 = 0}
  have hA_closed : IsClosed A :=
    isClosed_singleton.preimage (continuous_fst.add continuous_snd)
  have hA_disc : DiscreteTopology ↥A := by
    rw [discreteTopology_subtype_iff_exists_isOpen]
    rintro ⟨⟨x, y⟩, hxy⟩
    have hxlt : x < x + ofReal 1 := by
      rw [← toReal_lt_toReal, toReal_add, toReal_ofReal]; linarith
    have hylt : y < y + ofReal 1 := by
      rw [← toReal_lt_toReal, toReal_add, toReal_ofReal]; linarith
    refine ⟨Set.Ico x (x + ofReal 1) ×ˢ Set.Ico y (y + ofReal 1),
      (isOpen_Ico _ _).prod (isOpen_Ico _ _),
      ⟨Set.left_mem_Ico.mpr hxlt, Set.left_mem_Ico.mpr hylt⟩, ?_⟩
    rintro ⟨x', y'⟩ ⟨⟨hx', hy'⟩, hx'y'⟩
    have hsum1 : x.toReal + y.toReal = 0 := by
      simpa [A] using congrArg toReal hxy
    have hsum2 : x'.toReal + y'.toReal = 0 := by
      simpa [A] using congrArg toReal hx'y'
    have hle1 : x.toReal ≤ x'.toReal := hx'.1
    have hle2 : y.toReal ≤ y'.toReal := hy'.1
    exact Prod.ext (SorgenfreyLine.ext (by linarith)) (SorgenfreyLine.ext (by linarith))
  have hA_cnt : A.Countable := hA_closed.isLindelof.countable hA_disc
  have : Countable ↥A := hA_cnt.to_subtype
  let φ : ℝ → ↥A := fun r ↦ ⟨(ofReal r, ofReal (-r)), by simp [A]⟩
  have hφinj : Function.Injective φ := fun r₁ r₂ h ↦
    ofReal_injective (congrArg (fun z : ↥A ↦ z.1.1) h)
  exact not_countable_iff.mpr (inferInstance : Uncountable ℝ) hφinj.countable

/-- The Lindelöf degree of the Sorgenfrey plane $\mathbb{R}_\ell \times \mathbb{R}_\ell$ is
strictly uncountable: $\aleph_0 < l(\mathbb{R}_\ell \times \mathbb{R}_\ell)$. -/
theorem aleph0_lt_lindelofDegree_prod_self :
    Cardinal.aleph0 < lindelofDegree (SorgenfreyLine × SorgenfreyLine) :=
  lt_of_not_ge (mt lindelofSpace_iff_lindelofDegree_le_aleph0.mpr not_lindelofSpace_prod_self)

end SorgenfreyLine

/-! ### 5. Concrete witnesses on $\mathbb{R}$ -/

section RealWitnesses

/-- The weak Lindelöf degree of the Euclidean real line $\mathbb{R}$ equals $\aleph_0$. -/
theorem weakLindelofDegree_real : weakLindelofDegree ℝ = Cardinal.aleph0 := by
  refine le_antisymm (isWeaklyLindelof_iff.mp LindelofSpace.isWeaklyLindelof) ?_
  by_contra! hlt
  let f : ℕ → Set ℝ := fun k ↦ Set.Ioo (-(k : ℝ) - 1) ((k : ℝ) + 1)
  have hcov : (Set.range f).IsOpenCover := by
    refine ⟨by rintro _ ⟨k, rfl⟩; exact isOpen_Ioo, ?_⟩
    ext x
    simp only [Set.mem_sUnion, Set.mem_range, exists_exists_eq_and, Set.mem_univ, iff_true]
    obtain ⟨k, hk⟩ := exists_nat_gt |x|
    refine ⟨k, ?_⟩
    rw [abs_lt] at hk
    exact ⟨by linarith, by linarith⟩
  obtain ⟨𝒱, h𝒱sub, h𝒱card, h𝒱dense⟩ := weakLindelofDegree_spec hcov
  have h𝒱fin : 𝒱.Finite := Cardinal.lt_aleph0_iff_set_finite.mp (h𝒱card.trans_lt hlt)
  choose idx hidx using fun V : ↥𝒱 ↦ h𝒱sub V.2
  let M : ℕ := h𝒱fin.toFinset.attach.sup (fun p ↦ idx ⟨p.1, h𝒱fin.mem_toFinset.mp p.2⟩)
  have hopen : IsOpen (Set.Ioo ((M : ℝ) + 1) ((M : ℝ) + 2)) := isOpen_Ioo
  have hne : (Set.Ioo ((M : ℝ) + 1) ((M : ℝ) + 2)).Nonempty :=
    ⟨(M : ℝ) + 3 / 2, by linarith, by linarith⟩
  obtain ⟨x, hxIoo, hxV⟩ := h𝒱dense.inter_open_nonempty _ hopen hne
  obtain ⟨V, hV𝒱, hxmem⟩ := Set.mem_sUnion.mp hxV
  have hxidx : x ∈ f (idx ⟨V, hV𝒱⟩) := (hidx ⟨V, hV𝒱⟩).symm ▸ hxmem
  have hleM : idx ⟨V, hV𝒱⟩ ≤ M := by
    have hmemF : V ∈ h𝒱fin.toFinset := h𝒱fin.mem_toFinset.mpr hV𝒱
    exact Finset.le_sup (f := fun p : {W // W ∈ h𝒱fin.toFinset} ↦
      idx ⟨p.1, h𝒱fin.mem_toFinset.mp p.2⟩) (Finset.mem_attach _ ⟨V, hmemF⟩)
  have hleR : (idx ⟨V, hV𝒱⟩ : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hleM
  have hlt1 : x < (idx ⟨V, hV𝒱⟩ : ℝ) + 1 := hxidx.2
  have hgt1 : (M : ℝ) + 1 < x := hxIoo.1
  linarith

/-- The density tightness of the Euclidean real line $\mathbb{R}$ equals $\aleph_0$. -/
theorem densityTightness_real : densityTightness ℝ = Cardinal.aleph0 := by
  refine le_antisymm (densityTightness_le_aleph0_of_firstCountableTopology ℝ) ?_
  by_contra! hlt
  have hD : Dense ({(0 : ℝ)}ᶜ : Set ℝ) := by
    rw [dense_iff_inter_open]
    rintro U hUo ⟨x, hxU⟩
    by_cases hx0 : x = 0
    · subst hx0
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo 0 hxU
      refine ⟨ε / 2, hball ?_, Set.mem_compl_singleton_iff.mpr (by linarith)⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
      linarith
    · exact ⟨x, hxU, hx0⟩
  obtain ⟨B, hBD, hBcard, h0B⟩ := isKappaDense_iff_forall.mp (densityTightness_spec hD) 0
  have hBfin : B.Finite := Cardinal.lt_aleph0_iff_set_finite.mp (hBcard.trans_lt hlt)
  rw [hBfin.isClosed.closure_eq] at h0B
  exact hBD h0B rfl

end RealWitnesses

end TopologicalSpace
