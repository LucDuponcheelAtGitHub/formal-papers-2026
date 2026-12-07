module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sigurd Gaukstad, Melvin Vaupel, Valdemar
   Kargård Olsen, Erik Hermansen, Benjamin Dunn, "Learning Coherent Representations: A
   Topological Approach to Interpretability", arXiv:2606.02841 (v1),
   https://arxiv.org/abs/2606.02841v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02841.Defs
public import PaperLib.AlgebraicTopology.SimplicialComplex.Dowker

/-!
# Preliminaries: Vietoris--Rips Interleavings, Contiguity, and Dowker Complexes

This module formalizes under standard Lean axioms the topological preliminaries and relational
complexes from `arXiv:2606.02841v1` (Section 2, Appendix C, and Appendix F):

1. **Euclidean Geometric Realization of Vietoris--Rips Complexes**: monotonicity and explicit
   barycentric-combination characterization of `euclideanVietorisRipsRealization P t`.
2. **Simplicial Contiguity and Spanier's Contiguity-to-Homotopy Lemma**: homotopy of induced
   continuous maps on geometric realizations.
3. **$\delta$-Interleaving and Affine $(K, \delta)$-Interleaving**: conversion from contiguous
   interleavings to topological interleavings via Spanier's lemma, reflexivity, symmetry, and
   parameter monotonicity.
4. **The Four-Condition Metric Interleaving Lemma**: maps `f : K → L` and `g : L → K` between
   finite metric spaces (or finite subsets of metric spaces) satisfying the four additive distortion
   bounds with shift `δ ≥ 0` induce a $\delta$-interleaving between `vietorisRipsFiltration K` and
   `vietorisRipsFiltration L`, together with the affine `(K, δ)`
   extension for `K ≥ 1`.
5. **Dowker Row and Column Complexes**: relational Dowker complexes `dowkerRowComplex A`,
   `dowkerColComplex A`, witness subcomplexes `dowkerColWitnessSubcomplex A i`, transpose duality,
   witness-cover decomposition, and nerve characterizations (Appendix F).

## Main declarations

- `Papers.arxiv_2606_02841.euclideanVietorisRipsRealization_mono`,
  `Papers.arxiv_2606_02841.convexHull_image_subtype_val_eq`,
  `Papers.arxiv_2606_02841.mem_euclideanVietorisRipsRealization_iff_sum`
- `Papers.arxiv_2606_02841.contiguous_realizationMap_homotopic`,
  `Papers.arxiv_2606_02841.contiguous_onVertexComplex_realizationMap_homotopic`
- `Papers.arxiv_2606_02841.ContiguousInterleavingData.toInterleavingData`,
  `Papers.arxiv_2606_02841.ContiguousInterleavingData.areInterleaved`,
  `Papers.arxiv_2606_02841.areInterleaved_refl`,
  `Papers.arxiv_2606_02841.AreInterleaved.symm`,
  `Papers.arxiv_2606_02841.AreInterleaved.mono`
- `Papers.arxiv_2606_02841.ContiguousAffineInterleavingData.toAffineInterleavingData`,
  `Papers.arxiv_2606_02841.finsetMetricAreAffineInterleaved`
- `Papers.arxiv_2606_02841.vietorisRipsSimplicialMap`,
  `Papers.arxiv_2606_02841.metricContiguousInterleavingData`,
  `Papers.arxiv_2606_02841.metricAreInterleaved`,
  `Papers.arxiv_2606_02841.finsetMetricContiguousInterleavingData`,
  `Papers.arxiv_2606_02841.finsetMetricAreInterleaved`
- `Papers.arxiv_2606_02841.dowkerRowComplex`,
  `Papers.arxiv_2606_02841.dowkerColComplex`,
  `Papers.arxiv_2606_02841.dowkerColWitnessSubcomplex`,
  `Papers.arxiv_2606_02841.dowkerRowWitnessSubcomplex`,
  `Papers.arxiv_2606_02841.iSup_dowkerColWitnessSubcomplex_eq`,
  `Papers.arxiv_2606_02841.mem_dowkerRowComplex_iff_nonempty_inter`

## Source correspondence

- `main.tex`, Appendix C (lines 1191–1265):
  `euclideanVietorisRipsRealization_mono`, `mem_euclideanVietorisRipsRealization_iff_sum`,
  `contiguous_realizationMap_homotopic`, `ContiguousInterleavingData.toInterleavingData`,
  `metricAreInterleaved`, `finsetMetricAreInterleaved`.
- `main.tex`, Appendix F (lines 1372–1395):
  `dowkerRowComplex`, `dowkerColComplex`, `dowkerColWitnessSubcomplex`,
  `dowkerRowWitnessSubcomplex`, `iSup_dowkerColWitnessSubcomplex_eq`,
  `mem_dowkerRowComplex_iff_nonempty_inter`.
-/

public section

noncomputable section

open Set Topology

namespace Papers.arxiv_2606_02841

/-! ### 1. Euclidean Geometric Realization of Vietoris--Rips Complexes -/

/-- The embedded Euclidean geometric realization `|VR_t(P)|` is monotone in the filtration scale
parameter `t : ℝ`. -/
theorem euclideanVietorisRipsRealization_mono {d : ℕ}
    (P : Finset (EuclideanSpace ℝ (Fin d))) :
    Monotone (euclideanVietorisRipsRealization P) := by
  intro s t hst x hx
  rw [mem_euclideanVietorisRipsRealization_iff] at hx ⊢
  obtain ⟨σ, hσ, hxσ⟩ := hx
  exact ⟨σ, vietorisRipsComplexAt_mono P hst hσ, hxσ⟩

/-- The convex hull of the Euclidean points in a finite simplex `σ : Finset P` coincides with the
set of non-negative affine combinations `∑ p ∈ σ, w p • (p : EuclideanSpace ℝ (Fin d))` whose
weights satisfy `∑ p ∈ σ, w p = 1`. -/
theorem convexHull_image_subtype_val_eq {d : ℕ} {P : Finset (EuclideanSpace ℝ (Fin d))}
    (σ : Finset P) :
    convexHull ℝ (Subtype.val '' (σ : Set P)) =
      {x | ∃ w : P → ℝ, (∀ p ∈ σ, 0 ≤ w p) ∧ ∑ p ∈ σ, w p = 1 ∧
        ∑ p ∈ σ, w p • (p : EuclideanSpace ℝ (Fin d)) = x} := by
  refine Set.ext fun x ↦ ⟨fun hx ↦ ?_, ?_⟩
  · have hmap : Subtype.val '' (σ : Set P) =
        ((σ.map (Function.Embedding.subtype (· ∈ P))) : Set (EuclideanSpace ℝ (Fin d))) := by
      rw [Finset.coe_map, Function.Embedding.coe_subtype]
    have hx' : x ∈ convexHull ℝ
        ((σ.map (Function.Embedding.subtype (· ∈ P))) : Set (EuclideanSpace ℝ (Fin d))) :=
      hmap ▸ hx
    obtain ⟨w', hw'₀, hw'₁, rfl⟩ := Finset.mem_convexHull'.mp hx'
    exact ⟨fun p ↦ w' p.1, fun p hp ↦ hw'₀ p.1 (Finset.mem_map_of_mem _ hp),
      by simpa [Finset.sum_map] using hw'₁, by simp [Finset.sum_map]⟩
  · rintro ⟨w, hw₀, hw₁, rfl⟩
    rw [← σ.centerMass_eq_of_sum_1 Subtype.val hw₁]
    exact σ.centerMass_mem_convexHull hw₀ (hw₁.symm ▸ zero_lt_one)
      (fun p hp ↦ Set.mem_image_of_mem Subtype.val hp)

/-- Explicit barycentric-combination characterization of the Euclidean geometric realization
`|VR_t(P)| ⊆ ℝ^d`. -/
theorem mem_euclideanVietorisRipsRealization_iff_sum {d : ℕ}
    {P : Finset (EuclideanSpace ℝ (Fin d))} {t : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ euclideanVietorisRipsRealization P t ↔
      ∃ σ ∈ vietorisRipsComplexAt P t, ∃ w : P → ℝ,
        (∀ p ∈ σ, 0 ≤ w p) ∧ ∑ p ∈ σ, w p = 1 ∧
          ∑ p ∈ σ, w p • (p : EuclideanSpace ℝ (Fin d)) = x := by
  simp_rw [mem_euclideanVietorisRipsRealization_iff, convexHull_image_subtype_val_eq,
    Set.mem_ofPred_eq]

/-! ### 2. Spanier's Contiguity-to-Homotopy Lemma -/

/-- Spanier's contiguity-to-homotopy lemma for abstract simplicial complexes: two contiguous
simplicial maps induce homotopic continuous maps on weak geometric realizations. -/
theorem contiguous_realizationMap_homotopic {α β : Type*} [DecidableEq β]
    {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
    {f g : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex}
    (hfg : AreContiguous f g) :
    f.realizationMap.Homotopic g.realizationMap :=
  PreAbstractSimplicialComplex.AreContiguous.homotopic_realizationMap hfg

/-- Spanier's contiguity-to-homotopy lemma for pre-abstract simplicial complexes: two contiguous
simplicial maps induce homotopic continuous maps on the weak geometric realizations of their active
vertex complexes. -/
theorem contiguous_onVertexComplex_realizationMap_homotopic {α β : Type*}
    [DecidableEq α] [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    {f g : PreAbstractSimplicialComplex.SimplicialMap K L}
    (hfg : AreContiguous f g) :
    f.onVertexComplex.realizationMap.Homotopic g.onVertexComplex.realizationMap :=
  (PreAbstractSimplicialComplex.AreContiguous.onVertexComplex hfg).homotopic_realizationMap

/-! ### 3. Interleaving Bridges, Symmetry, Reflexivity, and Monotonicity -/

/-- Any `InterleavingData K L δ` witnesses `AreInterleaved K L δ`. -/
theorem InterleavingData.areInterleaved {α β : Type*} [DecidableEq α] [DecidableEq β]
    {K : FilteredSimplicialComplex ℝ α} {L : FilteredSimplicialComplex ℝ β} {δ : ℝ}
    (D : InterleavingData K L δ) : AreInterleaved K L δ :=
  ⟨D⟩

/-- By Spanier's contiguity-to-homotopy lemma, every contiguous $\delta$-interleaving induces a
topological $\delta$-interleaving on geometric realizations. -/
def ContiguousInterleavingData.toInterleavingData {α β : Type*} [DecidableEq α] [DecidableEq β]
    {K : FilteredSimplicialComplex ℝ α} {L : FilteredSimplicialComplex ℝ β} {δ : ℝ}
    (D : ContiguousInterleavingData K L δ) : InterleavingData K L δ where
  nonneg_δ := D.nonneg_δ
  f := D.f
  g := D.g
  comm_f _ _ hts := contiguous_onVertexComplex_realizationMap_homotopic (D.comm_f hts)
  comm_g _ _ hts := contiguous_onVertexComplex_realizationMap_homotopic (D.comm_g hts)
  tri_K t := contiguous_onVertexComplex_realizationMap_homotopic (D.tri_K t)
  tri_L t := contiguous_onVertexComplex_realizationMap_homotopic (D.tri_L t)

/-- Every contiguous $\delta$-interleaving witnesses `AreInterleaved K L δ`. -/
theorem ContiguousInterleavingData.areInterleaved {α β : Type*} [DecidableEq α] [DecidableEq β]
    {K : FilteredSimplicialComplex ℝ α} {L : FilteredSimplicialComplex ℝ β} {δ : ℝ}
    (D : ContiguousInterleavingData K L δ) : AreInterleaved K L δ :=
  ⟨D.toInterleavingData⟩

/-- Any `AffineInterleavingData F G K δ` witnesses `AreAffineInterleaved F G K δ`. -/
theorem AffineInterleavingData.areAffineInterleaved {α β : Type*} [DecidableEq α] [DecidableEq β]
    {F : FilteredSimplicialComplex ℝ α} {G : FilteredSimplicialComplex ℝ β} {K δ : ℝ}
    (D : AffineInterleavingData F G K δ) : AreAffineInterleaved F G K δ :=
  ⟨D⟩

/-- By Spanier's contiguity-to-homotopy lemma, every contiguous affine `(K, δ)`-interleaving
induces a topological affine `(K, δ)`-interleaving on geometric realizations. -/
def ContiguousAffineInterleavingData.toAffineInterleavingData {α β : Type*}
    [DecidableEq α] [DecidableEq β]
    {F : FilteredSimplicialComplex ℝ α} {G : FilteredSimplicialComplex ℝ β} {K δ : ℝ}
    (D : ContiguousAffineInterleavingData F G K δ) : AffineInterleavingData F G K δ where
  one_le_K := D.one_le_K
  nonneg_δ := D.nonneg_δ
  f := D.f
  g := D.g
  comm_f _ _ ht hs hts := contiguous_onVertexComplex_realizationMap_homotopic (D.comm_f ht hs hts)
  comm_g _ _ ht hs hts := contiguous_onVertexComplex_realizationMap_homotopic (D.comm_g ht hs hts)
  tri_F t ht := contiguous_onVertexComplex_realizationMap_homotopic (D.tri_F t ht)
  tri_G t ht := contiguous_onVertexComplex_realizationMap_homotopic (D.tri_G t ht)

/-- Every contiguous affine `(K, δ)`-interleaving witnesses `AreAffineInterleaved F G K δ`. -/
theorem ContiguousAffineInterleavingData.areAffineInterleaved {α β : Type*}
    [DecidableEq α] [DecidableEq β]
    {F : FilteredSimplicialComplex ℝ α} {G : FilteredSimplicialComplex ℝ β} {K δ : ℝ}
    (D : ContiguousAffineInterleavingData F G K δ) : AreAffineInterleaved F G K δ :=
  ⟨D.toAffineInterleavingData⟩

/-- Reflexive `0`-interleaving of any `ℝ`-filtered simplicial complex with itself at the
contiguity level. -/
def ContiguousInterleavingData.refl {α : Type*} [DecidableEq α]
    (K : FilteredSimplicialComplex ℝ α) : ContiguousInterleavingData K K 0 where
  nonneg_δ := le_refl 0
  f t := K.inclusion (by linarith)
  g t := K.inclusion (by linarith)
  comm_f _ _ _ := PreAbstractSimplicialComplex.AreContiguous.of_eqOn fun _ _ ↦ by simp
  comm_g _ _ _ := PreAbstractSimplicialComplex.AreContiguous.of_eqOn fun _ _ ↦ by simp
  tri_K _ := PreAbstractSimplicialComplex.AreContiguous.of_eqOn fun _ _ ↦ by simp
  tri_L _ := PreAbstractSimplicialComplex.AreContiguous.of_eqOn fun _ _ ↦ by simp

/-- Reflexive `0`-interleaving of any `ℝ`-filtered simplicial complex with itself. -/
def InterleavingData.refl {α : Type*} [DecidableEq α]
    (K : FilteredSimplicialComplex ℝ α) : InterleavingData K K 0 :=
  (ContiguousInterleavingData.refl K).toInterleavingData

/-- Every `ℝ`-filtered simplicial complex is `0`-interleaved with itself. -/
theorem areInterleaved_refl {α : Type*} [DecidableEq α]
    (K : FilteredSimplicialComplex ℝ α) : AreInterleaved K K 0 :=
  ⟨InterleavingData.refl K⟩

/-- Symmetry of contiguous $\delta$-interleaving data. -/
def ContiguousInterleavingData.symm {α β : Type*} [DecidableEq α] [DecidableEq β]
    {K : FilteredSimplicialComplex ℝ α} {L : FilteredSimplicialComplex ℝ β} {δ : ℝ}
    (D : ContiguousInterleavingData K L δ) : ContiguousInterleavingData L K δ where
  nonneg_δ := D.nonneg_δ
  f := D.g
  g := D.f
  comm_f := D.comm_g
  comm_g := D.comm_f
  tri_K := D.tri_L
  tri_L := D.tri_K

/-- Symmetry of topological $\delta$-interleaving data. -/
def InterleavingData.symm {α β : Type*} [DecidableEq α] [DecidableEq β]
    {K : FilteredSimplicialComplex ℝ α} {L : FilteredSimplicialComplex ℝ β} {δ : ℝ}
    (D : InterleavingData K L δ) : InterleavingData L K δ where
  nonneg_δ := D.nonneg_δ
  f := D.g
  g := D.f
  comm_f := D.comm_g
  comm_g := D.comm_f
  tri_K := D.tri_L
  tri_L := D.tri_K

/-- Symmetry of the `AreInterleaved` relation. -/
theorem AreInterleaved.symm {α β : Type*} [DecidableEq α] [DecidableEq β]
    {K : FilteredSimplicialComplex ℝ α} {L : FilteredSimplicialComplex ℝ β} {δ : ℝ}
    (h : AreInterleaved K L δ) : AreInterleaved L K δ :=
  let ⟨D⟩ := h; ⟨D.symm⟩

private theorem onVertexComplex_realizationMap_comp
    {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {A : PreAbstractSimplicialComplex α} {B : PreAbstractSimplicialComplex β}
    {C : PreAbstractSimplicialComplex γ}
    (g : PreAbstractSimplicialComplex.SimplicialMap B C)
    (f : PreAbstractSimplicialComplex.SimplicialMap A B) :
    (g.comp f).onVertexComplex.realizationMap =
      g.onVertexComplex.realizationMap.comp f.onVertexComplex.realizationMap := by
  rw [PreAbstractSimplicialComplex.SimplicialMap.onVertexComplex_comp,
    PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp]

private theorem homotopic_onVertexComplex_comp_left
    {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {A : PreAbstractSimplicialComplex α} {B : PreAbstractSimplicialComplex β}
    {C : PreAbstractSimplicialComplex γ}
    (g : PreAbstractSimplicialComplex.SimplicialMap B C)
    {f₁ f₂ : PreAbstractSimplicialComplex.SimplicialMap A B}
    (hf : f₁.onVertexComplex.realizationMap.Homotopic f₂.onVertexComplex.realizationMap) :
    (g.comp f₁).onVertexComplex.realizationMap.Homotopic
      (g.comp f₂).onVertexComplex.realizationMap := by
  rw [onVertexComplex_realizationMap_comp, onVertexComplex_realizationMap_comp]
  exact (ContinuousMap.Homotopic.refl _).comp hf

private theorem homotopic_onVertexComplex_comp_right
    {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {A : PreAbstractSimplicialComplex α} {B : PreAbstractSimplicialComplex β}
    {C : PreAbstractSimplicialComplex γ}
    {g₁ g₂ : PreAbstractSimplicialComplex.SimplicialMap B C}
    (hg : g₁.onVertexComplex.realizationMap.Homotopic g₂.onVertexComplex.realizationMap)
    (f : PreAbstractSimplicialComplex.SimplicialMap A B) :
    (g₁.comp f).onVertexComplex.realizationMap.Homotopic
      (g₂.comp f).onVertexComplex.realizationMap := by
  rw [onVertexComplex_realizationMap_comp, onVertexComplex_realizationMap_comp]
  exact hg.comp (ContinuousMap.Homotopic.refl _)

/-- Monotonicity of topological $\delta$-interleaving data in the shift parameter `δ₁ ≤ δ₂`. -/
def InterleavingData.mono {α β : Type*} [DecidableEq α] [DecidableEq β]
    {K : FilteredSimplicialComplex ℝ α} {L : FilteredSimplicialComplex ℝ β} {δ₁ δ₂ : ℝ}
    (D : InterleavingData K L δ₁) (hδ : δ₁ ≤ δ₂) : InterleavingData K L δ₂ where
  nonneg_δ := D.nonneg_δ.trans hδ
  f t := (L.inclusion (by linarith)).comp (D.f t)
  g t := (K.inclusion (by linarith)).comp (D.g t)
  comm_f t s hts := by
    have h₁ : (L.inclusion (by linarith : t + δ₂ ≤ s + δ₂)).comp
        ((L.inclusion (by linarith : t + δ₁ ≤ t + δ₂)).comp (D.f t)) =
      (L.inclusion (by linarith : s + δ₁ ≤ s + δ₂)).comp
        ((L.inclusion (by linarith : t + δ₁ ≤ s + δ₁)).comp (D.f t)) :=
      DFunLike.ext _ _ fun _ ↦ by simp
    have h₂ : ((L.inclusion (by linarith : s + δ₁ ≤ s + δ₂)).comp (D.f s)).comp
        (K.inclusion hts) =
      (L.inclusion (by linarith : s + δ₁ ≤ s + δ₂)).comp
        ((D.f s).comp (K.inclusion hts)) :=
      DFunLike.ext _ _ fun _ ↦ by simp
    rw [h₁, h₂]
    exact homotopic_onVertexComplex_comp_left _ (D.comm_f hts)
  comm_g t s hts := by
    have h₁ : (K.inclusion (by linarith : t + δ₂ ≤ s + δ₂)).comp
        ((K.inclusion (by linarith : t + δ₁ ≤ t + δ₂)).comp (D.g t)) =
      (K.inclusion (by linarith : s + δ₁ ≤ s + δ₂)).comp
        ((K.inclusion (by linarith : t + δ₁ ≤ s + δ₁)).comp (D.g t)) :=
      DFunLike.ext _ _ fun _ ↦ by simp
    have h₂ : ((K.inclusion (by linarith : s + δ₁ ≤ s + δ₂)).comp (D.g s)).comp
        (L.inclusion hts) =
      (K.inclusion (by linarith : s + δ₁ ≤ s + δ₂)).comp
        ((D.g s).comp (L.inclusion hts)) :=
      DFunLike.ext _ _ fun _ ↦ by simp
    rw [h₁, h₂]
    exact homotopic_onVertexComplex_comp_left _ (D.comm_g hts)
  tri_K t := by
    have hδ₁ : 0 ≤ δ₁ := D.nonneg_δ
    have h₁ : (((K.inclusion (by linarith : (t + δ₂) + δ₁ ≤ (t + δ₂) + δ₂)).comp
        (D.g (t + δ₂))).comp
        ((L.inclusion (by linarith : t + δ₁ ≤ t + δ₂)).comp (D.f t))) =
      (K.inclusion (by linarith : (t + δ₂) + δ₁ ≤ (t + δ₂) + δ₂)).comp
        (((D.g (t + δ₂)).comp (L.inclusion (by linarith : t + δ₁ ≤ t + δ₂))).comp (D.f t)) :=
      DFunLike.ext _ _ fun _ ↦ by simp
    have h₂ : (K.inclusion (by linarith : (t + δ₂) + δ₁ ≤ (t + δ₂) + δ₂)).comp
        (((K.inclusion (by linarith : (t + δ₁) + δ₁ ≤ (t + δ₂) + δ₁)).comp (D.g (t + δ₁))).comp
          (D.f t)) =
      (K.inclusion (by linarith : (t + δ₁) + δ₁ ≤ (t + δ₂) + δ₂)).comp
        ((D.g (t + δ₁)).comp (D.f t)) :=
      DFunLike.ext _ _ fun _ ↦ by simp
    have h₃ : (K.inclusion (by linarith : (t + δ₁) + δ₁ ≤ (t + δ₂) + δ₂)).comp
        (K.inclusion (by linarith : t ≤ (t + δ₁) + δ₁)) =
      K.inclusion (by linarith : t ≤ (t + δ₂) + δ₂) :=
      DFunLike.ext _ _ fun _ ↦ by simp
    rw [h₁]
    refine (homotopic_onVertexComplex_comp_left _
      (homotopic_onVertexComplex_comp_right
        (D.comm_g (by linarith : t + δ₁ ≤ t + δ₂)).symm (D.f t))).trans ?_
    rw [h₂, ← h₃]
    exact homotopic_onVertexComplex_comp_left _ (D.tri_K t)
  tri_L t := by
    have hδ₁ : 0 ≤ δ₁ := D.nonneg_δ
    have h₁ : (((L.inclusion (by linarith : (t + δ₂) + δ₁ ≤ (t + δ₂) + δ₂)).comp
        (D.f (t + δ₂))).comp
        ((K.inclusion (by linarith : t + δ₁ ≤ t + δ₂)).comp (D.g t))) =
      (L.inclusion (by linarith : (t + δ₂) + δ₁ ≤ (t + δ₂) + δ₂)).comp
        (((D.f (t + δ₂)).comp (K.inclusion (by linarith : t + δ₁ ≤ t + δ₂))).comp (D.g t)) :=
      DFunLike.ext _ _ fun _ ↦ by simp
    have h₂ : (L.inclusion (by linarith : (t + δ₂) + δ₁ ≤ (t + δ₂) + δ₂)).comp
        (((L.inclusion (by linarith : (t + δ₁) + δ₁ ≤ (t + δ₂) + δ₁)).comp (D.f (t + δ₁))).comp
          (D.g t)) =
      (L.inclusion (by linarith : (t + δ₁) + δ₁ ≤ (t + δ₂) + δ₂)).comp
        ((D.f (t + δ₁)).comp (D.g t)) :=
      DFunLike.ext _ _ fun _ ↦ by simp
    have h₃ : (L.inclusion (by linarith : (t + δ₁) + δ₁ ≤ (t + δ₂) + δ₂)).comp
        (L.inclusion (by linarith : t ≤ (t + δ₁) + δ₁)) =
      L.inclusion (by linarith : t ≤ (t + δ₂) + δ₂) :=
      DFunLike.ext _ _ fun _ ↦ by simp
    rw [h₁]
    refine (homotopic_onVertexComplex_comp_left _
      (homotopic_onVertexComplex_comp_right
        (D.comm_f (by linarith : t + δ₁ ≤ t + δ₂)).symm (D.g t))).trans ?_
    rw [h₂, ← h₃]
    exact homotopic_onVertexComplex_comp_left _ (D.tri_L t)

/-- If `K` and `L` are `δ₁`-interleaved and `δ₁ ≤ δ₂`, then `K` and `L` are `δ₂`-interleaved. -/
theorem AreInterleaved.mono {α β : Type*} [DecidableEq α] [DecidableEq β]
    {K : FilteredSimplicialComplex ℝ α} {L : FilteredSimplicialComplex ℝ β} {δ₁ δ₂ : ℝ}
    (h : AreInterleaved K L δ₁) (hδ : δ₁ ≤ δ₂) : AreInterleaved K L δ₂ :=
  let ⟨D⟩ := h; ⟨D.mono hδ⟩

/-! ### 4. The Four-Condition Metric Interleaving Lemma and Affine Extension -/

/-- A map `f : K → L` between pseudometric spaces satisfying the additive metric bound
`dist k₁ k₂ ≤ 2 * t → dist (f k₁) (f k₂) ≤ 2 * t + 2 * δ` induces a simplicial map from
`vietorisRipsComplexAt K t` to `vietorisRipsComplexAt L (t + δ)`. -/
def vietorisRipsSimplicialMap {K L : Type*} [PseudoMetricSpace K] [PseudoMetricSpace L]
    [DecidableEq L] (f : K → L) {δ : ℝ}
    (hf : ∀ k₁ k₂ : K, ∀ t : ℝ, dist k₁ k₂ ≤ 2 * t → dist (f k₁) (f k₂) ≤ 2 * t + 2 * δ)
    (t : ℝ) :
    PreAbstractSimplicialComplex.SimplicialMap
      (vietorisRipsComplexAt K t) (vietorisRipsComplexAt L (t + δ)) where
  toFun := f
  map_face' σ hσ := by
    rw [mem_vietorisRipsComplexAt_iff] at hσ ⊢
    refine ⟨hσ.1.image f, fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
    obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp hy₁
    obtain ⟨k₂, hk₂, rfl⟩ := Finset.mem_image.mp hy₂
    have hdist := hf k₁ k₂ t (hσ.2 k₁ hk₁ k₂ hk₂)
    linarith

@[simp]
theorem coe_vietorisRipsSimplicialMap {K L : Type*} [PseudoMetricSpace K] [PseudoMetricSpace L]
    [DecidableEq L] (f : K → L) {δ : ℝ}
    (hf : ∀ k₁ k₂ : K, ∀ t : ℝ, dist k₁ k₂ ≤ 2 * t → dist (f k₁) (f k₂) ≤ 2 * t + 2 * δ)
    (t : ℝ) : ⇑(vietorisRipsSimplicialMap f hf t) = f := by rfl

@[simp]
theorem vietorisRipsSimplicialMap_apply {K L : Type*} [PseudoMetricSpace K] [PseudoMetricSpace L]
    [DecidableEq L] (f : K → L) {δ : ℝ}
    (hf : ∀ k₁ k₂ : K, ∀ t : ℝ, dist k₁ k₂ ≤ 2 * t → dist (f k₁) (f k₂) ≤ 2 * t + 2 * δ)
    (t : ℝ) (k : K) : vietorisRipsSimplicialMap f hf t k = f k := by rfl

private theorem vietorisRips_comm_areContiguous {K L : Type*}
    [PseudoMetricSpace K] [DecidableEq K] [PseudoMetricSpace L] [DecidableEq L]
    {δ : ℝ} (f : K → L)
    (hf : ∀ k₁ k₂ : K, ∀ t : ℝ, dist k₁ k₂ ≤ 2 * t → dist (f k₁) (f k₂) ≤ 2 * t + 2 * δ)
    {t s : ℝ} (hts : t ≤ s) :
    AreContiguous
      ((PreAbstractSimplicialComplex.SimplicialMap.inclusion
        (vietorisRipsComplexAt_mono L (by linarith : t + δ ≤ s + δ))).comp
        (vietorisRipsSimplicialMap f hf t))
      ((vietorisRipsSimplicialMap f hf s).comp
        (PreAbstractSimplicialComplex.SimplicialMap.inclusion
          (vietorisRipsComplexAt_mono K hts))) :=
  PreAbstractSimplicialComplex.AreContiguous.of_eqOn fun _ _ ↦ by simp

private theorem vietorisRips_tri_areContiguous {K L : Type*}
    [PseudoMetricSpace K] [DecidableEq K] [PseudoMetricSpace L] [DecidableEq L]
    {δ : ℝ} (hδ : 0 ≤ δ) (f : K → L) (g : L → K)
    (hf : ∀ k₁ k₂ : K, ∀ t : ℝ, dist k₁ k₂ ≤ 2 * t → dist (f k₁) (f k₂) ≤ 2 * t + 2 * δ)
    (hg : ∀ l₁ l₂ : L, ∀ t : ℝ, dist l₁ l₂ ≤ 2 * t → dist (g l₁) (g l₂) ≤ 2 * t + 2 * δ)
    (hgf : ∀ k₁ k₂ : K, ∀ t : ℝ, dist k₁ k₂ ≤ 2 * t → dist k₁ (g (f k₂)) ≤ 2 * t + 4 * δ)
    (t : ℝ) :
    AreContiguous
      ((vietorisRipsSimplicialMap g hg (t + δ)).comp (vietorisRipsSimplicialMap f hf t))
      (PreAbstractSimplicialComplex.SimplicialMap.inclusion
        (vietorisRipsComplexAt_mono K (by linarith : t ≤ (t + δ) + δ))) := by
  intro σ hσ
  rw [mem_vietorisRipsComplexAt_iff] at hσ ⊢
  refine ⟨(hσ.1.image _).mono Finset.subset_union_left, fun x hx y hy ↦ ?_⟩
  rcases Finset.mem_union.mp hx with hx' | hx' <;> rcases Finset.mem_union.mp hy with hy' | hy'
  · obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp hx'
    obtain ⟨k₂, hk₂, rfl⟩ := Finset.mem_image.mp hy'
    simp only [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
      vietorisRipsSimplicialMap_apply]
    have h₁ : dist (f k₁) (f k₂) ≤ 2 * (t + δ) := by
      have := hf k₁ k₂ t (hσ.2 k₁ hk₁ k₂ hk₂); linarith
    have h₂ := hg (f k₁) (f k₂) (t + δ) h₁
    linarith
  · obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp hx'
    obtain ⟨k₂, hk₂, rfl⟩ := Finset.mem_image.mp hy'
    simp only [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
      vietorisRipsSimplicialMap_apply, PreAbstractSimplicialComplex.SimplicialMap.inclusion_apply]
    rw [dist_comm]
    have h₁ := hgf k₂ k₁ t (hσ.2 k₂ hk₂ k₁ hk₁)
    linarith
  · obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp hx'
    obtain ⟨k₂, hk₂, rfl⟩ := Finset.mem_image.mp hy'
    simp only [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
      vietorisRipsSimplicialMap_apply, PreAbstractSimplicialComplex.SimplicialMap.inclusion_apply]
    have h₁ := hgf k₁ k₂ t (hσ.2 k₁ hk₁ k₂ hk₂)
    linarith
  · obtain ⟨k₁, hk₁, rfl⟩ := Finset.mem_image.mp hx'
    obtain ⟨k₂, hk₂, rfl⟩ := Finset.mem_image.mp hy'
    simp only [PreAbstractSimplicialComplex.SimplicialMap.inclusion_apply]
    have h₁ := hσ.2 k₁ hk₁ k₂ hk₂
    linarith

/-- The four-condition metric interleaving lemma at the contiguity level: if `f : K → L` and
`g : L → K` between finite pseudometric spaces satisfy the four additive distortion inequalities
with shift `δ ≥ 0`, then `vietorisRipsFiltration K` and `vietorisRipsFiltration L` are
contiguously $\delta$-interleaved. -/
def metricContiguousInterleavingData {K L : Type*}
    [PseudoMetricSpace K] [Finite K] [DecidableEq K]
    [PseudoMetricSpace L] [Finite L] [DecidableEq L]
    {δ : ℝ} (hδ : 0 ≤ δ) (f : K → L) (g : L → K)
    (hf : ∀ k₁ k₂ : K, ∀ t : ℝ, dist k₁ k₂ ≤ 2 * t → dist (f k₁) (f k₂) ≤ 2 * t + 2 * δ)
    (hg : ∀ l₁ l₂ : L, ∀ t : ℝ, dist l₁ l₂ ≤ 2 * t → dist (g l₁) (g l₂) ≤ 2 * t + 2 * δ)
    (hgf : ∀ k₁ k₂ : K, ∀ t : ℝ, dist k₁ k₂ ≤ 2 * t → dist k₁ (g (f k₂)) ≤ 2 * t + 4 * δ)
    (hfg : ∀ l₁ l₂ : L, ∀ t : ℝ, dist l₁ l₂ ≤ 2 * t → dist l₁ (f (g l₂)) ≤ 2 * t + 4 * δ) :
    ContiguousInterleavingData (vietorisRipsFiltration K) (vietorisRipsFiltration L) δ where
  nonneg_δ := hδ
  f := vietorisRipsSimplicialMap f hf
  g := vietorisRipsSimplicialMap g hg
  comm_f _ _ hts := vietorisRips_comm_areContiguous f hf hts
  comm_g _ _ hts := vietorisRips_comm_areContiguous g hg hts
  tri_K := vietorisRips_tri_areContiguous hδ f g hf hg hgf
  tri_L := vietorisRips_tri_areContiguous hδ g f hg hf hfg

/-- The four-condition metric interleaving lemma: if `f : K → L` and
`g : L → K` between finite pseudometric spaces satisfy the four additive distortion inequalities
with shift `δ ≥ 0`, then `vietorisRipsFiltration K` and `vietorisRipsFiltration L` are
$\delta$-interleaved. -/
theorem metricAreInterleaved {K L : Type*}
    [PseudoMetricSpace K] [Finite K] [DecidableEq K]
    [PseudoMetricSpace L] [Finite L] [DecidableEq L]
    {δ : ℝ} (hδ : 0 ≤ δ) (f : K → L) (g : L → K)
    (hf : ∀ k₁ k₂ : K, ∀ t : ℝ, dist k₁ k₂ ≤ 2 * t → dist (f k₁) (f k₂) ≤ 2 * t + 2 * δ)
    (hg : ∀ l₁ l₂ : L, ∀ t : ℝ, dist l₁ l₂ ≤ 2 * t → dist (g l₁) (g l₂) ≤ 2 * t + 2 * δ)
    (hgf : ∀ k₁ k₂ : K, ∀ t : ℝ, dist k₁ k₂ ≤ 2 * t → dist k₁ (g (f k₂)) ≤ 2 * t + 4 * δ)
    (hfg : ∀ l₁ l₂ : L, ∀ t : ℝ, dist l₁ l₂ ≤ 2 * t → dist l₁ (f (g l₂)) ≤ 2 * t + 4 * δ) :
    AreInterleaved (vietorisRipsFiltration K) (vietorisRipsFiltration L) δ :=
  (metricContiguousInterleavingData hδ f g hf hg hgf hfg).areInterleaved

/-- Specialization of `metricContiguousInterleavingData` to finite subsets `K : Finset X` and
`L : Finset Y` of ambient pseudometric spaces `X` and `Y`. -/
def finsetMetricContiguousInterleavingData {X Y : Type*}
    [PseudoMetricSpace X] [DecidableEq X] [PseudoMetricSpace Y] [DecidableEq Y]
    (K : Finset X) (L : Finset Y) {δ : ℝ} (hδ : 0 ≤ δ) (f : K → L) (g : L → K)
    (hf : ∀ k₁ k₂ : K, ∀ t : ℝ, dist (k₁ : X) (k₂ : X) ≤ 2 * t →
      dist (f k₁ : Y) (f k₂ : Y) ≤ 2 * t + 2 * δ)
    (hg : ∀ l₁ l₂ : L, ∀ t : ℝ, dist (l₁ : Y) (l₂ : Y) ≤ 2 * t →
      dist (g l₁ : X) (g l₂ : X) ≤ 2 * t + 2 * δ)
    (hgf : ∀ k₁ k₂ : K, ∀ t : ℝ, dist (k₁ : X) (k₂ : X) ≤ 2 * t →
      dist (k₁ : X) (g (f k₂) : X) ≤ 2 * t + 4 * δ)
    (hfg : ∀ l₁ l₂ : L, ∀ t : ℝ, dist (l₁ : Y) (l₂ : Y) ≤ 2 * t →
      dist (l₁ : Y) (f (g l₂) : Y) ≤ 2 * t + 4 * δ) :
    ContiguousInterleavingData
      (finsetVietorisRipsFiltration K) (finsetVietorisRipsFiltration L) δ :=
  metricContiguousInterleavingData hδ f g hf hg hgf hfg

/-- Specialization of `metricAreInterleaved` to finite subsets `K : Finset X` and `L : Finset Y`
of ambient pseudometric spaces `X` and `Y`. -/
theorem finsetMetricAreInterleaved {X Y : Type*}
    [PseudoMetricSpace X] [DecidableEq X] [PseudoMetricSpace Y] [DecidableEq Y]
    (K : Finset X) (L : Finset Y) {δ : ℝ} (hδ : 0 ≤ δ) (f : K → L) (g : L → K)
    (hf : ∀ k₁ k₂ : K, ∀ t : ℝ, dist (k₁ : X) (k₂ : X) ≤ 2 * t →
      dist (f k₁ : Y) (f k₂ : Y) ≤ 2 * t + 2 * δ)
    (hg : ∀ l₁ l₂ : L, ∀ t : ℝ, dist (l₁ : Y) (l₂ : Y) ≤ 2 * t →
      dist (g l₁ : X) (g l₂ : X) ≤ 2 * t + 2 * δ)
    (hgf : ∀ k₁ k₂ : K, ∀ t : ℝ, dist (k₁ : X) (k₂ : X) ≤ 2 * t →
      dist (k₁ : X) (g (f k₂) : X) ≤ 2 * t + 4 * δ)
    (hfg : ∀ l₁ l₂ : L, ∀ t : ℝ, dist (l₁ : Y) (l₂ : Y) ≤ 2 * t →
      dist (l₁ : Y) (f (g l₂) : Y) ≤ 2 * t + 4 * δ) :
    AreInterleaved (finsetVietorisRipsFiltration K) (finsetVietorisRipsFiltration L) δ :=
  (finsetMetricContiguousInterleavingData K L hδ f g hf hg hgf hfg).areInterleaved

/-- Simplicial map `VR_t(X) → VR_{K * t + δ}(Y)` induced by an affine `(K, δ)` metric bound. -/
def vietorisRipsAffineSimplicialMap {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    [DecidableEq Y] (f : X → Y) {K δ : ℝ}
    (hf : ∀ x₁ x₂ : X, ∀ t : ℝ, dist x₁ x₂ ≤ 2 * t → dist (f x₁) (f x₂) ≤ 2 * (K * t + δ))
    (t : ℝ) :
    PreAbstractSimplicialComplex.SimplicialMap
      (vietorisRipsComplexAt X t) (vietorisRipsComplexAt Y (K * t + δ)) where
  toFun := f
  map_face' σ hσ := by
    rw [mem_vietorisRipsComplexAt_iff] at hσ ⊢
    refine ⟨hσ.1.image f, fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hy₁
    obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hy₂
    exact hf x₁ x₂ t (hσ.2 x₁ hx₁ x₂ hx₂)

@[simp]
theorem vietorisRipsAffineSimplicialMap_apply {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [DecidableEq Y] (f : X → Y) {K δ : ℝ}
    (hf : ∀ x₁ x₂ : X, ∀ t : ℝ, dist x₁ x₂ ≤ 2 * t → dist (f x₁) (f x₂) ≤ 2 * (K * t + δ))
    (t : ℝ) (x : X) : vietorisRipsAffineSimplicialMap f hf t x = f x := by rfl

private theorem vietorisRipsAffine_tri_areContiguous {X Y : Type*}
    [PseudoMetricSpace X] [DecidableEq X] [PseudoMetricSpace Y] [DecidableEq Y]
    {K δ : ℝ} (hK : 1 ≤ K) (hδ : 0 ≤ δ) (f : X → Y) (g : Y → X)
    (hf : ∀ x₁ x₂ : X, ∀ t : ℝ, dist x₁ x₂ ≤ 2 * t → dist (f x₁) (f x₂) ≤ 2 * (K * t + δ))
    (hg : ∀ y₁ y₂ : Y, ∀ t : ℝ, dist y₁ y₂ ≤ 2 * t → dist (g y₁) (g y₂) ≤ 2 * (K * t + δ))
    (hgf : ∀ x₁ x₂ : X, ∀ t : ℝ, dist x₁ x₂ ≤ 2 * t →
      dist x₁ (g (f x₂)) ≤ 2 * t + (2 + K) * δ)
    (t : ℝ) (ht : 0 ≤ t) :
    AreContiguous
      ((vietorisRipsAffineSimplicialMap g hg (K * t + δ)).comp
        (vietorisRipsAffineSimplicialMap f hf t))
      (PreAbstractSimplicialComplex.SimplicialMap.inclusion
        (vietorisRipsComplexAt_mono X (affine_shift_le_double hK hδ ht))) := by
  intro σ hσ
  rw [mem_vietorisRipsComplexAt_iff] at hσ ⊢
  have hbound : 2 * t + (2 + K) * δ ≤ 2 * (K * (K * t + δ) + δ) := by
    have h1 : t ≤ K * t := by nlinarith
    have h2 : K * t ≤ K * (K * t) := by nlinarith
    nlinarith
  refine ⟨(hσ.1.image _).mono Finset.subset_union_left, fun x hx y hy ↦ ?_⟩
  rcases Finset.mem_union.mp hx with hx' | hx' <;> rcases Finset.mem_union.mp hy with hy' | hy'
  · obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hx'
    obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hy'
    simp only [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
      vietorisRipsAffineSimplicialMap_apply]
    exact hg (f x₁) (f x₂) (K * t + δ) (hf x₁ x₂ t (hσ.2 x₁ hx₁ x₂ hx₂))
  · obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hx'
    obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hy'
    simp only [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
      vietorisRipsAffineSimplicialMap_apply,
      PreAbstractSimplicialComplex.SimplicialMap.inclusion_apply]
    rw [dist_comm]
    exact (hgf x₂ x₁ t (hσ.2 x₂ hx₂ x₁ hx₁)).trans hbound
  · obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hx'
    obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hy'
    simp only [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
      vietorisRipsAffineSimplicialMap_apply,
      PreAbstractSimplicialComplex.SimplicialMap.inclusion_apply]
    exact (hgf x₁ x₂ t (hσ.2 x₁ hx₁ x₂ hx₂)).trans hbound
  · obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hx'
    obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hy'
    simp only [PreAbstractSimplicialComplex.SimplicialMap.inclusion_apply]
    have := affine_shift_le_double hK hδ ht
    linarith [hσ.2 x₁ hx₁ x₂ hx₂]

private theorem vietorisRipsAffine_comm_areContiguous {K L : Type*}
    [PseudoMetricSpace K] [DecidableEq K] [PseudoMetricSpace L] [DecidableEq L]
    {K_lip δ : ℝ} (hK : 1 ≤ K_lip) (f : K → L)
    (hf : ∀ k₁ k₂ : K, ∀ t : ℝ, dist k₁ k₂ ≤ 2 * t → dist (f k₁) (f k₂) ≤ 2 * (K_lip * t + δ))
    {t s : ℝ} (hts : t ≤ s) :
    AreContiguous
      ((PreAbstractSimplicialComplex.SimplicialMap.inclusion
        (vietorisRipsComplexAt_mono L (by nlinarith : K_lip * t + δ ≤ K_lip * s + δ))).comp
        (vietorisRipsAffineSimplicialMap f hf t))
      ((vietorisRipsAffineSimplicialMap f hf s).comp
        (PreAbstractSimplicialComplex.SimplicialMap.inclusion
          (vietorisRipsComplexAt_mono K hts))) :=
  PreAbstractSimplicialComplex.AreContiguous.of_eqOn fun _ _ ↦ by simp

/-- Contiguity-level affine `(K, δ)`-interleaving between Vietoris--Rips filtrations of finite
subsets `A : Finset X` and `B : Finset Y` for `K ≥ 1` and `δ ≥ 0`. -/
def finsetMetricContiguousAffineInterleavingData {X Y : Type*}
    [PseudoMetricSpace X] [DecidableEq X] [PseudoMetricSpace Y] [DecidableEq Y]
    (A : Finset X) (B : Finset Y) {K δ : ℝ} (hK : 1 ≤ K) (hδ : 0 ≤ δ) (f : A → B) (g : B → A)
    (hf : ∀ a₁ a₂ : A, ∀ t : ℝ, dist (a₁ : X) (a₂ : X) ≤ 2 * t →
      dist (f a₁ : Y) (f a₂ : Y) ≤ 2 * (K * t + δ))
    (hg : ∀ b₁ b₂ : B, ∀ t : ℝ, dist (b₁ : Y) (b₂ : Y) ≤ 2 * t →
      dist (g b₁ : X) (g b₂ : X) ≤ 2 * (K * t + δ))
    (hgf : ∀ a₁ a₂ : A, ∀ t : ℝ, dist (a₁ : X) (a₂ : X) ≤ 2 * t →
      dist (a₁ : X) (g (f a₂) : X) ≤ 2 * t + (2 + K) * δ)
    (hfg : ∀ b₁ b₂ : B, ∀ t : ℝ, dist (b₁ : Y) (b₂ : Y) ≤ 2 * t →
      dist (b₁ : Y) (f (g b₂) : Y) ≤ 2 * t + (2 + K) * δ) :
    ContiguousAffineInterleavingData
      (finsetVietorisRipsFiltration A) (finsetVietorisRipsFiltration B) K δ where
  one_le_K := hK
  nonneg_δ := hδ
  f t _ := vietorisRipsAffineSimplicialMap f hf t
  g t _ := vietorisRipsAffineSimplicialMap g hg t
  comm_f _ _ _ _ hts := vietorisRipsAffine_comm_areContiguous hK f hf hts
  comm_g _ _ _ _ hts := vietorisRipsAffine_comm_areContiguous hK g hg hts
  tri_F t ht := vietorisRipsAffine_tri_areContiguous hK hδ f g hf hg hgf t ht
  tri_G t ht := vietorisRipsAffine_tri_areContiguous hK hδ g f hg hf hfg t ht

/-- Affine `(K, δ)`-interleaving between Vietoris--Rips filtrations of finite subsets `A : Finset X`
and `B : Finset Y` for `K ≥ 1` and `δ ≥ 0`. -/
theorem finsetMetricAreAffineInterleaved {X Y : Type*}
    [PseudoMetricSpace X] [DecidableEq X] [PseudoMetricSpace Y] [DecidableEq Y]
    (A : Finset X) (B : Finset Y) {K δ : ℝ} (hK : 1 ≤ K) (hδ : 0 ≤ δ) (f : A → B) (g : B → A)
    (hf : ∀ a₁ a₂ : A, ∀ t : ℝ, dist (a₁ : X) (a₂ : X) ≤ 2 * t →
      dist (f a₁ : Y) (f a₂ : Y) ≤ 2 * (K * t + δ))
    (hg : ∀ b₁ b₂ : B, ∀ t : ℝ, dist (b₁ : Y) (b₂ : Y) ≤ 2 * t →
      dist (g b₁ : X) (g b₂ : X) ≤ 2 * (K * t + δ))
    (hgf : ∀ a₁ a₂ : A, ∀ t : ℝ, dist (a₁ : X) (a₂ : X) ≤ 2 * t →
      dist (a₁ : X) (g (f a₂) : X) ≤ 2 * t + (2 + K) * δ)
    (hfg : ∀ b₁ b₂ : B, ∀ t : ℝ, dist (b₁ : Y) (b₂ : Y) ≤ 2 * t →
      dist (b₁ : Y) (f (g b₂) : Y) ≤ 2 * t + (2 + K) * δ) :
    AreAffineInterleaved
      (finsetVietorisRipsFiltration A) (finsetVietorisRipsFiltration B) K δ :=
  (finsetMetricContiguousAffineInterleavingData A B hK hδ f g hf hg hgf hfg).areAffineInterleaved

/-! ### 5. Dowker Row and Column Complexes -/

/-- The Dowker row complex `D_R(A)` of a relation `A : Set (I × J)`, whose faces are the nonempty
finite subsets `σ : Finset I` admitting a common column witness `j : J` such that `(i, j) ∈ A` for
all `i ∈ σ`. Delegates to `PaperLib`'s `PreAbstractSimplicialComplex.dowkerSink`. -/
@[expose] def dowkerRowComplex {I J : Type*} (A : Set (I × J)) :
    PreAbstractSimplicialComplex I :=
  PreAbstractSimplicialComplex.dowkerSink (fun i j ↦ (i, j) ∈ A)

theorem dowkerRowComplex_def {I J : Type*} (A : Set (I × J)) :
    (dowkerRowComplex A).faces = {σ : Finset I | σ.Nonempty ∧ ∃ j : J, ∀ i ∈ σ, (i, j) ∈ A} :=
  PreAbstractSimplicialComplex.dowkerComplex_def _

@[simp, grind =]
theorem mem_dowkerRowComplex_iff {I J : Type*} {A : Set (I × J)} {σ : Finset I} :
    σ ∈ dowkerRowComplex A ↔ σ.Nonempty ∧ ∃ j : J, ∀ i ∈ σ, (i, j) ∈ A :=
  PreAbstractSimplicialComplex.mem_dowkerSink_iff

/-- The Dowker column complex `D_C(A)` of a relation `A : Set (I × J)`, whose faces are the
nonempty finite subsets `τ : Finset J` admitting a common row witness `i : I` such that `(i, j) ∈ A`
for all `j ∈ τ`. Delegates to `PaperLib`'s `PreAbstractSimplicialComplex.dowkerSource`. -/
@[expose] def dowkerColComplex {I J : Type*} (A : Set (I × J)) :
    PreAbstractSimplicialComplex J :=
  PreAbstractSimplicialComplex.dowkerSource (fun i j ↦ (i, j) ∈ A)

theorem dowkerColComplex_def {I J : Type*} (A : Set (I × J)) :
    (dowkerColComplex A).faces = {τ : Finset J | τ.Nonempty ∧ ∃ i : I, ∀ j ∈ τ, (i, j) ∈ A} :=
  PreAbstractSimplicialComplex.dowkerComplex_def _

@[simp, grind =]
theorem mem_dowkerColComplex_iff {I J : Type*} {A : Set (I × J)} {τ : Finset J} :
    τ ∈ dowkerColComplex A ↔ τ.Nonempty ∧ ∃ i : I, ∀ j ∈ τ, (i, j) ∈ A :=
  PreAbstractSimplicialComplex.mem_dowkerSource_iff

/-- The Dowker column witness subcomplex `U_i ⊆ D_C(A)` for a fixed row `i : I`, consisting of all
nonempty finite subsets `τ : Finset J` with `{i} × τ ⊆ A`. -/
def dowkerColWitnessSubcomplex {I J : Type*} (A : Set (I × J)) (i : I) :
    PreAbstractSimplicialComplex J where
  faces := {τ : Finset J | τ.Nonempty ∧ ∀ j ∈ τ, (i, j) ∈ A}
  isRelLowerSet_faces := fun {_} hτ ↦
    ⟨hτ.1, fun _ hρτ hρ ↦ ⟨hρ, fun j hj ↦ hτ.2 j (hρτ hj)⟩⟩

theorem dowkerColWitnessSubcomplex_def {I J : Type*} (A : Set (I × J)) (i : I) :
    (dowkerColWitnessSubcomplex A i).faces =
      {τ : Finset J | τ.Nonempty ∧ ∀ j ∈ τ, (i, j) ∈ A} := by rfl

@[simp, grind =]
theorem mem_dowkerColWitnessSubcomplex_iff {I J : Type*} {A : Set (I × J)} {i : I} {τ : Finset J} :
    τ ∈ dowkerColWitnessSubcomplex A i ↔ τ.Nonempty ∧ ∀ j ∈ τ, (i, j) ∈ A := by rfl

/-- The Dowker row witness subcomplex `V_j ⊆ D_R(A)` for a fixed column `j : J`, consisting of all
nonempty finite subsets `σ : Finset I` with `σ × {j} ⊆ A`. -/
def dowkerRowWitnessSubcomplex {I J : Type*} (A : Set (I × J)) (j : J) :
    PreAbstractSimplicialComplex I where
  faces := {σ : Finset I | σ.Nonempty ∧ ∀ i ∈ σ, (i, j) ∈ A}
  isRelLowerSet_faces := fun {_} hσ ↦
    ⟨hσ.1, fun _ hτσ hτ ↦ ⟨hτ, fun i hi ↦ hσ.2 i (hτσ hi)⟩⟩

theorem dowkerRowWitnessSubcomplex_def {I J : Type*} (A : Set (I × J)) (j : J) :
    (dowkerRowWitnessSubcomplex A j).faces =
      {σ : Finset I | σ.Nonempty ∧ ∀ i ∈ σ, (i, j) ∈ A} := by rfl

@[simp, grind =]
theorem mem_dowkerRowWitnessSubcomplex_iff {I J : Type*} {A : Set (I × J)} {j : J} {σ : Finset I} :
    σ ∈ dowkerRowWitnessSubcomplex A j ↔ σ.Nonempty ∧ ∀ i ∈ σ, (i, j) ∈ A := by rfl

/-- Transpose duality between the Dowker row and column complexes. -/
@[simp]
theorem dowkerRowComplex_swap_eq_dowkerColComplex {I J : Type*} (A : Set (I × J)) :
    dowkerRowComplex (Prod.swap ⁻¹' A) = dowkerColComplex A :=
  PreAbstractSimplicialComplex.dowkerSink_eq_dowkerSource_flip _

/-- Transpose duality between the Dowker column and row complexes. -/
@[simp]
theorem dowkerColComplex_swap_eq_dowkerRowComplex {I J : Type*} (A : Set (I × J)) :
    dowkerColComplex (Prod.swap ⁻¹' A) = dowkerRowComplex A :=
  (PreAbstractSimplicialComplex.dowkerSink_eq_dowkerSource_flip _).symm

/-- Each row-indexed witness complex `U_i = dowkerColWitnessSubcomplex A i` is a subcomplex of the
Dowker column complex `D_C(A)`. -/
theorem dowkerColWitnessSubcomplex_le {I J : Type*} (A : Set (I × J)) (i : I) :
    dowkerColWitnessSubcomplex A i ≤ dowkerColComplex A :=
  fun _ hτ ↦ ⟨hτ.1, ⟨i, hτ.2⟩⟩

/-- Each column-indexed witness complex `V_j = dowkerRowWitnessSubcomplex A j` is a subcomplex of
the Dowker row complex `D_R(A)`. -/
theorem dowkerRowWitnessSubcomplex_le {I J : Type*} (A : Set (I × J)) (j : J) :
    dowkerRowWitnessSubcomplex A j ≤ dowkerRowComplex A :=
  fun _ hσ ↦ ⟨hσ.1, ⟨j, hσ.2⟩⟩

/-- The subcomplexes `U_i = dowkerColWitnessSubcomplex A i` form a cover of the Dowker column
complex `D_C(A)`. -/
theorem iSup_dowkerColWitnessSubcomplex_eq {I J : Type*} (A : Set (I × J)) :
    (⨆ i : I, dowkerColWitnessSubcomplex A i) = dowkerColComplex A := by
  refine le_antisymm (iSup_le (dowkerColWitnessSubcomplex_le A)) (fun τ hτ ↦ ?_)
  obtain ⟨hτ_ne, i, hi⟩ := hτ
  exact le_iSup (dowkerColWitnessSubcomplex A) i ⟨hτ_ne, hi⟩

/-- The subcomplexes `V_j = dowkerRowWitnessSubcomplex A j` form a cover of the Dowker row
complex `D_R(A)`. -/
theorem iSup_dowkerRowWitnessSubcomplex_eq {I J : Type*} (A : Set (I × J)) :
    (⨆ j : J, dowkerRowWitnessSubcomplex A j) = dowkerRowComplex A := by
  refine le_antisymm (iSup_le (dowkerRowWitnessSubcomplex_le A)) (fun σ hσ ↦ ?_)
  obtain ⟨hσ_ne, j, hj⟩ := hσ
  exact le_iSup (dowkerRowWitnessSubcomplex A) j ⟨hσ_ne, hj⟩

/-- Nerve-cover characterization of the Dowker row complex: a finite subset `σ : Finset I` is a
simplex of `dowkerRowComplex A` iff `σ` is nonempty and there exists a column vertex `j : J` common
to all witness subcomplexes `U_i = dowkerColWitnessSubcomplex A i` for `i ∈ σ`. -/
theorem mem_dowkerRowComplex_iff_nonempty_inter {I J : Type*} {A : Set (I × J)} {σ : Finset I} :
    σ ∈ dowkerRowComplex A ↔
      σ.Nonempty ∧ ∃ j : J, ∀ i ∈ σ, ({j} : Finset J) ∈ dowkerColWitnessSubcomplex A i := by
  simp [mem_dowkerRowComplex_iff, mem_dowkerColWitnessSubcomplex_iff]

/-- Nerve-cover characterization of the Dowker column complex: a finite subset `τ : Finset J` is a
simplex of `dowkerColComplex A` iff `τ` is nonempty and there exists a row vertex `i : I` common
to all witness subcomplexes `V_j = dowkerRowWitnessSubcomplex A j` for `j ∈ τ`. -/
theorem mem_dowkerColComplex_iff_nonempty_inter {I J : Type*} {A : Set (I × J)} {τ : Finset J} :
    τ ∈ dowkerColComplex A ↔
      τ.Nonempty ∧ ∃ i : I, ∀ j ∈ τ, ({i} : Finset I) ∈ dowkerRowWitnessSubcomplex A j := by
  simp [mem_dowkerColComplex_iff, mem_dowkerRowWitnessSubcomplex_iff]

end Papers.arxiv_2606_02841

end
