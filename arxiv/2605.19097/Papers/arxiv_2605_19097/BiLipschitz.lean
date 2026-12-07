module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhash Chandra, "Some topological
   properties and bi-Lipschitz equivalence of graph-directed attractors", arXiv:2605.19097,
   https://arxiv.org/abs/2605.19097. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19097.Basic

/-!
# Bi-Lipschitz Equivalence and Symbolic Coding of Graph-Directed Attractors

Formalization of `main.tex` lines 453–564 of Subhash Chandra,
*Some topological properties and bi-Lipschitz equivalence of graph-directed attractors*
(`arXiv:2605.19097v2`).

## Main declarations

- `AreBiLipschitzEquiv` (with `.refl`, `.symm`, `.trans`, `.of_nonempty_subsingleton`,
  `.image_of_biLipschitzOnWith`, `.image_of_biLipschitzWith`, `.exists_pos_dist_lower_bound`,
  `.union_of_isCompact_disjoint`, `.biUnion_of_isCompact_pairwiseDisjoint`): bi-Lipschitz
  equivalence of subsets of $\mathbb{R}^d$ and its compact-disjoint-union calculus.
- `codingEquivOfSSC`, `GraphDirectedIFS.sscSep`, `exists_common_prefix_and_sep_of_ne`: symbolic
  coding bijection, positive cylinder separation, and common-prefix branching under SSC.
- `codingTransferEquiv`, `lipschitzWith_codingTransferEquiv`, `theorem_2_4`: canonical coding
  transfer $\Phi_i : A_i \simeq B_i$ and its Lipschitz continuity.
- `theorem_2_5`: bi-Lipschitz equivalence $A_i \simeq B_i$ under SSC, BDP, and equal word
  upper/lower Lipschitz constants $\mathrm{Lip}^\pm(S_w) = \mathrm{Lip}^\pm(L_w)$.
- `anisotropicContraction`, `biLipschitzWith_anisotropicContraction`,
  `lipschitzSeminorm_iterate_anisotropicContraction`,
  `lowerLipschitzConst_iterate_anisotropicContraction`, `anisotropicGDIFS`,
  `isBiLipschitzGDIFS_anisotropicGDIFS`, `not_satisfiesBDP_anisotropicGDIFS`: planar contraction
  $S(x, y) = (x / 2, y / 3)$ satisfying `IsBiLipschitzGDIFS` while failing `SatisfiesBDP`.

## Source correspondence

- Theorem 2.4 (`main.tex` lines 453–471): `codingEquivOfSSC`,
  `exists_common_prefix_and_sep_of_ne`, `codingTransferEquiv`,
  `lipschitzWith_codingTransferEquiv`, and `theorem_2_4`.
- Theorem 2.5 (`main.tex` lines 473–516): `theorem_2_5`.
- Remark 2.6 (`main.tex` lines 519–564): `anisotropicContraction`,
  `biLipschitzWith_anisotropicContraction`, `lipschitzSeminorm_iterate_anisotropicContraction`,
  `lowerLipschitzConst_iterate_anisotropicContraction`, `anisotropicGDIFS`,
  `isBiLipschitzGDIFS_anisotropicGDIFS`, and `not_satisfiesBDP_anisotropicGDIFS`.

## Formalization Notes

- In `theorem_2_4` (Theorem 2.4, `main.tex` lines 453–471), the contractions $f_e$ of the second
  GDIFS are only assumed upper-Lipschitz ($\|f_e(x) - f_e(y)\| \le l'_e \|x - y\|$). Without
  injectivity of each $f_e$ on $B_{T(e)}$, a constant contraction satisfies SSC on a multi-edge
  graph yet maps a two-point cylinder decomposition onto a single point, making the symbolic coding
  map into $B_i$ non-injective (see `Counterexamples.lean`). Adding the minimal hypothesis
  `∀ e : Gamma, Set.InjOn (𝒢'.S e) (𝒢'.attractor (𝒢'.T e))` makes the proof on `main.tex` lines
  460–470 exact.
-/

public section

open Dynamics Filter Function Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2605_19097

/-! ### Bi-Lipschitz Equivalence of Euclidean Subsets -/

/-- Two subsets $A, B \subseteq \mathbb{R}^d$ are *bi-Lipschitz equivalent* if there exists a
bijection $e : A \simeq B$ that is $(c_1, c_2)$-bi-Lipschitz with $c_1 > 0$. -/
def AreBiLipschitzEquiv {d : ℕ} (A B : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ (e : A ≃ B) (c₁ c₂ : ℝ≥0), 0 < c₁ ∧ BiLipschitzWith c₁ c₂ e

theorem areBiLipschitzEquiv_def {d : ℕ} (A B : Set (EuclideanSpace ℝ (Fin d))) :
    AreBiLipschitzEquiv A B =
      (∃ (e : A ≃ B) (c₁ c₂ : ℝ≥0), 0 < c₁ ∧ BiLipschitzWith c₁ c₂ e) := by rfl

namespace AreBiLipschitzEquiv
variable {d : ℕ} {A B C : Set (EuclideanSpace ℝ (Fin d))}

/-- Reflexivity of bi-Lipschitz equivalence on $\mathbb{R}^d$. -/
theorem refl (A : Set (EuclideanSpace ℝ (Fin d))) : AreBiLipschitzEquiv A A :=
  ⟨Equiv.refl A, 1, 1, zero_lt_one, BiLipschitzWith.id⟩

/-- Symmetry of bi-Lipschitz equivalence on $\mathbb{R}^d$. -/
theorem symm (h : AreBiLipschitzEquiv A B) : AreBiLipschitzEquiv B A := by
  obtain ⟨e, c₁, c₂, -, he⟩ := h
  exact ⟨e.symm, max c₂ 1, c₁, zero_lt_one.trans_le (le_max_right c₂ 1),
    (e.biLipschitzWith_symm he).mono (le_max_left c₂ 1) le_rfl⟩

/-- Nonemptiness is preserved by bi-Lipschitz equivalence. -/
theorem nonempty_iff (h : AreBiLipschitzEquiv A B) : A.Nonempty ↔ B.Nonempty := by
  obtain ⟨e, -, -, -, -⟩ := h
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨(e ⟨a, ha⟩).1, (e ⟨a, ha⟩).2⟩,
    fun ⟨b, hb⟩ ↦ ⟨(e.symm ⟨b, hb⟩).1, (e.symm ⟨b, hb⟩).2⟩⟩

/-- Transitivity of bi-Lipschitz equivalence on $\mathbb{R}^d$. -/
theorem trans (h₁ : AreBiLipschitzEquiv A B) (h₂ : AreBiLipschitzEquiv B C) :
    AreBiLipschitzEquiv A C := by
  obtain ⟨e₁, c₁, c₂, hc₁, he₁⟩ := h₁; obtain ⟨e₂, d₁, d₂, hd₁, he₂⟩ := h₂
  exact ⟨e₁.trans e₂, c₁ * d₁, d₂ * c₂, mul_pos hc₁ hd₁, he₂.comp he₁⟩

/-- Any two nonempty subsingleton subsets of $\mathbb{R}^d$ are bi-Lipschitz equivalent. -/
theorem of_nonempty_subsingleton (hA_ne : A.Nonempty) (hA_sub : A.Subsingleton)
    (hB_ne : B.Nonempty) (hB_sub : B.Subsingleton) : AreBiLipschitzEquiv A B := by
  obtain ⟨a, ha⟩ := hA_ne; obtain ⟨b, hb⟩ := hB_ne
  exact ⟨⟨fun _ ↦ ⟨b, hb⟩, fun _ ↦ ⟨a, ha⟩, fun ⟨_, hx⟩ ↦ Subtype.ext (hA_sub ha hx),
    fun ⟨_, hy⟩ ↦ Subtype.ext (hB_sub hb hy)⟩, 1, 1, zero_lt_one,
    biLipschitzWith_iff_dist.mpr fun x y ↦ by rw [Subtype.ext (hA_sub x.2 y.2)]; simp⟩

/-- A map that is bi-Lipschitz on $A$ induces a bi-Lipschitz equivalence $A \simeq f(A)$. -/
theorem image_of_biLipschitzOnWith {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c₁ c₂ : ℝ≥0} (hc₁ : 0 < c₁) (hf : BiLipschitzOnWith c₁ c₂ f A) :
    AreBiLipschitzEquiv A (f '' A) := by
  classical
  have hmem : ∀ x : A, ∃ z ∈ A, f z = f x.1 := fun x ↦ ⟨x.1, x.2, rfl⟩
  exact ⟨⟨fun x ↦ ⟨f x.1, x.1, x.2, rfl⟩,
    fun y ↦ ⟨Classical.choose y.2, (Classical.choose_spec y.2).1⟩,
    fun x ↦ Subtype.ext (hf.injOn (Classical.choose_spec (hmem x)).1 x.2
      (Classical.choose_spec (hmem x)).2),
    fun y ↦ Subtype.ext (Classical.choose_spec y.2).2⟩, c₁, c₂, hc₁,
    biLipschitzWith_iff_dist.mpr fun x y ↦ biLipschitzOnWith_iff_dist.mp hf x.1 x.2 y.1 y.2⟩

/-- A globally bi-Lipschitz map $f$ induces a bi-Lipschitz equivalence $A \simeq f(A)$. -/
theorem image_of_biLipschitzWith (A : Set (EuclideanSpace ℝ (Fin d)))
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {c₁ c₂ : ℝ≥0}
    (hc₁ : 0 < c₁) (hf : BiLipschitzWith c₁ c₂ f) : AreBiLipschitzEquiv A (f '' A) :=
  image_of_biLipschitzOnWith hc₁ hf.biLipschitzOnWith

/-- Disjoint nonempty compact subsets of $\mathbb{R}^d$ lie at strictly positive distance. -/
theorem exists_pos_dist_lower_bound {K₁ K₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hne₁ : K₁.Nonempty) (hne₂ : K₂.Nonempty)
    (hdisj : Disjoint K₁ K₂) : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K₁, ∀ y ∈ K₂, δ ≤ dist x y := by
  let g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦ dist p.1 p.2
  obtain ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀⟩, heq⟩ :=
    ((hK₁.prod hK₂).image continuous_dist).sInf_mem ((hne₁.prod hne₂).image g)
  have hpos : 0 < dist x₀ y₀ :=
    dist_pos.mpr fun h ↦ disjoint_left.mp hdisj hx₀ (h ▸ hy₀)
  refine ⟨sInf (g '' (K₁ ×ˢ K₂)), ?_, fun x hx y hy ↦ ?_⟩
  · rwa [← heq]
  · exact csInf_le ⟨0, by rintro _ ⟨⟨_, _⟩, -, rfl⟩; exact dist_nonneg⟩ ⟨(x, y), ⟨hx, hy⟩, rfl⟩

end AreBiLipschitzEquiv

/-- Positive distance separation between two compact disjoint nonempty Euclidean subsets (defaulting
to `1` otherwise). -/
noncomputable def compactPairSep {d : ℕ} (U V : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  @dite ℝ (IsCompact U ∧ IsCompact V ∧ U.Nonempty ∧ V.Nonempty ∧ Disjoint U V)
    (Classical.propDecidable _) (fun h ↦ Classical.choose
      (AreBiLipschitzEquiv.exists_pos_dist_lower_bound h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2))
    (fun _ ↦ 1)

/-- Positivity of `compactPairSep`. -/
theorem compactPairSep_pos {d : ℕ} (U V : Set (EuclideanSpace ℝ (Fin d))) :
    0 < compactPairSep U V := by
  dsimp only [compactPairSep]; split
  · next h => exact (Classical.choose_spec (AreBiLipschitzEquiv.exists_pos_dist_lower_bound
      h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)).1
  · exact zero_lt_one

/-- Lower bound `compactPairSep U V ≤ dist u v` for points in disjoint compact sets `U` and `V`. -/
theorem compactPairSep_le {d : ℕ} {U V : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsCompact U) (hV : IsCompact V) (hd : Disjoint U V)
    {u v : EuclideanSpace ℝ (Fin d)} (hu : u ∈ U) (hv : v ∈ V) :
    compactPairSep U V ≤ dist u v := by
  have hcond : IsCompact U ∧ IsCompact V ∧ U.Nonempty ∧ V.Nonempty ∧ Disjoint U V :=
    ⟨hU, hV, ⟨u, hu⟩, ⟨v, hv⟩, hd⟩
  dsimp only [compactPairSep]; rw [dite_eq_left hcond]
  exact (Classical.choose_spec (AreBiLipschitzEquiv.exists_pos_dist_lower_bound
    hU hV ⟨u, hu⟩ ⟨v, hv⟩ hd)).2 u hu v hv

private theorem real_le_max_toNNReal (x : ℝ) (a b : ℝ≥0) :
    x ≤ (max (max a b) (Real.toNNReal x) : ℝ≥0) := by
  by_cases hx : 0 ≤ x
  · exact (Real.coe_toNNReal x hx).symm.trans_le (NNReal.coe_le_coe.mpr (le_max_right _ _))
  · exact (le_of_not_ge hx).trans (NNReal.coe_nonneg _)

private theorem diam_cross_bound {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : Bornology.IsBounded S) {x y a b : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S) (hy : y ∈ S)
    {δ : ℝ} (hδ : 0 < δ) (hab : δ ≤ dist a b) {C : ℝ≥0} (hC : max (Metric.diam S) 1 * δ⁻¹ ≤ C) :
    dist x y ≤ C * dist a b := by
  set M := max (Metric.diam S) 1
  calc dist x y ≤ M := (Metric.dist_le_diam_of_mem hS hx hy).trans (le_max_left _ 1)
    _ = (M * δ⁻¹) * δ := by field_simp [hδ.ne']
    _ ≤ (M * δ⁻¹) * dist a b := mul_le_mul_of_nonneg_left hab (by positivity)
    _ ≤ C * dist a b := mul_le_mul_of_nonneg_right hC dist_nonneg

namespace AreBiLipschitzEquiv

/-- Disjoint unions of pairwise bi-Lipschitz equivalent compact sets in $\mathbb{R}^d$ are
bi-Lipschitz equivalent. -/
theorem union_of_isCompact_disjoint {d : ℕ} {X₁ X₂ Y₁ Y₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hX₁ : IsCompact X₁) (hX₂ : IsCompact X₂) (hdisjX : Disjoint X₁ X₂)
    (hY₁ : IsCompact Y₁) (hY₂ : IsCompact Y₂) (hdisjY : Disjoint Y₁ Y₂)
    (he₁ : AreBiLipschitzEquiv X₁ Y₁) (he₂ : AreBiLipschitzEquiv X₂ Y₂) :
    AreBiLipschitzEquiv (X₁ ∪ X₂) (Y₁ ∪ Y₂) := by
  classical
  obtain ⟨e₁, a₁, b₁, ha₁, hbi₁⟩ := he₁; obtain ⟨e₂, a₂, b₂, ha₂, hbi₂⟩ := he₂
  by_cases hne₁ : X₁.Nonempty
  · by_cases hne₂ : X₂.Nonempty
    · let c₁ : ℝ≥0 := max (max a₁ a₂)
        (Real.toNNReal (max (Metric.diam (X₁ ∪ X₂)) 1 * (compactPairSep Y₁ Y₂)⁻¹))
      let c₂ : ℝ≥0 := max (max b₁ b₂)
        (Real.toNNReal (max (Metric.diam (Y₁ ∪ Y₂)) 1 * (compactPairSep X₁ X₂)⁻¹))
      let e := ((Equiv.Set.union hdisjX).trans (Equiv.sumCongr e₁ e₂)).trans
        (Equiv.Set.union hdisjY).symm
      have heL : ∀ u : ↥X₁, (e ⟨u.1, Or.inl u.2⟩).1 = (e₁ u).1 :=
        fun u ↦ by simp [e, Equiv.Set.union_apply_left]
      have heR : ∀ u : ↥X₂, (e ⟨u.1, Or.inr u.2⟩).1 = (e₂ u).1 :=
        fun u ↦ by simp [e, Equiv.Set.union_apply_right]
      have hcr : ∀ (u : ↥X₁) (v : ↥X₂), dist u.1 v.1 ≤ c₁ * dist (e₁ u).1 (e₂ v).1 ∧
          dist (e₁ u).1 (e₂ v).1 ≤ c₂ * dist u.1 v.1 := fun u v ↦
        ⟨diam_cross_bound (hX₁.union hX₂).isBounded (Or.inl u.2) (Or.inr v.2)
          (compactPairSep_pos Y₁ Y₂) (compactPairSep_le hY₁ hY₂ hdisjY (e₁ u).2 (e₂ v).2)
          (real_le_max_toNNReal _ _ _),
         diam_cross_bound (hY₁.union hY₂).isBounded (Or.inl (e₁ u).2) (Or.inr (e₂ v).2)
          (compactPairSep_pos X₁ X₂) (compactPairSep_le hX₁ hX₂ hdisjX u.2 v.2)
          (real_le_max_toNNReal _ _ _)⟩
      refine ⟨e, c₁, c₂, ha₁.trans_le ((le_max_left a₁ a₂).trans (le_max_left _ _)),
        biLipschitzWith_iff_dist.mpr fun x y ↦ ?_⟩
      simp only [Subtype.dist_eq]; rcases x with ⟨x, hx | hx⟩ <;> rcases y with ⟨y, hy | hy⟩
      · rw [heL ⟨x, hx⟩, heL ⟨y, hy⟩]; exact biLipschitzWith_iff_dist.mp (hbi₁.mono
          ((le_max_left a₁ a₂).trans (le_max_left _ _))
          ((le_max_left b₁ b₂).trans (le_max_left _ _))) ⟨x, hx⟩ ⟨y, hy⟩
      · rw [heL ⟨x, hx⟩, heR ⟨y, hy⟩]; exact hcr ⟨x, hx⟩ ⟨y, hy⟩
      · rw [heR ⟨x, hx⟩, heL ⟨y, hy⟩, dist_comm x y, dist_comm (e₂ _).1 (e₁ _).1]
        exact hcr ⟨y, hy⟩ ⟨x, hx⟩
      · rw [heR ⟨x, hx⟩, heR ⟨y, hy⟩]; exact biLipschitzWith_iff_dist.mp (hbi₂.mono
          ((le_max_right a₁ a₂).trans (le_max_left _ _))
          ((le_max_right b₁ b₂).trans (le_max_left _ _))) ⟨x, hx⟩ ⟨y, hy⟩
    · have hY₂ : Y₂ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦
        hne₂ ⟨_, (e₂.symm ⟨y, hy⟩).2⟩
      simpa [Set.not_nonempty_iff_eq_empty.mp hne₂, hY₂] using ⟨e₁, a₁, b₁, ha₁, hbi₁⟩
  · have hY₁ : Y₁ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦
      hne₁ ⟨_, (e₁.symm ⟨y, hy⟩).2⟩
    simpa [Set.not_nonempty_iff_eq_empty.mp hne₁, hY₁] using ⟨e₂, a₂, b₂, ha₂, hbi₂⟩

/-- Finite pairwise-disjoint unions of compact bi-Lipschitz equivalent sets in $\mathbb{R}^d$ are
bi-Lipschitz equivalent. -/
theorem biUnion_of_isCompact_pairwiseDisjoint {ι : Type*} {d : ℕ}
    (s : Finset ι) {X Y : ι → Set (EuclideanSpace ℝ (Fin d))}
    (hXc : ∀ k ∈ s, IsCompact (X k)) (hYc : ∀ k ∈ s, IsCompact (Y k))
    (hXd : (s : Set ι).PairwiseDisjoint X) (hYd : (s : Set ι).PairwiseDisjoint Y)
    (heq : ∀ k ∈ s, AreBiLipschitzEquiv (X k) (Y k)) :
    AreBiLipschitzEquiv (⋃ k ∈ s, X k) (⋃ k ∈ s, Y k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using refl ∅
  | insert k₀ s hk₀ ih =>
      rw [Finset.set_biUnion_insert, Finset.set_biUnion_insert]
      have hs := Finset.subset_insert k₀ s
      exact union_of_isCompact_disjoint (hXc k₀ (Finset.mem_insert_self _ _))
        (s.isCompact_biUnion fun k hk ↦ hXc k (hs hk))
        (Set.disjoint_iUnion₂_right.mpr fun k hk ↦
          hXd (Finset.mem_insert_self _ _) (hs hk) (fun h ↦ hk₀ (h ▸ hk)))
        (hYc k₀ (Finset.mem_insert_self _ _)) (s.isCompact_biUnion fun k hk ↦ hYc k (hs hk))
        (Set.disjoint_iUnion₂_right.mpr fun k hk ↦
          hYd (Finset.mem_insert_self _ _) (hs hk) (fun h ↦ hk₀ (h ▸ hk)))
        (heq k₀ (Finset.mem_insert_self _ _))
        (ih (fun k hk ↦ hXc k (hs hk)) (fun k hk ↦ hYc k (hs hk))
          (hXd.subset hs) (hYd.subset hs) (fun k hk ↦ heq k (hs hk)))

end AreBiLipschitzEquiv

/-! ### SSC Coding Uniqueness and Cylinder Separation -/

/-- Infinite admissible paths starting at vertex $i \in V$ in a GDIFS `𝒢`. -/
abbrev InfiniteGDPathFrom {V Gamma : Type*} [Fintype V] [DecidableEq V]
    [Fintype Gamma] [DecidableEq Gamma] {d : ℕ} (𝒢 : GraphDirectedIFS V Gamma d) (i : V) :
    Type _ := InfiniteGDPath 𝒢.I 𝒢.T i

namespace InfiniteGDPath
variable {V Gamma : Type*} {I T : Gamma → V} {i : V}

/-- Shift of an infinite admissible path by $m$ steps, starting at `σ.vertex m`. -/
def drop (σ : InfiniteGDPath I T i) (m : ℕ) : InfiniteGDPath I T (σ.vertex m) where
  edge k := σ.edge (m + k); init_zero := by simpa using σ.init_edge m
  chain k := by simpa [Nat.add_assoc] using σ.chain (m + k)

@[simp] theorem drop_edge (σ : InfiniteGDPath I T i) (m k : ℕ) :
    (σ.drop m).edge k = σ.edge (m + k) := by rfl

/-- Prefix splitting `σ.prefix (m + n) = σ.prefix m ++ (σ.drop m).prefix n`. -/
theorem prefix_add (σ : InfiniteGDPath I T i) (m n : ℕ) :
    σ.prefix (m + n) = σ.prefix m ++ (σ.drop m).prefix n := by
  induction n with
  | zero => simp [prefix_zero]
  | succ n ih => rw [← Nat.add_assoc, prefix_succ, ih, prefix_succ, List.append_assoc, drop_edge]

/-- Equivalence of infinite admissible path spaces across equal graph Incidence maps `(I, T)`. -/
def castGraph {I' T' : Gamma → V} (hI : I = I') (hT : T = T') :
    InfiniteGDPath I T i ≃ InfiniteGDPath I' T' i where
  toFun σ := ⟨σ.edge, hI ▸ σ.init_zero, fun m ↦ hI ▸ hT ▸ σ.chain m⟩
  invFun σ := ⟨σ.edge, hI.symm ▸ σ.init_zero, fun m ↦ hI.symm ▸ hT.symm ▸ σ.chain m⟩
  left_inv _ := rfl; right_inv _ := rfl

@[simp] theorem castGraph_edge {I' T' : Gamma → V} (hI : I = I') (hT : T = T')
    (σ : InfiniteGDPath I T i) : (σ.castGraph hI hT).edge = σ.edge := by rfl

@[simp] theorem castGraph_prefix {I' T' : Gamma → V} (hI : I = I') (hT : T = T')
    (σ : InfiniteGDPath I T i) (m : ℕ) : (σ.castGraph hI hT).prefix m = σ.prefix m := by rfl

end InfiniteGDPath

section GDIFSDefs
variable {V Gamma : Type*} [Fintype V] [DecidableEq V] [Fintype Gamma] [DecidableEq Gamma] {d : ℕ}

namespace GraphDirectedIFS
variable (𝒢 : GraphDirectedIFS V Gamma d)

/-- Word maps `gdWordMap 𝒢.S w` are injective whenever every edge contraction `𝒢.S e` is. -/
theorem injective_gdWordMap (hinj : ∀ e : Gamma, Function.Injective (𝒢.S e)) :
    ∀ w : List Gamma, Function.Injective (gdWordMap 𝒢.S w)
  | [] => Function.injective_id
  | e :: u => (hinj e).comp (injective_gdWordMap hinj u)

/-- Word maps `gdWordMap 𝒢.S w` are injective on `𝒢.attractor (gdPathTerm 𝒢.T i w)` for every
admissible word `w` starting at `i` whenever each edge map `𝒢.S e` is injective on
`𝒢.attractor (𝒢.T e)`. -/
theorem injOn_gdWordMap (hinj : ∀ e : Gamma, Set.InjOn (𝒢.S e) (𝒢.attractor (𝒢.T e))) :
    ∀ {i : V} {w : List Gamma}, IsAdmissibleGDFrom 𝒢.I 𝒢.T i w →
      Set.InjOn (gdWordMap 𝒢.S w) (𝒢.attractor (gdPathTerm 𝒢.T i w))
  | _, [], _ => Set.injOn_id _
  | _, e :: u, hw => by
      intro x hx y hy hxy
      rw [gdPathTerm_cons] at hx hy
      rw [gdWordMap_cons, comp_apply, comp_apply] at hxy
      have hx' : gdWordMap 𝒢.S u x ∈ 𝒢.attractor (𝒢.T e) :=
        𝒢.gdCell_subset_attractor hw.2 ⟨x, hx, rfl⟩
      have hy' : gdWordMap 𝒢.S u y ∈ 𝒢.attractor (𝒢.T e) :=
        𝒢.gdCell_subset_attractor hw.2 ⟨y, hy, rfl⟩
      exact injOn_gdWordMap hinj hw.2 hx hy (hinj e hx' hy' hxy)

/-- First branching index `m` of two distinct infinite admissible paths `σ ≠ τ` from `i`. -/
theorem exists_common_prefix_of_ne_path {i : V} {σ τ : InfiniteGDPath 𝒢.I 𝒢.T i} (hne : σ ≠ τ) :
    ∃ (m : ℕ) (e e' : Gamma), σ.prefix m = τ.prefix m ∧ σ.edge m = e ∧ τ.edge m = e' ∧
      e ∈ gdEdgesFrom 𝒢.I (gdPathTerm 𝒢.T i (σ.prefix m)) ∧
      e' ∈ gdEdgesFrom 𝒢.I (gdPathTerm 𝒢.T i (σ.prefix m)) ∧ e ≠ e' := by
  have hex : ∃ k : ℕ, σ.edge k ≠ τ.edge k := by
    by_contra hall; push Not at hall; exact hne (InfiniteGDPath.ext (funext hall))
  classical
  let m := Nat.find hex
  have hpre : σ.prefix m = τ.prefix m :=
    List.map_congr_left fun k hk ↦ not_ne_iff.mp (Nat.find_min hex (List.mem_range.mp hk))
  exact ⟨m, σ.edge m, τ.edge m, hpre, rfl, rfl, by rw [σ.gdPathTerm_prefix m]; exact σ.init_edge m,
    by rw [hpre, τ.gdPathTerm_prefix m]; exact τ.init_edge m, Nat.find_spec hex⟩

/-- Decomposition `𝒢.codingLimit σ = gdWordMap 𝒢.S (σ.prefix m) (𝒢.codingLimit (σ.drop m))`. -/
theorem codingLimit_eq_gdWordMap_drop {i : V} (σ : InfiniteGDPath 𝒢.I 𝒢.T i) (m : ℕ) :
    𝒢.codingLimit σ = gdWordMap 𝒢.S (σ.prefix m) (𝒢.codingLimit (σ.drop m)) := by
  have h1 : Tendsto (fun n ↦ gdWordMap 𝒢.S (σ.prefix (m + n)) 0) atTop (𝓝 (𝒢.codingLimit σ)) := by
    simp_rw [Nat.add_comm m]
    exact (𝒢.tendsto_gdWordMap_prefix_zero σ).comp (tendsto_add_atTop_nat m)
  have h2 : Tendsto (fun n ↦ gdWordMap 𝒢.S (σ.prefix (m + n)) 0) atTop
      (𝓝 (gdWordMap 𝒢.S (σ.prefix m) (𝒢.codingLimit (σ.drop m)))) := by
    have heq : (fun n ↦ gdWordMap 𝒢.S (σ.prefix (m + n)) 0) =
        fun n ↦ gdWordMap 𝒢.S (σ.prefix m) (gdWordMap 𝒢.S ((σ.drop m).prefix n) 0) := by
      ext n; rw [σ.prefix_add m n, gdWordMap_append, comp_apply]
    rw [heq]; exact ((𝒢.lipschitzWith_gdWordMap (σ.prefix m)).continuous.tendsto _).comp
      (𝒢.tendsto_gdWordMap_prefix_zero (σ.drop m))
  exact tendsto_nhds_unique h1 h2

/-- Branch decomposition `𝒢.codingLimit σ = gdWordMap 𝒢.S (σ.prefix m) (𝒢.S (σ.edge m) ...)`. -/
theorem codingLimit_eq_gdWordMap_branch {i : V} (σ : InfiniteGDPath 𝒢.I 𝒢.T i) (m : ℕ) :
    𝒢.codingLimit σ =
      gdWordMap 𝒢.S (σ.prefix m) (𝒢.S (σ.edge m) (𝒢.codingLimit (σ.drop (m + 1)))) := by
  rw [𝒢.codingLimit_eq_gdWordMap_drop σ (m + 1), σ.prefix_succ, gdWordMap_append, comp_apply,
    gdWordMap_singleton]


private noncomputable def cylinderPairDist (p : Gamma × Gamma) : ℝ :=
  sInf ((fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ dist q.1 q.2) ''
    ((𝒢.S p.1 '' 𝒢.attractor (𝒢.T p.1)) ×ˢ (𝒢.S p.2 '' 𝒢.attractor (𝒢.T p.2))))

/-- Minimum Euclidean distance between distinct sibling cylinder images $S_e(A_{T(e)})$ and
$S_{e'}(A_{T(e')})$ sharing an initial vertex (defaulting to `1` if no vertex branches). -/
noncomputable def sscSep : ℝ :=
  let P : Finset (Gamma × Gamma) := Finset.univ.filter fun p ↦ 𝒢.I p.1 = 𝒢.I p.2 ∧ p.1 ≠ p.2
  if hP : P.Nonempty then P.inf' hP 𝒢.cylinderPairDist else 1

/-- Under SSC, the minimum cylinder separation `𝒢.sscSep` is strictly positive. -/
theorem sscSep_pos (hssc : 𝒢.SatisfiesSSC) : 0 < 𝒢.sscSep := by
  dsimp only [sscSep]; split_ifs with hP
  · rw [Finset.lt_inf'_iff]; intro p hp; obtain ⟨hsrc, hne⟩ := (Finset.mem_filter.mp hp).2
    obtain ⟨⟨u, v⟩, ⟨hu, hv⟩, heq⟩ :=
      ((((𝒢.isCompact_attractor (𝒢.T p.1)).image (𝒢.lipschitzWith p.1).continuous).prod
        ((𝒢.isCompact_attractor (𝒢.T p.2)).image (𝒢.lipschitzWith p.2).continuous)).image
        continuous_dist).sInf_mem
        ((((𝒢.attractor_nonempty (𝒢.T p.1)).image (𝒢.S p.1)).prod
          ((𝒢.attractor_nonempty (𝒢.T p.2)).image (𝒢.S p.2))).image fun q ↦ dist q.1 q.2)
    change 0 < sInf ((fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      dist q.1 q.2) '' _); rw [← heq]
    exact dist_pos.mpr fun huv ↦
      disjoint_left.mp (hssc (𝒢.I p.1) p.1 p.2 rfl hsrc.symm hne) hu (huv ▸ hv)
  · exact zero_lt_one

/-- Lower bound `𝒢.sscSep ≤ ‖𝒢.S e y - 𝒢.S e' y'‖` for distinct edges `e ≠ e'` from `k`. -/
theorem sscSep_le_norm_sub {k : V} {e e' : Gamma} (he : e ∈ gdEdgesFrom 𝒢.I k)
    (he' : e' ∈ gdEdgesFrom 𝒢.I k) (hne : e ≠ e') {y y' : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ 𝒢.attractor (𝒢.T e)) (hy' : y' ∈ 𝒢.attractor (𝒢.T e')) :
    𝒢.sscSep ≤ ‖𝒢.S e y - 𝒢.S e' y'‖ := by
  let P : Finset (Gamma × Gamma) := Finset.univ.filter fun p ↦ 𝒢.I p.1 = 𝒢.I p.2 ∧ p.1 ≠ p.2
  have hp : (e, e') ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.trans he'.symm, hne⟩
  have hP : P.Nonempty := ⟨(e, e'), hp⟩
  rw [show 𝒢.sscSep = P.inf' hP 𝒢.cylinderPairDist by simp only [sscSep, P, hP, ↓reduceDIte],
    ← dist_eq_norm]
  exact (Finset.inf'_le 𝒢.cylinderPairDist hp).trans
    (csInf_le ⟨0, by rintro _ ⟨⟨_, _⟩, -, rfl⟩; exact dist_nonneg⟩
      ⟨(𝒢.S e y, 𝒢.S e' y'), ⟨⟨y, hy, rfl⟩, ⟨y', hy', rfl⟩⟩, rfl⟩)

/-- Under SSC and edge injectivity on target attractors, `𝒢.codingLimit` is injective at every
vertex. -/
theorem codingLimit_injective (hssc : 𝒢.SatisfiesSSC)
    (hinj : ∀ e : Gamma, Set.InjOn (𝒢.S e) (𝒢.attractor (𝒢.T e))) (i : V) :
    Function.Injective (𝒢.codingLimit (i := i)) := by
  intro σ τ heq; by_contra hne
  obtain ⟨m, e, e', hpre, rfl, rfl, he, he', hee'⟩ := 𝒢.exists_common_prefix_of_ne_path hne
  have hterm : gdPathTerm 𝒢.T i (σ.prefix m) = 𝒢.I (σ.edge m) := by
    rw [σ.gdPathTerm_prefix m, σ.init_edge m]
  have hterm' : gdPathTerm 𝒢.T i (σ.prefix m) = 𝒢.I (τ.edge m) := by
    rw [hpre, τ.gdPathTerm_prefix m, τ.init_edge m]
  have ha : 𝒢.S (σ.edge m) (𝒢.codingLimit (σ.drop (m + 1))) ∈
      𝒢.attractor (gdPathTerm 𝒢.T i (σ.prefix m)) := by
    rw [hterm, 𝒢.attractor_eq_biUnion_edgesFrom]
    exact mem_iUnion₂.mpr ⟨σ.edge m, rfl, _, 𝒢.codingLimit_mem_attractor _, rfl⟩
  have hb : 𝒢.S (τ.edge m) (𝒢.codingLimit (τ.drop (m + 1))) ∈
      𝒢.attractor (gdPathTerm 𝒢.T i (σ.prefix m)) := by
    rw [hterm', 𝒢.attractor_eq_biUnion_edgesFrom]
    exact mem_iUnion₂.mpr ⟨τ.edge m, rfl, _, 𝒢.codingLimit_mem_attractor _, rfl⟩
  have hS_eq := 𝒢.injOn_gdWordMap hinj (σ.isAdmissibleGDFrom_prefix m) ha hb
    ((𝒢.codingLimit_eq_gdWordMap_branch σ m).symm.trans (heq.trans
      (by rw [𝒢.codingLimit_eq_gdWordMap_branch τ m, ← hpre])))
  have hmem : 𝒢.S (τ.edge m) (𝒢.codingLimit (τ.drop (m + 1))) ∈
      𝒢.S (τ.edge m) '' 𝒢.attractor (𝒢.T (τ.edge m)) := ⟨_, 𝒢.codingLimit_mem_attractor _, rfl⟩
  exact disjoint_left.mp (hssc _ _ _ he he' hee')
    ⟨_, 𝒢.codingLimit_mem_attractor _, rfl⟩ (hS_eq ▸ hmem)

end GraphDirectedIFS


/-- Symbolic coding bijection `InfiniteGDPathFrom 𝒢 i ≃ 𝒢.attractor i` under SSC and edge
injectivity on target attractors. -/
noncomputable def codingEquivOfSSC (𝒢 : GraphDirectedIFS V Gamma d) (hssc : 𝒢.SatisfiesSSC)
    (hinj : ∀ e : Gamma, Set.InjOn (𝒢.S e) (𝒢.attractor (𝒢.T e))) (i : V) :
    InfiniteGDPathFrom 𝒢 i ≃ 𝒢.attractor i :=
  Equiv.ofBijective (fun σ ↦ ⟨𝒢.codingLimit σ, 𝒢.codingLimit_mem_attractor σ⟩)
    ⟨fun _ _ h ↦ 𝒢.codingLimit_injective hssc hinj i (Subtype.ext_iff.mp h), fun ⟨_, hx⟩ ↦
      let ⟨σ, hσ⟩ := 𝒢.exists_infiniteGDPath_codingLimit_eq hx; ⟨σ, Subtype.ext hσ⟩⟩

@[simp] theorem codingEquivOfSSC_apply_coe (𝒢 : GraphDirectedIFS V Gamma d) (hssc : 𝒢.SatisfiesSSC)
    (hinj : ∀ e : Gamma, Set.InjOn (𝒢.S e) (𝒢.attractor (𝒢.T e))) (i : V)
    (σ : InfiniteGDPathFrom 𝒢 i) :
    ((codingEquivOfSSC 𝒢 hssc hinj i σ : 𝒢.attractor i) : EuclideanSpace ℝ (Fin d)) =
      𝒢.codingLimit σ := by rfl

@[simp] theorem codingLimit_codingEquivOfSSC_symm (𝒢 : GraphDirectedIFS V Gamma d)
    (hssc : 𝒢.SatisfiesSSC) (hinj : ∀ e : Gamma, Set.InjOn (𝒢.S e) (𝒢.attractor (𝒢.T e)))
    (i : V) (x : 𝒢.attractor i) :
    𝒢.codingLimit ((codingEquivOfSSC 𝒢 hssc hinj i).symm x) = x.1 :=
  congrArg Subtype.val ((codingEquivOfSSC 𝒢 hssc hinj i).apply_symm_apply x)

/-- Under SSC and edge injectivity on target attractors, any two distinct points $x \ne x'$ in
$A_i$ share a finite admissible prefix $w \in E_i^m$ followed by distinct edges $e \ne e'$ from the
terminal vertex of $w$, with cylinder images separated by at least `𝒢.sscSep > 0`. -/
theorem exists_common_prefix_and_sep_of_ne (𝒢 : GraphDirectedIFS V Gamma d) (hssc : 𝒢.SatisfiesSSC)
    (hinj : ∀ e : Gamma, Set.InjOn (𝒢.S e) (𝒢.attractor (𝒢.T e))) {i : V}
    {x x' : EuclideanSpace ℝ (Fin d)} (hx : x ∈ 𝒢.attractor i) (hx' : x' ∈ 𝒢.attractor i)
    (hne : x ≠ x') :
    ∃ (m : ℕ) (w : List Gamma) (e e' : Gamma) (y y' : EuclideanSpace ℝ (Fin d)),
      w ∈ gdWordsFrom 𝒢.I 𝒢.T i m ∧ e ∈ gdEdgesFrom 𝒢.I (gdPathTerm 𝒢.T i w) ∧
      e' ∈ gdEdgesFrom 𝒢.I (gdPathTerm 𝒢.T i w) ∧ e ≠ e' ∧ y ∈ 𝒢.attractor (𝒢.T e) ∧
      y' ∈ 𝒢.attractor (𝒢.T e') ∧ x = gdWordMap 𝒢.S w (𝒢.S e y) ∧
      x' = gdWordMap 𝒢.S w (𝒢.S e' y') ∧ 0 < 𝒢.sscSep ∧ 𝒢.sscSep ≤ ‖𝒢.S e y - 𝒢.S e' y'‖ := by
  let E := codingEquivOfSSC 𝒢 hssc hinj i; let σ := E.symm ⟨x, hx⟩; let τ := E.symm ⟨x', hx'⟩
  have hστ : σ ≠ τ := fun h ↦ hne (Subtype.ext_iff.mp (E.symm.injective h))
  obtain ⟨m, e, e', hpre, rfl, rfl, he, he', hee'⟩ := 𝒢.exists_common_prefix_of_ne_path hστ
  let y := 𝒢.codingLimit (σ.drop (m + 1))
  let y' := 𝒢.codingLimit (τ.drop (m + 1))
  refine ⟨m, σ.prefix m, σ.edge m, τ.edge m, y, y', σ.prefix_mem_gdWordsFrom m, he, he', hee',
    𝒢.codingLimit_mem_attractor _, 𝒢.codingLimit_mem_attractor _, ?_, ?_,
    𝒢.sscSep_pos hssc, 𝒢.sscSep_le_norm_sub he he' hee'
      (𝒢.codingLimit_mem_attractor _) (𝒢.codingLimit_mem_attractor _)⟩
  · exact (codingLimit_codingEquivOfSSC_symm 𝒢 hssc hinj i ⟨x, hx⟩).symm.trans
      (𝒢.codingLimit_eq_gdWordMap_branch σ m)
  · calc x' = 𝒢.codingLimit τ := (codingLimit_codingEquivOfSSC_symm 𝒢 hssc hinj i ⟨x', hx'⟩).symm
      _ = gdWordMap 𝒢.S (τ.prefix m) (𝒢.S (τ.edge m) y') := 𝒢.codingLimit_eq_gdWordMap_branch τ m
      _ = gdWordMap 𝒢.S (σ.prefix m) (𝒢.S (τ.edge m) y') := by rw [hpre]

/-! ### Lipschitz Coding Bijection and Bi-Lipschitz Equivalence under BDP -/

/-- Canonical symbolic-coding bijection $\Phi_i : A_i \simeq B_i$ between component attractors of
two GDIFSs on the same directed graph under SSC and edge injectivity on target attractors. -/
noncomputable def codingTransferEquiv (𝒢 𝒢' : GraphDirectedIFS V Gamma d)
    (hI : 𝒢.I = 𝒢'.I) (hT : 𝒢.T = 𝒢'.T) (hssc : 𝒢.SatisfiesSSC)
    (hinj : ∀ e : Gamma, Set.InjOn (𝒢.S e) (𝒢.attractor (𝒢.T e))) (hssc' : 𝒢'.SatisfiesSSC)
    (hinj' : ∀ e : Gamma, Set.InjOn (𝒢'.S e) (𝒢'.attractor (𝒢'.T e))) (i : V) :
    𝒢.attractor i ≃ 𝒢'.attractor i :=
  ((codingEquivOfSSC 𝒢 hssc hinj i).symm.trans (InfiniteGDPath.castGraph hI hT)).trans
    (codingEquivOfSSC 𝒢' hssc' hinj' i)

private theorem codingTransferEquiv_branching_of_ne (𝒢 𝒢' : GraphDirectedIFS V Gamma d)
    (hI : 𝒢.I = 𝒢'.I) (hT : 𝒢.T = 𝒢'.T) (hssc : 𝒢.SatisfiesSSC)
    (hinj : ∀ e : Gamma, Set.InjOn (𝒢.S e) (𝒢.attractor (𝒢.T e))) (hssc' : 𝒢'.SatisfiesSSC)
    (hinj' : ∀ e : Gamma, Set.InjOn (𝒢'.S e) (𝒢'.attractor (𝒢'.T e)))
    {i : V} {x x' : 𝒢.attractor i} (hxx' : x ≠ x') :
    let Φ := codingTransferEquiv 𝒢 𝒢' hI hT hssc hinj hssc' hinj' i
    ∃ (w : List Gamma) (e e' : Gamma) (y y' z z' : EuclideanSpace ℝ (Fin d)),
      IsAdmissibleGDFrom 𝒢.I 𝒢.T i w ∧ e ∈ gdEdgesFrom 𝒢.I (gdPathTerm 𝒢.T i w) ∧
      e' ∈ gdEdgesFrom 𝒢.I (gdPathTerm 𝒢.T i w) ∧ e ≠ e' ∧ y ∈ 𝒢.attractor (𝒢.T e) ∧
      y' ∈ 𝒢.attractor (𝒢.T e') ∧ z ∈ 𝒢'.attractor (𝒢'.T e) ∧ z' ∈ 𝒢'.attractor (𝒢'.T e') ∧
      x.1 = gdWordMap 𝒢.S w (𝒢.S e y) ∧ x'.1 = gdWordMap 𝒢.S w (𝒢.S e' y') ∧
      (Φ x).1 = gdWordMap 𝒢'.S w (𝒢'.S e z) ∧ (Φ x').1 = gdWordMap 𝒢'.S w (𝒢'.S e' z') := by
  intro Φ; let E := codingEquivOfSSC 𝒢 hssc hinj i
  let σ := E.symm x; let τ := E.symm x'
  obtain ⟨m, e, e', hpre, rfl, rfl, he, he', hee'⟩ :=
    𝒢.exists_common_prefix_of_ne_path (σ := σ) (τ := τ) (fun h ↦ hxx' (E.symm.injective h))
  let σ' := σ.castGraph hI hT; let τ' := τ.castGraph hI hT
  let y := 𝒢.codingLimit (σ.drop (m + 1)); let y' := 𝒢.codingLimit (τ.drop (m + 1))
  let z := 𝒢'.codingLimit (σ'.drop (m + 1)); let z' := 𝒢'.codingLimit (τ'.drop (m + 1))
  refine ⟨σ.prefix m, σ.edge m, τ.edge m, y, y', z, z', σ.isAdmissibleGDFrom_prefix m,
    he, he', hee', 𝒢.codingLimit_mem_attractor _, 𝒢.codingLimit_mem_attractor _,
    𝒢'.codingLimit_mem_attractor _, 𝒢'.codingLimit_mem_attractor _, ?_, ?_, ?_, ?_⟩
  · exact (codingLimit_codingEquivOfSSC_symm 𝒢 hssc hinj i x).symm.trans
      (𝒢.codingLimit_eq_gdWordMap_branch σ m)
  · calc x'.1 = 𝒢.codingLimit τ := (codingLimit_codingEquivOfSSC_symm 𝒢 hssc hinj i x').symm
      _ = gdWordMap 𝒢.S (τ.prefix m) (𝒢.S (τ.edge m) y') := 𝒢.codingLimit_eq_gdWordMap_branch τ m
      _ = gdWordMap 𝒢.S (σ.prefix m) (𝒢.S (τ.edge m) y') := by rw [hpre]
  · change 𝒢'.codingLimit σ' = _
    rw [𝒢'.codingLimit_eq_gdWordMap_branch σ' m]; rfl
  · change 𝒢'.codingLimit τ' = _
    rw [𝒢'.codingLimit_eq_gdWordMap_branch τ' m, InfiniteGDPath.castGraph_prefix, ← hpre]; rfl

private theorem edge_image_dist_le_supDiam (𝒢 : GraphDirectedIFS V Gamma d) {k : V} {e e' : Gamma}
    (he : e ∈ gdEdgesFrom 𝒢.I k) (he' : e' ∈ gdEdgesFrom 𝒢.I k) {y y' : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ 𝒢.attractor (𝒢.T e)) (hy' : y' ∈ 𝒢.attractor (𝒢.T e')) :
    dist (𝒢.S e y) (𝒢.S e' y') ≤
      Finset.univ.sup' ⟨k, Finset.mem_univ k⟩ fun j : V ↦ Metric.diam (𝒢.attractor j) :=
  (Metric.dist_le_diam_of_mem (𝒢.isCompact_attractor k).isBounded
    (by rw [𝒢.attractor_eq_biUnion_edgesFrom k]; exact mem_iUnion₂.mpr ⟨e, he, y, hy, rfl⟩)
    (by rw [𝒢.attractor_eq_biUnion_edgesFrom k]; exact mem_iUnion₂.mpr ⟨e', he', y', hy', rfl⟩))
    |>.trans (Finset.le_sup' (fun j : V ↦ Metric.diam (𝒢.attractor j)) (Finset.mem_univ k))

end GDIFSDefs

/-- Maps satisfying a positive lower norm bound $l_e \|x - y\| \le \|S_e(x) - S_e(y)\|$ ($l_e > 0$)
are injective. -/
theorem injective_of_lower_bound {Gamma : Type*} {d : ℕ}
    {S : Gamma → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {l : Gamma → ℝ}
    (hl_pos : ∀ e : Gamma, 0 < l e)
    (hl : ∀ (e : Gamma) (x y : EuclideanSpace ℝ (Fin d)), l e * ‖x - y‖ ≤ ‖S e x - S e y‖)
    (e : Gamma) : Function.Injective (S e) := fun x y hxy ↦
  sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    (nonpos_of_mul_nonpos_right (by simpa [hxy] using hl e x y) (hl_pos e)) (norm_nonneg _)))

private theorem prod_lower_gdWordMap {Gamma : Type*} {d : ℕ}
    (S : Gamma → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) {l : Gamma → ℝ}
    (hl_pos : ∀ e : Gamma, 0 < l e)
    (hl : ∀ (e : Gamma) (x y : EuclideanSpace ℝ (Fin d)), l e * ‖x - y‖ ≤ ‖S e x - S e y‖) :
    ∀ (w : List Gamma) (x y : EuclideanSpace ℝ (Fin d)),
      (w.map l).prod * ‖x - y‖ ≤ ‖gdWordMap S w x - gdWordMap S w y‖
  | [], _, _ => by simp
  | e :: u, x, y => by
      rw [List.map_cons, List.prod_cons, mul_assoc, gdWordMap_cons, comp_apply, comp_apply]
      exact (mul_le_mul_of_nonneg_left (prod_lower_gdWordMap S hl_pos hl u x y) (hl_pos e).le).trans
        (hl e _ _)

private theorem prod_upper_of_lip {Gamma : Type*} {d : ℕ}
    (S : Gamma → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) {l' : Gamma → ℝ}
    (hl'_nn : ∀ e : Gamma, 0 ≤ l' e)
    (hl' : ∀ (e : Gamma) (x y : EuclideanSpace ℝ (Fin d)), ‖S e x - S e y‖ ≤ l' e * ‖x - y‖) :
    ∀ (w : List Gamma) (x y : EuclideanSpace ℝ (Fin d)),
      ‖gdWordMap S w x - gdWordMap S w y‖ ≤ (w.map l').prod * ‖x - y‖
  | [], _, _ => by simp
  | e :: u, x, y => by
      rw [List.map_cons, List.prod_cons, mul_assoc, gdWordMap_cons, comp_apply, comp_apply]
      exact (hl' e _ _).trans
        (mul_le_mul_of_nonneg_left (prod_upper_of_lip S hl'_nn hl' u x y) (hl'_nn e))

private theorem map_prod_nonneg {Gamma : Type*} {f : Gamma → ℝ} (hf : ∀ e : Gamma, 0 ≤ f e) :
    ∀ w : List Gamma, 0 ≤ (w.map f).prod
  | [] => zero_le_one
  | e :: u => mul_nonneg (hf e) (map_prod_nonneg hf u)

private theorem prod_map_le_prod_map {Gamma : Type*} {r l : Gamma → ℝ}
    (hr_nn : ∀ e : Gamma, 0 ≤ r e) (hrl : ∀ e : Gamma, r e ≤ l e) :
    ∀ w : List Gamma, (w.map r).prod ≤ (w.map l).prod
  | [] => le_rfl
  | e :: u => mul_le_mul (hrl e) (prod_map_le_prod_map hr_nn hrl u)
      (map_prod_nonneg hr_nn u) ((hr_nn e).trans (hrl e))

/-- Under SSC for two GDIFSs on the same graph where `𝒢` has lower contraction bounds `l e > 0`,
`𝒢'` has upper Lipschitz bounds `l' e ≤ l e`, and each `𝒢'.S e` is injective on
`𝒢'.attractor (𝒢'.T e)`, the coding transfer bijection `codingTransferEquiv` is Lipschitz
continuous. -/
theorem lipschitzWith_codingTransferEquiv {V Gamma : Type*} [Fintype V] [DecidableEq V]
    [Fintype Gamma] [DecidableEq Gamma] {d : ℕ} (𝒢 𝒢' : GraphDirectedIFS V Gamma d)
    (hI : 𝒢.I = 𝒢'.I) (hT : 𝒢.T = 𝒢'.T) {l l' : Gamma → ℝ} (hl_pos : ∀ e : Gamma, 0 < l e)
    (hl : ∀ (e : Gamma) (x y : EuclideanSpace ℝ (Fin d)), l e * ‖x - y‖ ≤ ‖𝒢.S e x - 𝒢.S e y‖)
    (hl'_lip : ∀ (e : Gamma) (x y : EuclideanSpace ℝ (Fin d)),
      ‖𝒢'.S e x - 𝒢'.S e y‖ ≤ l' e * ‖x - y‖)
    (hl'_le : ∀ e : Gamma, l' e ≤ l e) (hssc : 𝒢.SatisfiesSSC) (hssc' : 𝒢'.SatisfiesSSC)
    (hinj' : ∀ e : Gamma, Set.InjOn (𝒢'.S e) (𝒢'.attractor (𝒢'.T e))) (i : V) :
    ∃ L : ℝ≥0, LipschitzWith L
      (codingTransferEquiv 𝒢 𝒢' hI hT hssc
        (fun e ↦ (injective_of_lower_bound hl_pos hl e).injOn (s := 𝒢.attractor (𝒢.T e)))
        hssc' hinj' i) := by
  have : Nonempty V := ⟨i⟩
  let hinj : ∀ e : Gamma, Set.InjOn (𝒢.S e) (𝒢.attractor (𝒢.T e)) :=
    fun e ↦ (injective_of_lower_bound hl_pos hl e).injOn
  let Φ := codingTransferEquiv 𝒢 𝒢' hI hT hssc hinj hssc' hinj' i
  let D₁ := 𝒢.sscSep; have hD₁ : 0 < D₁ := 𝒢.sscSep_pos hssc
  let MB : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j : V ↦ Metric.diam (𝒢'.attractor j)
  have hMB_nn : 0 ≤ MB := Metric.diam_nonneg.trans
    (Finset.le_sup' (fun j : V ↦ Metric.diam (𝒢'.attractor j)) (Finset.mem_univ i))
  refine ⟨Real.toNNReal (D₁⁻¹ * MB), LipschitzWith.of_dist_le_mul fun x x' ↦ ?_⟩
  by_cases hxx' : x = x'
  · subst hxx'; simp
  · have hl'_nn : ∀ b : Gamma, 0 ≤ l' b := fun b ↦ nonneg_of_mul_nonneg_left
      ((norm_nonneg _).trans (hl'_lip b x.1 x'.1))
      (norm_sub_pos_iff.mpr fun h ↦ hxx' (Subtype.ext h))
    obtain ⟨w, e, e', y, y', z, z', -, he, he', hee', hy, hy', hz, hz',
      hx_eq, hx'_eq, hΦx, hΦx'⟩ :=
      codingTransferEquiv_branching_of_ne 𝒢 𝒢' hI hT hssc hinj hssc' hinj' hxx'
    have hlow : (w.map l).prod * D₁ ≤ ‖x.1 - x'.1‖ := by
      rw [hx_eq, hx'_eq]
      exact (mul_le_mul_of_nonneg_left (𝒢.sscSep_le_norm_sub he he' hee' hy hy')
        (map_prod_nonneg (fun b ↦ (hl_pos b).le) w)).trans
        (prod_lower_gdWordMap 𝒢.S hl_pos hl w _ _)
    have hkm : gdPathTerm 𝒢.T i w = gdPathTerm 𝒢'.T i w := by rw [hT]
    have hdiam_z : ‖𝒢'.S e z - 𝒢'.S e' z'‖ ≤ MB := by
      rw [← dist_eq_norm]
      exact edge_image_dist_le_supDiam 𝒢' (hI ▸ hkm ▸ he) (hI ▸ hkm ▸ he') hz hz'
    have hprod_le : (w.map l').prod ≤ D₁⁻¹ * ‖x.1 - x'.1‖ :=
      (prod_map_le_prod_map hl'_nn hl'_le w).trans
        ((le_inv_mul_iff₀ hD₁).mpr (by linarith [mul_comm ((w.map l).prod) D₁]))
    simp only [Subtype.dist_eq, dist_eq_norm,
      Real.coe_toNNReal (D₁⁻¹ * MB) (mul_nonneg (inv_nonneg.mpr hD₁.le) hMB_nn)]
    calc ‖(Φ x).1 - (Φ x').1‖
        = ‖gdWordMap 𝒢'.S w (𝒢'.S e z) - gdWordMap 𝒢'.S w (𝒢'.S e' z')‖ := by rw [hΦx, hΦx']
      _ ≤ (w.map l').prod * ‖𝒢'.S e z - 𝒢'.S e' z'‖ := prod_upper_of_lip 𝒢'.S hl'_nn hl'_lip w _ _
      _ ≤ (w.map l').prod * MB :=
          mul_le_mul_of_nonneg_left hdiam_z (map_prod_nonneg hl'_nn w)
      _ ≤ (D₁⁻¹ * ‖x.1 - x'.1‖) * MB := mul_le_mul_of_nonneg_right hprod_le hMB_nn
      _ = (D₁⁻¹ * MB) * ‖x.1 - x'.1‖ := by ring

/-- Existence of a Lipschitz bijection $\Phi_i : A_i \simeq B_i$ between component attractors of
two GDIFSs on the same graph satisfying SSC when `𝒢` has lower contraction bounds `l e > 0` and
`𝒢'` has contractions injective on target attractors with upper Lipschitz constants
`l' e ≤ l e`. -/
theorem theorem_2_4 {V Gamma : Type*} [Fintype V] [DecidableEq V]
    [Fintype Gamma] [DecidableEq Gamma] {d : ℕ} (𝒢 𝒢' : GraphDirectedIFS V Gamma d)
    (hI : 𝒢.I = 𝒢'.I) (hT : 𝒢.T = 𝒢'.T) {l l' : Gamma → ℝ} (hl_pos : ∀ e : Gamma, 0 < l e)
    (hl : ∀ (e : Gamma) (x y : EuclideanSpace ℝ (Fin d)), l e * ‖x - y‖ ≤ ‖𝒢.S e x - 𝒢.S e y‖)
    (hl'_lip : ∀ (e : Gamma) (x y : EuclideanSpace ℝ (Fin d)),
      ‖𝒢'.S e x - 𝒢'.S e y‖ ≤ l' e * ‖x - y‖)
    (hl'_le : ∀ e : Gamma, l' e ≤ l e) (hssc : 𝒢.SatisfiesSSC) (hssc' : 𝒢'.SatisfiesSSC)
    (hinj' : ∀ e : Gamma, Set.InjOn (𝒢'.S e) (𝒢'.attractor (𝒢'.T e))) (i : V) :
    ∃ (Φ : 𝒢.attractor i ≃ 𝒢'.attractor i) (L : ℝ≥0), LipschitzWith L Φ :=
  let ⟨L, hL⟩ := lipschitzWith_codingTransferEquiv 𝒢 𝒢' hI hT hl_pos hl hl'_lip hl'_le
    hssc hssc' hinj' i
  ⟨_, L, hL⟩

/-- Nontriviality of `EuclideanSpace ℝ (Fin d)` when `1 ≤ d`. -/
theorem nontrivial_euclideanSpace_of_one_le {d : ℕ} (hd : 1 ≤ d) :
    Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  ⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, fun h ↦ by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h⟩

/-- Supermultiplicativity $\mathrm{Lip}^-(g) \cdot \mathrm{Lip}^-(f) \le \mathrm{Lip}^-(g \circ f)$
on a nontrivial metric space. -/
theorem lowerLipschitzConst_mul_le_comp {M : Type*} [MetricSpace M] [Nontrivial M]
    (g f : M → M) :
    Metric.lowerLipschitzConst g * Metric.lowerLipschitzConst f ≤
      Metric.lowerLipschitzConst (g ∘ f) :=
  Metric.le_lowerLipschitzConst_of_forall fun x y ↦ (mul_assoc _ _ _).trans_le <|
    (mul_le_mul_of_nonneg_left (Metric.mul_dist_le_dist_of_lowerLipschitzConst f x y)
      (Metric.lowerLipschitzConst_nonneg g)).trans
      (Metric.mul_dist_le_dist_of_lowerLipschitzConst g (f x) (f y))

/-- Strict positivity of $\mathrm{Lip}^-(S_w)$ for every word $w$ in a bi-Lipschitz GDIFS on a
nontrivial Euclidean space. -/
theorem lowerLipschitzConst_gdWordMap_pos {V Gamma : Type*} [Fintype V] [DecidableEq V]
    [Fintype Gamma] [DecidableEq Gamma] {d : ℕ} [Nontrivial (EuclideanSpace ℝ (Fin d))]
    (𝒢 : GraphDirectedIFS V Gamma d) (hbi : 𝒢.IsBiLipschitzGDIFS) :
    ∀ w : List Gamma, 0 < Metric.lowerLipschitzConst (gdWordMap 𝒢.S w)
  | [] => by simpa only [gdWordMap_nil, Metric.lowerLipschitzConst_id] using zero_lt_one
  | e :: u => (mul_pos (hbi e) (lowerLipschitzConst_gdWordMap_pos 𝒢 hbi u)).trans_le
      (lowerLipschitzConst_mul_le_comp (𝒢.S e) (gdWordMap 𝒢.S u))

/-- Every edge contraction of a bi-Lipschitz GDIFS is injective. -/
theorem injective_of_isBiLipschitzGDIFS {V Gamma : Type*} [Fintype V] [DecidableEq V]
    [Fintype Gamma] [DecidableEq Gamma] {d : ℕ} (𝒢 : GraphDirectedIFS V Gamma d)
    (hbi : 𝒢.IsBiLipschitzGDIFS) (e : Gamma) : Function.Injective (𝒢.S e) :=
  injective_of_lower_bound (S := 𝒢.S) hbi (fun e' x y ↦ by
    simpa only [dist_eq_norm] using Metric.mul_dist_le_dist_of_lowerLipschitzConst (𝒢.S e') x y) e

private theorem bdp_cross_bound {K D M α β a b : ℝ} (hK : 0 < K) (hD : 0 < D) (hM : 0 < M)
    (ha : a ≤ β * M) (hb : α * D ≤ b) (hbdp : β ≤ K * α) : a ≤ (K * M * D⁻¹) * b := by
  have hα : α ≤ D⁻¹ * b := (le_inv_mul_iff₀ hD).mpr (by linarith [mul_comm α D])
  calc a ≤ β * M := ha
    _ ≤ (K * α) * M := mul_le_mul_of_nonneg_right hbdp hM.le
    _ ≤ (K * (D⁻¹ * b)) * M :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hα hK.le) hM.le
    _ = (K * M * D⁻¹) * b := by ring

private theorem branch_dist_bounds {V Gamma : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype Gamma] [DecidableEq Gamma] {d : ℕ}
    (𝒢 : GraphDirectedIFS V Gamma d) {k : V} {w : List Gamma} {e e' : Gamma}
    (he : e ∈ gdEdgesFrom 𝒢.I k) (he' : e' ∈ gdEdgesFrom 𝒢.I k) (hee' : e ≠ e')
    {y y' : EuclideanSpace ℝ (Fin d)} (hy : y ∈ 𝒢.attractor (𝒢.T e))
    (hy' : y' ∈ 𝒢.attractor (𝒢.T e')) :
    Metric.lowerLipschitzConst (gdWordMap 𝒢.S w) * 𝒢.sscSep ≤
        dist (gdWordMap 𝒢.S w (𝒢.S e y)) (gdWordMap 𝒢.S w (𝒢.S e' y')) ∧
      dist (gdWordMap 𝒢.S w (𝒢.S e y)) (gdWordMap 𝒢.S w (𝒢.S e' y')) ≤
        Metric.lipschitzSeminorm (gdWordMap 𝒢.S w) *
          max (Finset.univ.sup' Finset.univ_nonempty fun j : V ↦ Metric.diam (𝒢.attractor j)) 1 :=
  ⟨(mul_le_mul_of_nonneg_left (by rw [dist_eq_norm]; exact 𝒢.sscSep_le_norm_sub he he' hee' hy hy')
      (Metric.lowerLipschitzConst_nonneg _)).trans
      (Metric.mul_dist_le_dist_of_lowerLipschitzConst (gdWordMap 𝒢.S w) _ _),
   (Metric.dist_le_lipschitzSeminorm_mul_dist (𝒢.lipschitzWith_gdWordMap w).isLipschitz _ _).trans
      (mul_le_mul_of_nonneg_left
        ((edge_image_dist_le_supDiam 𝒢 he he' hy hy').trans (le_max_left _ 1))
        (Metric.lipschitzSeminorm_nonneg _))⟩

/-- Two bi-Lipschitz GDIFSs on the same graph satisfying SSC, with `𝒢` satisfying BDP and matching
lower and upper Lipschitz constants $\mathrm{Lip}^\pm(S_w) = \mathrm{Lip}^\pm(L_w)$ on all finite
admissible paths $w$, have bi-Lipschitz equivalent component attractors $A_i \simeq B_i$ for every
vertex $i \in V$. -/
theorem theorem_2_5 {V Gamma : Type*} [Fintype V] [DecidableEq V]
    [Fintype Gamma] [DecidableEq Gamma] {d : ℕ}
    (𝒢 𝒢' : GraphDirectedIFS V Gamma d) (hI : 𝒢.I = 𝒢'.I) (hT : 𝒢.T = 𝒢'.T)
    (hbi : 𝒢.IsBiLipschitzGDIFS) (hbi' : 𝒢'.IsBiLipschitzGDIFS)
    (hssc : 𝒢.SatisfiesSSC) (hssc' : 𝒢'.SatisfiesSSC) (hbdp : 𝒢.SatisfiesBDP)
    (hlip_lower : ∀ w : List Gamma, IsAdmissibleGDWord 𝒢.I 𝒢.T w →
      Metric.lowerLipschitzConst (gdWordMap 𝒢.S w) =
        Metric.lowerLipschitzConst (gdWordMap 𝒢'.S w))
    (hlip_upper : ∀ w : List Gamma, IsAdmissibleGDWord 𝒢.I 𝒢.T w →
      Metric.lipschitzSeminorm (gdWordMap 𝒢.S w) =
        Metric.lipschitzSeminorm (gdWordMap 𝒢'.S w))
    (i : V) : AreBiLipschitzEquiv (𝒢.attractor i) (𝒢'.attractor i) := by
  have : Nonempty V := ⟨i⟩
  by_cases hd0 : d = 0
  · subst hd0
    have hsub0 : ∀ U : Set (EuclideanSpace ℝ (Fin 0)), U.Subsingleton := fun _ _ _ _ _ ↦
      (WithLp.equiv 2 (Fin 0 → ℝ)).injective (Subsingleton.elim _ _)
    exact AreBiLipschitzEquiv.of_nonempty_subsingleton
      (𝒢.attractor_nonempty i) (hsub0 _) (𝒢'.attractor_nonempty i) (hsub0 _)
  · let hinj : ∀ e : Gamma, Set.InjOn (𝒢.S e) (𝒢.attractor (𝒢.T e)) :=
      fun e ↦ (injective_of_isBiLipschitzGDIFS 𝒢 hbi e).injOn
    let hinj' : ∀ e : Gamma, Set.InjOn (𝒢'.S e) (𝒢'.attractor (𝒢'.T e)) :=
      fun e ↦ (injective_of_isBiLipschitzGDIFS 𝒢' hbi' e).injOn
    let Φ := codingTransferEquiv 𝒢 𝒢' hI hT hssc hinj hssc' hinj' i
    obtain ⟨K, hK_pos, hK⟩ := hbdp
    let MA :=
      max (Finset.univ.sup' Finset.univ_nonempty fun j : V ↦ Metric.diam (𝒢.attractor j)) 1
    let MB :=
      max (Finset.univ.sup' Finset.univ_nonempty fun j : V ↦ Metric.diam (𝒢'.attractor j)) 1
    have hMA_pos : 0 < MA := zero_lt_one.trans_le (le_max_right _ 1)
    have hMB_pos : 0 < MB := zero_lt_one.trans_le (le_max_right _ 1)
    refine ⟨Φ, Real.toNNReal (K * MA * 𝒢'.sscSep⁻¹), Real.toNNReal (K * MB * 𝒢.sscSep⁻¹),
      Real.toNNReal_pos.mpr (by have := 𝒢'.sscSep_pos hssc'; positivity),
      biLipschitzWith_iff_dist.mpr fun x x' ↦ ?_⟩
    by_cases hxx' : x = x'
    · subst hxx'; simp
    · obtain ⟨w, e, e', y, y', z, z', hw_from, he, he', hee', hy, hy', hz, hz',
        hx_eq, hx'_eq, hΦx, hΦx'⟩ :=
        codingTransferEquiv_branching_of_ne 𝒢 𝒢' hI hT hssc hinj hssc' hinj' hxx'
      have hw_word := isAdmissibleGDWord_of_from hw_from
      have hkm_eq : gdPathTerm 𝒢.T i w = gdPathTerm 𝒢'.T i w := by rw [hT]
      obtain ⟨hx_lo, hx_hi⟩ := branch_dist_bounds 𝒢 he he' hee' hy hy'
      obtain ⟨hΦ_lo, hΦ_hi⟩ := branch_dist_bounds 𝒢'
        (hI ▸ hkm_eq ▸ he) (hI ▸ hkm_eq ▸ he') hee' hz hz'
      rw [← hx_eq, ← hx'_eq] at hx_lo hx_hi
      rw [← hΦx, ← hΦx', ← hlip_lower w hw_word] at hΦ_lo
      rw [← hΦx, ← hΦx', ← hlip_upper w hw_word] at hΦ_hi
      have hD := 𝒢.sscSep_pos hssc; have hD' := 𝒢'.sscSep_pos hssc'
      simp only [Subtype.dist_eq, Real.coe_toNNReal _ (by positivity : 0 ≤ K * MA * 𝒢'.sscSep⁻¹),
        Real.coe_toNNReal _ (by positivity : 0 ≤ K * MB * 𝒢.sscSep⁻¹)]
      exact ⟨bdp_cross_bound hK_pos hD' hMA_pos hx_hi hΦ_lo (hK i _ w ⟨hw_from, rfl⟩),
        bdp_cross_bound hK_pos hD hMB_pos hΦ_hi hx_lo (hK i _ w ⟨hw_from, rfl⟩)⟩

/-! ### Anisotropic Planar Contraction Failing Bounded Distortion -/

/-- The anisotropic planar contraction $S(x, y) = (x / 2, y / 3)$ on $\mathbb{R}^2$. -/
noncomputable def anisotropicContraction (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  planarIsometry.symm
    (((planarIsometry p).re / 2 : ℝ) + ((planarIsometry p).im / 3 : ℝ) * Complex.I)

@[simp] theorem anisotropicContraction_zero (p : EuclideanSpace ℝ (Fin 2)) :
    anisotropicContraction p 0 = p 0 / 2 := by
  change planarEquiv.symm (((planarEquiv p).re / 2 : ℝ) +
    ((planarEquiv p).im / 3 : ℝ) * Complex.I) 0 = p 0 / 2; simp

@[simp] theorem anisotropicContraction_one (p : EuclideanSpace ℝ (Fin 2)) :
    anisotropicContraction p 1 = p 1 / 3 := by
  change planarEquiv.symm (((planarEquiv p).re / 2 : ℝ) +
    ((planarEquiv p).im / 3 : ℝ) * Complex.I) 1 = p 1 / 3; simp

@[simp] theorem iterate_anisotropicContraction_zero (n : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    (anisotropicContraction^[n] p) 0 = p 0 / (2 : ℝ) ^ n := by
  induction n generalizing p with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply, ih, anisotropicContraction_zero, div_div, ← pow_succ']

@[simp] theorem iterate_anisotropicContraction_one (n : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    (anisotropicContraction^[n] p) 1 = p 1 / (3 : ℝ) ^ n := by
  induction n generalizing p with
  | zero => simp
  | succ n ih => rw [iterate_succ_apply, ih, anisotropicContraction_one, div_div, ← pow_succ']

private theorem dist_iterate_anisotropicContraction_bounds (n : ℕ)
    (p q : EuclideanSpace ℝ (Fin 2)) :
    (1 / 3 : ℝ) ^ n * dist p q ≤
        dist (anisotropicContraction^[n] p) (anisotropicContraction^[n] q) ∧
      dist (anisotropicContraction^[n] p) (anisotropicContraction^[n] q) ≤
        (1 / 2 : ℝ) ^ n * dist p q := by
  have h23 : ((1 / 3 : ℝ) ^ n) ^ 2 ≤ ((1 / 2 : ℝ) ^ n) ^ 2 := by gcongr; norm_num
  have h0 : (p 0 / (2 : ℝ) ^ n - q 0 / (2 : ℝ) ^ n) ^ 2 =
      ((1 / 2 : ℝ) ^ n) ^ 2 * (p 0 - q 0) ^ 2 := by rw [one_div, inv_pow]; field_simp
  have h1 : (p 1 / (3 : ℝ) ^ n - q 1 / (3 : ℝ) ^ n) ^ 2 =
      ((1 / 3 : ℝ) ^ n) ^ 2 * (p 1 - q 1) ^ 2 := by rw [one_div, inv_pow]; field_simp
  have hsq_pq : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  have hsq_it : dist (anisotropicContraction^[n] p) (anisotropicContraction^[n] q) ^ 2 =
      ((1 / 2 : ℝ) ^ n) ^ 2 * (p 0 - q 0) ^ 2 + ((1 / 3 : ℝ) ^ n) ^ 2 * (p 1 - q 1) ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, iterate_anisotropicContraction_zero,
      iterate_anisotropicContraction_one, Real.norm_eq_abs, sq_abs, h0, h1]
  have hle : ∀ a b : ℝ, a ^ 2 ≤ b ^ 2 → 0 ≤ b → a ≤ b := fun a b h hb ↦ by
    nlinarith [sq_nonneg (a - b)]
  refine ⟨hle _ _ ?_ dist_nonneg, hle _ _ ?_ (by positivity)⟩
  · rw [mul_pow, hsq_pq, hsq_it]; nlinarith [sq_nonneg (p 0 - q 0)]
  · rw [mul_pow, hsq_pq, hsq_it]; nlinarith [sq_nonneg (p 1 - q 1)]

/-- Norm bounds $(1 / 3) \|p - q\| \le \|S(p) - S(q)\| \le (1 / 2) \|p - q\|$ for
`anisotropicContraction`. -/
theorem norm_anisotropicContraction_sub_bounds (p q : EuclideanSpace ℝ (Fin 2)) :
    (1 / 3 : ℝ) * ‖p - q‖ ≤ ‖anisotropicContraction p - anisotropicContraction q‖ ∧
      ‖anisotropicContraction p - anisotropicContraction q‖ ≤ (1 / 2 : ℝ) * ‖p - q‖ := by
  simpa only [iterate_one, pow_one, dist_eq_norm] using
    dist_iterate_anisotropicContraction_bounds 1 p q

/-- `anisotropicContraction` is $((1 / 3)^{-1}, 1 / 2)$-bi-Lipschitz on $\mathbb{R}^2$. -/
theorem biLipschitzWith_anisotropicContraction :
    BiLipschitzWith (1 / 3)⁻¹ (1 / 2) anisotropicContraction := by
  refine biLipschitzWith_iff_dist.mpr fun p q ↦ ?_
  obtain ⟨hlo, hhi⟩ := dist_iterate_anisotropicContraction_bounds 1 p q
  simp only [iterate_one, pow_one] at hlo hhi
  exact ⟨by rw [show (((1 / 3 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = 3 by norm_num]; linarith,
    by rwa [show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num]⟩

/-- Exact upper Lipschitz seminorm $\mathrm{Lip}^+(S^n) = (1 / 2)^n$ of `anisotropicContraction`. -/
theorem lipschitzSeminorm_iterate_anisotropicContraction (n : ℕ) :
    Metric.lipschitzSeminorm (anisotropicContraction^[n]) = (1 / 2 : ℝ) ^ n := by
  have hlip := Metric.isLipschitz_iff_exists_real.mpr ⟨(1 / 2 : ℝ) ^ n, by positivity,
    fun p q ↦ (dist_iterate_anisotropicContraction_bounds n p q).2⟩
  refine le_antisymm (Metric.lipschitzSeminorm_le_of_forall (by positivity)
    fun p q ↦ (dist_iterate_anisotropicContraction_bounds n p q).2) ?_
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hd : dist e₀ 0 = 1 := by
    rw [dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num [e₀]
  refine Metric.le_lipschitzSeminorm_of_mul_dist_le hlip (hd ▸ zero_lt_one) ?_
  rw [hd, mul_one, dist_eq_norm, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n),
    EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e₀, one_div]

/-- Exact lower Lipschitz constant $\mathrm{Lip}^-(S^n) = (1 / 3)^n$ of `anisotropicContraction`. -/
theorem lowerLipschitzConst_iterate_anisotropicContraction (n : ℕ) :
    Metric.lowerLipschitzConst (anisotropicContraction^[n]) = (1 / 3 : ℝ) ^ n := by
  refine le_antisymm ?_ (Metric.le_lowerLipschitzConst_of_forall
    fun p q ↦ (dist_iterate_anisotropicContraction_bounds n p q).1)
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hd : dist e₁ 0 = 1 := by
    rw [dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num [e₁]
  refine Metric.lowerLipschitzConst_le_of_dist_le (hd ▸ zero_lt_one) ?_
  rw [hd, mul_one, dist_eq_norm, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ n),
    EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e₁, one_div]

/-- Single-vertex, single-edge GDIFS in $\mathbb{R}^2$ generated by `anisotropicContraction`. -/
noncomputable def anisotropicGDIFS : GraphDirectedIFS (Fin 1) (Fin 1) 2 where
  I _ := 0; T _ := 0; S _ := anisotropicContraction; r _ := 1 / 2
  edgesFrom_nonempty _ := ⟨0, Subsingleton.elim _ _⟩
  r_pos _ := by norm_num
  r_lt_one _ := by norm_num
  lipschitzWith _ := by
    rw [show Real.toNNReal (1 / 2 : ℝ) = (1 / 2 : ℝ≥0) by ext; simp]
    exact biLipschitzWith_anisotropicContraction.lipschitzWith

/-- `anisotropicGDIFS` is a bi-Lipschitz GDIFS. -/
theorem isBiLipschitzGDIFS_anisotropicGDIFS : anisotropicGDIFS.IsBiLipschitzGDIFS := by
  intro _; change 0 < Metric.lowerLipschitzConst anisotropicContraction
  simpa only [iterate_one, pow_one] using (by norm_num : (0 : ℝ) < (1 / 3 : ℝ) ^ 1).trans_eq
    (lowerLipschitzConst_iterate_anisotropicContraction 1).symm

/-- `anisotropicGDIFS` does not satisfy the bounded distortion property, since
$\mathrm{Lip}^+(S^n) / \mathrm{Lip}^-(S^n) = (3 / 2)^n \to \infty$. -/
theorem not_satisfiesBDP_anisotropicGDIFS : ¬ anisotropicGDIFS.SatisfiesBDP := by
  rintro ⟨K, hK_pos, hK⟩
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr hK_pos) (by norm_num : (2 / 3 : ℝ) < 1)
  have hwn_adm : ∀ k : ℕ, List.replicate k (0 : Fin 1) ∈
      gdWordsBetween anisotropicGDIFS.I anisotropicGDIFS.T 0 0 := fun k ↦ by
    induction k with
    | zero => exact ⟨trivial, rfl⟩
    | succ k ih => exact ⟨⟨rfl, ih.1⟩, ih.2⟩
  have hwn_map : ∀ k : ℕ,
      gdWordMap anisotropicGDIFS.S (List.replicate k (0 : Fin 1)) = anisotropicContraction^[k] := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ, gdWordMap_cons, ih]; exact (iterate_succ' _ k).symm
  have hbd := hK 0 0 (List.replicate n 0) (hwn_adm n)
  rw [hwn_map n, lipschitzSeminorm_iterate_anisotropicContraction,
    lowerLipschitzConst_iterate_anisotropicContraction] at hbd
  rw [show (2 / 3 : ℝ) ^ n = (1 / 3 : ℝ) ^ n / (1 / 2 : ℝ) ^ n by rw [← div_pow]; norm_num,
    div_lt_iff₀ (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ n)] at hn
  have hmul := mul_lt_mul_of_pos_left hn hK_pos
  rw [← mul_assoc, mul_inv_cancel₀ hK_pos.ne', one_mul] at hmul; linarith

end Papers.arxiv_2605_19097
