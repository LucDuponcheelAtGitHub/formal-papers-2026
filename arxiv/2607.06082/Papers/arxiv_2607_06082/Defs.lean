module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lale Özkahya and Polat Sarıyerli,
"Star Coloring of Hypergraphs", arXiv:2607.06082 (v1), https://arxiv.org/abs/2607.06082v1.
Original paper copyright (c) 2026 Lale Özkahya and Polat Sarıyerli, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.Hypergraph.BergePath

import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Foundations for Generalized Star Coloring and Balanced Triangles

Foundational definitions, canonical constructions, and basic properties for $\mathcal{F}$-colorings,
complete $r$-uniform hypergraphs $K_n^r$, and balanced triangles from Section 1 of Özkahya and
Sarıyerli, *"Star Coloring of Hypergraphs"* (`arXiv:2607.06082v1`).

## Main declarations

- `Papers.arxiv_2607_06082.IsBicolored`, `Papers.arxiv_2607_06082.IsAtMostBicolored`:
  bicolored and at-most-bicolored subhypergraphs, palette transfer, and isomorphism invariance.
- `Papers.arxiv_2607_06082.IsFamilyColoring`, `Papers.arxiv_2607_06082.IsKFamilyColorable`,
  `Papers.arxiv_2607_06082.familyChromaticNumber`, `Papers.arxiv_2607_06082.completeUniform`,
  `Papers.arxiv_2607_06082.maxFamilyChromaticNumber`: $\mathcal{F}$-colorings, $K_n^r$, and
  extremal parameter $\chi_{\mathcal{F}}^r(d)$.
- `Papers.arxiv_2607_06082.IsBalancedTriangle`, `Papers.arxiv_2607_06082.balancedTriangle`:
  balanced triangles, canonical model on `Fin ((3 * r + 1) / 2)`, isomorphism characterization, and
  `2`-colorability threshold at $r \ge 3$ vs $r = 2$.

## Source correspondence

- Section 1 (`submission_arxiv2026.tex:85-116`):
  `IsBicolored`, `IsAtMostBicolored`, `IsFamilyColoring`, `IsKFamilyColorable`,
  `familyChromaticNumber`, `completeUniform`, `maxFamilyChromaticNumber`, `IsBalancedTriangle`,
  `balancedTriangle`.

## Formalization Notes

None (the $r = 2$ non-$2$-colorability of `balancedTriangle 2` is separated in
`BoundaryCounterexamples.lean`).
-/

public section

namespace Papers.arxiv_2607_06082

open Hypergraph
open scoped Finset

section Bicolored

variable {V U C C' : Type*}

/-- A hypergraph `H` is *bicolored* under `c : V → C` if its vertex-color image `c '' V(H)` is
finite and has cardinality `2`. -/
def IsBicolored (H : Hypergraph V) (c : V → C) : Prop :=
  (c '' V(H)).Finite ∧ (c '' V(H)).ncard = 2
lemma isBicolored_def (H : Hypergraph V) (c : V → C) :
    IsBicolored H c ↔ (c '' V(H)).Finite ∧ (c '' V(H)).ncard = 2 := Iff.rfl
@[simp, grind =] theorem isBicolored_iff {H : Hypergraph V} {c : V → C} :
    IsBicolored H c ↔ (c '' V(H)).Finite ∧ (c '' V(H)).ncard = 2 := Iff.rfl

/-- A hypergraph `H` is *at most bicolored* under `c : V → C` if its vertex-color image
`c '' V(H)` is finite and has cardinality at most `2`. -/
def IsAtMostBicolored (H : Hypergraph V) (c : V → C) : Prop :=
  (c '' V(H)).Finite ∧ (c '' V(H)).ncard ≤ 2
lemma isAtMostBicolored_def (H : Hypergraph V) (c : V → C) :
    IsAtMostBicolored H c ↔ (c '' V(H)).Finite ∧ (c '' V(H)).ncard ≤ 2 := Iff.rfl
@[simp, grind =] theorem isAtMostBicolored_iff {H : Hypergraph V} {c : V → C} :
    IsAtMostBicolored H c ↔ (c '' V(H)).Finite ∧ (c '' V(H)).ncard ≤ 2 := Iff.rfl

/-- Every bicolored hypergraph is at most bicolored. -/
theorem IsBicolored.isAtMostBicolored {H : Hypergraph V} {c : V → C} (h : IsBicolored H c) :
    IsAtMostBicolored H c := ⟨h.1, h.2.le⟩

/-- Post-composing a coloring with a palette map injective on `c '' V(H)` preserves
`IsBicolored`. -/
theorem isBicolored_comp_iff_of_injOn {H : Hypergraph V} {c : V → C} {f : C → C'}
    (hf : Set.InjOn f (c '' V(H))) : IsBicolored H (f ∘ c) ↔ IsBicolored H c := by
  rw [isBicolored_def, isBicolored_def, Set.image_comp, Set.finite_image_iff hf, hf.ncard_image]

/-- Post-composing a coloring with a palette map injective on `c '' V(H)` preserves
`IsAtMostBicolored`. -/
theorem isAtMostBicolored_comp_iff_of_injOn {H : Hypergraph V} {c : V → C} {f : C → C'}
    (hf : Set.InjOn f (c '' V(H))) : IsAtMostBicolored H (f ∘ c) ↔ IsAtMostBicolored H c := by
  rw [isAtMostBicolored_def, isAtMostBicolored_def, Set.image_comp, Set.finite_image_iff hf,
    hf.ncard_image]

private lemma iso_image_vertexSet_eq {G : Hypergraph V} {H : Hypergraph U} (φ : G.Iso H)
    {cG : V → C} {cH : U → C} (hcompat : ∀ v : V(G), cG v = cH (φ.toEquiv v)) :
    cG '' V(G) = cH '' V(H) := by
  ext y; simp only [Set.mem_image]
  refine ⟨fun ⟨v, hv, h⟩ ↦ ⟨(φ.toEquiv ⟨v, hv⟩).1, (φ.toEquiv ⟨v, hv⟩).2,
      (hcompat ⟨v, hv⟩).symm.trans h⟩, fun ⟨w, hw, h⟩ ↦ ?_⟩
  let v := φ.toEquiv.symm ⟨w, hw⟩
  exact ⟨v.1, v.2, by rw [hcompat v, Equiv.apply_symm_apply, h]⟩

/-- Transfer of `IsBicolored` along a hypergraph isomorphism for compatible colorings. -/
theorem Iso.isBicolored_iff {G : Hypergraph V} {H : Hypergraph U} (φ : G.Iso H)
    {cG : V → C} {cH : U → C} (hcompat : ∀ v : V(G), cG v = cH (φ.toEquiv v)) :
    IsBicolored G cG ↔ IsBicolored H cH := by
  rw [isBicolored_def, isBicolored_def, iso_image_vertexSet_eq φ hcompat]
/-- Transfer of `IsAtMostBicolored` along a hypergraph isomorphism for compatible colorings. -/
theorem Iso.isAtMostBicolored_iff {G : Hypergraph V} {H : Hypergraph U} (φ : G.Iso H)
    {cG : V → C} {cH : U → C} (hcompat : ∀ v : V(G), cG v = cH (φ.toEquiv v)) :
    IsAtMostBicolored G cG ↔ IsAtMostBicolored H cH := by
  rw [isAtMostBicolored_def, isAtMostBicolored_def, iso_image_vertexSet_eq φ hcompat]

/-- Under a proper coloring `c` of `H`, any subhypergraph `H'` with a nonempty hyperedge set is
bicolored if and only if it is at most bicolored. -/
theorem IsProperColoring.isBicolored_iff_isAtMostBicolored {H H' : Hypergraph V} {c : V → C}
    (hc : H.IsProperColoring c) (hsub : H'.IsSubhypergraph H) (hne : E(H').Nonempty) :
    IsBicolored H' c ↔ IsAtMostBicolored H' c := by
  refine ⟨IsBicolored.isAtMostBicolored, fun ⟨hfin, hle⟩ ↦ ⟨hfin, le_antisymm hle ?_⟩⟩
  obtain ⟨e, he⟩ := hne
  have heH : e ∈ E(H) := (isSubhypergraph_iff.mp hsub).2 he
  obtain ⟨u, hu, v, hv, huv⟩ := (isProperColoring_def H c).mp hc e heH
  have hpair : ({c u, c v} : Set C) ⊆ c '' V(H') := by
    rintro _ (rfl | rfl)
    · exact ⟨u, H'.mem_vertexSet_of_mem_edgeSet he hu, rfl⟩
    · exact ⟨v, H'.mem_vertexSet_of_mem_edgeSet he hv, rfl⟩
  exact (Set.ncard_pair huv).symm ▸ Set.ncard_le_ncard hpair hfin

private lemma isProperColoring_of_isSubhypergraph {H₁ H₂ : Hypergraph V} {c : V → C}
    (hc : H₂.IsProperColoring c) (hsub : H₁.IsSubhypergraph H₂) : H₁.IsProperColoring c :=
  fun e he ↦ (isProperColoring_def H₂ c).mp hc e ((isSubhypergraph_iff.mp hsub).2 he)
private lemma isProperColoring_comp_of_injOn {H : Hypergraph V} {c : V → C} {f : C → C'}
    (hc : H.IsProperColoring c) (hf : Set.InjOn f (c '' V(H))) : H.IsProperColoring (f ∘ c) := by
  intro e he
  obtain ⟨u, hu, v, hv, huv⟩ := (isProperColoring_def H c).mp hc e he
  exact ⟨u, hu, v, hv, fun heq ↦ huv (hf ⟨u, H.mem_vertexSet_of_mem_edgeSet he hu, rfl⟩
    ⟨v, H.mem_vertexSet_of_mem_edgeSet he hv, rfl⟩ heq)⟩
private lemma exists_nat_lt_iff_fin {P : ∀ {C : Type}, (V → C) → Prop} {s : Set V} {k : ℕ}
    (hk : 1 ≤ k)
    (hcomp : ∀ {C C' : Type} {c : V → C} {f : C → C'}, P c → Set.InjOn f (c '' s) → P (f ∘ c)) :
    (∃ c : V → ℕ, (∀ v ∈ s, c v < k) ∧ P c) ↔ ∃ c : V → Fin k, P c := by
  refine ⟨fun ⟨c, hlt, hc⟩ ↦ ?_, fun ⟨c, hc⟩ ↦
    ⟨Fin.val ∘ c, fun v _ ↦ (c v).2, hcomp hc Fin.val_injective.injOn⟩⟩
  refine ⟨(fun n ↦ ⟨n % k, Nat.mod_lt n hk⟩) ∘ c, hcomp hc ?_⟩
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ heq
  have hmod : c u % k = c v % k := congrArg Fin.val heq
  rwa [Nat.mod_eq_of_lt (hlt u hu), Nat.mod_eq_of_lt (hlt v hv)] at hmod

end Bicolored

section FamilyColoringAndCompleteUniform

variable {V U C C' : Type*}

/-- A vertex coloring `c : V → C` is an *`ℱ`-coloring* of `H` if it is proper and no subhypergraph
of `H` isomorphic to a member of `ℱ` is bicolored under `c`. -/
def IsFamilyColoring (H : Hypergraph V) (ℱ : Set (Hypergraph U)) (c : V → C) : Prop :=
  H.IsProperColoring c ∧
    ∀ ⦃H' : Hypergraph V⦄, H'.IsSubhypergraph H → (∃ F ∈ ℱ, Nonempty (H'.Iso F)) →
      ¬ IsBicolored H' c
lemma isFamilyColoring_def (H : Hypergraph V) (ℱ : Set (Hypergraph U)) (c : V → C) :
    IsFamilyColoring H ℱ c ↔ H.IsProperColoring c ∧ ∀ ⦃H' : Hypergraph V⦄, H'.IsSubhypergraph H →
      (∃ F ∈ ℱ, Nonempty (H'.Iso F)) → ¬ IsBicolored H' c := Iff.rfl
@[grind =] theorem isFamilyColoring_iff {H : Hypergraph V} {ℱ : Set (Hypergraph U)} {c : V → C} :
    IsFamilyColoring H ℱ c ↔ H.IsProperColoring c ∧ ∀ ⦃H' : Hypergraph V⦄, H'.IsSubhypergraph H →
      (∃ F ∈ ℱ, Nonempty (H'.Iso F)) → ¬ IsBicolored H' c := Iff.rfl

/-- Anti-monotonicity of `IsFamilyColoring` in `ℱ`. -/
theorem IsFamilyColoring.anti {H : Hypergraph V} {ℱ₁ ℱ₂ : Set (Hypergraph U)} {c : V → C}
    (hsub : ℱ₁ ⊆ ℱ₂) (hc : IsFamilyColoring H ℱ₂ c) : IsFamilyColoring H ℱ₁ c :=
  ⟨hc.1, fun _ hH' ⟨F, hF, hiso⟩ ↦ hc.2 hH' ⟨F, hsub hF, hiso⟩⟩

/-- Restricting an `ℱ`-coloring to a subhypergraph yields an `ℱ`-coloring. -/
theorem IsFamilyColoring.of_isSubhypergraph {H₁ H₂ : Hypergraph V} {ℱ : Set (Hypergraph U)}
    {c : V → C} (hc : IsFamilyColoring H₂ ℱ c) (hsub : H₁.IsSubhypergraph H₂) :
    IsFamilyColoring H₁ ℱ c :=
  ⟨isProperColoring_of_isSubhypergraph hc.1 hsub, fun _ hH' hF ↦ hc.2 (hH'.trans hsub) hF⟩

/-- Post-composing an `ℱ`-coloring with a palette map injective on `c '' V(H)` yields an
`ℱ`-coloring. -/
theorem IsFamilyColoring.comp_of_injOn {H : Hypergraph V} {ℱ : Set (Hypergraph U)} {c : V → C}
    {f : C → C'} (hc : IsFamilyColoring H ℱ c) (hf : Set.InjOn f (c '' V(H))) :
    IsFamilyColoring H ℱ (f ∘ c) :=
  ⟨isProperColoring_comp_of_injOn hc.1 hf, fun _ hH' hF hbi ↦ hc.2 hH' hF
    ((isBicolored_comp_iff_of_injOn (hf.mono (Set.image_mono (isSubhypergraph_iff.mp hH').1))).mp
      hbi)⟩

/-- A hypergraph `H` is *`k`-`ℱ`-colorable* if it admits an `ℱ`-coloring into `{0, …, k - 1}` on
`V(H)`. -/
def IsKFamilyColorable (H : Hypergraph V) (ℱ : Set (Hypergraph U)) (k : ℕ) : Prop :=
  ∃ c : V → ℕ, (∀ v ∈ V(H), c v < k) ∧ IsFamilyColoring H ℱ c
lemma isKFamilyColorable_def (H : Hypergraph V) (ℱ : Set (Hypergraph U)) (k : ℕ) :
    IsKFamilyColorable H ℱ k ↔ ∃ c : V → ℕ, (∀ v ∈ V(H), c v < k) ∧ IsFamilyColoring H ℱ c :=
  Iff.rfl
@[grind =] theorem isKFamilyColorable_iff {H : Hypergraph V} {ℱ : Set (Hypergraph U)} {k : ℕ} :
    IsKFamilyColorable H ℱ k ↔ ∃ c : V → ℕ, (∀ v ∈ V(H), c v < k) ∧ IsFamilyColoring H ℱ c :=
  Iff.rfl

/-- For `1 ≤ k`, `H` is `k`-`ℱ`-colorable iff it admits an `ℱ`-coloring into `Fin k`. -/
theorem isKFamilyColorable_iff_fin {H : Hypergraph V} {ℱ : Set (Hypergraph U)} {k : ℕ}
    (hk : 1 ≤ k) : IsKFamilyColorable H ℱ k ↔ ∃ c : V → Fin k, IsFamilyColoring H ℱ c :=
  exists_nat_lt_iff_fin (P := fun c ↦ IsFamilyColoring H ℱ c) hk fun hc hf ↦ hc.comp_of_injOn hf

/-- Monotonicity of `IsKFamilyColorable` in `k`. -/
theorem IsKFamilyColorable.mono {H : Hypergraph V} {ℱ : Set (Hypergraph U)} {k₁ k₂ : ℕ}
    (h : IsKFamilyColorable H ℱ k₁) (hk : k₁ ≤ k₂) : IsKFamilyColorable H ℱ k₂ :=
  let ⟨c, hlt, hc⟩ := h; ⟨c, fun v hv ↦ lt_of_lt_of_le (hlt v hv) hk, hc⟩

/-- Anti-monotonicity of `IsKFamilyColorable` in `ℱ`. -/
theorem IsKFamilyColorable.anti {H : Hypergraph V} {ℱ₁ ℱ₂ : Set (Hypergraph U)} {k : ℕ}
    (hsub : ℱ₁ ⊆ ℱ₂) (h : IsKFamilyColorable H ℱ₂ k) : IsKFamilyColorable H ℱ₁ k :=
  let ⟨c, hlt, hc⟩ := h; ⟨c, hlt, hc.anti hsub⟩

/-- The *`ℱ`-chromatic number* $\chi_{\mathcal{F}}(H)$. -/
noncomputable def familyChromaticNumber (H : Hypergraph V) (ℱ : Set (Hypergraph U)) : ℕ :=
  sInf {k : ℕ | IsKFamilyColorable H ℱ k}
lemma familyChromaticNumber_def (H : Hypergraph V) (ℱ : Set (Hypergraph U)) :
    familyChromaticNumber H ℱ = sInf {k : ℕ | IsKFamilyColorable H ℱ k} := (rfl)

/-- If `H` is `k`-`ℱ`-colorable, then `familyChromaticNumber H ℱ ≤ k`. -/
theorem familyChromaticNumber_le {H : Hypergraph V} {ℱ : Set (Hypergraph U)} {k : ℕ}
    (hk : IsKFamilyColorable H ℱ k) : familyChromaticNumber H ℱ ≤ k := Nat.sInf_le hk

/-- If `H` is finitely `ℱ`-colorable, it is `(familyChromaticNumber H ℱ)`-`ℱ`-colorable. -/
theorem isKFamilyColorable_familyChromaticNumber {H : Hypergraph V} {ℱ : Set (Hypergraph U)}
    (hne : ∃ k, IsKFamilyColorable H ℱ k) : IsKFamilyColorable H ℱ (familyChromaticNumber H ℱ) :=
  let ⟨k, hk⟩ := hne; Nat.sInf_mem (s := {k | IsKFamilyColorable H ℱ k}) ⟨k, hk⟩

/-- The *complete `r`-uniform hypergraph* $K_n^r$ on `Fin n`. -/
def completeUniform (r n : ℕ) : Hypergraph (Fin n) :=
  (TauCeti.UniformHypergraph.complete r (Fin n)).toHypergraph
lemma completeUniform_def (r n : ℕ) :
    completeUniform r n = (TauCeti.UniformHypergraph.complete r (Fin n)).toHypergraph := (rfl)
@[simp] theorem completeUniform_vertexSet (r n : ℕ) : V(completeUniform r n) = Set.univ :=
  TauCeti.UniformHypergraph.toHypergraph_vertexSet _
@[simp, grind =] theorem mem_completeUniform_edgeSet_iff {r n : ℕ} {e : Set (Fin n)} :
    e ∈ E(completeUniform r n) ↔ e.ncard = r := by
  rw [completeUniform_def, TauCeti.UniformHypergraph.toHypergraph_edgeSet]
  simp only [Set.mem_ofPred_eq, TauCeti.UniformHypergraph.mem_edges_complete]
  refine ⟨fun ⟨f, hf, hfe⟩ ↦ hfe ▸ (Set.ncard_coe_finset f).trans hf, fun he ↦
    ⟨(Set.toFinite e).toFinset, (Set.ncard_eq_toFinset_card e _).symm.trans he,
      Set.Finite.coe_toFinset _⟩⟩

/-- `completeUniform r n` is `r`-uniform. -/
theorem isUniform_completeUniform (r n : ℕ) : (completeUniform r n).IsUniform r :=
  TauCeti.UniformHypergraph.isUniform_toHypergraph _

/-- Every subhypergraph of `completeUniform r n` is `r`-uniform. -/
theorem isUniform_of_isSubhypergraph_completeUniform {r n : ℕ} {H : Hypergraph (Fin n)}
    (hsub : H.IsSubhypergraph (completeUniform r n)) : H.IsUniform r :=
  fun e he ↦ (isUniform_completeUniform r n) e ((isSubhypergraph_iff.mp hsub).2 he)

/-- For `1 ≤ r`, every vertex of `completeUniform r n` has degree `(n - 1).choose (r - 1)`. -/
theorem completeUniform_degree {r n : ℕ} (hr : 1 ≤ r) (v : Fin n) :
    (completeUniform r n).degree v = (n - 1).choose (r - 1) := by
  rw [completeUniform_def, TauCeti.UniformHypergraph.toHypergraph_degree_eq_card_filter]
  have hcard : #((TauCeti.UniformHypergraph.complete r (Fin n)).edges.filter (v ∈ ·)) =
      #((Finset.univ.erase v).powersetCard (r - 1)) := by
    refine Finset.card_bij (fun e _ ↦ e.erase v) ?_ ?_ ?_
    · intro e he
      rw [Finset.mem_filter, TauCeti.UniformHypergraph.mem_edges_complete] at he
      exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase v (Finset.subset_univ e),
        by rw [Finset.card_erase_of_mem he.2, he.1]⟩
    · intro e₁ he₁ e₂ he₂ heq
      rw [Finset.mem_filter] at he₁ he₂
      rw [← Finset.insert_erase he₁.2, heq, Finset.insert_erase he₂.2]
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      have hv : v ∉ s := fun h ↦ (Finset.mem_erase.mp (hs.1 h)).1 rfl
      refine ⟨insert v s, Finset.mem_filter.mpr
        ⟨TauCeti.UniformHypergraph.mem_edges_complete.mpr ?_, Finset.mem_insert_self v s⟩,
        Finset.erase_insert hv⟩
      rw [Finset.card_insert_of_notMem hv, hs.2]; omega
  rw [hcard, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ, Fintype.card_fin]

/-- For `1 ≤ r` and `1 ≤ n`, `(completeUniform r n).maxDegree = (n - 1).choose (r - 1)`. -/
theorem completeUniform_maxDegree {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) :
    (completeUniform r n).maxDegree = (n - 1).choose (r - 1) := by
  have himg : (completeUniform r n).degree '' V(completeUniform r n) =
      {(n - 1).choose (r - 1)} := by
    ext k; simp only [completeUniform_vertexSet, Set.mem_image, Set.mem_univ, true_and,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨v, hv⟩ ↦ hv.symm.trans (completeUniform_degree hr v),
      fun hk ↦ ⟨⟨0, by omega⟩, (completeUniform_degree hr _).trans hk.symm⟩⟩
  rw [maxDegree_def, himg, csSup_singleton]

/-- The extremal `ℱ`-chromatic number $\chi_{\mathcal{F}}^r(d)$. -/
noncomputable def maxFamilyChromaticNumber (r : ℕ) (ℱ : Set (Hypergraph U)) (d : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ (n : ℕ) (H : Hypergraph (Fin n)),
    H.IsSubhypergraph (completeUniform r n) ∧ H.maxDegree = d ∧ familyChromaticNumber H ℱ = k}
lemma maxFamilyChromaticNumber_def (r : ℕ) (ℱ : Set (Hypergraph U)) (d : ℕ) :
    maxFamilyChromaticNumber r ℱ d = sSup {k : ℕ | ∃ (n : ℕ) (H : Hypergraph (Fin n)),
      H.IsSubhypergraph (completeUniform r n) ∧ H.maxDegree = d ∧
        familyChromaticNumber H ℱ = k} := (rfl)

end FamilyColoringAndCompleteUniform

section BalancedTriangle

variable {V U : Type*}

/-- A hypergraph `H` is a *balanced triangle* of uniformity `r` if it consists of three distinct
finite `r`-element hyperedges `E₁, E₂, E₃` covering `V(H)` with empty triple intersection and
pairwise intersections of sizes `⌊r / 2⌋`, `⌊r / 2⌋`, and `⌈r / 2⌉ = (r + 1) / 2`. -/
def IsBalancedTriangle (H : Hypergraph V) (r : ℕ) : Prop :=
  ∃ E₁ E₂ E₃ : Set V,
    E₁ ≠ E₂ ∧ E₁ ≠ E₃ ∧ E₂ ≠ E₃ ∧ E₁.Finite ∧ E₂.Finite ∧ E₃.Finite ∧
    E₁.ncard = r ∧ E₂.ncard = r ∧ E₃.ncard = r ∧
    V(H) = E₁ ∪ E₂ ∪ E₃ ∧ E(H) = {E₁, E₂, E₃} ∧ E₁ ∩ E₂ ∩ E₃ = ∅ ∧
    (E₁ ∩ E₂).ncard = r / 2 ∧ (E₁ ∩ E₃).ncard = r / 2 ∧ (E₂ ∩ E₃).ncard = (r + 1) / 2
lemma isBalancedTriangle_def (H : Hypergraph V) (r : ℕ) :
    IsBalancedTriangle H r ↔ ∃ E₁ E₂ E₃ : Set V,
      E₁ ≠ E₂ ∧ E₁ ≠ E₃ ∧ E₂ ≠ E₃ ∧ E₁.Finite ∧ E₂.Finite ∧ E₃.Finite ∧
      E₁.ncard = r ∧ E₂.ncard = r ∧ E₃.ncard = r ∧ V(H) = E₁ ∪ E₂ ∪ E₃ ∧ E(H) = {E₁, E₂, E₃} ∧
      E₁ ∩ E₂ ∩ E₃ = ∅ ∧ (E₁ ∩ E₂).ncard = r / 2 ∧ (E₁ ∩ E₃).ncard = r / 2 ∧
      (E₂ ∩ E₃).ncard = (r + 1) / 2 := Iff.rfl
@[grind =] theorem isBalancedTriangle_iff {H : Hypergraph V} {r : ℕ} :
    IsBalancedTriangle H r ↔ ∃ E₁ E₂ E₃ : Set V,
      E₁ ≠ E₂ ∧ E₁ ≠ E₃ ∧ E₂ ≠ E₃ ∧ E₁.Finite ∧ E₂.Finite ∧ E₃.Finite ∧
      E₁.ncard = r ∧ E₂.ncard = r ∧ E₃.ncard = r ∧ V(H) = E₁ ∪ E₂ ∪ E₃ ∧ E(H) = {E₁, E₂, E₃} ∧
      E₁ ∩ E₂ ∩ E₃ = ∅ ∧ (E₁ ∩ E₂).ncard = r / 2 ∧ (E₁ ∩ E₃).ncard = r / 2 ∧
      (E₂ ∩ E₃).ncard = (r + 1) / 2 := Iff.rfl

/-- Every balanced triangle of uniformity `r` is `r`-uniform. -/
theorem IsBalancedTriangle.isUniform {H : Hypergraph V} {r : ℕ} (hH : IsBalancedTriangle H r) :
    H.IsUniform r := by
  obtain ⟨E₁, E₂, E₃, -, -, -, hf₁, hf₂, hf₃, hc₁, hc₂, hc₃, -, hE, -⟩ := hH
  intro e he; rw [hE] at he
  rcases he with rfl | rfl | rfl <;> [exact ⟨hf₁, hc₁⟩; exact ⟨hf₂, hc₂⟩; exact ⟨hf₃, hc₃⟩]

/-- Every balanced triangle has size `3`. -/
theorem IsBalancedTriangle.size_eq {H : Hypergraph V} {r : ℕ} (hH : IsBalancedTriangle H r) :
    H.size = 3 := by
  obtain ⟨E₁, E₂, E₃, h₁₂, h₁₃, h₂₃, -, -, -, -, -, -, -, hE, -⟩ := hH
  rw [size_def, hE, Set.ncard_insert_of_notMem (by simp [h₁₂, h₁₃]), Set.ncard_pair h₂₃]

/-- Every balanced triangle of uniformity `r ≥ 2` is connected. -/
theorem IsBalancedTriangle.isConnected {H : Hypergraph V} {r : ℕ} (hH : IsBalancedTriangle H r)
    (hr : 2 ≤ r) : H.IsConnected := by
  obtain ⟨E₁, E₂, E₃, -, -, -, hf₁, -, -, -, -, -, hV, hE, -, h₁₂, h₁₃, -⟩ := hH
  obtain ⟨x₁₂, hx₁₂_1, hx₁₂_2⟩ := (Set.ncard_pos (hf₁.inter_of_left E₂)).mp (by omega)
  obtain ⟨x₁₃, hx₁₃_1, hx₁₃_3⟩ := (Set.ncard_pos (hf₁.inter_of_left E₃)).mp (by omega)
  have hE₁ : E₁ ∈ E(H) := hE ▸ by simp
  have hE₂ : E₂ ∈ E(H) := hE ▸ by simp
  have hE₃ : E₃ ∈ E(H) := hE ▸ by simp
  have hfrom : ∀ u ∈ V(H), H.VertReachable x₁₂ u := fun u hu ↦ by
    rw [hV] at hu
    rcases hu with (hu₁ | hu₂) | hu₃
    · exact VertReachable.of_mem_edgeSet hE₁ hx₁₂_1 hu₁
    · exact VertReachable.of_mem_edgeSet hE₂ hx₁₂_2 hu₂
    · exact (VertReachable.of_mem_edgeSet hE₁ hx₁₂_1 hx₁₃_1).trans
        (VertReachable.of_mem_edgeSet hE₃ hx₁₃_3 hu₃)
  exact ⟨⟨x₁₂, hV ▸ Or.inl (Or.inl hx₁₂_1)⟩, fun u hu v hv ↦ (hfrom u hu).symm.trans (hfrom v hv)⟩

private lemma mapSet_union {G : Hypergraph V} {H : Hypergraph U} (e : V(G) ≃ V(H)) (s t : Set V) :
    mapSet e (s ∪ t) = mapSet e s ∪ mapSet e t := by
  ext y; simp only [mem_mapSet_iff, Set.mem_union]
  exact ⟨fun ⟨x, hx, hy⟩ ↦ hx.elim (fun h ↦ Or.inl ⟨x, h, hy⟩) (fun h ↦ Or.inr ⟨x, h, hy⟩),
    fun h ↦ h.elim (fun ⟨x, hx, hy⟩ ↦ ⟨x, Or.inl hx, hy⟩) (fun ⟨x, hx, hy⟩ ↦ ⟨x, Or.inr hx, hy⟩)⟩

private lemma mapSet_inter {G : Hypergraph V} {H : Hypergraph U} (e : V(G) ≃ V(H)) (s t : Set V) :
    mapSet e (s ∩ t) = mapSet e s ∩ mapSet e t := by
  ext y; simp only [mem_mapSet_iff, Set.mem_inter_iff]
  refine ⟨fun ⟨x, ⟨hs, ht⟩, hy⟩ ↦ ⟨⟨x, hs, hy⟩, ⟨x, ht, hy⟩⟩, ?_⟩
  rintro ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, h₂⟩⟩
  exact ⟨x₁, ⟨hx₁, e.injective (Subtype.ext h₂) ▸ hx₂⟩, rfl⟩

/-- Hypergraph isomorphisms preserve balanced triangles. -/
theorem Iso.isBalancedTriangle {G : Hypergraph V} {H : Hypergraph U} (φ : G.Iso H) {r : ℕ}
    (hG : IsBalancedTriangle G r) : IsBalancedTriangle H r := by
  obtain ⟨E₁, E₂, E₃, h₁₂, h₁₃, h₂₃, hf₁, hf₂, hf₃, hc₁, hc₂, hc₃, hV, hE, hcap,
    h₁₂c, h₁₃c, h₂₃c⟩ := hG
  have hs₁ : E₁ ⊆ V(G) := hV ▸ Set.subset_union_left.trans Set.subset_union_left
  have hs₂ : E₂ ⊆ V(G) := hV ▸ Set.subset_union_right.trans Set.subset_union_left
  have hs₃ : E₃ ⊆ V(G) := hV ▸ Set.subset_union_right
  have hinj : ∀ {A B : Set V}, A ⊆ V(G) → B ⊆ V(G) →
      mapSet φ.toEquiv A = mapSet φ.toEquiv B → A = B := fun hA hB heq ↦ by
    rw [← mapSet_symm_mapSet φ.toEquiv hA, ← mapSet_symm_mapSet φ.toEquiv hB, heq]
  refine ⟨mapSet φ.toEquiv E₁, mapSet φ.toEquiv E₂, mapSet φ.toEquiv E₃,
    fun h ↦ h₁₂ (hinj hs₁ hs₂ h), fun h ↦ h₁₃ (hinj hs₁ hs₃ h), fun h ↦ h₂₃ (hinj hs₂ hs₃ h),
    (finite_mapSet_iff φ.toEquiv hs₁).mpr hf₁, (finite_mapSet_iff φ.toEquiv hs₂).mpr hf₂,
    (finite_mapSet_iff φ.toEquiv hs₃).mpr hf₃,
    (ncard_mapSet φ.toEquiv hs₁).trans hc₁, (ncard_mapSet φ.toEquiv hs₂).trans hc₂,
    (ncard_mapSet φ.toEquiv hs₃).trans hc₃, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← mapSet_union, ← mapSet_union, ← hV]
    ext y; simp only [mem_mapSet_iff]
    refine ⟨fun hy ↦ ⟨φ.toEquiv.symm ⟨y, hy⟩, (φ.toEquiv.symm ⟨y, hy⟩).2,
      congrArg Subtype.val (φ.toEquiv.apply_symm_apply ⟨y, hy⟩)⟩,
      fun ⟨x, _, hx⟩ ↦ hx ▸ (φ.toEquiv x).2⟩
  · rw [← φ.map_edgeSet, hE]; ext f; simp
  · rw [← mapSet_inter, ← mapSet_inter, hcap]; ext y; simp [mem_mapSet_iff]
  · rw [← mapSet_inter, ncard_mapSet φ.toEquiv (Set.inter_subset_left.trans hs₁), h₁₂c]
  · rw [← mapSet_inter, ncard_mapSet φ.toEquiv (Set.inter_subset_left.trans hs₁), h₁₃c]
  · rw [← mapSet_inter, ncard_mapSet φ.toEquiv (Set.inter_subset_left.trans hs₂), h₂₃c]

private lemma ncard_fin_Ico {N a b : ℕ} (hab : a ≤ b) (hbN : b ≤ N) :
    ({i : Fin N | a ≤ i.val ∧ i.val < b} : Set (Fin N)).ncard = b - a := by
  let e : Fin (b - a) ≃ {i : Fin N // a ≤ i.val ∧ i.val < b} :=
    { toFun := fun j ↦ ⟨⟨a + j.val, by omega⟩, by dsimp; omega⟩
      invFun := fun i ↦ ⟨i.1.val - a, by omega⟩
      left_inv := fun j ↦ by ext; dsimp; omega
      right_inv := fun i ↦ by ext; dsimp; omega }
  rw [← Nat.card_coe_set_eq]
  exact (Nat.card_congr e.symm).trans (Nat.card_fin _)

/-- The canonical balanced triangle of uniformity `r` on `Fin ((3 * r + 1) / 2)`. -/
def balancedTriangle (r : ℕ) : Hypergraph (Fin ((3 * r + 1) / 2)) where
  vertexSet := Set.univ
  edgeSet :=
    {{i | i.val < r},
     {i | (r % 2 ≤ i.val ∧ i.val < (r + 1) / 2) ∨ r ≤ i.val},
     {i | (r + 1) / 2 ≤ i.val}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _
lemma balancedTriangle_def (r : ℕ) :
    balancedTriangle r =
      { vertexSet := Set.univ
        edgeSet :=
          {{i | i.val < r},
           {i | (r % 2 ≤ i.val ∧ i.val < (r + 1) / 2) ∨ r ≤ i.val},
           {i | (r + 1) / 2 ≤ i.val}}
        subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ } := (rfl)
@[simp]
theorem balancedTriangle_edgeSet (r : ℕ) :
    E(balancedTriangle r) =
      {{i | i.val < r},
       {i | (r % 2 ≤ i.val ∧ i.val < (r + 1) / 2) ∨ r ≤ i.val},
       {i | (r + 1) / 2 ≤ i.val}} := (rfl)
@[simp]
theorem balancedTriangle_vertexSet (r : ℕ) : V(balancedTriangle r) = Set.univ := (rfl)
@[simp]
theorem balancedTriangle_order (r : ℕ) : (balancedTriangle r).order = (3 * r + 1) / 2 := by
  simp [order_def]

/-- For `2 ≤ r`, `balancedTriangle r` satisfies `IsBalancedTriangle r`. -/
theorem isBalancedTriangle_balancedTriangle {r : ℕ} (hr : 2 ≤ r) :
    IsBalancedTriangle (balancedTriangle r) r := by
  let E₁ : Set (Fin ((3 * r + 1) / 2)) := {i | i.val < r}
  let E₂ : Set (Fin ((3 * r + 1) / 2)) := {i | (r % 2 ≤ i.val ∧ i.val < (r + 1) / 2) ∨ r ≤ i.val}
  let E₃ : Set (Fin ((3 * r + 1) / 2)) := {i | (r + 1) / 2 ≤ i.val}
  have h12 : E₁ ∩ E₂ = {i | r % 2 ≤ i.val ∧ i.val < (r + 1) / 2} := by
    ext i; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, E₁, E₂]; omega
  have h13 : E₁ ∩ E₃ = {i | (r + 1) / 2 ≤ i.val ∧ i.val < r} := by
    ext i; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, E₁, E₃]; omega
  have h23 : E₂ ∩ E₃ = {i | r ≤ i.val ∧ i.val < (3 * r + 1) / 2} := by
    ext i; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, E₂, E₃]; have := i.2; omega
  have h2_eq : E₂ = {i | r % 2 ≤ i.val ∧ i.val < (r + 1) / 2} ∪
      {i | r ≤ i.val ∧ i.val < (3 * r + 1) / 2} := by
    ext i; simp only [Set.mem_union, Set.mem_ofPred_eq, E₂]; have := i.2; omega
  have h2_disj : Disjoint ({i : Fin ((3 * r + 1) / 2) | r % 2 ≤ i.val ∧ i.val < (r + 1) / 2})
      ({i : Fin ((3 * r + 1) / 2) | r ≤ i.val ∧ i.val < (3 * r + 1) / 2}) :=
    Set.disjoint_left.mpr fun i h₁ h₂ ↦ by simp only [Set.mem_ofPred_eq] at h₁ h₂; omega
  refine ⟨E₁, E₂, E₃, ?_, ?_, ?_, Set.toFinite _, Set.toFinite _, Set.toFinite _,
    ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · intro h; have hm : (⟨r, by omega⟩ : Fin ((3 * r + 1) / 2)) ∈ E₂ := Or.inr le_rfl
    rw [← h] at hm; simp only [E₁, Set.mem_ofPred_eq] at hm; omega
  · intro h; have hm : (⟨r, by omega⟩ : Fin ((3 * r + 1) / 2)) ∈ E₃ := by
      simp only [E₃, Set.mem_ofPred_eq]; omega
    rw [← h] at hm; simp only [E₁, Set.mem_ofPred_eq] at hm; omega
  · intro h; have hm : (⟨(r + 1) / 2, by omega⟩ : Fin ((3 * r + 1) / 2)) ∈ E₃ := by
      simp only [E₃, Set.mem_ofPred_eq]; omega
    rw [← h] at hm; simp only [E₂, Set.mem_ofPred_eq] at hm; omega
  · have h1 : E₁ = {i | 0 ≤ i.val ∧ i.val < r} := by ext i; simp [E₁]
    rw [h1, ncard_fin_Ico (by omega) (by omega)]; omega
  · rw [h2_eq, Set.ncard_union_eq h2_disj (Set.toFinite _) (Set.toFinite _),
      ncard_fin_Ico (by omega) (by omega), ncard_fin_Ico (by omega) (by omega)]; omega
  · have h3 : E₃ = {i | (r + 1) / 2 ≤ i.val ∧ i.val < (3 * r + 1) / 2} := by
      ext i; simp only [E₃, Set.mem_ofPred_eq]; have := i.2; omega
    rw [h3, ncard_fin_Ico (by omega) (by omega)]; omega
  · ext i; simp only [balancedTriangle_vertexSet, Set.mem_univ, Set.mem_union,
      Set.mem_ofPred_eq, E₁, E₃, true_iff]; omega
  · ext i; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false,
      Set.mem_ofPred_eq, E₁, E₂, E₃]; omega
  · rw [h12, ncard_fin_Ico (by omega) (by omega)]; omega
  · rw [h13, ncard_fin_Ico (by omega) (by omega)]; omega
  · rw [h23, ncard_fin_Ico (by omega) (by omega)]; omega

/-- For `2 ≤ r`, `balancedTriangle r` is `r`-uniform. -/
theorem isUniform_balancedTriangle {r : ℕ} (hr : 2 ≤ r) : (balancedTriangle r).IsUniform r :=
  (isBalancedTriangle_balancedTriangle hr).isUniform

/-- For `2 ≤ r`, `balancedTriangle r` is connected. -/
theorem isConnected_balancedTriangle {r : ℕ} (hr : 2 ≤ r) : (balancedTriangle r).IsConnected :=
  (isBalancedTriangle_balancedTriangle hr).isConnected hr

/-- For `2 ≤ r`, `balancedTriangle r` has `3` hyperedges. -/
theorem balancedTriangle_size {r : ℕ} (hr : 2 ≤ r) : (balancedTriangle r).size = 3 :=
  (isBalancedTriangle_balancedTriangle hr).size_eq

private def finSumFourEquiv (r : ℕ) :
    (Fin (r % 2) ⊕ Fin (r / 2)) ⊕ (Fin (r / 2) ⊕ Fin ((r + 1) / 2)) ≃ Fin ((3 * r + 1) / 2) :=
  ((Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv).trans (finCongr (by omega))

/-- For `2 ≤ r`, a hypergraph `H` is a balanced triangle of uniformity `r` if and only if it is
isomorphic to `balancedTriangle r`. -/
theorem isBalancedTriangle_iff_nonempty_iso {H : Hypergraph V} {r : ℕ} (hr : 2 ≤ r) :
    IsBalancedTriangle H r ↔ Nonempty (H.Iso (balancedTriangle r)) := by
  classical
  refine ⟨fun hH ↦ ?_,
    fun ⟨φ⟩ ↦ Iso.isBalancedTriangle φ.symm (isBalancedTriangle_balancedTriangle hr)⟩
  obtain ⟨E₁, E₂, E₃, -, -, -, hf₁, hf₂, hf₃, hc₁, hc₂, hc₃, hV, hE, hcap,
    h₁₂c, h₁₃c, h₂₃c⟩ := hH
  let P₁ : Set V := E₁ \ (E₂ ∪ E₃)
  let A₁₂ : Set V := E₁ ∩ E₂
  let A₁₃ : Set V := E₁ ∩ E₃
  let A₂₃ : Set V := E₂ ∩ E₃
  have h123 : ∀ x, x ∈ E₁ → x ∈ E₂ → x ∉ E₃ := fun x h1 h2 h3 ↦ by
    have : x ∈ E₁ ∩ E₂ ∩ E₃ := ⟨⟨h1, h2⟩, h3⟩; rwa [hcap] at this
  have hd12_13 : Disjoint A₁₂ A₁₃ := Set.disjoint_left.mpr fun x h1 h2 ↦ h123 x h1.1 h1.2 h2.2
  have hd12_23 : Disjoint A₁₂ A₂₃ := Set.disjoint_left.mpr fun x h1 h2 ↦ h123 x h1.1 h1.2 h2.2
  have hd13_23 : Disjoint A₁₃ A₂₃ := Set.disjoint_left.mpr fun x h1 h2 ↦ h123 x h1.1 h2.1 h1.2
  have hE₂_eq : A₁₂ ∪ A₂₃ = E₂ := Set.eq_of_subset_of_ncard_le
    (Set.union_subset Set.inter_subset_right Set.inter_subset_left) (by
      rw [Set.ncard_union_eq hd12_23 (hf₁.inter_of_left E₂) (hf₂.inter_of_left E₃), h₁₂c, h₂₃c, hc₂]
      omega) hf₂
  have hE₃_eq : A₁₃ ∪ A₂₃ = E₃ := Set.eq_of_subset_of_ncard_le
    (Set.union_subset Set.inter_subset_right Set.inter_subset_right) (by
      rw [Set.ncard_union_eq hd13_23 (hf₁.inter_of_left E₃) (hf₂.inter_of_left E₃), h₁₃c, h₂₃c, hc₃]
      omega) hf₃
  have hE₁_eq : P₁ ∪ (A₁₂ ∪ A₁₃) = E₁ := by
    ext x; simp only [Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff, P₁, A₁₂, A₁₃]; tauto
  have hP₁_card : P₁.ncard = r % 2 := by
    have hdp : Disjoint P₁ (A₁₂ ∪ A₁₃) := Set.disjoint_left.mpr fun x hP hA ↦
      hA.elim (fun h ↦ hP.2 (Or.inl h.2)) (fun h ↦ hP.2 (Or.inr h.2))
    have hsum := Set.ncard_union_eq hdp hf₁.sdiff
      ((hf₁.inter_of_left E₂).union (hf₁.inter_of_left E₃))
    rw [hE₁_eq, hc₁, Set.ncard_union_eq hd12_13 (hf₁.inter_of_left E₂) (hf₁.inter_of_left E₃),
      h₁₂c, h₁₃c] at hsum; omega
  have hcov : ∀ v : V(H), v.1 ∉ P₁ → v.1 ∉ A₁₂ → v.1 ∉ A₁₃ → v.1 ∈ A₂₃ := fun v h0 h12 h13 ↦ by
    have hv : v.1 ∈ (P₁ ∪ (A₁₂ ∪ A₁₃)) ∪ (A₁₂ ∪ A₂₃) ∪ (A₁₃ ∪ A₂₃) := by
      rw [hE₁_eq, hE₂_eq, hE₃_eq, ← hV]; exact v.2
    simp only [Set.mem_union] at hv; tauto
  let splitV : V(H) ≃ (P₁ ⊕ A₁₂) ⊕ (A₁₃ ⊕ A₂₃) :=
    { toFun := fun v ↦
        if h0 : v.1 ∈ P₁ then Sum.inl (Sum.inl ⟨v.1, h0⟩)
        else if h12 : v.1 ∈ A₁₂ then Sum.inl (Sum.inr ⟨v.1, h12⟩)
        else if h13 : v.1 ∈ A₁₃ then Sum.inr (Sum.inl ⟨v.1, h13⟩)
        else Sum.inr (Sum.inr ⟨v.1, hcov v h0 h12 h13⟩)
      invFun := fun
        | Sum.inl (Sum.inl x) => ⟨x.1, hV ▸ Or.inl (Or.inl x.2.1)⟩
        | Sum.inl (Sum.inr x) => ⟨x.1, hV ▸ Or.inl (Or.inl x.2.1)⟩
        | Sum.inr (Sum.inl x) => ⟨x.1, hV ▸ Or.inl (Or.inl x.2.1)⟩
        | Sum.inr (Sum.inr x) => ⟨x.1, hV ▸ Or.inl (Or.inr x.2.1)⟩
      left_inv := fun v ↦ by
        by_cases h0 : v.1 ∈ P₁ <;> [simp [h0]; by_cases h12 : v.1 ∈ A₁₂ <;>
          [simp [h0, h12]; by_cases h13 : v.1 ∈ A₁₃ <;> simp [h0, h12, h13]]]
      right_inv := by
        rintro ((⟨x, hx⟩ | ⟨x, hx⟩) | (⟨x, hx⟩ | ⟨x, hx⟩))
        · simp [hx]
        · have hn0 : x ∉ P₁ := fun hp ↦ hp.2 (Or.inl hx.2); simp [hn0, hx]
        · have hn0 : x ∉ P₁ := fun hp ↦ hp.2 (Or.inr hx.2)
          have hn12 : x ∉ A₁₂ := Set.disjoint_right.mp hd12_13 hx
          simp [hn0, hn12, hx]
        · have hn0 : x ∉ P₁ := fun hp ↦ hp.2 (Or.inl hx.1)
          have hn12 : x ∉ A₁₂ := Set.disjoint_right.mp hd12_23 hx
          have hn13 : x ∉ A₁₃ := Set.disjoint_right.mp hd13_23 hx
          simp [hn0, hn12, hn13] }
  let e₀ : P₁ ≃ Fin (r % 2) :=
    hf₁.sdiff.equivFin.trans (finCongr (by rw [Nat.card_coe_set_eq, hP₁_card]))
  let e₁₂ : A₁₂ ≃ Fin (r / 2) :=
    (hf₁.inter_of_left E₂).equivFin.trans (finCongr (by rw [Nat.card_coe_set_eq, h₁₂c]))
  let e₁₃ : A₁₃ ≃ Fin (r / 2) :=
    (hf₁.inter_of_left E₃).equivFin.trans (finCongr (by rw [Nat.card_coe_set_eq, h₁₃c]))
  let e₂₃ : A₂₃ ≃ Fin ((r + 1) / 2) :=
    (hf₂.inter_of_left E₃).equivFin.trans (finCongr (by rw [Nat.card_coe_set_eq, h₂₃c]))
  let eMid := (e₀.sumCongr e₁₂).sumCongr (e₁₃.sumCongr e₂₃)
  let univEq : Fin ((3 * r + 1) / 2) ≃ V(balancedTriangle r) :=
    ⟨fun i ↦ ⟨i, Set.mem_univ _⟩, fun i ↦ i.1, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let eqv : V(H) ≃ V(balancedTriangle r) :=
    splitV.trans (eMid.trans ((finSumFourEquiv r).trans univEq))
  have hval : ∀ x, ((finSumFourEquiv r x : Fin ((3 * r + 1) / 2)) : ℕ) = match x with
      | Sum.inl (Sum.inl j) => j.val
      | Sum.inl (Sum.inr j) => r % 2 + j.val
      | Sum.inr (Sum.inl j) => (r % 2 + r / 2) + j.val
      | Sum.inr (Sum.inr j) => (r % 2 + r / 2) + (r / 2 + j.val) := by
    rintro ((j | j) | (j | j)) <;>
      simp [finSumFourEquiv, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  have hmem_img : ∀ {S : Set V} {P : Fin ((3 * r + 1) / 2) → Prop},
      (∀ s : (P₁ ⊕ A₁₂) ⊕ (A₁₃ ⊕ A₂₃),
        (splitV.symm s).1 ∈ S ↔ P (finSumFourEquiv r (eMid s))) → mapSet eqv S = {i | P i} := by
    intro S P hiff
    ext i
    have hval_eq : (eqv (eqv.symm ⟨i, Set.mem_univ _⟩)).1 = i :=
      congrArg Subtype.val (eqv.apply_symm_apply ⟨i, Set.mem_univ _⟩)
    rw [← hval_eq, val_mem_mapSet_iff eqv]
    have h1 := hiff (splitV (eqv.symm ⟨i, Set.mem_univ _⟩))
    have h2 : finSumFourEquiv r (eMid (splitV (eqv.symm ⟨i, Set.mem_univ _⟩))) =
        (eqv (eqv.symm ⟨i, Set.mem_univ _⟩)).1 := rfl
    rw [Equiv.symm_apply_apply, h2] at h1
    exact h1
  have hm1 : mapSet eqv E₁ = {i | i.val < r} := hmem_img fun s ↦ by
    rcases s with ((⟨x, hx⟩ | ⟨x, hx⟩) | (⟨x, hx⟩ | ⟨x, hx⟩)) <;>
      simp only [splitV, Equiv.coe_fn_symm_mk, eMid, Equiv.sumCongr_apply,
        Sum.map_inl, Sum.map_inr, hval]
    · have := (e₀ ⟨x, hx⟩).2; exact iff_of_true hx.1 (by omega)
    · have := (e₁₂ ⟨x, hx⟩).2; exact iff_of_true hx.1 (by omega)
    · have := (e₁₃ ⟨x, hx⟩).2; exact iff_of_true hx.1 (by omega)
    · exact iff_of_false (fun h1 ↦ h123 x h1 hx.1 hx.2) (by omega)
  have hm2 : mapSet eqv E₂ = {i | (r % 2 ≤ i.val ∧ i.val < (r + 1) / 2) ∨ r ≤ i.val} :=
    hmem_img fun s ↦ by
      rcases s with ((⟨x, hx⟩ | ⟨x, hx⟩) | (⟨x, hx⟩ | ⟨x, hx⟩)) <;>
        simp only [splitV, Equiv.coe_fn_symm_mk, eMid, Equiv.sumCongr_apply,
          Sum.map_inl, Sum.map_inr, hval]
      · have := (e₀ ⟨x, hx⟩).2; exact iff_of_false (fun h2 ↦ hx.2 (Or.inl h2)) (by omega)
      · have := (e₁₂ ⟨x, hx⟩).2; exact iff_of_true hx.2 (by omega)
      · have := (e₁₃ ⟨x, hx⟩).2; exact iff_of_false (fun h2 ↦ h123 x hx.1 h2 hx.2) (by omega)
      · exact iff_of_true hx.1 (by omega)
  have hm3 : mapSet eqv E₃ = {i | (r + 1) / 2 ≤ i.val} := hmem_img fun s ↦ by
    rcases s with ((⟨x, hx⟩ | ⟨x, hx⟩) | (⟨x, hx⟩ | ⟨x, hx⟩)) <;>
      simp only [splitV, Equiv.coe_fn_symm_mk, eMid, Equiv.sumCongr_apply,
        Sum.map_inl, Sum.map_inr, hval]
    · have := (e₀ ⟨x, hx⟩).2; exact iff_of_false (fun h3 ↦ hx.2 (Or.inr h3)) (by omega)
    · have := (e₁₂ ⟨x, hx⟩).2; exact iff_of_false (fun h3 ↦ h123 x hx.1 hx.2 h3) (by omega)
    · exact iff_of_true hx.2 (by omega)
    · exact iff_of_true hx.2 (by omega)
  refine ⟨⟨eqv, ?_⟩⟩
  rw [hE]; ext f
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, balancedTriangle]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, rfl | rfl | rfl, rfl⟩
    · exact Or.inl hm1
    · exact Or.inr (Or.inl hm2)
    · exact Or.inr (Or.inr hm3)
  · rintro (rfl | rfl | rfl)
    · exact ⟨E₁, Or.inl rfl, hm1⟩
    · exact ⟨E₂, Or.inr (Or.inl rfl), hm2⟩
    · exact ⟨E₃, Or.inr (Or.inr rfl), hm3⟩

/-- For `3 ≤ r`, `balancedTriangle r` admits a proper `2`-coloring into `Bool`. -/
theorem exists_isProperColoring_bool_balancedTriangle {r : ℕ} (hr : 3 ≤ r) :
    ∃ c : Fin ((3 * r + 1) / 2) → Bool, (balancedTriangle r).IsProperColoring c := by
  let c : Fin ((3 * r + 1) / 2) → Bool := fun i ↦ decide (i.val = 0 ∨ i.val = r)
  refine ⟨c, ?_⟩
  rintro e (rfl | rfl | rfl)
  · exact ⟨⟨0, by omega⟩, by simp only [Set.mem_ofPred_eq]; omega,
      ⟨1, by omega⟩, by simp only [Set.mem_ofPred_eq]; omega,
      by simp [c, show (1 : ℕ) ≠ r by omega]⟩
  · exact ⟨⟨r, by omega⟩, by simp only [Set.mem_ofPred_eq]; omega,
      ⟨r + 1, by omega⟩, by simp only [Set.mem_ofPred_eq]; omega, by simp [c]⟩
  · exact ⟨⟨r, by omega⟩, by simp only [Set.mem_ofPred_eq]; omega,
      ⟨r + 1, by omega⟩, by simp only [Set.mem_ofPred_eq]; omega, by simp [c]⟩

/-- For `r = 2`, `balancedTriangle 2` admits no proper `2`-coloring into `Bool`. -/
theorem not_exists_isProperColoring_bool_balancedTriangle_two :
    ¬ ∃ c : Fin ((3 * 2 + 1) / 2) → Bool, (balancedTriangle 2).IsProperColoring c := by
  rintro ⟨c, hc⟩
  have h1 := (isProperColoring_def _ c).mp hc _ (Or.inl rfl)
  have h2 := (isProperColoring_def _ c).mp hc _ (Or.inr (Or.inl rfl))
  have h3 := (isProperColoring_def _ c).mp hc _ (Or.inr (Or.inr rfl))
  have hc01 : c ⟨0, by decide⟩ ≠ c ⟨1, by decide⟩ := by
    obtain ⟨u, hu, v, hv, huv⟩ := h1; fin_cases u <;> fin_cases v <;> simp_all [ne_comm]
  have hc02 : c ⟨0, by decide⟩ ≠ c ⟨2, by decide⟩ := by
    obtain ⟨u, hu, v, hv, huv⟩ := h2; fin_cases u <;> fin_cases v <;> simp_all [ne_comm]
  have hc12 : c ⟨1, by decide⟩ ≠ c ⟨2, by decide⟩ := by
    obtain ⟨u, hu, v, hv, huv⟩ := h3; fin_cases u <;> fin_cases v <;> simp_all [ne_comm]
  revert hc01 hc02 hc12
  cases c ⟨0, by decide⟩ <;> cases c ⟨1, by decide⟩ <;> cases c ⟨2, by decide⟩ <;> decide

end BalancedTriangle

end Papers.arxiv_2607_06082
