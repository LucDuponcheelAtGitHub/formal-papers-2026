module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muskan Khaneja, Prasant Singh, "Minimum
   Schubert Codewords and Second-Minimum Grassmann Codewords", arXiv:2609.04916 (v2),
   https://arxiv.org/abs/2609.04916v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2609_04916.Decomposability

/-!
# Sums of Completely Decomposable Exterior Vectors (Ghorpade–Patil–Pillai Lemma 3)

This module proves Lemma 3 of Ghorpade, Patil, and Pillai, used in Section 4 (Lemma `d`) of
Muskan Khaneja and Prasant Singh, *Minimum Schubert Codewords and Second-Minimum Grassmann
Codewords* (`arXiv:2609.04916v2`): if $\omega_1, \omega_2 \in \bigwedge^k V$ are completely
decomposable with $\dim_F(V_{\omega_1} \cap V_{\omega_2}) + 2 \le k$, then $\omega_1 + \omega_2 \ne
0$, $V_{\omega_1 + \omega_2} = V_{\omega_1} \cap V_{\omega_2}$, and $\omega_1 + \omega_2$ is not
completely decomposable.

## Main declarations

- `Papers.arxiv_2609_04916.annihilatorSubspace_add_eq_inf_of_isDecomposable`
- `Papers.arxiv_2609_04916.not_isDecomposable_add_of_finrank_inf_le`

## Source correspondence

- Section 4 (`main.tex`, lines 619–647): Ghorpade–Patil–Pillai
  Lemma 3 cited in Lemma `d`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_04916

open scoped BigOperators

section DecomposableSums

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

private lemma card_sdiff_le_one_of_insert_eq {α : Type*} [DecidableEq α] {s₁ s₂ : Finset α}
    {x₁ x₂ : α} (h : insert x₁ s₁ = insert x₂ s₂) : (s₁ \ s₂).card ≤ 1 := by
  have hsub : s₁ \ s₂ ⊆ {x₂} := by
    intro y hy
    rcases Finset.mem_sdiff.mp hy with ⟨hy1, hy2⟩
    have hy_in : y ∈ insert x₂ s₂ := h ▸ Finset.mem_insert_of_mem hy1
    rcases Finset.mem_insert.mp hy_in with rfl | hy2'
    · exact Finset.mem_singleton_self _
    · exact (hy2 hy2').elim
  exact (Finset.card_le_card hsub).trans (Finset.card_singleton x₂).le

omit [FiniteDimensional F V] in
private lemma basis_repr_exteriorPower_ιMulti_eq_zero_of_notMem {I : Type*} [LinearOrder I]
    {n : ℕ} (e : Module.Basis I F V) {v : Fin n → I} {T : Set.powersetCard I n}
    {t : I} (ht : t ∈ T.val) (htv : t ∉ Set.range v) :
    (e.exteriorPower n).repr (exteriorPower.ιMulti F n (e ∘ v)) T = 0 := by
  rw [exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti]
  have hmem : t ∈ Set.range (Set.powersetCard.ofFinEmbEquiv.symm T) :=
    (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T t).mpr ht
  obtain ⟨j₀, hj₀⟩ := hmem
  refine Matrix.det_eq_zero_of_column_eq_zero j₀ fun i ↦ ?_
  change e.coord (Set.powersetCard.ofFinEmbEquiv.symm T j₀) (e (v i)) = 0
  rw [hj₀, e.coord_apply, e.repr_self, Finsupp.single_apply, ite_eq_right_iff]
  intro h; exact (htv ⟨i, h⟩).elim

omit [FiniteDimensional F V] in
private lemma basis_repr_exteriorPower_ιMulti_snoc_ne_zero {I : Type*} [LinearOrder I]
    {k : ℕ} (e : Module.Basis I F V) {s : Set.powersetCard I k} {i : I} (hi : i ∉ s.val)
    (T : Set.powersetCard I (k + 1)) (hT : T.val = insert i s.val) :
    (e.exteriorPower (k + 1)).repr
      (exteriorPower.ιMulti F (k + 1)
        (Fin.snoc (e ∘ Set.powersetCard.ofFinEmbEquiv.symm s) (e i)))
      T ≠ 0 := by
  let a : Fin k ↪o I := Set.powersetCard.ofFinEmbEquiv.symm s
  let f : Fin (k + 1) → I := Fin.snoc a i
  have hf_inj : Function.Injective f := by
    intro x y hxy
    induction x using Fin.lastCases with
    | last =>
      induction y using Fin.lastCases with
      | last => rfl
      | cast y' =>
        have ha : a y' = i := by simpa [f] using hxy.symm
        have hmem : i ∈ s.val :=
          (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s i).mp ⟨y', ha⟩
        exact (hi hmem).elim
    | cast x' =>
      induction y using Fin.lastCases with
      | last =>
        have ha : a x' = i := by simpa [f] using hxy
        have hmem : i ∈ s.val :=
          (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s i).mp ⟨x', ha⟩
        exact (hi hmem).elim
      | cast y' =>
        have ha : a x' = a y' := by simpa [f] using hxy
        exact congrArg Fin.castSucc (a.injective ha)
  have hrange : Set.range f = (T.val : Set I) := by
    ext x; rw [hT]
    simp only [Finset.coe_insert, Set.mem_insert_iff, SetLike.mem_coe, Set.mem_range]
    constructor
    · rintro ⟨p, rfl⟩
      induction p using Fin.lastCases with
      | last => exact Or.inl (by simp [f])
      | cast q =>
        refine Or.inr ?_
        have hfq : f q.castSucc = a q := by simp [f]
        rw [hfq]
        exact (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s (a q)).mp ⟨q, rfl⟩
    · rintro (rfl | hx)
      · exact ⟨Fin.last k, by simp [f]⟩
      · obtain ⟨q, hq⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s x).mpr hx
        exact ⟨q.castSucc, by simpa [f] using hq⟩
  let g : Fin (k + 1) → I := Set.powersetCard.ofFinEmbEquiv.symm T
  have hg_range : Set.range g = (T.val : Set I) := by
    ext x; exact Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T x
  have hex : ∀ p : Fin (k + 1), ∃ q : Fin (k + 1), g q = f p := fun p ↦ by
    change f p ∈ Set.range g
    rw [hg_range, ← hrange]; exact Set.mem_range_self p
  let eqv : Fin (k + 1) ≃ Fin (k + 1) :=
    Equiv.ofBijective (fun p ↦ Classical.choose (hex p))
      ((Finite.injective_iff_bijective).mp fun p₁ p₂ hp ↦ hf_inj <| by
        have h1 : g (Classical.choose (hex p₁)) = f p₁ := Classical.choose_spec (hex p₁)
        have h2 : g (Classical.choose (hex p₂)) = f p₂ := Classical.choose_spec (hex p₂)
        rw [← h1, ← h2, hp])
  have heqv : g ∘ eqv = f := by
    ext p; exact Classical.choose_spec (hex p)
  have hT_eq : exteriorPower.ιMulti F (k + 1) (e ∘ g) = e.exteriorPower (k + 1) T := by
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  have hfeq : Fin.snoc (e ∘ a) (e i) = e ∘ f := by
    ext p; exact p.lastCases (by simp [f]) (fun q ↦ by simp [f])
  rw [hfeq]
  intro h0
  have hperm : exteriorPower.ιMulti F (k + 1) (e ∘ f) =
      (Equiv.Perm.sign eqv : F) • exteriorPower.ιMulti F (k + 1) (e ∘ g) := by
    have hcomp : e ∘ f = (e ∘ g) ∘ eqv := by rw [← heqv]; rfl
    rw [hcomp]
    exact (exteriorPower.ιMulti F (k + 1)).map_perm (e ∘ g) eqv
  rw [hperm, hT_eq, map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same, smul_eq_mul, mul_one] at h0
  have hunit : IsUnit ((Equiv.Perm.sign eqv : ℤ) : F) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign eqv) with h | h <;> rw [h]
    · simp
    · simp
  exact hunit.ne_zero h0

/-- **Ghorpade–Patil–Pillai Lemma 3**: if $\omega_1, \omega_2 \in \bigwedge^k V$ are completely
decomposable with $\dim_F(V_{\omega_1} \cap V_{\omega_2}) + 2 \le k$, then $\omega_1 + \omega_2 \ne
0$ and $V_{\omega_1 + \omega_2} = V_{\omega_1} \cap V_{\omega_2}$. -/
theorem annihilatorSubspace_add_eq_inf_of_isDecomposable {k : ℕ}
    {ω₁ ω₂ : ⋀[F]^k V} (h₁ : IsDecomposable ω₁) (h₂ : IsDecomposable ω₂)
    (hdim : Module.finrank F ↥(annihilatorSubspace ω₁ ⊓ annihilatorSubspace ω₂) + 2 ≤ k) :
    ω₁ + ω₂ ≠ 0 ∧
      annihilatorSubspace (ω₁ + ω₂) = annihilatorSubspace ω₁ ⊓ annihilatorSubspace ω₂ := by
  classical
  set A₁ := annihilatorSubspace ω₁
  set A₂ := annihilatorSubspace ω₂
  set K := A₁ ⊓ A₂
  let d := Module.finrank F K
  let s := k - d
  have hs2 : 2 ≤ s := by dsimp [s, d]; omega
  obtain ⟨C₁, hC₁⟩ := Submodule.exists_isCompl (K.comap A₁.subtype)
  obtain ⟨C₂, hC₂⟩ := Submodule.exists_isCompl (K.comap A₂.subtype)
  set C₁V : Submodule F V := C₁.map A₁.subtype
  set C₂V : Submodule F V := C₂.map A₂.subtype
  have hKC₁_inf : K ⊓ C₁V = ⊥ := by
    rw [eq_bot_iff]; rintro x ⟨hxK, y, hyC, rfl⟩
    have hy0 : y = 0 := (Submodule.mem_bot _).mp (hC₁.disjoint.le_bot ⟨hxK, hyC⟩)
    simp [hy0]
  have hKC₁_sup : K ⊔ C₁V = A₁ := by
    apply le_antisymm (sup_le inf_le_left (Submodule.map_subtype_le A₁ C₁))
    intro x hx
    have hmem : (⟨x, hx⟩ : A₁) ∈ K.comap A₁.subtype ⊔ C₁ := by
      rw [hC₁.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hmem with ⟨a, ha, b, hb, hab⟩
    have hsum := congrArg A₁.subtype hab
    simp only [Submodule.coe_add, Submodule.coe_subtype] at hsum
    rw [← hsum]
    exact Submodule.add_mem_sup ha ⟨b, hb, rfl⟩
  have hKC₂_inf : K ⊓ C₂V = ⊥ := by
    rw [eq_bot_iff]; rintro x ⟨hxK, y, hyC, rfl⟩
    have hy0 : y = 0 := (Submodule.mem_bot _).mp (hC₂.disjoint.le_bot ⟨hxK, hyC⟩)
    simp [hy0]
  have hKC₂_sup : K ⊔ C₂V = A₂ := by
    apply le_antisymm (sup_le inf_le_right (Submodule.map_subtype_le A₂ C₂))
    intro x hx
    have hmem : (⟨x, hx⟩ : A₂) ∈ K.comap A₂.subtype ⊔ C₂ := by
      rw [hC₂.sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp hmem with ⟨a, ha, b, hb, hab⟩
    have hsum := congrArg A₂.subtype hab
    simp only [Submodule.coe_add, Submodule.coe_subtype] at hsum
    rw [← hsum]
    exact Submodule.add_mem_sup ha ⟨b, hb, rfl⟩
  have hdimC₁ : Module.finrank F C₁V = s := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq K C₁V
    rw [hKC₁_sup, hKC₁_inf, finrank_bot, add_zero, h₁.finrank_annihilatorSubspace] at hmod
    dsimp [s, d]; omega
  have hdimC₂ : Module.finrank F C₂V = s := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq K C₂V
    rw [hKC₂_sup, hKC₂_inf, finrank_bot, add_zero, h₂.finrank_annihilatorSubspace] at hmod
    dsimp [s, d]; omega
  let bK := Module.finBasis F K
  let b₁ := Module.finBasisOfFinrankEq F C₁V hdimC₁
  let b₂ := Module.finBasisOfFinrankEq F C₂V hdimC₂
  let fam : Fin d ⊕ (Fin s ⊕ Fin s) → V :=
    Sum.elim (fun i ↦ (bK i : V)) (Sum.elim (fun i ↦ (b₁ i : V)) (fun i ↦ (b₂ i : V)))
  have hfam_li : LinearIndependent F fam := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hg
    set xK := ∑ i : Fin d, g (Sum.inl i) • (bK i : V)
    set x₁ := ∑ i : Fin s, g (Sum.inr (Sum.inl i)) • (b₁ i : V)
    set x₂ := ∑ i : Fin s, g (Sum.inr (Sum.inr i)) • (b₂ i : V)
    have hxK_mem : xK ∈ K := Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (bK i).2
    have hx₁_mem : x₁ ∈ C₁V := Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (b₁ i).2
    have hx₂_mem : x₂ ∈ C₂V := Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (b₂ i).2
    have hx_sum : xK + (x₁ + x₂) = 0 := by simpa [xK, x₁, x₂, fam, add_assoc] using hg
    have hx12_A₁ : xK + x₁ ∈ A₁ :=
      Submodule.add_mem _ hxK_mem.1 (hKC₁_sup ▸ Submodule.mem_sup_right hx₁_mem)
    have hx2_eq : x₂ = -(xK + x₁) :=
      eq_neg_of_add_eq_zero_right (by rw [add_assoc]; exact hx_sum)
    have hx2_A₂ : x₂ ∈ A₂ := hKC₂_sup ▸ Submodule.mem_sup_right hx₂_mem
    have hx2_A₁ : x₂ ∈ A₁ := hx2_eq ▸ Submodule.neg_mem _ hx12_A₁
    have hx2_K : x₂ ∈ K := ⟨hx2_A₁, hx2_A₂⟩
    have hx2_in : x₂ ∈ K ⊓ C₂V := ⟨hx2_K, hx₂_mem⟩
    have hx2_0 : x₂ = 0 := (Submodule.mem_bot _).mp (hKC₂_inf ▸ hx2_in)
    have hx₁_K : x₁ ∈ K := by
      have : x₁ = -xK := by
        rw [hx2_0, add_zero] at hx_sum; exact eq_neg_of_add_eq_zero_right hx_sum
      exact this ▸ Submodule.neg_mem _ hxK_mem
    have hx₁_in : x₁ ∈ K ⊓ C₁V := ⟨hx₁_K, hx₁_mem⟩
    have hx₁_0 : x₁ = 0 := (Submodule.mem_bot _).mp (hKC₁_inf ▸ hx₁_in)
    have hxK_0 : xK = 0 := by rw [hx₁_0, hx2_0, add_zero, add_zero] at hx_sum; exact hx_sum
    intro idx
    rcases idx with i | (i | i)
    · have h0 : (∑ j : Fin d, g (Sum.inl j) • bK j) = 0 :=
        Subtype.ext (by simpa [xK] using hxK_0)
      exact (Fintype.linearIndependent_iff.mp bK.linearIndependent) _ h0 i
    · have h0 : (∑ j : Fin s, g (Sum.inr (Sum.inl j)) • b₁ j) = 0 :=
        Subtype.ext (by simpa [x₁] using hx₁_0)
      exact (Fintype.linearIndependent_iff.mp b₁.linearIndependent) _ h0 i
    · have h0 : (∑ j : Fin s, g (Sum.inr (Sum.inr j)) • b₂ j) = 0 :=
        Subtype.ext (by simpa [x₂] using hx2_0)
      exact (Fintype.linearIndependent_iff.mp b₂.linearIndependent) _ h0 i
  have hs_fam : LinearIndepOn F id (Set.range fam) := by
    have hcomp : ((↑) : Set.range fam → V) = fam ∘ (Equiv.ofInjective fam hfam_li.injective).symm :=
      by ext x; exact (Equiv.apply_ofInjective_symm hfam_li.injective x).symm
    change LinearIndependent F (Subtype.val : Set.range fam → V)
    rw [hcomp]; exact hfam_li.comp _ (Equiv.injective _)
  let I := hs_fam.extend (Set.subset_univ _)
  let e : Module.Basis I F V := Module.Basis.extend hs_fam
  let : LinearOrder I := linearOrderOfSTO WellOrderingRel
  let idxEmb : (Fin d ⊕ (Fin s ⊕ Fin s)) ↪ I :=
    ⟨fun q ↦ ⟨fam q, hs_fam.subset_extend (Set.subset_univ _) (Set.mem_range_self q)⟩,
      fun _ _ h ↦ hfam_li.injective (congr_arg Subtype.val h)⟩
  have he_idx : ∀ q, e (idxEmb q) = fam q := fun q ↦
    Module.Basis.extend_apply_self hs_fam (idxEmb q)
  let S₁_fin : Finset I := Finset.univ.map
    ⟨idxEmb ∘ Sum.elim Sum.inl (Sum.inr ∘ Sum.inl),
      idxEmb.injective.comp (by
        rintro (a | a) (b | b) h
        · exact congrArg Sum.inl (Sum.inl.inj h)
        · cases h
        · cases h
        · exact congrArg Sum.inr (Sum.inl.inj (Sum.inr.inj h)))⟩
  let S₂_fin : Finset I := Finset.univ.map
    ⟨idxEmb ∘ Sum.elim Sum.inl (Sum.inr ∘ Sum.inr),
      idxEmb.injective.comp (by
        rintro (a | a) (b | b) h
        · exact congrArg Sum.inl (Sum.inl.inj h)
        · cases h
        · cases h
        · exact congrArg Sum.inr (Sum.inr.inj (Sum.inr.inj h)))⟩
  have hS₁_card : S₁_fin.card = k := by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    dsimp [s, d]; omega
  have hS₂_card : S₂_fin.card = k := by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    dsimp [s, d]; omega
  let S₁ : Set.powersetCard I k := ⟨S₁_fin, Set.powersetCard.mem_iff.mpr hS₁_card⟩
  let S₂ : Set.powersetCard I k := ⟨S₂_fin, Set.powersetCard.mem_iff.mpr hS₂_card⟩
  have hS₁_sdiff : (S₁_fin \ S₂_fin).card = s := by
    let emb : Fin s ↪ I :=
      ⟨idxEmb ∘ Sum.inr ∘ Sum.inl, idxEmb.injective.comp fun _ _ h ↦ by simpa using h⟩
    have heq : S₁_fin \ S₂_fin = Finset.univ.map emb := by
      ext x; simp only [S₁_fin, S₂_fin, Finset.mem_sdiff, Finset.mem_map, Finset.mem_univ,
        true_and, Function.Embedding.coeFn_mk, Function.comp_apply, emb]
      constructor
      · rintro ⟨⟨(a | a), ha⟩, hnot⟩
        · exfalso; apply hnot; exact ⟨Sum.inl a, by simpa using ha⟩
        · exact ⟨a, by simpa using ha⟩
      · rintro ⟨a, rfl⟩
        refine ⟨⟨Sum.inr a, rfl⟩, fun ⟨q, hq⟩ ↦ ?_⟩
        rcases q with b | b
        · have := idxEmb.injective hq; simp at this
        · have := idxEmb.injective hq; simp at this
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hS_ne : S₁ ≠ S₂ := fun h ↦ by
    have : (S₁_fin \ S₂_fin).card = 0 := by
      have h' : S₁_fin = S₂_fin := congrArg Subtype.val h
      rw [h', Finset.sdiff_self, Finset.card_empty]
    omega
  have hspan_S₁ : Submodule.span F (e '' (S₁.val : Set I)) = A₁ := by
    have himg : e '' (S₁.val : Set I) =
        Set.range (fun i : Fin d ↦ (bK i : V)) ∪ Set.range (fun i : Fin s ↦ (b₁ i : V)) := by
      ext x; simp only [Set.mem_image, SetLike.mem_coe, S₁, S₁_fin, Finset.coe_map,
        Function.Embedding.coeFn_mk, Set.mem_union, Set.mem_range]
      constructor
      · rintro ⟨_, ⟨q, -, rfl⟩, rfl⟩
        rcases q with i | i
        · exact Or.inl ⟨i, (he_idx (Sum.inl i)).symm⟩
        · exact Or.inr ⟨i, (he_idx (Sum.inr (Sum.inl i))).symm⟩
      · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
        · exact ⟨idxEmb (Sum.inl i), ⟨Sum.inl i, Finset.mem_univ _, rfl⟩, he_idx (Sum.inl i)⟩
        · exact ⟨idxEmb (Sum.inr (Sum.inl i)), ⟨Sum.inr i, Finset.mem_univ _, rfl⟩,
            he_idx (Sum.inr (Sum.inl i))⟩
    rw [himg, Submodule.span_union, ← hKC₁_sup]
    congr 1
    · have : Set.range (fun i : Fin d ↦ (bK i : V)) = K.subtype '' Set.range bK :=
        Set.range_comp K.subtype bK
      rw [this, ← Submodule.map_span, bK.span_eq, Submodule.map_top, Submodule.range_subtype]
    · have : Set.range (fun i : Fin s ↦ (b₁ i : V)) = C₁V.subtype '' Set.range b₁ :=
        Set.range_comp C₁V.subtype b₁
      rw [this, ← Submodule.map_span, b₁.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hspan_S₂ : Submodule.span F (e '' (S₂.val : Set I)) = A₂ := by
    have himg : e '' (S₂.val : Set I) =
        Set.range (fun i : Fin d ↦ (bK i : V)) ∪ Set.range (fun i : Fin s ↦ (b₂ i : V)) := by
      ext x; simp only [Set.mem_image, SetLike.mem_coe, S₂, S₂_fin, Finset.coe_map,
        Function.Embedding.coeFn_mk, Set.mem_union, Set.mem_range]
      constructor
      · rintro ⟨_, ⟨q, -, rfl⟩, rfl⟩
        rcases q with i | i
        · exact Or.inl ⟨i, (he_idx (Sum.inl i)).symm⟩
        · exact Or.inr ⟨i, (he_idx (Sum.inr (Sum.inr i))).symm⟩
      · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
        · exact ⟨idxEmb (Sum.inl i), ⟨Sum.inl i, Finset.mem_univ _, rfl⟩, he_idx (Sum.inl i)⟩
        · exact ⟨idxEmb (Sum.inr (Sum.inr i)), ⟨Sum.inr i, Finset.mem_univ _, rfl⟩,
            he_idx (Sum.inr (Sum.inr i))⟩
    rw [himg, Submodule.span_union, ← hKC₂_sup]
    congr 1
    · have : Set.range (fun i : Fin d ↦ (bK i : V)) = K.subtype '' Set.range bK :=
        Set.range_comp K.subtype bK
      rw [this, ← Submodule.map_span, bK.span_eq, Submodule.map_top, Submodule.range_subtype]
    · have : Set.range (fun i : Fin s ↦ (b₂ i : V)) = C₂V.subtype '' Set.range b₂ :=
        Set.range_comp C₂V.subtype b₂
      rw [this, ← Submodule.map_span, b₂.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hω₁_basis : ∃ α₁ : F, α₁ ≠ 0 ∧ ω₁ = α₁ • e.exteriorPower k S₁ := by
    let g₁ := Set.powersetCard.ofFinEmbEquiv.symm S₁
    have hli_g₁ : LinearIndependent F (e ∘ g₁) := e.linearIndependent.comp g₁ g₁.injective
    have hrg : Set.range (e ∘ g₁) = e '' (S₁.val : Set I) := by
      rw [Set.range_comp]; congr 1; ext t
      exact Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S₁ t
    have hspan_g₁ : Submodule.span F (Set.range (e ∘ g₁)) = A₁ := by rw [hrg, hspan_S₁]
    let bS₁ : Module.Basis (Fin k) F A₁ :=
      (Module.Basis.span hli_g₁).map (LinearEquiv.ofEq _ _ hspan_g₁)
    obtain ⟨α₁, hα₁, heq⟩ := exists_smul_ιMulti_of_basis_annihilatorSubspace h₁.ne_zero
      h₁.finrank_annihilatorSubspace bS₁
    refine ⟨α₁, hα₁, ?_⟩
    have hbS₁_val : (fun i ↦ (bS₁ i : V)) = e ∘ g₁ := by
      ext i; simp [bS₁, Module.Basis.span_apply]
    rw [hbS₁_val] at heq
    have hbasis_apply : exteriorPower.ιMulti F k (e ∘ g₁) = e.exteriorPower k S₁ := by
      rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
    rw [hbasis_apply] at heq
    exact heq.symm
  have hω₂_basis : ∃ α₂ : F, α₂ ≠ 0 ∧ ω₂ = α₂ • e.exteriorPower k S₂ := by
    let g₂ := Set.powersetCard.ofFinEmbEquiv.symm S₂
    have hli_g₂ : LinearIndependent F (e ∘ g₂) := e.linearIndependent.comp g₂ g₂.injective
    have hrg : Set.range (e ∘ g₂) = e '' (S₂.val : Set I) := by
      rw [Set.range_comp]; congr 1; ext t
      exact Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S₂ t
    have hspan_g₂ : Submodule.span F (Set.range (e ∘ g₂)) = A₂ := by rw [hrg, hspan_S₂]
    let bS₂ : Module.Basis (Fin k) F A₂ :=
      (Module.Basis.span hli_g₂).map (LinearEquiv.ofEq _ _ hspan_g₂)
    obtain ⟨α₂, hα₂, heq⟩ := exists_smul_ιMulti_of_basis_annihilatorSubspace h₂.ne_zero
      h₂.finrank_annihilatorSubspace bS₂
    refine ⟨α₂, hα₂, ?_⟩
    have hbS₂_val : (fun i ↦ (bS₂ i : V)) = e ∘ g₂ := by
      ext i; simp [bS₂, Module.Basis.span_apply]
    rw [hbS₂_val] at heq
    have hbasis_apply : exteriorPower.ιMulti F k (e ∘ g₂) = e.exteriorPower k S₂ := by
      rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
    rw [hbasis_apply] at heq
    exact heq.symm
  obtain ⟨α₁, hα₁, hω₁_eq⟩ := hω₁_basis
  obtain ⟨α₂, hα₂, hω₂_eq⟩ := hω₂_basis
  have hne0 : ω₁ + ω₂ ≠ 0 := by
    intro h0
    have hcoef := congrArg (fun x ↦ (e.exteriorPower k).repr x S₁) h0
    rw [hω₁_eq, hω₂_eq] at hcoef
    simp [hS_ne.symm, hα₁] at hcoef
  refine ⟨hne0, le_antisymm ?_ (inf_annihilatorSubspace_le_add ω₁ ω₂)⟩
  intro y hy
  rw [mem_annihilatorSubspace_iff, wedgeVec_add, LinearMap.add_apply] at hy
  have hy_repr : ∀ i : I, i ∉ S₁.val → e.repr y i = 0 := by
    intro i hi
    by_cases hi_supp : i ∈ (e.repr y).support
    · let T_fin := insert i S₁.val
      have hT_card : T_fin.card = k + 1 := by
        rw [Finset.card_insert_of_notMem hi, hS₁_card]
      let T : Set.powersetCard I (k + 1) := ⟨T_fin, Set.powersetCard.mem_iff.mpr hT_card⟩
      have h_all := congrArg (fun x ↦ (e.exteriorPower (k + 1)).repr x T) hy
      rw [map_add, Finsupp.add_apply, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h_all
      have hw₂_zero : (e.exteriorPower (k + 1)).repr (wedgeVec ω₂ y) T = 0 := by
        rw [hω₂_eq, wedgeVec_smul, LinearMap.smul_apply, map_smul, Finsupp.smul_apply,
          smul_eq_zero]
        right
        rw [← e.sum_repr y]
        simp only [map_sum, map_smul, Finset.sum_apply', Finsupp.smul_apply]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [smul_eq_zero]; right
        rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, wedgeVec_ιMulti]
        by_cases hj : j ∈ S₂.val
        · obtain ⟨p, hp⟩ :=
            (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S₂ j).mpr hj
          have heq0 : exteriorPower.ιMulti F (k + 1)
              (Fin.snoc (e ∘ Set.powersetCard.ofFinEmbEquiv.symm S₂) (e j)) = 0 :=
            AlternatingMap.map_eq_zero_of_eq _ _ (i := p.castSucc) (j := Fin.last k)
              (by simp [hp]) (Fin.castSucc_lt_last p |>.ne)
          rw [heq0, map_zero, Finsupp.zero_apply]
        · have hdiff : ¬ (T.val ⊆ insert j S₂.val) := fun hsub ↦ by
            have hT_eq : T.val = insert j S₂.val :=
              Finset.eq_of_subset_of_card_le hsub
                (by rw [hT_card, Finset.card_insert_of_notMem hj, hS₂_card])
            have hle := card_sdiff_le_one_of_insert_eq hT_eq
            change (S₁_fin \ S₂_fin).card ≤ 1 at hle
            omega
          obtain ⟨t, htT, ht_not⟩ := Finset.not_subset.mp hdiff
          have hfr : t ∉ Set.range (Fin.snoc (Set.powersetCard.ofFinEmbEquiv.symm S₂) j) := by
            rintro ⟨q, rfl⟩
            apply ht_not
            exact q.lastCases (by simp) (fun p ↦ Finset.mem_insert_of_mem
              ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S₂ _).mp ⟨p, by simp⟩))
          have hsnoc : Fin.snoc (e ∘ Set.powersetCard.ofFinEmbEquiv.symm S₂) (e j) =
              e ∘ Fin.snoc (Set.powersetCard.ofFinEmbEquiv.symm S₂) j := by
            ext q; exact q.lastCases (by simp) (fun _ ↦ by simp)
          rw [hsnoc]
          exact basis_repr_exteriorPower_ιMulti_eq_zero_of_notMem e htT hfr
      have hw₁_single : (e.exteriorPower (k + 1)).repr (wedgeVec ω₁ y) T =
          α₁ * e.repr y i * (e.exteriorPower (k + 1)).repr
            (exteriorPower.ιMulti F (k + 1)
              (Fin.snoc (e ∘ Set.powersetCard.ofFinEmbEquiv.symm S₁) (e i))) T := by
        rw [hω₁_eq, wedgeVec_smul, LinearMap.smul_apply, map_smul, Finsupp.smul_apply]
        conv_lhs =>
          arg 2; arg 1; arg 2; arg 2; rw [← e.sum_repr y]
        simp only [map_sum, map_smul, Finset.sum_apply', Finsupp.smul_apply]
        rw [Finset.sum_eq_single i]
        · rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, wedgeVec_ιMulti,
            smul_eq_mul, smul_eq_mul, mul_assoc]
        · intro j _ hji
          rw [smul_eq_zero]; right
          rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, wedgeVec_ιMulti]
          by_cases hj : j ∈ S₁.val
          · obtain ⟨p, hp⟩ :=
              (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S₁ j).mpr hj
            have heq0 : exteriorPower.ιMulti F (k + 1)
                (Fin.snoc (e ∘ Set.powersetCard.ofFinEmbEquiv.symm S₁) (e j)) = 0 :=
              AlternatingMap.map_eq_zero_of_eq _ _ (i := p.castSucc) (j := Fin.last k)
                (by simp [hp]) (Fin.castSucc_lt_last p |>.ne)
            rw [heq0, map_zero, Finsupp.zero_apply]
          · have hnot : i ∉ insert j S₁.val := fun hmem ↦ by
              rcases Finset.mem_insert.mp hmem with rfl | hmem
              · exact hji rfl
              · exact hi hmem
            have hfr : i ∉ Set.range (Fin.snoc (Set.powersetCard.ofFinEmbEquiv.symm S₁) j) := by
              rintro ⟨q, rfl⟩; apply hnot
              exact q.lastCases (by simp) (fun p ↦ Finset.mem_insert_of_mem
                ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S₁ _).mp ⟨p, by simp⟩))
            have hsnoc : Fin.snoc (e ∘ Set.powersetCard.ofFinEmbEquiv.symm S₁) (e j) =
                e ∘ Fin.snoc (Set.powersetCard.ofFinEmbEquiv.symm S₁) j := by
              ext q; exact q.lastCases (by simp) (fun _ ↦ by simp)
            rw [hsnoc]
            exact basis_repr_exteriorPower_ιMulti_eq_zero_of_notMem e
              (Finset.mem_insert_self i S₁.val) hfr
        · intro hni; exact (hni (Finset.mem_univ i)).elim
      rw [hw₁_single, hw₂_zero, add_zero, mul_eq_zero, mul_eq_zero] at h_all
      rcases h_all with (h | h) | h
      · exact (hα₁ h).elim
      · exact h
      · exact (basis_repr_exteriorPower_ιMulti_snoc_ne_zero e hi T
          (by ext; simp [T, T_fin]) h).elim
    · exact Finsupp.notMem_support_iff.mp hi_supp
  have hy_A₁ : y ∈ A₁ := by
    rw [← hspan_S₁, ← e.sum_repr y]
    exact Submodule.sum_mem _ fun j _ ↦ by
      by_cases hjS : j ∈ S₁.val
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hjS, rfl⟩)
      · rw [hy_repr j hjS, zero_smul]; exact Submodule.zero_mem _
  have hy_A₂ : y ∈ A₂ := by
    rw [mem_annihilatorSubspace_iff]
    have h1 : wedgeVec ω₁ y = 0 := (mem_annihilatorSubspace_iff ω₁ y).mp hy_A₁
    rwa [h1, zero_add] at hy
  exact ⟨hy_A₁, hy_A₂⟩

/-- **Ghorpade–Patil–Pillai Lemma 3 (non-decomposability criterion)**: if
$\omega_1, \omega_2 \in \bigwedge^k V$ are completely decomposable with
$\dim_F(V_{\omega_1} \cap V_{\omega_2}) + 2 \le k$, then $\omega_1 + \omega_2$ is not
completely decomposable. -/
theorem not_isDecomposable_add_of_finrank_inf_le {k : ℕ}
    {ω₁ ω₂ : ⋀[F]^k V} (h₁ : IsDecomposable ω₁) (h₂ : IsDecomposable ω₂)
    (hdim : Module.finrank F ↥(annihilatorSubspace ω₁ ⊓ annihilatorSubspace ω₂) + 2 ≤ k) :
    ¬ IsDecomposable (ω₁ + ω₂) := by
  intro hdec
  have hfin := hdec.finrank_annihilatorSubspace
  have ⟨_, heq⟩ := annihilatorSubspace_add_eq_inf_of_isDecomposable h₁ h₂ hdim
  rw [heq] at hfin
  omega

end DecomposableSums

end Papers.arxiv_2609_04916
