module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Thu Hang, Nguyen Thi Thanh Tam,
   Thanh Vu, "Ordered alternating paths and the depth of symbolic powers of cover ideals of
   graphs", arXiv:2607.04231v1, https://arxiv.org/abs/2607.04231v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.GradedResolution.DisjointSum
public import PaperLib.RingTheory.GradedResolution.MinimalResolution
public import PaperLib.RingTheory.GradedResolution.PolynomialBetti
public import Papers.arxiv_2607_04231.ForestRegularity
public import Papers.arxiv_2607_04231.KoszulCubeDuality

/-!
# Admissible Subgraph Regularity Supremum and Depth Formula

This module proves the admissible-subgraph regularity formula and symbolic-power cover-ideal depth
identity in Lean with standard Lean axioms:

1. **Multidegree Koszul duplicate-vertex reduction**: for the polarized cover graph
   `K = polarizedCoverGraph G t`, whenever a squarefree multidegree `W ⊆ V × Fin t` contains
   two copies `(v, i₁)` and `(v, i₂)` (`i₁ < i₂`) of the same vertex `v`, the multidegree Koszul
   strand homology vanishes at `q = 0` and injects at `q + 1` into the strand on `W.erase (v, i₁)`
   at `q`, preserving `(W.card : ℤ) - (p : ℤ)`.
2. **Regularity supremum (`polyReg_ofIdealObj_edgeIdeal_polarizedCoverGraph_eq_sSup`)**:
   `polyReg I(polarizedCoverGraph G t) = sSup { polyReg I(H) | IsAdmissibleSubgraph G t H }`.
3. **Admissible-subgraph depth formula
   (`depth_quotientIdealObj_coverIdeal_minimalSymbolicPow_eq`)**:
   when `G.edgeSet.Nonempty` and `t ≥ 1`,
   `depth (S / J(G)^{(t)}) = |V| - max { polyReg I(H) | IsAdmissibleSubgraph G t H }`.

## Source correspondence

- `polyReg_ofIdealObj_edgeIdeal_polarizedCoverGraph_eq_sSup`,
  `polyPd_quotientIdealObj_coverIdeal_minimalSymbolicPow_eq_sSup`,
  `sSup_polyReg_isAdmissibleSubgraph_le_card`,
  `coe_sSup_polyReg_isAdmissibleSubgraph_eq`,
  `depth_quotientIdealObj_coverIdeal_minimalSymbolicPow_eq`,
  `depth_quotientIdealObj_coverIdeal_minimalSymbolicPow` — Theorem 2.7 (Dung–Hang–Vu
  `[DHV, Lemma 2.11]`, `Depth_Powers_Cover_Tree.tex:266–278`, `arXiv:2607.04231v1`).

## Formalization Notes

The standing assumption of `Depth_Powers_Cover_Tree.tex` (Section 2.2, line 192) that `G` has no
isolated vertices is replaced by the strictly weaker sharp condition `G.edgeSet.Nonempty`, and the
standing `1 ≤ t` assumption from Section 1 is made explicit in Theorem 2.7
(`depth_quotientIdealObj_coverIdeal_minimalSymbolicPow_eq`).
-/

public section

open scoped BigOperators DirectSum

namespace Papers.arxiv_2607_04231

open CategoryTheory TauCeti

/-! ### 1. Induced-subgraph and graph-isomorphism regularity helpers -/

section GraphRegularityHelpers

universe u

attribute [local instance] mvPolynomialGradedAlgebra

private lemma edgeIdeal_ne_bot_of_nonempty {V k : Type u} [Field k]
    {H : SimpleGraph V} (hE : H.edgeSet.Nonempty) :
    H.edgeIdeal k ≠ ⊥ := by
  obtain ⟨e, he⟩ := hE
  induction e using Sym2.ind with
  | _ a b =>
      intro hbot
      have hmem : (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial V k) ∈ H.edgeIdeal k := by
        rw [SimpleGraph.edgeIdeal_def]
        exact Ideal.subset_span ⟨a, b, he, rfl⟩
      rw [hbot, Submodule.mem_bot] at hmem
      have hev := congrArg (MvPolynomial.eval (fun _ : V ↦ (1 : k))) hmem
      simp at hev

private lemma edgeIdeal_ne_top_of_graph {V k : Type u} [Field k] (H : SimpleGraph V) :
    H.edgeIdeal k ≠ ⊤ := by
  intro htop
  have h1 : (1 : MvPolynomial V k) ∈ H.edgeIdeal k := htop ▸ Submodule.mem_top
  rw [SimpleGraph.mem_edgeIdeal_iff] at h1
  apply h1 0 (by simp)
  intro a ha
  simp at ha

private lemma subsingleton_ofIdealObj_edgeIdeal_of_no_adj {V k : Type u} [Field k]
    {H : SimpleGraph V} (hno : ∀ u w : V, ¬ H.Adj u w) :
    Subsingleton (ofIdealObj V k (H.edgeIdeal k) (isHomogeneous_edgeIdeal k H)) := by
  have hbot : H.edgeIdeal k = ⊥ := by
    rw [SimpleGraph.edgeIdeal_def, Submodule.eq_bot_iff]
    intro f hf
    refine Submodule.span_induction ?_ rfl (fun _ _ _ _ ha hb ↦ by simp [ha, hb])
      (fun _ _ _ ha ↦ by simp [ha]) hf
    rintro _ ⟨u, w, huw, rfl⟩
    exact absurd huw (hno u w)
  rw [subsingleton_iff]
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  rw [hbot, Submodule.mem_bot] at hx hy
  exact Subtype.ext (hx.trans hy.symm)

private lemma map_rename_edgeIdeal_of_iso {V₁ V₂ k : Type u} [Field k]
    {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂} (e : H₁ ≃g H₂) :
    Ideal.map (MvPolynomial.rename e.toEquiv).toRingHom (H₁.edgeIdeal k) = H₂.edgeIdeal k := by
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap, SimpleGraph.edgeIdeal_def, Ideal.span_le]
    rintro _ ⟨a, b, hab, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, map_mul]
    change MvPolynomial.rename e.toEquiv (MvPolynomial.X a) *
      MvPolynomial.rename e.toEquiv (MvPolynomial.X b) ∈ H₂.edgeIdeal k
    rw [MvPolynomial.rename_X, MvPolynomial.rename_X, SimpleGraph.edgeIdeal_def]
    exact Ideal.subset_span ⟨e a, e b, e.map_rel_iff.mpr hab, rfl⟩
  · rw [SimpleGraph.edgeIdeal_def, Ideal.span_le]
    rintro _ ⟨a, b, hab, rfl⟩
    have hmem : (MvPolynomial.X (e.symm a) * MvPolynomial.X (e.symm b) : MvPolynomial V₁ k) ∈
        H₁.edgeIdeal k := by
      rw [SimpleGraph.edgeIdeal_def]
      exact Ideal.subset_span ⟨e.symm a, e.symm b, e.symm.map_rel_iff.mpr hab, rfl⟩
    have hmap_mem := Ideal.mem_map_of_mem (MvPolynomial.rename e.toEquiv).toRingHom hmem
    simpa using hmap_mem

lemma polyReg_ofIdealObj_edgeIdeal_congr_iso {V₁ V₂ k : Type u} [Field k] [Finite V₁] [Finite V₂]
    {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂} (e : H₁ ≃g H₂) :
    polyReg (ofIdealObj V₁ k (H₁.edgeIdeal k) (isHomogeneous_edgeIdeal k H₁)) =
      polyReg (ofIdealObj V₂ k (H₂.edgeIdeal k) (isHomogeneous_edgeIdeal k H₂)) := by
  have hcongr : polyReg (ofIdealObj V₂ k (H₂.edgeIdeal k) (isHomogeneous_edgeIdeal k H₂)) =
      polyReg (ofIdealObj V₂ k
        (Ideal.map (MvPolynomial.rename e.toEquiv).toRingHom (H₁.edgeIdeal k))
        (TauCeti.isHomogeneous_map_rename e.toEquiv (isHomogeneous_edgeIdeal k H₁))) := by
    congr 2; exact (map_rename_edgeIdeal_of_iso e).symm
  rw [hcongr, ← TauCeti.polyReg_ofIdealObj_renameEquiv (k := k) e.toEquiv
    (H₁.edgeIdeal k) (isHomogeneous_edgeIdeal k H₁)]

lemma polyReg_ofIdealObj_edgeIdeal_eq_induce {V k : Type u} [Field k] [Finite V]
    (H : SimpleGraph V) (U : Finset V) (hU : ∀ u w : V, H.Adj u w → u ∈ U ∧ w ∈ U) :
    polyReg (ofIdealObj V k (H.edgeIdeal k) (isHomogeneous_edgeIdeal k H)) =
      polyReg (ofIdealObj {u : V // u ∈ U} k
        ((H.comap (Subtype.val : {u : V // u ∈ U} → V)).edgeIdeal k)
        (isHomogeneous_edgeIdeal k (H.comap _))) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  refine le_antisymm ?_ (polyReg_ofIdealObj_edgeIdeal_induce_le H U)
  suffices h : ∀ (n : ℕ) (V' : Type u) [Fintype V'] [DecidableEq V']
      (H' : SimpleGraph V') (U' : Finset V'),
      (Finset.univ \ U').card = n →
      (∀ u w : V', H'.Adj u w → u ∈ U' ∧ w ∈ U') →
      polyReg (ofIdealObj V' k (H'.edgeIdeal k) (isHomogeneous_edgeIdeal k H')) ≤
        polyReg (ofIdealObj {u : V' // u ∈ U'} k
          ((H'.comap (Subtype.val : {u : V' // u ∈ U'} → V')).edgeIdeal k)
          (isHomogeneous_edgeIdeal k (H'.comap _))) from
    h (Finset.univ \ U).card V H U rfl hU
  intro n
  induction n with
  | zero =>
      intro V' _ _ H' U' hcard _
      have hU'_univ : ∀ x : V', x ∈ U' := fun x ↦ by
        by_contra hx
        have hmem : x ∈ Finset.univ \ U' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
        have hpos : 0 < (Finset.univ \ U').card := Finset.card_pos.mpr ⟨x, hmem⟩
        omega
      let eIso : (H'.comap (Subtype.val : {u : V' // u ∈ U'} → V')) ≃g H' :=
        { toEquiv := Equiv.subtypeUnivEquiv hU'_univ
          map_rel_iff' := Iff.rfl }
      exact le_of_eq (polyReg_ofIdealObj_edgeIdeal_congr_iso eIso).symm
  | succ m ih =>
      intro V' _ _ H' U' hcard hU'
      have hne : (Finset.univ \ U').Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, hv⟩ := hne
      have hv_notU : v ∉ U' := (Finset.mem_sdiff.mp hv).2
      let V₁ := {u : V' // u ≠ v}
      let H₁ := H'.comap (Subtype.val : V₁ → V')
      let U₁ : Finset V₁ := U'.subtype (· ≠ v)
      have hcard₁ : (Finset.univ \ U₁).card = m := by
        have hbij : (Finset.univ \ U₁).card = ((Finset.univ \ U').erase v).card := by
          refine Finset.card_bij (fun u _ ↦ u.1) ?_ ?_ ?_
          · intro u hu
            have hu_not : u ∉ U₁ := (Finset.mem_sdiff.mp hu).2
            exact Finset.mem_erase.mpr ⟨u.2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u.1,
              fun hU ↦ hu_not (Finset.mem_subtype.mpr hU)⟩⟩
          · intro u₁ _ u₂ _ h12; exact Subtype.ext h12
          · intro w hw
            have h1 := Finset.mem_erase.mp hw
            have h2 := Finset.mem_sdiff.mp h1.2
            exact ⟨⟨w, h1.1⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
              fun hU ↦ h2.2 (Finset.mem_subtype.mp hU)⟩, rfl⟩
        rw [hbij, Finset.card_erase_of_mem hv, hcard]; omega
      have hU₁ : ∀ a b : V₁, H₁.Adj a b → a ∈ U₁ ∧ b ∈ U₁ := fun a b hab ↦ by
        obtain ⟨ha, hb⟩ := hU' a.1 b.1 hab
        exact ⟨Finset.mem_subtype.mpr ha, Finset.mem_subtype.mpr hb⟩
      have hmap_k : Ideal.map (MvPolynomial.rename (Subtype.val : V₁ → V')).toRingHom
          (H₁.edgeIdeal k) = H'.edgeIdeal k := by
        refine le_antisymm ?_ ?_
        · rw [Ideal.map_le_iff_le_comap, SimpleGraph.edgeIdeal_def, Ideal.span_le]
          rintro _ ⟨a, b, hab, rfl⟩
          rw [SetLike.mem_coe, Ideal.mem_comap, map_mul]
          change MvPolynomial.rename Subtype.val (MvPolynomial.X a) *
            MvPolynomial.rename Subtype.val (MvPolynomial.X b) ∈ H'.edgeIdeal k
          rw [MvPolynomial.rename_X, MvPolynomial.rename_X, SimpleGraph.edgeIdeal_def]
          exact Ideal.subset_span ⟨a.1, b.1, hab, rfl⟩
        · rw [SimpleGraph.edgeIdeal_def, Ideal.span_le]
          rintro _ ⟨a, b, hab, rfl⟩
          obtain ⟨ha, hb⟩ := hU' a b hab
          have hav : a ≠ v := fun h ↦ hv_notU (h ▸ ha)
          have hbv : b ≠ v := fun h ↦ hv_notU (h ▸ hb)
          have hmem : (MvPolynomial.X (⟨a, hav⟩ : V₁) * MvPolynomial.X (⟨b, hbv⟩ : V₁) :
              MvPolynomial V₁ k) ∈ H₁.edgeIdeal k := by
            rw [SimpleGraph.edgeIdeal_def]
            exact Ideal.subset_span ⟨⟨a, hav⟩, ⟨b, hbv⟩, hab, rfl⟩
          have hmap_mem := Ideal.mem_map_of_mem (MvPolynomial.rename Subtype.val).toRingHom hmem
          simpa using hmap_mem
      let eOpt : Option V₁ ≃ V' := Equiv.optionSubtypeNe v
      have hmap_opt : Ideal.map (MvPolynomial.rename eOpt).toRingHom
          (Ideal.map (MvPolynomial.rename Option.some).toRingHom (H₁.edgeIdeal k)) =
          H'.edgeIdeal k := by
        rw [Ideal.map_map]
        have hcomp : ((MvPolynomial.rename eOpt).toRingHom.comp
            (MvPolynomial.rename (Option.some : V₁ → Option V₁)).toRingHom :
              MvPolynomial V₁ k →+* MvPolynomial V' k) =
            (MvPolynomial.rename (Subtype.val : V₁ → V')).toRingHom :=
          MvPolynomial.ringHom_ext (fun c ↦ by simp) (fun _ ↦ by simp; rfl)
        rw [hcomp, hmap_k]
      have hreg_opt := TauCeti.polyReg_ofIdealObj_renameEquiv (k := k) eOpt
        (Ideal.map (MvPolynomial.rename Option.some).toRingHom (H₁.edgeIdeal k))
        (TauCeti.isHomogeneous_map_rename Option.some (isHomogeneous_edgeIdeal k H₁))
      have hcongr1 : polyReg (ofIdealObj V' k (H'.edgeIdeal k) (isHomogeneous_edgeIdeal k H')) =
          polyReg (ofIdealObj V₁ k (H₁.edgeIdeal k) (isHomogeneous_edgeIdeal k H₁)) := by
        have h1 : polyReg (ofIdealObj V' k (H'.edgeIdeal k) (isHomogeneous_edgeIdeal k H')) =
            polyReg (ofIdealObj V' k
              (Ideal.map (MvPolynomial.rename eOpt).toRingHom
                (Ideal.map (MvPolynomial.rename Option.some).toRingHom (H₁.edgeIdeal k)))
              (TauCeti.isHomogeneous_map_rename eOpt
                (TauCeti.isHomogeneous_map_rename Option.some
                  (isHomogeneous_edgeIdeal k H₁)))) := by
          congr 2; exact hmap_opt.symm
        rw [h1, hreg_opt,
          TauCeti.polyReg_ofIdealObj_rename_some (H₁.edgeIdeal k) (isHomogeneous_edgeIdeal k H₁)]
      let eIsoU : (H₁.comap (Subtype.val : {u : V₁ // u ∈ U₁} → V₁)) ≃g
          (H'.comap (Subtype.val : {u : V' // u ∈ U'} → V')) :=
        { toEquiv :=
            { toFun := fun u ↦ ⟨u.1.1, Finset.mem_subtype.mp u.2⟩
              invFun := fun u ↦ ⟨⟨u.1, fun huv ↦ hv_notU (huv ▸ u.2)⟩, Finset.mem_subtype.mpr u.2⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          map_rel_iff' := Iff.rfl }
      rw [hcongr1, ← polyReg_ofIdealObj_edgeIdeal_congr_iso eIsoU]
      exact ih V₁ H₁ U₁ hcard₁ hU₁

end GraphRegularityHelpers

/-! ### 2. Multidegree Koszul duplicate-vertex reduction for polarized cover graphs -/

section PolarizedCoverKoszulReduction

universe u

attribute [local instance] mvPolynomialGradedAlgebra

private noncomputable def koszulElemSign {α k : Type*} [Field k] [LinearOrder α]
    (u : α) (s : Finset α) : k :=
  (-1 : k) ^ (s.filter (fun z ↦ z < u)).card

private lemma koszulElemSign_mul_self {α k : Type*} [Field k] [LinearOrder α]
    (u : α) (s : Finset α) :
    koszulElemSign (k := k) u s * koszulElemSign (k := k) u s = 1 := by
  simp only [koszulElemSign, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

private lemma koszulElemSign_insert_self {α k : Type*} [Field k] [DecidableEq α] [LinearOrder α]
    (u : α) (s : Finset α) :
    koszulElemSign (k := k) u (insert u s) = koszulElemSign (k := k) u s := by
  simp only [koszulElemSign]
  congr 2
  ext z
  simp only [Finset.mem_filter, Finset.mem_insert]
  exact ⟨fun ⟨h, hlt⟩ ↦ ⟨h.resolve_left (ne_of_lt hlt), hlt⟩, fun ⟨h, hlt⟩ ↦ ⟨Or.inr h, hlt⟩⟩

private lemma koszulSign_eq_koszulElemSign {V k : Type u} [Field k] [LinearOrder V]
    (q : ℕ) (s : Set.powersetCard V (q + 1)) (t : Set.powersetCard V q)
    {u : V} (hu : u ∈ s.val) (htu : ∀ z, z ∈ t.val ↔ z ≠ u ∧ z ∈ s.val) :
    koszulSign (k := k) q s t = koszulElemSign (k := k) u s.val := by
  have hteq : t.val = s.val.erase u := by
    ext z; rw [Finset.mem_erase]; exact htu z
  rw [koszulSign_of_eq_erase q hu hteq,
    ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt]
  simp [koszulElemSign]

private lemma koszulSign_eq_zero_of_not_erase {V k : Type u} [Field k] [LinearOrder V]
    (q : ℕ) (s : Set.powersetCard V (q + 1)) (t : Set.powersetCard V q)
    (h : ∀ u ∈ s.val, ¬ (u ∉ t.val ∧ ∀ z, z ∈ t.val ↔ z ≠ u ∧ z ∈ s.val)) :
    koszulSign (k := k) q s t = 0 := by
  rw [koszulSign_def]
  refine Finset.sum_eq_zero fun u hu ↦ ite_eq_right fun heq ↦ h u hu ⟨?_, fun z ↦ ?_⟩
  · rw [heq]; exact Finset.notMem_erase u s.val
  · rw [heq, Finset.mem_erase]

private lemma koszulElemSign_insert_anticomm {α k : Type*} [Field k] [DecidableEq α] [LinearOrder α]
    (s : Finset α) {y u : α} (hy : y ∉ s) (hu : u ∈ s) :
    koszulElemSign (k := k) y (s.erase u) * koszulElemSign (k := k) u (insert y s) =
      - (koszulElemSign (k := k) u s * koszulElemSign (k := k) y s) := by
  have hs_eq : s.filter (fun z ↦ z < y) =
      (insert u (s.erase u)).filter (fun z ↦ z < y) := by rw [Finset.insert_erase hu]
  rcases lt_trichotomy u y with hlt | rfl | hgt
  · have hny : ¬ y < u := not_lt.mpr hlt.le
    have hsum : (s.filter (fun z ↦ z < u)).card + (s.filter (fun z ↦ z < y)).card =
        ((s.erase u).filter (fun z ↦ z < y)).card +
          ((insert y s).filter (fun z ↦ z < u)).card + 1 := by
      rw [hs_eq, Finset.filter_insert, Finset.filter_insert, ite_eq_left hlt, ite_eq_right hny,
        Finset.card_insert_of_notMem (by simp)]
      omega
    simp only [koszulElemSign, ← pow_add, hsum, pow_succ]
    ring
  · exact absurd hu hy
  · have hnu : ¬ u < y := not_lt.mpr hgt.le
    have hsum : ((s.erase u).filter (fun z ↦ z < y)).card +
        ((insert y s).filter (fun z ↦ z < u)).card =
        (s.filter (fun z ↦ z < u)).card + (s.filter (fun z ↦ z < y)).card + 1 := by
      rw [hs_eq, Finset.filter_insert, Finset.filter_insert, ite_eq_right hnu, ite_eq_left hgt,
        Finset.card_insert_of_notMem (by simp [hy])]
      omega
    simp only [koszulElemSign, ← pow_add, hsum, pow_succ]
    ring

private lemma koszulElemSign_anticomm {α k : Type*} [Field k] [DecidableEq α] [LinearOrder α]
    (t₀ : Finset α) {x w : α} (hx : x ∉ t₀) (hw : w ∉ t₀) (hxw : x ≠ w) :
    koszulElemSign (k := k) x t₀ * koszulElemSign (k := k) w (insert w t₀) +
      koszulElemSign (k := k) w (insert w (insert x t₀)) *
        koszulElemSign (k := k) x (insert w t₀) = 0 := by
  have hw_flt : (insert w (insert x t₀)).filter (fun z ↦ z < w) =
      if x < w then insert x ((insert w t₀).filter (fun z ↦ z < w))
      else (insert w t₀).filter (fun z ↦ z < w) := by
    rw [Finset.insert_comm w x t₀, Finset.filter_insert]
  have hx_flt : (insert w t₀).filter (fun z ↦ z < x) =
      if w < x then insert w (t₀.filter (fun z ↦ z < x)) else t₀.filter (fun z ↦ z < x) :=
    Finset.filter_insert _ _ _
  have hsum : (t₀.filter (fun z ↦ z < x)).card + ((insert w t₀).filter (fun z ↦ z < w)).card + 1 =
      ((insert w (insert x t₀)).filter (fun z ↦ z < w)).card +
        ((insert w t₀).filter (fun z ↦ z < x)).card := by
    rw [hw_flt, hx_flt]
    rcases lt_trichotomy w x with hlt | rfl | hgt
    · have hnx : ¬ x < w := not_lt.mpr hlt.le
      rw [ite_eq_right hnx, ite_eq_left hlt,
        Finset.card_insert_of_notMem (fun h ↦ hw (Finset.mem_filter.mp h).1)]
      omega
    · exact absurd rfl hxw
    · have hnw : ¬ w < x := not_lt.mpr hgt.le
      rw [ite_eq_left hgt, ite_eq_right hnw,
        Finset.card_insert_of_notMem (fun h ↦ by
          rcases Finset.mem_insert.mp (Finset.mem_filter.mp h).1 with rfl | hxt
          · exact hxw rfl
          · exact hx hxt)]
      omega
  simp only [koszulElemSign, ← pow_add, ← hsum, pow_succ]
  ring

private lemma subsingleton_multidegKoszulStrand_homology_zero_of_duplicate
    {V k : Type u} [Field k] [Fintype V] (t : ℕ) [LinearOrder (V × Fin t)]
    (G : SimpleGraph V) (W : Finset (V × Fin t))
    {v : V} {i₂ : Fin t} (hxW : (v, i₂) ∈ W) :
    Subsingleton ((multidegKoszulStrand (indicatorFinsupp W)
      ((polarizedCoverGraph G t).edgeIdeal k)).homology 0) := by
  classical
  let K := polarizedCoverGraph G t
  let b := indicatorFinsupp W
  let I := K.edgeIdeal k
  let x : V × Fin t := (v, i₂)
  refine @Equiv.subsingleton _ _
    (chainHomologyZeroEquiv (multidegKoszulStrand b I)).toEquiv ?_
  rw [Submodule.Quotient.subsingleton_iff, eq_top_iff]
  intro c _
  rw [LinearMap.mem_range]
  by_cases hempty : IsEmpty (ValidKoszulSubset b I 0)
  · refine ⟨0, ?_⟩
    rw [map_zero]
    funext t₀
    exact hempty.elim t₀
  · rw [not_isEmpty_iff] at hempty
    obtain ⟨s₀⟩ := hempty
    have hs₀_eq : s₀.1.val = ∅ := Finset.card_eq_zero.mp (Set.powersetCard.card_eq s₀.1)
    have hW_indep : K.IsIndepSet (W : Set (V × Fin t)) := by
      have hm := s₀.2.2
      rw [hs₀_eq, indicatorFinsupp_empty, tsub_zero, mem_monomialUpperSet_edgeIdeal_iff,
        support_indicatorFinsupp] at hm
      exact not_not.mp hm
    have hx_valid : b - indicatorFinsupp ({x} : Finset (V × Fin t)) ∉
        MvPolynomial.monomialUpperSet I := by
      rw [indicatorFinsupp_tsub_eq (Finset.singleton_subset_iff.mpr hxW),
        mem_monomialUpperSet_edgeIdeal_iff, support_indicatorFinsupp, not_not]
      exact hW_indep.mono (Finset.coe_subset.mpr Finset.sdiff_subset)
    let sx : ValidKoszulSubset b I 1 :=
      ⟨Set.powersetCard.ofCard (Finset.card_singleton x),
        by
          simp only [Set.powersetCard.ofCard, b, support_indicatorFinsupp]
          exact Finset.coe_subset.mpr (Finset.singleton_subset_iff.mpr hxW),
        hx_valid⟩
    let c' : ValidKoszulSubset b I 0 → k := c
    refine ⟨Pi.single sx (c' s₀), ?_⟩
    funext t₀
    have ht₀_eq : t₀ = s₀ := Subtype.ext (Subtype.ext
      ((Finset.card_eq_zero.mp (Set.powersetCard.card_eq t₀.1)).trans hs₀_eq.symm))
    rw [ht₀_eq, multidegKoszulStrand_d]
    change (multidegKoszulD b I 0) (Pi.single sx (c' s₀)) s₀ = c' s₀
    rw [multidegKoszulD_apply]
    rw [Finset.sum_eq_single sx
      (fun s _ hs ↦ by simp [Pi.single_eq_of_ne hs])
      (fun h ↦ absurd (Finset.mem_univ sx) h)]
    simp only [Pi.single_eq_same]
    have hsign : koszulSign (k := k) 0 sx.1 s₀.1 = 1 := by
      rw [koszulSign_eq_koszulElemSign (u := x) 0 sx.1 s₀.1 (by simp [sx, Set.powersetCard.ofCard])
        (fun z ↦ by simp [hs₀_eq, sx, Set.powersetCard.ofCard])]
      simp [koszulElemSign, sx, Set.powersetCard.ofCard, Finset.filter_singleton]
    rw [hsign, one_mul]

private lemma nontrivial_multidegKoszulStrand_homology_succ_erase_of_duplicate
    {V k : Type u} [Field k] [Fintype V] (t : ℕ) [LinearOrder (V × Fin t)]
    (G : SimpleGraph V) (W : Finset (V × Fin t))
    {v : V} {i₁ i₂ : Fin t} (hyW : (v, i₁) ∈ W) (hxW : (v, i₂) ∈ W) (hlt : i₁ < i₂)
    (q : ℕ)
    (hnt : Nontrivial ((multidegKoszulStrand (indicatorFinsupp W)
      ((polarizedCoverGraph G t).edgeIdeal k)).homology (q + 1))) :
    Nontrivial ((multidegKoszulStrand (indicatorFinsupp (W.erase (v, i₁)))
      ((polarizedCoverGraph G t).edgeIdeal k)).homology q) := by
  classical
  let K := polarizedCoverGraph G t
  let y : V × Fin t := (v, i₁)
  let x : V × Fin t := (v, i₂)
  have hxy : y ≠ x := fun h ↦ absurd (congrArg Prod.snd h) (ne_of_lt hlt)
  let W₀ := W.erase y
  let b := indicatorFinsupp W
  let b₀ := indicatorFinsupp W₀
  let I := K.edgeIdeal k
  have hvalid_x : ∀ {s : Finset (V × Fin t)}, s ⊆ W →
      b - indicatorFinsupp s ∉ MvPolynomial.monomialUpperSet I →
      b - indicatorFinsupp (insert x s) ∉ MvPolynomial.monomialUpperSet I := by
    intro s hsW hs_val
    rw [indicatorFinsupp_tsub_eq hsW, mem_monomialUpperSet_edgeIdeal_iff,
      support_indicatorFinsupp, not_not] at hs_val
    rw [indicatorFinsupp_tsub_eq (Finset.insert_subset hxW hsW),
      mem_monomialUpperSet_edgeIdeal_iff, support_indicatorFinsupp, not_not]
    exact hs_val.mono (Finset.coe_subset.mpr fun z hz ↦ Finset.mem_sdiff.mpr
      ⟨(Finset.mem_sdiff.mp hz).1,
        fun hzs ↦ (Finset.mem_sdiff.mp hz).2 (Finset.mem_insert_of_mem hzs)⟩)
  have hvalid_down : ∀ {s : Finset (V × Fin t)}, s ⊆ W → y ∉ s →
      b - indicatorFinsupp s ∉ MvPolynomial.monomialUpperSet I →
      b - indicatorFinsupp (s.erase x) ∉ MvPolynomial.monomialUpperSet I := by
    intro s hsW hys hs_val
    rw [indicatorFinsupp_tsub_eq hsW, mem_monomialUpperSet_edgeIdeal_iff,
      support_indicatorFinsupp, not_not] at hs_val
    rw [indicatorFinsupp_tsub_eq ((Finset.erase_subset x s).trans hsW),
      mem_monomialUpperSet_edgeIdeal_iff, support_indicatorFinsupp, not_not]
    intro a ha b' hb' hab hadj
    obtain ⟨haW, has_er⟩ := Finset.mem_sdiff.mp (Finset.mem_coe.mp ha)
    obtain ⟨hbW, hbs_er⟩ := Finset.mem_sdiff.mp (Finset.mem_coe.mp hb')
    have hy_in : y ∈ (W \ s : Finset (V × Fin t)) := Finset.mem_sdiff.mpr ⟨hyW, hys⟩
    by_cases hax : a = x
    · subst hax
      have hbx : b' ≠ x := hab.symm
      have hb_in : b' ∈ (W \ s : Finset (V × Fin t)) :=
        Finset.mem_sdiff.mpr ⟨hbW, fun hbs ↦ hbs_er (Finset.mem_erase.mpr ⟨hbx, hbs⟩)⟩
      have hby : y ≠ b' := fun h ↦ by
        rw [← h, polarizedCoverGraph_adj] at hadj; exact G.ne_of_adj hadj.1 rfl
      have hyb_adj : K.Adj y b' := by
        rw [polarizedCoverGraph_adj] at hadj ⊢
        exact ⟨hadj.1, Nat.lt_trans (Nat.add_lt_add_right hlt _) hadj.2⟩
      exact hs_val (Finset.mem_coe.mpr hy_in) (Finset.mem_coe.mpr hb_in) hby hyb_adj
    · by_cases hbx : b' = x
      · subst hbx
        have ha_in : a ∈ (W \ s : Finset (V × Fin t)) :=
          Finset.mem_sdiff.mpr ⟨haW, fun has ↦ has_er (Finset.mem_erase.mpr ⟨hax, has⟩)⟩
        have hay : a ≠ y := fun h ↦ by
          rw [h, polarizedCoverGraph_adj] at hadj; exact G.ne_of_adj hadj.1 rfl
        have hay_adj : K.Adj a y := by
          rw [polarizedCoverGraph_adj] at hadj ⊢
          exact ⟨hadj.1, Nat.lt_trans (Nat.add_lt_add_left hlt _) hadj.2⟩
        exact hs_val (Finset.mem_coe.mpr ha_in) (Finset.mem_coe.mpr hy_in) hay hay_adj
      · have ha_in : a ∈ (W \ s : Finset (V × Fin t)) :=
          Finset.mem_sdiff.mpr ⟨haW, fun has ↦ has_er (Finset.mem_erase.mpr ⟨hax, has⟩)⟩
        have hb_in : b' ∈ (W \ s : Finset (V × Fin t)) :=
          Finset.mem_sdiff.mpr ⟨hbW, fun hbs ↦ hbs_er (Finset.mem_erase.mpr ⟨hbx, hbs⟩)⟩
        exact hs_val (Finset.mem_coe.mpr ha_in) (Finset.mem_coe.mpr hb_in) hab hadj
  have hb₀_tsub : ∀ (s₀_set : Finset (V × Fin t)), s₀_set ⊆ W₀ →
      b - indicatorFinsupp (insert y s₀_set) = b₀ - indicatorFinsupp s₀_set := by
    intro s₀_set hs₀W
    rw [indicatorFinsupp_tsub_eq (Finset.insert_subset hyW (hs₀W.trans (Finset.erase_subset y W))),
      indicatorFinsupp_tsub_eq hs₀W]
    congr 1; ext z
    simp only [W₀, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun ⟨hzW, hnz⟩ ↦ ⟨⟨fun h ↦ hnz (Or.inl h), hzW⟩, fun h ↦ hnz (Or.inr h)⟩,
      fun ⟨⟨hzy, hzW⟩, hzs⟩ ↦ ⟨hzW, fun h ↦ h.elim hzy hzs⟩⟩
  let insY : ∀ m, ValidKoszulSubset b₀ I m → ValidKoszulSubset b I (m + 1) := fun m s₀ ↦
    have hs₀W : s₀.1.val ⊆ W₀ :=
      Finset.coe_subset.mp (by simpa [b₀, support_indicatorFinsupp] using s₀.2.1)
    have hy_not : y ∉ s₀.1.val := fun h ↦ (Finset.mem_erase.mp (hs₀W h)).1 rfl
    ⟨Set.powersetCard.ofCard
        (by rw [Finset.card_insert_of_notMem hy_not, Set.powersetCard.card_eq]),
      by
        simp only [Set.powersetCard.ofCard, b, support_indicatorFinsupp]
        exact Finset.coe_subset.mpr
          (Finset.insert_subset hyW (hs₀W.trans (Finset.erase_subset y W))),
      by
        simp only [Set.powersetCard.ofCard]
        rw [hb₀_tsub s₀.1.val hs₀W]
        exact s₀.2.2⟩
  let piMap : ∀ m, (ValidKoszulSubset b I (m + 1) → k) →ₗ[k] (ValidKoszulSubset b₀ I m → k) :=
    fun m ↦
      { toFun := fun c t₀ ↦ koszulElemSign (k := k) y t₀.1.val * c (insY m t₀)
        map_add' := fun _ _ ↦ funext fun _ ↦ mul_add _ _ _
        map_smul' := fun r c ↦ funext fun t₀ ↦ by
          change koszulElemSign (k := k) y t₀.1.val * (r * c (insY m t₀)) =
            r * (koszulElemSign (k := k) y t₀.1.val * c (insY m t₀))
          ring }
  have hpi_comm : ∀ m, (piMap m).comp (multidegKoszulD b I (m + 1)) =
      - (multidegKoszulD b₀ I m).comp (piMap (m + 1)) := by
    intro m
    apply LinearMap.ext; intro c; funext t₀
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, Pi.neg_apply, piMap, LinearMap.coe_mk,
      AddHom.coe_mk, multidegKoszulD_apply]
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    have hsum_eq : (∑ s : ValidKoszulSubset b I (m + 2),
        koszulElemSign (k := k) y t₀.1.val *
          (koszulSign (k := k) (m + 1) s.1 (insY m t₀).1 * c s)) =
        ∑ s₀ : ValidKoszulSubset b₀ I (m + 1),
          koszulElemSign (k := k) y t₀.1.val *
            (koszulSign (k := k) (m + 1) (insY (m + 1) s₀).1 (insY m t₀).1 *
              c (insY (m + 1) s₀)) := by
      have hfilt : (∑ s : ValidKoszulSubset b I (m + 2),
          koszulElemSign (k := k) y t₀.1.val *
            (koszulSign (k := k) (m + 1) s.1 (insY m t₀).1 * c s)) =
          ∑ s ∈ Finset.univ.filter (fun s : ValidKoszulSubset b I (m + 2) ↦ y ∈ s.1.val),
            koszulElemSign (k := k) y t₀.1.val *
              (koszulSign (k := k) (m + 1) s.1 (insY m t₀).1 * c s) := by
        refine (Finset.sum_subset (Finset.filter_subset _ _) fun s _ hs ↦ ?_).symm
        have hys : y ∉ s.1.val := fun hy ↦ hs (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hy⟩)
        have hzero : koszulSign (k := k) (m + 1) s.1 (insY m t₀).1 = 0 :=
          koszulSign_eq_zero_of_not_erase (m + 1) s.1 (insY m t₀).1 fun u _ ⟨_, hiff⟩ ↦ by
            have hy_in : y ∈ (insY m t₀).1.val := by simp [insY, Set.powersetCard.ofCard]
            exact hys ((hiff y).mp hy_in).2
        rw [hzero, zero_mul, mul_zero]
      rw [hfilt]
      symm
      refine Finset.sum_bij (fun (s₀ : ValidKoszulSubset b₀ I (m + 1)) _ ↦ insY (m + 1) s₀)
        (fun s₀ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simp [insY, Set.powersetCard.ofCard]⟩)
        (fun a₁ _ a₂ _ h ↦ by
          apply Subtype.ext; apply Subtype.ext
          have h1 := congrArg (fun z : ValidKoszulSubset b I (m + 2) ↦ z.1.val) h
          simp only [insY, Set.powersetCard.ofCard] at h1
          have ha₁W : a₁.1.val ⊆ W₀ :=
            Finset.coe_subset.mp (by simpa [b₀, support_indicatorFinsupp] using a₁.2.1)
          have ha₂W : a₂.1.val ⊆ W₀ :=
            Finset.coe_subset.mp (by simpa [b₀, support_indicatorFinsupp] using a₂.2.1)
          have hy₁ : y ∉ a₁.1.val := fun h ↦ (Finset.mem_erase.mp (ha₁W h)).1 rfl
          have hy₂ : y ∉ a₂.1.val := fun h ↦ (Finset.mem_erase.mp (ha₂W h)).1 rfl
          rw [← Finset.erase_insert hy₁, ← Finset.erase_insert hy₂, h1])
        (fun s hs_mem ↦ by
          have hys : y ∈ s.1.val := (Finset.mem_filter.mp hs_mem).2
          have hsW : s.1.val ⊆ W :=
            Finset.coe_subset.mp (by simpa [b, support_indicatorFinsupp] using s.2.1)
          let s₀_set : Finset (V × Fin t) := s.1.val.erase y
          have hs₀W : s₀_set ⊆ W₀ := fun z hz ↦ by
            rcases Finset.mem_erase.mp hz with ⟨hzy, hzs⟩
            exact Finset.mem_erase.mpr ⟨hzy, hsW hzs⟩
          have hs₀_card : s₀_set.card = m + 1 := by
            rw [Finset.card_erase_of_mem hys, Set.powersetCard.card_eq]; omega
          have hins_eq : insert y s₀_set = s.1.val := Finset.insert_erase hys
          have hs₀_not : b₀ - indicatorFinsupp s₀_set ∉ MvPolynomial.monomialUpperSet I := by
            intro hmem; apply s.2.2
            have h1 := hb₀_tsub s₀_set hs₀W
            rw [hins_eq] at h1; rwa [h1]
          let s₀ : ValidKoszulSubset b₀ I (m + 1) :=
            ⟨Set.powersetCard.ofCard hs₀_card,
              by simp [b₀, support_indicatorFinsupp, Finset.coe_subset.mpr hs₀W], hs₀_not⟩
          refine ⟨s₀, Finset.mem_univ s₀, ?_⟩
          apply Subtype.ext; apply Subtype.ext
          simp [insY, s₀, Set.powersetCard.ofCard, hins_eq])
        (fun _ _ ↦ rfl)
    rw [hsum_eq]
    refine Finset.sum_congr rfl fun s₀ _ ↦ ?_
    have hs₀W : s₀.1.val ⊆ W₀ :=
      Finset.coe_subset.mp (by simpa [b₀, support_indicatorFinsupp] using s₀.2.1)
    have hy_not_s : y ∉ s₀.1.val := fun h ↦ (Finset.mem_erase.mp (hs₀W h)).1 rfl
    have ht₀W : t₀.1.val ⊆ W₀ :=
      Finset.coe_subset.mp (by simpa [b₀, support_indicatorFinsupp] using t₀.2.1)
    have hy_not_t : y ∉ t₀.1.val := fun h ↦ (Finset.mem_erase.mp (ht₀W h)).1 rfl
    by_cases hex : ∃ u ∈ s₀.1.val, t₀.1.val = s₀.1.val.erase u
    · obtain ⟨u, hu, htu⟩ := hex
      have huy : u ≠ y := fun h ↦ hy_not_s (h ▸ hu)
      have hu_ins : u ∈ (insY (m + 1) s₀).1.val := by simp [insY, Set.powersetCard.ofCard, hu]
      have htu_iff : ∀ z, z ∈ t₀.1.val ↔ z ≠ u ∧ z ∈ s₀.1.val := fun z ↦ by
        rw [htu, Finset.mem_erase]
      have htu_ins_iff : ∀ z, z ∈ (insY m t₀).1.val ↔
          z ≠ u ∧ z ∈ (insY (m + 1) s₀).1.val := fun z ↦ by
        simp only [insY, Set.powersetCard.ofCard, Finset.mem_insert, htu_iff z]
        constructor
        · rintro (rfl | ⟨hzu, hzs⟩)
          · exact ⟨huy.symm, Or.inl rfl⟩
          · exact ⟨hzu, Or.inr hzs⟩
        · rintro ⟨hzu, rfl | hzs⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hzu, hzs⟩
      rw [koszulSign_eq_koszulElemSign (m + 1) (insY (m + 1) s₀).1 (insY m t₀).1 hu_ins htu_ins_iff,
        koszulSign_eq_koszulElemSign m s₀.1 t₀.1 hu htu_iff]
      simp only [insY, Set.powersetCard.ofCard, htu]
      rw [← mul_assoc, koszulElemSign_insert_anticomm s₀.1.val hy_not_s hu]
      ring
    · have h0_left : koszulSign (k := k) (m + 1) (insY (m + 1) s₀).1 (insY m t₀).1 = 0 :=
        koszulSign_eq_zero_of_not_erase (m + 1) (insY (m + 1) s₀).1 (insY m t₀).1
          fun u hu ⟨hu_not, hiff⟩ ↦ by
            simp only [insY, Set.powersetCard.ofCard, Finset.mem_insert] at hu hu_not hiff
            rcases hu with rfl | hus
            · exact hu_not (Or.inl rfl)
            · apply hex; refine ⟨u, hus, ?_⟩
              ext z; rw [Finset.mem_erase]
              constructor
              · intro hzt
                have h1 := (hiff z).mp (Or.inr hzt)
                exact ⟨h1.1, h1.2.resolve_left (fun hzy ↦ hy_not_t (hzy ▸ hzt))⟩
              · rintro ⟨hzu, hzs⟩
                exact ((hiff z).mpr ⟨hzu, Or.inr hzs⟩).resolve_left (fun hzy ↦ hy_not_s (hzy ▸ hzs))
      have h0_right : koszulSign (k := k) m s₀.1 t₀.1 = 0 :=
        koszulSign_eq_zero_of_not_erase m s₀.1 t₀.1 fun u hu ⟨_, hiff⟩ ↦
          hex ⟨u, hu, by ext z; rw [Finset.mem_erase]; exact hiff z⟩
      rw [h0_left, h0_right]; ring
  have h_inj_ker : ∀ c : ValidKoszulSubset b I (q + 1) → k,
      multidegKoszulD b I q c = 0 →
      (∃ c₀ : ValidKoszulSubset b₀ I (q + 1) → k, multidegKoszulD b₀ I q c₀ = piMap q c) →
      ∃ d : ValidKoszulSubset b I (q + 2) → k, multidegKoszulD b I (q + 1) d = c := by
    intro c hc_ker ⟨c₀, hc₀⟩
    let lift_c₀ : ValidKoszulSubset b I (q + 2) → k := fun s ↦
      if hy : y ∈ s.1.val then
        let s₀_set := s.1.val.erase y
        have hsW : s.1.val ⊆ W :=
          Finset.coe_subset.mp (by simpa [b, support_indicatorFinsupp] using s.2.1)
        have hs₀W : s₀_set ⊆ W₀ := fun z hz ↦ by
          rcases Finset.mem_erase.mp hz with ⟨hzy, hzs⟩
          exact Finset.mem_erase.mpr ⟨hzy, hsW hzs⟩
        have hs₀_card : s₀_set.card = q + 1 := by
          rw [Finset.card_erase_of_mem hy, Set.powersetCard.card_eq]; omega
        have hs₀_not : b₀ - indicatorFinsupp s₀_set ∉ MvPolynomial.monomialUpperSet I := by
          intro hmem; apply s.2.2
          have h1 := hb₀_tsub s₀_set hs₀W
          simp only [s₀_set, Finset.insert_erase hy] at h1; rwa [h1]
        (-koszulElemSign (k := k) y s₀_set) *
          c₀ ⟨Set.powersetCard.ofCard hs₀_card,
            by simp [b₀, support_indicatorFinsupp, Finset.coe_subset.mpr hs₀W], hs₀_not⟩
      else 0
    have hpi_lift : piMap q (multidegKoszulD b I (q + 1) lift_c₀) = piMap q c := by
      have hc := LinearMap.congr_fun (hpi_comm q) lift_c₀
      simp only [LinearMap.comp_apply, LinearMap.neg_apply] at hc
      rw [hc, ← hc₀, ← map_neg]
      congr 1
      funext s₀
      simp only [Pi.neg_apply, piMap, LinearMap.coe_mk, AddHom.coe_mk, lift_c₀]
      have hy_in : y ∈ (insY (q + 1) s₀).1.val := by simp [insY, Set.powersetCard.ofCard]
      rw [dite_eq_left hy_in]
      have hset_eq : (insY (q + 1) s₀).1.val.erase y = s₀.1.val := by
        have hs₀W : s₀.1.val ⊆ W₀ :=
          Finset.coe_subset.mp (by simpa [b₀, support_indicatorFinsupp] using s₀.2.1)
        have hy_not : y ∉ s₀.1.val := fun h ↦ (Finset.mem_erase.mp (hs₀W h)).1 rfl
        simp [insY, Set.powersetCard.ofCard, Finset.erase_insert hy_not]
      have hsign : - (koszulElemSign (k := k) y s₀.1.val *
          (- koszulElemSign (k := k) y s₀.1.val)) = 1 := by
        rw [mul_neg, neg_neg, koszulElemSign_mul_self]
      rw (occs := .pos [1]) [hset_eq]
      rw [← mul_assoc, ← neg_mul, hsign, one_mul]
      congr 1; apply Subtype.ext; apply Subtype.ext
      simp [Set.powersetCard.ofCard, hset_eq]
    let c' : ValidKoszulSubset b I (q + 1) → k := c - multidegKoszulD b I (q + 1) lift_c₀
    have hc'_ker : multidegKoszulD b I q c' = 0 := by
      rw [map_sub, hc_ker, ← LinearMap.comp_apply, multidegKoszulD_comp,
        LinearMap.zero_apply, sub_zero]
    have hc'_y : ∀ t : ValidKoszulSubset b I (q + 1), y ∈ t.1.val → c' t = 0 := by
      intro t hyt
      have htW : t.1.val ⊆ W :=
        Finset.coe_subset.mp (by simpa [b, support_indicatorFinsupp] using t.2.1)
      let t₀_set := t.1.val.erase y
      have ht₀W : t₀_set ⊆ W₀ := fun z hz ↦ by
        rcases Finset.mem_erase.mp hz with ⟨hzy, hzt⟩
        exact Finset.mem_erase.mpr ⟨hzy, htW hzt⟩
      have ht₀_card : t₀_set.card = q := by
        rw [Finset.card_erase_of_mem hyt, Set.powersetCard.card_eq]; omega
      have ht₀_not : b₀ - indicatorFinsupp t₀_set ∉ MvPolynomial.monomialUpperSet I := by
        intro hmem; apply t.2.2
        have h1 := hb₀_tsub t₀_set ht₀W
        simp only [t₀_set, Finset.insert_erase hyt] at h1
        rwa [h1]
      let t₀ : ValidKoszulSubset b₀ I q :=
        ⟨Set.powersetCard.ofCard ht₀_card,
          by simp [b₀, support_indicatorFinsupp, Finset.coe_subset.mpr ht₀W], ht₀_not⟩
      have hins_t : insY q t₀ = t := by
        apply Subtype.ext; apply Subtype.ext
        simp [insY, t₀, t₀_set, Set.powersetCard.ofCard, Finset.insert_erase hyt]
      have h0 := congrFun hpi_lift t₀
      simp only [piMap, LinearMap.coe_mk, AddHom.coe_mk, hins_t] at h0
      have hc't : koszulElemSign (k := k) y t₀.1.val * c' t = 0 := by
        change koszulElemSign (k := k) y t₀.1.val *
          (c t - multidegKoszulD b I (q + 1) lift_c₀ t) = 0
        rw [mul_sub, h0, sub_self]
      have hmul := congrArg (fun z : k ↦ koszulElemSign (k := k) y t₀.1.val * z) hc't
      simp only [← mul_assoc, koszulElemSign_mul_self, one_mul, mul_zero] at hmul
      exact hmul
    let hCone : ValidKoszulSubset b I (q + 2) → k := fun s ↦
      if hx : x ∈ s.1.val then
        if hy : y ∈ s.1.val then 0
        else
          let s₀_set := s.1.val.erase x
          have hsW : s.1.val ⊆ W :=
            Finset.coe_subset.mp (by simpa [b, support_indicatorFinsupp] using s.2.1)
          have hs₀W : s₀_set ⊆ W := (Finset.erase_subset x s.1.val).trans hsW
          have hs₀_card : s₀_set.card = q + 1 := by
            rw [Finset.card_erase_of_mem hx, Set.powersetCard.card_eq]; omega
          have hs₀_not : b - indicatorFinsupp s₀_set ∉ MvPolynomial.monomialUpperSet I :=
            hvalid_down hsW hy s.2.2
          koszulElemSign (k := k) x s₀_set *
            c' ⟨Set.powersetCard.ofCard hs₀_card,
              by simp [b, support_indicatorFinsupp, Finset.coe_subset.mpr hs₀W], hs₀_not⟩
      else 0
    refine ⟨lift_c₀ + hCone, ?_⟩
    rw [map_add]
    suffices hcone_eq : multidegKoszulD b I (q + 1) hCone = c' by
      rw [hcone_eq]; simp [c']
    funext t
    rw [multidegKoszulD_apply]
    by_cases hyt : y ∈ t.1.val
    · rw [hc'_y t hyt]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      by_cases hys : y ∈ s.1.val
      · simp [hCone, hys]
      · have hzero : koszulSign (k := k) (q + 1) s.1 t.1 = 0 :=
          koszulSign_eq_zero_of_not_erase (q + 1) s.1 t.1 fun u _ ⟨_, hiff⟩ ↦
            hys ((hiff y).mp hyt).2
        rw [hzero, zero_mul]
    · have htW : t.1.val ⊆ W :=
        Finset.coe_subset.mp (by simpa [b, support_indicatorFinsupp] using t.2.1)
      by_cases hxt : x ∈ t.1.val
      · let t₀_set := t.1.val.erase x
        have ht₀W : t₀_set ⊆ W := (Finset.erase_subset x t.1.val).trans htW
        have ht₀_card : t₀_set.card = q := by
          rw [Finset.card_erase_of_mem hxt, Set.powersetCard.card_eq]; omega
        have ht₀_not : b - indicatorFinsupp t₀_set ∉ MvPolynomial.monomialUpperSet I :=
          hvalid_down htW hyt t.2.2
        let t₀ : ValidKoszulSubset b I q :=
          ⟨Set.powersetCard.ofCard ht₀_card,
            by simp [b, support_indicatorFinsupp, Finset.coe_subset.mpr ht₀W], ht₀_not⟩
        have hxt₀ : x ∉ t₀_set := Finset.notMem_erase x t.1.val
        have ht_ins : insert x t₀_set = t.1.val := Finset.insert_erase hxt
        let S_good : Finset (ValidKoszulSubset b I (q + 1)) :=
          Finset.univ.filter fun s' ↦ y ∉ s'.1.val ∧ x ∉ s'.1.val
        let insX : ∀ s' : ValidKoszulSubset b I (q + 1),
            y ∉ s'.1.val → x ∉ s'.1.val → ValidKoszulSubset b I (q + 2) :=
          fun s' _ hxs' ↦
            have hs'W : s'.1.val ⊆ W :=
              Finset.coe_subset.mp (by simpa [b, support_indicatorFinsupp] using s'.2.1)
            ⟨Set.powersetCard.ofCard
                (by rw [Finset.card_insert_of_notMem hxs', Set.powersetCard.card_eq]),
              by
                simp only [Set.powersetCard.ofCard, b, support_indicatorFinsupp]
                exact Finset.coe_subset.mpr (Finset.insert_subset hxW hs'W),
              hvalid_x hs'W s'.2.2⟩
        have hsum_cone : (∑ s : ValidKoszulSubset b I (q + 2),
            koszulSign (k := k) (q + 1) s.1 t.1 * hCone s) =
            ∑ s' ∈ S_good,
              if hs' : s' ∈ S_good then
                koszulSign (k := k) (q + 1)
                  (insX s' (Finset.mem_filter.mp hs').2.1
                    (Finset.mem_filter.mp hs').2.2).1 t.1 *
                  (koszulElemSign (k := k) x s'.1.val * c' s')
              else 0 := by
          have hfilt : (∑ s : ValidKoszulSubset b I (q + 2),
              koszulSign (k := k) (q + 1) s.1 t.1 * hCone s) =
              ∑ s ∈ Finset.univ.filter
                  (fun s : ValidKoszulSubset b I (q + 2) ↦ x ∈ s.1.val ∧ y ∉ s.1.val),
                koszulSign (k := k) (q + 1) s.1 t.1 * hCone s := by
            refine (Finset.sum_subset (Finset.filter_subset _ _) fun s _ hs ↦ ?_).symm
            by_cases hxs : x ∈ s.1.val
            · have hys : y ∈ s.1.val := by
                by_contra hny
                exact hs (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hxs, hny⟩)
              simp [hCone, hxs, hys]
            · simp [hCone, hxs]
          rw [hfilt]
          symm
          refine Finset.sum_bij
            (fun (s' : ValidKoszulSubset b I (q + 1)) (hs' : s' ∈ S_good) ↦
              insX s' (Finset.mem_filter.mp hs').2.1 (Finset.mem_filter.mp hs').2.2)
            (fun s' hs' ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by simp [insX, Set.powersetCard.ofCard],
              by simp [insX, Set.powersetCard.ofCard, hxy, (Finset.mem_filter.mp hs').2.1]⟩)
            (fun a₁ ha₁ a₂ ha₂ h ↦ by
              apply Subtype.ext; apply Subtype.ext
              have h1 := congrArg (fun z : ValidKoszulSubset b I (q + 2) ↦ z.1.val) h
              simp only [insX, Set.powersetCard.ofCard] at h1
              have hx₁ : x ∉ a₁.1.val := (Finset.mem_filter.mp ha₁).2.2
              have hx₂ : x ∉ a₂.1.val := (Finset.mem_filter.mp ha₂).2.2
              rw [← Finset.erase_insert hx₁, ← Finset.erase_insert hx₂, h1])
            (fun s hs_mem ↦ by
              obtain ⟨hxs, hys⟩ := (Finset.mem_filter.mp hs_mem).2
              have hsW : s.1.val ⊆ W :=
                Finset.coe_subset.mp (by simpa [b, support_indicatorFinsupp] using s.2.1)
              let s'_set := s.1.val.erase x
              have hs'W : s'_set ⊆ W := (Finset.erase_subset x s.1.val).trans hsW
              have hs'_card : s'_set.card = q + 1 := by
                rw [Finset.card_erase_of_mem hxs, Set.powersetCard.card_eq]; omega
              have hs'_not : b - indicatorFinsupp s'_set ∉ MvPolynomial.monomialUpperSet I :=
                hvalid_down hsW hys s.2.2
              let s' : ValidKoszulSubset b I (q + 1) :=
                ⟨Set.powersetCard.ofCard hs'_card,
                  by simp [b, support_indicatorFinsupp, Finset.coe_subset.mpr hs'W], hs'_not⟩
              have hs'_good : s' ∈ S_good := Finset.mem_filter.mpr ⟨Finset.mem_univ s',
                by simp [s', s'_set, Set.powersetCard.ofCard, hys],
                by simp [s', s'_set, Set.powersetCard.ofCard]⟩
              refine ⟨s', hs'_good, ?_⟩
              apply Subtype.ext; apply Subtype.ext
              simp [insX, s', s'_set, Set.powersetCard.ofCard, Finset.insert_erase hxs])
            (fun s' hs' ↦ by
              rw [dite_eq_left hs']
              have hys' : y ∉ s'.1.val := (Finset.mem_filter.mp hs').2.1
              have hxs' : x ∉ s'.1.val := (Finset.mem_filter.mp hs').2.2
              have hx_ins : x ∈ (insX s' hys' hxs').1.val := by simp [insX, Set.powersetCard.ofCard]
              have hy_ins : y ∉ (insX s' hys' hxs').1.val := by
                simp [insX, Set.powersetCard.ofCard, hxy, hys']
              have her_ins : (insX s' hys' hxs').1.val.erase x = s'.1.val := by
                simp [insX, Set.powersetCard.ofCard, Finset.erase_insert hxs']
              dsimp only [hCone]
              rw [dite_eq_left hx_ins, dite_eq_right hy_ins]
              rw (occs := .pos [1]) [her_ins]
              congr 3; symm; apply Subtype.ext; apply Subtype.ext
              simp [Set.powersetCard.ofCard, her_ins])
        have hker_t₀ := congrFun hc'_ker t₀
        rw [multidegKoszulD_apply, Pi.zero_apply,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ t)] at hker_t₀
        have hsum_ker : (∑ s' ∈ Finset.univ.erase t, koszulSign (k := k) q s'.1 t₀.1 * c' s') =
            ∑ s' ∈ S_good, koszulSign (k := k) q s'.1 t₀.1 * c' s' := by
          symm
          refine Finset.sum_subset (fun s' hs' ↦ Finset.mem_erase.mpr
            ⟨fun heq ↦ (Finset.mem_filter.mp hs').2.2 (heq ▸ hxt), Finset.mem_univ s'⟩) ?_
          intro s' hs'_er hs'_not
          by_cases hys' : y ∈ s'.1.val
          · rw [hc'_y s' hys', mul_zero]
          · have hxs' : x ∈ s'.1.val := by
              by_contra hnx
              exact hs'_not (Finset.mem_filter.mpr ⟨Finset.mem_univ s', hys', hnx⟩)
            have hzero : koszulSign (k := k) q s'.1 t₀.1 = 0 :=
              koszulSign_eq_zero_of_not_erase q s'.1 t₀.1 fun u _ ⟨hu_not, hiff⟩ ↦ by
                by_cases hux : u = x
                · subst hux
                  apply (Finset.mem_erase.mp hs'_er).1
                  apply Subtype.ext; apply Subtype.ext
                  rw [← Finset.insert_erase hxs', ← ht_ins]
                  congr 1; ext z
                  rw [Finset.mem_erase]
                  exact (hiff z).symm
                · exact hxt₀ ((hiff x).mpr ⟨Ne.symm hux, hxs'⟩)
            rw [hzero, zero_mul]
        rw [hsum_ker] at hker_t₀
        have hmul_ker := congrArg (fun z : k ↦ koszulElemSign (k := k) x t₀_set * z) hker_t₀
        simp only [mul_add, mul_zero, Finset.mul_sum] at hmul_ker
        have ht_term : koszulElemSign (k := k) x t₀_set *
            (koszulSign (k := k) q t.1 t₀.1 * c' t) = c' t := by
          rw [koszulSign_eq_koszulElemSign q t.1 t₀.1 hxt
            (fun z ↦ by change z ∈ t₀_set ↔ _; rw [Finset.mem_erase])]
          have hsign_t : koszulElemSign (k := k) x t.1.val = koszulElemSign (k := k) x t₀_set := by
            rw [← ht_ins, koszulElemSign_insert_self]
          rw [hsign_t, ← mul_assoc, koszulElemSign_mul_self, one_mul]
        rw [ht_term] at hmul_ker
        rw [hsum_cone]
        have hpair : (∑ s' ∈ S_good, koszulElemSign (k := k) x t₀_set *
              (koszulSign (k := k) q s'.1 t₀.1 * c' s')) +
            (∑ s' ∈ S_good,
              if hs' : s' ∈ S_good then
                koszulSign (k := k) (q + 1)
                  (insX s' (Finset.mem_filter.mp hs').2.1
                    (Finset.mem_filter.mp hs').2.2).1 t.1 *
                  (koszulElemSign (k := k) x s'.1.val * c' s')
              else 0) = 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_eq_zero fun s' hs' ↦ ?_
          rw [dite_eq_left hs']
          have hys' : y ∉ s'.1.val := (Finset.mem_filter.mp hs').2.1
          have hxs' : x ∉ s'.1.val := (Finset.mem_filter.mp hs').2.2
          by_cases hex : ∃ w ∈ s'.1.val, t₀.1.val = s'.1.val.erase w
          · obtain ⟨w, hw, htw⟩ := hex
            have hxw : x ≠ w := fun h ↦ hxs' (h ▸ hw)
            have hwt₀ : w ∉ t₀_set := by
              change w ∉ t₀.1.val; rw [htw]; exact Finset.notMem_erase w _
            have hs'_ins : insert w t₀_set = s'.1.val := by
              change insert w t₀.1.val = s'.1.val; rw [htw, Finset.insert_erase hw]
            have hw_ins : w ∈ (insX s' hys' hxs').1.val := by
              simp [insX, Set.powersetCard.ofCard, hw]
            have htw_iff : ∀ z, z ∈ t₀.1.val ↔ z ≠ w ∧ z ∈ s'.1.val := fun z ↦ by
              rw [htw, Finset.mem_erase]
            have ht_er_w_iff : ∀ z, z ∈ t.1.val ↔
                z ≠ w ∧ z ∈ (insX s' hys' hxs').1.val := fun z ↦ by
              simp only [insX, Set.powersetCard.ofCard, ← hs'_ins, ← ht_ins, Finset.mem_insert]
              constructor
              · rintro (rfl | hzt)
                · exact ⟨hxw, Or.inl rfl⟩
                · exact ⟨fun hzw ↦ hwt₀ (hzw ▸ hzt), Or.inr (Or.inr hzt)⟩
              · rintro ⟨hzw, rfl | rfl | hzt⟩
                · exact Or.inl rfl
                · exact absurd rfl hzw
                · exact Or.inr hzt
            rw [koszulSign_eq_koszulElemSign q s'.1 t₀.1 hw htw_iff,
              koszulSign_eq_koszulElemSign (q + 1) (insX s' hys' hxs').1 t.1 hw_ins ht_er_w_iff]
            simp only [insX, Set.powersetCard.ofCard, ← hs'_ins]
            rw [Finset.insert_comm x w t₀_set]
            have hanti := koszulElemSign_anticomm (k := k) t₀_set hxt₀ hwt₀ hxw
            linear_combination c' s' * hanti
          · have h0_1 : koszulSign (k := k) q s'.1 t₀.1 = 0 :=
              koszulSign_eq_zero_of_not_erase q s'.1 t₀.1 fun w hw ⟨_, hiff⟩ ↦
                hex ⟨w, hw, by ext z; rw [Finset.mem_erase]; exact hiff z⟩
            have h0_2 : koszulSign (k := k) (q + 1) (insX s' hys' hxs').1 t.1 = 0 :=
              koszulSign_eq_zero_of_not_erase (q + 1) (insX s' hys' hxs').1 t.1
                fun w hw ⟨hw_not, hiff⟩ ↦ by
                  simp only [insX, Set.powersetCard.ofCard, Finset.mem_insert] at hw hiff
                  rcases hw with rfl | hws'
                  · exact hw_not hxt
                  · apply hex; refine ⟨w, hws', ?_⟩
                    ext z; rw [Finset.mem_erase]
                    constructor
                    · intro hzt
                      have hzt' : z ∈ t.1.val := by
                        rw [← ht_ins]; exact Finset.mem_insert_of_mem hzt
                      have h1 := (hiff z).mp hzt'
                      exact ⟨h1.1, h1.2.resolve_left (fun hzx ↦ hxt₀ (hzx ▸ hzt))⟩
                    · rintro ⟨hzw, hzs'⟩
                      have hzt' : z ∈ t.1.val := (hiff z).mpr ⟨hzw, Or.inr hzs'⟩
                      rw [← ht_ins, Finset.mem_insert] at hzt'
                      exact hzt'.resolve_left (fun hzx ↦ hxs' (hzx ▸ hzs'))
            rw [h0_1, h0_2]; ring
        linear_combination hpair - hmul_ker
      · have hs₀_card : (insert x t.1.val).card = q + 1 + 1 := by
          rw [Finset.card_insert_of_notMem hxt, Set.powersetCard.card_eq]
        have hs₀_not : b - indicatorFinsupp (insert x t.1.val) ∉ MvPolynomial.monomialUpperSet I :=
          hvalid_x htW t.2.2
        let s₀ : ValidKoszulSubset b I (q + 2) :=
          ⟨Set.powersetCard.ofCard hs₀_card,
            by
              simp only [Set.powersetCard.ofCard, b, support_indicatorFinsupp]
              exact Finset.coe_subset.mpr (Finset.insert_subset hxW htW), hs₀_not⟩
        rw [Finset.sum_eq_single s₀
          (fun s _ hs ↦ by
            by_cases hxs : x ∈ s.1.val
            · have hzero : koszulSign (k := k) (q + 1) s.1 t.1 = 0 :=
                koszulSign_eq_zero_of_not_erase (q + 1) s.1 t.1 fun u _ ⟨hu_not, hiff⟩ ↦ by
                  by_cases hux : u = x
                  · subst hux
                    apply hs
                    apply Subtype.ext; apply Subtype.ext
                    simp only [s₀, Set.powersetCard.ofCard]
                    rw [← Finset.insert_erase hxs]
                    congr 1; ext z; rw [Finset.mem_erase]; exact (hiff z).symm
                  · exact hxt ((hiff x).mpr ⟨Ne.symm hux, hxs⟩)
              rw [hzero, zero_mul]
            · simp [hCone, hxs])
          (fun h ↦ absurd (Finset.mem_univ s₀) h)]
        have hxs₀ : x ∈ s₀.1.val := by simp [s₀, Set.powersetCard.ofCard]
        have hys₀ : y ∉ s₀.1.val := by simp [s₀, Set.powersetCard.ofCard, hxy, hyt]
        have her_s₀ : s₀.1.val.erase x = t.1.val := by
          simp [s₀, Set.powersetCard.ofCard, Finset.erase_insert hxt]
        have her_iff : ∀ z, z ∈ t.1.val ↔ z ≠ x ∧ z ∈ s₀.1.val := fun z ↦ by
          rw [← her_s₀, Finset.mem_erase]
        rw [koszulSign_eq_koszulElemSign (q + 1) s₀.1 t.1 hxs₀ her_iff]
        dsimp only [hCone]
        rw [dite_eq_left hxs₀, dite_eq_right hys₀]
        have hsign_s₀ : koszulElemSign (k := k) x s₀.1.val =
            koszulElemSign (k := k) x t.1.val := by
          simp [s₀, Set.powersetCard.ofCard, koszulElemSign_insert_self]
        rw (occs := .pos [1]) [her_s₀]
        rw [hsign_s₀, ← mul_assoc, koszulElemSign_mul_self, one_mul]
        congr 1; apply Subtype.ext; apply Subtype.ext
        simp [Set.powersetCard.ofCard, her_s₀]
  change Nontrivial ((multidegKoszulStrand b I).homology (q + 1)) at hnt
  suffices hnt₀ : Nontrivial ((multidegKoszulStrand b₀ I).homology q) by
    convert hnt₀ using 4
    ext z; simp [b₀, W₀, y, indicatorFinsupp_apply]
  have hnt_quot : Nontrivial
      (LinearMap.ker ((multidegKoszulStrand b I).d (q + 1) q).hom ⧸
        (LinearMap.range ((multidegKoszulStrand b I).d (q + 2) (q + 1)).hom).comap
          (LinearMap.ker ((multidegKoszulStrand b I).d (q + 1) q).hom).subtype) :=
    @Equiv.nontrivial _ _ (chainHomologySuccEquiv (multidegKoszulStrand b I) q).symm.toEquiv hnt
  rw [Submodule.Quotient.nontrivial_iff] at hnt_quot
  have hex_c : ∃ z : LinearMap.ker ((multidegKoszulStrand b I).d (q + 1) q).hom,
      z ∉ (LinearMap.range ((multidegKoszulStrand b I).d (q + 2) (q + 1)).hom).comap
        (LinearMap.ker ((multidegKoszulStrand b I).d (q + 1) q).hom).subtype := by
    by_contra hall; push Not at hall
    exact hnt_quot (eq_top_iff.mpr fun z _ ↦ hall z)
  obtain ⟨⟨c, hc_ker_mem⟩, hc_not_range⟩ := hex_c
  let c_fn : ValidKoszulSubset b I (q + 1) → k := c
  have hc_ker : multidegKoszulD b I q c_fn = 0 := by
    rw [LinearMap.mem_ker, multidegKoszulStrand_d] at hc_ker_mem
    exact hc_ker_mem
  have hpi_not_range : piMap q c_fn ∉ LinearMap.range (multidegKoszulD b₀ I q) := by
    rintro ⟨c₀, hc₀⟩
    obtain ⟨d, hd⟩ := h_inj_ker c_fn hc_ker ⟨c₀, hc₀⟩
    apply hc_not_range
    rw [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range, multidegKoszulStrand_d]
    exact ⟨d, hd⟩
  cases q with
  | zero =>
      refine @Equiv.nontrivial _ _
        (chainHomologyZeroEquiv (multidegKoszulStrand b₀ I)).toEquiv ?_
      rw [Submodule.Quotient.nontrivial_iff]
      intro htop
      let pi_c0 : (multidegKoszulStrand b₀ I).X 0 := piMap 0 c_fn
      have hmem : pi_c0 ∈ LinearMap.range ((multidegKoszulStrand b₀ I).d 1 0).hom :=
        htop ▸ Submodule.mem_top
      rw [LinearMap.mem_range, multidegKoszulStrand_d] at hmem
      exact hpi_not_range hmem
  | succ p =>
      let pi_c : (multidegKoszulStrand b₀ I).X (p + 1) := piMap (p + 1) c_fn
      have hpi_ker : pi_c ∈
          LinearMap.ker ((multidegKoszulStrand b₀ I).d (p + 1) p).hom := by
        rw [LinearMap.mem_ker, multidegKoszulStrand_d]
        change (multidegKoszulD b₀ I p) (piMap (p + 1) c_fn) = 0
        have hc := LinearMap.congr_fun (hpi_comm p) c_fn
        simp only [LinearMap.comp_apply, LinearMap.neg_apply] at hc
        rw [hc_ker, map_zero, zero_eq_neg] at hc
        exact hc
      refine @Equiv.nontrivial _ _
        (chainHomologySuccEquiv (multidegKoszulStrand b₀ I) p).toEquiv ?_
      rw [Submodule.Quotient.nontrivial_iff]
      intro htop
      have hmem : (⟨pi_c, hpi_ker⟩ :
          LinearMap.ker ((multidegKoszulStrand b₀ I).d (p + 1) p).hom) ∈
          (LinearMap.range ((multidegKoszulStrand b₀ I).d (p + 2) (p + 1)).hom).comap
            (LinearMap.ker ((multidegKoszulStrand b₀ I).d (p + 1) p).hom).subtype :=
        htop ▸ Submodule.mem_top
      rw [Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range,
        multidegKoszulStrand_d] at hmem
      exact hpi_not_range hmem

end PolarizedCoverKoszulReduction

/-! ### 3. Regularity supremum over `t`-admissible subgraphs and Theorem 2.7 -/

section AdmissibleSubgraphRegularity

universe u

attribute [local instance] mvPolynomialGradedAlgebra

/-- Regularity supremum over `t`-admissible subgraphs: for any finite simple graph `G` and `t ≥ 1`,
the Castelnuovo–Mumford regularity of the edge ideal of `polarizedCoverGraph G t` equals the
supremum of `polyReg I(H)` over all `t`-admissible subgraphs `H` of `G`. -/
theorem polyReg_ofIdealObj_edgeIdeal_polarizedCoverGraph_eq_sSup
    {V k : Type u} [Field k] [Finite V]
    (G : SimpleGraph V) {t : ℕ} (ht : 1 ≤ t) :
    polyReg (ofIdealObj (V × Fin t) k ((polarizedCoverGraph G t).edgeIdeal k)
      (isHomogeneous_edgeIdeal k (polarizedCoverGraph G t))) =
    sSup { r : WithBot ℤ | ∃ H : SimpleGraph V, IsAdmissibleSubgraph G t H ∧
      r = polyReg (ofIdealObj V k (H.edgeIdeal k) (isHomogeneous_edgeIdeal k H)) } := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let _ : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let _ : LinearOrder (V × Fin t) :=
    LinearOrder.lift' (Fintype.equivFin (V × Fin t)) (Fintype.equivFin (V × Fin t)).injective
  let K := polarizedCoverGraph G t
  let S_adm : Set (WithBot ℤ) :=
    { r : WithBot ℤ | ∃ H : SimpleGraph V, IsAdmissibleSubgraph G t H ∧
      r = polyReg (ofIdealObj V k (H.edgeIdeal k) (isHomogeneous_edgeIdeal k H)) }
  have h_adm_le_K : ∀ a : V → ℕ,
      polyReg (ofIdealObj V k ((admissibleGraph G t a).edgeIdeal k)
        (isHomogeneous_edgeIdeal k (admissibleGraph G t a))) ≤
      polyReg (ofIdealObj (V × Fin t) k ((polarizedCoverGraph G t).edgeIdeal k)
        (isHomogeneous_edgeIdeal k (polarizedCoverGraph G t))) := by
    intro a
    let H := admissibleGraph G t a
    let V_act : Finset V := Finset.univ.filter fun v : V ↦ a v < t
    have hH_act : ∀ u w : V, H.Adj u w → u ∈ V_act ∧ w ∈ V_act := fun u w huw ↦ by
      rw [admissibleGraph_adj] at huw
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ u, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ w, by omega⟩⟩
    let U_H : Finset (V × Fin t) := Finset.univ.filter fun p : V × Fin t ↦ p.2.val = a p.1
    let eH : (H.comap (Subtype.val : {v : V // v ∈ V_act} → V)) ≃g
        ((polarizedCoverGraph G t).comap (Subtype.val : {p : V × Fin t // p ∈ U_H} → V × Fin t)) :=
      { toEquiv :=
          { toFun := fun (v : {v : V // v ∈ V_act}) ↦
              ⟨(v.1, ⟨a v.1, (Finset.mem_filter.mp v.2).2⟩),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
            invFun := fun (p : {p : V × Fin t // p ∈ U_H}) ↦
              ⟨p.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have hp := (Finset.mem_filter.mp p.2).2
                omega⟩⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun (p : {p : V × Fin t // p ∈ U_H}) ↦ by
              apply Subtype.ext
              apply Prod.ext
              · rfl
              · apply Fin.ext
                exact ((Finset.mem_filter.mp p.2).2).symm }
        map_rel_iff' := by
          intro u w
          simp only [SimpleGraph.comap_adj, polarizedCoverGraph_adj, Equiv.coe_fn_mk]
          change G.Adj u.1 w.1 ∧ a u.1 + a w.1 < t ↔ (admissibleGraph G t a).Adj u.1 w.1
          rw [admissibleGraph_adj] }
    rw [polyReg_ofIdealObj_edgeIdeal_eq_induce H V_act hH_act,
      polyReg_ofIdealObj_edgeIdeal_congr_iso eH]
    exact polyReg_ofIdealObj_edgeIdeal_induce_le (polarizedCoverGraph G t) U_H
  have hS_bdd : BddAbove S_adm := by
    refine ⟨polyReg (ofIdealObj (V × Fin t) k (K.edgeIdeal k)
      (isHomogeneous_edgeIdeal k K)), ?_⟩
    rintro _ ⟨H, ⟨a, rfl⟩, rfl⟩
    exact h_adm_le_K a
  by_cases hG_E : G.edgeSet.Nonempty
  · refine le_antisymm ?_ ?_
    · have hK_E : K.edgeSet.Nonempty := by
        obtain ⟨e, he⟩ := hG_E
        induction e using Sym2.ind with
        | _ u w =>
            refine ⟨s((u, ⟨0, by omega⟩), (w, ⟨0, by omega⟩)), ?_⟩
            rw [SimpleGraph.mem_edgeSet, polarizedCoverGraph_adj]
            exact ⟨he, by dsimp; omega⟩
      have hreg_add := TauCeti.polyReg_quotientIdealObj_add_one
        (isHomogeneous_edgeIdeal k K) (edgeIdeal_ne_bot_of_nonempty hK_E)
        (edgeIdeal_ne_top_of_graph K)
      rw [← hreg_add]
      have hG_adm : IsAdmissibleSubgraph G t G := ⟨fun _ ↦ 0, by
        ext u w; simp only [admissibleGraph_adj, zero_add]; exact ⟨fun h ↦ ⟨h, ht⟩, fun h ↦ h.1⟩⟩
      have h2_le_sSup : ((2 : ℤ) : WithBot ℤ) ≤ sSup S_adm :=
        (two_le_polyReg_ofIdealObj_edgeIdeal (k := k) hG_E).trans
          (le_csSup hS_bdd ⟨G, hG_adm, rfl⟩)
      obtain ⟨z_sup, hz_sup⟩ : ∃ z : ℤ, sSup S_adm = (z : WithBot ℤ) := by
        rcases hs : sSup S_adm with _ | z
        · rw [hs] at h2_le_sSup
          exact absurd (le_bot_iff.mp h2_le_sSup) WithBot.coe_ne_bot
        · exact ⟨z, rfl⟩
      have hz2 : 2 ≤ z_sup := WithBot.coe_le_coe.mp (hz_sup ▸ h2_le_sSup)
      rw [hz_sup]
      suffices hq_le : polyReg (quotientIdealObj (V × Fin t) k (K.edgeIdeal k)
            (isHomogeneous_edgeIdeal k K)) ≤ ((z_sup - 1 : ℤ) : WithBot ℤ) by
        have h1 := add_le_add_left hq_le (1 : WithBot ℤ)
        have hcoe : (((z_sup - 1 : ℤ) : WithBot ℤ) + (1 : WithBot ℤ)) = (z_sup : WithBot ℤ) := by
          norm_cast; omega
        exact h1.trans_eq hcoe
      rw [TauCeti.polyReg_le_iff]
      intro p j hj
      by_contra hbi
      obtain ⟨b, hb_deg, hnt⟩ :=
        (polyBetti_quotientIdealObj_ne_zero_iff_exists_multideg
          (isMonomialIdeal_edgeIdeal k K) (isHomogeneous_edgeIdeal k K) p j).mp hbi
      have hsq : ∀ z : V × Fin t, b z ≤ 1 := fun z ↦ by
        by_contra h2
        have hz_supp : z ∈ b.support := Finsupp.mem_support_iff.mpr (by omega)
        have hsub := multidegKoszulStrand_homology_subsingleton_of_cone b (K.edgeIdeal k) hz_supp
          (fun s _ ↦ by
            rw [mem_monomialUpperSet_edgeIdeal_iff, mem_monomialUpperSet_edgeIdeal_iff]
            apply not_congr; apply Eq.to_iff; congr 1; ext w
            simp only [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.tsub_apply,
              indicatorFinsupp_apply, Finset.mem_insert]
            by_cases hwz : w = z
            · subst hwz; split_ifs <;> omega
            · simp [hwz]) p
        exact @false_of_nontrivial_of_subsingleton _ hnt hsub
      let W : Finset (V × Fin t) := b.support
      have hb_ind : b = indicatorFinsupp W := by
        ext z
        simp only [W, indicatorFinsupp_apply, Finsupp.mem_support_iff]
        have hz1 := hsq z
        split_ifs <;> omega
      rw [hb_ind] at hnt hb_deg
      rw [mem_multidegFinset_iff, indicatorFinsupp_degree] at hb_deg
      suffices hind : ∀ (n : ℕ) (W : Finset (V × Fin t)) (p : ℕ),
          W.card = n →
          Nontrivial ((multidegKoszulStrand (indicatorFinsupp W) (K.edgeIdeal k)).homology p) →
          (W.card : ℤ) - (p : ℤ) ≤ z_sup - 1 by
        have := hind W.card W p rfl hnt; omega
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
          intro W p hcard hntW
          by_cases hdup : ∃ (v : V) (i₁ i₂ : Fin t), (v, i₁) ∈ W ∧ (v, i₂) ∈ W ∧ i₁ < i₂
          · obtain ⟨v, i₁, i₂, hyW, hxW, hlt⟩ := hdup
            cases p with
            | zero =>
                have hsub0 := subsingleton_multidegKoszulStrand_homology_zero_of_duplicate
                  (k := k) t G W hxW
                exact absurd (@false_of_nontrivial_of_subsingleton _ hntW hsub0) id
            | succ q =>
                have hnt_er := nontrivial_multidegKoszulStrand_homology_succ_erase_of_duplicate
                  (k := k) t G W hyW hxW hlt q hntW
                have hpos : 1 ≤ W.card := Finset.card_pos.mpr ⟨(v, i₁), hyW⟩
                have hsub1 : (W.erase (v, i₁)).card = W.card - 1 := Finset.card_erase_of_mem hyW
                have hle_er := ih (W.erase (v, i₁)).card (by omega) (W.erase (v, i₁)) q rfl
                  (by convert hnt_er)
                omega
          · rcases W.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀W⟩
            · simp only [Finset.card_empty, CharP.cast_eq_zero]; omega
            push Not at hdup
            have huniq : ∀ (v : V) (i₁ i₂ : Fin t), (v, i₁) ∈ W → (v, i₂) ∈ W → i₁ = i₂ := by
              intro v i₁ i₂ h1 h2
              rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
              · exact absurd hlt (not_lt.mpr (hdup v i₁ i₂ h1 h2))
              · rfl
              · exact absurd hgt (not_lt.mpr (hdup v i₂ i₁ h2 h1))
            let a : V → ℕ := fun v ↦
              if h : ∃ i : Fin t, (v, i) ∈ W then (Classical.choose h).val else t
            have ha_spec : ∀ {v : V} {i : Fin t}, (v, i) ∈ W → a v = i.val := by
              intro v i hvi
              have hex : ∃ j : Fin t, (v, j) ∈ W := ⟨i, hvi⟩
              dsimp only [a]; rw [dite_eq_left hex]
              exact congrArg Fin.val
                (huniq v (Classical.choose hex) i (Classical.choose_spec hex) hvi)
            let H := admissibleGraph G t a
            let V_W : Finset V := W.image Prod.fst
            let toW : {v : V // v ∈ V_W} → {z : V × Fin t // z ∈ W} := fun v ↦
              have hex : ∃ i : Fin t, (v.1, i) ∈ W := by
                rcases Finset.mem_image.mp v.2 with ⟨⟨u, i⟩, hmem, rfl⟩; exact ⟨i, hmem⟩
              ⟨(v.1, Classical.choose hex), Classical.choose_spec hex⟩
            let eW : {v : V // v ∈ V_W} ≃ {z : V × Fin t // z ∈ W} :=
              { toFun := toW
                invFun := fun z ↦ ⟨z.1.1, Finset.mem_image.mpr ⟨z.1, z.2, rfl⟩⟩
                left_inv := fun _ ↦ Subtype.ext rfl
                right_inv := fun z ↦ Subtype.ext (Prod.ext rfl (huniq z.1.1 _ z.1.2
                  (toW ⟨z.1.1, Finset.mem_image.mpr ⟨z.1, z.2, rfl⟩⟩).2 z.2)) }
            let eGraph : (H.comap (Subtype.val : {v : V // v ∈ V_W} → V)) ≃g
                (K.comap (Subtype.val : {z : V × Fin t // z ∈ W} → V × Fin t)) :=
              { toEquiv := eW
                map_rel_iff' := fun {u w} ↦ by
                  simp only [SimpleGraph.comap_adj, H, K, admissibleGraph_adj,
                    polarizedCoverGraph_adj]
                  have hau : a u.1 = (eW u).1.2.val := ha_spec (eW u).2
                  have haw : a w.1 = (eW w).1.2.val := ha_spec (eW w).2
                  have hfst_u : (eW u).1.1 = u.1 := rfl
                  have hfst_w : (eW w).1.1 = w.1 := rfl
                  rw [hfst_u, hfst_w, hau, haw] }
            let K_W := K.comap (Subtype.val : {z : V × Fin t // z ∈ W} → V × Fin t)
            let b_W : {z : V × Fin t // z ∈ W} →₀ ℕ :=
              indicatorFinsupp (Finset.univ : Finset {z : V × Fin t // z ∈ W})
            have hbW_map : b_W.mapDomain (Subtype.val : {z : V × Fin t // z ∈ W} → V × Fin t) =
                indicatorFinsupp W := by
              ext z; rw [indicatorFinsupp_apply]
              by_cases hzW : z ∈ W
              · rw [ite_eq_left hzW]
                have h1 : (⟨z, hzW⟩ : {z : V × Fin t // z ∈ W}).1 = z := rfl
                rw [← h1, Finsupp.mapDomain_apply_of_injective Subtype.val_injective b_W ⟨z, hzW⟩]
                simp [b_W, indicatorFinsupp_apply]
              · rw [ite_eq_right hzW]
                exact Finsupp.mapDomain_of_notMem_range _ z
                  (by rintro ⟨⟨u, hu⟩, rfl⟩; exact hzW hu)
            have hnt_KW : Nontrivial ((multidegKoszulStrand b_W (K_W.edgeIdeal k)).homology p) := by
              rw [nontrivial_multidegKoszulStrand_edgeIdeal_mapDomain_iff K W b_W p, hbW_map]
              exact hntW
            have hKW_bot : K_W.edgeIdeal k ≠ ⊥ := fun hbot ↦ by
              have hnt_bot : Nontrivial ((multidegKoszulStrand b_W
                  (⊥ : Ideal (MvPolynomial {z : V × Fin t // z ∈ W} k))).homology p) := by
                rwa [← hbot]
              exact @false_of_nontrivial_of_subsingleton _ hnt_bot
                (multidegKoszulStrand_bot_homology_subsingleton
                  ⟨⟨z₀, hz₀W⟩, Finset.mem_univ _⟩ p)
            have hbetti_KW : polyBetti (quotientIdealObj {z : V × Fin t // z ∈ W} k
                  (K_W.edgeIdeal k) (isHomogeneous_edgeIdeal k K_W)) p (W.card : ℤ) ≠ 0 := by
              rw [polyBetti_quotientIdealObj_ne_zero_iff_exists_multideg
                (isMonomialIdeal_edgeIdeal k K_W) (isHomogeneous_edgeIdeal k K_W) p (W.card : ℤ)]
              refine ⟨b_W, (mem_multidegFinset_iff _).mpr ?_, hnt_KW⟩
              simp [b_W, indicatorFinsupp_degree]
            have hreg_KW := TauCeti.le_polyReg_of_polyBetti_ne_zero hbetti_KW
            have hreg_add_KW := TauCeti.polyReg_quotientIdealObj_add_one
              (isHomogeneous_edgeIdeal k K_W) hKW_bot (edgeIdeal_ne_top_of_graph K_W)
            have hle_ofId : (((W.card : ℤ) - (p : ℤ) + 1 : ℤ) : WithBot ℤ) ≤
                polyReg (ofIdealObj {z : V × Fin t // z ∈ W} k
                  (K_W.edgeIdeal k) (isHomogeneous_edgeIdeal k K_W)) := by
              rw [← hreg_add_KW]
              have h1 := add_le_add_left hreg_KW (1 : WithBot ℤ)
              have hcoe : (((W.card : ℤ) - (p : ℤ) : WithBot ℤ) + (1 : WithBot ℤ)) =
                  (((W.card : ℤ) - (p : ℤ) + 1 : ℤ) : WithBot ℤ) := by
                norm_cast
              rwa [hcoe] at h1
            rw [polyReg_ofIdealObj_edgeIdeal_congr_iso eGraph.symm] at hle_ofId
            have hle_H := hle_ofId.trans
              ((polyReg_ofIdealObj_edgeIdeal_induce_le H V_W).trans
                (le_csSup hS_bdd ⟨H, ⟨a, rfl⟩, rfl⟩))
            rw [hz_sup, WithBot.coe_le_coe] at hle_H
            omega
    · have hS_ne : S_adm.Nonempty := ⟨_, ⟨admissibleGraph G t (fun _ ↦ t), ⟨fun _ ↦ t, rfl⟩, rfl⟩⟩
      refine csSup_le hS_ne ?_
      rintro _ ⟨H, ⟨a, rfl⟩, rfl⟩
      exact h_adm_le_K a
  · have hsub_K : Subsingleton (ofIdealObj (V × Fin t) k (K.edgeIdeal k)
        (isHomogeneous_edgeIdeal k K)) :=
      subsingleton_ofIdealObj_edgeIdeal_of_no_adj fun a b hab ↦ by
        rw [polarizedCoverGraph_adj] at hab
        exact hG_E ⟨s(a.1, b.1), hab.1⟩
    rw [(TauCeti.polyReg_eq_bot_iff _).mpr hsub_K]
    have hS_ne : S_adm.Nonempty := ⟨_, ⟨admissibleGraph G t (fun _ ↦ t), ⟨fun _ ↦ t, rfl⟩, rfl⟩⟩
    refine le_antisymm bot_le (csSup_le hS_ne ?_)
    rintro _ ⟨H, ⟨a, rfl⟩, rfl⟩
    have hsub_H : Subsingleton (ofIdealObj V k ((admissibleGraph G t a).edgeIdeal k)
        (isHomogeneous_edgeIdeal k (admissibleGraph G t a))) :=
      subsingleton_ofIdealObj_edgeIdeal_of_no_adj fun u w huw ↦ by
        rw [admissibleGraph_adj] at huw
        exact hG_E ⟨s(u, w), huw.1⟩
    rw [(TauCeti.polyReg_eq_bot_iff _).mpr hsub_H]

/-- Projective dimension supremum over `t`-admissible subgraphs: for any finite simple graph
`G` and `t ≥ 1`, `((polyPd (S / J(G)^{(t)})).map Nat.cast)` equals the supremum of `polyReg I(H)`
over all `t`-admissible subgraphs `H` of `G`. -/
theorem polyPd_quotientIdealObj_coverIdeal_minimalSymbolicPow_eq_sSup
    {V k : Type u} [Field k] [Finite V]
    (G : SimpleGraph V) {t : ℕ} (ht : 1 ≤ t) :
    ((polyPd (quotientIdealObj V k ((G.coverIdeal k).minimalSymbolicPow t)
        (isHomogeneous_ideal_of_isMonomialIdeal V k
          (isMonomialIdeal_coverIdeal_minimalSymbolicPow G t)))).map
        (Nat.cast : ℕ → ℤ)) =
      sSup { r : WithBot ℤ | ∃ H : SimpleGraph V, IsAdmissibleSubgraph G t H ∧
        r = polyReg (ofIdealObj V k (H.edgeIdeal k) (isHomogeneous_edgeIdeal k H)) } :=
  (polyPd_quotientIdealObj_coverIdeal_minimalSymbolicPow_eq_polyReg_polarizedCoverGraph G ht).trans
    (polyReg_ofIdealObj_edgeIdeal_polarizedCoverGraph_eq_sSup G ht)

/-- For a finite simple graph `G` with `G.edgeSet.Nonempty` and `t ≥ 1`, if the supremum of
`polyReg I(H)` over `t`-admissible subgraphs `H` of `G` equals `(d : WithBot ℤ)`, then `d ≤ |V|`
and `depth (S / J(G)^{(t)}) = |V| - d`. -/
theorem depth_quotientIdealObj_coverIdeal_minimalSymbolicPow
    {V k : Type u} [Field k] [Fintype V]
    (G : SimpleGraph V) (hE : G.edgeSet.Nonempty) {t : ℕ} (ht : 1 ≤ t) {d : ℕ}
    (hd : sSup { r : WithBot ℤ | ∃ H : SimpleGraph V, IsAdmissibleSubgraph G t H ∧
        r = polyReg (ofIdealObj V k (H.edgeIdeal k) (isHomogeneous_edgeIdeal k H)) } =
      ((d : ℤ) : WithBot ℤ)) :
    d ≤ Fintype.card V ∧
      (MvPolynomial.idealOfVars V k).depth
          (GradedModuleCat.toModuleCat.obj
            (quotientIdealObj V k ((G.coverIdeal k).minimalSymbolicPow t)
              (isHomogeneous_ideal_of_isMonomialIdeal V k
                (isMonomialIdeal_coverIdeal_minimalSymbolicPow G t)))) =
        ((Fintype.card V - d : ℕ) : ℕ∞) := by
  classical
  let I := (G.coverIdeal k).minimalSymbolicPow t
  have hI_hom := isHomogeneous_ideal_of_isMonomialIdeal V k
    (isMonomialIdeal_coverIdeal_minimalSymbolicPow G t)
  let M := quotientIdealObj V k I hI_hom
  have hItop : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : MvPolynomial V k) ∈ I := htop ▸ Submodule.mem_top
    rw [mem_coverIdeal_minimalSymbolicPow_iff] at h1
    obtain ⟨e, he⟩ := hE
    induction e using Sym2.ind with
    | _ u w =>
        have hle := h1 0 (by simp) u w he
        simp at hle
        omega
  have : Nontrivial M := Ideal.Quotient.nontrivial_iff.mpr hItop
  have hab := TauCeti.polyPd_add_depth_eq_card M
  have hpd_map := polyPd_quotientIdealObj_coverIdeal_minimalSymbolicPow_eq_sSup (k := k) G ht
  rw [hd] at hpd_map
  cases hp : polyPd M with
  | bot => rw [hp] at hpd_map; exact absurd hpd_map (by simp)
  | coe p =>
      rw [hp] at hpd_map
      have hp_eq : (p : ℤ) = (d : ℤ) := WithBot.coe_eq_coe.mp hpd_map
      have hpd_eq : p = d := by omega
      subst hpd_eq
      rw [hp] at hab
      have hab' : (p : ℕ∞) + (MvPolynomial.idealOfVars V k).depth
          (GradedModuleCat.toModuleCat.obj M) = Fintype.card V :=
        WithBot.coe_eq_coe.mp hab
      cases hdep : (MvPolynomial.idealOfVars V k).depth (GradedModuleCat.toModuleCat.obj M) with
      | top => rw [hdep, add_top] at hab'; exact absurd hab' (ENat.top_ne_natCast _)
      | coe m =>
          rw [hdep] at hab'
          have hsum : p + m = Fintype.card V := ENat.natCast_inj.mp (by norm_cast at hab' ⊢)
          exact ⟨by omega, congrArg Nat.cast (by omega)⟩

/-- The natural-number regularity supremum over `t`-admissible subgraphs of a finite graph `G` with
`G.edgeSet.Nonempty` and `t ≥ 1` embeds into `WithBot ℤ` as the full `WithBot ℤ` regularity
supremum. -/
theorem coe_sSup_polyReg_isAdmissibleSubgraph_eq
    {V k : Type u} [Field k] [Finite V]
    (G : SimpleGraph V) (hE : G.edgeSet.Nonempty) {t : ℕ} (ht : 1 ≤ t) :
    (((sSup { d : ℕ | ∃ H : SimpleGraph V, IsAdmissibleSubgraph G t H ∧
        polyReg (ofIdealObj V k (H.edgeIdeal k) (isHomogeneous_edgeIdeal k H)) =
          ((d : ℤ) : WithBot ℤ) } : ℕ) : ℤ) : WithBot ℤ) =
      sSup { r : WithBot ℤ | ∃ H : SimpleGraph V, IsAdmissibleSubgraph G t H ∧
        r = polyReg (ofIdealObj V k (H.edgeIdeal k) (isHomogeneous_edgeIdeal k H)) } := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let _ : Fintype (SimpleGraph V) := Fintype.ofFinite (SimpleGraph V)
  let f : SimpleGraph V → WithBot ℤ := fun H ↦
    polyReg (ofIdealObj V k (H.edgeIdeal k) (isHomogeneous_edgeIdeal k H))
  let F_adm : Finset (SimpleGraph V) := Finset.univ.filter (IsAdmissibleSubgraph G t)
  have hG_adm : IsAdmissibleSubgraph G t G := ⟨fun _ ↦ 0, by
    ext u w; simp only [admissibleGraph_adj, zero_add]; exact ⟨fun h ↦ ⟨h, ht⟩, fun h ↦ h.1⟩⟩
  have hG_mem : G ∈ F_adm := Finset.mem_filter.mpr ⟨Finset.mem_univ G, hG_adm⟩
  obtain ⟨H₀, hH₀_mem, hH₀_max⟩ := F_adm.exists_max_image f ⟨G, hG_mem⟩
  have hH₀_adm : IsAdmissibleSubgraph G t H₀ := (Finset.mem_filter.mp hH₀_mem).2
  let S_adm : Set (WithBot ℤ) := { r : WithBot ℤ | ∃ H, IsAdmissibleSubgraph G t H ∧ r = f H }
  have hS_bdd : BddAbove S_adm := ⟨f H₀, by
    rintro _ ⟨H, hH, rfl⟩
    exact hH₀_max H (Finset.mem_filter.mpr ⟨Finset.mem_univ H, hH⟩)⟩
  have hsSup_eq : sSup S_adm = f H₀ := le_antisymm
    (csSup_le ⟨f G, ⟨G, hG_adm, rfl⟩⟩ (by
      rintro _ ⟨H, hH, rfl⟩
      exact hH₀_max H (Finset.mem_filter.mpr ⟨Finset.mem_univ H, hH⟩)))
    (le_csSup hS_bdd ⟨H₀, hH₀_adm, rfl⟩)
  have hpd := polyPd_quotientIdealObj_coverIdeal_minimalSymbolicPow_eq_sSup (k := k) G ht
  have h2_le : ((2 : ℤ) : WithBot ℤ) ≤ f H₀ :=
    (two_le_polyReg_ofIdealObj_edgeIdeal (k := k) hE).trans
      (hH₀_max G hG_mem)
  cases hp : polyPd (quotientIdealObj V k ((G.coverIdeal k).minimalSymbolicPow t)
      (isHomogeneous_ideal_of_isMonomialIdeal V k
        (isMonomialIdeal_coverIdeal_minimalSymbolicPow G t))) with
  | bot =>
      rw [hp, hsSup_eq] at hpd
      rw [← hpd] at h2_le
      exact absurd (le_bot_iff.mp h2_le) WithBot.coe_ne_bot
  | coe p =>
      rw [hp, hsSup_eq] at hpd
      have hfH₀ : f H₀ = ((p : ℤ) : WithBot ℤ) := hpd.symm
      let S_nat : Set ℕ := { d : ℕ | ∃ H, IsAdmissibleSubgraph G t H ∧ f H = ((d : ℤ) : WithBot ℤ) }
      have hp_mem : p ∈ S_nat := ⟨H₀, hH₀_adm, hfH₀⟩
      have hp_ub : ∀ d ∈ S_nat, d ≤ p := by
        rintro d ⟨H, hH, hd⟩
        have hle : ((d : ℤ) : WithBot ℤ) ≤ ((p : ℤ) : WithBot ℤ) := by
          rw [← hd, ← hfH₀]
          exact hH₀_max H (Finset.mem_filter.mpr ⟨Finset.mem_univ H, hH⟩)
        have hle' : (d : ℤ) ≤ (p : ℤ) := WithBot.coe_le_coe.mp hle
        omega
      have hsSup_nat : sSup S_nat = p :=
        le_antisymm (csSup_le ⟨p, hp_mem⟩ hp_ub) (le_csSup ⟨p, hp_ub⟩ hp_mem)
      rw [hsSup_nat, hsSup_eq, hfH₀]

/-- The natural-number regularity supremum over `t`-admissible subgraphs of a finite graph `G`
is bounded above by `|V|`. -/
theorem sSup_polyReg_isAdmissibleSubgraph_le_card
    (k : Type u) [Field k] {V : Type u} [Fintype V]
    (G : SimpleGraph V) {t : ℕ} (ht : 1 ≤ t) :
    sSup { d : ℕ | ∃ H : SimpleGraph V, IsAdmissibleSubgraph G t H ∧
        polyReg (ofIdealObj V k (H.edgeIdeal k) (isHomogeneous_edgeIdeal k H)) =
          ((d : ℤ) : WithBot ℤ) } ≤ Fintype.card V := by
  classical
  refine csSup_le' ?_
  rintro d ⟨H, hH, hd⟩
  have hE : G.edgeSet.Nonempty := by
    by_contra hnot
    obtain ⟨a, rfl⟩ := hH
    have hsub : Subsingleton (ofIdealObj V k ((admissibleGraph G t a).edgeIdeal k)
        (isHomogeneous_edgeIdeal k (admissibleGraph G t a))) :=
      subsingleton_ofIdealObj_edgeIdeal_of_no_adj fun u w huw ↦ by
        rw [admissibleGraph_adj] at huw
        exact hnot ⟨s(u, w), huw.1⟩
    rw [(TauCeti.polyReg_eq_bot_iff _).mpr hsub] at hd
    exact WithBot.bot_ne_coe hd
  let _ : Fintype (SimpleGraph V) := Fintype.ofFinite (SimpleGraph V)
  have hS_bdd : BddAbove { r : WithBot ℤ | ∃ H' : SimpleGraph V, IsAdmissibleSubgraph G t H' ∧
      r = polyReg (ofIdealObj V k (H'.edgeIdeal k) (isHomogeneous_edgeIdeal k H')) } :=
    ((Set.finite_range fun H' : SimpleGraph V ↦
      polyReg (ofIdealObj V k (H'.edgeIdeal k) (isHomogeneous_edgeIdeal k H'))).subset
      (by rintro _ ⟨H', _, rfl⟩; exact ⟨H', rfl⟩)).bddAbove
  have hle_sSup : ((d : ℤ) : WithBot ℤ) ≤
      sSup { r : WithBot ℤ | ∃ H' : SimpleGraph V, IsAdmissibleSubgraph G t H' ∧
        r = polyReg (ofIdealObj V k (H'.edgeIdeal k) (isHomogeneous_edgeIdeal k H')) } := by
    rw [← hd]
    exact le_csSup hS_bdd ⟨H, hH, rfl⟩
  rw [← coe_sSup_polyReg_isAdmissibleSubgraph_eq (k := k) G hE ht] at hle_sSup
  have hd_le : d ≤ sSup { d : ℕ | ∃ H : SimpleGraph V, IsAdmissibleSubgraph G t H ∧
      polyReg (ofIdealObj V k (H.edgeIdeal k) (isHomogeneous_edgeIdeal k H)) =
        ((d : ℤ) : WithBot ℤ) } := by
    have := WithBot.coe_le_coe.mp hle_sSup
    omega
  exact hd_le.trans (depth_quotientIdealObj_coverIdeal_minimalSymbolicPow (k := k) G hE ht
    (coe_sSup_polyReg_isAdmissibleSubgraph_eq (k := k) G hE ht).symm).1

/-- Unconditional admissible-subgraph depth formula: for any finite simple graph `G` with
`G.edgeSet.Nonempty` and `t ≥ 1`, the depth of `S / J(G)^{(t)}` equals `|V|` minus the maximum
Castelnuovo–Mumford regularity of `I(H)` over all `t`-admissible subgraphs `H` of `G`. -/
theorem depth_quotientIdealObj_coverIdeal_minimalSymbolicPow_eq
    {V k : Type u} [Field k] [Fintype V]
    (G : SimpleGraph V) (hE : G.edgeSet.Nonempty) {t : ℕ} (ht : 1 ≤ t) :
    (MvPolynomial.idealOfVars V k).depth
        (GradedModuleCat.toModuleCat.obj
          (quotientIdealObj V k ((G.coverIdeal k).minimalSymbolicPow t)
            (isHomogeneous_ideal_of_isMonomialIdeal V k
              (isMonomialIdeal_coverIdeal_minimalSymbolicPow G t)))) =
      ((Fintype.card V -
          sSup { d : ℕ | ∃ H : SimpleGraph V, IsAdmissibleSubgraph G t H ∧
            polyReg (ofIdealObj V k (H.edgeIdeal k) (isHomogeneous_edgeIdeal k H)) =
              ((d : ℤ) : WithBot ℤ) } : ℕ) : ℕ∞) :=
  (depth_quotientIdealObj_coverIdeal_minimalSymbolicPow (k := k) G hE ht
    (coe_sSup_polyReg_isAdmissibleSubgraph_eq (k := k) G hE ht).symm).2

end AdmissibleSubgraphRegularity

end Papers.arxiv_2607_04231

end
