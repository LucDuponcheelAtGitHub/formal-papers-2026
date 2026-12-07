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
public import PaperLib.RingTheory.GradedResolution.Polarization
public import PaperLib.RingTheory.GradedResolution.PolynomialBetti
public import PaperLib.RingTheory.MvPolynomial.Polarization
public import Papers.arxiv_2607_04231.CoverSymbolicPowers
public import Papers.arxiv_2607_04231.OrderedAlternatingPaths
public import Papers.arxiv_2607_04231.TeraiIdentity

/-!
# Polarization of Symbolic Powers of Cover Ideals

This module formalizes the polarization bridge for symbolic powers of cover ideals, proved in Lean
with standard Lean axioms:

1. **Polarized cover graph (`polarizedCoverGraph G t`)**: on vertex set `V × Fin t`, `(u, i)` and
   `(v, j)` are adjacent iff `G.Adj u v ∧ i.val + j.val < t`. For `t ≥ 1`, the polarization of
   `J(G)^{(t)}` in `MvPolynomial (V × Fin t) k` coincides with
   `(polarizedCoverGraph G t).coverIdeal k`
   (`map_rename_polarizeIdeal_coverIdeal_minimalSymbolicPow`).
2. **Projective dimension / regularity bridge**: combining polarization invariance of graded
   projective dimension with Terai's identity yields
   `((polyPd (S / J(G)^{(t)})).map Nat.cast) = polyReg I(polarizedCoverGraph G t)`
   (`polyPd_quotientIdealObj_coverIdeal_minimalSymbolicPow_eq_polyReg_polarizedCoverGraph`).

## Source correspondence

Supports Section 2.4 (`[DHV]` polarization reduction) of
`Depth_Powers_Cover_Tree.tex` (`arXiv:2607.04231v1`).

## Formalization Notes

None.
-/

public section

open scoped BigOperators DirectSum

namespace Papers.arxiv_2607_04231

open CategoryTheory TauCeti

universe u

/-! ### 1. Polarized cover graph and polarization of `J(G)^{(t)}` -/

section PolarizedCoverGraph

variable {V : Type*}

/-- The polarized cover graph `G^{\mathrm{pol}}_t` on vertex set `V × Fin t`: `(u, i)` and `(v, j)`
are adjacent if and only if `G.Adj u v` and `i.val + j.val < t`. -/
@[expose] def polarizedCoverGraph (G : SimpleGraph V) (t : ℕ) : SimpleGraph (V × Fin t) where
  Adj p q := G.Adj p.1 q.1 ∧ p.2.val + q.2.val < t
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Nat.add_comm _ _ ▸ h.2⟩⟩
  loopless := ⟨fun p h ↦ G.loopless.irrefl p.1 h.1⟩

@[simp]
lemma polarizedCoverGraph_adj (G : SimpleGraph V) (t : ℕ) (p q : V × Fin t) :
    (polarizedCoverGraph G t).Adj p q ↔ G.Adj p.1 q.1 ∧ p.2.val + q.2.val < t :=
  Iff.rfl

/-- Canonical equivalence identifying `MvPolynomial.PolarVar (fun _ : V ↦ t)` with `V × Fin t`
whenever `1 ≤ t`. -/
@[expose] def polarVarFinEquiv {V : Type*} {t : ℕ} (ht : 1 ≤ t) :
    MvPolynomial.PolarVar (fun _ : V ↦ t) ≃ V × Fin t where
  toFun p := (p.1, ⟨p.2.val, by
    have h1 := p.2.isLt
    dsimp only at h1
    have h2 : max 1 t = t := Nat.max_eq_right ht
    omega⟩)
  invFun q := ⟨q.1, ⟨q.2.val, by
    have h1 := q.2.isLt
    dsimp only
    have h2 : max 1 t = t := Nat.max_eq_right ht
    omega⟩⟩
  left_inv p := by
    rcases p with ⟨v, j⟩
    rfl
  right_inv q := by
    rcases q with ⟨v, j⟩
    rfl

/-- Every minimal monomial generator of `J(G)^{(t)}` (`t ≥ 1`) has exponent at most `t` at every
vertex `v : V`. -/
theorem minimalMonomialExponents_coverIdeal_minimalSymbolicPow_le
    {k : Type*} [Field k] [Finite V] (G : SimpleGraph V) {t : ℕ} (ht : 1 ≤ t)
    {α : V →₀ ℕ}
    (hα : α ∈ MvPolynomial.minimalMonomialExponents ((G.coverIdeal k).minimalSymbolicPow t))
    (v : V) : α v ≤ t := by
  classical
  by_contra hgt
  push Not at hgt
  let α' : V →₀ ℕ := α - Finsupp.single v 1
  have hα'_le : α' ≤ α := tsub_le_self
  have hα'_mem : MvPolynomial.monomial α' (1 : k) ∈ (G.coverIdeal k).minimalSymbolicPow t := by
    rw [mem_coverIdeal_minimalSymbolicPow_iff]
    intro m hm u w hadj
    rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton] at hm
    subst hm
    have hα_mem := (MvPolynomial.mem_minimalMonomialExponents_iff.mp hα).1
    have huw : t ≤ α u + α w :=
      (mem_coverIdeal_minimalSymbolicPow_iff (k := k) (G := G) (t := t)).mp hα_mem _
        (by simp) u w hadj
    have hne : u ≠ w := G.ne_of_adj hadj
    simp only [α', Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases huv : v = u
    · subst huv
      simp only [↓reduceIte, hne]
      omega
    · by_cases hwv : v = w
      · subst hwv
        simp only [huv, ↓reduceIte]
        omega
      · simp only [huv, hwv, ↓reduceIte]
        omega
  have hle_back : α ≤ α' := (MvPolynomial.mem_minimalMonomialExponents_iff.mp hα).2 hα'_mem hα'_le
  have hv_le := hle_back v
  simp only [α', Finsupp.tsub_apply, Finsupp.single_apply, ↓reduceIte] at hv_le
  omega

/-- **Polarization of `J(G)^{(t)}`**: for any simple graph `G` and `t ≥ 1`, renaming
`MvPolynomial.polarizeIdeal k (fun _ : V ↦ t) ((G.coverIdeal k).minimalSymbolicPow t)` along
`polarVarFinEquiv ht` produces `(polarizedCoverGraph G t).coverIdeal k`. -/
theorem map_rename_polarizeIdeal_coverIdeal_minimalSymbolicPow
    {k : Type*} [Field k] [Finite V] (G : SimpleGraph V) {t : ℕ} (ht : 1 ≤ t) :
    Ideal.map (MvPolynomial.rename (polarVarFinEquiv ht)).toRingHom
        (MvPolynomial.polarizeIdeal k (fun _ : V ↦ t) ((G.coverIdeal k).minimalSymbolicPow t)) =
      (polarizedCoverGraph G t).coverIdeal k := by
  classical
  refine le_antisymm ?_ ?_
  · rw [MvPolynomial.polarizeIdeal_def, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨α, hα, rfl⟩, rfl⟩
    change MvPolynomial.rename (polarVarFinEquiv ht)
      (MvPolynomial.monomial (MvPolynomial.polarizeExponent (fun _ : V ↦ t) α) (1 : k)) ∈ _
    rw [MvPolynomial.rename_monomial, SetLike.mem_coe, SimpleGraph.mem_coverIdeal_iff]
    intro m hm p q hpq
    rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton] at hm
    subst hm
    rw [polarizedCoverGraph_adj] at hpq
    have hα_mem : MvPolynomial.monomial α (1 : k) ∈ (G.coverIdeal k).minimalSymbolicPow t := by
      have hspan := (isMonomialIdeal_coverIdeal_minimalSymbolicPow (k := k) G t).eq_span_monomial
      rw [hspan]
      exact Ideal.subset_span ⟨α, hα, rfl⟩
    have ht_le : t ≤ α p.1 + α q.1 :=
      (mem_coverIdeal_minimalSymbolicPow_iff (k := k) (G := G) (t := t)).mp hα_mem _
        (by simp) p.1 q.1 hpq.1
    have hmap_pol : ∀ (f : MvPolynomial.PolarVar (fun _ : V ↦ t) →₀ ℕ) (r : V × Fin t),
        (f.mapDomain (polarVarFinEquiv ht)) r = f ((polarVarFinEquiv ht).symm r) := by
      intro f r
      rw [Finsupp.mapDomain_apply]
      refine (Finsupp.sum_eq_single ((polarVarFinEquiv ht).symm r)
        (g := fun a m ↦ (Finsupp.single (polarVarFinEquiv ht a) m) r)
        (fun a _ ha ↦ Finsupp.single_eq_of_ne
          (fun h ↦ ha ((polarVarFinEquiv ht).symm_apply_eq.mpr h).symm))
        (fun _ ↦ by simp)).trans ?_
      simp
    by_cases hp : p.2.val < α p.1
    · left
      rw [Finset.mem_coe, Finsupp.mem_support_iff, hmap_pol]
      have hpre : (polarVarFinEquiv ht).symm p =
          ⟨p.1, ⟨p.2.val, by
            have h1 := p.2.isLt; dsimp only; have h2 := Nat.max_eq_right ht; omega⟩⟩ := rfl
      rw [hpre, MvPolynomial.polarizeExponent_apply]
      simp [hp]
    · right
      have hq : q.2.val < α q.1 := by omega
      rw [Finset.mem_coe, Finsupp.mem_support_iff, hmap_pol]
      have hpre : (polarVarFinEquiv ht).symm q =
          ⟨q.1, ⟨q.2.val, by
            have h1 := q.2.isLt; dsimp only; have h2 := Nat.max_eq_right ht; omega⟩⟩ := rfl
      rw [hpre, MvPolynomial.polarizeExponent_apply]
      simp [hq]
  · rw [(isMonomialIdeal_coverIdeal k (polarizedCoverGraph G t)).eq_span_monomial, Ideal.span_le]
    rintro _ ⟨β, hβ, rfl⟩
    have hβ_cov : ∀ p q : V × Fin t, (polarizedCoverGraph G t).Adj p q → 1 ≤ β p ∨ 1 ≤ β q := by
      intro p q hpq
      have hcov :=
        (SimpleGraph.mem_coverIdeal_iff (R := k) (G := polarizedCoverGraph G t)).mp hβ β (by simp)
      rcases hcov hpq with hp | hq
      · left
        exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
          (Finset.mem_coe.mp hp)))
      · right
        exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
          (Finset.mem_coe.mp hq)))
    let W : Finset (V × Fin t) := β.support
    let thresh : V → ℕ := fun v ↦
      (insert t ((Finset.univ.filter fun i : Fin t ↦ (v, i) ∉ W).image Fin.val)).min'
        (Finset.insert_nonempty _ _)
    have hthresh_le : ∀ v, thresh v ≤ t := fun v ↦
      Finset.min'_le _ _ (Finset.mem_insert_self _ _)
    have hthresh_mem : ∀ v, thresh v ∈
        insert t ((Finset.univ.filter fun i : Fin t ↦ (v, i) ∉ W).image Fin.val) := fun v ↦
      Finset.min'_mem _ _
    have hthresh_lt_mem : ∀ v (i : Fin t), i.val < thresh v → (v, i) ∈ W := by
      intro v i hi
      by_contra hnot
      have himg : i.val ∈
          insert t ((Finset.univ.filter fun j : Fin t ↦ (v, j) ∉ W).image Fin.val) :=
        Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr
          ⟨Finset.mem_univ i, hnot⟩, rfl⟩)
      have hle : thresh v ≤ i.val := Finset.min'_le _ _ himg
      omega
    let α : V →₀ ℕ := Finsupp.onFinset
      ((W.filter fun p : V × Fin t ↦ p.2 = ⟨0, ht⟩).image Prod.fst) thresh
      (fun v hv ↦ by
        by_contra hnot
        have hnotW : (v, ⟨0, ht⟩) ∉ W := fun hmem ↦ hnot
          (Finset.mem_image.mpr ⟨(v, ⟨0, ht⟩), Finset.mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩)
        have h0_mem : (0 : ℕ) ∈
            insert t ((Finset.univ.filter fun i : Fin t ↦ (v, i) ∉ W).image Fin.val) :=
          Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨⟨0, ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotW⟩, rfl⟩)
        have hle0 : thresh v ≤ 0 := Finset.min'_le _ _ h0_mem
        omega)
    have hα_apply : ∀ v, α v = thresh v := fun v ↦ Finsupp.onFinset_apply
    have hα_symp : MvPolynomial.monomial α (1 : k) ∈ (G.coverIdeal k).minimalSymbolicPow t := by
      rw [mem_coverIdeal_minimalSymbolicPow_iff]
      intro m hm u w hadj
      rw [MvPolynomial.support_monomial, ite_eq_right one_ne_zero, Finset.mem_singleton] at hm
      subst hm
      rw [hα_apply, hα_apply]
      by_contra hlt
      push Not at hlt
      have hu_lt : thresh u < t := by omega
      have hw_lt : thresh w < t := by omega
      rcases Finset.mem_insert.mp (hthresh_mem u) with htu | himgu
      · omega
      rcases Finset.mem_insert.mp (hthresh_mem w) with htw | himgw
      · omega
      rcases Finset.mem_image.mp himgu with ⟨iu, hiu_filt, hiu_val⟩
      rcases Finset.mem_image.mp himgw with ⟨iw, hiw_filt, hiw_val⟩
      have hiu_not : (u, iu) ∉ W := (Finset.mem_filter.mp hiu_filt).2
      have hiw_not : (w, iw) ∉ W := (Finset.mem_filter.mp hiw_filt).2
      have hadj_pol : (polarizedCoverGraph G t).Adj (u, iu) (w, iw) :=
        ⟨hadj, by dsimp; omega⟩
      rcases hβ_cov (u, iu) (w, iw) hadj_pol with h1 | h2
      · exact hiu_not (Finsupp.mem_support_iff.mpr (by omega))
      · exact hiw_not (Finsupp.mem_support_iff.mpr (by omega))
    have hγ_mem : MvPolynomial.monomial
        ((MvPolynomial.polarizeExponent (fun _ : V ↦ t) α).mapDomain (polarVarFinEquiv ht))
        (1 : k) ∈
        Ideal.map (MvPolynomial.rename (polarVarFinEquiv ht)).toRingHom
          (MvPolynomial.polarizeIdeal k (fun _ : V ↦ t)
            ((G.coverIdeal k).minimalSymbolicPow t)) := by
      rw [← MvPolynomial.rename_monomial]
      refine Ideal.mem_map_of_mem _ ?_
      rw [MvPolynomial.polarizeIdeal_def]
      exact Ideal.subset_span ⟨α, hα_symp, rfl⟩
    have hγ_le_β :
        (MvPolynomial.polarizeExponent (fun _ : V ↦ t) α).mapDomain (polarVarFinEquiv ht) ≤ β := by
      intro p
      rw [Finsupp.mapDomain_apply]
      have hsum : (Finsupp.sum (MvPolynomial.polarizeExponent (fun _ : V ↦ t) α)
            fun a m ↦ (Finsupp.single (polarVarFinEquiv ht a) m) p) =
          MvPolynomial.polarizeExponent (fun _ : V ↦ t) α ((polarVarFinEquiv ht).symm p) := by
        refine (Finsupp.sum_eq_single ((polarVarFinEquiv ht).symm p)
          (g := fun a m ↦ (Finsupp.single (polarVarFinEquiv ht a) m) p)
          (fun a _ ha ↦ Finsupp.single_eq_of_ne
            (fun h ↦ ha ((polarVarFinEquiv ht).symm_apply_eq.mpr h).symm))
          (fun _ ↦ by simp)).trans ?_
        simp
      rw [hsum, MvPolynomial.polarizeExponent_apply, hα_apply]
      split_ifs with hp_lt
      · have hpW : (polarVarFinEquiv ht) ((polarVarFinEquiv ht).symm p) ∈ W := by
          rw [(polarVarFinEquiv ht).apply_symm_apply]
          exact hthresh_lt_mem p.1 p.2 hp_lt
        exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hpW))
      · exact Nat.zero_le _
    obtain ⟨δ, hδ⟩ := exists_add_of_le hγ_le_β
    have hmul : MvPolynomial.monomial β (1 : k) =
        MvPolynomial.monomial
          ((MvPolynomial.polarizeExponent (fun _ : V ↦ t) α).mapDomain (polarVarFinEquiv ht))
          (1 : k) * MvPolynomial.monomial δ (1 : k) := by
      rw [MvPolynomial.monomial_mul_monomial, one_mul, ← hδ]
    change MvPolynomial.monomial β (1 : k) ∈ _
    rw [hmul]
    exact Ideal.mul_mem_right _ _ hγ_mem

/-- **Polarization projective dimension identity**: for any finite simple graph `G` and `t ≥ 1`,
`((polyPd (S / J(G)^{(t)})).map Nat.cast) = polyReg (I(polarizedCoverGraph G t))`. -/
theorem polyPd_quotientIdealObj_coverIdeal_minimalSymbolicPow_eq_polyReg_polarizedCoverGraph
    {V k : Type u} [Field k] [Finite V] (G : SimpleGraph V)
    {t : ℕ} (ht : 1 ≤ t) :
    ((polyPd (quotientIdealObj V k ((G.coverIdeal k).minimalSymbolicPow t)
        (isHomogeneous_ideal_of_isMonomialIdeal V k
          (isMonomialIdeal_coverIdeal_minimalSymbolicPow (k := k) G t)))).map
        (Nat.cast : ℕ → ℤ)) =
      polyReg (ofIdealObj (V × Fin t) k ((polarizedCoverGraph G t).edgeIdeal k)
        (isHomogeneous_edgeIdeal k (polarizedCoverGraph G t))) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let I := (G.coverIdeal k).minimalSymbolicPow t
  have hI : MvPolynomial.IsMonomialIdeal I :=
    isMonomialIdeal_coverIdeal_minimalSymbolicPow (k := k) G t
  have hb : ∀ α ∈ MvPolynomial.minimalMonomialExponents I, ∀ v,
      α v ≤ max 1 ((fun _ : V ↦ t) v) := by
    intro α hα v
    dsimp only
    exact (minimalMonomialExponents_coverIdeal_minimalSymbolicPow_le G ht hα v).trans
      (le_max_right 1 t)
  have hpol_pd := TauCeti.polyPd_quotientIdealObj_polarizeIdeal (k := k) (fun _ : V ↦ t) hI hb
  have hren_pd := TauCeti.polyPd_quotientIdealObj_renameEquiv (k := k) (polarVarFinEquiv ht)
    (MvPolynomial.polarizeIdeal k (fun _ : V ↦ t) I) (TauCeti.isHomogeneous_polarizeIdeal _ I)
  have hmap_eq := map_rename_polarizeIdeal_coverIdeal_minimalSymbolicPow (k := k) G ht
  have hcov_pd : polyPd (quotientIdealObj (V × Fin t) k
      (Ideal.map (MvPolynomial.rename (polarVarFinEquiv ht)).toRingHom
        (MvPolynomial.polarizeIdeal k (fun _ : V ↦ t) I))
      (TauCeti.isHomogeneous_map_rename (polarVarFinEquiv ht)
        (TauCeti.isHomogeneous_polarizeIdeal _ I))) =
      polyPd (quotientIdealObj (V × Fin t) k ((polarizedCoverGraph G t).coverIdeal k)
        (isHomogeneous_coverIdeal k (polarizedCoverGraph G t))) := by
    congr 2
  rw [← hpol_pd, ← hren_pd, hcov_pd,
    polyPd_quotientIdealObj_coverIdeal_eq_polyReg_edgeIdeal (polarizedCoverGraph G t)]

end PolarizedCoverGraph

end Papers.arxiv_2607_04231

end
