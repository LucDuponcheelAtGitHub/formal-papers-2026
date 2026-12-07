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

public import Papers.arxiv_2609_04916.SchubertMinConverse

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Projection
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing

/-!
# Classification of Minimum-Weight Schubert and Grassmann Codewords

This module completes the classification of minimum-weight codewords of Schubert codes
$C_\alpha(\ell, m)$ and Grassmann codes $C(\ell, m)$ from Section 3 (Theorem 3.4) and Section 2
(Nogin's theorem) of Muskan Khaneja and Prasant Singh, *Minimum Schubert Codewords and
Second-Minimum Grassmann Codewords* (`arXiv:2609.04916v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_04916.exists_isDecomposable_schubertEval_eq_of_minimum_weight`:
  Theorem 3.4 (`maintheorem`) for non-consecutive $\alpha$.
- `Papers.arxiv_2609_04916.exists_isSchubertDecomposable_schubertEval_eq_of_minimum_weight`:
  every minimum-weight codeword of $C_\alpha(\ell, m)$ is indexed by a Schubert
  decomposable element.
- `Papers.arxiv_2609_04916.minimum_weight_schubertEval_iff_exists_isSchubertDecomposable`,
  `Papers.arxiv_2609_04916.minimum_weight_schubertCode_iff`: settlement of Conjecture 2.2
  (`conj:1`, Ghorpade–Singh [Conj. 5.6]).
- `Papers.arxiv_2609_04916.minimumDistance_grassmannCode`,
  `Papers.arxiv_2609_04916.hammingNorm_grassmannEval_eq_min_iff_isDecomposable`,
  `Papers.arxiv_2609_04916.isDecomposable_of_hammingNorm_grassmannEval_eq_min`,
  `Papers.arxiv_2609_04916.minimum_weight_grassmannCode_iff`: Nogin's minimum distance and
  minimum-weight classification for $C(\ell, m)$.

## Source correspondence

- Section 3 (`main.tex`, lines 321–515): Theorem 3.4
  (`maintheorem`) and settlement of Conjecture 2.2 (`conj:1`), together with the consecutive /
  Grassmann case (Nogin's theorem).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_04916

open scoped BigOperators Papers.arxiv_2609_04916

section Helpers

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

private lemma coe_linearEquiv_ofEq_exteriorPower {k₁ k₂ : ℕ} (hk : k₁ = k₂) (w : ⋀[F]^k₁ V) :
    ((LinearEquiv.ofEq (⋀[F]^k₁ V) (⋀[F]^k₂ V) (congrArg (⋀[F]^· V) hk) w : ⋀[F]^k₂ V) :
      ExteriorAlgebra F V) = (w : ExteriorAlgebra F V) := by
  subst hk; rfl

private lemma isDecomposable_ofEq {k₁ k₂ : ℕ} (hk : k₁ = k₂) {w : ⋀[F]^k₁ V}
    (hw : IsDecomposable w) :
    IsDecomposable (LinearEquiv.ofEq (⋀[F]^k₁ V) (⋀[F]^k₂ V) (congrArg (⋀[F]^· V) hk) w) := by
  subst hk; exact hw

private lemma isDecomposable_map_subtype {W : Submodule F V} {k : ℕ} {g : ⋀[F]^k W}
    (hg : IsDecomposable g) : IsDecomposable (exteriorPower.map k W.subtype g) := by
  obtain ⟨c, u, hu, rfl⟩ := (isDecomposable_iff_exists_units_smul_linearIndependent g).mp hg
  rw [map_smul, exteriorPower.map_apply_ιMulti]
  exact (isDecomposable_ιMulti_of_linearIndependent (hu.map' W.subtype W.ker_subtype)).smul
    c.ne_zero

private lemma isDecomposable_wedgeVec_map_of_notMem {V' : Submodule F V} {k : ℕ} {h' : ⋀[F]^k V'}
    (hh' : IsDecomposable h') {e_last : V} (he : e_last ∉ V') :
    IsDecomposable (wedgeVec (exteriorPower.map k V'.subtype h') e_last) := by
  obtain ⟨c, w', hw', rfl⟩ := (isDecomposable_iff_exists_units_smul_linearIndependent h').mp hh'
  have hmap : exteriorPower.map k V'.subtype (exteriorPower.ιMulti F k w') =
      exteriorPower.ιMulti F k (V'.subtype ∘ w') :=
    exteriorPower.map_apply_ιMulti V'.subtype w'
  have hnot : e_last ∉ annihilatorSubspace (exteriorPower.map k V'.subtype
      (c.1 • exteriorPower.ιMulti F k w')) := fun hmem ↦ by
    rw [map_smul, annihilatorSubspace_units_smul, hmap,
      annihilatorSubspace_ιMulti (hw'.map' V'.subtype V'.ker_subtype)] at hmem
    exact he (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ (w' i).2) hmem)
  exact (isDecomposable_wedgeVec (isDecomposable_map_subtype hh') hnot).1

private lemma linearIndependent_append_of_isCompl {V₀ C : Submodule F V} (hVC : IsCompl V₀ C)
    {k₁ k₂ : ℕ} {u₁ : Fin k₁ → V₀} (hu₁ : LinearIndependent F u₁) {u₂ : Fin k₂ → C}
    (hu₂ : LinearIndependent F u₂) :
    LinearIndependent F (Fin.append (V₀.subtype ∘ u₁) (C.subtype ∘ u₂)) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  rw [Fin.sum_univ_add] at hc
  simp only [Fin.append_left, Fin.append_right] at hc
  set x := ∑ i : Fin k₁, c (Fin.castAdd k₂ i) • (u₁ i : V)
  set y := ∑ j : Fin k₂, c (Fin.natAdd k₁ j) • (u₂ j : V)
  have hxV₀ : x ∈ V₀ :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (u₁ i).2
  have hyC : y ∈ C :=
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (u₂ j).2
  have hxy : x = -y := eq_neg_of_add_eq_zero_left hc
  have hx0 : x = 0 :=
    (Submodule.mem_bot F).mp (hVC.disjoint.eq_bot ▸ ⟨hxV₀, hxy ▸ Submodule.neg_mem _ hyC⟩)
  have hy0 : y = 0 := by rw [hx0, zero_eq_neg] at hxy; exact hxy
  have h1 := Fintype.linearIndependent_iff.mp (hu₁.map' V₀.subtype V₀.ker_subtype)
    (fun i ↦ c (Fin.castAdd k₂ i)) hx0
  have h2 := Fintype.linearIndependent_iff.mp (hu₂.map' C.subtype C.ker_subtype)
    (fun j ↦ c (Fin.natAdd k₁ j)) hy0
  intro k; exact k.addCases h1 h2

private lemma exists_basis_prod_isCompl {m₀ m : ℕ} (hm₀ : m₀ ≤ m)
    (hdim : Module.finrank F V = m) (V₀ C : Submodule F V) (hVC : IsCompl V₀ C)
    (bV₀ : Module.Basis (Fin m₀) F V₀) (bC : Module.Basis (Fin (m - m₀)) F C) :
    ∃ e : Module.Basis (Fin m) F V,
      (∀ j : Fin m₀, e ⟨j.1, by omega⟩ = V₀.subtype (bV₀ j)) ∧
      (∀ r : Fin (m - m₀), e ⟨m₀ + r.1, by omega⟩ = C.subtype (bC r)) := by
  let eqv := finSumFinEquiv.trans (finCongr (by omega : m₀ + (m - m₀) = m))
  let e : Module.Basis (Fin m) F V :=
    ((bV₀.prod bC).map (Submodule.prodEquivOfIsCompl V₀ C hVC)).reindex eqv
  refine ⟨e, fun j ↦ ?_, fun r ↦ ?_⟩
  · have hinv : eqv.symm ⟨j.1, by omega⟩ = Sum.inl j := by
      rw [Equiv.symm_trans_apply]
      exact finSumFinEquiv.symm_apply_eq.mpr (by ext; simp)
    simp only [e, Module.Basis.reindex_apply, Module.Basis.map_apply, hinv,
      Module.Basis.prod_apply, Sum.elim_inl, Function.comp_apply, Submodule.prodEquivOfIsCompl]
    exact add_zero _
  · have hinv : eqv.symm ⟨m₀ + r.1, by omega⟩ = Sum.inr r := by
      rw [Equiv.symm_trans_apply]
      exact finSumFinEquiv.symm_apply_eq.mpr (by ext; simp)
    simp only [e, Module.Basis.reindex_apply, Module.Basis.map_apply, hinv,
      Module.Basis.prod_apply, Sum.elim_inr, Function.comp_apply, Submodule.prodEquivOfIsCompl]
    exact zero_add _

private lemma exists_partialFlag_top {ℓ m : ℕ} (hℓ : ℓ ≤ m)
    (b : Module.Basis (Fin m) F V) :
    Nonempty (PartialFlag F V (DimensionSeq.top ℓ m hℓ)) := by
  let α := DimensionSeq.top ℓ m hℓ
  let sub : Fin ℓ → Submodule F V := fun i ↦ Submodule.span F (b '' {j : Fin m | j.1 < α i})
  have hsub_fin : ∀ i : Fin ℓ, Module.finrank F (sub i) = α i := fun i ↦ by
    let f : Fin (α i) → Fin m := fun r ↦ ⟨r.1, lt_of_lt_of_le r.2 (α.le_m i)⟩
    have hf_inj : Function.Injective f := fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
    have hrange : Set.range (b ∘ f) = b '' {j : Fin m | j.1 < α i} := by
      ext x; simp only [Set.mem_range, Function.comp_apply, Set.mem_image, Set.mem_ofPred_eq]
      exact ⟨fun ⟨r, hr⟩ ↦ ⟨f r, r.2, hr⟩, fun ⟨j, hj, hje⟩ ↦ ⟨⟨j.1, hj⟩, hje⟩⟩
    have hsub_eq : sub i = Submodule.span F (Set.range (b ∘ f)) := by simp [sub, hrange]
    exact (LinearEquiv.ofEq _ _ hsub_eq).finrank_eq.trans
      ((finrank_span_eq_card (b.linearIndependent.comp f hf_inj)).trans (Fintype.card_fin (α i)))
  exact ⟨⟨sub, Module.Finite.of_basis b, fun i j hij ↦ Submodule.span_mono
    (Set.image_mono fun r hr ↦ lt_of_lt_of_le hr (α.strictMono.monotone hij)), hsub_fin⟩⟩

private lemma hammingNorm_grassmannEval_eq_schubertEval_top [Finite F] [DecidableEq F]
    [FiniteDimensional F V] {ℓ m : ℕ} (hℓ : ℓ ≤ m) (b : Module.Basis (Fin m) F V)
    (A : PartialFlag F V (DimensionSeq.top ℓ m hℓ)) (f : ⋀[F]^(m - ℓ) V) :
    hammingNorm (grassmannEval b hℓ f) = hammingNorm (schubertEval A b hℓ f) := by
  classical
  have hdim : Module.finrank F V = m := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have htop : schubertVariety A = Set.univ := schubertVariety_top hℓ hdim A
  rw [hammingNorm, hammingNorm, Finset.filter_congr_decidable, Finset.filter_congr_decidable]
  refine Finset.card_bij' (fun L _ ↦ ⟨L, htop ▸ Set.mem_univ L⟩) (fun L _ ↦ L.1)
    (fun L hL ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by simpa [schubertEval_apply, grassmannEval_apply] using (Finset.mem_filter.mp hL).2⟩)
    (fun L hL ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by simpa [schubertEval_apply, grassmannEval_apply] using (Finset.mem_filter.mp hL).2⟩)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private lemma lt_of_not_isConsecutive {ℓ m : ℕ} {α : DimensionSeq ℓ m}
    (hnc : ¬ α.IsConsecutive) : ℓ < m := by
  refine lt_of_le_of_ne α.le_of_dimensionSeq fun heq ↦ hnc ?_
  rw [DimensionSeq.isConsecutive_iff]; intro i j
  have h1 := α.index_add_one_le i; have h2 := α.le_sub_add_index i
  have h3 := α.index_add_one_le j; have h4 := α.le_sub_add_index j
  omega

private lemma wedgeVec_sub {k : ℕ} (f g : ⋀[F]^k V) :
    wedgeVec (f - g) = wedgeVec f - wedgeVec g := by
  ext x; simp [wedgeVec_apply]

private lemma basis_det_ne_zero {m : ℕ} (b₁ b₂ : Module.Basis (Fin m) F V) : b₁.det b₂ ≠ 0 := by
  have hmul : b₁.det b₂ * (b₂.toMatrix b₁).det = 1 := by
    rw [b₁.det_apply, ← Matrix.det_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.det_one]
  exact fun h0 ↦ zero_ne_one (by rwa [h0, zero_mul] at hmul)

private lemma evalOnBasis_eq_det_mul {ℓ m : ℕ} (b₁ b₂ : Module.Basis (Fin m) F V)
    (hℓ : ℓ ≤ m) (w : ⋀[F]^(m - ℓ) V) (P : ⋀[F]^ℓ V) :
    evalOnBasis b₁ hℓ w P = b₁.det b₂ * evalOnBasis b₂ hℓ w P := by
  set z : ⋀[F]^m V := LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) (Nat.sub_add_cancel hℓ))
    (exteriorPower.wedge F V (m - ℓ) ℓ w P)
  obtain ⟨r, hr⟩ := b₂.exists_smul_ιMulti_eq z
  rw [evalOnBasis_def, evalOnBasis_def]
  change b₁.exteriorPowerTopEquiv z = b₁.det b₂ * b₂.exteriorPowerTopEquiv z
  rw [← hr, map_smul, map_smul, b₁.exteriorPowerTopEquiv_apply_ιMulti,
    b₂.exteriorPowerTopEquiv_apply_ιMulti, b₂.det_self, smul_eq_mul, smul_eq_mul,
    mul_one, mul_comm]

private lemma evalOnBasis_map_eq_zero_of_mem_proper {ℓ m : ℕ} (b : Module.Basis (Fin m) F V)
    {V' : Submodule F V} [FiniteDimensional F V'] (hV' : Module.finrank F V' < m) (hℓ : ℓ ≤ m)
    (g₂ : ⋀[F]^(m - ℓ) V') {w : Fin ℓ → V} (hw : ∀ i : Fin ℓ, w i ∈ V') :
    evalOnBasis b hℓ (exteriorPower.map (m - ℓ) V'.subtype g₂) (exteriorPower.ιMulti F ℓ w) =
      0 := by
  let u : ⋀[F]^ℓ V' := exteriorPower.ιMulti F ℓ fun i ↦ ⟨w i, hw i⟩
  have hw_eq : exteriorPower.ιMulti F ℓ w = exteriorPower.map ℓ V'.subtype u := by
    rw [exteriorPower.map_apply_ιMulti]; rfl
  rw [evalOnBasis_eq_zero_iff, hw_eq, exteriorPower.wedge_map_apply,
    exteriorPower.eq_zero_of_finrank_lt (m - ℓ + ℓ) (by omega)
      (exteriorPower.wedge F V' (m - ℓ) ℓ g₂ u), map_zero]

private def mkGrassmannian [FiniteDimensional F V] {k : ℕ} (U : Submodule F V)
    (h : Module.finrank F U = k) : Grassmannian F k V :=
  ⟨U, inferInstance, h⟩

@[simp]
private lemma submodule_mkGrassmannian [FiniteDimensional F V] {k : ℕ} (U : Submodule F V)
    (h : Module.finrank F U = k) : (mkGrassmannian U h).submodule = U :=
  rfl

private lemma ιMulti_succ_eq_wedgeVec {ℓ : ℕ} (vL : Fin (ℓ + 1) → V) :
    exteriorPower.ιMulti F (ℓ + 1) vL =
      wedgeVec (exteriorPower.ιMulti F ℓ (vL ∘ Fin.castSucc)) (vL (Fin.last ℓ)) := by
  rw [wedgeVec_ιMulti]; congr 1; ext i; induction i using Fin.lastCases <;> simp

private lemma evalOnBasis_ofEq_wedgeVec_wedgeVec_eq_zero {ℓ m k : ℕ}
    (b : Module.Basis (Fin m) F V) (hℓ : ℓ + 1 ≤ m) (hk : k + 1 = m - (ℓ + 1))
    (w : ⋀[F]^k V) (e : V) (P' : ⋀[F]^ℓ V) :
    evalOnBasis b hℓ (LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) hk) (wedgeVec w e))
        (wedgeVec P' e) = 0 := by
  rw [evalOnBasis_eq_zero_iff_coe_mul_eq_zero, coe_linearEquiv_ofEq_exteriorPower hk,
    coe_wedgeVec_apply, coe_wedgeVec_apply, mul_assoc, ← mul_assoc (ExteriorAlgebra.ι F e),
    ExteriorAlgebra.ι_mul_eq_neg_one_pow_smul_mul P'.2 e, smul_mul_assoc,
    mul_assoc (P' : ExteriorAlgebra F V), ExteriorAlgebra.ι_sq_zero, mul_zero, smul_zero,
    mul_zero]

private lemma schubertVariety_basis_split {ℓ m : ℕ}
    {α : DimensionSeq (ℓ + 1) m} {A : PartialFlag F V α} (L : schubertVariety A)
    {B : Submodule F V} {e : V} (hBe : A.subspace (Fin.last ℓ) ≤ B ⊔ Submodule.span F {e}) :
    ∃ (vL : Fin (ℓ + 1) → V) (cL : F) (v_base : V) (lam : F),
      LinearIndependent F vL ∧ (∀ i, vL i ∈ A.subspace i) ∧ cL ≠ 0 ∧ v_base ∈ B ∧
      cL • pluckerRep L.1 =
        wedgeVec (exteriorPower.ιMulti F ℓ (vL ∘ Fin.castSucc)) v_base +
          lam • wedgeVec (exteriorPower.ιMulti F ℓ (vL ∘ Fin.castSucc)) e := by
  obtain ⟨u, huA⟩ := exists_basis_mem_of_mem_schubertVariety L.2
  have hu_li := u.linearIndependent.map' L.1.submodule.subtype L.1.submodule.ker_subtype
  let vL : Fin (ℓ + 1) → V := L.1.submodule.subtype ∘ u
  obtain ⟨cL, hcL_eq, hcL_ne⟩ := exists_smul_pluckerRep_of_mem L.1 (fun i ↦ (u i).2)
  obtain ⟨v_base, hv_base, z, hz, hv_eq⟩ := Submodule.mem_sup.mp (hBe (huA (Fin.last ℓ)))
  obtain ⟨lam, rfl⟩ := Submodule.mem_span_singleton.mp hz
  refine ⟨vL, cL, v_base, lam, hu_li, huA, hcL_ne hu_li, hv_base, ?_⟩
  rw [← hcL_eq, ιMulti_succ_eq_wedgeVec, ← hv_eq, map_add, map_smul]; rfl

end Helpers

section SubspaceRestriction

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

private lemma evalOnBasis_wedge_eq_evalOnBasis_subspace {ℓ m₀ m : ℕ}
    (hℓm₀ : ℓ ≤ m₀) (hm₀m : m₀ ≤ m) (b : Module.Basis (Fin m) F V) {V₀ C : Submodule F V}
    (bV₀ : Module.Basis (Fin m₀) F V₀) (bC : Module.Basis (Fin (m - m₀)) F C)
    (e : Module.Basis (Fin m) F V) (he_left : ∀ j : Fin m₀, e ⟨j.1, by omega⟩ = V₀.subtype (bV₀ j))
    (he_right : ∀ r : Fin (m - m₀), e ⟨m₀ + r.1, by omega⟩ = C.subtype (bC r))
    (L' : Grassmannian F ℓ V₀) :
    ∃ s : F, s ≠ 0 ∧ ∀ g₀ : ⋀[F]^(m₀ - ℓ) V₀,
      evalOnBasis b (by omega : ℓ ≤ m)
        (LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) (by omega : (m₀ - ℓ) + (m - m₀) = m - ℓ))
          (exteriorPower.wedge F V (m₀ - ℓ) (m - m₀)
            (exteriorPower.map (m₀ - ℓ) V₀.subtype g₀)
            (exteriorPower.ιMulti F (m - m₀) (C.subtype ∘ bC))))
        (pluckerRep (L'.map V₀.subtype V₀.injective_subtype)) =
      s * evalOnBasis bV₀ hℓm₀ g₀ (pluckerRep L') := by
  let L := L'.map V₀.subtype V₀.injective_subtype
  let bL' := Module.finBasisOfFinrankEq F L'.submodule L'.finrank_submodule
  have huL_li := (bL'.linearIndependent.map' L'.submodule.subtype
    L'.submodule.ker_subtype).map' V₀.subtype V₀.ker_subtype
  obtain ⟨cL, hcL_eq, hcL_ne⟩ := exists_smul_pluckerRep_of_mem L fun i ↦
    Submodule.mem_map.mpr ⟨L'.submodule.subtype (bL' i), (bL' i).2, rfl⟩
  have hcL0 : cL ≠ 0 := hcL_ne huL_li
  have hmap_plucker : exteriorPower.map ℓ V₀.subtype (pluckerRep L') = cL • pluckerRep L := by
    rw [pluckerRep_def, exteriorPower.map_apply_ιMulti]; exact hcL_eq
  let c₀ : ⋀[F]^(m - m₀) V := exteriorPower.ιMulti F (m - m₀) (C.subtype ∘ bC)
  have he_eq : exteriorPower.ιMulti F m e =
      LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) (by omega : m₀ + (m - m₀) = m))
        (exteriorPower.wedge F V m₀ (m - m₀)
          (exteriorPower.map m₀ V₀.subtype (exteriorPower.ιMulti F m₀ bV₀)) c₀) := by
    have hmap_bV₀ : exteriorPower.map m₀ V₀.subtype (exteriorPower.ιMulti F m₀ bV₀) =
        exteriorPower.ιMulti F m₀ (V₀.subtype ∘ bV₀) :=
      exteriorPower.map_apply_ιMulti V₀.subtype bV₀
    rw [hmap_bV₀, exteriorPower.wedge_ιMulti,
      exteriorPower.ofEq_ιMulti (by omega : m₀ + (m - m₀) = m)]
    congr 1; ext i; by_cases hi : i.1 < m₀
    · have hcast : Fin.cast (by omega : m₀ + (m - m₀) = m).symm i =
          Fin.castAdd (m - m₀) ⟨i.1, hi⟩ := Fin.ext rfl
      rw [Function.comp_apply, hcast, Fin.append_left, Function.comp_apply, ← he_left ⟨i.1, hi⟩]
    · have hcast : Fin.cast (by omega : m₀ + (m - m₀) = m).symm i =
          Fin.natAdd m₀ ⟨i.1 - m₀, by have := i.2; omega⟩ := Fin.ext (by dsimp; omega)
      rw [Function.comp_apply, hcast, Fin.append_right, Function.comp_apply,
        ← he_right ⟨i.1 - m₀, by have := i.2; omega⟩]
      congr 1; ext; dsimp; omega
  have hdeg_g : (m₀ - ℓ) + (m - m₀) = m - ℓ := by omega
  have hdeg_all : (m - ℓ) + ℓ = m := by omega
  have hdeg_sub : (m₀ - ℓ) + ℓ = m₀ := by omega
  have hc₀_comm :
      (c₀ : ExteriorAlgebra F V) * (exteriorPower.map ℓ V₀.subtype (pluckerRep L') :
        ExteriorAlgebra F V) =
      (-1 : F) ^ (ℓ * (m - m₀)) • ((exteriorPower.map ℓ V₀.subtype (pluckerRep L') :
        ExteriorAlgebra F V) * (c₀ : ExteriorAlgebra F V)) := by
    rw [show c₀ = exteriorPower.ιMulti F (m - m₀) (C.subtype ∘ bC) from rfl,
      pluckerRep_def, exteriorPower.map_apply_ιMulti]
    change ExteriorAlgebra.ιMulti F (m - m₀) (C.subtype ∘ bC) *
        ExteriorAlgebra.ιMulti F ℓ (V₀.subtype ∘ (L'.submodule.subtype ∘ _)) =
      (-1 : F) ^ (ℓ * (m - m₀)) •
        (ExteriorAlgebra.ιMulti F ℓ (V₀.subtype ∘ (L'.submodule.subtype ∘ _)) *
          ExteriorAlgebra.ιMulti F (m - m₀) (C.subtype ∘ bC))
    exact TauCeti.ExteriorAlgebra.ιMulti_mul_ιMulti_eq_neg_one_pow_smul _ _
  refine ⟨cL⁻¹ * (b.det e * (-1 : F) ^ (ℓ * (m - m₀))),
    mul_ne_zero (inv_ne_zero hcL0)
      (mul_ne_zero (basis_det_ne_zero b e) (pow_ne_zero _ (by norm_num))), fun g₀ ↦ ?_⟩
  let w : ⋀[F]^(m - ℓ) V := LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) hdeg_g)
    (exteriorPower.wedge F V (m₀ - ℓ) (m - m₀) (exteriorPower.map (m₀ - ℓ) V₀.subtype g₀) c₀)
  let r : F := evalOnBasis bV₀ hℓm₀ g₀ (pluckerRep L')
  let z₀ : ⋀[F]^m₀ V₀ := LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V₀) hdeg_sub)
    (exteriorPower.wedge F V₀ (m₀ - ℓ) ℓ g₀ (pluckerRep L'))
  have hz₀_eq : z₀ = r • exteriorPower.ιMulti F m₀ bV₀ := by
    obtain ⟨s, hs⟩ := bV₀.exists_smul_ιMulti_eq z₀
    suffices r = s by rw [this]; exact hs.symm
    dsimp only [r]; rw [evalOnBasis_def]
    change bV₀.exteriorPowerTopEquiv z₀ = s
    rw [← hs, map_smul, bV₀.exteriorPowerTopEquiv_apply_ιMulti, bV₀.det_self, smul_eq_mul, mul_one]
  let z : ⋀[F]^m V := LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) hdeg_all)
    (exteriorPower.wedge F V (m - ℓ) ℓ w (cL • pluckerRep L))
  have hz_eq : z = ((-1 : F) ^ (ℓ * (m - m₀)) * r) • exteriorPower.ιMulti F m e := Subtype.ext <| by
    rw [coe_linearEquiv_ofEq_exteriorPower hdeg_all, exteriorPower.coe_wedge,
      coe_linearEquiv_ofEq_exteriorPower hdeg_g, exteriorPower.coe_wedge, ← hmap_plucker,
      mul_assoc, hc₀_comm, mul_smul_comm, ← mul_assoc, ← exteriorPower.coe_wedge,
      exteriorPower.wedge_map_apply, exteriorPower.coe_map,
      ← coe_linearEquiv_ofEq_exteriorPower hdeg_sub, ← exteriorPower.coe_map V₀.subtype z₀,
      hz₀_eq, map_smul, Submodule.coe_smul, smul_mul_assoc, Submodule.coe_smul, smul_smul,
      mul_comm ((-1 : F) ^ (ℓ * (m - m₀))) r, ← exteriorPower.coe_wedge,
      ← coe_linearEquiv_ofEq_exteriorPower (by omega : m₀ + (m - m₀) = m), ← he_eq]
  have heval_e : cL * evalOnBasis e (by omega : ℓ ≤ m) w (pluckerRep L) =
      (-1 : F) ^ (ℓ * (m - m₀)) * r := by
    have h1 : evalOnBasis e (by omega : ℓ ≤ m) w (cL • pluckerRep L) =
        e.exteriorPowerTopEquiv z := by rw [evalOnBasis_def]; rfl
    rw [map_smul, smul_eq_mul] at h1
    rw [h1, hz_eq, map_smul, e.exteriorPowerTopEquiv_apply_ιMulti, e.det_self,
      smul_eq_mul, mul_one]
  rw [evalOnBasis_eq_det_mul b e (by omega : ℓ ≤ m) w (pluckerRep L)]
  calc b.det e * evalOnBasis e (by omega : ℓ ≤ m) w (pluckerRep L)
      = b.det e * (cL⁻¹ * (cL * evalOnBasis e (by omega : ℓ ≤ m) w (pluckerRep L))) := by
        rw [inv_mul_cancel_left₀ hcL0]
    _ = cL⁻¹ * (b.det e * (-1 : F) ^ (ℓ * (m - m₀))) * r := by rw [heval_e]; ring

private lemma exists_subspace_lift_eval_eq [FiniteDimensional F V] {ℓ m₀ m : ℕ}
    (hℓm₀ : ℓ ≤ m₀) (hm₀m : m₀ ≤ m) (b : Module.Basis (Fin m) F V) {V₀ C : Submodule F V}
    (bV₀ : Module.Basis (Fin m₀) F V₀) (bC : Module.Basis (Fin (m - m₀)) F C)
    (e : Module.Basis (Fin m) F V) (he_left : ∀ j : Fin m₀, e ⟨j.1, by omega⟩ = V₀.subtype (bV₀ j))
    (he_right : ∀ r : Fin (m - m₀), e ⟨m₀ + r.1, by omega⟩ = C.subtype (bC r))
    (f : ⋀[F]^(m - ℓ) V) :
    ∃ f₀ : ⋀[F]^(m₀ - ℓ) V₀, ∀ L' : Grassmannian F ℓ V₀,
      evalOnBasis b (by omega : ℓ ≤ m) f (pluckerRep (L'.map V₀.subtype V₀.injective_subtype)) =
      evalOnBasis b (by omega : ℓ ≤ m)
        (LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) (by omega : (m₀ - ℓ) + (m - m₀) = m - ℓ))
          (exteriorPower.wedge F V (m₀ - ℓ) (m - m₀)
            (exteriorPower.map (m₀ - ℓ) V₀.subtype f₀)
            (exteriorPower.ιMulti F (m - m₀) (C.subtype ∘ bC))))
        (pluckerRep (L'.map V₀.subtype V₀.injective_subtype)) := by
  classical
  let C_idx : Finset (Fin m) := Finset.univ.filter (fun j : Fin m ↦ m₀ ≤ j.1)
  let embV₀ : Fin m₀ ↪ Fin m :=
    ⟨fun j ↦ ⟨j.1, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  let embC : Fin (m - m₀) ↪ Fin m :=
    ⟨fun r ↦ ⟨m₀ + r.1, by omega⟩, fun _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega)⟩
  have hC_idx_eq : C_idx = Finset.univ.map embC := by
    ext j; simp only [C_idx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    refine ⟨fun hj ↦ ⟨⟨j.1 - m₀, by have := j.2; omega⟩, Fin.ext ?_⟩, fun ⟨r, hr⟩ ↦ ?_⟩
    · change m₀ + (j.1 - m₀) = j.1; omega
    · have hr1 := congrArg Fin.val hr
      change m₀ + r.1 = j.1 at hr1
      omega
  have hC_card : C_idx.card = m - m₀ := by
    rw [hC_idx_eq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  let liftS : Set.powersetCard (Fin m₀) (m₀ - ℓ) → Set.powersetCard (Fin m) (m - ℓ) := fun S₀ ↦
    ⟨S₀.val.map embV₀ ∪ C_idx, Set.powersetCard.mem_iff.mpr (by
      have hdisj : Disjoint (S₀.val.map embV₀) C_idx := by
        refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
        obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx1
        have h1 := (Finset.mem_filter.mp hx2).2
        have h2 : (embV₀ j).1 < m₀ := j.2
        omega
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Set.powersetCard.mem_iff.mp S₀.2,
        hC_card]; omega)⟩
  have hliftS_sub : ∀ S₀, C_idx ⊆ (liftS S₀).val := fun S₀ ↦ Finset.subset_union_right
  have hliftS_inj : Function.Injective liftS := fun S₁ S₂ h ↦ Subtype.ext <| by
    have hval := congrArg Subtype.val h
    ext j; constructor <;> intro hj
    · have hmem : embV₀ j ∈ (liftS S₂).val :=
        hval ▸ Finset.mem_union_left C_idx (Finset.mem_map.mpr ⟨j, hj, rfl⟩)
      rcases Finset.mem_union.mp hmem with hmap | hC
      · obtain ⟨k, hk, heq⟩ := Finset.mem_map.mp hmap
        rwa [embV₀.injective heq] at hk
      · have h1 := (Finset.mem_filter.mp hC).2
        have h2 : (embV₀ j).1 < m₀ := j.2
        omega
    · have hmem : embV₀ j ∈ (liftS S₁).val :=
        hval.symm ▸ Finset.mem_union_left C_idx (Finset.mem_map.mpr ⟨j, hj, rfl⟩)
      rcases Finset.mem_union.mp hmem with hmap | hC
      · obtain ⟨k, hk, heq⟩ := Finset.mem_map.mp hmap
        rwa [embV₀.injective heq] at hk
      · have h1 := (Finset.mem_filter.mp hC).2
        have h2 : (embV₀ j).1 < m₀ := j.2
        omega
  have hliftS_surj : ∀ S : Set.powersetCard (Fin m) (m - ℓ), C_idx ⊆ S.val →
      ∃ S₀, liftS S₀ = S := fun S hC ↦ by
    let S₀_val : Finset (Fin m₀) := Finset.univ.filter (fun j : Fin m₀ ↦ embV₀ j ∈ S.val)
    have hmap_eq : S₀_val.map embV₀ = S.val \ C_idx := by
      ext x; simp only [Finset.mem_map, S₀_val, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_sdiff, C_idx]
      refine ⟨fun ⟨j, hj, hx⟩ ↦ hx ▸ ⟨hj, by have h1 : (embV₀ j).1 < m₀ := j.2; omega⟩,
        fun ⟨hxS, hnot⟩ ↦ ⟨⟨x.1, by omega⟩, hxS, Fin.ext rfl⟩⟩
    have hcard₀ : S₀_val.card = m₀ - ℓ := by
      have h1 := Finset.card_sdiff_of_subset hC
      rw [← hmap_eq, Finset.card_map, Set.powersetCard.mem_iff.mp S.2, hC_card] at h1; omega
    refine ⟨⟨S₀_val, Set.powersetCard.mem_iff.mpr hcard₀⟩, Subtype.ext ?_⟩
    dsimp [liftS]; rw [hmap_eq, Finset.sdiff_union_of_subset hC]
  let c₀ : ⋀[F]^(m - m₀) V := exteriorPower.ιMulti F (m - m₀) (C.subtype ∘ bC)
  have hdeg_g : (m₀ - ℓ) + (m - m₀) = m - ℓ := by omega
  have hbasis_match : ∀ S₀ : Set.powersetCard (Fin m₀) (m₀ - ℓ),
      LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) hdeg_g)
        (exteriorPower.wedge F V (m₀ - ℓ) (m - m₀)
          (exteriorPower.map (m₀ - ℓ) V₀.subtype (bV₀.exteriorPower (m₀ - ℓ) S₀)) c₀) =
      e.exteriorPower (m - ℓ) (liftS S₀) := fun S₀ ↦ by
    let u₀ : Fin (m₀ - ℓ) ↪o Fin m₀ := Set.powersetCard.ofFinEmbEquiv.symm S₀
    let u : Fin (m - ℓ) → Fin m := Fin.append (embV₀ ∘ u₀) embC ∘ Fin.cast hdeg_g.symm
    have hu_strict : StrictMono u := by
      intro a b hab
      change (Fin.append (embV₀ ∘ u₀) embC) (Fin.cast hdeg_g.symm a) <
        (Fin.append (embV₀ ∘ u₀) embC) (Fin.cast hdeg_g.symm b)
      have hab' : Fin.cast hdeg_g.symm a < Fin.cast hdeg_g.symm b := hab
      generalize Fin.cast hdeg_g.symm a = p at hab' ⊢
      generalize Fin.cast hdeg_g.symm b = q at hab' ⊢
      induction p using Fin.addCases with
      | left p' =>
        induction q using Fin.addCases with
        | left q' =>
          simp only [Fin.append_left, Function.comp_apply]
          have hpq : p' < q' := Fin.mk_lt_mk.mpr (by
            have h1 : (Fin.castAdd (m - m₀) p').1 < (Fin.castAdd (m - m₀) q').1 := hab'
            simpa only [Fin.val_castAdd] using h1)
          exact Fin.mk_lt_mk.mpr (u₀.strictMono hpq)
        | right q' =>
          simp only [Fin.append_left, Fin.append_right, Function.comp_apply]
          have h1 : (embV₀ (u₀ p')).1 < m₀ := (u₀ p').2
          have h2 : m₀ ≤ (embC q').1 := by change m₀ ≤ m₀ + q'.1; omega
          exact Fin.mk_lt_mk.mpr (by omega)
      | right p' =>
        induction q using Fin.addCases with
        | left q' =>
          exfalso
          have h1 : (Fin.natAdd (m₀ - ℓ) p').1 < (Fin.castAdd (m - m₀) q').1 := hab'
          simp only [Fin.val_natAdd, Fin.val_castAdd] at h1
          have h2 := q'.2; omega
        | right q' =>
          simp only [Fin.append_right]
          have hpq : p'.1 < q'.1 := by
            have h1 : (Fin.natAdd (m₀ - ℓ) p').1 < (Fin.natAdd (m₀ - ℓ) q').1 := hab'
            simp only [Fin.val_natAdd] at h1
            omega
          have h1 : (embC p').1 = m₀ + p'.1 := rfl
          have h2 : (embC q').1 = m₀ + q'.1 := rfl
          exact Fin.mk_lt_mk.mpr (by omega)
    let uEmb : Fin (m - ℓ) ↪o Fin m :=
      ⟨⟨u, hu_strict.injective⟩, fun {_ _} ↦ hu_strict.le_iff_le⟩
    have hrange_u : Set.range uEmb = ((liftS S₀).val : Set (Fin m)) := by
      ext x; simp only [Set.mem_range, SetLike.mem_coe, liftS, Finset.coe_union, Set.mem_union,
        Finset.coe_map, Set.mem_image, hC_idx_eq, Finset.coe_univ, Set.image_univ]
      constructor
      · rintro ⟨a, rfl⟩
        have hu_eq : uEmb a = Fin.append (embV₀ ∘ u₀) embC (Fin.cast hdeg_g.symm a) := rfl
        rw [hu_eq]
        generalize Fin.cast hdeg_g.symm a = p
        induction p using Fin.addCases with
        | left p' =>
          simp only [Fin.append_left, Function.comp_apply]
          left; refine ⟨u₀ p', ?_, rfl⟩
          exact (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S₀ (u₀ p')).mp ⟨p', rfl⟩
        | right p' =>
          simp only [Fin.append_right]
          right; exact ⟨p', rfl⟩
      · rintro (⟨j, hj, rfl⟩ | ⟨r, rfl⟩)
        · obtain ⟨p', hp'⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S₀ j).mpr hj
          refine ⟨(Fin.castAdd (m - m₀) p').cast hdeg_g, ?_⟩
          change (Fin.append (embV₀ ∘ u₀) embC)
            (Fin.cast hdeg_g.symm ((Fin.castAdd (m - m₀) p').cast hdeg_g)) = embV₀ j
          rw [show Fin.cast hdeg_g.symm ((Fin.castAdd (m - m₀) p').cast hdeg_g) =
            Fin.castAdd (m - m₀) p' from Fin.ext rfl, Fin.append_left]
          exact congrArg embV₀ hp'
        · refine ⟨(Fin.natAdd (m₀ - ℓ) r).cast hdeg_g, ?_⟩
          change (Fin.append (embV₀ ∘ u₀) embC)
            (Fin.cast hdeg_g.symm ((Fin.natAdd (m₀ - ℓ) r).cast hdeg_g)) = embC r
          rw [show Fin.cast hdeg_g.symm ((Fin.natAdd (m₀ - ℓ) r).cast hdeg_g) =
            Fin.natAdd (m₀ - ℓ) r from Fin.ext rfl, Fin.append_right]
    have hord : Set.powersetCard.ofFinEmbEquiv.symm (liftS S₀) = uEmb := by
      refine OrderEmbedding.eq_of_range_eq ?_
      rw [hrange_u]; ext x
      exact Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem (liftS S₀) x
    have hvec1 : V₀.subtype ∘ bV₀ ∘ u₀ = e ∘ (embV₀ ∘ u₀) := by
      ext a; exact (he_left (u₀ a)).symm
    have hvec2 : C.subtype ∘ bC = e ∘ embC := by
      ext r; exact (he_right r).symm
    dsimp only [c₀]
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, exteriorPower.basis_apply,
      exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti, hvec1, hvec2,
      exteriorPower.wedge_ιMulti, exteriorPower.ofEq_ιMulti hdeg_g, hord]
    congr 1; ext i
    change (Fin.append (e ∘ embV₀ ∘ u₀) (e ∘ embC)) (Fin.cast hdeg_g.symm i) =
      e (Fin.append (embV₀ ∘ u₀) embC (Fin.cast hdeg_g.symm i))
    generalize Fin.cast hdeg_g.symm i = p
    induction p using Fin.addCases <;> simp
  let f₀ : ⋀[F]^(m₀ - ℓ) V₀ := ∑ S₀ : Set.powersetCard (Fin m₀) (m₀ - ℓ),
    ((e.exteriorPower (m - ℓ)).repr f (liftS S₀)) • bV₀.exteriorPower (m₀ - ℓ) S₀
  refine ⟨f₀, fun L' ↦ ?_⟩
  let L := L'.map V₀.subtype V₀.injective_subtype
  have hnot_sub_zero : ∀ S : Set.powersetCard (Fin m) (m - ℓ), ¬ C_idx ⊆ S.val →
      evalOnBasis b (by omega : ℓ ≤ m) (e.exteriorPower (m - ℓ) S) (pluckerRep L) = 0 := by
    intro S hnot
    obtain ⟨j₀, hj₀C, hj₀S⟩ := Finset.not_subset.mp hnot
    have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero (Fin.pos j₀).ne'
    let bL := Module.finBasisOfFinrankEq F L.submodule L.finrank_submodule
    let wL : Fin ℓ → V := L.submodule.subtype ∘ bL
    have hwL_mem : ∀ i : Fin ℓ, wL i ∈ V₀ := fun i ↦ by
      have hi : (L.submodule.subtype (bL i)) ∈ L.submodule := (bL i).2
      change L.submodule.subtype (bL i) ∈ L'.submodule.map V₀.subtype at hi
      obtain ⟨v, _, hv⟩ := hi
      change L.submodule.subtype (bL i) ∈ V₀
      rw [← hv]; exact v.2
    let V_j₀ := Submodule.span F
      (Set.range (e ∘ (Subtype.val : {j : Fin m // j ≠ j₀} → Fin m)))
    have hVj₀_fin : Module.finrank F V_j₀ = m - 1 := by
      rw [finrank_span_eq_card (e.linearIndependent.comp Subtype.val Subtype.val_injective),
        Fintype.card_subtype_compl (fun j : Fin m ↦ j = j₀),
        Fintype.card_subtype_eq j₀, Fintype.card_fin]
    have hV₀_le : V₀ ≤ V_j₀ := by
      have hV₀_span : V₀ = Submodule.span F (Set.range (V₀.subtype ∘ bV₀)) := by
        rw [Set.range_comp, ← Submodule.map_span, bV₀.span_eq, Submodule.map_top,
          Submodule.range_subtype]
      rw [hV₀_span, Submodule.span_le]
      rintro y ⟨j, rfl⟩
      have hne : embV₀ j ≠ j₀ := fun h ↦ by
        have h1 := (Finset.mem_filter.mp hj₀C).2
        have h2 : (embV₀ j).1 < m₀ := j.2
        rw [h] at h2; omega
      exact Submodule.subset_span ⟨⟨embV₀ j, hne⟩, by
        change e (embV₀ j) = V₀.subtype (bV₀ j); exact he_left j⟩
    have hw_sub : ∀ i : Fin ℓ, wL i ∈ V_j₀ := fun i ↦ hV₀_le (hwL_mem i)
    let wS : Fin (m - ℓ) → V_j₀ := fun i ↦
      let idx := (Set.powersetCard.ofFinEmbEquiv.symm S) i
      ⟨e idx, Submodule.subset_span ⟨⟨idx, fun h ↦ hj₀S (h ▸
        (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem S idx).mp ⟨i, rfl⟩)⟩, rfl⟩⟩
    have hS_eq : e.exteriorPower (m - ℓ) S =
        exteriorPower.map (m - ℓ) V_j₀.subtype (exteriorPower.ιMulti F (m - ℓ) wS) := by
      rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti]
      rfl
    have hpl : exteriorPower.ιMulti F ℓ wL = pluckerRep L := (pluckerRep_def L).symm
    rw [hS_eq, ← hpl]
    exact evalOnBasis_map_eq_zero_of_mem_proper b (by omega) (by omega) _ hw_sub
  have hsum_lift :
      LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) hdeg_g)
        (exteriorPower.wedge F V (m₀ - ℓ) (m - m₀)
          (exteriorPower.map (m₀ - ℓ) V₀.subtype f₀) c₀) =
      ∑ S₀ : Set.powersetCard (Fin m₀) (m₀ - ℓ),
        ((e.exteriorPower (m - ℓ)).repr f (liftS S₀)) • e.exteriorPower (m - ℓ) (liftS S₀) := by
    dsimp only [f₀]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
    exact Finset.sum_congr rfl fun S₀ _ ↦ by rw [hbasis_match S₀]
  have hsum_sub :
      (∑ S : Set.powersetCard (Fin m) (m - ℓ),
        if C_idx ⊆ S.val then ((e.exteriorPower (m - ℓ)).repr f S) • e.exteriorPower (m - ℓ) S
        else 0) =
      ∑ S₀ : Set.powersetCard (Fin m₀) (m₀ - ℓ),
        ((e.exteriorPower (m - ℓ)).repr f (liftS S₀)) • e.exteriorPower (m - ℓ) (liftS S₀) := by
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij' (fun S₀ _ ↦ liftS S₀)
      (fun S hS ↦ Classical.choose (hliftS_surj S (Finset.mem_filter.mp hS).2))
      (fun S₀ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hliftS_sub S₀⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun S₀ _ ↦ hliftS_inj
        (Classical.choose_spec (hliftS_surj (liftS S₀) (hliftS_sub S₀))))
      (fun S hS ↦ Classical.choose_spec (hliftS_surj S (Finset.mem_filter.mp hS).2))
      (fun _ _ ↦ rfl)
  rw [hsum_lift, ← hsum_sub]
  conv_lhs => rw [← (e.exteriorPower (m - ℓ)).sum_repr f]
  simp only [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  split_ifs with hC
  · rfl
  · rw [map_smul, LinearMap.smul_apply, hnot_sub_zero S hC, smul_zero, map_zero,
      LinearMap.zero_apply]

end SubspaceRestriction

section MainInduction

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private lemma exists_isDecomposable_schubertEval_eq_of_min_aux :
    ∀ s : ℕ, ∀ {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
      {ℓ m : ℕ}, m + ℓ = s → ℓ ≤ m → ∀ {α : DimensionSeq ℓ m}
      (A : PartialFlag F V α) (b : Module.Basis (Fin m) F V)
      {f : ⋀[F]^(m - ℓ) V},
      hammingNorm (schubertEval A b α.le_of_dimensionSeq f) = Fintype.card F ^ α.delta →
      ∃ h : ⋀[F]^(m - ℓ) V, IsDecomposable h ∧
        schubertEval A b α.le_of_dimensionSeq f = schubertEval A b α.le_of_dimensionSeq h := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro V _ _ _ ℓ m hs hℓ α A b f hmin
    have hdimV : Module.finrank F V = m := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
    have hne : schubertEval A b α.le_of_dimensionSeq f ≠ 0 := by
      rw [← hammingNorm_ne_zero_iff, hmin]; exact pow_ne_zero _ Fintype.card_pos.ne'
    have hf_ne : f ≠ 0 := fun h0 ↦ hne (by simp [h0])
    by_cases hℓ_eq : ℓ = m
    · have hdeg0 : m - ℓ = 0 := by omega
      let f' : ⋀[F]^0 V := LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) hdeg0) f
      have hf'_ne : f' ≠ 0 := fun h0 ↦ hf_ne (Subtype.coe_injective (by
        have h0' := congrArg (fun x : ⋀[F]^0 V ↦ (x : ExteriorAlgebra F V)) h0
        simpa [f', coe_linearEquiv_ofEq_exteriorPower] using h0'))
      have h_back :
          LinearEquiv.ofEq (⋀[F]^0 V) (⋀[F]^(m - ℓ) V) (congrArg (⋀[F]^· V) hdeg0.symm) f' = f :=
        Subtype.ext (by
          dsimp only [f']
          rw [coe_linearEquiv_ofEq_exteriorPower hdeg0.symm,
            coe_linearEquiv_ofEq_exteriorPower hdeg0])
      exact ⟨f, h_back ▸ isDecomposable_ofEq hdeg0.symm (isDecomposable_of_degree_zero hf'_ne), rfl⟩
    have hℓm : ℓ < m := lt_of_le_of_ne hℓ hℓ_eq
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ_pos
    · exact ⟨f, isDecomposable_of_eq_finrank (by omega) hf_ne, rfl⟩
    · by_cases hm_eq : m = ℓ + 1
      · have hdeg1 : m - ℓ = 1 := by omega
        let f' : ⋀[F]^1 V := LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) hdeg1) f
        have hf'_ne : f' ≠ 0 := fun h0 ↦ hf_ne ((LinearEquiv.ofEq _ _ _).injective
          (h0.trans (map_zero _).symm))
        have hf'_dec : IsDecomposable f' := isDecomposable_of_degree_one hf'_ne
        have h_back :
            LinearEquiv.ofEq (⋀[F]^1 V) (⋀[F]^(m - ℓ) V) (congrArg (⋀[F]^· V) hdeg1.symm) f' =
              f :=
          Subtype.ext (by
            dsimp only [f']
            rw [coe_linearEquiv_ofEq_exteriorPower hdeg1.symm,
              coe_linearEquiv_ofEq_exteriorPower hdeg1])
        exact ⟨f, h_back ▸ isDecomposable_ofEq hdeg1.symm hf'_dec, rfl⟩
      · obtain ⟨ℓ', rfl⟩ : ∃ ℓ', ℓ = ℓ' + 1 := ⟨ℓ - 1, (Nat.sub_add_cancel hℓ_pos).symm⟩
        rcases Nat.eq_zero_or_pos ℓ' with rfl | hℓ'_pos
        · exact ⟨f, isDecomposable_of_succ_eq_finrank (by omega) hf_ne, rfl⟩
        · have hℓ'_le : ℓ' ≤ m := by omega
          have hℓm' : ℓ' + 1 < m := hℓm
          have hℓm2 : ℓ' + 1 + 1 < m := by omega
          obtain ⟨hall_min, hcases, _⟩ :=
            minimum_weight_schubertEval_properties hℓ'_pos A b hℓ'_le hmin
          rcases hcases with ⟨ht1, _⟩ | ⟨htt', ht2, hstep⟩
          · have hE_lt : schubertKernelSubspace A b hℓ'_le f < A.subspace (Fin.last ℓ') :=
              lt_of_le_of_ne (schubertKernelSubspace_le_last A b hℓ'_le f) fun heq ↦ by
                have hcd := schubertCodimE_def A b hℓ'_le f
                rw [heq, Nat.sub_self, ht1] at hcd
                exact one_ne_zero hcd
            obtain ⟨v₀, hv₀A, hv₀E⟩ := IsConcreteLE.not_le_iff_exists.mp (not_le_of_gt hE_lt)
            let x₀ : A.subspace (Fin.last ℓ') := ⟨v₀, hv₀A⟩
            have hx₀ : x₀ ∈ schubertActiveFinset A b hℓ'_le f :=
              (mem_schubertActiveFinset_iff A b hℓ'_le f x₀).mpr hv₀E
            obtain ⟨g, hg_dec, hg_eval⟩ := ih (m + ℓ') (by omega) rfl (by omega : ℓ' ≤ m)
              (partialFlagTruncate A) b (hall_min x₀ hx₀)
            exact exists_isDecomposable_of_minimum_weight_of_codimE_eq_one hℓ'_pos hℓm' A b
              hℓ'_le hmin ht1 hx₀ hg_dec hg_eval
          · by_cases hconsec : α.IsConsecutive
            · set m₀ := α (Fin.last ℓ')
              set V₀ := A.subspace (Fin.last ℓ')
              have hℓm₀ : ℓ' + 1 ≤ m₀ := α.index_add_one_le (Fin.last ℓ')
              have hm₀_le : m₀ ≤ m := α.le_m (Fin.last ℓ')
              rcases lt_or_eq_of_le hm₀_le with hm₀_lt | hm₀_eq
              · have hV₀_dim : Module.finrank F V₀ = m₀ := A.finrank_subspace (Fin.last ℓ')
                let bV₀ : Module.Basis (Fin m₀) F V₀ :=
                  Module.finBasisOfFinrankEq F V₀ hV₀_dim
                obtain ⟨C, hV₀C⟩ := Submodule.exists_isCompl V₀
                have hC_dim : Module.finrank F C = m - m₀ := by
                  have hmod := Submodule.finrank_sup_add_finrank_inf_eq V₀ C
                  rw [hV₀C.sup_eq_top, hV₀C.inf_eq_bot, finrank_top, finrank_bot, add_zero,
                    hdimV, hV₀_dim] at hmod
                  omega
                let bC : Module.Basis (Fin (m - m₀)) F C :=
                  Module.finBasisOfFinrankEq F C hC_dim
                obtain ⟨e, he_left, he_right⟩ :=
                  exists_basis_prod_isCompl hm₀_lt.le hdimV V₀ C hV₀C bV₀ bC
                obtain ⟨f₀, hf₀_eval⟩ := exists_subspace_lift_eval_eq hℓm₀ hm₀_lt.le b
                  bV₀ bC e he_left he_right f
                let c₀ : ⋀[F]^(m - m₀) V := exteriorPower.ιMulti F (m - m₀) (C.subtype ∘ bC)
                have hdeg_g : (m₀ - (ℓ' + 1)) + (m - m₀) = m - (ℓ' + 1) := by omega
                have hne_iff : ∀ L' : Grassmannian F (ℓ' + 1) V₀,
                    evalOnBasis b α.le_of_dimensionSeq f
                      (pluckerRep (L'.map V₀.subtype V₀.injective_subtype)) ≠ 0 ↔
                    evalOnBasis bV₀ hℓm₀ f₀ (pluckerRep L') ≠ 0 := fun L' ↦ by
                  obtain ⟨s₀, hs₀, hL'⟩ := evalOnBasis_wedge_eq_evalOnBasis_subspace hℓm₀ hm₀_lt.le
                    b bV₀ bC e he_left he_right L'
                  rw [hf₀_eval L', hL' f₀, mul_ne_zero_iff, and_iff_right hs₀]
                have hwt_eq : hammingNorm (schubertEval A b α.le_of_dimensionSeq f) =
                    hammingNorm (grassmannEval bV₀ hℓm₀ f₀) := by
                  classical
                  have : Finite V := Module.finite_of_finite F; cases nonempty_fintype V
                  have : Finite V₀ := Module.finite_of_finite F; cases nonempty_fintype V₀
                  rw [hammingNorm, hammingNorm, Finset.filter_congr_decidable,
                    Finset.filter_congr_decidable]
                  refine Finset.card_bij'
                    (fun M _ ↦ mkGrassmannian (M.1.submodule.comap V₀.subtype)
                      ((Submodule.comapSubtypeEquivOfLe
                        ((mem_schubertVariety_iff_le_last_of_isConsecutive hconsec
                          (by omega) A M.1).mp M.2)).finrank_eq.trans M.1.finrank_submodule))
                    (fun L' _ ↦ ⟨L'.map V₀.subtype V₀.injective_subtype,
                      (mem_schubertVariety_iff_le_last_of_isConsecutive hconsec
                        (by omega) A _).mpr (by
                          rw [Grassmannian.map_submodule]; exact Submodule.map_subtype_le _ _)⟩)
                    ?_ ?_ ?_ ?_
                  · intro M hM
                    have hM_le : M.1.submodule ≤ V₀ :=
                      (mem_schubertVariety_iff_le_last_of_isConsecutive hconsec
                        (by omega) A M.1).mp M.2
                    let L' := mkGrassmannian (M.1.submodule.comap V₀.subtype)
                      ((Submodule.comapSubtypeEquivOfLe hM_le).finrank_eq.trans
                        M.1.finrank_submodule)
                    have hL'_map : L'.map V₀.subtype V₀.injective_subtype = M.1 :=
                      Grassmannian.ext (by
                        rw [Grassmannian.map_submodule, submodule_mkGrassmannian,
                          Submodule.map_comap_subtype, inf_of_le_right hM_le])
                    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                    change grassmannEval bV₀ hℓm₀ f₀ L' ≠ 0
                    rw [grassmannEval_apply, ← hne_iff L', hL'_map]
                    simpa [schubertEval_apply] using (Finset.mem_filter.mp hM).2
                  · intro L' hL'
                    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                    rw [schubertEval_apply]
                    change evalOnBasis b α.le_of_dimensionSeq f
                      (pluckerRep (L'.map V₀.subtype V₀.injective_subtype)) ≠ 0
                    rw [hne_iff L']
                    simpa [grassmannEval_apply] using (Finset.mem_filter.mp hL').2
                  · intro M _
                    have hM_le : M.1.submodule ≤ V₀ :=
                      (mem_schubertVariety_iff_le_last_of_isConsecutive hconsec
                        (by omega) A M.1).mp M.2
                    refine Subtype.ext (Grassmannian.ext ?_)
                    dsimp only
                    rw [Grassmannian.map_submodule, submodule_mkGrassmannian,
                      Submodule.map_comap_subtype, inf_of_le_right hM_le]
                  · intro L' _
                    refine Grassmannian.ext ?_
                    rw [submodule_mkGrassmannian, Grassmannian.map_submodule]
                    exact Submodule.comap_map_eq_of_injective V₀.injective_subtype _
                have hdelta_eq : α.delta = (ℓ' + 1) * (m₀ - (ℓ' + 1)) := by
                  rw [α.delta_def]
                  have hterm : ∀ i : Fin (ℓ' + 1), α i - (i.1 + 1) = m₀ - (ℓ' + 1) := fun i ↦ by
                    have hsub := (DimensionSeq.isConsecutive_iff_sub_index_eq α).mp hconsec i
                      (Fin.last ℓ')
                    simpa [m₀] using hsub
                  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_fin,
                    smul_eq_mul]
                rcases eq_or_lt_of_le hℓm₀ with hm₀_eq' | hℓm₀_lt
                · have hdeg0 : m₀ - (ℓ' + 1) = 0 := by omega
                  let f₀' : ⋀[F]^0 V₀ := LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V₀) hdeg0) f₀
                  let c : F := exteriorPower.zeroEquiv F V₀ f₀'
                  have hc0 : c ≠ 0 := fun hc0 ↦ by
                    have hf₀'0 : f₀' = 0 := (exteriorPower.zeroEquiv F V₀).injective
                      (hc0.trans (map_zero _).symm)
                    have hf₀0 : f₀ = 0 := (LinearEquiv.ofEq _ _ _).injective
                      (hf₀'0.trans (map_zero _).symm)
                    have hwt0 : hammingNorm (grassmannEval bV₀ hℓm₀ f₀) = 0 := by simp [hf₀0]
                    rw [← hwt_eq, hmin] at hwt0
                    exact pow_ne_zero _ Fintype.card_pos.ne' hwt0
                  have hf₀'_eq : f₀' = c • exteriorPower.ιMulti F 0 Fin.elim0 := by
                    apply (exteriorPower.zeroEquiv F V₀).injective
                    rw [map_smul, smul_eq_mul, exteriorPower.zeroEquiv_ιMulti, mul_one]
                  have hdeg_c₀ : m - m₀ = m - (ℓ' + 1) := by omega
                  let h : ⋀[F]^(m - (ℓ' + 1)) V :=
                    LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) hdeg_c₀) (c • c₀)
                  have hc₀_dec : IsDecomposable c₀ := isDecomposable_ιMulti_of_linearIndependent
                    (bC.linearIndependent.map' C.subtype C.ker_subtype)
                  have hh_dec : IsDecomposable h :=
                    isDecomposable_ofEq hdeg_c₀ (hc₀_dec.smul hc0)
                  have hh_eq :
                      LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) hdeg_g)
                        (exteriorPower.wedge F V (m₀ - (ℓ' + 1)) (m - m₀)
                          (exteriorPower.map (m₀ - (ℓ' + 1)) V₀.subtype f₀) c₀) = h := by
                    apply Subtype.ext
                    rw [coe_linearEquiv_ofEq_exteriorPower hdeg_g, exteriorPower.coe_wedge,
                      coe_linearEquiv_ofEq_exteriorPower hdeg_c₀, Submodule.coe_smul]
                    have hmap_f₀ : (exteriorPower.map (m₀ - (ℓ' + 1)) V₀.subtype f₀ :
                        ExteriorAlgebra F V) = c • (1 : ExteriorAlgebra F V) := by
                      have hf₀_back : f₀ =
                          LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V₀) hdeg0.symm) f₀' :=
                        Subtype.ext (by
                          dsimp only [f₀']
                          rw [coe_linearEquiv_ofEq_exteriorPower hdeg0.symm,
                            coe_linearEquiv_ofEq_exteriorPower hdeg0])
                      rw [hf₀_back, exteriorPower.coe_map,
                        coe_linearEquiv_ofEq_exteriorPower hdeg0.symm, hf₀'_eq,
                        Submodule.coe_smul, map_smul, exteriorPower.ιMulti_apply_coe,
                        ExteriorAlgebra.ιMulti_zero_apply, map_one]
                    rw [hmap_f₀, smul_mul_assoc, one_mul]
                  refine ⟨h, hh_dec, ?_⟩
                  ext M; rw [schubertEval_apply, schubertEval_apply]
                  have hM_le : M.1.submodule ≤ V₀ :=
                    (mem_schubertVariety_iff_le_last_of_isConsecutive hconsec
                      (by omega) A M.1).mp M.2
                  let L' := mkGrassmannian (M.1.submodule.comap V₀.subtype)
                    ((Submodule.comapSubtypeEquivOfLe hM_le).finrank_eq.trans M.1.finrank_submodule)
                  have hL'_map : L'.map V₀.subtype V₀.injective_subtype = M.1 :=
                    Grassmannian.ext (by
                      rw [Grassmannian.map_submodule, submodule_mkGrassmannian,
                        Submodule.map_comap_subtype, inf_of_le_right hM_le])
                  rw [← hL'_map, hf₀_eval L', hh_eq]
                · obtain ⟨A₀⟩ := exists_partialFlag_top hℓm₀ bV₀
                  have hmin_f₀ : hammingNorm (schubertEval A₀ bV₀ hℓm₀ f₀) =
                      Fintype.card F ^ (DimensionSeq.top (ℓ' + 1) m₀ hℓm₀).delta := by
                    rw [← hammingNorm_grassmannEval_eq_schubertEval_top hℓm₀ bV₀ A₀ f₀,
                      ← hwt_eq, hmin, hdelta_eq, DimensionSeq.delta_top]
                  obtain ⟨h₀, hh₀_dec, hh₀_eval⟩ := ih (m₀ + (ℓ' + 1)) (by omega) rfl hℓm₀
                    A₀ bV₀ hmin_f₀
                  have hh₀_pt : ∀ L' : Grassmannian F (ℓ' + 1) V₀,
                      evalOnBasis bV₀ hℓm₀ f₀ (pluckerRep L') =
                        evalOnBasis bV₀ hℓm₀ h₀ (pluckerRep L') := fun L' ↦ by
                    have htop₀ := schubertVariety_top hℓm₀ hV₀_dim A₀
                    have hmem : L' ∈ schubertVariety A₀ := htop₀ ▸ Set.mem_univ L'
                    simpa [schubertEval_apply] using congr_fun hh₀_eval ⟨L', hmem⟩
                  obtain ⟨w₀, hw₀_li, rfl⟩ :=
                    (isDecomposable_iff_exists_linearIndependent_of_one_le (by omega) h₀).mp
                      hh₀_dec
                  let h : ⋀[F]^(m - (ℓ' + 1)) V :=
                    LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) hdeg_g)
                      (exteriorPower.wedge F V (m₀ - (ℓ' + 1)) (m - m₀)
                        (exteriorPower.map (m₀ - (ℓ' + 1)) V₀.subtype
                          (exteriorPower.ιMulti F (m₀ - (ℓ' + 1)) w₀)) c₀)
                  have hh_eq_ι : h = LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) hdeg_g)
                      (exteriorPower.ιMulti F ((m₀ - (ℓ' + 1)) + (m - m₀))
                        (Fin.append (V₀.subtype ∘ w₀) (C.subtype ∘ bC))) := by
                    dsimp only [h, c₀]
                    rw [exteriorPower.map_apply_ιMulti, exteriorPower.wedge_ιMulti]
                  have hh_dec : IsDecomposable h := by
                    rw [hh_eq_ι]
                    exact isDecomposable_ofEq hdeg_g (isDecomposable_ιMulti_of_linearIndependent
                      (linearIndependent_append_of_isCompl hV₀C hw₀_li bC.linearIndependent))
                  refine ⟨h, hh_dec, ?_⟩
                  ext M; rw [schubertEval_apply, schubertEval_apply]
                  have hM_le : M.1.submodule ≤ V₀ :=
                    (mem_schubertVariety_iff_le_last_of_isConsecutive hconsec
                      (by omega) A M.1).mp M.2
                  let L' := mkGrassmannian (M.1.submodule.comap V₀.subtype)
                    ((Submodule.comapSubtypeEquivOfLe hM_le).finrank_eq.trans M.1.finrank_submodule)
                  have hL'_map : L'.map V₀.subtype V₀.injective_subtype = M.1 :=
                    Grassmannian.ext (by
                      rw [Grassmannian.map_submodule, submodule_mkGrassmannian,
                        Submodule.map_comap_subtype, inf_of_le_right hM_le])
                  obtain ⟨s₀, _, hL'⟩ := evalOnBasis_wedge_eq_evalOnBasis_subspace hℓm₀ hm₀_lt.le
                    b bV₀ bC e he_left he_right L'
                  rw [← hL'_map, hf₀_eval L', hL' f₀, hh₀_pt L', ← hL' _]
              · obtain ⟨e_last, V', f₁, he_E, he_last, he_not_penult, hAV', he_not_V', hinfV',
                    hsupV', hdimV', heq_eval⟩ :=
                  exists_wedge_eq_of_minimum_weight_of_two_le_codimE hℓ'_pos hℓm' A b hℓ'_le
                    hmin ht2
                have hpen_eq : α ⟨ℓ' - 1, by omega⟩ = m - 1 := by
                  have := α.index_add_one_le ⟨ℓ' - 1, by omega⟩; omega
                have hV'_eq : V' = A.subspace ⟨ℓ' - 1, by omega⟩ :=
                  (Submodule.eq_of_le_of_finrank_eq hAV'
                    (by rw [A.finrank_subspace, hpen_eq, hdimV'])).symm
                have hm₀_val : α (Fin.last ℓ') = m := hm₀_eq
                have hα_top : ∀ i : Fin (ℓ' + 1), α i = m - (ℓ' + 1) + (i.1 + 1) := fun i ↦ by
                  have h1 := (DimensionSeq.isConsecutive_iff α).mp hconsec i (Fin.last ℓ')
                  rw [hm₀_val] at h1
                  have hi := α.index_add_one_le i
                  dsimp at h1; omega
                set t := schubertCodimE A b hℓ'_le f
                have ht_ge_l : ℓ' + 1 ≤ t := by
                  by_contra hlt
                  have ht_lt : t < ℓ' + 1 := lt_of_not_ge hlt
                  have hsub_E := flagSubspaceOrBot_le_schubertKernelSubspace A b hℓ'_le f
                    (le_rfl : t ≤ t)
                  rw [flagSubspaceOrBot_of_mem A (by omega) (by omega)] at hsub_E
                  let mIdx : Fin (ℓ' + 1) := ⟨ℓ' + 1 - t - 1, by omega⟩
                  have hE_fin : Module.finrank F (schubertKernelSubspace A b hℓ'_le f) =
                      m - t := by
                    have hcd := schubertCodimE_def A b hℓ'_le f
                    have hle := Submodule.finrank_mono (schubertKernelSubspace_le_last A b hℓ'_le f)
                    rw [A.finrank_subspace, hm₀_val] at hcd hle
                    change t = m - Module.finrank F (schubertKernelSubspace A b hℓ'_le f) at hcd
                    omega
                  have hmIdx_fin : Module.finrank F (A.subspace mIdx) = m - t := by
                    rw [A.finrank_subspace, hα_top mIdx]; dsimp [mIdx]; omega
                  have hE_eq : A.subspace mIdx = schubertKernelSubspace A b hℓ'_le f :=
                    Submodule.eq_of_le_of_finrank_eq hsub_E (by rw [hmIdx_fin, hE_fin])
                  have hmIdx_le : mIdx ≤ ⟨ℓ' - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
                  exact he_not_penult (A.mono hmIdx_le (hE_eq ▸ he_E))
                let b' : Module.Basis (Fin (m - 1)) F V' :=
                  Module.finBasisOfFinrankEq F V' hdimV'
                have hℓm_sub : ℓ' + 1 ≤ m - 1 := by omega
                have hf₁_ne : grassmannEval b' hℓm_sub f₁ ≠ 0 := fun h0 ↦ by
                  have hf₁0 : f₁ = 0 :=
                    grassmannEval_injective b' hℓm_sub (h0.trans (map_zero _).symm)
                  have hfz : schubertEval A b α.le_of_dimensionSeq f = 0 := by
                    rw [heq_eval, hf₁0]; simp
                  exact hne hfz
                obtain ⟨A''⟩ := exists_partialFlag_top hℓm_sub b'
                have hwt_f₁_ge : Fintype.card F ^ ((ℓ' + 1) * (m - 1 - (ℓ' + 1))) ≤
                    hammingNorm (grassmannEval b' hℓm_sub f₁) := by
                  rw [hammingNorm_grassmannEval_eq_schubertEval_top hℓm_sub b' A'' f₁,
                    ← DimensionSeq.delta_top (ℓ' + 1) (m - 1) hℓm_sub]
                  refine minimumDistance_schubertCode A'' b' hℓm_sub
                    (by rw [schubertCode_def]; exact LinearMap.mem_range_self _ _) ?_
                  intro h0; apply hf₁_ne; ext L'
                  have hmem := (schubertVariety_top hℓm_sub hdimV' A'').symm ▸ Set.mem_univ L'
                  simpa [grassmannEval_apply, schubertEval_apply] using congr_fun h0 ⟨L', hmem⟩
                have hwt_f₁_le : hammingNorm (grassmannEval b' hℓm_sub f₁) ≤
                    Fintype.card F ^ (α.delta - t) := by
                  classical
                  have : Finite V := Module.finite_of_finite F; cases nonempty_fintype V
                  have : Finite V' := Module.finite_of_finite F; cases nonempty_fintype V'
                  have hθ₂ := card_schubertSupport_le_penultimate_of_minimum_weight hℓ'_pos A b
                    hℓ'_le hmin ht2
                  have hcard_supp : hammingNorm (grassmannEval b' hℓm_sub f₁) =
                      Fintype.card (grassmannSupport b' hℓm_sub f₁) := by
                    rw [hammingNorm, Finset.filter_congr_decidable, ← Finset.card_univ]
                    refine Finset.card_bij'
                      (fun L' hL' ↦ ⟨L', (mem_grassmannSupport_iff b' hℓm_sub f₁ L').mpr (by
                        simpa [grassmannEval_apply] using (Finset.mem_filter.mp hL').2)⟩)
                      (fun L' _ ↦ L'.1)
                      (fun _ _ ↦ Finset.mem_univ _)
                      (fun L' _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                        simpa [grassmannEval_apply] using
                          (mem_grassmannSupport_iff b' hℓm_sub f₁ L'.1).mp L'.2⟩)
                      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
                  let inj : grassmannSupport b' hℓm_sub f₁ →
                      {L : schubertSupport A b α.le_of_dimensionSeq f //
                        L.1.submodule ≤ A.subspace ⟨ℓ' - 1, by omega⟩} := fun L' ↦ by
                    let L := L'.1.map V'.subtype V'.injective_subtype
                    have hL_le : L.submodule ≤ A.subspace ⟨ℓ' - 1, by omega⟩ := by
                      rw [Grassmannian.map_submodule, ← hV'_eq]; exact Submodule.map_subtype_le _ _
                    have hL_schub : L ∈ schubertVariety A :=
                      (mem_schubertVariety_iff_le_last_of_isConsecutive hconsec (by omega) A L).mpr
                        (hL_le.trans (A.mono (Fin.le_last _)))
                    have hL_eval : evalOnBasis b α.le_of_dimensionSeq f (pluckerRep L) ≠ 0 := by
                      have h1 := congr_fun heq_eval ⟨L, hL_schub⟩
                      rw [schubertEval_apply, schubertEval_apply] at h1
                      have hsupp := (mem_grassmannSupport_iff b' hℓm_sub f₁ L'.1).mp L'.2
                      rw [grassmannEval_apply] at hsupp
                      simpa [h1] using
                        (evalOnBasis_wedgeVec_map_pluckerRep_ne_zero_iff hℓm' b b' hsupV' f₁
                          L'.1).mpr hsupp
                    exact ⟨⟨L, (mem_schubertSupport_iff A b α.le_of_dimensionSeq f L).mpr
                      ⟨hL_schub, hL_eval⟩⟩, hL_le⟩
                  rw [hcard_supp, ← hθ₂, Nat.card_eq_fintype_card]
                  exact Fintype.card_le_of_injective inj fun _ _ h ↦ Subtype.ext
                    (Grassmannian.map_injective V'.subtype V'.injective_subtype
                      (congrArg (fun z ↦ z.1.1) h))
                have hdelta_top : α.delta = (ℓ' + 1) * (m - (ℓ' + 1)) := by
                  rw [α.delta_def]
                  have hterm : ∀ i : Fin (ℓ' + 1), α i - (i.1 + 1) = m - (ℓ' + 1) := fun i ↦ by
                    rw [hα_top i]; omega
                  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_fin,
                    smul_eq_mul]
                have hexp_le : (ℓ' + 1) * (m - 1 - (ℓ' + 1)) ≤ α.delta - t :=
                  (Nat.pow_le_pow_iff_right (Fintype.one_lt_card : 1 < Fintype.card F)).mp
                    (hwt_f₁_ge.trans hwt_f₁_le)
                have hmul_sub : (ℓ' + 1) * (m - 1 - (ℓ' + 1)) + (ℓ' + 1) =
                    (ℓ' + 1) * (m - (ℓ' + 1)) := by
                  rw [← mul_add_one, show m - 1 - (ℓ' + 1) + 1 = m - (ℓ' + 1) by omega]
                have hpos_prod : 1 ≤ (ℓ' + 1) * (m - 1 - (ℓ' + 1)) :=
                  Nat.mul_pos (Nat.succ_pos _) (by omega)
                have ht_le_delta : t ≤ α.delta := by
                  by_contra hgt
                  have hsub0 : α.delta - t = 0 := Nat.sub_eq_zero_of_le (by omega)
                  omega
                have ht_eq : t = ℓ' + 1 := by omega
                have hmin_f₁ : hammingNorm (schubertEval A'' b' hℓm_sub f₁) =
                    Fintype.card F ^ (DimensionSeq.top (ℓ' + 1) (m - 1) hℓm_sub).delta := by
                  rw [← hammingNorm_grassmannEval_eq_schubertEval_top hℓm_sub b' A'' f₁,
                    DimensionSeq.delta_top]
                  refine le_antisymm ?_ hwt_f₁_ge
                  have hexp_eq : α.delta - t = (ℓ' + 1) * (m - 1 - (ℓ' + 1)) := by omega
                  rwa [← hexp_eq]
                obtain ⟨h', hh'_dec, hh'_eval⟩ := ih ((m - 1) + (ℓ' + 1)) (by omega) rfl
                  (by omega : ℓ' + 1 ≤ m - 1) A'' b' hmin_f₁
                have hf₁_eq_h' : f₁ = h' := grassmannEval_injective b' hℓm_sub (by
                  ext L'
                  have hmem := (schubertVariety_top hℓm_sub hdimV' A'').symm ▸ Set.mem_univ L'
                  simpa [grassmannEval_apply, schubertEval_apply] using
                    congr_fun hh'_eval ⟨L', hmem⟩)
                let h : ⋀[F]^(m - (ℓ' + 1)) V := LinearEquiv.ofEq _ _
                  (congrArg (⋀[F]^· V) (by omega : m - 1 - (ℓ' + 1) + 1 = m - (ℓ' + 1)))
                  (wedgeVec (exteriorPower.map (m - 1 - (ℓ' + 1)) V'.subtype h') e_last)
                exact ⟨h, isDecomposable_ofEq (by omega : m - 1 - (ℓ' + 1) + 1 = m - (ℓ' + 1))
                  (isDecomposable_wedgeVec_map_of_notMem hh'_dec he_not_V'),
                  by rw [heq_eval, hf₁_eq_h']⟩
            · obtain ⟨k, hk, hgap, hmax⟩ := α.exists_max_gap_of_not_isConsecutive hconsec
              obtain ⟨e_last, V', f₁, _, he_last, he_not_penult, hAV', he_not_V', _, hsupV',
                  hdimV', heq_eval⟩ :=
                exists_wedge_eq_of_minimum_weight_of_two_le_codimE hℓ'_pos hℓm' A b hℓ'_le
                  hmin ht2
              obtain ⟨A'', hA''_le, hA''_last⟩ :=
                exists_partialFlag_shiftAfterGap hℓ'_pos A k hk hgap hmax hstep V' hAV'
              let b' : Module.Basis (Fin (m - 1)) F V' := Module.finBasisOfFinrankEq F V' hdimV'
              obtain ⟨_, hmin_f₁⟩ := minimum_weight_shiftAfterGap_of_two_le_codimE hℓ'_pos hℓm'
                A b hℓ'_le hmin ht2 hmax he_last he_not_penult hsupV' he_not_V' heq_eval b' A''
                hA''_le hA''_last
              obtain ⟨h', hh'_dec, hh'_eval⟩ := ih ((m - 1) + (ℓ' + 1)) (by omega) rfl
                (by omega : ℓ' + 1 ≤ m - 1) A'' b' hmin_f₁
              have hdeg : m - 1 - (ℓ' + 1) + 1 = m - (ℓ' + 1) := by omega
              let h : ⋀[F]^(m - (ℓ' + 1)) V := LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) hdeg)
                (wedgeVec (exteriorPower.map (m - 1 - (ℓ' + 1)) V'.subtype h') e_last)
              refine ⟨h, isDecomposable_ofEq hdeg
                (isDecomposable_wedgeVec_map_of_notMem hh'_dec he_not_V'), ?_⟩
              rw [heq_eval]
              let f_term : ⋀[F]^(m - (ℓ' + 1)) V :=
                LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) hdeg)
                  (wedgeVec (exteriorPower.map (m - 1 - (ℓ' + 1)) V'.subtype f₁) e_last)
              change schubertEval A b α.le_of_dimensionSeq f_term =
                schubertEval A b α.le_of_dimensionSeq h
              have hpenult_sup := Submodule.sup_span_singleton_eq_of_le_of_finrank_eq
                (A.mono (Fin.mk_le_mk.mpr (by omega : ℓ' - 1 ≤ ℓ'))) he_last he_not_penult
                (by rw [A.finrank_subspace, A.finrank_subspace]; exact hstep)
              ext L; rw [schubertEval_apply, schubertEval_apply]
              obtain ⟨vL, cL, v_pen, lam, hvL_li, hvL_A, hcL0, hv_pen, hsplit⟩ :=
                schubertVariety_basis_split L hpenult_sup.ge
              let P' := exteriorPower.ιMulti F ℓ' (vL ∘ Fin.castSucc)
              have hP_e_f : evalOnBasis b α.le_of_dimensionSeq f_term (wedgeVec P' e_last) = 0 :=
                evalOnBasis_ofEq_wedgeVec_wedgeVec_eq_zero b α.le_of_dimensionSeq hdeg
                  (exteriorPower.map (m - 1 - (ℓ' + 1)) V'.subtype f₁) e_last P'
              have hP_e_h : evalOnBasis b α.le_of_dimensionSeq h (wedgeVec P' e_last) = 0 :=
                evalOnBasis_ofEq_wedgeVec_wedgeVec_eq_zero b α.le_of_dimensionSeq hdeg
                  (exteriorPower.map (m - 1 - (ℓ' + 1)) V'.subtype h') e_last P'
              have hP_pen : evalOnBasis b α.le_of_dimensionSeq f_term (wedgeVec P' v_pen) =
                  evalOnBasis b α.le_of_dimensionSeq h (wedgeVec P' v_pen) := by
                let w : Fin (ℓ' + 1) → V := Fin.snoc (vL ∘ Fin.castSucc) v_pen
                rw [wedgeVec_ιMulti]
                change evalOnBasis b α.le_of_dimensionSeq f_term
                    (exteriorPower.ιMulti F (ℓ' + 1) w) =
                  evalOnBasis b α.le_of_dimensionSeq h (exteriorPower.ιMulti F (ℓ' + 1) w)
                by_cases hw_li : LinearIndependent F w
                · let M := mkGrassmannian (Submodule.span F (Set.range w))
                    ((finrank_span_eq_card hw_li).trans (Fintype.card_fin (ℓ' + 1)))
                  have hM_pen : M.submodule ≤ A.subspace ⟨ℓ' - 1, by omega⟩ := by
                    rw [submodule_mkGrassmannian, Submodule.span_le]
                    rintro y ⟨i, rfl⟩
                    exact i.lastCases (by simpa [w] using hv_pen) fun j ↦ by
                      simpa [w] using A.mono (Fin.le_def.mpr
                        (by change j.1 ≤ ℓ' - 1; have := j.2; omega)) (hvL_A j.castSucc)
                  let M' := mkGrassmannian (M.submodule.comap V'.subtype)
                    ((Submodule.comapSubtypeEquivOfLe (hM_pen.trans hAV')).finrank_eq.trans
                      M.finrank_submodule)
                  have hMM' : M'.submodule.map V'.subtype = M.submodule := by
                    rw [submodule_mkGrassmannian, Submodule.map_comap_subtype,
                      inf_of_le_right (hM_pen.trans hAV')]
                  have hMeq : M = M'.map V'.subtype V'.injective_subtype :=
                    Grassmannian.ext (by simpa [Grassmannian.map_submodule] using hMM'.symm)
                  have hM_schub : M ∈ schubertVariety A := by
                    rw [mem_schubertVariety_iff]; intro i
                    have hwi : LinearIndependent F (fun r : Fin (i.1 + 1) ↦ w ⟨r.1, by omega⟩) :=
                      hw_li.comp _ fun _ _ hij ↦ Fin.ext (Fin.mk.inj hij)
                    calc i.1 + 1 = Module.finrank F (Submodule.span F (Set.range
                          (fun r : Fin (i.1 + 1) ↦ w ⟨r.1, by omega⟩))) := by
                            rw [finrank_span_eq_card hwi, Fintype.card_fin]
                      _ ≤ Module.finrank F ↥(M.submodule ⊓ A.subspace i) :=
                        Submodule.finrank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr
                          fun r ↦ ⟨Submodule.subset_span ⟨⟨r.1, by omega⟩, rfl⟩,
                            A.mono (Fin.mk_le_mk.mpr (Nat.le_of_lt_succ r.2))
                              (by
                                by_cases hrl : (⟨r.1, by omega⟩ : Fin (ℓ' + 1)) = Fin.last ℓ'
                                · rw [hrl]; simpa [w] using A.mono (Fin.le_last _) hv_pen
                                · obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.mpr hrl
                                  rw [← hj]; simpa [w] using hvL_A j.castSucc)⟩))
                  have hM'_schub : M' ∈ schubertVariety A'' :=
                    (mem_schubertVariety_shiftAfterGap_iff hℓ'_pos A hmax hstep
                      (fun hle ↦ he_not_V' (hle he_last)) A'' hA''_le hA''_last M').mp
                      (hMeq ▸ hM_schub)
                  have hf₁h'_M' :
                      evalOnBasis b' (by omega : ℓ' + 1 ≤ m - 1) (f₁ - h') (pluckerRep M') = 0 := by
                    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
                    simpa [schubertEval_apply] using congr_fun hh'_eval ⟨M', hM'_schub⟩
                  have hdiff_M : evalOnBasis b α.le_of_dimensionSeq
                      (LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) hdeg)
                        (wedgeVec (exteriorPower.map (m - 1 - (ℓ' + 1)) V'.subtype (f₁ - h'))
                          e_last))
                      (pluckerRep M) = 0 := by
                    rw [hMeq]
                    exact not_not.mp fun hne0 ↦ ((evalOnBasis_wedgeVec_map_pluckerRep_ne_zero_iff
                      hℓm' b b' hsupV' (f₁ - h') M').mp hne0) hf₁h'_M'
                  have hdiff_eq :
                      LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) hdeg)
                        (wedgeVec (exteriorPower.map (m - 1 - (ℓ' + 1)) V'.subtype (f₁ - h'))
                          e_last) =
                      f_term - h := by
                    dsimp only [f_term, h]
                    rw [map_sub, wedgeVec_sub, LinearMap.sub_apply, map_sub]
                  have hM_eq : evalOnBasis b α.le_of_dimensionSeq f_term (pluckerRep M) =
                      evalOnBasis b α.le_of_dimensionSeq h (pluckerRep M) := by
                    rw [hdiff_eq, map_sub, LinearMap.sub_apply, sub_eq_zero] at hdiff_M
                    exact hdiff_M
                  obtain ⟨d, hd, _⟩ := exists_smul_pluckerRep_of_mem M
                    (fun i ↦ Submodule.subset_span ⟨i, rfl⟩)
                  rw [hd, map_smul, map_smul, hM_eq]
                · rw [not_not.mp fun hne0 ↦ hw_li ((exteriorPower.ιMulti_ne_zero_iff w).mp hne0),
                    map_zero, map_zero]
              apply mul_left_cancel₀ hcL0
              rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, hsplit, map_add, map_add,
                map_smul, map_smul, hP_e_f, hP_e_h, hP_pen, smul_zero, add_zero]

end MainInduction

section PublicClassification

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- **Theorem 3.4** (`maintheorem`, Khaneja–Singh): if $\alpha \in I(\ell, m)$ is non-consecutive
and $f \in \bigwedge^{m-\ell} V$ yields a minimum-weight codeword of $C_\alpha(\ell, m)$, then
$c_f = c_h$ for some completely decomposable $h \in \bigwedge^{m-\ell} V$. -/
theorem exists_isDecomposable_schubertEval_eq_of_minimum_weight
    [Fintype F] [DecidableEq F] [FiniteDimensional F V] {ℓ m : ℕ} {α : DimensionSeq ℓ m}
    (hnc : ¬ α.IsConsecutive) (A : PartialFlag F V α) (b : Module.Basis (Fin m) F V)
    {f : ⋀[F]^(m - ℓ) V}
    (hmin : hammingNorm (schubertEval A b α.le_of_dimensionSeq f) = Fintype.card F ^ α.delta) :
    ∃ h : ⋀[F]^(m - ℓ) V, IsDecomposable h ∧
      schubertEval A b α.le_of_dimensionSeq f = schubertEval A b α.le_of_dimensionSeq h :=
  exists_isDecomposable_schubertEval_eq_of_min_aux (m + ℓ) rfl (lt_of_not_isConsecutive hnc).le
    A b hmin

/-- For every $\alpha \in I(\ell, m)$, every minimum-weight codeword of $C_\alpha(\ell, m)$ is
indexed by a Schubert decomposable element $h \in \bigwedge^{m-\ell} V$ with respect to $A$. -/
theorem exists_isSchubertDecomposable_schubertEval_eq_of_minimum_weight
    [Fintype F] [DecidableEq F] [FiniteDimensional F V] {ℓ m : ℕ}
    {α : DimensionSeq ℓ m} (A : PartialFlag F V α) (b : Module.Basis (Fin m) F V)
    {f : ⋀[F]^(m - ℓ) V}
    (hmin : hammingNorm (schubertEval A b α.le_of_dimensionSeq f) = Fintype.card F ^ α.delta) :
    ∃ h : ⋀[F]^(m - ℓ) V, IsSchubertDecomposable A h ∧
      schubertEval A b α.le_of_dimensionSeq f = schubertEval A b α.le_of_dimensionSeq h := by
  obtain ⟨h, hh_dec, hh_eq⟩ :=
    exists_isDecomposable_schubertEval_eq_of_min_aux (m + ℓ) rfl α.le_of_dimensionSeq A b hmin
  refine ⟨h, isSchubertDecomposable_of_isDecomposable_of_minimum_weight A b hh_dec ?_, hh_eq⟩
  rwa [← hh_eq]

/-- **Conjecture 2.2** (`conj:1`, Ghorpade–Singh [Conj. 5.6], evaluation form): for every
$\alpha \in I(\ell, m)$, a Schubert codeword $c_f$ has minimum weight $q^{\delta(\alpha)}$ if and
only if $c_f = c_h$ for some Schubert decomposable $h \in \bigwedge^{m-\ell} V$. -/
theorem minimum_weight_schubertEval_iff_exists_isSchubertDecomposable
    [Fintype F] [DecidableEq F] [FiniteDimensional F V] {ℓ m : ℕ}
    {α : DimensionSeq ℓ m} (A : PartialFlag F V α) (b : Module.Basis (Fin m) F V)
    (f : ⋀[F]^(m - ℓ) V) :
    hammingNorm (schubertEval A b α.le_of_dimensionSeq f) = Fintype.card F ^ α.delta ↔
      ∃ h : ⋀[F]^(m - ℓ) V, IsSchubertDecomposable A h ∧
        schubertEval A b α.le_of_dimensionSeq f = schubertEval A b α.le_of_dimensionSeq h := by
  refine ⟨exists_isSchubertDecomposable_schubertEval_eq_of_minimum_weight A b, ?_⟩
  rintro ⟨h, hh_schub, heq⟩
  rw [heq]
  exact hammingNorm_schubertEval_of_isSchubertDecomposable A b α.le_of_dimensionSeq hh_schub

/-- **Conjecture 2.2** (`conj:1`, Ghorpade–Singh [Conj. 5.6], codeword membership form): for
every $\alpha \in I(\ell, m)$, a codeword $c \in C_\alpha(\ell, m)$ has minimum weight
$q^{\delta(\alpha)}$ if and only if $c = c_h$ for some Schubert decomposable
$h \in \bigwedge^{m-\ell} V$. -/
theorem minimum_weight_schubertCode_iff
    [Fintype F] [DecidableEq F] [FiniteDimensional F V] {ℓ m : ℕ}
    {α : DimensionSeq ℓ m} (A : PartialFlag F V α) (b : Module.Basis (Fin m) F V)
    {c : schubertVariety A → F} (hc : c ∈ schubertCode A b α.le_of_dimensionSeq) :
    hammingNorm c = Fintype.card F ^ α.delta ↔
      ∃ h : ⋀[F]^(m - ℓ) V, IsSchubertDecomposable A h ∧
        c = schubertEval A b α.le_of_dimensionSeq h := by
  rw [schubertCode_def] at hc
  obtain ⟨f, rfl⟩ := LinearMap.mem_range.mp hc
  exact minimum_weight_schubertEval_iff_exists_isSchubertDecomposable A b f

/-- **Nogin [Thm. 1] (minimum distance)**: every nonzero codeword of the Grassmann code
$C(\ell, m)$ has Hamming weight at least $q^{\ell(m-\ell)}$. -/
theorem minimumDistance_grassmannCode [Fintype F] [DecidableEq F] [FiniteDimensional F V]
    {ℓ m : ℕ} (b : Module.Basis (Fin m) F V) (hℓ : ℓ ≤ m)
    {c : Grassmannian F ℓ V → F} (hc : c ∈ grassmannCode b hℓ) (hc0 : c ≠ 0) :
    Fintype.card F ^ (ℓ * (m - ℓ)) ≤ hammingNorm c := by
  rw [grassmannCode_def] at hc
  obtain ⟨f, rfl⟩ := LinearMap.mem_range.mp hc
  obtain ⟨A⟩ := exists_partialFlag_top hℓ b
  have hdim : Module.finrank F V = m := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hne : schubertEval A b hℓ f ≠ 0 := by
    intro h0; apply hc0; ext L
    have hmem : L ∈ schubertVariety A := (schubertVariety_top hℓ hdim A).symm ▸ Set.mem_univ L
    simpa [grassmannEval_apply, schubertEval_apply] using congr_fun h0 ⟨L, hmem⟩
  rw [hammingNorm_grassmannEval_eq_schubertEval_top hℓ b A f, ← DimensionSeq.delta_top ℓ m hℓ]
  exact minimumDistance_schubertCode A b hℓ
    (by rw [schubertCode_def]; exact LinearMap.mem_range_self _ _) hne

/-- **Nogin [Thm. 1] (minimum-weight classification)**: for $\ell \le m$, a Grassmann codeword
`grassmannEval b hℓ f` has minimum weight $q^{\ell(m-\ell)}$ if and only if $f$ is completely
decomposable. -/
theorem hammingNorm_grassmannEval_eq_min_iff_isDecomposable
    [Fintype F] [DecidableEq F] [FiniteDimensional F V] {ℓ m : ℕ}
    (b : Module.Basis (Fin m) F V) (hℓ : ℓ ≤ m) (f : ⋀[F]^(m - ℓ) V) :
    hammingNorm (grassmannEval b hℓ f) = Fintype.card F ^ (ℓ * (m - ℓ)) ↔
      IsDecomposable f := by
  refine ⟨fun hmin ↦ ?_, fun hf ↦ hammingNorm_grassmannEval_of_isDecomposable b hℓ hf⟩
  obtain ⟨A⟩ := exists_partialFlag_top hℓ b
  have hdim : Module.finrank F V = m := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hmin_schub : hammingNorm (schubertEval A b hℓ f) =
      Fintype.card F ^ (DimensionSeq.top ℓ m hℓ).delta := by
    rwa [← hammingNorm_grassmannEval_eq_schubertEval_top hℓ b A f, DimensionSeq.delta_top]
  obtain ⟨h, hh_dec, hh_eq⟩ :=
    exists_isDecomposable_schubertEval_eq_of_min_aux (m + ℓ) rfl hℓ A b hmin_schub
  have hfh : f = h := grassmannEval_injective b hℓ (by
    ext L
    have hmem : L ∈ schubertVariety A := (schubertVariety_top hℓ hdim A).symm ▸ Set.mem_univ L
    simpa [grassmannEval_apply, schubertEval_apply] using congr_fun hh_eq ⟨L, hmem⟩)
  rwa [hfh]

/-- **Nogin [Thm. 1] (minimum-weight converse)**: for $\ell \le m$, if `grassmannEval b hℓ f`
has Hamming weight $q^{\ell(m-\ell)}$, then $f$ is completely decomposable. -/
theorem isDecomposable_of_hammingNorm_grassmannEval_eq_min
    [Fintype F] [DecidableEq F] [FiniteDimensional F V] {ℓ m : ℕ}
    (b : Module.Basis (Fin m) F V) (hℓ : ℓ ≤ m) {f : ⋀[F]^(m - ℓ) V}
    (hmin : hammingNorm (grassmannEval b hℓ f) = Fintype.card F ^ (ℓ * (m - ℓ))) :
    IsDecomposable f :=
  (hammingNorm_grassmannEval_eq_min_iff_isDecomposable b hℓ f).mp hmin

/-- **Nogin [Thm. 1] (codeword membership form)**: for $\ell \le m$, a codeword $c \in C(\ell, m)$
has minimum weight $q^{\ell(m-\ell)}$ if and only if $c = c_f$ for some completely decomposable
$f \in \bigwedge^{m-\ell} V$. -/
theorem minimum_weight_grassmannCode_iff
    [Fintype F] [DecidableEq F] [FiniteDimensional F V] {ℓ m : ℕ}
    (b : Module.Basis (Fin m) F V) (hℓ : ℓ ≤ m)
    {c : Grassmannian F ℓ V → F} (hc : c ∈ grassmannCode b hℓ) :
    hammingNorm c = Fintype.card F ^ (ℓ * (m - ℓ)) ↔
      ∃ f : ⋀[F]^(m - ℓ) V, IsDecomposable f ∧ c = grassmannEval b hℓ f := by
  rw [grassmannCode_def] at hc
  obtain ⟨f, rfl⟩ := LinearMap.mem_range.mp hc
  rw [hammingNorm_grassmannEval_eq_min_iff_isDecomposable b hℓ f]
  exact ⟨fun hf ↦ ⟨f, hf, rfl⟩, fun ⟨g, hg, heq⟩ ↦ (grassmannEval_injective b hℓ heq) ▸ hg⟩

end PublicClassification

end Papers.arxiv_2609_04916
