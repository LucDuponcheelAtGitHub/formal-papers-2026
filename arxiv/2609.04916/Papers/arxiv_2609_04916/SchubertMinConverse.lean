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

public import Papers.arxiv_2609_04916.MinimumDistance

import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# Converse of Minimum Schubert Weight and Structural Reductions

Formalization of Ghorpade–Singh Theorem 5.5 and Section 3 reductions from Muskan Khaneja and
Prasant Singh, *Minimum Schubert Codewords and Second-Minimum Grassmann Codewords*:

- `isSchubertDecomposable_of_isDecomposable_of_minimum_weight`: Ghorpade–Singh Theorem 5.5.
- `exists_isDecomposable_of_codimE_eq_one`,
  `exists_isDecomposable_of_minimum_weight_of_codimE_eq_one`: Theorem 3.4, Case 1 ($t = 1$).
- `exists_wedge_eq_of_minimum_weight_of_two_le_codimE`,
  `evalOnBasis_wedgeVec_map_pluckerRep_ne_zero_iff`,
  `evalOnBasis_wedgeVec_map_pluckerRep_ne_zero_iff_of_le`: Lemma 3.1 (`a`) ($t \ge 2$).
- `exists_partialFlag_shiftAfterGap`, `mem_schubertVariety_shiftAfterGap_iff`: Remark 3.2 (`b`).
- `schubertEval_shiftAfterGap_ne_zero`, `codimE_eq_of_minimum_weight_of_two_le_codimE`,
  `minimum_weight_shiftAfterGap_of_two_le_codimE`: Lemma 3.3 (`c`).

## Source correspondence

- Section 3 (`main.tex`, lines 318–515).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_04916

open scoped BigOperators Papers.arxiv_2609_04916

section Helpers

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

private def mkGrassmannian [FiniteDimensional F V] {ℓ : ℕ} (U : Submodule F V)
    (h : Module.finrank F U = ℓ) : Grassmannian F ℓ V := ⟨U, inferInstance, h⟩

@[simp] private lemma submodule_mkGrassmannian [FiniteDimensional F V] {ℓ : ℕ}
    (U : Submodule F V) (h : Module.finrank F U = ℓ) : (mkGrassmannian U h).submodule = U := rfl

private lemma coe_linearEquiv_ofEq_exteriorPower {k₁ k₂ : ℕ} (hk : k₁ = k₂) (w : ⋀[F]^k₁ V) :
    ((LinearEquiv.ofEq (⋀[F]^k₁ V) (⋀[F]^k₂ V) (congrArg (⋀[F]^· V) hk) w : ⋀[F]^k₂ V) :
      ExteriorAlgebra F V) = (w : ExteriorAlgebra F V) := by subst hk; rfl

private lemma isDecomposable_ofEq {k₁ k₂ : ℕ} (hk : k₁ = k₂) {w : ⋀[F]^k₁ V}
    (hw : IsDecomposable w) :
    IsDecomposable (LinearEquiv.ofEq (⋀[F]^k₁ V) (⋀[F]^k₂ V) (congrArg (⋀[F]^· V) hk) w) := by
  subst hk; exact hw

private lemma annihilatorSubspace_ofEq {k₁ k₂ : ℕ} (hk : k₁ = k₂) (w : ⋀[F]^k₁ V) :
    annihilatorSubspace (LinearEquiv.ofEq (⋀[F]^k₁ V) (⋀[F]^k₂ V) (congrArg (⋀[F]^· V) hk) w) =
      annihilatorSubspace w := by subst hk; rfl

private lemma finrank_span_singleton_le (y : V) :
    Module.finrank F ↥(Submodule.span F {y}) ≤ 1 :=
  (finrank_span_le_card ({y} : Set V)).trans (by simp)

private lemma inf_span_singleton_eq_bot_of_notMem {p : Submodule F V} {x : V} (hx : x ∉ p) :
    p ⊓ Submodule.span F {x} = ⊥ := by
  rw [eq_bot_iff]; rintro y ⟨hyp, hyx⟩; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hyx
  rcases eq_or_ne c 0 with rfl | hc; · simp
  exact (hx (by simpa [inv_smul_smul₀ hc] using p.smul_mem c⁻¹ hyp)).elim

private lemma linearIndependent_snoc_of_notMem_span {k : ℕ} {u : Fin k → V}
    (hu : LinearIndependent F u) {x : V} (hx : x ∉ Submodule.span F (Set.range u)) :
    LinearIndependent F (Fin.snoc u x) := by
  let ux : Fin (k + 1) → V := Fin.snoc u x; change LinearIndependent F ux
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hsum := Fin.sum_univ_castSucc (fun i : Fin (k + 1) ↦ g i • ux i)
  simp only [ux, Fin.snoc_castSucc, Fin.snoc_last, hg] at hsum
  have hlast : g (Fin.last k) = 0 := by_contra fun hg0 ↦ hx <| by
    rw [show x = -(g (Fin.last k))⁻¹ • ∑ i : Fin k, g i.castSucc • u i from by
      rw [← inv_smul_smul₀ hg0 x, eq_neg_of_add_eq_zero_right hsum.symm, smul_neg, neg_smul]]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  rw [hlast, zero_smul, add_zero] at hsum
  exact Fin.lastCases hlast fun j ↦
    Fintype.linearIndependent_iff.mp hu (fun r : Fin k ↦ g r.castSucc) hsum.symm j

private lemma exists_mem_notMem_union {U₁ U₂ T : Submodule F V} (h₁ : U₁ < T) (h₂ : U₂ < T) :
    ∃ x ∈ T, x ∉ U₁ ∧ x ∉ U₂ := by
  obtain ⟨u, huT, hu1⟩ := IsConcreteLE.not_le_iff_exists.mp (not_le_of_gt h₁)
  obtain ⟨v, hvT, hv2⟩ := IsConcreteLE.not_le_iff_exists.mp (not_le_of_gt h₂)
  by_cases hu2 : u ∈ U₂
  · by_cases hv1 : v ∈ U₁
    · exact ⟨u + v, T.add_mem huT hvT, fun h ↦ hu1 (by simpa using U₁.sub_mem h hv1),
        fun h ↦ hv2 (by simpa using U₂.sub_mem h hu2)⟩
    · exact ⟨v, hvT, hv1, hv2⟩
  · exact ⟨u, huT, hu1, hu2⟩

private lemma finrank_sup_span_inf_le_add_one [FiniteDimensional F V]
    (B C : Submodule F V) (y : V) :
    Module.finrank F ↥((B ⊔ Submodule.span F {y}) ⊓ C) ≤ Module.finrank F ↥(B ⊓ C) + 1 := by
  have h1 := Submodule.finrank_mono
    (sup_le_sup_right (le_sup_left : B ≤ B ⊔ Submodule.span F {y}) C)
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq B (Submodule.span F {y})
  have h3 := finrank_span_singleton_le (F := F) y
  have h4 := Submodule.finrank_sup_add_finrank_inf_eq (B ⊔ Submodule.span F {y}) C
  have h5 := Submodule.finrank_sup_add_finrank_inf_eq B C; omega

private lemma evalOnBasis_wedgeTruncate_eq {ℓ m : ℕ} (b : Module.Basis (Fin m) F V)
    {α : DimensionSeq (ℓ + 1) m} (hℓ : ℓ ≤ m) (w : ⋀[F]^(m - (ℓ + 1)) V)
    (P' : ⋀[F]^ℓ V) (x : V) :
    evalOnBasis b hℓ (wedgeTruncate α w x) P' =
      (-1 : F) ^ ℓ * evalOnBasis b α.le_of_dimensionSeq w (wedgeVec P' x) := by
  have h1 : m - ℓ + ℓ = m := Nat.sub_add_cancel hℓ
  have h2 : m - (ℓ + 1) + (ℓ + 1) = m := Nat.sub_add_cancel α.le_of_dimensionSeq
  have hw : m - (ℓ + 1) + 1 = m - ℓ := by have := α.le_of_dimensionSeq; omega
  set z₁ : ⋀[F]^m V := LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) h1)
    (exteriorPower.wedge F V (m - ℓ) ℓ (wedgeTruncate α w x) P')
  set z₂ : ⋀[F]^m V := LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) h2)
    (exteriorPower.wedge F V (m - (ℓ + 1)) (ℓ + 1) w (wedgeVec P' x))
  have hz : z₁ = (-1 : F) ^ ℓ • z₂ := Subtype.ext <| by
    rw [Submodule.coe_smul]
    change (z₁ : ExteriorAlgebra F V) = (-1 : F) ^ ℓ • (z₂ : ExteriorAlgebra F V)
    rw [coe_linearEquiv_ofEq_exteriorPower h1, coe_linearEquiv_ofEq_exteriorPower h2,
      exteriorPower.coe_wedge, exteriorPower.coe_wedge, wedgeTruncate_def,
      coe_linearEquiv_ofEq_exteriorPower hw, coe_wedgeVec_apply, coe_wedgeVec_apply,
      mul_assoc, ExteriorAlgebra.ι_mul_eq_neg_one_pow_smul_mul P'.2 x, mul_smul_comm]
  rw [evalOnBasis_def, evalOnBasis_def]
  change b.exteriorPowerTopEquiv z₁ = (-1 : F) ^ ℓ * b.exteriorPowerTopEquiv z₂
  rw [hz, map_smul, smul_eq_mul]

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

private lemma basis_det_ne_zero {m : ℕ} (b₁ b₂ : Module.Basis (Fin m) F V) : b₁.det b₂ ≠ 0 := by
  have hmul : b₁.det b₂ * (b₂.toMatrix b₁).det = 1 := by
    rw [b₁.det_apply, ← Matrix.det_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.det_one]
  exact fun h0 ↦ zero_ne_one (by rwa [h0, zero_mul] at hmul)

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

private lemma span_mem_schubertVariety_of_forall_mem [FiniteDimensional F V] {r n : ℕ}
    {β : DimensionSeq r n} (B : PartialFlag F V β) {w : Fin r → V}
    (hw_li : LinearIndependent F w) (hwB : ∀ i : Fin r, w i ∈ B.subspace i) :
    mkGrassmannian (Submodule.span F (Set.range w))
        ((finrank_span_eq_card hw_li).trans (Fintype.card_fin r)) ∈ schubertVariety B := by
  rw [mem_schubertVariety_iff]; intro i
  have hwi : LinearIndependent F (fun k : Fin (i.1 + 1) ↦ w ⟨k.1, by omega⟩) :=
    hw_li.comp _ fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
  calc i.1 + 1 = Module.finrank F (Submodule.span F (Set.range
        (fun k : Fin (i.1 + 1) ↦ w ⟨k.1, by omega⟩))) := by
          rw [finrank_span_eq_card hwi, Fintype.card_fin]
    _ ≤ Module.finrank F ↥(Submodule.span F (Set.range w) ⊓ B.subspace i) :=
        Submodule.finrank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun k ↦
          ⟨Submodule.subset_span ⟨⟨k.1, by omega⟩, rfl⟩,
            B.mono (Fin.mk_le_mk.mpr (Nat.le_of_lt_succ k.2)) (hwB ⟨k.1, by omega⟩)⟩))

private lemma evalOnBasis_wedgeVec_eq_zero_of_mem_ker [FiniteDimensional F V] {ℓ m : ℕ}
    {α : DimensionSeq (ℓ + 1) m} (A : PartialFlag F V α) (b : Module.Basis (Fin m) F V)
    (hℓ : ℓ ≤ m) (f : ⋀[F]^(m - (ℓ + 1)) V) {x : V}
    (hxE : x ∈ schubertKernelSubspace A b hℓ f) {v' : Fin ℓ → V} (hv'_li : LinearIndependent F v')
    (hv'A : ∀ i : Fin ℓ, v' i ∈ (partialFlagTruncate A).subspace i) :
    evalOnBasis b α.le_of_dimensionSeq f (wedgeVec (exteriorPower.ιMulti F ℓ v') x) = 0 := by
  let L' : Grassmannian F ℓ V := mkGrassmannian (Submodule.span F (Set.range v'))
    ((finrank_span_eq_card hv'_li).trans (Fintype.card_fin ℓ))
  have h0 := congr_fun ((mem_schubertKernelSubspace_iff A b hℓ f x).mp hxE).2
    ⟨L', span_mem_schubertVariety_of_forall_mem (partialFlagTruncate A) hv'_li hv'A⟩
  rw [schubertEval_apply, Pi.zero_apply, ← wedgeTruncate_def α,
    evalOnBasis_wedgeTruncate_eq b hℓ f (pluckerRep L') x] at h0
  obtain ⟨d, hd, _⟩ := exists_smul_pluckerRep_of_mem L' (fun i ↦ Submodule.subset_span ⟨i, rfl⟩)
  rw [hd, wedgeVec_smul, LinearMap.smul_apply, map_smul,
    (mul_eq_zero.mp h0).resolve_left (pow_ne_zero ℓ (by norm_num)), smul_zero]

private lemma evalOnBasis_wedgeVec_eq_of_schubertEval_wedgeTruncate_eq [FiniteDimensional F V]
    {ℓ m : ℕ} {α : DimensionSeq (ℓ + 1) m} (A : PartialFlag F V α) (b : Module.Basis (Fin m) F V)
    (hℓ : ℓ ≤ m) {f h : ⋀[F]^(m - (ℓ + 1)) V} {x₀ : V}
    (heq : schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x₀) =
      schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α h x₀))
    {v' : Fin ℓ → V} (hv'_li : LinearIndependent F v')
    (hv'A : ∀ i : Fin ℓ, v' i ∈ (partialFlagTruncate A).subspace i) :
    evalOnBasis b α.le_of_dimensionSeq f (wedgeVec (exteriorPower.ιMulti F ℓ v') x₀) =
      evalOnBasis b α.le_of_dimensionSeq h (wedgeVec (exteriorPower.ιMulti F ℓ v') x₀) := by
  let L' : Grassmannian F ℓ V := mkGrassmannian (Submodule.span F (Set.range v'))
    ((finrank_span_eq_card hv'_li).trans (Fintype.card_fin ℓ))
  have h0 := congr_fun heq
    ⟨L', span_mem_schubertVariety_of_forall_mem (partialFlagTruncate A) hv'_li hv'A⟩
  rw [schubertEval_apply, schubertEval_apply,
    evalOnBasis_wedgeTruncate_eq b hℓ f (pluckerRep L') x₀,
    evalOnBasis_wedgeTruncate_eq b hℓ h (pluckerRep L') x₀] at h0
  obtain ⟨d, hd, _⟩ := exists_smul_pluckerRep_of_mem L' (fun i ↦ Submodule.subset_span ⟨i, rfl⟩)
  rw [hd, wedgeVec_smul, LinearMap.smul_apply, map_smul, map_smul,
    mul_left_cancel₀ (pow_ne_zero ℓ (by norm_num)) h0]

private lemma basis_snoc_of_isCompl [FiniteDimensional F V] {m : ℕ} (hm : 1 ≤ m)
    {V' : Submodule F V} (b' : Module.Basis (Fin (m - 1)) F V') {e : V}
    (hV' : Module.finrank F V' = m - 1) (hsup : V' ⊔ Submodule.span F {e} = ⊤)
    (hdim : Module.finrank F V = m) :
    ∃ b_e : Module.Basis (Fin m) F V,
      (∀ i : Fin (m - 1), b_e ⟨i.1, by omega⟩ = V'.subtype (b' i)) ∧
      b_e ⟨m - 1, by omega⟩ = e := by
  have he_not_V' : e ∉ V' := fun heV' ↦ by
    have hV'_top : V' = ⊤ := (sup_eq_left.mpr
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr heV'))).symm.trans hsup
    rw [hV'_top, finrank_top, hdim] at hV'; omega
  have hli' := b'.linearIndependent.map' V'.subtype V'.ker_subtype
  have hspan' : Submodule.span F (Set.range (V'.subtype ∘ b')) = V' := by
    rw [Set.range_comp, ← Submodule.map_span, b'.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  have hli_snoc := linearIndependent_snoc_of_notMem_span hli' (by rwa [hspan'])
  have hspan_snoc : ⊤ ≤ Submodule.span F (Set.range (Fin.snoc (V'.subtype ∘ b') e)) :=
    (Submodule.eq_top_of_finrank_eq
      (by rw [finrank_span_eq_card hli_snoc, hdim, Fintype.card_fin]; omega)).ge
  let b₀ := Module.Basis.mk hli_snoc hspan_snoc
  refine ⟨b₀.reindex (finCongr (by omega : m - 1 + 1 = m)), fun i ↦ ?_, ?_⟩
  · simp only [b₀, Module.Basis.reindex_apply, Module.Basis.mk_apply]
    rw [show (finCongr (by omega : m - 1 + 1 = m)).symm ⟨i.1, by omega⟩ = i.castSucc from
      Fin.ext rfl, Fin.snoc_castSucc, Function.comp_apply]
  · simp only [b₀, Module.Basis.reindex_apply, Module.Basis.mk_apply]
    rw [show (finCongr (by omega : m - 1 + 1 = m)).symm ⟨m - 1, by omega⟩ = Fin.last (m - 1) from
      Fin.ext rfl, Fin.snoc_last]

private lemma exists_hyperplane_complement_of_le_codim_one [FiniteDimensional F V]
    {U T : Submodule F V} (hUT : U ≤ T) (hdim : Module.finrank F T = Module.finrank F U + 1)
    {x : V} (hxT : x ∈ T) (hxU : x ∉ U) :
    ∃ V' : Submodule F V, U ≤ V' ∧ x ∉ V' ∧ U ⊔ Submodule.span F {x} = T ∧
      V' ⊓ Submodule.span F {x} = ⊥ ∧ V' ⊔ Submodule.span F {x} = ⊤ ∧
      Module.finrank F V' = Module.finrank F V - 1 := by
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl T; let V' : Submodule F V := U ⊔ W
  have hx_not_V' : x ∉ V' := fun hxV' ↦ by
    obtain ⟨u, huU, w, hwW, hxw⟩ := Submodule.mem_sup.mp hxV'
    have hw0 : w = 0 := (Submodule.mem_bot F).mp
      (hW.disjoint.eq_bot ▸ ⟨by simpa [← hxw] using T.sub_mem hxT (hUT huU), hwW⟩)
    exact hxU ((by simpa [hw0] using hxw) ▸ huU)
  have hUT_sup := Submodule.sup_span_singleton_eq_of_le_of_finrank_eq hUT hxT hxU hdim
  have hinf := inf_span_singleton_eq_bot_of_notMem hx_not_V'
  have hsup : V' ⊔ Submodule.span F {x} = ⊤ := by
    rw [show V' ⊔ Submodule.span F {x} = (U ⊔ Submodule.span F {x}) ⊔ W from
      sup_right_comm U W _, hUT_sup, hW.codisjoint.eq_top]
  have hdimV' : Module.finrank F V' = Module.finrank F V - 1 := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq V' (Submodule.span F {x})
    have hx0 : x ≠ 0 := fun h0 ↦ hxU (h0 ▸ U.zero_mem)
    rw [hinf, finrank_bot, add_zero, hsup, finrank_top, finrank_span_singleton hx0] at hmod; omega
  exact ⟨V', le_sup_left, hx_not_V', hUT_sup, hinf, hsup, hdimV'⟩

private lemma exists_subspace_compl_le {P W : Submodule F V} (hW : W ≤ P) :
    ∃ B : Submodule F V, B ≤ P ∧ B ⊓ W = ⊥ ∧ B ⊔ W = P := by
  obtain ⟨B', hB'⟩ := Submodule.exists_isCompl (W.comap P.subtype)
  refine ⟨B'.map P.subtype, Submodule.map_subtype_le _ _, ?_, ?_⟩
  · rw [eq_bot_iff]; rintro y ⟨⟨⟨y', hy'P⟩, hy'B, rfl⟩, hyW⟩
    have hy'in : (⟨y', hy'P⟩ : P) ∈ B' ⊓ W.comap P.subtype := ⟨hy'B, hyW⟩
    rw [inf_comm, hB'.disjoint.eq_bot, Submodule.mem_bot] at hy'in
    exact (Submodule.mem_bot F).mpr (congrArg Subtype.val hy'in)
  · refine le_antisymm (sup_le (Submodule.map_subtype_le _ _) hW) fun y hyP ↦ ?_
    obtain ⟨⟨a, _⟩, haW, ⟨c, hcP⟩, hcB, hac⟩ := Submodule.mem_sup.mp
      (hB'.codisjoint.eq_top.symm ▸ trivial : (⟨y, hyP⟩ : P) ∈ W.comap P.subtype ⊔ B')
    rw [show y = c + a from by simpa [add_comm] using (congrArg Subtype.val hac).symm]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨⟨c, hcP⟩, hcB, rfl⟩)
      (Submodule.mem_sup_right haW)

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

section Theorem55

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

private lemma finrank_annihilator_inf_le_of_schubertEval_ne_zero [FiniteDimensional F V]
    {ℓ m : ℕ} {α : DimensionSeq ℓ m} (A : PartialFlag F V α) (b : Module.Basis (Fin m) F V)
    {h : ⋀[F]^(m - ℓ) V} (hdec : IsDecomposable h)
    (hne : schubertEval A b α.le_of_dimensionSeq h ≠ 0) (p : Fin ℓ) :
    Module.finrank F ↥(annihilatorSubspace h ⊓ A.subspace p) ≤ α p - (p.1 + 1) := by
  obtain ⟨L, hL⟩ : ∃ L : schubertVariety A, schubertEval A b α.le_of_dimensionSeq h L ≠ 0 := by
    by_contra hall; exact hne (funext fun L ↦ not_not.mp fun h0 ↦ hall ⟨L, h0⟩)
  rw [schubertEval_apply, ne_eq,
    evalOnBasis_pluckerRep_eq_zero_iff_of_isDecomposable b α.le_of_dimensionSeq hdec L.1,
    not_not] at hL
  have hbot : (annihilatorSubspace h ⊓ A.subspace p) ⊓ (L.1.submodule ⊓ A.subspace p) = ⊥ :=
    le_bot_iff.mp (hL ▸ le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left))
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq
    (annihilatorSubspace h ⊓ A.subspace p) (L.1.submodule ⊓ A.subspace p)
  have hsup : Module.finrank F
      ↥((annihilatorSubspace h ⊓ A.subspace p) ⊔ (L.1.submodule ⊓ A.subspace p)) ≤ α p :=
    (Submodule.finrank_mono (sup_le inf_le_right inf_le_right)).trans_eq (A.finrank_subspace p)
  have hLp := ((mem_schubertVariety_iff A L.1).mp L.2) p
  rw [hbot, finrank_bot, add_zero] at hmod; omega

private lemma finrank_annihilator_inf_last_eq [FiniteDimensional F V] {ℓ m : ℕ}
    {α : DimensionSeq (ℓ + 1) m} (A : PartialFlag F V α) (b : Module.Basis (Fin m) F V)
    {h : ⋀[F]^(m - (ℓ + 1)) V} (hdec : IsDecomposable h)
    (hne : schubertEval A b α.le_of_dimensionSeq h ≠ 0) :
    Module.finrank F ↥(annihilatorSubspace h ⊓ A.subspace (Fin.last ℓ)) =
      α (Fin.last ℓ) - (ℓ + 1) := by
  have hup := finrank_annihilator_inf_le_of_schubertEval_ne_zero A b hdec hne (Fin.last ℓ)
  have hmod :=
    Submodule.finrank_sup_add_finrank_inf_eq (annihilatorSubspace h) (A.subspace (Fin.last ℓ))
  have hsup := (Submodule.finrank_le (annihilatorSubspace h ⊔ A.subspace (Fin.last ℓ))).trans_eq
    (by rw [Module.finrank_eq_card_basis b, Fintype.card_fin] : Module.finrank F V = m)
  rw [hdec.finrank_annihilatorSubspace, A.finrank_subspace] at hmod
  have hℓ := α.le_of_dimensionSeq; have hidx := α.index_add_one_le (Fin.last ℓ)
  dsimp at hidx hup ⊢; omega

private lemma isBlockEndpoint_truncate_of_castSucc {ℓ m : ℕ} {α : DimensionSeq (ℓ + 1) m}
    {p : Fin ℓ} (hp : α.IsBlockEndpoint p.castSucc) : α.truncate.IsBlockEndpoint p :=
  (DimensionSeq.isBlockEndpoint_iff _ _).mpr fun hlt ↦ by
    simpa [DimensionSeq.truncate_apply] using
      (DimensionSeq.isBlockEndpoint_iff _ _).mp hp (Nat.lt_trans hlt (Nat.lt_succ_self ℓ))

private lemma isSchubertDecomposable_of_isDecomposable_of_min_aux [Fintype F] [DecidableEq F]
    [FiniteDimensional F V] :
    ∀ (ℓ : ℕ) {m : ℕ} {α : DimensionSeq ℓ m} (A : PartialFlag F V α)
      (b : Module.Basis (Fin m) F V) {h : ⋀[F]^(m - ℓ) V}, IsDecomposable h →
      hammingNorm (schubertEval A b α.le_of_dimensionSeq h) = Fintype.card F ^ α.delta →
      IsSchubertDecomposable A h := by
  intro ℓ; induction ℓ with
  | zero =>
    intro _ _ A b h hdec _; exact (isSchubertDecomposable_iff A h).mpr ⟨hdec, fun p ↦ p.elim0⟩
  | succ ℓ ih =>
    intro m α A b h hdec hmin
    have hne : schubertEval A b α.le_of_dimensionSeq h ≠ 0 := by
      rw [← hammingNorm_ne_zero_iff, hmin]; exact pow_ne_zero _ Fintype.card_pos.ne'
    have hlast_eq := finrank_annihilator_inf_last_eq A b hdec hne
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ_pos
    · refine (isSchubertDecomposable_iff A h).mpr ⟨hdec, fun p _ ↦ ?_⟩
      obtain rfl : p = Fin.last 0 := Fin.ext (by omega); exact hlast_eq
    · have hℓ_le : ℓ ≤ m := by have := α.le_of_dimensionSeq; omega
      obtain ⟨hall_min, hcases, _⟩ := minimum_weight_schubertEval_properties hℓ_pos A b hℓ_le hmin
      have hdeg : m - (ℓ + 1) + 1 = m - ℓ := by have := α.le_of_dimensionSeq; omega
      set E := schubertKernelSubspace A b hℓ_le h; set Fset := schubertActiveFinset A b hℓ_le h
      have hdim_x : ∀ (x : A.subspace (Fin.last ℓ)) (_ : x ∈ Fset) (p' : Fin ℓ),
          α.IsBlockEndpoint p'.castSucc →
          Module.finrank F ↥((annihilatorSubspace h ⊔ Submodule.span F {(x : V)}) ⊓
            A.subspace p'.castSucc) = α p'.castSucc - (p'.1 + 1) := fun x hx p' hp' ↦ by
        have hxVh : (x : V) ∉ annihilatorSubspace h := fun hxV ↦
          (mem_schubertActiveFinset_iff A b hℓ_le h x).mp hx
            (annihilatorSubspace_inf_last_le_schubertKernelSubspace A b hℓ_le h ⟨hxV, x.2⟩)
        have hpair := isDecomposable_wedgeVec hdec hxVh
        have hw_dec : IsDecomposable (wedgeTruncate α h x) := by
          rw [wedgeTruncate_def]; exact isDecomposable_ofEq hdeg hpair.1
        have h1 :=
          ((isSchubertDecomposable_iff (partialFlagTruncate A) (wedgeTruncate α h x)).mp
            (ih (partialFlagTruncate A) b hw_dec (hall_min x hx))).2 p'
            (isBlockEndpoint_truncate_of_castSucc hp')
        rwa [wedgeTruncate_def, annihilatorSubspace_ofEq hdeg, hpair.2,
          partialFlagTruncate_subspace, DimensionSeq.truncate_apply] at h1
      have hE_lt : E < A.subspace (Fin.last ℓ) :=
        lt_of_le_of_ne (schubertKernelSubspace_le_last A b hℓ_le h) fun heq ↦ by
          have ht1 := one_le_schubertCodimE_of_schubertEval_ne_zero A b hℓ_le hne
          rw [schubertCodimE_def] at ht1
          change 1 ≤ Module.finrank F (A.subspace (Fin.last ℓ)) - Module.finrank F E at ht1
          rw [heq] at ht1; omega
      have hF_ne : Fset.Nonempty := by
        obtain ⟨v, hvA, hvE⟩ := IsConcreteLE.not_le_iff_exists.mp (not_le_of_gt hE_lt)
        exact ⟨⟨v, hvA⟩, (mem_schubertActiveFinset_iff A b hℓ_le h ⟨v, hvA⟩).mpr hvE⟩
      refine (isSchubertDecomposable_iff A h).mpr ⟨hdec, fun p hp ↦ ?_⟩
      by_cases hplast : p = Fin.last ℓ
      · subst hplast; exact hlast_eq
      · obtain ⟨p', rfl⟩ := Fin.exists_castSucc_eq.mpr hplast
        let Alast := A.subspace (Fin.last ℓ); let Ap := A.subspace p'.castSucc
        have hnot_sup : ∀ {x : V}, x ∈ Alast →
            x ∉ (annihilatorSubspace h ⊓ Alast) ⊔ Ap →
            x ∉ annihilatorSubspace h ⊔ Ap := fun hxA hxW hmem ↦ by
          obtain ⟨u, huV, v, hvA, huv⟩ := Submodule.mem_sup.mp hmem
          have huA : u ∈ Alast := by
            simpa [← huv] using Alast.sub_mem hxA (A.mono (Fin.le_last _) hvA)
          exact hxW (huv ▸ Submodule.mem_sup.mpr ⟨u, ⟨huV, huA⟩, v, hvA, rfl⟩)
        rcases hcases with ⟨ht1, _⟩ | ⟨_, _, hstep⟩
        · obtain ⟨x, hx⟩ := hF_ne
          have hA_sub_E : A.subspace ⟨ℓ - 1, by omega⟩ ≤ E := by
            have hlem := flagSubspaceOrBot_le_schubertKernelSubspace A b hℓ_le h (le_of_eq ht1)
            rwa [flagSubspaceOrBot_of_mem A (by omega) (by omega)] at hlem
          have hAp_le_E : Ap ≤ E :=
            (A.mono (Fin.le_def.mpr (by change p'.1 ≤ ℓ - 1; have := p'.2; omega))).trans hA_sub_E
          have hW_le_E : (annihilatorSubspace h ⊓ Alast) ⊔ Ap ≤ E :=
            sup_le (annihilatorSubspace_inf_last_le_schubertKernelSubspace A b hℓ_le h) hAp_le_E
          rw [← Submodule.sup_span_singleton_inf_eq_of_notMem_sup
            (hnot_sup x.2 fun hW ↦ (mem_schubertActiveFinset_iff A b hℓ_le h x).mp hx
              (hW_le_E hW))]; exact hdim_x x hx p' hp
        · obtain ⟨y, hy⟩ := hF_ne
          have hdim_y := hdim_x y hy p' hp
          have hle_y := finrank_sup_span_inf_le_add_one (annihilatorSubspace h) Ap y
          have hidx_p := α.index_add_one_le p'.castSucc
          have hidx_last := α.index_add_one_le (Fin.last ℓ); dsimp at hidx_p hidx_last
          have hp_lt : p'.1 + 1 < ℓ := by_contra fun hnot ↦ by
            have h2 := (DimensionSeq.isBlockEndpoint_iff _ _).mp hp (by dsimp; omega)
            rw [show (⟨p'.castSucc.1 + 1, by dsimp; omega⟩ : Fin (ℓ + 1)) = Fin.last ℓ from
              Fin.ext (by dsimp; omega), show p'.castSucc = ⟨ℓ - 1, by omega⟩ from
              Fin.ext (by dsimp; omega), hstep] at h2; omega
          set W : Submodule F V := (annihilatorSubspace h ⊓ Alast) ⊔ Ap
          have hmodW := Submodule.finrank_sup_add_finrank_inf_eq (annihilatorSubspace h ⊓ Alast) Ap
          dsimp only [Alast, Ap] at hmodW
          rw [inf_assoc, inf_of_le_right (A.mono (Fin.le_last _)), hlast_eq,
            A.finrank_subspace] at hmodW
          have hW_dim : Module.finrank F W < Module.finrank F Alast := by
            dsimp only [Alast]; rw [A.finrank_subspace]; dsimp only [W, Alast, Ap] at *; omega
          have hW_lt : W < Alast :=
            lt_of_le_of_ne (sup_le inf_le_right (A.mono (Fin.le_last _)))
              fun heq ↦ lt_irrefl _ (heq ▸ hW_dim)
          obtain ⟨x, hxA, hxE, hxW⟩ := exists_mem_notMem_union hE_lt hW_lt
          rw [← Submodule.sup_span_singleton_inf_eq_of_notMem_sup (hnot_sup hxA hxW)]
          exact hdim_x ⟨x, hxA⟩
            ((mem_schubertActiveFinset_iff A b hℓ_le h ⟨x, hxA⟩).mpr hxE) p' hp

/-- **Ghorpade–Singh Theorem 5.5**: minimum-weight completely decomposable codewords in
$C_\alpha(\ell, m)$ are Schubert decomposable with respect to $A$. -/
theorem isSchubertDecomposable_of_isDecomposable_of_minimum_weight
    [Fintype F] [DecidableEq F] [FiniteDimensional F V] {ℓ m : ℕ} {α : DimensionSeq ℓ m}
    (A : PartialFlag F V α) (b : Module.Basis (Fin m) F V) {h : ⋀[F]^(m - ℓ) V}
    (hdec : IsDecomposable h)
    (hmin : hammingNorm (schubertEval A b α.le_of_dimensionSeq h) = Fintype.card F ^ α.delta) :
    IsSchubertDecomposable A h :=
  isSchubertDecomposable_of_isDecomposable_of_min_aux ℓ A b hdec hmin

end Theorem55

section CaseOne

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

private lemma exists_mem_subspace_add_eq_of_codim_eq_one [FiniteDimensional F V]
    {B E Vg : Submodule F V} {x : V} (hxE : x ∉ E) (hxB : x ∉ B) (hBVg : B ⊓ Vg = ⊥)
    (hdim : Module.finrank F B + 1 + Module.finrank F Vg = Module.finrank F V + 1) :
    ∃ b₀ ∈ B, b₀ + x ∈ Vg := by
  have hx0 : x ≠ 0 := fun h ↦ hxE (h ▸ E.zero_mem)
  have hB_le_Vg : 1 ≤ Module.finrank F ↥(Vg ⊓ (B ⊔ Submodule.span F {x})) := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq B (Submodule.span F {x})
    rw [inf_span_singleton_eq_bot_of_notMem hxB, finrank_bot, add_zero,
      finrank_span_singleton hx0] at h1
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq Vg (B ⊔ Submodule.span F {x})
    have h3 := Submodule.finrank_le (Vg ⊔ (B ⊔ Submodule.span F {x})); omega
  obtain ⟨_, ⟨hvVg, hvBx⟩, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (fun h0 ↦ by
    rw [h0, finrank_bot] at hB_le_Vg; omega : Vg ⊓ (B ⊔ Submodule.span F {x}) ≠ ⊥)
  obtain ⟨b₁, hb₁B, z, hz, rfl⟩ := Submodule.mem_sup.mp hvBx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
  have hc0 : c ≠ 0 := fun h ↦ by
    subst h; simp only [zero_smul, add_zero] at hv_ne hvVg
    exact hv_ne ((Submodule.mem_bot F).mp (hBVg ▸ ⟨hb₁B, hvVg⟩))
  exact ⟨c⁻¹ • b₁, B.smul_mem c⁻¹ hb₁B,
    by simpa [smul_add, smul_smul, inv_mul_cancel₀ hc0] using Vg.smul_mem c⁻¹ hvVg⟩

private lemma exists_decomposable_wedge_split [FiniteDimensional F V]
    {k : ℕ} (hk : 2 ≤ k) {g : ⋀[F]^k V} (hg : IsDecomposable g)
    {W : Submodule F V} (hW : W ≤ annihilatorSubspace g)
    {z : V} (hz : z ∈ annihilatorSubspace g) (hzW : z ∉ W) :
    ∃ g' : ⋀[F]^(k - 1) V, IsDecomposable g' ∧ W ≤ annihilatorSubspace g' ∧
      annihilatorSubspace g' ≤ annihilatorSubspace g ∧
      LinearEquiv.ofEq (⋀[F]^(k - 1 + 1) V) (⋀[F]^k V)
        (congrArg (⋀[F]^· V) (Nat.sub_add_cancel (by omega : 1 ≤ k))) (wedgeVec g' z) = g := by
  set Vg := annihilatorSubspace g
  obtain ⟨U₁, hU₁_le, hU₁_inf, hU₁_sup⟩ := exists_subspace_compl_le
    (sup_le hW (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hz)))
  let K : Submodule F V := W ⊔ U₁
  have hKL_inf : K ⊓ Submodule.span F {z} = ⊥ := by
    rw [eq_bot_iff]; rintro y ⟨hyK, hyz⟩
    obtain ⟨w, hwW, u, huU₁, rfl⟩ := Submodule.mem_sup.mp hyK
    have hu0 : u = 0 := (Submodule.mem_bot F).mp (hU₁_inf ▸ ⟨huU₁, by
      simpa using (W ⊔ Submodule.span F {z}).sub_mem (Submodule.mem_sup_right hyz)
        (Submodule.mem_sup_left hwW)⟩)
    subst hu0; rw [add_zero] at hyz ⊢
    exact (inf_span_singleton_eq_bot_of_notMem hzW).le ⟨hwW, hyz⟩
  have hKL_sup : K ⊔ Submodule.span F {z} = Vg := by
    rw [show K ⊔ Submodule.span F {z} = U₁ ⊔ (W ⊔ Submodule.span F {z}) from by
      dsimp only [K]; rw [sup_comm W U₁, sup_assoc], hU₁_sup]
  have hK_dim : Module.finrank F K = k - 1 := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq K (Submodule.span F {z})
    have hz0 : z ≠ 0 := fun h0 ↦ hzW (h0 ▸ W.zero_mem)
    rw [hKL_inf, finrank_bot, add_zero, hKL_sup, hg.finrank_annihilatorSubspace,
      finrank_span_singleton hz0] at hmod; omega
  let bK := Module.finBasisOfFinrankEq F K hK_dim; let w : Fin (k - 1) → V := K.subtype ∘ bK
  have hw_li := bK.linearIndependent.map' K.subtype K.ker_subtype
  have hw_span : Submodule.span F (Set.range w) = K := by
    rw [Set.range_comp, ← Submodule.map_span, bK.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  have hzK : z ∉ K := fun hzK ↦ hzW (by
    have h0 : z ∈ K ⊓ Submodule.span F {z} := ⟨hzK, Submodule.mem_span_singleton_self z⟩
    rw [hKL_inf, Submodule.mem_bot] at h0; exact h0 ▸ W.zero_mem)
  let eCast := finCongr (Nat.sub_add_cancel (by omega : 1 ≤ k)).symm
  let w' : Fin k → V := (Fin.snoc w z) ∘ eCast
  have hw'_li :=
    (linearIndependent_snoc_of_notMem_span hw_li (by rwa [hw_span])).comp _ eCast.injective
  have hw'_span : Submodule.span F (Set.range w') = Vg := by
    rw [eCast.surjective.range_comp, Fin.range_snoc, Set.insert_eq, Submodule.span_union,
      hw_span, sup_comm, hKL_sup]
  let bVg := (Module.Basis.span hw'_li).map (LinearEquiv.ofEq _ _ hw'_span)
  obtain ⟨c, hc0, hcg⟩ := exists_smul_ιMulti_of_basis_annihilatorSubspace hg.ne_zero
    hg.finrank_annihilatorSubspace bVg
  have hK_ann : annihilatorSubspace (c • exteriorPower.ιMulti F (k - 1) w) = K := by
    rw [annihilatorSubspace_smul_of_ne_zero hc0, annihilatorSubspace_ιMulti hw_li, hw_span]
  refine ⟨c • exteriorPower.ιMulti F (k - 1) w,
    (isDecomposable_ιMulti_of_linearIndependent hw_li).smul hc0,
    hK_ann ▸ le_sup_left, hK_ann ▸ sup_le hW hU₁_le, ?_⟩
  rw [wedgeVec_smul, LinearMap.smul_apply, wedgeVec_ιMulti, map_smul,
    exteriorPower.ofEq_ιMulti (Nat.sub_add_cancel (by omega : 1 ≤ k))]
  rwa [← show (fun i : Fin k ↦ (bVg i : V)) =
    Fin.snoc w z ∘ Fin.cast (Nat.sub_add_cancel (by omega : 1 ≤ k)).symm from by
      ext i; dsimp only [bVg]
      rw [Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply, Module.Basis.span_apply]; rfl]

/-- **Theorem 3.4, Case 1** (core form): if $1 \le \ell$, $\ell + 1 < m$, $t = 1$, and
$c_{f \wedge x_0} = c_g$ for Schubert decomposable $g$, then $c_f = c_h$ for decomposable $h$. -/
theorem exists_isDecomposable_of_codimE_eq_one [FiniteDimensional F V] {ℓ m : ℕ}
    (hℓ_pos : 1 ≤ ℓ) (hℓm : ℓ + 1 < m) {α : DimensionSeq (ℓ + 1) m}
    (A : PartialFlag F V α) (b : Module.Basis (Fin m) F V) (hℓ : ℓ ≤ m)
    {f : ⋀[F]^(m - (ℓ + 1)) V} (ht1 : schubertCodimE A b hℓ f = 1)
    {x₀ : A.subspace (Fin.last ℓ)} (hx₀ : (x₀ : V) ∉ schubertKernelSubspace A b hℓ f)
    {g : ⋀[F]^(m - ℓ) V} (hg_schub : IsSchubertDecomposable (partialFlagTruncate A) g)
    (hg_eval : schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x₀) =
      schubertEval (partialFlagTruncate A) b hℓ g) :
    ∃ h : ⋀[F]^(m - (ℓ + 1)) V, IsDecomposable h ∧
      schubertEval A b α.le_of_dimensionSeq f = schubertEval A b α.le_of_dimensionSeq h := by
  let penIdx : Fin (ℓ + 1) := ⟨ℓ - 1, by omega⟩; set E := schubertKernelSubspace A b hℓ f
  let A' := partialFlagTruncate A
  have hdimV : Module.finrank F V = m := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hA_sub_E : A.subspace penIdx ≤ E := by
    rw [← flagSubspaceOrBot_of_mem A (by omega : 1 ≤ ℓ) (by omega : ℓ ≤ ℓ + 1)]
    exact flagSubspaceOrBot_le_schubertKernelSubspace A b hℓ f (le_of_eq ht1)
  have hx_not_penult : (x₀ : V) ∉ A.subspace penIdx := fun hxA ↦ hx₀ (hA_sub_E hxA)
  set W := annihilatorSubspace g ⊓ A.subspace penIdx
  have hW_dim : Module.finrank F W = α penIdx - ℓ := by
    have h2 := ((isSchubertDecomposable_iff A' g).mp hg_schub).2 ⟨ℓ - 1, by omega⟩
      (α.truncate.isBlockEndpoint_last hℓ_pos)
    dsimp only [A'] at h2; rw [partialFlagTruncate_subspace, DimensionSeq.truncate_apply] at h2
    rwa [show (⟨ℓ - 1, by omega⟩ : Fin ℓ).castSucc = penIdx from Fin.ext rfl,
      show (⟨ℓ - 1, by omega⟩ : Fin ℓ).1 + 1 = ℓ by dsimp; omega] at h2
  obtain ⟨B, hB_le, hBW_inf, hBW_sup⟩ :=
    exists_subspace_compl_le (inf_le_right : W ≤ A.subspace penIdx)
  have hB_inf_Vg : B ⊓ annihilatorSubspace g = ⊥ :=
    eq_bot_iff.mpr fun _ ⟨hyB, hyVg⟩ ↦ hBW_inf ▸ ⟨hyB, hyVg, hB_le hyB⟩
  have hB_dim : Module.finrank F B = ℓ := by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq B W
    rw [hBW_inf, finrank_bot, add_zero, hBW_sup, A.finrank_subspace, hW_dim] at hmod
    have hidx := α.index_add_one_le penIdx; have hpen : penIdx.1 = ℓ - 1 := rfl; omega
  obtain ⟨b₀, hb₀B, hb₀x_Vg⟩ := exists_mem_subspace_add_eq_of_codim_eq_one hx₀
    (fun hxB ↦ hx_not_penult (hB_le hxB)) hB_inf_Vg
    (by rw [hB_dim, hg_schub.isDecomposable.finrank_annihilatorSubspace, hdimV]; omega)
  have hb₀x_not_W : b₀ + (x₀ : V) ∉ W := fun hmem ↦
    hx_not_penult (by simpa using (A.subspace penIdx).sub_mem hmem.2 (hB_le hb₀B))
  obtain ⟨g', hg'_dec, hW_le_g', hg'_le_Vg, hg'_eq⟩ :=
    exists_decomposable_wedge_split (by omega : 2 ≤ m - ℓ) hg_schub.isDecomposable
      (inf_le_left : W ≤ annihilatorSubspace g) hb₀x_Vg hb₀x_not_W
  have hdeg_g : m - ℓ - 1 = m - (ℓ + 1) := by omega
  let g₁ : ⋀[F]^(m - (ℓ + 1)) V := LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) hdeg_g) g'
  have hg₁_dec := isDecomposable_ofEq hdeg_g hg'_dec
  have hg₁_ann := annihilatorSubspace_ofEq hdeg_g g'
  have hVg₁_inf : annihilatorSubspace g₁ ⊓ A.subspace penIdx = W := by
    rw [hg₁_ann]; exact le_antisymm (inf_le_inf_right _ hg'_le_Vg) (le_inf hW_le_g' inf_le_right)
  have hg₁_wedge : wedgeTruncate α g₁ (b₀ + (x₀ : V)) = g := by
    have h1 : m - (ℓ + 1) + 1 = m - ℓ := by omega
    have h2 : m - ℓ - 1 + 1 = m - ℓ := Nat.sub_add_cancel (by omega)
    rw [wedgeTruncate_def]; refine (Subtype.ext ?_).trans hg'_eq
    change ((LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) h1)
        (wedgeVec g₁ (b₀ + (x₀ : V))) : ⋀[F]^(m - ℓ) V) : ExteriorAlgebra F V) = _
    rw [coe_linearEquiv_ofEq_exteriorPower h1, coe_linearEquiv_ofEq_exteriorPower h2,
      coe_wedgeVec_apply, coe_wedgeVec_apply, coe_linearEquiv_ofEq_exteriorPower hdeg_g]
  have hclaim_b₀ : schubertEval A' b hℓ (wedgeTruncate α g₁ b₀) = 0 := by
    by_cases hb₀_mem : b₀ ∈ annihilatorSubspace g₁
    · rw [wedgeTruncate_def, (mem_annihilatorSubspace_iff g₁ b₀).mp hb₀_mem, map_zero, map_zero]
    · have hw : m - (ℓ + 1) + 1 = m - ℓ := by omega
      have hpair := isDecomposable_wedgeVec hg₁_dec hb₀_mem
      have hb₀_dec : IsDecomposable (wedgeTruncate α g₁ b₀) := by
        rw [wedgeTruncate_def]; exact isDecomposable_ofEq hw hpair.1
      set Vb₀ := annihilatorSubspace (wedgeTruncate α g₁ b₀)
      have hb₀_not_W : b₀ ∉ W := fun hmem ↦ hb₀_mem (hg₁_ann ▸ hW_le_g' hmem)
      have hinf_b₀ : Vb₀ ⊓ A.subspace penIdx = W ⊔ Submodule.span F {b₀} := by
        rw [show Vb₀ = annihilatorSubspace g₁ ⊔ Submodule.span F {b₀} from by
          dsimp only [Vb₀]; rw [wedgeTruncate_def, annihilatorSubspace_ofEq hw, hpair.2],
          sup_comm, sup_inf_assoc_of_le _
            (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hB_le hb₀B))),
          hVg₁_inf, sup_comm]
      have hdim_inf_b₀ : Module.finrank F ↥(Vb₀ ⊓ A.subspace penIdx) = α penIdx - ℓ + 1 := by
        have hmod := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span F {b₀})
        have hb₀0 : b₀ ≠ 0 := fun h0 ↦ hb₀_not_W (h0 ▸ W.zero_mem)
        rw [inf_span_singleton_eq_bot_of_notMem hb₀_not_W, finrank_bot, add_zero, hW_dim,
          finrank_span_singleton hb₀0] at hmod; rwa [hinf_b₀]
      ext U; rw [schubertEval_apply, Pi.zero_apply,
        evalOnBasis_pluckerRep_eq_zero_iff_of_isDecomposable b hℓ hb₀_dec U.1]
      have hmod :=
        Submodule.finrank_sup_add_finrank_inf_eq (Vb₀ ⊓ A.subspace penIdx) U.1.submodule
      have hsup_dim :=
        (Submodule.finrank_mono (sup_le (inf_le_right : Vb₀ ⊓ A.subspace penIdx ≤ _)
          (by simpa [A', penIdx, partialFlagTruncate_subspace] using
            le_last_of_mem_schubertVariety U.2 hℓ_pos :
            U.1.submodule ≤ A.subspace penIdx))).trans_eq (A.finrank_subspace penIdx)
      rw [hdim_inf_b₀, U.1.finrank_submodule] at hmod
      have hidx := α.index_add_one_le penIdx; have hpen : penIdx.1 = ℓ - 1 := rfl; intro hbot
      have hsub : (Vb₀ ⊓ A.subspace penIdx) ⊓ U.1.submodule = ⊥ :=
        le_bot_iff.mp (hbot ▸ inf_le_inf_right _ inf_le_left)
      rw [hsub, finrank_bot, add_zero] at hmod; omega
  have hg₁_eval : schubertEval A' b hℓ (wedgeTruncate α g₁ x₀) =
      schubertEval A' b hℓ (wedgeTruncate α f x₀) := by
    rw [← zero_add (schubertEval A' b hℓ (wedgeTruncate α g₁ x₀)), ← hclaim_b₀,
      ← map_add, ← wedgeTruncate_add_right, hg₁_wedge, hg_eval]
  have hx₀_not_g₁ : (x₀ : V) ∉ annihilatorSubspace g₁ := fun hmem ↦ by
    have h0' : wedgeTruncate α g₁ x₀ = 0 := by
      rw [wedgeTruncate_def, (mem_annihilatorSubspace_iff g₁ x₀).mp hmem, map_zero]
    rw [h0', map_zero] at hg₁_eval; exact hx₀ ((mem_schubertKernelSubspace_iff A b hℓ f x₀).mpr
      ⟨x₀.2, by simpa [wedgeTruncate_def] using hg₁_eval.symm⟩)
  have hE_codim : Module.finrank F (A.subspace (Fin.last ℓ)) = Module.finrank F E + 1 := by
    rw [schubertCodimE_def] at ht1
    have := Submodule.finrank_mono (schubertKernelSubspace_le_last A b hℓ f)
    change Module.finrank F (A.subspace (Fin.last ℓ)) - Module.finrank F E = 1 at ht1; omega
  obtain ⟨V', hEV', _, hEA_sup, hinfV', hsupV', _⟩ := exists_hyperplane_complement_of_le_codim_one
    (schubertKernelSubspace_le_last A b hℓ f) hE_codim x₀.2 hx₀
  have hc : IsCompl V' (Submodule.span F {(x₀ : V)}) :=
    ⟨disjoint_iff.mpr hinfV', codisjoint_iff.mpr hsupV'⟩
  let πV' := (LinearMap.fst F V' _).comp (V'.prodEquivOfIsCompl _ hc).symm.toLinearMap
  let π := V'.subtype.comp πV'
  have hπ_sub : ∀ y : V, y - π y ∈ Submodule.span F {(x₀ : V)} := fun y ↦ by
    let z := (V'.prodEquivOfIsCompl (Submodule.span F {(x₀ : V)}) hc).symm y
    have hsum := Submodule.coe_prodEquivOfIsCompl' V' (Submodule.span F {(x₀ : V)}) hc z
    rw [LinearEquiv.apply_symm_apply] at hsum
    rw [show y - π y = (z.2 : V) from by change y - (z.1 : V) = _; rw [hsum, add_sub_cancel_left]]
    exact z.2.2
  have hπ_ker : LinearMap.ker π = Submodule.span F {(x₀ : V)} := by
    ext y; simp only [LinearMap.mem_ker, π, LinearMap.comp_apply, Submodule.coe_subtype,
      ZeroMemClass.coe_eq_zero, πV', LinearEquiv.coe_toLinearMap, LinearMap.fst_apply]
    exact Submodule.prodEquivOfIsCompl_symm_apply_fst_eq_zero V' _ hc
  obtain ⟨v, hv_li, hv_eq⟩ :=
    (isDecomposable_iff_exists_linearIndependent_of_one_le (by omega) g₁).mp hg₁_dec
  let v' : Fin (m - (ℓ + 1)) → V := π ∘ v
  have hv'_li : LinearIndependent F v' := Fintype.linearIndependent_iff.mpr fun c hc ↦ by
    have hker : ∑ i, c i • v i ∈ LinearMap.ker π := by
      rw [LinearMap.mem_ker, map_sum]; simp_rw [map_smul]; exact hc
    have hspan : ∑ i, c i • v i ∈ annihilatorSubspace g₁ := by
      rw [← hv_eq, annihilatorSubspace_ιMulti hv_li]
      exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    exact Fintype.linearIndependent_iff.mp hv_li c ((Submodule.mem_bot F).mp
      (inf_span_singleton_eq_bot_of_notMem hx₀_not_g₁ ▸ ⟨hspan, hπ_ker ▸ hker⟩))
  let h : ⋀[F]^(m - (ℓ + 1)) V := exteriorPower.ιMulti F (m - (ℓ + 1)) v'
  have hh_eval_x₀ : schubertEval A' b hℓ (wedgeTruncate α f x₀) =
      schubertEval A' b hℓ (wedgeTruncate α h x₀) := by
    rw [← hg₁_eval]; congr 1
    rw [wedgeTruncate_def, wedgeTruncate_def, ← hv_eq, wedgeVec_ιMulti, wedgeVec_ιMulti]; congr 1
    exact Submodule.ιMulti_eq_of_sub_mem (Submodule.span F {(x₀ : V)}) {Fin.last (m - (ℓ + 1))}
      (by rw [Finset.card_singleton]; exact finrank_span_singleton_le _)
      (fun i hi ↦ by rw [Finset.mem_singleton] at hi; subst hi; simp)
      (fun i hi ↦ by rw [Finset.mem_singleton] at hi; subst hi; simp)
      (fun i hi ↦ by
        rw [Finset.mem_singleton] at hi; obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hi
        simpa [v'] using hπ_sub (v j))
  refine ⟨h, isDecomposable_ιMulti_of_linearIndependent hv'_li, ?_⟩
  ext L; rw [schubertEval_apply, schubertEval_apply]
  obtain ⟨vL, cL, vE, lam, hvL_li, hvL_A, hcL0, hvE, hsplit⟩ :=
    schubertVariety_basis_split L hEA_sup.ge
  have hvL_cast_li := hvL_li.comp _ (Fin.castSucc_injective ℓ)
  have hvL_cast_A : ∀ i : Fin ℓ, (vL ∘ Fin.castSucc) i ∈ A'.subspace i := fun i ↦ by
    dsimp only [A']; rw [partialFlagTruncate_subspace]; exact hvL_A i.castSucc
  let P' := exteriorPower.ιMulti F ℓ (vL ∘ Fin.castSucc)
  have hPE_f := evalOnBasis_wedgeVec_eq_zero_of_mem_ker A b hℓ f hvE hvL_cast_li hvL_cast_A
  have hPE_h : evalOnBasis b α.le_of_dimensionSeq h (wedgeVec P' vE) = 0 := by
    rw [show h = exteriorPower.map (m - (ℓ + 1)) V'.subtype (exteriorPower.ιMulti F (m - (ℓ + 1))
      fun i ↦ ⟨v' i, (πV' (v i)).2⟩) from by rw [exteriorPower.map_apply_ιMulti]; rfl,
      wedgeVec_ιMulti]
    exact evalOnBasis_map_eq_zero_of_mem_proper b (by omega) α.le_of_dimensionSeq _
      (fun i ↦ i.lastCases (by simpa using hEV' hvE) fun j ↦ by
        simpa using hEV' (hA_sub_E (A.mono (Fin.le_def.mpr
          (by change j.1 ≤ ℓ - 1; have := j.2; omega)) (hvL_A j.castSucc))))
  have hPx_eq := evalOnBasis_wedgeVec_eq_of_schubertEval_wedgeTruncate_eq A b hℓ hh_eval_x₀
    hvL_cast_li hvL_cast_A
  apply mul_left_cancel₀ hcL0; rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, hsplit,
    map_add, map_add, map_smul, map_smul, hPE_f, hPE_h, hPx_eq]

/-- **Theorem 3.4, Case 1** (minimum-weight form): if $1 \le \ell$, $\ell + 1 < m$,
$\mathrm{wt}(c_f) = q^{\delta(\alpha)}$, $t = 1$, and $c_{f \wedge x_0} = c_g$ for
$x_0 \in F$ and decomposable $g$, then $c_f = c_h$ for some completely decomposable $h$. -/
theorem exists_isDecomposable_of_minimum_weight_of_codimE_eq_one [Fintype F] [DecidableEq F]
    [FiniteDimensional F V] {ℓ m : ℕ} (hℓ_pos : 1 ≤ ℓ) (hℓm : ℓ + 1 < m)
    {α : DimensionSeq (ℓ + 1) m} (A : PartialFlag F V α) (b : Module.Basis (Fin m) F V)
    (hℓ : ℓ ≤ m) {f : ⋀[F]^(m - (ℓ + 1)) V}
    (hmin : hammingNorm (schubertEval A b α.le_of_dimensionSeq f) = Fintype.card F ^ α.delta)
    (ht1 : schubertCodimE A b hℓ f = 1)
    {x₀ : A.subspace (Fin.last ℓ)} (hx₀ : x₀ ∈ schubertActiveFinset A b hℓ f)
    {g : ⋀[F]^(m - ℓ) V} (hg_dec : IsDecomposable g)
    (hg_eval : schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x₀) =
      schubertEval (partialFlagTruncate A) b hℓ g) :
    ∃ h : ⋀[F]^(m - (ℓ + 1)) V, IsDecomposable h ∧
      schubertEval A b α.le_of_dimensionSeq f = schubertEval A b α.le_of_dimensionSeq h := by
  let A' := partialFlagTruncate A
  obtain ⟨hall_min, _⟩ := minimum_weight_schubertEval_properties hℓ_pos A b hℓ hmin
  have hg_min : hammingNorm (schubertEval A' b α.truncate.le_of_dimensionSeq g) =
      Fintype.card F ^ α.truncate.delta := by rw [← hg_eval]; exact hall_min x₀ hx₀
  exact exists_isDecomposable_of_codimE_eq_one hℓ_pos hℓm A b hℓ ht1
    ((mem_schubertActiveFinset_iff A b hℓ f x₀).mp hx₀)
    (isSchubertDecomposable_of_isDecomposable_of_minimum_weight A' b hg_dec hg_min) hg_eval

end CaseOne

section Lemma31

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

private lemma hyperplane_split_exterior {k₁ k₂ : ℕ} (hk : k₁ + 1 = k₂)
    (V' : Submodule F V) {e_last : V} (he0 : e_last ≠ 0)
    (hinf : V' ⊓ Submodule.span F {e_last} = ⊥)
    (hsup : V' ⊔ Submodule.span F {e_last} = ⊤) (f : ⋀[F]^k₂ V) :
    ∃ (f₁ : ⋀[F]^k₁ V') (f₂ : ⋀[F]^k₂ V'),
      f = LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) hk)
            (wedgeVec (exteriorPower.map k₁ V'.subtype f₁) e_last) +
          exteriorPower.map k₂ V'.subtype f₂ := by
  have hc : IsCompl V' (Submodule.span F {e_last}) :=
    ⟨disjoint_iff.mpr hinf, codisjoint_iff.mpr hsup⟩
  let ψ := LinearEquiv.toSpanNonzeroSingleton F V e_last he0
  let Φ : V ≃ₗ[F] V' × F :=
    (Submodule.prodEquivOfIsCompl V' _ hc).symm.trans ((LinearEquiv.refl F V').prodCongr ψ.symm)
  have hΦ_inl : Φ.symm.toLinearMap.comp (LinearMap.inl F V' F) = V'.subtype := by
    ext ⟨v, hv⟩; change ((Submodule.prodEquivOfIsCompl V' _ hc) (⟨v, hv⟩, ψ 0) : V) = v
    rw [Submodule.coe_prodEquivOfIsCompl' V' _ hc]; simp
  have hΦ_inr : Φ.symm.toLinearMap (LinearMap.inr F V' F 1) = e_last := by
    change ((Submodule.prodEquivOfIsCompl V' _ hc) ((0 : V'), ψ 1) : V) = e_last
    rw [Submodule.coe_prodEquivOfIsCompl' V' _ hc]; simp [ψ]
  let z := exteriorPower.map k₂ Φ.toLinearMap f
  let z' : ⋀[F]^(k₁ + 1) (V' × F) := LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· (V' × F)) hk.symm) z
  let c₁ : ⋀[F]^k₁ (V' × F) := ⟨CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm F (V' × F)))
    (LinearMap.snd F V' F) z'.1, TauCeti.ExteriorAlgebra.contractLeft_mem_exteriorPower _ z'.2⟩
  let f₁' := exteriorPower.map k₁ (LinearMap.fst F V' F) c₁
  let f₁ := (-1 : F) ^ k₁ • f₁'; let f₂ := exteriorPower.map k₂ (LinearMap.fst F V' F) z
  refine ⟨f₁, f₂, Subtype.ext ?_⟩
  have hmap := congrArg (ExteriorAlgebra.map Φ.symm.toLinearMap)
    (ExteriorAlgebra.map_inl_map_fst_add_ι_inr_mul_contractLeft_snd z'.1)
  have hz' : z'.1 = z.1 := coe_linearEquiv_ofEq_exteriorPower hk.symm z
  have hrhs : ExteriorAlgebra.map Φ.symm.toLinearMap z'.1 = f.1 := by
    rw [hz', ← exteriorPower.coe_map Φ.symm.toLinearMap z]
    dsimp only [z]; rw [← LinearMap.comp_apply, ← exteriorPower.map_comp,
      show Φ.symm.toLinearMap.comp Φ.toLinearMap = LinearMap.id from
        LinearMap.ext fun y ↦ Φ.symm_apply_apply y, exteriorPower.map_id, LinearMap.id_apply]
  have hf2_term : ExteriorAlgebra.map Φ.symm.toLinearMap
      (ExteriorAlgebra.map (LinearMap.inl F V' F)
        (ExteriorAlgebra.map (LinearMap.fst F V' F) z'.1)) =
      (exteriorPower.map k₂ V'.subtype f₂).1 := by
    rw [hz', ← exteriorPower.coe_map (LinearMap.fst F V' F) z]
    change ExteriorAlgebra.map Φ.symm.toLinearMap
      (ExteriorAlgebra.map (LinearMap.inl F V' F) f₂.1) = _
    rw [← exteriorPower.coe_map (LinearMap.inl F V' F) f₂,
      ← exteriorPower.coe_map Φ.symm.toLinearMap, ← LinearMap.comp_apply,
      ← exteriorPower.map_comp, hΦ_inl]
  have hf1_term : ExteriorAlgebra.map Φ.symm.toLinearMap
      (ExteriorAlgebra.ι F (LinearMap.inr F V' F 1) *
        ExteriorAlgebra.map (LinearMap.inl F V' F) (ExteriorAlgebra.map (LinearMap.fst F V' F)
          (CliffordAlgebra.contractLeft (Q := 0) (LinearMap.snd F V' F) z'.1))) =
      ((LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) hk) (wedgeVec
        (exteriorPower.map k₁ V'.subtype f₁) e_last) : ⋀[F]^k₂ V) : ExteriorAlgebra F V) := by
    rw [map_mul, ExteriorAlgebra.map_apply_ι, hΦ_inr]
    change ExteriorAlgebra.ι F e_last * ExteriorAlgebra.map Φ.symm.toLinearMap
      (ExteriorAlgebra.map (LinearMap.inl F V' F)
        (ExteriorAlgebra.map (LinearMap.fst F V' F) c₁.1)) = _
    rw [← exteriorPower.coe_map (LinearMap.fst F V' F) c₁]
    change ExteriorAlgebra.ι F e_last * ExteriorAlgebra.map Φ.symm.toLinearMap
      (ExteriorAlgebra.map (LinearMap.inl F V' F) f₁'.1) = _
    rw [← exteriorPower.coe_map (LinearMap.inl F V' F) f₁',
      ← exteriorPower.coe_map Φ.symm.toLinearMap, ← LinearMap.comp_apply,
      ← exteriorPower.map_comp, hΦ_inl, ExteriorAlgebra.ι_mul_eq_neg_one_pow_smul_mul
        (exteriorPower.map k₁ V'.subtype f₁').2 e_last, coe_linearEquiv_ofEq_exteriorPower hk,
      coe_wedgeVec_apply, show exteriorPower.map k₁ V'.subtype f₁ =
        (-1 : F) ^ k₁ • exteriorPower.map k₁ V'.subtype f₁' from map_smul _ _ _,
      Submodule.coe_smul, smul_mul_assoc]
  rw [map_add, hf2_term, hf1_term, hrhs] at hmap; change f.1 = _; rw [← hmap, add_comm]; rfl

/-- **Lemma 3.1 (`a`)**: if $1 \le \ell$, $\ell + 1 < m$, $\mathrm{wt}(c_f) = q^{\delta(\alpha)}$,
and $t \ge 2$, then $c_f = c_{f_1 \wedge e_{\mathrm{last}}}$ for some
$e_{\mathrm{last}} \in (E \cap A_{\ell+1}) \setminus A_\ell$, hyperplane $V' \ge A_\ell$
complementing $\langle e_{\mathrm{last}} \rangle$, and $f_1 \in \bigwedge^{m-1-(\ell+1)} V'$. -/
theorem exists_wedge_eq_of_minimum_weight_of_two_le_codimE [Fintype F] [DecidableEq F]
    [FiniteDimensional F V] {ℓ m : ℕ} (hℓ_pos : 1 ≤ ℓ) (hℓm : ℓ + 1 < m)
    {α : DimensionSeq (ℓ + 1) m} (A : PartialFlag F V α) (b : Module.Basis (Fin m) F V)
    (hℓ : ℓ ≤ m) {f : ⋀[F]^(m - (ℓ + 1)) V}
    (hmin : hammingNorm (schubertEval A b α.le_of_dimensionSeq f) = Fintype.card F ^ α.delta)
    (ht2 : 2 ≤ schubertCodimE A b hℓ f) :
    ∃ (e_last : V) (V' : Submodule F V) (f₁ : ⋀[F]^(m - 1 - (ℓ + 1)) V'),
      e_last ∈ schubertKernelSubspace A b hℓ f ∧ e_last ∈ A.subspace (Fin.last ℓ) ∧
      e_last ∉ A.subspace ⟨ℓ - 1, by omega⟩ ∧ A.subspace ⟨ℓ - 1, by omega⟩ ≤ V' ∧ e_last ∉ V' ∧
      V' ⊓ Submodule.span F {e_last} = ⊥ ∧ V' ⊔ Submodule.span F {e_last} = ⊤ ∧
      Module.finrank F V' = m - 1 ∧
      schubertEval A b α.le_of_dimensionSeq f = schubertEval A b α.le_of_dimensionSeq
        (LinearEquiv.ofEq _ _
          (congrArg (⋀[F]^· V) (by omega : m - 1 - (ℓ + 1) + 1 = m - (ℓ + 1)))
          (wedgeVec (exteriorPower.map (m - 1 - (ℓ + 1)) V'.subtype f₁) e_last)) := by
  let penIdx : Fin (ℓ + 1) := ⟨ℓ - 1, by omega⟩; set E := schubertKernelSubspace A b hℓ f
  have hdimV : Module.finrank F V = m := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  obtain ⟨_, hcases, _⟩ := minimum_weight_schubertEval_properties hℓ_pos A b hℓ hmin
  obtain ⟨htt', _, hstep⟩ := hcases.resolve_left (fun h ↦ by omega)
  have hE_dim_lt : Module.finrank F ↥(E ⊓ A.subspace penIdx) < Module.finrank F E := by
    have h1 := schubertCodimE_def A b hℓ f; have h2 := schubertCodimETrunc_def hℓ_pos A b hℓ f
    have hle1 := (Submodule.finrank_mono (schubertKernelSubspace_le_last A b hℓ f)).trans_eq
      (A.finrank_subspace _)
    have hle2 :=
      (Submodule.finrank_mono (inf_le_right : E ⊓ A.subspace penIdx ≤ A.subspace penIdx)).trans_eq
        (A.finrank_subspace _)
    change schubertCodimE A b hℓ f =
      Module.finrank F (A.subspace (Fin.last ℓ)) - Module.finrank F E at h1
    change schubertCodimETrunc hℓ_pos A b hℓ f =
      Module.finrank F (A.subspace penIdx) - Module.finrank F ↥(E ⊓ A.subspace penIdx) at h2
    rw [A.finrank_subspace] at h1 h2
    change schubertCodimETrunc hℓ_pos A b hℓ f = schubertCodimE A b hℓ f at htt'
    change α (Fin.last ℓ) = α penIdx + 1 at hstep; omega
  obtain ⟨e_last, he_E, he_not_inf⟩ := IsConcreteLE.not_le_iff_exists.mp fun hle ↦
    lt_irrefl _ (lt_of_le_of_lt (Submodule.finrank_mono hle) hE_dim_lt)
  have he_last : e_last ∈ A.subspace (Fin.last ℓ) :=
    schubertKernelSubspace_le_last A b hℓ f he_E
  have he_not_penult : e_last ∉ A.subspace penIdx := fun h ↦ he_not_inf ⟨he_E, h⟩
  obtain ⟨V', hAV', he_not_V', hpenult_sup, hinfV', hsupV', hdimV'⟩ :=
    exists_hyperplane_complement_of_le_codim_one (A.mono (Fin.mk_le_mk.mpr (by omega)))
      (by rw [A.finrank_subspace, A.finrank_subspace]; exact hstep) he_last he_not_penult
  have hdeg : m - 1 - (ℓ + 1) + 1 = m - (ℓ + 1) := by omega
  have he0 : e_last ≠ 0 := fun h0 ↦ he_not_penult (h0 ▸ (A.subspace penIdx).zero_mem)
  obtain ⟨f₁, f₂, hf_split⟩ := hyperplane_split_exterior hdeg V' he0 hinfV' hsupV' f
  have hf₂_zero : schubertEval A b α.le_of_dimensionSeq
      (exteriorPower.map (m - (ℓ + 1)) V'.subtype f₂) = 0 := by
    ext L; rw [schubertEval_apply, Pi.zero_apply]
    obtain ⟨vL, cL, v_pen, lam, hvL_li, hvL_A, hcL0, hv_pen, hsplit⟩ :=
      schubertVariety_basis_split L hpenult_sup.ge
    let P' := exteriorPower.ιMulti F ℓ (vL ∘ Fin.castSucc)
    have hP_pen : evalOnBasis b α.le_of_dimensionSeq
        (exteriorPower.map (m - (ℓ + 1)) V'.subtype f₂) (wedgeVec P' v_pen) = 0 := by
      rw [wedgeVec_ιMulti]
      exact evalOnBasis_map_eq_zero_of_mem_proper b (by omega) α.le_of_dimensionSeq f₂
        (fun i ↦ i.lastCases (by simpa using hAV' hv_pen) fun j ↦ by
          simpa using hAV' (A.mono (Fin.le_def.mpr
            (by change j.1 ≤ ℓ - 1; have := j.2; omega)) (hvL_A j.castSucc)))
    have hP_e : evalOnBasis b α.le_of_dimensionSeq
        (exteriorPower.map (m - (ℓ + 1)) V'.subtype f₂) (wedgeVec P' e_last) = 0 := by
      have hf_e := evalOnBasis_wedgeVec_eq_zero_of_mem_ker A b hℓ f he_E
        (hvL_li.comp _ (Fin.castSucc_injective ℓ))
        (fun i ↦ by rw [partialFlagTruncate_subspace]; exact hvL_A i.castSucc)
      have hterm_e := evalOnBasis_ofEq_wedgeVec_wedgeVec_eq_zero b α.le_of_dimensionSeq hdeg
        (exteriorPower.map (m - 1 - (ℓ + 1)) V'.subtype f₁) e_last P'
      rw [eq_sub_of_add_eq' hf_split.symm, map_sub, LinearMap.sub_apply, hf_e, hterm_e, sub_zero]
    apply mul_left_cancel₀ hcL0; rw [mul_zero, ← smul_eq_mul, ← map_smul, hsplit, map_add,
      map_smul, hP_pen, hP_e, smul_zero, add_zero]
  refine ⟨e_last, V', f₁, he_E, he_last, he_not_penult, hAV', he_not_V', hinfV', hsupV',
    by omega, ?_⟩
  conv_lhs => rw [hf_split, map_add, hf₂_zero, add_zero]

/-- **Lemma 3.1 (`a`), evaluation transfer**: for $L' \in G(\ell + 1, V')$,
$(f_1 \wedge e_{\mathrm{last}})(L') \ne 0$ in $V$ iff $f_1(L') \ne 0$ in $V'$. -/
theorem evalOnBasis_wedgeVec_map_pluckerRep_ne_zero_iff [FiniteDimensional F V] {ℓ m : ℕ}
    (hℓm : ℓ + 1 < m) (b : Module.Basis (Fin m) F V) {V' : Submodule F V}
    (b' : Module.Basis (Fin (m - 1)) F V') {e_last : V}
    (hsup : V' ⊔ Submodule.span F {e_last} = ⊤)
    (f₁ : ⋀[F]^(m - 1 - (ℓ + 1)) V') (L' : Grassmannian F (ℓ + 1) V') :
    evalOnBasis b (by omega : ℓ + 1 ≤ m)
        (LinearEquiv.ofEq _ _
          (congrArg (⋀[F]^· V) (by omega : m - 1 - (ℓ + 1) + 1 = m - (ℓ + 1)))
          (wedgeVec (exteriorPower.map (m - 1 - (ℓ + 1)) V'.subtype f₁) e_last))
        (pluckerRep (L'.map V'.subtype V'.injective_subtype)) ≠ 0 ↔
      evalOnBasis b' (by omega : ℓ + 1 ≤ m - 1) f₁ (pluckerRep L') ≠ 0 := by
  obtain ⟨b_e, hb_e_cast, hb_e_last⟩ := basis_snoc_of_isCompl (by omega : 1 ≤ m) b'
    (by rw [Module.finrank_eq_card_basis b', Fintype.card_fin]) hsup
    (by rw [Module.finrank_eq_card_basis b, Fintype.card_fin])
  let L := L'.map V'.subtype V'.injective_subtype
  let bL' := Module.finBasisOfFinrankEq F L'.submodule L'.finrank_submodule
  have huL_li := (bL'.linearIndependent.map' L'.submodule.subtype
    L'.submodule.ker_subtype).map' V'.subtype V'.ker_subtype
  obtain ⟨cL, hcL_eq, hcL_ne⟩ := exists_smul_pluckerRep_of_mem L fun i ↦
    Submodule.mem_map.mpr ⟨L'.submodule.subtype (bL' i), (bL' i).2, rfl⟩
  have hcL0 : cL ≠ 0 := hcL_ne huL_li
  have hmap_plucker : exteriorPower.map (ℓ + 1) V'.subtype (pluckerRep L') = cL • pluckerRep L :=
    by rw [pluckerRep_def, exteriorPower.map_apply_ιMulti]; exact hcL_eq
  have hdegf : m - 1 - (ℓ + 1) + 1 = m - (ℓ + 1) := by omega
  have hdeg_all : m - (ℓ + 1) + (ℓ + 1) = m := by omega
  have hdeg_sub : m - 1 - (ℓ + 1) + (ℓ + 1) = m - 1 := by omega
  let w₁ : ⋀[F]^(m - (ℓ + 1)) V := LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) hdegf)
    (wedgeVec (exteriorPower.map (m - 1 - (ℓ + 1)) V'.subtype f₁) e_last)
  let z' : ⋀[F]^(m - 1) V' := LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V') hdeg_sub)
    (exteriorPower.wedge F V' (m - 1 - (ℓ + 1)) (ℓ + 1) f₁ (pluckerRep L'))
  let r : F := evalOnBasis b' (by omega : ℓ + 1 ≤ m - 1) f₁ (pluckerRep L')
  have hz'_eq : z' = r • exteriorPower.ιMulti F (m - 1) b' := by
    obtain ⟨s, hs⟩ := b'.exists_smul_ιMulti_eq z'; suffices r = s by rw [this]; exact hs.symm
    dsimp only [r]; rw [evalOnBasis_def]; change b'.exteriorPowerTopEquiv z' = s
    rw [← hs, map_smul, b'.exteriorPowerTopEquiv_apply_ιMulti, b'.det_self, smul_eq_mul, mul_one]
  let z : ⋀[F]^m V := LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) hdeg_all)
    (exteriorPower.wedge F V (m - (ℓ + 1)) (ℓ + 1) w₁ (cL • pluckerRep L))
  have hz_eq : z = ((-1 : F) ^ (ℓ + 1) * r) • exteriorPower.ιMulti F m b_e := Subtype.ext <| by
    have hbe_eq : (exteriorPower.ιMulti F m b_e : ExteriorAlgebra F V) =
        (exteriorPower.ιMulti F (m - 1) (V'.subtype ∘ b') : ExteriorAlgebra F V) *
          ExteriorAlgebra.ι F e_last := by
      have hm1 : m - 1 + 1 = m := by omega
      have hb_eq : (b_e : Fin m → V) = Fin.snoc (V'.subtype ∘ b') e_last ∘ Fin.cast hm1.symm := by
        ext i; by_cases hi : i.1 < m - 1
        · rw [Function.comp_apply, show Fin.cast hm1.symm i = (⟨i.1, hi⟩ : Fin (m - 1)).castSucc
            from Fin.ext rfl, Fin.snoc_castSucc, Function.comp_apply]; exact hb_e_cast ⟨i.1, hi⟩
        · have hi_eq : i = ⟨m - 1, by omega⟩ := Fin.ext (by have := i.2; dsimp; omega)
          rw [Function.comp_apply, show Fin.cast hm1.symm i = Fin.last (m - 1) from
            Fin.ext (by rw [hi_eq]; rfl), Fin.snoc_last, hi_eq, hb_e_last]
      rw [← coe_wedgeVec_apply, wedgeVec_ιMulti]
      change (exteriorPower.ιMulti F m b_e : ExteriorAlgebra F V) = _
      rw [hb_eq, ← exteriorPower.ofEq_ιMulti hm1, coe_linearEquiv_ofEq_exteriorPower hm1]
    rw [coe_linearEquiv_ofEq_exteriorPower hdeg_all, exteriorPower.coe_wedge,
      coe_linearEquiv_ofEq_exteriorPower hdegf, coe_wedgeVec_apply, ← hmap_plucker,
      exteriorPower.coe_map, mul_assoc,
      ExteriorAlgebra.ι_mul_eq_neg_one_pow_smul_mul
        (exteriorPower.map (ℓ + 1) V'.subtype (pluckerRep L')).2 e_last,
      mul_smul_comm, ← mul_assoc, ← exteriorPower.coe_map, ← exteriorPower.coe_wedge,
      exteriorPower.wedge_map_apply, exteriorPower.coe_map,
      ← coe_linearEquiv_ofEq_exteriorPower hdeg_sub, ← exteriorPower.coe_map V'.subtype z',
      hz'_eq, map_smul, exteriorPower.map_apply_ιMulti, Submodule.coe_smul, smul_mul_assoc,
      Submodule.coe_smul, smul_smul, hbe_eq]
  have heval_be : cL * evalOnBasis b_e (by omega : ℓ + 1 ≤ m) w₁ (pluckerRep L) =
      (-1 : F) ^ (ℓ + 1) * r := by
    have h1 : evalOnBasis b_e (by omega : ℓ + 1 ≤ m) w₁ (cL • pluckerRep L) =
        b_e.exteriorPowerTopEquiv z := by rw [evalOnBasis_def]; rfl
    rw [map_smul, smul_eq_mul] at h1; rw [h1, hz_eq, map_smul,
      b_e.exteriorPowerTopEquiv_apply_ιMulti, b_e.det_self, smul_eq_mul, mul_one]
  rw [evalOnBasis_eq_det_mul b b_e (by omega : ℓ + 1 ≤ m) w₁ (pluckerRep L)]
  refine ⟨fun hne hr0 ↦ hne ?_, fun hr_ne h0 ↦ hr_ne ?_⟩
  · change r = 0 at hr0; rw [hr0, mul_zero] at heval_be
    rw [(mul_eq_zero.mp heval_be).resolve_left hcL0, mul_zero]
  · rw [(mul_eq_zero.mp h0).resolve_left (basis_det_ne_zero b b_e), mul_zero] at heval_be
    exact (mul_eq_zero.mp heval_be.symm).resolve_left (pow_ne_zero (ℓ + 1) (by norm_num))

/-- **Lemma 3.1 (`a`), submodule form**: for $L \le V'$ corresponding to $L' \in G(\ell + 1, V')$,
$(f_1 \wedge e_{\mathrm{last}})(L) \ne 0$ iff $f_1(L') \ne 0$. -/
theorem evalOnBasis_wedgeVec_map_pluckerRep_ne_zero_iff_of_le [FiniteDimensional F V] {ℓ m : ℕ}
    (hℓm : ℓ + 1 < m) (b : Module.Basis (Fin m) F V) {V' : Submodule F V}
    (b' : Module.Basis (Fin (m - 1)) F V') {e_last : V}
    (hsup : V' ⊔ Submodule.span F {e_last} = ⊤)
    (f₁ : ⋀[F]^(m - 1 - (ℓ + 1)) V') {L : Grassmannian F (ℓ + 1) V}
    {L' : Grassmannian F (ℓ + 1) V'} (hLL' : L'.submodule.map V'.subtype = L.submodule) :
    evalOnBasis b (by omega : ℓ + 1 ≤ m)
        (LinearEquiv.ofEq _ _
          (congrArg (⋀[F]^· V) (by omega : m - 1 - (ℓ + 1) + 1 = m - (ℓ + 1)))
          (wedgeVec (exteriorPower.map (m - 1 - (ℓ + 1)) V'.subtype f₁) e_last))
        (pluckerRep L) ≠ 0 ↔
      evalOnBasis b' (by omega : ℓ + 1 ≤ m - 1) f₁ (pluckerRep L') ≠ 0 := by
  have hLeq : L = L'.map V'.subtype V'.injective_subtype :=
    Grassmannian.ext (by simpa [Grassmannian.map_submodule] using hLL'.symm)
  rw [hLeq]; exact evalOnBasis_wedgeVec_map_pluckerRep_ne_zero_iff hℓm b b' hsup f₁ L'

end Lemma31

section Remark32

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

private lemma gap_lt_penult_of_step {ℓ m : ℕ} (hℓ_pos : 1 ≤ ℓ) {α : DimensionSeq (ℓ + 1) m}
    {k : Fin (ℓ + 1)} (hk : k.1 + 1 < ℓ + 1) (hgap : α.IsBlockEndpoint k)
    (hstep : α (Fin.last ℓ) = α ⟨ℓ - 1, by omega⟩ + 1) : k.1 < ℓ - 1 := by
  by_contra hnot; have h2 := (DimensionSeq.isBlockEndpoint_iff _ _).mp hgap hk
  rw [show (⟨k.1 + 1, hk⟩ : Fin (ℓ + 1)) = Fin.last ℓ from Fin.ext (by dsimp; omega),
    show k = ⟨ℓ - 1, by omega⟩ from Fin.ext (by dsimp; omega), hstep] at h2; omega

private lemma consecutive_above_gap {ℓ m : ℕ} {α : DimensionSeq (ℓ + 1) m} {k : Fin (ℓ + 1)}
    (hmax : ∀ j : Fin (ℓ + 1), k < j → j.1 + 1 < ℓ + 1 → ¬ α.IsBlockEndpoint j)
    {j p : Fin (ℓ + 1)} (hkj : k < j) (hjp : j ≤ p) : α p = α j + (p.1 - j.1) :=
  (α.eq_add_of_forall_not_isBlockEndpoint hjp fun r hjr hrp ↦
    hmax r (lt_of_lt_of_le hkj hjr) (by have := p.2; have : r.1 < p.1 := hrp; omega)).1

/-- **Remark 3.2 (`b`), flag construction**: for non-consecutive $\alpha$ with maximal interior
gap $k$, $\alpha_{\ell+1} = \alpha_\ell + 1$, and $A_\ell \le V'$, there exists a flag $A''$ in
$V'$ for `α.shiftAfterGap k hk hgap` with $A''_i = A_i$ ($i \le k$) and $A''_{\ell+1} = A_\ell$.
-/
theorem exists_partialFlag_shiftAfterGap [FiniteDimensional F V] {ℓ m : ℕ} (hℓ_pos : 1 ≤ ℓ)
    {α : DimensionSeq (ℓ + 1) m} (A : PartialFlag F V α)
    (k : Fin (ℓ + 1)) (hk : k.1 + 1 < ℓ + 1) (hgap : α.IsBlockEndpoint k)
    (hmax : ∀ j : Fin (ℓ + 1), k < j → j.1 + 1 < ℓ + 1 → ¬ α.IsBlockEndpoint j)
    (hstep : α (Fin.last ℓ) = α ⟨ℓ - 1, by omega⟩ + 1)
    (V' : Submodule F V) (hAV' : A.subspace ⟨ℓ - 1, by omega⟩ ≤ V') :
    ∃ A'' : PartialFlag F V' (α.shiftAfterGap k hk hgap),
      (∀ i ≤ k, (A''.subspace i).map V'.subtype = A.subspace i) ∧
      (A''.subspace (Fin.last ℓ)).map V'.subtype = A.subspace ⟨ℓ - 1, by omega⟩ := by
  have hk_lt := gap_lt_penult_of_step hℓ_pos hk hgap hstep; let k1 : Fin (ℓ + 1) := ⟨k.1 + 1, hk⟩
  let U := (A.subspace k).comap V'.subtype; let T := (A.subspace k1).comap V'.subtype
  have hAk_le_V' : A.subspace k ≤ V' :=
    (A.mono (Fin.le_def.mpr (by change k.1 ≤ ℓ - 1; omega))).trans hAV'
  have hAk1_le_V' : A.subspace k1 ≤ V' :=
    (A.mono (Fin.le_def.mpr (by change k.1 + 1 ≤ ℓ - 1; omega))).trans hAV'
  have hU_dim :=
    (Submodule.comapSubtypeEquivOfLe hAk_le_V').finrank_eq.trans (A.finrank_subspace k)
  have hT_dim :=
    (Submodule.comapSubtypeEquivOfLe hAk1_le_V').finrank_eq.trans (A.finrank_subspace k1)
  have hUT : U ≤ T :=
    Submodule.comap_mono (A.mono (Fin.le_def.mpr (by change k.1 ≤ k.1 + 1; omega)))
  have hgap_k : α k + 2 ≤ α k1 := (DimensionSeq.isBlockEndpoint_iff _ _).mp hgap hk
  let aT := U.comap T.subtype
  have haT_dim := (Submodule.comapSubtypeEquivOfLe hUT).finrank_eq.trans hU_dim
  obtain ⟨M₀, hM₀_dim, hM₀_inf⟩ := Submodule.exists_finrank_eq_add_and_inf_eq aT aT le_rfl
    (by rw [hT_dim, haT_dim]; omega : α k1 - 1 - α k ≤ Module.finrank F T - Module.finrank F aT)
  let M : Submodule F V' := M₀.map T.subtype
  have hU_le_M : U ≤ M := fun y hyU ↦
    ⟨⟨y, hUT hyU⟩, by have hya : (⟨y, hUT hyU⟩ : T) ∈ aT := hyU; exact (hM₀_inf ▸ hya).1, rfl⟩
  have hM_le_T : M ≤ T := Submodule.map_subtype_le T M₀
  have hM_dim : Module.finrank F M = α k1 - 1 := by
    rw [(Submodule.equivMapOfInjective T.subtype T.injective_subtype M₀).symm.finrank_eq,
      hM₀_dim, haT_dim]; omega
  let sub : Fin (ℓ + 1) → Submodule F V' := fun i ↦
    if i ≤ k then (A.subspace i).comap V'.subtype
    else if i = k1 then M else (A.subspace ⟨i.1 - 1, by omega⟩).comap V'.subtype
  have hsub_mono : Monotone sub := fun i j hij ↦ by
    dsimp only [sub]
    by_cases hi : i ≤ k <;> by_cases hj : j ≤ k <;> simp only [hi, hj, ↓reduceIte]
    · exact Submodule.comap_mono (A.mono hij)
    · by_cases hjk1 : j = k1 <;> simp only [hjk1, ↓reduceIte]
      · exact (Submodule.comap_mono (A.mono hi)).trans hU_le_M
      · have : j.1 ≠ k.1 + 1 := fun h ↦ hjk1 (Fin.ext h)
        have : i.1 ≤ k.1 := hi; have : k.1 < j.1 := lt_of_not_ge hj
        exact Submodule.comap_mono (A.mono (Fin.mk_le_mk.mpr (by omega)))
    · exact (hi (le_trans hij hj)).elim
    · by_cases hik1 : i = k1 <;> by_cases hjk1 : j = k1 <;> simp only [hik1, hjk1, ↓reduceIte]
      · exact le_rfl
      · have : k.1 < j.1 := lt_of_lt_of_le (lt_of_not_ge hi) hij
        have : j.1 ≠ k.1 + 1 := fun h ↦ hjk1 (Fin.ext h)
        exact hM_le_T.trans (Submodule.comap_mono (A.mono (Fin.le_def.mpr
          (by change k.1 + 1 ≤ j.1 - 1; omega))))
      · have : k.1 < i.1 := lt_of_not_ge hi; have : i.1 ≤ j.1 := hij
        have : j.1 = k.1 + 1 := congrArg Fin.val hjk1; exact (hik1 (Fin.ext (by omega))).elim
      · exact Submodule.comap_mono (A.mono (Fin.mk_le_mk.mpr (by have : i.1 ≤ j.1 := hij; omega)))
  have hsub_dim : ∀ i : Fin (ℓ + 1), Module.finrank F (sub i) = α.shiftAfterGap k hk hgap i := by
    have hfeq : ∀ {S₁ S₂ : Submodule F V'},
        S₁ = S₂ → Module.finrank F S₁ = Module.finrank F S₂ := fun h ↦ by subst h; rfl
    intro i; rw [DimensionSeq.shiftAfterGap_apply]; split_ifs with hi
    · have hAi : A.subspace i ≤ V' := (A.mono (Fin.le_def.mpr
        (by have : i.1 ≤ k.1 := hi; change i.1 ≤ ℓ - 1; omega))).trans hAV'
      rw [hfeq (show sub i = (A.subspace i).comap V'.subtype from
          by dsimp only [sub]; exact ite_eq_left_iff.mpr fun h ↦ (h hi).elim),
        (Submodule.comapSubtypeEquivOfLe hAi).finrank_eq, A.finrank_subspace]
    · by_cases hik1 : i = k1
      · subst hik1; rw [hfeq (show sub k1 = M from by
          dsimp only [sub]; exact (ite_eq_right_iff.mpr fun h ↦ (hi h).elim).trans
            (ite_eq_left_iff.mpr fun h ↦ (h rfl).elim)), hM_dim]
      · have : k.1 < i.1 := lt_of_not_ge hi; have : i.1 ≠ k.1 + 1 := fun h ↦ hik1 (Fin.ext h)
        have hAi1 : A.subspace ⟨i.1 - 1, by omega⟩ ≤ V' :=
          (A.mono (Fin.mk_le_mk.mpr (by have := i.2; omega))).trans hAV'
        have hconsec := consecutive_above_gap hmax (j := ⟨i.1 - 1, by omega⟩) (p := i)
          (Fin.mk_lt_mk.mpr (by omega)) (Fin.le_def.mpr (by change i.1 - 1 ≤ i.1; omega))
        dsimp at hconsec
        rw [hfeq (show sub i = (A.subspace ⟨i.1 - 1, by omega⟩).comap V'.subtype from by
          dsimp only [sub]; exact (ite_eq_right_iff.mpr fun h ↦ (hi h).elim).trans
            (ite_eq_right_iff.mpr fun h ↦ (hik1 h).elim)),
          (Submodule.comapSubtypeEquivOfLe hAi1).finrank_eq, A.finrank_subspace]; omega
  refine ⟨⟨sub, inferInstance, hsub_mono, hsub_dim⟩, fun i hi ↦ ?_, ?_⟩
  · have hAi := (A.mono (Fin.le_def.mpr
      (by have : i.1 ≤ k.1 := hi; change i.1 ≤ ℓ - 1; omega))).trans hAV'
    change (sub i).map V'.subtype = A.subspace i
    rw [show sub i = (A.subspace i).comap V'.subtype from
          ite_eq_left_iff.mpr fun h ↦ (h hi).elim,
        Submodule.map_comap_subtype, inf_of_le_right hAi]
  · have hnot : ¬ Fin.last ℓ ≤ k := Fin.not_le.mpr (Fin.mk_lt_mk.mpr (by omega))
    have hne : Fin.last ℓ ≠ k1 := fun h ↦ by simp [k1, Fin.ext_iff] at h; omega
    change (sub (Fin.last ℓ)).map V'.subtype = A.subspace ⟨ℓ - 1, by omega⟩
    dsimp only [sub]; simp only [hnot, hne, ↓reduceIte]
    rw [show (⟨(Fin.last ℓ).1 - 1, by omega⟩ : Fin (ℓ + 1)) = ⟨ℓ - 1, by omega⟩ from Fin.ext rfl,
      Submodule.map_comap_subtype, inf_of_le_right hAV']

/-- **Remark 3.2 (`b`), Schubert variety correspondence**: when $A_\ell \le V'$ and
$A_{\ell+1} \not\le V'$, $L \in G(\ell + 1, V')$ maps into $\Omega_\alpha(\ell + 1, m)$ iff
$L \in \Omega_{\alpha''}(\ell + 1, m - 1)$ with respect to $A''$. -/
theorem mem_schubertVariety_shiftAfterGap_iff [FiniteDimensional F V] {ℓ m : ℕ} (hℓ_pos : 1 ≤ ℓ)
    {α : DimensionSeq (ℓ + 1) m} (A : PartialFlag F V α)
    {k : Fin (ℓ + 1)} {hk : k.1 + 1 < ℓ + 1} {hgap : α.IsBlockEndpoint k}
    (hmax : ∀ j : Fin (ℓ + 1), k < j → j.1 + 1 < ℓ + 1 → ¬ α.IsBlockEndpoint j)
    (hstep : α (Fin.last ℓ) = α ⟨ℓ - 1, by omega⟩ + 1)
    {V' : Submodule F V} (hnot : ¬ (A.subspace (Fin.last ℓ) ≤ V'))
    (A'' : PartialFlag F V' (α.shiftAfterGap k hk hgap))
    (hA''_le : ∀ i ≤ k, (A''.subspace i).map V'.subtype = A.subspace i)
    (hA''_last : (A''.subspace (Fin.last ℓ)).map V'.subtype = A.subspace ⟨ℓ - 1, by omega⟩)
    (L : Grassmannian F (ℓ + 1) V') :
    L.map V'.subtype V'.injective_subtype ∈ schubertVariety A ↔ L ∈ schubertVariety A'' := by
  have hk_lt := gap_lt_penult_of_step hℓ_pos hk hgap hstep
  have hAV' : A.subspace ⟨ℓ - 1, by omega⟩ ≤ V' :=
    hA''_last ▸ Submodule.map_subtype_le V' (A''.subspace (Fin.last ℓ))
  have hinf_Alast : A.subspace (Fin.last ℓ) ⊓ V' = A.subspace ⟨ℓ - 1, by omega⟩ := by
    have hle : A.subspace ⟨ℓ - 1, by omega⟩ ≤ A.subspace (Fin.last ℓ) ⊓ V' :=
      le_inf (A.mono (Fin.mk_le_mk.mpr (by omega))) hAV'
    have hdim_lt : Module.finrank F ↥(A.subspace (Fin.last ℓ) ⊓ V') < α (Fin.last ℓ) :=
      A.finrank_subspace (Fin.last ℓ) ▸ Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_of_ne inf_le_left fun heq ↦ hnot (heq ▸ inf_le_right))
    have hdim_ge :=
      (A.finrank_subspace ⟨ℓ - 1, by omega⟩).symm.trans_le (Submodule.finrank_mono hle)
    exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [A.finrank_subspace]; omega)).symm
  let LV := L.map V'.subtype V'.injective_subtype
  have hdim_le : ∀ i ≤ k,
      Module.finrank F ↥(LV.submodule ⊓ A.subspace i) =
        Module.finrank F ↥(L.submodule ⊓ A''.subspace i) := by
    intro i hi
    rw [← show (L.submodule ⊓ A''.subspace i).map V'.subtype =
        LV.submodule ⊓ A.subspace i from by
      rw [Submodule.map_inf _ V'.injective_subtype, hA''_le i hi]; rfl]
    exact (Submodule.equivMapOfInjective V'.subtype V'.injective_subtype _).symm.finrank_eq
  rw [mem_schubertVariety_iff_isBlockEndpoint, mem_schubertVariety_iff_isBlockEndpoint]
  constructor
  · intro hLV p hp''
    by_cases hplast : p = Fin.last ℓ
    · subst hplast
      have hLV_pen : LV.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩ := hinf_Alast ▸ le_inf
        (le_last_of_mem_schubertVariety ((mem_schubertVariety_iff_isBlockEndpoint A LV).mpr hLV)
          (by omega)) (Submodule.map_subtype_le V' L.submodule)
      have hL_last : L.submodule ≤ A''.subspace (Fin.last ℓ) :=
        (Submodule.map_le_map_iff_of_injective V'.injective_subtype _ _).mp (hA''_last ▸ hLV_pen)
      rw [inf_of_le_left hL_last, L.finrank_submodule]; dsimp; omega
    · have hp_lt := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp p.2) (fun heq ↦ hplast (Fin.ext heq))
      have hp_le_k : p ≤ k := by_contra fun hnot_le ↦ by
        have hno := hmax p (lt_of_not_ge hnot_le) (by omega)
        have h1 := (DimensionSeq.isBlockEndpoint_iff _ _).mp hp'' (by omega)
        have hnot2 : ¬ (⟨p.1 + 1, by omega⟩ : Fin (ℓ + 1)) ≤ k := Fin.not_le.mpr
          (Fin.mk_lt_mk.mpr (by have : k.1 < p.1 := lt_of_not_ge hnot_le; omega))
        simp only [DimensionSeq.shiftAfterGap_apply, hnot_le, hnot2, ↓reduceIte] at h1
        obtain ⟨_, _⟩ := (α.not_isBlockEndpoint_iff p).mp hno; have := α.pos p; omega
      have hp_bp : α.IsBlockEndpoint p := by
        by_cases hpk : p = k
        · subst hpk; exact hgap
        · have hlt : p.1 + 1 ≤ k.1 := Nat.lt_of_le_of_ne hp_le_k (fun heq ↦ hpk (Fin.ext heq))
          rw [DimensionSeq.isBlockEndpoint_iff]; intro hp1
          simpa [DimensionSeq.shiftAfterGap_apply, hp_le_k,
            (Fin.mk_le_mk.mpr hlt : (⟨p.1 + 1, hp1⟩ : Fin (ℓ + 1)) ≤ k)] using
            (DimensionSeq.isBlockEndpoint_iff _ _).mp hp'' hp1
      rw [← hdim_le p hp_le_k]; exact hLV p hp_bp
  · intro hL p hp
    have hLV_pen : LV.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩ := hA''_last ▸ Submodule.map_mono
      (le_last_of_mem_schubertVariety ((mem_schubertVariety_iff_isBlockEndpoint A'' L).mpr hL)
        (by omega))
    by_cases hplast : p = Fin.last ℓ
    · subst hplast; rw [inf_of_le_left (hLV_pen.trans (A.mono (Fin.le_def.mpr
        (by change ℓ - 1 ≤ ℓ; omega)))), LV.finrank_submodule]; dsimp; omega
    · have hp_lt := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp p.2) (fun heq ↦ hplast (Fin.ext heq))
      have hp_le_k : p ≤ k := by_contra fun hnot_le ↦ hmax p (lt_of_not_ge hnot_le) (by omega) hp
      by_cases hpk : p = k
      · subst hpk; by_cases hp'' : (α.shiftAfterGap p hk hgap).IsBlockEndpoint p
        · rw [hdim_le p le_rfl]; exact hL p hp''
        · have hnot_val : α p + 2 = α ⟨p.1 + 1, hk⟩ := by
            obtain ⟨hlt, heq⟩ := ((α.shiftAfterGap p hk hgap).not_isBlockEndpoint_iff p).mp hp''
            have hp1_le' : ¬ (⟨p.1 + 1, hlt⟩ : Fin (ℓ + 1)) ≤ p :=
              Fin.not_le.mpr (Fin.mk_lt_mk.mpr (Nat.lt_succ_self p.1))
            simp only [DimensionSeq.shiftAfterGap_apply, le_rfl, hp1_le', ↓reduceIte] at heq
            have := (DimensionSeq.isBlockEndpoint_iff _ _).mp hgap hk; omega
          have hconsec := consecutive_above_gap hmax (j := ⟨p.1 + 1, hk⟩)
            (p := ⟨ℓ - 1, by omega⟩) (Fin.mk_lt_mk.mpr (Nat.lt_succ_self p.1))
            (Fin.mk_le_mk.mpr (by omega))
          have hmod := Submodule.finrank_sup_add_finrank_inf_eq LV.submodule (A.subspace p)
          have hsup_dim := (Submodule.finrank_mono
            (sup_le hLV_pen (A.mono (Fin.le_def.mpr (by change p.1 ≤ ℓ - 1; omega))))).trans_eq
              (A.finrank_subspace _)
          rw [LV.finrank_submodule, A.finrank_subspace] at hmod; dsimp at hconsec
          change p.1 + 1 ≤ Module.finrank F ↥(LV.submodule ⊓ A.subspace p); omega
      · have hlt : p.1 + 1 ≤ k.1 := Nat.lt_of_le_of_ne hp_le_k (fun heq ↦ hpk (Fin.ext heq))
        have hp'' : (α.shiftAfterGap k hk hgap).IsBlockEndpoint p := by
          rw [DimensionSeq.isBlockEndpoint_iff]; intro hp1
          simpa [DimensionSeq.shiftAfterGap_apply, hp_le_k,
            (Fin.mk_le_mk.mpr hlt : (⟨p.1 + 1, hp1⟩ : Fin (ℓ + 1)) ≤ k)] using
            (DimensionSeq.isBlockEndpoint_iff _ _).mp hp hp1
        rw [hdim_le p hp_le_k]; exact hL p hp''

end Remark32

section Lemma33

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

private lemma natCard_submodule_eq_pow [Fintype F] [FiniteDimensional F V] (U : Submodule F V) :
    Nat.card U = Fintype.card F ^ Module.finrank F U := by
  simp [Nat.card_congr (Module.finBasis F U).equivFun.toEquiv]

private lemma card_schubertActiveFinset_inter_penultimate_eq [Fintype F] [FiniteDimensional F V]
    {ℓ m : ℕ} (hℓ_pos : 1 ≤ ℓ) {α : DimensionSeq (ℓ + 1) m} (A : PartialFlag F V α)
    (b : Module.Basis (Fin m) F V) (hℓ : ℓ ≤ m) (f : ⋀[F]^(m - (ℓ + 1)) V) :
    (@Finset.filter _
        (fun x : A.subspace (Fin.last ℓ) ↦ (x : V) ∈ A.subspace ⟨ℓ - 1, by omega⟩)
        (Classical.decPred _) (schubertActiveFinset A b hℓ f)).card =
      Fintype.card F ^ (α ⟨ℓ - 1, by omega⟩ - schubertCodimETrunc hℓ_pos A b hℓ f) *
        (Fintype.card F ^ schubertCodimETrunc hℓ_pos A b hℓ f - 1) := by
  classical
  have : Finite V := Module.finite_of_finite F; cases nonempty_fintype V
  set A₁ := A.subspace ⟨ℓ - 1, by omega⟩; set E := schubertKernelSubspace A b hℓ f
  have hA_le : A₁ ≤ A.subspace (Fin.last ℓ) := A.mono (Fin.mk_le_mk.mpr (by omega))
  have hbij : (@Finset.filter _ (fun x : A.subspace (Fin.last ℓ) ↦ (x : V) ∈ A₁)
        (Classical.decPred _) (schubertActiveFinset A b hℓ f)).card =
      Fintype.card {y : A₁ // (y : V) ∉ E ⊓ A₁} := by
    rw [Fintype.card_subtype]
    refine Finset.card_bij' (fun x hx ↦ ⟨(x : V), ((@Finset.mem_filter _ _ (Classical.decPred _)
        _ _).mp hx).2⟩) (fun y _ ↦ ⟨(y : V), hA_le y.2⟩)
      (fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Submodule.mem_inf]
        exact fun h ↦ (mem_schubertActiveFinset_iff A b hℓ f x).mp
          ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hx).1 h.1)
      (fun y hy ↦ by
        rw [@Finset.mem_filter _ _ (Classical.decPred _)]
        exact ⟨(mem_schubertActiveFinset_iff A b hℓ f _).mpr fun hmem ↦
          (Finset.mem_filter.mp hy).2 ⟨hmem, y.2⟩, y.2⟩)
      (fun _ _ ↦ Subtype.ext rfl) (fun _ _ ↦ Subtype.ext rfl)
  set E₁ := (E ⊓ A₁).comap A₁.subtype
  have hE₁_dim : Module.finrank F E₁ =
      α ⟨ℓ - 1, by omega⟩ - schubertCodimETrunc hℓ_pos A b hℓ f := by
    have h1 := (Submodule.comapSubtypeEquivOfLe (inf_le_right : E ⊓ A₁ ≤ A₁)).finrank_eq
    have h2 := Submodule.finrank_mono (inf_le_right : E ⊓ A₁ ≤ A₁); rw [A.finrank_subspace] at h2
    rw [schubertCodimETrunc_def, A.finrank_subspace,
      show Module.finrank F E₁ = Module.finrank F ↥(E ⊓ A₁) from by simpa [E₁] using h1,
      Nat.sub_sub_self h2]
  have hcard_E₁ : Fintype.card {y : A₁ // (y : V) ∈ E ⊓ A₁} =
      Fintype.card F ^ (α ⟨ℓ - 1, by omega⟩ - schubertCodimETrunc hℓ_pos A b hℓ f) := by
    rw [← Nat.card_eq_fintype_card]; change Nat.card E₁ = _; rw [natCard_submodule_eq_pow, hE₁_dim]
  have ht'_le : schubertCodimETrunc hℓ_pos A b hℓ f ≤ α ⟨ℓ - 1, by omega⟩ :=
    by rw [schubertCodimETrunc_def, A.finrank_subspace]; exact Nat.sub_le _ _
  rw [hbij, Fintype.card_subtype_compl, ← Nat.card_eq_fintype_card, natCard_submodule_eq_pow,
    A.finrank_subspace, hcard_E₁]
  conv_lhs => arg 1; rw [show α ⟨ℓ - 1, by omega⟩ =
    (α ⟨ℓ - 1, by omega⟩ - schubertCodimETrunc hℓ_pos A b hℓ f) +
      schubertCodimETrunc hℓ_pos A b hℓ f by omega, pow_add]
  rw [Nat.mul_sub_left_distrib, mul_one]

/-- **Lemma 3.3 (`c`), nonvanishing**: under the setup of Lemma 3.1 (`a`) and Remark 3.2 (`b`),
the reduced codeword $c_{f_1} \in C_{\alpha''}(\ell + 1, m - 1)$ is nonzero. -/
theorem schubertEval_shiftAfterGap_ne_zero [Fintype F] [DecidableEq F]
    [FiniteDimensional F V] {ℓ m : ℕ} (hℓ_pos : 1 ≤ ℓ) (hℓm : ℓ + 1 < m)
    {α : DimensionSeq (ℓ + 1) m} (A : PartialFlag F V α) (b : Module.Basis (Fin m) F V)
    (hℓ : ℓ ≤ m) {f : ⋀[F]^(m - (ℓ + 1)) V}
    (hmin : hammingNorm (schubertEval A b α.le_of_dimensionSeq f) = Fintype.card F ^ α.delta)
    (ht2 : 2 ≤ schubertCodimE A b hℓ f)
    {k : Fin (ℓ + 1)} {hk : k.1 + 1 < ℓ + 1} {hgap : α.IsBlockEndpoint k}
    (hmax : ∀ j : Fin (ℓ + 1), k < j → j.1 + 1 < ℓ + 1 → ¬ α.IsBlockEndpoint j)
    {e_last : V} {V' : Submodule F V} {f₁ : ⋀[F]^(m - 1 - (ℓ + 1)) V'}
    (he_mem : e_last ∈ A.subspace (Fin.last ℓ))
    (he_not_penult : e_last ∉ A.subspace ⟨ℓ - 1, by omega⟩)
    (hsup : V' ⊔ Submodule.span F {e_last} = ⊤) (he_not_V' : e_last ∉ V')
    (heq_eval : schubertEval A b α.le_of_dimensionSeq f = schubertEval A b α.le_of_dimensionSeq
      (LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) (by omega : m - 1 - (ℓ + 1) + 1 = m - (ℓ + 1)))
        (wedgeVec (exteriorPower.map (m - 1 - (ℓ + 1)) V'.subtype f₁) e_last)))
    (b' : Module.Basis (Fin (m - 1)) F V') (A'' : PartialFlag F V' (α.shiftAfterGap k hk hgap))
    (hA''_le : ∀ i ≤ k, (A''.subspace i).map V'.subtype = A.subspace i)
    (hA''_last : (A''.subspace (Fin.last ℓ)).map V'.subtype = A.subspace ⟨ℓ - 1, by omega⟩) :
    schubertEval A'' b' (by omega : ℓ + 1 ≤ m - 1) f₁ ≠ 0 := by
  let penIdx : Fin (ℓ + 1) := ⟨ℓ - 1, by omega⟩
  obtain ⟨_, hcases, _⟩ := minimum_weight_schubertEval_properties hℓ_pos A b hℓ hmin
  obtain ⟨_, _, hstep⟩ := hcases.resolve_left (fun h ↦ by omega)
  have hnot_le_V' : ¬ (A.subspace (Fin.last ℓ) ≤ V') := fun hle ↦ he_not_V' (hle he_mem)
  have hAV' : A.subspace penIdx ≤ V' :=
    hA''_last ▸ Submodule.map_subtype_le V' (A''.subspace (Fin.last ℓ))
  have hpenult_sup := Submodule.sup_span_singleton_eq_of_le_of_finrank_eq
    (A.mono (Fin.mk_le_mk.mpr (by omega))) he_mem he_not_penult
    (by rw [A.finrank_subspace, A.finrank_subspace]; exact hstep)
  have hdeg : m - 1 - (ℓ + 1) + 1 = m - (ℓ + 1) := by omega
  let f_term : ⋀[F]^(m - (ℓ + 1)) V := LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) hdeg)
    (wedgeVec (exteriorPower.map (m - 1 - (ℓ + 1)) V'.subtype f₁) e_last)
  intro h0; have hf_ne : schubertEval A b α.le_of_dimensionSeq f ≠ 0 := by
    rw [← hammingNorm_ne_zero_iff, hmin]; exact pow_ne_zero _ Fintype.card_pos.ne'
  apply hf_ne; rw [heq_eval]; ext L; rw [schubertEval_apply, Pi.zero_apply]
  change evalOnBasis b α.le_of_dimensionSeq f_term (pluckerRep L.1) = 0
  have eval_zero_of_le_pen : ∀ M : Grassmannian F (ℓ + 1) V,
      M ∈ schubertVariety A → M.submodule ≤ A.subspace penIdx →
      evalOnBasis b α.le_of_dimensionSeq f_term (pluckerRep M) = 0 := fun M hM hM_pen ↦ by
    let M' : Grassmannian F (ℓ + 1) V' := ⟨M.submodule.comap V'.subtype, inferInstance,
      (Submodule.comapSubtypeEquivOfLe (hM_pen.trans hAV')).finrank_eq.trans M.finrank_submodule⟩
    have hMM' : M'.submodule.map V'.subtype = M.submodule := by
      change (M.submodule.comap V'.subtype).map V'.subtype = M.submodule
      rw [Submodule.map_comap_subtype, inf_of_le_right (hM_pen.trans hAV')]
    have hMeq : M = M'.map V'.subtype V'.injective_subtype :=
      Grassmannian.ext (by simpa [Grassmannian.map_submodule] using hMM'.symm)
    have hM'_mem : M' ∈ schubertVariety A'' :=
      (mem_schubertVariety_shiftAfterGap_iff hℓ_pos A hmax hstep hnot_le_V' A''
        hA''_le hA''_last M').mp (hMeq ▸ hM)
    exact not_not.mp fun hne ↦
      ((evalOnBasis_wedgeVec_map_pluckerRep_ne_zero_iff_of_le hℓm b b' hsup f₁ hMM').mp hne)
        (by simpa [schubertEval_apply] using congr_fun h0 ⟨M', hM'_mem⟩)
  obtain ⟨vL, cL, v_pen, lam, hvL_li, hvL_A, hcL0, hv_pen, hsplit⟩ :=
    schubertVariety_basis_split L hpenult_sup.ge
  let P' := exteriorPower.ιMulti F ℓ (vL ∘ Fin.castSucc)
  have hP_e := evalOnBasis_ofEq_wedgeVec_wedgeVec_eq_zero b α.le_of_dimensionSeq hdeg
    (exteriorPower.map (m - 1 - (ℓ + 1)) V'.subtype f₁) e_last P'
  have hP_pen : evalOnBasis b α.le_of_dimensionSeq f_term (wedgeVec P' v_pen) = 0 := by
    let w : Fin (ℓ + 1) → V := Fin.snoc (vL ∘ Fin.castSucc) v_pen; rw [wedgeVec_ιMulti]
    change evalOnBasis b α.le_of_dimensionSeq f_term (exteriorPower.ιMulti F (ℓ + 1) w) = 0
    by_cases hw_li : LinearIndependent F w
    · let M := mkGrassmannian (Submodule.span F (Set.range w))
        ((finrank_span_eq_card hw_li).trans (Fintype.card_fin (ℓ + 1)))
      have hM_pen : M.submodule ≤ A.subspace penIdx := by
        rw [submodule_mkGrassmannian, Submodule.span_le]; rintro y ⟨i, rfl⟩
        exact i.lastCases (by simpa [w] using hv_pen) fun j ↦ by
          simpa [w] using A.mono (Fin.le_def.mpr
            (by change j.1 ≤ ℓ - 1; have := j.2; omega)) (hvL_A j.castSucc)
      have hM0 := eval_zero_of_le_pen M (span_mem_schubertVariety_of_forall_mem A hw_li fun i ↦
        i.lastCases (by simpa [w] using A.mono (Fin.le_last _) hv_pen) fun j ↦ by
          simpa [w] using hvL_A j.castSucc) hM_pen
      obtain ⟨d, hd, _⟩ := exists_smul_pluckerRep_of_mem M (fun i ↦ Submodule.subset_span ⟨i, rfl⟩)
      rw [hd, map_smul, hM0, smul_zero]
    · rw [not_not.mp fun hne ↦ hw_li ((exteriorPower.ιMulti_ne_zero_iff w).mp hne), map_zero]
  apply mul_left_cancel₀ hcL0; rw [mul_zero, ← smul_eq_mul, ← map_smul, hsplit, map_add,
    map_smul, hP_pen, hP_e, smul_zero, add_zero]

/-- **Lemma 3.3 (`c`), minimum weight and codimension**: under Lemma 3.1 (`a`) and Remark 3.2
(`b`), $t = \ell + 1 - (k + 1)$ and $\mathrm{wt}(c_{f_1}) = q^{\delta(\alpha'')}$. -/
theorem minimum_weight_shiftAfterGap_of_two_le_codimE [Fintype F] [DecidableEq F]
    [FiniteDimensional F V] {ℓ m : ℕ} (hℓ_pos : 1 ≤ ℓ) (hℓm : ℓ + 1 < m)
    {α : DimensionSeq (ℓ + 1) m} (A : PartialFlag F V α) (b : Module.Basis (Fin m) F V)
    (hℓ : ℓ ≤ m) {f : ⋀[F]^(m - (ℓ + 1)) V}
    (hmin : hammingNorm (schubertEval A b α.le_of_dimensionSeq f) = Fintype.card F ^ α.delta)
    (ht2 : 2 ≤ schubertCodimE A b hℓ f)
    {k : Fin (ℓ + 1)} {hk : k.1 + 1 < ℓ + 1} {hgap : α.IsBlockEndpoint k}
    (hmax : ∀ j : Fin (ℓ + 1), k < j → j.1 + 1 < ℓ + 1 → ¬ α.IsBlockEndpoint j)
    {e_last : V} {V' : Submodule F V} {f₁ : ⋀[F]^(m - 1 - (ℓ + 1)) V'}
    (he_mem : e_last ∈ A.subspace (Fin.last ℓ))
    (he_not_penult : e_last ∉ A.subspace ⟨ℓ - 1, by omega⟩)
    (hsup : V' ⊔ Submodule.span F {e_last} = ⊤) (he_not_V' : e_last ∉ V')
    (heq_eval : schubertEval A b α.le_of_dimensionSeq f = schubertEval A b α.le_of_dimensionSeq
      (LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) (by omega : m - 1 - (ℓ + 1) + 1 = m - (ℓ + 1)))
        (wedgeVec (exteriorPower.map (m - 1 - (ℓ + 1)) V'.subtype f₁) e_last)))
    (b' : Module.Basis (Fin (m - 1)) F V') (A'' : PartialFlag F V' (α.shiftAfterGap k hk hgap))
    (hA''_le : ∀ i ≤ k, (A''.subspace i).map V'.subtype = A.subspace i)
    (hA''_last : (A''.subspace (Fin.last ℓ)).map V'.subtype = A.subspace ⟨ℓ - 1, by omega⟩) :
    schubertCodimE A b hℓ f = ℓ + 1 - (k.1 + 1) ∧
      hammingNorm (schubertEval A'' b' (by omega : ℓ + 1 ≤ m - 1) f₁) =
        Fintype.card F ^ (α.shiftAfterGap k hk hgap).delta := by
  classical
  have : Finite V := Module.finite_of_finite F; cases nonempty_fintype V
  have : Finite V' := Module.finite_of_finite F; cases nonempty_fintype V'
  set q := Fintype.card F; have hq : 2 ≤ q := Fintype.one_lt_card
  set t := schubertCodimE A b hℓ f; let penIdx : Fin (ℓ + 1) := ⟨ℓ - 1, by omega⟩
  obtain ⟨_, hcases, hrem⟩ := minimum_weight_schubertEval_properties hℓ_pos A b hℓ hmin
  obtain ⟨htt', _, hstep⟩ := hcases.resolve_left (fun h ↦ by omega)
  have hnot_le_V' : ¬ (A.subspace (Fin.last ℓ) ≤ V') := fun hle ↦ he_not_V' (hle he_mem)
  have hℓm' : ℓ + 1 ≤ m - 1 := by omega
  have hne_f₁ := schubertEval_shiftAfterGap_ne_zero hℓ_pos hℓm A b hℓ hmin ht2 hmax he_mem
    he_not_penult hsup he_not_V' heq_eval b' A'' hA''_le hA''_last
  have hwt_ge := minimumDistance_schubertCode A'' b' hℓm'
    (by rw [schubertCode_def]; exact LinearMap.mem_range_self _ _) hne_f₁
  let _ : Fintype (schubertSupport A b α.le_of_dimensionSeq f) := Fintype.ofFinite _
  let _ : Fintype (schubertSupport A'' b' hℓm' f₁) := Fintype.ofFinite _
  have hcard_supp : hammingNorm (schubertEval A'' b' hℓm' f₁) =
      Fintype.card (schubertSupport A'' b' hℓm' f₁) := by
    rw [hammingNorm, Finset.filter_congr_decidable, ← Finset.card_univ]
    exact Finset.card_bij' (fun L hL ↦ ⟨L.1, (mem_schubertSupport_iff A'' b' _ f₁ L.1).mpr
        ⟨L.2, by simpa [schubertEval_apply] using (Finset.mem_filter.mp hL).2⟩⟩)
      (fun L _ ↦ ⟨L.1, ((mem_schubertSupport_iff A'' b' _ f₁ L.1).mp L.2).1⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun L _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [schubertEval_apply]; exact ((mem_schubertSupport_iff A'' b' _ f₁ L.1).mp L.2).2⟩)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  let inj : schubertSupport A'' b' hℓm' f₁ →
      {L : schubertSupport A b α.le_of_dimensionSeq f // L.1.submodule ≤ A.subspace penIdx} :=
    fun L' ↦ by
      have hL' := (mem_schubertSupport_iff A'' b' _ f₁ L'.1).mp L'.2
      have hL_schub : L'.1.map V'.subtype V'.injective_subtype ∈ schubertVariety A :=
        (mem_schubertVariety_shiftAfterGap_iff hℓ_pos A hmax hstep hnot_le_V' A''
          hA''_le hA''_last L'.1).mpr hL'.1
      have hL_eval : evalOnBasis b α.le_of_dimensionSeq f
          (pluckerRep (L'.1.map V'.subtype V'.injective_subtype)) ≠ 0 := by
        have h1 := congr_fun heq_eval ⟨_, hL_schub⟩
        rw [schubertEval_apply, schubertEval_apply] at h1; simpa [h1] using
          (evalOnBasis_wedgeVec_map_pluckerRep_ne_zero_iff hℓm b b' hsup f₁ L'.1).mpr hL'.2
      exact ⟨⟨_, (mem_schubertSupport_iff A b _ f _).mpr ⟨hL_schub, hL_eval⟩⟩,
        hA''_last ▸ Submodule.map_mono (le_last_of_mem_schubertVariety hL'.1 (by omega))⟩
  have hθ₂_eq := card_schubertSupport_le_penultimate_of_minimum_weight hℓ_pos A b hℓ hmin ht2
  have hwt_le : hammingNorm (schubertEval A'' b' hℓm' f₁) ≤ q ^ (α.delta - t) := by
    rw [hcard_supp, ← hθ₂_eq, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective inj fun _ _ h ↦ Subtype.ext
      (Grassmannian.map_injective V'.subtype V'.injective_subtype (congrArg (fun x ↦ x.1.1) h))
  have hexp_le : α.delta - (ℓ + 1 - (k.1 + 1)) ≤ α.delta - t :=
    (Nat.pow_le_pow_iff_right hq).mp
      (by rw [← α.delta_shiftAfterGap k hk hgap]; exact hwt_ge.trans hwt_le)
  have ht_le_delta : t ≤ α.delta := by
    have hF₂ := card_schubertActiveFinset_inter_penultimate_eq hℓ_pos A b hℓ f
    rw [htt'] at hF₂; rw [hθ₂_eq, hF₂] at hrem
    have hqt_pos : 0 < q ^ t - 1 := by
      have : 2 ≤ q ^ t := le_trans hq (Nat.le_self_pow (by omega) q); omega
    have hexp_eq := Nat.pow_right_injective hq (Nat.eq_of_mul_eq_mul_right hqt_pos (by
      change q ^ (α.delta - t + ℓ) * (q ^ t - 1) =
        q ^ (α ⟨ℓ - 1, by omega⟩ - t + α.truncate.delta) * (q ^ t - 1)
      rw [pow_add, pow_add, mul_assoc (q ^ (α.delta - t)), hrem]; ring))
    have hdel := α.delta_eq_delta_truncate_add; have hidx := α.index_add_one_le ⟨ℓ - 1, by omega⟩
    have ht_le_pen : t ≤ α ⟨ℓ - 1, by omega⟩ := by
      change schubertCodimE A b hℓ f ≤ _
      rw [← htt', schubertCodimETrunc_def, A.finrank_subspace]; exact Nat.sub_le _ _
    dsimp at hidx; rw [hstep] at hdel; omega
  have hk_lt := gap_lt_penult_of_step hℓ_pos hk hgap hstep
  have hsub_le_delta : ℓ + 1 - (k.1 + 1) ≤ α.delta := by
    have hcnt : (Finset.univ.filter (fun j : Fin (ℓ + 1) ↦ k < j)).card = ℓ + 1 - (k.1 + 1) := by
      rw [← Fintype.card_fin (ℓ + 1 - (k.1 + 1)), ← Finset.card_univ]
      exact Finset.card_bij' (fun j _ ↦ ⟨j.1 - (k.1 + 1), by have := j.2; omega⟩)
        (fun s _ ↦ ⟨k.1 + 1 + s.1, by have := s.2; omega⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_lt_mk.mpr (by omega)⟩)
        (fun j hj ↦ Fin.ext (by have : k.1 < j.1 := (Finset.mem_filter.mp hj).2; dsimp; omega))
        (fun _ _ ↦ Fin.ext (by dsimp; omega))
    have hsum_le : ∑ _ ∈ Finset.univ.filter (fun j : Fin (ℓ + 1) ↦ k < j), 1 ≤ α.delta := by
      rw [α.delta_def]; refine (Finset.sum_le_sum fun j hj ↦ ?_).trans
        (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)
      have hmono := α.sub_index_mono (Fin.mk_le_mk.mpr (Finset.mem_filter.mp hj).2 :
        (⟨k.1 + 1, hk⟩ : Fin (ℓ + 1)) ≤ j)
      have hgap_k := (DimensionSeq.isBlockEndpoint_iff _ _).mp hgap hk
      have hidx_k := α.index_add_one_le k; dsimp at hmono hidx_k; omega
    simpa [hcnt] using hsum_le
  have ht_le : t ≤ ℓ + 1 - (k.1 + 1) := by omega
  have ht_eq : t = ℓ + 1 - (k.1 + 1) := by_contra fun hne ↦ by
    have ht_lt : t < ℓ + 1 - (k.1 + 1) := lt_of_le_of_ne ht_le hne
    have hsub_E := flagSubspaceOrBot_le_schubertKernelSubspace A b hℓ f (le_rfl : t ≤ t)
    rw [flagSubspaceOrBot_of_mem A (by omega) (by omega)] at hsub_E
    let mIdx : Fin (ℓ + 1) := ⟨ℓ + 1 - t - 1, by omega⟩
    have hm_lt : k < mIdx := Fin.mk_lt_mk.mpr (by omega)
    have hconsec' : α (Fin.last ℓ) = α mIdx + (ℓ - (ℓ + 1 - t - 1)) := by
      simpa [mIdx] using consecutive_above_gap hmax hm_lt (Fin.le_last mIdx)
    have hm_eq := A.finrank_subspace mIdx; have hl_eq := A.finrank_subspace (Fin.last ℓ)
    have hle := Submodule.finrank_mono (schubertKernelSubspace_le_last A b hℓ f)
    have ht_def : t = α (Fin.last ℓ) - Module.finrank F (schubertKernelSubspace A b hℓ f) :=
      hl_eq ▸ schubertCodimE_def A b hℓ f
    have hE_eq := Submodule.eq_of_le_of_finrank_eq hsub_E (by rw [hm_eq]; rw [hl_eq] at hle; omega)
    have hE_le_pen : schubertKernelSubspace A b hℓ f ≤ A.subspace ⟨ℓ - 1, by omega⟩ :=
      hE_eq ▸ A.mono (Fin.mk_le_mk.mpr (by omega))
    have ht'_val : schubertCodimETrunc hℓ_pos A b hℓ f = t - 1 := by
      rw [schubertCodimETrunc_def, inf_of_le_left hE_le_pen, ← hE_eq,
        A.finrank_subspace ⟨ℓ - 1, by omega⟩, A.finrank_subspace mIdx]
      have hp_eq : α ⟨ℓ - 1, by omega⟩ = α mIdx + ((ℓ - 1) - (ℓ + 1 - t - 1)) := by
        simpa [mIdx] using consecutive_above_gap hmax hm_lt
          (Fin.le_def.mpr (by change ℓ + 1 - t - 1 ≤ ℓ - 1; omega))
      change α ⟨ℓ - 1, by omega⟩ - α mIdx = t - 1; omega
    omega
  refine ⟨ht_eq, le_antisymm ?_ hwt_ge⟩
  rw [α.delta_shiftAfterGap k hk hgap, ← ht_eq]; exact hwt_le

/-- **Lemma 3.3 (`c`), codimension formula**: under the hypotheses of Lemma 3.1 (`a`) and Remark
3.2 (`b`), if $t = \codim_{A_{\ell+1}} E \ge 2$, then $t = \ell + 1 - (k + 1)$. -/
theorem codimE_eq_of_minimum_weight_of_two_le_codimE [Fintype F] [DecidableEq F]
    [FiniteDimensional F V] {ℓ m : ℕ} (hℓ_pos : 1 ≤ ℓ) (hℓm : ℓ + 1 < m)
    {α : DimensionSeq (ℓ + 1) m} (A : PartialFlag F V α) (b : Module.Basis (Fin m) F V)
    (hℓ : ℓ ≤ m) {f : ⋀[F]^(m - (ℓ + 1)) V}
    (hmin : hammingNorm (schubertEval A b α.le_of_dimensionSeq f) = Fintype.card F ^ α.delta)
    (ht2 : 2 ≤ schubertCodimE A b hℓ f)
    {k : Fin (ℓ + 1)} {hk : k.1 + 1 < ℓ + 1} {hgap : α.IsBlockEndpoint k}
    (hmax : ∀ j : Fin (ℓ + 1), k < j → j.1 + 1 < ℓ + 1 → ¬ α.IsBlockEndpoint j) :
    schubertCodimE A b hℓ f = ℓ + 1 - (k.1 + 1) := by
  obtain ⟨_, hcases, _⟩ := minimum_weight_schubertEval_properties hℓ_pos A b hℓ hmin
  obtain ⟨_, _, hstep⟩ := hcases.resolve_left (fun h ↦ by omega)
  obtain ⟨e_last, V', f₁, _, he_last, he_not_penult, hAV', he_not_V', _, hsupV', hdimV',
    heq_eval⟩ := exists_wedge_eq_of_minimum_weight_of_two_le_codimE hℓ_pos hℓm A b hℓ hmin ht2
  obtain ⟨A'', hA''_le, hA''_last⟩ :=
    exists_partialFlag_shiftAfterGap hℓ_pos A k hk hgap hmax hstep V' hAV'
  exact (minimum_weight_shiftAfterGap_of_two_le_codimE hℓ_pos hℓm A b hℓ hmin ht2 hmax
    he_last he_not_penult hsupV' he_not_V' heq_eval (Module.finBasisOfFinrankEq F V' hdimV')
    A'' hA''_le hA''_last).1

end Lemma33

end Papers.arxiv_2609_04916
