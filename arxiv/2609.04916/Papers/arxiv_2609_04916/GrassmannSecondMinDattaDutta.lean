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

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Projection
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.LinearIndependent.Fin

/-!
# Second-Minimum Dimension Sequence, Hyperplane Weight Lift, and Datta–Dutta Prop. 4.6

This module formalizes the dimension sequence $\theta$, the hyperplane kernel weight lift, and
Datta–Dutta Proposition 4.6 needed in Section 4 of Muskan Khaneja and Prasant Singh, *Minimum
Schubert Codewords and Second-Minimum Grassmann Codewords* (`arXiv:2609.04916v2`):

1. **Dimension sequence $\theta$**: `DimensionSeq.secondMinSeq`
   $\theta = (m - \ell - 1, m - \ell + 2, \dots, m) \in I(\ell, m)$,
   `DimensionSeq.delta_secondMinSeq` ($\delta(\theta) = \ell(m - \ell) - 2$), and
   `mem_schubertVariety_secondMinSeq_iff`.
2. **Hyperplane decomposition and Case 1 weight lift**: `exists_hyperplane_decomp`,
   `evalOnBasis_hyperplane_decomp_map_eq_zero_iff`, `exists_hyperplane_eval_decomp`,
   `exists_map_of_forall_grassmannian_eval_eq_zero`, and
   `hammingNorm_grassmannEval_hyperplane_lift`.
3. **Datta–Dutta Proposition 4.6**: `card_grassmannSupport_sdiff_schubertVariety_secondMinSeq`,
   `hammingNorm_grassmannEval_eq_schubertEval_add_of_hyperplane_min`, and
   `hammingNorm_schubertEval_secondMinSeq_of_hyperplane_min`.

## Main declarations

- `Papers.arxiv_2609_04916.DimensionSeq.secondMinSeq`
- `Papers.arxiv_2609_04916.DimensionSeq.delta_secondMinSeq`
- `Papers.arxiv_2609_04916.exists_map_of_forall_grassmannian_eval_eq_zero`
- `Papers.arxiv_2609_04916.hammingNorm_grassmannEval_hyperplane_lift`
- `Papers.arxiv_2609_04916.hammingNorm_schubertEval_secondMinSeq_of_hyperplane_min`

## Source correspondence

- Section 4 (`main.tex`, lines 524–614): dimension sequence
  $\theta$, Theorem `2a` Case 1 hyperplane lift, and cited Datta–Dutta Proposition 4.6.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_04916

open scoped BigOperators
open scoped Papers.arxiv_2609_04916

section SecondMinSeq

namespace DimensionSeq

/-- The dimension sequence $\theta = (m - \ell - 1, m - \ell + 2, \dots, m) \in I(\ell, m)$
used in the characterization of second-minimum weight Grassmann codewords (for $2 \le \ell$ and
$\ell + 2 \le m$). -/
def secondMinSeq (ℓ m : ℕ) (hℓ : 2 ≤ ℓ) (hm : ℓ + 2 ≤ m) : DimensionSeq ℓ m where
  seq i := if i.1 = 0 then m - ℓ - 1 else m - ℓ + (i.1 + 1)
  pos i := by split_ifs <;> omega
  le_m i := by have := i.2; split_ifs <;> omega
  strictMono i j hij := by
    have hij' : i.1 < j.1 := hij
    dsimp; split_ifs <;> omega

/-- Definitional unfolding of `DimensionSeq.secondMinSeq`. -/
theorem secondMinSeq_def (ℓ m : ℕ) (hℓ : 2 ≤ ℓ) (hm : ℓ + 2 ≤ m) :
    (secondMinSeq ℓ m hℓ hm).seq =
      fun i : Fin ℓ ↦ if i.1 = 0 then m - ℓ - 1 else m - ℓ + (i.1 + 1) := by
  rfl

/-- Entrywise evaluation of `DimensionSeq.secondMinSeq`. -/
@[simp, grind =]
theorem secondMinSeq_apply (ℓ m : ℕ) (hℓ : 2 ≤ ℓ) (hm : ℓ + 2 ≤ m) (i : Fin ℓ) :
    secondMinSeq ℓ m hℓ hm i = if i.1 = 0 then m - ℓ - 1 else m - ℓ + (i.1 + 1) := by
  rfl

/-- The dimension invariant $\delta(\theta)$ of `DimensionSeq.secondMinSeq ℓ m hℓ hm` equals
$\ell(m - \ell) - 2$. -/
@[simp, grind =]
theorem delta_secondMinSeq (ℓ m : ℕ) (hℓ : 2 ≤ ℓ) (hm : ℓ + 2 ≤ m) :
    (secondMinSeq ℓ m hℓ hm).delta = ℓ * (m - ℓ) - 2 := by
  obtain ⟨ℓ', rfl⟩ : ∃ ℓ', ℓ = ℓ' + 2 := ⟨ℓ - 2, by omega⟩
  rw [delta_def, Fin.sum_univ_succ]
  have hhead : secondMinSeq (ℓ' + 2) m hℓ hm 0 - ((0 : Fin (ℓ' + 2)).1 + 1) =
      m - (ℓ' + 2) - 2 := by
    simp only [secondMinSeq_apply, Fin.val_zero, ↓reduceIte]; omega
  have htail :
      (∑ i : Fin (ℓ' + 1),
        (secondMinSeq (ℓ' + 2) m hℓ hm i.succ - (i.succ.1 + 1))) =
        (ℓ' + 1) * (m - (ℓ' + 2)) := by
    have hconst : ∀ i : Fin (ℓ' + 1),
        secondMinSeq (ℓ' + 2) m hℓ hm i.succ - (i.succ.1 + 1) = m - (ℓ' + 2) := fun i ↦ by
      simp only [secondMinSeq_apply, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceIte]
      omega
    rw [Finset.sum_congr rfl fun i _ ↦ hconst i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  rw [hhead, htail]
  have h2 : 2 ≤ m - (ℓ' + 2) := by omega
  have hmul : (ℓ' + 2) * (m - (ℓ' + 2)) = (m - (ℓ' + 2)) + (ℓ' + 1) * (m - (ℓ' + 2)) := by ring
  omega

end DimensionSeq

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

private def mkGrassmannian [FiniteDimensional F V] {ℓ : ℕ} (U : Submodule F V)
    (h : Module.finrank F U = ℓ) : Grassmannian F ℓ V :=
  ⟨U, inferInstance, h⟩

@[simp]
private lemma submodule_mkGrassmannian [FiniteDimensional F V] {ℓ : ℕ} (U : Submodule F V)
    (h : Module.finrank F U = ℓ) : (mkGrassmannian U h).submodule = U := rfl

private lemma inf_span_singleton_eq_bot_of_notMem {p : Submodule F V} {x : V} (hx : x ∉ p) :
    p ⊓ Submodule.span F {x} = ⊥ := by
  rw [eq_bot_iff]; rintro y ⟨hyp, hyx⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hyx
  by_cases hc : c = 0
  · simp [hc]
  · exact (hx (by simpa [inv_smul_smul₀ hc] using p.smul_mem c⁻¹ hyp)).elim

private lemma linearIndependent_snoc_of_notMem_span {k : ℕ} {u : Fin k → V}
    (hu : LinearIndependent F u) {x : V} (hx : x ∉ Submodule.span F (Set.range u)) :
    LinearIndependent F (Fin.snoc u x) := by
  let ux : Fin (k + 1) → V := Fin.snoc u x
  change LinearIndependent F ux
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hsum := Fin.sum_univ_castSucc (fun i : Fin (k + 1) ↦ g i • ux i)
  simp only [ux, Fin.snoc_castSucc, Fin.snoc_last] at hsum
  rw [hg] at hsum
  have hlast : g (Fin.last k) = 0 := by
    by_contra hg0
    apply hx
    have h1 : g (Fin.last k) • x = -∑ i : Fin k, g i.castSucc • u i :=
      eq_neg_of_add_eq_zero_right hsum.symm
    have h2 : x = -(g (Fin.last k))⁻¹ • ∑ i : Fin k, g i.castSucc • u i := by
      calc x = (g (Fin.last k))⁻¹ • (g (Fin.last k) • x) := by rw [inv_smul_smul₀ hg0]
        _ = _ := by rw [h1, smul_neg, neg_smul]
    rw [h2]
    exact (Submodule.span F (Set.range u)).smul_mem _
      (Submodule.sum_mem _ fun i _ ↦ (Submodule.span F (Set.range u)).smul_mem _
        (Submodule.subset_span (Set.mem_range_self i)))
  rw [hlast, zero_smul, add_zero] at hsum
  intro i
  induction i using Fin.lastCases with
  | last => exact hlast
  | cast j =>
    exact (Fintype.linearIndependent_iff.mp hu) (fun r : Fin k ↦ g r.castSucc) hsum.symm j

/-- A subspace $L \in G(\ell, V)$ lies in the Schubert variety $\Omega_\theta(\ell, m)$ for
$\theta = (m - \ell - 1, m - \ell + 2, \dots, m)$ if and only if $L \cap A_1 \ne \{0\}$. -/
theorem mem_schubertVariety_secondMinSeq_iff [FiniteDimensional F V]
    {ℓ m : ℕ} (hℓ : 2 ≤ ℓ) (hm : ℓ + 2 ≤ m) (hdim : Module.finrank F V = m)
    (A : PartialFlag F V (DimensionSeq.secondMinSeq ℓ m hℓ hm)) (L : Grassmannian F ℓ V) :
    L ∈ schubertVariety A ↔ L.submodule ⊓ A.subspace ⟨0, by omega⟩ ≠ ⊥ := by
  rw [mem_schubertVariety_iff]
  refine ⟨fun hL hbot ↦ ?_, fun hne i ↦ ?_⟩
  · have h1 := hL ⟨0, by omega⟩
    rw [hbot, finrank_bot] at h1
    omega
  · by_cases hi : i.1 = 0
    · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
      rw [hi0]
      exact Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hne)
    · have hmod := Submodule.finrank_sup_add_finrank_inf_eq L.submodule (A.subspace i)
      have hsup : Module.finrank F ↥(L.submodule ⊔ A.subspace i) ≤ m :=
        (Submodule.finrank_le _).trans_eq hdim
      rw [L.finrank_submodule, A.finrank_subspace, DimensionSeq.secondMinSeq_apply] at hmod
      simp only [hi, ↓reduceIte] at hmod
      omega

end SecondMinSeq

section HyperplaneLift

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

private lemma coe_linearEquiv_ofEq_exteriorPower {k₁ k₂ : ℕ} (hk : k₁ = k₂) (w : ⋀[F]^k₁ V) :
    ((LinearEquiv.ofEq (⋀[F]^k₁ V) (⋀[F]^k₂ V) (congrArg (⋀[F]^· V) hk) w : ⋀[F]^k₂ V) :
      ExteriorAlgebra F V) = (w : ExteriorAlgebra F V) := by
  subst hk; rfl

private lemma pluckerRep_map_subtype {ℓ : ℕ} (W : Submodule F V) (L : Grassmannian F ℓ W) :
    ∃ c : F, c ≠ 0 ∧
      exteriorPower.map ℓ W.subtype (pluckerRep L) =
        c • pluckerRep (L.map W.subtype W.injective_subtype) := by
  let bL := Module.finBasisOfFinrankEq F L.submodule L.finrank_submodule
  let u : Fin ℓ → V := W.subtype ∘ L.submodule.subtype ∘ bL
  have hu_li : LinearIndependent F u :=
    (bL.linearIndependent.map' L.submodule.subtype L.submodule.ker_subtype).map'
      W.subtype W.ker_subtype
  have hu_mem : ∀ i : Fin ℓ, u i ∈ (L.map W.subtype W.injective_subtype).submodule := fun i ↦ by
    rw [Grassmannian.map_submodule]; exact Submodule.mem_map_of_mem (bL i).2
  obtain ⟨c, hc_eq, hc_ne⟩ := exists_smul_pluckerRep_of_mem _ hu_mem
  refine ⟨c, hc_ne hu_li, ?_⟩
  rw [pluckerRep_def, exteriorPower.map_apply_ιMulti]
  exact hc_eq

private lemma exists_wedgeLeft_add_map_of_hyperplane [FiniteDimensional F V] {m k : ℕ}
    (hm : 1 ≤ m) (hdimV : Module.finrank F V = m) (W : Submodule F V)
    (bW : Module.Basis (Fin (m - 1)) F W) {e_m : V} (he_m : e_m ∉ W)
    (f : ⋀[F]^(k + 1) V) :
    ∃ (f₁ : ⋀[F]^k W) (f₂ : ⋀[F]^(k + 1) W),
      f = TauCeti.ExteriorAlgebra.wedgeLeft e_m k (exteriorPower.map k W.subtype f₁) +
        exteriorPower.map (k + 1) W.subtype f₂ := by
  classical
  let m' := m - 1
  have hm_eq : m' + 1 = m := Nat.sub_add_cancel hm
  let bW' : Module.Basis (Fin m') F W := bW
  let v : Fin (m' + 1) → V := Fin.snoc (W.subtype ∘ bW') e_m
  have hv_li : LinearIndependent F v := by
    refine linearIndependent_snoc_of_notMem_span
      (bW'.linearIndependent.map' W.subtype W.ker_subtype) ?_
    rw [Set.range_comp, ← Submodule.map_span, bW'.span_eq, Submodule.map_top,
      Submodule.range_subtype]
    exact he_m
  have hspan : ⊤ ≤ Submodule.span F (Set.range v) := by
    rw [Submodule.eq_top_of_finrank_eq
      ((finrank_span_eq_card hv_li).trans (by rw [Fintype.card_fin, hdimV, hm_eq]))]
  let e : Module.Basis (Fin (m' + 1)) F V := Module.Basis.mk hv_li hspan
  have he_snoc : ∀ i : Fin (m' + 1), e i = v i := fun i ↦ Module.Basis.mk_apply hv_li hspan i
  have hbasis : ∀ t : Set.powersetCard (Fin (m' + 1)) (k + 1),
      ∃ (g₁ : ⋀[F]^k W) (g₂ : ⋀[F]^(k + 1) W),
        e.exteriorPower (k + 1) t =
          TauCeti.ExteriorAlgebra.wedgeLeft e_m k (exteriorPower.map k W.subtype g₁) +
            exteriorPower.map (k + 1) W.subtype g₂ := by
    intro t
    let σ := Set.powersetCard.ofFinEmbEquiv.symm t
    have hσ_mem : ∀ i : Fin (k + 1), σ i ∈ t.val := fun i ↦
      (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem t (σ i)).mp ⟨i, rfl⟩
    by_cases hlast : Fin.last m' ∈ t.val
    · obtain ⟨p, hp⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem t (Fin.last m')).mpr
        hlast
      have hp_last : p = Fin.last k := by
        by_contra hne
        have hlt : σ p < σ (Fin.last k) := σ.strictMono (lt_of_le_of_ne (Fin.le_last p) hne)
        have hle : σ (Fin.last k) ≤ Fin.last m' := Fin.le_last _
        rw [hp] at hlt; exact not_le_of_gt hlt hle
      subst hp_last
      have hlt_m' : ∀ i : Fin k, (σ i.castSucc).1 < m' := fun i ↦ by
        have hlt : σ i.castSucc < σ (Fin.last k) := σ.strictMono (Fin.castSucc_lt_last i)
        rw [hp] at hlt; exact hlt
      let u : Fin k → W := fun i ↦ bW' ⟨(σ i.castSucc).1, hlt_m' i⟩
      refine ⟨(-1 : F) ^ k • exteriorPower.ιMulti F k u, 0, ?_⟩
      rw [map_zero, add_zero, exteriorPower.basis_apply, exteriorPower.ιMulti_family]
      have hvec : e ∘ σ = Fin.snoc (W.subtype ∘ u) e_m := by
        ext i
        refine i.lastCases ?_ (fun j ↦ ?_)
        · rw [Function.comp_apply, Fin.snoc_last, he_snoc]
          have hp' : σ (Fin.last k) = Fin.last m' := hp
          rw [hp']; simp [v]
        · rw [Function.comp_apply, Fin.snoc_castSucc, he_snoc]
          have hcast : σ j.castSucc = (⟨(σ j.castSucc).1, hlt_m' j⟩ : Fin m').castSucc :=
            Fin.ext rfl
          dsimp only [v, u]; rw [hcast, Fin.snoc_castSucc]; rfl
      rw [hvec, ← wedgeVec_ιMulti, ← exteriorPower.map_apply_ιMulti, ← Subtype.coe_inj,
        coe_wedgeVec_apply, map_smul, map_smul, SetLike.val_smul,
        TauCeti.ExteriorAlgebra.coe_wedgeLeft_apply,
        ExteriorAlgebra.ι_mul_eq_neg_one_pow_smul_mul
          (exteriorPower.map k W.subtype (exteriorPower.ιMulti F k u)).2 e_m,
        smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
    · have hlt_m' : ∀ i : Fin (k + 1), (σ i).1 < m' := fun i ↦ by
        have hlt : σ i < Fin.last m' :=
          lt_of_le_of_ne (Fin.le_last (σ i)) fun h : σ i = Fin.last m' ↦ hlast (h ▸ hσ_mem i)
        exact hlt
      let u : Fin (k + 1) → W := fun i ↦ bW' ⟨(σ i).1, hlt_m' i⟩
      refine ⟨0, exteriorPower.ιMulti F (k + 1) u, ?_⟩
      rw [map_zero, map_zero, zero_add, exteriorPower.basis_apply, exteriorPower.ιMulti_family]
      have hvec : e ∘ σ = W.subtype ∘ u := by
        ext i
        rw [Function.comp_apply, he_snoc]
        have hcast : σ i = (⟨(σ i).1, hlt_m' i⟩ : Fin m').castSucc := Fin.ext rfl
        dsimp only [v, u]; rw [hcast, Fin.snoc_castSucc]; rfl
      rw [hvec, exteriorPower.map_apply_ιMulti]
  choose g₁ g₂ hg using hbasis
  refine ⟨∑ t : Set.powersetCard (Fin (m' + 1)) (k + 1),
      (e.exteriorPower (k + 1)).repr f t • g₁ t,
    ∑ t : Set.powersetCard (Fin (m' + 1)) (k + 1),
      (e.exteriorPower (k + 1)).repr f t • g₂ t, ?_⟩
  calc f = ∑ t : Set.powersetCard (Fin (m' + 1)) (k + 1),
          (e.exteriorPower (k + 1)).repr f t • e.exteriorPower (k + 1) t :=
        ((e.exteriorPower (k + 1)).sum_repr f).symm
    _ = ∑ t : Set.powersetCard (Fin (m' + 1)) (k + 1),
          (e.exteriorPower (k + 1)).repr f t •
            (TauCeti.ExteriorAlgebra.wedgeLeft e_m k (exteriorPower.map k W.subtype (g₁ t)) +
              exteriorPower.map (k + 1) W.subtype (g₂ t)) :=
        Finset.sum_congr rfl fun t _ ↦ by rw [hg t]
    _ = _ := by simp only [map_sum, map_smul, Finset.sum_add_distrib, smul_add]

/-- Hyperplane decomposition of an exterior $(m - \ell)$-form $f = e_m \wedge f_1 + f_2$ along a
hyperplane $W \le V$ and complementary vector $e_m \notin W$. -/
theorem exists_hyperplane_decomp [FiniteDimensional F V] {ℓ m : ℕ}
    (hℓm : ℓ < m) (hdimV : Module.finrank F V = m)
    (W : Submodule F V) (bW : Module.Basis (Fin (m - 1)) F W) {e_m : V} (he_m : e_m ∉ W)
    (f : ⋀[F]^(m - ℓ) V) :
    ∃ (f₁ : ⋀[F]^(m - ℓ - 1) W) (f₂ : ⋀[F]^(m - ℓ) W),
      f = LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) (by omega : m - ℓ - 1 + 1 = m - ℓ))
            (TauCeti.ExteriorAlgebra.wedgeLeft e_m (m - ℓ - 1)
              (exteriorPower.map (m - ℓ - 1) W.subtype f₁)) +
          exteriorPower.map (m - ℓ) W.subtype f₂ := by
  have hdeg : m - ℓ - 1 + 1 = m - ℓ := by omega
  let f' : ⋀[F]^(m - ℓ - 1 + 1) V := LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) hdeg.symm) f
  obtain ⟨f₁, f₂', hf'⟩ :=
    exists_wedgeLeft_add_map_of_hyperplane (by omega) hdimV W bW he_m f'
  let f₂ : ⋀[F]^(m - ℓ) W := LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· W) hdeg) f₂'
  refine ⟨f₁, f₂, ?_⟩
  apply Subtype.ext
  have hcoe : (f : ExteriorAlgebra F V) =
      ((TauCeti.ExteriorAlgebra.wedgeLeft e_m (m - ℓ - 1)
        (exteriorPower.map (m - ℓ - 1) W.subtype f₁) : ⋀[F]^(m - ℓ - 1 + 1) V) :
          ExteriorAlgebra F V) +
      ((exteriorPower.map (m - ℓ) W.subtype f₂ : ⋀[F]^(m - ℓ) V) : ExteriorAlgebra F V) := by
    have h1 := congrArg (fun x : ⋀[F]^(m - ℓ - 1 + 1) V ↦ (x : ExteriorAlgebra F V)) hf'
    dsimp only [f'] at h1
    rw [coe_linearEquiv_ofEq_exteriorPower hdeg.symm, Submodule.coe_add,
      exteriorPower.coe_map, ← coe_linearEquiv_ofEq_exteriorPower hdeg f₂',
      ← exteriorPower.coe_map] at h1
    exact h1
  rw [Submodule.coe_add, coe_linearEquiv_ofEq_exteriorPower hdeg]
  exact hcoe

private lemma wedgeLeft_map_eq_zero_iff {m : ℕ}
    (_hm : 1 ≤ m) (W : Submodule F V)
    (bW : Module.Basis (Fin (m - 1)) F W) {e_m : V} (he_m : e_m ∉ W)
    (g : ⋀[F]^(m - 1) W) :
    TauCeti.ExteriorAlgebra.wedgeLeft e_m (m - 1) (exteriorPower.map (m - 1) W.subtype g) = 0 ↔
      g = 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ by simp [h0]⟩
  obtain ⟨c, rfl⟩ := bW.exists_smul_ιMulti_eq g
  have hli : LinearIndependent F (Fin.cons e_m (W.subtype ∘ bW)) := by
    rw [linearIndependent_finCons]
    refine ⟨bW.linearIndependent.map' W.subtype W.ker_subtype, ?_⟩
    rw [Set.range_comp, ← Submodule.map_span, bW.span_eq, Submodule.map_top,
      Submodule.range_subtype]
    exact he_m
  have hne : exteriorPower.ιMulti F ((m - 1) + 1) (Fin.cons e_m (W.subtype ∘ bW)) ≠ 0 :=
    (exteriorPower.ιMulti_ne_zero_iff _).mpr hli
  rw [map_smul, map_smul, exteriorPower.map_apply_ιMulti,
    TauCeti.ExteriorAlgebra.wedgeLeft_ιMulti, smul_eq_zero] at h0
  rcases h0 with rfl | h0'
  · simp
  · exact (hne h0').elim

/-- Restricting `f = e_m ∧ f₁ + f₂` to $L \in G(\ell, W)$ vanishes iff the evaluation of $f_1$ on
$L$ vanishes. -/
theorem evalOnBasis_hyperplane_decomp_map_eq_zero_iff [FiniteDimensional F V]
    {ℓ m : ℕ} (hℓm : ℓ < m) (b : Module.Basis (Fin m) F V)
    (W : Submodule F V) (bW : Module.Basis (Fin (m - 1)) F W) {e_m : V} (he_m : e_m ∉ W)
    (f₁ : ⋀[F]^(m - ℓ - 1) W) (f₂ : ⋀[F]^(m - ℓ) W) {f : ⋀[F]^(m - ℓ) V}
    (hf : f =
      LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) (by omega : m - ℓ - 1 + 1 = m - ℓ))
        (TauCeti.ExteriorAlgebra.wedgeLeft e_m (m - ℓ - 1)
          (exteriorPower.map (m - ℓ - 1) W.subtype f₁)) +
      exteriorPower.map (m - ℓ) W.subtype f₂)
    (L : Grassmannian F ℓ W) :
    evalOnBasis b (Nat.le_of_lt hℓm) f (pluckerRep (L.map W.subtype W.injective_subtype)) = 0 ↔
      evalOnBasis bW (by omega : ℓ ≤ m - 1)
        (LinearEquiv.ofEq _ _
          (congrArg (⋀[F]^· W) (by omega : m - ℓ - 1 = (m - 1) - ℓ)) f₁)
        (pluckerRep L) = 0 := by
  have hdimW : Module.finrank F W = m - 1 := by
    rw [Module.finrank_eq_card_basis bW, Fintype.card_fin]
  obtain ⟨c, hc0, hc⟩ := pluckerRep_map_subtype W L
  have hdeg1 : m - ℓ - 1 + 1 = m - ℓ := by omega
  have hdeg2 : m - ℓ - 1 = (m - 1) - ℓ := by omega
  have hdeg3 : (m - ℓ - 1) + ℓ = m - 1 := by omega
  have hmul_eq :
      c • ((f : ExteriorAlgebra F V) *
          (pluckerRep (L.map W.subtype W.injective_subtype) : ExteriorAlgebra F V)) =
        (TauCeti.ExteriorAlgebra.wedgeLeft e_m (m - 1)
          (exteriorPower.map (m - 1) W.subtype
            (LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· W) hdeg3)
              (exteriorPower.wedge F W (m - ℓ - 1) ℓ f₁ (pluckerRep L)))) :
          ExteriorAlgebra F V) := by
    rw [← mul_smul_comm, ← SetLike.val_smul, ← hc, hf, Submodule.coe_add, add_mul,
      coe_linearEquiv_ofEq_exteriorPower hdeg1,
      TauCeti.ExteriorAlgebra.coe_wedgeLeft_apply, mul_assoc,
      ← exteriorPower.coe_wedge, exteriorPower.wedge_map_apply,
      ← exteriorPower.coe_wedge, exteriorPower.wedge_map_apply,
      exteriorPower.eq_zero_of_finrank_lt ((m - ℓ) + ℓ) (by rw [hdimW]; omega)
        (exteriorPower.wedge F W (m - ℓ) ℓ f₂ (pluckerRep L)),
      map_zero, ZeroMemClass.coe_zero, add_zero,
      TauCeti.ExteriorAlgebra.coe_wedgeLeft_apply,
      exteriorPower.coe_map, exteriorPower.coe_map,
      coe_linearEquiv_ofEq_exteriorPower hdeg3]
  rw [evalOnBasis_eq_zero_iff_coe_mul_eq_zero, evalOnBasis_eq_zero_iff]
  have hc_iff : (f : ExteriorAlgebra F V) *
      (pluckerRep (L.map W.subtype W.injective_subtype) : ExteriorAlgebra F V) = 0 ↔
      c • ((f : ExteriorAlgebra F V) *
        (pluckerRep (L.map W.subtype W.injective_subtype) : ExteriorAlgebra F V)) = 0 := by
    simp [hc0]
  rw [hc_iff, hmul_eq, ZeroMemClass.coe_eq_zero, wedgeLeft_map_eq_zero_iff (by omega) W bW he_m,
    ← ZeroMemClass.coe_eq_zero (S' := ⋀[F]^(m - 1) W),
    coe_linearEquiv_ofEq_exteriorPower hdeg3, ZeroMemClass.coe_eq_zero]
  have hwedge_eq :
      (exteriorPower.wedge F W ((m - 1) - ℓ) ℓ
        (LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· W) hdeg2) f₁) (pluckerRep L) :
        ExteriorAlgebra F W) =
      (exteriorPower.wedge F W (m - ℓ - 1) ℓ f₁ (pluckerRep L) : ExteriorAlgebra F W) := by
    rw [exteriorPower.coe_wedge, exteriorPower.coe_wedge, coe_linearEquiv_ofEq_exteriorPower hdeg2]
  rw [← ZeroMemClass.coe_eq_zero (S' := ⋀[F]^((m - 1) - ℓ + ℓ) W), hwedge_eq,
    ZeroMemClass.coe_eq_zero]

/-- Combined hyperplane decomposition of $f$ and cardinality identification of its restriction to
$G(\ell, W)$ with the Hamming weight of $c_{f_1} \in C(\ell, m - 1)$. -/
theorem exists_hyperplane_eval_decomp [Finite F] [DecidableEq F] [FiniteDimensional F V]
    {ℓ m : ℕ} (hℓm : ℓ < m) (b : Module.Basis (Fin m) F V)
    (W : Submodule F V) (hdimW : Module.finrank F W = m - 1) (f : ⋀[F]^(m - ℓ) V) :
    ∃ (bW : Module.Basis (Fin (m - 1)) F W) (e_m : V)
      (f₁ : ⋀[F]^(m - ℓ - 1) W) (f₂ : ⋀[F]^(m - ℓ) W),
      e_m ∉ W ∧
      f = LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) (by omega : m - ℓ - 1 + 1 = m - ℓ))
            (TauCeti.ExteriorAlgebra.wedgeLeft e_m (m - ℓ - 1)
              (exteriorPower.map (m - ℓ - 1) W.subtype f₁)) +
          exteriorPower.map (m - ℓ) W.subtype f₂ ∧
      hammingNorm (grassmannEval bW (by omega : ℓ ≤ m - 1)
        (LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· W) (by omega : m - ℓ - 1 = (m - 1) - ℓ)) f₁)) =
        (Finset.univ.filter (fun L : Grassmannian F ℓ W ↦
          evalOnBasis b (Nat.le_of_lt hℓm) f
            (pluckerRep (L.map W.subtype W.injective_subtype)) ≠ 0)).card := by
  have hdimV : Module.finrank F V = m := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hlt : W < ⊤ := lt_of_le_of_ne le_top fun htop ↦ by
    have := congrArg (fun S : Submodule F V ↦ Module.finrank F S) htop
    rw [finrank_top, hdimW, hdimV] at this; omega
  obtain ⟨e_m, -, he_m⟩ := IsConcreteLE.exists_of_lt hlt
  let bW : Module.Basis (Fin (m - 1)) F W := Module.finBasisOfFinrankEq F W hdimW
  obtain ⟨f₁, f₂, hf_eq⟩ := exists_hyperplane_decomp hℓm hdimV W bW he_m f
  refine ⟨bW, e_m, f₁, f₂, he_m, hf_eq, ?_⟩
  rw [hammingNorm, Finset.filter_congr_decidable]
  congr 2; ext L
  rw [ne_eq, ne_eq, grassmannEval_apply,
    evalOnBasis_hyperplane_decomp_map_eq_zero_iff hℓm b W bW he_m f₁ f₂ hf_eq L]

/-- **Theorem `2a` Case 1 (hyperplane kernel factorization)**: if a hyperplane $W \le V$
($\dim_F W = m - 1$) satisfies $G(\ell, W) \subseteq V(f)$, then $f \in \bigwedge^{m-\ell} V$ lies
in the image of $\bigwedge^{m-\ell} W \to \bigwedge^{m-\ell} V$. -/
theorem exists_map_of_forall_grassmannian_eval_eq_zero [FiniteDimensional F V]
    {ℓ m : ℕ} (_hℓ : 1 ≤ ℓ) (hℓm : ℓ < m) (b : Module.Basis (Fin m) F V)
    (W : Submodule F V) (hdimW : Module.finrank F W = m - 1)
    {f : ⋀[F]^(m - ℓ) V}
    (hvan : ∀ L : Grassmannian F ℓ W,
      evalOnBasis b (Nat.le_of_lt hℓm) f (pluckerRep (L.map W.subtype W.injective_subtype)) = 0) :
    ∃ f₂ : ⋀[F]^(m - ℓ) W, f = exteriorPower.map (m - ℓ) W.subtype f₂ := by
  have hdimV : Module.finrank F V = m := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hlt : W < ⊤ := lt_of_le_of_ne le_top fun htop ↦ by
    have := congrArg (fun S : Submodule F V ↦ Module.finrank F S) htop
    rw [finrank_top, hdimW, hdimV] at this; omega
  obtain ⟨e_m, -, he_m⟩ := IsConcreteLE.exists_of_lt hlt
  let bW : Module.Basis (Fin (m - 1)) F W := Module.finBasisOfFinrankEq F W hdimW
  obtain ⟨f₁, f₂, hf_eq⟩ := exists_hyperplane_decomp hℓm hdimV W bW he_m f
  have hdeg2 : m - ℓ - 1 = (m - 1) - ℓ := by omega
  let f₁' : ⋀[F]^((m - 1) - ℓ) W := LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· W) hdeg2) f₁
  have heval0 : grassmannEval bW (by omega : ℓ ≤ m - 1) f₁' = 0 := by
    ext L; rw [grassmannEval_apply, Pi.zero_apply]
    exact (evalOnBasis_hyperplane_decomp_map_eq_zero_iff hℓm b W bW he_m f₁ f₂ hf_eq L).mp
      (hvan L)
  have hf₁'_zero : f₁' = 0 := (map_eq_zero_iff _ (grassmannEval_injective bW (by omega))).mp heval0
  have hf₁_zero : f₁ = 0 := by
    apply Subtype.coe_injective
    have hcoe := congrArg (fun x : ⋀[F]^((m - 1) - ℓ) W ↦ (x : ExteriorAlgebra F W)) hf₁'_zero
    simpa [f₁', coe_linearEquiv_ofEq_exteriorPower hdeg2] using hcoe
  refine ⟨f₂, ?_⟩
  rw [hf_eq, hf₁_zero, map_zero, map_zero, map_zero, zero_add]

private lemma hyperplane_not_le_inf_finrank [FiniteDimensional F V] {ℓ m : ℕ}
    (hℓ : 1 ≤ ℓ) (hdimV : Module.finrank F V = m) {W : Submodule F V}
    (hdimW : Module.finrank F W = m - 1) {L : Grassmannian F ℓ V} (hnot : ¬ L.submodule ≤ W) :
    Module.finrank F ↥((L.submodule ⊓ W).comap W.subtype) = ℓ - 1 := by
  have hm1 : 1 ≤ m := by
    rw [← hdimV]
    exact hℓ.trans (L.finrank_submodule.symm.trans_le (Submodule.finrank_le _))
  have hsup_top : L.submodule ⊔ W = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
    have hlt : W < L.submodule ⊔ W := lt_of_le_of_ne le_sup_right fun heq ↦
      hnot (heq ▸ le_sup_left)
    have hdim_lt := Submodule.finrank_lt_finrank_of_lt hlt
    have hle : Module.finrank F ↥(L.submodule ⊔ W) ≤ m := (Submodule.finrank_le _).trans_eq hdimV
    rw [hdimW] at hdim_lt; omega
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq L.submodule W
  rw [hsup_top, finrank_top, hdimV, hdimW, L.finrank_submodule] at hmod
  have hcomap := (Submodule.equivMapOfInjective W.subtype W.injective_subtype
    ((L.submodule ⊓ W).comap W.subtype)).finrank_eq
  rw [Submodule.map_comap_subtype, inf_of_le_right inf_le_right] at hcomap
  rw [hcomap]; omega

private lemma pluckerRep_hyperplane_not_le_coe {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (W : Submodule F V) {e_m : V} (he_m : e_m ∉ W)
    (L' : Grassmannian F (ℓ - 1) W) (w : W) (L : Grassmannian F ℓ V)
    (hL : L.submodule = L'.submodule.map W.subtype ⊔ Submodule.span F {W.subtype w + e_m}) :
    ∃ c : F, c ≠ 0 ∧
      c • (pluckerRep L : ExteriorAlgebra F V) =
        (exteriorPower.map (ℓ - 1) W.subtype (pluckerRep L') : ExteriorAlgebra F V) *
          ExteriorAlgebra.ι F (W.subtype w + e_m) := by
  have hdegL : ℓ - 1 + 1 = ℓ := Nat.sub_add_cancel hℓ
  let x : V := W.subtype w + e_m
  let bL' := Module.finBasisOfFinrankEq F L'.submodule L'.finrank_submodule
  let u' : Fin (ℓ - 1) → V := W.subtype ∘ L'.submodule.subtype ∘ bL'
  have hu' : LinearIndependent F u' :=
    (bL'.linearIndependent.map' L'.submodule.subtype L'.submodule.ker_subtype).map'
      W.subtype W.ker_subtype
  have hspan_u' : Submodule.span F (Set.range u') =
      (L'.map W.subtype W.injective_subtype).submodule := by
    rw [Grassmannian.map_submodule, Set.range_comp, Set.range_comp, ← Submodule.map_span,
      ← Submodule.map_span, bL'.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hx_not : x ∉ (L'.map W.subtype W.injective_subtype).submodule := fun hx ↦ by
    rw [Grassmannian.map_submodule] at hx
    exact he_m (by simpa [x] using W.sub_mem (Submodule.map_subtype_le W _ hx) w.2)
  have hu : LinearIndependent F (Fin.snoc u' x) :=
    linearIndependent_snoc_of_notMem_span hu' (by rwa [hspan_u'])
  have hu_mem : ∀ i : Fin ℓ, (Fin.snoc u' x ∘ Fin.cast hdegL.symm) i ∈ L.submodule := fun i ↦ by
    dsimp only [Function.comp_apply]
    rw [hL]
    refine (Fin.cast hdegL.symm i).lastCases ?_ (fun j ↦ ?_)
    · rw [Fin.snoc_last]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self (W.subtype w + e_m))
    · simp only [Fin.snoc_castSucc]
      exact Submodule.mem_sup_left (Submodule.mem_map_of_mem (bL' j).2)
  obtain ⟨c, hc_eq, hc_ne⟩ := exists_smul_pluckerRep_of_mem L hu_mem
  refine ⟨c, hc_ne (hu.comp _ (Fin.cast_injective _)), ?_⟩
  rw [← Submodule.coe_smul, ← hc_eq, ← exteriorPower.ofEq_ιMulti hdegL,
    coe_linearEquiv_ofEq_exteriorPower hdegL, ← wedgeVec_ιMulti, coe_wedgeVec_apply,
    pluckerRep_def, exteriorPower.map_apply_ιMulti]

private lemma coe_map_wedge {k₁ k₂ : ℕ} (W : Submodule F V) (a : ⋀[F]^k₁ W) (b : ⋀[F]^k₂ W) :
    (exteriorPower.map k₁ W.subtype a : ExteriorAlgebra F V) *
      (exteriorPower.map k₂ W.subtype b : ExteriorAlgebra F V) =
      (exteriorPower.map (k₁ + k₂) W.subtype (exteriorPower.wedge F W k₁ k₂ a b) :
        ExteriorAlgebra F V) := by
  rw [← exteriorPower.coe_wedge (k := k₁) (l := k₂), exteriorPower.wedge_map_apply]

private lemma ι_mul_map_mul_ι_eq_zero {k : ℕ} (W : Submodule F V) (e_m : V) (g : ⋀[F]^k W) :
    ExteriorAlgebra.ι F e_m * (exteriorPower.map k W.subtype g : ExteriorAlgebra F V) *
      ExteriorAlgebra.ι F e_m = 0 := by
  have hι : (exteriorPower.map k W.subtype g : ExteriorAlgebra F V) * ExteriorAlgebra.ι F e_m =
      (-1 : F) ^ k • (ExteriorAlgebra.ι F e_m *
        (exteriorPower.map k W.subtype g : ExteriorAlgebra F V)) := by
    rw [ExteriorAlgebra.ι_mul_eq_neg_one_pow_smul_mul (exteriorPower.map k W.subtype g).2 e_m,
      smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
  rw [mul_assoc (ExteriorAlgebra.ι F e_m), hι, mul_smul_comm, ← mul_assoc,
    ExteriorAlgebra.ι_sq_zero, zero_mul, smul_zero]

private lemma map_mul_ι_subtype {k : ℕ} (W : Submodule F V) (g : ⋀[F]^k W) (w : W) :
    (exteriorPower.map k W.subtype g : ExteriorAlgebra F V) *
      ExteriorAlgebra.ι F (W.subtype w) =
      (exteriorPower.map (k + 1) W.subtype (wedgeVec g w) : ExteriorAlgebra F V) := by
  rw [exteriorPower.coe_map, ← ExteriorAlgebra.map_apply_ι W.subtype w, ← map_mul,
    ← coe_wedgeVec_apply, ← exteriorPower.coe_map]

private lemma map_mul_ι_subtype_eq_zero_of_finrank_le [FiniteDimensional F V] {k : ℕ}
    (W : Submodule F V) (hk : Module.finrank F W ≤ k) (g : ⋀[F]^k W) (w : W) :
    (exteriorPower.map k W.subtype g : ExteriorAlgebra F V) *
      ExteriorAlgebra.ι F (W.subtype w) = 0 := by
  rw [map_mul_ι_subtype, exteriorPower.eq_zero_of_finrank_lt (k + 1) (by omega) (wedgeVec g w),
    map_zero, ZeroMemClass.coe_zero]

private lemma map_mul_ι_subtype_cast {k m' : ℕ} (hk : k + 1 = m') (W : Submodule F V)
    (g : ⋀[F]^k W) (w : W) :
    (exteriorPower.map k W.subtype g : ExteriorAlgebra F V) *
      ExteriorAlgebra.ι F (W.subtype w) =
      (exteriorPower.map m' W.subtype
        (LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· W) hk) (wedgeVec g w)) : ExteriorAlgebra F V) := by
  subst hk
  rw [LinearEquiv.ofEq_rfl, LinearEquiv.refl_apply]
  exact map_mul_ι_subtype W g w

private lemma map_mul_ι_comm_cast {k m' : ℕ} (hk : k = m') (W : Submodule F V) (e_m : V)
    (g : ⋀[F]^k W) :
    (exteriorPower.map k W.subtype g : ExteriorAlgebra F V) * ExteriorAlgebra.ι F e_m =
      (-1 : F) ^ m' • (ExteriorAlgebra.ι F e_m *
        (exteriorPower.map m' W.subtype
          (LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· W) hk) g) : ExteriorAlgebra F V)) := by
  subst hk
  rw [LinearEquiv.ofEq_rfl, LinearEquiv.refl_apply,
    ExteriorAlgebra.ι_mul_eq_neg_one_pow_smul_mul (exteriorPower.map k W.subtype g).2 e_m,
    smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]

private lemma evalOnBasis_hyperplane_decomp_not_le_prod [FiniteDimensional F V]
    {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hℓm : ℓ < m)
    (W : Submodule F V) (hdimW : Module.finrank F W = m - 1) {e_m : V} (he_m : e_m ∉ W)
    (f₁ : ⋀[F]^(m - ℓ - 1) W) (f₂ : ⋀[F]^(m - ℓ) W) {f : ⋀[F]^(m - ℓ) V}
    (hf : f =
      LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) (by omega : m - ℓ - 1 + 1 = m - ℓ))
        (TauCeti.ExteriorAlgebra.wedgeLeft e_m (m - ℓ - 1)
          (exteriorPower.map (m - ℓ - 1) W.subtype f₁)) +
      exteriorPower.map (m - ℓ) W.subtype f₂)
    (L' : Grassmannian F (ℓ - 1) W) (w : W) (L : Grassmannian F ℓ V)
    (hL : L.submodule = L'.submodule.map W.subtype ⊔ Submodule.span F {W.subtype w + e_m}) :
    ∃ c : F, c ≠ 0 ∧
      c • ((f : ExteriorAlgebra F V) * (pluckerRep L : ExteriorAlgebra F V)) =
        (TauCeti.ExteriorAlgebra.wedgeLeft e_m (m - 1)
          (exteriorPower.map (m - 1) W.subtype
            (LinearEquiv.ofEq _ _
              (congrArg (⋀[F]^· W) (by omega : (m - ℓ - 1) + (ℓ - 1) + 1 = m - 1))
              (wedgeVec (exteriorPower.wedge F W (m - ℓ - 1) (ℓ - 1) f₁ (pluckerRep L')) w) +
            (-1 : F) ^ (m - 1) • LinearEquiv.ofEq _ _
              (congrArg (⋀[F]^· W) (by omega : (m - ℓ) + (ℓ - 1) = m - 1))
              (exteriorPower.wedge F W (m - ℓ) (ℓ - 1) f₂ (pluckerRep L')))) :
          ExteriorAlgebra F V) := by
  have hdeg1 : m - ℓ - 1 + 1 = m - ℓ := by omega
  have hdegW1 : (m - ℓ - 1) + (ℓ - 1) + 1 = m - 1 := by omega
  have hdegW2 : (m - ℓ) + (ℓ - 1) = m - 1 := by omega
  obtain ⟨c, hc0, hc_coe⟩ := pluckerRep_hyperplane_not_le_coe hℓ W he_m L' w L hL
  have hf1_em :
      ExteriorAlgebra.ι F e_m *
        (exteriorPower.map (m - ℓ - 1) W.subtype f₁ : ExteriorAlgebra F V) *
        (exteriorPower.map (ℓ - 1) W.subtype (pluckerRep L') : ExteriorAlgebra F V) *
        ExteriorAlgebra.ι F e_m = 0 := by
    rw [mul_assoc (ExteriorAlgebra.ι F e_m), mul_assoc (ExteriorAlgebra.ι F e_m),
      coe_map_wedge, ← mul_assoc (ExteriorAlgebra.ι F e_m), ι_mul_map_mul_ι_eq_zero]
  have hf2_w :
      (exteriorPower.map (m - ℓ) W.subtype f₂ : ExteriorAlgebra F V) *
        (exteriorPower.map (ℓ - 1) W.subtype (pluckerRep L') : ExteriorAlgebra F V) *
        ExteriorAlgebra.ι F (W.subtype w) = 0 := by
    rw [coe_map_wedge]
    exact map_mul_ι_subtype_eq_zero_of_finrank_le W (by rw [hdimW]; omega) _ w
  have hterm1 :
      ExteriorAlgebra.ι F e_m *
          (exteriorPower.map (m - ℓ - 1) W.subtype f₁ : ExteriorAlgebra F V) *
          (exteriorPower.map (ℓ - 1) W.subtype (pluckerRep L') : ExteriorAlgebra F V) *
          ExteriorAlgebra.ι F (W.subtype w) =
        ExteriorAlgebra.ι F e_m *
          (exteriorPower.map (m - 1) W.subtype
            (LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· W) hdegW1)
              (wedgeVec (exteriorPower.wedge F W (m - ℓ - 1) (ℓ - 1) f₁ (pluckerRep L')) w)) :
            ExteriorAlgebra F V) := by
    rw [mul_assoc (ExteriorAlgebra.ι F e_m * _), mul_assoc (ExteriorAlgebra.ι F e_m),
      ← mul_assoc (exteriorPower.map (m - ℓ - 1) W.subtype f₁ : ExteriorAlgebra F V),
      coe_map_wedge, map_mul_ι_subtype_cast hdegW1]
  have hterm2 :
      (exteriorPower.map (m - ℓ) W.subtype f₂ : ExteriorAlgebra F V) *
          (exteriorPower.map (ℓ - 1) W.subtype (pluckerRep L') : ExteriorAlgebra F V) *
          ExteriorAlgebra.ι F e_m =
        (-1 : F) ^ (m - 1) •
          (ExteriorAlgebra.ι F e_m *
            (exteriorPower.map (m - 1) W.subtype
              (LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· W) hdegW2)
                (exteriorPower.wedge F W (m - ℓ) (ℓ - 1) f₂ (pluckerRep L'))) :
              ExteriorAlgebra F V)) := by
    rw [coe_map_wedge, map_mul_ι_comm_cast hdegW2]
  refine ⟨c, hc0, ?_⟩
  rw [← mul_smul_comm, hc_coe, hf, Submodule.coe_add, add_mul,
    coe_linearEquiv_ofEq_exteriorPower hdeg1, TauCeti.ExteriorAlgebra.coe_wedgeLeft_apply,
    ← mul_assoc (ExteriorAlgebra.ι F e_m * _),
    ← mul_assoc (exteriorPower.map (m - ℓ) W.subtype f₂ : ExteriorAlgebra F V),
    map_add, mul_add, mul_add, hf1_em, add_zero, hf2_w, zero_add, hterm1, hterm2,
    TauCeti.ExteriorAlgebra.coe_wedgeLeft_apply, map_add, map_smul, Submodule.coe_add,
    SetLike.val_smul, mul_add, mul_smul_comm]

private lemma evalOnBasis_hyperplane_decomp_not_le [FiniteDimensional F V]
    {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hℓm : ℓ < m) (b : Module.Basis (Fin m) F V)
    (W : Submodule F V) (bW : Module.Basis (Fin (m - 1)) F W) {e_m : V} (he_m : e_m ∉ W)
    (f₁ : ⋀[F]^(m - ℓ - 1) W) (f₂ : ⋀[F]^(m - ℓ) W) {f : ⋀[F]^(m - ℓ) V}
    (hf : f =
      LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) (by omega : m - ℓ - 1 + 1 = m - ℓ))
        (TauCeti.ExteriorAlgebra.wedgeLeft e_m (m - ℓ - 1)
          (exteriorPower.map (m - ℓ - 1) W.subtype f₁)) +
      exteriorPower.map (m - ℓ) W.subtype f₂)
    (L' : Grassmannian F (ℓ - 1) W) (w : W) (L : Grassmannian F ℓ V)
    (hL : L.submodule = L'.submodule.map W.subtype ⊔ Submodule.span F {W.subtype w + e_m}) :
    evalOnBasis b (Nat.le_of_lt hℓm) f (pluckerRep L) = 0 ↔
      bW.exteriorPowerTopEquiv (LinearEquiv.ofEq _ _
          (congrArg (⋀[F]^· W) (by omega : (m - ℓ - 1) + (ℓ - 1) + 1 = m - 1))
          (wedgeVec (exteriorPower.wedge F W (m - ℓ - 1) (ℓ - 1) f₁ (pluckerRep L')) w)) +
        (-1 : F) ^ (m - 1) * bW.exteriorPowerTopEquiv (LinearEquiv.ofEq _ _
          (congrArg (⋀[F]^· W) (by omega : (m - ℓ) + (ℓ - 1) = m - 1))
          (exteriorPower.wedge F W (m - ℓ) (ℓ - 1) f₂ (pluckerRep L'))) = 0 := by
  have hdimW : Module.finrank F W = m - 1 := by
    rw [Module.finrank_eq_card_basis bW, Fintype.card_fin]
  obtain ⟨c, hc0, hprod⟩ := evalOnBasis_hyperplane_decomp_not_le_prod hℓ hℓm W hdimW he_m
    f₁ f₂ hf L' w L hL
  rw [evalOnBasis_eq_zero_iff_coe_mul_eq_zero]
  have hc_iff : (f : ExteriorAlgebra F V) * (pluckerRep L : ExteriorAlgebra F V) = 0 ↔
      c • ((f : ExteriorAlgebra F V) * (pluckerRep L : ExteriorAlgebra F V)) = 0 := by
    simp [hc0]
  rw [hc_iff, hprod, ZeroMemClass.coe_eq_zero, wedgeLeft_map_eq_zero_iff (by omega) W bW he_m,
    ← LinearEquiv.map_eq_zero_iff bW.exteriorPowerTopEquiv, map_add, map_smul, smul_eq_mul]

private lemma exists_sup_span_add_em_of_inf_eq [FiniteDimensional F V] {ℓ m : ℕ}
    (hℓ : 1 ≤ ℓ) (hdimV : Module.finrank F V = m) (W : Submodule F V)
    (hdimW : Module.finrank F W = m - 1) {e_m : V} (he_m : e_m ∉ W)
    (L' : Grassmannian F (ℓ - 1) W) (L : Grassmannian F ℓ V)
    (hinf : L.submodule ⊓ W = L'.submodule.map W.subtype) :
    ∃ w : W, L.submodule = L'.submodule.map W.subtype ⊔ Submodule.span F {W.subtype w + e_m} := by
  have hnot_le : ¬ L.submodule ≤ W := fun hle ↦ by
    have heq : L.submodule = L'.submodule.map W.subtype := by rwa [← inf_eq_left.mpr hle]
    have hdim1 := congrArg (fun S : Submodule F V ↦ Module.finrank F S) heq
    rw [L.finrank_submodule, Submodule.finrank_map_subtype_eq, L'.finrank_submodule] at hdim1
    omega
  obtain ⟨x, hxL, hxW⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
  have hsup_top : W ⊔ Submodule.span F {e_m} = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
    have hlt : W < W ⊔ Submodule.span F {e_m} := lt_of_le_of_ne le_sup_left fun heq ↦
      he_m (heq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self e_m))
    have hdim_lt := Submodule.finrank_lt_finrank_of_lt hlt
    have hle : Module.finrank F ↥(W ⊔ Submodule.span F {e_m}) ≤ m :=
      (Submodule.finrank_le _).trans_eq hdimV
    rw [hdimW] at hdim_lt; omega
  rcases Submodule.mem_sup.mp (hsup_top ▸ trivial : x ∈ W ⊔ Submodule.span F {e_m}) with
    ⟨y, hyW, z, hz, hyz⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
  have hc0 : c ≠ 0 := by rintro rfl; rw [zero_smul, add_zero] at hyz; exact hxW (hyz ▸ hyW)
  refine ⟨c⁻¹ • (⟨y, hyW⟩ : W), ?_⟩
  let x' : V := W.subtype (c⁻¹ • (⟨y, hyW⟩ : W)) + e_m
  have hx'L : x' ∈ L.submodule := by
    have h1 : x' = c⁻¹ • x := by
      rw [← hyz]; simp [x', smul_add, smul_smul, inv_mul_cancel₀ hc0]
    rw [h1]; exact L.submodule.smul_mem _ hxL
  have hx'_not_L' : x' ∉ L'.submodule.map W.subtype := fun hmem ↦
    he_m (by
      simpa [x'] using W.sub_mem (Submodule.map_subtype_le W _ hmem) (c⁻¹ • (⟨y, hyW⟩ : W)).2)
  have hle : L'.submodule.map W.subtype ⊔ Submodule.span F {x'} ≤ L.submodule :=
    sup_le (hinf ▸ inf_le_left) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx'L))
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq (L'.submodule.map W.subtype)
    (Submodule.span F {x'})
  rw [inf_span_singleton_eq_bot_of_notMem hx'_not_L', finrank_bot, add_zero,
    Submodule.finrank_map_subtype_eq, L'.finrank_submodule,
    finrank_span_singleton (fun h0 ↦ hx'_not_L' (by rw [h0]; exact Submodule.zero_mem _)),
    Nat.sub_add_cancel hℓ] at hmod
  exact hmod.trans L.finrank_submodule.symm

/-- **Hyperplane Case 1 weight lift**: if $W \le V$ is a hyperplane ($\dim_F W = m - 1$) and
$f = \bigwedge^{m-\ell}\iota_W(f_2)$ for $f_2 \in \bigwedge^{m-\ell} W$, then
$\mathrm{wt}_{G(\ell, V)}(c_f) = q^{m - \ell} \mathrm{wt}_{G(\ell - 1, W)}(c_{f_2})$. -/
theorem hammingNorm_grassmannEval_hyperplane_lift [Fintype F] [DecidableEq F]
    [FiniteDimensional F V] {ℓ m : ℕ} (hℓ : 1 ≤ ℓ) (hℓm : ℓ < m)
    (b : Module.Basis (Fin m) F V) (W : Submodule F V)
    (bW : Module.Basis (Fin (m - 1)) F W) (f₂ : ⋀[F]^(m - ℓ) W) :
    hammingNorm (grassmannEval b (Nat.le_of_lt hℓm) (exteriorPower.map (m - ℓ) W.subtype f₂)) =
      Fintype.card F ^ (m - ℓ) *
        hammingNorm (grassmannEval bW (by omega : ℓ - 1 ≤ m - 1)
          (LinearEquiv.ofEq _ _
            (congrArg (⋀[F]^· W) (by omega : m - ℓ = (m - 1) - (ℓ - 1))) f₂)) := by
  classical
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  have hdimV : Module.finrank F V = m := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hdimW : Module.finrank F W = m - 1 := by
    rw [Module.finrank_eq_card_basis bW, Fintype.card_fin]
  have hlt : W < ⊤ := lt_of_le_of_ne le_top fun htop ↦ by
    have := congrArg (fun S : Submodule F V ↦ Module.finrank F S) htop
    rw [finrank_top, hdimW, hdimV] at this; omega
  obtain ⟨e_m, -, he_m⟩ := IsConcreteLE.exists_of_lt hlt
  have hdeg1 : m - ℓ - 1 + 1 = m - ℓ := by omega
  have hdeg2 : m - ℓ = (m - 1) - (ℓ - 1) := by omega
  let f := exteriorPower.map (m - ℓ) W.subtype f₂
  let f₂' := LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· W) hdeg2) f₂
  have hf_decomp : f =
      LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) hdeg1)
        (TauCeti.ExteriorAlgebra.wedgeLeft e_m (m - ℓ - 1)
          (exteriorPower.map (m - ℓ - 1) W.subtype 0)) +
      exteriorPower.map (m - ℓ) W.subtype f₂ := by simp [f]
  have heval_le : ∀ L : Grassmannian F ℓ V,
      L.submodule ≤ W → grassmannEval b (Nat.le_of_lt hℓm) f L = 0 := by
    intro L hLW
    let L_W : Grassmannian F ℓ W :=
      ⟨L.submodule.comap W.subtype, inferInstance, by
        have h1 := (Submodule.equivMapOfInjective W.subtype W.injective_subtype
          (L.submodule.comap W.subtype)).finrank_eq
        rwa [Submodule.map_comap_subtype, inf_of_le_right hLW, L.finrank_submodule] at h1⟩
    have hmap : L_W.map W.subtype W.injective_subtype = L := Grassmannian.ext <| by
      have hL_W_sub : L_W.submodule = L.submodule.comap W.subtype := rfl
      rw [Grassmannian.map_submodule, hL_W_sub, Submodule.map_comap_subtype, inf_of_le_right hLW]
    rw [grassmannEval_apply, ← hmap,
      evalOnBasis_hyperplane_decomp_map_eq_zero_iff hℓm b W bW he_m 0 f₂ hf_decomp]
    simp
  have heval_not_le : ∀ (L' : Grassmannian F (ℓ - 1) W) (L : Grassmannian F ℓ V),
      L.submodule ⊓ W = L'.submodule.map W.subtype →
        (grassmannEval b (Nat.le_of_lt hℓm) f L ≠ 0 ↔
          grassmannEval bW (by omega : ℓ - 1 ≤ m - 1) f₂' L' ≠ 0) := by
    intro L' L hinf
    obtain ⟨w, hw⟩ := exists_sup_span_add_em_of_inf_eq hℓ hdimV W hdimW he_m L' L hinf
    rw [grassmannEval_apply, grassmannEval_apply, ne_eq, ne_eq,
      evalOnBasis_hyperplane_decomp_not_le hℓ hℓm b W bW he_m 0 f₂ hf_decomp L' w L hw]
    simp only [map_zero, wedgeVec_zero, LinearMap.zero_apply, zero_add, mul_eq_zero,
      pow_eq_zero_iff', neg_eq_zero, one_ne_zero, ne_eq, false_and, false_or,
      LinearEquiv.map_eq_zero_iff]
    rw [evalOnBasis_eq_zero_iff,
      ← ZeroMemClass.coe_eq_zero (S' := ⋀[F]^((m - ℓ) + (ℓ - 1)) W),
      ← ZeroMemClass.coe_eq_zero (S' := ⋀[F]^((m - 1) - (ℓ - 1) + (ℓ - 1)) W),
      exteriorPower.coe_wedge, exteriorPower.coe_wedge, coe_linearEquiv_ofEq_exteriorPower hdeg2]
  let supp := Finset.univ.filter (fun L : Grassmannian F ℓ V ↦
    grassmannEval b (Nat.le_of_lt hℓm) f L ≠ 0)
  let supp' := Finset.univ.filter (fun L' : Grassmannian F (ℓ - 1) W ↦
    grassmannEval bW (by omega : ℓ - 1 ≤ m - 1) f₂' L' ≠ 0)
  let π : supp → supp' := fun L ↦ by
    have hL : grassmannEval b (Nat.le_of_lt hℓm) f L.1 ≠ 0 := (Finset.mem_filter.mp L.2).2
    have hnot : ¬ L.1.submodule ≤ W := fun hle ↦ hL (heval_le L.1 hle)
    let L' : Grassmannian F (ℓ - 1) W :=
      ⟨(L.1.submodule ⊓ W).comap W.subtype, inferInstance,
        hyperplane_not_le_inf_finrank hℓ hdimV hdimW hnot⟩
    have hinf : L.1.submodule ⊓ W = L'.submodule.map W.subtype := by
      have hL'_sub : L'.submodule = (L.1.submodule ⊓ W).comap W.subtype := rfl
      rw [hL'_sub, Submodule.map_comap_subtype, inf_of_le_right inf_le_right]
    exact ⟨L', Finset.mem_filter.mpr ⟨Finset.mem_univ _, (heval_not_le L' L.1 hinf).mp hL⟩⟩
  have hcard1 : hammingNorm (grassmannEval b (Nat.le_of_lt hℓm) f) = supp.card := by
    rw [hammingNorm, Finset.filter_congr_decidable]
  have hcard2 : hammingNorm (grassmannEval bW (by omega : ℓ - 1 ≤ m - 1) f₂') = supp'.card := by
    rw [hammingNorm, Finset.filter_congr_decidable]
  rw [show exteriorPower.map (m - ℓ) W.subtype f₂ = f from rfl, hcard1,
    show LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· W) (by omega : m - ℓ = (m - 1) - (ℓ - 1))) f₂ =
      f₂' from rfl, hcard2]
  have hsum := Finset.card_eq_sum_card_fiberwise (f := fun L : supp ↦ π L) (s := Finset.univ)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_coe] at hsum
  have hfib : ∀ L' : supp',
      (Finset.univ.filter (fun L : supp ↦ π L = L')).card = Fintype.card F ^ (m - ℓ) := by
    intro L'
    have hbij :
        (Finset.univ.filter (fun L : supp ↦ π L = L')).card =
          (Finset.univ.filter (fun U : Submodule F V ↦
            Module.finrank F U = Module.finrank F (L'.1.submodule.map W.subtype) + 1 ∧
              U ⊓ W = L'.1.submodule.map W.subtype)).card := by
      refine Finset.card_bij' (fun L _ ↦ L.1.submodule)
        (fun U hU ↦
          have hU' := (Finset.mem_filter.mp hU).2
          let LU := mkGrassmannian U (by
            rw [hU'.1, Submodule.finrank_map_subtype_eq, L'.1.finrank_submodule]; omega)
          ⟨LU, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (heval_not_le L'.1 LU hU'.2).mpr (Finset.mem_filter.mp L'.2).2⟩⟩)
        ?_ ?_ (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      · intro L hL
        have hinf : L.1.submodule ⊓ W = L'.1.submodule.map W.subtype := by
          have hsub : (L.1.submodule ⊓ W).comap W.subtype = L'.1.submodule :=
            congrArg (fun z : supp' ↦ z.1.submodule) (Finset.mem_filter.mp hL).2
          rw [← hsub, Submodule.map_comap_subtype, inf_of_le_right inf_le_right]
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hinf⟩
        rw [Submodule.finrank_map_subtype_eq, L'.1.finrank_submodule, L.1.finrank_submodule]
        omega
      · intro U hU
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext (Grassmannian.ext ?_)⟩
        change (U ⊓ W).comap W.subtype = L'.1.submodule
        rw [(Finset.mem_filter.mp hU).2.2, Submodule.comap_map_eq_of_injective W.injective_subtype]
    rw [hbij, Submodule.card_finrank_eq_add_and_inf_eq W (L'.1.submodule.map W.subtype)
      (Submodule.map_subtype_le W _) 1, hdimV, hdimW, Submodule.finrank_map_subtype_eq,
      L'.1.finrank_submodule, Nat.sub_sub_self (by omega), qBinom_self, one_mul, mul_one]
    congr 1; omega
  rw [hsum, Finset.sum_congr rfl fun L' _ ↦ hfib L', Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, smul_eq_mul, mul_comm]

end HyperplaneLift

section DattaDuttaProp46

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

private lemma card_grassmannSupport_sdiff_le_hyperplane [Fintype F] [FiniteDimensional F V]
    {ℓ m : ℕ} (hℓ : 2 ≤ ℓ) (hm : ℓ + 2 ≤ m)
    (b : Module.Basis (Fin m) F V) (W : Submodule F V) (bW : Module.Basis (Fin (m - 1)) F W)
    {e_m : V} (he_m : e_m ∉ W)
    {f₁ : ⋀[F]^(m - ℓ - 1) W} (hf₁ : IsDecomposable f₁) (f₂ : ⋀[F]^(m - ℓ) W)
    {f : ⋀[F]^(m - ℓ) V}
    (hf : f =
      LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) (by omega : m - ℓ - 1 + 1 = m - ℓ))
        (TauCeti.ExteriorAlgebra.wedgeLeft e_m (m - ℓ - 1)
          (exteriorPower.map (m - ℓ - 1) W.subtype f₁)) +
      exteriorPower.map (m - ℓ) W.subtype f₂)
    (A : PartialFlag F V (DimensionSeq.secondMinSeq ℓ m hℓ hm))
    (hA0 : A.subspace ⟨0, by omega⟩ = (annihilatorSubspace f₁).map W.subtype) :
    Nat.card {L : Grassmannian F ℓ V //
      L ∈ grassmannSupport b (by omega) f ∧ L ∉ schubertVariety A ∧ L.submodule ≤ W} =
      Fintype.card F ^ (ℓ * (m - ℓ - 1)) := by
  classical
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  have hdimV : Module.finrank F V = m := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hdimW : Module.finrank F W = m - 1 := by
    rw [Module.finrank_eq_card_basis bW, Fintype.card_fin]
  have hdeg2 : m - ℓ - 1 = (m - 1) - ℓ := by omega
  let f₁' : ⋀[F]^((m - 1) - ℓ) W := LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· W) hdeg2) f₁
  have hf₁' : IsDecomposable f₁' := by
    obtain ⟨v, hv, hvf⟩ :=
      (isDecomposable_iff_exists_linearIndependent_of_one_le (by omega) f₁).mp hf₁
    refine (isDecomposable_iff_exists_linearIndependent_of_one_le (by omega) f₁').mpr
      ⟨v ∘ Fin.cast hdeg2.symm, hv.comp _ (Fin.cast_injective _), ?_⟩
    rw [← exteriorPower.ofEq_ιMulti hdeg2, hvf]
  have hf₁'_ann : annihilatorSubspace f₁' = annihilatorSubspace f₁ := by
    ext w
    rw [mem_annihilatorSubspace_iff_mul_ι_eq_zero, mem_annihilatorSubspace_iff_mul_ι_eq_zero]
    rfl
  have hbij :
      (Finset.univ.filter (fun L : Grassmannian F ℓ V ↦
        L ∈ grassmannSupport b (by omega) f ∧ L ∉ schubertVariety A ∧ L.submodule ≤ W)).card =
      (Finset.univ.filter (fun U : Submodule F W ↦
        Module.finrank F U = Module.finrank F (⊥ : Submodule F W) + ℓ ∧
          U ⊓ annihilatorSubspace f₁ = ⊥)).card := by
    refine Finset.card_bij' (fun L _ ↦ L.submodule.comap W.subtype)
      (fun U hU ↦ (mkGrassmannian (U := U) (by
        have := (Finset.mem_filter.mp hU).2.1; rwa [finrank_bot, zero_add] at this)).map
          W.subtype W.injective_subtype)
      ?_ ?_ ?_ (fun U _ ↦ Submodule.comap_map_eq_of_injective W.injective_subtype U)
    · intro L hL
      have hL' := (Finset.mem_filter.mp hL).2
      let L_W : Grassmannian F ℓ W :=
        ⟨L.submodule.comap W.subtype, inferInstance, by
          have h1 := (Submodule.equivMapOfInjective W.subtype W.injective_subtype
            (L.submodule.comap W.subtype)).finrank_eq
          rwa [Submodule.map_comap_subtype, inf_of_le_right hL'.2.2, L.finrank_submodule] at h1⟩
      have hL_eq : L_W.map W.subtype W.injective_subtype = L := Grassmannian.ext <| by
        have hL_W_sub : L_W.submodule = L.submodule.comap W.subtype := rfl
        rw [Grassmannian.map_submodule, hL_W_sub, Submodule.map_comap_subtype,
          inf_of_le_right hL'.2.2]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · rw [finrank_bot, zero_add]
        exact L_W.finrank_submodule
      · rw [mem_schubertVariety_secondMinSeq_iff hℓ hm hdimV A L, not_not, hA0, ← hL_eq,
          Grassmannian.map_submodule] at hL'
        have hmap : ((L_W.submodule ⊓ annihilatorSubspace f₁).map W.subtype) = ⊥ := by
          rw [Submodule.map_inf _ W.injective_subtype, hL'.2.1]
        exact eq_bot_iff.mpr fun x hx ↦
          W.injective_subtype ((Submodule.mem_bot _).mp (hmap ▸ Submodule.mem_map_of_mem hx))
    · intro U hU
      have hU' := (Finset.mem_filter.mp hU).2
      let L_W : Grassmannian F ℓ W := mkGrassmannian U (by
        have := hU'.1; rwa [finrank_bot, zero_add] at this)
      have hL_W_sub : L_W.submodule = U := rfl
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · change L_W.map W.subtype W.injective_subtype ∈ grassmannSupport b (by omega) f
        rw [mem_grassmannSupport_iff, grassmannEval_apply, ne_eq,
          evalOnBasis_hyperplane_decomp_map_eq_zero_iff (by omega) b W bW he_m f₁ f₂ hf L_W,
          evalOnBasis_pluckerRep_eq_zero_iff_of_isDecomposable bW (by omega) hf₁' L_W,
          hf₁'_ann, inf_comm, hL_W_sub, hU'.2]
        exact not_not.mpr rfl
      · change L_W.map W.subtype W.injective_subtype ∉ schubertVariety A
        rw [mem_schubertVariety_secondMinSeq_iff hℓ hm hdimV A
            (L_W.map W.subtype W.injective_subtype),
          not_not, hA0, Grassmannian.map_submodule, hL_W_sub,
          ← Submodule.map_inf _ W.injective_subtype, hU'.2, Submodule.map_bot]
      · rw [Grassmannian.map_submodule]; exact Submodule.map_subtype_le W U
    · intro L hL
      apply Grassmannian.ext
      rw [Grassmannian.map_submodule, submodule_mkGrassmannian, Submodule.map_comap_subtype,
        inf_of_le_right (Finset.mem_filter.mp hL).2.2.2]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hbij,
    Submodule.card_finrank_eq_add_and_inf_eq (annihilatorSubspace f₁) ⊥ bot_le ℓ,
    hdimW, hf₁.finrank_annihilatorSubspace, finrank_bot, Nat.sub_zero,
    show m - 1 - (m - ℓ - 1) = ℓ by omega, qBinom_self, one_mul, mul_comm]

private lemma card_grassmannSupport_sdiff_not_le_hyperplane [Fintype F] [FiniteDimensional F V]
    {ℓ m : ℕ} (hℓ : 2 ≤ ℓ) (hm : ℓ + 2 ≤ m)
    (b : Module.Basis (Fin m) F V) (W : Submodule F V) (bW : Module.Basis (Fin (m - 1)) F W)
    {e_m : V} (he_m : e_m ∉ W)
    {f₁ : ⋀[F]^(m - ℓ - 1) W} (hf₁ : IsDecomposable f₁) (f₂ : ⋀[F]^(m - ℓ) W)
    {f : ⋀[F]^(m - ℓ) V}
    (hf : f =
      LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) (by omega : m - ℓ - 1 + 1 = m - ℓ))
        (TauCeti.ExteriorAlgebra.wedgeLeft e_m (m - ℓ - 1)
          (exteriorPower.map (m - ℓ - 1) W.subtype f₁)) +
      exteriorPower.map (m - ℓ) W.subtype f₂)
    (A : PartialFlag F V (DimensionSeq.secondMinSeq ℓ m hℓ hm))
    (hA0 : A.subspace ⟨0, by omega⟩ = (annihilatorSubspace f₁).map W.subtype) :
    Nat.card {L : Grassmannian F ℓ V //
      L ∈ grassmannSupport b (by omega) f ∧ L ∉ schubertVariety A ∧ ¬ L.submodule ≤ W} =
      (Fintype.card F ^ ℓ - 1) * Fintype.card F ^ (ℓ * (m - ℓ - 1)) := by
  classical
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hdimV : Module.finrank F V = m := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hdimW : Module.finrank F W = m - 1 := by
    rw [Module.finrank_eq_card_basis bW, Fintype.card_fin]
  let S := Finset.univ.filter (fun L : Grassmannian F ℓ V ↦
    L ∈ grassmannSupport b (by omega) f ∧ L ∉ schubertVariety A ∧ ¬ L.submodule ≤ W)
  let S' := Finset.univ.filter (fun L' : Grassmannian F (ℓ - 1) W ↦
    L'.submodule ⊓ annihilatorSubspace f₁ = ⊥)
  let π : S → S' := fun L ↦ by
    have hL := (Finset.mem_filter.mp L.2).2
    let U' : Submodule F W := (L.1.submodule ⊓ W).comap W.subtype
    let L' : Grassmannian F (ℓ - 1) W :=
      ⟨U', inferInstance, hyperplane_not_le_inf_finrank (by omega) hdimV hdimW hL.2.2⟩
    have hinf_eq : L'.submodule.map W.subtype = L.1.submodule ⊓ W := by
      change U'.map W.subtype = L.1.submodule ⊓ W
      rw [Submodule.map_comap_subtype, inf_of_le_right inf_le_right]
    have hA_bot : L'.submodule ⊓ annihilatorSubspace f₁ = ⊥ := by
      rw [mem_schubertVariety_secondMinSeq_iff hℓ hm hdimV A L.1, not_not, hA0] at hL
      have hmap : (L'.submodule ⊓ annihilatorSubspace f₁).map W.subtype = ⊥ := by
        rw [Submodule.map_inf _ W.injective_subtype, hinf_eq, inf_assoc,
          inf_of_le_right (Submodule.map_subtype_le W _), hL.2.1]
      exact eq_bot_iff.mpr fun x hx ↦
        W.injective_subtype ((Submodule.mem_bot _).mp (hmap ▸ Submodule.mem_map_of_mem hx))
    exact ⟨L', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hA_bot⟩⟩
  have hsum := Finset.card_eq_sum_card_fiberwise (f := fun L : S ↦ π L) (s := Finset.univ)
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_coe] at hsum
  have hfib : ∀ L' : S',
      (Finset.univ.filter (fun L : S ↦ π L = L')).card = q ^ (m - ℓ - 1) * (q - 1) := by
    intro L'
    have hdegW1 : (m - ℓ - 1) + (ℓ - 1) + 1 = m - 1 := by omega
    have hdegW2 : (m - ℓ) + (ℓ - 1) = m - 1 := by omega
    let φ : W →ₗ[F] F :=
      { toFun := fun w ↦ bW.exteriorPowerTopEquiv (LinearEquiv.ofEq _ _
          (congrArg (⋀[F]^· W) hdegW1)
          (wedgeVec (exteriorPower.wedge F W (m - ℓ - 1) (ℓ - 1) f₁ (pluckerRep L'.1)) w))
        map_add' := fun _ _ ↦ by simp [map_add]
        map_smul' := fun _ _ ↦ by simp [map_smul] }
    have hker : L'.1.submodule ≤ LinearMap.ker φ := fun y hy ↦ by
      rw [LinearMap.mem_ker]; dsimp [φ]
      have hy_ann : y ∈ annihilatorSubspace (pluckerRep L'.1) := by
        rwa [annihilatorSubspace_pluckerRep]
      have h0 : wedgeVec (exteriorPower.wedge F W (m - ℓ - 1) (ℓ - 1) f₁ (pluckerRep L'.1)) y =
          0 := by
        apply Subtype.ext
        rw [coe_wedgeVec_apply, exteriorPower.coe_wedge, mul_assoc, ← coe_wedgeVec_apply,
          (mem_annihilatorSubspace_iff _ _).mp hy_ann, ZeroMemClass.coe_zero, mul_zero,
          ZeroMemClass.coe_zero]
      rw [h0, map_zero, map_zero]
    have hφ_ne : φ ≠ 0 := by
      obtain ⟨v₁, hv₁, hv₁_eq⟩ :=
        (isDecomposable_iff_exists_linearIndependent_of_one_le (by omega) f₁).mp hf₁
      let bL' := Module.finBasisOfFinrankEq F L'.1.submodule L'.1.finrank_submodule
      let v₂ : Fin (ℓ - 1) → W := L'.1.submodule.subtype ∘ bL'
      have hv₂ : LinearIndependent F v₂ :=
        bL'.linearIndependent.map' L'.1.submodule.subtype L'.1.submodule.ker_subtype
      have hdisj :
          Disjoint (Submodule.span F (Set.range v₁)) (Submodule.span F (Set.range v₂)) := by
        rw [← annihilatorSubspace_ιMulti hv₁, hv₁_eq, Set.range_comp, ← Submodule.map_span,
          bL'.span_eq, Submodule.map_top, Submodule.range_subtype, disjoint_iff, inf_comm]
        exact (Finset.mem_filter.mp L'.2).2
      have hv₁₂ : LinearIndependent F (Fin.append v₁ v₂) :=
        TauCeti.linearIndependent_fin_append.mpr ⟨hv₁, hv₂, hdisj⟩
      have hspan_lt : Submodule.span F (Set.range (Fin.append v₁ v₂)) < ⊤ := by
        refine lt_of_le_of_ne le_top fun htop ↦ ?_
        have h1 := congrArg (fun S : Submodule F W ↦ Module.finrank F S) htop
        rw [finrank_span_eq_card hv₁₂, Fintype.card_fin, finrank_top, hdimW] at h1; omega
      obtain ⟨w₀, -, hw₀⟩ := IsConcreteLE.exists_of_lt hspan_lt
      have hsnoc : LinearIndependent F (Fin.snoc (Fin.append v₁ v₂) w₀) :=
        linearIndependent_snoc_of_notMem_span hv₁₂ hw₀
      obtain ⟨d, hd_eq, hd_ne⟩ := exists_smul_pluckerRep_of_mem L'.1 (fun i ↦ (bL' i).2)
      have hpl : (pluckerRep L'.1 : ExteriorAlgebra F W) =
          d⁻¹ • (exteriorPower.ιMulti F (ℓ - 1) v₂ : ExteriorAlgebra F W) := by
        have h1 : pluckerRep L'.1 = d⁻¹ • exteriorPower.ιMulti F (ℓ - 1) v₂ := by
          have hd' : exteriorPower.ιMulti F (ℓ - 1) v₂ = d • pluckerRep L'.1 := hd_eq
          rw [hd', smul_smul, inv_mul_cancel₀ (hd_ne hv₂), one_smul]
        rw [h1, SetLike.val_smul]
      have hwd : wedgeVec (exteriorPower.wedge F W (m - ℓ - 1) (ℓ - 1) f₁ (pluckerRep L'.1)) w₀ =
          d⁻¹ • exteriorPower.ιMulti F ((m - ℓ - 1) + (ℓ - 1) + 1)
            (Fin.snoc (Fin.append v₁ v₂) w₀) := by
        apply Subtype.ext
        rw [coe_wedgeVec_apply, exteriorPower.coe_wedge, hpl, ← hv₁_eq, mul_smul_comm,
          smul_mul_assoc, SetLike.val_smul, ← exteriorPower.coe_wedge, exteriorPower.wedge_ιMulti,
          ← coe_wedgeVec_apply, wedgeVec_ιMulti]
      intro h0
      have h0' := LinearMap.congr_fun h0 w₀
      rw [LinearMap.zero_apply] at h0'; dsimp [φ] at h0'
      rw [hwd, map_smul, map_smul, smul_eq_mul, mul_eq_zero] at h0'
      rcases h0' with hinv | heq0
      · exact inv_ne_zero (hd_ne hv₂) hinv
      · rw [← map_zero bW.exteriorPowerTopEquiv] at heq0
        have heq0' := bW.exteriorPowerTopEquiv.injective heq0
        have heq0'' : exteriorPower.ιMulti F ((m - ℓ - 1) + (ℓ - 1) + 1)
            (Fin.snoc (Fin.append v₁ v₂) w₀) = 0 :=
          (LinearEquiv.map_eq_zero_iff
            (LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· W) hdegW1))).mp heq0'
        exact ((exteriorPower.ιMulti_ne_zero_iff _).mpr hsnoc) heq0''
    let ψ : (W ⧸ L'.1.submodule) →ₗ[F] F := L'.1.submodule.liftQ φ hker
    have hψ_ne : ψ ≠ 0 := fun h0 ↦ hφ_ne (by
      ext w; simpa [ψ] using LinearMap.congr_fun h0 (Submodule.Quotient.mk w))
    have hψ_surj : Function.Surjective ψ := fun c ↦ by
      obtain ⟨q₀, hq₀⟩ : ∃ q₀ : W ⧸ L'.1.submodule, ψ q₀ ≠ 0 := by
        by_contra h0; push Not at h0; exact hψ_ne (LinearMap.ext h0)
      exact ⟨(c * (ψ q₀)⁻¹) • q₀, by
        rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hq₀, mul_one]⟩
    let c₂ : F := (-1 : F) ^ (m - 1) * bW.exteriorPowerTopEquiv (LinearEquiv.ofEq _ _
      (congrArg (⋀[F]^· W) hdegW2)
      (exteriorPower.wedge F W (m - ℓ) (ℓ - 1) f₂ (pluckerRep L'.1)))
    have hmk_wd : ∀ w₁ w₂ : W, w₁ - w₂ ∈ L'.1.submodule →
        L'.1.submodule.map W.subtype ⊔ Submodule.span F {W.subtype w₁ + e_m} =
          L'.1.submodule.map W.subtype ⊔ Submodule.span F {W.subtype w₂ + e_m} := by
      intro w₁ w₂ hsub
      have h1 : W.subtype w₁ + e_m = W.subtype (w₁ - w₂) + (W.subtype w₂ + e_m) := by
        rw [map_sub]; abel
      have h2 : W.subtype w₂ + e_m = -(W.subtype (w₁ - w₂)) + (W.subtype w₁ + e_m) := by
        rw [map_sub]; abel
      refine le_antisymm (sup_le le_sup_left (Submodule.span_le.mpr
        (Set.singleton_subset_iff.mpr ?_))) (sup_le le_sup_left (Submodule.span_le.mpr
        (Set.singleton_subset_iff.mpr ?_)))
      · rw [h1]; exact Submodule.add_mem _
          (Submodule.mem_sup_left (Submodule.mem_map_of_mem hsub))
          (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
      · rw [h2]; exact Submodule.add_mem _
          (Submodule.neg_mem _ (Submodule.mem_sup_left (Submodule.mem_map_of_mem hsub)))
          (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
    have hdim_mk : ∀ w : W,
        Module.finrank F ↥(L'.1.submodule.map W.subtype ⊔
          Submodule.span F {W.subtype w + e_m}) = ℓ := fun w ↦ by
      have hx_not : W.subtype w + e_m ∉ L'.1.submodule.map W.subtype := fun hmem ↦
        he_m (by simpa using W.sub_mem (Submodule.map_subtype_le W _ hmem) w.2)
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq (L'.1.submodule.map W.subtype)
        (Submodule.span F {W.subtype w + e_m})
      rw [inf_span_singleton_eq_bot_of_notMem hx_not, finrank_bot, add_zero,
        Submodule.finrank_map_subtype_eq, L'.1.finrank_submodule,
        finrank_span_singleton (fun h0 ↦ hx_not (by rw [h0]; exact Submodule.zero_mem _))] at hmod
      omega
    let liftL : (W ⧸ L'.1.submodule) → Grassmannian F ℓ V :=
      Quotient.lift (fun w : W ↦ mkGrassmannian _ (hdim_mk w))
        (fun w₁ w₂ hrel ↦ Grassmannian.ext (hmk_wd w₁ w₂
          ((Submodule.Quotient.eq L'.1.submodule).mp (Quotient.sound hrel))))
    have hliftL_inj : Function.Injective liftL := fun q₁ q₂ heq ↦ by
      induction q₁ using Quotient.inductionOn with
      | h w₁ =>
        induction q₂ using Quotient.inductionOn with
        | h w₂ =>
          have hsub_eq := congrArg Grassmannian.submodule heq
          change L'.1.submodule.map W.subtype ⊔ Submodule.span F {W.subtype w₁ + e_m} =
            L'.1.submodule.map W.subtype ⊔ Submodule.span F {W.subtype w₂ + e_m} at hsub_eq
          have hmem : W.subtype w₁ + e_m ∈
              L'.1.submodule.map W.subtype ⊔ Submodule.span F {W.subtype w₂ + e_m} :=
            hsub_eq ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
          rcases Submodule.mem_sup.mp hmem with ⟨z, ⟨u, hu, rfl⟩, y, hy, hzy⟩
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
          have hc1 : c = 1 := by
            by_contra hcne
            have hce : (c - 1) • e_m = W.subtype (w₁ - u - c • w₂) := by
              have h1 : W.subtype u + (c • W.subtype w₂ + c • e_m) = W.subtype w₁ + e_m := by
                simpa [smul_add] using hzy
              rw [map_sub, map_sub, map_smul, sub_smul, one_smul]
              calc c • e_m - e_m
                  = (W.subtype u + (c • W.subtype w₂ + c • e_m)) -
                      (W.subtype u + c • W.subtype w₂ + e_m) := by abel
                _ = (W.subtype w₁ + e_m) - (W.subtype u + c • W.subtype w₂ + e_m) := by rw [h1]
                _ = W.subtype w₁ - W.subtype u - c • W.subtype w₂ := by abel
            have heW : e_m ∈ W := by
              have h1 : e_m = (c - 1)⁻¹ • W.subtype (w₁ - u - c • w₂) := by
                rw [← hce, inv_smul_smul₀ (sub_ne_zero.mpr hcne)]
              rw [h1]; exact W.smul_mem _ (w₁ - u - c • w₂).2
            exact he_m heW
          rw [hc1, one_smul] at hzy
          have hweq : W.subtype (w₁ - w₂) = W.subtype u := by
            rw [map_sub]
            calc W.subtype w₁ - W.subtype w₂
                = (W.subtype w₁ + e_m) - (W.subtype w₂ + e_m) := by abel
              _ = (W.subtype u + (W.subtype w₂ + e_m)) - (W.subtype w₂ + e_m) := by rw [hzy]
              _ = W.subtype u := by abel
          change Submodule.Quotient.mk w₁ = Submodule.Quotient.mk w₂
          exact (Submodule.Quotient.eq L'.1.submodule).mpr (by rwa [W.injective_subtype hweq])
    have hliftL_inf : ∀ q : W ⧸ L'.1.submodule,
        (liftL q).submodule ⊓ W = L'.1.submodule.map W.subtype := fun q ↦ by
      induction q using Quotient.inductionOn with
      | h w =>
        change (L'.1.submodule.map W.subtype ⊔ Submodule.span F {W.subtype w + e_m}) ⊓ W =
          L'.1.submodule.map W.subtype
        refine le_antisymm ?_ (le_inf le_sup_left (Submodule.map_subtype_le W _))
        rintro x ⟨hx_sup, hxW⟩
        rcases Submodule.mem_sup.mp hx_sup with ⟨z, hz, y, hy, rfl⟩
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
        have hc0 : c = 0 := by
          by_contra hcne
          have hmemW : c • (W.subtype w + e_m) ∈ W := by
            simpa using W.sub_mem hxW (Submodule.map_subtype_le W _ hz)
          have heW : e_m ∈ W := by
            have h1 := W.sub_mem (W.smul_mem c⁻¹ hmemW) w.2
            simp only [inv_smul_smul₀ hcne, Submodule.coe_subtype, add_sub_cancel_left] at h1
            exact h1
          exact he_m heW
        simpa [hc0] using hz
    have hliftL_eval : ∀ q : W ⧸ L'.1.submodule,
        grassmannEval b (by omega) f (liftL q) ≠ 0 ↔ ψ q + c₂ ≠ 0 := fun q ↦ by
      refine Submodule.Quotient.induction_on L'.1.submodule q fun w ↦ ?_
      have hliftL_mk : liftL (Submodule.Quotient.mk w) = mkGrassmannian _ (hdim_mk w) := rfl
      rw [hliftL_mk, Submodule.liftQ_apply, grassmannEval_apply, ne_eq, ne_eq,
        evalOnBasis_hyperplane_decomp_not_le (by omega) (by omega) b W bW he_m
          f₁ f₂ hf L'.1 w (mkGrassmannian _ (hdim_mk w)) rfl]
      rfl
    have hpi_inf : ∀ {L : S}, π L = L' →
        L.1.submodule ⊓ W = L'.1.submodule.map W.subtype := fun {L} hL ↦ by
      have hsub : (L.1.submodule ⊓ W).comap W.subtype = L'.1.submodule :=
        congrArg (fun z : S' ↦ z.1.submodule) hL
      rw [← hsub, Submodule.map_comap_subtype, inf_of_le_right inf_le_right]
    let mkS : (q : W ⧸ L'.1.submodule) → ψ q + c₂ ≠ 0 → S := fun q hq' ↦
      have hinf := hliftL_inf q
      have hnot : ¬ (liftL q).submodule ≤ W := fun hle ↦ by
        rw [inf_eq_left.mpr hle] at hinf
        have h1 := congrArg (fun S : Submodule F V ↦ Module.finrank F S) hinf
        rw [(liftL q).finrank_submodule, Submodule.finrank_map_subtype_eq,
          L'.1.finrank_submodule] at h1
        omega
      have hnot_schub : liftL q ∉ schubertVariety A := by
        rw [mem_schubertVariety_secondMinSeq_iff hℓ hm hdimV A (liftL q), not_not, hA0]
        have hA0W : (annihilatorSubspace f₁).map W.subtype ≤ W := Submodule.map_subtype_le W _
        rw [← inf_of_le_left hA0W, ← inf_assoc, inf_right_comm (liftL q).submodule _ W, hinf,
          ← Submodule.map_inf _ W.injective_subtype, (Finset.mem_filter.mp L'.2).2,
          Submodule.map_bot]
      ⟨liftL q, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (mem_grassmannSupport_iff b (by omega) f (liftL q)).mpr
          ((hliftL_eval q).mpr hq'), hnot_schub, hnot⟩⟩
    have hmkS_surj : ∀ L : S, π L = L' → ∃ q : W ⧸ L'.1.submodule, liftL q = L.1 := fun L hL ↦ by
      obtain ⟨w, hw⟩ := exists_sup_span_add_em_of_inf_eq (by omega) hdimV W hdimW he_m L'.1 L.1
        (hpi_inf hL)
      exact ⟨Submodule.Quotient.mk w, Grassmannian.ext hw.symm⟩
    have hbij :
        (Finset.univ.filter (fun L : S ↦ π L = L')).card =
          (Finset.univ.filter (fun q : W ⧸ L'.1.submodule ↦ ψ q + c₂ ≠ 0)).card := by
      refine Finset.card_bij'
        (fun L hL ↦ Classical.choose (hmkS_surj L (Finset.mem_filter.mp hL).2))
        (fun q hq ↦ mkS q (Finset.mem_filter.mp hq).2)
        (fun L hL ↦ by
          have hL_eq := Classical.choose_spec (hmkS_surj L (Finset.mem_filter.mp hL).2)
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hliftL_eval _).mp ?_⟩
          rw [hL_eq]
          exact (mem_grassmannSupport_iff b (by omega) f L.1).mp (Finset.mem_filter.mp L.2).2.1)
        (fun q _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext (Grassmannian.ext (by
          change ((liftL q).submodule ⊓ W).comap W.subtype = L'.1.submodule
          rw [hliftL_inf q, Submodule.comap_map_eq_of_injective W.injective_subtype]))⟩)
        (fun L hL ↦ Subtype.ext (Classical.choose_spec (hmkS_surj L (Finset.mem_filter.mp hL).2)))
        (fun q hq ↦ hliftL_inj (Classical.choose_spec (hmkS_surj (mkS q (Finset.mem_filter.mp hq).2)
          (Subtype.ext (Grassmannian.ext (by
            change ((liftL q).submodule ⊓ W).comap W.subtype = L'.1.submodule
            rw [hliftL_inf q, Submodule.comap_map_eq_of_injective W.injective_subtype]))))))
    have hdim_q : Module.finrank F (W ⧸ L'.1.submodule) = m - ℓ := by
      have : Module.Finite F W := inferInstance
      have h1 := Submodule.finrank_quotient_add_finrank L'.1.submodule
      rw [hdimW, L'.1.finrank_submodule] at h1; omega
    have hcard_q : Fintype.card (W ⧸ L'.1.submodule) = q ^ (m - ℓ) := by
      rw [← Nat.card_eq_fintype_card,
        Module.natCard_eq_pow_finrank (K := F) (V := W ⧸ L'.1.submodule),
        Nat.card_eq_fintype_card, hdim_q]
    have hcard_ker :
        (Finset.univ.filter (fun q : W ⧸ L'.1.submodule ↦ ψ q + c₂ = 0)).card =
          q ^ (m - ℓ - 1) := by
      obtain ⟨q₀, hq₀⟩ := hψ_surj (-c₂)
      have hdim_ker : Module.finrank F (LinearMap.ker ψ) = m - ℓ - 1 := by
        have h1 := LinearMap.finrank_range_add_finrank_ker ψ
        rw [LinearMap.range_eq_top.mpr hψ_surj, finrank_top, Module.finrank_self, hdim_q] at h1
        omega
      have hbij_ker :
          (Finset.univ.filter (fun q : W ⧸ L'.1.submodule ↦ ψ q + c₂ = 0)).card =
            Fintype.card (LinearMap.ker ψ) := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr
          ⟨fun q ↦ ⟨q.1 - q₀, by
            rw [LinearMap.mem_ker, map_sub, hq₀, sub_neg_eq_add]
            exact (Finset.mem_filter.mp q.2).2⟩,
           fun k ↦ ⟨k.1 + q₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [map_add, LinearMap.mem_ker.mp k.2, zero_add, hq₀, neg_add_cancel]⟩⟩,
           fun _ ↦ Subtype.ext (sub_add_cancel _ _),
           fun _ ↦ Subtype.ext (add_sub_cancel_right _ _)⟩
      rw [hbij_ker, ← Nat.card_eq_fintype_card,
        Module.natCard_eq_pow_finrank (K := F) (V := LinearMap.ker ψ),
        Nat.card_eq_fintype_card, hdim_ker]
    have hsplit_q := Finset.card_filter_add_card_filter_not
      (fun q : W ⧸ L'.1.submodule ↦ ψ q + c₂ = 0) (s := Finset.univ)
    rw [Finset.card_univ, hcard_q, hcard_ker] at hsplit_q
    have hne_card :
        (Finset.univ.filter (fun q : W ⧸ L'.1.submodule ↦ ψ q + c₂ ≠ 0)).card =
          q ^ (m - ℓ) - q ^ (m - ℓ - 1) := by
      simp_rw [← ne_eq] at hsplit_q
      omega
    have hpow_sub : q ^ (m - ℓ) - q ^ (m - ℓ - 1) = q ^ (m - ℓ - 1) * (q - 1) := by
      have h1 : q ^ (m - ℓ) = q ^ (m - ℓ - 1) * q := by rw [← pow_succ]; congr 1; omega
      rw [h1]
      nth_rw 2 [← mul_one (q ^ (m - ℓ - 1))]
      rw [← Nat.mul_sub_left_distrib]
    rw [hbij, hne_card, hpow_sub]
  have hS'_card : S'.card = qBinom q ℓ (ℓ - 1) * q ^ ((m - ℓ - 1) * (ℓ - 1)) := by
    have hbijS' :
        S'.card =
          (Finset.univ.filter (fun U : Submodule F W ↦
            Module.finrank F U = Module.finrank F (⊥ : Submodule F W) + (ℓ - 1) ∧
              U ⊓ annihilatorSubspace f₁ = ⊥)).card := by
      refine Finset.card_bij' (fun L' _ ↦ L'.submodule)
        (fun U hU ↦ mkGrassmannian U (by
          have := (Finset.mem_filter.mp hU).2.1; rwa [finrank_bot, zero_add] at this))
        (fun L' hL' ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [L'.finrank_submodule, finrank_bot, zero_add], (Finset.mem_filter.mp hL').2⟩)
        (fun U hU ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hU).2.2⟩)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    rw [hbijS', Submodule.card_finrank_eq_add_and_inf_eq (annihilatorSubspace f₁) ⊥ bot_le (ℓ - 1),
      hdimW, hf₁.finrank_annihilatorSubspace, finrank_bot, Nat.sub_zero,
      show m - 1 - (m - ℓ - 1) = ℓ by omega]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hsum,
    Finset.sum_congr rfl fun L' _ ↦ hfib L', Finset.sum_const, Finset.card_univ, Fintype.card_coe,
    smul_eq_mul, hS'_card]
  have hqb : qBinom q ℓ (ℓ - 1) * (q - 1) = q ^ ℓ - 1 := by
    have h1 := qBinom_succ_self_mul_sub_one q (ℓ - 1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ ℓ)] at h1
  calc qBinom q ℓ (ℓ - 1) * q ^ ((m - ℓ - 1) * (ℓ - 1)) * (q ^ (m - ℓ - 1) * (q - 1))
      = (qBinom q ℓ (ℓ - 1) * (q - 1)) * (q ^ ((m - ℓ - 1) * (ℓ - 1)) * q ^ (m - ℓ - 1)) := by
          ring
    _ = (q ^ ℓ - 1) * q ^ ((m - ℓ - 1) * (ℓ - 1) + (m - ℓ - 1)) := by rw [hqb, pow_add]
    _ = (q ^ ℓ - 1) * q ^ (ℓ * (m - ℓ - 1)) := by
          congr 2; calc (m - ℓ - 1) * (ℓ - 1) + (m - ℓ - 1)
              = (m - ℓ - 1) * ((ℓ - 1) + 1) := by ring
            _ = ℓ * (m - ℓ - 1) := by rw [Nat.sub_add_cancel (by omega), mul_comm]

/-- **Datta–Dutta Proposition 4.6 (complement identity)**: if $W \le V$ is a hyperplane
($\dim_F W = m - 1$), $e_m \notin W$, $f = e_m \wedge f_1 + f_2$ with
$f_1 \in \bigwedge^{m-\ell-1} W$ decomposable and $f_2 \in \bigwedge^{m-\ell} W$, and $A$ is a
partial flag for $\theta = (m - \ell - 1, m - \ell + 2, \dots, m)$ with $A_1 = V_{f_1}$, then
$|W(f) \setminus \Omega_\theta(\ell, m)| = q^{\ell(m-\ell)}$ (with no hypothesis on
$\mathrm{wt}(c_f)$). -/
theorem card_grassmannSupport_sdiff_schubertVariety_secondMinSeq [Fintype F]
    [FiniteDimensional F V] {ℓ m : ℕ} (hℓ : 2 ≤ ℓ) (hm : ℓ + 2 ≤ m)
    (b : Module.Basis (Fin m) F V) (W : Submodule F V) (hdimW : Module.finrank F W = m - 1)
    {e_m : V} (he_m : e_m ∉ W)
    {f₁ : ⋀[F]^(m - ℓ - 1) W} (hf₁ : IsDecomposable f₁) (f₂ : ⋀[F]^(m - ℓ) W)
    {f : ⋀[F]^(m - ℓ) V}
    (hf : f =
      LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) (by omega : m - ℓ - 1 + 1 = m - ℓ))
        (TauCeti.ExteriorAlgebra.wedgeLeft e_m (m - ℓ - 1)
          (exteriorPower.map (m - ℓ - 1) W.subtype f₁)) +
      exteriorPower.map (m - ℓ) W.subtype f₂)
    (A : PartialFlag F V (DimensionSeq.secondMinSeq ℓ m hℓ hm))
    (hA0 : A.subspace ⟨0, by omega⟩ = (annihilatorSubspace f₁).map W.subtype) :
    Nat.card {L : Grassmannian F ℓ V //
      L ∈ grassmannSupport b (by omega) f ∧ L ∉ schubertVariety A} =
      Fintype.card F ^ (ℓ * (m - ℓ)) := by
  classical
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  let bW : Module.Basis (Fin (m - 1)) F W := Module.finBasisOfFinrankEq F W hdimW
  have h1 := card_grassmannSupport_sdiff_le_hyperplane hℓ hm b W bW he_m hf₁ f₂ hf A hA0
  have h2 := card_grassmannSupport_sdiff_not_le_hyperplane hℓ hm b W bW he_m hf₁ f₂ hf A hA0
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h1 h2 ⊢
  have hsplit := Finset.card_filter_add_card_filter_not
    (fun L : Grassmannian F ℓ V ↦ L.submodule ≤ W)
    (s := Finset.univ.filter (fun L : Grassmannian F ℓ V ↦
      L ∈ grassmannSupport b (by omega) f ∧ L ∉ schubertVariety A))
  rw [Finset.filter_filter, Finset.filter_filter] at hsplit
  have heq1 :
      (Finset.univ.filter (fun L : Grassmannian F ℓ V ↦
        (L ∈ grassmannSupport b (by omega) f ∧ L ∉ schubertVariety A) ∧ L.submodule ≤ W)).card =
      (Finset.univ.filter (fun L : Grassmannian F ℓ V ↦
        L ∈ grassmannSupport b (by omega) f ∧ L ∉ schubertVariety A ∧ L.submodule ≤ W)).card := by
    congr 2; ext L; simp [and_assoc]
  have heq2 :
      (Finset.univ.filter (fun L : Grassmannian F ℓ V ↦
        (L ∈ grassmannSupport b (by omega) f ∧ L ∉ schubertVariety A) ∧ ¬ L.submodule ≤ W)).card =
      (Finset.univ.filter (fun L : Grassmannian F ℓ V ↦
        L ∈ grassmannSupport b (by omega) f ∧ L ∉ schubertVariety A ∧ ¬ L.submodule ≤ W)).card := by
    congr 2; ext L; simp [and_assoc]
  rw [heq1, heq2, h1, h2] at hsplit
  set q := Fintype.card F
  have hq : 1 ≤ q ^ ℓ := Nat.one_le_pow _ _ Fintype.card_pos
  have hpow : q ^ (ℓ * (m - ℓ - 1)) + (q ^ ℓ - 1) * q ^ (ℓ * (m - ℓ - 1)) = q ^ (ℓ * (m - ℓ)) := by
    have hmul : q ^ ℓ * q ^ (ℓ * (m - ℓ - 1)) = q ^ (ℓ * (m - ℓ)) := by
      rw [← pow_add]; congr 1
      have : m - ℓ = 1 + (m - ℓ - 1) := by omega
      conv_rhs => rw [this, mul_add, mul_one]
    have hmul_z : (q ^ ℓ : ℤ) * (q ^ (ℓ * (m - ℓ - 1)) : ℤ) = (q ^ (ℓ * (m - ℓ)) : ℤ) := by
      exact_mod_cast hmul
    have hz : (q ^ (ℓ * (m - ℓ - 1)) : ℤ) + ((q ^ ℓ - 1 : ℕ) : ℤ) * (q ^ (ℓ * (m - ℓ - 1)) : ℤ) =
        (q ^ (ℓ * (m - ℓ)) : ℤ) := by
      rw [Nat.cast_sub hq]; push_cast; linear_combination hmul_z
    exact Int.ofNat.inj hz
  omega

/-- Exact weight decomposition
$\mathrm{wt}_{G(\ell, V)}(c_f) = \mathrm{wt}_{\Omega_\theta(\ell, m)}(c_f) + q^{\ell(m-\ell)}$ under
the hypotheses of Datta–Dutta Proposition 4.6. -/
theorem hammingNorm_grassmannEval_eq_schubertEval_add_of_hyperplane_min [Fintype F] [DecidableEq F]
    [FiniteDimensional F V] {ℓ m : ℕ} (hℓ : 2 ≤ ℓ) (hm : ℓ + 2 ≤ m)
    (b : Module.Basis (Fin m) F V) (W : Submodule F V) (hdimW : Module.finrank F W = m - 1)
    {e_m : V} (he_m : e_m ∉ W)
    {f₁ : ⋀[F]^(m - ℓ - 1) W} (hf₁ : IsDecomposable f₁) (f₂ : ⋀[F]^(m - ℓ) W)
    {f : ⋀[F]^(m - ℓ) V}
    (hf : f =
      LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) (by omega : m - ℓ - 1 + 1 = m - ℓ))
        (TauCeti.ExteriorAlgebra.wedgeLeft e_m (m - ℓ - 1)
          (exteriorPower.map (m - ℓ - 1) W.subtype f₁)) +
      exteriorPower.map (m - ℓ) W.subtype f₂)
    (A : PartialFlag F V (DimensionSeq.secondMinSeq ℓ m hℓ hm))
    (hA0 : A.subspace ⟨0, by omega⟩ = (annihilatorSubspace f₁).map W.subtype) :
    hammingNorm (grassmannEval b (by omega) f) =
      hammingNorm (schubertEval A b (by omega) f) + Fintype.card F ^ (ℓ * (m - ℓ)) := by
  classical
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  have hcomp := card_grassmannSupport_sdiff_schubertVariety_secondMinSeq hℓ hm b W hdimW he_m hf₁ f₂
    hf A hA0
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcomp
  simp only [mem_grassmannSupport_iff] at hcomp
  have hsplit := Finset.card_filter_add_card_filter_not
    (fun L : Grassmannian F ℓ V ↦ L ∈ schubertVariety A)
    (s := Finset.univ.filter (fun L : Grassmannian F ℓ V ↦ grassmannEval b (by omega) f L ≠ 0))
  rw [Finset.filter_filter, Finset.filter_filter] at hsplit
  have hwt_g :
      (Finset.univ.filter (fun L : Grassmannian F ℓ V ↦ grassmannEval b (by omega) f L ≠ 0)).card =
        hammingNorm (grassmannEval b (by omega) f) := by
    rw [hammingNorm, Finset.filter_congr_decidable]
  have hwt_s :
      (Finset.univ.filter (fun L : Grassmannian F ℓ V ↦
        grassmannEval b (by omega) f L ≠ 0 ∧ L ∈ schubertVariety A)).card =
        hammingNorm (schubertEval A b (by omega) f) := by
    rw [hammingNorm, Finset.filter_congr_decidable]
    refine Finset.card_bij' (fun L hL ↦ ⟨L, (Finset.mem_filter.mp hL).2.2⟩) (fun L _ ↦ L.1)
      (fun L hL ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa [schubertEval_apply, grassmannEval_apply] using (Finset.mem_filter.mp hL).2.1⟩)
      (fun L hL ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa [schubertEval_apply, grassmannEval_apply] using (Finset.mem_filter.mp hL).2,
        L.2⟩)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  rw [hwt_g, hwt_s, hcomp] at hsplit
  exact hsplit.symm

/-- **Datta–Dutta Proposition 4.6**: under the hyperplane decomposition hypotheses above, if
$\mathrm{wt}_{G(\ell, V)}(c_f) = q^{\ell(m-\ell) - 2}(q^2 + 1)$, then $c_f$ is a minimum-weight
codeword of $C_\theta(\ell, m)$, i.e.,
$\mathrm{wt}_{\Omega_\theta(\ell, m)}(c_f) = q^{\delta(\theta)}$. -/
theorem hammingNorm_schubertEval_secondMinSeq_of_hyperplane_min [Fintype F] [DecidableEq F]
    [FiniteDimensional F V] {ℓ m : ℕ} (hℓ : 2 ≤ ℓ) (hm : ℓ + 2 ≤ m)
    (b : Module.Basis (Fin m) F V) (W : Submodule F V) (hdimW : Module.finrank F W = m - 1)
    {e_m : V} (he_m : e_m ∉ W)
    {f₁ : ⋀[F]^(m - ℓ - 1) W} (hf₁ : IsDecomposable f₁) (f₂ : ⋀[F]^(m - ℓ) W)
    {f : ⋀[F]^(m - ℓ) V}
    (hf : f =
      LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) (by omega : m - ℓ - 1 + 1 = m - ℓ))
        (TauCeti.ExteriorAlgebra.wedgeLeft e_m (m - ℓ - 1)
          (exteriorPower.map (m - ℓ - 1) W.subtype f₁)) +
      exteriorPower.map (m - ℓ) W.subtype f₂)
    (A : PartialFlag F V (DimensionSeq.secondMinSeq ℓ m hℓ hm))
    (hA0 : A.subspace ⟨0, by omega⟩ = (annihilatorSubspace f₁).map W.subtype)
    (hwt : hammingNorm (grassmannEval b (by omega) f) =
      Fintype.card F ^ (ℓ * (m - ℓ) - 2) * (Fintype.card F ^ 2 + 1)) :
    hammingNorm (schubertEval A b (by omega) f) =
      Fintype.card F ^ (DimensionSeq.secondMinSeq ℓ m hℓ hm).delta := by
  have heq := hammingNorm_grassmannEval_eq_schubertEval_add_of_hyperplane_min hℓ hm b W hdimW he_m
    hf₁ f₂ hf A hA0
  rw [hwt] at heq
  have h2le : 2 ≤ ℓ * (m - ℓ) := by have := Nat.mul_le_mul hℓ (by omega : 2 ≤ m - ℓ); omega
  have hpow : Fintype.card F ^ (ℓ * (m - ℓ) - 2) * (Fintype.card F ^ 2 + 1) =
      Fintype.card F ^ (ℓ * (m - ℓ) - 2) + Fintype.card F ^ (ℓ * (m - ℓ)) := by
    have hp : Fintype.card F ^ (ℓ * (m - ℓ)) =
        Fintype.card F ^ (ℓ * (m - ℓ) - 2) * Fintype.card F ^ 2 := by
      rw [← pow_add, Nat.sub_add_cancel h2le]
    rw [hp]; ring
  rw [DimensionSeq.delta_secondMinSeq]
  omega

end DattaDuttaProp46

end Papers.arxiv_2609_04916
