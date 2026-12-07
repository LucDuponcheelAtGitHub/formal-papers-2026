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

public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
public import Papers.arxiv_2609_04916.Decomposability

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Projection
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.LinearIndependent.Fin

/-!
# Bivector Support, Darboux Symplectic Normal Form, and Rank-4 Enumeration

This module develops the theory of alternating $2$-vectors $\xi \in \bigwedge^2 V$ needed in
Section 4 of Muskan Khaneja and Prasant Singh, *Minimum Schubert Codewords and Second-Minimum
Grassmann Codewords* (`arXiv:2609.04916v2`):

1. **Contraction and bivector support**: `bivectorContract` ($\beta \mapsto \beta \lrcorner \xi$),
   skew-symmetry, vanishing criterion (`bivectorContract_eq_zero_iff`), `bivectorSupport`,
   subspace factorization (`exists_map_subtype_of_bivectorSupport_le`), and `bivectorRank`.
2. **Darboux symplectic normal form (over any field, including characteristic $2$)**: every
   $\xi \in \bigwedge^2 V$ decomposes as $\sum_{i=1}^r v_{2i-1} \wedge v_{2i}$ on a linearly
   independent $(2r)$-tuple spanning `bivectorSupport ξ`, so `bivectorRank ξ` is always even and
   `bivectorRank (η + u ∧ v) ≤ 4` when `η` is decomposable.
3. **Rank-4 characterization and counting**: $\mathrm{rank}(\xi) = 4$ iff $\xi = w_1 \wedge w_2 +
   w_3 \wedge w_4$ for $4$ linearly independent vectors; and over $\mathbb{F}_q$, the number of
   rank-4 bivectors in an $n$-dimensional space is $\binom{n}{4}_q q^2 (q - 1)(q^3 - 1)$.

## Main declarations

- `Papers.arxiv_2609_04916.bivectorContract`, `Papers.arxiv_2609_04916.bivectorSupport`,
  `Papers.arxiv_2609_04916.bivectorRank`.
- `Papers.arxiv_2609_04916.exists_darboux_of_bivector`,
  `Papers.arxiv_2609_04916.even_bivectorRank`,
  `Papers.arxiv_2609_04916.bivectorRank_eq_two_iff_isDecomposable`,
  `Papers.arxiv_2609_04916.bivectorRank_eq_four_iff`,
  `Papers.arxiv_2609_04916.bivectorRank_add_wedge_le_four`,
  `Papers.arxiv_2609_04916.bivectorRank_eq_four_of_wedge_not_isDecomposable`.
- `Papers.arxiv_2609_04916.card_bivectorRank_eq_two`,
  `Papers.arxiv_2609_04916.card_bivectorRank_eq_four`.

## Source correspondence

- Section 4 (`main.tex`, lines 540–735): rank of alternating
  $2$-vectors in Theorem `2a`, Lemma `d`, Theorem `2b`, and the rank-$4$ count $N(\ell + 2, 4)$ in
  Theorem 4.4.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_04916

open scoped BigOperators

section ContractionAndSupport

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

private lemma oneEquiv_symm_eq_ιMulti {M : Type*} [AddCommGroup M] [Module F M] (x : M) :
    (exteriorPower.oneEquiv F M).symm x = exteriorPower.ιMulti F 1 (fun _ ↦ x) :=
  (exteriorPower.oneEquiv F M).injective (by simp [exteriorPower.oneEquiv_ιMulti])

/-- Contraction of a bivector $\xi \in \bigwedge^2 V$ by a dual covector $\beta \in V^*$,
defined as a linear map $V^* \to_\ell V$. -/
noncomputable def bivectorContract (ξ : ⋀[F]^2 V) : Module.Dual F V →ₗ[F] V :=
  (exteriorPower.contract F V 1).flip ξ ∘ₗ
    (exteriorPower.oneEquiv F (Module.Dual F V)).symm.toLinearMap

/-- Definitional unfolding of `bivectorContract`. -/
theorem bivectorContract_def (ξ : ⋀[F]^2 V) :
    bivectorContract ξ =
      (exteriorPower.contract F V 1).flip ξ ∘ₗ
        (exteriorPower.oneEquiv F (Module.Dual F V)).symm.toLinearMap := by
  rfl

/-- Pointwise evaluation of `bivectorContract`. -/
theorem bivectorContract_apply (ξ : ⋀[F]^2 V) (β : Module.Dual F V) :
    bivectorContract ξ β =
      exteriorPower.contract F V 1 ((exteriorPower.oneEquiv F (Module.Dual F V)).symm β) ξ := by
  rfl

@[simp]
theorem bivectorContract_zero : bivectorContract (0 : ⋀[F]^2 V) = 0 := by
  ext β; simp [bivectorContract_apply]

theorem bivectorContract_add (ξ₁ ξ₂ : ⋀[F]^2 V) :
    bivectorContract (ξ₁ + ξ₂) = bivectorContract ξ₁ + bivectorContract ξ₂ := by
  ext β; simp [bivectorContract_apply]

theorem bivectorContract_sub (ξ₁ ξ₂ : ⋀[F]^2 V) :
    bivectorContract (ξ₁ - ξ₂) = bivectorContract ξ₁ - bivectorContract ξ₂ := by
  ext β; simp [bivectorContract_apply]

@[simp]
theorem bivectorContract_smul (c : F) (ξ : ⋀[F]^2 V) :
    bivectorContract (c • ξ) = c • bivectorContract ξ := by
  ext β; simp [bivectorContract_apply]

/-- Contraction of a pure bivector $v_0 \wedge v_1$ by $\beta \in V^*$ equals
$\beta(v_0) v_1 - \beta(v_1) v_0$. -/
@[simp]
theorem bivectorContract_ιMulti (v : Fin 2 → V) (β : Module.Dual F V) :
    bivectorContract (exteriorPower.ιMulti F 2 v) β = β (v 0) • v 1 - β (v 1) • v 0 := by
  rw [bivectorContract_apply, exteriorPower.contract_ιMulti, Fin.sum_univ_two,
    oneEquiv_symm_eq_ιMulti]
  have hdet0 :
      exteriorPower.pairingDual F V 1 (exteriorPower.ιMulti F 1 (fun _ ↦ β))
        (exteriorPower.ιMulti F 1 (v ∘ Fin.succAbove 0)) = β (v 1) := by
    rw [exteriorPower.pairingDual_ιMulti_ιMulti]
    simp
  have hdet1 :
      exteriorPower.pairingDual F V 1 (exteriorPower.ιMulti F 1 (fun _ ↦ β))
        (exteriorPower.ιMulti F 1 (v ∘ Fin.succAbove 1)) = β (v 0) := by
    rw [exteriorPower.pairingDual_ιMulti_ιMulti]
    simp
  rw [hdet0, hdet1]
  simp [sub_eq_add_neg, add_comm]

/-- Dual pairing identity
$\alpha(\mathrm{bivectorContract}\,\xi\,\beta) = (\beta \wedge \alpha)(\xi)$. -/
theorem apply_bivectorContract (ξ : ⋀[F]^2 V) (α β : Module.Dual F V) :
    α (bivectorContract ξ β) =
      exteriorPower.pairingDual F V 2 (exteriorPower.ιMulti F 2 ![β, α]) ξ := by
  have happ : Fin.append (fun _ : Fin 1 ↦ β) (fun _ : Fin 1 ↦ α) = ![β, α] := by
    ext i; fin_cases i <;> rfl
  rw [bivectorContract_apply, exteriorPower.apply_contract, oneEquiv_symm_eq_ιMulti,
    oneEquiv_symm_eq_ιMulti, exteriorPower.wedge_ιMulti, happ]

/-- Contraction of a bivector is alternating: $\beta(\mathrm{bivectorContract}\,\xi\,\beta) = 0$. -/
@[simp]
theorem self_apply_bivectorContract (ξ : ⋀[F]^2 V) (β : Module.Dual F V) :
    β (bivectorContract ξ β) = 0 := by
  rw [apply_bivectorContract]
  have h0 : exteriorPower.ιMulti F 2 ![β, β] = 0 :=
    AlternatingMap.map_eq_zero_of_eq _ _ (i := 0) (j := 1) rfl (by decide)
  rw [h0, map_zero, LinearMap.zero_apply]

/-- Contraction of a bivector is skew-symmetric:
$\alpha(\mathrm{bivectorContract}\,\xi\,\beta) = -\beta(\mathrm{bivectorContract}\,\xi\,\alpha)$. -/
theorem bivectorContract_skew (ξ : ⋀[F]^2 V) (α β : Module.Dual F V) :
    α (bivectorContract ξ β) = -β (bivectorContract ξ α) := by
  rw [apply_bivectorContract, apply_bivectorContract]
  have hswap : exteriorPower.ιMulti F 2 ![β, α] =
      -(exteriorPower.ιMulti F 2 ![α, β]) := by
    have hcomp : ![β, α] = ![α, β] ∘ Equiv.swap (0 : Fin 2) 1 := by
      ext i; fin_cases i <;> rfl
    rw [hcomp, (exteriorPower.ιMulti F 2).map_perm ![α, β] (Equiv.swap 0 1),
      Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
    simp
  rw [hswap, map_neg, LinearMap.neg_apply]

/-- Naturality of `bivectorContract` under linear maps:
$\mathrm{bivectorContract}(\bigwedge^2 f(\xi))(\gamma) =
f(\mathrm{bivectorContract}(\xi)(\gamma \circ f))$. -/
theorem bivectorContract_map {W : Type*} [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (f : W →ₗ[F] V) (ξ : ⋀[F]^2 W) (γ : Module.Dual F V) :
    bivectorContract (exteriorPower.map 2 f ξ) γ = f (bivectorContract ξ (γ.comp f)) := by
  let L₁ : ⋀[F]^2 W →ₗ[F] V :=
    { toFun := fun η ↦ bivectorContract (exteriorPower.map 2 f η) γ
      map_add' := fun η₁ η₂ ↦ by simp [map_add, bivectorContract_add]
      map_smul' := fun c η ↦ by simp [map_smul, bivectorContract_smul] }
  let L₂ : ⋀[F]^2 W →ₗ[F] V :=
    { toFun := fun η ↦ f (bivectorContract η (γ.comp f))
      map_add' := fun η₁ η₂ ↦ by simp [bivectorContract_add, map_add]
      map_smul' := fun c η ↦ by simp [bivectorContract_smul, map_smul] }
  have hL : L₁ = L₂ := exteriorPower.linearMap_ext (by
    ext v
    change bivectorContract (exteriorPower.map 2 f (exteriorPower.ιMulti F 2 v)) γ =
      f (bivectorContract (exteriorPower.ιMulti F 2 v) (γ.comp f))
    rw [exteriorPower.map_apply_ιMulti, bivectorContract_ιMulti, bivectorContract_ιMulti,
      map_sub, map_smul, map_smul]
    rfl)
  exact congrArg (· ξ) hL

/-- The support subspace $S(\xi) = \mathrm{im}(\mathrm{bivectorContract}\,\xi) \le V$ of a bivector
$\xi \in \bigwedge^2 V$. -/
noncomputable def bivectorSupport (ξ : ⋀[F]^2 V) : Submodule F V :=
  LinearMap.range (bivectorContract ξ)

/-- Definitional unfolding of `bivectorSupport`. -/
theorem bivectorSupport_def (ξ : ⋀[F]^2 V) :
    bivectorSupport ξ = LinearMap.range (bivectorContract ξ) := by
  rfl

/-- Membership in `bivectorSupport ξ`. -/
@[simp, grind =]
theorem mem_bivectorSupport_iff (ξ : ⋀[F]^2 V) (v : V) :
    v ∈ bivectorSupport ξ ↔ ∃ β : Module.Dual F V, bivectorContract ξ β = v := by
  rfl

/-- The rank of a bivector $\xi \in \bigwedge^2 V$, defined as $\dim_F S(\xi)$. -/
noncomputable def bivectorRank (ξ : ⋀[F]^2 V) : ℕ :=
  Module.finrank F (bivectorSupport ξ)

/-- Definitional unfolding of `bivectorRank`. -/
theorem bivectorRank_def (ξ : ⋀[F]^2 V) :
    bivectorRank ξ = Module.finrank F (bivectorSupport ξ) := by
  rfl

@[simp]
theorem bivectorSupport_zero : bivectorSupport (0 : ⋀[F]^2 V) = ⊥ := by
  simp [bivectorSupport_def]

@[simp]
theorem bivectorRank_zero : bivectorRank (0 : ⋀[F]^2 V) = 0 := by
  rw [bivectorRank_def, bivectorSupport_zero, finrank_bot]

theorem bivectorSupport_smul_of_ne_zero {c : F} (hc : c ≠ 0) (ξ : ⋀[F]^2 V) :
    bivectorSupport (c • ξ) = bivectorSupport ξ := by
  ext v; simp only [mem_bivectorSupport_iff, bivectorContract_smul, LinearMap.smul_apply]
  refine ⟨fun ⟨β, hβ⟩ ↦ ⟨c • β, by simpa [map_smul] using hβ⟩,
    fun ⟨β, hβ⟩ ↦ ⟨c⁻¹ • β, by rw [map_smul, smul_smul, mul_inv_cancel₀ hc, one_smul, hβ]⟩⟩

theorem bivectorRank_smul_of_ne_zero {c : F} (hc : c ≠ 0) (ξ : ⋀[F]^2 V) :
    bivectorRank (c • ξ) = bivectorRank ξ := by
  rw [bivectorRank_def, bivectorSupport_smul_of_ne_zero hc, bivectorRank_def]

@[simp]
theorem bivectorSupport_neg (ξ : ⋀[F]^2 V) : bivectorSupport (-ξ) = bivectorSupport ξ := by
  rw [← neg_one_smul F ξ, bivectorSupport_smul_of_ne_zero (neg_ne_zero.mpr one_ne_zero)]

theorem bivectorSupport_add_le (ξ₁ ξ₂ : ⋀[F]^2 V) :
    bivectorSupport (ξ₁ + ξ₂) ≤ bivectorSupport ξ₁ ⊔ bivectorSupport ξ₂ := by
  rintro x ⟨β, rfl⟩
  rw [bivectorContract_add, LinearMap.add_apply]
  exact Submodule.add_mem_sup ⟨β, rfl⟩ ⟨β, rfl⟩

theorem bivectorSupport_ιMulti_le (u v : V) :
    bivectorSupport (exteriorPower.ιMulti F 2 ![u, v]) ≤ Submodule.span F {u, v} := by
  rintro _ ⟨β, rfl⟩
  rw [bivectorContract_ιMulti]
  exact Submodule.sub_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

theorem bivectorSupport_ιMulti_eq_span_range {v : Fin 2 → V} (hv : LinearIndependent F v) :
    bivectorSupport (exteriorPower.ιMulti F 2 v) = Submodule.span F (Set.range v) := by
  rw [bivectorSupport_def, bivectorContract_def,
    LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr (exteriorPower.oneEquiv F (Module.Dual F V)).symm.surjective),
    exteriorPower.range_contract_flip_ιMulti hv]

theorem bivectorSupport_ιMulti_eq_of_linearIndependent {u v : V}
    (huv : LinearIndependent F ![u, v]) :
    bivectorSupport (exteriorPower.ιMulti F 2 ![u, v]) = Submodule.span F {u, v} := by
  rw [bivectorSupport_ιMulti_eq_span_range huv]
  congr 1; ext x; simp [Set.mem_insert_iff, or_comm]

theorem bivectorRank_ιMulti_of_linearIndependent {u v : V}
    (huv : LinearIndependent F ![u, v]) :
    bivectorRank (exteriorPower.ιMulti F 2 ![u, v]) = 2 := by
  rw [bivectorRank_def, bivectorSupport_ιMulti_eq_span_range huv, finrank_span_eq_card huv,
    Fintype.card_fin]

theorem bivectorSupport_map_subtype (W : Submodule F V) (ξ : ⋀[F]^2 W) :
    bivectorSupport (exteriorPower.map 2 W.subtype ξ) = (bivectorSupport ξ).map W.subtype := by
  ext v
  simp only [mem_bivectorSupport_iff, Submodule.mem_map, Submodule.coe_subtype]
  refine ⟨fun ⟨γ, hγ⟩ ↦ ⟨bivectorContract ξ (γ.comp W.subtype), ⟨γ.comp W.subtype, rfl⟩, ?_⟩,
    fun ⟨w, ⟨β, hβ⟩, hwv⟩ ↦ ?_⟩
  · change W.subtype (bivectorContract ξ (γ.comp W.subtype)) = v
    rw [← bivectorContract_map, hγ]
  · obtain ⟨γ, rfl⟩ := Subspace.dualRestrict_surjective (W := W) β
    refine ⟨γ, ?_⟩
    rw [bivectorContract_map]; exact (congrArg W.subtype hβ).trans hwv

theorem bivectorRank_map_subtype (W : Submodule F V) (ξ : ⋀[F]^2 W) :
    bivectorRank (exteriorPower.map 2 W.subtype ξ) = bivectorRank ξ := by
  rw [bivectorRank_def, bivectorSupport_map_subtype, Submodule.finrank_map_subtype_eq,
    bivectorRank_def]

/-- Over a finite-dimensional space, `bivectorContract ξ = 0` iff `ξ = 0`. -/
theorem bivectorContract_eq_zero_iff (ξ : ⋀[F]^2 V) :
    bivectorContract ξ = 0 ↔ ξ = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  let b := Module.finBasis F V
  refine (b.exteriorPower 2).repr.injective ?_
  ext t
  rw [map_zero, Finsupp.zero_apply]
  obtain ⟨j, hj⟩ : t.val.Nonempty :=
    Finset.card_pos.mp (by rw [Set.powersetCard.mem_iff.mp t.2]; decide)
  refine exteriorPower.basis_repr_eq_zero_of_coord_contract_eq_zero b ξ (n := 1) ?_ hj
  intro η
  have hη : exteriorPower.contract F V 1 η ξ = 0 := by
    have heq := congrFun (congrArg DFunLike.coe h) (exteriorPower.oneEquiv F (Module.Dual F V) η)
    simpa [bivectorContract_apply] using heq
  rw [hη, map_zero]

/-- Over a finite-dimensional space, `bivectorRank ξ = 0` iff `ξ = 0`. -/
theorem bivectorRank_eq_zero_iff (ξ : ⋀[F]^2 V) :
    bivectorRank ξ = 0 ↔ ξ = 0 := by
  rw [bivectorRank_def, Submodule.finrank_eq_zero, bivectorSupport_def,
    LinearMap.range_eq_bot, bivectorContract_eq_zero_iff]

/-- If `bivectorSupport ξ ≤ W`, then `ξ` lies in the image of $\bigwedge^2 W \to \bigwedge^2 V$.
-/
theorem exists_map_subtype_of_bivectorSupport_le {ξ : ⋀[F]^2 V}
    {W : Submodule F V} (hW : bivectorSupport ξ ≤ W) :
    ∃ ξW : ⋀[F]^2 W, exteriorPower.map 2 W.subtype ξW = ξ := by
  classical
  obtain ⟨C, hWC⟩ := Submodule.exists_isCompl W
  let r := Module.finrank F W
  let s := Module.finrank F C
  let bW := Module.finBasisOfFinrankEq F W (rfl : Module.finrank F W = r)
  let bC := Module.finBasisOfFinrankEq F C (rfl : Module.finrank F C = s)
  let e : Module.Basis (Fin (r + s)) F V :=
    ((bW.prod bC).map (Submodule.prodEquivOfIsCompl W C hWC)).reindex finSumFinEquiv
  have he_left : ∀ i : Fin r, e (Fin.castAdd s i) = W.subtype (bW i) := fun i ↦ by
    have hinv : finSumFinEquiv.symm (Fin.castAdd s i) = Sum.inl i :=
      finSumFinEquiv.symm_apply_eq.mpr rfl
    simp only [e, Module.Basis.reindex_apply, Module.Basis.map_apply, hinv,
      Module.Basis.prod_apply, Sum.elim_inl, Function.comp_apply, Submodule.prodEquivOfIsCompl]
    exact add_zero _
  have hcoord_zero : ∀ k : Fin (r + s), r ≤ k.1 → ∀ x ∈ W, e.coord k x = 0 := by
    intro k hk x hx
    let w : W := ⟨x, hx⟩
    have hx_eq : x = ∑ i : Fin r, bW.repr w i • e (Fin.castAdd s i) := by
      calc x = W.subtype w := rfl
        _ = W.subtype (∑ i : Fin r, bW.repr w i • bW i) := by rw [bW.sum_repr]
        _ = ∑ i : Fin r, bW.repr w i • W.subtype (bW i) := by
            rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ map_smul W.subtype _ _
        _ = ∑ i : Fin r, bW.repr w i • e (Fin.castAdd s i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [he_left]
    rw [hx_eq, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : Fin.castAdd s i ≠ k := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    rw [map_smul, e.coord_apply, e.repr_self, Finsupp.single_eq_of_ne hne.symm, smul_zero]
  have hrepr_zero : ∀ t : Set.powersetCard (Fin (r + s)) 2,
      (∃ k ∈ t.val, r ≤ k.1) → (e.exteriorPower 2).repr ξ t = 0 := by
    rintro t ⟨k, hkt, hkr⟩
    refine exteriorPower.basis_repr_eq_zero_of_coord_contract_eq_zero e ξ (n := 1) ?_ hkt
    intro η
    refine hcoord_zero k hkr _ (hW ?_)
    exact ⟨exteriorPower.oneEquiv F (Module.Dual F V) η, by
      rw [bivectorContract_apply, LinearEquiv.symm_apply_apply]⟩
  have hin_range : ∀ t : Set.powersetCard (Fin (r + s)) 2,
      (∀ k ∈ t.val, k.1 < r) →
        exteriorPower.ιMulti_family F 2 e t ∈ LinearMap.range (exteriorPower.map 2 W.subtype) := by
    intro t hlt
    let u := Set.powersetCard.ofFinEmbEquiv.symm t
    have hu_lt : ∀ j : Fin 2, (u j).1 < r := fun j ↦
      hlt (u j) ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem t (u j)).mp ⟨j, rfl⟩)
    let w : Fin 2 → W := fun j ↦ bW ⟨(u j).1, hu_lt j⟩
    refine ⟨exteriorPower.ιMulti F 2 w, ?_⟩
    rw [exteriorPower.map_apply_ιMulti, exteriorPower.ιMulti_family]
    congr 1; ext j
    have heq : u j = Fin.castAdd s ⟨(u j).1, hu_lt j⟩ := Fin.ext rfl
    change W.subtype (w j) = e (u j)
    rw [heq, he_left]
  have hmem : ξ ∈ LinearMap.range (exteriorPower.map 2 W.subtype) := by
    rw [← (e.exteriorPower 2).sum_repr ξ]
    refine Submodule.sum_mem _ fun t _ ↦ ?_
    by_cases h : ∀ k ∈ t.val, k.1 < r
    · rw [exteriorPower.basis_apply]; exact Submodule.smul_mem _ _ (hin_range t h)
    · push Not at h
      obtain ⟨k, hkt, hkr⟩ := h
      rw [exteriorPower.basis_apply, hrepr_zero t ⟨k, hkt, hkr⟩, zero_smul]
      exact Submodule.zero_mem _
  exact hmem

end ContractionAndSupport

section DarbouxAndRankFour

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

omit [FiniteDimensional F V] in
private lemma linearIndependent_pair_of_dual {u w : V} {α β : Module.Dual F V}
    (hau : α u = 1) (haw : α w = 0) (hbu : β u = 0) (hbw : β w = -1) :
    LinearIndependent F ![u, w] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rw [Fin.sum_univ_two] at hg
  have h01 : (![u, w] 0 = u ∧ ![u, w] 1 = w) := ⟨rfl, rfl⟩
  fin_cases i
  · have hα := congrArg α hg
    rw [map_add, map_smul, map_smul, h01.1, h01.2, hau, haw, smul_eq_mul, smul_eq_mul,
      mul_one, mul_zero, add_zero, map_zero] at hα
    exact hα
  · have hβ := congrArg β hg
    rw [map_add, map_smul, map_smul, h01.1, h01.2, hbu, hbw, smul_eq_mul, smul_eq_mul,
      mul_zero, mul_neg, mul_one, zero_add, map_zero, neg_eq_zero] at hβ
    exact hβ

private theorem exists_darboux_of_bivector_aux :
    ∀ n : ℕ, ∀ ξ : ⋀[F]^2 V, bivectorRank ξ ≤ n →
      ∃ (r : ℕ) (v : Fin (2 * r) → V),
        LinearIndependent F v ∧
          Submodule.span F (Set.range v) = bivectorSupport ξ ∧
          ξ = ∑ i : Fin r,
            exteriorPower.ιMulti F 2 ![v ⟨2 * i.1, by omega⟩, v ⟨2 * i.1 + 1, by omega⟩] := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ξ hrank
    by_cases hξ : ξ = 0
    · subst hξ
      have hempty : IsEmpty (Fin (2 * 0)) := ⟨fun i ↦ Nat.not_lt_zero i.1 i.2⟩
      refine ⟨0, Fin.elim0, linearIndependent_empty_type, ?_, ?_⟩
      · simp [Set.range_eq_empty]
      · simp
    · have hcon : bivectorContract ξ ≠ 0 :=
        fun h0 ↦ hξ ((bivectorContract_eq_zero_iff ξ).mp h0)
      obtain ⟨β, hβne⟩ : ∃ β : Module.Dual F V, bivectorContract ξ β ≠ 0 := by
        by_contra h0; push Not at h0; exact hcon (LinearMap.ext h0)
      set u := bivectorContract ξ β
      obtain ⟨α, hαu⟩ := Module.Projective.exists_dual_eq_one F hβne
      set w := bivectorContract ξ α
      have hβu : β u = 0 := self_apply_bivectorContract ξ β
      have hαw : α w = 0 := self_apply_bivectorContract ξ α
      have hβw : β w = -1 := by
        rw [bivectorContract_skew, show bivectorContract ξ β = u from rfl, hαu]
      have huv : LinearIndependent F ![u, w] := linearIndependent_pair_of_dual hαu hαw hβu hβw
      let ξ' : ⋀[F]^2 V := ξ - exteriorPower.ιMulti F 2 ![u, w]
      have h01 : (![u, w] 0 = u ∧ ![u, w] 1 = w) := ⟨rfl, rfl⟩
      have hξ'_α : bivectorContract ξ' α = 0 := by
        dsimp [ξ']
        rw [bivectorContract_sub, LinearMap.sub_apply, bivectorContract_ιMulti,
          h01.1, h01.2, hαu, hαw, one_smul, zero_smul, sub_zero, sub_self]
      have hξ'_β : bivectorContract ξ' β = 0 := by
        dsimp [ξ']
        rw [bivectorContract_sub, LinearMap.sub_apply, bivectorContract_ιMulti,
          h01.1, h01.2, hβu, hβw, zero_smul, neg_smul, one_smul, zero_sub, neg_neg, sub_self]
      have hξ'_ann : ∀ x ∈ bivectorSupport ξ', α x = 0 ∧ β x = 0 := by
        rintro x ⟨γ, rfl⟩
        refine ⟨?_, ?_⟩
        · rw [bivectorContract_skew, hξ'_α, map_zero, neg_zero]
        · rw [bivectorContract_skew, hξ'_β, map_zero, neg_zero]
      have hdisj : Disjoint (Submodule.span F {u, w}) (bivectorSupport ξ') := by
        rw [Submodule.disjoint_def]
        intro x hx1 hx2
        have h1 : x ∈ Submodule.span F (Set.range ![u, w]) := by
          convert hx1 using 2; ext y; simp [or_comm]
        rw [Submodule.mem_span_range_iff_exists_fun] at h1
        obtain ⟨c, rfl⟩ := h1
        rw [Fin.sum_univ_two] at hx2 ⊢
        obtain ⟨hxα, hxβ⟩ := hξ'_ann _ hx2
        have hc0 : c 0 = 0 := by
          simpa [map_add, map_smul, hαu, hαw] using hxα
        have hc1 : c 1 = 0 := by
          simpa [map_add, map_smul, hβu, hβw] using hxβ
        simp [hc0, hc1]
      have huw_le : Submodule.span F {u, w} ≤ bivectorSupport ξ := by
        rw [Submodule.span_le]
        rintro x (rfl | rfl)
        · exact ⟨β, rfl⟩
        · exact ⟨α, rfl⟩
      have hsup_eq : bivectorSupport ξ = Submodule.span F {u, w} ⊔ bivectorSupport ξ' := by
        refine le_antisymm ?_ (sup_le huw_le ?_)
        · have hξ_eq : ξ = exteriorPower.ιMulti F 2 ![u, w] + ξ' := by simp [ξ']
          calc bivectorSupport ξ
              = bivectorSupport (exteriorPower.ιMulti F 2 ![u, w] + ξ') := by rw [← hξ_eq]
            _ ≤ bivectorSupport (exteriorPower.ιMulti F 2 ![u, w]) ⊔ bivectorSupport ξ' :=
                bivectorSupport_add_le _ _
            _ = Submodule.span F {u, w} ⊔ bivectorSupport ξ' := by
                rw [bivectorSupport_ιMulti_eq_of_linearIndependent huv]
        · calc bivectorSupport ξ'
              = bivectorSupport (ξ + -exteriorPower.ιMulti F 2 ![u, w]) := by
                dsimp [ξ']; rw [sub_eq_add_neg]
            _ ≤ bivectorSupport ξ ⊔ bivectorSupport (-exteriorPower.ιMulti F 2 ![u, w]) :=
                bivectorSupport_add_le _ _
            _ = bivectorSupport ξ := by
                rw [bivectorSupport_neg, bivectorSupport_ιMulti_eq_of_linearIndependent huv,
                  sup_eq_left.mpr huw_le]
      have hrank_eq : bivectorRank ξ = 2 + bivectorRank ξ' := by
        have hmod := Submodule.finrank_sup_add_finrank_inf_eq
          (Submodule.span F {u, w}) (bivectorSupport ξ')
        rw [hdisj.eq_bot, finrank_bot, add_zero, ← hsup_eq, ← bivectorRank_def,
          ← bivectorRank_def, ← bivectorSupport_ιMulti_eq_of_linearIndependent huv,
          ← bivectorRank_def, bivectorRank_ιMulti_of_linearIndependent huv] at hmod
        omega
      have hrank'_lt : bivectorRank ξ' < n := by omega
      obtain ⟨r', v', hv', hspan', hsum'⟩ := ih (bivectorRank ξ') hrank'_lt ξ' le_rfl
      have hrange_uw : Set.range ![u, w] = {u, w} := by ext x; simp [or_comm]
      refine ⟨r' + 1, Fin.append v' ![u, w], ?_, ?_, ?_⟩
      · rw [TauCeti.linearIndependent_fin_append]
        refine ⟨hv', huv, ?_⟩
        rw [hspan', hrange_uw]
        exact hdisj.symm
      · rw [Submodule.span_range_fin_append, hrange_uw, hspan', hsup_eq, sup_comm]
      · rw [Fin.sum_univ_castSucc]
        have hfront :
            (∑ i : Fin r', exteriorPower.ιMulti F 2
              ![Fin.append v' ![u, w] ⟨2 * i.castSucc.1, by omega⟩,
                Fin.append v' ![u, w] ⟨2 * i.castSucc.1 + 1, by omega⟩]) = ξ' := by
          rw [hsum']
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have h0 : Fin.append v' ![u, w] ⟨2 * i.castSucc.1, by omega⟩ =
              v' ⟨2 * i.1, by omega⟩ :=
            Fin.append_left v' ![u, w] (⟨2 * i.1, by omega⟩ : Fin (2 * r'))
          have h1 : Fin.append v' ![u, w] ⟨2 * i.castSucc.1 + 1, by omega⟩ =
              v' ⟨2 * i.1 + 1, by omega⟩ :=
            Fin.append_left v' ![u, w] (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * r'))
          rw [h0, h1]
        have hback :
            exteriorPower.ιMulti F 2
              ![Fin.append v' ![u, w] ⟨2 * (Fin.last r').1, by omega⟩,
                Fin.append v' ![u, w] ⟨2 * (Fin.last r').1 + 1, by omega⟩] =
              exteriorPower.ιMulti F 2 ![u, w] := by
          have h0 : Fin.append v' ![u, w] ⟨2 * (Fin.last r').1, by omega⟩ = u := by
            change Fin.append v' ![u, w] (Fin.natAdd (2 * r') 0) = u
            rw [Fin.append_right]; rfl
          have h1 : Fin.append v' ![u, w] ⟨2 * (Fin.last r').1 + 1, by omega⟩ = w := by
            change Fin.append v' ![u, w] (Fin.natAdd (2 * r') 1) = w
            rw [Fin.append_right]; rfl
          rw [h0, h1]
        rw [hfront, hback, sub_add_cancel]

/-- **Darboux symplectic normal form** (valid over any field, including characteristic $2$): every
bivector $\xi \in \bigwedge^2 V$ can be written as a sum of $r$ wedges of $2r$ linearly
independent vectors spanning `bivectorSupport ξ`. -/
theorem exists_darboux_of_bivector (ξ : ⋀[F]^2 V) :
    ∃ (r : ℕ) (v : Fin (2 * r) → V),
      LinearIndependent F v ∧
        Submodule.span F (Set.range v) = bivectorSupport ξ ∧
        ξ = ∑ i : Fin r,
          exteriorPower.ιMulti F 2 ![v ⟨2 * i.1, by omega⟩, v ⟨2 * i.1 + 1, by omega⟩] :=
  exists_darboux_of_bivector_aux (bivectorRank ξ) ξ le_rfl

/-- The rank of any alternating $2$-vector is even. -/
theorem even_bivectorRank (ξ : ⋀[F]^2 V) : Even (bivectorRank ξ) := by
  obtain ⟨r, v, hv, hspan, _⟩ := exists_darboux_of_bivector ξ
  refine ⟨r, ?_⟩
  rw [bivectorRank_def, ← hspan, finrank_span_eq_card hv, Fintype.card_fin]; ring

/-- Over a finite-dimensional space, a bivector has rank $2$ iff it is completely decomposable. -/
theorem bivectorRank_eq_two_iff_isDecomposable (ξ : ⋀[F]^2 V) :
    bivectorRank ξ = 2 ↔ IsDecomposable ξ := by
  refine ⟨fun hr ↦ ?_, fun hdec ↦ ?_⟩
  · obtain ⟨r, v, hv, hspan, hsum⟩ := exists_darboux_of_bivector ξ
    have hcard : 2 * r = 2 := by
      rw [bivectorRank_def, ← hspan, finrank_span_eq_card hv, Fintype.card_fin] at hr; exact hr
    obtain rfl : r = 1 := by omega
    rw [Fin.sum_univ_one] at hsum
    rw [hsum]
    refine isDecomposable_ιMulti_of_linearIndependent ?_
    convert hv.comp (fun j : Fin 2 ↦ ⟨j.1, by omega⟩) (fun _ _ h ↦ Fin.ext (Fin.mk.inj h))
    ext j; fin_cases j <;> rfl
  · obtain ⟨v, hv, rfl⟩ :=
      (isDecomposable_iff_exists_linearIndependent_of_one_le (by decide) ξ).mp hdec
    rw [bivectorRank_def, bivectorSupport_ιMulti_eq_span_range hv, finrank_span_eq_card hv,
      Fintype.card_fin]

/-- A bivector $\xi \in \bigwedge^2 V$ has rank $4$ if and only if $\xi = w_0 \wedge w_1 +
w_2 \wedge w_3$ for four linearly independent vectors $w_0, w_1, w_2, w_3 \in V$. -/
theorem bivectorRank_eq_four_iff (ξ : ⋀[F]^2 V) :
    bivectorRank ξ = 4 ↔
      ∃ v : Fin 4 → V, LinearIndependent F v ∧
        ξ = exteriorPower.ιMulti F 2 ![v 0, v 1] + exteriorPower.ιMulti F 2 ![v 2, v 3] := by
  refine ⟨fun hr ↦ ?_, ?_⟩
  · obtain ⟨r, v, hv, hspan, hsum⟩ := exists_darboux_of_bivector ξ
    have h2r : 2 * r = 4 := by
      rw [bivectorRank_def, ← hspan, finrank_span_eq_card hv, Fintype.card_fin] at hr; exact hr
    obtain rfl : r = 2 := by omega
    rw [Fin.sum_univ_two] at hsum
    exact ⟨v, hv, hsum⟩
  · rintro ⟨v, hv, rfl⟩
    have hsup_eq : bivectorSupport
        (exteriorPower.ιMulti F 2 ![v 0, v 1] + exteriorPower.ιMulti F 2 ![v 2, v 3]) =
        Submodule.span F (Set.range v) := by
      refine le_antisymm ?_ ?_
      · refine (bivectorSupport_add_le _ _).trans (sup_le ?_ ?_)
        · exact (bivectorSupport_ιMulti_le _ _).trans (Submodule.span_mono (by
            rintro x (rfl | rfl) <;> exact Set.mem_range_self _))
        · exact (bivectorSupport_ιMulti_le _ _).trans (Submodule.span_mono (by
            rintro x (rfl | rfl) <;> exact Set.mem_range_self _))
      · classical
        let S := Submodule.span F (Set.range v)
        let bS : Module.Basis (Fin 4) F S := Module.Basis.span hv
        obtain ⟨C, hC⟩ := Submodule.exists_isCompl S
        let proj : V →ₗ[F] S := LinearMap.linearProjOfIsCompl C S.subtype S.injective_subtype
          (by simpa [Submodule.range_subtype] using hC)
        let dualCoord : Fin 4 → Module.Dual F V := fun i ↦ (bS.coord i).comp proj
        have hpair : ∀ i j : Fin 4, dualCoord i (v j) = if i = j then 1 else 0 := fun i j ↦ by
          have hvj : v j = S.subtype ⟨v j, Submodule.subset_span (Set.mem_range_self j)⟩ := rfl
          dsimp [dualCoord]
          rw [hvj, LinearMap.linearProjOfIsCompl_apply_left]
          have hbj : (⟨v j, Submodule.subset_span (Set.mem_range_self j)⟩ : S) = bS j := by
            rw [Module.Basis.span_apply]
          rw [hbj, bS.coord_apply, bS.repr_self, Finsupp.single_apply]
          simp [eq_comm]
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        fin_cases j
        · refine ⟨-dualCoord 1, ?_⟩
          rw [bivectorContract_add, LinearMap.add_apply, bivectorContract_ιMulti,
            bivectorContract_ιMulti]
          simp [hpair]
        · refine ⟨dualCoord 0, ?_⟩
          rw [bivectorContract_add, LinearMap.add_apply, bivectorContract_ιMulti,
            bivectorContract_ιMulti]
          simp [hpair]
        · refine ⟨-dualCoord 3, ?_⟩
          rw [bivectorContract_add, LinearMap.add_apply, bivectorContract_ιMulti,
            bivectorContract_ιMulti]
          simp [hpair]
        · refine ⟨dualCoord 2, ?_⟩
          rw [bivectorContract_add, LinearMap.add_apply, bivectorContract_ιMulti,
            bivectorContract_ιMulti]
          simp [hpair]
    rw [bivectorRank_def, hsup_eq, finrank_span_eq_card hv, Fintype.card_fin]

/-- Adding a pure $2$-vector $u \wedge v$ to a completely decomposable $2$-vector $\eta$ yields a
bivector of rank at most $4$. -/
theorem bivectorRank_add_wedge_le_four {η : ⋀[F]^2 V} (hη : IsDecomposable η) (u v : V) :
    bivectorRank (η + exteriorPower.ιMulti F 2 ![u, v]) ≤ 4 := by
  have h1 : bivectorRank η = 2 := (bivectorRank_eq_two_iff_isDecomposable η).mpr hη
  have h2 : Module.finrank F (bivectorSupport (exteriorPower.ιMulti F 2 ![u, v])) ≤ 2 := by
    refine (Submodule.finrank_mono (bivectorSupport_ιMulti_le u v)).trans ?_
    have hsp : Submodule.span F ({u, v} : Set V) = Submodule.span F (Set.range ![u, v]) := by
      congr 1; ext x; simp; tauto
    rw [hsp, ← Fintype.range_linearCombination]
    exact (Fintype.linearCombination F ![u, v]).finrank_range_le.trans (by simp)
  have hsup : bivectorRank (η + exteriorPower.ιMulti F 2 ![u, v]) ≤
      Module.finrank F ↥(bivectorSupport η ⊔
        bivectorSupport (exteriorPower.ιMulti F 2 ![u, v])) :=
    Submodule.finrank_mono (bivectorSupport_add_le _ _)
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq
    (bivectorSupport η) (bivectorSupport (exteriorPower.ιMulti F 2 ![u, v]))
  rw [bivectorRank_def] at h1
  omega

/-- If $\xi = \eta + u \wedge v$ with $\eta \in \bigwedge^2 V$ completely decomposable,
$\xi \ne 0$, and $\xi$ is not completely decomposable, then `bivectorRank ξ = 4`. -/
theorem bivectorRank_eq_four_of_wedge_not_isDecomposable {η : ⋀[F]^2 V}
    (hη : IsDecomposable η) (u v : V)
    (hne : η + exteriorPower.ιMulti F 2 ![u, v] ≠ 0)
    (hnd : ¬ IsDecomposable (η + exteriorPower.ιMulti F 2 ![u, v])) :
    bivectorRank (η + exteriorPower.ιMulti F 2 ![u, v]) = 4 := by
  set ξ := η + exteriorPower.ιMulti F 2 ![u, v]
  obtain ⟨r, hr⟩ := even_bivectorRank ξ
  have hle : bivectorRank ξ ≤ 4 := bivectorRank_add_wedge_le_four hη u v
  have hne0 : bivectorRank ξ ≠ 0 := mt (bivectorRank_eq_zero_iff ξ).mp hne
  have hne2 : bivectorRank ξ ≠ 2 := mt (bivectorRank_eq_two_iff_isDecomposable ξ).mp hnd
  omega

end DarbouxAndRankFour

section RankFourCounting

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

private lemma qBinom_four_two_int (q : ℤ) :
    qBinom q 4 2 = (q ^ 2 + 1) * (q ^ 2 + q + 1) := by
  have h21 : qBinom q 2 1 = q + 1 := by
    rw [qBinom_one_right]; simp [Finset.sum_range_succ]; ring
  have h31 : qBinom q 3 1 = q ^ 2 + q + 1 := by
    rw [qBinom_one_right]; simp [Finset.sum_range_succ]; ring
  have h22 : qBinom q 2 2 = 1 := by rw [qBinom_self]
  have h32 : qBinom q 3 2 = q ^ 2 + q + 1 := by
    rw [qBinom_succ_succ, h22, h21]; ring
  rw [qBinom_succ_succ, h32, h31]; ring

private noncomputable def twoPlanePlucker {U : Type*} [AddCommGroup U] [Module F U]
    [FiniteDimensional F U] (L : {L : Submodule F U // Module.finrank F L = 2}) : ⋀[F]^2 U :=
  exteriorPower.ιMulti F 2
    (L.1.subtype ∘ Module.finBasisOfFinrankEq F L.1 L.2)

private lemma twoPlanePlucker_ne_zero {U : Type*} [AddCommGroup U] [Module F U]
    [FiniteDimensional F U] (L : {L : Submodule F U // Module.finrank F L = 2}) :
    twoPlanePlucker L ≠ 0 := by
  let bL := Module.finBasisOfFinrankEq F L.1 L.2
  rw [twoPlanePlucker, exteriorPower.ιMulti_ne_zero_iff]
  exact bL.linearIndependent.map' L.1.subtype L.1.ker_subtype

private lemma annihilatorSubspace_twoPlanePlucker {U : Type*} [AddCommGroup U] [Module F U]
    [FiniteDimensional F U] (L : {L : Submodule F U // Module.finrank F L = 2}) :
    annihilatorSubspace (twoPlanePlucker L) = L.1 := by
  let bL := Module.finBasisOfFinrankEq F L.1 L.2
  have hli := bL.linearIndependent.map' L.1.subtype L.1.ker_subtype
  rw [twoPlanePlucker, annihilatorSubspace_ιMulti hli, Set.range_comp, ← Submodule.map_span,
    bL.span_eq, Submodule.map_top, Submodule.range_subtype]

private lemma isDecomposable_twoPlanePlucker {U : Type*} [AddCommGroup U] [Module F U]
    [FiniteDimensional F U] (L : {L : Submodule F U // Module.finrank F L = 2}) :
    IsDecomposable (twoPlanePlucker L) := by
  let bL := Module.finBasisOfFinrankEq F L.1 L.2
  exact isDecomposable_ιMulti_of_linearIndependent
    (bL.linearIndependent.map' L.1.subtype L.1.ker_subtype)

/-- Over a finite field $\mathbb{F}_q$, the number of completely decomposable (equivalently,
rank-$2$) elements of $\bigwedge^2 V$ in an $n$-dimensional space $V$ is
$\binom{n}{2}_q (q - 1)$. -/
theorem card_bivectorRank_eq_two [Fintype F] {n : ℕ} (hdim : Module.finrank F V = n) :
    Nat.card {ξ : ⋀[F]^2 V // bivectorRank ξ = 2} =
      qBinom (Fintype.card F) n 2 * (Fintype.card F - 1) := by
  classical
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  have : Finite (⋀[F]^2 V) := Module.finite_of_finite F
  cases nonempty_fintype (⋀[F]^2 V)
  let φ : {L : Submodule F V // Module.finrank F L = 2} × Fˣ →
      {ξ : ⋀[F]^2 V // bivectorRank ξ = 2} :=
    fun ⟨L, c⟩ ↦ ⟨(c : F) • twoPlanePlucker L, by
      rw [bivectorRank_smul_of_ne_zero c.ne_zero, bivectorRank_eq_two_iff_isDecomposable]
      exact isDecomposable_twoPlanePlucker L⟩
  have hbij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨L₁, c₁⟩ ⟨L₂, c₂⟩ h
      have heq : (c₁ : F) • twoPlanePlucker L₁ = (c₂ : F) • twoPlanePlucker L₂ :=
        congrArg Subtype.val h
      have hL : L₁ = L₂ := by
        have hann := congrArg annihilatorSubspace heq
        rw [annihilatorSubspace_smul_of_ne_zero c₁.ne_zero,
          annihilatorSubspace_smul_of_ne_zero c₂.ne_zero,
          annihilatorSubspace_twoPlanePlucker, annihilatorSubspace_twoPlanePlucker] at hann
        exact Subtype.ext hann
      subst hL
      have hc : c₁ = c₂ := Units.ext (smul_left_injective F (twoPlanePlucker_ne_zero L₁) heq)
      simp [hc]
    · rintro ⟨ξ, hξ⟩
      have hdec := (bivectorRank_eq_two_iff_isDecomposable ξ).mp hξ
      let L : {L : Submodule F V // Module.finrank F L = 2} :=
        ⟨annihilatorSubspace ξ, hdec.finrank_annihilatorSubspace⟩
      let bL := Module.finBasisOfFinrankEq F L.1 L.2
      obtain ⟨c, hc0, hc⟩ := exists_smul_ιMulti_of_basis_annihilatorSubspace
        hdec.ne_zero hdec.finrank_annihilatorSubspace bL
      refine ⟨⟨L, Units.mk0 c hc0⟩, Subtype.ext ?_⟩
      change c • twoPlanePlucker L = ξ
      exact hc
  rw [Nat.card_eq_fintype_card, ← Fintype.card_of_bijective hbij, Fintype.card_prod,
    Fintype.card_units, ← Nat.card_eq_fintype_card, Submodule.natCard_finrank_eq 2,
    Nat.card_eq_fintype_card, hdim]

private lemma card_bivectorRank_eq_four_of_finrank_eq_four [Fintype F]
    {U : Type*} [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    (hdim : Module.finrank F U = 4) :
    Nat.card {ξ : ⋀[F]^2 U // bivectorRank ξ = 4} =
      Fintype.card F ^ 2 * (Fintype.card F - 1) * (Fintype.card F ^ 3 - 1) := by
  classical
  have : Finite U := Module.finite_of_finite F
  cases nonempty_fintype U
  have : Finite (⋀[F]^2 U) := Module.finite_of_finite F
  cases nonempty_fintype (⋀[F]^2 U)
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hpart : (Finset.univ : Finset (⋀[F]^2 U)) =
      Finset.univ.filter (fun ξ ↦ bivectorRank ξ = 0) ∪
        (Finset.univ.filter (fun ξ ↦ bivectorRank ξ = 2) ∪
         Finset.univ.filter (fun ξ ↦ bivectorRank ξ = 4)) := by
    ext ξ
    refine ⟨fun _ ↦ ?_, fun _ ↦ Finset.mem_univ _⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨r, hr⟩ := even_bivectorRank ξ
    have hle : bivectorRank ξ ≤ 4 := hdim ▸ Submodule.finrank_le (bivectorSupport ξ)
    rw [hr] at hle ⊢; omega
  have hd1 : Disjoint (Finset.univ.filter (fun ξ : ⋀[F]^2 U ↦ bivectorRank ξ = 0))
      (Finset.univ.filter (fun ξ ↦ bivectorRank ξ = 2) ∪
       Finset.univ.filter (fun ξ ↦ bivectorRank ξ = 4)) := by
    refine Finset.disjoint_left.mpr fun ξ h0 h24 ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and] at h0 h24; omega
  have hd2 : Disjoint (Finset.univ.filter (fun ξ : ⋀[F]^2 U ↦ bivectorRank ξ = 2))
      (Finset.univ.filter (fun ξ ↦ bivectorRank ξ = 4)) := by
    refine Finset.disjoint_left.mpr fun ξ h2 h4 ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h2 h4; omega
  have hcard_univ : (Finset.univ : Finset (⋀[F]^2 U)).card = q ^ 6 := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F),
      Nat.card_eq_fintype_card, exteriorPower.finrank_eq, hdim]
    rfl
  have hcard0 : (Finset.univ.filter (fun ξ : ⋀[F]^2 U ↦ bivectorRank ξ = 0)).card = 1 := by
    have heq : Finset.univ.filter (fun ξ : ⋀[F]^2 U ↦ bivectorRank ξ = 0) = {0} := by
      ext ξ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact bivectorRank_eq_zero_iff ξ
    rw [heq, Finset.card_singleton]
  have hcard2 : (Finset.univ.filter (fun ξ : ⋀[F]^2 U ↦ bivectorRank ξ = 2)).card =
      qBinom q 4 2 * (q - 1) := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
    exact card_bivectorRank_eq_two hdim
  have hsum := congrArg Finset.card hpart
  rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2,
    hcard_univ, hcard0, hcard2] at hsum
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  set c4 := (Finset.univ.filter (fun ξ : ⋀[F]^2 U ↦ bivectorRank ξ = 4)).card
  have hint : (c4 : ℤ) = (q : ℤ) ^ 2 * ((q : ℤ) - 1) * ((q : ℤ) ^ 3 - 1) := by
    have hsumZ : (q : ℤ) ^ 6 = 1 + ((qBinom q 4 2 : ℤ) * ((q : ℤ) - 1) + c4) := by
      have hsub1 : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := Nat.cast_sub (by omega)
      zify at hsum; rw [hsub1] at hsum; exact hsum
    have hcast : (qBinom q 4 2 : ℤ) = qBinom (q : ℤ) 4 2 := by
      simp
    rw [hcast, qBinom_four_two_int] at hsumZ
    linarith [show (q : ℤ) ^ 6 - 1 - ((q : ℤ) ^ 2 + 1) * ((q : ℤ) ^ 2 + (q : ℤ) + 1) * ((q : ℤ) - 1)
      = (q : ℤ) ^ 2 * ((q : ℤ) - 1) * ((q : ℤ) ^ 3 - 1) by ring]
  have h1 : 1 ≤ q ^ 3 := Nat.one_le_pow 3 q (by omega)
  have h2 : ((q ^ 2 * (q - 1) * (q ^ 3 - 1) : ℕ) : ℤ) =
      (q : ℤ) ^ 2 * ((q : ℤ) - 1) * ((q : ℤ) ^ 3 - 1) := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_sub h1]; rfl
  exact Int.ofNat.inj (hint.trans h2.symm)

/-- **Rank-4 bivector count** $N(n, 4)$: over a finite field $\mathbb{F}_q$ and an
$n$-dimensional vector space $V$, the number of alternating $2$-vectors of rank $4$ is
$\binom{n}{4}_q q^2 (q - 1)(q^3 - 1)$. -/
theorem card_bivectorRank_eq_four [Fintype F] {n : ℕ} (hdim : Module.finrank F V = n) :
    Nat.card {ξ : ⋀[F]^2 V // bivectorRank ξ = 4} =
      qBinom (Fintype.card F) n 4 * Fintype.card F ^ 2 *
        (Fintype.card F - 1) * (Fintype.card F ^ 3 - 1) := by
  classical
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  have : Finite (⋀[F]^2 V) := Module.finite_of_finite F
  cases nonempty_fintype (⋀[F]^2 V)
  cases nonempty_fintype {U : Submodule F V // Module.finrank F U = 4}
  let instFiber : ∀ U : {U : Submodule F V // Module.finrank F U = 4},
      Fintype {ξ : ⋀[F]^2 U // bivectorRank ξ = 4} := fun U ↦
    have : Finite U.1 := Module.finite_of_finite F
    have : Finite (⋀[F]^2 U.1) := Module.finite_of_finite F
    Fintype.ofFinite _
  let Ψ : (Σ U : {U : Submodule F V // Module.finrank F U = 4},
      {ξ : ⋀[F]^2 U // bivectorRank ξ = 4}) →
      {ξ : ⋀[F]^2 V // bivectorRank ξ = 4} :=
    fun ⟨U, ξ⟩ ↦ ⟨exteriorPower.map 2 U.1.subtype ξ.1, by
      rw [bivectorRank_map_subtype]; exact ξ.2⟩
  have hΨ_bij : Function.Bijective Ψ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨U₁, ξ₁⟩ ⟨U₂, ξ₂⟩ h
      have heq : exteriorPower.map 2 U₁.1.subtype ξ₁.1 =
          exteriorPower.map 2 U₂.1.subtype ξ₂.1 := congrArg Subtype.val h
      have hU : U₁ = U₂ := by
        have hsup := congrArg bivectorSupport heq
        rw [bivectorSupport_map_subtype, bivectorSupport_map_subtype] at hsup
        have htop₁ : bivectorSupport ξ₁.1 = ⊤ :=
          Submodule.eq_top_of_finrank_eq (by rw [← bivectorRank_def, ξ₁.2, U₁.2])
        have htop₂ : bivectorSupport ξ₂.1 = ⊤ :=
          Submodule.eq_top_of_finrank_eq (by rw [← bivectorRank_def, ξ₂.2, U₂.2])
        rw [htop₁, htop₂, Submodule.map_top, Submodule.map_top,
          Submodule.range_subtype, Submodule.range_subtype] at hsup
        exact Subtype.ext hsup
      subst hU
      have hinj := exteriorPower.map_injective_field (K := F) (n := 2) U₁.1.injective_subtype
      exact congrArg (Sigma.mk U₁) (Subtype.ext (hinj heq))
    · rintro ⟨ξ, hξ⟩
      let U : {U : Submodule F V // Module.finrank F U = 4} := ⟨bivectorSupport ξ, hξ⟩
      obtain ⟨ξU, hξU⟩ :=
        exists_map_subtype_of_bivectorSupport_le (le_rfl : bivectorSupport ξ ≤ U.1)
      refine ⟨⟨U, ⟨ξU, ?_⟩⟩, Subtype.ext hξU⟩
      rw [← bivectorRank_map_subtype U.1 ξU, hξU, hξ]
  let instBase : Fintype {U : Submodule F V // Module.finrank F U = 4} := inferInstance
  rw [Nat.card_eq_fintype_card,
    ← @Fintype.card_of_bijective _ _ (@Sigma.instFintype _ _ instFiber instBase) _ Ψ hΨ_bij,
    @Fintype.card_sigma _ _ instBase instFiber]
  have hfiber : ∀ U : {U : Submodule F V // Module.finrank F U = 4},
      @Fintype.card {ξ : ⋀[F]^2 U // bivectorRank ξ = 4} (instFiber U) =
        Fintype.card F ^ 2 * (Fintype.card F - 1) * (Fintype.card F ^ 3 - 1) :=
    fun U ↦ by
      rw [← Nat.card_eq_fintype_card]; exact card_bivectorRank_eq_four_of_finrank_eq_four U.2
  simp_rw [hfiber, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    Submodule.natCard_finrank_eq 4, Nat.card_eq_fintype_card, hdim, smul_eq_mul, mul_assoc]

end RankFourCounting

end Papers.arxiv_2609_04916
