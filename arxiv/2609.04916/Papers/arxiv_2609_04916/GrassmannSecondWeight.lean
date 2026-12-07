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

public import Papers.arxiv_2609_04916.GrassmannSecondMinConverse
public import Papers.arxiv_2609_04916.GrassmannSecondMinWedge

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Projection
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.LinearIndependent.Fin

/-!
# Classification and Enumeration of Second-Minimum Weight Grassmann Codewords

This module combines the Section 4 results of Muskan Khaneja and Prasant Singh, *Minimum Schubert
Codewords and Second-Minimum Grassmann Codewords* (`arXiv:2609.04916v2`), under standard Lean
axioms:

1. **Datta–Dutta weight gap**: `no_grassmannCode_weight_between_min_and_second_min` establishes
   unconditionally that for $2 \le \ell$ and $\ell + 2 \le m$, every nonzero codeword of
   $C(\ell, m)$ has weight $q^{\ell(m-\ell)}$ or at least $q^{\ell(m-\ell) - 2}(q^2 + 1)$.
2. **Complete classification of second-minimum weight codewords**
   (`hammingNorm_grassmannEval_eq_second_min_iff`, `second_minimum_weight_grassmannCode_iff`):
   for $2 \le \ell$ and $\ell + 2 \le m$, a codeword $c_f \in C(\ell, m)$ has second-minimum
   weight $q^{\ell(m-\ell) - 2}(q^2 + 1)$ if and only if
   $f = v_1 \wedge \dots \wedge v_{m-\ell-2} \wedge \xi$ for linearly independent
   $v_1, \dots, v_{m-\ell-2} \in V$ and a bivector $\xi \in \bigwedge^2 V$ of rank $4$ with
   $\mathrm{span}(v_1, \dots, v_{m-\ell-2}) \cap S(\xi) = \{0\}$ (repairing the missing
   transversality hypothesis in Theorem `2b` and the Abstract/Introduction).
3. **Enumeration of second-minimum weight codewords (Theorem 4.4)**:
   `card_second_minimum_weight_grassmannCode` proves
   $A_{q^{\ell(m-\ell)-2}(q^2+1)} = \binom{m}{\ell+2}_q \binom{\ell+2}{4}_q q^2(q-1)(q^3-1)$.

## Main declarations

- `Papers.arxiv_2609_04916.no_grassmannCode_weight_between_min_and_second_min`
- `Papers.arxiv_2609_04916.exists_grassmannCode_second_minimum_weight`
- `Papers.arxiv_2609_04916.hammingNorm_grassmannEval_eq_second_min_iff`
- `Papers.arxiv_2609_04916.second_minimum_weight_grassmannCode_iff`
- `Papers.arxiv_2609_04916.card_second_minimum_weight_grassmannCode`

## Source correspondence

- Abstract & Section 1 (`main.tex`, lines 57–60, 90–96).
- Section 4 (`main.tex`, lines 518–735): Theorems `2a`, `2b`,
  and Theorem 4.4.

## Formalization Notes

- Abstract (line 58), Introduction (lines 90–96), and Theorem 4.3 (`2b`, lines 649–658) omit the
  transversality hypothesis $\mathrm{span}(v_1, \dots, v_{m-\ell-2}) \cap S(\xi) = \{0\}$; see
  `Papers.arxiv_2609_04916.counterexample_theorem43_unguarded_decomposable` and
  `Papers.arxiv_2609_04916.counterexample_theorem43_unguarded_zero`.
-/

public section

namespace Papers.arxiv_2609_04916

open scoped BigOperators Papers.arxiv_2609_04916

section Classification

universe u v

/-- **Datta–Dutta weight gap (unconditional)**: for $2 \le \ell$ and $\ell + 2 \le m$, every
nonzero codeword $c \in C(\ell, m)$ has either minimum weight $q^{\ell(m-\ell)}$ or weight at
least $q^{\ell(m-\ell) - 2}(q^2 + 1)$. -/
theorem no_grassmannCode_weight_between_min_and_second_min
    {F : Type u} {V : Type v} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {ℓ m : ℕ} (hℓ : 2 ≤ ℓ) (hm : ℓ + 2 ≤ m) (b : Module.Basis (Fin m) F V)
    {c : Grassmannian F ℓ V → F} (hc : c ∈ grassmannCode b (by omega : ℓ ≤ m)) (hc0 : c ≠ 0) :
    hammingNorm c = Fintype.card F ^ (ℓ * (m - ℓ)) ∨
      Fintype.card F ^ (ℓ * (m - ℓ) - 2) * (Fintype.card F ^ 2 + 1) ≤ hammingNorm c := by
  rw [grassmannCode_def] at hc
  obtain ⟨f, rfl⟩ := LinearMap.mem_range.mp hc
  have hf : f ≠ 0 := fun h0 ↦ hc0 (by simp [h0])
  exact no_grassmannEval_weight_between_min_and_second_min hℓ hm b hf

/-- **Joint non-vacuity / existence of second-minimum codewords**: for every finite field
$\mathbb{F}_q$ and $2 \le \ell \le m - 2$, the Grassmann code $C(\ell, m)$ contains a codeword of
weight $q^{\ell(m-\ell) - 2}(q^2 + 1)$. -/
theorem exists_grassmannCode_second_minimum_weight
    {F : Type u} {V : Type v} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {ℓ m : ℕ} (hℓ : 2 ≤ ℓ) (hm : ℓ + 2 ≤ m) (b : Module.Basis (Fin m) F V) :
    ∃ c ∈ grassmannCode b (by omega : ℓ ≤ m),
      hammingNorm c = Fintype.card F ^ (ℓ * (m - ℓ) - 2) * (Fintype.card F ^ 2 + 1) := by
  let k := m - ℓ - 2
  let v : Fin k → V := fun i ↦ b ⟨i.1, by omega⟩
  let w : Fin 4 → V := fun j ↦ b ⟨k + j.1, by omega⟩
  have hv : LinearIndependent F v :=
    b.linearIndependent.comp _ (fun _ _ h ↦ Fin.ext (Fin.mk.inj h))
  have hw : LinearIndependent F w :=
    b.linearIndependent.comp (fun j : Fin 4 ↦ (⟨k + j.1, by omega⟩ : Fin m))
      (fun _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega))
  let ξ : ⋀[F]^2 V :=
    exteriorPower.ιMulti F 2 ![w 0, w 1] + exteriorPower.ιMulti F 2 ![w 2, w 3]
  have hξ : bivectorRank ξ = 4 := (bivectorRank_eq_four_iff ξ).mpr ⟨w, hw, rfl⟩
  have hdisj : Disjoint (Submodule.span F (Set.range v)) (bivectorSupport ξ) := by
    have hsupp_le : bivectorSupport ξ ≤ Submodule.span F (Set.range w) := by
      refine (bivectorSupport_add_le _ _).trans (sup_le ?_ ?_)
      · exact (bivectorSupport_ιMulti_le _ _).trans (Submodule.span_mono (by
          rintro x (rfl | rfl) <;> exact Set.mem_range_self _))
      · exact (bivectorSupport_ιMulti_le _ _).trans (Submodule.span_mono (by
          rintro x (rfl | rfl) <;> exact Set.mem_range_self _))
    have hli_app : LinearIndependent F (Fin.append v w) := by
      let idx : Fin (k + 4) → Fin m := fun i ↦ ⟨i.1, by omega⟩
      have hidx_inj : Function.Injective idx := fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
      have hcomp : Fin.append v w = b ∘ idx := by
        ext i; induction i using Fin.addCases with
        | left j => simp [v, idx]
        | right j => simp [w, idx]
      rw [hcomp]
      exact b.linearIndependent.comp idx hidx_inj
    exact ((TauCeti.linearIndependent_fin_append.mp hli_app).2.2).mono_right hsupp_le
  let f : ⋀[F]^(m - ℓ) V :=
    LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) (by omega : k + 2 = m - ℓ))
      (exteriorPower.wedge F V k 2 (exteriorPower.ιMulti F k v) ξ)
  refine ⟨grassmannEval b (by omega : ℓ ≤ m) f,
    by rw [grassmannCode_def]; exact LinearMap.mem_range_self _ _, ?_⟩
  exact hammingNorm_wedge_bivectorRank_four hℓ hm b hv hξ hdisj

/-- **Classification of second-minimum weight Grassmann codewords (evaluation form, repaired
Theorem `2a` + `2b`)**: for $2 \le \ell$ and $\ell + 2 \le m$, `grassmannEval b _ f` has
second-minimum weight $q^{\ell(m-\ell) - 2}(q^2 + 1)$ if and only if
$f = v_1 \wedge \dots \wedge v_{m-\ell-2} \wedge \xi$ for linearly independent
$v_1, \dots, v_{m-\ell-2} \in V$ and a rank-$4$ bivector $\xi \in \bigwedge^2 V$ whose support is
disjoint from $\mathrm{span}(v_1, \dots, v_{m-\ell-2})$. -/
theorem hammingNorm_grassmannEval_eq_second_min_iff
    {F : Type u} {V : Type v} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {ℓ m : ℕ} (hℓ : 2 ≤ ℓ) (hm : ℓ + 2 ≤ m)
    (b : Module.Basis (Fin m) F V) (f : ⋀[F]^(m - ℓ) V) :
    hammingNorm (grassmannEval b (by omega : ℓ ≤ m) f) =
        Fintype.card F ^ (ℓ * (m - ℓ) - 2) * (Fintype.card F ^ 2 + 1) ↔
      ∃ (v : Fin (m - ℓ - 2) → V) (ξ : ⋀[F]^2 V),
        LinearIndependent F v ∧ bivectorRank ξ = 4 ∧
          Disjoint (Submodule.span F (Set.range v)) (bivectorSupport ξ) ∧
          f = LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) (by omega : m - ℓ - 2 + 2 = m - ℓ))
            (exteriorPower.wedge F V (m - ℓ - 2) 2 (exteriorPower.ιMulti F (m - ℓ - 2) v) ξ) :=
  ⟨exists_wedge_bivectorRank_four_of_second_min hℓ hm b, by
    rintro ⟨v, ξ, hv, hξ, hdisj, rfl⟩
    exact hammingNorm_wedge_bivectorRank_four hℓ hm b hv hξ hdisj⟩

/-- **Classification of second-minimum weight Grassmann codewords (codeword membership form)**:
for $2 \le \ell$ and $\ell + 2 \le m$, a codeword $c \in C(\ell, m)$ has weight
$q^{\ell(m-\ell) - 2}(q^2 + 1)$ if and only if $c = c_f$ for
$f = v_1 \wedge \dots \wedge v_{m-\ell-2} \wedge \xi$ with $v_1, \dots, v_{m-\ell-2} \in V$
linearly independent, $\mathrm{rank}(\xi) = 4$, and
$\mathrm{span}(v_1, \dots, v_{m-\ell-2}) \cap S(\xi) = \{0\}$. -/
theorem second_minimum_weight_grassmannCode_iff
    {F : Type u} {V : Type v} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {ℓ m : ℕ} (hℓ : 2 ≤ ℓ) (hm : ℓ + 2 ≤ m) (b : Module.Basis (Fin m) F V)
    {c : Grassmannian F ℓ V → F} (hc : c ∈ grassmannCode b (by omega : ℓ ≤ m)) :
    hammingNorm c = Fintype.card F ^ (ℓ * (m - ℓ) - 2) * (Fintype.card F ^ 2 + 1) ↔
      ∃ (v : Fin (m - ℓ - 2) → V) (ξ : ⋀[F]^2 V),
        LinearIndependent F v ∧ bivectorRank ξ = 4 ∧
          Disjoint (Submodule.span F (Set.range v)) (bivectorSupport ξ) ∧
          c = grassmannEval b (by omega : ℓ ≤ m)
            (LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) (by omega : m - ℓ - 2 + 2 = m - ℓ))
              (exteriorPower.wedge F V (m - ℓ - 2) 2
                (exteriorPower.ιMulti F (m - ℓ - 2) v) ξ)) := by
  rw [grassmannCode_def] at hc
  obtain ⟨f, rfl⟩ := LinearMap.mem_range.mp hc
  rw [hammingNorm_grassmannEval_eq_second_min_iff hℓ hm b f]
  constructor
  · rintro ⟨v, ξ, hv, hξ, hdisj, rfl⟩
    exact ⟨v, ξ, hv, hξ, hdisj, rfl⟩
  · rintro ⟨v, ξ, hv, hξ, hdisj, heq⟩
    exact ⟨v, ξ, hv, hξ, hdisj, grassmannEval_injective b (by omega : ℓ ≤ m) heq⟩

end Classification

section Enumeration

universe u v

private lemma coe_linearEquiv_ofEq_exteriorPower {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] {k₁ k₂ : ℕ} (hk : k₁ = k₂) (w : ⋀[F]^k₁ V) :
    ((LinearEquiv.ofEq (⋀[F]^k₁ V) (⋀[F]^k₂ V) (congrArg (⋀[F]^· V) hk) w : ⋀[F]^k₂ V) :
      ExteriorAlgebra F V) = (w : ExteriorAlgebra F V) := by
  subst hk; rfl

private lemma annihilatorSubspace_wedge_bivectorRank_four_eq_span
    {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {k : ℕ} {v : Fin k → V} (hv : LinearIndependent F v) {ξ : ⋀[F]^2 V}
    (hξ : bivectorRank ξ = 4)
    (hdisj : Disjoint (Submodule.span F (Set.range v)) (bivectorSupport ξ))
    {f : ⋀[F]^(k + 2) V}
    (hf : f = exteriorPower.wedge F V k 2 (exteriorPower.ιMulti F k v) ξ) :
    annihilatorSubspace f = Submodule.span F (Set.range v) := by
  obtain ⟨r, u, hu, hspan_u, hsum⟩ := exists_darboux_of_bivector ξ
  have h2r : 2 * r = 4 := by
    rw [bivectorRank_def, ← hspan_u, finrank_span_eq_card hu, Fintype.card_fin] at hξ; exact hξ
  obtain rfl : r = 2 := by omega
  let w : Fin (k + 4) → V := Fin.append v u
  have hw : LinearIndependent F w :=
    TauCeti.linearIndependent_fin_append.mpr ⟨hv, hu, by rwa [hspan_u]⟩
  have hhead : (fun i : Fin k ↦ w ⟨i.1, by omega⟩) = v := by ext i; exact Fin.append_left v u i
  have hw0 : w ⟨k, by omega⟩ = u 0 := Fin.append_right v u (0 : Fin 4)
  have hw1 : w ⟨k + 1, by omega⟩ = u 1 := Fin.append_right v u (1 : Fin 4)
  have hw2 : w ⟨k + 2, by omega⟩ = u 2 := Fin.append_right v u (2 : Fin 4)
  have hw3 : w ⟨k + 3, by omega⟩ = u 3 := Fin.append_right v u (3 : Fin 4)
  have hf' : f = exteriorPower.wedge F V k 2
      (exteriorPower.ιMulti F k (fun i : Fin k ↦ w ⟨i.1, by omega⟩))
      (exteriorPower.ιMulti F 2 ![w ⟨k, by omega⟩, w ⟨k + 1, by omega⟩] +
        exteriorPower.ιMulti F 2 ![w ⟨k + 2, by omega⟩, w ⟨k + 3, by omega⟩]) := by
    rw [hf, hhead, hw0, hw1, hw2, hw3, hsum, Fin.sum_univ_two]; rfl
  rw [annihilatorSubspace_wedge_bivectorRank_four hw hf', hhead]

private lemma wedge_ιMulti_map_subtype_injective
    {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V]
    {k r : ℕ} {U C : Submodule F V} (hUC : IsCompl U C)
    (bU : Module.Basis (Fin k) F U) (bC : Module.Basis (Fin r) F C) :
    Function.Injective (fun ξC : ⋀[F]^2 C ↦
      exteriorPower.wedge F V k 2
        (exteriorPower.ιMulti F k (U.subtype ∘ bU)) (exteriorPower.map 2 C.subtype ξC)) := by
  let L : ⋀[F]^2 C →ₗ[F] ⋀[F]^(k + 2) V :=
    (exteriorPower.wedge F V k 2 (exteriorPower.ιMulti F k (U.subtype ∘ bU))).comp
      (exteriorPower.map 2 C.subtype)
  change Function.Injective L
  rw [injective_iff_map_eq_zero]
  intro ξ hξ0
  let e : Module.Basis (Fin (k + r)) F V :=
    ((bU.prod bC).map (Submodule.prodEquivOfIsCompl U C hUC)).reindex finSumFinEquiv
  have he_left : ∀ i : Fin k, e (Fin.castAdd r i) = U.subtype (bU i) := fun i ↦ by
    have hinv : finSumFinEquiv.symm (Fin.castAdd r i) = Sum.inl i :=
      finSumFinEquiv.symm_apply_eq.mpr rfl
    simp only [e, Module.Basis.reindex_apply, Module.Basis.map_apply, hinv,
      Module.Basis.prod_apply, Sum.elim_inl, Function.comp_apply, Submodule.prodEquivOfIsCompl]
    exact add_zero _
  have he_right : ∀ j : Fin r, e (Fin.natAdd k j) = C.subtype (bC j) := fun j ↦ by
    have hinv : finSumFinEquiv.symm (Fin.natAdd k j) = Sum.inr j :=
      finSumFinEquiv.symm_apply_eq.mpr rfl
    simp only [e, Module.Basis.reindex_apply, Module.Basis.map_apply, hinv,
      Module.Basis.prod_apply, Sum.elim_inr, Function.comp_apply, Submodule.prodEquivOfIsCompl]
    exact zero_add _
  let headFin : Finset (Fin (k + r)) := Finset.univ.image (Fin.castAdd r)
  let emb : Set.powersetCard (Fin r) 2 → Set.powersetCard (Fin (k + r)) (k + 2) := fun s ↦
    ⟨headFin ∪ s.val.image (Fin.natAdd k), Set.powersetCard.mem_iff.mpr (by
      have hdisj : Disjoint headFin (s.val.image (Fin.natAdd k)) := by
        rw [Finset.disjoint_left]
        rintro x hx1 hx2
        rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
        rcases Finset.mem_image.mp hx2 with ⟨b, _, h⟩
        have hval := congrArg Fin.val h
        simp at hval
        omega
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (Fin.castAdd_injective k r), Finset.card_univ,
        Fintype.card_fin, Finset.card_image_of_injective _ (Fin.natAdd_injective r k),
        Set.powersetCard.mem_iff.mp s.2])⟩
  have hemb_inj : Function.Injective emb := fun s₁ s₂ h ↦ by
    apply Subtype.ext
    have hval := congrArg Subtype.val h
    ext j
    have hj_mem : Fin.natAdd k j ∈ (emb s₁).val ↔ Fin.natAdd k j ∈ (emb s₂).val := by rw [hval]
    have hnot_head : Fin.natAdd k j ∉ headFin := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨a, _, ha⟩
      have hval' := congrArg Fin.val ha
      simp at hval'
      omega
    simp only [emb, Finset.mem_union, hnot_head, false_or, Finset.mem_image] at hj_mem
    constructor
    · intro hj1
      obtain ⟨j', hj', heqj⟩ := hj_mem.mp ⟨j, hj1, rfl⟩
      rwa [← (Fin.natAdd_injective r k heqj)]
    · intro hj2
      obtain ⟨j', hj', heqj⟩ := hj_mem.mpr ⟨j, hj2, rfl⟩
      rw [Fin.natAdd_injective r k heqj] at hj'
      exact hj'
  have himage : ∀ s : Set.powersetCard (Fin r) 2,
      L (bC.exteriorPower 2 s) = e.exteriorPower (k + 2) (emb s) := fun s ↦ by
    dsimp only [L, LinearMap.comp_apply]
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti,
      exteriorPower.wedge_ιMulti, exteriorPower.basis_apply, exteriorPower.ιMulti_family]
    let σ := Set.powersetCard.ofFinEmbEquiv.symm s
    let gFun : Fin (k + 2) → Fin (k + r) := Fin.append (Fin.castAdd r) (Fin.natAdd k ∘ σ)
    have hg_strict : StrictMono gFun := by
      intro a b hab
      induction a using Fin.addCases with
      | left a' =>
        induction b using Fin.addCases with
        | left b' =>
          have hlt : a' < b' := hab
          dsimp only [gFun]; rw [Fin.append_left, Fin.append_left]
          exact Fin.mk_lt_mk.mpr hlt
        | right b' =>
          dsimp only [gFun]; rw [Fin.append_left, Fin.append_right]
          exact Fin.mk_lt_mk.mpr (by have := a'.2; simp; omega)
      | right a' =>
        induction b using Fin.addCases with
        | left b' =>
          exfalso
          have hval : (Fin.natAdd k a').1 < (Fin.castAdd 2 b').1 := hab
          have := b'.2; simp at hval; omega
        | right b' =>
          have hlt : (Fin.natAdd k a').1 < (Fin.natAdd k b').1 := hab
          have hlt' : a' < b' := Fin.mk_lt_mk.mpr (by simp at hlt; omega)
          dsimp only [gFun]; rw [Fin.append_right, Fin.append_right]
          exact Fin.mk_lt_mk.mpr (Nat.add_lt_add_left (σ.strictMono hlt') k)
    let gEmb : Fin (k + 2) ↪o Fin (k + r) := ⟨⟨gFun, hg_strict.injective⟩, hg_strict.le_iff_le⟩
    have hrange : Set.range gEmb = ((emb s).val : Set (Fin (k + r))) := by
      ext x
      simp only [Set.mem_range, emb, headFin, Finset.coe_union, Finset.coe_image, Finset.coe_univ,
        Set.image_univ, Set.mem_union, Set.mem_image, SetLike.mem_coe]
      constructor
      · rintro ⟨i, rfl⟩
        induction i using Fin.addCases with
        | left a =>
          exact Or.inl ⟨a, by simp [gEmb, gFun]⟩
        | right b =>
          refine Or.inr ⟨σ b, ?_, by simp [gEmb, gFun]⟩
          exact (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s (σ b)).mp ⟨b, rfl⟩
      · rintro (⟨a, rfl⟩ | ⟨j, hj, rfl⟩)
        · exact ⟨Fin.castAdd 2 a, by simp [gEmb, gFun]⟩
        · obtain ⟨b, hb⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s j).mpr hj
          exact ⟨Fin.natAdd k b, by simp [gEmb, gFun, hb, σ]⟩
    have hord : Set.powersetCard.ofFinEmbEquiv.symm (emb s) = gEmb := by
      refine OrderEmbedding.eq_of_range_eq ?_
      rw [hrange]; ext x
      exact Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem (emb s) x
    rw [hord]
    congr 1; ext i
    induction i using Fin.addCases with
    | left a => simp [gEmb, gFun, he_left]
    | right b => simp [gEmb, gFun, he_right, σ]
  have hsum_zero : ∑ s : Set.powersetCard (Fin r) 2,
      (bC.exteriorPower 2).repr ξ s • e.exteriorPower (k + 2) (emb s) = 0 := by
    calc ∑ s : Set.powersetCard (Fin r) 2,
          (bC.exteriorPower 2).repr ξ s • e.exteriorPower (k + 2) (emb s)
        = ∑ s : Set.powersetCard (Fin r) 2,
            (bC.exteriorPower 2).repr ξ s • L (bC.exteriorPower 2 s) := by
          refine Finset.sum_congr rfl fun s _ ↦ by rw [himage s]
      _ = L (∑ s : Set.powersetCard (Fin r) 2,
            (bC.exteriorPower 2).repr ξ s • bC.exteriorPower 2 s) := by
          simp [map_sum, map_smul]
      _ = L ξ := by rw [(bC.exteriorPower 2).sum_repr ξ]
      _ = 0 := hξ0
  refine (bC.exteriorPower 2).ext_elem fun s ↦ ?_
  have hcoord := congrArg (fun z ↦ (e.exteriorPower (k + 2)).repr z (emb s)) hsum_zero
  simp only [map_sum, map_smul, map_zero, Finsupp.coe_zero, Finset.sum_apply',
    Finsupp.smul_apply, Pi.zero_apply, Module.Basis.repr_self, Finsupp.single_apply,
    smul_eq_mul] at hcoord
  rw [Finset.sum_eq_single s] at hcoord
  · simpa using hcoord
  · intro t _ hts
    have hne : emb t ≠ emb s := fun h ↦ hts (hemb_inj h)
    simp [hne]
  · intro hs; exact (hs (Finset.mem_univ s)).elim

/-- **Theorem 4.4 (enumeration of second-minimum weight Grassmann codewords)**: for
$2 \le \ell \le m - 2$, the number of codewords of the Grassmann code $C(\ell, m)$ over
$\mathbb{F}_q$ having second-minimum weight $q^{\ell(m-\ell) - 2}(q^2 + 1)$ equals
$$\begin{bmatrix} m \\ \ell + 2 \end{bmatrix}_q
  \begin{bmatrix} \ell + 2 \\ 4 \end{bmatrix}_q q^2 (q - 1)(q^3 - 1).$$ -/
theorem card_second_minimum_weight_grassmannCode
    {F : Type u} {V : Type v} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {ℓ m : ℕ} (hℓ : 2 ≤ ℓ) (hm : ℓ + 2 ≤ m) (b : Module.Basis (Fin m) F V) :
    Nat.card {c : Grassmannian F ℓ V → F // c ∈ grassmannCode b (by omega : ℓ ≤ m) ∧
        hammingNorm c = Fintype.card F ^ (ℓ * (m - ℓ) - 2) * (Fintype.card F ^ 2 + 1)} =
      qBinom (Fintype.card F) m (ℓ + 2) * qBinom (Fintype.card F) (ℓ + 2) 4 *
        Fintype.card F ^ 2 * (Fintype.card F - 1) * (Fintype.card F ^ 3 - 1) := by
  classical
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  have : Finite (⋀[F]^(m - ℓ) V) := Module.finite_of_finite F
  cases nonempty_fintype (⋀[F]^(m - ℓ) V)
  set q := Fintype.card F
  have hdimV : Module.finrank F V = m := by rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  let k := m - ℓ - 2
  have hdeg : k + 2 = m - ℓ := by omega
  let W_code := {c : Grassmannian F ℓ V → F // c ∈ grassmannCode b (by omega : ℓ ≤ m) ∧
    hammingNorm c = q ^ (ℓ * (m - ℓ) - 2) * (q ^ 2 + 1)}
  let W_ext := {f : ⋀[F]^(m - ℓ) V //
    hammingNorm (grassmannEval b (by omega : ℓ ≤ m) f) = q ^ (ℓ * (m - ℓ) - 2) * (q ^ 2 + 1)}
  let toCode : W_ext → W_code := fun f ↦
    ⟨grassmannEval b (by omega : ℓ ≤ m) f.1,
      (by rw [grassmannCode_def]; exact LinearMap.mem_range_self _ _), f.2⟩
  have htoCode_bij : Function.Bijective toCode := by
    refine ⟨fun f₁ f₂ h ↦ Subtype.ext
        (grassmannEval_injective b (by omega) (congrArg Subtype.val h)),
      fun c ↦ ?_⟩
    have hc_mem : c.1 ∈ LinearMap.range (grassmannEval b (by omega : ℓ ≤ m)) := by
      rw [← grassmannCode_def]; exact c.2.1
    obtain ⟨f, hf⟩ := LinearMap.mem_range.mp hc_mem
    exact ⟨⟨f, by rw [hf]; exact c.2.2⟩, Subtype.ext hf⟩
  let BaseU := {U : Submodule F V // Module.finrank F U = k}
  let complU : BaseU → Submodule F V := fun U ↦ Classical.choose (Submodule.exists_isCompl U.1)
  have hcomplU : ∀ U : BaseU, IsCompl U.1 (complU U) :=
    fun U ↦ Classical.choose_spec (Submodule.exists_isCompl U.1)
  have hdim_complU : ∀ U : BaseU, Module.finrank F (complU U) = ℓ + 2 := fun U ↦ by
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq U.1 (complU U)
    rw [(hcomplU U).sup_eq_top, (hcomplU U).inf_eq_bot, finrank_top, finrank_bot, add_zero,
      hdimV, U.2] at hmod
    omega
  let bU_fun : ∀ U : BaseU, Module.Basis (Fin k) F U.1 :=
    fun U ↦ Module.finBasisOfFinrankEq F U.1 U.2
  let vU_fun : ∀ U : BaseU, Fin k → V := fun U ↦ U.1.subtype ∘ bU_fun U
  have hvU_li : ∀ U : BaseU, LinearIndependent F (vU_fun U) :=
    fun U ↦ (bU_fun U).linearIndependent.map' U.1.subtype U.1.ker_subtype
  have hspan_vU : ∀ U : BaseU, Submodule.span F (Set.range (vU_fun U)) = U.1 := fun U ↦ by
    rw [Set.range_comp, ← Submodule.map_span, (bU_fun U).span_eq, Submodule.map_top,
      Submodule.range_subtype]
  let Φ : (Σ U : BaseU, {ξW : ⋀[F]^2 (complU U) // bivectorRank ξW = 4}) → W_ext :=
    fun ⟨U, ξW⟩ ↦
      ⟨LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) hdeg)
        (exteriorPower.wedge F V k 2 (exteriorPower.ιMulti F k (vU_fun U))
          (exteriorPower.map 2 (complU U).subtype ξW.1)), by
        have hr4 : bivectorRank (exteriorPower.map 2 (complU U).subtype ξW.1) = 4 := by
          rw [bivectorRank_map_subtype]; exact ξW.2
        have hdisj : Disjoint (Submodule.span F (Set.range (vU_fun U)))
            (bivectorSupport (exteriorPower.map 2 (complU U).subtype ξW.1)) := by
          rw [hspan_vU U, bivectorSupport_map_subtype]
          exact (hcomplU U).disjoint.mono_right (Submodule.map_subtype_le (complU U) _)
        exact hammingNorm_wedge_bivectorRank_four hℓ hm b (hvU_li U) hr4 hdisj⟩
  have hΦ_bij : Function.Bijective Φ := by
    refine ⟨?_, ?_⟩
    · rintro ⟨U₁, ξ₁⟩ ⟨U₂, ξ₂⟩ h
      have heq : (Φ ⟨U₁, ξ₁⟩).1 = (Φ ⟨U₂, ξ₂⟩).1 := congrArg Subtype.val h
      have heq' :
          exteriorPower.wedge F V k 2 (exteriorPower.ιMulti F k (vU_fun U₁))
              (exteriorPower.map 2 (complU U₁).subtype ξ₁.1) =
            exteriorPower.wedge F V k 2 (exteriorPower.ιMulti F k (vU_fun U₂))
              (exteriorPower.map 2 (complU U₂).subtype ξ₂.1) :=
        (LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) hdeg)).injective heq
      have hU : U₁ = U₂ := by
        apply Subtype.ext
        have hr1 : bivectorRank (exteriorPower.map 2 (complU U₁).subtype ξ₁.1) = 4 := by
          rw [bivectorRank_map_subtype]; exact ξ₁.2
        have hr2 : bivectorRank (exteriorPower.map 2 (complU U₂).subtype ξ₂.1) = 4 := by
          rw [bivectorRank_map_subtype]; exact ξ₂.2
        have hd1 : Disjoint (Submodule.span F (Set.range (vU_fun U₁)))
            (bivectorSupport (exteriorPower.map 2 (complU U₁).subtype ξ₁.1)) := by
          rw [hspan_vU U₁, bivectorSupport_map_subtype]
          exact (hcomplU U₁).disjoint.mono_right (Submodule.map_subtype_le (complU U₁) _)
        have hd2 : Disjoint (Submodule.span F (Set.range (vU_fun U₂)))
            (bivectorSupport (exteriorPower.map 2 (complU U₂).subtype ξ₂.1)) := by
          rw [hspan_vU U₂, bivectorSupport_map_subtype]
          exact (hcomplU U₂).disjoint.mono_right (Submodule.map_subtype_le (complU U₂) _)
        have hann1 := annihilatorSubspace_wedge_bivectorRank_four_eq_span (hvU_li U₁) hr1 hd1 rfl
        have hann2 := annihilatorSubspace_wedge_bivectorRank_four_eq_span (hvU_li U₂) hr2 hd2 rfl
        rw [← hspan_vU U₁, ← hspan_vU U₂, ← hann1, ← hann2, heq']
      subst hU
      let bC := Module.finBasisOfFinrankEq F (complU U₁) (hdim_complU U₁)
      have hξ : ξ₁ = ξ₂ := Subtype.ext
        (wedge_ιMulti_map_subtype_injective (hcomplU U₁) (bU_fun U₁) bC heq')
      rw [hξ]
    · rintro ⟨f, hf⟩
      obtain ⟨v, ξ, hv, hξ, hdisj, hf_eq⟩ := exists_wedge_bivectorRank_four_of_second_min hℓ hm b hf
      let U : BaseU := ⟨Submodule.span F (Set.range v), by
        rw [finrank_span_eq_card hv, Fintype.card_fin]⟩
      have hU_eq : U.1 = Submodule.span F (Set.range v) := rfl
      have hU_ann : annihilatorSubspace (exteriorPower.ιMulti F k v) = U.1 :=
        annihilatorSubspace_ιMulti hv
      let bU' : Module.Basis (Fin k) F (annihilatorSubspace (exteriorPower.ιMulti F k v)) :=
        (bU_fun U).map (LinearEquiv.ofEq _ _ hU_ann.symm)
      obtain ⟨c, hc0, hc_eq⟩ := exists_smul_ιMulti_of_basis_annihilatorSubspace
        ((exteriorPower.ιMulti_ne_zero_iff v).mpr hv) (finrank_annihilatorSubspace_ιMulti hv) bU'
      have hv_eq : exteriorPower.ιMulti F k (vU_fun U) = c⁻¹ • exteriorPower.ιMulti F k v := by
        have hbU'_coe : (fun i ↦ (bU' i : V)) = vU_fun U := by
          ext i; simp [bU', vU_fun]
        rw [hbU'_coe] at hc_eq
        rw [← hc_eq, smul_smul, inv_mul_cancel₀ hc0, one_smul]
      let proj : V →ₗ[F] complU U := Submodule.projectionOnto (complU U) U.1 (hcomplU U).symm
      let ξW : ⋀[F]^2 (complU U) := exteriorPower.map 2 proj (c • ξ)
      have hker_proj : LinearMap.ker proj = U.1 := Submodule.ker_projectionOnto (hcomplU U).symm
      have hdisj_c : Disjoint (LinearMap.ker proj) (bivectorSupport (c • ξ)) := by
        rw [hker_proj, hU_eq, bivectorSupport_smul_of_ne_zero hc0]
        exact hdisj
      have hr4_W : bivectorRank ξW = 4 := by
        dsimp only [ξW]
        rw [bivectorRank_map_of_disjoint_ker proj (c • ξ) hdisj_c,
          bivectorRank_smul_of_ne_zero hc0, hξ]
      refine ⟨⟨U, ⟨ξW, hr4_W⟩⟩, Subtype.ext ?_⟩
      change LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) hdeg)
          (exteriorPower.wedge F V k 2 (exteriorPower.ιMulti F k (vU_fun U))
            (exteriorPower.map 2 (complU U).subtype ξW)) = f
      rw [hf_eq]
      congr 1
      dsimp only [ξW]
      have hmap : exteriorPower.map 2 (complU U).subtype (exteriorPower.map 2 proj (c • ξ)) =
          exteriorPower.map 2 ((complU U).subtype.comp proj) (c • ξ) := by
        rw [exteriorPower.map_comp, LinearMap.comp_apply]
      have hwedge_proj : ∀ (S : Submodule F V) (_ : S = Submodule.span F (Set.range (vU_fun U)))
          (hC : IsCompl S (complU U)),
          exteriorPower.wedge F V k 2 (exteriorPower.ιMulti F k (vU_fun U))
              (exteriorPower.map 2 ((complU U).subtype.comp
                (Submodule.projectionOnto (complU U) S hC.symm)) (c • ξ)) =
            exteriorPower.wedge F V k 2 (exteriorPower.ιMulti F k (vU_fun U)) (c • ξ) := by
        rintro S rfl hC
        exact wedge_ιMulti_map_projectionOnto (hvU_li U) hC (c • ξ)
      rw [hmap, hwedge_proj U.1 (hspan_vU U).symm (hcomplU U), hv_eq,
        (exteriorPower.wedge F V k 2).map_smul, LinearMap.smul_apply, map_smul, smul_smul,
        inv_mul_cancel₀ hc0, one_smul]
  have instBase : Fintype BaseU := Fintype.ofFinite _
  let instFib : ∀ U : BaseU, Fintype {ξW : ⋀[F]^2 (complU U) // bivectorRank ξW = 4} :=
    fun U ↦
      have : Finite (⋀[F]^2 (complU U)) := Module.finite_of_finite F
      Fintype.ofFinite _
  rw [← Nat.card_congr (Equiv.ofBijective toCode htoCode_bij),
    ← Nat.card_congr (Equiv.ofBijective Φ hΦ_bij),
    Nat.card_eq_fintype_card, @Fintype.card_sigma _ _ instBase instFib]
  have hfib : ∀ U : BaseU,
      @Fintype.card {ξW : ⋀[F]^2 (complU U) // bivectorRank ξW = 4} (instFib U) =
        qBinom q (ℓ + 2) 4 * q ^ 2 * (q - 1) * (q ^ 3 - 1) := fun U ↦ by
    rw [← Nat.card_eq_fintype_card]
    exact card_bivectorRank_eq_four (hdim_complU U)
  have hbase : Fintype.card BaseU = qBinom q m (ℓ + 2) := by
    rw [← Nat.card_eq_fintype_card, Submodule.natCard_finrank_eq k, Nat.card_eq_fintype_card, hdimV,
      show k = m - (ℓ + 2) from by omega, qBinom_symm q hm]
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, hbase, smul_eq_mul, mul_assoc]

end Enumeration

end Papers.arxiv_2609_04916
