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

public import Papers.arxiv_2609_04916.SchubertDecomposableWeight

import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# Xiang's Flag-Inclusion Lemma, Incidence Fiber Counting, and Weight Inequality

This module formalizes Section 2 (Lemmas 2.2, 2.3, and 2.4) of Muskan Khaneja and Prasant Singh,
*Minimum Schubert Codewords and Second-Minimum Grassmann Codewords* (`arXiv:2609.04916v2`),
which are originally due to Xiang and Ghorpade–Singh:

1. **Xiang's flag-inclusion lemma** (`flagSubspaceOrBot_le_schubertKernelSubspace`, Lemma 2.2):
   for $\ell > 1$, $f \in \bigwedge^{m-\ell} V$, and $E = \{x \in A_\ell : c_{f \wedge x} = 0\}$,
   if $\codim_{A_\ell} E \le t$, then $A_{\ell - t} \subseteq E$ (with $A_0 = \{0\}$).
2. **Incidence fiber counting** (`counting_fibres`, Lemma 2.3): for the incidence correspondence
   $Z(\alpha', f)$ of pairs $(L', x) \in \Omega_{\alpha'}(\ell - 1, m) \times A_\ell$ with
   $(f \wedge x)(L') \ne 0$ and projection $\phi(L', x) = L' + \langle x \rangle \in W_\alpha(f)$,
   $\phi$ is surjective, $|\phi^{-1}(L)| = q^{\ell-1}(q-1)$ when $L \not\subseteq A_{\ell-1}$, and
   $|\phi^{-1}(L)| \le q^{\ell-1}(q^t - 1)$ when $L \subseteq A_{\ell-1}$.
3. **Ghorpade–Singh weight inequality** (`hammingNorm_schubertEval_ineq`, Lemma 2.4):
   double counting $|Z(\alpha', f)|$ yields the cleared-denominator weight inequality for
   $\mathrm{wt}(c_f)$ together with the strictness criterion when
   $|\phi^{-1}(L)| < q^{\ell-1}(q^t - 1)$ for some $L \in W_\alpha(f)$ with
   $L \subseteq A_{\ell-1}$.

## Main declarations

- `Papers.arxiv_2609_04916.flagSubspaceOrBot`, `Papers.arxiv_2609_04916.schubertCodimE`,
  `Papers.arxiv_2609_04916.schubertCodimETrunc`, `Papers.arxiv_2609_04916.wedgeTruncate`.
- `Papers.arxiv_2609_04916.flagSubspaceOrBot_le_schubertKernelSubspace`: Lemma 2.2.
- `Papers.arxiv_2609_04916.SchubertIncidence`, `Papers.arxiv_2609_04916.schubertIncidenceProj`,
  `Papers.arxiv_2609_04916.schubertIncidenceProj_surjective`,
  `Papers.arxiv_2609_04916.card_fiber_schubertIncidenceProj_of_not_le`,
  `Papers.arxiv_2609_04916.card_fiber_schubertIncidenceProj_le_of_le`: Lemma 2.3.
- `Papers.arxiv_2609_04916.hammingNorm_schubertEval_ineq`,
  `Papers.arxiv_2609_04916.hammingNorm_schubertEval_ineq_strict`: Lemma 2.4.

## Source correspondence

- Section 2 (`main.tex`, lines 187–303): Lemmas 2.2
  (`a_lminust_in_e`), 2.3 (`counting_fibres`), and 2.4 (`weight_inequality`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_04916

open scoped BigOperators
open scoped Papers.arxiv_2609_04916

section SectionTwoLemmas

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
    rw [h2]; exact (Submodule.span F (Set.range u)).smul_mem _
      (Submodule.sum_mem _ fun i _ ↦ (Submodule.span F (Set.range u)).smul_mem _
        (Submodule.subset_span (Set.mem_range_self i)))
  rw [hlast, zero_smul, add_zero] at hsum
  intro i
  induction i using Fin.lastCases with
  | last => exact hlast
  | cast j =>
    have hu' := Fintype.linearIndependent_iff.mp hu
    exact hu' (fun r : Fin k ↦ g r.castSucc) hsum.symm j

/-- The 1-indexed flag subspace $A_k$ of a partial flag $A$ adapted to $\alpha \in I(\ell + 1, m)$,
extended by $A_0 = \bot$ for $k = 0$ or $k > \ell + 1$. -/
def flagSubspaceOrBot {ℓ m : ℕ} {α : DimensionSeq (ℓ + 1) m} (A : PartialFlag F V α)
    (k : ℕ) : Submodule F V :=
  if hk : 1 ≤ k ∧ k ≤ ℓ + 1 then A.subspace ⟨k - 1, by omega⟩ else ⊥

/-- Definitional unfolding of `flagSubspaceOrBot`. -/
theorem flagSubspaceOrBot_def {ℓ m : ℕ} {α : DimensionSeq (ℓ + 1) m} (A : PartialFlag F V α)
    (k : ℕ) :
    flagSubspaceOrBot A k =
      if hk : 1 ≤ k ∧ k ≤ ℓ + 1 then A.subspace ⟨k - 1, by omega⟩ else ⊥ := by
  rfl

@[simp]
theorem flagSubspaceOrBot_zero {ℓ m : ℕ} {α : DimensionSeq (ℓ + 1) m} (A : PartialFlag F V α) :
    flagSubspaceOrBot A 0 = ⊥ := by
  simp [flagSubspaceOrBot_def]

theorem flagSubspaceOrBot_of_mem {ℓ m : ℕ} {α : DimensionSeq (ℓ + 1) m} (A : PartialFlag F V α)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ ℓ + 1) :
    flagSubspaceOrBot A k = A.subspace ⟨k - 1, by omega⟩ := by
  simp [flagSubspaceOrBot_def, hk1, hk2]

theorem flagSubspaceOrBot_le_last {ℓ m : ℕ} {α : DimensionSeq (ℓ + 1) m} (A : PartialFlag F V α)
    (k : ℕ) : flagSubspaceOrBot A k ≤ A.subspace (Fin.last ℓ) := by
  rw [flagSubspaceOrBot_def]
  split_ifs with hk
  · exact A.mono (Fin.mk_le_mk.mpr (by omega))
  · exact bot_le

/-- The codimension $t = \codim_{A_{\ell+1}} E$ of `schubertKernelSubspace A b hℓ f` inside
$A_{\ell+1}$. -/
noncomputable def schubertCodimE {ℓ m : ℕ} {α : DimensionSeq (ℓ + 1) m}
    (A : PartialFlag F V α) (b : Module.Basis (Fin m) F V) (hℓ : ℓ ≤ m)
    (f : ⋀[F]^(m - (ℓ + 1)) V) : ℕ :=
  Module.finrank F (A.subspace (Fin.last ℓ)) - Module.finrank F (schubertKernelSubspace A b hℓ f)

/-- Definitional unfolding of `schubertCodimE`. -/
theorem schubertCodimE_def {ℓ m : ℕ} {α : DimensionSeq (ℓ + 1) m}
    (A : PartialFlag F V α) (b : Module.Basis (Fin m) F V) (hℓ : ℓ ≤ m)
    (f : ⋀[F]^(m - (ℓ + 1)) V) :
    schubertCodimE A b hℓ f =
      Module.finrank F (A.subspace (Fin.last ℓ)) -
        Module.finrank F (schubertKernelSubspace A b hℓ f) := by
  rfl

/-- The codimension $t' = \codim_{A_\ell}(E \cap A_\ell)$ inside the penultimate flag subspace
$A_\ell$ (for $\ell \ge 1$). -/
noncomputable def schubertCodimETrunc {ℓ m : ℕ} (hℓ_pos : 1 ≤ ℓ)
    {α : DimensionSeq (ℓ + 1) m} (A : PartialFlag F V α) (b : Module.Basis (Fin m) F V)
    (hℓ : ℓ ≤ m) (f : ⋀[F]^(m - (ℓ + 1)) V) : ℕ :=
  Module.finrank F (A.subspace ⟨ℓ - 1, by omega⟩) -
    Module.finrank F ↥(schubertKernelSubspace A b hℓ f ⊓ A.subspace ⟨ℓ - 1, by omega⟩)

/-- Definitional unfolding of `schubertCodimETrunc`. -/
theorem schubertCodimETrunc_def {ℓ m : ℕ} (hℓ_pos : 1 ≤ ℓ)
    {α : DimensionSeq (ℓ + 1) m} (A : PartialFlag F V α) (b : Module.Basis (Fin m) F V)
    (hℓ : ℓ ≤ m) (f : ⋀[F]^(m - (ℓ + 1)) V) :
    schubertCodimETrunc hℓ_pos A b hℓ f =
      Module.finrank F (A.subspace ⟨ℓ - 1, by omega⟩) -
        Module.finrank F ↥(schubertKernelSubspace A b hℓ f ⊓ A.subspace ⟨ℓ - 1, by omega⟩) := by
  rfl

/-- Right-wedging $f \in \bigwedge^{m - (\ell + 1)} V$ by $x \in V$ cast into
$\bigwedge^{m - \ell} V$. -/
noncomputable def wedgeTruncate {ℓ m : ℕ} (α : DimensionSeq (ℓ + 1) m)
    (f : ⋀[F]^(m - (ℓ + 1)) V) (x : V) : ⋀[F]^(m - ℓ) V :=
  LinearEquiv.ofEq _ _
    (congrArg (⋀[F]^· V) (by have := α.le_of_dimensionSeq; omega : m - (ℓ + 1) + 1 = m - ℓ))
    (wedgeVec f x)

/-- Definitional unfolding of `wedgeTruncate`. -/
theorem wedgeTruncate_def {ℓ m : ℕ} (α : DimensionSeq (ℓ + 1) m)
    (f : ⋀[F]^(m - (ℓ + 1)) V) (x : V) :
    wedgeTruncate α f x =
      LinearEquiv.ofEq _ _
        (congrArg (⋀[F]^· V) (by have := α.le_of_dimensionSeq; omega : m - (ℓ + 1) + 1 = m - ℓ))
        (wedgeVec f x) := by
  rfl

@[simp]
theorem wedgeTruncate_zero_right {ℓ m : ℕ} (α : DimensionSeq (ℓ + 1) m)
    (f : ⋀[F]^(m - (ℓ + 1)) V) : wedgeTruncate α f 0 = 0 := by
  simp [wedgeTruncate_def]

theorem wedgeTruncate_add_right {ℓ m : ℕ} (α : DimensionSeq (ℓ + 1) m)
    (f : ⋀[F]^(m - (ℓ + 1)) V) (x y : V) :
    wedgeTruncate α f (x + y) = wedgeTruncate α f x + wedgeTruncate α f y := by
  simp [wedgeTruncate_def]

theorem wedgeTruncate_smul_right {ℓ m : ℕ} (α : DimensionSeq (ℓ + 1) m)
    (f : ⋀[F]^(m - (ℓ + 1)) V) (c : F) (x : V) :
    wedgeTruncate α f (c • x) = c • wedgeTruncate α f x := by
  simp [wedgeTruncate_def]

private lemma coe_linearEquiv_ofEq_exteriorPower {k₁ k₂ : ℕ} (hk : k₁ = k₂) (w : ⋀[F]^k₁ V) :
    ((LinearEquiv.ofEq (⋀[F]^k₁ V) (⋀[F]^k₂ V) (congrArg (⋀[F]^· V) hk) w : ⋀[F]^k₂ V) :
      ExteriorAlgebra F V) = (w : ExteriorAlgebra F V) := by
  subst hk; rfl

private lemma evalOnBasis_wedgeTruncate_eq_zero_iff {ℓ m : ℕ}
    (b : Module.Basis (Fin m) F V) {α : DimensionSeq (ℓ + 1) m}
    (f : ⋀[F]^(m - (ℓ + 1)) V) (L' : Grassmannian F ℓ V) {x : V} (hx : x ∉ L'.submodule)
    (L : Grassmannian F (ℓ + 1) V) (hL : L.submodule = L'.submodule ⊔ Submodule.span F {x}) :
    evalOnBasis b (by have := α.le_of_dimensionSeq; omega : ℓ ≤ m)
        (wedgeTruncate α f x) (pluckerRep L') = 0 ↔
      evalOnBasis b α.le_of_dimensionSeq f (pluckerRep L) = 0 := by
  have hdeg : m - (ℓ + 1) + 1 = m - ℓ := by have := α.le_of_dimensionSeq; omega
  let bL' := Module.finBasisOfFinrankEq F L'.submodule L'.finrank_submodule
  let u' : Fin ℓ → V := L'.submodule.subtype ∘ bL'
  have hu' : LinearIndependent F u' :=
    bL'.linearIndependent.map' L'.submodule.subtype L'.submodule.ker_subtype
  have hspan_u' : Submodule.span F (Set.range u') = L'.submodule := by
    rw [Set.range_comp, ← Submodule.map_span, bL'.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  let u : Fin (ℓ + 1) → V := Fin.snoc u' x
  have hu : LinearIndependent F u :=
    linearIndependent_snoc_of_notMem_span hu' (by rwa [hspan_u'])
  have hu_mem : ∀ i : Fin (ℓ + 1), u i ∈ L.submodule := fun i ↦ by
    rw [hL]; refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simpa [u] using Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)
    · simp only [u, Fin.snoc_castSucc]; exact Submodule.mem_sup_left (bL' j).2
  obtain ⟨c, hc_eq, hc_ne⟩ := exists_smul_pluckerRep_of_mem L hu_mem
  have hne : (-1 : F) ^ ℓ * c ≠ 0 := mul_ne_zero (pow_ne_zero ℓ (by norm_num)) (hc_ne hu)
  rw [evalOnBasis_eq_zero_iff_coe_mul_eq_zero, evalOnBasis_eq_zero_iff_coe_mul_eq_zero]
  have hprod :
      ((wedgeTruncate α f x : ⋀[F]^(m - ℓ) V) : ExteriorAlgebra F V) *
        (pluckerRep L' : ExteriorAlgebra F V) =
      ((-1 : F) ^ ℓ * c) • ((f : ExteriorAlgebra F V) * (pluckerRep L : ExteriorAlgebra F V)) := by
    rw [wedgeTruncate_def, coe_linearEquiv_ofEq_exteriorPower hdeg, coe_wedgeVec_apply, mul_assoc,
      ExteriorAlgebra.ι_mul_eq_neg_one_pow_smul_mul (pluckerRep L').2 x,
      ← coe_wedgeVec_apply, pluckerRep_def, wedgeVec_ιMulti, hc_eq, Submodule.coe_smul,
      mul_smul_comm, mul_smul_comm, smul_smul]
  rw [hprod, smul_eq_zero, or_iff_right hne]

private lemma hyperplane_remove_mem_schubertVariety {ℓ m : ℕ} {α : DimensionSeq (ℓ + 1) m}
    {A : PartialFlag F V α} {u : Fin (ℓ + 1) → V} (hu : LinearIndependent F u)
    {k : Fin (ℓ + 1)}
    (huA : ∀ i : Fin (ℓ + 1), u i ∈ if k < i then A.subspace ⟨i.1 - 1, by omega⟩ else A.subspace i)
    (j : Fin (ℓ + 1)) (hjk : k ≤ j)
    (H : Grassmannian F ℓ V)
    (hH : H.submodule = Submodule.span F (Set.range (u ∘ j.succAbove))) :
    H ∈ schubertVariety (partialFlagTruncate A) := by
  rw [mem_schubertVariety_iff]; intro i
  let idx : Fin (i.1 + 1) → Fin (ℓ + 1) := fun r ↦ j.succAbove ⟨r.1, by omega⟩
  have hidx_inj : Function.Injective idx :=
    j.succAbove_right_injective.comp fun a b h ↦ Fin.ext (Fin.mk.inj h)
  let v : Fin (i.1 + 1) → V := fun r ↦ u (idx r)
  have hv_li : LinearIndependent F v := hu.comp idx hidx_inj
  have hv_mem : ∀ r : Fin (i.1 + 1),
      v r ∈ H.submodule ⊓ (partialFlagTruncate A).subspace i := fun r ↦ by
    refine ⟨hH ▸ Submodule.subset_span ⟨⟨r.1, by omega⟩, rfl⟩, ?_⟩
    rw [partialFlagTruncate_subspace]
    have hmem := huA (idx r)
    have hr_le : r.1 ≤ i.1 := Nat.le_of_lt_succ r.2
    have hjk_val : k.1 ≤ j.1 := hjk
    by_cases hlt : (⟨r.1, by omega⟩ : Fin ℓ).castSucc < j
    · have hidx_val : (idx r).1 = r.1 := by
        dsimp [idx]; rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; rfl
      split_ifs at hmem with hgt
      · exact A.mono (Fin.mk_le_mk.mpr (by rw [hidx_val]; omega)) hmem
      · exact A.mono (Fin.mk_le_mk.mpr (by change (idx r).1 ≤ i.1; rw [hidx_val]; omega)) hmem
    · have hge : j ≤ (⟨r.1, by omega⟩ : Fin ℓ).castSucc := le_of_not_gt hlt
      have hidx_val : (idx r).1 = r.1 + 1 := by
        dsimp [idx]; rw [Fin.succAbove_of_le_castSucc _ _ hge]; rfl
      have hgt : k < idx r := by
        have hge_val : j.1 ≤ r.1 := hge
        exact Fin.mk_lt_mk.mpr (by change k.1 < (idx r).1; rw [hidx_val]; omega)
      simp only [hgt, ↓reduceIte] at hmem
      exact A.mono (Fin.mk_le_mk.mpr (by rw [hidx_val]; omega)) hmem
  calc i.1 + 1 = Fintype.card (Fin (i.1 + 1)) := (Fintype.card_fin _).symm
    _ = Module.finrank F (Submodule.span F (Set.range v)) := (finrank_span_eq_card hv_li).symm
    _ ≤ Module.finrank F ↥(H.submodule ⊓ (partialFlagTruncate A).subspace i) :=
      Submodule.finrank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr hv_mem))

/-- **Lemma 2.2** (`a_lminust_in_e`, Xiang [Lemma 3]): for $\ell > 1$ (here $\ell + 1 \ge 2$) and
$f \in \bigwedge^{m - (\ell + 1)} V$, if $\codim_{A_{\ell+1}} E \le t$, then
$A_{(\ell + 1) - t} \subseteq E$ (with $A_0 = \{0\}$). -/
theorem flagSubspaceOrBot_le_schubertKernelSubspace [FiniteDimensional F V] {ℓ m : ℕ}
    {α : DimensionSeq (ℓ + 1) m} (A : PartialFlag F V α) (b : Module.Basis (Fin m) F V)
    (hℓ : ℓ ≤ m) (f : ⋀[F]^(m - (ℓ + 1)) V) {t : ℕ}
    (ht : schubertCodimE A b hℓ f ≤ t) :
    flagSubspaceOrBot A (ℓ + 1 - t) ≤ schubertKernelSubspace A b hℓ f := by
  have hdeg : m - (ℓ + 1) + 1 = m - ℓ := by have := α.le_of_dimensionSeq; omega
  by_cases hrange : 1 ≤ ℓ + 1 - t ∧ ℓ + 1 - t ≤ ℓ + 1
  · rw [flagSubspaceOrBot_of_mem A hrange.1 hrange.2]
    set k : Fin (ℓ + 1) := ⟨ℓ + 1 - t - 1, by omega⟩
    have hk_val : k.1 + t = ℓ := by dsimp [k]; omega
    set E := schubertKernelSubspace A b hℓ f
    have hE_le : E ≤ A.subspace (Fin.last ℓ) := schubertKernelSubspace_le_last A b hℓ f
    have hcodim_def : schubertCodimE A b hℓ f =
        Module.finrank F (A.subspace (Fin.last ℓ)) - Module.finrank F E :=
      schubertCodimE_def A b hℓ f
    intro x₀ hx₀A
    by_contra hx₀E
    have hx₀_eval :
        schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x₀) ≠ 0 := fun h0 ↦
      hx₀E ((mem_schubertKernelSubspace_iff A b hℓ f x₀).mpr
        ⟨A.mono (Fin.le_last k) hx₀A, h0⟩)
    have hex_L' : ∃ L' : schubertVariety (partialFlagTruncate A),
        evalOnBasis b hℓ (wedgeTruncate α f x₀) (pluckerRep L'.1) ≠ 0 := by
      by_contra hall
      exact hx₀_eval (funext fun L' ↦ by
        rw [schubertEval_apply, Pi.zero_apply]; exact not_not.mp fun h ↦ hall ⟨L', h⟩)
    obtain ⟨L', hL'⟩ := hex_L'
    have hx₀_not_L' : x₀ ∉ L'.1.submodule := fun hxL' ↦ by
      apply hL'; rw [evalOnBasis_eq_zero_iff_coe_mul_eq_zero, wedgeTruncate_def,
        coe_linearEquiv_ofEq_exteriorPower hdeg, coe_wedgeVec_apply, mul_assoc]
      have hmemA : x₀ ∈ annihilatorSubspace (pluckerRep L'.1) := by
        rwa [annihilatorSubspace_pluckerRep]
      have h0 : ExteriorAlgebra.ι F x₀ * (pluckerRep L'.1 : ExteriorAlgebra F V) = 0 := by
        rw [ExteriorAlgebra.ι_mul_eq_neg_one_pow_smul_mul (pluckerRep L'.1).2 x₀,
          ← coe_wedgeVec_apply, (mem_annihilatorSubspace_iff _ _).mp hmemA,
          ZeroMemClass.coe_zero, smul_zero]
      rw [h0, mul_zero]
    let Lsub : Submodule F V := L'.1.submodule ⊔ Submodule.span F {x₀}
    have hLsub_dim : Module.finrank F Lsub = ℓ + 1 := by
      have hinf := inf_span_singleton_eq_bot_of_notMem hx₀_not_L'
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq L'.1.submodule (Submodule.span F {x₀})
      rw [hinf, finrank_bot, add_zero, L'.1.finrank_submodule, finrank_span_singleton
        (fun h0 ↦ hx₀_not_L' (by rw [h0]; exact Submodule.zero_mem _))] at hmod
      exact hmod
    let L : Grassmannian F (ℓ + 1) V := mkGrassmannian Lsub hLsub_dim
    have hfL : evalOnBasis b α.le_of_dimensionSeq f (pluckerRep L) ≠ 0 := fun h0 ↦
      hL' ((evalOnBasis_wedgeTruncate_eq_zero_iff b f L'.1 hx₀_not_L' L rfl).mpr h0)
    have hLA_ge : ∀ r : Fin ℓ, k.1 ≤ r.1 →
        r.1 + 2 ≤ Module.finrank F ↥(Lsub ⊓ A.subspace r.castSucc) := fun r hrk ↦ by
      have hsub : (L'.1.submodule ⊓ (partialFlagTruncate A).subspace r) ⊔ Submodule.span F {x₀} ≤
          Lsub ⊓ A.subspace r.castSucc := by
        refine sup_le ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
          ⟨Submodule.mem_sup_right (Submodule.mem_span_singleton_self x₀),
            A.mono (Fin.mk_le_mk.mpr hrk) hx₀A⟩))
        rw [partialFlagTruncate_subspace]; exact inf_le_inf le_sup_left le_rfl
      have hnot : x₀ ∉ L'.1.submodule ⊓ (partialFlagTruncate A).subspace r := fun h ↦ hx₀_not_L' h.1
      have hinf := inf_span_singleton_eq_bot_of_notMem hnot
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq
        (L'.1.submodule ⊓ (partialFlagTruncate A).subspace r) (Submodule.span F {x₀})
      rw [hinf, finrank_bot, add_zero, finrank_span_singleton
        (fun h0 ↦ hx₀_not_L' (by rw [h0]; exact Submodule.zero_mem _))] at hmod
      have h1 := (mem_schubertVariety_iff (partialFlagTruncate A) L'.1).mp L'.2 r
      have h2 := Submodule.finrank_mono hsub
      omega
    let W : Fin (ℓ + 1) → Submodule F V := fun i ↦
      if k < i then Lsub ⊓ A.subspace ⟨i.1 - 1, by omega⟩ else Lsub ⊓ A.subspace i
    have hW_dim : ∀ i : Fin (ℓ + 1), i.1 + 1 ≤ Module.finrank F (W i) := fun i ↦ by
      by_cases hgt : k < i
      · have hW_eq : W i = Lsub ⊓ A.subspace ⟨i.1 - 1, by omega⟩ := by
          simp only [W, hgt, ↓reduceIte]
        rw [hW_eq]
        have hgt_val : k.1 < i.1 := hgt
        let r : Fin ℓ := ⟨i.1 - 1, by omega⟩
        have h1 := hLA_ge r (by change k.1 ≤ i.1 - 1; omega)
        change (i.1 - 1) + 2 ≤ Module.finrank F ↥(Lsub ⊓ A.subspace ⟨i.1 - 1, _⟩) at h1
        omega
      · have hW_eq : W i = Lsub ⊓ A.subspace i := by simp only [W, hgt, ↓reduceIte]
        rw [hW_eq]
        have hle_val : i.1 ≤ k.1 := le_of_not_gt hgt
        have hlt_ℓ : i.1 < ℓ := by
          rcases Nat.eq_zero_or_pos t with rfl | ht_pos
          · exfalso
            have hE_eq_top : Module.finrank F E = Module.finrank F (A.subspace (Fin.last ℓ)) := by
              have := Submodule.finrank_mono hE_le; omega
            exact hx₀E ((Submodule.eq_of_le_of_finrank_eq hE_le hE_eq_top) ▸
              A.mono (Fin.le_last k) hx₀A)
          · omega
        let r : Fin ℓ := ⟨i.1, hlt_ℓ⟩
        have hle_sub :
            L'.1.submodule ⊓ (partialFlagTruncate A).subspace r ≤ Lsub ⊓ A.subspace i := by
          rw [partialFlagTruncate_subspace]
          exact inf_le_inf le_sup_left (A.mono (Fin.mk_le_mk.mpr le_rfl))
        exact ((mem_schubertVariety_iff (partialFlagTruncate A) L'.1).mp L'.2 r).trans
          (Submodule.finrank_mono hle_sub)
    obtain ⟨w, hw_li, hw_mem⟩ := exists_linearIndependent_mem_of_le_finrank W hW_dim
    have hw_span : Submodule.span F (Set.range w) = Lsub := by
      refine Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ ?_))
        ((finrank_span_eq_card hw_li).trans (by rw [Fintype.card_fin, hLsub_dim]))
      have hi := hw_mem i; dsimp [W] at hi; split_ifs at hi <;> exact hi.1
    have hw_A : ∀ i : Fin (ℓ + 1),
        w i ∈ if k < i then A.subspace ⟨i.1 - 1, by omega⟩ else A.subspace i := fun i ↦ by
      have hi := hw_mem i; dsimp [W] at hi
      by_cases hgt : k < i
      · simp only [hgt, ↓reduceIte] at hi ⊢; exact hi.2
      · simp only [hgt, ↓reduceIte] at hi ⊢; exact hi.2
    have hw_last : ∀ r : Fin (ℓ + 1), w r ∈ A.subspace (Fin.last ℓ) := fun r ↦ by
      have hr := hw_A r; split_ifs at hr <;> exact A.mono (Fin.le_last _) hr
    let Hfun : ∀ j : Fin (ℓ + 1), Grassmannian F ℓ V := fun j ↦
      mkGrassmannian (Submodule.span F (Set.range (w ∘ j.succAbove)))
        ((finrank_span_eq_card (hw_li.comp _ j.succAbove_right_injective)).trans
          (Fintype.card_fin ℓ))
    have hH_schub : ∀ j : Fin (ℓ + 1), k ≤ j → Hfun j ∈ schubertVariety (partialFlagTruncate A) :=
      fun j hjk ↦ hyperplane_remove_mem_schubertVariety hw_li hw_A j hjk (Hfun j) rfl
    have hw_not_H : ∀ j : Fin (ℓ + 1), w j ∉ (Hfun j).submodule := fun j hmem ↦ by
      rw [submodule_mkGrassmannian, Finsupp.mem_span_range_iff_exists_finsupp] at hmem
      obtain ⟨c, hc⟩ := hmem
      change (c.sum fun r a ↦ a • w (j.succAbove r)) = w j at hc
      let c' : Fin (ℓ + 1) → F := Function.update (Function.extend j.succAbove c 0) j (-1)
      have hsum : ∑ i : Fin (ℓ + 1), c' i • w i = 0 := by
        rw [Fin.sum_univ_succAbove (fun i ↦ c' i • w i) j]
        have hj : c' j = -1 := Function.update_self _ _ _
        have hsucc : ∀ r : Fin ℓ, c' (j.succAbove r) = c r := fun r ↦ by
          dsimp [c']
          rw [Function.update_of_ne (Fin.succAbove_ne j r),
            j.succAbove_right_injective.extend_apply]
        have hfin : (∑ r : Fin ℓ, c' (j.succAbove r) • w (j.succAbove r)) =
            c.sum (fun r a ↦ a • w (j.succAbove r)) := by
          simp_rw [hsucc]
          exact (Finsupp.sum_fintype c (fun r a ↦ a • w (j.succAbove r))
            (fun _ ↦ zero_smul _ _)).symm
        rw [hj, neg_one_smul, hfin, hc, neg_add_cancel]
      have h0 := Fintype.linearIndependent_iff.mp hw_li c' hsum j
      simp [c'] at h0
    have hH_sup : ∀ j : Fin (ℓ + 1),
        L.submodule = (Hfun j).submodule ⊔ Submodule.span F {w j} := fun j ↦ by
      have hle : (Hfun j).submodule ⊔ Submodule.span F {w j} ≤ L.submodule := by
        change (Hfun j).submodule ⊔ Submodule.span F {w j} ≤ Lsub
        rw [submodule_mkGrassmannian, ← hw_span]
        exact sup_le (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun r ↦
          Submodule.subset_span ⟨j.succAbove r, rfl⟩))
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span ⟨j, rfl⟩)))
      refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
      have hinf := inf_span_singleton_eq_bot_of_notMem (hw_not_H j)
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq (Hfun j).submodule
        (Submodule.span F {w j})
      rw [hinf, finrank_bot, add_zero, (Hfun j).finrank_submodule,
        finrank_span_singleton (hw_li.ne_zero j)] at hmod
      rw [L.finrank_submodule, hmod]
    let φ : Fin (ℓ + 1) → (V →ₗ[F] F) := fun j ↦
      (evalOnBasis b hℓ).flip (pluckerRep (Hfun j)) ∘ₗ
        ((LinearEquiv.ofEq _ _ (congrArg (⋀[F]^· V) hdeg)).toLinearMap ∘ₗ wedgeVec f)
    have hφ_diag : ∀ j r : Fin (ℓ + 1), φ j (w r) = 0 ↔ r ≠ j := fun j r ↦ by
      by_cases hrj : r = j
      · subst hrj; simp only [ne_eq, not_true_eq_false, iff_false]
        exact fun h0 ↦ hfL ((evalOnBasis_wedgeTruncate_eq_zero_iff (α := α) b f (Hfun r)
          (hw_not_H r) L (hH_sup r)).mp h0)
      · simp only [ne_eq, hrj, not_false_eq_true, iff_true]
        obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hrj
        have hmem : w (j.succAbove q) ∈ annihilatorSubspace (pluckerRep (Hfun j)) := by
          rw [annihilatorSubspace_pluckerRep]; exact Submodule.subset_span ⟨q, rfl⟩
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          ← wedgeTruncate_def α, LinearMap.flip_apply,
          evalOnBasis_eq_zero_iff_coe_mul_eq_zero, wedgeTruncate_def α,
          coe_linearEquiv_ofEq_exteriorPower hdeg, coe_wedgeVec_apply, mul_assoc]
        have h0 : ExteriorAlgebra.ι F (w (j.succAbove q)) *
            (pluckerRep (Hfun j) : ExteriorAlgebra F V) = 0 := by
          rw [ExteriorAlgebra.ι_mul_eq_neg_one_pow_smul_mul (pluckerRep (Hfun j)).2 _,
            ← coe_wedgeVec_apply, (mem_annihilatorSubspace_iff _ _).mp hmem,
            ZeroMemClass.coe_zero, smul_zero]
        rw [h0, mul_zero]
    have hφ_ker_E : ∀ j : Fin (ℓ + 1), k ≤ j → ∀ y ∈ E, φ j y = 0 := fun j hjk y hy ↦ by
      have h0 := ((mem_schubertKernelSubspace_iff A b hℓ f y).mp hy).2
      have h0' := congr_fun h0 ⟨Hfun j, hH_schub j hjk⟩
      simpa [schubertEval_apply, φ, wedgeTruncate_def] using h0'
    let idxT : Fin (t + 1) → Fin (ℓ + 1) := fun s ↦ ⟨k.1 + s.1, by have := s.2; omega⟩
    have hidxT_ge : ∀ s : Fin (t + 1), k ≤ idxT s := fun s ↦
      Fin.mk_le_mk.mpr (by change k.1 ≤ k.1 + s.1; omega)
    have hidxT_inj : Function.Injective idxT := fun a b h ↦ Fin.ext (by
      have h1 : (idxT a).1 = (idxT b).1 := congrArg Fin.val h; dsimp [idxT] at h1; omega)
    let ψ : Fin (t + 1) → Module.Dual F (A.subspace (Fin.last ℓ)) := fun s ↦
      (φ (idxT s)).comp (A.subspace (Fin.last ℓ)).subtype
    let ev : A.subspace (Fin.last ℓ) →ₗ[F] (Fin (t + 1) → F) := LinearMap.pi ψ
    have hev_surj : Function.Surjective ev := fun c ↦ by
      refine ⟨∑ s : Fin (t + 1), (c s * (φ (idxT s) (w (idxT s)))⁻¹) •
        ⟨w (idxT s), hw_last (idxT s)⟩, funext fun r ↦ ?_⟩
      simp only [ev, LinearMap.pi_apply, map_sum, map_smul, smul_eq_mul, ψ, LinearMap.comp_apply,
        Submodule.coe_subtype]
      rw [Finset.sum_eq_single r
        (fun s _ hsr ↦ mul_eq_zero_of_right _ ((hφ_diag (idxT r) (idxT s)).mpr
          (fun h ↦ hsr (hidxT_inj h))))
        (fun hr ↦ (hr (Finset.mem_univ r)).elim)]
      have hne : φ (idxT r) (w (idxT r)) ≠ 0 :=
        mt (hφ_diag (idxT r) (idxT r)).mp (not_not.mpr rfl)
      rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
    have hE_le_ker : E.comap (A.subspace (Fin.last ℓ)).subtype ≤ LinearMap.ker ev := fun y hy ↦
      LinearMap.mem_ker.mpr (funext fun s ↦ hφ_ker_E (idxT s) (hidxT_ge s) y hy)
    have hrk := (LinearMap.finrank_range_add_finrank_ker ev).symm
    rw [LinearMap.range_eq_top.mpr hev_surj, finrank_top, Module.finrank_pi,
      Fintype.card_fin] at hrk
    have hE_comap_dim := (Submodule.comapSubtypeEquivOfLe hE_le).finrank_eq
    have hker_ge := Submodule.finrank_mono hE_le_ker
    omega
  · simp only [flagSubspaceOrBot_def, hrange, ↓reduceDIte, bot_le]

/-- If $c_f \ne 0$ in $C_\alpha(\ell + 1, m)$, then $E \subsetneq A_{\ell+1}$ and hence
$1 \le \codim_{A_{\ell+1}} E$. -/
theorem one_le_schubertCodimE_of_schubertEval_ne_zero [FiniteDimensional F V] {ℓ m : ℕ}
    {α : DimensionSeq (ℓ + 1) m} (A : PartialFlag F V α) (b : Module.Basis (Fin m) F V)
    (hℓ : ℓ ≤ m) {f : ⋀[F]^(m - (ℓ + 1)) V} (hf : schubertEval A b α.le_of_dimensionSeq f ≠ 0) :
    1 ≤ schubertCodimE A b hℓ f := by
  have hdeg : m - (ℓ + 1) + 1 = m - ℓ := by have := α.le_of_dimensionSeq; omega
  rw [schubertCodimE_def]
  have hE_le := schubertKernelSubspace_le_last A b hℓ f
  have hdim_le := Submodule.finrank_mono hE_le
  suffices hne : Module.finrank F (schubertKernelSubspace A b hℓ f) ≠
      Module.finrank F (A.subspace (Fin.last ℓ)) by omega
  intro heq
  have hE_eq : schubertKernelSubspace A b hℓ f = A.subspace (Fin.last ℓ) :=
    Submodule.eq_of_le_of_finrank_eq hE_le heq
  apply hf; ext L
  rw [schubertEval_apply, Pi.zero_apply]
  obtain ⟨u, huA⟩ := exists_basis_mem_of_mem_schubertVariety L.2
  have hu_li := u.linearIndependent.map' L.1.submodule.subtype L.1.submodule.ker_subtype
  let v : Fin (ℓ + 1) → V := L.1.submodule.subtype ∘ u
  obtain ⟨c, hc_eq, hc_ne⟩ := exists_smul_pluckerRep_of_mem L.1 (fun i ↦ (u i).2)
  have hlast_mem : v (Fin.last ℓ) ∈ schubertKernelSubspace A b hℓ f := by
    rw [hE_eq]; exact huA (Fin.last ℓ)
  have hker := ((mem_schubertKernelSubspace_iff A b hℓ f (v (Fin.last ℓ))).mp hlast_mem).2
  let L' : Grassmannian F ℓ V :=
    mkGrassmannian (Submodule.span F (Set.range (v ∘ Fin.castSucc)))
      ((finrank_span_eq_card (hu_li.comp _ (Fin.castSucc_injective ℓ))).trans (Fintype.card_fin ℓ))
  have hL'_mem : L' ∈ schubertVariety (partialFlagTruncate A) := by
    rw [mem_schubertVariety_iff]; intro i
    let w : Fin (i.1 + 1) → V := fun r ↦ v ⟨r.1, by omega⟩
    have hw_li : LinearIndependent F w :=
      hu_li.comp _ (fun a b h ↦ Fin.ext (Fin.mk.inj h))
    have hw_mem : ∀ r : Fin (i.1 + 1),
        w r ∈ L'.submodule ⊓ (partialFlagTruncate A).subspace i := fun r ↦ by
      refine ⟨Submodule.subset_span ⟨⟨r.1, by omega⟩, rfl⟩, ?_⟩
      rw [partialFlagTruncate_subspace]
      exact A.mono (Fin.mk_le_mk.mpr (Nat.le_of_lt_succ r.2)) (huA ⟨r.1, by omega⟩)
    calc i.1 + 1 = Fintype.card (Fin (i.1 + 1)) := (Fintype.card_fin _).symm
      _ = Module.finrank F (Submodule.span F (Set.range w)) := (finrank_span_eq_card hw_li).symm
      _ ≤ Module.finrank F ↥(L'.submodule ⊓ (partialFlagTruncate A).subspace i) :=
        Submodule.finrank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr hw_mem))
  have h0 := congr_fun hker ⟨L', hL'_mem⟩
  rw [schubertEval_apply, Pi.zero_apply, ← wedgeTruncate_def α,
    evalOnBasis_eq_zero_iff_coe_mul_eq_zero, wedgeTruncate_def α,
    coe_linearEquiv_ofEq_exteriorPower hdeg, coe_wedgeVec_apply, mul_assoc] at h0
  obtain ⟨d, hd_eq, hd_ne⟩ :=
    exists_smul_pluckerRep_of_mem L' (fun i ↦ Submodule.subset_span ⟨i, rfl⟩)
  have hvi : exteriorPower.ιMulti F (ℓ + 1) v =
      exteriorPower.ιMulti F (ℓ + 1) (Fin.snoc (v ∘ Fin.castSucc) (v (Fin.last ℓ))) := by
    congr 1; ext i
    by_cases hi : i = Fin.last ℓ
    · subst hi; simp
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hi; simp
  have hd_inv : ((pluckerRep L' : ⋀[F]^ℓ V) : ExteriorAlgebra F V) =
      d⁻¹ • (exteriorPower.ιMulti F ℓ (v ∘ Fin.castSucc) : ExteriorAlgebra F V) := by
    rw [hd_eq, Submodule.coe_smul, inv_smul_smul₀ (hd_ne (hu_li.comp _ (Fin.castSucc_injective ℓ)))]
  have hstep :
      (exteriorPower.ιMulti F ℓ (v ∘ Fin.castSucc) : ExteriorAlgebra F V) *
        ExteriorAlgebra.ι F (v (Fin.last ℓ)) =
      (exteriorPower.ιMulti F (ℓ + 1) v : ExteriorAlgebra F V) := by
    rw [hvi, ← coe_wedgeVec_apply, wedgeVec_ιMulti]
  have hv_mul :
      ExteriorAlgebra.ι F (v (Fin.last ℓ)) * ((pluckerRep L' : ⋀[F]^ℓ V) : ExteriorAlgebra F V) =
        ((-1 : F) ^ ℓ * d⁻¹ * c) • ((pluckerRep L : ⋀[F]^(ℓ + 1) V) : ExteriorAlgebra F V) := by
    rw [ExteriorAlgebra.ι_mul_eq_neg_one_pow_smul_mul (pluckerRep L').2, ← coe_wedgeVec_apply,
      coe_wedgeVec_apply, hd_inv, smul_mul_assoc, hstep]
    change (-1 : F) ^ ℓ • d⁻¹ •
        ((exteriorPower.ιMulti F (ℓ + 1) (fun i ↦ (u i : V)) : ⋀[F]^(ℓ + 1) V) :
          ExteriorAlgebra F V) = _
    rw [hc_eq, Submodule.coe_smul, smul_smul, smul_smul]
  have hscalar : (-1 : F) ^ ℓ * d⁻¹ * c ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero ℓ (by norm_num))
      (inv_ne_zero (hd_ne (hu_li.comp _ (Fin.castSucc_injective ℓ))))) (hc_ne hu_li)
  rw [evalOnBasis_eq_zero_iff_coe_mul_eq_zero]
  rw [hv_mul, mul_smul_comm, smul_eq_zero, or_iff_right hscalar] at h0
  exact h0

/-- The incidence set $Z(\alpha', f) = \{(L', x) \in \Omega_{\alpha'}(\ell, m) \times A_{\ell+1} :
(f \wedge x)(L') \ne 0\}$ from Lemma 2.3. -/
@[expose] def SchubertIncidence {ℓ m : ℕ} {α : DimensionSeq (ℓ + 1) m}
    (A : PartialFlag F V α) (b : Module.Basis (Fin m) F V) (hℓ : ℓ ≤ m)
    (f : ⋀[F]^(m - (ℓ + 1)) V) : Type _ :=
  {p : schubertVariety (partialFlagTruncate A) × A.subspace (Fin.last ℓ) //
    evalOnBasis b hℓ (wedgeTruncate α f p.2) (pluckerRep p.1.1) ≠ 0}

noncomputable instance instFintypeSchubertIncidence [Fintype F] [FiniteDimensional F V] {ℓ m : ℕ}
    {α : DimensionSeq (ℓ + 1) m} (A : PartialFlag F V α) (b : Module.Basis (Fin m) F V)
    (hℓ : ℓ ≤ m) (f : ⋀[F]^(m - (ℓ + 1)) V) : Fintype (SchubertIncidence A b hℓ f) :=
  have : Finite V := Module.finite_of_finite F
  have : Finite (schubertVariety (partialFlagTruncate A) × A.subspace (Fin.last ℓ)) :=
    Finite.instProd
  @Subtype.fintype _ _ (Classical.decPred _) (Fintype.ofFinite _)

private lemma notMem_of_evalOnBasis_wedgeTruncate_ne_zero {ℓ m : ℕ}
    (b : Module.Basis (Fin m) F V) {α : DimensionSeq (ℓ + 1) m}
    {f : ⋀[F]^(m - (ℓ + 1)) V} {L' : Grassmannian F ℓ V} {x : V}
    (h : evalOnBasis b (by have := α.le_of_dimensionSeq; omega : ℓ ≤ m)
      (wedgeTruncate α f x) (pluckerRep L') ≠ 0) :
    x ∉ L'.submodule := fun hx ↦ by
  have hdeg : m - (ℓ + 1) + 1 = m - ℓ := by have := α.le_of_dimensionSeq; omega
  apply h; rw [evalOnBasis_eq_zero_iff_coe_mul_eq_zero, wedgeTruncate_def α,
    coe_linearEquiv_ofEq_exteriorPower hdeg, coe_wedgeVec_apply, mul_assoc]
  have hmem : x ∈ annihilatorSubspace (pluckerRep L') := by rwa [annihilatorSubspace_pluckerRep]
  have h0 : ExteriorAlgebra.ι F x * (pluckerRep L' : ExteriorAlgebra F V) = 0 := by
    rw [ExteriorAlgebra.ι_mul_eq_neg_one_pow_smul_mul (pluckerRep L').2 x, ← coe_wedgeVec_apply,
      (mem_annihilatorSubspace_iff _ _).mp hmem, ZeroMemClass.coe_zero, smul_zero]
  rw [h0, mul_zero]

private lemma sup_span_singleton_mem_schubertVariety [FiniteDimensional F V] {ℓ m : ℕ}
    {α : DimensionSeq (ℓ + 1) m} {A : PartialFlag F V α} {L' : Grassmannian F ℓ V}
    (hL' : L' ∈ schubertVariety (partialFlagTruncate A)) {x : V} (hxA : x ∈ A.subspace (Fin.last ℓ))
    (hxL' : x ∉ L'.submodule) :
    mkGrassmannian (L'.submodule ⊔ Submodule.span F {x}) (by
      have hinf := inf_span_singleton_eq_bot_of_notMem hxL'
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq L'.submodule (Submodule.span F {x})
      rw [hinf, finrank_bot, add_zero, L'.finrank_submodule, finrank_span_singleton
        (fun h0 ↦ hxL' (by rw [h0]; exact Submodule.zero_mem _))] at hmod
      exact hmod) ∈ schubertVariety A := by
  rw [mem_schubertVariety_iff]; intro i
  by_cases hil : i = Fin.last ℓ
  · subst hil
    have hle : L'.submodule ⊔ Submodule.span F {x} ≤ A.subspace (Fin.last ℓ) := by
      rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ1
      · have hbot : L'.submodule = ⊥ := Submodule.finrank_eq_zero.mp L'.finrank_submodule
        rw [hbot, bot_sup_eq]; exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxA)
      · have hL'_le : L'.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩ := by
          have h := le_last_of_mem_schubertVariety hL' hℓ1
          rwa [partialFlagTruncate_subspace] at h
        exact sup_le (hL'_le.trans (A.mono (Fin.le_last _)))
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxA))
    rw [submodule_mkGrassmannian, inf_of_le_left hle]
    have hinf := inf_span_singleton_eq_bot_of_notMem hxL'
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq L'.submodule (Submodule.span F {x})
    rw [hinf, finrank_bot, add_zero, L'.finrank_submodule, finrank_span_singleton
      (fun h0 ↦ hxL' (by rw [h0]; exact Submodule.zero_mem _))] at hmod
    omega
  · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hil
    have hle : L'.submodule ⊓ (partialFlagTruncate A).subspace j ≤
        (L'.submodule ⊔ Submodule.span F {x}) ⊓ A.subspace j.castSucc :=
      inf_le_inf le_sup_left (by rw [partialFlagTruncate_subspace])
    exact (((mem_schubertVariety_iff (partialFlagTruncate A) L').mp hL') j).trans
      (Submodule.finrank_mono hle)

/-- The incidence projection $\phi : Z(\alpha', f) \to W_\alpha(f)$ sending $(L', x)$ to
$L' \oplus \langle x \rangle$ (Lemma 2.3). -/
noncomputable def schubertIncidenceProj [FiniteDimensional F V] {ℓ m : ℕ}
    {α : DimensionSeq (ℓ + 1) m} (A : PartialFlag F V α) (b : Module.Basis (Fin m) F V)
    (hℓ : ℓ ≤ m) (f : ⋀[F]^(m - (ℓ + 1)) V) (p : SchubertIncidence A b hℓ f) :
    schubertSupport A b α.le_of_dimensionSeq f :=
  have hxL' := notMem_of_evalOnBasis_wedgeTruncate_ne_zero b p.2
  let L : Grassmannian F (ℓ + 1) V :=
    mkGrassmannian (p.1.1.1.submodule ⊔ Submodule.span F {p.1.2.1})
      (by
        have hinf := inf_span_singleton_eq_bot_of_notMem hxL'
        have hmod := Submodule.finrank_sup_add_finrank_inf_eq p.1.1.1.submodule
          (Submodule.span F {p.1.2.1})
        rw [hinf, finrank_bot, add_zero, p.1.1.1.finrank_submodule, finrank_span_singleton
          (fun h0 ↦ hxL' (by rw [h0]; exact Submodule.zero_mem _))] at hmod
        exact hmod)
  ⟨L, (mem_schubertSupport_iff A b α.le_of_dimensionSeq f L).mpr
    ⟨sup_span_singleton_mem_schubertVariety p.1.1.2 p.1.2.2 hxL',
      fun h0 ↦ p.2 ((evalOnBasis_wedgeTruncate_eq_zero_iff (α := α) b f p.1.1.1 hxL' L rfl).mpr
        h0)⟩⟩

@[simp]
theorem submodule_schubertIncidenceProj [FiniteDimensional F V] {ℓ m : ℕ}
    {α : DimensionSeq (ℓ + 1) m} (A : PartialFlag F V α) (b : Module.Basis (Fin m) F V)
    (hℓ : ℓ ≤ m) (f : ⋀[F]^(m - (ℓ + 1)) V) (p : SchubertIncidence A b hℓ f) :
    (schubertIncidenceProj A b hℓ f p).1.submodule =
      p.1.1.1.submodule ⊔ Submodule.span F {(p.1.2 : V)} := by
  rfl

/-- **Lemma 2.3 (surjectivity)** (`counting_fibres`): the projection
$\phi : Z(\alpha', f) \to W_\alpha(f)$ is surjective. -/
theorem schubertIncidenceProj_surjective [FiniteDimensional F V] {ℓ m : ℕ}
    {α : DimensionSeq (ℓ + 1) m} (A : PartialFlag F V α) (b : Module.Basis (Fin m) F V)
    (hℓ : ℓ ≤ m) (f : ⋀[F]^(m - (ℓ + 1)) V) :
    Function.Surjective (schubertIncidenceProj A b hℓ f) := by
  intro ⟨L, hL⟩
  rw [mem_schubertSupport_iff] at hL
  obtain ⟨u, huA⟩ := exists_basis_mem_of_mem_schubertVariety hL.1
  have hu_li := u.linearIndependent.map' L.submodule.subtype L.submodule.ker_subtype
  let v : Fin (ℓ + 1) → V := L.submodule.subtype ∘ u
  let L' : Grassmannian F ℓ V :=
    mkGrassmannian (Submodule.span F (Set.range (v ∘ Fin.castSucc)))
      ((finrank_span_eq_card (hu_li.comp _ (Fin.castSucc_injective ℓ))).trans (Fintype.card_fin ℓ))
  have hL'_mem : L' ∈ schubertVariety (partialFlagTruncate A) := by
    rw [mem_schubertVariety_iff]; intro i
    let w : Fin (i.1 + 1) → V := fun r ↦ v ⟨r.1, by omega⟩
    have hw_li : LinearIndependent F w := hu_li.comp _ (fun a b h ↦ Fin.ext (Fin.mk.inj h))
    have hw_mem : ∀ r : Fin (i.1 + 1),
        w r ∈ L'.submodule ⊓ (partialFlagTruncate A).subspace i := fun r ↦ by
      refine ⟨Submodule.subset_span ⟨⟨r.1, by omega⟩, rfl⟩, ?_⟩
      rw [partialFlagTruncate_subspace]
      exact A.mono (Fin.mk_le_mk.mpr (Nat.le_of_lt_succ r.2)) (huA ⟨r.1, by omega⟩)
    calc i.1 + 1 = Fintype.card (Fin (i.1 + 1)) := (Fintype.card_fin _).symm
      _ = Module.finrank F (Submodule.span F (Set.range w)) := (finrank_span_eq_card hw_li).symm
      _ ≤ Module.finrank F ↥(L'.submodule ⊓ (partialFlagTruncate A).subspace i) :=
        Submodule.finrank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr hw_mem))
  have hv_not : v (Fin.last ℓ) ∉ L'.submodule := fun hmem ↦ by
    rw [submodule_mkGrassmannian, Finsupp.mem_span_range_iff_exists_finsupp] at hmem
    obtain ⟨c, hc⟩ := hmem
    change (c.sum fun r a ↦ a • v r.castSucc) = v (Fin.last ℓ) at hc
    let c' : Fin (ℓ + 1) → F := fun i ↦
      if hi : i = Fin.last ℓ then -1 else
        c ⟨i.1, by have hne : i.1 ≠ ℓ := Fin.val_ne_of_ne hi; have := i.2; omega⟩
    have hsum : ∑ i : Fin (ℓ + 1), c' i • v i = 0 := by
      rw [Fin.sum_univ_castSucc]
      have hlast_c : c' (Fin.last ℓ) = -1 := by simp [c']
      have hcast_c : ∀ r : Fin ℓ, c' r.castSucc = c r := fun r ↦ by
        simp [c', Fin.castSucc_ne_last]
      simp_rw [hlast_c, hcast_c, neg_one_smul]
      have hfin : (∑ r : Fin ℓ, c r • v r.castSucc) = c.sum (fun r a ↦ a • v r.castSucc) :=
        (Finsupp.sum_fintype c (fun r a ↦ a • v r.castSucc) (fun _ ↦ zero_smul _ _)).symm
      rw [hfin, hc, add_neg_cancel]
    have h0 := Fintype.linearIndependent_iff.mp hu_li c' hsum (Fin.last ℓ)
    simp [c'] at h0
  have hsup : L.submodule = L'.submodule ⊔ Submodule.span F {v (Fin.last ℓ)} := by
    have hle : L'.submodule ⊔ Submodule.span F {v (Fin.last ℓ)} ≤ L.submodule := by
      refine sup_le (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun r ↦ (u r.castSucc).2))
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (u (Fin.last ℓ)).2))
    refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
    have hinf := inf_span_singleton_eq_bot_of_notMem hv_not
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq L'.submodule
      (Submodule.span F {v (Fin.last ℓ)})
    rw [hinf, finrank_bot, add_zero, L'.finrank_submodule, finrank_span_singleton
      (hu_li.ne_zero (Fin.last ℓ))] at hmod
    rw [L.finrank_submodule, hmod]
  have hne : evalOnBasis b hℓ (wedgeTruncate α f (v (Fin.last ℓ))) (pluckerRep L') ≠ 0 :=
    fun h0 ↦ hL.2 ((evalOnBasis_wedgeTruncate_eq_zero_iff (α := α) b f L' hv_not L hsup).mp h0)
  refine ⟨⟨(⟨L', hL'_mem⟩, ⟨v (Fin.last ℓ), huA (Fin.last ℓ)⟩), hne⟩, Subtype.ext ?_⟩
  ext1; exact hsup.symm

private theorem natCard_submodule_eq_pow [Fintype F] [FiniteDimensional F V] (W : Submodule F V) :
    Nat.card W = Fintype.card F ^ Module.finrank F W := by
  rw [Nat.card_congr (Module.finBasis F W).equivFun.toEquiv, Nat.card_fun,
    Nat.card_eq_fintype_card, Nat.card_fin]

/-- **Lemma 2.3(i)** (`counting_fibres`): if $1 \le \ell$ and $L \in W_\alpha(f)$ satisfies
$L \not\subseteq A_\ell$, then $|\phi^{-1}(L)| = q^\ell(q - 1)$. -/
theorem card_fiber_schubertIncidenceProj_of_not_le [Fintype F] [FiniteDimensional F V] {ℓ m : ℕ}
    (hℓ_pos : 1 ≤ ℓ) {α : DimensionSeq (ℓ + 1) m} (A : PartialFlag F V α)
    (b : Module.Basis (Fin m) F V) (hℓ : ℓ ≤ m) (f : ⋀[F]^(m - (ℓ + 1)) V)
    (L : schubertSupport A b α.le_of_dimensionSeq f)
    (hnot : ¬ (L.1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩)) :
    Nat.card {p : SchubertIncidence A b hℓ f // schubertIncidenceProj A b hℓ f p = L} =
      Fintype.card F ^ ℓ * (Fintype.card F - 1) := by
  classical
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  let last' : Fin (ℓ + 1) := ⟨ℓ - 1, by omega⟩
  have hL_schub : L.1 ∈ schubertVariety A := ((mem_schubertSupport_iff A b _ f L.1).mp L.2).1
  have hL_eval : evalOnBasis b α.le_of_dimensionSeq f (pluckerRep L.1) ≠ 0 :=
    ((mem_schubertSupport_iff A b _ f L.1).mp L.2).2
  have hdim_ge : ℓ ≤ Module.finrank F ↥(L.1.submodule ⊓ A.subspace last') := by
    have h1 := ((mem_schubertVariety_iff A L.1).mp hL_schub) last'
    change (ℓ - 1) + 1 ≤ Module.finrank F ↥(L.1.submodule ⊓ A.subspace last') at h1
    omega
  have hdim_lt : Module.finrank F ↥(L.1.submodule ⊓ A.subspace last') < ℓ + 1 := by
    calc Module.finrank F ↥(L.1.submodule ⊓ A.subspace last')
        < Module.finrank F ↥L.1.submodule :=
          Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left fun heq ↦ hnot ?_)
      _ = ℓ + 1 := L.1.finrank_submodule
    exact heq ▸ inf_le_right
  have hdim_L' : Module.finrank F ↥(L.1.submodule ⊓ A.subspace last') = ℓ := by omega
  let L' : Grassmannian F ℓ V := mkGrassmannian (L.1.submodule ⊓ A.subspace last') hdim_L'
  have hL'_mem : L' ∈ schubertVariety (partialFlagTruncate A) := by
    rw [mem_schubertVariety_iff]; intro i
    have hle :
        L.1.submodule ⊓ A.subspace i.castSucc ≤
          L'.submodule ⊓ (partialFlagTruncate A).subspace i := by
      rw [partialFlagTruncate_subspace]
      exact le_inf (le_inf inf_le_left
        (inf_le_right.trans (A.mono (Fin.mk_le_mk.mpr (by have := i.2; omega))))) inf_le_right
    exact (((mem_schubertVariety_iff A L.1).mp hL_schub) i.castSucc).trans
      (Submodule.finrank_mono hle)
  let ψ : {x : L.1.submodule // (x : V) ∉ L'.submodule} →
      {p : SchubertIncidence A b hℓ f // schubertIncidenceProj A b hℓ f p = L} := fun x ↦ by
    have hxA : (x.1 : V) ∈ A.subspace (Fin.last ℓ) :=
      le_last_of_mem_schubertVariety hL_schub (by omega) x.1.2
    have hsup : L.1.submodule = L'.submodule ⊔ Submodule.span F {(x.1 : V)} := by
      have hle : L'.submodule ⊔ Submodule.span F {(x.1 : V)} ≤ L.1.submodule :=
        sup_le inf_le_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr x.1.2))
      refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
      have hinf := inf_span_singleton_eq_bot_of_notMem x.2
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq L'.submodule
        (Submodule.span F {(x.1 : V)})
      rw [hinf, finrank_bot, add_zero, L'.finrank_submodule, finrank_span_singleton
        (fun h0 ↦ x.2 (by rw [h0]; exact Submodule.zero_mem _))] at hmod
      rw [L.1.finrank_submodule, hmod]
    have hne : evalOnBasis b hℓ (wedgeTruncate α f (x.1 : V)) (pluckerRep L') ≠ 0 :=
      fun h0 ↦ hL_eval ((evalOnBasis_wedgeTruncate_eq_zero_iff (α := α) b f L' x.2 L.1 hsup).mp h0)
    refine ⟨⟨(⟨L', hL'_mem⟩, ⟨x.1, hxA⟩), hne⟩, Subtype.ext ?_⟩
    ext1; exact hsup.symm
  have hψ_bij : Function.Bijective ψ := by
    refine ⟨?_, ?_⟩
    · intro x₁ x₂ h
      have hx : (x₁.1 : V) = (x₂.1 : V) := congrArg (fun q ↦ (q.1.1.2 : V)) h
      exact Subtype.ext (Subtype.ext hx)
    · rintro ⟨⟨⟨⟨M', hM'⟩, ⟨x, hxA⟩⟩, hne⟩, hp⟩
      have hM'_eq_L' : M' = L' := by
        ext1
        have hM'_le : M'.submodule ≤ A.subspace last' := by
          have h := le_last_of_mem_schubertVariety hM' hℓ_pos
          rwa [partialFlagTruncate_subspace] at h
        have hsub : M'.submodule ≤ L'.submodule := by
          refine le_inf ?_ hM'_le
          have hsup := congrArg (fun q ↦ q.1.submodule) hp
          dsimp [schubertIncidenceProj] at hsup
          rw [← hsup]; exact le_sup_left
        exact Submodule.eq_of_le_of_finrank_eq hsub
          (by rw [M'.finrank_submodule, L'.finrank_submodule])
      have hx_mem_L : x ∈ L.1.submodule := by
        have hsup := congrArg (fun q ↦ q.1.submodule) hp
        dsimp [schubertIncidenceProj] at hsup
        rw [← hsup]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)
      have hx_not_L' : x ∉ L'.submodule := by
        rw [← hM'_eq_L']; exact notMem_of_evalOnBasis_wedgeTruncate_ne_zero b hne
      refine ⟨⟨⟨x, hx_mem_L⟩, hx_not_L'⟩, Subtype.ext (Subtype.ext ?_)⟩
      ext <;> simp [ψ, hM'_eq_L']
  rw [Nat.card_eq_fintype_card, ← Fintype.card_of_bijective hψ_bij, Fintype.card_subtype_compl]
  let emb : L'.submodule ↪ L.1.submodule :=
    ⟨fun y ↦ ⟨y.1, y.2.1⟩, fun _ _ h ↦ Subtype.ext (congrArg (fun z : L.1.submodule ↦ (z : V)) h)⟩
  have hcard_L : Fintype.card L.1.submodule = Fintype.card F ^ (ℓ + 1) := by
    rw [← Nat.card_eq_fintype_card, natCard_submodule_eq_pow, L.1.finrank_submodule]
  have hcard_L' : Fintype.card L'.submodule = Fintype.card F ^ ℓ := by
    rw [← Nat.card_eq_fintype_card, natCard_submodule_eq_pow, L'.finrank_submodule]
  have hsub_card : Fintype.card {y : L.1.submodule // (y : V) ∈ L'.submodule} =
      Fintype.card L'.submodule :=
    Fintype.card_congr ⟨fun y ↦ ⟨y.1, y.2⟩, fun y ↦ ⟨emb y, y.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [hsub_card, hcard_L, hcard_L', pow_succ']
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  have hle : Fintype.card F ^ ℓ ≤ Fintype.card F * Fintype.card F ^ ℓ :=
    Nat.le_mul_of_pos_left _ hq
  zify [hle, hq]; ring

/-- **Lemma 2.3(ii)** (`counting_fibres`): if $1 \le \ell$ and $L \in W_\alpha(f)$ satisfies
$L \subseteq A_\ell$, and $t := \codim_{A_{\ell+1}} E$, then
$|\phi^{-1}(L)| \le q^\ell(q^t - 1)$. -/
theorem card_fiber_schubertIncidenceProj_le_of_le [Fintype F] [FiniteDimensional F V] {ℓ m : ℕ}
    (hℓ_pos : 1 ≤ ℓ) {α : DimensionSeq (ℓ + 1) m} (A : PartialFlag F V α)
    (b : Module.Basis (Fin m) F V) (hℓ : ℓ ≤ m) (f : ⋀[F]^(m - (ℓ + 1)) V)
    (L : schubertSupport A b α.le_of_dimensionSeq f)
    (_hle : L.1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩) :
    Nat.card {p : SchubertIncidence A b hℓ f // schubertIncidenceProj A b hℓ f p = L} ≤
      Fintype.card F ^ ℓ * (Fintype.card F ^ schubertCodimE A b hℓ f - 1) := by
  classical
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  set t := schubertCodimE A b hℓ f
  set E := schubertKernelSubspace A b hℓ f
  have hL_schub : L.1 ∈ schubertVariety A := ((mem_schubertSupport_iff A b _ f L.1).mp L.2).1
  have hL_eval : evalOnBasis b α.le_of_dimensionSeq f (pluckerRep L.1) ≠ 0 :=
    ((mem_schubertSupport_iff A b _ f L.1).mp L.2).2
  let fiber := {p : SchubertIncidence A b hℓ f // schubertIncidenceProj A b hℓ f p = L}
  by_cases hLE_eq : L.1.submodule ≤ E
  · have hemp : IsEmpty fiber := ⟨fun p ↦ by
      have hx_mem : (p.1.1.2 : V) ∈ L.1.submodule := by
        have hsup := congrArg (fun q ↦ q.1.submodule) p.2
        dsimp [schubertIncidenceProj] at hsup
        rw [← hsup]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
      have hxE : (p.1.1.2 : V) ∈ E := hLE_eq hx_mem
      have h0 := ((mem_schubertKernelSubspace_iff A b hℓ f p.1.1.2).mp hxE).2
      exact p.1.2 (by simpa [schubertEval_apply, wedgeTruncate_def] using congr_fun h0 p.1.1.1)⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_of_isEmpty]; exact Nat.zero_le _
  · let d := Module.finrank F ↥(L.1.submodule ⊓ E)
    have hd_lt : d < ℓ + 1 := by
      rw [← L.1.finrank_submodule]
      exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left fun heq ↦
        hLE_eq (heq ▸ inf_le_right))
    have hd_ge : ℓ + 1 - t ≤ d := by
      by_cases ht_le : t ≤ ℓ
      · have hsub_E := flagSubspaceOrBot_le_schubertKernelSubspace A b hℓ f
          (le_rfl : schubertCodimE A b hℓ f ≤ t)
        rw [flagSubspaceOrBot_of_mem A (by omega) (by omega)] at hsub_E
        have h1 : ℓ + 1 - t ≤
            Module.finrank F ↥(L.1.submodule ⊓ A.subspace ⟨ℓ + 1 - t - 1, by omega⟩) := by
          have h1' := ((mem_schubertVariety_iff A L.1).mp hL_schub) ⟨ℓ + 1 - t - 1, by omega⟩
          dsimp at h1'; omega
        have h2 : Module.finrank F ↥(L.1.submodule ⊓ A.subspace ⟨ℓ + 1 - t - 1, by omega⟩) ≤ d :=
          Submodule.finrank_mono (inf_le_inf_left L.1.submodule hsub_E)
        omega
      · omega
    have hE_dim : Module.finrank F (E.comap L.1.submodule.subtype) = d := by
      have hcomap_eq : E.comap L.1.submodule.subtype =
          (L.1.submodule ⊓ E).comap L.1.submodule.subtype := by ext x; simp
      rw [hcomap_eq]
      exact (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq
    let HType := {U : Submodule F L.1.submodule //
      (E.comap L.1.submodule.subtype) ≤ U ∧
        Module.finrank F U = Module.finrank F (E.comap L.1.submodule.subtype) + (ℓ - d)}
    let π₁ : fiber → HType := fun p ↦ by
      have hU_le : p.1.1.1.1.submodule ≤ L.1.submodule := by
        have hsup := congrArg (fun q ↦ q.1.submodule) p.2
        dsimp [schubertIncidenceProj] at hsup
        rw [← hsup]; exact le_sup_left
      let U : Submodule F L.1.submodule := p.1.1.1.1.submodule.comap L.1.submodule.subtype
      have hU_dim : Module.finrank F U = ℓ :=
        (Submodule.comapSubtypeEquivOfLe hU_le).finrank_eq.trans p.1.1.1.1.finrank_submodule
      have hLE_le_U : E.comap L.1.submodule.subtype ≤ U := by
        intro y hy
        change (y : V) ∈ p.1.1.1.1.submodule
        by_contra hyM'
        have hsup : L.1.submodule = p.1.1.1.1.submodule ⊔ Submodule.span F {(y : V)} := by
          have hle1 : p.1.1.1.1.submodule ⊔ Submodule.span F {(y : V)} ≤ L.1.submodule :=
            sup_le hU_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr y.2))
          refine (Submodule.eq_of_le_of_finrank_eq hle1 ?_).symm
          have hinf := inf_span_singleton_eq_bot_of_notMem hyM'
          have hmod := Submodule.finrank_sup_add_finrank_inf_eq p.1.1.1.1.submodule
            (Submodule.span F {(y : V)})
          rw [hinf, finrank_bot, add_zero, p.1.1.1.1.finrank_submodule, finrank_span_singleton
            (fun h0 ↦ hyM' (by rw [h0]; exact Submodule.zero_mem _))] at hmod
          rw [L.1.finrank_submodule, hmod]
        have hne_y : evalOnBasis b hℓ (wedgeTruncate α f (y : V)) (pluckerRep p.1.1.1.1) ≠ 0 :=
          fun h0 ↦ hL_eval ((evalOnBasis_wedgeTruncate_eq_zero_iff (α := α) b f p.1.1.1.1 hyM'
            L.1 hsup).mp h0)
        have h0 := ((mem_schubertKernelSubspace_iff A b hℓ f (y : V)).mp hy).2
        exact hne_y (by simpa [schubertEval_apply, wedgeTruncate_def] using congr_fun h0 p.1.1.1)
      exact ⟨U, hLE_le_U, by omega⟩
    have hcard_sigma : Fintype.card fiber = ∑ U : HType, Fintype.card {p : fiber // π₁ p = U} := by
      rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := π₁) (s := Finset.univ)
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun U _ ↦ ?_
      rw [← Fintype.card_subtype]
    have hfiber_le : ∀ U : HType,
        Fintype.card {p : fiber // π₁ p = U} ≤ Fintype.card F ^ ℓ * (Fintype.card F - 1) := by
      intro U
      let inj : {p : fiber // π₁ p = U} → {x : L.1.submodule // x ∉ U.1} := fun p ↦ by
        have hx_mem : (p.1.1.1.2 : V) ∈ L.1.submodule := by
          have hsup := congrArg (fun q ↦ q.1.submodule) p.1.2
          dsimp [schubertIncidenceProj] at hsup
          rw [← hsup]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
        have hx_notU : (⟨p.1.1.1.2, hx_mem⟩ : L.1.submodule) ∉ U.1 := by
          have hU_eq : p.1.1.1.1.1.submodule.comap L.1.submodule.subtype = U.1 :=
            congrArg Subtype.val p.2
          rw [← hU_eq]; exact notMem_of_evalOnBasis_wedgeTruncate_ne_zero b p.1.1.2
        exact ⟨⟨p.1.1.1.2, hx_mem⟩, hx_notU⟩
      have hinj : Function.Injective inj := by
        intro p₁ p₂ h
        have hx : (p₁.1.1.1.2 : V) = (p₂.1.1.1.2 : V) :=
          congrArg (fun q ↦ (q.1 : V)) h
        have hU_eq₁ : p₁.1.1.1.1.1.submodule.comap L.1.submodule.subtype = U.1 :=
          congrArg Subtype.val p₁.2
        have hU_eq₂ : p₂.1.1.1.1.1.submodule.comap L.1.submodule.subtype = U.1 :=
          congrArg Subtype.val p₂.2
        have hU_le₁ : p₁.1.1.1.1.1.submodule ≤ L.1.submodule := by
          have hsup := congrArg (fun q ↦ q.1.submodule) p₁.1.2
          dsimp [schubertIncidenceProj] at hsup; rw [← hsup]; exact le_sup_left
        have hU_le₂ : p₂.1.1.1.1.1.submodule ≤ L.1.submodule := by
          have hsup := congrArg (fun q ↦ q.1.submodule) p₂.1.2
          dsimp [schubertIncidenceProj] at hsup; rw [← hsup]; exact le_sup_left
        have hsub_eq : p₁.1.1.1.1.1.submodule = p₂.1.1.1.1.1.submodule := by
          have hm := congrArg (Submodule.map L.1.submodule.subtype) (hU_eq₁.trans hU_eq₂.symm)
          rwa [Submodule.map_comap_subtype, Submodule.map_comap_subtype,
            inf_of_le_right hU_le₁, inf_of_le_right hU_le₂] at hm
        exact Subtype.ext (Subtype.ext (Subtype.ext (by ext <;> simp [hsub_eq, hx])))
      have hU_dim : Module.finrank F U.1 = ℓ := by omega
      calc Fintype.card {p : fiber // π₁ p = U}
          ≤ Fintype.card {x : L.1.submodule // x ∉ U.1} := Fintype.card_le_of_injective inj hinj
        _ = Fintype.card L.1.submodule - Fintype.card U.1 := Fintype.card_subtype_compl _
        _ = Fintype.card F ^ ℓ * (Fintype.card F - 1) := by
            have hcard_L : Fintype.card L.1.submodule = Fintype.card F ^ (ℓ + 1) := by
              rw [← Nat.card_eq_fintype_card, natCard_submodule_eq_pow, L.1.finrank_submodule]
            have hcard_U : Fintype.card U.1 = Fintype.card F ^ ℓ := by
              rw [← Nat.card_eq_fintype_card, natCard_submodule_eq_pow, hU_dim]
            rw [hcard_L, hcard_U, pow_succ']
            have hq : 1 ≤ Fintype.card F := Fintype.card_pos
            have hle : Fintype.card F ^ ℓ ≤ Fintype.card F * Fintype.card F ^ ℓ :=
              Nat.le_mul_of_pos_left _ hq
            zify [hle, hq]; ring
    have hcard_H : Fintype.card HType = qBinom (Fintype.card F) (ℓ + 1 - d) (ℓ - d) := by
      have h1 : Fintype.card HType =
          (Finset.univ.filter (fun U : Submodule F L.1.submodule ↦
            Module.finrank F U = Module.finrank F (E.comap L.1.submodule.subtype) + (ℓ - d) ∧
              U ⊓ (E.comap L.1.submodule.subtype) = (E.comap L.1.submodule.subtype))).card := by
        rw [← Fintype.card_subtype]
        refine Fintype.card_congr ⟨fun U ↦ ⟨U.1, U.2.2, inf_of_le_right U.2.1⟩,
          fun U ↦ ⟨U.1, inf_eq_right.mp U.2.2, U.2.1⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [h1, Submodule.card_finrank_eq_add_and_inf_eq
        (E.comap L.1.submodule.subtype) (E.comap L.1.submodule.subtype) le_rfl (ℓ - d),
        L.1.finrank_submodule, hE_dim, Nat.sub_self, zero_mul, pow_zero, mul_one]
    have hqBinom_eq : qBinom (Fintype.card F) (ℓ + 1 - d) (ℓ - d) * (Fintype.card F - 1) =
        Fintype.card F ^ (ℓ + 1 - d) - 1 := by
      have hsub1 : (ℓ + 1 - d) - (ℓ - d) = 1 := by omega
      rw [← qBinom_symm (Fintype.card F) (by omega : ℓ - d ≤ ℓ + 1 - d), hsub1,
        qBinom_one_right]
      have hq : 1 ≤ Fintype.card F := Fintype.card_pos
      have hpow : 1 ≤ Fintype.card F ^ (ℓ + 1 - d) := Nat.one_le_pow _ _ hq
      have hgeom : (∑ i ∈ Finset.range (ℓ + 1 - d), Fintype.card F ^ i) * (Fintype.card F - 1) =
          Fintype.card F ^ (ℓ + 1 - d) - 1 := by
        zify [hq, hpow]
        exact geom_sum_mul (Fintype.card F : ℤ) (ℓ + 1 - d)
      exact hgeom
    rw [Nat.card_eq_fintype_card, hcard_sigma]
    calc ∑ U : HType, Fintype.card {p : fiber // π₁ p = U}
        ≤ ∑ _ : HType, Fintype.card F ^ ℓ * (Fintype.card F - 1) :=
          Finset.sum_le_sum fun U _ ↦ hfiber_le U
      _ = Fintype.card HType * (Fintype.card F ^ ℓ * (Fintype.card F - 1)) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = Fintype.card F ^ ℓ * (qBinom (Fintype.card F) (ℓ + 1 - d) (ℓ - d) *
            (Fintype.card F - 1)) := by rw [hcard_H]; ring
      _ = Fintype.card F ^ ℓ * (Fintype.card F ^ (ℓ + 1 - d) - 1) := by rw [hqBinom_eq]
      _ ≤ Fintype.card F ^ ℓ * (Fintype.card F ^ t - 1) :=
          Nat.mul_le_mul_left _ (Nat.sub_le_sub_right
            (Nat.pow_le_pow_right Fintype.card_pos (by omega)) 1)

/-- The complement $F = A_{\ell+1} \setminus E$ of `schubertKernelSubspace` inside
$A_{\ell+1}$, as a finite set over a finite field $F$. -/
noncomputable def schubertActiveFinset [Fintype F] [FiniteDimensional F V] {ℓ m : ℕ}
    {α : DimensionSeq (ℓ + 1) m} (A : PartialFlag F V α) (b : Module.Basis (Fin m) F V)
    (hℓ : ℓ ≤ m) (f : ⋀[F]^(m - (ℓ + 1)) V) : Finset (A.subspace (Fin.last ℓ)) :=
  have : Finite V := Module.finite_of_finite F
  @Finset.filter _ (fun x : A.subspace (Fin.last ℓ) ↦ (x : V) ∉ schubertKernelSubspace A b hℓ f)
    (Classical.decPred _) (@Finset.univ _ (Fintype.ofFinite _))

@[simp]
theorem mem_schubertActiveFinset_iff [Fintype F] [FiniteDimensional F V] {ℓ m : ℕ}
    {α : DimensionSeq (ℓ + 1) m} (A : PartialFlag F V α) (b : Module.Basis (Fin m) F V)
    (hℓ : ℓ ≤ m) (f : ⋀[F]^(m - (ℓ + 1)) V) (x : A.subspace (Fin.last ℓ)) :
    x ∈ schubertActiveFinset A b hℓ f ↔ (x : V) ∉ schubertKernelSubspace A b hℓ f := by
  have : Finite V := Module.finite_of_finite F
  let _ : Fintype (A.subspace (Fin.last ℓ)) := Fintype.ofFinite _
  dsimp [schubertActiveFinset]
  rw [@Finset.mem_filter _ _ (Classical.decPred _)]
  exact and_iff_right (Finset.mem_univ _)

private lemma schubertEval_doubleCount_split [Fintype F] [DecidableEq F]
    [FiniteDimensional F V] {ℓ m : ℕ} (hℓ_pos : 1 ≤ ℓ) {α : DimensionSeq (ℓ + 1) m}
    (A : PartialFlag F V α) (b : Module.Basis (Fin m) F V) (hℓ : ℓ ≤ m)
    (f : ⋀[F]^(m - (ℓ + 1)) V) :
    let q := Fintype.card F
    let Fset := schubertActiveFinset A b hℓ f
    hammingNorm (schubertEval A b α.le_of_dimensionSeq f) =
      Nat.card {L : schubertSupport A b α.le_of_dimensionSeq f //
        ¬ (L.1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩)} +
      Nat.card {L : schubertSupport A b α.le_of_dimensionSeq f //
        L.1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩} ∧
      (∑ x ∈ @Finset.filter _
          (fun x : A.subspace (Fin.last ℓ) ↦ (x : V) ∉ A.subspace ⟨ℓ - 1, by omega⟩)
          (Classical.decPred _) Fset,
        hammingNorm (schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x))) =
        Nat.card {L : schubertSupport A b α.le_of_dimensionSeq f //
          ¬ (L.1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩)} * (q ^ ℓ * (q - 1)) ∧
      (∑ x ∈ @Finset.filter _
          (fun x : A.subspace (Fin.last ℓ) ↦ (x : V) ∈ A.subspace ⟨ℓ - 1, by omega⟩)
          (Classical.decPred _) Fset,
        hammingNorm (schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x))) =
        Nat.card {p : SchubertIncidence A b hℓ f //
          (schubertIncidenceProj A b hℓ f p).1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩} := by
  classical
  dsimp only
  set q := Fintype.card F
  set Fset := schubertActiveFinset A b hℓ f
  let fib := fun L : schubertSupport A b α.le_of_dimensionSeq f ↦
    Fintype.card {p : SchubertIncidence A b hℓ f // schubertIncidenceProj A b hℓ f p = L}
  let π₂ : SchubertIncidence A b hℓ f → Fset := fun p ↦
    ⟨p.1.2, (mem_schubertActiveFinset_iff A b hℓ f p.1.2).mpr fun hxE ↦ by
      have h0 := ((mem_schubertKernelSubspace_iff A b hℓ f p.1.2).mp hxE).2
      exact p.2 (by simpa [schubertEval_apply, wedgeTruncate_def] using congr_fun h0 p.1.1)⟩
  have hfiber_F : ∀ x : Fset,
      Fintype.card {p : SchubertIncidence A b hℓ f // π₂ p = x} =
        hammingNorm (schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x.1)) := by
    intro x
    rw [hammingNorm, Finset.filter_congr_decidable]
    refine Fintype.card_congr
      ⟨fun (p : {p : SchubertIncidence A b hℓ f // π₂ p = x}) ↦
        ⟨p.1.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [schubertEval_apply]; have h := p.1.2
          have hp2 : p.1.1.2 = x.1 :=
            congrArg (fun z : Fset ↦ (z.1 : A.subspace (Fin.last ℓ))) p.2
          rwa [hp2] at h⟩⟩,
       fun L' : {L' : schubertVariety (partialFlagTruncate A) //
         L' ∈ Finset.univ.filter (fun L' : schubertVariety (partialFlagTruncate A) ↦
           schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x.1) L' ≠ 0)} ↦
         ⟨⟨(L'.1, x.1), by
           have h1 := (Finset.mem_filter.mp L'.2).2
           rwa [schubertEval_apply] at h1⟩, rfl⟩,
       fun p ↦ Subtype.ext (Subtype.ext (Prod.ext rfl (congrArg Subtype.val p.2).symm)),
       fun _ ↦ rfl⟩ |>.trans (by simp only [Fintype.card_coe])
  have hproj_le_iff : ∀ p : SchubertIncidence A b hℓ f,
      (schubertIncidenceProj A b hℓ f p).1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩ ↔
        (p.1.2 : V) ∈ A.subspace ⟨ℓ - 1, by omega⟩ := by
    intro p
    have hL'_le : p.1.1.1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩ := by
      have h := le_last_of_mem_schubertVariety p.1.1.2 hℓ_pos
      rwa [partialFlagTruncate_subspace] at h
    have hsup : (schubertIncidenceProj A b hℓ f p).1.submodule =
        p.1.1.1.submodule ⊔ Submodule.span F {(p.1.2 : V)} := rfl
    rw [hsup, sup_le_iff, Submodule.span_le, Set.singleton_subset_iff]
    exact and_iff_right hL'_le
  have hS₂_eq :
      (∑ x ∈ Fset.filter (fun x : A.subspace (Fin.last ℓ) ↦ (x : V) ∈ A.subspace ⟨ℓ - 1, by omega⟩),
        hammingNorm (schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x))) =
      Nat.card {p : SchubertIncidence A b hℓ f //
        (schubertIncidenceProj A b hℓ f p).1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩} := by
    let P2 := Finset.univ.filter (fun p : SchubertIncidence A b hℓ f ↦
      (p.1.2 : V) ∈ A.subspace ⟨ℓ - 1, by omega⟩)
    have h1 : P2.card =
        ∑ x ∈ Fset.filter
            (fun x : A.subspace (Fin.last ℓ) ↦ (x : V) ∈ A.subspace ⟨ℓ - 1, by omega⟩),
          hammingNorm (schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x)) := by
      have hmap : P2.card = ∑ x ∈ Fset.filter (fun x : A.subspace (Fin.last ℓ) ↦
          (x : V) ∈ A.subspace ⟨ℓ - 1, by omega⟩), (P2.filter (fun p ↦ (π₂ p).1 = x)).card :=
        Finset.card_eq_sum_card_fiberwise fun p hp ↦
          Finset.mem_filter.mpr ⟨(π₂ p).2, (Finset.mem_filter.mp hp).2⟩
      rw [hmap]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx' := (Finset.mem_filter.mp hx).1
      rw [← hfiber_F ⟨x, hx'⟩, ← Fintype.card_coe]
      refine Fintype.card_congr
        ⟨fun p ↦ ⟨p.1, Subtype.ext (Finset.mem_filter.mp p.2).2⟩,
         fun p ↦ ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
           by rw [congrArg (fun z : Fset ↦ (z.1 : V)) p.2]; exact (Finset.mem_filter.mp hx).2⟩,
           congrArg Subtype.val p.2⟩⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩
    have h2 : P2.card = Nat.card {p : SchubertIncidence A b hℓ f //
        (schubertIncidenceProj A b hℓ f p).1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩} := by
      rw [← Fintype.card_coe, Nat.card_eq_fintype_card]
      exact Fintype.card_congr
        ⟨fun p ↦ ⟨p.1, (hproj_le_iff p.1).mpr (Finset.mem_filter.mp p.2).2⟩,
         fun p ↦ ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hproj_le_iff p.1).mp p.2⟩⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩
    exact h1.symm.trans h2
  have hS₁_eq :
      (∑ x ∈ Fset.filter (fun x : A.subspace (Fin.last ℓ) ↦ (x : V) ∉ A.subspace ⟨ℓ - 1, by omega⟩),
        hammingNorm (schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x))) =
      ∑ L ∈ Finset.univ.filter (fun L : schubertSupport A b α.le_of_dimensionSeq f ↦
        ¬ (L.1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩)), fib L := by
    let P1 := Finset.univ.filter (fun p : SchubertIncidence A b hℓ f ↦
      (p.1.2 : V) ∉ A.subspace ⟨ℓ - 1, by omega⟩)
    have h1 : P1.card =
        ∑ x ∈ Fset.filter
            (fun x : A.subspace (Fin.last ℓ) ↦ (x : V) ∉ A.subspace ⟨ℓ - 1, by omega⟩),
          hammingNorm (schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x)) := by
      have hmap : P1.card = ∑ x ∈ Fset.filter (fun x : A.subspace (Fin.last ℓ) ↦
          (x : V) ∉ A.subspace ⟨ℓ - 1, by omega⟩), (P1.filter (fun p ↦ (π₂ p).1 = x)).card :=
        Finset.card_eq_sum_card_fiberwise fun p hp ↦
          Finset.mem_filter.mpr ⟨(π₂ p).2, (Finset.mem_filter.mp hp).2⟩
      rw [hmap]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hx' := (Finset.mem_filter.mp hx).1
      rw [← hfiber_F ⟨x, hx'⟩, ← Fintype.card_coe]
      refine Fintype.card_congr
        ⟨fun p ↦ ⟨p.1, Subtype.ext (Finset.mem_filter.mp p.2).2⟩,
         fun p ↦ ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
           by rw [congrArg (fun z : Fset ↦ (z.1 : V)) p.2]; exact (Finset.mem_filter.mp hx).2⟩,
           congrArg Subtype.val p.2⟩⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩
    have h2 : P1.card =
        ∑ L ∈ Finset.univ.filter (fun L : schubertSupport A b α.le_of_dimensionSeq f ↦
          ¬ (L.1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩)), fib L := by
      have hmap : P1.card = ∑ L ∈ Finset.univ.filter (fun L : schubertSupport A b
          α.le_of_dimensionSeq f ↦ ¬ (L.1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩)),
          (P1.filter (fun p ↦ schubertIncidenceProj A b hℓ f p = L)).card :=
        Finset.card_eq_sum_card_fiberwise fun p hp ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            mt (hproj_le_iff p).mp (Finset.mem_filter.mp hp).2⟩
      rw [hmap]
      refine Finset.sum_congr rfl fun L hL ↦ ?_
      dsimp [fib]; rw [← Fintype.card_coe]
      refine Fintype.card_congr
        ⟨fun p ↦ ⟨p.1, (Finset.mem_filter.mp p.2).2⟩,
         fun p ↦ ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
           mt (hproj_le_iff p.1).mpr (by rw [p.2]; exact (Finset.mem_filter.mp hL).2)⟩, p.2⟩⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩
    exact h1.symm.trans h2
  have hW1_eq :
      (∑ L ∈ Finset.univ.filter (fun L : schubertSupport A b α.le_of_dimensionSeq f ↦
          ¬ (L.1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩)), fib L) =
        Nat.card {L : schubertSupport A b α.le_of_dimensionSeq f //
          ¬ (L.1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩)} * (q ^ ℓ * (q - 1)) := by
    have hterm : ∀ L ∈ Finset.univ.filter (fun L : schubertSupport A b α.le_of_dimensionSeq f ↦
        ¬ (L.1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩)), fib L = q ^ ℓ * (q - 1) := by
      intro L hL
      dsimp [fib]; rw [← Nat.card_eq_fintype_card]
      exact card_fiber_schubertIncidenceProj_of_not_le hℓ_pos A b hℓ f L
        (Finset.mem_filter.mp hL).2
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  have hwt_split :
      hammingNorm (schubertEval A b α.le_of_dimensionSeq f) =
        Nat.card {L : schubertSupport A b α.le_of_dimensionSeq f //
          ¬ (L.1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩)} +
        Nat.card {L : schubertSupport A b α.le_of_dimensionSeq f //
          L.1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩} := by
    have hcard_supp : hammingNorm (schubertEval A b α.le_of_dimensionSeq f) =
        Fintype.card (schubertSupport A b α.le_of_dimensionSeq f) := by
      rw [hammingNorm, Finset.filter_congr_decidable]
      refine Finset.card_bij'
        (fun L hL ↦ ⟨L.1, (mem_schubertSupport_iff A b _ f L.1).mpr
          ⟨L.2, by have h1 := (Finset.mem_filter.mp hL).2; rwa [schubertEval_apply] at h1⟩⟩)
        (fun L _ ↦ ⟨L.1, ((mem_schubertSupport_iff A b _ f L.1).mp L.2).1⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun L _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by rw [schubertEval_apply]; exact ((mem_schubertSupport_iff A b _ f L.1).mp L.2).2⟩)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    have hsplit : Fintype.card (schubertSupport A b α.le_of_dimensionSeq f) =
        (Finset.univ.filter (fun L : schubertSupport A b α.le_of_dimensionSeq f ↦
          ¬ (L.1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩))).card +
        (Finset.univ.filter (fun L : schubertSupport A b α.le_of_dimensionSeq f ↦
          L.1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩)).card :=
      (Finset.card_univ (α := schubertSupport A b α.le_of_dimensionSeq f)).symm.trans
        ((Finset.card_filter_add_card_filter_not
          (fun L : schubertSupport A b α.le_of_dimensionSeq f ↦
            L.1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩)).symm.trans (add_comm _ _))
    rw [hcard_supp, hsplit]
    congr 1 <;> rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hS₁' :
      (∑ x ∈ @Finset.filter _
          (fun x : A.subspace (Fin.last ℓ) ↦ (x : V) ∉ A.subspace ⟨ℓ - 1, by omega⟩)
          (Classical.decPred _) Fset,
        hammingNorm (schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x))) =
      ∑ L ∈ Finset.univ.filter (fun L : schubertSupport A b α.le_of_dimensionSeq f ↦
        ¬ (L.1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩)), fib L := by
    convert hS₁_eq
  have hS₂' :
      (∑ x ∈ @Finset.filter _
          (fun x : A.subspace (Fin.last ℓ) ↦ (x : V) ∈ A.subspace ⟨ℓ - 1, by omega⟩)
          (Classical.decPred _) Fset,
        hammingNorm (schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x))) =
      Nat.card {p : SchubertIncidence A b hℓ f //
        (schubertIncidenceProj A b hℓ f p).1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩} := by
    convert hS₂_eq
  exact ⟨hwt_split, hS₁'.trans hW1_eq, hS₂'⟩

/-- **Lemma 2.4 (cleared-denominator form)** (`weight_inequality`, Ghorpade–Singh [Lemma 3.4]):
for $1 \le \ell$ and $f \in \bigwedge^{m - (\ell + 1)} V$, double counting $|Z(\alpha', f)|$ gives
$(q - 1)(q^t - 1) q^\ell \mathrm{wt}(c_f) \ge (q^t - 1) \sum_{x \in F \setminus A_\ell}
\mathrm{wt}(c_{f \wedge x}) + (q - 1) \sum_{x \in F \cap A_\ell} \mathrm{wt}(c_{f \wedge x})$. -/
theorem hammingNorm_schubertEval_ineq [Fintype F] [DecidableEq F]
    [FiniteDimensional F V] {ℓ m : ℕ} (hℓ_pos : 1 ≤ ℓ) {α : DimensionSeq (ℓ + 1) m}
    (A : PartialFlag F V α) (b : Module.Basis (Fin m) F V) (hℓ : ℓ ≤ m)
    (f : ⋀[F]^(m - (ℓ + 1)) V) :
    let q := Fintype.card F
    let t := schubertCodimE A b hℓ f
    let Fset := schubertActiveFinset A b hℓ f
    (q - 1) * (q ^ t - 1) * q ^ ℓ * hammingNorm (schubertEval A b α.le_of_dimensionSeq f) ≥
      (q ^ t - 1) *
        (∑ x ∈ @Finset.filter _
            (fun x : A.subspace (Fin.last ℓ) ↦ (x : V) ∉ A.subspace ⟨ℓ - 1, by omega⟩)
            (Classical.decPred _) Fset,
          hammingNorm (schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x))) +
      (q - 1) *
        (∑ x ∈ @Finset.filter _
            (fun x : A.subspace (Fin.last ℓ) ↦ (x : V) ∈ A.subspace ⟨ℓ - 1, by omega⟩)
            (Classical.decPred _) Fset,
          hammingNorm (schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x))) := by
  classical
  dsimp only
  set q := Fintype.card F
  set t := schubertCodimE A b hℓ f
  obtain ⟨hwt_split, hS₁_eq, hS₂_eq⟩ := schubertEval_doubleCount_split hℓ_pos A b hℓ f
  rw [hwt_split, hS₁_eq, hS₂_eq]
  set θ₁ := Nat.card {L : schubertSupport A b α.le_of_dimensionSeq f //
    ¬ (L.1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩)}
  set θ₂ := Nat.card {L : schubertSupport A b α.le_of_dimensionSeq f //
    L.1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩}
  let W₂ := Finset.univ.filter (fun L : schubertSupport A b α.le_of_dimensionSeq f ↦
    L.1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩)
  let fib := fun L : schubertSupport A b α.le_of_dimensionSeq f ↦
    Nat.card {p : SchubertIncidence A b hℓ f // schubertIncidenceProj A b hℓ f p = L}
  have hS₂_fib :
      Nat.card {p : SchubertIncidence A b hℓ f //
        (schubertIncidenceProj A b hℓ f p).1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩} =
      ∑ L ∈ W₂, fib L := by
    let P2 := Finset.univ.filter (fun p : SchubertIncidence A b hℓ f ↦
      (schubertIncidenceProj A b hℓ f p).1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩)
    have hP2 : Nat.card {p : SchubertIncidence A b hℓ f //
        (schubertIncidenceProj A b hℓ f p).1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩} =
        P2.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hP2, Finset.card_eq_sum_card_fiberwise (f := schubertIncidenceProj A b hℓ f) (t := W₂)
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)]
    refine Finset.sum_congr rfl fun L hL ↦ ?_
    dsimp only [fib]
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    refine Fintype.card_congr
      ⟨fun p ↦ ⟨p.1, (Finset.mem_filter.mp p.2).2⟩,
       fun p ↦ ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
         by rw [p.2]; exact (Finset.mem_filter.mp hL).2⟩, p.2⟩⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hW₂_le : ∑ L ∈ W₂, fib L ≤ θ₂ * (q ^ ℓ * (q ^ t - 1)) := by
    calc ∑ L ∈ W₂, fib L
        ≤ ∑ _ ∈ W₂, (q ^ ℓ * (q ^ t - 1)) :=
          Finset.sum_le_sum fun L hL ↦
            card_fiber_schubertIncidenceProj_le_of_le hℓ_pos A b hℓ f L
              (Finset.mem_filter.mp hL).2
      _ = θ₂ * (q ^ ℓ * (q ^ t - 1)) := by
          rw [Finset.sum_const, smul_eq_mul]
          dsimp only [θ₂, W₂]
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hW₂_mul :
      (q - 1) * Nat.card {p : SchubertIncidence A b hℓ f //
        (schubertIncidenceProj A b hℓ f p).1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩} ≤
      (q - 1) * (q ^ t - 1) * q ^ ℓ * θ₂ := by
    calc (q - 1) * Nat.card {p : SchubertIncidence A b hℓ f //
          (schubertIncidenceProj A b hℓ f p).1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩}
        = (q - 1) * ∑ L ∈ W₂, fib L := by rw [hS₂_fib]
      _ ≤ (q - 1) * (θ₂ * (q ^ ℓ * (q ^ t - 1))) := Nat.mul_le_mul_left _ hW₂_le
      _ = (q - 1) * (q ^ t - 1) * q ^ ℓ * θ₂ := by ring
  have h1 : (q ^ t - 1) * (θ₁ * (q ^ ℓ * (q - 1))) = (q - 1) * (q ^ t - 1) * q ^ ℓ * θ₁ := by
    ring
  rw [h1, mul_add]
  omega

/-- **Lemma 2.4 (strictness criterion)** (`weight_inequality`, Ghorpade–Singh [Lemma 3.4]):
if the fiber inequality in Lemma 2.3(ii) is strict for some $L \in W_\alpha(f)$ with
$L \subseteq A_\ell$, then the weight inequality in `hammingNorm_schubertEval_ineq` is strict. -/
theorem hammingNorm_schubertEval_ineq_strict [Fintype F] [DecidableEq F]
    [FiniteDimensional F V] {ℓ m : ℕ} (hℓ_pos : 1 ≤ ℓ) {α : DimensionSeq (ℓ + 1) m}
    (A : PartialFlag F V α) (b : Module.Basis (Fin m) F V) (hℓ : ℓ ≤ m)
    {f : ⋀[F]^(m - (ℓ + 1)) V}
    (hstrict : ∃ L : schubertSupport A b α.le_of_dimensionSeq f,
      L.1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩ ∧
        Nat.card {p : SchubertIncidence A b hℓ f // schubertIncidenceProj A b hℓ f p = L} <
          Fintype.card F ^ ℓ * (Fintype.card F ^ schubertCodimE A b hℓ f - 1)) :
    let q := Fintype.card F
    let t := schubertCodimE A b hℓ f
    let Fset := schubertActiveFinset A b hℓ f
    (q - 1) * (q ^ t - 1) * q ^ ℓ * hammingNorm (schubertEval A b α.le_of_dimensionSeq f) >
      (q ^ t - 1) *
        (∑ x ∈ @Finset.filter _
            (fun x : A.subspace (Fin.last ℓ) ↦ (x : V) ∉ A.subspace ⟨ℓ - 1, by omega⟩)
            (Classical.decPred _) Fset,
          hammingNorm (schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x))) +
      (q - 1) *
        (∑ x ∈ @Finset.filter _
            (fun x : A.subspace (Fin.last ℓ) ↦ (x : V) ∈ A.subspace ⟨ℓ - 1, by omega⟩)
            (Classical.decPred _) Fset,
          hammingNorm (schubertEval (partialFlagTruncate A) b hℓ (wedgeTruncate α f x))) := by
  classical
  dsimp only
  set q := Fintype.card F
  set t := schubertCodimE A b hℓ f
  obtain ⟨L, hL_le, hL_lt⟩ := hstrict
  obtain ⟨hwt_split, hS₁_eq, hS₂_eq⟩ := schubertEval_doubleCount_split hℓ_pos A b hℓ f
  rw [hwt_split, hS₁_eq, hS₂_eq]
  set θ₁ := Nat.card {L : schubertSupport A b α.le_of_dimensionSeq f //
    ¬ (L.1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩)}
  set θ₂ := Nat.card {L : schubertSupport A b α.le_of_dimensionSeq f //
    L.1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩}
  let W₂ := Finset.univ.filter (fun L : schubertSupport A b α.le_of_dimensionSeq f ↦
    L.1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩)
  let fib := fun L : schubertSupport A b α.le_of_dimensionSeq f ↦
    Nat.card {p : SchubertIncidence A b hℓ f // schubertIncidenceProj A b hℓ f p = L}
  have hS₂_fib :
      Nat.card {p : SchubertIncidence A b hℓ f //
        (schubertIncidenceProj A b hℓ f p).1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩} =
      ∑ M ∈ W₂, fib M := by
    let P2 := Finset.univ.filter (fun p : SchubertIncidence A b hℓ f ↦
      (schubertIncidenceProj A b hℓ f p).1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩)
    have hP2 : Nat.card {p : SchubertIncidence A b hℓ f //
        (schubertIncidenceProj A b hℓ f p).1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩} =
        P2.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [hP2, Finset.card_eq_sum_card_fiberwise (f := schubertIncidenceProj A b hℓ f) (t := W₂)
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)]
    refine Finset.sum_congr rfl fun M hM ↦ ?_
    dsimp only [fib]
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    refine Fintype.card_congr
      ⟨fun p ↦ ⟨p.1, (Finset.mem_filter.mp p.2).2⟩,
       fun p ↦ ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
         by rw [p.2]; exact (Finset.mem_filter.mp hM).2⟩, p.2⟩⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hW₂_lt : ∑ M ∈ W₂, fib M < θ₂ * (q ^ ℓ * (q ^ t - 1)) := by
    calc ∑ M ∈ W₂, fib M
        < ∑ _ ∈ W₂, (q ^ ℓ * (q ^ t - 1)) :=
          Finset.sum_lt_sum
            (fun M hM ↦ card_fiber_schubertIncidenceProj_le_of_le hℓ_pos A b hℓ f M
              (Finset.mem_filter.mp hM).2)
            ⟨L, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL_le⟩, hL_lt⟩
      _ = θ₂ * (q ^ ℓ * (q ^ t - 1)) := by
          rw [Finset.sum_const, smul_eq_mul]
          dsimp only [θ₂, W₂]
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hq_pos : 0 < q - 1 := by have := Fintype.one_lt_card (α := F); omega
  have hW₂_mul :
      (q - 1) * Nat.card {p : SchubertIncidence A b hℓ f //
        (schubertIncidenceProj A b hℓ f p).1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩} <
      (q - 1) * (q ^ t - 1) * q ^ ℓ * θ₂ := by
    calc (q - 1) * Nat.card {p : SchubertIncidence A b hℓ f //
          (schubertIncidenceProj A b hℓ f p).1.submodule ≤ A.subspace ⟨ℓ - 1, by omega⟩}
        = (q - 1) * ∑ M ∈ W₂, fib M := by rw [hS₂_fib]
      _ < (q - 1) * (θ₂ * (q ^ ℓ * (q ^ t - 1))) := Nat.mul_lt_mul_of_pos_left hW₂_lt hq_pos
      _ = (q - 1) * (q ^ t - 1) * q ^ ℓ * θ₂ := by ring
  have h1 : (q ^ t - 1) * (θ₁ * (q ^ ℓ * (q - 1))) = (q - 1) * (q ^ t - 1) * q ^ ℓ * θ₁ := by
    ring
  rw [h1, mul_add]
  omega

end SectionTwoLemmas

end Papers.arxiv_2609_04916
