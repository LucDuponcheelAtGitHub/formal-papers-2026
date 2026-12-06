module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuval Filmus, "Boolean degree one functions
   on the Grassmann scheme", arXiv:2606.23465, https://arxiv.org/abs/2606.23465. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23465.Defs

import Papers.arxiv_2606_23465.AffineRamsey
import Papers.arxiv_2606_23465.ProjectiveRamsey
import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomialBounds

/-!
# Isolating Coefficient Values for Boolean Degree One Functions on Lines

This module formalizes Section 2 (`exposition.tex:141-292`) of Yuval Filmus,
*Boolean degree one functions on the Grassmann scheme* (`arXiv:2606.23465v2`), proving under
standard Lean axioms that for large $n$ and every Boolean degree one function
$f : J_q(n, 2) \to \mathbb{R}$, either $f$ or $1 - f$ admits a representation
$f = \sum_p c_p x_p$ with all coefficients $c_p \in \{-\frac{q-1}{q}, 0, \frac{1}{q}, 1\}$.

## Main declarations

- `Papers.arxiv_2606_23465.exists_coeff_mem_quantizationSet`:
  for every finite field $F$, there exists a nonempty finite set $C \subset \mathbb{R}$ such
  that for all $n \ge 3$, every Boolean $f : J_q(n, 2) \to \mathbb{R}$ with
  $f = \sum_p c_p x_p$ satisfies $c_p \in C$ for every point $p$.
- `Papers.arxiv_2606_23465.exists_homogeneous_subspace`:
  for $n \ge N_{\mathrm{homo}}(q, m)$ ($m \ge 2$), there exists an $m$-dimensional subspace
  $U \le F^n$ on which $c_p = c_0$ is constant with $c_0 \in \{0, (q + 1)^{-1}\}$.
- `Papers.arxiv_2606_23465.exists_mono_subspace_cosets_units`:
  inductive affine Ramsey extraction over subsets $A \subseteq F^\times$ producing $W \le U$
  ($\dim W = r$) and $u \in U \setminus W$ such that $W + \alpha u + p'$ is $c$-homogeneous with
  value $d(\alpha) \in \{-c_0 / q, (1 - c_0) / q\}$ for all $\alpha \in A$.
- `Papers.arxiv_2606_23465.exists_mono_subspace_cosets_all`:
  extension of homogeneity to $\alpha = 0$ on an $r$-dimensional affine subspace $W + t \subseteq U$
  and to $\langle W, t \rangle + \alpha u + p'$ for all $\alpha \ne 0$.
- `Papers.arxiv_2606_23465.exists_coeff_four_values`:
  for all $n \ge N_{\mathrm{list}}(q)$ and every Boolean degree one $f : J_q(n, 2) \to \mathbb{R}$,
  either $f$ or $1 - f$ has all point weights in $\{-(q - 1)/q, 0, 1/q, 1\}$.

## Source correspondence

Corresponds to `exposition.tex` (`arXiv:2606.23465v2`), Section 2:
- Lemma 2.2 (`exposition.tex:176-178`): `Papers.arxiv_2606_23465.exists_coeff_mem_quantizationSet`.
- Lemma 2.3 (`exposition.tex:206-208`): `Papers.arxiv_2606_23465.exists_homogeneous_subspace`.
- Lemma 2.4 (`exposition.tex:223-227`): `Papers.arxiv_2606_23465.exists_mono_subspace_cosets_units`.
- Lemma 2.5 (`exposition.tex:248-256`): `Papers.arxiv_2606_23465.exists_mono_subspace_cosets_all`.
- Proposition 2.1 (`exposition.tex:146-154`): `Papers.arxiv_2606_23465.exists_coeff_four_values`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_23465

open scoped BigOperators

/-! ### 1. Subspace Dimension Helpers and Line Evaluation -/

section SubspaceAndLineHelpers

private lemma exists_submodule_le_finrank_eq {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] {W : Submodule F V} {t₁ t₂ : ℕ}
    (ht : t₁ ≤ t₂) (hW : Module.finrank F W = t₂) :
    ∃ W' : Submodule F V, W' ≤ W ∧ Module.finrank F W' = t₁ := by
  rcases Nat.eq_zero_or_pos t₁ with rfl | ht₁_pos
  · exact ⟨⊥, bot_le, finrank_bot F V⟩
  · have hfin : FiniteDimensional F W := Module.finite_of_finrank_pos (by omega)
    let b := Module.finBasisOfFinrankEq F W hW
    let x : Fin t₁ → V := fun i ↦ (b (Fin.castLE ht i) : V)
    have hx_mem : ∀ i : Fin t₁, x i ∈ W := fun i ↦ (b (Fin.castLE ht i)).2
    have hx_li : LinearIndependent F x := by
      have hsub : LinearIndependent F (fun i : Fin t₁ ↦ b (Fin.castLE ht i)) :=
        b.linearIndependent.comp (Fin.castLE ht) (Fin.castLE_injective ht)
      exact hsub.map' W.subtype (LinearMap.ker_eq_bot.mpr Subtype.coe_injective)
    refine ⟨Submodule.span F (Set.range x), Submodule.span_le.mpr ?_, ?_⟩
    · rintro _ ⟨i, rfl⟩; exact hx_mem i
    · simpa using finrank_span_eq_card hx_li

private lemma exists_super_submodule_finrank_eq {F : Type*} [Field F] {n : ℕ}
    (hn : 3 ≤ n) (p : GrassmannPoint F n) :
    ∃ A : Submodule F (Fin n → F), p.1 ≤ A ∧ Module.finrank F A = 3 := by
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl p.1
  have hgrass := Submodule.finrank_sup_add_finrank_inf_eq p.1 K
  rw [hK.sup_eq_top, hK.inf_eq_bot, finrank_top, finrank_bot,
    Module.finrank_fin_fun F, p.2] at hgrass
  obtain ⟨K', hK'le, hK'dim⟩ :=
    exists_submodule_le_finrank_eq (by omega : 2 ≤ Module.finrank F K) rfl
  have hdisj : Disjoint p.1 K' := hK.disjoint.mono_right hK'le
  have hinf : p.1 ⊓ K' = ⊥ := disjoint_iff.mp hdisj
  have hdimA := Submodule.finrank_sup_add_finrank_inf_eq p.1 K'
  rw [hinf, finrank_bot, p.2, hK'dim] at hdimA
  exact ⟨p.1 ⊔ K', le_sup_left, by omega⟩

private lemma exists_submodule_and_not_mem_of_lt_finrank {F : Type*} [Field F] {n : ℕ}
    {U : Submodule F (Fin n → F)} {r : ℕ} (hr : r + 1 ≤ Module.finrank F U) :
    ∃ (W : Submodule F (Fin n → F)) (u : Fin n → F),
      W ≤ U ∧ Module.finrank F W = r ∧ u ∈ U ∧ u ∉ W := by
  obtain ⟨U', hU'le, hU'dim⟩ := exists_submodule_le_finrank_eq hr rfl
  have hfin : FiniteDimensional F U' := Module.finite_of_finrank_pos (by omega)
  let b := Module.finBasisOfFinrankEq F U' hU'dim
  let x : Fin r → (Fin n → F) := fun i ↦ (b i.castSucc : Fin n → F)
  let u : Fin n → F := (b (Fin.last r) : Fin n → F)
  have hx_mem : ∀ i : Fin r, x i ∈ U' := fun i ↦ (b i.castSucc).2
  have hx_li : LinearIndependent F x := by
    have hsub : LinearIndependent F (fun i : Fin r ↦ b i.castSucc) :=
      b.linearIndependent.comp Fin.castSucc (Fin.castSucc_injective r)
    exact hsub.map' U'.subtype (LinearMap.ker_eq_bot.mpr Subtype.coe_injective)
  let W : Submodule F (Fin n → F) := Submodule.span F (Set.range x)
  have hWU' : W ≤ U' := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hx_mem i)
  refine ⟨W, u, hWU'.trans hU'le, ?_, hU'le (b (Fin.last r)).2, fun huW ↦ ?_⟩
  · simpa [W] using finrank_span_eq_card hx_li
  · obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp huW
    have haU' : ∑ i : Fin r, a i • b i.castSucc = b (Fin.last r) := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      simpa [x] using ha
    have hcoord := congrArg (fun v : U' ↦ b.repr v (Fin.last r)) haU'
    have hfinsupp_sum : ∀ (s : Finset (Fin r)) (g : Fin r → (Fin (r + 1) →₀ F))
        (k : Fin (r + 1)), (∑ i ∈ s, g i) k = ∑ i ∈ s, g i k := by
      intro s g k
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih => simp [Finset.sum_insert hi]
    rw [map_sum, hfinsupp_sum] at hcoord
    have hzero : ∑ i : Fin r, (b.repr (a i • b i.castSucc)) (Fin.last r) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, b.repr_self]
      have hne : i.castSucc ≠ Fin.last r := by
        intro heq
        have hlt := i.2
        have hval := congrArg Fin.val heq
        simp only [Fin.val_castSucc, Fin.val_last] at hval
        omega
      rw [Finsupp.single_eq_of_ne hne.symm, mul_zero]
    rw [hzero, b.repr_self, Finsupp.single_eq_same] at hcoord
    exact zero_ne_one hcoord

private lemma linearIndependent_pair_of_mem_of_not_mem {F : Type*} [Field F] {n : ℕ}
    {U : Submodule F (Fin n → F)} {a b : Fin n → F}
    (haU : a ∈ U) (ha0 : a ≠ 0) (hbU : b ∉ U) :
    LinearIndependent F ![a, b] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsum : g 0 • a + g 1 • b = 0 := by simpa [Fin.sum_univ_two] using hg
  have hg1 : g 1 = 0 := by
    by_contra hg1_ne
    have hb_eq : b = (-(g 1)⁻¹ * g 0) • a := by
      have h1 : g 1 • b = -(g 0 • a) := eq_neg_of_add_eq_zero_right hsum
      calc b = (g 1)⁻¹ • (g 1 • b) := by rw [smul_smul, inv_mul_cancel₀ hg1_ne, one_smul]
        _ = (g 1)⁻¹ • (-(g 0 • a)) := by rw [h1]
        _ = (-(g 1)⁻¹ * g 0) • a := by
          rw [smul_neg, ← neg_smul, smul_smul, neg_mul]
    exact hbU (hb_eq ▸ U.smul_mem _ haU)
  have hg0 : g 0 = 0 := by
    rw [hg1, zero_smul, add_zero, smul_eq_zero] at hsum
    exact hsum.resolve_right ha0
  intro i
  fin_cases i <;> assumption

private lemma range_pair_eq {α : Type*} (a b : α) : Set.range ![a, b] = {a, b} := by
  ext x
  simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]

private lemma finrank_span_pair {F : Type*} [Field F] {n : ℕ} {a b : Fin n → F}
    (hli : LinearIndependent F ![a, b]) :
    Module.finrank F (Submodule.span F ({a, b} : Set (Fin n → F))) = 2 := by
  rw [← range_pair_eq]
  simpa using finrank_span_eq_card hli

private lemma add_smul_add_ne_zero_of_linearIndependent {F : Type*} [Field F] {n : ℕ}
    {a b : Fin n → F} (hli : LinearIndependent F ![a, b]) (β : F) :
    β • a + b ≠ 0 := by
  intro h0
  have hcoeff := Fintype.linearIndependent_iff.mp hli ![β, 1] (by simpa [Fin.sum_univ_two] using h0)
  exact one_ne_zero (hcoeff 1)

private lemma sum_xPoint_span_pair {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {a b : Fin n → F} (hli : LinearIndependent F ![a, b])
    (ha : a ≠ 0) (hb : ∀ β : F, β • a + b ≠ 0)
    (c : GrassmannPoint F n → ℝ) :
    ∑ p : GrassmannPoint F n,
      c p * xPoint p ⟨Submodule.span F {a, b}, finrank_span_pair hli⟩ =
      c (spanPoint F a ha) + ∑ β : F, c (spanPoint F (β • a + b) (hb β)) := by
  classical
  let L : GrassmannScheme F n 2 := ⟨Submodule.span F {a, b}, finrank_span_pair hli⟩
  let pInf : GrassmannPoint F n := spanPoint F a ha
  let pLine : F → GrassmannPoint F n := fun β ↦ spanPoint F (β • a + b) (hb β)
  have hpInf_le : pInf.1 ≤ L.1 :=
    (Submodule.span_singleton_le_iff_mem a L.1).mpr (Submodule.subset_span (by simp))
  have hpLine_le : ∀ β : F, (pLine β).1 ≤ L.1 := fun β ↦
    (Submodule.span_singleton_le_iff_mem (β • a + b) L.1).mpr
      (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.subset_span (by simp)))
  have hpInf_ne : ∀ β : F, pInf ≠ pLine β := by
    intro β heq
    obtain ⟨t, _, htab⟩ := (spanPoint_eq_iff ha (hb β)).mp heq
    have h0 : (t - β) • a + (-1 : F) • b = 0 := by
      calc (t - β) • a + (-1 : F) • b = t • a - (β • a + b) := by
            rw [sub_smul, neg_one_smul]; abel
        _ = 0 := sub_eq_zero.mpr htab
    have hcoeff := Fintype.linearIndependent_iff.mp hli ![t - β, -1]
      (by simpa [Fin.sum_univ_two] using h0)
    exact neg_ne_zero.mpr one_ne_zero (hcoeff 1)
  have hpLine_inj : Function.Injective pLine := by
    intro β₁ β₂ heq
    obtain ⟨t, _, htab⟩ := (spanPoint_eq_iff (hb β₁) (hb β₂)).mp heq
    have h0 : (t * β₁ - β₂) • a + (t - 1) • b = 0 := by
      have h1 : t • (β₁ • a + b) - (β₂ • a + b) = 0 := sub_eq_zero.mpr htab
      calc (t * β₁ - β₂) • a + (t - 1) • b
          = t • (β₁ • a + b) - (β₂ • a + b) := by
            rw [smul_add, smul_smul, sub_smul, sub_smul, one_smul]; abel
        _ = 0 := h1
    have hcoeff := Fintype.linearIndependent_iff.mp hli ![t * β₁ - β₂, t - 1]
      (by simpa [Fin.sum_univ_two] using h0)
    have ht1 : t = 1 := sub_eq_zero.mp (hcoeff 1)
    have hβ : t * β₁ - β₂ = 0 := hcoeff 0
    rw [ht1, one_mul, sub_eq_zero] at hβ
    exact hβ
  let S : Finset (GrassmannPoint F n) := insert pInf (Finset.univ.image pLine)
  have hmem_S_iff : ∀ p : GrassmannPoint F n, p ∈ S ↔ p.1 ≤ L.1 := by
    intro p
    constructor
    · intro hp
      rcases Finset.mem_insert.mp hp with rfl | hpimg
      · exact hpInf_le
      · obtain ⟨β, _, rfl⟩ := Finset.mem_image.mp hpimg
        exact hpLine_le β
    · intro hpL
      obtain ⟨v, hv, rfl⟩ := exists_rep_point p
      have hv_mem : v ∈ Submodule.span F ({a, b} : Set (Fin n → F)) :=
        (Submodule.span_singleton_le_iff_mem v L.1).mp hpL
      rw [← range_pair_eq] at hv_mem
      obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hv_mem
      have hgv : g 0 • a + g 1 • b = v := by simpa [Fin.sum_univ_two] using hg
      by_cases hg1 : g 1 = 0
      · rw [hg1, zero_smul, add_zero] at hgv
        have hg0 : g 0 ≠ 0 := fun h0 ↦ hv (by rw [← hgv, h0, zero_smul])
        have heq : spanPoint F v hv = pInf :=
          ((spanPoint_eq_iff ha hv).mpr ⟨g 0, hg0, hgv⟩).symm
        exact Finset.mem_insert.mpr (Or.inl heq)
      · let β : F := (g 1)⁻¹ * g 0
        have hβv : g 1 • (β • a + b) = v := by
          calc g 1 • (β • a + b) = (g 1 * ((g 1)⁻¹ * g 0)) • a + g 1 • b := by
                rw [smul_add, smul_smul]
            _ = g 0 • a + g 1 • b := by rw [mul_inv_cancel_left₀ hg1]
            _ = v := hgv
        have heq : spanPoint F v hv = pLine β :=
          ((spanPoint_eq_iff (hb β) hv).mpr ⟨g 1, hg1, hβv⟩).symm
        exact Finset.mem_insert.mpr
          (Or.inr (Finset.mem_image.mpr ⟨β, Finset.mem_univ β, heq.symm⟩))
  have hsplit : ∑ p : GrassmannPoint F n, c p * xPoint p L =
      ∑ p ∈ S, c p * xPoint p L := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    intro p _ hpS
    have hnot : ¬ p.1 ≤ L.1 := fun hle ↦ hpS ((hmem_S_iff p).mpr hle)
    rw [xPoint_of_not_le hnot, mul_zero]
  rw [hsplit]
  have hpInf_not_img : pInf ∉ Finset.univ.image pLine := by
    intro hmem
    obtain ⟨β, _, hβ⟩ := Finset.mem_image.mp hmem
    exact hpInf_ne β hβ.symm
  rw [Finset.sum_insert hpInf_not_img, Finset.sum_image (fun β₁ _ β₂ _ h ↦ hpLine_inj h)]
  rw [xPoint_of_le hpInf_le, mul_one]
  congr 1
  exact Finset.sum_congr rfl fun β _ ↦ by rw [xPoint_of_le (hpLine_le β), mul_one]

end SubspaceAndLineHelpers

/-! ### 2. Quantization of Point Coefficients -/

section Quantization

private noncomputable def pointSpanMap (F : Type*) [Field F] [Fintype F] (n k : ℕ) :
    (GrassmannPoint F n → ℝ) →ₗ[ℝ] (GrassmannScheme F n k → ℝ) where
  toFun d U := ∑ p : GrassmannPoint F n, d p * xPoint p U
  map_add' d₁ d₂ := by
    ext U
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' a d := by
    ext U
    simp [mul_assoc, Finset.mul_sum]

private lemma isDegreeOne_grassmannScheme_three_two (F : Type*) [Field F] [Fintype F]
    (g : GrassmannScheme F 3 2 → ℝ) :
    IsDegreeOne g := by
  let h : GrassmannScheme F 3 (3 - 2) → ℝ := dualFun (by omega : 2 ≤ 3) g
  have hh_deg : IsDegreeOne h := by
    refine ⟨fun p : GrassmannPoint F 3 ↦ h p, fun U : GrassmannScheme F 3 (3 - 2) ↦ ?_⟩
    symm
    rw [Finset.sum_eq_single (U : GrassmannPoint F 3)]
    · simp
    · intro p _ hpU
      have hnot : ¬ p.1 ≤ U.1 := fun hle ↦
        hpU (Subtype.ext (Submodule.eq_of_le_of_finrank_eq hle (p.2.trans U.2.symm)))
      rw [xPoint_of_not_le hnot, mul_zero]
    · intro hU
      exact absurd (Finset.mem_univ (U : GrassmannPoint F 3)) hU
  have hdual_deg : IsDegreeOne (dualFun (Nat.sub_le 3 2) h) :=
    hh_deg.dualFun (by omega : (3 - 2) + 1 ≤ 3)
  have heq : dualFun (Nat.sub_le 3 2) h = g := by
    ext W
    have hd := dualFun_dualFun (by omega : 2 ≤ 3) g W
    dsimp only [h]
    rw [hd]
  rwa [heq] at hdual_deg

private lemma bijective_pointSpanMap_three_two (F : Type*) [Field F] [Fintype F] :
    Function.Bijective (pointSpanMap F 3 2) := by
  have hsurj : Function.Surjective (pointSpanMap F 3 2) := by
    intro g
    obtain ⟨d, hd⟩ := isDegreeOne_grassmannScheme_three_two F g
    exact ⟨d, funext fun U ↦ (hd U).symm⟩
  have hcard : Fintype.card (GrassmannPoint F 3) = Fintype.card (GrassmannScheme F 3 2) := by
    rw [Grassmann.card_slice, Grassmann.card_slice, Module.finrank_fin_fun F]
    have hsymm := qBinom_symm (Nat.card F) (by omega : 1 ≤ 3)
    simpa using hsymm.symm
  have hfinrank : Module.finrank ℝ (GrassmannPoint F 3 → ℝ) =
      Module.finrank ℝ (GrassmannScheme F 3 2 → ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card ℝ, Module.finrank_fintype_fun_eq_card ℝ, hcard]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank).mpr hsurj, hsurj⟩

/-- **Coefficient quantization**: for every finite field $F$, there
exists a nonempty finite set $C \subset \mathbb{R}$ depending only on $F$ such that for all
$n \ge 3$, every Boolean function $f : J_q(n, 2) \to \mathbb{R}$ with
$f(U) = \sum_p c_p x_p(U)$ satisfies $c_p \in C$ for all points $p$. -/
theorem exists_coeff_mem_quantizationSet (F : Type*) [Field F] [Finite F] :
    ∃ C : Finset ℝ, C.Nonempty ∧
      ∀ n ≥ 3, ∀ f : GrassmannScheme F n 2 → ℝ, IsBoolean f →
        ∀ c : GrassmannPoint F n → ℝ,
          (∀ U, f U = ∑ p : GrassmannPoint F n, c p * xPoint p U) →
          ∀ p : GrassmannPoint F n, c p ∈ C := by
  have : Fintype F := Fintype.ofFinite F
  let Φ : (GrassmannPoint F 3 → ℝ) ≃ₗ[ℝ] (GrassmannScheme F 3 2 → ℝ) :=
    LinearEquiv.ofBijective (pointSpanMap F 3 2) (bijective_pointSpanMap_three_two F)
  let boolFun3 : (GrassmannScheme F 3 2 → Fin 2) → (GrassmannScheme F 3 2 → ℝ) :=
    fun b U ↦ ((b U : ℕ) : ℝ)
  let C : Finset ℝ :=
    insert 0 (Finset.univ.biUnion fun b : GrassmannScheme F 3 2 → Fin 2 ↦
      Finset.univ.image fun q : GrassmannPoint F 3 ↦ Φ.symm (boolFun3 b) q)
  refine ⟨C, ⟨0, Finset.mem_insert_self 0 _⟩, fun n hn f hf c hc p ↦ ?_⟩
  obtain ⟨A, hpA, hAdim⟩ := exists_super_submodule_finrank_eq hn p
  let e : A ≃ₗ[F] (Fin 3 → F) :=
    LinearEquiv.ofFinrankEq A (Fin 3 → F) (hAdim.trans (Module.finrank_fin_fun F).symm)
  let fA : GrassmannScheme F 3 2 → ℝ :=
    fun U ↦ restrictToSubspace A f ((subspaceSliceEquiv e 2).symm U)
  have hfA_bool : IsBoolean fA := isBoolean_restrictToSubspace e hf
  let b : GrassmannScheme F 3 2 → Fin 2 := fun U ↦ if fA U = 1 then 1 else 0
  have hb_eq : boolFun3 b = fA := by
    ext U
    rcases hfA_bool U with h0 | h1
    · simp [boolFun3, b, h0]
    · simp [boolFun3, b, h1]
  let dA : GrassmannPoint F 3 → ℝ :=
    fun q ↦ c (embedSlice ((subspaceSliceEquiv e 1).symm q))
  have hdA_eq : pointSpanMap F 3 2 dA = boolFun3 b := by
    ext U
    rw [hb_eq]
    exact (restrictToSubspace_eq_sum e hc U).symm
  have hdA_symm : dA = Φ.symm (boolFun3 b) := by
    apply Φ.injective
    simpa [Φ] using hdA_eq
  let pA : SubspaceGrassmann F A 1 :=
    ⟨p.1.comap A.subtype, (Submodule.comapSubtypeEquivOfLe hpA).finrank_eq.trans p.2⟩
  let q₀ : GrassmannPoint F 3 := subspaceSliceEquiv e 1 pA
  have hq₀_eq : embedSlice ((subspaceSliceEquiv e 1).symm q₀) = p := by
    change embedSlice ((subspaceSliceEquiv e 1).symm (subspaceSliceEquiv e 1 pA)) = p
    rw [(subspaceSliceEquiv e 1).symm_apply_apply pA]
    apply Subtype.ext
    rw [embedSlice_submodule]
    exact (Submodule.map_comap_subtype A p.1).trans (inf_eq_right.mpr hpA)
  have hcp_eq : c p = Φ.symm (boolFun3 b) q₀ := by
    rw [← hq₀_eq]
    exact congrFun hdA_symm q₀
  rw [hcp_eq]
  refine Finset.mem_insert.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, ?_⟩))
  exact Finset.mem_image.mpr ⟨q₀, Finset.mem_univ q₀, rfl⟩

end Quantization

/-! ### 3. Homogeneous Reference Subspace -/

section HomogeneousSubspace

private lemma qBinom_two_one_real (F : Type*) [Fintype F] :
    (qBinom (Fintype.card F) 2 1 : ℝ) = (Fintype.card F : ℝ) + 1 := by
  rw [qBinom_one_right, Finset.sum_range_succ, Finset.sum_range_one]
  simp [add_comm]

/-- **Homogeneous reference subspace**: for every finite field $F$ and
$m \ge 2$, there exists $N_{\mathrm{homo}}(F, m)$ such that for all $n \ge N_{\mathrm{homo}}(F, m)$
and every Boolean $f : J_q(n, 2) \to \mathbb{R}$ with $f(U) = \sum_p c_p x_p(U)$, there exist an
$m$-dimensional subspace $U \le F^n$ and $c_0 \in \{0, (q + 1)^{-1}\}$ such that $c_p = c_0$ for
all $p \le U$. -/
theorem exists_homogeneous_subspace (F : Type*) [Field F] [Fintype F] (m : ℕ) (hm : 2 ≤ m) :
    ∃ N_homo : ℕ, ∀ n ≥ N_homo,
      ∀ f : GrassmannScheme F n 2 → ℝ, IsBoolean f →
        ∀ c : GrassmannPoint F n → ℝ,
          (∀ U, f U = ∑ p : GrassmannPoint F n, c p * xPoint p U) →
          ∃ (U : Submodule F (Fin n → F)) (c₀ : ℝ),
            Module.finrank F U = m ∧
            (c₀ = 0 ∨ c₀ = ((Fintype.card F : ℝ) + 1)⁻¹) ∧
            ∀ p : GrassmannPoint F n, p.1 ≤ U → c p = c₀ := by
  obtain ⟨C, hC_ne, hC⟩ := exists_coeff_mem_quantizationSet F
  let κ := {x : ℝ // x ∈ C}
  have : Nonempty κ := ⟨⟨hC_ne.choose, hC_ne.choose_spec⟩⟩
  obtain ⟨N_ram, hN_ram⟩ := exists_mono_projective_subspace_grassmann F κ m
  refine ⟨max N_ram 3, fun n hn f hf c hc ↦ ?_⟩
  have hn3 : 3 ≤ n := le_trans (le_max_right N_ram 3) hn
  have hn_ram : N_ram ≤ n := le_trans (le_max_left N_ram 3) hn
  let col : GrassmannPoint F n → κ := fun p ↦ ⟨c p, hC n hn3 f hf c hc p⟩
  obtain ⟨i, U, hU_dim, hU_mono⟩ := hN_ram n hn_ram col
  refine ⟨U, i.1, hU_dim, ?_, fun p hpU ↦ ?_⟩
  · obtain ⟨ℓ, hℓU, hℓ_dim⟩ := exists_submodule_le_finrank_eq hm hU_dim
    let L : GrassmannScheme F n 2 := ⟨ℓ, hℓ_dim⟩
    have hconst : ∀ p : GrassmannPoint F n, p.1 ≤ U → c p = i.1 := fun p hp ↦
      congrArg Subtype.val (hU_mono p hp)
    have hfL : f L = i.1 * ((Fintype.card F : ℝ) + 1) := by
      rw [hc L]
      have hsum : ∑ p : GrassmannPoint F n, c p * xPoint p L =
          ∑ p : GrassmannPoint F n, i.1 * xPoint p L := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        by_cases hpℓ : p.1 ≤ ℓ
        · rw [hconst p (hpℓ.trans hℓU)]
        · rw [xPoint_of_not_le hpℓ, mul_zero, mul_zero]
      rw [hsum, ← Finset.mul_sum, sum_xPoint_eq_qBinom L, qBinom_two_one_real F]
    have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) + 1 := by positivity
    rcases hf L with h0 | h1
    · left
      rw [h0] at hfL
      exact (mul_eq_zero.mp hfL.symm).resolve_right hq_pos.ne'
    · right
      rw [h1] at hfL
      exact eq_inv_of_mul_eq_one_left hfL.symm
  · exact congrArg Subtype.val (hU_mono p hpU)

end HomogeneousSubspace

/-! ### 4. Affine Ramsey Extraction over Cosets -/

section AffineCosetRamsey

private lemma add_mem_not_mem_ne_zero {F : Type*} [Field F] {n : ℕ}
    {U : Submodule F (Fin n → F)} {u p' : Fin n → F} (hu : u ∈ U) (hp' : p' ∉ U) :
    u + p' ≠ 0 := by
  intro h0
  have hp'_eq : p' = -u := eq_neg_of_add_eq_zero_right h0
  exact hp' (hp'_eq ▸ U.neg_mem hu)

private lemma add_mem_not_mem_not_mem {F : Type*} [Field F] {n : ℕ}
    {U : Submodule F (Fin n → F)} {u p' : Fin n → F} (hu : u ∈ U) (hp' : p' ∉ U) :
    u + p' ∉ U := by
  intro hmem
  have hp'_eq : p' = (u + p') - u := by abel
  exact hp' (hp'_eq ▸ U.sub_mem hmem hu)

/-- **Affine Ramsey induction over units**: for every finite field
$F$, $r \ge 1$, and finite set $A \subseteq F^\times$, there exists $N_{\mathrm{ramsey}}$ such that
whenever $\dim U \ge N_{\mathrm{ramsey}}$, $c_p = c_0$ on $U$ with $c_0 \in \{0, (q+1)^{-1}\}$,
and $p' \notin U$, there exist an $r$-dimensional subspace $W \le U$, $u \in U \setminus W$, and
$d : F^\times \to \mathbb{R}$ with $d(\alpha) \in \{-c_0 / q, (1 - c_0) / q\}$ such that
$c_{\langle w + \alpha u + p' \rangle} = d(\alpha)$ for all $\alpha \in A$ and $w \in W$. -/
theorem exists_mono_subspace_cosets_units (F : Type*) [Field F] [Fintype F]
    {r : ℕ} (hr : 1 ≤ r) (Α : Finset Fˣ) :
    ∃ N_ramsey : ℕ, ∀ {n : ℕ} {f : GrassmannScheme F n 2 → ℝ},
      IsBoolean f → ∀ {c : GrassmannPoint F n → ℝ},
        (∀ L, f L = ∑ p : GrassmannPoint F n, c p * xPoint p L) →
        ∀ {U : Submodule F (Fin n → F)}, N_ramsey ≤ Module.finrank F U →
          ∀ {c₀ : ℝ}, (c₀ = 0 ∨ c₀ = ((Fintype.card F : ℝ) + 1)⁻¹) →
            (∀ p : GrassmannPoint F n, p.1 ≤ U → c p = c₀) →
            ∀ {p' : Fin n → F}, p' ∉ U →
              ∃ (W : Submodule F (Fin n → F)) (u : Fin n → F) (d : Fˣ → ℝ),
                W ≤ U ∧ Module.finrank F W = r ∧ u ∈ U ∧ u ∉ W ∧
                (∀ α ∈ Α, d α = -c₀ / Fintype.card F ∨ d α = (1 - c₀) / Fintype.card F) ∧
                ∀ α ∈ Α, ∀ w ∈ W, ∀ hne : w + (α : F) • u + p' ≠ 0,
                  c (spanPoint F (w + (α : F) • u + p') hne) = d α := by
  classical
  induction Α using Finset.induction_on generalizing r with
  | empty =>
    refine ⟨max (r + 1) 3, fun {n f} _ {c} _ {U} hU {c₀} _ _ {p'} _ ↦ ?_⟩
    obtain ⟨W, u, hWU, hWdim, huU, huW⟩ :=
      exists_submodule_and_not_mem_of_lt_finrank (le_trans (le_max_left (r + 1) 3) hU)
    exact ⟨W, u, fun _ ↦ 0, hWU, hWdim, huU, huW, by simp, by simp⟩
  | insert α₀ Α' hα₀_not_mem ih =>
    obtain ⟨C, hC_ne, hC⟩ := exists_coeff_mem_quantizationSet F
    let κ := {x : ℝ // x ∈ C}
    have : Nonempty κ := ⟨⟨hC_ne.choose, hC_ne.choose_spec⟩⟩
    obtain ⟨N_aff, hN_aff⟩ := exists_mono_affine_subspace_submodule F κ r
    let r_hat := max N_aff 1
    obtain ⟨N_ih, hN_ih⟩ := ih (by omega : 1 ≤ r_hat)
    refine ⟨max N_ih 3, fun {n f} hf {c} hc {U} hU {c₀} hc₀ hU_const {p'} hp' ↦ ?_⟩
    have hn3 : 3 ≤ n := by
      have hle := (Submodule.finrank_le U).trans_eq (Module.finrank_fin_fun F)
      have h3 := le_trans (le_max_right N_ih 3) hU
      omega
    obtain ⟨W_hat, u_hat, d', hW_hat_U, hW_hat_dim, hu_hat_U, hu_hat_not_W, hd'_vals, hd'_mono⟩ :=
      hN_ih hf hc (le_trans (le_max_left N_ih 3) hU) hc₀ hU_const hp'
    have hfin_W_hat : FiniteDimensional F W_hat := Module.finite_of_finrank_pos (by omega)
    have hne_hat : ∀ w_hat : W_hat, (w_hat : Fin n → F) + (α₀ : F) • u_hat + p' ≠ 0 := by
      intro w_hat
      have hmemU : (w_hat : Fin n → F) + (α₀ : F) • u_hat ∈ U :=
        U.add_mem (hW_hat_U w_hat.2) (U.smul_mem _ hu_hat_U)
      exact add_mem_not_mem_ne_zero hmemU hp'
    let col : W_hat → κ := fun w_hat ↦
      ⟨c (spanPoint F ((w_hat : Fin n → F) + (α₀ : F) • u_hat + p') (hne_hat w_hat)),
        hC n hn3 f hf c hc _⟩
    obtain ⟨col₀, z_sub, W_sub, hW_sub_dim, hW_sub_mono⟩ :=
      hN_aff (hW_hat_dim.symm ▸ le_max_left N_aff 1) col
    let W : Submodule F (Fin n → F) := W_sub.map W_hat.subtype
    let z : Fin n → F := (z_sub : Fin n → F)
    have hWW_hat : W ≤ W_hat := Submodule.map_subtype_le W_hat W_sub
    have hWU : W ≤ U := hWW_hat.trans hW_hat_U
    have hWdim : Module.finrank F W = r :=
      (Submodule.finrank_map_subtype_eq W_hat W_sub).trans hW_sub_dim
    let u : Fin n → F := ((α₀⁻¹ : Fˣ) : F) • z + u_hat
    have huU : u ∈ U := U.add_mem (U.smul_mem _ (hW_hat_U z_sub.2)) hu_hat_U
    have huW : u ∉ W := by
      intro hu_in_W
      have hu_in_What : u ∈ W_hat := hWW_hat hu_in_W
      have hsub : u - ((α₀⁻¹ : Fˣ) : F) • z = u_hat := by simp [u]
      exact hu_hat_not_W (hsub ▸ W_hat.sub_mem hu_in_What (W_hat.smul_mem _ z_sub.2))
    let d : Fˣ → ℝ := fun α ↦ if α = α₀ then col₀.1 else d' α
    have hd_mono : ∀ α ∈ insert α₀ Α', ∀ w ∈ W, ∀ hne : w + (α : F) • u + p' ≠ 0,
        c (spanPoint F (w + (α : F) • u + p') hne) = d α := by
      intro α hα w hw hne
      rcases Finset.mem_insert.mp hα with rfl | hα'
      · obtain ⟨w_sub, hw_sub, rfl⟩ := Submodule.mem_map.mp hw
        have hvec : (w_sub : Fin n → F) + (α : F) • u + p' =
            ((w_sub + z_sub : W_hat) : Fin n → F) + (α : F) • u_hat + p' := by
          simp only [u, z, Submodule.coe_add, smul_add, smul_smul, Units.mul_inv, one_smul]
          abel
        have hpt : spanPoint F ((w_sub : Fin n → F) + (α : F) • u + p') hne =
            spanPoint F (((w_sub + z_sub : W_hat) : Fin n → F) + (α : F) • u_hat + p')
              (hne_hat (w_sub + z_sub)) :=
          (spanPoint_eq_iff hne (hne_hat (w_sub + z_sub))).mpr ⟨1, one_ne_zero, by simp [hvec]⟩
        have hcol := congrArg Subtype.val (hW_sub_mono w_sub hw_sub)
        simpa [d, col, hpt] using hcol
      · have hne_α : α ≠ α₀ := fun h ↦ hα₀_not_mem (h ▸ hα')
        let w' : Fin n → F := w + (α : F) • ((α₀⁻¹ : Fˣ) : F) • z
        have hw'_What : w' ∈ W_hat :=
          W_hat.add_mem (hWW_hat hw) (W_hat.smul_mem _ (W_hat.smul_mem _ z_sub.2))
        have hvec : w + (α : F) • u + p' = w' + (α : F) • u_hat + p' := by
          simp only [w', u, smul_add]
          abel
        have hne' : w' + (α : F) • u_hat + p' ≠ 0 := hvec ▸ hne
        have hpt : spanPoint F (w + (α : F) • u + p') hne =
            spanPoint F (w' + (α : F) • u_hat + p') hne' :=
          (spanPoint_eq_iff hne hne').mpr ⟨1, one_ne_zero, by simp [hvec]⟩
        simp only [d, ite_eq_right_iff.mpr (fun h ↦ absurd h hne_α), hpt]
        exact hd'_mono α hα' w' hw'_What hne'
    refine ⟨W, u, d, hWU, hWdim, huU, huW, ?_, hd_mono⟩
    intro α hα
    rcases Finset.mem_insert.mp hα with rfl | hα'
    · have hWne : W ≠ ⊥ := fun hb ↦ by rw [hb, finrank_bot] at hWdim; omega
      obtain ⟨w₀, hw₀W, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWne
      let b : Fin n → F := (α : F) • u + p'
      have hb_not_U : b ∉ U := add_mem_not_mem_not_mem (U.smul_mem _ huU) hp'
      have hli : LinearIndependent F ![w₀, b] :=
        linearIndependent_pair_of_mem_of_not_mem (hWU hw₀W) hw₀_ne hb_not_U
      have hb_lin : ∀ β : F, β • w₀ + b ≠ 0 := add_smul_add_ne_zero_of_linearIndependent hli
      let L : GrassmannScheme F n 2 := ⟨Submodule.span F {w₀, b}, finrank_span_pair hli⟩
      have hfL : f L = c₀ + (Fintype.card F : ℝ) * d α := by
        rw [hc L, sum_xPoint_span_pair hli hw₀_ne hb_lin c]
        have hw₀_pt : c (spanPoint F w₀ hw₀_ne) = c₀ :=
          hU_const _ ((Submodule.span_singleton_le_iff_mem w₀ U).mpr (hWU hw₀W))
        have hβ_pt : ∀ β : F, c (spanPoint F (β • w₀ + b) (hb_lin β)) = d α := by
          intro β
          have hvec : β • w₀ + b = (β • w₀) + (α : F) • u + p' := by
            simp only [b]; abel
          have hne_β : (β • w₀) + (α : F) • u + p' ≠ 0 := hvec ▸ hb_lin β
          have hpt : spanPoint F (β • w₀ + b) (hb_lin β) =
              spanPoint F ((β • w₀) + (α : F) • u + p') hne_β :=
            (spanPoint_eq_iff (hb_lin β) hne_β).mpr ⟨1, one_ne_zero, by simp [hvec]⟩
          rw [hpt]
          exact hd_mono α (Finset.mem_insert_self α Α') (β • w₀) (W.smul_mem β hw₀W) hne_β
        simp [hw₀_pt, hβ_pt]
      have hq_ne : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rcases hf L with h0 | h1
      · left
        rw [h0] at hfL
        have hmul : (Fintype.card F : ℝ) * d α = -c₀ := by linarith
        exact eq_div_of_mul_eq hq_ne (by rw [mul_comm]; exact hmul)
      · right
        rw [h1] at hfL
        have hmul : (Fintype.card F : ℝ) * d α = 1 - c₀ := by linarith
        exact eq_div_of_mul_eq hq_ne (by rw [mul_comm]; exact hmul)
    · have hne_α : α ≠ α₀ := fun h ↦ hα₀_not_mem (h ▸ hα')
      simp only [d, ite_eq_right_iff.mpr (fun h ↦ absurd h hne_α)]
      exact hd'_vals α hα'

/-- **Affine Ramsey conclusion across all scalars**: for every
finite field $F$ and $r \ge 1$, there exists $N_{\mathrm{ramseyc}}$ such that whenever
$\dim U \ge N_{\mathrm{ramseyc}}$, $c$ is $c_0$-constant on $U$ with $c_0 \in \{0, (q+1)^{-1}\}$,
and $p' \notin U$, there exist an $r$-dimensional subspace $W \le U$, $t \in U$,
$u \in U \setminus (W \sqcup \langle t \rangle)$, and $d : F \to \mathbb{R}$ with
$d(\alpha) \in \{-c_0 / q, (1 - c_0) / q\}$ such that $W + t + p'$ is $d(0)$-homogeneous and
$\langle W, t \rangle + \alpha u + p'$ is $d(\alpha)$-homogeneous for all $\alpha \ne 0$. -/
theorem exists_mono_subspace_cosets_all (F : Type*) [Field F] [Fintype F]
    {r : ℕ} (hr : 1 ≤ r) :
    ∃ N_ramseyc : ℕ, ∀ {n : ℕ} {f : GrassmannScheme F n 2 → ℝ},
      IsBoolean f → ∀ {c : GrassmannPoint F n → ℝ},
        (∀ L, f L = ∑ p : GrassmannPoint F n, c p * xPoint p L) →
        ∀ {U : Submodule F (Fin n → F)}, N_ramseyc ≤ Module.finrank F U →
          ∀ {c₀ : ℝ}, (c₀ = 0 ∨ c₀ = ((Fintype.card F : ℝ) + 1)⁻¹) →
            (∀ p : GrassmannPoint F n, p.1 ≤ U → c p = c₀) →
            ∀ {p' : Fin n → F}, p' ∉ U →
              ∃ (W : Submodule F (Fin n → F)) (t u : Fin n → F) (d : F → ℝ),
                W ≤ U ∧ Module.finrank F W = r ∧ t ∈ U ∧ u ∈ U ∧
                u ∉ W ⊔ Submodule.span F {t} ∧
                (∀ α : F, d α = -c₀ / Fintype.card F ∨ d α = (1 - c₀) / Fintype.card F) ∧
                (∀ w ∈ W, ∀ hne : w + t + p' ≠ 0,
                  c (spanPoint F (w + t + p') hne) = d 0) ∧
                ∀ α : F, α ≠ 0 → ∀ z ∈ W ⊔ Submodule.span F {t},
                  ∀ hne : z + α • u + p' ≠ 0,
                  c (spanPoint F (z + α • u + p') hne) = d α := by
  classical
  obtain ⟨C, hC_ne, hC⟩ := exists_coeff_mem_quantizationSet F
  let κ := {x : ℝ // x ∈ C}
  have : Nonempty κ := ⟨⟨hC_ne.choose, hC_ne.choose_spec⟩⟩
  obtain ⟨N_aff, hN_aff⟩ := exists_mono_affine_subspace_submodule F κ r
  let r_hat := max N_aff 1
  obtain ⟨N_units, hN_units⟩ :=
    exists_mono_subspace_cosets_units F (by omega : 1 ≤ r_hat) (Finset.univ : Finset Fˣ)
  refine ⟨max N_units 3, fun {n f} hf {c} hc {U} hU {c₀} hc₀ hU_const {p'} hp' ↦ ?_⟩
  have hn3 : 3 ≤ n := by
    have hle := (Submodule.finrank_le U).trans_eq (Module.finrank_fin_fun F)
    have h3 := le_trans (le_max_right N_units 3) hU
    omega
  obtain ⟨W_hat, u, d_units, hW_hat_U, hW_hat_dim, huU, hu_not_W_hat,
      hd_units_vals, hd_units_mono⟩ :=
    hN_units hf hc (le_trans (le_max_left N_units 3) hU) hc₀ hU_const hp'
  have hfin_W_hat : FiniteDimensional F W_hat := Module.finite_of_finrank_pos (by omega)
  have hne_hat : ∀ w_hat : W_hat, (w_hat : Fin n → F) + p' ≠ 0 :=
    fun w_hat ↦ add_mem_not_mem_ne_zero (hW_hat_U w_hat.2) hp'
  let col : W_hat → κ := fun w_hat ↦
    ⟨c (spanPoint F ((w_hat : Fin n → F) + p') (hne_hat w_hat)), hC n hn3 f hf c hc _⟩
  obtain ⟨col₀, t_sub, W_sub, hW_sub_dim, hW_sub_mono⟩ :=
    hN_aff (hW_hat_dim.symm ▸ le_max_left N_aff 1) col
  let W : Submodule F (Fin n → F) := W_sub.map W_hat.subtype
  let t : Fin n → F := (t_sub : Fin n → F)
  have hWW_hat : W ≤ W_hat := Submodule.map_subtype_le W_hat W_sub
  have hWU : W ≤ U := hWW_hat.trans hW_hat_U
  have ht_What : t ∈ W_hat := t_sub.2
  have htU : t ∈ U := hW_hat_U ht_What
  have hWdim : Module.finrank F W = r :=
    (Submodule.finrank_map_subtype_eq W_hat W_sub).trans hW_sub_dim
  have hWt_le_What : W ⊔ Submodule.span F {t} ≤ W_hat :=
    sup_le hWW_hat ((Submodule.span_singleton_le_iff_mem t W_hat).mpr ht_What)
  have hu_not_Wt : u ∉ W ⊔ Submodule.span F {t} := fun hu_in ↦ hu_not_W_hat (hWt_le_What hu_in)
  let d : F → ℝ := fun α ↦ if hα : α = 0 then col₀.1 else d_units (Units.mk0 α hα)
  have hd0_mono : ∀ w ∈ W, ∀ hne : w + t + p' ≠ 0,
      c (spanPoint F (w + t + p') hne) = d 0 := by
    intro w hw hne
    obtain ⟨w_sub, hw_sub, rfl⟩ := Submodule.mem_map.mp hw
    have hvec : (w_sub : Fin n → F) + t + p' = ((w_sub + t_sub : W_hat) : Fin n → F) + p' := by
      simp [t]
    have hpt : spanPoint F ((w_sub : Fin n → F) + t + p') hne =
        spanPoint F (((w_sub + t_sub : W_hat) : Fin n → F) + p') (hne_hat (w_sub + t_sub)) :=
      (spanPoint_eq_iff hne (hne_hat (w_sub + t_sub))).mpr ⟨1, one_ne_zero, by simp [hvec]⟩
    have hcol := congrArg Subtype.val (hW_sub_mono w_sub hw_sub)
    simpa [d, col, hpt] using hcol
  have hd_nonzero_mono : ∀ α : F, α ≠ 0 → ∀ z ∈ W ⊔ Submodule.span F {t},
      ∀ hne : z + α • u + p' ≠ 0,
      c (spanPoint F (z + α • u + p') hne) = d α := by
    intro α hα z hz hne
    dsimp only [d]
    split_ifs
    · contradiction
    · exact hd_units_mono (Units.mk0 α hα) (Finset.mem_univ _) z (hWt_le_What hz) hne
  refine ⟨W, t, u, d, hWU, hWdim, htU, huU, hu_not_Wt, ?_, hd0_mono, hd_nonzero_mono⟩
  intro α
  by_cases hα : α = 0
  · subst hα
    have hWne : W ≠ ⊥ := fun hb ↦ by rw [hb, finrank_bot] at hWdim; omega
    obtain ⟨s, hsW, hs_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hWne
    let b : Fin n → F := t + p'
    have hb_not_U : b ∉ U := add_mem_not_mem_not_mem htU hp'
    have hli : LinearIndependent F ![s, b] :=
      linearIndependent_pair_of_mem_of_not_mem (hWU hsW) hs_ne hb_not_U
    have hb_lin : ∀ β : F, β • s + b ≠ 0 := add_smul_add_ne_zero_of_linearIndependent hli
    let L : GrassmannScheme F n 2 := ⟨Submodule.span F {s, b}, finrank_span_pair hli⟩
    have hfL : f L = c₀ + (Fintype.card F : ℝ) * d 0 := by
      rw [hc L, sum_xPoint_span_pair hli hs_ne hb_lin c]
      have hs_pt : c (spanPoint F s hs_ne) = c₀ :=
        hU_const _ ((Submodule.span_singleton_le_iff_mem s U).mpr (hWU hsW))
      have hβ_pt : ∀ β : F, c (spanPoint F (β • s + b) (hb_lin β)) = d 0 := by
        intro β
        have hvec : β • s + b = (β • s) + t + p' := by simp only [b]; abel
        have hne_β : (β • s) + t + p' ≠ 0 := hvec ▸ hb_lin β
        have hpt : spanPoint F (β • s + b) (hb_lin β) =
            spanPoint F ((β • s) + t + p') hne_β :=
          (spanPoint_eq_iff (hb_lin β) hne_β).mpr ⟨1, one_ne_zero, by simp [hvec]⟩
        rw [hpt]
        exact hd0_mono (β • s) (W.smul_mem β hsW) hne_β
      simp [hs_pt, hβ_pt]
    have hq_ne : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rcases hf L with h0 | h1
    · left
      rw [h0] at hfL
      have hmul : (Fintype.card F : ℝ) * d 0 = -c₀ := by linarith
      exact eq_div_of_mul_eq hq_ne (by rw [mul_comm]; exact hmul)
    · right
      rw [h1] at hfL
      have hmul : (Fintype.card F : ℝ) * d 0 = 1 - c₀ := by linarith
      exact eq_div_of_mul_eq hq_ne (by rw [mul_comm]; exact hmul)
  · dsimp only [d]
    split_ifs
    exact hd_units_vals (Units.mk0 α hα) (Finset.mem_univ _)

end AffineCosetRamsey

/-! ### 5. Four-Value Coefficient Isolation -/

section FourValues

private lemma exists_coeff_four_values_of_zero (F : Type*) [Field F] [Fintype F]
    {N_ramseyc : ℕ}
    (h_ramseyc : ∀ {n : ℕ} {f : GrassmannScheme F n 2 → ℝ},
      IsBoolean f → ∀ {c : GrassmannPoint F n → ℝ},
        (∀ L, f L = ∑ p : GrassmannPoint F n, c p * xPoint p L) →
        ∀ {U : Submodule F (Fin n → F)}, N_ramseyc ≤ Module.finrank F U →
          ∀ {c₀ : ℝ}, (c₀ = 0 ∨ c₀ = ((Fintype.card F : ℝ) + 1)⁻¹) →
            (∀ p : GrassmannPoint F n, p.1 ≤ U → c p = c₀) →
            ∀ {p' : Fin n → F}, p' ∉ U →
              ∃ (W : Submodule F (Fin n → F)) (t u : Fin n → F) (d : F → ℝ),
                W ≤ U ∧ Module.finrank F W = 1 ∧ t ∈ U ∧ u ∈ U ∧
                u ∉ W ⊔ Submodule.span F {t} ∧
                (∀ α : F, d α = -c₀ / Fintype.card F ∨ d α = (1 - c₀) / Fintype.card F) ∧
                (∀ w ∈ W, ∀ hne : w + t + p' ≠ 0,
                  c (spanPoint F (w + t + p') hne) = d 0) ∧
                ∀ α : F, α ≠ 0 → ∀ z ∈ W ⊔ Submodule.span F {t},
                  ∀ hne : z + α • u + p' ≠ 0,
                  c (spanPoint F (z + α • u + p') hne) = d α)
    {n : ℕ} {f : GrassmannScheme F n 2 → ℝ} (hf : IsBoolean f)
    {c : GrassmannPoint F n → ℝ}
    (hc : ∀ L, f L = ∑ p : GrassmannPoint F n, c p * xPoint p L)
    {U : Submodule F (Fin n → F)} (hU : N_ramseyc ≤ Module.finrank F U)
    (hU_zero : ∀ p : GrassmannPoint F n, p.1 ≤ U → c p = 0) :
    ∀ p : GrassmannPoint F n,
      c p ∈ ({-((Fintype.card F : ℝ) - 1) / Fintype.card F,
        0, (Fintype.card F : ℝ)⁻¹, 1} : Set ℝ) := by
  classical
  intro p
  by_cases hpU : p.1 ≤ U
  · simp [hU_zero p hpU]
  · obtain ⟨p', hp'_ne, rfl⟩ := exists_rep_point p
    have hp'_not_U : p' ∉ U := fun hmem ↦ hpU ((Submodule.span_singleton_le_iff_mem p' U).mpr hmem)
    obtain ⟨W, t, u, d, hWU, _, htU, huU, hu_not_Wt, hd_vals, hd0_mono, hd_nonzero_mono⟩ :=
      h_ramseyc hf hc hU (Or.inl rfl) hU_zero hp'_not_U
    have hu_ne : u ≠ 0 := fun hu0 ↦ hu_not_Wt (hu0 ▸ Submodule.zero_mem _)
    have ht_in_Wt : t ∈ W ⊔ Submodule.span F {t} :=
      Submodule.mem_sup_right (Submodule.mem_span_singleton_self t)
    have htu_ne : t + u ≠ 0 := fun htu0 ↦ by
      have hu_eq : u = -t := eq_neg_of_add_eq_zero_right htu0
      exact hu_not_Wt (hu_eq ▸ (W ⊔ Submodule.span F {t}).neg_mem ht_in_Wt)
    have htu_U : t + u ∈ U := U.add_mem htU huU
    let b₁ : Fin n → F := t + p'
    have hb₁_not_U : b₁ ∉ U := add_mem_not_mem_not_mem htU hp'_not_U
    have hli₁ : LinearIndependent F ![u, b₁] :=
      linearIndependent_pair_of_mem_of_not_mem huU hu_ne hb₁_not_U
    have hb₁_lin : ∀ α : F, α • u + b₁ ≠ 0 := add_smul_add_ne_zero_of_linearIndependent hli₁
    let L₁ : GrassmannScheme F n 2 := ⟨Submodule.span F {u, b₁}, finrank_span_pair hli₁⟩
    have hfL₁ : f L₁ = ∑ α : F, d α := by
      rw [hc L₁, sum_xPoint_span_pair hli₁ hu_ne hb₁_lin c]
      have hu_pt : c (spanPoint F u hu_ne) = 0 :=
        hU_zero _ ((Submodule.span_singleton_le_iff_mem u U).mpr huU)
      rw [hu_pt, zero_add]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      by_cases hα : α = 0
      · rw [hα]
        have hvec : (0 : F) • u + b₁ = (0 : Fin n → F) + t + p' := by simp [b₁]
        have hne₀ : (0 : Fin n → F) + t + p' ≠ 0 := hvec ▸ hb₁_lin 0
        have hpt : spanPoint F ((0 : F) • u + b₁) (hb₁_lin 0) =
            spanPoint F ((0 : Fin n → F) + t + p') hne₀ :=
          (spanPoint_eq_iff (hb₁_lin 0) hne₀).mpr ⟨1, one_ne_zero, by simpa [one_smul] using hvec⟩
        rw [hpt]
        exact hd0_mono 0 W.zero_mem hne₀
      · have hvec : α • u + b₁ = t + α • u + p' := by simp only [b₁]; abel
        have hne_α : t + α • u + p' ≠ 0 := hvec ▸ hb₁_lin α
        have hpt : spanPoint F (α • u + b₁) (hb₁_lin α) =
            spanPoint F (t + α • u + p') hne_α :=
          (spanPoint_eq_iff (hb₁_lin α) hne_α).mpr ⟨1, one_ne_zero, by simp [hvec]⟩
        rw [hpt]
        exact hd_nonzero_mono α hα t ht_in_Wt hne_α
    have hd_binary : ∀ α : F, d α = 0 ∨ d α = (Fintype.card F : ℝ)⁻¹ := by
      intro α
      rcases hd_vals α with h0 | h1
      · left; simpa using h0
      · right; simpa [one_div] using h1
    have hq_ne : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hd_const : ∃ d₀ : ℝ, (d₀ = 0 ∨ d₀ = (Fintype.card F : ℝ)⁻¹) ∧ ∀ α : F, d α = d₀ := by
      rcases hf L₁ with h0 | h1
      · refine ⟨0, Or.inl rfl, ?_⟩
        rw [h0] at hfL₁
        have hnonneg : ∀ α ∈ (Finset.univ : Finset F), 0 ≤ d α := fun α _ ↦ by
          rcases hd_binary α with h | h
          · rw [h]
          · rw [h]; positivity
        have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hfL₁.symm
        exact fun α ↦ hall α (Finset.mem_univ α)
      · refine ⟨(Fintype.card F : ℝ)⁻¹, Or.inr rfl, ?_⟩
        have hsum_inv : ∑ _ : F, (Fintype.card F : ℝ)⁻¹ = 1 := by simp
        rw [h1, ← hsum_inv] at hfL₁
        have hle : ∀ α ∈ (Finset.univ : Finset F), d α ≤ (Fintype.card F : ℝ)⁻¹ := fun α _ ↦ by
          rcases hd_binary α with h | h
          · rw [h]; positivity
          · rw [h]
        have hall := (Finset.sum_eq_sum_iff_of_le hle).mp hfL₁.symm
        exact fun α ↦ hall α (Finset.mem_univ α)
    obtain ⟨d₀, hd₀_cases, hd_eq⟩ := hd_const
    have hli₂ : LinearIndependent F ![t + u, p'] :=
      linearIndependent_pair_of_mem_of_not_mem htu_U htu_ne hp'_not_U
    have hb₂_lin : ∀ α : F, α • (t + u) + p' ≠ 0 :=
      add_smul_add_ne_zero_of_linearIndependent hli₂
    let L₂ : GrassmannScheme F n 2 := ⟨Submodule.span F {t + u, p'}, finrank_span_pair hli₂⟩
    have hfL₂ : f L₂ = c (spanPoint F p' hp'_ne) + ((Fintype.card F : ℝ) - 1) * d₀ := by
      rw [hc L₂, sum_xPoint_span_pair hli₂ htu_ne hb₂_lin c]
      have htu_pt : c (spanPoint F (t + u) htu_ne) = 0 :=
        hU_zero _ ((Submodule.span_singleton_le_iff_mem (t + u) U).mpr htu_U)
      rw [htu_pt, zero_add]
      rw [← Finset.add_sum_erase Finset.univ
        (fun α : F ↦ c (spanPoint F (α • (t + u) + p') (hb₂_lin α))) (Finset.mem_univ 0)]
      congr 1
      · have hpt₀ : spanPoint F ((0 : F) • (t + u) + p') (hb₂_lin 0) = spanPoint F p' hp'_ne :=
          (spanPoint_eq_iff (hb₂_lin 0) hp'_ne).mpr ⟨1, one_ne_zero, by simp⟩
        rw [hpt₀]
      · have hrest : ∑ α ∈ Finset.univ.erase (0 : F),
            c (spanPoint F (α • (t + u) + p') (hb₂_lin α)) =
            ∑ _ ∈ Finset.univ.erase (0 : F), d₀ := by
          refine Finset.sum_congr rfl fun α hα ↦ ?_
          have hα_ne : α ≠ 0 := (Finset.mem_erase.mp hα).1
          have hvec : α • (t + u) + p' = (α • t) + α • u + p' := by rw [smul_add]
          have hne_α : (α • t) + α • u + p' ≠ 0 := hvec ▸ hb₂_lin α
          have hpt_α : spanPoint F (α • (t + u) + p') (hb₂_lin α) =
              spanPoint F ((α • t) + α • u + p') hne_α :=
            (spanPoint_eq_iff (hb₂_lin α) hne_α).mpr ⟨1, one_ne_zero, by simp [one_smul]⟩
          rw [hpt_α, hd_nonzero_mono α hα_ne (α • t)
            (Submodule.smul_mem _ α ht_in_Wt) hne_α, hd_eq α]
        rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ 0),
          Finset.card_univ, nsmul_eq_mul, Nat.cast_sub Fintype.card_pos]
        simp
    have hcp_formula : c (spanPoint F p' hp'_ne) = f L₂ - ((Fintype.card F : ℝ) - 1) * d₀ := by
      linarith
    rw [hcp_formula]
    rcases hf L₂ with hf0 | hf1 <;> rcases hd₀_cases with hd0 | hdinv
    · rw [hf0, hd0]
      simp
    · rw [hf0, hdinv]
      left
      field_simp [hq_ne]
      ring
    · rw [hf1, hd0]
      simp
    · rw [hf1, hdinv]
      right; right; left
      field_simp [hq_ne]
      ring

/-- **Four-value coefficient isolation**: for every finite field $F$, there
exists $N_{\mathrm{list}}(F)$ such that for all $n \ge N_{\mathrm{list}}(F)$ and every Boolean
degree one function $f : J_q(n, 2) \to \mathbb{R}$, either
$f = \sum_p c_p x_p$ with $c_p \in \{-\frac{q-1}{q}, 0, \frac{1}{q}, 1\}$ for all $p$,
or the same holds for $1 - f$. -/
theorem exists_coeff_four_values (F : Type*) [Field F] [Fintype F] :
    ∃ N_list : ℕ, ∀ n ≥ N_list,
      ∀ f : GrassmannScheme F n 2 → ℝ, IsBoolean f → IsDegreeOne f →
        (∃ c : GrassmannPoint F n → ℝ,
          (∀ U, f U = ∑ p : GrassmannPoint F n, c p * xPoint p U) ∧
          ∀ p : GrassmannPoint F n,
            c p ∈ ({-((Fintype.card F : ℝ) - 1) / Fintype.card F,
              0, (Fintype.card F : ℝ)⁻¹, 1} : Set ℝ)) ∨
        (∃ c : GrassmannPoint F n → ℝ,
          (∀ U, (1 - f U) = ∑ p : GrassmannPoint F n, c p * xPoint p U) ∧
          ∀ p : GrassmannPoint F n,
            c p ∈ ({-((Fintype.card F : ℝ) - 1) / Fintype.card F,
              0, (Fintype.card F : ℝ)⁻¹, 1} : Set ℝ)) := by
  obtain ⟨N_ramseyc, h_ramseyc⟩ := exists_mono_subspace_cosets_all F (r := 1) le_rfl
  let m := max N_ramseyc 2
  obtain ⟨N_homo, h_homo⟩ := exists_homogeneous_subspace F m (le_max_right N_ramseyc 2)
  refine ⟨N_homo, fun n hn f hf_bool hf_deg ↦ ?_⟩
  obtain ⟨c, hc⟩ := hf_deg
  obtain ⟨U, c₀, hU_dim, hc₀, hU_const⟩ := h_homo n hn f hf_bool c hc
  have hU_ram : N_ramseyc ≤ Module.finrank F U := by
    rw [hU_dim]
    exact le_max_left N_ramseyc 2
  rcases hc₀ with rfl | rfl
  · left
    exact ⟨c, hc, exists_coeff_four_values_of_zero F h_ramseyc hf_bool hc hU_ram hU_const⟩
  · right
    let c' : GrassmannPoint F n → ℝ := fun p ↦ ((Fintype.card F : ℝ) + 1)⁻¹ - c p
    have hq1_pos : (0 : ℝ) < (Fintype.card F : ℝ) + 1 := by positivity
    have hc' : ∀ L : GrassmannScheme F n 2,
        (1 - f L) = ∑ p : GrassmannPoint F n, c' p * xPoint p L := by
      intro L
      simp only [c', sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
        sum_xPoint_eq_qBinom L, qBinom_two_one_real F, hc L]
      rw [inv_mul_cancel₀ hq1_pos.ne']
    have hU'_zero : ∀ p : GrassmannPoint F n, p.1 ≤ U → c' p = 0 := by
      intro p hpU
      simp [c', hU_const p hpU]
    exact ⟨c', hc',
      exists_coeff_four_values_of_zero F h_ramseyc hf_bool.one_sub hc' hU_ram hU'_zero⟩

end FourValues

end Papers.arxiv_2606_23465
