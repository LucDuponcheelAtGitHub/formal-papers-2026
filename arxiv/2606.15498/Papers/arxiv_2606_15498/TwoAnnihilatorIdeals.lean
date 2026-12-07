module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hana Safari, Farzad Shaveisi, Reza
   Nikandish, "Inclusion graph of annihilators in a commutative ring", arXiv:2606.15498 (v1),
   https://arxiv.org/abs/2606.15498. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2606_15498.CompleteGraphs
public import Papers.arxiv_2606_15498.Defs
public import Papers.arxiv_2606_15498.IdenticalComplement

import PaperLib.RingTheory.KrullSchmidt.FiniteLocal
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Set.Card
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.FinCases
import TauCeti.Algebra.Module.Submodule.Essential

/-!
# Rings with Two Annihilator Ideals (`|Σ| = 2`) and Example 4.1

This module formalizes the concluding results of Section 4 of `arXiv:2606.15498v1`
(*Inclusion graph of annihilators in a commutative ring* by Hana Safari, Farzad Shaveisi, and
Reza Nikandish) under standard Lean axioms:

* **Counterexample on $\mathbb{Q} \times \mathbb{Q}$**: shows that without adding
  `¬ IsReduced R` to condition `(3)` of Theorem 4.5, $\mathbb{Q} \times \mathbb{Q}$ satisfies
  $|\Sigma| = 2$, $\mathrm{ann}_R(Z(R)) = \mathrm{Nil}(R) = (0)$, and $|Z(R)| = \infty$, yet
  conditions `(1)`, `(2)`, and `(4)` all fail.
* **Repaired Theorem 4.5**: four-way `List.TFAE` with `¬ IsReduced R`
  restored in `(3)` (`tfae_of_enatCard_annihilatorIdealSet_eq_two`), together with the
  unconditional three-way equivalence `tfae_unconditional_of_enatCard_annihilatorIdealSet_eq_two`.
* **Example 4.1 and notation clarification**: $R = \mathbb{Z}_2[X, Y] / (XY, X^2)$ satisfies
  $|\Sigma| = 2$ and all four conditions of Theorem 4.5, with complement of $AG(R)$ isomorphic to
  the disjoint union $\overline{K}_{|\mathrm{ann}_R(Z(R))^*|} \oplus_g
  K_{|Z(R) \setminus \mathrm{ann}_R(Z(R))|}$ (and not to the graph join).

## Main declarations

* `Papers.arxiv_2606_15498.annihilatorIdealSet_rat_prod_card`,
  `Papers.arxiv_2606_15498.setAnn_zeroDivisors_rat_prod_eq_nilradical`,
  `Papers.arxiv_2606_15498.infinite_zeroDivisors_rat_prod`,
  `Papers.arxiv_2606_15498.not_isPrime_setAnn_zeroDivisors_rat_prod`,
  `Papers.arxiv_2606_15498.inclusionAnnGraph_rat_prod_ne_top`,
  `Papers.arxiv_2606_15498.isReduced_rat_prod`: counterexample to Theorem 4.5 `(3)` without
  non-reducedness on $\mathbb{Q} \times \mathbb{Q}$.
* `Papers.arxiv_2606_15498.tfae_of_enatCard_annihilatorIdealSet_eq_two`,
  `Papers.arxiv_2606_15498.tfae_unconditional_of_enatCard_annihilatorIdealSet_eq_two`:
  Theorem 4.5.
* `Papers.arxiv_2606_15498.ex47Ideal`, `Papers.arxiv_2606_15498.ex47Ring`,
  `Papers.arxiv_2606_15498.ex47X`, `Papers.arxiv_2606_15498.ex47Y`,
  `Papers.arxiv_2606_15498.enatCard_annihilatorIdealSet_ex47Ring`,
  `Papers.arxiv_2606_15498.isPrime_setAnn_zeroDivisors_ex47Ring`,
  `Papers.arxiv_2606_15498.inclusionAnnGraph_ex47Ring_eq_top`,
  `Papers.arxiv_2606_15498.complAnnihilatorGraphEx47RingIso`,
  `Papers.arxiv_2606_15498.setAnn_zeroDivisors_ex47Ring_eq_nilradical`,
  `Papers.arxiv_2606_15498.infinite_zeroDivisors_ex47Ring`,
  `Papers.arxiv_2606_15498.annihilatorIdealSet_ex47Ring_eq_pointAssociatedPrimes`,
  `Papers.arxiv_2606_15498.not_nonempty_compl_annihilatorGraph_ex47Ring_iso_join`:
  Example 4.1 and disjoint-union vs. graph-join clarification.

## Source correspondence

* `InclusionGraph-Annihilators.tex` (`arXiv:2606.15498v1`):
  Theorem 4.5 (lines 489–511) and Example 4.1 (lines 516–528).

## Formalization Notes

* In Theorem 4.5 part `(3)` (line 496), `¬ IsReduced R` was omitted from the statement (though
  used on line 506); $\mathbb{Q} \times \mathbb{Q}$ refutes `(3) → (1)/(2)/(4)` without
  `¬ IsReduced R`.
* On line 523, `+` in the complement decomposition of $AG(R)$ denotes the disjoint union `⊕g`,
  not the graph join (`SimpleGraph.join`).
-/

public section

namespace Papers.arxiv_2606_15498

/-! ### 1. Counterexample to Theorem 4.5 `(3)` without Non-Reducedness: `ℚ × ℚ` -/

section RatProdCounterexample

private lemma zeroDivisors_rat_prod_eq :
    Ring.zeroDivisors (ℚ × ℚ) = {p : ℚ × ℚ | p.1 = 0 ∨ p.2 = 0} := by
  ext ⟨a, b⟩
  simp only [Ring.mem_zeroDivisors_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨c, d⟩, hne, hmul⟩
    have hac : a * c = 0 := congrArg Prod.fst hmul
    have hbd : b * d = 0 := congrArg Prod.snd hmul
    rcases eq_or_ne c 0 with rfl | hc0
    · have hd0 : d ≠ 0 := fun h ↦ hne (Prod.ext rfl h)
      exact Or.inr ((mul_eq_zero.mp hbd).resolve_right hd0)
    · exact Or.inl ((mul_eq_zero.mp hac).resolve_right hc0)
  · rintro (rfl | rfl)
    · exact ⟨((1 : ℚ), (0 : ℚ)), fun h ↦ one_ne_zero (congrArg Prod.fst h),
        Prod.ext (zero_mul 1) (by simp)⟩
    · exact ⟨((0 : ℚ), (1 : ℚ)), fun h ↦ one_ne_zero (congrArg Prod.snd h),
        Prod.ext (by simp) (zero_mul 1)⟩

private lemma mem_zeroDivisors_rat_prod_iff {p : ℚ × ℚ} :
    p ∈ Ring.zeroDivisors (ℚ × ℚ) ↔ p.1 = 0 ∨ p.2 = 0 := by
  rw [zeroDivisors_rat_prod_eq]; rfl

private lemma elemAnn_rat_prod_of_fst_ne_zero {a : ℚ} (ha : a ≠ 0) :
    elemAnn (ℚ × ℚ) (a, (0 : ℚ)) = Ideal.span {((0 : ℚ), (1 : ℚ))} := by
  ext ⟨r, s⟩
  rw [mem_elemAnn_iff, Prod.ext_iff, Ideal.mem_span_singleton]
  change (r * a = 0 ∧ s * 0 = 0) ↔ _
  constructor
  · rintro ⟨hra, _⟩
    exact ⟨(0, s), Prod.ext (by simp [(mul_eq_zero.mp hra).resolve_right ha]) (by simp)⟩
  · rintro ⟨⟨u, v⟩, huv⟩
    have h1 := congrArg Prod.fst huv
    simp only [Prod.fst_mul, zero_mul] at h1
    rw [h1]
    exact ⟨zero_mul a, mul_zero s⟩

private lemma elemAnn_rat_prod_of_snd_ne_zero {b : ℚ} (hb : b ≠ 0) :
    elemAnn (ℚ × ℚ) ((0 : ℚ), b) = Ideal.span {((1 : ℚ), (0 : ℚ))} := by
  ext ⟨r, s⟩
  rw [mem_elemAnn_iff, Prod.ext_iff, Ideal.mem_span_singleton]
  change (r * 0 = 0 ∧ s * b = 0) ↔ _
  constructor
  · rintro ⟨_, hsb⟩
    exact ⟨(r, 0), Prod.ext (by simp) (by simp [(mul_eq_zero.mp hsb).resolve_right hb])⟩
  · rintro ⟨⟨u, v⟩, huv⟩
    have h2 := congrArg Prod.snd huv
    simp only [Prod.snd_mul, zero_mul] at h2
    rw [h2]
    exact ⟨mul_zero r, zero_mul b⟩

private lemma annihilatorIdealSet_rat_prod_eq :
    annihilatorIdealSet (ℚ × ℚ) =
      {Ideal.span {((0 : ℚ), (1 : ℚ))}, Ideal.span {((1 : ℚ), (0 : ℚ))}} := by
  ext I
  rw [mem_annihilatorIdealSet_iff]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨hne0, hZ⟩, rfl⟩
    have hzero : a = 0 ∨ b = 0 := mem_zeroDivisors_rat_prod_iff.mp hZ
    rcases hzero with rfl | rfl
    · have hb : b ≠ 0 := fun h ↦ hne0 (Prod.ext rfl h)
      right; rw [Set.mem_singleton_iff, elemAnn_rat_prod_of_snd_ne_zero hb]
    · have ha : a ≠ 0 := fun h ↦ hne0 (Prod.ext h rfl)
      left; rw [elemAnn_rat_prod_of_fst_ne_zero ha]
  · rintro (rfl | rfl)
    · exact ⟨(1, 0), ⟨fun h ↦ one_ne_zero (congrArg Prod.fst h),
        mem_zeroDivisors_rat_prod_iff.mpr (Or.inr rfl)⟩,
        elemAnn_rat_prod_of_fst_ne_zero one_ne_zero⟩
    · exact ⟨(0, 1), ⟨fun h ↦ one_ne_zero (congrArg Prod.snd h),
        mem_zeroDivisors_rat_prod_iff.mpr (Or.inl rfl)⟩,
        elemAnn_rat_prod_of_snd_ne_zero one_ne_zero⟩

private lemma rat_prod_ann_ne :
    Ideal.span {((0 : ℚ), (1 : ℚ))} ≠ Ideal.span {((1 : ℚ), (0 : ℚ))} := fun h ↦ by
  have hmem : ((0 : ℚ), (1 : ℚ)) ∈ Ideal.span {((1 : ℚ), (0 : ℚ))} :=
    h ▸ Ideal.mem_span_singleton_self _
  rw [Ideal.mem_span_singleton] at hmem
  obtain ⟨⟨u, v⟩, huv⟩ := hmem
  have hsnd := congrArg Prod.snd huv
  simp at hsnd

/-- $\mathbb{Q} \times \mathbb{Q}$ has $|\Sigma| = 2$.

Source correspondence: counterexample to
`InclusionGraph-Annihilators.tex` (`arXiv:2606.15498v1`),
Theorem 4.5 part `(3)` (line 496). -/
theorem annihilatorIdealSet_rat_prod_card :
    ENat.card (annihilatorIdealSet (ℚ × ℚ)) = 2 := by
  rw [annihilatorIdealSet_rat_prod_eq, ENat.card_coe_set_eq, Set.encard_pair rat_prod_ann_ne]

/-- $\mathbb{Q} \times \mathbb{Q}$ satisfies $\mathrm{ann}_R(Z(R)) = \mathrm{Nil}(R) = (0)$.

Source correspondence: counterexample to
`InclusionGraph-Annihilators.tex` (`arXiv:2606.15498v1`),
Theorem 4.5 part `(3)` (line 496). -/
theorem setAnn_zeroDivisors_rat_prod_eq_nilradical :
    setAnn (ℚ × ℚ) (Ring.zeroDivisors (ℚ × ℚ)) = nilradical (ℚ × ℚ) := by
  have h1 : setAnn (ℚ × ℚ) (Ring.zeroDivisors (ℚ × ℚ)) = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨a, b⟩ hab
    rw [mem_setAnn_iff] at hab
    have h10 : ((1 : ℚ), (0 : ℚ)) ∈ Ring.zeroDivisors (ℚ × ℚ) :=
      mem_zeroDivisors_rat_prod_iff.mpr (Or.inr rfl)
    have h01 : ((0 : ℚ), (1 : ℚ)) ∈ Ring.zeroDivisors (ℚ × ℚ) :=
      mem_zeroDivisors_rat_prod_iff.mpr (Or.inl rfl)
    have ha : a = 0 := by simpa using congrArg Prod.fst (hab (1, 0) h10)
    have hb : b = 0 := by simpa using congrArg Prod.snd (hab (0, 1) h01)
    rw [Submodule.mem_bot, Prod.ext_iff]; exact ⟨ha, hb⟩
  have h2 : nilradical (ℚ × ℚ) = ⊥ := nilradical_eq_bot_iff.mpr inferInstance
  rw [h1, h2]

/-- $\mathbb{Q} \times \mathbb{Q}$ has infinitely many zero divisors ($|Z(R)| = \infty$).

Source correspondence: counterexample to
`InclusionGraph-Annihilators.tex` (`arXiv:2606.15498v1`),
Theorem 4.5 part `(3)` (line 496). -/
theorem infinite_zeroDivisors_rat_prod :
    Infinite (Ring.zeroDivisors (ℚ × ℚ)) := by
  refine Infinite.of_injective
    (fun q : ℚ ↦ (⟨(q, 0), mem_zeroDivisors_rat_prod_iff.mpr (Or.inr rfl)⟩ :
      Ring.zeroDivisors (ℚ × ℚ))) fun q₁ q₂ h ↦ ?_
  exact congrArg (fun z : Ring.zeroDivisors (ℚ × ℚ) ↦ z.1.1) h

/-- On $\mathbb{Q} \times \mathbb{Q}$, $\mathrm{ann}_R(Z(R)) = (0)$ is not prime, refuting
`(3) → (1)` of Theorem 4.5 without `¬ IsReduced R`.

Source correspondence: counterexample to
`InclusionGraph-Annihilators.tex` (`arXiv:2606.15498v1`),
Theorem 4.5 (lines 489–499). -/
theorem not_isPrime_setAnn_zeroDivisors_rat_prod :
    ¬ (setAnn (ℚ × ℚ) (Ring.zeroDivisors (ℚ × ℚ))).IsPrime := by
  rw [setAnn_zeroDivisors_rat_prod_eq_nilradical, nilradical_eq_bot_iff.mpr inferInstance]
  intro hp
  have h0 : ((1 : ℚ), (0 : ℚ)) * (0, 1) ∈ (⊥ : Ideal (ℚ × ℚ)) := by
    rw [Submodule.mem_bot]; simp
  rcases hp.mem_or_mem h0 with h1 | h2
  · rw [Submodule.mem_bot] at h1; exact one_ne_zero (congrArg Prod.fst h1)
  · rw [Submodule.mem_bot] at h2; exact one_ne_zero (congrArg Prod.snd h2)

/-- On $\mathbb{Q} \times \mathbb{Q}$, $\Gamma'(\mathbb{Q} \times \mathbb{Q}) \neq \top$, refuting
`(3) → (2)` of Theorem 4.5 without `¬ IsReduced R`.

Source correspondence: counterexample to
`InclusionGraph-Annihilators.tex` (`arXiv:2606.15498v1`),
Theorem 4.5 (lines 489–499). -/
theorem inclusionAnnGraph_rat_prod_ne_top :
    inclusionAnnGraph (ℚ × ℚ) ≠ ⊤ := by
  have h10 : ((1 : ℚ), (0 : ℚ)) ∈ Ring.nonZeroZeroDivisors (ℚ × ℚ) :=
    ⟨fun h ↦ one_ne_zero (congrArg Prod.fst h), mem_zeroDivisors_rat_prod_iff.mpr (Or.inr rfl)⟩
  have h01 : ((0 : ℚ), (1 : ℚ)) ∈ Ring.nonZeroZeroDivisors (ℚ × ℚ) :=
    ⟨fun h ↦ one_ne_zero (congrArg Prod.snd h), mem_zeroDivisors_rat_prod_iff.mpr (Or.inl rfl)⟩
  have hne : (⟨(1, 0), h10⟩ : Ring.nonZeroZeroDivisors (ℚ × ℚ)) ≠ ⟨(0, 1), h01⟩ :=
    fun h ↦ one_ne_zero (congrArg (fun z ↦ z.1.1) h)
  intro htop
  have hadj : (inclusionAnnGraph (ℚ × ℚ)).Adj ⟨(1, 0), h10⟩ ⟨(0, 1), h01⟩ := by
    rw [htop]; exact hne
  rcases (inclusionAnnGraph_adj.mp hadj).2 with hle | hle
  · have hmem : ((0 : ℚ), (1 : ℚ)) ∈ elemAnn (ℚ × ℚ) ((0 : ℚ), (1 : ℚ)) :=
      hle (mem_elemAnn_iff.mpr (by rw [Prod.mk_mul_mk, zero_mul, one_mul]; rfl))
    rw [mem_elemAnn_iff] at hmem
    have hsnd := congrArg Prod.snd hmem
    simp at hsnd
  · have hmem : ((1 : ℚ), (0 : ℚ)) ∈ elemAnn (ℚ × ℚ) ((1 : ℚ), (0 : ℚ)) :=
      hle (mem_elemAnn_iff.mpr (by rw [Prod.mk_mul_mk, one_mul, zero_mul]; rfl))
    rw [mem_elemAnn_iff] at hmem
    have hfst := congrArg Prod.fst hmem
    simp at hfst

/-- $\mathbb{Q} \times \mathbb{Q}$ is reduced, refuting `(3) → (4)` of Theorem 4.5
without `¬ IsReduced R`.

Source correspondence: counterexample to
`InclusionGraph-Annihilators.tex` (`arXiv:2606.15498v1`),
Theorem 4.5 (lines 489–499). -/
theorem isReduced_rat_prod : IsReduced (ℚ × ℚ) := inferInstance

end RatProdCounterexample

/-! ### 2. Repaired Theorem 4.5 (`|Σ| = 2`) -/

section TwoAnnihilatorIdeals

private lemma nonempty_nzzd_of_enatCard_annihilatorIdealSet_eq_two {R : Type*} [CommSemiring R]
    (hcard : ENat.card (annihilatorIdealSet R) = 2) :
    (Ring.nonZeroZeroDivisors R).Nonempty := by
  by_contra hbot
  rw [Set.not_nonempty_iff_eq_empty] at hbot
  have hempty : annihilatorIdealSet R = ∅ := by
    ext I
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hI
    obtain ⟨x, hx, _⟩ := mem_annihilatorIdealSet_iff.mp hI
    rw [hbot] at hx
    exact hx
  rw [hempty, ENat.card_coe_set_eq, Set.encard_empty] at hcard
  exact absurd hcard (by decide)

private lemma elemAnn_eq_pair_of_enatCard_eq_two {R : Type*} [CommSemiring R]
    (hcard : ENat.card (annihilatorIdealSet R) = 2) :
    ∃ I₁ I₂ : Ideal R, I₁ ≠ I₂ ∧ annihilatorIdealSet R = {I₁, I₂} ∧
      ∀ x ∈ Ring.nonZeroZeroDivisors R, elemAnn R x = I₁ ∨ elemAnn R x = I₂ := by
  rw [ENat.card_coe_set_eq, Set.encard_eq_two] at hcard
  obtain ⟨I₁, I₂, hne, hset⟩ := hcard
  refine ⟨I₁, I₂, hne, hset, fun x hx ↦ ?_⟩
  have hmem : elemAnn R x ∈ ({I₁, I₂} : Set (Ideal R)) :=
    hset ▸ mem_annihilatorIdealSet_iff.mpr ⟨x, hx, rfl⟩
  exact Set.mem_insert_iff.mp hmem

private lemma chain_pair_of_complete_of_card_two {R : Type*} [CommSemiring R]
    (hcard : ENat.card (annihilatorIdealSet R) = 2) (hcomp : inclusionAnnGraph R = ⊤) :
    ∃ P Z : Ideal R, P < Z ∧ annihilatorIdealSet R = {P, Z} ∧
      setAnn R (Ring.zeroDivisors R) = P ∧ (Z : Set R) = Ring.zeroDivisors R := by
  have hnd := nonempty_nzzd_of_enatCard_annihilatorIdealSet_eq_two hcard
  obtain ⟨I₁, I₂, hI_ne, hset, hall⟩ := elemAnn_eq_pair_of_enatCard_eq_two hcard
  have hcomp_chain : I₁ ≤ I₂ ∨ I₂ ≤ I₁ :=
    inclusionAnnGraph_eq_top_iff_forall_le_or_le.mp hcomp
      I₁ (hset ▸ Set.mem_insert _ _) I₂ (hset ▸ Set.mem_insert_of_mem _ rfl)
  have hInf : setAnn R (Ring.zeroDivisors R) = sInf (annihilatorIdealSet R) :=
    setAnn_zeroDivisors_eq_sInf_annihilatorIdealSet hnd
  have hsInf_eq : sInf (annihilatorIdealSet R) = I₁ ⊓ I₂ := by rw [hset, sInf_pair]
  rcases hcomp_chain with h12 | h21
  · refine ⟨I₁, I₂, lt_of_le_of_ne h12 hI_ne, hset, by rw [hInf, hsInf_eq, inf_of_le_left h12],
      ?_⟩
    rw [← biUnion_elemAnn_nonZeroZeroDivisors hnd]
    refine Set.Subset.antisymm (fun r hr ↦ Set.mem_iUnion₂.mpr ?_)
      (Set.iUnion₂_subset fun x hx ↦ (hall x hx).elim (fun h ↦ h ▸ h12) fun h ↦ h ▸ le_rfl)
    obtain ⟨z, hz, hz_eq⟩ := mem_annihilatorIdealSet_iff.mp
      (show I₂ ∈ annihilatorIdealSet R from hset ▸ Set.mem_insert_of_mem _ rfl)
    exact ⟨z, hz, hz_eq.symm ▸ hr⟩
  · refine ⟨I₂, I₁, lt_of_le_of_ne h21 hI_ne.symm, by rw [hset, Set.pair_comm],
      by rw [hInf, hsInf_eq, inf_of_le_right h21], ?_⟩
    rw [← biUnion_elemAnn_nonZeroZeroDivisors hnd]
    refine Set.Subset.antisymm (fun r hr ↦ Set.mem_iUnion₂.mpr ?_)
      (Set.iUnion₂_subset fun x hx ↦ (hall x hx).elim (fun h ↦ h ▸ le_rfl) fun h ↦ h ▸ h21)
    obtain ⟨z, hz, hz_eq⟩ := mem_annihilatorIdealSet_iff.mp
      (show I₁ ∈ annihilatorIdealSet R from hset ▸ Set.mem_insert _ _)
    exact ⟨z, hz, hz_eq.symm ▸ hr⟩

private lemma exists_nonAnn_pair_of_complete_of_card_two {R : Type*} [CommRing R]
    (hcard : ENat.card (annihilatorIdealSet R) = 2)
    (hcomp : inclusionAnnGraph R = ⊤) (hnr : ¬ IsReduced R) :
    2 ≤ ENat.card
      {x : Ring.nonZeroZeroDivisors R | x.1 ∉ setAnn R (Ring.zeroDivisors R)} := by
  classical
  obtain ⟨P, Z, hPZ, hPZ_set, hP_eq, hZ_eq⟩ := chain_pair_of_complete_of_card_two hcard hcomp
  have hind : IsIndecomposableRing R := isIndecomposableRing_of_complete_of_not_isReduced hnr hcomp
  have : Nontrivial R :=
    let ⟨x, hx⟩ := nonempty_nzzd_of_enatCard_annihilatorIdealSet_eq_two hcard; ⟨⟨x, 0, hx.1⟩⟩
  have hidem_eq := (CommSemiring.isIndecomposableRing_iff R).mp hind
  obtain ⟨y, hy_mem, hy_eq⟩ := mem_annihilatorIdealSet_iff.mp
    (show P ∈ annihilatorIdealSet R from hPZ_set ▸ Set.mem_insert _ _)
  have hy_not_P : y ∉ setAnn R (Ring.zeroDivisors R) := by
    intro hyP
    have hZ_sub : Z ≤ elemAnn R y := fun r hr ↦ by
      rw [mem_elemAnn_iff, mul_comm]
      exact mem_setAnn_iff.mp hyP r (hZ_eq ▸ hr)
    rw [hy_eq] at hZ_sub
    exact hPZ.not_ge hZ_sub
  have hy2_ne0 : y * y ≠ 0 := fun hy2 ↦ by
    have hy_in_elem : y ∈ elemAnn R y := mem_elemAnn_iff.mpr hy2
    rw [hy_eq] at hy_in_elem
    exact hy_not_P (hP_eq ▸ hy_in_elem)
  have hy2_ne_y : y * y ≠ y := fun hy_idem ↦ by
    rcases hidem_eq.2 y hy_idem with rfl | rfl
    · exact hy_mem.1 rfl
    · exact Ring.not_isUnit_of_mem_zeroDivisors hy_mem.2 isUnit_one
  have hy2_Z : y * y ∈ Ring.nonZeroZeroDivisors R := by
    refine ⟨hy2_ne0, ?_⟩
    obtain ⟨w, hw0, hyw⟩ := hy_mem.2
    exact ⟨w, hw0, by rw [mul_assoc, hyw, mul_zero]⟩
  let B : Set (Ring.nonZeroZeroDivisors R) :=
    {x : Ring.nonZeroZeroDivisors R | x.1 ∉ setAnn R (Ring.zeroDivisors R)}
  let vy : Ring.nonZeroZeroDivisors R := ⟨y, hy_mem⟩
  have hvyB : vy ∈ B := hy_not_P
  by_cases hy2P : y * y ∈ setAnn R (Ring.zeroDivisors R)
  · have hy_sum_ne0 : y + y * y ≠ 0 := fun h0 ↦ by
      have hsq : y * y = -y := eq_neg_of_add_eq_zero_right h0
      have hidem : IsIdempotentElem (-y) := by
        change (-y) * (-y) = -y
        rw [neg_mul_neg, hsq]
      rcases hidem_eq.2 (-y) hidem with hneg0 | hneg1
      · exact hy_mem.1 (neg_eq_zero.mp hneg0)
      · exact Ring.not_isUnit_of_mem_zeroDivisors hy_mem.2
          ((IsUnit.neg_iff y).mp (hneg1 ▸ isUnit_one))
    have hy_sum_ne_y : y + y * y ≠ y := fun h ↦
      hy2_ne0 (add_left_cancel (h.trans (add_zero y).symm))
    have hy_sum_mem : y + y * y ∈ Ring.nonZeroZeroDivisors R := by
      refine ⟨hy_sum_ne0, ?_⟩
      change y + y * y ∈ Ring.zeroDivisors R
      have hyZ : y ∈ Z := by change y ∈ (Z : Set R); rw [hZ_eq]; exact hy_mem.2
      have hy2Z' : y * y ∈ Z := by change y * y ∈ (Z : Set R); rw [hZ_eq]; exact hy2_Z.2
      have hsumZ : y + y * y ∈ Z := Z.add_mem hyZ hy2Z'
      change y + y * y ∈ Ring.zeroDivisors R
      rw [← hZ_eq]; exact hsumZ
    have hy_sum_not_P : y + y * y ∉ setAnn R (Ring.zeroDivisors R) := fun hsumP ↦
      hy_not_P ((add_sub_cancel_right y (y * y)) ▸
        (setAnn R (Ring.zeroDivisors R)).sub_mem hsumP hy2P)
    let vsum : Ring.nonZeroZeroDivisors R := ⟨y + y * y, hy_sum_mem⟩
    have hne_v : vy ≠ vsum := fun h ↦ hy_sum_ne_y (congrArg Subtype.val h).symm
    have hcard2 : ENat.card ({vy, vsum} : Set (Ring.nonZeroZeroDivisors R)) = 2 := by
      rw [ENat.card_coe_set_eq, Set.encard_pair hne_v]
    rw [← hcard2, ENat.card_coe_set_eq, ENat.card_coe_set_eq]
    exact Set.encard_le_encard (fun z hz ↦ by
      rcases Set.mem_insert_iff.mp hz with rfl | hz'
      · exact hvyB
      · rw [Set.mem_singleton_iff.mp hz']; exact hy_sum_not_P)
  · let vy2 : Ring.nonZeroZeroDivisors R := ⟨y * y, hy2_Z⟩
    have hne_v : vy ≠ vy2 := fun h ↦ hy2_ne_y (congrArg Subtype.val h).symm
    have hcard2 : ENat.card ({vy, vy2} : Set (Ring.nonZeroZeroDivisors R)) = 2 := by
      rw [ENat.card_coe_set_eq, Set.encard_pair hne_v]
    rw [← hcard2, ENat.card_coe_set_eq, ENat.card_coe_set_eq]
    exact Set.encard_le_encard (fun z hz ↦ by
      rcases Set.mem_insert_iff.mp hz with rfl | hz'
      · exact hvyB
      · rw [Set.mem_singleton_iff.mp hz']; exact hy2P)

private lemma not_isEssential_setAnn_of_iso {R : Type*} [CommRing R]
    (hcard : ENat.card (annihilatorIdealSet R) = 2)
    (hcomp : inclusionAnnGraph R = ⊤) (hnr : ¬ IsReduced R)
    (hiso : Nonempty ((annihilatorGraph R)ᶜ ≃g
      (⊥ : SimpleGraph {x : Ring.nonZeroZeroDivisors R | x.1 ∈ setAnn R (Ring.zeroDivisors R)}) ⊕g
      (⊤ : SimpleGraph {x : Ring.nonZeroZeroDivisors R | x.1 ∉ setAnn R (Ring.zeroDivisors R)}))) :
    ¬ TauCeti.IsEssential (setAnn R (Ring.zeroDivisors R)) := by
  intro hess
  obtain ⟨P, Z, hPZ, hPZ_set, hP_eq, _⟩ := chain_pair_of_complete_of_card_two hcard hcomp
  have hP_ess : TauCeti.IsEssential P := hP_eq ▸ hess
  have hZ_ess : TauCeti.IsEssential Z := by
    rw [TauCeti.isEssential_iff] at hP_ess ⊢
    intro J hJ
    exact hP_ess J (eq_bot_iff.mpr (hJ ▸ inf_le_inf_right J hPZ.le))
  have hcompl_bot : ∀ u v : Ring.nonZeroZeroDivisors R, ¬ (annihilatorGraph R)ᶜ.Adj u v := by
    intro u v
    have hu_ess : TauCeti.IsEssential (elemAnn R u.1) := by
      rcases Set.mem_insert_iff.mp (hPZ_set ▸ mem_annihilatorIdealSet_iff.mpr ⟨u.1, u.2, rfl⟩)
        with huP | huZ
      · exact huP.symm ▸ hP_ess
      · exact (Set.mem_singleton_iff.mp huZ).symm ▸ hZ_ess
    have hv_ess : TauCeti.IsEssential (elemAnn R v.1) := by
      rcases Set.mem_insert_iff.mp (hPZ_set ▸ mem_annihilatorIdealSet_iff.mpr ⟨v.1, v.2, rfl⟩)
        with hvP | hvZ
      · exact hvP.symm ▸ hP_ess
      · exact (Set.mem_singleton_iff.mp hvZ).symm ▸ hZ_ess
    exact not_compl_annihilatorGraph_adj_of_isEssential hu_ess hv_ess
  have h2B := exists_nonAnn_pair_of_complete_of_card_two hcard hcomp hnr
  obtain ⟨b₁, b₂, hbne⟩ :
      ∃ b₁ b₂ : {x : Ring.nonZeroZeroDivisors R | x.1 ∉ setAnn R (Ring.zeroDivisors R)},
        b₁ ≠ b₂ := by
    by_contra! hsub
    have hss : Subsingleton
        {x : Ring.nonZeroZeroDivisors R | x.1 ∉ setAnn R (Ring.zeroDivisors R)} :=
      ⟨fun a b ↦ hsub a b⟩
    have hle1 : ENat.card
        {x : Ring.nonZeroZeroDivisors R | x.1 ∉ setAnn R (Ring.zeroDivisors R)} ≤ 1 :=
      (ENat.card_le_one_iff_subsingleton _).mpr hss
    exact absurd (h2B.trans hle1) (by decide)
  obtain ⟨e⟩ := hiso
  have hadj_sum : ((⊥ : SimpleGraph
      {x : Ring.nonZeroZeroDivisors R | x.1 ∈ setAnn R (Ring.zeroDivisors R)}) ⊕g
      (⊤ : SimpleGraph
      {x : Ring.nonZeroZeroDivisors R | x.1 ∉ setAnn R (Ring.zeroDivisors R)})).Adj
      (Sum.inr b₁) (Sum.inr b₂) :=
    SimpleGraph.sum_adj_inr.mpr hbne
  exact hcompl_bot (e.symm (Sum.inr b₁)) (e.symm (Sum.inr b₂))
    ((e.symm.map_rel_iff).mpr hadj_sum)

private lemma prime_impl_two_of_card_two {R : Type*} [CommRing R]
    (hcard : ENat.card (annihilatorIdealSet R) = 2)
    (hprime : (setAnn R (Ring.zeroDivisors R)).IsPrime) :
    inclusionAnnGraph R = ⊤ ∧
      Nonempty ((annihilatorGraph R)ᶜ ≃g
        (⊥ : SimpleGraph
          {x : Ring.nonZeroZeroDivisors R | x.1 ∈ setAnn R (Ring.zeroDivisors R)}) ⊕g
        (⊤ : SimpleGraph
          {x : Ring.nonZeroZeroDivisors R | x.1 ∉ setAnn R (Ring.zeroDivisors R)})) := by
  classical
  have hnd := nonempty_nzzd_of_enatCard_annihilatorIdealSet_eq_two hcard
  obtain ⟨I₁, I₂, _, hset, _⟩ := elemAnn_eq_pair_of_enatCard_eq_two hcard
  have hInf : setAnn R (Ring.zeroDivisors R) = I₁ ⊓ I₂ := by
    rw [setAnn_zeroDivisors_eq_sInf_annihilatorIdealSet hnd, hset, sInf_pair]
  have hmul_le : I₁ * I₂ ≤ setAnn R (Ring.zeroDivisors R) := hInf ▸ Ideal.mul_le_inf
  have hle_chain : I₁ ≤ I₂ ∨ I₂ ≤ I₁ := by
    rcases hprime.mul_le.mp hmul_le with h1P | h2P
    · left; exact h1P.trans (hInf ▸ inf_le_right)
    · right; exact h2P.trans (hInf ▸ inf_le_left)
  have hcomp : inclusionAnnGraph R = ⊤ := inclusionAnnGraph_eq_top_iff_forall_le_or_le.mpr
    fun J₁ hJ₁ J₂ hJ₂ ↦ by
      rcases Set.mem_insert_iff.mp (hset ▸ hJ₁) with rfl | h1
      · rcases Set.mem_insert_iff.mp (hset ▸ hJ₂) with rfl | h2
        · exact Or.inl le_rfl
        · rw [Set.mem_singleton_iff.mp h2]; exact hle_chain
      · rw [Set.mem_singleton_iff.mp h1]
        rcases Set.mem_insert_iff.mp (hset ▸ hJ₂) with rfl | h2
        · exact hle_chain.symm
        · rw [Set.mem_singleton_iff.mp h2]; exact Or.inl le_rfl
  obtain ⟨P, Z, hPZ, hPZ_set, hP_eq, hZ_eq⟩ := chain_pair_of_complete_of_card_two hcard hcomp
  have hP_prime : P.IsPrime := hP_eq ▸ hprime
  have hmem_A : ∀ {x : Ring.nonZeroZeroDivisors R},
      x.1 ∈ setAnn R (Ring.zeroDivisors R) → elemAnn R x.1 = Z := fun {x} hx ↦ by
    have hx_le : Z ≤ elemAnn R x.1 := fun r hr ↦ by
      rw [mem_elemAnn_iff, mul_comm]
      exact mem_setAnn_iff.mp hx r (hZ_eq ▸ hr)
    rcases Set.mem_insert_iff.mp (hPZ_set ▸ mem_annihilatorIdealSet_iff.mpr ⟨x.1, x.2, rfl⟩)
      with hxP | hxZ
    · exfalso; exact hPZ.not_ge (hxP ▸ hx_le)
    · exact Set.mem_singleton_iff.mp hxZ
  have hmem_B : ∀ {x : Ring.nonZeroZeroDivisors R},
      x.1 ∉ setAnn R (Ring.zeroDivisors R) → elemAnn R x.1 = P := fun {x} hx ↦ by
    rcases Set.mem_insert_iff.mp (hPZ_set ▸ mem_annihilatorIdealSet_iff.mpr ⟨x.1, x.2, rfl⟩)
      with hxP | hxZ
    · exact hxP
    · exfalso; apply hx
      have hxZ' : elemAnn R x.1 = Z := Set.mem_singleton_iff.mp hxZ
      have hZx : Z ≤ elemAnn R x.1 := hxZ'.symm.le
      rw [mem_setAnn_iff]
      intro r hr
      rw [mul_comm]
      exact mem_elemAnn_iff.mp (hZx (by change r ∈ (Z : Set R); rw [hZ_eq]; exact hr))
  let A := {x : Ring.nonZeroZeroDivisors R | x.1 ∈ setAnn R (Ring.zeroDivisors R)}
  let B := {x : Ring.nonZeroZeroDivisors R | x.1 ∉ setAnn R (Ring.zeroDivisors R)}
  have hZ_ne_top : Z ≠ ⊤ := fun htop ↦ by
    have h1Z : (1 : R) ∈ (Z : Set R) := htop ▸ Submodule.mem_top
    rw [hZ_eq] at h1Z
    exact Ring.not_isUnit_of_mem_zeroDivisors h1Z isUnit_one
  let eSum : (⊥ : SimpleGraph A) ⊕g (⊤ : SimpleGraph B) ≃g (annihilatorGraph R)ᶜ :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun x ↦ if hx : x.1 ∈ setAnn R (Ring.zeroDivisors R)
        then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, hx⟩
      left_inv := fun s ↦ by
        rcases s with ⟨a, ha⟩ | ⟨b, hb⟩
        · dsimp only; split_ifs with h
          · rfl
          · exact absurd ha h
        · dsimp only; split_ifs with h
          · exact absurd h hb
          · rfl
      right_inv := fun x ↦ by dsimp only; split_ifs <;> rfl
      map_rel_iff' := fun {s t} ↦ by
        rcases s with ⟨x, hx⟩ | ⟨x, hx⟩ <;> rcases t with ⟨y, hy⟩ | ⟨y, hy⟩
        · change (annihilatorGraph R)ᶜ.Adj x y ↔ ((⊥ : SimpleGraph A) ⊕g (⊤ : SimpleGraph B)).Adj
            (Sum.inl ⟨x, hx⟩) (Sum.inl ⟨y, hy⟩)
          simp only [SimpleGraph.sum_adj_inl, SimpleGraph.bot_adj, iff_false]
          intro hadj
          rw [compl_annihilatorGraph_adj, hmem_A hx, hmem_A hy, Set.union_self] at hadj
          have hxy0 : x.1 * y.1 = 0 := mem_setAnn_iff.mp hx y.1 y.2.2
          have heq_top : (Z : Set R) = (⊤ : Ideal R) := by
            rw [← hadj.2, hxy0, elemAnn_zero]
          exact hZ_ne_top (SetLike.coe_injective heq_top)
        · change (annihilatorGraph R)ᶜ.Adj x y ↔ ((⊥ : SimpleGraph A) ⊕g (⊤ : SimpleGraph B)).Adj
            (Sum.inl ⟨x, hx⟩) (Sum.inr ⟨y, hy⟩)
          refine ⟨fun hadj ↦ ?_, fun h ↦ absurd h (SimpleGraph.not_adj_sum_inl_inr _ _)⟩
          rw [compl_annihilatorGraph_adj, hmem_A hx, hmem_B hy] at hadj
          have hxy0 : x.1 * y.1 = 0 := mem_setAnn_iff.mp hx y.1 y.2.2
          have hunion : (Z : Set R) ∪ (P : Set R) = (Z : Set R) := Set.union_eq_left.mpr hPZ.le
          have heq_top : (Z : Set R) = (⊤ : Ideal R) := by
            rw [← hunion, ← hadj.2, hxy0, elemAnn_zero]
          exact absurd heq_top (fun h ↦ hZ_ne_top (SetLike.coe_injective h))
        · change (annihilatorGraph R)ᶜ.Adj x y ↔ ((⊥ : SimpleGraph A) ⊕g (⊤ : SimpleGraph B)).Adj
            (Sum.inr ⟨x, hx⟩) (Sum.inl ⟨y, hy⟩)
          refine ⟨fun hadj ↦ ?_,
            fun h ↦ absurd h (fun h' ↦ SimpleGraph.not_adj_sum_inl_inr _ _ h'.symm)⟩
          rw [compl_annihilatorGraph_adj, hmem_B hx, hmem_A hy] at hadj
          have hxy0 : x.1 * y.1 = 0 := mul_comm y.1 x.1 ▸ mem_setAnn_iff.mp hy x.1 x.2.2
          have hunion : (P : Set R) ∪ (Z : Set R) = (Z : Set R) := Set.union_eq_right.mpr hPZ.le
          have heq_top : (Z : Set R) = (⊤ : Ideal R) := by
            rw [← hunion, ← hadj.2, hxy0, elemAnn_zero]
          exact absurd heq_top (fun h ↦ hZ_ne_top (SetLike.coe_injective h))
        · change (annihilatorGraph R)ᶜ.Adj x y ↔ ((⊥ : SimpleGraph A) ⊕g (⊤ : SimpleGraph B)).Adj
            (Sum.inr ⟨x, hx⟩) (Sum.inr ⟨y, hy⟩)
          simp only [SimpleGraph.sum_adj_inr, SimpleGraph.top_adj, ne_eq, Subtype.mk.injEq,
            compl_annihilatorGraph_adj]
          refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, ?_⟩⟩
          have hxy_not_P : x.1 * y.1 ∉ P := fun hmem ↦
            (hP_prime.mem_or_mem hmem).elim (fun h ↦ hx (hP_eq ▸ h)) (fun h ↦ hy (hP_eq ▸ h))
          have hxy_ne0 : x.1 * y.1 ≠ 0 := fun h0 ↦ hxy_not_P (h0 ▸ P.zero_mem)
          have hxy_Z : x.1 * y.1 ∈ Ring.zeroDivisors R := Ring.mul_mem_zeroDivisors_left x.1 y.2.2
          have helem_xy : elemAnn R (x.1 * y.1) = P :=
            hmem_B (x := ⟨x.1 * y.1, hxy_ne0, hxy_Z⟩) (hP_eq ▸ hxy_not_P)
          rw [helem_xy, hmem_B hx, hmem_B hy, Set.union_self] }
  exact ⟨hcomp, ⟨eSum.symm⟩⟩

private lemma two_impl_three_of_card_two {R : Type*} [CommRing R]
    (hcard : ENat.card (annihilatorIdealSet R) = 2)
    (htwo : inclusionAnnGraph R = ⊤ ∧
      Nonempty ((annihilatorGraph R)ᶜ ≃g
        (⊥ : SimpleGraph
          {x : Ring.nonZeroZeroDivisors R | x.1 ∈ setAnn R (Ring.zeroDivisors R)}) ⊕g
        (⊤ : SimpleGraph
          {x : Ring.nonZeroZeroDivisors R | x.1 ∉ setAnn R (Ring.zeroDivisors R)}))) :
    ¬ IsReduced R ∧ setAnn R (Ring.zeroDivisors R) = nilradical R ∧
      Infinite (Ring.zeroDivisors R) := by
  classical
  rcases htwo with ⟨hcomp, hiso⟩
  have hnd := nonempty_nzzd_of_enatCard_annihilatorIdealSet_eq_two hcard
  have hnr : ¬ IsReduced R := fun hred ↦
    let _ := hred
    inclusionAnnGraph_ne_top_of_isReduced hnd hcomp
  have hnot_ess := not_isEssential_setAnn_of_iso hcard hcomp hnr hiso
  obtain ⟨P, Z, hPZ, hPZ_set, hP_eq, hZ_eq⟩ := chain_pair_of_complete_of_card_two hcard hcomp
  have hnil_eq : setAnn R (Ring.zeroDivisors R) = nilradical R := by
    refine le_antisymm ?_ ?_
    · intro a ha
      rcases eq_or_ne a 0 with rfl | ha0
      · exact (nilradical R).zero_mem
      · have haZ : a ∈ Ring.zeroDivisors R := by
          obtain ⟨x, hx⟩ := hnd
          exact ⟨x, hx.1, mul_comm a x ▸ mem_setAnn_iff.mp ha x hx.2⟩
        exact mem_nilradical.mpr ⟨2, sq a ▸ mem_setAnn_iff.mp ha a haZ⟩
    · by_contra hnot_le
      obtain ⟨a, ha_nil, ha_not⟩ := IsConcreteLE.not_le_iff_exists.mp hnot_le
      have ha0 : a ≠ 0 := fun h ↦ ha_not (h ▸ (setAnn R (Ring.zeroDivisors R)).zero_mem)
      have ha_ess : TauCeti.IsEssential (elemAnn R a) :=
        isEssential_elemAnn_of_isNilpotent (mem_nilradical.mp ha_nil)
      have haZ : a ∈ Ring.zeroDivisors R := by
        obtain ⟨k, hk⟩ := mem_nilradical.mp ha_nil
        have hex : ∃ m : ℕ, a ^ (m + 1) = 0 := ⟨k, by rw [pow_succ, hk, zero_mul]⟩
        cases hm : Nat.find hex with
        | zero =>
          exfalso
          have h1 := Nat.find_spec hex
          rw [hm, zero_add, pow_one] at h1
          exact ha0 h1
        | succ m =>
          have h1 := Nat.find_spec hex
          rw [hm] at h1
          exact ⟨a ^ (m + 1), Nat.find_min hex (hm ▸ Nat.lt_succ_self m), by rwa [← pow_succ']⟩
      have ha_elem_P : elemAnn R a = P := by
        rcases Set.mem_insert_iff.mp
            (hPZ_set ▸ mem_annihilatorIdealSet_iff.mpr ⟨a, ⟨ha0, haZ⟩, rfl⟩) with hP | hZ
        · exact hP
        · exfalso; apply ha_not
          have hZa : elemAnn R a = Z := Set.mem_singleton_iff.mp hZ
          rw [mem_setAnn_iff]
          intro r hr
          rw [mul_comm]
          exact mem_elemAnn_iff.mp (hZa.symm.le (by change r ∈ (Z : Set R); rw [hZ_eq]; exact hr))
      exact hnot_ess (hP_eq ▸ ha_elem_P ▸ ha_ess)
  have hinf : Infinite (Ring.zeroDivisors R) := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have : Finite R := finite_of_finite_zeroDivisors hnd (Set.finite_coe_iff.mp hfin)
    have hind := isIndecomposableRing_of_complete_of_not_isReduced hnr hcomp
    have : IsLocalRing R := isLocalRing_of_finite_of_isIndecomposableRing hind
    have hZ_sub_nil : Ring.zeroDivisors R ⊆ (nilradical R : Set R) := fun x hx ↦
      mem_nilradical.mpr (isNilpotent_of_mem_maximalIdeal_of_finite
        (Ring.zeroDivisors_subset_maximalIdeal hx))
    obtain ⟨y, hy_mem, hy_eq⟩ := mem_annihilatorIdealSet_iff.mp
      (show P ∈ annihilatorIdealSet R from hPZ_set ▸ Set.mem_insert _ _)
    have hy_ess : TauCeti.IsEssential (elemAnn R y) :=
      isEssential_elemAnn_of_isNilpotent (mem_nilradical.mp (hZ_sub_nil hy_mem.2))
    exact hnot_ess (hP_eq ▸ hy_eq ▸ hy_ess)
  exact ⟨hnr, hnil_eq, hinf⟩

private lemma three_impl_four_of_card_two {R : Type*} [CommRing R]
    (hcard : ENat.card (annihilatorIdealSet R) = 2)
    (hthree : ¬ IsReduced R ∧ setAnn R (Ring.zeroDivisors R) = nilradical R ∧
      Infinite (Ring.zeroDivisors R)) :
    ¬ IsReduced R ∧ annihilatorIdealSet R = pointAssociatedPrimes R := by
  rcases hthree with ⟨hnr, hnil_eq, _⟩
  have hnd := nonempty_nzzd_of_enatCard_annihilatorIdealSet_eq_two hcard
  obtain ⟨a, ha_nil, ha0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (mt nilradical_eq_bot_iff.mp hnr)
  have ha_annZ : a ∈ setAnn R (Ring.zeroDivisors R) := hnil_eq ▸ ha_nil
  have haZ : a ∈ Ring.zeroDivisors R := by
    obtain ⟨x, hx⟩ := hnd
    exact ⟨x, hx.1, mul_comm a x ▸ mem_setAnn_iff.mp ha_annZ x hx.2⟩
  have ha_elem_Z : (elemAnn R a : Set R) = Ring.zeroDivisors R := by
    refine Set.Subset.antisymm (coe_elemAnn_subset_zeroDivisors ha0) fun r hr ↦ ?_
    rw [SetLike.mem_coe, mem_elemAnn_iff, mul_comm]
    exact mem_setAnn_iff.mp ha_annZ r hr
  obtain ⟨I₁, I₂, _, hset, _⟩ := elemAnn_eq_pair_of_enatCard_eq_two hcard
  have hcomp : inclusionAnnGraph R = ⊤ := by
    have ha_in_set : elemAnn R a ∈ ({I₁, I₂} : Set (Ideal R)) :=
      hset ▸ mem_annihilatorIdealSet_iff.mpr ⟨a, ⟨ha0, haZ⟩, rfl⟩
    have ha_le : ∀ J ∈ annihilatorIdealSet R, J ≤ elemAnn R a := fun J hJ ↦ by
      obtain ⟨x, hx, rfl⟩ := mem_annihilatorIdealSet_iff.mp hJ
      intro r hr
      change r ∈ (elemAnn R a : Set R)
      rw [ha_elem_Z]
      exact coe_elemAnn_subset_zeroDivisors hx.1 hr
    have hcomp_I : ∀ J ∈ annihilatorIdealSet R, J ≤ elemAnn R a := fun J hJ ↦ ha_le J hJ
    refine inclusionAnnGraph_eq_top_iff_forall_le_or_le.mpr fun J₁ hJ₁ J₂ hJ₂ ↦ ?_
    have h12_mem : J₁ = I₁ ∨ J₁ = I₂ := Set.mem_insert_iff.mp (hset ▸ hJ₁)
    have h22_mem : J₂ = I₁ ∨ J₂ = I₂ := Set.mem_insert_iff.mp (hset ▸ hJ₂)
    rcases Set.mem_insert_iff.mp ha_in_set with ha1 | ha2
    · have hI₁_eq : I₁ = elemAnn R a := ha1.symm
      rcases h12_mem with h1 | h1
      · right; exact (hcomp_I J₂ hJ₂).trans (h1.trans hI₁_eq).symm.le
      · have h1' : J₁ = I₂ := Set.mem_singleton_iff.mp h1
        rcases h22_mem with h2 | h2
        · left; exact (hcomp_I J₁ hJ₁).trans (h2.trans hI₁_eq).symm.le
        · have h2' : J₂ = I₂ := Set.mem_singleton_iff.mp h2
          left; exact (h1'.trans h2'.symm).le
    · have hI₂_eq : I₂ = elemAnn R a := (Set.mem_singleton_iff.mp ha2).symm
      rcases h12_mem with h1 | h1
      · rcases h22_mem with h2 | h2
        · left; exact (h1.trans h2.symm).le
        · have h2' : J₂ = I₂ := Set.mem_singleton_iff.mp h2
          left; exact (hcomp_I J₁ hJ₁).trans (h2'.trans hI₂_eq).symm.le
      · have h1' : J₁ = I₂ := Set.mem_singleton_iff.mp h1
        right; exact (hcomp_I J₂ hJ₂).trans (h1'.trans hI₂_eq).symm.le
  obtain ⟨P, Z, hPZ, hPZ_set, hP_eq, hZ_eq⟩ := chain_pair_of_complete_of_card_two hcard hcomp
  have hZ_prime : Z.IsPrime := by
    refine ⟨fun htop ↦ ?_, fun {r s} hrs ↦ ?_⟩
    · have h1Z : (1 : R) ∈ (Z : Set R) := htop ▸ Submodule.mem_top
      rw [hZ_eq] at h1Z
      exact Ring.not_isUnit_of_mem_zeroDivisors h1Z isUnit_one
    · have hrsZ : r * s ∈ Ring.zeroDivisors R := hZ_eq ▸ hrs
      by_contra! hnot
      have hr_not : r ∉ Ring.zeroDivisors R := hZ_eq ▸ hnot.1
      have hs_not : s ∉ Ring.zeroDivisors R := hZ_eq ▸ hnot.2
      obtain ⟨t, ht0, hrst⟩ := hrsZ
      have hst0 : s * t = 0 := by
        by_contra hst_ne
        exact hr_not ⟨s * t, hst_ne, by rw [← mul_assoc]; exact hrst⟩
      exact hs_not ⟨t, ht0, hst0⟩
  have hP_prime : P.IsPrime := by
    refine ⟨(hPZ.trans_le (le_of_lt (lt_of_le_of_ne le_top hZ_prime.ne_top))).ne,
      fun {c d} hcd ↦ ?_⟩
    by_contra! hnot
    have hc_not : c ∉ setAnn R (Ring.zeroDivisors R) := hP_eq ▸ hnot.1
    have hd_not : d ∉ setAnn R (Ring.zeroDivisors R) := hP_eq ▸ hnot.2
    have hcd_ann : c * d ∈ setAnn R (Ring.zeroDivisors R) := hP_eq ▸ hcd
    have hcZ : c ∈ Ring.zeroDivisors R := by
      by_contra hc_nzd
      apply hd_not
      rw [mem_setAnn_iff]
      intro z hz
      have hcdz : c * (d * z) = 0 := by rw [← mul_assoc]; exact mem_setAnn_iff.mp hcd_ann z hz
      by_contra hdz
      exact hc_nzd ⟨d * z, hdz, hcdz⟩
    have hdZ : d ∈ Ring.zeroDivisors R := by
      by_contra hd_nzd
      apply hc_not
      rw [mem_setAnn_iff]
      intro z hz
      have hcdz : d * (c * z) = 0 := by
        rw [← mul_assoc, mul_comm d c]; exact mem_setAnn_iff.mp hcd_ann z hz
      by_contra hcz
      exact hd_nzd ⟨c * z, hcz, hcdz⟩
    have hc0 : c ≠ 0 := fun h ↦ hc_not (h ▸ (setAnn R (Ring.zeroDivisors R)).zero_mem)
    have hd0 : d ≠ 0 := fun h ↦ hd_not (h ▸ (setAnn R (Ring.zeroDivisors R)).zero_mem)
    have hmem_P_of_not : ∀ {u : R}, u ∈ Ring.nonZeroZeroDivisors R →
        u ∉ setAnn R (Ring.zeroDivisors R) → elemAnn R u = P := fun {u} hu hu_not ↦ by
      rcases Set.mem_insert_iff.mp (hPZ_set ▸ mem_annihilatorIdealSet_iff.mpr ⟨u, hu, rfl⟩)
        with hP' | hZ'
      · exact hP'
      · exfalso; apply hu_not
        have huZ : elemAnn R u = Z := Set.mem_singleton_iff.mp hZ'
        rw [mem_setAnn_iff]
        intro z hz
        rw [mul_comm]
        exact mem_elemAnn_iff.mp (huZ.symm.le (by change z ∈ (Z : Set R); rw [hZ_eq]; exact hz))
    have hd_elem : elemAnn R d = P := hmem_P_of_not ⟨hd0, hdZ⟩ hd_not
    have hd2_ne0 : d * d ≠ 0 := fun hd2 ↦
      hd_not (hP_eq ▸ (hd_elem ▸ mem_elemAnn_iff.mpr hd2))
    have hd2_Z : d * d ∈ Ring.zeroDivisors R := Ring.mul_mem_zeroDivisors_left d hdZ
    have hd2_not : d * d ∉ setAnn R (Ring.zeroDivisors R) := fun hd2_ann ↦ by
      have hd3 : d ^ 3 = 0 := by
        rw [pow_succ, sq]; exact mem_setAnn_iff.mp hd2_ann d hdZ
      exact hd_not (hnil_eq.symm ▸ mem_nilradical.mpr ⟨3, hd3⟩)
    have hd2_elem : elemAnn R (d * d) = P := hmem_P_of_not ⟨hd2_ne0, hd2_Z⟩ hd2_not
    have hc_in_elem : c ∈ elemAnn R (d * d) := by
      rw [mem_elemAnn_iff, ← mul_assoc]
      exact mem_setAnn_iff.mp hcd_ann d hdZ
    rw [hd2_elem] at hc_in_elem
    exact hnot.1 hc_in_elem
  refine ⟨hnr, Set.Subset.antisymm ?_ (pointAssociatedPrimes_subset_annihilatorIdealSet hnd)⟩
  intro J hJ
  obtain ⟨x, hx, rfl⟩ := mem_annihilatorIdealSet_iff.mp hJ
  refine mem_pointAssociatedPrimes_iff.mpr ⟨?_, x, rfl⟩
  rcases Set.mem_insert_iff.mp (hPZ_set ▸ hJ) with hP' | hZ'
  · exact hP'.symm ▸ hP_prime
  · exact (Set.mem_singleton_iff.mp hZ').symm ▸ hZ_prime

private lemma four_impl_one_of_card_two {R : Type*} [CommRing R]
    (hcard : ENat.card (annihilatorIdealSet R) = 2)
    (hfour : ¬ IsReduced R ∧ annihilatorIdealSet R = pointAssociatedPrimes R) :
    (setAnn R (Ring.zeroDivisors R)).IsPrime := by
  classical
  rcases hfour with ⟨hnr, hEq⟩
  have hnd := nonempty_nzzd_of_enatCard_annihilatorIdealSet_eq_two hcard
  obtain ⟨I₁, I₂, hI_ne, hset, hall⟩ := elemAnn_eq_pair_of_enatCard_eq_two hcard
  have hI₁_prime : I₁.IsPrime := (mem_pointAssociatedPrimes_iff.mp
    (hEq ▸ (hset ▸ Set.mem_insert _ _) : I₁ ∈ pointAssociatedPrimes R)).1
  have hI₂_prime : I₂.IsPrime := (mem_pointAssociatedPrimes_iff.mp
    (hEq ▸ (hset ▸ Set.mem_insert_of_mem _ rfl) : I₂ ∈ pointAssociatedPrimes R)).1
  have hZ_eq_union : Ring.zeroDivisors R = (I₁ : Set R) ∪ (I₂ : Set R) := by
    rw [← biUnion_elemAnn_nonZeroZeroDivisors hnd]
    refine Set.Subset.antisymm (Set.iUnion₂_subset fun x hx ↦ (hall x hx).elim
      (fun h ↦ h ▸ Set.subset_union_left) (fun h ↦ h ▸ Set.subset_union_right)) ?_
    rintro r (hr | hr)
    · obtain ⟨x, hx, hx_eq⟩ := mem_annihilatorIdealSet_iff.mp
        (show I₁ ∈ annihilatorIdealSet R from hset ▸ Set.mem_insert _ _)
      exact Set.mem_iUnion₂.mpr ⟨x, hx, hx_eq.symm ▸ hr⟩
    · obtain ⟨x, hx, hx_eq⟩ := mem_annihilatorIdealSet_iff.mp
        (show I₂ ∈ annihilatorIdealSet R from hset ▸ Set.mem_insert_of_mem _ rfl)
      exact Set.mem_iUnion₂.mpr ⟨x, hx, hx_eq.symm ▸ hr⟩
  have hle_chain : I₁ ≤ I₂ ∨ I₂ ≤ I₁ := by
    by_contra! hnot
    obtain ⟨u, hu1, hu2⟩ := IsConcreteLE.not_le_iff_exists.mp hnot.1
    obtain ⟨v, hv2, hv1⟩ := IsConcreteLE.not_le_iff_exists.mp hnot.2
    obtain ⟨w, hw_nil, hw0⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (mt nilradical_eq_bot_iff.mp hnr)
    obtain ⟨k, hk⟩ := mem_nilradical.mp hw_nil
    have hex : ∃ m : ℕ, w ^ (m + 1) = 0 := ⟨k, by rw [pow_succ, hk, zero_mul]⟩
    have hw_sq_ex : ∃ a : R, a ≠ 0 ∧ a * a = 0 := by
      cases hm : Nat.find hex with
      | zero =>
        exfalso; have h1 := Nat.find_spec hex; rw [hm, zero_add, pow_one] at h1; exact hw0 h1
      | succ m =>
        have hpow := Nat.find_spec hex; rw [hm] at hpow
        let a : R := w ^ (m + 1)
        have ha0 : a ≠ 0 := Nat.find_min hex (hm ▸ Nat.lt_succ_self m)
        have ha2 : a * a = 0 := by
          have hexp : m + 2 ≤ (m + 1) + (m + 1) := by omega
          rw [show a * a = w ^ ((m + 1) + (m + 1)) from (pow_add w _ _).symm,
            ← Nat.add_sub_cancel' hexp, pow_add, show w ^ (m + 2) = 0 from hpow, zero_mul]
        exact ⟨a, ha0, ha2⟩
    obtain ⟨a, ha0, ha2⟩ := hw_sq_ex
    have ha_Z : a ∈ Ring.nonZeroZeroDivisors R := ⟨ha0, a, ha0, ha2⟩
    have hcase : ∀ {P Q : Ideal R},
        (∀ x ∈ Ring.nonZeroZeroDivisors R, elemAnn R x = P ∨ elemAnn R x = Q) →
        Ring.zeroDivisors R = (P : Set R) ∪ (Q : Set R) →
        elemAnn R a = P → (∃ c, c ∈ Q ∧ c ∉ P) → False :=
      fun {P Q} hPQ hZ_u haP ⟨b, hbQ, hbP⟩ ↦ by
        have hb0 : b ≠ 0 := fun h ↦ hbP (h ▸ P.zero_mem)
        have hbZ : b ∈ Ring.zeroDivisors R := hZ_u ▸ Or.inr hbQ
        have ha_in_P : a ∈ P := haP ▸ mem_elemAnn_iff.mpr ha2
        have hab0 : a * b ≠ 0 := fun hab ↦ hbP (haP ▸ mem_elemAnn_iff.mpr (mul_comm b a ▸ hab))
        have hb_elem_Q : elemAnn R b = Q := by
          rcases hPQ b ⟨hb0, hbZ⟩ with hP' | hQ'
          · exfalso; apply hab0
            have ha_mem : a ∈ elemAnn R b := hP'.symm ▸ ha_in_P
            exact mem_elemAnn_iff.mp ha_mem
          · exact hQ'
        have hb2 : b * b = 0 := mem_elemAnn_iff.mp (hb_elem_Q ▸ hbQ)
        have ha_not_Q : a ∉ Q := fun haQ ↦ by
          apply hab0
          have ha_mem : a ∈ elemAnn R b := hb_elem_Q.symm ▸ haQ
          exact mem_elemAnn_iff.mp ha_mem
        have hsum_not_P : a + b ∉ P := fun hsum ↦
          hbP ((add_sub_cancel_left a b) ▸ P.sub_mem hsum ha_in_P)
        have hsum_not_Q : a + b ∉ Q := fun hsum ↦
          ha_not_Q ((add_sub_cancel_right a b) ▸ Q.sub_mem hsum hbQ)
        have hsum_zd : a + b ∈ Ring.zeroDivisors R := ⟨a * b, hab0, by
          calc (a + b) * (a * b) = (a * a) * b + a * (b * b) := by ring
            _ = 0 := by rw [ha2, hb2, zero_mul, mul_zero, add_zero]⟩
        rw [hZ_u] at hsum_zd
        exact hsum_zd.elim hsum_not_P hsum_not_Q
    rcases hall a ha_Z with ha1 | ha2'
    · exact hcase hall hZ_eq_union ha1 ⟨v, hv2, hv1⟩
    · exact hcase (fun b hb ↦ (hall b hb).symm)
        (hZ_eq_union.trans (Set.union_comm (I₁ : Set R) (I₂ : Set R))) ha2' ⟨u, hu1, hu2⟩
  have hInf : setAnn R (Ring.zeroDivisors R) = I₁ ⊓ I₂ := by
    rw [setAnn_zeroDivisors_eq_sInf_annihilatorIdealSet hnd, hset, sInf_pair]
  rcases hle_chain with h12 | h21
  · rwa [hInf, inf_of_le_left h12]
  · rwa [hInf, inf_of_le_right h21]

/-- **Theorem 4.5** (repaired): if $R$ is a commutative ring with
$|\Sigma| = 2$, the following four conditions are equivalent:
(1) $\mathrm{ann}_R(Z(R))$ is a prime ideal of $R$;
(2) $\Gamma'(R)$ is complete and $\overline{AG(R)}$ is isomorphic to
    $\overline{K}_{|\mathrm{ann}_R(Z(R))^*|} \oplus_g K_{|Z(R) \setminus \mathrm{ann}_R(Z(R))|}$;
(3) $R$ is non-reduced, $\mathrm{ann}_R(Z(R)) = \mathrm{Nil}(R)$, and $Z(R)$ is infinite;
(4) $R$ is non-reduced and $\Sigma = \mathrm{Ass}(R)$.

Source correspondence: `InclusionGraph-Annihilators.tex`
(`arXiv:2606.15498v1`), Theorem 4.5 (lines 489–511), with `¬ IsReduced R`
restored to part `(3)`. -/
theorem tfae_of_enatCard_annihilatorIdealSet_eq_two {R : Type*} [CommRing R]
    (hcard : ENat.card (annihilatorIdealSet R) = 2) :
    List.TFAE
      [ (setAnn R (Ring.zeroDivisors R)).IsPrime,
        inclusionAnnGraph R = ⊤ ∧
          Nonempty ((annihilatorGraph R)ᶜ ≃g
            (⊥ : SimpleGraph
              {x : Ring.nonZeroZeroDivisors R | x.1 ∈ setAnn R (Ring.zeroDivisors R)}) ⊕g
            (⊤ : SimpleGraph
              {x : Ring.nonZeroZeroDivisors R | x.1 ∉ setAnn R (Ring.zeroDivisors R)})),
        ¬ IsReduced R ∧ setAnn R (Ring.zeroDivisors R) = nilradical R ∧
          Infinite (Ring.zeroDivisors R),
        ¬ IsReduced R ∧ annihilatorIdealSet R = pointAssociatedPrimes R ] := by
  tfae_have 1 → 2 := prime_impl_two_of_card_two hcard
  tfae_have 2 → 3 := two_impl_three_of_card_two hcard
  tfae_have 3 → 4 := three_impl_four_of_card_two hcard
  tfae_have 4 → 1 := four_impl_one_of_card_two hcard
  tfae_finish

/-- Unconditional three-way equivalence among parts `(1)`, `(2)`, and `(4)` of
Theorem 4.5 when $|\Sigma| = 2$.

Source correspondence: `InclusionGraph-Annihilators.tex`
(`arXiv:2606.15498v1`), Theorem 4.5 (lines 489–499). -/
theorem tfae_unconditional_of_enatCard_annihilatorIdealSet_eq_two {R : Type*} [CommRing R]
    (hcard : ENat.card (annihilatorIdealSet R) = 2) :
    List.TFAE
      [ (setAnn R (Ring.zeroDivisors R)).IsPrime,
        inclusionAnnGraph R = ⊤ ∧
          Nonempty ((annihilatorGraph R)ᶜ ≃g
            (⊥ : SimpleGraph
              {x : Ring.nonZeroZeroDivisors R | x.1 ∈ setAnn R (Ring.zeroDivisors R)}) ⊕g
            (⊤ : SimpleGraph
              {x : Ring.nonZeroZeroDivisors R | x.1 ∉ setAnn R (Ring.zeroDivisors R)})),
        ¬ IsReduced R ∧ annihilatorIdealSet R = pointAssociatedPrimes R ] := by
  have h4 := tfae_of_enatCard_annihilatorIdealSet_eq_two hcard
  tfae_have 1 ↔ 2 := h4.out 1 2
  tfae_have 2 ↔ 3 := h4.out 2 4
  tfae_finish

end TwoAnnihilatorIdeals

end Papers.arxiv_2606_15498
