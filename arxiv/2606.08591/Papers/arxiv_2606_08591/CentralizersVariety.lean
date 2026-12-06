module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashun Kumar, "On the normal subgroups of
   a split extension", arXiv:2606.08591v1, https://arxiv.org/abs/2606.08591v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RepresentationTheory.Invariants
public import Papers.arxiv_2606_08591.ShortsTheorem
public import Papers.arxiv_2606_08591.SplitExtension

import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FinCases

/-!
# Centralizers and Matrix Realizations in Elementary-Abelian Extensions

This module formalizes Section 4 (`Proposition 4.1` and `Remark 1`) of Prashun Kumar,
*On the normal subgroups of a split extension* (`arXiv:2606.08591`), describing centralizers and
normalizers inside a split extension `G = P ⋊_θ Q` in the variety `\mathfrak{A}_p\mathfrak{A}_q`,
where `p ≠ q` are distinct primes, `P` is a finite `(ZMod p)`-vector space (`Multiplicative P`),
and `Q` is a finite elementary abelian `q`-group acting `(ZMod p)`-linearly via
`θ : Representation (ZMod p) Q P`.

All results in this module are proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2606.08591».centralizerInN_repMulAut_eq_invariants`: identifies `C_P(Q')` with
  the subgroup underlying `(θ.comp Q'.subtype).invariants`.
* `Papers.«arxiv-2606.08591».centralizerInQ_repMulAut_eq_ker`: identifies `C_Q(P)` with
  `MonoidHom.ker θ`.
* `Papers.«arxiv-2606.08591».prop_centralizers_of_subgroup`: Maschke decomposition of `P` into the
  fixed subspace `M₀` and non-trivial irreducible summands `M₁, ..., M_k` of `(ZMod p)`-dimension
  `modOrder p q`, basis-vector description of `C_P(x)`, and summand descriptions of `C_P(Q')` and
  `N_G(Q')`.
* `Papers.«arxiv-2606.08591».centralizer_eq_span_inter_fixed`: description of `C_P(Q')` as the
  span of the basis vectors jointly fixed by a generating family of `Q'`.
* `Papers.«arxiv-2606.08591».matrix_fixed_iff_col_eq_single`: exact matrix-column characterization
  of `θ x (B i) = B i` via `LinearMap.toMatrix B B (θ x)`.
* `Papers.«arxiv-2606.08591».counterexample_remark_matrix_diagonal_not_iff`: counterexample on
  `P = ZMod 2 × ZMod 2` and `Q = Multiplicative (ZMod 3)` showing that `a_{ii} = 1` alone does not
  imply `θ x (b_i) = b_i` when the matrix of `θ x` is non-diagonal.
* `Papers.«arxiv-2606.08591».counterexample_prop_centralizers_trivial_summand`: counterexample for
  `p = 2, q = 3` showing that trivial `1`-dimensional irreducible summands must be absorbed into
  `M₀` for `dim(M_i) = ord(p mod q)` to hold.

## Source correspondence

* Proposition 4.1 (`On_the_normal_subgroups_of_a_split_extension.tex:321-331`) →
  `prop_centralizers_of_subgroup`
* Remark 1 (`On_the_normal_subgroups_of_a_split_extension.tex:345-347`) →
  `centralizer_eq_span_inter_fixed`, `matrix_fixed_iff_col_eq_single`

## Formalization notes

* In Proposition 4.1(i)–(ii) (`On_the_normal_subgroups_of_a_split_extension.tex:324-326`), `M₀`
  must be taken as the full trivial-action component `C_P(Q)` so that each irreducible summand
  `M_i` (`1 ≤ i ≤ k`) has a non-trivial `Q`-action; if a `1`-dimensional trivial
  `((ZMod p)[Q])`-submodule is placed among `M_1, ..., M_k` when `ord(p mod q) > 1` (e.g.
  `p = 2, q = 3`, `ord_3(2) = 2`), then `dim(M_1) = 1 ≠ 2`
  (`counterexample_prop_centralizers_trivial_summand`).
* In Remark 1 (Section 4, lines 345–347), the condition `b_i ^ x = b_i` holds if and only if the
  entire `i`-th column of the matrix `[a_{jk}]` of `θ x` equals the `i`-th standard basis vector
  (`matrix_fixed_iff_col_eq_single`), so `a_{ii} = 1` is necessary but not sufficient when
  off-diagonal entries in column `i` are nonzero
  (`counterexample_remark_matrix_diagonal_not_iff`).
-/

public section

namespace Papers.arxiv_2606_08591

open SemidirectProduct
open scoped MonoidAlgebra

private lemma asModuleEquiv_single_one_smul {p : ℕ} {P Q : Type*} [AddCommGroup P]
    [Module (ZMod p) P] [Group Q] (θ : Representation (ZMod p) Q P)
    (g : Q) (u : θ.asModule) :
    θ.asModuleEquiv (MonoidAlgebra.single g (1 : ZMod p) • u) = θ g (θ.asModuleEquiv u) := by
  rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_single_one]

section CentralizersAndRemark

variable {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
variable {P Q : Type*} [AddCommGroup P] [Module (ZMod p) P]
variable [CommGroup Q]

/-- Bridge identifying `centralizerInN (repMulAut θ) Q'` with the subgroup underlying the fixed
`(ZMod p)`-subspace `(θ.comp Q'.subtype).invariants`. -/
theorem centralizerInN_repMulAut_eq_invariants (θ : Representation (ZMod p) Q P)
    (Q' : Subgroup Q) :
    centralizerInN (repMulAut θ) Q' =
      submoduleSubgroup (Representation.invariants (θ.comp Q'.subtype)) := by
  refine Subgroup.ext fun x ↦ ?_
  rw [mem_centralizerInN, mem_submoduleSubgroup, Representation.mem_invariants]
  constructor
  · intro h ⟨g, hg⟩
    simpa using congr_arg Multiplicative.toAdd (h g hg)
  · intro h g hg
    apply Multiplicative.toAdd.injective
    simpa using h ⟨g, hg⟩

/-- Bridge identifying `centralizerInQ (repMulAut θ)` with `MonoidHom.ker θ`. -/
theorem centralizerInQ_repMulAut_eq_ker (θ : Representation (ZMod p) Q P) :
    centralizerInQ (repMulAut θ) = MonoidHom.ker θ := by
  refine Subgroup.ext fun g ↦ ?_
  rw [mem_centralizerInQ, MonoidHom.mem_ker, MulEquiv.ext_iff, LinearMap.ext_iff]
  refine ⟨fun h v ↦ ?_, fun h x ↦ ?_⟩
  · simpa using congr_arg Multiplicative.toAdd (h (Multiplicative.ofAdd v))
  · apply Multiplicative.toAdd.injective
    simpa using h (Multiplicative.toAdd x)

private def fixedAsSubmodule (θ : Representation (ZMod p) Q P) :
    Submodule ((ZMod p)[Q]) θ.asModule where
  carrier := { u : θ.asModule | θ.asModuleEquiv u ∈ θ.invariants }
  add_mem' {a b} ha hb := by
    change θ.asModuleEquiv (a + b) ∈ θ.invariants
    rw [map_add]
    exact θ.invariants.add_mem ha hb
  zero_mem' := by
    change θ.asModuleEquiv 0 ∈ θ.invariants
    rw [map_zero]
    exact θ.invariants.zero_mem
  smul_mem' r u hu := by
    change θ.asModuleEquiv (r • u) ∈ θ.invariants
    refine MonoidAlgebra.induction_on
      (motive := fun r ↦ θ.asModuleEquiv (r • u) ∈ θ.invariants) r ?_ ?_ ?_
    · intro g
      rw [MonoidAlgebra.of_apply, asModuleEquiv_single_one_smul]
      have hu' : θ.asModuleEquiv u ∈ θ.invariants := hu
      rw [(Representation.mem_invariants θ _).mp hu' g]
      exact hu
    · intro r₁ r₂ h₁ h₂
      rw [add_smul, map_add]
      exact θ.invariants.add_mem h₁ h₂
    · intro c r₁ h₁
      rw [smul_assoc, θ.asModuleEquiv.map_smul]
      exact θ.invariants.smul_mem c h₁

private lemma map_fixedAsSubmodule (θ : Representation (ZMod p) Q P) :
    ((fixedAsSubmodule θ).restrictScalars (ZMod p)).map θ.asModuleEquiv.toLinearMap =
      θ.invariants := by
  ext v
  simp only [Submodule.mem_map, Submodule.restrictScalars_mem]
  exact ⟨fun ⟨u, hu, huv⟩ ↦ huv ▸ hu,
    fun hv ↦ ⟨θ.asModuleEquiv.symm v, show v ∈ θ.invariants from hv, by simp⟩⟩

private lemma decompose_semisimple_submodule_aux :
    ∀ (c : ℕ) {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
      (N₀ : Submodule R M) [Finite N₀] [IsSemisimpleModule R N₀],
      Nat.card N₀ = c →
      ∃ (k : ℕ) (M_sub : Fin k → Submodule R M),
        (⨆ i, M_sub i) = N₀ ∧ iSupIndep M_sub ∧ ∀ i, IsSimpleModule R (M_sub i) := by
  intro c
  induction c using Nat.strongRecOn with
  | ind c ih =>
    intro R M _ _ _ N₀ _ _ rfl
    by_cases hbot : N₀ = ⊥
    · subst hbot
      refine ⟨0, Fin.elim0, by simp, ?_, fun i ↦ Fin.elim0 i⟩
      intro i
      exact Fin.elim0 i
    · have _ : Nontrivial N₀ := Submodule.nontrivial_iff_ne_bot.mpr hbot
      obtain ⟨S₀, hS₀_simple⟩ := IsSemisimpleModule.exists_simple_submodule (R := R) (M := N₀)
      obtain ⟨C₀, hSC_compl⟩ := exists_isCompl S₀
      let S₁ : Submodule R M := S₀.map N₀.subtype
      let C₁ : Submodule R M := C₀.map N₀.subtype
      have hS₁_simple : IsSimpleModule R S₁ :=
        IsSimpleModule.congr (S₀.equivMapOfInjective N₀.subtype N₀.subtype_injective).symm
      have _ : IsSemisimpleModule R C₁ :=
        IsSemisimpleModule.congr (C₀.equivMapOfInjective N₀.subtype N₀.subtype_injective).symm
      have _ : Finite C₁ :=
        Finite.of_equiv C₀ (C₀.equivMapOfInjective N₀.subtype N₀.subtype_injective).toEquiv
      have hcard_prod : Nat.card N₀ = Nat.card S₀ * Nat.card C₀ := by
        rw [← Nat.card_prod]
        exact Nat.card_congr (S₀.prodEquivOfIsCompl C₀ hSC_compl).symm.toEquiv
      have _ : Nontrivial S₀ := IsSimpleModule.nontrivial R S₀
      have hS₀_gt1 : 1 < Nat.card S₀ := Finite.one_lt_card
      have hC₀_pos : 0 < Nat.card C₀ := Nat.card_pos
      have hC₁_card : Nat.card C₁ = Nat.card C₀ :=
        Nat.card_congr (C₀.equivMapOfInjective N₀.subtype N₀.subtype_injective).symm.toEquiv
      have hC₁_lt : Nat.card C₁ < Nat.card N₀ := by
        rw [hC₁_card, hcard_prod]
        exact lt_mul_of_one_lt_left hC₀_pos hS₀_gt1
      obtain ⟨k', M', hM'_sup, hM'_indep, hM'_simple⟩ := ih (Nat.card C₁) hC₁_lt C₁ rfl
      have hdisj_SC : Disjoint S₁ C₁ := by
        rw [Submodule.disjoint_def]
        rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hst⟩
        have hst' : s = t := N₀.subtype_injective hst.symm
        have hmem : s ∈ S₀ ⊓ C₀ := ⟨hs, hst' ▸ ht⟩
        rw [hSC_compl.inf_eq_bot, Submodule.mem_bot] at hmem
        simp [hmem]
      have hsup_SC : S₁ ⊔ C₁ = N₀ := by
        calc
          S₁ ⊔ C₁ = (S₀ ⊔ C₀).map N₀.subtype := (Submodule.map_sup S₀ C₀ N₀.subtype).symm
          _ = (⊤ : Submodule R N₀).map N₀.subtype := by rw [hSC_compl.sup_eq_top]
          _ = N₀ := Submodule.map_subtype_top N₀
      refine ⟨k' + 1, Fin.cons S₁ M', ?_, ?_, ?_⟩
      · rw [← hsup_SC]
        refine le_antisymm ?_ ?_
        · refine iSup_le (Fin.cases le_sup_left fun j ↦ ?_)
          exact le_sup_of_le_right (hM'_sup ▸ le_iSup M' j)
        · refine sup_le (le_iSup (Fin.cons S₁ M') 0) ?_
          rw [← hM'_sup]
          exact iSup_le fun j ↦ le_iSup (Fin.cons S₁ M') j.succ
      · rw [iSupIndep_def]
        refine Fin.cases ?_ ?_
        · have heq : (⨆ j ≠ (0 : Fin (k' + 1)), Fin.cons S₁ M' j) = C₁ := by
            rw [← hM'_sup]
            refine le_antisymm ?_ ?_
            · refine iSup₂_le fun j hj ↦ ?_
              obtain ⟨j', rfl⟩ := Fin.eq_succ_of_ne_zero hj
              exact le_iSup M' j'
            · refine iSup_le fun j' ↦ ?_
              exact le_iSup₂_of_le j'.succ (Fin.succ_ne_zero j') (by simp)
          rwa [Fin.cons_zero, heq]
        · intro i
          rw [Fin.cons_succ]
          have hle : (⨆ j ≠ i.succ, Fin.cons S₁ M' j) ≤ S₁ ⊔ ⨆ j' ≠ i, M' j' := by
            refine iSup₂_le fun j hj ↦ ?_
            refine Fin.cases (fun _ ↦ le_sup_left)
              (fun j' hj' ↦ le_sup_of_le_right
                (le_iSup₂_of_le j' (fun h ↦ hj' (congr_arg Fin.succ h)) le_rfl))
              j hj
          refine Disjoint.mono_right hle ?_
          rw [Submodule.disjoint_def]
          intro x hxS hx_sup
          rw [Submodule.mem_sup] at hx_sup
          rcases hx_sup with ⟨s, hs, m, hm, hsm⟩
          have hxC₁ : x ∈ C₁ := by rw [← hM'_sup]; exact le_iSup M' i hxS
          have hmC₁ : m ∈ C₁ := by
            rw [← hM'_sup]
            exact (iSup₂_le fun j' _ ↦ le_iSup M' j') hm
          have hs_mem : s ∈ S₁ ⊓ C₁ := ⟨hs, by
            have hs_eq : s = x - m := eq_sub_of_add_eq hsm
            rw [hs_eq]
            exact C₁.sub_mem hxC₁ hmC₁⟩
          rw [hdisj_SC.eq_bot, Submodule.mem_bot] at hs_mem
          subst hs_mem
          rw [zero_add] at hsm
          subst hsm
          exact Disjoint.le_bot (hM'_indep i) ⟨hxS, hm⟩
      · exact Fin.cases hS₁_simple hM'_simple

/-- Decomposition of `P` into the fixed subspace `M₀` and non-trivial irreducible
`((ZMod p)[Q])`-submodules `M₁, ..., M_k` of `(ZMod p)`-dimension `modOrder p q`, together with
basis and summand descriptions of `C_P(x)`, `C_P(Q')`, and `N_G(Q')`. -/
theorem prop_centralizers_of_subgroup [Finite P] [Finite Q]
    (hpq : p ≠ q) (hq_exp : ∀ x : Q, x ^ q = 1) (θ : Representation (ZMod p) Q P) :
    ∃ (k : ℕ) (M₀ : Submodule ((ZMod p)[Q]) θ.asModule)
      (M : Fin k → Submodule ((ZMod p)[Q]) θ.asModule),
      IsCompl M₀ (⨆ i, M i) ∧
      iSupIndep M ∧
      ((M₀.restrictScalars (ZMod p)).map θ.asModuleEquiv.toLinearMap = θ.invariants ∧
        ∀ i : Fin k, IsSimpleModule ((ZMod p)[Q]) (M i) ∧
          ∃ (x : Q) (m : M i), MonoidAlgebra.single x (1 : ZMod p) • m ≠ m) ∧
      (∀ i : Fin k, Module.finrank (ZMod p) (M i) = modOrder p q) ∧
      ((∀ {ι₀ : Type*} {ι : Fin k → Type*}
          (B₀ : Module.Basis ι₀ (ZMod p)
            (((M₀.restrictScalars (ZMod p)).map θ.asModuleEquiv.toLinearMap)))
          (B : ∀ i : Fin k, Module.Basis (ι i) (ZMod p)
            ((((M i).restrictScalars (ZMod p)).map θ.asModuleEquiv.toLinearMap)))
          (x : Q),
          let b : ι₀ ⊕ (Σ i : Fin k, ι i) → P :=
            Sum.elim (fun j ↦ (B₀ j : P)) (fun ij ↦ (B ij.1 ij.2 : P))
          Representation.invariants (θ.comp (Subgroup.zpowers x).subtype) =
            Submodule.span (ZMod p) (b '' { idx | θ x (b idx) = b idx })) ∧
        ∀ Q' : Subgroup Q, ∃ I : Finset (Fin k),
          centralizerInN (repMulAut θ) Q' =
            submoduleSubgroup
              (((M₀ ⊔ ⨆ i ∈ I, M i).restrictScalars (ZMod p)).map θ.asModuleEquiv.toLinearMap)) ∧
      (∀ Q' : Subgroup Q, ∃ I : Finset (Fin k),
        Subgroup.normalizer
          ((Q'.map (inr : Q →* Multiplicative P ⋊[repMulAut θ] Q) :
            Subgroup (Multiplicative P ⋊[repMulAut θ] Q)) :
            Set (Multiplicative P ⋊[repMulAut θ] Q)) =
          semiProdSubgroup (repMulAut θ)
            (submoduleSubgroup
              (((M₀ ⊔ ⨆ i ∈ I, M i).restrictScalars (ZMod p)).map θ.asModuleEquiv.toLinearMap))
            ⊤) := by
  classical
  have _ : IsSemisimpleModule ((ZMod p)[Q]) θ.asModule :=
    isSemisimpleModule_monoidAlgebra_of_exp hpq hq_exp θ.asModule
  have _ : Finite θ.asModule := Finite.of_equiv P θ.asModuleEquiv.symm.toEquiv
  let M₀ : Submodule ((ZMod p)[Q]) θ.asModule := fixedAsSubmodule θ
  obtain ⟨N₀, hMN_compl⟩ := exists_isCompl M₀
  obtain ⟨k, M, hM_sup, hM_indep, hM_simple⟩ :=
    decompose_semisimple_submodule_aux (Nat.card N₀) N₀ rfl
  have hCompl : IsCompl M₀ (⨆ i, M i) := hM_sup.symm ▸ hMN_compl
  have hM_ntriv : ∀ i : Fin k, ∃ (x : Q) (m : M i),
      MonoidAlgebra.single x (1 : ZMod p) • m ≠ m := by
    intro i
    have _ : IsSimpleModule ((ZMod p)[Q]) (M i) := hM_simple i
    have _ : Nontrivial (M i) := IsSimpleModule.nontrivial ((ZMod p)[Q]) (M i)
    obtain ⟨m, hm_ne⟩ := exists_ne (0 : M i)
    by_contra hfix
    push Not at hfix
    have hm_M₀ : (m : θ.asModule) ∈ M₀ := by
      change θ.asModuleEquiv (m : θ.asModule) ∈ θ.invariants
      rw [Representation.mem_invariants]
      intro g
      have hg : MonoidAlgebra.single g (1 : ZMod p) • (m : θ.asModule) = (m : θ.asModule) :=
        congr_arg Subtype.val (hfix g m)
      rw [← asModuleEquiv_single_one_smul, hg]
    have hm_N₀ : (m : θ.asModule) ∈ N₀ := by
      rw [← hM_sup]
      exact le_iSup M i m.2
    have hm_bot : (m : θ.asModule) ∈ M₀ ⊓ N₀ := ⟨hm_M₀, hm_N₀⟩
    rw [hMN_compl.inf_eq_bot, Submodule.mem_bot] at hm_bot
    exact hm_ne (Subtype.ext hm_bot)
  have hShorts : ∀ i : Fin k,
      Module.finrank (ZMod p) (M i) = modOrder p q ∧
      ∀ x : Q,
        (∀ m : M i, MonoidAlgebra.single x (1 : ZMod p) • m = m) ∨
        (IsSimpleModule ((ZMod p)[Subgroup.zpowers x])
          (Representation.asModule ((Representation.ofModule' (k := ZMod p) (G := Q) (M i)).comp
            (Subgroup.zpowers x).subtype)) ∧
          ∀ m : M i, MonoidAlgebra.single x (1 : ZMod p) • m = m → m = 0) := by
    intro i
    have _ : IsSimpleModule ((ZMod p)[Q]) (M i) := hM_simple i
    exact finrank_eq_orderOf_of_isSimpleModule hpq hq_exp (hM_ntriv i)
  have hCentSub : ∀ Q' : Subgroup Q,
      let I : Finset (Fin k) := Finset.univ.filter fun i ↦
        ∀ q ∈ Q', ∀ m : M i, MonoidAlgebra.single q (1 : ZMod p) • m = m
      Representation.invariants (θ.comp Q'.subtype) =
        ((M₀ ⊔ ⨆ i ∈ I, M i).restrictScalars (ZMod p)).map θ.asModuleEquiv.toLinearMap := by
    intro Q' I
    ext v
    rw [Representation.mem_invariants]
    simp only [Submodule.mem_map, Submodule.restrictScalars_mem, Subtype.forall,
      MonoidHom.comp_apply]
    constructor
    · intro hv
      let u : θ.asModule := θ.asModuleEquiv.symm v
      have hu_top : u ∈ M₀ ⊔ N₀ := by rw [hMN_compl.sup_eq_top]; trivial
      rw [Submodule.mem_sup] at hu_top
      rcases hu_top with ⟨u₀, hu₀, uN, huN, hu_eq⟩
      have huN_mem : uN ∈ ⨆ i, M i := hM_sup ▸ huN
      rw [Submodule.mem_iSup_iff_exists_finsupp] at huN_mem
      rcases huN_mem with ⟨f, hf_mem, hf_sum⟩
      have hf_zero : ∀ i : Fin k, i ∉ I → f i = 0 := by
        intro i hi
        simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hi
        rcases hi with ⟨q, hq, m_bad, hm_bad⟩
        have hq_dichot := ((hShorts i).2 q).resolve_left (fun hall ↦ hm_bad (hall m_bad))
        have hu_fix : MonoidAlgebra.single q (1 : ZMod p) • u = u := by
          apply θ.asModuleEquiv.injective
          rw [asModuleEquiv_single_one_smul]
          simpa [u] using hv q hq
        have hu₀_fix : MonoidAlgebra.single q (1 : ZMod p) • u₀ = u₀ := by
          apply θ.asModuleEquiv.injective
          have hmem : θ.asModuleEquiv u₀ ∈ θ.invariants := hu₀
          rw [asModuleEquiv_single_one_smul]
          exact (Representation.mem_invariants θ _).mp hmem q
        have huN_fix : MonoidAlgebra.single q (1 : ZMod p) • uN = uN := by
          have h1 : MonoidAlgebra.single q (1 : ZMod p) • (u₀ + uN) = u₀ + uN := by
            rwa [hu_eq]
          rw [smul_add, hu₀_fix] at h1
          exact add_left_cancel h1
        have hsum_eq : ∑ j : Fin k,
            (MonoidAlgebra.single q (1 : ZMod p) • f j - f j) = 0 := by
          rw [Finset.sum_sub_distrib, ← Finset.smul_sum, Finsupp.sum_fintype _ _ (by simp)
            |>.symm.trans hf_sum, huN_fix, sub_self]
        have hfi_diff : MonoidAlgebra.single q (1 : ZMod p) • f i - f i ∈ M i :=
          (M i).sub_mem ((M i).smul_mem _ (hf_mem i)) (hf_mem i)
        have hother : MonoidAlgebra.single q (1 : ZMod p) • f i - f i ∈ ⨆ j ≠ i, M j := by
          have hneg : MonoidAlgebra.single q (1 : ZMod p) • f i - f i =
              - ∑ j ∈ Finset.univ.erase i, (MonoidAlgebra.single q (1 : ZMod p) • f j - f j) := by
            have hsp := Finset.add_sum_erase Finset.univ
              (fun j ↦ MonoidAlgebra.single q (1 : ZMod p) • f j - f j) (Finset.mem_univ i)
            rw [hsum_eq] at hsp
            exact eq_neg_of_add_eq_zero_left hsp
          rw [hneg]
          refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj ↦ ?_)
          exact Submodule.mem_iSup_of_mem j
            (Submodule.mem_iSup_of_mem (Finset.ne_of_mem_erase hj)
              ((M j).sub_mem ((M j).smul_mem _ (hf_mem j)) (hf_mem j)))
        have hzero_diff : MonoidAlgebra.single q (1 : ZMod p) • f i - f i = 0 :=
          Submodule.disjoint_def.mp (hM_indep i) _ hfi_diff hother
        have hfi_fix : MonoidAlgebra.single q (1 : ZMod p) • (⟨f i, hf_mem i⟩ : M i) =
            ⟨f i, hf_mem i⟩ := Subtype.ext (sub_eq_zero.mp hzero_diff)
        exact congr_arg Subtype.val (hq_dichot.2 ⟨f i, hf_mem i⟩ hfi_fix)
      refine ⟨u, ?_, by simp [u]⟩
      rw [← hu_eq]
      refine Submodule.add_mem _ (Submodule.mem_sup_left hu₀) (Submodule.mem_sup_right ?_)
      rw [← hf_sum, Finsupp.sum_fintype _ _ (by simp)]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      by_cases hi : i ∈ I
      · exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi (hf_mem i))
      · rw [hf_zero i hi]; exact Submodule.zero_mem _
    · rintro ⟨u, hu, rfl⟩ g hg
      rw [Submodule.mem_sup] at hu
      rcases hu with ⟨u₀, hu₀, uI, huI, rfl⟩
      rw [map_add, map_add]
      congr 1
      · exact (Representation.mem_invariants θ _).mp hu₀ g
      · have hfix : MonoidAlgebra.single g (1 : ZMod p) • uI = uI := by
          rw [Submodule.mem_iSup_iff_exists_finsupp] at huI
          rcases huI with ⟨f, hf_mem, rfl⟩
          rw [Finsupp.sum_fintype _ _ (by simp), Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hi : i ∈ I
          · have hfi : f i ∈ M i := by simpa [hi] using hf_mem i
            have hi' := hi
            simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hi'
            exact congr_arg Subtype.val (hi' g hg ⟨f i, hfi⟩)
          · have hfi : f i = 0 := by simpa [hi] using hf_mem i
            simp [hfi]
        change θ g (θ.asModuleEquiv uI) = θ.asModuleEquiv uI
        rw [← asModuleEquiv_single_one_smul, hfix]
  refine ⟨k, M₀, M, hCompl, hM_indep, ⟨map_fixedAsSubmodule θ, fun i ↦ ⟨hM_simple i, hM_ntriv i⟩⟩,
    fun i ↦ (hShorts i).1, ⟨?_, ?_⟩, ?_⟩
  · intro ι₀ ι B₀ B x b
    let Q' : Subgroup Q := Subgroup.zpowers x
    let I : Finset (Fin k) := Finset.univ.filter fun i ↦
      ∀ q ∈ Q', ∀ m : M i, MonoidAlgebra.single q (1 : ZMod p) • m = m
    have hcent := hCentSub Q'
    dsimp only [Q', I] at hcent
    rw [hcent]
    refine le_antisymm ?_ ?_
    · rintro _ ⟨u, hu, rfl⟩
      change u ∈ M₀ ⊔ ⨆ i ∈ I, M i at hu
      rw [Submodule.mem_sup] at hu
      rcases hu with ⟨u₀, hu₀, uI, huI, rfl⟩
      rw [LinearEquiv.coe_coe, map_add]
      refine Submodule.add_mem _ ?_ ?_
      · have hv₀ : θ.asModuleEquiv u₀ ∈
            (M₀.restrictScalars (ZMod p)).map θ.asModuleEquiv.toLinearMap :=
          ⟨u₀, hu₀, rfl⟩
        have hspan₀ : (M₀.restrictScalars (ZMod p)).map θ.asModuleEquiv.toLinearMap ≤
            Submodule.span (ZMod p) (b '' { idx | θ x (b idx) = b idx }) := by
          intro w hw
          have hw' : (⟨w, hw⟩ : (M₀.restrictScalars (ZMod p)).map θ.asModuleEquiv.toLinearMap) ∈
              Submodule.span (ZMod p) (Set.range B₀) := by
            rw [B₀.span_eq]; trivial
          have hmap := Submodule.mem_map_of_mem (f := Submodule.subtype _) hw'
          rw [Submodule.map_span, ← Set.range_comp] at hmap
          refine Submodule.span_mono ?_ hmap
          rintro _ ⟨j, rfl⟩
          refine ⟨Sum.inl j, ?_, rfl⟩
          have hmem_inv : (B₀ j : P) ∈ θ.invariants := by
            rw [← map_fixedAsSubmodule θ]; exact (B₀ j).2
          exact (Representation.mem_invariants θ _).mp hmem_inv x
        exact hspan₀ hv₀
      · have hleI : ((⨆ i ∈ I, M i).restrictScalars (ZMod p)).map θ.asModuleEquiv.toLinearMap ≤
            Submodule.span (ZMod p) (b '' { idx | θ x (b idx) = b idx }) := by
          rintro _ ⟨w, hw, rfl⟩
          change w ∈ ⨆ i ∈ I, M i at hw
          rw [Submodule.mem_iSup_iff_exists_finsupp] at hw
          rcases hw with ⟨f, hf_mem, rfl⟩
          rw [Finsupp.sum_fintype _ _ (by simp), LinearEquiv.coe_coe, map_sum]
          refine Submodule.sum_mem _ fun i _ ↦ ?_
          by_cases hi : i ∈ I
          · have hfi : f i ∈ M i := by simpa [hi] using hf_mem i
            have hmap_le : (((M i).restrictScalars (ZMod p)).map θ.asModuleEquiv.toLinearMap) ≤
                Submodule.span (ZMod p) (b '' { idx | θ x (b idx) = b idx }) := by
              intro z hz
              have hz' : (⟨z, hz⟩ : ((M i).restrictScalars (ZMod p)).map
                  θ.asModuleEquiv.toLinearMap) ∈ Submodule.span (ZMod p) (Set.range (B i)) := by
                rw [(B i).span_eq]; trivial
              have hmap := Submodule.mem_map_of_mem (f := Submodule.subtype _) hz'
              rw [Submodule.map_span, ← Set.range_comp] at hmap
              refine Submodule.span_mono ?_ hmap
              rintro _ ⟨j, rfl⟩
              refine ⟨Sum.inr ⟨i, j⟩, ?_, rfl⟩
              simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hi
              rcases (B i j).2 with ⟨u_ij, hu_ij, hu_eq⟩
              have hfix : MonoidAlgebra.single x (1 : ZMod p) • u_ij = u_ij :=
                congr_arg Subtype.val (hi x (Subgroup.mem_zpowers x) ⟨u_ij, hu_ij⟩)
              have hfix_P : θ x (θ.asModuleEquiv u_ij) = θ.asModuleEquiv u_ij := by
                rw [← asModuleEquiv_single_one_smul, hfix]
              change θ x (B i j : P) = (B i j : P)
              rwa [← hu_eq]
            exact hmap_le ⟨f i, hfi, rfl⟩
          · have hfi : f i = 0 := by simpa [hi] using hf_mem i
            simp [hfi]
        exact hleI ⟨uI, huI, rfl⟩
    · rw [← hcent, Submodule.span_le]
      rintro _ ⟨idx, hidx, rfl⟩
      rw [SetLike.mem_coe, Representation.mem_invariants]
      rintro ⟨g, hg⟩
      rcases Subgroup.mem_zpowers_iff.mp hg with ⟨n, rfl⟩
      change (θ (x ^ n)) (b idx) = b idx
      have hpow : ∀ m : ℕ, θ (x ^ m) (b idx) = b idx := by
        intro m
        induction m with
        | zero => simp
        | succ m ih => rw [pow_succ', map_mul, mul_apply_eq_comp, ih, hidx]
      rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
      · rw [zpow_natCast]
        exact hpow m
      · rw [zpow_neg, zpow_natCast, Representation.inv_apply_eq_iff, eq_comm]
        exact hpow m
  · intro Q'
    refine ⟨Finset.univ.filter (fun i ↦
      ∀ q ∈ Q', ∀ m : M i, MonoidAlgebra.single q (1 : ZMod p) • m = m), ?_⟩
    rw [centralizerInN_repMulAut_eq_invariants, hCentSub Q']
  · intro Q'
    obtain ⟨I, hI⟩ :=
      show ∃ I : Finset (Fin k), centralizerInN (repMulAut θ) Q' =
        submoduleSubgroup
          (((M₀ ⊔ ⨆ i ∈ I, M i).restrictScalars (ZMod p)).map θ.asModuleEquiv.toLinearMap) from
        ⟨_, (centralizerInN_repMulAut_eq_invariants θ Q').trans (by rw [hCentSub Q'])⟩
    have hQ'_norm : Q'.Normal := Subgroup.normal_of_isMulCommutative Q'
    let C := centralizerInN (repMulAut θ) Q'
    have hT : Subgroup.IsComplement
        (Set.range (fun q : Multiplicative P ⧸ C ↦ q.out)) (C : Set (Multiplicative P)) :=
      Subgroup.isComplement_range_left QuotientGroup.out_eq'
    have hnorm := (prop_complete_conjugates (φ := repMulAut θ) hQ'_norm hT).2
    exact ⟨I, hI ▸ hnorm⟩

/-- For any generating family `x : ι_gen → Q` of `Q' = ⨆ j, Subgroup.zpowers (x j)`, the
centralizer subspace `C_P(Q')` equals the `(ZMod p)`-span of the basis vectors from
`M₀, M₁, ..., M_k` jointly fixed by every `x j`. -/
theorem centralizer_eq_span_inter_fixed [Finite Q]
    (hpq : p ≠ q) (hq_exp : ∀ x : Q, x ^ q = 1) (θ : Representation (ZMod p) Q P)
    {k : ℕ} {M₀ : Submodule ((ZMod p)[Q]) θ.asModule}
    {M : Fin k → Submodule ((ZMod p)[Q]) θ.asModule}
    (hCompl : IsCompl M₀ (⨆ i, M i)) (hIndep : iSupIndep M)
    (hM₀ : (M₀.restrictScalars (ZMod p)).map θ.asModuleEquiv.toLinearMap = θ.invariants)
    (hM : ∀ i : Fin k, IsSimpleModule ((ZMod p)[Q]) (M i) ∧
      ∃ (x : Q) (m : M i), MonoidAlgebra.single x (1 : ZMod p) • m ≠ m)
    {ι₀ : Type*} {ι : Fin k → Type*}
    (B₀ : Module.Basis ι₀ (ZMod p)
      (((M₀.restrictScalars (ZMod p)).map θ.asModuleEquiv.toLinearMap)))
    (B : ∀ i : Fin k, Module.Basis (ι i) (ZMod p)
      ((((M i).restrictScalars (ZMod p)).map θ.asModuleEquiv.toLinearMap)))
    {ι_gen : Type*} (x : ι_gen → Q) (Q' : Subgroup Q)
    (hQ' : Q' = ⨆ j : ι_gen, Subgroup.zpowers (x j)) :
    let b : ι₀ ⊕ (Σ i : Fin k, ι i) → P :=
      Sum.elim (fun j ↦ (B₀ j : P)) (fun ij ↦ (B ij.1 ij.2 : P))
    Representation.invariants (θ.comp Q'.subtype) =
      Submodule.span (ZMod p) (b '' { idx | ∀ j : ι_gen, θ (x j) (b idx) = b idx }) := by
  classical
  intro b
  refine le_antisymm ?_ ?_
  · intro v hv
    rw [Representation.mem_invariants] at hv
    let u : θ.asModule := θ.asModuleEquiv.symm v
    have hu_top : u ∈ M₀ ⊔ ⨆ i, M i := by rw [hCompl.sup_eq_top]; trivial
    rw [Submodule.mem_sup] at hu_top
    rcases hu_top with ⟨u₀, hu₀, uM, huM, hu_eq⟩
    rw [Submodule.mem_iSup_iff_exists_finsupp] at huM
    rcases huM with ⟨f, hf_mem, hf_sum⟩
    have hv_split : v = θ.asModuleEquiv u₀ + ∑ i : Fin k, θ.asModuleEquiv (f i) := by
      have hv_u : v = θ.asModuleEquiv u := by simp [u]
      rw [hv_u, ← hu_eq, map_add, ← hf_sum, Finsupp.sum_fintype _ _ (by simp), map_sum]
    rw [hv_split]
    refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun i _ ↦ ?_)
    · have hw₀ : θ.asModuleEquiv u₀ ∈
          (M₀.restrictScalars (ZMod p)).map θ.asModuleEquiv.toLinearMap := ⟨u₀, hu₀, rfl⟩
      have hw₀' : (⟨θ.asModuleEquiv u₀, hw₀⟩ :
          (M₀.restrictScalars (ZMod p)).map θ.asModuleEquiv.toLinearMap) ∈
          Submodule.span (ZMod p) (Set.range B₀) := by rw [B₀.span_eq]; trivial
      have hmap := Submodule.mem_map_of_mem (f := Submodule.subtype _) hw₀'
      rw [Submodule.map_span, ← Set.range_comp] at hmap
      refine Submodule.span_mono ?_ hmap
      rintro _ ⟨j₀, rfl⟩
      refine ⟨Sum.inl j₀, fun j ↦ ?_, rfl⟩
      have hinv : (B₀ j₀ : P) ∈ θ.invariants := hM₀ ▸ (B₀ j₀).2
      exact (Representation.mem_invariants θ _).mp hinv (x j)
    · by_cases htriv_i : ∀ j : ι_gen, ∀ m : M i,
          MonoidAlgebra.single (x j) (1 : ZMod p) • m = m
      · have hfi_P : θ.asModuleEquiv (f i) ∈
            ((M i).restrictScalars (ZMod p)).map θ.asModuleEquiv.toLinearMap :=
          ⟨f i, hf_mem i, rfl⟩
        have hfi' : (⟨θ.asModuleEquiv (f i), hfi_P⟩ :
            ((M i).restrictScalars (ZMod p)).map θ.asModuleEquiv.toLinearMap) ∈
            Submodule.span (ZMod p) (Set.range (B i)) := by rw [(B i).span_eq]; trivial
        have hmap := Submodule.mem_map_of_mem (f := Submodule.subtype _) hfi'
        rw [Submodule.map_span, ← Set.range_comp] at hmap
        refine Submodule.span_mono ?_ hmap
        rintro _ ⟨ji, rfl⟩
        refine ⟨Sum.inr ⟨i, ji⟩, fun j ↦ ?_, rfl⟩
        rcases (B i ji).2 with ⟨u_ij, hu_ij, hu_eq⟩
        have hfix : MonoidAlgebra.single (x j) (1 : ZMod p) • u_ij = u_ij :=
          congr_arg Subtype.val (htriv_i j ⟨u_ij, hu_ij⟩)
        have hfix_P : θ (x j) (θ.asModuleEquiv u_ij) = θ.asModuleEquiv u_ij := by
          rw [← asModuleEquiv_single_one_smul, hfix]
        change θ (x j) (B i ji : P) = (B i ji : P)
        rwa [← hu_eq]
      · push Not at htriv_i
        rcases htriv_i with ⟨j₀, m_bad, hm_bad⟩
        have _ : IsSimpleModule ((ZMod p)[Q]) (M i) := (hM i).1
        have hdich := ((finrank_eq_orderOf_of_isSimpleModule hpq hq_exp (hM i).2).2 (x j₀))
          |>.resolve_left (fun hall ↦ hm_bad (hall m_bad))
        have hxQ' : x j₀ ∈ Q' := hQ' ▸ le_iSup (fun j ↦ Subgroup.zpowers (x j)) j₀
          (Subgroup.mem_zpowers (x j₀))
        have hu_fix : MonoidAlgebra.single (x j₀) (1 : ZMod p) • u = u := by
          apply θ.asModuleEquiv.injective
          rw [asModuleEquiv_single_one_smul]
          simpa [u] using hv ⟨x j₀, hxQ'⟩
        have hu₀_fix : MonoidAlgebra.single (x j₀) (1 : ZMod p) • u₀ = u₀ := by
          apply θ.asModuleEquiv.injective
          have hmem : θ.asModuleEquiv u₀ ∈ θ.invariants := hM₀ ▸ ⟨u₀, hu₀, rfl⟩
          rw [asModuleEquiv_single_one_smul]
          exact (Representation.mem_invariants θ _).mp hmem (x j₀)
        have hsum_fix : MonoidAlgebra.single (x j₀) (1 : ZMod p) •
            (∑ l : Fin k, f l) = ∑ l : Fin k, f l := by
          have h1 : MonoidAlgebra.single (x j₀) (1 : ZMod p) •
              (u₀ + ∑ l : Fin k, f l) = u₀ + ∑ l : Fin k, f l := by
            rwa [Finsupp.sum_fintype _ _ (by simp) |>.symm.trans hf_sum, hu_eq]
          rw [smul_add, hu₀_fix] at h1
          exact add_left_cancel h1
        have hsum_zero : ∑ l : Fin k,
            (MonoidAlgebra.single (x j₀) (1 : ZMod p) • f l - f l) = 0 := by
          rw [Finset.sum_sub_distrib, ← Finset.smul_sum, hsum_fix, sub_self]
        have hdiff_i : MonoidAlgebra.single (x j₀) (1 : ZMod p) • f i - f i ∈ M i :=
          (M i).sub_mem ((M i).smul_mem _ (hf_mem i)) (hf_mem i)
        have hdiff_other : MonoidAlgebra.single (x j₀) (1 : ZMod p) • f i - f i ∈
            ⨆ l ≠ i, M l := by
          have hneg : MonoidAlgebra.single (x j₀) (1 : ZMod p) • f i - f i =
              - ∑ l ∈ Finset.univ.erase i,
                (MonoidAlgebra.single (x j₀) (1 : ZMod p) • f l - f l) := by
            have hsp := Finset.add_sum_erase Finset.univ
              (fun l ↦ MonoidAlgebra.single (x j₀) (1 : ZMod p) • f l - f l) (Finset.mem_univ i)
            rw [hsum_zero] at hsp
            exact eq_neg_of_add_eq_zero_left hsp
          rw [hneg]
          refine Submodule.neg_mem _ (Submodule.sum_mem _ fun l hl ↦ ?_)
          exact Submodule.mem_iSup_of_mem l
            (Submodule.mem_iSup_of_mem (Finset.ne_of_mem_erase hl)
              ((M l).sub_mem ((M l).smul_mem _ (hf_mem l)) (hf_mem l)))
        have hzero : MonoidAlgebra.single (x j₀) (1 : ZMod p) • f i - f i = 0 :=
          Submodule.disjoint_def.mp (hIndep i) _ hdiff_i hdiff_other
        have hfi_zero : f i = 0 := congr_arg Subtype.val
          (hdich.2 ⟨f i, hf_mem i⟩ (Subtype.ext (sub_eq_zero.mp hzero)))
        rw [hfi_zero, map_zero]
        exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨idx, hidx, rfl⟩
    rw [SetLike.mem_coe, Representation.mem_invariants]
    rintro ⟨g, hg⟩
    let H_fix : Subgroup Q :=
      { carrier := { y : Q | θ y (b idx) = b idx }
        mul_mem' := fun {y₁ y₂} h₁ h₂ ↦ by
          change θ (y₁ * y₂) (b idx) = b idx
          rw [map_mul, mul_apply_eq_comp, h₂, h₁]
        one_mem' := by simp
        inv_mem' := fun {y} hy ↦ by
          change θ y⁻¹ (b idx) = b idx
          rw [Representation.inv_apply_eq_iff, eq_comm]
          exact hy }
    have hle : Q' ≤ H_fix := by
      rw [hQ']
      refine iSup_le fun j ↦ ?_
      rw [Subgroup.zpowers_le]
      exact hidx j
    exact hle hg

end CentralizersAndRemark

/-- Exact matrix-column criterion: with respect to any `(ZMod p)`-basis `B` of `P`,
`θ x (B i) = B i` holds if and only if the entire `i`-th column of `LinearMap.toMatrix B B (θ x)`
equals the `i`-th standard basis vector `j ↦ if j = i then 1 else 0` (so `a_{ii} = 1` is necessary
but requires all off-diagonal entries in column `i` to vanish for sufficiency). -/
theorem matrix_fixed_iff_col_eq_single
    {p : ℕ} {P Q : Type*} [AddCommGroup P] [Module (ZMod p) P] [Group Q]
    (θ : Representation (ZMod p) Q P)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Module.Basis ι (ZMod p) P) (x : Q) (i : ι) :
    θ x (B i) = B i ↔
      ∀ j : ι, LinearMap.toMatrix B B (θ x) j i = if j = i then 1 else 0 := by
  rw [B.ext_elem_iff]
  refine forall_congr' fun j ↦ ?_
  simp only [LinearMap.toMatrix_apply, B.repr_self_apply, eq_comm]

section ErrataCounterexamples

private def compMat2 : (ZMod 2 × ZMod 2) →ₗ[ZMod 2] (ZMod 2 × ZMod 2) where
  toFun v := (v.2, v.1 + v.2)
  map_add' u v := by
    ext
    · simp
    · simp; ring
  map_smul' c v := by
    ext
    · simp
    · simp; ring

private lemma compMat2_apply (v : ZMod 2 × ZMod 2) : compMat2 v = (v.2, v.1 + v.2) :=
  rfl

private lemma compMat2_pow_three : compMat2 ^ 3 = 1 := by
  refine LinearMap.ext fun v ↦ Prod.ext ?_ ?_
  · change v.2 + (v.1 + v.2) = v.1
    have h2 : v.2 + v.2 = 0 := CharTwo.add_self_eq_zero v.2
    calc
      v.2 + (v.1 + v.2) = v.1 + (v.2 + v.2) := by ring
      _ = v.1 := by rw [h2, add_zero]
  · change (v.1 + v.2) + (v.2 + (v.1 + v.2)) = v.2
    have h1 : v.1 + v.1 = 0 := CharTwo.add_self_eq_zero v.1
    have h2 : v.2 + v.2 = 0 := CharTwo.add_self_eq_zero v.2
    calc
      v.1 + v.2 + (v.2 + (v.1 + v.2)) = (v.1 + v.1) + (v.2 + v.2) + v.2 := by ring
      _ = v.2 := by rw [h1, h2, zero_add, zero_add]

/-- Companion-matrix `((ZMod 2)[Multiplicative (ZMod 3)])`-representation on `ZMod 2 × ZMod 2`
sending the generator `1` to `[[0, 1], [1, 1]]`. -/
@[nolint defsWithUnderscore]
def companionRep23 :
    Representation (ZMod 2) (Multiplicative (ZMod 3)) (ZMod 2 × ZMod 2) where
  toFun g := compMat2 ^ (Multiplicative.toAdd g).val
  map_one' := by simp
  map_mul' g₁ g₂ := by
    change compMat2 ^ (Multiplicative.toAdd g₁ + Multiplicative.toAdd g₂).val =
      compMat2 ^ (Multiplicative.toAdd g₁).val * compMat2 ^ (Multiplicative.toAdd g₂).val
    rw [ZMod.val_add, ← pow_add]
    have hdecomp := Nat.mod_add_div
      ((Multiplicative.toAdd g₁).val + (Multiplicative.toAdd g₂).val) 3
    conv_rhs => rw [← hdecomp, pow_add, pow_mul, compMat2_pow_three, one_pow, mul_one]

@[simp]
theorem companionRep23_ofAdd_one (v : ZMod 2 × ZMod 2) :
    companionRep23 (Multiplicative.ofAdd (1 : ZMod 3)) v = (v.2, v.1 + v.2) := by
  change (compMat2 ^ (1 : ZMod 3).val) v = _
  have hv1 : ((1 : ZMod 3).val : ℕ) = 1 := rfl
  rw [hv1, pow_one, compMat2_apply]

/-- Counterexample to the naive diagonal condition `a_{ii} = 1`: on `P = ZMod 2 × ZMod 2` with
`Q = Multiplicative (ZMod 3)` acting irreducibly by the companion matrix `[[0, 1], [1, 1]]`
(`θ x (1, 0) = (0, 1)`, `θ x (0, 1) = (1, 1)`), the generator `x = Multiplicative.ofAdd 1` has
`(1, 1)` diagonal entry `a_{11} = 1`, yet `θ x e₁ ≠ e₁`. -/
theorem counterexample_remark_matrix_diagonal_not_iff :
    let P := ZMod 2 × ZMod 2
    let Q := Multiplicative (ZMod 3)
    let θ : Representation (ZMod 2) Q P := companionRep23
    let B : Module.Basis (Fin 2) (ZMod 2) P :=
      (Pi.basisFun (ZMod 2) (Fin 2)).map (LinearEquiv.finTwoArrow (ZMod 2) (ZMod 2))
    let x : Q := Multiplicative.ofAdd (1 : ZMod 3)
    (∀ g : Q, g ^ 3 = 1) ∧
    IsSimpleModule ((ZMod 2)[Q]) θ.asModule ∧
    θ.invariants = ⊥ ∧
    B 0 = (1, 0) ∧
    B 1 = (0, 1) ∧
    LinearMap.toMatrix B B (θ x) 1 1 = 1 ∧
    θ x (B 1) ≠ B 1 := by
  intro P Q θ B x
  have hq_exp : ∀ g : Q, g ^ 3 = 1 := fun g ↦ by
    apply Multiplicative.toAdd.injective
    change 3 • Multiplicative.toAdd g = 0
    rw [← Nat.cast_smul_eq_nsmul (ZMod 3), ZMod.natCast_self, zero_smul]
  have hx_act : ∀ v : P, θ x v = (v.2, v.1 + v.2) := fun v ↦
    companionRep23_ofAdd_one v
  have hx2_act : ∀ v : P, θ (x ^ 2) v = (v.1 + v.2, v.2 + (v.1 + v.2)) := fun v ↦ by
    rw [map_pow, pow_two, mul_apply_eq_comp, hx_act, hx_act]
  have hsimple : IsSimpleModule ((ZMod 2)[Q]) θ.asModule := by
    rw [isSimpleModule_iff_toSpanSingleton_surjective]
    have _ : Nontrivial θ.asModule := θ.asModuleEquiv.symm.injective.nontrivial
    refine ⟨inferInstance, fun v hv w ↦ ?_⟩
    have hv' : θ.asModuleEquiv v ≠ (0, 0) := fun h0 ↦
      hv (θ.asModuleEquiv.injective (h0.trans (map_zero _).symm))
    have hcases : ∀ a b : P, a ≠ (0, 0) →
        b = (0, 0) ∨ b = a ∨ b = (a.2, a.1 + a.2) ∨ b = (a.1 + a.2, a.2 + (a.1 + a.2)) := by
      decide
    rcases hcases (θ.asModuleEquiv v) (θ.asModuleEquiv w) hv' with hb | hb | hb | hb
    · refine ⟨0, θ.asModuleEquiv.injective ?_⟩
      rw [map_zero, map_zero, hb]; rfl
    · refine ⟨1, θ.asModuleEquiv.injective ?_⟩
      simpa using hb.symm
    · refine ⟨MonoidAlgebra.single x (1 : ZMod 2), θ.asModuleEquiv.injective ?_⟩
      rw [LinearMap.toSpanSingleton_apply, asModuleEquiv_single_one_smul, hx_act, ← hb]
    · refine ⟨MonoidAlgebra.single (x ^ 2) (1 : ZMod 2), θ.asModuleEquiv.injective ?_⟩
      rw [LinearMap.toSpanSingleton_apply, asModuleEquiv_single_one_smul, hx2_act, ← hb]
  have hinv : θ.invariants = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    have hvx : θ x v = v := (Representation.mem_invariants θ v).mp hv x
    rw [hx_act] at hvx
    have h0 : ∀ u : P, (u.2, u.1 + u.2) = u → u = (0, 0) := by decide
    exact h0 v hvx
  have hB0 : B 0 = (1, 0) := by
    simp [B, Module.Basis.map_apply, Pi.basisFun_apply]
    rfl
  have hB1 : B 1 = (0, 1) := by
    simp [B, Module.Basis.map_apply, Pi.basisFun_apply]
    rfl
  have hmat11 : LinearMap.toMatrix B B (θ x) 1 1 = 1 := by
    rw [LinearMap.toMatrix_apply, hB1, hx_act]
    simp [B, Module.Basis.map_repr, Pi.basisFun_repr]
    rfl
  have hne : θ x (B 1) ≠ B 1 := by
    rw [hB1, hx_act]
    decide
  exact ⟨hq_exp, hsimple, hinv, hB0, hB1, hmat11, hne⟩

/-- Counterexample for `p = 2, q = 3` (`modOrder 2 3 = 2`): on the trivial representation of
`Q = Multiplicative (ZMod 3)` on `P = ZMod 2`, if `M₀ = ⊥` and the `1`-dimensional trivial simple
`((ZMod 2)[Q])`-module `M₁ = ⊤` is placed among `M_1, ..., M_k` rather than absorbed into `M₀`,
then `IsSimpleModule` holds on `M₁` while `Module.finrank (ZMod 2) M₁ = 1 ≠ 2 = modOrder 2 3`. -/
theorem counterexample_prop_centralizers_trivial_summand :
    let θ := Representation.trivial (ZMod 2) (Multiplicative (ZMod 3)) (ZMod 2)
    let M₀ : Submodule ((ZMod 2)[Multiplicative (ZMod 3)]) θ.asModule := ⊥
    let M : Fin 1 → Submodule ((ZMod 2)[Multiplicative (ZMod 3)]) θ.asModule := fun _ ↦ ⊤
    (∀ x : Multiplicative (ZMod 3), x ^ 3 = 1) ∧
    IsCompl M₀ (⨆ i, M i) ∧
    iSupIndep M ∧
    (∀ (q : Multiplicative (ZMod 3)) (m : M₀), MonoidAlgebra.single q (1 : ZMod 2) • m = m) ∧
    IsSimpleModule ((ZMod 2)[Multiplicative (ZMod 3)]) (M 0) ∧
    Module.finrank (ZMod 2) (M 0) = 1 ∧
    modOrder 2 3 = 2 ∧
    Module.finrank (ZMod 2) (M 0) ≠ modOrder 2 3 := by
  intro θ M₀ M
  have hq_exp : ∀ x : Multiplicative (ZMod 3), x ^ 3 = 1 := fun x ↦ by
    apply Multiplicative.toAdd.injective
    change 3 • Multiplicative.toAdd x = 0
    rw [← Nat.cast_smul_eq_nsmul (ZMod 3), ZMod.natCast_self, zero_smul]
  have hsup : (⨆ i : Fin 1, M i) = ⊤ := ciSup_const
  have hCompl : IsCompl M₀ (⨆ i, M i) := by rw [hsup]; exact isCompl_bot_top
  have hIndep : iSupIndep M := by
    rw [iSupIndep_def]
    intro i
    have hempty : (⨆ j ≠ i, M j) = ⊥ := by
      simp [Subsingleton.elim _ i]
    rw [hempty]
    exact disjoint_bot_right
  have hM0_simple : IsSimpleModule ((ZMod 2)[Multiplicative (ZMod 3)]) (M 0) := by
    let eM : (M 0) ≃+ ZMod 2 := Submodule.topEquiv.toAddEquiv.trans θ.asModuleEquiv.toAddEquiv
    have _ : Finite (M 0) := Finite.of_equiv (ZMod 2) eM.symm.toEquiv
    have hcard : Nat.card (M 0) = 2 := by
      rw [Nat.card_congr eM.toEquiv, Nat.card_eq_fintype_card, ZMod.card 2]
    rw [isSimpleModule_iff_toSpanSingleton_surjective]
    have _ : Nontrivial (M 0) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
    refine ⟨inferInstance, fun v hv w ↦ ?_⟩
    have hv' : eM v ≠ 0 := fun h0 ↦ hv (eM.injective (h0.trans (map_zero eM).symm))
    have hZ2 : ∀ a b : ZMod 2, b ≠ 0 → a = 0 ∨ a = b := by decide
    have hcases : w = 0 ∨ w = v := by
      rcases hZ2 (eM w) (eM v) hv' with h0 | h0
      · exact Or.inl (eM.injective (h0.trans (map_zero eM).symm))
      · exact Or.inr (eM.injective h0)
    rcases hcases with rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
  have hfinrank : Module.finrank (ZMod 2) (M 0) = 1 := by
    let e : (M 0) ≃ₗ[ZMod 2] ZMod 2 :=
      (Submodule.topEquiv.restrictScalars (ZMod 2)).trans θ.asModuleEquiv
    rw [e.finrank_eq, Module.finrank_self]
  have hmod : modOrder 2 3 = 2 := by
    rw [modOrder_def, orderOf_eq_iff (by omega)]
    refine ⟨by decide, fun m hm1 hm0 ↦ ?_⟩
    have hm_eq : m = 1 := by omega
    subst hm_eq
    decide
  exact ⟨hq_exp, hCompl, hIndep, fun q m ↦ Subsingleton.elim _ _, hM0_simple, hfinrank, hmod,
    by omega⟩

end ErrataCounterexamples

end Papers.arxiv_2606_08591
